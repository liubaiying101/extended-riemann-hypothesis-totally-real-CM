module

public import Lib.BrumerStark.Core.Defs
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar

/-!
# Uniqueness of Smoothed `L`-Values and Stickelberger Elements

Proves:
* `Lib.BrumerStark.IsSmoothedLValueAtZero.eq_smoothedHeckeLZero`: when `S` contains all primes
  ramified in `H / F` and `q ∉ S`, `IsSmoothedLValueAtZero F H S q χ z` uniquely determines
  `z = smoothedHeckeLZero F H S q χ` (matching the `{v // v ∉ S}` Euler product in
  `Lib.BrumerStark.Defs`).
* `Lib.BrumerStark.eq_of_forall_char_sum_eq`: finite-abelian Fourier uniqueness on `ℤ[G]` via
  `TauCeti.eq_of_forall_charEval_eq`.
* `Lib.BrumerStark.isStickelbergerSharp_iff_isStickelbergerSharpT_singleton`,
  `Lib.BrumerStark.IsStickelbergerSharpT.unique`, and `Lib.BrumerStark.IsStickelbergerSharp.unique`:
  equivalence between `IsStickelbergerSharp` and the finite-`T` predicate `IsStickelbergerSharpT`
  for `T = {q}`, and uniqueness of `Θ_{S,T}^# ∈ ℤ[Gal(H/F)]` (Dasgupta–Kakde (2023), §1).
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory TauCeti.NumberFieldArithmetic
open scoped NumberField MonoidAlgebra nonZeroDivisors IsMulCommutative

namespace Lib.BrumerStark

/-! ### Finite-abelian Fourier uniqueness on `ℤ[G]` -/

/-- Character evaluation of `MonoidAlgebra.mapRingHom G (Int.castRingHom ℂ) Θ` equals the explicit
weighted character sum `∑ σ : G, (Θ.coeff σ : ℂ) * (χ σ : ℂ)`. -/
theorem charEval_intCast_eq_sum {G : Type*} [CommGroup G] [Fintype G]
    (Θ : MonoidAlgebra ℤ G) (χ : G →* ℂˣ) :
    χ.charEval (MonoidAlgebra.mapRingHom G (Int.castRingHom ℂ) Θ) =
      ∑ σ : G, (Θ.coeff σ : ℂ) * (χ σ : ℂ) := by
  classical
  induction Θ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, MonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add, add_mul,
      Finset.sum_add_distrib]
  | single g a =>
    rw [MonoidAlgebra.mapRingHom_single, eq_intCast, TauCeti.DiagonalizableGroup.point_single,
      smul_eq_mul]
    rw [Finset.sum_eq_single g]
    · simp
    · intro σ _ hne
      simp [MonoidAlgebra.coeff_single, hne.symm]
    · intro hnot
      exact absurd (Finset.mem_univ g) hnot

/-- Two elements of `ℤ[G]` for a finite abelian group `G` that have the same value under every
character `χ : G →* ℂˣ` are equal. -/
theorem eq_of_forall_char_sum_eq {G : Type*} [CommGroup G] [Fintype G]
    {Θ₁ Θ₂ : MonoidAlgebra ℤ G}
    (h : ∀ χ : G →* ℂˣ,
      (∑ σ : G, (Θ₁.coeff σ : ℂ) * (χ σ : ℂ)) = ∑ σ : G, (Θ₂.coeff σ : ℂ) * (χ σ : ℂ)) :
    Θ₁ = Θ₂ := by
  have hmap : MonoidAlgebra.mapRingHom G (Int.castRingHom ℂ) Θ₁ =
      MonoidAlgebra.mapRingHom G (Int.castRingHom ℂ) Θ₂ := by
    refine TauCeti.eq_of_forall_charEval_eq fun χ ↦ ?_
    rw [charEval_intCast_eq_sum, charEval_intCast_eq_sum, h χ]
  ext σ
  have hσ := congrArg (fun f : MonoidAlgebra ℂ G ↦ f.coeff σ) hmap
  simpa [MonoidAlgebra.coeff_mapRingHom] using hσ

/-! ### Arithmetic Frobenius identification and uniqueness of `IsSmoothedLValueAtZero` -/

/-- At an unramified prime `v`, any automorphism satisfying the Mathlib-only Frobenius congruence
at every prime `Q` above `v` equals `ideleClassArtinMap F H (primeIdeleClass F v)`. -/
theorem eq_ideleClassArtinMap_of_frob_cong
    {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] [IsAbelianGalois F H]
    (v : HeightOneSpectrum (𝓞 F)) (hv : Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    {σ : H ≃ₐ[F] H}
    (hσ : ∀ (Q : Ideal (𝓞 H)) [Q.IsPrime] [Q.LiesOver v.asIdeal], ∀ x : 𝓞 H,
      RingOfIntegers.mapRingEquiv σ.toRingEquiv x - x ^ Ideal.absNorm v.asIdeal ∈ Q) :
    σ = ideleClassArtinMap F H (primeIdeleClass F v) := by
  obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 H)))
  have : Q.IsPrime := hQp
  have : Q.LiesOver v.asIdeal := hQlo
  have : Algebra.IsUnramifiedAt (𝓞 F) Q := hv Q hQp hQlo
  have : FaithfulSMul (H ≃ₐ[F] H) (𝓞 H) := ⟨fun {τ₁ τ₂} h ↦ AlgEquiv.ext fun y ↦ by
    obtain ⟨a, b', _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 H) y
    have ha : τ₁ (a : H) = τ₂ (a : H) := congrArg Subtype.val (h a)
    have hb' : τ₁ (b' : H) = τ₂ (b' : H) := congrArg Subtype.val (h b')
    change τ₁ ((a : H) / (b' : H)) = τ₂ ((a : H) / (b' : H))
    rw [map_div₀, map_div₀, ha, hb']⟩
  have hQ0 : Q.primeCompl ≤ (𝓞 H)⁰ := fun x hx ↦
    mem_nonZeroDivisors_of_ne_zero (fun h0 ↦ hx (h0 ▸ Q.zero_mem))
  have hσQ : IsArithFrobAt (𝓞 F) σ Q := fun x ↦ by
    change σ • x - x ^ Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) ∈ Q
    have hsmul : σ • x = RingOfIntegers.mapRingEquiv σ.toRingEquiv x :=
      RingOfIntegers.coe_injective (NumberField.algebraMap_smul_eq_apply σ x)
    have hcard : Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) = Ideal.absNorm v.asIdeal := by
      rw [← hQlo.over, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rw [hsmul, hcard]
    exact hσ Q x
  have hArtQ : IsArithFrobAt (𝓞 F) (ideleClassArtinMap F H (primeIdeleClass F v)) Q :=
    ideleClassArtinMap_isArithFrobAt H v Q
  exact IsArithFrobAt.eq_of_isUnramifiedAt hQ0 hσQ hArtQ

/-- When `S` contains every prime of `F` ramified in `H / F` and `q ∉ S`,
`IsSmoothedLValueAtZero F H S q χ z` uniquely determines `z = smoothedHeckeLZero F H S q χ`. -/
theorem IsSmoothedLValueAtZero.eq_smoothedHeckeLZero
    {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] [IsAbelianGalois F H]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {q : HeightOneSpectrum (𝓞 F)}
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (hqS : q ∉ S) {χ : (H ≃ₐ[F] H) →* ℂˣ} {z : ℂ}
    (hz : IsSmoothedLValueAtZero F H S q χ z) :
    z = smoothedHeckeLZero F H S q χ := by
  classical
  obtain ⟨frob, L, hfrob, hprod, hdiff, hz_eq⟩ := hz
  have hfrob_eq : ∀ v ∉ S, frob v = ideleClassArtinMap F H (primeIdeleClass F v) := fun v hv ↦
    eq_ideleClassArtinMap_of_frob_cong v (hS_ram v hv) (hfrob v hv)
  have hsm := isSmoothedLValueAtZero_smoothedHeckeLZero F H S q hS_ram hqS χ
  obtain ⟨frob', L', hfrob', hprod', hdiff', hsm_eq⟩ := hsm
  have hfrob'_eq : ∀ v ∉ S, frob' v = ideleClassArtinMap F H (primeIdeleClass F v) := fun v hv ↦
    eq_ideleClassArtinMap_of_frob_cong v (hS_ram v hv) (hfrob' v hv)
  have hEqOn : Set.EqOn L L' ({1}ᶜ : Set ℂ) := by
    have ho : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hc : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
    refine (hdiff.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
      (hdiff'.analyticOnNhd ho) hc (z₀ := 2) (by norm_num) ?_
    have ho' : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho'.mem_nhds (by norm_num : (2 : ℂ) ∈ {s : ℂ | 1 < s.re})] with s hs
    have hp1 := hprod s hs
    have hp2 := hprod' s hs
    have hfun : (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} ↦
        (1 - (χ (frob v.1) : ℂ) * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s))⁻¹) =
        fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} ↦
        (1 - (χ (frob' v.1) : ℂ) * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s))⁻¹ := by
      ext v
      rw [hfrob_eq v.1 v.2, hfrob'_eq v.1 v.2]
    rw [hfun] at hp1
    exact hp1.unique hp2
  have hL0 : L 0 = L' 0 := hEqOn (by norm_num)
  rw [hz_eq, hsm_eq, hL0, hfrob_eq q hqS, hfrob'_eq q hqS]

/-! ### Stickelberger uniqueness and singleton equivalence -/

/-- When `S` contains all primes ramified in `H / F` and `q ∉ S`, `IsStickelbergerSharp F H S q`
is equivalent to the finite-`T` interpolation predicate `IsStickelbergerSharpT F H S {q}`. -/
theorem isStickelbergerSharp_iff_isStickelbergerSharpT_singleton
    {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] [IsAbelianGalois F H]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {q : HeightOneSpectrum (𝓞 F)}
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (hqS : q ∉ S) (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)) :
    IsStickelbergerSharp F H S q Θ_sharp ↔ IsStickelbergerSharpT F H S {q} Θ_sharp := by
  constructor
  · intro hΘ χ
    rw [smoothedLValueT_singleton]
    exact (hΘ χ).eq_smoothedHeckeLZero hS_ram hqS
  · intro hΘ χ
    have h := hΘ χ
    rw [smoothedLValueT_singleton] at h
    rw [h]
    exact isSmoothedLValueAtZero_smoothedHeckeLZero F H S q hS_ram hqS χ

/-- Uniqueness of the finite-`T` Stickelberger element `Θ_{S,T}^# ∈ ℤ[Gal(H/F)]`
(Dasgupta–Kakde §1, `bs-refs/dk.txt` L134). -/
theorem IsStickelbergerSharpT.unique
    {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] [IsAbelianGalois F H]
    {S T : Finset (HeightOneSpectrum (𝓞 F))}
    {Θ₁ Θ₂ : MonoidAlgebra ℤ (H ≃ₐ[F] H)}
    (h₁ : IsStickelbergerSharpT F H S T Θ₁) (h₂ : IsStickelbergerSharpT F H S T Θ₂) :
    Θ₁ = Θ₂ :=
  eq_of_forall_char_sum_eq fun χ ↦ (h₁ χ).trans (h₂ χ).symm

/-- Uniqueness of the trust-boundary Stickelberger element `Θ_{S,{q}}^# ∈ ℤ[Gal(H/F)]`. -/
theorem IsStickelbergerSharp.unique
    {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] [IsAbelianGalois F H]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {q : HeightOneSpectrum (𝓞 F)}
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (hqS : q ∉ S) {Θ₁ Θ₂ : MonoidAlgebra ℤ (H ≃ₐ[F] H)}
    (h₁ : IsStickelbergerSharp F H S q Θ₁) (h₂ : IsStickelbergerSharp F H S q Θ₂) :
    Θ₁ = Θ₂ :=
  ((isStickelbergerSharp_iff_isStickelbergerSharpT_singleton hS_ram hqS Θ₁).mp h₁).unique
    ((isStickelbergerSharp_iff_isStickelbergerSharpT_singleton hS_ram hqS Θ₂).mp h₂)

end Lib.BrumerStark
