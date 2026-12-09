module

public import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
public import Lib.BrumerStark.Interface.HilbertModularFormInterface
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Ordinary Hecke Algebras and Idempotent Localization at Maximal Ideals

Provides:
* `commRing_heckeAlgebraOn`, `moduleFinite_heckeAlgebraOn`, `isTorsionFree_heckeAlgebraOn`:
  commutativity, finiteness, and torsion-freeness of `heckeAlgebraOn`.
* `idempotentAtMaximal` and `idempotentFactor`: given any finite `ℤ_[p]`-algebra `A` and a maximal
  ideal `𝔐`, lifts an idempotent `e ∈ A` via `hidaProjector` so that `A ⧸ (1 - e)` is a complete
  local direct factor of `A` (realizing DK Lemma 8.22's `𝕋_𝔐` and `𝕋̃_𝔐 = 𝕋̃ ⊗_𝕋 𝕋_𝔐` and the
  dyadic local Hecke algebra `𝐓_𝔪`, while preserving reducedness, finiteness, and torsion-freeness).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms
open scoped NumberField nonZeroDivisors

namespace Lib.BrumerStark

section HeckeAlgebraBasic

variable {F : Type} [Field F] [NumberField F]

/-- Any two elements of `heckeAlgebraOn` commute (since the generating `heckeQ` operators pairwise
commute by `heckeQ_comm`). -/
theorem heckeAlgebraOn_mul_comm {R : Type} [CommRing R] (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Rˣ) (S : Set (HeightOneSpectrum (𝓞 F)))
    (M : Submodule R (QExpansion F R))
    (hM : ∀ v ∈ S, ∀ c ∈ M, heckeQ k 𝔫 ψ (primeIdeal0 v) c ∈ M)
    (x y : heckeAlgebraOn k 𝔫 ψ S M hM) : x * y = y * x := by
  have hgen : ∀ v₁ v₂ : S,
      Commute ((heckeQ k 𝔫 ψ (primeIdeal0 v₁.1)).restrict (hM v₁.1 v₁.2))
        ((heckeQ k 𝔫 ψ (primeIdeal0 v₂.1)).restrict (hM v₂.1 v₂.2)) := fun v₁ v₂ ↦
    LinearMap.ext fun ⟨c, hc⟩ ↦ Subtype.ext <|
      heckeQ_comm k 𝔫 ψ (primeIdeal0_isPrime v₁.1) (primeIdeal0_isPrime v₂.1) c
  have hsub : ∀ a ∈ heckeAlgebraOn k 𝔫 ψ S M hM, ∀ b ∈ heckeAlgebraOn k 𝔫 ψ S M hM,
      a * b = b * a := fun a ha b hb ↦ by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨v₁, rfl⟩
      induction hb using Algebra.adjoin_induction with
      | mem y hy => rcases hy with ⟨v₂, rfl⟩; exact (hgen v₁ v₂).eq
      | algebraMap r => exact (Algebra.commutes r _).symm
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
      | mul y₁ y₂ _ _ ih₁ ih₂ => rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
    | algebraMap r => exact Algebra.commutes r b
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul, mul_add, ih₁, ih₂]
    | mul x₁ x₂ _ _ ih₁ ih₂ => rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
  exact Subtype.ext (hsub x.1 x.2 y.1 y.2)

/-- `CommRing` instance on `heckeAlgebraOn`. -/
@[instance_reducible]
def commRing_heckeAlgebraOn {R : Type} [CommRing R] (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Rˣ) (S : Set (HeightOneSpectrum (𝓞 F)))
    (M : Submodule R (QExpansion F R))
    (hM : ∀ v ∈ S, ∀ c ∈ M, heckeQ k 𝔫 ψ (primeIdeal0 v) c ∈ M) :
    CommRing (heckeAlgebraOn k 𝔫 ψ S M hM) :=
  { (inferInstance : Ring (heckeAlgebraOn k 𝔫 ψ S M hM)) with
    mul_comm := heckeAlgebraOn_mul_comm k 𝔫 ψ S M hM }

/-- `heckeAlgebraOn` is a finitely generated `R`-module whenever `R` is Noetherian and `M` is a
finitely generated `R`-module.

Proof sketch: `Module.Finite R M` implies `Module.Finite R (Module.End R M)` (since `M` is a
quotient of `Fin n → R` and `Module.End R M` injects into `Fin n → M`), and `heckeAlgebraOn` is a
submodule of `Module.End R M` over the Noetherian ring `R`. -/
theorem moduleFinite_heckeAlgebraOn {R : Type} [CommRing R] [IsNoetherianRing R] (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* Rˣ) (S : Set (HeightOneSpectrum (𝓞 F)))
    (M : Submodule R (QExpansion F R)) [Module.Finite R M]
    (hM : ∀ v ∈ S, ∀ c ∈ M, heckeQ k 𝔫 ψ (primeIdeal0 v) c ∈ M) :
    Module.Finite R (heckeAlgebraOn k 𝔫 ψ S M hM) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  let φ : heckeAlgebraOn k 𝔫 ψ S M hM →ₗ[R] (Fin n → M) :=
    { toFun := fun g i ↦ g.1 (f (Pi.single i 1))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hφ : Function.Injective φ := fun g₁ g₂ h ↦ Subtype.ext <| LinearMap.ext fun m ↦ by
    obtain ⟨w, rfl⟩ := hf m
    have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : R) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hw, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_smul]
    exact congrArg (w i • ·) (congrFun h i)
  have : Module.Finite R (LinearMap.range φ) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range φ))
  exact Module.Finite.equiv (LinearEquiv.ofInjective φ hφ).symm

/-- `heckeAlgebraOn` is `O`-torsion-free whenever `R` is an `O`-torsion-free `O`-algebra.

Proof sketch: `R` is `O`-torsion-free, hence `QExpansion F R` is `O`-torsion-free, hence `M`,
`Module.End R M`, and its submodule `heckeAlgebraOn` are `O`-torsion-free. -/
theorem isTorsionFree_heckeAlgebraOn {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
    [Module.IsTorsionFree O R] (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Rˣ) (S : Set (HeightOneSpectrum (𝓞 F)))
    (M : Submodule R (QExpansion F R))
    (hM : ∀ v ∈ S, ∀ c ∈ M, heckeQ k 𝔫 ψ (primeIdeal0 v) c ∈ M) :
    letI : Module O (heckeAlgebraOn k 𝔫 ψ S M hM) :=
      Module.compHom (heckeAlgebraOn k 𝔫 ψ S M hM) (algebraMap O R)
    Module.IsTorsionFree O (heckeAlgebraOn k 𝔫 ψ S M hM) := by
  refine @Module.IsTorsionFree.mk O (heckeAlgebraOn k 𝔫 ψ S M hM) _ _
    (Module.compHom (heckeAlgebraOn k 𝔫 ψ S M hM) (algebraMap O R))
    fun r hr x y hxy ↦ Subtype.ext <| LinearMap.ext fun m ↦ Subtype.ext <| Prod.ext ?_ ?_
  · ext 𝔪
    have h1 : algebraMap O R r * (x.1 m).1.1 𝔪 = algebraMap O R r * (y.1 m).1.1 𝔪 :=
      congrArg (fun z ↦ ((z.1 m).1).1 𝔪) hxy
    rw [← Algebra.smul_def, ← Algebra.smul_def] at h1
    exact hr.isSMulRegular h1
  · ext cl
    have h1 : algebraMap O R r * (x.1 m).1.2 cl = algebraMap O R r * (y.1 m).1.2 cl :=
      congrArg (fun z ↦ ((z.1 m).1).2 cl) hxy
    rw [← Algebra.smul_def, ← Algebra.smul_def] at h1
    exact hr.isSMulRegular h1

end HeckeAlgebraBasic

section IdempotentLocalization

variable {p : ℕ} [Fact p.Prime]

private theorem span_p_le_of_isMaximal {A : Type*} [CommRing A] [Algebra ℤ_[p] A]
    [Module.Finite ℤ_[p] A] (𝔐 : Ideal A) (h𝔐 : 𝔐.IsMaximal) :
    Ideal.span {(p : A)} ≤ 𝔐 := by
  have hmax : (𝔐.under ℤ_[p]).IsMaximal :=
    @Ideal.isMaximal_under_of_isIntegral_of_isMaximal ℤ_[p] _ A _ _ _ 𝔐 h𝔐
  have hmem : (p : ℤ_[p]) ∈ 𝔐.under ℤ_[p] := by
    rw [IsLocalRing.eq_maximalIdeal hmax, PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span rfl
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
  simpa using Ideal.mem_comap.mp hmem

/-- For a finite `ℤ_[p]`-algebra `A` and a maximal ideal `𝔐` of `A`, there exists `a ∈ A` with
`a ∉ 𝔐` and `a ∈ 𝔐'` for every other maximal ideal `𝔐' ≠ 𝔐`.

Proof sketch: every maximal ideal of `A` contains `(p : A)` (by integrality over `ℤ_[p]`), and
`A ⧸ Ideal.span {(p : A)}` is finite (`finite_quot_span_prime_of_finite`), so `A` has only
finitely many maximal ideals `𝔐'`. The product of all maximal ideals `𝔐' ≠ 𝔐` is not contained in
the prime ideal `𝔐` (as no maximal ideal `𝔐' ≠ 𝔐` is `≤ 𝔐`), giving `a ∉ 𝔐` in every `𝔐' ≠ 𝔐`. -/
theorem exists_sep_of_maximalIdeal {A : Type*} [CommRing A] [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A]
    (𝔐 : Ideal A) (h𝔐 : 𝔐.IsMaximal) :
    ∃ a : A, a ∉ 𝔐 ∧ ∀ 𝔐' : Ideal A, 𝔐'.IsMaximal → 𝔐' ≠ 𝔐 → a ∈ 𝔐' := by
  classical
  let I : Ideal A := Ideal.span {(p : A)}
  have : Finite (A ⧸ I) := finite_quot_span_prime_of_finite (p := p) A
  let f : {𝔐' : Ideal A // 𝔐'.IsMaximal ∧ 𝔐' ≠ 𝔐} → Set (A ⧸ I) :=
    fun 𝔐' ↦ (Ideal.Quotient.mk I) '' (𝔐'.1 : Set A)
  have hf : Function.Injective f := fun 𝔐₁ 𝔐₂ h ↦ Subtype.ext <| Ideal.ext fun x ↦ by
    have h1 := congrArg (fun S ↦ Ideal.Quotient.mk I x ∈ S) h
    have hmem : ∀ 𝔔 : {𝔐' : Ideal A // 𝔐'.IsMaximal ∧ 𝔐' ≠ 𝔐},
        (Ideal.Quotient.mk I x ∈ f 𝔔) ↔ x ∈ 𝔔.1 := fun 𝔔 ↦ by
      refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
      have hdiff : x - y ∈ I := Ideal.Quotient.eq.mp hyx.symm
      simpa using 𝔔.1.add_mem (span_p_le_of_isMaximal 𝔔.1 𝔔.2.1 hdiff) hy
    simpa [hmem] using h1
  have : Finite {𝔐' : Ideal A // 𝔐'.IsMaximal ∧ 𝔐' ≠ 𝔐} := Finite.of_injective f hf
  let S : Finset (Ideal A) := (Set.toFinite {𝔐' : Ideal A | 𝔐'.IsMaximal ∧ 𝔐' ≠ 𝔐}).toFinset
  have hS : ∀ 𝔐' : Ideal A, 𝔐' ∈ S ↔ 𝔐'.IsMaximal ∧ 𝔐' ≠ 𝔐 := fun 𝔐' ↦ by
    simp [S]
  have hnotle : ¬ (∏ 𝔐' ∈ S, 𝔐' ≤ 𝔐) := by
    intro hle
    obtain ⟨𝔐', h𝔐'S, h𝔐'le⟩ := (h𝔐.isPrime.prod_le).mp hle
    obtain ⟨h𝔐'max, h𝔐'ne⟩ := (hS 𝔐').mp h𝔐'S
    exact h𝔐'ne (h𝔐'max.eq_of_le h𝔐.ne_top h𝔐'le)
  obtain ⟨a, ha_prod, ha_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
  refine ⟨a, ha_not, fun 𝔐' h𝔐' hne ↦ ?_⟩
  have hle : S.inf (fun x : Ideal A ↦ x) ≤ 𝔐' := Finset.inf_le ((hS 𝔐').mpr ⟨h𝔐', hne⟩)
  exact hle (Ideal.prod_le_inf ha_prod)

/-- The canonical lifted idempotent `e ∈ A` isolating the local factor at a maximal ideal `𝔐` of
a finite `ℤ_[p]`-algebra `A`, constructed directly via `hidaProjector` on `LinearMap.mulLeft A a`. -/
def idempotentAtMaximal (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [Algebra ℤ_[p] A]
    [Module.Finite ℤ_[p] A] (𝔐 : Ideal A) (h𝔐 : 𝔐.IsMaximal) : A :=
  letI : IsNoetherianRing A := isNoetherianRing_of_finite_padicInt (p := p) A
  letI : IsAdicComplete (Ideal.span {(p : A)}) A := isAdicComplete_span_prime_of_finite (p := p) A
  letI : Finite (A ⧸ Ideal.span {(p : A)}) := finite_quot_span_prime_of_finite (p := p) A
  hidaProjector (Ideal.span {(p : A)}) (finite_quot_pow_smul_top (Ideal.span {(p : A)}))
    (LinearMap.mulLeft A (exists_sep_of_maximalIdeal (p := p) 𝔐 h𝔐).choose) 1

/-- Direct factor `A ⧸ Ideal.span {1 - e}` cut out by an idempotent `e ∈ A`. -/
abbrev idempotentFactor {A : Type*} [CommRing A] (e : A) : Type _ :=
  A ⧸ Ideal.span {1 - e}

/-- `idempotentAtMaximal` is an idempotent lying outside `𝔐` and inside every maximal ideal `𝔐' ≠ 𝔐`.

Proof sketch: `e * e = e` follows from `hidaProjector_idempotent` and `A`-linearity of
`hidaProjector`. For `r = 1`, `hidaProjector_mkQ` gives `e ≡ a ^ N! (mod p A)`. Since `p ∈ 𝔐` and
`p ∈ 𝔐'`, `a ∈ 𝔐'` gives `e ∈ 𝔐'`, while `a ∉ 𝔐` means `a` is a unit in the field `A ⧸ 𝔐`, so
`a ^ N! ∉ 𝔐` and hence `e ∉ 𝔐`. -/
theorem idempotentAtMaximal_spec {A : Type*} [CommRing A] [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A]
    (𝔐 : Ideal A) (h𝔐 : 𝔐.IsMaximal) :
    let e := idempotentAtMaximal p 𝔐 h𝔐
    e * e = e ∧ e ∉ 𝔐 ∧ ∀ 𝔐' : Ideal A, 𝔐'.IsMaximal → 𝔐' ≠ 𝔐 → e ∈ 𝔐' := by
  have : IsNoetherianRing A := isNoetherianRing_of_finite_padicInt (p := p) A
  have : IsAdicComplete (Ideal.span {(p : A)}) A := isAdicComplete_span_prime_of_finite (p := p) A
  have : Finite (A ⧸ Ideal.span {(p : A)}) := finite_quot_span_prime_of_finite (p := p) A
  let I : Ideal A := Ideal.span {(p : A)}
  let hfin := finite_quot_pow_smul_top (M := A) I
  let a := (exists_sep_of_maximalIdeal (p := p) 𝔐 h𝔐).choose
  have ha_not : a ∉ 𝔐 := (exists_sep_of_maximalIdeal (p := p) 𝔐 h𝔐).choose_spec.1
  have ha_other : ∀ 𝔐' : Ideal A, 𝔐'.IsMaximal → 𝔐' ≠ 𝔐 → a ∈ 𝔐' :=
    (exists_sep_of_maximalIdeal (p := p) 𝔐 h𝔐).choose_spec.2
  let E : Module.End A A := hidaProjector I hfin (LinearMap.mulLeft A a)
  change E 1 * E 1 = E 1 ∧ E 1 ∉ 𝔐 ∧ ∀ 𝔐' : Ideal A, 𝔐'.IsMaximal → 𝔐' ≠ 𝔐 → E 1 ∈ 𝔐'
  have hidem : E 1 * E 1 = E 1 := by
    calc E 1 * E 1 = E 1 • E 1 := (smul_eq_mul _ _).symm
      _ = E (E 1 • 1) := (E.map_smul (E 1) 1).symm
      _ = E (E 1) := by rw [smul_eq_mul, mul_one]
      _ = E 1 := hidaProjector_apply_self I hfin (LinearMap.mulLeft A a) 1
  let N := Nat.card (Module.End A (A ⧸ (I ^ 1 • ⊤ : Submodule A A)))
  have hpow_mulLeft : ∀ n : ℕ, ((LinearMap.mulLeft A a) ^ n) 1 = a ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.mulLeft_apply, pow_succ']
  have hdiff : E 1 - a ^ N.factorial ∈ I := by
    have h2 : (I ^ 1 • ⊤ : Submodule A A).mkQ (E 1) =
        (I ^ 1 • ⊤ : Submodule A A).mkQ (a ^ N.factorial) := by
      have h1 := LinearMap.congr_fun (hidaProjector_mkQ I hfin (LinearMap.mulLeft A a) 1) 1
      have h3 := LinearMap.congr_fun (modPowEnd_pow_mkQ I (LinearMap.mulLeft A a) 1 N.factorial) 1
      dsimp only [E, finIdempotent, N] at h1 ⊢
      rw [← hpow_mulLeft N.factorial]
      exact h1.trans h3
    have hmem : E 1 - a ^ N.factorial ∈ (I ^ 1 • ⊤ : Submodule A A) := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
      exact h2
    simpa [pow_one, smul_eq_mul, Ideal.mul_top] using hmem
  refine ⟨hidem, fun hE𝔐 ↦ ?_, fun 𝔐' h𝔐' hne ↦ ?_⟩
  · have hpow_mem : a ^ N.factorial ∈ 𝔐 := by
      have := 𝔐.sub_mem hE𝔐 (span_p_le_of_isMaximal (p := p) 𝔐 h𝔐 hdiff)
      simpa using this
    exact ha_not (h𝔐.isPrime.mem_of_pow_mem N.factorial hpow_mem)
  · have hpow_mem : a ^ N.factorial ∈ 𝔐' :=
      Ideal.pow_mem_of_mem 𝔐' (ha_other 𝔐' h𝔐' hne) N.factorial (Nat.factorial_pos N)
    have hadd := 𝔐'.add_mem (span_p_le_of_isMaximal (p := p) 𝔐' h𝔐' hdiff) hpow_mem
    simpa using hadd

/-- For any idempotent `e ∈ A` (`e * e = e`), `idempotentFactor e` preserves reducedness and
`O`-torsion-freeness (since `A ⧸ (1 - e)` is isomorphic as an `O`-module to `e • A ≤ A` via
`x ↦ e * x`).

Proof sketch: define the `O`-linear injection `idempotentFactor e →ₗ[O] A` induced by `x ↦ e * x`
(kernel is `{x | e * x = 0} = Ideal.span {1 - e}` since `e * (1 - e) = 0` and `e * x = 0 →
x = (1 - e) * x`), which is also a non-unital ring injection (`e * (x * y) = (e * x) * (e * y)`).
Both `IsReduced` and `Module.IsTorsionFree O` pull back along this injection. -/
theorem isReduced_and_torsionFree_idempotentFactor {O A : Type*} [CommRing O] [CommRing A]
    [Algebra O A] {e : A} (he : e * e = e) :
    (IsReduced A → IsReduced (idempotentFactor e)) ∧
      (Module.IsTorsionFree O A → Module.IsTorsionFree O (idempotentFactor e)) := by
  let J : Ideal A := Ideal.span {1 - e}
  have hker : J ≤ LinearMap.ker (LinearMap.mulLeft A e) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker,
      LinearMap.mulLeft_apply, mul_sub, mul_one, he, sub_self]
  let φ : idempotentFactor e →ₗ[A] A := J.liftQ (LinearMap.mulLeft A e) hker
  have hφ_mk : ∀ x : A, φ (Ideal.Quotient.mk J x) = e * x := fun _ ↦ rfl
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [hφ_mk] at hu
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hx : x = x * (1 - e) := by rw [mul_sub, mul_one, mul_comm x e, hu, sub_zero]
    rw [hx]
    exact J.mul_mem_left x (Ideal.subset_span rfl)
  have hφ_mul : ∀ u v : idempotentFactor e, φ (u * v) = φ u * φ v := fun u v ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [← map_mul, hφ_mk, hφ_mk, hφ_mk]
    calc e * (x * y) = (e * e) * (x * y) := by rw [he]
      _ = (e * x) * (e * y) := by ring
  have hφ_pow : ∀ (u : idempotentFactor e) (n : ℕ), 0 < n → φ (u ^ n) = (φ u) ^ n := by
    intro u n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rw [pow_succ, pow_succ, hφ_mul, ih (Nat.pos_of_ne_zero hn0)]
  refine ⟨fun hred ↦ ⟨fun u ⟨n, hn⟩ ↦ ?_⟩, fun htf ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp only [pow_zero] at hn
      rw [← mul_one u, hn, mul_zero]
    · have hpow0 : (φ u) ^ n = 0 := by
        rw [← hφ_pow u n (Nat.pos_of_ne_zero hn0), hn, map_zero]
      exact hφ_inj (by rw [map_zero]; exact hred.eq_zero (φ u) ⟨n, hpow0⟩)
  · exact hφ_inj.moduleIsTorsionFree φ fun r u ↦ by
      rw [← IsScalarTower.algebraMap_smul A r u, map_smul, IsScalarTower.algebraMap_smul]

/-- `idempotentFactor (idempotentAtMaximal p 𝔐 h𝔐)` is a complete local finite `ℤ_[p]`-algebra.

Proof sketch: `1 - e ∈ 𝔐` (since `e * (1 - e) = 0 ∈ 𝔐` and `e ∉ 𝔐`), so `idempotentFactor e` is
nontrivial and `𝔐.map mk` is a maximal ideal. Any maximal ideal `𝔔` of `A` containing `1 - e`
cannot be `≠ 𝔐` (else `e ∈ 𝔔` and `1 - e ∈ 𝔔`, contradiction), so `𝔔 = 𝔐`; hence
`idempotentFactor e` has a unique maximal ideal (`IsLocalRing.of_unique_max_ideal`). Completeness
follows from `IsAdicComplete.of_finite_of_isLocalRing ℤ_[p] _`. -/
theorem isLocalRing_and_complete_idempotentFactor {A : Type*} [CommRing A] [Algebra ℤ_[p] A]
    [Module.Finite ℤ_[p] A] (𝔐 : Ideal A) (h𝔐 : 𝔐.IsMaximal) :
    ∃ hloc : IsLocalRing (idempotentFactor (idempotentAtMaximal p 𝔐 h𝔐)),
      letI := hloc
      IsAdicComplete (IsLocalRing.maximalIdeal (idempotentFactor (idempotentAtMaximal p 𝔐 h𝔐)))
        (idempotentFactor (idempotentAtMaximal p 𝔐 h𝔐)) := by
  obtain ⟨he, he_not, he_other⟩ := idempotentAtMaximal_spec (p := p) 𝔐 h𝔐
  let e := idempotentAtMaximal p 𝔐 h𝔐
  let I : Ideal A := Ideal.span {1 - e}
  let mk : A →+* idempotentFactor e := Ideal.Quotient.mk I
  have h1e_mem : 1 - e ∈ 𝔐 := by
    have hmul : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
    have h0 : e * (1 - e) ∈ 𝔐 := hmul.symm ▸ 𝔐.zero_mem
    exact (h𝔐.isPrime.mem_or_mem h0).resolve_left he_not
  have hI_le : I ≤ 𝔐 := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact h1e_mem
  have hcomap_map : (𝔐.map mk).comap mk = 𝔐 := by
    dsimp [mk]
    rw [Ideal.comap_map_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hI_le]
  have hmax_map : (𝔐.map mk).IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 ↦ h𝔐.ne_top ((Ideal.eq_top_iff_one 𝔐).mpr ?_), fun K x hK hx_not hxK ↦ ?_⟩
    · have : mk 1 ∈ 𝔐.map mk := by simpa using h1
      rwa [← Ideal.mem_comap, hcomap_map] at this
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      have ha_not : a ∉ 𝔐 := fun ha ↦ hx_not (Ideal.mem_map_of_mem mk ha)
      have h𝔐_lt : 𝔐 < K.comap mk := lt_of_le_of_ne
        (fun y hy ↦ Ideal.mem_comap.mpr (hK (Ideal.mem_map_of_mem mk hy)))
        (fun h ↦ ha_not (h ▸ Ideal.mem_comap.mpr hxK))
      have htop : K.comap mk = ⊤ := by_contra fun hne ↦ h𝔐_lt.ne (h𝔐.eq_of_le hne h𝔐_lt.le)
      have h1 : (1 : A) ∈ K.comap mk := htop ▸ Submodule.mem_top
      simpa using Ideal.mem_comap.mp h1
  have hloc : IsLocalRing (idempotentFactor e) := by
    refine IsLocalRing.of_unique_max_ideal ⟨𝔐.map mk, hmax_map, fun J hJ ↦ ?_⟩
    have hJc_max : (J.comap mk).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective mk Ideal.Quotient.mk_surjective
    have hJc_eq : J.comap mk = 𝔐 := by
      by_contra hne
      have he_mem : e ∈ J.comap mk := he_other (J.comap mk) hJc_max hne
      have h1e_memJ : 1 - e ∈ J.comap mk := Ideal.mem_comap.mpr <| by
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)]
        exact J.zero_mem
      have h1 : (1 : A) ∈ J.comap mk := by simpa using (J.comap mk).add_mem he_mem h1e_memJ
      exact hJc_max.ne_top ((Ideal.eq_top_iff_one (J.comap mk)).mpr h1)
    rw [← Ideal.map_comap_of_surjective mk Ideal.Quotient.mk_surjective J, hJc_eq]
  have := hloc
  have : Module.Finite ℤ_[p] (idempotentFactor e) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ_[p] I).toLinearMap
      Ideal.Quotient.mk_surjective
  exact ⟨hloc, IsAdicComplete.of_finite_of_isLocalRing ℤ_[p] (idempotentFactor e)⟩

/-- Any ring hom `f : A →+* B` into a local ring `B` sends an idempotent `e` with `f e ≠ 0` to `1`. -/
theorem map_idempotent_eq_one_of_isLocalRing {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing B] (f : A →+* B) {e : A} (he : e * e = e) (hne : f e ≠ 0) :
    f e = 1 := by
  have hmul : f e * (1 - f e) = 0 := by rw [mul_sub, mul_one, ← map_mul, he, sub_self]
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (f e) with hu | hu
  · exact (sub_eq_zero.mp (hu.mul_right_eq_zero.mp hmul)).symm
  · exact absurd (hu.mul_left_eq_zero.mp hmul) hne

end IdempotentLocalization

end Lib.BrumerStark
