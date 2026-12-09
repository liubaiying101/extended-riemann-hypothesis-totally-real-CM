module

public import Mathlib.RingTheory.RegularLocalRing.Defs
import Lib.HilbertModularForms.Silliman.Dyadic.OpusLambdaDVR
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.TypeStar

/-!
# `p`-Group-Invariant DVR Functionals (`D₂`-Invariant `λ`)

Let `O` be a DVR with finite residue field of characteristic `p`, `G` a finite `p`-group acting
`O`-linearly on `V` through `T`, `M ⊆ V` a finitely generated `T`-stable `O`-submodule and `x ∉ M`.

* `exists_fixed_dual_of_isPGroup`: a `p`-group acting linearly on a finite-dimensional vector
  space over a finite field of characteristic `p` fixes a nonzero functional vanishing on any
  proper stable subspace.
* `notMem_sup_span_sub_of_isPGroup`: `x ∉ M ⊔ span_O {T g x - x}` (Nakayama + fixed points).
* `exists_invariant_dvr_functional`: a functional `λ / c` with `λ x / c = 1`,
  `λ (T g x) / c ∈ 1 + 𝔪` and `λ M / c ⊆ 𝔪`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

open IsLocalRing
open scoped Pointwise

section FixedDual

/-- A finite `p`-group acting linearly on a finite-dimensional vector space `U` over a finite
field of characteristic `p` fixes a nonzero functional vanishing on a proper stable subspace. -/
theorem exists_fixed_dual_of_isPGroup {k U G : Type*} [Field k] [Finite k] {p : ℕ}
    [hp : Fact p.Prime] [CharP k p] [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    [Group G] (hG : IsPGroup p G) (ρ : G →* Module.End k U) (U₀ : Submodule k U)
    (hU₀ : U₀ ≠ ⊤) (hstab : ∀ g, ∀ u ∈ U₀, ρ g u ∈ U₀) :
    ∃ φ : Module.Dual k U, φ ≠ 0 ∧ (∀ u ∈ U₀, φ u = 0) ∧ ∀ g u, φ (ρ g u) = φ u := by
  classical
  let W := U₀.dualAnnihilator
  have hmapW (g : G) (φ : Module.Dual k U) (hφ : φ ∈ W) : φ ∘ₗ ρ g ∈ W := by
    rw [Submodule.mem_dualAnnihilator] at hφ ⊢
    exact fun u hu ↦ hφ _ (hstab g u hu)
  let act : MulAction G W :=
    { smul := fun g φ ↦ ⟨φ.1 ∘ₗ ρ g⁻¹, hmapW _ _ φ.2⟩
      one_smul := fun φ ↦ Subtype.ext <| LinearMap.ext fun u ↦ by
        change φ.1 (ρ 1⁻¹ u) = φ.1 u
        rw [inv_one, map_one, one_apply_eq_self]
      mul_smul := fun g h φ ↦ Subtype.ext <| LinearMap.ext fun u ↦ by
        change φ.1 (ρ (g * h)⁻¹ u) = φ.1 (ρ h⁻¹ (ρ g⁻¹ u))
        rw [mul_inv_rev, map_mul, mul_apply_eq_comp] }
  have hsmul (g : G) (φ : W) (u : U) : (g • φ).1 u = φ.1 (ρ g⁻¹ u) := rfl
  have : Finite W := Module.finite_of_finite k
  have hW_ne : W ≠ ⊥ := by
    rw [Ne, Submodule.dualAnnihilator_eq_bot_iff]; exact hU₀
  have := Fintype.ofFinite k
  have := Fintype.ofFinite W
  have hpk : p ∣ Fintype.card k :=
    (CharP.cast_eq_zero_iff k p _).mp (FiniteField.cast_card_eq_zero k)
  have hr : Module.finrank k W ≠ 0 := fun h ↦ hW_ne (Submodule.finrank_eq_zero.mp h)
  have hpW : p ∣ Nat.card W := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := k)]
    exact dvd_pow hpk hr
  obtain ⟨φ, hφ, hne⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point W hpW
    (a := 0) (fun g ↦ Subtype.ext <| LinearMap.ext fun u ↦ rfl)
  refine ⟨φ.1, fun h0 ↦ hne (Subtype.ext h0.symm),
    (Submodule.mem_dualAnnihilator _).mp φ.2, fun g u ↦ ?_⟩
  have h := congrArg (fun ψ : W ↦ ψ.1 u) (hφ g⁻¹)
  simpa only [hsmul, inv_inv] using h

end FixedDual

section InvariantDescent

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- **Invariant descent:** if a finite `p`-group `G` acts through `T` on `V`, `M` is a finitely
generated `T`-stable `O`-submodule (residue field finite of characteristic `p`) and `x ∉ M`, then
`x ∉ M ⊔ span_O {T g x - x}`. -/
theorem notMem_sup_span_sub_of_isPGroup {p : ℕ} [Fact p.Prime]
    [Finite (ResidueField O)] [CharP (ResidueField O) p]
    {V : Type*} [AddCommGroup V] [Module O V] {G : Type*} [Group G] [Fintype G]
    (hG : IsPGroup p G) (T : G →* Module.End O V) (M : Submodule O V) (hMfg : M.FG)
    (hM : ∀ g, ∀ m ∈ M, T g m ∈ M) {x : V} (hx : x ∉ M) :
    x ∉ M ⊔ Submodule.span O (Set.range fun g ↦ T g x - x) := by
  classical
  intro hmem
  let N : Submodule O V := M ⊔ Submodule.span O (Set.range fun g ↦ T g x)
  have hxN : x ∈ N := Submodule.mem_sup_right (Submodule.subset_span ⟨1, by simp⟩)
  have hNfg : N.FG := hMfg.sup (Submodule.fg_span (Set.finite_range _))
  have hN (g : G) : ∀ n ∈ N, T g n ∈ N := by
    have hle : N ≤ N.comap (T g) := sup_le (fun m hm ↦ Submodule.mem_sup_left (hM g m hm))
      (Submodule.span_le.mpr (by
        rintro _ ⟨h, rfl⟩
        exact Submodule.mem_sup_right (Submodule.subset_span
          ⟨g * h, by simp only [map_mul, mul_apply_eq_comp]⟩)))
    exact fun n hn ↦ hle hn
  have : Module.Finite O N := Module.Finite.iff_fg.mpr hNfg
  let _ : Module (ResidueField O) (N ⧸ (maximalIdeal O • ⊤ : Submodule O N)) :=
    inferInstanceAs (Module (O ⧸ maximalIdeal O) (N ⧸ (maximalIdeal O • ⊤ : Submodule O N)))
  have : IsScalarTower O (ResidueField O) (N ⧸ (maximalIdeal O • ⊤ : Submodule O N)) :=
    inferInstanceAs
      (IsScalarTower O (O ⧸ maximalIdeal O) (N ⧸ (maximalIdeal O • ⊤ : Submodule O N)))
  have : FiniteDimensional (ResidueField O) (N ⧸ (maximalIdeal O • ⊤ : Submodule O N)) :=
    inferInstanceAs
      (Module.Finite (O ⧸ maximalIdeal O) (N ⧸ (maximalIdeal O • ⊤ : Submodule O N)))
  let TN (g : G) : N →ₗ[O] N := (T g).restrict (hN g)
  have hTN (g : G) (n : N) : (TN g n : V) = T g n := rfl
  have hP (g : G) : (maximalIdeal O • ⊤ : Submodule O N) ≤
      (maximalIdeal O • ⊤ : Submodule O N).comap (TN g) :=
    Submodule.smul_le.mpr fun r hr n _ ↦ by
      rw [Submodule.mem_comap, map_smul]; exact Submodule.smul_mem_smul hr Submodule.mem_top
  have hsurj : Function.Surjective (algebraMap O (ResidueField O)) := residue_surjective
  let ρf (g : G) : Module.End (ResidueField O) (N ⧸ (maximalIdeal O • ⊤ : Submodule O N)) :=
    LinearMap.extendScalarsOfSurjective hsurj (Submodule.mapQ _ _ (TN g) (hP g))
  have hρf (g : G) (n : N) : ρf g (Submodule.Quotient.mk n) = Submodule.Quotient.mk (TN g n) :=
    rfl
  let ρ : G →* Module.End (ResidueField O) (N ⧸ (maximalIdeal O • ⊤ : Submodule O N)) :=
    { toFun := ρf
      map_one' := LinearMap.ext fun u ↦ by
        obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ u
        rw [hρf, one_apply_eq_self]
        congr 1; ext; rw [hTN, map_one, one_apply_eq_self]
      map_mul' := fun g h ↦ LinearMap.ext fun u ↦ by
        obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ u
        rw [mul_apply_eq_comp, hρf, hρf, hρf]
        congr 1; ext; rw [hTN, hTN, hTN, map_mul, mul_apply_eq_comp] }
  let C : Submodule O N := M.comap N.subtype
  let U₀ : Submodule (ResidueField O) (N ⧸ (maximalIdeal O • ⊤ : Submodule O N)) :=
    Submodule.span _ (Submodule.mkQ _ '' (C : Set N))
  have hstab (g : G) : ∀ u ∈ U₀, ρ g u ∈ U₀ := by
    have hle : U₀ ≤ U₀.comap (ρ g) := Submodule.span_le.mpr (by
      rintro _ ⟨n, hn, rfl⟩
      refine Submodule.subset_span ⟨TN g n, ?_, (hρf g n).symm⟩
      exact hM g _ hn)
    exact fun u hu ↦ hle hu
  have hjac : maximalIdeal O ≤ Ring.jacobson O := by
    rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  have hU₀ : U₀ ≠ ⊤ := by
    intro htop
    have hNM : N ≤ M := by
      refine Submodule.le_of_le_smul_of_le_jacobson hNfg hjac fun n hn ↦ ?_
      have hmem' : (Submodule.Quotient.mk ⟨n, hn⟩ :
          N ⧸ (maximalIdeal O • ⊤ : Submodule O N)) ∈ U₀.restrictScalars O := by
        rw [htop]; trivial
      rw [Submodule.restrictScalars_span O _ hsurj, ← Submodule.map_coe, Submodule.span_eq]
        at hmem'
      obtain ⟨c, hc, hceq⟩ := hmem'
      have hdiff : (⟨n, hn⟩ - c : N) ∈ (maximalIdeal O • ⊤ : Submodule O N) :=
        (Submodule.Quotient.eq _).mp hceq.symm
      have hdiffV : ((⟨n, hn⟩ - c : N) : V) ∈ maximalIdeal O • N := by
        have := Submodule.mem_map_of_mem (f := N.subtype) hdiff
        rwa [Submodule.map_smul'', Submodule.map_subtype_top] at this
      have hn_eq : n = (c : V) + ((⟨n, hn⟩ - c : N) : V) := by
        rw [Submodule.coe_sub]; abel
      rw [hn_eq]
      exact Submodule.add_mem_sup hc hdiffV
    exact hx (hNM hxN)
  obtain ⟨φ, hφ0, hφU, hφinv⟩ := exists_fixed_dual_of_isPGroup hG ρ U₀ hU₀ hstab
  let ψ : N →ₗ[O] ResidueField O := (φ.restrictScalars O) ∘ₗ Submodule.mkQ _
  have hψ (n : N) : ψ n = φ (Submodule.Quotient.mk n) := rfl
  have hψM (n : N) (hn : (n : V) ∈ M) : ψ n = 0 :=
    hφU _ (Submodule.subset_span ⟨n, hn, rfl⟩)
  have hψT (g : G) (n : N) : ψ (TN g n) = ψ n := by
    rw [hψ, hψ, ← hρf]; exact hφinv g _
  let xN : N := ⟨x, hxN⟩
  have hψx : ψ xN = 0 := by
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun O).mp hz
    let s : N := ∑ g, c g • (TN g xN - xN)
    have hs : (s : V) = z := by
      rw [← hc, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Submodule.coe_smul, Submodule.coe_sub, hTN]
    have hm : ((xN - s : N) : V) ∈ M := by
      rw [Submodule.coe_sub, hs]
      change x - z ∈ M
      rw [← hyz, add_sub_cancel_right]; exact hy
    have hdec : xN = (xN - s) + s := (sub_add_cancel _ _).symm
    have h1 : ψ s = 0 := by
      simp only [s, map_sum, map_smul, map_sub, hψT, sub_self, smul_zero, Finset.sum_const_zero]
    rw [hdec, map_add, hψM _ hm, h1, add_zero]
  have hψ0 (n : N) : ψ n = 0 := by
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp n.2
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun O).mp hz
    let s : N := ∑ g, d g • TN g xN
    have hs : (s : V) = z := by
      rw [← hd, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Submodule.coe_smul, hTN]
    have hm : ((n - s : N) : V) ∈ M := by
      rw [Submodule.coe_sub, hs, ← hyz, add_sub_cancel_right]; exact hy
    have hdec : n = (n - s) + s := (sub_add_cancel _ _).symm
    have h1 : ψ s = 0 := by
      simp only [s, map_sum, map_smul, hψT, hψx, smul_zero, Finset.sum_const_zero]
    rw [hdec, map_add, hψM _ hm, h1, add_zero]
  apply hφ0
  refine LinearMap.ext fun u ↦ ?_
  obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  rw [← hψ, hψ0, LinearMap.zero_apply]

/-- **`p`-group-invariant DVR functional (`D₂`-invariant `λ`):** under the hypotheses of
`exists_dvr_functional_of_notMem_span`, with a finite `p`-group `G` acting through `T` and
stabilizing `M`, the functional can be chosen with `λ (T g x) / c ∈ 1 + 𝔪` for every `g`. -/
theorem exists_invariant_dvr_functional {p : ℕ} [Fact p.Prime]
    [Finite (ResidueField O)] [CharP (ResidueField O) p]
    {ι : Type*} [Fintype ι] {G : Type*} [Group G] [Fintype G] (hG : IsPGroup p G)
    (T : G →* Module.End O (ι → FractionRing O))
    (M : Submodule O (ι → FractionRing O)) [Module.Finite O M]
    (hM : ∀ g, ∀ m ∈ M, T g m ∈ M) {x : ι → FractionRing O} (hx_not : x ∉ M)
    (hx_tors : ∃ r : O, r ≠ 0 ∧ (algebraMap O (FractionRing O) r) • x ∈ M) :
    ∃ (μ : ι → FractionRing O) (c : FractionRing O), c ≠ 0 ∧
      (∑ i, μ i * x i) / c = 1 ∧
      (∀ g, ∃ a ∈ maximalIdeal O,
        (∑ i, μ i * T g x i) / c = 1 + algebraMap O (FractionRing O) a) ∧
      ∀ m ∈ M, ∃ a ∈ maximalIdeal O,
        (∑ i, μ i * m i) / c = algebraMap O (FractionRing O) a := by
  have hMfg : M.FG := Module.Finite.iff_fg.mp ‹_›
  let M' := M ⊔ Submodule.span O (Set.range fun g ↦ T g x - x)
  have : Module.Finite O M' :=
    Module.Finite.iff_fg.mpr (hMfg.sup (Submodule.fg_span (Set.finite_range _)))
  have hnot := notMem_sup_span_sub_of_isPGroup hG T M hMfg hM hx_not
  obtain ⟨r, hr0, hr⟩ := hx_tors
  obtain ⟨μ, c, hc0, h1, hm⟩ :=
    exists_dvr_functional_of_notMem_span M' hnot ⟨r, hr0, Submodule.mem_sup_left hr⟩
  refine ⟨μ, c, hc0, h1, fun g ↦ ?_, fun m hm' ↦ hm m (Submodule.mem_sup_left hm')⟩
  obtain ⟨a, ha, hae⟩ :=
    hm (T g x - x) (Submodule.mem_sup_right (Submodule.subset_span ⟨g, rfl⟩))
  refine ⟨a, ha, ?_⟩
  rw [← hae, ← h1, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.sub_apply]; ring

end InvariantDescent

end Lib.HilbertModularForms.Silliman.Dyadic
