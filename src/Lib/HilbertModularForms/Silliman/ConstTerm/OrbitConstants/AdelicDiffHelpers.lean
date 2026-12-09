module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.AdelicCoords
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.DetCongruence
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.OrbitTorsionMatch
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.DeltaIso
import Mathlib.Tactic.Ring

/-!
# Adelic Congruence Helpers and Fiber Section Pullback (`Constants/AdelicDiffHelpers`)

1. `adelic_diff_mem_of_dvd_two_mul_lcm`: proves the `hdiff` hypothesis of
   `theta_j_eq_pullSection_of_adelic_diff` for any `M_tor`-torsion vector with `M_tor ∣ 2 * orbitMLcm M`.
2. `adelic_diff_mem_of_muTorsRep`: proves `hdiff` for `![0, muTorsRep t]` using `u' ∈ K1 𝔫` and
   the row-1 congruence `H₁ ≡ diag(d_inv, 1) * M_mat mod 𝔫`.
3. `pullSection_fiberSections`: `hbc.pullSection (X.fiberSections (X.ηU τ) ω) = X.fiberSections (specMap σ ≫ X.ηU τ) ω`.
4. `rm_fiber_hasConstFunctions_sigma`: `HasConstFunctions (X.fiber (specMap σ ≫ X.ηU τ)).hom`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  Limits MonoidalCategory NumberField Over TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  New New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section AdelicDiffHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- If `M_tor ∣ 2 * orbitMLcm M` and `M_tor • w ∈ Λ_{c_q}`, then
`toAdel w ᵥ* (u' * (H₁ - M_mat) * u'⁻¹)` is adelically integral. -/
theorem adelic_diff_mem_of_dvd_two_mul_lcm (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c_q : NarrowClassGroup F)
    {u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu' : u' ∈ K1 𝔫)
    (M_mat : Matrix (Fin 2) (Fin 2) (𝓞 F)) {H₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hH₁_int : ∀ i j : Fin 2, H₁ i j ∈ integralAdeles (𝓞 F) F)
    (hH₁_2M : ∀ i j : Fin 2,
      (⟨_, hH₁_int i j⟩ - algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (M_mat i j) :
        integralAdeles (𝓞 F) F) ∈
        completedIdeal F (natIdeal F (mul_ne_zero two_ne_zero (orbitMLcm_ne_zero M))).1)
    {M_tor : ℕ} (hM_tor : M_tor ≠ 0) (hM_dvd : M_tor ∣ 2 * orbitMLcm M) {w : Fin 2 → F}
    (hw : (M_tor : F) • w ∈ polarizationLattice (P.t c_q : FractionalIdeal (𝓞 F)⁰ F)) (i : Fin 2) :
    (toAdel P c_q w ᵥ*
      (((u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
        (H₁ - M_mat.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F])) *
        ((u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]))) i ∈
      integralAdeles (𝓞 F) F := by
  obtain ⟨hu'_int, hu'_inv_int, -, -⟩ := mem_level1_iff.mp hu'
  have hle : (natIdeal F (mul_ne_zero two_ne_zero (orbitMLcm_ne_zero M))).1 ≤
      (natIdeal F hM_tor).1 := by
    obtain ⟨q, hq⟩ := hM_dvd
    dsimp [natIdeal]
    rw [Ideal.span_singleton_le_iff_mem, hq, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  let U : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] := (u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
  let U_inv : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] := (u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
  let D (r k : Fin 2) : integralAdeles (𝓞 F) F :=
    ∑ a : Fin 2, ∑ b : Fin 2,
      ⟨U r a, hu'_int r a⟩ *
        (⟨H₁ a b, hH₁_int a b⟩ - algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (M_mat a b)) *
        ⟨U_inv b k, hu'_inv_int b k⟩
  have hD_mem (r k : Fin 2) : D r k ∈ completedIdeal F (natIdeal F hM_tor).1 :=
    Ideal.sum_mem _ fun a _ ↦ Ideal.sum_mem _ fun b _ ↦
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (completedIdeal_mono F hle (hH₁_2M a b)))
  have hD_coe (r k : Fin 2) :
      (D r k : 𝔸ᶠ[𝓞 F, F]) = (U * (H₁ - M_mat.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F])) * U_inv) r k := by
    have hsum : (D r k : 𝔸ᶠ[𝓞 F, F]) =
        (U r 0 * (H₁ 0 0 - algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (M_mat 0 0)) * U_inv 0 k +
         U r 0 * (H₁ 0 1 - algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (M_mat 0 1)) * U_inv 1 k) +
        (U r 1 * (H₁ 1 0 - algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (M_mat 1 0)) * U_inv 0 k +
         U r 1 * (H₁ 1 1 - algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (M_mat 1 1)) * U_inv 1 k) := by
      dsimp only [D]; simp only [Fin.sum_univ_two]; rfl
    rw [hsum]
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.map_apply, Fin.sum_univ_two]
    ring
  have hw_ad := (mem_polarizationLattice_iff_toAdel P c_q _).mp hw
  have hM_ne : algebraMap F 𝔸ᶠ[𝓞 F, F] ((M_tor : F)⁻¹) * algebraMap F 𝔸ᶠ[𝓞 F, F] (M_tor : F) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM_tor), map_one]
  have hterm (r : Fin 2) :
      toAdel P c_q w r * (U * (H₁ - M_mat.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F])) * U_inv) r i ∈
        integralAdeles (𝓞 F) F := by
    have heq : toAdel P c_q w r * (U * (H₁ - M_mat.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F])) * U_inv) r i =
        algebraMap F 𝔸ᶠ[𝓞 F, F] ((M_tor : F)⁻¹) *
          ((⟨toAdel P c_q ((M_tor : F) • w) r, hw_ad r⟩ * D r i : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) := by
      rw [MulMemClass.coe_mul, hD_coe]; dsimp only
      rw [toAdel_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_assoc, hM_ne, one_mul]
    rw [heq]
    exact div_nat_mul_mem_integralAdeles_of_mem_completedIdeal hM_tor
      (Ideal.mul_mem_left _ _ (hD_mem r i))
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  exact add_mem (hterm 0) (hterm 1)

omit [NumberField.IsTotallyReal F] in
/-- Multiplying an element of `completedIdeal F 𝔫.1` by `ϖ_{c_q}⁻¹ * muTorsRep t` lands in `integralAdeles`. -/
lemma completedIdeal_mul_muTorsRep_mem (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c_q : NarrowClassGroup F) (t : MuTorsIdx P 𝔫 c_q) {z : integralAdeles (𝓞 F) F}
    (hz : z ∈ completedIdeal F 𝔫.1) :
    (z : 𝔸ᶠ[𝓞 F, F]) *
      ((((P.ϖ c_q)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (muTorsRep t)) ∈
      integralAdeles (𝓞 F) F := by
  have hle : (FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F) *
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (muTorsRep t) ≤
      (periodIdeal P c_q : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [FractionalIdeal.mul_le]
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hx
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hy
    rw [Algebra.smul_def, mul_left_comm]
    have h1 : (a : F) * muTorsRep t ∈ (periodIdeal P c_q : FractionalIdeal (𝓞 F)⁰ F) := by
      have hm : (a : F) * muTorsRep t ∈ muTorsFracIdeal P c_q := muTorsRep_mem P 𝔫 c_q t a ha
      simpa only [muTorsFracIdeal, periodIdeal, coe_polarizationCoordinateIdeal] using hm
    exact Submodule.smul_mem _ r h1
  let I_n : (FractionalIdeal (𝓞 F)⁰ F)ˣ := FractionalIdeal.mk0 F 𝔫
  have hmt : muTorsRep t ∈
      (((I_n⁻¹ * periodIdeal P c_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
        FractionalIdeal (𝓞 F)⁰ F)) := by
    have hle' : ((I_n⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) *
        ((I_n : FractionalIdeal (𝓞 F)⁰ F) *
          FractionalIdeal.spanSingleton (𝓞 F)⁰ (muTorsRep t)) ≤
        ((I_n⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) *
          (periodIdeal P c_q : FractionalIdeal (𝓞 F)⁰ F) :=
      FractionalIdeal.mul_le.mpr fun a ha b hb ↦ FractionalIdeal.mul_mem_mul ha (hle hb)
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hle'
    exact hle' (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ (muTorsRep t))
  obtain ⟨t_n, ht_n⟩ := toFractionalIdeal_surjective (K := F) I_n
  have h𝔫_ne : 𝔫.1 ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp 𝔫.2
  have hz_mem : (((t_n⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (z : 𝔸ᶠ[𝓞 F, F])) ∈ integralAdeles (𝓞 F) F :=
    (mem_finiteAdelicIdeal_iff t_n ht_n).mp
      ((coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫_ne z).mpr hz)
  have hmt_mem : (((t_n⁻¹ * P.ϖ c_q)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
      algebraMap F 𝔸ᶠ[𝓞 F, F] (muTorsRep t) ∈ integralAdeles (𝓞 F) F :=
    (mem_finiteAdelicIdeal_iff (t_n⁻¹ * P.ϖ c_q)
        (by rw [map_mul, map_inv, ht_n, P.toFractionalIdeal_ϖ]; rfl)).mp
      ((algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr hmt)
  have hprod := mul_mem hz_mem hmt_mem
  have heq : ((((t_n⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (z : 𝔸ᶠ[𝓞 F, F])) *
        ((((t_n⁻¹ * P.ϖ c_q)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
          algebraMap F 𝔸ᶠ[𝓞 F, F] (muTorsRep t))) =
      (z : 𝔸ᶠ[𝓞 F, F]) *
        ((((P.ϖ c_q)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (muTorsRep t)) := by
    simp only [mul_inv_rev, inv_inv, Units.val_mul]
    calc (((t_n⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (z : 𝔸ᶠ[𝓞 F, F])) *
          ((((P.ϖ c_q)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (t_n : 𝔸ᶠ[𝓞 F, F]) *
            algebraMap F 𝔸ᶠ[𝓞 F, F] (muTorsRep t))
        = ((((t_n⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (t_n : 𝔸ᶠ[𝓞 F, F])) *
            ((z : 𝔸ᶠ[𝓞 F, F]) *
              ((((P.ϖ c_q)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
                algebraMap F 𝔸ᶠ[𝓞 F, F] (muTorsRep t)))) := by ring
      _ = _ := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rwa [heq] at hprod

omit [NumberField.IsTotallyReal F] in
/-- For `t : MuTorsIdx P 𝔫 c_q`, `toAdel ![0, muTorsRep t] ᵥ* (u' * (H₁ - M_mat) * u'⁻¹)` is integral. -/
theorem adelic_diff_mem_of_muTorsRep (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c_q : NarrowClassGroup F) {u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu' : u' ∈ K1 𝔫)
    (M_mat : Matrix (Fin 2) (Fin 2) (𝓞 F)) (d_inv : 𝓞 F) {H₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hH₁_int : ∀ i j : Fin 2, H₁ i j ∈ integralAdeles (𝓞 F) F)
    (hH₁_n : ∀ i j : Fin 2,
      (⟨_, hH₁_int i j⟩ - algebraMap (𝓞 F) (integralAdeles (𝓞 F) F)
        ((Matrix.diagonal ![d_inv, 1] * M_mat) i j) : integralAdeles (𝓞 F) F) ∈
        completedIdeal F 𝔫.1)
    (t : MuTorsIdx P 𝔫 c_q) (i : Fin 2) :
    (toAdel P c_q ![0, muTorsRep t] ᵥ*
      (((u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
        (H₁ - M_mat.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F])) *
        ((u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]))) i ∈
      integralAdeles (𝓞 F) F := by
  obtain ⟨hu'_int, hu'_inv_int, hu'_10, hu'_11⟩ := mem_level1_iff.mp hu'
  let Δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] := H₁ - M_mat.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F])
  let U : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] := (u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
  let U_inv : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] := (u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
  let y_t : 𝔸ᶠ[𝓞 F, F] :=
    (((P.ϖ c_q)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (muTorsRep t)
  have hΔ_int (a b : Fin 2) : Δ a b ∈ integralAdeles (𝓞 F) F :=
    sub_mem (hH₁_int a b) ((integralAdeles (𝓞 F) F).algebraMap_mem _)
  have h_eu0 : U 1 0 * y_t ∈ integralAdeles (𝓞 F) F :=
    completedIdeal_mul_muTorsRep_mem P 𝔫 c_q t hu'_10
  have h_eu1 : (U 1 1 - 1) * y_t ∈ integralAdeles (𝓞 F) F := by
    have h1 := completedIdeal_mul_muTorsRep_mem P 𝔫 c_q t hu'_11
    rwa [AddSubgroupClass.coe_sub, OneMemClass.coe_one] at h1
  have h_row1 (b : Fin 2) : Δ 1 b * y_t ∈ integralAdeles (𝓞 F) F := by
    have h1b : (Matrix.diagonal ![d_inv, 1] * M_mat) 1 b = M_mat 1 b := by
      simp [Matrix.diagonal_mul]
    have hmem : (⟨H₁ 1 b, hH₁_int 1 b⟩ - algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (M_mat 1 b) :
        integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1 := by
      rw [← h1b]; exact hH₁_n 1 b
    have h1 := completedIdeal_mul_muTorsRep_mem P 𝔫 c_q t hmem
    rwa [AddSubgroupClass.coe_sub, Subalgebra.coe_algebraMap] at h1
  have hmid (b : Fin 2) : ((toAdel P c_q ![0, muTorsRep t] ᵥ* U) ᵥ* Δ) b ∈ integralAdeles (𝓞 F) F := by
    have heq : ((toAdel P c_q ![0, muTorsRep t] ᵥ* U) ᵥ* Δ) b =
        (U 1 0 * y_t) * Δ 0 b + ((U 1 1 - 1) * y_t) * Δ 1 b + (Δ 1 b * y_t) := by
      simp only [toAdel, y_t, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero, zero_mul, zero_add]
      ring
    rw [heq]
    exact add_mem (add_mem (mul_mem h_eu0 (hΔ_int 0 b)) (mul_mem h_eu1 (hΔ_int 1 b))) (h_row1 b)
  change (toAdel P c_q ![0, muTorsRep t] ᵥ* (U * Δ * U_inv)) i ∈ integralAdeles (𝓞 F) F
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  let mid : Fin 2 → 𝔸ᶠ[𝓞 F, F] := (toAdel P c_q ![0, muTorsRep t] ᵥ* U) ᵥ* Δ
  change (mid ᵥ* U_inv) i ∈ integralAdeles (𝓞 F) F
  rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  exact add_mem (mul_mem (hmid 0) (hu'_inv_int 0 i)) (mul_mem (hmid 1) (hu'_inv_int 1 i))

/-- Base-change pullback sends `X.fiberSections (X.ηU τ) ω` to `X.fiberSections (specMap σ ≫ X.ηU τ) ω`. -/
lemma pullSection_fiberSections
    {P0 : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P0 p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P0 e (r * r * n))] [Finite (RMLevelIndex P0 e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P0 he hn hr hr1 i ιO} (X : RMConcreteFamily P0 he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) (σ : ℂ ≃+* ℂ) (ω : RMLevelIndex P0 e (r ^ i * (r * r * n))) :
    (rmConcreteFamily_fiberMap_isGroupBaseChange X
        (rfl : specMap σ.toRingHom ≫ X.ηU τ = specMap σ.toRingHom ≫ X.ηU τ)).pullSection
        (X.fiberSections (X.ηU τ) ω) =
      X.fiberSections (specMap σ.toRingHom ≫ X.ηU τ) ω := by
  let hbc := rmConcreteFamily_fiberMap_isGroupBaseChange X
    (rfl : specMap σ.toRingHom ≫ X.ηU τ = specMap σ.toRingHom ≫ X.ηU τ)
  let c1 := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)
  let c2 := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (specMap σ.toRingHom ≫ X.ηU τ)
  apply c2.pointEquiv.injective
  apply OverMorphism.ext
  change (hbc.pullSection (X.fiberSections (X.ηU τ) ω)).left ≫
      (X.toFamily (specMap σ.toRingHom ≫ X.ηU τ)).left =
    (X.fiberSections (specMap σ.toRingHom ≫ X.ηU τ) ω).left ≫
      (X.toFamily (specMap σ.toRingHom ≫ X.ηU τ)).left
  have hfm : (X.fiberMap (rfl : specMap σ.toRingHom ≫ X.ηU τ = specMap σ.toRingHom ≫ X.ηU τ)).left ≫
      (X.toFamily (X.ηU τ)).left = (X.toFamily (specMap σ.toRingHom ≫ X.ηU τ)).left :=
    c1.isPullback.lift_fst _ _ _
  conv_lhs => rw [← hfm]
  rw [← Category.assoc, hbc.pullSection_comp, Category.assoc]
  dsimp only [RMConcreteFamily.fiberSections]
  rw [c1.pullSection_comp, c2.pullSection_comp, Category.assoc]

/-- Every `σ`-conjugate complex fiber `X.fiber (specMap σ ≫ X.ηU τ)` has constant functions. -/
lemma rm_fiber_hasConstFunctions_sigma
    {P0 : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P0 p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P0 e (r * r * n))] [Finite (RMLevelIndex P0 e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (hT : IsUnit (Nat.card (RMLevelIndex P0 e (r * r * n)) : O))
    {C : RMLevelClosure P0 he hn hr hr1 i ιO} (X : RMConcreteFamily P0 he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) (σ : ℂ →+* ℂ) :
    HasConstFunctions (X.fiber (specMap σ ≫ X.ηU τ)).hom := by
  have h_arc : ValuativeArc.genericPt (O := ℂ) ≫ X.ηU τ = X.ηU τ := by
    simp [ValuativeArc.genericPt_eq, specMap]
  have h_rig := rm_hasSpanningCoords_of_arc P0 he hn hr hr1 i ιO hT X h_arc σ (𝟙 (Spec (.of ℂ)))
  have h_eq : ∀ (t : Spec (.of ℂ) ⟶ X.U_ab.toScheme) (_ : t = specMap σ ≫ X.ηU τ),
      HasConstFunctions (X.fiber t).hom → HasConstFunctions (X.fiber (specMap σ ≫ X.ηU τ)).hom := by
    rintro _ rfl h; exact h
  exact h_eq (𝟙 (Spec (.of ℂ)) ≫ specMap σ ≫ X.ηU τ) (Category.id_comp _) h_rig.1

end AdelicDiffHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
