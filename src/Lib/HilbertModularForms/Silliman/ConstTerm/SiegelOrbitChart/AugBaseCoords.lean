module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaJointHolomorphic
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.GammaCoreIdeal
public import Lib.HilbertModularForms.Silliman.Rationality.ComplexSheetSurjectivity
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.AugSchemeSide
public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupForms
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ChevalleyUnitCong
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspSheets
import Lib.HilbertModularForms.Silliman.Rationality.AugThetaModularity
import Lib.HilbertModularForms.Silliman.Rationality.NoetherNormCover
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.DimensionEq
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.WronskianImmersion
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum

/-!
# Base-Point-Free Augmented Theta Coordinates (`AugBaseCoords`)

`AugBaseCoords` and `exists_augBaseCoords`: extracts base-point-free, cusp-escaping, generically
unramified augmented theta coordinates `(f₀, f_basis)` of level `GammaPrincipal P M_sub cl`
(`M_sub ≤ M_core`) from any concrete RM family `X`.
-/

@[expose] public section

noncomputable section

open Complex Filter MvPolynomial NumberField NumberField.InfinitePlace Polynomial Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality
open scoped Matrix nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section AugBase

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma nzIdeal_inf' (M₁ M₂ : (Ideal (𝓞 F))⁰) : (M₁.1 ⊓ M₂.1) ∈ (Ideal (𝓞 F))⁰ :=
  mem_nonZeroDivisors_of_ne_zero fun h0 ↦ by
    have hmul : M₁.1 * M₂.1 ≤ M₁.1 ⊓ M₂.1 := Ideal.mul_le_inf
    rw [Ideal.zero_eq_bot] at h0; rw [h0, le_bot_iff] at hmul
    exact (Ideal.mul_eq_bot.mp hmul).elim
      (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero M₁.2)
      (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero M₂.2)

private lemma exists_gammaPrincipal_le_augTheta (P : PolarizationData F) (cl : NarrowClassGroup F)
    (e : F) (n r : ℕ) (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0) (M_core : (Ideal (𝓞 F))⁰) :
    ∃ M_sub : (Ideal (𝓞 F))⁰, M_sub.1 ≤ M_core.1 ∧
      GammaPrincipal P M_sub cl ≤ augThetaLevelGroup P cl e n r hM := by
  let M_θ : (Ideal (𝓞 F))⁰ := natIdeal F hM
  obtain ⟨M_u, hM_u⟩ := exists_congruence_unit_sq_congr (F := F) M_θ
  let M_1 : (Ideal (𝓞 F))⁰ := ⟨M_core.1 ⊓ M_θ.1, nzIdeal_inf' M_core M_θ⟩
  let M_sub : (Ideal (𝓞 F))⁰ := ⟨M_1.1 ⊓ M_u.1, nzIdeal_inf' M_1 M_u⟩
  refine ⟨M_sub, inf_le_left.trans inf_le_left, fun δ hδ ↦ ?_⟩
  have hδ_θ : δ ∈ GammaPrincipal P M_θ cl :=
    gammaPrincipal_mono P (inf_le_left.trans inf_le_right) cl hδ
  have hδ_u : δ ∈ GammaPrincipal P M_u cl := gammaPrincipal_mono P inf_le_right cl hδ
  obtain ⟨u, hu_det, hu_cong⟩ := det_sub_one_of_gammaPrincipal P M_u cl hδ_u
  have hu_tp : u ∈ NumberField.totallyPositiveIntegerUnits (K := F) := by
    rw [NumberField.mem_totallyPositiveIntegerUnits, ← hu_det]
    exact mem_GL2Plus_iff.mp hδ.1
  obtain ⟨v, hv_sq, hv_cong⟩ := hM_u ⟨u, hu_tp⟩ hu_cong
  refine ⟨mem_rmThetaCongSubgroup_of_gammaPrincipal_det_sq P e n r cl hM hδ_θ ?_ hv_cong, hδ_θ⟩
  rw [hu_det, show u = v ^ 2 from hv_sq, Units.val_pow_eq_pow_val, map_pow]

/-- Base-point-free, cusp-escaping, generically unramified `GammaPrincipal P M_sub cl`-modular
Noether coordinates on `ℍ^F` with `M_sub ≤ M_core`. -/
structure AugBaseCoords (P : PolarizationData F) (cl : NarrowClassGroup F)
    (M_core : (Ideal (𝓞 F))⁰) where
  M_sub : (Ideal (𝓞 F))⁰
  hM_sub : M_sub.1 ≤ M_core.1
  w_aug : ℕ
  hw_aug : 0 < w_aug
  f₀ : HolomorphicHalfSpaceRing F
  hf₀_mem : f₀ ∈ classicalSubgroupSubmodule (GammaPrincipal P M_sub cl) (w_aug : ℤ)
  hf₀_ne : f₀ ≠ 0
  f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F
  hf_mem : ∀ k, f_basis k ∈ classicalSubgroupSubmodule (GammaPrincipal P M_sub cl) (w_aug : ℤ)
  hno_common : ∀ τ, f₀.1 τ ≠ 0 ∨ ∃ k, (f_basis k).1 τ ≠ 0
  hx_indep :
    letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
    Function.Injective (MvPolynomial.eval₂Hom
      (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
      (fun k ↦ algebraMap (HolomorphicHalfSpaceRing F) _ (f_basis k) /
        algebraMap (HolomorphicHalfSpaceRing F) _ f₀))
  B_imm : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ
  hB_imm : B_imm ≠ 0
  himm : ∀ τ, f₀.1 τ ≠ 0 →
    MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ) B_imm ≠ 0 →
    AnalyticAt ℂ (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
        (finOfHalfSpace τ) ∧
      ∃ D : (Fin (Fintype.card (InfinitePlace F)) → ℂ) ≃L[ℂ]
          (Fin (Fintype.card (InfinitePlace F)) → ℂ),
        HasFDerivAt (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
          (D : _ →L[ℂ] _) (finOfHalfSpace τ)
  B_cusp : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ
  hB_cusp : B_cusp ≠ 0
  hcusp : ∀ δ ∈ GL2Plus F, ∀ z : ℕ → HilbertHalfSpace F, Tendsto z atTop (atImInfty (F := F)) →
    ∀ x, MvPolynomial.eval x B_cusp ≠ 0 →
      ¬ ((∀ n, f₀.1 (δ⁻¹ • z n) ≠ 0) ∧
        Tendsto (fun n k ↦ (f_basis k).1 (δ⁻¹ • z n) / f₀.1 (δ⁻¹ • z n)) atTop (𝓝 x))

/-- Constructs `AugBaseCoords` from any concrete RM family `X` on component `cl`. -/
theorem exists_augBaseCoords (hF : 2 ≤ Module.finrank ℚ F)
    {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice (P.t cl) p0 e} {r : ℕ} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex (P.t cl) e (r ^ i * (r * r * 1)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure (P.t cl) he odd_one hr hr1 i ιO}
    (X : RMConcreteFamily (P.t cl) he odd_one hr hr1 i ιO C)
    (M_core : (Ideal (𝓞 F))⁰) :
    Nonempty (AugBaseCoords P cl M_core) := by
  classical
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let r' : ℕ := r ^ i * r
  have hr' : Odd r' := (hr.pow).mul hr
  have hr1' : 1 < r' := by
    have hpow : 1 ≤ r ^ i := Nat.one_le_pow i r hr.pos
    calc 1 < r := hr1
      _ = 1 * r := (one_mul r).symm
      _ ≤ r ^ i * r := Nat.mul_le_mul_right r hpow
  have hM : 8 * (r' * r' * 1) * polDegree (P.t cl) e ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero hr'.pos.ne' hr'.pos.ne') one_ne_zero))
      (odd_polDegree_of_isOddPolChoice he).pos.ne'
  have _ : Finite (RMLevelIndex (P.t cl) e (r ^ i * (r * r * 1))) :=
    finite_rmLevelIndex (P.t cl) he
      (mul_ne_zero (pow_ne_zero i hr.pos.ne') (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') one_ne_zero))
  have _ : Finite (RMLevelIndex (P.t cl) e (r' * r' * 1)) :=
    finite_rmLevelIndex (P.t cl) he (mul_ne_zero (mul_ne_zero hr'.pos.ne' hr'.pos.ne') one_ne_zero)
  let _ : Fintype (RMLevelIndex (P.t cl) e (r' * r' * 1)) := Fintype.ofFinite _
  let w_aug : ℕ := 2 * 2 ^ Module.finrank ℚ F
  have hw_aug : 0 < w_aug := Nat.mul_pos two_pos (pow_pos two_pos _)
  have hθ_mem := rmAugNullForm_mem P cl he odd_one hr' hF hr1' hM
  have hfib := countable_rmAugNullForm_fiber X hr' hr1'
  obtain ⟨Λ, hΛ0, hNN⟩ := exists_aug_noetherNorm_card hF X hr' hr1' hM
  obtain ⟨Λ', B_cusp, hNN', hΛ'0, hno_common, hB_cusp, hcusp⟩ :=
    exists_aug_cusp_escape hF P cl he odd_one hr' hr1' hM Fintype.card_pos hNN hΛ0
  obtain ⟨M_sub, hM_sub, hΓ_le⟩ := exists_gammaPrincipal_le_augTheta P cl e 1 r' hM M_core
  have hmem (a : RMLevelIndex (P.t cl) e (r' * r' * 1) ⊕ Unit → ℂ) :
      ∑ j, a j • rmAugNullForm P cl he odd_one hr' j ∈
        classicalSubgroupSubmodule (GammaPrincipal P M_sub cl) (w_aug : ℤ) :=
    mem_classicalSubgroupSubmodule_iff.mpr <| classicalSubgroupForms_anti hΓ_le (w_aug : ℤ) <|
      mem_classicalSubgroupSubmodule_iff.mp <|
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hθ_mem j)
  let emb : HolomorphicHalfSpaceRing F →ₐ[ℂ] FractionRing (HolomorphicHalfSpaceRing F) :=
    IsScalarTower.toAlgHom ℂ _ _
  have hlin (j : Fin (Fintype.card (InfinitePlace F) + 1)) :
      ∑ a, Λ' j a • emb (rmAugNullForm P cl he odd_one hr' a) =
        emb (∑ a, Λ' j a • rmAugNullForm P cl he odd_one hr' a) := by simp [map_sum, map_smul]
  have hy0 : ∑ a, Λ' 0 a • emb (rmAugNullForm P cl he odd_one hr' a) ≠ 0 := by
    rw [hlin 0]; exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hΛ'0
  have hind : Function.Injective (MvPolynomial.eval₂Hom
      (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
      (fun k : Fin (Fintype.card (InfinitePlace F)) ↦
        algebraMap (HolomorphicHalfSpaceRing F) _ (∑ a, Λ' k.succ a • rmAugNullForm P cl he odd_one hr' a) /
          algebraMap (HolomorphicHalfSpaceRing F) _ (∑ a, Λ' 0 a • rmAugNullForm P cl he odd_one hr' a))) := by
    have hEq : (fun k : Fin (Fintype.card (InfinitePlace F)) ↦
        algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
          (∑ a, Λ' k.succ a • rmAugNullForm P cl he odd_one hr' a) /
          algebraMap (HolomorphicHalfSpaceRing F) _ (∑ a, Λ' 0 a • rmAugNullForm P cl he odd_one hr' a)) =
        fun k ↦ (∑ a, Λ' k.succ a • emb (rmAugNullForm P cl he odd_one hr' a)) /
          (∑ a, Λ' 0 a • emb (rmAugNullForm P cl he odd_one hr' a)) :=
      funext fun k ↦ (congrArg₂ (· / ·) (hlin k.succ) (hlin 0)).symm
    rw [hEq]; exact algIndep_ratios_of_isNoetherNormalization hNN' hy0
  have hinv (a : RMLevelIndex (P.t cl) e (r' * r' * 1) ⊕ Unit → ℂ)
      (γ : GL (Fin 2) F) (hγ : γ ∈ rmThetaCongSubgroup (P.t cl) e 1 r') :
      slash (w_aug : ℤ) γ (∑ j, a j • rmAugNullForm P cl he odd_one hr' j).1 =
        (∑ j, a j • rmAugNullForm P cl he odd_one hr' j).1 := by
    funext τ; simp only [slash]
    rw [holomorphic_sum_smul_apply, holomorphic_sum_smul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h' : automorphyFactor (w_aug : ℤ) γ τ * (rmAugNullForm P cl he odd_one hr' j).1 (γ • τ) =
        (rmAugNullForm P cl he odd_one hr' j).1 τ :=
      congrFun (slash_rmAugNullCoords (P.t cl) he odd_one hr' hr1' hγ j) τ
    rw [mul_left_comm, h']
  have hJ := exists_hasFDerivAt_equiv_of_isNoetherNormalization
    (rmAugNullForm P cl he odd_one hr') hNN' hΛ'0 hfib
  obtain ⟨B_imm, hB_imm, himm⟩ := exists_immersion_badLocus_aug hF P cl hM hw_aug
    (hinv (Λ' 0)) (fun k ↦ hinv (Λ' k.succ)) hΛ'0 hJ
  exact ⟨⟨M_sub, hM_sub, w_aug, hw_aug, _, hmem (Λ' 0), hΛ'0, _, fun k ↦ hmem (Λ' k.succ),
    hno_common, hind, B_imm, hB_imm, himm, B_cusp, hB_cusp, hcusp⟩⟩

end AugBase

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
