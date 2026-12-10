module

public import Lib.HilbertModularForms.Geometry.Classical.X1.FunctionFieldGamma1
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.TateNormalForm
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Degree

/-!
# Function Field `ℂ(X₁(N))` and Fricke Generator Theorem

Defines the analytic function field `FunctionFieldX1 N := ℂ(X(N))^{Γ₁(N)}` and its affine
subalgebra `holoY1Subalgebra N := 𝒪(Y(N)) ∩ ℂ(X₁(N))`, proves `tateAMero`, `tateBMero`, and
`tateΔInvMero` lie in `FunctionFieldX1 N`, and proves `ℂ(X₁(N)) = ℂ(j, f_{![0, 1]})` for `N ≥ 2`.
-/

@[expose] public section

noncomputable section

open CongruenceSubgroup MulOpposite OnePoint Subgroup.CompactifiedQuotient TauCeti
  TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction UpperHalfPlane
open scoped Matrix MatrixGroups

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section FunctionFieldX1
variable (N : ℕ) [NeZero N]

/-- Subgroup of `Aut_ℂ(ℂ(X(N)))` induced by `Γ₁(N)`. -/
def gamma1ActionSubgroup :
    Subgroup (MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient ≃ₐ[ℂ]
      MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient) where
  carrier := {σ | ∃ γ ∈ Gamma1 N, unop (modularFunctionAction N γ) = σ}
  mul_mem' := by
    rintro _ _ ⟨γ₁, hγ₁, rfl⟩ ⟨γ₂, hγ₂, rfl⟩
    exact ⟨γ₂ * γ₁, mul_mem hγ₂ hγ₁, by rw [map_mul, unop_mul]⟩
  one_mem' := ⟨1, one_mem _, by simp⟩
  inv_mem' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨γ⁻¹, inv_mem hγ, by rw [map_inv, MulOpposite.unop_inv]⟩

/-- Analytic function field `ℂ(X₁(N))` as the `Γ₁(N)`-fixed subfield of `ℂ(X(N))`. -/
def FunctionFieldX1 :
    IntermediateField ℂ (MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient) :=
  IntermediateField.fixedField (gamma1ActionSubgroup N)

/-- Holomorphic modular functions on `Y₁(N)`: `𝒪(Y(N)) ∩ ℂ(X₁(N))`. -/
def holoY1Subalgebra : Subalgebra ℂ (FunctionFieldX1 N) where
  carrier := {F | (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient) ∈
    holomorphicSubalgebra (Set.range (ofQuotient (Γ := (Gamma N).map sl2zToPSL2R)))}
  mul_mem' hf hg := (holomorphicSubalgebra _).mul_mem hf hg
  add_mem' hf hg := (holomorphicSubalgebra _).add_mem hf hg
  algebraMap_mem' c := (holomorphicSubalgebra _).algebraMap_mem c

lemma tateAMero_mem_functionFieldX1 {N : ℕ} [NeZero N] (hN : 4 ≤ N) :
    tateAMero (N := N) hN ∈ FunctionFieldX1 N := by
  rintro ⟨_, ⟨γ, hγ, rfl⟩⟩
  refine meromorphicFunction_ext fun z ↦ ?_
  change (unop (modularFunctionAction N γ) (tateAMero hN)) (ofQuotient ⟦z⟧) =
    (tateAMero hN) (ofQuotient ⟦z⟧)
  rw [modularFunctionAction_apply_ofQuotient, tateAMero, IsWeakForm.meromorphicFunction_ofQuotient_mk,
    IsWeakForm.meromorphicFunction_ofQuotient_mk]
  exact congrArg (fun p : ℂ × ℂ ↦ (p.1 : OnePoint ℂ))
    (tateNormalFormCoeffs_pointedWeierstrassCurve_smul_of_mem hγ z)

lemma tateBMero_mem_functionFieldX1 {N : ℕ} [NeZero N] (hN : 4 ≤ N) :
    tateBMero (N := N) hN ∈ FunctionFieldX1 N := by
  rintro ⟨_, ⟨γ, hγ, rfl⟩⟩
  refine meromorphicFunction_ext fun z ↦ ?_
  change (unop (modularFunctionAction N γ) (tateBMero hN)) (ofQuotient ⟦z⟧) =
    (tateBMero hN) (ofQuotient ⟦z⟧)
  rw [modularFunctionAction_apply_ofQuotient, tateBMero, IsWeakForm.meromorphicFunction_ofQuotient_mk,
    IsWeakForm.meromorphicFunction_ofQuotient_mk]
  exact congrArg (fun p : ℂ × ℂ ↦ (p.2 : OnePoint ℂ))
    (tateNormalFormCoeffs_pointedWeierstrassCurve_smul_of_mem hγ z)

lemma tateΔInvMero_mem_functionFieldX1 {N : ℕ} [NeZero N] (hN : 4 ≤ N) :
    tateΔInvMero (N := N) hN ∈ FunctionFieldX1 N := by
  rintro ⟨_, ⟨γ, hγ, rfl⟩⟩
  refine meromorphicFunction_ext fun z ↦ ?_
  change (unop (modularFunctionAction N γ) (tateΔInvMero hN)) (ofQuotient ⟦z⟧) =
    (tateΔInvMero hN) (ofQuotient ⟦z⟧)
  rw [modularFunctionAction_apply_ofQuotient, tateΔInvMero, IsWeakForm.meromorphicFunction_ofQuotient_mk,
    IsWeakForm.meromorphicFunction_ofQuotient_mk]
  have h := tateNormalFormCoeffs_pointedWeierstrassCurve_smul_of_mem hγ z
  simp only [h]

omit [NeZero N] in
private lemma row_vecMul_zero_one_eq_iff (M : SL(2, ZMod N)) :
    (![0, 1] : Fin 2 → ZMod N) ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N)) = ![0, 1] ↔
      M 1 0 = 0 ∧ M 1 1 = 1 := by
  simp only [funext_iff, Fin.forall_fin_two, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add]

omit [NeZero N] in
private lemma gamma1_mem_of_row_eq {γ : SL(2, ℤ)}
    (h10 : ((γ 1 0 : ℤ) : ZMod N) = 0) (h11 : ((γ 1 1 : ℤ) : ZMod N) = 1) : γ ∈ Gamma1 N := by
  refine (Gamma1_mem N γ).mpr ⟨?_, h11, h10⟩
  have hd := congrArg (Int.castRingHom (ZMod N)) γ.det_coe
  simp only [Matrix.det_fin_two, map_sub, map_mul, map_one] at hd
  change ((γ 0 0 : ℤ) : ZMod N) * ((γ 1 1 : ℤ) : ZMod N) -
    ((γ 0 1 : ℤ) : ZMod N) * ((γ 1 0 : ℤ) : ZMod N) = 1 at hd
  rw [h10, h11, mul_zero, mul_one, sub_zero] at hd; exact hd

/-- **Galois Generator Theorem for `ℂ(X₁(N))`**: `ℂ(X₁(N)) = ℂ(j, f_{![0, 1]})` for `N ≥ 2`. -/
theorem adjoin_j_fricke_zero_one_eq_functionFieldX1 (hN : 2 ≤ N) :
    IntermediateField.adjoin ℂ
      ({Subgroup.compactifiedQuotientComap (Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
          ModularGroup.jMeromorphicFunction,
        frickeMeromorphicFunction (![0, 1] : Fin 2 → ZMod N)} : Set _) =
      FunctionFieldX1 N := by
  have : Fact (1 < N) := ⟨by omega⟩
  set M := MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient
  set H := (modularFunctionActionZMod N).range.unop
  set J := Subgroup.compactifiedQuotientComap (Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
    ModularGroup.jMeromorphicFunction
  set f₀₁ := frickeMeromorphicFunction (![0, 1] : Fin 2 → ZMod N)
  have hmem_X1 : IntermediateField.adjoin ℂ ({J, f₀₁} : Set M) ≤ FunctionFieldX1 N := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro x (rfl | rfl) ⟨_, ⟨γ, hγ, rfl⟩⟩
    · exact unop_modularFunctionAction_compactifiedQuotientComap γ _
    · change unop (modularFunctionAction N γ) f₀₁ = f₀₁
      rw [unop_modularFunctionAction_frickeMeromorphicFunction]
      obtain ⟨-, h11, h10⟩ := (Gamma1_mem N γ).mp hγ
      rw [(row_vecMul_zero_one_eq_iff N _).mpr ⟨h10, h11⟩]
  let L := IntermediateField.adjoin (IntermediateField.fixedField H) ({f₀₁} : Set M)
  have hfix : ∀ σ ∈ L.fixingSubgroup, σ.restrictScalars ℂ ∈ gamma1ActionSubgroup N := by
    intro σ hσ
    obtain ⟨τ, hτ⟩ := FixedPoints.toAlgAut_surjective H M σ
    have hτ_eq : (σ.restrictScalars ℂ : M ≃ₐ[ℂ] M) = τ.1 := by
      ext x; rw [← hτ]; rfl
    rw [hτ_eq]
    obtain ⟨g, hg⟩ := Subgroup.mem_unop.mp τ.2
    have hgf : unop (modularFunctionActionZMod N g) f₀₁ = f₀₁ := by
      have := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ f₀₁
        (IntermediateField.subset_adjoin _ _ rfl)
      change σ f₀₁ = f₀₁ at this
      have h2 : (σ.restrictScalars ℂ : M ≃ₐ[ℂ] M) f₀₁ = f₀₁ := this
      rw [hτ_eq, ← unop_op τ.1, ← hg] at h2; exact h2
    rw [unop_modularFunctionActionZMod_frickeMeromorphicFunction] at hgf
    have hne : (![0, 1] : Fin 2 → ZMod N) ≠ 0 := fun h0 ↦
      (one_ne_zero : (1 : ZMod N) ≠ 0) (congrFun h0 1)
    have hmul_ne : (![0, 1] : Fin 2 → ZMod N) ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N)) ≠ 0 := by
      intro h0
      have h00 : (g 1 0 : ZMod N) = 0 := by simpa [Matrix.vecMul, dotProduct] using congrFun h0 0
      have h01 : (g 1 1 : ZMod N) = 0 := by simpa [Matrix.vecMul, dotProduct] using congrFun h0 1
      have hdet := g.det_coe
      rw [Matrix.det_fin_two, h00, h01, mul_zero, mul_zero, sub_self] at hdet
      exact (one_ne_zero : (1 : ZMod N) ≠ 0) hdet.symm
    rcases (frickeMeromorphicFunction_eq_iff hmul_ne hne).mp hgf with hpos | hneg
    · obtain ⟨γ, rfl⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := N) g
      obtain ⟨h10, h11⟩ := (row_vecMul_zero_one_eq_iff N _).mp hpos
      refine ⟨γ, gamma1_mem_of_row_eq N h10 h11, ?_⟩
      rw [← modularFunctionActionZMod_map γ, hg, unop_op]
    · obtain ⟨γ, hγg⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := N) (-g)
      have hpos : (![0, 1] : Fin 2 → ZMod N) ᵥ*
          ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ : SL(2, ZMod N)) :
            Matrix (Fin 2) (Fin 2) (ZMod N)) = ![0, 1] := by
        rw [hγg]; change ![0, 1] ᵥ* (-(g : Matrix (Fin 2) (Fin 2) (ZMod N))) = ![0, 1]
        rw [Matrix.vecMul_neg, hneg, neg_neg]
      obtain ⟨h10, h11⟩ := (row_vecMul_zero_one_eq_iff N _).mp hpos
      refine ⟨γ, gamma1_mem_of_row_eq N h10 h11, ?_⟩
      rw [← modularFunctionActionZMod_map γ, hγg, modularFunctionActionZMod_neg, hg, unop_op]
  refine le_antisymm hmem_X1 fun F hF ↦ ?_
  have hFL : F ∈ L := by
    rw [← IsGalois.fixedField_fixingSubgroup L]
    exact fun ⟨σ, hσ⟩ ↦ hF ⟨σ.restrictScalars ℂ, hfix σ hσ⟩
  have hres : IntermediateField.restrictScalars ℂ L = IntermediateField.adjoin ℂ ({J, f₀₁} : Set M) := by
    rw [show L = IntermediateField.adjoin (IntermediateField.fixedField H) ({f₀₁} : Set M) from rfl,
      IntermediateField.restrictScalars_adjoin ℂ (IntermediateField.fixedField H) {f₀₁},
      ← adjoin_coe_modularFunctionJ_eq_fixedField N ⊥, coe_modularFunctionJ]
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) (IntermediateField.adjoin_le_iff.mpr ?_)
    · rintro x (hx | rfl)
      · exact IntermediateField.adjoin_le_iff.mpr
          (fun y hy ↦ by
            simp only [Set.mem_singleton_iff] at hy
            rw [hy]; exact IntermediateField.subset_adjoin _ _ (Or.inl rfl)) hx
      · exact IntermediateField.subset_adjoin _ _ (by simp)
    · rintro x (rfl | rfl)
      · exact IntermediateField.subset_adjoin _ _
          (Or.inl (IntermediateField.subset_adjoin _ _ rfl))
      · exact IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  change F ∈ IntermediateField.restrictScalars ℂ L at hFL
  rwa [hres] at hFL

end FunctionFieldX1

end Lib.HilbertModularForms.Geometry.Classical.X1
