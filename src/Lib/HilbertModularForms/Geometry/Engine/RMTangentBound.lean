module

public import Lib.HilbertModularForms.Geometry.Engine.RMLieAlgebraAction
import Lib.HilbertModularForms.Geometry.Engine.RMDeformationMap

/-!
# First-Order Tangent Bound `dim_k M ≤ g` on the Rapoport and Unramified Loci

Contracts the equivariant deformation injection `κ : M ↪ (Fin g → primSubmodule D.H_inv)` from
`RMDeformationMap` with the cyclic dual generator `λ₀` from `RMLieAlgebraAction` to obtain a
`k`-linear injection `M ↪ primSubmodule D.H_inv`, proving `Module.finrank k M ≤ Module.finrank ℚ F`
at every odd-characteristic geometric point of `rmRapoportOpen X` (and unconditionally on all of
`X.U_ab` when `IsUnit (NumberField.discr F : O)`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Matrix Module NumberField Over TrivSqZeroExt
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem rm_finrank_tangent_le_of_rapoport {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    {C : RMLevelClosure P he hn hr hr1 i ιO} (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {V : Type} [CommRing V] [ValuativeArc V] {τ₀ : HilbertHalfSpace F}
    {y : Spec (.of V) ⟶ X.U_ab.toScheme} (hy : ValuativeArc.genericPt (O := V) ≫ y = X.ηU τ₀)
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2)
    (χ : V →+* k) (hrap : LandsIn (specMap χ ≫ y) (rmRapoportOpen X))
    (M : ModuleCat k) (τ : Spec (.of (TrivSqZeroExt k (Module.Dual k M))) ⟶ X.U_ab.toScheme)
    (hred : sqZeroReduction k (Module.Dual k M) ≫ τ = specMap χ ≫ y)
    (hbase : τ ≫ X.U_ab.ι ≫ C.scheme.hom =
      specMap (algebraMap k (TrivSqZeroExt k (Module.Dual k M))) ≫
        (specMap χ ≫ y) ≫ X.U_ab.ι ≫ C.scheme.hom)
    (hconst : ∀ l : M,
      specMap (TrivSqZeroExt.map (Module.Dual.eval k M l)).toRingHom ≫ τ =
        specMap (algebraMap k (TrivSqZeroExt k k)) ≫ (specMap χ ≫ y) → l = 0) :
    Module.finrank k M ≤ Module.finrank ℚ F := by
  have h_rig : RMHasSpanningCoords X (specMap χ ≫ y) :=
    rm_hasSpanningCoords_of_arc P he hn hr hr1 i ιO hT X hy χ
  obtain ⟨D⟩ := exists_rmPTorsionHopfData P he hn hr hr1 i ιO hT X hy χ
  obtain ⟨W, hW, φ₀, hφ₀, V_u, z, m, l₀, hlie, hspan⟩ :=
    exists_dual_generator_of_landsIn_rmRapoportOpen X hrap
  obtain ⟨κ, hκ_inj, hκ_act⟩ :=
    exists_rm_deformation_injection hT X hp2 h_rig D hW hφ₀ hlie τ hred hbase hconst
  let Φ : M →ₗ[k] primSubmodule D.H_inv :=
    { toFun := fun l ↦ ∑ j : Fin (Module.finrank ℚ F), l₀ j • κ l j
      map_add' := fun l₁ l₂ ↦ by simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun c l ↦ by simp [smul_comm c, Finset.smul_sum] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro l hl
    apply hκ_inj
    rw [map_zero]
    have hl_S : ∑ j : Fin (Module.finrank ℚ F), l₀ j • (κ l j).val.val = 0 := by
      have h0 := congrArg (fun x : primSubmodule D.H_inv ↦ x.val.val) hl
      simpa [Φ] using h0
    let E : (Fin (Module.finrank ℚ F) → k) →ₗ[k] D.S :=
      Fintype.linearCombination k (fun t : Fin (Module.finrank ℚ F) ↦ (κ l t).val.val)
    have hker : ∀ a : 𝓞 F, ((m a).map φ₀.hom)ᵀ *ᵥ l₀ ∈ LinearMap.ker E := by
      intro a
      rw [LinearMap.mem_ker]
      have h0 := congrArg (D.α_act a) hl_S
      rw [map_zero, map_sum] at h0
      simp only [AlgHom.map_smul_of_tower, hκ_act, Finset.smul_sum, smul_smul] at h0
      rw [Finset.sum_comm] at h0
      simpa [E, Fintype.linearCombination_apply, Matrix.mulVec, dotProduct, Finset.sum_smul,
        mul_comm] using h0
    have hker_top : LinearMap.ker E = ⊤ :=
      top_le_iff.mp (hspan ▸ Submodule.span_le.mpr (Set.range_subset_iff.mpr hker))
    ext i
    have hi : E (Pi.single i 1) = 0 := by
      rw [← LinearMap.mem_ker, hker_top]
      trivial
    have hi' : (κ l i).val.val = 0 := by
      simpa [E, Fintype.linearCombination_apply_single] using hi
    exact hi'
  have : Module.Finite k (frobeniusInvariantSubalg D.H p) :=
    Module.Finite.of_injective (frobeniusInvariantSubalg D.H p).val.toLinearMap
      Subtype.val_injective
  have : Module.Finite k (primSubmodule D.H_inv) :=
    Module.Finite.of_injective (primSubmodule D.H_inv).subtype Subtype.val_injective
  exact (LinearMap.finrank_le_finrank_of_injective hΦ_inj).trans D.prim_le

theorem rm_finrank_tangent_le_unramified {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (hdiscr : IsUnit (NumberField.discr F : O))
    {C : RMLevelClosure P he hn hr hr1 i ιO} (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {V : Type} [CommRing V] [ValuativeArc V] {τ₀ : HilbertHalfSpace F}
    {y : Spec (.of V) ⟶ X.U_ab.toScheme} (hy : ValuativeArc.genericPt (O := V) ≫ y = X.ηU τ₀)
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2)
    (χ : V →+* k)
    (M : ModuleCat k) (τ : Spec (.of (TrivSqZeroExt k (Module.Dual k M))) ⟶ X.U_ab.toScheme)
    (hred : sqZeroReduction k (Module.Dual k M) ≫ τ = specMap χ ≫ y)
    (hbase : τ ≫ X.U_ab.ι ≫ C.scheme.hom =
      specMap (algebraMap k (TrivSqZeroExt k (Module.Dual k M))) ≫
        (specMap χ ≫ y) ≫ X.U_ab.ι ≫ C.scheme.hom)
    (hconst : ∀ l : M,
      specMap (TrivSqZeroExt.map (Module.Dual.eval k M l)).toRingHom ≫ τ =
        specMap (algebraMap k (TrivSqZeroExt k k)) ≫ (specMap χ ≫ y) → l = 0) :
    Module.finrank k M ≤ Module.finrank ℚ F :=
  rm_finrank_tangent_le_of_rapoport hT X hy hp2 χ
    (by
      rw [rmRapoportOpen_eq_top_of_isUnit_discr hdiscr X]
      exact landsIn_iff_mem.mpr trivial)
    M τ hred hbase hconst

end Lib.HilbertModularForms.Geometry.Engine
