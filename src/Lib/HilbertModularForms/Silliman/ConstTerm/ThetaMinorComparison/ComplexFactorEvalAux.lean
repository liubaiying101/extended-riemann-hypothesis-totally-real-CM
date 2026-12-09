module

public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.CocycleComplexEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdTensorHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ComplexMinorEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.FormalFactorEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.StabMinorAux
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AutomorphyCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.EvalTrivPowFactor
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.SpecCHodgeMul
import Mathlib.Tactic.Ring

/-!
# Abstract Complex Factor Evaluation & Automorphy Scalar Simplification (`ComplexFactorEvalAux`)

Provides the abstract scheme-level lemmas and scalar simplification for `ComplexFactorEval`:
1. `FactorSectionRel`: definitionally the `hrel` hypothesis of `trivSections_factor_rel` and
   `evalViaTriv₁_factor_rel`, packaged as a `def` to keep concrete `mkTrueSetup` kernel checks fast.
2. `evalViaTriv₁_factor_rel`: complex twin of `trivSections_factor_rel` (`FormalFactorEval.lean`).
3. `evalViaTriv₁_factor_rel_lift_smul`: free-variable wrapper combining `evalViaTriv₁_factor_rel`
   with `liftTriv₁`, `evalViaTriv₁_congr`, and `specCSmulIso`.
4. `rmMoebiusMap_det_mul_automorphyFactor_inv`: exact `z`-independent closed form
   `(rmMoebiusMap 1 γ z).toLinearMap.det * (automorphyFactor 1 γ z)⁻¹ = (detNormFactor 1 γ)⁻¹`.
5. `automorphyFactor_one_mul_rmSlash1MinorFn`: weight-1 cocycle merge for `rmSlash1MinorFn`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory NumberField NumberField.InfinitePlace
  Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section AbstractComplexFactorEval

/-- Factorised section relation `A • e^{⊗ k}(p_ω^* s) = B • (p_L^* σ)^{⊗ k}` on `W₁ ⊆ W`
(definitionally identical to the `hrel` hypothesis of `trivSections_factor_rel` and
`evalViaTriv₁_factor_rel`, packaged as a `def` to avoid unfolding concrete schemes in the kernel). -/
def FactorSectionRel {U' W S : Scheme.{0}} (ω : InvertibleSheaf U') (L : InvertibleSheaf S)
    (p_ω : W ⟶ U') (p_L : W ⟶ S)
    (e : (InvertibleSheaf.pullback p_ω).obj ω ≅ (InvertibleSheaf.pullback p_L).obj L)
    (k : ℕ) (s : Γ((TauCeti.tensorPow ω k).obj, ⊤))
    (V : S.Opens) (σ : Γ(L.obj, V))
    (W₁ : W.Opens) (hW₁ : W₁ ≤ p_ω ⁻¹ᵁ ⊤) (hW₁V : W₁ ≤ p_L ⁻¹ᵁ V)
    (A B : Γ(W, W₁)) : Prop :=
  A • (TauCeti.tensorPow ((InvertibleSheaf.pullback p_L).obj L) k).obj.presheaf.map
        (homOfLE hW₁).op
        ((TauCeti.tensorPowMapIso e k).hom.hom.app (p_ω ⁻¹ᵁ ⊤)
          ((monoidalTensorPowIso (InvertibleSheaf.pullback p_ω) ω k).hom.hom.app (p_ω ⁻¹ᵁ ⊤)
            ((eqToHom (InvertibleSheaf.pullback_obj_obj p_ω (TauCeti.tensorPow ω k)).symm).app
              (p_ω ⁻¹ᵁ ⊤)
              (p_ω.pullbackSectionsLE (TauCeti.tensorPow ω k).obj ⊤ (p_ω ⁻¹ᵁ ⊤) le_rfl s)))) =
      B • sectionTensorPow ((InvertibleSheaf.pullback p_L).obj L) k
        ((eqToHom (InvertibleSheaf.pullback_obj_obj p_L L).symm).app W₁
          (p_L.pullbackSectionsLE L.obj V W₁ hW₁V σ))

private lemma fromUnitSpecℂ_pow (z : Γ(Spec (.of ℂ), ⊤)) (n : ℕ) :
    fromUnitSpecℂ ((z ^ n : Γ(Spec (.of ℂ), ⊤)) : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤)) =
      (fromUnitSpecℂ (z : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤))) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact fromUnitSpecℂ_one
  | succ n ih => rw [pow_succ, pow_succ, fromUnitSpecℂ_mul, ih]

private lemma fromUnitSpecℂ_appLE_eq_ofSection {W : Scheme.{0}} (η : Spec (.of ℂ) ⟶ W)
    {W₁ : W.Opens} (hη : LandsIn η W₁) (hη_le : (⊤ : (Spec (.of ℂ)).Opens) ≤ η ⁻¹ᵁ W₁)
    (A : Γ(W, W₁)) :
    fromUnitSpecℂ ((η.appLE W₁ ⊤ hη_le).hom A : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤)) =
      PointFn.ofSection A (.of ℂ) η := by
  rw [PointFn.ofSection_eq hη A]
  erw [fromUnitSpecℂ_apply, Scheme.Modules.structureSheafSectionsBaseLinearEquiv_apply]
  rfl

private lemma fromUnitSpecℂ_specCSmulHom (c : ℂ) (x : Γ((𝟙_ (InvertibleSheaf (Spec (.of ℂ)))).obj, ⊤)) :
    fromUnitSpecℂ ((specCSmulHom c).hom.app ⊤ x) = c * fromUnitSpecℂ x := by
  change fromUnitSpecℂ (((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ c)).app ⊤ x) = _
  rw [Scheme.Modules.globalSectionsSmul_app]
  change fromUnitSpecℂ
      (((Spec (.of ℂ)).presheaf.map (TopologicalSpace.Opens.leTop ⊤).op).hom (toSpecℂ ⊤ c) • x) = _
  rw [Subsingleton.elim (TopologicalSpace.Opens.leTop (⊤ : (Spec (.of ℂ)).Opens)) (𝟙 ⊤), op_id,
    CategoryTheory.Functor.map_id, CommRingCat.hom_id, RingHom.id_apply, fromUnitSpecℂ_toSpecℂ_smul]

private lemma fromUnitSpecℂ_trans_specCSmulIso {X : Scheme.{0}} (L : InvertibleSheaf X)
    (z : Spec (.of ℂ) ⟶ X)
    (t₀ : (InvertibleSheaf.pullback z).obj L ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (c : ℂ) (hc : c ≠ 0) (V : X.Opens) (hV : ⊤ ≤ z ⁻¹ᵁ V) (σ : Γ(L.obj, V)) :
    fromUnitSpecℂ ((t₀ ≪≫ specCSmulIso c hc).hom.hom.app ⊤
        ((eqToHom (InvertibleSheaf.pullback_obj_obj z L).symm).app ⊤
          (z.pullbackSectionsLE L.obj V ⊤ hV σ))) =
      c * fromUnitSpecℂ (t₀.hom.hom.app ⊤ (z.pullbackSectionsLE L.obj V ⊤ hV σ)) := by
  change fromUnitSpecℂ ((specCSmulHom c).hom.app ⊤ (t₀.hom.hom.app ⊤
      ((eqToHom (InvertibleSheaf.pullback_obj_obj z L).symm).app ⊤
        (z.pullbackSectionsLE L.obj V ⊤ hV σ)))) = _
  rw [fromUnitSpecℂ_specCSmulHom]
  congr 2

private lemma liftTriv₁_congr_hom {U' V : Scheme.{0}} (p : U' ⟶ V) (ω : InvertibleSheaf V)
    {η₁ η₂ : Spec (.of ℂ) ⟶ U'} (hη : η₁ = η₂) {z : Spec (.of ℂ) ⟶ V}
    (h1 : η₁ ≫ p = z) (h2 : η₂ ≫ p = z)
    (t : (InvertibleSheaf.pullback z).obj ω ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) :
    (liftTriv₁ p ω h1 t).hom =
      eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj
        ((InvertibleSheaf.pullback p).obj ω)) hη) ≫ (liftTriv₁ p ω h2 t).hom := by
  subst hη; simp

/-- **Abstract complex factorised weight-`k` relation.** Complex twin of `trivSections_factor_rel`:
a relation `A • e^{⊗ k}(p_ω^* s) = B • (p_L^* σ)^{⊗ k}` on `W₁ ⊆ W` containing `η : Spec ℂ ⟶ W`
yields `ofSection A η * evalViaTriv₁ (η ≫ p_ω) t_ω k s = ofSection B η * (fromUnitSpecℂ (t_L (z_L^* σ))) ^ k`. -/
theorem evalViaTriv₁_factor_rel {U' W S : Scheme.{0}} (ω : InvertibleSheaf U') (L : InvertibleSheaf S)
    (p_ω : W ⟶ U') (p_L : W ⟶ S)
    (e : (InvertibleSheaf.pullback p_ω).obj ω ≅ (InvertibleSheaf.pullback p_L).obj L)
    (η : Spec (.of ℂ) ⟶ W) (z_L : Spec (.of ℂ) ⟶ S) (hz : η ≫ p_L = z_L)
    (t_L : (InvertibleSheaf.pullback z_L).obj L ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (t_ω : (InvertibleSheaf.pullback (η ≫ p_ω)).obj ω ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (ht : (InvertibleSheaf.pullbackComp η p_L).inv.app L ≫ (InvertibleSheaf.pullback η).map e.inv ≫
        (InvertibleSheaf.pullbackComp η p_ω).hom.app ω ≫ t_ω.hom =
      eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj L) hz) ≫ t_L.hom)
    (k : ℕ) (s : Γ((TauCeti.tensorPow ω k).obj, ⊤))
    (V : S.Opens) (hV : ⊤ ≤ z_L ⁻¹ᵁ V) (σ : Γ(L.obj, V))
    (W₁ : W.Opens) (hW₁ : W₁ ≤ p_ω ⁻¹ᵁ ⊤) (hW₁V : W₁ ≤ p_L ⁻¹ᵁ V) (hη : LandsIn η W₁)
    (A B : Γ(W, W₁))
    (hrel : A • (TauCeti.tensorPow ((InvertibleSheaf.pullback p_L).obj L) k).obj.presheaf.map
          (homOfLE hW₁).op
          ((TauCeti.tensorPowMapIso e k).hom.hom.app (p_ω ⁻¹ᵁ ⊤)
            ((monoidalTensorPowIso (InvertibleSheaf.pullback p_ω) ω k).hom.hom.app (p_ω ⁻¹ᵁ ⊤)
              ((eqToHom (InvertibleSheaf.pullback_obj_obj p_ω (TauCeti.tensorPow ω k)).symm).app
                (p_ω ⁻¹ᵁ ⊤)
                (p_ω.pullbackSectionsLE (TauCeti.tensorPow ω k).obj ⊤ (p_ω ⁻¹ᵁ ⊤) le_rfl s)))) =
        B • sectionTensorPow ((InvertibleSheaf.pullback p_L).obj L) k
          ((eqToHom (InvertibleSheaf.pullback_obj_obj p_L L).symm).app W₁
            (p_L.pullbackSectionsLE L.obj V W₁ hW₁V σ))) :
    PointFn.ofSection A (.of ℂ) η * evalViaTriv₁ (η ≫ p_ω) t_ω k s =
      PointFn.ofSection B (.of ℂ) η *
        (fromUnitSpecℂ (t_L.hom.hom.app ⊤ ((eqToHom (InvertibleSheaf.pullback_obj_obj z_L L).symm).app ⊤
          (z_L.pullbackSectionsLE L.obj V ⊤ hV σ)))) ^ k := by
  let T₂ : (InvertibleSheaf.pullback η).obj ((InvertibleSheaf.pullback p_L).obj L) ≅
      𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
    (InvertibleSheaf.pullbackComp η p_L).app L ≪≫
      eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj L) hz) ≪≫ t_L
  have ht_ω : t_ω = (InvertibleSheaf.pullbackComp η p_ω).symm.app ω ≪≫
      (InvertibleSheaf.pullback η).mapIso e ≪≫ T₂ := by
    apply Iso.ext
    dsimp only [T₂, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom,
      eqToIso.hom]
    rw [← ht]
    have he : (InvertibleSheaf.pullback η).map e.hom ≫ (InvertibleSheaf.pullback η).map e.inv = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    simp only [Iso.hom_inv_id_app_assoc, reassoc_of% he, Iso.inv_hom_id_app_assoc]
  have hη_le : (⊤ : (Spec (.of ℂ)).Opens) ≤ η ⁻¹ᵁ W₁ := hη
  have hmain := evalTrivPow_factor_rel ω L p_ω p_L e η T₂ k s W₁ hW₁ hη_le A B
    ((eqToHom (InvertibleSheaf.pullback_obj_obj p_L L).symm).app W₁
      (p_L.pullbackSectionsLE L.obj V W₁ hW₁V σ)) hrel
  have hσ : (show Γ(Spec (.of ℂ), ⊤) from T₂.hom.hom.app ⊤
      ((eqToHom (InvertibleSheaf.pullback_obj_obj η
          ((InvertibleSheaf.pullback p_L).obj L)).symm).app ⊤
        (η.pullbackSectionsLE ((InvertibleSheaf.pullback p_L).obj L).obj W₁ ⊤ hη_le
          ((eqToHom (InvertibleSheaf.pullback_obj_obj p_L L).symm).app W₁
            (p_L.pullbackSectionsLE L.obj V W₁ hW₁V σ))))) =
      t_L.hom.hom.app ⊤ ((eqToHom (InvertibleSheaf.pullback_obj_obj z_L L).symm).app ⊤
        (z_L.pullbackSectionsLE L.obj V ⊤ hV σ)) := by
    have hpc := pullbackComp_eqToIso_app_pullbackSectionsLE η p_L z_L hz L V hV W₁ hW₁V hη_le σ
    change t_L.hom.hom.app ⊤ ((((InvertibleSheaf.pullbackComp η p_L).app L ≪≫
      eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj L) hz)).hom.hom.app ⊤) _) = _
    rw [hpc]
  rw [ht_ω, evalViaTriv₁_eq_evalTrivPow]
  have hfrom := congrArg (fun x : Γ(Spec (.of ℂ), ⊤) ↦
    fromUnitSpecℂ (x : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤))) hmain
  rw [fromUnitSpecℂ_mul, fromUnitSpecℂ_mul, fromUnitSpecℂ_pow,
    fromUnitSpecℂ_appLE_eq_ofSection η hη hη_le A,
    fromUnitSpecℂ_appLE_eq_ofSection η hη hη_le B, hσ] at hfrom
  exact hfrom

/-- Free-variable wrapper combining `evalViaTriv₁_factor_rel` with `liftTriv₁`, `evalViaTriv₁_congr`,
and `specCSmulIso` so concrete instantiations keep heavy schemes folded. -/
lemma evalViaTriv₁_factor_rel_lift_smul {U' W S Z : Scheme.{0}}
    (p_op : U' ⟶ Z) (ω_g : InvertibleSheaf Z) (L : InvertibleSheaf S)
    (p_ω : W ⟶ U') (p_L : W ⟶ S)
    (e_fac : (InvertibleSheaf.pullback p_L).obj L ≅
      (InvertibleSheaf.pullback p_ω).obj ((InvertibleSheaf.pullback p_op).obj ω_g))
    (η : Spec (.of ℂ) ⟶ W) (η_U : Spec (.of ℂ) ⟶ U') (hηU : η ≫ p_ω = η_U)
    (z_g : Spec (.of ℂ) ⟶ Z) (hηp : (η ≫ p_ω) ≫ p_op = z_g) (hηUp : η_U ≫ p_op = z_g)
    (t_g : (InvertibleSheaf.pullback z_g).obj ω_g ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (z_L : Spec (.of ℂ) ⟶ S) (hz : η ≫ p_L = z_L)
    (t_L0 : (InvertibleSheaf.pullback z_L).obj L ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (c_sc : ℂ) (hc_sc : c_sc ≠ 0)
    (ht : (InvertibleSheaf.pullbackComp η p_L).inv.app L ≫
        (InvertibleSheaf.pullback η).map e_fac.hom ≫
        (InvertibleSheaf.pullbackComp η p_ω).hom.app ((InvertibleSheaf.pullback p_op).obj ω_g) ≫
        (liftTriv₁ p_op ω_g hηp t_g).hom =
      eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj L) hz) ≫
        t_L0.hom ≫ specCSmulHom c_sc)
    (k : ℕ) (s : Γ((TauCeti.tensorPow ((InvertibleSheaf.pullback p_op).obj ω_g) k).obj, ⊤))
    (V : S.Opens) (hV : ⊤ ≤ z_L ⁻¹ᵁ V) (σ : Γ(L.obj, V))
    (W₁ : W.Opens) (hW₁ : W₁ ≤ p_ω ⁻¹ᵁ ⊤) (hW₁V : W₁ ≤ p_L ⁻¹ᵁ V) (hη : LandsIn η W₁)
    (A B : Γ(W, W₁))
    (hrel : FactorSectionRel ((InvertibleSheaf.pullback p_op).obj ω_g) L p_ω p_L e_fac.symm
      k s V σ W₁ hW₁ hW₁V A B) :
    PointFn.ofSection A (.of ℂ) η * evalViaTriv₁ η_U (liftTriv₁ p_op ω_g hηUp t_g) k s =
      PointFn.ofSection B (.of ℂ) η *
        (c_sc * fromUnitSpecℂ (t_L0.hom.hom.app ⊤ (z_L.pullbackSectionsLE L.obj V ⊤ hV σ))) ^ k := by
  have hmain := evalViaTriv₁_factor_rel ((InvertibleSheaf.pullback p_op).obj ω_g) L p_ω p_L
    e_fac.symm η z_L hz (t_L0 ≪≫ specCSmulIso c_sc hc_sc) (liftTriv₁ p_op ω_g hηp t_g) ht k s
    V hV σ W₁ hW₁ hW₁V hη A B hrel
  have hev := evalViaTriv₁_congr hηU (liftTriv₁ p_op ω_g hηp t_g) (liftTriv₁ p_op ω_g hηUp t_g)
    (liftTriv₁_congr_hom p_op ω_g hηU hηp hηUp t_g) k s
  have hsm := fromUnitSpecℂ_trans_specCSmulIso L z_L t_L0 c_sc hc_sc V hV σ
  rw [← hev, hmain, hsm]

end AbstractComplexFactorEval

section ScalarSimplification

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Nonvanishing of `(rmMoebiusMap 1 γ z).toLinearMap.det` for every `γ : GL (Fin 2) F` and `z`. -/
lemma det_rmMoebiusMap_one_ne_zero (γ : GL (Fin 2) F) (z : HilbertHalfSpace F) :
    (rmMoebiusMap 1 γ z).toLinearMap.det ≠ 0 := by
  rw [det_rmMoebiusMap_one_eq]
  exact Finset.prod_ne_zero_iff.mpr fun w _ ↦ inv_ne_zero (UpperHalfPlane.denom_ne_zero _ _)

/-- Exact `z`-independent closed form for `(rmMoebiusMap 1 γ z).toLinearMap.det * (automorphyFactor 1 γ z)⁻¹`:
since `automorphyFactor 1 γ z = detNormFactor 1 γ * (rmMoebiusMap 1 γ z).toLinearMap.det`, the
product equals `(detNormFactor 1 γ)⁻¹` for every `γ : GL (Fin 2) F` and `z : HilbertHalfSpace F`. -/
theorem rmMoebiusMap_det_mul_automorphyFactor_inv (γ : GL (Fin 2) F) (z : HilbertHalfSpace F) :
    (rmMoebiusMap 1 γ z).toLinearMap.det * (automorphyFactor 1 γ z)⁻¹ =
      (detNormFactor 1 γ)⁻¹ := by
  have hprod : automorphyFactor 1 γ z =
      detNormFactor 1 γ * (rmMoebiusMap 1 γ z).toLinearMap.det := by
    rw [automorphyFactor, det_rmMoebiusMap_one_eq]
    congr 1
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    exact zpow_neg_one _
  rw [hprod, mul_inv, mul_comm (detNormFactor 1 γ)⁻¹,
    mul_inv_cancel_left₀ (det_rmMoebiusMap_one_ne_zero γ z)]

/-- Weight-1 cocycle law for `rmSlash1MinorFn` along `γ₁ * γ₂` (`γ₁, γ₂ ∈ GL2Plus F`). -/
lemma automorphyFactor_one_mul_rmSlash1MinorFn
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F)
    {γ₁ γ₂ : GL (Fin 2) F} (h₁ : γ₁ ∈ GL2Plus F) (h₂ : γ₂ ∈ GL2Plus F)
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1))
    (τ : HilbertHalfSpace F) :
    automorphyFactor 1 γ₂ τ * rmSlash1MinorFn M c γ₁ m (γ₂ • τ) =
      rmSlash1MinorFn M c (γ₁ * γ₂) m τ := by
  rw [rmSlash1MinorFn_eq, rmSlash1MinorFn_eq, automorphyFactor_one_mul h₁ h₂ τ, mul_smul]
  ring

end ScalarSimplification

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
