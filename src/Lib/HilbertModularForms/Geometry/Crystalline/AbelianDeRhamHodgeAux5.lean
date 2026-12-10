module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianDeRhamHodgeAux3
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianDeRhamHodgeAux4
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Homology.AddCommGrpCat.Basic

/-!
# Auxiliary Lemmas for Char-2-Safe Degree-1 Hodge Degeneration (Part 5)

Bicomplex differential projections (`bi_d_proj02`, `bi_d_proj11`, `bi_d_proj20`), `cupZMap`
coordinate comparison helper, Step 4 (`prod_h1_p2_lift`), and Step 5a (`prod_h1_kill_col0`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules MonoidalCategory
open CartesianMonoidalCategory MonObj
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

lemma bi_d_proj02 (Kbi : HomologicalComplex₂ AddCommGrpCat.{u} (.up ℕ) (.up ℕ)) :
    (Kbi.total (.up ℕ)).d 1 2 ≫ biProj2 Kbi 0 2 = biProj1 Kbi 0 1 ≫ (Kbi.X 0).d 1 2 := by
  refine HomologicalComplex₂.total.hom_ext _ fun p q hpq ↦ ?_
  have hpq' : p + q = 1 := hpq
  rw [Kbi.total_d, Preadditive.add_comp, Preadditive.comp_add]
  rcases (by omega : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Kbi.ι_D₁_assoc (.up ℕ) 1 2 0 1 rfl, Kbi.d₁_eq (.up ℕ) (ComplexShape.up_mk 0 1 rfl) 1 2 rfl, Linear.units_smul_comp, Category.assoc,
      Kbi.ι_D₂_assoc (.up ℕ) 1 2 0 1 rfl, Kbi.d₂_eq (.up ℕ) 0 (ComplexShape.up_mk 1 2 rfl) 2 rfl, Linear.units_smul_comp, Category.assoc]; simp [biProj2, biProj1]
  · rw [Kbi.ι_D₁_assoc (.up ℕ) 1 2 1 0 rfl, Kbi.d₁_eq (.up ℕ) (ComplexShape.up_mk 1 2 rfl) 0 2 rfl, Linear.units_smul_comp, Category.assoc,
      Kbi.ι_D₂_assoc (.up ℕ) 1 2 1 0 rfl, Kbi.d₂_eq (.up ℕ) 1 (ComplexShape.up_mk 0 1 rfl) 2 rfl, Linear.units_smul_comp, Category.assoc]; simp [biProj2, biProj1]

lemma bi_d_proj11 (Kbi : HomologicalComplex₂ AddCommGrpCat.{u} (.up ℕ) (.up ℕ)) :
    (Kbi.total (.up ℕ)).d 1 2 ≫ biProj2 Kbi 1 1 =
      biProj1 Kbi 0 1 ≫ (Kbi.d 0 1).f 1 - biProj1 Kbi 1 0 ≫ (Kbi.X 1).d 0 1 := by
  refine HomologicalComplex₂.total.hom_ext _ fun p q hpq ↦ ?_
  have hpq' : p + q = 1 := hpq
  rw [Kbi.total_d, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_sub]
  rcases (by omega : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Kbi.ι_D₁_assoc (.up ℕ) 1 2 0 1 rfl, Kbi.d₁_eq (.up ℕ) (ComplexShape.up_mk 0 1 rfl) 1 2 rfl, Linear.units_smul_comp, Category.assoc,
      Kbi.ι_D₂_assoc (.up ℕ) 1 2 0 1 rfl, Kbi.d₂_eq (.up ℕ) 0 (ComplexShape.up_mk 1 2 rfl) 2 rfl, Linear.units_smul_comp, Category.assoc]; simp [biProj2, biProj1]
  · rw [Kbi.ι_D₁_assoc (.up ℕ) 1 2 1 0 rfl, Kbi.d₁_eq (.up ℕ) (ComplexShape.up_mk 1 2 rfl) 0 2 rfl, Linear.units_smul_comp, Category.assoc,
      Kbi.ι_D₂_assoc (.up ℕ) 1 2 1 0 rfl, Kbi.d₂_eq (.up ℕ) 1 (ComplexShape.up_mk 0 1 rfl) 2 rfl, Linear.units_smul_comp, Category.assoc]; simp [biProj2, biProj1]

lemma bi_d_proj20 (Kbi : HomologicalComplex₂ AddCommGrpCat.{u} (.up ℕ) (.up ℕ)) :
    (Kbi.total (.up ℕ)).d 1 2 ≫ biProj2 Kbi 2 0 = biProj1 Kbi 1 0 ≫ (Kbi.d 1 2).f 0 := by
  refine HomologicalComplex₂.total.hom_ext _ fun p q hpq ↦ ?_
  have hpq' : p + q = 1 := hpq
  rw [Kbi.total_d, Preadditive.add_comp, Preadditive.comp_add]
  rcases (by omega : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Kbi.ι_D₁_assoc (.up ℕ) 1 2 0 1 rfl, Kbi.d₁_eq (.up ℕ) (ComplexShape.up_mk 0 1 rfl) 1 2 rfl, Linear.units_smul_comp, Category.assoc,
      Kbi.ι_D₂_assoc (.up ℕ) 1 2 0 1 rfl, Kbi.d₂_eq (.up ℕ) 0 (ComplexShape.up_mk 1 2 rfl) 2 rfl, Linear.units_smul_comp, Category.assoc]; simp [biProj2, biProj1]
  · rw [Kbi.ι_D₁_assoc (.up ℕ) 1 2 1 0 rfl, Kbi.d₁_eq (.up ℕ) (ComplexShape.up_mk 1 2 rfl) 0 2 rfl, Linear.units_smul_comp, Category.assoc,
      Kbi.ι_D₂_assoc (.up ℕ) 1 2 1 0 rfl, Kbi.d₂_eq (.up ℕ) 1 (ComplexShape.up_mk 0 1 rfl) 2 rfl, Linear.units_smul_comp, Category.assoc]; simp [biProj2, biProj1]

lemma castCol1_inv_id (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    {N : ℕ} (U' : ULift.{u} (Fin N) → A.toScheme.Opens) (i : ULift.{u} (Fin N)) :
    let π := A.toOver.hom; let P := (A.prod A).toScheme
    let p₁ : P ⟶ A.toScheme := pullback.fst π π; let p₂ : P ⟶ A.toScheme := pullback.snd π π
    let _ : ULift.{u} (Fin N) → P.Opens := fun j ↦ p₁ ⁻¹ᵁ U' j
    let U₂ : ULift.{u} (Fin N) → P.Opens := fun j ↦ p₂ ⁻¹ᵁ U' j
    let F_P := (Scheme.Modules.toSheaf P).obj (unitMod P)
    let castCol1 := (cechComplexFunctor U₂).map (Functor.whiskerRight (NatTrans.op
      (prod.functor.map (homOfLE (p₁.preimage_finite_product (fun _ : Fin 1 ↦ U' i)).le))) F_P.obj)
    let invCast1 := (cechComplexFunctor U₂).map (Functor.whiskerRight (NatTrans.op
      (prod.functor.map (homOfLE (p₁.preimage_finite_product (fun _ : Fin 1 ↦ U' i)).ge))) F_P.obj)
    castCol1 ≫ invCast1 = 𝟙 _ ∧ invCast1 ≫ castCol1 = 𝟙 _ := by
  intro π P p₁ p₂ U₁ U₂ F_P castCol1 invCast1
  have mk_id : ∀ {V₁ V₂ : P.Opens} (h₁ : V₁ ⟶ V₂) (h₂ : V₂ ⟶ V₁),
      Functor.whiskerRight (NatTrans.op (prod.functor.map h₁)) F_P.obj ≫
        Functor.whiskerRight (NatTrans.op (prod.functor.map h₂)) F_P.obj = 𝟙 _ := fun h₁ h₂ ↦ by
    ext W; dsimp only [Functor.whiskerRight_app, NatTrans.comp_app, NatTrans.id_app]; rw [← F_P.obj.map_comp]
    exact ConcreteCategory.congr_hom ((congrArg F_P.obj.map (Subsingleton.elim _ (𝟙 _))).trans (F_P.obj.map_id _)) _
  exact ⟨by rw [← (cechComplexFunctor U₂).map_comp, mk_id, (cechComplexFunctor U₂).map_id],
    by rw [← (cechComplexFunctor U₂).map_comp, mk_id, (cechComplexFunctor U₂).map_id]⟩

lemma cupZMap_f_1_ι {Z : TopCat.{u}} {I₁ I₂ : Type u} (U' : I₁ → TopologicalSpace.Opens Z)
    (V' : I₂ → TopologicalSpace.Opens Z) (N : (TopologicalSpace.Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u})
    {p q : ℕ} (hpq : p + q = 1) (c : Fin 2 → I₁ × I₂) (y : ((cechBi U' V' N).X p).X q) :
    (Pi.π (fun d ↦ N.obj (op (∏ᶜ fun j ↦ prodCov U' V' (d j)))) c).hom
      ((cechXIso (prodCov U' V') N 1).hom.hom (((cupZMap U' V' N).f 1).hom
        (((cechBi U' V' N).ιTotal (.up ℕ) p q 1 hpq).hom y))) =
      (N.map (homOfLE (prodCov_le_inter U' V' hpq c)).op).hom
        ((cechBiComp U' V' N (fun i : Fin (p + 1) ↦ (c (Fin.castLE (by omega) i)).1)
          (fun j : Fin (q + 1) ↦ (c (Fin.cast (by omega) (Fin.natAdd p j))).2)).hom y) := by
  have h1 : (cechBi U' V' N).ιTotal (.up ℕ) p q 1 hpq ≫ (cupZMap U' V' N).f 1 ≫
      (cechXIso (prodCov U' V') N 1).hom ≫ Pi.π (fun d ↦ N.obj (op (∏ᶜ fun j ↦ prodCov U' V' (d j)))) c =
      cechBiComp U' V' N (fun i : Fin (p + 1) ↦ (c (Fin.castLE (by omega) i)).1)
        (fun j : Fin (q + 1) ↦ (c (Fin.cast (by omega) (Fin.natAdd p j))).2) ≫
        N.map (homOfLE (prodCov_le_inter U' V' hpq c)).op := by
    dsimp only [cupZMap]; erw [HomologicalComplex₂.ι_totalDesc_assoc]
    rw [cechXIso_hom_π]; erw [Pi.lift_comp_π]; rfl
  exact ConcreteCategory.congr_hom h1 y

lemma cechBiComp_congr {Z : TopCat.{u}} {I₁ I₂ : Type u} (U' : I₁ → TopologicalSpace.Opens Z)
    (V' : I₂ → TopologicalSpace.Opens Z) (N : (TopologicalSpace.Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u})
    {p q : ℕ} {a a' : Fin (p + 1) → I₁} {b b' : Fin (q + 1) → I₂} (ha : a = a') (hb : b = b')
    {W : TopologicalSpace.Opens Z} (h₁ : W ≤ ((∏ᶜ fun i ↦ U' (a i)) ⨯ (∏ᶜ fun j ↦ V' (b j))))
    (h₂ : W ≤ ((∏ᶜ fun i ↦ U' (a' i)) ⨯ (∏ᶜ fun j ↦ V' (b' j)))) :
    cechBiComp U' V' N a b ≫ N.map (homOfLE h₁).op =
      cechBiComp U' V' N a' b' ≫ N.map (homOfLE h₂).op := by
  subst ha hb; rfl

lemma prod_h1_p2_lift (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    {N : ℕ} (U' : ULift.{u} (Fin N) → A.toScheme.Opens)
    (hU' : ∀ s : Finset (ULift.{u} (Fin N)), s.Nonempty → IsAffineOpen (s.inf U'))
    (hcovU' : ⨆ i, U' i = ⊤)
    (h0 : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 0
      Nonempty (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0 ≃ₗ[R] R)) :
    let X := A.toScheme; let π := A.toOver.hom; let P := (A.prod A).toScheme
    let p₁ : P ⟶ X := pullback.fst π π; let p₂ : P ⟶ X := pullback.snd π π
    letI : X.Over (Spec (.of R)) := ⟨π⟩; letI : P.Over (Spec (.of R)) := ⟨(A.prod A).toOver.hom⟩
    haveI : IsProper π := A.isProper; haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
    haveI : IsSeparated (X ↘ Spec (.of R)) := (inferInstance : IsSeparated π)
    haveI : IsProper (A.prod A).toOver.hom := (A.prod A).isProper
    haveI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace (A.prod A).toOver.hom
    haveI : IsSeparated (P ↘ Spec (.of R)) := (inferInstance : IsSeparated (A.prod A).toOver.hom)
    haveI : p₂.IsOver (Spec (.of R)) := ⟨pullback.condition.symm⟩
    let U₁ : ULift.{u} (Fin N) → P.Opens := fun i ↦ p₁ ⁻¹ᵁ U' i
    let U₂ : ULift.{u} (Fin N) → P.Opens := fun j ↦ p₂ ⁻¹ᵁ U' j
    let V := prodCov U₁ U₂
    ∀ (hV : ∀ s : Finset (ULift.{u} (Fin N) × ULift.{u} (Fin N)), s.Nonempty → IsAffineOpen (s.inf V))
      (hcovV : ⨆ k, V k = ⊤) (b_H : ((cechComplexFunctor U').obj ((sectionsBasePresheafFunctor R).obj (unitMod X))).homology 1),
      let F_P := (Scheme.Modules.toSheaf P).obj (unitMod P)
      let Kbi := cechBi U₁ U₂ F_P.obj; let Tbi := Kbi.total (.up ℕ)
      let C_col (W : X.Opens) := (cechComplexFunctor U₂).obj ((prod.functor.obj (p₁ ⁻¹ᵁ W)).op ⋙ F_P.obj)
      let W₁ (i : ULift.{u} (Fin N)) : X.Opens := ∏ᶜ fun (_ : Fin 1) ↦ U' i
      let castCol1 (i : ULift.{u} (Fin N)) := (cechComplexFunctor U₂).map (Functor.whiskerRight (NatTrans.op
        (prod.functor.map (homOfLE (p₁.preimage_finite_product (fun _ : Fin 1 ↦ U' i)).le))) F_P.obj)
      ∃ (z_b : Tbi.cycles 1) (zb : ∀ a : Fin 1 → ULift.{u} (Fin N), (C_col (W₁ (a 0))).cycles 1),
        (∀ a : Fin 1 → ULift.{u} (Fin N),
          letI : Algebra R Γ(X, W₁ (a 0)) := sectionsAlgebraOver R X (W₁ (a 0))
          (prodColH1Equiv R A U' hU' h0 (by dsimp only [W₁]; rw [pi_opens_eq_inf_image U' (fun _ ↦ a 0)]; exact hU' _ (Finset.univ_nonempty.image _))).val
            ((1 : Γ(X, W₁ (a 0))) ⊗ₜ[R] b_H) = ((C_col (W₁ (a 0))).homologyπ 1).hom (zb a)) ∧
        (∀ i, ((castCol1 i).f 1).hom (((biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ i)).f 1).hom
            ((biProj1 Kbi 0 1).hom ((Tbi.iCycles 1).hom z_b))) =
          ((C_col (W₁ i)).iCycles 1).hom (zb (fun _ ↦ i))) ∧
        (HomologicalComplex.homologyMap (cupZMap U₁ U₂ F_P.obj) 1).hom ((Tbi.homologyπ 1).hom z_b) =
          (HomologicalComplex.homologyMap ((cechComplexFunctor V).map
            (eqToIso (rfl : F_P.obj = (unitMod P).presheaf).symm).hom) 1).hom
            (cohToCechGrp R P V hV hcovV (cechPullbackHom R p₂ 1
              (homologyCechComplexLinearEquiv U' hU' hcovU' (unitMod X) 1 b_H))) := by
  intro X π P p₁ p₂ U₁ U₂ V hV hcovV b_H F_P Kbi Tbi C_col W₁ castCol1
  let _ : X.Over (Spec (.of R)) := ⟨π⟩; let _ : P.Over (Spec (.of R)) := ⟨(A.prod A).toOver.hom⟩
  have : IsProper π := A.isProper; have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have : IsSeparated (X ↘ Spec (.of R)) := (inferInstance : IsSeparated π)
  have : IsProper (A.prod A).toOver.hom := (A.prod A).isProper
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace (A.prod A).toOver.hom
  have : IsSeparated (P ↘ Spec (.of R)) := (inferInstance : IsSeparated (A.prod A).toOver.hom)
  have : p₂.IsOver (Spec (.of R)) := ⟨pullback.condition.symm⟩
  let _ : Module R (Cohomology (unitMod X) 1) := cohomologyBaseModule R X (unitMod X) 1
  let C_X := (cechComplexFunctor U').obj ((sectionsBasePresheafFunctor R).obj (unitMod X))
  have hW₁ (i : ULift.{u} (Fin N)) : IsAffineOpen (W₁ i) := by
    dsimp only [W₁]; rw [pi_opens_eq_inf_image U' (fun _ ↦ i)]; exact hU' _ (Finset.univ_nonempty.image _)
  let _ (i : ULift.{u} (Fin N)) : Algebra R Γ(X, W₁ i) := sectionsAlgebraOver R X (W₁ i)
  obtain ⟨b_cyc, hb_cyc⟩ := C_X.moduleCat_homologyπ_surjective 1 b_H
  let φ₂ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ (fun j ↦ p₂ ⁻¹ᵁ U' j) :=
    ⟨Prod.snd, fun k ↦ homOfLE inf_le_right⟩
  obtain ⟨z_p₂, hz_p₂_hom, hz_p₂_coord⟩ := cechPullbackHom_eval R p₂ U' V hU' hV hcovU' hcovV φ₂ b_cyc
  have hz_b_ex : ∀ a : Fin 1 → ULift.{u} (Fin N), ∃ zb_a : (C_col (W₁ (a 0))).cycles 1,
      ((C_col (W₁ (a 0))).iCycles 1).hom zb_a =
        ((prodColIso R A U' hU' h0 (hW₁ (a 0))).val.hom.f 1).hom
          ((1 : Γ(X, W₁ (a 0))) ⊗ₜ[R] (C_X.iCycles 1).hom b_cyc) ∧
      (prodColH1Equiv R A U' hU' h0 (hW₁ (a 0))).val ((1 : Γ(X, W₁ (a 0))) ⊗ₜ[R] b_H) =
        ((C_col (W₁ (a 0))).homologyπ 1).hom zb_a := fun a ↦ by
    rw [← hb_cyc]; exact (prodColH1Equiv R A U' hU' h0 (hW₁ (a 0))).prop 1 b_cyc
  choose zb hzb_cyc hzb_hom using hz_b_ex
  let invCast1A (a : Fin 1 → ULift.{u} (Fin N)) := (cechComplexFunctor U₂).map (Functor.whiskerRight (NatTrans.op
    (prod.functor.map (homOfLE (by
      have ha : a = fun _ ↦ a 0 := funext fun j ↦ by fin_cases j; rfl
      have hle : (∏ᶜ fun l ↦ U₁ (a l)) ≤ p₁ ⁻¹ᵁ W₁ (a 0) := by
        rw [ha]; exact (p₁.preimage_finite_product (fun _ : Fin 1 ↦ U' (a 0))).ge
      exact hle)))) F_P.obj)
  let y₀₁_b : (Kbi.X 0).X 1 := (cechXIso U₁ ((presheafCechComplex U₂ F_P.obj).X 1) 0).inv.hom
    (mkProd (fun a : Fin 1 → ULift.{u} (Fin N) ↦ ((presheafCechComplex U₂ F_P.obj).X 1).obj (op (∏ᶜ fun l ↦ U₁ (a l))))
      fun a ↦ ((invCast1A a).f 1).hom (((C_col (W₁ (a 0))).iCycles 1).hom (zb a)))
  have hy₀₁_b_col (i : ULift.{u} (Fin N)) : ((castCol1 i).f 1).hom (((biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ i)).f 1).hom y₀₁_b) =
      ((C_col (W₁ i)).iCycles 1).hom (zb (fun _ ↦ i)) := by
    have h1 : ((biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ i)).f 1).hom y₀₁_b =
        ((invCast1A (fun _ ↦ i)).f 1).hom (((C_col (W₁ i)).iCycles 1).hom (zb (fun _ ↦ i))) := by
      dsimp only [biColProj, y₀₁_b]
      erw [← ConcreteCategory.comp_apply, (cechXIso U₁ ((presheafCechComplex U₂ F_P.obj).X 1) 0).inv_hom_id_assoc]
      exact hmkProd _ _ (fun _ ↦ i)
    rw [h1, ← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f,
      (castCol1_inv_id R A U' i).2, HomologicalComplex.id_f, ConcreteCategory.id_apply]
  have hy₀₁_b_d_vert : ((Kbi.X 0).d 1 2).hom y₀₁_b = 0 := by
    apply (AddCommGrpCat.mono_iff_injective (cechXIso U₁ ((presheafCechComplex U₂ F_P.obj).X 2) 0).hom).mp inferInstance
    refine Limits.Concrete.isLimit_ext _ (productIsProduct _) _ _ fun ⟨a⟩ ↦ ?_; simp only [map_zero]
    rw [show a = fun _ ↦ a 0 from funext fun j ↦ by fin_cases j; rfl]; dsimp only [productIsProduct, Fan.mk_π_app]
    change ((biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ a 0)).f 2).hom (((Kbi.X 0).d 1 2).hom y₀₁_b) = 0
    have hid2 := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (castCol1_inv_id R A U' (a 0)).1 2)
      (((biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ a 0)).f 2).hom (((Kbi.X 0).d 1 2).hom y₀₁_b))
    rw [HomologicalComplex.id_f, ConcreteCategory.id_apply] at hid2; rw [← hid2, HomologicalComplex.comp_f, ConcreteCategory.comp_apply]
    have h0' : ((castCol1 (a 0)).f 2).hom (((biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ a 0)).f 2).hom (((Kbi.X 0).d 1 2).hom y₀₁_b)) = 0 := by
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Category.assoc _ ((biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ a 0)).f 2) _,
        ← (biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ a 0)).comm 1 2, Category.assoc, ← (castCol1 (a 0)).comm 1 2,
        ← Category.assoc, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hy₀₁_b_col (a 0)]
      exact (C_col (W₁ (a 0))).addCommGrpCat_d_iCycles_apply 1 2 (zb (fun _ ↦ a 0))
    rw [h0', map_zero]
  have hy₀₁_b_coord (W_src : P.Opens) (a' : Fin 1 → ULift.{u} (Fin N))
      (hle : W_src ≤ ∏ᶜ fun l ↦ U₁ (a' l)) (c : Fin 2 → ULift.{u} (Fin N)) :
      (Pi.π (fun d : Fin 2 → ULift.{u} (Fin N) ↦ ((prod.functor.obj W_src).op ⋙ F_P.obj).obj (op (∏ᶜ fun j ↦ U₂ (d j)))) c).hom
        ((cechXIso U₂ ((prod.functor.obj W_src).op ⋙ F_P.obj) 1).hom.hom
          ((((presheafCechComplex U₂ F_P.obj).X 1).map (homOfLE hle).op).hom
            (((cechXIso U₁ ((presheafCechComplex U₂ F_P.obj).X 1) 0).hom ≫ Pi.π _ a').hom y₀₁_b))) =
        (F_P.obj.map (homOfLE ((leOfHom Limits.prod.snd).trans (p₂.preimage_finite_product fun j ↦ U' (c j)).ge :
          (W_src ⨯ (∏ᶜ fun j ↦ U₂ (c j))) ≤ p₂ ⁻¹ᵁ (∏ᶜ fun j ↦ U' (c j)))).op).hom ((p₂.app (∏ᶜ fun j ↦ U' (c j))).hom
            ((Pi.π (fun d : Fin 2 → ULift.{u} (Fin N) ↦ ((sectionsBasePresheafFunctor R).obj (unitMod X)).obj (op (∏ᶜ fun j ↦ U' (d j)))) c).hom
              ((cechXIso U' ((sectionsBasePresheafFunctor R).obj (unitMod X)) 1).hom.hom ((C_X.iCycles 1).hom b_cyc)))) := by
    let i₀ := a' 0
    have h_bcol : ((cechXIso U₁ ((presheafCechComplex U₂ F_P.obj).X 1) 0).hom ≫ Pi.π _ a').hom y₀₁_b =
        ((invCast1A a').f 1).hom (((C_col (W₁ i₀)).iCycles 1).hom (zb a')) := by
      dsimp only [y₀₁_b]
      erw [← ConcreteCategory.comp_apply, (cechXIso U₁ ((presheafCechComplex U₂ F_P.obj).X 1) 0).inv_hom_id_assoc]
      exact hmkProd _ _ a'
    rw [h_bcol, hzb_cyc a']
    let η_a := Functor.whiskerRight (NatTrans.op (prod.functor.map (homOfLE (by
      have ha : a' = fun _ ↦ i₀ := funext fun j ↦ by fin_cases j; rfl
      exact (by rw [ha]; exact (p₁.preimage_finite_product (fun _ : Fin 1 ↦ U' i₀)).ge :
        (∏ᶜ fun l ↦ U₁ (a' l)) ≤ p₁ ⁻¹ᵁ W₁ i₀))))) F_P.obj
    let η_h := Functor.whiskerRight (NatTrans.op (prod.functor.map (homOfLE hle))) F_P.obj
    have hm12 : (invCast1A a').f 1 ≫ ((presheafCechComplex U₂ F_P.obj).X 1).map (homOfLE hle).op ≫
        (cechXIso U₂ ((prod.functor.obj W_src).op ⋙ F_P.obj) 1).hom ≫ Pi.π _ c =
        (cechXIso U₂ ((prod.functor.obj (p₁ ⁻¹ᵁ W₁ i₀)).op ⋙ F_P.obj) 1).hom ≫ Pi.π _ c ≫
          η_a.app (op (∏ᶜ fun j ↦ U₂ (c j))) ≫ η_h.app (op (∏ᶜ fun j ↦ U₂ (c j))) := by
      erw [cechComplexFunctor_map_f_comp_cechXIso_hom_π U₂ η_h 1 c]
      rw [← Category.assoc, ← Category.assoc]
      erw [cechComplexFunctor_map_f_comp_cechXIso_hom_π U₂ η_a 1 c]; simp only [Category.assoc]
    erw [← ConcreteCategory.comp_apply (cechXIso U₂ _ 1).hom (Pi.π _ c),
      ← ConcreteCategory.comp_apply _ ((cechXIso U₂ _ 1).hom ≫ Pi.π _ c),
      ← ConcreteCategory.comp_apply ((invCast1A a').f 1), hm12, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    have hone : ∀ {S₁ S₂ : CommRingCat.{u}} (f : S₁ ⟶ S₂), ConcreteCategory.hom f 1 = 1 := fun f ↦ RingHom.map_one f.hom
    rw [(prodColIso R A U' hU' h0 (hW₁ i₀)).prop 1 (1 : Γ(X, W₁ i₀)) ((C_X.iCycles 1).hom b_cyc) c, hone, hone, _root_.one_mul]
    erw [ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply (F_P.obj.map _), ← F_P.obj.map_comp,
      ← ConcreteCategory.comp_apply (F_P.obj.map _), ← F_P.obj.map_comp]
    exact ConcreteCategory.congr_hom (congrArg (fun ψ ↦ F_P.obj.map (op ψ)) (Subsingleton.elim _ _)) _
  have hy₀₁_b_d_horiz : ((Kbi.d 0 1).f 1).hom y₀₁_b = 0 := by
    apply (AddCommGrpCat.mono_iff_injective (cechXIso U₁ ((presheafCechComplex U₂ F_P.obj).X 1) 1).hom).mp inferInstance
    refine Limits.Concrete.isLimit_ext _ (productIsProduct _) _ _ fun ⟨a⟩ ↦ ?_; simp only [map_zero]
    have hdiff := ConcreteCategory.congr_hom (cechComplexFunctor_obj_d_comp_cechXIso_hom_π U₁ ((presheafCechComplex U₂ F_P.obj).X 1) 0 a) y₀₁_b
    rw [Fin.sum_univ_two] at hdiff; simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul] at hdiff
    dsimp only [productIsProduct, Fan.mk_π_app]
    change (Pi.π (fun d : Fin 2 → ULift.{u} (Fin N) ↦ ((presheafCechComplex U₂ F_P.obj).X 1).obj (op (∏ᶜ fun l ↦ U₁ (d l)))) a).hom
      ((cechXIso U₁ ((presheafCechComplex U₂ F_P.obj).X 1) 1).hom.hom (((Kbi.d 0 1).f 1).hom y₀₁_b)) = 0
    erw [← ConcreteCategory.comp_apply, hdiff]
    rw [show ∀ (x y : (Kbi.X 0).X 1 ⟶ ((presheafCechComplex U₂ F_P.obj).X 1).obj (op (∏ᶜ fun l ↦ U₁ (a l)))),
        (x + -y).hom y₀₁_b = x.hom y₀₁_b - y.hom y₀₁_b from fun _ _ ↦ (sub_eq_add_neg _ _).symm, sub_eq_zero]
    apply (AddCommGrpCat.mono_iff_injective (cechXIso U₂ ((prod.functor.obj (∏ᶜ fun l ↦ U₁ (a l))).op ⋙ F_P.obj) 1).hom).mp inferInstance
    refine Limits.Concrete.isLimit_ext _ (productIsProduct _) _ _ fun ⟨c⟩ ↦ ?_; dsimp only [productIsProduct, Fan.mk_π_app]
    exact (hy₀₁_b_coord (∏ᶜ fun l ↦ U₁ (a l)) (a ∘ (0 : Fin 2).succAbove) (leOfHom (Pi.lift fun x ↦ Pi.π (fun j ↦ U₁ (a j)) ((0 : Fin 2).succAbove x))) c).trans
      (hy₀₁_b_coord (∏ᶜ fun l ↦ U₁ (a l)) (a ∘ (1 : Fin 2).succAbove) (leOfHom (Pi.lift fun x ↦ Pi.π (fun j ↦ U₁ (a j)) ((1 : Fin 2).succAbove x))) c).symm
  let y_b_raw : Tbi.X 1 := (Kbi.ιTotal (.up ℕ) 0 1 1 rfl).hom y₀₁_b
  have hy_b_d : (Tbi.d 1 2).hom y_b_raw = 0 := by
    dsimp only [y_b_raw]
    rw [← ConcreteCategory.comp_apply, Kbi.total_d, Preadditive.comp_add]
    change ((Kbi.ιTotal (.up ℕ) 0 1 1 rfl ≫ Kbi.D₁ (.up ℕ) 1 2).hom y₀₁_b) +
      ((Kbi.ιTotal (.up ℕ) 0 1 1 rfl ≫ Kbi.D₂ (.up ℕ) 1 2).hom y₀₁_b) = 0
    rw [Kbi.ι_D₁ (.up ℕ) 1 2 0 1 rfl, Kbi.d₁_eq (.up ℕ) (ComplexShape.up_mk 0 1 rfl) 1 2 rfl,
      Kbi.ι_D₂ (.up ℕ) 1 2 0 1 rfl, Kbi.d₂_eq (.up ℕ) 0 (ComplexShape.up_mk 1 2 rfl) 2 rfl]
    change ((_ : ℤˣ) : ℤ) • ((Kbi.d 0 1).f 1 ≫ Kbi.ιTotal (.up ℕ) 1 1 2 rfl).hom y₀₁_b +
      ((_ : ℤˣ) : ℤ) • (((Kbi.X 0).d 1 2) ≫ Kbi.ιTotal (.up ℕ) 0 2 2 rfl).hom y₀₁_b = 0
    rw [ConcreteCategory.comp_apply, hy₀₁_b_d_horiz, map_zero, smul_zero,
      ConcreteCategory.comp_apply, hy₀₁_b_d_vert, map_zero, smul_zero, add_zero]
  obtain ⟨z_b, hz_b⟩ := Tbi.addCommGrpCat_exists_iCycles_eq ((ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk 1 2 rfl)) y_b_raw hy_b_d
  refine ⟨z_b, zb, hzb_hom, fun i ↦ ?_, ?_⟩
  · have hyb : (biProj1 Kbi 0 1).hom ((Tbi.iCycles 1).hom z_b) = y₀₁_b := by
      rw [hz_b, ← ConcreteCategory.comp_apply, biProj1_id Kbi 0 1 rfl, ConcreteCategory.id_apply]
    rw [hyb]; exact hy₀₁_b_col i
  · refine cupZMap_eq_cohToCech R P U₁ U₂ hV hcovV z_b z_p₂ _ (by simpa [← hb_cyc] using hz_p₂_hom) fun c ↦ ?_; rw [hz_b, hz_p₂_coord c]
    have hle_c : (∏ᶜ fun l ↦ V (c l)) ≤ ((∏ᶜ fun _ : Fin 1 ↦ U₁ (c 0).1) ⨯ (∏ᶜ fun j : Fin 2 ↦ U₂ (c j).2)) :=
      (prodCov_le_inter U₁ U₂ (p := 0) (q := 1) rfl c).trans (le_of_eq (congrArg₂ (· ⨯ ·)
        (congrArg (fun f : Fin 1 → ULift.{u} (Fin N) ↦ ∏ᶜ fun i ↦ U₁ (f i)) (funext fun i ↦ by fin_cases i; rfl))
        (congrArg (fun f : Fin 2 → ULift.{u} (Fin N) ↦ ∏ᶜ fun j ↦ U₂ (f j)) (funext fun j ↦ by fin_cases j <;> rfl))))
    have hcupL : (Pi.π (fun d ↦ F_P.obj.obj (op (∏ᶜ fun j ↦ V (d j)))) c).hom
          ((cechXIso V F_P.obj 1).hom.hom (((cupZMap U₁ U₂ F_P.obj).f 1).hom y_b_raw)) =
        (F_P.obj.map (homOfLE hle_c).op).hom ((cechBiComp U₁ U₂ F_P.obj (fun _ : Fin 1 ↦ (c 0).1) (fun j : Fin 2 ↦ (c j).2)).hom y₀₁_b) :=
      (cupZMap_f_1_ι U₁ U₂ F_P.obj (p := 0) (q := 1) rfl c y₀₁_b).trans (ConcreteCategory.congr_hom
        (cechBiComp_congr U₁ U₂ F_P.obj (funext fun i ↦ by fin_cases i; rfl) (funext fun j ↦ by fin_cases j <;> rfl) _ hle_c) y₀₁_b)
    rw [hcupL]
    have hy_pt := hy₀₁_b_coord (∏ᶜ fun _ : Fin 1 ↦ U₁ (c 0).1) (fun _ ↦ (c 0).1) le_rfl (fun j ↦ (c j).2)
    have h_map_id : (((presheafCechComplex U₂ F_P.obj).X 1).map (homOfLE (le_rfl : (∏ᶜ fun _ : Fin 1 ↦ U₁ (c 0).1) ≤ _)).op).hom
        (((cechXIso U₁ ((presheafCechComplex U₂ F_P.obj).X 1) 0).hom ≫ Pi.π _ (fun _ ↦ (c 0).1)).hom y₀₁_b) =
      (((cechXIso U₁ ((presheafCechComplex U₂ F_P.obj).X 1) 0).hom ≫ Pi.π _ (fun _ ↦ (c 0).1)).hom y₀₁_b) := by
      rw [show (homOfLE (le_rfl : _) : _ ⟶ _) = 𝟙 _ from rfl, op_id, ((presheafCechComplex U₂ F_P.obj).X 1).map_id]; rfl
    rw [h_map_id] at hy_pt
    change (F_P.obj.map _).hom ((Pi.π (fun d : Fin 2 → ULift.{u} (Fin N) ↦
          ((prod.functor.obj (∏ᶜ fun _ : Fin 1 ↦ U₁ (c 0).1)).op ⋙ F_P.obj).obj (op (∏ᶜ fun j ↦ U₂ (d j)))) (fun j ↦ (c j).2)).hom
        ((cechXIso U₂ ((prod.functor.obj (∏ᶜ fun _ : Fin 1 ↦ U₁ (c 0).1)).op ⋙ F_P.obj) 1).hom.hom
          (((cechXIso U₁ ((presheafCechComplex U₂ F_P.obj).X 1) 0).hom ≫ Pi.π _ (fun _ ↦ (c 0).1)).hom y₀₁_b))) = _
    rw [hy_pt]; erw [← ConcreteCategory.comp_apply, ← F_P.obj.map_comp]
    exact ConcreteCategory.congr_hom (congrArg (fun ψ ↦ P.presheaf.map (op ψ)) (Subsingleton.elim _ _)) _

lemma prod_h1_kill_col0 (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    {N : ℕ} (U' : ULift.{u} (Fin N) → A.toScheme.Opens) :
    let X := A.toScheme; let π := A.toOver.hom; let P := (A.prod A).toScheme
    let p₁ : P ⟶ X := pullback.fst π π; let p₂ : P ⟶ X := pullback.snd π π
    let U₁ : ULift.{u} (Fin N) → P.Opens := fun i ↦ p₁ ⁻¹ᵁ U' i
    let U₂ : ULift.{u} (Fin N) → P.Opens := fun j ↦ p₂ ⁻¹ᵁ U' j
    let F_P := (Scheme.Modules.toSheaf P).obj (unitMod P)
    let Kbi := cechBi U₁ U₂ F_P.obj; let Tbi := Kbi.total (.up ℕ)
    let C_col (W : X.Opens) := (cechComplexFunctor U₂).obj ((prod.functor.obj (p₁ ⁻¹ᵁ W)).op ⋙ F_P.obj)
    let W₁ (i : ULift.{u} (Fin N)) : X.Opens := ∏ᶜ fun (_ : Fin 1) ↦ U' i
    let castCol1 (i : ULift.{u} (Fin N)) := (cechComplexFunctor U₂).map (Functor.whiskerRight (NatTrans.op
      (prod.functor.map (homOfLE (p₁.preimage_finite_product (fun _ : Fin 1 ↦ U' i)).le))) F_P.obj)
    ∀ (z' : Tbi.cycles 1),
      (∀ i : ULift.{u} (Fin N), ∃ c₀ : (C_col (W₁ i)).cycles 1,
        ((C_col (W₁ i)).iCycles 1).hom c₀ =
          ((castCol1 i).f 1).hom (((biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ i)).f 1).hom
            ((biProj1 Kbi 0 1).hom ((Tbi.iCycles 1).hom z'))) ∧
        ((C_col (W₁ i)).homologyπ 1).hom c₀ = 0) →
      ∃ (z'' : Tbi.cycles 1),
        (Tbi.homologyπ 1).hom z'' = (Tbi.homologyπ 1).hom z' ∧
        (Tbi.iCycles 1).hom z'' = (Kbi.ιTotal (.up ℕ) 1 0 1 rfl).hom
          ((biProj1 Kbi 1 0).hom ((Tbi.iCycles 1).hom z'')) ∧
        ((Kbi.X 1).d 0 1).hom ((biProj1 Kbi 1 0).hom ((Tbi.iCycles 1).hom z'')) = 0 ∧
        ((Kbi.d 1 2).f 0).hom ((biProj1 Kbi 1 0).hom ((Tbi.iCycles 1).hom z'')) = 0 := by
  intro X π P p₁ p₂ U₁ U₂ F_P Kbi Tbi C_col W₁ castCol1 z' hcol0
  let invCast1 (i : ULift.{u} (Fin N)) := (cechComplexFunctor U₂).map (Functor.whiskerRight (NatTrans.op
    (prod.functor.map (homOfLE (p₁.preimage_finite_product (fun _ : Fin 1 ↦ U' i)).ge))) F_P.obj)
  let y₀₁' := (biProj1 Kbi 0 1).hom ((Tbi.iCycles 1).hom z')
  have hw_ex (a : Fin 1 → ULift.{u} (Fin N)) : ∃ w_a :
      ((cechComplexFunctor U₂).obj ((prod.functor.obj (∏ᶜ fun l ↦ U₁ (a l))).op ⋙ F_P.obj)).X 0,
      (((cechComplexFunctor U₂).obj ((prod.functor.obj (∏ᶜ fun l ↦ U₁ (a l))).op ⋙ F_P.obj)).d 0 1).hom w_a =
        ((biColProj U₁ U₂ F_P.obj 0 a).f 1).hom y₀₁' := by
    rw [show a = fun _ ↦ a 0 from funext fun j ↦ by fin_cases j; rfl]
    obtain ⟨c₀, hc₀_cyc, hc₀_hom⟩ := hcol0 (a 0)
    obtain ⟨w₀, hw₀⟩ := ((C_col (W₁ (a 0))).addCommGrpCat_homologyπ_eq_zero_iff (m := 0)
      ((ComplexShape.up ℕ).prev_eq' (ComplexShape.up_mk 0 1 rfl)) c₀).1 hc₀_hom
    refine ⟨((invCast1 (a 0)).f 0).hom w₀, ?_⟩
    have hcomm_inv := ConcreteCategory.congr_hom ((invCast1 (a 0)).comm 0 1) w₀
    have hid_1 := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (castCol1_inv_id R A U' (a 0)).1 1)
      (((biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ a 0)).f 1).hom y₀₁')
    erw [← ConcreteCategory.comp_apply, hcomm_inv, ConcreteCategory.comp_apply, hw₀, hc₀_cyc,
      ← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f]
    exact hid_1
  choose w_sec hw_sec using hw_ex
  let w : (Kbi.X 0).X 0 :=
    (cechXIso U₁ ((presheafCechComplex U₂ F_P.obj).X 0) 0).inv.hom
      (mkProd (fun a : Fin 1 → ULift.{u} (Fin N) ↦
          ((presheafCechComplex U₂ F_P.obj).X 0).obj (op (∏ᶜ fun l ↦ U₁ (a l)))) w_sec)
  have hw_d01 : ((Kbi.X 0).d 0 1).hom w = y₀₁' := by
    apply (AddCommGrpCat.mono_iff_injective (cechXIso U₁ ((presheafCechComplex U₂ F_P.obj).X 1) 0).hom).mp inferInstance
    refine Limits.Concrete.isLimit_ext _ (productIsProduct _) _ _ fun ⟨a⟩ ↦ ?_
    have h1 := ConcreteCategory.congr_hom ((biColProj U₁ U₂ F_P.obj 0 a).comm 0 1) w
    change ((biColProj U₁ U₂ F_P.obj 0 a).f 1).hom (((Kbi.X 0).d 0 1).hom w) = ((biColProj U₁ U₂ F_P.obj 0 a).f 1).hom y₀₁'
    rw [← ConcreteCategory.comp_apply, ← h1, ConcreteCategory.comp_apply, ← hw_sec a]; congr 1; dsimp only [biColProj, w]
    erw [← ConcreteCategory.comp_apply, (cechXIso U₁ ((presheafCechComplex U₂ F_P.obj).X 0) 0).inv_hom_id_assoc]; exact hmkProd _ _ a
  let w_raw : Tbi.X 0 := (Kbi.ιTotal (.up ℕ) 0 0 0 rfl).hom w
  have hd_w_proj01 : (biProj1 Kbi 0 1).hom ((Tbi.d 0 1).hom w_raw) = y₀₁' := by
    dsimp only [w_raw]
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Kbi.total_d, Preadditive.add_comp, Preadditive.comp_add,
      Kbi.ι_D₁_assoc (.up ℕ) 0 1 0 0 rfl, Kbi.d₁_eq (.up ℕ) (ComplexShape.up_mk 0 1 rfl) 0 1 rfl, Linear.units_smul_comp,
      Category.assoc, biProj1_zero Kbi rfl (Or.inl one_ne_zero), Limits.comp_zero, smul_zero, zero_add,
      Kbi.ι_D₂_assoc (.up ℕ) 0 1 0 0 rfl, Kbi.d₂_eq (.up ℕ) 0 (ComplexShape.up_mk 0 1 rfl) 1 rfl, Linear.units_smul_comp,
      Category.assoc, biProj1_id Kbi 0 1 rfl, Category.comp_id]; simp [hw_d01]
  have hz''_d : (Tbi.d 1 2).hom ((Tbi.iCycles 1).hom z' - (Tbi.d 0 1).hom w_raw) = 0 := by
    rw [map_sub, Tbi.addCommGrpCat_d_iCycles_apply 1 2 z', ← ConcreteCategory.comp_apply, Tbi.d_comp_d, AddCommGrpCat.zero_apply, sub_zero]
  obtain ⟨z'', hz''⟩ := Tbi.addCommGrpCat_exists_iCycles_eq ((ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk 1 2 rfl))
    ((Tbi.iCycles 1).hom z' - (Tbi.d 0 1).hom w_raw) hz''_d
  have hy01_0 : (biProj1 Kbi 0 1).hom ((Tbi.iCycles 1).hom z'') = 0 := by rw [hz'', map_sub, hd_w_proj01, sub_self]
  refine ⟨z'', ?_, ?_, ?_, ?_⟩
  · symm; rw [← sub_eq_zero, ← map_sub]
    refine (Tbi.addCommGrpCat_homologyπ_eq_zero_iff (m := 0) ((ComplexShape.up ℕ).prev_eq' (ComplexShape.up_mk 0 1 rfl)) (z' - z'')).2 ⟨w_raw, ?_⟩
    rw [map_sub, hz'']; abel
  · have hs := ConcreteCategory.congr_hom (biSplit1 Kbi) ((Tbi.iCycles 1).hom z'')
    change _ = (biProj1 Kbi 0 1 ≫ Kbi.ιTotal (.up ℕ) 0 1 1 rfl).hom ((Tbi.iCycles 1).hom z'') +
      (biProj1 Kbi 1 0 ≫ Kbi.ιTotal (.up ℕ) 1 0 1 rfl).hom ((Tbi.iCycles 1).hom z'') at hs
    rw [ConcreteCategory.id_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hy01_0, map_zero, zero_add] at hs; exact hs
  · have h := ConcreteCategory.congr_hom (bi_d_proj11 Kbi) ((Tbi.iCycles 1).hom z'')
    have hsub : ((biProj1 Kbi 0 1 ≫ (Kbi.d 0 1).f 1 - biProj1 Kbi 1 0 ≫ (Kbi.X 1).d 0 1).hom ((Tbi.iCycles 1).hom z'')) =
      ((Kbi.d 0 1).f 1).hom ((biProj1 Kbi 0 1).hom ((Tbi.iCycles 1).hom z'')) -
      ((Kbi.X 1).d 0 1).hom ((biProj1 Kbi 1 0).hom ((Tbi.iCycles 1).hom z'')) := rfl
    rw [ConcreteCategory.comp_apply, Tbi.addCommGrpCat_d_iCycles_apply 1 2 z'', map_zero, hsub, hy01_0, map_zero, zero_sub] at h
    exact neg_eq_zero.mp h.symm
  · have h := ConcreteCategory.congr_hom (bi_d_proj20 Kbi) ((Tbi.iCycles 1).hom z'')
    rw [ConcreteCategory.comp_apply, Tbi.addCommGrpCat_d_iCycles_apply 1 2 z'', map_zero] at h; exact h.symm

end Lib.HilbertModularForms.Geometry.Crystalline
