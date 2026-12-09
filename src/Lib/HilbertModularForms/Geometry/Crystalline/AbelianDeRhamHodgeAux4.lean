module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianDeRhamHodgeAux3
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianOmegaPullbackAux2
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Homology.AddCommGrpCat.Basic

/-!
# Auxiliary Lemmas for Char-2-Safe Degree-1 Hodge Degeneration (Part 4)

Bicomplex degree-1/2 projection identities and column-class extraction/gluing (`prod_h1_col_glue`)
for `abelian_prod_h1_surj`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules MonoidalCategory
open CartesianMonoidalCategory MonObj
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

lemma prod_h1_col_glue (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    {N : ℕ} (U' : ULift.{u} (Fin N) → A.toScheme.Opens)
    (hU' : ∀ s : Finset (ULift.{u} (Fin N)), s.Nonempty → IsAffineOpen (s.inf U'))
    (hcovU' : ⨆ i, U' i = ⊤)
    (h0 : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 0
      Nonempty (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0 ≃ₗ[R] R))
    (hproj : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 1
      Module.Projective R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1))
    (y₀₁ : ((cechBi (fun i ↦ pullback.fst A.toOver.hom A.toOver.hom ⁻¹ᵁ U' i)
      (fun j ↦ pullback.snd A.toOver.hom A.toOver.hom ⁻¹ᵁ U' j)
      ((Scheme.Modules.toSheaf (A.prod A).toScheme).obj (unitMod (A.prod A).toScheme)).obj).X 0).X 1)
    (y₁₀ : ((cechBi (fun i ↦ pullback.fst A.toOver.hom A.toOver.hom ⁻¹ᵁ U' i)
      (fun j ↦ pullback.snd A.toOver.hom A.toOver.hom ⁻¹ᵁ U' j)
      ((Scheme.Modules.toSheaf (A.prod A).toScheme).obj (unitMod (A.prod A).toScheme)).obj).X 1).X 0)
    (hy₀₁_d : (((cechBi _ _ _).X 0).d 1 2).hom y₀₁ = 0)
    (hy_d11 : (((cechBi _ _ _).d 0 1).f 1).hom y₀₁ = (((cechBi _ _ _).X 1).d 0 1).hom y₁₀) :
    let X := A.toScheme; let π := A.toOver.hom; let P := (A.prod A).toScheme
    let p₁ : P ⟶ X := pullback.fst π π; let p₂ : P ⟶ X := pullback.snd π π
    letI : X.Over (Spec (.of R)) := ⟨π⟩
    let U₁ : ULift.{u} (Fin N) → P.Opens := fun i ↦ p₁ ⁻¹ᵁ U' i
    let U₂ : ULift.{u} (Fin N) → P.Opens := fun j ↦ p₂ ⁻¹ᵁ U' j
    let F_P := (Scheme.Modules.toSheaf P).obj (unitMod P)
    let C_X := (cechComplexFunctor U').obj ((sectionsBasePresheafFunctor R).obj (unitMod X))
    let C_col (W : X.Opens) := (cechComplexFunctor U₂).obj ((prod.functor.obj (p₁ ⁻¹ᵁ W)).op ⋙ F_P.obj)
    let W₁ (i : ULift.{u} (Fin N)) : X.Opens := ∏ᶜ fun (_ : Fin 1) ↦ U' i
    let castCol1 (i : ULift.{u} (Fin N)) :
        (cechComplexFunctor U₂).obj ((prod.functor.obj (∏ᶜ fun _ : Fin 1 ↦ U₁ i)).op ⋙ F_P.obj) ⟶
          C_col (W₁ i) :=
      (cechComplexFunctor U₂).map (Functor.whiskerRight
        (NatTrans.op (prod.functor.map (homOfLE (p₁.preimage_finite_product (fun _ : Fin 1 ↦ U' i)).le)))
        F_P.obj)
    ∃ b_H : C_X.homology 1, ∃ colCyc : ∀ i, (C_col (W₁ i)).cycles 1,
      (∀ i, ((C_col (W₁ i)).iCycles 1).hom (colCyc i) =
        ((castCol1 i).f 1).hom (((biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ i)).f 1).hom y₀₁)) ∧
      (∀ i, letI : Algebra R Γ(X, W₁ i) := sectionsAlgebraOver R X (W₁ i)
        (prodColH1Equiv R A U' hU' h0 (by rw [show W₁ i = (Finset.univ.image (fun _ : Fin 1 ↦ i)).inf U' from
          pi_opens_eq_inf_image U' (fun _ ↦ i)]; exact hU' _ (Finset.univ_nonempty.image _))).val
          ((1 : Γ(X, W₁ i)) ⊗ₜ[R] b_H) = ((C_col (W₁ i)).homologyπ 1).hom (colCyc i)) := by
  let X := A.toScheme; let π := A.toOver.hom; let P := (A.prod A).toScheme
  let p₁ : P ⟶ X := pullback.fst π π; let p₂ : P ⟶ X := pullback.snd π π
  let _ : X.Over (Spec (.of R)) := ⟨π⟩
  let _ : Module R (Cohomology (unitMod X) 1) := cohomologyBaseModule R X (unitMod X) 1
  let U₁ : ULift.{u} (Fin N) → P.Opens := fun i ↦ p₁ ⁻¹ᵁ U' i
  let U₂ : ULift.{u} (Fin N) → P.Opens := fun j ↦ p₂ ⁻¹ᵁ U' j
  let F_P := (Scheme.Modules.toSheaf P).obj (unitMod P)
  let Kbi := cechBi U₁ U₂ F_P.obj
  let W₁ (i : ULift.{u} (Fin N)) : X.Opens := ∏ᶜ fun (_ : Fin 1) ↦ U' i
  have hW₁ (i : ULift.{u} (Fin N)) : IsAffineOpen (W₁ i) := by
    dsimp only [W₁]; rw [pi_opens_eq_inf_image U' (fun _ ↦ i)]; exact hU' _ (Finset.univ_nonempty.image _)
  have hcovW₁ : ⨆ i, W₁ i = ⊤ := le_antisymm le_top fun x _ ↦ by
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcovU'.ge (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, by
      change x ∈ ∏ᶜ fun _ : Fin 1 ↦ U' i
      rw [pi_opens_eq_inf_image U' (fun _ ↦ i), Finset.inf_image]
      simpa using hi⟩
  let W₂ (ij : ULift.{u} (Fin N) × ULift.{u} (Fin N)) : X.Opens :=
    ∏ᶜ fun l : Fin 2 ↦ U' (![ij.1, ij.2] l)
  have hW₂ (ij : ULift.{u} (Fin N) × ULift.{u} (Fin N)) : IsAffineOpen (W₂ ij) := by
    dsimp only [W₂]; rw [pi_opens_eq_inf_image U' ![ij.1, ij.2]]; exact hU' _ (Finset.univ_nonempty.image _)
  have hle₂₁ (ij : ULift.{u} (Fin N) × ULift.{u} (Fin N)) : W₂ ij ≤ W₁ ij.1 :=
    leOfHom (Pi.lift fun _ ↦ Pi.π _ 0)
  have hle₂₂ (ij : ULift.{u} (Fin N) × ULift.{u} (Fin N)) : W₂ ij ≤ W₁ ij.2 :=
    leOfHom (Pi.lift fun _ ↦ Pi.π _ 1)
  let C_X := (cechComplexFunctor U').obj ((sectionsBasePresheafFunctor R).obj (unitMod X))
  let C_col (W : X.Opens) := (cechComplexFunctor U₂).obj ((prod.functor.obj (p₁ ⁻¹ᵁ W)).op ⋙ F_P.obj)
  let castCol1 (i : ULift.{u} (Fin N)) :
      (cechComplexFunctor U₂).obj ((prod.functor.obj (∏ᶜ fun _ : Fin 1 ↦ U₁ i)).op ⋙ F_P.obj) ⟶
        C_col (W₁ i) :=
    (cechComplexFunctor U₂).map (Functor.whiskerRight
      (NatTrans.op (prod.functor.map (homOfLE (p₁.preimage_finite_product (fun _ : Fin 1 ↦ U' i)).le)))
      F_P.obj)
  let castCol2 (a : Fin 2 → ULift.{u} (Fin N)) :
      (cechComplexFunctor U₂).obj ((prod.functor.obj (∏ᶜ fun l ↦ U₁ (a l))).op ⋙ F_P.obj) ⟶
        C_col (∏ᶜ fun l ↦ U' (a l)) :=
    (cechComplexFunctor U₂).map (Functor.whiskerRight
      (NatTrans.op (prod.functor.map (homOfLE (p₁.preimage_finite_product (fun l ↦ U' (a l))).le)))
      F_P.obj)
  have colCyc_ex (i : ULift.{u} (Fin N)) : ∃ z_i : (C_col (W₁ i)).cycles 1,
      ((C_col (W₁ i)).iCycles 1).hom z_i =
        ((castCol1 i).f 1).hom (((biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ i)).f 1).hom y₀₁) := by
    refine (C_col (W₁ i)).addCommGrpCat_exists_iCycles_eq
      ((ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk 1 2 rfl)) _ ?_
    have hd1 : ((biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ i)).f 1 ≫
          ((castCol1 i).f 1 ≫ (C_col (W₁ i)).d 1 2)).hom y₀₁ =
        (((Kbi.X 0).d 1 2) ≫ (biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ i)).f 2 ≫
          (castCol1 i).f 2).hom y₀₁ := by
      rw [(castCol1 i).comm 1 2, ← Category.assoc, (biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ i)).comm 1 2,
        Category.assoc]
    erw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, hd1, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, hy₀₁_d, map_zero, map_zero]
  choose colCyc hcolCyc using colCyc_ex
  let _ (i : ULift.{u} (Fin N)) : Algebra R Γ(X, W₁ i) := sectionsAlgebraOver R X (W₁ i)
  let _ (ij : ULift.{u} (Fin N) × ULift.{u} (Fin N)) : Algebra R Γ(X, W₂ ij) :=
    sectionsAlgebraOver R X (W₂ ij)
  let f_vec (i : ULift.{u} (Fin N)) : Γ(X, W₁ i) ⊗[R] C_X.homology 1 :=
    (prodColH1Equiv R A U' hU' h0 (hW₁ i)).val.symm (((C_col (W₁ i)).homologyπ 1).hom (colCyc i))
  have hf_compat (ij : ULift.{u} (Fin N) × ULift.{u} (Fin N)) :
      (structurePresheafResLinearMap X (hle₂₂ ij)).rTensor (C_X.homology 1) (f_vec ij.2) =
        (structurePresheafResLinearMap X (hle₂₁ ij)).rTensor (C_X.homology 1) (f_vec ij.1) := by
    apply (prodColH1Equiv R A U' hU' h0 (hW₂ ij)).val.injective
    rw [← prodCol_res_h1 R A U' hU' h0 (hW₁ ij.2) (hW₂ ij) (hle₂₂ ij),
      ← prodCol_res_h1 R A U' hU' h0 (hW₁ ij.1) (hW₂ ij) (hle₂₁ ij)]
    dsimp only [f_vec]
    rw [(prodColH1Equiv R A U' hU' h0 (hW₁ ij.2)).val.apply_symm_apply,
      (prodColH1Equiv R A U' hU' h0 (hW₁ ij.1)).val.apply_symm_apply]
    let resCol1 : C_col (W₁ ij.1) ⟶ C_col (W₂ ij) :=
      (cechComplexFunctor U₂).map (Functor.whiskerRight
        (NatTrans.op (prod.functor.map (homOfLE (p₁.preimage_mono (hle₂₁ ij))))) F_P.obj)
    let resCol2 : C_col (W₁ ij.2) ⟶ C_col (W₂ ij) :=
      (cechComplexFunctor U₂).map (Functor.whiskerRight
        (NatTrans.op (prod.functor.map (homOfLE (p₁.preimage_mono (hle₂₂ ij))))) F_P.obj)
    have hpi1 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality resCol1 1) (colCyc ij.1)
    have hpi2 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality resCol2 1) (colCyc ij.2)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hpi1 hpi2
    rw [hpi1, hpi2, ← sub_eq_zero, ← map_sub]
    change ((C_col (W₂ ij)).homologyπ 1).hom
        ((HomologicalComplex.cyclesMap resCol2 1).hom (colCyc ij.2) -
          (HomologicalComplex.cyclesMap resCol1 1).hom (colCyc ij.1)) = 0
    rw [(C_col (W₂ ij)).addCommGrpCat_homologyπ_eq_zero_iff (m := 0) (by simp)]
    let w_ij := ((castCol2 ![ij.1, ij.2]).f 0).hom
      (((biColProj U₁ U₂ F_P.obj 1 ![ij.1, ij.2]).f 0).hom y₁₀)
    refine ⟨w_ij, ?_⟩
    rw [map_sub, (C_col (W₁ ij.2)).addCommGrpCat_iCycles_cyclesMap_apply 1 resCol2,
      (C_col (W₁ ij.1)).addCommGrpCat_iCycles_cyclesMap_apply 1 resCol1, hcolCyc ij.2, hcolCyc ij.1]
    change ((C_col (W₂ ij)).d 0 1).hom w_ij =
      (resCol2.f 1).hom (((castCol1 ij.2).f 1).hom (((biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ ij.2)).f 1).hom y₀₁)) -
      (resCol1.f 1).hom (((castCol1 ij.1).f 1).hom (((biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ ij.1)).f 1).hom y₀₁))
    have hd_w : ((C_col (W₂ ij)).d 0 1).hom w_ij =
        ((castCol2 ![ij.1, ij.2]).f 1).hom
          (((biColProj U₁ U₂ F_P.obj 1 ![ij.1, ij.2]).f 1).hom (((Kbi.X 1).d 0 1).hom y₁₀)) := by
      dsimp only [w_ij]
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        (castCol2 ![ij.1, ij.2]).comm 0 1, ← Category.assoc,
        (biColProj U₁ U₂ F_P.obj 1 ![ij.1, ij.2]).comm 0 1, Category.assoc]
    rw [hd_w, ← hy_d11]
    apply (AddCommGrpCat.mono_iff_injective (cechXIso U₂ _ 1).hom).mp inferInstance
    refine Limits.Concrete.isLimit_ext _ (productIsProduct _) _ _ fun ⟨c⟩ ↦ ?_
    let wMap {A B : P.Opens} (h : A ≤ B) := Functor.whiskerRight (NatTrans.op (prod.functor.map (homOfLE h))) F_P.obj
    have hL := ConcreteCategory.congr_hom (cechComplexFunctor_map_f_comp_cechXIso_hom_π U₂ (wMap (p₁.preimage_finite_product
      (fun l ↦ U' (![ij.1, ij.2] l))).le) 1 c) (((biColProj U₁ U₂ F_P.obj 1 ![ij.1, ij.2]).f 1).hom (((Kbi.d 0 1).f 1).hom y₀₁))
    have hdiff := ConcreteCategory.congr_hom (cechComplexFunctor_obj_d_comp_cechXIso_hom_π U₁ ((presheafCechComplex U₂ F_P.obj).X 1) 0 ![ij.1, ij.2]) y₀₁
    have h_res2 := ConcreteCategory.congr_hom (cechComplexFunctor_map_f_comp_cechXIso_hom_π U₂ (wMap (p₁.preimage_mono (hle₂₂ ij))) 1 c)
      (((castCol1 ij.2).f 1).hom (((biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ ij.2)).f 1).hom y₀₁))
    have h_res1 := ConcreteCategory.congr_hom (cechComplexFunctor_map_f_comp_cechXIso_hom_π U₂ (wMap (p₁.preimage_mono (hle₂₁ ij))) 1 c)
      (((castCol1 ij.1).f 1).hom (((biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ ij.1)).f 1).hom y₀₁))
    have h_c2 := ConcreteCategory.congr_hom (cechComplexFunctor_map_f_comp_cechXIso_hom_π U₂ (wMap (p₁.preimage_finite_product
      (fun _ : Fin 1 ↦ U' ij.2)).le) 1 c) (((biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ ij.2)).f 1).hom y₀₁)
    have h_c1 := ConcreteCategory.congr_hom (cechComplexFunctor_map_f_comp_cechXIso_hom_π U₂ (wMap (p₁.preimage_finite_product
      (fun _ : Fin 1 ↦ U' ij.1)).le) 1 c) (((biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ ij.1)).f 1).hom y₀₁)
    dsimp only [productIsProduct, Fan.mk_π_app]
    simp only [ConcreteCategory.comp_apply] at hL h_res2 h_res1 h_c2 h_c1
    simp only [map_sub]; erw [hL, h_res2, h_res1, h_c2, h_c1]
    have hproj_d : ((Pi.π (fun d : Fin 2 → ULift.{u} (Fin N) ↦
          ((presheafCechComplex U₂ F_P.obj).X 1).obj (op (∏ᶜ fun l ↦ U₁ (d l)))) ![ij.1, ij.2])).hom
          ((cechXIso U₁ ((presheafCechComplex U₂ F_P.obj).X 1) 1).hom.hom (((Kbi.d 0 1).f 1).hom y₀₁)) =
        (((presheafCechComplex U₂ F_P.obj).X 1).map (homOfLE (leOfHom (Pi.lift fun x : Fin 1 ↦
            Pi.π (fun j ↦ U₁ (![ij.1, ij.2] j)) (Fin.succAbove 0 x)))).op).hom
          (((biColProj U₁ U₂ F_P.obj 0 (![ij.1, ij.2] ∘ Fin.succAbove 0)).f 1).hom y₀₁) -
        (((presheafCechComplex U₂ F_P.obj).X 1).map (homOfLE (leOfHom (Pi.lift fun x : Fin 1 ↦
            Pi.π (fun j ↦ U₁ (![ij.1, ij.2] j)) (Fin.succAbove 1 x)))).op).hom
          (((biColProj U₁ U₂ F_P.obj 0 (![ij.1, ij.2] ∘ Fin.succAbove 1)).f 1).hom y₀₁) := by
      erw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, hdiff, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul]
      rw [show ∀ (x y : ((cechComplexFunctor U₁).obj ((presheafCechComplex U₂ F_P.obj).X 1)).X 0 ⟶
            ((presheafCechComplex U₂ F_P.obj).X 1).obj (op (∏ᶜ fun l ↦ U₁ (![ij.1, ij.2] l)))),
          (x + -y).hom y₀₁ = x.hom y₀₁ - y.hom y₀₁ from fun _ _ ↦ (sub_eq_add_neg _ _).symm]
      refine congrArg₂ (· - ·)
        (congrArg (fun ψ : (∏ᶜ fun l ↦ U₁ (![ij.1, ij.2] l)) ⟶
            (∏ᶜ fun x ↦ U₁ (![ij.1, ij.2] (Fin.succAbove 0 x))) ↦
          (((presheafCechComplex U₂ F_P.obj).X 1).map ψ.op).hom _) (Subsingleton.elim _ _))
        (congrArg (fun ψ : (∏ᶜ fun l ↦ U₁ (![ij.1, ij.2] l)) ⟶
            (∏ᶜ fun x ↦ U₁ (![ij.1, ij.2] (Fin.succAbove 1 x))) ↦
          (((presheafCechComplex U₂ F_P.obj).X 1).map ψ.op).hom _) (Subsingleton.elim _ _))
    have hL2_app : ((biColProj U₁ U₂ F_P.obj 1 ![ij.1, ij.2]).f 1).hom (((Kbi.d 0 1).f 1).hom y₀₁) =
        ((Pi.π (fun d : Fin 2 → ULift.{u} (Fin N) ↦
          ((presheafCechComplex U₂ F_P.obj).X 1).obj (op (∏ᶜ fun l ↦ U₁ (d l)))) ![ij.1, ij.2])).hom
          ((cechXIso U₁ ((presheafCechComplex U₂ F_P.obj).X 1) 1).hom.hom (((Kbi.d 0 1).f 1).hom y₀₁)) := rfl
    rw [hL2_app, hproj_d, map_sub, map_sub, map_sub]
    let G_F {k : ℕ} (f : Fin k → ULift.{u} (Fin N)) := (prod.functor.obj (∏ᶜ fun x ↦ U₁ (f x))).op ⋙ F_P.obj
    have hface_col (f₁ f₂ : Fin 1 → ULift.{u} (Fin N)) (hf : f₁ = f₂) (i₀ : ULift.{u} (Fin N))
        (hf₂ : f₂ = fun _ ↦ i₀) (hle_f : (∏ᶜ fun l ↦ U₁ (![ij.1, ij.2] l)) ≤ ∏ᶜ fun x ↦ U₁ (f₁ x))
        (hle_m : W₂ ij ≤ W₁ i₀) :
        (F_P.obj.map ((prod.functor.map (homOfLE (p₁.preimage_finite_product
            (fun l ↦ U' (![ij.1, ij.2] l))).le)).app (∏ᶜ fun j ↦ U₂ (c j))).op).hom
          ((Pi.π (fun d ↦ (G_F ![ij.1, ij.2]).obj (op (∏ᶜ fun j ↦ U₂ (d j)))) c).hom
            ((cechXIso U₂ (G_F ![ij.1, ij.2]) 1).hom.hom
              ((((presheafCechComplex U₂ F_P.obj).X 1).map (homOfLE hle_f).op).hom
                (((biColProj U₁ U₂ F_P.obj 0 f₁).f 1).hom y₀₁)))) =
        (F_P.obj.map ((prod.functor.map (homOfLE (p₁.preimage_mono hle_m))).app (∏ᶜ fun j ↦ U₂ (c j))).op).hom
          ((F_P.obj.map ((prod.functor.map (homOfLE (p₁.preimage_finite_product
              (fun _ : Fin 1 ↦ U' i₀)).le)).app (∏ᶜ fun j ↦ U₂ (c j))).op).hom
            ((Pi.π (fun d ↦ (G_F (fun _ ↦ i₀)).obj (op (∏ᶜ fun j ↦ U₂ (d j)))) c).hom
              ((cechXIso U₂ (G_F (fun _ ↦ i₀)) 1).hom.hom (((biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ i₀)).f 1).hom y₀₁)))) := by
      subst hf hf₂
      have hm := ConcreteCategory.congr_hom (cechComplexFunctor_map_f_comp_cechXIso_hom_π U₂
        (wMap hle_f) 1 c) (((biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ i₀)).f 1).hom y₀₁)
      simp only [ConcreteCategory.comp_apply] at hm
      erw [hm]
      have hL_f (x : F_P.obj.obj (op ((∏ᶜ fun _ : Fin 1 ↦ U₁ i₀) ⨯ (∏ᶜ fun j ↦ U₂ (c j))))) :
          (F_P.obj.map ((prod.functor.map (homOfLE (p₁.preimage_finite_product
              (fun l ↦ U' (![ij.1, ij.2] l))).le)).app (∏ᶜ fun j ↦ U₂ (c j))).op).hom
            (((wMap hle_f).app (op (∏ᶜ fun j ↦ U₂ (c j)))).hom x) =
          (F_P.obj.map ((prod.functor.map (homOfLE (p₁.preimage_mono hle_m))).app (∏ᶜ fun j ↦ U₂ (c j))).op).hom
            ((F_P.obj.map ((prod.functor.map (homOfLE (p₁.preimage_finite_product
              (fun _ : Fin 1 ↦ U' i₀)).le)).app (∏ᶜ fun j ↦ U₂ (c j))).op).hom x) := by
        erw [← ConcreteCategory.comp_apply, ← F_P.obj.map_comp,
          ← ConcreteCategory.comp_apply, ← F_P.obj.map_comp]
        exact ConcreteCategory.congr_hom (congrArg (fun ψ ↦ F_P.obj.map (op ψ)) (Subsingleton.elim _ _)) x
      exact hL_f _
    erw [hface_col (![ij.1, ij.2] ∘ Fin.succAbove 0) _ rfl ij.2 (funext fun x ↦ by fin_cases x; rfl) _ (hle₂₂ ij),
      hface_col (![ij.1, ij.2] ∘ Fin.succAbove 1) _ rfl ij.1 (funext fun x ↦ by fin_cases x; rfl) _ (hle₂₁ ij)]
    refine congrArg₂ (· - ·) ?_ ?_ <;>
      dsimp only [wMap, Functor.whiskerRight_app, NatTrans.op_app]
  let H := C_X.homology 1
  let eH_X : H ≃ₗ[R] Cohomology (unitMod X) 1 :=
    homologyCechComplexLinearEquiv U' hU' hcovU' (unitMod X) 1
  have hProjH : Module.Projective R H := Module.Projective.of_equiv eH_X.symm
  have hFlatH : Module.Flat R H := Module.Flat.of_projective
  let _ : Algebra R Γ(X, ⊤) := sectionsAlgebraOver R X ⊤
  let resTop : Γ(X, ⊤) →ₗ[R] (∀ i : ULift.{u} (Fin N), Γ(X, W₁ i)) :=
    LinearMap.pi fun i ↦ structurePresheafResLinearMap X (W₁ i).leTop.le
  let diffW : (∀ i : ULift.{u} (Fin N), Γ(X, W₁ i)) →ₗ[R]
      (∀ ij : ULift.{u} (Fin N) × ULift.{u} (Fin N), Γ(X, W₂ ij)) :=
    LinearMap.pi fun ij ↦
      (structurePresheafResLinearMap X (hle₂₂ ij)).comp (LinearMap.proj ij.2) -
      (structurePresheafResLinearMap X (hle₂₁ ij)).comp (LinearMap.proj ij.1)
  have hexact : Function.Exact resTop diffW := by
    rw [LinearMap.exact_iff]; ext g
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hg
      have hcompat : TopCat.Presheaf.IsCompatible X.presheaf W₁ g := fun i j ↦ by
        have hij := sub_eq_zero.mp (congrFun hg (i, j))
        have hW_eq : W₁ i ⊓ W₁ j = W₂ (i, j) := by
          refine le_antisymm (leOfHom (Pi.lift fun l ↦ homOfLE (by
            rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨w, rfl⟩
            · exact inf_le_left.trans (Pi.π (fun _ : Fin 1 ↦ U' i) 0).le
            · simpa [Fin.eq_zero w] using inf_le_right.trans (Pi.π (fun _ : Fin 1 ↦ U' j) 0).le)))
            (le_inf (hle₂₁ (i, j)) (hle₂₂ (i, j)))
        have h := congrArg (X.presheaf.map (homOfLE hW_eq.le).op).hom hij
        erw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp,
          ← ConcreteCategory.comp_apply, ← X.presheaf.map_comp] at h
        exact h.symm
      obtain ⟨s, hs, -⟩ := X.sheaf.existsUnique_gluing' W₁ ⊤ (fun i ↦ (W₁ i).leTop)
        (le_of_eq hcovW₁.symm) g hcompat
      exact ⟨s, funext hs⟩
    · rintro ⟨s, rfl⟩; ext ij
      change (X.presheaf.map (homOfLE (hle₂₂ ij)).op).hom ((X.presheaf.map (W₁ ij.2).leTop.op).hom s) -
        (X.presheaf.map (homOfLE (hle₂₁ ij)).op).hom ((X.presheaf.map (W₁ ij.1).leTop.op).hom s) = 0
      erw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp,
        ← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
      rw [show (W₁ ij.2).leTop.op ≫ (homOfLE (hle₂₂ ij)).op = (W₂ ij).leTop.op from rfl,
        show (W₁ ij.1).leTop.op ≫ (homOfLE (hle₂₁ ij)).op = (W₂ ij).leTop.op from rfl, sub_self]
  have hEx := Module.Flat.rTensor_exact H hexact
  have hkill : (diffW.rTensor H) ((piTensorRightEquiv (fun i ↦ Γ(X, W₁ i)) H).symm f_vec) = 0 := by
    apply (piTensorRightEquiv (fun ij ↦ Γ(X, W₂ ij)) H).injective
    rw [map_zero]; ext ij
    have hcomm : ∀ (f : (∀ i, Γ(X, W₁ i)) ⊗[R] H),
        piTensorRightEquiv (fun ij ↦ Γ(X, W₂ ij)) H ((diffW.rTensor H) f) ij =
        (structurePresheafResLinearMap X (hle₂₂ ij)).rTensor H
          (piTensorRightEquiv (fun i ↦ Γ(X, W₁ i)) H f ij.2) -
        (structurePresheafResLinearMap X (hle₂₁ ij)).rTensor H
          (piTensorRightEquiv (fun i ↦ Γ(X, W₁ i)) H f ij.1) := fun f ↦ by
      refine TensorProduct.inductionOn f (fun g h ↦ ?_) (fun x₁ x₂ h₁ h₂ ↦ by
        simp only [map_add, Pi.add_apply, h₁, h₂]; abel)
      change piTensorRightEquiv (fun ij ↦ Γ(X, W₂ ij)) H (diffW g ⊗ₜ[R] h) ij =
        (structurePresheafResLinearMap X (hle₂₂ ij)).rTensor H
          (piTensorRightEquiv (fun i ↦ Γ(X, W₁ i)) H (g ⊗ₜ[R] h) ij.2) -
        (structurePresheafResLinearMap X (hle₂₁ ij)).rTensor H
          (piTensorRightEquiv (fun i ↦ Γ(X, W₁ i)) H (g ⊗ₜ[R] h) ij.1)
      change (diffW g ij) ⊗ₜ[R] h =
        (structurePresheafResLinearMap X (hle₂₂ ij)) (g ij.2) ⊗ₜ[R] h -
        (structurePresheafResLinearMap X (hle₂₁ ij)) (g ij.1) ⊗ₜ[R] h
      dsimp only [diffW]
      simp only [LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply]
      rw [TensorProduct.sub_tmul]
    rw [hcomm, (piTensorRightEquiv (fun i ↦ Γ(X, W₁ i)) H).apply_symm_apply, hf_compat ij, sub_self]
    rfl
  obtain ⟨t_top, ht_top⟩ := (LinearMap.exact_iff.mp hEx ▸ hkill :
    (piTensorRightEquiv (fun i ↦ Γ(X, W₁ i)) H).symm f_vec ∈ LinearMap.range (resTop.rTensor H))
  have hAppTop : IsIso π.appTop := isIso_appTop_abelian_of_h0 A h0
  have hIsoBase : IsIso ((X.baseRingToStructurePresheaf R).app (op ⊤)) := by
    rw [show (X.baseRingToStructurePresheaf R).app (op ⊤) = (Scheme.ΓSpecIso (.of R)).inv ≫ π.appTop from (by
      rw [Scheme.baseRingToStructurePresheaf_app_top]; exact CommRingCat.hom_ext
        (RingHom.ext fun r ↦ Scheme.Modules.baseRingToGlobalSections_apply R X r))]
    infer_instance
  let eTop : R ≃ₗ[R] Γ(X, ⊤) :=
    { toFun := algebraMap R Γ(X, ⊤), map_add' := map_add _,
      invFun := (asIso ((X.baseRingToStructurePresheaf R).app (op ⊤))).inv.hom,
      left_inv := ConcreteCategory.congr_hom (IsIso.hom_inv_id ((X.baseRingToStructurePresheaf R).app (op ⊤))),
      right_inv := ConcreteCategory.congr_hom (IsIso.inv_hom_id ((X.baseRingToStructurePresheaf R).app (op ⊤))),
      map_smul' := fun r s ↦ by rw [RingHom.id_apply, smul_eq_mul, Algebra.smul_def, map_mul] }
  let eTopH := (eTop.rTensor H).symm ≪≫ₗ TensorProduct.lid R H; let b_H : H := eTopH t_top
  have ht_top_eq : t_top = (1 : Γ(X, ⊤)) ⊗ₜ[R] b_H := by
    have h1 := eTopH.symm_apply_apply t_top
    change (eTop.rTensor H) ((TensorProduct.lid R H).symm b_H) = t_top at h1
    rw [← h1, TensorProduct.lid_symm_apply, LinearEquiv.rTensor_tmul]; congr 1; exact map_one (algebraMap R Γ(X, ⊤))
  refine ⟨b_H, colCyc, hcolCyc, fun i ↦ ?_⟩
  have h := congrArg (fun u ↦ piTensorRightEquiv (fun j ↦ Γ(X, W₁ j)) H u i) ht_top
  rw [(piTensorRightEquiv (fun j ↦ Γ(X, W₁ j)) H).apply_symm_apply] at h
  have hf_eq : f_vec i = (1 : Γ(X, W₁ i)) ⊗ₜ[R] b_H := by
    rw [← h, ht_top_eq, LinearMap.rTensor_tmul]
    change (X.presheaf.map (W₁ i).leTop.op).hom (1 : Γ(X, ⊤)) ⊗ₜ[R] b_H = _; rw [map_one]
  rw [← hf_eq]
  exact (prodColH1Equiv R A U' hU' h0 (hW₁ i)).val.apply_symm_apply _

lemma cupZMap_eq_cohToCech (R : Type u) [CommRing R] (P : Scheme.{u}) [P.Over (Spec (.of R))]
    {κ₁ κ₂ : Type u} (U₁ : κ₁ → P.Opens) (U₂ : κ₂ → P.Opens)
    (hV : ∀ s : Finset (κ₁ × κ₂), s.Nonempty → IsAffineOpen (s.inf (prodCov U₁ U₂)))
    (hcovV : ⨆ k, prodCov U₁ U₂ k = ⊤) :
    let F_P := (Scheme.Modules.toSheaf P).obj (unitMod P); let V := prodCov U₁ U₂
    let Kbi := cechBi U₁ U₂ F_P.obj; let Tbi := Kbi.total (.up ℕ)
    let C_VP := (cechComplexFunctor V).obj (unitMod P).presheaf
    ∀ (z : Tbi.cycles 1) (z_P : C_VP.cycles 1) (c_sol : Cohomology (unitMod P) 1),
      cohToCechGrp R P V hV hcovV c_sol = (C_VP.homologyπ 1).hom z_P →
      (∀ c : Fin 2 → κ₁ × κ₂,
        (Pi.π (fun d ↦ F_P.obj.obj (op (∏ᶜ fun j ↦ V (d j)))) c).hom
          ((cechXIso V F_P.obj 1).hom.hom (((cupZMap U₁ U₂ F_P.obj).f 1).hom ((Tbi.iCycles 1).hom z))) =
        (Pi.π (fun d ↦ (unitMod P).presheaf.obj (op (∏ᶜ fun j ↦ V (d j)))) c).hom
          ((cechXIso V (unitMod P).presheaf 1).hom.hom ((C_VP.iCycles 1).hom z_P))) →
      (HomologicalComplex.homologyMap (cupZMap U₁ U₂ F_P.obj) 1).hom ((Tbi.homologyπ 1).hom z) =
        (HomologicalComplex.homologyMap ((cechComplexFunctor V).map
          (eqToIso (rfl : F_P.obj = (unitMod P).presheaf).symm).hom) 1).hom
          (cohToCechGrp R P V hV hcovV c_sol) := by
  intro F_P V Kbi Tbi C_VP z z_P c_sol hz_P hcoord
  have hF_P_eq : F_P.obj = (unitMod P).presheaf := rfl; rw [hz_P]
  have hnat := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    ((cechComplexFunctor V).map (eqToIso hF_P_eq.symm).hom) 1) z_P
  have hnat_cup := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (cupZMap U₁ U₂ F_P.obj) 1) z
  rw [ConcreteCategory.comp_apply] at hnat hnat_cup; erw [hnat, hnat_cup]
  change (((cechComplexFunctor V).obj F_P.obj).homologyπ 1).hom _ = (((cechComplexFunctor V).obj F_P.obj).homologyπ 1).hom _
  congr 1; apply ((cechComplexFunctor V).obj F_P.obj).addCommGrpCat_iCycles_injective 1
  have hL1 := Tbi.addCommGrpCat_iCycles_cyclesMap_apply 1 (cupZMap U₁ U₂ F_P.obj) z
  have hR1 := C_VP.addCommGrpCat_iCycles_cyclesMap_apply 1 ((cechComplexFunctor V).map (eqToIso hF_P_eq.symm).hom) z_P
  erw [hL1, hR1]
  apply (AddCommGrpCat.mono_iff_injective (cechXIso V F_P.obj 1).hom).mp inferInstance
  refine Limits.Concrete.isLimit_ext _ (productIsProduct _) _ _ fun ⟨c⟩ ↦ ?_
  exact (hcoord c).trans (ConcreteCategory.congr_hom (cechComplexFunctor_map_f_comp_cechXIso_hom_π V
    (eqToIso hF_P_eq.symm).hom 1 c) ((C_VP.iCycles 1).hom z_P)).symm

end Lib.HilbertModularForms.Geometry.Crystalline
