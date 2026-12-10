module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianDeRhamHodgeAux2
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1CechPullback
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianDeRhamHodgeAux4
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianDeRhamHodgeAux5
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1BicomplexExact
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Homology.AddCommGrpCat.Basic

/-!
# Auxiliary Lemmas for Char-2-Safe Degree-1 Hodge Degeneration (Part 6)

Step 5b (`prod_h1_p1_lift`), `abelian_prod_h1_surj`, and `abelian_pullbackHom_mul_degree_one_ring`
(`m^* = p₁^* + p₂^*` on `H¹(A, 𝒪_A)` over any `[CommRing R]`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
namespace Lib.HilbertModularForms.Geometry.Crystalline
universe u

lemma prod_h1_p1_lift (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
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
    haveI : p₁.IsOver (Spec (.of R)) := ⟨rfl⟩
    let U₁ : ULift.{u} (Fin N) → P.Opens := fun i ↦ p₁ ⁻¹ᵁ U' i
    let U₂ : ULift.{u} (Fin N) → P.Opens := fun j ↦ p₂ ⁻¹ᵁ U' j
    let V := prodCov U₁ U₂
    ∀ (hV : ∀ s : Finset (ULift.{u} (Fin N) × ULift.{u} (Fin N)), s.Nonempty → IsAffineOpen (s.inf V))
      (hcovV : ⨆ k, V k = ⊤),
      let F_P := (Scheme.Modules.toSheaf P).obj (unitMod P)
      let Kbi := cechBi U₁ U₂ F_P.obj; let Tbi := Kbi.total (.up ℕ)
      ∀ (z'' : Tbi.cycles 1),
        ((Kbi.X 1).d 0 1).hom ((biProj1 Kbi 1 0).hom ((Tbi.iCycles 1).hom z'')) = 0 →
        ((Kbi.d 1 2).f 0).hom ((biProj1 Kbi 1 0).hom ((Tbi.iCycles 1).hom z'')) = 0 →
        (Tbi.iCycles 1).hom z'' = (Kbi.ιTotal (.up ℕ) 1 0 1 rfl).hom
          ((biProj1 Kbi 1 0).hom ((Tbi.iCycles 1).hom z'')) →
        ∃ a_sol : Cohomology (unitMod X) 1,
          (HomologicalComplex.homologyMap (cupZMap U₁ U₂ F_P.obj) 1).hom ((Tbi.homologyπ 1).hom z'') =
            (HomologicalComplex.homologyMap ((cechComplexFunctor V).map
              (eqToIso (rfl : F_P.obj = (unitMod P).presheaf).symm).hom) 1).hom
              (cohToCechGrp R P V hV hcovV (cechPullbackHom R p₁ 1 a_sol)) := by
  intro X π P p₁ p₂ U₁ U₂ V hV hcovV F_P Kbi Tbi z'' hy_vert hy_horiz hy_split
  let _ : X.Over (Spec (.of R)) := ⟨π⟩; let _ : P.Over (Spec (.of R)) := ⟨(A.prod A).toOver.hom⟩
  have : IsProper π := A.isProper; have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have : IsSeparated (X ↘ Spec (.of R)) := (inferInstance : IsSeparated π); have : IsProper (A.prod A).toOver.hom := (A.prod A).isProper
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace (A.prod A).toOver.hom
  have : IsSeparated (P ↘ Spec (.of R)) := (inferInstance : IsSeparated (A.prod A).toOver.hom); have : p₁.IsOver (Spec (.of R)) := ⟨rfl⟩
  let _ : Module R (Cohomology (unitMod X) 1) := cohomologyBaseModule R X (unitMod X) 1
  let y₁₀'' := (biProj1 Kbi 1 0).hom ((Tbi.iCycles 1).hom z'')
  let C_X := (cechComplexFunctor U').obj ((sectionsBasePresheafFunctor R).obj (unitMod X))
  have hcovU₂ : ⨆ k, U₂ k = ⊤ := le_antisymm le_top fun z₀ _ ↦ by
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcovU'.ge (Set.mem_univ (p₂ z₀)))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j, hj⟩
  let W₂' (a : Fin 2 → ULift.{u} (Fin N)) : X.Opens := ∏ᶜ fun l ↦ U' (a l)
  have hW₂' (a : Fin 2 → ULift.{u} (Fin N)) : IsAffineOpen (W₂' a) := by
    dsimp only [W₂']; rw [pi_opens_eq_inf_image U' a]; exact hU' _ (Finset.univ_nonempty.image a)
  let col_a (a : Fin 2 → ULift.{u} (Fin N)) := ((biColProj U₁ U₂ F_P.obj 1 a).f 0).hom y₁₀''
  let val (a : Fin 2 → ULift.{u} (Fin N)) (k : ULift.{u} (Fin N)) :=
    (Pi.π (fun d : Fin 1 → ULift.{u} (Fin N) ↦ ((prod.functor.obj (∏ᶜ fun l ↦ U₁ (a l))).op ⋙ F_P.obj).obj (op (∏ᶜ fun j ↦ U₂ (d j))))
      (fun _ : Fin 1 ↦ k)).hom ((cechXIso U₂ ((prod.functor.obj (∏ᶜ fun l ↦ U₁ (a l))).op ⋙ F_P.obj) 0).hom.hom (col_a a))
  have ha_sec_ex (a : Fin 2 → ULift.{u} (Fin N)) : ∃ α_a : Γ(X, W₂' a), ∀ k : ULift.{u} (Fin N),
      F_P.obj.map (homOfLE ((leOfHom Limits.prod.fst).trans (p₁.preimage_finite_product fun l ↦ U' (a l)).ge :
        ((∏ᶜ fun l ↦ U₁ (a l)) ⨯ (∏ᶜ fun _ : Fin 1 ↦ U₂ k)) ≤ p₁ ⁻¹ᵁ W₂' a)).op ((p₁.appLE (W₂' a) (p₁ ⁻¹ᵁ W₂' a) le_rfl).hom α_a) = val a k := by
    let cov (k : ULift.{u} (Fin N)) : P.Opens := p₁ ⁻¹ᵁ W₂' a ⊓ U₂ k
    have hcov_W₂ : p₁ ⁻¹ᵁ W₂' a ≤ ⨆ k, cov k := fun p hp ↦ by
      obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcovU₂.ge (Set.mem_univ p)); exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hp, hk⟩
    let sf (k : ULift.{u} (Fin N)) : F_P.obj.obj (op (cov k)) :=
      (F_P.obj.map (homOfLE (leOfHom (Limits.prod.lift (homOfLE (inf_le_left.trans (p₁.preimage_finite_product fun l ↦ U' (a l)).le))
        (homOfLE (leOfHom (Pi.lift fun _ : Fin 1 ↦ homOfLE inf_le_right)))) : cov k ≤ ((∏ᶜ fun l ↦ U₁ (a l)) ⨯ (∏ᶜ fun _ : Fin 1 ↦ U₂ k)))).op).hom
        (val a k)
    have hcompat : TopCat.Presheaf.IsCompatible F_P.obj cov sf := fun k₁ k₂ ↦ by
      let F_a := (prod.functor.obj (∏ᶜ fun l ↦ U₁ (a l))).op ⋙ F_P.obj
      have h0d := ConcreteCategory.congr_hom ((biColProj U₁ U₂ F_P.obj 1 a).comm 0 1) y₁₀''
      change ((biColProj U₁ U₂ F_P.obj 1 a).f 0 ≫ ((cechComplexFunctor U₂).obj F_a).d 0 1).hom y₁₀'' =
        ((biColProj U₁ U₂ F_P.obj 1 a).f 1).hom (((Kbi.X 1).d 0 1).hom y₁₀'') at h0d
      rw [hy_vert, _root_.map_zero] at h0d
      have hdiff := ConcreteCategory.congr_hom (cechComplexFunctor_obj_d_comp_cechXIso_hom_π U₂ F_a 0 ![k₁, k₂]) (col_a a)
      have hlhs0 : (((cechComplexFunctor U₂).obj F_a).d 0 (0 + 1) ≫ (cechXIso U₂ F_a (0 + 1)).hom ≫ Pi.π _ ![k₁, k₂]).hom (col_a a) = 0 := by
        change ((cechXIso U₂ F_a 1).hom ≫ Pi.π _ ![k₁, k₂]).hom (((biColProj U₁ U₂ F_P.obj 1 a).f 0 ≫ ((cechComplexFunctor U₂).obj F_a).d 0 1).hom y₁₀'') = 0
        rw [h0d, _root_.map_zero]
      change (((cechComplexFunctor U₂).obj F_a).d 0 (0 + 1) ≫ (cechXIso U₂ F_a (0 + 1)).hom ≫ Pi.π _ ![k₁, k₂]).hom (col_a a) = _ at hdiff
      rw [hlhs0, Fin.sum_univ_two] at hdiff; simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul] at hdiff
      have hcov_le : cov k₁ ⊓ cov k₂ ≤ ((∏ᶜ fun l ↦ U₁ (a l)) ⨯ (∏ᶜ fun j : Fin 2 ↦ U₂ (![k₁, k₂] j))) :=
        leOfHom (Limits.prod.lift (homOfLE (inf_le_left.trans (inf_le_left.trans (p₁.preimage_finite_product _).le)))
          (homOfLE (leOfHom (Pi.lift fun j : Fin 2 ↦ homOfLE (by
            fin_cases j; exact inf_le_left.trans inf_le_right; exact inf_le_right.trans inf_le_right)))))
      have h_eq : (F_a.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U₂ (![k₁, k₂] j)) ((0 : Fin 2).succAbove x)).op).hom
            ((Pi.π (fun d : Fin 1 → ULift.{u} (Fin N) ↦ F_a.obj (op (∏ᶜ fun j ↦ U₂ (d j)))) (![k₁, k₂] ∘ Fin.succAbove 0)).hom
              ((cechXIso U₂ F_a 0).hom.hom (col_a a))) =
          (F_a.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U₂ (![k₁, k₂] j)) ((1 : Fin 2).succAbove x)).op).hom
            ((Pi.π (fun d : Fin 1 → ULift.{u} (Fin N) ↦ F_a.obj (op (∏ᶜ fun j ↦ U₂ (d j)))) (![k₁, k₂] ∘ Fin.succAbove 1)).hom
              ((cechXIso U₂ F_a 0).hom.hom (col_a a))) :=
        sub_eq_zero.mp (by erw [sub_eq_add_neg]; exact hdiff.symm)
      have h_app := congrArg (F_P.obj.map (homOfLE hcov_le).op).hom h_eq
      have hsubst : ∀ {f g : Fin 1 → ULift.{u} (Fin N)} (_ : f = g)
          (h₁ : cov k₁ ⊓ cov k₂ ≤ ((∏ᶜ fun l ↦ U₁ (a l)) ⨯ (∏ᶜ fun j : Fin 1 ↦ U₂ (f j))))
          (h₂ : cov k₁ ⊓ cov k₂ ≤ ((∏ᶜ fun l ↦ U₁ (a l)) ⨯ (∏ᶜ fun j : Fin 1 ↦ U₂ (g j)))),
          (F_P.obj.map (homOfLE h₁).op).hom ((Pi.π (fun d : Fin 1 → ULift.{u} (Fin N) ↦ F_a.obj (op (∏ᶜ fun j ↦ U₂ (d j)))) f).hom
            ((cechXIso U₂ F_a 0).hom.hom (col_a a))) =
          (F_P.obj.map (homOfLE h₂).op).hom ((Pi.π (fun d : Fin 1 → ULift.{u} (Fin N) ↦ F_a.obj (op (∏ᶜ fun j ↦ U₂ (d j)))) g).hom
            ((cechXIso U₂ F_a 0).hom.hom (col_a a))) := fun h ↦ by
        subst h; intros; exact ConcreteCategory.congr_hom (congrArg (fun ψ ↦ F_P.obj.map (op ψ)) (Subsingleton.elim _ _)) _
      erw [← ConcreteCategory.comp_apply (F_a.map _), ← F_P.obj.map_comp, ← ConcreteCategory.comp_apply (F_a.map _), ← F_P.obj.map_comp] at h_app
      dsimp only [sf, val]; erw [← ConcreteCategory.comp_apply (F_P.obj.map _), ← F_P.obj.map_comp, ← ConcreteCategory.comp_apply (F_P.obj.map _), ← F_P.obj.map_comp]
      exact (hsubst (funext fun x ↦ by fin_cases x; rfl) _ _).symm.trans (h_app.symm.trans (hsubst (funext fun x ↦ by fin_cases x; rfl) _ _))
    let F_P' : TopCat.Sheaf AddCommGrpCat P := ⟨F_P.obj, (unitMod P).isSheaf⟩
    obtain ⟨γ_a, hγ_a, -⟩ := F_P'.existsUnique_gluing' cov (p₁ ⁻¹ᵁ W₂' a) (fun k ↦ homOfLE inf_le_left) hcov_W₂ sf hcompat
    obtain ⟨α_a, hα_a⟩ := (prod_baseChange_open R A h0 (hW₂' a)).2.2.2 γ_a; refine ⟨α_a, fun k ↦ ?_⟩
    have hcov_sub : ((∏ᶜ fun l ↦ U₁ (a l)) ⨯ (∏ᶜ fun _ : Fin 1 ↦ U₂ k)) ≤ cov k :=
      le_inf ((leOfHom Limits.prod.fst).trans (p₁.preimage_finite_product _).ge) ((leOfHom Limits.prod.snd).trans (Pi.π _ 0).le)
    have h := congrArg (F_P.obj.map (homOfLE hcov_sub).op).hom (hγ_a k); erw [← hα_a] at h; dsimp only [sf] at h
    erw [← ConcreteCategory.comp_apply, ← F_P.obj.map_comp, ← ConcreteCategory.comp_apply, ← F_P.obj.map_comp] at h
    let hle_prod : cov k ≤ ((∏ᶜ fun l ↦ U₁ (a l)) ⨯ (∏ᶜ fun _ : Fin 1 ↦ U₂ k)) :=
      leOfHom (Limits.prod.lift (homOfLE (inf_le_left.trans (p₁.preimage_finite_product _).le)) (homOfLE (leOfHom (Pi.lift fun _ : Fin 1 ↦ homOfLE inf_le_right))))
    rw [← op_comp, ← op_comp] at h
    rw [show (homOfLE hcov_sub ≫ homOfLE hle_prod : ((∏ᶜ fun l ↦ U₁ (a l)) ⨯ (∏ᶜ fun _ : Fin 1 ↦ U₂ k)) ⟶ _) = 𝟙 _ from Subsingleton.elim _ _, op_id, F_P.obj.map_id] at h
    change _ = val a k at h; exact (ConcreteCategory.congr_hom (congrArg (fun ψ ↦ F_P.obj.map (op ψ)) (Subsingleton.elim _ _)) _).trans h
  choose α_sec hα_sec using ha_sec_ex
  let F_U' (d : Fin 2 → ULift.{u} (Fin N)) : ModuleCat.{u} R := ((sectionsBasePresheafFunctor R).obj (unitMod X)).obj (op (∏ᶜ fun j ↦ U' (d j)))
  let a_raw : C_X.X 1 := (cechXIso U' ((sectionsBasePresheafFunctor R).obj (unitMod X)) 1).inv.hom (mkProdMod F_U' α_sec)
  have ha_raw_eval (d : Fin 2 → ULift.{u} (Fin N)) :
      (Pi.π F_U' d).hom ((cechXIso U' ((sectionsBasePresheafFunctor R).obj (unitMod X)) 1).hom.hom a_raw) = α_sec d := by
    dsimp only [a_raw]
    change ((cechXIso U' ((sectionsBasePresheafFunctor R).obj (unitMod X)) 1).inv ≫
        (cechXIso U' ((sectionsBasePresheafFunctor R).obj (unitMod X)) 1).hom ≫ Pi.π F_U' d).hom (mkProdMod F_U' α_sec) = α_sec d
    rw [Iso.inv_hom_id_assoc]; exact hmkProdMod F_U' α_sec d
  have ha_raw_d : (C_X.d 1 2).hom a_raw = 0 := by
    apply (ModuleCat.mono_iff_injective (cechXIso U' _ 2).hom).mp inferInstance
    refine Limits.Concrete.isLimit_ext _ (productIsProduct _) _ _ fun ⟨b⟩ ↦ ?_; rw [map_zero]
    let W₃ := ∏ᶜ fun l : Fin 3 ↦ U' (b l)
    have hW₃ : IsAffineOpen W₃ := by dsimp only [W₃]; rw [pi_opens_eq_inf_image U' b]; exact hU' _ (Finset.univ_nonempty.image b)
    apply (prod_baseChange_open R A h0 hW₃).2.2.1; rw [map_zero]
    let cov3 (k : ULift.{u} (Fin N)) : P.Opens := p₁ ⁻¹ᵁ W₃ ⊓ U₂ k
    have hcov_W₃ : (⨆ k, cov3 k) = p₁ ⁻¹ᵁ W₃ := le_antisymm (iSup_le fun k ↦ inf_le_left) fun p hp ↦ by
      obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcovU₂.ge (Set.mem_univ p))
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hp, hk⟩
    let F_P' : TopCat.Sheaf AddCommGrpCat P := ⟨F_P.obj, (unitMod P).isSheaf⟩
    have h_gl : ∀ s t : F_P.obj.obj (op (p₁ ⁻¹ᵁ W₃)),
        (∀ k, F_P.obj.map (homOfLE (inf_le_left : cov3 k ≤ p₁ ⁻¹ᵁ W₃)).op s =
          F_P.obj.map (homOfLE (inf_le_left : cov3 k ≤ p₁ ⁻¹ᵁ W₃)).op t) → s = t := fun s t hst ↦ by
      have hs := congrArg (F_P.obj.map (eqToHom hcov_W₃.symm).op).hom
        (F_P'.eq_of_locally_eq cov3 (F_P.obj.map (eqToHom hcov_W₃).op s) (F_P.obj.map (eqToHom hcov_W₃).op t) fun k ↦ by
          erw [← ConcreteCategory.comp_apply, ← F_P.obj.map_comp, ← ConcreteCategory.comp_apply, ← F_P.obj.map_comp]
          exact (ConcreteCategory.congr_hom (congrArg (fun ψ ↦ F_P.obj.map (op ψ)) (Subsingleton.elim _ _)) _).trans
            ((hst k).trans (ConcreteCategory.congr_hom (congrArg (fun ψ ↦ F_P.obj.map (op ψ)) (Subsingleton.elim _ _)) _)))
      erw [← ConcreteCategory.comp_apply, ← F_P.obj.map_comp, ← ConcreteCategory.comp_apply, ← F_P.obj.map_comp] at hs
      simpa using hs
    apply h_gl; intro k; dsimp only [W₃]; erw [_root_.map_zero, _root_.map_zero]
    have hdiff_X := ConcreteCategory.congr_hom
      (cechComplexFunctor_obj_d_comp_cechXIso_hom_π U' ((sectionsBasePresheafFunctor R).obj (unitMod X)) 1 b) a_raw
    rw [← ConcreteCategory.comp_apply] at hdiff_X
    change (Pi.π (fun d : Fin 3 → ULift.{u} (Fin N) ↦ ((sectionsBasePresheafFunctor R).obj (unitMod X)).obj (op (∏ᶜ fun j ↦ U' (d j)))) b).hom
      ((cechXIso U' ((sectionsBasePresheafFunctor R).obj (unitMod X)) 2).hom.hom ((C_X.d 1 2).hom a_raw)) = _ at hdiff_X
    erw [hdiff_X, Fin.sum_univ_three]
    have hdiff_P := ConcreteCategory.congr_hom
      (cechComplexFunctor_obj_d_comp_cechXIso_hom_π U₁ ((presheafCechComplex U₂ F_P.obj).X 0) 1 b) y₁₀''
    have h0' : (Pi.π (fun d : Fin 3 → ULift.{u} (Fin N) ↦ ((presheafCechComplex U₂ F_P.obj).X 0).obj (op (∏ᶜ fun j ↦ U₁ (d j)))) b).hom
        ((cechXIso U₁ ((presheafCechComplex U₂ F_P.obj).X 0) 2).hom.hom (((Kbi.d 1 2).f 0).hom y₁₀'')) = 0 := by
      rw [hy_horiz, _root_.map_zero, _root_.map_zero]
    erw [← ConcreteCategory.comp_apply, hdiff_P, Fin.sum_univ_three] at h0'
    let hle_cov3 : cov3 k ≤ ((∏ᶜ fun l ↦ U₁ (b l)) ⨯ (∏ᶜ fun _ : Fin 1 ↦ U₂ k)) :=
      leOfHom (Limits.prod.lift (homOfLE (inf_le_left.trans (p₁.preimage_finite_product _).le))
        (homOfLE (leOfHom (Pi.lift fun _ : Fin 1 ↦ homOfLE inf_le_right))))
    let proj_k : ((presheafCechComplex U₂ F_P.obj).X 0).obj (op (∏ᶜ fun l ↦ U₁ (b l))) →+ F_P.obj.obj (op (cov3 k)) :=
      (F_P.obj.map (homOfLE hle_cov3).op).hom.comp
        ((Pi.π (fun d : Fin 1 → ULift.{u} (Fin N) ↦ ((prod.functor.obj (∏ᶜ fun l ↦ U₁ (b l))).op ⋙ F_P.obj).obj (op (∏ᶜ fun j ↦ U₂ (d j))))
          (fun _ : Fin 1 ↦ k)).hom.comp (cechXIso U₂ ((prod.functor.obj (∏ᶜ fun l ↦ U₁ (b l))).op ⋙ F_P.obj) 0).hom.hom)
    have h_res_k := congrArg proj_k h0'.symm
    erw [map_zero, map_add, map_add] at h_res_k
    let P₀ := (sectionsBasePresheafFunctor R).obj (unitMod X)
    let Q₀ := (presheafCechComplex U₂ F_P.obj).X 0
    have hface (m : Fin 3) :
        (F_P.obj.map (homOfLE (inf_le_left : cov3 k ≤ p₁ ⁻¹ᵁ W₃)).op).hom ((p₁.appLE W₃ (p₁ ⁻¹ᵁ W₃) le_rfl).hom
          ((-1 : ℤ) ^ (m : ℕ) • (P₀.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U' (b j)) (m.succAbove x)).op).hom
            ((Pi.π (fun d : Fin 2 → ULift.{u} (Fin N) ↦ P₀.obj (op (∏ᶜ fun j ↦ U' (d j)))) (b ∘ m.succAbove)).hom
              ((cechXIso U' P₀ 1).hom.hom a_raw)))) =
        proj_k ((-1 : ℤ) ^ (m : ℕ) • (Q₀.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U₁ (b j)) (m.succAbove x)).op).hom
          ((Pi.π (fun d : Fin 2 → ULift.{u} (Fin N) ↦ Q₀.obj (op (∏ᶜ fun j ↦ U₁ (d j)))) (b ∘ m.succAbove)).hom
            ((cechXIso U₁ Q₀ 1).hom.hom y₁₀''))) := by
      dsimp only [proj_k, W₃, P₀, Q₀]; erw [_root_.map_zsmul, _root_.map_zsmul, _root_.map_zsmul]; congr 1
      rw [show (Pi.π (fun d : Fin 2 → ULift.{u} (Fin N) ↦ P₀.obj (op (∏ᶜ fun j ↦ U' (d j)))) (b ∘ m.succAbove)).hom
          ((cechXIso U' P₀ 1).hom.hom a_raw) = α_sec (b ∘ m.succAbove) from ha_raw_eval (b ∘ m.succAbove)]
      let hsub_m : W₃ ≤ W₂' (b ∘ m.succAbove) := leOfHom (Pi.lift fun x ↦ Pi.π (fun j ↦ U' (b j)) (m.succAbove x))
      have hnat := appLE_nat p₁ hsub_m (p₁.preimage_mono hsub_m) le_rfl le_rfl
      have hL1 : (F_P.obj.map (homOfLE (inf_le_left : cov3 k ≤ p₁ ⁻¹ᵁ W₃)).op).hom
            ((p₁.appLE W₃ (p₁ ⁻¹ᵁ W₃) le_rfl).hom ((X.presheaf.map (homOfLE hsub_m).op).hom (α_sec (b ∘ m.succAbove)))) =
          (F_P.obj.map (homOfLE ((inf_le_left : cov3 k ≤ p₁ ⁻¹ᵁ W₃).trans (p₁.preimage_mono hsub_m))).op).hom
            ((p₁.appLE (W₂' (b ∘ m.succAbove)) (p₁ ⁻¹ᵁ W₂' (b ∘ m.succAbove)) le_rfl).hom (α_sec (b ∘ m.succAbove))) := by
        change (F_P.obj.map (homOfLE _).op).hom ((p₁.appLE W₃ _ le_rfl).hom ((X.presheaf.map (homOfLE _).op).hom _)) = _
        erw [← ConcreteCategory.comp_apply (X.presheaf.map _), hnat, CommRingCat.hom_comp, RingHom.comp_apply]
        change (F_P.obj.map _).hom ((F_P.obj.map _).hom _) = _
        erw [← ConcreteCategory.comp_apply, ← F_P.obj.map_comp]
        exact ConcreteCategory.congr_hom (congrArg (fun ψ ↦ F_P.obj.map (op ψ)) (Subsingleton.elim _ _)) _
      let hle_m : cov3 k ≤ p₁ ⁻¹ᵁ W₂' (b ∘ m.succAbove) := (inf_le_left : cov3 k ≤ p₁ ⁻¹ᵁ W₃).trans (p₁.preimage_mono hsub_m)
      have hR1 : proj_k ((Q₀.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U₁ (b j)) (m.succAbove x)).op).hom
            ((Pi.π (fun d : Fin 2 → ULift.{u} (Fin N) ↦ Q₀.obj (op (∏ᶜ fun j ↦ U₁ (d j)))) (b ∘ m.succAbove)).hom
              ((cechXIso U₁ Q₀ 1).hom.hom y₁₀''))) =
          (F_P.obj.map (homOfLE hle_m).op).hom
            ((p₁.appLE (W₂' (b ∘ m.succAbove)) (p₁ ⁻¹ᵁ W₂' (b ∘ m.succAbove)) le_rfl).hom (α_sec (b ∘ m.succAbove))) := by
        dsimp only [proj_k, AddMonoidHom.coe_comp, Function.comp_apply]
        have hm := ConcreteCategory.congr_hom (cechComplexFunctor_map_f_comp_cechXIso_hom_π U₂
          (Functor.whiskerRight (NatTrans.op (prod.functor.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U₁ (b j)) (m.succAbove x)))) F_P.obj)
          0 (fun _ : Fin 1 ↦ k)) ((Pi.π (fun d : Fin 2 → ULift.{u} (Fin N) ↦ Q₀.obj (op (∏ᶜ fun j ↦ U₁ (d j)))) (b ∘ m.succAbove)).hom
            ((cechXIso U₁ Q₀ 1).hom.hom y₁₀''))
        have hcol_eq : (ConcreteCategory.hom (Pi.π (fun a ↦ ((prod.functor.obj (∏ᶜ fun x ↦ U₁ (b (m.succAbove x)))).op ⋙ F_P.obj).obj (op (∏ᶜ fun j ↦ U₂ (a j))))
            (fun _ : Fin 1 ↦ k))) ((ConcreteCategory.hom (cechXIso U₂ ((prod.functor.obj (∏ᶜ fun x ↦ U₁ (b (m.succAbove x)))).op ⋙ F_P.obj) 0).hom)
              ((Pi.π (fun d ↦ Q₀.obj (op (∏ᶜ fun j ↦ U₁ (d j)))) (b ∘ m.succAbove)).hom ((cechXIso U₁ Q₀ 1).hom.hom y₁₀''))) =
            val (b ∘ m.succAbove) k := by
          dsimp only [val, col_a, biColProj]; rfl
        erw [hm, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hcol_eq, ← hα_sec (b ∘ m.succAbove) k,
          ← ConcreteCategory.comp_apply, ← F_P.obj.map_comp, ← ConcreteCategory.comp_apply, ← F_P.obj.map_comp]
        exact ConcreteCategory.congr_hom (congrArg (fun ψ ↦ F_P.obj.map (op ψ)) (Subsingleton.elim _ _)) _
      erw [hL1, hR1]
    erw [_root_.map_add, _root_.map_add, _root_.map_add, _root_.map_add, hface 0, hface 1, hface 2]
    have hzs {G H : AddCommGrpCat.{u}} (n : ℤ) (φ : G ⟶ H) (y : G) : (n • φ).hom y = n • φ.hom y := rfl
    rw [hzs, hzs, hzs] at h_res_k
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at h_res_k; dsimp only [Q₀]; exact h_res_k.symm
  let a_cyc : C_X.cycles 1 := C_X.moduleCatCyclesMk a_raw 2 ((ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk 1 2 rfl)) ha_raw_d
  have ha_cyc : (C_X.iCycles 1).hom a_cyc = a_raw := C_X.iCycles_moduleCatCyclesMk 1 a_raw 2 _ ha_raw_d
  let a_sol := homologyCechComplexLinearEquiv U' hU' hcovU' (unitMod X) 1 ((C_X.homologyπ 1).hom a_cyc)
  let φ₁ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ (fun i ↦ p₁ ⁻¹ᵁ U' i) := ⟨Prod.fst, fun k ↦ homOfLE inf_le_left⟩
  obtain ⟨z_p₁, hz_p₁_hom, hz_p₁_coord⟩ := cechPullbackHom_eval R p₁ U' V hU' hV hcovU' hcovV φ₁ a_cyc
  refine ⟨a_sol, cupZMap_eq_cohToCech R P U₁ U₂ hV hcovV z'' z_p₁ (cechPullbackHom R p₁ 1 a_sol) hz_p₁_hom fun c ↦ ?_⟩
  rw [hy_split, hz_p₁_coord c]
  have hle_c : (∏ᶜ fun l ↦ V (c l)) ≤ ((∏ᶜ fun i : Fin 2 ↦ U₁ (c i).1) ⨯ (∏ᶜ fun _ : Fin 1 ↦ U₂ (c 1).2)) :=
    (prodCov_le_inter U₁ U₂ (p := 1) (q := 0) rfl c).trans (le_of_eq (congrArg₂ (· ⨯ ·)
      (congrArg (fun f : Fin 2 → ULift.{u} (Fin N) ↦ ∏ᶜ fun i ↦ U₁ (f i)) (funext fun i ↦ by fin_cases i <;> rfl))
      (congrArg (fun f : Fin 1 → ULift.{u} (Fin N) ↦ ∏ᶜ fun j ↦ U₂ (f j)) (funext fun j ↦ by fin_cases j; rfl))))
  have hcupL : (Pi.π (fun d ↦ F_P.obj.obj (op (∏ᶜ fun j ↦ V (d j)))) c).hom
        ((cechXIso V F_P.obj 1).hom.hom (((cupZMap U₁ U₂ F_P.obj).f 1).hom ((Kbi.ιTotal (.up ℕ) 1 0 1 rfl).hom y₁₀''))) =
      (F_P.obj.map (homOfLE hle_c).op).hom ((cechBiComp U₁ U₂ F_P.obj (fun i : Fin 2 ↦ (c i).1) (fun _ : Fin 1 ↦ (c 1).2)).hom y₁₀'') :=
    (cupZMap_f_1_ι U₁ U₂ F_P.obj (p := 1) (q := 0) rfl c y₁₀'').trans (ConcreteCategory.congr_hom
      (cechBiComp_congr U₁ U₂ F_P.obj (funext fun i ↦ by fin_cases i <;> rfl) (funext fun j ↦ by fin_cases j; rfl) _ hle_c) y₁₀'')
  rw [hcupL]; change (F_P.obj.map (homOfLE hle_c).op).hom (val (fun i ↦ (c i).1) (c 1).2) = _
  rw [(hα_sec (fun i ↦ (c i).1) (c 1).2).symm, ha_cyc]
  dsimp only [φ₁, W₂']
  have hpt : (Pi.π (fun d : Fin 2 → ULift.{u} (Fin N) ↦ ((sectionsBasePresheafFunctor R).obj (unitMod X)).obj (op (∏ᶜ fun j ↦ U' (d j))))
      (Prod.fst ∘ c)).hom ((cechXIso U' ((sectionsBasePresheafFunctor R).obj (unitMod X)) 1).hom.hom a_raw) = α_sec (fun i ↦ (c i).1) :=
    ha_raw_eval (fun i ↦ (c i).1)
  rw [hpt, Scheme.Hom.app_eq_appLE]
  change (F_P.obj.map _).hom ((F_P.obj.map _).hom ((p₁.appLE _ _ _).hom _)) = (F_P.obj.map _).hom ((p₁.appLE _ _ _).hom _)
  erw [← ConcreteCategory.comp_apply, ← F_P.obj.map_comp]
  exact ConcreteCategory.congr_hom (congrArg (fun ψ ↦ F_P.obj.map (op ψ)) (Subsingleton.elim _ _)) _

lemma abelian_prod_h1_surj (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    {N : ℕ} (U : Fin N → A.toScheme.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (h0 : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 0
      Nonempty (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0 ≃ₗ[R] R))
    (hproj : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 1
      Module.Projective R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1)) :
    let P := (A.prod A).toScheme
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩; letI : P.Over (Spec (.of R)) := ⟨(A.prod A).toOver.hom⟩
    haveI : IsProper A.toOver.hom := A.isProper
    haveI : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
    haveI : IsSeparated (A.toScheme ↘ Spec (.of R)) := (inferInstance : IsSeparated A.toOver.hom)
    haveI : IsProper (A.prod A).toOver.hom := (A.prod A).isProper
    haveI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace (A.prod A).toOver.hom
    haveI : IsSeparated (P ↘ Spec (.of R)) := (inferInstance : IsSeparated (A.prod A).toOver.hom)
    let p₁ : P ⟶ A.toScheme := pullback.fst A.toOver.hom A.toOver.hom
    let p₂ : P ⟶ A.toScheme := pullback.snd A.toOver.hom A.toOver.hom
    haveI : p₁.IsOver (Spec (.of R)) := ⟨rfl⟩; haveI : p₂.IsOver (Spec (.of R)) := ⟨pullback.condition.symm⟩
    ∀ y : Cohomology (SheafOfModules.unit P.ringCatSheaf) 1,
      ∃ a b : Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1,
        y = cechPullbackHom R p₁ 1 a + cechPullbackHom R p₂ 1 b := by
  intro P p₁ p₂ y; let X := A.toScheme; let π := A.toOver.hom; let πP := (A.prod A).toOver.hom
  let _ : X.Over (Spec (.of R)) := ⟨π⟩; let _ : P.Over (Spec (.of R)) := ⟨πP⟩
  have : IsProper π := A.isProper; have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π; have : IsSeparated (X ↘ Spec (.of R)) := inferInstanceAs (IsSeparated π)
  have : IsProper πP := (A.prod A).isProper; have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace πP; have : IsSeparated (P ↘ Spec (.of R)) := inferInstanceAs (IsSeparated πP); have : p₁.IsOver (Spec (.of R)) := ⟨rfl⟩; have : p₂.IsOver (Spec (.of R)) := ⟨pullback.condition.symm⟩
  let _ : Module R (Cohomology (unitMod X) 1) := cohomologyBaseModule R X (unitMod X) 1
  let U' : ULift.{u} (Fin N) → X.Opens := fun i ↦ U i.down
  have hU' : ∀ s : Finset (ULift.{u} (Fin N)), s.Nonempty → IsAffineOpen (s.inf U') := fun s hs ↦ by
    change IsAffineOpen (s.inf (U ∘ ULift.down)); rw [← Finset.inf_image]; exact hU _ (hs.image _)
  have hcovU' : ⨆ i, U' i = ⊤ := le_antisymm le_top fun x _ ↦ by
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcover.ge trivial)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i⟩, hi⟩
  let U₁ : ULift.{u} (Fin N) → P.Opens := fun i ↦ p₁ ⁻¹ᵁ U' i
  let U₂ : ULift.{u} (Fin N) → P.Opens := fun j ↦ p₂ ⁻¹ᵁ U' j
  let V := prodCov U₁ U₂
  have hcov₁ : ⨆ i, U₁ i = ⊤ := by rw [← Scheme.Hom.preimage_iSup, hcovU', Scheme.Hom.preimage_top]
  have hV : ∀ s : Finset (ULift.{u} (Fin N) × ULift.{u} (Fin N)), s.Nonempty → IsAffineOpen (s.inf V) := fun s hs ↦ by
    have heq : s.inf V = p₁ ⁻¹ᵁ ((s.image Prod.fst).inf U') ⊓ p₂ ⁻¹ᵁ ((s.image Prod.snd).inf U') := by
      rw [Scheme.Hom.preimage_finset_inf, Scheme.Hom.preimage_finset_inf]
      refine le_antisymm (le_inf (Finset.le_inf fun i hi ↦ ?_) (Finset.le_inf fun j hj ↦ ?_))
        (Finset.le_inf fun k hk ↦ le_inf (inf_le_left.trans (Finset.inf_le (Finset.mem_image_of_mem _ hk)))
          (inf_le_right.trans (Finset.inf_le (Finset.mem_image_of_mem _ hk))))
      · obtain ⟨k, hks, rfl⟩ := Finset.mem_image.mp hi; exact (Finset.inf_le hks).trans inf_le_left
      · obtain ⟨k, hks, rfl⟩ := Finset.mem_image.mp hj; exact (Finset.inf_le hks).trans inf_le_right
    rw [heq]; exact isAffineOpen_preimage_inf_prod R A (hU' _ (hs.image _)) (hU' _ (hs.image _))
  have hcovV : ⨆ k, V k = ⊤ := le_antisymm le_top fun z _ ↦ by
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcovU'.ge (Set.mem_univ (p₁ z)))
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcovU'.ge (Set.mem_univ (p₂ z)))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(i, j), hi, hj⟩
  let F_P := (Scheme.Modules.toSheaf P).obj (unitMod P)
  let Kbi := cechBi U₁ U₂ F_P.obj; let Tbi := Kbi.total (.up ℕ)
  have hLeray : IsBiLeray U₁ U₂ F_P := fun p q a b k ↦ by
    have hW1 : IsAffineOpen (∏ᶜ fun i ↦ U' (a i)) := by rw [pi_opens_eq_inf_image U' a]; exact hU' _ (Finset.univ_nonempty.image a)
    have hW2 : IsAffineOpen (∏ᶜ fun j ↦ U' (b j)) := by rw [pi_opens_eq_inf_image U' b]; exact hU' _ (Finset.univ_nonempty.image b)
    have hW : IsAffineOpen ((∏ᶜ fun i ↦ U₁ (a i)) ⨯ (∏ᶜ fun j ↦ U₂ (b j))) := by change IsAffineOpen ((∏ᶜ fun i ↦ p₁ ⁻¹ᵁ U' (a i)) ⨯ (∏ᶜ fun j ↦ p₂ ⁻¹ᵁ U' (b j))); rw [cech_prod_cov_eq p₁ p₂ U' a b]; exact isAffineOpen_preimage_inf_prod R A hW1 hW2
    exact Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen (unitMod P) hW k
  have : QuasiIso (cupZMap U₁ U₂ F_P.obj) := quasiIso_cupZMap U₁ U₂ hcov₁ F_P hLeray; have hF_P_eq : F_P.obj = (unitMod P).presheaf := rfl
  let y_VP : ((cechComplexFunctor V).obj F_P.obj).homology 1 := (HomologicalComplex.homologyMap ((cechComplexFunctor V).map (eqToIso hF_P_eq.symm).hom) 1).hom (cohToCechGrp R P V hV hcovV y)
  obtain ⟨t_H, ht_H⟩ := (AddCommGrpCat.epi_iff_surjective _).mp (inferInstance : Epi (HomologicalComplex.homologyMap (cupZMap U₁ U₂ F_P.obj) 1)) y_VP
  obtain ⟨z, hz⟩ := (AddCommGrpCat.epi_iff_surjective _).mp (inferInstance : Epi (Tbi.homologyπ 1)) t_H; have hz_hom : (HomologicalComplex.homologyMap (cupZMap U₁ U₂ F_P.obj) 1).hom ((Tbi.homologyπ 1).hom z) = y_VP := by rw [hz, ht_H]
  have hy₀₁_d : ((Kbi.X 0).d 1 2).hom ((biProj1 Kbi 0 1).hom ((Tbi.iCycles 1).hom z)) = 0 := by
    have h := ConcreteCategory.congr_hom (bi_d_proj02 Kbi) ((Tbi.iCycles 1).hom z)
    rw [ConcreteCategory.comp_apply, Tbi.addCommGrpCat_d_iCycles_apply 1 2 z, map_zero] at h; exact h.symm
  have hy_d11 : ((Kbi.d 0 1).f 1).hom ((biProj1 Kbi 0 1).hom ((Tbi.iCycles 1).hom z)) =
      ((Kbi.X 1).d 0 1).hom ((biProj1 Kbi 1 0).hom ((Tbi.iCycles 1).hom z)) := by
    have h := ConcreteCategory.congr_hom (bi_d_proj11 Kbi) ((Tbi.iCycles 1).hom z)
    rw [ConcreteCategory.comp_apply, Tbi.addCommGrpCat_d_iCycles_apply 1 2 z, map_zero] at h; exact sub_eq_zero.mp h.symm
  obtain ⟨b_H, colCyc, hcolCyc, hcol_glue⟩ := prod_h1_col_glue R A U' hU' hcovU' h0 hproj
    ((biProj1 Kbi 0 1).hom ((Tbi.iCycles 1).hom z)) ((biProj1 Kbi 1 0).hom ((Tbi.iCycles 1).hom z)) hy₀₁_d hy_d11
  obtain ⟨z_b, zb, hzb_hom, hzb_col, hcup_zb⟩ := prod_h1_p2_lift R A U' hU' hcovU' h0 hV hcovV b_H
  have hcol0 : ∀ i : ULift.{u} (Fin N), ∃ c₀ : ((cechComplexFunctor U₂).obj
        ((prod.functor.obj (p₁ ⁻¹ᵁ (∏ᶜ fun _ : Fin 1 ↦ U' i))).op ⋙ F_P.obj)).cycles 1,
      (((cechComplexFunctor U₂).obj ((prod.functor.obj (p₁ ⁻¹ᵁ (∏ᶜ fun _ : Fin 1 ↦ U' i))).op ⋙ F_P.obj)).iCycles 1).hom c₀ =
        (((cechComplexFunctor U₂).map (Functor.whiskerRight (NatTrans.op (prod.functor.map
          (homOfLE (p₁.preimage_finite_product (fun _ : Fin 1 ↦ U' i)).le))) F_P.obj)).f 1).hom
          (((biColProj U₁ U₂ F_P.obj 0 (fun _ ↦ i)).f 1).hom ((biProj1 Kbi 0 1).hom ((Tbi.iCycles 1).hom (z - z_b)))) ∧
      (((cechComplexFunctor U₂).obj ((prod.functor.obj (p₁ ⁻¹ᵁ (∏ᶜ fun _ : Fin 1 ↦ U' i))).op ⋙ F_P.obj)).homologyπ 1).hom c₀ = 0 :=
    fun i ↦ ⟨colCyc i - zb (fun _ ↦ i),
      by dsimp only; erw [map_sub, map_sub, map_sub, map_sub, map_sub]; exact congrArg₂ (· - ·) (hcolCyc i) (hzb_col i).symm,
      by rw [map_sub, ← hzb_hom (fun _ ↦ i), ← hcol_glue i, sub_self]⟩
  obtain ⟨z'', hz''_hom, hy''_split, hy₁₀''_vert, hy₁₀''_horiz⟩ := prod_h1_kill_col0 R A U' (z - z_b) hcol0
  obtain ⟨a_sol, hcup_z''⟩ := prod_h1_p1_lift R A U' hU' hcovU' h0 hV hcovV z'' hy₁₀''_vert hy₁₀''_horiz hy''_split
  refine ⟨a_sol, homologyCechComplexLinearEquiv U' hU' hcovU' (unitMod X) 1 b_H, ?_⟩
  apply (cohToCechGrp R P V hV hcovV).injective; apply (ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.homologyMap ((cechComplexFunctor V).map (eqToIso hF_P_eq.symm).hom) 1)).injective
  rw [map_add, map_add]; erw [← hcup_z'', ← hcup_zb, hz''_hom, ← _root_.map_add, ← _root_.map_add, sub_add_cancel]; exact hz_hom.symm

/-- Group law on cohomology of `𝒪_A`: `m^*(x) = p₁^*(x) + p₂^*(x)` in `H¹(A ×_R A, 𝒪)` over any
commutative ring `R`, assuming `H⁰(A, 𝒪_A) ≃ R` and `Module.Projective R H¹(A, 𝒪_A)`. -/
theorem abelian_pullbackHom_mul_degree_one_ring (R : Type u) [CommRing R]
    (A : AbelianScheme (Spec (.of R))) {N : ℕ} (U : Fin N → A.toScheme.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (h0 : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) := cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 0
      Nonempty (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0 ≃ₗ[R] R))
    (hproj : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) := cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 1
      Module.Projective R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1))
    (x : Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) : let P := (A.prod A).toScheme
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩; letI : P.Over (Spec (.of R)) := ⟨(A.prod A).toOver.hom⟩
    haveI : IsProper A.toOver.hom := A.isProper; haveI : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom; haveI : IsSeparated (A.toScheme ↘ Spec (.of R)) := (inferInstance : IsSeparated A.toOver.hom)
    haveI : IsProper (A.prod A).toOver.hom := (A.prod A).isProper; haveI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace (A.prod A).toOver.hom; haveI : IsSeparated (P ↘ Spec (.of R)) := (inferInstance : IsSeparated (A.prod A).toOver.hom)
    let p₁ : P ⟶ A.toScheme := pullback.fst A.toOver.hom A.toOver.hom; let p₂ : P ⟶ A.toScheme := pullback.snd A.toOver.hom A.toOver.hom
    let m : P ⟶ A.toScheme := μ[A.toOver].left; haveI : p₁.IsOver (Spec (.of R)) := ⟨rfl⟩; haveI : p₂.IsOver (Spec (.of R)) := ⟨pullback.condition.symm⟩
    haveI : m.IsOver (Spec (.of R)) := ⟨Over.w μ[A.toOver]⟩; cechPullbackHom R m 1 x = cechPullbackHom R p₁ 1 x + cechPullbackHom R p₂ 1 x := by
  let X := A.toScheme; let π := A.toOver.hom; let P := (A.prod A).toScheme; let πP := (A.prod A).toOver.hom; let p₁ : P ⟶ X := pullback.fst π π; let p₂ : P ⟶ X := pullback.snd π π; let m : P ⟶ X := μ[A.toOver].left; let _ : X.Over (Spec (.of R)) := ⟨π⟩; let _ : P.Over (Spec (.of R)) := ⟨πP⟩
  have : IsProper π := A.isProper; have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π; have : IsSeparated (X ↘ Spec (.of R)) := inferInstanceAs (IsSeparated π)
  have : IsProper πP := (A.prod A).isProper; have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace πP; have : IsSeparated (P ↘ Spec (.of R)) := inferInstanceAs (IsSeparated πP); have : p₁.IsOver (Spec (.of R)) := ⟨rfl⟩; have : p₂.IsOver (Spec (.of R)) := ⟨pullback.condition.symm⟩; have : m.IsOver (Spec (.of R)) := ⟨Over.w μ[A.toOver]⟩
  obtain ⟨a, b, hab⟩ := abelian_prod_h1_surj R A U hU hcover h0 hproj (cechPullbackHom R m 1 x); change cechPullbackHom R m 1 x = cechPullbackHom R p₁ 1 a + cechPullbackHom R p₂ 1 b at hab
  let inL : X ⟶ P := ((ρ_ A.toOver).inv ≫ (𝟙 A.toOver ⊗ₘ η[A.toOver])).left; let inR : X ⟶ P := ((λ_ A.toOver).inv ≫ (η[A.toOver] ⊗ₘ 𝟙 A.toOver)).left
  have : inL.IsOver (Spec (.of R)) := ⟨((ρ_ A.toOver).inv ≫ (𝟙 A.toOver ⊗ₘ η[A.toOver])).w⟩; have : inR.IsOver (Spec (.of R)) := ⟨((λ_ A.toOver).inv ≫ (η[A.toOver] ⊗ₘ 𝟙 A.toOver)).w⟩
  have hinL_m : inL ≫ m = 𝟙 X := by change ((ρ_ A.toOver).inv ≫ (𝟙 A.toOver ⊗ₘ η[A.toOver]) ≫ μ[A.toOver]).left = 𝟙 X; rw [MonObj.mul_one_hom, Category.comp_id, Iso.inv_hom_id]; rfl
  have hinR_m : inR ≫ m = 𝟙 X := by change ((λ_ A.toOver).inv ≫ (η[A.toOver] ⊗ₘ 𝟙 A.toOver) ≫ μ[A.toOver]).left = 𝟙 X; rw [MonObj.one_mul_hom, Category.comp_id, Iso.inv_hom_id]; rfl
  have hinL_p₁ : inL ≫ p₁ = 𝟙 X := by change ((ρ_ A.toOver).inv ≫ (𝟙 A.toOver ⊗ₘ η[A.toOver]) ≫ fst A.toOver A.toOver).left = 𝟙 X; simp; rfl
  have hinL_p₂ : inL ≫ p₂ = π ≫ A.zeroSection := by change ((ρ_ A.toOver).inv ≫ (𝟙 A.toOver ⊗ₘ η[A.toOver]) ≫ snd A.toOver A.toOver).left = (toUnit A.toOver ≫ η[A.toOver]).left; simp
  have hinR_p₁ : inR ≫ p₁ = π ≫ A.zeroSection := by change ((λ_ A.toOver).inv ≫ (η[A.toOver] ⊗ₘ 𝟙 A.toOver) ≫ fst A.toOver A.toOver).left = (toUnit A.toOver ≫ η[A.toOver]).left; simp
  have hinR_p₂ : inR ≫ p₂ = 𝟙 X := by change ((λ_ A.toOver).inv ≫ (η[A.toOver] ⊗ₘ 𝟙 A.toOver) ≫ snd A.toOver A.toOver).left = 𝟙 X; simp; rfl
  have : A.zeroSection.IsOver (Spec (.of R)) := ⟨by erw [A.zeroSection_comp_toOver_hom]; change 𝟙 _ = Spec.map (CommRingCat.ofHom (algebraMap R R)); simp⟩
  let _ : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) := cohomologyBaseModule R X (SheafOfModules.unit X.ringCatSheaf) 1
  have hL := congrArg (cechPullbackHom R inL 1) hab; rw [map_add, ← LinearMap.comp_apply, ← cechPullbackHom_comp, cechPullbackHom_congr R hinL_m, cechPullbackHom_id, LinearMap.id_apply, ← LinearMap.comp_apply, ← cechPullbackHom_comp, cechPullbackHom_congr R hinL_p₁, cechPullbackHom_id, LinearMap.id_apply, ← LinearMap.comp_apply, ← cechPullbackHom_comp, cechPullbackHom_eq_zero_of_factors_through_spec R (inL ≫ p₂) A.zeroSection hinL_p₂ 0 b, add_zero] at hL
  have hR := congrArg (cechPullbackHom R inR 1) hab; rw [map_add, ← LinearMap.comp_apply, ← cechPullbackHom_comp, cechPullbackHom_congr R hinR_m, cechPullbackHom_id, LinearMap.id_apply, ← LinearMap.comp_apply, ← cechPullbackHom_comp, cechPullbackHom_eq_zero_of_factors_through_spec R (inR ≫ p₁) A.zeroSection hinR_p₁ 0 a, zero_add, ← LinearMap.comp_apply, ← cechPullbackHom_comp, cechPullbackHom_congr R hinR_p₂, cechPullbackHom_id, LinearMap.id_apply] at hR
  rw [← hL, ← hR] at hab; exact hab
end Lib.HilbertModularForms.Geometry.Crystalline
