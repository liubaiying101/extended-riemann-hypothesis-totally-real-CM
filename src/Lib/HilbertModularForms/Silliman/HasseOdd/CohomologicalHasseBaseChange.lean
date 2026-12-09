module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.LocalScalars
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Comp

/-!
# Higher Direct Image Base Change Without Affineness

Generalizes `TauCeti.AlgebraicGeometry.higherDirectImageBaseChange` from `[IsAffine Y]` to
arbitrary `Y : Scheme.{0}`, using `cohomologyOnPullbackι_higherDirectImagePresheafToPresheafIso_hom_app_smul`
and `cohomologyOnPullback_cohomologyOnRes_cohomologyOnPullback_ι` to verify linearity over local
functions `Γ(Y, V)`.
-/

@[expose] public section

namespace Lib.HilbertModularForms.Silliman.HasseOdd

open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory Opposite Scheme.Modules Scheme.Hom

private lemma cohomologyOnMap_smul_eq {X : Scheme.{0}} {M N : X.Modules}
    (φ : M ⟶ N) (n : ℕ) (U : X.Opens) (r : Γ(X, ⊤)) (x : cohomologyOn M n U) :
    cohomologyOnMap φ n U (r • x) = r • cohomologyOnMap φ n U x := by
  rw [cohomologyOn_smul_def, cohomologyOn_smul_def, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, ← cohomologyOnMap_comp, ← cohomologyOnMap_comp,
    Scheme.Modules.globalSectionsSmul_naturality]

private lemma resLE_appTop_topIso_inv {X Y : Scheme.{0}} (g : X ⟶ Y)
    (W : Y.Opens) (W' : X.Opens) (hle : W' ≤ g ⁻¹ᵁ W) (s : Γ(Y, W)) :
    (g.resLE W W' hle).appTop (W.topIso.inv s) =
      W'.topIso.inv (X.presheaf.map (homOfLE hle).op ((g.app W).hom s)) := by
  have hL : Y.presheaf.map (eqToHom (Scheme.Opens.ι_image_top W)).op ≫
      g.appLE (W.ι ''ᵁ ⊤) (W'.ι ''ᵁ (g.resLE W W' hle ⁻¹ᵁ ⊤))
        (by simp [hle]) =
      g.app W ≫ X.presheaf.map (homOfLE hle).op ≫
        X.presheaf.map (eqToHom (by simp : W'.ι ''ᵁ (g.resLE W W' hle ⁻¹ᵁ ⊤) = W')).op := by
    dsimp only [Scheme.Hom.appLE]
    rw [← Category.assoc, g.naturality (eqToHom (Scheme.Opens.ι_image_top W)).op,
      Category.assoc]
    congr 1
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    rfl
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.resLE_appLE]
  simp only [Scheme.Opens.topIso_inv]
  erw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Category.assoc]
  exact ConcreteCategory.congr_hom hL s

private lemma higherDirectImagePresheafMapBaseChange_app_smul_local
    {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
    (h : g' ≫ f = f' ≫ g) (q : ℕ) (M : X.Modules) (V : Y.Opens)
    (r : Γ(Y, V)) (x : ((f.higherDirectImagePresheaf q).obj M).obj (op V)) :
    (higherDirectImagePresheafMapBaseChange h q M).app (op V)
        ((show Y.ringCatSheaf.obj.obj (op V) from r) • x) =
      (show Y'.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ V)) from (g.app V).hom r) •
        (show ((f'.higherDirectImagePresheaf q).obj _).obj (op (g ⁻¹ᵁ V)) from
          (higherDirectImagePresheafMapBaseChange h q M).app (op V) x) := by
  let M' := (Scheme.Modules.pullback g').obj M
  let W : X.Opens := f ⁻¹ᵁ V
  let W' : X'.Opens := f' ⁻¹ᵁ (g ⁻¹ᵁ V)
  have hle : W' ≤ g' ⁻¹ᵁ W := (preimage_preimage_eq_of_comp_eq h V).le
  apply (ConcreteCategory.bijective_of_isIso
    ((f'.higherDirectImagePresheafToPresheafIso M' q).hom.app (op (g ⁻¹ᵁ V)))).injective
  apply (W'.cohomologyOnPullbackι_injective M' q)
  rw [cohomologyOnPullbackι_higherDirectImagePresheafToPresheafIso_hom_app_smul]
  rw [higherDirectImagePresheafMapBaseChange_app_apply,
    higherDirectImagePresheafMapBaseChange_app_apply]
  have hid : ∀ z : cohomologyOn M' q W',
      ((f'.higherDirectImagePresheafToPresheafIso M' q).hom.app (op (g ⁻¹ᵁ V)))
        (((f'.higherDirectImagePresheafToPresheafIso M' q).inv.app (op (g ⁻¹ᵁ V))) z) = z := by
    intro z
    simp only [Iso.inv_hom_id_app_apply]
  dsimp only [M'] at hid ⊢
  rw [hid, hid]
  have hc (y : cohomologyOn M q W) :
      W'.cohomologyOnPullbackι ((Scheme.Modules.pullback g').obj M) q
          (cohomologyOnRes _ q hle (g'.cohomologyOnPullback M q W y)) =
        cohomologyOnRes _ q (g'.resLE W W' hle).preimage_top.ge
          (cohomologyOnMap ((Scheme.Modules.pullbackComp (g'.resLE W W' hle) W.ι).hom.app M ≫
              (Scheme.Modules.pullbackCongr (g'.resLE_comp_ι hle)).hom.app M ≫
                (Scheme.Modules.pullbackComp W'.ι g').inv.app M) q ((g'.resLE W W' hle) ⁻¹ᵁ ⊤)
            ((g'.resLE W W' hle).cohomologyOnPullback ((Scheme.Modules.pullback W.ι).obj M) q ⊤
              (W.cohomologyOnPullbackι M q y))) := by
    have hcomp := ConcreteCategory.congr_hom
      (g'.cohomologyOnPullback_cohomologyOnRes_cohomologyOnPullback_ι M q W W' hle) y
    simpa only [ConcreteCategory.comp_apply, Scheme.Opens.cohomologyOnPullbackι_def] using hcomp
  erw [hc, hc]
  rw [cohomologyOnPullbackι_higherDirectImagePresheafToPresheafIso_hom_app_smul]
  rw [Scheme.Hom.cohomologyOnPullback_smul]
  rw [cohomologyOnMap_smul_eq]
  rw [← cohomologyOnResLinear_apply, LinearMap.map_smul, cohomologyOnResLinear_apply]
  have hscalar : (g'.resLE W W' hle).appTop (W.topIso.inv ((f.app V).hom r)) =
      W'.topIso.inv ((f'.app (g ⁻¹ᵁ V)).hom ((g.app V).hom r)) := by
    rw [resLE_appTop_topIso_inv]
    congr 1
    have hm : (f.app V ≫ g'.app W) ≫ X'.presheaf.map (homOfLE hle).op =
        g.app V ≫ f'.app (g ⁻¹ᵁ V) := by
      have hs := Scheme.Hom.congr_appLE (g' ≫ f) h V W' hle le_rfl
      dsimp only [Scheme.Hom.appLE] at hs
      rw [Scheme.Hom.comp_app, Scheme.Hom.comp_app] at hs
      have hid_op : (homOfLE (le_rfl : W' ≤ f' ⁻¹ᵁ g ⁻¹ᵁ V)).op = 𝟙 (op W') := rfl
      erw [hid_op, CategoryTheory.Functor.map_id, Category.comp_id] at hs
      exact hs
    have hmr := ConcreteCategory.congr_hom hm r
    simpa [CommRingCat.hom_comp, RingHom.comp_apply] using hmr
  rw [hscalar]

/-- Presheaf base change map `V ↦ H^q(f⁻¹ V, M) ⟶ g_* R^q f'_* g'^* M` without `[IsAffine Y]`. -/
noncomputable def higherDirectImagePresheafBaseChangeNonAffine
    {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
    (h : g' ≫ f = f' ≫ g) (q : ℕ) (M : X.Modules) :
    (f.higherDirectImagePresheaf q).obj M ⟶
      (SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)).obj
        ((Scheme.Modules.pushforward g).obj
          ((f'.higherDirectImage q).obj ((Scheme.Modules.pullback g').obj M))) :=
  PresheafOfModules.homMk (higherDirectImagePresheafBaseChangeToPresheaf h q M) fun ⟨V⟩ r x ↦ by
    refine (higherDirectImagePresheafBaseChangeToPresheaf_app_apply h q M V
      ((show Y.ringCatSheaf.obj.obj (op V) from r) • x)).trans ?_
    rw [higherDirectImagePresheafMapBaseChange_app_smul_local]
    refine ((((f'.higherDirectImagePresheafToSheaf q).app _).app _).hom.map_smul _ _).trans ?_
    exact congrArg ((show Y'.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ V)) from (g.app V).hom r) • ·)
      (higherDirectImagePresheafBaseChangeToPresheaf_app_apply h q M V x).symm

private lemma higherDirectImagePresheafBaseChangeNonAffine_naturality
    {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
    (h : g' ≫ f = f' ≫ g) (q : ℕ) {M N : X.Modules} (φ : M ⟶ N) :
    (f.higherDirectImagePresheaf q).map φ ≫ higherDirectImagePresheafBaseChangeNonAffine h q N =
      higherDirectImagePresheafBaseChangeNonAffine h q M ≫
        (SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)).map
          ((Scheme.Modules.pushforward g).map
            ((f'.higherDirectImage q).map ((Scheme.Modules.pullback g').map φ))) := by
  ext ⟨V⟩ x
  exact higherDirectImagePresheafBaseChangeToPresheaf_app_map h q φ V x

/-- Transposed higher direct image base change `R^q f_* ⟶ g'^* ⋙ R^q f'_* ⋙ g_*` without
`[IsAffine Y]`. -/
noncomputable def higherDirectImageBaseChangeTransposeNonAffine
    {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
    (h : g' ≫ f = f' ≫ g) (q : ℕ) :
    f.higherDirectImage q ⟶ Scheme.Modules.pullback g' ⋙ f'.higherDirectImage q ⋙
      Scheme.Modules.pushforward g where
  app M := ((f.higherDirectImagePresheafSheafificationIso q).app M).inv ≫
    ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).homEquiv _ _).symm
      (higherDirectImagePresheafBaseChangeNonAffine h q M)
  naturality M N φ := by
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
    have h₁ := (f.higherDirectImagePresheafSheafificationIso q).inv.naturality φ
    have h₂ := adj.homEquiv_naturality_left_symm ((f.higherDirectImagePresheaf q).map φ)
      (higherDirectImagePresheafBaseChangeNonAffine h q N)
    have h₃ := adj.homEquiv_naturality_right_symm (higherDirectImagePresheafBaseChangeNonAffine h q M)
      ((Scheme.Modules.pushforward g).map
        ((f'.higherDirectImage q).map ((Scheme.Modules.pullback g').map φ)))
    rw [higherDirectImagePresheafBaseChangeNonAffine_naturality] at h₂
    simp only [Iso.app_inv, CategoryTheory.Functor.comp_map]
    exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _))).trans
      ((congrArg (_ ≫ ·) (h₂.symm.trans h₃)).trans (Category.assoc _ _ _).symm)

/-- Higher direct image base change `g^* R^q f_* ⟶ R^q f'_* g'^*` without `[IsAffine Y]`. -/
noncomputable def higherDirectImageBaseChangeNonAffine
    {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
    (h : g' ≫ f = f' ≫ g) (q : ℕ) :
    f.higherDirectImage q ⋙ Scheme.Modules.pullback g ⟶
      Scheme.Modules.pullback g' ⋙ f'.higherDirectImage q :=
  Functor.whiskerRight (higherDirectImageBaseChangeTransposeNonAffine h q) (Scheme.Modules.pullback g) ≫
    Functor.whiskerLeft (Scheme.Modules.pullback g' ⋙ f'.higherDirectImage q)
      (Scheme.Modules.pullbackPushforwardAdjunction g).counit

end Lib.HilbertModularForms.Silliman.HasseOdd
