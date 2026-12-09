module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1Bicomplex
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Homology.TotalComplex.Additive
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Comparison
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Leray
import TauCeti.Topology.Sheaves.Cech.Basic
import TauCeti.Topology.Sheaves.Flasque.Basic

/-!
# Acyclicity and Quasi-Isomorphism for the Čech Bicomplex

For finite open covers `U'` and `V'` of a topological space `Z`, this file proves:
1. `exactAt_tot_of_injective`: `(cechBi U' V' I.obj).total (.up ℕ)` is exact in positive degrees for
   any injective abelian sheaf `I`.
2. `shortExact_map_cechBiTotFunctor`: `cechBiTotFunctor U' V'` preserves short exactness of
   presheaf sequences that are short exact on all intersections `(⋂ᵢ U'_{a i}) ∩ (⋂ⱼ V'_{b j})`.
3. `quasiIso_cupZMap`: `cupZMap U' V' F.obj` is a quasi-isomorphism whenever `F` has vanishing
   higher cohomology on every finite intersection `(⋂ᵢ U'_{a i}) ∩ (⋂ⱼ V'_{b j})`.
-/

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TauCeti TauCeti.CategoryTheory
universe u
namespace Lib.HilbertModularForms.Geometry.Crystalline
variable {Z : TopCat.{u}} {ι κ : Type u} (U' : ι → Opens Z) (V' : κ → Opens Z)
/-! ### Exactness of the bicomplex totalization for injective sheaves -/
section InjectiveTotal

private def presheafCechComplexTermIso (N : (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}) (q : ℕ) :
    (presheafCechComplex V' N).X q ≅
      ∏ᶜ fun b : Fin (q + 1) → κ ↦
        (prod.functor.obj (∏ᶜ fun j ↦ V' (b j))).op ⋙ N :=
  let G : (Fin (q + 1) → κ) → (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u} := fun b ↦
    (prod.functor.flip.obj (∏ᶜ fun j ↦ V' (b j))).op ⋙ N
  let iso₁ : (presheafCechComplex V' N).X q ≅ ∏ᶜ G :=
    NatIso.ofComponents
      (fun W ↦ cechXIso V' ((resFunctor N).obj W) q ≪≫ (piObjIso G W).symm)
      fun {W W'} f ↦ by
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
        rw [← Category.assoc, Iso.comp_inv_eq]
        refine Pi.hom_ext _ _ fun b ↦ ?_
        change ((cechComplexFunctor V').map ((resFunctor N).map f)).f q ≫
          (cechXIso V' ((resFunctor N).obj W') q).hom ≫ Pi.π _ b = _
        rw [cechComplexFunctor_map_f_comp_cechXIso_hom_π]
        simp only [Category.assoc]
        have key : (piObjIso G W).inv ≫ (∏ᶜ G).map f ≫ (piObjIso G W').hom ≫ Pi.π _ b =
            Pi.π (fun s ↦ (G s).obj W) b ≫ (G b).map f := by
          rw [Iso.inv_comp_eq, piObjIso_hom_comp_π_assoc, piObjIso_hom_comp_π, NatTrans.naturality]
        erw [key]; rfl
  let iso₂ : ∏ᶜ G ≅ ∏ᶜ fun b : Fin (q + 1) → κ ↦
      (prod.functor.obj (∏ᶜ fun j ↦ V' (b j))).op ⋙ N :=
    Limits.Pi.mapIso fun b ↦ Functor.isoWhiskerRight
      (NatIso.op (NatIso.ofComponents (fun W ↦ prod.braiding _ W)
        fun _ ↦ Subsingleton.elim _ _)) N
  iso₁ ≪≫ iso₂

private abbrev biInjectiveE (N : (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    CochainComplex AddCommGrpCat.{u} ℕ :=
  (cechComplexFunctor V').obj ((prod.functor.obj (⊤ : Opens Z)).op ⋙ N)

private def biInjectiveEta (N : (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    biInjectiveE V' N ⟶ (cechBi U' V' N).X 0 where
  f q := (cechAugmentation U' isTerminalTop ((presheafCechComplex V' N).X q)).f 0
  comm' q q' _ := by
    have hnat := cechAugmentation_naturality U' isTerminalTop
      ((presheafCechComplex V' N).X q) ((presheafCechComplex V' N).d q q')
    exact HomologicalComplex.congr_hom hnat 0

private lemma biInjectiveEta_comp_d (N : (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    biInjectiveEta U' V' N ≫ (cechBi U' V' N).d 0 1 = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun q ↦ ?_
  have hcomm := (cechAugmentation U' isTerminalTop ((presheafCechComplex V' N).X q)).comm 0 1
  simp only [HomologicalComplex.single_obj_d, zero_comp] at hcomm
  change (cechAugmentation U' isTerminalTop ((presheafCechComplex V' N).X q)).f 0 ≫
    ((cechComplexFunctor U').obj ((presheafCechComplex V' N).X q)).d 0 1 = 0
  erw [← hcomm]

/-- For finite open covers `U'` (covering `Z`) and `V'`, and an injective abelian sheaf `I` on `Z`,
the total complex `(cechBi U' V' I.obj).total (.up ℕ)` is exact in every positive degree. -/
theorem exactAt_tot_of_injective [Finite ι] [Finite κ] (hU' : ⨆ i, U' i = ⊤)
    (I : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}) [Injective I] (n : ℕ) :
    ((cechBi U' V' I.obj).total (.up ℕ)).ExactAt (n + 1) := by
  have : TopCat.Presheaf.IsFlasque I.obj := TauCeti.Topology.isFlasque_of_injective I
  let K := cechBi U' V' I.obj
  let E := biInjectiveE V' I.obj
  let η := biInjectiveEta U' V' I.obj
  let hη := biInjectiveEta_comp_d U' V' I.obj
  have hrows (q : ℕ) : QuasiIso (K.rowCoaugmentation η hη q) := by
    have hpi : QuasiIso (cechAugmentation U' isTerminalTop
        (∏ᶜ fun b : Fin (q + 1) → κ ↦
          (prod.functor.obj (∏ᶜ fun j ↦ V' (b j))).op ⋙ I.obj)) :=
      quasiIso_cechAugmentation_pi U' isTerminalTop _ fun b ↦
        TopCat.Sheaf.quasiIso_cechAugmentation_prod_of_isFlasque (F := I) U' _
          (le_top.trans hU'.ge)
    have heq : K.rowCoaugmentation η hη q =
        cechAugmentation U' isTerminalTop ((presheafCechComplex V' I.obj).X q) := by
      refine HomologicalComplex.from_single_hom_ext ?_
      simp [HomologicalComplex₂.rowCoaugmentation_f_zero, η, biInjectiveEta]
    rw [heq, quasiIso_cechAugmentation_iff_of_iso U' isTerminalTop _
      (presheafCechComplexTermIso V' I.obj q)]
    exact hpi
  have htot : QuasiIso (K.totalCoaugmentation η hη) :=
    HomologicalComplex₂.quasiIso_totalCoaugmentation K η hη hrows
  have hexE : E.ExactAt (n + 1) := by
    let isoE : E ≅ (cechComplexFunctor V').obj I.obj :=
      (cechComplexFunctor V').mapIso
        (Functor.isoWhiskerRight (NatIso.op isTerminalTop.prodLeftUnitor).symm I.obj ≪≫
          Functor.isoWhiskerRight (Functor.opId (Opens Z)) I.obj ≪≫
          Functor.leftUnitor I.obj)
    rw [exactAt_iff_of_quasiIsoAt isoE.hom (n + 1)]
    exact exactAt_cechComplexFunctor_obj_obj_of_injective V' I n
  exact (exactAt_iff_of_quasiIsoAt (K.totalCoaugmentation η hη) (n + 1)).1 hexE
end InjectiveTotal
/-! ### Exactness of `cechBiTotFunctor` on locally short exact sequences -/
section ShortExact

private lemma presheafCechComplexMap_id (N : (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    presheafCechComplexMap V' (𝟙 N) = 𝟙 (presheafCechComplex V' N) := by
  refine HomologicalComplex.hom_ext _ _ fun q ↦ NatTrans.ext (funext fun W ↦ ?_)
  have h : ((presheafCechComplexMap V' (𝟙 N)).f q).app W =
      ((cechComplexFunctor V').map (𝟙 ((resFunctor N).obj W))).f q := by
    dsimp [presheafCechComplexMap]; congr 2
  rw [h, (cechComplexFunctor V').map_id]; rfl

private lemma presheafCechComplexMap_comp {N₁ N₂ N₃ : (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (α : N₁ ⟶ N₂) (β : N₂ ⟶ N₃) :
    presheafCechComplexMap V' (α ≫ β) =
      presheafCechComplexMap V' α ≫ presheafCechComplexMap V' β := by
  refine HomologicalComplex.hom_ext _ _ fun q ↦ NatTrans.ext (funext fun W ↦ ?_)
  have h : ((presheafCechComplexMap V' (α ≫ β)).f q).app W =
      ((cechComplexFunctor V').map (Functor.whiskerLeft (prod.functor.obj W.unop).op α ≫
        Functor.whiskerLeft (prod.functor.obj W.unop).op β)).f q := by
    dsimp [presheafCechComplexMap]; congr 2
  rw [h, (cechComplexFunctor V').map_comp]; rfl

private lemma presheafCechComplexMap_zero (N₁ N₂ : (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    presheafCechComplexMap V' (0 : N₁ ⟶ N₂) = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun q ↦ NatTrans.ext (funext fun W ↦ ?_)
  have h : ((presheafCechComplexMap V' (0 : N₁ ⟶ N₂)).f q).app W =
      ((cechComplexFunctor V').map (0 : (resFunctor N₁).obj W ⟶ (resFunctor N₂).obj W)).f q := by
    dsimp [presheafCechComplexMap]; congr 2
  rw [h, (cechComplexFunctor V').map_zero]; rfl

private def presheafCechEvalFunctor (q : ℕ) :
    ((Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ ((Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}) where
  obj N := (presheafCechComplex V' N).X q
  map α := (presheafCechComplexMap V' α).f q
  map_id N := HomologicalComplex.congr_hom (presheafCechComplexMap_id V' N) q
  map_comp α β := HomologicalComplex.congr_hom (presheafCechComplexMap_comp V' α β) q

private instance (q : ℕ) : (presheafCechEvalFunctor V' q).PreservesZeroMorphisms where
  map_zero X Y := HomologicalComplex.congr_hom (presheafCechComplexMap_zero V' X Y) q

/-- Functor taking a presheaf `N` to its Čech bicomplex `cechBi U' V' N`. -/
@[expose] def cechBiFunctor :
    ((Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
      HomologicalComplex₂ AddCommGrpCat.{u} (.up ℕ) (.up ℕ) where
  obj N := cechBi U' V' N
  map α := cechBiMap U' V' α
  map_id N := by
    dsimp [cechBiMap]
    rw [presheafCechComplexMap_id, ((cechComplexFunctor U').mapHomologicalComplex (.up ℕ)).map_id,
      (HomologicalComplex₂.flipFunctor _ _ _).map_id]
    rfl
  map_comp α β := by
    dsimp [cechBiMap]
    rw [presheafCechComplexMap_comp,
      ((cechComplexFunctor U').mapHomologicalComplex (.up ℕ)).map_comp,
      (HomologicalComplex₂.flipFunctor _ _ _).map_comp]

instance : (cechBiFunctor U' V').PreservesZeroMorphisms where
  map_zero X Y := by
    refine HomologicalComplex.hom_ext _ _ fun p ↦ HomologicalComplex.hom_ext _ _ fun q ↦ ?_
    change (((cechComplexFunctor U').map ((presheafCechComplexMap V' (0 : X ⟶ Y)).f q)).f p) = 0
    rw [presheafCechComplexMap_zero, HomologicalComplex.zero_f, (cechComplexFunctor U').map_zero,
      HomologicalComplex.zero_f]

/-- Functor taking a presheaf `N` to the total complex of its Čech bicomplex `cechBi U' V' N`. -/
@[expose] def cechBiTotFunctor :
    ((Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ CochainComplex AddCommGrpCat.{u} ℕ :=
  cechBiFunctor U' V' ⋙ HomologicalComplex₂.totalFunctor AddCommGrpCat.{u} (.up ℕ) (.up ℕ) (.up ℕ)

instance : (cechBiTotFunctor U' V').PreservesZeroMorphisms :=
  inferInstanceAs ((cechBiFunctor U' V' ⋙
    HomologicalComplex₂.totalFunctor AddCommGrpCat.{u} (.up ℕ) (.up ℕ) (.up ℕ)).PreservesZeroMorphisms)

private lemma cechBiEval_shortExact
    (S : ShortComplex ((Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}))
    (hS : ∀ (p q : ℕ) (a : Fin (p + 1) → ι) (b : Fin (q + 1) → κ),
      (S.map ((evaluation _ _).obj
        (op ((∏ᶜ fun i ↦ U' (a i)) ⨯ (∏ᶜ fun j ↦ V' (b j)))))).ShortExact)
    (p q : ℕ) :
    (S.map (cechBiFunctor U' V' ⋙ HomologicalComplex.eval _ _ p ⋙
      HomologicalComplex.eval _ _ q)).ShortExact := by
  have h1 : ∀ (p' : ℕ) (a : Fin (p' + 1) → ι),
      ((S.map (presheafCechEvalFunctor V' q)).map
        ((evaluation _ _).obj (op (∏ᶜ fun i ↦ U' (a i))))).ShortExact := by
    intro p' a
    let Fa : ((Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ ((Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}) :=
      (Functor.whiskeringLeft _ _ _).obj (prod.functor.obj (∏ᶜ fun i ↦ U' (a i))).op
    have hFa : (S.map (Fa ⋙ cechComplexFunctor V')).ShortExact :=
      shortExact_map_cechComplexFunctor V' (S.map Fa) fun m b ↦ hS p' m a b
    have hq := hFa.map_of_exact (HomologicalComplex.eval AddCommGrpCat.{u} (.up ℕ) q)
    exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [presheafCechEvalFunctor, presheafCechComplexMap, Fa]; rfl)
      (by simp [presheafCechEvalFunctor, presheafCechComplexMap, Fa]; rfl) :
        (S.map (Fa ⋙ cechComplexFunctor V')).map (HomologicalComplex.eval _ _ q) ≅
        (S.map (presheafCechEvalFunctor V' q)).map ((evaluation _ _).obj (op (∏ᶜ fun i ↦ U' (a i))))) hq
  have h2 : (S.map (presheafCechEvalFunctor V' q ⋙ cechComplexFunctor U')).ShortExact :=
    shortExact_map_cechComplexFunctor U' (S.map (presheafCechEvalFunctor V' q)) h1
  have h3 := h2.map_of_exact (HomologicalComplex.eval AddCommGrpCat.{u} (.up ℕ) p)
  have e₂ : (S.map (presheafCechEvalFunctor V' q ⋙ cechComplexFunctor U')).map
        (HomologicalComplex.eval AddCommGrpCat.{u} (.up ℕ) p) ≅
      S.map (cechBiFunctor U' V' ⋙ HomologicalComplex.eval _ _ p ⋙ HomologicalComplex.eval _ _ q) :=
    { hom := { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := 𝟙 _,
               comm₁₂ := (Category.id_comp _).trans (by erw [Category.comp_id]; rfl),
               comm₂₃ := (Category.id_comp _).trans (by erw [Category.comp_id]; rfl) }
      inv := { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := 𝟙 _,
               comm₁₂ := (Category.id_comp _).trans (by erw [Category.comp_id]; rfl),
               comm₂₃ := (Category.id_comp _).trans (by erw [Category.comp_id]; rfl) }
      hom_inv_id := by ext : 1 <;> exact Category.comp_id _
      inv_hom_id := by ext : 1 <;> exact Category.comp_id _ }
  exact ShortComplex.shortExact_of_iso e₂ h3

/-- `cechBiTotFunctor U' V'` preserves short exactness of presheaf sequences that are short exact
on all finite intersections `(∏ᶜ U' a) ⨯ (∏ᶜ V' b)`. -/
theorem shortExact_map_cechBiTotFunctor
    (S : ShortComplex ((Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}))
    (hS : ∀ (p q : ℕ) (a : Fin (p + 1) → ι) (b : Fin (q + 1) → κ),
      (S.map ((evaluation _ _).obj
        (op ((∏ᶜ fun i ↦ U' (a i)) ⨯ (∏ᶜ fun j ↦ V' (b j)))))).ShortExact) :
    (S.map (cechBiTotFunctor U' V')).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  let c := (ComplexShape.up ℕ).π (ComplexShape.up ℕ) (ComplexShape.up ℕ)
  let J := ↥(c ⁻¹' {n})
  let D : ((Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ (Discrete J ⥤ AddCommGrpCat.{u}) :=
    { obj N := Discrete.functor (((cechBiFunctor U' V').obj N).toGradedObject.mapObjFun c n)
      map α := Discrete.natTrans fun x ↦ ((cechBiMap U' V' α).f x.as.1.1).f x.as.1.2
      map_id N := by
        refine NatTrans.ext (funext fun x ↦ ?_); exact HomologicalComplex.congr_hom
          (HomologicalComplex.congr_hom ((cechBiFunctor U' V').map_id N) x.as.1.1) x.as.1.2
      map_comp α β := by
        refine NatTrans.ext (funext fun x ↦ ?_); exact HomologicalComplex.congr_hom
          (HomologicalComplex.congr_hom ((cechBiFunctor U' V').map_comp α β) x.as.1.1) x.as.1.2 }
  have : D.PreservesZeroMorphisms := ⟨fun {X Y} ↦ by
    refine NatTrans.ext (funext fun x ↦ ?_); exact HomologicalComplex.congr_hom
      (HomologicalComplex.congr_hom ((cechBiFunctor U' V').map_zero X Y) x.as.1.1) x.as.1.2⟩
  have hD : (S.map (D ⋙ colim)).ShortExact := by
    refine (ShortComplex.shortExact_of_forall_evaluation (S.map D) fun x ↦ ?_).map_of_exact colim
    exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      rfl rfl : S.map (cechBiFunctor U' V' ⋙ HomologicalComplex.eval _ _ x.as.1.1 ⋙
        HomologicalComplex.eval _ _ x.as.1.2) ≅
        (S.map D).map ((evaluation (Discrete J) AddCommGrpCat.{u}).obj x))
      (cechBiEval_shortExact U' V' S hS x.as.1.1 x.as.1.2)
  let iso : D ⋙ colim ≅ cechBiTotFunctor U' V' ⋙ HomologicalComplex.eval _ _ n :=
    NatIso.ofComponents (fun N ↦
      (colimit.isColimit (D.obj N)).coconePointUniqueUpToIso
        (((cechBiFunctor U' V').obj N).toGradedObject.isColimitCofanMapObj c n))
      fun {N₁ N₂} α ↦ by
        refine (colimit.isColimit (D.obj N₁)).hom_ext fun x ↦ ?_
        have h₁ := (colimit.isColimit (D.obj N₁)).comp_coconePointUniqueUpToIso_hom
          (((cechBiFunctor U' V').obj N₁).toGradedObject.isColimitCofanMapObj c n) x
        have h₂ := (colimit.isColimit (D.obj N₂)).comp_coconePointUniqueUpToIso_hom
          (((cechBiFunctor U' V').obj N₂).toGradedObject.isColimitCofanMapObj c n) x
        have hnat : (colimit.cocone (D.obj N₁)).ι.app x ≫ (D ⋙ colim).map α =
            (D.map α).app x ≫ (colimit.cocone (D.obj N₂)).ι.app x := colimit.ι_map (D.map α) x
        rw [← Category.assoc, hnat, Category.assoc]
        erw [h₂, reassoc_of% h₁]
        erw [HomologicalComplex₂.ιTotal_map]; rfl
  exact ShortComplex.shortExact_of_iso (S.mapNatIso iso) hD
end ShortExact

/-! ### Dimension shifting for `cupZMap` -/
section DimensionShift
variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u})]
/-- `F` has vanishing higher cohomology on every finite intersection `(∏ᶜ U' a) ⨯ (∏ᶜ V' b)`. -/
@[expose] def IsBiLeray (F : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}) : Prop :=
  ∀ (p q : ℕ) (a : Fin (p + 1) → ι) (b : Fin (q + 1) → κ) (k : ℕ),
    Subsingleton (F.H'.{u} (k + 1) ((∏ᶜ fun i ↦ U' (a i)) ⨯ (∏ᶜ fun j ↦ V' (b j))))
private lemma isBiLeray_cokernel {F : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}}
    (hF : IsBiLeray U' V' F) :
    IsBiLeray U' V' (cokernel (Injective.ι F)) :=
  fun p q a b k ↦ _root_.CategoryTheory.Sheaf.H'.subsingleton_X₃
    (injectiveCokernelSequence_shortExact F) _ (k + 1)
    (Abelian.Ext.subsingleton_of_injective _ _ _) (hF p q a b (k + 1))

private def biTotInjectiveCokernelSequence
    (F : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}) :
    ShortComplex (CochainComplex AddCommGrpCat.{u} ℕ) :=
  ((injectiveCokernelSequence F).map (sheafToPresheaf _ AddCommGrpCat.{u})).map
    (cechBiTotFunctor U' V')

private lemma biTotInjectiveCokernelSequence_shortExact
    {F : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}} (hF : IsBiLeray U' V' F) :
    (biTotInjectiveCokernelSequence U' V' F).ShortExact :=
  shortExact_map_cechBiTotFunctor U' V'
    ((injectiveCokernelSequence F).map (sheafToPresheaf _ AddCommGrpCat.{u})) fun p q a b ↦
      _root_.CategoryTheory.Sheaf.H'.shortExact_map_sheafSections
        (injectiveCokernelSequence_shortExact F) _ (hF p q a b 0)

omit [HasExt.{u} (Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u})] in
private lemma prodCov_pi_eq {m : ℕ} (c : Fin (m + 1) → ι × κ) :
    (∏ᶜ fun l ↦ prodCov U' V' (c l)) =
      ((∏ᶜ fun i ↦ U' (c i).1) ⨯ (∏ᶜ fun j ↦ V' (c j).2)) :=
  le_antisymm
    (leOfHom (Limits.prod.lift (Pi.lift fun i ↦ Pi.π _ i ≫ homOfLE inf_le_left)
      (Pi.lift fun j ↦ Pi.π _ j ≫ homOfLE inf_le_right)))
    (leOfHom (Pi.lift fun l ↦ homOfLE (le_inf
      (leOfHom (Limits.prod.fst ≫ Pi.π _ l)) (leOfHom (Limits.prod.snd ≫ Pi.π _ l)))))

private lemma cechInjectiveCokernelSequence_prodCov_shortExact
    {F : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}} (hF : IsBiLeray U' V' F) :
    (cechInjectiveCokernelSequence (prodCov U' V') F).ShortExact :=
  cechInjectiveCokernelSequence_shortExact (prodCov U' V') fun m c ↦ by
    rw [prodCov_pi_eq]; exact hF m m (fun i ↦ (c i).1) (fun j ↦ (c j).2) 0

private def cupZMapShortComplexHom
    (F : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}) :
    biTotInjectiveCokernelSequence U' V' F ⟶ cechInjectiveCokernelSequence (prodCov U' V') F where
  τ₁ := cupZMap U' V' F.obj
  τ₂ := cupZMap U' V' (Injective.under F).obj
  τ₃ := cupZMap U' V' (cokernel (Injective.ι F)).obj
  comm₁₂ := (cupZMap_naturality U' V' (Injective.ι F).hom).symm
  comm₂₃ := (cupZMap_naturality U' V' (cokernel.π (Injective.ι F)).hom).symm

private lemma isIso_homologyMap_cupZMap_aux [Finite ι] [Finite κ] (hU' : ⨆ i, U' i = ⊤) :
    ∀ (n : ℕ) (F : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}),
      IsBiLeray U' V' F →
      IsIso (HomologicalComplex.homologyMap (cupZMap U' V' F.obj) n)
  | 0, F, _ => isIso_homologyMap_cupZMap_zero U' V' F.obj
  | 1, F, hF => by
    let φ := cupZMapShortComplexHom U' V' F
    have hS₁ := biTotInjectiveCokernelSequence_shortExact U' V' hF
    have hS₂ := cechInjectiveCokernelSequence_prodCov_shortExact U' V' hF
    have hz₁ : IsZero ((biTotInjectiveCokernelSequence U' V' F).X₂.homology 1) :=
      (exactAt_tot_of_injective U' V' hU' (Injective.under F) 0).isZero_homology
    have hz₂ : IsZero ((cechInjectiveCokernelSequence (prodCov U' V') F).X₂.homology 1) :=
      (exactAt_cechComplexFunctor_obj_obj_of_injective (prodCov U' V')
        (Injective.under F) 0).isZero_homology
    have : Epi (hS₁.δ 0 1 rfl) := hS₁.epi_δ 0 1 _ hz₁
    have : Epi (hS₂.δ 0 1 rfl) := hS₂.epi_δ 0 1 _ hz₂
    have : IsIso (HomologicalComplex.homologyMap φ.τ₂ 0) := isIso_homologyMap_cupZMap_zero U' V' _
    have : IsIso (HomologicalComplex.homologyMap φ.τ₃ 0) := isIso_homologyMap_cupZMap_zero U' V' _
    let e := CokernelCofork.mapIsoOfIsColimit
      (hS₁.homology_exact₃ 0 1 rfl).gIsCokernel (hS₂.homology_exact₃ 0 1 rfl).gIsCokernel
      (Arrow.isoMk (asIso (HomologicalComplex.homologyMap φ.τ₂ 0))
        (asIso (HomologicalComplex.homologyMap φ.τ₃ 0)) (by
          simpa [HomologicalComplex.homologyMap_comp] using
            ((HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (.up ℕ) 0).congr_map
              φ.comm₂₃)))
    have hcomm : hS₁.δ 0 1 rfl ≫ e.hom = hS₁.δ 0 1 rfl ≫ HomologicalComplex.homologyMap φ.τ₁ 1 := by
      have hπ : hS₁.δ 0 1 rfl ≫ e.hom =
          HomologicalComplex.homologyMap φ.τ₃ 0 ≫ hS₂.δ 0 1 rfl :=
        CokernelCofork.π_mapOfIsColimit _ (hS₁.homology_exact₃ 0 1 rfl).gIsCokernel _
      exact hπ.trans (HomologicalComplex.HomologySequence.δ_naturality φ hS₁ hS₂ 0 1 rfl).symm
    have heq : HomologicalComplex.homologyMap (cupZMap U' V' F.obj) 1 = e.hom :=
      ((cancel_epi (hS₁.δ 0 1 rfl)).1 hcomm).symm
    rw [heq]; exact e.isIso_hom
  | n + 1 + 1, F, hF => by
    let φ := cupZMapShortComplexHom U' V' F
    have hS₁ := biTotInjectiveCokernelSequence_shortExact U' V' hF
    have hS₂ := cechInjectiveCokernelSequence_prodCov_shortExact U' V' hF
    have hz₁₁ : IsZero ((biTotInjectiveCokernelSequence U' V' F).X₂.homology (n + 1)) :=
      (exactAt_tot_of_injective U' V' hU' (Injective.under F) n).isZero_homology
    have hz₁₂ : IsZero ((biTotInjectiveCokernelSequence U' V' F).X₂.homology (n + 2)) :=
      (exactAt_tot_of_injective U' V' hU' (Injective.under F) (n + 1)).isZero_homology
    have hz₂₁ : IsZero ((cechInjectiveCokernelSequence (prodCov U' V') F).X₂.homology (n + 1)) :=
      (exactAt_cechComplexFunctor_obj_obj_of_injective (prodCov U' V') (Injective.under F) n).isZero_homology
    have hz₂₂ : IsZero ((cechInjectiveCokernelSequence (prodCov U' V') F).X₂.homology (n + 2)) :=
      (exactAt_cechComplexFunctor_obj_obj_of_injective (prodCov U' V') (Injective.under F) (n + 1)).isZero_homology
    have : IsIso (hS₁.δ (n + 1) (n + 2) rfl) := hS₁.isIso_δ (n + 1) (n + 2) rfl hz₁₁ hz₁₂
    have : IsIso (hS₂.δ (n + 1) (n + 2) rfl) := hS₂.isIso_δ (n + 1) (n + 2) rfl hz₂₁ hz₂₂
    have : IsIso (HomologicalComplex.homologyMap φ.τ₃ (n + 1)) :=
      isIso_homologyMap_cupZMap_aux hU' (n + 1) _ (isBiLeray_cokernel U' V' hF)
    have hnat := HomologicalComplex.HomologySequence.δ_naturality φ hS₁ hS₂ (n + 1) (n + 2) rfl
    have heq : HomologicalComplex.homologyMap φ.τ₁ (n + 2) =
        inv (hS₁.δ (n + 1) (n + 2) rfl) ≫
          (HomologicalComplex.homologyMap φ.τ₃ (n + 1) ≫ hS₂.δ (n + 1) (n + 2) rfl) :=
      (IsIso.eq_inv_comp _).2 hnat
    change IsIso (HomologicalComplex.homologyMap φ.τ₁ (n + 2)); rw [heq]; infer_instance

/-- If `U'` and `V'` are finite open covers of `Z` and `F` has vanishing higher cohomology on
every finite intersection `(∏ᶜ U' a) ⨯ (∏ᶜ V' b)`, then `cupZMap U' V' F.obj` is a
quasi-isomorphism. -/
theorem quasiIso_cupZMap [Finite ι] [Finite κ] (hU' : ⨆ i, U' i = ⊤)
    (F : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}) (hF : IsBiLeray U' V' F) :
    QuasiIso (cupZMap U' V' F.obj) := by
  rw [quasiIso_iff]; intro n; rw [quasiIsoAt_iff_isIso_homologyMap]
  exact isIso_homologyMap_cupZMap_aux U' V' hU' n F hF
end DimensionShift
end Lib.HilbertModularForms.Geometry.Crystalline
