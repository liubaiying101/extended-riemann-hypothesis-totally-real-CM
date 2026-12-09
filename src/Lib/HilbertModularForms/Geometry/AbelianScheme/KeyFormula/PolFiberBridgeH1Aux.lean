module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Comp
import TauCeti.Topology.Sheaves.Cohomology.Instances

/-!
# Auxiliary Affine Lifting and Isomorphism Pullback Lemmas

1. `affineBaseChangeLift`: lifting an inclusion of affine opens `V ≤ U` to `A_V ⟶ A_U`, with
   `IsPullback`, `IsOpenImmersion`, and `IsAffineHom` properties.
2. `bijective_cohomologyPullback_of_isIso`: pullback along a scheme isomorphism induces a bijection
   on sheaf cohomology `Hⁿ(Y, M) → Hⁿ(X, g^* M)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TopologicalSpace TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

def affineBaseChangeLift {S : Scheme.{0}} (A : AbelianScheme S)
    {U V : S.affineOpens} (hVU : V.1 ≤ U.1) :
    (A.baseChange V.2.fromSpec).toScheme ⟶ (A.baseChange U.2.fromSpec).toScheme :=
  pullback.lift (pullback.fst A.toOver.hom V.2.fromSpec)
    ((A.baseChange V.2.fromSpec).toOver.hom ≫ Spec.map (S.presheaf.map (homOfLE hVU).op))
    (by
      rw [Category.assoc, U.2.map_fromSpec V.2 (homOfLE hVU).op]
      exact pullback.condition)

lemma affineBaseChangeLift_fst {S : Scheme.{0}} (A : AbelianScheme S)
    {U V : S.affineOpens} (hVU : V.1 ≤ U.1) :
    affineBaseChangeLift A hVU ≫ pullback.fst A.toOver.hom U.2.fromSpec =
      pullback.fst A.toOver.hom V.2.fromSpec :=
  pullback.lift_fst _ _ _

lemma affineBaseChangeLift_snd {S : Scheme.{0}} (A : AbelianScheme S)
    {U V : S.affineOpens} (hVU : V.1 ≤ U.1) :
    affineBaseChangeLift A hVU ≫ (A.baseChange U.2.fromSpec).toOver.hom =
      (A.baseChange V.2.fromSpec).toOver.hom ≫ Spec.map (S.presheaf.map (homOfLE hVU).op) :=
  pullback.lift_snd _ _ _

lemma isOpenImmersion_fromSpec_pullback_fst {S : Scheme.{0}} (A : AbelianScheme S)
    (U : S.affineOpens) : IsOpenImmersion (pullback.fst A.toOver.hom U.2.fromSpec) := by
  have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback A.toOver.hom U.2.fromSpec).flip
    ‹_›

lemma isPullback_affineBaseChangeLift {S : Scheme.{0}} (A : AbelianScheme S)
    {U V : S.affineOpens} (hVU : V.1 ≤ U.1) :
    IsPullback (affineBaseChangeLift A hVU) (A.baseChange V.2.fromSpec).toOver.hom
      (A.baseChange U.2.fromSpec).toOver.hom (Spec.map (S.presheaf.map (homOfLE hVU).op)) :=
  IsPullback.of_right
    (IsPullback.of_iso (IsPullback.of_hasPullback A.toOver.hom V.2.fromSpec)
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by erw [affineBaseChangeLift_fst, Category.comp_id])
      (by rfl)
      (by simp)
      (by simp [U.2.map_fromSpec V.2 (homOfLE hVU).op]))
    (affineBaseChangeLift_snd A hVU)
    (IsPullback.of_hasPullback A.toOver.hom U.2.fromSpec)

lemma isOpenImmersion_affineBaseChangeLift {S : Scheme.{0}} (A : AbelianScheme S)
    {U V : S.affineOpens} (hVU : V.1 ≤ U.1) : IsOpenImmersion (affineBaseChangeLift A hVU) := by
  have : IsOpenImmersion (Spec.map (S.presheaf.map (homOfLE hVU).op)) := by
    have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
    have : IsOpenImmersion V.2.fromSpec := V.2.isOpenImmersion_fromSpec
    have hcomp : Spec.map (S.presheaf.map (homOfLE hVU).op) ≫ U.2.fromSpec = V.2.fromSpec :=
      U.2.map_fromSpec V.2 (homOfLE hVU).op
    exact @IsOpenImmersion.of_comp _ _ _ (Spec.map (S.presheaf.map (homOfLE hVU).op))
      U.2.fromSpec _ (by rw [hcomp]; infer_instance)
  exact MorphismProperty.of_isPullback (isPullback_affineBaseChangeLift A hVU).flip ‹_›

lemma isAffineHom_affineBaseChangeLift {S : Scheme.{0}} (A : AbelianScheme S)
    {U V : S.affineOpens} (hVU : V.1 ≤ U.1) : IsAffineHom (affineBaseChangeLift A hVU) :=
  MorphismProperty.of_isPullback (isPullback_affineBaseChangeLift A hVU).flip inferInstance

lemma preimage_fst_preimage_eq_top {S : Scheme.{0}} (A : AbelianScheme S)
    (U : S.affineOpens) :
    (pullback.fst A.toOver.hom U.2.fromSpec) ⁻¹ᵁ (A.toOver.hom ⁻¹ᵁ U.1) = ⊤ := by
  rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]
  have h1 : U.2.fromSpec ⁻¹ᵁ U.1 = ⊤ := U.2.fromSpec_preimage_self
  rw [h1, Scheme.Hom.preimage_top]

lemma cohomologyMap_comp_apply {X : Scheme.{0}} {M N P : X.Modules}
    (f : M ⟶ N) (g : N ⟶ P) (n : ℕ) (x : Cohomology M n) :
    cohomologyMap (f ≫ g) n x = cohomologyMap g n (cohomologyMap f n x) := by
  have h := ConcreteCategory.congr_hom ((Scheme.Modules.cohomologyFunctor X n).map_comp f g) x
  rw [Scheme.Modules.cohomologyFunctor_map, Scheme.Modules.cohomologyFunctor_map,
    Scheme.Modules.cohomologyFunctor_map] at h
  exact h

private lemma sheafH_map_bijective_of_isIso {X : Scheme.{0}}
    {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}} (α : F ⟶ G) [IsIso α] (n : ℕ) :
    Function.Bijective (CategoryTheory.Sheaf.H.map α n) := by
  refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ⟨CategoryTheory.Sheaf.H.map (inv α) n y, ?_⟩⟩
  · have h1 := congrArg (CategoryTheory.Sheaf.H.map (inv α) n) h
    rw [← CategoryTheory.Sheaf.H.map_comp_apply, ← CategoryTheory.Sheaf.H.map_comp_apply,
      IsIso.hom_inv_id, CategoryTheory.Sheaf.H.map_id_apply,
      CategoryTheory.Sheaf.H.map_id_apply] at h1
    exact h1
  · rw [← CategoryTheory.Sheaf.H.map_comp_apply, IsIso.inv_hom_id,
      CategoryTheory.Sheaf.H.map_id_apply]

private lemma isIso_toSheafPullbackComparison_id {X : Scheme.{0}} (M : X.Modules) :
    IsIso ((Scheme.Hom.toSheafPullbackComparison (𝟙 X)).app M) := by
  let J := Opens.grothendieckTopology X
  let idX : X ⟶ X := 𝟙 X
  let eu : Opens.map idX.base ≅ 𝟭 (Opens ↥X) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp; rfl)
  let adj₁ := Scheme.Modules.pullbackPushforwardAdjunction idX
  let adj₂ := (Opens.map idX.base).sheafAdjunctionContinuous AddCommGrpCat.{0} J J
  have hu := Scheme.Hom.toSheafPullbackComparison_unit idX M
  have h1 : IsIso ((Scheme.Modules.toSheaf X).map
      ((Scheme.Modules.pullbackPushforwardAdjunction idX).unit.app M)) := by
    have hc := CategoryTheory.unit_conjugateEquiv .id adj₁ (Scheme.Modules.pullbackId X).hom M
    rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at hc
    have hcomp : IsIso (adj₁.unit.app M ≫ (Scheme.Modules.pushforward idX).map
        ((Scheme.Modules.pullbackId X).hom.app M)) := by
      rw [← hc]; infer_instance
    have : IsIso (adj₁.unit.app M) := IsIso.of_isIso_comp_right (adj₁.unit.app M)
      ((Scheme.Modules.pushforward idX).map ((Scheme.Modules.pullbackId X).hom.app M))
    infer_instance
  have h2 : IsIso (adj₂.unit.app ((Scheme.Modules.toSheaf X).obj M)) := by
    have hc := CategoryTheory.unit_conjugateEquiv .id adj₂
      (Functor.sheafPullbackId' eu AddCommGrpCat.{0} J).hom ((Scheme.Modules.toSheaf X).obj M)
    rw [Functor.conjugateEquiv_sheafPullbackId'_hom] at hc
    have hcomp : IsIso (adj₂.unit.app ((Scheme.Modules.toSheaf X).obj M) ≫
        ((Opens.map idX.base).sheafPushforwardContinuous AddCommGrpCat.{0} J J).map
          ((Functor.sheafPullbackId' eu AddCommGrpCat.{0} J).hom.app _)) := by
      rw [← hc]; infer_instance
    exact IsIso.of_isIso_comp_right (adj₂.unit.app ((Scheme.Modules.toSheaf X).obj M))
      (((Opens.map idX.base).sheafPushforwardContinuous AddCommGrpCat.{0} J J).map
        ((Functor.sheafPullbackId' eu AddCommGrpCat.{0} J).hom.app ((Scheme.Modules.toSheaf X).obj M)))
  rw [hu] at h1
  have hpf : IsIso (((Opens.map idX.base).sheafPushforwardContinuous AddCommGrpCat.{0} J J).map
      ((Scheme.Hom.toSheafPullbackComparison idX).app M)) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _
      (((Opens.map idX.base).sheafAdjunctionContinuous AddCommGrpCat.{0} J J).unit.app
        ((Scheme.Modules.toSheaf X).obj M))
      (((Opens.map idX.base).sheafPushforwardContinuous AddCommGrpCat.{0} J J).map
        ((Scheme.Hom.toSheafPullbackComparison idX).app M)) h2 h1
  let ePF := Functor.sheafPushforwardContinuousId' eu AddCommGrpCat.{0} J
  have hnat := ePF.inv.naturality ((Scheme.Hom.toSheafPullbackComparison idX).app M)
  have heq : (Scheme.Hom.toSheafPullbackComparison idX).app M =
      ePF.inv.app
          (((Opens.map idX.base).sheafPullback AddCommGrpCat.{0} J J).obj
            ((Scheme.Modules.toSheaf X).obj M)) ≫
        ((Opens.map idX.base).sheafPushforwardContinuous AddCommGrpCat.{0} J J).map
          ((Scheme.Hom.toSheafPullbackComparison idX).app M) ≫
        ePF.hom.app ((Scheme.Modules.toSheaf X).obj ((Scheme.Modules.pullback idX).obj M)) := by
    change _ = ePF.inv.app _ ≫ _ ≫ ePF.hom.app _
    rw [← reassoc_of% hnat, ePF.inv_hom_id_app]
    dsimp only [Functor.id_obj]
    rw [Category.comp_id]
  rw [heq]; infer_instance

private lemma cohomologyPullback_eq {X Y : Scheme.{0}} (g : Y ⟶ X) (M : X.Modules) (n : ℕ)
    (z : Cohomology M n) :
    g.cohomologyPullback M n z =
      CategoryTheory.Sheaf.H.map ((Scheme.Hom.toSheafPullbackComparison g).app M) n
        (g.base.cohomologyPullback ((Scheme.Modules.toSheaf X).obj M) n z) := by
  let x := (cohomologyOnTopIso M n).inv z
  have hx : (cohomologyOnTopIso M n).hom x = z := Iso.inv_hom_id_apply _ _
  let F := (Scheme.Modules.toSheaf X).obj M
  let pb := (Opens.map g.base).sheafPullback AddCommGrpCat.{0}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
  let c := (Opens.map g.base).freeYonedaSheafToSheafPullback
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)
  let y : CategoryTheory.Sheaf.H'.{0} (pb.obj F) n ⊤ :=
    CategoryTheory.Sheaf.H'.pullback pb c F n (U := ⊤) (V := ⊤) (𝟙 _) x
  have h1 := g.cohomologyOnTopIso_hom_cohomologyOnPullback M n x
  rw [hx, g.cohomologyOnPullback_apply] at h1
  have h2 := ConcreteCategory.congr_hom
    ((CategoryTheory.Sheaf.cohomologyPresheafEvaluationIsoFunctorH
      (Opens.grothendieckTopology Y) n isTerminalTop).hom.naturality
        ((Scheme.Hom.toSheafPullbackComparison g).app M)) y
  have h3 := g.base.cohomologyPresheafObjIsoH_hom_pullback F n x
  refine h1.symm.trans (h2.trans ?_)
  exact congrArg (CategoryTheory.Sheaf.H.map ((Scheme.Hom.toSheafPullbackComparison g).app M) n)
    (h3.trans (congrArg (g.base.cohomologyPullback F n) (by exact hx)))

lemma bijective_cohomologyPullback_id (X : Scheme.{0}) (M : X.Modules) (n : ℕ) :
    Function.Bijective (Scheme.Hom.cohomologyPullback (𝟙 X) M n) := by
  let J := Opens.grothendieckTopology X
  let idX : X ⟶ X := 𝟙 X
  let eu : Opens.map idX.base ≅ 𝟭 (Opens ↥X) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp; rfl)
  let ePB := Functor.sheafPullbackId' eu AddCommGrpCat.{0} J
  let c := ((Opens.map idX.base).sheafPullbackConstantSheafIso AddCommGrpCat.{0} J J
    (AddCommGrpCat.of (ULift.{0} ℤ))).inv
  have hcmp : IsIso ((Scheme.Hom.toSheafPullbackComparison idX).app M) :=
    isIso_toSheafPullbackComparison_id M
  have hc_id : c ≫ ePB.hom.app ((constantSheaf J AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ))) =
      𝟙 _ := by
    let adjC := constantSheafAdj J AddCommGrpCat.{0} isTerminalTop
    apply (adjC.homEquiv _ _).injective
    have hL : adjC.homEquiv _ _
        (c ≫ ePB.hom.app ((constantSheaf J AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ)))) =
        (adjC.homEquiv _ _ c) ≫ (ePB.hom.app _).hom.app (op ⊤) := by
      rw [constantSheafAdj_homEquiv_apply, constantSheafAdj_homEquiv_apply,
        Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
      simp [Category.assoc]
    have hc1 := TopCat.Hom.constantSheafAdj_homEquiv_sheafPullbackConstantSheafIso_inv
      idX.base (𝟙 ((constantSheaf J AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ))))
    erw [CategoryTheory.Functor.map_id, Category.comp_id] at hc1
    let Z := (constantSheaf J AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ))
    have hconj := CategoryTheory.unit_conjugateEquiv .id
      ((Opens.map idX.base).sheafAdjunctionContinuous AddCommGrpCat.{0} J J) ePB.hom Z
    rw [Functor.conjugateEquiv_sheafPullbackId'_hom] at hconj
    have htop : ((Functor.sheafPushforwardContinuousId' eu AddCommGrpCat.{0} J).inv.app Z).hom.app
        (op ⊤) = 𝟙 _ := by
      rw [Functor.sheafPushforwardContinuousId'_inv_app_hom_app]
      dsimp only [eu, NatIso.ofComponents_hom_app, Iso.refl_hom]
      erw [op_id, CategoryTheory.Functor.map_id]
      rfl
    have hconj_app : (((Opens.map idX.base).sheafAdjunctionContinuous AddCommGrpCat.{0} J J).unit.app
          Z).hom.app (op ⊤) ≫
        (ePB.hom.app Z).hom.app (op ⊤) = 𝟙 (Z.obj.obj (op ⊤)) := by
      have hc := congrArg (fun f ↦ f.hom.app (op ⊤)) hconj
      dsimp only [Adjunction.id, NatTrans.id_app, Functor.id_obj, Category.id_comp] at hc
      exact (hc.symm.trans htop)
    rw [hL, hc1]
    erw [Category.assoc]
    exact (congrArg ((adjC.homEquiv _ _ (𝟙 Z)) ≫ ·) hconj_app).trans (Category.comp_id _)
  have hid_fun : ∀ x, CategoryTheory.Sheaf.H.map (ePB.hom.app ((Scheme.Modules.toSheaf X).obj M)) n
        (idX.base.cohomologyPullback ((Scheme.Modules.toSheaf X).obj M) n x) = x := fun x ↦ by
    rw [TopCat.Hom.cohomologyPullback_apply, ← CategoryTheory.Sheaf.H.pullback_apply]
    have h1 := CategoryTheory.Sheaf.H.map_app_pullback
      ((Opens.map idX.base).sheafPullback AddCommGrpCat.{0} J J) c (ePB.hom)
      (G := (Scheme.Modules.toSheaf X).obj M) x
    rw [hc_id, CategoryTheory.Sheaf.H.pullback_id_apply] at h1
    exact h1
  have hbij_map := sheafH_map_bijective_of_isIso (ePB.hom.app ((Scheme.Modules.toSheaf X).obj M)) n
  have hbij_comp : Function.Bijective ((CategoryTheory.Sheaf.H.map
      (ePB.hom.app ((Scheme.Modules.toSheaf X).obj M)) n) ∘
        (idX.base.cohomologyPullback ((Scheme.Modules.toSheaf X).obj M) n)) := by
    change Function.Bijective (fun x ↦
      CategoryTheory.Sheaf.H.map (ePB.hom.app ((Scheme.Modules.toSheaf X).obj M)) n
        (idX.base.cohomologyPullback ((Scheme.Modules.toSheaf X).obj M) n x))
    simp_rw [hid_fun]
    exact Function.bijective_id
  have hbij_base : Function.Bijective
      (idX.base.cohomologyPullback ((Scheme.Modules.toSheaf X).obj M) n) :=
    ⟨fun x₁ x₂ h ↦ hbij_comp.1
        (congrArg (CategoryTheory.Sheaf.H.map (ePB.hom.app ((Scheme.Modules.toSheaf X).obj M)) n) h),
      fun y ↦ let ⟨x, hx⟩ := hbij_comp.2 (CategoryTheory.Sheaf.H.map _ n y); ⟨x, hbij_map.1 hx⟩⟩
  have hbij_cmp := sheafH_map_bijective_of_isIso ((Scheme.Hom.toSheafPullbackComparison idX).app M) n
  have hfun : (⇑(Scheme.Hom.cohomologyPullback (𝟙 X) M n) : _ → _) =
      ⇑(CategoryTheory.Sheaf.H.map ((Scheme.Hom.toSheafPullbackComparison idX).app M) n) ∘
        ⇑(idX.base.cohomologyPullback ((Scheme.Modules.toSheaf X).obj M) n) :=
    funext fun z ↦ cohomologyPullback_eq idX M n z
  rw [hfun]
  exact hbij_cmp.comp hbij_base

private lemma cohomologyPullback_comp_factor {X Y Z : Scheme.{0}} (a : Z ⟶ Y) (b : Y ⟶ X)
    (M : X.Modules) (n : ℕ) (x : Cohomology M n) :
    cohomologyMap ((Scheme.Modules.pullbackComp a b).hom.app M) n
        (a.cohomologyPullback ((Scheme.Modules.pullback b).obj M) n (b.cohomologyPullback M n x)) =
      (a ≫ b).cohomologyPullback M n x := by
  let x₀ := (cohomologyOnTopIso M n).inv x
  have hx : (cohomologyOnTopIso M n).hom x₀ = x := Iso.inv_hom_id_apply _ _
  have hb := b.cohomologyOnTopIso_hom_cohomologyOnPullback M n x₀
  rw [hx] at hb
  have hab := (a ≫ b).cohomologyOnTopIso_hom_cohomologyOnPullback M n x₀
  rw [hx] at hab
  have ha := a.cohomologyOnTopIso_hom_cohomologyOnPullback ((Scheme.Modules.pullback b).obj M) n
    (b.cohomologyOnPullback M n ⊤ x₀)
  rw [hb] at ha
  have hm := Scheme.Modules.cohomologyOnTopIso_hom_cohomologyOnMap
    ((Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback b).obj M))
    ((Scheme.Modules.pullbackComp a b).hom.app M) n
    (a.cohomologyOnPullback ((Scheme.Modules.pullback b).obj M) n (b ⁻¹ᵁ ⊤)
      (b.cohomologyOnPullback M n ⊤ x₀))
  rw [Scheme.Modules.cohomologyFunctor_map] at hm
  erw [ha] at hm
  have hc := ConcreteCategory.congr_hom (Scheme.Hom.cohomologyOnPullback_comp a b M n ⊤) x₀
  exact hm.symm.trans ((congrArg (cohomologyOnTopIso _ n).hom hc.symm).trans hab)

private lemma cohomologyMap_bijective_of_isIso {X : Scheme.{0}} {M N : X.Modules}
    (e : M ≅ N) (n : ℕ) : Function.Bijective (cohomologyMap e.hom n) := by
  have hfun : (cohomologyMap e.hom n : _ → _) = (cohomologyFunctor X n).map e.hom := by
    ext z; rw [Scheme.Modules.cohomologyFunctor_map]; rfl
  rw [hfun]
  exact ConcreteCategory.bijective_of_isIso ((cohomologyFunctor X n).mapIso e).hom

private lemma cohomologyPullback_congr_factor {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g)
    (M : Y.Modules) (n : ℕ) (x : Cohomology M n) :
    cohomologyMap ((Scheme.Modules.pullbackCongr h).hom.app M) n (f.cohomologyPullback M n x) =
      g.cohomologyPullback M n x := by
  subst h
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app]
  have hid : ∀ z, cohomologyMap (𝟙 ((Scheme.Modules.pullback f).obj M)) n z = z := fun z ↦ by
    have h1 := ConcreteCategory.congr_hom
      ((Scheme.Modules.cohomologyFunctor X n).map_id ((Scheme.Modules.pullback f).obj M)) z
    rw [Scheme.Modules.cohomologyFunctor_map] at h1
    exact h1
  exact hid _

private lemma injective_cohomologyPullback_of_isIso {X Y : Scheme.{0}} (g : X ⟶ Y) [IsIso g]
    (M : Y.Modules) (n : ℕ) : Function.Injective (g.cohomologyPullback M n) := by
  have hcomp : ∀ x, cohomologyMap ((Scheme.Modules.pullbackComp (inv g) g).hom.app M ≫
        (Scheme.Modules.pullbackCongr (IsIso.inv_hom_id g)).hom.app M) n
        ((inv g).cohomologyPullback _ n (g.cohomologyPullback M n x)) =
      Scheme.Hom.cohomologyPullback (𝟙 Y) M n x := fun x ↦ by
    rw [cohomologyMap_comp_apply, cohomologyPullback_comp_factor, cohomologyPullback_congr_factor]
  intro x₁ x₂ hx
  have h1 := (hcomp x₁).symm.trans ((congrArg (fun z ↦ cohomologyMap _ n
    ((inv g).cohomologyPullback _ n z)) hx).trans (hcomp x₂))
  exact (bijective_cohomologyPullback_id Y M n).1 h1

lemma bijective_cohomologyPullback_of_isIso {X Y : Scheme.{0}} (g : X ⟶ Y) [IsIso g]
    (M : Y.Modules) (n : ℕ) : Function.Bijective (g.cohomologyPullback M n) := by
  refine ⟨injective_cohomologyPullback_of_isIso g M n, fun y ↦ ?_⟩
  let N := (Scheme.Modules.pullback g).obj M
  let e_inv : (Scheme.Modules.pullback (inv g)).obj N ≅ M :=
    (Scheme.Modules.pullbackComp (inv g) g).app M ≪≫
      (Scheme.Modules.pullbackCongr (IsIso.inv_hom_id g)).app M ≪≫
      (Scheme.Modules.pullbackId Y).app M
  let α₂ : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback (inv g)).obj N) ≅
      (Scheme.Modules.pullback (𝟙 X)).obj N :=
    (Scheme.Modules.pullbackComp g (inv g)).app N ≪≫
      (Scheme.Modules.pullbackCongr (IsIso.hom_inv_id g)).app N
  have hα₂_inj : Function.Injective (cohomologyMap α₂.hom n) :=
    (cohomologyMap_bijective_of_isIso α₂ n).1
  let u := cohomologyMap ((Scheme.Modules.pullback g).map e_inv.inv) n y
  obtain ⟨z₀, hz₀⟩ := (bijective_cohomologyPullback_id X N n).2 (cohomologyMap α₂.hom n u)
  have hu : g.cohomologyPullback ((Scheme.Modules.pullback (inv g)).obj N) n
      ((inv g).cohomologyPullback N n z₀) = u := by
    apply hα₂_inj
    refine Eq.trans ?_ hz₀
    change cohomologyMap ((Scheme.Modules.pullbackComp g (inv g)).hom.app N ≫
        (Scheme.Modules.pullbackCongr (IsIso.hom_inv_id g)).hom.app N) n _ = _
    rw [cohomologyMap_comp_apply, cohomologyPullback_comp_factor, cohomologyPullback_congr_factor]
  refine ⟨cohomologyMap e_inv.hom n ((inv g).cohomologyPullback N n z₀), ?_⟩
  rw [g.cohomologyPullback_cohomologyMap e_inv.hom n, hu]
  dsimp only [u]
  rw [← cohomologyMap_comp_apply, ← CategoryTheory.Functor.map_comp, e_inv.inv_hom_id,
    CategoryTheory.Functor.map_id]
  have hid := ConcreteCategory.congr_hom ((Scheme.Modules.cohomologyFunctor X n).map_id N) y
  rw [Scheme.Modules.cohomologyFunctor_map] at hid
  exact hid

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
