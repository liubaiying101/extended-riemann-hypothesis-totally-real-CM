module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.CuspSkyscraperProd
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.LocalRetractCompletion
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.Topology.Sheaves.ClosedEmbedding
import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.FormalCuspChartTransfer
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Completed Stalks of Single-Cusp Skyscraper Factors at Closed & Generic Points (`CuspMap`)

Uniformly identifies the `𝔪_y`-adic completion of the stalk of
`(pushforward sec).obj (tilde (ModuleCat.of O O))` at ANY point `y ∈ Set.range sec.base`
(both closed char `p` and generic char `0`) with `cuspPointRing O s y`:
1. `secStalkEvalRingHom` & `secCompletedEval`: completed stalk evaluation `𝒪_{Y, y}^ →+* cuspPointRing O s y`.
2. `cuspFactorCompletedStalkEquiv`: identifies the completed stalk of `(pushforward sec)_* (O~)`
   at `y ∈ Set.range sec.base` with `cuspPointRing O s y`, intertwining both `a • _` (`secCompletedEval`)
   and `O`-scalar multiplication (`cuspFactorSmul`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Limits
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open scoped Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap

section SingleCuspFactorStalk

theorem sec_apply_s_eq {O : Type} [CommRing O] {Y : Scheme.{0}} (s : Y ⟶ Spec (.of O))
    {sec : Spec (.of O) ⟶ Y} (hsec_over : sec ≫ s = 𝟙 (Spec (.of O)))
    {y : Y} (hy : y ∈ Set.range sec.base) : sec (s y) = y := by
  obtain ⟨x, rfl⟩ := hy
  have hx : s (sec x) = x := by change (sec ≫ s) x = x; rw [hsec_over]; rfl
  rw [hx]

private lemma stalkMap_eq_id {X : Scheme.{0}} {f : X ⟶ X} (hf : f = 𝟙 X) (x : X) (hpt : f x = x) :
    f.stalkMap x = eqToHom (congrArg X.presheaf.stalk hpt) := by
  subst hf; exact Scheme.Hom.stalkMap_id X x

private lemma stalkMap_congr_pt {X Y : Scheme.{0}} (f : X ⟶ Y) {x₁ x₂ : X} (hx : x₁ = x₂) :
    f.stalkMap x₁ =
      eqToHom (congrArg Y.presheaf.stalk (congrArg f hx)) ≫ f.stalkMap x₂ ≫
        eqToHom (congrArg X.presheaf.stalk hx.symm) := by
  subst hx; simp

theorem germ_eqToHom_presheaf {X : Scheme.{0}} (M : X.Modules) {W : X.Opens}
    {x₁ x₂ : X} (hx : x₁ = x₂) (hx₁ : x₁ ∈ W) (b : Γ(M, W)) :
    (eqToHom (congrArg M.presheaf.stalk hx)) (M.presheaf.germ W x₁ hx₁ b) =
      M.presheaf.germ W x₂ (hx ▸ hx₁) b := by
  subst hx; rfl

/-- Multiplication-by-a-global-section endomorphism on an `𝒪_X`-module `M`. -/
def lsmulSheaf {X : Scheme.{0}} (a : Γ(X, ⊤)) (M : X.Modules) : M ⟶ M where
  val :=
    { app := fun U ↦
        let aU : X.ringCatSheaf.obj.obj U := X.presheaf.map U.unop.leTop.op a
        ModuleCat.ofHom
          { toFun := fun m ↦ aU • m
            map_add' := fun _ _ ↦ smul_add _ _ _
            map_smul' := fun r m ↦ by
              simp only [RingHom.id_apply]
              have hcomm : aU * r = r * aU := @mul_comm Γ(X, U.unop) _ aU r
              change aU • (r • m) = r • (aU • m); rw [← mul_smul, ← mul_smul, hcomm] }
      naturality := fun {U V} i ↦ by
        ext m
        have hsm := (M.val.map i).hom.map_smul
          (X.presheaf.map U.unop.leTop.op a : X.ringCatSheaf.obj.obj U) m
        change (X.presheaf.map V.unop.leTop.op a : X.ringCatSheaf.obj.obj V) • (M.val.map i m) =
          M.val.map i ((X.presheaf.map U.unop.leTop.op a : X.ringCatSheaf.obj.obj U) • m)
        rw [hsm]
        change (X.presheaf.map V.unop.leTop.op a : X.ringCatSheaf.obj.obj V) • (M.val.map i m) =
          (X.presheaf.map i (X.presheaf.map U.unop.leTop.op a) : X.ringCatSheaf.obj.obj V) •
            (M.val.map i m)
        congr 1; exact ConcreteCategory.congr_hom (X.presheaf.map_comp U.unop.leTop.op i) a }

private lemma tilde_map_lsmul_eq_lsmulSheaf {O : Type} [CommRing O] (r₀ : O) :
    tilde.map (R := .of O) (ModuleCat.ofHom (LinearMap.lsmul O O r₀)) =
      lsmulSheaf ((Scheme.ΓSpecIso (.of O)).inv r₀) (tilde (R := .of O) (ModuleCat.of O O)) := by
  refine tilde_hom_ext fun x ↦ ?_
  have hL := tilde_map_val_app_toOpen (R := .of O) (ModuleCat.ofHom (LinearMap.lsmul O O r₀)) ⊤ x
  change ((tilde.map (R := .of O) (ModuleCat.ofHom (LinearMap.lsmul O O r₀))).val.app (.op ⊤))
      (tilde.toOpen (R := .of O) (ModuleCat.of O O) ⊤ x) = _
  rw [hL]
  let a : Γ(Spec (.of O), ⊤) := (Scheme.ΓSpecIso (.of O)).inv r₀
  let m0 : (tilde (R := .of O) (ModuleCat.of O O)).val.obj (.op ⊤) :=
    tilde.toOpen (R := .of O) (ModuleCat.of O O) ⊤ x
  change tilde.toOpen (R := .of O) (ModuleCat.of O O) ⊤ (r₀ • x) =
    ((Spec (.of O)).presheaf.map (⊤ : (Spec (.of O)).Opens).leTop.op a :
      (Spec (.of O)).ringCatSheaf.obj.obj (.op ⊤)) • m0
  exact (tilde.toOpen (R := .of O) (ModuleCat.of O O) ⊤).hom.map_smul r₀ x

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] {Y : Scheme.{0}} (s : Y ⟶ Spec (.of O))

/-- Local stalk ring homomorphism `𝒪_{Y, y} →+* cuspPointRing O s y` induced by
`sec : Spec O ⟶ Y` at `y ∈ Set.range sec.base`. -/
def secStalkEvalRingHom (sec : Spec (.of O) ⟶ Y) (hsec_over : sec ≫ s = 𝟙 (Spec (.of O)))
    {y : Y} (hy : y ∈ Set.range sec.base) : Y.presheaf.stalk y →+* cuspPointRing O s y :=
  let e_eq : Y.presheaf.stalk y ⟶ Y.presheaf.stalk (sec (s y)) :=
    eqToHom (congrArg Y.presheaf.stalk (sec_apply_s_eq s hsec_over hy).symm)
  (StructureSheaf.stalkIso O (cuspPointPrime O s y)).symm.toRingEquiv.toRingHom.comp
    ((e_eq ≫ sec.stalkMap (s y)).hom)

instance instIsLocalHomSecStalkEvalRingHom (sec : Spec (.of O) ⟶ Y)
    (hsec_over : sec ≫ s = 𝟙 (Spec (.of O))) {y : Y} (hy : y ∈ Set.range sec.base) :
    IsLocalHom (secStalkEvalRingHom s sec hsec_over hy) := by
  dsimp only [secStalkEvalRingHom]
  have h1 : IsLocalHom (eqToHom (congrArg Y.presheaf.stalk (sec_apply_s_eq s hsec_over hy).symm)).hom :=
    isLocalHom_stalk_eqToHom (sec_apply_s_eq s hsec_over hy).symm
  have h2 : IsLocalHom (sec.stalkMap (s y)).hom := inferInstance
  have h12 : IsLocalHom ((eqToHom (congrArg Y.presheaf.stalk (sec_apply_s_eq s hsec_over hy).symm) ≫
      sec.stalkMap (s y)).hom) := @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ h2 h1
  have h3 : IsLocalHom (StructureSheaf.stalkIso O (cuspPointPrime O s y)).symm.toRingEquiv.toRingHom :=
    ⟨fun a ha ↦ by
      have h := ha.map (StructureSheaf.stalkIso O (cuspPointPrime O s y)).toRingEquiv.toRingHom
      change IsUnit ((StructureSheaf.stalkIso O (cuspPointPrime O s y))
        ((StructureSheaf.stalkIso O (cuspPointPrime O s y)).symm a)) at h
      rwa [AlgEquiv.apply_symm_apply] at h⟩
  exact @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ h3 h12

/-- Local section ring homomorphism `cuspPointRing O s y →+* 𝒪_{Y, y}` induced by `s : Y ⟶ Spec O`. -/
def baseStalkSectionRingHom (y : Y) : cuspPointRing O s y →+* Y.presheaf.stalk y :=
  (s.stalkMap y).hom.comp (StructureSheaf.stalkIso O (cuspPointPrime O s y)).toRingEquiv.toRingHom

instance instIsLocalHomBaseStalkSectionRingHom (y : Y) :
    IsLocalHom (baseStalkSectionRingHom s y) := by
  have h1 : IsLocalHom (StructureSheaf.stalkIso O (cuspPointPrime O s y)).toRingEquiv.toRingHom :=
    ⟨fun a ha ↦ by
      have h := ha.map (StructureSheaf.stalkIso O (cuspPointPrime O s y)).symm.toRingEquiv.toRingHom
      change IsUnit ((StructureSheaf.stalkIso O (cuspPointPrime O s y)).symm
        ((StructureSheaf.stalkIso O (cuspPointPrime O s y)) a)) at h
      rwa [AlgEquiv.symm_apply_apply] at h⟩
  exact @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ inferInstance h1

omit [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] in
theorem secStalkEvalRingHom_comp_baseStalkSection (sec : Spec (.of O) ⟶ Y)
    (hsec_over : sec ≫ s = 𝟙 (Spec (.of O))) {y : Y} (hy : y ∈ Set.range sec.base) :
    (secStalkEvalRingHom s sec hsec_over hy).comp (baseStalkSectionRingHom s y) = RingHom.id _ := by
  have hxy := sec_apply_s_eq s hsec_over hy
  have hst : s.stalkMap y ≫ eqToHom (congrArg Y.presheaf.stalk hxy.symm) ≫ sec.stalkMap (s y) =
      𝟙 ((Spec (.of O)).presheaf.stalk (s y)) := by
    have hc := Scheme.Hom.stalkMap_comp sec s (s y)
    have hpt : s (sec (s y)) = s y := congrArg s hxy
    rw [stalkMap_eq_id hsec_over (s y) hpt, stalkMap_congr_pt s hxy] at hc
    have hcancel := congrArg (eqToHom (congrArg (Spec (.of O)).presheaf.stalk hpt).symm ≫ ·) hc.symm
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hcancel
    have htr : ∀ {A B : CommRingCat} (p₁ : A = B) (p₂ : B = A),
        eqToHom p₁ ≫ eqToHom p₂ = 𝟙 A := fun p₁ p₂ ↦ by subst p₁; simp
    exact hcancel.trans (htr _ _)
  ext t
  change (StructureSheaf.stalkIso O (cuspPointPrime O s y)).symm
      ((s.stalkMap y ≫ eqToHom (congrArg Y.presheaf.stalk hxy.symm) ≫ sec.stalkMap (s y))
        ((StructureSheaf.stalkIso O (cuspPointPrime O s y)) t)) = t
  rw [hst]; exact (StructureSheaf.stalkIso O (cuspPointPrime O s y)).symm_apply_apply t

/-- Completed stalk evaluation `AdicCompletion (maximalIdeal 𝒪_{Y, y}) 𝒪_{Y, y} →+* cuspPointRing O s y`
along a section `sec : Spec O ⟶ Y` passing through `y`. -/
def secCompletedEval (sec : Spec (.of O) ⟶ Y) (hsec_over : sec ≫ s = 𝟙 (Spec (.of O)))
    {y : Y} (hy : y ∈ Set.range sec.base) :
    AdicCompletion (maximalIdeal (Y.presheaf.stalk y)) (Y.presheaf.stalk y) →+*
      cuspPointRing O s y :=
  haveI : IsAdicComplete (maximalIdeal (cuspPointRing O s y)) (cuspPointRing O s y) :=
    isAdicComplete_maximalIdeal_localizationAtPrime (cuspPointPrime O s y)
  completedRetractRingHom (secStalkEvalRingHom s sec hsec_over hy)

/-- `𝒪_{Y, y}`-linear identification of the stalk of `(pushforward sec)_* (O~)` at `y ∈ range sec`
with `cuspPointRing O s y`. -/
def cuspFactorStalkEquiv [IsProper s] (sec : Spec (.of O) ⟶ Y)
    (hsec_over : sec ≫ s = 𝟙 (Spec (.of O))) {y : Y} (hy : y ∈ Set.range sec.base) :
    letI : Module (Y.presheaf.stalk y) (cuspPointRing O s y) :=
      Module.compHom (cuspPointRing O s y) (secStalkEvalRingHom s sec hsec_over hy)
    (((pushforward sec).obj (tilde (R := .of O) (ModuleCat.of O O))).presheaf.stalk y) ≃ₗ[
      Y.presheaf.stalk y] cuspPointRing O s y := by
  let _ : Module (Y.presheaf.stalk y) (cuspPointRing O s y) :=
    Module.compHom (cuspPointRing O s y) (secStalkEvalRingHom s sec hsec_over hy)
  have hind : Topology.IsInducing sec.base :=
    (isClosedImmersion_sec sec hsec_over).isClosedEmbedding.isEmbedding.isInducing
  have hxy : sec (s y) = y := sec_apply_s_eq s hsec_over hy
  let M : Y.Modules := (pushforward sec).obj (tilde (R := .of O) (ModuleCat.of O O))
  let e1 : M.presheaf.stalk y ≅ M.presheaf.stalk (sec (s y)) :=
    eqToIso (congrArg M.presheaf.stalk hxy.symm)
  let e2 : M.presheaf.stalk (sec (s y)) ≅
      (tilde (R := .of O) (ModuleCat.of O O)).presheaf.stalk (s y) :=
    @asIso _ _ _ _
      (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} sec.base
        (tilde (R := .of O) (ModuleCat.of O O)).presheaf (s y))
      (TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat.{0} hind
        (tilde (R := .of O) (ModuleCat.of O O)).presheaf (s y))
  let F_ab : CommRingCat.{0} ⥤ AddCommGrpCat.{0} :=
    forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat
  let e3 : (tilde (R := .of O) (ModuleCat.of O O)).presheaf.stalk (s y) ≅
      F_ab.obj ((Spec (.of O)).presheaf.stalk (s y)) :=
    Limits.colimit.isoColimitCocone ⟨_, Limits.isColimitOfPreserves F_ab
      (Limits.colimit.isColimit
        ((TopologicalSpace.OpenNhds.inclusion (s y)).op ⋙ (Spec (.of O)).presheaf))⟩
  let eAdd : M.presheaf.stalk y ≃+ cuspPointRing O s y :=
    ((e1 ≪≫ e2 ≪≫ e3).addCommGroupIsoToAddEquiv).trans
      (StructureSheaf.stalkIso O (cuspPointPrime O s y)).symm.toRingEquiv.toAddEquiv
  have heAdd_germ (W : Y.Opens) (hyW : y ∈ W) (b : Γ(M, W)) :
      eAdd (M.presheaf.germ W y hyW b) =
        (StructureSheaf.stalkIso O (cuspPointPrime O s y)).symm
          ((Spec (.of O)).presheaf.germ (sec ⁻¹ᵁ W) (s y)
            (by change sec (s y) ∈ W; rwa [hxy]) b) := by
    have h1 : e1.hom (M.presheaf.germ W y hyW b) =
        M.presheaf.germ W (sec (s y)) (by rwa [hxy]) b := germ_eqToHom_presheaf M hxy.symm hyW b
    have h2 : e2.hom (M.presheaf.germ W (sec (s y)) (by rwa [hxy]) b) =
        (tilde (R := .of O) (ModuleCat.of O O)).presheaf.germ (sec ⁻¹ᵁ W) (s y)
          (by change sec (s y) ∈ W; rwa [hxy]) b := by
      change (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} sec.base
        (tilde (R := .of O) (ModuleCat.of O O)).presheaf (s y))
        (((TopCat.Presheaf.pushforward AddCommGrpCat.{0} sec.base).obj
          (tilde (R := .of O) (ModuleCat.of O O)).presheaf).germ W (sec (s y))
            (by change sec (s y) ∈ W; rwa [hxy]) b) = _
      exact TopCat.Presheaf.stalkPushforward_germ_apply AddCommGrpCat.{0} sec.base
        (tilde (R := .of O) (ModuleCat.of O O)).presheaf W (s y)
        (by change sec (s y) ∈ W; rwa [hxy]) b
    have h3 : e3.hom ((tilde (R := .of O) (ModuleCat.of O O)).presheaf.germ (sec ⁻¹ᵁ W) (s y)
          (by change sec (s y) ∈ W; rwa [hxy]) b) =
        (Spec (.of O)).presheaf.germ (sec ⁻¹ᵁ W) (s y)
          (by change sec (s y) ∈ W; rwa [hxy]) b :=
      ConcreteCategory.congr_hom (Limits.colimit.isoColimitCocone_ι_hom (C := AddCommGrpCat)
        ⟨_, Limits.isColimitOfPreserves F_ab (Limits.colimit.isColimit
          ((TopologicalSpace.OpenNhds.inclusion (s y)).op ⋙ (Spec (.of O)).presheaf))⟩
        (op ⟨sec ⁻¹ᵁ W, by change sec (s y) ∈ W; rwa [hxy]⟩)) b
    change (StructureSheaf.stalkIso O (cuspPointPrime O s y)).symm
      (e3.hom (e2.hom (e1.hom (M.presheaf.germ W y hyW b)))) = _
    rw [h1, h2, h3]
  refine eAdd.toLinearEquiv fun r m ↦ ?_
  obtain ⟨U, hyU, a, rfl⟩ := Y.presheaf.exists_germ_eq r
  obtain ⟨V, hyV, b, rfl⟩ := M.presheaf.exists_germ_eq m
  let W : Y.Opens := U ⊓ V
  have hyW : y ∈ W := ⟨hyU, hyV⟩
  rw [(Y.presheaf.germ_res_apply (homOfLE inf_le_left) y hyW a).symm,
    (M.presheaf.germ_res_apply (homOfLE inf_le_right) y hyW b).symm, ← M.germ_smul y W hyW]
  set a' : Γ(Y, W) := Y.presheaf.map (homOfLE inf_le_left).op a
  set b' : Γ(M, W) := M.presheaf.map (homOfLE inf_le_right).op b
  rw [heAdd_germ W hyW (a' • b'), heAdd_germ W hyW b']
  let b0 : Γ(Spec (.of O), sec ⁻¹ᵁ W) := b'
  have hsmW : (a' • b' : Γ(Spec (.of O), sec ⁻¹ᵁ W)) = sec.app W a' * b0 := rfl
  rw [hsmW, map_mul]
  let g1 : (structurePresheafInCommRingCat O).stalk (cuspPointPrime O s y) :=
    (Spec (.of O)).presheaf.germ (sec ⁻¹ᵁ W) (s y) (by change sec (s y) ∈ W; rwa [hxy]) (sec.app W a')
  let g2 : (structurePresheafInCommRingCat O).stalk (cuspPointPrime O s y) :=
    (Spec (.of O)).presheaf.germ (sec ⁻¹ᵁ W) (s y) (by change sec (s y) ∈ W; rwa [hxy]) b0
  change (StructureSheaf.stalkIso O (cuspPointPrime O s y)).symm (g1 * g2) =
    secStalkEvalRingHom s sec hsec_over hy (Y.presheaf.germ W y hyW a') *
      (StructureSheaf.stalkIso O (cuspPointPrime O s y)).symm g2
  rw [map_mul]; congr 1
  change (StructureSheaf.stalkIso O (cuspPointPrime O s y)).symm g1 =
    (StructureSheaf.stalkIso O (cuspPointPrime O s y)).symm
      (sec.stalkMap (s y) (eqToHom (congrArg Y.presheaf.stalk hxy.symm)
        (Y.presheaf.germ W y hyW a')))
  congr 1; dsimp only [g1]
  rw [← Scheme.Hom.germ_stalkMap_apply sec W (s y) (by rwa [hxy]) a']
  congr 1; exact (stalk_eqToHom_germ hxy.symm hyW a').symm

/-- Completed stalk identification for a single cusp factor at ANY boundary point `y ∈ range sec`
(both closed char `p` and generic char `0`). -/
def cuspFactorCompletedStalkEquiv [IsProper s] (sec : Spec (.of O) ⟶ Y)
    (hsec_over : sec ≫ s = 𝟙 (Spec (.of O))) {y : Y} (hy : y ∈ Set.range sec.base) :
    AdicCompletion (maximalIdeal (Y.presheaf.stalk y))
        (((pushforward sec).obj (tilde (R := .of O) (ModuleCat.of O O))).presheaf.stalk y) ≃+
      cuspPointRing O s y :=
  letI : Module (Y.presheaf.stalk y) (cuspPointRing O s y) :=
    Module.compHom (cuspPointRing O s y) (secStalkEvalRingHom s sec hsec_over hy)
  haveI : IsAdicComplete (maximalIdeal (cuspPointRing O s y)) (cuspPointRing O s y) :=
    isAdicComplete_maximalIdeal_localizationAtPrime (cuspPointPrime O s y)
  let e_lin := cuspFactorStalkEquiv s sec hsec_over hy
  let e_comp : AdicCompletion (maximalIdeal (Y.presheaf.stalk y))
        (((pushforward sec).obj (tilde (R := .of O) (ModuleCat.of O O))).presheaf.stalk y) ≃+
      AdicCompletion (maximalIdeal (Y.presheaf.stalk y)) (cuspPointRing O s y) :=
    { toFun := AdicCompletion.map (maximalIdeal (Y.presheaf.stalk y)) e_lin.toLinearMap
      invFun := AdicCompletion.map (maximalIdeal (Y.presheaf.stalk y)) e_lin.symm.toLinearMap
      left_inv := fun z ↦ by
        rw [AdicCompletion.map_comp_apply,
          show e_lin.symm.toLinearMap ∘ₗ e_lin.toLinearMap = LinearMap.id from
            LinearMap.ext e_lin.symm_apply_apply, AdicCompletion.map_id]; rfl
      right_inv := fun z ↦ by
        rw [AdicCompletion.map_comp_apply,
          show e_lin.toLinearMap ∘ₗ e_lin.symm.toLinearMap = LinearMap.id from
            LinearMap.ext e_lin.apply_symm_apply, AdicCompletion.map_id]; rfl
      map_add' := map_add _ }
  e_comp.trans (completedRetractEquiv (secStalkEvalRingHom s sec hsec_over hy)
    (baseStalkSectionRingHom s y) (secStalkEvalRingHom_comp_baseStalkSection s sec hsec_over hy))

theorem cuspFactorCompletedStalkEquiv_smul [IsProper s] (sec : Spec (.of O) ⟶ Y)
    (hsec_over : sec ≫ s = 𝟙 (Spec (.of O))) {y : Y} (hy : y ∈ Set.range sec.base)
    (a : AdicCompletion (maximalIdeal (Y.presheaf.stalk y)) (Y.presheaf.stalk y))
    (z : AdicCompletion (maximalIdeal (Y.presheaf.stalk y))
      (((pushforward sec).obj (tilde (R := .of O) (ModuleCat.of O O))).presheaf.stalk y)) :
    cuspFactorCompletedStalkEquiv s sec hsec_over hy (a • z) =
      secCompletedEval s sec hsec_over hy a * cuspFactorCompletedStalkEquiv s sec hsec_over hy z := by
  let _ : Module (Y.presheaf.stalk y) (cuspPointRing O s y) :=
    Module.compHom (cuspPointRing O s y) (secStalkEvalRingHom s sec hsec_over hy)
  have _ : IsAdicComplete (maximalIdeal (cuspPointRing O s y)) (cuspPointRing O s y) :=
    isAdicComplete_maximalIdeal_localizationAtPrime (cuspPointPrime O s y)
  dsimp only [cuspFactorCompletedStalkEquiv, AddEquiv.trans_apply, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [LinearMap.map_smul]
  exact completedRetractEquiv_smul (secStalkEvalRingHom s sec hsec_over hy)
    (baseStalkSectionRingHom s y) (secStalkEvalRingHom_comp_baseStalkSection s sec hsec_over hy) a _

theorem cuspFactorCompletedStalkEquiv_lsmul [IsProper s] (sec : Spec (.of O) ⟶ Y)
    (hsec_over : sec ≫ s = 𝟙 (Spec (.of O))) {y : Y} (hy : y ∈ Set.range sec.base) (r₀ : O)
    (z : AdicCompletion (maximalIdeal (Y.presheaf.stalk y))
      (((pushforward sec).obj (tilde (R := .of O) (ModuleCat.of O O))).presheaf.stalk y)) :
    cuspFactorCompletedStalkEquiv s sec hsec_over hy
        (AdicCompletion.map (maximalIdeal (Y.presheaf.stalk y))
          (((pushforward sec).map (tilde.map (R := .of O)
            (ModuleCat.ofHom (LinearMap.lsmul O O r₀)))).stalkₗ y) z) =
      algebraMap O (cuspPointRing O s y) r₀ *
        cuspFactorCompletedStalkEquiv s sec hsec_over hy z := by
  let _ : Module (Y.presheaf.stalk y) (cuspPointRing O s y) :=
    Module.compHom (cuspPointRing O s y) (secStalkEvalRingHom s sec hsec_over hy)
  have _ : IsAdicComplete (maximalIdeal (cuspPointRing O s y)) (cuspPointRing O s y) :=
    isAdicComplete_maximalIdeal_localizationAtPrime (cuspPointPrime O s y)
  let e_lin := cuspFactorStalkEquiv s sec hsec_over hy
  let mulS : cuspPointRing O s y →ₗ[Y.presheaf.stalk y] cuspPointRing O s y :=
    { toFun := fun x ↦ algebraMap O (cuspPointRing O s y) r₀ * x
      map_add' := mul_add _
      map_smul' := fun r x ↦ by
        change algebraMap O _ r₀ * (secStalkEvalRingHom s sec hsec_over hy r * x) =
          secStalkEvalRingHom s sec hsec_over hy r * (algebraMap O _ r₀ * x); ring }
  have hpf_eq : (pushforward sec).map (tilde.map (R := .of O)
        (ModuleCat.ofHom (LinearMap.lsmul O O r₀))) =
      lsmulSheaf (s.appTop ((Scheme.ΓSpecIso (.of O)).inv r₀))
        ((pushforward sec).obj (tilde (R := .of O) (ModuleCat.of O O))) := by
    rw [tilde_map_lsmul_eq_lsmulSheaf r₀]
    apply Scheme.Modules.hom_ext; intro W; ext b
    let b0 : Γ(tilde (R := .of O) (ModuleCat.of O O), sec ⁻¹ᵁ W) := b
    change ((Spec (.of O)).presheaf.map (sec ⁻¹ᵁ W).leTop.op ((Scheme.ΓSpecIso (.of O)).inv r₀)) • b0 =
      (sec.app W (Y.presheaf.map W.leTop.op (s.appTop ((Scheme.ΓSpecIso (.of O)).inv r₀)))) • b0
    congr 1
    have h1 : (sec ≫ s).appTop ((Scheme.ΓSpecIso (.of O)).inv r₀) =
        (Scheme.ΓSpecIso (.of O)).inv r₀ := by rw [hsec_over]; rfl
    conv_lhs => rw [← h1]
    exact (ConcreteCategory.congr_hom (sec.c.naturality W.leTop.op)
      (s.appTop ((Scheme.ΓSpecIso (.of O)).inv r₀))).symm
  have hlin : e_lin.toLinearMap ∘ₗ ((pushforward sec).map (tilde.map (R := .of O)
          (ModuleCat.ofHom (LinearMap.lsmul O O r₀)))).stalkₗ y = mulS ∘ₗ e_lin.toLinearMap := by
    rw [hpf_eq]; apply LinearMap.ext; intro m
    obtain ⟨W, hyW, b, rfl⟩ :=
      ((pushforward sec).obj (tilde (R := .of O) (ModuleCat.of O O))).presheaf.exists_germ_eq m
    change e_lin (((lsmulSheaf _ _).stalkₗ y) _) = algebraMap O (cuspPointRing O s y) r₀ * e_lin _
    rw [Scheme.Modules.Hom.stalkₗ_germ]
    have happ : ((lsmulSheaf (s.appTop ((Scheme.ΓSpecIso (.of O)).inv r₀))
        ((pushforward sec).obj (tilde (R := .of O) (ModuleCat.of O O)))).app W) b =
        (Y.presheaf.map W.leTop.op (s.appTop ((Scheme.ΓSpecIso (.of O)).inv r₀))) • b := rfl
    rw [happ, Scheme.Modules.germ_smul, e_lin.map_smul]
    change secStalkEvalRingHom s sec hsec_over hy (Y.presheaf.germ W y hyW (Y.presheaf.map W.leTop.op
          (s.appTop ((Scheme.ΓSpecIso (.of O)).inv r₀)))) * e_lin _ = _
    congr 1; rw [Y.presheaf.germ_res_apply W.leTop y hyW]
    have h1 : Y.presheaf.germ ⊤ y (by trivial : y ∈ (⊤ : Y.Opens))
          (s.appTop ((Scheme.ΓSpecIso (.of O)).inv r₀)) =
        baseStalkSectionRingHom s y (algebraMap O (cuspPointRing O s y) r₀) := by
      change _ = s.stalkMap y ((StructureSheaf.stalkIso O (cuspPointPrime O s y))
        (algebraMap O (cuspPointRing O s y) r₀))
      rw [(StructureSheaf.stalkIso O (cuspPointPrime O s y)).commutes r₀]
      exact (Scheme.Hom.germ_stalkMap_apply s ⊤ y (by trivial) ((Scheme.ΓSpecIso (.of O)).inv r₀)).symm
    rw [h1, ← RingHom.comp_apply, secStalkEvalRingHom_comp_baseStalkSection s sec hsec_over hy,
      RingHom.id_apply]
  dsimp only [cuspFactorCompletedStalkEquiv, AddEquiv.trans_apply, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [AdicCompletion.map_comp_apply, hlin, ← AdicCompletion.map_comp_apply]
  exact completedRetractEquiv_map_lsmul (secStalkEvalRingHom s sec hsec_over hy)
    (baseStalkSectionRingHom s y) (secStalkEvalRingHom_comp_baseStalkSection s sec hsec_over hy)
    (algebraMap O (cuspPointRing O s y) r₀) _

theorem cuspFactorCompletedStalkEquiv_congr [IsProper s] {sec₁ sec₂ : Spec (.of O) ⟶ Y}
    (hsec_eq : sec₁ = sec₂) (hsec₁ : sec₁ ≫ s = 𝟙 (Spec (.of O)))
    (hsec₂ : sec₂ ≫ s = 𝟙 (Spec (.of O))) {y : Y} (hy₁ : y ∈ Set.range sec₁.base)
    (hy₂ : y ∈ Set.range sec₂.base)
    (z : AdicCompletion (maximalIdeal (Y.presheaf.stalk y))
      (((pushforward sec₁).obj (tilde (R := .of O) (ModuleCat.of O O))).presheaf.stalk y)) :
    cuspFactorCompletedStalkEquiv s sec₂ hsec₂ hy₂
        (AdicCompletion.map (maximalIdeal (Y.presheaf.stalk y))
          (((pushforwardCongr hsec_eq).hom.app
            (tilde (R := .of O) (ModuleCat.of O O))).stalkₗ y) z) =
      cuspFactorCompletedStalkEquiv s sec₁ hsec₁ hy₁ z := by
  subst hsec_eq
  have hid : ((pushforwardCongr (rfl : sec₁ = sec₁)).hom.app
      (tilde (R := .of O) (ModuleCat.of O O))) = 𝟙 _ := by
    apply Scheme.Modules.hom_ext; intro U
    simp only [Scheme.Modules.pushforwardCongr_hom_app_app, Scheme.Modules.Hom.id_app]
    exact (tilde (R := .of O) (ModuleCat.of O O)).presheaf.map_id _
  rw [hid, Scheme.Modules.Hom.stalkₗ_id, AdicCompletion.map_id]; rfl

end SingleCuspFactorStalk

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
