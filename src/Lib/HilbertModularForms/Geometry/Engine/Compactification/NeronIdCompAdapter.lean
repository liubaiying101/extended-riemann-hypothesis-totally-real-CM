module

public import Lib.AlgebraicGeometry.Neron.Existence.IdentityComponent
public import Lib.AlgebraicGeometry.Neron.Existence.NeronAbelianCriterion
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
public import Lib.NumberTheory.SemistableReduction.RMDichotomy
import Lib.HilbertModularForms.Geometry.Engine.Compactification.NeronMappingDescent
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic

/-!
# Adapter Discharging `NeronIdentityComponentProp` from `IdentityComponent` and `NeronAbelianCriterion`
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
  IsLocalRing TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Neron
open Lib.HilbertModularForms.Geometry.Engine
open Lib.AlgebraicGeometry.Neron.Existence
open Lib.NumberTheory.SemistableReduction
open scoped MonObj Obj NumberField

namespace Lib.HilbertModularForms.Geometry.Engine.Compactification

private lemma abelianScheme_of_proper_neronModel_eq {V₁ E₁ : Type} [CommRing V₁] [IsDomain V₁]
    [IsDiscreteValuationRing V₁] [Field E₁] [Algebra V₁ E₁] [IsFractionRing V₁ E₁]
    {A₁ : TauCeti.AlgebraicGeometry.AbelianVariety E₁} (𝒜 : Over (Spec (.of V₁))) [hgrp : GrpObj 𝒜]
    [Smooth 𝒜.hom] [IsSeparated 𝒜.hom] [QuasiCompact 𝒜.hom]
    (e : (Over.pullback (Spec.algebraMap V₁ E₁)).obj 𝒜 ≅ A₁.toOver)
    (M : NeronModel (Spec.algebraMap V₁ E₁) A₁.toOver) (h_mod : M.model = 𝒜) (h_gen : HEq M.genericIso e)
    (h_mul : (Over.pullback (Spec.algebraMap V₁ E₁)).map hgrp.toMonObj.mul ≫ e.hom =
      Functor.OplaxMonoidal.δ (Over.pullback (Spec.algebraMap V₁ E₁)) 𝒜 𝒜 ≫ (e.hom ⊗ₘ e.hom) ≫ μ[A₁.toOver])
    (hprop : IsProper (TauCeti.specialFiber V₁ (identityComponent V₁ 𝒜).hom).hom) :
    ∃ 𝒜_ab : TauCeti.AlgebraicGeometry.AbelianScheme (Spec (.of V₁)),
      Nonempty (𝒜_ab.baseChange (Spec.algebraMap V₁ E₁) ≅ TauCeti.AlgebraicGeometry.AbelianScheme.ofAbelianVariety A₁) := by
  subst h_mod; cases h_gen
  have h_eq : M.grpObj = hgrp := GrpObj.ext _ _ (MonObj.ext _ _ (M.hom_ext inferInstance (by
    rw [NeronModel.map_mul_comp_genericIso_hom]; exact h_mul))).symm
  cases h_eq
  obtain ⟨_, _, 𝒜_ab, _, hbc⟩ := abelianScheme_and_iso_of_proper_specialFiber_identityComponent M hprop
  exact ⟨𝒜_ab, hbc⟩

attribute [local instance] CategoryTheory.Functor.grpObjObj

private lemma neronIdComp_proper_aux {V₁ E₁ : Type} [CommRing V₁] [IsDomain V₁]
    [IsDiscreteValuationRing V₁] [Field E₁] [Algebra V₁ E₁] [IsFractionRing V₁ E₁]
    {A₁ : TauCeti.AlgebraicGeometry.AbelianVariety E₁} (𝒜 : Over (Spec (.of V₁)))
    [GrpObj 𝒜] [IsCommMonObj 𝒜] [Smooth 𝒜.hom] [IsSeparated 𝒜.hom] [QuasiCompact 𝒜.hom]
    (e : (Over.pullback (Spec.algebraMap V₁ E₁)).obj 𝒜 ≅ A₁.toOver) [IsMonHom e.hom]
    (hN₁ : NeronMappingProperty (Spec.algebraMap (↑(strictHenselizationDVR V₁)) (FractionRing ↑(strictHenselizationDVR V₁)))
      ((Over.pullback (Spec.algebraMap V₁ ↑(strictHenselizationDVR V₁))).obj 𝒜))
    (hprop : IsProper (TauCeti.specialFiber V₁ (identityComponent V₁ 𝒜).hom).hom) :
    ∃ 𝒜_ab : TauCeti.AlgebraicGeometry.AbelianScheme (Spec (.of V₁)),
      Nonempty (𝒜_ab.baseChange (Spec.algebraMap V₁ E₁) ≅ TauCeti.AlgebraicGeometry.AbelianScheme.ofAbelianVariety A₁) := by
  refine abelianScheme_of_proper_neronModel_eq 𝒜 e
    { model := 𝒜, genericIso := e, smooth := inferInstance, isSeparated := inferInstance,
      quasiCompact := inferInstance, mappingProperty := neronMappingProperty_of_strictHenselization 𝒜 hN₁ } rfl HEq.rfl ?_ hprop
  simpa [← Category.assoc] using
    congrArg (Functor.OplaxMonoidal.δ (Over.pullback (Spec.algebraMap V₁ E₁)) 𝒜 𝒜 ≫ ·) ‹IsMonHom e.hom›.mul_hom

private lemma spec_algebraMap_residueField_closedPoint (V₁ : Type) [CommRing V₁] [IsDomain V₁]
    [IsLocalRing V₁] :
    Spec.map (CommRingCat.ofHom (algebraMap V₁ (ResidueField V₁))) (closedPoint (ResidueField V₁)) =
      closedPoint V₁ := by
  apply PrimeSpectrum.ext
  change Ideal.comap (algebraMap V₁ (ResidueField V₁))
      (closedPoint (ResidueField V₁)).asIdeal = (closedPoint V₁).asIdeal
  rw [show (closedPoint (ResidueField V₁)).asIdeal = maximalIdeal (ResidueField V₁) from rfl,
    show (closedPoint V₁).asIdeal = maximalIdeal V₁ from rfl,
    maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, ResidueField.algebraMap_eq, ker_residue]

private lemma neronIdComp_act_preserves (F V₁ : Type) [Field F] [CommRing V₁] [IsDomain V₁]
    [IsDiscreteValuationRing V₁] (𝒜 : Over (Spec (.of V₁))) [GrpObj 𝒜] [IsCommMonObj 𝒜]
    [Smooth 𝒜.hom] [IsSeparated 𝒜.hom] [QuasiCompact 𝒜.hom]
    (act : 𝓞 F → (𝒜 ⟶ 𝒜)) (hact_mon : ∀ d, IsMonHom (act d)) (d : 𝓞 F) :
    Set.range (identityComponentι V₁ 𝒜 ≫ act d).left ⊆
      Set.range (identityComponentι V₁ 𝒜).left := by
  let ι0 := identityComponentι V₁ 𝒜
  let k₁ := ResidueField V₁
  change Set.range _ ⊆ Set.range (identityComponentOpen V₁ 𝒜).ι
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨y, rfl⟩
  let x := ι0.left y
  have hx : x ∈ identityComponentOpen V₁ 𝒜 := by
    rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]; exact ⟨y, rfl⟩
  change (act d).left x ∈ identityComponentOpen V₁ 𝒜
  by_cases hcp : 𝒜.hom x = closedPoint V₁
  · obtain ⟨z, hz⟩ : x ∈ Set.range (TauCeti.specialFiberι V₁ 𝒜.hom) := by
      rw [TauCeti.range_specialFiberι]; exact hcp
    let act_s := ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap V₁ k₁)))).map (act d)).left
    have hcomm : act_s ≫ TauCeti.specialFiberι V₁ 𝒜.hom =
        TauCeti.specialFiberι V₁ 𝒜.hom ≫ (act d).left := pullback.lift_fst _ _ _
    have hfix : act_s (specialFiberZeroPoint V₁ 𝒜) = specialFiberZeroPoint V₁ 𝒜 := by
      have := TauCeti.isClosedImmersion_specialFiberι V₁ 𝒜.hom
      apply (TauCeti.specialFiberι V₁ 𝒜.hom).isClosedEmbedding.injective
      rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
      let cpV : (𝟙_ (Over (Spec (.of V₁)))).left := closedPoint V₁
      have hzero : TauCeti.specialFiberι V₁ 𝒜.hom (specialFiberZeroPoint V₁ 𝒜) = η[𝒜].left cpV := by
        have hc : specialFiberZeroSection V₁ 𝒜 ≫ TauCeti.specialFiberι V₁ 𝒜.hom =
            Spec.map (CommRingCat.ofHom (algebraMap V₁ k₁)) ≫ η[𝒜].left := pullback.lift_fst _ _ _
        change (specialFiberZeroSection V₁ 𝒜 ≫ TauCeti.specialFiberι V₁ 𝒜.hom) (closedPoint k₁) = _
        rw [hc]
        change (η[𝒜].left) (Spec.map (CommRingCat.ofHom (algebraMap V₁ k₁)) (closedPoint k₁)) = η[𝒜].left cpV
        congr 1; exact spec_algebraMap_residueField_closedPoint V₁
      rw [hzero, ← Scheme.Hom.comp_apply, ← Over.comp_left, (hact_mon d).one_hom]
    have hz_conn : z ∈ connectedComponent (specialFiberZeroPoint V₁ 𝒜) := by
      have hmem := hz ▸ hx
      change z ∈ TauCeti.specialFiberι V₁ 𝒜.hom ⁻¹ᵁ identityComponentOpen V₁ 𝒜 at hmem
      rwa [preimage_specialFiberι_identityComponentOpen, ← SetLike.mem_coe,
        Scheme.coe_connectedComponentOpen] at hmem
    have hact_conn : act_s z ∈ connectedComponent (specialFiberZeroPoint V₁ 𝒜) := by
      rw [← hfix]
      exact (isConnected_connectedComponent.image act_s act_s.continuous.continuousOn).subset_connectedComponent
        ⟨specialFiberZeroPoint V₁ 𝒜, mem_connectedComponent, rfl⟩ ⟨z, hz_conn, rfl⟩
    have hmem2 : TauCeti.specialFiberι V₁ 𝒜.hom (act_s z) ∈ identityComponentOpen V₁ 𝒜 := by
      change act_s z ∈ TauCeti.specialFiberι V₁ 𝒜.hom ⁻¹ᵁ identityComponentOpen V₁ 𝒜
      rw [preimage_specialFiberι_identityComponentOpen, ← SetLike.mem_coe,
        Scheme.coe_connectedComponentOpen]
      exact hact_conn
    rwa [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply, hz] at hmem2
  · exact fun ⟨w, _, hw⟩ ↦ hcp <| by
      rw [← Over.w (act d), Scheme.Hom.comp_apply, ← hw]
      exact (TauCeti.range_specialFiberι V₁ 𝒜.hom).subset ⟨w, rfl⟩

private lemma neronIdComp_coker_finite (k₁ : Type) [Field k₁]
    (𝒜k : CommGrp (Over (Spec (.of k₁)))) (G : Over (Spec (.of k₁)))
    [GrpObj G] [IsCommMonObj G] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    [GeometricallyConnected G.hom] [LocallyOfFiniteType 𝒜k.X.hom] [QuasiCompact 𝒜k.X.hom]
    (j : G ⟶ 𝒜k.X) [IsOpenImmersion j.left] [IsMonHom j]
    (hj_closed : IsClosed (Set.range j.left))
    (Kbar : Type) [Field Kbar] [IsAlgClosed Kbar] [Algebra k₁ Kbar] :
    let sK := Spec.algebraMap k₁ Kbar
    let jPts := postcompAddHom (Over.mk sK)
      (InducedCategory.homMk (Grp.homMk (A := Grp.mk G) (B := Grp.mk 𝒜k.X) j) :
        CommGrp.mk G ⟶ 𝒜k)
    Finite (Additive (Over.mk sK ⟶ 𝒜k.X) ⧸ jPts.range) := by
  intro sK jPts
  let 𝒜K := (Over.pullback sK).obj 𝒜k.X
  let : GrpObj 𝒜K := Functor.grpObjObj (F := Over.pullback sK) (G := 𝒜k.X)
  let GK := (Over.pullback sK).obj G
  let : GrpObj GK := Functor.grpObjObj (F := Over.pullback sK) (G := G)
  let jK : GK ⟶ 𝒜K := (Over.pullback sK).map j
  have hjK_mon : IsMonHom jK :=
    ⟨IsMonHom.one_hom ((Over.pullback sK).mapGrp.map (Grp.homMk (A := Grp.mk G) (B := Grp.mk 𝒜k.X) j)).hom.hom,
     IsMonHom.mul_hom ((Over.pullback sK).mapGrp.map (Grp.homMk (A := Grp.mk G) (B := Grp.mk 𝒜k.X) j)).hom.hom⟩
  have hjK_open : IsOpenImmersion jK.left :=
    MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left sK j).flip inferInstance
  have hjK_closed : IsClosed (Set.range jK.left) := by
    change IsClosed (Set.range ((Over.pullback sK).map j).left)
    rw [Scheme.Pullback.range_fst_of_isPullback (Over.isPullback_pullback_map_left sK j)]
    exact hj_closed.preimage (pullback.fst 𝒜k.X.hom sK).continuous
  have : ConnectedSpace GK.left :=
    GeometricallyConnected.geometrically_connectedSpace sK _ _ (IsPullback.of_hasPullback G.hom sK)
  have : LocallyOfFiniteType 𝒜K.hom := by dsimp [𝒜K]; infer_instance
  have : QuasiCompact 𝒜K.hom := by dsimp [𝒜K]; infer_instance
  have : IsNoetherian 𝒜K.left := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType 𝒜K.hom
  have : Finite (ConnectedComponents 𝒜K.left) := TauCeti.finite_connectedComponents_of_noetherianSpace
  let e1 : (Over.map sK).obj (𝟙_ (Over (Spec (.of Kbar)))) ≅ Over.mk sK :=
    Over.isoMk (.refl _) (by simp [Over.tensorUnit_hom])
  let e1Mul : (Over.mk sK ⟶ 𝒜k.X) ≃* ((Over.map sK).obj (𝟙_ (Over (Spec (.of Kbar)))) ⟶ 𝒜k.X) :=
    { toFun := fun p ↦ e1.hom ≫ p
      invFun := fun p ↦ e1.inv ≫ p
      left_inv := fun p ↦ Iso.inv_hom_id_assoc e1 p
      right_inv := fun p ↦ Iso.hom_inv_id_assoc e1 p
      map_mul' := fun p₁ p₂ ↦ by
        simp only [Hom.mul_def, ← Category.assoc]
        exact congrArg (· ≫ μ[𝒜k.X]) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)) }
  let eA := (TauCeti.GroupScheme.baseChangePointMulEquiv
    sK (Grp.mk 𝒜k.X) (𝟙_ (Over (Spec (.of Kbar))))).symm
  let toSectionAdd : Additive (Over.mk sK ⟶ 𝒜k.X) ≃+
      Additive (𝟙_ (Over (Spec (.of Kbar))) ⟶ 𝒜K) :=
    MulEquiv.toAdditive (e1Mul.trans eA)
  have hsec : ∀ u : Additive (Over.mk sK ⟶ 𝒜k.X),
      Additive.toMul (toSectionAdd u) =
        ((Over.mapPullbackAdj sK).homEquiv (𝟙_ (Over (Spec (.of Kbar)))) 𝒜k.X)
          (e1.hom ≫ Additive.toMul u) :=
    fun _ ↦ TauCeti.GroupScheme.baseChangePointMulEquiv_symm_apply _ _ _ _
  let cp : (𝟙_ (Over (Spec (.of Kbar)))).left := closedPoint Kbar
  let cls : Additive (Over.mk sK ⟶ 𝒜k.X) → ConnectedComponents 𝒜K.left :=
    fun p ↦ ConnectedComponents.mk ((Additive.toMul (toSectionAdd p)).left cp)
  have hcls_eq : ∀ p₁ p₂ : Additive (Over.mk sK ⟶ 𝒜k.X), cls p₁ = cls p₂ →
      (p₁ : Additive (Over.mk sK ⟶ 𝒜k.X) ⧸ jPts.range) = p₂ := fun p₁ p₂ h ↦ by
    rw [QuotientAddGroup.eq_iff_sub_mem, ← neg_add_eq_sub]
    let q : 𝟙_ (Over (Spec (.of Kbar))) ⟶ 𝒜K := Additive.toMul (toSectionAdd p₂)
    let p : 𝟙_ (Over (Spec (.of Kbar))) ⟶ 𝒜K := Additive.toMul (toSectionAdd p₁)
    have hconn : q.left cp ∈ connectedComponent (p.left cp) :=
      (ConnectedComponents.coe_eq_coe.mp h.symm).subset mem_connectedComponent
    let f := (TauCeti.leftTranslation q⁻¹).hom
    have h1 : toUnit (𝟙_ (Over (Spec (.of Kbar)))) = 𝟙 _ := toUnit_unique _ _
    have hfq : q ≫ f = η[𝒜K] := by
      rw [TauCeti.comp_leftTranslation_hom, h1, Category.id_comp, inv_mul_cancel, Hom.one_def,
        h1, Category.id_comp]
    have hfp : p ≫ f = Additive.toMul (toSectionAdd (-p₂ + p₁)) := by
      rw [TauCeti.comp_leftTranslation_hom, h1, Category.id_comp]
      change q⁻¹ * p = Additive.toMul (toSectionAdd (-p₂ + p₁))
      rw [map_add, map_neg]; rfl
    have hfq_pt : f.left (q.left cp) = η[𝒜K].left cp := by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hfq]
    have hfp_pt : f.left (p.left cp) = (Additive.toMul (toSectionAdd (-p₂ + p₁))).left cp := by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hfp]
    have hmem_conn : (Additive.toMul (toSectionAdd (-p₂ + p₁))).left cp ∈
        connectedComponent (η[𝒜K].left cp) := by
      rw [← hfp_pt, ← hfq_pt]
      exact (isConnected_connectedComponent.image f.left f.left.continuous.continuousOn).subset_connectedComponent
        ⟨q.left cp, hconn, rfl⟩ ⟨p.left cp, mem_connectedComponent, rfl⟩
    have hrange_clopen : IsClopen (Set.range jK.left) :=
      ⟨hjK_closed, jK.left.isOpenEmbedding.isOpen_range⟩
    have hη_mem : η[𝒜K].left cp ∈ Set.range jK.left :=
      ⟨η[GK].left cp, by rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hjK_mon.one_hom]⟩
    have hsub_conn : connectedComponent (η[𝒜K].left cp) ⊆ Set.range jK.left := fun y hy ↦ by
      by_contra hy_not
      obtain ⟨z, _, hz1, hz2⟩ := isConnected_connectedComponent.isPreconnected
        (Set.range jK.left) (Set.range jK.left)ᶜ hrange_clopen.isOpen
        hrange_clopen.isClosed.isOpen_compl (fun z _ ↦ em _)
        ⟨η[𝒜K].left cp, mem_connectedComponent, hη_mem⟩ ⟨y, hy, hy_not⟩
      exact hz2 hz1
    have : Subsingleton (𝟙_ (Over (Spec (.of Kbar)))).left :=
      inferInstanceAs (Subsingleton (Spec (.of Kbar)))
    have hr_range : Set.range (Additive.toMul (toSectionAdd (-p₂ + p₁))).left ⊆ Set.range jK.left := by
      rintro _ ⟨w, rfl⟩; rw [Subsingleton.elim w cp]; exact hsub_conn hmem_conn
    let lK : 𝟙_ (Over (Spec (.of Kbar))) ⟶ GK :=
      Over.homMk (IsOpenImmersion.lift jK.left _ hr_range)
        (by rw [← Over.w jK, ← Category.assoc, IsOpenImmersion.lift_fac]; exact Over.w _)
    let l : Over.mk sK ⟶ G := e1.inv ≫ ((Over.mapPullbackAdj sK).homEquiv _ G).symm lK
    refine ⟨Additive.ofMul l, Additive.toMul.injective (Over.OverMorphism.ext ?_)⟩
    change l.left ≫ j.left = (Additive.toMul (-p₂ + p₁)).left
    have hnat : ((Over.mapPullbackAdj sK).homEquiv _ 𝒜k.X).symm (lK ≫ jK) =
        ((Over.mapPullbackAdj sK).homEquiv _ G).symm lK ≫ j := by
      apply ((Over.mapPullbackAdj sK).homEquiv _ 𝒜k.X).injective
      simp only [Equiv.apply_symm_apply]
      have hnr := ((Over.mapPullbackAdj sK).homEquiv_naturality_right
        (((Over.mapPullbackAdj sK).homEquiv (𝟙_ (Over (Spec (.of Kbar)))) G).symm lK) j).symm
      simpa only [Equiv.apply_symm_apply] using hnr
    have hlKj : lK ≫ jK = Additive.toMul (toSectionAdd (-p₂ + p₁)) :=
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
    have hl_eq : l ≫ j = Additive.toMul (-p₂ + p₁) := by
      dsimp only [l]
      rw [Category.assoc, ← hnat, hlKj, hsec (-p₂ + p₁), Equiv.symm_apply_apply,
        Iso.inv_hom_id_assoc]
    exact congrArg Over.Hom.left hl_eq
  have hcls_wd : ∀ p₁ p₂ : Additive (Over.mk sK ⟶ 𝒜k.X),
      (p₁ : Additive (Over.mk sK ⟶ 𝒜k.X) ⧸ jPts.range) = p₂ → cls p₁ = cls p₂ := by
    intro p₁ p₂ h
    rw [QuotientAddGroup.eq_iff_sub_mem, ← neg_add_eq_sub] at h
    obtain ⟨l, hl⟩ := h
    let lK : 𝟙_ (Over (Spec (.of Kbar))) ⟶ GK :=
      (Over.mapPullbackAdj sK).homEquiv _ G (e1.hom ≫ Additive.toMul l)
    have hlK_j : lK ≫ jK = Additive.toMul (toSectionAdd (-p₂ + p₁)) := by
      have hnat := (Over.mapPullbackAdj sK).homEquiv_naturality_right (e1.hom ≫ Additive.toMul l) j
      rw [← hnat, Category.assoc]
      have hl' : Additive.toMul l ≫ j = Additive.toMul (-p₂ + p₁) := hl
      rw [hl', ← hsec (-p₂ + p₁)]
    have hlK_conn : lK.left cp ∈ connectedComponent (η[GK].left cp) :=
      PreconnectedSpace.connectedComponent_eq_univ (η[GK].left cp) ▸ Set.mem_univ _
    have himg_conn : (Additive.toMul (toSectionAdd (-p₂ + p₁))).left cp ∈
        connectedComponent (η[𝒜K].left cp) := by
      have hη_eq : jK.left (η[GK].left cp) = η[𝒜K].left cp := by
        rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hjK_mon.one_hom]
      rw [← hη_eq, ← hlK_j]
      exact (isConnected_connectedComponent.image jK.left jK.left.continuous.continuousOn).subset_connectedComponent
        ⟨η[GK].left cp, mem_connectedComponent, rfl⟩ ⟨lK.left cp, hlK_conn, rfl⟩
    let q : 𝟙_ (Over (Spec (.of Kbar))) ⟶ 𝒜K := Additive.toMul (toSectionAdd p₂)
    let p : 𝟙_ (Over (Spec (.of Kbar))) ⟶ 𝒜K := Additive.toMul (toSectionAdd p₁)
    let t := (TauCeti.leftTranslation q).hom
    have h1 : toUnit (𝟙_ (Over (Spec (.of Kbar)))) = 𝟙 _ := toUnit_unique _ _
    have hq_eta : η[𝒜K] ≫ t = q := by
      rw [TauCeti.comp_leftTranslation_hom, ← Category.id_comp η[𝒜K], h1.symm, ← Hom.one_def,
        mul_one, h1, Category.id_comp]
    have hq_r : (Additive.toMul (toSectionAdd (-p₂ + p₁))) ≫ t = p := by
      rw [TauCeti.comp_leftTranslation_hom, h1, Category.id_comp]
      change q * Additive.toMul (toSectionAdd (-p₂ + p₁)) = p
      rw [map_add, map_neg]
      change q * (q⁻¹ * p) = p
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    have ht_eta : t.left (η[𝒜K].left cp) = q.left cp := by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hq_eta]
    have ht_r : t.left ((Additive.toMul (toSectionAdd (-p₂ + p₁))).left cp) = p.left cp := by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hq_r]
    have hp_conn : p.left cp ∈ connectedComponent (q.left cp) := by
      rw [← ht_r, ← ht_eta]
      exact (isConnected_connectedComponent.image t.left t.left.continuous.continuousOn).subset_connectedComponent
        ⟨η[𝒜K].left cp, mem_connectedComponent, rfl⟩ ⟨_, himg_conn, rfl⟩
    exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hp_conn).symm
  let φ : Additive (Over.mk sK ⟶ 𝒜k.X) ⧸ jPts.range → ConnectedComponents 𝒜K.left :=
    Quotient.lift cls (fun a b hab ↦ hcls_wd a b (Quotient.sound hab))
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    obtain ⟨p₁, rfl⟩ := Quotient.exists_rep a
    obtain ⟨p₂, rfl⟩ := Quotient.exists_rep b
    exact hcls_eq p₁ p₂ hab
  exact Finite.of_injective φ hφ_inj

/-- Discharges `NeronIdentityComponentProp (𝓞 F)` from `IdentityComponent` and
`NeronAbelianCriterion`. -/
theorem neronIdentityComponentProp_rm (F : Type) [Field F] [NumberField F] :
    NeronIdentityComponentProp (𝓞 F) := by
  intro V₁ _ _ _ _ E₁ _ _ _ A₁ g 𝒜 _ _ _ _ _ e _ act hN₁ hact_mon hact_one hact_mul hact_add k₁ 𝒜k
  have : Smooth 𝒜.hom := SmoothOfRelativeDimension.smooth g 𝒜.hom
  let 𝒜0 := identityComponent V₁ 𝒜; let : GrpObj 𝒜0 := grpObjIdentityComponent V₁ 𝒜
  let ι0 := identityComponentι V₁ 𝒜; have : IsMonHom ι0 := isMonHom_identityComponentι V₁ 𝒜
  let jk := Spec.algebraMap V₁ k₁
  let G : Over (Spec (.of k₁)) := (Over.pullback jk).obj 𝒜0; let 𝒜b := (Over.pullback jk).obj 𝒜
  let : GrpObj 𝒜b := Functor.grpObjObj (F := Over.pullback jk) (G := 𝒜); have : IsCommMonObj 𝒜b := 𝒜k.comm
  let j₀ : G ⟶ 𝒜b := (Over.pullback jk).map ι0
  have hj_open : IsOpenImmersion j₀.left :=
    MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left jk ι0).flip inferInstance
  have hj_mon : IsMonHom j₀ :=
    ⟨IsMonHom.one_hom ((Over.pullback jk).mapGrp.map (Grp.homMk (A := Grp.mk 𝒜0) (B := Grp.mk 𝒜) ι0)).hom.hom,
     IsMonHom.mul_hom ((Over.pullback jk).mapGrp.map (Grp.homMk (A := Grp.mk 𝒜0) (B := Grp.mk 𝒜) ι0)).hom.hom⟩
  have : Mono j₀ := Over.mono_of_mono_left j₀
  have : IsCommMonObj G := by
    rw [isCommMonObj_iff_isMulCommutative]; refine fun Z ↦ ⟨⟨fun u v ↦ (cancel_mono j₀).mp ?_⟩⟩
    rw [MonObj.mul_comp, MonObj.mul_comp]; exact mul_comm _ _
  have : SmoothOfRelativeDimension g 𝒜0.hom := by
    change SmoothOfRelativeDimension g ((identityComponentOpen V₁ 𝒜).ι ≫ 𝒜.hom)
    have : SmoothOfRelativeDimension (0 + g) ((identityComponentOpen V₁ 𝒜).ι ≫ 𝒜.hom) := inferInstance
    rwa [Nat.zero_add] at this
  have : SmoothOfRelativeDimension g G.hom := by dsimp [G]; infer_instance
  have : LocallyOfFiniteType G.hom := by dsimp [G]; infer_instance
  have : QuasiCompact G.hom := by dsimp [G]; infer_instance
  have : IsSeparated G.hom := by dsimp [G]; infer_instance
  obtain ⟨eSp⟩ := exists_specialFiber_identityComponent_iso V₁ 𝒜
  have : ConnectedSpace G.left :=
    eSp.hom.left.homeomorph.symm.connectedSpace_iff.mp (Scheme.connectedSpace_connectedComponentOpen _ _)
  have : GeometricallyConnected G.hom :=
    TauCeti.geometricallyConnected_of_section (s := η[G].left)
      (by simpa [Over.tensorUnit_hom] using η[G].w)
  let act0 : 𝓞 F → (𝒜0 ⟶ 𝒜0) := fun d ↦
    openOverLift V₁ 𝒜 (ι0 ≫ act d) (neronIdComp_act_preserves F V₁ 𝒜 act hact_mon d)
  have hact0_spec (d : 𝓞 F) : act0 d ≫ ι0 = ι0 ≫ act d :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  let actG : 𝓞 F → (G ⟶ G) := fun d ↦ (Over.pullback jk).map (act0 d)
  have hactG_comm (d : 𝓞 F) : actG d ≫ j₀ = j₀ ≫ (Over.pullback jk).map (act d) := by
    dsimp only [actG, j₀]
    rw [← CategoryTheory.Functor.map_comp, hact0_spec, CategoryTheory.Functor.map_comp]
  have hactG_mon (d : 𝓞 F) : IsMonHom (actG d) := by
    have : IsMonHom (act d) := hact_mon d
    have hmonA : IsMonHom ((Over.pullback jk).map (act d)) :=
      ⟨IsMonHom.one_hom ((Over.pullback jk).mapGrp.map (Grp.homMk (A := Grp.mk 𝒜) (B := Grp.mk 𝒜) (act d))).hom.hom,
       IsMonHom.mul_hom ((Over.pullback jk).mapGrp.map (Grp.homMk (A := Grp.mk 𝒜) (B := Grp.mk 𝒜) (act d))).hom.hom⟩
    constructor <;> apply (cancel_mono j₀).mp
    · rw [Category.assoc, hactG_comm, ← Category.assoc, hj_mon.one_hom, hmonA.one_hom]
    · calc μ ≫ actG d ≫ j₀
          = μ ≫ j₀ ≫ (Over.pullback jk).map (act d) := by rw [hactG_comm]
        _ = (j₀ ⊗ₘ j₀) ≫ μ ≫ (Over.pullback jk).map (act d) := by
            rw [← Category.assoc, hj_mon.mul_hom, Category.assoc]
        _ = (j₀ ⊗ₘ j₀) ≫ ((Over.pullback jk).map (act d) ⊗ₘ (Over.pullback jk).map (act d)) ≫ μ := by
            rw [hmonA.mul_hom]
        _ = (actG d ⊗ₘ actG d) ≫ (j₀ ⊗ₘ j₀) ≫ μ := by
            rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc,
              show j₀ ≫ (Over.pullback jk).map (act d) = actG d ≫ j₀ from (hactG_comm d).symm,
              ← MonoidalCategory.tensorHom_comp_tensorHom_assoc]
        _ = ((actG d ⊗ₘ actG d) ≫ μ) ≫ j₀ := by rw [← hj_mon.mul_hom, Category.assoc]
  have hj_closed : IsClosed (Set.range j₀.left) := by
    rw [Scheme.Pullback.range_fst_of_isPullback (Over.isPullback_pullback_map_left jk ι0)]
    change IsClosed (TauCeti.specialFiberι V₁ 𝒜.hom ⁻¹' Set.range (identityComponentOpen V₁ 𝒜).ι)
    rw [Scheme.Opens.range_ι]
    have hmem : ∀ x, x ∈ (TauCeti.specialFiberι V₁ 𝒜.hom ⁻¹' (identityComponentOpen V₁ 𝒜 : Set 𝒜.left)) ↔
        x ∈ connectedComponent (specialFiberZeroPoint V₁ 𝒜) := fun x ↦ by
      have h := SetLike.ext_iff.mp (preimage_specialFiberι_identityComponentOpen V₁ 𝒜) x
      rw [← SetLike.mem_coe (p := (TauCeti.specialFiber V₁ 𝒜.hom).left.connectedComponentOpen (specialFiberZeroPoint V₁ 𝒜)),
        Scheme.coe_connectedComponentOpen] at h
      exact h
    rw [Set.ext hmem]; exact isClosed_connectedComponent
  have : LocallyOfFiniteType 𝒜k.X.hom := by change LocallyOfFiniteType 𝒜b.hom; dsimp [𝒜b]; infer_instance
  have : QuasiCompact 𝒜k.X.hom := by change QuasiCompact 𝒜b.hom; dsimp [𝒜b]; infer_instance
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, j₀, hj_open, hj_mon, ⟨actG, hactG_mon, ?_, ?_, ?_, hactG_comm⟩,
    fun Kbar _ _ _ ↦ @neronIdComp_coker_finite k₁ _ 𝒜k G _ _ _ _ _ _ _ _ j₀ hj_open hj_mon hj_closed Kbar _ _ _,
    fun hprop ↦ neronIdComp_proper_aux 𝒜 e hN₁ (by rw [TauCeti.specialFiber_hom]; exact hprop)⟩
  · apply (cancel_mono j₀).mp
    rw [hactG_comm, hact_one, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  · intro a b; apply (cancel_mono j₀).mp
    rw [hactG_comm, hact_mul, CategoryTheory.Functor.map_comp, Category.assoc, hactG_comm]
    calc j₀ ≫ (Over.pullback jk).map (act a) ≫ (Over.pullback jk).map (act b)
        = (j₀ ≫ (Over.pullback jk).map (act a)) ≫ (Over.pullback jk).map (act b) := (Category.assoc _ _ _).symm
      _ = (actG a ≫ j₀) ≫ (Over.pullback jk).map (act b) := by rw [hactG_comm a]
      _ = actG a ≫ j₀ ≫ (Over.pullback jk).map (act b) := Category.assoc _ _ _
  · intro a b; apply (cancel_mono j₀).mp
    have hmulA : (Over.pullback jk).map (lift (act a) (act b) ≫ MonObj.mul) =
        ((Over.pullback jk).map (act a)) * ((Over.pullback jk).map (act b)) := by rw [← Hom.mul_def, CategoryTheory.Functor.map_mul]
    rw [hactG_comm, hact_add, hmulA, Hom.mul_def, Category.assoc, hj_mon.mul_hom, ← Category.assoc, ← Category.assoc]
    congr 1; apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, lift_fst, tensorHom_fst, ← Category.assoc, lift_fst, hactG_comm]
    · rw [Category.assoc, Category.assoc, lift_snd, tensorHom_snd, ← Category.assoc, lift_snd, hactG_comm]

end Lib.HilbertModularForms.Geometry.Engine.Compactification
