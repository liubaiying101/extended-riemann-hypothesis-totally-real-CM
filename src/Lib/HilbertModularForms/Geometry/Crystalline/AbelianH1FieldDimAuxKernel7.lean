module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxKernel4
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxKernel2
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxKernel5
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxKernel6
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxSeesaw6
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxSeesaw7
import Lib.HilbertModularForms.Geometry.Crystalline.ProperCohomologyFinite
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Affine Ideal Representation of the Mumford Kernel

Assembles `AuxKernel4`–`AuxKernel6` and `AuxSeesaw7` to prove
`exists_ideal_mumfordKernel_affine`: on every affine open `V` of an abelian variety `B` over an
algebraically closed field `L`, the Mumford kernel functor `mumfordKernelProp B ℒ` is cut out by
an ideal of `Γ(B, V)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry TauCeti.GroupScheme
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

/-- On every affine open `V` of `B`, the Mumford kernel predicate is cut out by an ideal of
`Γ(B, V)`. -/
lemma exists_ideal_mumfordKernel_affine (L : Type u) [Field L] [IsAlgClosed L]
    (B : AbelianVariety L) (ℒ : InvertibleSheaf B.toScheme) (V : B.toScheme.affineOpens) :
    ∃ I : Ideal Γ(B.toScheme, V.1), ∀ (R' : CommRingCat.{u}) (φ : Γ(B.toScheme, V.1) ⟶ R'),
      I ≤ RingHom.ker φ.hom ↔ mumfordKernelProp B ℒ (Spec.map φ ≫ V.2.fromSpec) := by
  by_cases hVne : Nonempty V.1
  swap
  · refine ⟨⊥, fun R' φ ↦ ⟨fun _ ↦ ?_, fun _ ↦ bot_le⟩⟩
    have h_empty : IsEmpty (Spec R') := ⟨fun x ↦ hVne ⟨_, (V.2.isoSpec.inv.base ((Spec.map φ).base x)).2⟩⟩
    let TO := Over.mk ((Spec.map φ ≫ V.2.fromSpec) ≫ B.toOver.hom)
    let aO : TO ⟶ B.toOver := Over.homMk (Spec.map φ ≫ V.2.fromSpec) rfl
    let x : RigidifiedLineBundleClass (baseChangeSection B.toOver.hom η[B.toOver].left
        (η[B.toOver].w.trans Over.tensorUnit_hom) TO) := (mumfordPicardMap ℒ).app (op TO) ⟨aO⟩
    change x = 1
    apply RigidifiedLineBundleClass.toLineBundleClass_injective_of_comp_eq_id
      (baseChangeSection_fst B.toOver.hom η[B.toOver].left (η[B.toOver].w.trans Over.tensorUnit_hom) TO)
    rw [RigidifiedLineBundleClass.toLineBundleClass_one]
    change RigidifiedLineBundleClass.toLineBundleClass ((mumfordPicardMap ℒ).app (op TO) ⟨aO⟩) = 1
    rw [toLineBundleClass_mumfordPicardMap_app_eq_pullback, ← mk_mumfordLineBundle B.toOver ℒ,
      LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff]
    exact trivialObj_of_nonvanishingLocus_eq_top
      ((InvertibleSheaf.pullback (aO ▷ B.toOver).left).obj (mumfordLineBundle B.toOver ℒ)) 0
      (TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun y ↦
        (h_empty.false ((fst TO B.toOver).left.base y)).elim))
  let R : Type u := Γ(B.toScheme, V.1)
  let φL : CommRingCat.of L ⟶ Γ(B.toScheme, V.1) := Spec.preimage (V.2.fromSpec ≫ B.toOver.hom)
  let _ : Algebra L R := φL.hom.toAlgebra
  have hfV_eq : Spec.map (CommRingCat.ofHom (algebraMap L R)) = V.2.fromSpec ≫ B.toOver.hom := by
    change Spec.map φL = V.2.fromSpec ≫ B.toOver.hom
    exact Spec.map_preimage _
  have : Nonempty V.1 := hVne
  have _ : IsIntegral B.toScheme := B.isIntegral
  have _ : IsDomain R :=
    Function.Injective.isDomain (B.toScheme.germToFunctionField V.1).hom
      (B.toScheme.germToFunctionField_injective V.1)
  let hV_aff : IsAffineOpen V.1 := V.2
  have _ : Smooth (B.toScheme ↘ Spec (.of L)) := B.smooth
  have _ : LocallyOfFiniteType (B.toScheme ↘ Spec (.of L)) := inferInstance
  have _ : IsOpenImmersion hV_aff.fromSpec := inferInstance
  have _ : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap L R))) := by
    rw [hfV_eq]; change LocallyOfFiniteType (hV_aff.fromSpec ≫ B.toOver.hom); infer_instance
  have hft : Algebra.FiniteType L R := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := CommRingCat.ofHom (algebraMap L R))).mp inferInstance)
  have _ : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing L R
  let fV : Spec (.of R) ⟶ Spec (.of L) := Spec.map (CommRingCat.ofHom (algebraMap L R))
  let S_V := Over.mk fV; let ι_V : S_V ⟶ B.toOver := Over.homMk hV_aff.fromSpec hfV_eq.symm
  let X_V := pullback fV B.toOver.hom; let _ : X_V.Over (Spec (.of R)) := ⟨pullback.fst fV B.toOver.hom⟩
  have _ : IsProper (X_V ↘ Spec (.of R)) := show IsProper (pullback.fst fV B.toOver.hom) from inferInstance
  have _ : Flat (X_V ↘ Spec (.of R)) := show Flat (pullback.fst fV B.toOver.hom) from inferInstance
  let hpb_V := isPullback_fst_tensor_over' S_V B.toOver; let pX : X_V ⟶ (S_V ⊗ B.toOver).left := hpb_V.isoPullback.inv
  have hpX_fst : pX ≫ (fst S_V B.toOver).left = pullback.fst fV B.toOver.hom := IsPullback.isoPullback_inv_fst hpb_V
  have hpX_snd : pX ≫ (snd S_V B.toOver).left = pullback.snd fV B.toOver.hom := IsPullback.isoPullback_inv_snd hpb_V
  let M_V : InvertibleSheaf X_V :=
    (InvertibleSheaf.pullback (pX ≫ (ι_V ▷ B.toOver).left)).obj (mumfordLineBundle B.toOver ℒ)
  let zV : Spec (.of R) ⟶ X_V := pullback.lift (𝟙 (Spec (.of R))) (fV ≫ B.zeroSection)
    (by simp [Category.assoc, B.zeroSection_comp_toOver_hom])
  have hzV_fst : zV ≫ (X_V ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) := pullback.lift_fst _ _ _
  let zB : B.toScheme ⟶ (B.toOver ⊗ B.toOver).left :=
    (lift (𝟙 B.toOver) (toUnit B.toOver ≫ η[B.toOver])).left
  have hzV_comp : zV ≫ pX ≫ (ι_V ▷ B.toOver).left = hV_aff.fromSpec ≫ zB := by
    apply (isPullback_fst_tensor_over' B.toOver B.toOver).hom_ext
    · rw [Category.assoc, Category.assoc, ← Over.comp_left, whiskerRight_fst, Over.comp_left,
        ← Category.assoc pX, hpX_fst, ← Category.assoc zV,
        show zV ≫ pullback.fst fV B.toOver.hom = 𝟙 _ from pullback.lift_fst _ _ _, Category.id_comp]
      change hV_aff.fromSpec = hV_aff.fromSpec ≫ (zB ≫ (fst B.toOver B.toOver).left)
      rw [← Over.comp_left, lift_fst, Over.id_left, Category.comp_id]
    · rw [Category.assoc, Category.assoc, ← Over.comp_left, whiskerRight_snd, hpX_snd,
        pullback.lift_snd]
      change fV ≫ B.zeroSection = hV_aff.fromSpec ≫ (zB ≫ (snd B.toOver B.toOver).left)
      have h_tu : hV_aff.fromSpec ≫ (toUnit B.toOver).left = fV := hfV_eq.symm
      rw [← Over.comp_left, lift_snd, Over.comp_left, ← Category.assoc, h_tu]
  let iso_zV : (Scheme.Modules.pullback zV).obj M_V.obj ≅ 𝟙_ (Spec (.of R)).Modules :=
    (Scheme.Modules.pullbackComp zV (pX ≫ (ι_V ▷ B.toOver).left)).app _ ≪≫
      (Scheme.Modules.pullbackCongr hzV_comp).app _ ≪≫
      (Scheme.Modules.pullbackComp hV_aff.fromSpec zB).symm.app _ ≪≫
      (Scheme.Modules.pullback hV_aff.fromSpec).mapIso (mumfordLineBundleFstRigidification B.toOver ℒ) ≪≫
      pullbackObjUnitIso hV_aff.fromSpec
  let iso_zVd : (Scheme.Modules.pullback zV).obj M_V.dual.obj ≅ 𝟙_ (Spec (.of R)).Modules :=
    (LineBundleClass.mk_eq_one_iff (L := (InvertibleSheaf.pullback zV).obj M_V.dual)).mp (by
      rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
        inv_eq_one, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff]
      exact ⟨iso_zV⟩) |>.some
  let 𝒰 := B.toScheme.affineCover.finiteSubcover
  let _ : LinearOrder 𝒰.I₀ := LinearOrder.lift' _ (Finite.equivFin 𝒰.I₀).injective
  let U : 𝒰.I₀ → B.toScheme.Opens := fun i ↦ (𝒰.f i).opensRange
  let πB_V : X_V ⟶ B.toScheme := pullback.snd fV B.toOver.hom
  let UV : 𝒰.I₀ → X_V.Opens := fun i ↦ πB_V ⁻¹ᵁ U i
  have hUV_aff (s : Finset 𝒰.I₀) (hs : s.Nonempty) : IsAffineOpen (s.inf UV) := by
    rw [show s.inf UV = πB_V ⁻¹ᵁ (s.inf U) by ext x; simp [UV]]
    have _ : IsSeparated (terminal.from B.toScheme) := by rw [← terminal.comp_from B.toOver.hom]; infer_instance
    have hUs : IsAffineOpen (s.inf U) := IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰.f i)
    have _ : IsAffineHom fV := isAffineHom_of_isAffine fV
    have _ : IsAffineHom πB_V := MorphismProperty.of_isPullback (IsPullback.of_hasPullback fV B.toOver.hom) inferInstance
    exact hUs.preimage πB_V
  have hUV_cov : ⨆ i, UV i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, show ⨆ i, U i = ⊤ from 𝒰.iSup_opensRange, Scheme.Hom.preimage_top]
  obtain ⟨i₀, hi₀⟩ := TopologicalSpace.Opens.mem_iSup.mp (show B.zeroPoint ∈ ⨆ i, U i by
    change B.zeroPoint ∈ ⨆ i, (𝒰.f i).opensRange; rw [𝒰.iSup_opensRange]; trivial)
  have hzV_mem : Set.range zV.base ⊆ (UV i₀ : Set X_V) := by
    rintro _ ⟨x, rfl⟩
    change (zV ≫ πB_V).base x ∈ U i₀
    rw [show zV ≫ πB_V = fV ≫ B.zeroSection from pullback.lift_snd _ _ _]
    have hpt : fV.base x = IsLocalRing.closedPoint L := Subsingleton.elim _ _
    change B.zeroSection.base (fV.base x) ∈ U i₀
    rw [hpt, ← B.zeroPoint_def]; exact hi₀
  have hflat_stalk : ∀ (M : InvertibleSheaf X_V) (x : X_V),
      Module.Flat R (M.obj.presheaf.stalk x) := fun M x ↦ by
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (show x ∈ ⨆ i, UV i by rw [hUV_cov]; trivial)
    have hWi : IsAffineOpen (UV i) := by simpa using hUV_aff {i} (Finset.singleton_nonempty i)
    have hflat_app : ((X_V ↘ Spec (.of R)).appLE ⊤ (UV i) le_top).hom.Flat :=
      Flat.flat_appLE (X_V ↘ Spec (.of R)) (isAffineOpen_top (Spec (.of R))) hWi le_top
    have h_eq : ((X_V.baseRingToStructurePresheaf R).app (.op (UV i))).hom =
        ((X_V ↘ Spec (.of R)).appLE ⊤ (UV i) le_top).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom := by
      ext r; rw [Scheme.baseRingToStructurePresheaf_app]
      change X_V.presheaf.map (homOfLE le_top).op (Scheme.Modules.baseRingToGlobalSections R X_V r) = _
      rw [Scheme.Modules.baseRingToGlobalSections_apply]
      simp only [Scheme.Hom.appLE, Scheme.Hom.appTop, CommRingCat.hom_comp, RingHom.comp_apply]
      rfl
    let _ : Algebra R Γ(X_V, UV i) := ((X_V.baseRingToStructurePresheaf R).app (.op (UV i))).hom.toAlgebra
    let _ : Module R Γ(𝟙_ X_V.Modules, UV i) := Scheme.Modules.sectionsBaseModule R (𝟙_ X_V.Modules) (UV i)
    have _ : Module.Flat R Γ(X_V, UV i) := by
      rw [← RingHom.flat_algebraMap_iff]; change ((X_V.baseRingToStructurePresheaf R).app (.op (UV i))).hom.Flat
      rw [h_eq]; exact RingHom.Flat.comp (RingHom.Flat.of_bijective
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)) hflat_app
    let e0 : Γ(𝟙_ X_V.Modules, UV i) ≃ₗ[R] Γ(X_V, UV i) :=
      { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hflat_u_sec : @Module.Flat R Γ(𝟙_ X_V.Modules, UV i) _ _
        (Scheme.Modules.sectionsBaseModule R (𝟙_ X_V.Modules) (UV i)) :=
      Module.Flat.of_linearEquiv (R := R) (N := Γ(X_V, UV i)) e0
    have _ : Module.Flat R ((𝟙_ X_V.Modules).presheaf.stalk x) :=
      @Scheme.Modules.flat_stalk_of_flat_sections R _ X_V _ (𝟙_ X_V.Modules) (UV i) inferInstance
        hWi hflat_u_sec ⟨x, hi⟩
    obtain ⟨eU⟩ := Scheme.Modules.nonempty_linearEquiv_stalk_of_isInvertible (𝟙_ X_V.Modules) x
    obtain ⟨e⟩ := Scheme.Modules.nonempty_linearEquiv_stalk_of_isInvertible M.obj x
    exact Module.Flat.of_linearEquiv ((e.symm.trans eU).restrictScalars R)
  have hfin_M : ∀ n, Module.Finite R (Cohomology M_V.obj n) := fun n ↦ finite_cohomology_of_isProper R M_V.obj n
  have hfin_Md : ∀ n, Module.Finite R (Cohomology M_V.dual.obj n) := fun n ↦ finite_cohomology_of_isProper R M_V.dual.obj n
  obtain ⟨P_P, qtilde_P, -, hP_P, hbc_P⟩ := exists_finite_projective_complex_h0_eval UV hUV_aff hUV_cov M_V.obj (hflat_stalk M_V) hfin_M i₀ zV hzV_fst hzV_mem
  have hcompat_P := ker_dualBaseChangeEquiv_compat M_V zV iso_zV P_P qtilde_P hP_P hbc_P
  obtain ⟨P_Q, qtilde_Q, -, hP_Q, hbc_Q⟩ := exists_finite_projective_complex_h0_eval UV hUV_aff hUV_cov M_V.dual.obj (hflat_stalk M_V.dual) hfin_Md i₀ zV hzV_fst hzV_mem
  have hcompat_Q := ker_dualBaseChangeEquiv_compat M_V.dual zV iso_zVd P_Q qtilde_Q hP_Q hbc_Q
  let M_P := Module.Dual R (P_P.X 0) ⧸ (P_P.d 0 1).hom.dualMap.range
  let M_Q := Module.Dual R (P_Q.X 0) ⧸ (P_Q.d 0 1).hom.dualMap.range
  let qbar : M_P := (P_P.d 0 1).hom.dualMap.range.mkQ
    (↑(specUnitTopEquiv ((Scheme.Modules.pullback zV).obj M_V.obj) iso_zV) ∘ₗ qtilde_P)
  let rbar : M_Q := (P_Q.d 0 1).hom.dualMap.range.mkQ
    (↑(specUnitTopEquiv ((Scheme.Modules.pullback zV).obj M_V.dual.obj) iso_zVd) ∘ₗ qtilde_Q)
  have _ : Module.Finite R M_P := hcompat_P.1; have _ : Module.Finite R M_Q := hcompat_Q.1
  have hpb_base_B (S' : Type u) [CommRing S'] [Algebra R S'] :
      let π_S' := Spec.map (CommRingCat.ofHom (algebraMap R S'))
      let _ : Algebra L S' := Algebra.compHom S' (algebraMap L R)
      π_S' ≫ fV = Spec.map (CommRingCat.ofHom (algebraMap L S')) ∧
      IsPullback (pullback.fst (X_V ↘ Spec (.of R)) π_S' ≫ pullback.snd fV B.toOver.hom)
        (pullback (X_V ↘ Spec (.of R)) π_S' ↘ Spec (.of S')) B.toOver.hom
        (Spec.map (CommRingCat.ofHom (algebraMap L S'))) := by
    let π_S' := Spec.map (CommRingCat.ofHom (algebraMap R S'))
    let _ : Algebra L S' := Algebra.compHom S' (algebraMap L R)
    let _ : IsScalarTower L R S' := IsScalarTower.of_algebraMap_eq' rfl
    have hπ : π_S' ≫ fV = Spec.map (CommRingCat.ofHom (algebraMap L S')) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq L R S']
    refine ⟨hπ, ?_⟩
    rw [← hπ]; exact (IsPullback.of_hasPullback (X_V ↘ Spec (.of R)) π_S').paste_horiz
      (IsPullback.of_hasPullback fV B.toOver.hom).flip
  have hbij_base (S' : Type u) [CommRing S'] [Algebra R S'] :
      let π_S' := Spec.map (CommRingCat.ofHom (algebraMap R S'))
      let Y_S' := pullback (X_V ↘ Spec (.of R)) π_S'
      Function.Bijective ((pullback.lift (π_S' ≫ zV) (𝟙 (Spec (.of S')))
        (by simp [hzV_fst])).pullbackSections (𝟙_ Y_S'.Modules) ⊤) := by
    let π_S' := Spec.map (CommRingCat.ofHom (algebraMap R S'))
    let Y_S' := pullback (X_V ↘ Spec (.of R)) π_S'
    let g_S' := pullback.fst (X_V ↘ Spec (.of R)) π_S'
    let zY : Spec (.of S') ⟶ Y_S' := pullback.lift (π_S' ≫ zV) (𝟙 _) (by simp [hzV_fst])
    have hzY : zY ≫ (Y_S' ↘ Spec (.of S')) = 𝟙 _ := pullback.lift_snd _ _ _
    have hzg : zY ≫ g_S' = π_S' ≫ zV := pullback.lift_fst _ _ _
    let _ : Algebra L S' := Algebra.compHom S' (algebraMap L R)
    obtain ⟨hπfV, hpb_B⟩ := hpb_base_B S'
    have hzg_B : zY ≫ (g_S' ≫ pullback.snd fV B.toOver.hom) =
        Spec.map (CommRingCat.ofHom (algebraMap L S')) ≫ B.zeroSection := by
      rw [← Category.assoc, hzg, Category.assoc, pullback.lift_snd, ← Category.assoc, hπfV]
    exact baseChange_trivial_globalSections_bijective B
      (by intro R _ _ X _ _ M _ _ q; exact finite_cohomology_of_isProper R M q)
      (g_S' ≫ pullback.snd fV B.toOver.hom) hpb_B zY hzY hzg_B
  let mkIsoZ (S' : Type u) [CommRing S'] [Algebra R S'] {Y_S' : Scheme.{u}} {g_S' : Y_S' ⟶ X_V}
      {zY : Spec (.of S') ⟶ Y_S'} (hzg : zY ≫ g_S' = Spec.map (CommRingCat.ofHom (algebraMap R S')) ≫ zV)
      (N : X_V.Modules) (iso_N : (Scheme.Modules.pullback zV).obj N ≅ 𝟙_ (Spec (.of R)).Modules) :
      (Scheme.Modules.pullback zY).obj ((Scheme.Modules.pullback g_S').obj N) ≅
        𝟙_ (Spec (.of S')).Modules :=
    ((Scheme.Modules.pullbackComp zY g_S' ≪≫ Scheme.Modules.pullbackCongr hzg ≪≫
        (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap R S'))) zV).symm).app N) ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S')))).mapIso iso_N ≪≫
      pullbackObjUnitIso (Spec.map (CommRingCat.ofHom (algebraMap R S')))
  have equiv_of_alg (S' : Type u) [CommRing S'] [Algebra R S'] :
      ((∃ α : M_P →ₗ[R] S', α qbar = 1) ∧ (∃ β : M_Q →ₗ[R] S', β rbar = 1)) ↔
        Nonempty ((Scheme.Modules.pullback (pullback.fst (X_V ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R S'))))).obj M_V.obj ≅ 𝟙_ _) := by
    let π_S' := Spec.map (CommRingCat.ofHom (algebraMap R S'))
    let Y_S' := pullback (X_V ↘ Spec (.of R)) π_S'
    let g_S' := pullback.fst (X_V ↘ Spec (.of R)) π_S'
    let zY : Spec (.of S') ⟶ Y_S' := pullback.lift (π_S' ≫ zV) (𝟙 _) (by simp [hzV_fst])
    have hzY : zY ≫ (Y_S' ↘ Spec (.of S')) = 𝟙 _ := pullback.lift_snd _ _ _
    have hzg : zY ≫ g_S' = π_S' ≫ zV := pullback.lift_fst _ _ _
    obtain ⟨eΓ_P, hc_P⟩ := hcompat_P.2 S' Y_S' g_S' (IsPullback.of_hasPullback _ _) zY hzY hzg
    obtain ⟨eΓ_Q, hc_Q⟩ := hcompat_Q.2 S' Y_S' g_S' (IsPullback.of_hasPullback _ _) zY hzY hzg
    let iso_z := mkIsoZ S' hzg M_V.obj iso_zV
    let iso_zd := mkIsoZ S' hzg M_V.dual.obj iso_zVd
    constructor
    · rintro ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩
      exact pullback_globalSections_trivial_of_sections (R := R) M_V g_S' zY (hbij_base S')
        iso_z (specUnitTopEquiv _ iso_z) (specUnitTopEquiv _ iso_zd)
        (eΓ_P α) (eΓ_Q β) (by rw [hc_P α, hα]) (by rw [hc_Q β, hβ])
    · intro htriv
      have htriv_d : Nonempty ((Scheme.Modules.pullback g_S').obj M_V.dual.obj ≅ 𝟙_ Y_S'.Modules) := by
        obtain ⟨e⟩ := htriv
        have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback g_S').obj M_V.dual) = 1 := by
          rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
            inv_eq_one, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff]
          exact ⟨e⟩
        exact ⟨(LineBundleClass.mk_eq_one_iff.mp hmk).some⟩
      exact ⟨exists_eval_one_of_trivial M_V g_S' zY hzY qbar eΓ_P (specUnitTopEquiv _ iso_z) hc_P htriv,
        exists_eval_one_of_trivial M_V.dual g_S' zY hzY rbar eΓ_Q (specUnitTopEquiv _ iso_zd) hc_Q htriv_d⟩
  have h_fiber_triv : ∀ (p₀ p : PrimeSpectrum R), p₀ ≤ p →
      (∃ α : M_P →ₗ[R] p₀.asIdeal.ResidueField, α qbar = 1) →
      (∃ β : M_Q →ₗ[R] p₀.asIdeal.ResidueField, β rbar = 1) →
      (∀ α : M_P →ₗ[R] TrivSqZeroExt p.asIdeal.ResidueField
        (p.asIdeal.ResidueField ⊗[R] (M_P ⧸ Submodule.span R {qbar})), α qbar = 0 → α = 0) ∧
      (∀ β : M_Q →ₗ[R] TrivSqZeroExt p.asIdeal.ResidueField
        (p.asIdeal.ResidueField ⊗[R] (M_Q ⧸ Submodule.span R {rbar})), β rbar = 0 → β = 0) := by
    intro p₀ p hle hα₀ hβ₀
    have hp₀_triv := (equiv_of_alg p₀.asIdeal.ResidueField).mp ⟨hα₀, hβ₀⟩
    have hint_fib : ∀ q : PrimeSpectrum R, IsIntegral (pullback (X_V ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField)))) := fun q ↦ by
      let Y_q : Scheme.{u} := pullback (X_V ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField)))
      let B_q : Scheme.{u} := pullback B.toOver.hom
        (Spec.map (CommRingCat.ofHom (algebraMap L q.asIdeal.ResidueField)))
      let _ : Algebra L q.asIdeal.ResidueField := Algebra.compHom _ (algebraMap L R)
      have hBq_int : IsIntegral (B.baseChange q.asIdeal.ResidueField).toScheme :=
        (B.baseChange q.asIdeal.ResidueField).isIntegral
      rw [B.baseChange_toScheme] at hBq_int
      let e_q : Y_q ≅ B_q := IsPullback.isoIsPullback _ _ (hpb_base_B q.asIdeal.ResidueField).2
        (IsPullback.of_hasPullback B.toOver.hom _)
      let h_hom := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e_q.symm)
      have _ : IsReduced Y_q := isReduced_of_isOpenImmersion e_q.hom
      have hu : IsIrreducible (Set.univ : Set B_q) := @IrreducibleSpace.isIrreducible_univ B_q _ _
      have h_irr : IsPreirreducible (Set.univ : Set Y_q) := by
        rw [← h_hom.surjective.range_eq, ← Set.image_univ]
        exact hu.isPreirreducible.image h_hom h_hom.continuous.continuousOn
      exact @isIntegral_of_irreducibleSpace_of_isReduced Y_q _
        (@IrreducibleSpace.mk Y_q _ ⟨h_irr⟩ ⟨h_hom (Nonempty.some (inferInstance : Nonempty B_q))⟩)
    obtain ⟨⟨eMp⟩, ⟨eMdp⟩⟩ := fiber_trivial_of_specialization M_V hfin_M hfin_Md hint_fib hle hp₀_triv
    let κp := p.asIdeal.ResidueField
    let π_p := Spec.map (CommRingCat.ofHom (algebraMap R κp))
    let Y_p := pullback (X_V ↘ Spec (.of R)) π_p
    let g_p := pullback.fst (X_V ↘ Spec (.of R)) π_p
    let zYp : Spec (.of κp) ⟶ Y_p := pullback.lift (π_p ≫ zV) (𝟙 _) (by simp [hzV_fst])
    have hzYp : zYp ≫ (Y_p ↘ Spec (.of κp)) = 𝟙 _ := pullback.lift_snd _ _ _
    have hzg_p : zYp ≫ g_p = π_p ≫ zV := pullback.lift_fst _ _ _
    have eval_inj (N : InvertibleSheaf X_V) (M_N : Type u) [AddCommGroup M_N] [Module R M_N] (q_N : M_N)
        (eΓ_N : let _ := globalSectionsBaseModule κp Y_p ((Scheme.Modules.pullback g_p).obj N.obj)
          (M_N →ₗ[R] κp) ≃ₗ[κp] Γ((Scheme.Modules.pullback g_p).obj N.obj, ⊤))
        (e_zYN :
          let _ := globalSectionsBaseModule κp (Spec (.of κp))
            ((Scheme.Modules.pullback zYp).obj ((Scheme.Modules.pullback g_p).obj N.obj))
          Γ((Scheme.Modules.pullback zYp).obj ((Scheme.Modules.pullback g_p).obj N.obj), ⊤) ≃ₗ[κp] κp)
        (hc : ∀ α : M_N →ₗ[R] κp,
          e_zYN (zYp.pullbackSections ((Scheme.Modules.pullback g_p).obj N.obj) ⊤ (eΓ_N α)) = α q_N)
        (eN : (Scheme.Modules.pullback g_p).obj N.obj ≅ 𝟙_ Y_p.Modules)
        (φ : M_N →ₗ[R] κp) (hφ0 : φ q_N = 0) : φ = 0 := by
      have hsec0 : zYp.pullbackSections ((Scheme.Modules.pullback g_p).obj N.obj) ⊤ (eΓ_N φ) = 0 :=
        e_zYN.injective (by rw [hc φ, hφ0]; exact (map_zero e_zYN).symm)
      have hnat : zYp.pullbackSections (𝟙_ Y_p.Modules) ⊤ ((eN.hom.app ⊤).hom (eΓ_N φ)) = 0 := by
        rw [← zYp.pullbackSections_naturality _ ⊤ eN.hom (eΓ_N φ), hsec0, map_zero]
      have he1 : eΓ_N φ = 0 := by
        have hid : ((eN.hom ≫ eN.inv).app ⊤).hom (eΓ_N φ) = eΓ_N φ := by rw [eN.hom_inv_id]; rfl
        have h' := congrArg (eN.inv.app ⊤).hom ((hbij_base κp).1 (hnat.trans (map_zero _).symm))
        rw [map_zero] at h'; exact hid.symm.trans h'
      exact eΓ_N.injective (he1.trans (map_zero eΓ_N).symm)
    obtain ⟨eΓp, hcp⟩ := hcompat_P.2 κp Y_p g_p (IsPullback.of_hasPullback _ _) zYp hzYp hzg_p
    obtain ⟨eΓq, hcq⟩ := hcompat_Q.2 κp Y_p g_p (IsPullback.of_hasPullback _ _) zYp hzYp hzg_p
    exact ⟨sqZero_triv_of_forall_eval_zero_eq_zero p qbar
        (eval_inj M_V M_P qbar eΓp (specUnitTopEquiv _ (mkIsoZ κp hzg_p M_V.obj iso_zV)) hcp eMp),
      sqZero_triv_of_forall_eval_zero_eq_zero p rbar (eval_inj M_V.dual M_Q rbar eΓq
        (specUnitTopEquiv _ (mkIsoZ κp hzg_p M_V.dual.obj iso_zVd)) hcq eMdp)⟩
  obtain ⟨I, hI⟩ := exists_ideal_of_symAlg_triv M_P M_Q qbar rbar h_fiber_triv
  refine ⟨I, fun R' φ ↦ ?_⟩
  let _ : Algebra R R' := φ.hom.toAlgebra
  change I ≤ RingHom.ker (algebraMap R R') ↔ _
  rw [hI R', equiv_of_alg R']
  let TO := Over.mk ((Spec.map φ ≫ V.2.fromSpec) ≫ B.toOver.hom)
  let aO : TO ⟶ B.toOver := Over.homMk (Spec.map φ ≫ V.2.fromSpec) rfl
  let π_S' := Spec.map (CommRingCat.ofHom (algebraMap R R'))
  let Y_S' := pullback (X_V ↘ Spec (.of R)) π_S'
  let g_S' := pullback.fst (X_V ↘ Spec (.of R)) π_S'
  have hTO : TO.hom = π_S' ≫ fV := by
    change (Spec.map φ ≫ V.2.fromSpec) ≫ B.toOver.hom = _; rw [Category.assoc, ← hfV_eq]; rfl
  have hsq_Y : IsPullback (g_S' ≫ pullback.snd fV B.toOver.hom)
      (pullback.snd (X_V ↘ Spec (.of R)) π_S') B.toOver.hom TO.hom := by
    rw [hTO]; exact (IsPullback.of_hasPullback (X_V ↘ Spec (.of R)) π_S').paste_horiz
      (IsPullback.of_hasPullback fV B.toOver.hom).flip
  let iso_TO : (TO ⊗ B.toOver).left ≅ Y_S' :=
    IsPullback.isoIsPullback _ _ (isPullback_fst_tensor_over' TO B.toOver).flip hsq_Y
  have hcomp_B : (aO ▷ B.toOver).left = iso_TO.hom ≫ g_S' ≫ pX ≫ (ι_V ▷ B.toOver).left := by
    apply (isPullback_fst_tensor_over' B.toOver B.toOver).hom_ext
    · simp only [Category.assoc, ← Over.comp_left, whiskerRight_fst]
      have h1 : pX ≫ Over.Hom.left (fst S_V B.toOver ≫ ι_V) =
          pullback.fst fV B.toOver.hom ≫ ι_V.left := by rw [Over.comp_left, ← Category.assoc, hpX_fst]
      have h_cond : g_S' ≫ pullback.fst fV B.toOver.hom =
          pullback.snd (X_V ↘ Spec (.of R)) π_S' ≫ π_S' := pullback.condition
      have h_snd : iso_TO.hom ≫ pullback.snd (X_V ↘ Spec (.of R)) π_S' = (fst TO B.toOver).left :=
        IsPullback.isoIsPullback_hom_snd _ _ (isPullback_fst_tensor_over' TO B.toOver).flip hsq_Y
      rw [h1, ← Category.assoc g_S', h_cond, Category.assoc, ← Category.assoc iso_TO.hom,
        h_snd, Over.comp_left]; rfl
    · simp only [Category.assoc, ← Over.comp_left, whiskerRight_snd]
      rw [hpX_snd]
      exact (IsPullback.isoIsPullback_hom_fst _ _ (isPullback_fst_tensor_over' TO B.toOver).flip hsq_Y).symm
  let x : RigidifiedLineBundleClass
      (baseChangeSection B.toOver.hom η[B.toOver].left (η[B.toOver].w.trans Over.tensorUnit_hom) TO) :=
    (mumfordPicardMap ℒ).app (op TO) ⟨aO⟩
  change _ ↔ x = 1
  constructor <;> intro h
  · obtain ⟨e⟩ := h
    apply RigidifiedLineBundleClass.toLineBundleClass_injective_of_comp_eq_id
      (baseChangeSection_fst B.toOver.hom η[B.toOver].left (η[B.toOver].w.trans Over.tensorUnit_hom) TO)
    rw [RigidifiedLineBundleClass.toLineBundleClass_one]
    change RigidifiedLineBundleClass.toLineBundleClass ((mumfordPicardMap ℒ).app (op TO) ⟨aO⟩) = 1
    rw [toLineBundleClass_mumfordPicardMap_app_eq_pullback, ← mk_mumfordLineBundle B.toOver ℒ,
      LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff]
    exact ⟨(Scheme.Modules.pullbackCongr hcomp_B).app _ ≪≫
      (Scheme.Modules.pullbackComp iso_TO.hom (g_S' ≫ pX ≫ (ι_V ▷ B.toOver).left)).symm.app _ ≪≫
      (Scheme.Modules.pullback iso_TO.hom).mapIso ((Scheme.Modules.pullbackComp g_S' _).symm.app _) ≪≫
      (Scheme.Modules.pullback iso_TO.hom).mapIso e ≪≫ pullbackObjUnitIso iso_TO.hom⟩
  · have h1 := congrArg RigidifiedLineBundleClass.toLineBundleClass h
    rw [RigidifiedLineBundleClass.toLineBundleClass_one] at h1
    change RigidifiedLineBundleClass.toLineBundleClass ((mumfordPicardMap ℒ).app (op TO) ⟨aO⟩) = 1 at h1
    rw [toLineBundleClass_mumfordPicardMap_app_eq_pullback, ← mk_mumfordLineBundle B.toOver ℒ,
      LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff] at h1
    obtain ⟨e⟩ := h1
    have hcomp_inv : g_S' ≫ pX ≫ (ι_V ▷ B.toOver).left = iso_TO.inv ≫ (aO ▷ B.toOver).left := by
      rw [hcomp_B, Iso.inv_hom_id_assoc]
    exact ⟨(Scheme.Modules.pullbackComp g_S' _).app _ ≪≫ (Scheme.Modules.pullbackCongr hcomp_inv).app _ ≪≫
      (Scheme.Modules.pullbackComp iso_TO.inv (aO ▷ B.toOver).left).symm.app _ ≪≫
      (Scheme.Modules.pullback iso_TO.inv).mapIso e ≪≫ pullbackObjUnitIso iso_TO.inv⟩

end Lib.HilbertModularForms.Geometry.Crystalline
