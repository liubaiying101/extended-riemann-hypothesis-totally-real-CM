module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ConstHom
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.OrbitBaseAlgIndep
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import TauCeti.RingTheory.KrullDimension.FiniteType
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpParamsBuild
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelQExpK
import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.NormDivRadical

/-!
# Unconditional `g + 1` Krull-Dimension Bound on `yOrbUnr` (`UncondDimBound`)

Proves:
1. `topologicalKrullDim_pullback_orbitBase_le`: the generic fiber of `orbitBaseScheme M 𝔫 c₀`
   over `Spec M.KGlob` has Krull dimension `≤ [F : ℚ]`, without `[IsFinite (yOrbμToMinCompact ...)]`.
2. `ringKrullDim_stalk_yOrbUnr_le_finrank_add_one`: for ANY `FormalCuspChartData D` on
   `yOrbUnr U 𝔫 o`, `ringKrullDim ((yOrbUnr U 𝔫 o).presheaf.stalk D.c) ≤ [F : ℚ] + 1`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section GenericDimHelpers

private lemma eq_genericPoint_of_closure' {X : Type*} [TopologicalSpace X] [T0Space X]
    [IrreducibleSpace X] [QuasiSober X] {x : X} (hx : closure {x} = Set.univ) :
    x = genericPoint X :=
  ((specializes_iff_mem_closure.mpr (hx ▸ Set.mem_univ _)).antisymm
    (genericPoint_specializes x)).eq

private lemma specMap_genericPoint' {A B : Type} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] (f : A →+* B) (hf : Function.Injective f) :
    Spec.map (CommRingCat.ofHom f) (genericPoint (Spec (.of B))) = genericPoint (Spec (.of A)) := by
  rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine]
  exact PrimeSpectrum.ext (by
    change Ideal.comap f ⊥ = ⊥
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot f).mp hf])

private lemma dominant_genericPoint' {O : Type} [CommRing O] [IsDomain O] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (toO : X ⟶ Spec (.of O)) [IsDominant toO] :
    toO (genericPoint X) = genericPoint (Spec (.of O)) :=
  eq_genericPoint_of_closure' (Set.eq_univ_iff_forall.mpr fun y ↦
    closure_closure (s := {toO (genericPoint X)}) ▸
      closure_mono (Set.range_subset_iff.mpr fun x ↦
        (genericPoint_specializes x).map toO.continuous |>.mem_closed isClosed_closure
          (subset_closure rfl))
        ((IsDominant.denseRange (f := toO)).closure_range.symm ▸ Set.mem_univ y))

private lemma irreducibleSpace_pullback_specFraction' {O K : Type} [CommRing O] [IsDomain O]
    [Field K] [Algebra O K] [IsFractionRing O K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (toO : X ⟶ Spec (.of O))
    (hdom : toO (genericPoint X) = genericPoint (Spec (.of O))) :
    IrreducibleSpace (pullback toO (Spec.map (CommRingCat.ofHom (algebraMap O K))) : Scheme.{0}) := by
  let ιK := Spec.map (CommRingCat.ofHom (algebraMap O K))
  have : IsPreimmersion ιK := IsPreimmersion.of_isLocalization (nonZeroDivisors O)
  obtain ⟨ξ₀, hξ₀⟩ : genericPoint X ∈ Set.range (pullback.fst toO ιK) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨genericPoint _, (hdom.trans (specMap_genericPoint' _ (IsFractionRing.injective O K)).symm).symm⟩
  refine { isPreirreducible_univ := ?_, toNonempty := ⟨ξ₀⟩ }
  rw [show (Set.univ : Set _) = closure {ξ₀} from (Set.eq_univ_iff_forall.mpr fun z ↦ by
    rw [← specializes_iff_mem_closure, ← (pullback.fst toO ιK).isEmbedding.isInducing.specializes_iff,
      hξ₀]
    exact genericPoint_specializes _).symm]
  exact isPreirreducible_singleton.closure

lemma topologicalKrullDim_pullback_eq_of_isPullback' {O O' K K' : Type} [CommRing O]
    [IsDomain O] [CommRing O'] [IsDomain O'] [Field K] [Algebra O K] [IsFractionRing O K]
    [Field K'] [Algebra O' K'] [IsFractionRing O' K'] {X Y : Scheme.{0}}
    {p : X ⟶ Y} {toY : Y ⟶ Spec (.of O)} {toX : X ⟶ Spec (.of O')} (f : O →+* O')
    (hf : Function.Injective f)
    (hpb : IsPullback p toX toY (Spec.map (CommRingCat.ofHom f))) [LocallyOfFiniteType toY] :
    topologicalKrullDim
        (pullback toX (Spec.map (CommRingCat.ofHom (algebraMap O' K'))) : Scheme.{0}) =
      topologicalKrullDim
        (pullback toY (Spec.map (CommRingCat.ofHom (algebraMap O K))) : Scheme.{0}) := by
  let fK := Spec.map (CommRingCat.ofHom (algebraMap O K))
  let fK' := Spec.map (CommRingCat.ofHom (algebraMap O' K'))
  let φK : K →+* K' := IsFractionRing.lift (g := (algebraMap O' K').comp f)
    ((IsFractionRing.injective O' K').comp hf)
  let _ : Algebra K K' := φK.toAlgebra
  let gK := Spec.map (CommRingCat.ofHom φK)
  have hfac : fK' ≫ Spec.map (CommRingCat.ofHom f) = gK ≫ fK := by
    have h_ring : (algebraMap O' K').comp f = φK.comp (algebraMap O K) := RingHom.ext fun x ↦
      (IsFractionRing.lift_algebraMap (g := (algebraMap O' K').comp f)
        ((IsFractionRing.injective O' K').comp hf) x).symm
    dsimp only [fK, fK', gK]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun h ↦ Spec.map (CommRingCat.ofHom h)) h_ring
  have hpb_tot : IsPullback (pullback.snd toX fK') (pullback.fst toX fK' ≫ p) (gK ≫ fK) toY := by
    rw [← hfac]; exact (IsPullback.of_hasPullback toX fK').flip.paste_vert hpb.flip
  let l := pullback.lift (pullback.fst toX fK' ≫ p) (pullback.snd toX fK' ≫ gK)
    (by rw [Category.assoc, hpb.w, ← Category.assoc, pullback.condition, Category.assoc, hfac,
      Category.assoc])
  have hpb_tot' : IsPullback (l ≫ pullback.fst toY fK) (pullback.snd toX fK') toY (gK ≫ fK) := by
    dsimp only [l]; rw [pullback.lift_fst]; exact hpb_tot.flip
  have _ : LocallyOfFiniteType (pullback.snd toY fK) := inferInstance
  exact topologicalKrullDim_eq_of_isPullback_Spec_map_of_field
    (IsPullback.of_right hpb_tot' (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback toY fK))

end GenericDimHelpers

section UncondDimBound

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Unconditional generic-fiber Krull dimension bound `≤ [F : ℚ]` on `orbitBaseScheme M 𝔫 c₀`. -/
theorem topologicalKrullDim_pullback_orbitBase_le (hg : 2 ≤ Module.finrank ℚ F)
    (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    topologicalKrullDim (pullback (orbitBaseBase M 𝔫 c₀)
      (Spec.map (CommRingCat.ofHom (algebraMap M.OGlob M.KGlob))) : Scheme.{0}) ≤
      (Module.finrank ℚ F : WithBot ℕ∞) := by
  let _ : IsDomain M.OGlob := M.isDomain_OGlob
  let Z := orbitBaseScheme M 𝔫 c₀
  let _ : AlgebraicGeometry.IsIntegral Z := isIntegral_orbitBaseScheme M 𝔫 c₀
  have _ : IsProper (orbitBaseBase M 𝔫 c₀) := isProper_orbitBaseBase M 𝔫 c₀
  have _ : LocallyOfFiniteType (orbitBaseBase M 𝔫 c₀) := inferInstance
  let j₀ : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫 := (1, Quotient.mk'' 1)
  let g_std := (orbitElem M 𝔫 c₀ j₀.1 j₀.2)⁻¹
  have hg_std : g_std ∈ GL2Plus F := inv_mem (orbitElem_mem_GL2Plus M 𝔫 c₀ j₀.1 j₀.2)
  let cp := (exists_orbitCuspParams M 𝔫 c₀ (fun k ↦ isPUnramCuspMat_orbitElem_mul_inv M 𝔫 c₀ k j₀)).some
  obtain ⟨core⟩ := exists_orbitK1QExpCoreData M 𝔫 c₀ hg_std cp
  obtain ⟨chZ⟩ := exists_orbitBaseChartGenData M 𝔫 c₀ core.ch.τ₀
  let _ : Nonempty chZ.W_Z :=
    ⟨⟨((orbitBaseClosure M 𝔫 c₀).point core.ch.τ₀).left specCPt, chZ.hW_Z_pt trivial⟩⟩
  let A_Z := Γ(Z, chZ.W_Z)
  let K_Z := Z.functionField
  let _ : Algebra A_Z K_Z := (Z.germToFunctionField chZ.W_Z).hom.toAlgebra
  have _ : IsFractionRing A_Z K_Z := functionField_isFractionRing_of_isAffineOpen Z chZ.W_Z chZ.hW_Z_aff
  have _ : IsDomain A_Z := (Z.germToFunctionField_injective chZ.W_Z).isDomain _
  let fK := Spec.map (CommRingCat.ofHom (algebraMap M.OGlob M.KGlob))
  let Z_K : Scheme.{0} := pullback (orbitBaseBase M 𝔫 c₀) fK
  have hdom_Z : IsDominant (orbitBaseBase M 𝔫 c₀) := by
    refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset (closure_mono ?_)
      (genericPoint_spec (Spec (.of M.OGlob))))⟩
    intro _ hx
    rw [Set.mem_singleton_iff] at hx; subst hx
    refine ⟨((orbitBaseClosure M 𝔫 c₀).point core.ch.τ₀).left specCPt, ?_⟩
    change (((orbitBaseClosure M 𝔫 c₀).point core.ch.τ₀).left ≫ orbitBaseBase M 𝔫 c₀) specCPt = _
    rw [Over.w ((orbitBaseClosure M 𝔫 c₀).point core.ch.τ₀),
      Subsingleton.elim specCPt (genericPoint (Spec (.of ℂ)))]
    exact specMap_genericPoint' M.ιO M.hιO
  have _ : IrreducibleSpace Z_K :=
    irreducibleSpace_pullback_specFraction' (orbitBaseBase M 𝔫 c₀) (dominant_genericPoint' _)
  let W_Z_K : Z_K.Opens := pullback.fst (orbitBaseBase M 𝔫 c₀) fK ⁻¹ᵁ chZ.W_Z
  have hW_ne : (W_Z_K : Set Z_K).Nonempty := by
    have : IsPreimmersion fK := IsPreimmersion.of_isLocalization (nonZeroDivisors M.OGlob)
    obtain ⟨ξ, hξ⟩ : genericPoint Z ∈ Set.range (pullback.fst (orbitBaseBase M 𝔫 c₀) fK) := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨genericPoint _, ((dominant_genericPoint' _).trans
        (specMap_genericPoint' _ (IsFractionRing.injective M.OGlob M.KGlob)).symm).symm⟩
    refine ⟨ξ, ?_⟩; change pullback.fst (orbitBaseBase M 𝔫 c₀) fK ξ ∈ chZ.W_Z
    rw [hξ]; exact (genericPoint_specializes _).mem_open chZ.W_Z.isOpen
      (chZ.hW_Z_pt (x := specCPt) trivial)
  let _ : Nonempty W_Z_K := hW_ne.to_subtype
  have hdim_eq_W : topologicalKrullDim Z_K = topologicalKrullDim W_Z_K :=
    (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType (pullback.snd _ fK)
      W_Z_K.ι.isOpenEmbedding).symm
  let _ : Algebra M.OGlob A_Z :=
    ((Scheme.ΓSpecIso (.of M.OGlob)).inv ≫ (orbitBaseBase M 𝔫 c₀).appLE ⊤ chZ.W_Z (fun _ _ ↦ trivial)).hom.toAlgebra
  have hφ_Z : Spec.map (CommRingCat.ofHom (algebraMap M.OGlob A_Z)) =
      chZ.hW_Z_aff.fromSpec ≫ orbitBaseBase M 𝔫 c₀ := by
    rw [← chZ.hW_Z_aff.isoSpec_inv_ι]
    apply AlgebraicGeometry.ext_to_Spec
    change (Scheme.ΓSpecIso (.of M.OGlob)).inv ≫
        (Spec.map (CommRingCat.ofHom (algebraMap M.OGlob A_Z))).appTop =
      (Scheme.ΓSpecIso (.of M.OGlob)).inv ≫
        ((chZ.hW_Z_aff.isoSpec.inv ≫ chZ.W_Z.ι) ≫ orbitBaseBase M 𝔫 c₀).appTop
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, chZ.hW_Z_aff.isoSpec_inv_appTop,
      ← Scheme.ΓSpecIso_inv_naturality]
    simp only [← Category.assoc]
    congr 1; apply CommRingCat.hom_ext; ext c
    change Z.presheaf.map (homOfLE (by simp : chZ.W_Z ≤ _)).op
        ((orbitBaseBase M 𝔫 c₀).appTop ((Scheme.ΓSpecIso (.of M.OGlob)).inv c)) =
      (Z.presheaf.map (homOfLE (x := chZ.W_Z.ι ''ᵁ ⊤) le_top).op ≫
        Z.presheaf.map (eqToHom chZ.W_Z.ι_image_top.symm).op)
          ((orbitBaseBase M 𝔫 c₀).appTop ((Scheme.ΓSpecIso (.of M.OGlob)).inv c))
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  have _ : LocallyOfFiniteType (chZ.hW_Z_aff.fromSpec ≫ orbitBaseBase M 𝔫 c₀) := inferInstance
  have _ : Algebra.FiniteType M.OGlob A_Z :=
    RingHom.finiteType_algebraMap.mp <| (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (hφ_Z ▸ inferInstance)
  let A_K := Localization (Algebra.algebraMapSubmonoid A_Z M.OGlob⁰)
  have hA_Z_inj : Function.Injective (algebraMap M.OGlob A_Z) := by
    intro r₁ r₂ hr
    have heq : (algebraMap M.OGlob A_Z) (r₁ - r₂) = 0 := by rw [map_sub, hr, sub_self]
    have hdom_W : IsDominant (chZ.hW_Z_aff.fromSpec ≫ orbitBaseBase M 𝔫 c₀) := by
      have : IsOpenImmersion chZ.hW_Z_aff.fromSpec := by rw [← chZ.hW_Z_aff.isoSpec_inv_ι]; infer_instance
      let w₀ := Classical.arbitrary chZ.W_Z
      have h1 : IsDominant chZ.hW_Z_aff.fromSpec :=
        ⟨IsOpen.dense chZ.hW_Z_aff.fromSpec.isOpenEmbedding.isOpen_range
          ⟨w₀.1, by change w₀.1 ∈ chZ.hW_Z_aff.fromSpec.opensRange
                    rw [chZ.hW_Z_aff.opensRange_fromSpec]; exact w₀.2⟩⟩
      exact ⟨hdom_Z.denseRange.comp h1.denseRange (orbitBaseBase M 𝔫 c₀).continuous⟩
    have hker := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mp
      (by rwa [hφ_Z] : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap M.OGlob A_Z)))).denseRange
    exact sub_eq_zero.mp (IsReduced.eq_zero _ (hker (by simp [heq])))
  have _ : IsDomain A_K := IsLocalization.isDomain_localization fun _ h ↦ by
    obtain ⟨o, ho, hx⟩ := h
    exact hx ▸ mem_nonZeroDivisors_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero ho
      (hA_Z_inj (h0.trans (map_zero _).symm))
  have hdim_Z : topologicalKrullDim Z_K = ringKrullDim A_K := by
    rw [hdim_eq_W]
    have hpb_W := (isPullback_morphismRestrict (pullback.fst (orbitBaseBase M 𝔫 c₀) fK) chZ.W_Z).paste_vert
      (IsPullback.of_hasPullback (orbitBaseBase M 𝔫 c₀) fK)
    have hcomm : chZ.W_Z.ι ≫ orbitBaseBase M 𝔫 c₀ =
        chZ.hW_Z_aff.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap M.OGlob A_Z)) := by
      rw [hφ_Z, ← chZ.hW_Z_aff.isoSpec_inv_ι, ← Category.assoc, ← Category.assoc,
        Iso.hom_inv_id, Category.id_comp]
    let e_iso : pullback (chZ.hW_Z_aff.isoSpec.hom ≫
          Spec.map (CommRingCat.ofHom (algebraMap M.OGlob A_Z))) fK ≅
        pullback (Spec.map (CommRingCat.ofHom (algebraMap M.OGlob A_Z))) fK :=
      { hom := pullback.lift (pullback.fst _ _ ≫ chZ.hW_Z_aff.isoSpec.hom) (pullback.snd _ _)
          (by rw [Category.assoc, pullback.condition])
        inv := pullback.lift (pullback.fst _ _ ≫ chZ.hW_Z_aff.isoSpec.inv) (pullback.snd _ _)
          (by rw [Category.assoc, ← Category.assoc chZ.hW_Z_aff.isoSpec.inv, Iso.inv_hom_id,
            Category.id_comp, pullback.condition])
        hom_inv_id := by apply pullback.hom_ext <;> simp [Category.assoc]
        inv_hom_id := by apply pullback.hom_ext <;> simp [Category.assoc] }
    let e_w : W_Z_K.toScheme ≅ Spec (.of (A_Z ⊗[M.OGlob] M.KGlob)) :=
      hpb_W.isoPullback ≪≫ pullback.congrHom hcomm rfl ≪≫ e_iso ≪≫ pullbackSpecIso M.OGlob A_Z M.KGlob
    rw [e_w.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq, topologicalKrullDim_Spec]
    exact ringKrullDim_eq_of_ringEquiv
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : A_Z ≃ₐ[M.OGlob] A_Z)
        (IsLocalization.algEquiv M.OGlob⁰ (Localization M.OGlob⁰) M.KGlob).symm).toRingEquiv.trans
        (Localization.tensorLeftAlgEquiv M.OGlob⁰ A_Z).toRingEquiv)
  let A_ten := M.KGlob ⊗[M.OGlob] A_Z
  let e_ten : A_K ≃+* A_ten :=
    (((Algebra.TensorProduct.congr (AlgEquiv.refl : A_Z ≃ₐ[M.OGlob] A_Z)
        (IsLocalization.algEquiv M.OGlob⁰ (Localization M.OGlob⁰) M.KGlob).symm).toRingEquiv.trans
      (Localization.tensorLeftAlgEquiv M.OGlob⁰ A_Z).toRingEquiv).symm).trans
      (Algebra.TensorProduct.comm M.OGlob A_Z M.KGlob).toRingEquiv
  have _ : IsDomain A_ten :=
    @IsDomain.mk A_ten _ (e_ten.symm.injective.isCancelMulZero _ (map_zero _) (map_mul _))
      e_ten.injective.nontrivial
  have hdim_ten : topologicalKrullDim Z_K = ringKrullDim A_ten :=
    hdim_Z.trans (ringKrullDim_eq_of_ringEquiv e_ten)
  let _ : Algebra M.KGlob K_Z := (orbitBaseConstHom M 𝔫 c₀).toAlgebra
  let _ : Algebra M.OGlob K_Z := ((orbitBaseConstHom M 𝔫 c₀).comp (algebraMap M.OGlob M.KGlob)).toAlgebra
  have _ : IsScalarTower M.OGlob M.KGlob K_Z := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower M.OGlob A_Z K_Z := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change (orbitBaseConstHom M 𝔫 c₀) (algebraMap M.OGlob M.KGlob r) =
      (Z.germToFunctionField chZ.W_Z).hom ((orbitBaseBase M 𝔫 c₀).appLE ⊤ chZ.W_Z
        (fun _ _ ↦ trivial) ((Scheme.ΓSpecIso (.of M.OGlob)).inv r))
    rw [orbitBaseConstHom, schemeConstFieldHom_algebraMap]
    exact (ConcreteCategory.congr_hom (Z.presheaf.germ_res (homOfLE (by simp : chZ.W_Z ≤ ⊤))
      (genericPoint Z) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem chZ.W_Z))
      ((orbitBaseBase M 𝔫 c₀).app ⊤ ((Scheme.ΓSpecIso (.of M.OGlob)).inv r))).symm
  let f_KA_O := Algebra.TensorProduct.lift
    ((Algebra.ofId M.KGlob K_Z).restrictScalars M.OGlob)
    ((Algebra.ofId A_Z K_Z).restrictScalars M.OGlob) (fun _ _ ↦ Commute.all _ _)
  let f_KA : A_ten →ₐ[M.KGlob] K_Z :=
    { f_KA_O with
      commutes' := fun k ↦ by
        change f_KA_O (k ⊗ₜ[M.OGlob] 1) = algebraMap M.KGlob K_Z k
        simp [f_KA_O] }
  have hf_KA_inj : Function.Injective f_KA := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, s_sub⟩, hmk⟩ := IsLocalization.mk'_surjective
      (Algebra.algebraMapSubmonoid A_Z M.OGlob⁰) (e_ten.symm x)
    obtain ⟨o, ho, hso⟩ := s_sub.2
    have he_ten_map (b : A_Z) : e_ten (algebraMap A_Z A_K b) = (1 : M.KGlob) ⊗ₜ[M.OGlob] b := by
      have hloc : (Localization.tensorLeftAlgEquiv M.OGlob⁰ A_Z) (b ⊗ₜ[M.OGlob] 1) =
          algebraMap A_Z A_K b :=
        (Localization.tensorLeftAlgEquiv M.OGlob⁰ A_Z).commutes b
      change (Algebra.TensorProduct.comm M.OGlob A_Z M.KGlob)
        ((Algebra.TensorProduct.congr AlgEquiv.refl
            (IsLocalization.algEquiv M.OGlob⁰ (Localization M.OGlob⁰) M.KGlob).symm).symm
          ((Localization.tensorLeftAlgEquiv M.OGlob⁰ A_Z).symm (algebraMap A_Z A_K b))) = _
      rw [← hloc, AlgEquiv.symm_apply_apply]; simp
    have hmul_ten : (algebraMap M.OGlob M.KGlob o) • x = (1 : M.KGlob) ⊗ₜ[M.OGlob] a := by
      apply e_ten.symm.injective
      have h1 : e_ten.symm ((algebraMap M.OGlob M.KGlob o) • x) =
          algebraMap M.OGlob A_K o * e_ten.symm x := by
        have h_eq : algebraMap M.KGlob A_ten (algebraMap M.OGlob M.KGlob o) =
            e_ten (algebraMap M.OGlob A_K o) := by
          change (algebraMap M.OGlob M.KGlob o) ⊗ₜ[M.OGlob] (1 : A_Z) =
            e_ten (algebraMap A_Z A_K (algebraMap M.OGlob A_Z o))
          rw [he_ten_map, ← mul_one (algebraMap M.OGlob M.KGlob o), ← Algebra.smul_def,
            TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        rw [Algebra.smul_def, h_eq, map_mul, RingEquiv.symm_apply_apply]
      rw [h1, ← hmk, show algebraMap M.OGlob A_K o = algebraMap A_Z A_K s_sub.1 from hso ▸ rfl,
        IsLocalization.mul_mk'_eq_mk'_of_mul, show s_sub.1 * a = a * s_sub.1 from mul_comm _ _,
        IsLocalization.mk'_mul_cancel_right]
      exact (e_ten.symm_apply_eq.mpr (he_ten_map a).symm).symm
    have h0_a : (Z.germToFunctionField chZ.W_Z).hom a = 0 := by
      have hf1 := congrArg f_KA hmul_ten
      rw [map_smul, hx, smul_zero] at hf1
      change 0 = f_KA_O ((1 : M.KGlob) ⊗ₜ[M.OGlob] a) at hf1
      simp only [f_KA_O, Algebra.TensorProduct.lift_tmul, AlgHom.coe_restrictScalars',
        Algebra.ofId_apply, map_one, one_mul] at hf1
      exact hf1.symm
    have ha0 : a = 0 := Z.germToFunctionField_injective chZ.W_Z (h0_a.trans (map_zero _).symm)
    dsimp only at hmk
    rw [ha0, IsLocalization.mk'_zero] at hmk
    exact e_ten.symm.injective (hmk.symm.trans (map_zero _).symm)
  let s_gen : Set A_ten := Set.range fun t ↦ (1 : M.KGlob) ⊗ₜ[M.OGlob] chZ.s t
  have h_adj : Algebra.adjoin M.KGlob s_gen = ⊤ := by
    rw [eq_top_iff]; intro x _
    refine TensorProduct.inductionOn x (fun k a ↦ ?_) (fun _ _ hx hy ↦ add_mem hx hy)
    rw [show k ⊗ₜ[M.OGlob] a = k • ((1 : M.KGlob) ⊗ₜ[M.OGlob] a) by simp [TensorProduct.smul_tmul']]
    refine Subalgebra.smul_mem _ ?_ k
    have ha_mem : a ∈ Algebra.adjoin M.OGlob (Set.range chZ.s) := by rw [chZ.hs_adjoin]; trivial
    refine Algebra.adjoin_induction (fun y hy ↦ ?_) (fun r ↦ ?_)
      (fun _ _ _ _ hx hy ↦ by
        change (1 : M.KGlob) ⊗ₜ[M.OGlob] (_ + _) ∈ _
        rw [TensorProduct.tmul_add]; exact add_mem hx hy)
      (fun _ _ _ _ hx hy ↦ by
        change (1 : M.KGlob) ⊗ₜ[M.OGlob] (_ * _) ∈ _
        rw [show (1 : M.KGlob) ⊗ₜ[M.OGlob] (_ * _) =
            ((1 : M.KGlob) ⊗ₜ[M.OGlob] _) * ((1 : M.KGlob) ⊗ₜ[M.OGlob] _) from by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
        exact mul_mem hx hy)
      ha_mem
    · obtain ⟨t, rfl⟩ := hy
      exact Algebra.subset_adjoin ⟨t, rfl⟩
    · rw [show (1 : M.KGlob) ⊗ₜ[M.OGlob] algebraMap M.OGlob A_Z r =
        algebraMap M.KGlob A_ten (algebraMap M.OGlob M.KGlob r) by
          change (1 : M.KGlob) ⊗ₜ[M.OGlob] algebraMap M.OGlob A_Z r =
            (algebraMap M.OGlob M.KGlob r) ⊗ₜ[M.OGlob] 1
          rw [← mul_one (algebraMap M.OGlob M.KGlob r), ← Algebra.smul_def,
            TensorProduct.smul_tmul, Algebra.smul_def, mul_one]]
      exact algebraMap_mem _ _
  have _ : Nontrivial A_ten := e_ten.injective.nontrivial
  have _ : FaithfulSMul M.KGlob A_ten := (faithfulSMul_iff_algebraMap_injective M.KGlob A_ten).mpr
    fun x y hxy ↦ (algebraMap M.KGlob K_Z).injective (by
      rw [← AlgHom.commutes f_KA x, ← AlgHom.commutes f_KA y, hxy])
  have _ : Algebra.IsAlgebraic (Algebra.adjoin M.KGlob s_gen) A_ten :=
    ⟨fun x ↦ ⟨Polynomial.X - Polynomial.C ⟨x, h_adj.symm ▸ Algebra.mem_top⟩,
      Polynomial.X_sub_C_ne_zero _, by simp⟩⟩
  obtain ⟨u, hu_sub, hu_tb⟩ := exists_isTranscendenceBasis_subset (R := M.KGlob) s_gen
  have hu_fin : u.Finite := (Set.finite_range _).subset hu_sub
  let _ : Fintype u := hu_fin.fintype
  choose idx hidx using fun x : u ↦ hu_sub x.2
  have hidx_inj : Function.Injective idx := fun x y hxy ↦ Subtype.ext <| by
    have := congrArg (fun t ↦ (1 : M.KGlob) ⊗ₜ[M.OGlob] chZ.s t) hxy
    exact (hidx x).symm.trans (this.trans (hidx y))
  let s₀ : Finset (Σ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, OrbitBaseFactorType M 𝔫 c₀ j.2) :=
    Finset.univ.image idx
  have hind_s₀ : AlgebraicIndependent M.KGlob
      (fun t : s₀ ↦ (Z.germToFunctionField chZ.W_Z).hom (chZ.s t.1)) := by
    let e_u : u ≃ s₀ := Equiv.ofBijective (fun x ↦ ⟨idx x, Finset.mem_image_of_mem idx (Finset.mem_univ x)⟩)
      ⟨fun x y hxy ↦ hidx_inj (congrArg Subtype.val hxy),
       fun ⟨t, ht⟩ ↦ let ⟨x, _, hx⟩ := Finset.mem_image.mp ht; ⟨x, Subtype.ext hx⟩⟩
    have hcomp : (fun t : s₀ ↦ (Z.germToFunctionField chZ.W_Z).hom (chZ.s t.1)) ∘ e_u =
        (fun x : u ↦ f_KA x.1) := by
      ext x; dsimp only [Function.comp_apply, e_u, Equiv.ofBijective_apply]
      rw [← hidx x]
      change (Z.germToFunctionField chZ.W_Z).hom (chZ.s (idx x)) =
        f_KA_O ((1 : M.KGlob) ⊗ₜ[M.OGlob] chZ.s (idx x))
      simp [f_KA_O]; rfl
    exact (algebraicIndependent_equiv' e_u hcomp).mp (hu_tb.1.map' hf_KA_inj)
  have hs₀_le := card_le_of_algIndep_orbitBaseChart hg M 𝔫 c₀ j₀ cp core chZ s₀ hind_s₀
  have hu_card : Fintype.card u ≤ Module.finrank ℚ F := by
    rw [← Finset.card_univ, ← Finset.card_image_of_injective Finset.univ hidx_inj]; exact hs₀_le
  have htr_le : (Algebra.trdeg M.KGlob A_ten).toNat ≤ Module.finrank ℚ F := by
    have hck := hu_tb.cardinalMk_eq_trdeg
    rw [Cardinal.mk_fintype] at hck
    rw [← hck, Cardinal.toNat_natCast]
    exact hu_card
  rw [hdim_ten, TauCeti.ringKrullDim_eq_toNat_trdeg M.KGlob A_ten]
  exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr htr_le)

end UncondDimBound

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
