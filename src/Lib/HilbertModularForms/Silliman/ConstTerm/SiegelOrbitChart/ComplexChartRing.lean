module

public import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactBaseChange
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.UnramifiedOrbitCover
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.FormalCuspChartTransfer
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrGeom
public import Lib.HilbertModularForms.Silliman.ConstTerm.PullbackAffineSections
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.SiegelAlgebraicity
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.YOrbDimBound
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.Integrality
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.Main
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.UncondDimBound
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits NumberField NumberField.InfinitePlace Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn
open scoped nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section ComplexChartRingAux

private lemma topologicalKrullDim_le_of_isIntegralHom_aux {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsIntegralHom f] : topologicalKrullDim X ≤ topologicalKrullDim Y := by
  let U : Y.affineOpens → X.Opens := fun V ↦ f ⁻¹ᵁ V.1
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding (fun V ↦ (U V).ι)
    (fun V ↦ (U V).ι.isOpenEmbedding) fun x ↦ by
      obtain ⟨V, hV, hxV, _⟩ := exists_isAffineOpen_mem_and_subset
        (U := (⊤ : Y.Opens)) (TopologicalSpace.Opens.mem_top (f x))
      exact ⟨⟨V, hV⟩, ⟨x, hxV⟩, rfl⟩]
  refine iSup_le fun V ↦ ?_
  have hUV : IsAffineOpen (U V) := V.2.preimage f
  let _ : Algebra Γ(Y, V.1) Γ(X, f ⁻¹ᵁ V.1) := (f.app V.1).hom.toAlgebra
  have _ : Algebra.IsIntegral Γ(Y, V.1) Γ(X, f ⁻¹ᵁ V.1) := ⟨f.isIntegral_app V.1 V.2⟩
  have hdim_X : topologicalKrullDim (U V).toScheme = ringKrullDim Γ(X, f ⁻¹ᵁ V.1) := by
    rw [hUV.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq, topologicalKrullDim_Spec]
  have hdim_Y : ringKrullDim Γ(Y, V.1) = topologicalKrullDim V.1.toScheme := by
    rw [V.2.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq, topologicalKrullDim_Spec]
  rw [hdim_X]
  refine (@TauCeti.ringKrullDim_le_of_isIntegral Γ(Y, V.1) Γ(X, f ⁻¹ᵁ V.1) _ _ _ _).trans ?_
  rw [hdim_Y]
  exact V.1.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le

def baseHom_aux (O' : Type) [CommRing O'] (φ : FractionRing O' →+* ℂ) : O' →+* ℂ :=
  φ.comp (algebraMap O' (FractionRing O'))

private lemma baseHom_inj_aux (O' : Type) [CommRing O'] [IsDomain O'] (φ : FractionRing O' →+* ℂ) :
    Function.Injective (baseHom_aux O' φ) :=
  φ.injective.comp (IsFractionRing.injective O' (FractionRing O'))

abbrev baseComplexScheme_aux (O' : Type) [CommRing O'] {Y : Scheme.{0}}
    (toBase : Y ⟶ Spec (.of O')) (φ : FractionRing O' →+* ℂ) : Scheme.{0} :=
  pullback toBase (Spec.map (CommRingCat.ofHom (baseHom_aux O' φ)))

def baseComplexIsoGlob_aux {O_glob O_unr : Type} [CommRing O_glob] [CommRing O_unr]
    (toUnr : O_glob →+* O_unr) {Y_glob : Scheme.{0}} (toBase_glob : Y_glob ⟶ Spec (.of O_glob))
    (φ : FractionRing O_unr →+* ℂ) :
    baseComplexScheme_aux O_unr (pullback.snd toBase_glob (Spec.map (CommRingCat.ofHom toUnr))) φ ≅
      pullback toBase_glob (Spec.map (CommRingCat.ofHom ((baseHom_aux O_unr φ).comp toUnr))) :=
  let fC := Spec.map (CommRingCat.ofHom (baseHom_aux O_unr φ))
  let fU := Spec.map (CommRingCat.ofHom toUnr)
  let hfac : fC ≫ fU = Spec.map (CommRingCat.ofHom ((baseHom_aux O_unr φ).comp toUnr)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  (pullbackLeftPullbackSndIso toBase_glob fU fC) ≪≫ (pullback.congrHom rfl hfac)

private lemma isIntegral_baseComplex_aux {O_glob O_unr : Type} [CommRing O_glob] [IsDomain O_glob]
    [CharZero O_glob] [CommRing O_unr] (toUnr : O_glob →+* O_unr) (htoUnr_inj : Function.Injective toUnr)
    {Y_glob : Scheme.{0}} (toBase_glob : Y_glob ⟶ Spec (.of O_glob))
    [Flat toBase_glob] [IsNormalScheme Y_glob] [LocallyOfFiniteType toBase_glob]
    (hgc : GeometricallyConnected
      (pullback.snd toBase_glob (Spec.map (CommRingCat.ofHom (algebraMap O_glob (FractionRing O_glob))))))
    (φ : FractionRing O_unr →+* ℂ) (hφO_inj : Function.Injective (baseHom_aux O_unr φ)) :
    AlgebraicGeometry.IsIntegral
      (baseComplexScheme_aux O_unr (pullback.snd toBase_glob (Spec.map (CommRingCat.ofHom toUnr))) φ) := by
  let ιC := (baseHom_aux O_unr φ).comp toUnr
  have hιC_inj : Function.Injective ιC := hφO_inj.comp htoUnr_inj
  have _ : Flat (pullback.snd toBase_glob (Spec.map (CommRingCat.ofHom ιC))) := inferInstance
  have _ : IsNormalScheme (pullback toBase_glob (Spec.map (CommRingCat.ofHom ιC))) :=
    (isNormalScheme_and_locallyNoetherian_complexBaseChange toBase_glob ιC hιC_inj).1
  have _ : AlgebraicGeometry.IsIntegral (pullback toBase_glob (Spec.map (CommRingCat.ofHom ιC))) :=
    isIntegral_pullback_of_geometricallyConnected_genericFiber ιC hιC_inj toBase_glob hgc
  let iso := baseComplexIsoGlob_aux toUnr toBase_glob φ
  have _ : Nonempty (baseComplexScheme_aux O_unr (pullback.snd toBase_glob (Spec.map (CommRingCat.ofHom toUnr))) φ) :=
    (inferInstance : Nonempty _).map iso.inv
  exact isIntegral_of_isOpenImmersion iso.hom

private lemma topologicalKrullDim_baseComplex_le_aux {O_glob O_unr KGlob : Type}
    [CommRing O_glob] [IsDomain O_glob] [Field KGlob] [Algebra O_glob KGlob]
    [IsFractionRing O_glob KGlob] [CommRing O_unr] [IsDomain O_unr]
    (toUnr : O_glob →+* O_unr) (htoUnr_inj : Function.Injective toUnr)
    {Y_glob B_glob : Scheme.{0}} (toB : Y_glob ⟶ B_glob) [IsFinite toB]
    (B_base : B_glob ⟶ Spec (.of O_glob)) [IsProper B_base]
    (toBase_glob : Y_glob ⟶ Spec (.of O_glob)) (hcomp : toBase_glob = toB ≫ B_base) [IsProper toBase_glob]
    {g : WithBot ℕ∞}
    (hdim_B : topologicalKrullDim (pullback B_base (Spec.map (CommRingCat.ofHom (algebraMap O_glob KGlob))) : Scheme.{0}) ≤ g)
    (φ : FractionRing O_unr →+* ℂ) (hφO_inj : Function.Injective (baseHom_aux O_unr φ)) :
    topologicalKrullDim
      (baseComplexScheme_aux O_unr (pullback.snd toBase_glob (Spec.map (CommRingCat.ofHom toUnr))) φ) ≤ g := by
  let KUnr := FractionRing O_unr
  let fK_glob := Spec.map (CommRingCat.ofHom (algebraMap O_glob KGlob))
  let fK_unr := Spec.map (CommRingCat.ofHom (algebraMap O_unr KUnr))
  let toBase_unr := pullback.snd toBase_glob (Spec.map (CommRingCat.ofHom toUnr))
  have _ : IsProper toBase_unr := inferInstance
  have hdim_yOrbμ : topologicalKrullDim (pullback toBase_glob fK_glob : Scheme.{0}) ≤ g := by
    let p_K := pullback.map toBase_glob fK_glob B_base fK_glob toB (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, hcomp]) (Category.comp_id _)
    have hpb_pK : IsPullback (pullback.fst toBase_glob fK_glob) p_K toB (pullback.fst B_base fK_glob) := by
      have hbig := (IsPullback.of_hasPullback toBase_glob fK_glob).flip
      rw [← show p_K ≫ pullback.snd B_base fK_glob = pullback.snd toBase_glob fK_glob from by simp [p_K]] at hbig
      have hbig' : IsPullback (p_K ≫ pullback.snd B_base fK_glob) (pullback.fst toBase_glob fK_glob)
          fK_glob (toB ≫ B_base) := hcomp ▸ hbig
      exact (IsPullback.of_right hbig' (by simp [p_K]) (IsPullback.of_hasPullback B_base fK_glob).flip).flip
    have _ : IsFinite p_K := MorphismProperty.of_isPullback hpb_pK inferInstance
    exact (topologicalKrullDim_le_of_isIntegralHom_aux p_K).trans hdim_B
  have hdim_yOrbUnr : topologicalKrullDim (pullback toBase_unr fK_unr : Scheme.{0}) ≤ g := by
    rw [topologicalKrullDim_pullback_eq_of_isPullback' (K := KGlob) (K' := KUnr)
      toUnr htoUnr_inj (IsPullback.of_hasPullback toBase_glob (Spec.map (CommRingCat.ofHom toUnr)))]
    exact hdim_yOrbμ
  let φK_C : KUnr →+* ℂ := IsFractionRing.lift (A := O_unr) (K := KUnr) (L := ℂ) hφO_inj
  let fC := Spec.map (CommRingCat.ofHom φK_C)
  have hfac : Spec.map (CommRingCat.ofHom (baseHom_aux O_unr φ)) = fC ≫ fK_unr := by
    rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; ext x
    change baseHom_aux O_unr φ x = φK_C (algebraMap O_unr KUnr x)
    exact (IsFractionRing.lift_algebraMap hφO_inj x).symm
  let e : baseComplexScheme_aux O_unr toBase_unr φ ≅ pullback (pullback.snd toBase_unr fK_unr) fC :=
    (pullback.congrHom rfl hfac) ≪≫ (pullbackLeftPullbackSndIso toBase_unr fK_unr fC).symm
  have _ : LocallyOfFiniteType (pullback.snd toBase_unr fK_unr) := inferInstance
  let _ : Algebra KUnr ℂ := φK_C.toAlgebra
  have hdim_eq : topologicalKrullDim (baseComplexScheme_aux O_unr toBase_unr φ) =
      topologicalKrullDim (pullback toBase_unr fK_unr : Scheme.{0}) := by
    rw [e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
    exact topologicalKrullDim_eq_of_isPullback_Spec_map_of_field
      (IsPullback.of_hasPullback (pullback.snd toBase_unr fK_unr) (Spec.map (CommRingCat.ofHom φK_C)))
  exact hdim_eq.symm ▸ hdim_yOrbUnr

private lemma chartB_instances_aux {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    {toBase : Y ⟶ Spec (.of O')} [LocallyOfFiniteType toBase]
    (D : FormalCuspChartData (F := F) O' toBase) (φ : FractionRing O' →+* ℂ)
    (hnorm_ℂ : IsNormalScheme (baseComplexScheme_aux O' toBase φ))
    [IsLocallyNoetherian (baseComplexScheme_aux O' toBase φ)]
    (hint_ℂ : AlgebraicGeometry.IsIntegral (baseComplexScheme_aux O' toBase φ))
    (hdim_ℂ : topologicalKrullDim (baseComplexScheme_aux O' toBase φ) ≤ (Module.finrank ℚ F : WithBot ℕ∞)) :
    letI : Algebra O' ℂ := (baseHom_aux O' φ).toAlgebra
    letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
    let B := ℂ ⊗[O'] Γ(Y, D.W)
    IsDomain B ∧ IsIntegrallyClosed B ∧ Algebra.FiniteType ℂ B ∧
      ringKrullDim B ≤ (Module.finrank ℚ F : WithBot ℕ∞) := by
  let φO := baseHom_aux O' φ
  let _ : Algebra O' ℂ := φO.toAlgebra
  let _ : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
  let B := ℂ ⊗[O'] Γ(Y, D.W)
  let Y_ℂ := baseComplexScheme_aux O' toBase φ
  let p₁ := pullback.fst toBase (Spec.map (CommRingCat.ofHom φO))
  let W_ℂ := p₁ ⁻¹ᵁ D.W
  have _ : IsAffineHom p₁ := isAffineHom_bcFst toBase (R' := ℂ)
  have hW_ℂ_aff : IsAffineOpen W_ℂ := D.hW.preimage p₁
  let _ := openAlgebraO toBase D.W
  let _ := bcOpenAlgebraO toBase ℂ W_ℂ
  let e0 := pullbackTensorEquivOfIsAffineOpen toBase (R' := ℂ) D.hW
  let _ : Algebra ℂ Γ(Y_ℂ, W_ℂ) := (toOpenR' toBase ℂ W_ℂ).toAlgebra
  let e_ten : Γ(Y_ℂ, W_ℂ) ≃ₐ[ℂ] B :=
    { e0.symm.toRingEquiv.trans (Algebra.TensorProduct.comm O' Γ(Y, D.W) ℂ).toRingEquiv with
      commutes' := fun c ↦ by
        have h1 : e0.symm (toOpenR' toBase ℂ W_ℂ c) = (1 : Γ(Y, D.W)) ⊗ₜ[O'] c := by
          apply e0.injective; rw [e0.apply_symm_apply]
          exact ((pullbackTensorHom_tmul toBase ℂ D.W 1 c).trans (by rw [map_one, one_mul])).symm
        change (Algebra.TensorProduct.comm O' Γ(Y, D.W) ℂ) (e0.symm (toOpenR' toBase ℂ W_ℂ c)) = c ⊗ₜ[O'] 1
        rw [h1, Algebra.TensorProduct.comm_tmul] }
  have hnt_B : Nontrivial B := by
    let evL : ℂ →ₐ[O'] ℂ := AlgHom.id O' ℂ
    let evR : Γ(Y, D.W) →ₐ[O'] ℂ :=
      { toRingHom := φO.comp D.evalHom
        commutes' := fun r ↦ by
          change φO (D.evalHom (openBaseRingHom toBase D.W r)) = φO r
          rw [D.evalHom_base] }
    exact RingHom.domain_nontrivial (Algebra.TensorProduct.lift evL evR fun _ _ ↦ Commute.all _ _).toRingHom
  have _ : Nontrivial Γ(Y_ℂ, W_ℂ) := RingHom.domain_nontrivial e_ten.toRingHom
  have hW_ℂ_ne : Nonempty W_ℂ := by
    by_contra h
    have hsub : Subsingleton Γ(Y_ℂ, W_ℂ) :=
      CommRingCat.subsingleton_of_isTerminal
        (Y_ℂ.sheaf.isTerminalOfEqEmpty
          (TopologicalSpace.Opens.ext (Set.not_nonempty_iff_eq_empty.mp (Set.nonempty_coe_sort.not.mp h))))
    exact false_of_nontrivial_of_subsingleton Γ(Y_ℂ, W_ℂ)
  have _ : IsDomain Γ(Y_ℂ, W_ℂ) := (Y_ℂ.germToFunctionField_injective W_ℂ).isDomain _
  have _ : IsIntegrallyClosed Γ(Y_ℂ, W_ℂ) := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hW_ℂ_aff
  have hdom_B : IsDomain B := e_ten.symm.injective.isDomain e_ten.symm.toRingHom
  have hint_B : IsIntegrallyClosed B := IsIntegrallyClosed.of_equiv e_ten.toRingEquiv
  have hLFT : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap O' Γ(Y, D.W)))) := by
    have heq : Spec.map (CommRingCat.ofHom (algebraMap O' Γ(Y, D.W))) = D.hW.fromSpec ≫ toBase := by
      rw [← specMap_openBaseRingHom toBase D.hW]; rfl
    rw [heq]; infer_instance
  have hFT_W : Algebra.FiniteType O' Γ(Y, D.W) :=
    RingHom.finiteType_algebraMap.mp <| (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hLFT
  have hFT_B : Algebra.FiniteType ℂ B := Algebra.FiniteType.baseChange ℂ
  have hdim_B : ringKrullDim B ≤ (Module.finrank ℚ F : WithBot ℕ∞) := by
    rw [← ringKrullDim_eq_of_ringEquiv e_ten.toRingEquiv,
      ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(Y_ℂ, W_ℂ)]
    change topologicalKrullDim (Spec Γ(Y_ℂ, W_ℂ)) ≤ _
    rw [← hW_ℂ_aff.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
    exact (W_ℂ.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le).trans hdim_ℂ
  exact ⟨hdom_B, hint_B, hFT_B, hdim_B⟩

end ComplexChartRingAux

section ComplexBaseChange

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

abbrev complexOUnrHom (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (φ : FractionRing U.S.OUnr →+* ℂ) : U.S.OUnr →+* ℂ :=
  baseHom_aux U.S.OUnr φ

lemma complexOUnrHom_injective (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (φ : FractionRing U.S.OUnr →+* ℂ) : Function.Injective (complexOUnrHom U φ) :=
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  baseHom_inj_aux U.S.OUnr φ

abbrev yOrbUnrComplexScheme (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (φ : FractionRing U.S.OUnr →+* ℂ) : Scheme.{0} :=
  baseComplexScheme_aux U.S.OUnr (yOrbUnrBase U 𝔫 o) φ

def yOrbUnrComplexIsoGlob (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (φ : FractionRing U.S.OUnr →+* ℂ) :
    yOrbUnrComplexScheme U 𝔫 o φ ≅
      pullback (yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o))
        (Spec.map (CommRingCat.ofHom ((complexOUnrHom U φ).comp U.S.toUnr))) :=
  baseComplexIsoGlob_aux U.S.toUnr (yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)) φ

lemma isNormalAndNoetherian_yOrbUnrComplexScheme
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (φ : FractionRing U.S.OUnr →+* ℂ) :
    IsNormalScheme (yOrbUnrComplexScheme U 𝔫 o φ) ∧
      IsLocallyNoetherian (yOrbUnrComplexScheme U 𝔫 o φ) :=
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  have _ : IsNormalScheme (yOrbUnr U 𝔫 o) := isNormalScheme_yOrbUnr U 𝔫 o
  have _ : LocallyOfFiniteType (yOrbUnrBase U 𝔫 o) :=
    have := isProper_yOrbUnrBase U 𝔫 o; inferInstance
  isNormalScheme_and_locallyNoetherian_complexBaseChange (yOrbUnrBase U 𝔫 o)
    (complexOUnrHom U φ) (complexOUnrHom_injective U φ)

lemma isIntegral_yOrbUnrComplexScheme
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (φ : FractionRing U.S.OUnr →+* ℂ) :
    AlgebraicGeometry.IsIntegral (yOrbUnrComplexScheme U 𝔫 o φ) :=
  let c₀ := orbitBaseClass 𝔫 o
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  have _ : CharZero U.G.OGlob := U.G.charZero_OGlob
  have _ : Flat (yOrbBaseμ U.G 𝔫 c₀) := flat_yOrbBaseμ U.G 𝔫 c₀
  have _ : IsNormalScheme (yOrbμ U.G 𝔫 c₀) := isNormalScheme_yOrbμ U.G 𝔫 c₀
  have _ : LocallyOfFiniteType (yOrbBaseμ U.G 𝔫 c₀) := locallyOfFiniteType_yOrbBaseμ U.G 𝔫 c₀
  isIntegral_baseComplex_aux U.S.toUnr U.S.toUnr_injective (yOrbBaseμ U.G 𝔫 c₀)
    (geometricallyConnected_yOrbμ_of_constants U.G 𝔫 c₀ (orbitK1ConstantsPropμ U.G 𝔫 c₀))
    φ (complexOUnrHom_injective U φ)

lemma topologicalKrullDim_yOrbUnrComplexScheme_le
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (φ : FractionRing U.S.OUnr →+* ℂ) :
    topologicalKrullDim (yOrbUnrComplexScheme U 𝔫 o φ) ≤ (Module.finrank ℚ F : WithBot ℕ∞) :=
  let c₀ := orbitBaseClass 𝔫 o
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  have _ : IsFractionRing U.G.OGlob U.G.KGlob := inferInstance
  have _ : IsProper (orbitBaseBase U.G 𝔫 c₀) := isProper_orbitBaseBase U.G 𝔫 c₀
  have _ : IsProper (yOrbBaseμ U.G 𝔫 c₀) := isProper_yOrbBaseμ U.G 𝔫 c₀
  have _ : IsFinite (yOrbToBaseμ U.G 𝔫 c₀) := isFinite_yOrbToBaseμ U.G 𝔫 c₀
  topologicalKrullDim_baseComplex_le_aux U.S.toUnr U.S.toUnr_injective (yOrbToBaseμ U.G 𝔫 c₀)
    (orbitBaseBase U.G 𝔫 c₀) (yOrbBaseμ U.G 𝔫 c₀) rfl
    (topologicalKrullDim_pullback_orbitBase_le hg U.G 𝔫 c₀) φ (complexOUnrHom_injective U φ)

end ComplexBaseChange

section ComplexChartAlgebra

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

def ComplexChartB (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫)
    (D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    (φ : FractionRing U.S.OUnr →+* ℂ) : Type :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  letI : Algebra U.S.OUnr ℂ := (complexOUnrHom U φ).toAlgebra
  letI : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
  ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)

lemma chartB_instances
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    (φ : FractionRing U.S.OUnr →+* ℂ) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI : Algebra U.S.OUnr ℂ := (complexOUnrHom U φ).toAlgebra
    letI : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
    let B := ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)
    IsDomain B ∧ IsIntegrallyClosed B ∧ Algebra.FiniteType ℂ B ∧
      ringKrullDim B ≤ (Module.finrank ℚ F : WithBot ℕ∞) :=
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  have _ : LocallyOfFiniteType (yOrbUnrBase U 𝔫 o) :=
    have := isProper_yOrbUnrBase U 𝔫 o; inferInstance
  let hnn := isNormalAndNoetherian_yOrbUnrComplexScheme U 𝔫 o φ
  have _ : IsLocallyNoetherian (yOrbUnrComplexScheme U 𝔫 o φ) := hnn.2
  chartB_instances_aux D φ hnn.1 (isIntegral_yOrbUnrComplexScheme U 𝔫 o φ)
    (topologicalKrullDim_yOrbUnrComplexScheme_le U hg 𝔫 o φ)

end ComplexChartAlgebra

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
