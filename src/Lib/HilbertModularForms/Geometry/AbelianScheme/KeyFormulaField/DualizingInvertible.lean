module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingInvertibleAlg
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingInvertibleLocal
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingSheafBase
public import Lib.HilbertModularForms.Geometry.Crystalline.AuslanderBuchsbaumUFD
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingSheaf
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.RelativeSpec.Adjunction

/-!
# Invertibility of the Relative Dualizing Sheaf `ω^!`

Given a finite surjective morphism `f : B.toScheme ⟶ P` from an abelian variety `B` over `Spec L`
to a smooth integral `Spec L`-scheme `P` such that `pushℰ f` is finite locally free, and any
invertible sheaf `ω` on `P`, proves `isInvertible_dualizingSheaf`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory MonoidalCategory
open Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

private noncomputable def dualModToDualizingSheafLinearEquiv {X P : Scheme.{0}}
    (f : X ⟶ P) (ω : P.Modules) [IsFinite f] [(pushℰ f).IsLocallyFree]
    [(pushℰ f).IsFinitePresentation] [ω.IsQuasicoherent] {U : P.Opens} (hU : IsAffineOpen U)
    (eCoord : Γ(ω, U) ≃ₗ[Γ(P, U)] Γ(P, U)) :
    letI : Algebra Γ(P, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
    DualMod Γ(P, U) Γ(X, f ⁻¹ᵁ U) ≃ₗ[Γ(X, f ⁻¹ᵁ U)] Γ(dualizingSheaf f ω, f ⁻¹ᵁ U) :=
  letI : Algebra Γ(P, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  let eF : Γ(relℱ f ω, U) ≃ DualMod Γ(P, U) Γ(X, f ⁻¹ᵁ U) :=
    Equiv.ofBijective (relFToDualModFun f ω eCoord) (relFToDualModFun_bijective f ω hU eCoord)
  let : IsIso (dualizingComparison f ω) := isIso_dualizingComparison f ω
  let cBij : Function.Bijective ((dualizingComparison f ω).app U) :=
    ConcreteCategory.bijective_of_isIso ((dualizingComparison f ω).app U)
  let g : DualMod Γ(P, U) Γ(X, f ⁻¹ᵁ U) → Γ(dualizingSheaf f ω, f ⁻¹ᵁ U) :=
    fun φ ↦ (dualizingComparison f ω).app U (eF.symm φ)
  have hact_lin : ∀ (a : Γ(X, f ⁻¹ᵁ U)) (φ : DualMod Γ(P, U) Γ(X, f ⁻¹ᵁ U)),
      eF.symm (a • φ) = actFun f ω U a (eF.symm φ) := fun a φ ↦ by
    apply eF.injective
    rw [eF.apply_symm_apply]
    ext b
    change (a • φ).toFun b =
      eCoord ((trℱ f ω).app U (actFun f ω U b (actFun f ω U a (eF.symm φ))))
    rw [actFun_mul, mul_comm b a]
    have hφ : eF (eF.symm φ) = φ := eF.apply_symm_apply φ
    exact (congrArg (fun ψ ↦ ψ.toFun (a * b)) hφ).symm
  LinearEquiv.ofBijective
    { toFun := g
      map_add' := fun φ₁ φ₂ ↦ by
        have hadd : eF.symm (φ₁ + φ₂) = eF.symm φ₁ + eF.symm φ₂ := by
          apply eF.injective
          rw [eF.apply_symm_apply]
          ext b
          change (φ₁ + φ₂).toFun b =
            eCoord ((trℱ f ω).app U (actFun f ω U b (eF.symm φ₁ + eF.symm φ₂)))
          rw [actFun_add_right, map_add, map_add]
          exact congrArg₂ (· + ·)
            (congrArg (fun ψ ↦ ψ.toFun b) (eF.apply_symm_apply φ₁).symm)
            (congrArg (fun ψ ↦ ψ.toFun b) (eF.apply_symm_apply φ₂).symm)
        dsimp only [g]
        rw [hadd, map_add]
        rfl
      map_smul' := fun a φ ↦ by
        dsimp only [g]
        rw [RingHom.id_apply, hact_lin, dualizingComparison_app_actFun] }
    (cBij.comp eF.symm.bijective)

private noncomputable def unitIsoRestrictOfGlobalSectionsIso {X : Scheme.{0}}
    (E : X.Modules) [E.IsQuasicoherent] {W : X.Opens} (hW : IsAffineOpen W)
    (eW : Γ(E, W) ≃ₗ[Γ(X, W)] Γ(X, W)) :
    _root_.SheafOfModules.unit W.toScheme.ringCatSheaf ≅ E.restrict W.ι := by
  let R := Γ(X, W)
  letI : Module.Finite R Γ(E, W) := Module.Finite.equiv eW.symm
  letI : Module.Projective R Γ(E, W) := Module.Projective.of_equiv eW.symm
  have hflf : Scheme.Modules.isFiniteLocallyFree (Spec R)
      ((Scheme.Modules.pullback hW.fromSpec).obj E) :=
    (Scheme.Modules.isFiniteLocallyFree_pullback_fromSpec_iff E hW).mpr ⟨inferInstance, inferInstance⟩
  have hflfR : Scheme.Modules.isFiniteLocallyFree (Spec R) (E.restrict hW.fromSpec) :=
    (Scheme.Modules.isFiniteLocallyFree (Spec R)).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback hW.fromSpec).app E).symm hflf
  let Eflf : FiniteLocallyFreeSheaf (Spec R) := ⟨E.restrict hW.fromSpec, hflfR⟩
  let b : Module.Basis PUnit.{1} R (moduleSpecΓFunctor.obj Eflf.obj) :=
    (Module.Basis.singleton PUnit.{1} R).map ((E.fromSpecSectionsEquiv hW).symm.trans eW).symm
  let isoFreeSpec : E.restrict hW.fromSpec ≅ _root_.SheafOfModules.free PUnit.{1} :=
    ((Scheme.Modules.isFiniteLocallyFree (Spec R)).ι.mapIso
      (FiniteLocallyFreeSheaf.isoFreeOfBasis Eflf b))
  let isoUnitSpec : _root_.SheafOfModules.unit (Spec R).ringCatSheaf ≅ E.restrict hW.fromSpec :=
    (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm ≪≫ isoFreeSpec.symm
  let j := hW.isoSpec.hom
  let isoPbUnit : _root_.SheafOfModules.unit W.toScheme.ringCatSheaf ≅
      (Scheme.Modules.pullback j).obj (_root_.SheafOfModules.unit (Spec R).ringCatSheaf) :=
    (Scheme.Modules.pullbackObjUnitIso j).symm
  let isoERes : (Scheme.Modules.pullback j).obj (E.restrict hW.fromSpec) ≅ E.restrict W.ι :=
    ((Scheme.Modules.restrictFunctorIsoPullback j).symm.app (E.restrict hW.fromSpec)) ≪≫
      ((Scheme.Modules.restrictFunctorComp j hW.fromSpec).symm.app E) ≪≫
      ((Scheme.Modules.restrictFunctorCongr hW.isoSpec_hom_fromSpec).app E)
  exact isoPbUnit ≪≫ (Scheme.Modules.pullback j).mapIso isoUnitSpec ≪≫ isoERes

private lemma isInvertible_dualizingSheaf_point {L : Type} [Field L]
    {P : Scheme.{0}} [P.Over (Spec (.of L))] [IsIntegral P] [Smooth (P ↘ Spec (.of L))]
    {B : AbelianVariety L} (f : B.toScheme ⟶ P) [IsFinite f] [Surjective f]
    [(pushℰ f).IsLocallyFree] [(pushℰ f).IsFinitePresentation]
    (ω : P.Modules) [SheafOfModules.isInvertible P ω] (x : B.toScheme) :
    ∃ W : B.toScheme.Opens, x ∈ W ∧
      Nonempty (_root_.SheafOfModules.unit W.toScheme.ringCatSheaf ≅
        (dualizingSheaf f ω).restrict W.ι) := by
  classical
  let : ω.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isInvertible
  obtain ⟨U₀, eω₀, hxU₀⟩ := Scheme.Modules.exists_mem_trivialization ω (f.base x)
  obtain ⟨U, hU, hxU, hUU₀⟩ := exists_isAffineOpen_mem_and_subset hxU₀
  let eCoord : Γ(ω, U) ≃ₗ[Γ(P, U)] Γ(P, U) := trivializationCoordinate ω eω₀ (homOfLE hUU₀)
  let V := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  have hneU : Nonempty U := ⟨⟨f.base x, hxU⟩⟩
  have hneV : Nonempty V := ⟨⟨x, hxU⟩⟩
  let : Algebra Γ(P, U) Γ(B.toScheme, V) := (f.app U).hom.toAlgebra
  have hdomU : IsDomain Γ(P, U) := IsIntegral.component_integral U
  have hdomV : IsDomain Γ(B.toScheme, V) := IsIntegral.component_integral V
  have hlocN_P : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (P ↘ Spec (.of L))
  have hnoethU : IsNoetherianRing Γ(P, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hnoethV : IsNoetherianRing Γ(B.toScheme, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have hinj : Function.Injective (algebraMap Γ(P, U) Γ(B.toScheme, V)) :=
    injective_app_of_surjective_of_isIntegral f U
  obtain ⟨hfinE, hprojE⟩ := (Scheme.Modules.isFiniteLocallyFree_pullback_fromSpec_iff
    (pushℰ f) hU).mp ⟨inferInstance, inferInstance⟩
  have hfinV : Module.Finite Γ(P, U) Γ(B.toScheme, V) :=
    Module.Finite.equiv (pushℰSectionsLinearEquiv f U)
  have hprojV : Module.Projective Γ(P, U) Γ(B.toScheme, V) :=
    Module.Projective.of_equiv (pushℰSectionsLinearEquiv f U)
  let 𝔮 : Ideal Γ(B.toScheme, V) := (hV.primeIdealOf ⟨x, hxU⟩).asIdeal
  let 𝔭 : Ideal Γ(P, U) := 𝔮.comap (algebraMap Γ(P, U) Γ(B.toScheme, V))
  have h𝔭_eq : 𝔭 = (hU.primeIdealOf ⟨f.base x, hxU⟩).asIdeal := by
    ext r; simp only [𝔭, 𝔮, Ideal.mem_comap, RingHom.algebraMap_toAlgebra]
    rw [← not_iff_not, ← hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hxU⟩,
      ← hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨f.base x, hxU⟩, ← Scheme.preimage_basicOpen]; rfl
  have hUFD_Q : UniqueFactorizationMonoid (Localization.AtPrime 𝔮) := by
    have : IsRegularLocalRing (B.toScheme.presheaf.stalk x) := isRegularLocalRing_stalk_of_smooth B.toOver.hom x
    let : Algebra Γ(B.toScheme, V) (B.toScheme.presheaf.stalk x) :=
      TopCat.Presheaf.algebra_section_stalk B.toScheme.presheaf ⟨x, hxU⟩
    have := hV.isLocalization_stalk ⟨x, hxU⟩
    exact (IsLocalization.algEquiv 𝔮.primeCompl (Localization.AtPrime 𝔮)
      (B.toScheme.presheaf.stalk x)).symm.toMulEquiv.uniqueFactorizationMonoid
      (Crystalline.uniqueFactorizationMonoid_of_isRegularLocalRing _)
  have hUFD_A : UniqueFactorizationMonoid (Localization.AtPrime 𝔭) := by
    have : IsRegularLocalRing (P.presheaf.stalk (f.base x)) :=
      isRegularLocalRing_stalk_of_smooth (P ↘ Spec (.of L)) (f.base x)
    let : Algebra Γ(P, U) (P.presheaf.stalk (f.base x)) :=
      TopCat.Presheaf.algebra_section_stalk P.presheaf ⟨f.base x, hxU⟩
    let 𝔭₀ := (hU.primeIdealOf ⟨f.base x, hxU⟩).asIdeal
    have : IsLocalization 𝔭₀.primeCompl (P.presheaf.stalk (f.base x)) :=
      hU.isLocalization_stalk ⟨f.base x, hxU⟩
    have h𝔭₀ : 𝔭 = 𝔭₀ := h𝔭_eq
    have : IsLocalization 𝔭.primeCompl (P.presheaf.stalk (f.base x)) :=
      { map_units := fun y ↦ IsLocalization.map_units (M := 𝔭₀.primeCompl)
          (P.presheaf.stalk (f.base x)) ⟨y.1, by simpa only [Ideal.mem_primeCompl_iff, ← h𝔭₀] using y.2⟩
        surj := fun z ↦ by
          obtain ⟨⟨a, c⟩, hc⟩ := IsLocalization.surj 𝔭₀.primeCompl z
          exact ⟨⟨a, ⟨c.1, by simpa only [Ideal.mem_primeCompl_iff, h𝔭₀] using c.2⟩⟩, hc⟩
        exists_of_eq := fun h ↦ by
          obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := 𝔭₀.primeCompl) h
          exact ⟨⟨c.1, by simpa only [Ideal.mem_primeCompl_iff, h𝔭₀] using c.2⟩, hc⟩ }
    exact (IsLocalization.algEquiv 𝔭.primeCompl
      (Localization.AtPrime 𝔭) (P.presheaf.stalk (f.base x))).symm.toMulEquiv.uniqueFactorizationMonoid
      (Crystalline.uniqueFactorizationMonoid_of_isRegularLocalRing _)
  obtain ⟨s, hs𝔮, ⟨eLoc⟩⟩ := dualMod_away_equiv_self hinj 𝔮 hUFD_A hUFD_Q
  let W := B.toScheme.basicOpen s
  have hxW : x ∈ W := (hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hxU⟩ s).mpr hs𝔮
  have hW : IsAffineOpen W := hV.basicOpen s
  have hlocW := hV.isLocalization_basicOpen s
  let eD := dualModToDualizingSheafLinearEquiv f ω hU eCoord
  have hlocD := (dualizingSheaf f ω).isLocalizedModule_basicOpenRestrict hV s
  let eLocD : LocalizedModule (Submonoid.powers s) (DualMod Γ(P, U) Γ(B.toScheme, V)) ≃ₗ[Γ(B.toScheme, V)]
      Γ(dualizingSheaf f ω, W) :=
    ((LinearEquiv.ofBijective (LocalizedModule.map (Submonoid.powers s) eD.toLinearMap)
      ⟨LocalizedModule.map_injective _ _ eD.injective,
        LocalizedModule.map_surjective _ _ eD.surjective⟩).restrictScalars Γ(B.toScheme, V)).trans
      (IsLocalizedModule.linearEquiv (.powers s) (LocalizedModule.mkLinearMap _ _)
        ((dualizingSheaf f ω).basicOpenRestrict s))
  let eAlgW := IsLocalization.algEquiv (.powers s) (Localization.Away s) Γ(B.toScheme, W)
  let eBV : Γ(dualizingSheaf f ω, W) ≃ₗ[Γ(B.toScheme, V)] Γ(B.toScheme, W) :=
    eLocD.symm.trans ((eLoc.restrictScalars Γ(B.toScheme, V)).trans eAlgW.toLinearEquiv)
  let eW : Γ(dualizingSheaf f ω, W) ≃ₗ[Γ(B.toScheme, W)] Γ(B.toScheme, W) :=
    { toAddEquiv := eBV.toAddEquiv
      map_smul' := fun c m ↦ by
        obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hc⟩ := IsLocalization.surj (.powers s) c
        dsimp only at hc
        apply (IsUnit.smul_left_cancel
          (IsLocalization.map_units Γ(B.toScheme, W) (⟨s ^ k, k, rfl⟩ : Submonoid.powers s))).mp
        calc algebraMap Γ(B.toScheme, V) Γ(B.toScheme, W) (s ^ k) • eBV (c • m)
            = s ^ k • eBV (c • m) := by rw [algebraMap_smul]
          _ = eBV (s ^ k • (c • m)) := (eBV.map_smul (s ^ k) (c • m)).symm
          _ = eBV ((algebraMap Γ(B.toScheme, V) Γ(B.toScheme, W) (s ^ k) * c) • m) := by
                rw [← algebraMap_smul Γ(B.toScheme, W) (s ^ k) (c • m), smul_smul]
          _ = eBV (r • m) := by rw [mul_comm, hc, algebraMap_smul]
          _ = r • eBV m := eBV.map_smul r m
          _ = (algebraMap Γ(B.toScheme, V) Γ(B.toScheme, W) (s ^ k) * c) • eBV m := by
                rw [← algebraMap_smul Γ(B.toScheme, W) r (eBV m), ← hc, mul_comm]
          _ = algebraMap Γ(B.toScheme, V) Γ(B.toScheme, W) (s ^ k) • (c • eBV m) :=
                (smul_smul _ _ _).symm }
  exact ⟨W, hxW, ⟨unitIsoRestrictOfGlobalSectionsIso (dualizingSheaf f ω) hW eW⟩⟩

/-- If `f : B.toScheme ⟶ P` is finite surjective from an abelian variety `B` over `Spec L` to a
smooth integral `Spec L`-scheme `P` with `pushℰ f` finite locally free, then for every invertible
sheaf `ω` on `P`, `dualizingSheaf f ω` is invertible on `B.toScheme`. -/
theorem isInvertible_dualizingSheaf {L : Type} [Field L]
    {P : Scheme.{0}} [P.Over (Spec (.of L))] [IsIntegral P] [Smooth (P ↘ Spec (.of L))]
    {B : AbelianVariety L} (f : B.toScheme ⟶ P) [IsFinite f] [Surjective f]
    [(pushℰ f).IsLocallyFree] [(pushℰ f).IsFinitePresentation]
    (ω : P.Modules) [SheafOfModules.isInvertible P ω] :
    SheafOfModules.isInvertible B.toScheme (dualizingSheaf f ω) := by
  classical
  have : ω.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isInvertible
  choose W hxW hIso using fun x : B.toScheme ↦ isInvertible_dualizingSheaf_point f ω x
  have hcov : IsOpenCover W := by
    rw [TopologicalSpace.IsOpenCover]
    exact eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxW x⟩
  exact SheafOfModules.isInvertible_iff_exists_isOpenCover.mpr ⟨B.toScheme, W, hcov, hIso⟩

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
