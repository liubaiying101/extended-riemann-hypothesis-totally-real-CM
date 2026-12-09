module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingActFun
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingInvertibleUFD
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.RelativeDualityBase
public import Mathlib.AlgebraicGeometry.Properties
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.DisjointGlue
public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Affine
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.AlgebraicGeometry.RelativeSpec.Adjunction

/-!
# Affine-Local Identification of `relℱ f ω` Sections with `DualMod`

For a finite morphism `f : X ⟶ P` with `pushℰ f` finite locally free and a trivialization
coordinate `eCoord : Γ(ω, U) ≃ₗ[Γ(P, U)] Γ(P, U)` over an affine open `U` of `P`, defines
`relFToDualModFun : Γ(relℱ f ω, U) → DualMod Γ(P, U) Γ(X, f ⁻¹ᵁ U)` and proves its bijectivity
(`relFToDualModFun_bijective`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory MonoidalCategory
open MonoidalClosed Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

lemma injective_app_of_surjective_of_isIntegral {X P : Scheme.{0}} (f : X ⟶ P)
    [IsIntegral P] [Surjective f] (U : P.Opens) :
    Function.Injective (f.app U).hom := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  rw [← AlgebraicGeometry.basicOpen_eq_bot_iff]
  ext y
  simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
  intro hy
  obtain ⟨z, hz⟩ := f.surjective y
  have hz' : z ∈ f ⁻¹ᵁ P.basicOpen r := by show f.base z ∈ P.basicOpen r; rw [hz]; exact hy
  rw [Scheme.preimage_basicOpen, hr, Scheme.basicOpen_zero] at hz'
  exact hz'

def pushℰSectionsLinearEquiv {X P : Scheme.{0}} (f : X ⟶ P) (U : P.Opens) :
    letI : Algebra Γ(P, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
    Γ(pushℰ f, U) ≃ₗ[Γ(P, U)] Γ(X, f ⁻¹ᵁ U) :=
  letI : Algebra Γ(P, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  { toFun := f.pushforwardStructureAlgebraSectionsRingEquiv U
    invFun := (f.pushforwardStructureAlgebraSectionsRingEquiv U).symm
    left_inv := (f.pushforwardStructureAlgebraSectionsRingEquiv U).symm_apply_apply
    right_inv := (f.pushforwardStructureAlgebraSectionsRingEquiv U).apply_symm_apply
    map_add' := map_add _
    map_smul' := fun r m ↦ by
      let m' : Γ(f.pushforwardStructureAlgebra.X, U) := m
      have h1 : (r • m' : Γ(f.pushforwardStructureAlgebra.X, U)) =
          algebraMap Γ(P, U) Γ(f.pushforwardStructureAlgebra.X, U) r * m' := Algebra.smul_def r m'
      change (f.pushforwardStructureAlgebraSectionsRingEquiv U) (r • m') =
        ((f.app U).hom r) * (f.pushforwardStructureAlgebraSectionsRingEquiv U) m'
      rw [h1, map_mul, f.pushforwardStructureAlgebraSectionsRingEquiv_apply,
        f.pushforwardStructureAlgebra_algebraMap] }

def relFToDualModFun {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules)
    {U : P.Opens} (eCoord : Γ(ω, U) ≃ₗ[Γ(P, U)] Γ(P, U))
    (s : Γ(relℱ f ω, U)) :
    letI : Algebra Γ(P, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
    DualMod Γ(P, U) Γ(X, f ⁻¹ᵁ U) :=
  letI : Algebra Γ(P, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  { toFun :=
      { toFun := fun a ↦ eCoord ((trℱ f ω).app U (actFun f ω U a s))
        map_add' := fun a b ↦ by rw [actFun_add_left, map_add, eCoord.map_add]
        map_smul' := fun r a ↦ by
          rw [RingHom.id_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
            actFun_smul_left, (trℱ f ω).app_smul, eCoord.map_smul] } }

private lemma ihomObjEquiv_app_one_eq {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules)
    (U : P.Opens) (s : Γ(relℱ f ω, U)) (a : Γ(X, f ⁻¹ᵁ U)) :
    (_root_.SheafOfModules.ihomObjEquiv (R := P.sheaf)
      (pushℰ f : _root_.SheafOfModules P.ringCatSheaf)
      (ω : _root_.SheafOfModules P.ringCatSheaf) U s).val.app
        (op (Over.mk (𝟙 U))) (toPushℰ f U a) =
      (trℱ f ω).app U (actFun f ω U a s) := by
  let m₀ : Γ(pushℰ f, U) := toPushℰ f U a
  have hmap := (_root_.SheafOfModules.ihomObjEquiv_map_app
    (M := (pushℰ f : _root_.SheafOfModules P.ringCatSheaf))
    (N := (ω : _root_.SheafOfModules P.ringCatSheaf)) s (𝟙 U) (𝟙 U) m₀).symm
  have hmap_id : (relℱ f ω).presheaf.map (𝟙 U ≫ 𝟙 U).op s = s := by
    rw [Category.id_comp, op_id, CategoryTheory.Functor.map_id]; rfl
  have hmap' : (_root_.SheafOfModules.ihomObjEquiv (R := P.sheaf)
      (pushℰ f : _root_.SheafOfModules P.ringCatSheaf)
      (ω : _root_.SheafOfModules P.ringCatSheaf) U s).val.app (op (Over.mk (𝟙 U))) m₀ =
      ((ihom.ev (pushℰ f)).app ω).app U
        (μSec U (pushℰ f) (relℱ f ω) (m₀ ⊗ₜ[Γ(P, U)] s)) := by
    refine hmap.trans ?_
    erw [hmap_id, ← _root_.SheafOfModules.ihom_ev_app_tmul
      (pushℰ f : _root_.SheafOfModules P.ringCatSheaf)
      (ω : _root_.SheafOfModules P.ringCatSheaf) U m₀ s]
    rfl
  have hact_ev := congrArg (fun φ : pushℰ f ⊗ relℱ f ω ⟶ ω ↦
      φ.app U (μSec U (pushℰ f) (relℱ f ω) (m₀ ⊗ₜ[Γ(P, U)] s))) (actℱ_comp_trℱ f ω)
  rw [Hom.comp_app, ConcreteCategory.comp_apply] at hact_ev
  exact hmap'.trans hact_ev.symm

private lemma relFToDualModFun_injective {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules)
    [(pushℰ f).IsQuasicoherent] {U : P.Opens} (hU : IsAffineOpen U)
    (eCoord : Γ(ω, U) ≃ₗ[Γ(P, U)] Γ(P, U)) :
    Function.Injective (relFToDualModFun f ω eCoord) := by
  intro s₁ s₂ h
  suffices h0 : ∀ s : Γ(relℱ f ω, U), relFToDualModFun f ω eCoord s = 0 → s = 0 by
    have hdiff : relFToDualModFun f ω eCoord (s₁ - s₂) = 0 := by
      let : Algebra Γ(P, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
      ext a
      change eCoord ((trℱ f ω).app U (actFun f ω U a (s₁ - s₂))) = 0
      have hsub : actFun f ω U a (s₁ - s₂) = actFun f ω U a s₁ - actFun f ω U a s₂ := by
        have := actFun_add_right f ω U a (s₁ - s₂) s₂
        rw [sub_add_cancel] at this
        exact eq_sub_of_add_eq this.symm
      rw [hsub, map_sub, map_sub, sub_eq_zero]
      exact congrArg (fun φ ↦ φ.toFun a) h
    exact sub_eq_zero.mp (h0 (s₁ - s₂) hdiff)
  intro s hs
  apply (_root_.SheafOfModules.ihomObjEquiv (R := P.sheaf)
    (pushℰ f : _root_.SheafOfModules P.ringCatSheaf)
    (ω : _root_.SheafOfModules P.ringCatSheaf) U).injective
  apply _root_.SheafOfModules.Hom.ext
  apply PresheafOfModules.hom_ext
  rintro ⟨⟨V, ⟨⟨⟩⟩, g⟩⟩
  ext m
  have hzero : ((_root_.SheafOfModules.ihomObjEquiv (R := P.sheaf)
      (pushℰ f : _root_.SheafOfModules P.ringCatSheaf)
      (ω : _root_.SheafOfModules P.ringCatSheaf) U) (0 : Γ(relℱ f ω, U))).val.app
        (op (Over.mk g)) m = 0 := by
    have hmap := (_root_.SheafOfModules.ihomObjEquiv_map_app
      (M := (pushℰ f : _root_.SheafOfModules P.ringCatSheaf))
      (N := (ω : _root_.SheafOfModules P.ringCatSheaf)) (0 : Γ(relℱ f ω, U)) g (𝟙 V) m).symm
    rw [Category.id_comp] at hmap
    refine hmap.trans ?_
    erw [map_zero, ← _root_.SheafOfModules.ihom_ev_app_tmul
      (pushℰ f : _root_.SheafOfModules P.ringCatSheaf)
      (ω : _root_.SheafOfModules P.ringCatSheaf) V m 0,
      TensorProduct.tmul_zero, map_zero, map_zero]
    rfl
  change ((_root_.SheafOfModules.ihomObjEquiv (R := P.sheaf)
      (pushℰ f : _root_.SheafOfModules P.ringCatSheaf)
      (ω : _root_.SheafOfModules P.ringCatSheaf) U) s).val.app (op (Over.mk g)) m =
    ((_root_.SheafOfModules.ihomObjEquiv (R := P.sheaf)
      (pushℰ f : _root_.SheafOfModules P.ringCatSheaf)
      (ω : _root_.SheafOfModules P.ringCatSheaf) U) (0 : Γ(relℱ f ω, U))).val.app
        (op (Over.mk g)) m
  rw [hzero]
  have hU_zero : ∀ m₀ : Γ(pushℰ f, U),
      (_root_.SheafOfModules.ihomObjEquiv (R := P.sheaf)
        (pushℰ f : _root_.SheafOfModules P.ringCatSheaf)
        (ω : _root_.SheafOfModules P.ringCatSheaf) U s).val.app
        (op (Over.mk (𝟙 U))) m₀ = 0 := by
    intro m₀
    let a : Γ(X, f ⁻¹ᵁ U) := (f.pushforwardStructureAlgebraSectionsRingEquiv U) m₀
    have hm₀ : toPushℰ f U a = m₀ := (f.pushforwardStructureAlgebraSectionsRingEquiv U).symm_apply_apply m₀
    have hev : (_root_.SheafOfModules.ihomObjEquiv (R := P.sheaf)
        (pushℰ f : _root_.SheafOfModules P.ringCatSheaf)
        (ω : _root_.SheafOfModules P.ringCatSheaf) U s).val.app
        (op (Over.mk (𝟙 U))) m₀ = (trℱ f ω).app U (actFun f ω U a s) := by
      rw [← hm₀]; exact ihomObjEquiv_app_one_eq f ω U s a
    let : Algebra Γ(P, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
    have hzero' : eCoord ((trℱ f ω).app U (actFun f ω U a s)) = 0 := by
      simpa [relFToDualModFun] using congrArg (fun φ ↦ φ.toFun a) hs
    exact hev.trans (eCoord.injective (hzero'.trans (map_zero _).symm))
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨ω.presheaf, ω.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat P)
    (fun r : {r : Γ(P, U) // P.basicOpen r ≤ V} ↦ P.basicOpen r.1) V
    (fun r ↦ homOfLE r.2) ?_ _ _ fun r ↦ ?_
  · intro p hpV
    have hpV' : p ∈ V := hpV
    obtain ⟨r, hrV, hrp⟩ := hU.exists_basicOpen_le (⟨p, hpV'⟩ : V) (g.le hpV')
    exact Opens.mem_iSup.mpr ⟨⟨r, hrV⟩, hrp⟩
  erw [map_zero]
  let Dr := P.basicOpen r.1
  let iDr : Dr ⟶ U := homOfLE (P.basicOpen_le r.1)
  let jDrV : Dr ⟶ V := homOfLE r.2
  let φ : (pushℰ f).over U ⟶ ω.over U :=
    _root_.SheafOfModules.ihomObjEquiv (R := P.sheaf)
      (pushℰ f : _root_.SheafOfModules P.ringCatSheaf)
      (ω : _root_.SheafOfModules P.ringCatSheaf) U s
  let mDr : Γ(pushℰ f, Dr) := (pushℰ f).presheaf.map jDrV.op m
  have hnatV : ω.presheaf.map jDrV.op (φ.val.app (op (Over.mk g)) m) =
      φ.val.app (op (Over.mk (jDrV ≫ g))) mDr :=
    (PresheafOfModules.naturality_apply φ.val (Over.homMk jDrV : Over.mk (jDrV ≫ g) ⟶ Over.mk g).op m).symm
  obtain ⟨⟨m₀, ⟨_, n, rfl⟩⟩, hmDr⟩ := ((pushℰ f).isLocalizedModule_basicOpenRestrict hU r.1).surj mDr
  rw [Scheme.Modules.basicOpenRestrict_apply, Submonoid.smul_def,
    Scheme.Modules.basicOpen_smul_def] at hmDr
  let wDr : Γ(ω, Dr) := φ.val.app (op (Over.mk (jDrV ≫ g))) mDr
  have hnatU : φ.val.app (op (Over.mk (jDrV ≫ g))) (P.presheaf.map iDr.op (r.1 ^ n) • mDr) =
      ω.presheaf.map iDr.op (φ.val.app (op (Over.mk (𝟙 U))) m₀) := by
    have h := PresheafOfModules.naturality_apply φ.val
      (Over.homMk iDr : Over.mk iDr ⟶ Over.mk (𝟙 U)).op m₀
    rw [Subsingleton.elim (jDrV ≫ g) iDr]
    change φ.val.app (op (Over.mk iDr)) (P.presheaf.map iDr.op (r.1 ^ n) • mDr) = _
    rw [hmDr]
    exact h
  erw [hU_zero m₀, map_zero] at hnatU
  have hunit : IsUnit (P.presheaf.map iDr.op (r.1 ^ n)) := by
    rw [map_pow]; exact (P.toRingedSpace.isUnit_res_basicOpen r.1).pow n
  have hsmul0 : P.presheaf.map iDr.op (r.1 ^ n) • wDr = 0 := by
    have h1 := (φ.val.app (op (Over.mk (jDrV ≫ g)))).hom.map_smul (P.presheaf.map iDr.op (r.1 ^ n)) mDr
    exact h1.symm.trans hnatU
  obtain ⟨u', hu'⟩ := hunit.exists_left_inv
  have hDr0 : wDr = 0 := by
    calc wDr
        = (u' * P.presheaf.map iDr.op (r.1 ^ n)) • wDr := by rw [hu', one_smul]
      _ = u' • (P.presheaf.map iDr.op (r.1 ^ n) • wDr) := mul_smul _ _ _
      _ = 0 := by rw [hsmul0, smul_zero]
  exact hnatV.trans hDr0

private def liftOverOfLinear {P : Scheme.{0}} {M N : P.Modules} [M.IsQuasicoherent]
    [N.IsQuasicoherent] {U : P.Opens} (hU : IsAffineOpen U) (ψ₀ : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U)) :
    M.over U ⟶ N.over U :=
  let M' := M.restrict hU.fromSpec
  let N' := N.restrict hU.fromSpec
  let eM := M.fromSpecSectionsEquiv hU
  let eN := N.fromSpecSectionsEquiv hU
  let φ₀ : Γ(M', ⊤) →ₗ[Γ(P, U)] Γ(N', ⊤) :=
    eN.toLinearMap ∘ₗ ψ₀ ∘ₗ eM.symm.toLinearMap
  let gSpec : M' ⟶ N' :=
    Classical.choose ((Scheme.Modules.moduleSpecΓFunctor_map_bijective M' N').surjective
      (show ModuleCat.of Γ(P, U) Γ(M', ⊤) ⟶ ModuleCat.of Γ(P, U) Γ(N', ⊤) from ModuleCat.ofHom φ₀))
  let j := hU.isoSpec.hom
  let gU : M.restrict U.ι ⟶ N.restrict U.ι :=
    (restrictFunctorCongr hU.isoSpec_hom_fromSpec).inv.app M ≫
      (restrictFunctorComp j hU.fromSpec).hom.app M ≫
      (restrictFunctor j).map gSpec ≫
      (restrictFunctorComp j hU.fromSpec).inv.app N ≫
      (restrictFunctorCongr hU.isoSpec_hom_fromSpec).hom.app N
  (Scheme.Modules.overEquiv U).functor.preimage
    (((Scheme.Modules.overFunctorEquiv U).app M).hom ≫ gU ≫
      ((Scheme.Modules.overFunctorEquiv U).app N).inv)

private lemma liftOverOfLinear_app_one {P : Scheme.{0}} {M N : P.Modules} [M.IsQuasicoherent]
    [N.IsQuasicoherent] {U : P.Opens} (hU : IsAffineOpen U) (ψ₀ : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U))
    (m₀ : Γ(M, U)) :
    (liftOverOfLinear hU ψ₀).val.app (op (Over.mk (𝟙 U))) m₀ = ψ₀ m₀ := by
  let M' := M.restrict hU.fromSpec
  let N' := N.restrict hU.fromSpec
  let eM := M.fromSpecSectionsEquiv hU
  let eN := N.fromSpecSectionsEquiv hU
  let φ₀ : Γ(M', ⊤) →ₗ[Γ(P, U)] Γ(N', ⊤) :=
    eN.toLinearMap ∘ₗ ψ₀ ∘ₗ eM.symm.toLinearMap
  let hsurj := (Scheme.Modules.moduleSpecΓFunctor_map_bijective M' N').surjective
    (show ModuleCat.of Γ(P, U) Γ(M', ⊤) ⟶ ModuleCat.of Γ(P, U) Γ(N', ⊤) from ModuleCat.ofHom φ₀)
  let gSpec : M' ⟶ N' := Classical.choose hsurj
  have hgSpec_top (x : Γ(M', ⊤)) : gSpec.app ⊤ x = φ₀ x :=
    congrArg (fun ψ : ModuleCat.of Γ(P, U) Γ(M', ⊤) ⟶ ModuleCat.of Γ(P, U) Γ(N', ⊤) ↦ ψ.hom x)
      (Classical.choose_spec hsurj)
  let j := hU.isoSpec.hom
  let gU : M.restrict U.ι ⟶ N.restrict U.ι :=
    (restrictFunctorCongr hU.isoSpec_hom_fromSpec).inv.app M ≫
      (restrictFunctorComp j hU.fromSpec).hom.app M ≫
      (restrictFunctor j).map gSpec ≫
      (restrictFunctorComp j hU.fromSpec).inv.app N ≫
      (restrictFunctorCongr hU.isoSpec_hom_fromSpec).hom.app N
  let η : M.over U ⟶ N.over U := liftOverOfLinear hU ψ₀
  have hpre_top := ConcreteCategory.congr_hom (congrArg (fun ψ ↦ ψ.app ⊤)
    ((Scheme.Modules.overEquiv U).functor.map_preimage
      (((Scheme.Modules.overFunctorEquiv U).app M).hom ≫ gU ≫
        ((Scheme.Modules.overFunctorEquiv U).app N).inv)))
  let V₀ := (Opens.overEquivalence U).inverse.obj ⊤
  have hV₀ : V₀.left = U := Opens.ext (by simp [V₀, Opens.overEquivalence])
  let p : V₀ ⟶ Over.mk (𝟙 U) := Over.homMk (eqToHom hV₀)
  let xTop : Γ((Scheme.Modules.overEquiv U).functor.obj (M.over U), ⊤) := (M.over U).val.map p.op m₀
  have h1 := hpre_top xTop
  have hη_L : ((Scheme.Modules.overEquiv U).functor.map η).app ⊤ xTop =
      (N.over U).val.map p.op (η.val.app (op (Over.mk (𝟙 U))) m₀) := by
    change η.val.app (op V₀) ((M.over U).val.map p.op m₀) = _
    exact PresheafOfModules.naturality_apply η.val p.op m₀
  have hjTop : j ''ᵁ ⊤ = ⊤ := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact le_antisymm le_top fun y _ ↦ Scheme.Hom.mem_opensRange.mpr ⟨hU.isoSpec.inv y, by dsimp [j]; simp⟩
  have hU_top : U.ι ''ᵁ ⊤ = U := U.ι_image_top
  have hf_top : hU.fromSpec ''ᵁ ⊤ = U := by
    rw [Scheme.Hom.image_top_eq_opensRange]; exact hU.opensRange_fromSpec
  have h_in : (((Scheme.Modules.overFunctorEquiv U).app M).hom.app ⊤ xTop) =
      M.presheaf.map (eqToHom hU_top).op m₀ := by
    change M.presheaf.map (eqToHom hV₀).op m₀ = _
    congr 2
  have h1_eq : U.ι ''ᵁ ⊤ = (j ≫ hU.fromSpec) ''ᵁ ⊤ := by
    refine Opens.ext ?_
    change (U.ι.base '' (⊤ : Set U)) = (j ≫ hU.fromSpec).base '' (⊤ : Set U)
    simp only [Set.top_eq_univ, Set.image_univ]
    exact congrArg (fun k : U.toScheme ⟶ P ↦ Set.range k.base) hU.isoSpec_hom_fromSpec.symm
  have h2_eq : (j ≫ hU.fromSpec) ''ᵁ ⊤ = hU.fromSpec ''ᵁ (j ''ᵁ ⊤) := by simp
  have h_eq : hU.fromSpec ''ᵁ (j ''ᵁ ⊤) = U := by rw [hjTop, hf_top]
  have h_gU : gU.app ⊤ (M.presheaf.map (eqToHom hU_top).op m₀) =
      N.presheaf.map (eqToHom hU_top).op (ψ₀ m₀) := by
    let s1 : Γ(M.restrict U.ι, ⊤) := M.presheaf.map (eqToHom hU_top).op m₀
    let s2 : Γ(M.restrict (j ≫ hU.fromSpec), ⊤) :=
      ((restrictFunctorCongr hU.isoSpec_hom_fromSpec).inv.app M).app ⊤ s1
    let s3 : Γ(M'.restrict j, ⊤) :=
      ((restrictFunctorComp j hU.fromSpec).hom.app M).app ⊤ s2
    let s4 : Γ(N'.restrict j, ⊤) := ((restrictFunctor j).map gSpec).app ⊤ s3
    let s5 : Γ(N.restrict (j ≫ hU.fromSpec), ⊤) :=
      ((restrictFunctorComp j hU.fromSpec).inv.app N).app ⊤ s4
    change ((restrictFunctorCongr hU.isoSpec_hom_fromSpec).hom.app N).app ⊤ s5 =
      N.presheaf.map (eqToHom hU_top).op (ψ₀ m₀)
    let em : Γ(M', ⊤) := eM m₀
    let en : Γ(N', ⊤) := eN (ψ₀ m₀)
    have hem : em = M.presheaf.map (eqToHom hf_top).op m₀ := by
      change eM m₀ = _; rw [M.fromSpecSectionsEquiv_apply hU m₀]; rfl
    have hen : en = N.presheaf.map (eqToHom hf_top).op (ψ₀ m₀) := by
      change eN (ψ₀ m₀) = _; rw [N.fromSpecSectionsEquiv_apply hU (ψ₀ m₀)]; rfl
    have hs3 : (M'.restrictAppIso j ⊤).hom s3 = M'.presheaf.map (eqToHom hjTop).op em := by
      have hL : (M'.restrictAppIso j ⊤).hom s3 = M.presheaf.map (eqToHom h_eq).op m₀ := by
        change M.presheaf.map (eqToHom h2_eq.symm).op
          (M.presheaf.map (eqToHom h1_eq.symm).op (M.presheaf.map (eqToHom hU_top).op m₀)) = _
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]; congr 2
      have hR : M'.presheaf.map (eqToHom hjTop).op em = M.presheaf.map (eqToHom h_eq).op m₀ := by
        have h' : (M'.presheaf.map (eqToHom hjTop).op) em =
            M.presheaf.map (eqToHom (congrArg (hU.fromSpec ''ᵁ ·) hjTop)).op
              (M.presheaf.map (eqToHom hf_top).op m₀) := by rw [hem]; rfl
        rw [h', ← Functor.map_comp_apply]; congr 2
      exact hL.trans hR.symm
    have hj_nat := ConcreteCategory.congr_hom (restrictFunctor_map_app_restrictAppIso_hom j gSpec ⊤) s3
    have hgSpec_nat : gSpec.app (j ''ᵁ ⊤) (M'.presheaf.map (eqToHom hjTop).op em) =
        N'.presheaf.map (eqToHom hjTop).op (gSpec.app ⊤ em) := by
      exact gSpec.mapPresheaf.naturality_apply (eqToHom hjTop).op em
    have hgSpec_val : gSpec.app ⊤ em = en := by
      rw [hgSpec_top]; dsimp only [φ₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      change eN (ψ₀ (eM.symm (eM m₀))) = en
      rw [eM.symm_apply_apply]
    have hs4 : s4 = N'.presheaf.map (eqToHom hjTop).op en := by
      change (N'.restrictAppIso j ⊤).hom (((restrictFunctor j).map gSpec).app ⊤ s3) = _
      rw [← ConcreteCategory.comp_apply, hj_nat, ConcreteCategory.comp_apply]
      exact (congrArg (gSpec.app (j ''ᵁ ⊤)) hs3).trans (hgSpec_nat.trans (congrArg _ hgSpec_val))
    have hs4_N : s4 = N.presheaf.map (eqToHom h_eq).op (ψ₀ m₀) := by
      rw [hs4]
      have h' : (N'.presheaf.map (eqToHom hjTop).op) en =
          N.presheaf.map (eqToHom (congrArg (hU.fromSpec ''ᵁ ·) hjTop)).op
            (N.presheaf.map (eqToHom hf_top).op (ψ₀ m₀)) := by rw [hen]; rfl
      rw [h', ← Functor.map_comp_apply]; congr 2
    change N.presheaf.map (eqToHom h1_eq).op (N.presheaf.map (eqToHom h2_eq).op s4) = _
    rw [hs4_N, ← Functor.map_comp_apply, ← Functor.map_comp_apply]; congr 2
  have hη_R : ((((Scheme.Modules.overFunctorEquiv U).app M).hom ≫ gU ≫
      ((Scheme.Modules.overFunctorEquiv U).app N).inv).app ⊤) xTop =
      (N.over U).val.map p.op (ψ₀ m₀) := by
    rw [Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      h_in, h_gU]
    change N.presheaf.map (eqToHom hU_top).op (ψ₀ m₀) = N.presheaf.map (eqToHom hV₀).op (ψ₀ m₀)
    congr 2
  have h_eq' : (N.over U).val.map p.op (η.val.app (op (Over.mk (𝟙 U))) m₀) =
      (N.over U).val.map p.op (ψ₀ m₀) := hη_L.symm.trans (h1.trans hη_R)
  have hcancel (z : Γ(N, U)) :
      (N.over U).val.map (Over.homMk (eqToHom hV₀.symm) : Over.mk (𝟙 U) ⟶ V₀).op
        ((N.over U).val.map p.op z) = z := by
    change N.presheaf.map (eqToHom hV₀.symm).op (N.presheaf.map (eqToHom hV₀).op z) = z
    rw [← Functor.map_comp_apply, ← op_comp, eqToHom_trans, eqToHom_refl, op_id, N.presheaf.map_id]
    rfl
  exact (hcancel _).symm.trans ((congrArg _ h_eq').trans (hcancel _))

private lemma relFToDualModFun_surjective {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules)
    [(pushℰ f).IsQuasicoherent] [ω.IsQuasicoherent] {U : P.Opens} (hU : IsAffineOpen U)
    (eCoord : Γ(ω, U) ≃ₗ[Γ(P, U)] Γ(P, U)) :
    Function.Surjective (relFToDualModFun f ω eCoord) := by
  intro φ
  let : Algebra Γ(P, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  let ψ₀ : Γ(pushℰ f, U) →ₗ[Γ(P, U)] Γ(ω, U) :=
    eCoord.symm.toLinearMap ∘ₗ φ.toFun ∘ₗ (pushℰSectionsLinearEquiv f U).toLinearMap
  let η : (pushℰ f).over U ⟶ ω.over U := liftOverOfLinear hU ψ₀
  let s : Γ(relℱ f ω, U) :=
    (_root_.SheafOfModules.ihomObjEquiv (R := P.sheaf)
      (pushℰ f : _root_.SheafOfModules P.ringCatSheaf)
      (ω : _root_.SheafOfModules P.ringCatSheaf) U).symm η
  refine ⟨s, ?_⟩
  ext a
  change eCoord ((trℱ f ω).app U (actFun f ω U a s)) = φ.toFun a
  let m₀ : Γ(pushℰ f, U) := toPushℰ f U a
  have hs_eq : (_root_.SheafOfModules.ihomObjEquiv (R := P.sheaf)
      (pushℰ f : _root_.SheafOfModules P.ringCatSheaf)
      (ω : _root_.SheafOfModules P.ringCatSheaf) U) s = η :=
    (_root_.SheafOfModules.ihomObjEquiv (R := P.sheaf)
      (pushℰ f : _root_.SheafOfModules P.ringCatSheaf)
      (ω : _root_.SheafOfModules P.ringCatSheaf) U).apply_symm_apply η
  have hev : (trℱ f ω).app U (actFun f ω U a s) = η.val.app (op (Over.mk (𝟙 U))) m₀ := by
    rw [← hs_eq]; exact (ihomObjEquiv_app_one_eq f ω U s a).symm
  rw [hev, liftOverOfLinear_app_one hU ψ₀ m₀]
  dsimp only [ψ₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hm₀_eq : pushℰSectionsLinearEquiv f U m₀ = a :=
    (f.pushforwardStructureAlgebraSectionsRingEquiv U).apply_symm_apply a
  rw [hm₀_eq]
  exact eCoord.apply_symm_apply (φ.toFun a)

theorem relFToDualModFun_bijective {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules)
    [(pushℰ f).IsQuasicoherent] [ω.IsQuasicoherent] {U : P.Opens} (hU : IsAffineOpen U)
    (eCoord : Γ(ω, U) ≃ₗ[Γ(P, U)] Γ(P, U)) :
    Function.Bijective (relFToDualModFun f ω eCoord) :=
  ⟨relFToDualModFun_injective f ω hU eCoord, relFToDualModFun_surjective f ω hU eCoord⟩

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
