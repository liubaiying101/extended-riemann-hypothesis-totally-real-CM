module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.FiberRatioBall
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.HodgeScalarAnalytic
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.SpecHodgeBridge
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.AnalyticEval
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.LatticeOrbitLevel
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.FiberRatioAux
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ConstHom
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeFrame
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.SpecCHodgeMul
import Mathlib.Tactic.HaveI

/-!
# Global Complex Fiber Determinant Identity on All of `ℍ^F` (`GlobalEval/FiberRatioBase`)

Upgrades `FiberRatioBall.hodgeIso_fiber_det_on_ball` from an open ball `Metric.ball z₁ ε` around
`τ₁` to EVERY `τ : HilbertHalfSpace F` via `HodgeScalarAnalytic.trivRatioScalar_eq_of_eventuallyEq`
and `FiberRatioAux.differentiableOn_det_rmMoebiusMap`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits Metric
  MonoidalCategory NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.HilbertModular TopologicalSpace Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.PointFn New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section EqToHomHelpers

private lemma eqToHom_pullbackComp_inv_local {X Y Z : Scheme.{0}} {f₁ f₂ : Y ⟶ Z} (hf : f₁ = f₂)
    (g : X ⟶ Y) (L : InvertibleSheaf Z) :
    (InvertibleSheaf.pullbackComp g f₁).inv.app L ≫
        (InvertibleSheaf.pullback g).map (eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) hf)) =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) (congrArg (g ≫ ·) hf)) ≫
        (InvertibleSheaf.pullbackComp g f₂).inv.app L := by subst hf; simp

private lemma eqToHom_pullbackComp_hom_local {X Y Z : Scheme.{0}} {f₁ f₂ : X ⟶ Y} (hf : f₁ = f₂)
    (g : Y ⟶ Z) (L : InvertibleSheaf Z) :
    eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ((InvertibleSheaf.pullback g).obj L)) hf) ≫
        (InvertibleSheaf.pullbackComp f₂ g).hom.app L =
      (InvertibleSheaf.pullbackComp f₁ g).hom.app L ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) (congrArg (· ≫ g) hf)) := by subst hf; simp

private lemma eqToHom_pullback_map_local {X Y : Scheme.{0}} {f₁ f₂ : X ⟶ Y} (hf : f₁ = f₂)
    {L₁ L₂ : InvertibleSheaf Y} (α : L₁ ⟶ L₂) :
    eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₁) hf) ≫ (InvertibleSheaf.pullback f₂).map α =
      (InvertibleSheaf.pullback f₁).map α ≫ eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₂) hf) := by
  subst hf; simp

private lemma smul_eq_smul_imp_eq {a b : ℂ}
    (h : ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ a)) =
      (ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ b)) :
        𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))) : a = b := by
  have h1 := congrArg (fun φ ↦ fromUnitSpecℂ (φ.hom.app ⊤ (1 : Γ(Spec (.of ℂ), ⊤)))) h
  have hev (c : ℂ) : fromUnitSpecℂ
      (((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ c)).app ⊤ (1 : Γ(Spec (.of ℂ), ⊤))) = c := by
    rw [Scheme.Modules.globalSectionsSmul_app]
    have hmap : ((Spec (.of ℂ)).presheaf.map (homOfLE (le_refl ⊤)).op).hom (toSpecℂ ⊤ c) = toSpecℂ ⊤ c := by
      rw [Subsingleton.elim (homOfLE (le_refl ⊤)) (𝟙 ⊤), op_id, (Spec (.of ℂ)).presheaf.map_id]; rfl
    let oneU : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤) := (1 : Γ(Spec (.of ℂ), ⊤))
    change fromUnitSpecℂ ((((Spec (.of ℂ)).presheaf.map (homOfLE (le_refl ⊤)).op).hom _) • oneU) = c
    rw [hmap, fromUnitSpecℂ_toSpecℂ_smul, fromUnitSpecℂ_one, mul_one]
  simpa only [ObjectProperty.homMk_hom, hev] using h1

end EqToHomHelpers

section RMHelper

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P₀ p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}

private lemma rmAbelianScheme_smooth (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C) :
    SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim

private lemma pullbackIso_comp_transportUniformisation (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C)
    {q₁ q₂ : Spec (.of ℂ) ⟶ X.U_ab.toScheme} (hq : q₁ = q₂)
    (u : Uniformisation ((Over.pullback q₂).obj X.A_U) (RMComplexSpace F))
    (h0₁ : ((rmAbelianScheme X).baseChange q₁).zeroSection = ((transportUniformisation (A := X.A_U) hq.symm u).expMap 0).left)
    (h0₂ : ((rmAbelianScheme X).baseChange q₂).zeroSection = (u.expMap 0).left) :
    let g := Module.finrank ℚ F; haveI := rmAbelianScheme_smooth X
    haveI := smooth_baseChange (rmAbelianScheme X) g q₁; haveI := smooth_baseChange (rmAbelianScheme X) g q₂
    letI := liftAddObjRM X q₁; letI := liftAddObjRM X q₂
    (globalHodgeLinePullbackIso X.U_ab.toScheme (rmAbelianScheme X) g ℂ q₁).hom ≫
        (hodgeLineComplexIso (transportUniformisation (A := X.A_U) hq.symm u) h0₁ g card_infinitePlace_eq_finrank).symm.hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) g)) hq) ≫
        (globalHodgeLinePullbackIso X.U_ab.toScheme (rmAbelianScheme X) g ℂ q₂).hom ≫
        (hodgeLineComplexIso u h0₂ g card_infinitePlace_eq_finrank).symm.hom := by
  subst hq; simp [transportUniformisation]

private def rmBaseHodgeFamily (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C)
    {W Y : Scheme.{0}} [IsIntegral Y] (sY : Y ⟶ Spec (.of ℂ)) (pY : Y ⟶ W)
    (D : ComplexUniformisationData F Y ⊤ sY) [Nonempty (⊤ : Y.Opens)]
    (u : W ⟶ X.U_ab.toScheme) (τ_fn : HilbertHalfSpace F → HilbertHalfSpace F)
    (hη : ∀ τ, (D.η τ ≫ (⊤ : Y.Opens).ι) ≫ pY ≫ u = X.ηU (τ_fn τ))
    (h_u_hol : ∀ z₀ ∈ halfSpaceSet F, New.HolomorphicAt
      (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
        let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (q.1 w)
        ((transportUniformisation (A := X.A_U) (show D.η τ ≫ ((⊤ : Y.Opens).ι ≫ pY ≫ u) = X.ηU (τ_fn τ) by
            rw [← Category.assoc]; exact hη τ).symm (X.u (τ_fn τ))).expMap q.2).left ≫
          Limits.pullback.fst (rmAbelianScheme X).toOver.hom (D.η τ ≫ ((⊤ : Y.Opens).ι ≫ pY ≫ u))) (z₀, 0)) :
    HodgePullbackFamily F where
  S := X.U_ab.toScheme; A := rmAbelianScheme X; g := Module.finrank ℚ F
  instSmoothA := rmAbelianScheme_smooth X; hg := card_infinitePlace_eq_finrank
  Y := Y; U := ⊤; sY := sY; D := D; p_U := (⊤ : Y.Opens).ι ≫ pY ≫ u
  h_add τ := liftAddObjRM X (D.η τ ≫ ((⊤ : Y.Opens).ι ≫ pY ≫ u))
  u τ := transportUniformisation (A := X.A_U)
    (show D.η τ ≫ ((⊤ : Y.Opens).ι ≫ pY ≫ u) = X.ηU (τ_fn τ) by
      rw [← Category.assoc]; exact hη τ).symm (X.u (τ_fn τ))
  h0 τ := @rmAbelian_zeroSection_eq_expMap_zero F _ _ X.U_ab.toScheme
    (rmAbelianScheme X) X.isAbelian X.rmModule rfl (D.η τ ≫ ((⊤ : Y.Opens).ι ≫ pY ≫ u)) _
  h_u_hol := h_u_hol

private def rmBaseHodgeIso (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C)
    {W Y : Scheme.{0}} (pY : Y ⟶ W) (u : W ⟶ X.U_ab.toScheme) (L_W : InvertibleSheaf W)
    (e_W :
      haveI := rmAbelianScheme_smooth X
      haveI := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) u
      L_W ≅ globalHodgeLine W ((rmAbelianScheme X).baseChange u) (Module.finrank ℚ F)) :
    haveI := rmAbelianScheme_smooth X
    (InvertibleSheaf.pullback (⊤ : Y.Opens).ι).obj ((InvertibleSheaf.pullback pY).obj L_W) ≅
      (InvertibleSheaf.pullback ((⊤ : Y.Opens).ι ≫ pY ≫ u)).obj
        (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) (Module.finrank ℚ F)) :=
  haveI := rmAbelianScheme_smooth X
  haveI := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) u
  (InvertibleSheaf.pullbackComp (⊤ : Y.Opens).ι pY).app L_W ≪≫
    (InvertibleSheaf.pullback ((⊤ : Y.Opens).ι ≫ pY)).mapIso
      (e_W ≪≫ (globalHodgeLineBaseChangeIso u (rmAbelianScheme X) (Module.finrank ℚ F)).symm) ≪≫
    (InvertibleSheaf.pullbackComp ((⊤ : Y.Opens).ι ≫ pY) u).app _ ≪≫
    eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj _) (Category.assoc (⊤ : Y.Opens).ι pY u))

/-- Connects `trivOfIso` on `rmBaseHodgeFamily` to `rmPullbackTriv` on `W`. -/
private lemma trivOfIso_eq_rmPullbackTriv (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C)
    {W Y : Scheme.{0}} [IsIntegral Y] (sY : Y ⟶ Spec (.of ℂ)) (pY : Y ⟶ W)
    (D : ComplexUniformisationData F Y ⊤ sY) [Nonempty (⊤ : Y.Opens)]
    (u : W ⟶ X.U_ab.toScheme) (τ_fn : HilbertHalfSpace F → HilbertHalfSpace F)
    (hη : ∀ τ, (D.η τ ≫ (⊤ : Y.Opens).ι) ≫ pY ≫ u = X.ηU (τ_fn τ))
    (h_u_hol : ∀ z₀ ∈ halfSpaceSet F, New.HolomorphicAt
      (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
        let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (q.1 w)
        ((transportUniformisation (A := X.A_U) (show D.η τ ≫ ((⊤ : Y.Opens).ι ≫ pY ≫ u) = X.ηU (τ_fn τ) by
            rw [← Category.assoc]; exact hη τ).symm (X.u (τ_fn τ))).expMap q.2).left ≫
          Limits.pullback.fst (rmAbelianScheme X).toOver.hom (D.η τ ≫ ((⊤ : Y.Opens).ι ≫ pY ≫ u))) (z₀, 0))
    (L_W : InvertibleSheaf W)
    (e_W : haveI := rmAbelianScheme_smooth X; haveI := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) u
      L_W ≅ globalHodgeLine W ((rmAbelianScheme X).baseChange u) (Module.finrank ℚ F))
    (τ : HilbertHalfSpace F) :
    let g := Module.finrank ℚ F; haveI := rmAbelianScheme_smooth X; haveI := smooth_baseChange (rmAbelianScheme X) g u
    (trivOfIso (rmBaseHodgeFamily X sY pY D u τ_fn hη h_u_hol)
        ((InvertibleSheaf.pullback pY).obj L_W) (rmBaseHodgeIso X pY u L_W e_W) τ).hom =
      (InvertibleSheaf.pullbackComp (D.η τ ≫ (⊤ : Y.Opens).ι) pY).hom.app L_W ≫
        (InvertibleSheaf.pullback ((D.η τ ≫ (⊤ : Y.Opens).ι) ≫ pY)).map e_W.hom ≫
        (rmPullbackTriv X u ((D.η τ ≫ (⊤ : Y.Opens).ι) ≫ pY) (τ_fn τ)
          (by rw [Category.assoc]; exact hη τ)).hom := by
  intro g
  have := rmAbelianScheme_smooth X; have := smooth_baseChange (rmAbelianScheme X) g u
  have := smooth_baseChange (rmAbelianScheme X) g (X.ηU (τ_fn τ))
  let _ := liftAddObjRM X (X.ηU (τ_fn τ))
  let η := D.η τ; let ι := (⊤ : Y.Opens).ι; let x := (η ≫ ι) ≫ pY
  let L_S := globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) g
  let e_bc := (globalHodgeLineBaseChangeIso u (rmAbelianScheme X) g).symm
  have hx : x ≫ u = X.ηU (τ_fn τ) := by dsimp only [x]; rw [Category.assoc]; exact hη τ
  have hp : η ≫ (ι ≫ pY ≫ u) = X.ηU (τ_fn τ) := by rw [← Category.assoc]; exact hη τ
  have hrm' : (InvertibleSheaf.pullback x).map e_bc.hom ≫ (InvertibleSheaf.pullbackComp x u).hom.app L_S ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L_S) hx) ≫
        (globalHodgeLinePullbackIso X.U_ab.toScheme (rmAbelianScheme X) g ℂ (X.ηU (τ_fn τ))).hom ≫
        (hodgeLineComplexIso (X.u (τ_fn τ)) (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X (τ_fn τ))
          g card_infinitePlace_eq_finrank).symm.hom = (rmPullbackTriv X u x (τ_fn τ) hx).hom := by
    rw [← rmPullbackTriv_comp_baseChange X u x (τ_fn τ) hx]
    dsimp only [e_bc, L_S, Iso.symm_hom]
    rw [Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have htr_u := pullbackIso_comp_transportUniformisation X hp (X.u (τ_fn τ))
    ((rmBaseHodgeFamily X sY pY D u τ_fn hη h_u_hol).h0 τ)
    (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X (τ_fn τ))
  dsimp only [trivOfIso, rmBaseHodgeFamily, rmBaseHodgeIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Iso.app_hom, Iso.app_inv, eqToIso.hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (invertiblePullback_assoc η ι pY L_W)]
  refine congrArg (_ ≫ ·) ?_
  have hnat_W : (InvertibleSheaf.pullbackComp η (ι ≫ pY)).inv.app L_W ≫
        (InvertibleSheaf.pullback η).map ((InvertibleSheaf.pullback (ι ≫ pY)).map
          (e_W.hom ≫ (globalHodgeLineBaseChangeIso u (rmAbelianScheme X) g).inv)) =
      (InvertibleSheaf.pullback (η ≫ ι ≫ pY)).map
          (e_W.hom ≫ (globalHodgeLineBaseChangeIso u (rmAbelianScheme X) g).inv) ≫
        (InvertibleSheaf.pullbackComp η (ι ≫ pY)).inv.app ((InvertibleSheaf.pullback u).obj L_S) :=
    (((InvertibleSheaf.pullbackComp η (ι ≫ pY)).inv).naturality _).symm
  rw [← Category.assoc ((InvertibleSheaf.pullback η).map ((InvertibleSheaf.pullback (ι ≫ pY)).map e_W.hom)),
    ← Functor.map_comp, ← Functor.map_comp, reassoc_of% hnat_W,
    reassoc_of% (eqToHom_pullback_map_local (Category.assoc η ι pY)
      (e_W.hom ≫ (globalHodgeLineBaseChangeIso u (rmAbelianScheme X) g).inv)),
    Functor.map_comp, Category.assoc ((InvertibleSheaf.pullback ((η ≫ ι) ≫ pY)).map e_W.hom)]
  refine congrArg (_ ≫ ·) ?_
  rw [reassoc_of% (invertiblePullback_assoc η (ι ≫ pY) u L_S),
    reassoc_of% (eqToHom_pullbackComp_inv_local (Category.assoc ι pY u) η L_S),
    Iso.inv_hom_id_app_assoc, reassoc_of% (eqToHom_pullbackComp_hom_local (Category.assoc η ι pY) u L_S),
    ← hrm']
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  dsimp only [η, ι, Iso.symm_hom] at htr_u
  rw [htr_u]; simp only [eqToHom_trans_assoc]; rfl

end RMHelper

section FiberRatioBaseMain

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Global Fiber Determinant Theorem on all of `ℍ^F`:** upgrades `hodgeIso_fiber_det_on_ball`
from an open ball around `τ₁` to EVERY `τ : HilbertHalfSpace F` by analytic continuation of
`trivRatioScalar`. -/
theorem hodgeIso_fiber_det_all_tau
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0₁ p0₂ : ℕ} {e₁ e₂ : F}
    {he₁ : IsOddPolChoice P₁ p0₁ e₁} {he₂ : IsOddPolChoice P₂ p0₂ e₂}
    {n₁ r₁ n₂ r₂ : ℕ} {hn₁ : Odd n₁} {hr₁ : Odd r₁} {hr1₁ : 1 < r₁}
    {hn₂ : Odd n₂} {hr₂ : Odd r₂} {hr1₂ : 1 < r₂} {i₁ i₂ : ℕ}
    [Finite (RMLevelIndex P₁ e₁ (r₁ ^ i₁ * (r₁ * r₁ * n₁)))]
    [Finite (RMLevelIndex P₂ e₂ (r₂ ^ i₂ * (r₂ * r₂ * n₂)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C₁ : RMLevelClosure P₁ he₁ hn₁ hr₁ hr1₁ i₁ ιO}
    {C₂ : RMLevelClosure P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO}
    (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr₁ hr1₁ i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO C₂)
    {W : Scheme.{0}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormalScheme W]
    {K : Type} [Field K] [Algebra K ℂ] (eSpec : Spec W.functionField ≅ Spec (.of K))
    (u₁ : W ⟶ X₁.U_ab.toScheme) (u₂ : W ⟶ X₂.U_ab.toScheme)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hlat : ∀ v : Fin 2 → F, v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) →
      v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F))
    (Q₀_quot : AbelianScheme W) [SmoothOfRelativeDimension (Module.finrank ℚ F) Q₀_quot.toOver.hom]
    (πQ : (rmAbelianScheme X₁).baseChange u₁ ⟶ Q₀_quot) [Etale (AbelianScheme.toOverHom πQ).left]
    (eℂ : Q₀_quot.baseChange (genericComplexPt eSpec) ≅
      ((rmAbelianScheme X₂).baseChange u₂).baseChange (genericComplexPt eSpec))
    (heℂ_aut : ∀ σ : ℂ ≃ₐ[K] ℂ,
      semilinearFiberAut Q₀_quot (autSpec_comp_genericComplexPt eSpec σ) ≫
          (AbelianScheme.toOverHom eℂ.hom).left =
        (AbelianScheme.toOverHom eℂ.hom).left ≫
          semilinearFiberAut ((rmAbelianScheme X₂).baseChange u₂) (autSpec_comp_genericComplexPt eSpec σ))
    {Y : Scheme.{0}} [IsIntegral Y] (sY : Y ⟶ Spec (.of ℂ)) (pY : Y ⟶ W)
    (D : ComplexUniformisationData F Y ⊤ sY)
    (τ₁ : HilbertHalfSpace F) (hτ₁ : (D.η τ₁ ≫ (⊤ : Y.Opens).ι) ≫ pY = genericComplexPt eSpec)
    (hη₁ : ∀ τ, (D.η τ ≫ (⊤ : Y.Opens).ι) ≫ pY ≫ u₁ = X₁.ηU τ)
    (hη₂ : ∀ τ, (D.η τ ≫ (⊤ : Y.Opens).ι) ≫ pY ≫ u₂ = X₂.ηU (γ • τ))
    (h_exp_τ₁ :
      let eA₁ := abelianBaseChangeCompIso (rmAbelianScheme X₁) u₁ (genericComplexPt eSpec) ≪≫
        eqToIso (congrArg (rmAbelianScheme X₁).baseChange (by rw [← hτ₁, Category.assoc]; exact hη₁ τ₁))
      let eA₂ := abelianBaseChangeCompIso (rmAbelianScheme X₂) u₂ (genericComplexPt eSpec) ≪≫
        eqToIso (congrArg (rmAbelianScheme X₂).baseChange (by rw [← hτ₁, Category.assoc]; exact hη₂ τ₁))
      ∀ v : RMComplexSpace F,
        (X₁.u τ₁).expMap v ≫
            AbelianScheme.toOverHom (eA₁.inv ≫
              BoundaryFrame.baseChangeMap (genericComplexPt eSpec) πQ ≫ eℂ.hom ≫ eA₂.hom) =
          (X₂.u (γ • τ₁)).expMap (rmMoebiusMap 1 γ τ₁ v))
    (e_iso :
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X₁).toOver.hom := X₁.relDim
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X₂).toOver.hom := X₂.relDim
      haveI := smooth_baseChange (rmAbelianScheme X₁) (Module.finrank ℚ F) u₁
      haveI := smooth_baseChange (rmAbelianScheme X₂) (Module.finrank ℚ F) u₂
      globalHodgeLine W ((rmAbelianScheme X₂).baseChange u₂) (Module.finrank ℚ F) ≅
        globalHodgeLine W ((rmAbelianScheme X₁).baseChange u₁) (Module.finrank ℚ F))
    (he_at_τ₁ :
      let g := Module.finrank ℚ F
      haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₁).toOver.hom := X₁.relDim
      haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₂).toOver.hom := X₂.relDim
      haveI := smooth_baseChange (rmAbelianScheme X₁) g u₁
      haveI := smooth_baseChange (rmAbelianScheme X₂) g u₂
      (InvertibleSheaf.pullback (genericComplexPt eSpec)).map e_iso.hom ≫
          (rmPullbackTriv X₁ u₁ (genericComplexPt eSpec) τ₁ (by rw [← hτ₁, Category.assoc]; exact hη₁ τ₁)).hom =
        (rmPullbackTriv X₂ u₂ (genericComplexPt eSpec) (γ • τ₁) (by rw [← hτ₁, Category.assoc]; exact hη₂ τ₁)).hom ≫
          ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
            (toSpecℂ ⊤ (rmMoebiusMap 1 γ τ₁).toLinearMap.det)))
    (τ : HilbertHalfSpace F) :
    let g := Module.finrank ℚ F
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₁).toOver.hom := X₁.relDim
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₂).toOver.hom := X₂.relDim
    haveI := smooth_baseChange (rmAbelianScheme X₁) g u₁
    haveI := smooth_baseChange (rmAbelianScheme X₂) g u₂
    let x := (D.η τ ≫ (⊤ : Y.Opens).ι) ≫ pY
    (InvertibleSheaf.pullback x).map e_iso.hom ≫
        (rmPullbackTriv X₁ u₁ x τ (by rw [Category.assoc]; exact hη₁ τ)).hom =
      (rmPullbackTriv X₂ u₂ x (γ • τ) (by rw [Category.assoc]; exact hη₂ τ)).hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
          (toSpecℂ ⊤ (rmMoebiusMap 1 γ τ).toLinearMap.det)) := by
  intro g x
  have := rmAbelianScheme_smooth X₁; have := rmAbelianScheme_smooth X₂
  have := smooth_baseChange (rmAbelianScheme X₁) g u₁; have := smooth_baseChange (rmAbelianScheme X₂) g u₂
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨(D.η τ₁ ≫ (⊤ : Y.Opens).ι) specCPt, trivial⟩⟩
  let τOf : (InfinitePlace F → ℂ) → HilbertHalfSpace F := fun w j ↦ UpperHalfPlane.ofComplex (w j)
  let yPt : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ W) := fun τ' ↦ (D.η τ' ≫ (⊤ : Y.Opens).ι) ≫ pY
  have h_hol_W : ∀ z ∈ halfSpaceSet F, New.HolomorphicAt (fun w ↦ yPt (τOf w)) z :=
    fun z hz ↦ (D.h_hol z hz).comp_hom pY
  have hyη₁ : ∀ τ', yPt τ' ≫ u₁ = X₁.ηU τ' := fun τ' ↦ by dsimp only [yPt]; rw [Category.assoc]; exact hη₁ τ'
  have hyη₂ : ∀ τ', yPt τ' ≫ u₂ = X₂.ηU (γ • τ') := fun τ' ↦ by dsimp only [yPt]; rw [Category.assoc]; exact hη₂ τ'
  obtain ⟨ε, hε, _, hball⟩ := hodgeIso_fiber_det_on_ball X₁ X₂ eSpec u₁ u₂ hγ hlat
    Q₀_quot πQ eℂ heℂ_aut yPt τ₁ hτ₁ hyη₁ hyη₂ h_hol_W h_exp_τ₁ e_iso he_at_τ₁
  have hp₁ : ∀ τ', D.η τ' ≫ ((⊤ : Y.Opens).ι ≫ pY ≫ u₁) = X₁.ηU τ' := fun τ' ↦ by
    rw [← Category.assoc]; exact hη₁ τ'
  have hp₂ : ∀ τ', D.η τ' ≫ ((⊤ : Y.Opens).ι ≫ pY ≫ u₂) = X₂.ηU (γ • τ') := fun τ' ↦ by
    rw [← Category.assoc]; exact hη₂ τ'
  have h_u1_hol : ∀ z₀ ∈ halfSpaceSet F, New.HolomorphicAt
      (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
        ((transportUniformisation (A := X₁.A_U) (hp₁ (τOf q.1)).symm (X₁.u (τOf q.1))).expMap q.2).left ≫
          Limits.pullback.fst (rmAbelianScheme X₁).toOver.hom (D.η (τOf q.1) ≫ ((⊤ : Y.Opens).ι ≫ pY ≫ u₁)))
      (z₀, 0) := fun z₀ hz₀ ↦
    (funext fun q ↦ transportUniformisation_expMap_fst (A := X₁.A_U) (hp₁ _).symm (X₁.u _) q.2 :
      (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦ _) =
        fun q ↦ atGeneric (X₁.u (τOf q.1)).expMap q.2 ≫ ((Over.mapPullbackAdj (X₁.ηU (τOf q.1))).counit.app X₁.A_U).left).symm ▸
      rmUniformisation_holomorphicAt P₁ he₁ hn₁ hr₁ hr1₁ i₁ ιO X₁ hz₀ 0
  have h_u2_hol : ∀ z₀ ∈ halfSpaceSet F, New.HolomorphicAt
      (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
        ((transportUniformisation (A := X₂.A_U) (hp₂ (τOf q.1)).symm (X₂.u (γ • τOf q.1))).expMap q.2).left ≫
          Limits.pullback.fst (rmAbelianScheme X₂).toOver.hom (D.η (τOf q.1) ≫ ((⊤ : Y.Opens).ι ≫ pY ≫ u₂)))
      (z₀, 0) := fun z₀ hz₀ ↦ by
    let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) := fun z w ↦ ((γ • τOf z) w : ℂ)
    let g₂ : (InfinitePlace F → ℂ) × RMComplexSpace F → (InfinitePlace F → ℂ) × RMComplexSpace F :=
      fun q ↦ (mob q.1, q.2)
    have hmob_mem : mob z₀ ∈ halfSpaceSet F := fun w ↦ ((γ • τOf z₀) w).im_pos
    have hfst : AnalyticAt ℂ (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦ q.1) (z₀, 0) :=
      (ContinuousLinearMap.fst ℂ (InfinitePlace F → ℂ) (RMComplexSpace F)).analyticAt (z₀, 0)
    have hsnd : AnalyticAt ℂ (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦ q.2) (z₀, 0) :=
      (ContinuousLinearMap.snd ℂ (InfinitePlace F → ℂ) (RMComplexSpace F)).analyticAt (z₀, 0)
    have hmob_an : AnalyticAt ℂ mob z₀ := analyticAt_gl2Plus_mobius hγ hz₀
    have hcomp : AnalyticAt ℂ (mob ∘ fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦ q.1) (z₀, 0) :=
      hmob_an.comp hfst
    have hg₂ : AnalyticAt ℂ g₂ (z₀, (0 : RMComplexSpace F)) := hcomp.prod hsnd
    let φ₂ : (InfinitePlace F → ℂ) × RMComplexSpace F → (Spec (.of ℂ) ⟶ X₂.A_U.left) := fun p ↦
      atGeneric (X₂.u (fun w ↦ UpperHalfPlane.ofComplex (p.1 w))).expMap p.2 ≫
        ((Over.mapPullbackAdj (X₂.ηU (fun w ↦ UpperHalfPlane.ofComplex (p.1 w)))).counit.app X₂.A_U).left
    have hφ₂ : New.HolomorphicAt φ₂ (g₂ (z₀, 0)) :=
      rmUniformisation_holomorphicAt P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO X₂ hmob_mem 0
    have heq : (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
          ((transportUniformisation (A := X₂.A_U) (hp₂ (τOf q.1)).symm (X₂.u (γ • τOf q.1))).expMap q.2).left ≫
            Limits.pullback.fst (rmAbelianScheme X₂).toOver.hom (D.η (τOf q.1) ≫ ((⊤ : Y.Opens).ι ≫ pY ≫ u₂))) =
        fun q ↦ φ₂ (g₂ q) := by
      funext q
      have hof : (fun w ↦ UpperHalfPlane.ofComplex (mob q.1 w)) = γ • τOf q.1 :=
        funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos ((γ • τOf q.1) w).im_pos
      dsimp only [φ₂, g₂]; rw [hof]
      exact transportUniformisation_expMap_fst (A := X₂.A_U) (hp₂ _).symm (X₂.u _) q.2
    rw [heq]; exact hφ₂.comp hg₂
  let fam₁ := rmBaseHodgeFamily X₁ sY pY D u₁ id hη₁ h_u1_hol
  let fam₂ := rmBaseHodgeFamily X₂ sY pY D u₂ (γ • ·) hη₂ h_u2_hol
  let F2 : SameBaseHodgeFamily fam₁ :=
    { S := fam₂.S, A := fam₂.A, g := fam₂.g, instSmoothA := fam₂.instSmoothA, hg := fam₂.hg,
      p_U := fam₂.p_U, h_add := fam₂.h_add, u := fam₂.u, h0 := fam₂.h0, h_u_hol := fam₂.h_u_hol }
  let L_W := globalHodgeLine W ((rmAbelianScheme X₂).baseChange u₂) g
  let ℒ := (InvertibleSheaf.pullback pY).obj L_W
  let e₁_Y := rmBaseHodgeIso X₁ pY u₁ L_W e_iso; let e₂_Y := rmBaseHodgeIso X₂ pY u₂ L_W (Iso.refl L_W)
  have htr_ratio (τ' : HilbertHalfSpace F) :
      (InvertibleSheaf.pullback ((D.η τ' ≫ (⊤ : Y.Opens).ι) ≫ pY)).map e_iso.hom ≫
          (rmPullbackTriv X₁ u₁ ((D.η τ' ≫ (⊤ : Y.Opens).ι) ≫ pY) τ' (hyη₁ τ')).hom =
        (rmPullbackTriv X₂ u₂ ((D.η τ' ≫ (⊤ : Y.Opens).ι) ≫ pY) (γ • τ') (hyη₂ τ')).hom ≫
          ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
            (toSpecℂ ⊤ (trivRatioScalar fam₁ F2 ℒ e₁_Y e₂_Y τ'))) := by
    have h1 := trivOfIso_eq_rmPullbackTriv X₁ sY pY D u₁ id hη₁ h_u1_hol L_W e_iso τ'
    have h2 := trivOfIso_eq_rmPullbackTriv X₂ sY pY D u₂ (γ • ·) hη₂ h_u2_hol L_W (Iso.refl L_W) τ'
    have hrat := trivOfIso_eq_comp_trivRatioScalar fam₁ F2 ℒ e₁_Y e₂_Y τ'
    dsimp only [id_eq] at h1
    change (trivOfIso fam₁ ℒ e₁_Y τ').hom = _ at h1
    change (trivOfIso F2.toHodgePullbackFamily ℒ e₂_Y τ').hom = _ at h2
    have hcomb := h1.symm.trans (hrat.trans (congrArg (· ≫ _) h2))
    rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp] at hcomb
    have hcomb' := hcomb.trans (Category.assoc
      ((InvertibleSheaf.pullbackComp (D.η τ' ≫ (⊤ : Y.Opens).ι) pY).hom.app L_W) _ _)
    have hinv := congrArg (((InvertibleSheaf.pullbackComp (D.η τ' ≫ (⊤ : Y.Opens).ι) pY).inv.app L_W) ≫ ·) hcomb'
    rw [Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc] at hinv
    exact hinv
  let z₁ : InfinitePlace F → ℂ := fun w ↦ (τ₁ w : ℂ)
  have hz₁ : z₁ ∈ halfSpaceSet F := fun w ↦ (τ₁ w).im_pos
  have hev : (fun z ↦ trivRatioScalar fam₁ F2 ℒ e₁_Y e₂_Y (τOf z)) =ᶠ[𝓝 z₁]
      fun z ↦ (rmMoebiusMap 1 γ (τOf z)).toLinearMap.det := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hε)] with z hz
    have hR := hball z hz
    dsimp only [yPt] at hR
    have hinv := congrArg ((rmPullbackTriv X₂ u₂ ((D.η (τOf z) ≫ (⊤ : Y.Opens).ι) ≫ pY)
        (γ • τOf z) (hyη₂ (τOf z))).inv ≫ ·) ((htr_ratio (τOf z)).symm.trans hR)
    rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at hinv
    exact smul_eq_smul_imp_eq hinv
  have hval : trivRatioScalar fam₁ F2 ℒ e₁_Y e₂_Y τ = (rmMoebiusMap 1 γ τ).toLinearMap.det := by
    have h := trivRatioScalar_eq_of_eventuallyEq fam₁ F2 ℒ e₁_Y e₂_Y
      (fun z ↦ (rmMoebiusMap 1 γ (τOf z)).toLinearMap.det)
      (differentiableOn_det_rmMoebiusMap γ) hz₁ hev τ
    simpa only [τOf, show (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ from
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos] using h
  dsimp only [x]; rw [← hval]; exact htr_ratio τ

end FiberRatioBaseMain

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
