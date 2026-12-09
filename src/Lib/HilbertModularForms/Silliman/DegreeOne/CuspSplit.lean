module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CompletedStalkSplitO
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormalCodimTwo
public import Lib.HilbertModularForms.Silliman.DegreeOne.BaseChangeGeom
public import Lib.HilbertModularForms.Silliman.DegreeOne.BaseChangeTwistSurj
public import Lib.HilbertModularForms.Silliman.DegreeOne.BdryBaseChange
public import Lib.HilbertModularForms.Silliman.DegreeOne.CompletedSplitOfAffineSection
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesMorphLocDef
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesSplitInf
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Global Completed-Stalk Equivariant Splittings on `Y'` (`g = 1`, `#11`)

Pulls back the `B.RLoc`-level equivariant infinity-chart section `exists_inf_equivariant_section`
along `p_O : Y' ⟶ yMid` to `V' = p_O ⁻¹ᵁ (j_inf B pe).opensRange`, applies
`hasCompletedStalkSplit_of_affine_section` on `Set.range iBdry'.base` and
`ConstTerm.exists_hsplit_all_of_cusp_split` off `Set.range iBdry'.base`, and transports back
along `(e𝒬' ...).symm` to discharge `hsplit` in `exists_odd_surj_yMid_baseChange`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman
  Lib.HilbertModularForms.Silliman.IntegralConstTerm

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section CuspSplit

attribute [local instance] trivMulActionFinTwo rLocAlgExt

private lemma hasCompletedStalkSplit_of_comp_iso {Y : Scheme.{0}} {G : Type*} [Monoid G]
    {ℰ 𝒬 𝒬' : Y.Modules} {ρℰ : G →* CategoryTheory.End ℰ} {ρ𝒬 : G →* CategoryTheory.End 𝒬}
    {ρ𝒬' : G →* CategoryTheory.End 𝒬'} {φ : ℰ ⟶ 𝒬} {y : Y} (e : 𝒬 ≅ 𝒬')
    (he : SheafEquivariant ρ𝒬 ρ𝒬' e.hom)
    (h : ConstTerm.HasCompletedStalkSplit ρℰ ρ𝒬' (φ ≫ e.hom) y) :
    ConstTerm.HasCompletedStalkSplit ρℰ ρ𝒬 φ y := by
  obtain ⟨s, hsΓ, hsG, hs⟩ := h
  let I := IsLocalRing.maximalIdeal (Y.presheaf.stalk y)
  have heq_stalk (g : G) :
      e.hom.stalkₗ y ∘ₗ (ρ𝒬 g).asHom.stalkₗ y = (ρ𝒬' g).asHom.stalkₗ y ∘ₗ e.hom.stalkₗ y := by
    rw [← Scheme.Modules.Hom.stalkₗ_comp, ← Scheme.Modules.Hom.stalkₗ_comp, he g]
  have hcomp_inv : e.inv.stalkₗ y ∘ₗ e.hom.stalkₗ y = LinearMap.id := by
    rw [← Scheme.Modules.Hom.stalkₗ_comp, e.hom_inv_id, Scheme.Modules.Hom.stalkₗ_id]
  refine ⟨s.comp (AdicCompletion.map I (e.hom.stalkₗ y)).toAddMonoidHom,
    fun a x ↦ ?_, fun g x ↦ ?_, fun x ↦ ?_⟩
  · change s (AdicCompletion.map I (e.hom.stalkₗ y) (globalToCompletedStalk Y y a • x)) =
      globalToCompletedStalk Y y a • s (AdicCompletion.map I (e.hom.stalkₗ y) x)
    rw [LinearMap.map_smul, hsΓ]
  · change s (AdicCompletion.map I (e.hom.stalkₗ y)
        (AdicCompletion.map I ((ρ𝒬 g).asHom.stalkₗ y) x)) =
      AdicCompletion.map I ((ρℰ g).asHom.stalkₗ y) (s (AdicCompletion.map I (e.hom.stalkₗ y) x))
    rw [AdicCompletion.map_comp_apply, heq_stalk g, ← AdicCompletion.map_comp_apply]
    exact hsG g _
  · have h1 := hs (AdicCompletion.map I (e.hom.stalkₗ y) x)
    rw [Scheme.Modules.Hom.stalkₗ_comp, ← AdicCompletion.map_comp_apply] at h1
    have h2 := congrArg (AdicCompletion.map I (e.inv.stalkₗ y)) h1
    rw [AdicCompletion.map_comp_apply, AdicCompletion.map_comp_apply, hcomp_inv,
      LinearMap.id_comp, AdicCompletion.map_comp_apply, hcomp_inv,
      AdicCompletion.map_id, LinearMap.id_apply] at h2
    exact h2

private lemma pushforwardBaseChange_tilde_toOpen_eq {A A' : CommRingCat} {Y Y' : Scheme.{0}}
    (φ_inc : A ⟶ A') (i : Spec A ⟶ Y) (i' : Spec A' ⟶ Y') (g : Y' ⟶ Y)
    (w : CommSq (Spec.map φ_inc) i' i g)
    {M₀ : ModuleCat A} {M₁ : ModuleCat A'}
    (α : (ModuleCat.extendScalars φ_inc.hom).obj M₀ ⟶ M₁)
    (V : Y.Opens) (hV : i ⁻¹ᵁ V = ⊤) (m₀ : M₀) :
    (((Scheme.Modules.pushforwardBaseChange w).app (tilde M₀)) ≫
      (Scheme.Modules.pushforward i').map
        ((tildeFunctorCompPullbackIso φ_inc).hom.app M₀ ≫ tilde.map α)).app (g ⁻¹ᵁ V)
        (g.pullbackSections ((Scheme.Modules.pushforward i).obj (tilde M₀)) V
          ((tilde.toOpen M₀ (i ⁻¹ᵁ V)).hom m₀)) =
      (tilde.toOpen M₁ (i' ⁻¹ᵁ (g ⁻¹ᵁ V))).hom
        (α.hom (((ModuleCat.extendRestrictScalarsAdj φ_inc.hom).unit.app M₀).hom m₀)) := by
  let q := Spec.map φ_inc
  have hV' : i' ⁻¹ᵁ (g ⁻¹ᵁ V) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage, ← w.w, Scheme.Hom.comp_preimage, hV, Scheme.Hom.preimage_top]
  let s₀ : Γ(tilde M₀, ⊤) := (tilde.toOpen M₀ ⊤).hom m₀
  let u₀ : Γ((Scheme.Modules.pullback q).obj (tilde M₀), ⊤) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app (tilde M₀)).app ⊤ s₀
  have hstep1 : ((Scheme.Modules.pushforwardBaseChange w).app (tilde M₀)).app (g ⁻¹ᵁ V)
        (g.pullbackSections ((Scheme.Modules.pushforward i).obj (tilde M₀)) V
          ((tilde.toOpen M₀ (i ⁻¹ᵁ V)).hom m₀)) =
      ((Scheme.Modules.pullback q).obj (tilde M₀)).presheaf.map (eqToHom hV').op u₀ := by
    let sV₀ : Γ((Scheme.Modules.pushforward i).obj (tilde M₀), V) :=
      (tilde.toOpen M₀ (i ⁻¹ᵁ V)).hom m₀
    refine (Scheme.Modules.pushforwardBaseChange_app_app_pullbackSections w (tilde M₀) V sV₀).trans ?_
    have hsV' : (sV₀ : Γ(tilde M₀, i ⁻¹ᵁ V)) = (tilde M₀).presheaf.map (eqToHom hV).op s₀ := rfl
    rw [show q.pullbackSections (tilde M₀) (i ⁻¹ᵁ V) sV₀ =
        q.pullbackSections (tilde M₀) (i ⁻¹ᵁ V) ((tilde M₀).presheaf.map (eqToHom hV).op s₀) from
        congrArg (q.pullbackSections (tilde M₀) (i ⁻¹ᵁ V)) hsV',
      ← q.pullbackSections_restrict (tilde M₀) ⊤ (eqToHom hV) s₀,
      ← ConcreteCategory.comp_apply, ← ((Scheme.Modules.pullback q).obj (tilde M₀)).presheaf.map_comp,
      ← op_comp]
    have heq_hom : (TopologicalSpace.Opens.map q.base).map (eqToHom hV) =
        eqToHom (by rw [hV] : q ⁻¹ᵁ (i ⁻¹ᵁ V) = q ⁻¹ᵁ ⊤) := Subsingleton.elim _ _
    rw [heq_hom, eqToHom_trans, q.pullbackSections_apply]
    rfl
  let γ : (Scheme.Modules.pullback q).obj (tilde M₀) ⟶ tilde M₁ :=
    (tildeFunctorCompPullbackIso φ_inc).hom.app M₀ ≫ tilde.map α
  change ((Scheme.Modules.pushforward i').map γ).app (g ⁻¹ᵁ V)
      (((Scheme.Modules.pushforwardBaseChange w).app (tilde M₀)).app (g ⁻¹ᵁ V) _) = _
  rw [hstep1, Scheme.Modules.pushforward_map_app]
  have hnat : γ.app (i' ⁻¹ᵁ (g ⁻¹ᵁ V))
        (((Scheme.Modules.pullback q).obj (tilde M₀)).presheaf.map (eqToHom hV').op u₀) =
      (tilde M₁).presheaf.map (eqToHom hV').op (γ.app ⊤ u₀) :=
    PresheafOfModules.naturality_apply γ.val (eqToHom hV').op u₀
  have htop : γ.app ⊤ u₀ = (tilde.toOpen M₁ ⊤).hom
      (α.hom (((ModuleCat.extendRestrictScalarsAdj φ_inc.hom).unit.app M₀).hom m₀)) := by
    change (tilde.map α).app ⊤ (((tildeFunctorCompPullbackIso φ_inc).hom.app M₀).app ⊤ u₀) = _
    have h1 := tildeFunctorCompPullbackIso_hom_app_unit_toOpen (φ := φ_inc) M₀ m₀
    change (tilde.map α).app ⊤ (((tildeFunctorCompPullbackIso φ_inc).hom.app M₀).val.app (op ⊤)
        (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app (tilde M₀)).val.app (op ⊤)
          ((tilde.toOpen M₀ ⊤).hom m₀))) = _
    rw [h1]
    exact ConcreteCategory.congr_hom (tilde.toOpen_map_app α ⊤) _
  exact hnat.trans (congrArg ((tilde M₁).presheaf.map (eqToHom hV').op) htop)

variable {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m] {hm : 0 < m}
  {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}

/-- Equivariant additive section of `φ_loc_base` over the open `V := (j_inf B pe).opensRange`. -/
private lemma exists_opensRange_equivariant_section {w : ℕ}
    {B : RLocCyclotomicBridge p hm hcop E} (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe))
    (hw_odd : Odd w) (hw13 : 13 ≤ w) (W : BaseCuspWeightForm B pe w) :
    ∃ sV : bdryMod B pe →+ Γ(ℰ₀ B W, (j_inf B pe).opensRange),
      (∀ (a : (ZMod (pe * m))ˣ) (φ : bdryMod B pe),
        (ρℰ₀ B W a).asHom.app (j_inf B pe).opensRange (sV φ) = sV (ρbdryMod B pe hpe a φ)) ∧
      (∀ φ : bdryMod B pe,
        (φ_loc_base C hcop_pe hpe hw_odd hw13 W).app (j_inf B pe).opensRange (sV φ) =
          (tilde.toOpen (R := CommRingCat.of (bdryRing B pe))
            (ModuleCat.of (bdryRing B pe) (bdryMod B pe))
            (iBdry C hcop_pe ⁻¹ᵁ (j_inf B pe).opensRange)).hom φ) := by
  let j := j_inf B pe
  let V := j.opensRange
  let E₀ := ℰ₀ B W
  let N₁ := (Scheme.Modules.restrictFunctor j).obj E₀
  let N₂ := (Scheme.Modules.pushforward (i_inf C hcop_pe)).obj (M_bdry B pe)
  obtain ⟨s, _, hs_act, hs_phi⟩ := exists_inf_equivariant_section C hcop_pe hpe hw_odd hw13 W
  have hpre_j : j ⁻¹ᵁ V = ⊤ := j.preimage_opensRange
  have hu_iso : IsIso (((Scheme.Modules.restrictAdjunction j).unit.app E₀).app V) :=
    Scheme.Modules.isIso_restrictAdjunction_unit_app_app j E₀ le_rfl
  let uV := ((Scheme.Modules.restrictAdjunction j).unit.app E₀).app V
  let uV_inv := @inv _ _ _ _ uV hu_iso
  let sV : bdryMod B pe →+ Γ(E₀, V) :=
    { toFun := fun φ ↦ uV_inv.hom (N₁.presheaf.map (eqToHom hpre_j).op (s φ))
      map_zero' := by rw [map_zero, map_zero]; exact map_zero uV_inv.hom
      map_add' := fun φ₁ φ₂ ↦ by rw [map_add, map_add]; exact map_add uV_inv.hom _ _ }
  have huV_sV : ∀ φ : bdryMod B pe, uV (sV φ) = N₁.presheaf.map (eqToHom hpre_j).op (s φ) :=
    fun φ ↦ ConcreteCategory.congr_hom (@IsIso.inv_hom_id _ _ _ _ uV hu_iso)
      (N₁.presheaf.map (eqToHom hpre_j).op (s φ))
  refine ⟨sV, fun a φ ↦ ?_, fun φ ↦ ?_⟩
  · have huV_inj : Function.Injective uV :=
      ((ConcreteCategory.isIso_iff_bijective uV).mp hu_iso).1
    apply huV_inj
    have hnat : uV ((ρℰ₀ B W a).asHom.app V (sV φ)) =
        ((Scheme.Modules.restrictFunctor j).map (ρℰ₀ B W a).asHom).app (j ⁻¹ᵁ V) (uV (sV φ)) :=
      ConcreteCategory.congr_hom
        (congrArg (fun h ↦ h.app V)
          ((Scheme.Modules.restrictAdjunction j).unit.naturality (ρℰ₀ B W a).asHom)) (sV φ)
    rw [hnat, huV_sV φ, huV_sV (ρbdryMod B pe hpe a φ)]
    exact (PresheafOfModules.naturality_apply
      ((Scheme.Modules.restrictFunctor j).map (ρℰ₀ B W a).asHom).val (eqToHom hpre_j).op (s φ)).trans
      (congrArg (N₁.presheaf.map (eqToHom hpre_j).op) (hs_act a φ))
  · let ψ := φ_loc_inf_hom C hcop_pe hpe hw_odd hw13 W
    have hψ_V : ψ.app (j ⁻¹ᵁ V) (N₁.presheaf.map (eqToHom hpre_j).op (s φ)) =
        N₂.presheaf.map (eqToHom hpre_j).op (ψ.app ⊤ (s φ)) :=
      PresheafOfModules.naturality_apply ψ.val (eqToHom hpre_j).op (s φ)
    have hψ_sV : ψ.app (j ⁻¹ᵁ V) (uV (sV φ)) =
        N₂.presheaf.map (eqToHom hpre_j).op
          ((tilde.toOpen (R := CommRingCat.of (bdryRing B pe))
            (ModuleCat.of (bdryRing B pe) (bdryMod B pe)) ⊤).hom φ) :=
      (congrArg (ψ.app (j ⁻¹ᵁ V)) (huV_sV φ)).trans
        (hψ_V.trans (congrArg (N₂.presheaf.map (eqToHom hpre_j).op) (hs_phi φ)))
    dsimp only [φ_loc_base]; delta 𝒬_loc
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply, Scheme.Modules.pushforward_map_app]
    change ((Scheme.Modules.pushforwardCongr (i_inf_comp_j_inf C hcop_pe)).hom.app
          (M_bdry B pe)).app V
        (((Scheme.Modules.pushforwardComp (i_inf C hcop_pe) j).hom.app (M_bdry B pe)).app V
          (ψ.app (j ⁻¹ᵁ V) (uV (sV φ)))) = _
    rw [hψ_sV, Scheme.Modules.pushforwardComp_hom_app_app,
      Scheme.Modules.pushforwardCongr_hom_app_app]
    let e₁ : iBdry C hcop_pe ⁻¹ᵁ V ⟶ (i_inf C hcop_pe ≫ j) ⁻¹ᵁ V :=
      eqToHom (by rw [i_inf_comp_j_inf C hcop_pe])
    let e₂ : (i_inf C hcop_pe ≫ j) ⁻¹ᵁ V ⟶ i_inf C hcop_pe ⁻¹ᵁ (j ⁻¹ᵁ V) :=
      eqToHom (Scheme.Hom.comp_preimage (i_inf C hcop_pe) j V)
    let e₃ : i_inf C hcop_pe ⁻¹ᵁ (j ⁻¹ᵁ V) ⟶ i_inf C hcop_pe ⁻¹ᵁ ⊤ :=
      (TopologicalSpace.Opens.map (i_inf C hcop_pe).base).map (eqToHom hpre_j)
    let t₀ : (M_bdry B pe).presheaf.obj (op (i_inf C hcop_pe ⁻¹ᵁ ⊤)) :=
      (tilde.toOpen (R := CommRingCat.of (bdryRing B pe))
        (ModuleCat.of (bdryRing B pe) (bdryMod B pe)) ⊤).hom φ
    change (M_bdry B pe).presheaf.map e₁.op
        ((M_bdry B pe).presheaf.map e₂.op
          ((M_bdry B pe).presheaf.map e₃.op t₀)) = _
    rw [← (M_bdry B pe).presheaf.map_comp_apply, ← (M_bdry B pe).presheaf.map_comp_apply]
    rfl

/-- **Global completed-stalk splitting on `Y'` (`g = 1`):** for every odd weight `w ≥ 13`,
`W : BaseCuspWeightForm B pe w`, and every point `y : Y'`, `p_O^* (φ_loc_base ...)` admits a
`Γ(Y', ⊤)`-linear `(ZMod (pe * m))ˣ`-equivariant completed-stalk splitting at `y`. -/
theorem hasCompletedStalkSplit_yMid_baseChange {w : ℕ}
    {B : RLocCyclotomicBridge p hm hcop E} (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe))
    (hw_odd : Odd w) (hw13 : 13 ≤ w) (W : BaseCuspWeightForm B pe w)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (y : Y' B (dvd_mul_left m pe) R) :
    ConstTerm.HasCompletedStalkSplit
      (ConstTerm.pullbackAction (p_O B (dvd_mul_left m pe) R) (ρℰ₀ B W))
      (ConstTerm.pullbackAction (p_O B (dvd_mul_left m pe) R) (ρ𝒬_loc C hcop_pe hpe))
      ((Scheme.Modules.pullback (p_O B (dvd_mul_left m pe) R)).map
        (φ_loc_base C hcop_pe hpe hw_odd hw13 W)) y := by
  classical
  have hN3 : 3 ≤ pe * m := three_le_mul_of_hpe m Fact.out hpe
  have : IsClosedImmersion (iBdry' C hcop_pe R) := isClosedImmersion_iBdry' C hN3 hcop_pe R
  let R' := ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R
  let g := p_O B (dvd_mul_left m pe) R
  let eQ := e𝒬' C hN3 hcop_pe R
  let φ' := (Scheme.Modules.pullback g).map (φ_loc_base C hcop_pe hpe hw_odd hw13 W) ≫ eQ.hom
  refine hasCompletedStalkSplit_of_comp_iso eQ (e𝒬'_equivariant C hN3 hcop_pe hpe R) ?_
  refine ConstTerm.exists_hsplit_all_of_cusp_split (iBdry' C hcop_pe R)
    (ConstTerm.pullbackAction g (ρℰ₀ B W)) (tildeAction (ρbdryMod' hpe R')) φ'
    (fun y₀ hy₀ ↦ ?_) y
  let V := (j_inf B pe).opensRange
  have hpre_i : iBdry C hcop_pe ⁻¹ᵁ V = ⊤ := by
    rw [← i_inf_comp_j_inf C hcop_pe, Scheme.Hom.comp_preimage, (j_inf B pe).preimage_opensRange,
      Scheme.Hom.preimage_top]
  have hZV' : Set.range (iBdry' C hcop_pe R).base ⊆ (g ⁻¹ᵁ V : Set _) := by
    rintro _ ⟨z, rfl⟩
    change g.base ((iBdry' C hcop_pe R).base z) ∈ V
    have hz := congrArg (fun (f : Spec (.of (bdryRing' pe m R')) ⟶ yMid B (dvd_mul_left m pe)) ↦
      f.base z) (iBdry'_comp_p_O C hcop_pe R)
    change g.base ((iBdry' C hcop_pe R).base z) =
      (iBdry C hcop_pe).base ((Spec.map (CommRingCat.ofHom (bdryRingMap B pe R))).base z) at hz
    rw [hz]
    change (Spec.map (CommRingCat.ofHom (bdryRingMap B pe R))).base z ∈ iBdry C hcop_pe ⁻¹ᵁ V
    rw [hpre_i]; exact TopologicalSpace.Opens.mem_top _
  obtain ⟨sV, hsV_act, hsV_phi⟩ := exists_opensRange_equivariant_section C hcop_pe hpe hw_odd hw13 W
  let δ (u : Gamma1CuspsUnram pe m) : bdryMod B pe := Pi.single (M := fun _ ↦ B.RLoc) u (1 : B.RLoc)
  let b' (u : Gamma1CuspsUnram pe m) : Γ((Scheme.Modules.pullback g).obj (ℰ₀ B W), g ⁻¹ᵁ V) :=
    g.pullbackSections (ℰ₀ B W) V (sV (δ u))
  have hδ_act : ∀ (a : (ZMod (pe * m))ˣ) (u : Gamma1CuspsUnram pe m),
      ρbdryMod B pe hpe a (δ u) = (cuspKappa a (a • u) : ℤ) • δ (a • u) := fun a u ↦
    bdryMod_ext fun v ↦ by
      change (cuspKappa a v : ℤ) • Pi.single (M := fun _ ↦ B.RLoc) u (1 : B.RLoc) (a⁻¹ • v) =
        (cuspKappa a (a • u) : ℤ) • Pi.single (M := fun _ ↦ B.RLoc) (a • u) (1 : B.RLoc) v
      by_cases hv : v = a • u
      · subst hv; simp [inv_smul_smul]
      · have hne : a⁻¹ • v ≠ u := fun h ↦ hv ((inv_smul_eq_iff.mp h))
        simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hv]
  let eM : bdryMod' pe m R' ≃+ (Gamma1CuspsUnram pe m → R') := AddEquiv.refl _
  refine hasCompletedStalkSplit_of_affine_section
    (s' B (dvd_mul_left m pe) R) (bijective_eR'_yMid B hcop_pe R).2
    (cuspOrbitProj pe m) (iBdry' C hcop_pe R) (iBdry'_comp_s' C hcop_pe R)
    eM (fun _ _ _ ↦ rfl) (g ⁻¹ᵁ V) hZV'
    (fun a u ↦ cuspOrbitProj_smul a u) (fun a u ↦ (cuspKappa a u : ℤ))
    (ConstTerm.pullbackAction g (ρℰ₀ B W)) (ρbdryMod' hpe R') (fun _ _ _ ↦ rfl)
    φ' b' (fun u ↦ ?_) (fun a u ↦ ?_) y₀ hy₀
  · change eQ.hom.app (g ⁻¹ᵁ V)
        (((Scheme.Modules.pullback g).map (φ_loc_base C hcop_pe hpe hw_odd hw13 W)).app (g ⁻¹ᵁ V)
          (g.pullbackSections (ℰ₀ B W) V (sV (δ u)))) = _
    rw [g.pullbackSections_naturality (ℰ₀ B W) V _ (sV (δ u)), hsV_phi (δ u)]
    have hbc := pushforwardBaseChange_tilde_toOpen_eq
      (CommRingCat.ofHom (bdryRingMap B pe R)) (iBdry C hcop_pe) (iBdry' C hcop_pe R) g
      (isPullback_iBdry' C hcop_pe R).toCommSq (bdryModBaseChangeIso B pe R).hom V hpre_i (δ u)
    refine hbc.trans (congrArg _ ((bdryModBaseChangeIso_hom_unit B pe R (δ u)).trans ?_))
    apply bdryMod'_ext; intro v
    change rLocToExtRing B R (Pi.single (M := fun _ ↦ B.RLoc) u 1 v) =
      Pi.single (M := fun _ ↦ R') u 1 v
    by_cases hv : v = u
    · subst hv; simp
    · simp [Pi.single_eq_of_ne hv]
  · change ((Scheme.Modules.pullback g).map (ρℰ₀ B W a).asHom).app (g ⁻¹ᵁ V)
        (g.pullbackSections (ℰ₀ B W) V (sV (δ u))) = _
    rw [g.pullbackSections_naturality (ℰ₀ B W) V _ (sV (δ u)), hsV_act a (δ u), hδ_act a u,
      map_zsmul, map_zsmul]

end CuspSplit

end Lib.HilbertModularForms.Silliman.DegreeOne
