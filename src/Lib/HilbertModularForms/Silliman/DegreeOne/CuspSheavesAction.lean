module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesActionBase
import Mathlib.Tactic.Lemma

/-!
# `(ZMod (pe * m))ˣ`-Action on `ℰ₀ = (π_mid)_* ℱ₀` (`g = 1`)

Constructs `ρℰ₀ : (ZMod (pe * m))ˣ →* CategoryTheory.End (ℰ₀ B W)` together with
`ρℰ₀_global_apply` and `ρℰ₀_smul`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits CongruenceSubgroup IsLocalRing Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient TopologicalSpace
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section AbstractMidPushforward

def midPushforward {X Y : Scheme.{0}} (π : X ⟶ Y) (M : X.Modules)
    {α : X ⟶ X} (hπ : α ≫ π = π) (L : (Scheme.Modules.pushforward α).obj M ⟶ M) :
    (Scheme.Modules.pushforward π).obj M ⟶ (Scheme.Modules.pushforward π).obj M :=
  (Scheme.Modules.pushforwardCongr hπ.symm).hom.app M ≫
    (Scheme.Modules.pushforwardComp α π).inv.app M ≫
    (Scheme.Modules.pushforward π).map L

private def midSec1 {X Y : Scheme.{0}} {f : X ⟶ Y} {M : X.Modules} {U : Y.Opens}
    (s : Γ((Scheme.Modules.pushforward f).obj M, U)) : M.presheaf.obj (op (f ⁻¹ᵁ U)) := s

private def midSecTo {X Y : Scheme.{0}} {f : X ⟶ Y} {M : X.Modules} {U : Y.Opens}
    (x : M.presheaf.obj (op (f ⁻¹ᵁ U))) : Γ((Scheme.Modules.pushforward f).obj M, U) := x

private lemma midPushforward_app {X Y : Scheme.{0}} (π : X ⟶ Y) (M : X.Modules)
    {α : X ⟶ X} (hπ : α ≫ π = π) (L : (Scheme.Modules.pushforward α).obj M ⟶ M) (U : Y.Opens)
    (s : Γ((Scheme.Modules.pushforward π).obj M, U)) :
    (midPushforward π M hπ L).app U s =
      midSecTo (L.app (π ⁻¹ᵁ U) (midSecTo (M.presheaf.map (eqToHom
        (by rw [← Scheme.Hom.comp_preimage, hπ] : α ⁻¹ᵁ π ⁻¹ᵁ U = π ⁻¹ᵁ U)).op (midSec1 s)))) := by
  dsimp only [midPushforward, midSec1, midSecTo]
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  change L.app (π ⁻¹ᵁ U) (((Scheme.Modules.pushforwardCongr hπ.symm).hom.app M).app U s) = _
  congr 1

private lemma midMap_eqToHom_comp {X : Scheme.{0}} (M : X.Modules) {U V W : X.Opens}
    (h1 : V = U) (h2 : W = V) (x : M.presheaf.obj (op U)) :
    M.presheaf.map (eqToHom h2).op (M.presheaf.map (eqToHom h1).op x) =
      M.presheaf.map (eqToHom (h2.trans h1)).op x := by
  simp only [← Functor.map_comp_apply, ← op_comp, eqToHom_trans]

lemma midPushforward_id {X Y : Scheme.{0}} (π : X ⟶ Y) (M : X.Modules)
    {α : X ⟶ X} (hπ : α ≫ π = π) (L : (Scheme.Modules.pushforward α).obj M ⟶ M)
    (hα : α = 𝟙 X)
    (hL : L = (Scheme.Modules.pushforwardCongr hα).hom.app M ≫
      (Scheme.Modules.pushforwardId X).hom.app M) :
    midPushforward π M hπ L = 𝟙 ((Scheme.Modules.pushforward π).obj M) := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  have happ := ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · (π ⁻¹ᵁ U)) hL)
  rw [midPushforward_app]
  have hU : α ⁻¹ᵁ π ⁻¹ᵁ U = π ⁻¹ᵁ U := by rw [← Scheme.Hom.comp_preimage, hπ]
  have hlhs : L.app (π ⁻¹ᵁ U) (midSecTo (M.presheaf.map (eqToHom hU).op (midSec1 s))) =
      midSecTo (M.presheaf.map (eqToHom (congrArg (· ⁻¹ᵁ (π ⁻¹ᵁ U)) hα.symm)).op
        (M.presheaf.map (eqToHom hU).op (midSec1 s))) := by
    rw [happ, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    change ((Scheme.Modules.pushforwardCongr hα).hom.app M).app (π ⁻¹ᵁ U) _ = _
    rw [Scheme.Modules.pushforwardCongr_hom_app_app]; rfl
  rw [hlhs]; dsimp only [midSecTo]; rw [midMap_eqToHom_comp M]
  have hid := ConcreteCategory.congr_hom (M.presheaf.map_id (op (π ⁻¹ᵁ U))) (midSec1 s)
  change M.presheaf.map (𝟙 (op (π ⁻¹ᵁ U))) (midSec1 s) = _; exact hid.trans rfl

lemma midPushforward_comp {X Y : Scheme.{0}} (π : X ⟶ Y) (M : X.Modules)
    {α β αβ : X ⟶ X} (hπa : α ≫ π = π) (hπb : β ≫ π = π) (hπab : αβ ≫ π = π)
    (L_a : (Scheme.Modules.pushforward α).obj M ⟶ M)
    (L_b : (Scheme.Modules.pushforward β).obj M ⟶ M)
    (L_ab : (Scheme.Modules.pushforward αβ).obj M ⟶ M) (hαβ : αβ = α ≫ β)
    (hL : L_ab = (Scheme.Modules.pushforwardCongr hαβ).hom.app M ≫
      (Scheme.Modules.pushforwardComp α β).inv.app M ≫
      (Scheme.Modules.pushforward β).map L_a ≫ L_b) :
    midPushforward π M hπa L_a ≫ midPushforward π M hπb L_b = midPushforward π M hπab L_ab := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  have happ := ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · (π ⁻¹ᵁ U)) hL)
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, midPushforward_app,
    midPushforward_app, midPushforward_app]
  have hUa : α ⁻¹ᵁ π ⁻¹ᵁ U = π ⁻¹ᵁ U := by rw [← Scheme.Hom.comp_preimage, hπa]
  have hUb : β ⁻¹ᵁ π ⁻¹ᵁ U = π ⁻¹ᵁ U := by rw [← Scheme.Hom.comp_preimage, hπb]
  have hUab : α ⁻¹ᵁ β ⁻¹ᵁ π ⁻¹ᵁ U = π ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, ← hαβ, ← Scheme.Hom.comp_preimage, hπab]
  have h1 : midSec1 (midSecTo (L_a.app (π ⁻¹ᵁ U) (midSecTo (M.presheaf.map (eqToHom hUa).op (midSec1 s))))) =
      L_a.app (π ⁻¹ᵁ U) (midSecTo (M.presheaf.map (eqToHom hUa).op (midSec1 s))) := rfl
  have hlhs : L_ab.app (π ⁻¹ᵁ U) (midSecTo (M.presheaf.map (eqToHom
        (by rw [← Scheme.Hom.comp_preimage, hπab] : αβ ⁻¹ᵁ π ⁻¹ᵁ U = π ⁻¹ᵁ U)).op (midSec1 s))) =
      L_b.app (π ⁻¹ᵁ U) (midSecTo (L_a.app (β ⁻¹ᵁ π ⁻¹ᵁ U)
        (midSecTo (M.presheaf.map (eqToHom hUab).op (midSec1 s))))) := by
    rw [happ, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply]
    have hcg : ∀ y : M.presheaf.obj (op (αβ ⁻¹ᵁ π ⁻¹ᵁ U)),
        ((Scheme.Modules.pushforwardCongr hαβ).hom.app M).app (π ⁻¹ᵁ U) (midSecTo y) =
          midSecTo (M.presheaf.map (eqToHom (congrArg (· ⁻¹ᵁ (π ⁻¹ᵁ U)) hαβ.symm)).op y) :=
      fun y ↦ by rw [Scheme.Modules.pushforwardCongr_hom_app_app]; rfl
    change L_b.app (π ⁻¹ᵁ U) (L_a.app (β ⁻¹ᵁ π ⁻¹ᵁ U)
      (((Scheme.Modules.pushforwardCongr hαβ).hom.app M).app (π ⁻¹ᵁ U) (midSecTo _))) = _
    rw [hcg]; dsimp only [midSecTo]; congr 2; rw [midMap_eqToHom_comp M]; rfl
  rw [h1, hlhs]; congr 2
  have hnat := (NatTrans.naturality_apply L_a.mapPresheaf (eqToHom hUb).op)
    (midSecTo (M.presheaf.map (eqToHom hUa).op (midSec1 s)))
  have hLa : ∀ (U V : X.Opens) (p : V = U) (y : M.presheaf.obj (op (α ⁻¹ᵁ U))),
      ((Scheme.Modules.pushforward α).obj M).presheaf.map (eqToHom p).op (midSecTo y) =
        midSecTo (M.presheaf.map (eqToHom (congrArg (α ⁻¹ᵁ ·) p)).op y) := fun _ _ _ _ ↦ rfl
  have hnat' : M.presheaf.map (eqToHom hUb).op (L_a.app (π ⁻¹ᵁ U)
        (midSecTo (M.presheaf.map (eqToHom hUa).op (midSec1 s)))) =
      L_a.app (β ⁻¹ᵁ π ⁻¹ᵁ U) (midSecTo (M.presheaf.map (eqToHom (congrArg (α ⁻¹ᵁ ·) hUb)).op
        (M.presheaf.map (eqToHom hUa).op (midSec1 s)))) := by
    rw [← hLa]; exact hnat.symm
  dsimp only [midSecTo] at hnat' ⊢
  rw [hnat']; congr 1; rw [midMap_eqToHom_comp M]

private lemma midPushforward_global {X Y : Scheme.{0}} (π : X ⟶ Y) (M : X.Modules)
    {α : X ⟶ X} (hπ : α ≫ π = π) (L : (Scheme.Modules.pushforward α).obj M ⟶ M)
    (s : Γ((Scheme.Modules.pushforward π).obj M, ⊤)) :
    let hpre : π ⁻¹ᵁ ⊤ = ⊤ := Scheme.Hom.preimage_top π
    M.presheaf.map (eqToHom hpre.symm).op (midSec1 ((midPushforward π M hπ L).app ⊤ s)) =
      L.app ⊤ (M.presheaf.map (eqToHom hpre.symm).op (midSec1 s)) := by
  intro hpre
  rw [midPushforward_app]
  have hU : α ⁻¹ᵁ π ⁻¹ᵁ ⊤ = π ⁻¹ᵁ ⊤ := by rw [← Scheme.Hom.comp_preimage, hπ]
  have hnat := (NatTrans.naturality_apply L.mapPresheaf (eqToHom hpre.symm).op)
    (midSecTo (M.presheaf.map (eqToHom hU).op (midSec1 s)))
  have hL : ∀ (U V : X.Opens) (p : V = U) (y : M.presheaf.obj (op (α ⁻¹ᵁ U))),
      ((Scheme.Modules.pushforward α).obj M).presheaf.map (eqToHom p).op (midSecTo y) =
        midSecTo (M.presheaf.map (eqToHom (congrArg (α ⁻¹ᵁ ·) p)).op y) := fun _ _ _ _ ↦ rfl
  have hm1 : ∀ x : Γ(M, π ⁻¹ᵁ ⊤), midSec1 (midSecTo x) = x := fun _ ↦ rfl
  have hnat' : M.presheaf.map (eqToHom hpre.symm).op (L.app (π ⁻¹ᵁ ⊤)
        (midSecTo (M.presheaf.map (eqToHom hU).op (midSec1 s)))) =
      L.app ⊤ (midSecTo (M.presheaf.map (eqToHom (congrArg (α ⁻¹ᵁ ·) hpre.symm)).op
        (M.presheaf.map (eqToHom hU).op (midSec1 s)))) := by
    rw [← hL]; exact hnat.symm
  rw [hm1, hnat']; dsimp only [midSecTo]; congr 1; rw [midMap_eqToHom_comp M]; rfl

end AbstractMidPushforward

section YMidAction

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

def ℰ₀_actMid (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (a : (ZMod (pe * m))ˣ) : ℰ₀ B W ⟶ ℰ₀ B W :=
  midPushforward (yMidProj B (dvd_mul_left m pe)) (ℱ₀ B W)
    (TauCeti.InvariantQuotient.asIso_hom_projection
      (hasInvariantAffineCover_yZero B (dvd_mul_left m pe)) a⁻¹)
    (ℱ₀_act B W a)

/-- `(ZMod (pe * m))ˣ`-action by endomorphisms on `ℰ₀ B W := (yMidProj B hmN)_* (ℱ₀ B W)`. -/
def ρℰ₀ (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) : (ZMod (pe * m))ˣ →* CategoryTheory.End (ℰ₀ B W) where
  toFun a := CategoryTheory.End.of (ℰ₀_actMid B W a)
  map_one' := CategoryTheory.End.ext <| by
    dsimp only [ℰ₀_actMid]
    exact midPushforward_id _ _ _ _ (by rw [inv_one, map_one]; rfl) (ℱ₀_act_one B W)
  map_mul' a b := CategoryTheory.End.ext <| by
    change ℰ₀_actMid B W (a * b) =
      (CategoryTheory.End.of (ℰ₀_actMid B W a) * CategoryTheory.End.of (ℰ₀_actMid B W b)).asHom
    rw [CategoryTheory.End.mul_asHom, mul_comm a b]
    dsimp only [ℰ₀_actMid]
    exact (midPushforward_comp _ _ _ _ _ _ _ _
      (by rw [show (b * a)⁻¹ = a⁻¹ * b⁻¹ from mul_inv_rev b a, map_mul]; rfl)
      (ℱ₀_act_comp B W b a)).symm

lemma ρℰ₀_global_apply (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (a : (ZMod (pe * m))ˣ) (s : Γ(ℰ₀ B W, ⊤)) :
    (ℰ₀_globalEquiv B W ((ρℰ₀ B W a).asHom.app ⊤ s) : LOneK (pe * m) m (dvd_mul_left m pe)) =
      σ_act W a (ℰ₀_globalEquiv B W s : LOneK (pe * m) m (dvd_mul_left m pe)) := by
  let hmN := dvd_mul_left m pe
  have hmid := midPushforward_global (yMidProj B hmN) (ℱ₀ B W)
    (TauCeti.InvariantQuotient.asIso_hom_projection (hasInvariantAffineCover_yZero B hmN) a⁻¹)
    (ℱ₀_act B W a) s
  let s1 : Γ(ℱ₀ B W, ⊤) :=
    (ℱ₀ B W).presheaf.map (eqToHom (Scheme.Hom.preimage_top (yMidProj B hmN)).symm).op
      (midSec1 ((ℰ₀_actMid B W a).app ⊤ s))
  let s0 : Γ(ℱ₀ B W, ⊤) :=
    (ℱ₀ B W).presheaf.map (eqToHom (Scheme.Hom.preimage_top (yMidProj B hmN)).symm).op (midSec1 s)
  have h1 : (ℰ₀_globalEquiv B W ((ρℰ₀ B W a).asHom.app ⊤ s) : LOneK (pe * m) m hmN) =
      (ℱ₀_globalEquiv B W s1 : LOneK (pe * m) m hmN) := by
    change (ℱ₀_globalEquiv B W ((ℰ₀_actMid B W a).app ⊤ s) : LOneK (pe * m) m hmN) = _
    congr 2; exact (ConcreteCategory.congr_hom ((ℱ₀ B W).presheaf.map_id (op ⊤)) _).symm.trans rfl
  have h0 : (ℰ₀_globalEquiv B W s : LOneK (pe * m) m hmN) =
      (ℱ₀_globalEquiv B W s0 : LOneK (pe * m) m hmN) := by
    change (ℱ₀_globalEquiv B W s : LOneK (pe * m) m hmN) = _
    congr 2; exact (ConcreteCategory.congr_hom ((ℱ₀ B W).presheaf.map_id (op ⊤)) _).symm.trans rfl
  rw [h1, show s1 = (ℱ₀_act B W a).app ⊤ s0 from hmid, ℱ₀_act_global B W a s0, ← h0]

lemma ρℰ₀_smul (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (a : (ZMod (pe * m))ˣ)
    (r : Γ(yMid B (dvd_mul_left m pe), ⊤)) (s : Γ(ℰ₀ B W, ⊤)) :
    (ρℰ₀ B W a).asHom.app ⊤ (r • s) = r • (ρℰ₀ B W a).asHom.app ⊤ s :=
  Scheme.Modules.Hom.app_smul (ρℰ₀ B W a).asHom r s

end YMidAction

end Lib.HilbertModularForms.Silliman.DegreeOne
