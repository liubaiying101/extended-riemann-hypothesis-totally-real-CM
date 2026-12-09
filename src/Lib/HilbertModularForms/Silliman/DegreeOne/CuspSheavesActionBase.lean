module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesLift
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-!
# `(ZMod (pe * m))ˣ`-Action on `ℱ₀` over `yZero` (`g = 1`)

Constructs `ℱ₀_act`, `ℱ₀_act_global`, `ℱ₀_act_one`, and `ℱ₀_act_comp` for the `(ZMod (pe * m))ˣ`-action
on `ℱ₀ B W` over `yZero B (dvd_mul_left m pe)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits CongruenceSubgroup IsLocalRing Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient TopologicalSpace
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section AbstractPushforwardConjugate

def conjPushforward {X Y : Scheme.{0}} (e : X ≅ Y) (M : Y.Modules)
    {α : X ⟶ X} {σ : Y ⟶ Y} (hsq : σ ≫ e.inv = e.inv ≫ α)
    (L : (Scheme.Modules.pushforward σ).obj M ⟶ M) :
    (Scheme.Modules.pushforward α).obj ((Scheme.Modules.pushforward e.inv).obj M) ⟶
      (Scheme.Modules.pushforward e.inv).obj M :=
  (Scheme.Modules.pushforwardComp e.inv α).hom.app M ≫
    (Scheme.Modules.pushforwardCongr hsq).inv.app M ≫
    (Scheme.Modules.pushforwardComp σ e.inv).inv.app M ≫
    (Scheme.Modules.pushforward e.inv).map L

private def pfSec2 {X Y : Scheme.{0}} {f : X ⟶ Y} {g : Y ⟶ Y} {M : X.Modules} {U : Y.Opens}
    (s : Γ((Scheme.Modules.pushforward g).obj ((Scheme.Modules.pushforward f).obj M), U)) :
    M.presheaf.obj (op (f ⁻¹ᵁ g ⁻¹ᵁ U)) := s

private def pfSecTo {X Y : Scheme.{0}} {f : X ⟶ Y} {M : X.Modules} {U : Y.Opens}
    (x : M.presheaf.obj (op (f ⁻¹ᵁ U))) : Γ((Scheme.Modules.pushforward f).obj M, U) := x

private lemma conjPushforward_app {X Y : Scheme.{0}} (e : X ≅ Y) (M : Y.Modules)
    {α : X ⟶ X} {σ : Y ⟶ Y} (hsq : σ ≫ e.inv = e.inv ≫ α)
    (L : (Scheme.Modules.pushforward σ).obj M ⟶ M) (U : X.Opens)
    (s : Γ((Scheme.Modules.pushforward α).obj ((Scheme.Modules.pushforward e.inv).obj M), U)) :
    (conjPushforward e M hsq L).app U s =
      pfSecTo (L.app (e.inv ⁻¹ᵁ U) (pfSecTo (M.presheaf.map (eqToHom
        (by rw [← Scheme.Hom.comp_preimage, hsq, Scheme.Hom.comp_preimage] :
          σ ⁻¹ᵁ e.inv ⁻¹ᵁ U = e.inv ⁻¹ᵁ α ⁻¹ᵁ U)).op (pfSec2 s)))) := by
  dsimp only [conjPushforward, pfSecTo, pfSec2]
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  change L.app (e.inv ⁻¹ᵁ U) (((Scheme.Modules.pushforwardCongr hsq).inv.app M).app U s) = _
  congr 1

private lemma map_eqToHom_comp {X : Scheme.{0}} (M : X.Modules) {U V W : X.Opens}
    (h1 : V = U) (h2 : W = V) (x : M.presheaf.obj (op U)) :
    M.presheaf.map (eqToHom h2).op (M.presheaf.map (eqToHom h1).op x) =
      M.presheaf.map (eqToHom (h2.trans h1)).op x := by
  simp only [← Functor.map_comp_apply, ← op_comp, eqToHom_trans]

private lemma conjPushforward_global {X Y : Scheme.{0}} (e : X ≅ Y) (M : Y.Modules)
    {α : X ⟶ X} {σ : Y ⟶ Y} (hsq : σ ≫ e.inv = e.inv ≫ α)
    (L : (Scheme.Modules.pushforward σ).obj M ⟶ M) (s : Γ((Scheme.Modules.pushforward e.inv).obj M, ⊤)) :
    let eTop : Γ((Scheme.Modules.pushforward e.inv).obj M, ⊤) ≃+ Γ(M, ⊤) :=
      (M.presheaf.mapIso (eqToIso (Scheme.Hom.preimage_top e.inv)).op).addCommGroupIsoToAddEquiv
    eTop ((conjPushforward e M hsq L).app ⊤ s) = L.app ⊤ (eTop s) := by
  intro eTop
  have heTop : ∀ x, eTop x = M.presheaf.map (eqToHom (Scheme.Hom.preimage_top e.inv).symm).op x :=
    fun _ ↦ rfl
  let s' : Γ((Scheme.Modules.pushforward α).obj ((Scheme.Modules.pushforward e.inv).obj M), ⊤) := s
  change eTop ((conjPushforward e M hsq L).app ⊤ s') = L.app ⊤ (eTop s)
  rw [conjPushforward_app, heTop, heTop]
  have hU : σ ⁻¹ᵁ e.inv ⁻¹ᵁ ⊤ = e.inv ⁻¹ᵁ α ⁻¹ᵁ ⊤ := by
    rw [← Scheme.Hom.comp_preimage, hsq, Scheme.Hom.comp_preimage]
  have hnat := (NatTrans.naturality_apply L.mapPresheaf
    (eqToHom (Scheme.Hom.preimage_top e.inv).symm).op)
    (pfSecTo (M.presheaf.map (eqToHom hU).op (pfSec2 s')))
  have hL : ∀ (U V : Y.Opens) (p : V = U) (y : M.presheaf.obj (op (σ ⁻¹ᵁ U))),
      ((Scheme.Modules.pushforward σ).obj M).presheaf.map (eqToHom p).op (pfSecTo y) =
        pfSecTo (M.presheaf.map (eqToHom (congrArg (σ ⁻¹ᵁ ·) p)).op y) := fun _ _ _ _ ↦ rfl
  have hnat' : M.presheaf.map (eqToHom (Scheme.Hom.preimage_top e.inv).symm).op
      (L.app (e.inv ⁻¹ᵁ ⊤) (pfSecTo (M.presheaf.map (eqToHom hU).op (pfSec2 s')))) =
      L.app ⊤ (pfSecTo (M.presheaf.map
        (eqToHom (congrArg (σ ⁻¹ᵁ ·) (Scheme.Hom.preimage_top e.inv).symm)).op
        (M.presheaf.map (eqToHom hU).op (pfSec2 s')))) := by
    rw [← hL]; exact hnat.symm
  dsimp only [pfSecTo] at hnat' ⊢
  rw [hnat']; congr 1; rw [map_eqToHom_comp M hU]; rfl

private lemma conjPushforward_id {X Y : Scheme.{0}} (e : X ≅ Y) (M : Y.Modules)
    {α : X ⟶ X} {σ : Y ⟶ Y} (hsq : σ ≫ e.inv = e.inv ≫ α)
    (L : (Scheme.Modules.pushforward σ).obj M ⟶ M) (hα : α = 𝟙 X) (hσ : σ = 𝟙 Y)
    (hL : L = (Scheme.Modules.pushforwardCongr hσ).hom.app M ≫
      (Scheme.Modules.pushforwardId Y).hom.app M) :
    conjPushforward e M hsq L =
      (Scheme.Modules.pushforwardCongr hα).hom.app ((Scheme.Modules.pushforward e.inv).obj M) ≫
        (Scheme.Modules.pushforwardId X).hom.app ((Scheme.Modules.pushforward e.inv).obj M) := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  have happ := ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · (e.inv ⁻¹ᵁ U)) hL)
  rw [conjPushforward_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have hU : σ ⁻¹ᵁ e.inv ⁻¹ᵁ U = e.inv ⁻¹ᵁ α ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, hsq, Scheme.Hom.comp_preimage]
  have hlhs : L.app (e.inv ⁻¹ᵁ U) (pfSecTo (M.presheaf.map (eqToHom hU).op (pfSec2 s))) =
      pfSecTo (M.presheaf.map (eqToHom (congrArg (· ⁻¹ᵁ (e.inv ⁻¹ᵁ U)) hσ.symm)).op
        (M.presheaf.map (eqToHom hU).op (pfSec2 s))) := by
    rw [happ, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    change ((Scheme.Modules.pushforwardCongr hσ).hom.app M).app (e.inv ⁻¹ᵁ U) _ = _
    rw [Scheme.Modules.pushforwardCongr_hom_app_app]; rfl
  have hrhs : (((Scheme.Modules.pushforwardId X).hom.app ((Scheme.Modules.pushforward e.inv).obj M)).app U
      (((Scheme.Modules.pushforwardCongr hα).hom.app ((Scheme.Modules.pushforward e.inv).obj M)).app U s)) =
      pfSecTo (M.presheaf.map (eqToHom (congrArg (e.inv ⁻¹ᵁ ·) (congrArg (· ⁻¹ᵁ U) hα.symm))).op
        (pfSec2 s)) := by
    change (((Scheme.Modules.pushforwardCongr hα).hom.app ((Scheme.Modules.pushforward e.inv).obj M)).app U s) = _
    rw [Scheme.Modules.pushforwardCongr_hom_app_app]; rfl
  rw [hlhs, hrhs]; dsimp only [pfSecTo]; rw [map_eqToHom_comp M]; rfl

private lemma conjPushforward_comp {X Y : Scheme.{0}} (e : X ≅ Y) (M : Y.Modules)
    {α₁ α₂ α₁₂ : X ⟶ X} {σ₁ σ₂ σ₁₂ : Y ⟶ Y}
    (hsq₁ : σ₁ ≫ e.inv = e.inv ≫ α₁) (hsq₂ : σ₂ ≫ e.inv = e.inv ≫ α₂)
    (hsq₁₂ : σ₁₂ ≫ e.inv = e.inv ≫ α₁₂)
    (L₁ : (Scheme.Modules.pushforward σ₁).obj M ⟶ M)
    (L₂ : (Scheme.Modules.pushforward σ₂).obj M ⟶ M)
    (L₁₂ : (Scheme.Modules.pushforward σ₁₂).obj M ⟶ M)
    (hα : α₁₂ = α₁ ≫ α₂) (hσ : σ₁ ≫ σ₂ = σ₁₂)
    (hL : L₁₂ = (Scheme.Modules.pushforwardCongr hσ.symm).hom.app M ≫
      (Scheme.Modules.pushforwardComp σ₁ σ₂).inv.app M ≫
      (Scheme.Modules.pushforward σ₂).map L₁ ≫ L₂) :
    conjPushforward e M hsq₁₂ L₁₂ =
      (Scheme.Modules.pushforwardCongr hα).hom.app ((Scheme.Modules.pushforward e.inv).obj M) ≫
        (Scheme.Modules.pushforwardComp α₁ α₂).inv.app ((Scheme.Modules.pushforward e.inv).obj M) ≫
        (Scheme.Modules.pushforward α₂).map (conjPushforward e M hsq₁ L₁) ≫
        conjPushforward e M hsq₂ L₂ := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  have happ := ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · (e.inv ⁻¹ᵁ U)) hL)
  rw [conjPushforward_app, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  have hU₁ : σ₁ ⁻¹ᵁ e.inv ⁻¹ᵁ α₂ ⁻¹ᵁ U = e.inv ⁻¹ᵁ α₁₂ ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, hsq₁, Scheme.Hom.comp_preimage, hα, Scheme.Hom.comp_preimage]
  have hU₂ : σ₂ ⁻¹ᵁ e.inv ⁻¹ᵁ U = e.inv ⁻¹ᵁ α₂ ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, hsq₂, Scheme.Hom.comp_preimage]
  have hU₁₂ : σ₁ ⁻¹ᵁ σ₂ ⁻¹ᵁ e.inv ⁻¹ᵁ U = e.inv ⁻¹ᵁ α₁₂ ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, hσ, ← Scheme.Hom.comp_preimage, hsq₁₂, Scheme.Hom.comp_preimage]
  let t : Γ((Scheme.Modules.pushforward α₁).obj ((Scheme.Modules.pushforward e.inv).obj M), α₂ ⁻¹ᵁ U) :=
    (((Scheme.Modules.pushforwardComp α₁ α₂).inv.app ((Scheme.Modules.pushforward e.inv).obj M)).app U
      (((Scheme.Modules.pushforwardCongr hα).hom.app ((Scheme.Modules.pushforward e.inv).obj M)).app U s))
  have ht : pfSec2 t = M.presheaf.map (eqToHom
      (by rw [hα, Scheme.Hom.comp_preimage] :
        e.inv ⁻¹ᵁ α₁ ⁻¹ᵁ α₂ ⁻¹ᵁ U = e.inv ⁻¹ᵁ α₁₂ ⁻¹ᵁ U)).op (pfSec2 s) := by
    dsimp only [t, pfSec2]
    change (((Scheme.Modules.pushforwardCongr hα).hom.app ((Scheme.Modules.pushforward e.inv).obj M)).app U s) = _
    rw [Scheme.Modules.pushforwardCongr_hom_app_app]; rfl
  have h1 : (((Scheme.Modules.pushforward α₂).map (conjPushforward e M hsq₁ L₁)).app U t) =
      pfSecTo (L₁.app (e.inv ⁻¹ᵁ α₂ ⁻¹ᵁ U) (pfSecTo (M.presheaf.map (eqToHom hU₁).op (pfSec2 s)))) := by
    change (conjPushforward e M hsq₁ L₁).app (α₂ ⁻¹ᵁ U) t = _
    rw [conjPushforward_app, ht, map_eqToHom_comp M]
  let w : Γ((Scheme.Modules.pushforward α₂).obj ((Scheme.Modules.pushforward e.inv).obj M), U) :=
    ((Scheme.Modules.pushforward α₂).map (conjPushforward e M hsq₁ L₁)).app U t
  have hw : pfSec2 w = L₁.app (e.inv ⁻¹ᵁ α₂ ⁻¹ᵁ U) (pfSecTo (M.presheaf.map (eqToHom hU₁).op (pfSec2 s))) := by
    dsimp only [w]; rw [h1]; rfl
  change _ = (conjPushforward e M hsq₂ L₂).app U w
  rw [conjPushforward_app, hw]
  have hcg : ∀ y : M.presheaf.obj (op (σ₁₂ ⁻¹ᵁ e.inv ⁻¹ᵁ U)),
      ((Scheme.Modules.pushforwardCongr hσ.symm).hom.app M).app (e.inv ⁻¹ᵁ U) (pfSecTo y) =
        pfSecTo (M.presheaf.map (eqToHom (congrArg (· ⁻¹ᵁ (e.inv ⁻¹ᵁ U)) hσ)).op y) :=
    fun y ↦ by rw [Scheme.Modules.pushforwardCongr_hom_app_app]; rfl
  have hlhs : L₁₂.app (e.inv ⁻¹ᵁ U) (pfSecTo (M.presheaf.map (eqToHom
        (by rw [← Scheme.Hom.comp_preimage, hsq₁₂, Scheme.Hom.comp_preimage] :
          σ₁₂ ⁻¹ᵁ e.inv ⁻¹ᵁ U = e.inv ⁻¹ᵁ α₁₂ ⁻¹ᵁ U)).op (pfSec2 s))) =
      L₂.app (e.inv ⁻¹ᵁ U) (pfSecTo (L₁.app (σ₂ ⁻¹ᵁ e.inv ⁻¹ᵁ U)
        (pfSecTo (M.presheaf.map (eqToHom hU₁₂).op (pfSec2 s))))) := by
    rw [happ, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply]
    change L₂.app (e.inv ⁻¹ᵁ U) (L₁.app (σ₂ ⁻¹ᵁ e.inv ⁻¹ᵁ U)
      (((Scheme.Modules.pushforwardCongr hσ.symm).hom.app M).app (e.inv ⁻¹ᵁ U) (pfSecTo _))) = _
    rw [hcg]; dsimp only [pfSecTo]; congr 2; rw [map_eqToHom_comp M]; rfl
  rw [hlhs]; congr 2
  have hnat := (NatTrans.naturality_apply L₁.mapPresheaf (eqToHom hU₂).op)
    (pfSecTo (M.presheaf.map (eqToHom hU₁).op (pfSec2 s)))
  have hL1 : ∀ (U V : Y.Opens) (p : V = U) (y : M.presheaf.obj (op (σ₁ ⁻¹ᵁ U))),
      ((Scheme.Modules.pushforward σ₁).obj M).presheaf.map (eqToHom p).op (pfSecTo y) =
        pfSecTo (M.presheaf.map (eqToHom (congrArg (σ₁ ⁻¹ᵁ ·) p)).op y) := fun _ _ _ _ ↦ rfl
  have hnat' : L₁.app (σ₂ ⁻¹ᵁ e.inv ⁻¹ᵁ U) (pfSecTo (M.presheaf.map
        (eqToHom (congrArg (σ₁ ⁻¹ᵁ ·) hU₂)).op (M.presheaf.map (eqToHom hU₁).op (pfSec2 s)))) =
      M.presheaf.map (eqToHom hU₂).op (L₁.app (e.inv ⁻¹ᵁ α₂ ⁻¹ᵁ U)
        (pfSecTo (M.presheaf.map (eqToHom hU₁).op (pfSec2 s)))) := by
    rw [← hL1]; exact hnat
  dsimp only [pfSecTo] at hnat' ⊢
  rw [← hnat']; congr 1; rw [map_eqToHom_comp M]

end AbstractPushforwardConjugate

section YZeroAction

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

def σ_actAddHom {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (a : (ZMod (pe * m))ˣ) :
    LOneK (pe * m) m (dvd_mul_left m pe) →+ LOneK (pe * m) m (dvd_mul_left m pe) where
  toFun := σ_act W a
  map_zero' := by simp [σ_act]
  map_add' x y := by simp [σ_act, add_mul]

lemma gActionLOneK_one {m pe : ℕ} [NeZero m] [NeZero pe]
    (hmN : m ∣ pe * m) (x : LOneK (pe * m) m hmN) : gActionLOneK hmN 1 x = x :=
  (gActionLOneK hmN 1).injective (by have h := gActionLOneK_mul hmN 1 1 x; simpa using h.symm)

def baseChartActionData (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (a : (ZMod (pe * m))ˣ) :
    let C := mkChartBundle B pe
    let _ := C.crFin; let _ := C.domFin; let _ := C.icFin; let _ := C.crInf; let _ := C.domInf
    let _ := C.icInf; let _ := C.crOv; let _ := C.domOv; let _ := C.icOv; let _ := C.fK
    let _ := C.algFin; let _ := C.fracFin; let _ := C.algInf; let _ := C.fracInf
    let _ := C.algOv; let _ := C.fracOv; have _ := C.openFin; have _ := C.openInf
    ChartSemilinearData (K := C.K) C.rFin C.rInf W.aFin W.aInf :=
  let hmN := dvd_mul_left m pe; let C := mkChartBundle B pe
  let _ := C.crFin; let _ := C.domFin; let _ := C.icFin; let _ := C.crInf; let _ := C.domInf
  let _ := C.icInf; let _ := C.crOv; let _ := C.domOv; let _ := C.icOv; let _ := C.fK
  let _ := C.algFin; let _ := C.fracFin; let _ := C.algInf; let _ := C.fracInf
  let _ := C.algOv; let _ := C.fracOv; have _ := C.openFin; have _ := C.openInf
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (projectiveLineNormalization.finiteChartRestriction B.RLoc (jUnit hmN)).toRingHom)) :=
    C.openFin
  have _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (projectiveLineNormalization.infinityChartRestriction B.RLoc (jUnit hmN)).toRingHom)) :=
    C.openInf
  let τFin : C.A_fin →+* C.A_fin := (gActionFinChart B hmN a⁻¹).toRingHom
  let τInf : C.A_inf →+* C.A_inf := (gActionInfChart B hmN a⁻¹).toRingHom
  let τOv : C.A_ov →+* C.A_ov := (gActionOvChart B hmN a⁻¹).toRingHom
  let σColim := C.isoY0.inv ≫ (yZeroAut B hmN a⁻¹).asIso.hom ≫ C.isoY0.hom
  let h2 : (yZeroAut B hmN a⁻¹).asIso.hom ≫ C.isoY0.hom = C.isoY0.hom ≫ σColim := by
    rw [← Category.assoc C.isoY0.hom, C.isoY0.hom_inv_id, Category.id_comp]
  { τFin := τFin, τInf := τInf, τOv := τOv
    hOvFin := RingHom.ext fun x ↦ Subtype.ext <|
      (projectiveLineNormalization.coe_finiteChartRestriction B.RLoc (jUnit hmN) (τFin x)).trans
        (congrArg (gActionLOneK hmN a⁻¹) (projectiveLineNormalization.coe_finiteChartRestriction B.RLoc (jUnit hmN) x)).symm
    hOvInf := RingHom.ext fun x ↦ Subtype.ext <|
      (projectiveLineNormalization.coe_infinityChartRestriction B.RLoc (jUnit hmN) (τInf x)).trans
        (congrArg (gActionLOneK hmN a⁻¹) (projectiveLineNormalization.coe_infinityChartRestriction B.RLoc (jUnit hmN) x)).symm
    σ := σColim
    hwFin := by
      have hin := (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inl_isoPushout_hom
      have hact : Spec.map (CommRingCat.ofHom τFin) ≫ projectiveLineNormalization.ιFinite B.RLoc (jUnit hmN) =
          projectiveLineNormalization.ιFinite B.RLoc (jUnit hmN) ≫ (yZeroAut B hmN a⁻¹).asIso.hom :=
        ((projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inl_desc _ _ _).symm
      have h1 : (projectiveLineNormalization.ιFinite B.RLoc (jUnit hmN) ≫ (yZeroAut B hmN a⁻¹).asIso.hom) ≫ C.isoY0.hom =
          colimit.ι (span (Spec.map (CommRingCat.ofHom C.rFin)) (Spec.map (CommRingCat.ofHom C.rInf))) .left ≫ σColim :=
        (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ σColim) hin)))
      exact (congrArg (Spec.map (CommRingCat.ofHom τFin) ≫ ·) hin.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ C.isoY0.hom) hact).trans h1))
    hwInf := by
      have hin := (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inr_isoPushout_hom
      have hact : Spec.map (CommRingCat.ofHom τInf) ≫ projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) =
          projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) ≫ (yZeroAut B hmN a⁻¹).asIso.hom :=
        ((projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inr_desc _ _ _).symm
      have h1 : (projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) ≫ (yZeroAut B hmN a⁻¹).asIso.hom) ≫ C.isoY0.hom =
          colimit.ι (span (Spec.map (CommRingCat.ofHom C.rFin)) (Spec.map (CommRingCat.ofHom C.rInf))) .right ≫ σColim :=
        (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ σColim) hin)))
      exact (congrArg (Spec.map (CommRingCat.ofHom τInf) ≫ ·) hin.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ C.isoY0.hom) hact).trans h1))
    φK := σ_actAddHom W a, hφ_fin := σ_act_mem_fin W a, hφ_inf := σ_act_mem_inf W a, hφ_ov := σ_act_mem_ov W a
    hsmul_fin := fun r x ↦ by
      let r₀ : LOneK (pe * m) m hmN := algebraMap C.A_fin C.K r; let x₀ : LOneK (pe * m) m hmN := x
      change gActionLOneK hmN a (gActionLOneK hmN a⁻¹ r₀ * x₀) * baseCocycle W a = r₀ * (gActionLOneK hmN a x₀ * baseCocycle W a)
      rw [map_mul, ← gActionLOneK_mul, inv_mul_cancel, gActionLOneK_one hmN, mul_assoc]
    hsmul_inf := fun r x ↦ by
      let r₀ : LOneK (pe * m) m hmN := algebraMap C.A_inf C.K r; let x₀ : LOneK (pe * m) m hmN := x
      change gActionLOneK hmN a (gActionLOneK hmN a⁻¹ r₀ * x₀) * baseCocycle W a = r₀ * (gActionLOneK hmN a x₀ * baseCocycle W a)
      rw [map_mul, ← gActionLOneK_mul, inv_mul_cancel, gActionLOneK_one hmN, mul_assoc]
    hsmul_ov := fun r x ↦ by
      let r₀ : LOneK (pe * m) m hmN := algebraMap C.A_ov C.K r; let x₀ : LOneK (pe * m) m hmN := x
      change gActionLOneK hmN a (gActionLOneK hmN a⁻¹ r₀ * x₀) * baseCocycle W a = r₀ * (gActionLOneK hmN a x₀ * baseCocycle W a)
      rw [map_mul, ← gActionLOneK_mul, inv_mul_cancel, gActionLOneK_one hmN, mul_assoc] }

lemma baseChartActionData_sq (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (a : (ZMod (pe * m))ˣ) :
    let C := mkChartBundle B pe; let _ := C.crFin; let _ := C.domFin; let _ := C.icFin
    let _ := C.crInf; let _ := C.domInf; let _ := C.icInf; let _ := C.crOv; let _ := C.domOv
    let _ := C.icOv; let _ := C.fK; let _ := C.algFin; let _ := C.fracFin; let _ := C.algInf
    let _ := C.fracInf; let _ := C.algOv; let _ := C.fracOv; have _ := C.openFin; have _ := C.openInf
    (baseChartActionData B W a).σ ≫ C.isoY0.inv =
      C.isoY0.inv ≫ (yZeroAut B (dvd_mul_left m pe) a⁻¹).asIso.hom := by
  let C := mkChartBundle B pe
  change (C.isoY0.inv ≫ (yZeroAut B (dvd_mul_left m pe) a⁻¹).asIso.hom ≫ C.isoY0.hom) ≫ C.isoY0.inv = _
  dsimp only [C]; simp

/-- Action morphism `(yZeroAut a⁻¹)_* (ℱ₀ B W) ⟶ ℱ₀ B W` on `yZero B (dvd_mul_left m pe)`. -/
def ℱ₀_act (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (a : (ZMod (pe * m))ˣ) :
    (Scheme.Modules.pushforward (yZeroAut B (dvd_mul_left m pe) a⁻¹).asIso.hom).obj (ℱ₀ B W) ⟶
      ℱ₀ B W :=
  let C := mkChartBundle B pe; let _ := C.crFin; let _ := C.domFin; let _ := C.icFin
  let _ := C.crInf; let _ := C.domInf; let _ := C.icInf; let _ := C.crOv; let _ := C.domOv
  let _ := C.icOv; let _ := C.fK; let _ := C.algFin; let _ := C.fracFin; let _ := C.algInf
  let _ := C.fracInf; let _ := C.algOv; let _ := C.fracOv; have _ := C.openFin; have _ := C.openInf
  conjPushforward C.isoY0 (chartGlueDataW B W).glued (baseChartActionData_sq B W a)
    (@chartGlueDataOfRel_lift_end C.A_fin C.A_inf C.A_ov C.K C.crFin C.domFin C.icFin C.crInf C.domInf
      C.icInf C.crOv C.domOv C.icOv C.fK C.algFin C.fracFin C.algInf C.fracInf C.algOv C.fracOv C.rFin
      C.rInf C.hFin C.hInf W.aFin W.aInf (C.rFin C.uFin) (C.rInf C.uInf) w (hj_mul_aux B (pe := pe))
      (hrel_aux B W) C.openFin C.openInf (baseChartActionData B W a))

theorem ℱ₀_act_global (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (a : (ZMod (pe * m))ˣ) (s : Γ(ℱ₀ B W, ⊤)) :
    (ℱ₀_globalEquiv B W ((ℱ₀_act B W a).app ⊤ s) : LOneK (pe * m) m (dvd_mul_left m pe)) =
      σ_act W a (ℱ₀_globalEquiv B W s : LOneK (pe * m) m (dvd_mul_left m pe)) := by
  let C := mkChartBundle B pe; let _ := C.crFin; let _ := C.domFin; let _ := C.icFin
  let _ := C.crInf; let _ := C.domInf; let _ := C.icInf; let _ := C.crOv; let _ := C.domOv
  let _ := C.icOv; let _ := C.fK; let _ := C.algFin; let _ := C.fracFin; let _ := C.algInf
  let _ := C.fracInf; let _ := C.algOv; let _ := C.fracOv; have _ := C.openFin; have _ := C.openInf
  let D := chartGlueDataW B W
  let eTop : Γ(ℱ₀ B W, ⊤) ≃+ Γ(D.glued, ⊤) :=
    (D.glued.presheaf.mapIso (eqToIso (Scheme.Hom.preimage_top C.isoY0.inv)).op).addCommGroupIsoToAddEquiv
  have heTop := conjPushforward_global C.isoY0 D.glued (baseChartActionData_sq B W a)
    (@chartGlueDataOfRel_lift_end C.A_fin C.A_inf C.A_ov C.K C.crFin C.domFin C.icFin C.crInf C.domInf
      C.icInf C.crOv C.domOv C.icOv C.fK C.algFin C.fracFin C.algInf C.fracInf C.algOv C.fracOv C.rFin
      C.rInf C.hFin C.hInf W.aFin W.aInf (C.rFin C.uFin) (C.rInf C.uInf) w (hj_mul_aux B (pe := pe))
      (hrel_aux B W) C.openFin C.openInf (baseChartActionData B W a)) s
  change (chartGlueDataOfRel_globalAddEquiv _ _ _ _ _ _ _ _ _ _ _ (eTop ((ℱ₀_act B W a).app ⊤ s)) : C.K) =
    (baseChartActionData B W a).φK (chartGlueDataOfRel_globalAddEquiv _ _ _ _ _ _ _ _ _ _ _ (eTop s) : C.K)
  rw [show eTop ((ℱ₀_act B W a).app ⊤ s) = _ from heTop]
  exact @chartGlueDataOfRel_lift_end_global C.A_fin C.A_inf C.A_ov C.K C.crFin C.domFin C.icFin C.crInf
    C.domInf C.icInf C.crOv C.domOv C.icOv C.fK C.algFin C.fracFin C.algInf C.fracInf C.algOv C.fracOv
    C.rFin C.rInf C.hFin C.hInf W.aFin W.aInf (C.rFin C.uFin) (C.rInf C.uInf) w (hj_mul_aux B (pe := pe))
    (hrel_aux B W) C.openFin C.openInf (baseChartActionData B W a) (eTop s)

lemma ℱ₀_act_one (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) :
    ℱ₀_act B W 1 = (Scheme.Modules.pushforwardCongr (by rw [inv_one, map_one]; rfl)).hom.app (ℱ₀ B W) ≫
      (Scheme.Modules.pushforwardId (yZero B (dvd_mul_left m pe))).hom.app (ℱ₀ B W) := by
  let hmN := dvd_mul_left m pe; let C := mkChartBundle B pe
  let _ := C.crFin; let _ := C.domFin; let _ := C.icFin; let _ := C.crInf; let _ := C.domInf
  let _ := C.icInf; let _ := C.crOv; let _ := C.domOv; let _ := C.icOv; let _ := C.fK
  let _ := C.algFin; let _ := C.fracFin; let _ := C.algInf; let _ := C.fracInf
  let _ := C.algOv; let _ := C.fracOv; have _ := C.openFin; have _ := C.openInf
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  have hg1 : ∀ x : LOneK (pe * m) m hmN, gActionLOneK hmN (1⁻¹) x = x := fun x ↦ by
    rw [inv_one]; exact gActionLOneK_one hmN x
  have hσ1 : (baseChartActionData B W 1).σ = 𝟙 _ := by
    change C.isoY0.inv ≫ (yZeroAut B hmN (1⁻¹)).asIso.hom ≫ C.isoY0.hom = 𝟙 _
    rw [inv_one, map_one]; simp
  have hL := @chartGlueDataOfRel_lift_end_one C.A_fin C.A_inf C.A_ov C.K C.crFin C.domFin C.icFin C.crInf
    C.domInf C.icInf C.crOv C.domOv C.icOv C.fK C.algFin C.fracFin C.algInf C.fracInf C.algOv C.fracOv
    C.rFin C.rInf C.hFin C.hInf W.aFin W.aInf (C.rFin C.uFin) (C.rInf C.uInf) w (hj_mul_aux B (pe := pe))
    (hrel_aux B W) C.openFin C.openInf (baseChartActionData B W 1)
    (RingHom.ext fun x ↦ Subtype.ext (hg1 x.1)) (RingHom.ext fun x ↦ Subtype.ext (hg1 x.1))
    (RingHom.ext fun x ↦ Subtype.ext (hg1 x.1)) hσ1 (AddMonoidHom.ext fun x ↦ σ_act_one W x)
  exact conjPushforward_id C.isoY0 (chartGlueDataW B W).glued (baseChartActionData_sq B W 1) _
    (by rw [inv_one, map_one]; rfl) hσ1 hL

lemma ℱ₀_act_comp (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (a b : (ZMod (pe * m))ˣ) :
    ℱ₀_act B W (a * b) =
      (Scheme.Modules.pushforwardCongr (by rw [mul_inv_rev, map_mul]; rfl)).hom.app (ℱ₀ B W) ≫
        (Scheme.Modules.pushforwardComp (yZeroAut B (dvd_mul_left m pe) a⁻¹).asIso.hom
          (yZeroAut B (dvd_mul_left m pe) b⁻¹).asIso.hom).inv.app (ℱ₀ B W) ≫
        (Scheme.Modules.pushforward (yZeroAut B (dvd_mul_left m pe) b⁻¹).asIso.hom).map
          (ℱ₀_act B W a) ≫ ℱ₀_act B W b := by
  let hmN := dvd_mul_left m pe; let C := mkChartBundle B pe
  let _ := C.crFin; let _ := C.domFin; let _ := C.icFin; let _ := C.crInf; let _ := C.domInf
  let _ := C.icInf; let _ := C.crOv; let _ := C.domOv; let _ := C.icOv; let _ := C.fK
  let _ := C.algFin; let _ := C.fracFin; let _ := C.algInf; let _ := C.fracInf
  let _ := C.algOv; let _ := C.fracOv; have _ := C.openFin; have _ := C.openInf
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  have hC : ∀ g : LOneK (pe * m) m hmN,
      gActionLOneK hmN (a * b)⁻¹ g = gActionLOneK hmN a⁻¹ (gActionLOneK hmN b⁻¹ g) := fun g ↦ by
    rw [← gActionLOneK_mul, mul_inv_rev]
  have hσC : (baseChartActionData B W a).σ ≫ (baseChartActionData B W b).σ = (baseChartActionData B W (a * b)).σ := by
    change (C.isoY0.inv ≫ (yZeroAut B hmN a⁻¹).asIso.hom ≫ C.isoY0.hom) ≫
        (C.isoY0.inv ≫ (yZeroAut B hmN b⁻¹).asIso.hom ≫ C.isoY0.hom) =
      C.isoY0.inv ≫ (yZeroAut B hmN (a * b)⁻¹).asIso.hom ≫ C.isoY0.hom
    have h_aut : (yZeroAut B hmN a⁻¹).asIso.hom ≫ (yZeroAut B hmN b⁻¹).asIso.hom =
        (yZeroAut B hmN (a * b)⁻¹).asIso.hom := by rw [mul_inv_rev, map_mul]; rfl
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc ((yZeroAut B hmN a⁻¹).asIso.hom), h_aut]
  have hL := @chartGlueDataOfRel_lift_end_comp C.A_fin C.A_inf C.A_ov C.K C.crFin C.domFin C.icFin
    C.crInf C.domInf C.icInf C.crOv C.domOv C.icOv C.fK C.algFin C.fracFin C.algInf C.fracInf C.algOv
    C.fracOv C.rFin C.rInf C.hFin C.hInf W.aFin W.aInf (C.rFin C.uFin) (C.rInf C.uInf) w
    (hj_mul_aux B (pe := pe)) (hrel_aux B W) C.openFin C.openInf
    (baseChartActionData B W a) (baseChartActionData B W b) (baseChartActionData B W (a * b))
    (RingHom.ext fun x ↦ Subtype.ext (hC x.1)) (RingHom.ext fun x ↦ Subtype.ext (hC x.1))
    (RingHom.ext fun x ↦ Subtype.ext (hC x.1)) hσC (AddMonoidHom.ext fun x ↦ by
      let x₀ : LOneK (pe * m) m hmN := x
      change σ_act W (a * b) x₀ = σ_act W b (σ_act W a x₀); rw [mul_comm a b, σ_act_mul])
  exact conjPushforward_comp C.isoY0 (chartGlueDataW B W).glued (baseChartActionData_sq B W a)
    (baseChartActionData_sq B W b) (baseChartActionData_sq B W (a * b)) _ _ _
    (by rw [mul_inv_rev, map_mul]; rfl) hσC hL
end YZeroAction
end Lib.HilbertModularForms.Silliman.DegreeOne
