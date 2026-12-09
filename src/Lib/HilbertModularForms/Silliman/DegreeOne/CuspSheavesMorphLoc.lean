module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesMorphLocDef
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesPeriod
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesInfEquivAct
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma

/-!
# Equivariance of `φ_loc_base`, `res_loc`, and `hres_loc` (`g = 1`)

Constructs:
1. `φ_loc_equivariant_base`: full `(ZMod (pe * m))ˣ`-equivariance of `φ_loc_base` on `yMid`,
   via `restrictAdjunction.homEquiv` naturality and `φ_loc_inf_hom_equivariant` on `Spec A_inf_inv`.
2. `bdrySectionsLinearEquiv`, `res_loc`, `res_loc_apply`, and `hres_loc`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits CongruenceSubgroup Complex Filter IsLocalRing
  Matrix.SpecialLinearGroup MonoidalCategory MulOpposite Opposite Subgroup.CompactifiedQuotient
  TauCeti TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient TauCeti.ModularForm
  TauCeti.RiemannSurface TopologicalSpace UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Classical Matrix MatrixGroups ModularForm nonZeroDivisors Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section MorphLocAndRes

attribute [local instance] trivMulActionFinTwo

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

private lemma pushforward_tilde_map_app_top {R : CommRingCat} {X : Scheme.{0}}
    (i : Spec R ⟶ X) {M : ModuleCat R} (f : M ⟶ M) (x : M) :
    ((Scheme.Modules.pushforward i).map (tilde.map f)).app ⊤ ((tilde.toOpen (R := R) M ⊤).hom x) =
      (tilde.toOpen (R := R) M ⊤).hom (f x) :=
  tilde_map_val_app_toOpen f ⊤ x

private lemma φ_loc_inf_hom_equivariant {pe w : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (hw_odd : Odd w) (hw13 : 13 ≤ w)
    (W : BaseCuspWeightForm B pe w) (a : (ZMod (pe * m))ˣ) :
    (Scheme.Modules.restrictFunctor (j_inf B pe)).map (ρℰ₀ B W a).asHom ≫
        φ_loc_inf_hom C hcop_pe hpe hw_odd hw13 W =
      φ_loc_inf_hom C hcop_pe hpe hw_odd hw13 W ≫
        (Scheme.Modules.pushforward (i_inf C hcop_pe)).map (ρM_bdry B pe hpe a).asHom := by
  let N₁ := (Scheme.Modules.restrictFunctor (j_inf B pe)).obj (ℰ₀ B W)
  let N₂ := (Scheme.Modules.pushforward (i_inf C hcop_pe)).obj (M_bdry B pe)
  have _ : N₁.IsQuasicoherent := inferInstance
  apply (Scheme.Modules.moduleSpecΓFunctor_map_bijective N₁ N₂).1
  apply ModuleCat.hom_ext; ext u
  let u₀ : Γ(N₁, ⊤) := N₁.moduleSpecΓAddEquiv u
  have hu : u = N₁.moduleSpecΓAddEquiv.symm u₀ := (N₁.moduleSpecΓAddEquiv.symm_apply_apply u).symm
  rw [hu]
  change (moduleSpecΓFunctor.map _).hom (N₁.moduleSpecΓAddEquiv.symm u₀) =
    (moduleSpecΓFunctor.map _).hom (N₁.moduleSpecΓAddEquiv.symm u₀)
  rw [← Scheme.Modules.Hom.moduleSpecΓAddEquiv_symm_naturality,
      ← Scheme.Modules.Hom.moduleSpecΓAddEquiv_symm_naturality]
  refine congrArg N₂.moduleSpecΓAddEquiv.symm ?_
  let f₁ : N₁ ⟶ N₁ := (Scheme.Modules.restrictFunctor (j_inf B pe)).map (ρℰ₀ B W a).asHom
  let φ_inf : N₁ ⟶ N₂ := φ_loc_inf_hom C hcop_pe hpe hw_odd hw13 W
  let f₂ : N₂ ⟶ N₂ := (Scheme.Modules.pushforward (i_inf C hcop_pe)).map (ρM_bdry B pe hpe a).asHom
  let M₀ := ModuleCat.of (bdryRing B pe) (bdryMod B pe)
  let f_act : M₀ ⟶ M₀ := ModuleCat.ofHom (ρbdryMod B pe hpe a)
  let e_top := tilde.toOpen (R := CommRingCat.of (bdryRing B pe)) M₀ ⊤
  let ψ₀ : M₀ := fun z ↦ cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z (secToInf W u₀)
  let ψ₁ : M₀ := fun z ↦ cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z (secToInf W (f₁.app ⊤ u₀))
  have hL : (f₁ ≫ φ_inf).app ⊤ u₀ = e_top.hom ψ₁ := by
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    exact φ_loc_inf_hom_app_top C hcop_pe hpe hw_odd hw13 W (f₁.app ⊤ u₀)
  have hR0 : (φ_inf ≫ f₂).app ⊤ u₀ = f₂.app ⊤ (e_top.hom ψ₀) := by
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    exact congrArg (f₂.app ⊤) (φ_loc_inf_hom_app_top C hcop_pe hpe hw_odd hw13 W u₀)
  have hψ : ψ₁ = f_act ψ₀ := bdryMod_ext fun z ↦ by
    let hmN := dvd_mul_left m pe
    let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
    have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
    exact cuspConstTermHom_equivariant_inf C hcop_pe hpe hw_odd hw13 W a z (secToInf W u₀)
      (secToInf W (f₁.app ⊤ u₀)) (secToInf_act W a u₀)
  have hR : f₂.app ⊤ (e_top.hom ψ₀) = e_top.hom (f_act ψ₀) :=
    pushforward_tilde_map_app_top (i_inf C hcop_pe) f_act ψ₀
  exact hL.trans ((congrArg e_top.hom hψ).trans (hR.symm.trans hR0.symm))

theorem φ_loc_equivariant_base {pe w : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (_hN3 : 3 ≤ pe * m)
    (hcop_pe : Nat.Coprime m pe) (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe))
    (hw_odd : Odd w) (hw13 : 13 ≤ w) (W : BaseCuspWeightForm B pe w)
    (a : (ZMod (pe * m))ˣ) :
    (ρℰ₀ B W a).asHom ≫ φ_loc_base C hcop_pe hpe hw_odd hw13 W =
      φ_loc_base C hcop_pe hpe hw_odd hw13 W ≫ (ρ𝒬_loc C hcop_pe hpe a).asHom := by
  let adj := Scheme.Modules.restrictAdjunction (j_inf B pe)
  let φ_inf := φ_loc_inf_hom C hcop_pe hpe hw_odd hw13 W
  let f_M := (ρM_bdry B pe hpe a).asHom
  let e₁ := (Scheme.Modules.pushforwardComp (i_inf C hcop_pe) (j_inf B pe)).hom
  let e₂ := (Scheme.Modules.pushforwardCongr (i_inf_comp_j_inf C hcop_pe)).hom
  let e_pf : (Scheme.Modules.pushforward (j_inf B pe)).obj
      ((Scheme.Modules.pushforward (i_inf C hcop_pe)).obj (M_bdry B pe)) ⟶ 𝒬_loc C hcop_pe :=
    e₁.app (M_bdry B pe) ≫ e₂.app (M_bdry B pe)
  have hnat : e_pf ≫ (ρ𝒬_loc C hcop_pe hpe a).asHom =
      (Scheme.Modules.pushforward (j_inf B pe)).map
        ((Scheme.Modules.pushforward (i_inf C hcop_pe)).map f_M) ≫ e_pf := by
    change (e₁.app (M_bdry B pe) ≫ e₂.app (M_bdry B pe)) ≫
        (Scheme.Modules.pushforward (iBdry C hcop_pe)).map f_M = _
    rw [Category.assoc, ← e₂.naturality f_M, ← Category.assoc, ← e₁.naturality f_M, Category.assoc]
    rfl
  let φ_adj := adj.homEquiv (ℰ₀ B W)
    ((Scheme.Modules.pushforward (i_inf C hcop_pe)).obj (M_bdry B pe)) φ_inf
  have hdef : φ_loc_base C hcop_pe hpe hw_odd hw13 W = φ_adj ≫ e_pf :=
    (Category.assoc _ _ _).symm
  have h1 : (ρℰ₀ B W a).asHom ≫ φ_adj =
      adj.homEquiv _ _ ((Scheme.Modules.restrictFunctor (j_inf B pe)).map (ρℰ₀ B W a).asHom ≫ φ_inf) :=
    (adj.homEquiv_naturality_left (ρℰ₀ B W a).asHom φ_inf).symm
  have h2 : adj.homEquiv _ _ ((Scheme.Modules.restrictFunctor (j_inf B pe)).map (ρℰ₀ B W a).asHom ≫ φ_inf) =
      adj.homEquiv _ _ (φ_inf ≫ (Scheme.Modules.pushforward (i_inf C hcop_pe)).map f_M) :=
    congrArg (adj.homEquiv _ _) (φ_loc_inf_hom_equivariant C hcop_pe hpe hw_odd hw13 W a)
  have h3 : adj.homEquiv _ _ (φ_inf ≫ (Scheme.Modules.pushforward (i_inf C hcop_pe)).map f_M) =
      φ_adj ≫ (Scheme.Modules.pushforward (j_inf B pe)).map
        ((Scheme.Modules.pushforward (i_inf C hcop_pe)).map f_M) :=
    adj.homEquiv_naturality_right φ_inf ((Scheme.Modules.pushforward (i_inf C hcop_pe)).map f_M)
  rw [hdef]
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ e_pf) (h1.trans (h2.trans h3))).trans <|
      (Category.assoc _ _ _).trans <|
        (congrArg (φ_adj ≫ ·) hnat.symm).trans (Category.assoc _ _ _).symm

def bdrySectionsLinearEquiv {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe) (k : ℕ) :
    Γ(𝒬_loc C hcop_pe, ⊤) ≃ₗ[Γ(yMid B (dvd_mul_left m pe), ⊤)] B_loc C hcop_pe k := by
  let M₀ := ModuleCat.of (bdryRing B pe) (bdryMod B pe)
  let e_top := tilde.isoTop (R := CommRingCat.of (bdryRing B pe)) M₀
  refine
    { toFun := fun x ↦ e_top.inv.hom x
      invFun := fun b ↦ e_top.hom.hom b
      left_inv := fun x ↦ ConcreteCategory.congr_hom e_top.inv_hom_id x
      right_inv := fun b ↦ ConcreteCategory.congr_hom e_top.hom_inv_id b
      map_add' := map_add e_top.inv.hom
      map_smul' := fun r x ↦ ?_ }
  rw [RingHom.id_apply]
  let r₀ : CommRingCat.of (bdryRing B pe) := bdryBaseHom C hcop_pe r
  have hid : ((Spec (.of (bdryRing B pe))).presheaf.map
      (⊤ : (Spec (.of (bdryRing B pe))).Opens).leTop.op)
      ((Scheme.ΓSpecIso (.of (bdryRing B pe))).inv r₀) = (iBdry C hcop_pe).appTop r := by
    rw [show (⊤ : (Spec (.of (bdryRing B pe))).Opens).leTop.op = 𝟙 _ from Subsingleton.elim _ _,
      (Spec (.of (bdryRing B pe))).presheaf.map_id, CategoryTheory.id_apply]
    change (Scheme.ΓSpecIso (.of (bdryRing B pe))).inv
      ((Scheme.ΓSpecIso (.of (bdryRing B pe))).hom ((iBdry C hcop_pe).appTop r)) = _
    rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]
  have hsm := (Scheme.Modules.smul_Spec_def (M := M_bdry B pe) (U := ⊤) r₀ x).symm
  rw [hid] at hsm
  exact (congrArg e_top.inv.hom hsm).trans (e_top.inv.hom.map_smul r₀ x)

def res_loc {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (k : ℕ) :
    A_loc B (Or.inl hpe) k →ₗ[Γ(yMid B (dvd_mul_left m pe), ⊤)] B_loc C hcop_pe k :=
  let hw_odd : Odd ((2 * ((k / 2) % m_per B pe) + 13) + 12 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe))) :=
    ⟨(k / 2) % m_per B pe + 6 + 6 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe)), by ring⟩
  let hw13 : 13 ≤ (2 * ((k / 2) % m_per B pe) + 13) + 12 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe)) := by omega
  (bdrySectionsLinearEquiv C hcop_pe k).toLinearMap.comp
    (Scheme.Modules.sectionsFunctor ⊤ |>.map
      (φ_loc_base C hcop_pe hpe hw_odd hw13 (W_half B (Or.inl hpe) k))).hom

lemma res_loc_apply {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (k : ℕ) (s : A_loc B (Or.inl hpe) k)
    (z : Gamma1CuspsUnram pe m) :
    let hw_odd : Odd ((2 * ((k / 2) % m_per B pe) + 13) + 12 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe))) :=
      ⟨(k / 2) % m_per B pe + 6 + 6 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe)), by ring⟩
    let hw13 : 13 ≤ (2 * ((k / 2) % m_per B pe) + 13) + 12 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe)) := by omega
    res_loc C hcop_pe hpe k s z = cuspConstTermHom C hcop_pe hpe hw_odd hw13 (W_half B (Or.inl hpe) k) z
      ⟨(ℰ₀_globalEquiv B (W_half B (Or.inl hpe) k) s).1, (ℰ₀_globalEquiv B (W_half B (Or.inl hpe) k) s).2.2⟩ := by
  intro hw_odd hw13
  let M₀ := ModuleCat.of (bdryRing B pe) (bdryMod B pe)
  let e_top := tilde.isoTop (R := CommRingCat.of (bdryRing B pe)) M₀
  let φ : bdryMod B pe := fun z ↦ cuspConstTermHom C hcop_pe hpe hw_odd hw13
    (W_half B (Or.inl hpe) k) z ⟨(ℰ₀_globalEquiv B (W_half B (Or.inl hpe) k) s).1,
      (ℰ₀_globalEquiv B (W_half B (Or.inl hpe) k) s).2.2⟩
  change e_top.inv.hom ((φ_loc_base C hcop_pe hpe hw_odd hw13 (W_half B (Or.inl hpe) k)).app ⊤ s) z = φ z
  have htop := (φ_loc_base_app_top C hcop_pe hpe hw_odd hw13 (W_half B (Or.inl hpe) k) s).trans
    (ConcreteCategory.congr_hom (tilde.isoTop_hom (R := CommRingCat.of (bdryRing B pe)) M₀) φ).symm
  exact (congrArg (fun x ↦ e_top.inv.hom x z) htop).trans
    (congrArg (fun f : bdryMod B pe ↦ f z) (ConcreteCategory.congr_hom e_top.hom_inv_id φ))

theorem hres_loc {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (_hN3 : 3 ≤ pe * m)
    (hcop_pe : Nat.Coprime m pe) (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (k : ℕ) :
    IsEquivariant (ρA_loc B (Or.inl hpe) k) (ρB_loc C hcop_pe hpe k) (res_loc C hcop_pe hpe k) := by
  intro a; ext s; apply bdryMod_ext; intro z
  let hw_odd : Odd ((2 * ((k / 2) % m_per B pe) + 13) + 12 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe))) :=
    ⟨(k / 2) % m_per B pe + 6 + 6 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe)), by ring⟩
  let hw13 : 13 ≤ (2 * ((k / 2) % m_per B pe) + 13) + 12 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe)) := by omega
  change res_loc C hcop_pe hpe k ((ρA_loc B (Or.inl hpe) k a) s) z =
    (cuspKappa a z : ℤ) • res_loc C hcop_pe hpe k s (a⁻¹ • z)
  rw [res_loc_apply, res_loc_apply]
  exact cuspConstTermHom_equivariant C hcop_pe hpe hw_odd hw13 (W_half B (Or.inl hpe) k) a z s

end MorphLocAndRes

end Lib.HilbertModularForms.Silliman.DegreeOne
