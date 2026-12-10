module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesMorphLocDef
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesSplitInfBase
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesInfEquivAct
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs

/-!
# Global Infinity-Chart Equivariant Section `s_inf` (`g = 1`)

Constructs `exists_inf_equivariant_section`: a `B.RLoc`-linear, `(ZMod (pe * m))ˣ`-equivariant
section `s_inf : bdryMod B pe →+ Γ((restrictFunctor (j_inf B pe)).obj (ℰ₀ B W), ⊤)` of
`(φ_loc_inf_hom ...).app ⊤` via averaging over the prime-to-`p` cusp stabilizer subgroup `H_c ≤ cuspStabS0`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits CongruenceSubgroup Complex IsLocalRing
  Matrix.SpecialLinearGroup MonoidalCategory MulOpposite Opposite Subgroup.CompactifiedQuotient
  TauCeti TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient TauCeti.ModularForm
  TauCeti.RiemannSurface TopologicalSpace UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Classical Matrix MatrixGroups ModularForm nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section InfEquivSection

attribute [local instance] trivMulActionFinTwo

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

private def ρInfEnd {pe w : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (W : BaseCuspWeightForm B pe w) :
    (ZMod (pe * m))ˣ →* AddMonoid.End Γ((Scheme.Modules.restrictFunctor (j_inf B pe)).obj (ℰ₀ B W), ⊤) where
  toFun a := (((Scheme.Modules.restrictFunctor (j_inf B pe)).map (ρℰ₀ B W a).asHom).app ⊤).hom
  map_one' := by
    ext x; change (((Scheme.Modules.restrictFunctor (j_inf B pe)).map (ρℰ₀ B W 1).asHom).app ⊤) x = x
    rw [map_one, CategoryTheory.End.one_asHom, CategoryTheory.Functor.map_id]; rfl
  map_mul' a b := by
    ext x
    change (((Scheme.Modules.restrictFunctor (j_inf B pe)).map (ρℰ₀ B W (a * b)).asHom).app ⊤) x =
      (((Scheme.Modules.restrictFunctor (j_inf B pe)).map (ρℰ₀ B W a).asHom).app ⊤)
        ((((Scheme.Modules.restrictFunctor (j_inf B pe)).map (ρℰ₀ B W b).asHom).app ⊤) x)
    rw [map_mul, CategoryTheory.End.mul_asHom, CategoryTheory.Functor.map_comp,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]

private def smulInfR {pe w : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (W : BaseCuspWeightForm B pe w) (c : B.RLoc)
    (x : Γ((Scheme.Modules.restrictFunctor (j_inf B pe)).obj (ℰ₀ B W), ⊤)) :
    Γ((Scheme.Modules.restrictFunctor (j_inf B pe)).obj (ℰ₀ B W), ⊤) :=
  (Scheme.ΓSpecIso (.of (A_inf_inv B pe))).inv (rLocToAInfInv B pe c) • x

private lemma ρInfEnd_smulInfR {pe w : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (W : BaseCuspWeightForm B pe w) (a : (ZMod (pe * m))ˣ) (c : B.RLoc) (x) :
    ρInfEnd W a (smulInfR W c x) = smulInfR W c (ρInfEnd W a x) :=
  ((Scheme.Modules.sectionsFunctor ⊤).map
    ((Scheme.Modules.restrictFunctor (j_inf B pe)).map (ρℰ₀ B W a).asHom)).hom.map_smul _ x

private lemma secToInf_smulInfR {pe w : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (W : BaseCuspWeightForm B pe w) (c : B.RLoc) (x) :
    let hmN := dvd_mul_left m pe
    let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    (secToInf W (smulInfR W c x) : LOneK (pe * m) m hmN) =
      algebraMap B.RLoc _ c * (secToInf W x : LOneK (pe * m) m hmN) :=
  (secToInf_smul W (rLocToAInfInv B pe c) x).trans <|
    congrArg (· * (secToInf W x : LOneK (pe * m) m (dvd_mul_left m pe))) (infInvToAInf_rLocToAInfInv B pe c)

private lemma secToInf_neg {pe w : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (W : BaseCuspWeightForm B pe w) (x) :
    let hmN := dvd_mul_left m pe
    let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    (secToInf W (-x) : LOneK (pe * m) m hmN) = -(secToInf W x : LOneK (pe * m) m hmN) := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  have hadd : (secToInf W (-x) : LOneK (pe * m) m hmN) + (secToInf W x : LOneK (pe * m) m hmN) = 0 := by
    have h1 := congrArg Subtype.val ((secToInf W).map_add (-x) x)
    have h0 := congrArg Subtype.val ((secToInf W).map_zero)
    rw [neg_add_cancel] at h1
    exact h1.symm.trans h0
  exact eq_neg_of_add_eq_zero_left hadd

private lemma cuspConstTermHom_zsmul_unit {pe w : ℕ} [NeZero pe]
    {B : RLocCyclotomicBridge p hm hcop E} (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe))
    (hw_odd : Odd w) (hw13 : 13 ≤ w) (W : BaseCuspWeightForm B pe w)
    (v : Gamma1CuspsUnram pe m) (ε : ℤˣ) (x) :
    cuspConstTermHom C hcop_pe hpe hw_odd hw13 W v (secToInf W ((ε : ℤ) • x)) =
      (ε : ℤ) • cuspConstTermHom C hcop_pe hpe hw_odd hw13 W v (secToInf W x) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [Units.val_one, one_zsmul]
  · simp only [Units.val_neg, Units.val_one, neg_one_zsmul]
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← (cuspConstTermHom C hcop_pe hpe hw_odd hw13 W v).map_add, ← (secToInf W).map_add,
      neg_add_cancel, (secToInf W).map_zero, (cuspConstTermHom C hcop_pe hpe hw_odd hw13 W v).map_zero]

private lemma ρInfEnd_neg_one {pe w : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (hw_odd : Odd w) (W : BaseCuspWeightForm B pe w) (x) :
    ρInfEnd W (-1) x = -x := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
  refine (secToInfEquiv W).injective <| Subtype.ext ?_
  exact (secToInf_act W (-1) x).trans ((σ_act_neg_one hw_odd W _).trans (secToInf_neg W x).symm)

private lemma cuspOrbit_exists_g {pe m : ℕ} [NeZero pe] [NeZero m] (u : Gamma1CuspsUnram pe m) :
    let c := cuspOrbitProj pe m u
    let c_rep : Gamma1CuspsUnram pe m := Quotient.mk (gamma1CuspSetoid pe m) ⟨c.rep, c.hrep⟩
    ∃ g : (ZMod (pe * m))ˣ, g • c_rep = u := by
  intro c c_rep
  have hq : Quotient.mk (cuspOrbitSetoid pe m) ⟨u.rep, u.hrep⟩ =
      Quotient.mk (cuspOrbitSetoid pe m) ⟨c.rep, c.hrep⟩ := by
    have h1 : cuspOrbitProj pe m u = Quotient.mk (cuspOrbitSetoid pe m) ⟨u.rep, u.hrep⟩ := by
      conv_lhs => rw [← u.mk_rep]
      rfl
    have h2 : Quotient.mk (cuspOrbitSetoid pe m) ⟨c.rep, c.hrep⟩ = c :=
      Quotient.out_eq (s := cuspOrbitSetoid pe m) c
    exact h1.symm.trans h2.symm
  obtain ⟨g, γ, hγ, horb⟩ := Quotient.exact hq
  have hdiag_inv : (diagSL (pe * m) g)⁻¹ = diagSL (pe * m) g⁻¹ :=
    (eq_inv_of_mul_eq_one_left (by rw [← diagSL_mul, inv_mul_cancel, diagSL_one])).symm
  have hγ_inv : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) γ⁻¹ = diagSL (pe * m) g⁻¹ := by
    rw [map_inv, hγ, hdiag_inv]
  refine ⟨g, ?_⟩
  have hsm := smul_mk_gamma1CuspsUnram g ⟨c.rep, c.hrep⟩ (γ := γ⁻¹) hγ_inv
  have horb' : (Gamma1 (pe * m)).cuspOrbitOfSL2Z (γ⁻¹ * c.rep) = (Gamma1 (pe * m)).cuspOrbitOfSL2Z u.rep := by
    have hmul := cuspOrbitOfSL2Z_Gamma1_mul_diagSL_eq hγ_inv horb.symm
    rwa [← mul_assoc, inv_mul_cancel, one_mul] at hmul
  exact hsm.trans ((Quotient.sound horb').trans u.mk_rep)

private lemma exists_orbit_rep_section {pe w : ℕ} [NeZero pe]
    {B : RLocCyclotomicBridge p hm hcop E} (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe))
    (hw_odd : Odd w) (hw13 : 13 ≤ w) (W : BaseCuspWeightForm B pe w) (u₀ : Gamma1CuspsUnram pe m) :
    ∃ e₀ : Γ((Scheme.Modules.restrictFunctor (j_inf B pe)).obj (ℰ₀ B W), ⊤),
      (∀ u : Gamma1CuspsUnram pe m, cuspConstTermHom C hcop_pe hpe hw_odd hw13 W u (secToInf W e₀) =
        if u = u₀ then 1 else 0) ∧
      (∀ g : (ZMod (pe * m))ˣ, g • u₀ = u₀ → ρInfEnd W g e₀ = (cuspKappa g u₀ : ℤ) • e₀) := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
  have hN3 : 3 ≤ pe * m := three_le_mul_of_hpe m Fact.out hpe
  have htwo_ne : (1 : ZMod pe) ≠ -1 := fun h ↦ by
    have hpe2 := (ZMod.natCast_eq_zero_iff 2 pe).mp <| by
      have := congrArg (1 - ·) h; simpa [sub_neg_eq_add, one_add_one_eq_two] using this.symm
    exact absurd (Nat.le_of_dvd (by decide) hpe2) (by have := three_le_pe_of_hpe Fact.out hpe; omega)
  obtain ⟨v, hv⟩ := cuspConstTermHom_unit C hcop_pe hpe hw_odd hw13 W u₀
  obtain ⟨f, hf1, hf0⟩ := exists_infChart_sep_all_cusp C hN3 hcop_pe u₀
  let fv : root12Submodule (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
      (LOneK (pe * m) m hmN) W.aInf :=
    ⟨f.1 * v.1, (root12Submodule _ (LOneK (pe * m) m hmN) W.aInf).smul_mem f v.2⟩
  let e₁ := (secToInfEquiv W).symm fv
  have he1_val : ∀ u : Gamma1CuspsUnram pe m,
      cuspConstTermHom C hcop_pe hpe hw_odd hw13 W u (secToInf W e₁) = if u = u₀ then 1 else 0 := fun u ↦ by
    have hsec : secToInf W e₁ = fv := (secToInfEquiv W).apply_symm_apply fv
    rw [hsec, cuspConstTermHom_smul_aInf C hcop_pe hpe hw_odd hw13 W u v fv f rfl]
    split_ifs with hu
    · subst hu; rw [hf1, hv, one_mul]
    · rw [hf0 u hu, zero_mul]
  let Hc : Subgroup (cuspStabS0 pe m) :=
    { carrier := {a : cuspStabS0 pe m | a.1 • u₀ = u₀}
      one_mem' := one_smul _ _
      mul_mem' := fun {a b} ha hb ↦ by change (a.1 * b.1) • u₀ = u₀; rw [mul_smul, hb, ha]
      inv_mem' := fun {a} ha ↦ by change a.1⁻¹ • u₀ = u₀; rw [inv_smul_eq_iff]; exact ha.symm }
  have hcard_dvd : Fintype.card Hc ∣ Nat.card (cuspStabS0 pe m) := by
    rw [← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card Hc
  have hcop_card : Nat.Coprime (Fintype.card Hc) p :=
    (natCard_cuspStabS0_coprime (p := p) Fact.out hcop (by omega)).coprime_dvd_left hcard_dvd
  have hunit : IsUnit ((Fintype.card Hc : ℤ) : B.RLoc) :=
    isUnit_rLoc_of_not_dvd_p B fun hd ↦
      (Fact.out : p.Prime).not_dvd_one (hcop_card.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd_natCast.mp hd) (dvd_refl p))
  let invN : B.RLoc := hunit.unit⁻¹.1
  let e₀ := smulInfR W invN (∑ a : Hc, ρInfEnd W a.1.1 e₁)
  have hkap_H : ∀ a : Hc, cuspKappa a.1.1 u₀ = 1 := fun a ↦ by
    have hmem := cuspOrbitOfSL2Z_Gamma1_diagSL_eq_iff_cuspKappa hpe a.2
    by_contra hne
    rw [ite_eq_right hne] at hmem
    have h1 : ZMod.castHom (dvd_mul_right pe m) (ZMod pe) (a.1.1 : ZMod (pe * m)) = 1 :=
      congrArg Units.val a.1.2.1
    have h2 : ZMod.castHom (dvd_mul_right pe m) (ZMod pe) ((-a.1.1 : (ZMod (pe * m))ˣ) : ZMod (pe * m)) = 1 :=
      congrArg Units.val hmem.1
    rw [Units.val_neg, map_neg, h1] at h2; exact htwo_ne h2.symm
  refine ⟨e₀, fun u ↦ ?_, fun g hg ↦ ?_⟩
  · have hsec_sm := cuspConstTermHom_smul_aInf C hcop_pe hpe hw_odd hw13 W u
      (secToInf W (∑ a : Hc, ρInfEnd W a.1.1 e₁)) (secToInf W e₀) (algebraMap B.RLoc _ invN) (secToInf_smulInfR W invN _)
    rw [hsec_sm, (cuspEvalHom C hcop_pe u.rep u.hrep).commutes, map_sum, map_sum]
    have hterm (a : Hc) : cuspConstTermHom C hcop_pe hpe hw_odd hw13 W u (secToInf W (ρInfEnd W a.1.1 e₁)) =
        if u = u₀ then 1 else 0 := by
      rw [cuspConstTermHom_equivariant_inf C hcop_pe hpe hw_odd hw13 W a.1.1 u (secToInf W e₁)
        (secToInf W (ρInfEnd W a.1.1 e₁)) (secToInf_act W a.1.1 e₁), he1_val]
      have hiff : a.1.1⁻¹ • u = u₀ ↔ u = u₀ := by rw [inv_smul_eq_iff, a.2]
      by_cases hu : u = u₀
      · subst hu; rw [ite_eq_left (hiff.mpr rfl), ite_eq_left rfl, hkap_H a, Units.val_one, one_zsmul]
      · rw [ite_eq_right (mt hiff.mp hu), ite_eq_right hu, zsmul_zero]
    simp only [hterm, Finset.sum_const, Finset.card_univ]
    by_cases hu : u = u₀
    · rw [ite_eq_left hu, nsmul_eq_mul, mul_one, ← Int.cast_natCast (Fintype.card Hc)]
      exact hunit.val_inv_mul
    · rw [ite_eq_right hu, nsmul_zero, mul_zero]
  · have hH_inv : ∀ h : Hc, ρInfEnd W h.1.1 e₀ = e₀ := fun h ↦ by
      dsimp only [e₀]; rw [ρInfEnd_smulInfR, map_sum]; congr 1
      refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun a ↦ ?_
      change ρInfEnd W h.1.1 (ρInfEnd W a.1.1 e₁) = ρInfEnd W (h.1.1 * a.1.1) e₁
      rw [map_mul]; rfl
    have hmem := cuspOrbitOfSL2Z_Gamma1_diagSL_eq_iff_cuspKappa hpe hg
    rcases Int.units_eq_one_or (cuspKappa g u₀) with h1 | hm1
    · rw [ite_eq_left h1] at hmem; rw [h1, Units.val_one, one_zsmul]; exact hH_inv ⟨⟨g, hmem⟩, hg⟩
    · rw [ite_eq_right (by rw [hm1]; decide)] at hmem
      have hng : (-g) • u₀ = u₀ := by
        have hneg_u0 : (-1 : (ZMod (pe * m))ˣ) • u₀ = u₀ := by
          have h1 := smul_mk_gamma1CuspsUnram (-1 : (ZMod (pe * m))ˣ) ⟨u₀.rep, u₀.hrep⟩ (γ := -1)
            (by ext i j; fin_cases i <;> fin_cases j <;> simp [diagSL])
          rw [Gamma1CuspsUnram.mk_rep] at h1
          refine h1.trans (Eq.trans (Quotient.sound ?_) (Gamma1CuspsUnram.mk_rep u₀))
          change (Gamma1 (pe * m)).cuspOrbitOfSL2Z (-1 * u₀.rep) = _; rw [neg_one_mul]
          exact Subgroup.cuspOrbitOfSL2Z_neg _ _
        rw [show (-g : (ZMod (pe * m))ˣ) = (-1) * g by simp, mul_smul, hg, hneg_u0]
      have hdecomp : g = (-1) * (-g) := by simp
      rw [hm1, Units.val_neg, Units.val_one, neg_one_zsmul]
      conv_lhs => rw [hdecomp]
      rw [map_mul]; change ρInfEnd W (-1) (ρInfEnd W (-g) e₀) = -e₀
      rw [hH_inv ⟨⟨-g, hmem⟩, hng⟩, ρInfEnd_neg_one hw_odd W]

theorem exists_inf_equivariant_section {pe w : ℕ} [NeZero pe]
    {B : RLocCyclotomicBridge p hm hcop E} (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe))
    (hw_odd : Odd w) (hw13 : 13 ≤ w) (W : BaseCuspWeightForm B pe w) :
    let N₁ := (Scheme.Modules.restrictFunctor (j_inf B pe)).obj (ℰ₀ B W)
    let e_top := tilde.toOpen (R := CommRingCat.of (bdryRing B pe))
      (ModuleCat.of (bdryRing B pe) (bdryMod B pe)) ⊤
    ∃ s : bdryMod B pe →+ Γ(N₁, ⊤),
      (∀ (c : B.RLoc) (φ : bdryMod B pe),
        s (fun z ↦ c * φ z) = (Scheme.ΓSpecIso (.of (A_inf_inv B pe))).inv (rLocToAInfInv B pe c) • s φ) ∧
      (∀ (a : (ZMod (pe * m))ˣ) (φ : bdryMod B pe),
        ((Scheme.Modules.restrictFunctor (j_inf B pe)).map (ρℰ₀ B W a).asHom).app ⊤ (s φ) =
          s (ρbdryMod B pe hpe a φ)) ∧
      (∀ φ : bdryMod B pe, (φ_loc_inf_hom C hcop_pe hpe hw_odd hw13 W).app ⊤ (s φ) = e_top.hom φ) := by
  intro N₁ e_top
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
  let c_rep (c : CuspOrbits pe m) : Gamma1CuspsUnram pe m :=
    Quotient.mk (gamma1CuspSetoid pe m) ⟨c.rep, c.hrep⟩
  choose e₀ he0_val he0_stab using fun c : CuspOrbits pe m ↦
    exists_orbit_rep_section C hcop_pe hpe hw_odd hw13 W (c_rep c)
  choose g_u hg_u using fun u : Gamma1CuspsUnram pe m ↦ cuspOrbit_exists_g u
  let b (u : Gamma1CuspsUnram pe m) : Γ(N₁, ⊤) :=
    (cuspKappa (g_u u) u : ℤ) • ρInfEnd W (g_u u) (e₀ (cuspOrbitProj pe m u))
  have hb_act : ∀ (a : (ZMod (pe * m))ˣ) (u : Gamma1CuspsUnram pe m),
      ρInfEnd W a (b u) = (cuspKappa a (a • u) : ℤ) • b (a • u) := fun a u ↦ by
    let c := cuspOrbitProj pe m u
    have hc_eq : cuspOrbitProj pe m (a • u) = c := cuspOrbitProj_smul a u
    let h : (ZMod (pe * m))ˣ := (g_u (a • u))⁻¹ * a * g_u u
    have hh_fix : h • c_rep c = c_rep c := by
      dsimp only [h]; rw [mul_smul, mul_smul, hg_u u, ← hc_eq, inv_smul_eq_iff]; exact (hg_u (a • u)).symm
    have hkap_eq : cuspKappa (g_u u) u * cuspKappa h (c_rep c) =
        cuspKappa a (a • u) * cuspKappa (g_u (a • u)) (a • u) := by
      have h1 : a * g_u u = g_u (a • u) * h := by dsimp only [h]; group
      have hL := cuspKappa_mul hpe a (g_u u) (a • u)
      have hR := cuspKappa_mul hpe (g_u (a • u)) h (a • u)
      rw [inv_smul_smul] at hL
      have hgu_inv : (g_u (a • u))⁻¹ • (a • u) = c_rep c := by
        rw [inv_smul_eq_iff, ← hc_eq]; exact (hg_u (a • u)).symm
      rw [hgu_inv, ← h1] at hR
      have h3 := hL.symm.trans hR
      have hsq : ∀ ε : ℤˣ, ε * ε = 1 := fun ε ↦ by rcases Int.units_eq_one_or ε with rfl | rfl <;> decide
      calc cuspKappa (g_u u) u * cuspKappa h (c_rep c)
          = cuspKappa a (a • u) * (cuspKappa a (a • u) * cuspKappa (g_u u) u) * cuspKappa h (c_rep c) := by
            rw [← mul_assoc (cuspKappa a (a • u)), hsq, one_mul]
        _ = cuspKappa a (a • u) * (cuspKappa (g_u (a • u)) (a • u) * cuspKappa h (c_rep c)) * cuspKappa h (c_rep c) := by
            rw [h3]
        _ = cuspKappa a (a • u) * cuspKappa (g_u (a • u)) (a • u) * (cuspKappa h (c_rep c) * cuspKappa h (c_rep c)) := by
            rw [mul_assoc, mul_assoc, mul_assoc]
        _ = cuspKappa a (a • u) * cuspKappa (g_u (a • u)) (a • u) := by rw [hsq, mul_one]
    have hmul_g : ρInfEnd W a (ρInfEnd W (g_u u) (e₀ c)) = ρInfEnd W (g_u (a • u)) (ρInfEnd W h (e₀ c)) := by
      have h1 : a * g_u u = g_u (a • u) * h := by dsimp only [h]; group
      change (ρInfEnd W a * ρInfEnd W (g_u u)) (e₀ c) = (ρInfEnd W (g_u (a • u)) * ρInfEnd W h) (e₀ c)
      rw [← map_mul, ← map_mul, h1]
    dsimp only [b]; rw [map_zsmul, hmul_g, he0_stab c h hh_fix, map_zsmul, hc_eq,
      ← mul_zsmul, ← mul_zsmul, ← Units.val_mul, ← Units.val_mul, hkap_eq]
  have hb_phi : ∀ (u v : Gamma1CuspsUnram pe m),
      cuspConstTermHom C hcop_pe hpe hw_odd hw13 W v (secToInf W (b u)) = if v = u then 1 else 0 := fun u v ↦ by
    dsimp only [b]
    rw [cuspConstTermHom_zsmul_unit C hcop_pe hpe hw_odd hw13 W v (cuspKappa (g_u u) u),
      cuspConstTermHom_equivariant_inf C hcop_pe hpe hw_odd hw13 W
      (g_u u) v (secToInf W (e₀ (cuspOrbitProj pe m u))) (secToInf W (ρInfEnd W (g_u u) _))
      (secToInf_act W (g_u u) _), he0_val]
    have hiff : (g_u u)⁻¹ • v = c_rep (cuspOrbitProj pe m u) ↔ v = u := by rw [inv_smul_eq_iff, hg_u u]
    by_cases hv : v = u
    · subst hv; rw [ite_eq_left (hiff.mpr rfl), ite_eq_left rfl, ← mul_zsmul, ← Units.val_mul]
      have hsq : cuspKappa (g_u v) v * cuspKappa (g_u v) v = 1 := by
        rcases Int.units_eq_one_or (cuspKappa (g_u v) v) with h | h <;> rw [h] <;> decide
      rw [hsq, Units.val_one, one_zsmul]
    · rw [ite_eq_right (mt hiff.mp hv), ite_eq_right hv, zsmul_zero, zsmul_zero]
  let s : bdryMod B pe →+ Γ(N₁, ⊤) :=
    { toFun := fun φ ↦ ∑ u : Gamma1CuspsUnram pe m, smulInfR W (φ u) (b u)
      map_zero' := Finset.sum_eq_zero fun u _ ↦ by
        change (Scheme.ΓSpecIso (.of (A_inf_inv B pe))).inv (rLocToAInfInv B pe 0) • b u = 0
        rw [map_zero, map_zero, zero_smul]
      map_add' := fun φ₁ φ₂ ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        change (Scheme.ΓSpecIso (.of (A_inf_inv B pe))).inv (rLocToAInfInv B pe (φ₁ u + φ₂ u)) • b u = _
        rw [map_add, map_add, add_smul]; rfl }
  refine ⟨s, fun c φ ↦ ?_, fun a φ ↦ ?_, fun φ ↦ ?_⟩
  · change ∑ u, smulInfR W (c * φ u) (b u) = smulInfR W c (∑ u, smulInfR W (φ u) (b u))
    dsimp only [smulInfR]; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_mul, map_mul, mul_smul]
  · change ρInfEnd W a (∑ u, smulInfR W (φ u) (b u)) = ∑ v, smulInfR W ((cuspKappa a v : ℤ) • φ (a⁻¹ • v)) (b v)
    rw [map_sum]
    refine Fintype.sum_equiv (MulAction.toPerm a) _ _ fun u ↦ ?_
    change ρInfEnd W a (smulInfR W (φ u) (b u)) = smulInfR W ((cuspKappa a (a • u) : ℤ) • φ (a⁻¹ • (a • u))) (b (a • u))
    rw [ρInfEnd_smulInfR, hb_act, inv_smul_smul]
    dsimp only [smulInfR]
    rw [smul_comm, zsmul_eq_mul, map_mul, map_intCast, map_mul, map_intCast,
      mul_smul, Int.cast_smul_eq_zsmul]
  · rw [φ_loc_inf_hom_app_top]; congr 1; apply bdryMod_ext; intro v
    change cuspConstTermHom C hcop_pe hpe hw_odd hw13 W v (secToInf W (∑ u, smulInfR W (φ u) (b u))) = φ v
    rw [map_sum, map_sum, Finset.sum_eq_single v]
    · rw [cuspConstTermHom_smul_aInf C hcop_pe hpe hw_odd hw13 W v (secToInf W (b v))
        (secToInf W (smulInfR W (φ v) (b v))) (algebraMap B.RLoc _ (φ v)) (secToInf_smulInfR W (φ v) (b v)),
        (cuspEvalHom C hcop_pe v.rep v.hrep).commutes, hb_phi v v, ite_eq_left rfl, mul_one]; rfl
    · intro u _ huv
      rw [cuspConstTermHom_smul_aInf C hcop_pe hpe hw_odd hw13 W v (secToInf W (b u))
        (secToInf W (smulInfR W (φ u) (b u))) (algebraMap B.RLoc _ (φ u)) (secToInf_smulInfR W (φ u) (b u)),
        hb_phi u v, ite_eq_right huv.symm, mul_zero]
    · intro hv; exact False.elim (hv (Finset.mem_univ v))

end InfEquivSection

end Lib.HilbertModularForms.Silliman.DegreeOne
