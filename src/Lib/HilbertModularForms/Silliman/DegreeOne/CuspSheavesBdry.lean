module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesAction
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCuspLabel
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesPeriod
public import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseFormCoprimeUnit
public import Lib.HilbertModularForms.Silliman.DegreeOne.Root12CuspEval
import Lib.HilbertModularForms.Silliman.DegreeOne.Root12QExp
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Cusp Evaluation Functionals `cuspConstTermHom` and Cusp Separation (`g = 1`)

Constructs:
1. `isUnit_rLoc_of_not_dvd_p`, `cuspUnitForm`, `cuspUnitForm_z0_isUnit`.
2. `cuspConstTermHom` (`root12Submodule A_inf K W.aInf →+ B.RLoc`), `cuspConstTermHom_smul_aInf`,
   `cuspConstTermHom_unit`, and `(ZMod (pe * m))ˣ`-equivariance `cuspConstTermHom_equivariant`.
3. `cuspMor_disjoint` and `exists_infChart_sep_cusp` for completed stalk splittings.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CongruenceSubgroup Complex Filter IsLocalRing
  Matrix.SpecialLinearGroup TauCeti TauCeti.AlgebraicGeometry TauCeti.ModularForm
  TauCeti.RiemannSurface UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Matrix MatrixGroups ModularForm Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section CuspEvalAndSeparation

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

omit [NeZero m] in
lemma isUnit_rLoc_of_not_dvd_p (B : RLocCyclotomicBridge p hm hcop E) {n : ℤ}
    (hnd : ¬ (p : ℤ) ∣ n) : IsUnit (n : B.RLoc) := by
  have hp : p.Prime := Fact.out
  have hcop_n : IsCoprime (p : ℤ) n := Int.isCoprime_iff_gcd_eq_one.mpr
    (by rw [Int.gcd, Int.natAbs_natCast]; exact hp.coprime_iff_not_dvd.mpr fun hd ↦ hnd (Int.natCast_dvd.mpr hd))
  obtain ⟨a, b, hab⟩ := hcop_n
  have hp_max : (p : B.RLoc) ∈ maximalIdeal B.RLoc := by
    rw [mem_maximalIdeal, mem_nonunits_iff]; intro hu
    exact (mem_maximalIdeal _).mp (prime_mem_maximalIdeal_unrO' E) (by simpa using hu.map B.rLocToO')
  exact IsLocalRing.notMem_maximalIdeal.mp fun hn ↦
    (Ideal.IsMaximal.ne_top inferInstance) ((Ideal.eq_top_iff_one _).mpr (by
      have heq : (a : B.RLoc) * (p : B.RLoc) + (b : B.RLoc) * (n : B.RLoc) = 1 := by exact_mod_cast hab
      exact heq ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ _ hp_max) (Ideal.mul_mem_left _ _ hn)))

def cuspUnitForm (B : RLocCyclotomicBridge p hm hcop E) {pe : ℕ} [NeZero pe]
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (z : Gamma1CuspsUnram pe m)
    (w : ℕ) (hw_odd : Odd w) (hw13 : 13 ≤ w) : CuspUnitFormAt B pe w z.rep :=
  (exists_cuspUnitFormAt_all B hw_odd hw13 z.rep z.hrep (Or.inl hpe)).some.1

lemma cuspUnitForm_z0_isUnit (B : RLocCyclotomicBridge p hm hcop E) {pe : ℕ} [NeZero pe]
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (z : Gamma1CuspsUnram pe m)
    (w : ℕ) (hw_odd : Odd w) (hw13 : 13 ≤ w) :
    IsUnit ((cuspUnitForm B hpe z w hw_odd hw13).z0 : B.RLoc) :=
  isUnit_rLoc_of_not_dvd_p B (cuspUnitForm B hpe z w hw_odd hw13).hz0_ndvd

def cuspConstTermHom {pe w : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (hw_odd : Odd w) (hw13 : 13 ≤ w)
    (W : BaseCuspWeightForm B pe w) (z : Gamma1CuspsUnram pe m) :
    (let hmN := dvd_mul_left m pe
      let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
      have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
      have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
      root12Submodule (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
        (LOneK (pe * m) m hmN) W.aInf) →+ B.RLoc :=
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
  let U := cuspUnitForm B hpe z w hw_odd hw13
  { toFun := fun x ↦ (U.z0 : B.RLoc) * cuspRatioEvalHom C hcop_pe z.rep z.hrep W U x
    map_zero' := by rw [(cuspRatioEvalHom C hcop_pe z.rep z.hrep W U).map_zero, mul_zero]
    map_add' := fun x y ↦ by rw [(cuspRatioEvalHom C hcop_pe z.rep z.hrep W U).map_add, mul_add] }

lemma cuspConstTermHom_smul_aInf {pe w : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (hw_odd : Odd w) (hw13 : 13 ≤ w)
    (W : BaseCuspWeightForm B pe w) (z : Gamma1CuspsUnram pe m) (x y)
    (a : let hmN := dvd_mul_left m pe
      let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
      projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
    (hy : y.1 = a.1 * x.1) :
    cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z y =
      (let hmN := dvd_mul_left m pe
      let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
      cuspEvalHom C hcop_pe z.rep z.hrep a) *
        cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z x := by
  let U := cuspUnitForm B hpe z w hw_odd hw13
  change (U.z0 : B.RLoc) * cuspRatioEvalHom C hcop_pe z.rep z.hrep W U y =
    (let hmN := dvd_mul_left m pe
      let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
      cuspEvalHom C hcop_pe z.rep z.hrep a) *
        ((U.z0 : B.RLoc) * cuspRatioEvalHom C hcop_pe z.rep z.hrep W U x)
  rw [cuspRatioEvalHom_smul_aInf C hcop_pe z.rep z.hrep W U x y a hy]; ring

lemma cuspConstTermHom_unit {pe w : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (hw_odd : Odd w) (hw13 : 13 ≤ w)
    (W : BaseCuspWeightForm B pe w) (z : Gamma1CuspsUnram pe m) :
    let hmN := dvd_mul_left m pe
    let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
    have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
    ∃ u : root12Submodule (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
      (LOneK (pe * m) m hmN) W.aInf,
      cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z u = 1 := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
  let U := cuspUnitForm B hpe z w hw_odd hw13
  let c : B.RLoc := (cuspUnitForm_z0_isUnit B hpe z w hw_odd hw13).unit⁻¹.1
  let u₀ : root12Submodule (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
      (LOneK (pe * m) m hmN) W.aInf := ⟨U.u W, U.u_mem_root12Submodule W⟩
  obtain ⟨r_u, hr_u⟩ := U.u_mem_root12Submodule W
  have hu_mem : rLocToLOneK B hmN c * U.u W ∈
      root12Submodule (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
        (LOneK (pe * m) m hmN) W.aInf := by
    refine ⟨algebraMap B.RLoc (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) (c ^ 12) * r_u, ?_⟩
    have hc_alg : algebraMap (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
        (LOneK (pe * m) m hmN) (algebraMap B.RLoc _ (c ^ 12)) = (rLocToLOneK B hmN c) ^ 12 := by
      change (rLocToLOneK B hmN) (c ^ 12) = _
      exact map_pow _ c 12
    rw [mul_pow, map_mul, hc_alg, mul_assoc, hr_u]
  refine ⟨⟨rLocToLOneK B hmN c * U.u W, hu_mem⟩, ?_⟩
  change (U.z0 : B.RLoc) * cuspRatioEvalHom C hcop_pe z.rep z.hrep W U
      ⟨rLocToLOneK B hmN c * U.u W, hu_mem⟩ = 1
  rw [cuspRatioEvalHom_smul_rLoc C hcop_pe z.rep z.hrep W U c u₀ _ rfl,
    cuspRatioEvalHom_unit C hcop_pe z.rep z.hrep W U, mul_one]
  exact (cuspUnitForm_z0_isUnit B hpe z w hw_odd hw13).mul_val_inv

lemma cuspConstTermHom_equivariant {pe w : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (hw_odd : Odd w) (hw13 : 13 ≤ w)
    (W : BaseCuspWeightForm B pe w) (a : (ZMod (pe * m))ˣ) (z : Gamma1CuspsUnram pe m)
    (s : Γ(ℰ₀ B W, ⊤)) :
    let hmN := dvd_mul_left m pe
    let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
    have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
    let xs : root12GlobalSubgroup B W := ℰ₀_globalEquiv B W s
    let xs' : root12GlobalSubgroup B W := ℰ₀_globalEquiv B W ((ρℰ₀ B W a).asHom.app ⊤ s)
    cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z ⟨xs'.1, xs'.2.2⟩ =
      (cuspKappa a z : ℤ) •
        cuspConstTermHom C hcop_pe hpe hw_odd hw13 W (a⁻¹ • z) ⟨xs.1, xs.2.2⟩ := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
  let xs := ℰ₀_globalEquiv B W s
  let xs' := ℰ₀_globalEquiv B W ((ρℰ₀ B W a).asHom.app ⊤ s)
  let U₁ := cuspUnitForm B hpe z w hw_odd hw13
  let U₂ := cuspUnitForm B hpe (a⁻¹ • z) w hw_odd hw13
  apply B.toCyclotomicField_injective; apply (cyclotomicFieldToComplex m).injective
  have ht1 := root12ToModularForm_constTerm_slash B C hcop_pe z.rep z.hrep W U₁ xs'
  have ht2 := root12ToModularForm_constTerm_slash B C hcop_pe (a⁻¹ • z).rep (a⁻¹ • z).hrep W U₂ xs
  obtain ⟨γ, hγ⟩ := exists_sl2z_lift_diagSL (pe * m) a
  obtain ⟨hγ0, hγu⟩ := gamma0Map_lift_diagSL a hγ
  have horb : (Gamma1 (pe * m)).cuspOrbitOfSL2Z (γ * z.rep) =
      (Gamma1 (pe * m)).cuspOrbitOfSL2Z ((a⁻¹ • z).rep) := by
    have hs := smul_mk_gamma1CuspsUnram a⁻¹ ⟨z.rep, z.hrep⟩ (γ := γ) (by simpa using hγ)
    rw [Gamma1CuspsUnram.mk_rep] at hs; exact Quotient.exact (hs.symm.trans (Gamma1CuspsUnram.mk_rep _).symm)
  obtain ⟨h, j, hh, hrel⟩ := exists_gamma1_mul_T_of_cuspOrbit_eq
    (three_le_mul_of_hpe m Fact.out hpe) (γ * z.rep) ((a⁻¹ • z).rep)
    (not_irreg4_of_hpe Fact.out hpe ⟨_, (a⁻¹ • z).hrep⟩) horb
  have hkap : cuspKappa a z = cuspSgn (pe * m) (γ * z.rep) ((a⁻¹ • z).rep) :=
    cuspKappa_eq_cuspSgn_any z hγ
  let G := root12ToModularForm B W xs
  have hG_inv : (⇑G ∣[(w : ℤ)] h) = ⇑G := by
    rw [_root_.ModularForm.SL_slash]; exact G.slash_action_eq' _ (Subgroup.mem_map_of_mem _ hh)
  have hG_neg : (⇑G ∣[(w : ℤ)] (-1 : SL(2, ℤ))) = (-1 : ℂ) • ⇑G := by
    rw [_root_.ModularForm.SL_slash]
    have hm1 : toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) (-1 : SL(2, ℤ))) =
        (-1 : GL (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [toGL, Matrix.neg_apply, Matrix.one_apply, Units.val_neg, Units.val_one] <;>
        norm_num
    rw [hm1, _root_.ModularForm.slash_neg_one]
    ext τ
    change ((-1 : ℂ) ^ (w : ℤ)) * G τ = (-1 : ℂ) * G τ
    rw [zpow_natCast, hw_odd.neg_one_pow]
  have hGd : (⇑(root12ToModularForm B W xs') : ℍ → ℂ) ∣[(w : ℤ)] z.rep =
      ((cuspKappa a z : ℤ) : ℂ) •
        ((⇑G ∣[(w : ℤ)] (a⁻¹ • z).rep) ∣[(w : ℤ)] (ModularGroup.T ^ j : SL(2, ℤ))) := by
    rw [root12ToModularForm_diamond B W a s,
      coe_diamondOp (w : ℤ) a ⟨γ, hγ0⟩ hγu G]
    have hγ_sl : (⇑G ∣[(w : ℤ)] mapGL ℝ γ) = (⇑G ∣[(w : ℤ)] γ) :=
      (_root_.ModularForm.SL_slash (⇑G) γ).symm
    change (⇑G ∣[(w : ℤ)] mapGL ℝ γ) ∣[(w : ℤ)] z.rep = _
    rw [hγ_sl, ← SlashAction.slash_mul, hrel, SlashAction.slash_mul, SlashAction.slash_mul, hG_inv]
    split_ifs with hsgn
    · have hk : cuspKappa a z = 1 := hkap.trans hsgn
      rw [hk, Units.val_one, Int.cast_one, one_smul]
    · have hk : cuspKappa a z = -1 := by
        rcases Int.units_eq_one_or (cuspKappa a z) with h1 | h1
        · exact absurd (hkap.symm.trans h1) hsgn
        · exact h1
      have h1 : ((-1 : ℂ) • ⇑G) ∣[(w : ℤ)] (a⁻¹ • z).rep = (-1 : ℂ) • (⇑G ∣[(w : ℤ)] (a⁻¹ • z).rep) := by
        rw [_root_.ModularForm.SL_slash, _root_.ModularForm.smul_slash, map_neg, map_one,
          ← _root_.ModularForm.SL_slash]
      have h2 : ((-1 : ℂ) • (⇑G ∣[(w : ℤ)] (a⁻¹ • z).rep)) ∣[(w : ℤ)] (ModularGroup.T ^ j : SL(2, ℤ)) =
          (-1 : ℂ) • ((⇑G ∣[(w : ℤ)] (a⁻¹ • z).rep) ∣[(w : ℤ)] (ModularGroup.T ^ j : SL(2, ℤ))) := by
        rw [_root_.ModularForm.SL_slash, _root_.ModularForm.smul_slash, map_neg, map_one,
          ← _root_.ModularForm.SL_slash]
      rw [show -((a⁻¹ • z).rep) = (-1 : SL(2, ℤ)) * (a⁻¹ • z).rep by simp only [neg_one_mul],
        SlashAction.slash_mul, hG_neg, h1, h2, hk]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  have ht_vadd : Tendsto (fun τ : ℍ ↦ (j : ℝ) +ᵥ τ) UpperHalfPlane.atImInfty
      UpperHalfPlane.atImInfty := by
    rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
    rw [show (UpperHalfPlane.im ∘ fun τ : ℍ ↦ (j : ℝ) +ᵥ τ) = UpperHalfPlane.im from
      funext fun τ ↦ UpperHalfPlane.vadd_im (j : ℝ) τ]
    exact Filter.tendsto_comap
  have ht_T : Tendsto ((⇑G ∣[(w : ℤ)] (a⁻¹ • z).rep) ∣[(w : ℤ)] (ModularGroup.T ^ j : SL(2, ℤ)))
      UpperHalfPlane.atImInfty
      (nhds (cyclotomicFieldToComplex m (B.toCyclotomicField
        (cuspConstTermHom C hcop_pe hpe hw_odd hw13 W (a⁻¹ • z) ⟨xs.1, xs.2.2⟩)))) := by
    have hfun : ((⇑G ∣[(w : ℤ)] (a⁻¹ • z).rep) ∣[(w : ℤ)] (ModularGroup.T ^ j : SL(2, ℤ))) =
        fun τ : ℍ ↦ (⇑G ∣[(w : ℤ)] (a⁻¹ • z).rep) ((j : ℝ) +ᵥ τ) :=
      funext fun τ ↦ TauCeti.ModularForm.slash_T_zpow_apply (w : ℤ) j (⇑G ∣[(w : ℤ)] (a⁻¹ • z).rep) τ
    rw [hfun]; exact ht2.comp ht_vadd
  have ht1' : Tendsto (⇑(root12ToModularForm B W xs') ∣[(w : ℤ)] z.rep) UpperHalfPlane.atImInfty
      (nhds (((cuspKappa a z : ℤ) : ℂ) * cyclotomicFieldToComplex m (B.toCyclotomicField
        (cuspConstTermHom C hcop_pe hpe hw_odd hw13 W (a⁻¹ • z) ⟨xs.1, xs.2.2⟩)))) := by
    rw [hGd]; exact ht_T.const_smul ((cuspKappa a z : ℤ) : ℂ)
  have heq := tendsto_nhds_unique ht1 ht1'
  rw [zsmul_eq_mul, map_mul, map_mul, map_intCast, map_intCast]
  exact heq

lemma cuspMor_disjoint {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hN3 : 3 ≤ pe * m)
    (hcop_pe : Nat.Coprime m pe) {u₁ u₂ : Gamma1CuspsUnram pe m} (hu : u₁ ≠ u₂) :
    Disjoint (Set.range (cuspMor C hcop_pe u₁.rep u₁.hrep))
      (Set.range (cuspMor C hcop_pe u₂.rep u₂.hrep)) := by
  rw [Set.disjoint_iff]; rintro y ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩; apply hu
  have hz_eq : z₁ = z₂ := by
    have h1 := congrArg (yZero B (dvd_mul_left m pe) ↘ Spec (.of B.RLoc)) (hz₁.trans hz₂.symm)
    rw [← Scheme.Hom.comp_apply, cuspMor_over, ← Scheme.Hom.comp_apply, cuspMor_over] at h1; exact h1
  subst hz_eq
  let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
    (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
  let ev1 := cuspEvalHom C hcop_pe u₁.rep u₁.hrep
  let ev2 := cuspEvalHom C hcop_pe u₂.rep u₂.hrep
  have hspec : Spec.map (CommRingCat.ofHom ev1.toRingHom) z₁ =
      Spec.map (CommRingCat.ofHom ev2.toRingHom) z₁ :=
    (projectiveLineNormalization.ιInfinity B.RLoc
      (jUnit (dvd_mul_left m pe))).isOpenEmbedding.injective (hz₁.trans hz₂.symm)
  have hres : ∀ x, IsLocalRing.residue B.RLoc (ev1 x) = IsLocalRing.residue B.RLoc (ev2 x) := fun x ↦ by
    let f₀ := x - algebraMap B.RLoc _ (ev1 x)
    have hmem1 : ev1 f₀ ∈ z₁.asIdeal := by
      have hz0 : ev1 f₀ = 0 := by simp [f₀]
      rw [hz0]; exact z₁.asIdeal.zero_mem
    have hmem2 : ev2 f₀ ∈ z₁.asIdeal := by
      change f₀ ∈ (Spec.map (CommRingCat.ofHom ev2.toRingHom) z₁).asIdeal; rw [← hspec]; exact hmem1
    have hmax := IsLocalRing.le_maximalIdeal z₁.isPrime.ne_top hmem2
    rw [show ev2 f₀ = ev2 x - ev1 x by simp [f₀]] at hmax
    exact (sub_eq_zero.mp ((IsLocalRing.residue_eq_zero_iff _).mpr hmax)).symm
  rw [← u₁.mk_rep, ← u₂.mk_rep]
  exact Quotient.sound (cuspOrbitOfSL2Z_Gamma1_eq_of_cuspEvalHom_residue_eq B C hN3 hcop_pe
    u₁.rep u₂.rep u₁.hrep u₂.hrep hres)

lemma exists_infChart_sep_cusp {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hN3 : 3 ≤ pe * m) (hcop_pe : Nat.Coprime m pe)
    (c : CuspOrbits pe m) (u₀ : Gamma1CuspsUnram pe m) (_ : cuspOrbitProj pe m u₀ = c) :
    let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) := (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
    ∃ f : projectiveLineNormalization.infinityChart B.RLoc (jUnit (dvd_mul_left m pe)),
      cuspEvalHom C hcop_pe u₀.rep u₀.hrep f = 1 ∧
        ∀ u : Gamma1CuspsUnram pe m, cuspOrbitProj pe m u = c → u ≠ u₀ →
          cuspEvalHom C hcop_pe u.rep u.hrep f = 0 := by
  classical
  let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) := (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
  let C_b := mkChartBundle B pe
  let _ := C_b.crInf
  let Rinf := projectiveLineNormalization.infinityChart B.RLoc (jUnit (dvd_mul_left m pe))
  have hdiff (u : Gamma1CuspsUnram pe m) (hne : u ≠ u₀) :
      ∃ y : Rinf, IsUnit (cuspEvalHom C hcop_pe u₀.rep u₀.hrep y) ∧
        cuspEvalHom C hcop_pe u.rep u.hrep y = 0 := by
    have hnot : ∃ x : Rinf, IsLocalRing.residue B.RLoc (cuspEvalHom C hcop_pe u₀.rep u₀.hrep x) ≠
        IsLocalRing.residue B.RLoc (cuspEvalHom C hcop_pe u.rep u.hrep x) := by
      by_contra hall; push Not at hall
      have horb := cuspOrbitOfSL2Z_Gamma1_eq_of_cuspEvalHom_residue_eq B C hN3 hcop_pe
        u₀.rep u.rep u₀.hrep u.hrep hall
      exact hne (by rw [← u.mk_rep, ← u₀.mk_rep]; exact Quotient.sound horb.symm)
    obtain ⟨x, hx⟩ := hnot
    let ev0 := cuspEvalHom C hcop_pe u₀.rep u₀.hrep
    let evu := cuspEvalHom C hcop_pe u.rep u.hrep
    refine ⟨x - algebraMap B.RLoc Rinf (evu x), ?_, by
      rw [map_sub, (cuspEvalHom C hcop_pe u.rep u.hrep).commutes]
      exact sub_self _⟩
    have hc : ev0 (algebraMap B.RLoc Rinf (evu x)) = evu x := ev0.commutes _
    rw [map_sub, hc]
    exact IsLocalRing.notMem_maximalIdeal.mp fun hm' ↦ by
      have hz : IsLocalRing.residue B.RLoc (ev0 x - evu x) = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hm'
      rw [map_sub, sub_eq_zero] at hz; exact hx hz
  choose g hg1 hg0 using hdiff
  let S : Finset (Gamma1CuspsUnram pe m) := Finset.univ.filter (fun u ↦ cuspOrbitProj pe m u = c ∧ u ≠ u₀)
  let f₀ : Rinf := ∏ u ∈ S.attach, g u.1 (Finset.mem_filter.mp u.2).2.2
  have hu0 : IsUnit (cuspEvalHom C hcop_pe u₀.rep u₀.hrep f₀) := by
    rw [map_prod]; exact IsUnit.prod_iff.mpr fun u _ ↦ hg1 u.1 _
  refine ⟨algebraMap B.RLoc Rinf hu0.unit⁻¹.1 * f₀, ?_, fun u huc hne ↦ ?_⟩
  · rw [map_mul, AlgHom.commutes]; exact hu0.val_inv_mul
  · have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huc, hne⟩
    have hf0_z : cuspEvalHom C hcop_pe u.rep u.hrep f₀ = 0 := by
      dsimp only [f₀]
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_attach S ⟨u, huS⟩) (hg0 u hne)
    rw [map_mul, hf0_z, mul_zero]

end CuspEvalAndSeparation

end Lib.HilbertModularForms.Silliman.DegreeOne
