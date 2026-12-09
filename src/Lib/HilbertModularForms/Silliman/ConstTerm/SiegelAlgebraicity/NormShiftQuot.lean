module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionStep
import Lib.HilbertModularForms.Geometry.Compactification.DualPosBasis
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionInner
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Henselian.Basic

/-!
# Shifted Norm-Filtration & Inner Norm-Division (`NormShiftQuot`)

1. `posNormFiltration C R`: ideal of `FormalRingQ0Lat ... R` vanishing on `{posNormInt < C}`.
2. `normDivisionCutoff S`: explicit cutoff `B₀` depending only on `(S.μ, S.t₀)`.
3. `normDivision_inner_shift`: shifted inner division sending `posNormFiltration C` into
   `∑ j, posNormFiltration B * S.y j` whenever `normDivisionCutoff S ≤ C` and `2 ^ g * B ≤ C`.
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section NormShift

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Ideal of `FormalRingQ0Lat ... R` consisting of series vanishing on `{posNormInt M_hi < C}`. -/
def posNormFiltration {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (C : ℕ) (R : Type*) [CommRing R] :
    Ideal (FormalRingQ0Lat L M_hi hL U hU hUL R) where
  carrier := { f | ∀ lam : PosSupport M_hi, posNormInt M_hi lam < C → f.1.1.coeff lam = 0 }
  zero_mem' _ _ := rfl
  add_mem' {a b} ha hb lam hlam := by
    change a.1.1.coeff lam + b.1.1.coeff lam = 0
    rw [ha lam hlam, hb lam hlam, add_zero]
  smul_mem' r f hf lam hlam := by
    change ∑ p ∈ posPairs M_hi lam, r.1.1.coeff p.1 * f.1.1.coeff p.2 = 0
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp2 : posNormInt M_hi p.2 ≤ posNormInt M_hi lam := by
      have hadd : PosSupport.add p.1 p.2 = lam := Subtype.ext (FormalQSeries.mem_posPairs.mp hp)
      rw [← hadd]
      exact le_trans (Nat.le_add_left _ _) (posNormInt_add_ge M_hi p.1 p.2)
    rw [hf p.2 (lt_of_le_of_lt hp2 hlam), mul_zero]

lemma mem_posNormFiltration {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {C : ℕ} {R : Type*} [CommRing R] {f : FormalRingQ0Lat L M_hi hL U hU hUL R} :
    f ∈ posNormFiltration C R ↔
      ∀ lam : PosSupport M_hi, posNormInt M_hi lam < C → f.1.1.coeff lam = 0 := Iff.rfl

/-- Explicit cutoff `B₀` depending only on `(S.μ, S.t₀)` for shifted inner norm division. -/
def normDivisionCutoff {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O : Type*} [CommRing O] {K : ℕ}
    (S : NormDivisionSystem L M_hi hL U hU hUL O K) : ℕ :=
  let g := Fintype.card (InfinitePlace F)
  let N_max := Finset.univ.sup fun j : Fin K ↦ posNormInt M_hi (S.μ j)
  max 1 (Nat.ceil ((N_max : ℝ) / S.t₀ ^ g) + 1)

/-- Shifted inner norm-division: if `normDivisionCutoff S ≤ C` and `2 ^ g * B ≤ C`, every
`f ∈ posNormFiltration C O` writes as `∑ j, g j * S.y j` with `g j ∈ posNormFiltration B O`. -/
theorem normDivision_inner_shift {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    {O : Type*} [CommRing O] {K : ℕ}
    (S : NormDivisionSystem L M_hi hL U hU hUL O K) {B C : ℕ}
    (hC₀ : normDivisionCutoff S ≤ C) (hBC : 2 ^ Fintype.card (InfinitePlace F) * B ≤ C)
    {f : FormalRingQ0Lat L M_hi hL U hU hUL O} (hf : f ∈ posNormFiltration C O) :
    ∃ g : Fin K → FormalRingQ0Lat L M_hi hL U hU hUL O,
      (∀ j, g j ∈ posNormFiltration B O) ∧ f = ∑ j : Fin K, g j * S.y j := by
  classical
  let T := FormalRingQ0Lat L M_hi hL U hU hUL O
  let g : ℕ := Fintype.card (InfinitePlace F)
  have hBC' : 2 ^ g * B ≤ C := hBC
  have hg_pos : (0 : ℝ) < g := by
    dsimp only [g]; rw [card_infinitePlace_eq_finrank]
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  let B₀ := normDivisionCutoff S
  have hB₀_pos : 1 ≤ B₀ := le_max_left _ _
  have ht_le_of_ge (j : Fin K) {ν : PosSupport M_hi} (hge : B₀ ≤ posNormInt M_hi ν) :
      (posNormReal (S.μ j) / posNormReal ν) ^ (1 / (g : ℝ)) ≤ S.t₀ := by
    have hν_pos : (0 : ℝ) < (posNormInt M_hi ν : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht₀g : (0 : ℝ) < S.t₀ ^ g := pow_pos S.ht₀_pos g
    have hceil : ((Finset.univ.sup fun j : Fin K ↦ posNormInt M_hi (S.μ j) : ℕ) : ℝ) / S.t₀ ^ g ≤
        (posNormInt M_hi ν : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) ((le_max_right _ _).trans hge))
    have hrat : posNormReal (S.μ j) / posNormReal ν ≤ S.t₀ ^ g := by
      rw [posNormReal_eq_div_scale, posNormReal_eq_div_scale,
        div_div_div_cancel_right₀ (Nat.cast_pos.mpr (posNormScale_pos M_hi)).ne']
      have hμ_le : (posNormInt M_hi (S.μ j) : ℝ) ≤
          ((Finset.univ.sup fun j : Fin K ↦ posNormInt M_hi (S.μ j) : ℕ) : ℝ) := by
        exact_mod_cast Finset.le_sup (f := fun j : Fin K ↦ posNormInt M_hi (S.μ j)) (Finset.mem_univ j)
      rw [div_le_iff₀ hν_pos]
      have h2 := (div_le_iff₀ ht₀g).mp hceil
      nlinarith
    have hr := Real.rpow_le_rpow (div_nonneg (posNormReal_nonneg _) (posNormReal_nonneg _)) hrat
      (by positivity : (0 : ℝ) ≤ 1 / (g : ℝ))
    rwa [← Real.rpow_natCast S.t₀ g, ← Real.rpow_mul S.ht₀_pos.le,
      mul_one_div_cancel hg_pos.ne', Real.rpow_one] at hr
  have hstep_exists (k : ℕ) (hk : C ≤ k) (r : T)
      (hr : ∀ lam : PosSupport M_hi, posNormInt M_hi lam < k → r.1.1.coeff lam = 0) :
      ∃ δ : Fin K → T,
        (∀ lam : PosSupport M_hi, posNormInt M_hi lam < k + 1 →
          (r - ∑ j : Fin K, δ j * S.y j).1.1.coeff lam = 0) ∧
        (∀ j lam, 2 ^ g * posNormInt M_hi lam < k → (δ j).1.1.coeff lam = 0) := by
    obtain ⟨reps, hreps_mem, hreps_uniq, hreps_cov⟩ := exists_unique_orbit_reps U hU hUL k
    have hpick (x : {ν // ν ∈ reps}) :
        ∃ (j : Fin K) (ν' : PosSupport M_hi) (hν'L : ν'.1 ∈ L),
          k ≤ 2 ^ g * posNormInt M_hi ν' ∧
          ∀ lam : PosSupport M_hi, posNormInt M_hi lam ≤ k →
            ((orbitSumLat O (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU)
                (hUL := hUL) ν' hν'L) * S.y j).1.1.coeff lam =
              if ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) x.1 = lam then
                (S.y j).1.1.coeff (S.μ j) else 0 := by
      have hνL := (hreps_mem x.1 x.2).1
      have hνk := (hreps_mem x.1 x.2).2
      have hν_ne0 : x.1 ≠ PosSupport.zero M_hi := fun h0 ↦ by
        rw [h0, (posNormInt_eq_zero_iff M_hi _).mpr rfl] at hνk; omega
      obtain ⟨j, u₀, happrox⟩ := S.hcover x.1 hν_ne0
      let ν_rot := PosSupport.smulUnit u₀.1 (hU u₀.2) x.1
      have hνrot_ne0 : ν_rot ≠ PosSupport.zero M_hi := fun h0 ↦ hν_ne0 <| by
        have := congrArg (PosSupport.smulUnit u₀.1⁻¹ (inv_mem (hU u₀.2))) h0
        rw [smulUnit_inv_smulUnit] at this
        exact this.trans (Subtype.ext (by simp [PosSupport.smulUnit, PosSupport.zero]))
      have hνrot_k : posNormInt M_hi ν_rot = k := by rw [posNormInt_smulUnit, hνk]
      obtain ⟨ν', hν'eq, _, hν'ge, _, hstrict⟩ := S.hdom j ν_rot hνrot_ne0
        (ht_le_of_ge j (by omega)) happrox
      have hν'L : ν'.1 ∈ L := by
        rw [hν'eq]; exact L.sub_mem (hUL u₀.1 u₀.2 x.1.1 hνL) (S.hμ_L j)
      have hν'bound : k ≤ 2 ^ g * posNormInt M_hi ν' := by
        have hsc : (0 : ℝ) < (posNormScale M_hi : ℝ) := Nat.cast_pos.mpr (posNormScale_pos M_hi)
        have h1 : (posNormReal ν_rot : ℝ) ≤ (2 : ℝ) ^ g * posNormReal ν' := by
          have hmul := mul_le_mul_of_nonneg_left hν'ge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ g)
          rw [← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow,
            one_mul] at hmul
          exact hmul
        rw [posNormReal_eq_div_scale, posNormReal_eq_div_scale, hνrot_k,
          ← mul_div_assoc, div_le_div_iff_of_pos_right hsc] at h1
        exact_mod_cast h1
      refine ⟨j, ν', hν'L, hν'bound, fun lam hlam ↦ ?_⟩
      have hdec := S.coeff_orbitSumLat_mul_y j hνrot_ne0 hν'L hν'eq hstrict lam (by omega)
      have horb_iff : (∃ u : U, PosSupport.smulUnit u.1 (hU u.2) ν_rot = lam) ↔
          (∃ u : U, PosSupport.smulUnit u.1 (hU u.2) x.1 = lam) :=
        ⟨fun ⟨u, hu⟩ ↦ ⟨u * u₀, (smulUnit_mul (hU u.2) (hU u₀.2) x.1).symm.trans hu⟩,
         fun ⟨u, hu⟩ ↦ ⟨u * u₀⁻¹,
           (smulUnit_mul (hU u.2) (inv_mem (hU u₀.2)) ν_rot).symm.trans (by
             dsimp only [ν_rot]; rw [smulUnit_inv_smulUnit]; exact hu)⟩⟩
      simpa only [horb_iff] using hdec
    let jOf (x : {ν // ν ∈ reps}) : Fin K := (hpick x).choose
    let ν'Of (x : {ν // ν ∈ reps}) : PosSupport M_hi := (hpick x).choose_spec.choose
    let hν'LOf (x : {ν // ν ∈ reps}) : (ν'Of x).1 ∈ L := (hpick x).choose_spec.choose_spec.choose
    let hν'Spec (x : {ν // ν ∈ reps}) := (hpick x).choose_spec.choose_spec.choose_spec
    let cOf (x : {ν // ν ∈ reps}) : O :=
      r.1.1.coeff x.1 * (((S.hy_unit (jOf x)).unit⁻¹ : Oˣ) : O)
    let term (x : {ν // ν ∈ reps}) : T :=
      FormalRingQ0Lat.constHom O (cOf x) *
        orbitSumLat O (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
          (ν'Of x) (hν'LOf x)
    let δ (j : Fin K) : T := ∑ x ∈ reps.attach.filter (fun x ↦ jOf x = j), term x
    have hsum_δ : ∑ j : Fin K, δ j * S.y j = ∑ x ∈ reps.attach, term x * S.y (jOf x) := by
      simp_rw [δ, Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]
    refine ⟨δ, fun lam hlam ↦ ?_, fun j lam hlam ↦ ?_⟩
    · have hle : posNormInt M_hi lam ≤ k := Nat.lt_succ_iff.mp hlam
      change r.1.1.coeff lam - (∑ j : Fin K, δ j * S.y j).1.1.coeff lam = 0
      rw [hsum_δ, coeff_finset_sum]
      have hterm_val (x : {ν // ν ∈ reps}) :
          (term x * S.y (jOf x)).1.1.coeff lam =
            if ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) x.1 = lam then r.1.1.coeff x.1 else 0 := by
        rw [show term x * S.y (jOf x) = FormalRingQ0Lat.constHom O (cOf x) *
            (orbitSumLat O (ν'Of x) (hν'LOf x) * S.y (jOf x)) by simp only [term, mul_assoc],
          coeff_constHom_mul, (hν'Spec x).2 lam hle]
        split_ifs
        · dsimp only [cOf]
          rw [mul_assoc, show (((S.hy_unit (jOf x)).unit⁻¹ : Oˣ) : O) *
            (S.y (jOf x)).1.1.coeff (S.μ (jOf x)) = 1 by simp, mul_one]
        · rw [mul_zero]
      simp_rw [hterm_val]
      by_cases hlt : posNormInt M_hi lam < k
      · rw [hr lam hlt, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr ?_
        rintro ⟨u, hu⟩
        have hEq : posNormInt M_hi x.1 = posNormInt M_hi lam := by
          rw [← hu, posNormInt_smulUnit]
        rw [(hreps_mem x.1 x.2).2] at hEq; omega
      · have hEqk : posNormInt M_hi lam = k := by omega
        by_cases hlamL : lam.1 ∈ L
        · obtain ⟨x₀, hx₀, u₀, hu₀⟩ := hreps_cov lam hlamL hEqk
          rw [Finset.sum_eq_single ⟨x₀, hx₀⟩]
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨u₀, hu₀⟩ h, ← hu₀,
              coeff_smulUnit_eq r u₀ x₀, sub_self]
          · intro x _ hne
            refine ite_eq_right_iff.mpr ?_
            rintro ⟨u, hu⟩
            exfalso; apply hne; apply Subtype.ext
            refine hreps_uniq x.1 x.2 x₀ hx₀ ⟨u₀⁻¹ * u, ?_⟩
            exact (smulUnit_mul (inv_mem (hU u₀.2)) (hU u.2) x.1).symm.trans (by
              rw [hu, ← hu₀, smulUnit_inv_smulUnit])
          · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
        · rw [r.2 lam hlamL, zero_sub, neg_eq_zero]
          refine Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr ?_
          rintro ⟨u, rfl⟩
          exact False.elim (hlamL (hUL u.1 u.2 x.1.1 (hreps_mem x.1 x.2).1))
    · rw [coeff_finset_sum]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [coeff_constHom_mul, coeff_orbitSumLat, ite_eq_right_iff.mpr, mul_zero]
      rintro ⟨u, rfl⟩
      rw [posNormInt_smulUnit] at hlam
      have h1 : k ≤ 2 ^ g * posNormInt M_hi (ν'Of x) := (hν'Spec x).1
      omega
  let stepRec : (n : ℕ) → {r : T // ∀ lam, posNormInt M_hi lam < max C n → r.1.1.coeff lam = 0} :=
    fun n ↦ Nat.rec (motive := fun m ↦ {r : T // ∀ lam, posNormInt M_hi lam < max C m → r.1.1.coeff lam = 0})
      ⟨f, fun lam h ↦ hf lam (by simpa using h)⟩
      (fun k rk ↦
        if hk : C ≤ k then
          let hδ := hstep_exists k hk rk.1 (fun lam h ↦ rk.2 lam (lt_of_lt_of_le h (le_max_right _ _)))
          ⟨rk.1 - ∑ j : Fin K, hδ.choose j * S.y j, fun lam h ↦
            hδ.choose_spec.1 lam (by
              have : max C (k + 1) = k + 1 := max_eq_right (by omega)
              rwa [this] at h)⟩
        else
          ⟨rk.1, fun lam h ↦ rk.2 lam (by
            have h1 : max C (k + 1) = C := max_eq_left (by omega)
            have h2 : max C k = C := max_eq_left (by omega)
            rwa [h1, ← h2] at h)⟩) n
  let δSeq (k : ℕ) (j : Fin K) : T :=
    if hk : C ≤ k then
      (hstep_exists k hk (stepRec k).1
        (fun lam h ↦ (stepRec k).2 lam (lt_of_lt_of_le h (le_max_right _ _)))).choose j
    else 0
  have hstep_eq (k : ℕ) : (stepRec (k + 1)).1 = (stepRec k).1 - ∑ j : Fin K, δSeq k j * S.y j := by
    dsimp only [stepRec, δSeq]
    split_ifs with hk
    · rfl
    · simp only [zero_mul, Finset.sum_const_zero, sub_zero]
  have hδ_vanish (k : ℕ) (j : Fin K) (lam : PosSupport M_hi)
      (hlam : 2 ^ g * posNormInt M_hi lam < k) : (δSeq k j).1.1.coeff lam = 0 := by
    dsimp only [δSeq]
    split_ifs with hk
    · exact (hstep_exists k hk (stepRec k).1
        (fun lam h ↦ (stepRec k).2 lam (lt_of_lt_of_le h (le_max_right _ _)))).choose_spec.2 j lam hlam
    · rfl
  have hδ_lt_C (k : ℕ) (hk : k < C) (j : Fin K) : δSeq k j = 0 := by
    dsimp only [δSeq]; exact dite_eq_right (not_le.mpr hk)
  have htele (n : ℕ) : f = (stepRec n).1 + ∑ k ∈ Finset.range n, ∑ j : Fin K, δSeq k j * S.y j := by
    induction n with
    | zero => simp [stepRec]
    | succ n ih => rw [Finset.sum_range_succ, hstep_eq n]; linear_combination ih
  let gOut (j : Fin K) : T :=
    ⟨⟨⟨fun lam ↦ ∑ k ∈ Finset.range (2 ^ g * posNormInt M_hi lam + 1), (δSeq k j).1.1.coeff lam⟩,
      fun u ↦ by
        ext lam
        change ∑ k ∈ Finset.range (2 ^ g * posNormInt M_hi
          (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) lam) + 1),
            (δSeq k j).1.1.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) lam) = _
        rw [posNormInt_smulUnit]
        refine Finset.sum_congr rfl fun k _ ↦ coeff_smulUnit_eq (δSeq k j) u⁻¹ lam⟩,
      fun lam hlam ↦ by
        change ∑ k ∈ Finset.range (2 ^ g * posNormInt M_hi lam + 1), (δSeq k j).1.1.coeff lam = 0
        exact Finset.sum_eq_zero fun k _ ↦ (δSeq k j).2 lam hlam⟩
  have hgOut_eq (j : Fin K) (lam : PosSupport M_hi) (M : ℕ)
      (hM : 2 ^ g * posNormInt M_hi lam + 1 ≤ M) :
      (gOut j).1.1.coeff lam = (∑ k ∈ Finset.range M, δSeq k j).1.1.coeff lam := by
    rw [coeff_finset_sum]
    change ∑ k ∈ Finset.range (2 ^ g * posNormInt M_hi lam + 1), (δSeq k j).1.1.coeff lam =
      ∑ k ∈ Finset.range M, (δSeq k j).1.1.coeff lam
    refine Finset.sum_subset (Finset.range_mono hM) fun k _ hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    exact hδ_vanish k j lam (by omega)
  refine ⟨gOut, fun j lam hlam ↦ ?_, Subtype.ext (Subtype.ext (FormalQSeries.ext (funext fun lam ↦ ?_)))⟩
  · change ∑ k ∈ Finset.range (2 ^ g * posNormInt M_hi lam + 1), (δSeq k j).1.1.coeff lam = 0
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk_lt : k < C := by
      have h2g : 0 < 2 ^ g := pow_pos (by norm_num) g
      have h1 : 2 ^ g * posNormInt M_hi lam + 1 ≤ 2 ^ g * B := by
        have hlt : posNormInt M_hi lam + 1 ≤ B := hlam
        have hmul := Nat.mul_le_mul_left (2 ^ g) hlt
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      omega
    rw [hδ_lt_C k hk_lt j]; rfl
  · let M : ℕ := 2 ^ g * posNormInt M_hi lam + 1
    have hM_gt : posNormInt M_hi lam < M := by
      have h2g : 1 ≤ 2 ^ g := Nat.one_le_pow g 2 (by norm_num)
      have : posNormInt M_hi lam ≤ 2 ^ g * posNormInt M_hi lam := Nat.le_mul_of_pos_left _ h2g
      omega
    have hrM : (stepRec M).1.1.1.coeff lam = 0 :=
      (stepRec M).2 lam (lt_of_lt_of_le hM_gt (le_max_right _ _))
    have hfM : f.1.1.coeff lam = (∑ j : Fin K, (∑ k ∈ Finset.range M, δSeq k j) * S.y j).1.1.coeff lam := by
      have h1 := congrArg (fun z : T ↦ z.1.1.coeff lam) (htele M)
      change f.1.1.coeff lam = (stepRec M).1.1.1.coeff lam + _ at h1
      rw [h1, hrM, zero_add, Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
    rw [hfM, coeff_finset_sum, coeff_finset_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ∑ p ∈ posPairs M_hi lam, (∑ k ∈ Finset.range M, δSeq k j).1.1.coeff p.1 * (S.y j).1.1.coeff p.2 =
      ∑ p ∈ posPairs M_hi lam, (gOut j).1.1.coeff p.1 * (S.y j).1.1.coeff p.2
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp1_le : posNormInt M_hi p.1 ≤ posNormInt M_hi lam := by
      have hadd : PosSupport.add p.1 p.2 = lam := Subtype.ext (FormalQSeries.mem_posPairs.mp hp)
      rw [← hadd]
      exact le_trans (Nat.le_add_right _ _) (posNormInt_add_ge M_hi p.1 p.2)
    have hM_p1 : 2 ^ g * posNormInt M_hi p.1 + 1 ≤ M := by dsimp only [M]; gcongr
    rw [hgOut_eq j p.1 M hM_p1]

end NormShift

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
