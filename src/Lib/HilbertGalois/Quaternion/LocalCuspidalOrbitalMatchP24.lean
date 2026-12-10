module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP20
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP24Aux3
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP12
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP13
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP23
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP24Aux1
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section SplitVanish

omit [NumberField.IsTotallyReal F] in
lemma localGL2SplitOrbitalFn_diag_eq_zero (v₀ : New.FinPlace F) {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    (θ : K₂ˣ →* ℂˣ)
    {u₁ u₂ : (New.LocField v₀)ˣ} (hne : u₁ ≠ u₂) :
    localGL2SplitOrbitalFn v₀ (localGL2Depth0TestFn v₀ K₂ θ)
      (upperMat (New.LocField v₀) u₁ u₂ 0) = 0 := by
  let K := New.LocField v₀
  let R := New.LocInt v₀
  let k := New.ResField v₀
  let f := localGL2Depth0TestFn v₀ K₂ θ
  let γ₀ := upperMat K u₁ u₂ 0
  let ϖ : K := New.uniformizer v₀
  have hϖ_val : Valued.v ϖ = WithZero.exp (-1) := New.v_uniformizer v₀
  let n_rep (r : ℕ) : GL (Fin 2) K :=
    upperMat K 1 1 (if r = 0 then 0 else ϖ ^ (-(r : ℤ)))
  have hn_inv_conj (r : ℕ) (a d : Kˣ) :
      (n_rep r)⁻¹ * upperMat K a d 0 * n_rep r =
        upperMat K a d ((a.1 - d.1) * (if r = 0 then 0 else ϖ ^ (-(r : ℤ)))) :=
    diag_n_rep_inv_conj v₀ r a d
  change localGL2SplitOrbitalFn v₀ f γ₀ = 0
  rw [diag_coset_tsum_eq v₀ hdeg θ hne]
  change (∑' r : ℕ, (if r = 0 then (1 : ℂ) else ((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ (r - 1)) *
    f ((n_rep r)⁻¹ * γ₀ * n_rep r)) = 0
  by_cases hu_int : Valued.v u₁.1 = 1 ∧ Valued.v u₂.1 = 1
  · have h_n_mem (r : ℕ) : (n_rep r)⁻¹ * γ₀ * n_rep r ∈ New.localIntGL (Fin 2) v₀ ↔
        Valued.v ((u₁.1 - u₂.1) * (if r = 0 then 0 else ϖ ^ (-(r : ℤ)))) ≤ 1 := by
      rw [hn_inv_conj, New.mem_intGL]
      have hu1_inv : Valued.v u₁.inv = 1 := by
        have h1 : Valued.v u₁.1 * Valued.v u₁.inv = 1 := by rw [← map_mul, u₁.val_inv, map_one]
        rw [hu_int.1, one_mul] at h1; exact h1
      have hu2_inv : Valued.v u₂.inv = 1 := by
        have h1 : Valued.v u₂.1 * Valued.v u₂.inv = 1 := by rw [← map_mul, u₂.val_inv, map_one]
        rw [hu_int.2, one_mul] at h1; exact h1
      constructor
      · rintro ⟨h1, _⟩; exact h1 0 1
      · intro hdiff
        constructor
        · intro i j; fin_cases i <;> fin_cases j
          · exact New.mem_LocInt.mpr hu_int.1.le
          · exact New.mem_LocInt.mpr hdiff
          · simp [upperMat]
          · exact New.mem_LocInt.mpr hu_int.2.le
        · intro i j; fin_cases i <;> fin_cases j
          · exact New.mem_LocInt.mpr hu1_inv.le
          · refine New.mem_LocInt.mpr ?_
            change Valued.v (-(u₁.inv * ((u₁.1 - u₂.1) * if r = 0 then 0 else ϖ ^ (-(r : ℤ))) * u₂.inv)) ≤ 1
            rw [Valuation.map_neg, map_mul, map_mul]
            exact (mul_le_mul' (mul_le_mul' hu1_inv.le hdiff) hu2_inv.le).trans_eq (by simp)
          · simp [upperMat]
          · exact New.mem_LocInt.mpr hu2_inv.le
    have hdiff_ne : u₁.1 - u₂.1 ≠ 0 := sub_ne_zero.mpr (fun heq => hne (Units.ext heq))
    have hdiff_le1 : Valued.v (u₁.1 - u₂.1) ≤ 1 :=
      (Valuation.map_sub _ _ _).trans (max_le hu_int.1.le hu_int.2.le)
    let u₁R : Rˣ := Units.mk ⟨u₁.1, New.mem_LocInt.mpr hu_int.1.le⟩
      ⟨u₁.inv, New.mem_LocInt.mpr (by
        have h1 : Valued.v u₁.1 * Valued.v u₁.inv = 1 := by rw [← map_mul, u₁.val_inv, map_one]
        rw [hu_int.1, one_mul] at h1; exact h1.le)⟩
      (Subtype.ext u₁.val_inv) (Subtype.ext u₁.inv_val)
    let u₂R : Rˣ := Units.mk ⟨u₂.1, New.mem_LocInt.mpr hu_int.2.le⟩
      ⟨u₂.inv, New.mem_LocInt.mpr (by
        have h1 : Valued.v u₂.1 * Valued.v u₂.inv = 1 := by rw [← map_mul, u₂.val_inv, map_one]
        rw [hu_int.2, one_mul] at h1; exact h1.le)⟩
      (Subtype.ext u₂.val_inv) (Subtype.ext u₂.inv_val)
    let c₁ : kˣ := Units.map (IsLocalRing.residue R).toMonoidHom u₁R
    let c₂ : kˣ := Units.map (IsLocalRing.residue R).toMonoidHom u₂R
    by_cases hdiff_eq1 : Valued.v (u₁.1 - u₂.1) = 1
    · have hsum0 (r : ℕ) :
          (if r = 0 then (1 : ℂ) else ((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ (r - 1)) *
            f ((n_rep r)⁻¹ * γ₀ * n_rep r) = 0 := by
        by_cases hr : r = 0
        · subst hr
          have hM_eq : (n_rep 0)⁻¹ * γ₀ * n_rep 0 =
              Matrix.GeneralLinearGroup.map (algebraMap R K) (upperMatRing R u₁R u₂R 0) := by
            rw [hn_inv_conj]
            apply Units.ext; ext i j
            fin_cases i <;> fin_cases j <;> simp [upperMatRing, upperMat, u₁R, u₂R] <;> rfl
          dsimp only [f, R, K]
          rw [hM_eq, localGL2Depth0TestFn_eval_int]
          have hred_eq : Matrix.GeneralLinearGroup.map (IsLocalRing.residue R) (upperMatRing R u₁R u₂R 0) =
              upperMat k c₁ c₂ 0 := by
            apply Units.ext; ext i j
            fin_cases i <;> fin_cases j <;> simp [upperMatRing, upperMat, c₁, c₂]
          have hc_ne : c₁ ≠ c₂ := by
            intro hc
            have h0 : (IsLocalRing.residue R) ⟨u₁.1 - u₂.1, New.mem_LocInt.mpr hdiff_le1⟩ = 0 := by
              have hc' := congrArg Units.val hc
              change IsLocalRing.residue R u₁R.1 = IsLocalRing.residue R u₂R.1 at hc'
              rw [show (⟨u₁.1 - u₂.1, New.mem_LocInt.mpr hdiff_le1⟩ : R) = u₁R.1 - u₂R.1 by
                exact Subtype.ext rfl, map_sub, hc', sub_self]
            rw [locInt_residue_eq_zero_iff] at h0
            exact (ne_of_lt h0) hdiff_eq1
          rw [hred_eq, depth0CuspidalChar_split_eq v₀ θ hc_ne, map_zero, mul_zero]
        · have hnot : (n_rep r)⁻¹ * γ₀ * n_rep r ∉ New.localIntGL (Fin 2) v₀ := by
            rw [h_n_mem, ite_eq_right_iff.mpr (fun h => absurd h hr), map_mul, map_zpow₀, hϖ_val,
              hdiff_eq1, one_mul, withZero_exp_zpow, show -(r : ℤ) * -1 = (r : ℤ) from by ring]
            exact not_le_of_gt (WithZero.exp_lt_exp.mpr (by omega))
          have h0 : f ((n_rep r)⁻¹ * γ₀ * n_rep r) = 0 := by
            by_contra hnz; exact hnot (localGL2Depth0TestFn_supp v₀ θ _ hnz)
          rw [h0, mul_zero]
      simp_rw [hsum0, tsum_zero]
    · have hdiff_lt : Valued.v (u₁.1 - u₂.1) < 1 := lt_of_le_of_ne hdiff_le1 hdiff_eq1
      obtain ⟨t, ht⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hdiff_ne)
      have ht_neg : Multiplicative.toAdd t < 0 := by
        rw [← ht] at hdiff_lt
        change WithZero.exp (Multiplicative.toAdd t) < WithZero.exp 0 at hdiff_lt
        rwa [WithZero.exp_lt_exp] at hdiff_lt
      let k₀ : ℕ := (-Multiplicative.toAdd t).toNat
      have hk₀_eq : (k₀ : ℤ) = -Multiplicative.toAdd t := Int.toNat_of_nonneg (by omega)
      have hk₀_pos : 0 < k₀ := by omega
      have hc12 : c₁ = c₂ := by
        apply Units.ext
        change IsLocalRing.residue R u₁R.1 = IsLocalRing.residue R u₂R.1
        rw [← sub_eq_zero, ← map_sub]
        rw [locInt_residue_eq_zero_iff]
        exact hdiff_lt
      have htsum_eq :
          (∑' r : ℕ, (if r = 0 then (1 : ℂ) else ((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ (r - 1)) *
            f ((n_rep r)⁻¹ * γ₀ * n_rep r)) =
          ∑ r ∈ Finset.range (k₀ + 1),
            (if r = 0 then (1 : ℂ) else ((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ (r - 1)) *
              f ((n_rep r)⁻¹ * γ₀ * n_rep r) := by
        refine tsum_eq_sum fun r hr => ?_
        rw [Finset.mem_range, not_lt] at hr
        have hnot : (n_rep r)⁻¹ * γ₀ * n_rep r ∉ New.localIntGL (Fin 2) v₀ := by
          rw [h_n_mem, ite_eq_right_iff.mpr (fun h => absurd h (by omega)), map_mul, map_zpow₀, hϖ_val, ← ht,
            show (t : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd t) from rfl,
            withZero_exp_zpow, show -(r : ℤ) * -1 = (r : ℤ) from by ring, ← WithZero.exp_add]
          exact not_le_of_gt (WithZero.exp_lt_exp.mpr (by omega))
        have h0 : f ((n_rep r)⁻¹ * γ₀ * n_rep r) = 0 := by
          by_contra hnz; exact hnot (localGL2Depth0TestFn_supp v₀ θ _ hnz)
        rw [h0, mul_zero]
      rw [htsum_eq]
      let α : ℂ := starRingEnd ℂ (θ (Units.map (algebraMap k K₂).toMonoidHom c₁) : ℂ)
      have hc12' : IsLocalRing.residue R u₁R.1 = IsLocalRing.residue R u₂R.1 := congrArg Units.val hc12
      have hterm_val (r : ℕ) (hr : r ∈ Finset.range (k₀ + 1)) :
          (if r = 0 then (1 : ℂ) else ((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ (r - 1)) *
            f ((n_rep r)⁻¹ * γ₀ * n_rep r) =
          if r = 0 then ((v₀.q : ℂ) - 1) * α
          else if r < k₀ then (((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ (r - 1)) * (((v₀.q : ℂ) - 1) * α)
          else -(((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ (k₀ - 1)) * α := by
        rw [Finset.mem_range] at hr
        have h_entry_le : Valued.v ((u₁.1 - u₂.1) * (if r = 0 then 0 else ϖ ^ (-(r : ℤ)))) ≤ 1 := by
          by_cases hr0 : r = 0
          · simp [hr0]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hr0), map_mul, map_zpow₀, hϖ_val, ← ht,
              show (t : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd t) from rfl,
              withZero_exp_zpow, show -(r : ℤ) * -1 = (r : ℤ) from by ring, ← WithZero.exp_add]
            exact WithZero.exp_le_exp.mpr (by omega)
        let entryR : R := ⟨(u₁.1 - u₂.1) * (if r = 0 then 0 else ϖ ^ (-(r : ℤ))),
          New.mem_LocInt.mpr h_entry_le⟩
        let Mr : GL (Fin 2) R := upperMatRing R u₁R u₂R entryR
        have hMr_eq : (n_rep r)⁻¹ * γ₀ * n_rep r = Matrix.GeneralLinearGroup.map (algebraMap R K) Mr := by
          rw [hn_inv_conj]
          apply Units.ext; ext i j
          fin_cases i <;> fin_cases j <;> rfl
        dsimp only [f, R, K]
        rw [hMr_eq, localGL2Depth0TestFn_eval_int]
        by_cases hr0 : r = 0
        · subst hr0
          have hred : Matrix.GeneralLinearGroup.map (IsLocalRing.residue R) Mr =
              Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ := by
            apply Units.ext; ext i j
            fin_cases i <;> fin_cases j <;>
              simp [Mr, upperMatRing, c₁, hc12', entryR, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply]
            exact not_isUnit_zero
          simp only [↓reduceIte, one_mul]
          rw [hred, depth0CuspidalChar_scalar_eq, map_mul, map_sub, Complex.conj_natCast, map_one]
        · simp only [hr0, ↓reduceIte]
          by_cases hr_lt : r < k₀
          · simp only [hr_lt, ↓reduceIte]
            have hent_lt : Valued.v (entryR : K) < 1 := by
              change Valued.v ((u₁.1 - u₂.1) * if r = 0 then 0 else ϖ ^ (-(r : ℤ))) < 1
              rw [ite_eq_right_iff.mpr (fun h => absurd h hr0), map_mul, map_zpow₀, hϖ_val, ← ht,
                show (t : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd t) from rfl,
                withZero_exp_zpow, show -(r : ℤ) * -1 = (r : ℤ) from by ring, ← WithZero.exp_add]
              exact WithZero.exp_lt_exp.mpr (by omega)
            have hent_res : IsLocalRing.residue R entryR = 0 :=
              (locInt_residue_eq_zero_iff v₀ entryR).mpr hent_lt
            have hred : Matrix.GeneralLinearGroup.map (IsLocalRing.residue R) Mr =
                Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ := by
              apply Units.ext; ext i j
              fin_cases i <;> fin_cases j <;>
                simp [Mr, upperMatRing, c₁, hc12', hent_res, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply]
            rw [hred, depth0CuspidalChar_scalar_eq, map_mul, map_sub, Complex.conj_natCast, map_one]
          · have hr_eq : r = k₀ := by omega
            subst hr_eq
            simp only [lt_irrefl, ↓reduceIte]
            have hk₀_ne : k₀ ≠ 0 := hk₀_pos.ne'
            have hent_val : Valued.v (entryR : K) = 1 := by
              change Valued.v ((u₁.1 - u₂.1) * if k₀ = 0 then 0 else ϖ ^ (-(k₀ : ℤ))) = 1
              rw [ite_eq_right_iff.mpr (fun h => absurd h hk₀_ne), map_mul, map_zpow₀, hϖ_val, ← ht,
                show (t : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd t) from rfl,
                withZero_exp_zpow, show -(k₀ : ℤ) * -1 = (k₀ : ℤ) from by ring, ← WithZero.exp_add, hk₀_eq]
              simp
            have hent_res : IsLocalRing.residue R entryR ≠ 0 := fun h0 => by
              rw [locInt_residue_eq_zero_iff] at h0
              exact (ne_of_lt h0) hent_val
            have hred : Matrix.GeneralLinearGroup.map (IsLocalRing.residue R) Mr =
                Matrix.GeneralLinearGroup.map (RingHom.id k)
                  (upperMat k c₁ c₁ (IsLocalRing.residue R entryR)) := by
              apply Units.ext; ext i j
              fin_cases i <;> fin_cases j <;>
                simp [Mr, upperMatRing, c₁, hc12', upperMat]
            rw [hred, depth0CuspidalChar_parab_eq v₀ θ c₁ _ hent_res, map_neg]
            ring
      rw [Finset.sum_congr rfl hterm_val]
      have hgeom : ∑ x ∈ Finset.range (k₀ - 1),
          (((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ x) * (((v₀.q : ℂ) - 1) * α) =
          ((v₀.q : ℂ) - 1) * ((v₀.q : ℂ) ^ (k₀ - 1) - 1) * α := by
        have h1 : ∀ x ∈ Finset.range (k₀ - 1),
            (((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ x) * (((v₀.q : ℂ) - 1) * α) =
            ((v₀.q : ℂ) - 1) * α * ((v₀.q : ℂ) ^ (x + 1) - (v₀.q : ℂ) ^ x) := fun x _ => by
          rw [pow_succ']; ring
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_range_sub (fun x => (v₀.q : ℂ) ^ x)]
        simp only [pow_zero]; ring
      have hsplit : ∑ r ∈ Finset.range (k₀ + 1),
          (if r = 0 then ((v₀.q : ℂ) - 1) * α
           else if r < k₀ then (((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ (r - 1)) * (((v₀.q : ℂ) - 1) * α)
           else -(((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ (k₀ - 1)) * α) =
          ((v₀.q : ℂ) - 1) * α +
            (∑ r ∈ Finset.range (k₀ - 1),
              (((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ r) * (((v₀.q : ℂ) - 1) * α)) +
            (-(((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ (k₀ - 1)) * α) := by
        rw [Finset.sum_range_succ, ite_eq_right_iff.mpr (fun h => by omega),
          ite_eq_right_iff.mpr (fun h => absurd h (lt_irrefl _))]
        congr 1
        rw [show k₀ = (k₀ - 1) + 1 by omega, Finset.sum_range_succ', ite_eq_left_iff.mpr (fun h => absurd rfl h), add_comm]
        congr 1
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_range] at hr
        simp [show r + 1 < k₀ - 1 + 1 by omega]
      calc (∑ r ∈ Finset.range (k₀ + 1),
              (if r = 0 then ((v₀.q : ℂ) - 1) * α
               else if r < k₀ then (((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ (r - 1)) * (((v₀.q : ℂ) - 1) * α)
               else -(((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ (k₀ - 1)) * α))
          = ((v₀.q : ℂ) - 1) * α +
              (∑ r ∈ Finset.range (k₀ - 1),
                (((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ r) * (((v₀.q : ℂ) - 1) * α)) +
              (-(((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ (k₀ - 1)) * α) := hsplit
        _ = ((v₀.q : ℂ) - 1) * α + ((v₀.q : ℂ) - 1) * ((v₀.q : ℂ) ^ (k₀ - 1) - 1) * α +
              (-(((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ (k₀ - 1)) * α) := by
            rw [hgeom]
        _ = 0 := by ring
  · have hsum0 (r : ℕ) :
        (if r = 0 then (1 : ℂ) else ((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ (r - 1)) *
          f ((n_rep r)⁻¹ * γ₀ * n_rep r) = 0 := by
      have hnot : (n_rep r)⁻¹ * γ₀ * n_rep r ∉ New.localIntGL (Fin 2) v₀ := by
        rw [hn_inv_conj, New.mem_intGL]
        rintro ⟨h1, h2⟩
        apply hu_int
        have h00_le : Valued.v u₁.1 ≤ 1 := by
          simpa [New.mem_LocInt, upperMat] using h1 0 0
        have h00_inv : Valued.v u₁.inv ≤ 1 := by
          simpa [New.mem_LocInt, upperMat] using h2 0 0
        have h11_le : Valued.v u₂.1 ≤ 1 := by
          simpa [New.mem_LocInt, upperMat] using h1 1 1
        have h11_inv : Valued.v u₂.inv ≤ 1 := by
          simpa [New.mem_LocInt, upperMat] using h2 1 1
        have h1_mul : Valued.v u₁.1 * Valued.v u₁.inv = 1 := by rw [← map_mul, u₁.val_inv, map_one]
        have h2_mul : Valued.v u₂.1 * Valued.v u₂.inv = 1 := by rw [← map_mul, u₂.val_inv, map_one]
        refine ⟨le_antisymm h00_le ?_, le_antisymm h11_le ?_⟩
        · calc (1 : WithZero (Multiplicative ℤ)) = Valued.v u₁.1 * Valued.v u₁.inv := h1_mul.symm
            _ ≤ Valued.v u₁.1 * 1 := mul_le_mul_of_nonneg_left h00_inv zero_le
            _ = Valued.v u₁.1 := mul_one _
        · calc (1 : WithZero (Multiplicative ℤ)) = Valued.v u₂.1 * Valued.v u₂.inv := h2_mul.symm
            _ ≤ Valued.v u₂.1 * 1 := mul_le_mul_of_nonneg_left h11_inv zero_le
            _ = Valued.v u₂.1 := mul_one _
      have h0 : f ((n_rep r)⁻¹ * γ₀ * n_rep r) = 0 := by
        by_contra hnz; exact hnot (localGL2Depth0TestFn_supp v₀ θ _ hnz)
      rw [h0, mul_zero]
    simp_rw [hsum0, tsum_zero]

end SplitVanish

end Lib.HilbertGalois.LCO
