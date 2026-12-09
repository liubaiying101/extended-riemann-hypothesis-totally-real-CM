module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP12
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP04
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentitySplit

noncomputable def diagDoubleCosetEquiv {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) (ϖ : (New.LocField u)ˣ) (hϖ : Valued.v ϖ.1 = WithZero.exp (-1)) :
    (New.LocField u ⧸ (New.LocInt u).toAddSubgroup) ≃
      DoubleCoset.Quotient (diagLattice ϖ : Set _) (New.localIntGL (Fin 2) u : Set (GL (Fin 2) (New.LocField u))) :=
  Equiv.ofBijective
    (fun q ↦ DoubleCoset.mk (diagLattice ϖ) (New.localIntGL (Fin 2) u) (uMat q.out))
    ⟨fun q₁ q₂ h ↦ by
      obtain ⟨l, hl, k, hk, heq⟩ := DoubleCoset.eq.mp h
      obtain ⟨a, b, rfl⟩ := hl
      have hk_eq : k = (uMat q₁.out)⁻¹ * diagGL2 (ϖ ^ (-a)) (ϖ ^ (-b)) * uMat q₂.out := by
        have hinv : (diagGL2 (ϖ ^ a) (ϖ ^ b))⁻¹ = diagGL2 (ϖ ^ (-a)) (ϖ ^ (-b)) := by
          rw [diagGL2_inv, zpow_neg, zpow_neg]
        calc k = (uMat q₁.out)⁻¹ * (diagGL2 (ϖ ^ a) (ϖ ^ b))⁻¹ *
              (diagGL2 (ϖ ^ a) (ϖ ^ b) * uMat q₁.out * k) := by group
          _ = (uMat q₁.out)⁻¹ * diagGL2 (ϖ ^ (-a)) (ϖ ^ (-b)) * uMat q₂.out := by
              rw [← heq, hinv]
      have hk_val : k.1 = !![(ϖ ^ (-a) : New.LocField u),
            (ϖ ^ (-a) : New.LocField u) * q₂.out - (ϖ ^ (-b) : New.LocField u) * q₁.out;
            0, (ϖ ^ (-b) : New.LocField u)] := by
        rw [hk_eq]
        simpa [Units.val_zpow_eq_zpow_val] using uMat_inv_diag_mul (ϖ ^ (-a)) (ϖ ^ (-b)) q₁.out q₂.out
      rw [mem_intGL_iff_det_fin2] at hk
      have h00 : Valued.v (k 0 0) ≤ 1 := hk.1 0 0
      have h11 : Valued.v (k 1 1) ≤ 1 := hk.1 1 1
      have hdet : Valued.v k.1.det = 1 := hk.2
      have h01 : Valued.v (k 0 1) ≤ 1 := hk.1 0 1
      have h00_v : Valued.v (k 0 0) = WithZero.exp a := by
        rw [hk_val]; simp [map_zpow₀, hϖ, ← WithZero.exp_zsmul]
      have h11_v : Valued.v (k 1 1) = WithZero.exp b := by
        rw [hk_val]; simp [map_zpow₀, hϖ, ← WithZero.exp_zsmul]
      have hdet_v : Valued.v k.1.det = WithZero.exp (a + b) := by
        rw [hk_val]; simp [Matrix.det_fin_two, map_mul, map_zpow₀, hϖ,
          ← WithZero.exp_zsmul, ← WithZero.exp_add]
      rw [h00_v, ← WithZero.exp_zero, WithZero.exp_le_exp] at h00
      rw [h11_v, ← WithZero.exp_zero, WithZero.exp_le_exp] at h11
      rw [hdet_v, ← WithZero.exp_zero, WithZero.exp_inj] at hdet
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      have h01_eq : k 0 1 = q₂.out - q₁.out := by
        rw [hk_val, ha0, hb0]; simp
      rw [h01_eq] at h01
      have hsub : -q₁.out + q₂.out ∈ New.LocInt u := by
        change Valued.v (-q₁.out + q₂.out) ≤ 1
        rwa [show -q₁.out + q₂.out = q₂.out - q₁.out by ring]
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact (QuotientAddGroup.eq).mpr hsub,
    fun x ↦ by
      let g := x.out
      have hk1_ex : ∃ k₁ ∈ New.localIntGL (Fin 2) u, (g * k₁) 1 0 = 0 := by
        by_cases h10 : g 1 0 = 0
        · exact ⟨1, (New.localIntGL (Fin 2) u).one_mem, by simpa using h10⟩
        · by_cases hle : Valued.v (g 1 0) ≤ Valued.v (g 1 1)
          · have h11_ne : g 1 1 ≠ 0 := fun h0 ↦ by
              rw [h0, map_zero] at hle
              exact h10 (by_contra fun hne ↦ (Valued.v.ne_zero_iff.mpr hne) (le_antisymm hle zero_le))
            let c : New.LocField u := -(g 1 0) / g 1 1
            have hc : Valued.v c ≤ 1 := by
              dsimp only [c]
              rw [neg_div, Valuation.map_neg, map_div₀]
              exact div_le_one_of_le₀ hle zero_le
            let k₁ : GL (Fin 2) (New.LocField u) :=
              Matrix.GeneralLinearGroup.mk'' !![1, 0; c, 1] (by simp [Matrix.det_fin_two])
            refine ⟨k₁, (mem_intGL_iff_det_fin2 u k₁).mpr ⟨fun i j ↦ ?_,
              by simp [k₁, Matrix.det_fin_two]⟩, ?_⟩
            · fin_cases i <;> fin_cases j <;> simp [k₁, hc]
            · change (g.1 * k₁.1) 1 0 = 0
              simp [k₁, c, Matrix.mul_apply, Fin.sum_univ_two]
              rw [neg_div, mul_neg, mul_div_cancel₀ _ h11_ne, add_neg_cancel]
          · have hlt : Valued.v (g 1 1) < Valued.v (g 1 0) := lt_of_not_ge hle
            let c : New.LocField u := -(g 1 1) / g 1 0
            have hc : Valued.v c ≤ 1 := by
              dsimp only [c]
              rw [neg_div, Valuation.map_neg, map_div₀]
              exact div_le_one_of_le₀ (le_of_lt hlt) zero_le
            let k₁ : GL (Fin 2) (New.LocField u) :=
              Matrix.GeneralLinearGroup.mk'' !![0, 1; 1, 0] (by simp [Matrix.det_fin_two]) *
              Matrix.GeneralLinearGroup.mk'' !![1, 0; c, 1] (by simp [Matrix.det_fin_two])
            refine ⟨k₁, (New.localIntGL (Fin 2) u).mul_mem
              ((mem_intGL_iff_det_fin2 u _).mpr ⟨fun i j ↦ ?_, by simp [Matrix.det_fin_two]⟩)
              ((mem_intGL_iff_det_fin2 u _).mpr ⟨fun i j ↦ ?_, by simp [Matrix.det_fin_two]⟩), ?_⟩
            · fin_cases i <;> fin_cases j <;> simp
            · fin_cases i <;> fin_cases j <;> simp [hc]
            · change (g.1 * k₁.1) 1 0 = 0
              simp [k₁, c, Matrix.mul_apply, Fin.sum_univ_two]
              rw [neg_div, mul_neg, mul_div_cancel₀ _ h10, neg_add_cancel]
      obtain ⟨k₁, hk₁, hg10⟩ := hk1_ex
      let g' := g * k₁
      have hg10' : g'.1 1 0 = 0 := hg10
      have hg'00 : g' 0 0 ≠ 0 := fun h0 ↦ g'.det.ne_zero (by
        have h0' : g'.1 0 0 = 0 := h0
        change g'.1.det = 0
        simp [Matrix.det_fin_two, h0', hg10'])
      have hg'11 : g' 1 1 ≠ 0 := fun h0 ↦ g'.det.ne_zero (by
        have h0' : g'.1 1 1 = 0 := h0
        change g'.1.det = 0
        simp [Matrix.det_fin_two, h0', hg10'])
      obtain ⟨ea, hea⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hg'00)
      obtain ⟨eb, heb⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hg'11)
      let a : ℤ := -Multiplicative.toAdd ea
      let b : ℤ := -Multiplicative.toAdd eb
      let u1 : New.LocField u := (ϖ ^ (-a) : New.LocField u) * g' 0 0
      let u2 : New.LocField u := (ϖ ^ (-b) : New.LocField u) * g' 1 1
      have hu1_v : Valued.v u1 = 1 := by
        simp only [u1, map_mul, map_zpow₀, hϖ, ← WithZero.exp_zsmul, smul_eq_mul, ← hea]
        rw [show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
          ← WithZero.exp_add]
        change WithZero.exp (-a * -1 + Multiplicative.toAdd ea) = 1
        simp [a]
      have hu2_v : Valued.v u2 = 1 := by
        simp only [u2, map_mul, map_zpow₀, hϖ, ← WithZero.exp_zsmul, smul_eq_mul, ← heb]
        rw [show (eb : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd eb) from rfl,
          ← WithZero.exp_add]
        change WithZero.exp (-b * -1 + Multiplicative.toAdd eb) = 1
        simp [b]
      have hu1_ne : u1 ≠ 0 := fun h0 ↦ by simp [h0] at hu1_v
      have hu2_ne : u2 ≠ 0 := fun h0 ↦ by simp [h0] at hu2_v
      let k₂ : GL (Fin 2) (New.LocField u) :=
        diagGL2 (Units.mk0 u1⁻¹ (inv_ne_zero hu1_ne)) (Units.mk0 u2⁻¹ (inv_ne_zero hu2_ne))
      have hk₂ : k₂ ∈ New.localIntGL (Fin 2) u := by
        rw [mem_intGL_iff_det_fin2]
        refine ⟨fun i j ↦ ?_, ?_⟩
        · fin_cases i <;> fin_cases j <;> simp [k₂, diagGL2_val, map_inv₀, hu1_v, hu2_v]
        · simp [k₂, diagGL2_val, Matrix.det_diagonal, map_mul, map_inv₀, hu1_v, hu2_v]
      let z : New.LocField u := u2⁻¹ * ((ϖ ^ (-a) : New.LocField u) * g' 0 1)
      let q : New.LocField u ⧸ (New.LocInt u).toAddSubgroup := QuotientAddGroup.mk z
      refine ⟨q, ?_⟩
      change DoubleCoset.mk (diagLattice ϖ) (New.localIntGL (Fin 2) u) (uMat q.out) = x
      rw [← Quotient.out_eq x]
      refine (DoubleCoset.eq.mpr ?_).symm
      have hz_eq : q.out - z ∈ New.LocInt u := by
        have h := QuotientAddGroup.eq.mp (Quotient.out_eq q)
        rw [show q.out - z = -(-q.out + z) by ring]
        exact (New.LocInt u).toAddSubgroup.neg_mem h
      let kz : GL (Fin 2) (New.LocField u) := uMat (q.out - z)
      have hkz : kz ∈ New.localIntGL (Fin 2) u := by
        rw [mem_intGL_iff_det_fin2]
        refine ⟨fun i j ↦ ?_, by simp [kz, uMat_val, Matrix.det_fin_two]⟩
        fin_cases i <;> fin_cases j <;> simp [kz, uMat_val]
        exact hz_eq
      refine ⟨diagGL2 (ϖ ^ (-a)) (ϖ ^ (-b)), ⟨-a, -b, rfl⟩, k₁ * k₂ * kz,
        (New.localIntGL (Fin 2) u).mul_mem ((New.localIntGL (Fin 2) u).mul_mem hk₁ hk₂) hkz, ?_⟩
      apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      have h_prod : diagGL2 (ϖ ^ (-a)) (ϖ ^ (-b)) * (g * k₁) * k₂ = uMat z := by
        apply Units.ext; refine Matrix.ext fun i' j' ↦ ?_
        change ((diagGL2 (ϖ ^ (-a)) (ϖ ^ (-b))).1 * g'.1 * k₂.1) i' j' = (uMat z).1 i' j'
        have hmul (A B : Matrix (Fin 2) (Fin 2) (New.LocField u)) (r c : Fin 2) :
            (A * B) r c = A r 0 * B 0 c + A r 1 * B 1 c := by
          rw [Matrix.mul_apply, Fin.sum_univ_two]
        have ha_inv : ((ϖ ^ (-a) : (New.LocField u)ˣ) : New.LocField u) = (ϖ.1 ^ a)⁻¹ := by
          rw [Units.val_zpow_eq_zpow_val, zpow_neg]
        have hb_inv : ((ϖ ^ (-b) : (New.LocField u)ˣ) : New.LocField u) = (ϖ.1 ^ b)⁻¹ := by
          rw [Units.val_zpow_eq_zpow_val, zpow_neg]
        have hd00 : (diagGL2 (ϖ ^ (-a)) (ϖ ^ (-b))).1 0 0 = (ϖ.1 ^ a)⁻¹ := ha_inv
        have hd01 : (diagGL2 (ϖ ^ (-a)) (ϖ ^ (-b))).1 0 1 = 0 := rfl
        have hd10 : (diagGL2 (ϖ ^ (-a)) (ϖ ^ (-b))).1 1 0 = 0 := rfl
        have hd11 : (diagGL2 (ϖ ^ (-a)) (ϖ ^ (-b))).1 1 1 = (ϖ.1 ^ b)⁻¹ := hb_inv
        have hk00 : k₂.1 0 0 = u1⁻¹ := rfl
        have hk01 : k₂.1 0 1 = 0 := rfl
        have hk10 : k₂.1 1 0 = 0 := rfl
        have hk11 : k₂.1 1 1 = u2⁻¹ := rfl
        have hz00 : (uMat z).1 0 0 = 1 := rfl
        have hz01 : (uMat z).1 0 1 = z := rfl
        have hz10 : (uMat z).1 1 0 = 0 := rfl
        have hz11 : (uMat z).1 1 1 = 1 := rfl
        rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨i'', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨j'', rfl⟩
        · rw [hmul, hmul, hmul, hd00, hd01, hk00, hk10, hz00]
          simp only [mul_zero, zero_mul, add_zero]
          rw [show (ϖ.1 ^ a)⁻¹ * g'.1 0 0 = u1 from by simp [u1, zpow_neg], mul_inv_cancel₀ hu1_ne]
        · obtain rfl := Fin.eq_zero j''; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
          rw [hmul, hmul, hmul, hd00, hd01, hk01, hk11, hz01]
          simp only [mul_zero, zero_mul, add_zero, zero_add]
          change (ϖ.1 ^ a)⁻¹ * g'.1 0 1 * u2⁻¹ = z; simp [z, zpow_neg]; ring
        · obtain rfl := Fin.eq_zero i''; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
          rw [hmul, hmul, hmul, hd10, hd11, hk00, hk10, hz10]
          rw [hg10']; ring
        · obtain rfl := Fin.eq_zero i''; obtain rfl := Fin.eq_zero j''
          rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
          rw [hmul, hmul, hmul, hd10, hd11, hk01, hk11, hz11]
          simp only [mul_zero, zero_mul, zero_add]
          rw [show (ϖ.1 ^ b)⁻¹ * g'.1 1 1 = u2 from by simp [u2, zpow_neg], mul_inv_cancel₀ hu2_ne]
      have h_uMat : uMat z * kz = uMat q.out := by
        apply Units.ext; refine Matrix.ext fun i' j' ↦ ?_
        change ((uMat z).1 * (uMat (q.out - z)).1) i' j' = (uMat q.out).1 i' j'
        fin_cases i' <;> fin_cases j' <;>
          simp [uMat_val, Matrix.mul_apply, Fin.sum_univ_two]
      have h_lhs : (diagGL2 (ϖ ^ (-a)) (ϖ ^ (-b)) * g * (k₁ * k₂ * kz)).1 i j =
          (uMat q.out).1 i j := by
        calc (diagGL2 (ϖ ^ (-a)) (ϖ ^ (-b)) * g * (k₁ * k₂ * kz)).1 i j
            = (diagGL2 (ϖ ^ (-a)) (ϖ ^ (-b)) * (g * k₁) * k₂ * kz).1 i j := by
                simp only [mul_assoc]
          _ = (uMat z * kz).1 i j := by rw [h_prod]
          _ = (uMat q.out).1 i j := by rw [h_uMat]
      exact h_lhs.symm⟩

lemma v_out_le_exp_iff {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (t : ℕ) (x : New.LocField v) (q : New.LocField v ⧸ (New.LocInt v).toAddSubgroup)
    (hq : (x : New.LocField v ⧸ (New.LocInt v).toAddSubgroup) = q) :
    Valued.v q.out ≤ WithZero.exp (t : ℤ) ↔ Valued.v x ≤ WithZero.exp (t : ℤ) := by
  have hsub : q.out - x ∈ New.LocInt v := by
    have h := QuotientAddGroup.eq.mp (hq.trans (Quotient.out_eq q).symm)
    change -x + q.out ∈ New.LocInt v at h
    rwa [show -x + q.out = q.out - x by ring] at h
  have hle1 : Valued.v (q.out - x) ≤ WithZero.exp (t : ℤ) :=
    le_trans hsub (WithZero.exp_le_exp.mpr (by omega))
  constructor
  · intro h
    have heq : x = q.out - (q.out - x) := by ring
    rw [heq]; exact Valued.v.map_sub_le h hle1
  · intro h
    have heq : q.out = x + (q.out - x) := by ring
    rw [heq]; exact Valued.v.map_add_le h hle1

lemma card_ball_quotient_LocInt {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) (t : ℕ) :
    let S : Set (New.LocField v ⧸ (New.LocInt v).toAddSubgroup) :=
      {q | Valued.v q.out ≤ WithZero.exp (t : ℤ)}
    S.Finite ∧ Nat.card S = v.q ^ t := by
  classical
  induction t with
  | zero =>
    change Set.Finite {q : New.LocField v ⧸ (New.LocInt v).toAddSubgroup | Valued.v q.out ≤ WithZero.exp (0 : ℤ)} ∧
      Nat.card {q : New.LocField v ⧸ (New.LocInt v).toAddSubgroup | Valued.v q.out ≤ WithZero.exp (0 : ℤ)} = v.q ^ 0
    have h_eq : {q : New.LocField v ⧸ (New.LocInt v).toAddSubgroup | Valued.v q.out ≤ WithZero.exp (0 : ℤ)} = {0} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, WithZero.exp_zero]
      constructor
      · intro hq
        rw [← Quotient.out_eq q]
        exact (QuotientAddGroup.eq_zero_iff q.out).mpr hq
      · rintro rfl
        have hmem : (Quotient.out (0 : New.LocField v ⧸ (New.LocInt v).toAddSubgroup)) ∈ New.LocInt v :=
          (QuotientAddGroup.eq_zero_iff _).mp (Quotient.out_eq (0 : New.LocField v ⧸ (New.LocInt v).toAddSubgroup))
        exact hmem
    rw [h_eq]
    refine ⟨Set.finite_singleton 0, ?_⟩
    rw [Nat.card_unique, pow_zero]
  | succ t ih =>
    let S_succ : Set (New.LocField v ⧸ (New.LocInt v).toAddSubgroup) :=
      {q | Valued.v q.out ≤ WithZero.exp ((t + 1 : ℕ) : ℤ)}
    let S_t : Set (New.LocField v ⧸ (New.LocInt v).toAddSubgroup) :=
      {q | Valued.v q.out ≤ WithZero.exp (t : ℤ)}
    let ϖ : New.LocField v := New.uniformizer v
    let r_lift : New.ResField v → New.LocInt v := fun r ↦ (IsLocalRing.residue_surjective r).choose
    have hr_lift (r : New.ResField v) : New.residueOrZero (r_lift r : New.LocField v) = r := by
      rw [New.residueOrZero_coe]
      exact (IsLocalRing.residue_surjective r).choose_spec
    have e_step : S_succ ≃ (New.ResField v × S_t) :=
      { toFun := fun q ↦
          let x := ϖ ^ (t + 1) * q.1.out
          have hx : Valued.v x ≤ 1 := by
            dsimp only [x]
            rw [map_mul, map_pow, New.v_uniformizer, ← WithZero.exp_nsmul, nsmul_eq_mul,
              show ((t + 1 : ℕ) : ℤ) * (-1 : ℤ) = -((t + 1 : ℕ) : ℤ) by ring]
            calc WithZero.exp (-((t + 1 : ℕ) : ℤ)) * Valued.v q.1.out
                ≤ WithZero.exp (-((t + 1 : ℕ) : ℤ)) * WithZero.exp ((t + 1 : ℕ) : ℤ) :=
                  mul_le_mul_of_nonneg_left q.2 zero_le
              _ = 1 := by rw [← WithZero.exp_add]; simp
          let r := New.residueOrZero x
          let y := q.1.out - ϖ⁻¹ ^ (t + 1) * (r_lift r : New.LocField v)
          have hy_lt : Valued.v (ϖ ^ (t + 1) * y) < 1 := by
            rw [show ϖ ^ (t + 1) * y = x - (r_lift r : New.LocField v) from by
              dsimp only [x, y]
              rw [mul_sub, ← mul_assoc, ← mul_pow]
              rw [show ϖ * ϖ⁻¹ = 1 from mul_inv_cancel₀ (New.uniformizer v).ne_zero,
                one_pow, one_mul]]
            refine (New.residueOrZero_eq_zero_iff_lt (Valued.v.map_sub_le hx (r_lift r).2)).mp ?_
            rw [residueOrZero_sub_of_le hx (r_lift r).2, hr_lift r, sub_self]
          have hy_le : Valued.v y ≤ WithZero.exp (t : ℤ) := by
            have hy_exp := v_lt_one_iff_le_exp_neg_one.mp hy_lt
            rw [map_mul, map_pow, New.v_uniformizer, ← WithZero.exp_nsmul, nsmul_eq_mul] at hy_exp
            have hexp : ((t + 1 : ℕ) : ℤ) * (-1 : ℤ) = -((t + 1 : ℕ) : ℤ) := by ring
            rw [hexp] at hy_exp
            calc Valued.v y
                = WithZero.exp ((t + 1 : ℕ) : ℤ) *
                    (WithZero.exp (-((t + 1 : ℕ) : ℤ)) * Valued.v y) := by
                    rw [← mul_assoc, ← WithZero.exp_add]; simp
              _ ≤ WithZero.exp ((t + 1 : ℕ) : ℤ) * WithZero.exp (-1) :=
                  mul_le_mul_of_nonneg_left hy_exp zero_le
              _ = WithZero.exp (t : ℤ) := by rw [← WithZero.exp_add]; congr 1; omega
          ⟨r, ⟨QuotientAddGroup.mk y, (v_out_le_exp_iff v t y _ rfl).mpr hy_le⟩⟩
        invFun := fun ⟨r, p⟩ ↦
          let y := p.1.out + ϖ⁻¹ ^ (t + 1) * (r_lift r : New.LocField v)
          have hy : Valued.v y ≤ WithZero.exp ((t + 1 : ℕ) : ℤ) := by
            dsimp only [y]
            refine Valued.v.map_add_le
              (le_trans p.2 (WithZero.exp_le_exp.mpr (by omega))) ?_
            rw [map_mul, map_pow, map_inv₀, New.v_uniformizer, ← WithZero.exp_neg, neg_neg,
              ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
            calc WithZero.exp ((t + 1 : ℕ) : ℤ) * Valued.v (r_lift r : New.LocField v)
                ≤ WithZero.exp ((t + 1 : ℕ) : ℤ) * 1 :=
                  mul_le_mul_of_nonneg_left (r_lift r).2 zero_le
              _ = WithZero.exp ((t + 1 : ℕ) : ℤ) := mul_one _
          ⟨QuotientAddGroup.mk y, (v_out_le_exp_iff v (t + 1) y _ rfl).mpr hy⟩
        left_inv := fun q ↦ by
          apply Subtype.ext
          dsimp only
          let x_sub := q.1.out - ϖ⁻¹ ^ (t + 1) * (r_lift (New.residueOrZero (ϖ ^ (t + 1) * q.1.out)) : New.LocField v)
          let q_sub : New.LocField v ⧸ (New.LocInt v).toAddSubgroup := QuotientAddGroup.mk x_sub
          have hsub : q_sub.out - x_sub ∈ New.LocInt v := by
            have h := QuotientAddGroup.eq.mp (Quotient.out_eq q_sub).symm
            change -x_sub + q_sub.out ∈ New.LocInt v at h
            rwa [show -x_sub + q_sub.out = q_sub.out - x_sub by ring] at h
          conv_rhs => rw [← Quotient.out_eq q.1]
          apply QuotientAddGroup.eq.mpr
          have hmem_neg : -(q_sub.out +
              ϖ⁻¹ ^ (t + 1) * (r_lift (New.residueOrZero (ϖ ^ (t + 1) * q.1.out)) : New.LocField v)) +
              q.1.out ∈ (New.LocInt v).toAddSubgroup := by
            rw [show -(q_sub.out +
                ϖ⁻¹ ^ (t + 1) * (r_lift (New.residueOrZero (ϖ ^ (t + 1) * q.1.out)) : New.LocField v)) +
                q.1.out = -(q_sub.out - x_sub) by dsimp only [x_sub]; ring]
            exact (New.LocInt v).toAddSubgroup.neg_mem hsub
          exact hmem_neg
        right_inv := fun ⟨r, p⟩ ↦ by
          dsimp only
          let y0 := p.1.out + ϖ⁻¹ ^ (t + 1) * (r_lift r : New.LocField v)
          let q0 : New.LocField v ⧸ (New.LocInt v).toAddSubgroup := QuotientAddGroup.mk y0
          have ho : q0.out - y0 ∈ New.LocInt v := by
            have h := QuotientAddGroup.eq.mp (Quotient.out_eq q0).symm
            change -y0 + q0.out ∈ New.LocInt v at h
            rwa [show -y0 + q0.out = q0.out - y0 by ring] at h
          have hp_lt : Valued.v (ϖ ^ (t + 1) * p.1.out) < 1 := by
            rw [map_mul, map_pow, New.v_uniformizer, ← WithZero.exp_nsmul, nsmul_eq_mul]
            refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left p.2 zero_le) ?_
            rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_lt_exp]
            omega
          have ho_lt : Valued.v (ϖ ^ (t + 1) * (q0.out - y0)) < 1 := by
            rw [map_mul, map_pow, New.v_uniformizer, ← WithZero.exp_nsmul, nsmul_eq_mul]
            refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ho zero_le) ?_
            rw [mul_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]
            omega
          have hr_eq : New.residueOrZero (ϖ ^ (t + 1) * q0.out) = r := by
            have hinv_pow : ϖ ^ (t + 1) * ϖ⁻¹ ^ (t + 1) = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ (New.uniformizer v).ne_zero, one_pow]
            have hdecomp : ϖ ^ (t + 1) * q0.out =
                (r_lift r : New.LocField v) + (ϖ ^ (t + 1) * p.1.out + ϖ ^ (t + 1) * (q0.out - y0)) := by
              dsimp only [y0]
              rw [mul_sub, mul_add, ← mul_assoc, hinv_pow, one_mul]
              ring
            have hrest_le : Valued.v (ϖ ^ (t + 1) * p.1.out + ϖ ^ (t + 1) * (q0.out - y0)) < 1 :=
              (Valuation.map_add_le_max' Valued.v _ _).trans_lt (max_lt hp_lt ho_lt)
            rw [hdecomp, residueOrZero_add_of_le (r_lift r).2 (le_of_lt hrest_le), hr_lift r,
              (New.residueOrZero_eq_zero_iff_lt (le_of_lt hrest_le)).mpr hrest_le, add_zero]
          refine Prod.ext hr_eq (Subtype.ext ?_)
          change QuotientAddGroup.mk (q0.out - ϖ⁻¹ ^ (t + 1) * (r_lift (New.residueOrZero (ϖ ^ (t + 1) * q0.out)) : New.LocField v)) = p.1
          rw [hr_eq, ← Quotient.out_eq p.1]
          apply QuotientAddGroup.eq.mpr
          have heq2 : -(q0.out - ϖ⁻¹ ^ (t + 1) * (r_lift r : New.LocField v)) + p.1.out = -(q0.out - y0) := by
            dsimp only [y0]; ring
          change -(q0.out - ϖ⁻¹ ^ (t + 1) * (r_lift r : New.LocField v)) + p.1.out ∈ (New.LocInt v).toAddSubgroup
          rw [heq2]
          exact (New.LocInt v).toAddSubgroup.neg_mem ho }
    have _ : Finite S_t := ih.1
    have _ : Finite (New.ResField v × S_t) := inferInstance
    have hfin : S_succ.Finite := Finite.of_equiv _ e_step.symm
    refine ⟨hfin, ?_⟩
    rw [Nat.card_congr e_step, Nat.card_prod, New.card_ResField, ih.2, pow_succ']

end CoreIdentitySplit

end Lib.HilbertGalois.QBCI
