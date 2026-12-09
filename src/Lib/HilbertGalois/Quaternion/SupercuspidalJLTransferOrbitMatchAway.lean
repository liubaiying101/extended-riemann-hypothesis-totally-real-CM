module

public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferAway
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchConj
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferConic
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeatOrd
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Away-from-`v₀` conjugacy along `AwayConjIso` for matching elliptic elements

Provides `exists_away_conj_of_matching_trd_nrd`, giving `h₀ : quatAwaySubgroup D_v₀ v₀`
such that `iso.toMulEquiv (t_away) = h₀⁻¹ * t'_away * h₀` simultaneously for every
`t : elemCentralizer δ` and its image `t' = quatCentralizerIso ... t`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma sjl_quat_split_trace_det {K : Type*} [Field K] {a b : K}
    (φ : ℍ[K, a, b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) (x : ℍ[K, a, b]) :
    Matrix.trace (φ x) = quatTrd x ∧ Matrix.det (φ x) = quatNrd x := by
  by_cases hsc : ∃ c : K, φ x = c • (1 : Matrix (Fin 2) (Fin 2) K)
  · obtain ⟨c, hc⟩ := hsc
    have hx : x = algebraMap K ℍ[K, a, b] c := φ.injective <| by
      rw [hc, AlgEquiv.commutes, Matrix.algebraMap_eq_diagonal, Matrix.smul_one_eq_diagonal]; rfl
    rw [hc, hx]; exact ⟨by simp [quatTrd]; ring, by simp [quatNrd, sq]⟩
  · have hq : x * x - quatTrd x • x + quatNrd x • (1 : ℍ[K, a, b]) = 0 := by
      rw [quat_sq_eq]; abel
    have hφq : φ x * φ x - quatTrd x • φ x + quatNrd x • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
      simpa [map_add, map_sub, map_mul, map_smul, map_one, map_zero] using congrArg φ hq
    have hch : φ x * φ x - Matrix.trace (φ x) • φ x + Matrix.det (φ x) • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
      rw [mat_sq_eq]; abel
    have hlin : (quatTrd x - Matrix.trace (φ x)) • φ x =
        (quatNrd x - Matrix.det (φ x)) • (1 : Matrix (Fin 2) (Fin 2) K) := by
      ext i j; have h0 := congrFun (congrFun (hφq.trans hch.symm) i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h0 ⊢
      linear_combination -h0
    by_cases htr : quatTrd x - Matrix.trace (φ x) = 0
    · rw [htr, zero_smul] at hlin
      have h00 := congrFun (congrFun hlin 0) 0; simp at h00
      exact ⟨(sub_eq_zero.mp htr).symm, (sub_eq_zero.mp h00.symm).symm⟩
    · exfalso; refine hsc ⟨(quatNrd x - Matrix.det (φ x)) / (quatTrd x - Matrix.trace (φ x)), ?_⟩
      calc φ x = (quatTrd x - Matrix.trace (φ x))⁻¹ • ((quatTrd x - Matrix.trace (φ x)) • φ x) := by
            rw [smul_smul, inv_mul_cancel₀ htr, one_smul]
        _ = ((quatNrd x - Matrix.det (φ x)) / (quatTrd x - Matrix.trace (φ x))) • 1 := by
            rw [hlin, smul_smul, div_eq_inv_mul]

private lemma sjl_companion_conj_vec {K : Type*} [CommRing K] (A : Matrix (Fin 2) (Fin 2) K) (x y : K) :
    !![x, A 0 0 * x + A 0 1 * y; y, A 1 0 * x + A 1 1 * y] * !![0, -A.det; 1, A.trace] =
      A * !![x, A 0 0 * x + A 0 1 * y; y, A 1 0 * x + A 1 1 * y] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two] <;> ring

private lemma sjl_gl_conj_companion {K : Type*} [Field K] (M : GL (Fin 2) K)
    (hdisc : (Matrix.trace M.val) ^ 2 - 4 * (M.det : K) ≠ 0) :
    ∃ P : GL (Fin 2) K, P.val * !![0, -(M.det : K); 1, Matrix.trace M.val] = M.val * P.val := by
  have hns : ¬ ∃ c : K, M.val = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rintro ⟨c, hc⟩; apply hdisc
    rw [Matrix.GeneralLinearGroup.val_det_apply, hc]; simp; ring
  let A := M.val
  have hmk (x y : K) (hd : (!![x, A 0 0 * x + A 0 1 * y; y, A 1 0 * x + A 1 1 * y]).det ≠ 0) :
      ∃ Q : GL (Fin 2) K, Q.val * !![0, -(M.det : K); 1, Matrix.trace A] = A * Q.val :=
    ⟨Matrix.GeneralLinearGroup.mk'' _ (isUnit_iff_ne_zero.mpr hd), sjl_companion_conj_vec A x y⟩
  by_cases hc : A 1 0 ≠ 0
  · exact hmk 1 0 (by simp [Matrix.det_fin_two, hc])
  · push Not at hc
    by_cases hb : A 0 1 ≠ 0
    · exact hmk 0 1 (by simp [Matrix.det_fin_two, hb])
    · push Not at hb
      have had : A 0 0 ≠ A 1 1 := fun heq ↦ hns ⟨A 0 0, by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A, hb, hc, heq]⟩
      exact hmk 1 1 (by simp [Matrix.det_fin_two, hb, hc, sub_ne_zero.mpr had.symm])

omit [IsTotallyReal F] in
private lemma sjl_gl_locInt_conj_companion (v : New.FinPlace F) (A : GL (Fin 2) (New.LocField v))
    (hA_int : A ∈ New.localIntGL (Fin 2) v)
    (hdisc : Valued.v ((Matrix.trace A.val) ^ 2 - 4 * (A.det : New.LocField v)) = 1) :
    ∃ Q : GL (Fin 2) (New.LocField v), Q ∈ New.localIntGL (Fin 2) v ∧
      Q.val * !![0, -(A.det : New.LocField v); 1, Matrix.trace A.val] = A.val * Q.val := by
  have hAi := (New.mem_intGL.mp hA_int).1
  let a := A.val 0 0; let b := A.val 0 1; let c := A.val 1 0; let d := A.val 1 1
  have hmk (x y : New.LocField v) (hx : x ∈ New.LocInt v) (hy : y ∈ New.LocInt v)
      (hd : Valued.v (!![x, a * x + b * y; y, c * x + d * y]).det = 1) :
      ∃ Q : GL (Fin 2) (New.LocField v), Q ∈ New.localIntGL (Fin 2) v ∧
        Q.val * !![0, -(A.det : New.LocField v); 1, Matrix.trace A.val] = A.val * Q.val := by
    let P : Matrix (Fin 2) (Fin 2) (New.LocField v) := !![x, a * x + b * y; y, c * x + d * y]
    have hP : ∀ i j, P i j ∈ New.LocInt v := fun i j ↦ by
      fin_cases i <;> fin_cases j
      · exact hx
      · exact Subring.add_mem _ (Subring.mul_mem _ (hAi 0 0) hx) (Subring.mul_mem _ (hAi 0 1) hy)
      · exact hy
      · exact Subring.add_mem _ (Subring.mul_mem _ (hAi 1 0) hx) (Subring.mul_mem _ (hAi 1 1) hy)
    have hdetP : P.det ≠ 0 := Valued.v.ne_zero_iff.mp (by rw [hd]; exact one_ne_zero)
    let Q : GL (Fin 2) (New.LocField v) := Matrix.GeneralLinearGroup.mk'' P (isUnit_iff_ne_zero.mpr hdetP)
    have hdi : (P.det)⁻¹ ∈ New.LocInt v := by rw [New.mem_LocInt, map_inv₀, hd, inv_one]
    have hQinv : (↑Q⁻¹ : Matrix (Fin 2) (Fin 2) (New.LocField v)) = (P.det)⁻¹ • Matrix.adjugate P := by
      change P⁻¹ = _; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    refine ⟨Q, New.mem_intGL.mpr ⟨hP, fun i j ↦ ?_⟩, sjl_companion_conj_vec A.val x y⟩
    rw [hQinv]; change (P.det)⁻¹ * Matrix.adjugate P i j ∈ New.LocInt v
    refine Subring.mul_mem _ hdi ?_; rw [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;>
      (first | exact hP 1 1 | exact Subring.neg_mem _ (hP 0 1) | exact Subring.neg_mem _ (hP 1 0) | exact hP 0 0)
  by_cases hcv : Valued.v c = 1
  · refine hmk 1 0 (one_mem _) (zero_mem _) ?_
    rw [Matrix.det_fin_two]
    simpa only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, one_mul, sub_zero] using hcv
  · have hc_lt : Valued.v c < 1 := lt_of_le_of_ne (New.mem_LocInt.mp (hAi 1 0)) hcv
    by_cases hbv : Valued.v b = 1
    · refine hmk 0 1 (zero_mem _) (one_mem _) ?_
      rw [Matrix.det_fin_two]
      simpa only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_one, mul_zero, zero_add, zero_mul, zero_sub, Valuation.map_neg] using hbv
    · have hb_lt : Valued.v b < 1 := lt_of_le_of_ne (New.mem_LocInt.mp (hAi 0 1)) hbv
      have had_v : Valued.v (d - a) = 1 := by
        have hle : Valued.v (d - a) ≤ 1 := New.mem_LocInt.mp (Subring.sub_mem _ (hAi 1 1) (hAi 0 0))
        refine le_antisymm hle (not_lt.mp fun hlt ↦ ?_)
        have h4 : Valued.v (4 : New.LocField v) ≤ 1 := New.mem_LocInt.mp (natCast_mem (New.LocInt v) 4)
        have hsq : Valued.v ((d - a) ^ 2) < 1 := by
          rw [sq, map_mul]
          calc Valued.v (d - a) * Valued.v (d - a) ≤ 1 * Valued.v (d - a) :=
                mul_le_mul_of_nonneg_right hle zero_le
            _ = Valued.v (d - a) := one_mul _
            _ < 1 := hlt
        have hbc : Valued.v (4 * b * c) < 1 := by
          simp only [map_mul]
          calc Valued.v (4 : New.LocField v) * Valued.v b * Valued.v c
              ≤ 1 * Valued.v b * 1 := mul_le_mul (mul_le_mul_of_nonneg_right h4 zero_le)
                (New.mem_LocInt.mp (hAi 1 0)) zero_le (mul_nonneg zero_le zero_le)
            _ = Valued.v b := by rw [one_mul, mul_one]
            _ < 1 := hb_lt
        have heq : (Matrix.trace A.val) ^ 2 - 4 * (A.det : New.LocField v) = (d - a) ^ 2 + 4 * b * c := by
          rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.trace_fin_two, Matrix.det_fin_two]; ring
        rw [heq] at hdisc
        exact hdisc.not_lt ((Valuation.map_add_le_max' _ _ _).trans_lt (max_lt hsq hbc))
      have hcb_lt : Valued.v (c - b) < 1 := by
        rw [sub_eq_add_neg]
        refine (Valuation.map_add_le_max' _ _ _).trans_lt (max_lt hc_lt ?_)
        change Valued.v (-b) < 1; rwa [Valuation.map_neg]
      refine hmk 1 1 (one_mem _) (one_mem _) ?_
      rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show 1 * (c * 1 + d * 1) - (a * 1 + b * 1) * 1 = (d - a) + (c - b) by ring]
      exact (Valuation.map_add_eq_of_lt_left _ (hcb_lt.trans_eq had_v.symm)).trans had_v

/-- Away-from-`v₀` conjugacy along `AwayConjIso`, compatible with `quatCentralizerIso`. -/
theorem exists_away_conj_of_matching_trd_nrd
    (D_inf D_v₀ : QuatAlg F) (hdef : D_inf.IsDefiniteQuat) (v₀ : New.FinPlace F)
    (hsplit_v₀ : ∀ w : New.FinPlace F, w ≠ v₀ → D_v₀.IsSplitAtFinPlace w)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (S : Finset (New.FinPlace F)) (K₀ : Subgroup D_inf.QuatAdelic)
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀)
    {δ : D_inf.Carrierˣ} (hnc : δ ∉ D_inf.centerUnits)
    {δ' : D_v₀.Carrierˣ} (hnc' : δ' ∉ D_v₀.centerUnits)
    (htr : D_inf.trd δ.val = D_v₀.trd δ'.val) (hnrd : D_inf.nrd δ.val = D_v₀.nrd δ'.val) :
    ∃ h₀ : quatAwaySubgroup D_v₀ v₀, ∀ t : elemCentralizer δ,
      iso.toMulEquiv (quatProductEquiv D_inf v₀ (D_inf.diagEmb t.1)).1 =
        h₀⁻¹ * (quatProductEquiv D_v₀ v₀ (D_v₀.diagEmb (quatCentralizerIso hnc hnc' htr hnrd t).1)).1 * h₀ := by
  obtain ⟨iso_d⟩ := exists_awaySplitIso_ramAt_one D_v₀ v₀ hsplit_v₀
  let T : F := D_inf.trd δ.val; let N : F := D_inf.nrd δ.val
  let disc : F := T ^ 2 - 4 * N
  have hdisc0 : disc ≠ 0 := by
    have hpos : 0 < Fintype.card (InfinitePlace F) := by
      rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyReal.nrComplexPlaces_eq_zero,
        add_zero, ← IsTotallyReal.finrank]; exact Module.finrank_pos
    obtain ⟨τ⟩ := Fintype.card_pos_iff.mp hpos
    let x : D_inf.Carrier := ⟨0, δ.val.imI, δ.val.imJ, δ.val.imK⟩
    have hdiff : 4 * realEmb τ N - (realEmb τ T) ^ 2 = 4 * realEmb τ (D_inf.nrd x) := by
      simp [x, T, N, QuatAlg.trd, quatTrd, QuatAlg.nrd, quatNrd, map_ofNat]; ring
    obtain ⟨hnn, hz⟩ := realEmb_nrd_nonneg_of_ram (hdef τ) x
    intro h0
    have hr := congrArg (realEmb τ) h0
    simp only [disc, map_sub, map_pow, map_mul, map_ofNat, map_zero] at hr
    have hx0 := hz (by linarith)
    rcases quat_not_center_im_ne hnc with hi | hj | hk
    · exact hi (congrArg QuaternionAlgebra.imI hx0)
    · exact hj (congrArg QuaternionAlgebra.imJ hx0)
    · exact hk (congrArg QuaternionAlgebra.imK hx0)
  let δ_a : quatAwaySubgroup D_inf v₀ := (quatProductEquiv D_inf v₀ (D_inf.diagEmb δ)).1
  let δ'_a : quatAwaySubgroup D_v₀ v₀ := (quatProductEquiv D_v₀ v₀ (D_v₀.diagEmb δ')).1
  let A₁ : GL (Fin 2) (New.𝔸f F) := (iso_d.toMulEquiv (iso.toMulEquiv δ_a)).1
  let A₂ : GL (Fin 2) (New.𝔸f F) := (iso_d.toMulEquiv δ'_a).1
  have htr_det_A (w : New.FinPlace F) (hw : w ≠ v₀) :
      (Matrix.trace (A₁.map (New.evalAt w)).val = algebraMap F (New.LocField w) T ∧
        ((A₁.map (New.evalAt w)).det : New.LocField w) = algebraMap F (New.LocField w) N) ∧
      (Matrix.trace (A₂.map (New.evalAt w)).val = algebraMap F (New.LocField w) T ∧
        ((A₂.map (New.evalAt w)).det : New.LocField w) = algebraMap F (New.LocField w) N) := by
    have hA1 : A₁.map (New.evalAt w) =
        Units.map (iso_d.localSplit w hw).toMonoidHom (D_v₀.evalAt w (iso.toMulEquiv δ_a).1) :=
      iso_d.map_evalAt w hw _
    have hA2 : A₂.map (New.evalAt w) =
        Units.map (iso_d.localSplit w hw).toMonoidHom (D_v₀.evalAt w δ'_a.1) :=
      iso_d.map_evalAt w hw _
    have htd1 := sjl_quat_split_trace_det (iso_d.localSplit w hw) (D_v₀.evalAt w (iso.toMulEquiv δ_a).1).1
    have htd2 := sjl_quat_split_trace_det (iso_d.localSplit w hw) (D_v₀.evalAt w δ'_a.1).1
    have htd1' := sjl_quat_split_trace_det (φ_indef w hw) (D_v₀.evalAt w (iso.toMulEquiv δ_a).1).1
    have htd_inf := sjl_quat_split_trace_det (φ_inf w) (D_inf.evalAt w δ_a.1).1
    have heval_a {D : QuatAlg F} (x : D.Carrierˣ) :
        (D.evalAt w (quatProductEquiv D v₀ (D.diagEmb x)).1.1).1 = quatMap (algebraMap F (New.LocField w)) x.1 := by
      have h1 : D.evalAt w (quatProductEquiv D v₀ (D.diagEmb x)).1.1 = D.evalAt w (D.diagEmb x) := by
        change D.evalAt w (D.diagEmb x * (D.singleQuatUnit v₀ _)⁻¹) = _
        rw [map_mul, map_inv, evalAt_singleQuatUnit_ne'' D hw, inv_one, mul_one]
      rw [h1, evalAt_diagEmb_sjl]
    have hδa_w : (D_inf.evalAt w δ_a.1).1 = quatMap (algebraMap F (New.LocField w)) δ.1 := heval_a δ
    have hδ'a_w : (D_v₀.evalAt w δ'_a.1).1 = quatMap (algebraMap F (New.LocField w)) δ'.1 := heval_a δ'
    have htr_map {D : QuatAlg F} (x : D.Carrier) :
        quatTrd (quatMap (algebraMap F (New.LocField w)) x) = algebraMap F (New.LocField w) (D.trd x) := by
      change 2 * algebraMap F (New.LocField w) x.re = algebraMap F (New.LocField w) (2 * x.re); rw [map_mul, map_ofNat]
    have hnrd_map {D : QuatAlg F} (x : D.Carrier) :
        quatNrd (quatMap (algebraMap F (New.LocField w)) x) = algebraMap F (New.LocField w) (D.nrd x) := by
      have hstar : star (quatMap (algebraMap F (New.LocField w)) x) = quatMap (algebraMap F (New.LocField w)) (star x) := by
        refine QuaternionAlgebra.ext ?_ (map_neg _ _).symm (map_neg _ _).symm (map_neg _ _).symm
        change algebraMap F (New.LocField w) x.re + 0 * algebraMap F (New.LocField w) x.imI =
          algebraMap F (New.LocField w) (x.re + 0 * x.imI); rw [zero_mul, add_zero, zero_mul, add_zero]
      change (quatMap (algebraMap F (New.LocField w)) x * star (quatMap (algebraMap F (New.LocField w)) x)).re = _
      rw [hstar, ← map_mul]; rfl
    have hiso_td : quatTrd (D_v₀.evalAt w (iso.toMulEquiv δ_a).1).1 = algebraMap F (New.LocField w) T ∧
        quatNrd (D_v₀.evalAt w (iso.toMulEquiv δ_a).1).1 = algebraMap F (New.LocField w) N := by
      rw [← htd1'.1, ← htd1'.2]
      by_cases hwS : w ∈ S
      · have hm := congrArg Units.val (iso.map_evalAt_mem w hwS hw δ_a)
        change φ_indef w hw (D_v₀.evalAt w (iso.toMulEquiv δ_a).1).1 =
          (iso.conjMat w hwS hw).inv * φ_inf w (D_inf.evalAt w δ_a.1).1 * (iso.conjMat w hwS hw).val at hm
        rw [hm, Matrix.trace_mul_comm ((iso.conjMat w hwS hw).inv * _), ← mul_assoc,
          (iso.conjMat w hwS hw).val_inv, one_mul, htd_inf.1,
          Matrix.det_mul, Matrix.det_mul, mul_comm ((iso.conjMat w hwS hw).inv.det), mul_assoc,
          ← Matrix.det_mul, (iso.conjMat w hwS hw).inv_val, Matrix.det_one, mul_one, htd_inf.2, hδa_w]
        exact ⟨htr_map δ.1, hnrd_map δ.1⟩
      · have hm := congrArg Units.val (iso.map_evalAt_notMem w hw hwS δ_a)
        change φ_indef w hw (D_v₀.evalAt w (iso.toMulEquiv δ_a).1).1 = φ_inf w (D_inf.evalAt w δ_a.1).1 at hm
        rw [hm, htd_inf.1, htd_inf.2, hδa_w]
        exact ⟨htr_map δ.1, hnrd_map δ.1⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [hA1]; change Matrix.trace (iso_d.localSplit w hw _) = _; rw [htd1.1, hiso_td.1]
    · rw [Matrix.GeneralLinearGroup.val_det_apply, hA1]; change Matrix.det (iso_d.localSplit w hw _) = _
      rw [htd1.2, hiso_td.2]
    · rw [hA2]; change Matrix.trace (iso_d.localSplit w hw _) = _; rw [htd2.1, hδ'a_w, htr_map, ← htr]
    · rw [Matrix.GeneralLinearGroup.val_det_apply, hA2]; change Matrix.det (iso_d.localSplit w hw _) = _
      rw [htd2.2, hδ'a_w, hnrd_map, ← hnrd]
  have hunit_ev : ∀ᶠ w : New.FinPlace F in Filter.cofinite, Valued.v (algebraMap F (New.LocField w) disc) = 1 := by
    filter_upwards [eventually_valued_coe_units_apply_eq_one (unitEmbedding (𝓞 F) F (Units.mk0 disc hdisc0))] with w hw
    rwa [← show ((unitEmbedding (𝓞 F) F (Units.mk0 disc hdisc0) : 𝔸ᶠ[𝓞 F, F]) w) =
      algebraMap F (New.LocField w) disc from FiniteAdeleRing.algebraMap_apply (𝓞 F) F disc w]
  have hmat_int (M : GL (Fin 2) (New.𝔸f F)) :
      ∀ᶠ w : New.FinPlace F in Filter.cofinite, M.map (New.evalAt w) ∈ New.localIntGL (Fin 2) w := by
    have h1 : ∀ᶠ w in Filter.cofinite, ∀ i j : Fin 2, M.val i j w ∈ w.adicCompletionIntegers F :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ (M.val i j).2
    have h2 : ∀ᶠ w in Filter.cofinite, ∀ i j : Fin 2, M.inv i j w ∈ w.adicCompletionIntegers F :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ (M.inv i j).2
    filter_upwards [h1.and h2] with w ⟨hw1, hw2⟩
    exact New.mem_intGL.mpr ⟨fun i j ↦ hw1 i j, fun i j ↦ hw2 i j⟩
  have hloc (w : New.FinPlace F) : ∃ h : GL (Fin 2) (New.LocField w),
      (w = v₀ → h = 1) ∧
      (∀ hw : w ≠ v₀, A₁.map (New.evalAt w) = h⁻¹ * A₂.map (New.evalAt w) * h) ∧
      ((A₁.map (New.evalAt w) ∈ New.localIntGL (Fin 2) w ∧ A₂.map (New.evalAt w) ∈ New.localIntGL (Fin 2) w ∧
        Valued.v (algebraMap F (New.LocField w) disc) = 1) → h ∈ New.localIntGL (Fin 2) w) := by
    by_cases hw : w = v₀
    · exact ⟨1, fun _ ↦ rfl, fun hne ↦ absurd hw hne, fun _ ↦ (New.localIntGL (Fin 2) w).one_mem⟩
    · obtain ⟨⟨ht1, hd1⟩, ⟨ht2, hd2⟩⟩ := htr_det_A w hw
      let C_w : Matrix (Fin 2) (Fin 2) (New.LocField w) :=
        !![0, -(algebraMap F (New.LocField w) N); 1, algebraMap F (New.LocField w) T]
      have hmkQ (Q₁ Q₂ : GL (Fin 2) (New.LocField w))
          (h1 : Q₁.val * C_w = (A₁.map (New.evalAt w)).val * Q₁.val)
          (h2 : Q₂.val * C_w = (A₂.map (New.evalAt w)).val * Q₂.val) :
          A₁.map (New.evalAt w) = (Q₂ * Q₁⁻¹)⁻¹ * A₂.map (New.evalAt w) * (Q₂ * Q₁⁻¹) := Units.ext <| by
        have hC1 : Q₁.inv * (A₁.map (New.evalAt w)).val * Q₁.val = C_w := by
          rw [mul_assoc, ← h1, ← mul_assoc, Q₁.inv_val, one_mul]
        have hC2 : Q₂.inv * (A₂.map (New.evalAt w)).val * Q₂.val = C_w := by
          rw [mul_assoc, ← h2, ← mul_assoc, Q₂.inv_val, one_mul]
        change (A₁.map (New.evalAt w)).val = (Q₁.val * Q₂.inv) * (A₂.map (New.evalAt w)).val * (Q₂.val * Q₁.inv)
        calc (A₁.map (New.evalAt w)).val = Q₁.val * (Q₁.inv * (A₁.map (New.evalAt w)).val * Q₁.val) * Q₁.inv := by
              simp only [← mul_assoc, Q₁.val_inv, one_mul]; rw [mul_assoc, Q₁.val_inv, mul_one]
          _ = Q₁.val * C_w * Q₁.inv := by rw [hC1]
          _ = Q₁.val * (Q₂.inv * (A₂.map (New.evalAt w)).val * Q₂.val) * Q₁.inv := by rw [hC2]
          _ = (Q₁.val * Q₂.inv) * (A₂.map (New.evalAt w)).val * (Q₂.val * Q₁.inv) := by simp only [mul_assoc]
      by_cases hgood : A₁.map (New.evalAt w) ∈ New.localIntGL (Fin 2) w ∧
          A₂.map (New.evalAt w) ∈ New.localIntGL (Fin 2) w ∧
          Valued.v (algebraMap F (New.LocField w) disc) = 1
      · have hdv1 : Valued.v ((Matrix.trace (A₁.map (New.evalAt w)).val) ^ 2 -
            4 * ((A₁.map (New.evalAt w)).det : New.LocField w)) = 1 := by
          rw [ht1, hd1]; simpa only [disc, map_sub, map_pow, map_mul, map_ofNat] using hgood.2.2
        have hdv2 : Valued.v ((Matrix.trace (A₂.map (New.evalAt w)).val) ^ 2 -
            4 * ((A₂.map (New.evalAt w)).det : New.LocField w)) = 1 := by
          rw [ht2, hd2]; simpa only [disc, map_sub, map_pow, map_mul, map_ofNat] using hgood.2.2
        obtain ⟨Q₁, hQ1i, hQ1⟩ := sjl_gl_locInt_conj_companion w _ hgood.1 hdv1
        obtain ⟨Q₂, hQ2i, hQ2⟩ := sjl_gl_locInt_conj_companion w _ hgood.2.1 hdv2
        rw [ht1, hd1] at hQ1; rw [ht2, hd2] at hQ2
        exact ⟨Q₂ * Q₁⁻¹, fun h ↦ absurd h hw, fun _ ↦ hmkQ Q₁ Q₂ hQ1 hQ2,
          fun _ ↦ (New.localIntGL (Fin 2) w).mul_mem hQ2i ((New.localIntGL (Fin 2) w).inv_mem hQ1i)⟩
      · have hdw : (algebraMap F (New.LocField w) T) ^ 2 - 4 * algebraMap F (New.LocField w) N ≠ 0 := by
          intro h0; exact hdisc0 ((algebraMap F (New.LocField w)).injective (by
            simpa only [disc, map_sub, map_pow, map_mul, map_ofNat, map_zero] using h0))
        obtain ⟨Q₁, hQ1⟩ := sjl_gl_conj_companion (A₁.map (New.evalAt w)) (by rw [ht1, hd1]; exact hdw)
        obtain ⟨Q₂, hQ2⟩ := sjl_gl_conj_companion (A₂.map (New.evalAt w)) (by rw [ht2, hd2]; exact hdw)
        rw [ht1, hd1] at hQ1; rw [ht2, hd2] at hQ2
        exact ⟨Q₂ * Q₁⁻¹, fun h ↦ absurd h hw, fun _ ↦ hmkQ Q₁ Q₂ hQ1 hQ2, fun hg ↦ absurd hg hgood⟩
  choose h_w hh_v₀ hh_conj hh_int using hloc
  have hh_cofin : ∀ᶠ w in Filter.cofinite, h_w w ∈ New.localIntGL (Fin 2) w := by
    filter_upwards [(hmat_int A₁).and ((hmat_int A₂).and hunit_ev)] with w ⟨h1, h2, h3⟩
    exact hh_int w ⟨h1, h2, h3⟩
  obtain ⟨H_raw, hH_eval⟩ := gl2OfLocal h_w hh_cofin
  let H_gl : gl2AwaySubgroup v₀ := ⟨H_raw, by change H_raw.map (New.evalAt v₀) = 1; rw [hH_eval v₀, hh_v₀ v₀ rfl]⟩
  obtain ⟨h₀, hδ_conj⟩ : ∃ h₀ : quatAwaySubgroup D_v₀ v₀, iso.toMulEquiv δ_a = h₀⁻¹ * δ'_a * h₀ := by
    refine ⟨iso_d.toMulEquiv.symm H_gl, ?_⟩
    apply iso_d.toMulEquiv.injective; apply Subtype.ext; apply New.GL_ext_evalAt; intro w
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    change A₁.map (New.evalAt w) = (H_raw.map (New.evalAt w))⁻¹ * A₂.map (New.evalAt w) * H_raw.map (New.evalAt w)
    rw [hH_eval w]
    by_cases hw : w = v₀
    · subst w; rw [hh_v₀ v₀ rfl, inv_one, one_mul, mul_one]
      exact (iso_d.toMulEquiv (iso.toMulEquiv δ_a)).2.trans (iso_d.toMulEquiv δ'_a).2.symm
    · exact hh_conj w hw
  refine ⟨h₀, fun t ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := quat_comm_eq_lin_comb D_inf.ha D_inf.hb (quat_not_center_im_ne hnc) (congrArg Units.val t.2)
  have hab' : (quatCentralizerIso hnc hnc' htr hnrd t).1.val = a • 1 + b • δ'.val :=
    quatCentralizerIso_apply_lin hnc hnc' htr hnrd t hab
  have hw_eq (w : New.FinPlace F) :
      D_v₀.evalAt w (iso.toMulEquiv (quatProductEquiv D_inf v₀ (D_inf.diagEmb t.1)).1).1 =
        D_v₀.evalAt w (h₀⁻¹ * (quatProductEquiv D_v₀ v₀ (D_v₀.diagEmb (quatCentralizerIso hnc hnc' htr hnrd t).1)).1 * h₀).1 := by
    by_cases hw : w = v₀
    · subst w
      exact (iso.toMulEquiv _).2.trans
        (h₀⁻¹ * (quatProductEquiv D_v₀ v₀ (D_v₀.diagEmb (quatCentralizerIso hnc hnc' htr hnrd t).1)).1 * h₀).2.symm
    · apply Units.map_injective (f := (φ_indef w hw).toMonoidHom) (φ_indef w hw).injective
      apply Units.ext
      have heval_away {D : QuatAlg F} (x : D.Carrierˣ) :
          (D.evalAt w (quatProductEquiv D v₀ (D.diagEmb x)).1.1).1 =
            quatMap (algebraMap F (New.LocField w)) x.1 := by
        have he : D.evalAt w (quatProductEquiv D v₀ (D.diagEmb x)).1.1 = D.evalAt w (D.diagEmb x) := by
          change D.evalAt w (D.diagEmb x * (D.singleQuatUnit v₀ _)⁻¹) = _
          rw [map_mul, map_inv, evalAt_singleQuatUnit_ne'' D hw, inv_one, mul_one]
        rw [he, evalAt_diagEmb_sjl]
      have hqm_lin {D : QuatAlg F} (x : D.Carrier) :
          quatMap (algebraMap F (New.LocField w)) (a • (1 : D.Carrier) + b • x) =
            algebraMap F (New.LocField w) a • 1 +
            algebraMap F (New.LocField w) b • quatMap (algebraMap F (New.LocField w)) x := by
        refine QuaternionAlgebra.ext
          (by change algebraMap F _ (a * 1 + b * x.re) = _; rw [map_add, map_mul, map_mul, map_one]; rfl)
          (by change algebraMap F _ (a * 0 + b * x.imI) = _; rw [map_add, map_mul, map_mul, map_zero]; rfl)
          (by change algebraMap F _ (a * 0 + b * x.imJ) = _; rw [map_add, map_mul, map_mul, map_zero]; rfl)
          (by change algebraMap F _ (a * 0 + b * x.imK) = _; rw [map_add, map_mul, map_mul, map_zero]; rfl)
      have hlin_inf : φ_inf w (D_inf.evalAt w (quatProductEquiv D_inf v₀ (D_inf.diagEmb t.1)).1).1 =
          algebraMap F (New.LocField w) a • 1 + algebraMap F (New.LocField w) b • φ_inf w (D_inf.evalAt w δ_a.1).1 := by
        rw [heval_away t.1, heval_away δ, hab, hqm_lin, map_add, map_smul, map_smul, map_one]
      have hlin_indef : φ_indef w hw (D_v₀.evalAt w (quatProductEquiv D_v₀ v₀
            (D_v₀.diagEmb (quatCentralizerIso hnc hnc' htr hnrd t).1)).1).1 =
          algebraMap F (New.LocField w) a • 1 + algebraMap F (New.LocField w) b • φ_indef w hw (D_v₀.evalAt w δ'_a.1).1 := by
        rw [heval_away (quatCentralizerIso hnc hnc' htr hnrd t).1, heval_away δ', hab', hqm_lin,
          map_add, map_smul, map_smul, map_one]
      have hconj_δ : φ_indef w hw (D_v₀.evalAt w (iso.toMulEquiv δ_a).1).1 =
          (φ_indef w hw ((D_v₀.evalAt w h₀.1)⁻¹ : (D_v₀.atFinPlace w)ˣ).1) * φ_indef w hw (D_v₀.evalAt w δ'_a.1).1 *
            φ_indef w hw (D_v₀.evalAt w h₀.1).1 := by
        have h1 := congrArg (fun u : quatAwaySubgroup D_v₀ v₀ ↦ φ_indef w hw (D_v₀.evalAt w u.1).1) hδ_conj
        simpa only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, Units.val_mul] using h1
      have hrhs : φ_indef w hw (D_v₀.evalAt w (h₀⁻¹ * (quatProductEquiv D_v₀ v₀
            (D_v₀.diagEmb (quatCentralizerIso hnc hnc' htr hnrd t).1)).1 * h₀).1).1 =
          algebraMap F (New.LocField w) a • 1 +
            algebraMap F (New.LocField w) b • φ_indef w hw (D_v₀.evalAt w (iso.toMulEquiv δ_a).1).1 := by
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv,
          Units.val_mul, Units.val_mul, map_mul, map_mul, hlin_indef,
          mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, ← map_mul, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, map_one, hconj_δ]
      change φ_indef w hw (D_v₀.evalAt w (iso.toMulEquiv _).1).1 =
        φ_indef w hw (D_v₀.evalAt w (h₀⁻¹ * _ * h₀).1).1
      rw [hrhs]
      by_cases hwS : w ∈ S
      · have hm1 := congrArg Units.val (iso.map_evalAt_mem w hwS hw (quatProductEquiv D_inf v₀ (D_inf.diagEmb t.1)).1)
        have hm2 := congrArg Units.val (iso.map_evalAt_mem w hwS hw δ_a)
        change φ_indef w hw (D_v₀.evalAt w (iso.toMulEquiv _).1).1 =
          ((iso.conjMat w hwS hw)⁻¹ : GL (Fin 2) (New.LocField w)).1 * φ_inf w (D_inf.evalAt w _).1 *
            (iso.conjMat w hwS hw).1 at hm1 hm2
        rw [hm1, hm2, hlin_inf, mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      · have hm1 := congrArg Units.val (iso.map_evalAt_notMem w hw hwS (quatProductEquiv D_inf v₀ (D_inf.diagEmb t.1)).1)
        have hm2 := congrArg Units.val (iso.map_evalAt_notMem w hw hwS δ_a)
        change φ_indef w hw (D_v₀.evalAt w (iso.toMulEquiv _).1).1 = φ_inf w (D_inf.evalAt w _).1 at hm1 hm2
        rw [hm1, hm2, hlin_inf]
  exact Subtype.ext <| Units.ext <| QuaternionAlgebra.ext
    (FiniteAdeleRing.ext F fun w ↦ congrArg QuaternionAlgebra.re (congrArg Units.val (hw_eq w)))
    (FiniteAdeleRing.ext F fun w ↦ congrArg QuaternionAlgebra.imI (congrArg Units.val (hw_eq w)))
    (FiniteAdeleRing.ext F fun w ↦ congrArg QuaternionAlgebra.imJ (congrArg Units.val (hw_eq w)))
    (FiniteAdeleRing.ext F fun w ↦ congrArg QuaternionAlgebra.imK (congrArg Units.val (hw_eq w)))

end Lib.HilbertGalois.SJL
