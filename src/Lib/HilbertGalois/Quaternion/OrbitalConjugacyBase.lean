module

public import Lib.HilbertGalois.Quaternion.AdelicSplitting
public import Lib.HilbertGalois.Quaternion.GL2EllipticOrbit
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Global `GL₂` conjugacy, finite-adelic conjugacy, and scalar identification along `AdelicSplitIso`

Zero-`sorry` base module split from `OrbitalConjugacy.lean`:
* `gl2_conj_iff_trace_det_eq`: companion-matrix conjugacy criterion for elliptic elements of `GL₂(F)`.
* `exists_adelic_conj_of_matching_trd_nrd`: finite-adelic conjugacy `e(δ) = h₀⁻¹ γ h₀` in `GL₂(𝔸_F^f)`.
* `adelicSplitIso_centerUnitsIn_iff`: `e` identifies `D.centerUnitsIn (D.K1Quat e 𝔫)` with
  `gl2CenterUnitsIn 𝔫`.
-/

@[expose] public section
noncomputable section

open NumberField Lib.HilbertModularForms IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma companion_conj_of_vec {K : Type*} [CommRing K] (A : Matrix (Fin 2) (Fin 2) K)
    (x y : K) :
    !![x, A 0 0 * x + A 0 1 * y; y, A 1 0 * x + A 1 1 * y] * !![0, -A.det; 1, A.trace] =
      A * !![x, A 0 0 * x + A 0 1 * y; y, A 1 0 * x + A 1 1 * y] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two] <;> ring

private lemma gl_conj_companion {K : Type*} [Field K] (M : GL (Fin 2) K)
    (hns : ¬ ∃ c : K, (M : Matrix (Fin 2) (Fin 2) K) = c • (1 : Matrix (Fin 2) (Fin 2) K)) :
    ∃ P : GL (Fin 2) K,
      P.val * !![0, -(M.det : K); 1, Matrix.trace (M : Matrix (Fin 2) (Fin 2) K)] =
        M.val * P.val := by
  let A : Matrix (Fin 2) (Fin 2) K := M.val
  have hmk (x y : K) (hdet : (!![x, A 0 0 * x + A 0 1 * y; y, A 1 0 * x + A 1 1 * y]).det ≠ 0) :
      ∃ Q : GL (Fin 2) K,
        Q.val * !![0, -(M.det : K); 1, Matrix.trace A] = A * Q.val :=
    ⟨Matrix.GeneralLinearGroup.mk'' _ (isUnit_iff_ne_zero.mpr hdet), companion_conj_of_vec A x y⟩
  by_cases hc : A 1 0 ≠ 0
  · exact hmk 1 0 (by simp [Matrix.det_fin_two, hc])
  · push Not at hc
    by_cases hb : A 0 1 ≠ 0
    · exact hmk 0 1 (by simp [Matrix.det_fin_two, hb])
    · push Not at hb
      have had : A 0 0 ≠ A 1 1 := fun heq ↦ hns ⟨A 0 0, by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A, hb, hc, heq]⟩
      exact hmk 1 1 (by simp [Matrix.det_fin_two, hb, hc, sub_ne_zero.mpr had.symm])

private lemma disc_ne_zero_of_isTotallyImaginaryElliptic {γ : GL (Fin 2) F}
    (hγ : IsTotallyImaginaryElliptic γ) :
    (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)) ^ 2 - 4 * (γ.det : F) ≠ 0 := by
  have hpos : 0 < Fintype.card (InfinitePlace F) := by
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero,
      ← NumberField.IsTotallyReal.finrank]
    exact Module.finrank_pos
  obtain ⟨τ⟩ := Fintype.card_pos_iff.mp hpos
  intro h0
  have h1 := congrArg (realEmb τ) h0
  simp only [map_sub, map_pow, map_mul, map_ofNat, map_zero] at h1
  linarith [hγ τ]

private lemma not_scalar_of_disc_ne_zero {K : Type*} [Field K] {M : GL (Fin 2) K}
    (hdisc : (Matrix.trace (M : Matrix (Fin 2) (Fin 2) K)) ^ 2 - 4 * (M.det : K) ≠ 0) :
    ¬ ∃ c : K, (M : Matrix (Fin 2) (Fin 2) K) = c • (1 : Matrix (Fin 2) (Fin 2) K) := by
  rintro ⟨c, hc⟩
  apply hdisc
  have htr : Matrix.trace (M : Matrix (Fin 2) (Fin 2) K) = 2 * c := by rw [hc]; simp; ring
  have hdet : (M.det : K) = c ^ 2 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hc, Matrix.det_fin_two]; simp [sq]
  rw [htr, hdet]; ring

/-- Two totally imaginary elliptic matrices in `GL₂(F)` are `GL₂(F)`-conjugate iff they have the
same trace and determinant. -/
theorem gl2_conj_iff_trace_det_eq {γ₁ γ₂ : GL (Fin 2) F}
    (hγ₁ : IsTotallyImaginaryElliptic γ₁) :
    (∃ g : GL (Fin 2) F, g * γ₁ * g⁻¹ = γ₂) ↔
      Matrix.trace (γ₁ : Matrix (Fin 2) (Fin 2) F) = Matrix.trace (γ₂ : Matrix (Fin 2) (Fin 2) F) ∧
        γ₁.det = γ₂.det := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨?_, by simp [map_mul, map_inv, mul_comm]⟩
    change Matrix.trace γ₁.val = Matrix.trace (g.val * γ₁.val * g.inv)
    rw [Matrix.trace_mul_comm (g.val * γ₁.val) g.inv, ← mul_assoc, g.inv_val, one_mul]
  · rintro ⟨htr, hdet⟩
    have hγ₂ : IsTotallyImaginaryElliptic γ₂ := fun τ ↦ by rw [← htr, ← hdet]; exact hγ₁ τ
    obtain ⟨P₁, hP₁⟩ := gl_conj_companion γ₁
      (not_scalar_of_disc_ne_zero (disc_ne_zero_of_isTotallyImaginaryElliptic hγ₁))
    obtain ⟨P₂, hP₂⟩ := gl_conj_companion γ₂
      (not_scalar_of_disc_ne_zero (disc_ne_zero_of_isTotallyImaginaryElliptic hγ₂))
    refine ⟨P₂ * P₁⁻¹, Units.ext ?_⟩
    have hC₁ : P₁.inv * γ₁.val * P₁.val = !![0, -(γ₁.det : F); 1, Matrix.trace (γ₁ : Matrix (Fin 2) (Fin 2) F)] := by
      rw [mul_assoc, ← hP₁, ← mul_assoc, P₁.inv_val, one_mul]
    have hC₂ : P₂.inv * γ₂.val * P₂.val = !![0, -(γ₂.det : F); 1, Matrix.trace (γ₂ : Matrix (Fin 2) (Fin 2) F)] := by
      rw [mul_assoc, ← hP₂, ← mul_assoc, P₂.inv_val, one_mul]
    have hC : P₁.inv * γ₁.val * P₁.val = P₂.inv * γ₂.val * P₂.val := by rw [hC₁, hC₂, htr, hdet]
    change P₂.val * P₁.inv * γ₁.val * (P₁.val * P₂.inv) = γ₂.val
    calc P₂.val * P₁.inv * γ₁.val * (P₁.val * P₂.inv) = P₂.val * (P₁.inv * γ₁.val * P₁.val) * P₂.inv := by simp only [mul_assoc]
      _ = (P₂.val * P₂.inv) * γ₂.val * (P₂.val * P₂.inv) := by rw [hC]; simp only [mul_assoc]
      _ = γ₂.val := by rw [P₂.val_inv, one_mul, mul_one]

private lemma quat_split_trace_det {k : Type*} [Field k] {a b : k}
    (φ : QuaternionAlgebra k a 0 b ≃ₐ[k] Matrix (Fin 2) (Fin 2) k) (x : QuaternionAlgebra k a 0 b) :
    Matrix.trace (φ x) = quatTrd x ∧ Matrix.det (φ x) = quatNrd x := by
  by_cases hsc : ∃ c : k, φ x = c • (1 : Matrix (Fin 2) (Fin 2) k)
  · obtain ⟨c, hc⟩ := hsc
    have hx : x = algebraMap k (QuaternionAlgebra k a 0 b) c := φ.injective <| by
      rw [hc, AlgEquiv.commutes, Matrix.algebraMap_eq_diagonal, Matrix.smul_one_eq_diagonal]; rfl
    rw [hc, hx]; exact ⟨by simp [quatTrd]; ring, by simp [quatNrd, sq]⟩
  · have hq : x ^ 2 - quatTrd x • x + quatNrd x • (1 : QuaternionAlgebra k a 0 b) = 0 := by
      ext <;> simp [sq, quatTrd, quatNrd] <;> ring
    have hφq : (φ x) ^ 2 - quatTrd x • φ x + quatNrd x • (1 : Matrix (Fin 2) (Fin 2) k) = 0 := by
      simpa [map_add, map_sub, map_pow, map_smul, map_one, map_zero] using congrArg φ hq
    have hch : (φ x) ^ 2 - Matrix.trace (φ x) • φ x + Matrix.det (φ x) • (1 : Matrix (Fin 2) (Fin 2) k) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
    have hlin : (quatTrd x - Matrix.trace (φ x)) • φ x =
        (quatNrd x - Matrix.det (φ x)) • (1 : Matrix (Fin 2) (Fin 2) k) := by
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

omit [IsTotallyReal F] in
private lemma gl_locInt_conj_companion (v : New.FinPlace F) (A : GL (Fin 2) (New.LocField v))
    (hA_int : ∀ i j, A.val i j ∈ New.LocInt v)
    (hdisc : Valued.v ((Matrix.trace A.val) ^ 2 - 4 * (A.det : New.LocField v)) = 1) :
    ∃ Q : GL (Fin 2) (New.LocField v),
      (∀ i j, Q.val i j ∈ New.LocInt v) ∧ (∀ i j, Q.inv i j ∈ New.LocInt v) ∧
      Q.val * !![0, -(A.det : New.LocField v); 1, Matrix.trace A.val] = A.val * Q.val := by
  let a := A.val 0 0; let b := A.val 0 1; let c := A.val 1 0; let d := A.val 1 1
  have ha : a ∈ New.LocInt v := hA_int 0 0; have hb : b ∈ New.LocInt v := hA_int 0 1
  have hc : c ∈ New.LocInt v := hA_int 1 0; have hd : d ∈ New.LocInt v := hA_int 1 1
  have hmk (x y : New.LocField v) (hx : x ∈ New.LocInt v) (hy : y ∈ New.LocInt v)
      (hdet : Valued.v (!![x, a * x + b * y; y, c * x + d * y]).det = 1) :
      ∃ Q : GL (Fin 2) (New.LocField v),
        (∀ i j, Q.val i j ∈ New.LocInt v) ∧ (∀ i j, Q.inv i j ∈ New.LocInt v) ∧
        Q.val * !![0, -(A.det : New.LocField v); 1, Matrix.trace A.val] = A.val * Q.val := by
    let P : Matrix (Fin 2) (Fin 2) (New.LocField v) := !![x, a * x + b * y; y, c * x + d * y]
    have hP : ∀ i j, P i j ∈ New.LocInt v := fun i j ↦ by
      fin_cases i <;> fin_cases j
      · exact hx
      · exact Subring.add_mem _ (Subring.mul_mem _ ha hx) (Subring.mul_mem _ hb hy)
      · exact hy
      · exact Subring.add_mem _ (Subring.mul_mem _ hc hx) (Subring.mul_mem _ hd hy)
    have hdet' : Valued.v P.det = 1 := hdet
    have hdetP : P.det ≠ 0 := Valued.v.ne_zero_iff.mp (by rw [hdet']; exact one_ne_zero)
    let P_inv : Matrix (Fin 2) (Fin 2) (New.LocField v) := (P.det)⁻¹ • !![P 1 1, -P 0 1; -P 1 0, P 0 0]
    have hP_mul : P * P_inv = 1 := Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        (simp [P_inv, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hdetP]; rw [Matrix.det_fin_two]; ring)
    have hP_mul' : P_inv * P = 1 := Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        (simp [P_inv, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hdetP]; rw [Matrix.det_fin_two]; ring)
    let Q : GL (Fin 2) (New.LocField v) := ⟨P, P_inv, hP_mul, hP_mul'⟩
    have hdet_inv : (P.det)⁻¹ ∈ New.LocInt v := by rw [New.mem_LocInt, map_inv₀, hdet', inv_one]
    refine ⟨Q, hP, fun i j ↦ ?_, companion_conj_of_vec A.val x y⟩
    dsimp only [Q, P_inv]; rw [Matrix.smul_apply, smul_eq_mul]
    exact Subring.mul_mem _ hdet_inv (by fin_cases i <;> fin_cases j <;> simp [hP])
  by_cases hcv : Valued.v c = 1
  · exact hmk 1 0 (one_mem _) (zero_mem _) (by simp [Matrix.det_fin_two, hcv])
  · have hc_lt : Valued.v c < 1 := lt_of_le_of_ne ((New.mem_LocInt).mp hc) hcv
    by_cases hbv : Valued.v b = 1
    · exact hmk 0 1 (zero_mem _) (one_mem _) (by simp [Matrix.det_fin_two, hbv])
    · have hb_lt : Valued.v b < 1 := lt_of_le_of_ne ((New.mem_LocInt).mp hb) hbv
      have had_v : Valued.v (d - a) = 1 := by
        have hle : Valued.v (d - a) ≤ 1 := (New.mem_LocInt).mp (Subring.sub_mem _ hd ha)
        refine le_antisymm hle (not_lt.mp fun hlt ↦ ?_)
        have h4 : Valued.v (4 : New.LocField v) ≤ 1 := (New.mem_LocInt).mp (natCast_mem (New.LocInt v) 4)
        have hsq : Valued.v ((d - a) ^ 2) < 1 := by
          calc Valued.v ((d - a) ^ 2) = Valued.v (d - a) * Valued.v (d - a) := by rw [sq, map_mul]
            _ ≤ 1 * Valued.v (d - a) := mul_le_mul_of_nonneg_right hle zero_le
            _ < 1 := by simpa using hlt
        have hbc : Valued.v (4 * b * c) < 1 := by
          calc Valued.v (4 * b * c) = Valued.v (4 : New.LocField v) * Valued.v b * Valued.v c := by
                simp [map_mul]
            _ ≤ 1 * Valued.v b * 1 := mul_le_mul (mul_le_mul_of_nonneg_right h4 zero_le)
                ((New.mem_LocInt).mp hc) zero_le (by simp)
            _ < 1 := by simpa using hb_lt
        have hsum : Valued.v ((d - a) ^ 2 + 4 * b * c) < 1 :=
          (Valuation.map_add_le_max' _ _ _).trans_lt (max_lt hsq hbc)
        have heq : (Matrix.trace A.val) ^ 2 - 4 * (A.det : New.LocField v) = (d - a) ^ 2 + 4 * b * c := by
          rw [Matrix.GeneralLinearGroup.val_det_apply]
          simp [a, b, c, d, Matrix.trace_fin_two, Matrix.det_fin_two]; ring
        rw [heq] at hdisc; exact hdisc.not_lt hsum
      have hcb_lt : Valued.v (c - b) < 1 := by
        rw [sub_eq_add_neg]
        exact (Valuation.map_add_le_max' _ _ _).trans_lt (by simpa using max_lt hc_lt hb_lt)
      refine hmk 1 1 (one_mem _) (one_mem _) ?_
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [show 1 * (c * 1 + d * 1) - (a * 1 + b * 1) * 1 = (d - a) + (c - b) by ring]
      exact (Valuation.map_add_eq_of_lt_left _ (hcb_lt.trans_eq had_v.symm)).trans had_v

/-- Matching elliptic elements `(δ, γ)` become conjugate in `GL₂(𝔸_F^f)` along `e : AdelicSplitIso D`. -/
theorem exists_adelic_conj_of_matching_trd_nrd (D : QuatAlg F) (e : AdelicSplitIso D)
    {δ : D.Carrierˣ} {γ : GL (Fin 2) F} (hγ : IsTotallyImaginaryElliptic γ)
    (htr : D.trd δ.val = Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F))
    (hnrd : D.nrd δ.val = (γ.det : F)) :
    ∃ h₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], e.toMulEquiv (D.diagEmb δ) = h₀⁻¹ * diagEmb γ * h₀ := by
  let γ' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := e.toMulEquiv (D.diagEmb δ)
  let disc : F := (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)) ^ 2 - 4 * (γ.det : F)
  have hdisc0 : disc ≠ 0 := disc_ne_zero_of_isTotallyImaginaryElliptic hγ
  obtain ⟨P, hP⟩ := gl_conj_companion γ (not_scalar_of_disc_ne_zero hdisc0)
  have hunit_ev : ∀ᶠ v : New.FinPlace F in Filter.cofinite,
      Valued.v (algebraMap F (New.LocField v) disc) = 1 := by
    filter_upwards [eventually_valued_coe_units_apply_eq_one (unitEmbedding (𝓞 F) F (Units.mk0 disc hdisc0))] with v hv
    have hcoe : ((unitEmbedding (𝓞 F) F (Units.mk0 disc hdisc0) : 𝔸ᶠ[𝓞 F, F]) v) =
        algebraMap F (New.LocField v) disc := FiniteAdeleRing.algebraMap_apply (𝓞 F) F disc v
    rwa [← hcoe]
  have hmat_int (M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
      ∀ᶠ v : New.FinPlace F in Filter.cofinite,
        (∀ i j, (Matrix.GeneralLinearGroup.map (New.evalAt v) M).val i j ∈ New.LocInt v) ∧
        (∀ i j, (Matrix.GeneralLinearGroup.map (New.evalAt v) M).inv i j ∈ New.LocInt v) :=
    (Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
      by filter_upwards [(M.val i j).property] with v hv; exact hv).and
      (Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
        by filter_upwards [(M.inv i j).property] with v hv; exact hv)
  have hgood := (hmat_int γ').and ((hmat_int (diagEmb P)).and hunit_ev)
  have hlocal (v : New.FinPlace F) : ∃ Q : GL (Fin 2) (New.LocField v),
      Q.val * !![0, -(algebraMap F (New.LocField v) (γ.det : F));
        1, algebraMap F (New.LocField v) (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F))] =
        (Matrix.GeneralLinearGroup.map (New.evalAt v) γ').val * Q.val ∧
      ((∀ i j, (Matrix.GeneralLinearGroup.map (New.evalAt v) γ').val i j ∈ New.LocInt v) ∧
        Valued.v (algebraMap F (New.LocField v) disc) = 1 →
        (∀ i j, Q.val i j ∈ New.LocInt v) ∧ (∀ i j, Q.inv i j ∈ New.LocInt v)) := by
    let γ'_v := Matrix.GeneralLinearGroup.map (New.evalAt v) γ'
    have htr_det : Matrix.trace γ'_v.val = algebraMap F (New.LocField v) (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)) ∧
        (γ'_v.det : New.LocField v) = algebraMap F (New.LocField v) (γ.det : F) := by
      have hev : γ'_v = Units.map (e.localSplit v).toMonoidHom (D.evalAt v (D.diagEmb δ)) :=
        e.map_evalAt v (D.diagEmb δ)
      have hδv : ((D.evalAt v (D.diagEmb δ) : (D.atFinPlace v)ˣ) : D.atFinPlace v) =
          quatMap (algebraMap F (New.LocField v)) δ.val := by
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> exact FiniteAdeleRing.algebraMap_apply (𝓞 F) F _ v
      have htd := quat_split_trace_det (e.localSplit v) (quatMap (algebraMap F (New.LocField v)) δ.val)
      refine ⟨?_, ?_⟩
      · rw [hev]; change Matrix.trace ((e.localSplit v) ((D.evalAt v (D.diagEmb δ) : (D.atFinPlace v)ˣ) : D.atFinPlace v)) = _
        rw [hδv, htd.1]; simp [quatTrd, quatMap, QuatAlg.trd, map_ofNat, ← htr]
      · rw [Matrix.GeneralLinearGroup.val_det_apply, hev]
        change Matrix.det ((e.localSplit v) ((D.evalAt v (D.diagEmb δ) : (D.atFinPlace v)ˣ) : D.atFinPlace v)) = _
        rw [hδv, htd.2]; simp [quatNrd, quatMap, QuatAlg.nrd, ← hnrd]
    by_cases hv : (∀ i j, γ'_v.val i j ∈ New.LocInt v) ∧ Valued.v (algebraMap F (New.LocField v) disc) = 1
    · have hdisc_v : Valued.v ((Matrix.trace γ'_v.val) ^ 2 - 4 * (γ'_v.det : New.LocField v)) = 1 := by
        rw [htr_det.1, htr_det.2]
        simpa [disc, map_sub, map_pow, map_mul, map_ofNat] using hv.2
      obtain ⟨Q, hQ1, hQ2, hQmul⟩ := gl_locInt_conj_companion v γ'_v hv.1 hdisc_v
      rw [htr_det.1, htr_det.2] at hQmul
      exact ⟨Q, hQmul, fun _ ↦ ⟨hQ1, hQ2⟩⟩
    · have hdisc_v : (Matrix.trace γ'_v.val) ^ 2 - 4 * (γ'_v.det : New.LocField v) ≠ 0 := by
        rw [htr_det.1, htr_det.2]
        intro h0; exact hdisc0 ((algebraMap F (New.LocField v)).injective (by
          simpa [disc, map_sub, map_pow, map_mul, map_ofNat] using h0))
      obtain ⟨Q, hQmul⟩ := gl_conj_companion γ'_v (not_scalar_of_disc_ne_zero hdisc_v)
      rw [htr_det.1, htr_det.2] at hQmul
      exact ⟨Q, hQmul, fun hv' ↦ absurd hv' hv⟩
  choose Q hQmul hQint using hlocal
  let P_v (v : New.FinPlace F) : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.map (New.evalAt v) (diagEmb P)
  let h_v (v : New.FinPlace F) : GL (Fin 2) (New.LocField v) := P_v v * (Q v)⁻¹
  have hh_int : ∀ᶠ v : New.FinPlace F in Filter.cofinite,
      (∀ i j, (h_v v).val i j ∈ New.LocInt v) ∧ (∀ i j, (h_v v).inv i j ∈ New.LocInt v) := by
    filter_upwards [hgood] with v ⟨⟨hγ'_int, _⟩, ⟨hP1, hP2⟩, hdisc_v⟩
    obtain ⟨hQ1, hQ2⟩ := hQint v ⟨hγ'_int, hdisc_v⟩
    exact ⟨fun i j ↦ by
        change ((P_v v).val * (Q v).inv) i j ∈ New.LocInt v
        rw [Matrix.mul_apply]; exact Subring.sum_mem _ fun k _ ↦ Subring.mul_mem _ (hP1 i k) (hQ2 k j),
      fun i j ↦ by
        change ((Q v).val * (P_v v).inv) i j ∈ New.LocInt v
        rw [Matrix.mul_apply]; exact Subring.sum_mem _ fun k _ ↦ Subring.mul_mem _ (hQ1 i k) (hP2 k j)⟩
  let H : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
    fun i j ↦ ⟨fun v ↦ (h_v v).val i j, hh_int.mono fun v hv ↦ hv.1 i j⟩
  let Hinv : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
    fun i j ↦ ⟨fun v ↦ (h_v v).inv i j, hh_int.mono fun v hv ↦ hv.2 i j⟩
  have hHHinv : H * Hinv = 1 := Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun v ↦ by
    change New.evalAt v ((H * Hinv) i j) = New.evalAt v ((1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j)
    rw [Matrix.mul_apply, map_sum,
      show (∑ x : Fin 2, New.evalAt v (H i x * Hinv x j)) = ((h_v v).val * (h_v v).inv) i j from
        by rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul]; rfl,
      (h_v v).val_inv]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hHinvH : Hinv * H = 1 := Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun v ↦ by
    change New.evalAt v ((Hinv * H) i j) = New.evalAt v ((1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j)
    rw [Matrix.mul_apply, map_sum,
      show (∑ x : Fin 2, New.evalAt v (Hinv i x * H x j)) = ((h_v v).inv * (h_v v).val) i j from
        by rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul]; rfl,
      (h_v v).inv_val]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  let h₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := ⟨H, Hinv, hHHinv, hHinvH⟩
  refine ⟨h₀, Units.ext <| Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun v ↦ ?_⟩
  let C_v : Matrix (Fin 2) (Fin 2) (New.LocField v) :=
    !![0, -(algebraMap F (New.LocField v) (γ.det : F));
      1, algebraMap F (New.LocField v) (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F))]
  have hP_v : (P_v v).val * C_v =
      (Matrix.GeneralLinearGroup.map (New.evalAt v) (diagEmb γ)).val * (P_v v).val := by
    have h1 := congrArg (Matrix.map · (algebraMap F (New.LocField v))) hP
    rw [Matrix.map_mul, Matrix.map_mul] at h1
    have hmap_eq (M : Matrix (Fin 2) (Fin 2) F) :
        M.map (algebraMap F (New.LocField v)) = (M.map (algebraMap F 𝔸ᶠ[𝓞 F, F])).map (New.evalAt v) :=
      Matrix.ext fun i' j' ↦ (FiniteAdeleRing.algebraMap_apply (𝓞 F) F (M i' j') v).symm
    have hC_map : (!![0, -(γ.det : F); 1, Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)]).map
        (algebraMap F (New.LocField v)) = C_v :=
      Matrix.ext fun i' j' ↦ by fin_cases i' <;> fin_cases j' <;> simp [C_v]
    rwa [hmap_eq P.val, hmap_eq γ.val, hC_map] at h1
  have hC1 : (Q v).inv * (Matrix.GeneralLinearGroup.map (New.evalAt v) γ').val * (Q v).val = C_v := by
    rw [mul_assoc, ← hQmul v, ← mul_assoc, (Q v).inv_val, one_mul]
  have hC2 : (P_v v).inv * (Matrix.GeneralLinearGroup.map (New.evalAt v) (diagEmb γ)).val * (P_v v).val = C_v := by
    rw [mul_assoc, ← hP_v, ← mul_assoc, (P_v v).inv_val, one_mul]
  have hconj_v : (Matrix.GeneralLinearGroup.map (New.evalAt v) γ').val =
      (h_v v).inv * (Matrix.GeneralLinearGroup.map (New.evalAt v) (diagEmb γ)).val * (h_v v).val := by
    have hQeq : (Matrix.GeneralLinearGroup.map (New.evalAt v) γ').val = (Q v).val * C_v * (Q v).inv := by
      calc (Matrix.GeneralLinearGroup.map (New.evalAt v) γ').val
          = ((Q v).val * (Q v).inv) * (Matrix.GeneralLinearGroup.map (New.evalAt v) γ').val *
              ((Q v).val * (Q v).inv) := by rw [(Q v).val_inv, one_mul, mul_one]
        _ = (Q v).val * ((Q v).inv * (Matrix.GeneralLinearGroup.map (New.evalAt v) γ').val *
              (Q v).val) * (Q v).inv := by simp only [mul_assoc]
        _ = (Q v).val * C_v * (Q v).inv := by rw [hC1]
    rw [hQeq, ← hC2]; change _ = ((Q v).val * (P_v v).inv) * _ * ((P_v v).val * (Q v).inv); simp only [mul_assoc]
  have hconj_ij := congrFun (congrFun hconj_v i) j
  have hh0_v : (h₀⁻¹ * diagEmb γ * h₀).val.map (New.evalAt v) =
      (h_v v).inv * (Matrix.GeneralLinearGroup.map (New.evalAt v) (diagEmb γ)).val * (h_v v).val := by
    change (h₀.inv * (diagEmb γ).val * h₀.val).map (New.evalAt v) = _
    rw [Matrix.map_mul, Matrix.map_mul]; rfl
  change (γ'.val.map (New.evalAt v)) i j = ((h₀⁻¹ * diagEmb γ * h₀).val.map (New.evalAt v)) i j
  rw [hh0_v, ← hconj_ij]; rfl

/-- `e : AdelicSplitIso D` identifies `D.centerUnitsIn (D.K1Quat e 𝔫)` with `gl2CenterUnitsIn 𝔫`. -/
theorem adelicSplitIso_centerUnitsIn_iff (D : QuatAlg F) (e : AdelicSplitIso D)
    (𝔫 : (Ideal (𝓞 F))⁰) (a : Fˣ) :
    D.centerUnitsHom a ∈ D.centerUnitsIn (D.K1Quat e 𝔫) ↔
      Matrix.GeneralLinearGroup.scalar (Fin 2) a ∈ gl2CenterUnitsIn 𝔫 := by
  let _ := ‹NumberField.IsTotallyReal F›
  have heq : e.toMulEquiv (D.diagEmb (D.centerUnitsHom a)) =
      diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) := by
    apply Units.ext; refine Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun v ↦ ?_
    change ((Matrix.GeneralLinearGroup.map (New.evalAt v)
        (e.toMulEquiv (D.diagEmb (D.centerUnitsHom a)))).val) i j =
      ((Matrix.GeneralLinearGroup.map (New.evalAt v)
        (diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a))).val) i j
    rw [e.map_evalAt v (D.diagEmb (D.centerUnitsHom a))]
    have hl : (Units.map (e.localSplit v).toMonoidHom
        (D.evalAt v (D.diagEmb (D.centerUnitsHom a)))).val =
        Matrix.scalar (Fin 2) (algebraMap F (New.LocField v) a.val) := by
      change (e.localSplit v) (quatMap (New.evalAt v) (quatMap (algebraMap F (New.𝔸f F))
        (algebraMap F D.Carrier a.val))) = _
      have hq : quatMap (New.evalAt v) (quatMap (algebraMap F (New.𝔸f F))
          (algebraMap F D.Carrier a.val)) =
          algebraMap (New.LocField v) (D.atFinPlace v) (algebraMap F (New.LocField v) a.val) :=
        QuaternionAlgebra.ext (FiniteAdeleRing.algebraMap_apply (𝓞 F) F a.val v) rfl rfl rfl
      rw [hq, (e.localSplit v).commutes, Matrix.algebraMap_eq_diagonal]; rfl
    have hr : (Matrix.GeneralLinearGroup.map (New.evalAt v)
        (diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a))).val =
        Matrix.scalar (Fin 2) (algebraMap F (New.LocField v) a.val) := by
      refine Matrix.ext fun i' j' ↦ ?_
      simp only [diagEmb, Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs
      · exact FiniteAdeleRing.algebraMap_apply (𝓞 F) F a.val v
      · exact map_zero (New.evalAt v)
    rw [hl, hr]
  simp only [QuatAlg.centerUnitsIn, gl2CenterUnitsIn, Subgroup.mem_inf, Subgroup.mem_comap,
    QuatAlg.K1Quat, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨_, hK⟩; refine ⟨⟨a, rfl⟩, ?_⟩; rwa [← heq]
  · rintro ⟨_, hK⟩; refine ⟨⟨a, rfl⟩, ?_⟩; rwa [heq]

end Lib.HilbertGalois
