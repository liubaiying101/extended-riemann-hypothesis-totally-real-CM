module

public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP01
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP02
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma depth0CuspidalChar_splitReg (v₀ : New.FinPlace F)
    (K₂ : Type) [Field K₂] [Algebra (New.ResField v₀) K₂] (θ : K₂ˣ →* ℂˣ)
    {M : GL (Fin 2) (New.ResField v₀)}
    {a b : (New.ResField v₀)ˣ} (hab : a ≠ b)
    (htr : (M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)).trace = a.1 + b.1)
    (hdet : (M.det : New.ResField v₀) = a.1 * b.1) :
    depth0CuspidalChar v₀ K₂ θ M = 0 := by
  have h_not_sc : ¬ ∃ c : (New.ResField v₀)ˣ, M = Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
    rintro ⟨c, rfl⟩
    have htr' : c.1 + c.1 = a.1 + b.1 := by
      have h0 : ((Matrix.GeneralLinearGroup.scalar (Fin 2) c :
          Matrix (Fin 2) (Fin 2) (New.ResField v₀))).trace = c.1 + c.1 := by
        simp [Matrix.GeneralLinearGroup.scalar, Matrix.trace]; ring
      exact h0 ▸ htr
    have hdet' : c.1 * c.1 = a.1 * b.1 := by
      have h0 : ((Matrix.GeneralLinearGroup.scalar (Fin 2) c).det : New.ResField v₀) = c.1 * c.1 := by
        simp [Matrix.GeneralLinearGroup.scalar]; ring
      exact h0 ▸ hdet
    have h0 : (c.1 - a.1) * (c.1 - b.1) = 0 := by
      calc (c.1 - a.1) * (c.1 - b.1)
          = c.1 * c.1 - c.1 * (a.1 + b.1) + a.1 * b.1 := by ring
        _ = c.1 * c.1 - c.1 * (c.1 + c.1) + c.1 * c.1 := by rw [← htr', ← hdet']
        _ = 0 := by ring
    rcases mul_eq_zero.mp h0 with ha | hb
    · have hca : c = a := Units.ext (sub_eq_zero.mp ha)
      subst hca
      have hcb : c.1 = b.1 := add_left_cancel htr'
      exact hab (Units.ext hcb)
    · have hcb : c = b := Units.ext (sub_eq_zero.mp hb)
      subst hcb
      have hca : a.1 = c.1 := add_right_cancel htr'.symm
      exact hab (Units.ext hca)
  have h_not_parab : ¬ ∃ c : (New.ResField v₀)ˣ,
      ((M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) - Matrix.scalar (Fin 2) c.1) ^ 2 = 0 := by
    rintro ⟨c, hc⟩
    obtain ⟨htrN, hdetN⟩ := mat2_nilpotent_trace_det _ hc
    have htr' : (M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)).trace = c.1 + c.1 := by
      have htr0 : ((M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) - Matrix.scalar (Fin 2) c.1).trace =
          (M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)).trace - (c.1 + c.1) := by
        simp [Matrix.trace, Fin.sum_univ_two, Matrix.scalar_apply]; ring
      rw [htr0] at htrN
      exact sub_eq_zero.mp htrN
    have hdet' : (M.det : New.ResField v₀) = c.1 * c.1 := by
      have h0 : ((M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) - Matrix.scalar (Fin 2) c.1).det =
          (M.det : New.ResField v₀) - c.1 * (M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)).trace +
            c.1 * c.1 := by
        simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two, Matrix.scalar_apply]; ring
      rw [h0, htr'] at hdetN
      linear_combination hdetN
    have htr_ab : c.1 + c.1 = a.1 + b.1 := htr'.symm.trans htr
    have hdet_ab : c.1 * c.1 = a.1 * b.1 := hdet'.symm.trans hdet
    have h0 : (c.1 - a.1) * (c.1 - b.1) = 0 := by
      calc (c.1 - a.1) * (c.1 - b.1)
          = c.1 * c.1 - c.1 * (a.1 + b.1) + a.1 * b.1 := by ring
        _ = c.1 * c.1 - c.1 * (c.1 + c.1) + c.1 * c.1 := by rw [← htr_ab, ← hdet_ab]
        _ = 0 := by ring
    rcases mul_eq_zero.mp h0 with ha | hb
    · have hca : c = a := Units.ext (sub_eq_zero.mp ha)
      subst hca
      exact hab (Units.ext (add_left_cancel htr_ab))
    · have hcb : c = b := Units.ext (sub_eq_zero.mp hb)
      subst hcb
      exact hab (Units.ext (add_right_cancel htr_ab.symm))
  simp only [depth0CuspidalChar, h_not_sc, ↓reduceDIte, h_not_parab,
    (⟨a, b, hab, htr, hdet⟩ : ∃ a b : (New.ResField v₀)ˣ, a ≠ b ∧
      (M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)).trace = a.1 + b.1 ∧
      (M.det : New.ResField v₀) = a.1 * b.1), ↓reduceIte]

omit [NumberField.IsTotallyReal F] in
lemma depth0CuspidalChar_elliptic (v₀ : New.FinPlace F)
    (K₂ : Type) [Field K₂] [Algebra (New.ResField v₀) K₂]
    (hdim : Module.finrank (New.ResField v₀) K₂ = 2) (θ : K₂ˣ →* ℂˣ)
    {M : GL (Fin 2) (New.ResField v₀)} {x : K₂ˣ}
    (hx_ne : x.1 ^ v₀.q ≠ x.1)
    (hcp : ((M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)).charpoly).map
        (algebraMap (New.ResField v₀) K₂) =
      (Polynomial.X - Polynomial.C x.1) * (Polynomial.X - Polynomial.C (x.1 ^ v₀.q))) :
    depth0CuspidalChar v₀ K₂ θ M = -((θ x : ℂ) + (θ (x ^ v₀.q) : ℂ)) := by
  let k := New.ResField v₀
  have hno_root : ∀ a : k, ¬ ((M : Matrix (Fin 2) (Fin 2) k).charpoly).IsRoot a := by
    intro a ha
    have ha' : ((M : Matrix (Fin 2) (Fin 2) k).charpoly.map (algebraMap k K₂)).IsRoot
        (algebraMap k K₂ a) := by
      simpa [Polynomial.IsRoot, Polynomial.eval_map] using congrArg (algebraMap k K₂) ha
    rw [hcp] at ha'
    simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at ha'
    have hinj : ∀ z : K₂, z = algebraMap k K₂ a → z ^ v₀.q = z := by
      rintro z rfl
      rw [← map_pow, res_pow_q]
    rcases ha' with hx | hxq
    · exact hx_ne (hinj x.1 hx.symm)
    · have hpow : (x.1 ^ v₀.q) ^ v₀.q = x.1 ^ v₀.q := hinj _ hxq.symm
      rw [← pow_mul, ← sq, k2_pow_q_sq v₀ K₂ hdim] at hpow
      exact hx_ne hpow.symm
  have hnot_parab : ¬ ∃ c : kˣ, ((M : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1) ^ 2 = 0 := by
    rintro ⟨c, hc⟩
    obtain ⟨htrN, hdetN⟩ := mat2_nilpotent_trace_det _ hc
    have htr' : (M : Matrix (Fin 2) (Fin 2) k).trace = c.1 + c.1 := by
      have h0 : ((M : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1).trace =
          (M : Matrix (Fin 2) (Fin 2) k).trace - (c.1 + c.1) := by
        simp [Matrix.trace, Fin.sum_univ_two, Matrix.scalar_apply]; ring
      rw [h0] at htrN; exact sub_eq_zero.mp htrN
    have hdet' : (M.det : k) = c.1 * c.1 := by
      have h0 : ((M : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1).det =
          (M.det : k) - c.1 * (M : Matrix (Fin 2) (Fin 2) k).trace + c.1 * c.1 := by
        simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two, Matrix.scalar_apply]; ring
      rw [h0, htr'] at hdetN; linear_combination hdetN
    apply hno_root c.1
    rw [Polynomial.IsRoot, Matrix.charpoly_fin_two, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_C, ← GeneralLinearGroup.val_det_apply, htr', hdet']
    ring
  have hnot_sc : ¬ ∃ c : kˣ, M = Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
    rintro ⟨c, rfl⟩
    exact hnot_parab ⟨c, by simp [Matrix.GeneralLinearGroup.scalar]⟩
  have hnot_split : ¬ ∃ a b : kˣ, a ≠ b ∧ (M : Matrix (Fin 2) (Fin 2) k).trace = a.1 + b.1 ∧
      (M.det : k) = a.1 * b.1 := by
    rintro ⟨a, b, -, htr, hdet⟩
    apply hno_root a.1
    rw [Polynomial.IsRoot, Matrix.charpoly_fin_two, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_C, ← GeneralLinearGroup.val_det_apply, htr, hdet]
    ring
  have hex : ∃ y : K₂ˣ, ((M : Matrix (Fin 2) (Fin 2) k).charpoly).map (algebraMap k K₂) =
      (Polynomial.X - Polynomial.C y.1) * (Polynomial.X - Polynomial.C (y.1 ^ v₀.q)) := ⟨x, hcp⟩
  rw [depth0CuspidalChar]
  split_ifs <;> first
    | exact absurd ‹_› hnot_sc
    | (congr 1; exact elliptic_char_val_eq v₀ K₂ hdim θ
        ((‹∃ y : K₂ˣ, ((M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)).charpoly).map
          (algebraMap (New.ResField v₀) K₂) =
            (Polynomial.X - Polynomial.C y.1) * (Polynomial.X - Polynomial.C (y.1 ^ v₀.q))›).choose_spec.symm.trans hcp))

lemma mat2_scalar_mul {k : Type*} [CommRing k] (t : k) (A : Matrix (Fin 2) (Fin 2) k) :
    Matrix.scalar (Fin 2) t * A = t • A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two]

lemma mat2_mul_scalar {k : Type*} [CommRing k] (A : Matrix (Fin 2) (Fin 2) k) (t : k) :
    A * Matrix.scalar (Fin 2) t = t • A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two, mul_comm]

lemma mat2_charpoly_roots_tr_det {k K₂ : Type*} [Field k] [Field K₂] [Algebra k K₂]
    {M : GL (Fin 2) k} {x y : K₂}
    (hcp : ((M : Matrix (Fin 2) (Fin 2) k).charpoly).map (algebraMap k K₂) =
      (Polynomial.X - Polynomial.C x) * (Polynomial.X - Polynomial.C y)) :
    algebraMap k K₂ (M : Matrix (Fin 2) (Fin 2) k).trace = x + y ∧
    algebraMap k K₂ (M.det : k) = x * y := by
  have hL : ((M : Matrix (Fin 2) (Fin 2) k).charpoly).map (algebraMap k K₂) =
      Polynomial.X ^ 2 - Polynomial.C (algebraMap k K₂ (M : Matrix (Fin 2) (Fin 2) k).trace) *
        Polynomial.X + Polynomial.C (algebraMap k K₂ (M.det : k)) := by
    rw [Matrix.charpoly_fin_two, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C,
      GeneralLinearGroup.val_det_apply]
  have hR : (Polynomial.X - Polynomial.C x) * (Polynomial.X - Polynomial.C y) =
      Polynomial.X ^ 2 - Polynomial.C (x + y) * Polynomial.X + Polynomial.C (x * y) := by
    simp only [map_add, map_mul]; ring
  rw [hL, hR] at hcp
  have hc1 := congrArg (fun p : Polynomial K₂ => p.coeff 1) hcp
  have hc0 := congrArg (fun p : Polynomial K₂ => p.coeff 0) hcp
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C_zero] at hc1 hc0
  constructor
  · have : -algebraMap k K₂ (M : Matrix (Fin 2) (Fin 2) k).trace = -(x + y) := by
      simpa using hc1
    exact neg_inj.mp this
  · simpa using hc0

omit [NumberField.IsTotallyReal F] in
lemma depth0CuspidalChar_conj (v₀ : New.FinPlace F)
    (K₂ : Type) [Field K₂] [Algebra (New.ResField v₀) K₂]
    (hdim : Module.finrank (New.ResField v₀) K₂ = 2) (θ : K₂ˣ →* ℂˣ)
    (y M : GL (Fin 2) (New.ResField v₀)) :
    depth0CuspidalChar v₀ K₂ θ (y⁻¹ * M * y) = depth0CuspidalChar v₀ K₂ θ M := by
  let k := New.ResField v₀
  by_cases hsc : ∃ c : kˣ, M = Matrix.GeneralLinearGroup.scalar (Fin 2) c
  · obtain ⟨c, rfl⟩ := hsc
    have hconj : y⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) c * y =
        Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
      apply Units.ext
      change (y⁻¹ : GL (Fin 2) k).val * Matrix.scalar (Fin 2) c.1 * y.val = Matrix.scalar (Fin 2) c.1
      rw [mat2_mul_scalar, Matrix.smul_mul, Units.inv_mul, ← mat2_scalar_mul, mul_one]
    rw [hconj]
  · by_cases hparab : ∃ c : kˣ, ((M : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1) ^ 2 = 0
    · obtain ⟨c, hc⟩ := hparab
      have hconj_not_sc : ¬ ∃ d : kˣ, y⁻¹ * M * y = Matrix.GeneralLinearGroup.scalar (Fin 2) d := by
        rintro ⟨d, hd⟩
        apply hsc
        refine ⟨d, ?_⟩
        calc M = y * (y⁻¹ * M * y) * y⁻¹ := by group
          _ = y * Matrix.GeneralLinearGroup.scalar (Fin 2) d * y⁻¹ := by rw [hd]
          _ = Matrix.GeneralLinearGroup.scalar (Fin 2) d := by
            apply Units.ext
            change y.val * Matrix.scalar (Fin 2) d.1 * (y⁻¹ : GL (Fin 2) k).val = Matrix.scalar (Fin 2) d.1
            rw [mat2_mul_scalar, Matrix.smul_mul, Units.mul_inv, ← mat2_scalar_mul, mul_one]
      have hconj_nilp : (((y⁻¹ * M * y : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) -
          Matrix.scalar (Fin 2) c.1) ^ 2 = 0 := by
        have hsub : (((y⁻¹ * M * y : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) -
            Matrix.scalar (Fin 2) c.1) =
            (y⁻¹ : GL (Fin 2) k).val * ((M : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1) *
              y.val := by
          have hyy : (y⁻¹ : GL (Fin 2) k).val * y.val = 1 := Units.inv_mul y
          calc (y⁻¹ : GL (Fin 2) k).val * M.val * y.val - Matrix.scalar (Fin 2) c.1
              = (y⁻¹ : GL (Fin 2) k).val * M.val * y.val -
                  (y⁻¹ : GL (Fin 2) k).val * (y.val * Matrix.scalar (Fin 2) c.1) := by
                rw [← mul_assoc, hyy, one_mul]
            _ = (y⁻¹ : GL (Fin 2) k).val * M.val * y.val -
                  (y⁻¹ : GL (Fin 2) k).val * (Matrix.scalar (Fin 2) c.1 * y.val) := by
                rw [mat2_mul_scalar, mat2_scalar_mul]
            _ = (y⁻¹ : GL (Fin 2) k).val * (M.val - Matrix.scalar (Fin 2) c.1) * y.val := by
                noncomm_ring
        rw [hsub, sq]
        calc ((y⁻¹ : GL (Fin 2) k).val * (M.val - Matrix.scalar (Fin 2) c.1) * y.val) *
              ((y⁻¹ : GL (Fin 2) k).val * (M.val - Matrix.scalar (Fin 2) c.1) * y.val)
            = (y⁻¹ : GL (Fin 2) k).val * (M.val - Matrix.scalar (Fin 2) c.1) *
                (y.val * (y⁻¹ : GL (Fin 2) k).val) * (M.val - Matrix.scalar (Fin 2) c.1) * y.val := by
              noncomm_ring
          _ = (y⁻¹ : GL (Fin 2) k).val * ((M.val - Matrix.scalar (Fin 2) c.1) ^ 2) * y.val := by
              rw [Units.mul_inv, mul_one, sq]; noncomm_ring
          _ = 0 := by rw [hc, mul_zero, zero_mul]
      rw [depth0CuspidalChar_parabolic v₀ K₂ θ hconj_not_sc hconj_nilp,
        depth0CuspidalChar_parabolic v₀ K₂ θ hsc hc]
    · by_cases hsplit : ∃ a b : kˣ, a ≠ b ∧ (M : Matrix (Fin 2) (Fin 2) k).trace = a.1 + b.1 ∧
          (M.det : k) = a.1 * b.1
      · obtain ⟨a, b, hab, htr, hdet⟩ := hsplit
        have htr_conj : ((y⁻¹ * M * y : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).trace = a.1 + b.1 := by
          change ((y⁻¹ : GL (Fin 2) k).val * M.val * y.val).trace = a.1 + b.1
          rw [Matrix.trace_mul_cycle, Units.mul_inv, one_mul, htr]
        have hdet_conj : ((y⁻¹ * M * y).det : k) = a.1 * b.1 := by
          simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, hdet]
          rw [mul_assoc, mul_left_comm (y.det.val⁻¹) (a.1 * b.1), inv_mul_cancel₀ y.det.ne_zero,
            mul_one]
        rw [depth0CuspidalChar_splitReg v₀ K₂ θ hab htr_conj hdet_conj,
          depth0CuspidalChar_splitReg v₀ K₂ θ hab htr hdet]
      · obtain ⟨x, hx_ne, hcp⟩ := mat2_elliptic_exists_roots v₀ K₂ hdim M hparab hsplit
        have hcp_conj : (((y⁻¹ * M * y : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).charpoly).map
            (algebraMap k K₂) =
            (Polynomial.X - Polynomial.C x.1) * (Polynomial.X - Polynomial.C (x.1 ^ v₀.q)) := by
          have hcp_eq : ((y⁻¹ * M * y : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).charpoly =
              (M : Matrix (Fin 2) (Fin 2) k).charpoly := by
            rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two]
            have htr_eq : ((y⁻¹ * M * y : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).trace =
                (M : Matrix (Fin 2) (Fin 2) k).trace := by
              change ((y⁻¹ : GL (Fin 2) k).val * M.val * y.val).trace = M.val.trace
              rw [Matrix.trace_mul_cycle, Units.mul_inv, one_mul]
            have hdet_eq : ((y⁻¹ * M * y : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).det =
                (M : Matrix (Fin 2) (Fin 2) k).det := by
              rw [← GeneralLinearGroup.val_det_apply, ← GeneralLinearGroup.val_det_apply]
              simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
              rw [mul_assoc, mul_left_comm (y.det.val⁻¹), inv_mul_cancel₀ y.det.ne_zero, mul_one]
            rw [htr_eq, hdet_eq]
          rw [hcp_eq, hcp]
        rw [depth0CuspidalChar_elliptic v₀ K₂ hdim θ hx_ne hcp_conj,
          depth0CuspidalChar_elliptic v₀ K₂ hdim θ hx_ne hcp]

omit [NumberField.IsTotallyReal F] in
lemma depth0CuspidalChar_inv (v₀ : New.FinPlace F)
    (K₂ : Type) [Field K₂] [Algebra (New.ResField v₀) K₂]
    (hdim : Module.finrank (New.ResField v₀) K₂ = 2) (θ : K₂ˣ →* ℂˣ)
    (M : GL (Fin 2) (New.ResField v₀)) :
    depth0CuspidalChar v₀ K₂ θ M⁻¹ = starRingEnd ℂ (depth0CuspidalChar v₀ K₂ θ M) := by
  let k := New.ResField v₀
  have : Finite k := New.instFiniteResField v₀
  have : Module.Finite k K₂ := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  have : Finite K₂ := Module.finite_of_finite k
  by_cases hsc : ∃ c : kˣ, M = Matrix.GeneralLinearGroup.scalar (Fin 2) c
  · obtain ⟨c, rfl⟩ := hsc
    have hinv : (Matrix.GeneralLinearGroup.scalar (Fin 2) c)⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ := by
      ext i j; simp [Matrix.GeneralLinearGroup.scalar, ← map_inv]
    rw [hinv, depth0CuspidalChar_scalar, depth0CuspidalChar_scalar, map_mul, map_sub,
      Complex.conj_natCast, map_one, map_inv, map_inv,
      finite_hom_conj_eq_inv θ (Units.map (algebraMap k K₂).toMonoidHom c),
      Units.val_inv_eq_inv_val]
  · by_cases hparab : ∃ c : kˣ, ((M : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1) ^ 2 = 0
    · obtain ⟨c, hc⟩ := hparab
      have hinv_not_sc : ¬ ∃ d : kˣ, M⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) d := by
        rintro ⟨d, hd⟩
        apply hsc
        refine ⟨d⁻¹, ?_⟩
        rw [← inv_inv M, hd]
        ext i j; simp [Matrix.GeneralLinearGroup.scalar]
      set N : Matrix (Fin 2) (Fin 2) k := (M : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1
      have hM_eq : (M : Matrix (Fin 2) (Fin 2) k) = Matrix.scalar (Fin 2) c.1 + N := by
        simp [N]
      have h_mul1 : (M : Matrix (Fin 2) (Fin 2) k) *
          (Matrix.scalar (Fin 2) (c.1⁻¹) - (c.1⁻¹ ^ 2) • N) = 1 := by
        have hc_sq : N * N = 0 := by simpa [N, sq] using hc
        rw [hM_eq, add_mul, mul_sub, mul_sub, ← map_mul, mul_inv_cancel₀ c.ne_zero, map_one,
          mat2_scalar_mul, mat2_mul_scalar, Matrix.mul_smul, hc_sq,
          smul_zero, sub_zero, smul_smul,
          show c.1 * (c.1⁻¹ ^ 2) = c.1⁻¹ by field_simp [c.ne_zero],
          sub_add_cancel]
      have hMinv_eq : (M⁻¹ : GL (Fin 2) k).val =
          Matrix.scalar (Fin 2) (c.1⁻¹) - (c.1⁻¹ ^ 2) • N := by
        calc (M⁻¹ : GL (Fin 2) k).val = (M⁻¹ : GL (Fin 2) k).val * 1 := (mul_one _).symm
          _ = (M⁻¹ : GL (Fin 2) k).val *
                (M.val * (Matrix.scalar (Fin 2) (c.1⁻¹) - (c.1⁻¹ ^ 2) • N)) := by
              rw [h_mul1]
          _ = Matrix.scalar (Fin 2) (c.1⁻¹) - (c.1⁻¹ ^ 2) • N := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
      have hinv_nilp : (((M⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) -
          Matrix.scalar (Fin 2) (c⁻¹ : kˣ).1) ^ 2 = 0 := by
        have hc_sq : N * N = 0 := by simpa [N, sq] using hc
        rw [hMinv_eq, Units.val_inv_eq_inv_val, sub_sub_cancel_left, sq, neg_mul_neg,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc_sq, smul_zero]
      rw [depth0CuspidalChar_parabolic v₀ K₂ θ hinv_not_sc hinv_nilp,
        depth0CuspidalChar_parabolic v₀ K₂ θ hsc hc, map_neg, map_inv, map_inv,
        finite_hom_conj_eq_inv θ (Units.map (algebraMap k K₂).toMonoidHom c),
        Units.val_inv_eq_inv_val]
    · by_cases hsplit : ∃ a b : kˣ, a ≠ b ∧ (M : Matrix (Fin 2) (Fin 2) k).trace = a.1 + b.1 ∧
          (M.det : k) = a.1 * b.1
      · obtain ⟨a, b, hab, htr, hdet⟩ := hsplit
        have hM_inv : (M⁻¹ : GL (Fin 2) k).val = M.val⁻¹ :=
          (Matrix.inv_eq_right_inv (Units.mul_inv M)).symm
        have hinv_eq : (M⁻¹ : GL (Fin 2) k).val = (M.det : k)⁻¹ • Matrix.adjugate M.val := by
          rw [hM_inv, Matrix.inv_def, Ring.inverse_eq_inv', GeneralLinearGroup.val_det_apply]
        have htr_inv : ((M⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).trace =
            (a⁻¹).1 + (b⁻¹).1 := by
          rw [hinv_eq, Matrix.trace_smul, Matrix.adjugate_fin_two, Matrix.trace]
          simp only [Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
          have htr_eq : M.val 1 1 + M.val 0 0 = a.1 + b.1 := by
            simpa [Matrix.trace, Fin.sum_univ_two, add_comm] using htr
          rw [htr_eq, hdet, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
          have hcalc : (a.1 * b.1)⁻¹ * (a.1 + b.1) = a.1⁻¹ + b.1⁻¹ := by
            field_simp [a.ne_zero, b.ne_zero]; ring
          exact hcalc
        have hdet_inv : ((M⁻¹).det : k) = (a⁻¹).1 * (b⁻¹).1 := by
          simp [hdet, mul_comm]
        rw [depth0CuspidalChar_splitReg v₀ K₂ θ (inv_injective.ne hab) htr_inv hdet_inv,
          depth0CuspidalChar_splitReg v₀ K₂ θ hab htr hdet, map_zero]
      · obtain ⟨x, hx_ne, hcp⟩ := mat2_elliptic_exists_roots v₀ K₂ hdim M hparab hsplit
        have hxq_ne : (x⁻¹).1 ^ v₀.q ≠ (x⁻¹).1 := by
          intro heq
          apply hx_ne
          have h1 : (x.1 ^ v₀.q)⁻¹ = x.1⁻¹ := by simpa [inv_pow] using heq
          exact inv_inj.mp h1
        obtain ⟨htr_M, hdet_M⟩ := mat2_charpoly_roots_tr_det hcp
        have hM_inv : (M⁻¹ : GL (Fin 2) k).val = M.val⁻¹ :=
          (Matrix.inv_eq_right_inv (Units.mul_inv M)).symm
        have hinv_eq : (M⁻¹ : GL (Fin 2) k).val = (M.det : k)⁻¹ • Matrix.adjugate M.val := by
          rw [hM_inv, Matrix.inv_def, Ring.inverse_eq_inv', GeneralLinearGroup.val_det_apply]
        have hcp_inv : (((M⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).charpoly).map
            (algebraMap k K₂) =
            (Polynomial.X - Polynomial.C (x⁻¹).1) * (Polynomial.X - Polynomial.C ((x⁻¹).1 ^ v₀.q)) := by
          have htr_inv : algebraMap k K₂ ((M⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).trace =
              (x⁻¹).1 + (x⁻¹).1 ^ v₀.q := by
            have htr0 : ((M⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).trace =
                (M.det : k)⁻¹ * (M : Matrix (Fin 2) (Fin 2) k).trace := by
              rw [hinv_eq, Matrix.trace_smul, Matrix.adjugate_fin_two, Matrix.trace]
              simp [Fin.sum_univ_two, Matrix.trace, add_comm]
            rw [htr0, map_mul, map_inv₀, htr_M, hdet_M, Units.val_inv_eq_inv_val, inv_pow]
            field_simp [x.ne_zero, pow_ne_zero v₀.q x.ne_zero]; ring
          have hdet_inv : algebraMap k K₂ ((M⁻¹).det : k) = (x⁻¹).1 * (x⁻¹).1 ^ v₀.q := by
            rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀, hdet_M, Units.val_inv_eq_inv_val,
              inv_pow, mul_inv]
          rw [Matrix.charpoly_fin_two, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
            Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C,
            ← GeneralLinearGroup.val_det_apply, htr_inv, hdet_inv]
          simp only [map_add, map_mul]
          ring
        rw [depth0CuspidalChar_elliptic v₀ K₂ hdim θ hxq_ne hcp_inv,
          depth0CuspidalChar_elliptic v₀ K₂ hdim θ hx_ne hcp, map_neg, map_add,
          finite_hom_conj_eq_inv θ x, finite_hom_conj_eq_inv θ (x ^ v₀.q),
          inv_pow, map_inv, map_inv, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]

end Lib.HilbertGalois.LCO
