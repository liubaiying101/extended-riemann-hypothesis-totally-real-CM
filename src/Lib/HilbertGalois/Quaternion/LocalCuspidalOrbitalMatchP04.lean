module

public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP02
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP03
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

omit [NumberField.IsTotallyReal F] in
lemma depth0CuspidalChar_scalar_mul (v₀ : New.FinPlace F)
    (K₂ : Type) [Field K₂] [Algebra (New.ResField v₀) K₂]
    (hdim : Module.finrank (New.ResField v₀) K₂ = 2) (θ : K₂ˣ →* ℂˣ)
    (d : (New.ResField v₀)ˣ) (M : GL (Fin 2) (New.ResField v₀)) :
    depth0CuspidalChar v₀ K₂ θ (Matrix.GeneralLinearGroup.scalar (Fin 2) d * M) =
      (θ (Units.map (algebraMap (New.ResField v₀) K₂).toMonoidHom d) : ℂ) *
        depth0CuspidalChar v₀ K₂ θ M := by
  let k := New.ResField v₀
  have hdM : ((Matrix.GeneralLinearGroup.scalar (Fin 2) d * M : GL (Fin 2) k) :
      Matrix (Fin 2) (Fin 2) k) = d.1 • (M : Matrix (Fin 2) (Fin 2) k) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Matrix.scalar_apply]
  by_cases hsc : ∃ c : kˣ, M = Matrix.GeneralLinearGroup.scalar (Fin 2) c
  · obtain ⟨c, rfl⟩ := hsc
    have hmul : Matrix.GeneralLinearGroup.scalar (Fin 2) d *
        Matrix.GeneralLinearGroup.scalar (Fin 2) c =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (d * c) := by
      ext i j; simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, mul_comm]
    rw [hmul, depth0CuspidalChar_scalar, depth0CuspidalChar_scalar, map_mul, map_mul, Units.val_mul]
    ring
  · by_cases hparab : ∃ c : kˣ, ((M : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1) ^ 2 = 0
    · obtain ⟨c, hc⟩ := hparab
      have hmul_not_sc : ¬ ∃ e : kˣ, Matrix.GeneralLinearGroup.scalar (Fin 2) d * M =
          Matrix.GeneralLinearGroup.scalar (Fin 2) e := by
        rintro ⟨e, he⟩
        apply hsc
        refine ⟨d⁻¹ * e, ?_⟩
        calc M = (Matrix.GeneralLinearGroup.scalar (Fin 2) d)⁻¹ *
              (Matrix.GeneralLinearGroup.scalar (Fin 2) d * M) := by group
          _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) d)⁻¹ *
              Matrix.GeneralLinearGroup.scalar (Fin 2) e := by rw [he]
          _ = Matrix.GeneralLinearGroup.scalar (Fin 2) (d⁻¹ * e) := by
              ext i j; simp [Matrix.GeneralLinearGroup.scalar]
      have hmul_nilp : (((Matrix.GeneralLinearGroup.scalar (Fin 2) d * M : GL (Fin 2) k) :
          Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) (d * c).1) ^ 2 = 0 := by
        have hsub : (((Matrix.GeneralLinearGroup.scalar (Fin 2) d * M : GL (Fin 2) k) :
            Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) (d * c).1) =
            d.1 • ((M : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1) := by
          rw [hdM]; ext i j
          by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]; ring
        have hc_sq : ((M : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1) *
            ((M : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) c.1) = 0 := by
          simpa [sq] using hc
        rw [hsub, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc_sq, smul_zero]
      rw [depth0CuspidalChar_parabolic v₀ K₂ θ hmul_not_sc hmul_nilp,
        depth0CuspidalChar_parabolic v₀ K₂ θ hsc hc, map_mul, map_mul, Units.val_mul]
      ring
    · by_cases hsplit : ∃ a b : kˣ, a ≠ b ∧ (M : Matrix (Fin 2) (Fin 2) k).trace = a.1 + b.1 ∧
          (M.det : k) = a.1 * b.1
      · obtain ⟨a, b, hab, htr, hdet⟩ := hsplit
        have htr_mul : ((Matrix.GeneralLinearGroup.scalar (Fin 2) d * M : GL (Fin 2) k) :
            Matrix (Fin 2) (Fin 2) k).trace = (d * a).1 + (d * b).1 := by
          rw [hdM, Matrix.trace_smul, htr, smul_eq_mul]; simp; ring
        have hdet_mul : ((Matrix.GeneralLinearGroup.scalar (Fin 2) d * M).det : k) =
            (d * a).1 * (d * b).1 := by
          simp [Matrix.GeneralLinearGroup.scalar, hdet]; ring
        rw [depth0CuspidalChar_splitReg v₀ K₂ θ (fun h => hab (mul_left_cancel h)) htr_mul hdet_mul,
          depth0CuspidalChar_splitReg v₀ K₂ θ hab htr hdet, mul_zero]
      · obtain ⟨x, hx_ne, hcp⟩ := mat2_elliptic_exists_roots v₀ K₂ hdim M hparab hsplit
        let ιd : K₂ˣ := Units.map (algebraMap k K₂).toMonoidHom d
        have hιd_pow : ιd.1 ^ v₀.q = ιd.1 := by
          change (algebraMap k K₂ d.1) ^ v₀.q = algebraMap k K₂ d.1
          rw [← map_pow, res_pow_q]
        have hdx_ne : (ιd * x).1 ^ v₀.q ≠ (ιd * x).1 := by
          rw [Units.val_mul, mul_pow, hιd_pow]
          intro h
          exact hx_ne (mul_left_cancel₀ ιd.ne_zero h)
        obtain ⟨htr_M, hdet_M⟩ := mat2_charpoly_roots_tr_det hcp
        have hcp_mul : (((Matrix.GeneralLinearGroup.scalar (Fin 2) d * M : GL (Fin 2) k) :
            Matrix (Fin 2) (Fin 2) k).charpoly).map (algebraMap k K₂) =
            (Polynomial.X - Polynomial.C (ιd * x).1) *
              (Polynomial.X - Polynomial.C ((ιd * x).1 ^ v₀.q)) := by
          have htr_mul : algebraMap k K₂ ((Matrix.GeneralLinearGroup.scalar (Fin 2) d * M : GL (Fin 2) k) :
              Matrix (Fin 2) (Fin 2) k).trace = (ιd * x).1 + (ιd * x).1 ^ v₀.q := by
            rw [hdM, Matrix.trace_smul, smul_eq_mul, map_mul, htr_M, Units.val_mul, mul_pow,
              hιd_pow]
            change ιd.1 * (x.1 + x.1 ^ v₀.q) = ιd.1 * x.1 + ιd.1 * x.1 ^ v₀.q
            ring
          have hdet_mul : algebraMap k K₂ ((Matrix.GeneralLinearGroup.scalar (Fin 2) d * M).det : k) =
              (ιd * x).1 * (ιd * x).1 ^ v₀.q := by
            have hdet0 : ((Matrix.GeneralLinearGroup.scalar (Fin 2) d * M).det : k) =
                d.1 * d.1 * (M.det : k) := by
              simp only [map_mul, Units.val_mul, GeneralLinearGroup.det_scalar,
                Fintype.card_fin, Units.val_pow_eq_pow_val]
              ring
            rw [hdet0, map_mul, map_mul, hdet_M, Units.val_mul, mul_pow, hιd_pow]
            change ιd.1 * ιd.1 * (x.1 * x.1 ^ v₀.q) = ιd.1 * x.1 * (ιd.1 * x.1 ^ v₀.q)
            ring
          rw [Matrix.charpoly_fin_two, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
            Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C,
            ← GeneralLinearGroup.val_det_apply, htr_mul, hdet_mul]
          simp only [map_add, map_mul]
          ring
        rw [depth0CuspidalChar_elliptic v₀ K₂ hdim θ hdx_ne hcp_mul,
          depth0CuspidalChar_elliptic v₀ K₂ hdim θ hx_ne hcp]
        have hιd_pow' : ιd ^ v₀.q = ιd := Units.ext hιd_pow
        rw [mul_pow, hιd_pow', map_mul, map_mul, Units.val_mul, Units.val_mul]
        ring

omit [NumberField.IsTotallyReal F] in
lemma k2_mem_range_iff_pow_q (v₀ : New.FinPlace F)
    (K₂ : Type) [Field K₂] [Algebra (New.ResField v₀) K₂]
    (hdim : Module.finrank (New.ResField v₀) K₂ = 2) (z : K₂) :
    z ^ v₀.q = z ↔ ∃ c : New.ResField v₀, algebraMap (New.ResField v₀) K₂ c = z := by
  let k := New.ResField v₀
  have : Finite k := New.instFiniteResField v₀
  have : Fintype k := Fintype.ofFinite k
  have : Module.Finite k K₂ := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  have : Finite K₂ := Module.finite_of_finite k
  have : Fintype K₂ := Fintype.ofFinite K₂
  constructor
  · intro hz
    by_contra hnot
    have hcard_k : Fintype.card k = v₀.q := by
      rw [← Nat.card_eq_fintype_card]; exact New.card_ResField v₀
    let Q : Polynomial K₂ := Polynomial.X ^ v₀.q - Polynomial.X
    have hQ_ne0 : Q ≠ 0 := Polynomial.X_pow_sub_X_ne_zero v₀.one_lt_q
    let S : Finset K₂ := insert z (Finset.univ.image (algebraMap k K₂))
    have hS_roots : ∀ w ∈ S, Q.IsRoot w := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · simpa [Q, Polynomial.IsRoot] using sub_eq_zero.mpr hz
      · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hw'
        rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          ← map_pow, ← hcard_k, FiniteField.pow_card, sub_self]
    have hz_notin : z ∉ Finset.univ.image (algebraMap k K₂) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact hnot
    have hS_card : S.card = v₀.q + 1 := by
      rw [Finset.card_insert_of_notMem hz_notin,
        Finset.card_image_of_injective _ (algebraMap k K₂).injective, Finset.card_univ, hcard_k]
    have hle : S.card ≤ Q.natDegree :=
      (Finset.card_le_card fun w hw => by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne0]; exact hS_roots w hw).trans
        ((Multiset.toFinset_card_le Q.roots).trans (Polynomial.card_roots' Q))
    have hQ_deg : Q.natDegree ≤ v₀.q := (Polynomial.natDegree_sub_le _ _).trans (by simp)
    omega
  · rintro ⟨c, rfl⟩
    rw [← map_pow, res_pow_q]

omit [NumberField.IsTotallyReal F] in
lemma k2_add_pow_q (v₀ : New.FinPlace F)
    (K₂ : Type) [Field K₂] [Algebra (New.ResField v₀) K₂]
    (_hdim : Module.finrank (New.ResField v₀) K₂ = 2) (a b : K₂) :
    (a + b) ^ v₀.q = a ^ v₀.q + b ^ v₀.q := by
  let k := New.ResField v₀
  have : Finite k := New.instFiniteResField v₀
  have : Fintype k := Fintype.ofFinite k
  obtain ⟨p, hchar_k, n, hp_prime, hcard_p⟩ := FiniteField.card' (K := k)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hchar_K2 : CharP K₂ p :=
    charP_of_injective_ringHom (algebraMap k K₂).injective p
  have hq_eq : v₀.q = p ^ (n : ℕ) := by
    rw [← hcard_p, ← Nat.card_eq_fintype_card]; exact (New.card_ResField v₀).symm
  rw [hq_eq, add_pow_char_pow]

end Lib.HilbertGalois.LCO
