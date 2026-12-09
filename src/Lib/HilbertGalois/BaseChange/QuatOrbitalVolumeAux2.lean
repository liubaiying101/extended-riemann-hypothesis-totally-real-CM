module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.QuatOrbitalVolumeAux1
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Auxiliary archimedean definite bounds and local centralizer trace-square bound

Extracts definite quaternion archimedean bounds and the local `trace²/det` integrality bound on
`locCompactModCenter` for `finite_centralizer_classSet`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section OrbitalVolumeAux2

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
lemma volumeAux_definite_real_ab [NumberField.IsTotallyReal F] (D : QuatAlg F)
    (hD : D.IsDefiniteQuat) (ψ : F →+* ℝ) : ψ D.a < 0 ∧ ψ D.b < 0 := by
  let τ : InfinitePlace F := InfinitePlace.mk (Complex.ofRealHom.comp ψ)
  have hτ : Lib.HilbertModularForms.realEmb τ = ψ := RingHom.ext fun y ↦ Complex.ofReal_injective <| by
    have h1 := InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ) y
    have h2 := congrFun (congrArg DFunLike.coe (InfinitePlace.embedding_mk_eq_of_isReal
      (IsTotallyReal.complexEmbedding_isReal (Complex.ofRealHom.comp ψ)))) y
    exact h1.trans h2
  have hsplit_pos : ∀ (a b : ℝ) (ha : 0 < a) (hb : b ≠ 0),
      Nonempty (ℍ[ℝ, a, b] ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) := fun a b ha hb ↦
    let s := Real.sqrt a; have hs2 : s ^ 2 = a := Real.sq_sqrt ha.le
    have hs : s ≠ 0 := fun h ↦ ha.ne' (by rw [← hs2, h, zero_pow two_ne_zero])
    ⟨{ toFun := fun x ↦ !![x.re + s * x.imI, b * (x.imJ + s * x.imK); x.imJ - s * x.imK, x.re - s * x.imI]
       invFun := fun M ↦ ⟨(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / (2 * s),
         (M 0 1 / b + M 1 0) / 2, (M 0 1 / b - M 1 0) / (2 * s)⟩
       left_inv := fun x ↦ by rcases x with ⟨_, _, _, _⟩; ext <;> dsimp <;> field_simp [hs, hb] <;> ring
       right_inv := fun M ↦ by ext i j; fin_cases i <;> fin_cases j <;> dsimp <;> field_simp [hs, hb] <;> ring
       map_mul' := fun x y ↦ by rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩; ext i j
                                fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply, Fin.sum_univ_two]; rw [← hs2]; ring)
       map_add' := fun _ _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
       commutes' := fun _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal] }⟩
  have hswap : ℍ[ℝ, ψ D.a, ψ D.b] ≃ₐ[ℝ] ℍ[ℝ, ψ D.b, ψ D.a] :=
    { toFun := fun x ↦ ⟨x.re, x.imJ, x.imI, -x.imK⟩, invFun := fun x ↦ ⟨x.re, x.imJ, x.imI, -x.imK⟩
      left_inv := fun x ↦ by rcases x with ⟨_, _, _, _⟩; ext <;> simp
      right_inv := fun x ↦ by rcases x with ⟨_, _, _, _⟩; ext <;> simp
      map_mul' := fun x y ↦ by rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩; ext <;> simp <;> ring
      map_add' := fun _ _ ↦ by ext <;> simp [add_comm]
      commutes' := fun _ ↦ by ext <;> simp }
  have ha0 : ψ D.a ≠ 0 := (map_ne_zero_iff ψ ψ.injective).mpr D.ha
  have hb0 : ψ D.b ≠ 0 := (map_ne_zero_iff ψ ψ.injective).mpr D.hb
  have hns : ¬ Nonempty (ℍ[ℝ, ψ D.a, ψ D.b] ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) := by
    have h0 : ¬ Nonempty (D.Over (Lib.HilbertModularForms.realEmb τ) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) := hD τ
    rw [hτ] at h0
    exact h0
  exact ⟨lt_of_not_ge fun ha ↦ hns (hsplit_pos _ _ (lt_of_le_of_ne ha ha0.symm) hb0),
    lt_of_not_ge fun hb ↦ hns ⟨hswap.trans (hsplit_pos _ _ (lt_of_le_of_ne hb hb0.symm) ha0).some⟩⟩

lemma volumeAux_definite_nrd_bound [NumberField.IsTotallyReal F] (D : QuatAlg F)
    (hD : D.IsDefiniteQuat) (c : F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : D.Carrier), D.nrd x = c →
      ∀ ψ : F →+* ℂ, ‖ψ x.re‖ ≤ B ∧ ‖ψ x.imI‖ ≤ B ∧ ‖ψ x.imJ‖ ≤ B ∧ ‖ψ x.imK‖ ≤ B := by
  let fB : InfinitePlace F → ℝ := fun τ ↦ 1 + |Lib.HilbertModularForms.realEmb τ c| +
      (-Lib.HilbertModularForms.realEmb τ D.a)⁻¹ * |Lib.HilbertModularForms.realEmb τ c| +
      (-Lib.HilbertModularForms.realEmb τ D.b)⁻¹ * |Lib.HilbertModularForms.realEmb τ c| +
      ((-Lib.HilbertModularForms.realEmb τ D.a) * (-Lib.HilbertModularForms.realEmb τ D.b))⁻¹ *
        |Lib.HilbertModularForms.realEmb τ c|
  have hfB_nn : ∀ τ ∈ (Finset.univ : Finset (InfinitePlace F)), 0 ≤ fB τ := fun τ _ ↦ by
    obtain ⟨ha, hb⟩ := volumeAux_definite_real_ab D hD (Lib.HilbertModularForms.realEmb τ)
    have := neg_pos.mpr ha; have := neg_pos.mpr hb; positivity
  let B : ℝ := ∑ τ : InfinitePlace F, fB τ
  refine ⟨B, Finset.sum_nonneg hfB_nn, fun x hx ψ ↦ ?_⟩
  let τ := InfinitePlace.mk ψ; let ψr := Lib.HilbertModularForms.realEmb τ
  obtain ⟨ha, hb⟩ := volumeAux_definite_real_ab D hD ψr
  have hψ (y : F) : ‖ψ y‖ = |ψr y| := by
    have h1 := InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ) y
    have h2 := congrFun (congrArg DFunLike.coe (InfinitePlace.embedding_mk_eq_of_isReal
      (IsTotallyReal.complexEmbedding_isReal ψ))) y
    rw [← h2, ← h1, Complex.norm_real]; rfl
  have hsum : ψr x.re ^ 2 + (-ψr D.a) * ψr x.imI ^ 2 + (-ψr D.b) * ψr x.imJ ^ 2 +
      (-ψr D.a) * (-ψr D.b) * ψr x.imK ^ 2 = ψr c := by
    have hn : D.nrd x = x.re ^ 2 - D.a * x.imI ^ 2 - D.b * x.imJ ^ 2 + D.a * D.b * x.imK ^ 2 := by
      change (x * star x).re = _; simp [QuaternionAlgebra.re_mul]; ring
    have := congrArg ψr (hn.symm.trans hx)
    simp only [map_add, map_sub, map_mul, map_pow] at this; linarith
  have hle_c : ∀ {k t : ℝ}, 0 < k → k * t ^ 2 ≤ |ψr c| → |t| ≤ 1 + k⁻¹ * |ψr c| := fun {k t} hk hkt ↦ by
    by_cases ht : |t| ≤ 1
    · linarith [mul_nonneg (inv_nonneg.mpr hk.le) (abs_nonneg (ψr c))]
    · have h1 : 1 < |t| := lt_of_not_ge ht
      have h2 : |t| ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
      have h3 : t ^ 2 ≤ k⁻¹ * |ψr c| := (le_inv_mul_iff₀ hk).mpr hkt
      linarith
  have h0 : 0 ≤ (-ψr D.a) * ψr x.imI ^ 2 := mul_nonneg (neg_pos.mpr ha).le (sq_nonneg _)
  have h1 : 0 ≤ (-ψr D.b) * ψr x.imJ ^ 2 := mul_nonneg (neg_pos.mpr hb).le (sq_nonneg _)
  have h2 : 0 ≤ (-ψr D.a) * (-ψr D.b) * ψr x.imK ^ 2 := mul_nonneg (mul_pos (neg_pos.mpr ha) (neg_pos.mpr hb)).le (sq_nonneg _)
  have h3 : 0 ≤ ψr x.re ^ 2 := sq_nonneg _
  have hre := hle_c (k := 1) (t := ψr x.re) one_pos (by linarith [le_abs_self (ψr c)])
  have hi := hle_c (k := -ψr D.a) (t := ψr x.imI) (neg_pos.mpr ha) (by linarith [le_abs_self (ψr c)])
  have hj := hle_c (k := -ψr D.b) (t := ψr x.imJ) (neg_pos.mpr hb) (by linarith [le_abs_self (ψr c)])
  have hk := hle_c (k := (-ψr D.a) * (-ψr D.b)) (t := ψr x.imK) (mul_pos (neg_pos.mpr ha) (neg_pos.mpr hb)) (by linarith [le_abs_self (ψr c)])
  have hsingle (v : ℝ) (hv : v ≤ fB τ) : v ≤ B := hv.trans (Finset.single_le_sum hfB_nn (Finset.mem_univ τ))
  have ha_nn : 0 ≤ (-ψr D.a)⁻¹ * |ψr c| := mul_nonneg (inv_nonneg.mpr (neg_pos.mpr ha).le) (abs_nonneg _)
  have hb_nn : 0 ≤ (-ψr D.b)⁻¹ * |ψr c| := mul_nonneg (inv_nonneg.mpr (neg_pos.mpr hb).le) (abs_nonneg _)
  have hab_nn : 0 ≤ ((-ψr D.a) * (-ψr D.b))⁻¹ * |ψr c| :=
    mul_nonneg (inv_nonneg.mpr (mul_pos (neg_pos.mpr ha) (neg_pos.mpr hb)).le) (abs_nonneg _)
  have hc_nn : 0 ≤ |ψr c| := abs_nonneg _
  rw [hψ, hψ, hψ, hψ]
  dsimp only [fB, ψr] at hsingle
  exact ⟨hsingle _ (by linarith), hsingle _ (by linarith), hsingle _ (by linarith), hsingle _ (by linarith)⟩

lemma volumeAux_locCompactModCenter_trace_sq_div_det_le_one (D : QuatAlg F)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (γ : D.Carrierˣ) (hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val)
    (u : New.FinPlace F) {M : GL (Fin 2) (New.LocField u)}
    (hM : M ∈ locCompactModCenter (Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb γ)))) :
    Valued.v (M.val.trace ^ 2 / M.val.det) ≤ 1 := by
  have hsq := volumeAux_quatImSq_ne_of_reg hreg
  let Ku := New.LocField u; let R := New.LocInt u; let M2 := Matrix (Fin 2) (Fin 2) Ku
  let γ_u := Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb γ))
  let f := algebraMap F Ku
  have h2_Ku : (2 : Ku) ≠ 0 := by simp
  have hsq_u : f D.a * (quatMap f γ.val).imI ^ 2 + f D.b * (quatMap f γ.val).imJ ^ 2 -
      f D.a * f D.b * (quatMap f γ.val).imK ^ 2 ≠ 0 := by
    have heq : f (D.a * γ.val.imI ^ 2 + D.b * γ.val.imJ ^ 2 - D.a * D.b * γ.val.imK ^ 2) =
        f D.a * (quatMap f γ.val).imI ^ 2 + f D.b * (quatMap f γ.val).imJ ^ 2 -
        f D.a * f D.b * (quatMap f γ.val).imK ^ 2 := by simp [quatMap]
    rw [← heq]; exact (map_ne_zero_iff f f.injective).mpr hsq
  have hcomm_loc : ∀ X Y : M2, X * γ_u.val = γ_u.val * X → Y * γ_u.val = γ_u.val * Y → X * Y = Y * X :=
    fun X Y hX hY ↦ by
      have hγu : γ_u.val = φ u (quatMap f γ.val) := rfl
      apply (φ u).symm.injective; rw [map_mul, map_mul]
      refine volumeAux_commute_of_commute_quat h2_Ku ((map_ne_zero_iff f f.injective).mpr D.ha)
        ((map_ne_zero_iff f f.injective).mpr D.hb) hsq_u ?_ ?_
      · have hX' := congrArg (φ u).symm hX
        rwa [map_mul, map_mul, hγu, (φ u).symm_apply_apply] at hX'
      · have hY' := congrArg (φ u).symm hY
        rwa [map_mul, map_mul, hγu, (φ u).symm_apply_apply] at hY'
  let C_u : Subalgebra R M2 :=
    { carrier := {X | X * γ_u.val = γ_u.val * X}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        change a * b * γ_u.val = γ_u.val * (a * b)
        rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        have ha' : a * γ_u.val = γ_u.val * a := ha
        have hb' : b * γ_u.val = γ_u.val * b := hb
        change (a + b) * γ_u.val = γ_u.val * (a + b)
        rw [add_mul, mul_add, ha', hb']
      algebraMap_mem' := fun r ↦ by
        change algebraMap R M2 r * γ_u.val = γ_u.val * algebraMap R M2 r
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] }
  let hRingC : Ring C_u := inferInstance
  let : CommRing C_u := { hRingC with mul_comm := fun a b ↦ Subtype.ext (hcomm_loc a.1 b.1 a.2 b.2) }
  have hcomm_cent : ∀ t : GL (Fin 2) Ku, t ∈ locCentralizer γ_u → t.val * γ_u.val = γ_u.val * t.val := by
    intro t ht
    have ht' := congrArg Units.val (show t⁻¹ * γ_u * t = γ_u from ht)
    have hti : t.val * (t⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc t.val * γ_u.val = t.val * ((t⁻¹).val * γ_u.val * t.val) := by simpa using congrArg (t.val * ·) ht'.symm
      _ = (t.val * (t⁻¹).val) * γ_u.val * t.val := by simp [mul_assoc]
      _ = γ_u.val * t.val := by rw [hti, one_mul]
  have h_int_C : ∀ X : C_u, Valued.v X.1.trace ≤ 1 → Valued.v X.1.det ≤ 1 → IsIntegral R X := by
    intro X htr hdt
    let trR : R := ⟨X.1.trace, New.mem_LocInt.mpr htr⟩
    let dtR : R := ⟨X.1.det, New.mem_LocInt.mpr hdt⟩
    let q : Polynomial R := Polynomial.X ^ 2 - (Polynomial.C trR * Polynomial.X - Polynomial.C dtR)
    have hlt : (Polynomial.C trR * Polynomial.X - Polynomial.C dtR).degree < (Polynomial.X ^ 2 : Polynomial R).degree :=
      (Polynomial.degree_sub_le _ _).trans_lt (max_lt
        ((Polynomial.degree_C_mul_X_le _).trans_lt (by simp)) (Polynomial.degree_C_le.trans_lt (by simp)))
    refine ⟨q, (Polynomial.monic_X_pow 2).sub_of_left hlt, Subtype.ext ?_⟩
    change C_u.val (q.aeval X) = 0
    rw [← Polynomial.aeval_algHom_apply]
    have hcp := X.1.aeval_self_charpoly; rw [Matrix.charpoly_fin_two] at hcp
    simp only [map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hcp
    simp only [q, map_sub, map_pow, Polynomial.aeval_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Subalgebra.coe_val]
    rw [sub_sub_eq_add_sub]
    have hsm : ∀ (r : R) (Y : M2), r • Y = (r : Ku) • Y := fun r Y ↦ by ext i j; rfl
    rw [hsm trR, hsm dtR, ← sub_add_eq_add_sub]
    exact hcp
  have hdet_ne : ∀ t : GL (Fin 2) Ku, t.val.det ≠ 0 := fun t h0 ↦ by
    have hm := congrArg Matrix.det (show t.val * (t⁻¹).val = 1 by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at hm; exact zero_ne_one hm
  have h2_le : Valued.v (2 : Ku) ≤ 1 := New.mem_LocInt.mp (natCast_mem R 2)
  let u_t (t : GL (Fin 2) Ku) (ht : t ∈ locCentralizer γ_u) : C_u :=
    ⟨(t.val.det)⁻¹ • (t.val ^ 2), by
      have hc := hcomm_cent t ht
      change ((t.val.det)⁻¹ • (t.val ^ 2)) * γ_u.val = γ_u.val * ((t.val.det)⁻¹ • (t.val ^ 2))
      rw [sq, smul_mul_assoc, mul_smul_comm, mul_assoc, hc, ← mul_assoc, hc, mul_assoc]⟩
  have hu_tr : ∀ t ht, (u_t t ht).1.trace = t.val.trace ^ 2 / t.val.det - 2 := fun t ht ↦ by
    have hcp := t.val.aeval_self_charpoly; rw [Matrix.charpoly_fin_two] at hcp
    have heq : t.val ^ 2 = t.val.trace • t.val - t.val.det • 1 := eq_of_sub_eq_zero <| by
      rw [sub_sub_eq_add_sub, add_sub_right_comm]; simpa [Algebra.algebraMap_eq_smul_one] using hcp
    rw [show (u_t t ht).1 = (t.val.det)⁻¹ • (t.val ^ 2) from rfl, heq, Matrix.trace_smul,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat]
    field_simp [hdet_ne t]
  have hu_dt : ∀ t ht, (u_t t ht).1.det = 1 := fun t ht ↦ by
    rw [show (u_t t ht).1 = (t.val.det)⁻¹ • (t.val ^ 2) from rfl, Matrix.det_smul, Matrix.det_pow,
      Fintype.card_fin]
    field_simp [hdet_ne t]
  let G_u : Subgroup (GL (Fin 2) Ku) :=
    { carrier := {t | t ∈ locCentralizer γ_u ∧ Valued.v (t.val.trace ^ 2 / t.val.det) ≤ 1}
      one_mem' := ⟨one_mem _, by simpa using pow_le_one' h2_le 2⟩
      mul_mem' := by
        rintro a b ⟨ha, ha_bd⟩ ⟨hb, hb_bd⟩
        refine ⟨mul_mem ha hb, ?_⟩
        have htra : Valued.v (u_t a ha).1.trace ≤ 1 := by
          rw [hu_tr a ha]; exact (Valuation.map_sub _ _ _).trans (max_le ha_bd h2_le)
        have htrb : Valued.v (u_t b hb).1.trace ≤ 1 := by
          rw [hu_tr b hb]; exact (Valuation.map_sub _ _ _).trans (max_le hb_bd h2_le)
        have hint := (h_int_C (u_t a ha) htra (by rw [hu_dt a ha]; simp)).mul
          (h_int_C (u_t b hb) htrb (by rw [hu_dt b hb]; simp))
        have heq_mul : u_t (a * b) (mul_mem ha hb) = u_t a ha * u_t b hb := by
          apply Subtype.ext
          change ((a * b).val.det)⁻¹ • ((a * b).val ^ 2) =
            ((a.val.det)⁻¹ • (a.val ^ 2)) * ((b.val.det)⁻¹ • (b.val ^ 2))
          have hcab : a.val * b.val = b.val * a.val := hcomm_loc _ _ (hcomm_cent a ha) (hcomm_cent b hb)
          rw [Units.val_mul, Matrix.det_mul, mul_inv, sq, sq, sq, smul_mul_smul_comm]
          congr 1
          calc (a.val * b.val) * (a.val * b.val) = a.val * (b.val * a.val) * b.val := by simp [mul_assoc]
            _ = a.val * (a.val * b.val) * b.val := by rw [hcab]
            _ = (a.val * a.val) * (b.val * b.val) := by simp [mul_assoc]
        rw [← heq_mul] at hint
        have htr_ab := (volumeAux_trace_det_mem_locInt_of_isIntegral (hint.map C_u.val)).1
        change Valued.v (u_t (a * b) (mul_mem ha hb)).1.trace ≤ 1 at htr_ab
        rw [hu_tr (a * b) (mul_mem ha hb)] at htr_ab
        have hsum : (a * b).val.trace ^ 2 / (a * b).val.det = ((a * b).val.trace ^ 2 / (a * b).val.det - 2) + 2 := by ring
        rw [hsum]; exact (Valuation.map_add _ _ _).trans (max_le htr_ab h2_le)
      inv_mem' := by
        rintro a ⟨ha, ha_bd⟩
        refine ⟨inv_mem ha, ?_⟩
        have hinv : (a⁻¹).val = (a.val.det)⁻¹ • a.val.adjugate := by
          have h1 : a.val * ((a.val.det)⁻¹ • a.val.adjugate) = 1 := by
            rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ (hdet_ne a), one_smul]
          calc (a⁻¹).val = ((a⁻¹).val * a.val) * ((a.val.det)⁻¹ • a.val.adjugate) := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
            _ = _ := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
        have hadj_tr : a.val.adjugate.trace = a.val.trace := by
          simp [Matrix.adjugate_fin_two, Matrix.trace, Fin.sum_univ_two, add_comm]
        have hm : (a⁻¹).val.det * a.val.det = 1 := by
          rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
        have htr_inv : (a⁻¹).val.trace = (a.val.det)⁻¹ * a.val.trace := by
          rw [hinv, Matrix.trace_smul, smul_eq_mul, hadj_tr]
        have hdt_inv : (a⁻¹).val.det = (a.val.det)⁻¹ := eq_inv_of_mul_eq_one_left hm
        rw [htr_inv, hdt_inv]
        convert ha_bd using 2; field_simp [hdet_ne a] }
  have hle : locCompactModCenter γ_u ≤ G_u := sup_le
    (by rintro _ ⟨⟨z, rfl⟩, hcent⟩
        refine ⟨hcent, ?_⟩
        have htr : (Matrix.GeneralLinearGroup.scalar (Fin 2) z).val.trace = 2 * z.val := by
          simp [Matrix.GeneralLinearGroup.scalar, Matrix.trace]
        have hdt : (Matrix.GeneralLinearGroup.scalar (Fin 2) z).val.det = z.val ^ 2 := by
          simp [Matrix.GeneralLinearGroup.scalar, pow_two]
        rw [htr, hdt, mul_pow, show (2 : Ku) ^ 2 * z.val ^ 2 / z.val ^ 2 = 4 from by
          field_simp [z.ne_zero]; norm_num]
        simpa using New.mem_LocInt.mp (natCast_mem R 4))
    (by rw [Subgroup.closure_le]; rintro t ⟨ht, htr, hdt⟩; exact ⟨ht, by
      rw [div_eq_mul_inv, Valuation.map_mul, Valuation.map_pow, map_inv₀, hdt, inv_one, mul_one]
      exact pow_le_one' htr 2⟩)
  exact (hle hM).2

end OrbitalVolumeAux2
end Lib.HilbertGalois.BaseChange
