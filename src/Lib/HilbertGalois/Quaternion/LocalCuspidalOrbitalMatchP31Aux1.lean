module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP20
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP30
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP13
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP28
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
section EllMatch

omit [NumberField.IsTotallyReal F] in
lemma ell_match_conj_companion (v₀ : New.FinPlace F) {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    (θ : K₂ˣ →* ℂˣ) (γ : GL (Fin 2) (New.LocField v₀))
    (hell : ∀ r₁ r₂ : New.LocField v₀,
      ¬ ((γ : Matrix (Fin 2) (Fin 2) (New.LocField v₀)).trace = r₁ + r₂ ∧
         (γ.det : New.LocField v₀) = r₁ * r₂)) :
    let K := New.LocField v₀
    let t : K := (γ : Matrix (Fin 2) (Fin 2) K).trace
    let d : K := (γ.det : K)
    let C : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, t] (by
      rw [Matrix.det_fin_two]; simpa [d] using γ.det.ne_zero)
    localGL2TreeOrbitalFn v₀ (localGL2Depth0TestFn v₀ K₂ θ) γ =
      localGL2TreeOrbitalFn v₀ (localGL2Depth0TestFn v₀ K₂ θ) C := by
  intro K t d C
  let G := GL (Fin 2) K
  let Kt := K_tree v₀
  let f_GL2 := localGL2Depth0TestFn v₀ K₂ θ
  obtain ⟨P, hP⟩ := ell_conj_companion v₀ γ hell
  have hC_eq : P⁻¹ * γ * P = C := hP.trans (Units.ext rfl)
  let eP : G ⧸ Kt ≃ G ⧸ Kt :=
    { toFun := fun q => Quotient.liftOn' q (fun g => QuotientGroup.mk (P * g)) fun g₁ g₂ hg => by
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply] at hg ⊢
        simpa [mul_assoc] using hg
      invFun := fun q => Quotient.liftOn' q (fun g => QuotientGroup.mk (P⁻¹ * g)) fun g₁ g₂ hg => by
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply] at hg ⊢
        simpa [mul_assoc] using hg
      left_inv := fun q => by
        induction q using Quotient.inductionOn' with | h g =>
        change QuotientGroup.mk (P⁻¹ * (P * g)) = QuotientGroup.mk g
        simp
      right_inv := fun q => by
        induction q using Quotient.inductionOn' with | h g =>
        change QuotientGroup.mk (P * (P⁻¹ * g)) = QuotientGroup.mk g
        simp }
  change (∑' q : G ⧸ Kt, f_GL2 (q.out⁻¹ * γ * q.out)) =
    ∑' q : G ⧸ Kt, f_GL2 (q.out⁻¹ * C * q.out)
  rw [← Equiv.tsum_eq eP]
  refine tsum_congr fun q => ?_
  have hk_mem : (P * q.out)⁻¹ * (eP q).out ∈ Kt := by
    apply QuotientGroup.eq.mp
    rw [QuotientGroup.out_eq' (eP q)]
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rfl
  have hconj : (eP q).out⁻¹ * γ * (eP q).out =
      ((P * q.out)⁻¹ * (eP q).out)⁻¹ * (q.out⁻¹ * C * q.out) * ((P * q.out)⁻¹ * (eP q).out) := by
    rw [← hC_eq]; group
  rw [hconj]
  exact localGL2Depth0TestFn_conj_K_tree v₀ hdeg θ hk_mem _

omit [NumberField.IsTotallyReal F] in
lemma ell_match_not_int (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (hmax : D.IsMaximalOrder 𝒪) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    {K₂ : Type} [Field K₂] [Algebra (New.ResField v₀) K₂]
    (θ : K₂ˣ →* ℂˣ)
    (γ : GL (Fin 2) (New.LocField v₀)) (δ : (D.atFinPlace v₀)ˣ)
    (htrd : quatTrd δ.val = (γ : Matrix (Fin 2) (Fin 2) (New.LocField v₀)).trace)
    (hnrd : quatNrd δ.val = (γ.det : New.LocField v₀))
    (h_not_int : ¬ (Valued.v (γ.det : New.LocField v₀) = 1 ∧
      Valued.v (γ : Matrix (Fin 2) (Fin 2) (New.LocField v₀)).trace ≤ 1)) :
    let K := New.LocField v₀
    let t : K := (γ : Matrix (Fin 2) (Fin 2) K).trace
    let d : K := (γ.det : K)
    let C : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, t] (by
      rw [Matrix.det_fin_two]; simpa [d] using γ.det.ne_zero)
    localGL2TreeOrbitalFn v₀ (localGL2Depth0TestFn v₀ K₂ θ) C = 0 ∧
      δ ∉ divOrderUnits D 𝒪 v₀ := by
  intro K t d C
  let G := GL (Fin 2) K
  let Kt := K_tree v₀
  let f_GL2 := localGL2Depth0TestFn v₀ K₂ θ
  have hd_ne : d ≠ 0 := γ.det.ne_zero
  constructor
  · change (∑' q : G ⧸ Kt, f_GL2 (q.out⁻¹ * C * q.out)) = 0
    have h0 (q : G ⧸ Kt) : f_GL2 (q.out⁻¹ * C * q.out) = 0 := by
      by_contra hnz
      have hmem := New.mem_intGL.mp (localGL2Depth0TestFn_supp v₀ θ _ hnz)
      apply h_not_int
      have hC_det : (C.det : K) = d := by
        change C.1.det = d; rw [Matrix.det_fin_two]; simp [C]
      have hC_tr : (C : Matrix (Fin 2) (Fin 2) K).trace = t := by
        simp [C, Matrix.trace, Fin.sum_univ_two]
      have hdet_eq : ((q.out⁻¹ * C * q.out).det : K) = d := by
        simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, hC_det]
        rw [mul_assoc, mul_left_comm (q.out.det.1⁻¹), inv_mul_cancel₀ q.out.det.ne_zero, mul_one]
      have hdet_inv : (((q.out⁻¹ * C * q.out)⁻¹).det : K) = d⁻¹ := by
        rw [map_inv, Units.val_inv_eq_inv_val, hdet_eq]
      have hdet_le : Valued.v d ≤ 1 := by
        rw [← hdet_eq]
        change Valued.v ((q.out⁻¹ * C * q.out).1.det) ≤ 1
        rw [Matrix.det_fin_two]
        exact (Valuation.map_sub _ _ _).trans (max_le
          (by rw [map_mul]; exact mul_le_one' (hmem.1 0 0) (hmem.1 1 1))
          (by rw [map_mul]; exact mul_le_one' (hmem.1 0 1) (hmem.1 1 0)))
      have hdinv_le : Valued.v d⁻¹ ≤ 1 := by
        rw [← hdet_inv]
        change Valued.v (((q.out⁻¹ * C * q.out)⁻¹).1.det) ≤ 1
        rw [Matrix.det_fin_two]
        exact (Valuation.map_sub _ _ _).trans (max_le
          (by rw [map_mul]; exact mul_le_one' (hmem.2 0 0) (hmem.2 1 1))
          (by rw [map_mul]; exact mul_le_one' (hmem.2 0 1) (hmem.2 1 0)))
      have hd1 : Valued.v d = 1 := by
        refine le_antisymm hdet_le ?_
        calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (d * d⁻¹) := by rw [mul_inv_cancel₀ hd_ne, map_one]
          _ = Valued.v d * Valued.v d⁻¹ := map_mul _ _ _
          _ ≤ Valued.v d * 1 := mul_le_mul_of_nonneg_left hdinv_le zero_le
          _ = Valued.v d := mul_one _
      have htr_eq : (q.out⁻¹ * C * q.out : Matrix (Fin 2) (Fin 2) K).trace = t := by
        rw [Matrix.trace_mul_cycle, Units.mul_inv, one_mul, hC_tr]
      have htr_le : Valued.v t ≤ 1 := by
        rw [← htr_eq, Matrix.trace, Fin.sum_univ_two]
        exact (Valuation.map_add _ _ _).trans (max_le (hmem.1 0 0) (hmem.1 1 1))
      exact ⟨hd1, htr_le⟩
    simp_rw [h0, tsum_zero]
  · intro hδ
    have hS_eq' : D.localOrder 𝒪 v₀ = divMaxOrderSubring D v₀ hram :=
      localOrder_maximal_eq_valLeOne D 𝒪 hmax v₀ hram
    have hδ' : δ.1 ∈ divMaxOrderSubring D v₀ hram ∧ δ.inv ∈ divMaxOrderSubring D v₀ hram :=
      ⟨hS_eq' ▸ hδ.1, hS_eq' ▸ hδ.2⟩
    have h1 : Valued.v (quatNrd δ.1) ≤ 1 := hδ'.1
    have h2 : Valued.v (quatNrd δ.inv) ≤ 1 := hδ'.2
    have hd_inv : quatNrd δ.inv = d⁻¹ := by
      have hm : quatNrd δ.1 * quatNrd δ.inv = 1 := by rw [← map_mul, δ.val_inv, map_one]
      rw [hnrd] at hm
      exact eq_inv_of_mul_eq_one_right hm
    rw [hnrd] at h1
    rw [hd_inv] at h2
    have hd1 : Valued.v d = 1 := by
      refine le_antisymm h1 ?_
      calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (d * d⁻¹) := by rw [mul_inv_cancel₀ hd_ne, map_one]
        _ = Valued.v d * Valued.v d⁻¹ := map_mul _ _ _
        _ ≤ Valued.v d * 1 := mul_le_mul_of_nonneg_left h2 zero_le
        _ = Valued.v d := mul_one _
    have ht_le : Valued.v t ≤ 1 := by
      change Valued.v (γ : Matrix (Fin 2) (Fin 2) K).trace ≤ 1
      rw [← htrd]
      exact quatNrd_le_one_imp_quatTrd_le_one D v₀ hram (by rwa [hnrd])
    exact h_not_int ⟨hd1, ht_le⟩

omit [NumberField.IsTotallyReal F] in
lemma ell_match_conj_C (v₀ : New.FinPlace F) {t d : New.LocField v₀} (hd_ne : d ≠ 0)
    (m : ℤ) (y : New.LocField v₀) :
    let K := New.LocField v₀
    let ϖ : K := New.uniformizer v₀
    let C : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, t] (by
      rw [Matrix.det_fin_two]; simpa using hd_ne)
    ((aMat v₀ m y)⁻¹ * C * aMat v₀ m y).1 =
      !![-y, -(ϖ ^ (-m) * (y ^ 2 + t * y + d)); ϖ ^ m, y + t] := by
  intro K ϖ C
  have hϖ_val : Valued.v ϖ = WithZero.exp (-1) := New.v_uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := fun h0 => by rw [h0, map_zero] at hϖ_val; exact absurd hϖ_val WithZero.exp_ne_zero.symm
  dsimp only [aMat]
  rw [upperMat_inv, _root_.Units.val_mul, _root_.Units.val_mul]
  refine Matrix.ext fun i j => ?_
  have hinv_m : (ϖ ^ m)⁻¹ = ϖ ^ (-m) := (_root_.zpow_neg ϖ m).symm
  have hC_val : C.1 = !![0, -d; 1, t] := rfl
  rw [hC_val]
  fin_cases i <;> fin_cases j <;>
    simp [upperMat, Matrix.mul_apply, Fin.sum_univ_two]
  · have hne : ϖ ^ m ≠ 0 := zpow_ne_zero m hϖ_ne
    rw [mul_comm _ y, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  · rw [hinv_m]; ring
  · ring

omit [NumberField.IsTotallyReal F] in
lemma ell_match_mem_iff (v₀ : New.FinPlace F) {t d : New.LocField v₀}
    (ht_le : Valued.v t ≤ 1) (hd_val : Valued.v d = 1) (hd_ne : d ≠ 0)
    (m : ℕ) (y : New.LocInt v₀) :
    let K := New.LocField v₀
    let C : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, t] (by
      rw [Matrix.det_fin_two]; simpa using hd_ne)
    (aMat v₀ (m : ℤ) y.1)⁻¹ * C * aMat v₀ (m : ℤ) y.1 ∈ New.localIntGL (Fin 2) v₀ ↔
      Valued.v (y.1 ^ 2 + t * y.1 + d) ≤ WithZero.exp (-(m : ℤ)) := by
  intro K C
  let ϖ : K := New.uniformizer v₀
  have hϖ_val : Valued.v (New.uniformizer v₀ : K) = WithZero.exp (-1) := New.v_uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := fun h0 => by
    dsimp only [ϖ] at h0; rw [h0, map_zero] at hϖ_val; exact absurd hϖ_val WithZero.exp_ne_zero.symm
  have hd_inv_val : Valued.v d⁻¹ = 1 := by rw [map_inv₀, hd_val, inv_one]
  have hdet_C_conj : (((aMat v₀ (m : ℤ) y.1)⁻¹ * C * aMat v₀ (m : ℤ) y.1).det : K) = d := by
    change ((aMat v₀ (m : ℤ) y.1)⁻¹ * C * aMat v₀ (m : ℤ) y.1).1.det = d
    rw [ell_match_conj_C v₀ hd_ne, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hm_mul : ϖ ^ (-(m : ℤ)) * ϖ ^ (m : ℤ) = 1 := by
      rw [← zpow_add₀ hϖ_ne, neg_add_cancel, zpow_zero]
    calc -y.1 * (y.1 + t) - -(ϖ ^ (-(m : ℤ)) * (y.1 ^ 2 + t * y.1 + d)) * ϖ ^ (m : ℤ)
        = -y.1 * (y.1 + t) + (ϖ ^ (-(m : ℤ)) * ϖ ^ (m : ℤ)) * (y.1 ^ 2 + t * y.1 + d) := by ring
      _ = d := by rw [hm_mul]; ring
  rw [New.mem_intGL]
  constructor
  · rintro ⟨h1, _⟩
    have h01 : Valued.v (((aMat v₀ (m : ℤ) y.1)⁻¹ * C * aMat v₀ (m : ℤ) y.1).1 0 1) ≤ 1 :=
      New.mem_LocInt.mp (h1 0 1)
    rw [ell_match_conj_C v₀ hd_ne] at h01
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Valuation.map_neg, map_mul, map_zpow₀, hϖ_val, withZero_exp_zpow,
      show -(m : ℤ) * -1 = (m : ℤ) from by ring] at h01
    calc Valued.v (y.1 ^ 2 + t * y.1 + d) =
          WithZero.exp (-(m : ℤ)) * (WithZero.exp (m : ℤ) * Valued.v (y.1 ^ 2 + t * y.1 + d)) := by
          rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
      _ ≤ WithZero.exp (-(m : ℤ)) * 1 := mul_le_mul_of_nonneg_left h01 zero_le
      _ = WithZero.exp (-(m : ℤ)) := mul_one _
  · intro hQ_le
    have hy_le : Valued.v (y : K) ≤ 1 := New.mem_LocInt.mp y.2
    have h00 : Valued.v (-y.1) ≤ 1 := by rwa [Valuation.map_neg]
    have h10 : Valued.v (ϖ ^ (m : ℤ)) ≤ 1 := by
      rw [map_zpow₀, hϖ_val, withZero_exp_zpow]; exact WithZero.exp_le_exp.mpr (by omega)
    have h11 : Valued.v (y.1 + t) ≤ 1 := (Valuation.map_add _ _ _).trans (max_le hy_le ht_le)
    have h01 : Valued.v (-(ϖ ^ (-(m : ℤ)) * (y.1 ^ 2 + t * y.1 + d))) ≤ 1 := by
      rw [Valuation.map_neg, map_mul, map_zpow₀, hϖ_val, withZero_exp_zpow,
        show -(m : ℤ) * -1 = (m : ℤ) from by ring]
      calc WithZero.exp (m : ℤ) * Valued.v (y.1 ^ 2 + t * y.1 + d)
          ≤ WithZero.exp (m : ℤ) * WithZero.exp (-(m : ℤ)) := mul_le_mul_of_nonneg_left hQ_le zero_le
        _ = 1 := by rw [← WithZero.exp_add]; simp
    have h_inv_entry : ∀ i j : Fin 2,
        Valued.v ((((aMat v₀ (m : ℤ) y.1)⁻¹ * C * aMat v₀ (m : ℤ) y.1)⁻¹).1 i j) ≤ 1 := by
      have hM_inv : (((aMat v₀ (m : ℤ) y.1)⁻¹ * C * aMat v₀ (m : ℤ) y.1)⁻¹).1 =
          d⁻¹ • Matrix.adjugate (((aMat v₀ (m : ℤ) y.1)⁻¹ * C * aMat v₀ (m : ℤ) y.1).1) := by
        rw [← hdet_C_conj]
        have h1 := (Matrix.inv_eq_right_inv (Units.mul_inv ((aMat v₀ (m : ℤ) y.1)⁻¹ * C * aMat v₀ (m : ℤ) y.1))).symm
        rw [h1, Matrix.inv_def, Ring.inverse_eq_inv', GeneralLinearGroup.val_det_apply]
      intro i j
      rw [hM_inv, Matrix.smul_apply, smul_eq_mul, map_mul, hd_inv_val, one_mul,
        ell_match_conj_C v₀ hd_ne, Matrix.adjugate_fin_two]
      fin_cases i <;> fin_cases j <;> dsimp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact h11
      · rwa [Valuation.map_neg]
      · rwa [Valuation.map_neg]
      · exact h00
    constructor
    · intro i j; exact New.mem_LocInt.mpr (by rw [ell_match_conj_C v₀ hd_ne]; fin_cases i <;> fin_cases j <;> assumption)
    · intro i j; exact New.mem_LocInt.mpr (h_inv_entry i j)

end EllMatch

end Lib.HilbertGalois.LCO
