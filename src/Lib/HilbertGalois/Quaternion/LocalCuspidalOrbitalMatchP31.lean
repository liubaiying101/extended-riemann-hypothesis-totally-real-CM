module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP19
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP31Aux3
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP02
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP13
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP27
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP29
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP30
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP31Aux1
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP31Aux2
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
lemma localGL2Depth0TestFn_ell_match (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (hmax : D.IsMaximalOrder 𝒪) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    {K₂ : Type} [Field K₂] [Algebra (New.ResField v₀) K₂]
    (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    (e_res : let _ := (instDivResField_nontrivial_domain D v₀ hram).1
      let _ := (instDivResField_nontrivial_domain D v₀ hram).2
      have _ := (exists_div_uniformizer_and_res_field D v₀ hram).choose_spec.2.1
      let _ := Fintype.ofFinite (DivResField D v₀ hram)
      let _ : DivisionRing (DivResField D v₀ hram) := Fintype.divisionRingOfIsDomain _
      let _ : Field (DivResField D v₀ hram) := Finite.divisionRing_to_field _
      let _ : Algebra (New.ResField v₀) (DivResField D v₀ hram) :=
        RingHom.toAlgebra (resToDivResRingHom D v₀ hram)
      DivResField D v₀ hram ≃ₐ[New.ResField v₀] K₂)
    (θ : K₂ˣ →* ℂˣ)
    (γ : GL (Fin 2) (New.LocField v₀)) (δ : (D.atFinPlace v₀)ˣ)
    (hell : ∀ r₁ r₂ : New.LocField v₀,
      ¬ ((γ : Matrix (Fin 2) (Fin 2) (New.LocField v₀)).trace = r₁ + r₂ ∧
         (γ.det : New.LocField v₀) = r₁ * r₂))
    (htrd : quatTrd δ.val = (γ : Matrix (Fin 2) (Fin 2) (New.LocField v₀)).trace)
    (hnrd : quatNrd δ.val = (γ.det : New.LocField v₀)) :
    localGL2TreeOrbitalFn v₀ (localGL2Depth0TestFn v₀ K₂ θ) γ =
      -localDivTreeOrbitalFn D 𝒪 v₀ (localDivDepth0TestFn D 𝒪 hmax v₀ hram e_res θ) δ := by
  classical
  let K := New.LocField v₀
  let R := New.LocInt v₀
  let k := New.ResField v₀
  let G := GL (Fin 2) K
  let Kt := K_tree v₀
  let f_GL2 := localGL2Depth0TestFn v₀ K₂ θ
  let f_Div := localDivDepth0TestFn D 𝒪 hmax v₀ hram e_res θ
  let _ := (instDivResField_nontrivial_domain D v₀ hram).1
  let _ := (instDivResField_nontrivial_domain D v₀ hram).2
  have _ := (exists_div_uniformizer_and_res_field D v₀ hram).choose_spec.2.1
  let _ := Fintype.ofFinite (DivResField D v₀ hram)
  let _ : DivisionRing (DivResField D v₀ hram) := Fintype.divisionRingOfIsDomain _
  let _ : Field (DivResField D v₀ hram) := Finite.divisionRing_to_field _
  let _ : Algebra k (DivResField D v₀ hram) := RingHom.toAlgebra (resToDivResRingHom D v₀ hram)
  have _ : Finite k := New.instFiniteResField v₀
  have _ : Fintype k := Fintype.ofFinite k
  have _ : Module.Finite k K₂ := Module.finite_of_finrank_pos (by rw [hdeg]; norm_num)
  have _ : Finite K₂ := Module.finite_of_finite k
  have _ : Fintype K₂ := Fintype.ofFinite K₂
  have _ : Finite K₂ˣ := inferInstance
  let t : K := (γ : Matrix (Fin 2) (Fin 2) K).trace
  let d : K := (γ.det : K)
  have hd_ne : d ≠ 0 := γ.det.ne_zero
  let C : G := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, t] (by
    rw [Matrix.det_fin_two]; simpa [d] using hd_ne)
  have hP_eq : localGL2TreeOrbitalFn v₀ f_GL2 γ = localGL2TreeOrbitalFn v₀ f_GL2 C :=
    ell_match_conj_companion v₀ hdeg θ γ hell
  rw [hP_eq, localDivTreeOrbitalFn_eval D 𝒪 hmax v₀ hram hdeg e_res θ δ]
  by_cases h_int : Valued.v d = 1 ∧ Valued.v t ≤ 1
  swap
  · obtain ⟨hgl0, hδ_not⟩ := ell_match_not_int D 𝒪 hmax v₀ hram θ γ δ htrd hnrd h_int
    rw [hgl0, dite_eq_right_of_eq_false (eq_false hδ_not), neg_zero]
  obtain ⟨hd_val, ht_le⟩ := h_int
  have hS_eq : D.localOrder 𝒪 v₀ = divMaxOrderSubring D v₀ hram :=
    localOrder_maximal_eq_valLeOne D 𝒪 hmax v₀ hram
  have hd_inv_val : Valued.v d⁻¹ = 1 := by rw [map_inv₀, hd_val, inv_one]
  have hδ_mem : δ ∈ divOrderUnits D 𝒪 v₀ := by
    have hd_inv : quatNrd δ.inv = d⁻¹ := by
      have hm : quatNrd δ.1 * quatNrd δ.inv = 1 := by rw [← map_mul, δ.val_inv, map_one]
      rw [hnrd] at hm
      exact eq_inv_of_mul_eq_one_right hm
    have h1 : δ.1 ∈ divMaxOrderSubring D v₀ hram := show Valued.v (quatNrd δ.1) ≤ 1 by rw [hnrd]; exact hd_val.le
    have h2 : δ.inv ∈ divMaxOrderSubring D v₀ hram := show Valued.v (quatNrd δ.inv) ≤ 1 by rw [hd_inv]; exact hd_inv_val.le
    exact ⟨hS_eq.symm ▸ h1, hS_eq.symm ▸ h2⟩
  rw [dite_eq_left_of_eq_true (eq_true hδ_mem)]
  let ϖ : K := New.uniformizer v₀
  have hϖ_val : Valued.v ϖ = WithZero.exp (-1) := New.v_uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := fun h0 => by rw [h0, map_zero] at hϖ_val; exact absurd hϖ_val WithZero.exp_ne_zero.symm
  let Q (r : K) : K := r ^ 2 + t * r + d
  have h_mem_iff (m : ℕ) (y : R) :
      (aMat v₀ (m : ℤ) y.1)⁻¹ * C * aMat v₀ (m : ℤ) y.1 ∈ New.localIntGL (Fin 2) v₀ ↔
        Valued.v (Q y.1) ≤ WithZero.exp (-(m : ℤ)) :=
    ell_match_mem_iff v₀ ht_le hd_val hd_ne m y
  obtain ⟨hdisc_ne, hdisc_lb⟩ := elliptic_quad_lower_bound v₀ fun r₁ r₂ h => by
    apply hell r₁ r₂
    exact ⟨h.1, h.2⟩
  obtain ⟨t_disc, ht_disc⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hdisc_ne)
  let M_bd : ℕ := (-Multiplicative.toAdd t_disc).toNat + 1
  have hM_bd_lt : WithZero.exp (-(M_bd : ℤ)) < Valued.v (4 * d - t ^ 2) := by
    rw [← ht_disc, show (t_disc : WithZero (Multiplicative ℤ)) =
        WithZero.exp (Multiplicative.toAdd t_disc) from rfl, WithZero.exp_lt_exp]
    omega
  have : ∀ m : ℕ, Finite (R ⧸ locIntPowIdeal v₀ m) := fun m => (card_fin_locInt_mod_pi_pow v₀ m).1
  let : ∀ m : ℕ, Fintype (R ⧸ locIntPowIdeal v₀ m) := fun _ => Fintype.ofFinite _
  have hgl_sum_step1 :
      (∑' q : G ⧸ Kt, f_GL2 (q.out⁻¹ * C * q.out)) =
        ∑ m ∈ Finset.range (M_bd + 1),
          ∑ q : R ⧸ locIntPowIdeal v₀ m,
            f_GL2 ((aMat v₀ (m : ℤ) (q.out : K))⁻¹ * C * aMat v₀ (m : ℤ) (q.out : K)) :=
    ell_match_sum_step1 v₀ hdeg θ ht_le hd_val hd_ne M_bd hdisc_lb hM_bd_lt
  have hrep_indep (m : ℕ) (r₁ r₂ : R)
      (hr : (QuotientAddGroup.mk r₁ : R ⧸ locIntPowIdeal v₀ m) = QuotientAddGroup.mk r₂) :
      f_GL2 ((aMat v₀ (m : ℤ) (r₁ : K))⁻¹ * C * aMat v₀ (m : ℤ) (r₁ : K)) =
        f_GL2 ((aMat v₀ (m : ℤ) (r₂ : K))⁻¹ * C * aMat v₀ (m : ℤ) (r₂ : K)) :=
    ell_match_rep_indep v₀ hdeg θ hd_ne m r₁ r₂ hr
  let xS : divMaxOrderSubring D v₀ hram := ⟨δ.1, hS_eq ▸ hδ_mem.1⟩
  let xinvS : divMaxOrderSubring D v₀ hram := ⟨δ.inv, hS_eq ▸ hδ_mem.2⟩
  let xu : (DivResField D v₀ hram)ˣ := ⟨divResQuotRingHom D v₀ hram xS,
    divResQuotRingHom D v₀ hram xinvS,
    by rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext δ.val_inv),
    by rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext δ.inv_val)⟩
  let x_K2 : K₂ˣ := Units.map e_res.toMonoidHom xu
  let tR : R := ⟨t, New.mem_LocInt.mpr ht_le⟩
  let dR : Rˣ := Units.mk ⟨d, New.mem_LocInt.mpr hd_val.le⟩ ⟨d⁻¹, New.mem_LocInt.mpr hd_inv_val.le⟩
    (Subtype.ext (mul_inv_cancel₀ hd_ne)) (Subtype.ext (inv_mul_cancel₀ hd_ne))
  let t_res : k := IsLocalRing.residue R tR
  let d_res : k := IsLocalRing.residue R dR.1
  have h_quad_x : x_K2.1 ^ 2 - algebraMap k K₂ t_res * x_K2.1 + algebraMap k K₂ d_res = 0 := by
    have hD_rel := quat_sq_sub_trd_add_nrd D v₀ δ.1
    rw [htrd, hnrd] at hD_rel
    have htS : algebraMap K (D.atFinPlace v₀) (tR : K) ∈ divMaxOrderSubring D v₀ hram := by
      change Valued.v (quatNrd (algebraMap K (D.atFinPlace v₀) (tR : K))) ≤ 1
      rw [show quatNrd (algebraMap K (D.atFinPlace v₀) (tR : K)) = (tR : K) ^ 2 by
        rw [show algebraMap K (D.atFinPlace v₀) (tR : K) = ⟨(tR : K), 0, 0, 0⟩ from rfl]; simp [quatNrd, sq],
        map_pow]
      exact pow_le_one₀ zero_le (New.mem_LocInt.mp tR.2)
    have hdS : algebraMap K (D.atFinPlace v₀) (dR.1 : K) ∈ divMaxOrderSubring D v₀ hram := by
      change Valued.v (quatNrd (algebraMap K (D.atFinPlace v₀) (dR.1 : K))) ≤ 1
      rw [show quatNrd (algebraMap K (D.atFinPlace v₀) (dR.1 : K)) = (dR.1 : K) ^ 2 by
        rw [show algebraMap K (D.atFinPlace v₀) (dR.1 : K) = ⟨(dR.1 : K), 0, 0, 0⟩ from rfl]; simp [quatNrd, sq],
        map_pow]
      exact pow_le_one₀ zero_le (New.mem_LocInt.mp dR.1.2)
    have hS_rel : xS ^ 2 - ⟨algebraMap K (D.atFinPlace v₀) (tR : K), htS⟩ * xS +
        ⟨algebraMap K (D.atFinPlace v₀) (dR.1 : K), hdS⟩ = 0 := Subtype.ext hD_rel
    have hred := congrArg (fun z => e_res (divResQuotRingHom D v₀ hram z)) hS_rel
    simp only [map_zero, map_add, map_sub, map_pow, map_mul] at hred
    rw [← resToDivResRingHom_residue D v₀ hram tR htS,
      ← resToDivResRingHom_residue D v₀ hram dR.1 hdS] at hred
    have halg (c : k) : resToDivResRingHom D v₀ hram c = algebraMap k (DivResField D v₀ hram) c := rfl
    rw [halg, halg, e_res.commutes, e_res.commutes] at hred
    exact hred
  change (∑' q : G ⧸ Kt, f_GL2 (q.out⁻¹ * C * q.out)) =
    -(((θ x_K2)⁻¹ : ℂ) + ((θ (x_K2 ^ v₀.q))⁻¹ : ℂ))
  rw [hgl_sum_step1]
  by_cases hx_k : x_K2.1 ∈ Set.range (algebraMap k K₂)
  · obtain ⟨r_k, hr_k⟩ := hx_k
    have hr_k_pow : x_K2 ^ v₀.q = x_K2 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, ← hr_k, ← map_pow, res_pow_q])
    have hr_ne0 : r_k ≠ 0 := fun h0 => x_K2.ne_zero (by rw [← hr_k, h0, map_zero])
    let r_kU : kˣ := Units.mk0 r_k hr_ne0
    let α : ℂ := ((θ (Units.map (algebraMap k K₂).toMonoidHom r_kU))⁻¹ : ℂ)
    have hx_eq_α : -(((θ x_K2)⁻¹ : ℂ) + ((θ (x_K2 ^ v₀.q))⁻¹ : ℂ)) = -(2 * α) := by
      have hxU : x_K2 = Units.map (algebraMap k K₂).toMonoidHom r_kU := Units.ext hr_k.symm
      rw [hr_k_pow, hxU]; ring
    rw [hx_eq_α]
    obtain ⟨c_init, hc_init⟩ := IsLocalRing.residue_surjective r_k
    have hc_init_mem : algebraMap K (D.atFinPlace v₀) (c_init : K) ∈ divMaxOrderSubring D v₀ hram := by
      change Valued.v (quatNrd (algebraMap K (D.atFinPlace v₀) (c_init : K))) ≤ 1
      rw [show quatNrd (algebraMap K (D.atFinPlace v₀) (c_init : K)) = (c_init : K) ^ 2 by
        rw [show algebraMap K (D.atFinPlace v₀) (c_init : K) = ⟨(c_init : K), 0, 0, 0⟩ from rfl]
        simp [quatNrd, sq], map_pow]
      exact pow_le_one₀ zero_le (New.mem_LocInt.mp c_init.2)
    let z_D : divMaxOrderSubring D v₀ hram := xS - ⟨algebraMap K (D.atFinPlace v₀) (c_init : K), hc_init_mem⟩
    have hzD_lt : Valued.v (quatNrd z_D.1) < 1 := by
      have hz_I : z_D ∈ maxIdealDiv D v₀ hram := by
        rw [← QuotientAddGroup.eq_zero_iff]
        change divResQuotRingHom D v₀ hram z_D = 0
        apply e_res.injective
        rw [map_zero]
        dsimp only [z_D]
        rw [map_sub, map_sub, ← resToDivResRingHom_residue D v₀ hram c_init hc_init_mem]
        change x_K2.1 - e_res (algebraMap k (DivResField D v₀ hram) (IsLocalRing.residue R c_init)) = 0
        rw [e_res.commutes, hc_init, hr_k, sub_self]
      exact hz_I
    have ht_rk : t_res = 2 * r_k := by
      have hz_trd : Valued.v (quatTrd z_D.1) < 1 := quatNrd_lt_one_imp_quatTrd_lt_one D v₀ hram hzD_lt
      have htr_eq : quatTrd z_D.1 = t - 2 * (c_init : K) := by
        change quatTrd (δ.1 - algebraMap K (D.atFinPlace v₀) (c_init : K)) = _
        rw [map_sub, htrd]
        change t - quatTrd ⟨(c_init : K), 0, 0, 0⟩ = _
        simp [quatTrd]
      have htr_mem : (t - 2 * (c_init : K)) ∈ R := New.mem_LocInt.mpr (htr_eq ▸ hz_trd.le)
      have h0 : IsLocalRing.residue R ⟨t - 2 * (c_init : K), htr_mem⟩ = 0 :=
        (locInt_residue_eq_zero_iff v₀ _).mpr (by simpa [htr_eq] using hz_trd)
      have heq : (⟨t - 2 * (c_init : K), htr_mem⟩ : R) = tR - 2 * c_init := by
        apply Subtype.ext; change t - 2 * (c_init : K) = (tR : K) - 2 * (c_init : K); rfl
      rw [heq, map_sub, map_mul, map_ofNat, hc_init, sub_eq_zero] at h0
      exact h0
    have hd_rk : d_res = r_k ^ 2 := by
      have hQ_lt : Valued.v (Q (-c_init : R).1) < 1 := by
        have hq : quatNrd z_D.1 = Q (-c_init : R).1 := by
          change quatNrd (δ.1 - algebraMap K (D.atFinPlace v₀) (c_init : K)) = _
          rw [quatNrd_sub_algebraMap, htrd, hnrd]
          change (c_init : K) ^ 2 - t * (c_init : K) + d = (-c_init : K) ^ 2 + t * (-c_init : K) + d
          ring
        rwa [← hq]
      have h0 : IsLocalRing.residue R ⟨Q (-c_init : R).1, New.mem_LocInt.mpr hQ_lt.le⟩ = 0 :=
        (locInt_residue_eq_zero_iff v₀ _).mpr hQ_lt
      have heq : (⟨Q (-c_init : R).1, New.mem_LocInt.mpr hQ_lt.le⟩ : R) =
          (-c_init) ^ 2 + tR * (-c_init) + dR.1 := by
        apply Subtype.ext; simp [Q, tR, dR]
      rw [heq, map_add, map_add, map_pow, map_mul, map_neg, hc_init] at h0
      change (-r_k) ^ 2 + t_res * (-r_k) + d_res = 0 at h0
      rw [ht_rk] at h0
      linear_combination h0
    have h1_mem_Q : ∃ c : R, Valued.v (Q c.1) ≤ WithZero.exp (-(1 : ℤ)) := by
      refine ⟨-c_init, ?_⟩
      have hq : quatNrd z_D.1 = Q (-c_init : R).1 := by
        change quatNrd (δ.1 - algebraMap K (D.atFinPlace v₀) (c_init : K)) = _
        rw [quatNrd_sub_algebraMap, htrd, hnrd]
        change (c_init : K) ^ 2 - t * (c_init : K) + d = (-c_init : K) ^ 2 + t * (-c_init : K) + d
        ring
      have hlt : Valued.v (Q (-c_init : R).1) < 1 := by rwa [← hq]
      by_cases h0 : Q (-c_init : R).1 = 0
      · rw [h0, map_zero]; exact zero_le
      · obtain ⟨w, hw⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr h0)
        rw [← hw] at hlt ⊢
        have hw_neg : Multiplicative.toAdd w < 0 := by
          change WithZero.exp (Multiplicative.toAdd w) < WithZero.exp 0 at hlt
          exact WithZero.exp_lt_exp.mp hlt
        change WithZero.exp (Multiplicative.toAdd w) ≤ WithZero.exp (-(1 : ℤ))
        exact WithZero.exp_le_exp.mpr (by omega)
    obtain ⟨N, c₀, hN_ge1, hN_le_bd, hc₀_min, hc₀_val, hc₀_res, hderiv_le⟩ :=
      ell_match_case_k_c0_exists v₀ ht_le M_bd hdisc_ne hdisc_lb hM_bd_lt r_k tR dR rfl rfl ht_rk hd_rk h1_mem_Q
    have hshift_val (m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) (z : R) :
        Valued.v (Q (c₀.1 + z.1)) ≤ WithZero.exp (-(m : ℤ)) ↔
          Valued.v (z : K) ≤ WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ)) :=
      ell_match_case_k_shift_val v₀ N c₀ hc₀_val hderiv_le m hm1 hmN z
    have hm_sum_gtN (m : ℕ) (hm : N < m) :
        ∑ q : R ⧸ locIntPowIdeal v₀ m,
          f_GL2 ((aMat v₀ (m : ℤ) (q.out : K))⁻¹ * C * aMat v₀ (m : ℤ) (q.out : K)) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      by_contra hnz
      have hle := (h_mem_iff m q.out).mp (localGL2Depth0TestFn_supp v₀ θ _ hnz)
      have hlt : WithZero.exp (-(m : ℤ)) < WithZero.exp (-(N : ℤ)) := WithZero.exp_lt_exp.mpr (by omega)
      exact (not_le_of_gt hlt) ((hc₀_min q.out).trans hle)
    have hsplit_bd :
        (∑ m ∈ Finset.range (M_bd + 1),
            ∑ q : R ⧸ locIntPowIdeal v₀ m,
              f_GL2 ((aMat v₀ (m : ℤ) (q.out : K))⁻¹ * C * aMat v₀ (m : ℤ) (q.out : K))) =
          ∑ m ∈ Finset.range (N + 1),
            ∑ q : R ⧸ locIntPowIdeal v₀ m,
              f_GL2 ((aMat v₀ (m : ℤ) (q.out : K))⁻¹ * C * aMat v₀ (m : ℤ) (q.out : K)) := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun m hm hnot => ?_).symm
      rw [Finset.mem_range, not_lt] at hnot
      exact hm_sum_gtN m hnot
    rw [hsplit_bd]
    have h_m0 :
        (∑ q : R ⧸ locIntPowIdeal v₀ 0,
            f_GL2 ((aMat v₀ (0 : ℤ) (q.out : K))⁻¹ * C * aMat v₀ (0 : ℤ) (q.out : K))) = -α :=
      ell_match_case_k_m0 v₀ θ ht_le hd_val hd_ne (fun r₁ r₂ hr => hrep_indep 0 r₁ r₂ hr) r_kU ht_rk hd_rk
    have h_m_eval (m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) (z : R)
        (hz : Valued.v (z : K) ≤ WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ))) :
        let y := c₀ + z
        f_GL2 ((aMat v₀ (m : ℤ) (y : K))⁻¹ * C * aMat v₀ (m : ℤ) (y : K)) =
          if Valued.v (Q y.1) < WithZero.exp (-(m : ℤ)) then ((v₀.q : ℂ) - 1) * α else -α :=
      ell_match_case_k_m_eval v₀ θ ht_le hd_val hd_ne r_kU c₀ hc₀_res ht_rk m hm1 z
        (hz.trans_lt (WithZero.exp_lt_exp.mpr (by omega))) ((hshift_val m hm1 hmN z).mpr hz)
    have h_m_mid (m : ℕ) (hm1 : 1 ≤ m) (hm_lt : m < N) :
        (∑ q : R ⧸ locIntPowIdeal v₀ m,
            f_GL2 ((aMat v₀ (m : ℤ) (q.out : K))⁻¹ * C * aMat v₀ (m : ℤ) (q.out : K))) =
          if Odd m then ((v₀.q : ℂ) ^ (m / 2)) * (((v₀.q : ℂ) - 1) * α) else 0 :=
      ell_match_case_k_m_mid v₀ hdeg θ ht_le hd_val hd_ne r_kU N c₀ hc₀_val hc₀_res hderiv_le tR rfl
        ht_rk m hm1 hm_lt
    have h_m_N :
        (∑ q : R ⧸ locIntPowIdeal v₀ N,
            f_GL2 ((aMat v₀ (N : ℤ) (q.out : K))⁻¹ * C * aMat v₀ (N : ℤ) (q.out : K))) =
          -((v₀.q : ℂ) ^ (N / 2)) * α := by
      let I_N := locIntPowIdeal v₀ N
      let j : ℕ := (N + 1) / 2
      let I_j := locIntPowIdeal v₀ j
      have hIN_Ij : I_N ≤ I_j := fun r (hr : Valued.v (r : K) ≤ _) =>
        hr.trans (WithZero.exp_le_exp.mpr (by omega))
      have e_top : (R ⧸ I_N) ≃ ((⊤ : AddSubgroup R) ⧸ I_N.addSubgroupOf ⊤) :=
        (QuotientAddGroup.congr (I_N.addSubgroupOf ⊤) I_N (AddSubgroup.topEquiv (G := R))
          (by ext r; simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf]
              exact ⟨fun ⟨a, ha, hae⟩ => hae ▸ ha, fun hr => ⟨⟨r, trivial⟩, hr, rfl⟩⟩)).symm.toEquiv
      have e_prod : (R ⧸ I_N) ≃ (I_j ⧸ I_N.addSubgroupOf I_j) × (R ⧸ I_j) :=
        e_top.trans ((addSubgroup_quotient_equiv_prod I_N I_j ⊤ hIN_Ij le_top).trans
          (Equiv.prodCongr (Equiv.refl _)
            ((QuotientAddGroup.congr (I_j.addSubgroupOf ⊤) I_j (AddSubgroup.topEquiv (G := R))
              (by ext r; simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf]
                  exact ⟨fun ⟨a, ha, hae⟩ => hae ▸ ha, fun hr => ⟨⟨r, trivial⟩, hr, rfl⟩⟩)).toEquiv)))
      have : Finite (I_j ⧸ I_N.addSubgroupOf I_j) :=
        Finite.of_injective (fun x => e_prod.symm (x, 0))
          fun a b h => (Prod.ext_iff.mp (e_prod.symm.injective h)).1
      let : Fintype (I_j ⧸ I_N.addSubgroupOf I_j) := Fintype.ofFinite _
      rw [ell_match_case_k_sum_split v₀ hdeg θ ht_le hd_val hd_ne N c₀ hc₀_val hderiv_le N hN_ge1 le_rfl]
      change (∑ x : I_j ⧸ I_N.addSubgroupOf I_j,
          f_GL2 ((aMat v₀ (N : ℤ) ((c₀ + x.out.1 : R) : K))⁻¹ * C *
            aMat v₀ (N : ℤ) ((c₀ + x.out.1 : R) : K))) = -((v₀.q : ℂ) ^ (N / 2)) * α
      have heval_all (x : I_j ⧸ I_N.addSubgroupOf I_j) :
          f_GL2 ((aMat v₀ (N : ℤ) ((c₀ + x.out.1 : R) : K))⁻¹ * C *
            aMat v₀ (N : ℤ) ((c₀ + x.out.1 : R) : K)) = -α := by
        rw [h_m_eval N hN_ge1 le_rfl x.out.1 x.out.2]
        exact ite_eq_right_iff.mpr fun h => absurd h (not_lt_of_ge (hc₀_min (c₀ + x.out.1)))
      simp_rw [heval_all, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      have hcard_mul : Nat.card (I_j ⧸ I_N.addSubgroupOf I_j) * Nat.card (R ⧸ I_j) =
          Nat.card (R ⧸ I_N) := by
        rw [← Nat.card_prod, ← Nat.card_congr e_prod]
      rw [(card_fin_locInt_mod_pi_pow v₀ j).2, (card_fin_locInt_mod_pi_pow v₀ N).2] at hcard_mul
      have hcard_ij : Nat.card (I_j ⧸ I_N.addSubgroupOf I_j) = v₀.q ^ (N / 2) := by
        have hpow_eq : v₀.q ^ (N / 2) * v₀.q ^ j = v₀.q ^ N := by
          rw [← pow_add, show N / 2 + j = N by dsimp [j]; omega]
        exact Nat.eq_of_mul_eq_mul_right (pow_pos (by have := v₀.one_lt_q; omega) j)
          (hcard_mul.trans hpow_eq.symm)
      rw [hcard_ij, Nat.cast_pow]; ring
    rw [Finset.sum_range_succ, h_m_N]
    conv_lhs => rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ', Nat.cast_zero, h_m0]
    have hmid_sum :
        (∑ x ∈ Finset.range (N - 1),
            ∑ q : R ⧸ locIntPowIdeal v₀ (x + 1),
              f_GL2 ((aMat v₀ ((x + 1 : ℕ) : ℤ) (q.out : K))⁻¹ * C *
                aMat v₀ ((x + 1 : ℕ) : ℤ) (q.out : K))) =
          ((v₀.q : ℂ) ^ (N / 2) - 1) * α := by
      have hterm_congr : ∀ x ∈ Finset.range (N - 1),
          (∑ q : R ⧸ locIntPowIdeal v₀ (x + 1),
            f_GL2 ((aMat v₀ ((x + 1 : ℕ) : ℤ) (q.out : K))⁻¹ * C *
              aMat v₀ ((x + 1 : ℕ) : ℤ) (q.out : K))) =
            if Odd (x + 1) then ((v₀.q : ℂ) ^ ((x + 1) / 2)) * (((v₀.q : ℂ) - 1) * α) else 0 := by
        intro x hx
        rw [Finset.mem_range] at hx
        exact h_m_mid (x + 1) (by omega) (by omega)
      rw [Finset.sum_congr rfl hterm_congr]
      have hbij_odd :
          (∑ x ∈ Finset.range (N - 1),
              if Odd (x + 1) then ((v₀.q : ℂ) ^ ((x + 1) / 2)) * (((v₀.q : ℂ) - 1) * α) else 0) =
            ∑ i ∈ Finset.range (N / 2),
              ((v₀.q : ℂ) ^ (i + 1) - (v₀.q : ℂ) ^ i) * α := by
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij (fun x => (x + 1) / 2) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter, Finset.mem_range] at hx
          rw [Finset.mem_range]
          obtain ⟨i, hi⟩ := hx.2
          omega
        · intro x₁ hx₁ x₂ hx₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
          obtain ⟨i₁, hi₁⟩ := hx₁.2
          obtain ⟨i₂, hi₂⟩ := hx₂.2
          dsimp only at heq
          omega
        · intro i hi
          rw [Finset.mem_coe, Finset.mem_range] at hi
          refine ⟨2 * i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨i, rfl⟩⟩), ?_⟩
          dsimp only
          omega
        · intro x _
          rw [pow_succ']; ring
      rw [hbij_odd, ← Finset.sum_mul, Finset.sum_range_sub (fun i => (v₀.q : ℂ) ^ i), pow_zero]
    rw [hmid_sum, show N - 1 + 1 = N by omega]; ring
  · exact ell_match_case_not_k v₀ hdeg θ ht_le hd_val hd_ne M_bd h_mem_iff hrep_indep
      x_K2 tR dR rfl rfl h_quad_x hx_k

end EllMatch

end Lib.HilbertGalois.LCO
