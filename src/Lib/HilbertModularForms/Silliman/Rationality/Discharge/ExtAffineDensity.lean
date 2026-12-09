module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.RingTheory.FiniteType
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtAffineCurve
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Euclidean Density of Nonzero Principal Opens in `(Spec A)(ℂ)` (`ExtAffineDensity`)

For any finite-type integral domain `A` over `ℂ`, any nonzero `g ∈ A`, and any `χ₀ : A →ₐ[ℂ] ℂ`,
`exists_hom_ne_zero_close_of_finiteType_domain` approximates `χ₀` arbitrarily closely on any
finite subset `S : Finset A` by points `χ : A →ₐ[ℂ] ℂ` with `χ g ≠ 0`.
-/

@[expose] public section

noncomputable section

open Complex Filter Ideal Polynomial TauCeti Topology
open scoped Classical

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section AffineDensity

private lemma tendsto_of_norm_sub_lt_one_div {f : ℕ → ℂ} {c : ℂ} {φ_sub : ℕ → ℕ}
    (hφ : StrictMono φ_sub) (hf : ∀ n, ‖f n - c‖ < 1 / (n + 1 : ℝ)) :
    Tendsto (fun n ↦ f (φ_sub n)) atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hle : (N : ℝ) + 1 ≤ (φ_sub n : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (le_trans hn (hφ.id_le n)) 1
  simpa [Complex.dist_eq] using (hf (φ_sub n)).trans <|
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hle) hN

private lemma exists_hom_of_eval_minpoly {B : Type*} [CommRing B] [IsDomain B] [Algebra ℂ B]
    (φ : ℂ[X] →ₐ[ℂ] B) (hinj : Function.Injective φ) (hfin : φ.toRingHom.Finite)
    {h : B} {d_gen : ℂ[X]} (hd_ne : d_gen ≠ 0)
    (S_gen : Finset B) (hS_gen : Algebra.adjoin ℂ (S_gen : Set B) = ⊤)
    (hclear : ∀ b ∈ S_gen, ∃ Q : (ℂ[X])[X], φ d_gen * b = Q.eval₂ φ h)
    {z ξ : ℂ} (hd_eval : d_gen.eval z ≠ 0)
    (hP_eval : let _ := φ.toRingHom.toAlgebra
      ((minpoly ℂ[X] h).map (Polynomial.evalRingHom z)).eval ξ = 0) :
    ∃ χ : B →ₐ[ℂ] ℂ, (∀ p : ℂ[X], χ (φ p) = p.eval z) ∧ χ h = ξ := by
  let _ := φ.toRingHom.toAlgebra
  have : FaithfulSMul ℂ[X] B := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : IsScalarTower ℂ ℂ[X] B := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have : Algebra.IsIntegral ℂ[X] B := ⟨hfin.to_isIntegral⟩
  let P := minpoly ℂ[X] h
  let evP : (ℂ[X])[X] →ₐ[ℂ] B := (Polynomial.aeval (R := ℂ[X]) h).restrictScalars ℂ
  have hker : RingHom.ker evP.toRingHom = Ideal.span {P} :=
    minpoly.ker_eval (Algebra.IsIntegral.isIntegral (R := ℂ[X]) h)
  let R₀ : Subalgebra ℂ B := evP.range
  let ψ_poly : (ℂ[X])[X] →ₐ[ℂ] ℂ :=
    { toRingHom := Polynomial.eval₂RingHom (Polynomial.evalRingHom z) ξ
      commutes' := fun c ↦ by
        change Polynomial.eval₂ (Polynomial.evalRingHom z) ξ (Polynomial.C (Polynomial.C c)) = c; simp }
  have hker_le : RingHom.ker evP.toRingHom ≤ RingHom.ker ψ_poly.toRingHom := by
    rw [hker, Ideal.span_le, Set.singleton_subset_iff]
    change Polynomial.eval₂ (Polynomial.evalRingHom z) ξ P = 0; rwa [← Polynomial.eval_map]
  let χ_quot : ((ℂ[X])[X] ⧸ RingHom.ker evP.toRingHom) →ₐ[ℂ] ℂ :=
    Ideal.Quotient.liftₐ (RingHom.ker evP.toRingHom) ψ_poly fun _ hx ↦ hker_le hx
  let e₀ : ((ℂ[X])[X] ⧸ RingHom.ker evP.toRingHom) ≃ₐ[ℂ] R₀ :=
    AlgEquiv.ofBijective (Ideal.Quotient.liftₐ _ evP.rangeRestrict fun _ hx ↦ Subtype.ext hx)
      ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y hxy ↦ Ideal.Quotient.eq.mpr <| by
        change x - y ∈ RingHom.ker evP.toRingHom
        rw [RingHom.mem_ker, map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy,
        fun y ↦ let ⟨x, hx⟩ := evP.rangeRestrict_surjective y; ⟨Ideal.Quotient.mk _ x, hx⟩⟩
  let χ₀_R0 : R₀ →ₐ[ℂ] ℂ := χ_quot.comp e₀.symm.toAlgHom
  have hχ_ev (Q : (ℂ[X])[X]) : χ₀_R0 ⟨evP Q, Q, rfl⟩ = ψ_poly Q := by
    change χ_quot (e₀.symm (e₀ (Ideal.Quotient.mk _ Q))) = ψ_poly Q; rw [e₀.symm_apply_apply]; rfl
  let d_R0 : R₀ := ⟨φ d_gen, Polynomial.C d_gen, by simp [evP, Polynomial.aeval_def]; rfl⟩
  have hunit : IsUnit (χ₀_R0 d_R0) := by
    rw [show d_R0 = ⟨evP (Polynomial.C d_gen), Polynomial.C d_gen, rfl⟩ from
      Subtype.ext (by simp [evP, Polynomial.aeval_def]; rfl), hχ_ev]
    simpa [ψ_poly] using hd_eval
  let R_loc := Localization.Away d_R0
  let χ_loc : R_loc →ₐ[ℂ] ℂ :=
    { toRingHom := IsLocalization.Away.lift d_R0 hunit
      commutes' := fun c ↦ by
        change IsLocalization.Away.lift d_R0 hunit (algebraMap R₀ R_loc (algebraMap ℂ R₀ c)) = c
        rw [IsLocalization.Away.lift_eq]; exact χ₀_R0.commutes c }
  let K := FractionRing B
  have : IsScalarTower ℂ B K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let ιR0 : R₀ →ₐ[ℂ] K := (IsScalarTower.toAlgHom ℂ B K).comp R₀.val
  have hd_unitK : IsUnit (ιR0 d_R0) := Ne.isUnit <|
    (map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr ((map_ne_zero_iff _ hinj).mpr hd_ne)
  let ι_loc : R_loc →ₐ[ℂ] K :=
    { toRingHom := IsLocalization.Away.lift d_R0 hd_unitK
      commutes' := fun c ↦ by
        change IsLocalization.Away.lift d_R0 hd_unitK (algebraMap R₀ R_loc (algebraMap ℂ R₀ c)) = _
        rw [IsLocalization.Away.lift_eq]; exact ιR0.commutes c }
  have hR0_loc_inj : Function.Injective (algebraMap R₀ R_loc) :=
    IsLocalization.injective R_loc <| powers_le_nonZeroDivisors_of_noZeroDivisors fun h0 ↦
      hd_ne <| hinj <| (rfl : (d_R0 : B) = φ d_gen).symm.trans <|
        (congrArg Subtype.val h0).trans (map_zero φ).symm
  have hι_inj : Function.Injective ι_loc :=
    (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers d_R0) ι_loc.toRingHom).mpr
      fun x y ↦ by
        have hx : ι_loc (algebraMap R₀ R_loc x) = ιR0 x := IsLocalization.Away.lift_eq d_R0 hd_unitK x
        have hy : ι_loc (algebraMap R₀ R_loc y) = ιR0 y := IsLocalization.Away.lift_eq d_R0 hd_unitK y
        change algebraMap R₀ R_loc x = algebraMap R₀ R_loc y ↔
          ι_loc (algebraMap R₀ R_loc x) = ι_loc (algebraMap R₀ R_loc y)
        rw [hx, hy]
        exact hR0_loc_inj.eq_iff.trans (((IsFractionRing.injective B K).comp Subtype.val_injective).eq_iff.symm)
  have hmem_range : ∀ b : B, algebraMap B K b ∈ ι_loc.range := fun b ↦ by
    refine Algebra.adjoin_induction (fun x hx ↦ ?_) (fun c ↦ ⟨algebraMap ℂ R_loc c, ι_loc.commutes c⟩)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact ι_loc.range.add_mem ha hb)
      (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact ι_loc.range.mul_mem ha hb)
      (hS_gen ▸ Algebra.mem_top : b ∈ Algebra.adjoin ℂ (S_gen : Set B))
    obtain ⟨Q, hQ⟩ := hclear x hx
    let q_R0 : R₀ := ⟨Q.eval₂ φ h, Q, by simp [evP, Polynomial.aeval_def]; rfl⟩
    refine ⟨algebraMap R₀ R_loc q_R0 * IsLocalization.Away.invSelf d_R0, ?_⟩
    have h1 : ι_loc (algebraMap R₀ R_loc q_R0) = algebraMap B K (Q.eval₂ φ h) :=
      IsLocalization.Away.lift_eq d_R0 hd_unitK q_R0
    have h2 : ι_loc (IsLocalization.Away.invSelf d_R0) * ιR0 d_R0 = 1 := by
      have h0 : ιR0 d_R0 = ι_loc (algebraMap R₀ R_loc d_R0) := (IsLocalization.Away.lift_eq d_R0 hd_unitK d_R0).symm
      rw [h0]; change ι_loc (IsLocalization.Away.invSelf d_R0) * ι_loc (algebraMap R₀ R_loc d_R0) = 1
      rw [← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
    have h3 : ιR0 d_R0 = algebraMap B K (φ d_gen) := rfl
    change ι_loc (algebraMap R₀ R_loc q_R0 * IsLocalization.Away.invSelf d_R0) = algebraMap B K x
    rw [map_mul, h1, ← hQ, map_mul, ← h3, mul_assoc, mul_comm (algebraMap B K x) _, ← mul_assoc,
      mul_comm (ιR0 d_R0) _, h2, one_mul]
  let e_loc : R_loc ≃ₐ[ℂ] ι_loc.range := AlgEquiv.ofInjective ι_loc hι_inj
  let fB : B →ₐ[ℂ] ι_loc.range := (IsScalarTower.toAlgHom ℂ B K).codRestrict ι_loc.range hmem_range
  let χ : B →ₐ[ℂ] ℂ := χ_loc.comp (e_loc.symm.toAlgHom.comp fB)
  have hχ_R0 (r : R₀) : χ r.1 = χ₀_R0 r := by
    have hfx : fB r.1 = e_loc (algebraMap R₀ R_loc r) :=
      Subtype.ext (IsLocalization.Away.lift_eq d_R0 hd_unitK r).symm
    change χ_loc (e_loc.symm (fB r.1)) = χ₀_R0 r; rw [hfx, e_loc.symm_apply_apply]
    exact IsLocalization.Away.lift_eq d_R0 hunit r
  refine ⟨χ, fun p ↦ ?_, ?_⟩
  · have h1 : χ (evP (Polynomial.C p)) = p.eval z := by
      simpa [ψ_poly] using (hχ_R0 ⟨evP (Polynomial.C p), Polynomial.C p, rfl⟩).trans (hχ_ev (Polynomial.C p))
    rwa [← show evP (Polynomial.C p) = φ p from Polynomial.aeval_C h p]
  · have h1 : χ (evP Polynomial.X) = ξ := by
      simpa [ψ_poly] using (hχ_R0 ⟨evP Polynomial.X, Polynomial.X, rfl⟩).trans (hχ_ev Polynomial.X)
    rwa [← show evP Polynomial.X = h from Polynomial.aeval_X h]

private lemma norm_le_of_monic_eval_eq_zero {B : Type*} [CommRing B] [Algebra ℂ B]
    (φ : ℂ[X] →ₐ[ℂ] B) {b : B} {M : (ℂ[X])[X]} (hM : M.Monic)
    (hMb : M.eval₂ φ b = 0) {χ : B →ₐ[ℂ] ℂ} {z : ℂ} (hχφ : ∀ p : ℂ[X], χ (φ p) = p.eval z)
    (hz : ‖z‖ ≤ 1) :
    ‖χ b‖ ≤ 1 + ∑ i ∈ Finset.range M.natDegree,
      ∑ k ∈ (M.coeff i).support, ‖(M.coeff i).coeff k‖ := by
  let R_b := 1 + ∑ i ∈ Finset.range M.natDegree, ∑ k ∈ (M.coeff i).support, ‖(M.coeff i).coeff k‖
  by_contra hlt; push Not at hlt
  have h1 : 1 < ‖χ b‖ := lt_of_le_of_lt
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    hlt
  have h0 : (M.map (Polynomial.evalRingHom z)).eval (χ b) = 0 := by
    have := congrArg (χ : B →+* ℂ) hMb
    rw [map_zero, Polynomial.hom_eval₂] at this
    have hring : (χ : B →+* ℂ).comp ↑φ = Polynomial.evalRingHom z :=
      Polynomial.ringHom_ext (fun c ↦ by simpa using hχφ (Polynomial.C c)) (by simpa using hχφ X)
    rwa [hring, ← Polynomial.eval_map] at this
  have hdeg_map : (M.map (Polynomial.evalRingHom z)).natDegree = M.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (by simp [hM.leadingCoeff])
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hdeg_map,
    Polynomial.coeff_map, Polynomial.coeff_natDegree, hM.leadingCoeff, map_one, one_mul] at h0
  have hsum_eq : (χ b) ^ M.natDegree = - ∑ i ∈ Finset.range M.natDegree,
      (M.coeff i).eval z * (χ b) ^ i := by
    simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom] at h0
    linear_combination h0
  have hpow : ‖χ b‖ ^ M.natDegree ≤ ∑ i ∈ Finset.range M.natDegree,
      ‖(M.coeff i).eval z‖ * ‖χ b‖ ^ i := by
    rw [← norm_pow, hsum_eq, norm_neg]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [norm_mul, norm_pow])
  have hcoeff (i : ℕ) : ‖(M.coeff i).eval z‖ ≤ ∑ k ∈ (M.coeff i).support, ‖(M.coeff i).coeff k‖ := by
    rw [Polynomial.eval_eq_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz))
  have hdeg : 0 < M.natDegree := by
    by_contra hd; have hd0 : M.natDegree = 0 := Nat.eq_zero_of_not_pos hd
    rw [hd0] at hpow; norm_num at hpow
  have hle : ‖χ b‖ ^ M.natDegree ≤ (R_b - 1) * ‖χ b‖ ^ (M.natDegree - 1) := by
    have hle₁ : ∑ i ∈ Finset.range M.natDegree, ‖(M.coeff i).eval z‖ * ‖χ b‖ ^ i ≤
        ∑ i ∈ Finset.range M.natDegree, (∑ k ∈ (M.coeff i).support, ‖(M.coeff i).coeff k‖) * ‖χ b‖ ^ (M.natDegree - 1) :=
      Finset.sum_le_sum fun i hi ↦ mul_le_mul (hcoeff i)
        (pow_le_pow_right₀ h1.le (Nat.le_pred_of_lt (Finset.mem_range.mp hi)))
        (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    refine hpow.trans (hle₁.trans_eq ?_)
    rw [← Finset.sum_mul]; dsimp only [R_b]; ring
  rw [← Nat.sub_add_cancel hdeg, pow_succ'] at hle
  exact not_lt.mpr (le_of_mul_le_mul_right hle (by positivity)) (by linarith : R_b - 1 < ‖χ b‖)

private lemma exists_approx_hom_curve (B : Type*) [CommRing B] [IsDomain B]
    [Algebra ℂ B] [Algebra.FiniteType ℂ B] (g : B) (hg : g ≠ 0) (χ₀ : B →ₐ[ℂ] ℂ)
    (φ : ℂ[X] →ₐ[ℂ] B) (hinj : Function.Injective φ) (hfin : φ.toRingHom.Finite)
    (hχt : χ₀ (φ X) = 0) (S_B : Finset B) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : B →ₐ[ℂ] ℂ, χ g ≠ 0 ∧ ∀ a ∈ S_B, ‖χ a - χ₀ a‖ < ε := by
  let _ := φ.toRingHom.toAlgebra
  have : FaithfulSMul ℂ[X] B := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : IsScalarTower ℂ ℂ[X] B := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have : Algebra.IsIntegral ℂ[X] B := ⟨hfin.to_isIntegral⟩
  obtain ⟨h, hh1, hh_other, hh_gen⟩ := exists_fiber_separator_primitive B χ₀ φ hinj hfin hχt
  obtain ⟨S_gen, hS_gen⟩ := Algebra.FiniteType.out (R := ℂ) (A := B)
  choose d_b Q_b hd_b hQ_b using fun b : S_gen ↦ hh_gen b.1
  let d_gen : ℂ[X] := ∏ b : S_gen, d_b b
  have hd_ne : d_gen ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ ↦ hd_b b
  have hclear : ∀ b ∈ S_gen, ∃ Q : (ℂ[X])[X], φ d_gen * b = Q.eval₂ φ h := fun b hb ↦ by
    let p_rem : ℂ[X] := ∏ c ∈ Finset.univ.erase ⟨b, hb⟩, d_b c
    refine ⟨Polynomial.C p_rem * Q_b ⟨b, hb⟩, ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← hQ_b ⟨b, hb⟩, ← mul_assoc]
    change φ d_gen * b = φ p_rem * φ (d_b ⟨b, hb⟩) * b
    rw [← map_mul φ, Finset.prod_erase_mul Finset.univ d_b (Finset.mem_univ ⟨b, hb⟩)]
  obtain ⟨c_g, u_g, hc_g, hgu_g⟩ := exists_denom_mul_eq_of_isIntegral hg
    (Algebra.IsIntegral.isIntegral (R := ℂ[X]) g)
  let P := minpoly ℂ[X] h
  have hP_pos : 0 < P.natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := ℂ[X]) h)
  have hP_monic : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℂ[X]) h)
  let f_eval (z : ℂ) : ℂ := (P.map (Polynomial.evalRingHom z)).eval 1
  have hf_zero : f_eval 0 = 0 := by
    have h0 := congrArg (χ₀ : B →+* ℂ) (minpoly.aeval ℂ[X] h)
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h0
    have hring : (χ₀ : B →+* ℂ).comp (algebraMap ℂ[X] B) = Polynomial.evalRingHom 0 :=
      Polynomial.ringHom_ext (fun c ↦ by
        rw [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C,
          ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℂ ℂ[X] B c]; exact χ₀.commutes c)
        (by rw [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X]; exact hχt)
    change (P.map (Polynomial.evalRingHom 0)).eval 1 = 0; rwa [Polynomial.eval_map, ← hh1, ← hring]
  have hf_cont : Continuous f_eval := by
    have hfe : f_eval = fun z ↦ ∑ i ∈ P.support, (P.coeff i).eval z := funext fun z ↦ by
      dsimp only [f_eval]; rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum]; simp [Polynomial.sum_def]
    rw [hfe]
    refine P.support.induction (by simp [continuous_const]) fun i s hi ih ↦ ?_
    simp only [Finset.sum_insert hi]; exact (Polynomial.continuous (P.coeff i)).add ih
  have hroot_seq : ∀ n : ℕ, ∃ z ξ : ℂ, ‖z‖ < 1 / (n + 1 : ℝ) ∧
      (d_gen * c_g).eval z ≠ 0 ∧ (P.map (Polynomial.evalRingHom z)).eval ξ = 0 ∧
      ‖ξ - 1‖ < 1 / (n + 1 : ℝ) := fun n ↦ by
    let δ : ℝ := 1 / (n + 1 : ℝ)
    have hδ : 0 < δ := by positivity
    have htend : Tendsto f_eval (𝓝 0) (𝓝 0) :=
      by simpa [hf_zero] using (hf_cont.continuousAt (x := 0)).tendsto
    obtain ⟨r, hr, hr_ball⟩ := Metric.tendsto_nhds_nhds.mp htend (δ ^ P.natDegree) (pow_pos hδ _)
    let η := min r δ; have hη : 0 < η := lt_min hr hδ
    have hball_inf : (Metric.ball (0 : ℂ) η).Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ ((η / (k + 2 : ℝ) : ℝ) : ℂ))
        (fun a b hab ↦ by
          have h2 : (a + 2 : ℝ)⁻¹ = (b + 2 : ℝ)⁻¹ :=
            mul_left_cancel₀ hη.ne' (by simpa [div_eq_mul_inv] using Complex.ofReal_injective hab)
          exact_mod_cast add_right_cancel (inv_injective h2))
        fun k ↦ by
          simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (div_pos hη (by positivity : 0 < (k + 2 : ℝ)))]
          exact div_lt_self hη (by linarith)
    obtain ⟨z, hz_ball, hz_not⟩ :=
      (hball_inf.sdiff (insert (0 : ℂ) ((d_gen * c_g).roots.toFinset : Set ℂ)).toFinite).nonempty
    rw [Metric.mem_ball, dist_zero_right] at hz_ball
    have hz_lt : ‖z‖ < δ := hz_ball.trans_le (min_le_right r δ)
    have hfe_lt : ‖f_eval z‖ < δ ^ P.natDegree := by
      simpa [dist_zero_right] using hr_ball (by simpa [dist_zero_right] using hz_ball.trans_le (min_le_left r δ))
    have hdc_ne : (d_gen * c_g).eval z ≠ 0 := fun h0 ↦ hz_not <| Or.inr <|
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (mul_ne_zero hd_ne hc_g)).mpr h0)
    let Qz := P.map (Polynomial.evalRingHom z)
    have hQz_monic : Qz.Monic := hP_monic.map _
    have hnorm_prod : ∀ m : Multiset ℂ, ‖m.prod‖ = (m.map norm).prod := fun m ↦ by
      induction m using Multiset.induction_on with | empty => simp | @cons a s ihs => simp [ihs]
    have hprod_eval : (Qz.roots.map fun ξ ↦ ‖1 - ξ‖).prod = ‖f_eval z‖ := calc
      (Qz.roots.map fun ξ ↦ ‖1 - ξ‖).prod = ((Qz.roots.map fun ξ ↦ 1 - ξ).map norm).prod :=
        congrArg Multiset.prod (Multiset.map_map norm (fun ξ ↦ 1 - ξ) Qz.roots).symm
      _ = ‖(Qz.roots.map fun ξ ↦ 1 - ξ).prod‖ := (hnorm_prod _).symm
      _ = ‖f_eval z‖ := congrArg norm ((IsAlgClosed.splits Qz).eval_eq_prod_roots_of_monic hQz_monic 1).symm
    have hcard : Qz.roots.card = P.natDegree := by
      have hdeg := Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Polynomial.evalRingHom z)
        (by simp [hP_monic.leadingCoeff] : (Polynomial.evalRingHom z) P.leadingCoeff ≠ 0)
      rw [← (IsAlgClosed.splits Qz).natDegree_eq_card_roots, hdeg]
    by_contra hnone; push Not at hnone
    have hge : δ ^ P.natDegree ≤ (Qz.roots.map fun ξ ↦ ‖1 - ξ‖).prod := by
      rw [← hcard, ← Multiset.prod_replicate Qz.roots.card δ]
      have hle_m : ∀ m : Multiset ℂ, (∀ ξ ∈ m, δ ≤ ‖1 - ξ‖) →
          (Multiset.replicate m.card δ).prod ≤ (m.map fun ξ ↦ ‖1 - ξ‖).prod := fun m hm ↦ by
        induction m using Multiset.induction_on with
        | empty => simp
        | @cons a s ihs =>
          simpa only [Multiset.card_cons, Multiset.replicate_succ, Multiset.prod_cons, Multiset.map_cons]
            using mul_le_mul (hm a (Multiset.mem_cons_self a s))
              (ihs fun ξ hξ ↦ hm ξ (Multiset.mem_cons_of_mem hξ))
              (Multiset.prod_nonneg fun _ hx ↦ (Multiset.eq_of_mem_replicate hx) ▸ hδ.le) (norm_nonneg _)
      refine hle_m Qz.roots fun ξ hξ ↦ ?_
      simpa only [δ, one_div, norm_sub_rev] using
        hnone z ξ hz_lt hdc_ne ((Polynomial.mem_roots hQz_monic.ne_zero).mp hξ)
    linarith [hprod_eval, hfe_lt]
  choose z_seq ξ_seq hz_seq hdc_seq hP_seq hξ_seq using hroot_seq
  have hχ_seq : ∀ n : ℕ, ∃ χ : B →ₐ[ℂ] ℂ, (∀ p : ℂ[X], χ (φ p) = p.eval (z_seq n)) ∧ χ h = ξ_seq n :=
    fun n ↦ exists_hom_of_eval_minpoly φ hinj hfin hd_ne S_gen hS_gen hclear
      (fun h0 ↦ hdc_seq n (by simp [h0])) (hP_seq n)
  choose χ_seq hχφ_seq hχh_seq using hχ_seq
  let R_bnd (b : S_gen) : ℝ := 1 + ∑ i ∈ Finset.range (minpoly ℂ[X] b.1).natDegree,
    ∑ k ∈ ((minpoly ℂ[X] b.1).coeff i).support, ‖((minpoly ℂ[X] b.1).coeff i).coeff k‖
  have hχ_bnd (n : ℕ) (b : S_gen) : χ_seq n b.1 ∈ Metric.closedBall (0 : ℂ) (R_bnd b) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_of_monic_eval_eq_zero φ
      (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℂ[X]) b.1)) (minpoly.aeval ℂ[X] b.1)
      (hχφ_seq n) (le_trans (hz_seq n).le (div_le_one_of_le₀ (by norm_cast; omega) (by positivity)))
  let K_comp : Set (S_gen → ℂ) := Set.pi Set.univ fun b ↦ Metric.closedBall (0 : ℂ) (R_bnd b)
  have hK_comp : IsCompact K_comp := isCompact_univ_pi fun b ↦ isCompact_closedBall _ _
  obtain ⟨y, _, φ_sub, hφ_mono, hφ_tend⟩ := hK_comp.tendsto_subseq fun n b _ ↦ hχ_bnd n b
  let evS : MvPolynomial S_gen ℂ →ₐ[ℂ] B := MvPolynomial.aeval Subtype.val
  have hevS_surj : Function.Surjective evS := by
    rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range, Subtype.range_coe_subtype]; exact hS_gen
  let evY : MvPolynomial S_gen ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval y
  have hev_tend (Q : MvPolynomial S_gen ℂ) :
      Tendsto (fun n ↦ χ_seq (φ_sub n) (evS Q)) atTop (𝓝 (evY Q)) := by
    have hcont : Continuous (fun v : S_gen → ℂ ↦ MvPolynomial.aeval v Q) := by
      induction Q using MvPolynomial.induction_on with
      | C c => simpa using continuous_const
      | add p q hp hq =>
        rw [show (fun v : S_gen → ℂ ↦ MvPolynomial.aeval v (p + q)) =
          fun v ↦ MvPolynomial.aeval v p + MvPolynomial.aeval v q from funext fun _ ↦ map_add _ _ _]
        exact continuous_add.comp (hp.prodMk hq)
      | mul_X p i hp =>
        rw [show (fun v : S_gen → ℂ ↦ MvPolynomial.aeval v (p * MvPolynomial.X i)) =
          fun v ↦ MvPolynomial.aeval v p * v i from funext fun _ ↦ by simp]
        exact continuous_mul.comp (hp.prodMk (continuous_apply i))
    have hcomp : (fun n ↦ χ_seq (φ_sub n) (evS Q)) =
        fun n ↦ MvPolynomial.aeval (fun b ↦ χ_seq (φ_sub n) b.1) Q := funext fun n ↦ by
      clear hcont
      induction Q using MvPolynomial.induction_on with
      | C c => simp [evS]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, evS] at hp ⊢; rw [hp]
    exact hcomp ▸ hcont.continuousAt.tendsto.comp hφ_tend
  have hker_le : RingHom.ker evS.toRingHom ≤ RingHom.ker evY.toRingHom := fun Q hQ ↦
    tendsto_nhds_unique ((funext fun _ ↦ by rw [show evS Q = 0 from hQ, map_zero] :
      (fun n ↦ χ_seq (φ_sub n) (evS Q)) = fun _ ↦ 0) ▸ hev_tend Q) tendsto_const_nhds
  let eB : (MvPolynomial S_gen ℂ ⧸ RingHom.ker evS.toRingHom) ≃ₐ[ℂ] B :=
    AlgEquiv.ofBijective (Ideal.Quotient.liftₐ _ evS fun _ hx ↦ hx)
      ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y hxy ↦ Ideal.Quotient.eq.mpr <| by
        change x - y ∈ RingHom.ker evS.toRingHom; rw [RingHom.mem_ker, map_sub, sub_eq_zero]; exact hxy,
        fun b ↦ let ⟨Q, hQ⟩ := hevS_surj b; ⟨Ideal.Quotient.mk _ Q, hQ⟩⟩
  let ψ : B →ₐ[ℂ] ℂ := (Ideal.Quotient.liftₐ _ evY fun _ hx ↦ hker_le hx).comp eB.symm.toAlgHom
  have hψ_tend (a : B) : Tendsto (fun n ↦ χ_seq (φ_sub n) a) atTop (𝓝 (ψ a)) := by
    obtain ⟨Q, rfl⟩ := hevS_surj a
    change Tendsto _ atTop (𝓝 ((Ideal.Quotient.liftₐ _ evY fun _ hx ↦ hker_le hx) (eB.symm (eB (Ideal.Quotient.mk _ Q)))))
    rw [eB.symm_apply_apply]; exact hev_tend Q
  have hψ_t : ψ (φ X) = 0 := tendsto_nhds_unique ((funext fun n ↦ by
    rw [hχφ_seq (φ_sub n) X, Polynomial.eval_X] :
      (fun n ↦ χ_seq (φ_sub n) (φ X)) = fun n ↦ z_seq (φ_sub n)) ▸ hψ_tend (φ X))
    (tendsto_of_norm_sub_lt_one_div hφ_mono fun n ↦ by simpa using hz_seq n)
  have hψ_h : ψ h = 1 := tendsto_nhds_unique ((funext fun n ↦ hχh_seq (φ_sub n) :
    (fun n ↦ χ_seq (φ_sub n) h) = fun n ↦ ξ_seq (φ_sub n)) ▸ hψ_tend h)
    (tendsto_of_norm_sub_lt_one_div hφ_mono hξ_seq)
  have hψ_eq : ψ = χ₀ := by
    have hker_eq : RingHom.ker ψ.toRingHom = RingHom.ker χ₀.toRingHom := by
      by_contra hne
      have hmax : (RingHom.ker ψ.toRingHom).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective ψ fun c ↦ ⟨algebraMap ℂ B c, ψ.commutes c⟩
      exact one_ne_zero (hψ_h.symm.trans (hh_other (RingHom.ker ψ.toRingHom) hmax hψ_t hne : ψ h = 0))
    ext a
    simpa [sub_eq_zero] using (show a - algebraMap ℂ B (χ₀ a) ∈ RingHom.ker ψ.toRingHom from by
      rw [hker_eq]; show χ₀ (a - algebraMap ℂ B (χ₀ a)) = 0; simp)
  rw [hψ_eq] at hψ_tend
  obtain ⟨n, hn⟩ := (Filter.eventually_all_finset S_B |>.mpr fun a _ ↦
    (Metric.tendsto_nhds.mp (hψ_tend a) ε hε).mono fun _ h ↦ by simpa [Complex.dist_eq] using h).exists
  refine ⟨χ_seq (φ_sub n), fun h0 ↦ hdc_seq (φ_sub n) ?_, hn⟩
  have h1 := congrArg (χ_seq (φ_sub n)) hgu_g
  change (χ_seq (φ_sub n)) (g * u_g) = (χ_seq (φ_sub n)) (φ c_g) at h1
  rw [map_mul, h0, zero_mul, hχφ_seq] at h1; simp [Polynomial.eval_mul, h1.symm]

theorem exists_hom_ne_zero_close_of_finiteType_domain
    {A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (g : A) (hg : g ≠ 0) (χ₀ : A →ₐ[ℂ] ℂ)
    (S : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : A →ₐ[ℂ] ℂ, χ g ≠ 0 ∧ ∀ a ∈ S, ‖χ a - χ₀ a‖ < ε := by
  by_cases hχg : χ₀ g ≠ 0
  · exact ⟨χ₀, hχg, fun a _ ↦ by simpa using hε⟩
  push Not at hχg
  have hlt : (⊥ : Ideal A) < RingHom.ker χ₀ := bot_lt_iff_ne_bot.mpr fun h0 ↦ hg <| by
    have hmem : g ∈ (⊥ : Ideal A) := h0 ▸ (hχg : g ∈ RingHom.ker χ₀); rwa [Ideal.mem_bot] at hmem
  have h1_dim : (1 : WithBot ℕ∞) ≤ ringKrullDim A := by
    let l : LTSeries (PrimeSpectrum A) :=
      { length := 1
        toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨RingHom.ker χ₀,
          (RingHom.ker_isMaximal_of_surjective χ₀ fun c ↦ ⟨algebraMap ℂ A c, χ₀.commutes c⟩).isPrime⟩]
        step := fun i ↦ by fin_cases i; exact hlt }
    exact le_trans (by simp [l]) (Order.LTSeries.length_le_krullDim l)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim A = d := ⟨_, TauCeti.ringKrullDim_eq_toNat_trdeg ℂ A⟩
  have hd_pos : 0 < d := by rw [hd] at h1_dim; exact_mod_cast WithBot.coe_le_coe.mp h1_dim
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
  obtain ⟨𝔮, _, h𝔮_le, hgq, hdim_q⟩ := exists_curve_prime_le_aux k A hd g hg χ₀ hχg
  let π := Ideal.Quotient.mkₐ ℂ 𝔮
  let χ₀' : (A ⧸ 𝔮) →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ 𝔮 χ₀ fun _ hx ↦ h𝔮_le hx
  obtain ⟨φ, hinj, hfin, hχt⟩ := exists_dim_one_noether_param (A ⧸ 𝔮) hdim_q χ₀'
  have hgq' : π g ≠ 0 := by rwa [ne_eq, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨χ', hχ'g, hχ'_close⟩ :=
    exists_approx_hom_curve (A ⧸ 𝔮) (π g) hgq' χ₀' φ hinj hfin hχt (S.image π) hε
  exact ⟨χ'.comp π, hχ'g, fun a ha ↦ hχ'_close (π a) (Finset.mem_image_of_mem π ha)⟩

end AffineDensity

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
