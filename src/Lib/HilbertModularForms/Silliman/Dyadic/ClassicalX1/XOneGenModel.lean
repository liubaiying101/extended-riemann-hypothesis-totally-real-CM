module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ForgetLeftRing
import Lib.HilbertModularForms.Geometry.Classical.X1.YOneModel
import Mathlib.Tactic.Lemma

/-!
# Finiteness of `Y₁(M')_O` over `O[j - 1728]`

Proves `ringHomFinite_yOneFive_over_jSub` and `ringHomFinite_yOneBase_over_jSub` (for any
odd `M' ≥ 5` over `O / ℤ_[2]`) via the explicit degree-12 integral equation and `5`-adic
Bézout identity on `Y₁(5)_O`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Polynomial WeierstrassCurve
  TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Classical.X1

private lemma ringHomFinite_of_monic_generators {O R S : Type} [CommRing O] [CommRing R]
    [CommRing S] (φ : R →+* S) (ψ : Polynomial O →+* S)
    (hC : ∀ r : O, ∃ c : R, φ c = ψ (C r))
    (P : Polynomial R) (hdeg : P.natDegree = 12) (hPm : P.Monic) (hPe : P.eval₂ φ (ψ X) = 0)
    (y : Polynomial O) (y_inv a b : S)
    (hy_inv_mul : ψ y * y_inv = 1) (hy_eq : y_inv = a ^ 5 * b)
    (ha : ∃ (q₁ : Polynomial O) (r₁ : R) (q₂ : Polynomial O), a = ψ q₁ * φ r₁ + ψ q₂)
    (hb : ∃ (r₂ : R) (q₃ q₄ : Polynomial O) (r₃ : R), b = φ r₂ * (ψ q₃ - ψ q₄ * φ r₃))
    (hsurj : ∀ s : S, ∃ (q : Polynomial O) (k : ℕ), s * ψ y ^ k = ψ q) :
    φ.Finite := by
  let _ : Algebra R S := φ.toAlgebra
  change Module.Finite R S
  let t : S := ψ X
  let V : Submodule R S := Submodule.span R (Set.range fun i : Fin 12 ↦ t ^ (i : ℕ))
  have ht_pow_mem : ∀ n : ℕ, t ^ n ∈ V := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < 12
      · exact Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩
      · have h12 : t ^ 12 = - ∑ i ∈ Finset.range 12, P.coeff i • t ^ i := by
          have hsum := hPe
          rw [Polynomial.eval₂_eq_sum_range, hdeg, Finset.sum_range_succ,
            show P.coeff 12 = P.leadingCoeff from hdeg ▸ rfl,
            show P.leadingCoeff = 1 from hPm, map_one, one_mul] at hsum
          have hfin : ∑ x ∈ Finset.range 12, φ (P.coeff x) * t ^ x =
              ∑ i ∈ Finset.range 12, P.coeff i • t ^ i :=
            Finset.sum_congr rfl fun i _ ↦ (Algebra.smul_def _ _).symm
          rw [hfin] at hsum
          exact eq_neg_of_add_eq_zero_right hsum
        rw [show n = (n - 12) + 12 by omega, pow_add, h12, mul_neg, Finset.mul_sum]
        refine V.neg_mem (sum_mem fun i hi ↦ ?_)
        have hi12 : i < 12 := Finset.mem_range.mp hi
        rw [Algebra.mul_smul_comm, ← pow_add]
        exact V.smul_mem _ (ih ((n - 12) + i) (by omega))
  have hV_mul : ∀ x ∈ V, ∀ z ∈ V, x * z ∈ V := by
    intro x hx z hz
    refine Submodule.span_induction (mem := fun u hu ↦ ?_) (zero := by simp)
      (add := fun u₁ u₂ _ _ ha₁ ha₂ ↦ by rw [add_mul]; exact V.add_mem ha₁ ha₂)
      (smul := fun r u _ ha₁ ↦ by rw [Algebra.smul_mul_assoc]; exact V.smul_mem r ha₁) hx
    obtain ⟨i, rfl⟩ := hu
    refine Submodule.span_induction (mem := fun w hw ↦ ?_) (zero := by simp)
      (add := fun w₁ w₂ _ _ hb₁ hb₂ ↦ by rw [mul_add]; exact V.add_mem hb₁ hb₂)
      (smul := fun r w _ hb₁ ↦ by rw [Algebra.mul_smul_comm]; exact V.smul_mem r hb₁) hz
    obtain ⟨j, rfl⟩ := hw
    rw [← pow_add]; exact ht_pow_mem _
  have hR_mem : ∀ r : R, φ r ∈ V := fun r ↦ by
    have h1 : φ r = r • t ^ 0 := by rw [pow_zero, Algebra.smul_def, mul_one]; rfl
    rw [h1]; exact V.smul_mem r (ht_pow_mem 0)
  have hpoly_mem : ∀ q : Polynomial O, ψ q ∈ V := fun q ↦ by
    refine Polynomial.induction_on' q
      (fun p₁ p₂ hp₁ hp₂ ↦ by rw [map_add]; exact V.add_mem hp₁ hp₂)
      (fun n a ↦ ?_)
    obtain ⟨c, hc⟩ := hC a
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ← hc]
    exact hV_mul _ (hR_mem c) _ (ht_pow_mem n)
  have ha_mem : a ∈ V := by
    obtain ⟨q₁, r₁, q₂, rfl⟩ := ha
    exact V.add_mem (hV_mul _ (hpoly_mem q₁) _ (hR_mem r₁)) (hpoly_mem q₂)
  have hb_mem : b ∈ V := by
    obtain ⟨r₂, q₃, q₄, r₃, rfl⟩ := hb
    exact hV_mul _ (hR_mem r₂) _ (V.sub_mem (hpoly_mem q₃) (hV_mul _ (hpoly_mem q₄) _ (hR_mem r₃)))
  have hV_pow : ∀ {u : S}, u ∈ V → ∀ k : ℕ, u ^ k ∈ V := fun hu k ↦ by
    induction k with
    | zero => simpa using ht_pow_mem 0
    | succ k ih => rw [pow_succ]; exact hV_mul _ ih _ hu
  have hy_inv_mem : y_inv ∈ V := by
    rw [hy_eq]; exact hV_mul _ (hV_pow ha_mem 5) _ hb_mem
  have hV_top : V = ⊤ := by
    rw [eq_top_iff]; intro s _
    obtain ⟨q, k, hqk⟩ := hsurj s
    have hs_eq : s = ψ q * y_inv ^ k := by
      calc s
          = s * (ψ y * y_inv) ^ k := by rw [hy_inv_mul, one_pow, mul_one]
        _ = (s * ψ y ^ k) * y_inv ^ k := by rw [mul_pow]; ring
        _ = ψ q * y_inv ^ k := by rw [hqk]
    rw [hs_eq]
    exact hV_mul _ (hpoly_mem q) _ (hV_pow hy_inv_mem k)
  let g : (Fin 12 → R) →ₗ[R] S :=
    { toFun := fun c ↦ ∑ i : Fin 12, c i • t ^ (i : ℕ)
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }
  refine Module.Finite.of_surjective g fun s ↦ ?_
  exact (Submodule.mem_span_range_iff_exists_fun R).mp (hV_top.ge trivial)

private lemma ringHomFinite_of_injective_comp {R A B : Type} [CommRing R] [IsNoetherianRing R]
    [CommRing A] [CommRing B] (f : R →+* A) (g : A →+* B) (hg : Function.Injective g)
    (hcomp : (g.comp f).Finite) : f.Finite := by
  let _ := f.toAlgebra
  let _ := (g.comp f).toAlgebra
  have hfinB : Module.Finite R B := hcomp
  let f_lin : A →ₗ[R] B :=
    { toFun := g
      map_add' := map_add g
      map_smul' := fun r a ↦ by
        change g (f r * a) = (g.comp f) r * g a
        rw [map_mul, RingHom.comp_apply] }
  exact Module.Finite.of_injective f_lin hg

lemma ringHomFinite_yOneFive_over_jSub (O : Type) [CommRing O] [Nontrivial O]
    (h5 : IsUnit (5 : O)) :
    (Polynomial.eval₂RingHom (algebraMap O (yOneFiveRing O))
      ((tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).j - 1728)).Finite := by
  let jSub : yOneFiveRing O :=
    (tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).j - 1728
  let φ : Polynomial O →+* yOneFiveRing O :=
    Polynomial.eval₂RingHom (algebraMap O (yOneFiveRing O)) jSub
  let ψ : Polynomial O →+* yOneFiveRing O := algebraMap (Polynomial O) (yOneFiveRing O)
  let A_b : Polynomial O := 11 * X + 122
  let B_b : Polynomial O := -11 * X ^ 3 - 133 * X ^ 2 - 166 * X + 117
  let p_b : Polynomial O := X ^ 2 + 11 * X - 1
  have hBez1 : A_b * c4FivePoly O + B_b * p_b = 5 := by
    simp only [A_b, B_b, c4FivePoly, p_b]; ring
  let q_t : Polynomial O := X ^ 3 + 12 * X ^ 2 + 14 * X - 12
  let Q : Polynomial O := c4FivePoly O ^ 2 * q_t + c4FivePoly O * q_t + q_t
  have h0_c4 : c4FivePoly O ^ 3 - 1 = X * Q := by
    simp only [Q, c4FivePoly, q_t]; ring
  have hrel_t : ψ (c4FivePoly O ^ 3) + ψ (yOneFivePoly O) * φ (X + C 1728) = 0 := by
    have hmul := tateFive_mul_j O
    have hj_eq : φ (X + C 1728) =
        (tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).j := by
      simp only [φ, map_add, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_ofNat]
      dsimp only [jSub]; ring
    rw [hj_eq, map_pow, ← hmul, map_neg]; ring
  let P_monic : Polynomial (Polynomial O) :=
    (c4FivePoly O ^ 3).map C + C (X + C 1728) * (yOneFivePoly O).map C
  have hdeg_c4 : (c4FivePoly O ^ 3).natDegree = 12 := by
    simp only [c4FivePoly]; compute_degree!
  have hmonic_c4 : (c4FivePoly O ^ 3).Monic := by
    simp only [c4FivePoly]; monicity!
  have hdeg_y : ((yOneFivePoly O).map C).natDegree ≤ 7 := by
    refine Polynomial.natDegree_map_le.trans ?_
    simp only [yOneFivePoly]; compute_degree!
  have hdeg_tail : (C (X + C 1728) * (yOneFivePoly O).map C).natDegree < 12 :=
    lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by omega)
  have hP_deg : P_monic.natDegree = 12 := by
    dsimp only [P_monic]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rwa [Polynomial.natDegree_map_eq_of_injective C_injective, hdeg_c4]),
      Polynomial.natDegree_map_eq_of_injective C_injective, hdeg_c4]
  have hP_monic : P_monic.Monic := by
    dsimp only [P_monic]
    refine (hmonic_c4.map C).add_of_left ?_
    rw [Polynomial.degree_eq_natDegree ((hmonic_c4.map C).ne_zero),
      Polynomial.natDegree_map_eq_of_injective C_injective, hdeg_c4]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hdeg_tail)
  have hP_eval : P_monic.eval₂ φ (ψ X) = 0 := by
    have h_ev (q : Polynomial O) : (q.map C).eval₂ φ (ψ X) = ψ q := by
      rw [Polynomial.eval₂_map]
      have hcomp : φ.comp C = algebraMap O (yOneFiveRing O) := by
        ext r; simp [φ]
      have halg : (algebraMap (Polynomial O) (yOneFiveRing O)).comp C =
          algebraMap O (yOneFiveRing O) := rfl
      rw [hcomp, ← halg]
      have hev := (Polynomial.hom_eval₂ q C (algebraMap (Polynomial O) (yOneFiveRing O)) X).symm
      simpa [Polynomial.eval₂_C_X] using hev
    dsimp only [P_monic]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, h_ev, h_ev,
      mul_comm (φ (X + C 1728))]
    exact hrel_t
  let t : yOneFiveRing O := yOneFiveParam O
  let u_t : yOneFiveRing O := -(ψ (X ^ 4 * p_b) * φ (X + C 1728) + ψ Q)
  have hu_t_mul : t * u_t = 1 := by
    have hy5 : ψ (yOneFivePoly O) = t * ψ (X ^ 4 * p_b) := by
      dsimp only [t, yOneFiveParam]
      rw [← map_mul]
      exact congrArg ψ (by simp only [yOneFivePoly, p_b]; ring)
    have hQ_eq : ψ (c4FivePoly O ^ 3) - 1 = t * ψ Q := by
      have h1 : ψ (c4FivePoly O ^ 3 - 1) = ψ (X * Q) := congrArg ψ h0_c4
      simpa [map_sub, map_one, map_mul, t, yOneFiveParam] using h1
    calc t * u_t
        = -(t * ψ (X ^ 4 * p_b) * φ (X + C 1728)) - t * ψ Q := by dsimp [u_t]; ring
      _ = -(ψ (yOneFivePoly O) * φ (X + C 1728)) - (ψ (c4FivePoly O ^ 3) - 1) := by
          rw [hy5, hQ_eq]
      _ = 1 - (ψ (c4FivePoly O ^ 3) + ψ (yOneFivePoly O) * φ (X + C 1728)) := by ring
      _ = 1 := by rw [hrel_t, sub_zero]
  let u5 : Oˣ := (h5.pow 3).unit
  let C3 : Polynomial O := A_b ^ 3
  let D3 : Polynomial O := 3 * A_b ^ 2 * B_b * c4FivePoly O ^ 2 +
    3 * A_b * B_b ^ 2 * c4FivePoly O * p_b + B_b ^ 3 * p_b ^ 2
  let u_p : yOneFiveRing O := φ (C ((u5⁻¹ : Oˣ) : O)) * (ψ D3 - ψ (C3 * X ^ 5) * φ (X + C 1728))
  have hu_p_mul : ψ p_b * u_p = 1 := by
    have hBez3 : C3 * c4FivePoly O ^ 3 + D3 * p_b = C (5 ^ 3 : O) := by
      calc C3 * c4FivePoly O ^ 3 + D3 * p_b
          = (A_b * c4FivePoly O + B_b * p_b) ^ 3 := by dsimp only [C3, D3]; ring
        _ = 5 ^ 3 := by rw [hBez1]
        _ = C (5 ^ 3 : O) := by simp [map_pow, map_ofNat]
    have hψ_5 : ψ (C (5 ^ 3 : O)) * φ (C ((u5⁻¹ : Oˣ) : O)) = 1 := by
      have hφC : φ (C ((u5⁻¹ : Oˣ) : O)) = algebraMap O (yOneFiveRing O) ((u5⁻¹ : Oˣ) : O) := by
        simp [φ]
      have hψC : ψ (C (5 ^ 3 : O)) = algebraMap O (yOneFiveRing O) (u5 : O) := rfl
      rw [hψC, hφC, ← map_mul, Units.mul_inv, map_one]
    have hrel' : ψ (c4FivePoly O ^ 3) = -(ψ (X ^ 5) * ψ p_b * φ (X + C 1728)) := by
      have hy5p : ψ (X ^ 5) * ψ p_b = ψ (yOneFivePoly O) := by
        rw [← map_mul]; exact congrArg ψ (by simp only [yOneFivePoly, p_b])
      rw [hy5p]
      exact eq_neg_of_add_eq_zero_left hrel_t
    have hprod : ψ p_b * (ψ D3 - ψ (C3 * X ^ 5) * φ (X + C 1728)) = ψ (C (5 ^ 3 : O)) := by
      have hψ3 := congrArg ψ hBez3
      rw [map_add, map_mul, map_mul, hrel'] at hψ3
      rw [← hψ3]; simp only [map_mul, map_pow]; ring
    calc ψ p_b * u_p
        = φ (C ((u5⁻¹ : Oˣ) : O)) * (ψ p_b * (ψ D3 - ψ (C3 * X ^ 5) * φ (X + C 1728))) := by
          dsimp [u_p]; ring
      _ = ψ (C (5 ^ 3 : O)) * φ (C ((u5⁻¹ : Oˣ) : O)) := by rw [hprod, mul_comm]
      _ = 1 := hψ_5
  let y_inv : yOneFiveRing O := u_t ^ 5 * u_p
  have hy_inv_mul : ψ (yOneFivePoly O) * y_inv = 1 := by
    have hy5p : ψ (yOneFivePoly O) = t ^ 5 * ψ p_b := by
      dsimp only [t, yOneFiveParam]
      rw [← map_pow, ← map_mul]
      exact congrArg ψ (by simp only [yOneFivePoly, p_b])
    rw [hy5p]
    calc (t ^ 5 * ψ p_b) * (u_t ^ 5 * u_p)
        = (t * u_t) ^ 5 * (ψ p_b * u_p) := by ring
      _ = 1 := by rw [hu_t_mul, hu_p_mul]; ring
  refine ringHomFinite_of_monic_generators φ ψ (fun r ↦ ⟨C r, by simp [φ]; rfl⟩)
    P_monic hP_deg hP_monic hP_eval (yOneFivePoly O) y_inv u_t u_p hy_inv_mul rfl
    ⟨-(X ^ 4 * p_b), X + C 1728, -Q, by dsimp [u_t]; simp only [map_neg]; ring⟩
    ⟨C ((u5⁻¹ : Oˣ) : O), D3, C3 * X ^ 5, X + C 1728, rfl⟩
    fun s ↦ ?_
  obtain ⟨k, q, hqk⟩ := IsLocalization.Away.surj (yOneFivePoly O) s
  exact ⟨q, k, hqk⟩

lemma ringHomFinite_yOneBase_over_jSub (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[2] O]
    {M' : ℕ} [NeZero M'] (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    (Polynomial.eval₂RingHom (baseToYOneRingHom O M') (jUniv O M' - 1728)).Finite := by
  let : NeZero (5 * M') := neZero_five_mul M'
  have h5 : IsUnit (5 : O) := isUnit_five_padicInt O
  have h5M' : IsUnit ((5 * M' : ℕ) : O) := by push_cast; exact h5.mul hM'
  have _ : IsDomain (yOneBaseRing O M') := by
    have _ : AlgebraicGeometry.IsIntegral (EllObj.yOne (Spec (.of O)) M').base :=
      isIntegral_yOne_domain_charZero O hM'4 hM'
    exact inferInstance
  let φ : Polynomial O →+* yOneBaseRing O M' :=
    Polynomial.eval₂RingHom (baseToYOneRingHom O M') (jUniv O M' - 1728)
  let φ₅ : Polynomial O →+* yOneFiveRing O :=
    Polynomial.eval₂RingHom (algebraMap O (yOneFiveRing O))
      ((tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).j - 1728)
  let ψ₅ : yOneFiveRing O →+* yOneBaseRing O (5 * M') :=
    yOneFiveToYOneRingHom O (dvd_mul_right 5 M') h5M'
  have hfin5M' : ψ₅.Finite := yOneFiveToYOneRingHom_finite O (dvd_mul_right 5 M') h5M'
  have hfin_comp : (ψ₅.comp φ₅).Finite :=
    hfin5M'.comp (ringHomFinite_yOneFive_over_jSub O h5)
  have hcomp_eq : ψ₅.comp φ₅ = (yOneForgetLeftRingHom O hM'4 hM').comp φ := by
    apply Polynomial.ringHom_ext
    · intro r
      change ψ₅ (φ₅ (C r)) = yOneForgetLeftRingHom O hM'4 hM' (φ (C r))
      simp only [φ₅, φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rw [yOneFiveToYOneRingHom_comp_algebraMap, yOneForgetLeftRingHom_comp_base]
    · change ψ₅ (φ₅ X) = yOneForgetLeftRingHom O hM'4 hM' (φ X)
      simp only [φ₅, φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rw [map_sub, map_sub, map_ofNat, map_ofNat, yOneFiveToYOneRingHom_j,
        yOneForgetLeftRingHom_jUniv]
  rw [hcomp_eq] at hfin_comp
  exact ringHomFinite_of_injective_comp φ (yOneForgetLeftRingHom O hM'4 hM')
    (injective_yOneForgetLeftRingHom O hM'4 hM') hfin_comp

end Lib.HilbertModularForms.Geometry.Classical.X1
