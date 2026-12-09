module

public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.AnalyticEval
import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactKrullAux
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.BallDomain
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Local Ball Nonvanishing (`hevChart_loc`)

Proves `hevChartOpen_loc`: if `W : Y.Opens` is an affine chart of finite type over `ℂ` with
`ringKrullDim Γ(Y, W) ≤ Fintype.card (InfinitePlace F)`, then no nonzero section `x : Γ(Y, W)`
can vanish identically on `Metric.ball z₀ ε ∩ chartOpen D W`, by passing to
`Γ(Y, W) ⧸ ker ev_{B(z₀, r)}`, Noether normalizing (`< g` variables), differentiating minimal
annihilating polynomials, and contradicting `D.h_imm`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter NumberField NumberField.InfinitePlace
  Opposite Order
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine New New.PointFn TauCeti
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

section ImmersionNonvanishing

variable {F : Type} [Field F] [NumberField F] {Y : Scheme.{0}} {U : Y.Opens}
  {sY : Y ⟶ Spec (.of ℂ)}

/-- **Local Ball Nonvanishing (`hevChart_loc`)** on any finite-type affine chart `W` of
dimension `≤ Fintype.card (InfinitePlace F)` for `ComplexUniformisationData F Y U sY`. -/
theorem hevChartOpen_loc [AlgebraicGeometry.IsIntegral Y]
    (D : ComplexUniformisationData F Y U sY) (W : Y.Opens) (hW_aff : IsAffineOpen W)
    [Algebra ℂ Γ(Y, W)]
    (hAlg : letI : Y.Over (Spec (.of ℂ)) := ⟨sY⟩
      ∀ c : ℂ, algebraMap ℂ Γ(Y, W) c = ((Y.baseRingToStructurePresheaf ℂ).app (op W)).hom c)
    [Algebra.FiniteType ℂ Γ(Y, W)]
    (hdim : ringKrullDim Γ(Y, W) ≤ (Fintype.card (InfinitePlace F) : WithBot ℕ∞)) :
    ∀ x : Γ(Y, W), x ≠ 0 → ∀ z₀ ∈ chartOpen D W, ∀ ε > 0,
      ∃ z₁ ∈ Metric.ball z₀ ε, ∃ hz₁ : z₁ ∈ chartOpen D W,
        (evChartOpen D W hAlg x).eval hz₁ ≠ 0 := by
  classical
  intro x hx z₀ hz₀ ε hε
  by_contra hvan
  push Not at hvan
  have : Nonempty W := ⟨⟨_, landsIn_iff_mem.mp hz₀.2⟩⟩
  have _ : IsDomain Γ(Y, W) := (Y.germToFunctionField_injective W).isDomain _
  obtain ⟨r₀, hr₀, hr₀_sub⟩ :=
    Metric.mem_nhds_iff.mp ((isOpen_chartOpen D W).mem_nhds hz₀)
  let r : ℝ := min ε r₀
  have hr : 0 < r := lt_min hε hr₀
  have hrW : Metric.ball z₀ r ⊆ chartOpen D W := fun z hz ↦
    hr₀_sub (Metric.ball_subset_ball (min_le_right ε r₀) hz)
  have hrε : ∀ {z}, z ∈ Metric.ball z₀ r → z ∈ Metric.ball z₀ ε := fun hz ↦
    Metric.ball_subset_ball (min_le_left ε r₀) hz
  let V := Metric.ball z₀ r
  let ev₀ : Γ(Y, W) →ₐ[ℂ] HolomorphicOnOpen F V :=
    (restrictOpenHolAlg (isOpen_chartOpen D W) Metric.isOpen_ball hrW).comp
      (evChartOpen D W hAlg)
  have _ : IsDomain (HolomorphicOnOpen F V) := isDomain_holomorphicOnBall z₀ hr
  let I : Ideal Γ(Y, W) := RingHom.ker ev₀.toRingHom
  have _ : I.IsPrime := RingHom.ker_isPrime ev₀.toRingHom
  have hxI : x ∈ I := by
    change ev₀ x = 0
    ext z hz
    exact hvan z (hrε hz) (hrW hz)
  let B := Γ(Y, W) ⧸ I
  have _ : IsDomain B := Ideal.Quotient.isDomain I
  have _ : Algebra.FiniteType ℂ B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ I) Ideal.Quotient.mk_surjective
  have hquot_succ : ringKrullDim B + 1 ≤ (Fintype.card (InfinitePlace F) : WithBot ℕ∞) := by
    have hle_span : ringKrullDim B ≤ ringKrullDim (Γ(Y, W) ⧸ Ideal.span {x}) :=
      ringKrullDim_le_of_surjective
        (Ideal.Quotient.factor ((Ideal.span_singleton_le_iff_mem _).mpr hxI))
        (Ideal.Quotient.factor_surjective _)
    have hsucc := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hx)
    exact (add_le_add_left hle_span 1).trans (hsucc.trans hdim)
  let evB : B →ₐ[ℂ] HolomorphicOnOpen F V :=
    Ideal.Quotient.liftₐ I ev₀ fun a ha ↦ ha
  have hevB_inj : Function.Injective evB := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    rcases Ideal.Quotient.mk_surjective b with ⟨a, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hb
  obtain ⟨s, ψ, hψ_inj, hψ_int⟩ := exists_integral_inj_algHom_of_fg ℂ B
  have hs_le : (s : WithBot ℕ∞) ≤ ringKrullDim B :=
    ringKrullDim_ge_of_isIntegral_inj ψ hψ_inj hψ_int
  have hsg : s < Fintype.card (InfinitePlace F) := by
    have hle : (s + 1 : WithBot ℕ∞) ≤ (Fintype.card (InfinitePlace F) : WithBot ℕ∞) :=
      (add_le_add_left hs_le 1).trans hquot_succ
    have hle' : ((s + 1 : ℕ) : WithBot ℕ∞) ≤
        ((Fintype.card (InfinitePlace F) : ℕ) : WithBot ℕ∞) := by simpa using hle
    exact_mod_cast WithBot.coe_le_coe.mp hle'
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := ℂ) (A := B)
  have hminpoly : ∀ b : B, ∃ P : Polynomial (MvPolynomial (Fin s) ℂ),
      P ≠ 0 ∧ P.eval₂ ψ.toRingHom b = 0 ∧ P.derivative.eval₂ ψ.toRingHom b ≠ 0 := by
    intro b
    have hex : ∃ n : ℕ, ∃ P : Polynomial (MvPolynomial (Fin s) ℂ),
        P ≠ 0 ∧ P.natDegree = n ∧ P.eval₂ ψ.toRingHom b = 0 := by
      obtain ⟨p, hp_mon, hpb⟩ := hψ_int b
      exact ⟨p.natDegree, p, hp_mon.ne_zero, rfl, hpb⟩
    let n₀ := Nat.find hex
    obtain ⟨P, hP0, hPn, hPb⟩ := Nat.find_spec hex
    have hP_pos : 0 < P.natDegree := by
      by_contra h0
      have hd0 : P.natDegree = 0 := Nat.eq_zero_of_not_pos h0
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hd0
      have hc0 : c ≠ 0 := by simpa using hP0
      have hψc : ψ c = 0 := by simpa using hPb
      exact hc0 (hψ_inj (hψc.trans (map_zero ψ).symm))
    have hPder0 : P.derivative ≠ 0 := by
      intro hder
      have h0 := Polynomial.coeff_derivative P (P.natDegree - 1)
      rw [hder, Polynomial.coeff_zero, Nat.sub_add_cancel hP_pos] at h0
      have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
      have hdeg_cast : ((P.natDegree - 1 : ℕ) : MvPolynomial (Fin s) ℂ) + 1 =
          (P.natDegree : MvPolynomial (Fin s) ℂ) := by
        exact_mod_cast Nat.sub_add_cancel hP_pos
      change 0 = P.coeff P.natDegree * (((P.natDegree - 1 : ℕ) : MvPolynomial (Fin s) ℂ) + 1) at h0
      rw [hdeg_cast] at h0
      have hnat : (P.natDegree : MvPolynomial (Fin s) ℂ) = 0 :=
        (mul_eq_zero.mp h0.symm).resolve_left hlc
      exact hP_pos.ne' (Nat.cast_injective (R := MvPolynomial (Fin s) ℂ)
        (hnat.trans (Nat.cast_zero).symm))
    have hPder_ne : P.derivative.eval₂ ψ.toRingHom b ≠ 0 := fun hder_eval ↦ by
      have hlt : P.derivative.natDegree < n₀ := by
        dsimp only [n₀]
        rw [← hPn]
        exact Polynomial.natDegree_derivative_lt hP_pos.ne'
      exact Nat.find_min hex hlt ⟨P.derivative, hPder0, rfl, hder_eval⟩
    exact ⟨P, hP0, hPb, hPder_ne⟩
  choose P_of hP0 hPb hPder using hminpoly
  let q : B := ∏ b ∈ S, (P_of b).derivative.eval₂ ψ.toRingHom b
  have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ ↦ hPder b
  have hq_ev : evB q ≠ 0 := fun h0 ↦ hq0 (hevB_inj (h0.trans (map_zero evB).symm))
  obtain ⟨z₁, hz₁, hqz₁⟩ : ∃ z₁, ∃ hz₁ : z₁ ∈ V, (evB q).eval hz₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hq_ev (HolomorphicOnOpen.ext hall)
  have hS_vals : ∀ b ∈ S, (evB ((P_of b).derivative.eval₂ ψ.toRingHom b)).eval hz₁ ≠ 0 := by
    intro b hb h0
    apply hqz₁
    change (evB (∏ c ∈ S, (P_of c).derivative.eval₂ ψ.toRingHom c)).eval hz₁ = 0
    have hprod (T : Finset B) :
        (evB (∏ c ∈ T, (P_of c).derivative.eval₂ ψ.toRingHom c)).eval hz₁ =
          ∏ c ∈ T, (evB ((P_of c).derivative.eval₂ ψ.toRingHom c)).eval hz₁ := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.prod_insert hat, map_mul, HolomorphicOnOpen.eval_mul, ih]
    rw [hprod S]
    exact Finset.prod_eq_zero hb h0
  let Θ : (InfinitePlace F → ℂ) →ₗ[ℂ] (Fin s → ℂ) :=
    { toFun := fun v i ↦ fderiv ℂ (evB (ψ (MvPolynomial.X i))).toFun z₁ v
      map_add' v w := by
        ext i
        exact (fderiv ℂ (evB (ψ (MvPolynomial.X i))).toFun z₁).map_add v w
      map_smul' c v := by
        ext i
        exact (fderiv ℂ (evB (ψ (MvPolynomial.X i))).toFun z₁).map_smul c v }
  have hfin_lt : Module.finrank ℂ (Fin s → ℂ) < Module.finrank ℂ (InfinitePlace F → ℂ) := by
    simpa [Module.finrank_fin_fun] using hsg
  have hker_nontriv : LinearMap.ker Θ ≠ ⊥ := by
    intro hbot
    exact hfin_lt.not_ge (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot))
  obtain ⟨v, hv_ker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_nontriv
  have hv_X : ∀ i : Fin s, fderiv ℂ (evB (ψ (MvPolynomial.X i))).toFun z₁ v = 0 :=
    fun i ↦ congrFun hv_ker i
  obtain ⟨hder_add, hder_const, hder_mul⟩ := fderiv_ball_deriv_eval_rules Metric.isOpen_ball hz₁ v
  let derB : B → ℂ := fun b ↦ fderiv ℂ (evB b).toFun z₁ v
  let evB_at : B →+* ℂ :=
    { toFun := fun b ↦ (evB b).eval hz₁
      map_one' := by rw [map_one, HolomorphicOnOpen.eval_one]
      map_mul' a b := by rw [map_mul, HolomorphicOnOpen.eval_mul]
      map_zero' := by rw [map_zero, HolomorphicOnOpen.eval_zero]
      map_add' a b := by rw [map_add, HolomorphicOnOpen.eval_add] }
  have hderB_add : ∀ a b, derB (a + b) = derB a + derB b := fun a b ↦ by
    change fderiv ℂ (evB (a + b)).toFun z₁ v = _
    rw [map_add]
    exact hder_add (evB a) (evB b)
  have hderB_mul : ∀ a b, derB (a * b) = evB_at a * derB b + evB_at b * derB a := fun a b ↦ by
    change fderiv ℂ (evB (a * b)).toFun z₁ v = _
    rw [map_mul]
    exact hder_mul (evB a) (evB b)
  have hderB_alg : ∀ c : ℂ, derB (algebraMap ℂ B c) = 0 := fun c ↦ by
    change fderiv ℂ (evB (algebraMap ℂ B c)).toFun z₁ v = 0
    rw [evB.commutes]
    exact hder_const c
  have hderB_one : derB 1 = 0 := by simpa using hderB_alg 1
  have hderB_mv : ∀ p : MvPolynomial (Fin s) ℂ, derB (ψ p) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, ψ.commutes]
      exact hderB_alg c
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add, hderB_add, hp₁, hp₂, add_zero]
    | mul_X p i hp =>
      rw [map_mul, hderB_mul, hp,
        show derB (ψ (MvPolynomial.X i)) = fderiv ℂ (evB (ψ (MvPolynomial.X i))).toFun z₁ v from rfl,
        hv_X i, mul_zero, mul_zero, add_zero]
  have hderB_S : ∀ b ∈ S, derB b = 0 := by
    intro b hb
    have h0 : derB ((P_of b).eval₂ ψ.toRingHom b) = 0 := by
      rw [hPb b, show (0 : B) = algebraMap ℂ B 0 from (map_zero _).symm, hderB_alg 0]
    rw [der_eval_poly_eq ψ.toRingHom evB_at derB hderB_add hderB_mul hderB_one hderB_mv b (P_of b)]
      at h0
    exact (mul_eq_zero.mp h0).resolve_left (show evB_at _ ≠ 0 from hS_vals b hb)
  have hderB_all : ∀ b : B, derB b = 0 := by
    intro b
    have hb_mem : b ∈ Algebra.adjoin ℂ (S : Set B) := by rw [hS]; trivial
    induction hb_mem using Algebra.adjoin_induction with
    | mem x hx => exact hderB_S x hx
    | algebraMap r => exact hderB_alg r
    | add x y _ _ hx hy => rw [hderB_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [hderB_mul, hx, hy, mul_zero, mul_zero, add_zero]
  have hder_W : ∀ a : Γ(Y, W),
      fderiv ℂ (fun z ↦ ofSection a (.of ℂ) (D.family z)) z₁ v = 0 := by
    intro a
    have hcong : (fun z ↦ ofSection a (.of ℂ) (D.family z)) =ᶠ[𝓝 z₁]
        (evB (Ideal.Quotient.mk I a)).toFun := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz₁] with z hz
      rw [HolomorphicOnOpen.toFun_of_mem hz]
      rfl
    rw [hcong.fderiv_eq]
    exact hderB_all (Ideal.Quotient.mk I a)
  have hz₁_hs : z₁ ∈ halfSpaceSet F := (hrW hz₁).1
  apply hv0
  refine (D.h_imm z₁ hz₁_hs).2 v (New.isFirstOrderConst_iff.mpr fun V' s_V hV' ↦ ?_)
  let y₁ : Y := (D.family z₁) (IsLocalRing.closedPoint ℂ)
  have hy₁V' : y₁ ∈ V' := landsIn_iff_mem.mp hV'
  have hy₁W : y₁ ∈ W := landsIn_iff_mem.mp (hrW hz₁).2
  obtain ⟨d, hd_le_V', hy₁_d⟩ := hW_aff.exists_basicOpen_le ⟨y₁, hy₁V'⟩ hy₁W
  let s_res : Γ(Y, Y.basicOpen d) := Y.presheaf.map (homOfLE hd_le_V').op s_V
  let _ := hW_aff.isLocalization_basicOpen d
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, h_surj⟩ := IsLocalization.surj (Submonoid.powers d) s_res
  have hd_lands : LandsIn (D.family z₁) (Y.basicOpen d) := landsIn_iff_mem.mpr hy₁_d
  have hnear_d : ∀ᶠ z in 𝓝 z₁, LandsIn (D.family z) (Y.basicOpen d) :=
    (D.h_hol z₁ hz₁_hs (PointFn.isRegularOn_ofSection (0 : Γ(Y, Y.basicOpen d))) hd_lands).1
  have h_prod_eq : (fun z ↦ ofSection s_V (.of ℂ) (D.family z) *
      ofSection (d ^ n) (.of ℂ) (D.family z)) =ᶠ[𝓝 z₁]
      (fun z ↦ ofSection a (.of ℂ) (D.family z)) := by
    filter_upwards [hnear_d] with z hz
    have h_sV : ofSection s_V (.of ℂ) (D.family z) = ofSection s_res (.of ℂ) (D.family z) :=
      (ofSection_map s_V (homOfLE hd_le_V').op hz).symm
    have hd_res : ofSection (d ^ n) (.of ℂ) (D.family z) =
        ofSection (algebraMap Γ(Y, W) Γ(Y, Y.basicOpen d) (d ^ n)) (.of ℂ) (D.family z) := by
      change ofSection (d ^ n) (.of ℂ) (D.family z) =
        ofSection (Y.presheaf.map (homOfLE (Y.basicOpen_le d)).op (d ^ n)) (.of ℂ) (D.family z)
      exact (ofSection_map (d ^ n) (homOfLE (Y.basicOpen_le d)).op hz).symm
    have ha_res : ofSection a (.of ℂ) (D.family z) =
        ofSection (algebraMap Γ(Y, W) Γ(Y, Y.basicOpen d) a) (.of ℂ) (D.family z) := by
      change ofSection a (.of ℂ) (D.family z) =
        ofSection (Y.presheaf.map (homOfLE (Y.basicOpen_le d)).op a) (.of ℂ) (D.family z)
      exact (ofSection_map a (homOfLE (Y.basicOpen_le d)).op hz).symm
    rw [h_sV, hd_res, ha_res, ofSection_eq hz, ofSection_eq hz, ofSection_eq hz, ← map_mul, h_surj]
  have hsV_diff : DifferentiableAt ℂ (fun z ↦ ofSection s_V (.of ℂ) (D.family z)) z₁ :=
    (D.h_hol z₁ hz₁_hs (PointFn.isRegularOn_ofSection s_V) hV').2.differentiableAt
  have hdn_diff : DifferentiableAt ℂ (fun z ↦ ofSection (d ^ n) (.of ℂ) (D.family z)) z₁ :=
    (D.h_hol z₁ hz₁_hs (PointFn.isRegularOn_ofSection (d ^ n)) (hrW hz₁).2).2.differentiableAt
  have hderiv_mul : fderiv ℂ (fun z ↦ ofSection s_V (.of ℂ) (D.family z) *
      ofSection (d ^ n) (.of ℂ) (D.family z)) z₁ v =
      ofSection s_V (.of ℂ) (D.family z₁) *
        fderiv ℂ (fun z ↦ ofSection (d ^ n) (.of ℂ) (D.family z)) z₁ v +
      ofSection (d ^ n) (.of ℂ) (D.family z₁) *
        fderiv ℂ (fun z ↦ ofSection s_V (.of ℂ) (D.family z)) z₁ v := by
    have hmul := (hsV_diff.hasFDerivAt.mul hdn_diff.hasFDerivAt).fderiv
    change (fderiv ℂ ((fun z ↦ ofSection s_V (.of ℂ) (D.family z)) *
        fun z ↦ ofSection (d ^ n) (.of ℂ) (D.family z)) z₁) v = _
    rw [hmul]
    simp
  rw [h_prod_eq.fderiv_eq, hder_W a, hder_W (d ^ n), mul_zero, zero_add] at hderiv_mul
  have hdn_nz : ofSection (d ^ n) (.of ℂ) (D.family z₁) ≠ 0 := by
    rw [ofSection_eq (hrW hz₁).2, map_pow]
    have hd_nz : evalSection (D.family z₁) (hrW hz₁).2 d ≠ 0 := by
      rw [← ofSection_eq (hrW hz₁).2]
      exact ((landsIn_basicOpen (hrW hz₁).2 d).mp hd_lands).ne_zero
    exact pow_ne_zero n hd_nz
  exact (mul_eq_zero.mp hderiv_mul.symm).resolve_left hdn_nz

end ImmersionNonvanishing

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
