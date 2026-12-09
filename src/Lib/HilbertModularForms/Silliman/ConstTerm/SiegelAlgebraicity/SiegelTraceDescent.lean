module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.SiegelChartComplex
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.LagrangePolyBounds
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.MultivarLiouville
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.SiegelAlgebraicRel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Trace-Sum Liouville Descent into the Coordinate Ring

Combines `SiegelChartComplexData`, `PrimitiveConductorData`, `LagrangePolyBounds`, and
`MultivarLiouville` to prove `exists_cleared_denom_in_coordRing`: for any ratio `f / E_k` of
weight-`k` modular forms (`E_k ≠ 0`), there exist nonzero `den, num ∈ B_ℂ` and `τ₀ ∈ ℍ^F` such
that `η z den * f z = η z num * E_k z` on a neighborhood of `τ₀`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  Metric Module NumberField Polynomial UpperHalfPlane
open Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField Topology UpperHalfPlane Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section SiegelTraceDescent

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {Γ : Subgroup (GL (Fin 2) F)} {B_ℂ : Type*} [CommRing B_ℂ] [IsDomain B_ℂ] [Algebra ℂ B_ℂ]

/-- **Stage 3 Analytic-to-Algebraic Descent (`exists_cleared_denom_in_coordRing`):**
For any ratio `f / E_k` of weight-`k` modular forms (`E_k ≠ 0`), there exist nonzero `den, num ∈ B_ℂ`
and `τ₀ ∈ ℍ^F` such that `η z den * f z = η z num * E_k z` on a neighborhood of `τ₀`. -/
theorem exists_cleared_denom_in_coordRing (S : SiegelChartComplexData (F := F) Γ B_ℂ)
    {k : ℕ} {f E_k : HilbertHalfSpace F → ℂ}
    (hf : ClassicalModularForm Γ (k : ℤ) f) (hEk : ClassicalModularForm Γ (k : ℤ) E_k)
    (hEk_ne : E_k ≠ 0) :
    ∃ (den num : B_ℂ) (τ₀ : HilbertHalfSpace F), den ≠ 0 ∧
      ∀ᶠ x in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
        S.Δ (fun w ↦ UpperHalfPlane.ofComplex (x w)) ≠ 0 ∧
        S.η (fun w ↦ UpperHalfPlane.ofComplex (x w)) den *
          f (fun w ↦ UpperHalfPlane.ofComplex (x w)) =
        S.η (fun w ↦ UpperHalfPlane.ofComplex (x w)) num *
          E_k (fun w ↦ UpperHalfPlane.ofComplex (x w)) := by
  let g := Module.finrank ℚ F
  obtain ⟨P⟩ := exists_primitiveConductorData S.ι_poly S.hι_inj S.hfin_poly
  obtain ⟨G_E, hGE_ne, hGE_spec⟩ := S.exists_zeroLocus_poly P hEk hEk_ne
  have hnonempty : ∀ Q : MvPolynomial (Fin g) ℂ, Q ≠ 0 →
      ∃ z : HilbertHalfSpace F, S.Δ z ≠ 0 ∧ E_k z ≠ 0 ∧
        MvPolynomial.eval (fun i ↦ S.N i z / S.Δ z) Q ≠ 0 :=
    fun Q hQ ↦ S.exists_nonvanish_of_poly P hEk.1 hEk_ne hQ
  obtain ⟨d_deg, R_f, hd_f, hRf_top, hRf_rel⟩ :=
    exists_poly_relation_of_classicalModularForms S.hΓ_pos S.M_cong S.hcong_le S.hΔ S.hN
      hf hEk hnonempty
  let P_top := R_f (Fin.last d_deg)
  let G_tot : MvPolynomial (Fin g) ℂ := S.G₀ * G_E * P.c_cond * P.D_disc * P_top
  have hGtot_ne : G_tot ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero S.hG₀_ne hGE_ne) P.hc_cond_ne) P.hD_disc_ne) hRf_top
  let d : ℕ := P.μ.natDegree
  have hG_parts {t : Fin g → ℂ} (ht : MvPolynomial.eval t G_tot ≠ 0) :
      MvPolynomial.eval t S.G₀ ≠ 0 ∧ MvPolynomial.eval t G_E ≠ 0 ∧
      MvPolynomial.eval t P.c_cond ≠ 0 ∧ MvPolynomial.eval t P.D_disc ≠ 0 ∧
      MvPolynomial.eval t P_top ≠ 0 := by
    simp only [G_tot, map_mul, mul_ne_zero_iff] at ht
    exact ⟨ht.1.1.1.1, ht.1.1.1.2, ht.1.1.2, ht.1.2, ht.2⟩
  have hroots_card {t : Fin g → ℂ} (ht : MvPolynomial.eval t G_tot ≠ 0) :
      let μ_t := P.μ.map (MvPolynomial.eval t)
      μ_t.Monic ∧ μ_t.natDegree = d ∧ μ_t.roots.Nodup ∧ μ_t.roots.card = d := by
    have hDt := (hG_parts ht).2.2.2.1
    intro μ_t
    have hmon : μ_t.Monic := P.hμ_monic.map _
    have hdeg : μ_t.natDegree = d := P.hμ_monic.natDegree_map _
    have hbez := congrArg (Polynomial.map (MvPolynomial.eval t)) P.hbezout
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map] at hbez
    have hsep : μ_t.Separable := by
      refine ⟨Polynomial.C (MvPolynomial.eval t P.D_disc)⁻¹ * P.U.map (MvPolynomial.eval t),
        Polynomial.C (MvPolynomial.eval t P.D_disc)⁻¹ * P.V.map (MvPolynomial.eval t), ?_⟩
      calc _ = Polynomial.C (MvPolynomial.eval t P.D_disc)⁻¹ *
            (P.U.map (MvPolynomial.eval t) * μ_t + P.V.map (MvPolynomial.eval t) * Polynomial.derivative μ_t) := by ring
        _ = Polynomial.C (MvPolynomial.eval t P.D_disc)⁻¹ * Polynomial.C (MvPolynomial.eval t P.D_disc) := by rw [hbez]
        _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hDt, Polynomial.C_1]
    exact ⟨hmon, hdeg, Polynomial.nodup_roots hsep,
      by rw [← hdeg]; exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits μ_t)⟩
  have hratio_eq {z₁ z₂ : HilbertHalfSpace F} (hΔ1 : S.Δ z₁ ≠ 0) (hΔ2 : S.Δ z₂ ≠ 0)
      (hG0 : MvPolynomial.eval (fun i ↦ S.N i z₁ / S.Δ z₁) S.G₀ ≠ 0)
      (hE1 : E_k z₁ ≠ 0) (hη : S.η z₁ = S.η z₂) :
      f z₁ / E_k z₁ = f z₂ / E_k z₂ := by
    obtain ⟨γ, hγ, rfl⟩ := S.hsep z₁ z₂ hΔ1 hΔ2 hG0 hη
    have hfγ := congrFun (hf.2.1 γ hγ) z₁
    have hEγ := congrFun (hEk.2.1 γ hγ) z₁
    unfold slash at hfγ hEγ
    have haut_ne : automorphyFactor (k : ℤ) γ z₁ ≠ 0 := fun h0 ↦ hE1 (by rw [← hEγ, h0, zero_mul])
    rw [← hfγ, ← hEγ, mul_div_mul_left _ _ haut_ne]
  let val_h (t : Fin g → ℂ) (lam : ℂ) : ℂ :=
    if h : MvPolynomial.eval t G_tot ≠ 0 ∧ (P.μ.map (MvPolynomial.eval t)).eval lam = 0 then
      let p := P.pointOverRoot t (hG_parts h.1).2.2.1 h.2
      let hs := S.hsection t (hG_parts h.1).1 p (P.pointOverRoot_ι t (hG_parts h.1).2.2.1 h.2)
      let z : HilbertHalfSpace F := fun v ↦ UpperHalfPlane.ofComplex (hs.choose_spec.choose t v)
      f z / E_k z
    else 0
  have hval_h_eq {t : Fin g → ℂ} (ht : MvPolynomial.eval t G_tot ≠ 0) {z : HilbertHalfSpace F}
      (hΔz : S.Δ z ≠ 0) (hcoord : ∀ i, S.N i z / S.Δ z = t i) :
      val_h t (S.η z P.y) = f z / E_k z := by
    have hμz : (P.μ.map (MvPolynomial.eval t)).eval (S.η z P.y) = 0 := by
      have h1 := congrArg (S.η z).toRingHom P.hμ_eval
      rw [map_zero, Polynomial.hom_eval₂] at h1
      have hcomp : (S.η z).toRingHom.comp S.ι_poly.toRingHom = MvPolynomial.eval t :=
        RingHom.ext fun Q ↦ by
          change S.η z (S.ι_poly Q) = _
          rw [S.eval_ι_poly hΔz Q, show (fun i ↦ S.N i z / S.Δ z) = t from _root_.funext hcoord]
      rwa [hcomp, ← Polynomial.eval_map] at h1
    dsimp only [val_h]
    rw [dite_eq_left ⟨ht, hμz⟩]
    set p := P.pointOverRoot t (hG_parts ht).2.2.1 hμz
    set hs := S.hsection t (hG_parts ht).1 p (P.pointOverRoot_ι t (hG_parts ht).2.2.1 hμz)
    let z' : HilbertHalfSpace F := fun v ↦ UpperHalfPlane.ofComplex (hs.choose_spec.choose t v)
    have hz'_Δ : S.Δ z' ≠ 0 := hs.choose_spec.choose_spec.2.2.2.1 t (mem_ball_self hs.choose_spec.choose_spec.1)
    have hz'_coord : ∀ i, S.N i z' / S.Δ z' = t i :=
      hs.choose_spec.choose_spec.2.2.2.2.1 t (mem_ball_self hs.choose_spec.choose_spec.1)
    have hz'_η : S.η z' = p := hs.choose_spec.choose_spec.2.2.2.2.2
    have hη_eq : S.η z' = S.η z :=
      P.point_eq_of_coord_and_y (hG_parts ht).2.2.1
        (fun Q ↦ by rw [hz'_η]; exact P.pointOverRoot_ι t (hG_parts ht).2.2.1 hμz Q)
        (fun Q ↦ by rw [S.eval_ι_poly hΔz Q, show (fun i ↦ S.N i z / S.Δ z) = t from _root_.funext hcoord])
        (by rw [hz'_η]; exact P.pointOverRoot_y t (hG_parts ht).2.2.1 hμz)
    have hz'_eq : (fun i ↦ S.N i z' / S.Δ z') = t := _root_.funext hz'_coord
    have hEz' : E_k z' ≠ 0 := hGE_spec z' hz'_Δ (by rw [hz'_eq]; exact (hG_parts ht).2.1)
    exact hratio_eq hz'_Δ hΔz (by rw [hz'_eq]; exact (hG_parts ht).1) hEz' hη_eq
  let S_tr (r : Fin d) (t : Fin g → ℂ) : ℂ :=
    MvPolynomial.eval t P_top *
      ((P.μ.map (MvPolynomial.eval t)).roots.map fun lam ↦ lam ^ r.1 * val_h t lam).sum
  obtain ⟨C₁, N₁, hC₁_nn, hC₁_bd⟩ := norm_monic_mvPoly_root_le P.μ P.hμ_monic
  obtain ⟨C₂, N₂, hC₂_nn, hC₂_bd⟩ := norm_scaled_poly_root_le hd_f R_f
  have hS_poly (r : Fin d) : ∃ Q : MvPolynomial (Fin g) ℂ,
      ∀ t : Fin g → ℂ, MvPolynomial.eval t G_tot ≠ 0 → S_tr r t = MvPolynomial.eval t Q := by
    refine exists_mvPolynomial_of_holo_compl_zeroLocus hGtot_ne (S := S_tr r)
      (C := (d : ℝ) * C₁ ^ r.1 * C₂) (N := r.1 * N₁ + N₂) (by positivity) ?_ ?_
    · intro t₀ ht₀
      obtain ⟨_, _, hnodup_t0, hcard_t0⟩ := hroots_card ht₀
      let R₀ : Finset ℂ := (P.μ.map (MvPolynomial.eval t₀)).roots.toFinset
      have hR₀_card : R₀.card = d := by
        rw [Multiset.toFinset_card_of_nodup hnodup_t0, hcard_t0]
      have hmem_R₀ (lam : R₀) : (P.μ.map (MvPolynomial.eval t₀)).eval lam.1 = 0 :=
        (Polynomial.mem_roots (P.hμ_monic.map _).ne_zero).mp (Multiset.mem_toFinset.mp lam.2)
      choose ε_j s_j hε_j hs_diff hs_half hs_Δ hs_coord hs_η using fun lam : R₀ ↦
        S.hsection t₀ (hG_parts ht₀).1 (P.pointOverRoot t₀ (hG_parts ht₀).2.2.1 (hmem_R₀ lam))
          (P.pointOverRoot_ι t₀ (hG_parts ht₀).2.2.1 (hmem_R₀ lam))
      let y_j (lam : R₀) (w : Fin g → ℂ) : ℂ :=
        S.η (fun v ↦ UpperHalfPlane.ofComplex (s_j lam w v)) P.y
      have hy_j_at (lam : R₀) : y_j lam t₀ = lam.1 := by
        dsimp only [y_j]; rw [hs_η lam]
        exact P.pointOverRoot_y t₀ (hG_parts ht₀).2.2.1 (hmem_R₀ lam)
      have hy_j_diff (lam : R₀) : DifferentiableOn ℂ (y_j lam) (ball t₀ (ε_j lam)) :=
        (S.hη_hol P.y).comp (hs_diff lam) fun w hw ↦ ⟨hs_half lam w hw, hs_Δ lam w hw⟩
      have hR₀_ne : (Finset.univ : Finset R₀).Nonempty := by
        have hpos : 0 < Fintype.card R₀ := by rw [Fintype.card_coe, hR₀_card]; exact P.hd_pos
        exact Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hpos)
      let ε_min : ℝ := Finset.univ.inf' hR₀_ne ε_j
      have hε_min_pos : 0 < ε_min := (Finset.lt_inf'_iff hR₀_ne).mpr fun lam _ ↦ hε_j lam
      have hopen_G : IsOpen {w : Fin g → ℂ | MvPolynomial.eval w G_tot ≠ 0} :=
        isOpen_ne.preimage (MvPolynomial.continuous_eval G_tot)
      have hne_pair : ∀ᶠ w in 𝓝 t₀, ∀ lam₁ lam₂ : R₀, lam₁ ≠ lam₂ → y_j lam₁ w ≠ y_j lam₂ w := by
        rw [Filter.eventually_all]; intro lam₁; rw [Filter.eventually_all]; intro lam₂
        by_cases h12 : lam₁ = lam₂
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd h12 h
        · have hc1 := (hy_j_diff lam₁).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (hε_j lam₁)))
          have hc2 := (hy_j_diff lam₂).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (hε_j lam₂)))
          have hne0 : y_j lam₁ t₀ ≠ y_j lam₂ t₀ := by
            rw [hy_j_at, hy_j_at]; exact fun h ↦ h12 (Subtype.ext h)
          exact ((hc1.sub hc2).eventually_ne (sub_ne_zero.mpr hne0)).mono fun w hw _ heq ↦ hw (sub_eq_zero.mpr heq)
      have hb_ev : ∀ᶠ w in 𝓝 t₀, w ∈ ball t₀ ε_min :=
        isOpen_ball.mem_nhds (mem_ball_self hε_min_pos)
      have hG_ev : ∀ᶠ w in 𝓝 t₀, MvPolynomial.eval w G_tot ≠ 0 := hopen_G.mem_nhds ht₀
      have hcomb := hb_ev.and (hG_ev.and hne_pair)
      have heq_ev : S_tr r =ᶠ[𝓝 t₀] fun w ↦ MvPolynomial.eval w P_top *
          ∑ lam : R₀, y_j lam w ^ r.1 *
            (f (fun v ↦ UpperHalfPlane.ofComplex (s_j lam w v)) /
              E_k (fun v ↦ UpperHalfPlane.ofComplex (s_j lam w v))) := by
        refine hcomb.mono fun w ⟨hw_ball, hw_G, hw_inj⟩ ↦ ?_
        have hw_bal (lam : R₀) : w ∈ ball t₀ (ε_j lam) :=
          ball_subset_ball (Finset.inf'_le ε_j (Finset.mem_univ lam)) hw_ball
        obtain ⟨_, _, hnodup_w, hcard_w⟩ := hroots_card hw_G
        have hy_root (lam : R₀) : y_j lam w ∈ (P.μ.map (MvPolynomial.eval w)).roots := by
          rw [Polynomial.mem_roots (P.hμ_monic.map _).ne_zero]
          have h1 := congrArg (S.η (fun v ↦ UpperHalfPlane.ofComplex (s_j lam w v))).toRingHom P.hμ_eval
          rw [map_zero, Polynomial.hom_eval₂] at h1
          have hcomp : (S.η (fun v ↦ UpperHalfPlane.ofComplex (s_j lam w v))).toRingHom.comp
              S.ι_poly.toRingHom = MvPolynomial.eval w := RingHom.ext fun Q ↦ by
            change S.η _ (S.ι_poly Q) = _
            rw [S.eval_ι_poly (hs_Δ lam w (hw_bal lam)) Q,
              show (fun i ↦ S.N i (fun v ↦ UpperHalfPlane.ofComplex (s_j lam w v)) /
                S.Δ (fun v ↦ UpperHalfPlane.ofComplex (s_j lam w v))) = w from
                _root_.funext (hs_coord lam w (hw_bal lam))]
          rwa [hcomp, ← Polynomial.eval_map] at h1
        have hfinset_eq : (Finset.univ.image fun lam : R₀ ↦ y_j lam w) =
            (P.μ.map (MvPolynomial.eval w)).roots.toFinset := by
          refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
          · obtain ⟨lam, _, rfl⟩ := Finset.mem_image.mp hx
            exact Multiset.mem_toFinset.mpr (hy_root lam)
          · rw [Multiset.toFinset_card_of_nodup hnodup_w, hcard_w,
              Finset.card_image_of_injective _ (fun a b hab ↦ by
                by_contra hne; exact hw_inj a b hne hab),
              Finset.card_univ, Fintype.card_coe, hR₀_card]
        dsimp only [S_tr]; congr 1
        rw [show ((P.μ.map (MvPolynomial.eval w)).roots.map fun lam ↦ lam ^ r.1 * val_h w lam).sum =
            ∑ lam ∈ (P.μ.map (MvPolynomial.eval w)).roots.toFinset, lam ^ r.1 * val_h w lam by
              rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hnodup_w.dedup],
          ← hfinset_eq,
          Finset.sum_image (fun a _ b _ hab ↦ by by_contra hne; exact hw_inj a b hne hab)]
        refine Finset.sum_congr rfl fun lam _ ↦ ?_
        congr 1; exact hval_h_eq hw_G (hs_Δ lam w (hw_bal lam)) (hs_coord lam w (hw_bal lam))
      have hdiff_rhs : DifferentiableAt ℂ (fun w ↦ MvPolynomial.eval w P_top *
          ∑ lam : R₀, y_j lam w ^ r.1 *
            (f (fun v ↦ UpperHalfPlane.ofComplex (s_j lam w v)) /
              E_k (fun v ↦ UpperHalfPlane.ofComplex (s_j lam w v)))) t₀ := by
        have hdiff_Ptop : DifferentiableAt ℂ (fun w : Fin g → ℂ ↦ MvPolynomial.eval w P_top) t₀ := by
          have heq : (fun w : Fin g → ℂ ↦ MvPolynomial.eval w P_top) =
              fun w ↦ ∑ d ∈ P_top.support, P_top.coeff d * ∏ i : Fin g, w i ^ d i :=
            _root_.funext fun w ↦ P_top.eval_eq' w
          rw [heq]
          refine DifferentiableAt.fun_sum fun d _ ↦ (differentiableAt_const _).mul ?_
          have hprod : ∀ s : Finset (Fin g),
              DifferentiableAt ℂ (fun w : Fin g → ℂ ↦ ∏ i ∈ s, w i ^ d i) t₀ := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp only [Finset.prod_empty]; exact differentiableAt_const (1 : ℂ)
            | insert a s ha ih =>
              simp_rw [Finset.prod_insert ha]
              exact (((differentiableAt_pi.mp differentiableAt_id) a).pow (d a)).mul ih
          exact hprod Finset.univ
        refine hdiff_Ptop.mul (DifferentiableAt.fun_sum fun lam _ ↦ ?_)
        have hmem : t₀ ∈ ball t₀ (ε_j lam) := mem_ball_self (hε_j lam)
        have hsub : ball t₀ (ε_j lam) ∈ 𝓝 t₀ := isOpen_ball.mem_nhds hmem
        have hf_at : DifferentiableAt ℂ
            (fun w ↦ f (fun v ↦ UpperHalfPlane.ofComplex (s_j lam w v))) t₀ :=
          (hf.1.comp (hs_diff lam) (hs_half lam)).differentiableAt hsub
        have hE_at : DifferentiableAt ℂ
            (fun w ↦ E_k (fun v ↦ UpperHalfPlane.ofComplex (s_j lam w v))) t₀ :=
          (hEk.1.comp (hs_diff lam) (hs_half lam)).differentiableAt hsub
        have hE_ne0 : E_k (fun v ↦ UpperHalfPlane.ofComplex (s_j lam t₀ v)) ≠ 0 :=
          hGE_spec _ (hs_Δ lam t₀ hmem) (by simpa only [hs_coord lam t₀ hmem] using (hG_parts ht₀).2.1)
        have hinv : DifferentiableAt ℂ
            (fun w ↦ (E_k (fun v ↦ UpperHalfPlane.ofComplex (s_j lam w v)))⁻¹) t₀ :=
          (differentiableAt_inv hE_ne0).comp t₀ hE_at
        simpa only [div_eq_mul_inv] using
          (((hy_j_diff lam).differentiableAt hsub).fun_pow r.1).fun_mul (hf_at.fun_mul hinv)
      exact (hdiff_rhs.congr_of_eventuallyEq heq_ev).differentiableWithinAt
    · intro t ht
      obtain ⟨hmon_t, _, hnodup_t, hcard_t⟩ := hroots_card ht
      dsimp only [S_tr]
      rw [show ((P.μ.map (MvPolynomial.eval t)).roots.map fun lam ↦ lam ^ r.1 * val_h t lam).sum =
          ∑ lam ∈ (P.μ.map (MvPolynomial.eval t)).roots.toFinset, lam ^ r.1 * val_h t lam by
            rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hnodup_t.dedup],
        Finset.mul_sum]
      refine (norm_sum_le _ _).trans ?_
      have hterm_le : ∀ lam ∈ (P.μ.map (MvPolynomial.eval t)).roots.toFinset,
          ‖MvPolynomial.eval t P_top * (lam ^ r.1 * val_h t lam)‖ ≤
            C₁ ^ r.1 * C₂ * (1 + ‖t‖) ^ (r.1 * N₁ + N₂) := by
        intro lam hlam
        have hrt := (Polynomial.mem_roots hmon_t.ne_zero).mp (Multiset.mem_toFinset.mp hlam)
        let p := P.pointOverRoot t (hG_parts ht).2.2.1 hrt
        let hs := S.hsection t (hG_parts ht).1 p (P.pointOverRoot_ι t (hG_parts ht).2.2.1 hrt)
        let z : HilbertHalfSpace F := fun v ↦ UpperHalfPlane.ofComplex (hs.choose_spec.choose t v)
        have hz_Δ := hs.choose_spec.choose_spec.2.2.2.1 t (mem_ball_self hs.choose_spec.choose_spec.1)
        have hz_coord := hs.choose_spec.choose_spec.2.2.2.2.1 t (mem_ball_self hs.choose_spec.choose_spec.1)
        have hz_eq : (fun i ↦ S.N i z / S.Δ z) = t := _root_.funext hz_coord
        have hz_E : E_k z ≠ 0 := hGE_spec z hz_Δ (by rw [hz_eq]; exact (hG_parts ht).2.1)
        have hval_eq : val_h t lam = f z / E_k z := by
          have hyz : S.η z P.y = lam := by
            rw [hs.choose_spec.choose_spec.2.2.2.2.2]; exact P.pointOverRoot_y t (hG_parts ht).2.2.1 hrt
          rw [← hyz]; exact hval_h_eq ht hz_Δ hz_coord
        have hrel_z := hRf_rel z hz_Δ hz_E
        rw [hz_eq] at hrel_z
        rw [show MvPolynomial.eval t P_top * (lam ^ r.1 * val_h t lam) =
          lam ^ r.1 * (MvPolynomial.eval t P_top * val_h t lam) by ring, norm_mul, norm_pow, hval_eq]
        calc ‖lam‖ ^ r.1 * ‖MvPolynomial.eval t P_top * (f z / E_k z)‖
            ≤ (C₁ * (1 + ‖t‖) ^ N₁) ^ r.1 * (C₂ * (1 + ‖t‖) ^ N₂) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC₁_bd t lam hrt) r.1)
                (hC₂_bd t _ hrel_z) (norm_nonneg _) (by positivity)
          _ = C₁ ^ r.1 * C₂ * (1 + ‖t‖) ^ (r.1 * N₁ + N₂) := by
              rw [mul_pow, ← pow_mul, pow_add, mul_comm N₁ r.1]; ring
      have hms := Finset.sum_le_card_nsmul _ _ _ hterm_le
      rw [Multiset.toFinset_card_of_nodup hnodup_t, hcard_t, nsmul_eq_mul] at hms
      exact hms.trans_eq (by ring)
  choose Q hQ using hS_poly
  let den : B_ℂ := S.ι_poly P_top * Polynomial.eval₂ S.ι_poly.toRingHom P.y (Polynomial.derivative P.μ)
  let num : B_ℂ := ∑ r : Fin d,
    Polynomial.eval₂ S.ι_poly.toRingHom P.y (lagrangeDivCoeff P.μ d r) * S.ι_poly (Q r)
  have hden_ne : den ≠ 0 := by
    refine mul_ne_zero (fun h0 ↦ hRf_top (S.hι_inj (h0.trans (map_zero S.ι_poly).symm))) ?_
    intro h0
    have hbez := congrArg (Polynomial.eval₂ S.ι_poly.toRingHom P.y) P.hbezout
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, P.hμ_eval, mul_zero,
      zero_add, h0, mul_zero, Polynomial.eval₂_C] at hbez
    exact P.hD_disc_ne (S.hι_inj (hbez.symm.trans (map_zero S.ι_poly).symm))
  obtain ⟨τ₀, hΔ0, _, hG0⟩ := S.exists_nonvanish_of_poly P hEk.1 hEk_ne hGtot_ne
  refine ⟨den, num, τ₀, hden_ne, ?_⟩
  have hopen := isOpen_halfSpaceSet.mem_nhds (fun v ↦ (τ₀ v).im_pos)
  have hΔc := S.hΔ.1.continuousOn.continuousAt hopen
  have hΔ0' : S.Δ (fun v ↦ UpperHalfPlane.ofComplex (τ₀ v : ℂ)) ≠ 0 := by
    simpa only [UpperHalfPlane.ofComplex_apply] using hΔ0
  have hG_c : ContinuousAt (fun x : InfinitePlace F → ℂ ↦ MvPolynomial.eval
      (fun i ↦ S.N i (fun v ↦ UpperHalfPlane.ofComplex (x v)) /
        S.Δ (fun v ↦ UpperHalfPlane.ofComplex (x v))) G_tot) (fun v ↦ (τ₀ v : ℂ)) :=
    (MvPolynomial.continuous_eval G_tot).continuousAt.comp
      (continuousAt_pi.mpr fun i ↦ ((S.hN i).1.continuousOn.continuousAt hopen).div hΔc hΔ0')
  have hG0' : MvPolynomial.eval (fun i ↦ S.N i (fun v ↦ UpperHalfPlane.ofComplex (τ₀ v : ℂ)) /
      S.Δ (fun v ↦ UpperHalfPlane.ofComplex (τ₀ v : ℂ))) G_tot ≠ 0 := by
    simpa only [UpperHalfPlane.ofComplex_apply] using hG0
  refine (hΔc.eventually_ne hΔ0').and (hG_c.eventually_ne hG0') |>.mono fun x ⟨hΔx, hGx⟩ ↦ ?_
  let z : HilbertHalfSpace F := fun v ↦ UpperHalfPlane.ofComplex (x v)
  let t : Fin g → ℂ := fun i ↦ S.N i z / S.Δ z
  have hEz : E_k z ≠ 0 := hGE_spec z hΔx (hG_parts hGx).2.1
  have hcomp : (S.η z).toRingHom.comp S.ι_poly.toRingHom = MvPolynomial.eval t :=
    RingHom.ext fun R ↦ S.eval_ι_poly hΔx R
  have hμ_yz : (P.μ.map (MvPolynomial.eval t)).eval (S.η z P.y) = 0 := by
    have h1 := congrArg (S.η z).toRingHom P.hμ_eval
    rw [map_zero, Polynomial.hom_eval₂, hcomp, ← Polynomial.eval_map] at h1; exact h1
  obtain ⟨hmon_t, hdeg_t, hnodup_t, _⟩ := hroots_card hGx
  have hy_mem : S.η z P.y ∈ (P.μ.map (MvPolynomial.eval t)).roots :=
    (Polynomial.mem_roots hmon_t.ne_zero).mpr hμ_yz
  have hnum_eval : S.η z num = MvPolynomial.eval t P_top *
      (Polynomial.derivative (P.μ.map (MvPolynomial.eval t))).eval (S.η z P.y) *
      (f z / E_k z) := by
    dsimp only [num]; rw [map_sum]
    have hterm (r : Fin d) : S.η z (Polynomial.eval₂ S.ι_poly.toRingHom P.y (lagrangeDivCoeff P.μ d r) *
        S.ι_poly (Q r)) =
        ((lagrangeDivCoeff (P.μ.map (MvPolynomial.eval t)) d r).eval (S.η z P.y)) * S_tr r t := by
      change (S.η z).toRingHom (Polynomial.eval₂ S.ι_poly.toRingHom P.y (lagrangeDivCoeff P.μ d r) *
        S.ι_poly (Q r)) = _
      rw [map_mul, Polynomial.hom_eval₂, hcomp,
        show (S.η z).toRingHom (S.ι_poly (Q r)) = MvPolynomial.eval t (Q r) from S.eval_ι_poly hΔx (Q r),
        ← hQ r t hGx, ← Polynomial.eval_map]
      congr 2; dsimp only [lagrangeDivCoeff]; rw [Polynomial.map_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by simp
    simp_rw [hterm]; dsimp only [S_tr]
    have hms_sum (g_f : ℂ → ℂ) :
        ((P.μ.map (MvPolynomial.eval t)).roots.map g_f).sum =
          ∑ lam ∈ (P.μ.map (MvPolynomial.eval t)).roots.toFinset, g_f lam := by
      rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hnodup_t.dedup]
    have hsum_eq : ∑ r : Fin d, (lagrangeDivCoeff (P.μ.map (MvPolynomial.eval t)) d r).eval (S.η z P.y) *
          (MvPolynomial.eval t P_top *
            ((P.μ.map (MvPolynomial.eval t)).roots.map fun lam ↦ lam ^ r.1 * val_h t lam).sum) =
        MvPolynomial.eval t P_top *
          ∑ lam ∈ (P.μ.map (MvPolynomial.eval t)).roots.toFinset,
            (∑ r : Fin d, (lagrangeDivCoeff (P.μ.map (MvPolynomial.eval t)) d r).eval (S.η z P.y) *
              lam ^ r.1) * val_h t lam := by
      simp_rw [hms_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum_eq, Finset.sum_eq_single (S.η z P.y)]
    · rw [(lagrangeDivCoeff_identities (P.μ.map (MvPolynomial.eval t)) hdeg_t.le
          (S.η z P.y) (S.η z P.y)).2,
        hval_h_eq hGx hΔx (fun _ ↦ rfl)]; ring
    · intro lam hlam hne
      have hlam_rt := (Polynomial.mem_roots hmon_t.ne_zero).mp (Multiset.mem_toFinset.mp hlam)
      have hid := (lagrangeDivCoeff_identities (P.μ.map (MvPolynomial.eval t)) hdeg_t.le lam (S.η z P.y)).1
      rw [hlam_rt, hμ_yz, sub_self] at hid
      rw [(mul_eq_zero.mp hid).resolve_left (sub_ne_zero.mpr hne), zero_mul]
    · intro h; exact absurd (Multiset.mem_toFinset.mpr hy_mem) h
  have hden_eval : S.η z den = MvPolynomial.eval t P_top *
      (Polynomial.derivative (P.μ.map (MvPolynomial.eval t))).eval (S.η z P.y) := by
    dsimp only [den]
    change (S.η z).toRingHom (S.ι_poly P_top *
      Polynomial.eval₂ S.ι_poly.toRingHom P.y (Polynomial.derivative P.μ)) = _
    rw [map_mul, show (S.η z).toRingHom (S.ι_poly P_top) = MvPolynomial.eval t P_top from
        S.eval_ι_poly hΔx P_top,
      Polynomial.hom_eval₂, hcomp, ← Polynomial.eval_map, ← Polynomial.derivative_map]; rfl
  refine ⟨hΔx, ?_⟩
  change S.η z den * f z = S.η z num * E_k z
  rw [hnum_eval, hden_eval]; field_simp [hEz]

end SiegelTraceDescent

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
