module

public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.OpenHolomorphic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Domain Property & Derivation Rules on Holomorphic Open Balls

1. `isDomain_holomorphicOnBall`: `HolomorphicOnOpen F (Metric.ball z₀ r)` is an integral domain
   for `0 < r` via convexity of balls and the 1D identity theorem along `openLineVec`.
2. `fderiv_ball_deriv_eval_rules`, `der_eval_poly_eq`, `restrictOpenHolAlg`: elementary Fréchet
   derivation rules and open restriction for `HolomorphicOnOpen`.
-/

@[expose] public section

noncomputable section

open Complex Filter NumberField NumberField.InfinitePlace
open Lib.HilbertModularForms
open scoped Classical NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

section BallDomain

private lemma openLineVec_mem_convex {F : Type} [Field F] {S : Set (InfinitePlace F → ℂ)}
    (hS : Convex ℝ S) {u w : InfinitePlace F → ℂ} {a b : ℂ}
    (ha : openLineVec u w a ∈ S) (hb : openLineVec u w b ∈ S)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    openLineVec u w ((s : ℂ) * a + (t : ℂ) * b) ∈ S := by
  have heq : openLineVec u w ((s : ℂ) * a + (t : ℂ) * b) =
      s • openLineVec u w a + t • openLineVec u w b := by
    ext p
    have hstC : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
    simp only [openLineVec, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    calc
      (1 - ((s : ℂ) * a + (t : ℂ) * b)) * u p + ((s : ℂ) * a + (t : ℂ) * b) * w p
          = (((s : ℂ) + (t : ℂ)) - ((s : ℂ) * a + (t : ℂ) * b)) * u p +
            ((s : ℂ) * a + (t : ℂ) * b) * w p := by rw [hstC]
      _ = (s : ℂ) * ((1 - a) * u p + a * w p) + (t : ℂ) * ((1 - b) * u p + b * w p) := by ring
  rw [heq]
  exact hS ha hb hs ht hst

/-- On an open ball `Metric.ball z₀ r` (`0 < r`), `HolomorphicOnOpen F (Metric.ball z₀ r)` is
an integral domain. -/
theorem isDomain_holomorphicOnBall {F : Type} [Field F] [NumberField F]
    (z₀ : InfinitePlace F → ℂ) {r : ℝ} (hr : 0 < r) :
    IsDomain (HolomorphicOnOpen F (Metric.ball z₀ r)) := by
  let V := Metric.ball z₀ r
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hz₀ : z₀ ∈ V := Metric.mem_ball_self hr
  have : Nontrivial (HolomorphicOnOpen F V) := ⟨⟨1, 0, fun h ↦ by
    have h0 := congrArg (fun f : HolomorphicOnOpen F V ↦ f.eval hz₀) h
    simp at h0⟩⟩
  have hnz : NoZeroDivisors (HolomorphicOnOpen F V) := ⟨fun {f g} hfg ↦ by
    by_contra hne
    rcases not_or.mp hne with ⟨hf, hg⟩
    have hf_nz : ∃ u : InfinitePlace F → ℂ, ∃ hu : u ∈ V, f.eval hu ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hf (HolomorphicOnOpen.ext hall)
    obtain ⟨u, hu, hfu⟩ := hf_nz
    have hfu' : f.toFun u ≠ 0 := by rwa [HolomorphicOnOpen.toFun_of_mem hu]
    have hf_cont : ContinuousAt f.toFun u :=
      ((f.2 u hu).differentiableAt (hV_open.mem_nhds hu)).continuousAt
    obtain ⟨δ, hδ, hδ_sub⟩ :=
      Metric.mem_nhds_iff.mp (Filter.inter_mem (hV_open.mem_nhds hu)
        (hf_cont.eventually_ne hfu'))
    have hg_ball : ∀ y ∈ Metric.ball u δ, g.toFun y = 0 := fun y hy ↦ by
      obtain ⟨hyV, hfy⟩ := hδ_sub hy
      have h0 : (f * g).eval hyV = 0 := by rw [hfg]; rfl
      rw [HolomorphicOnOpen.eval_mul] at h0
      have hfy' : f.eval hyV ≠ 0 := by simpa [HolomorphicOnOpen.toFun_of_mem hyV] using hfy
      simpa [HolomorphicOnOpen.toFun_of_mem hyV] using (mul_eq_zero.mp h0).resolve_left hfy'
    apply hg
    ext w hw
    let Ω : Set ℂ := openLineVec u w ⁻¹' V
    have hΩ_cont : Continuous (openLineVec u w) :=
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    have hΩ_open : IsOpen Ω := hV_open.preimage hΩ_cont
    have hΩ_conv : Convex ℝ Ω := fun a ha b hb s t hs ht hst ↦
      openLineVec_mem_convex (convex_ball z₀ r) ha hb hs ht hst
    have hΩ_pre : IsPreconnected Ω := hΩ_conv.isPreconnected
    have h0Ω : (0 : ℂ) ∈ Ω := by simpa [Ω, openLineVec] using hu
    have h1Ω : (1 : ℂ) ∈ Ω := by simpa [Ω, openLineVec] using hw
    have hdiff : DifferentiableOn ℂ (fun t : ℂ ↦ g.toFun (openLineVec u w t)) Ω := fun t ht ↦ by
      have hg_at : DifferentiableAt ℂ g.toFun (openLineVec u w t) :=
        (g.2 (openLineVec u w t) ht).differentiableAt (hV_open.mem_nhds ht)
      have hline : Differentiable ℂ (openLineVec u w) :=
        ((differentiable_const (1 : ℂ)).sub differentiable_id).smul_const u |>.add
          (differentiable_id.smul_const w)
      exact (hg_at.comp t (hline t)).differentiableWithinAt
    have han : AnalyticOnNhd ℂ (fun t : ℂ ↦ g.toFun (openLineVec u w t)) Ω :=
      hdiff.analyticOnNhd hΩ_open
    have hev0 : (fun t : ℂ ↦ g.toFun (openLineVec u w t)) =ᶠ[𝓝 (0 : ℂ)] 0 := by
      have hmem0 : openLineVec u w 0 ∈ Metric.ball u δ := by
        simpa [openLineVec] using Metric.mem_ball_self (x := u) hδ
      have hnear : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), openLineVec u w t ∈ Metric.ball u δ :=
        hΩ_cont.continuousAt.eventually_mem
          ((Metric.isOpen_ball (x := u) (ε := δ)).mem_nhds hmem0)
      filter_upwards [hnear] with t ht
      exact hg_ball _ ht
    have hval := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ_pre h0Ω hev0 h1Ω
    simpa [openLineVec, HolomorphicOnOpen.toFun_of_mem hw] using hval⟩
  exact NoZeroDivisors.to_isDomain _

lemma fderiv_ball_deriv_eval_rules {F : Type} [Field F] [NumberField F]
    {V : Set (InfinitePlace F → ℂ)} (hV_open : IsOpen V)
    {z₁ : InfinitePlace F → ℂ} (hz₁ : z₁ ∈ V) (v : InfinitePlace F → ℂ) :
    let der : HolomorphicOnOpen F V → ℂ := fun f ↦ fderiv ℂ f.toFun z₁ v
    (∀ f g, der (f + g) = der f + der g) ∧
    (∀ c : ℂ, der (algebraMap ℂ (HolomorphicOnOpen F V) c) = 0) ∧
    (∀ f g, der (f * g) = f.eval hz₁ * der g + g.eval hz₁ * der f) := by
  intro der
  have hdiff (f : HolomorphicOnOpen F V) : DifferentiableAt ℂ f.toFun z₁ :=
    (f.2 z₁ hz₁).differentiableAt (hV_open.mem_nhds hz₁)
  refine ⟨fun f g ↦ ?_, fun c ↦ ?_, fun f g ↦ ?_⟩
  · have hcong : (f + g).toFun =ᶠ[𝓝 z₁] f.toFun + g.toFun := by
      filter_upwards [hV_open.mem_nhds hz₁] with z hz
      exact (HolomorphicOnOpen.toFun_of_mem hz).trans
        (by rw [HolomorphicOnOpen.eval_add, ← HolomorphicOnOpen.toFun_of_mem hz,
          ← HolomorphicOnOpen.toFun_of_mem hz]; rfl)
    have hf := ((hdiff f).hasFDerivAt.add (hdiff g).hasFDerivAt).congr_of_eventuallyEq hcong
    dsimp only [der]
    rw [hf.fderiv]
    rfl
  · have hcong : (algebraMap ℂ (HolomorphicOnOpen F V) c).toFun =ᶠ[𝓝 z₁]
        Function.const (InfinitePlace F → ℂ) c := by
      filter_upwards [hV_open.mem_nhds hz₁] with z hz
      rw [HolomorphicOnOpen.toFun_of_mem hz]
      rfl
    have hf := (hasFDerivAt_const (𝕜 := ℂ) c z₁).congr_of_eventuallyEq hcong
    dsimp only [der]
    rw [hf.fderiv]
    rfl
  · have hcong : (f * g).toFun =ᶠ[𝓝 z₁] f.toFun * g.toFun := by
      filter_upwards [hV_open.mem_nhds hz₁] with z hz
      exact (HolomorphicOnOpen.toFun_of_mem hz).trans
        (by rw [HolomorphicOnOpen.eval_mul, ← HolomorphicOnOpen.toFun_of_mem hz,
          ← HolomorphicOnOpen.toFun_of_mem hz]; rfl)
    have hf := ((hdiff f).hasFDerivAt.mul (hdiff g).hasFDerivAt).congr_of_eventuallyEq hcong
    dsimp only [der]
    rw [hf.fderiv]
    simp [HolomorphicOnOpen.toFun_of_mem hz₁]

lemma der_eval_poly_eq {R B : Type*} [CommRing R] [CommRing B]
    (ψ : R →+* B) (ev₀ : B →+* ℂ) (der : B → ℂ)
    (h_add : ∀ a b, der (a + b) = der a + der b)
    (h_mul : ∀ a b, der (a * b) = ev₀ a * der b + ev₀ b * der a)
    (h_one : der 1 = 0)
    (h_R : ∀ r : R, der (ψ r) = 0)
    (b : B) (P : Polynomial R) :
    der (P.eval₂ ψ b) = ev₀ (P.derivative.eval₂ ψ b) * der b := by
  have hpow : ∀ n : ℕ, der (b ^ n) = (n : ℂ) * ev₀ b ^ (n - 1) * der b := by
    intro n
    induction n with
    | zero => rw [pow_zero, h_one]; simp
    | succ n ih =>
      rw [pow_succ, h_mul, ih, map_pow]
      rcases n with _ | n
      · simp
      · simp only [Nat.cast_succ, Nat.succ_sub_one]
        rw [pow_succ]
        ring
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, h_add, map_add, hp, hq]
    ring
  | monomial n c =>
    simp only [Polynomial.eval₂_monomial, Polynomial.derivative_monomial]
    rw [h_mul, hpow, h_R c, mul_zero, add_zero, map_mul, map_mul, map_mul, map_natCast, map_natCast,
      map_pow]
    ring

/-- Restriction algebra homomorphism between open subsets of `InfinitePlace F → ℂ`. -/
def restrictOpenHolAlg {F : Type} [Field F] [NumberField F] {V₀ V : Set (InfinitePlace F → ℂ)}
    (hV₀ : IsOpen V₀) (hV : IsOpen V) (hsub : V ⊆ V₀) :
    HolomorphicOnOpen F V₀ →ₐ[ℂ] HolomorphicOnOpen F V where
  toFun f :=
    ⟨fun z ↦ f.eval (hsub z.2), fun z hz ↦ by
      have hd := (f.2 z (hsub hz)).differentiableAt (hV₀.mem_nhds (hsub hz))
      refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hV.mem_nhds hz] with w hw
      rw [extendZero_apply_of_mem V hw, ← HolomorphicOnOpen.toFun_of_mem (hsub hw)]
      rfl⟩
  map_one' := by ext z hz; rfl
  map_mul' f g := by ext z hz; rfl
  map_zero' := by ext z hz; rfl
  map_add' f g := by ext z hz; rfl
  commutes' c := by ext z hz; rfl

end BallDomain

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
