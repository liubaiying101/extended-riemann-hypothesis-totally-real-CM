module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Holomorphic Maps of Deficient Rank Have Uncountable Fibres (`SchemeModel.HolomorphicRank`)

Pure several-complex-variables input for the scheme model:

* `exists_not_countable_fiber_of_not_injective_fderiv`: a holomorphic map on a nonempty open
  subset of a finite-dimensional complex space whose derivative is nowhere injective has an
  uncountable fibre.
* `exists_not_countable_fiber_of_lt`: dimension drop `ℂⁿ → ℂᵈ`, `d < n`.
* `exists_hasFDerivAt_equiv_of_countable_fibers`: a holomorphic map `ℂⁿ → ℂⁿ` with countable
  fibres has an invertible derivative somewhere.

The proof is by strong induction on the dimension. If the derivative vanishes identically on a
ball, the map is constant there. Otherwise some component `f = φ_j` has `f' = Df(p) ≠ 0`; with
`f' v₀ = 1` the map `G x = x + (f x - f p - f' (x - p)) • v₀` has derivative `id` at `p` and
satisfies `f x = f p + f' (G x - p)`, so the local inverse of `G` restricted to the hyperplane
`p + ker f'` parametrises a piece of the level set `f = f p`, on which `φ` again has nowhere
injective derivative.
-/

@[expose] public section

noncomputable section

open Complex Filter Function Metric Set Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A nonempty open subset of a nontrivial complex normed space is uncountable. -/
theorem not_countable_of_isOpen_of_nonempty [Nontrivial E] {s : Set E} (hs : IsOpen s)
    (hne : s.Nonempty) : ¬ s.Countable := by
  intro hc
  obtain ⟨x, hxs, hxc⟩ := (hc.dense_compl ℂ).inter_open_nonempty s hs hne
  exact hxc hxs

variable [FiniteDimensional ℂ E]

/-- **Slicing step.** If `φ` is holomorphic on the open set `U` with nowhere injective derivative
and `Dφ(p) ≠ 0` at some `p ∈ U`, then there is a holomorphic injective parametrisation
`ψ : V → U` of a piece of a level hypersurface of a component of `φ`, defined on a nonempty open
subset `V` of a proper subspace `K`, such that `φ ∘ ψ` again has nowhere injective derivative. -/
theorem exists_slice_of_fderiv_ne_zero {d : ℕ} {U : Set E} (hU : IsOpen U)
    {φ : E → Fin d → ℂ} (hφ : DifferentiableOn ℂ φ U)
    (hrank : ∀ q ∈ U, ¬ Function.Injective (fderiv ℂ φ q)) {p : E} (hp : p ∈ U)
    (hp' : fderiv ℂ φ p ≠ 0) :
    ∃ (K : Submodule ℂ E) (V : Set K) (ψ : K → E),
      Module.finrank ℂ K < Module.finrank ℂ E ∧ IsOpen V ∧ V.Nonempty ∧ Set.InjOn ψ V ∧
        Set.MapsTo ψ V U ∧ DifferentiableOn ℂ (φ ∘ ψ) V ∧
        ∀ k ∈ V, ¬ Function.Injective (fderiv ℂ (φ ∘ ψ) k) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨j, v₁, hj⟩ : ∃ j v₁, fderiv ℂ φ p v₁ j ≠ 0 := by
    by_contra h
    push Not at h
    exact hp' (by ext v j; simpa using h j v)
  set f : E → ℂ := fun z => φ z j with hf
  have hfd : ∀ q ∈ U,
      HasFDerivAt f ((ContinuousLinearMap.proj j).comp (fderiv ℂ φ q)) q := fun q hq =>
    hasFDerivAt_pi'.1 (hφ.differentiableAt (hU.mem_nhds hq)).hasFDerivAt j
  set f' : E →L[ℂ] ℂ := (ContinuousLinearMap.proj j).comp (fderiv ℂ φ p) with hf'
  have hf'v₁ : f' v₁ ≠ 0 := hj
  set v₀ : E := (f' v₁)⁻¹ • v₁ with hv₀
  have hf'v₀ : f' v₀ = 1 := by
    rw [hv₀, map_smul, smul_eq_mul, inv_mul_cancel₀ hf'v₁]
  set G : E → E := fun x => x + (f x - f p - (f' x - f' p)) • v₀ with hG
  have hGd : ∀ q ∈ U, HasFDerivAt G (ContinuousLinearMap.id ℂ E +
      ((ContinuousLinearMap.proj j).comp (fderiv ℂ φ q) - f').smulRight v₀) q := fun q hq =>
    (hasFDerivAt_id q).add
      ((((hfd q hq).sub_const (f p)).sub (f'.hasFDerivAt.sub_const (f' p))).smul_const v₀)
  have hGp : HasFDerivAt G ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) p := by
    refine (hGd p hp).congr_fderiv ?_
    ext v
    simp [hf']
  have hGc : ContDiffAt ℂ 1 G p :=
    (DifferentiableOn.contDiffOn_of_finiteDimensional
      (fun q hq => (hGd q hq).differentiableAt.differentiableWithinAt) hU).contDiffAt
      (hU.mem_nhds hp)
  set Φ := hGc.toOpenPartialHomeomorph G hGp one_ne_zero with hΦ
  have hΦcoe : ∀ x, Φ x = G x := fun _ => rfl
  have hpS : p ∈ Φ.source := hGc.mem_toOpenPartialHomeomorph_source hGp one_ne_zero
  have hGpp : G p = p := by simp [hG]
  have hpT : p ∈ Φ.target := by
    simpa [hGpp] using hGc.image_mem_toOpenPartialHomeomorph_target hGp one_ne_zero
  have hsymm_p : Φ.symm p = p := by
    have := Φ.left_inv hpS
    rwa [hΦcoe, hGpp] at this
  have hsymmc : ContDiffAt ℂ 1 Φ.symm p :=
    Φ.contDiffAt_symm hpT (by rw [hsymm_p]; exact hGp) (by rw [hsymm_p]; exact hGc)
  have hev : ∀ᶠ y in 𝓝 p, y ∈ Φ.target ∧ DifferentiableAt ℂ Φ.symm y ∧ Φ.symm y ∈ U := by
    have h1 := Φ.open_target.eventually_mem hpT
    have h2 := (hsymmc.eventually (by simp)).mono fun y hy => hy.differentiableAt one_ne_zero
    have h3 : ∀ᶠ y in 𝓝 p, Φ.symm y ∈ U :=
      hsymmc.continuousAt.eventually_mem (by rw [hsymm_p]; exact hU.mem_nhds hp)
    filter_upwards [h1, h2, h3] with y a b c using ⟨a, b, c⟩
  obtain ⟨N, hNsub, hNo, hpN⟩ := _root_.eventually_nhds_iff.1 hev
  let K : Submodule ℂ E := LinearMap.ker (f' : E →ₗ[ℂ] ℂ)
  let ι : K → E := fun k => p + (k : E)
  have hιd : ∀ k, HasFDerivAt ι K.subtypeL k := fun k => (K.subtypeL.hasFDerivAt).const_add p
  refine ⟨K, ι ⁻¹' N, fun k => Φ.symm (ι k), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Submodule.finrank_lt
    intro h
    have h0 : v₀ ∈ K := h ▸ Submodule.mem_top
    have h1 : f' v₀ = 0 := h0
    rw [hf'v₀] at h1
    exact one_ne_zero h1
  · exact hNo.preimage (continuous_const.add continuous_subtypeVal)
  · exact ⟨0, by simpa [ι] using hpN⟩
  · intro k hk k' hk' h
    have e1 : Φ (Φ.symm (ι k)) = ι k := Φ.right_inv (hNsub _ hk).1
    have e2 : Φ (Φ.symm (ι k')) = ι k' := Φ.right_inv (hNsub _ hk').1
    have h' : Φ.symm (ι k) = Φ.symm (ι k') := h
    have e3 : ι k = ι k' := by rw [← e1, ← e2, h']
    exact Subtype.ext (add_left_cancel e3)
  · intro k hk
    exact (hNsub _ hk).2.2
  · intro k hk
    exact ((hφ.differentiableAt (hU.mem_nhds (hNsub _ hk).2.2)).comp k
      (((hNsub _ hk).2.1).comp k (hιd k).differentiableAt)).differentiableWithinAt
  · intro k hk
    obtain ⟨hT, hD, hqU⟩ := hNsub _ hk
    set q := Φ.symm (ι k) with hq
    have hGq : G q = ι k := Φ.right_inv hT
    obtain ⟨u, hu, hφu⟩ : ∃ u, u ≠ 0 ∧ fderiv ℂ φ q u = 0 := by
      have h := hrank q hqU
      simp only [Function.Injective] at h
      push Not at h
      obtain ⟨v, w, h1, h2⟩ := h
      exact ⟨v - w, sub_ne_zero.2 h2, by rw [map_sub, h1, sub_self]⟩
    set A := fderiv ℂ Φ.symm (ι k) with hA
    have hAd : HasFDerivAt Φ.symm A (G q) := by rw [hGq]; exact hD.hasFDerivAt
    have hcomp := hAd.comp q (hGd q hqU)
    have hid : HasFDerivAt (Φ.symm ∘ G) (ContinuousLinearMap.id ℂ E) q :=
      (hasFDerivAt_id q).congr_of_eventuallyEq
        ((Φ.eventually_left_inverse (Φ.map_target hT)).mono fun y hy => hy)
    have hAD := hcomp.unique hid
    have hmem : u - f' u • v₀ ∈ K := by
      change f' (u - f' u • v₀) = 0
      rw [map_sub, map_smul, hf'v₀, smul_eq_mul, mul_one, sub_self]
    have hAu : A (u - f' u • v₀) = u := by
      have h := congrArg (fun L : E →L[ℂ] E => L u) hAD
      simpa [hφu, sub_eq_add_neg] using h
    have hψ : HasFDerivAt (fun k => Φ.symm (ι k)) (A.comp K.subtypeL) k :=
      HasFDerivAt.comp k hD.hasFDerivAt (hιd k)
    have hφψ : HasFDerivAt (φ ∘ fun k => Φ.symm (ι k))
        ((fderiv ℂ φ q).comp (A.comp K.subtypeL)) k :=
      (hφ.differentiableAt (hU.mem_nhds hqU)).hasFDerivAt.comp k hψ
    rw [hφψ.fderiv]
    intro hinj
    have h0 : (⟨u - f' u • v₀, hmem⟩ : K) = 0 := hinj (by simp [hAu, hφu])
    have h1 : u - f' u • v₀ = 0 := congrArg Subtype.val h0
    rw [h1, map_zero] at hAu
    exact hu hAu.symm

/-- Inductive form of `exists_not_countable_fiber_of_not_injective_fderiv`. -/
theorem exists_not_countable_fiber_aux (N : ℕ) :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (d : ℕ)
      (U : Set E) (φ : E → Fin d → ℂ), Module.finrank ℂ E = N → IsOpen U → U.Nonempty →
      DifferentiableOn ℂ φ U → (∀ q ∈ U, ¬ Function.Injective (fderiv ℂ φ q)) →
      ∃ c, ¬ (U ∩ φ ⁻¹' {c}).Countable := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro E _ _ _ d U φ hN hU hne hφ hrank
  obtain ⟨p, hp⟩ := hne
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 hU p hp
  by_cases hall : ∀ q ∈ ball p r, fderiv ℂ φ q = 0
  · have : Nontrivial E := by
      by_contra hE
      rw [not_nontrivial_iff_subsingleton] at hE
      exact hrank p hp (Function.injective_of_subsingleton _)
    have hsub : ball p r ⊆ U ∩ φ ⁻¹' {φ p} := fun x hx =>
      ⟨hB hx, isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball p r).isPreconnected
        (hφ.mono hB) (fun q hq => hall q hq) hx (mem_ball_self hr)⟩
    exact ⟨φ p, fun hc => not_countable_of_isOpen_of_nonempty isOpen_ball
      ⟨p, mem_ball_self hr⟩ (hc.mono hsub)⟩
  · push Not at hall
    obtain ⟨q, hq, hq'⟩ := hall
    obtain ⟨K, V, ψ, hK, hVo, hVne, hinj, hmaps, hdiff, hrk⟩ :=
      exists_slice_of_fderiv_ne_zero hU hφ hrank (hB hq) hq'
    obtain ⟨c, hc⟩ := ih _ (hN ▸ hK) K d V (φ ∘ ψ) rfl hVo hVne hdiff hrk
    refine ⟨c, fun hcount => hc ?_⟩
    refine Set.countable_of_injective_of_countable_image (f := ψ)
      (hinj.mono Set.inter_subset_left) (hcount.mono ?_)
    rintro _ ⟨k, ⟨hkV, hkc⟩, rfl⟩
    exact ⟨hmaps hkV, hkc⟩

/-- A holomorphic map on a nonempty open subset of a finite-dimensional complex space whose
derivative is nowhere injective has an uncountable fibre. -/
theorem exists_not_countable_fiber_of_not_injective_fderiv {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ} {U : Set E} (hU : IsOpen U)
    (hne : U.Nonempty) {φ : E → Fin d → ℂ} (hφ : DifferentiableOn ℂ φ U)
    (hrank : ∀ q ∈ U, ¬ Function.Injective (fderiv ℂ φ q)) :
    ∃ c, ¬ (U ∩ φ ⁻¹' {c}).Countable :=
  exists_not_countable_fiber_aux _ E d U φ rfl hU hne hφ hrank

/-- Dimension drop: `d < n` forces an uncountable fibre. -/
theorem exists_not_countable_fiber_of_lt {n d : ℕ} (hd : d < n) {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hne : U.Nonempty) {φ : (Fin n → ℂ) → Fin d → ℂ}
    (hφ : DifferentiableOn ℂ φ U) : ∃ c, ¬ (U ∩ φ ⁻¹' {c}).Countable := by
  refine exists_not_countable_fiber_of_not_injective_fderiv hU hne hφ fun q _ hinj => ?_
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := (fderiv ℂ φ q : (Fin n → ℂ) →ₗ[ℂ] (Fin d → ℂ))) hinj
  simp only [Module.finrank_fin_fun] at h
  omega

/-- Equidimensional case: countable fibres force an invertible derivative somewhere. -/
theorem exists_hasFDerivAt_equiv_of_countable_fibers {n : ℕ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hne : U.Nonempty) {φ : (Fin n → ℂ) → Fin n → ℂ}
    (hφ : DifferentiableOn ℂ φ U) (hfib : ∀ c, (U ∩ φ ⁻¹' {c}).Countable) :
    ∃ q ∈ U, ∃ D : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ), HasFDerivAt φ (D : _ →L[ℂ] _) q := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hc⟩ := exists_not_countable_fiber_of_not_injective_fderiv hU hne hφ
    fun q hq hinj => by
      let D : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) := (LinearEquiv.ofInjectiveEndo
        (fderiv ℂ φ q : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) hinj).toContinuousLinearEquiv
      refine hcon q hq D ((hφ.differentiableAt (hU.mem_nhds hq)).hasFDerivAt.congr_fderiv ?_)
      ext v i
      simp [D]
  exact hc (hfib c)

end Lib.HilbertModularForms.Silliman.Rationality

end
