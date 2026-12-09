module

public import Lib.HilbertModularForms.Silliman.Rationality.AugCuspEscape
public import Lib.HilbertModularForms.Silliman.Rationality.AugThetaForms
public import Lib.HilbertModularForms.Silliman.Rationality.RatioStabilizer
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspLimits
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Concrete Cusp Escape for the Augmented Theta Coordinates (`AugCuspSheets`)

Discharges the `hno_common` and `hcusp` hypotheses of `ComplexSheetSurjectivity` /
`AugComplexModel` for the concrete forms `rmAugNullForm`:

* `exists_aug_cusp_escape`: for any cone Noether normalization `Λ` of the augmented theta
  coordinates with `1 ≤ d`, there is a unimodular shear `Λ'` and a nonzero polynomial `B_cusp`
  such that `f₀ = Λ'₀ · θ`, `f_k = Λ'_{k+1} · θ` have no common zero on `ℍ^F`, and along every
  sequence `δ⁻¹ • z_n` running into a cusp (`z_n → i∞`, `δ ∈ GL₂⁺(F)`) the ratios `f_k / f₀`
  cannot converge to a point outside `V(B_cusp)`.
-/

@[expose] public section

noncomputable section

open Complex Filter MvPolynomial NumberField NumberField.InfinitePlace Polynomial Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
theorem holomorphic_sum_smul_apply {ι : Type} [Fintype ι] (a : ι → ℂ)
    (θ : ι → HolomorphicHalfSpaceRing F) (τ : HilbertHalfSpace F) :
    (∑ i, a i • θ i).1 τ = ∑ i, a i * (θ i).1 τ := by
  let evτ : HolomorphicHalfSpaceRing F →ₐ[ℂ] ℂ :=
    { toFun := fun f ↦ f.1 τ, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  change evτ (∑ i, a i • θ i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl

/-- **Concrete cusp escape:** sheared Noether normalization of the augmented theta coordinates
with no common zero and with all cusp limits of the ratios inside `V(B_cusp)`. -/
theorem exists_aug_cusp_escape (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (cl : NarrowClassGroup F) {p0 : ℕ} {e : F} (he : IsOddPolChoice (P.t cl) p0 e) {n r : ℕ}
    (hn : Odd n) (hr : Odd r) (hr1 : 1 < r)
    (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0)
    [Fintype (RMLevelIndex (P.t cl) e (r * r * n))] {d : ℕ} (hd : 1 ≤ d)
    {Λ : Fin (d + 1) → RMLevelIndex (P.t cl) e (r * r * n) ⊕ Unit → ℂ}
    (hNN : letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
      TauCeti.IsNoetherNormalization.{0} ℂ Λ
        (fun i ↦ algebraMap (HolomorphicHalfSpaceRing F)
          (FractionRing (HolomorphicHalfSpaceRing F)) (rmAugNullForm P cl he hn hr i)))
    (hΛ0 : ∑ i, Λ 0 i • rmAugNullForm P cl he hn hr i ≠ 0) :
    letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
    ∃ (Λ' : Fin (d + 1) → RMLevelIndex (P.t cl) e (r * r * n) ⊕ Unit → ℂ)
      (B_cusp : MvPolynomial (Fin d) ℂ),
      TauCeti.IsNoetherNormalization.{0} ℂ Λ'
        (fun i ↦ algebraMap (HolomorphicHalfSpaceRing F)
          (FractionRing (HolomorphicHalfSpaceRing F)) (rmAugNullForm P cl he hn hr i)) ∧
      (∑ i, Λ' 0 i • rmAugNullForm P cl he hn hr i) ≠ 0 ∧
      (∀ τ : HilbertHalfSpace F, (∑ i, Λ' 0 i • rmAugNullForm P cl he hn hr i).1 τ ≠ 0 ∨
        ∃ k : Fin d, (∑ i, Λ' k.succ i • rmAugNullForm P cl he hn hr i).1 τ ≠ 0) ∧
      B_cusp ≠ 0 ∧
      ∀ δ ∈ GL2Plus F, ∀ z : ℕ → HilbertHalfSpace F, Tendsto z atTop (atImInfty (F := F)) →
        ∀ x : Fin d → ℂ, MvPolynomial.eval x B_cusp ≠ 0 →
          ¬ ((∀ m, (∑ i, Λ' 0 i • rmAugNullForm P cl he hn hr i).1 (δ⁻¹ • z m) ≠ 0) ∧
            Tendsto (fun m k ↦
              (∑ i, Λ' (Fin.succ k) i • rmAugNullForm P cl he hn hr i).1 (δ⁻¹ • z m) /
                (∑ i, Λ' 0 i • rmAugNullForm P cl he hn hr i).1 (δ⁻¹ • z m)) atTop (𝓝 x)) := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  set θ := rmAugNullForm P cl he hn hr with hθ
  set w0 : ℤ := ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) with hw0
  obtain ⟨Mc, L, hL_ne, hL_wit, hL_all⟩ := exists_finite_cusp_limit_rays hF P cl he hn hr hr1 hM
  have hL_cone (ν : Fin Mc) : TauCeti.LiesOnCone ℂ
      (fun i ↦ algebraMap (HolomorphicHalfSpaceRing F)
        (FractionRing (HolomorphicHalfSpaceRing F)) (θ i)) (L ν) := by
    obtain ⟨δ, -, hδ⟩ := hL_wit ν
    exact cuspLimit_liesOnCone θ (δ := δ) (L := L ν) hδ
  obtain ⟨Λ', B_cusp, hNN', hΛ'0, hnc, hcusp_ne, hB_ne, hB⟩ :=
    exists_sheared_noetherNorm_cusp_escape hd (θ := θ)
      (exists_rmAugNullForm_ne_zero P cl he hn hr hr1) hNN hΛ0 (L_cusp := L)
      (fun ν ↦ ⟨Sum.inr (), hL_ne ν⟩) hL_cone
  refine ⟨Λ', B_cusp, hNN', hΛ'0, hnc, hB_ne, fun δ hδ z hz x hx ⟨hf0, htend⟩ ↦ hx ?_⟩
  obtain ⟨ν, c, hc, hlim⟩ := hL_all δ⁻¹ (inv_mem hδ)
  -- Cusp limits of linear combinations of the coordinates.
  have hlin (a : RMLevelIndex (P.t cl) e (r * r * n) ⊕ Unit → ℂ) :
      Tendsto (fun m ↦ slash w0 δ⁻¹ (∑ i, a i • θ i).1 (z m)) atTop
        (𝓝 (c * ∑ i, a i * L ν i)) := by
    have hsum : Tendsto (fun τ ↦ ∑ i, a i * slash w0 δ⁻¹ (θ i).1 τ) (atImInfty (F := F))
        (𝓝 (∑ i, a i * (c * L ν i))) :=
      tendsto_finsetSum _ fun i _ ↦ (hlim i).const_mul (a i)
    have heq : (fun τ ↦ slash w0 δ⁻¹ (∑ i, a i • θ i).1 τ) =
        fun τ ↦ ∑ i, a i * slash w0 δ⁻¹ (θ i).1 τ := by
      funext τ
      simp only [slash]
      rw [holomorphic_sum_smul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hval : ∑ i, a i * (c * L ν i) = c * ∑ i, a i * L ν i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← hval]
    exact (heq ▸ hsum).comp hz
  have hratio (k : Fin d) : Tendsto (fun m ↦ (∑ i, Λ' k.succ i • θ i).1 (δ⁻¹ • z m) /
      (∑ i, Λ' 0 i • θ i).1 (δ⁻¹ • z m)) atTop
      (𝓝 ((∑ i, Λ' k.succ i * L ν i) / (∑ i, Λ' 0 i * L ν i))) := by
    have hdiv := (hlin (Λ' k.succ)).div (hlin (Λ' 0)) (mul_ne_zero hc (hcusp_ne ν))
    rw [mul_div_mul_left _ _ hc] at hdiv
    refine hdiv.congr fun m ↦ ?_
    simp only [slash]
    exact mul_div_mul_left _ _ (automorphyFactor_ne_zero_of_gl w0 δ⁻¹ (z m))
  have hx_eq : x = fun k ↦ (∑ i, Λ' (Fin.succ k) i * L ν i) / (∑ i, Λ' 0 i * L ν i) :=
    funext fun k ↦ tendsto_nhds_unique ((tendsto_pi_nhds.mp htend) k) (hratio k)
  rw [hx_eq]
  exact hB ν

end Lib.HilbertModularForms.Silliman.Rationality
