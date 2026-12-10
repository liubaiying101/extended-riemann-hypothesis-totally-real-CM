module

public import Lib.HilbertGalois.Carayol.CarayolArchRiemann
public import Lib.Shimura.ComplexTheta.AppellHumbertData
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Uniform negative sign normalization (`∀ τ, sgn τ = -1`), `det(Fcm a)`, and Morita eigenline

Normalizes the PEL polarization element `α` by a totally real weak-approximation scalar `t ∈ Fˣ`
so that `sgn τ = -1` at every real place `τ : InfinitePlace F` (both `τ₀` and all `τ ≠ τ₀`).
With `Φ₀ = cmEmbAt F d τ₀` and `β_d = carayolHalfInt F d`, this gives:
1. `det (Fcm a) = (Φ₀ a)^2 * (star (Φ₀ a))^2 * ∏_{τ ≠ τ₀} (star (Φ_τ a))^4`, so
   `v (det (Fcm (star c))) = 1` for `c = star a` in `hasMultiplicativeNorm_of_expanding`;
2. on the Morita row-`0` summand (`2g`-dim), `Fcm (star β_d - b) - Φ₀ (β_d - b) • 1` has
   rank 1 with eigenline `Y` satisfying `Fcm a Y = Φ₀ a • Y` (`HasSignature`);
3. `splitTangentFun (-1) z X` is complex affine-linear (hence holomorphic) in `z ∈ ℍ`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Submodule Lib.HilbertModularForms
open scoped Real Quaternion Matrix NumberField ComplexOrder

namespace Lib.HilbertGalois.Carayol

section NegSignNormalization

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private def negSignWeight (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    (a : 𝓞 (cmCompositum F d)) (τ : InfinitePlace F) (j : Fin 2) : ℂ :=
  open scoped Classical in
  if τ = τ₀ ∧ j = 0 then cmEmbAt F d τ₀ (a : cmCompositum F d)
  else star (cmEmbAt F d τ (a : cmCompositum F d))

private lemma carayolCMActionFun_neg_one (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    (z : UpperHalfPlane) (a : 𝓞 (cmCompositum F d)) (u : carayolTangentSpace F)
    (τ : InfinitePlace F) (i j : Fin 2) :
    carayolCMActionFun τ₀ (fun _ ↦ -1) d z a u τ i j =
      negSignWeight τ₀ d a τ j * u τ i j := by
  have hsgn : ∀ τ' : InfinitePlace F, ((-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) := fun _ ↦ Or.inr rfl
  have hsig := carayolTangentMap_cm_signature τ₀ (fun _ ↦ -1) d z (a : cmCompositum F d)
    (carayolTangentInvMap τ₀ (fun _ ↦ -1) z (fun τ'' ↦ Matrix.of (u τ'')))
  have hinv := (carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) hsgn z).2.1
    (fun τ'' ↦ Matrix.of (u τ''))
  have hnot : ¬((0 : ℝ) < -1) := by norm_num
  open scoped Classical in
  by_cases hτ : τ = τ₀
  · subst hτ
    fin_cases j
    · simpa [carayolCMActionFun, negSignWeight, hinv, hnot] using hsig.1 i
    · simpa [carayolCMActionFun, negSignWeight, hinv, hnot] using hsig.2.1 i
  · simpa [carayolCMActionFun, negSignWeight, hτ, hinv, hnot] using hsig.2.2 τ hτ i j

/-- For any indefinite Shimura-curve quaternion algebra `D` split at `τ₀` and `d ≡ 3 [MOD 4]`,
there exists a `CarayolPELDatum` with `P.γ = carayolTwistSkew F D d P.α` whose positivity sign
vector is identically **`-1`** at every real place `τ : InfinitePlace F`. -/
theorem exists_carayol_posDef_neg_signs {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ P : CarayolPELDatum F D τ₀ (cmCompositum F d),
      P.γ.val = carayolTwistSkew F D d P.α ∧
      (((-1 : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ P.α.val)).PosDef ∧
      (∀ τ : InfinitePlace F, τ ≠ τ₀ → ((-1 : ℂ) • ramQuatToMat F d τ P.α.val).PosDef) := by
  obtain ⟨P₀, -⟩ := exists_carayolPELDatum_twistSkew D τ₀ hindef d
  obtain ⟨sgn, hsgn, h0, hram⟩ := exists_carayol_posDef_signs hindef d e₀ P₀
  have hu_ex : ∀ τ : InfinitePlace F, ∃ u : F,
      |realEmb τ u| < 1 / 2 ∧ ∀ τ' : InfinitePlace F, τ' ≠ τ → 2 < |realEmb τ' u| :=
    fun τ ↦ exists_real_approx_at_place τ (1 / 2) 2 (by norm_num)
  choose u hu_lt hu_gt using hu_ex
  let x : InfinitePlace F → F := fun τ ↦ u τ ^ 2 - 1
  have hx_neg (τ : InfinitePlace F) : realEmb τ (x τ) < 0 := by
    have hsq : realEmb τ (u τ) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs (realEmb τ (u τ))]
      exact pow_lt_pow_left₀ (hu_lt τ) (abs_nonneg _) two_ne_zero
    simp only [x, map_sub, map_pow, map_one]; linarith
  have hx_pos (τ τ' : InfinitePlace F) (hne : τ' ≠ τ) : 0 < realEmb τ' (x τ) := by
    have hsq : (2 : ℝ) ^ 2 < realEmb τ' (u τ) ^ 2 := by
      rw [← sq_abs (realEmb τ' (u τ))]
      exact pow_lt_pow_left₀ (hu_gt τ τ' hne) (by norm_num) two_ne_zero
    simp only [x, map_sub, map_pow, map_one]; linarith
  open scoped Classical in
  let S : Finset (InfinitePlace F) := Finset.univ.filter (fun τ ↦ sgn τ = 1)
  let t : F := ∏ τ ∈ S, x τ
  have ht_sign : ∀ τ' : InfinitePlace F, 0 < (-sgn τ') * realEmb τ' t := fun τ' ↦ by
    have hprod_pos : ∀ T : Finset (InfinitePlace F), τ' ∉ T →
        0 < ∏ τ ∈ T, realEmb τ' (x τ) := fun T hT ↦
      Finset.prod_pos fun τ hτ ↦ hx_pos τ τ' (fun h ↦ hT (h ▸ hτ))
    rcases hsgn τ' with h1 | h1
    · have hmem : τ' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      have hmul : ∏ τ ∈ S, realEmb τ' (x τ) =
          realEmb τ' (x τ') * ∏ τ ∈ S.erase τ', realEmb τ' (x τ) :=
        (Finset.mul_prod_erase S (fun τ ↦ realEmb τ' (x τ)) hmem).symm
      rw [show realEmb τ' t = ∏ τ ∈ S, realEmb τ' (x τ) by simp [t, map_prod], hmul, h1]
      have hrest := hprod_pos (S.erase τ') (Finset.notMem_erase τ' S)
      nlinarith [hx_neg τ']
    · have hnot : τ' ∉ S := fun h ↦ by
        have := (Finset.mem_filter.mp h).2; linarith
      rw [show realEmb τ' t = ∏ τ ∈ S, realEmb τ' (x τ) by simp [t, map_prod], h1]
      have hrest := hprod_pos S hnot
      nlinarith
  have ht_ne : t ≠ 0 := fun h ↦ by
    have := ht_sign τ₀
    rw [h, map_zero, mul_zero] at this
    exact lt_irrefl 0 this
  let E := cmCompositum F d
  let tE : E := algebraMap F E t
  have htE : tE ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr ht_ne
  let t_alg : carayolAlg D E := ⟨tE, 0, 0, 0⟩
  let t_inv : carayolAlg D E := ⟨tE⁻¹, 0, 0, 0⟩
  have ht_R : t_alg * t_inv = 1 := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [t_alg, t_inv, mul_inv_cancel₀ htE]
  have ht_L : t_inv * t_alg = 1 := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [t_alg, t_inv, inv_mul_cancel₀ htE]
  let t_unit : (carayolAlg D E)ˣ := ⟨t_alg, t_inv, ht_R, ht_L⟩
  let α : (carayolAlg D E)ˣ := t_unit * P₀.α
  have htE_star : star tE = tE := P₀.star_base t
  have ht_star_comm : ∀ y : carayolAlg D E, carayolStar (t_alg * y) = t_alg * carayolStar y := by
    intro y
    rcases y with ⟨y₀, y₁, y₂, y₃⟩
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      simp [t_alg, carayolStar, star_mul, htE_star] <;> ring
  have h_herm : carayolStar α.val = α.val := by
    change carayolStar (t_alg * P₀.α.val) = t_alg * P₀.α.val
    rw [ht_star_comm, P₀.α_herm]
  have ht_comm : ∀ z : carayolAlg D E, z * t_alg = t_alg * z := fun z ↦ by
    rcases z with ⟨_, _, _, _⟩
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [t_alg] <;> ring
  have h_inv_eq : ∀ y : carayolAlg D E, carayolInv α y = carayolInv P₀.α y := fun y ↦ by
    have hα_inv : (α⁻¹ : (carayolAlg D E)ˣ).val = (P₀.α⁻¹ : (carayolAlg D E)ˣ).val * t_inv := by
      simp [α, _root_.mul_inv_rev, t_unit]
    simp only [carayolInv, hα_inv, show α.val = t_alg * P₀.α.val from rfl]
    calc (P₀.α⁻¹ : _).val * t_inv * carayolStar y * (t_alg * P₀.α.val)
        = (P₀.α⁻¹ : _).val * t_inv * (carayolStar y * t_alg) * P₀.α.val := by simp only [mul_assoc]
      _ = (P₀.α⁻¹ : _).val * (t_inv * t_alg) * carayolStar y * P₀.α.val := by
          rw [ht_comm (carayolStar y)]; simp only [mul_assoc]
      _ = (P₀.α⁻¹ : _).val * carayolStar y * P₀.α.val := by rw [ht_L, mul_one]
  have h_pos : ∀ w : InfinitePlace E, IsPositiveInvAt α w := fun w y hy ↦ by
    simpa [IsPositiveInvAt, h_inv_eq] using P₀.α_pos w y hy
  obtain ⟨hγ_unit, hγ_skew⟩ := carayolTwistSkew_isUnit_and_skew d h_herm
  refine ⟨⟨P₀.finrank_eq_two, P₀.star_base, α, h_herm, h_pos, hγ_unit.unit, hγ_skew⟩, rfl, ?_,
    fun τ hτ ↦ ?_⟩
  · have hs0 := splitQuatToMat_hom_and_trace (F := F) d e₀
    have ht0 : cmEmbAt F d τ₀ tE = (realEmb τ₀ t : ℂ) := (cmEmbAt_spec d τ₀).1 t
    have ht_mat : splitQuatToMat F d e₀ t_alg = (realEmb τ₀ t : ℂ) • 1 := by
      simp only [splitQuatToMat, t_alg, ht0, map_zero, zero_smul, add_zero, map_one, Matrix.map_one]
    have hα_mat : splitQuatToMat F d e₀ α.val =
        (realEmb τ₀ t : ℂ) • splitQuatToMat F d e₀ P₀.α.val := by
      change splitQuatToMat F d e₀ (t_alg * P₀.α.val) = _
      rw [hs0.2.2.1, ht_mat, smul_mul_assoc, one_mul]
    have hsgn_sq : (sgn τ₀ : ℂ) * (sgn τ₀ : ℂ) = 1 := by
      rcases hsgn τ₀ with h | h <;> simp [h]
    have hscale : (((-1 : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ α.val)) =
        (((-sgn τ₀ * realEmb τ₀ t : ℝ) : ℂ) •
          (((sgn τ₀ : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ P₀.α.val))) := by
      rw [hα_mat, mul_smul_comm, smul_smul, smul_smul]
      congr 1
      push_cast
      calc (-1 : ℂ) * Complex.I * (realEmb τ₀ t : ℂ)
          = -((sgn τ₀ : ℂ) * (sgn τ₀ : ℂ)) * Complex.I * (realEmb τ₀ t : ℂ) := by rw [hsgn_sq]
        _ = (-(sgn τ₀ : ℂ) * (realEmb τ₀ t : ℂ)) * ((sgn τ₀ : ℂ) * Complex.I) := by ring
    rw [hscale]
    exact h0.smul (Complex.zero_lt_real.mpr (ht_sign τ₀))
  · have hsr := ramQuatToMat_hom_and_trace (F := F) d (hindef.2 τ hτ)
    have htτ : cmEmbAt F d τ tE = (realEmb τ t : ℂ) := (cmEmbAt_spec d τ).1 t
    have ht_mat : ramQuatToMat F d τ t_alg = (realEmb τ t : ℂ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ramQuatToMat, t_alg, htτ]
    have hα_mat : ramQuatToMat F d τ α.val =
        (realEmb τ t : ℂ) • ramQuatToMat F d τ P₀.α.val := by
      change ramQuatToMat F d τ (t_alg * P₀.α.val) = _
      rw [hsr.2.2.1, ht_mat, smul_mul_assoc, one_mul]
    have hsgn_sq : (sgn τ : ℂ) * (sgn τ : ℂ) = 1 := by
      rcases hsgn τ with h | h <;> simp [h]
    have hscale : ((-1 : ℂ) • ramQuatToMat F d τ α.val) =
        (((-sgn τ * realEmb τ t : ℝ) : ℂ) •
          ((sgn τ : ℂ) • ramQuatToMat F d τ P₀.α.val)) := by
      rw [hα_mat, smul_smul, smul_smul]
      congr 1
      push_cast
      calc (-1 : ℂ) * (realEmb τ t : ℂ)
          = -((sgn τ : ℂ) * (sgn τ : ℂ)) * (realEmb τ t : ℂ) := by rw [hsgn_sq]
        _ = (-(sgn τ : ℂ) * (realEmb τ t : ℂ)) * (sgn τ : ℂ) := by ring
    rw [hscale]
    exact (hram τ hτ).smul (Complex.zero_lt_real.mpr (ht_sign τ))

/-- Exact complex determinant formula for `Fcm a` on `carayolTangentSpace F` when
`sgn = fun _ ↦ -1`:
  `det (Fcm a) = (Φ_{τ₀} a)^2 * (star (Φ_{τ₀} a))^2 * ∏_{τ ≠ τ₀} (star (Φ_τ a))^4`. -/
theorem det_carayolCMAction {τ₀ : InfinitePlace F} {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (z : UpperHalfPlane)
    (Fcm : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
    (hFcm : ∀ c u, Fcm c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u)
    (a : 𝓞 (cmCompositum F d)) :
    LinearMap.det ((Fcm a : carayolTangentSpace F →L[ℂ] carayolTangentSpace F) :
      carayolTangentSpace F →ₗ[ℂ] carayolTangentSpace F) =
      (cmEmbAt F d τ₀ (a : cmCompositum F d)) ^ 2 *
        (star (cmEmbAt F d τ₀ (a : cmCompositum F d))) ^ 2 *
        ∏ τ ∈ Finset.univ.erase τ₀, (star (cmEmbAt F d τ (a : cmCompositum F d))) ^ 4 := by
  let ι := InfinitePlace F × Fin 2 × Fin 2
  let e : carayolTangentSpace F ≃ₗ[ℂ] (ι → ℂ) :=
    { toFun u p := u p.1 p.2.1 p.2.2
      invFun f τ i j := f (τ, i, j)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
  let T : carayolTangentSpace F →ₗ[ℂ] carayolTangentSpace F :=
    (Fcm a : carayolTangentSpace F →L[ℂ] carayolTangentSpace F)
  let T' : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := (e : carayolTangentSpace F →ₗ[ℂ] (ι → ℂ)) ∘ₗ T ∘ₗ
    (e.symm : (ι → ℂ) →ₗ[ℂ] carayolTangentSpace F)
  have hT'_apply (f : ι → ℂ) (p : ι) :
      T' f p = negSignWeight τ₀ d a p.1 p.2.2 * f p := by
    change (Fcm a (e.symm f)) p.1 p.2.1 p.2.2 = _
    rw [hFcm, carayolCMActionFun_neg_one]
    rfl
  open scoped Classical in
  have hmat : LinearMap.toMatrix' T' =
      Matrix.diagonal (fun p : ι ↦ negSignWeight τ₀ d a p.1 p.2.2) := by
    ext p q
    simp only [LinearMap.toMatrix'_apply, hT'_apply, Pi.single_apply, Matrix.diagonal_apply]
    split_ifs with hpq <;> simp [hpq]
  rw [← LinearMap.det_conj T e, ← LinearMap.det_toMatrix' T', hmat, Matrix.det_diagonal]
  have hprod : ∏ p : ι, negSignWeight τ₀ d a p.1 p.2.2 =
      ∏ τ : InfinitePlace F, ∏ i : Fin 2, ∏ j : Fin 2, negSignWeight τ₀ d a τ j := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [Fintype.prod_prod_type]
  rw [hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)]
  congr 1
  · simp [Fin.prod_univ_two, negSignWeight]; ring
  · refine Finset.prod_congr rfl fun τ hτ ↦ ?_
    have hne : τ ≠ τ₀ := (Finset.mem_erase.mp hτ).1
    simp [negSignWeight, hne]; ring

/-- **Complex Morita rank-1 eigenline**: when `sgn = fun _ ↦ -1`, restricting `Fcm` to the
row-`0` Morita subspace `{u : carayolTangentSpace F | ∀ τ j, u τ 1 j = 0}` yields a nonzero
eigenvector `Y` with `Fcm a Y = cmEmbAt F d τ₀ a • Y` and a linear form `ξ` such that
`Fcm (star β_d - b) w - cmEmbAt F d τ₀ (β_d - b) • w = ξ w • Y` on the row-`0` subspace. -/
theorem carayolCMAction_morita_eigenline {τ₀ : InfinitePlace F} {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (z : UpperHalfPlane) (b : ℤ)
    (Fcm : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
    (hFcm : ∀ c u, Fcm c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u) :
    ∃ (Y : carayolTangentSpace F) (ξ : carayolTangentSpace F →ₗ[ℂ] ℂ),
      Y ≠ 0 ∧
      (∀ τ j, Y τ 1 j = 0) ∧
      (∀ a : 𝓞 (cmCompositum F d), Fcm a Y = cmEmbAt F d τ₀ (a : cmCompositum F d) • Y) ∧
      (∀ w : carayolTangentSpace F, (∀ τ j, w τ 1 j = 0) →
        Fcm (star (carayolHalfInt F d) - b) w -
          cmEmbAt F d τ₀ ((carayolHalfInt F d - b : 𝓞 (cmCompositum F d)) : cmCompositum F d) • w =
          ξ w • Y) := by
  open scoped Classical in
  let Y : carayolTangentSpace F := fun τ i j ↦ if τ = τ₀ ∧ i = 0 ∧ j = 0 then 1 else 0
  let coeff : ℂ :=
    cmEmbAt F d τ₀ ((star (carayolHalfInt F d) - b : 𝓞 (cmCompositum F d)) : cmCompositum F d) -
    cmEmbAt F d τ₀ ((carayolHalfInt F d - b : 𝓞 (cmCompositum F d)) : cmCompositum F d)
  let ξ : carayolTangentSpace F →ₗ[ℂ] ℂ :=
    { toFun w := coeff * w τ₀ 0 0
      map_add' u v := by simp [mul_add]
      map_smul' r u := by simp [smul_eq_mul]; ring }
  refine ⟨Y, ξ, ?_, fun τ j ↦ by simp [Y], fun a ↦ ?_, fun w hw ↦ ?_⟩
  · intro h0
    have h1 := congrFun (congrFun (congrFun h0 τ₀) 0) 0
    simp [Y] at h1
  · ext τ i j
    rw [hFcm, carayolCMActionFun_neg_one]
    by_cases h : τ = τ₀ ∧ i = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl, rfl⟩
      simp [Y, negSignWeight]
    · simp [Y, h]
  · have hβ_tau : ∀ τ : InfinitePlace F,
        cmEmbAt F d τ ((carayolHalfInt F d : 𝓞 (cmCompositum F d)) : cmCompositum F d) =
          cmEmbAt F d τ₀ ((carayolHalfInt F d : 𝓞 (cmCompositum F d)) : cmCompositum F d) := fun τ ↦ by
      have h2 := carayolHalfInt_two_mul_sub_one (F := F) d
      have hspecτ := cmEmbAt_spec (F := F) d τ
      have hspec0 := cmEmbAt_spec (F := F) d τ₀
      have heqτ := congrArg (cmEmbAt F d τ) h2
      have heq0 := congrArg (cmEmbAt F d τ₀) h2
      simp only [map_sub, map_mul, map_ofNat, map_one, hspecτ.2.1, hspec0.2.1] at heqτ heq0
      apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
      linear_combination heqτ - heq0
    have hstar_tau : ∀ τ : InfinitePlace F,
        star (cmEmbAt F d τ ((star (carayolHalfInt F d) - b : 𝓞 (cmCompositum F d)) : cmCompositum F d)) =
          cmEmbAt F d τ₀ ((carayolHalfInt F d - b : 𝓞 (cmCompositum F d)) : cmCompositum F d) := fun τ ↦ by
      have hcoe : ((star (carayolHalfInt F d) - b : 𝓞 (cmCompositum F d)) : cmCompositum F d) =
          star (carayolHalfInt F d : cmCompositum F d) - (b : cmCompositum F d) := by
        simp [New.coe_star_ringOfIntegers]
      rw [hcoe, map_sub, (cmEmbAt_spec d τ).2.2, star_sub, star_star, map_intCast, star_intCast,
        hβ_tau τ]
      simp
    ext τ i j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hFcm, carayolCMActionFun_neg_one]
    by_cases hτ : τ = τ₀
    · subst hτ
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · dsimp only [Y, ξ, coeff, negSignWeight]
          simp only [LinearMap.coe_mk, AddHom.coe_mk, and_self, ↓reduceIte, mul_one]
          ring
        · have hw0 : w τ 1 0 = 0 := hw τ 0
          simp [Y, hw0]
      · have hn : negSignWeight τ d (star (carayolHalfInt F d) - b) τ 1 =
            cmEmbAt F d τ ((carayolHalfInt F d - b : 𝓞 (cmCompositum F d)) : cmCompositum F d) := by
          simp only [negSignWeight, one_ne_zero, and_false, ↓reduceIte, hstar_tau τ]
        rw [hn]
        simp [Y]
    · have hn : negSignWeight τ₀ d (star (carayolHalfInt F d) - b) τ j =
          cmEmbAt F d τ₀ ((carayolHalfInt F d - b : 𝓞 (cmCompositum F d)) : cmCompositum F d) := by
        simp only [negSignWeight, hτ, false_and, ↓reduceIte, hstar_tau τ]
      rw [hn]
      simp [Y, hτ]

end NegSignNormalization

end Lib.HilbertGalois.Carayol
