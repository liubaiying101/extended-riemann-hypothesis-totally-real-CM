module

public import Lib.HilbertGalois.Carayol.CarayolBetaPeriodMap
import Mathlib.Tactic.Lemma

/-!
# Adelic Pairing & Riemann Phase Helpers

Proves:
1. `carayolSelfDualAdelicLat_mul_ÔQ`: `carayolSelfDualAdelicLat 𝒪 d α Q b` is stable under
   multiplication by `New.Ô ℚ`.
2. `carayolAdelicPairing_eq_of_sub_mem`: invariance of `carayolAdelicPairing α (ε_ad * u₁) ((m * N₁) • u₂)`
   under shifting `u₁, u₂` by `ℳ`.
3. `carayolBetaForm_riemannPhase_eq_adelicPairing`: relates `(m • B).riemannPhase` on
   `carayolBetaPeriodMap f z` directly to `carayolAdelicPairing` with the frame unit `ε_f`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Submodule UpperHalfPlane
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section PairingTransportHelpers

omit [NumberField.IsTotallyReal F] in
private lemma carayolStarAdelic_nsmul {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (n : ℕ) (z : carayolAdelicAlg D (cmCompositum F d)) :
    carayolStarAdelic (n • z) = n • carayolStarAdelic z := by
  rcases z with ⟨a, b, c, e⟩
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
  · exact star_nsmul n a
  · change -star (n • b) = n • (-star b); rw [star_nsmul, smul_neg]
  · change -star (n • c) = n • (-star c); rw [star_nsmul, smul_neg]
  · change -star (n • e) = n • (-star e); rw [star_nsmul, smul_neg]

omit [NumberField.IsTotallyReal F] in
private lemma carayolCMInclAdelic_comm {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (a : New.𝔸f (cmCompositum F d))
    (z : carayolAdelicAlg D (cmCompositum F d)) :
    z * carayolCMInclAdelic D (cmCompositum F d) a =
      carayolCMInclAdelic D (cmCompositum F d) a * z :=
  (Algebra.commutes a z).symm

omit [NumberField.IsTotallyReal F] in
private lemma carayolDiagEmbE_skew_eq_cmIncl {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] :
    carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) =
      carayolCMInclAdelic D (cmCompositum F d)
        (algebraMap (cmCompositum F d) _ (carayolSkewElem F D d).re) :=
  QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)

private lemma carayol_pairing_swap_central {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (c u v : carayolAdelicAlg D (cmCompositum F d))
    (hc_star : carayolStarAdelic c = c)
    (hc_comm : ∀ z : carayolAdelicAlg D (cmCompositum F d), z * c = c * z) :
    carayolAdelicPairing α u (c * v) = carayolAdelicPairing α (c * u) v := by
  simp only [carayolAdelicPairing]
  rw [carayolStarAdelic_mul (cmCompositum_star_algebraMap F d), hc_star]
  refine congrArg (fun z ↦ New.ψf (cmCompositum F d) (quatTrd z)) ?_
  refine carayolAdelicAlg_ext fun w ↦ ?_
  have hc (z : carayolAdelicAlg D (cmCompositum F d)) :
      carayolEvalAtE D (cmCompositum F d) w z * carayolEvalAtE D (cmCompositum F d) w c =
        carayolEvalAtE D (cmCompositum F d) w c * carayolEvalAtE D (cmCompositum F d) w z := by
    rw [← map_mul, ← map_mul, hc_comm z]
  simp only [map_mul]
  refine congrArg (· * _) ?_
  rw [hc (carayolStarAdelic v), ← mul_assoc, mul_assoc (carayolEvalAtE _ _ w u),
    hc (carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d)), ← mul_assoc, hc u]

/-- `carayolSelfDualAdelicLat 𝒪 d α Q b` is stable under scalar multiplication by `New.Ô ℚ`. -/
lemma carayolSelfDualAdelicLat_mul_ÔQ {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ) {r : New.𝔸f ℚ} (hr : r ∈ New.Ô ℚ)
    {u : carayolAdelicAlg D (cmCompositum F d)} (hu : u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b) :
    carayolCMInclAdelic D (cmCompositum F d) (New.finAdeleIncl ℚ (cmCompositum F d) r) * u ∈
      carayolSelfDualAdelicLat 𝒪 d α Q b := by
  let rE : New.𝔸f (cmCompositum F d) := New.finAdeleIncl ℚ (cmCompositum F d) r
  have hr_loc (w : New.FinPlace (cmCompositum F d)) : New.evalAt w rE ∈ New.LocInt w := by
    rw [New.evalAt_apply, New.adeleMap_apply (algebraMap ℚ (cmCompositum F d)) rfl]
    exact New.mem_LocInt.mpr
      ((New.v_locMap_le_one_iff (algebraMap ℚ (cmCompositum F d)) rfl).mpr (New.mem_Ô.mp hr _))
  have hr_ord (w : New.FinPlace (cmCompositum F d)) :
      carayolEvalAtE D (cmCompositum F d) w (carayolCMInclAdelic D (cmCompositum F d) rE) ∈
        localCarayolOrder 𝒪 d w := by
    refine Subring.subset_closure (Or.inl ⟨⟨New.evalAt w rE, hr_loc w⟩, ?_⟩)
    exact QuaternionAlgebra.ext rfl rfl rfl rfl
  have hr_star : carayolStarAdelic (carayolCMInclAdelic D (cmCompositum F d) rE) =
      carayolCMInclAdelic D (cmCompositum F d) rE := by
    have hstarE : star rE = rE := by
      refine New.denseRange_algebraMap_finAdele.eq (fun q : ℚ ↦ ?_)
        (continuous_star.comp (New.continuous_adeleMap _)) (New.continuous_adeleMap _) r
      dsimp only [Function.comp_def]
      rw [New.adeleMap_algebraMap, New.star_algebraMap_finAdele,
        IsScalarTower.algebraMap_apply ℚ F (cmCompositum F d), cmCompositum_star_algebraMap]
    refine QuaternionAlgebra.ext hstarE ?_ ?_ ?_
    · change -star (0 : New.𝔸f (cmCompositum F d)) = 0; simp
    · change -star (0 : New.𝔸f (cmCompositum F d)) = 0; simp
    · change -star (0 : New.𝔸f (cmCompositum F d)) = 0; simp
  intro w
  rw [map_mul]
  by_cases hw : w ∈ carayolSplitNegHalf (F := F) d Q b
  · simp only [carayolSelfDualLocal, hw, ↓reduceIte] at hu ⊢
    intro x hx
    have hsingle (w' : New.FinPlace (cmCompositum F d)) (z : carayolLocalAlg D (cmCompositum F d) w') :
        carayolSingleAdd D d w'
            (carayolEvalAtE D (cmCompositum F d) w' (carayolCMInclAdelic D (cmCompositum F d) rE) * z) =
          carayolCMInclAdelic D (cmCompositum F d) rE * carayolSingleAdd D d w' z := by
      refine carayolAdelicAlg_ext fun v ↦ ?_
      rw [map_mul]
      by_cases hv : v = w'
      · subst hv; rw [carayolEvalAtE_singleAdd_same, carayolEvalAtE_singleAdd_same]
      · rw [carayolEvalAtE_singleAdd_ne hv, carayolEvalAtE_singleAdd_ne hv, mul_zero]
    have heq : carayolAdelicPairing α (carayolSingleAdd D d (star w) x)
          (carayolSingleAdd D d w
            (carayolEvalAtE D (cmCompositum F d) w (carayolCMInclAdelic D (cmCompositum F d) rE) *
              carayolEvalAtE D (cmCompositum F d) w u)) =
        carayolAdelicPairing α (carayolSingleAdd D d (star w)
            (carayolEvalAtE D (cmCompositum F d) (star w)
              (carayolCMInclAdelic D (cmCompositum F d) rE) * x))
          (carayolSingleAdd D d w (carayolEvalAtE D (cmCompositum F d) w u)) := by
      rw [hsingle w, hsingle (star w)]
      exact carayol_pairing_swap_central α _ _ _ hr_star (carayolCMInclAdelic_comm rE)
    rw [heq]
    have huw : carayolEvalAtE D (cmCompositum F d) w u ∈ carayolLocalDual 𝒪 d α w := by
      simpa [carayolSelfDualLocal, hw] using hu w
    exact huw _ ((localCarayolOrder 𝒪 d (star w)).mul_mem (hr_ord (star w)) hx)
  · simp only [carayolSelfDualLocal, hw, ↓reduceIte] at hu ⊢
    exact (localCarayolOrder 𝒪 d w).mul_mem (hr_ord w) (by simpa [carayolSelfDualLocal, hw] using hu w)

/-- For `m • u₁ ∈ ℳ`, `m • u₂ ∈ ℳ`, `carayolAdelicPairing α (ε_ad * u₁) ((m * N₁) • u₂)` is
invariant under shifting `u₁, u₂` by elements of `ℳ`. -/
lemma carayolAdelicPairing_eq_of_sub_mem {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] {α : (carayolAlg D (cmCompositum F d))ˣ}
    {Q : Finset ℕ} {b : ℕ → ℤ} {N₁ : ℕ}
    (hN₁ : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b, ∀ v ∈ carayolSelfDualAdelicLat 𝒪 d α Q b,
      carayolAdelicPairing α u (N₁ • v) = 1)
    {ε : (New.Ô ℚ)ˣ} {m : ℕ} {u₁ u₂ v₁ v₂ : carayolAdelicAlg D (cmCompositum F d)}
    (hu₁ : m • u₁ ∈ carayolSelfDualAdelicLat 𝒪 d α Q b)
    (hu₂ : m • u₂ ∈ carayolSelfDualAdelicLat 𝒪 d α Q b)
    (h₁ : v₁ - u₁ ∈ carayolSelfDualAdelicLat 𝒪 d α Q b)
    (h₂ : v₂ - u₂ ∈ carayolSelfDualAdelicLat 𝒪 d α Q b) :
    let ε_ad := carayolCMInclAdelic D (cmCompositum F d)
      (New.finAdeleIncl ℚ (cmCompositum F d) (ε.val : New.𝔸f ℚ))
    carayolAdelicPairing α (ε_ad * v₁) ((m * N₁) • v₂) =
      carayolAdelicPairing α (ε_ad * u₁) ((m * N₁) • u₂) := by
  intro ε_ad
  let ℳ := carayolSelfDualAdelicLat 𝒪 d α Q b
  have h1 : v₁ = (v₁ - u₁) + u₁ :=
    carayolAdelicAlg_ext fun w ↦ by simp only [sub_add_cancel]
  have h2 : v₂ = (v₂ - u₂) + u₂ :=
    carayolAdelicAlg_ext fun w ↦ by simp only [sub_add_cancel]
  have hε_mem {w : carayolAdelicAlg D (cmCompositum F d)} (hw : w ∈ ℳ) : ε_ad * w ∈ ℳ :=
    carayolSelfDualAdelicLat_mul_ÔQ 𝒪 d α Q b ε.val.2 hw
  have hsm_add (n : ℕ) (x y : carayolAdelicAlg D (cmCompositum F d)) :
      n • (x + y) = n • x + n • y :=
    carayolAdelicAlg_ext fun w ↦ by simp only [map_nsmul, map_add, smul_add]
  have hmul_sm (n₁ n₂ : ℕ) (x : carayolAdelicAlg D (cmCompositum F d)) :
      (n₁ * n₂) • x = n₁ • (n₂ • x) :=
    carayolAdelicAlg_ext fun w ↦ by simp only [map_nsmul, mul_comm n₁ n₂, mul_nsmul]
  have hadd_left (x₁ x₂ y : carayolAdelicAlg D (cmCompositum F d)) :
      carayolAdelicPairing α (x₁ + x₂) y =
        carayolAdelicPairing α x₁ y * carayolAdelicPairing α x₂ y := by
    simp only [carayolAdelicPairing]
    have hmul : (x₁ + x₂) * carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) *
          carayolStarAdelic y * carayolDiagEmbE D (cmCompositum F d) α.val =
        x₁ * carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) *
          carayolStarAdelic y * carayolDiagEmbE D (cmCompositum F d) α.val +
        x₂ * carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) *
          carayolStarAdelic y * carayolDiagEmbE D (cmCompositum F d) α.val :=
      carayolAdelicAlg_ext fun w ↦ by simp only [map_mul, map_add, add_mul]
    rw [hmul, map_add, AddChar.map_add_eq_mul]
  have hv₂_m : m • v₂ ∈ ℳ := by
    rw [h2, hsm_add]; exact ℳ.add_mem (ℳ.nsmul_mem h₂ m) hu₂
  have hp1 : carayolAdelicPairing α (ε_ad * (v₁ - u₁)) ((m * N₁) • v₂) = 1 := by
    rw [mul_comm m N₁, hmul_sm]; exact hN₁ _ (hε_mem h₁) _ hv₂_m
  have hp2 : carayolAdelicPairing α (ε_ad * u₁) ((m * N₁) • (v₂ - u₂)) = 1 := by
    have hshift : carayolAdelicPairing α (ε_ad * u₁) ((m * N₁) • (v₂ - u₂)) =
        carayolAdelicPairing α (m • (ε_ad * u₁)) (N₁ • (v₂ - u₂)) := by
      simp only [carayolAdelicPairing]
      rw [hmul_sm m N₁, carayolStarAdelic_nsmul m]
      refine congrArg (fun x ↦ New.ψf (cmCompositum F d) (quatTrd x)) ?_
      refine carayolAdelicAlg_ext fun w ↦ ?_
      simp only [map_mul, map_nsmul, mul_smul_comm, smul_mul_assoc]
    have hcomm_n : m • (ε_ad * u₁) = ε_ad * (m • u₁) := by
      refine carayolAdelicAlg_ext fun w ↦ ?_
      simp only [map_mul, map_nsmul]
      exact (mul_smul_comm m _ _).symm
    rw [hshift, hcomm_n]
    exact hN₁ _ (hε_mem hu₁) _ h₂
  have h_ma : ε_ad * ((v₁ - u₁) + u₁) = ε_ad * (v₁ - u₁) + ε_ad * u₁ :=
    carayolAdelicAlg_ext fun w ↦ by simp only [map_mul, map_add, mul_add]
  rw [h1, h_ma, hadd_left, hp1, one_mul, h2, hsm_add,
    carayolAdelicPairing_add_right, hp2, one_mul]

/-- Relates `(m • B).riemannPhase` on `carayolBetaPeriodMap f z` to `carayolAdelicPairing`
with the frame unit `ε_f` from `f.isFrame`. -/
lemma carayolBetaForm_riemannPhase_eq_adelicPairing {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (P : CarayolPELDatum F D τ₀ (cmCompositum F d))
    (h0 : (((-1 : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ P.α.val)).PosDef)
    (hram : ∀ τ : InfinitePlace F, τ ≠ τ₀ → ((-1 : ℂ) • ramQuatToMat F d τ P.α.val).PosDef)
    {Q : Finset ℕ} {b : ℕ → ℤ} {N₁ : ℕ}
    (f : CarayolSignedFrame d e₀) (z : UpperHalfPlane)
    (B : New.ThetaTori.LatticeForm (carayolBetaPeriodLattice 𝒪 d P.α Q b f z))
    (hB : ∀ u v, B u v = carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ z u v)
    (ε_f : (New.Ô ℚ)ˣ)
    (hframe_eq : carayolCMInclAdelic D (cmCompositum F d)
        (New.finAdeleIncl ℚ (cmCompositum F d) (ε_f.val : New.𝔸f ℚ)) *
      (f.x.val * carayolStarAdelic f.x.val) = carayolDiagEmbE D (cmCompositum F d) f.β.val)
    (m : ℕ) (q₁ q₂ : carayolAlg D (cmCompositum F d)) :
    ((m • B).riemannPhase (carayolBetaPeriodMap f z q₁) (carayolBetaPeriodMap f z q₂) : ℂ) =
      carayolAdelicPairing P.α
        (carayolCMInclAdelic D (cmCompositum F d)
          (New.finAdeleIncl ℚ (cmCompositum F d) (ε_f.val : New.𝔸f ℚ)) *
          (carayolDiagEmbE D (cmCompositum F d) q₁ * f.x.val))
        ((m * N₁) • (carayolDiagEmbE D (cmCompositum F d) q₂ * f.x.val)) := by
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  have hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1 := fun _ ↦ Or.inr rfl
  have htw := carayolTangentMap_intertwines τ₀ sgn hsgn z
  have hArch := carayolArchRiemann_pos_and_J_inv d e₀ P.α.val sgn hsgn
    (by simpa [sgn] using h0) (fun τ hτ ↦ by simpa [sgn] using hram τ hτ) z
  have hJsymm (X Y) : carayolArchRiemann d e₀ P.α.val Y (carayolJ τ₀ sgn z X) =
      carayolArchRiemann d e₀ P.α.val X (carayolJ τ₀ sgn z Y) := by
    calc _ = carayolArchRiemann d e₀ P.α.val (carayolJ τ₀ sgn z Y)
              (carayolJ τ₀ sgn z (carayolJ τ₀ sgn z X)) := (hArch.2.1 _ _).symm
      _ = carayolArchRiemann d e₀ P.α.val (carayolJ τ₀ sgn z Y) (-X) := by
            rw [(carayolJ_sq_and_left_mul τ₀ sgn hsgn z X 0).1]
      _ = -carayolArchRiemann d e₀ P.α.val (carayolJ τ₀ sgn z Y) X := by
            simp only [carayolArchRiemann, Pi.neg_apply, conjTranspose_neg, mul_neg, neg_mul,
              Matrix.trace_neg, Complex.neg_re, Finset.sum_neg_distrib]; ring
      _ = carayolArchRiemann d e₀ P.α.val X (carayolJ τ₀ sgn z Y) := by rw [hArch.1, neg_neg]
  have hB_riem : B.riemannForm (carayolBetaPeriodMap f z q₁) (carayolBetaPeriodMap f z q₂) =
      (N₁ : ℝ) * (carayolBetaForm P.α f.β.val q₁ q₂ : ℝ) := by
    rw [New.riemannForm_def, hB, hB]; dsimp only [carayolHermitianPair]
    have hid (a : carayolAlg D (cmCompositum F d)) :
        carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of (carayolBetaPeriodMap f z a τ)) =
          fun τ ↦ carayolRealEmb F d e₀ a τ * (carayolBetaRightMat f τ).val := htw.1 _
    rw [hid, hid, hJsymm, hArch.1 (fun τ ↦ carayolRealEmb F d e₀ q₁ τ * (carayolBetaRightMat f τ).val),
      carayolArchRiemann_betaPeriodMap hindef d P.α f q₁ q₂]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.I_im, Complex.I_re, zero_mul, add_zero, zero_add]
    field_simp [Real.pi_ne_zero]; ring
  have hphase : ((m • B).riemannPhase (carayolBetaPeriodMap f z q₁) (carayolBetaPeriodMap f z q₂) : ℂ) =
      (Real.fourierChar (((m * N₁ : ℕ) : ℝ) * (carayolBetaForm P.α f.β.val q₁ q₂ : ℝ)) : ℂ) := by
    simp only [New.RealComplexForm.riemannPhase, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul,
      hB_riem, Nat.cast_mul, mul_assoc]
  rw [hphase]
  let ε_ad := carayolCMInclAdelic D (cmCompositum F d)
    (New.finAdeleIncl ℚ (cmCompositum F d) (ε_f.val : New.𝔸f ℚ))
  have hε_comm (w : carayolAdelicAlg D (cmCompositum F d)) : w * ε_ad = ε_ad * w :=
    carayolCMInclAdelic_comm _ w
  have hsx : f.x.val * carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) =
      carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) * f.x.val := by
    rw [carayolDiagEmbE_skew_eq_cmIncl]
    exact carayolCMInclAdelic_comm _ f.x.val
  have hinner : (ε_ad * (carayolDiagEmbE D (cmCompositum F d) q₁ * f.x.val)) *
      carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) *
      carayolStarAdelic ((m * N₁) • (carayolDiagEmbE D (cmCompositum F d) q₂ * f.x.val)) *
      carayolDiagEmbE D (cmCompositum F d) P.α.val =
      (m * N₁) • carayolDiagEmbE D (cmCompositum F d)
        (q₁ * carayolSkewElem F D d * f.β.val * carayolStar q₂ * P.α.val) := by
    rw [carayolStarAdelic_nsmul, carayolStarAdelic_mul (cmCompositum_star_algebraMap F d),
      carayolStarAdelic_diagEmbE]
    refine carayolAdelicAlg_ext fun w ↦ ?_
    have hε (z : carayolAdelicAlg D (cmCompositum F d)) :
        carayolEvalAtE D (cmCompositum F d) w z * carayolEvalAtE D (cmCompositum F d) w ε_ad =
          carayolEvalAtE D (cmCompositum F d) w ε_ad * carayolEvalAtE D (cmCompositum F d) w z := by
      rw [← map_mul, ← map_mul, hε_comm z]
    have hsx_w : carayolEvalAtE D (cmCompositum F d) w f.x.val *
          carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d)) =
        carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d)) *
          carayolEvalAtE D (cmCompositum F d) w f.x.val := by
      rw [← map_mul, ← map_mul, hsx]
    have hfr_w : carayolEvalAtE D (cmCompositum F d) w ε_ad *
          (carayolEvalAtE D (cmCompositum F d) w f.x.val *
            carayolEvalAtE D (cmCompositum F d) w (carayolStarAdelic f.x.val)) =
        carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) f.β.val) := by
      rw [← map_mul, ← map_mul, hframe_eq]
    simp only [map_mul, map_nsmul]
    rw [mul_smul_comm, smul_mul_assoc]
    refine congrArg ((m * N₁) • ·) (congrArg (· * _) ?_)
    have hε₁ := hε (carayolDiagEmbE D (cmCompositum F d) q₁)
    have hεs := hε (carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d))
    rw [← hfr_w]
    calc (carayolEvalAtE D (cmCompositum F d) w ε_ad *
              (carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) q₁) *
                carayolEvalAtE D (cmCompositum F d) w f.x.val)) *
            carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d)) *
            (carayolEvalAtE D (cmCompositum F d) w (carayolStarAdelic f.x.val) *
              carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) (carayolStar q₂)))
        = (((carayolEvalAtE D (cmCompositum F d) w ε_ad *
                carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) q₁)) *
              (carayolEvalAtE D (cmCompositum F d) w f.x.val *
                carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d)))) *
            carayolEvalAtE D (cmCompositum F d) w (carayolStarAdelic f.x.val)) *
          carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) (carayolStar q₂)) := by
            simp only [mul_assoc]
      _ = (((carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) q₁) *
                carayolEvalAtE D (cmCompositum F d) w ε_ad) *
              (carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d)) *
                carayolEvalAtE D (cmCompositum F d) w f.x.val)) *
            carayolEvalAtE D (cmCompositum F d) w (carayolStarAdelic f.x.val)) *
          carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) (carayolStar q₂)) := by
            rw [← hε₁, hsx_w]
      _ = ((carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) q₁) *
              ((carayolEvalAtE D (cmCompositum F d) w ε_ad *
                carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d))) *
                carayolEvalAtE D (cmCompositum F d) w f.x.val)) *
            carayolEvalAtE D (cmCompositum F d) w (carayolStarAdelic f.x.val)) *
          carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) (carayolStar q₂)) := by
            simp only [mul_assoc]
      _ = ((carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) q₁) *
              ((carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d)) *
                carayolEvalAtE D (cmCompositum F d) w ε_ad) *
                carayolEvalAtE D (cmCompositum F d) w f.x.val)) *
            carayolEvalAtE D (cmCompositum F d) w (carayolStarAdelic f.x.val)) *
          carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) (carayolStar q₂)) := by
            rw [← hεs]
      _ = _ := by simp only [mul_assoc]
  have hdiag (w : carayolAlg D (cmCompositum F d)) :
      quatTrd (carayolDiagEmbE D (cmCompositum F d) w) =
        algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (quatTrd w) := by
    rcases w with ⟨a, _, _, _⟩
    change (2 : New.𝔸f (cmCompositum F d)) *
        algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) a =
      algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (2 * a)
    rw [map_mul, map_ofNat]
  change _ = (New.ψf (cmCompositum F d) (quatTrd _) : ℂ)
  rw [hinner, map_nsmul, hdiag,
    show (m * N₁) • algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (quatTrd _) =
      algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) ((m * N₁) • quatTrd _) from
      (map_nsmul _ _ _).symm,
    New.ψf_coe, map_nsmul, nsmul_eq_mul]
  congr 1; push_cast; rfl

end PairingTransportHelpers

end Lib.HilbertGalois.Carayol
