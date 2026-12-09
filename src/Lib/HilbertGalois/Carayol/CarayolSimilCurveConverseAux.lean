module

public import Lib.HilbertGalois.Carayol.CarayolAnalyticTheta
public import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift
import Lib.HilbertGalois.Carayol.CarayolFiniteDenseAux3
import Lib.HilbertGalois.Carayol.CarayolSelfDualLocalDuality
import Lib.PadicComparison.Descent.TestCategory
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.FieldTheory.Galois.Complex

/-!
# Converse Extraction Helpers for `CarayolSimilCurve`

Proves `carayolTrace_quat_nondeg`, `carayolBetaForm_ratScalar_skew`, `carayolBetaPeriodLin'`,
`carayol_toGL2Real_det_pos`, and `carayol_torus_iso_extract_rat` (extracting `γ ∈ G'(ℚ)⁺` and its
similitude scale from a `B`-linear Riemann-form-preserving torus isomorphism).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane
open scoped Matrix NumberField ComplexOrder Quaternion

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section Helpers

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
/-- Nondegeneracy of `(x, z) ↦ Tr_{E/ℚ}(trd(x · z))` on `B = carayolAlg D E`. -/
lemma carayolTrace_quat_nondeg {D : QuatAlg F} {E : Type*} [Field E] [NumberField E]
    [Algebra F E] {z : carayolAlg D E}
    (hz : ∀ x : carayolAlg D E, Algebra.trace ℚ E (quatTrd (x * z)) = 0) : z = 0 := by
  have htr0 : ∀ c : E, (∀ t : E, Algebra.trace ℚ E (t * c) = 0) → c = 0 := fun c hc ↦ by
    by_contra hc0; have h1 := hc c⁻¹
    rw [inv_mul_cancel₀ hc0, ← map_one (algebraMap ℚ E), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one] at h1
    exact (Nat.cast_pos.mpr Module.finrank_pos : (0 : ℚ) < _).ne' h1
  have ha : algebraMap F E D.a ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr D.ha
  have hb : algebraMap F E D.b ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr D.hb
  have hre : z.re = 0 := (mul_eq_zero.mp <| htr0 _ fun t ↦ by
    simpa [quatTrd, mul_assoc, mul_left_comm, mul_comm] using hz ⟨t, 0, 0, 0⟩).resolve_left two_ne_zero
  have himI : z.imI = 0 := (mul_eq_zero.mp <| htr0 _ fun t ↦ by
    simpa [quatTrd, mul_assoc, mul_left_comm, mul_comm] using hz ⟨0, t, 0, 0⟩).resolve_left (mul_ne_zero two_ne_zero ha)
  have himJ : z.imJ = 0 := (mul_eq_zero.mp <| htr0 _ fun t ↦ by
    simpa [quatTrd, mul_assoc, mul_left_comm, mul_comm] using hz ⟨0, 0, t, 0⟩).resolve_left (mul_ne_zero two_ne_zero hb)
  have himK : z.imK = 0 := (mul_eq_zero.mp <| neg_eq_zero.mp <| htr0 _ fun t ↦ by
    simpa [quatTrd, mul_assoc, mul_left_comm, mul_comm] using hz ⟨0, 0, 0, t⟩).resolve_left
    (mul_ne_zero (mul_ne_zero two_ne_zero ha) hb)
  exact QuaternionAlgebra.ext hre himI himJ himK

/-- Skew-symmetry of `carayolBetaForm α ((c : E) • 1)` when `carayolStar α = α`. -/
lemma carayolBetaForm_ratScalar_skew {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {α : (carayolAlg D (cmCompositum F d))ˣ}
    (hα : carayolStar α.val = α.val) (c : ℚ) (x y : carayolAlg D (cmCompositum F d)) :
    carayolBetaForm α ((c : cmCompositum F d) • 1) y x =
      -carayolBetaForm α ((c : cmCompositum F d) • 1) x y := by
  let E := cmCompositum F d
  have ha := cmCompositum_star_algebraMap F d D.a; have hb := cmCompositum_star_algebraMap F d D.b
  have hsk : carayolStar (carayolSkewElem F D d) = -carayolSkewElem F D d :=
    QuaternionAlgebra.ext (cmCompositum_star_sqrtNegDGen d) (by simp [carayolStar, carayolSkewElem])
      (by simp [carayolStar, carayolSkewElem]) (by simp [carayolStar, carayolSkewElem])
  have hsc : carayolStar ((c : E) • (1 : carayolAlg D E)) = (c : E) • 1 := by ext <;> simp [carayolStar]
  have hst : carayolStar (y * carayolSkewElem F D d * ((c : E) • 1) * carayolStar x * α.val) =
      -(α.val * x * ((c : E) • 1) * carayolSkewElem F D d * carayolStar y) := by
    simp only [carayolStar_mul ha hb, carayolStar_involutive, hα, hsk, hsc, mul_neg, neg_mul, mul_assoc]
  have htr_st (t : E) : Algebra.trace ℚ E (star t) = Algebra.trace ℚ E t :=
    Algebra.trace_eq_of_algEquiv ((NumberField.IsCMField.complexConj E).restrictScalars ℚ) t
  have htrd_st (w : carayolAlg D E) : quatTrd (carayolStar w) = star (quatTrd w) := by ext; simp [quatTrd, carayolStar]
  have hc : x * ((c : E) • 1) * carayolSkewElem F D d = x * carayolSkewElem F D d * ((c : E) • 1) := by
    rcases x with ⟨_, _, _, _⟩; ext <;> simp [carayolSkewElem] <;> ring
  calc carayolBetaForm α ((c : E) • 1) y x
      = Algebra.trace ℚ E (quatTrd (carayolStar (y * carayolSkewElem F D d * ((c : E) • 1) * carayolStar x * α.val))) := by
          rw [htrd_st, htr_st]; rfl
    _ = -Algebra.trace ℚ E (quatTrd (α.val * (x * ((c : E) • 1) * carayolSkewElem F D d * carayolStar y))) := by
          rw [hst, map_neg, map_neg]; simp only [mul_assoc]
    _ = -Algebra.trace ℚ E (quatTrd (x * ((c : E) • 1) * carayolSkewElem F D d * carayolStar y * α.val)) := by
          rw [quatTrd_mul_comm α.val]
    _ = -carayolBetaForm α ((c : E) • 1) x y := by rw [hc]; rfl

/-- `ℚ`-linear period map `B →ₗ[ℚ] carayolTangentSpace F`. -/
def carayolBetaPeriodLin' {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ} (f : CarayolSignedFrame d e₀) (z : UpperHalfPlane) :
    carayolAlg D (cmCompositum F d) →ₗ[ℚ] carayolTangentSpace F :=
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  let htw := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl) z
  { toFun := carayolBetaPeriodMap f z
    map_add' x y := by
      have hadd : (fun τ ↦ carayolRealEmb F d e₀ (x + y) τ * (carayolBetaRightMat f τ).val) =
          (fun τ ↦ carayolRealEmb F d e₀ x τ * (carayolBetaRightMat f τ).val) +
          (fun τ ↦ carayolRealEmb F d e₀ y τ * (carayolBetaRightMat f τ).val) := by
        funext τ; by_cases hτ : τ = τ₀
        · subst hτ; simp [carayolRealEmb, (splitQuatToMat_hom_and_trace d e₀).2.1, add_mul]
        · simp [carayolRealEmb, hτ, (ramQuatToMat_hom_and_trace d (hindef.2 τ hτ)).2.1, add_mul]
      ext τ i j; change carayolTangentMap τ₀ sgn z _ τ i j = _; rw [hadd, htw.2.2.1]; rfl
    map_smul' q x := by
      have hq_smul : q • x = (q : cmCompositum F d) • x := by rcases x with ⟨_, _, _, _⟩; ext <;> simp [Rat.smul_def]
      have hsmul : (fun τ ↦ carayolRealEmb F d e₀ (q • x) τ * (carayolBetaRightMat f τ).val) =
          (q : ℝ) • (fun τ ↦ carayolRealEmb F d e₀ x τ * (carayolBetaRightMat f τ).val) := by
        funext τ; rw [hq_smul]
        have hcm : carayolRealEmb F d e₀ ((q : cmCompositum F d) • x) τ =
            cmEmbAt F d τ (q : cmCompositum F d) • carayolRealEmb F d e₀ x τ := by
          by_cases hτ : τ = τ₀
          · subst hτ; ext a b; simp [carayolRealEmb, splitQuatToMat, smul_eq_mul]; ring
          · ext a b; simp [carayolRealEmb, hτ, ramQuatToMat, smul_eq_mul]; fin_cases a <;> fin_cases b <;> simp <;> ring
        rw [hcm, map_ratCast]; ext i j; simp [Complex.real_smul]
      ext τ i j; change carayolTangentMap τ₀ sgn z _ τ i j = _; rw [hsmul, htw.2.2.2.1]
      exact IsScalarTower.algebraMap_smul ℝ q (carayolBetaPeriodMap f z x τ i j) }

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma algEquiv_det_eq_quatNrd' {a b : ℝ}
    (φ : QuaternionAlgebra ℝ a 0 b ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (x : QuaternionAlgebra ℝ a 0 b) : (φ x).det = quatNrd x := by
  have hx : x ^ 2 - quatTrd x • x + quatNrd x • 1 = 0 := by rcases x with ⟨_, _, _, _⟩; ext <;> simp [quatTrd, quatNrd, pow_two] <;> ring
  have hM : (φ x) ^ 2 - quatTrd x • φ x + quatNrd x • 1 = 0 := by simpa [map_sub, map_add, map_pow, map_smul, map_one] using congrArg φ hx
  have hCH : (φ x) ^ 2 - (φ x).trace • φ x + (φ x).det • 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring
  have hlin : ((φ x).trace - quatTrd x) • φ x = ((φ x).det - quatNrd x) • 1 := by
    have := congrArg₂ (· - ·) hM hCH; simp only [sub_zero] at this; rw [sub_smul, sub_smul]
    calc (φ x).trace • φ x - quatTrd x • φ x = (φ x ^ 2 - quatTrd x • φ x + quatNrd x • 1) - (φ x ^ 2 - (φ x).trace • φ x + (φ x).det • 1) + ((φ x).det • 1 - quatNrd x • 1) := by abel
      _ = (φ x).det • 1 - quatNrd x • 1 := by rw [this, zero_add]
  by_cases h : (φ x).trace - quatTrd x = 0
  · rw [h, zero_smul] at hlin; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hlin; simp at h00; linarith
  · set r : ℝ := ((φ x).det - quatNrd x) / ((φ x).trace - quatTrd x)
    have hMr : φ x = r • 1 := by have := congrArg (((φ x).trace - quatTrd x)⁻¹ • ·) hlin; simpa [smul_smul, h, r, div_eq_inv_mul] using this
    have hxr : x = r • (1 : QuaternionAlgebra ℝ a 0 b) := φ.injective (by simpa [map_smul, map_one] using hMr)
    rw [hMr, hxr]; simp [quatNrd, pow_two]

omit [Algebra F New.Ω] in
/-- Positive reduced norm at `τ₀` gives `0 < det(D.toGL2Real τ₀ hsplit γ)`. -/
lemma carayol_toGL2Real_det_pos (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {γ : D.Carrierˣ} (hγ : γ ∈ D.plusGroup τ₀) :
    0 < ((D.toGL2Real τ₀ hsplit γ).det : ℝ) := by
  have hdet : ((D.toGL2Real τ₀ hsplit γ).det : ℝ) = (Classical.choice hsplit (quatMap (Lib.HilbertModularForms.realEmb τ₀) γ.val)).det := rfl
  have hnrd : quatNrd (quatMap (Lib.HilbertModularForms.realEmb τ₀) γ.val) = Lib.HilbertModularForms.realEmb τ₀ (D.nrd γ.val) := by
    simp [quatNrd, quatMap]
  rw [hdet, algEquiv_det_eq_quatNrd', hnrd]; exact hγ

end Helpers

section ExtractRat

/-- Extract `γ_pos ∈ G'(ℚ)⁺` and its similitude scale from a `B`-linear torus isomorphism
preserving the Riemann form. -/
lemma carayol_torus_iso_extract_rat {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (d : ℕ) [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {𝒪 : D.QuatOrder} (P : CarayolPELDatum F D τ₀ (cmCompositum F d)) {Q : Finset ℕ}
    {b : ℕ → ℤ} {N₁ : ℕ} (hN₁_pos : 0 < N₁)
    (g₁ g₂ : carayolSimilAdelic D d) (w₁ w₂ : UpperHalfPlane) :
    let e₀ := Classical.choice hsplit
    let f₁ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₁
    let f₂ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₂
    ∀ (Φ : carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F),
      (∀ u, u ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f₁ w₁ ↔ Φ u ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f₂ w₂) →
      (∀ q u, Φ (carayolQuatActionFun d e₀ w₁ q u) = carayolQuatActionFun d e₀ w₂ q (Φ u)) →
      (∀ u v, (carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ w₂ (Φ u) (Φ v) -
          carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ w₂ (Φ v) (Φ u)).im =
        (carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ w₁ u v -
          carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ w₁ v u).im) →
      ∃ (γ_pos : carayolSimilRatPos D d) (γinv : (carayolAlg D (cmCompositum F d))ˣ),
        γ_pos.1 * γinv = 1 ∧
        (∀ y : carayolAlg D (cmCompositum F d),
          Φ (carayolBetaPeriodMap f₁ w₁ y) = carayolBetaPeriodMap f₂ w₂ (y * γinv.val)) ∧
        carayolSimilScaleVal (carayolSimilDiagEmb γ_pos) = carayolSimilScaleVal g₂ / carayolSimilScaleVal g₁ := by
  intro e₀ f₁ f₂ Φ hΦ_L hΦ_quat hΦ_riem; classical
  let E := cmCompositum F d; let B := carayolAlg D E
  let β₁ := carayolBetaPeriodLin' hindef d f₁ w₁; let β₂ := carayolBetaPeriodLin' hindef d f₂ w₂
  have hβ₁_inj : Function.Injective β₁ := carayolBetaPeriodMap_injective hindef d f₁ w₁
  have hβ₂_inj : Function.Injective β₂ := carayolBetaPeriodMap_injective hindef d f₂ w₂
  have hL_eq (f : CarayolSignedFrame d e₀) (w : UpperHalfPlane) :
      carayolBetaPeriodLattice 𝒪 d P.α Q b f w =
        (carayolSelfDualFrameLat 𝒪 d P.α Q b f.x).map ((carayolBetaPeriodLin' hindef d f w).restrictScalars ℤ) := by
    dsimp [carayolBetaPeriodLattice]
    rw [show carayolBetaPeriodMap f w = ⇑((carayolBetaPeriodLin' hindef d f w).restrictScalars ℤ) from rfl,
      ← Submodule.map_span, Submodule.span_eq]
  have hL₁_iff (y : B) : β₁ y ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f₁ w₁ ↔ y ∈ carayolSelfDualFrameLat 𝒪 d P.α Q b f₁.x := by
    rw [hL_eq f₁ w₁, Submodule.mem_map]; exact ⟨fun ⟨a, ha, h⟩ ↦ hβ₁_inj h ▸ ha, fun hy ↦ ⟨y, hy, rfl⟩⟩
  have hL₂_iff (y : B) : β₂ y ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f₂ w₂ ↔ y ∈ carayolSelfDualFrameLat 𝒪 d P.α Q b f₂.x := by
    rw [hL_eq f₂ w₂, Submodule.mem_map]; exact ⟨fun ⟨a, ha, h⟩ ↦ hβ₂_inj h ▸ ha, fun hy ↦ ⟨y, hy, rfl⟩⟩
  have hclear (x : carayolAdelicUnits D E) (y : B) : ∃ n : ℕ, 0 < n ∧ (n : ℤ) • y ∈ carayolSelfDualFrameLat 𝒪 d P.α Q b x := by
    let Λ := carayolSelfDualFrameLat 𝒪 d P.α Q b x
    obtain ⟨_, M₁, _, hM₁_pos, _, hM₁_mem, _⟩ := isOpen_and_commensurable_carayolSelfDual 𝒪 d P.α Q b x
    have hΛ_span : Submodule.span ℚ (Λ : Set B) = ⊤ := by
      rw [eq_top_iff, ← carayolOrder_span_rat 𝒪 d]; refine Submodule.span_le.mpr fun a ha ↦ ?_
      rw [show a = (M₁ : ℚ)⁻¹ • ((M₁ : ℤ) • a) by rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; simp [hM₁_pos.ne']]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (hM₁_mem a ha))
    refine Submodule.span_induction (fun u hu ↦ ⟨1, one_pos, by simpa using hu⟩) ⟨1, one_pos, by simp⟩
      (fun u v _ _ ⟨n₁, h₁, hu⟩ ⟨n₂, h₂, hv⟩ ↦ ⟨n₁ * n₂, Nat.mul_pos h₁ h₂, by
        rw [smul_add, Nat.cast_mul]; exact Λ.add_mem (by rw [mul_comm, mul_smul]; exact Λ.smul_mem _ hu) (by rw [mul_smul]; exact Λ.smul_mem _ hv)⟩)
      (fun q u _ ⟨n₁, h₁, hu⟩ ↦ ⟨n₁ * q.den, Nat.mul_pos h₁ q.pos, by
        rw [show ((n₁ * q.den : ℕ) : ℤ) • (q • u) = q.num • ((n₁ : ℤ) • u) by
          simp_rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; congr 1; push_cast; rw [mul_assoc, Rat.den_mul_eq_num]; ring]
        exact Λ.smul_mem _ hu⟩) (hΛ_span ▸ Submodule.mem_top : y ∈ Submodule.span ℚ (Λ : Set B))
  have hΦ_rat (y : B) : ∃ y₂ : B, Φ (β₁ y) = β₂ y₂ := by
    obtain ⟨n, hn, hy⟩ := hclear f₁.x y
    have hmem : Φ (β₁ ((n : ℤ) • y)) ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f₂ w₂ := (hΦ_L _).mp ((hL₁_iff _).mpr hy)
    rw [hL_eq f₂ w₂, Submodule.mem_map] at hmem; obtain ⟨y₂, _, hy₂⟩ := hmem; refine ⟨(n : ℚ)⁻¹ • y₂, ?_⟩
    have hns : n • Φ (β₁ y) = n • β₂ ((n : ℚ)⁻¹ • y₂) := by
      have h1 : n • β₁ y = β₁ ((n : ℤ) • y) := by rw [← Nat.cast_smul_eq_nsmul ℤ n, map_zsmul]
      have h2 : n • β₂ ((n : ℚ)⁻¹ • y₂) = β₂ y₂ := by
        rw [← map_nsmul β₂, ← Nat.cast_smul_eq_nsmul ℚ n, smul_smul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]
      rw [← map_nsmul Φ, h1, ← hy₂, h2]; rfl
    exact smul_right_injective (M := carayolTangentSpace F) (r := (n : ℝ)) (Nat.cast_ne_zero.mpr hn.ne') <| by
      simpa only [Nat.cast_smul_eq_nsmul ℝ] using hns
  choose ψ_fun hψ_fun using hΦ_rat
  have hΦ_symm_rat (y : B) : ∃ y₁ : B, Φ.symm (β₂ y) = β₁ y₁ := by
    obtain ⟨n, hn, hy⟩ := hclear f₂.x y
    have hmem : Φ.symm (β₂ ((n : ℤ) • y)) ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f₁ w₁ := by rw [hΦ_L]; simpa using (hL₂_iff _).mpr hy
    rw [hL_eq f₁ w₁, Submodule.mem_map] at hmem; obtain ⟨y₁, _, hy₁⟩ := hmem; refine ⟨(n : ℚ)⁻¹ • y₁, ?_⟩
    have hns : n • Φ.symm (β₂ y) = n • β₁ ((n : ℚ)⁻¹ • y₁) := by
      have h1 : n • β₂ y = β₂ ((n : ℤ) • y) := by rw [← Nat.cast_smul_eq_nsmul ℤ n, map_zsmul]
      have h2 : n • β₁ ((n : ℚ)⁻¹ • y₁) = β₁ y₁ := by
        rw [← map_nsmul β₁, ← Nat.cast_smul_eq_nsmul ℚ n, smul_smul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]
      rw [← map_nsmul Φ.symm, h1, ← hy₁, h2]; rfl
    exact smul_right_injective (M := carayolTangentSpace F) (r := (n : ℝ)) (Nat.cast_ne_zero.mpr hn.ne') <| by
      simpa only [Nat.cast_smul_eq_nsmul ℝ] using hns
  choose ψ_inv hψ_inv using hΦ_symm_rat
  have hΦ_symm_quat (q : B) (u : carayolTangentSpace F) :
      Φ.symm (carayolQuatActionFun d e₀ w₂ q u) = carayolQuatActionFun d e₀ w₁ q (Φ.symm u) := Φ.injective (by simp [hΦ_quat])
  have hψ_mul (q y : B) : ψ_fun (q * y) = q * ψ_fun y := hβ₂_inj <| by
    change carayolBetaPeriodMap f₂ w₂ (ψ_fun (q * y)) = carayolBetaPeriodMap f₂ w₂ (q * ψ_fun y)
    have h1 : Φ (carayolBetaPeriodMap f₁ w₁ (q * y)) = carayolBetaPeriodMap f₂ w₂ (ψ_fun (q * y)) := hψ_fun (q * y)
    rw [← h1, ← carayolQuatActionFun_betaPeriodMap hindef d f₁ w₁ q y, hΦ_quat q]
    change carayolQuatActionFun d e₀ w₂ q (Φ (β₁ y)) = _; rw [hψ_fun y]
    exact carayolQuatActionFun_betaPeriodMap hindef d f₂ w₂ q (ψ_fun y)
  have hψ_inv_mul (q y : B) : ψ_inv (q * y) = q * ψ_inv y := hβ₁_inj <| by
    change carayolBetaPeriodMap f₁ w₁ (ψ_inv (q * y)) = carayolBetaPeriodMap f₁ w₁ (q * ψ_inv y)
    have h1 : Φ.symm (carayolBetaPeriodMap f₂ w₂ (q * y)) = carayolBetaPeriodMap f₁ w₁ (ψ_inv (q * y)) := hψ_inv (q * y)
    rw [← h1, ← carayolQuatActionFun_betaPeriodMap hindef d f₂ w₂ q y, hΦ_symm_quat q]
    change carayolQuatActionFun d e₀ w₁ q (Φ.symm (β₂ y)) = _; rw [hψ_inv y]
    exact carayolQuatActionFun_betaPeriodMap hindef d f₁ w₁ q (ψ_inv y)
  let γ' : B := ψ_fun 1; let γ_val : B := ψ_inv 1
  have hψ_eq (y : B) : ψ_fun y = y * γ' := by simpa using hψ_mul y 1
  have hψ_inv_eq (y : B) : ψ_inv y = y * γ_val := by simpa using hψ_inv_mul y 1
  have hγ_left : γ_val * γ' = 1 := hβ₂_inj <| by rw [← hψ_eq γ_val, ← hψ_fun γ_val, ← hψ_inv 1]; simp
  have hγ_right : γ' * γ_val = 1 := hβ₁_inj <| by rw [← hψ_inv_eq γ', ← hψ_inv γ', ← hψ_fun 1]; simp
  let γinv : Bˣ := ⟨γ', γ_val, hγ_right, hγ_left⟩; let γu : Bˣ := γinv⁻¹
  let c₁ : ℚ := carayolSimilScaleVal g₁; let c₂ : ℚ := carayolSimilScaleVal g₂
  have hc₁_pos : 0 < c₁ := carayolSimilScaleVal_pos g₁; have hc₂_pos : 0 < c₂ := carayolSimilScaleVal_pos g₂
  have hbf_im (f : CarayolSignedFrame d e₀) (w : UpperHalfPlane) (c : ℚ) (hf : f.β.val = (c : E) • (1 : B)) (a₁ a₂ : B) :
      (carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ w (carayolBetaPeriodMap f w a₁) (carayolBetaPeriodMap f w a₂) -
        carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ w (carayolBetaPeriodMap f w a₂) (carayolBetaPeriodMap f w a₁)).im =
      2 * Real.pi * (N₁ : ℝ) * (carayolBetaForm P.α ((c : E) • 1) a₁ a₂ : ℝ) := by
    have htw := (carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) w).1
    have hbm (a : B) : (fun τ ↦ Matrix.of (carayolBetaPeriodMap f w a τ)) =
        carayolTangentMap τ₀ (fun _ ↦ -1) w (fun τ ↦ carayolRealEmb F d e₀ a τ * (carayolBetaRightMat f τ).val) := rfl
    have h12 : carayolArchRiemann d e₀ P.α.val
        (carayolTangentInvMap τ₀ (fun _ ↦ -1) w (fun τ ↦ Matrix.of (carayolBetaPeriodMap f w a₁ τ)))
        (carayolTangentInvMap τ₀ (fun _ ↦ -1) w (fun τ ↦ Matrix.of (carayolBetaPeriodMap f w a₂ τ))) =
        (carayolBetaForm P.α ((c : E) • 1) a₁ a₂ : ℝ) := by
      rw [hbm a₁, hbm a₂, htw, htw, carayolArchRiemann_betaPeriodMap hindef d P.α f a₁ a₂, show f.β.val = (c : E) • 1 from hf]
    have h21 : carayolArchRiemann d e₀ P.α.val
        (carayolTangentInvMap τ₀ (fun _ ↦ -1) w (fun τ ↦ Matrix.of (carayolBetaPeriodMap f w a₂ τ)))
        (carayolTangentInvMap τ₀ (fun _ ↦ -1) w (fun τ ↦ Matrix.of (carayolBetaPeriodMap f w a₁ τ))) =
        (-carayolBetaForm P.α ((c : E) • 1) a₁ a₂ : ℝ) := by
      rw [hbm a₂, hbm a₁, htw, htw, carayolArchRiemann_betaPeriodMap hindef d P.α f a₂ a₁, show f.β.val = (c : E) • 1 from hf,
        carayolBetaForm_ratScalar_skew P.α_herm c a₁ a₂, Rat.cast_neg]
    simp only [carayolHermitianPair, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.I_im, Complex.I_re, zero_mul, add_zero, zero_add]
    rw [h12, h21]; ring
  have hβf₁ : f₁.β.val = (c₁ : E) • (1 : B) := by change (c₁ : E) • (1 : B) = _; simp
  have hβf₂ : f₂.β.val = (c₂ : E) • (1 : B) := by change (c₂ : E) • (1 : B) = _; simp
  have hbf_eq (a₁ a₂ : B) : carayolBetaForm P.α ((c₂ : E) • 1) (a₁ * γ') (a₂ * γ') = carayolBetaForm P.α ((c₁ : E) • 1) a₁ a₂ := by
    have hr := hΦ_riem (β₁ a₁) (β₁ a₂)
    have h1 : Φ (β₁ a₁) = carayolBetaPeriodMap f₂ w₂ (a₁ * γ') := (hψ_fun a₁).trans (by rw [hψ_eq]; rfl)
    have h2 : Φ (β₁ a₂) = carayolBetaPeriodMap f₂ w₂ (a₂ * γ') := (hψ_fun a₂).trans (by rw [hψ_eq]; rfl)
    rw [h1, h2] at hr
    change (carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ w₂ (carayolBetaPeriodMap f₂ w₂ (a₁ * γ'))
        (carayolBetaPeriodMap f₂ w₂ (a₂ * γ')) -
      carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ w₂ (carayolBetaPeriodMap f₂ w₂ (a₂ * γ'))
        (carayolBetaPeriodMap f₂ w₂ (a₁ * γ'))).im =
      (carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ w₁ (carayolBetaPeriodMap f₁ w₁ a₁)
        (carayolBetaPeriodMap f₁ w₁ a₂) -
      carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ w₁ (carayolBetaPeriodMap f₁ w₁ a₂)
        (carayolBetaPeriodMap f₁ w₁ a₁)).im at hr
    rw [hbf_im f₂ w₂ c₂ hβf₂, hbf_im f₁ w₁ c₁ hβf₁] at hr
    have hpiN : 2 * Real.pi * (N₁ : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Nat.cast_ne_zero.mpr hN₁_pos.ne')
    exact Rat.cast_injective (mul_left_cancel₀ hpiN hr)
  have hδ_zero : (c₂ : E) • (γ' * carayolStar γ') - (c₁ : E) • (1 : B) = 0 := by
    have hsk_def : carayolSkewElem F D d = (sqrtNegDGen F d) • (1 : B) := by
      rw [← Algebra.algebraMap_eq_smul_one]; rfl
    have hnondeg : ∀ a₁ : B, Algebra.trace ℚ E (quatTrd (a₁ * (carayolSkewElem F D d *
        ((c₂ : E) • (γ' * carayolStar γ') - (c₁ : E) • (1 : B)) * P.α.val))) = 0 := fun a₁ ↦ by
      have h1 := hbf_eq a₁ 1
      have hst1 : carayolStar (1 : B) = 1 := by ext <;> simp [carayolStar]
      have hskew_c (x : B) : x * carayolSkewElem F D d = carayolSkewElem F D d * x := by
        rw [hsk_def, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      have hdiff : carayolBetaForm P.α ((c₂ : E) • 1) (a₁ * γ') (1 * γ') - carayolBetaForm P.α ((c₁ : E) • 1) a₁ 1 =
          Algebra.trace ℚ E (quatTrd (a₁ * (carayolSkewElem F D d * ((c₂ : E) • (γ' * carayolStar γ') - (c₁ : E) • (1 : B)) * P.α.val))) := by
        rw [carayolBetaForm, carayolBetaForm, one_mul, hst1, mul_one]
        rw [mul_sub, sub_mul, mul_sub, map_sub quatTrd, map_sub]
        congr 2
        · exact congrArg quatTrd <| calc
            a₁ * γ' * carayolSkewElem F D d * ((c₂ : E) • (1 : B)) * carayolStar γ' * P.α.val
              = (a₁ * (γ' * carayolSkewElem F D d)) * ((c₂ : E) • (1 : B)) * carayolStar γ' * P.α.val := by simp only [mul_assoc]
            _ = (a₁ * (carayolSkewElem F D d * γ')) * ((c₂ : E) • (1 : B)) * carayolStar γ' * P.α.val := by rw [hskew_c γ']
            _ = (c₂ : E) • (a₁ * (carayolSkewElem F D d * (γ' * (carayolStar γ' * P.α.val)))) := by
                rw [mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc]; simp only [mul_assoc]
            _ = a₁ * (carayolSkewElem F D d * ((c₂ : E) • (γ' * carayolStar γ')) * P.α.val) := by
                rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm]; simp only [mul_assoc]
        · exact congrArg quatTrd (by simp only [mul_assoc])
      rw [← hdiff, h1, sub_self]
    have hz := carayolTrace_quat_nondeg hnondeg
    have hsk_ne : sqrtNegDGen F d ≠ 0 := fun h0 ↦ by
      have hd0 : (d : E) ≠ 0 := Nat.cast_ne_zero.mpr (by have := Fact.out (p := d % 4 = 3); omega)
      have h2 := sqrtNegDGen_sq F d; rw [h0, zero_pow two_ne_zero] at h2; exact hd0 (neg_eq_zero.mp h2.symm)
    have hsk_inv : ((sqrtNegDGen F d)⁻¹ • (1 : B)) * carayolSkewElem F D d = 1 := by
      rw [hsk_def, smul_mul_smul_comm, inv_mul_cancel₀ hsk_ne, one_smul, one_mul]
    have h2 := congrArg (fun t ↦ ((sqrtNegDGen F d)⁻¹ • (1 : B)) * t * (P.α⁻¹ : Bˣ).val) hz
    simp only [mul_zero, zero_mul, mul_assoc, ← mul_assoc ((sqrtNegDGen F d)⁻¹ • (1 : B)), hsk_inv, one_mul] at h2
    rwa [show P.α.val * (P.α⁻¹ : Bˣ).val = 1 from by rw [← Units.val_mul, mul_inv_cancel, Units.val_one], mul_one] at h2
  have hγinv_sq : γ' * carayolStar γ' = (((c₁ / c₂ : ℚ) : E) • (1 : B)) := by
    have h := congrArg ((c₂⁻¹ : E) • ·) (sub_eq_zero.mp hδ_zero)
    rw [smul_smul, inv_mul_cancel₀ (Rat.cast_ne_zero.mpr hc₂_pos.ne'), one_smul, smul_smul, mul_comm (c₂⁻¹ : E)] at h
    simpa [div_eq_mul_inv] using h
  have hγu_sq : γu.val * carayolStar γu.val = ((c₂ / c₁ : ℚ) : E) • (1 : B) := by
    have ha := cmCompositum_star_algebraMap F d D.a; have hb := cmCompositum_star_algebraMap F d D.b
    have hcomm : γu.val * (((c₁ / c₂ : ℚ) : E) • (1 : B)) = (((c₁ / c₂ : ℚ) : E) • (1 : B)) * γu.val := by
      rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    have hmul : (γu.val * γ') * (carayolStar γ' * carayolStar γu.val) = (((c₁ / c₂ : ℚ) : E) • (1 : B)) * (γu.val * carayolStar γu.val) := by
      calc _ = γu.val * (γ' * carayolStar γ') * carayolStar γu.val := by simp only [mul_assoc]
        _ = γu.val * (((c₁ / c₂ : ℚ) : E) • (1 : B)) * carayolStar γu.val := by rw [hγinv_sq]
        _ = _ := by rw [hcomm, mul_assoc]
    have h1' : carayolStar γ' * carayolStar γu.val = 1 := by
      rw [← carayolStar_mul ha hb, show γu.val * γ' = 1 from hγ_left]; ext <;> simp [carayolStar]
    rw [show γu.val * γ' = 1 from hγ_left, h1', one_mul] at hmul
    have hres := congrArg ((((c₂ / c₁ : ℚ) : E) • (1 : B)) * ·) hmul
    rw [mul_one, ← mul_assoc, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul,
      show ((c₂ / c₁ : ℚ) : E) * ((c₁ / c₂ : ℚ) : E) = 1 from by push_cast; field_simp [hc₁_pos.ne', hc₂_pos.ne'], one_smul, one_mul] at hres
    exact hres.symm
  have hγu_quat : γu.val * carayolStar γu.val = ⟨((c₂ / c₁ : ℚ) : E), 0, 0, 0⟩ :=
    hγu_sq.trans (Algebra.algebraMap_eq_smul_one _).symm
  have hγ_mem : γu ∈ carayolSimilRatPos D d := ⟨c₂ / c₁, div_pos hc₂_pos hc₁_pos, by simpa using hγu_quat⟩
  let γ_pos : carayolSimilRatPos D d := ⟨γu, hγ_mem⟩
  refine ⟨γ_pos, γinv, by simp [γ_pos, γu], fun y ↦ (hψ_fun y).trans (by rw [hψ_eq]; rfl), ?_⟩
  have h₁ := (carayolSimilDiagEmb γ_pos).property.choose_spec.choose_spec.2
  have h₂ : (carayolSimilDiagEmb γ_pos).val.val * carayolStarAdelic (carayolSimilDiagEmb γ_pos).val.val =
      carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (((c₂ / c₁ : ℚ) : New.𝔸f ℚ) * ((1 : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))) := by
    change carayolDiagEmbE D E γu.val * carayolStarAdelic (carayolDiagEmbE D E γu.val) = _
    rw [carayolStarAdelic_diagEmbE, ← map_mul, hγu_quat]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolDiagEmbE, quatMap, carayolCMInclAdelic, New.adeleMap_algebraMap]
  exact rat_pos_mul_unit_Ô_inj (carayolSimilScaleVal_pos _) (div_pos hc₂_pos hc₁_pos)
    (New.adeleMap_injective (algebraMap ℚ E) (congrArg QuaternionAlgebra.re (h₁.symm.trans h₂)))

end ExtractRat

end Lib.HilbertGalois.Carayol
