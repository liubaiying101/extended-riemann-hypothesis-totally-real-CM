module

public import Lib.HilbertGalois.Carayol.CarayolAnalyticTheta
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-! Left-`B` operator homomorphism `carayolQuatActionHom` and properties `carayolQuatActionFun_props`. -/
@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField Complex Submodule MonoidalCategory
  CartesianMonoidalCategory
open scoped NumberField ComplexOrder Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma carayolRealEmb_hom {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (τ : InfinitePlace F) :
    (carayolRealEmb F d e₀ 1 τ = 1) ∧
    (∀ x y, carayolRealEmb F d e₀ (x + y) τ =
      carayolRealEmb F d e₀ x τ + carayolRealEmb F d e₀ y τ) ∧
    (∀ x y, carayolRealEmb F d e₀ (x * y) τ =
      carayolRealEmb F d e₀ x τ * carayolRealEmb F d e₀ y τ) := by
  open scoped Classical in by_cases hτ : τ = τ₀
  · subst hτ
    have h := splitQuatToMat_hom_and_trace d e₀
    exact ⟨by simp [carayolRealEmb, h.1], fun x y ↦ by simp [carayolRealEmb, h.2.1],
      fun x y ↦ by simp [carayolRealEmb, h.2.2.1]⟩
  · have h := ramQuatToMat_hom_and_trace d (hindef.2 τ hτ)
    exact ⟨by simp [carayolRealEmb, hτ, h.1], fun x y ↦ by simp [carayolRealEmb, hτ, h.2.1],
      fun x y ↦ by simp [carayolRealEmb, hτ, h.2.2.1]⟩

def carayolQuatActionHom {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (z : UpperHalfPlane) :
    carayolAlg D (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F) :=
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  have hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1 := fun _ ↦ Or.inr rfl
  have htw := carayolTangentMap_intertwines τ₀ sgn hsgn z
  let invX (u : carayolTangentSpace F) : carayolComplexMatrix F :=
    carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (u τ''))
  have hinv_add (u v : carayolTangentSpace F) : invX (u + v) = invX u + invX v := by
    rw [← htw.1 (invX u + invX v), htw.2.2.1]; dsimp [invX]; rw [htw.2.1, htw.2.1]; rfl
  have hinv_rsmul (r : ℝ) (u : carayolTangentSpace F) : invX (r • u) = r • invX u := by
    rw [← htw.1 (r • invX u), htw.2.2.2.1]; dsimp [invX]; rw [htw.2.1]; rfl
  have hinv_I (u : carayolTangentSpace F) : invX (Complex.I • u) = carayolJ τ₀ sgn z (invX u) := by
    rw [← htw.1 (carayolJ τ₀ sgn z (invX u)), htw.2.2.2.2]; dsimp [invX]; rw [htw.2.1]; rfl
  let toCLM (q : carayolAlg D (cmCompositum F d)) :
      carayolTangentSpace F →L[ℂ] carayolTangentSpace F :=
    LinearMap.toContinuousLinearMap
      { toFun := carayolQuatActionFun d e₀ z q
        map_add' := fun u v ↦ by
          have hm : (fun τ' ↦ carayolRealEmb F d e₀ q τ' * invX (u + v) τ') =
              (fun τ' ↦ carayolRealEmb F d e₀ q τ' * invX u τ') +
              (fun τ' ↦ carayolRealEmb F d e₀ q τ' * invX v τ') := by
            funext τ'; simp [hinv_add, mul_add]
          ext τ i j; change carayolTangentMap τ₀ sgn z _ τ i j = _
          rw [hm, htw.2.2.1]; rfl
        map_smul' := fun c u ↦ by
          have hc : c • u = c.re • u + c.im • (Complex.I • u) := by
            ext τ i j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
            nth_rw 1 [← Complex.re_add_im c]; ring
          have hmR (r : ℝ) (w : carayolTangentSpace F) :
              carayolQuatActionFun d e₀ z q (r • w) = r • carayolQuatActionFun d e₀ z q w := by
            have hm : (fun τ' ↦ carayolRealEmb F d e₀ q τ' * invX (r • w) τ') =
                r • (fun τ' ↦ carayolRealEmb F d e₀ q τ' * invX w τ') := by
              funext τ'; simp [hinv_rsmul]
            ext τ i j; change carayolTangentMap τ₀ sgn z _ τ i j = _
            rw [hm, htw.2.2.2.1]; rfl
          have hmI : carayolQuatActionFun d e₀ z q (Complex.I • u) =
              Complex.I • carayolQuatActionFun d e₀ z q u := by
            have hm : (fun τ' ↦ carayolRealEmb F d e₀ q τ' * invX (Complex.I • u) τ') =
                carayolJ τ₀ sgn z (fun τ' ↦ carayolRealEmb F d e₀ q τ' * invX u τ') := by
              funext τ'; simp [hinv_I]; exact congrFun (carayolJ_sq_and_left_mul τ₀ sgn hsgn z
                (invX u) (carayolRealEmb F d e₀ q)).2.symm τ'
            ext τ i j; change carayolTangentMap τ₀ sgn z _ τ i j = _
            rw [hm, htw.2.2.2.2]; rfl
          rw [hc, RingHom.id_apply]
          have hm_add : carayolQuatActionFun d e₀ z q (c.re • u + c.im • (Complex.I • u)) =
              carayolQuatActionFun d e₀ z q (c.re • u) +
              carayolQuatActionFun d e₀ z q (c.im • (Complex.I • u)) := by
            have hm : (fun τ' ↦ carayolRealEmb F d e₀ q τ' *
                  invX (c.re • u + c.im • (Complex.I • u)) τ') =
                (fun τ' ↦ carayolRealEmb F d e₀ q τ' * invX (c.re • u) τ') +
                (fun τ' ↦ carayolRealEmb F d e₀ q τ' * invX (c.im • (Complex.I • u)) τ') := by
              funext τ'; simp [hinv_add, mul_add]
            ext τ i j; change carayolTangentMap τ₀ sgn z _ τ i j = _
            rw [hm, htw.2.2.1]; rfl
          rw [hm_add, hmR, hmR, hmI]
          ext τ i j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
          nth_rw 3 [← Complex.re_add_im c]; ring }
  { toFun := toCLM
    map_one' := by
      ext u τ i j
      change carayolQuatActionFun d e₀ z 1 u τ i j = u τ i j
      have hm : (fun τ' ↦ carayolRealEmb F d e₀ 1 τ' * invX u τ') = invX u := by
        funext τ'; rw [(carayolRealEmb_hom hindef d e₀ τ').1, one_mul]
      change carayolTangentMap τ₀ sgn z _ τ i j = u τ i j
      rw [hm]; exact congrFun (congrFun (congrFun (htw.2.1 _) τ) i) j
    map_mul' := fun q₁ q₂ ↦ by
      ext u τ i j
      change carayolQuatActionFun d e₀ z (q₁ * q₂) u τ i j =
        carayolQuatActionFun d e₀ z q₁ (carayolQuatActionFun d e₀ z q₂ u) τ i j
      have h_id : (fun τ'' ↦ Matrix.of (carayolQuatActionFun d e₀ z q₂ u τ'')) =
          carayolTangentMap τ₀ sgn z (fun τ' ↦ carayolRealEmb F d e₀ q₂ τ' * invX u τ') := rfl
      have hm : (fun τ' ↦ carayolRealEmb F d e₀ (q₁ * q₂) τ' * invX u τ') =
          (fun τ' ↦ carayolRealEmb F d e₀ q₁ τ' *
            invX (carayolQuatActionFun d e₀ z q₂ u) τ') := by
        funext τ'; simp [invX, h_id, htw.1, (carayolRealEmb_hom hindef d e₀ τ').2.2, mul_assoc]
      change carayolTangentMap τ₀ sgn z _ τ i j = carayolTangentMap τ₀ sgn z _ τ i j
      rw [hm]
    map_zero' := by
      ext u τ i j
      change carayolQuatActionFun d e₀ z 0 u τ i j = 0
      have h0 : carayolRealEmb F d e₀ 0 = 0 := funext fun τ' ↦ by
        have h := (carayolRealEmb_hom hindef d e₀ τ').2.1 0 0
        simpa using h
      have h0t : carayolTangentMap τ₀ sgn z 0 = 0 := by simpa using htw.2.2.2.1 0 0
      change carayolTangentMap τ₀ sgn z _ τ i j = 0
      rw [show (fun τ' ↦ carayolRealEmb F d e₀ 0 τ' * invX u τ') = 0 from by funext τ'; simp [h0], h0t]
      rfl
    map_add' := fun q₁ q₂ ↦ by
      ext u τ i j
      change carayolQuatActionFun d e₀ z (q₁ + q₂) u τ i j =
        carayolQuatActionFun d e₀ z q₁ u τ i j + carayolQuatActionFun d e₀ z q₂ u τ i j
      have hm : (fun τ' ↦ carayolRealEmb F d e₀ (q₁ + q₂) τ' * invX u τ') =
          (fun τ' ↦ carayolRealEmb F d e₀ q₁ τ' * invX u τ') +
          (fun τ' ↦ carayolRealEmb F d e₀ q₂ τ' * invX u τ') := by
        funext τ'; simp [(carayolRealEmb_hom hindef d e₀ τ').2.1, add_mul]
      change carayolTangentMap τ₀ sgn z _ τ i j = _
      rw [hm, htw.2.2.1]; rfl }

theorem carayolQuatActionFun_props {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (P : CarayolPELDatum F D τ₀ (cmCompositum F d)) {Q : Finset ℕ} {b : ℕ → ℤ}
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ P.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (P.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    (N₁ : ℕ) (f : CarayolSignedFrame d e₀) (z : UpperHalfPlane) (q : carayolAlg D (cmCompositum F d)) :
    ∃ FD : carayolTangentSpace F →L[ℂ] carayolTangentSpace F,
      (∀ u, FD u = carayolQuatActionFun d e₀ z q u) ∧
      (∀ c u, FD (carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u) =
        carayolCMActionFun τ₀ (fun _ ↦ -1) d z c (FD u)) ∧
      (∀ a : carayolAlg D (cmCompositum F d), FD (carayolBetaPeriodMap f z a) = carayolBetaPeriodMap f z (q * a)) ∧
      (q ∈ carayolOrder 𝒪 d → ∀ u ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f z,
        FD u ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f z) ∧
      (∀ u v, carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ z (FD u) v =
        carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ z u
          (carayolQuatActionFun d e₀ z (carayolInv P.α q) v)) := by
  have htw := carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z
  let FD := carayolQuatActionHom hindef d e₀ z q
  have hFD : ∀ u, FD u = carayolQuatActionFun d e₀ z q u := fun _ ↦ rfl
  have h_beta (a : carayolAlg D (cmCompositum F d)) :
      FD (carayolBetaPeriodMap f z a) = carayolBetaPeriodMap f z (q * a) := by
    have h_id : (fun τ'' ↦ Matrix.of (carayolBetaPeriodMap f z a τ'')) =
        carayolTangentMap τ₀ (fun _ ↦ -1) z (fun τ' ↦ carayolRealEmb F d e₀ a τ' *
          (carayolBetaRightMat f τ').val) := rfl
    ext τ i j
    change carayolQuatActionFun d e₀ z q (carayolBetaPeriodMap f z a) τ i j =
      carayolBetaPeriodMap f z (q * a) τ i j
    rw [carayolQuatActionFun, h_id, htw.1]
    simp only [carayolBetaPeriodMap, ← mul_assoc, ← (carayolRealEmb_hom hindef d e₀ _).2.2]
  refine ⟨FD, hFD, fun c u ↦ ?_, h_beta, fun hq u hu ↦ ?_, fun u v ↦ ?_⟩
  · have hcm_id : (fun τ'' ↦ Matrix.of (carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u τ'')) =
        carayolTangentMap τ₀ (fun _ ↦ -1) z (fun τ' ↦ cmEmbAt F d τ' (c : cmCompositum F d) •
          carayolTangentInvMap τ₀ (fun _ ↦ -1) z (fun τ'' ↦ Matrix.of (u τ'')) τ') := rfl
    have hq_id : (fun τ'' ↦ Matrix.of (FD u τ'')) =
        carayolTangentMap τ₀ (fun _ ↦ -1) z (fun τ' ↦ carayolRealEmb F d e₀ q τ' *
          carayolTangentInvMap τ₀ (fun _ ↦ -1) z (fun τ'' ↦ Matrix.of (u τ'')) τ') := rfl
    ext τ i j
    change carayolQuatActionFun d e₀ z q (carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u) τ i j =
      carayolCMActionFun τ₀ (fun _ ↦ -1) d z c (FD u) τ i j
    rw [carayolQuatActionFun, carayolCMActionFun, hcm_id, hq_id, htw.1, htw.1]
    simp only [mul_smul_comm]
  · refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun k x _ hx ↦ by rw [map_zsmul]; exact Submodule.smul_mem _ k hx) hu
    rintro _ ⟨a, ha, rfl⟩
    rw [h_beta a]
    exact Submodule.subset_span ⟨q * a,
      carayolSelfDualFrameLat_left_stable 𝒪 d P.α_herm hα_unit f.x hq ha, rfl⟩
  · let q' := carayolInv P.α q
    let X := carayolTangentInvMap τ₀ (fun _ ↦ -1) z (fun τ'' ↦ Matrix.of (u τ''))
    let Y := carayolTangentInvMap τ₀ (fun _ ↦ -1) z (fun τ'' ↦ Matrix.of (v τ''))
    have hX : carayolTangentInvMap τ₀ (fun _ ↦ -1) z (fun τ'' ↦ Matrix.of ((FD u) τ'')) =
        fun τ' ↦ carayolRealEmb F d e₀ q τ' * X τ' := htw.1 _
    have hY : carayolTangentInvMap τ₀ (fun _ ↦ -1) z
        (fun τ'' ↦ Matrix.of (carayolQuatActionFun d e₀ z q' v τ'')) =
        fun τ' ↦ carayolRealEmb F d e₀ q' τ' * Y τ' := htw.1 _
    have h_arch (U V : carayolComplexMatrix F) :
        carayolArchRiemann d e₀ P.α.val (fun τ ↦ carayolRealEmb F d e₀ q τ * U τ) V =
        carayolArchRiemann d e₀ P.α.val U (fun τ ↦ carayolRealEmb F d e₀ q' τ * V τ) := by
      have hstar_q' : carayolStar q' = P.α.val * q * (P.α⁻¹ : _).val := by
        simp only [q', carayolInv, carayolStar_mul (P.star_base D.a) (P.star_base D.b),
          P.α_herm, carayolStar_involutive,
          carayolStar_inv (P.star_base D.a) (P.star_base D.b) P.α_herm, mul_assoc]
      have hJ0 : sympJ0C * (-sympJ0C) = 1 := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [sympJ0C]
      have h0 : (carayolRealEmb F d e₀ q τ₀ * U τ₀ * ((-sympJ0C) * (V τ₀)ᴴ * sympJ0C) *
            splitQuatToMat F d e₀ P.α.val).trace =
          (U τ₀ * ((-sympJ0C) * (carayolRealEmb F d e₀ q' τ₀ * V τ₀)ᴴ * sympJ0C) *
            splitQuatToMat F d e₀ P.α.val).trace := by
        have hq'0 : (-sympJ0C) * (carayolRealEmb F d e₀ q' τ₀)ᴴ * sympJ0C *
            splitQuatToMat F d e₀ P.α.val =
            splitQuatToMat F d e₀ P.α.val * carayolRealEmb F d e₀ q τ₀ := by
          have hs := splitQuatToMat_star d e₀ q'
          rw [hstar_q'] at hs
          open scoped Classical in
          simpa [carayolRealEmb, ← (splitQuatToMat_hom_and_trace d e₀).2.2.1, ← mul_assoc,
            ← Units.val_mul] using congrArg (· * splitQuatToMat F d e₀ P.α.val) hs.symm
        rw [Matrix.conjTranspose_mul]
        calc (carayolRealEmb F d e₀ q τ₀ * U τ₀ * ((-sympJ0C) * (V τ₀)ᴴ * sympJ0C) *
              splitQuatToMat F d e₀ P.α.val).trace
            = (carayolRealEmb F d e₀ q τ₀ * (U τ₀ * ((-sympJ0C) * (V τ₀)ᴴ * sympJ0C) *
                splitQuatToMat F d e₀ P.α.val)).trace := by simp only [mul_assoc]
          _ = (U τ₀ * ((-sympJ0C) * (V τ₀)ᴴ * sympJ0C) *
                (splitQuatToMat F d e₀ P.α.val * carayolRealEmb F d e₀ q τ₀)).trace := by
                rw [Matrix.trace_mul_comm]; simp only [mul_assoc]
          _ = (U τ₀ * ((-sympJ0C) * (V τ₀)ᴴ * (sympJ0C * (-sympJ0C)) *
                (carayolRealEmb F d e₀ q' τ₀)ᴴ * sympJ0C) *
                splitQuatToMat F d e₀ P.α.val).trace := by
                rw [← hq'0]; simp only [mul_assoc]
          _ = (U τ₀ * ((-sympJ0C) * ((V τ₀)ᴴ * (carayolRealEmb F d e₀ q' τ₀)ᴴ) * sympJ0C) *
                splitQuatToMat F d e₀ P.α.val).trace := by
                rw [hJ0]; simp only [mul_one, mul_assoc]
      have hram : ∀ τ ∈ Finset.univ.erase τ₀,
          (carayolRealEmb F d e₀ q τ * U τ * (V τ)ᴴ * ramQuatToMat F d τ P.α.val).trace =
          (U τ * (carayolRealEmb F d e₀ q' τ * V τ)ᴴ * ramQuatToMat F d τ P.α.val).trace :=
        fun τ hmem ↦ by
        have hne := (Finset.mem_erase.mp hmem).1
        have hq'τ : (carayolRealEmb F d e₀ q' τ)ᴴ * ramQuatToMat F d τ P.α.val =
            ramQuatToMat F d τ P.α.val * carayolRealEmb F d e₀ q τ := by
          have hs := ramQuatToMat_star d (hindef.2 τ hne) q'
          rw [hstar_q'] at hs
          open scoped Classical in
          simpa [carayolRealEmb, hne, ← (ramQuatToMat_hom_and_trace d (hindef.2 τ hne)).2.2.1,
            ← mul_assoc, ← Units.val_mul] using
            congrArg (· * ramQuatToMat F d τ P.α.val) hs.symm
        rw [Matrix.conjTranspose_mul]
        calc (carayolRealEmb F d e₀ q τ * U τ * (V τ)ᴴ * ramQuatToMat F d τ P.α.val).trace
            = (carayolRealEmb F d e₀ q τ * (U τ * (V τ)ᴴ * ramQuatToMat F d τ P.α.val)).trace := by
                simp only [mul_assoc]
          _ = (U τ * (V τ)ᴴ * (ramQuatToMat F d τ P.α.val * carayolRealEmb F d e₀ q τ)).trace := by
                rw [Matrix.trace_mul_comm]; simp only [mul_assoc]
          _ = _ := by rw [← hq'τ]; simp only [mul_assoc]
      simp only [carayolArchRiemann, h0]
      rw [Finset.sum_congr rfl fun τ hmem ↦ by rw [hram τ hmem]]
    dsimp only [carayolHermitianPair]
    rw [hX, hY, (carayolJ_sq_and_left_mul τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z Y
        (carayolRealEmb F d e₀ q')).2,
      h_arch X (carayolJ τ₀ (fun _ ↦ -1) z Y), h_arch X Y]


end Lib.HilbertGalois.Carayol
