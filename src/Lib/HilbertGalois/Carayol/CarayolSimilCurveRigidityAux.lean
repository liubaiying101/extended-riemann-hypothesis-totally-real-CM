module

public import Lib.HilbertGalois.Carayol.CarayolAnalyticTheta
public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.HilbertGalois.Carayol.CarayolFiniteDenseAux3
import Lib.HilbertGalois.Carayol.CarayolSimilCurveConverseAux
import Lib.Shimura.ArcExtension
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic.Lemma
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Auxiliary Rigidity Helpers for `CarayolSimilCurve`

Algebraic action helpers for `carayolQuatActionFun` plus extracted `B`-linearity, Riemann-form
equality, and level-datum preservation lemmas for `carayol_complexPts_torus_iso`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section ComplexMapHelpers

lemma carayolQuatActionFun_cmScalar {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (w : UpperHalfPlane)
    (c : 𝓞 (cmCompositum F d)) (u : carayolTangentSpace F) :
    carayolQuatActionFun d e₀ w ⟨(c : cmCompositum F d), 0, 0, 0⟩ u = carayolCMActionFun τ₀ (fun _ ↦ -1) d w c u := by
  ext τ i j; change carayolTangentMap τ₀ (fun _ ↦ -1) w _ τ i j = carayolTangentMap τ₀ (fun _ ↦ -1) w _ τ i j
  congr 1; funext τ'; by_cases hτ : τ' = τ₀
  · subst hτ; ext a b; simp [carayolRealEmb, splitQuatToMat, smul_eq_mul]
  · ext a b; fin_cases a <;> fin_cases b <;> simp [carayolRealEmb, hτ, ramQuatToMat, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma carayolQuatActionFun_add_quat {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (w : UpperHalfPlane)
    (q₁ q₂ : carayolAlg D (cmCompositum F d)) (u : carayolTangentSpace F) :
    carayolQuatActionFun d e₀ w (q₁ + q₂) u = carayolQuatActionFun d e₀ w q₁ u + carayolQuatActionFun d e₀ w q₂ u := by
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1; have htw := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl) w
  have hm : (fun τ ↦ carayolRealEmb F d e₀ (q₁ + q₂) τ * carayolTangentInvMap τ₀ sgn w (fun τ' ↦ Matrix.of (u τ')) τ) =
      (fun τ ↦ carayolRealEmb F d e₀ q₁ τ * carayolTangentInvMap τ₀ sgn w (fun τ' ↦ Matrix.of (u τ')) τ) +
      (fun τ ↦ carayolRealEmb F d e₀ q₂ τ * carayolTangentInvMap τ₀ sgn w (fun τ' ↦ Matrix.of (u τ')) τ) := by
    funext τ; by_cases hτ : τ = τ₀
    · subst hτ; simp [carayolRealEmb, (splitQuatToMat_hom_and_trace d e₀).2.1, add_mul]
    · simp [carayolRealEmb, hτ, (ramQuatToMat_hom_and_trace d (hindef.2 τ hτ)).2.1, add_mul]
  ext τ i j; change carayolTangentMap τ₀ sgn w _ τ i j = _; rw [hm, htw.2.2.1]; rfl

private lemma carayolQuatActionFun_mul_quat {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (w : UpperHalfPlane)
    (q₁ q₂ : carayolAlg D (cmCompositum F d)) (u : carayolTangentSpace F) :
    carayolQuatActionFun d e₀ w (q₁ * q₂) u = carayolQuatActionFun d e₀ w q₁ (carayolQuatActionFun d e₀ w q₂ u) := by
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1; have htw := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl) w
  have hid : carayolTangentInvMap τ₀ sgn w (fun τ ↦ Matrix.of (carayolQuatActionFun d e₀ w q₂ u τ)) =
      fun τ ↦ carayolRealEmb F d e₀ q₂ τ * carayolTangentInvMap τ₀ sgn w (fun τ' ↦ Matrix.of (u τ')) τ := htw.1 _
  have hm : (fun τ ↦ carayolRealEmb F d e₀ (q₁ * q₂) τ * carayolTangentInvMap τ₀ sgn w (fun τ' ↦ Matrix.of (u τ')) τ) =
      fun τ ↦ carayolRealEmb F d e₀ q₁ τ * (carayolRealEmb F d e₀ q₂ τ * carayolTangentInvMap τ₀ sgn w (fun τ' ↦ Matrix.of (u τ')) τ) := by
    funext τ; rw [← mul_assoc]; congr 1; by_cases hτ : τ = τ₀
    · subst hτ; simp [carayolRealEmb, (splitQuatToMat_hom_and_trace d e₀).2.2.1]
    · simp [carayolRealEmb, hτ, (ramQuatToMat_hom_and_trace d (hindef.2 τ hτ)).2.2.1]
  ext τ i j; change carayolTangentMap τ₀ sgn w _ τ i j = carayolTangentMap τ₀ sgn w _ τ i j; rw [hid, hm]

private lemma carayolQuatActionFun_one_quat {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (w : UpperHalfPlane) (u : carayolTangentSpace F) :
    carayolQuatActionFun d e₀ w 1 u = u := by
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1; have htw := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl) w
  have h1 : (fun τ ↦ carayolRealEmb F d e₀ 1 τ * carayolTangentInvMap τ₀ sgn w (fun τ' ↦ Matrix.of (u τ')) τ) =
      carayolTangentInvMap τ₀ sgn w (fun τ' ↦ Matrix.of (u τ')) := by
    funext τ; by_cases hτ : τ = τ₀
    · subst hτ; simp [carayolRealEmb, (splitQuatToMat_hom_and_trace (F := F) d e₀).1]
    · simp [carayolRealEmb, hτ, (ramQuatToMat_hom_and_trace (F := F) d (hindef.2 τ hτ)).1]
  ext τ i j; change carayolTangentMap τ₀ sgn w _ τ i j = _; rw [h1]; exact congrFun (congrFun (congrFun (htw.2.1 _) τ) i) j

private lemma carayolQuatActionFun_rsmul_quat {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (w : UpperHalfPlane)
    (r : ℝ) (q : carayolAlg D (cmCompositum F d)) (u : carayolTangentSpace F) :
    carayolQuatActionFun d e₀ w q (r • u) = r • carayolQuatActionFun d e₀ w q u := by
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1; have htw := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl) w
  have hm : carayolTangentInvMap τ₀ sgn w (fun τ' ↦ Matrix.of ((r • u) τ')) =
      r • carayolTangentInvMap τ₀ sgn w (fun τ' ↦ Matrix.of (u τ')) := by rw [← show carayolTangentMap τ₀ sgn w
        (r • carayolTangentInvMap τ₀ sgn w (fun τ' ↦ Matrix.of (u τ'))) = fun τ' ↦ Matrix.of ((r • u) τ') from
          by rw [htw.2.2.2.1, htw.2.1]; rfl, htw.1]
  have hm2 : (fun τ ↦ carayolRealEmb F d e₀ q τ * carayolTangentInvMap τ₀ sgn w (fun τ' ↦ Matrix.of ((r • u) τ')) τ) =
      r • (fun τ ↦ carayolRealEmb F d e₀ q τ * carayolTangentInvMap τ₀ sgn w (fun τ' ↦ Matrix.of (u τ')) τ) := by
    funext τ; rw [hm]; ext i j; simp [Complex.real_smul]
  ext τ i j; change carayolTangentMap τ₀ sgn w _ τ i j = _; rw [hm2, htw.2.2.2.1]; rfl

private def carayolQuatActionHomR {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (w : UpperHalfPlane)
    (q : carayolAlg D (cmCompositum F d)) : carayolTangentSpace F →L[ℝ] carayolTangentSpace F :=
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1; let htw := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl) w
  LinearMap.toContinuousLinearMap ⟨⟨carayolQuatActionFun d e₀ w q, fun a b ↦ by
    have ha : (fun τ ↦ carayolRealEmb F d e₀ q τ * carayolTangentInvMap τ₀ sgn w (fun τ' ↦ Matrix.of ((a + b) τ')) τ) =
        (fun τ ↦ carayolRealEmb F d e₀ q τ * carayolTangentInvMap τ₀ sgn w (fun τ' ↦ Matrix.of (a τ')) τ) +
        (fun τ ↦ carayolRealEmb F d e₀ q τ * carayolTangentInvMap τ₀ sgn w (fun τ' ↦ Matrix.of (b τ')) τ) := by
      have hsum : carayolTangentMap τ₀ sgn w (carayolTangentInvMap τ₀ sgn w (fun τ' ↦ Matrix.of (a τ')) +
          carayolTangentInvMap τ₀ sgn w (fun τ' ↦ Matrix.of (b τ'))) = fun τ' ↦ Matrix.of ((a + b) τ') := by
        rw [htw.2.2.1, htw.2.1, htw.2.1]; rfl
      funext τ; rw [← hsum, htw.1]; ext i j; simp [mul_add]
    ext τ i j; change carayolTangentMap τ₀ sgn w _ τ i j = _; rw [ha, htw.2.2.1]; rfl⟩,
    fun r u ↦ carayolQuatActionFun_rsmul_quat d e₀ w r q u⟩

private lemma carayolQuatActionFun_qsmul_quat {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (w : UpperHalfPlane)
    (r : ℚ) (q : carayolAlg D (cmCompositum F d)) (u : carayolTangentSpace F) :
    carayolQuatActionFun d e₀ w (r • q) u = (r : ℝ) • carayolQuatActionFun d e₀ w q u := by
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1; have htw := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl) w
  have hm : (fun τ ↦ carayolRealEmb F d e₀ (r • q) τ * carayolTangentInvMap τ₀ sgn w (fun τ' ↦ Matrix.of (u τ')) τ) =
      (r : ℝ) • (fun τ ↦ carayolRealEmb F d e₀ q τ * carayolTangentInvMap τ₀ sgn w (fun τ' ↦ Matrix.of (u τ')) τ) := by
    funext τ; have hqr : r • q = (r : cmCompositum F d) • q := by rcases q with ⟨_, _, _, _⟩; ext <;> simp [Rat.smul_def]
    have hcm : carayolRealEmb F d e₀ ((r : cmCompositum F d) • q) τ = (r : ℂ) • carayolRealEmb F d e₀ q τ := by
      by_cases hτ : τ = τ₀
      · subst hτ; ext a b; simp [carayolRealEmb, splitQuatToMat, smul_eq_mul]; ring
      · ext a b; fin_cases a <;> fin_cases b <;> simp [carayolRealEmb, hτ, ramQuatToMat, smul_eq_mul] <;> ring
    rw [hqr, hcm, smul_mul_assoc]; ext a b; simp [Complex.real_smul]
  ext τ i j; change carayolTangentMap τ₀ sgn w _ τ i j = _; rw [hm, htw.2.2.2.1]; rfl

end ComplexMapHelpers

section RigidityHelpers

lemma carayol_complexPts_phi_quat
    {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (𝒪 : D.QuatOrder)
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ_M : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ_M)
    {η₁ : Spec (CommRingCat.of ℂ) ⟶ S}
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (w₁ w₂ : UpperHalfPlane)
    {L₂ : Submodule ℤ (carayolTangentSpace F)} (hL₂ : New.IsFullRankLattice L₂)
    (e₁ e₂' : carayolTangentSpace F →+ (Over.mk η₁ ⟶ X.total))
    (Φ : carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F)
    (Fcm₁ Fcm₂ : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
    (hFcm₁ : ∀ (c : 𝓞 (cmCompositum F d)) (u : carayolTangentSpace F), Fcm₁ c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d w₁ c u)
    (hFcm₂ : ∀ (c : 𝓞 (cmCompositum F d)) (u : carayolTangentSpace F), Fcm₂ c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d w₂ c u)
    (he₂'_ker : ∀ (u : carayolTangentSpace F), e₂' u = 0 ↔ u ∈ L₂)
    (he_Φ : ∀ (u : carayolTangentSpace F), e₂' (Φ u) = e₁ u)
    (he₁_smul : ∀ (c : 𝓞 (cmCompositum F d)) (u : carayolTangentSpace F), c • e₁ u = e₁ (Fcm₁ c u))
    (he₂_smul : ∀ (c : 𝓞 (cmCompositum F d)) (u : carayolTangentSpace F), c • e₂' u = e₂' (Fcm₂ c u))
    (he₁_quat : ∀ (q : 𝒪.carrier) (u : carayolTangentSpace F), e₁ u ≫ X.quatAct q =
      e₁ (carayolQuatActionFun d e₀ w₁ (quatMap (algebraMap F (cmCompositum F d)) q.val) u))
    (he₂_quat : ∀ (q : 𝒪.carrier) (u : carayolTangentSpace F), e₂' u ≫ X.quatAct q =
      e₂' (carayolQuatActionFun d e₀ w₂ (quatMap (algebraMap F (cmCompositum F d)) q.val) u)) :
    ∀ (q : carayolAlg D (cmCompositum F d)) (u : carayolTangentSpace F),
      Φ (carayolQuatActionFun d e₀ w₁ q u) = carayolQuatActionFun d e₀ w₂ q (Φ u) := by
  have _ := hL₂; let E := cmCompositum F d
  have hΦ_const_zero (f : carayolTangentSpace F →L[ℝ] carayolTangentSpace F)
      (hf_mem : ∀ u, f u ∈ L₂) (u : carayolTangentSpace F) : f u = 0 := by
    have hmem (t : ℝ) : t • f u ∈ L₂ := by rw [← f.map_smul]; exact hf_mem _
    have hc : (⟨(1 : ℝ) • f u, hmem 1⟩ : L₂) = ⟨(0 : ℝ) • f u, hmem 0⟩ :=
      TotallyDisconnectedSpace.eq_of_continuous (f := fun t : ℝ ↦ (⟨t • f u, hmem t⟩ : L₂))
        ((continuous_id.smul continuous_const).subtype_mk hmem) 1 0
    simpa using congrArg Subtype.val hc
  have hΦ_cm (c : 𝓞 E) (u : carayolTangentSpace F) : Φ (Fcm₁ c u) = Fcm₂ c (Φ u) :=
    sub_eq_zero.mp <| hΦ_const_zero
      (Φ.toContinuousLinearMap.restrictScalars ℝ ∘L (Fcm₁ c).restrictScalars ℝ -
        (Fcm₂ c).restrictScalars ℝ ∘L Φ.toContinuousLinearMap.restrictScalars ℝ)
      (fun v ↦ (he₂'_ker _).mp (by
        change e₂' (Φ (Fcm₁ c v) - Fcm₂ c (Φ v)) = 0
        rw [e₂'.map_sub, he_Φ, ← he₁_smul, ← he₂_smul, he_Φ, sub_self])) u
  have hΦ_O (q : 𝒪.carrier) (u : carayolTangentSpace F) :
      Φ (carayolQuatActionFun d e₀ w₁ (quatMap (algebraMap F E) q.val) u) =
        carayolQuatActionFun d e₀ w₂ (quatMap (algebraMap F E) q.val) (Φ u) :=
    sub_eq_zero.mp <| hΦ_const_zero
      (Φ.toContinuousLinearMap.restrictScalars ℝ ∘L
          carayolQuatActionHomR d e₀ w₁ (quatMap (algebraMap F E) q.val) -
        carayolQuatActionHomR d e₀ w₂ (quatMap (algebraMap F E) q.val) ∘L
          Φ.toContinuousLinearMap.restrictScalars ℝ)
      (fun v ↦ (he₂'_ker _).mp (by
        change e₂' (Φ (carayolQuatActionFun d e₀ w₁ (quatMap (algebraMap F E) q.val) v) -
          carayolQuatActionFun d e₀ w₂ (quatMap (algebraMap F E) q.val) (Φ v)) = 0
        rw [e₂'.map_sub, he_Φ, ← he₁_quat, ← he₂_quat, he_Φ, sub_self])) u
  have hΦ_ord : ∀ q ∈ carayolOrder 𝒪 d, ∀ u, Φ (carayolQuatActionFun d e₀ w₁ q u) =
      carayolQuatActionFun d e₀ w₂ q (Φ u) := by
    intro q hq
    induction hq using Subring.closure_induction with
    | mem z hz =>
      rcases hz with ⟨c, rfl⟩ | ⟨q', hq', rfl⟩
      · intro u; simpa [carayolQuatActionFun_cmScalar, hFcm₁, hFcm₂] using hΦ_cm c u
      · exact hΦ_O ⟨q', hq'⟩
    | zero => intro u; rw [← zero_smul ℚ (1 : carayolAlg D E), carayolQuatActionFun_qsmul_quat,
        carayolQuatActionFun_qsmul_quat]; simp
    | one => intro u; simp [carayolQuatActionFun_one_quat hindef]
    | add _ _ _ _ ha hb => intro u; simp [carayolQuatActionFun_add_quat hindef, ha, hb]
    | neg a _ ha =>
      intro u; rw [show -a = (-1 : ℚ) • a by simp, carayolQuatActionFun_qsmul_quat,
        carayolQuatActionFun_qsmul_quat,
        show ((-1 : ℚ) : ℝ) • carayolQuatActionFun d e₀ w₁ a u =
          -(carayolQuatActionFun d e₀ w₁ a u) by norm_num,
        show ((-1 : ℚ) : ℝ) • carayolQuatActionFun d e₀ w₂ a (Φ u) =
          -(carayolQuatActionFun d e₀ w₂ a (Φ u)) by norm_num, Φ.map_neg, ha]
    | mul _ _ _ _ ha hb => intro u; simp [carayolQuatActionFun_mul_quat hindef, ha, hb]
  intro q u
  have hmem : q ∈ Submodule.span ℚ (carayolOrder 𝒪 d : Set (carayolAlg D E)) :=
    (carayolOrder_span_rat 𝒪 d).symm ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun y _ ↦ Φ (carayolQuatActionFun d e₀ w₁ y u) =
      carayolQuatActionFun d e₀ w₂ y (Φ u)) (fun y hy ↦ hΦ_ord y hy u)
    (by rw [← zero_smul ℚ (1 : carayolAlg D E), carayolQuatActionFun_qsmul_quat,
          carayolQuatActionFun_qsmul_quat]; simp)
    (fun _ _ _ _ ha hb ↦ by simp [carayolQuatActionFun_add_quat hindef, ha, hb])
    (fun r _ _ ha ↦ by
      rw [carayolQuatActionFun_qsmul_quat, carayolQuatActionFun_qsmul_quat,
        ← Complex.coe_smul (r : ℝ), Φ.map_smul, Complex.coe_smul, ha]) hmem

lemma carayol_complexPts_riem_eq
    {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (𝒪 : D.QuatOrder)
    (P_pel : CarayolPELDatum F D τ₀ (cmCompositum F d)) (Q : Finset ℕ) (b : ℕ → ℤ) (N₁ : ℕ)
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    {M : Over (Spec (CommRingCat.of R))}
    [Finite (carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁)]
    {Lg : AddSubgroup (carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁)}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : _ →+ Lev}
    {τ_M : M.left ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    (X : CarayolThetaFamily (F := F) 𝒪 d (carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁) Lg Lev inclH M.left τ_M)
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (ob₁ : CarayolThetaObject X (Spec (CommRingCat.of ℂ)))
    {L₁ L₂ : Submodule ℤ (carayolTangentSpace F)}
    (hL₁ : New.IsFullRankLattice L₁) (hL₂ : New.IsFullRankLattice L₂)
    {e₁ e₂' : carayolTangentSpace F →+ (Over.mk (ob₁ : Spec (CommRingCat.of ℂ) ⟶ M.left) ⟶ X.total)}
    {u₁ u₂ : New.Uniformisation ob₁.groupScheme (carayolTangentSpace F)}
    (hu₁_exp : ∀ w, u₁.expMap w = (ob₁.isGroupBaseChange.pointEquiv (T := 𝟙_ _)).symm (e₁ w))
    (hu₂_exp : ∀ w, u₂.expMap w = (ob₁.isGroupBaseChange.pointEquiv (T := 𝟙_ _)).symm (e₂' w))
    (hu₁_lat : u₁.lattice = L₁) (hu₂_lat : u₂.lattice = L₂)
    (Φ : carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F)
    (hΦ_exp : ∀ z, u₂.expMap (Φ z) = u₁.expMap z)
    (w₁ w₂ : UpperHalfPlane)
    (B₁ : New.ThetaTori.LatticeForm L₁) (B₂ : New.ThetaTori.LatticeForm L₂)
    (hB₁ : ∀ u v, B₁ u v = carayolHermitianPair d e₀ P_pel.α.val (fun _ ↦ -1) N₁ w₁ u v)
    (hB₂ : ∀ u v, B₂ u v = carayolHermitianPair d e₀ P_pel.α.val (fun _ ↦ -1) N₁ w₂ u v)
    {Fcm₁ : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    {Fcm₂ : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hact₁ : New.ThetaTori.IsHermitianAction L₁ B₁ Fcm₁ (carayolHalfInt F d))
    (hact₂ : New.ThetaTori.IsHermitianAction L₂ B₂ Fcm₂ (carayolHalfInt F d))
    (hodd₁ : Odd (Nat.card (CarayolDualTorsion B₁)))
    (hodd₂ : Odd (Nat.card (CarayolDualTorsion B₂)))
    (eT₁ : CarayolDualTorsion B₁ ≃+ carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁)
    (eT₂ : CarayolDualTorsion B₂ ≃+ carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁)
    (hΛ₁ : ∀ x : B₁.dualLattice, QuotientAddGroup.mk x ∈ Lg.comap eT₁.toAddMonoidHom ↔
      ∀ y : B₁.dualLattice, QuotientAddGroup.mk y ∈ Lg.comap eT₁.toAddMonoidHom → B₁.riemannPhase x y = 1)
    (hΛ₂ : ∀ x : B₂.dualLattice, QuotientAddGroup.mk x ∈ Lg.comap eT₂.toAddMonoidHom ↔
      ∀ y : B₂.dualLattice, QuotientAddGroup.mk y ∈ Lg.comap eT₂.toAddMonoidHom → B₂.riemannPhase x y = 1)
    {θ₁ θ₂ : carayolTangentSpace F → ℂ}
    (hθ₁ : θ₁ ∈ B₁.thetaSpace (L := lagrangianLattice B₁ (Lg.comap eT₁.toAddMonoidHom))
      (carayolRescaledAction hact₁ hodd₁).multiplier ∧ θ₁ ≠ 0)
    (hθ₂ : θ₂ ∈ B₂.thetaSpace (L := lagrangianLattice B₂ (Lg.comap eT₂.toAddMonoidHom))
      (carayolRescaledAction hact₂ hodd₂).multiplier ∧ θ₂ ≠ 0)
    (he₁_coords : ∀ u : carayolTangentSpace F, X.lineBundle.IsHomogeneousCoords (e₁ u).left fun t ↦
      carayolThetaCoord (carayolRescaledAction hact₁ hodd₁) θ₁ (eT₁.symm t) u)
    (he₂_coords : ∀ u : carayolTangentSpace F, X.lineBundle.IsHomogeneousCoords (e₂' u).left fun t ↦
      carayolThetaCoord (carayolRescaledAction hact₂ hodd₂) θ₂ (eT₂.symm t) u) :
    ∀ u v : carayolTangentSpace F,
      (carayolHermitianPair d e₀ P_pel.α.val (fun _ ↦ -1) N₁ w₂ (Φ u) (Φ v) -
          carayolHermitianPair d e₀ P_pel.α.val (fun _ ↦ -1) N₁ w₂ (Φ v) (Φ u)).im =
        (carayolHermitianPair d e₀ P_pel.α.val (fun _ ↦ -1) N₁ w₁ u v -
          carayolHermitianPair d e₀ P_pel.α.val (fun _ ↦ -1) N₁ w₁ v u).im := by
  have _ := hL₁; have _ := hL₂
  let _ : Fintype (carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁) := Fintype.ofFinite _
  have hN₁_emb : ob₁.lineBundle.IsProjEmbedding ob₁.groupScheme.hom :=
    X.embeds.of_isPullback ob₁.isGroupBaseChange.isPullback
  let h₁ := carayolRescaledAction hact₁ hodd₁; let h₂ := carayolRescaledAction hact₂ hodd₂
  have hY₁ : New.HasThetaCoords u₁.lattice (New.atGeneric u₁.expMap) ob₁.lineBundle B₁ h₁.multiplier
      (fun u t ↦ carayolThetaCoord h₁ θ₁ (eT₁.symm t) u) :=
    { isLinearSystem := hN₁_emb.isLinearSystem
      isAppellHumbert := by rw [hu₁_lat]; exact h₁.isAppellHumbert
      mem_thetaSpace := fun t ↦ by rw [hu₁_lat]; exact (carayolThetaCoord_mem_and_span h₁ hΛ₁ hθ₁.1 hθ₁.2).1 (eT₁.symm t)
      hasFieldCoords := fun u ↦ by
        rw [New.atGeneric_eq, CarayolThetaObject.lineBundle, New.LineBundle.IsHomogeneousCoords.pull_iff]
        have h_eq : (u₁.expMap u).left ≫ ob₁.toFamily.left = (e₁ u).left := by
          rw [hu₁_exp]; exact ob₁.isGroupBaseChange.isPullback.lift_fst _ _ _
        rw [h_eq]; exact he₁_coords u }
  have hY₂ : New.HasThetaCoords u₂.lattice (New.atGeneric u₂.expMap) ob₁.lineBundle B₂ h₂.multiplier
      (fun u t ↦ carayolThetaCoord h₂ θ₂ (eT₂.symm t) u) :=
    { isLinearSystem := hN₁_emb.isLinearSystem
      isAppellHumbert := by rw [hu₂_lat]; exact h₂.isAppellHumbert
      mem_thetaSpace := fun t ↦ by rw [hu₂_lat]; exact (carayolThetaCoord_mem_and_span h₂ hΛ₂ hθ₂.1 hθ₂.2).1 (eT₂.symm t)
      hasFieldCoords := fun u ↦ by
        rw [New.atGeneric_eq, CarayolThetaObject.lineBundle, New.LineBundle.IsHomogeneousCoords.pull_iff]
        have h_eq : (u₂.expMap u).left ≫ ob₁.toFamily.left = (e₂' u).left := by
          rw [hu₂_exp]; exact ob₁.isGroupBaseChange.isPullback.lift_fst _ _ _
        rw [h_eq]; exact he₂_coords u }
  have hY₂_pull := hY₂.pull Φ.toContinuousLinearMap (f := 𝟙 _) (e' := New.atGeneric u₁.expMap)
    (fun z ↦ by rw [Category.comp_id, New.atGeneric_eq, New.atGeneric_eq]; exact congrArg Over.Hom.left (hΦ_exp z))
    (fun l hl ↦ (u₂.eq_zero_iff (Φ.toContinuousLinearMap l)).mpr (by
      change u₂.expMap (Φ l) = 0; rw [hΦ_exp]; exact (u₁.eq_zero_iff l).mp hl))
  rw [New.LineBundle.pull_id] at hY₂_pull
  obtain ⟨w_fr, hw_fr⟩ := New.LineBundle.picClass_eq_iff.mp (rfl : ob₁.lineBundle.picClass = ob₁.lineBundle.picClass)
  obtain ⟨h_riem, -, -⟩ := hY₂_pull.riemannForm_eq_of_isFrame hY₁ hw_fr (hY₁.holomorphicAt hN₁_emb)
    fun l hl ↦ New.atGeneric_add_of_map_eq_zero u₁.expMap ((u₁.eq_zero_iff l).mp hl)
  intro u v
  have hr := congrArg (fun (f : carayolTangentSpace F →ₗ[ℝ] carayolTangentSpace F →ₗ[ℝ] ℝ) ↦ f u v) h_riem
  rw [New.riemannForm_def, New.riemannForm_def] at hr
  change (B₂ (Φ u) (Φ v) - B₂ (Φ v) (Φ u)).im / (2 * Real.pi) =
    (B₁ u v - B₁ v u).im / (2 * Real.pi) at hr
  simp only [hB₁, hB₂] at hr; exact (div_left_inj₀ (by positivity : (2 * Real.pi) ≠ 0)).mp hr

lemma carayol_complexPts_lev_mem
    {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (𝒪 : D.QuatOrder)
    (P_pel : CarayolPELDatum F D τ₀ (cmCompositum F d)) (Q : Finset ℕ) (b : ℕ → ℤ)
    (N₁ r i_cut : ℕ)
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    [Module (𝓞 (cmCompositum F d)) (carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut)]
    {inclH : H →+ carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut}
    {S : Scheme} {τ_M : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg (carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut) inclH S τ_M)
    {η₁ : Spec (CommRingCat.of ℂ) ⟶ S}
    {e₁ e₂' : carayolTangentSpace F →+ (Over.mk η₁ ⟶ X.total)}
    (Φ : carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F)
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (f₁ f₂ : CarayolSignedFrame d e₀)
    (w₁ w₂ : UpperHalfPlane)
    (L₁ L₂ : Submodule ℤ (carayolTangentSpace F))
    (hL₁_def : L₁ = carayolBetaPeriodLattice 𝒪 d P_pel.α Q b f₁ w₁)
    (hL₂_def : L₂ = carayolBetaPeriodLattice 𝒪 d P_pel.α Q b f₂ w₂)
    (he₂'_ker : ∀ (u : carayolTangentSpace F), e₂' u = 0 ↔ u ∈ L₂)
    (he_Φ : ∀ (u : carayolTangentSpace F), e₂' (Φ u) = e₁ u)
    (hΦ_L : ∀ (u : carayolTangentSpace F), u ∈ L₁ ↔ Φ u ∈ L₂)
    {lev1 lev2 : carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut → carayolTangentSpace F}
    {y₁_g y₂_g : carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut → carayolAlg D (cmCompositum F d)}
    (hlev1_eq : ∀ a, lev1 a = carayolBetaPeriodMap f₁ w₁ (y₁_g a))
    (hlev2_eq : ∀ a, lev2 a = carayolBetaPeriodMap f₂ w₂ (y₂_g a))
    (hy₁_ad : ∀ a, carayolDiagEmbE D _ (y₁_g a) * f₁.x.val -
      carayolDiagEmbE D _ a.out.1 ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b)
    (hy₂_ad : ∀ a, carayolDiagEmbE D _ (y₂_g a) * f₂.x.val -
      carayolDiagEmbE D _ a.out.1 ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b)
    (hpt_eq : ∀ a, e₁ (lev1 a) = e₂' (lev2 a))
    (a : carayolAlg D (cmCompositum F d)) (ha : a ∈ carayolBaseDualLat 𝒪 d P_pel.α Q b (r ^ i_cut * N₁))
    (y₁ y₂ : carayolAlg D (cmCompositum F d))
    (hy₁ : carayolDiagEmbE D (cmCompositum F d) y₁ * f₁.x.val -
      carayolDiagEmbE D (cmCompositum F d) a ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b)
    (hy₂ : carayolDiagEmbE D (cmCompositum F d) y₂ * f₂.x.val -
      carayolDiagEmbE D (cmCompositum F d) a ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b) :
    Φ (carayolBetaPeriodMap f₁ w₁ y₁) - carayolBetaPeriodMap f₂ w₂ y₂ ∈ L₂ := by
  let E := cmCompositum F d; let Slat := carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b
  have ha_lev : a ∈ carayolLevelLat 𝒪 d P_pel.α Q b N₁ r i_cut := by
    rw [← carayolBaseDualLat_r_pow_eq]; exact ha
  let a_I : carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut := QuotientAddGroup.mk ⟨a, ha_lev⟩
  have ha_out : carayolDiagEmbE D E a_I.out.1 - carayolDiagEmbE D E a ∈ Slat := by
    have hq : -a_I.out.1 + a ∈ carayolSelfDualFrameLat 𝒪 d P_pel.α Q b 1 :=
      QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' a_I)
    have hmem : carayolDiagEmbE D E (-a_I.out.1 + a) * (1 : carayolAdelicUnits D E).val ∈ Slat := hq
    rw [Units.val_one, mul_one, map_add, map_neg] at hmem
    have hneg := Slat.neg_mem hmem
    rw [neg_add, neg_neg] at hneg
    rw [sub_eq_add_neg]; exact hneg
  have hdiff₁ : carayolBetaPeriodMap f₁ w₁ y₁ - lev1 a_I ∈ L₁ := by
    rw [hlev1_eq a_I, hL₁_def]
    change carayolBetaPeriodLin' hindef d f₁ w₁ y₁ - carayolBetaPeriodLin' hindef d f₁ w₁ (y₁_g a_I) ∈ _
    rw [← map_sub]; refine Submodule.subset_span ⟨y₁ - y₁_g a_I, ?_, rfl⟩
    change carayolDiagEmbE D E (y₁ - y₁_g a_I) * f₁.x.val ∈ Slat
    let u₁ := carayolDiagEmbE D E y₁ * f₁.x.val
    let v₁ := carayolDiagEmbE D E (y₁_g a_I) * f₁.x.val
    let p := carayolDiagEmbE D E a; let q := carayolDiagEmbE D E a_I.out.1
    rw [map_sub, sub_mul, show u₁ - v₁ = (u₁ - p) - (v₁ - q) - (q - p) by abel]
    exact Slat.sub_mem (Slat.sub_mem hy₁ (hy₁_ad a_I)) ha_out
  have hdiff₂ : lev2 a_I - carayolBetaPeriodMap f₂ w₂ y₂ ∈ L₂ := by
    rw [hlev2_eq a_I, hL₂_def]
    change carayolBetaPeriodLin' hindef d f₂ w₂ (y₂_g a_I) - carayolBetaPeriodLin' hindef d f₂ w₂ y₂ ∈ _
    rw [← map_sub]; refine Submodule.subset_span ⟨y₂_g a_I - y₂, ?_, rfl⟩
    change carayolDiagEmbE D E (y₂_g a_I - y₂) * f₂.x.val ∈ Slat
    let u₂ := carayolDiagEmbE D E y₂ * f₂.x.val
    let v₂ := carayolDiagEmbE D E (y₂_g a_I) * f₂.x.val
    let p := carayolDiagEmbE D E a; let q := carayolDiagEmbE D E a_I.out.1
    rw [map_sub, sub_mul, show v₂ - u₂ = (v₂ - q) + (q - p) - (u₂ - p) by abel]
    exact Slat.sub_mem (Slat.add_mem (hy₂_ad a_I) ha_out) hy₂
  have hpt_Φ : Φ (lev1 a_I) - lev2 a_I ∈ L₂ := (he₂'_ker _).mp <| by
    rw [e₂'.map_sub, he_Φ, hpt_eq a_I, sub_self]
  let A := Φ (carayolBetaPeriodMap f₁ w₁ y₁ - lev1 a_I)
  let B := Φ (lev1 a_I) - lev2 a_I
  let C := lev2 a_I - carayolBetaPeriodMap f₂ w₂ y₂
  rw [show Φ (carayolBetaPeriodMap f₁ w₁ y₁) - carayolBetaPeriodMap f₂ w₂ y₂ = A + B + C by
    dsimp only [A, B, C]; rw [Φ.map_sub]; abel]
  exact L₂.add_mem (L₂.add_mem ((hΦ_L _).mp hdiff₁) hpt_Φ) hdiff₂

end RigidityHelpers

end Lib.HilbertGalois.Carayol
