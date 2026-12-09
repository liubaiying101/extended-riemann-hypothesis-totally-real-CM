module

public import Lib.HilbertGalois.Carayol.CarayolLevelCoverBase
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverStab
public import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift
import Lib.HilbertGalois.Carayol.CarayolLevelCoverFiberInv
import Lib.HilbertGalois.Carayol.CarayolSimilCurve
import Lib.HilbertGalois.Carayol.CarayolSimilCurveConverseAux

/-!
# Blocker B (Part 3c): Exact Orbit Equivalence for Extra-Level Covers

Proves `carayol_extra_pts_simil_invariant_iff`: two complex points `(z₁, g₁)` and `(z₂, g₂)` are
equivalent modulo `G'(ℚ)⁺` and `K_Y = carayolExtraLevelStab` iff they have the same base point `η`
and the same extra torsion points `e(betaMap(y_extra g j))` in `X.total`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Submodule UpperHalfPlane
open scoped Matrix NumberField ComplexOrder Quaternion

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Exact orbit equivalence for `K_Y = carayolExtraLevelStab`: two complex points `(z₁, g₁)` and
`(z₂, g₂)` are equivalent modulo `G'(ℚ)⁺` and `K_Y` iff they have the same base point `η` and the
same extra torsion points `e(betaMap(y_extra g j))` in `X.total`. -/
theorem carayol_extra_pts_simil_invariant_iff {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    (pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad)
    {s : ℕ} (a : Fin s → carayolAdelicAlg D (cmCompositum F d))
    (y_extra : carayolSimilAdelic D d → Fin s → carayolAlg D (cmCompositum F d))
    (hy_extra : ∀ g j,
      carayolDiagEmbE D (cmCompositum F d) (y_extra g j) *
        (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) g).x.val - a j ∈
        carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b)
    (z₁ z₂ : UpperHalfPlane) (g₁ g₂ : carayolSimilAdelic D d) :
    let e₀ := Classical.choice hindef.1
    let fOf := fun g : carayolSimilAdelic D d ↦ carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g
    let n₁ := (g₁, carayolCanonZ hindef d (e₀ := e₀) g₁ z₁)
    let n₂ := (g₂, carayolCanonZ hindef d (e₀ := e₀) g₂ z₂)
    carayolSimilCurveSetoid D τ₀ hindef.1 d
      (carayolExtraLevelStab 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut) s a)
      (z₁, g₁) (z₂, g₂) ↔
      pkg.G.complexPts (pkg.hκ.symm.mp n₁) = pkg.G.complexPts (pkg.hκ.symm.mp n₂) ∧
      ∀ j : Fin s,
        (pkg.e (pkg.hκ.symm.mp n₁) (carayolBetaPeriodMap (fOf g₁) n₁.2 (y_extra g₁ j))).left =
        (pkg.e (pkg.hκ.symm.mp n₂) (carayolBetaPeriodMap (fOf g₂) n₂.2 (y_extra g₂ j))).left := by
  intro e₀ fOf n₁ n₂
  classical
  let E := cmCompositum F d
  let ℳ := carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b
  let N₁ := pkg.r ^ 2 * pkg.N₀
  let _ := pkg.hfinJ; let _ := pkg.hfinI; let _ := pkg.hModI
  let _ : Fintype (carayolLevelQuot 𝒪 d pkg.P_pel.α Q pkg.b N₁ pkg.r pkg.i_cut) := Fintype.ofFinite _
  have hκ_rw (n : carayolSimilAdelic D d × UpperHalfPlane) : pkg.hκ.mp (pkg.hκ.symm.mp n) = n := by
    simp only [eq_mp_eq_cast, cast_cast, cast_eq]
  have hfx_rel (γ : carayolSimilRatPos D d) (k : carayolSimilAdelic D d)
      (hg : carayolSimilDiagEmb γ * g₁ * k = g₂) (y : carayolAlg D E) :
      carayolDiagEmbE D E (y * (γ.1⁻¹ : _).val) * (fOf g₂).x.val =
        (carayolDiagEmbE D E y * (fOf g₁).x.val) * k.val.val := by
    have hfx₂ : (fOf g₂).x.val = carayolDiagEmbE D E γ.1.val * (fOf g₁).x.val * k.val.val := by
      change (1 * g₂.val).val = _; rw [← hg]; simp [fOf, carayolSignedFrameMulSimil, carayolSignedFrameOne, mul_assoc]; rfl
    rw [map_mul, hfx₂]; simp only [mul_assoc]
    rw [← mul_assoc (carayolDiagEmbE D E (γ.1⁻¹ : _).val), ← map_mul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, map_one, one_mul]
  constructor
  · rintro ⟨γ, k, hz, hg⟩
    obtain ⟨hη, he_eq⟩ := carayol_base_e_eq_of_simil pkg (k := ⟨k.1, k.2.1⟩) hz hg
    refine ⟨hη, fun j ↦ ?_⟩
    rw [he_eq]
    have hΦ_map : carayolSimilTorusIso hindef hindef.1 d g₁ g₂ γ z₁
        (carayolBetaPeriodMap (fOf g₁) n₁.2 (y_extra g₁ j)) =
        carayolBetaPeriodMap (fOf g₂) n₂.2 (y_extra g₁ j * (γ.1⁻¹ : _).val) := by
      have := carayolSimilTorusIso_betaPeriodMap hindef hindef.1 d g₁ g₂ γ z₁ (y_extra g₁ j)
      rwa [hz] at this
    rw [hΦ_map]
    have hdiff_ad : carayolDiagEmbE D E (y_extra g₁ j * (γ.1⁻¹ : _).val - y_extra g₂ j) * (fOf g₂).x.val ∈ ℳ := by
      rw [map_sub, sub_mul, hfx_rel γ k.1 hg]
      have hEq : (carayolDiagEmbE D E (y_extra g₁ j) * (fOf g₁).x.val) * k.1.val.val -
          carayolDiagEmbE D E (y_extra g₂ j) * (fOf g₂).x.val =
          (carayolDiagEmbE D E (y_extra g₁ j) * (fOf g₁).x.val - a j) * k.1.val.val +
          (a j * k.1.val.val - a j) -
          (carayolDiagEmbE D E (y_extra g₂ j) * (fOf g₂).x.val - a j) := by
        rw [sub_mul]; abel
      rw [hEq]
      exact ℳ.sub_mem (ℳ.add_mem (k.2.1.2.1 _ (hy_extra g₁ j)).1 (k.2.2 j)) (hy_extra g₂ j)
    have hdiff_L : carayolBetaPeriodMap (fOf g₂) n₂.2 (y_extra g₁ j * (γ.1⁻¹ : _).val) -
        carayolBetaPeriodMap (fOf g₂) n₂.2 (y_extra g₂ j) ∈
        carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b (fOf g₂) n₂.2 := by
      have hsub : carayolBetaPeriodMap (fOf g₂) n₂.2 (y_extra g₁ j * (γ.1⁻¹ : _).val) -
          carayolBetaPeriodMap (fOf g₂) n₂.2 (y_extra g₂ j) =
          carayolBetaPeriodMap (fOf g₂) n₂.2 (y_extra g₁ j * (γ.1⁻¹ : _).val - y_extra g₂ j) :=
        ((carayolBetaPeriodLin' hindef d (fOf g₂) n₂.2).map_sub _ _).symm
      rw [hsub]
      exact Submodule.subset_span ⟨_, hdiff_ad, rfl⟩
    have he0 : pkg.e (pkg.hκ.symm.mp n₂) (carayolBetaPeriodMap (fOf g₂) n₂.2 (y_extra g₁ j * (γ.1⁻¹ : _).val) -
        carayolBetaPeriodMap (fOf g₂) n₂.2 (y_extra g₂ j)) = 0 := by
      rw [pkg.he_ker, hκ_rw n₂]; exact hdiff_L
    rw [map_sub, sub_eq_zero] at he0
    exact congrArg CommaMorphism.left he0
  · rintro ⟨hη, he_j⟩
    have hL_full (n : carayolSimilAdelic D d × UpperHalfPlane) : New.IsFullRankLattice
        (carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b (fOf n.1) n.2) :=
      carayolBetaPeriodLattice_isFullRank hindef 𝒪 d pkg.P_pel.α Q pkg.b (fOf n.1) n.2
    have hN₁_pos : 0 < N₁ := Nat.mul_pos (pow_pos (by have := pkg.hr3; omega) 2) pkg.hN₀_pos
    have hq_eq : (Quotient.mk _ (z₁, g₁) : CarayolSimilCurve D τ₀ hindef.1 d
        (carayolLevelStab 𝒪 d pkg.P_pel.α Q pkg.b N₁ (pkg.r ^ pkg.i_cut))) = Quotient.mk _ (z₂, g₂) := by
      apply carayolSimilCurveComplexMap_injective hindef hindef.1 d 𝒪 pkg.P_pel Q pkg.b N₁ pkg.r pkg.i_cut
        hN₁_pos (by have := pkg.hr3; omega) pkg.compat.hN₁ pkg.hP_emb
        (fun n ↦ pkg.h_over (pkg.hκ.symm.mp n)) pkg.X rfl rfl hL_full pkg.hB pkg.hFcm
        pkg.hact pkg.hodd pkg.eT pkg.hΛ pkg.hθ₀
        (fun n u ↦ by have h := pkg.he_ker (pkg.hκ.symm.mp n) u; rwa [hκ_rw n] at h)
        (fun n U f hf hL ↦ by
          have h0 := (pkg.h_hol n.1 n.2).2 0 hf (by simpa [n.2.im_pos, Prod.mk.eta] using hL)
          have hmap : ContinuousAt (fun w : carayolTangentSpace F ↦ ((n.2 : ℂ), w)) 0 :=
            continuousAt_const.prodMk continuousAt_id
          refine ⟨(hmap.eventually h0.1).mono fun w hw ↦ by
              simpa [n.2.im_pos, Prod.mk.eta] using hw, ?_⟩
          have ha := h0.2.comp (f := fun w : carayolTangentSpace F ↦ ((n.2 : ℂ), w))
            (analyticAt_const.prod analyticAt_id)
          simpa [Function.comp_def, n.2.im_pos, Prod.mk.eta] using ha)
        (fun n c u ↦ by have h := pkg.he_smul (pkg.hκ.symm.mp n) c u; rw [hκ_rw n, ← pkg.hFcm] at h; exact h)
        (fun n q u ↦ by have h := pkg.he_quat (pkg.hκ.symm.mp n) q u; rwa [hκ_rw n] at h)
        (fun n u ↦ by have h := pkg.he_coords (pkg.hκ.symm.mp n) u; rwa [hκ_rw n] at h)
        pkg.compat.hpt_eq pkg.compat.hy_g_adelic pkg.compat.heT_lift pkg.hcoords pkg.hσ
      exact hη
    obtain ⟨γ, k, hz, hg⟩ := Quotient.exact hq_eq
    obtain ⟨-, he_eq⟩ := carayol_base_e_eq_of_simil pkg hz hg
    refine ⟨γ, ⟨k.1, k.2, fun j ↦ ?_⟩, hz, hg⟩
    have hΦ_map : carayolSimilTorusIso hindef hindef.1 d g₁ g₂ γ z₁
        (carayolBetaPeriodMap (fOf g₁) n₁.2 (y_extra g₁ j)) =
        carayolBetaPeriodMap (fOf g₂) n₂.2 (y_extra g₁ j * (γ.1⁻¹ : _).val) := by
      have := carayolSimilTorusIso_betaPeriodMap hindef hindef.1 d g₁ g₂ γ z₁ (y_extra g₁ j)
      rwa [hz] at this
    have he_same_left : (pkg.e (pkg.hκ.symm.mp n₂)
        (carayolBetaPeriodMap (fOf g₂) n₂.2 (y_extra g₁ j * (γ.1⁻¹ : _).val))).left =
        (pkg.e (pkg.hκ.symm.mp n₂) (carayolBetaPeriodMap (fOf g₂) n₂.2 (y_extra g₂ j))).left := by
      rw [← hΦ_map, ← he_eq]; exact he_j j
    have he_same : pkg.e (pkg.hκ.symm.mp n₂) (carayolBetaPeriodMap (fOf g₂) n₂.2 (y_extra g₁ j * (γ.1⁻¹ : _).val)) =
        pkg.e (pkg.hκ.symm.mp n₂) (carayolBetaPeriodMap (fOf g₂) n₂.2 (y_extra g₂ j)) :=
      Over.OverMorphism.ext he_same_left
    have hsub_L : carayolBetaPeriodMap (fOf g₂) n₂.2 (y_extra g₁ j * (γ.1⁻¹ : _).val - y_extra g₂ j) ∈
        carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b (fOf g₂) n₂.2 := by
      have h0 : pkg.e (pkg.hκ.symm.mp n₂) (carayolBetaPeriodMap (fOf g₂) n₂.2 (y_extra g₁ j * (γ.1⁻¹ : _).val) -
          carayolBetaPeriodMap (fOf g₂) n₂.2 (y_extra g₂ j)) = 0 := by rw [map_sub, sub_eq_zero]; exact he_same
      rw [pkg.he_ker, hκ_rw n₂] at h0
      have hsub : carayolBetaPeriodMap (fOf g₂) n₂.2 (y_extra g₁ j * (γ.1⁻¹ : _).val - y_extra g₂ j) =
          carayolBetaPeriodMap (fOf g₂) n₂.2 (y_extra g₁ j * (γ.1⁻¹ : _).val) -
            carayolBetaPeriodMap (fOf g₂) n₂.2 (y_extra g₂ j) :=
        (carayolBetaPeriodLin' hindef d (fOf g₂) n₂.2).map_sub _ _
      rwa [hsub]
    have hsub_frame : y_extra g₁ j * (γ.1⁻¹ : _).val - y_extra g₂ j ∈
        carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b (fOf g₂).x := by
      have hm : Submodule.span ℤ (carayolBetaPeriodMap (fOf g₂) n₂.2 ''
          (carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b (fOf g₂).x : Set _)) =
          Submodule.map ((carayolBetaPeriodLin' hindef d (fOf g₂) n₂.2).restrictScalars ℤ)
            (carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b (fOf g₂).x) :=
        le_antisymm (Submodule.span_le.mpr fun _ ⟨x, hx, h⟩ ↦ ⟨x, hx, h⟩)
          (Submodule.map_le_iff_le_comap.mpr fun x hx ↦ Submodule.subset_span ⟨x, hx, rfl⟩)
      rw [carayolBetaPeriodLattice, hm, Submodule.mem_map] at hsub_L
      obtain ⟨y', hy', hy'_eq⟩ := hsub_L
      exact carayolBetaPeriodMap_injective hindef d (fOf g₂) n₂.2 hy'_eq ▸ hy'
    have hsub_ad : carayolDiagEmbE D E (y_extra g₁ j * (γ.1⁻¹ : _).val - y_extra g₂ j) * (fOf g₂).x.val ∈ ℳ := hsub_frame
    rw [map_sub, sub_mul, hfx_rel γ k.1 hg] at hsub_ad
    have hEq : a j * k.1.val.val - a j =
        ((carayolDiagEmbE D E (y_extra g₁ j) * (fOf g₁).x.val) * k.1.val.val -
          carayolDiagEmbE D E (y_extra g₂ j) * (fOf g₂).x.val) -
        (carayolDiagEmbE D E (y_extra g₁ j) * (fOf g₁).x.val - a j) * k.1.val.val +
        (carayolDiagEmbE D E (y_extra g₂ j) * (fOf g₂).x.val - a j) := by
      rw [sub_mul]; abel
    rw [hEq]
    exact ℳ.add_mem (ℳ.sub_mem hsub_ad (k.2.2.1 _ (hy_extra g₁ j)).1) (hy_extra g₂ j)

lemma carayolBetaPeriodMap_zero {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (f : CarayolSignedFrame d e₀) (z : UpperHalfPlane) :
    carayolBetaPeriodMap f z 0 = 0 := by
  have htw := carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z
  have h0 : (fun τ' ↦ carayolRealEmb F d e₀ 0 τ' * (carayolBetaRightMat f τ').val) = 0 := by
    funext τ'; by_cases hτ : τ' = τ₀
    · subst hτ; simp [carayolRealEmb, splitQuatToMat]
    · simp only [carayolRealEmb, hτ, ↓reduceIte, Pi.zero_apply]
      have : ramQuatToMat F (D := D) d τ' 0 = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ramQuatToMat]
      rw [this, zero_mul]
  have hmap0 : carayolTangentMap τ₀ (fun _ ↦ -1) z 0 = 0 := by
    have := htw.2.2.2.1 0 0; simpa using this
  ext τ i j; change carayolTangentMap τ₀ (fun _ ↦ -1) z _ τ i j = 0
  rw [h0, hmap0]; rfl

lemma carayolBetaPeriodMap_add {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (f : CarayolSignedFrame d e₀) (z : UpperHalfPlane)
    (a b : carayolAlg D (cmCompositum F d)) :
    carayolBetaPeriodMap f z (a + b) = carayolBetaPeriodMap f z a + carayolBetaPeriodMap f z b := by
  have htw := carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z
  have hadd : (fun τ' ↦ carayolRealEmb F d e₀ (a + b) τ' * (carayolBetaRightMat f τ').val) =
      (fun τ' ↦ carayolRealEmb F d e₀ a τ' * (carayolBetaRightMat f τ').val) +
      (fun τ' ↦ carayolRealEmb F d e₀ b τ' * (carayolBetaRightMat f τ').val) := by
    funext τ'; by_cases hτ : τ' = τ₀
    · subst hτ; simp [carayolRealEmb, (splitQuatToMat_hom_and_trace d e₀).2.1, add_mul]
    · simp only [carayolRealEmb, hτ, ↓reduceIte, Pi.add_apply, ← add_mul]
      congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [ramQuatToMat] <;> ring
  ext τ i j; change carayolTangentMap τ₀ (fun _ ↦ -1) z _ τ i j = _
  rw [hadd, htw.2.2.1]; rfl

lemma carayolBetaPeriodMap_cm_smul {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (f : CarayolSignedFrame d e₀) (z : UpperHalfPlane)
    (c : 𝓞 (cmCompositum F d)) (a : carayolAlg D (cmCompositum F d)) :
    carayolCMActionFun τ₀ (fun _ ↦ -1) d z c (carayolBetaPeriodMap f z a) =
      carayolBetaPeriodMap f z ((c : cmCompositum F d) • a) := by
  have hcm (τ' : InfinitePlace F) :
      carayolRealEmb F d e₀ ((c : cmCompositum F d) • a) τ' =
        cmEmbAt F d τ' (c : cmCompositum F d) • carayolRealEmb F d e₀ a τ' := by
    let cE : cmCompositum F d := c
    change carayolRealEmb F d e₀ (cE • a) τ' = cmEmbAt F d τ' cE • carayolRealEmb F d e₀ a τ'
    by_cases hτ : τ' = τ₀
    · subst hτ; ext i j
      simp [carayolRealEmb, splitQuatToMat, smul_eq_mul]; ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [carayolRealEmb, hτ, ramQuatToMat, smul_eq_mul] <;> ring
  ext τ' i' j'
  have htw := carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z
  rw [carayolCMActionFun,
    show (fun τ'' ↦ Matrix.of (carayolBetaPeriodMap f z a τ'')) =
      carayolTangentMap τ₀ (fun _ ↦ -1) z
        (fun τ'' ↦ carayolRealEmb F d e₀ a τ'' * (carayolBetaRightMat f τ'').val) from rfl,
    htw.1]
  congr 2; funext τ''; rw [hcm τ'', smul_mul_assoc]

lemma carayolBetaPeriodMap_quat_mul {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (f : CarayolSignedFrame d e₀) (z : UpperHalfPlane)
    (q a : carayolAlg D (cmCompositum F d)) :
    carayolQuatActionFun d e₀ z q (carayolBetaPeriodMap f z a) =
      carayolBetaPeriodMap f z (q * a) := by
  have htw := carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z
  ext τ' i' j'
  rw [carayolQuatActionFun,
    show (fun τ'' ↦ Matrix.of (carayolBetaPeriodMap f z a τ'')) =
      carayolTangentMap τ₀ (fun _ ↦ -1) z
        (fun τ'' ↦ carayolRealEmb F d e₀ a τ'' * (carayolBetaRightMat f τ'').val) from rfl,
    htw.1]
  congr 2; funext τ''
  rw [← mul_assoc, ← carayolRealEmb_mul hindef d q a τ'']

end Lib.HilbertGalois.Carayol
