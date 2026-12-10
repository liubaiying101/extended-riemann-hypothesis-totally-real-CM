module

public import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift
public import Lib.HilbertGalois.Carayol.CarayolSimilLevelStab
public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
import Lib.HilbertGalois.Carayol.CarayolFiniteDenseAux2
import Lib.HilbertGalois.Carayol.CarayolFiniteDenseAux3
import Lib.HilbertGalois.Carayol.CarayolSimilCurveAux
import Lib.HilbertGalois.Carayol.CarayolSimilCurveConverse
import Lib.HilbertGalois.Carayol.CarayolSimilCurveRigidity
import Lib.HilbertGalois.Carayol.CarayolSimilCurveRigidityAux
import Mathlib.Tactic.Lemma

/-!
# Exact Complex Uniformization Map & Orbit Characterization on `CarayolSimilCurve`

Proves:
1. `carayol_similCurveSetoid_iff_torus_iso`: `(z₁, g₁) ∼ (z₂, g₂)` in `CarayolSimilCurve` modulo
   `K' = carayolLevelStab 𝒪 d P.α Q b N₁ m` if and only if there is a `B`-linear `ℂ`-isomorphism
   between their complex tori preserving the Riemann form and `(ℳ_lev / ℳ)` level structure.
2. `carayol_complexPts_simil_invariant` & `carayolSimilCurveComplexMap`: the complex point map
   `(z, g) ↦ η (g, carayolCanonZ hindef d g z)` descends cleanly to `CarayolSimilCurve`.
3. `carayolSimilCurveComplexMap_injective`: injectivity of `carayolSimilCurveComplexMap` onto
   `Spec ℂ ⟶ M.left`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section OrbitChar

/-- **Exact Orbit Characterization (`K3`)**: `(z₁, g₁) ∼ (z₂, g₂)` in `CarayolSimilCurve` modulo
`carayolLevelStab 𝒪 d P.α Q b N₁ m` if and only if there exists a `B`-linear `ℂ`-isomorphism of
complex tori `carayolTangentSpace F / Λ(g₁, w₁) ≃ carayolTangentSpace F / Λ(g₂, w₂)` (with
`wᵢ = carayolCanonZ hindef d gᵢ zᵢ`) preserving the Riemann form and `(ℳ_lev / ℳ)` level datum. -/
theorem carayol_similCurveSetoid_iff_torus_iso
    {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (d : ℕ) [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (𝒪 : D.QuatOrder)
    (P : CarayolPELDatum F D τ₀ (cmCompositum F d)) (Q : Finset ℕ) (b : ℕ → ℤ)
    (N₁ m : ℕ) (hN₁_pos : 0 < N₁) (hm_pos : 0 < m)
    (hN₁ : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b,
      ∀ v ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b, carayolAdelicPairing P.α u (N₁ • v) = 1)
    (z₁ z₂ : UpperHalfPlane) (g₁ g₂ : carayolSimilAdelic D d) :
    let e₀ := Classical.choice hsplit
    let f₁ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₁
    let f₂ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₂
    let w₁ := carayolCanonZ hindef d (e₀ := e₀) g₁ z₁
    let w₂ := carayolCanonZ hindef d (e₀ := e₀) g₂ z₂
    carayolSimilCurveSetoid D τ₀ hsplit d (carayolLevelStab 𝒪 d P.α Q b N₁ m) (z₁, g₁) (z₂, g₂) ↔
      ∃ (Φ : carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F),
        (∀ u, u ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f₁ w₁ ↔
          Φ u ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f₂ w₂) ∧
        (∀ q u, Φ (carayolQuatActionFun d e₀ w₁ q u) =
          carayolQuatActionFun d e₀ w₂ q (Φ u)) ∧
        (∀ u v, (carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ w₂ (Φ u) (Φ v) -
            carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ w₂ (Φ v) (Φ u)).im =
          (carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ w₁ u v -
            carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ w₁ v u).im) ∧
        (∀ a ∈ carayolBaseDualLat 𝒪 d P.α Q b (m * N₁),
          ∀ y₁ y₂ : carayolAlg D (cmCompositum F d),
            carayolDiagEmbE D (cmCompositum F d) y₁ * f₁.x.val -
              carayolDiagEmbE D (cmCompositum F d) a ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b →
            carayolDiagEmbE D (cmCompositum F d) y₂ * f₂.x.val -
              carayolDiagEmbE D (cmCompositum F d) a ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b →
            Φ (carayolBetaPeriodMap f₁ w₁ y₁) - carayolBetaPeriodMap f₂ w₂ y₂ ∈
              carayolBetaPeriodLattice 𝒪 d P.α Q b f₂ w₂) := by
  intro e₀ f₁ f₂ w₁ w₂
  refine ⟨fun hsim ↦ ?_,
    carayol_torus_iso_implies_similCurveSetoid hindef hsplit d 𝒪 P Q b N₁ m hN₁_pos hm_pos hN₁ z₁ z₂ g₁ g₂⟩
  obtain ⟨Φ, hL, hQ, hH, hLev⟩ := carayolFrameShift_simil_conj hindef hsplit d P z₁ z₂ g₁ g₂ hsim
  exact ⟨Φ, hL, hQ, fun u v ↦ by rw [hH u v, hH v u], hLev⟩

end OrbitChar

section Helpers

private lemma carayol_card_nsmul_mem_dual {V : Type} [New.FinComplexSpace V]
    {L : Submodule ℤ V} {B : New.ThetaTori.LatticeForm L} [Fintype (CarayolDualTorsion B)] {u : V} (hu : u ∈ B.dualLattice) :
    Nat.card (CarayolDualTorsion B) • u ∈ L := by
  have h0 : (Nat.card (CarayolDualTorsion B) • QuotientAddGroup.mk ⟨u, hu⟩ : CarayolDualTorsion B) = 0 := by
    rw [Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero
  rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0

omit [IsTotallyReal F] in
private lemma carayol_lagrangian_beta_stable {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {L : Submodule ℤ (carayolTangentSpace F)} [New.IsFullRankLattice L]
    {B : New.ThetaTori.LatticeForm L} {Fcm : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hact : New.ThetaTori.IsHermitianAction L B Fcm (carayolHalfInt F d))
    [Fintype (CarayolDualTorsion B)]
    {Lg : AddSubgroup (CarayolDualTorsion B)}
    (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Lg ↔ ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Lg → B.riemannPhase x y = 1) :
    ∀ l ∈ lagrangianLattice B Lg, Fcm (carayolRescaledBeta B (carayolHalfInt F d)) l ∈ lagrangianLattice B Lg := by
  intro l hl; obtain ⟨h_le, -, h_self⟩ := lagrangianLattice_isFullRank_and_selfDual hact hΛ
  have h_eq : Fcm (carayolRescaledBeta B (carayolHalfInt F d)) l =
      Fcm (carayolHalfInt F d) (Nat.card (CarayolDualTorsion B) • l) -
        (Nat.card (CarayolDualTorsion B) / 2) • l := by
    rw [carayolRescaledBeta, map_sub, map_nsmul, map_natCast]
    simp only [sub_apply, smul_apply]
    rw [map_nsmul]
    congr 1
  rw [h_eq]
  exact Submodule.sub_mem _ (h_le (hact.map_mem _ _ (carayol_card_nsmul_mem_dual fun m hm ↦ (h_self.ge hl) m (h_le hm)))) (nsmul_mem hl _)

end Helpers

section DescentAndInjectivity

/-- Orbit invariance of the complex point map `η (g, carayolCanonZ hindef d g z)` under
`carayolSimilCurveSetoid D τ₀ hsplit d (carayolLevelStab 𝒪 d P_pel.α Q b N₁ (r ^ i_cut))`. -/
theorem carayol_complexPts_simil_invariant
    {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (d : ℕ) [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (𝒪 : D.QuatOrder)
    (P_pel : CarayolPELDatum F D τ₀ (cmCompositum F d)) (Q : Finset ℕ) (b : ℕ → ℤ)
    (N₁ r i_cut : ℕ) {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    {M : Over (Spec (CommRingCat.of R))} {emb : CommRingCat.of R ⟶ CommRingCat.of ℂ}
    [Finite (carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁)]
    [Fintype (carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut)]
    {P_lb : carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut →
      New.LineBundle M.left (carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁)}
    (hP_emb : (New.LineBundle.pi P_lb).IsProjEmbedding M.hom)
    {η : (carayolSimilAdelic D d × UpperHalfPlane) → (Spec (CommRingCat.of ℂ) ⟶ M.left)}
    (hη_over : ∀ n, η n ≫ M.hom = Spec.map emb)
    {fOf : carayolSimilAdelic D d → CarayolSignedFrame d (Classical.choice hsplit)}
    {LOf : (carayolSimilAdelic D d × UpperHalfPlane) → Submodule ℤ (carayolTangentSpace F)}
    (hfOf : fOf = fun g ↦ carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hsplit)) g := by rfl)
    (hLOf : LOf = fun p ↦ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf p.1) p.2 := by rfl)
    (hL_full : ∀ n, New.IsFullRankLattice (LOf n))
    {B_f : ∀ n, New.ThetaTori.LatticeForm (LOf n)}
    {Fcm : (carayolSimilAdelic D d × UpperHalfPlane) → 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hB : ∀ n u v, B_f n u v = carayolHermitianPair d (Classical.choice hsplit) P_pel.α.val (fun _ ↦ -1) N₁ n.2 u v)
    (hFcm : ∀ n c u, Fcm n c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d n.2 c u)
    (hact : ∀ n, New.ThetaTori.IsHermitianAction (LOf n) (B_f n) (Fcm n) (carayolHalfInt F d))
    (hodd : ∀ n, Odd (Nat.card (CarayolDualTorsion (B_f n))))
    (eT : ∀ n, CarayolDualTorsion (B_f n) ≃+ carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁)
    {Lg : AddSubgroup (carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁)}
    (hΛ : ∀ n (x : (B_f n).dualLattice), QuotientAddGroup.mk x ∈ Lg.comap (eT n).toAddMonoidHom ↔
      ∀ y : (B_f n).dualLattice, QuotientAddGroup.mk y ∈ Lg.comap (eT n).toAddMonoidHom → (B_f n).riemannPhase x y = 1)
    {θ₀ : (carayolSimilAdelic D d × UpperHalfPlane) → carayolTangentSpace F → ℂ}
    (hθ₀ : ∀ n, θ₀ n ∈ (B_f n).thetaSpace (L := lagrangianLattice (B_f n) (Lg.comap (eT n).toAddMonoidHom))
      (carayolRescaledAction (hact n) (hodd n)).multiplier ∧ θ₀ n ≠ 0)
    {pt : (carayolSimilAdelic D d × UpperHalfPlane) → carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut → carayolTangentSpace F}
    {y_g : carayolSimilAdelic D d → carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut → carayolAlg D (cmCompositum F d)}
    (hpt_eq : ∀ n a, pt n a = carayolBetaPeriodMap (fOf n.1) n.2 (y_g n.1 a))
    (hy_g_adelic : ∀ g a, carayolDiagEmbE D _ (y_g g a) * (fOf g).x.val -
      carayolDiagEmbE D _ a.out.1 ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b)
    (heT_lift : ∀ n (x : (B_f n).dualLattice), ∃ y, carayolBetaPeriodMap (fOf n.1) n.2 y = x.1 ∧
      carayolDiagEmbE D _ y * (fOf n.1).x.val -
        carayolDiagEmbE D _ (eT n (QuotientAddGroup.mk x)).out.1 ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b)
    (hcoords : ∀ n (a : carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut), (P_lb a).IsHomogeneousCoords (η n)
      (fun t ↦ carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) (pt n a)))
    {z₁ z₂ : UpperHalfPlane} {g₁ g₂ : carayolSimilAdelic D d}
    (hsim : carayolSimilCurveSetoid D τ₀ hsplit d (carayolLevelStab 𝒪 d P_pel.α Q b N₁ (r ^ i_cut)) (z₁, g₁) (z₂, g₂)) :
    η (g₁, carayolCanonZ hindef d (e₀ := Classical.choice hsplit) g₁ z₁) =
      η (g₂, carayolCanonZ hindef d (e₀ := Classical.choice hsplit) g₂ z₂) := by
  classical
  have hL_full' (n : carayolSimilAdelic D d × UpperHalfPlane) : New.IsFullRankLattice
      (carayolBetaPeriodLattice 𝒪 d P_pel.α Q b
        (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hsplit)) n.1) n.2) := by
    simpa [hfOf, hLOf] using hL_full n
  subst hLOf; subst hfOf
  let e₀ := Classical.choice hsplit
  let fOf := fun g : carayolSimilAdelic D d ↦ carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g
  let LOf := fun p : carayolSimilAdelic D d × UpperHalfPlane ↦ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf p.1) p.2
  let E := cmCompositum F d
  let J := carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁
  let I := carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut
  let n₁ := (g₁, carayolCanonZ hindef d (e₀ := e₀) g₁ z₁)
  let n₂ := (g₂, carayolCanonZ hindef d (e₀ := e₀) g₂ z₂)
  obtain ⟨Φ, hΦ_L, hΦ_quat, hΦ_H, hΦ_lev⟩ := carayolFrameShift_simil_conj hindef hsplit d P_pel z₁ z₂ g₁ g₂ hsim
  have hΦ_cm (c : 𝓞 E) (u : carayolTangentSpace F) : Φ (Fcm n₁ c u) = Fcm n₂ c (Φ u) := by
    rw [hFcm n₁ c u, hFcm n₂ c (Φ u), ← carayolQuatActionFun_cmScalar d e₀ n₁.2 c u,
      ← carayolQuatActionFun_cmScalar d e₀ n₂.2 c (Φ u)]; exact hΦ_quat _ u
  let _ : Fintype J := Fintype.ofFinite J
  have heT_eq (u) (hu₁ : u ∈ (B_f n₁).dualLattice) (hu₂ : Φ u ∈ (B_f n₂).dualLattice) :
      eT n₂ (QuotientAddGroup.mk ⟨Φ u, hu₂⟩) = eT n₁ (QuotientAddGroup.mk ⟨u, hu₁⟩) := by
    let t₁ := eT n₁ (QuotientAddGroup.mk ⟨u, hu₁⟩)
    obtain ⟨y₁, hy₁_per, hy₁_ad⟩ := heT_lift n₁ ⟨u, hu₁⟩
    let x₂ : (B_f n₂).dualLattice := ((eT n₂).symm t₁).out
    obtain ⟨y₂, hy₂_per, hy₂_ad⟩ := heT_lift n₂ x₂
    have ht₁_dual : t₁.out.1 ∈ carayolBaseDualLat 𝒪 d P_pel.α Q b (r ^ i_cut * N₁) := fun a ha ↦ by
      obtain ⟨m', hm'⟩ := t₁.out.2 a ha; exact ⟨((r ^ i_cut : ℕ) : ℤ) * m', by rw [Nat.cast_mul, mul_assoc, hm']; push_cast; ring⟩
    have hy₂_ad' : carayolDiagEmbE D E y₂ * (fOf g₂).x.val - carayolDiagEmbE D E t₁.out.1 ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b := by
      simpa [x₂, QuotientAddGroup.out_eq', (eT n₂).apply_symm_apply] using hy₂_ad
    have h_lev := hΦ_lev t₁.out.1 ht₁_dual y₁ y₂ hy₁_ad hy₂_ad'
    rw [hy₁_per, hy₂_per] at h_lev
    have hq_eq : (QuotientAddGroup.mk ⟨Φ u, hu₂⟩ : CarayolDualTorsion (B_f n₂)) = QuotientAddGroup.mk x₂ := by
      refine QuotientAddGroup.eq.mpr ?_
      change -(Φ u) + x₂.1 ∈ LOf n₂
      rw [neg_add_eq_sub, ← neg_sub]; exact (LOf n₂).neg_mem h_lev
    rw [hq_eq, show QuotientAddGroup.mk x₂ = (eT n₂).symm t₁ from QuotientAddGroup.out_eq' _]
    exact (eT n₂).apply_symm_apply t₁
  have hpt_diff (a : I) : Φ (pt n₁ a) - pt n₂ a ∈ LOf n₂ := by
    rw [hpt_eq n₁ a, hpt_eq n₂ a]
    exact hΦ_lev a.out.1 (by rw [carayolBaseDualLat_r_pow_eq]; exact a.out.2) (y_g g₁ a) (y_g g₂ a) (hy_g_adelic g₁ a) (hy_g_adelic g₂ a)
  have _ := hL_full' n₁; have _ := hL_full' n₂
  let _ : Fintype (CarayolDualTorsion (B_f n₁)) := Fintype.ofEquiv _ (eT n₁).symm.toEquiv
  let _ : Fintype (CarayolDualTorsion (B_f n₂)) := Fintype.ofEquiv _ (eT n₂).symm.toEquiv
  exact carayol_eta_eq_of_simil hP_emb ((hη_over n₁).trans (hη_over n₂).symm) Φ (hact n₁) (hact n₂)
    (hodd n₁) (hodd n₂) ((Nat.card_congr (eT n₁).toEquiv).trans (Nat.card_congr (eT n₂).toEquiv).symm)
    (eT n₁) (eT n₂) (hΛ n₁) (hΛ n₂) (carayol_lagrangian_beta_stable (hact n₁) (hΛ n₁))
    (carayol_lagrangian_beta_stable (hact n₂) (hΛ n₂)) hΦ_L
    (fun u v ↦ by rw [hB, hB, hΦ_H u v]) hΦ_cm heT_eq (hθ₀ n₁).1 (hθ₀ n₁).2 (hθ₀ n₂).1 (hθ₀ n₂).2 hpt_diff (hcoords n₁) (hcoords n₂)

/-- Concrete complex point map `CarayolSimilCurve D τ₀ hsplit d (carayolLevelStab ...) → (Spec ℂ ⟶ M.left)`
descending from `(z, g) ↦ η (g, carayolCanonZ hindef d g z)`. -/
def carayolSimilCurveComplexMap
    {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (d : ℕ) [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (𝒪 : D.QuatOrder)
    (P_pel : CarayolPELDatum F D τ₀ (cmCompositum F d)) (Q : Finset ℕ) (b : ℕ → ℤ)
    (N₁ r i_cut : ℕ) {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    {M : Over (Spec (CommRingCat.of R))} {emb : CommRingCat.of R ⟶ CommRingCat.of ℂ}
    [Finite (carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁)]
    [Fintype (carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut)]
    {P_lb : carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut →
      New.LineBundle M.left (carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁)}
    (hP_emb : (New.LineBundle.pi P_lb).IsProjEmbedding M.hom)
    {η : (carayolSimilAdelic D d × UpperHalfPlane) → (Spec (CommRingCat.of ℂ) ⟶ M.left)}
    (hη_over : ∀ n, η n ≫ M.hom = Spec.map emb)
    {fOf : carayolSimilAdelic D d → CarayolSignedFrame d (Classical.choice hsplit)}
    {LOf : (carayolSimilAdelic D d × UpperHalfPlane) → Submodule ℤ (carayolTangentSpace F)}
    (hfOf : fOf = fun g ↦ carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hsplit)) g := by rfl)
    (hLOf : LOf = fun p ↦ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf p.1) p.2 := by rfl)
    (hL_full : ∀ n, New.IsFullRankLattice (LOf n))
    {B_f : ∀ n, New.ThetaTori.LatticeForm (LOf n)}
    {Fcm : (carayolSimilAdelic D d × UpperHalfPlane) → 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hB : ∀ n u v, B_f n u v = carayolHermitianPair d (Classical.choice hsplit) P_pel.α.val (fun _ ↦ -1) N₁ n.2 u v)
    (hFcm : ∀ n c u, Fcm n c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d n.2 c u)
    (hact : ∀ n, New.ThetaTori.IsHermitianAction (LOf n) (B_f n) (Fcm n) (carayolHalfInt F d))
    (hodd : ∀ n, Odd (Nat.card (CarayolDualTorsion (B_f n))))
    (eT : ∀ n, CarayolDualTorsion (B_f n) ≃+ carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁)
    {Lg : AddSubgroup (carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁)}
    (hΛ : ∀ n (x : (B_f n).dualLattice), QuotientAddGroup.mk x ∈ Lg.comap (eT n).toAddMonoidHom ↔
      ∀ y : (B_f n).dualLattice, QuotientAddGroup.mk y ∈ Lg.comap (eT n).toAddMonoidHom → (B_f n).riemannPhase x y = 1)
    {θ₀ : (carayolSimilAdelic D d × UpperHalfPlane) → carayolTangentSpace F → ℂ}
    (hθ₀ : ∀ n, θ₀ n ∈ (B_f n).thetaSpace (L := lagrangianLattice (B_f n) (Lg.comap (eT n).toAddMonoidHom))
      (carayolRescaledAction (hact n) (hodd n)).multiplier ∧ θ₀ n ≠ 0)
    {pt : (carayolSimilAdelic D d × UpperHalfPlane) → carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut → carayolTangentSpace F}
    {y_g : carayolSimilAdelic D d → carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut → carayolAlg D (cmCompositum F d)}
    (hpt_eq : ∀ n a, pt n a = carayolBetaPeriodMap (fOf n.1) n.2 (y_g n.1 a))
    (hy_g_adelic : ∀ g a, carayolDiagEmbE D _ (y_g g a) * (fOf g).x.val -
      carayolDiagEmbE D _ a.out.1 ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b)
    (heT_lift : ∀ n (x : (B_f n).dualLattice), ∃ y, carayolBetaPeriodMap (fOf n.1) n.2 y = x.1 ∧
      carayolDiagEmbE D _ y * (fOf n.1).x.val -
        carayolDiagEmbE D _ (eT n (QuotientAddGroup.mk x)).out.1 ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b)
    (hcoords : ∀ n (a : carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut), (P_lb a).IsHomogeneousCoords (η n)
      (fun t ↦ carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) (pt n a))) :
    CarayolSimilCurve D τ₀ hsplit d (carayolLevelStab 𝒪 d P_pel.α Q b N₁ (r ^ i_cut)) →
      (Spec (CommRingCat.of ℂ) ⟶ M.left) :=
  Quotient.lift (fun p ↦ η (p.2, carayolCanonZ hindef d (e₀ := Classical.choice hsplit) p.2 p.1)) fun _ _ hsim ↦
    carayol_complexPts_simil_invariant hindef hsplit d 𝒪 P_pel Q b N₁ r i_cut hP_emb hη_over
      hfOf hLOf hL_full hB hFcm hact hodd eT hΛ hθ₀ hpt_eq hy_g_adelic heT_lift hcoords hsim

/-- **Injectivity (`K3`)**: `carayolSimilCurveComplexMap` is injective on `CarayolSimilCurve`. -/
theorem carayolSimilCurveComplexMap_injective
    {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (d : ℕ) [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (𝒪 : D.QuatOrder)
    (P_pel : CarayolPELDatum F D τ₀ (cmCompositum F d)) (Q : Finset ℕ) (b : ℕ → ℤ)
    (N₁ r i_cut : ℕ) (hN₁_pos : 0 < N₁) (hr_pos : 0 < r)
    (hN₁ : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b,
      ∀ v ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b, carayolAdelicPairing P_pel.α u (N₁ • v) = 1)
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    {M : Over (Spec (CommRingCat.of R))} {emb : CommRingCat.of R ⟶ CommRingCat.of ℂ}
    [Finite (carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁)]
    {Lg : AddSubgroup (carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁)}
    [Fintype (carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut)]
    [Module (𝓞 (cmCompositum F d)) (carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut)]
    {P_lb : carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut →
      New.LineBundle M.left (carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁)}
    (hP_emb : (New.LineBundle.pi P_lb).IsProjEmbedding M.hom)
    {η : (carayolSimilAdelic D d × UpperHalfPlane) → (Spec (CommRingCat.of ℂ) ⟶ M.left)}
    (hη_over : ∀ n, η n ≫ M.hom = Spec.map emb)
    {τ_M : M.left ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    (X : CarayolThetaFamily (F := F) 𝒪 d (carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁) Lg
      (carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut)
      (carayolDualToLevel 𝒪 d P_pel.α Q b N₁ r i_cut) M.left τ_M)
    {fOf : carayolSimilAdelic D d → CarayolSignedFrame d (Classical.choice hsplit)}
    {LOf : (carayolSimilAdelic D d × UpperHalfPlane) → Submodule ℤ (carayolTangentSpace F)}
    (hfOf : fOf = fun g ↦ carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hsplit)) g := by rfl)
    (hLOf : LOf = fun p ↦ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf p.1) p.2 := by rfl)
    (hL_full : ∀ n, New.IsFullRankLattice (LOf n))
    {e : ∀ n, carayolTangentSpace F →+ (Over.mk (η n) ⟶ X.total)}
    {B_f : ∀ n, New.ThetaTori.LatticeForm (LOf n)}
    {Fcm : (carayolSimilAdelic D d × UpperHalfPlane) → 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hB : ∀ n u v, B_f n u v = carayolHermitianPair d (Classical.choice hsplit) P_pel.α.val (fun _ ↦ -1) N₁ n.2 u v)
    (hFcm : ∀ n c u, Fcm n c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d n.2 c u)
    (hact : ∀ n, New.ThetaTori.IsHermitianAction (LOf n) (B_f n) (Fcm n) (carayolHalfInt F d))
    (hodd : ∀ n, Odd (Nat.card (CarayolDualTorsion (B_f n))))
    (eT : ∀ n, CarayolDualTorsion (B_f n) ≃+ carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁)
    (hΛ : ∀ n (x : (B_f n).dualLattice), QuotientAddGroup.mk x ∈ Lg.comap (eT n).toAddMonoidHom ↔
      ∀ y : (B_f n).dualLattice, QuotientAddGroup.mk y ∈ Lg.comap (eT n).toAddMonoidHom → (B_f n).riemannPhase x y = 1)
    {θ₀ : (carayolSimilAdelic D d × UpperHalfPlane) → carayolTangentSpace F → ℂ}
    (hθ₀ : ∀ n, θ₀ n ∈ (B_f n).thetaSpace (L := lagrangianLattice (B_f n) (Lg.comap (eT n).toAddMonoidHom))
      (carayolRescaledAction (hact n) (hodd n)).multiplier ∧ θ₀ n ≠ 0)
    (he_ker : ∀ n u, e n u = 0 ↔ u ∈ LOf n)
    (he_hol : ∀ n, New.HolomorphicAt (fun w ↦ (e n w).left) 0)
    (he_smul : ∀ n c u, c • e n u = e n (Fcm n c u))
    (he_quat : ∀ n (q : 𝒪.carrier) u, e n u ≫ X.quatAct q =
      e n (carayolQuatActionFun d (Classical.choice hsplit) n.2 (quatMap (algebraMap F (cmCompositum F d)) q.val) u))
    (he_coords : ∀ n u, X.lineBundle.IsHomogeneousCoords (e n u).left fun t ↦
      carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) u)
    {pt : (carayolSimilAdelic D d × UpperHalfPlane) → carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut → carayolTangentSpace F}
    {y_g : carayolSimilAdelic D d → carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut → carayolAlg D (cmCompositum F d)}
    (hpt_eq : ∀ n a, pt n a = carayolBetaPeriodMap (fOf n.1) n.2 (y_g n.1 a))
    (hy_g_adelic : ∀ g a, carayolDiagEmbE D _ (y_g g a) * (fOf g).x.val -
      carayolDiagEmbE D _ a.out.1 ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b)
    (heT_lift : ∀ n (x : (B_f n).dualLattice), ∃ y, carayolBetaPeriodMap (fOf n.1) n.2 y = x.1 ∧
      carayolDiagEmbE D _ y * (fOf n.1).x.val -
        carayolDiagEmbE D _ (eT n (QuotientAddGroup.mk x)).out.1 ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b)
    (hcoords : ∀ n (a : carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut), (P_lb a).IsHomogeneousCoords (η n)
      (fun t ↦ carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) (pt n a)))
    (hσ : ∀ a n, toUnit (Over.mk (η n)) ≫ X.levelPoints a = e n (pt n a)) :
    Function.Injective (carayolSimilCurveComplexMap hindef hsplit d 𝒪 P_pel Q b N₁ r i_cut hP_emb hη_over
      hfOf hLOf hL_full hB hFcm hact hodd eT hΛ hθ₀ hpt_eq hy_g_adelic heT_lift hcoords) := by
  intro q₁ q₂ hq
  induction q₁ using Quotient.inductionOn with | h p₁ =>
  induction q₂ using Quotient.inductionOn with | h p₂ =>
  have hL_full' (n : carayolSimilAdelic D d × UpperHalfPlane) : New.IsFullRankLattice
      (carayolBetaPeriodLattice 𝒪 d P_pel.α Q b
        (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hsplit)) n.1) n.2) := by
    simpa [hfOf, hLOf] using hL_full n
  subst hLOf; subst hfOf
  exact Quotient.sound (carayol_torus_iso_implies_similCurveSetoid hindef hsplit d 𝒪 P_pel Q b N₁ (r ^ i_cut)
    hN₁_pos (pow_pos hr_pos i_cut) hN₁ p₁.1 p₂.1 p₁.2 p₂.2
    (carayol_complexPts_torus_iso hindef d 𝒪 P_pel Q b N₁ r i_cut X (Classical.choice hsplit)
      rfl rfl hL_full' hB hFcm hact hodd eT hΛ hθ₀ he_ker he_hol he_smul he_quat he_coords hpt_eq hy_g_adelic hσ hq))

end DescentAndInjectivity

end Lib.HilbertGalois.Carayol
