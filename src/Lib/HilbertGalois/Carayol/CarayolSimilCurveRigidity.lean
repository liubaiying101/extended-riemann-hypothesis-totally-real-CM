module

public import Lib.HilbertGalois.Carayol.CarayolAnalyticTheta
public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.HilbertGalois.Carayol.CarayolSimilCurveRigidityAux
import Lib.HilbertGalois.Carayol.CarayolTangentUniform
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Theta Rigidity & Injectivity Helper for `CarayolSimilCurve`

Proves `carayol_complexPts_torus_iso`: if `η (g₁, w₁) = η (g₂, w₂)` on a `CarayolThetaFamily`,
then there exists a `B`-linear `ℂ`-isomorphism `Φ` of the corresponding complex tori preserving
the Riemann form and `(ℳ_lev / ℳ)` level datum.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section RigidityInjectivity

/-- If `η (g₁, w₁) = η (g₂, w₂)` for a `CarayolThetaFamily` `X` with arbitrary splitting `e₀`,
then there exists a `B`-linear `ℂ`-isomorphism `Φ` of the corresponding complex tori preserving
the Riemann form and `(ℳ_lev / ℳ)` level datum. -/
theorem carayol_complexPts_torus_iso
    {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (d : ℕ) [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (𝒪 : D.QuatOrder)
    (P_pel : CarayolPELDatum F D τ₀ (cmCompositum F d)) (Q : Finset ℕ) (b : ℕ → ℤ)
    (N₁ r i_cut : ℕ)
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    {M : Over (Spec (CommRingCat.of R))}
    [Finite (carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁)]
    {Lg : AddSubgroup (carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁)}
    [Module (𝓞 (cmCompositum F d)) (carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut)]
    {τ_M : M.left ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    (X : CarayolThetaFamily (F := F) 𝒪 d (carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁) Lg
      (carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut)
      (carayolDualToLevel 𝒪 d P_pel.α Q b N₁ r i_cut) M.left τ_M)
    {η : (carayolSimilAdelic D d × UpperHalfPlane) → (Spec (CommRingCat.of ℂ) ⟶ M.left)}
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    {fOf : carayolSimilAdelic D d → CarayolSignedFrame d e₀}
    {LOf : (carayolSimilAdelic D d × UpperHalfPlane) → Submodule ℤ (carayolTangentSpace F)}
    (hfOf : fOf = fun g ↦ carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g := by rfl)
    (hLOf : LOf = fun p ↦ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf p.1) p.2 := by rfl)
    (hL_full : ∀ n, New.IsFullRankLattice (LOf n))
    {e : ∀ n, carayolTangentSpace F →+ (Over.mk (η n) ⟶ X.total)}
    {B_f : ∀ n, New.ThetaTori.LatticeForm (LOf n)}
    {Fcm : (carayolSimilAdelic D d × UpperHalfPlane) → 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hB : ∀ n u v, B_f n u v = carayolHermitianPair d e₀ P_pel.α.val (fun _ ↦ -1) N₁ n.2 u v)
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
      e n (carayolQuatActionFun d e₀ n.2 (quatMap (algebraMap F (cmCompositum F d)) q.val) u))
    (he_coords : ∀ n u, X.lineBundle.IsHomogeneousCoords (e n u).left fun t ↦
      carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) u)
    {pt : (carayolSimilAdelic D d × UpperHalfPlane) → carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut → carayolTangentSpace F}
    {y_g : carayolSimilAdelic D d → carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut → carayolAlg D (cmCompositum F d)}
    (hpt_eq : ∀ n a, pt n a = carayolBetaPeriodMap (fOf n.1) n.2 (y_g n.1 a))
    (hy_g_adelic : ∀ g a, carayolDiagEmbE D _ (y_g g a) * (fOf g).x.val -
      carayolDiagEmbE D _ a.out.1 ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b)
    (hσ : ∀ a n, toUnit (Over.mk (η n)) ≫ X.levelPoints a = e n (pt n a))
    {w₁ w₂ : UpperHalfPlane} {g₁ g₂ : carayolSimilAdelic D d}
    (hη : η (g₁, w₁) = η (g₂, w₂)) :
    ∃ (Φ : carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F),
      (∀ u, u ∈ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b
        (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₁) w₁ ↔
        Φ u ∈ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b
        (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₂) w₂) ∧
      (∀ q u, Φ (carayolQuatActionFun d e₀ w₁ q u) = carayolQuatActionFun d e₀ w₂ q (Φ u)) ∧
      (∀ u v, (carayolHermitianPair d e₀ P_pel.α.val (fun _ ↦ -1) N₁ w₂ (Φ u) (Φ v) -
          carayolHermitianPair d e₀ P_pel.α.val (fun _ ↦ -1) N₁ w₂ (Φ v) (Φ u)).im =
        (carayolHermitianPair d e₀ P_pel.α.val (fun _ ↦ -1) N₁ w₁ u v -
          carayolHermitianPair d e₀ P_pel.α.val (fun _ ↦ -1) N₁ w₁ v u).im) ∧
      (∀ a ∈ carayolBaseDualLat 𝒪 d P_pel.α Q b (r ^ i_cut * N₁),
        ∀ y₁ y₂ : carayolAlg D (cmCompositum F d),
          carayolDiagEmbE D (cmCompositum F d) y₁ *
            (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₁).x.val -
            carayolDiagEmbE D (cmCompositum F d) a ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b →
          carayolDiagEmbE D (cmCompositum F d) y₂ *
            (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₂).x.val -
            carayolDiagEmbE D (cmCompositum F d) a ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b →
          Φ (carayolBetaPeriodMap
            (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₁) w₁ y₁) -
            carayolBetaPeriodMap
            (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₂) w₂ y₂ ∈
            carayolBetaPeriodLattice 𝒪 d P_pel.α Q b
            (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₂) w₂) := by
  classical
  let n₁ : carayolSimilAdelic D d × UpperHalfPlane := (g₁, w₁)
  let n₂ : carayolSimilAdelic D d × UpperHalfPlane := (g₂, w₂)
  let ob₁ : CarayolThetaObject X (Spec (CommRingCat.of ℂ)) := η n₁
  have _ := hL_full n₁; have _ := hL_full n₂
  let iso : Over.mk (η n₁) ≅ Over.mk (η n₂) := Over.isoMk (Iso.refl _) (by dsimp only [n₁, n₂]; simp [hη])
  have hzero_l {U V : Over M.left} (f : U ⟶ V) : f ≫ (0 : V ⟶ X.total) = 0 :=
    add_eq_left.mp (by rw [← New.comp_add, zero_add])
  let e₂' : carayolTangentSpace F →+ (Over.mk (η n₁) ⟶ X.total) :=
    { toFun := fun u ↦ iso.hom ≫ e n₂ u, map_zero' := by simp [hzero_l]
      map_add' := fun u v ↦ by simp [New.comp_add] }
  have he₂'_ker (u : carayolTangentSpace F) : e₂' u = 0 ↔ u ∈ LOf n₂ := by
    refine ⟨fun h ↦ (he_ker n₂ u).mp ?_, fun h ↦ by dsimp [e₂']; rw [(he_ker n₂ u).mpr h, hzero_l]⟩
    have h1 : iso.inv ≫ (iso.hom ≫ e n₂ u) = iso.inv ≫ 0 := congrArg (iso.inv ≫ ·) h
    rw [← Category.assoc, iso.inv_hom_id, Category.id_comp, hzero_l] at h1; exact h1
  have he₂'_hol : New.HolomorphicAt (fun w ↦ (e₂' w).left) 0 := by simpa [e₂', iso] using he_hol n₂
  obtain ⟨u₁, hu₁_exp, hu₁_lat⟩ := carayol_exists_uniformisation X (η n₁) (e n₁) (he_ker n₁) (he_hol n₁)
  obtain ⟨u₂, hu₂_exp, hu₂_lat⟩ := carayol_exists_uniformisation X (η n₁) e₂' he₂'_ker he₂'_hol
  obtain ⟨Φ₁₂, hΦ₁₂⟩ := u₂.universal u₁.expMap (u₁.immersive 0).1
  obtain ⟨Φ₂₁, hΦ₂₁⟩ := u₁.universal u₂.expMap (u₂.immersive 0).1
  have hΦ_invL (v : carayolTangentSpace F) : Φ₂₁ (Φ₁₂ v) = v := by
    have hmem (t : ℂ) : t • (Φ₂₁ (Φ₁₂ v) - v) ∈ LOf n₁ := by
      rw [smul_sub, ← Φ₂₁.map_smul, ← Φ₁₂.map_smul, ← hu₁_lat]
      exact (u₁.eq_zero_iff _).mpr (by rw [u₁.expMap.map_sub, hΦ₂₁, hΦ₁₂, sub_self])
    have hc : (⟨(1 : ℂ) • (Φ₂₁ (Φ₁₂ v) - v), hmem 1⟩ : LOf n₁) = ⟨(0 : ℂ) • (Φ₂₁ (Φ₁₂ v) - v), hmem 0⟩ :=
      TotallyDisconnectedSpace.eq_of_continuous (f := fun t : ℂ ↦ (⟨t • (Φ₂₁ (Φ₁₂ v) - v), hmem t⟩ : LOf n₁))
        ((continuous_id.smul continuous_const).subtype_mk hmem) 1 0
    simpa [sub_eq_zero] using congrArg Subtype.val hc
  have hΦ_invR (w : carayolTangentSpace F) : Φ₁₂ (Φ₂₁ w) = w := by
    have hmem (t : ℂ) : t • (Φ₁₂ (Φ₂₁ w) - w) ∈ LOf n₂ := by
      rw [smul_sub, ← Φ₁₂.map_smul, ← Φ₂₁.map_smul, ← hu₂_lat]
      exact (u₂.eq_zero_iff _).mpr (by rw [u₂.expMap.map_sub, hΦ₁₂, hΦ₂₁, sub_self])
    have hc : (⟨(1 : ℂ) • (Φ₁₂ (Φ₂₁ w) - w), hmem 1⟩ : LOf n₂) = ⟨(0 : ℂ) • (Φ₁₂ (Φ₂₁ w) - w), hmem 0⟩ :=
      TotallyDisconnectedSpace.eq_of_continuous (f := fun t : ℂ ↦ (⟨t • (Φ₁₂ (Φ₂₁ w) - w), hmem t⟩ : LOf n₂))
        ((continuous_id.smul continuous_const).subtype_mk hmem) 1 0
    simpa [sub_eq_zero] using congrArg Subtype.val hc
  let Φ : carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F :=
    { toFun := Φ₁₂, invFun := Φ₂₁, map_add' := Φ₁₂.map_add, map_smul' := Φ₁₂.map_smul,
      left_inv := hΦ_invL, right_inv := hΦ_invR,
      continuous_toFun := Φ₁₂.continuous, continuous_invFun := Φ₂₁.continuous }
  have he_Φ (u : carayolTangentSpace F) : e₂' (Φ u) = e n₁ u := by
    have h := congrArg (ob₁.isGroupBaseChange.pointEquiv (T := 𝟙_ _)) (hΦ₁₂ u)
    have h₁ : (ob₁.isGroupBaseChange.pointEquiv (T := 𝟙_ _)) (u₁.expMap u) = e n₁ u := by
      rw [hu₁_exp]; exact (ob₁.isGroupBaseChange.pointEquiv (T := 𝟙_ _)).apply_symm_apply (e n₁ u)
    have h₂ : (ob₁.isGroupBaseChange.pointEquiv (T := 𝟙_ _)) (u₂.expMap (Φ₁₂ u)) = e₂' (Φ u) := by
      rw [hu₂_exp]; exact (ob₁.isGroupBaseChange.pointEquiv (T := 𝟙_ _)).apply_symm_apply (e₂' (Φ u))
    exact h₂.symm.trans (h.trans h₁)
  have hΦ_L (u : carayolTangentSpace F) : u ∈ LOf n₁ ↔ Φ u ∈ LOf n₂ := by
    rw [← he_ker n₁ u, ← he_Φ u, he₂'_ker]
  have he₂_smul : ∀ (c : 𝓞 (cmCompositum F d)) u, c • e₂' u = e₂' (Fcm n₂ c u) := fun c u ↦ by
    dsimp [e₂']; rw [← he_smul, New.ModuleObj.comp_smul]
  have he₂_quat : ∀ (q : 𝒪.carrier) u, e₂' u ≫ X.quatAct q =
      e₂' (carayolQuatActionFun d e₀ w₂ (quatMap (algebraMap F (cmCompositum F d)) q.val) u) := fun q u ↦ by
    dsimp [e₂']; rw [Category.assoc]; exact congrArg (iso.hom ≫ ·) (he_quat n₂ q u)
  have hΦ_quat := carayol_complexPts_phi_quat hindef d 𝒪 X e₀ w₁ w₂ (hL_full n₂) (e n₁) e₂' Φ
    (Fcm n₁) (Fcm n₂) (hFcm n₁) (hFcm n₂) he₂'_ker he_Φ (he_smul n₁) he₂_smul (he_quat n₁) he₂_quat
  have hΦ_riem := carayol_complexPts_riem_eq d 𝒪 P_pel Q b N₁ X e₀ ob₁ (hL_full n₁) (hL_full n₂)
    (fun w ↦ congrFun (congrArg DFunLike.coe hu₁_exp) w)
    (fun w ↦ congrFun (congrArg DFunLike.coe hu₂_exp) w)
    hu₁_lat hu₂_lat Φ hΦ₁₂ w₁ w₂ (B_f n₁) (B_f n₂) (hB n₁) (hB n₂)
    (hact n₁) (hact n₂) (hodd n₁) (hodd n₂) (eT n₁) (eT n₂) (hΛ n₁) (hΛ n₂)
    (hθ₀ n₁) (hθ₀ n₂) (he_coords n₁) (fun u ↦ by simpa [e₂', iso] using he_coords n₂ u)
  have hΦ_lev := carayol_complexPts_lev_mem hindef d 𝒪 P_pel Q b N₁ r i_cut X (e₁ := e n₁) (e₂' := e₂')
    Φ e₀ (fOf g₁) (fOf g₂) w₁ w₂ (LOf n₁) (LOf n₂) (congrFun hLOf n₁) (congrFun hLOf n₂)
    he₂'_ker he_Φ hΦ_L (hpt_eq n₁) (hpt_eq n₂) (hy_g_adelic g₁) (hy_g_adelic g₂) (fun a ↦ by
      have htu : iso.hom ≫ toUnit (Over.mk (η n₂)) = toUnit (Over.mk (η n₁)) := Subsingleton.elim _ _
      dsimp [e₂']; rw [← hσ a n₂, ← Category.assoc, htu, hσ a n₁])
  refine ⟨Φ, ?_, hΦ_quat, hΦ_riem, ?_⟩
  · intro u
    rw [← congrFun hfOf g₁, ← congrFun hfOf g₂, ← congrFun hLOf n₁, ← congrFun hLOf n₂]
    exact hΦ_L u
  · intro a ha y₁ y₂ hy₁ hy₂
    rw [← congrFun hfOf g₁, ← congrFun hfOf g₂, ← congrFun hLOf n₂]
    exact hΦ_lev a ha y₁ y₂ (by rwa [congrFun hfOf g₁]) (by rwa [congrFun hfOf g₂])

end RigidityInjectivity

end Lib.HilbertGalois.Carayol
