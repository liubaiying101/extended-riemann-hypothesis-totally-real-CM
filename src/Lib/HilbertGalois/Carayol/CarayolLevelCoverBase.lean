module

public import Lib.HilbertGalois.Carayol.CarayolFiniteDenseAux1
public import Lib.HilbertGalois.Carayol.CarayolGoodLocalization
public import Lib.HilbertGalois.Carayol.CarayolGoodReduction
public import Lib.HilbertGalois.Carayol.CarayolThetaFamily

/-!
# Concrete Smooth Base Shimura Curve Package `CarayolConcreteBasePkg`

Defines the smooth charted `CarayolGoodReductionDatum` base package `CarayolConcreteBasePkg`,
exposing every datum needed by level covers and `CarayolSimilCurve`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing
open MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Complete concrete base Shimura curve package over `R = carayolGoodLocRing` (using canonical
`e₀ = Classical.choice hindef.1`), exposing every datum needed by Blocker B level covers and
`CarayolSimilCurve`. -/
structure CarayolConcreteBasePkg {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ)
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (Q : Finset ℕ) (S_bad : Finset (New.FinPlace F)) where
  P_pel : CarayolPELDatum F D τ₀ (cmCompositum F d)
  b : ℕ → ℤ
  N₀ : ℕ
  r : ℕ
  i_cut : ℕ
  hN₀_pos : 0 < N₀
  hr3 : 3 ≤ r
  hr_odd : Odd r
  hQr : ∀ q ∈ Q, ¬ q ∣ r
  hQJ : ∀ q ∈ Q, ¬ q ∣ Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))
  hw : ∃ w, CarayolGoodPlace D d S_bad r
    (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) w
  G : CarayolGoodReductionDatum F (cmCompositum F d)
    (carayolGoodLocRing D d S_bad r
      (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) hw)
  hκ : G.PtIdx = (carayolSimilAdelic D d × UpperHalfPlane)
  hfinJ : Finite (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))
  hfinI : Finite (carayolLevelQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut)
  Lg : AddSubgroup (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))
  hModI : Module (𝓞 (cmCompositum F d)) (carayolLevelQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut)
  X : letI := hfinJ; letI := hModI
    CarayolThetaFamily (F := F) 𝒪 d
      (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀)) Lg
      (carayolLevelQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut)
      (carayolDualToLevel 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut)
      G.base.left (G.base.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) _))
  hX_tot : X.total = G.univAb
  P_lb : carayolLevelQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut →
    New.LineBundle G.base.left (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))
  hP_emb : letI : Fintype (carayolLevelQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut) :=
      @Fintype.ofFinite _ hfinI
    (New.LineBundle.pi P_lb).IsProjEmbedding G.base.hom
  ι : Type
  hι_fin : Finite ι
  j : ι → carayolSimilAdelic D d × UpperHalfPlane
  e : ∀ n : G.PtIdx, carayolTangentSpace F →+ (Over.mk (G.complexPts n) ⟶ X.total)
  B_f : ∀ n : carayolSimilAdelic D d × UpperHalfPlane,
    New.ThetaTori.LatticeForm (carayolBetaPeriodLattice 𝒪 d P_pel.α Q b
      (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) n.1) n.2)
  Fcm : (carayolSimilAdelic D d × UpperHalfPlane) → 𝓞 (cmCompositum F d) →+*
    (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)
  hact : ∀ n, New.ThetaTori.IsHermitianAction _ (B_f n) (Fcm n) (carayolHalfInt F d)
  hodd : ∀ n, Odd (Nat.card (CarayolDualTorsion (B_f n)))
  eT : ∀ n, CarayolDualTorsion (B_f n) ≃+ carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀)
  θ₀ : (carayolSimilAdelic D d × UpperHalfPlane) → carayolTangentSpace F → ℂ
  pt : (carayolSimilAdelic D d × UpperHalfPlane) →
    carayolLevelQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut → carayolTangentSpace F
  compat : CarayolBaseAdelicCompat 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut
    (fun g ↦ carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) g)
    B_f eT pt
  h_over : ∀ n, G.complexPts n ≫ G.base.hom =
    Spec.map (CommRingCat.ofHom ((cmEmbAt F d τ₀).comp (carayolGoodLocRing D d S_bad r
      (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) hw).val))
  h_dense : New.IsDenseFamily (fun i : ι ↦ G.complexPts (hκ.symm.mp (j i)))
  h_spec_uhp : ∀ (i : ι) (z' : UpperHalfPlane),
    G.complexPts (hκ.symm.mp (j i)) (closedPoint ℂ) ⤳
      G.complexPts (hκ.symm.mp ((j i).1, z')) (closedPoint ℂ)
  hB : ∀ n u v, B_f n u v =
    carayolHermitianPair d (Classical.choice hindef.1) P_pel.α.val (fun _ ↦ -1) (r ^ 2 * N₀) n.2 u v
  hFcm : ∀ n c u, Fcm n c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d n.2 c u
  he_ker : ∀ n u, e n u = 0 ↔
    u ∈ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b
      (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) (hκ.mp n).1)
      (hκ.mp n).2
  he_fib : ∀ n, New.IsSeparatingFamily fun u : carayolTangentSpace F ↦
    (lift (e n u) (𝟙 (Over.mk (G.complexPts n)))).left
  he_smul : ∀ n c u, c • e n u = e n (carayolCMActionFun τ₀ (fun _ ↦ -1) d (hκ.mp n).2 c u)
  he_quat : ∀ n q u, e n u ≫ X.quatAct q =
    e n (carayolQuatActionFun d (Classical.choice hindef.1) (hκ.mp n).2
      (quatMap (algebraMap F (cmCompositum F d)) q.val) u)
  hΛ : ∀ n (x : (B_f n).dualLattice),
    QuotientAddGroup.mk x ∈ Lg.comap (eT n).toAddMonoidHom ↔
      ∀ y : (B_f n).dualLattice, QuotientAddGroup.mk y ∈ Lg.comap (eT n).toAddMonoidHom →
        (B_f n).riemannPhase x y = 1
  hθ₀ : ∀ n, θ₀ n ∈ (B_f n).thetaSpace
      (L := lagrangianLattice (B_f n) (Lg.comap (eT n).toAddMonoidHom))
      (carayolRescaledAction (hact n) (hodd n)).multiplier ∧ θ₀ n ≠ 0
  he_coords : ∀ n u, X.lineBundle.IsHomogeneousCoords (e n u).left fun t ↦
    carayolThetaCoord (carayolRescaledAction (hact (hκ.mp n)) (hodd (hκ.mp n)))
      (θ₀ (hκ.mp n)) ((eT (hκ.mp n)).symm t) u
  hcoords : ∀ n a, (P_lb a).IsHomogeneousCoords (G.complexPts (hκ.symm.mp n)) fun t ↦
    carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) (pt n a)
  hσ : ∀ a n, toUnit (Over.mk (G.complexPts (hκ.symm.mp n))) ≫ X.levelPoints a =
    e (hκ.symm.mp n) (pt n a)
  h_hol : ∀ (g : carayolSimilAdelic D d) (z₀ : UpperHalfPlane),
    New.HolomorphicAt (fun w : ℂ ↦ if hw : 0 < w.im then G.complexPts (hκ.symm.mp (g, ⟨w, hw⟩))
      else G.complexPts (hκ.symm.mp (g, z₀))) (z₀ : ℂ) ∧
    ∀ u₀ : carayolTangentSpace F,
      New.HolomorphicAt (fun p : ℂ × carayolTangentSpace F ↦
        if hw : 0 < p.1.im then (e (hκ.symm.mp (g, ⟨p.1, hw⟩)) p.2).left
        else (e (hκ.symm.mp (g, z₀)) p.2).left) ((z₀ : ℂ), u₀)

end Lib.HilbertGalois.Carayol
