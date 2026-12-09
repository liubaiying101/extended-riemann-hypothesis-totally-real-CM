module

public import Lib.HilbertGalois.Carayol.CarayolFiniteDenseAux1
public import Lib.HilbertGalois.Carayol.CarayolGoodLocalization
public import Lib.HilbertGalois.Carayol.CarayolGoodReduction
public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
import Lib.HilbertGalois.Carayol.CarayolConcreteCurve
import Lib.HilbertGalois.Carayol.CarayolCurveImmersion
import Lib.HilbertGalois.Carayol.CarayolCurveTangentBound
import Lib.HilbertGalois.Carayol.CarayolLevelCoverFlat
import Lib.HilbertGalois.Carayol.CarayolSpanningCoords

/-!
# Blocker B (Part 2b-ii): Concrete Smooth Base Shimura Curve Package `CarayolConcreteBasePkg`

Upgrades `exists_carayol_concrete_thetaFamily_compat` to the smooth charted
`CarayolGoodReductionDatum` base package `CarayolConcreteBasePkg`, exposing every datum needed
by Blocker B level covers.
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

/-- Unconditional existence of `CarayolConcreteBasePkg` with prescribed split roots `b` at `Q`. -/
theorem exists_carayol_concrete_basePkg {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF2 : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder)
    (d : ℕ) [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (Q : Finset ℕ) (h2Q : 2 ∈ Q) (hQ : ∀ q ∈ Q, q.Prime ∧ New.chiK d q = 1)
    (b : ℕ → ℤ)
    (hb : ∀ q ∈ Q, ((q : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b q : 𝓞 _)) * (star (carayolHalfInt F d) - (b q : 𝓞 _))) ∧
      IsCoprime (carayolHalfInt F d - (b q : 𝓞 _)) (star (carayolHalfInt F d) - (b q : 𝓞 _)))
    (S_bad : Finset (New.FinPlace F))
    (h𝒪_max : ∀ u : New.FinPlace F, u ∉ S_bad → D.IsSplitAtFinPlace u →
      ∃ φ : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u),
        ∀ x : D.atFinPlace u, x ∈ D.localOrder 𝒪 u ↔
          ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt u),
            M.map (algebraMap (New.LocInt u) (New.LocField u)) = φ x)
    (hw_ex : ∀ r N_T : ℕ, 3 ≤ r → Odd r → (∀ q ∈ Q, ¬ q ∣ r) → (∀ q ∈ Q, ¬ q ∣ N_T) →
      ∃ w, CarayolGoodPlace D d S_bad r N_T w) :
    ∃ pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad, pkg.b = b := by
  classical
  let e₀ := Classical.choice hindef.1
  obtain ⟨⟨P_pel, N₀, r, i_cut, hN₀_pos, hr3, hr_odd, hQr, hQJ, hw, FC, hκ, hfinJ, hfinI, Lg, hMod,
    X, hX_tot, P_lb, hP_emb, ι, hι_fin, j, e, B_f, Fcm, hact, hodd, eT, θ₀, pt, hcompat,
    h_over, h_dense, h_spec_uhp, hB, hFcm, he_ker, he_fib, he_smul, he_quat, hΛ, hθ₀, he_coords,
    hcoords, hσ, h_hol_raw⟩⟩ :=
    exists_carayol_concrete_flatPkg hF2 hindef 𝒪 d e₀ Q h2Q hQ b hb S_bad hw_ex
  let _ := hι_fin; let _ := hfinJ; let _ := hfinI; let _ := hMod
  let J₀ := carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀)
  let I₀ := carayolLevelQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut
  let : Fintype J₀ := Fintype.ofFinite J₀
  let : Fintype I₀ := Fintype.ofFinite I₀
  have hP_emb' : letI : Fintype I₀ := @Fintype.ofFinite _ hfinI
      (New.LineBundle.pi P_lb).IsProjEmbedding FC.base.hom :=
    hP_emb (@Fintype.ofFinite _ hfinI)
  let R₀ := carayolGoodLocRing D d S_bad r (Nat.card J₀) hw
  obtain ⟨hR_noeth, hR_ic, hR_ded, _⟩ := carayolGoodLocRing_properties hw
  have _ : IsNoetherianRing R₀ := hR_noeth
  have _ : IsIntegrallyClosed R₀ := hR_ic
  have _ : IsDedekindDomain R₀ := hR_ded
  let emb' : CommRingCat.of R₀ ⟶ CommRingCat.of ℂ :=
    CommRingCat.ofHom ((cmEmbAt F d τ₀).comp R₀.val)
  have hemb' : Function.Injective emb' :=
    (RingHom.injective (cmEmbAt F d τ₀)).comp Subtype.val_injective
  have hmp (n : carayolSimilAdelic D d × UpperHalfPlane) : hκ.mp (hκ.symm.mp n) = n := by
    simp only [eq_mp_eq_cast, cast_cast, cast_eq]
  have h_hol_full (g : carayolSimilAdelic D d) (z₀ : UpperHalfPlane) :
      New.HolomorphicAt (fun w : ℂ ↦ if hw : 0 < w.im then FC.complexPts (hκ.symm.mp (g, ⟨w, hw⟩))
        else FC.complexPts (hκ.symm.mp (g, z₀))) (z₀ : ℂ) ∧
      ∀ u₀ : carayolTangentSpace F,
        New.HolomorphicAt (fun p : ℂ × carayolTangentSpace F ↦
          if hw : 0 < p.1.im then (e (hκ.symm.mp (g, ⟨p.1, hw⟩)) p.2).left
          else (e (hκ.symm.mp (g, z₀)) p.2).left) ((z₀ : ℂ), u₀) :=
    ⟨(h_hol_raw g z₀).1, fun u₀ ↦
      holomorphicAt_carayol_uniformisation (M := FC.base) X.embeds hP_emb'
        (fun z ↦ h_over (hκ.symm.mp (g, z)))
        (fun z u ↦ e (hκ.symm.mp (g, z)) u)
        (fun z u t ↦ carayolThetaCoord (carayolRescaledAction (hact (g, z)) (hodd (g, z)))
          (θ₀ (g, z)) ((eT (g, z)).symm t) u)
        (fun z u ↦ by have h := he_coords (hκ.symm.mp (g, z)) u; rw [hmp] at h; exact h)
        z₀ (h_hol_raw g z₀).1 (h_hol_raw g z₀).2 u₀⟩
  have hlev_kill : ∃ i_lev : ℕ, ∀ l : I₀, (r ^ i_lev * Nat.card J₀) • l = 0 := by
    refine ⟨i_cut, fun l ↦ QuotientAddGroup.induction_on l fun ⟨y, hy⟩ ↦ ?_⟩
    let q : J₀ := QuotientAddGroup.mk ⟨(r : ℤ) ^ i_cut • y, hy⟩
    obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard q
    have hq0 : Nat.card J₀ • q = 0 := by
      rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    have hq0_mem : Nat.card J₀ • ((r : ℤ) ^ i_cut • y) ∈
        carayolSelfDualFrameLat 𝒪 d P_pel.α Q b 1 := by
      have h0 : (QuotientAddGroup.mk (Nat.card J₀ • (⟨(r : ℤ) ^ i_cut • y, hy⟩ :
          carayolBaseDualLat 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) :
          carayolBaseDualLat 𝒪 d P_pel.α Q b (r ^ 2 * N₀) ⧸
            ((carayolSelfDualFrameLat 𝒪 d P_pel.α Q b 1).comap
              (carayolBaseDualLat 𝒪 d P_pel.α Q b (r ^ 2 * N₀)).subtype).toAddSubgroup) = 0 := by
        rw [QuotientAddGroup.mk_nsmul]; exact hq0
      exact (QuotientAddGroup.eq_zero_iff _).mp h0
    change (r ^ i_cut * Nat.card J₀) • (QuotientAddGroup.mk ⟨y, hy⟩ : I₀) = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    change (r ^ i_cut * Nat.card J₀) • y ∈ carayolSelfDualFrameLat 𝒪 d P_pel.α Q b 1
    rw [mul_nsmul, ← Nat.cast_smul_eq_nsmul ℤ (r ^ i_cut), Int.natCast_pow]; exact hq0_mem
  have hL_full (n : carayolSimilAdelic D d × UpperHalfPlane) :
      New.IsFullRankLattice (carayolBetaPeriodLattice 𝒪 d P_pel.α Q b
        (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n.1) n.2) :=
    carayolBetaPeriodLattice_isFullRank hindef 𝒪 d P_pel.α Q b _ _
  have h_cover : ∀ s : FC.base.left,
      ∃ (w₀ : Fin 1 → ℂ) (φ : (Fin 1 → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ FC.base.left))
        (V : ValuationSubring ℂ) (arc : Spec (CommRingCat.of V) ⟶ FC.base.left)
        (k : Type) (_ : Field k) (ϑ : V →+* k) (_ : IsLocalHom ϑ),
        s ⤳ arc (closedPoint (CommRingCat.of V)) ∧ New.IsHolomorphicImmersionAt φ w₀ ∧
        New.specMap V.subtype ≫ arc = φ w₀ ∧ (∀ w : Fin 1 → ℂ, φ w ≫ FC.base.hom = Spec.map emb') ∧
        (∀ᶠ w : Fin 1 → ℂ in nhds w₀, φ w₀ (closedPoint ℂ) ⤳ φ w (closedPoint ℂ)) ∧
        (∀ (T : ModuleCat k) (τ : Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k T))) ⟶ FC.base.left),
          let t := New.specMap ϑ ≫ arc
          New.Variety.sqZeroReduction k (Module.Dual k T) ≫ τ = t →
          τ ≫ FC.base.hom = New.specMap (algebraMap k (TrivSqZeroExt k (Module.Dual k T))) ≫ t ≫ FC.base.hom →
          (∀ l : T, New.specMap (TrivSqZeroExt.map (Module.Dual.eval k T l)).toRingHom ≫ τ =
              New.specMap (algebraMap k (TrivSqZeroExt k k)) ≫ t → l = 0) →
          Module.finrank k T ≤ 1) := fun s ↦ by
    obtain ⟨i, v, α, hα, hs_spec, hmax⟩ := exists_carayol_good_arc (fun a : ι ↦ hκ.symm.mp (j a)) h_dense s
    let g := (j i).1; let z₀ := (j i).2
    let φ : (Fin 1 → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ FC.base.left) :=
      fun w ↦ if hw : 0 < ((z₀ : ℂ) + w 0).im then FC.complexPts (hκ.symm.mp (g, ⟨(z₀ : ℂ) + w 0, hw⟩))
        else FC.complexPts (hκ.symm.mp (g, z₀))
    have hφ0 : φ 0 = FC.complexPts (hκ.symm.mp (j i)) := by simp [φ, g, z₀]
    have he_hol_all (k_i : ι) : New.HolomorphicAt (fun w ↦ (e (hκ.symm.mp (j k_i)) w).left) 0 := by
      have hcomp := (h_hol_full (j k_i).1 (j k_i).2).2 0 |>.comp
        (g := fun w : carayolTangentSpace F ↦ (((j k_i).2 : ℂ), w)) (analyticAt_const.prod analyticAt_id)
      simpa [(j k_i).2.im_pos, Prod.mk.eta] using hcomp
    have hker' (n : carayolSimilAdelic D d × UpperHalfPlane) (u : carayolTangentSpace F) :
        e (hκ.symm.mp n) u = 0 ↔ u ∈ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b
          (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n.1) n.2 := by
      have h := he_ker (hκ.symm.mp n) u; rw [hmp] at h; exact h
    have hsmul' (n : carayolSimilAdelic D d × UpperHalfPlane) (c : 𝓞 (cmCompositum F d)) (u : carayolTangentSpace F) :
        c • e (hκ.symm.mp n) u = e (hκ.symm.mp n) (carayolCMActionFun τ₀ (fun _ ↦ -1) d n.2 c u) := by
      have h := he_smul (hκ.symm.mp n) c u; rw [hmp] at h; exact h
    have hquat' (n : carayolSimilAdelic D d × UpperHalfPlane) (q : 𝒪.carrier) (u : carayolTangentSpace F) :
        e (hκ.symm.mp n) u ≫ X.quatAct q = e (hκ.symm.mp n)
          (carayolQuatActionFun d e₀ n.2 (quatMap (algebraMap F (cmCompositum F d)) q.val) u) := by
      have h := he_quat (hκ.symm.mp n) q u; rw [hmp] at h; exact h
    have hcoords' (n : carayolSimilAdelic D d × UpperHalfPlane) (u : carayolTangentSpace F) :
        X.lineBundle.IsHomogeneousCoords (e (hκ.symm.mp n) u).left fun t ↦
          carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) u := by
      have h := he_coords (hκ.symm.mp n) u; rw [hmp] at h; exact h
    have hspan_i := carayol_arc_hasSpanningCoords (τ₀ := τ₀) hr3 X hα (hact (j i)) (hodd (j i))
      (eT (j i)) (hΛ (j i)) (hθ₀ (j i)) (e (hκ.symm.mp (j i)))
      (hker' (j i)) (he_fib (hκ.symm.mp (j i))) (hcoords' (j i))
    refine ⟨0, φ, v.valuationSubring, α, ResidueField v.valuationSubring, inferInstance,
      residue v.valuationSubring, inferInstance, hs_spec,
      carayol_uhp_family_isHolomorphicImmersionAt hindef 𝒪 d P_pel.α Q b
        (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g)
        (fun z ↦ e (hκ.symm.mp (g, z)))
        (fun z u ↦ hker' (g, z) u)
        z₀ (h_hol_full g z₀).1 (h_hol_full g z₀).2,
      hα.trans hφ0.symm, fun w ↦ by dsimp only [φ]; split_ifs <;> exact h_over _,
      Filter.Eventually.of_forall fun w ↦ by
        rw [hφ0]; dsimp only [φ]; split_ifs with hw_im; exact h_spec_uhp i ⟨(z₀ : ℂ) + w 0, hw_im⟩
        exact specializes_rfl,
      fun T τ hred hover hinj ↦ carayol_arc_finrank_tangent_le_one e₀ hr3 h𝒪_max X h_dense
        (fun k_i ↦ h_over (hκ.symm.mp (j k_i))) (fun k_i ↦ (j k_i).2)
        (fun k_i ↦ e (hκ.symm.mp (j k_i)))
        (fun k_i u ↦ hker' (j k_i) u)
        (fun k_i c u ↦ hsmul' (j k_i) c u) he_hol_all
        hα (h_over (hκ.symm.mp (j i))) hmax rfl hlev_kill z₀
        (e (hκ.symm.mp (j i))) (hker' (j i)) (he_fib (hκ.symm.mp (j i)))
        (hsmul' (j i)) (hquat' (j i)) (he_hol_all i) hspan_i T τ hred hover hinj⟩
  obtain ⟨G, hG, -⟩ := exists_carayol_goodReductionDatum_with_charted_kugaSato FC emb' hemb' h_cover
  let G' : CarayolGoodReductionDatum F (cmCompositum F d) R₀ :=
    { toCarayolFlatClosureDatum := FC, smooth_base := hG ▸ G.smooth_base, charted_base := hG ▸ G.charted_base }
  exact ⟨{
    P_pel := P_pel, b := b, N₀ := N₀, r := r, i_cut := i_cut,
    hN₀_pos := hN₀_pos, hr3 := hr3, hr_odd := hr_odd, hQr := hQr, hQJ := hQJ, hw := hw,
    G := G', hκ := hκ, hfinJ := hfinJ, hfinI := hfinI, Lg := Lg, hModI := hMod,
    X := X, hX_tot := hX_tot, P_lb := P_lb,
    hP_emb := hP_emb',
    ι := ι, hι_fin := hι_fin, j := j, e := e,
    B_f := B_f, Fcm := Fcm, hact := hact, hodd := hodd, eT := eT, θ₀ := θ₀, pt := pt,
    compat := hcompat, h_over := h_over, h_dense := h_dense, h_spec_uhp := h_spec_uhp,
    hB := hB, hFcm := hFcm, he_ker := he_ker, he_fib := he_fib, he_smul := he_smul,
    he_quat := he_quat, hΛ := hΛ, hθ₀ := hθ₀, he_coords := he_coords,
    hcoords := hcoords, hσ := hσ, h_hol := h_hol_full }, rfl⟩

end Lib.HilbertGalois.Carayol
