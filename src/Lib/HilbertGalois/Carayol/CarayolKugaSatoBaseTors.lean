module

public import Lib.HilbertGalois.Carayol.CarayolComplexBFibre
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPt
public import Lib.HilbertGalois.Carayol.CarayolSimilCongruenceAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoAdelicTop
import Lib.HilbertGalois.Carayol.CarayolKugaSatoBaseArc
import Lib.HilbertGalois.Carayol.CarayolKugaSatoBaseTorsAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPtProps
import Lib.HilbertGalois.Carayol.CarayolKugaSatoTorusModel
import Lib.HilbertGalois.Carayol.CarayolLevelCoverOrbit

/-!
# Valuative-Arc Full Torsion Pullback on `L.toThetaFamily`

Proves `carayol_arc_fullTorsion_pullback`: specializes `carayol_torsionMap_of_torusModel` to
`L.toThetaFamily` and verifies compatibility with `𝓞 E`, `𝒪`, base level points, and extra level
points.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule IsLocalRing
open MonoidalCategory CartesianMonoidalCategory UpperHalfPlane
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section ArcFullTorsionPullback

variable {D : QuatAlg F} {τ₀ : InfinitePlace F}
  {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
  [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
  {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
  {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
  {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
  {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
  {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
    (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
    carayolLieDet (F := F) α_lev ∉ w.asIdeal}

/-- **Valuative-Arc Full Torsion Pullback (with arc-level map `ψ_y`)**: returns both the arc-level
torsion map `ψ_y : (B(𝔸_f) ⧸ ℳ) →+ y.groupScheme(V)` characterized on the generic fibre and its
closed-point specialization `ψ_x`. -/
theorem carayol_arc_fullTorsion_pullback_with_arc (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    {V : ValuationSubring ℂ}
    (n_b : carayolSimilAdelic D d × UpperHalfPlane)
    (y : letI := pkg.hfinJ; letI := pkg.hModI
      CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of V)))
    (hy_gen : New.ValuativeArc.genericPt (O := V) ≫ y =
      L.G_Y.complexPts (L.hκ_Y.symm.mp n_b))
    (φ : ResidueField V →+* ℂ)
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w) :
    letI := pkg.hfinJ; letI := pkg.hModI
    let X_Y := L.toThetaFamily
    let N₁ := pkg.r ^ 2 * pkg.N₀
    let ℳ := carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b
    let x : CarayolThetaObject X_Y (Spec (CommRingCat.of ℂ)) :=
      New.specMap (φ.comp (residue V)) ≫ y
    ∃ (ψ_y : (carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ) →+
        (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ CarayolThetaObject.groupScheme (X := X_Y) y))
      (ψ_x : (carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ) →+
        (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ CarayolThetaObject.groupScheme (X := X_Y) x))
      (η_x : (New.Ô ℚ)ˣ),
      (∀ u, (ψ_x u).left ≫ (y.pullbackMap (x₀ := x) rfl).left =
        New.specMap (φ.comp (residue V)) ≫ (ψ_y u).left) ∧
      (∀ (u : carayolAdelicAlg D (cmCompositum F d)) (q₀ : carayolAlg D (cmCompositum F d)),
        carayolDiagEmbE D (cmCompositum F d) q₀ *
          (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) n_b.1).x.val - u ∈ ℳ →
        ((carayolPullbackMapBC (X := X_Y) hy_gen).pullSection (ψ_y (QuotientAddGroup.mk u))).left ≫
          (CarayolThetaObject.toFamily (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_b))).left =
          (L.e_Y n_b (carayolBetaPeriodMap
            (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) n_b.1) n_b.2 q₀)).left) ∧
      Function.Injective ψ_x ∧
      (∀ (c : 𝓞 (cmCompositum F d)) (u : carayolAdelicAlg D (cmCompositum F d)),
        c • ψ_x (QuotientAddGroup.mk u) =
          ψ_x (QuotientAddGroup.mk (carayolCMInclAdelic D (cmCompositum F d)
            (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (c : cmCompositum F d)) * u))) ∧
      (∀ (q : 𝒪.carrier) (u : carayolAdelicAlg D (cmCompositum F d)),
        ψ_x (QuotientAddGroup.mk u) ≫ CarayolThetaObject.quatAct (X := X_Y) x q =
          ψ_x (QuotientAddGroup.mk
            (carayolDiagEmbE D (cmCompositum F d) (quatMap (algebraMap F (cmCompositum F d)) q.val) * u))) ∧
      (∀ l : carayolLevelQuot 𝒪 d pkg.P_pel.α Q pkg.b N₁ pkg.r pkg.i_cut,
        ψ_x (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) l.out.1)) =
          CarayolThetaObject.levelPoints (X := X_Y) x (l, 0)) ∧
      (∀ j : Fin s, ψ_x (QuotientAddGroup.mk (a j)) =
        CarayolThetaObject.levelPoints (X := X_Y) x (0, Pi.single j 1)) ∧
      (∀ (m : ℕ), 0 < m → ∀ u₁ u₂ : carayolAdelicAlg D (cmCompositum F d), m • u₁ ∈ ℳ → m • u₂ ∈ ℳ →
        ∀ (Φ Ψ : Module.End ℂ (((CarayolThetaObject.lineBundle (X := X_Y) x).pow m).H0 ℂ)),
          New.Variety.IsTranslationLift ((CarayolThetaObject.lineBundle (X := X_Y) x).pow m)
            (ψ_x (QuotientAddGroup.mk u₁)) Φ →
          New.Variety.IsTranslationLift ((CarayolThetaObject.lineBundle (X := X_Y) x).pow m)
            (ψ_x (QuotientAddGroup.mk u₂)) Ψ →
          ∀ (hl : ((CarayolThetaObject.lineBundle (X := X_Y) x).pow m).IsLinearSystem)
            (i : Fin m → carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b N₁),
            Φ (Ψ (New.Variety.coordSection hl i)) =
              (carayolAdelicPairing pkg.P_pel.α
                (carayolCMInclAdelic D (cmCompositum F d)
                  (New.finAdeleIncl ℚ (cmCompositum F d) (η_x.val : New.𝔸f ℚ)) * u₁)
                ((m * N₁) • u₂) : ℂ) • Ψ (Φ (New.Variety.coordSection hl i))) ∧
      CarayolHasSpanningCoords (X := X_Y) x := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  intro X_Y N₁ ℳ x
  let e₀ := Classical.choice hindef.1
  let f_b := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n_b.1
  let φ' : V →+* ℂ := φ.comp (residue V)
  have hpb : New.specMap φ' ≫ y = x := rfl
  let hbc := carayol_isGroupBaseChange_pullbackMap (X := X_Y) hpb
  have hy_gen' : New.specMap (algebraMap V ℂ) ≫ y = L.G_Y.complexPts (L.hκ_Y.symm.mp n_b) := by
    rwa [← New.ValuativeArc.genericPt_eq]
  obtain ⟨mC, hmC⟩ := carayolLevelCover_torusModel_complex L n_b
  have hmC_exp := hmC.1; have hmC_lat := hmC.2.1; have hmC_B := hmC.2.2.1
  obtain ⟨m, hm⟩ := carayolTorusModel_pullback_arc (X := X_Y) hy_gen mC
  have hm_lat := hm.1; have hm_pull := hm.2.1; have hm_B := hm.2.2.1
  obtain ⟨hpos₀, hpos_ram⟩ := carayol_pel_alpha_posDef pkg
  obtain ⟨ψ_y, η_x, hψ_y_eq, hψ_x_inj, hψ_x_weil, h_span⟩ :=
    carayol_torsionMap_of_torusModel (X := X_Y) hindef 𝒪 d hpos₀ hpos_ram pkg.compat.hN₁
      f_b n_b.2 (pkg.B_f n_b) (pkg.hB n_b) y φ m (hm_lat.trans hmC_lat) (hm_B.trans hmC_B)
  let ψ_x := hbc.pullSection.toAddMonoidHom.comp ψ_y
  have h_inj_gen : Function.Injective (carayolPullbackMapBC (X := X_Y) hy_gen).pullSection :=
    ((carayolPullbackMapBC (X := X_Y) hy_gen).pointEquiv.symm.bijective.comp
      New.bijective_restrict_genericPt).1
  let e_nb := (CarayolThetaObject.isGroupBaseChange (X := X_Y)
    (L.G_Y.complexPts (L.hκ_Y.symm.mp n_b))).pointEquiv (T := 𝟙_ _)
  have hψ_x_cm (c : 𝓞 (cmCompositum F d)) (u : carayolAdelicAlg D (cmCompositum F d)) :
      c • ψ_x (QuotientAddGroup.mk u) =
        ψ_x (QuotientAddGroup.mk (carayolCMInclAdelic D (cmCompositum F d)
          (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (c : cmCompositum F d)) * u)) := by
    obtain ⟨q₀, hq₀⟩ := exists_carayol_adelic_approx 𝒪 d pkg.P_pel.α Q pkg.b f_b u
    change c • hbc.pullSection (ψ_y (QuotientAddGroup.mk u)) = hbc.pullSection _
    rw [← hbc.pullSection.map_smul]; refine congrArg hbc.pullSection ?_
    have hq_c : carayolDiagEmbE D (cmCompositum F d) ((c : cmCompositum F d) • q₀) * f_b.x.val -
        carayolCMInclAdelic D (cmCompositum F d)
          (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (c : cmCompositum F d)) * u ∈ ℳ := by
      have hsm : carayolDiagEmbE D (cmCompositum F d) ((c : cmCompositum F d) • q₀) =
          carayolCMInclAdelic D (cmCompositum F d)
            (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (c : cmCompositum F d)) *
            carayolDiagEmbE D (cmCompositum F d) q₀ :=
        by
          rw [Algebra.smul_def, RingHom.map_mul]
          exact congrArg (· * carayolDiagEmbE D (cmCompositum F d) q₀)
            (QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _))
      have heq : carayolDiagEmbE D (cmCompositum F d) ((c : cmCompositum F d) • q₀) * f_b.x.val -
            carayolCMInclAdelic D (cmCompositum F d)
              (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (c : cmCompositum F d)) * u =
          carayolCMInclAdelic D (cmCompositum F d)
              (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (c : cmCompositum F d)) *
            (carayolDiagEmbE D (cmCompositum F d) q₀ * f_b.x.val - u) := by
        rw [hsm]; exact carayolAdelicAlg_ext fun w ↦ by
          simp only [RingHom.map_sub, RingHom.map_mul]; rw [mul_assoc, mul_sub]
      rw [heq]; exact carayolSelfDualAdelicLat_cmMul 𝒪 d pkg.P_pel.α Q pkg.b c hq₀
    rw [hψ_y_eq u q₀ hq₀, hψ_y_eq _ _ hq_c]; apply h_inj_gen
    rw [LinearMap.map_smul, hm_pull, hm_pull, hmC_exp]
    exact (e_nb.symm.map_smul c (L.e_Y n_b _)).symm.trans <|
      congrArg e_nb.symm <| (L.e_Y_smul n_b c _).trans <|
        congrArg (L.e_Y n_b) (carayolBetaPeriodMap_cm_smul f_b n_b.2 c q₀)
  have hψ_x_quat (q : 𝒪.carrier) (u : carayolAdelicAlg D (cmCompositum F d)) :
      ψ_x (QuotientAddGroup.mk u) ≫ CarayolThetaObject.quatAct (X := X_Y) x q =
        ψ_x (QuotientAddGroup.mk
          (carayolDiagEmbE D (cmCompositum F d) (quatMap (algebraMap F (cmCompositum F d)) q.val) * u)) := by
    obtain ⟨q₀, hq₀⟩ := exists_carayol_adelic_approx 𝒪 d pkg.P_pel.α Q pkg.b f_b u
    change hbc.pullSection (ψ_y (QuotientAddGroup.mk u)) ≫ CarayolThetaObject.quatAct (X := X_Y) x q =
      hbc.pullSection _
    rw [← carayol_pullSection_quatAct_gen (X := X_Y) hpb q]; refine congrArg hbc.pullSection ?_
    have hq_r : carayolDiagEmbE D (cmCompositum F d)
          (quatMap (algebraMap F (cmCompositum F d)) q.val * q₀) * f_b.x.val -
        carayolDiagEmbE D (cmCompositum F d) (quatMap (algebraMap F (cmCompositum F d)) q.val) * u ∈ ℳ := by
      have heq : carayolDiagEmbE D (cmCompositum F d)
            (quatMap (algebraMap F (cmCompositum F d)) q.val * q₀) * f_b.x.val -
          carayolDiagEmbE D (cmCompositum F d) (quatMap (algebraMap F (cmCompositum F d)) q.val) * u =
        carayolDiagEmbE D (cmCompositum F d) (quatMap (algebraMap F (cmCompositum F d)) q.val) *
          (carayolDiagEmbE D (cmCompositum F d) q₀ * f_b.x.val - u) :=
        carayolAdelicAlg_ext fun w ↦ by
          simp only [RingHom.map_sub, RingHom.map_mul]; rw [mul_assoc, mul_sub]
      rw [heq]
      exact carayolSelfDualAdelicLat_left_mul_order 𝒪 pkg.P_pel.α_herm hα_unit
        (Subring.subset_closure (Or.inr ⟨q.1, q.2, rfl⟩)) hq₀
    rw [hψ_y_eq u q₀ hq₀, hψ_y_eq _ _ hq_r]; apply h_inj_gen
    rw [carayol_pullSection_quatAct_gen (X := X_Y) hy_gen' q, hm_pull, hm_pull, hmC_exp]
    apply e_nb.injective
    refine (CarayolThetaObject.pointEquiv_quatAct (X := X_Y) _ q _).trans ?_
    refine (congrArg (· ≫ X_Y.quatAct q) (e_nb.apply_symm_apply (L.e_Y n_b _))).trans ?_
    refine Eq.trans ?_ (e_nb.apply_symm_apply _).symm
    apply L.h_gbc.pointEquiv.injective; apply Over.OverMorphism.ext
    have hqL : (X_Y.quatAct q).left ≫ L.toBaseAb.left = L.toBaseAb.left ≫ (pkg.X.quatAct q).left :=
      congrArg CommaMorphism.left (L.h_gbc.pointEquiv.apply_symm_apply (L.toBaseAb ≫ pkg.X.quatAct q))
    have h1 (v : carayolTangentSpace F) : ((L.e_Y n_b v).left ≫ (X_Y.quatAct q).left) ≫ L.toBaseAb.left =
        (pkg.e (pkg.hκ.symm.mp n_b) v).left ≫ (pkg.X.quatAct q).left :=
      ((Category.assoc _ _ _).trans (congrArg ((L.e_Y n_b _).left ≫ ·) hqL)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (pkg.X.quatAct q).left) (L.e_Y_toBaseAb n_b _)))
    have hq := congrArg CommaMorphism.left (pkg.he_quat (pkg.hκ.symm.mp n_b) q (carayolBetaPeriodMap f_b n_b.2 q₀))
    have hmp : pkg.hκ.mp (pkg.hκ.symm.mp n_b) = n_b :=
      (fun {α β : Type} (h : α = β) (b : β) ↦ (by subst h; rfl : h.mp (h.symm.mp b) = b)) pkg.hκ n_b
    rw [hmp] at hq
    exact (h1 _).trans (hq.trans <| (congrArg (fun v ↦ (pkg.e (pkg.hκ.symm.mp n_b) v).left)
      (carayolBetaPeriodMap_quat_mul hindef f_b n_b.2
        (quatMap (algebraMap F (cmCompositum F d)) q.val) q₀)).trans (L.e_Y_toBaseAb n_b _).symm)
  have hψ_x_base (l : carayolLevelQuot 𝒪 d pkg.P_pel.α Q pkg.b N₁ pkg.r pkg.i_cut) :
      ψ_x (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) l.out.1)) =
        CarayolThetaObject.levelPoints (X := X_Y) x (l, 0) := by
    rw [← carayol_pullSection_levelPoints_gen (X := X_Y) hpb (l, 0)]
    refine congrArg hbc.pullSection ?_
    rw [hψ_y_eq _ (pkg.compat.y_g n_b.1 l) (pkg.compat.hy_g_adelic n_b.1 l)]
    apply h_inj_gen
    rw [hm_pull, hmC_exp, carayol_pullSection_levelPoints_gen (X := X_Y) hy_gen' (l, 0)]
    apply e_nb.injective
    refine (e_nb.apply_symm_apply _).trans (Eq.trans ?_ (e_nb.apply_symm_apply _).symm)
    apply L.h_gbc.pointEquiv.injective; apply Over.OverMorphism.ext
    change (L.e_Y n_b _).left ≫ L.toBaseAb.left =
      ((toUnit _ ≫ X_Y.levelPoints (l, 0)).left) ≫ L.toBaseAb.left
    rw [L.e_Y_toBaseAb, ← pkg.compat.hpt_eq n_b l]
    have h0 : X_Y.levelPoints (l, 0) = L.h_gbc.pullSection (pkg.X.levelPoints l) := by
      change L.h_gbc.pullSection (pkg.X.levelPoints l) +
        ∑ j : Fin s, (0 : 𝓞 (cmCompositum F d)) • L.σ_extra j = _
      simp only [zero_smul, Finset.sum_const_zero, add_zero]
    rw [h0]
    change _ = (CommaMorphism.left (toUnit (Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n_b)))) ≫ (L.h_gbc.pullSection (pkg.X.levelPoints l)).left) ≫ L.toBaseAb.left
    rw [Category.assoc, L.h_gbc.pullSection_comp, ← Category.assoc]
    have hπ := L.hπ_pts n_b
    simp only [eq_mp_eq_cast] at hπ
    simpa [← hπ] using (congrArg CommaMorphism.left (pkg.hσ l n_b)).symm
  have hψ_x_extra (j : Fin s) :
      ψ_x (QuotientAddGroup.mk (a j)) = CarayolThetaObject.levelPoints (X := X_Y) x (0, Pi.single j 1) := by
    rw [← carayol_pullSection_levelPoints_gen (X := X_Y) hpb (0, Pi.single j 1)]
    refine congrArg hbc.pullSection ?_
    rw [hψ_y_eq _ (L.y_extra n_b.1 j) (L.hy_extra n_b.1 j)]
    apply h_inj_gen
    rw [hm_pull, hmC_exp, carayol_pullSection_levelPoints_gen (X := X_Y) hy_gen' (0, Pi.single j 1)]
    apply e_nb.injective
    refine (e_nb.apply_symm_apply _).trans (Eq.trans ?_ (e_nb.apply_symm_apply _).symm)
    apply L.h_gbc.pointEquiv.injective; apply Over.OverMorphism.ext
    have h1 : X_Y.levelPoints (0, Pi.single j 1) = L.σ_extra j := by
      change L.h_gbc.pullSection (pkg.X.levelPoints 0) +
        ∑ i : Fin s, (Pi.single j (1 : 𝓞 (cmCompositum F d)) : Fin s → 𝓞 (cmCompositum F d)) i •
          L.σ_extra i = _
      simp [Pi.single_apply]
    change (L.e_Y n_b _).left ≫ L.toBaseAb.left = ((toUnit _ ≫ X_Y.levelPoints _).left) ≫ L.toBaseAb.left
    rw [h1, L.e_Y_toBaseAb]; exact (L.hσ_extra_pt j n_b).symm
  exact ⟨ψ_y, ψ_x, η_x, fun u ↦ hbc.pullSection_comp (ψ_y u), fun u q₀ hq₀ ↦ by
    rw [hψ_y_eq u q₀ hq₀, hm_pull, hmC_exp]
    exact (congrArg CommaMorphism.left (New.IsGroupBaseChange.pointEquiv_apply _ _)).symm.trans
      (congrArg CommaMorphism.left (e_nb.apply_symm_apply (L.e_Y n_b (carayolBetaPeriodMap f_b n_b.2 q₀)))),
    hψ_x_inj, hψ_x_cm, hψ_x_quat, hψ_x_base, hψ_x_extra, hψ_x_weil, h_span⟩

/-- **Valuative-Arc Full Torsion Pullback**: wrapper returning `(ψ_x, η_x)` at the closed point. -/
theorem carayol_arc_fullTorsion_pullback (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    {V : ValuationSubring ℂ}
    (n_b : carayolSimilAdelic D d × UpperHalfPlane)
    (y : letI := pkg.hfinJ; letI := pkg.hModI
      CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of V)))
    (hy_gen : New.ValuativeArc.genericPt (O := V) ≫ y =
      L.G_Y.complexPts (L.hκ_Y.symm.mp n_b))
    (φ : ResidueField V →+* ℂ)
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w) :
    letI := pkg.hfinJ; letI := pkg.hModI
    let X_Y := L.toThetaFamily
    let N₁ := pkg.r ^ 2 * pkg.N₀
    let ℳ := carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b
    let x : CarayolThetaObject X_Y (Spec (CommRingCat.of ℂ)) :=
      New.specMap (φ.comp (residue V)) ≫ y
    ∃ (ψ_x : (carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ) →+
        (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ CarayolThetaObject.groupScheme (X := X_Y) x))
      (η_x : (New.Ô ℚ)ˣ),
      Function.Injective ψ_x ∧
      (∀ (c : 𝓞 (cmCompositum F d)) (u : carayolAdelicAlg D (cmCompositum F d)),
        c • ψ_x (QuotientAddGroup.mk u) =
          ψ_x (QuotientAddGroup.mk (carayolCMInclAdelic D (cmCompositum F d)
            (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (c : cmCompositum F d)) * u))) ∧
      (∀ (q : 𝒪.carrier) (u : carayolAdelicAlg D (cmCompositum F d)),
        ψ_x (QuotientAddGroup.mk u) ≫ CarayolThetaObject.quatAct (X := X_Y) x q =
          ψ_x (QuotientAddGroup.mk
            (carayolDiagEmbE D (cmCompositum F d) (quatMap (algebraMap F (cmCompositum F d)) q.val) * u))) ∧
      (∀ l : carayolLevelQuot 𝒪 d pkg.P_pel.α Q pkg.b N₁ pkg.r pkg.i_cut,
        ψ_x (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) l.out.1)) =
          CarayolThetaObject.levelPoints (X := X_Y) x (l, 0)) ∧
      (∀ j : Fin s, ψ_x (QuotientAddGroup.mk (a j)) =
        CarayolThetaObject.levelPoints (X := X_Y) x (0, Pi.single j 1)) ∧
      (∀ (m : ℕ), 0 < m → ∀ u₁ u₂ : carayolAdelicAlg D (cmCompositum F d), m • u₁ ∈ ℳ → m • u₂ ∈ ℳ →
        ∀ (Φ Ψ : Module.End ℂ (((CarayolThetaObject.lineBundle (X := X_Y) x).pow m).H0 ℂ)),
          New.Variety.IsTranslationLift ((CarayolThetaObject.lineBundle (X := X_Y) x).pow m)
            (ψ_x (QuotientAddGroup.mk u₁)) Φ →
          New.Variety.IsTranslationLift ((CarayolThetaObject.lineBundle (X := X_Y) x).pow m)
            (ψ_x (QuotientAddGroup.mk u₂)) Ψ →
          ∀ (hl : ((CarayolThetaObject.lineBundle (X := X_Y) x).pow m).IsLinearSystem)
            (i : Fin m → carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b N₁),
            Φ (Ψ (New.Variety.coordSection hl i)) =
              (carayolAdelicPairing pkg.P_pel.α
                (carayolCMInclAdelic D (cmCompositum F d)
                  (New.finAdeleIncl ℚ (cmCompositum F d) (η_x.val : New.𝔸f ℚ)) * u₁)
                ((m * N₁) • u₂) : ℂ) • Ψ (Φ (New.Variety.coordSection hl i))) ∧
      CarayolHasSpanningCoords (X := X_Y) x := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  intro X_Y N₁ ℳ x
  obtain ⟨_, ψ_x, η_x, _, _, h1, h2, h3, h4, h5, h6, h7⟩ :=
    carayol_arc_fullTorsion_pullback_with_arc L n_b y hy_gen φ hα_unit
  exact ⟨ψ_x, η_x, h1, h2, h3, h4, h5, h6, h7⟩

end ArcFullTorsionPullback

end Lib.HilbertGalois.Carayol
