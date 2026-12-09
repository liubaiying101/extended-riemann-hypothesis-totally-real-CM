module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisDeep
public import Lib.HilbertGalois.Carayol.CarayolSimilCongruenceAux
public import Lib.HilbertGalois.Carayol.CarayolSpanningCoordsAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoBaseModel
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisSurjExtract

/-!
# Shared Arc-Matching Helpers for Multi-Deep-Leg Surjectivity

Extracts `carayol_arc_deep_torsion_eq`, `carayol_arc_deep_leg_match`, and
`carayol_arc_kuga_leg_match` so `CarayolKugaSatoGaloisMultiSurj` closes every `Option` leg cleanly
under `400` LOC.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane IsLocalRing Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section MultiDeepAux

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

local notation "𝓡" => carayolLevelLocRing D d S_bad pkg.r
  (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev
local notation "ℳ" => carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b

/-- Closed-point torsion matching along a valuative arc into `X_Y.fibrePower (T_M ⊕ Fin ν)`. -/
lemma carayol_arc_deep_torsion_eq (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M : ℕ} (hM : 0 < M) {V : ValuationSubring ℂ} (φ : ResidueField V →+* ℂ)
    (b_pt : CarayolSimilModuliPoint F D d ν)
    (fp : letI := pkg.hfinJ; letI := pkg.hModI; letI := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM
      Spec (CommRingCat.of V) ⟶ (L.toThetaFamily.fibrePower (carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M ⊕ Fin ν)).left)
    (h_gen_fp : New.ValuativeArc.genericPt (O := V) ≫ fp = (L.deepDatumPt hR_alg ν hM b_pt).left)
    {y : letI := pkg.hfinJ; letI := pkg.hModI; CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of V))}
    (hy_eq : letI := pkg.hfinJ; letI := pkg.hModI; letI := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM
      y = fp ≫ (L.toThetaFamily.fibrePower _).hom)
    (hy_gen : New.ValuativeArc.genericPt (O := V) ≫ y =
      L.G_Y.complexPts (L.hκ_Y.symm.mp (b_pt.g, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) b_pt.g b_pt.z)))
    (ψ_y : letI := pkg.hfinJ; letI := pkg.hModI
      (carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ) →+ (𝟙_ _ ⟶ y.groupScheme))
    (ψ_x : letI := pkg.hfinJ; letI := pkg.hModI
      (carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ) →+
        (𝟙_ _ ⟶ CarayolThetaObject.groupScheme (X := L.toThetaFamily) (New.specMap (φ.comp (residue V)) ≫ y)))
    (n_x : carayolSimilAdelic D d × UpperHalfPlane)
    (hψ_pull : letI := pkg.hfinJ; letI := pkg.hModI
      ∀ u, (ψ_x u).left ≫ (y.pullbackMap (x₀ := New.specMap (φ.comp (residue V)) ≫ y) rfl).left =
        New.specMap (φ.comp (residue V)) ≫ (ψ_y u).left)
    (hψ_y_gen : letI := pkg.hfinJ; letI := pkg.hModI; let e₀ := Classical.choice hindef.1
      let z_b := carayolCanonZ hindef d (e₀ := e₀) b_pt.g b_pt.z
      ∀ (u : carayolAdelicAlg D (cmCompositum F d)) (q₀ : carayolAlg D (cmCompositum F d)),
        carayolDiagEmbE D (cmCompositum F d) q₀ * (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) b_pt.g).x.val - u ∈ ℳ →
        ((carayolPullbackMapBC (X := L.toThetaFamily) hy_gen).pullSection (ψ_y (QuotientAddGroup.mk u))).left ≫
          (CarayolThetaObject.toFamily (X := L.toThetaFamily) (L.G_Y.complexPts (L.hκ_Y.symm.mp (b_pt.g, z_b)))).left =
          (L.e_Y (b_pt.g, z_b) (carayolBetaPeriodMap (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) b_pt.g) z_b q₀)).left)
    (hψ_match : letI := pkg.hfinJ; letI := pkg.hModI; let e₀ := Classical.choice hindef.1
      ∀ r : carayolAlg D (cmCompositum F d),
        (ψ_x (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) r * n_x.1.val.val))).left ≫
          (CarayolThetaObject.toFamily (X := L.toThetaFamily) (New.specMap (φ.comp (residue V)) ≫ y)).left =
          (L.e_Y n_x (carayolBetaPeriodMap (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n_x.1) n_x.2 r)).left)
    (t' : carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M) :
    let _ := pkg.hfinJ; let _ := pkg.hModI; let X_Y := L.toThetaFamily; let e₀ := Classical.choice hindef.1
    let _ := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM
    let T_M := carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M
    let st : 𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y.groupScheme :=
      (y.isGroupBaseChange.pointEquiv (T := 𝟙_ (Over (Spec (CommRingCat.of V))))).symm
        (Over.homMk (fp ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inl t')).left)
          (by rw [Category.assoc, (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inl t')).w, ← hy_eq]; rfl))
    let sx : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
        CarayolThetaObject.groupScheme (X := X_Y) (New.specMap (φ.comp (residue V)) ≫ y) :=
      (carayol_isGroupBaseChange_pullbackMap (X := X_Y) (x := y) (x₀ := New.specMap (φ.comp (residue V)) ≫ y) rfl).pullSection st
    sx.left ≫ (CarayolThetaObject.toFamily (X := X_Y) (New.specMap (φ.comp (residue V)) ≫ y)).left =
      (L.e_Y n_x (carayolBetaPeriodMap (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n_x.1)
        n_x.2 (carayolDeepTorsionApprox pkg M n_x.1 t'))).left := by
  let _ := pkg.hfinJ; let _ := pkg.hModI; let X_Y := L.toThetaFamily; let e₀ := Classical.choice hindef.1
  let _ := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM
  let T_M := carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M
  let x_obj := New.specMap (φ.comp (residue V)) ≫ y
  let n_b := (b_pt.g, carayolCanonZ hindef d (e₀ := e₀) b_pt.g b_pt.z)
  let st : 𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y.groupScheme :=
    (y.isGroupBaseChange.pointEquiv (T := 𝟙_ (Over (Spec (CommRingCat.of V))))).symm
      (Over.homMk (fp ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inl t')).left)
        (by rw [Category.assoc, (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inl t')).w, ← hy_eq]; rfl))
  have hst_gen_fam : ((carayolPullbackMapBC (X := X_Y) hy_gen).pullSection st).left ≫
      (CarayolThetaObject.toFamily (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_b))).left =
      (L.deepDatumPt hR_alg ν hM b_pt).left ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inl t')).left := by
    have hfam : (y.pullbackMap hy_gen).left ≫ y.toFamily.left =
        (CarayolThetaObject.toFamily (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_b))).left :=
      y.isGroupBaseChange.isPullback.lift_fst _ _ _
    have hps := (carayolPullbackMapBC (X := X_Y) hy_gen).pullSection_comp st
    have hpe : st.left ≫ y.toFamily.left = fp ≫ (Limits.Pi.π (fun _ : T_M ⊕ Fin ν ↦ X_Y.total) (Sum.inl t')).left :=
      (congrArg CommaMorphism.left (New.IsGroupBaseChange.pointEquiv_apply _ _)).symm.trans
        (congrArg CommaMorphism.left ((y.isGroupBaseChange.pointEquiv (T := 𝟙_ _)).apply_symm_apply _))
    rw [← hfam, ← Category.assoc, hps, Category.assoc, hpe, ← Category.assoc, h_gen_fp]
  have h_inj_gen : Function.Injective (carayolPullbackMapBC (X := X_Y) hy_gen).pullSection :=
    ((carayolPullbackMapBC (X := X_Y) hy_gen).pointEquiv.symm.bijective.comp New.bijective_restrict_genericPt).1
  have hV_eq : st = ψ_y (QuotientAddGroup.mk (carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t')) := by
    apply h_inj_gen
    let pe_b_bc := CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_b))
    let pe_b := pe_b_bc.pointEquiv (T := 𝟙_ _)
    apply pe_b.injective; apply Over.OverMorphism.ext; dsimp only [pe_b]
    refine (congrArg CommaMorphism.left (pe_b_bc.pointEquiv_apply _)).trans
      (Eq.trans ?_ (congrArg CommaMorphism.left (pe_b_bc.pointEquiv_apply _)).symm)
    change ((carayolPullbackMapBC (X := X_Y) hy_gen).pullSection st).left ≫
        (CarayolThetaObject.toFamily (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_b))).left =
      ((carayolPullbackMapBC (X := X_Y) hy_gen).pullSection
          (ψ_y (QuotientAddGroup.mk (carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t')))).left ≫
        (CarayolThetaObject.toFamily (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_b))).left
    rw [hst_gen_fam]
    have hspec : carayolDiagEmbE D (cmCompositum F d) (carayolDeepTorsionApprox pkg M b_pt.g t') *
        (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) b_pt.g).x.val -
        carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t' ∈ ℳ := by
      have hx : (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) b_pt.g).x.val = b_pt.g.val.val :=
        carayolAdelicAlg_ext fun w ↦ by dsimp only [carayolSignedFrameMulSimil, carayolSignedFrameOne]; simp only [one_mul]
      rw [hx]; exact carayolDeepTorsionApprox_spec (pkg := pkg) M b_pt.g t'
    rw [hψ_y_gen _ _ hspec]
    exact congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (f := fun _ : T_M ⊕ Fin ν ↦ X_Y.total) _ (Sum.inl t'))
  have hx_eq : (carayol_isGroupBaseChange_pullbackMap (X := X_Y) (x := y) (x₀ := x_obj) rfl).pullSection st =
      ψ_x (QuotientAddGroup.mk (carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t')) := by
    let gbc := carayol_isGroupBaseChange_pullbackMap (X := X_Y) (x := y) (x₀ := x_obj) rfl
    refine Over.OverMorphism.ext (gbc.isPullback.hom_ext ?_ ?_)
    · rw [gbc.pullSection_comp, hV_eq, (hψ_pull _).symm]
    · exact ((gbc.pullSection st).w).trans (ψ_x _).w.symm
  have hq_eq : (QuotientAddGroup.mk (carayolDeepTorsionAdele 𝒪 d pkg.P_pel.α Q pkg.b M t') : carayolAdelicAlg D _ ⧸ ℳ) =
      QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) (carayolDeepTorsionApprox pkg M n_x.1 t') * n_x.1.val.val) :=
    QuotientAddGroup.eq.mpr (by have h := carayolDeepTorsionApprox_spec (pkg := pkg) M n_x.1 t'; convert h using 1; abel)
  dsimp only; rw [hx_eq, hq_eq]; exact hψ_match (carayolDeepTorsionApprox pkg M n_x.1 t')

/-- Helper matching any `some (.inl s_d)` deep-torsion leg along a valuative arc. -/
lemma carayol_arc_deep_leg_match (hF2 : 2 ≤ Module.finrank ℚ F)
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    [Algebra 𝓡 ℂ] (hR_alg : algebraMap 𝓡 ℂ = (cmEmbAt F d τ₀).comp (𝓡).val.toRingHom)
    (ν : ℕ) {M_d : ℕ} (hM_d : 0 < M_d)
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    {V : ValuationSubring ℂ} (φ : ResidueField V →+* ℂ)
    (b : CarayolSimilModuliPoint F D d ν) (γ_s : carayolSimilAdelic D d)
    (hγ_stab : ∀ u ∈ ℳ, u * γ_s.val.val ∈ ℳ)
    {μ : ℕ} (hμ_pos : 0 < μ) (hμ_scale : carayolSimilScaleVal γ_s = (μ : ℚ))
    (y_0 : letI := pkg.hfinJ; letI := pkg.hModI; CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of V)))
    (hy0_gen : New.ValuativeArc.genericPt (O := V) ≫ y_0 =
      L.G_Y.complexPts (L.hκ_Y.symm.mp (b.g, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) b.g b.z)))
    (ψ_y0 : letI := pkg.hfinJ; letI := pkg.hModI; (carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ) →+ (𝟙_ _ ⟶ y_0.groupScheme))
    (ψ_x0 : letI := pkg.hfinJ; letI := pkg.hModI
      (carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ) →+
        (𝟙_ _ ⟶ CarayolThetaObject.groupScheme (X := L.toThetaFamily) (New.specMap (φ.comp (residue V)) ≫ y_0)))
    (n_x0 : carayolSimilAdelic D d × UpperHalfPlane) (z_x0 : UpperHalfPlane) (m₀ : Fin ν → carayolTangentSpace F)
    (hψ0_pull : letI := pkg.hfinJ; letI := pkg.hModI
      ∀ u, (ψ_x0 u).left ≫ (y_0.pullbackMap (x₀ := New.specMap (φ.comp (residue V)) ≫ y_0) rfl).left =
        New.specMap (φ.comp (residue V)) ≫ (ψ_y0 u).left)
    (hψ0_y_gen : letI := pkg.hfinJ; letI := pkg.hModI; let e₀ := Classical.choice hindef.1
      let z_b := carayolCanonZ hindef d (e₀ := e₀) b.g b.z
      ∀ (u : carayolAdelicAlg D (cmCompositum F d)) (q₀ : carayolAlg D (cmCompositum F d)),
        carayolDiagEmbE D (cmCompositum F d) q₀ * (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) b.g).x.val - u ∈ ℳ →
        ((carayolPullbackMapBC (X := L.toThetaFamily) hy0_gen).pullSection (ψ_y0 (QuotientAddGroup.mk u))).left ≫
          (CarayolThetaObject.toFamily (X := L.toThetaFamily) (L.G_Y.complexPts (L.hκ_Y.symm.mp (b.g, z_b)))).left =
          (L.e_Y (b.g, z_b) (carayolBetaPeriodMap (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) b.g) z_b q₀)).left)
    (hn0_eq : L.G_Y.complexPts (L.hκ_Y.symm.mp (n_x0.1, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) n_x0.1 z_x0)) =
      New.specMap (φ.comp (residue V)) ≫ y_0)
    (hψ0_match : letI := pkg.hfinJ; letI := pkg.hModI; let e₀ := Classical.choice hindef.1
      ∀ r : carayolAlg D (cmCompositum F d),
        (ψ_x0 (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) r * n_x0.1.val.val))).left ≫
          (CarayolThetaObject.toFamily (X := L.toThetaFamily) (New.specMap (φ.comp (residue V)) ≫ y_0)).left =
          (L.e_Y (n_x0.1, carayolCanonZ hindef d (e₀ := e₀) n_x0.1 z_x0)
            (carayolBetaPeriodMap (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n_x0.1)
              (carayolCanonZ hindef d (e₀ := e₀) n_x0.1 z_x0) r)).left)
    (st_0_inr : letI := pkg.hfinJ; letI := pkg.hModI; Fin ν → (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y_0.groupScheme))
    (hs0_gen : letI := pkg.hfinJ; letI := pkg.hModI
      ∀ i : Fin ν, (carayolPullbackMapBC (X := L.toThetaFamily) hy0_gen).pullSection (st_0_inr i) =
      ((CarayolThetaObject.isGroupBaseChange (X := L.toThetaFamily)
          (L.G_Y.complexPts (L.hκ_Y.symm.mp (b.g, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) b.g b.z)))).pointEquiv (T := 𝟙_ _)).symm
        (L.e_Y (b.g, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) b.g b.z)
          (carayolCanonTorusIso hindef hindef.1 d b.g b.z (b.marked i))))
    (hm₀ : letI := pkg.hfinJ; letI := pkg.hModI
      ∀ i : Fin ν,
      ((carayol_isGroupBaseChange_pullbackMap (X := L.toThetaFamily) (x := y_0)
          (x₀ := New.specMap (φ.comp (residue V)) ≫ y_0) rfl).pullSection (st_0_inr i)).left ≫
        (CarayolThetaObject.toFamily (X := L.toThetaFamily) (New.specMap (φ.comp (residue V)) ≫ y_0)).left =
        (L.e_Y (n_x0.1, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) n_x0.1 z_x0)
          (carayolCanonTorusIso hindef hindef.1 d n_x0.1 z_x0 (m₀ i))).left)
    (fp_s : letI := pkg.hfinJ; letI := pkg.hModI; letI := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM_d
      Spec (CommRingCat.of V) ⟶ (L.toThetaFamily.fibrePower (carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M_d ⊕ Fin ν)).left)
    (t_proj : New.specOver 𝓡 ℂ ⟶ L.deepFibrePower ν hM_d)
    (hfp_s_gen : New.ValuativeArc.genericPt (O := V) ≫ fp_s = (L.deepDatumPt hR_alg ν hM_d (b.act γ_s)).left)
    (h_end_s : New.specMap (φ.comp (residue V)) ≫ fp_s = t_proj.left) :
    L.deepDatumPt hR_alg ν hM_d ((⟨z_x0, n_x0.1, m₀⟩ : CarayolSimilModuliPoint F D d ν).act γ_s) = t_proj := by
  let _ := pkg.hfinJ; let _ := pkg.hModI; let e₀ := Classical.choice hindef.1; let X_Y := L.toThetaFamily
  let _ := finite_carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b hM_d
  let T_Ms := carayolDeepTorsionQuot 𝒪 d pkg.P_pel.α Q pkg.b M_d
  let y_s : CarayolThetaObject X_Y (Spec (CommRingCat.of V)) := fp_s ≫ (X_Y.fibrePower (T_Ms ⊕ Fin ν)).hom
  let x_s : CarayolThetaObject X_Y (Spec (CommRingCat.of ℂ)) := New.specMap (φ.comp (residue V)) ≫ y_s
  let n_bs := (b.g * γ_s, carayolCanonZ hindef d (e₀ := e₀) (b.g * γ_s) b.z)
  have hys_gen : New.ValuativeArc.genericPt (O := V) ≫ y_s = L.G_Y.complexPts (L.hκ_Y.symm.mp n_bs) := by
    dsimp only [y_s]; rw [← Category.assoc, hfp_s_gen]; exact Over.w (Limits.Pi.lift _)
  have hxs_over : x_s ≫ L.G_Y.base.hom = Spec.map (CommRingCat.ofHom ((cmEmbAt F d τ₀).comp (𝓡).val)) := by
    dsimp only [x_s, y_s]; rw [← Category.assoc, h_end_s, Category.assoc]; exact t_proj.w.trans (by simp [hR_alg])
  let st_s (u : T_Ms ⊕ Fin ν) : 𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y_s.groupScheme :=
    (y_s.isGroupBaseChange.pointEquiv (T := 𝟙_ (Over (Spec (CommRingCat.of V))))).symm
      (Over.homMk (fp_s ≫ (Limits.Pi.π (fun _ : T_Ms ⊕ Fin ν ↦ X_Y.total) u).left)
        (by rw [Category.assoc, (Limits.Pi.π (fun _ : T_Ms ⊕ Fin ν ↦ X_Y.total) u).w]; rfl))
  have hss_gen (i : Fin ν) : (carayolPullbackMapBC (X := X_Y) hys_gen).pullSection (st_s (Sum.inr i)) =
      ((CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_bs))).pointEquiv (T := 𝟙_ _)).symm
        (L.e_Y n_bs (carayolCanonTorusIso hindef hindef.1 d (b.g * γ_s) b.z (b.marked i))) := by
    let pe_bs_bc := CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_bs))
    let pe_bs := pe_bs_bc.pointEquiv (T := 𝟙_ _)
    apply pe_bs.injective; refine Eq.trans ?_ (pe_bs.apply_symm_apply _).symm; apply Over.OverMorphism.ext; dsimp only [pe_bs]
    have hfam : (y_s.pullbackMap hys_gen).left ≫ y_s.toFamily.left =
        (CarayolThetaObject.toFamily (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_bs))).left :=
      y_s.isGroupBaseChange.isPullback.lift_fst _ _ _
    have hps := (carayolPullbackMapBC (X := X_Y) hys_gen).pullSection_comp (st_s (Sum.inr i))
    have hpe : (st_s (Sum.inr i)).left ≫ y_s.toFamily.left =
        fp_s ≫ (Limits.Pi.π (fun _ : T_Ms ⊕ Fin ν ↦ X_Y.total) (Sum.inr i)).left :=
      (congrArg CommaMorphism.left (New.IsGroupBaseChange.pointEquiv_apply _ _)).symm.trans
        (congrArg CommaMorphism.left ((y_s.isGroupBaseChange.pointEquiv (T := 𝟙_ _)).apply_symm_apply _))
    refine (congrArg CommaMorphism.left (pe_bs_bc.pointEquiv_apply _)).trans ?_
    change ((carayolPullbackMapBC (X := X_Y) hys_gen).pullSection (st_s (Sum.inr i))).left ≫
        (CarayolThetaObject.toFamily (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n_bs))).left = _
    rw [← hfam, ← Category.assoc, hps, Category.assoc, hpe, ← Category.assoc, hfp_s_gen]
    exact congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (f := fun _ : T_Ms ⊕ Fin ν ↦ X_Y.total) _ (Sum.inr i))
  obtain ⟨ψ_ys, ψ_xs, n_xs, hψs_pull, hψs_y_gen, hψs_inj, hns_eq, hψs_match⟩ :=
    carayol_exists_simil_model_of_arc_with_torsion hF2 L n_bs y_s hys_gen φ hα_unit hxs_over
  let fs_s := carayolFrameShift hindef d (e₀ := e₀) n_xs.1
  let z_xs : UpperHalfPlane := fs_s.1 • n_xs.2
  have hcz_s : carayolCanonZ hindef d (e₀ := e₀) n_xs.1 z_xs = n_xs.2 := by simp [carayolCanonZ, z_xs, fs_s]
  have hns_x_eq : (n_xs.1, carayolCanonZ hindef d (e₀ := e₀) n_xs.1 z_xs) = n_xs := Prod.ext rfl hcz_s
  obtain ⟨χ, ψ, γ_rat, hψ_sec, hχ_s, hz_eq, hg_eq, hmark⟩ :=
    carayol_arc_isog_extract_simil L φ b.g γ_s hγ_stab hμ_pos hμ_scale b.z y_0 y_s
      hy0_gen hys_gen ψ_y0 ψ_x0 n_x0.1 z_x0 ψ_ys ψ_xs n_xs.1 z_xs
      hψ0_pull hψs_pull hψ0_y_gen hψs_y_gen hψs_inj hn0_eq
      ((congrArg (fun n ↦ L.G_Y.complexPts (L.hκ_Y.symm.mp n)) hns_x_eq).trans hns_eq)
      hψ0_match (fun r ↦ by rw [hcz_s]; exact hψs_match r)
  let sx_s (u : T_Ms ⊕ Fin ν) : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ x_s.groupScheme :=
    (carayol_isGroupBaseChange_pullbackMap (X := X_Y) (x := y_s) (x₀ := x_s) rfl).pullSection (st_s u)
  have hsxs_fam (u : T_Ms ⊕ Fin ν) : (sx_s u).left ≫ x_s.toFamily.left =
      t_proj.left ≫ (Limits.Pi.π (fun _ : T_Ms ⊕ Fin ν ↦ X_Y.total) u).left := by
    have hfam : (y_s.pullbackMap (x₀ := x_s) rfl).left ≫ y_s.toFamily.left = x_s.toFamily.left :=
      y_s.isGroupBaseChange.isPullback.lift_fst _ _ _
    have hps := (carayol_isGroupBaseChange_pullbackMap (X := X_Y) (x := y_s) (x₀ := x_s) rfl).pullSection_comp (st_s u)
    have hpe : (st_s u).left ≫ y_s.toFamily.left = fp_s ≫ (Limits.Pi.π (fun _ : T_Ms ⊕ Fin ν ↦ X_Y.total) u).left :=
      (congrArg CommaMorphism.left (New.IsGroupBaseChange.pointEquiv_apply _ _)).symm.trans
        (congrArg CommaMorphism.left ((y_s.isGroupBaseChange.pointEquiv (T := 𝟙_ _)).apply_symm_apply _))
    rw [← hfam, ← Category.assoc, hps, Category.assoc, hpe, ← Category.assoc, h_end_s]
  let pt_s : CarayolSimilModuliPoint F D d ν := ⟨z_xs, n_xs.1, fun i ↦ carayolCanonRightMul hindef hindef.1 d γ_rat z_x0 (m₀ i)⟩
  have ht_proj : L.deepDatumPt hR_alg ν hM_d pt_s = t_proj := by
    apply Over.OverMorphism.ext
    have hbase : L.G_Y.complexPts (L.hκ_Y.symm.mp (n_xs.1, carayolCanonZ hindef d (e₀ := e₀) n_xs.1 z_xs)) =
        t_proj.left ≫ (X_Y.fibrePower (T_Ms ⊕ Fin ν)).hom := by
      rw [hns_x_eq, hns_eq]; dsimp only [x_s, y_s]; rw [← Category.assoc, h_end_s]
    let p₁ : Over.mk (t_proj.left ≫ (X_Y.fibrePower (T_Ms ⊕ Fin ν)).hom) ⟶ X_Y.fibrePower (T_Ms ⊕ Fin ν) :=
      Over.homMk (L.deepDatumPt hR_alg ν hM_d pt_s).left ((Over.w (Limits.Pi.lift _)).trans hbase)
    let p₂ : Over.mk (t_proj.left ≫ (X_Y.fibrePower (T_Ms ⊕ Fin ν)).hom) ⟶ X_Y.fibrePower (T_Ms ⊕ Fin ν) :=
      Over.homMk t_proj.left rfl
    change p₁.left = p₂.left
    refine congrArg CommaMorphism.left (Limits.Pi.hom_ext p₁ p₂ fun u ↦ Over.OverMorphism.ext ?_)
    change (L.deepDatumPt hR_alg ν hM_d pt_s).left ≫ (Limits.Pi.π (fun _ : T_Ms ⊕ Fin ν ↦ X_Y.total) u).left =
      t_proj.left ≫ (Limits.Pi.π (fun _ : T_Ms ⊕ Fin ν ↦ X_Y.total) u).left
    rw [← hsxs_fam u]
    cases u with
    | inl t' =>
      refine (congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (f := fun _ : T_Ms ⊕ Fin ν ↦ X_Y.total) _ (Sum.inl t'))).trans ?_
      rw [hcz_s]
      exact (carayol_arc_deep_torsion_eq L hR_alg ν hM_d φ (b.act γ_s) fp_s hfp_s_gen rfl hys_gen
        ψ_ys ψ_xs n_xs hψs_pull hψs_y_gen hψs_match t').symm
    | inr i =>
      refine (congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (f := fun _ : T_Ms ⊕ Fin ν ↦ X_Y.total) _ (Sum.inr i))).trans ?_
      have hsx_comp : (carayol_isGroupBaseChange_pullbackMap (X := X_Y) (x := y_0)
          (x₀ := New.specMap (φ.comp (residue V)) ≫ y_0) rfl).pullSection (st_0_inr i) ≫ ψ = sx_s (Sum.inr i) := by
        dsimp only [sx_s]; rw [hψ_sec, hχ_s (b.marked i) (st_0_inr i) (st_s (Sum.inr i)) (hs0_gen i) (hss_gen i)]
      dsimp only [pt_s, x_s]; rw [← hsx_comp]; exact (hmark (m₀ i) _ (hm₀ i)).symm
  rw [← ht_proj]
  exact ((L.deepDatumPt_eq_iff hR_alg ν hM_d _ pt_s).2 ⟨γ_rat, 1, hz_eq,
    by change carayolSimilDiagEmb γ_rat * (n_x0.1 * γ_s) * 1 = n_xs.1; rw [mul_one]; exact hg_eq,
    fun i ↦ by simp [CarayolSimilModuliPoint.act, pt_s]⟩)

end MultiDeepAux

end Lib.HilbertGalois.Carayol
