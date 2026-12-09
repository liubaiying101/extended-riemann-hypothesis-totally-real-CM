module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPt
public import Lib.HilbertGalois.Carayol.CarayolSimilCongruenceAux
import Lib.HilbertGalois.Carayol.CarayolComplexBClassifyAux2
import Lib.HilbertGalois.Carayol.CarayolComplexBClassifyAux3
import Lib.HilbertGalois.Carayol.CarayolKugaSatoBAction
import Lib.HilbertGalois.Carayol.CarayolKugaSatoBaseArc
import Lib.HilbertGalois.Carayol.CarayolKugaSatoBaseClassify
import Lib.HilbertGalois.Carayol.CarayolKugaSatoBaseFrame
import Lib.HilbertGalois.Carayol.CarayolKugaSatoBaseLift
import Lib.HilbertGalois.Carayol.CarayolKugaSatoBaseModelAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoBaseModelCore
import Lib.HilbertGalois.Carayol.CarayolKugaSatoBaseTors
import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPtProps
import Lib.HilbertGalois.Carayol.CarayolKugaSatoTorusModel
import Lib.HilbertGalois.Carayol.CarayolLevelCoverOrbit
import Lib.Shimura.ArcExtension

/-!
# Similitude Model at the Closed Point of a Valuative Arc

Proves `carayol_exists_simil_model_of_arc`: for any valuative arc `y : Spec V ⟶ L.G_Y.base.left`
with generic point `L.G_Y.complexPts n_b` and closed point `x` over `cmEmbAt F d τ₀`, there exists
`n_x : carayolSimilAdelic D d × UpperHalfPlane` such that `L.G_Y.complexPts (L.hκ_Y.symm.mp n_x) = x`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule IsLocalRing
open MonoidalCategory CartesianMonoidalCategory UpperHalfPlane
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section SimilModelOfArc

private lemma latticeForm_apply_heq' {V : Type} [New.FinComplexSpace V]
    {L₁ L₂ : Submodule ℤ V} (hL : L₁ = L₂)
    {B₁ : New.ThetaTori.LatticeForm L₁} {B₂ : New.ThetaTori.LatticeForm L₂}
    (hB : HEq B₁ B₂) (u v : V) : B₁ u v = B₂ u v := by
  subst hL; cases eq_of_heq hB; rfl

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

/-- Builds the level-preserving polarized isomorphism `x' ⟶ x` and deduces `x' = x`. -/
private lemma carayol_arc_model_eq_of_frame (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev) :
    letI := pkg.hfinJ; letI := pkg.hModI
    ∀ (x : CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of ℂ)))
      (_hx_over : x ≫ L.G_Y.base.hom = Spec.map (CommRingCat.ofHom ((cmEmbAt F d τ₀).comp (𝓡).val)))
      (u : New.Uniformisation x.groupScheme (Fin (carayolAbelianDim F) → ℂ))
      (B_x : New.ThetaTori.LatticeForm u.lattice) (χ_x : (Fin (carayolAbelianDim F) → ℂ) → ℂ)
      (θ_x : (Fin (carayolAbelianDim F) → ℂ) → carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) → ℂ)
      (_hθ_x : New.HasThetaCoords u.lattice (New.atGeneric u.expMap) x.lineBundle B_x χ_x θ_x)
      (FB : carayolAlg D (cmCompositum F d) →+* ((Fin (carayolAbelianDim F) → ℂ) →L[ℂ] (Fin (carayolAbelianDim F) → ℂ)))
      (v₀ : Fin (carayolAbelianDim F) → ℂ)
      (_hFB_E : ∀ (c : 𝓞 (cmCompositum F d)) w,
        u.expMap (FB (algebraMap (cmCompositum F d) (carayolAlg D (cmCompositum F d)) (c : cmCompositum F d)) w) =
          c • u.expMap w)
      (_hFB_surj_L : ∀ l ∈ u.lattice, ∃ b : carayolAlg D (cmCompositum F d), FB b v₀ = l)
      (ψ_x : carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ →+ (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ x.groupScheme))
      (_hψ_x_base : ∀ l : carayolLevelQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) pkg.r pkg.i_cut,
        ψ_x (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) l.out.1)) = x.levelPoints (l, 0))
      (_hψ_x_extra : ∀ j : Fin s, ψ_x (QuotientAddGroup.mk (a j)) = x.levelPoints (0, Pi.single j 1))
      (x_ad : carayolAdelicAlg D (cmCompositum F d))
      (_hx_ad : ∀ b, ψ_x (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) b * x_ad)) = u.expMap (FB b v₀))
      (_hx_lat : ∀ b, FB b v₀ ∈ u.lattice ↔ carayolDiagEmbE D (cmCompositum F d) b * x_ad ∈ ℳ)
      (x_ad_u : (carayolAdelicAlg D (cmCompositum F d))ˣ) (_hx_ad_u : x_ad_u.val = x_ad)
      (g_x : carayolSimilAdelic D d) (z_x : UpperHalfPlane) (γ : (carayolAlg D (cmCompositum F d))ˣ)
      (Ψ : (Fin (carayolAbelianDim F) → ℂ) ≃L[ℂ] carayolTangentSpace F)
      (_hg_val : g_x.val = (Units.map (carayolDiagEmbE D (cmCompositum F d)).toMonoidHom γ)⁻¹ * x_ad_u)
      (_hΨ_gen : ∀ b, Ψ (FB b v₀) = carayolBetaPeriodMap (carayolSignedFrameMulSimil
          (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) g_x) z_x (b * γ.val))
      (_hΨ_quat : ∀ b w, Ψ (FB b w) = carayolQuatActionFun d (Classical.choice hindef.1) z_x b (Ψ w))
      (_hΨ_riem : ∀ v₁ v₂, B_x.riemannForm v₁ v₂ = ((pkg.r ^ 2 * pkg.N₀ : ℕ) : ℝ) *
          carayolArchRiemann d (Classical.choice hindef.1) pkg.P_pel.α.val
            (carayolTangentInvMap τ₀ (fun _ ↦ -1) z_x fun τ ↦ Matrix.of (Ψ v₁ τ))
            (carayolTangentInvMap τ₀ (fun _ ↦ -1) z_x fun τ ↦ Matrix.of (Ψ v₂ τ))),
      L.G_Y.complexPts (L.hκ_Y.symm.mp (g_x, z_x)) = x ∧
      ∀ r : carayolAlg D (cmCompositum F d),
        (ψ_x (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) r * g_x.val.val))).left ≫
          x.toFamily.left =
        (L.e_Y (g_x, z_x) (carayolBetaPeriodMap
          (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) g_x)
          z_x r)).left := by
  intro x hx_over u B_x χ_x θ_x hθ_x FB v₀ hFB_E hFB_surj_L ψ_x hψ_x_base hψ_x_extra x_ad
    hx_ad hx_lat x_ad_u hx_ad_u g_x z_x γ Ψ hg_val hΨ_gen hΨ_quat hΨ_riem
  let _ := pkg.hfinJ; let _ := pkg.hModI; let e₀ := Classical.choice hindef.1
  let N₁ := pkg.r ^ 2 * pkg.N₀; let X_Y := L.toThetaFamily
  obtain ⟨hpos₀, hpos_ram⟩ := carayol_pel_alpha_posDef pkg
  let n_x : carayolSimilAdelic D d × UpperHalfPlane := (g_x, z_x)
  let x' : CarayolThetaObject X_Y (Spec (CommRingCat.of ℂ)) := L.G_Y.complexPts (L.hκ_Y.symm.mp n_x)
  let f_x := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g_x
  obtain ⟨m_x, hm_x⟩ := carayolLevelCover_torusModel_complex L n_x
  have hm_x_exp := hm_x.1; have hm_x_lat := hm_x.2.1; have hm_x_B := hm_x.2.2.1
  let e_x := (CarayolThetaObject.isGroupBaseChange (X := X_Y) x').pointEquiv (T := 𝟙_ _)
  have hexp_x (w : carayolTangentSpace F) : m_x.uniformisation.expMap w = e_x.symm (L.e_Y n_x w) := by
    rw [hm_x_exp]; rfl
  have hcm_x (c : 𝓞 (cmCompositum F d)) (w : carayolTangentSpace F) :
      m_x.uniformisation.expMap (carayolCMActionLin τ₀ d z_x c w) = c • m_x.uniformisation.expMap w := by
    rw [hexp_x, hexp_x]
    exact (congrArg e_x.symm (L.e_Y_smul n_x c w).symm).trans (LinearEquiv.map_smul _ c _)
  have hfx : f_x.x = g_x.val := one_mul g_x.val
  have hdiag_gx (r : carayolAlg D (cmCompositum F d)) :
      carayolDiagEmbE D (cmCompositum F d) (r * (γ⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val) * x_ad =
        carayolDiagEmbE D (cmCompositum F d) r * g_x.val.val := by
    rw [hg_val, ← hx_ad_u]; refine carayolAdelicAlg_ext fun w ↦ ?_
    have hγ : carayolEvalAtE D (cmCompositum F d) w
          (carayolDiagEmbE D (cmCompositum F d) (γ⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val) =
        carayolEvalAtE D (cmCompositum F d) w
          ((Units.map (carayolDiagEmbE D (cmCompositum F d)).toMonoidHom γ)⁻¹ : _).val := rfl
    simp only [Units.val_mul, RingHom.map_mul]; rw [mul_assoc, hγ]
  have hpre_gen (r : carayolAlg D (cmCompositum F d)) :
      Ψ.symm (carayolBetaPeriodMap f_x z_x r) =
        FB (r * (γ⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val) v₀ := by
    apply Ψ.injective; rw [Ψ.apply_symm_apply, hΨ_gen, mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, mul_one]
  have hlat_map (w : carayolTangentSpace F) : w ∈ m_x.uniformisation.lattice ↔ Ψ.symm w ∈ u.lattice := by
    rw [hm_x_lat]
    let φ_p : carayolAlg D (cmCompositum F d) →ₗ[ℤ] carayolTangentSpace F :=
      AddMonoidHom.toIntLinearMap ⟨⟨carayolBetaPeriodMap f_x z_x, carayolBetaPeriodMap_zero _ _⟩,
        carayolBetaPeriodMap_add _ _⟩
    have hlat_img : carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b f_x z_x =
        (carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b f_x.x).map φ_p :=
      (Submodule.span_image φ_p).trans (by rw [Submodule.span_eq])
    rw [hlat_img, Submodule.mem_map]; constructor
    · rintro ⟨r, hr, rfl⟩
      change Ψ.symm (carayolBetaPeriodMap f_x z_x r) ∈ u.lattice
      rw [hpre_gen r, hx_lat, hdiag_gx, ← hfx]; exact hr
    · intro hl; obtain ⟨b, hb⟩ := hFB_surj_L _ hl
      refine ⟨b * γ.val, ?_, by
        change carayolBetaPeriodMap f_x z_x (b * γ.val) = _; rw [← hΨ_gen b, hb, Ψ.apply_symm_apply]⟩
      change carayolDiagEmbE D (cmCompositum F d) (b * γ.val) * f_x.x.val ∈ ℳ
      have heq : carayolDiagEmbE D (cmCompositum F d) (b * γ.val) * f_x.x.val =
          carayolDiagEmbE D (cmCompositum F d) b * x_ad := by
        rw [hfx, ← hdiag_gx (b * γ.val), mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      rw [heq]; exact (hx_lat b).mp (hb ▸ hl)
  have hB_x'_eq : ∀ v₁ v₂, m_x.B v₁ v₂ = pkg.B_f n_x v₁ v₂ := latticeForm_apply_heq' hm_x_lat hm_x_B
  have h_riem : New.riemannForm (New.pullForm Ψ.symm.toContinuousLinearMap B_x) = New.riemannForm m_x.B := by
    refine LinearMap.ext₂ fun v₁ v₂ ↦ ?_
    change New.riemannForm B_x (Ψ.symm v₁) (Ψ.symm v₂) = New.riemannForm m_x.B v₁ v₂
    rw [hΨ_riem (Ψ.symm v₁) (Ψ.symm v₂), Ψ.apply_symm_apply, Ψ.apply_symm_apply]
    have hArch := carayolArchRiemann_pos_and_J_inv d e₀ pkg.P_pel.α.val (fun _ ↦ -1) (fun _ ↦ Or.inr rfl)
      (by simpa only [Complex.ofReal_neg, Complex.ofReal_one] using hpos₀)
      (fun τ hτ ↦ by simpa only [Complex.ofReal_neg, Complex.ofReal_one] using hpos_ram τ hτ) z_x
    have hJsymm (X Y) : carayolArchRiemann d e₀ pkg.P_pel.α.val Y (carayolJ τ₀ (fun _ ↦ -1) z_x X) =
        carayolArchRiemann d e₀ pkg.P_pel.α.val X (carayolJ τ₀ (fun _ ↦ -1) z_x Y) := by
      calc _ = carayolArchRiemann d e₀ pkg.P_pel.α.val (carayolJ τ₀ (fun _ ↦ -1) z_x Y)
              (carayolJ τ₀ (fun _ ↦ -1) z_x (carayolJ τ₀ (fun _ ↦ -1) z_x X)) := (hArch.2.1 _ _).symm
        _ = carayolArchRiemann d e₀ pkg.P_pel.α.val (carayolJ τ₀ (fun _ ↦ -1) z_x Y) (-X) := by
              rw [(carayolJ_sq_and_left_mul τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z_x X 0).1]
        _ = -carayolArchRiemann d e₀ pkg.P_pel.α.val (carayolJ τ₀ (fun _ ↦ -1) z_x Y) X := by
              simp only [carayolArchRiemann, Pi.neg_apply, conjTranspose_neg, mul_neg, neg_mul,
                Matrix.trace_neg, Complex.neg_re, Finset.sum_neg_distrib]; ring
        _ = _ := by rw [hArch.1, neg_neg]
    rw [New.riemannForm_def, hB_x'_eq, hB_x'_eq, pkg.hB n_x, pkg.hB n_x]
    dsimp only [carayolHermitianPair]; rw [hJsymm, hArch.1]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.I_im, Complex.I_re, zero_mul, add_zero, zero_add]
    field_simp [Real.pi_ne_zero]; ring
  have hΨ_cm (c : 𝓞 (cmCompositum F d)) (w : carayolTangentSpace F) :
      Ψ.symm (carayolCMActionLin τ₀ d z_x c w) =
        FB (algebraMap (cmCompositum F d) (carayolAlg D (cmCompositum F d)) (c : cmCompositum F d)) (Ψ.symm w) := by
    apply Ψ.injective; rw [Ψ.apply_symm_apply, hΨ_quat, Ψ.apply_symm_apply]
    exact carayolQuatActionFun_cm_eq e₀ z_x c w
  have h_char (l : carayolTangentSpace F) (hl : l ∈ m_x.uniformisation.lattice) : χ_x (Ψ.symm l) = m_x.χ l := by
    have h1 := carayol_thetaCoords_multiplier_eq x u hθ_x
      (FB (algebraMap (cmCompositum F d) (carayolAlg D (cmCompositum F d)) (carayolHalfInt F d : cmCompositum F d)))
      (hFB_E _) (Ψ.symm l) ((hlat_map l).mp hl)
    have h2 := carayol_thetaCoords_multiplier_eq x' m_x.uniformisation m_x.hasThetaCoords
      (carayolCMActionLin τ₀ d z_x (carayolHalfInt F d)).toContinuousLinearMap
      (fun w ↦ hcm_x (carayolHalfInt F d) w) l hl
    rw [h1, h2]
    have hriem_l : New.riemannForm B_x (FB (algebraMap (cmCompositum F d) (carayolAlg D (cmCompositum F d))
          (carayolHalfInt F d : cmCompositum F d)) (Ψ.symm l)) (Ψ.symm l) =
        New.riemannForm m_x.B (carayolCMActionLin τ₀ d z_x (carayolHalfInt F d) l) l := by
      rw [← hΨ_cm, ← h_riem]; rfl
    simp only [New.ThetaTori.canonicalMultiplier, LinearMap.coe_toContinuousLinearMap', hriem_l]
  obtain ⟨f, hf_add, hf_exp, hcls1⟩ := carayol_exists_hom_of_torusModel_and_unif
    (X := X_Y) m_x u hθ_x Ψ hlat_map h_riem h_char
  have hf_lin : New.IsLinear (R := 𝓞 (cmCompositum F d)) f :=
    { toIsAddMonHom := hf_add
      smul_id_comp := fun c ↦ (New.Variety.isSeparatingFamily_atGeneric_of_surjective
        m_x.uniformisation.surjective).hom_ext fun w ↦ by
          rw [Category.assoc, Category.assoc]; refine congrArg (_ ≫ ·) ?_
          rw [← Category.assoc, New.ModuleObj.comp_smul, Category.comp_id, (hcm_x c w).symm, hf_exp,
            New.ModuleObj.comp_smul, hf_exp, hΨ_cm, hFB_E] }
  have hpair : ∀ ⦃T : Over (Spec (CommRingCat.of ℂ))⦄ (u₁ u₂ : T ⟶ x'.groupScheme),
      x.lineBundle.picClass.pairing (u₁ ≫ f) (u₂ ≫ f) = x'.lineBundle.picClass.pairing u₁ u₂ := fun T u₁ u₂ ↦ by
    rw [← hcls1, New.Variety.pairing_comp]
  have hneg_sub (p q : carayolAdelicAlg D (cmCompositum F d)) : -p + q = -(p - q) :=
    carayolAdelicAlg_ext fun w ↦ by rw [RingHom.map_add, RingHom.map_neg, RingHom.map_neg, RingHom.map_sub]; abel
  have hlev_base (l : carayolLevelQuot 𝒪 d pkg.P_pel.α Q pkg.b N₁ pkg.r pkg.i_cut) :
      x'.levelPoints (l, 0) ≫ f = x.levelPoints (l, 0) := by
    have hl_eq : x'.levelPoints (l, 0) = m_x.uniformisation.expMap (carayolBetaPeriodMap f_x z_x (pkg.compat.y_g g_x l)) := by
      rw [hexp_x]; apply e_x.injective; change e_x (x'.levelPoints (l, 0)) = e_x (e_x.symm (L.e_Y n_x _))
      erw [CarayolThetaObject.levelPoints, e_x.apply_symm_apply, e_x.apply_symm_apply]
      apply L.h_gbc.pointEquiv.injective; apply Over.OverMorphism.ext
      have h0 : X_Y.levelPoints (l, 0) = L.h_gbc.pullSection (pkg.X.levelPoints l) := by
        change L.h_gbc.pullSection (pkg.X.levelPoints l) + ∑ j : Fin s, (0 : 𝓞 (cmCompositum F d)) • L.σ_extra j = _
        simp only [zero_smul, Finset.sum_const_zero, add_zero]
      rw [h0]
      change (CommaMorphism.left (toUnit (Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n_x)))) ≫
          (L.h_gbc.pullSection (pkg.X.levelPoints l)).left) ≫ L.toBaseAb.left =
        (L.e_Y n_x (carayolBetaPeriodMap f_x z_x (pkg.compat.y_g g_x l))).left ≫ L.toBaseAb.left
      rw [L.e_Y_toBaseAb, ← pkg.compat.hpt_eq n_x l, Category.assoc, L.h_gbc.pullSection_comp, ← Category.assoc]
      have hπ := L.hπ_pts n_x; simp only [eq_mp_eq_cast] at hπ
      simpa [← hπ] using congrArg CommaMorphism.left (pkg.hσ l n_x)
    rw [hl_eq, hf_exp]; change u.expMap (Ψ.symm (carayolBetaPeriodMap f_x z_x (pkg.compat.y_g g_x l))) = _
    rw [hpre_gen, ← hx_ad, ← hψ_x_base l]; apply congrArg ψ_x
    rw [QuotientAddGroup.eq, hdiag_gx, hneg_sub, ← hfx]; exact (ℳ).neg_mem (pkg.compat.hy_g_adelic g_x l)
  have hlev_extra (j : Fin s) : x'.levelPoints (0, Pi.single j 1) ≫ f = x.levelPoints (0, Pi.single j 1) := by
    have hj_eq : x'.levelPoints (0, Pi.single j 1) = m_x.uniformisation.expMap (carayolBetaPeriodMap f_x z_x (L.y_extra g_x j)) := by
      rw [hexp_x]; apply e_x.injective; change e_x (x'.levelPoints (0, Pi.single j 1)) = e_x (e_x.symm (L.e_Y n_x _))
      erw [CarayolThetaObject.levelPoints, e_x.apply_symm_apply, e_x.apply_symm_apply]
      apply L.h_gbc.pointEquiv.injective; apply Over.OverMorphism.ext
      have h1 : X_Y.levelPoints (0, Pi.single j 1) = L.σ_extra j := by
        change L.h_gbc.pullSection (pkg.X.levelPoints 0) +
          ∑ i : Fin s, (Pi.single j (1 : 𝓞 (cmCompositum F d)) : Fin s → 𝓞 (cmCompositum F d)) i • L.σ_extra i = _
        simp [Pi.single_apply]
      rw [h1]
      change (CommaMorphism.left (toUnit (Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n_x)))) ≫
          (L.σ_extra j).left) ≫ L.toBaseAb.left =
        (L.e_Y n_x (carayolBetaPeriodMap f_x z_x (L.y_extra g_x j))).left ≫ L.toBaseAb.left
      rw [L.e_Y_toBaseAb]; exact L.hσ_extra_pt j n_x
    rw [hj_eq, hf_exp]; change u.expMap (Ψ.symm (carayolBetaPeriodMap f_x z_x (L.y_extra g_x j))) = _
    rw [hpre_gen, ← hx_ad, ← hψ_x_extra j]; apply congrArg ψ_x
    rw [QuotientAddGroup.eq, hdiag_gx, hneg_sub, ← hfx]; exact (ℳ).neg_mem (L.hy_extra g_x j)
  have hlev (v : carayolLevelQuot 𝒪 d pkg.P_pel.α Q pkg.b N₁ pkg.r pkg.i_cut × (Fin s → 𝓞 (cmCompositum F d))) :
      x'.levelPoints v ≫ f = x.levelPoints v := by
    have hv : v = (v.1, 0) + ∑ j : Fin s, v.2 j • (0, Pi.single j 1) :=
      Prod.ext (by simp [Prod.fst_sum]) (funext fun k ↦ by simp [Prod.snd_sum, Pi.single_apply])
    let postF : (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ x'.groupScheme) →+
        (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ x.groupScheme) :=
      AddMonoidHom.mk' (· ≫ f) fun _ _ ↦ AddMonObj.add_comp _ _ _
    change postF (x'.levelPoints v) = x.levelPoints v
    rw [hv, map_add, map_add, map_add, map_sum, map_sum, map_sum]
    change x'.levelPoints (v.1, 0) ≫ f + ∑ j : Fin s, x'.levelPoints (v.2 j • (0, Pi.single j 1)) ≫ f = _
    rw [hlev_base v.1]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, hf_lin.smul_comp, hlev_extra j]
  have h1 := carayol_hasSpanningCoords_of_complex_torusModel m_x
  have h2 : x' ≫ (L.G_Y.base.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) (𝓡))) =
      x ≫ (L.G_Y.base.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) (𝓡))) := by
    rw [← Category.assoc, ← Category.assoc, L.h_over, hx_over]
  obtain ⟨hx_eq, hfam⟩ := carayol_eq_and_toFamily_of_hom_self (X := X_Y) h1 h2 f hpair hlev
  refine ⟨hx_eq, fun r ↦ ?_⟩
  have hψ_r : m_x.uniformisation.expMap (carayolBetaPeriodMap f_x z_x r) ≫ f =
      ψ_x (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) r * g_x.val.val)) := by
    rw [hf_exp]; change u.expMap (Ψ.symm (carayolBetaPeriodMap f_x z_x r)) = _
    rw [hpre_gen, ← hx_ad, hdiag_gx]
  rw [← hψ_r, Over.comp_left, Category.assoc, hfam, hexp_x]
  exact (congrArg CommaMorphism.left (New.IsGroupBaseChange.pointEquiv_apply _ _)).symm.trans
    (congrArg CommaMorphism.left (e_x.apply_symm_apply (L.e_Y n_x (carayolBetaPeriodMap f_x z_x r))))

/-- **Valuative-arc closed-point classification with full torsion match**: returns both the arc-level
and closed-point full torsion maps `(ψ_y, ψ_x)` and a model `n_x = (g_x, z_x)` such that
`L.G_Y.complexPts n_x = x` and `ψ_x (⟦diag r * g_x⟧)` maps to `L.e_Y n_x (carayolBetaPeriodMap f_x z_x r)`. -/
theorem carayol_exists_simil_model_of_arc_with_torsion (hF2 : 2 ≤ Module.finrank ℚ F)
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    {V : ValuationSubring ℂ} (n_b : carayolSimilAdelic D d × UpperHalfPlane)
    (y : letI := pkg.hfinJ; letI := pkg.hModI
      CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of V)))
    (hy_gen : New.ValuativeArc.genericPt (O := V) ≫ y = L.G_Y.complexPts (L.hκ_Y.symm.mp n_b))
    (φ : ResidueField V →+* ℂ)
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    (hx_over : (New.specMap (φ.comp (residue V)) ≫ y) ≫ L.G_Y.base.hom =
      Spec.map (CommRingCat.ofHom ((cmEmbAt F d τ₀).comp (𝓡).val))) :
    letI := pkg.hfinJ; letI := pkg.hModI
    let X_Y := L.toThetaFamily
    let x : CarayolThetaObject X_Y (Spec (CommRingCat.of ℂ)) := New.specMap (φ.comp (residue V)) ≫ y
    ∃ (ψ_y : (carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ) →+
        (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ CarayolThetaObject.groupScheme (X := X_Y) y))
      (ψ_x : (carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ) →+
        (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ CarayolThetaObject.groupScheme (X := X_Y) x))
      (n_x : carayolSimilAdelic D d × UpperHalfPlane),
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
      L.G_Y.complexPts (L.hκ_Y.symm.mp n_x) = x ∧
      ∀ r : carayolAlg D (cmCompositum F d),
        (ψ_x (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) r * n_x.1.val.val))).left ≫
          x.toFamily.left =
        (L.e_Y n_x (carayolBetaPeriodMap
          (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) n_x.1)
          n_x.2 r)).left := by
  let _ := pkg.hfinJ; let _ := pkg.hModI; let e₀ := Classical.choice hindef.1; let N₁ := pkg.r ^ 2 * pkg.N₀
  have hN₁_pos : 0 < N₁ := Nat.mul_pos (pow_pos (by have := pkg.hr3; omega) 2) pkg.hN₀_pos
  let X_Y := L.toThetaFamily
  let x : CarayolThetaObject X_Y (Spec (CommRingCat.of ℂ)) := New.specMap (φ.comp (residue V)) ≫ y
  obtain ⟨ψ_y, ψ_x, η_x, hψ_pull, hψ_y_gen, hψ_x_inj, hψ_x_cm, hψ_x_quat, hψ_x_base, hψ_x_extra, hψ_x_weil, -⟩ :=
    carayol_arc_fullTorsion_pullback_with_arc L n_b y hy_gen φ hα_unit
  let u : New.Uniformisation x.groupScheme (Fin (carayolAbelianDim F) → ℂ) :=
    Classical.choice (carayol_nonempty_uniformisation x)
  obtain ⟨B_x, χ_x, θ_x, hθ_x, hB_pos⟩ := carayol_exists_thetaCoords x u
  obtain ⟨FB, v₀, hFB_E, hFB_D, hFB_rat, hFB_inj, hFB_surj_L⟩ := carayol_exists_B_action_and_gen X_Y x u
  obtain ⟨x_ad, hx_ad, hx_lat⟩ :=
    carayol_lift_x_ad_of_fullTorsion L x u FB v₀ hFB_E hFB_D hFB_rat ψ_x hψ_x_inj hψ_x_cm hψ_x_quat
  obtain ⟨hweil, hE_ros⟩ :=
    carayol_riemannForm_weil_and_rosati L x u hθ_x FB v₀ hFB_rat hFB_surj_L ψ_x η_x x_ad
      hx_ad hx_lat hψ_x_weil
  let z₀ : UpperHalfPlane := ⟨Complex.I, by simp⟩
  have htrace := carayol_arc_cm_trace_eq L x hx_over u FB hFB_E hFB_D z₀
  obtain ⟨hpos₀, hpos_ram⟩ := carayol_pel_alpha_posDef pkg
  obtain ⟨hE_alt, hE_J⟩ := carayol_riemannForm_alt_and_J B_x hθ_x.isAppellHumbert.re_symm
  have _ := hθ_x.isAppellHumbert
  obtain ⟨β_big, w_big, g₀_big, Rτ_big, Φ_big, hβ_star, hβ_pos, hg₀_big, hRτ_big, hE_beta, hΦ_gen, hΦ_quat, hΦ_E⟩ :=
    carayol_complex_B_classify hindef 𝒪 d e₀ pkg.P_pel hpos₀ hpos_ram (Module.finrank_fin_fun ℂ)
      u.lattice FB B_x.riemannForm hE_alt hE_J hB_pos.riemannForm_pos
      (fun u₁ hu₁ u₂ hu₂ ↦ New.IsAppellHumbert.le_dualLattice (B := B_x) (χ := χ_x) hu₁ u₂ hu₂)
      hE_ros v₀ hFB_rat hFB_inj hFB_surj_L z₀ htrace
  obtain ⟨x_ad_u, hx_ad_u, hframe_x⟩ :=
    carayol_isCarayolFrameFor_of_weil hN₁_pos hβ_star (fun a₁ ↦ by
      have h1 := hweil a₁ 1; rw [hE_beta a₁ 1, map_one, one_mul] at h1; exact h1)
  obtain ⟨g_x, z_x, γ, Ψ, -, hg_val, hΨ_gen, hΨ_quat, hΨ_riem⟩ :=
    carayol_adjust_classify_to_simil hindef hF2 d e₀ pkg.P_pel hN₁_pos FB v₀ B_x.riemannForm
      β_big w_big g₀_big Rτ_big Φ_big hβ_pos hg₀_big hRτ_big hΦ_gen hΦ_quat hΦ_E x_ad_u hframe_x
  obtain ⟨hx_eq, hψ_match⟩ := carayol_arc_model_eq_of_frame L x hx_over u B_x χ_x θ_x hθ_x FB v₀ hFB_E hFB_surj_L
    ψ_x hψ_x_base hψ_x_extra x_ad hx_ad hx_lat x_ad_u hx_ad_u g_x z_x γ Ψ hg_val hΨ_gen hΨ_quat hΨ_riem
  exact ⟨ψ_y, ψ_x, (g_x, z_x), hψ_pull, hψ_y_gen, hψ_x_inj, hx_eq, hψ_match⟩

/-- **Valuative-arc closed-point classification**: every complex point `x` at the closed point of a
valuative arc `y : Spec V ⟶ L.G_Y.base.left` starting at `L.G_Y.complexPts n_b` and lying over
`cmEmbAt F d τ₀` equals `L.G_Y.complexPts (L.hκ_Y.symm.mp n_x)` for some `n_x = (g_x, z_x)`. -/
theorem carayol_exists_simil_model_of_arc (hF2 : 2 ≤ Module.finrank ℚ F)
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    {V : ValuationSubring ℂ} (n_b : carayolSimilAdelic D d × UpperHalfPlane)
    (y : letI := pkg.hfinJ; letI := pkg.hModI
      CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of V)))
    (hy_gen : New.ValuativeArc.genericPt (O := V) ≫ y = L.G_Y.complexPts (L.hκ_Y.symm.mp n_b))
    (φ : ResidueField V →+* ℂ)
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    (hx_over : (New.specMap (φ.comp (residue V)) ≫ y) ≫ L.G_Y.base.hom =
      Spec.map (CommRingCat.ofHom ((cmEmbAt F d τ₀).comp (𝓡).val))) :
    ∃ n_x : carayolSimilAdelic D d × UpperHalfPlane,
      L.G_Y.complexPts (L.hκ_Y.symm.mp n_x) = New.specMap (φ.comp (residue V)) ≫ y := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  obtain ⟨_, _, n_x, _, _, _, hx_eq, _⟩ :=
    carayol_exists_simil_model_of_arc_with_torsion hF2 L n_b y hy_gen φ hα_unit hx_over
  exact ⟨n_x, hx_eq⟩

end SimilModelOfArc

end Lib.HilbertGalois.Carayol
