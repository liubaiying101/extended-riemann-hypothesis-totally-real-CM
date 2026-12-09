module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPt
public import Lib.HilbertGalois.Carayol.CarayolSimilCongruenceAux
public import Lib.HilbertGalois.Carayol.CarayolSpanningCoordsAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoAdelicTop
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisSurjAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisSurjQuat
import Lib.HilbertGalois.Carayol.CarayolKugaSatoIsog
import Lib.HilbertGalois.Carayol.CarayolKugaSatoTorusModel
import Lib.HilbertGalois.Carayol.CarayolSimilCurveConverseAux
import TauCeti.FieldTheory.Galois.Complex

/-! # Arc Isogeny Orbit Extraction (`carayol_arc_isog_extract_simil`). -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane IsLocalRing
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section ArcIsogExtract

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

private lemma latticeForm_apply_heq'' {V : Type} [New.FinComplexSpace V]
    {L₁ L₂ : Submodule ℤ V} (hL : L₁ = L₂)
    {B₁ : New.ThetaTori.LatticeForm L₁} {B₂ : New.ThetaTori.LatticeForm L₂}
    (hB : HEq B₁ B₂) (u v : V) : B₁ u v = B₂ u v := by
  subst hL; cases eq_of_heq hB; rfl

/-- Given two arc-classified closed points `x₀ = L.G_Y.complexPts n₀` and `x₁ = L.G_Y.complexPts n₁`
joined by a polarized isogeny `χ : y₀ ⟶ y₁` for `h` (`u * h ∈ ℳ`, scale `μ > 0`), extracts
`γ ∈ carayolSimilRatPos D d` satisfying `γ • z₀ = z₁`, `ι γ * (g₀ * h) = g₁`, and matching the
closed-point pullback `ψ : x₀ ⟶ x₁` on all marked vectors. -/
theorem carayol_arc_isog_extract_simil (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    {V : ValuationSubring ℂ} (φ : ResidueField V →+* ℂ)
    (g_b h : carayolSimilAdelic D d)
    (hh_stab : ∀ u ∈ ℳ, u * h.val.val ∈ ℳ)
    {μ : ℕ} (hμ_pos : 0 < μ) (hμ_scale : carayolSimilScaleVal h = (μ : ℚ))
    (z_b : UpperHalfPlane)
    (y₀ y₁ : letI := pkg.hfinJ; letI := pkg.hModI
      CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of V)))
    (hy₀_gen : New.ValuativeArc.genericPt (O := V) ≫ y₀ =
      L.G_Y.complexPts (L.hκ_Y.symm.mp (g_b, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) g_b z_b)))
    (hy₁_gen : New.ValuativeArc.genericPt (O := V) ≫ y₁ =
      L.G_Y.complexPts (L.hκ_Y.symm.mp (g_b * h, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) (g_b * h) z_b))) :
    letI := pkg.hfinJ; letI := pkg.hModI
    let X_Y := L.toThetaFamily
    let e₀ := Classical.choice hindef.1
    let x₀ : CarayolThetaObject X_Y (Spec (CommRingCat.of ℂ)) := New.specMap (φ.comp (residue V)) ≫ y₀
    let x₁ : CarayolThetaObject X_Y (Spec (CommRingCat.of ℂ)) := New.specMap (φ.comp (residue V)) ≫ y₁
    ∀ (ψ_y₀ : (carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ) →+ (𝟙_ _ ⟶ y₀.groupScheme))
      (ψ_x₀ : (carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ) →+ (𝟙_ _ ⟶ x₀.groupScheme))
      (g₀ : carayolSimilAdelic D d) (z₀ : UpperHalfPlane)
      (ψ_y₁ : (carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ) →+ (𝟙_ _ ⟶ y₁.groupScheme))
      (ψ_x₁ : (carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ) →+ (𝟙_ _ ⟶ x₁.groupScheme))
      (g₁ : carayolSimilAdelic D d) (z₁ : UpperHalfPlane),
      (∀ u, (ψ_x₀ u).left ≫ (y₀.pullbackMap (x₀ := x₀) rfl).left =
        New.specMap (φ.comp (residue V)) ≫ (ψ_y₀ u).left) →
      (∀ u, (ψ_x₁ u).left ≫ (y₁.pullbackMap (x₀ := x₁) rfl).left =
        New.specMap (φ.comp (residue V)) ≫ (ψ_y₁ u).left) →
      (∀ (u : carayolAdelicAlg D (cmCompositum F d)) (q₀ : carayolAlg D (cmCompositum F d)),
        carayolDiagEmbE D (cmCompositum F d) q₀ * (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g_b).x.val - u ∈ ℳ →
        ((carayolPullbackMapBC (X := X_Y) hy₀_gen).pullSection (ψ_y₀ (QuotientAddGroup.mk u))).left ≫
          (CarayolThetaObject.toFamily (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp (g_b, carayolCanonZ hindef d (e₀ := e₀) g_b z_b)))).left =
          (L.e_Y (g_b, carayolCanonZ hindef d (e₀ := e₀) g_b z_b) (carayolBetaPeriodMap (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g_b) (carayolCanonZ hindef d (e₀ := e₀) g_b z_b) q₀)).left) →
      (∀ (u : carayolAdelicAlg D (cmCompositum F d)) (q₀ : carayolAlg D (cmCompositum F d)),
        carayolDiagEmbE D (cmCompositum F d) q₀ * (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) (g_b * h)).x.val - u ∈ ℳ →
        ((carayolPullbackMapBC (X := X_Y) hy₁_gen).pullSection (ψ_y₁ (QuotientAddGroup.mk u))).left ≫
          (CarayolThetaObject.toFamily (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp (g_b * h, carayolCanonZ hindef d (e₀ := e₀) (g_b * h) z_b)))).left =
          (L.e_Y (g_b * h, carayolCanonZ hindef d (e₀ := e₀) (g_b * h) z_b) (carayolBetaPeriodMap (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) (g_b * h)) (carayolCanonZ hindef d (e₀ := e₀) (g_b * h) z_b) q₀)).left) →
      Function.Injective ψ_x₁ →
      L.G_Y.complexPts (L.hκ_Y.symm.mp (g₀, carayolCanonZ hindef d (e₀ := e₀) g₀ z₀)) = x₀ →
      L.G_Y.complexPts (L.hκ_Y.symm.mp (g₁, carayolCanonZ hindef d (e₀ := e₀) g₁ z₁)) = x₁ →
      (∀ r : carayolAlg D (cmCompositum F d),
        (ψ_x₀ (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) r * g₀.val.val))).left ≫ x₀.toFamily.left =
          (L.e_Y (g₀, carayolCanonZ hindef d (e₀ := e₀) g₀ z₀) (carayolBetaPeriodMap (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₀) (carayolCanonZ hindef d (e₀ := e₀) g₀ z₀) r)).left) →
      (∀ r : carayolAlg D (cmCompositum F d),
        (ψ_x₁ (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) r * g₁.val.val))).left ≫ x₁.toFamily.left =
          (L.e_Y (g₁, carayolCanonZ hindef d (e₀ := e₀) g₁ z₁) (carayolBetaPeriodMap (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₁) (carayolCanonZ hindef d (e₀ := e₀) g₁ z₁) r)).left) →
      ∃ (χ : CarayolPolarizedIsogeny (X := X_Y) y₀ y₁) (ψ : x₀.groupScheme ⟶ x₁.groupScheme)
        (γ : carayolSimilRatPos D d),
        (∀ s, (carayol_isGroupBaseChange_pullbackMap (X := X_Y) (x := y₀) (x₀ := x₀) rfl).pullSection s ≫ ψ =
          (carayol_isGroupBaseChange_pullbackMap (X := X_Y) (x := y₁) (x₀ := x₁) rfl).pullSection (s ≫ χ.hom)) ∧
        (∀ u : carayolTangentSpace F,
          ∀ s₀ : 𝟙_ _ ⟶ y₀.groupScheme, ∀ s₁ : 𝟙_ _ ⟶ y₁.groupScheme,
            (carayolPullbackMapBC (X := X_Y) hy₀_gen).pullSection s₀ =
              ((CarayolThetaObject.isGroupBaseChange (X := X_Y) _).pointEquiv (T := 𝟙_ _)).symm
                (L.e_Y (g_b, carayolCanonZ hindef d (e₀ := e₀) g_b z_b) (carayolCanonTorusIso hindef hindef.1 d g_b z_b u)) →
            (carayolPullbackMapBC (X := X_Y) hy₁_gen).pullSection s₁ =
              ((CarayolThetaObject.isGroupBaseChange (X := X_Y) _).pointEquiv (T := 𝟙_ _)).symm
                (L.e_Y (g_b * h, carayolCanonZ hindef d (e₀ := e₀) (g_b * h) z_b) (carayolCanonTorusIso hindef hindef.1 d (g_b * h) z_b u)) →
            s₀ ≫ χ.hom = s₁) ∧
        carayolSimilActUHP τ₀ hindef.1 γ z₀ = z₁ ∧
        carayolSimilDiagEmb γ * (g₀ * h) = g₁ ∧
        ∀ (u : carayolTangentSpace F) (sx₀ : 𝟙_ _ ⟶ x₀.groupScheme),
          sx₀.left ≫ x₀.toFamily.left = (L.e_Y (g₀, carayolCanonZ hindef d (e₀ := e₀) g₀ z₀) (carayolCanonTorusIso hindef hindef.1 d g₀ z₀ u)).left →
          (sx₀ ≫ ψ).left ≫ x₁.toFamily.left =
            (L.e_Y (g₁, carayolCanonZ hindef d (e₀ := e₀) g₁ z₁)
              (carayolCanonTorusIso hindef hindef.1 d g₁ z₁ (carayolCanonRightMul hindef hindef.1 d γ z₀ u))).left := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let E := cmCompositum F d; let B := carayolAlg D E
  intro X_Y e₀ x₀ x₁ ψ_y₀ ψ_x₀ g₀ z₀ ψ_y₁ ψ_x₁ g₁ z₁ hpull₀ hpull₁ hy₀_t hy₁_t hψ₁_inj hx₀_eq hx₁_eq hmatch₀ hmatch₁
  let n₀ := (g₀, carayolCanonZ hindef d (e₀ := e₀) g₀ z₀); let n₁ := (g₁, carayolCanonZ hindef d (e₀ := e₀) g₁ z₁)
  let f₀ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₀; let f₁ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₁
  obtain ⟨m_y₀, m_y₁, χ, hχ_mult, hm_y₀, hm_y₁, hχ_exp, hχ_quat⟩ :=
    carayol_exists_polarizedIsogeny_of_stab L g_b h hh_stab hμ_pos hμ_scale z_b y₀ y₁ hy₀_gen hy₁_gen
  obtain ⟨ψ, hψ_lin, hψ_cls, hψ_sec, hψ_quat, -⟩ := carayol_pullback_isog_complex (X := X_Y) φ χ hχ_quat
  rw [hχ_mult] at hψ_cls
  have h_inj_gen {y : CarayolThetaObject X_Y (Spec (CommRingCat.of V))}
      {x : CarayolThetaObject X_Y (Spec (CommRingCat.of ℂ))} (hgen : New.ValuativeArc.genericPt (O := V) ≫ y = x) :
      Function.Injective (carayolPullbackMapBC (X := X_Y) hgen).pullSection :=
    ((carayolPullbackMapBC (X := X_Y) hgen).pointEquiv.symm.bijective.comp New.bijective_restrict_genericPt).1
  have hχ_s : ∀ u : carayolTangentSpace F, ∀ s₀ : 𝟙_ _ ⟶ y₀.groupScheme, ∀ s₁ : 𝟙_ _ ⟶ y₁.groupScheme,
      (carayolPullbackMapBC (X := X_Y) hy₀_gen).pullSection s₀ =
        ((CarayolThetaObject.isGroupBaseChange (X := X_Y) _).pointEquiv (T := 𝟙_ _)).symm
          (L.e_Y (g_b, carayolCanonZ hindef d (e₀ := e₀) g_b z_b) (carayolCanonTorusIso hindef hindef.1 d g_b z_b u)) →
      (carayolPullbackMapBC (X := X_Y) hy₁_gen).pullSection s₁ =
        ((CarayolThetaObject.isGroupBaseChange (X := X_Y) _).pointEquiv (T := 𝟙_ _)).symm
          (L.e_Y (g_b * h, carayolCanonZ hindef d (e₀ := e₀) (g_b * h) z_b) (carayolCanonTorusIso hindef hindef.1 d (g_b * h) z_b u)) →
      s₀ ≫ χ.hom = s₁ := fun u s₀ s₁ hs₀ hs₁ ↦ by
    have hs₀_eq : s₀ = m_y₀.uniformisation.expMap (carayolCanonTorusIso hindef hindef.1 d g_b z_b u) :=
      h_inj_gen hy₀_gen (hs₀.trans (hm_y₀ _).symm)
    have hs₁_eq : s₁ = m_y₁.uniformisation.expMap (carayolCanonTorusIso hindef hindef.1 d (g_b * h) z_b u) :=
      h_inj_gen hy₁_gen (hs₁.trans (hm_y₁ _).symm)
    rw [hs₀_eq, hs₁_eq, hχ_exp]
    have hcomp := carayolSimilTorusIso_comp_canonTorusIso hindef hindef.1 d g_b (g_b * h) 1 z_b u
    rw [carayolSimilActUHP_one τ₀ hindef.1 d z_b, carayolCanonRightMul_one] at hcomp
    rw [hcomp]
  have hψ_tors (u : carayolAdelicAlg D E) :
      ψ_x₀ (QuotientAddGroup.mk u) ≫ ψ = ψ_x₁ (QuotientAddGroup.mk (u * h.val.val)) := by
    let fb := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g_b
    let fbh := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) (g_b * h)
    obtain ⟨q₀, hq₀⟩ := exists_carayol_adelic_approx 𝒪 d pkg.P_pel.α Q pkg.b fb u
    have hq₀' : carayolDiagEmbE D E q₀ * fbh.x.val - u * h.val.val ∈ ℳ := by
      have heq : carayolDiagEmbE D E q₀ * fbh.x.val - u * h.val.val =
          (carayolDiagEmbE D E q₀ * fb.x.val - u) * h.val.val := by
        refine carayolAdelicAlg_ext fun w ↦ ?_
        have hfx : fbh.x.val = fb.x.val * h.val.val := by
          dsimp only [fb, fbh, carayolSignedFrameMulSimil]; rw [Units.val_mul, Units.val_mul]
          exact (mul_assoc (carayolSignedFrameOne hindef d e₀).x.val g_b.val.val h.val.val).symm
        rw [hfx]
        simp only [RingHom.map_sub, RingHom.map_mul, sub_mul, mul_assoc]
      rw [heq]; exact hh_stab _ hq₀
    have hpull₀' (w : carayolAdelicAlg D E ⧸ ℳ) :
        ψ_x₀ w = (carayol_isGroupBaseChange_pullbackMap (X := X_Y) (x := y₀) (x₀ := x₀) rfl).pullSection (ψ_y₀ w) :=
      ((carayol_isGroupBaseChange_pullbackMap (X := X_Y) (x := y₀) (x₀ := x₀) rfl).pointEquiv (T := 𝟙_ _)).injective <|
        Over.OverMorphism.ext <| (hpull₀ w).trans ((carayol_isGroupBaseChange_pullbackMap (X := X_Y) (x := y₀) (x₀ := x₀) rfl).pullSection_comp (ψ_y₀ w)).symm
    have hpull₁' (w : carayolAdelicAlg D E ⧸ ℳ) :
        ψ_x₁ w = (carayol_isGroupBaseChange_pullbackMap (X := X_Y) (x := y₁) (x₀ := x₁) rfl).pullSection (ψ_y₁ w) :=
      ((carayol_isGroupBaseChange_pullbackMap (X := X_Y) (x := y₁) (x₀ := x₁) rfl).pointEquiv (T := 𝟙_ _)).injective <|
        Over.OverMorphism.ext <| (hpull₁ w).trans ((carayol_isGroupBaseChange_pullbackMap (X := X_Y) (x := y₁) (x₀ := x₁) rfl).pullSection_comp (ψ_y₁ w)).symm
    rw [hpull₀', hpull₁', hψ_sec]; refine congrArg _ ?_
    have hy0_eq : ψ_y₀ (QuotientAddGroup.mk u) =
        m_y₀.uniformisation.expMap (carayolBetaPeriodMap fb (carayolCanonZ hindef d (e₀ := e₀) g_b z_b) q₀) := by
      apply h_inj_gen hy₀_gen; apply ((CarayolThetaObject.isGroupBaseChange (X := X_Y) _).pointEquiv (T := 𝟙_ _)).injective
      apply Over.OverMorphism.ext; rw [hm_y₀]
      exact (hy₀_t u q₀ hq₀).trans (congrArg CommaMorphism.left
        (((CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp (g_b, carayolCanonZ hindef d (e₀ := e₀) g_b z_b)))).pointEquiv (T := 𝟙_ (Over (Spec (CommRingCat.of ℂ))))).apply_symm_apply _)).symm
    have hy1_eq : ψ_y₁ (QuotientAddGroup.mk (u * h.val.val)) =
        m_y₁.uniformisation.expMap (carayolBetaPeriodMap fbh (carayolCanonZ hindef d (e₀ := e₀) (g_b * h) z_b) q₀) := by
      apply h_inj_gen hy₁_gen; apply ((CarayolThetaObject.isGroupBaseChange (X := X_Y) _).pointEquiv (T := 𝟙_ _)).injective
      apply Over.OverMorphism.ext; rw [hm_y₁]
      exact (hy₁_t (u * h.val.val) q₀ hq₀').trans (congrArg CommaMorphism.left
        (((CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp (g_b * h, carayolCanonZ hindef d (e₀ := e₀) (g_b * h) z_b)))).pointEquiv (T := 𝟙_ (Over (Spec (CommRingCat.of ℂ))))).apply_symm_apply _)).symm
    rw [hy0_eq, hy1_eq, hχ_exp]
    have hmap := carayolSimilTorusIso_betaPeriodMap hindef hindef.1 d g_b (g_b * h) 1 z_b q₀
    dsimp only at hmap
    have hq1 : q₀ * ((1 : carayolSimilRatPos D d).1⁻¹ : Bˣ).val = q₀ := by
      rw [show (1 : carayolSimilRatPos D d).1 = 1 from rfl, inv_one, Units.val_one, mul_one]
    rw [carayolSimilActUHP_one τ₀ hindef.1 d z_b, hq1] at hmap
    rw [hmap]
  -- Now transport `ψ` onto `L.G_Y.complexPts n₀` and `L.G_Y.complexPts n₁` via `subst` inside a local block!
  have hmain : ∀ (x₀' x₁' : CarayolThetaObject X_Y (Spec (CommRingCat.of ℂ)))
      (heq₀ : L.G_Y.complexPts (L.hκ_Y.symm.mp n₀) = x₀')
      (heq₁ : L.G_Y.complexPts (L.hκ_Y.symm.mp n₁) = x₁')
      (ψ' : x₀'.groupScheme ⟶ x₁'.groupScheme) [New.IsLinear (R := 𝓞 E) ψ']
      (hcls' : x₁'.lineBundle.picClass.pull ψ'.left = μ • x₀'.lineBundle.picClass)
      (hquat' : ∀ q : 𝒪.carrier, x₀'.quatAct q ≫ ψ' = ψ' ≫ x₁'.quatAct q)
      (ψx₀' : (carayolAdelicAlg D E ⧸ ℳ) →+ (𝟙_ _ ⟶ x₀'.groupScheme))
      (ψx₁' : (carayolAdelicAlg D E ⧸ ℳ) →+ (𝟙_ _ ⟶ x₁'.groupScheme))
      (hinj₁' : Function.Injective ψx₁')
      (htors' : ∀ u, ψx₀' (QuotientAddGroup.mk u) ≫ ψ' = ψx₁' (QuotientAddGroup.mk (u * h.val.val)))
      (hm₀' : ∀ r : B, (ψx₀' (QuotientAddGroup.mk (carayolDiagEmbE D E r * g₀.val.val))).left ≫ x₀'.toFamily.left =
        (L.e_Y n₀ (carayolBetaPeriodMap f₀ n₀.2 r)).left)
      (hm₁' : ∀ r : B, (ψx₁' (QuotientAddGroup.mk (carayolDiagEmbE D E r * g₁.val.val))).left ≫ x₁'.toFamily.left =
        (L.e_Y n₁ (carayolBetaPeriodMap f₁ n₁.2 r)).left),
      ∃ γ : carayolSimilRatPos D d,
        carayolSimilActUHP τ₀ hindef.1 γ z₀ = z₁ ∧
        carayolSimilDiagEmb γ * (g₀ * h) = g₁ ∧
        ∀ (u : carayolTangentSpace F) (sx₀ : 𝟙_ _ ⟶ x₀'.groupScheme),
          sx₀.left ≫ x₀'.toFamily.left = (L.e_Y n₀ (carayolCanonTorusIso hindef hindef.1 d g₀ z₀ u)).left →
          (sx₀ ≫ ψ').left ≫ x₁'.toFamily.left =
            (L.e_Y n₁ (carayolCanonTorusIso hindef hindef.1 d g₁ z₁ (carayolCanonRightMul hindef hindef.1 d γ z₀ u))).left := by
    rintro _ _ rfl rfl ψ' hlin' hcls' hquat' ψx₀' ψx₁' hinj₁' htors' hm₀' hm₁'
    obtain ⟨m₀, hm₀⟩ := carayolLevelCover_torusModel_complex L n₀
    obtain ⟨m₁, hm₁⟩ := carayolLevelCover_torusModel_complex L n₁
    have hm₀_exp := hm₀.1; have hm₀_lat := hm₀.2.1; have hm₀_B := hm₀.2.2.1
    have hm₁_exp := hm₁.1; have hm₁_lat := hm₁.2.1; have hm₁_B := hm₁.2.2.1
    obtain ⟨Ψ, hΨ_exp, hΨ_riem⟩ := carayol_isog_lift_complex (X := X_Y) m₀ m₁ ψ' hμ_pos hcls'
    have hB₀_eq := latticeForm_apply_heq'' hm₀_lat hm₀_B
    have hB₁_eq := latticeForm_apply_heq'' hm₁_lat hm₁_B
    have hΨ_riem_pkg (u v : carayolTangentSpace F) :
        (pkg.B_f n₁).riemannForm (Ψ u) (Ψ v) = (μ : ℝ) * (pkg.B_f n₀).riemannForm u v := by
      have hr := hΨ_riem u v
      change ((m₁.B (Ψ u) (Ψ v) - m₁.B (Ψ v) (Ψ u)).im / (2 * Real.pi)) =
        (μ : ℝ) * ((m₀.B u v - m₀.B v u).im / (2 * Real.pi)) at hr
      simpa [New.riemannForm, hB₀_eq, hB₁_eq] using hr
    have hm_exp_eq (n : carayolSimilAdelic D d × UpperHalfPlane)
        (m : CarayolTorusModel (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n)))
        (hm_e : m.uniformisation.expMap = ((CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n))).pointEquiv (T := 𝟙_ (Over (Spec (CommRingCat.of ℂ))))).symm.toAddEquiv.toAddMonoidHom.comp (L.e_Y n))
        (v : carayolTangentSpace F) :
        (m.uniformisation.expMap v).left ≫ (CarayolThetaObject.toFamily (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n))).left =
          (L.e_Y n v).left := by
      rw [hm_e]
      exact (congrArg CommaMorphism.left (New.IsGroupBaseChange.pointEquiv_apply _ _)).symm.trans
        (congrArg CommaMorphism.left (((CarayolThetaObject.isGroupBaseChange (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n))).pointEquiv (T := 𝟙_ (Over (Spec (CommRingCat.of ℂ))))).apply_symm_apply (L.e_Y n v)))
    have hsec_eq {n : carayolSimilAdelic D d × UpperHalfPlane}
        {s₁ s₂ : 𝟙_ _ ⟶ CarayolThetaObject.groupScheme (X := X_Y) (L.G_Y.complexPts (L.hκ_Y.symm.mp n))}
        (h : s₁.left ≫ (CarayolThetaObject.toFamily (X := X_Y) _).left =
             s₂.left ≫ (CarayolThetaObject.toFamily (X := X_Y) _).left) : s₁ = s₂ :=
      ((CarayolThetaObject.isGroupBaseChange (X := X_Y) _).pointEquiv (T := 𝟙_ _)).injective (Over.OverMorphism.ext h)
    have hψ₀_exp (r : B) : ψx₀' ⟦carayolDiagEmbE D E r * g₀.val.val⟧ = m₀.uniformisation.expMap (carayolBetaPeriodMap f₀ n₀.2 r) :=
      hsec_eq ((hm₀' r).trans (hm_exp_eq n₀ m₀ hm₀_exp _).symm)
    have hψ₁_exp (r : B) : ψx₁' ⟦carayolDiagEmbE D E r * g₁.val.val⟧ = m₁.uniformisation.expMap (carayolBetaPeriodMap f₁ n₁.2 r) :=
      hsec_eq ((hm₁' r).trans (hm_exp_eq n₁ m₁ hm₁_exp _).symm)
    have hΨ_quat := carayol_isog_lift_quat_comm L n₀ n₁ m₀ m₁ (hm_exp_eq n₀ m₀ hm₀_exp) (hm_exp_eq n₁ m₁ hm₁_exp) ψ' hquat' Ψ hΨ_exp
    let Φ_h := carayolSimilTorusIso hindef hindef.1 d g₀ (g₀ * h) 1 z₀
    let Φ_iso : carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F := Φ_h.symm.trans Ψ
    let w₀' := carayolCanonZ hindef d (e₀ := e₀) (g₀ * h) z₀
    let f₀h := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) (g₀ * h)
    have hΦ_h_beta (r : B) : Φ_h (carayolBetaPeriodMap f₀ n₀.2 r) = carayolBetaPeriodMap f₀h w₀' r := by
      have h1 := carayolSimilTorusIso_betaPeriodMap hindef hindef.1 d g₀ (g₀ * h) 1 z₀ r
      dsimp only at h1; rw [carayolSimilActUHP_one τ₀ hindef.1 d z₀] at h1
      simpa [show (1 : carayolSimilRatPos D d).1 = 1 from rfl] using h1
    have hΦ_iso_exp (r : B) : m₁.uniformisation.expMap (Φ_iso (carayolBetaPeriodMap f₀h w₀' r)) =
        ψx₁' ⟦carayolDiagEmbE D E r * (g₀ * h).val.val⟧ := by
      have hsym : Φ_h.symm (carayolBetaPeriodMap f₀h w₀' r) = carayolBetaPeriodMap f₀ n₀.2 r :=
        Φ_h.injective (by rw [Φ_h.apply_symm_apply, hΦ_h_beta])
      change m₁.uniformisation.expMap (Ψ (Φ_h.symm (carayolBetaPeriodMap f₀h w₀' r))) = _
      rw [hsym, ← hΨ_exp, ← hψ₀_exp, htors']
      exact congrArg ψx₁' (congrArg QuotientAddGroup.mk <| carayolAdelicAlg_ext fun w ↦ by
        simp only [Subgroup.coe_mul, Units.val_mul, RingHom.map_mul, mul_assoc])
    have hΦ_iso_L (u : carayolTangentSpace F) :
        u ∈ carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b f₀h w₀' ↔
          Φ_iso u ∈ carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b f₁ n₁.2 := by
      have hL_eq (f : CarayolSignedFrame d e₀) (w : UpperHalfPlane) :
          carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b f w =
            (carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b f.x).map ((carayolBetaPeriodLin' hindef d f w).restrictScalars ℤ) := by
        dsimp [carayolBetaPeriodLattice]
        rw [show carayolBetaPeriodMap f w = ⇑((carayolBetaPeriodLin' hindef d f w).restrictScalars ℤ) from rfl,
          ← Submodule.map_span, Submodule.span_eq]
      have hL_rat (r : B) :
          Φ_iso (carayolBetaPeriodMap f₀h w₀' r) ∈ carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b f₁ n₁.2 ↔
            r ∈ carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b f₀h.x := by
        rw [← hm₁_lat, m₁.uniformisation.eq_zero_iff, hΦ_iso_exp r,
          show (0 : 𝟙_ _ ⟶ _) = ψx₁' 0 from (map_zero ψx₁').symm, hinj₁'.eq_iff, QuotientAddGroup.eq_zero_iff]
        have hf0h : f₀h.x.val = (g₀ * h).val.val := by
          dsimp only [f₀h, carayolSignedFrameMulSimil]; rw [Units.val_mul]; exact one_mul _
        change carayolDiagEmbE D E r * (g₀ * h).val.val ∈ ℳ ↔ carayolDiagEmbE D E r * f₀h.x.val ∈ ℳ
        rw [hf0h]
      refine ⟨fun hu ↦ by rw [hL_eq, Submodule.mem_map] at hu; obtain ⟨r, hr, rfl⟩ := hu; exact (hL_rat r).mpr hr,
        fun hu ↦ ?_⟩
      let v := Φ_h.symm u
      have hΨv : Ψ v ∈ m₁.uniformisation.lattice := hm₁_lat ▸ hu
      have hdual : (μ : ℤ) • v ∈ (pkg.B_f n₀).dualLattice := fun l hl ↦ by
        have hl' : Ψ l ∈ m₁.uniformisation.lattice := by
          rw [m₁.uniformisation.eq_zero_iff, ← hΨ_exp, (m₀.uniformisation.eq_zero_iff l).mp (hm₀_lat ▸ hl),
            AddMonObj.zero_comp]
        obtain ⟨k, hk⟩ := m₁.hasThetaCoords.isAppellHumbert.le_dualLattice hΨv (Ψ l) hl'
        refine ⟨k, ?_⟩
        have hr := hΨ_riem_pkg v l
        have hm1 : (pkg.B_f n₁).riemannForm (Ψ v) (Ψ l) = m₁.B.riemannForm (Ψ v) (Ψ l) := by
          simp [New.riemannForm, hB₁_eq]
        rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_natCast, ← hr, hm1, hk]
      have _ : Finite (CarayolDualTorsion (pkg.B_f n₀)) := Finite.of_equiv _ (pkg.eT n₀).symm.toEquiv
      let D₀ : ℕ := Nat.card (CarayolDualTorsion (pkg.B_f n₀))
      have hD₀_pos : 0 < D₀ := Nat.card_pos
      have hDv : (D₀ * μ : ℕ) • v ∈ carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b f₀ n₀.2 := by
        have hq : D₀ • (QuotientAddGroup.mk ⟨(μ : ℤ) • v, hdual⟩ : CarayolDualTorsion (pkg.B_f n₀)) = 0 := by
          obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard (QuotientAddGroup.mk ⟨(μ : ℤ) • v, hdual⟩ : CarayolDualTorsion (pkg.B_f n₀))
          rw [show D₀ = Nat.card (CarayolDualTorsion (pkg.B_f n₀)) from rfl, hk, mul_nsmul,
            addOrderOf_nsmul_eq_zero, smul_zero]
        rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hq
        change D₀ • (μ : ℤ) • v ∈ carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b f₀ n₀.2 at hq
        rwa [natCast_zsmul, ← mul_nsmul, mul_comm] at hq
      rw [hL_eq, Submodule.mem_map] at hDv; obtain ⟨y, _, hy⟩ := hDv
      let r : B := ((D₀ * μ : ℕ) : ℚ)⁻¹ • y
      have hv_eq : v = carayolBetaPeriodMap f₀ n₀.2 r := by
        have hns : (D₀ * μ : ℕ) • v = (D₀ * μ : ℕ) • carayolBetaPeriodMap f₀ n₀.2 r := by
          rw [← hy]; change carayolBetaPeriodLin' hindef d f₀ n₀.2 y = (D₀ * μ : ℕ) • carayolBetaPeriodLin' hindef d f₀ n₀.2 r
          rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.mul_pos hD₀_pos hμ_pos).ne'), one_smul]
        exact smul_right_injective (M := carayolTangentSpace F) (r := ((D₀ * μ : ℕ) : ℝ))
          (Nat.cast_ne_zero.mpr (Nat.mul_pos hD₀_pos hμ_pos).ne')
          (by dsimp only; rw [Nat.cast_smul_eq_nsmul ℝ, Nat.cast_smul_eq_nsmul ℝ]; exact hns)
      have hu_eq : u = carayolBetaPeriodMap f₀h w₀' r := by
        rw [← Φ_h.apply_symm_apply u]; change Φ_h v = _; rw [hv_eq, hΦ_h_beta]
      rw [hu_eq] at hu ⊢; exact Submodule.subset_span ⟨r, (hL_rat r).mp hu, rfl⟩
    have hΦ_iso_quat (q : B) (u : carayolTangentSpace F) :
        Φ_iso (carayolQuatActionFun d e₀ w₀' q u) = carayolQuatActionFun d e₀ n₁.2 q (Φ_iso u) := by
      have hq_h : Φ_h.symm (carayolQuatActionFun d e₀ w₀' q u) = carayolQuatActionFun d e₀ n₀.2 q (Φ_h.symm u) :=
        Φ_h.injective (by
          rw [Φ_h.apply_symm_apply]
          have h1 := carayolSimilTorusIso_quat hindef hindef.1 d g₀ (g₀ * h) 1 z₀ q (Φ_h.symm u)
          rw [carayolSimilActUHP_one τ₀ hindef.1 d z₀] at h1
          exact (h1.trans (by rw [Φ_h.apply_symm_apply])).symm)
      change Ψ (Φ_h.symm (carayolQuatActionFun d e₀ w₀' q u)) = _; rw [hq_h, hΨ_quat q]; rfl
    have hΦ_iso_riem (u v : carayolTangentSpace F) :
        (carayolHermitianPair d e₀ pkg.P_pel.α.val (fun _ ↦ -1) (pkg.r ^ 2 * pkg.N₀) n₁.2 (Φ_iso u) (Φ_iso v) -
          carayolHermitianPair d e₀ pkg.P_pel.α.val (fun _ ↦ -1) (pkg.r ^ 2 * pkg.N₀) n₁.2 (Φ_iso v) (Φ_iso u)).im =
        (carayolHermitianPair d e₀ pkg.P_pel.α.val (fun _ ↦ -1) (pkg.r ^ 2 * pkg.N₀) w₀' u v -
          carayolHermitianPair d e₀ pkg.P_pel.α.val (fun _ ↦ -1) (pkg.r ^ 2 * pkg.N₀) w₀' v u).im := by
      obtain ⟨-, hB_h, -⟩ := carayolSimilTorusIso_pullForm_and_multiplier_of_stab (pkg := pkg) g₀ h hh_stab hμ_pos hμ_scale z₀
      have h1 := hΨ_riem_pkg (Φ_h.symm u) (Φ_h.symm v)
      have h2 := hB_h (Φ_h.symm u) (Φ_h.symm v); have h3 := hB_h (Φ_h.symm v) (Φ_h.symm u)
      have h2' : pkg.B_f (g₀ * h, w₀') u v = (μ : ℂ) * pkg.B_f n₀ (Φ_h.symm u) (Φ_h.symm v) :=
        (congrArg₂ (fun x y ↦ pkg.B_f (g₀ * h, w₀') x y) (Φ_h.apply_symm_apply u).symm (Φ_h.apply_symm_apply v).symm).trans h2
      have h3' : pkg.B_f (g₀ * h, w₀') v u = (μ : ℂ) * pkg.B_f n₀ (Φ_h.symm v) (Φ_h.symm u) :=
        (congrArg₂ (fun x y ↦ pkg.B_f (g₀ * h, w₀') x y) (Φ_h.apply_symm_apply v).symm (Φ_h.apply_symm_apply u).symm).trans h3
      have h1' : (pkg.B_f n₁ (Φ_iso u) (Φ_iso v) - pkg.B_f n₁ (Φ_iso v) (Φ_iso u)).im =
          (μ : ℝ) * (pkg.B_f n₀ (Φ_h.symm u) (Φ_h.symm v) - pkg.B_f n₀ (Φ_h.symm v) (Φ_h.symm u)).im := by
        change ((pkg.B_f n₁ (Φ_iso u) (Φ_iso v) - pkg.B_f n₁ (Φ_iso v) (Φ_iso u)).im / (2 * Real.pi)) =
          (μ : ℝ) * ((pkg.B_f n₀ (Φ_h.symm u) (Φ_h.symm v) - pkg.B_f n₀ (Φ_h.symm v) (Φ_h.symm u)).im / (2 * Real.pi)) at h1
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
        have := congrArg (· * (2 * Real.pi)) h1
        rw [div_mul_cancel₀ _ h2pi, mul_div_assoc', div_mul_cancel₀ _ h2pi] at this
        exact this
      rw [← pkg.hB n₁, ← pkg.hB n₁, ← pkg.hB (g₀ * h, w₀'), ← pkg.hB (g₀ * h, w₀'), h1']
      change (μ : ℝ) * (pkg.B_f n₀ (Φ_h.symm u) (Φ_h.symm v) - pkg.B_f n₀ (Φ_h.symm v) (Φ_h.symm u)).im =
        (pkg.B_f (g₀ * h, w₀') u v - pkg.B_f (g₀ * h, w₀') v u).im
      rw [h2', h3', ← mul_sub, ← Complex.ofReal_natCast, Complex.im_ofReal_mul]
    have hN₁_pos : 0 < pkg.r ^ 2 * pkg.N₀ := Nat.mul_pos (pow_pos (by have := pkg.hr3; omega) 2) pkg.hN₀_pos
    obtain ⟨γ, γinv, hγ_mul, hΦ_map, -⟩ :=
      carayol_torus_iso_extract_rat hindef hindef.1 d pkg.P_pel hN₁_pos (g₀ * h) g₁ w₀' n₁.2
        Φ_iso hΦ_iso_L hΦ_iso_quat hΦ_iso_riem
    obtain ⟨hz_eq, hΦ_eq⟩ := carayol_torus_iso_uhp_and_eq hindef 𝒪 d pkg.P_pel Q pkg.b
      (g₀ * h) g₁ z₀ z₁ γ γinv hγ_mul Φ_iso hΦ_map
    have hg_eq : carayolSimilDiagEmb γ * (g₀ * h) = g₁ := by
      have heval_nsmul (w : New.FinPlace E) (n : ℕ) (x : carayolAdelicAlg D E) :
          carayolEvalAtE D E w (n • x) = (n : carayolLocalAlg D E w) * carayolEvalAtE D E w x := by
        induction n with
        | zero => simp [RingHom.map_zero]
        | succ k ih => rw [succ_nsmul, RingHom.map_add, ih, Nat.cast_succ, add_mul, one_mul]
      have hdiff_div (n : ℕ) (hn : 0 < n) :
          ∃ y ∈ ℳ, (g₀ * h).val.val - carayolDiagEmbE D E γinv.val * g₁.val.val = n • y := by
        let qn : B := algebraMap ℚ B ((n : ℚ)⁻¹)
        have h1 : m₁.uniformisation.expMap (Φ_iso (carayolBetaPeriodMap f₀h w₀' qn)) =
            m₁.uniformisation.expMap (carayolBetaPeriodMap f₁ n₁.2 (qn * γinv.val)) := by rw [hΦ_map]
        rw [hΦ_iso_exp, ← hψ₁_exp] at h1
        let y : carayolAdelicAlg D E :=
          carayolDiagEmbE D E qn * (g₀ * h).val.val - carayolDiagEmbE D E (qn * γinv.val) * g₁.val.val
        have hy : y ∈ ℳ := by
          have hq := AddSubgroup.neg_mem _ (QuotientAddGroup.eq.mp (hinj₁' h1))
          convert hq using 1
          exact carayolAdelicAlg_ext fun w ↦ by simp only [y, RingHom.map_sub, RingHom.map_add, RingHom.map_neg]; abel
        refine ⟨y, hy, carayolAdelicAlg_ext fun w ↦ ?_⟩
        change carayolEvalAtE D E w _ = carayolEvalAtE D E w _
        have hnqn : (n : carayolLocalAlg D E w) * carayolEvalAtE D E w (carayolDiagEmbE D E qn) = 1 := by
          let φ_q : ℚ →+* carayolLocalAlg D E w := ((carayolEvalAtE D E w).comp (carayolDiagEmbE D E)).comp (algebraMap ℚ B)
          have h1 : (n : carayolLocalAlg D E w) = φ_q (n : ℚ) := by rw [map_natCast]
          rw [h1, show carayolEvalAtE D E w (carayolDiagEmbE D E qn) = φ_q ((n : ℚ)⁻¹) from rfl,
            ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), map_one]
        simp only [y, heval_nsmul, RingHom.map_sub, RingHom.map_mul, mul_sub, ← mul_assoc, hnqn, one_mul]
      have hval_eq : (g₀ * h).val.val = carayolDiagEmbE D E γinv.val * g₁.val.val :=
        sub_eq_zero.mp (carayolSelfDualAdelicLat_inter_nsmul_eq_zero 𝒪 pkg.P_pel.α Q pkg.b hdiff_div)
      refine Subtype.ext (Units.ext (carayolAdelicAlg_ext fun w ↦ ?_))
      change carayolEvalAtE D E w (carayolDiagEmbE D E γ.1.val * (g₀ * h).val.val) = carayolEvalAtE D E w g₁.val.val
      rw [hval_eq, ← mul_assoc, ← RingHom.map_mul (carayolDiagEmbE D E),
        show γ.1.val * γinv.val = 1 from congrArg Units.val hγ_mul, map_one, one_mul]
    refine ⟨γ, hz_eq, hg_eq, fun u sx₀ hsx₀ ↦ ?_⟩
    rw [hsec_eq (hsx₀.trans (hm_exp_eq n₀ m₀ hm₀_exp _).symm), hΨ_exp, hm_exp_eq n₁ m₁ hm₁_exp]
    have h1 := carayolSimilTorusIso_comp_canonTorusIso hindef hindef.1 d g₀ (g₀ * h) 1 z₀ u
    rw [carayolSimilActUHP_one τ₀ hindef.1 d z₀, carayolCanonRightMul_one] at h1
    have h2 : Ψ (carayolCanonTorusIso hindef hindef.1 d g₀ z₀ u) =
        Φ_iso (carayolCanonTorusIso hindef hindef.1 d (g₀ * h) z₀ u) := by
      change Ψ _ = Ψ (Φ_h.symm _); rw [← h1, Φ_h.symm_apply_apply]
    rw [h2, hΦ_eq, carayolSimilTorusIso_comp_canonTorusIso, hz_eq]
  obtain ⟨γ, hz_eq, hg_eq, hmark⟩ :=
    hmain x₀ x₁ hx₀_eq hx₁_eq ψ hψ_cls hψ_quat ψ_x₀ ψ_x₁ hψ₁_inj hψ_tors hmatch₀ hmatch₁
  exact ⟨χ, ψ, γ, hψ_sec, hχ_s, hz_eq, hg_eq, hmark⟩

end ArcIsogExtract

end Lib.HilbertGalois.Carayol
