module

public import Lib.HilbertGalois.Carayol.CarayolLevelCoverTheta
import Lib.HilbertGalois.Carayol.CarayolComplexBFibre
import Lib.Shimura.ArcExtension
import Mathlib.Topology.Algebra.Algebra.Rat

/-!
# Unscaled Weil pairing, Rosati adjointness, and adelic frame

Proves:
1. `carayol_riemannForm_weil_and_rosati`: exact unscaled Weil-pairing formula and Rosati
   adjointness `hE_ros` for `B_x.riemannForm`.
2. `carayol_isCarayolFrameFor_of_weil`: deduces `IsUnit x_ad` and `IsCarayolFrameFor β_x x_ad_u`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule
open MonoidalCategory CartesianMonoidalCategory UpperHalfPlane
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section AdelicPairingAndFrame

omit [NumberField.IsTotallyReal F] in
private lemma carayolStarAdelic_nsmul' {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (n : ℕ) (z : carayolAdelicAlg D (cmCompositum F d)) :
    carayolStarAdelic (n • z) = n • carayolStarAdelic z := by
  rcases z with ⟨a, b, c, e⟩
  refine QuaternionAlgebra.ext (star_nsmul n a) ?_ ?_ ?_
  · change -star (n • b) = n • (-star b); rw [star_nsmul, smul_neg]
  · change -star (n • c) = n • (-star c); rw [star_nsmul, smul_neg]
  · change -star (n • e) = n • (-star e); rw [star_nsmul, smul_neg]

omit [NumberField.IsTotallyReal F] in
private lemma carayol_quatTrd_mul_comm {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (X Y : carayolAdelicAlg D (cmCompositum F d)) :
    quatTrd (X * Y) = quatTrd (Y * X) := by
  rcases X with ⟨_, _, _, _⟩; rcases Y with ⟨_, _, _, _⟩
  simp only [quatTrd, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1; simp; ring

omit [NumberField.IsTotallyReal F] in
private lemma carayol_skew_comm {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : carayolAdelicAlg D (cmCompositum F d)) :
    w * carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) =
      carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) * w := by
  have hsk : carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) =
      carayolCMInclAdelic D (cmCompositum F d)
        (algebraMap (cmCompositum F d) _ (carayolSkewElem F D d).re) :=
    QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)
  rw [hsk]; exact (Algebra.commutes _ w).symm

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

/-- Exact un-scaled Weil-pairing identity and Rosati adjointness for `B_x.riemannForm`. -/
theorem carayol_riemannForm_weil_and_rosati (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    (x : letI := pkg.hfinJ; letI := pkg.hModI
      CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of ℂ)))
    (u : letI := pkg.hfinJ; letI := pkg.hModI
      New.Uniformisation x.groupScheme (Fin (carayolAbelianDim F) → ℂ))
    {B_x : New.ThetaTori.LatticeForm u.lattice} {χ_x : (Fin (carayolAbelianDim F) → ℂ) → ℂ}
    {θ_x : (Fin (carayolAbelianDim F) → ℂ) → carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) → ℂ}
    (hθ_x : letI := pkg.hfinJ; letI := pkg.hModI
      New.HasThetaCoords u.lattice (New.atGeneric u.expMap) x.lineBundle B_x χ_x θ_x)
    (FB : carayolAlg D (cmCompositum F d) →+* ((Fin (carayolAbelianDim F) → ℂ) →L[ℂ]
      (Fin (carayolAbelianDim F) → ℂ)))
    (v₀ : Fin (carayolAbelianDim F) → ℂ)
    (hFB_rat : ∀ b, ∃ n : ℕ, 0 < n ∧ (n : ℤ) • FB b v₀ ∈ u.lattice)
    (hFB_surj_L : ∀ l ∈ u.lattice, ∃ b, FB b v₀ = l)
    (ψ_x : letI := pkg.hfinJ; letI := pkg.hModI
      (carayolAdelicAlg D (cmCompositum F d) ⧸
        carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b) →+
      (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ x.groupScheme))
    (η_x : (New.Ô ℚ)ˣ) (x_ad : carayolAdelicAlg D (cmCompositum F d))
    (hx_ad : ∀ b : carayolAlg D (cmCompositum F d),
      ψ_x (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) b * x_ad)) = u.expMap (FB b v₀))
    (hx_lat : ∀ b : carayolAlg D (cmCompositum F d),
      FB b v₀ ∈ u.lattice ↔
        carayolDiagEmbE D (cmCompositum F d) b * x_ad ∈
          carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b)
    (hψ_x_weil : letI := pkg.hfinJ; letI := pkg.hModI
      ∀ (m : ℕ), 0 < m → ∀ u₁ u₂ : carayolAdelicAlg D (cmCompositum F d),
        m • u₁ ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b →
        m • u₂ ∈ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b →
        ∀ (Φ Ψ : Module.End ℂ ((x.lineBundle.pow m).H0 ℂ)),
          New.Variety.IsTranslationLift (x.lineBundle.pow m) (ψ_x (QuotientAddGroup.mk u₁)) Φ →
          New.Variety.IsTranslationLift (x.lineBundle.pow m) (ψ_x (QuotientAddGroup.mk u₂)) Ψ →
          ∀ (hl : (x.lineBundle.pow m).IsLinearSystem)
            (i : Fin m → carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)),
            Φ (Ψ (New.Variety.coordSection hl i)) =
              (carayolAdelicPairing pkg.P_pel.α
                (carayolCMInclAdelic D (cmCompositum F d)
                  (New.finAdeleIncl ℚ (cmCompositum F d) (η_x.val : New.𝔸f ℚ)) * u₁)
                ((m * (pkg.r ^ 2 * pkg.N₀)) • u₂) : ℂ) • Ψ (Φ (New.Variety.coordSection hl i))) :
    let N₁ := pkg.r ^ 2 * pkg.N₀
    let η_ad := carayolCMInclAdelic D (cmCompositum F d)
      (New.finAdeleIncl ℚ (cmCompositum F d) (η_x.val : New.𝔸f ℚ))
    (∀ a₁ a₂ : carayolAlg D (cmCompositum F d),
      (Real.fourierChar (B_x.riemannForm (FB a₁ v₀) (FB a₂ v₀)) : ℂ) =
        carayolAdelicPairing pkg.P_pel.α
          (η_ad * (carayolDiagEmbE D (cmCompositum F d) a₁ * x_ad))
          (N₁ • (carayolDiagEmbE D (cmCompositum F d) a₂ * x_ad))) ∧
    (∀ q u₁ u₂, B_x.riemannForm (FB q u₁) u₂ = B_x.riemannForm u₁ (FB (carayolInv pkg.P_pel.α q) u₂)) := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  intro N₁ η_ad
  let ℳ := carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b
  have hFB_qsmul (r : ℚ) (a : carayolAlg D (cmCompositum F d)) :
      FB ((r : cmCompositum F d) • a) v₀ = (r : ℝ) • FB a v₀ := by
    have h1 : (r : cmCompositum F d) • a = algebraMap ℚ (carayolAlg D (cmCompositum F d)) r * a := by
      rcases a with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [Algebra.algebraMap_eq_smul_one, smul_eq_mul] <;> exact (Rat.smul_def _ _).symm
    rw [h1, map_mul, mul_apply_eq_comp,
      show FB (algebraMap ℚ (carayolAlg D (cmCompositum F d)) r) = algebraMap ℚ _ r from
        RingHom.map_rat_algebraMap FB r]
    simp [Algebra.algebraMap_eq_smul_one]
    exact (Rat.cast_smul_eq_qsmul ℝ r _).symm
  have hweil (a₁ a₂ : carayolAlg D (cmCompositum F d)) :
      (Real.fourierChar (B_x.riemannForm (FB a₁ v₀) (FB a₂ v₀)) : ℂ) =
        carayolAdelicPairing pkg.P_pel.α (η_ad * (carayolDiagEmbE D (cmCompositum F d) a₁ * x_ad))
          (N₁ • (carayolDiagEmbE D (cmCompositum F d) a₂ * x_ad)) := by
    obtain ⟨k, hk, hk2⟩ := hFB_rat a₂
    let b₂ : carayolAlg D (cmCompositum F d) := (k : ℤ) • a₂
    let a₁' : carayolAlg D (cmCompositum F d) := ((k : ℚ)⁻¹ : cmCompositum F d) • a₁
    obtain ⟨m_t, hm_t, hm₁⟩ := hFB_rat a₁'
    let a₂' : carayolAlg D (cmCompositum F d) := ((m_t : ℚ)⁻¹ : cmCompositum F d) • b₂
    let u₁ := carayolDiagEmbE D (cmCompositum F d) a₁' * x_ad
    let u₂ := carayolDiagEmbE D (cmCompositum F d) a₂' * x_ad
    have hu₁ : m_t • u₁ ∈ ℳ := by
      have h1 : m_t • u₁ = carayolDiagEmbE D (cmCompositum F d) (m_t • a₁') * x_ad :=
        carayolAdelicAlg_ext fun w ↦ by dsimp only [u₁]; simp only [map_nsmul, map_mul]; rw [smul_mul_assoc]
      rw [h1, ← hx_lat]; simpa [Nat.cast_smul_eq_nsmul] using hm₁
    have hmb : m_t • a₂' = b₂ := by
      dsimp [a₂']; rw [← Nat.cast_smul_eq_nsmul (cmCompositum F d), smul_smul,
        show (m_t : cmCompositum F d) * ((m_t : ℚ)⁻¹ : cmCompositum F d) = 1 from by
          push_cast; exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm_t.ne'),
        one_smul]
    have hu₂ : m_t • u₂ ∈ ℳ := by
      have h1 : m_t • u₂ = carayolDiagEmbE D (cmCompositum F d) (m_t • a₂') * x_ad :=
        carayolAdelicAlg_ext fun w ↦ by dsimp only [u₂]; simp only [map_nsmul, map_mul]; rw [smul_mul_assoc]
      rw [h1, hmb, ← hx_lat]; simpa [b₂] using hk2
    have htl (u_ad : carayolAdelicAlg D (cmCompositum F d)) (hu : m_t • u_ad ∈ ℳ) :
        ∃ Θ : Module.End ℂ ((x.lineBundle.pow m_t).H0 ℂ),
          New.Variety.IsTranslationLift (x.lineBundle.pow m_t) (ψ_x (QuotientAddGroup.mk u_ad)) Θ := by
      have hkill : m_t • ψ_x (QuotientAddGroup.mk u_ad) = 0 := by
        rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, (QuotientAddGroup.eq_zero_iff _).mpr hu, map_zero]
      rw [New.Variety.exists_isTranslationLift_iff, New.LineBundle.picClass_pow,
        x.classLaws.1.nsmul_pairing_eq_pairing_nsmul, ← New.comp_nsmul, hkill]
      simp [New.Pic.pairing]
    obtain ⟨Φ, hΦ⟩ := htl u₁ hu₁; obtain ⟨Ψ, hΨ⟩ := htl u₂ hu₂
    have hΦ' : New.Variety.IsTranslationLift (x.lineBundle.pow m_t) (u.expMap (FB a₁' v₀)) Φ := by
      rwa [← hx_ad a₁']
    have hΨ' : New.Variety.IsTranslationLift (x.lineBundle.pow m_t) (u.expMap (FB a₂' v₀)) Ψ := by
      rwa [← hx_ad a₂']
    have hph := (New.Variety.lift_commutator_iff_weil_pairing u hθ_x hΦ' hΨ').mp
      (hψ_x_weil m_t hm_t u₁ u₂ hu₁ hu₂ Φ Ψ hΦ hΨ)
    have hlhs : (m_t • B_x).riemannForm (FB a₁' v₀) (FB a₂' v₀) = B_x.riemannForm (FB a₁ v₀) (FB a₂ v₀) := by
      have h2 : FB a₂' v₀ = ((((m_t : ℚ)⁻¹ * (k : ℚ) : ℚ) : ℝ)) • FB a₂ v₀ := by
        rw [← hFB_qsmul]; congr 2
        dsimp only [a₂', b₂]
        rw [← Int.cast_smul_eq_zsmul (cmCompositum F d), smul_smul]; congr 1; push_cast; ring
      have h3 : FB a₁' v₀ = (((k : ℚ)⁻¹ : ℚ) : ℝ) • FB a₁ v₀ := by
        rw [← hFB_qsmul]; congr 2; dsimp only [a₁']; push_cast; rfl
      rw [map_nsmul, h3, h2]
      simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, nsmul_eq_mul]
      push_cast
      field_simp
    have hrhs : carayolAdelicPairing pkg.P_pel.α (η_ad * u₁) ((m_t * N₁) • u₂) =
        carayolAdelicPairing pkg.P_pel.α (η_ad * (carayolDiagEmbE D (cmCompositum F d) a₁ * x_ad))
          (N₁ • (carayolDiagEmbE D (cmCompositum F d) a₂ * x_ad)) := by
      have hk_a₁ : k • a₁' = a₁ := by
        dsimp [a₁']; rw [← Nat.cast_smul_eq_nsmul (cmCompositum F d), smul_smul,
          show (k : cmCompositum F d) * ((k : ℚ)⁻¹ : cmCompositum F d) = 1 from by
            push_cast; exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), one_smul]
      have h1 : k • u₁ = carayolDiagEmbE D (cmCompositum F d) a₁ * x_ad :=
        carayolAdelicAlg_ext fun w ↦ by
          dsimp only [u₁]; simp only [map_nsmul, map_mul]
          rw [← smul_mul_assoc, ← map_nsmul (carayolEvalAtE D (cmCompositum F d) w) k,
            ← map_nsmul (carayolDiagEmbE D (cmCompositum F d)) k a₁', hk_a₁]
      have h2 : (m_t * N₁) • u₂ = k • (N₁ • (carayolDiagEmbE D (cmCompositum F d) a₂ * x_ad)) :=
        carayolAdelicAlg_ext fun w ↦ by
          have hmb_k : m_t • a₂' = k • a₂ := hmb.trans (natCast_zsmul a₂ k)
          have hA : m_t • carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) a₂') =
              k • carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) a₂) := by
            rw [← map_nsmul (carayolEvalAtE D (cmCompositum F d) w) m_t,
              ← map_nsmul (carayolDiagEmbE D (cmCompositum F d)) m_t a₂', hmb_k,
              map_nsmul (carayolDiagEmbE D (cmCompositum F d)) k a₂,
              map_nsmul (carayolEvalAtE D (cmCompositum F d) w) k]
          simp only [u₂, map_nsmul, map_mul]
          rw [mul_nsmul, ← smul_mul_assoc m_t, hA, smul_mul_assoc, smul_comm]
      simp only [carayolAdelicPairing, h2, carayolStarAdelic_nsmul' k]
      refine congrArg (fun z ↦ New.ψf (cmCompositum F d) (quatTrd z)) (carayolAdelicAlg_ext fun w ↦ ?_)
      rw [← h1]; simp only [map_mul, map_nsmul]; simp only [mul_smul_comm, smul_mul_assoc]
    rw [← hrhs, ← hlhs]; exact hph.symm
  refine ⟨hweil, fun q u₁ u₂ ↦ ?_⟩
  have hros_gen (a₁ a₂ : carayolAlg D (cmCompositum F d)) :
      B_x.riemannForm (FB q (FB a₁ v₀)) (FB a₂ v₀) =
        B_x.riemannForm (FB a₁ v₀) (FB (carayolInv pkg.P_pel.α q) (FB a₂ v₀)) := by
    have hstar_inv : carayolStar (carayolInv pkg.P_pel.α q) * pkg.P_pel.α.val = pkg.P_pel.α.val * q := by
      have ha := cmCompositum_star_algebraMap F d D.a; have hb := cmCompositum_star_algebraMap F d D.b
      have hα_inv_st : carayolStar (pkg.P_pel.α⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val =
          (pkg.P_pel.α⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val := by
        have h1 : carayolStar (pkg.P_pel.α⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val * pkg.P_pel.α.val = 1 := by
          rw [← pkg.P_pel.α_herm, ← carayolStar_mul ha hb, ← Units.val_mul, mul_inv_cancel, Units.val_one]
          ext <;> simp [carayolStar]
        calc carayolStar (pkg.P_pel.α⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val
            = (carayolStar (pkg.P_pel.α⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val * pkg.P_pel.α.val) *
                (pkg.P_pel.α⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val := by
              rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
          _ = _ := by rw [h1, one_mul]
      have hst2 : carayolStar (carayolStar q) = q := by rcases q with ⟨_, _, _, _⟩; ext <;> simp [carayolStar]
      dsimp only [carayolInv]
      rw [carayolStar_mul ha hb, carayolStar_mul ha hb, pkg.P_pel.α_herm, hst2, hα_inv_st,
        mul_assoc, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    have hfc (r : ℚ) : (Real.fourierChar ((r : ℝ) * (B_x.riemannForm (FB q (FB a₁ v₀)) (FB a₂ v₀) -
        B_x.riemannForm (FB a₁ v₀) (FB (carayolInv pkg.P_pel.α q) (FB a₂ v₀)))) : ℂ) = 1 := by
      have hpair_eq : carayolAdelicPairing pkg.P_pel.α
            (η_ad * (carayolDiagEmbE D (cmCompositum F d) (q * ((r : cmCompositum F d) • a₁)) * x_ad))
            (N₁ • (carayolDiagEmbE D (cmCompositum F d) a₂ * x_ad)) =
          carayolAdelicPairing pkg.P_pel.α
            (η_ad * (carayolDiagEmbE D (cmCompositum F d) ((r : cmCompositum F d) • a₁) * x_ad))
            (N₁ • (carayolDiagEmbE D (cmCompositum F d) (carayolInv pkg.P_pel.α q * a₂) * x_ad)) := by
        simp only [carayolAdelicPairing]; refine congrArg (New.ψf (cmCompositum F d)) ?_
        rw [carayolStarAdelic_nsmul', carayolStarAdelic_nsmul',
          carayolStarAdelic_mul (cmCompositum_star_algebraMap F d),
          carayolStarAdelic_mul (cmCompositum_star_algebraMap F d),
          carayolStarAdelic_diagEmbE, carayolStarAdelic_diagEmbE]
        have hstep : (η_ad * (carayolDiagEmbE D (cmCompositum F d) (q * ((r : cmCompositum F d) • a₁)) * x_ad)) *
              carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) *
              N₁ • (carayolStarAdelic x_ad * carayolDiagEmbE D (cmCompositum F d) (carayolStar a₂)) *
              carayolDiagEmbE D (cmCompositum F d) pkg.P_pel.α.val =
            carayolDiagEmbE D (cmCompositum F d) q *
              ((η_ad * (carayolDiagEmbE D (cmCompositum F d) ((r : cmCompositum F d) • a₁) * x_ad)) *
                carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) *
                N₁ • (carayolStarAdelic x_ad * carayolDiagEmbE D (cmCompositum F d) (carayolStar a₂)) *
                carayolDiagEmbE D (cmCompositum F d) pkg.P_pel.α.val) :=
          carayolAdelicAlg_ext fun w ↦ by
            have hη : carayolEvalAtE D (cmCompositum F d) w η_ad *
                  carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) q) =
                carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) q) *
                  carayolEvalAtE D (cmCompositum F d) w η_ad := by
              rw [← map_mul, ← map_mul]
              exact congrArg _ (Algebra.commutes
                (New.finAdeleIncl ℚ (cmCompositum F d) (η_x.val : New.𝔸f ℚ))
                (carayolDiagEmbE D (cmCompositum F d) q))
            simp only [map_mul]; simp only [mul_assoc]; rw [← mul_assoc (carayolEvalAtE _ _ w η_ad), hη, mul_assoc]
        rw [hstep, carayol_quatTrd_mul_comm]
        refine congrArg quatTrd (carayolAdelicAlg_ext fun w ↦ ?_)
        have hst_mul : carayolStar (carayolInv pkg.P_pel.α q * a₂) =
            carayolStar a₂ * carayolStar (carayolInv pkg.P_pel.α q) :=
          carayolStar_mul (cmCompositum_star_algebraMap F d D.a) (cmCompositum_star_algebraMap F d D.b) _ _
        have hq : carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) pkg.P_pel.α.val) *
              carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) q) =
            carayolEvalAtE D (cmCompositum F d) w
                (carayolDiagEmbE D (cmCompositum F d) (carayolStar (carayolInv pkg.P_pel.α q))) *
              carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) pkg.P_pel.α.val) := by
          rw [← RingHom.map_mul, ← RingHom.map_mul, ← RingHom.map_mul, ← RingHom.map_mul, hstar_inv]
        rw [hst_mul]; simp only [map_mul, map_nsmul]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        rw [hq]
      have h1 := hweil (q * ((r : cmCompositum F d) • a₁)) a₂
      have h2 := hweil ((r : cmCompositum F d) • a₁) (carayolInv pkg.P_pel.α q * a₂)
      have h1' : B_x.riemannForm (FB (q * ((r : cmCompositum F d) • a₁)) v₀) (FB a₂ v₀) =
          (r : ℝ) * B_x.riemannForm (FB q (FB a₁ v₀)) (FB a₂ v₀) := by
        rw [map_mul, mul_apply_eq_comp, hFB_qsmul, ContinuousLinearMap.map_smul_of_tower, map_smul,
          LinearMap.smul_apply, smul_eq_mul]
      have h2' : B_x.riemannForm (FB ((r : cmCompositum F d) • a₁) v₀) (FB (carayolInv pkg.P_pel.α q * a₂) v₀) =
          (r : ℝ) * B_x.riemannForm (FB a₁ v₀) (FB (carayolInv pkg.P_pel.α q) (FB a₂ v₀)) := by
        rw [map_mul, mul_apply_eq_comp, hFB_qsmul, map_smul, LinearMap.smul_apply, smul_eq_mul]
      have heq : (Real.fourierChar ((r : ℝ) * B_x.riemannForm (FB q (FB a₁ v₀)) (FB a₂ v₀)) : ℂ) =
          (Real.fourierChar ((r : ℝ) * B_x.riemannForm (FB a₁ v₀) (FB (carayolInv pkg.P_pel.α q) (FB a₂ v₀))) : ℂ) := by
        rw [← h1', ← h2', h1, h2, hpair_eq]
      rw [mul_sub, AddChar.map_sub_eq_div, Circle.coe_div, heq, div_self (Circle.coe_ne_zero _)]
    set δ := B_x.riemannForm (FB q (FB a₁ v₀)) (FB a₂ v₀) -
      B_x.riemannForm (FB a₁ v₀) (FB (carayolInv pkg.P_pel.α q) (FB a₂ v₀))
    by_contra hne
    have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
    have hz : ∀ r : ℚ, ∃ n : ℤ, (r : ℝ) * δ = n := fun r ↦ by
      have h1 := hfc r
      rw [New.coe_fourierChar_eq_exp, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1; refine ⟨n, ?_⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h2 : ((r : ℝ) * δ : ℂ) = (n : ℂ) := by
        push_cast at hn ⊢; exact mul_left_cancel₀ hpi (by linear_combination hn)
      exact_mod_cast h2
    obtain ⟨n₁, hn₁⟩ := hz 1
    have hδ_eq : δ = n₁ := by simpa using hn₁
    have h2dvd : ∀ k : ℕ, (2 ^ k : ℤ) ∣ n₁ := fun k ↦ by
      obtain ⟨nk, hnk⟩ := hz (1 / (2 ^ k : ℚ))
      refine ⟨nk, ?_⟩
      have : (n₁ : ℝ) = (2 ^ k : ℝ) * nk := by rw [← hδ_eq]; push_cast at hnk; field_simp at hnk; linarith
      exact_mod_cast this
    have hn1_ne : n₁ ≠ 0 := fun h ↦ hδ (by rw [hδ_eq, h, Int.cast_zero])
    have hpos : (0 : ℤ) < n₁.natAbs := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hn1_ne)
    have hle : (2 : ℤ) ^ n₁.natAbs ≤ n₁.natAbs :=
      Int.le_of_dvd hpos (Int.dvd_natAbs.mpr (h2dvd n₁.natAbs))
    have hlt : (n₁.natAbs : ℤ) < 2 ^ n₁.natAbs := by exact_mod_cast Nat.lt_two_pow_self
    exact absurd hle (not_le.mpr hlt)
  have hspan_top : Submodule.span ℝ (Set.range fun a : carayolAlg D (cmCompositum F d) ↦ FB a v₀) = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hl : w ∈ Submodule.span ℝ (u.lattice : Set _) := by rw [IsZLattice.span_top]; trivial
    refine Submodule.span_mono ?_ hl
    intro l hl'; obtain ⟨b, hb⟩ := hFB_surj_L l hl'; exact ⟨b, hb⟩
  have hu₁ : u₁ ∈ Submodule.span ℝ (Set.range fun a : carayolAlg D (cmCompositum F d) ↦ FB a v₀) :=
    hspan_top ▸ Submodule.mem_top
  induction hu₁ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a₁, rfl⟩ := hx
    have hu₂ : u₂ ∈ Submodule.span ℝ (Set.range fun a : carayolAlg D (cmCompositum F d) ↦ FB a v₀) :=
      hspan_top ▸ Submodule.mem_top
    induction hu₂ using Submodule.span_induction with
    | mem y hy => obtain ⟨a₂, rfl⟩ := hy; exact hros_gen a₁ a₂
    | zero => simp
    | add _ _ _ _ h1 h2 => simp [h1, h2]
    | smul c _ _ h => simp [h]
  | zero => simp
  | add _ _ _ _ h1 h2 => simp [h1, h2]
  | smul c _ _ h => simp [h]

end AdelicPairingAndFrame

end Lib.HilbertGalois.Carayol
