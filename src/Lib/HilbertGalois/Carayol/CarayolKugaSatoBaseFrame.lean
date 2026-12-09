module

public import Lib.HilbertGalois.Carayol.CarayolSignedFrame
public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
public import Lib.Shimura.ComplexTheta.DimensionFormula
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
public import Mathlib.Algebra.Order.Star.Rat
import Lib.HilbertGalois.Carayol.CarayolComplexBFibre
import Lib.HilbertGalois.Carayol.CarayolFiniteDenseAux1
import Lib.HilbertGalois.Carayol.CarayolKugaSatoAdelicTop
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLatFG
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-!
# Canonical Multiplier & Adelic Frame from Weil Pairing

Proves:
1. `carayol_thetaCoords_multiplier_eq`: uniqueness of the Appell–Humbert multiplier `χ = canonicalMultiplier`.
2. `carayol_isCarayolFrameFor_of_weil`: deduces `IsUnit x_ad` and `IsCarayolFrameFor β_x x_ad_u`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule
open MonoidalCategory CartesianMonoidalCategory UpperHalfPlane
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section MultiplierAndFrame

omit [NumberField.IsTotallyReal F] in
/-- On any complex fibre of a `CarayolThetaFamily`, the Appell–Humbert multiplier of `x.lineBundle`
equals `canonicalMultiplier B F_half` on `u.lattice`. -/
theorem carayol_thetaCoords_multiplier_eq {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H]
    {Lg : AddSubgroup H} {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
    {inclH : H →+ Lev} {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    (x : CarayolThetaObject X (Spec (CommRingCat.of ℂ)))
    {V : Type} [New.FinComplexSpace V] (u : New.Uniformisation x.groupScheme V)
    {B : New.ThetaTori.LatticeForm u.lattice} {χ : V → ℂ} {θ : V → H → ℂ}
    (hθ : New.HasThetaCoords u.lattice (New.atGeneric u.expMap) x.lineBundle B χ θ)
    (F_half : V →L[ℂ] V)
    (hF_half : ∀ w : V, u.expMap (F_half w) = carayolHalfInt F d • u.expMap w) :
    ∀ l ∈ u.lattice, χ l = New.ThetaTori.canonicalMultiplier B F_half l := by
  intro l hl
  have hF_mem : ∀ v ∈ u.lattice, F_half v ∈ u.lattice := fun v hv ↦ by
    rw [u.eq_zero_iff, hF_half, (u.eq_zero_iff _).mp hv, smul_zero]
  have h_pull (c : 𝓞 (cmCompositum F d)) (Fc : V →L[ℂ] V)
      (hFc : ∀ w : V, u.expMap (Fc w) = c • u.expMap w) :
      New.HasThetaCoords u.lattice (New.atGeneric u.expMap)
        (x.lineBundle.pull (c • 𝟙 x.groupScheme).left) (B.pullForm Fc) (χ ∘ Fc) (θ ∘ Fc) :=
    hθ.pull Fc (fun v ↦ by
      simp [New.atGeneric, ← Over.comp_left, hFc, New.ModuleObj.comp_smul, Category.comp_id])
      (fun v hv ↦ by rw [u.eq_zero_iff, hFc, (u.eq_zero_iff _).mp hv, smul_zero])
  have hF_add : ∀ w : V, u.expMap ((F_half + 1) w) = (carayolHalfInt F d + 1) • u.expMap w := fun w ↦ by
    rw [add_apply, map_add, hF_half, add_smul, one_smul]; rfl
  have h_cls : ((x.lineBundle.mul x.lineBundle).mul
      (x.lineBundle.pull (carayolHalfInt F d • 𝟙 x.groupScheme).left)).picClass =
      (x.lineBundle.pull ((carayolHalfInt F d + 1) • 𝟙 x.groupScheme).left).picClass := by
    simpa [New.Pic.pairing, add_smul, eq_sub_iff_add_eq] using! (x.classLaws.2 0 (𝟙 _)).2
  obtain ⟨-, h_mult_on_L, -⟩ :=
    ((hθ.mul hθ).mul (h_pull _ F_half hF_half)).riemannForm_eq_of_isFrame
      (h_pull _ (F_half + 1) hF_add) (New.LineBundle.picClass_eq_iff.mp h_cls).choose_spec
      u.holomorphicAt u.atGeneric_add_of_mem
  have h_mult : χ l * χ l * χ (F_half l) = χ ((F_half + 1) l) := h_mult_on_L l hl
  have h_add : χ ((F_half + 1) l) = χ l * χ (F_half l) * New.ThetaTori.canonicalMultiplier B F_half l := by
    simpa [add_comm l, New.ThetaTori.canonicalMultiplier] using
      hθ.isAppellHumbert.semicharacter l hl (F_half l) (hF_mem l hl)
  have h_ne : χ l * χ (F_half l) ≠ 0 :=
    mul_ne_zero (hθ.isAppellHumbert.ne_zero hl) (hθ.isAppellHumbert.ne_zero (hF_mem l hl))
  exact mul_left_cancel₀ h_ne (by rw [← h_add, ← h_mult]; ring)

omit [NumberField.IsTotallyReal F] in
private lemma carayolStarAdelic_nsmul'' {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (n : ℕ) (z : carayolAdelicAlg D (cmCompositum F d)) :
    carayolStarAdelic (n • z) = n • carayolStarAdelic z := by
  rcases z with ⟨a, b, c, e⟩
  refine QuaternionAlgebra.ext (star_nsmul n a) ?_ ?_ ?_
  · change -star (n • b) = n • (-star b); rw [star_nsmul, smul_neg]
  · change -star (n • c) = n • (-star c); rw [star_nsmul, smul_neg]
  · change -star (n • e) = n • (-star e); rw [star_nsmul, smul_neg]

omit [NumberField.IsTotallyReal F] in
private lemma carayol_skew_comm'' {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : carayolAdelicAlg D (cmCompositum F d)) :
    w * carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) =
      carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) * w := by
  have hsk : carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) =
      carayolCMInclAdelic D (cmCompositum F d)
        (algebraMap (cmCompositum F d) _ (carayolSkewElem F D d).re) :=
    QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)
  rw [hsk]; exact (Algebra.commutes _ w).symm

omit [NumberField.IsTotallyReal F] in
private lemma carayolCMInclAdelic_comm'' {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (e : New.𝔸f (cmCompositum F d))
    (z : carayolAdelicAlg D (cmCompositum F d)) :
    z * carayolCMInclAdelic D (cmCompositum F d) e = carayolCMInclAdelic D (cmCompositum F d) e * z := by
  rcases z with ⟨_, _, _, _⟩; ext <;> simp [carayolCMInclAdelic] <;> ring

omit [NumberField.IsTotallyReal F] in
private lemma carayolStar_smul_rat'' {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (q : ℚ) (x : carayolAlg D (cmCompositum F d)) :
    carayolStar ((q : cmCompositum F d) • x) = (q : cmCompositum F d) • carayolStar x := by
  rcases x with ⟨_, _, _, _⟩; ext <;> simp [carayolStar, smul_eq_mul]

/-- From the un-scaled Weil pairing formula and `B_x.riemannForm = carayolBetaForm α β_big`,
deduces `IsUnit x_ad` and `IsCarayolFrameFor (N₁⁻¹ • β_big) x_ad_u`. -/
theorem carayol_isCarayolFrameFor_of_weil {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {N₁ : ℕ} (hN₁_pos : 0 < N₁)
    {P : CarayolPELDatum F D τ₀ (cmCompositum F d)}
    {η_x : (New.Ô ℚ)ˣ} {x_ad : carayolAdelicAlg D (cmCompositum F d)}
    {β_big : (carayolAlg D (cmCompositum F d))ˣ} (hβ_star : carayolStar β_big.val = β_big.val)
    (hmatch : ∀ a₁ : carayolAlg D (cmCompositum F d),
      (Real.fourierChar (carayolBetaForm P.α β_big.val a₁ 1 : ℝ) : ℂ) =
        carayolAdelicPairing P.α
          (carayolCMInclAdelic D (cmCompositum F d) (New.finAdeleIncl ℚ (cmCompositum F d) (η_x.val : New.𝔸f ℚ)) *
            (carayolDiagEmbE D (cmCompositum F d) a₁ * x_ad))
          (N₁ • x_ad)) :
    let β_x := carayolScaleUnit (N₁ : ℚ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr hN₁_pos)) β_big
    ∃ x_ad_u : carayolAdelicUnits D (cmCompositum F d),
      x_ad_u.val = x_ad ∧ IsCarayolFrameFor β_x x_ad_u := by
  intro β_x
  let η_ad := carayolCMInclAdelic D (cmCompositum F d)
    (New.finAdeleIncl ℚ (cmCompositum F d) (η_x.val : New.𝔸f ℚ))
  let Z : carayolAdelicAlg D (cmCompositum F d) :=
    (carayolDiagEmbE D (cmCompositum F d) β_big.val - N₁ • (η_ad * (x_ad * carayolStarAdelic x_ad))) *
      carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) *
      carayolDiagEmbE D (cmCompositum F d) P.α.val
  have hZ_zero : Z = 0 := by
    refine carayolAdelicAlg_eq_of_forall_pairing_eq fun y ↦ ?_
    have hcont : Continuous (fun w : carayolAdelicAlg D (cmCompositum F d) ↦
        New.ψf (cmCompositum F d) (quatTrd (w * Z))) := by
      have h1 : Continuous (fun w : carayolAdelicAlg D (cmCompositum F d) ↦ quatTrd (w * Z)) := by
        have hm := carayolAdelicAlg_continuous_mul_right Z
        have he : Continuous (QuaternionAlgebra.equivTuple
            (((algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))).comp
              (algebraMap F (cmCompositum F d))) D.a) 0
            (((algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))).comp
              (algebraMap F (cmCompositum F d))) D.b)) := continuous_induced_dom
        exact continuous_const.mul ((continuous_apply 0).comp (he.comp hm))
      exact continuous_ψf'.comp h1
    refine (denseRange_carayolDiagEmbE_mul' (F := F) (D := D) (E := cmCompositum F d) 1).eq
      (fun a₁ ↦ ?_) hcont continuous_const y
    rw [Units.val_one, mul_one]
    have h1 := hmatch a₁
    have hstar1 : carayolStar (1 : carayolAlg D (cmCompositum F d)) = 1 := by ext <;> simp [carayolStar]
    have hlhs : (Real.fourierChar (carayolBetaForm P.α β_big.val a₁ 1 : ℝ) : ℂ) =
        New.ψf (cmCompositum F d) (quatTrd (carayolDiagEmbE D (cmCompositum F d) a₁ *
          carayolDiagEmbE D (cmCompositum F d) β_big.val *
          carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) *
          carayolDiagEmbE D (cmCompositum F d) P.α.val)) := by
      rw [carayolBetaForm, ← New.ψf_coe, hstar1, mul_one]
      refine congrArg (fun z ↦ (New.ψf (cmCompositum F d) z : ℂ)) ?_
      have hdiag (w : carayolAlg D (cmCompositum F d)) :
          quatTrd (carayolDiagEmbE D (cmCompositum F d) w) =
            algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (quatTrd w) := by
        rcases w with ⟨a₁, _, _, _⟩
        change (2 : New.𝔸f (cmCompositum F d)) * algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) a₁ =
          algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (2 * a₁)
        rw [map_mul, map_ofNat]
      rw [← hdiag]; refine congrArg quatTrd (carayolAdelicAlg_ext fun w ↦ ?_)
      have hsk_c (z : carayolAdelicAlg D (cmCompositum F d)) :
          carayolEvalAtE D (cmCompositum F d) w z *
            carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d)) =
          carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d)) *
            carayolEvalAtE D (cmCompositum F d) w z := by rw [← map_mul, ← map_mul, carayol_skew_comm'']
      simp only [map_mul]; simp only [mul_assoc]
      rw [← mul_assoc (carayolEvalAtE _ _ w (carayolDiagEmbE _ _ (carayolSkewElem F D d))),
        ← hsk_c (carayolDiagEmbE D (cmCompositum F d) β_big.val), mul_assoc]
    have hrhs : carayolAdelicPairing P.α (η_ad * (carayolDiagEmbE D (cmCompositum F d) a₁ * x_ad)) (N₁ • x_ad) =
        New.ψf (cmCompositum F d) (quatTrd (carayolDiagEmbE D (cmCompositum F d) a₁ *
          (N₁ • (η_ad * (x_ad * carayolStarAdelic x_ad))) *
          carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) *
          carayolDiagEmbE D (cmCompositum F d) P.α.val)) := by
      simp only [carayolAdelicPairing, carayolStarAdelic_nsmul'']
      refine congrArg (fun z ↦ New.ψf (cmCompositum F d) (quatTrd z)) (carayolAdelicAlg_ext fun w ↦ ?_)
      have hη_c : carayolEvalAtE D (cmCompositum F d) w η_ad *
            carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) a₁) =
          carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) a₁) *
            carayolEvalAtE D (cmCompositum F d) w η_ad := by
        rw [← map_mul, ← map_mul]
        exact congrArg (carayolEvalAtE D (cmCompositum F d) w) (carayolCMInclAdelic_comm'' _ _).symm
      have hsk_c : carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d)) *
            carayolEvalAtE D (cmCompositum F d) w (carayolStarAdelic x_ad) =
          carayolEvalAtE D (cmCompositum F d) w (carayolStarAdelic x_ad) *
            carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d)) := by
        rw [← map_mul, ← map_mul, carayol_skew_comm'']
      simp only [map_mul, map_nsmul]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      congr 1; rw [← mul_assoc (carayolEvalAtE _ _ w η_ad), hη_c, mul_assoc]
      congr 3; rw [← mul_assoc (carayolEvalAtE _ _ w (carayolDiagEmbE _ _ (carayolSkewElem _ _ _))),
        hsk_c, mul_assoc]
    rw [hlhs, hrhs] at h1
    have hψ_eq := Circle.coe_injective h1
    have hsub_eq : carayolDiagEmbE D (cmCompositum F d) a₁ * Z =
        carayolDiagEmbE D (cmCompositum F d) a₁ * carayolDiagEmbE D (cmCompositum F d) β_big.val *
          carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) *
          carayolDiagEmbE D (cmCompositum F d) P.α.val -
        carayolDiagEmbE D (cmCompositum F d) a₁ * (N₁ • (η_ad * (x_ad * carayolStarAdelic x_ad))) *
          carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) *
          carayolDiagEmbE D (cmCompositum F d) P.α.val :=
      carayolAdelicAlg_ext fun w ↦ by
        dsimp only [Z]; simp only [map_mul, map_sub]; simp only [mul_sub, sub_mul, mul_assoc]
    rw [hsub_eq, map_sub, AddChar.map_sub_eq_div, hψ_eq, div_self']
  have hskew_unit : IsUnit (carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d)) := by
    have hd : (d : cmCompositum F d) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := Fact.out (p := d % 4 = 3); omega)
    have hinv : (d : cmCompositum F d)⁻¹ * d = 1 := inv_mul_cancel₀ hd
    have hsq := sqrtNegDGen_sq F d
    have hs : (carayolSkewElem F D d) * (-(d : cmCompositum F d)⁻¹ • carayolSkewElem F D d) = 1 := by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolSkewElem, smul_eq_mul]
      linear_combination (-(d : cmCompositum F d)⁻¹) * hsq + hinv
    have hs' : (-(d : cmCompositum F d)⁻¹ • carayolSkewElem F D d) * (carayolSkewElem F D d) = 1 := by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolSkewElem, smul_eq_mul]
      linear_combination (-(d : cmCompositum F d)⁻¹) * hsq + hinv
    exact ⟨⟨_, _, by rw [← map_mul, hs, map_one], by rw [← map_mul, hs', map_one]⟩, rfl⟩
  have hα_unit : IsUnit (carayolDiagEmbE D (cmCompositum F d) P.α.val) :=
    P.α.isUnit.map (carayolDiagEmbE D (cmCompositum F d))
  have hdiff0 : carayolDiagEmbE D (cmCompositum F d) β_big.val -
      N₁ • (η_ad * (x_ad * carayolStarAdelic x_ad)) = 0 :=
    hskew_unit.mul_left_eq_zero.mp (hα_unit.mul_left_eq_zero.mp hZ_zero)
  have hframe_eq : carayolDiagEmbE D (cmCompositum F d) β_x.val =
      η_ad * (x_ad * carayolStarAdelic x_ad) := by
    have hbig := sub_eq_zero.mp hdiff0
    have hNβ : N₁ • β_x.val = β_big.val := by
      change N₁ • ((((N₁ : ℚ)⁻¹ : ℚ) : cmCompositum F d) • β_big.val) = β_big.val
      rw [← Nat.cast_smul_eq_nsmul (cmCompositum F d), smul_smul, Rat.cast_inv, Rat.cast_natCast,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN₁_pos.ne'), one_smul]
    have hN_eq : N₁ • carayolDiagEmbE D (cmCompositum F d) β_x.val =
        N₁ • (η_ad * (x_ad * carayolStarAdelic x_ad)) := by
      rw [← map_nsmul, hNβ, hbig]
    have hsm := congrArg (((N₁ : ℚ)⁻¹ : cmCompositum F d) • ·) hN_eq
    rwa [inv_nsmul_adelic hN₁_pos, inv_nsmul_adelic hN₁_pos] at hsm
  have hη_unit : IsUnit η_ad :=
    ((η_x.isUnit.map (Subring.subtype _)).map (New.finAdeleIncl ℚ (cmCompositum F d))).map
      (carayolCMInclAdelic D (cmCompositum F d))
  have hprod_unit : IsUnit (x_ad * carayolStarAdelic x_ad) := by
    have h1 : IsUnit (η_ad * (x_ad * carayolStarAdelic x_ad)) := by
      rw [← hframe_eq]; exact β_x.isUnit.map (carayolDiagEmbE D (cmCompositum F d))
    rw [← hη_unit.unit_spec] at h1
    exact (Units.isUnit_units_mul _ _).mp h1
  have hx_nrd_unit : IsUnit (quatNrd x_ad) := by
    have h_u : IsUnit (quatNrd (x_ad * carayolStarAdelic x_ad)) := hprod_unit.map quatNrd
    rw [map_mul] at h_u; exact isUnit_of_mul_isUnit_left h_u
  have hnrd : (x_ad * star x_ad).re = hx_nrd_unit.unit.val := rfl
  have hcomm : star x_ad * x_ad = x_ad * star x_ad := by
    rw [QuaternionAlgebra.star_eq_two_re_sub, sub_mul, mul_sub, QuaternionAlgebra.coe_commutes]
  let x_inv : carayolAdelicAlg D (cmCompositum F d) :=
    (hx_nrd_unit.unit⁻¹ : (New.𝔸f (cmCompositum F d))ˣ).val • star x_ad
  have hx_mul_inv : x_ad * x_inv = 1 := by
    change x_ad * ((hx_nrd_unit.unit⁻¹ : (New.𝔸f (cmCompositum F d))ˣ).val • star x_ad) = 1
    rw [mul_smul_comm, QuaternionAlgebra.mul_star_eq_coe, QuaternionAlgebra.smul_coe, hnrd,
      Units.inv_mul, QuaternionAlgebra.coe_one]
  have hx_inv_mul : x_inv * x_ad = 1 := by
    change ((hx_nrd_unit.unit⁻¹ : (New.𝔸f (cmCompositum F d))ˣ).val • star x_ad) * x_ad = 1
    rw [smul_mul_assoc, hcomm, QuaternionAlgebra.mul_star_eq_coe, QuaternionAlgebra.smul_coe, hnrd,
      Units.inv_mul, QuaternionAlgebra.coe_one]
  refine ⟨⟨x_ad, x_inv, hx_mul_inv, hx_inv_mul⟩, rfl, ?_, η_x, hframe_eq⟩
  change carayolStar ((((N₁ : ℚ)⁻¹ : ℚ) : cmCompositum F d) • β_big.val) =
    (((N₁ : ℚ)⁻¹ : ℚ) : cmCompositum F d) • β_big.val
  rw [carayolStar_smul_rat'', hβ_star]

end MultiplierAndFrame

end Lib.HilbertGalois.Carayol
