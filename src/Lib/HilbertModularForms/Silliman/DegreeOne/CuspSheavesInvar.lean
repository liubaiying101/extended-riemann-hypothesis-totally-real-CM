module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesBdry
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCuspLabel
public import TauCeti.AlgebraicGeometry.Limits.Coproduct
import Lib.Speed
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.SplitIfs
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Cusp Orbit Invariance and Closed Boundary Immersion `iBdry` (`g = 1`)
Constructs `gamma1_mem_hOneKSubgroup`, `laurentQExpansion_T_zpow_coeff_zero`, `cuspEvalHom`
orbit invariance, `bdryRing B pe`, and closed immersion `iBdry : Spec (.of (bdryRing B pe)) ⟶ yMid`. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CongruenceSubgroup Filter IsLocalRing Limits
  Matrix.SpecialLinearGroup MulOpposite Subgroup.CompactifiedQuotient
  TauCeti TauCeti.AlgebraicGeometry TauCeti.ModularForm TauCeti.RiemannSurface
  UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Filter Matrix MatrixGroups nonZeroDivisors Topology

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section CuspInvarianceAndJInv

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

lemma gamma1_mem_hOneKSubgroup {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    {h : SL(2, ℤ)} (hh : h ∈ Gamma1 N) :
    (Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) h) :
      GL (Fin 2) (ZMod N)) ∈ HOneKSubgroup N m hmN := by
  obtain ⟨hh00, hh11, hh10⟩ := (Gamma1_mem N h).mp hh
  refine ⟨hh10, hh00, ?_⟩
  apply Units.ext
  have hdet_map : ((Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) h)).det : ZMod N) = 1 := by
    change ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) h :
      Matrix (Fin 2) (Fin 2) (ZMod N)).det) = 1
    exact (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) h).prop
  change ZMod.castHom hmN (ZMod m) _ = 1
  rw [hdet_map, map_one]

lemma laurentQExpansion_T_zpow_coeff_zero {N : ℕ} [NeZero N] (j : ℤ)
    (G : MeromorphicFunction ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient) :
    (laurentQExpansion (cuspDatumInftyGamma N)
        (unop (modularFunctionAction N (ModularGroup.T ^ j)) G)).coeff 0 =
      (laurentQExpansion (cuspDatumInftyGamma N) G).coeff 0 := by
  let f : ℍ → ℂ := fun τ ↦ G.finitePart (ofQuotient (Quotient.mk _ τ))
  have hmer : _root_.MeromorphicAt (cuspFunction (N : ℝ) f) 0 := by
    have h := meromorphicAt_cuspFunction_finitePart (cuspDatumInftyGamma N) G
    simpa [cuspDatumInftyGamma_width, cuspDatumInftyGamma_scaling, f] using h
  have hper : Function.Periodic (f ∘ ofComplex) (N : ℝ) := by
    intro z
    by_cases hz : 0 < z.im
    · have hTN : ModularGroup.T ^ N ∈ _root_.CongruenceSubgroup.Gamma N := by
        rw [_root_.CongruenceSubgroup.Gamma_mem]
        have hcoe : ((ModularGroup.T ^ N : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
            !![1, (N : ℤ); 0, 1] := by
          rw [← zpow_natCast]
          exact _root_.ModularGroup.coe_T_zpow (N : ℤ)
        have hm00 : (ModularGroup.T ^ N : SL(2, ℤ)) 0 0 = 1 := by rw [hcoe]; simp
        have hm01 : (ModularGroup.T ^ N : SL(2, ℤ)) 0 1 = (N : ℤ) := by rw [hcoe]; simp
        have hm10 : (ModularGroup.T ^ N : SL(2, ℤ)) 1 0 = 0 := by rw [hcoe]; simp
        have hm11 : (ModularGroup.T ^ N : SL(2, ℤ)) 1 1 = 1 := by rw [hcoe]; simp
        refine ⟨?_, ?_, ?_, ?_⟩
        · show ((ModularGroup.T ^ N : SL(2, ℤ)) 0 0 : ZMod N) = 1
          rw [hm00, Int.cast_one]
        · show ((ModularGroup.T ^ N : SL(2, ℤ)) 0 1 : ZMod N) = 0
          rw [hm01, Int.cast_natCast, ZMod.natCast_self]
        · show ((ModularGroup.T ^ N : SL(2, ℤ)) 1 0 : ZMod N) = 0
          rw [hm10, Int.cast_zero]
        · show ((ModularGroup.T ^ N : SL(2, ℤ)) 1 1 : ZMod N) = 1
          rw [hm11, Int.cast_one]
      have hact : (ModularGroup.T ^ N : SL(2, ℤ)) • ofComplex z = ofComplex (z + (N : ℝ)) := by
        apply UpperHalfPlane.ext
        change ((Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ N : SL(2, ℤ)) •
            ofComplex z : ℍ) : ℂ) = (ofComplex (z + (N : ℝ)) : ℂ)
        rw [coe_smul_of_det_pos (by simp), UpperHalfPlane.ofComplex_apply_of_im_pos hz]
        have hpos : 0 < (z + (N : ℝ)).im := by simpa using hz
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos hpos, ← zpow_natCast]
        simp [num, denom]
      have hq : ofQuotient (Quotient.mk (MulAction.orbitRel
          ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R) ℍ) (ofComplex (z + (N : ℝ)))) =
          ofQuotient (Quotient.mk _ (ofComplex z)) := by
        rw [← hact]
        have hmem : sl2zToPSL2R (ModularGroup.T ^ N) ∈
            (_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R :=
          ⟨ModularGroup.T ^ N, hTN, rfl⟩
        exact congrArg ofQuotient (Quotient.sound (MulAction.orbitRel_apply.mpr
          (MulAction.mem_orbit_iff.mpr ⟨⟨sl2zToPSL2R (ModularGroup.T ^ N), hmem⟩, by
            rw [MulAction.subgroup_smul_def]
            change (sl2zToPSL2R (ModularGroup.T ^ N : SL(2, ℤ))) • ofComplex z = _
            rw [sl2zToPSL2R_apply]
            exact (_root_.UpperHalfPlane.pslMk_smul
              (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (ModularGroup.T ^ N : SL(2, ℤ)))
              (ofComplex z))⟩)))
      change G.finitePart (ofQuotient (Quotient.mk _ (ofComplex (z + (N : ℝ))))) = _
      rw [hq]
      rfl
    · have hz' : ¬ 0 < (z + (N : ℝ)).im := by simpa using hz
      have h1 : ofComplex (z + (N : ℝ)) = ofComplex z := by
        rw [ofComplex_apply_of_im_nonpos (not_lt.mp hz'),
          ofComplex_apply_of_im_nonpos (not_lt.mp hz)]
      simp only [Function.comp_apply, f, h1]
  rw [laurentQExpansion_cuspDatumInftyGamma, laurentQExpansion_cuspDatumInftyGamma]
  have hfun : (fun τ ↦ (unop (modularFunctionAction N (ModularGroup.T ^ j)) G).finitePart
      (ofQuotient (Quotient.mk _ τ))) = fun τ ↦ f ((j : ℝ) +ᵥ τ) := by
    funext τ
    rw [finitePart_unop_modularFunctionAction,
      show (ModularGroup.T ^ j : SL(2, ℤ)) • τ = (j : ℝ) +ᵥ τ from by
        rw [← TauCeti.Matrix.GeneralLinearGroup.upperRightHom_smul,
          ← TauCeti.ModularGroup.mapGL_T_zpow_eq_upperRightHom (S := ℝ) j,
          ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]; rfl]
  rw [hfun]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨k, hk⟩ := TauCeti.UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction N f
  let F : ℍ → ℂ := fun τ ↦ Function.Periodic.qParam (N : ℝ) τ ^ k * f τ
  have hF : AnalyticAt ℂ (cuspFunction (N : ℝ) F) 0 :=
    TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hmer hk
  let u : ℂ := Function.Periodic.qParam (N : ℝ) (j : ℝ)
  have hu0 : u ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hqParam_vadd (τ : ℍ) :
      Function.Periodic.qParam (N : ℝ) ↑((j : ℝ) +ᵥ τ) = u * Function.Periodic.qParam (N : ℝ) τ := by
    simp only [u, coe_vadd, Function.Periodic.qParam, mul_add, add_div, Complex.exp_add]
  have hF_ev : cuspFunction (N : ℝ) (fun τ ↦ F ((j : ℝ) +ᵥ τ)) =ᶠ[nhdsWithin 0 {0}ᶜ]
      fun q ↦ cuspFunction (N : ℝ) F (u * q) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq hq1
    have hqnorm : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq1
    have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hNpos hqnorm hq
    have hτ : Function.Periodic.qParam (N : ℝ) (⟨_, him⟩ : ℍ) = q :=
      Function.Periodic.qParam_right_inv hNpos.ne' hq
    have hFper : Function.Periodic (F ∘ ofComplex) (N : ℝ) :=
      TauCeti.UpperHalfPlane.periodic_qParam_pow_mul_comp_ofComplex hper k
    rw [cuspFunction_of_ne_zero hq, ofComplex_apply_of_im_pos him]
    conv_rhs => rw [← hτ]
    rw [← hqParam_vadd, eq_cuspFunction _ hNpos.ne' hFper]
  have hF_nhds : cuspFunction (N : ℝ) (fun τ ↦ F ((j : ℝ) +ᵥ τ)) =ᶠ[nhds 0]
      fun q ↦ cuspFunction (N : ℝ) F (u * q) :=
    TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt hF_ev
      (hF.continuousAt.comp_of_eq (continuousAt_const.mul continuousAt_id) (mul_zero _))
  have hFT : AnalyticAt ℂ (cuspFunction (N : ℝ) fun τ ↦ F ((j : ℝ) +ᵥ τ)) 0 :=
    (hF.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero _)).congr hF_nhds.symm
  let L : ℂ →L[ℂ] ℂ := u • ContinuousLinearMap.id ℂ ℂ
  have hL : (fun q ↦ cuspFunction (N : ℝ) F (u * q)) = cuspFunction (N : ℝ) F ∘ L := by
    funext q; simp [L]
  rw [hL] at hF_nhds
  have hcomp : HasFPowerSeriesAt (cuspFunction (N : ℝ) F ∘ L)
      ((FormalMultilinearSeries.ofScalars ℂ fun n ↦
        (qExpansion (N : ℝ) F).coeff n).compContinuousLinearMap L) 0 :=
    HasFPowerSeriesAt.compContinuousLinearMap (u := L) (x := 0)
      (by simpa [L] using TauCeti.UpperHalfPlane.hasFPowerSeriesAt_cuspFunction hF)
  have huniq := (TauCeti.UpperHalfPlane.hasFPowerSeriesAt_cuspFunction hFT).eq_formalMultilinearSeries
    (hcomp.congr hF_nhds.symm)
  have hFk : (qExpansion (N : ℝ) fun τ ↦ F ((j : ℝ) +ᵥ τ)).coeff k =
      u ^ k * (qExpansion (N : ℝ) F).coeff k := by
    have hm := congrArg (FormalMultilinearSeries.coeff · k) huniq
    simp only [FormalMultilinearSeries.coeff_ofScalars] at hm
    rw [hm, FormalMultilinearSeries.coeff, FormalMultilinearSeries.compContinuousLinearMap_apply]
    simp [L]
  have htw : (fun τ : ℍ ↦ Function.Periodic.qParam (N : ℝ) τ ^ k * f ((j : ℝ) +ᵥ τ)) =
      (u ^ k)⁻¹ • fun τ : ℍ ↦ F ((j : ℝ) +ᵥ τ) := by
    funext τ
    simp only [F, hqParam_vadd, Pi.smul_apply, smul_eq_mul, mul_pow]
    field_simp [pow_ne_zero k hu0]
  have hFT' : AnalyticAt ℂ (cuspFunction (N : ℝ) fun τ : ℍ ↦
      Function.Periodic.qParam (N : ℝ) τ ^ k * f ((j : ℝ) +ᵥ τ)) 0 := by
    rw [htw, _root_.UpperHalfPlane.cuspFunction_smul hFT.continuousAt]
    exact hFT.const_smul
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_analyticAt_qParam_pow_mul hNpos hFT',
    TauCeti.UpperHalfPlane.laurentQExpansion_eq hNpos hmer hk,
    htw, _root_.UpperHalfPlane.qExpansion_smul hFT]
  simp only [HahnSeries.coeff_single_mul, zero_sub, neg_neg, one_mul]
  rw [show (k : ℤ) = ((k : ℕ) : ℤ) from rfl,
    HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_smul, smul_eq_mul]
  change (u ^ k)⁻¹ * (qExpansion (N : ℝ) fun τ ↦ F ((j : ℝ) +ᵥ τ)).coeff k =
    (qExpansion (N : ℝ) F).coeff k
  rw [hFk, inv_mul_cancel_left₀ (pow_ne_zero k hu0)]

theorem cuspEvalHom_eq_of_cuspOrbitOfSL2Z_eq {pe : ℕ} [NeZero pe]
    {B : RLocCyclotomicBridge p hm hcop E} (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe))
    {A₁ A₂ : SL(2, ℤ)} (hA1 : (pe : ℤ) ∣ A₁ 1 0) (hA2 : (pe : ℤ) ∣ A₂ 1 0)
    (horb : (Gamma1 (pe * m)).cuspOrbitOfSL2Z A₁ = (Gamma1 (pe * m)).cuspOrbitOfSL2Z A₂) :
    let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
      (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
    cuspEvalHom C hcop_pe A₁ hA1 = cuspEvalHom C hcop_pe A₂ hA2 := by
  let N := pe * m
  let hmN : m ∣ N := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  obtain ⟨h, j, hh, hrel⟩ := exists_gamma1_mul_T_of_cuspOrbit_eq
    (three_le_mul_of_hpe m Fact.out hpe) A₁ A₂ (not_irreg4_of_hpe Fact.out hpe ⟨A₂, hA2⟩) horb
  ext x
  apply B.toCyclotomicField_injective; apply (cyclotomicFieldToComplex m).injective
  have hcz (P : PowerSeries B.RLoc) :
      C.rNToComplex (C.rLocToRN (PowerSeries.constantCoeff P)) =
        (laurentSeriesOfRN C (P.map C.rLocToRN)).coeff 0 := by
    rw [laurentSeriesOfRN, RingHom.comp_apply,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_map]
  rw [← RingHom.comp_apply (cyclotomicFieldToComplex m) B.toCyclotomicField,
    ← C.rNToComplex_comp_rLocToRN, RingHom.comp_apply]
  change C.rNToComplex (C.rLocToRN (PowerSeries.constantCoeff
      (cuspPowerSeriesHom C hcop_pe A₁ hA1 x))) =
    cyclotomicFieldToComplex m (B.toCyclotomicField (cuspEvalHom C hcop_pe A₂ hA2 x))
  rw [hcz]
  have hps1 : laurentSeriesOfRN C ((cuspPowerSeriesHom C hcop_pe A₁ hA1 x).map C.rLocToRN) =
      (cuspLOneKFracHom C A₁ x.1).1 := by
    dsimp only [cuspPowerSeriesHom, cuspPowerSeriesHom_aux]
    exact (exists_cuspPowerSeries_aux C hcop_pe A₁ hA1 rfl x).choose_spec
  rw [hps1]
  rw [← RingHom.comp_apply (cyclotomicFieldToComplex m) B.toCyclotomicField,
    ← C.rNToComplex_comp_rLocToRN, RingHom.comp_apply]
  change _ = C.rNToComplex (C.rLocToRN (PowerSeries.constantCoeff
      (cuspPowerSeriesHom C hcop_pe A₂ hA2 x)))
  rw [hcz]
  have hps2 : laurentSeriesOfRN C ((cuspPowerSeriesHom C hcop_pe A₂ hA2 x).map C.rLocToRN) =
      (cuspLOneKFracHom C A₂ x.1).1 := by
    dsimp only [cuspPowerSeriesHom, cuspPowerSeriesHom_aux]
    exact (exists_cuspPowerSeries_aux C hcop_pe A₂ hA2 rfl x).choose_spec
  rw [hps2]
  change (laurentQExpansion (cuspDatumInftyGamma N)
      ((unop (modularFunctionFieldActionZMod N
        (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A₁)) x.1.1 :
        modularFunctionField N) : MeromorphicFunction _)).coeff 0 =
    (laurentQExpansion (cuspDatumInftyGamma N)
      ((unop (modularFunctionFieldActionZMod N
        (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A₂)) x.1.1 :
        modularFunctionField N) : MeromorphicFunction _)).coeff 0
  let sA := if cuspSgn N A₁ A₂ = 1 then A₂ else -A₂
  have hmap : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A₁ =
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) h *
        Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) sA *
        Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (ModularGroup.T ^ j) := by
    rw [hrel, map_mul, map_mul]
  have hfix : unop (modularFunctionFieldActionZMod N
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) h)) x.1.1 = x.1.1 := by
    rw [← modularFunctionFieldGLAction_toGL]
    exact x.1.2 _ (gamma1_mem_hOneKSubgroup hmN hh)
  have hsgn : unop (modularFunctionActionZMod N
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) sA)) (x.1.1 : modularFunctionField N) =
      unop (modularFunctionActionZMod N
        (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A₂)) (x.1.1 : modularFunctionField N) := by
    dsimp only [sA]; split_ifs
    · rfl
    · have hneg : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (-A₂) =
          -Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A₂ := by
        ext r s; simp
      rw [hneg, modularFunctionActionZMod_neg]
  have h_all : ((unop (modularFunctionFieldActionZMod N
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A₁)) x.1.1 :
      modularFunctionField N) : MeromorphicFunction _) =
      unop (modularFunctionAction N (ModularGroup.T ^ j))
        ((unop (modularFunctionFieldActionZMod N
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A₂)) x.1.1 :
          modularFunctionField N) : MeromorphicFunction _) := by
    rw [coe_unop_modularFunctionFieldActionZMod_apply, hmap, map_mul, map_mul, unop_mul, unop_mul,
      AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← coe_unop_modularFunctionFieldActionZMod_apply _ x.1.1,
      hfix, coe_unop_modularFunctionFieldActionZMod_apply, hsgn, modularFunctionActionZMod_map]
  rw [h_all, laurentQExpansion_T_zpow_coeff_zero j _]

lemma cuspMor_comp_yMidProj {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (u : Gamma1CuspsUnram pe m) :
    cuspMor C hcop_pe u.rep u.hrep ≫ yMidProj B (dvd_mul_left m pe) =
      cuspSectionMid C hcop_pe (cuspOrbitProj pe m u) := by
  let c := cuspOrbitProj pe m u
  have hrel : (cuspOrbitSetoid pe m).r ⟨u.rep, u.hrep⟩ ⟨c.rep, c.hrep⟩ := by
    apply Quotient.exact
    have hu : Quotient.mk (gamma1CuspSetoid pe m) ⟨u.rep, u.hrep⟩ = u := Gamma1CuspsUnram.mk_rep u
    have hc : Quotient.mk (cuspOrbitSetoid pe m) ⟨c.rep, c.hrep⟩ = c :=
      Quotient.out_eq (s := cuspOrbitSetoid pe m) c
    change Quotient.mk (cuspOrbitSetoid pe m) ⟨u.rep, u.hrep⟩ =
      Quotient.mk (cuspOrbitSetoid pe m) ⟨c.rep, c.hrep⟩
    rw [hc]; exact congrArg (cuspOrbitProj pe m) hu
  obtain ⟨g, γ, hγ, horb⟩ := hrel
  have h1 : cuspMor C hcop_pe u.rep u.hrep ≫ yMidProj B (dvd_mul_left m pe) =
      (cuspMor C hcop_pe u.rep u.hrep ≫ (yZeroAut B (dvd_mul_left m pe) g).asIso.hom) ≫
        yMidProj B (dvd_mul_left m pe) := by
    rw [Category.assoc]
    exact congrArg (cuspMor C hcop_pe u.rep u.hrep ≫ ·)
      (TauCeti.InvariantQuotient.asIso_hom_projection
        (hasInvariantAffineCover_yZero B (dvd_mul_left m pe)) g).symm
  rw [h1, cuspMor_comp_yZeroAut C hcop_pe u.rep γ u.hrep hγ]
  have hev : cuspEvalHom C hcop_pe (γ * u.rep) (dvd_left_mul_diagSL u.hrep hγ) =
      cuspEvalHom C hcop_pe c.rep c.hrep :=
    cuspEvalHom_eq_of_cuspOrbitOfSL2Z_eq C hcop_pe hpe (dvd_left_mul_diagSL u.hrep hγ) c.hrep horb
  have hmor : cuspMor C hcop_pe (γ * u.rep) (dvd_left_mul_diagSL u.hrep hγ) =
      cuspMor C hcop_pe c.rep c.hrep := by
    let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
      (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
    simp only [cuspMor, hev]
  rw [hmor]; rfl

lemma cuspEvalHom_uInf_eq_zero {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0) :
    let hmN := dvd_mul_left m pe
    let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    cuspEvalHom C hcop_pe A hA10
      (((jUnit hmN)⁻¹).integralClosureAdjoinGen B.RLoc) = 0 := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  apply B.toCyclotomicField_injective; apply (cyclotomicFieldToComplex m).injective
  rw [← RingHom.comp_apply (cyclotomicFieldToComplex m) B.toCyclotomicField,
    ← C.rNToComplex_comp_rLocToRN, RingHom.comp_apply]
  have hmap : (((jUnit hmN)⁻¹).integralClosureAdjoinGen B.RLoc) = _ := rfl
  let P := cuspPowerSeriesHom C hcop_pe A hA10 (((jUnit hmN)⁻¹).integralClosureAdjoinGen B.RLoc)
  have hcz : C.rNToComplex (C.rLocToRN (PowerSeries.constantCoeff P)) =
      (laurentSeriesOfRN C (P.map C.rLocToRN)).coeff 0 := by
    rw [laurentSeriesOfRN, RingHom.comp_apply,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_map]
  change C.rNToComplex (C.rLocToRN (PowerSeries.constantCoeff P)) =
    (cyclotomicFieldToComplex m) (B.toCyclotomicField 0)
  rw [map_zero, map_zero, hcz]
  have hps : laurentSeriesOfRN C (P.map C.rLocToRN) =
      (cuspLOneKFracHom C A (((jUnit hmN)⁻¹).integralClosureAdjoinGen B.RLoc).1).1 := by
    dsimp only [P, cuspPowerSeriesHom, cuspPowerSeriesHom_aux]
    exact (exists_cuspPowerSeries_aux C hcop_pe A hA10 rfl _).choose_spec
  rw [hps]
  have hj1 : ((jUnit hmN)⁻¹.integralClosureAdjoinGen B.RLoc).1 =
      (((jUnit hmN)⁻¹ : (LOneK (pe * m) m hmN)ˣ).1) :=
    Units.coe_integralClosureAdjoinGen ((jUnit hmN)⁻¹)
  have hj2 := congrArg (fun z : fracRNPowerSeries C ↦ z.1) (cuspLOneKFracHom_jInv C A)
  rw [← hj1] at hj2
  rw [hj2]
  change (laurentSeriesOfRN C (jInvPS C)).coeff 0 = 0
  rw [laurentSeriesOfRN, RingHom.comp_apply,
    show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    jInvPS_constantCoeff, map_zero]

end CuspInvarianceAndJInv
section BoundaryImmersion
variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

abbrev bdryRing (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] : Type :=
  CuspOrbits pe m → B.RLoc

instance isNoetherianRing_bdryRing (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    IsNoetherianRing (bdryRing B pe) := inferInstance

def iBdry {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe) :
    Spec (.of (bdryRing B pe)) ⟶ yMid B (dvd_mul_left m pe) :=
  (asIso (AlgebraicGeometry.sigmaSpec
    (fun _ : CuspOrbits pe m ↦ CommRingCat.of B.RLoc))).inv ≫ iBdryMid C hcop_pe

theorem isClosedImmersion_iBdry {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hN3 : 3 ≤ pe * m)
    (hcop_pe : Nat.Coprime m pe) : IsClosedImmersion (iBdry C hcop_pe) := by
  have _ : IsClosedImmersion (iBdryMid C hcop_pe) := isClosedImmersion_iBdryMid C hN3 hcop_pe
  exact IsClosedImmersion.comp _ _

lemma cuspSectionMid_eq_specEval_comp_iBdry {pe : ℕ} [NeZero pe]
    {B : RLocCyclotomicBridge p hm hcop E} (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (c : CuspOrbits pe m) :
    Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : CuspOrbits pe m ↦ B.RLoc) c)) ≫
        iBdry C hcop_pe =
      cuspSectionMid C hcop_pe c := by
  let eZ := asIso (AlgebraicGeometry.sigmaSpec (fun _ : CuspOrbits pe m ↦ CommRingCat.of B.RLoc))
  have h1 := AlgebraicGeometry.ι_sigmaSpec (fun _ : CuspOrbits pe m ↦ CommRingCat.of B.RLoc) c
  change Spec.map _ ≫ eZ.inv ≫ iBdryMid C hcop_pe = _
  rw [← h1, Category.assoc]
  change Limits.Sigma.ι _ c ≫ (eZ.hom ≫ eZ.inv) ≫ iBdryMid C hcop_pe = _
  rw [Iso.hom_inv_id, Category.id_comp]
  exact Limits.Sigma.ι_comp_desc _ c

lemma iBdry_over {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe) :
    iBdry C hcop_pe ≫ (yMid B (dvd_mul_left m pe) ↘ Spec (.of B.RLoc)) =
      Spec.map (CommRingCat.ofHom (Pi.constRingHom (CuspOrbits pe m) B.RLoc)) := by
  let F : CuspOrbits pe m → CommRingCat := fun _ ↦ CommRingCat.of B.RLoc
  let eZ := asIso (AlgebraicGeometry.sigmaSpec F)
  change (eZ.inv ≫ iBdryMid C hcop_pe) ≫ (yMid B (dvd_mul_left m pe) ↘ Spec (.of B.RLoc)) = _
  rw [Category.assoc, Iso.inv_comp_eq, iBdryMid_over]
  refine Limits.Sigma.hom_ext _ _ fun c ↦ ?_
  rw [Limits.Sigma.ι_comp_desc, ← Category.assoc]
  rw [show eZ.hom = AlgebraicGeometry.sigmaSpec F from rfl, AlgebraicGeometry.ι_sigmaSpec,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change _ = Spec.map (CommRingCat.ofHom (RingHom.id B.RLoc))
  rw [CommRingCat.ofHom_id, Spec.map_id]

end BoundaryImmersion
end Lib.HilbertModularForms.Silliman.DegreeOne
