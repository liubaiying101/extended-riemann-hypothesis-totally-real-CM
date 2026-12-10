module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenCuspChart
import Lib.HilbertModularForms.Geometry.Classical.X1.CuspSmoothDescent
import Lib.HilbertModularForms.Geometry.Classical.X1.CuspTateDescent
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspSmoothHelpers
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenModuli
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenSmoothAlg
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenSmoothBase
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenSmoothIC
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenTameSmooth
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.StrictHenselization.IndEtale
import TauCeti.RingTheory.StrictHenselization.ResidueField

/-!
# Global Smoothness and Regularity of `xOneGen O hM'4 hM'`

Proves smoothness of `xOneGen O hM'4 hM' ↘ Spec O` at every point (combining
`smooth_finiteChartGen` away from the cusp `sInfGen = 0` with `infCuspLoc_exists_smooth_open`
via Abhyankar's lemma and `CuspSmoothDescent`), and deduces `isRegularLocalRing_stalk_xOneGen`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section CuspSmooth

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [Algebra ℤ_[2] O]
variable {M' : ℕ} [NeZero M']

lemma infCuspLoc_exists_smooth_open [IsDomain (yOneBaseRing O M')] (hM'4 : 4 ≤ M')
    (hM' : IsUnit (M' : O)) (hM'5 : 5 ≤ M')
    (q : PrimeSpectrum (infChartGenCuspLoc O hM'4 hM'))
    (hqf : algebraMap (projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM'))
      (infChartGenCuspLoc O hM'4 hM') (sInfGen O hM'4 hM') ∈ q.asIdeal) :
    ∃ U : (Spec (.of (infChartGenCuspLoc O hM'4 hM'))).Opens,
      q ∈ U ∧ Smooth (U.ι ≫ Spec.algebraMap O (infChartGenCuspLoc O hM'4 hM')) := by
  let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
  let R := cuspBaseJ O
  let Rf := cuspBaseJLoc O
  let B := infChartGenCuspLoc O hM'4 hM'
  let Y := yOneBaseJLoc O M'
  let toB : R →+* B := (cuspBaseJToInfChartGen O hM'4 hM').toRingHom
  let toBY : B →+* Y := infChartGenCuspToY O hM'4 hM'
  let toRfY₀ : Localization.Away (cuspParamJ O) →+* Y :=
    IsLocalization.Away.lift (cuspParamJ O) (infChartGenCuspToY_comp_cuspBaseJ_param O hM'4 hM')
  let toRfY : Rf →+* Y :=
    (cuspBaseJLocToAway (algebraMap (yOneBaseRing O M') Y (jUniv O M'))
      (yOneBaseJLoc_isUnit O M')).toRingHom
  let toRY : R →+* Y := toRfY.comp (algebraMap R Rf)
  have hrf_eq : toRfY = toRfY₀ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (cuspParamJ O))
    refine IsLocalization.ringHom_ext (Submonoid.powers (1 + 1728 * Polynomial.X : O[X])) ?_
    refine Polynomial.ringHom_ext' ?_ ?_
    · ext r
      change toRfY (algebraMap O Rf r) = toRfY₀ (algebraMap R _ (algebraMap O R r))
      have hL : toRfY (algebraMap O Rf r) = algebraMap (yOneBaseRing O M') Y (baseToYOneRingHom O M' r) :=
        (cuspBaseJLocToAway (algebraMap (yOneBaseRing O M') Y (jUniv O M'))
          (yOneBaseJLoc_isUnit O M')).commutes r
      have hR : toRfY₀ (algebraMap R _ (algebraMap O R r)) =
          algebraMap (yOneBaseRing O M') Y (baseToYOneRingHom O M' r) := by
        dsimp only [toRfY₀]
        rw [IsLocalization.Away.lift_eq, RingHom.comp_apply]
        change infChartGenCuspToY O hM'4 hM'
          ((cuspBaseJToInfChartGen O hM'4 hM') (algebraMap O R r)) = _
        rw [(cuspBaseJToInfChartGen O hM'4 hM').commutes r]
        have hcomp : algebraMap O B r =
            algebraMap (projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM')) B
              (algebraMap O
                (projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM')) r) :=
          (IsScalarTower.algebraMap_apply O _ B r).symm
        rw [hcomp, infChartGenCuspToY_inf]
        exact (infGenToY O hM'4 hM').commutes r
      exact hL.trans hR.symm
    · have hL : toRfY (algebraMap R Rf (cuspParamJ O)) = infGenToY O hM'4 hM' (sInfGen O hM'4 hM') := by
        have hu : IsUnit (algebraMap (yOneBaseRing O M') Y (jUniv O M' - 1728)) := by
          rw [map_sub, map_ofNat]
          exact (IsUnit.mul_iff.mp (yOneBaseJLoc_isUnit O M')).2
        refine hu.mul_right_cancel ?_
        rw [infGenToY_s_mul O hM'4 hM']
        change (cuspBaseJLocToAway (algebraMap (yOneBaseRing O M') Y (jUniv O M'))
            (yOneBaseJLoc_isUnit O M')) (cuspBaseJLoc_tj O) *
          algebraMap (yOneBaseRing O M') Y (jUniv O M' - 1728) = 1
        rw [cuspBaseJLocToAway_tj, map_sub, map_ofNat]
        have hspec : ((IsUnit.mul_iff.mp (yOneBaseJLoc_isUnit O M')).2.unit : Y) =
            algebraMap (yOneBaseRing O M') Y (jUniv O M') - 1728 :=
          (IsUnit.mul_iff.mp (yOneBaseJLoc_isUnit O M')).2.unit_spec
        conv_lhs => rhs; rw [← hspec]
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hR : toRfY₀ (algebraMap R _ (cuspParamJ O)) = infGenToY O hM'4 hM' (sInfGen O hM'4 hM') := by
        dsimp only [toRfY₀]
        rw [IsLocalization.Away.lift_eq]
        change infChartGenCuspToY O hM'4 hM' ((cuspBaseJToInfChartGen O hM'4 hM') (cuspParamJ O)) = _
        rw [cuspBaseJToInfChartGen_param O hM'4 hM', infChartGenCuspToY_inf]
      exact hL.trans hR.symm
  have htory_eq : toBY.comp toB = toRY := by
    ext r
    change toBY (toB r) = toRfY (algebraMap R Rf r)
    rw [hrf_eq]
    dsimp only [toRfY₀]
    exact (IsLocalization.Away.lift_eq (cuspParamJ O)
      (infChartGenCuspToY_comp_cuspBaseJ_param O hM'4 hM') r).symm
  let instRB : Algebra R B := toB.toAlgebra
  let _ : SMul R B := instRB.toSMul
  let _ : Algebra B Y := toBY.toAlgebra
  have hic_eq : (letI : Algebra R Y := (toBY.comp toB).toAlgebra; IsIntegralClosure B R Y) =
      (letI : Algebra R Y := toRY.toAlgebra; IsIntegralClosure B R Y) :=
    congrArg (fun f : R →+* Y ↦ letI : Algebra R Y := f.toAlgebra; IsIntegralClosure B R Y) htory_eq
  have hic_orig : (letI : Algebra R Y := (toBY.comp toB).toAlgebra; IsIntegralClosure B R Y) :=
    letI : Algebra R Y := (toBY.comp toB).toAlgebra
    isIntegralClosure_infChartGenCuspLoc O hM'4 hM'
  let _ : Algebra R Y := toRY.toAlgebra
  let _ : Algebra Rf Y := toRfY.toAlgebra
  have _ : IsScalarTower R B Y := .of_algebraMap_eq fun r ↦ (RingHom.congr_fun htory_eq r).symm
  have _ : IsScalarTower R Rf Y := .of_algebraMap_eq fun _ ↦ rfl
  have hfin_RB : Module.Finite R B := module_finite_infChartGenCuspLoc O hM'4 hM'
  have hlfp_OB : LocallyOfFinitePresentation (Spec.algebraMap O B) :=
    locallyOfFinitePresentation_infChartGenCuspLoc O hM'4 hM'
  have _ : IsIntegralClosure B R Y := Eq.mp hic_eq hic_orig
  have _ : Module.Finite Rf Y := by
    have hfin₀ : @Module.Finite Rf Y _ _ toRfY₀.toAlgebra.toModule :=
      module_finite_yOneBaseJLoc O hM'4 hM'
    exact Eq.mp (congrArg (fun f : Rf →+* Y ↦ @Module.Finite Rf Y _ _ f.toAlgebra.toModule)
      hrf_eq.symm) hfin₀
  have _ : Algebra.Etale Rf Y := etale_yOneBaseJLoc O hM'4 hM'
  have hqf' : cuspParamJ O ∈ Ideal.comap toB q.asIdeal := by
    rw [Ideal.mem_comap]
    change (cuspBaseJToInfChartGen O hM'4 hM') (cuspParamJ O) ∈ q.asIdeal
    rw [cuspBaseJToInfChartGen_param]
    exact hqf
  refine exists_smooth_open_of_mem_cusp (O := O) (R := R) (B := B) (cuspParamJ O)
    (fun 𝔭 _ hf𝔭 ↦ ?_) q hqf'
  let _ : Field (cuspBaseJ O ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  let Ω := SeparableClosure (cuspBaseJ O ⧸ 𝔭)
  let _ : Algebra (cuspBaseJ O) Ω :=
    ((algebraMap (cuspBaseJ O ⧸ 𝔭) Ω).comp (Ideal.Quotient.mk 𝔭)).toAlgebra
  have _ : IsScalarTower (cuspBaseJ O) (cuspBaseJ O ⧸ 𝔭) Ω := .of_algebraMap_eq fun _ ↦ rfl
  have hprops := cuspJ_atPrime_props 𝔭 hf𝔭
  have hreg := strictHenselization_regular_dim_quot (Ω := Ω) 𝔭 hf𝔭
  refine exists_smooth_cusp_open_neighborhood (O := O) (R := R) (B := B) (Ω := Ω) 𝔭
    (f := cuspParamJ O) ?_ (fun E₀ _ _ _ _ _ e he _ ↦ smooth_standardTameCover_cuspJ e he)
  let D := StrictHenselization.algebra R Ω
  let _ : Algebra O D := ((algebraMap R D).comp (algebraMap O R)).toAlgebra
  have _ : IsScalarTower O R D := .of_algebraMap_eq fun _ ↦ rfl
  let fD : D := algebraMap R D (cuspParamJ O)
  have _ : IsRegularLocalRing D := hreg.1
  have _ : IsDomain D := inferInstance
  have hdim1 : 1 ≤ ringKrullDim D := hreg.2.1
  have hdim2 : ringKrullDim D ≤ 2 := hreg.2.2.1
  have _ : IsRegularRing (D ⧸ Ideal.span {fD}) := hreg.2.2.2.1
  have hchar_quot : CharZero (D ⧸ Ideal.span {fD}) := hreg.2.2.2.2
  have hf_mem : fD ∈ maximalIdeal D := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h0 : StrictHenselization.toTarget R Ω fD = 0 := by
      dsimp only [fD]
      rw [(StrictHenselization.toTarget R Ω).commutes (cuspParamJ O)]
      change algebraMap (R ⧸ 𝔭) Ω (Ideal.Quotient.mk 𝔭 (cuspParamJ O)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf𝔭, map_zero]
    exact not_isUnit_zero (h0 ▸ hu.map (StrictHenselization.toTarget R Ω).toRingHom)
  let Af := D ⊗[R] Rf
  let Sf := D ⊗[R] Y
  let toBY_alg : B →ₐ[R] Y := { toRingHom := toBY, commutes' := fun r ↦ RingHom.congr_fun htory_eq r }
  let _ : Algebra Af Sf :=
    (Algebra.TensorProduct.map (AlgHom.id R D) (IsScalarTower.toAlgHom R Rf Y)).toRingHom.toAlgebra
  let _ : Algebra (D ⊗[R] B) Sf :=
    (Algebra.TensorProduct.map (AlgHom.id R D) toBY_alg).toRingHom.toAlgebra
  have _ : IsScalarTower D (D ⊗[R] B) Sf := .of_algebraMap_eq fun d ↦ by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply]
    change d ⊗ₜ[R] (1 : Y) =
      (Algebra.TensorProduct.map (AlgHom.id R D) toBY_alg) (d ⊗ₜ[R] (1 : B))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  have _ : IsScalarTower D Af Sf := .of_algebraMap_eq fun d ↦ by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply]
    change d ⊗ₜ[R] (1 : Y) =
      (Algebra.TensorProduct.map (AlgHom.id R D) (IsScalarTower.toAlgHom R Rf Y)) (d ⊗ₜ[R] (1 : Rf))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  have _ : IsIntegralClosure (D ⊗[R] B) D Sf :=
    isIntegralClosure_strictHenselization_tensor (R := R) (B := B) (Ω := Ω) (Sf := Y)
      fun d b ↦ by
        change (Algebra.TensorProduct.map (AlgHom.id R D) toBY_alg) (d ⊗ₜ[R] b) = _
        rw [Algebra.TensorProduct.map_tmul]; rfl
  let A₀ := Localization.AtPrime 𝔭
  let eκ : (R ⧸ 𝔭) ≃+* ResidueField A₀ :=
    (IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔭 A₀).toRingEquiv
  let _ : Algebra (ResidueField A₀) Ω :=
    ((algebraMap (R ⧸ 𝔭) Ω).comp eκ.symm.toRingHom).toAlgebra
  let _ : Algebra A₀ Ω :=
    ((algebraMap (ResidueField A₀) Ω).comp (residue A₀)).toAlgebra
  have _ : IsScalarTower A₀ (ResidueField A₀) Ω := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower R A₀ Ω := .of_algebraMap_eq fun r ↦ by
    have heκ : eκ.symm (residue A₀ (algebraMap R A₀ r)) = Ideal.Quotient.mk 𝔭 r := by
      apply eκ.injective; rw [eκ.apply_symm_apply]; rfl
    change algebraMap R Ω r = (algebraMap (R ⧸ 𝔭) Ω) (eκ.symm (residue A₀ (algebraMap R A₀ r)))
    rw [heκ]; exact IsScalarTower.algebraMap_apply R (R ⧸ 𝔭) Ω r
  have _ : IsLocalHom (algebraMap A₀ Ω) := ⟨fun x hx ↦ by
    by_contra hnu
    have hx_m : x ∈ maximalIdeal A₀ := mem_maximalIdeal _ |>.mpr hnu
    have hr0 : residue A₀ x = 0 := (residue_eq_zero_iff x).mpr hx_m
    have h0 : algebraMap A₀ Ω x = 0 := by
      rw [IsScalarTower.algebraMap_apply A₀ (ResidueField A₀) Ω]
      change (algebraMap (ResidueField A₀) Ω) (residue A₀ x) = 0
      rw [hr0, map_zero]
    exact not_isUnit_zero (h0 ▸ hx)⟩
  have _ : Algebra.IsSeparable (ResidueField A₀) Ω := ⟨fun α ↦ by
    have hsep : (minpoly (R ⧸ 𝔭) α).Separable := Algebra.IsSeparable.isSeparable (R ⧸ 𝔭) α
    have hmap : ((minpoly (R ⧸ 𝔭) α).map eκ.toRingHom).Separable := hsep.map
    refine Polynomial.Separable.of_dvd hmap (minpoly.dvd (ResidueField A₀) α ?_)
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap (ResidueField A₀) Ω).comp eκ.toRingHom = algebraMap (R ⧸ 𝔭) Ω := by
      ext x; simp [RingHom.algebraMap_toAlgebra]
    rw [hcomp]; exact minpoly.aeval (R ⧸ 𝔭) α⟩
  let _ : Algebra Rf Af :=
    (Algebra.TensorProduct.includeRight (R := R) (A := D) (B := Rf)).toRingHom.toAlgebra
  have hRfAf : ∀ r : Rf, algebraMap Rf Af r = (1 : D) ⊗ₜ[R] r := fun _ ↦ rfl
  let e_AfY_fwdRing : (Af ⊗[Rf] Y) →+* Sf :=
    Algebra.TensorProduct.liftRingHom (algebraMap Af Sf)
      (Algebra.TensorProduct.includeRight (R := R) (A := D) (B := Y)).toRingHom
      (RingHom.ext fun r ↦ by
        change (algebraMap Af Sf) (algebraMap Rf Af r) = (1 : D) ⊗ₜ[R] algebraMap Rf Y r
        rw [hRfAf]
        change (Algebra.TensorProduct.map (AlgHom.id R D) (IsScalarTower.toAlgHom R Rf Y))
          ((1 : D) ⊗ₜ[R] r) = (1 : D) ⊗ₜ[R] algebraMap Rf Y r
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        rfl)
  let e_AfY_fwd : (Af ⊗[Rf] Y) →ₐ[Af] Sf :=
    { toRingHom := e_AfY_fwdRing
      commutes' := fun a ↦ by
        change e_AfY_fwdRing (a ⊗ₜ[Rf] 1) = algebraMap Af Sf a
        dsimp only [e_AfY_fwdRing]
        rw [Algebra.TensorProduct.liftRingHom_tmul, map_one, mul_one] }
  let e_AfY_bwdRing : Sf →+* (Af ⊗[Rf] Y) :=
    Algebra.TensorProduct.liftRingHom
      ((Algebra.TensorProduct.includeLeft (R := Rf) (S := Rf) (A := Af) (B := Y)).toRingHom.comp
        (algebraMap D Af))
      (Algebra.TensorProduct.includeRight (R := Rf) (A := Af) (B := Y)).toRingHom
      (RingHom.ext fun r ↦ by
        simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply R D Af]
        have h1 : algebraMap R Af r = algebraMap R Rf r • (1 : Af) := by
          rw [Algebra.TensorProduct.algebraMap_apply, ← mul_one (algebraMap R D r),
            ← Algebra.smul_def, _root_.TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
            ← hRfAf, Algebra.smul_def, mul_one]
        show (Algebra.TensorProduct.includeLeft (R := Rf) (S := Rf) (A := Af) (B := Y))
            (algebraMap R Af r) =
          (Algebra.TensorProduct.includeRight (R := Rf) (A := Af) (B := Y)) (algebraMap R Y r)
        rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
          h1, _root_.TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          ← IsScalarTower.algebraMap_apply R Rf Y])
  let e_AfY_bwd : Sf →ₐ[Af] (Af ⊗[Rf] Y) :=
    { toRingHom := e_AfY_bwdRing
      commutes' := fun a ↦ by
        induction a using TensorProduct.inductionOn with
        | add x y hx hy =>
          change e_AfY_bwdRing (algebraMap Af Sf x) = algebraMap Af (Af ⊗[Rf] Y) x at hx
          change e_AfY_bwdRing (algebraMap Af Sf y) = algebraMap Af (Af ⊗[Rf] Y) y at hy
          change e_AfY_bwdRing (algebraMap Af Sf (x + y)) = algebraMap Af (Af ⊗[Rf] Y) (x + y)
          rw [(algebraMap Af Sf).map_add, e_AfY_bwdRing.map_add,
            (algebraMap Af (Af ⊗[Rf] Y)).map_add, hx, hy]
        | tmul d r =>
          change e_AfY_bwdRing (d ⊗ₜ[R] algebraMap Rf Y r) = (d ⊗ₜ[R] r) ⊗ₜ[Rf] 1
          dsimp only [e_AfY_bwdRing]
          rw [Algebra.TensorProduct.liftRingHom_tmul, RingHom.comp_apply]
          change (algebraMap D Af d ⊗ₜ[Rf] (1 : Y)) * ((1 : Af) ⊗ₜ[Rf] algebraMap Rf Y r) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          have h1 : algebraMap Rf Y r = r • (1 : Y) := by rw [Algebra.smul_def, mul_one]
          rw [h1, ← _root_.TensorProduct.smul_tmul, Algebra.smul_def, hRfAf,
            Algebra.TensorProduct.algebraMap_apply]
          change (((1 : D) ⊗ₜ[R] r) * (d ⊗ₜ[R] (1 : Rf))) ⊗ₜ[Rf] (1 : Y) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] }
  let e_AfY : (Af ⊗[Rf] Y) ≃ₐ[Af] Sf :=
    AlgEquiv.ofAlgHom e_AfY_fwd e_AfY_bwd
      (by
        apply AlgHom.toRingHom_injective; apply RingHom.ext; intro x
        induction x using TensorProduct.inductionOn with
        | add a b ha hb =>
          change e_AfY_fwdRing (e_AfY_bwdRing a) = a at ha
          change e_AfY_fwdRing (e_AfY_bwdRing b) = b at hb
          change e_AfY_fwdRing (e_AfY_bwdRing (a + b)) = a + b
          rw [e_AfY_bwdRing.map_add, e_AfY_fwdRing.map_add, ha, hb]
        | tmul d y =>
          change e_AfY_fwdRing (e_AfY_bwdRing (d ⊗ₜ[R] y)) = d ⊗ₜ[R] y
          dsimp only [e_AfY_bwdRing]
          rw [Algebra.TensorProduct.liftRingHom_tmul, e_AfY_fwdRing.map_mul, RingHom.comp_apply]
          have hL' : (Algebra.TensorProduct.includeLeft (R := Rf) (S := Rf) (A := Af) (B := Y)).toRingHom
              (algebraMap D Af d) = algebraMap D Af d ⊗ₜ[Rf] (1 : Y) := rfl
          have hR' : (Algebra.TensorProduct.includeRight (R := Rf) (A := Af) (B := Y)).toRingHom
              y = (1 : Af) ⊗ₜ[Rf] y := rfl
          rw [hL', hR']
          dsimp only [e_AfY_fwdRing]
          rw [Algebra.TensorProduct.liftRingHom_tmul, Algebra.TensorProduct.liftRingHom_tmul,
            map_one, mul_one, map_one, one_mul]
          change algebraMap Af Sf (algebraMap D Af d) * (1 ⊗ₜ[R] y) = d ⊗ₜ[R] y
          rw [Algebra.TensorProduct.algebraMap_apply]
          change (Algebra.TensorProduct.map (AlgHom.id R D) (IsScalarTower.toAlgHom R Rf Y))
              (d ⊗ₜ[R] 1) * (1 ⊗ₜ[R] y) = d ⊗ₜ[R] y
          rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])
      (by
        apply AlgHom.toRingHom_injective; apply RingHom.ext; intro x
        induction x using TensorProduct.inductionOn with
        | add a b ha hb =>
          change e_AfY_bwdRing (e_AfY_fwdRing a) = a at ha
          change e_AfY_bwdRing (e_AfY_fwdRing b) = b at hb
          change e_AfY_bwdRing (e_AfY_fwdRing (a + b)) = a + b
          rw [e_AfY_fwdRing.map_add, e_AfY_bwdRing.map_add, ha, hb]
        | tmul a y =>
          change e_AfY_bwdRing (e_AfY_fwdRing (a ⊗ₜ[Rf] y)) = a ⊗ₜ[Rf] y
          dsimp only [e_AfY_fwdRing]
          rw [Algebra.TensorProduct.liftRingHom_tmul]
          change e_AfY_bwdRing (algebraMap Af Sf a * ((1 : D) ⊗ₜ[R] y)) = a ⊗ₜ[Rf] y
          rw [e_AfY_bwdRing.map_mul]
          have h1 : e_AfY_bwdRing (algebraMap Af Sf a) = a ⊗ₜ[Rf] 1 := e_AfY_bwd.commutes a
          rw [h1]
          dsimp only [e_AfY_bwdRing]
          rw [Algebra.TensorProduct.liftRingHom_tmul, RingHom.comp_apply, map_one]
          have hL1 : (Algebra.TensorProduct.includeLeft (R := Rf) (S := Rf) (A := Af) (B := Y)).toRingHom
              (1 : Af) = (1 : Af) ⊗ₜ[Rf] (1 : Y) := rfl
          have hRy : (Algebra.TensorProduct.includeRight (R := Rf) (A := Af) (B := Y)).toRingHom
              y = (1 : Af) ⊗ₜ[Rf] y := rfl
          rw [hL1, hRy, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, mul_one, one_mul, one_mul])
  have _ : Algebra.Etale Af Sf := Algebra.Etale.of_equiv e_AfY
  have _ : Module.Finite Af Sf := Module.Finite.equiv e_AfY.toLinearEquiv
  let D₀ := StrictHenselization.algebra A₀ Ω
  let _ : Algebra R D₀ := ((algebraMap A₀ D₀).comp (algebraMap R A₀)).toAlgebra
  have _ : IsScalarTower R A₀ D₀ := .of_algebraMap_eq fun _ ↦ rfl
  let e_DA : D ≃ₐ[R] D₀ := strictHenselization_equiv_atPrime 𝔭
  have _ : IsLocalHom (algebraMap A₀ D₀) := StrictHenselization.isLocalHom_algebraMap A₀ Ω
  have _ : Module.FaithfullyFlat A₀ D₀ := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have _ : IsSepClosed (ResidueField D₀) := StrictHenselization.isSepClosed_residueField A₀ Ω
  have _ : IsSepClosed (ResidueField D) :=
    IsSepClosed.of_ringEquiv (IsLocalRing.ResidueField.mapEquiv e_DA.symm.toRingEquiv)
  have hf₀ : fD ∈ nonZeroDivisors D := by
    refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ ?_
    have hinj_D₀ : Function.Injective (algebraMap A₀ D₀) :=
      FaithfulSMul.algebraMap_injective A₀ D₀
    have _ : IsDomain R := isDomain_cuspBaseJ O
    have hinj_RA₀ : Function.Injective (algebraMap R A₀) :=
      IsLocalization.injective A₀ 𝔭.primeCompl_le_nonZeroDivisors
    have hf_ne : cuspParamJ O ≠ 0 := fun h ↦ by
      have hg_ne : (1 + 1728 * Polynomial.X : O[X]) ≠ 0 := fun hz ↦ by
        have hc := congrArg (Polynomial.eval 0) hz; simp at hc
      exact Polynomial.X_ne_zero (IsLocalization.injective R
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg_ne)) (h.trans (map_zero _).symm))
    apply hf_ne
    apply hinj_RA₀
    apply hinj_D₀
    rw [← IsScalarTower.algebraMap_apply R A₀ D₀, ← e_DA.commutes (cuspParamJ O)]
    change e_DA fD = (algebraMap A₀ D₀) ((algebraMap R A₀) 0)
    rw [h0, map_zero, map_zero, map_zero]
  refine isFiniteProductOfStandardTameCovers_of_cusp_tate D hdim1 hdim2 hf_mem hf₀
    hchar_quot M' hM'5 (by simpa using hM'.map (algebraMap O D)) ((tateJCurve O).baseChange D)
    (by
      show IsUnit ((tateJCurve O).map (algebraMap R D)).c₄
      rw [WeierstrassCurve.map_c₄]; exact (isUnit_tateJCurve_c4 O).map (algebraMap R D))
    (by
      show IsUnit ((tateJCurve O).map (algebraMap R D)).c₆
      rw [WeierstrassCurve.map_c₆]; exact (isUnit_tateJCurve_c6 O).map (algebraMap R D))
    (((isUnit_one_add_1728_cuspParamJ O).pow 2).map (algebraMap R D)).unit
    (w := 1) (by decide)
    (by
      show ((tateJCurve O).map (algebraMap R D)).Δ = _
      rw [WeierstrassCurve.map_Δ, tateJCurve_delta, map_mul, pow_one]
      rfl)
    Af Sf fun K _ _ Ω₁ _ _ _ _ _ g htor s ↦
      tateJCurve_hmod_yOneBaseJLoc O hM'4 hM' D K Ω₁ g (fun P ↦ by
        obtain ⟨Q, hQ⟩ := htor P
        exact ⟨Q.1, hQ⟩) s

end CuspSmooth

end Lib.HilbertModularForms.Geometry.Classical.X1
