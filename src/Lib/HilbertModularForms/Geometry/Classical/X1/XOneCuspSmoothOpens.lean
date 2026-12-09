module

public import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspChartBridge
public import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspCharts
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspChart2
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspChartHelpers
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspLoc
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspModuliBase
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspSmoothHelpers
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspTame13
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspTameSmooth
import Mathlib.Tactic.Lemma

/-!
# Smooth Open Neighborhoods on the Three Cusp Charts of `X₁(M')_O`

Applies `strictHenselization_atPrime_tame_covers` and `exists_smooth_open_of_mem_cusp` to the
three affine cusp charts `Spec (.of cuspChartRingᵢ)` (`i = 1, 2, 3`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section SmoothOpens

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable {M' : ℕ} [NeZero M'] [IsDomain (yOneBaseRing O M')] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O))

private lemma unit_in_yOne_of_finChart_dvd
    (d : projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM'))
    (hd : d ∣ finiteChartFiveDisc O h5M hM') :
    IsUnit (finiteChartToYOneRingHom O h5M hM' d) := by
  let := (finiteChartToYOneRingHom O h5M hM').toAlgebra
  exact isUnit_of_dvd_unit (map_dvd _ hd)
    (@IsLocalization.Away.algebraMap_isUnit _ _ _ _ (finiteChartToYOneRingHom O h5M hM').toAlgebra
      _ (isLocalization_away_finiteChartToYOne O h5M hM'))

private lemma finChart_cusp_exists_smooth_open
    (d_poly f_poly : O[X]) {a b w : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hw : 1 ≤ w)
    (hprod : polyToFinChart O h5M hM' d_poly ^ a * polyToFinChart O h5M hM' f_poly ^ b =
      finiteChartFiveDisc O h5M hM')
    (Rf : Type) [CommRing Rf] [Algebra O Rf] [Algebra (Localization.Away d_poly) Rf]
    [IsScalarTower O (Localization.Away d_poly) Rf]
    [IsLocalization.Away (algebraMap O[X] (Localization.Away d_poly) f_poly) Rf]
    (e_loc : yOneFiveRing O ≃ₐ[O] Rf)
    (he_poly : ∀ q : O[X], e_loc (algebraMap O[X] (yOneFiveRing O) q) =
      algebraMap (Localization.Away d_poly) Rf (algebraMap O[X] (Localization.Away d_poly) q))
    (E₀ : WeierstrassCurve (Localization.Away d_poly)) (C_var : WeierstrassCurve.VariableChange Rf)
    (hCE₀ : C_var • (WeierstrassCurve.tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).map
      e_loc.toRingEquiv.toRingHom = E₀.map (algebraMap (Localization.Away d_poly) Rf))
    (h_atPrime : ∀ (𝔭 : Ideal (Localization.Away d_poly)) [𝔭.IsPrime],
      algebraMap O[X] (Localization.Away d_poly) f_poly ∈ 𝔭 →
        IsRegularLocalRing (Localization.AtPrime 𝔭) ∧ 1 ≤ ringKrullDim (Localization.AtPrime 𝔭) ∧
          ringKrullDim (Localization.AtPrime 𝔭) ≤ 2 ∧ IsRegularRing (Localization.AtPrime 𝔭 ⧸
            Ideal.span {(algebraMap (Localization.Away d_poly) (Localization.AtPrime 𝔭)
              (algebraMap O[X] (Localization.Away d_poly) f_poly))}) ∧
          CharZero (Localization.AtPrime 𝔭 ⧸ Ideal.span {(algebraMap (Localization.Away d_poly)
            (Localization.AtPrime 𝔭) (algebraMap O[X] (Localization.Away d_poly) f_poly))}) ∧
          IsUnit (algebraMap (Localization.Away d_poly) (Localization.AtPrime 𝔭) E₀.c₄) ∧
          IsUnit (algebraMap (Localization.Away d_poly) (Localization.AtPrime 𝔭) E₀.c₆) ∧
          ∃ u : (Localization.AtPrime 𝔭)ˣ,
            algebraMap (Localization.Away d_poly) (Localization.AtPrime 𝔭) E₀.Δ =
              ↑u * algebraMap (Localization.Away d_poly) (Localization.AtPrime 𝔭)
                (algebraMap O[X] (Localization.Away d_poly) f_poly) ^ w)
    (h_tame : ∀ (E₁ : Type) [CommRing E₁] [Algebra O E₁] [Algebra (Localization.Away d_poly) E₁]
      [IsScalarTower O (Localization.Away d_poly) E₁]
      [Algebra.Etale (Localization.Away d_poly) E₁] (e : ℕ), 1 ≤ e → IsUnit (e : E₁) →
        Smooth (Spec.algebraMap O (TauCeti.standardTameCover E₁
          (algebraMap (Localization.Away d_poly) E₁ (algebraMap O[X] _ f_poly)) e)))
    (q : PrimeSpectrum (Localization.Away (polyToFinChart O h5M hM' d_poly)))
    (hqf : algebraMap O[X] (Localization.Away d_poly) f_poly ∈
      Ideal.comap (IsLocalization.Away.map (Localization.Away d_poly)
        (Localization.Away (polyToFinChart O h5M hM' d_poly))
        (polyToFinChart O h5M hM') d_poly) q.asIdeal) :
    ∃ U : (Spec (.of (Localization.Away (polyToFinChart O h5M hM' d_poly)))).Opens,
      q ∈ U ∧ Smooth (U.ι ≫ Spec.algebraMap O (Localization.Away (polyToFinChart O h5M hM' d_poly))) := by
  let R := Localization.Away d_poly; let f : R := algebraMap O[X] R f_poly
  let B := Localization.Away (polyToFinChart O h5M hM' d_poly)
  let toB : R →+* B := IsLocalization.Away.map R B (polyToFinChart O h5M hM') d_poly
  have htoB_eq : ∀ p : O[X], toB (algebraMap O[X] R p) =
      algebraMap _ B (polyToFinChart O h5M hM' p) := fun p ↦ by
    dsimp [toB, IsLocalization.Away.map]; exact IsLocalization.map_eq _ p
  have htower_OB : toB.comp (algebraMap O R) = algebraMap O B := RingHom.ext fun r ↦ by
    change toB (algebraMap O[X] R (Polynomial.C r)) =
      algebraMap (projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM')) B
        (finiteAlgHom O h5M hM' r)
    rw [htoB_eq, ← polyToFinChart_comp_C O h5M hM', RingHom.comp_apply]
  let : Algebra O B := inferInstance
  let : SMul O B := (inferInstance : Algebra O B).toSMul
  let : Algebra R B := toB.toAlgebra
  let : SMul R B := toB.toAlgebra.toSMul
  have : IsScalarTower O R B :=
    IsScalarTower.of_algebraMap_eq (R := O) (S := R) (A := B)
      (fun r ↦ (RingHom.congr_fun htower_OB r).symm)
  have hfin_RB : Module.Finite R B :=
    module_finite_localization_away (polyToFinChart O h5M hM') (polyToFinChart_finite O h5M hM') d_poly
  have : LocallyOfFinitePresentation (Spec.algebraMap O B) :=
    locallyOfFinitePresentation_of_finite_away O d_poly B toB htower_OB hfin_RB
  have hloc_Y : letI := (finiteChartToYOneRingHom O h5M hM').toAlgebra
      IsLocalization.Away (polyToFinChart O h5M hM' d_poly ^ a *
        polyToFinChart O h5M hM' f_poly ^ b) (yOneBaseRing O M') := by
    rw [hprod]; exact isLocalization_away_finiteChartToYOne O h5M hM'
  have hu_d : IsUnit (finiteChartToYOneRingHom O h5M hM' (polyToFinChart O h5M hM' d_poly)) :=
    unit_in_yOne_of_finChart_dvd O h5M hM' _ (hprod ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  have hu_f : IsUnit (finiteChartToYOneRingHom O h5M hM' (polyToFinChart O h5M hM' f_poly)) :=
    unit_in_yOne_of_finChart_dvd O h5M hM' _ (hprod ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)
  let toBY : B →+* yOneBaseRing O M' :=
    IsLocalization.Away.lift (g := finiteChartToYOneRingHom O h5M hM') (polyToFinChart O h5M hM' d_poly) hu_d
  let toRY : R →+* yOneBaseRing O M' := toBY.comp toB
  let toRfY : Rf →+* yOneBaseRing O M' := (yOneFiveToYOneRingHom O h5M hM').comp e_loc.symm.toRingHom
  have hR_poly : ∀ p : O[X], toRY (algebraMap O[X] R p) = toRfY (algebraMap R Rf (algebraMap O[X] R p)) := fun p ↦ by
    apply IsFractionRing.injective (yOneBaseRing O M') (xOneField O M')
    dsimp only [toRY, toRfY]
    rw [RingHom.comp_apply, htoB_eq, IsLocalization.Away.lift_eq, algebraMap_finiteChartToYOneRingHom,
      polyToFinChart_val, RingHom.comp_apply, ← he_poly p]
    rw [show e_loc.symm.toRingEquiv.toRingHom (e_loc (algebraMap O[X] (yOneFiveRing O) p)) =
      algebraMap O[X] (yOneFiveRing O) p from e_loc.symm_apply_apply _, polyToXOneField_eq]
  have hR_compat_fn : ∀ r : R, toRY r = toRfY (algebraMap R Rf r) := fun r ↦ by
    obtain ⟨k, p, hp⟩ := IsLocalization.Away.surj d_poly r
    have hmul_ry := congrArg toRY hp; have hmul_rf := congrArg (fun x ↦ toRfY (algebraMap R Rf x)) hp
    simp only [map_mul, map_pow] at hmul_ry hmul_rf; rw [← hR_poly p, ← hR_poly d_poly] at hmul_rf
    have hu_ry : IsUnit (toRY (algebraMap O[X] R d_poly)) := by
      simpa [toRY, htoB_eq, toBY, IsLocalization.Away.lift_eq] using hu_d
    exact (hu_ry.pow k).mul_right_cancel (hmul_ry.trans hmul_rf.symm)
  have hf_ne : f ≠ 0 := fun h0 ↦ not_isUnit_zero <| by
    have hu_ryf : IsUnit (toRY f) := by simpa [f, toRY, htoB_eq, toBY, IsLocalization.Away.lift_eq] using hu_f
    rwa [congrArg toRY h0, map_zero] at hu_ryf
  have hd_nz : polyToFinChart O h5M hM' d_poly ≠ 0 := fun h0 ↦ not_isUnit_zero <| by
    have h1 := congrArg (finiteChartToYOneRingHom O h5M hM') h0; rw [map_zero] at h1; rwa [h1] at hu_d
  have hM'_ge5 : 5 ≤ M' := Nat.le_of_dvd (NeZero.pos M') h5M
  let _ : Algebra R (yOneBaseRing O M') := toRY.toAlgebra
  let _ : Algebra Rf (yOneBaseRing O M') := toRfY.toAlgebra
  let _ : Algebra B (yOneBaseRing O M') := toBY.toAlgebra
  have _ : IsScalarTower R Rf (yOneBaseRing O M') :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := Rf) (A := yOneBaseRing O M') hR_compat_fn
  have _ : IsScalarTower R B (yOneBaseRing O M') :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := B) (A := yOneBaseRing O M') (fun _ ↦ rfl)
  have hcompat_rf : toRfY.comp e_loc.toRingHom = yOneFiveToYOneRingHom O h5M hM' := by ext x; simp [toRfY]
  have _ : Algebra.Etale Rf (yOneBaseRing O M') :=
    algebra_etale_of_yOneFive e_loc (yOneFiveToYOneRingHom O h5M hM') (etale_yOneFiveToYOneRingHom O h5M hM') toRfY hcompat_rf
  have _ : Module.Finite Rf (yOneBaseRing O M') :=
    module_finite_of_yOneFive e_loc (yOneFiveToYOneRingHom O h5M hM') (yOneFiveToYOneRingHom_finite O h5M hM') toRfY hcompat_rf
  have _ : IsIntegralClosure B R (yOneBaseRing O M') :=
    isIntegralClosure_cuspChart
      ({ toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
         map_add' := fun _ _ ↦ rfl } :
        projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM') →+* xOneField O M')
      Subtype.val_injective (polyToXOneField O h5M hM') (finiteChart_closed O h5M hM')
      (polyToFinChart O h5M hM') (polyToFinChart_val O h5M hM') d_poly hd_nz B toBY
      (fun c ↦ by simp only [toBY, IsLocalization.Away.lift_eq, algebraMap_finiteChartToYOneRingHom]; rfl)
      R toB htoB_eq toRY rfl hfin_RB
  have hd_poly_nz : d_poly ≠ 0 := fun h ↦ hd_nz (by simp [h])
  have _ : IsDomain R :=
    IsLocalization.isDomain_localization (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hd_poly_nz))
  have hcov := fun (𝔭 : Ideal R) [𝔭.IsMaximal] (hf𝔭 : f ∈ 𝔭) ↦
    strictHenselization_atPrime_tame_covers O R Rf B f hf_ne h5M hM' hM'_ge5 e_loc E₀ C_var hCE₀
      hR_compat_fn hw h_atPrime h_tame 𝔭 hf𝔭
  exact exists_smooth_open_of_mem_cusp (O := O) (R := R) (B := B) f hcov q hqf

/-- Every point on `cuspChartRing₁` over the cusp `X^5` has a smooth open neighborhood. -/
lemma cusp₁_exists_smooth_open (q : PrimeSpectrum (cuspChartRing₁ O h5M hM'))
    (hqf : cuspParam₁ O ∈ Ideal.comap (IsLocalization.Away.map (cuspBase₁ O)
      (cuspChartRing₁ O h5M hM') (polyToFinChart O h5M hM') (X ^ 2 + 11 * X - 1)) q.asIdeal) :
    ∃ U : (Spec (.of (cuspChartRing₁ O h5M hM'))).Opens,
      q ∈ U ∧ Smooth (U.ι ≫ Spec.algebraMap O (cuspChartRing₁ O h5M hM')) := by
  have hprod : polyToFinChart O h5M hM' (X ^ 2 + 11 * X - 1) ^ 1 *
      polyToFinChart O h5M hM' X ^ 5 = finiteChartFiveDisc O h5M hM' := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_pow, polyToFinChart_val, polyToFinChart_val]
    simp only [polyToXOneField, map_sub, map_add, map_pow, map_mul, map_ofNat, map_one,
      Polynomial.aeval_X, finiteChartFiveDisc, Subalgebra.coe_mul, Subalgebra.coe_pow,
      Subalgebra.coe_sub, Subalgebra.coe_add, Units.coe_integralClosureAdjoinGen]
    erw [show ((11 : projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM')) : xOneField O M') = 11 from rfl,
      show ((1 : projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM')) : xOneField O M') = 1 from rfl]; ring
  have _ : IsLocalization.Away (algebraMap O[X] (cuspBase₁ O) X) (Localization.Away (cuspParam₁ O)) :=
    show IsLocalization.Away (cuspParam₁ O) _ from inferInstance
  refine finChart_cusp_exists_smooth_open O h5M hM' (X ^ 2 + 11 * X - 1) X (w := 5)
    (by decide) (by decide) (by decide) hprod (Localization.Away (cuspParam₁ O)) (yOneFiveEquivLoc₁ O)
    (fun p ↦ by dsimp only [yOneFiveEquivLoc₁]; exact locAwayDoubleEquiv_apply_algebraMap _ _ _ _ _ _ p)
    (cuspCurve₁ O) 1 (by rw [one_smul]; exact cuspCurve₁_map_eq O)
    (fun 𝔭 _ hf ↦ cusp₁_atPrime_props 𝔭 hf)
    (fun E₁ _ _ _ _ _ e he1 he ↦ cusp₁_tame_smooth E₁ e he1 he) q hqf

/-- Every point on `cuspChartRing₂` over the cusp `X^2 + 11X - 1` has a smooth open neighborhood. -/
lemma cusp₂_exists_smooth_open (q : PrimeSpectrum (cuspChartRing₂ O h5M hM'))
    (hqf : cuspParam₂ O ∈ Ideal.comap (IsLocalization.Away.map (cuspBase₂ O)
      (cuspChartRing₂ O h5M hM') (polyToFinChart O h5M hM') X) q.asIdeal) :
    ∃ U : (Spec (.of (cuspChartRing₂ O h5M hM'))).Opens,
      q ∈ U ∧ Smooth (U.ι ≫ Spec.algebraMap O (cuspChartRing₂ O h5M hM')) := by
  have h5 : IsUnit (5 : O) := isUnit_of_dvd_unit (Nat.cast_dvd_cast h5M) hM'
  have hprod : polyToFinChart O h5M hM' X ^ 5 *
      polyToFinChart O h5M hM' (X ^ 2 + 11 * X - 1) ^ 1 = finiteChartFiveDisc O h5M hM' := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_pow, polyToFinChart_val, polyToFinChart_val]
    simp only [polyToXOneField, map_sub, map_add, map_pow, map_mul, map_ofNat, map_one,
      Polynomial.aeval_X, finiteChartFiveDisc, Subalgebra.coe_mul, Subalgebra.coe_pow,
      Subalgebra.coe_sub, Subalgebra.coe_add, Units.coe_integralClosureAdjoinGen]
    erw [show ((11 : projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM')) : xOneField O M') = 11 from rfl,
      show ((1 : projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM')) : xOneField O M') = 1 from rfl]; ring
  have _ : IsLocalization.Away (algebraMap O[X] (cuspBase₂ O) (X ^ 2 + 11 * X - 1))
      (Localization.Away (cuspParam₂ O)) :=
    show IsLocalization.Away (cuspParam₂ O) _ from inferInstance
  refine finChart_cusp_exists_smooth_open O h5M hM' X (X ^ 2 + 11 * X - 1) (w := 1)
    (by decide) (by decide) (by decide) hprod (Localization.Away (cuspParam₂ O)) (yOneFiveEquivLoc₂ O)
    (fun p ↦ by dsimp only [yOneFiveEquivLoc₂]; exact locAwayDoubleEquiv_apply_algebraMap _ _ _ _ _ _ p)
    (cuspCurve₂ O) 1 (by rw [one_smul]; exact cuspCurve₂_map_eq O)
    (fun 𝔭 _ hf ↦ cusp₂_atPrime_props h5 𝔭 hf)
    (fun E₁ _ _ _ _ _ e he1 he ↦ cusp₂_tame_smooth h5 E₁ e he1 he) q hqf

/-- Every point on `cuspChartRing₃` over the cusp `s = u⁻¹ = 0` has a smooth open neighborhood. -/
lemma cusp₃_exists_smooth_open (q : PrimeSpectrum (cuspChartRing₃ O h5M hM'))
    (hqf : cuspParam₃ O ∈ Ideal.comap (IsLocalization.Away.map (cuspBase₃ O)
      (cuspChartRing₃ O h5M hM') (polyInvToInfChart O h5M hM') (1 + 11 * X - X ^ 2)) q.asIdeal) :
    ∃ U : (Spec (.of (cuspChartRing₃ O h5M hM'))).Opens,
      q ∈ U ∧ Smooth (U.ι ≫ Spec.algebraMap O (cuspChartRing₃ O h5M hM')) := by
  let R := cuspBase₃ O
  let f : R := cuspParam₃ O
  let Rf := Localization.Away f
  let B := cuspChartRing₃ O h5M hM'
  let d_poly : O[X] := 1 + 11 * X - X ^ 2
  let toB : R →+* B := IsLocalization.Away.map R B (polyInvToInfChart O h5M hM') d_poly
  have htoB_eq : ∀ p : O[X], toB (algebraMap O[X] R p) =
      algebraMap _ B (polyInvToInfChart O h5M hM' p) := fun p ↦ by
    dsimp [toB, IsLocalization.Away.map]; exact IsLocalization.map_eq _ p
  have htower_OB : toB.comp (algebraMap O R) = algebraMap O B := RingHom.ext fun r ↦ by
    change toB (algebraMap O[X] R (Polynomial.C r)) =
      algebraMap (projectiveLineNormalization.infinityChart O (xOneCoord O h5M hM')) B
        (infinityAlgHom O h5M hM' r)
    rw [htoB_eq, ← polyInvToInfChart_comp_C O h5M hM', RingHom.comp_apply]
  let : Algebra O B := inferInstance
  let : SMul O B := (inferInstance : Algebra O B).toSMul
  let : Algebra R B := toB.toAlgebra
  let : SMul R B := toB.toAlgebra.toSMul
  have : IsScalarTower O R B :=
    IsScalarTower.of_algebraMap_eq (R := O) (S := R) (A := B)
      (fun r ↦ (RingHom.congr_fun htower_OB r).symm)
  have hfin_RB : Module.Finite R B :=
    module_finite_localization_away (polyInvToInfChart O h5M hM') (polyInvToInfChart_finite O h5M hM') d_poly
  have : LocallyOfFinitePresentation (Spec.algebraMap O B) :=
    locallyOfFinitePresentation_of_finite_away O d_poly B toB htower_OB hfin_RB
  let g_fin := (xOneCoord O h5M hM').integralClosureAdjoinGen O
  have hu_g : IsUnit (finiteChartToYOneRingHom O h5M hM' g_fin) :=
    unit_in_yOne_of_finChart_dvd O h5M hM' g_fin ⟨g_fin ^ 4 * (g_fin ^ 2 + 11 * g_fin - 1), by
      dsimp [finiteChartFiveDisc]; ring⟩
  have hu_quad : IsUnit (finiteChartToYOneRingHom O h5M hM' (g_fin ^ 2 + 11 * g_fin - 1)) :=
    unit_in_yOne_of_finChart_dvd O h5M hM' _ ⟨g_fin ^ 5, by dsimp [finiteChartFiveDisc]; ring⟩
  have hg_val : algebraMap (yOneBaseRing O M') (xOneField O M')
      (finiteChartToYOneRingHom O h5M hM' g_fin) = (xOneCoord O h5M hM' : xOneField O M') := by
    rw [algebraMap_finiteChartToYOneRingHom, Units.coe_integralClosureAdjoinGen]
  have hgu : finiteChartToYOneRingHom O h5M hM' g_fin * (↑hu_g.unit⁻¹ : yOneBaseRing O M') = 1 :=
    hu_g.mul_val_inv
  have hu_inv : algebraMap (yOneBaseRing O M') (xOneField O M') (↑hu_g.unit⁻¹ : yOneBaseRing O M') =
      ((xOneCoord O h5M hM' : xOneField O M')⁻¹) := by
    have hgx := congrArg (algebraMap (yOneBaseRing O M') (xOneField O M')) hgu
    rw [map_mul, map_one, hg_val] at hgx
    exact eq_inv_of_mul_eq_one_right hgx
  have hu_d3 : IsUnit (infChartToYOneRingHom O h5M hM' (polyInvToInfChart O h5M hM' d_poly)) := by
    have heq : infChartToYOneRingHom O h5M hM' (polyInvToInfChart O h5M hM' d_poly) =
        finiteChartToYOneRingHom O h5M hM' (g_fin ^ 2 + 11 * g_fin - 1) * (↑hu_g.unit⁻¹) ^ 2 := by
      apply IsFractionRing.injective (yOneBaseRing O M') (xOneField O M')
      rw [algebraMap_infChartToYOneRingHom, polyInvToInfChart_val, map_mul, map_pow,
        algebraMap_finiteChartToYOneRingHom, hu_inv]
      simp only [d_poly, g_fin, polyInvToXOneField, map_sub, map_add, map_one, map_mul, map_pow,
        map_ofNat, Polynomial.aeval_X, Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_pow,
        Subalgebra.coe_mul, Subalgebra.coe_one, Units.coe_integralClosureAdjoinGen,
        Units.val_inv_eq_inv_val]
      erw [show ((11 : projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM')) : xOneField O M') = 11 from rfl]
      field_simp [(xOneCoord O h5M hM').ne_zero]
    rw [heq]; exact hu_quad.mul (hu_g.unit⁻¹.isUnit.pow 2)
  have hu_s3 : IsUnit (infChartToYOneRingHom O h5M hM' (polyInvToInfChart O h5M hM' X)) := by
    have heq : infChartToYOneRingHom O h5M hM' (polyInvToInfChart O h5M hM' X) = ↑hu_g.unit⁻¹ := by
      apply IsFractionRing.injective (yOneBaseRing O M') (xOneField O M')
      rw [algebraMap_infChartToYOneRingHom, polyInvToInfChart_val, hu_inv]
      simp [polyInvToXOneField]
    rw [heq]; exact hu_g.unit⁻¹.isUnit
  let toBY : B →+* yOneBaseRing O M' :=
    IsLocalization.Away.lift (g := infChartToYOneRingHom O h5M hM')
      (polyInvToInfChart O h5M hM' d_poly) hu_d3
  let toRY : R →+* yOneBaseRing O M' := toBY.comp toB
  let toRfY : Rf →+* yOneBaseRing O M' := (yOneFiveToYOneRingHom O h5M hM').comp (yOneFiveEquivLoc₃ O).symm.toRingHom
  have hR_poly : ∀ p : O[X], toRY (algebraMap O[X] R p) =
      toRfY (algebraMap R Rf (algebraMap O[X] R p)) := by
    have hcomp : toRY.comp (algebraMap O[X] R) = toRfY.comp ((algebraMap R Rf).comp (algebraMap O[X] R)) := by
      apply Polynomial.ringHom_ext
      · intro r
        apply IsFractionRing.injective (yOneBaseRing O M') (xOneField O M')
        change algebraMap (yOneBaseRing O M') (xOneField O M') (toRY (algebraMap O R r)) =
          algebraMap (yOneBaseRing O M') (xOneField O M') (toRfY (algebraMap O Rf r))
        have hL : toRY (algebraMap O R r) = baseToYOneRingHom O M' r := by
          change toBY (toB (algebraMap O[X] R (Polynomial.C r))) = baseToYOneRingHom O M' r
          rw [htoB_eq]
          change toBY (algebraMap _ B ((polyInvToInfChart O h5M hM').comp Polynomial.C r)) = baseToYOneRingHom O M' r
          rw [polyInvToInfChart_comp_C, IsLocalization.Away.lift_eq]
          apply IsFractionRing.injective (yOneBaseRing O M') (xOneField O M')
          rw [algebraMap_infChartToYOneRingHom]
          change ((infinityAlgHom O h5M hM') r).val =
            algebraMap (yOneBaseRing O M') (xOneField O M') (algebraMap O (yOneBaseRing O M') r)
          rw [← IsScalarTower.algebraMap_apply O (yOneBaseRing O M') (xOneField O M')]; rfl
        have hR : toRfY (algebraMap O Rf r) = baseToYOneRingHom O M' r := by
          change (yOneFiveToYOneRingHom O h5M hM') ((yOneFiveEquivLoc₃ O).symm ((algebraMap O Rf) r)) = _
          rw [(AlgEquiv.symm_apply_eq (yOneFiveEquivLoc₃ O)).mpr
            (AlgEquiv.commutes (yOneFiveEquivLoc₃ O) r).symm, yOneFiveToYOneRingHom_comp_algebraMap]
        rw [hL, hR]
      · apply IsFractionRing.injective (yOneBaseRing O M') (xOneField O M')
        change algebraMap (yOneBaseRing O M') (xOneField O M') (toRY f) =
          algebraMap (yOneBaseRing O M') (xOneField O M') (toRfY (algebraMap R Rf f))
        have hL : algebraMap (yOneBaseRing O M') (xOneField O M') (toRY f) =
            ((xOneCoord O h5M hM' : xOneField O M')⁻¹) := by
          change algebraMap (yOneBaseRing O M') (xOneField O M')
            (toBY (toB (algebraMap O[X] R X))) = _
          rw [htoB_eq, IsLocalization.Away.lift_eq, algebraMap_infChartToYOneRingHom,
            polyInvToInfChart_val]; simp [polyInvToXOneField]
        have hR : algebraMap (yOneBaseRing O M') (xOneField O M') (toRfY (algebraMap R Rf f)) =
            ((xOneCoord O h5M hM' : xOneField O M')⁻¹) := by
          apply mul_right_cancel₀ (xOneCoord O h5M hM').ne_zero
          rw [inv_mul_cancel₀ (xOneCoord O h5M hM').ne_zero]
          have hparam : yOneFiveToLoc₃ O (yOneFiveParam O) * algebraMap R Rf f = 1 := by
            rw [yOneFiveToLoc₃_param]; exact (IsLocalization.Away.algebraMap_isUnit (S := Rf) f).unit.inv_mul
          have hs := congrArg toRfY hparam; rw [map_mul, map_one] at hs
          have heq : toRfY (yOneFiveToLoc₃ O (yOneFiveParam O)) =
              yOneFiveToYOneRingHom O h5M hM' (yOneFiveParam O) := by
            change yOneFiveToYOneRingHom O h5M hM' ((yOneFiveEquivLoc₃ O).symm ((yOneFiveEquivLoc₃ O) (yOneFiveParam O))) = _
            rw [(yOneFiveEquivLoc₃ O).symm_apply_apply]
          rw [heq] at hs
          have hms := congrArg (algebraMap (yOneBaseRing O M') (xOneField O M')) hs
          dsimp only [yOneFiveParam] at hms
          rw [map_mul, map_one, ← polyToXOneField_eq] at hms
          have hpx : polyToXOneField O h5M hM' (Polynomial.X : O[X]) =
              (xOneCoord O h5M hM' : xOneField O M') := by simp [polyToXOneField]
          rw [hpx, mul_comm] at hms; exact hms
        rw [hL, hR]
    intro p; exact RingHom.congr_fun hcomp p
  have hR_compat_fn : ∀ r : R, toRY r = toRfY (algebraMap R Rf r) := fun r ↦ by
    obtain ⟨k, p, hp⟩ := IsLocalization.Away.surj d_poly r
    have hmul_ry := congrArg toRY hp
    have hmul_rf := congrArg (fun x ↦ toRfY (algebraMap R Rf x)) hp
    simp only [map_mul, map_pow] at hmul_ry hmul_rf
    rw [← hR_poly p, ← hR_poly d_poly] at hmul_rf
    have hu_ry : IsUnit (toRY (algebraMap O[X] R d_poly)) := by
      simpa [toRY, htoB_eq, toBY, IsLocalization.Away.lift_eq] using hu_d3
    exact (hu_ry.pow k).mul_right_cancel (hmul_ry.trans hmul_rf.symm)
  have hf_ne : f ≠ 0 := fun h0 ↦ not_isUnit_zero <| by
    have h1 := congrArg toRY h0; rw [map_zero] at h1
    have hu_rys : IsUnit (toRY f) := by
      change IsUnit (toBY (toB (algebraMap O[X] R X)))
      rw [htoB_eq, IsLocalization.Away.lift_eq]; exact hu_s3
    rwa [h1] at hu_rys
  have hd_nz : polyInvToInfChart O h5M hM' d_poly ≠ 0 := fun h0 ↦ not_isUnit_zero <| by
    have h1 := congrArg (infChartToYOneRingHom O h5M hM') h0; rw [map_zero] at h1
    rwa [h1] at hu_d3
  have hM'_ge5 : 5 ≤ M' := Nat.le_of_dvd (NeZero.pos M') h5M
  let : Algebra R (yOneBaseRing O M') := toRY.toAlgebra
  let : Algebra Rf (yOneBaseRing O M') := toRfY.toAlgebra
  let : Algebra B (yOneBaseRing O M') := toBY.toAlgebra
  have : IsScalarTower R Rf (yOneBaseRing O M') :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := Rf) (A := yOneBaseRing O M')
      (fun r ↦ hR_compat_fn r)
  have : IsScalarTower R B (yOneBaseRing O M') :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := B) (A := yOneBaseRing O M') (fun _ ↦ rfl)
  have hcompat_rf : toRfY.comp (yOneFiveEquivLoc₃ O).toRingHom = yOneFiveToYOneRingHom O h5M hM' := by
    ext x; simp [toRfY]
  have : Algebra.Etale Rf (yOneBaseRing O M') :=
    algebra_etale_of_yOneFive (yOneFiveEquivLoc₃ O) (yOneFiveToYOneRingHom O h5M hM')
      (etale_yOneFiveToYOneRingHom O h5M hM') toRfY hcompat_rf
  have : Module.Finite Rf (yOneBaseRing O M') :=
    module_finite_of_yOneFive (yOneFiveEquivLoc₃ O) (yOneFiveToYOneRingHom O h5M hM')
      (yOneFiveToYOneRingHom_finite O h5M hM') toRfY hcompat_rf
  have : IsIntegralClosure B R (yOneBaseRing O M') :=
    isIntegralClosure_cuspChart
      ({ toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
         map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
        projectiveLineNormalization.infinityChart O (xOneCoord O h5M hM') →+* xOneField O M')
      Subtype.val_injective (polyInvToXOneField O h5M hM') (infinityChart_closed O h5M hM')
      (polyInvToInfChart O h5M hM') (polyInvToInfChart_val O h5M hM') d_poly hd_nz B toBY
      (fun c ↦ by simp only [toBY, IsLocalization.Away.lift_eq, algebraMap_infChartToYOneRingHom]; rfl)
      R toB htoB_eq toRY rfl hfin_RB
  let L₃ := Localization.Away (cuspParam₃ O)
  let u_s := (IsLocalization.Away.algebraMap_isUnit (S := L₃) (cuspParam₃ O)).unit
  let C₃ : WeierstrassCurve.VariableChange L₃ := { u := u_s⁻¹, r := 0, s := 0, t := 0 }
  have hd_poly_nz : d_poly ≠ 0 := fun h ↦ hd_nz (by simp [h])
  have _ : IsDomain R :=
    IsLocalization.isDomain_localization (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hd_poly_nz))
  have hcov := fun (𝔭 : Ideal R) [𝔭.IsMaximal] (hf𝔭 : f ∈ 𝔭) ↦
    strictHenselization_atPrime_tame_covers O R Rf B f hf_ne h5M hM' hM'_ge5 (yOneFiveEquivLoc₃ O)
      (cuspCurve₃ O) C₃ (cuspCurve₃_eq_variableChange O) hR_compat_fn (w := 5) (by decide)
      (fun 𝔭 _ hf ↦ cusp₃_atPrime_props 𝔭 hf)
      (fun E₁ _ _ _ _ _ e he1 (he : IsUnit (e : E₁)) ↦ @cusp₃_tame_smooth O _ E₁ _ _ _ _ _ e he1 he)
      𝔭 hf𝔭
  exact exists_smooth_open_of_mem_cusp (O := O) (R := R) (B := B) f hcov q hqf
end SmoothOpens
end Lib.HilbertModularForms.Geometry.Classical.X1
