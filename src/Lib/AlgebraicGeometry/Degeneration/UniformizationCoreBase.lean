module

public import Lib.AlgebraicGeometry.Degeneration.FormalGroupChartBase
public import Lib.AlgebraicGeometry.Degeneration.PadicTorusExp
public import Lib.AlgebraicGeometry.Degeneration.PolyannulusOps
public import Lib.AlgebraicGeometry.Degeneration.SmoothGroupCharts
public import Lib.AlgebraicGeometry.Degeneration.TorusOpenSubgroup
public import Lib.General.Geometry.LineBundles
public import Lib.General.Geometry.ProjectiveSpace
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.RingTheory.Henselian
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Units

/-!
# Core Analytic-Algebraic Bridges for Non-Archimedean Uniformization

1. `polyannulusToTateBall` and `restrictedEval₂_polyannulusToTateBall`: analytic chart hom
   `Polyannulus K g (unit g) →ₐ[K] K{X / r_an}` via `1 + torusExpSeries`.
2. `exists_analytic_chart_map_of_spec_hom`: pulls back `Spec (Polyannulus K g (unit g)) ⟶ A`
   (`1 ↦ 1`) into a `GroupChartAtOne` chart `Γ(A, W₀) →ₐ[K] K{X / r_an}`.
3. `baseChange_parallelogramLaw`: transfers the `New.Pic` parallelogram law along base change.
4. `exists_uniformizer_ext_of_pow`: finite extension adjoining an `m_rat`-th root of `ϖ : K₁`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry MvPowerSeries TauCeti.MvPowerSeries
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Lib.AlgebraicGeometry.Degeneration

section PolyannulusToTateBall

private instance instFactConstUCB {σ : Type*} {ε : ℝ} [h : Fact (0 < ε)] (i : σ) :
    Fact (0 < (fun _ : σ ↦ ε) i) := h

/-- Helper properties of `1 + rescaled(torusExpSeries K g i)` in `K{X / r_an}`. -/
theorem isUnit_one_add_rescaledTorusExp {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [CharZero K] {g : ℕ} {r_an : ℝ} (hr0 : 0 < r_an)
    (hr_exp : r_an ≤ torusExpRadius K g) [Fact (0 < r_an)] (i : Fin g) :
    let E_i : IsRestricted.subring (R := K) (fun _ : Fin g ↦ r_an) :=
      ⟨(torusExpSeries K g i : MvPowerSeries (Fin g) K),
        isRestricted_of_le hr0.le hr_exp (torusExpSeries K g i).2⟩
    ‖E_i‖ ≤ r_an ∧ ‖1 + E_i‖ ≤ 1 ∧ ‖Ring.inverse (1 + E_i)‖ = 1 ∧ IsUnit (1 + E_i) := by
  intro E_i
  have hE_norm : ‖E_i‖ ≤ r_an := by
    have hbd := norm_rescaled_le_of_constantCoeff_zero hr_exp (torusExpSeries K g i) (torusExpSeries_constantCoeff i)
    have hle := hbd.trans (mul_le_mul_of_nonneg_left (norm_torusExpSeries_le i) (div_nonneg hr0.le torusExpRadius_pos.le))
    rwa [div_mul_cancel₀ _ torusExpRadius_pos.ne'] at hle
  have hE_lt : ‖(1 + E_i) - ⟨C (1 : K), isRestricted_C _ 1⟩‖ < ‖(1 : K)‖ := by
    have heq : (1 + E_i : IsRestricted.subring (R := K) (fun _ : Fin g ↦ r_an)) -
        ⟨C (1 : K), isRestricted_C _ 1⟩ = E_i := Subtype.ext (by simp [E_i])
    rw [heq, norm_one]; exact hE_norm.trans_lt (hr_exp.trans_lt torusExpRadius_mem_Ioo.2)
  have h1_le : ‖1 + E_i‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max 1 E_i).trans
    (max_le (by simp) (hE_norm.trans (hr_exp.trans torusExpRadius_mem_Ioo.2.le)))
  have hinv_eq : ‖Ring.inverse (1 + E_i)‖ = 1 := by
    have h := norm_inverse_of_norm_sub_C_lt (a := (1 : K))
      ((TauCeti.isNormMulUnit_iff (1 : K)).mpr ⟨isUnit_one, fun _ ↦ by simp⟩) hE_lt
    simpa using h
  exact ⟨hE_norm, h1_le, hinv_eq, isUnit_of_norm_sub_C_lt hE_lt⟩

/-- The unit `1 + torusExpSeries K g i` in `K{X / r_an}` for `0 < r_an ≤ torusExpRadius K g`. -/
def rescaledTorusExpUnit {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [CharZero K] {g : ℕ} {r_an : ℝ} (hr0 : 0 < r_an)
    (hr_exp : r_an ≤ torusExpRadius K g) [Fact (0 < r_an)] (i : Fin g) :
    (IsRestricted.subring (R := K) (fun _ : Fin g ↦ r_an))ˣ :=
  (isUnit_one_add_rescaledTorusExp hr0 hr_exp i).2.2.2.unit

private lemma norm_evalChar_rescaledTorusExp_le_one {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [CharZero K] {g : ℕ} {r_an : ℝ} (hr0 : 0 < r_an)
    (hr_exp : r_an ≤ torusExpRadius K g) [Fact (0 < r_an)] (m : Fin g → ℤ) :
    ‖((evalChar m (rescaledTorusExpUnit hr0 hr_exp) :
        (IsRestricted.subring (R := K) (fun _ : Fin g ↦ r_an))ˣ) :
        IsRestricted.subring (R := K) (fun _ : Fin g ↦ r_an))‖ ≤ 1 := by
  let B := IsRestricted.subring (R := K) (fun _ : Fin g ↦ r_an)
  let u := rescaledTorusExpUnit hr0 hr_exp
  have hmul1 {x y : B} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_mul hx hy (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hpow (i : Fin g) (z : ℤ) : ‖((u i ^ z : Bˣ) : B)‖ ≤ 1 := by
    have hbd := isUnit_one_add_rescaledTorusExp hr0 hr_exp i
    have hu1 : ‖(u i : B)‖ ≤ 1 := by change ‖((IsUnit.unit _ : Bˣ) : B)‖ ≤ 1; rw [IsUnit.unit_spec]; exact hbd.2.1
    have hu_inv : ‖((u i)⁻¹ : Bˣ).val‖ ≤ 1 := by
      have heq : (((u i)⁻¹ : Bˣ) : B) = Ring.inverse (u i : B) := (Ring.inverse_unit (u i)).symm
      rw [heq]; change ‖Ring.inverse ((IsUnit.unit _ : Bˣ) : B)‖ ≤ 1; rw [IsUnit.unit_spec]; exact hbd.2.2.1.le
    cases z with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
      induction n with | zero => simp | succ n ih => rw [pow_succ]; exact hmul1 ih hu1
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
      induction (n + 1) with | zero => simp | succ k ih => rw [pow_succ]; exact hmul1 ih hu_inv
  change ‖((∏ i : Fin g, u i ^ m i : Bˣ) : B)‖ ≤ 1; rw [Units.coe_prod]
  induction (Finset.univ : Finset (Fin g)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha]; exact hmul1 (hpow a (m a)) ih

/-- Summability of the Laurent series defining `polyannulusToTateBall`. -/
theorem summable_polyannulusToTateBall {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [CharZero K] {g : ℕ} {r_an : ℝ} (hr0 : 0 < r_an)
    (hr_exp : r_an ≤ torusExpRadius K g) [Fact (0 < r_an)]
    (f : Polyannulus K g (PolyannulusRadii.unit g)) :
    Summable fun m : Fin g → ℤ ↦
      algebraMap K (IsRestricted.subring (R := K) (fun _ : Fin g ↦ r_an)) (f.coeff m) *
        (evalChar m (rescaledTorusExpUnit hr0 hr_exp)).val := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun m ↦ ?_)
    (by simpa [PolyannulusRadii.unit, polyannulusWeight_one] using f.tendsto_zero))
  exact (norm_mul_le _ _).trans ((mul_le_mul (norm_algebraMap_isRestrictedSubring _).le
    (norm_evalChar_rescaledTorusExp_le_one hr0 hr_exp m) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _))

/-- The analytic `K`-algebra homomorphism `Polyannulus K g (unit g) →ₐ[K] K{X / r_an}` sending
`X_i ↦ 1 + torusExpSeries K g i`. -/
def polyannulusToTateBall {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] {g : ℕ} {r_an : ℝ} (hr0 : 0 < r_an)
    (hr_exp : r_an ≤ torusExpRadius K g) [Fact (0 < r_an)] :
    Polyannulus K g (PolyannulusRadii.unit g) →ₐ[K]
      IsRestricted.subring (R := K) (fun _ : Fin g ↦ r_an) :=
  let B := IsRestricted.subring (R := K) (fun _ : Fin g ↦ r_an)
  let u := rescaledTorusExpUnit hr0 hr_exp
  let toFun (f : Polyannulus K g (PolyannulusRadii.unit g)) : B :=
    ∑' m : Fin g → ℤ, algebraMap K B (f.coeff m) * (evalChar m u).val
  have hmon (m : Fin g → ℤ) (c : K) :
      toFun (Polyannulus.monomial (PolyannulusRadii.unit g) m c) = algebraMap K B c * (evalChar m u).val := by
    dsimp only [toFun]; rw [tsum_eq_single m fun n hn ↦ by simp [Polyannulus.monomial_coeff, hn]]
    simp only [Polyannulus.monomial_coeff, ↓reduceIte]
  Polyannulus.boundedAlgHom (A := B) toFun
    (fun f h ↦ by
      dsimp only [toFun]; simp_rw [Polyannulus.add_coeff, map_add, add_mul]
      exact (summable_polyannulusToTateBall hr0 hr_exp f).tsum_add (summable_polyannulusToTateBall hr0 hr_exp h))
    (fun c f ↦ by
      dsimp only [toFun]; simp_rw [Polyannulus.smul_coeff, Algebra.smul_def, map_mul, mul_assoc]
      exact ((summable_polyannulusToTateBall hr0 hr_exp f).hasSum.mul_left (algebraMap K B c)).tsum_eq)
    (fun f ↦ IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg f) fun m ↦ (norm_mul_le _ _).trans <| by
      have hc : ‖f.coeff m‖ ≤ ‖f‖ := by simpa [PolyannulusRadii.unit, polyannulusWeight_one] using Polyannulus.norm_coeff_mul_weight_le f m
      exact (mul_le_mul ((norm_algebraMap_isRestrictedSubring _).le.trans hc)
        (norm_evalChar_rescaledTorusExp_le_one hr0 hr_exp m) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _))
    (by rw [← Polyannulus.monomial_zero_one, hmon, map_one, one_mul,
      show evalChar (0 : Fin g → ℤ) u = 1 from Finset.prod_eq_one fun _ _ ↦ zpow_zero _]; rfl)
    (fun m₁ m₂ c₁ c₂ ↦ by rw [Polyannulus.monomial_mul, hmon, hmon, hmon, map_mul, evalChar_add, Units.val_mul]; ring)

/-- Evaluating `polyannulusToTateBall f` at `z` (`∀ i, ‖z i‖ ≤ r_an`) agrees with
`Polyannulus.eval` at `torusExpPt z`. -/
theorem restrictedEval₂_polyannulusToTateBall
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    {g : ℕ} {r_an : ℝ} (hr0 : 0 < r_an) (hr_exp : r_an ≤ torusExpRadius K g) [Fact (0 < r_an)]
    (z : Fin g → K) (hz : ∀ i, ‖z i‖ ≤ r_an) (f : Polyannulus K g (PolyannulusRadii.unit g)) :
    MvPowerSeries.restrictedEval₂ (RingHom.id K) z (fun _ ↦ le_rfl) hz
      (polyannulusToTateBall hr0 hr_exp f) =
    Polyannulus.eval (PolyannulusRadii.unit g)
      (torusExpPt ⟨z, fun i ↦ (hz i).trans hr_exp⟩)
      (fun i ↦ ⟨(torusExpPt_mem_unitTorus _ i).ge, (torusExpPt_mem_unitTorus _ i).le⟩) f := by
  let B := IsRestricted.subring (R := K) (fun _ : Fin g ↦ r_an)
  let ev : B →ₐ[K] K := { restrictedEval₂ (RingHom.id K) z (fun _ ↦ le_rfl) hz with commutes' := fun a ↦ by simp [B] }
  have hcont : Continuous ev := AddMonoidHomClass.continuous_of_bound ev 1 fun b ↦
    (norm_restrictedEval₂_le _ _ _ _ b).trans_eq (one_mul _).symm
  have hts := ((summable_polyannulusToTateBall hr0 hr_exp f).hasSum.map ev.toAddMonoidHom hcont).tsum_eq
  have hev_u (i : Fin g) : Units.map ev.toMonoidHom (rescaledTorusExpUnit hr0 hr_exp i) =
      torusExpPt ⟨z, fun j ↦ (hz j).trans hr_exp⟩ i := Units.ext <| by
    change ev (1 + ⟨(torusExpSeries K g i : MvPowerSeries (Fin g) K), _⟩) =
      1 + restrictedEval₂ (RingHom.id K) z (fun _ ↦ le_rfl) (fun j ↦ (hz j).trans hr_exp) (torusExpSeries K g i)
    rw [map_add, map_one]; simp only [ev, AlgHom.coe_mk]; erw [restrictedEval₂_apply, restrictedEval₂_apply]
  have h_apply : ev (polyannulusToTateBall hr0 hr_exp f) =
      ev.toAddMonoidHom (∑' m : Fin g → ℤ, algebraMap K B (f.coeff m) * (evalChar m (rescaledTorusExpUnit hr0 hr_exp)).val) := rfl
  rw [show restrictedEval₂ (RingHom.id K) z (fun _ ↦ le_rfl) hz (polyannulusToTateBall hr0 hr_exp f) =
      ev (polyannulusToTateBall hr0 hr_exp f) from rfl, h_apply, ← hts, Polyannulus.eval_apply]
  refine tsum_congr fun m ↦ ?_
  change ev (algebraMap K B (f.coeff m) * (evalChar m (rescaledTorusExpUnit hr0 hr_exp)).val) = _
  rw [map_mul, ev.commutes, Algebra.algebraMap_self, RingHom.id_apply]; congr 1
  change (Units.map ev.toMonoidHom (evalChar m (rescaledTorusExpUnit hr0 hr_exp))).val =
    (evalChar m (torusExpPt ⟨z, fun j ↦ (hz j).trans hr_exp⟩)).val
  rw [map_evalChar]; congr 1; exact congrArg (evalChar m) (funext hev_u)

end PolyannulusToTateBall

section ChartMapOfSpecHom

private def rescaleBall {σ K : Type*} [NormedCommRing K] [IsUltrametricDist K] {r s : ℝ} (hr : 0 ≤ r) (hsr : r ≤ s) :
    IsRestricted.subring (R := K) (fun _ : σ ↦ s) →ₐ[K] IsRestricted.subring (R := K) (fun _ : σ ↦ r) where
  toFun f := ⟨(f : MvPowerSeries σ K), isRestricted_of_le hr hsr f.property⟩
  map_one' := Subtype.ext rfl; map_mul' _ _ := Subtype.ext rfl; map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl; commutes' _ := Subtype.ext rfl

private lemma rescaleBall_polyannulusToTateBall {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [CharZero K] {g : ℕ} {r s : ℝ}
    (hr0 : 0 < r) (hsr : r ≤ s) (hs_exp : s ≤ torusExpRadius K g) [Fact (0 < r)] [Fact (0 < s)]
    (f : Polyannulus K g (PolyannulusRadii.unit g)) :
    rescaleBall hr0.le hsr (polyannulusToTateBall (hr0.trans_le hsr) hs_exp f) =
      polyannulusToTateBall hr0 (hsr.trans hs_exp) f := by
  let ψ := rescaleBall (σ := Fin g) (K := K) hr0.le hsr
  have hbd (b) : ‖ψ b‖ ≤ ‖b‖ := norm_le_iff.mpr fun t ↦
    (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg hr0.le _)
      fun _ _ ↦ pow_le_pow_left₀ hr0.le hsr _) (norm_nonneg _)).trans (norm_coeff_mul_prod_le b t)
  have hcont : Continuous ψ := AddMonoidHomClass.continuous_of_bound ψ 1 fun b ↦ (hbd b).trans_eq (one_mul _).symm
  have hts := ((summable_polyannulusToTateBall (hr0.trans_le hsr) hs_exp f).hasSum.map ψ.toAddMonoidHom hcont).tsum_eq
  have h_apply : ψ (polyannulusToTateBall (hr0.trans_le hsr) hs_exp f) =
      ψ.toAddMonoidHom (∑' m : Fin g → ℤ, algebraMap K _ (f.coeff m) * (evalChar m (rescaledTorusExpUnit (hr0.trans_le hsr) hs_exp)).val) := rfl
  have h_rhs : polyannulusToTateBall hr0 (hsr.trans hs_exp) f =
      ∑' m : Fin g → ℤ, algebraMap K _ (f.coeff m) * (evalChar m (rescaledTorusExpUnit hr0 (hsr.trans hs_exp))).val := rfl
  rw [h_apply, ← hts, h_rhs]; refine tsum_congr fun m ↦ ?_
  change ψ (algebraMap K _ (f.coeff m) * (evalChar m (rescaledTorusExpUnit (hr0.trans_le hsr) hs_exp)).val) = _
  rw [map_mul, ψ.commutes]; congr 1
  change (Units.map ψ.toMonoidHom (evalChar m (rescaledTorusExpUnit (hr0.trans_le hsr) hs_exp))).val =
    (evalChar m (rescaledTorusExpUnit hr0 (hsr.trans hs_exp))).val
  have h_u (j : Fin g) : Units.map ψ.toMonoidHom (rescaledTorusExpUnit (hr0.trans_le hsr) hs_exp j) =
      rescaledTorusExpUnit hr0 (hsr.trans hs_exp) j := Units.ext <| by
    change ψ (1 + ⟨(torusExpSeries K g j : MvPowerSeries (Fin g) K), _⟩) =
      1 + ⟨(torusExpSeries K g j : MvPowerSeries (Fin g) K), _⟩
    rw [map_add, map_one]; rfl
  rw [map_evalChar]; congr 1; exact congrArg (evalChar m) (funext h_u)

/-- Given a morphism `u_unit : Spec (Polyannulus K g (unit g)) ⟶ A` over `Spec K` mapping `1` to `1`,
pulls back `G.W₀` to an analytic chart map `Γ(A, G.W₀) →ₐ[K] K{X / r_an}` for some `0 < r_an ≤ torusExpRadius K g`. -/
theorem exists_analytic_chart_map_of_spec_hom
    {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    {g : ℕ} (A : Over (Spec (CommRingCat.of K))) [GrpObj A]
    {W_init : A.left.Opens} (G : GroupChartAtOne g A W_init)
    (u_unit : Over.mk (Spec.algebraMap K (Polyannulus K g (PolyannulusRadii.unit g))) ⟶ A)
    (hu_one : Spec.map (CommRingCat.ofHom (Polyannulus.eval (PolyannulusRadii.unit g)
      (1 : Fin g → Kˣ) (fun i ↦ by simp [PolyannulusRadii.unit])).toRingHom) ≫ u_unit.left =
      (1 : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ A).left) :
    ∃ (r_an : ℝ) (_ : 0 < r_an) (_ : r_an ≤ torusExpRadius K g),
      letI := A.hom.sectionsAlgebra G.W₀
      ∃ ψ_u : Γ(A.left, G.W₀) →ₐ[K] IsRestricted.subring (R := K) (fun _ : Fin g ↦ r_an),
        ∀ (z : Fin g → K) (hz : ∀ i, ‖z i‖ ≤ r_an),
          let ev_z : IsRestricted.subring (R := K) (fun _ : Fin g ↦ r_an) →ₐ[K] K :=
            { restrictedEval₂ (RingHom.id K) z (fun _ ↦ le_rfl) hz with commutes' := fun a ↦ by simp }
          Spec.map (CommRingCat.ofHom (Polyannulus.eval (PolyannulusRadii.unit g)
            (torusExpPt ⟨z, fun i ↦ (hz i).trans ‹r_an ≤ torusExpRadius K g›⟩)
            (fun i ↦ ⟨(torusExpPt_mem_unitTorus _ i).ge, (torusExpPt_mem_unitTorus _ i).le⟩)).toRingHom) ≫
            u_unit.left = (G.pointOfAlgHom (ev_z.comp ψ_u)).left := by
  let := A.hom.sectionsAlgebra G.W₀
  let P₁ := Polyannulus K g (PolyannulusRadii.unit g)
  let ev₁ : P₁ →ₐ[K] K := Polyannulus.eval (PolyannulusRadii.unit g) 1 (fun i ↦ by simp [PolyannulusRadii.unit])
  let x₁ : Spec (.of P₁) := Spec.map (CommRingCat.ofHom ev₁.toRingHom) (IsLocalRing.closedPoint K)
  have hone_left : (1 : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ A).left = (MonObj.one (X := A)).left := by
    change (CartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec (CommRingCat.of K)))) ≫ η[A]).left = _
    rw [Over.comp_left, show (CartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec (CommRingCat.of K))))).left = 𝟙 _ by simp, Category.id_comp]
  have hx₁_mem : x₁ ∈ u_unit.left ⁻¹ᵁ G.W₀ := by
    change (Spec.map (CommRingCat.ofHom ev₁.toRingHom) ≫ u_unit.left) (IsLocalRing.closedPoint K) ∈ G.W₀
    rw [hu_one, hone_left]; exact G.e0_mem_W₀
  obtain ⟨s, hs_le, hx₁_s⟩ := (isAffineOpen_top (Spec (.of P₁))).exists_basicOpen_le ⟨x₁, hx₁_mem⟩ trivial
  let f : P₁ := (Scheme.ΓSpecIso (.of P₁)).hom s
  have hbasic_eq : (Spec (.of P₁)).basicOpen s = PrimeSpectrum.basicOpen f := by rw [basicOpen_eq_of_affine']
  have hf_ev₁ : ev₁ f ≠ 0 := fun h0 ↦ by
    have hx₁_b : PrimeSpectrum.comap ev₁.toRingHom (IsLocalRing.closedPoint K) ∈ PrimeSpectrum.basicOpen f := by
      have h' : x₁ ∈ (Spec (.of P₁)).basicOpen s := hx₁_s
      rw [hbasic_eq] at h'; exact h'
    exact (PrimeSpectrum.mem_basicOpen f _).mp hx₁_b (by simp [h0])
  have hlands : New.LandsIn (Spec.map (CommRingCat.ofHom (algebraMap P₁ (Localization.Away f))) ≫ u_unit.left) G.W₀ := by
    intro y _; refine hs_le (hbasic_eq ▸ ?_)
    have hy : Spec.map (CommRingCat.ofHom (algebraMap P₁ (Localization.Away f))) y ∈
        (Spec.map (CommRingCat.ofHom (algebraMap P₁ (Localization.Away f)))).opensRange := ⟨y, rfl⟩
    rwa [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of P₁) f] at hy
  have h_alg : CommRingCat.ofHom (algebraMap K Γ(A.left, G.W₀)) ≫
      New.PointFn.evalSection (Spec.map (CommRingCat.ofHom (algebraMap P₁ (Localization.Away f))) ≫ u_unit.left) hlands =
      CommRingCat.ofHom ((algebraMap P₁ (Localization.Away f)).comp (algebraMap K P₁)) := by
    refine Spec.map_injective ?_
    rw [Spec.map_comp, ← A.hom.fromSpec_toSpec G.W₀_affine, ← Category.assoc,
      New.PointFn.map_evalSection_fromSpec G.W₀_affine hlands, Category.assoc, u_unit.w]
    dsimp only [Over.mk_hom, Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let φ_loc : Γ(A.left, G.W₀) →ₐ[K] Localization.Away f :=
    { (New.PointFn.evalSection _ hlands).hom with commutes' := fun c ↦ RingHom.congr_fun (congrArg CommRingCat.Hom.hom h_alg) c }
  have hφ_loc : Spec.map (CommRingCat.ofHom φ_loc.toRingHom) ≫ G.W₀_affine.fromSpec =
      Spec.map (CommRingCat.ofHom (algebraMap P₁ (Localization.Away f))) ≫ u_unit.left :=
    New.PointFn.map_evalSection_fromSpec G.W₀_affine hlands
  let r₀ := torusExpRadius K g; have hr₀ : 0 < r₀ := torusExpRadius_pos; let F₀ := polyannulusToTateBall hr₀ le_rfl f
  have hcc_F₀ : constantCoeff (F₀ : MvPowerSeries (Fin g) K) = ev₁ f := by
    have hz0 : ∀ i : Fin g, ‖(0 : Fin g → K) i‖ ≤ r₀ := fun _ ↦ by simp [hr₀.le]
    have h1 := restrictedEval₂_polyannulusToTateBall hr₀ le_rfl 0 hz0 f
    have h0 : ∀ t : Fin g →₀ ℕ, t ≠ 0 → TauCeti.Huber.weightedEvalTerm (RingHom.id K) (0 : Fin g → K) F₀ t = 0 := fun t ht ↦ by
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp ht
      rw [TauCeti.Huber.weightedEvalTerm_def, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj]), mul_zero]
    have heq : TauCeti.Huber.weightedEvalTerm (RingHom.id K) (0 : Fin g → K) F₀ 0 = constantCoeff (F₀ : MvPowerSeries (Fin g) K) := by
      rw [TauCeti.Huber.weightedEvalTerm_def]; simp [coeff_zero_eq_constantCoeff_apply]
    have h2 : restrictedEval₂ (RingHom.id K) (0 : Fin g → K) (fun _ ↦ le_rfl) hz0 F₀ = constantCoeff (F₀ : MvPowerSeries (Fin g) K) :=
      (hasSum_restrictedEval₂ (RingHom.id K) (0 : Fin g → K) (fun _ ↦ le_rfl) hz0 F₀).unique (heq ▸ hasSum_single 0 fun t ht ↦ h0 t ht)
    rw [h2] at h1
    have hcongr : ∀ (x₁ x₂ : Fin g → Kˣ) (hx₁ : _) (hx₂ : _), x₁ = x₂ →
        Polyannulus.eval (PolyannulusRadii.unit g) x₁ hx₁ f = Polyannulus.eval (PolyannulusRadii.unit g) x₂ hx₂ f :=
      fun _ _ _ _ h ↦ by subst h; rfl
    exact h1.trans (hcongr _ 1 _ _ torusExpPt_zero)
  let D := F₀ - algebraMap K _ (ev₁ f)
  have hcc_D : constantCoeff (D : MvPowerSeries (Fin g) K) = 0 := by
    dsimp [D]; rw [coe_algebraMap_isRestrictedSubring, map_sub, hcc_F₀, constantCoeff_C, sub_self]
  let r_an : ℝ := min r₀ (r₀ * (‖ev₁ f‖ / 2) / (‖D‖ + 1))
  have hf_norm : 0 < ‖ev₁ f‖ := norm_pos_iff.mpr hf_ev₁; have hr_an : 0 < r_an := by positivity
  have hr_an_le : r_an ≤ r₀ := min_le_left _ _; have : Fact (0 < r_an) := ⟨hr_an⟩
  let B_an := IsRestricted.subring (R := K) (fun _ : Fin g ↦ r_an); let F_an := polyannulusToTateBall hr_an hr_an_le f
  have hF_an_unit : IsUnit F_an := isUnit_of_norm_sub_C_lt (a := ev₁ f) <| by
    have hsc := congrArg (Subtype.val : _ → MvPowerSeries (Fin g) K) (rescaleBall_polyannulusToTateBall hr_an hr_an_le le_rfl f)
    have hdiff : F_an - ⟨C (ev₁ f), isRestricted_C _ _⟩ = rescaleBall hr_an.le hr_an_le D := Subtype.ext <| by
      change (F_an : MvPowerSeries (Fin g) K) - C (ev₁ f) = (D : MvPowerSeries (Fin g) K); rw [← hsc]; rfl
    rw [hdiff]
    calc ‖rescaleBall hr_an.le hr_an_le D‖ ≤ (r_an / r₀) * ‖D‖ := norm_rescaled_le_of_constantCoeff_zero hr_an_le D hcc_D
      _ ≤ ((r₀ * (‖ev₁ f‖ / 2) / (‖D‖ + 1)) / r₀) * ‖D‖ := by gcongr; exact min_le_right _ _
      _ = (‖ev₁ f‖ / 2) * (‖D‖ / (‖D‖ + 1)) := by field_simp [hr₀.ne']
      _ ≤ (‖ev₁ f‖ / 2) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith [norm_nonneg D])).mpr (by linarith)) (by positivity)
      _ < ‖ev₁ f‖ := by linarith
  let ψ_loc : Localization.Away f →ₐ[K] B_an :=
    IsLocalization.Away.liftAlgHom f (f := polyannulusToTateBall hr_an hr_an_le) hF_an_unit
  refine ⟨r_an, hr_an, hr_an_le, ψ_loc.comp φ_loc, fun z hz ↦ ?_⟩
  let ev_z : B_an →ₐ[K] K := { restrictedEval₂ (RingHom.id K) z (fun _ ↦ le_rfl) hz with commutes' := fun _ ↦ by simp [B_an] }
  change Spec.map (CommRingCat.ofHom _) ≫ u_unit.left =
    Spec.map (CommRingCat.ofHom (ev_z.comp (ψ_loc.comp φ_loc)).toRingHom) ≫ G.W₀_affine.fromSpec
  rw [show (ev_z.comp (ψ_loc.comp φ_loc)).toRingHom = (ev_z.toRingHom.comp ψ_loc.toRingHom).comp φ_loc.toRingHom from rfl,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hφ_loc, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3; ext g_el
  change Polyannulus.eval (PolyannulusRadii.unit g) (torusExpPt _) _ g_el =
    ev_z (ψ_loc (algebraMap P₁ (Localization.Away f) g_el))
  rw [IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
  exact (restrictedEval₂_polyannulusToTateBall hr_an hr_an_le z hz g_el).symm

end ChartMapOfSpecHom

section BaseChangeParallelogram

/-- Transfers the `New.Pic` parallelogram law on `(A, L)` along base change `b : S' ⟶ S`. -/
theorem baseChange_parallelogramLaw {S S' : Scheme.{0}} (b : S' ⟶ S)
    {κ : Type} (A : Over S) [GrpObj A] (L : New.LineBundle A.left κ)
    (hpar : ∀ ⦃T : Over S⦄ (x y : T ⟶ A),
      L.picClass.pull (x * y).left + L.picClass.pull (x * y⁻¹).left +
        2 • L.picClass.pull (1 : T ⟶ A).left =
      2 • (L.picClass.pull x.left + L.picClass.pull y.left)) :
    ∀ ⦃T : Over S'⦄ (x y : T ⟶ (Over.pullback b).obj A),
      (L.pull (Limits.pullback.fst A.hom b)).picClass.pull (x * y).left +
        (L.pull (Limits.pullback.fst A.hom b)).picClass.pull (x * y⁻¹).left +
        2 • (L.pull (Limits.pullback.fst A.hom b)).picClass.pull (1 : T ⟶ (Over.pullback b).obj A).left =
      2 • ((L.pull (Limits.pullback.fst A.hom b)).picClass.pull x.left +
        (L.pull (Limits.pullback.fst A.hom b)).picClass.pull y.left) := by
  intro T x y
  let push := TauCeti.GroupScheme.baseChangePointMulEquiv b (Grp.mk A) T
  have hpull (z : T ⟶ (Over.pullback b).obj A) :
      (L.pull (Limits.pullback.fst A.hom b)).picClass.pull z.left = L.picClass.pull (push z).left := by
    rw [← New.Pic.pull_picClass, ← New.Pic.pull_comp]
    exact congrArg (fun φ ↦ New.Pic.pull φ L.picClass)
      (TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left b (Grp.mk A) T z).symm
  rw [hpull (x * y), hpull (x * y⁻¹), hpull 1, hpull x, hpull y]
  erw [push.map_mul x y, push.map_mul x y⁻¹, push.map_inv y, push.map_one]
  exact hpar (push x) (push y)

end BaseChangeParallelogram

section UniformizerRootExtension

/-- Given `K₁` and `ϖ : K₁` with `0 < ‖ϖ‖` and `0 < m_rat`, constructs a finite extension `E₁ / K₁`
with an `m_rat`-th root `π_unif : E₁ˣ` of `ϖ` of norm `‖ϖ‖ ^ (1 / (m_rat : ℝ))` under
`spectralNorm.normedField K₁ E₁`. -/
theorem exists_uniformizer_ext_of_pow (K₁ : Type) [NontriviallyNormedField K₁]
    [IsUltrametricDist K₁] [CompleteSpace K₁] (ϖ : K₁) (hϖ0 : 0 < ‖ϖ‖)
    {m_rat : ℕ} (hm_rat : 0 < m_rat) :
    ∃ (E₁ : Type) (_ : Field E₁) (_ : Algebra K₁ E₁) (_ : Module.Finite K₁ E₁),
      let : NormedField E₁ := spectralNorm.normedField K₁ E₁
      ∃ π_unif : E₁ˣ,
        π_unif ^ m_rat = Units.mk0 (algebraMap K₁ E₁ ϖ) ((map_ne_zero _).mpr (norm_pos_iff.mp hϖ0)) ∧
        ‖(π_unif : E₁)‖ = ‖ϖ‖ ^ (1 / (m_rat : ℝ)) := by
  classical
  let p : Polynomial K₁ := Polynomial.X ^ m_rat - Polynomial.C ϖ
  let E₁ : Type := p.SplittingField
  have hf_split : (p.map (algebraMap K₁ E₁)).Splits := Polynomial.SplittingField.splits p
  have hdeg : (p.map (algebraMap K₁ E₁)).degree ≠ 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.degree_X_pow_sub_C hm_rat]
    exact Nat.cast_ne_zero.mpr hm_rat.ne'
  obtain ⟨r, hr⟩ := Polynomial.Splits.exists_eval_eq_zero hf_split hdeg
  rw [Polynomial.eval_map, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
    sub_eq_zero] at hr
  have hr0 : r ≠ 0 := fun h0 ↦ (norm_pos_iff.mp hϖ0)
    ((algebraMap K₁ E₁).injective (by simpa [h0, zero_pow hm_rat.ne'] using hr.symm))
  let π_unif : E₁ˣ := Units.mk0 r hr0
  let : NormedField E₁ := spectralNorm.normedField K₁ E₁
  let : NormedAlgebra K₁ E₁ := spectralNorm.normedAlgebra K₁ E₁
  have hpow : π_unif ^ m_rat = Units.mk0 (algebraMap K₁ E₁ ϖ) ((map_ne_zero _).mpr (norm_pos_iff.mp hϖ0)) :=
    Units.ext (by simpa [π_unif] using hr)
  have hnorm : ‖(π_unif : E₁)‖ = ‖ϖ‖ ^ (1 / (m_rat : ℝ)) := by
    have h1 : ‖(π_unif : E₁)‖ ^ m_rat = ‖ϖ‖ := by
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, hpow, Units.val_mk0, norm_algebraMap']
    have h2 := congrArg (fun t : ℝ ↦ t ^ (1 / (m_rat : ℝ))) h1
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hm_rat.ne'), Real.rpow_one] at h2
  exact ⟨E₁, inferInstance, inferInstance, inferInstance, π_unif, hpow, hnorm⟩

end UniformizerRootExtension

end Lib.AlgebraicGeometry.Degeneration
