module

public import Lib.HilbertModularForms.Analytic.Components
public import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisDiamondHelpers
public import Lib.HilbertModularForms.Eisenstein.GroupRingW
public import Lib.HilbertModularForms.Geometry.Engine.GaloisDescentQExp
public import Lib.HilbertModularForms.Geometry.Engine.IntegralDiamondFromAlgHMF
public import Lib.HilbertModularForms.Geometry.Engine.RatCurveGeometricPackage
public import Lib.HilbertModularForms.Geometry.Engine.RatModularCurveEngine
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.DirichletCharacter.Conductor
public import TauCeti.NumberTheory.DirichletCharacter.GaussSum
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
public import TauCeti.NumberTheory.LSeries.ZMod
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Dimension
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Subspace
public import TauCeti.NumberTheory.ModularForms.Integral.Diamond
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ModularForms.SlashActionRat
import Lib.HilbertModularForms.Geometry.Engine.RationalLatticeBridge
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! # Clauses 1 & 2 of `GeometricHMFEngineProp` for `F = ℚ` (`g = 1`) -/
@[expose] public section
noncomputable section
open CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm NumberField UpperHalfPlane IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti TauCeti.EisensteinSeries TauCeti.GlobalNumberFields Lib.HilbertModularForms
open scoped Manifold MatrixGroups ModularForm nonZeroDivisors NumberField
namespace Lib.HilbertModularForms.Geometry.Engine
section PolDataAndBridge
/-- Canonical `PolarizationData ℚ` with `t 1 = 1` and `ϖ 1 = 1`. -/
def ratDefaultPolData : PolarizationData ℚ where
  t _ := 1; mk_t c := by rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat c 1, map_one]
  ϖ _ := 1; toFractionalIdeal_ϖ _ := Units.ext <| by rw [map_one, Units.val_one, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, Units.val_one, inv_one, one_mul, rat_dual_one_eq_one]

lemma rat_infinitePlace_uniq (w : InfinitePlace ℚ) : w = Rat.infinitePlace := by
  have hcard : Fintype.card (InfinitePlace ℚ) = 1 := by rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← NumberField.IsTotallyReal.finrank, Module.finrank_self]
  exact ((Fintype.card_eq_one_iff.mp hcard).choose_spec w).trans ((Fintype.card_eq_one_iff.mp hcard).choose_spec Rat.infinitePlace).symm
lemma rat_qExpImage_eq_default (P : PolarizationData ℚ) {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰} {M : Submodule ℂ (AdelicFn ℚ)} (hM : M ≤ ModularForms k (K1 𝔫)) : qExpImage P k M = qExpImage ratDefaultPolData k M := by
  ext c; simp only [qExpImage, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
  exact ⟨fun ⟨⟨f, hh⟩, hf, hq⟩ ↦ ⟨⟨f, hh⟩, hf, hq ▸ (qExp_independent_of_P P ratDefaultPolData (hM hf)).symm⟩, fun ⟨⟨f, hh⟩, hf, hq⟩ ↦ ⟨⟨f, hh⟩, hf, hq ▸ (qExp_independent_of_P ratDefaultPolData P (hM hf)).symm⟩⟩
lemma rat_formsOver_eq_default (P : PolarizationData ℚ) (k : ℤ) (𝔫 : (Ideal (𝓞 ℚ))⁰) : formsOver P k (K1 𝔫) ℂ = formsOver ratDefaultPolData k (K1 𝔫) ℂ := by simp [formsOver, integralQExp, rat_qExpImage_eq_default P (le_refl _)]
lemma rat_cuspFormsOver_eq_default (P : PolarizationData ℚ) (k : ℤ) (𝔫 : (Ideal (𝓞 ℚ))⁰) : cuspFormsOver P k (K1 𝔫) ℂ = cuspFormsOver ratDefaultPolData k (K1 𝔫) ℂ := by simp [cuspFormsOver, integralCuspQExp, rat_qExpImage_eq_default P (CuspForms_le_ModularForms k _)]
private lemma exists_sl2z_mul_upper_of_gl2plus (γ : GL (Fin 2) ℚ) (hγ : γ ∈ GL2Plus ℚ) : ∃ (σ : SL(2, ℤ)) (u : GL (Fin 2) ℚ), γ = mapGL ℚ σ * u ∧ (u : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := by
  let a00 : ℚ := (γ : Matrix (Fin 2) (Fin 2) ℚ) 0 0; let a10 : ℚ := (γ : Matrix (Fin 2) (Fin 2) ℚ) 1 0; let D : ℤ := (a00.den : ℤ) * a10.den; let c : ℤ := a00.num * a10.den; let d : ℤ := a10.num * a00.den
  have hDpos : (0 : ℚ) < D := by push_cast [D]; exact mul_pos (Nat.cast_pos.mpr a00.den_pos) (Nat.cast_pos.mpr a10.den_pos)
  have hc : (c : ℚ) = (D : ℚ) * a00 := by simp only [c, D, Int.cast_mul, Int.cast_natCast]; rw [← Rat.mul_den_eq_num a00]; ring
  have hd : (d : ℚ) = (D : ℚ) * a10 := by simp only [d, D, Int.cast_mul, Int.cast_natCast]; rw [← Rat.mul_den_eq_num a10]; ring
  have hdet_pos : 0 < (γ : Matrix (Fin 2) (Fin 2) ℚ).det := by simpa [realEmb] using (NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ)) Rat.infinitePlace (NumberField.IsTotallyReal.isReal _)
  have hcd_ne : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h; rw [not_or] at h
    have h00 : a00 = 0 := (mul_eq_zero.mp (by rw [← hc, of_not_not h.1, Int.cast_zero])).resolve_left hDpos.ne'
    have h10 : a10 = 0 := (mul_eq_zero.mp (by rw [← hd, of_not_not h.2, Int.cast_zero])).resolve_left hDpos.ne'
    have : (γ : Matrix (Fin 2) (Fin 2) ℚ).det = 0 := by rw [Matrix.det_fin_two]; change a00 * _ - _ * a10 = 0; rw [h00, h10]; ring
    linarith
  let g : ℤ := (Int.gcd c d : ℤ); have hg_pos : (0 : ℤ) < g := Int.natCast_pos.mpr (Int.gcd_pos_iff.mpr hcd_ne); let c' : ℤ := c / g; let d' : ℤ := d / g
  have hgcd1 : Int.gcd c' d' = 1 := by simpa [g, c', d', Int.natAbs_natCast] using (Int.gcd_div (Int.gcd_dvd_left c d) (Int.gcd_dvd_right c d)).trans (Nat.div_self (Int.gcd_pos_iff.mpr hcd_ne))
  have hbez : Int.gcdA c' d' * c' + Int.gcdB c' d' * d' = 1 := by have h1 := Int.gcd_eq_gcd_ab c' d'; rw [hgcd1] at h1; linear_combination -h1
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![Int.gcdA c' d', Int.gcdB c' d'; -d', c']; let τ : SL(2, ℤ) := ⟨M, by simp [M, Matrix.det_fin_two]; linear_combination hbez⟩
  refine ⟨τ⁻¹, mapGL ℚ τ * γ, by simp, ?_⟩; change ((mapGL ℚ τ : Matrix (Fin 2) (Fin 2) ℚ) * (γ : Matrix (Fin 2) (Fin 2) ℚ)) 1 0 = 0
  rw [Matrix.mul_apply, Fin.sum_univ_two, show (mapGL ℚ τ : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = (-d' : ℚ) by change (Int.castRingHom ℚ) (M 1 0) = _; simp [M], show (mapGL ℚ τ : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = (c' : ℚ) by change (Int.castRingHom ℚ) (M 1 1) = _; simp [M]]
  apply mul_left_cancel₀ (mul_ne_zero (Int.cast_ne_zero.mpr hg_pos.ne') hDpos.ne'); have hcc : c = c' * g := (Int.ediv_mul_cancel (Int.gcd_dvd_left c d)).symm; have hdd : d = d' * g := (Int.ediv_mul_cancel (Int.gcd_dvd_right c d)).symm
  calc (g : ℚ) * (D : ℚ) * ((-d' : ℚ) * a00 + (c' : ℚ) * a10) = -(((d' * g : ℤ) : ℚ) * ((D : ℚ) * a00)) + (((c' * g : ℤ) : ℚ) * ((D : ℚ) * a10)) := by push_cast; ring
    _ = (g : ℚ) * (D : ℚ) * 0 := by rw [← hdd, ← hcc, hc, hd]; ring
private def rat_slash_const (k : ℤ) (γ : GL (Fin 2) ℚ) : ℂ := ((abs ((γ.det : ℚ) : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (((abs ((γ.det : ℚ) : ℝ) : ℝ) : ℂ) ^ (k - 1))⁻¹
private lemma rat_slash_eq_const_mul (k : ℤ) {γ : GL (Fin 2) ℚ} (hγ : γ ∈ GL2Plus ℚ) (Fcl : ℍ → ℂ) (z : HilbertHalfSpace ℚ) : slash k γ (fun w ↦ Fcl (w Rat.infinitePlace)) z = rat_slash_const k γ * ((Fcl ∣[k] γ) (z Rat.infinitePlace)) := by
  have hγpos : 0 < (γ : Matrix (Fin 2) (Fin 2) ℚ).det := by simpa [realEmb] using (NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ)) Rat.infinitePlace (NumberField.IsTotallyReal.isReal _)
  have htoGL : toGLReal Rat.infinitePlace γ = Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γ := by ext i j; simp [toGLReal, realEmb]
  have hdet_eq : ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γ).det : ℝ) = ((γ.det : ℚ) : ℝ) := by rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_map_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  have hdet_ne : ((abs ((γ.det : ℚ) : ℝ) : ℝ) : ℂ) ^ (k - 1) ≠ 0 := zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (Rat.cast_ne_zero.mpr γ.det.ne_zero)))
  rw [ModularForm.rat_slash_apply_of_det_pos k hγpos Fcl (z Rat.infinitePlace)]; simp only [slash, automorphyFactor, detNormFactor, smul_apply, htoGL, hdet_eq]
  have hprod : ∏ w : InfinitePlace ℚ, (UpperHalfPlane.denom (toGLReal w γ) (z w)) ^ (-k) = (UpperHalfPlane.denom (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γ) (z Rat.infinitePlace)) ^ (-k) := (Finset.prod_eq_single Rat.infinitePlace (fun w _ hw ↦ absurd (rat_infinitePlace_uniq w) hw) (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by rw [htoGL])
  rw [hprod, show Algebra.norm ℚ (γ.det : ℚ) = γ.det from by simp, rat_slash_const]; set C := ((abs ((γ.det : ℚ) : ℝ) : ℝ) : ℂ) ^ (k - 1); set A := ((abs ((γ.det : ℚ) : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ); set F := Fcl (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γ • z Rat.infinitePlace); set D := UpperHalfPlane.denom (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) γ) (z Rat.infinitePlace) ^ (-k)
  have hC : C⁻¹ * (F * C * D) = F * D := by rw [mul_assoc F C D, mul_left_comm C⁻¹ F (C * D), ← mul_assoc C⁻¹ C D, inv_mul_cancel₀ hdet_ne, one_mul]
  change A * D * F = A * C⁻¹ * (F * C * D); rw [mul_assoc A C⁻¹ _, hC]; ring
private lemma rat_tendsto_atImInfty : Filter.Tendsto (fun z : HilbertHalfSpace ℚ ↦ z Rat.infinitePlace) (Lib.HilbertModularForms.atImInfty (F := ℚ)) UpperHalfPlane.atImInfty :=
  Filter.tendsto_comap_iff.mpr ((Filter.tendsto_pi.mp (Filter.tendsto_comap (f := fun z : HilbertHalfSpace ℚ ↦ fun w ↦ (z w).im))) Rat.infinitePlace)
private lemma rat_tendsto_hilbert_atImInfty : Filter.Tendsto (fun τ : ℍ ↦ (fun _ : InfinitePlace ℚ ↦ τ)) UpperHalfPlane.atImInfty (Lib.HilbertModularForms.atImInfty (F := ℚ)) := by
  rw [UpperHalfPlane.atImInfty, Lib.HilbertModularForms.atImInfty, Filter.tendsto_comap_iff]; exact Filter.tendsto_pi.mpr fun w ↦ by simpa [rat_infinitePlace_uniq w] using Filter.tendsto_comap (f := UpperHalfPlane.im)
/-- Lift a classical function on `ℍ` to `AdelicFn ℚ` via `ratDefaultPolData`. -/
def ratFunToAdelic (k : ℤ) (𝔫 : (Ideal (𝓞 ℚ))⁰) (Fcl : ℍ → ℂ) : AdelicFn ℚ := ofComponents ratDefaultPolData k 𝔫 (fun _ z ↦ Fcl (z Rat.infinitePlace))
private lemma ratFunToAdelic_inv {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰} {Fcl : ℍ → ℂ} (hF : ∀ g ∈ (Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ), Fcl ∣[k] g = Fcl) : ∀ c, ∀ γ ∈ Gamma ratDefaultPolData 𝔫 c, slash k γ (fun z ↦ Fcl (z Rat.infinitePlace)) = fun z ↦ Fcl (z Rat.infinitePlace) := by
  intro c γ hγ; rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat c 1] at hγ; obtain ⟨g, hg, hgl⟩ := (rat_mem_gamma_iff_mem_gamma1 ratDefaultPolData rfl 𝔫 γ).mp hγ
  have hγdet : (γ.det : ℚ) = 1 := (realEmb Rat.infinitePlace).injective <| by
    have hdet := congrArg (fun M : GL (Fin 2) ℝ ↦ (M : Matrix (Fin 2) (Fin 2) ℝ).det) hgl; change ((realEmb Rat.infinitePlace).mapMatrix (γ : Matrix (Fin 2) (Fin 2) ℚ)).det = _ at hdet
    have hg1 : ((mapGL ℝ g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp
    rw [← RingHom.map_det, hg1] at hdet; simpa using hdet
  ext z; have hprod : ∏ w : InfinitePlace ℚ, (UpperHalfPlane.denom (toGLReal w γ) (z w)) ^ (-k) = (UpperHalfPlane.denom (mapGL ℝ g) (z Rat.infinitePlace)) ^ (-k) := (Finset.prod_eq_single Rat.infinitePlace (fun w _ hw ↦ absurd (rat_infinitePlace_uniq w) hw) (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by rw [hgl])
  have hsl := congrFun (hF _ (Subgroup.mem_map_of_mem _ hg)) (z Rat.infinitePlace); rw [ModularForm.slash_def_of_det_pos k (by simp : 0 < ((mapGL ℝ g).det : ℝ))] at hsl
  simp only [slash, automorphyFactor, show detNormFactor k γ = 1 by simp [detNormFactor, hγdet], one_mul, hprod, smul_apply, hgl]; simpa [mul_comm] using hsl
private lemma ratFunToAdelic_slash_sl2z (k : ℤ) (Fcl : ℍ → ℂ) (σ : SL(2, ℤ)) : slash k (mapGL ℚ σ) (fun z ↦ Fcl (z Rat.infinitePlace)) = fun z ↦ (Fcl ∣[k] σ) (z Rat.infinitePlace) := by
  have hσ : mapGL ℚ σ ∈ GL2Plus ℚ := by simp [mem_GL2Plus_iff]
  ext z; rw [rat_slash_eq_const_mul k hσ, ModularForm.rat_slash_mapGL, show rat_slash_const k (mapGL ℚ σ) = 1 by simp [rat_slash_const], one_mul, ModularForm.SL_slash]; rfl
private lemma ratFunToAdelic_holo {Fcl : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) Fcl) : IsHolomorphic (fun z : HilbertHalfSpace ℚ ↦ Fcl (z Rat.infinitePlace)) :=
  DifferentiableOn.congr ((UpperHalfPlane.mdifferentiable_iff.mp hF).comp (differentiable_apply Rat.infinitePlace).differentiableOn fun _ hz ↦ hz Rat.infinitePlace) fun _ _ ↦ rfl
private lemma rat_slash_decomp {k : ℤ} {γ : GL (Fin 2) ℚ} (hγ : γ ∈ GL2Plus ℚ) (Fcl : ℍ → ℂ) :
    ∃ (σ : SL(2, ℤ)) (u : GL (Fin 2) ℚ), (u : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 ∧ slash k γ (fun z ↦ Fcl (z Rat.infinitePlace)) = fun z ↦ rat_slash_const k u * (((Fcl ∣[k] σ) ∣[k] u) (z Rat.infinitePlace)) := by
  obtain ⟨σ, u, rfl, hu10⟩ := exists_sl2z_mul_upper_of_gl2plus γ hγ; have hσ : mapGL ℚ σ ∈ GL2Plus ℚ := by simp [mem_GL2Plus_iff]
  exact ⟨σ, u, hu10, by rw [slash_mul k hσ ((mul_mem_cancel_left hσ).mp hγ), ratFunToAdelic_slash_sl2z k Fcl σ]; exact funext (rat_slash_eq_const_mul k ((mul_mem_cancel_left hσ).mp hγ) _)⟩
lemma ratModularFormToAdelic_mem {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰} (Fcl : ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k) : ratFunToAdelic k 𝔫 Fcl ∈ ModularForms k (K1 𝔫) := by
  have : NeZero (Ideal.absNorm 𝔫.1) := ⟨(rat_ideal_eq_span_absNorm 𝔫).2.ne'⟩; refine ofComponents_mem_ModularForms ratDefaultPolData (ratFunToAdelic_inv (SlashInvariantFormClass.slash_action_eq Fcl)) (fun _ ↦ ratFunToAdelic_holo Fcl.holo') fun _ γ hγ ↦ ?_
  obtain ⟨σ, u, hu10, heq⟩ := rat_slash_decomp hγ (Fcl : ℍ → ℂ); rw [heq]
  exact (((UpperHalfPlane.IsBoundedAtImInfty.rat_slash k hu10 (ModularFormClass.bdd_at_infty_slash Fcl σ)).comp_tendsto rat_tendsto_atImInfty).const_smul_left (rat_slash_const k u)).trans (Asymptotics.isBigO_of_le _ fun _ ↦ by norm_num : (fun _ : HilbertHalfSpace ℚ ↦ (1 : ℝ)) =O[Lib.HilbertModularForms.atImInfty] fun _ ↦ (1 : ℂ))
lemma ratCuspFormToAdelic_mem {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰} (Fcl : CuspForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k) : ratFunToAdelic k 𝔫 Fcl ∈ CuspForms k (K1 𝔫) := by
  have : NeZero (Ideal.absNorm 𝔫.1) := ⟨(rat_ideal_eq_span_absNorm 𝔫).2.ne'⟩; refine ofComponents_mem_CuspForms ratDefaultPolData (ratFunToAdelic_inv (SlashInvariantFormClass.slash_action_eq Fcl)) (fun _ ↦ ratFunToAdelic_holo Fcl.holo') fun _ γ hγ ↦ ?_
  obtain ⟨σ, u, hu10, heq⟩ := rat_slash_decomp hγ (Fcl : ℍ → ℂ); rw [heq]; simpa using (Filter.Tendsto.comp (UpperHalfPlane.IsZeroAtImInfty.rat_slash k hu10 (CuspFormClass.zero_at_infty_slash Fcl σ)) rat_tendsto_atImInfty).const_mul (rat_slash_const k u)
lemma rat_qExp_of_classical {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰} (Fcl : ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k) :
    (qExp ratDefaultPolData k (ratFunToAdelic k 𝔫 Fcl)).const 1 = (qExpansion 1 Fcl).coeff 0 ∧ ∀ 𝔪 : (Ideal (𝓞 ℚ))⁰, (qExp ratDefaultPolData k (ratFunToAdelic k 𝔫 Fcl)).coeff 𝔪 = (qExpansion 1 Fcl).coeff (Ideal.absNorm 𝔪.1) := by
  refine rat_qExp_eq_classical_qExpansion ratDefaultPolData rfl (ratModularFormToAdelic_mem Fcl) Fcl fun z ↦ ?_; symm; change component ratDefaultPolData 1 (ratFunToAdelic k 𝔫 Fcl) (fun _ ↦ z) = Fcl z
  rw [ratFunToAdelic, component_ofComponents ratDefaultPolData (ratFunToAdelic_inv (SlashInvariantFormClass.slash_action_eq Fcl)) 1]
private def rat_qMap (k : ℤ) (𝔫 : (Ideal (𝓞 ℚ))⁰) : ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k →ₗ[ℂ] QExpansion ℚ ℂ where
  toFun Fcl := qExp ratDefaultPolData k (ratFunToAdelic k 𝔫 Fcl)
  map_add' f g := by
    have : NeZero (Ideal.absNorm 𝔫.1) := ⟨(rat_ideal_eq_span_absNorm 𝔫).2.ne'⟩; have h1 := rat_qExp_of_classical f; have h2 := rat_qExp_of_classical g; have h12 := rat_qExp_of_classical (f + g)
    exact Prod.ext (funext fun x ↦ by change (qExp ratDefaultPolData k _).coeff x = (qExp ratDefaultPolData k _).coeff x + (qExp ratDefaultPolData k _).coeff x; rw [h12.2 x, h1.2 x, h2.2 x, FunLike.coe_add, ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_Gamma1_map _), map_add])
      (funext fun cl ↦ by rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat cl 1]; change (qExp ratDefaultPolData k _).const 1 = (qExp ratDefaultPolData k _).const 1 + (qExp ratDefaultPolData k _).const 1; rw [h12.1, h1.1, h2.1, FunLike.coe_add, ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_Gamma1_map _), map_add])
  map_smul' c f := by
    have : NeZero (Ideal.absNorm 𝔫.1) := ⟨(rat_ideal_eq_span_absNorm 𝔫).2.ne'⟩; have h1 := rat_qExp_of_classical f; have hc := rat_qExp_of_classical (c • f)
    exact Prod.ext (funext fun x ↦ by change (qExp ratDefaultPolData k _).coeff x = c * (qExp ratDefaultPolData k _).coeff x; rw [hc.2 x, h1.2 x, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map _), map_smul, smul_eq_mul])
      (funext fun cl ↦ by rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat cl 1]; change (qExp ratDefaultPolData k _).const 1 = c * (qExp ratDefaultPolData k _).const 1; rw [hc.1, h1.1, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map _), map_smul, smul_eq_mul])
private lemma ratComponentToFun_slash_SL2Z {k : ℤ} {f : AdelicFn ℚ} (hf : f ∈ automorphicSubmodule k) (g : SL(2, ℤ)) : (ratComponentToFun ratDefaultPolData f ∣[k] g) = fun τ : ℍ ↦ f (fun _ ↦ τ) ((diagEmb (mapGL ℚ g))⁻¹ * componentRep ratDefaultPolData 1) := by
  have hσ : mapGL ℚ g ∈ GL2Plus ℚ := by simp [mem_GL2Plus_iff]
  ext τ; have h1 := congrFun (congrFun (LinearMap.mem_ker.mp ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hf (mapGL ℚ g)) hσ)) (fun _ ↦ τ)) ((diagEmb (mapGL ℚ g))⁻¹ * componentRep ratDefaultPolData 1)
  rw [automorphyDefect, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Pi.zero_apply, sub_eq_zero, mul_inv_cancel_left] at h1; have h2 := congrFun (ratFunToAdelic_slash_sl2z k (ratComponentToFun ratDefaultPolData f) g) (fun _ ↦ τ)
  rw [show (fun w : HilbertHalfSpace ℚ ↦ ratComponentToFun ratDefaultPolData f (w Rat.infinitePlace)) = fun w ↦ f w (componentRep ratDefaultPolData 1) from funext fun w ↦ congrArg (fun z ↦ f z (componentRep ratDefaultPolData 1)) (funext fun u ↦ by rw [rat_infinitePlace_uniq u])] at h2; simpa using h2.symm.trans h1
/-- Convert an adelic modular form in `ModularForms k (K1 𝔫)` to a classical `ModularForm`. -/
def ratAdelicToClassicalMF {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰} {f : AdelicFn ℚ} (hf : f ∈ ModularForms k (K1 𝔫)) : ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k where
  toFun := ratComponentToFun ratDefaultPolData f; slash_action_eq' := by rintro _ ⟨g, hg, rfl⟩; ext z; exact rat_component_slash_gamma1 ratDefaultPolData rfl hf g hg z
  holo' := by rw [UpperHalfPlane.mdifferentiable_iff]; exact ((component_isHolomorphic ratDefaultPolData 1 hf).comp (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn fun _ hw _ ↦ hw).congr fun _ _ ↦ rfl
  bdd_at_cusps' {c} hc := by have : NeZero (Ideal.absNorm 𝔫.1) := ⟨(rat_ideal_eq_span_absNorm 𝔫).2.ne'⟩; rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc; rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]; intro g _; rw [ratComponentToFun_slash_SL2Z hf.1.1.1 g]; exact ((hf.2 _).comp_tendsto rat_tendsto_hilbert_atImInfty).trans (Asymptotics.isBigO_of_le _ fun _ ↦ by simp)
/-- Convert an adelic cusp form in `CuspForms k (K1 𝔫)` to a classical `CuspForm`. -/
def ratAdelicToClassicalCusp {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰} {f : AdelicFn ℚ} (hf : f ∈ CuspForms k (K1 𝔫)) : CuspForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k where
  toFun := ratComponentToFun ratDefaultPolData f; slash_action_eq' := (ratAdelicToClassicalMF hf.1).slash_action_eq'; holo' := (ratAdelicToClassicalMF hf.1).holo'
  zero_at_cusps' {c} hc := by have : NeZero (Ideal.absNorm 𝔫.1) := ⟨(rat_ideal_eq_span_absNorm 𝔫).2.ne'⟩; rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc; rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]; intro g _; rw [ratComponentToFun_slash_SL2Z hf.1.1.1.1 g]; exact (hf.2 _).comp rat_tendsto_hilbert_atImInfty
private lemma rat_qExp_eq_of_classical_eq {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰} {f : AdelicFn ℚ} (hf : f ∈ ModularForms k (K1 𝔫)) (Fcl : ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k) (hF : ∀ z : ℍ, Fcl z = ratComponentToFun ratDefaultPolData f z) : qExp ratDefaultPolData k f = rat_qMap k 𝔫 Fcl := by
  have h1 := rat_qExp_eq_classical_qExpansion ratDefaultPolData rfl hf Fcl hF; have h2 := rat_qExp_of_classical Fcl
  exact Prod.ext (funext fun x ↦ (h1.2 x).trans (h2.2 x).symm) (funext fun cl ↦ by rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat cl 1]; exact h1.1.trans h2.1.symm)
private lemma rat_qExp_smul_int {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰} (D : ℤ) (Fcl : ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k) (fℤ : ℕ → ℤ) (hfℤ : ∀ n : ℕ, (D : ℂ) * (qExpansion 1 Fcl).coeff n = fℤ n) : ∃ c : QExpansion ℚ ℤ, QExpansion.map (Int.castRingHom ℂ) c = (D : ℂ) • rat_qMap k 𝔫 Fcl := by
  have hpair := rat_qExp_of_classical Fcl
  exact ⟨(fun 𝔪 ↦ fℤ (Ideal.absNorm 𝔪.1), fun _ ↦ fℤ 0), Prod.ext (funext fun x ↦ by change ((fℤ (Ideal.absNorm x.1) : ℤ) : ℂ) = (D : ℂ) * (qExp ratDefaultPolData k (ratFunToAdelic k 𝔫 Fcl)).coeff x; rw [hpair.2 x, ← hfℤ])
    (funext fun cl ↦ by rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat cl 1]; change ((fℤ 0 : ℤ) : ℂ) = (D : ℂ) * (qExp ratDefaultPolData k (ratFunToAdelic k 𝔫 Fcl)).const 1; rw [hpair.1, ← hfℤ 0])⟩
end PolDataAndBridge

section LevelOneUnconditional
private lemma gamma1_one_map_eq_sl : ((Gamma1 (1 : ℕ)).map (mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by rw [show Gamma1 (1 : ℕ) = ⊤ from by ext g; simp [Gamma1_mem, Subsingleton.elim _ (0 : ZMod 1)], MonoidHom.range_eq_map]
private def rat_discIntSeries : PowerSeries ℤ := PowerSeries.mk fun n ↦ (TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast n).choose
private lemma rat_discIntSeries_spec : rat_discIntSeries.map (Int.castRingHom ℂ) = qExpansion 1 ModularForm.discriminant := by ext n; simpa [rat_discIntSeries] using (TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast n).choose_spec.symm
private lemma levelOne_span_int_qExp (k : ℤ) : ∀ Fcl : ModularForm 𝒮ℒ k, Fcl ∈ Submodule.span ℂ {m : ModularForm 𝒮ℒ k | ∃ p : PowerSeries ℤ, p.map (Int.castRingHom ℂ) = qExpansion 1 m} := by
  induction k using Int.strongRec (m := 0) with
  | lt k hk => intro Fcl; rw [rank_zero_iff_forall_zero.mp (ModularForm.levelOne_neg_weight_rank_zero hk) Fcl]; exact Submodule.zero_mem _
  | ge k hk ih =>
    intro Fcl; lift k to ℕ using hk; by_cases hodd : Odd k; · rw [ModularForm.levelOne_odd_weight_eq_zero hodd.natCast Fcl]; exact Submodule.zero_mem _
    obtain rfl | h2 := eq_or_ne k 2; · rw [rank_zero_iff_forall_zero.mp ModularForm.levelOne_weight_two_rank_zero Fcl]; exact Submodule.zero_mem _
    have hev := Nat.not_odd_iff_even.mp hodd; rw [Nat.even_iff] at hev; obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, 4 * a + 6 * b = k := ⟨k / 4 - k % 4 / 2, k % 4 / 2, by lia⟩
    let m : ModularForm 𝒮ℒ k := ModularForm.mcast (by lia : (a : ℤ) * 4 + (b : ℤ) * 6 = k) ((E₄.pow a).mul (E₆.pow b))
    have hq_m : qExpansion 1 m = qExpansion 1 E₄ ^ a * qExpansion 1 E₆ ^ b := by have hcoe : (m : ℍ → ℂ) = (E₄.pow a : ℍ → ℂ) * (E₆.pow b : ℍ → ℂ) := rfl; rw [hcoe, ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
    have hm0 : (qExpansion 1 m).coeff 0 = 1 := by rw [hq_m, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩, EisensteinSeries.E_qExpansion_coeff_zero _ ⟨3, rfl⟩]; ring
    have hm_int : ∃ p : PowerSeries ℤ, p.map (Int.castRingHom ℂ) = qExpansion 1 m := ⟨(1 + 240 * TauCeti.divisorSumSeries (R := ℤ) 3) ^ a * (1 - 504 * TauCeti.divisorSumSeries (R := ℤ) 5) ^ b, by rw [hq_m, map_mul, map_pow, map_pow, TauCeti.ModularForm.qExpansion_E₄_eq, TauCeti.ModularForm.qExpansion_E₆_eq]⟩
    obtain ⟨g, hg⟩ := ModularForm.sub_smul_isCuspForm Fcl m hm0
    have hg_mem : (g : ModularForm 𝒮ℒ k) ∈ Submodule.span ℂ {m : ModularForm 𝒮ℒ k | ∃ p : PowerSeries ℤ, p.map (Int.castRingHom ℂ) = qExpansion 1 m} := by
      let mulΔ : ModularForm 𝒮ℒ ((k : ℤ) - 12) →ₗ[ℂ] ModularForm 𝒮ℒ (k : ℤ) := CuspForm.toModularFormₗ.comp CuspForm.discriminantEquiv.symm.toLinearMap
      have hg' := Submodule.mem_map_of_mem (f := mulΔ) (ih ((k : ℤ) - 12) (by lia) (CuspForm.discriminantEquiv g))
      rw [show mulΔ (CuspForm.discriminantEquiv g) = (g : ModularForm 𝒮ℒ k) from congrArg CuspForm.toModularFormₗ (CuspForm.discriminantEquiv.symm_apply_apply g), Submodule.map_span] at hg'
      refine (Submodule.span_le.mpr <| Set.image_subset_iff.mpr ?_) hg'; rintro h ⟨ph, hph⟩; refine Submodule.subset_span ⟨rat_discIntSeries * ph, ?_⟩
      rw [map_mul, rat_discIntSeries_spec, hph]; have hcoe : (mulΔ h : ℍ → ℂ) = ModularForm.discriminant * (h : ℍ → ℂ) := rfl; rw [hcoe, ← CuspForm.coe_discriminant]; exact (ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL _ _).symm
    rw [← sub_add_cancel Fcl ((qExpansion 1 Fcl).coeff 0 • m), ← hg]; exact Submodule.add_mem _ hg_mem (Submodule.smul_mem _ _ (Submodule.subset_span hm_int))

/-- **Unconditional Level-1 Clause 1**: holds for all `P : PolarizationData ℚ`, all `k : ℤ` (including `k = 2`), and `𝔫 = 1`. -/
theorem rat_integralLatticeFull_levelOne (P : PolarizationData ℚ) (k : ℤ) : IntegralLatticeFull P k (1 : (Ideal (𝓞 ℚ))⁰) ∧ qExpImage P k (CuspForms k (K1 (1 : (Ideal (𝓞 ℚ))⁰))) ≤ cuspFormsOver P k (K1 (1 : (Ideal (𝓞 ℚ))⁰)) ℂ := by
  unfold IntegralLatticeFull; rw [rat_formsOver_eq_default, rat_cuspFormsOver_eq_default, rat_qExpImage_eq_default P (le_refl _), rat_qExpImage_eq_default P (CuspForms_le_ModularForms k _)]
  have hΓ : ((Gamma1 (Ideal.absNorm (1 : (Ideal (𝓞 ℚ))⁰).1)).map (mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by rw [Submonoid.coe_one, Ideal.one_eq_top, Ideal.absNorm_top, gamma1_one_map_eq_sl]
  let qMap := rat_qMap k (1 : (Ideal (𝓞 ℚ))⁰); refine ⟨?_, ?_⟩
  · rintro _ ⟨⟨f, hhol⟩, hf, rfl⟩; have hfM : f ∈ ModularForms k (K1 1) := hf; change qExp ratDefaultPolData k f ∈ _
    let Fcl : ModularForm 𝒮ℒ k := ModularForm.mcast rfl (ratAdelicToClassicalMF hfM) hΓ.symm; rw [rat_qExp_eq_of_classical_eq hfM (ModularForm.mcast rfl Fcl hΓ) fun _ ↦ rfl]
    let mcastL : ModularForm 𝒮ℒ k →ₗ[ℂ] ModularForm ((Gamma1 (Ideal.absNorm (1 : (Ideal (𝓞 ℚ))⁰).1)).map (mapGL ℝ)) k := { toFun := fun F ↦ ModularForm.mcast rfl F hΓ, map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl }
    have hmem := Submodule.mem_map_of_mem (f := qMap.comp mcastL) (levelOne_span_int_qExp k Fcl); rw [Submodule.map_span] at hmem; refine (Submodule.span_le.mpr ?_) hmem; rintro _ ⟨m, ⟨p, hp⟩, rfl⟩
    obtain ⟨c, hq⟩ := rat_qExp_smul_int 1 (ModularForm.mcast rfl m hΓ) (fun n ↦ PowerSeries.coeff n p) fun n ↦ by rw [show qExpansion 1 (ModularForm.mcast rfl m hΓ) = qExpansion 1 m from rfl, ← hp, PowerSeries.coeff_map]; simp
    simp only [Int.cast_one, one_smul] at hq; change qMap (ModularForm.mcast rfl m hΓ) ∈ _; rw [← hq]; exact Submodule.subset_span ⟨c, ⟨⟨_, ModularForms_le_holomorphic k _ (ratModularFormToAdelic_mem _)⟩, ratModularFormToAdelic_mem _, hq.symm⟩, rfl⟩
  · rintro _ ⟨⟨f, hhol⟩, hf, rfl⟩; have hfC : f ∈ CuspForms k (K1 1) := hf; change qExp ratDefaultPolData k f ∈ _
    let Fc : CuspForm 𝒮ℒ k := CuspForm.mcast rfl (ratAdelicToClassicalCusp hfC) hΓ.symm; rw [rat_qExp_eq_of_classical_eq hfC.1 (ModularForm.mcast rfl (CuspForm.toModularFormₗ Fc) hΓ) fun _ ↦ rfl]
    let mulΔ : ModularForm 𝒮ℒ (k - 12) →ₗ[ℂ] ModularForm ((Gamma1 (Ideal.absNorm (1 : (Ideal (𝓞 ℚ))⁰).1)).map (mapGL ℝ)) k :=
      { toFun := fun h ↦ ModularForm.mcast rfl (CuspForm.toModularFormₗ (CuspForm.discriminantEquiv.symm h)) hΓ
        map_add' := fun h₁ h₂ ↦ by ext z; exact mul_add (ModularForm.discriminant z) (h₁ z) (h₂ z)
        map_smul' := fun c h ↦ by ext z; simp only [RingHom.id_apply]; exact (mul_left_comm c (ModularForm.discriminant z) (h z)).symm }
    have hmem := Submodule.mem_map_of_mem (f := qMap.comp mulΔ) (levelOne_span_int_qExp (k - 12) (CuspForm.discriminantEquiv Fc))
    have hFc : (qMap.comp mulΔ) (CuspForm.discriminantEquiv Fc) = qMap (ModularForm.mcast rfl (CuspForm.toModularFormₗ Fc) hΓ) := by change qMap (ModularForm.mcast rfl (CuspForm.toModularFormₗ (CuspForm.discriminantEquiv.symm (CuspForm.discriminantEquiv Fc))) hΓ) = _; rw [CuspForm.discriminantEquiv.symm_apply_apply]
    rw [Submodule.map_span] at hmem; refine (Submodule.span_le.mpr ?_) (hFc ▸ hmem); rintro _ ⟨h, ⟨ph, hph⟩, rfl⟩
    let Fc_h : CuspForm ((Gamma1 (Ideal.absNorm (1 : (Ideal (𝓞 ℚ))⁰).1)).map (mapGL ℝ)) k := CuspForm.mcast rfl (CuspForm.discriminantEquiv.symm h) hΓ
    have hq_h : qExpansion 1 (CuspForm.toModularFormₗ Fc_h) = (rat_discIntSeries * ph).map (Int.castRingHom ℂ) := by rw [map_mul, rat_discIntSeries_spec, hph]; change qExpansion 1 (ModularForm.discriminant * (h : ℍ → ℂ)) = _; rw [← CuspForm.coe_discriminant]; exact ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL _ _
    obtain ⟨c, hq_c⟩ := rat_qExp_smul_int 1 (CuspForm.toModularFormₗ Fc_h) (fun n ↦ PowerSeries.coeff n (rat_discIntSeries * ph)) fun n ↦ by rw [hq_h, PowerSeries.coeff_map]; simp
    simp only [Int.cast_one, one_smul] at hq_c; change qMap (CuspForm.toModularFormₗ Fc_h) ∈ _; rw [← hq_c]; exact Submodule.subset_span ⟨c, ⟨⟨_, ModularForms_le_holomorphic k _ (CuspForms_le_ModularForms k _ (ratCuspFormToAdelic_mem Fc_h))⟩, ratCuspFormToAdelic_mem Fc_h, hq_c.symm⟩, rfl⟩
end LevelOneUnconditional

section EisensteinGaloisDescent
private lemma liftChar_of_dvd {N u : ℕ} [NeZero N] (hu : u ∣ N) (ψ : DirichletCharacter ℂ u) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ N.totient) :
    let K := IntermediateField.adjoin ℚ ({ζ} : Set ℂ); ∃ χ : DirichletCharacter K u, χ.ringHomComp K.val.toRingHom = ψ ∧ ∀ x, IsIntegral ℤ (χ x) := by
  classical
  intro K; have : NeZero u := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) hu⟩; have hM0 : N.totient ≠ 0 := (Nat.totient_pos.mpr (NeZero.pos N)).ne'; have : NeZero N.totient := ⟨hM0⟩
  let ζK : K := ⟨ζ, IntermediateField.subset_adjoin ℚ _ rfl⟩; have hζK_int : IsIntegral ℤ ζK := (IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ).isIntegral (Nat.pos_of_ne_zero hM0)
  have hex : ∀ x : ZMod u, ∃ y : K, (y : ℂ) = ψ x ∧ IsIntegral ℤ y := fun x ↦ by
    by_cases hx : IsUnit x
    · have hpow : (ψ x) ^ N.totient = 1 := by
        have hord : x ^ u.totient = 1 := by rw [← hx.unit_spec, ← Units.val_pow_eq_pow_val, ← ZMod.card_units_eq_totient, pow_card_eq_one, Units.val_one]
        obtain ⟨m, hm⟩ := Nat.totient_dvd_of_dvd hu; rw [hm, pow_mul, ← map_pow, hord, map_one, one_pow]
      obtain ⟨j, _, hj⟩ := hζ.eq_pow_of_pow_eq_one hpow; exact ⟨ζK ^ j, by simpa [ζK] using hj, hζK_int.pow j⟩
    · exact ⟨0, by simp [MulChar.map_nonunit ψ hx], isIntegral_zero⟩
  exact ⟨{ toFun := fun x ↦ (hex x).choose, map_one' := Subtype.val_injective (by simpa using (hex 1).choose_spec.1), map_mul' := fun x y ↦ Subtype.val_injective (by simp only [IntermediateField.coe_mul]; rw [(hex _).choose_spec.1, (hex _).choose_spec.1, (hex _).choose_spec.1, map_mul]),
           map_nonunit' := fun x hx ↦ Subtype.val_injective (by simpa [MulChar.map_nonunit ψ hx] using (hex x).choose_spec.1) }, by ext x; exact (hex x).choose_spec.1, fun x ↦ (hex x).choose_spec.2⟩
private lemma qExpansion_normCharEisRaise_coeff_zero {k u v t N : ℕ} [NeZero N] (hk : 3 ≤ (k : ℤ)) (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (htuv : t * (u * v) ∣ N) (hpar : ψ (-1) * φ (-1) = (-1) ^ (k : ℤ)) (hφ : φ.IsPrimitive) :
    haveI : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans ((dvd_mul_left (u * v) t).trans htuv)); (qExpansion 1 (normalizedCharEisensteinSeriesMFRaise ψ φ t hk htuv)).coeff 0 = if u = 1 then -φ.generalizedBernoulli k / (2 * (k : ℂ)) else 0 := by
  let _ : NeZero t := NeZero.of_dvd (dvd_of_mul_right_dvd htuv); let _ : NeZero (u * v) := NeZero.of_dvd (dvd_of_mul_left_dvd htuv); let _ : NeZero v := NeZero.of_dvd ((dvd_mul_left v u).trans (dvd_of_mul_left_dvd htuv))
  rw [qExpansion_normalizedCharEisensteinSeriesMFRaise, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_expand, ← PowerSeries.coeff_zero_eq_constantCoeff, normalizedCharEisensteinSeriesMF_def, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map _), PowerSeries.coeff_smul, qExpansion_charEisensteinSeriesMF_coeff _ _ hk dvd_rfl hpar, smul_eq_mul]; simp only [ite_true]
  split_ifs with hu
  · subst hu; simp only [Subsingleton.elim (0 : ZMod 1) 1, map_one, one_mul]
    have hφpar : φ (-1) = (-1 : ℂ) ^ (k : ℤ) := by simpa [Subsingleton.elim (-1 : ZMod 1) 1] using hpar
    have hprod := DirichletCharacter.gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive hφ (ZMod.isPrimitive_stdAddChar v); rw [ZMod.card, hφpar] at hprod
    have hsum : gaussSum φ ZMod.stdAddChar * (∑' n : ℤ, φ⁻¹ (n : ZMod v) * (n : ℂ) ^ (-(k : ℤ))) = -(2 * Real.pi * Complex.I) ^ k / ((k.factorial : ℂ) * (v : ℂ) ^ (k - 1)) * φ.generalizedBernoulli k := by
      classical
      have hv : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v); have hNk : (v : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hv
      have h : ∑' n : ℤ, φ⁻¹ (n : ZMod v) * (n : ℂ) ^ (-(k : ℤ)) = _ := (ZMod.hasSum_mul_zpow_neg_bernoulli (fun a ↦ φ⁻¹ a) (by lia : 2 ≤ k)).tsum_eq
      have hF (j : ZMod v) : gaussSum φ ZMod.stdAddChar * ZMod.dft (fun a ↦ φ⁻¹ a) j = v * φ j := by
        have h1 : ZMod.dft (fun a ↦ φ⁻¹ a) j = φ (-1) * φ j * gaussSum φ⁻¹ ZMod.stdAddChar := by rw [hφ.inv.fourierTransform_eq_inv_mul_gaussSum, inv_inv, ← neg_one_mul, map_mul]
        have hsq : φ (-1) * (-1 : ℂ) ^ (k : ℤ) = 1 := by rw [← hφpar]; exact φ.apply_neg_one_mul_self
        rw [h1]; linear_combination (φ j) * (φ (-1)) * hprod + (v * φ j) * hsq
      rw [h, DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval φ (by lia), mul_left_comm, Finset.mul_sum]; simp_rw [mul_assoc, ← mul_assoc (gaussSum φ ZMod.stdAddChar), hF, mul_assoc]; field_simp; simp_rw [Finset.mul_sum, mul_assoc]; simp only [eq_ratCast]
    have hτ := DirichletCharacter.gaussSum_ne_zero_of_isPrimitive hφ (ZMod.isPrimitive_stdAddChar v); have hτinv := DirichletCharacter.gaussSum_inv_ne_zero_of_isPrimitive hφ (ZMod.isPrimitive_stdAddChar v)
    have hv : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v); have hNk : (v : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hv; have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    have hC : 2 * (-2 * Real.pi * Complex.I) ^ k / (((k - 1).factorial : ℂ) * (v : ℂ) ^ k) * gaussSum φ⁻¹ ZMod.stdAddChar ≠ 0 := mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]))) (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (pow_ne_zero _ hv))) hτinv
    rw [inv_mul_eq_iff_eq_mul₀ hC]; apply mul_left_cancel₀ hτ; rw [hsum]
    have hfac : (k.factorial : ℂ) = (k : ℂ) * (k - 1).factorial := by exact_mod_cast (Nat.mul_factorial_pred (by lia : k ≠ 0)).symm
    have hpower : (-2 * Real.pi * Complex.I : ℂ) ^ k * (-1 : ℂ) ^ k = (2 * Real.pi * Complex.I) ^ k := by rw [← mul_pow]; congr 1; ring
    have hpowv : (v : ℂ) ^ k = (v : ℂ) ^ (k - 1) * v := by rw [← pow_succ, Nat.sub_add_cancel (by lia : 1 ≤ k)]
    calc -(2 * Real.pi * Complex.I) ^ k / ((k.factorial : ℂ) * (v : ℂ) ^ (k - 1)) * φ.generalizedBernoulli k = (2 * ((-2 * Real.pi * Complex.I) ^ k * (-1 : ℂ) ^ k) / (((k - 1).factorial : ℂ) * ((v : ℂ) ^ (k - 1) * v)) * v) * (-φ.generalizedBernoulli k / (2 * (k : ℂ))) := by rw [hpower, hfac]; field_simp
      _ = (2 * (-2 * Real.pi * Complex.I) ^ k / (((k - 1).factorial : ℂ) * (v : ℂ) ^ k) * (gaussSum φ ZMod.stdAddChar * gaussSum φ⁻¹ ZMod.stdAddChar)) * (-φ.generalizedBernoulli k / (2 * (k : ℂ))) := by rw [hprod, zpow_natCast, hpowv]; ring
      _ = _ := by ring
  · rw [ψ.map_zero' hu, zero_mul, mul_zero]

/-- **Unconditional Eisenstein Galois Descent (`3 ≤ k`)**: every `a.form hk` lies in `formsOver P k (K1 𝔫) ℂ`. -/
theorem rat_eisenstein_mem_formsOver (P : PolarizationData ℚ) {k : ℕ} (hk : 3 ≤ (k : ℤ)) (𝔫 : (Ideal (𝓞 ℚ))⁰) [NeZero (Ideal.absNorm 𝔫.1)] (a : CharIndex (Ideal.absNorm 𝔫.1) k) : qExp P k (ratFunToAdelic k 𝔫 (a.form hk)) ∈ formsOver P k (K1 𝔫) ℂ := by
  classical
  rw [rat_formsOver_eq_default, qExp_independent_of_P P ratDefaultPolData (ratModularFormToAdelic_mem (a.form hk))]
  let N := Ideal.absNorm 𝔫.1; have hM0 : N.totient ≠ 0 := (Nat.totient_pos.mpr (NeZero.pos N)).ne'; have : NeZero N.totient := ⟨hM0⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N.totient); have hζ : IsPrimitiveRoot ζ N.totient := Complex.isPrimitiveRoot_exp N.totient hM0; let K := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  have : IsCyclotomicExtension {N.totient} ℚ K := (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin (K := ℚ) (L := ℂ) N.totient K hζ).mpr rfl
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finite_of_singleton N.totient ℚ K; have : NumberField K := ⟨⟩; have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {N.totient} ℚ K
  obtain ⟨ψK, hψK, hψK_int⟩ := liftChar_of_dvd a.u_dvd a.psi ζ hζ; obtain ⟨φK, hφK, hφK_int⟩ := liftChar_of_dvd a.v_dvd a.phi ζ hζ; have : NeZero a.v := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) a.v_dvd⟩
  let q_a : QExpansion ℚ K := (fun 𝔪 ↦ if a.t ∣ Ideal.absNorm 𝔪.1 then DirichletCharacter.twistedDivisorSum (k - 1) ψK φK (Ideal.absNorm 𝔪.1 / a.t) else 0, fun _ ↦ if a.u = 1 then -DirichletCharacter.generalizedBernoulli φK k / (2 * (k : K)) else 0)
  have hmap_q : ∀ (ι : K →+* ℂ) (hψ_p : DirichletCharacter.IsPrimitive (ψK.ringHomComp ι)) (hφ_p : DirichletCharacter.IsPrimitive (φK.ringHomComp ι)) (hpar : (ψK.ringHomComp ι) (-1) * (φK.ringHomComp ι) (-1) = (-1) ^ (k : ℤ)),
      QExpansion.map ι q_a = qExp ratDefaultPolData k (ratFunToAdelic k 𝔫 ((⟨a.u, a.v, a.t, ψK.ringHomComp ι, φK.ringHomComp ι, hψ_p, hφ_p, hpar, a.level_dvd⟩ : CharIndex N k).form hk)) := by
    intro ι hψ_p hφ_p hpar; let a' : CharIndex N k := ⟨a.u, a.v, a.t, ψK.ringHomComp ι, φK.ringHomComp ι, hψ_p, hφ_p, hpar, a.level_dvd⟩; have hpair := rat_qExp_of_classical (a'.form hk)
    refine Prod.ext (funext fun x ↦ by change ι (q_a.1 x) = (qExp ratDefaultPolData k (ratFunToAdelic k 𝔫 (a'.form hk))).coeff x; rw [hpair.2 x, a'.qExpansion_form_coeff hk (rat_ideal_eq_span_absNorm x).2.ne']; dsimp only [q_a]; split_ifs <;> simp [a', DirichletCharacter.twistedDivisorSum_apply, map_sum, map_mul, map_pow, MulChar.ringHomComp_apply])
      (funext fun x ↦ by
        rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat x 1]; change ι (q_a.2 1) = (qExp ratDefaultPolData k (ratFunToAdelic k 𝔫 (a'.form hk))).const 1
        rw [hpair.1, CharIndex.form_def, qExpansion_normCharEisRaise_coeff_zero hk a'.psi a'.phi a'.level_dvd hpar hφ_p]; dsimp only [q_a, a']
        split_ifs with hu
        · simp only [map_div₀, map_neg, map_mul, map_ofNat, map_natCast]; rw [show MulChar.ringHomComp φK ι = MulChar.ringHomComp φK ↑ι.toRatAlgHom from rfl, ← DirichletCharacter.map_generalizedBernoulli φK ι.toRatAlgHom k]; rfl
        · simp)
  have hKval : QExpansion.map K.val.toRingHom q_a = qExp ratDefaultPolData k (ratFunToAdelic k 𝔫 (a.form hk)) := by
    have mk_eq : ∀ {ψ' φ'} (h1 : ψ' = a.psi) (h2 : φ' = a.phi) hp1 hp2 hpar hdvd, (⟨a.u, a.v, a.t, ψ', φ', hp1, hp2, hpar, hdvd⟩ : CharIndex N k) = a := fun h1 h2 _ _ _ _ ↦ by subst h1 h2; rfl
    rw [hmap_q K.val.toRingHom (hψK ▸ a.psi_primitive) (hφK ▸ a.phi_primitive) (by rw [hψK, hφK]; exact a.parity), mk_eq hψK hφK]
  rw [← hKval]; let r (x : ZMod a.v) : ℚ := (a.v : ℚ) ^ ((k : ℤ) - 1) * ((Polynomial.bernoulli k).eval (((if x = 0 then a.v else x.val : ℕ) : ℚ) / a.v)) / (-(2 * (k : ℚ)))
  let D : ℤ := ∏ x : ZMod a.v, ((r x).den : ℤ); have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ Int.natCast_ne_zero.mpr (r x).den_nz
  refine mem_intSpan_of_galoisStable_bddDenom K.val.toRingHom (qExpImage ratDefaultPolData k (ModularForms k (K1 𝔫))) q_a (fun σ ↦ ?_) D hD0 (fun 𝔪 ↦ ?_) fun cl ↦ ?_
  · let ι := K.val.toRingHom.comp σ.toRingHom
    have hfix {n : ℕ} (χ : DirichletCharacter K n) (h : χ (-1) * χ (-1) = 1) : (χ.ringHomComp ι) (-1) = (χ.ringHomComp K.val.toRingHom) (-1) :=
      (sq_eq_one_iff.mp (by rw [← sq] at h; exact h)).elim (fun h1 ↦ by simp [MulChar.ringHomComp_apply, h1]) (fun hm1 ↦ by simp [MulChar.ringHomComp_apply, hm1])
    have hpar : (ψK.ringHomComp ι) (-1) * (φK.ringHomComp ι) (-1) = (-1) ^ (k : ℤ) := by rw [hfix ψK (by rw [← map_mul, neg_one_mul, neg_neg, map_one]), hfix φK (by rw [← map_mul, neg_one_mul, neg_neg, map_one]), hψK, hφK]; exact a.parity
    rw [hmap_q ι ((DirichletCharacter.isPrimitive_ringHomComp_iff ψK ι ι.injective).mpr ((DirichletCharacter.isPrimitive_ringHomComp_iff ψK K.val.toRingHom Subtype.val_injective).mp (hψK ▸ a.psi_primitive))) ((DirichletCharacter.isPrimitive_ringHomComp_iff φK ι ι.injective).mpr ((DirichletCharacter.isPrimitive_ringHomComp_iff φK K.val.toRingHom Subtype.val_injective).mp (hφK ▸ a.phi_primitive))) hpar]
    exact ⟨⟨_, ModularForms_le_holomorphic k _ (ratModularFormToAdelic_mem _)⟩, ratModularFormToAdelic_mem _, rfl⟩
  · refine ⟨⟨(D : K) * q_a.1 𝔪, (isIntegral_intCast D).mul ?_⟩, rfl⟩
    dsimp only [q_a]; split_ifs
    · rw [DirichletCharacter.twistedDivisorSum_apply]; exact IsIntegral.sum _ fun d _ ↦ ((hψK_int _).mul (hφK_int _)).mul ((isIntegral_natCast d).pow _)
    · exact isIntegral_zero
  · refine ⟨⟨(D : K) * q_a.2 cl, ?_⟩, rfl⟩
    dsimp only [q_a]; split_ifs
    · have hber : -DirichletCharacter.generalizedBernoulli φK k / (2 * (k : K)) = ∑ x : ZMod a.v, φK x * ((r x : ℚ) : K) := by
        rw [DirichletCharacter.generalizedBernoulli_def, div_eq_mul_inv, neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_; simp only [r, Rat.cast_div, Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_zpow, eq_ratCast]; ring
      rw [hber, Finset.mul_sum]; refine IsIntegral.sum _ fun x _ ↦ ?_; obtain ⟨k₀, hk₀⟩ := Finset.dvd_prod_of_mem (fun y : ZMod a.v ↦ ((r y).den : ℤ)) (Finset.mem_univ x)
      have hz : ((D : ℚ) * r x : ℚ) = ((k₀ * (r x).num : ℤ) : ℚ) := by rw [show D = (r x).den * k₀ from hk₀]; push_cast; rw [mul_comm ((r x).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
      have hmul : (D : K) * (φK x * ((r x : ℚ) : K)) = φK x * ((k₀ * (r x).num : ℤ) : K) := by have := congrArg (algebraMap ℚ K) hz; simp only [map_mul, eq_ratCast, Rat.cast_intCast] at this; rw [mul_left_comm, ← this]
      rw [hmul]; exact (hφK_int x).mul (isIntegral_intCast _)
    · rw [mul_zero]; exact isIntegral_zero

/-- Conditional `3 ≤ k` Clause 1 from `ℚ`-rational spanning of `CuspForm ((Gamma1 N).map (mapGL ℝ)) k`. -/
theorem rat_integralLatticeFull_of_cuspRatSpan (P : PolarizationData ℚ) {k : ℕ} (hk : 3 ≤ (k : ℤ)) (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (hcusp : ∀ Fcl : CuspForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k, Fcl ∈ Submodule.span ℂ {G : CuspForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k | ∀ n : ℕ, ∃ r : ℚ, (qExpansion 1 G).coeff n = r}) :
    IntegralLatticeFull P k 𝔫 ∧ qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ := by
  have : NeZero (Ideal.absNorm 𝔫.1) := ⟨(rat_ideal_eq_span_absNorm 𝔫).2.ne'⟩; unfold IntegralLatticeFull; rw [rat_formsOver_eq_default, rat_cuspFormsOver_eq_default, rat_qExpImage_eq_default P (le_refl _), rat_qExpImage_eq_default P (CuspForms_le_ModularForms k _)]
  have hcusp_mem : ∀ Fcl : CuspForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k, rat_qMap k 𝔫 (Fcl : ModularForm _ k) ∈ cuspFormsOver ratDefaultPolData k (K1 𝔫) ℂ := by
    intro Fcl; let Lc := (rat_qMap k 𝔫).comp CuspForm.toModularFormₗ; have hmem := Submodule.mem_map_of_mem (f := Lc) (hcusp Fcl); rw [Submodule.map_span] at hmem; refine (Submodule.span_le.mpr <| Set.image_subset_iff.mpr fun G hG ↦ ?_) hmem
    obtain ⟨D, hD, hDZ⟩ := CuspForm.exists_nsmul_qExpansion_coeff_eq_intCast G hG; choose r hr using hG; let q : QExpansion ℚ ℚ := (fun 𝔪 ↦ r (Ideal.absNorm 𝔪.1), fun _ ↦ r 0); have hpair := rat_qExp_of_classical (G : ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k)
    have hq : QExpansion.map (algebraMap ℚ ℂ) q = Lc G := Prod.ext (funext fun 𝔪 ↦ (hr (Ideal.absNorm 𝔪.1)).symm.trans (hpair.2 𝔪).symm) (funext fun cl ↦ by rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat cl 1]; exact (hr 0).symm.trans hpair.1.symm)
    refine mem_cuspFormsOver_complex_of_rat_bddDenom ratDefaultPolData (k : ℤ) 𝔫 ⟨⟨ratFunToAdelic (k : ℤ) 𝔫 G, ModularForms_le_holomorphic _ _ (@ratModularFormToAdelic_mem (k : ℤ) 𝔫 (G : ModularForm _ (k : ℤ)))⟩, ratCuspFormToAdelic_mem G, rfl⟩
      q hq D (Int.natCast_ne_zero.mpr hD) (fun 𝔪 ↦ ⟨(hDZ (Ideal.absNorm 𝔪.1)).choose, Rat.cast_injective (α := ℂ) (by simpa [q, hr, nsmul_eq_mul] using (hDZ (Ideal.absNorm 𝔪.1)).choose_spec.symm)⟩) (fun _ ↦ ⟨(hDZ 0).choose, Rat.cast_injective (α := ℂ) (by simpa [q, hr, nsmul_eq_mul] using (hDZ 0).choose_spec.symm)⟩)
  have hcusp_le : cuspFormsOver ratDefaultPolData k (K1 𝔫) ℂ ≤ formsOver ratDefaultPolData k (K1 𝔫) ℂ := Submodule.span_mono <| Set.image_mono fun c ⟨⟨f, hhol⟩, hf, hq⟩ ↦ ⟨⟨f, hhol⟩, CuspForms_le_ModularForms k _ hf, hq⟩
  refine ⟨?_, ?_⟩
  · rintro _ ⟨⟨f, hhol⟩, hf, rfl⟩; have hfM : f ∈ ModularForms k (K1 𝔫) := hf; change qExp ratDefaultPolData k f ∈ _; let Fcl := ratAdelicToClassicalMF hfM; have hsplit := isCompl_congruenceEisensteinSubspace_cuspFormSubmodule (Gamma_le_Gamma1 (Ideal.absNorm 𝔫.1)) hk
    obtain ⟨fE, hfE, fC, hfC, hsum⟩ := Submodule.mem_sup.mp ((hsplit.sup_eq_top).symm ▸ (Submodule.mem_top : Fcl ∈ ⊤)); rw [← span_range_form_eq_congruenceEisensteinSubspace hk] at hfE
    obtain ⟨Fc, hFc⟩ := (CuspForm.equivCuspFormSubmodule _ k).surjective ⟨fC, hfC⟩; have hFc' : (Fc : ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k) = fC := congrArg Subtype.val hFc
    rw [rat_qExp_eq_of_classical_eq hfM Fcl fun _ ↦ rfl, ← hsum, map_add, ← hFc']; refine Submodule.add_mem _ ?_ (hcusp_le (hcusp_mem Fc))
    have hmemE := Submodule.mem_map_of_mem (f := rat_qMap k 𝔫) hfE; rw [Submodule.map_span] at hmemE; exact (Submodule.span_le.mpr <| by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; exact rat_eisenstein_mem_formsOver ratDefaultPolData hk 𝔫 a) hmemE
  · rintro _ ⟨⟨f, hhol⟩, hf, rfl⟩; have hfC : f ∈ CuspForms k (K1 𝔫) := hf; change qExp ratDefaultPolData k f ∈ _; rw [rat_qExp_eq_of_classical_eq hfC.1 (ratAdelicToClassicalCusp hfC : ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k) fun _ ↦ rfl]; exact hcusp_mem (ratAdelicToClassicalCusp hfC)
end EisensteinGaloisDescent

section DiamondClause2
private lemma rat_fractionalIdeal_eq_span_pos (I : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) : ∃ r : ℚ, 0 < r ∧ (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ r := by
  obtain ⟨a, aI, ha0, hI⟩ := FractionalIdeal.exists_eq_spanSingleton_mul (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ); have haI0 : aI ≠ ⊥ := fun h ↦ I.ne_zero (by simp [h] at hI); obtain ⟨haI_span, haI_pos⟩ := rat_ideal_eq_span_absNorm ⟨aI, mem_nonZeroDivisors_iff_ne_zero.mpr haI0⟩
  let az : ℤ := Rat.ringOfIntegersEquiv a; have haz : (az : ℚ) = a := Rat.ringOfIntegersEquiv_apply_coe a; have haz0 : az ≠ 0 := fun h ↦ ha0 (Rat.ringOfIntegersEquiv.injective (h.trans (map_zero _).symm))
  refine ⟨(Ideal.absNorm aI : ℚ) / |(az : ℚ)|, div_pos (Nat.cast_pos.mpr haI_pos) (abs_pos.mpr (Int.cast_ne_zero.mpr haz0)), ?_⟩
  have hspan_neg : ∀ x : ℚ, FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (-x) = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ x := fun x ↦ FractionalIdeal.ext fun y ↦ by simp only [FractionalIdeal.mem_spanSingleton, Algebra.smul_def, mul_neg]; exact ⟨fun ⟨u, hu⟩ ↦ ⟨-u, by simpa using hu⟩, fun ⟨u, hu⟩ ↦ ⟨-u, by simpa using hu⟩⟩
  have hspan_a : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ ((a : ℚ)⁻¹) = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (|(az : ℚ)|⁻¹) := by rw [← haz]; exact (le_or_gt (0 : ℚ) az).elim (fun h ↦ by rw [abs_of_nonneg h]) (fun h ↦ by rw [abs_of_neg h, inv_neg, hspan_neg])
  have haI_span' : aI = Ideal.span {((Ideal.absNorm aI : ℕ) : 𝓞 ℚ)} := haI_span; conv_lhs => rw [hI, haI_span', FractionalIdeal.coeIdeal_span_singleton, map_natCast, hspan_a, ← map_mul (FractionalIdeal.spanSingleton (𝓞 ℚ)⁰)]
  rw [mul_comm, ← div_eq_mul_inv]
private lemma diamond_mem_CuspForms {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰} (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {f : AdelicFn ℚ} (hf : f ∈ CuspForms k (K1 𝔫)) : diamond 𝔫 𝔞 f ∈ CuspForms k (K1 𝔫) := by
  have hcent : ∀ h : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ], h * scalarGL (primeToIdele 𝔫 𝔞) = scalarGL (primeToIdele 𝔫 𝔞) * h := fun h ↦ by ext i j; simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
  refine ⟨⟨⟨⟨mem_automorphicSubmodule_iff.mpr fun γ hγ g ↦ by simpa [diamond, rightTranslate, mul_assoc] using mem_automorphicSubmodule_iff.mp hf.1.1.1.1 γ hγ (g * scalarGL (primeToIdele 𝔫 𝔞)),
    mem_invariantSubmodule_iff.mpr fun u hu z g ↦ by change f z (g * u * scalarGL (primeToIdele 𝔫 𝔞)) = f z (g * scalarGL (primeToIdele 𝔫 𝔞)); rw [mul_assoc, hcent u, ← mul_assoc]; exact mem_invariantSubmodule_iff.mp hf.1.1.1.2 u hu z _⟩, fun g ↦ hf.1.1.2 _⟩, fun g ↦ hf.1.2 _⟩, fun g ↦ hf.2 _⟩
/-- Identifies `diamond 𝔫 𝔞 f` with a classical `diamondOpCusp k d` on `Γ₁(N)`. -/
theorem rat_diamond_eq_classical_diamondOpCusp (k : ℤ) (𝔫 : (Ideal (𝓞 ℚ))⁰) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {f : AdelicFn ℚ} (hf : f ∈ CuspForms k (K1 𝔫)) :
    ∃ d : (ZMod (Ideal.absNorm 𝔫.1))ˣ, haveI : NeZero (Ideal.absNorm 𝔫.1) := ⟨(rat_ideal_eq_span_absNorm 𝔫).2.ne'⟩; qExp ratDefaultPolData k (diamond 𝔫 𝔞 f) = qExp ratDefaultPolData k (ratFunToAdelic k 𝔫 (TauCeti.diamondOpCusp k d (ratAdelicToClassicalCusp hf))) := by
  have : NeZero (Ideal.absNorm 𝔫.1) := ⟨(rat_ideal_eq_span_absNorm 𝔫).2.ne'⟩; obtain ⟨cl', ⟨γ, hγ, u, hu, hdecomp⟩, _⟩ := exists_eq_mul_componentRep_mul ratDefaultPolData 𝔫 (componentRep ratDefaultPolData 1 * scalarGL (primeToIdele 𝔫 𝔞)); rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat cl' 1] at hdecomp
  obtain ⟨hdet, h00, h01, h10, h11, _, _, _, _⟩ := diamond_hdecomp_entries ratDefaultPolData 1 𝔞 hu hdecomp; obtain ⟨r, hrpos, hrspan⟩ := rat_fractionalIdeal_eq_span_pos 𝔞.1; have hper : periodIdeal ratDefaultPolData 1 = 1 := rat_periodIdeal_eq_one ratDefaultPolData rfl
  have hγdet : (γ.det : ℚ) = r ^ 2 := by
    have hdv := congrArg Units.val hdet; simp only [hper, mul_one, inv_one, one_mul, Units.val_pow_eq_pow_val, coe_toPrincipalIdeal] at hdv; rw [hrspan, ← map_pow] at hdv
    obtain ⟨w, hw⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hdv
    have hγpos : 0 < (γ.det : ℚ) := by simpa [realEmb] using (NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ)) Rat.infinitePlace (NumberField.IsTotallyReal.isReal _)
    rcases Int.isUnit_iff.mp (w.isUnit.map Rat.ringOfIntegersEquiv) with h1 | hm1
    · have hw1 : (w : 𝓞 ℚ) = 1 := Rat.ringOfIntegersEquiv.injective (by simpa using h1); rw [Units.smul_def, Algebra.smul_def, hw1, map_one, one_mul] at hw; exact hw
    · have hw1 : (w : 𝓞 ℚ) = -1 := Rat.ringOfIntegersEquiv.injective (by simpa using hm1); rw [Units.smul_def, Algebra.smul_def, hw1, map_neg, map_one, neg_one_mul] at hw; exfalso; linarith [sq_pos_of_pos hrpos]
  let rU : ℚˣ := Units.mk0 r hrpos.ne'; let g' : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.scalar (Fin 2) rU * γ⁻¹; have hg'det : (g'.det : ℚ) = 1 := by simp [g', rU, hγdet, sq]; field_simp [hrpos.ne']
  have hr_inv : ((𝔞.1⁻¹ : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ r⁻¹ := by rw [Units.val_inv_eq_inv_val, hrspan, FractionalIdeal.spanSingleton_inv]
  have hent_int : ∀ x : ℚ, x ∈ ((𝔞.1⁻¹ : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) → ∃ z : ℤ, (z : ℚ) = r * x := fun x hx ↦ by
    rw [hr_inv, FractionalIdeal.mem_spanSingleton] at hx; obtain ⟨a, ha⟩ := hx; refine ⟨Rat.ringOfIntegersEquiv a, ?_⟩; rw [Rat.ringOfIntegersEquiv_apply_coe, ← ha, Algebra.smul_def, mul_left_comm, mul_inv_cancel₀ hrpos.ne', mul_one]
  rw [← Units.val_inv_eq_inv_val] at h11; obtain ⟨m00, hm00⟩ := hent_int _ (by simpa [hper] using h00); obtain ⟨m01, hm01⟩ := hent_int _ (by simpa [hper] using h01); obtain ⟨m11, hm11⟩ := hent_int _ h11
  have hm10_ex : ∃ z : ℤ, (z : ℚ) = r * (γ⁻¹ : Matrix (Fin 2) (Fin 2) ℚ) 1 0 ∧ (Ideal.absNorm 𝔫.1 : ℤ) ∣ z := by
    simp only [hper, Units.val_one, inv_one, one_mul] at h10; rw [hr_inv, FractionalIdeal.coe_mk0, (rat_ideal_eq_span_absNorm 𝔫).1, FractionalIdeal.coeIdeal_span_singleton, ← map_mul (FractionalIdeal.spanSingleton (𝓞 ℚ)⁰), FractionalIdeal.mem_spanSingleton] at h10
    obtain ⟨a, ha⟩ := h10; refine ⟨Rat.ringOfIntegersEquiv a * (Ideal.absNorm 𝔫.1 : ℤ), ?_, dvd_mul_left _ _⟩; push_cast; rw [Rat.ringOfIntegersEquiv_apply_coe, ← ha, Algebra.smul_def]; simp [mul_left_comm, hrpos.ne']
  obtain ⟨m10, hm10, hdvd10⟩ := hm10_ex; let M : Matrix (Fin 2) (Fin 2) ℤ := !![m00, m01; m10, m11]
  have hM : M.det = 1 := Int.cast_injective (α := ℚ) <| by
    have hcoe : M.map (Int.castRingHom ℚ) = (g' : Matrix (Fin 2) (Fin 2) ℚ) := by ext i j; fin_cases i <;> fin_cases j <;> simp [M, g', rU, hm00, hm01, hm10, hm11]
    rw [Matrix.det_fin_two, show ((M 0 0 * M 1 1 - M 0 1 * M 1 0 : ℤ) : ℚ) = (M.map (Int.castRingHom ℚ)).det by simp [Matrix.det_fin_two], hcoe]; simpa using hg'det
  let g₀ : SL(2, ℤ) := ⟨M, hM⟩; have hg₀ : g₀ ∈ Gamma0 (Ideal.absNorm 𝔫.1) := Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd10)
  have hg₀_eq : mapGL ℚ g₀ = g' := Units.ext <| Matrix.ext fun i j ↦ by rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]; fin_cases i <;> fin_cases j <;> simp [g₀, M, g', rU, hm00, hm01, hm10, hm11]
  refine ⟨(Gamma0Map (Ideal.absNorm 𝔫.1)).toHomUnits ⟨g₀, hg₀⟩, rat_qExp_eq_of_classical_eq (diamond_mem_CuspForms 𝔞 hf).1 ((TauCeti.diamondOpCusp k ((Gamma0Map (Ideal.absNorm 𝔫.1)).toHomUnits ⟨g₀, hg₀⟩) (ratAdelicToClassicalCusp hf) : CuspForm _ k) : ModularForm _ k) fun z ↦ ?_⟩
  change TauCeti.diamondOpCusp k _ (ratAdelicToClassicalCusp hf) z = ratComponentToFun ratDefaultPolData (diamond 𝔫 𝔞 f) z; rw [TauCeti.coe_diamondOpCusp k _ ⟨g₀, hg₀⟩ rfl (ratAdelicToClassicalCusp hf)]
  have hsl_sc : slash k (Matrix.GeneralLinearGroup.scalar (Fin 2) rU) (component ratDefaultPolData 1 f) = component ratDefaultPolData 1 f := by
    ext w; simp only [slash, automorphyFactor_scalar, Algebra.norm_self, MonoidHom.id_apply, rU, Units.val_mk0, hrpos, ↓reduceIte, one_mul]; apply congrArg (component ratDefaultPolData 1 f); funext v; change toGLReal v (Matrix.GeneralLinearGroup.scalar (Fin 2) rU) • w v = w v
    rw [show toGLReal v (Matrix.GeneralLinearGroup.scalar (Fin 2) rU) = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (realEmb v r) (by simpa [realEmb] using hrpos.ne')) from Units.ext <| Matrix.ext fun i j ↦ by simp [toGLReal, realEmb, rU, Matrix.diagonal_apply]; split_ifs <;> simp]; exact UpperHalfPlane.glScalar_smul _ _
  have hr_pos : Matrix.GeneralLinearGroup.scalar (Fin 2) rU ∈ GL2Plus ℚ := by simp [mem_GL2Plus_iff, rU, sq, NumberField.isTotallyPositive_iff, hrpos.ne']
  have h0 : ((ratAdelicToClassicalCusp hf : ℍ → ℂ) ∣[k] mapGL ℝ g₀) z = slash k (mapGL ℚ g₀) (component ratDefaultPolData 1 f) (fun _ ↦ z) := by
    have hcomp : (fun w : HilbertHalfSpace ℚ ↦ (ratAdelicToClassicalCusp hf) (w Rat.infinitePlace)) = component ratDefaultPolData 1 f := funext fun w ↦ by change f (fun _ ↦ w Rat.infinitePlace) _ = f w _; rw [show (fun _ : InfinitePlace ℚ ↦ w Rat.infinitePlace) = w from funext fun v ↦ congrArg w (rat_infinitePlace_uniq v).symm]
    change ((ratAdelicToClassicalCusp hf : ℍ → ℂ) ∣[k] g₀) z = _; rw [← hcomp]; exact (congrFun (ratFunToAdelic_slash_sl2z k (ratAdelicToClassicalCusp hf) g₀) (fun _ ↦ z)).symm
  calc ((ratAdelicToClassicalCusp hf : ℍ → ℂ) ∣[k] mapGL ℝ g₀) z = slash k g' (component ratDefaultPolData 1 f) (fun _ ↦ z) := by rw [h0, hg₀_eq]
    _ = slash k γ⁻¹ (slash k (Matrix.GeneralLinearGroup.scalar (Fin 2) rU) (component ratDefaultPolData 1 f)) (fun _ ↦ z) := congrFun (slash_mul k hr_pos (inv_mem hγ) _) _
    _ = f (fun _ ↦ z) (diagEmb γ * componentRep ratDefaultPolData 1 * u) := by rw [hsl_sc]; exact (apply_eq_slash_inv_component ratDefaultPolData hf.1 hγ hu rfl (fun _ ↦ z)).symm
    _ = ratComponentToFun ratDefaultPolData (diamond 𝔫 𝔞 f) z := by rw [← hdecomp]; rfl
private lemma zmod_units_eq_one_or_neg_one {N : ℕ} (hN : N ∈ ({1, 2, 3, 4, 6} : Set ℕ)) (d : (ZMod N)ˣ) : d = 1 ∨ d = -1 := by
  have hcop (n : ℕ) [NeZero n] (x : (ZMod n)ˣ) : Nat.Coprime x.1.val n ∧ x.1.val < n := ⟨(ZMod.isUnit_iff_coprime _ _).mp (by simp), x.1.val_lt⟩
  have h1 {n : ℕ} [NeZero n] (x : (ZMod n)ˣ) (h : x.1.val = (1 : ZMod n).val) : x = 1 := Units.ext (ZMod.val_injective n h)
  have hm {n : ℕ} [NeZero n] (x : (ZMod n)ˣ) (h : x.1.val = (-1 : ZMod n).val) : x = -1 := Units.ext (ZMod.val_injective n h)
  rcases hN with rfl | rfl | rfl | rfl | rfl; · exact Or.inl (Subsingleton.elim d 1)
  · obtain ⟨hc, hl⟩ := hcop 2 d; interval_cases hv : d.1.val <;> first | exact absurd hc (by decide) | exact Or.inl (h1 d (hv.trans (by decide)))
  · obtain ⟨hc, hl⟩ := hcop 3 d; interval_cases hv : d.1.val <;> first | exact absurd hc (by decide) | exact Or.inl (h1 d (hv.trans (by decide))) | exact Or.inr (hm d (hv.trans (by decide)))
  · obtain ⟨hc, hl⟩ := hcop 4 d; interval_cases hv : d.1.val <;> first | exact absurd hc (by decide) | exact Or.inl (h1 d (hv.trans (by decide))) | exact Or.inr (hm d (hv.trans (by decide)))
  · obtain ⟨hc, hl⟩ := hcop 6 d; interval_cases hv : d.1.val <;> first | exact absurd hc (by decide) | exact Or.inl (h1 d (hv.trans (by decide))) | exact Or.inr (hm d (hv.trans (by decide)))

/-- **Unconditional Clause 2 at small levels `N ∈ {1, 2, 3, 4, 6}`**: holds for all `P`, `k : ℤ`, `𝔞`. -/
theorem rat_diamondIntegralCuspStable_smallLevel (P : PolarizationData ℚ) (k : ℤ) (𝔫 : (Ideal (𝓞 ℚ))⁰) (hN : Ideal.absNorm 𝔫.1 ∈ ({1, 2, 3, 4, 6} : Set ℕ)) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {f : AdelicFn ℚ}
    (hf : f ∈ CuspForms k (K1 𝔫)) (hc : ∃ c : QExpansion ℚ ℤ, QExpansion.map (Int.castRingHom ℂ) c = qExp P k f) : ∃ c' : QExpansion ℚ ℤ, QExpansion.map (Int.castRingHom ℂ) c' = qExp P k (diamond 𝔫 𝔞 f) := by
  have : NeZero (Ideal.absNorm 𝔫.1) := ⟨(rat_ideal_eq_span_absNorm 𝔫).2.ne'⟩; obtain ⟨c, hcf⟩ := hc; rw [qExp_independent_of_P P ratDefaultPolData hf.1] at hcf; rw [qExp_independent_of_P P ratDefaultPolData (diamond_mem_CuspForms 𝔞 hf).1]
  obtain ⟨d, hd⟩ := rat_diamond_eq_classical_diamondOpCusp k 𝔫 𝔞 hf
  have hF : rat_qMap k 𝔫 ((ratAdelicToClassicalCusp hf : CuspForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k) : ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k) = qExp ratDefaultPolData k f := (rat_qExp_eq_of_classical_eq hf.1 _ fun _ ↦ rfl).symm
  rcases zmod_units_eq_one_or_neg_one hN d with rfl | rfl
  · refine ⟨c, hcf.trans ?_⟩; rw [hd, TauCeti.diamondOpCusp_one, LinearMap.id_apply]; exact hF.symm
  · let sgn : ℤ := if Even k then 1 else -1; have hsgn : (sgn : ℂ) = (-1 : ℂ) ^ k := Int.even_or_odd k |>.elim (fun hk ↦ by simp [sgn, hk, hk.neg_one_zpow]) (fun hk ↦ by simp [sgn, Int.not_even_iff_odd.mpr hk, hk.neg_one_zpow])
    refine ⟨sgn • c, ?_⟩; rw [map_zsmul, hcf, hd, TauCeti.diamondOpCusp_neg_one, ← Int.cast_smul_eq_zsmul ℂ, hsgn, ← hF]; exact ((rat_qMap k 𝔫).map_smul ((-1 : ℂ) ^ k) _).symm
/-- **Bounded denominators for `diamond 𝔫 𝔞 f`** from `ℚ`-rationality of its `q`-expansion. -/
theorem rat_diamond_bddDenom_of_rat (P : PolarizationData ℚ) (k : ℤ) (𝔫 : (Ideal (𝓞 ℚ))⁰) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {f : AdelicFn ℚ} (hf : f ∈ CuspForms k (K1 𝔫))
    (hrat : ∃ q : QExpansion ℚ ℚ, QExpansion.map (algebraMap ℚ ℂ) q = qExp P k (diamond 𝔫 𝔞 f)) : ∃ (D : ℕ) (c' : QExpansion ℚ ℤ), D ≠ 0 ∧ QExpansion.map (Int.castRingHom ℂ) c' = (D : ℂ) • qExp P k (diamond 𝔫 𝔞 f) := by
  have : NeZero (Ideal.absNorm 𝔫.1) := ⟨(rat_ideal_eq_span_absNorm 𝔫).2.ne'⟩; rw [qExp_independent_of_P P ratDefaultPolData (diamond_mem_CuspForms 𝔞 hf).1] at hrat ⊢
  obtain ⟨d, hd⟩ := rat_diamond_eq_classical_diamondOpCusp k 𝔫 𝔞 hf; let G := TauCeti.diamondOpCusp k d (ratAdelicToClassicalCusp hf)
  have hd' : qExp ratDefaultPolData k (diamond 𝔫 𝔞 f) = qExp ratDefaultPolData k (ratFunToAdelic k 𝔫 (CuspForm.toModularFormₗ G)) := hd
  have hGq : qExpansion 1 (CuspForm.toModularFormₗ G) = qExpansion 1 G := rfl
  have hG_rat : ∀ n : ℕ, ∃ r : ℚ, (qExpansion 1 G).coeff n = r := by
    obtain ⟨q, hq⟩ := hrat; have hpair := rat_qExp_of_classical (CuspForm.toModularFormₗ G); intro n; rcases eq_or_ne n 0 with rfl | hn
    · refine ⟨q.2 1, ?_⟩; change (qExpansion 1 (CuspForm.toModularFormₗ G)).coeff 0 = _; rw [← hpair.1, ← hd', ← hq]; rfl
    · have hm0 : Ideal.span {(n : 𝓞 ℚ)} ∈ (Ideal (𝓞 ℚ))⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr (by simp [hn])
      have hnorm : Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by rw [Ideal.absNorm_span_singleton, show (n : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) (n : ℤ) from by simp, Algebra.norm_algebraMap, Rat.ringOfIntegersEquiv.toIntLinearEquiv.finrank_eq, Module.finrank_self, pow_one, Int.natAbs_natCast]
      have hmn := hpair.2 ⟨Ideal.span {(n : 𝓞 ℚ)}, hm0⟩; rw [hnorm] at hmn
      refine ⟨q.1 ⟨Ideal.span {(n : 𝓞 ℚ)}, hm0⟩, ?_⟩; change (qExpansion 1 (CuspForm.toModularFormₗ G)).coeff n = _; rw [← hmn, ← hd', ← hq]; rfl
  obtain ⟨D, hD, hDZ⟩ := CuspForm.exists_nsmul_qExpansion_coeff_eq_intCast G hG_rat; choose fℤ hfℤ using hDZ
  obtain ⟨c', hc'⟩ := rat_qExp_smul_int (D : ℤ) (CuspForm.toModularFormₗ G) fℤ fun n ↦ by rw [hGq, show ((D : ℤ) : ℂ) * (qExpansion 1 G).coeff n = D • (qExpansion 1 G).coeff n from (nsmul_eq_mul _ _).symm, hfℤ n]
  exact ⟨D, c', hD, hc'.trans (congrArg ((D : ℂ) • ·) hd.symm)⟩
/-- General Clause 2 from `ℚ`-rationality and `p`-adic integrality at every prime `p`. -/
theorem rat_diamondIntegralCuspStable_of_all_padic (P : PolarizationData ℚ) (k : ℤ) (𝔫 : (Ideal (𝓞 ℚ))⁰) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {f : AdelicFn ℚ}
    (hrat : ∃ q : QExpansion ℚ ℚ, QExpansion.map (algebraMap ℚ ℂ) q = qExp P k (diamond 𝔫 𝔞 f))
    (hpadic : ∀ (p : ℕ) [Fact p.Prime], ∃ (K : Type) (_ : Field K) (_ : Algebra ℤ_[p] K) (ιK : K →+* ℂ) (qₚ : QExpansion ℚ ℤ_[p]), QExpansion.map (ιK.comp (algebraMap ℤ_[p] K)) qₚ = qExp P k (diamond 𝔫 𝔞 f)) :
    ∃ c' : QExpansion ℚ ℤ, QExpansion.map (Int.castRingHom ℂ) c' = qExp P k (diamond 𝔫 𝔞 f) := diamond_int_of_rat_and_all_padic 𝔞 hrat hpadic
end DiamondClause2
end Lib.HilbertModularForms.Geometry.Engine
