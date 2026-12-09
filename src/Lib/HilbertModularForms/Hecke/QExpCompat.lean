module

public import Lib.HilbertModularForms.Analytic.HeckeQExp
public import Lib.HilbertModularForms.Hecke.CosetDecomp
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.NumberField.Global.Approximation.Strong

/-!
# `q`-expansion compatibility of Hecke operators (DK eq. (97))

Establishes:
* `qExp_heckeSum_upperTri`: Fourier-expansion action of the upper-triangular coset sum.
* `qExp_heckeU_of_dvd`: `qExp` compatibility for `U_𝔮` (`𝔮 ∣ 𝔫`) on all of `ModularForms k (K1 𝔫)`.
* `qExp_heckeT` (**DK eq. (97)**): `qExp P k (heckeT k 𝔫 𝔮 f) = heckeQ k 𝔫 χ 𝔮 (qExp P k f)`
  for prime `𝔮`, `1 ≤ k`, and `f ∈ ModularFormsChar k 𝔫 χ` (covering both `T_𝔮` and `U_𝔮`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private theorem norm_le_one_iff_mem_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) : ‖x‖ ≤ 1 ↔ x ∈ v.adicCompletionIntegers F := by
  rw [NumberField.FinitePlace.norm_def]; norm_cast; rw [WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v), HeightOneSpectrum.mem_adicCompletionIntegers]
private theorem isPeriodic_comp (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) (cl : NarrowClassGroup F) :
    IsPeriodic (periodIdeal P cl) (component P cl f) := fun β hβ z ↦ by
  have hs := congrFun (component_slash_eq P hf ((unipotentAdd_mem_Gamma_iff P 𝔫 cl β).mpr hβ)) z; dsimp [unipotentAdd] at hs; erw [slash_upperRightHom] at hs; exact hs
private theorem unitInvariant_comp (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) (cl : NarrowClassGroup F) {ε : (𝓞 F)ˣ}
    (hε : ε ∈ NumberField.totallyPositiveIntegerUnits (K := F)) (z : HilbertHalfSpace F) : component P cl f (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • z) = component P cl f z := by
  have hεnorm : Algebra.norm ℚ ((Units.map (algebraMap (𝓞 F) F).toMonoidHom ε : Fˣ) : F) = 1 := by simpa [← Algebra.coe_norm_int] using Units.norm_eq_one_of_isTotallyPositive ε (NumberField.mem_totallyPositiveIntegerUnits.mp hε)
  have hdet : (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1).det = Units.map (algebraMap (𝓞 F) F).toMonoidHom ε := Units.ext (by simp [diagGLF])
  have hden (w : InfinitePlace F) : UpperHalfPlane.denom (toGLReal w (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1)) (z w) = 1 := by simp [UpperHalfPlane.denom, toGLReal, diagGLF, TauCeti.diagGL_apply]
  have hs := congrFun (component_slash_eq P hf (diag_unit_mem_Gamma P 𝔫 cl hε)) z; rw [slash, automorphyFactor, detNormFactor, hdet, hεnorm, Finset.prod_eq_one fun w _ ↦ by rw [hden w, one_zpow]] at hs; simpa using hs
omit [NumberField.IsTotallyReal F] in
private theorem exists_upperTri_approx (P : PolarizationData F) (cl : NarrowClassGroup F) {𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime) :
    ∃ a₀ : F, a₀ ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) ∧ (∀ r : 𝓞 F, ((P.ϖ cl * primeUniformizer 𝔮 h𝔮)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val *
      ((P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) * localAdele (primePlace 𝔮 h𝔮) r - algebraMap F 𝔸ᶠ[𝓞 F, F] ((r : F) * a₀)) ∈ integralAdeles (𝓞 F) F) ∧
      (∀ β ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F), ∃ x : 𝓞 F, β - (x : F) * a₀ ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) * (𝔮.1 : FractionalIdeal (𝓞 F)⁰ F)) := by
  classical
  let v₀ := primePlace 𝔮 h𝔮; let ϖ_𝔮 := primeUniformizer 𝔮 h𝔮; have hϖq_int : (ϖ_𝔮 : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := (toFractionalIdeal_le_one_iff ϖ_𝔮).mp (by rw [toFractionalIdeal_primeUniformizer, FractionalIdeal.coe_mk0]; exact FractionalIdeal.coeIdeal_le_one)
  have hinv_eq (z : 𝔸ᶠ[𝓞 F, F]ˣ) (v : HeightOneSpectrum (𝓞 F)) : (z⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val v = ((z : 𝔸ᶠ[𝓞 F, F]) v)⁻¹ := (inv_eq_of_mul_eq_one_left (by rw [← FiniteAdeleRing.mul_apply (R := 𝓞 F) (K := F), ← Units.val_mul, inv_mul_cancel]; rfl)).symm
  have hinv_mul (a b : 𝔸ᶠ[𝓞 F, F]ˣ) (v : HeightOneSpectrum (𝓞 F)) : ((a * b)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val v = ((b : 𝔸ᶠ[𝓞 F, F]) v)⁻¹ * ((a : 𝔸ᶠ[𝓞 F, F]) v)⁻¹ := by rw [hinv_eq, Units.val_mul, FiniteAdeleRing.mul_apply, mul_inv_rev, mul_comm]
  have hq_inv_ne {v : HeightOneSpectrum (𝓞 F)} (hv : v ≠ v₀) : (ϖ_𝔮⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val v = 1 := by rw [hinv_eq, primeUniformizer_apply_ne 𝔮 h𝔮 hv, inv_one]
  have hdiv_norm {v : HeightOneSpectrum (𝓞 F)} {c x : v.adicCompletion F} (hle : ‖x‖ ≤ ‖c‖) : c⁻¹ * x ∈ v.adicCompletionIntegers F := by if hc : c = 0 then simp [hc] else (rw [← norm_le_one_iff_mem_adicCompletionIntegers, norm_mul, norm_inv]; exact inv_mul_le_one_of_le₀ hle (norm_nonneg _))
  have hfa_v (x : F) (v : HeightOneSpectrum (𝓞 F)) : (algebraMap F 𝔸ᶠ[𝓞 F, F] x) v = algebraMap F (v.adicCompletion F) x := rfl
  have hfin : {v : HeightOneSpectrum (𝓞 F) | v = v₀ ∨ Valued.v ((P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) v) ≠ 1}.Finite := (Set.finite_singleton v₀).union (Filter.eventually_cofinite.mp (eventually_valued_coe_units_apply_eq_one (P.ϖ cl)))
  let S := hfin.toFinset; let w₀ : InfinitePlace F := Classical.arbitrary _; let U : (v : HeightOneSpectrum (𝓞 F)) → Set (v.adicCompletion F) := fun v ↦ Metric.ball (if v = v₀ then (P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) v else 0) ‖(P.ϖ cl * ϖ_𝔮 : 𝔸ᶠ[𝓞 F, F]) v‖
  obtain ⟨a₀, ha₀S, -, ha₀_out⟩ := exists_forall_algebraMap_mem_and_forall_norm_le_one (Sum.inr w₀) S ∅ (fun _ _ h ↦ by simp at h) (fun _ h ↦ by simp at h) U (fun _ ↦ ∅) (fun v _ ↦ ⟨Metric.isOpen_ball, ⟨_, Metric.mem_ball_self (norm_pos_iff.mpr (coe_units_apply_ne_zero (P.ϖ cl * ϖ_𝔮) v))⟩⟩) (fun _ h ↦ by simp at h)
  have ha₀_v₀ : ((P.ϖ cl * ϖ_𝔮)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val v₀ * (algebraMap F (v₀.adicCompletion F) a₀ - (P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) v₀) ∈ v₀.adicCompletionIntegers F := by
    have hb := Metric.mem_ball.mp (ha₀S v₀ (hfin.mem_toFinset.mpr (Or.inl rfl))); change dist _ (if v₀ = v₀ then (P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) v₀ else 0) < _ at hb; simp only [↓reduceIte, dist_eq_norm] at hb; rw [hinv_eq]; exact hdiv_norm hb.le
  have ha₀_ne : ∀ {v : HeightOneSpectrum (𝓞 F)}, v ≠ v₀ → ((P.ϖ cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val v * algebraMap F (v.adicCompletion F) a₀ ∈ v.adicCompletionIntegers F := fun {v} hv ↦ by
    rw [hinv_eq]; by_cases hvS : v ∈ S
    · have hb := Metric.mem_ball.mp (ha₀S v hvS); change dist _ (if v = v₀ then (P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) v else 0) < _ at hb; simp only [hv, ↓reduceIte, dist_zero_right] at hb
      rw [show (P.ϖ cl * ϖ_𝔮 : 𝔸ᶠ[𝓞 F, F]) v = (P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) v * (ϖ_𝔮 : 𝔸ᶠ[𝓞 F, F]) v from rfl, primeUniformizer_apply_ne 𝔮 h𝔮 hv, mul_one] at hb; exact hdiv_norm hb.le
    · have hval1 : Valued.v ((P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) v) = 1 := not_not.mp fun hne ↦ hvS (hfin.mem_toFinset.mpr (Or.inr hne))
      exact mul_mem (by rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hval1, inv_one]) ((norm_le_one_iff_mem_adicCompletionIntegers v _).mp (ha₀_out v hvS (by simp)))
  have ha₀_mem : a₀ ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) := by
    change a₀ ∈ (TauCeti.HilbertModular.polarizationCoordinateIdeal (P.t cl) : FractionalIdeal (𝓞 F)⁰ F); rw [← algebraMap_mem_finiteAdelicIdeal_iff, mem_finiteAdelicIdeal_iff (P.ϖ cl) (P.toFractionalIdeal_ϖ cl), mem_integralAdeles]; intro v; by_cases hv : v = v₀; swap; · exact ha₀_ne hv
    subst hv; have h1 : ((P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) v₀)⁻¹ * (algebraMap F (v₀.adicCompletion F) a₀ - (P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) v₀) = (ϖ_𝔮 : 𝔸ᶠ[𝓞 F, F]) v₀ * (((P.ϖ cl * ϖ_𝔮)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val v₀ * (algebraMap F (v₀.adicCompletion F) a₀ - (P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) v₀)) := by rw [hinv_mul]; field_simp [coe_units_apply_ne_zero]
    have hadd := add_mem (h1 ▸ mul_mem (mem_integralAdeles.mp hϖq_int v₀) ha₀_v₀) (one_mem _); rw [mul_sub, inv_mul_cancel₀ (coe_units_apply_ne_zero (P.ϖ cl) v₀), sub_add_cancel] at hadd; rw [FiniteAdeleRing.mul_apply, hfa_v, hinv_eq]; exact hadd
  have hr_int (r : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : algebraMap F (v.adicCompletion F) (r : F) ∈ v.adicCompletionIntegers F := by simpa only [← hfa_v] using mem_integralAdeles.mp ((algebraMap_mem_integralAdeles_iff (R := 𝓞 F) (r : F)).mpr ⟨r, rfl⟩) v
  refine ⟨a₀, ha₀_mem, fun r ↦ ?_, fun β hβ ↦ ?_⟩
  · rw [mem_integralAdeles]; intro v; by_cases hv : v = v₀
    · subst hv; have hloc : localAdele v₀ r v₀ = algebraMap F (v₀.adicCompletion F) (r : F) := by rw [localAdele, single_apply_self, IsScalarTower.algebraMap_apply (𝓞 F) F (v₀.adicCompletion F)]
      rw [show (((P.ϖ cl * ϖ_𝔮)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val * ((P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) * localAdele v₀ r - algebraMap F 𝔸ᶠ[𝓞 F, F] ((r : F) * a₀))) v₀ = -(algebraMap F (v₀.adicCompletion F) (r : F) * (((P.ϖ cl * ϖ_𝔮)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val v₀ * (algebraMap F (v₀.adicCompletion F) a₀ - (P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) v₀))) by rw [FiniteAdeleRing.mul_apply, FiniteAdeleRing.sub_apply, FiniteAdeleRing.mul_apply, hloc, hfa_v, map_mul]; ring]; exact neg_mem (mul_mem (hr_int r v₀) ha₀_v₀)
    · have hloc : localAdele v₀ r v = 0 := by rw [localAdele, single_apply_of_ne hv]
      rw [show (((P.ϖ cl * ϖ_𝔮)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val * ((P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) * localAdele v₀ r - algebraMap F 𝔸ᶠ[𝓞 F, F] ((r : F) * a₀))) v = -(algebraMap F (v.adicCompletion F) (r : F) * (((P.ϖ cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val v * algebraMap F (v.adicCompletion F) a₀)) by rw [FiniteAdeleRing.mul_apply, FiniteAdeleRing.sub_apply, FiniteAdeleRing.mul_apply, hloc, mul_zero, zero_sub, hinv_mul, ← hinv_eq, hq_inv_ne hv, one_mul, hinv_eq, hfa_v, map_mul]; ring]; exact neg_mem (mul_mem (hr_int r v) (ha₀_ne hv))
  · let y := ((P.ϖ cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val v₀ * algebraMap F (v₀.adicCompletion F) β; have hy_int : y ∈ v₀.adicCompletionIntegers F := mem_integralAdeles.mp ((mem_finiteAdelicIdeal_iff (P.ϖ cl) (P.toFractionalIdeal_ϖ cl)).mp ((algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr hβ)) v₀
    obtain ⟨x_F, hxS, -, hx_out⟩ := exists_forall_algebraMap_mem_and_forall_norm_le_one (Sum.inr w₀) {v₀} ∅ (fun _ _ h ↦ by simp at h) (fun _ h ↦ by simp at h) (fun v ↦ if hv : v = v₀ then Metric.ball (hv ▸ y) ‖(ϖ_𝔮 : 𝔸ᶠ[𝓞 F, F]) v‖ else ∅) (fun _ ↦ ∅) (fun v hv ↦ by obtain rfl := Finset.mem_singleton.mp hv; exact ⟨by simp [Metric.isOpen_ball], ⟨y, by simp [norm_pos_iff.mpr (coe_units_apply_ne_zero ϖ_𝔮 v₀)]⟩⟩) (fun _ h ↦ by simp at h)
    have hb_ball : ‖algebraMap F (v₀.adicCompletion F) x_F - y‖ < ‖(ϖ_𝔮 : 𝔸ᶠ[𝓞 F, F]) v₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hxS v₀ (Finset.mem_singleton_self v₀)
    have hx_int : algebraMap F 𝔸ᶠ[𝓞 F, F] x_F ∈ integralAdeles (𝓞 F) F := by
      rw [mem_integralAdeles]; intro v; by_cases hv : v = v₀
      · subst hv; simpa [hfa_v] using add_mem ((norm_le_one_iff_mem_adicCompletionIntegers v₀ _).mp (hb_ball.le.trans ((norm_le_one_iff_mem_adicCompletionIntegers v₀ _).mpr (mem_integralAdeles.mp hϖq_int v₀)))) hy_int
      · exact (norm_le_one_iff_mem_adicCompletionIntegers v _).mp (hx_out v (by simp [hv]) (by simp))
    obtain ⟨x, hx⟩ := (algebraMap_mem_integralAdeles_iff (R := 𝓞 F) x_F).mp hx_int; refine ⟨x, ?_⟩
    change β - (x : F) * a₀ ∈ ((periodIdeal P cl * FractionalIdeal.mk0 F 𝔮 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)
    rw [← algebraMap_mem_finiteAdelicIdeal_iff, mem_finiteAdelicIdeal_iff (P.ϖ cl * ϖ_𝔮) (by rw [map_mul, P.toFractionalIdeal_ϖ cl, toFractionalIdeal_primeUniformizer]; rfl), mem_integralAdeles]; intro v; by_cases hv : v = v₀
    · subst hv; have h1 : (ϖ_𝔮⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val v₀ * (y - algebraMap F (v₀.adicCompletion F) x_F) ∈ v₀.adicCompletionIntegers F := by rw [hinv_eq, norm_sub_rev] at *; exact hdiv_norm hb_ball.le
      have hϖ_id : ((P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) v₀)⁻¹ * (P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) v₀ = 1 := inv_mul_cancel₀ (coe_units_apply_ne_zero (P.ϖ cl) v₀)
      rw [show (((P.ϖ cl * ϖ_𝔮)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val * algebraMap F 𝔸ᶠ[𝓞 F, F] (β - (x : F) * a₀)) v₀ = (ϖ_𝔮⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val v₀ * (y - algebraMap F (v₀.adicCompletion F) x_F) - algebraMap F (v₀.adicCompletion F) x_F * (((P.ϖ cl * ϖ_𝔮)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val v₀ * (algebraMap F (v₀.adicCompletion F) a₀ - (P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) v₀)) by rw [FiniteAdeleRing.mul_apply, hfa_v, map_sub, map_mul, show (x : F) = x_F from hx, hinv_mul, hinv_eq ϖ_𝔮 v₀]; dsimp only [y]; rw [hinv_eq (P.ϖ cl) v₀]; linear_combination (algebraMap F (v₀.adicCompletion F) x_F * ((ϖ_𝔮 : 𝔸ᶠ[𝓞 F, F]) v₀)⁻¹) * hϖ_id.symm]; exact sub_mem h1 (mul_mem (mem_integralAdeles.mp hx_int v₀) ha₀_v₀)
    · have hβ_int := mem_integralAdeles.mp ((mem_finiteAdelicIdeal_iff (P.ϖ cl) (P.toFractionalIdeal_ϖ cl)).mp ((algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr hβ)) v
      rw [show (((P.ϖ cl * ϖ_𝔮)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val * algebraMap F 𝔸ᶠ[𝓞 F, F] (β - (x : F) * a₀)) v = ((P.ϖ cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val v * algebraMap F (v.adicCompletion F) β - algebraMap F (v.adicCompletion F) x_F * (((P.ϖ cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val v * algebraMap F (v.adicCompletion F) a₀) by rw [FiniteAdeleRing.mul_apply, hfa_v, map_sub, map_mul, show (x : F) = x_F from hx, hinv_mul, ← hinv_eq, hq_inv_ne hv, one_mul, hinv_eq]; ring]; exact sub_mem hβ_int (mul_mem (mem_integralAdeles.mp hx_int v) (ha₀_ne hv))

open Classical in
omit [NumberField.IsTotallyReal F] in
private theorem upperTri_charSum (P : PolarizationData F) (cl : NarrowClassGroup F) {𝔮 : (Ideal (𝓞 F))⁰} (_h𝔮 : 𝔮.1.IsPrime) [Fintype (𝓞 F ⧸ 𝔮.1)]
    {a₀ : F} (ha₀ : a₀ ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F))
    (hsurj : ∀ β ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F), ∃ x : 𝓞 F, β - (x : F) * a₀ ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) * (𝔮.1 : FractionalIdeal (𝓞 F)⁰ F))
    {b' : F} (hb' : b' ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) * (𝔮.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹) :
    (∑ r : 𝓞 F ⧸ 𝔮.1, Complex.exp (2 * Real.pi * Complex.I * (Algebra.trace ℚ F (-b' * (r.out : F) * a₀) : ℂ))) = if b' ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) then (Ideal.absNorm 𝔮.1 : ℂ) else 0 := by
  let e (x : 𝓞 F) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (Algebra.trace ℚ F (-b' * (x : F) * a₀) : ℂ))
  have hb'_dual : b' ∈ FractionalIdeal.dual ℤ ℚ ((periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) * (𝔮.1 : FractionalIdeal (𝓞 F)⁰ F)) := by rw [FractionalIdeal.dual_eq_mul_inv, mul_inv, ← mul_assoc, ← FractionalIdeal.dual_eq_mul_inv, dual_periodIdeal]; exact hb'
  have htr_eq {x y : 𝓞 F} (hxy : Ideal.Quotient.mk 𝔮.1 x = Ideal.Quotient.mk 𝔮.1 y) : e x = e y := by
    have hmem : ((x - y : 𝓞 F) : F) * a₀ ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) * (𝔮.1 : FractionalIdeal (𝓞 F)⁰ F) := by rw [mul_comm _ (𝔮.1 : FractionalIdeal (𝓞 F)⁰ F)]; exact FractionalIdeal.mul_mem_mul (by rw [FractionalIdeal.mem_coeIdeal]; exact ⟨x - y, Ideal.Quotient.eq.mp hxy, rfl⟩) ha₀
    obtain ⟨m, hm⟩ := (FractionalIdeal.mem_dual (mul_ne_zero (Units.ne_zero (periodIdeal P cl)) (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2))).mp hb'_dual _ hmem; rw [eq_intCast] at hm
    have h1 : Algebra.trace ℚ F (-b' * (x : F) * a₀) - Algebra.trace ℚ F (-b' * (y : F) * a₀) = -(Algebra.traceForm ℚ F b' (((x - y : 𝓞 F) : F) * a₀)) := by rw [Algebra.traceForm_apply, ← map_neg, ← map_sub]; congr 1; simp only [map_sub]; ring
    have hdiff : (Algebra.trace ℚ F (-b' * (x : F) * a₀) : ℂ) = (Algebra.trace ℚ F (-b' * (y : F) * a₀) : ℂ) + (-m : ℤ) := by exact_mod_cast (show Algebra.trace ℚ F (-b' * (x : F) * a₀) = Algebra.trace ℚ F (-b' * (y : F) * a₀) + ((-m : ℤ) : ℚ) by push_cast; linarith [h1, hm])
    simp only [e, hdiff, mul_add, Complex.exp_add]; rw [show 2 * ↑Real.pi * Complex.I * ((-m : ℤ) : ℂ) = ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have he_add (x y : 𝓞 F) : e (x + y) = e x * e y := by dsimp only [e]; rw [show -b' * ((x + y : 𝓞 F) : F) * a₀ = -b' * (x : F) * a₀ + -b' * (y : F) * a₀ by push_cast; ring, map_add, Rat.cast_add, mul_add, Complex.exp_add]
  split_ifs with hb't
  · have h1 (r : 𝓞 F ⧸ 𝔮.1) : e r.out = 1 := by
      have hmem : (r.out : F) * a₀ ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) := by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ r.out ha₀
      obtain ⟨m, hm⟩ := (FractionalIdeal.mem_dual (Units.ne_zero (periodIdeal P cl))).mp (dual_periodIdeal P cl ▸ hb't) _ hmem; rw [eq_intCast, Algebra.traceForm_apply] at hm
      have htr : (Algebra.trace ℚ F (-b' * (r.out : F) * a₀) : ℂ) = ((-m : ℤ) : ℂ) := by exact_mod_cast (show Algebra.trace ℚ F (-b' * (r.out : F) * a₀) = ((-m : ℤ) : ℚ) by rw [show -b' * (r.out : F) * a₀ = -(b' * ((r.out : F) * a₀)) by ring, map_neg, ← hm]; simp)
      simp only [e, htr]; rw [show 2 * ↑Real.pi * Complex.I * ((-m : ℤ) : ℂ) = ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]
    change (∑ r : 𝓞 F ⧸ 𝔮.1, e r.out) = _; simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  · obtain ⟨β, hβ, hβtr⟩ : ∃ β ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F), Algebra.trace ℚ F (b' * β) ∉ Set.range (Int.cast : ℤ → ℚ) := by by_contra! h; exact hb't (dual_periodIdeal P cl ▸ ((FractionalIdeal.mem_dual (Units.ne_zero (periodIdeal P cl))).mpr fun a ha ↦ by simpa using h a ha))
    obtain ⟨x, hx⟩ := hsurj β hβ; obtain ⟨m, hm⟩ := (FractionalIdeal.mem_dual (mul_ne_zero (Units.ne_zero (periodIdeal P cl)) (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2))).mp hb'_dual _ hx; rw [eq_intCast] at hm
    have hex_ne : e x ≠ 1 := fun h1 ↦ by
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1; have hq' : Algebra.trace ℚ F (-b' * (x : F) * a₀) = (n : ℚ) := by exact_mod_cast (mul_left_cancel₀ (a := 2 * Real.pi * Complex.I) (by simp [Real.pi_ne_zero]) (by rw [hn]; ring) : (Algebra.trace ℚ F (-b' * (x : F) * a₀) : ℂ) = (n : ℂ))
      have htr : Algebra.traceForm ℚ F b' (β - (x : F) * a₀) = Algebra.trace ℚ F (b' * β) + Algebra.trace ℚ F (-b' * (x : F) * a₀) := by rw [Algebra.traceForm_apply, ← map_add]; congr 1; ring
      exact hβtr ⟨m - n, by exact_mod_cast (show ((m - n : ℤ) : ℚ) = Algebra.trace ℚ F (b' * β) by push_cast; linarith [hm, htr, hq'])⟩
    let s := Ideal.Quotient.mk 𝔮.1 x
    have hshift : e s.out * ∑ r : 𝓞 F ⧸ 𝔮.1, e r.out = ∑ r : 𝓞 F ⧸ 𝔮.1, e r.out := by rw [Finset.mul_sum]; exact (Finset.sum_congr rfl fun r _ ↦ (he_add _ _).symm.trans (htr_eq (y := (s + r).out) (by simp [s]))).trans (Fintype.sum_equiv (Equiv.addLeft s) _ _ fun _ ↦ rfl)
    exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hshift, sub_self] : (e s.out - 1) * ∑ r : 𝓞 F ⧸ 𝔮.1, e r.out = 0)).resolve_left (sub_ne_zero.mpr (htr_eq (Quotient.out_eq s) ▸ hex_ne))
open Classical in
private theorem integral_unitCube_eF (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {d : F} (hd : d ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)) : (∫ t in unitCube I, eF d (realLinComb I t)) = if d = 0 then 1 else 0 := by
  split_ifs with hd0
  · subst hd0; simp_rw [show ∀ t, eF (0 : F) (realLinComb I t) = 1 from fun t ↦ by simp [eF], MeasureTheory.setIntegral_const, Complex.real_smul, mul_one, MeasureTheory.measureReal_def, volume_unitCube, ENNReal.toReal_one, Complex.ofReal_one]
  · let b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} := ⟨d, hd⟩; have hz0 : dualEquiv I ⟨0, FractionalIdeal.zero_mem _⟩ = 0 := funext fun j ↦ Int.cast_injective (α := ℚ) <| by simp [dualEquiv_apply]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp fun heq ↦ hd0 (congrArg (Subtype.val : _ → F) (@Equiv.injective _ _ (dualEquiv I) b ⟨0, FractionalIdeal.zero_mem _⟩ (heq.trans hz0.symm)))
    have hfac (t) : eF d (realLinComb I t) = (Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w d) : ℂ) * ∏ j, fourier (dualEquiv I b j) (t j : UnitAddCircle) := by simpa [realLinCombAt_one, b] using eF_realLinCombAt_eq I (fun _ ↦ 1) (fun _ ↦ zero_lt_one) t b
    let Ftor : (Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → UnitAddCircle) → ℂ := fun x ↦ ∏ j, fourier (dualEquiv I b j) (x j)
    have hFmeas : Measurable Ftor := Finset.measurable_prod _ fun j _ ↦ (fourier _).continuous.measurable.comp (measurable_pi_apply j)
    simp_rw [hfac, MeasureTheory.integral_const_mul, unitCube]; change (Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w d) : ℂ) * ∫ t in Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1, Ftor (fun i ↦ (t i : UnitAddCircle)) = 0; rw [integral_piIcc_eq_torus (g := Ftor) hFmeas]
    let μ₀ : MeasureTheory.Measure UnitAddCircle := AddCircle.haarAddCircle; have h1d : ∫ u : UnitAddCircle, fourier (dualEquiv I b j₀) u ∂μ₀ = 0 := by have h := congr_fun (fourierCoeff_fourier (T := 1) 0) (-dualEquiv I b j₀); simpa [_root_.fourierCoeff, Pi.single_eq_of_ne (neg_ne_zero.mpr hj₀)] using h
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) ↦ UnitAddCircle) (· = j₀); let : Unique {j // j = j₀} := ⟨⟨⟨j₀, rfl⟩⟩, fun ⟨_, hj⟩ ↦ Subtype.ext hj⟩
    have heq : Ftor = fun x ↦ fourier (dualEquiv I b j₀) ((e x).1 ⟨j₀, rfl⟩) * ∏ j : {j // j ≠ j₀}, fourier (dualEquiv I b j.1) ((e x).2 j) := funext fun x ↦ by dsimp only [Ftor]; rw [← Fintype.prod_subtype_mul_prod_subtype (· = j₀) fun j ↦ fourier (dualEquiv I b j) (x j)]; congr 1; convert Finset.prod_eq_single (⟨j₀, rfl⟩ : {j // j = j₀}) (fun a _ ha ↦ absurd (Subtype.ext a.2) ha) (fun h ↦ absurd (Finset.mem_univ _) h); rfl
    have hpi : ∫ (x : {j // j = j₀} → UnitAddCircle), fourier (dualEquiv I b j₀) (x ⟨j₀, rfl⟩) ∂MeasureTheory.Measure.pi (fun _ ↦ μ₀) = 0 := ((MeasureTheory.measurePreserving_piUnique (fun _ : {j // j = j₀} ↦ μ₀)).integral_comp' (fun u : UnitAddCircle ↦ fourier (dualEquiv I b j₀) u)).trans h1d
    rw [heq, ← (MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ ↦ μ₀) (· = j₀)).symm.integral_comp']; dsimp only [e]; simp_rw [MeasurableEquiv.apply_symm_apply]
    rw [MeasureTheory.integral_prod_mul (fun a : {j // j = j₀} → UnitAddCircle ↦ fourier (dualEquiv I b j₀) (a ⟨j₀, rfl⟩)) (fun y : {j // j ≠ j₀} → UnitAddCircle ↦ ∏ j, fourier (dualEquiv I b j.1) (y j))]; refine mul_eq_zero_of_right _ (mul_eq_zero_of_left ?_ _); convert hpi

private theorem fourierCoeff_heckeSum_upperTri (P : PolarizationData F) {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime) [Fintype (𝓞 F ⧸ 𝔮.1)] {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) (cl : NarrowClassGroup F) :
    ∃ α : Fˣ, NumberField.IsTotallyPositive (α : F) ∧ (P.t (cl * (NarrowClassGroup.mk0 𝔮)⁻¹) : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F) * ((P.t cl : FractionalIdeal (𝓞 F)⁰ F) * (𝔮.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹) ∧
      ∀ b ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F), fourierCoeff (periodIdeal P cl) (component P cl (heckeNormFactor k 𝔮 • ∑ r : 𝓞 F ⧸ 𝔮.1, rightTranslate (heckeCosetRep 𝔮 h𝔮 r) f)) b * normFactor P k cl =
        fourierCoeff (periodIdeal P (cl * (NarrowClassGroup.mk0 𝔮)⁻¹)) (component P (cl * (NarrowClassGroup.mk0 𝔮)⁻¹) f) ((α : F) * b) * normFactor P k (cl * (NarrowClassGroup.mk0 𝔮)⁻¹) := by
  classical
  let cl' := cl * (NarrowClassGroup.mk0 𝔮)⁻¹; let ϖ_𝔮 := primeUniformizer 𝔮 h𝔮; have hq0 : (𝔮.1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by rw [← FractionalIdeal.coe_mk0 (K := F) 𝔮]; exact Units.ne_zero _
  obtain ⟨z, hz, hzeq⟩ := NarrowClassGroup.mk_eq_mk_iff.mp (by rw [map_mul, map_inv, P.mk_t, P.mk_t, NarrowClassGroup.mk_mk0] : NarrowClassGroup.mk (P.t cl * (FractionalIdeal.mk0 F 𝔮)⁻¹) = NarrowClassGroup.mk (P.t cl'))
  obtain ⟨α, hα, rfl⟩ := mem_narrowPrincipalSubgroup.mp hz
  have hα_eq : (P.t cl' : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F) * ((P.t cl : FractionalIdeal (𝓞 F)⁰ F) * (𝔮.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := by rw [← hzeq, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, coe_toPrincipalIdeal, FractionalIdeal.coe_mk0]; ring
  let α_𝔸 := unitEmbedding (𝓞 F) F α; let u := (α_𝔸 * P.ϖ cl')⁻¹ * (P.ϖ cl * ϖ_𝔮)
  have hu_id : toFractionalIdeal u = 1 := by
    rw [map_mul, map_inv, map_mul, map_mul, toFractionalIdeal_unitEmbedding, P.toFractionalIdeal_ϖ, P.toFractionalIdeal_ϖ, toFractionalIdeal_primeUniformizer]; apply Units.ext
    have hα0 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F) ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr α.ne_zero; have hdual0 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, coe_toPrincipalIdeal, FractionalIdeal.coe_mk0, Units.val_one, hα_eq, mul_inv, inv_inv, mul_assoc, inv_mul_cancel_left₀ hα0]
    rw [show (↑(P.t cl) : FractionalIdeal (𝓞 F)⁰ F) * ((𝔮.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * ((FractionalIdeal.dual ℤ ℚ 1)⁻¹ * ((↑(P.t cl))⁻¹ * (FractionalIdeal.dual ℤ ℚ 1 * ↑↑𝔮)))) = ((↑(P.t cl) : FractionalIdeal (𝓞 F)⁰ F) * (↑(P.t cl))⁻¹) * ((𝔮.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * ↑↑𝔮) * ((FractionalIdeal.dual ℤ ℚ 1)⁻¹ * FractionalIdeal.dual ℤ ℚ 1) by ring, mul_inv_cancel₀ (Units.ne_zero _), inv_mul_cancel₀ hq0, inv_mul_cancel₀ hdual0, mul_one, one_mul]
  obtain ⟨a₀, ha₀_mem, ha₀_ur, ha₀_surj⟩ := exists_upperTri_approx P cl h𝔮
  have hcomp_sum (z : HilbertHalfSpace F) : component P cl (∑ r : 𝓞 F ⧸ 𝔮.1, rightTranslate (heckeCosetRep 𝔮 h𝔮 r) f) z = ∑ r : 𝓞 F ⧸ 𝔮.1, ((|Algebra.norm ℚ ((α⁻¹ : Fˣ) : F)| ^ ((k : ℝ) / 2) : ℝ) : ℂ) * component P cl' f (diagGLF α⁻¹ 1 • addReal (-((r.out : F) * a₀)) z) := by
    rw [map_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_; let β_r := (r.out : F) * a₀
    let x_r := ((α_𝔸 * P.ϖ cl')⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val * ((P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) * localAdele (primePlace 𝔮 h𝔮) r.out - algebraMap F 𝔸ᶠ[𝓞 F, F] β_r)
    have hu_eq : (u : 𝔸ᶠ[𝓞 F, F]) * ((P.ϖ cl * ϖ_𝔮)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val = ((α_𝔸 * P.ϖ cl')⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val := by rw [← Units.val_mul]; congr 1; simp [u, mul_assoc]
    have hx_int : x_r ∈ integralAdeles (𝓞 F) F := (show x_r = (u : 𝔸ᶠ[𝓞 F, F]) * (((P.ϖ cl * ϖ_𝔮)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val * ((P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) * localAdele (primePlace 𝔮 h𝔮) r.out - algebraMap F 𝔸ᶠ[𝓞 F, F] β_r)) by dsimp only [x_r]; rw [← mul_assoc, hu_eq]) ▸ mul_mem (mem_integralUnits_iff_val_mem_and_inv_mem.mp ((ker_toFractionalIdeal (R := 𝓞 F) (K := F)) ▸ hu_id)).1 (ha₀_ur r.out)
    have hx_cancel : algebraMap F 𝔸ᶠ[𝓞 F, F] (α : F) * (P.ϖ cl' : 𝔸ᶠ[𝓞 F, F]) * x_r + algebraMap F 𝔸ᶠ[𝓞 F, F] β_r = (P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) * localAdele (primePlace 𝔮 h𝔮) r.out := by rw [← unitEmbedding_apply (R := 𝓞 F) (K := F) α]; dsimp only [x_r]; rw [← Units.val_mul α_𝔸 (P.ϖ cl'), ← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
    have hu_cancel : algebraMap F 𝔸ᶠ[𝓞 F, F] (α : F) * (P.ϖ cl' : 𝔸ᶠ[𝓞 F, F]) * (u : 𝔸ᶠ[𝓞 F, F]) = (P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) * (ϖ_𝔮 : 𝔸ᶠ[𝓞 F, F]) := by rw [← unitEmbedding_apply (R := 𝓞 F) (K := F) α]; change ((α_𝔸 * P.ϖ cl' : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (u : 𝔸ᶠ[𝓞 F, F]) = _; rw [← Units.val_mul, mul_inv_cancel_left, Units.val_mul]
    have hrep : componentRep P cl * heckeCosetRep 𝔮 h𝔮 r = diagEmb (Matrix.GeneralLinearGroup.upperRightHom β_r * diagGLF α 1) * componentRep P cl' * (Matrix.GeneralLinearGroup.upperRightHom x_r * diagGL u 1) := by apply Units.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp only [componentRep, heckeCosetRep, diagGL, TauCeti.diagGL_apply, diagEmb, diagGLF, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.upperRightHom_apply] <;> simp [ϖ_𝔮, hx_cancel, hu_cancel]
    change f z (componentRep P cl * heckeCosetRep 𝔮 h𝔮 r) = _; rw [apply_eq_slash_inv_component P hf (by simpa [mem_GL2Plus_iff, diagGLF] using hα) ((K1 𝔫).mul_mem (upperRightHom_mem_level1 hx_int 𝔫.1) (diagGL_mem_K1_of_mem_integralUnits 𝔫 ((ker_toFractionalIdeal (R := 𝓞 F) (K := F)) ▸ hu_id))) hrep z, mul_inv_rev, show (Matrix.GeneralLinearGroup.upperRightHom β_r)⁻¹ = Matrix.GeneralLinearGroup.upperRightHom (-β_r) from inv_eq_of_mul_eq_one_left (Units.ext <| Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp), show (diagGLF α 1)⁻¹ = diagGLF α⁻¹ 1 from inv_eq_of_mul_eq_one_left (Units.ext <| Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [diagGLF, Matrix.mul_apply, Fin.sum_univ_two]), slash_mul k (by simpa [mem_GL2Plus_iff, diagGLF] using hα.inv) (by simp [mem_GL2Plus_iff]), slash_upperRightHom]
    have hdet : (diagGLF α⁻¹ 1).det = α⁻¹ := Units.ext (by simp [diagGLF]); have hdenom (w : InfinitePlace F) : UpperHalfPlane.denom (toGLReal w (diagGLF α⁻¹ 1)) (addReal (-β_r) z w) = 1 := by simp [UpperHalfPlane.denom, toGLReal, diagGLF, TauCeti.diagGL_apply]
    simp only [slash, automorphyFactor, detNormFactor, hdet, β_r, ← Rat.cast_abs]; rw [Finset.prod_eq_one fun w _ ↦ by rw [hdenom w, one_zpow], mul_one]
  have heF_addReal (d x : F) (z : HilbertHalfSpace F) : eF d (addReal x z) = Complex.exp (2 * Real.pi * Complex.I * (Algebra.trace ℚ F (d * x) : ℂ)) * eF d z := by unfold eF addReal; rw [← Complex.exp_add, ← mul_add]; congr 2; rw [trace_eq_sum_realEmb, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun w _ ↦ by rw [UpperHalfPlane.coe_vadd, map_mul, Complex.ofReal_mul]; ring
  have heF_diag (d : F) (z : HilbertHalfSpace F) : eF d (diagGLF α⁻¹ 1 • z) = eF (((α⁻¹ : Fˣ) : F) * d) z := by
    have hdiag (w : InfinitePlace F) : toGLReal w (diagGLF α⁻¹ 1) = TauCeti.diagGL ![Units.map (realEmb w).toMonoidHom α⁻¹, 1] := by ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, diagGLF]
    have hsmul (w : InfinitePlace F) : ((diagGLF α⁻¹ 1 • z) w : ℂ) = (realEmb w ((α⁻¹ : Fˣ) : F) : ℂ) * (z w : ℂ) := by
      have hdet : 0 < ((toGLReal w (diagGLF α⁻¹ 1)).det : ℝ) := by rw [hdiag]; simp; exact NumberField.isTotallyPositive_iff.mp (by simpa [Units.val_inv_eq_inv_val] using hα.inv) w (IsTotallyReal.isReal w)
      rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos hdet, hdiag]; simp [UpperHalfPlane.num, UpperHalfPlane.denom]
    simp only [eF, hsmul]; congr 2; exact Finset.sum_congr rfl fun w _ ↦ by simp only [map_mul, Complex.ofReal_mul]; ring
  have heF_sub (x y : F) (z : HilbertHalfSpace F) : eF x z * (eF y z)⁻¹ = eF (x - y) z := by simp only [eF, ← Complex.exp_neg, ← Complex.exp_add, ← mul_neg, ← mul_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]; congr 2; exact Finset.sum_congr rfl fun w _ ↦ by rw [sub_eq_add_neg, map_add, map_neg, Complex.ofReal_add, Complex.ofReal_neg]; ring
  have hnorm : heckeNormFactor k 𝔮 * ((|Algebra.norm ℚ ((α⁻¹ : Fˣ) : F)| ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (Ideal.absNorm 𝔮.1 : ℂ) * normFactor P k cl = normFactor P k cl' := by
    simp only [heckeNormFactor, normFactor, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]; congr 1
    have hnq : (0 : ℝ) < Ideal.absNorm 𝔮.1 := by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2))
    have hna : (0 : ℝ) < |Algebra.norm ℚ (α : F)| := Rat.cast_pos.mpr (abs_pos.mpr (Algebra.norm_ne_zero_iff.mpr α.ne_zero))
    have hnt : (0 : ℝ) < (FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ) := by exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
    have habs : (FractionalIdeal.absNorm (P.t cl' : FractionalIdeal (𝓞 F)⁰ F) : ℝ) = |Algebra.norm ℚ (α : F)| * ((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ) * (Ideal.absNorm 𝔮.1 : ℝ)⁻¹) := by rw [hα_eq, map_mul, map_mul, map_inv₀, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm]; push_cast; ring
    rw [habs, show Algebra.norm ℚ ((α⁻¹ : Fˣ) : F) = (Algebra.norm ℚ (α : F))⁻¹ from eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]), abs_inv, Rat.cast_inv, Real.inv_rpow hna.le, ← Real.rpow_neg hna.le, Real.mul_rpow hna.le (mul_nonneg hnt.le (inv_nonneg.mpr hnq.le)), Real.mul_rpow hnt.le (inv_nonneg.mpr hnq.le), Real.inv_rpow hnq.le, ← Real.rpow_neg hnq.le, neg_div]
    calc _ = ((Ideal.absNorm 𝔮.1 : ℝ) ^ ((k : ℝ) / 2 - 1) * (Ideal.absNorm 𝔮.1 : ℝ) ^ (1 : ℝ)) * |Algebra.norm ℚ (α : F)| ^ (-(k : ℝ) / 2) * (FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ (-(k : ℝ) / 2) := by rw [Real.rpow_one]; ring_nf
      _ = _ := by rw [← Real.rpow_add hnq, show (k : ℝ) / 2 - 1 + 1 = (k : ℝ) / 2 by ring]; ring_nf
  have h1_le_qinv : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ (𝔮.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by simpa [inv_mul_cancel₀ hq0] using mul_le_mul_right (FractionalIdeal.coeIdeal_le_one (S := (𝓞 F)⁰) (P := F) (I := 𝔮.1)) (𝔮.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹
  refine ⟨α, hα, hα_eq, fun b hb ↦ ?_⟩
  let I := periodIdeal P cl; let I' := periodIdeal P cl'; let φ := component P cl' f; let D' := {c : F // c ∈ FractionalIdeal.dual ℤ ℚ (I' : FractionalIdeal (𝓞 F)⁰ F)}
  have : Countable F := Countable.of_equiv _ (Module.finBasis ℚ F).equivFun.toEquiv.symm
  let z₀ := diagGLF α⁻¹ 1 • realLinComb I 0; let Cα : ℂ := ((|Algebra.norm ℚ ((α⁻¹ : Fˣ) : F)| ^ ((k : ℝ) / 2) : ℝ) : ℂ)
  have hsum_z₀ := (hasSum_fourier (component_isHolomorphic P cl' hf) (isPeriodic_comp P hf cl') (component_isBigO P cl' hf) (fun _ hε ↦ unitInvariant_comp P hf cl' hε) z₀).summable.norm
  let G : D' → (Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) → ℂ := fun c t ↦ Cα * fourierCoeff I' φ c.1 * (∑ r : 𝓞 F ⧸ 𝔮.1, Complex.exp (2 * Real.pi * Complex.I * (Algebra.trace ℚ F (-(((α⁻¹ : Fˣ) : F) * c.1) * (r.out : F) * a₀) : ℂ))) * eF (((α⁻¹ : Fˣ) : F) * c.1 - b) (realLinComb I t)
  have heq_eF (c : D') (r : 𝓞 F ⧸ 𝔮.1) (t) : eF c.1 (diagGLF α⁻¹ 1 • addReal (-((r.out : F) * a₀)) (realLinComb I t)) * (eF b (realLinComb I t))⁻¹ = Complex.exp (2 * Real.pi * Complex.I * (Algebra.trace ℚ F (-(((α⁻¹ : Fˣ) : F) * c.1) * (r.out : F) * a₀) : ℂ)) * eF (((α⁻¹ : Fˣ) : F) * c.1 - b) (realLinComb I t) := by
    have hsm : diagGLF α⁻¹ 1 • addReal (-((r.out : F) * a₀)) (realLinComb I t) = addReal (((α⁻¹ : Fˣ) : F) * (-((r.out : F) * a₀))) (diagGLF α⁻¹ 1 • realLinComb I t) := by ext w; simp only [smul_apply, addReal, UpperHalfPlane.coe_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal, diagGLF, Matrix.GeneralLinearGroup.map_apply, TauCeti.diagGL_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]; rw [UpperHalfPlane.σ]; split_ifs <;> simp [mul_add]
    rw [hsm, heF_addReal, heF_diag, mul_assoc, heF_sub, show c.1 * (((α⁻¹ : Fˣ) : F) * (-((r.out : F) * a₀))) = -(((α⁻¹ : Fˣ) : F) * c.1) * (r.out : F) * a₀ by ring]
  have hnorm_eF (d : F) (t) : ‖eF d (realLinComb I t)‖ = ‖eF d (realLinComb I 0)‖ := by
    have hre (z : ℂ) : (2 * (Real.pi : ℂ) * Complex.I * z).re = -(2 * Real.pi) * z.im := by simp [Complex.mul_re]
    have him (w : InfinitePlace F) : ((realLinComb I t w : ℂ)).im = ((realLinComb I 0 w : ℂ)).im := by simp [realLinComb]
    simp only [eF, Complex.norm_exp, hre, Complex.im_sum]; congr 2; exact Finset.sum_congr rfl fun w _ ↦ by simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him w]
  let boundVal : D' → ℝ := fun c ↦ (‖Cα‖ * (Fintype.card (𝓞 F ⧸ 𝔮.1) : ℝ)) * ‖fourierCoeff I' φ c.1 * eF c.1 z₀‖ * ‖(eF b (realLinComb I 0))⁻¹‖
  have hhas : HasSum (fun c : D' ↦ ∫ t in unitCube I, G c t) (fourierCoeff I (component P cl (∑ r : 𝓞 F ⧸ 𝔮.1, rightTranslate (heckeCosetRep 𝔮 h𝔮 r) f)) b) := by
    rw [fourierCoeff_of_mem_dual _ (dual_periodIdeal P cl ▸ hb)]
    refine MeasureTheory.hasSum_integral_of_dominated_convergence (fun c _ ↦ boundVal c) (fun c ↦ (continuous_const.mul (continuous_comp_realLinComb (isHolomorphic_eF _))).aestronglyMeasurable) (fun c ↦ Filter.Eventually.of_forall fun t ↦ ?_) (Filter.Eventually.of_forall fun _ ↦ (hsum_z₀.mul_left _).mul_right _) (by have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (unitCube I)) := ⟨by rw [MeasureTheory.Measure.restrict_apply_univ, volume_unitCube]; exact ENNReal.one_lt_top⟩; exact MeasureTheory.integrable_const _) (Filter.Eventually.of_forall fun t ↦ ?_)
    · have hnorm_G : ‖G c t‖ = ‖Cα‖ * ‖fourierCoeff I' φ c.1 * eF c.1 z₀‖ * ‖(eF b (realLinComb I 0))⁻¹‖ * ‖∑ r : 𝓞 F ⧸ 𝔮.1, Complex.exp (2 * Real.pi * Complex.I * (Algebra.trace ℚ F (-(((α⁻¹ : Fˣ) : F) * c.1) * (r.out : F) * a₀) : ℂ))‖ := by dsimp only [G]; rw [← heF_sub]; simp only [norm_mul]; rw [show ‖eF (((α⁻¹ : Fˣ) : F) * c.1) (realLinComb I t)‖ = ‖eF c.1 z₀‖ by dsimp only [z₀]; rw [heF_diag, hnorm_eF], show ‖(eF b (realLinComb I t))⁻¹‖ = ‖(eF b (realLinComb I 0))⁻¹‖ by rw [norm_inv, norm_inv, hnorm_eF]]; ring
      have hsum_le : ‖∑ r : 𝓞 F ⧸ 𝔮.1, Complex.exp (2 * Real.pi * Complex.I * (Algebra.trace ℚ F (-(((α⁻¹ : Fˣ) : F) * c.1) * (r.out : F) * a₀) : ℂ))‖ ≤ (Fintype.card (𝓞 F ⧸ 𝔮.1) : ℝ) := (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ 1 fun r _ ↦ by rw [Complex.norm_exp]; simp [Complex.mul_re]).trans_eq (by simp))
      rw [hnorm_G]; exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by dsimp [boundVal]; ring)
    · rw [hcomp_sum, Finset.sum_mul]; refine (hasSum_sum fun r _ ↦ ((hasSum_fourier (component_isHolomorphic P cl' hf) (isPeriodic_comp P hf cl') (component_isBigO P cl' hf) (fun _ hε ↦ unitInvariant_comp P hf cl' hε) (diagGLF α⁻¹ 1 • addReal (-((r.out : F) * a₀)) (realLinComb I t))).mul_left Cα).mul_right (eF b (realLinComb I t))⁻¹).congr_fun fun c ↦ ?_
      dsimp only [G]; calc _ = Cα * (fourierCoeff I' φ c.1 * ((∑ r : 𝓞 F ⧸ 𝔮.1, Complex.exp (2 * Real.pi * Complex.I * (Algebra.trace ℚ F (-(((α⁻¹ : Fˣ) : F) * c.1) * (r.out : F) * a₀) : ℂ))) * eF (((α⁻¹ : Fˣ) : F) * c.1 - b) (realLinComb I t))) := by ring
        _ = Cα * ∑ r : 𝓞 F ⧸ 𝔮.1, fourierCoeff I' φ c.1 * (eF c.1 (diagGLF α⁻¹ 1 • addReal (-((r.out : F) * a₀)) (realLinComb I t)) * (eF b (realLinComb I t))⁻¹) := by simp_rw [heq_eF, Finset.sum_mul, Finset.mul_sum]
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hPt_le : (P.t cl : FractionalIdeal (𝓞 F)⁰ F) ≤ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) * (𝔮.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by simpa [mul_comm] using mul_le_mul_left h1_le_qinv (P.t cl : FractionalIdeal (𝓞 F)⁰ F)
  have hc₀_mem : (α : F) * b ∈ FractionalIdeal.dual ℤ ℚ (I' : FractionalIdeal (𝓞 F)⁰ F) := by rw [dual_periodIdeal, hα_eq]; exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) (hPt_le hb)
  let c₀ : D' := ⟨(α : F) * b, hc₀_mem⟩
  have hsingle : ∀ c : D', c ≠ c₀ → ∫ t in unitCube I, G c t = 0 := fun c hc ↦ by
    have hb'_mem : ((α⁻¹ : Fˣ) : F) * c.1 ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) * (𝔮.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by have hc' : c.1 ∈ (P.t cl' : FractionalIdeal (𝓞 F)⁰ F) := dual_periodIdeal P cl' ▸ c.2; rw [hα_eq] at hc'; simpa [mul_assoc, inv_mul_cancel₀ α.ne_zero] using FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ ((α⁻¹ : Fˣ) : F)) hc'
    simp only [G, MeasureTheory.integral_const_mul, upperTri_charSum P cl h𝔮 ha₀_mem ha₀_surj hb'_mem]; split_ifs with hbt
    · have hne0 : ((α⁻¹ : Fˣ) : F) * c.1 - b ≠ 0 := fun h0 ↦ hc (Subtype.ext <| by rw [show c.1 = (α : F) * (((α⁻¹ : Fˣ) : F) * c.1) by rw [← mul_assoc, Units.val_inv_eq_inv_val, mul_inv_cancel₀ α.ne_zero, one_mul], sub_eq_zero.mp h0]); rw [integral_unitCube_eF I (dual_periodIdeal P cl ▸ Submodule.sub_mem _ hbt hb)]; simp only [hne0, ↓reduceIte, mul_zero]
    · simp
  have hfc_eq : fourierCoeff I (component P cl (∑ r : 𝓞 F ⧸ 𝔮.1, rightTranslate (heckeCosetRep 𝔮 h𝔮 r) f)) b = Cα * fourierCoeff I' φ ((α : F) * b) * (Ideal.absNorm 𝔮.1 : ℂ) := by
    rw [← hhas.tsum_eq, tsum_eq_single c₀ hsingle]; have hb'_eq : ((α⁻¹ : Fˣ) : F) * c₀.1 = b := by simp [c₀, Units.val_inv_eq_inv_val]
    have hb'_mem : b ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) * (𝔮.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := hPt_le hb
    simp only [G, MeasureTheory.integral_const_mul, hb'_eq, c₀, upperTri_charSum P cl h𝔮 ha₀_mem ha₀_surj hb'_mem, hb, ↓reduceIte, sub_self, integral_unitCube_eF I (FractionalIdeal.zero_mem _), mul_one]
  rw [map_smul, fourierCoeff_smul, hfc_eq]; change (heckeNormFactor k 𝔮 * (Cα * fourierCoeff I' φ ((α : F) * b) * (Ideal.absNorm 𝔮.1 : ℂ))) * normFactor P k cl = _
  rw [show (heckeNormFactor k 𝔮 * (Cα * fourierCoeff I' φ ((α : F) * b) * (Ideal.absNorm 𝔮.1 : ℂ))) * normFactor P k cl = (heckeNormFactor k 𝔮 * Cα * (Ideal.absNorm 𝔮.1 : ℂ) * normFactor P k cl) * fourierCoeff I' φ ((α : F) * b) by ring, hnorm]; ring

/-- Fourier-expansion evaluation of the upper-triangular coset sum in `T_𝔮` / `U_𝔮`:
`(N 𝔮)^{k/2 - 1} • ∑_{r : 𝓞 F ⧸ 𝔮} R(heckeCosetRep 𝔮 h𝔮 r) f` shifts `c(𝔪) ↦ c(𝔪 𝔮)` and
`c_cl(0) ↦ c_{cl [𝔮]⁻¹}(0)`. -/
theorem qExp_heckeSum_upperTri (P : PolarizationData F) {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰}
    (h𝔮 : 𝔮.1.IsPrime) [Fintype (𝓞 F ⧸ 𝔮.1)] {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) :
    qExp P k (heckeNormFactor k 𝔮 •
        ∑ r : 𝓞 F ⧸ 𝔮.1, rightTranslate (heckeCosetRep 𝔮 h𝔮 r) f) =
      (fun 𝔪 ↦ (qExp P k f).coeff (𝔪 * 𝔮),
       fun cl ↦ (qExp P k f).const (cl * (NarrowClassGroup.mk0 𝔮)⁻¹)) := by
  ext 𝔪
  · let cl := posGeneratorClass 𝔪; let cl' := posGeneratorClass (𝔪 * 𝔮)
    have hcl' : cl * (NarrowClassGroup.mk0 𝔮)⁻¹ = cl' := by simp [cl, cl', posGeneratorClass, map_mul, mul_inv_rev, mul_comm]
    obtain ⟨α, hα, hα_eq, hfc⟩ := fourierCoeff_heckeSum_upperTri P h𝔮 hf cl; obtain ⟨hb_pos, hb_span⟩ := posGenerator_spec P 𝔪; obtain ⟨hmq_pos, hmq_span⟩ := posGenerator_spec P (𝔪 * 𝔮)
    have hb_mem : posGenerator P 𝔪 ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := FractionalIdeal.spanSingleton_le_iff_mem.mp <| by rw [hb_span]; simpa using mul_le_mul_of_nonneg_right (FractionalIdeal.coeIdeal_le_one (S := (𝓞 F)⁰) (P := F) (I := 𝔪.1)) zero_le
    have hq0 : (𝔮.1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by rw [← FractionalIdeal.coe_mk0 (K := F) 𝔮]; exact Units.ne_zero _
    have hsp : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((α : F) * posGenerator P 𝔪) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (posGenerator P (𝔪 * 𝔮)) := by
      rw [map_mul, hb_span, hmq_span]; change _ = ((𝔪 * 𝔮).1 : FractionalIdeal (𝓞 F)⁰ F) * (P.t cl' : FractionalIdeal (𝓞 F)⁰ F)
      rw [← hcl', hα_eq]; simp only [Submonoid.coe_mul, FractionalIdeal.coeIdeal_mul]
      rw [show (FractionalIdeal.spanSingleton (𝓞 F)⁰) ↑α * (↑↑𝔪 * ↑(P.t cl)) = (FractionalIdeal.spanSingleton (𝓞 F)⁰) ↑α * ↑↑𝔪 * ↑(P.t cl) * ((𝔮.1 : FractionalIdeal (𝓞 F)⁰ F) * (𝔮.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹) by rw [mul_inv_cancel₀ hq0, mul_one, mul_assoc]]; ring
    obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hsp; have hu' : ((u : 𝓞 F) : F) * ((α : F) * posGenerator P 𝔪) = posGenerator P (𝔪 * 𝔮) := by simpa [Units.smul_def, Algebra.smul_def] using hu
    have hupos : u ∈ NumberField.totallyPositiveIntegerUnits (K := F) := by
      rw [NumberField.mem_totallyPositiveIntegerUnits, NumberField.isTotallyPositive_iff]; intro w hw; have h2 := NumberField.isTotallyPositive_iff.mp hmq_pos w hw; rw [← hu', map_mul] at h2
      exact pos_of_mul_pos_left h2 (NumberField.isTotallyPositive_iff.mp (hα.mul hb_pos) w hw).le
    have hfc_eq := fourierCoeff_unit_mul (component_isHolomorphic P cl' hf) (isPeriodic_comp P hf cl') hupos (unitInvariant_comp P hf cl' hupos) ((α : F) * posGenerator P 𝔪); rw [hu'] at hfc_eq
    change fourierCoeff (periodIdeal P cl) (component P cl _) (posGenerator P 𝔪) * normFactor P k cl = fourierCoeff (periodIdeal P cl') (component P cl' f) (posGenerator P (𝔪 * 𝔮)) * normFactor P k cl'; rw [hfc (posGenerator P 𝔪) hb_mem, hcl', ← hfc_eq]
  · obtain ⟨α, _, _, hfc⟩ := fourierCoeff_heckeSum_upperTri P h𝔮 hf 𝔪; simpa [qExp, QExpansion.const] using hfc 0 (FractionalIdeal.zero_mem _)

/-- For prime `𝔮 ∣ 𝔫`, analytic `U_𝔮` shifts `q`-expansions on all of `ModularForms k (K1 𝔫)`
(no nebentypus or weight lower bound required). -/
theorem qExp_heckeU_of_dvd (P : PolarizationData F) {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰}
    (h𝔮 : 𝔮.1.IsPrime) (hdvd : 𝔮.1 ∣ 𝔫.1) {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) :
    qExp P k (heckeU k 𝔫 𝔮 f) =
      (fun 𝔪 ↦ (qExp P k f).coeff (𝔪 * 𝔮),
       fun cl ↦ (qExp P k f).const (cl * (NarrowClassGroup.mk0 𝔮)⁻¹)) := by
  have : Finite (𝓞 F ⧸ 𝔮.1) := Ideal.finiteQuotientOfFreeOfNeBot 𝔮.1
    (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2)
  let : Fintype (𝓞 F ⧸ 𝔮.1) := Fintype.ofFinite _
  rw [heckeU, heckeT_eq_sum_of_dvd k h𝔮 hdvd hf.1.1.2]
  exact qExp_heckeSum_upperTri P h𝔮 hf

omit [NumberField.IsTotallyReal F] in
theorem not_mem_integralIdealsPrimeTo_of_dvd {𝔫 𝔮 : (Ideal (𝓞 F))⁰}
    (h𝔮 : 𝔮.1.IsPrime) (hdvd : 𝔮.1 ∣ 𝔫.1) :
    𝔮.1 ∉ integralIdealsPrimeTo (narrowRayModulus 𝔫) := fun hmem ↦ by
  have hsup : 𝔮.1 ⊔ 𝔫.1 = ⊤ :=
    (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp hmem)).2
  exact h𝔮.ne_top (by rw [← hsup, sup_eq_left.mpr (Ideal.le_of_dvd hdvd)])

omit [NumberField.IsTotallyReal F] in
theorem mem_integralIdealsPrimeTo_of_not_dvd {𝔫 𝔮 : (Ideal (𝓞 F))⁰}
    (h𝔮 : 𝔮.1.IsPrime) (hndvd : ¬ 𝔮.1 ∣ 𝔫.1) :
    𝔮.1 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := by
  rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top,
    narrowRayModulus_finitePart]
  refine ⟨by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2, ?_⟩
  have hmax : 𝔮.1.IsMaximal := h𝔮.isMaximal (by
    simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2)
  by_contra htop
  exact hndvd (Ideal.dvd_iff_le.mpr (le_sup_right.trans (hmax.eq_of_le htop le_sup_left).ge))

/-- **DK eq. (97)**: for weight `k ≥ 1`, prime `𝔮`, and `f ∈ ModularFormsChar k 𝔫 χ`, the analytic
Hecke operator `heckeT k 𝔫 𝔮` (which is `U_𝔮` when `𝔮 ∣ 𝔫`) agrees with `heckeQ k 𝔫 χ 𝔮` on
`q`-expansions. -/
theorem qExp_heckeT (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k) {𝔫 𝔮 : (Ideal (𝓞 F))⁰}
    (h𝔮 : 𝔮.1.IsPrime) {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F}
    (hf : f ∈ ModularFormsChar k 𝔫 χ) :
    qExp P k (heckeT k 𝔫 𝔮 f) = heckeQ k 𝔫 χ 𝔮 (qExp P k f) := by
  classical
  by_cases hdvd : 𝔮.1 ∣ 𝔫.1
  · have hchar : charOnIdeal χ 𝔮.1 = 0 :=
      charOnIdeal_eq_zero_of_not_coprime χ (not_mem_integralIdealsPrimeTo_of_dvd h𝔮 hdvd)
    rw [qExp_heckeU_of_dvd P h𝔮 hdvd hf.1]
    ext <;> simp [heckeQ, hchar]
  · have : Finite (𝓞 F ⧸ 𝔮.1) := Ideal.finiteQuotientOfFreeOfNeBot 𝔮.1
      (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2)
    let : Fintype (𝓞 F ⧸ 𝔮.1) := Fintype.ofFinite _
    rw [heckeT_eq_sum_of_not_dvd k h𝔮 hdvd hf.1.1.1.2, smul_add]
    let f₁ : AdelicFn F := heckeNormFactor k 𝔮 •
      ∑ r : 𝓞 F ⧸ 𝔮.1, rightTranslate (heckeCosetRep 𝔮 h𝔮 r) f
    let f₂ : AdelicFn F := heckeNormFactor k 𝔮 • rightTranslate (heckeInfRep 𝔮 h𝔮) f
    have hadd : qExp P k (f₁ + f₂) = qExp P k f₁ + qExp P k f₂ :=
      (qExpLinear P k).map_add
        ⟨f₁, Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ g ↦ hf.1.1.2 _)⟩
        ⟨f₂, Submodule.smul_mem _ _ fun g ↦ hf.1.1.2 _⟩
    have hq₁ := qExp_heckeSum_upperTri P h𝔮 hf.1
    have hmem := mem_integralIdealsPrimeTo_of_not_dvd h𝔮 hdvd
    let 𝔮_id : idealsPrimeTo (narrowRayModulus 𝔫) :=
      TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F (narrowRayModulus 𝔫).support ⟨𝔮.1, hmem⟩
    have h𝔮_frac : (𝔮_id : (FractionalIdeal (𝓞 F)⁰ F)ˣ) = FractionalIdeal.mk0 F 𝔮 :=
      Units.ext (by simp [𝔮_id, TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom])
    have hϖ_one : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 →
        ((primeUniformizer 𝔮 h𝔮 : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = 1 := fun v hv ↦
      primeUniformizer_apply_ne 𝔮 h𝔮 fun heq ↦ hdvd (by simpa [heq, primePlace] using hv)
    have hfd := (Submodule.mem_iInf _).1 hf.2 𝔮_id
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hfd
    have hscal : rightTranslate (scalarGL (primeUniformizer 𝔮 h𝔮)) f =
        (charOnIdeal χ 𝔮.1 : ℂ) • f := by
      rw [diamond_eq_rightTranslate_scalarGL 𝔮_id
        ((toFractionalIdeal_primeUniformizer 𝔮 h𝔮).trans h𝔮_frac.symm) hϖ_one hf.1, hfd]
      simp only [charOnIdeal, hmem, ↓reduceDIte, idealClass_apply, 𝔮_id]
    have hnq : (0 : ℝ) < Ideal.absNorm 𝔮.1 := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (by
        simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2))
    have hdiag : rightTranslate (diagGL (primeUniformizer 𝔮 h𝔮)⁻¹ 1) f =
        (((Ideal.absNorm 𝔮.1 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) • levelRaise k 𝔮 f := by
      let u := (idealIdele (FractionalIdeal.mk0 F 𝔮)) * (primeUniformizer 𝔮 h𝔮)⁻¹
      have hu : u ∈ integralUnits (𝓞 F) F := by
        rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv,
          toFractionalIdeal_idealIdele, toFractionalIdeal_primeUniformizer, mul_inv_cancel]
      have hmul : diagGL (primeUniformizer 𝔮 h𝔮)⁻¹ 1 =
          diagGL (idealIdele (FractionalIdeal.mk0 F 𝔮))⁻¹ 1 * diagGL u 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [diagGL, TauCeti.diagGL_apply, Matrix.mul_apply, Fin.sum_univ_two, u]
      have hrt : rightTranslate (diagGL (primeUniformizer 𝔮 h𝔮)⁻¹ 1) f =
          rightTranslate (diagGL (idealIdele (FractionalIdeal.mk0 F 𝔮))⁻¹ 1) f := by
        ext z g; change f z (g * diagGL (primeUniformizer 𝔮 h𝔮)⁻¹ 1) = _
        rw [hmul, ← mul_assoc]
        exact mem_invariantSubmodule_iff.mp hf.1.1.1.2 _ (diagGL_mem_K1_of_mem_integralUnits 𝔫 hu) z _
      rw [hrt, levelRaise, LinearMap.smul_apply, smul_smul, ← Complex.ofReal_mul,
        ← Real.rpow_add hnq, neg_div, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, one_smul]
    have hf₂_eq : f₂ = (charOnIdeal χ 𝔮.1 * (Ideal.absNorm 𝔮.1 : ℂ) ^ (k - 1).toNat) •
        levelRaise k 𝔮 f := by
      have hcomm : scalarGL (primeUniformizer 𝔮 h𝔮) * diagGL (primeUniformizer 𝔮 h𝔮)⁻¹ 1 =
          diagGL (primeUniformizer 𝔮 h𝔮)⁻¹ 1 * scalarGL (primeUniformizer 𝔮 h𝔮) := by
        ext i j; simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
      have hinf : rightTranslate (heckeInfRep 𝔮 h𝔮) f =
          rightTranslate (diagGL (primeUniformizer 𝔮 h𝔮)⁻¹ 1)
            (rightTranslate (scalarGL (primeUniformizer 𝔮 h𝔮)) f) := by
        ext z g; simp [heckeInfRep_eq_scalar_mul_diag_inv, hcomm, rightTranslate, mul_assoc]
      have hpow : heckeNormFactor k 𝔮 * (((Ideal.absNorm 𝔮.1 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) =
          (Ideal.absNorm 𝔮.1 : ℂ) ^ (k - 1).toNat := by
        rw [heckeNormFactor, ← Complex.ofReal_mul, ← Real.rpow_add hnq,
          show (k : ℝ) / 2 - 1 + (k : ℝ) / 2 = ((k - 1).toNat : ℝ) by
            have h1 : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
            have h2 : ((k - 1).toNat : ℝ) = (k : ℝ) - 1 := by exact_mod_cast h1
            linarith, Real.rpow_natCast]; simp
      change heckeNormFactor k 𝔮 • rightTranslate (heckeInfRep 𝔮 h𝔮) f = _
      rw [hinf, hscal, map_smul, hdiag, smul_comm (charOnIdeal χ 𝔮.1), smul_smul, smul_smul,
        hpow, mul_comm]
    have hq₂ : qExp P k f₂ =
        (charOnIdeal χ 𝔮.1 * (Ideal.absNorm 𝔮.1 : ℂ) ^ (k - 1).toNat) •
          levelRaiseQ 𝔮 (qExp P k f) := by
      have hsm := (qExpLinear P k).map_smul
        (charOnIdeal χ 𝔮.1 * (Ideal.absNorm 𝔮.1 : ℂ) ^ (k - 1).toNat)
        ⟨levelRaise k 𝔮 f, ModularForms_le_holomorphic k (K1 (𝔫 * 𝔮)) (levelRaise_mem hf.1)⟩
      rw [hf₂_eq]
      refine hsm.trans ?_
      change _ • qExp P k (levelRaise k 𝔮 f) = _
      rw [qExp_levelRaise P hf.1]
    change qExp P k (f₁ + f₂) = _; rw [hadd, hq₁, hq₂]
    ext 𝔪
    · simp only [Prod.fst_add, Pi.add_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
        levelRaiseQ, heckeQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff]
      split_ifs <;> ring
    · simp only [Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        levelRaiseQ, heckeQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.const]

end Lib.HilbertModularForms
