module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeBaseChangeIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AutInvarianceCoprime
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.CrossAdelicCoprime
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaSectGrp
import Lib.HilbertModularForms.Silliman.ConstTerm.GoodReductionTransfer.MoebiusLattice
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.MoebiusKernel
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.QuotientComplex
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.QuotientComplexBase
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.SemilinearConj
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.UniformisationLift
import Lib.HilbertModularForms.Silliman.ConstTerm.RMFiberIsogeny
import Lib.Shimura.ArcExtension
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two-Family Complex Ideal-Quotient Isomorphisms

Extends `MoebiusKernel` and `ComplexIdealIsog` to two families `X₁, X₂` of polarizations `P₁, P₂`:
1. `absNorm_smul_vecMul_mem_polarizationLattice_cross` &
   `rmMoebiusMap_mem_rmLattice_iff_forall_rmIntAction_cross`
2. `exists_nat_rmAutomorphyForm_moebius_cross`
3. `exists_rm_moebius_ideal_isogeny_cross` & `exists_complex_idealQuotient_iso_cross`
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField NumberField.InfinitePlace Over TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  New New.Variety Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst

section CrossIdealQuotient

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
theorem absNorm_smul_vecMul_mem_polarizationLattice_cross
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {γ : GL (Fin 2) F} {𝔞 : Ideal (𝓞 F)}
    (hlat : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔞 • polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F))
    {w : Fin 2 → F} (hw : w ∈ polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F)) :
    (Ideal.absNorm 𝔞 : F) • (w ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) ∈
      polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [hlat, Matrix.smul_vecMul, Matrix.vecMul_vecMul]
  have hmul : (γ : Matrix (Fin 2) (Fin 2) F) * (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) = 1 := by
    rw [← Matrix.coe_units_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [hmul, Matrix.vecMul_one, show (Ideal.absNorm 𝔞 : F) • w = (Ideal.absNorm 𝔞 : 𝓞 F) • w from
    funext fun i ↦ by simp [Algebra.smul_def]]
  exact Submodule.smul_mem_smul (Ideal.absNorm_mem 𝔞) hw

theorem rmMoebiusMap_mem_rmLattice_iff_forall_rmIntAction_cross
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥)
    (hlat : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔞 • polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F))
    (τ : HilbertHalfSpace F) (z : RMComplexSpace F) :
    rmMoebiusMap 1 γ τ z ∈ rmLattice P₂ (γ • τ) ↔
      ∀ a ∈ 𝔞, rmIntAction a z ∈ rmLattice P₁ τ := by
  have hγ_inv : γ⁻¹ ∈ GL2Plus F := (GL2Plus F).inv_mem hγ
  constructor
  · rintro ⟨w, hw, hzw⟩ a ha
    have hz_eq : z = rmPeriodMap τ (w ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) := by
      have h1 := congrArg (rmMoebiusMap 1 γ⁻¹ (γ • τ)) hzw
      have hR : rmMoebiusMap 1 γ⁻¹ (γ • τ) (rmMoebiusMap 1 γ τ z) = z := by
        ext p; rw [rmMoebiusMap_inv_comp 1 1 hγ]; simp
      have hL := rmMoebiusMap_rmPeriodMap 1 hγ_inv (γ • τ) w; rw [inv_smul_smul, one_smul] at hL
      have hinv : ((γ⁻¹ : GL (Fin 2) F)⁻¹ : Matrix (Fin 2) (Fin 2) F) =
          (γ : Matrix (Fin 2) (Fin 2) F) := by rw [← Matrix.coe_units_inv, inv_inv]
      rw [hinv] at hL; exact hR.symm.trans (h1.symm.trans hL)
    rw [hz_eq, rmIntAction_rmPeriodMap]
    refine ⟨fun i ↦ (a : F) * (w ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) i, ?_, rfl⟩
    change (a : F) • (w ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) ∈
      polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F)
    rw [hlat, Matrix.smul_vecMul, Matrix.vecMul_vecMul]
    have hmul : (γ : Matrix (Fin 2) (Fin 2) F) * (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) = 1 := by
      rw [← Matrix.coe_units_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hmul, Matrix.vecMul_one, show (a : F) • w = a • w from funext fun _ ↦ by simp [Algebra.smul_def]]
    exact Submodule.smul_mem_smul ha hw
  · intro hz
    obtain ⟨a₀, ha₀, ha₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔞
    obtain ⟨u, _, hu_eq⟩ := hz a₀ ha₀
    let v : Fin 2 → F := ((a₀ : F)⁻¹) • u
    have ha₀F : (a₀ : F) ≠ 0 := by exact_mod_cast ha₀0
    have hz_eq : z = rmPeriodMap τ v := by
      refine rmIntAction_injective_of_ne_zero ha₀0 ?_
      rw [← hu_eq, rmIntAction_rmPeriodMap]; congr 1; ext i; simp [v, mul_inv_cancel_left₀ ha₀F]
    rw [hz_eq, rmMoebiusMap_rmPeriodMap 1 hγ, one_smul]
    refine ⟨v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F), ?_, rfl⟩
    refine mem_polarizationLattice_of_forall_smul_mem_ideal_smul h𝔞 fun a ha ↦ ?_
    obtain ⟨u', hu', hu'_eq⟩ := hz a ha; rw [hz_eq, rmIntAction_rmPeriodMap] at hu'_eq
    have hav : a • v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [← show (fun i ↦ (a : F) * v i) = a • v from funext fun _ ↦ by simp [Algebra.smul_def],
        ← rmPeriodMap_injective τ hu'_eq]
      exact hu'
    have h2 := (hlat (a • v)).mp hav
    rwa [show (a • v) ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) =
      a • (v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F)) from Matrix.smul_vecMul (a : F) v _] at h2

theorem exists_nat_rmAutomorphyForm_moebius_cross
    {e₁ e₂ : F} (he₁ : NumberField.IsTotallyPositive e₁) (he₂ : NumberField.IsTotallyPositive e₂)
    {N₁ N₂ : ℕ} (hN₁ : N₁ ≠ 0) (hN₂ : N₂ ≠ 0) {s : ℕ} (hs : s ≠ 0)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (τ : HilbertHalfSpace F) :
    ∃ (q : ℕ) (a : 𝓞 F), q ≠ 0 ∧ NumberField.IsTotallyPositive (a : F) ∧
      ∀ u v : RMComplexSpace F,
        (q : ℝ) * (rmAutomorphyForm e₂ N₂ (γ • τ)).riemannForm
            (rmMoebiusMap (s : F) γ τ u) (rmMoebiusMap (s : F) γ τ v) =
          (rmAutomorphyForm e₁ N₁ τ).riemannForm (rmIntAction a u) v := by
  let lam : F := ((N₂ : F) * e₂ * (s : F) ^ 2) / ((N₁ : F) * e₁ * (γ.det : F))
  have hlam_pos : NumberField.IsTotallyPositive lam := by
    rw [NumberField.isTotallyPositive_iff]; intro w hw
    have h1 := NumberField.isTotallyPositive_iff.mp he₁ w hw
    have h2 := NumberField.isTotallyPositive_iff.mp he₂ w hw
    have hd := NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ) w hw
    have hN1' : (0 : ℝ) < N₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN₁)
    have hN2' : (0 : ℝ) < N₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN₂)
    have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    change 0 < realEmb w lam; simp only [lam, map_div₀, map_mul, map_pow, map_natCast]
    exact div_pos (mul_pos (mul_pos hN2' h2) (pow_pos hs' 2)) (mul_pos (mul_pos hN1' h1) hd)
  obtain ⟨q, hq0, hq_mem⟩ := natMul_mem_fractional (one_ne_zero (α := FractionalIdeal (𝓞 F)⁰ F)) lam
  obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hq_mem
  have ha_pos : NumberField.IsTotallyPositive (a : F) := by
    rw [NumberField.isTotallyPositive_iff]; intro w hw
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
    have hl := NumberField.isTotallyPositive_iff.mp hlam_pos w hw
    change 0 < realEmb w (algebraMap (𝓞 F) F a); rw [ha, map_mul, map_natCast]; exact mul_pos hq_pos hl
  refine ⟨q, a, hq0, ha_pos, fun u v ↦ ?_⟩
  have hform (x y : RMComplexSpace F) :
      ((q : ℝ) : ℂ) * rmAutomorphyForm e₂ N₂ (γ • τ)
          (rmMoebiusMap (s : F) γ τ x) (rmMoebiusMap (s : F) γ τ y) =
        rmAutomorphyForm e₁ N₁ τ (rmIntAction a x) y := by
    simp only [rmAutomorphyForm_apply, rmMoebiusMap, rmIntAction, ContinuousLinearMap.pi_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hdet_pos : 0 < ((toGLReal w γ).det : ℝ) := toGLReal_det_pos hγ w
    have hdet_eq : ((toGLReal w γ).det : ℝ) = realEmb w (γ.det : F) := by
      change ((realEmb w).mapMatrix (γ : Matrix (Fin 2) (Fin 2) F)).det =
        realEmb w (γ : Matrix (Fin 2) (Fin 2) F).det
      rw [RingHom.map_det]
    have him : ((γ • τ) w).im =
        realEmb w (γ.det : F) * (τ w).im /
          Complex.normSq (UpperHalfPlane.denom (toGLReal w γ) (τ w)) := by
      rw [smul_apply, UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hdet_pos, hdet_eq]
    have hden_ne := UpperHalfPlane.denom_ne_zero (toGLReal w γ) (τ w)
    have hden_conj_ne : starRingEnd ℂ (UpperHalfPlane.denom (toGLReal w γ) (τ w)) ≠ 0 :=
      (map_ne_zero (starRingEnd ℂ)).mpr hden_ne
    have hns_ne : (Complex.normSq (UpperHalfPlane.denom (toGLReal w γ) (τ w)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hden_ne).ne'
    have hns_eq : starRingEnd ℂ (UpperHalfPlane.denom (toGLReal w γ) (τ w)) *
        UpperHalfPlane.denom (toGLReal w γ) (τ w) =
        (Complex.normSq (UpperHalfPlane.denom (toGLReal w γ) (τ w)) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    have htau_ne : ((τ w).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (τ w).im_pos.ne'
    have he1_ne : (realEmb w e₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (NumberField.isTotallyPositive_iff.mp he₁ w (IsTotallyReal.isReal w)).ne'
    have hdet_ne : (realEmb w (γ.det : F) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hdet_eq ▸ hdet_pos).ne'
    have hN1_ne : (N₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁
    have ha_w : (realEmb w (a : F) : ℂ) =
        (q : ℂ) * (((N₂ : ℂ) * (realEmb w e₂ : ℂ) * (s : ℂ) ^ 2) /
          ((N₁ : ℂ) * (realEmb w e₁ : ℂ) * (realEmb w (γ.det : F) : ℂ))) := by
      have h1 := congrArg (realEmb w) ha
      simp only [lam, map_mul, map_div₀, map_pow, map_natCast] at h1; exact_mod_cast h1
    rw [him, map_mul, map_div₀, map_mul, Complex.conj_ofReal, map_natCast, Complex.conj_ofReal, ha_w]
    push_cast; field_simp [hden_ne, hden_conj_ne, htau_ne, he1_ne, hdet_ne, hN1_ne, hns_ne]
    rw [← hns_eq]; ring
  rw [New.riemannForm_def, New.riemannForm_def, ← mul_div_assoc, ← Complex.im_ofReal_mul, mul_sub,
    hform u v, hform v u, rmAutomorphyForm_rmIntAction_adj e₁ N₁ τ a v u]

theorem exists_rm_moebius_ideal_isogeny_cross
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0₁ p0₂ : ℕ} {e₁ e₂ : F}
    {he₁ : IsOddPolChoice P₁ p0₁ e₁} {he₂ : IsOddPolChoice P₂ p0₂ e₂}
    {n₁ r₁ n₂ r₂ : ℕ} {hn₁ : Odd n₁} {hr₁ : Odd r₁} {hr3₁ : 3 ≤ r₁} (hpad₁ : RMHasPadding F r₁ 1)
    {hn₂ : Odd n₂} {hr₂ : Odd r₂} {hr3₂ : 3 ≤ r₂} (hpad₂ : RMHasPadding F r₂ 1) {i₁ i₂ : ℕ}
    [Fintype (RMLevelIndex P₁ e₁ (r₁ * r₁ * n₁))] [Finite (RMLevelIndex P₁ e₁ (r₁ ^ i₁ * (r₁ * r₁ * n₁)))]
    [Fintype (RMLevelIndex P₂ e₂ (r₂ * r₂ * n₂))] [Finite (RMLevelIndex P₂ e₂ (r₂ ^ i₂ * (r₂ * r₂ * n₂)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    (hT₁ : IsUnit (Nat.card (RMLevelIndex P₁ e₁ (r₁ * r₁ * n₁)) : O))
    (hT₂ : IsUnit (Nat.card (RMLevelIndex P₂ e₂ (r₂ * r₂ * n₂)) : O))
    {C₁ : RMLevelClosure P₁ he₁ hn₁ hr₁ (by omega) i₁ ιO} {C₂ : RMLevelClosure P₂ he₂ hn₂ hr₂ (by omega) i₂ ιO}
    (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr₁ (by omega) i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr₂ (by omega) i₂ ιO C₂)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥)
    (hlat : ∀ v : Fin 2 → F, v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) ↔
      v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ 𝔞 • polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F))
    (τ : HilbertHalfSpace F) :
    ∃ (φ : X₁.fiber (X₁.ηU τ) ⟶ X₂.fiber (X₂.ηU (γ • τ)))
      (φ_dual : X₂.fiber (X₂.ηU (γ • τ)) ⟶ X₁.fiber (X₁.ηU τ)),
      Ideal.absNorm 𝔞 ≠ 0 ∧ IsAdditive φ ∧ IsAdditive φ_dual ∧
      (∀ d : 𝓞 F, (d • 𝟙 (X₁.fiber (X₁.ηU τ))) ≫ φ = φ ≫ (d • 𝟙 (X₂.fiber (X₂.ηU (γ • τ))))) ∧
      (∀ d : 𝓞 F, (d • 𝟙 (X₂.fiber (X₂.ηU (γ • τ)))) ≫ φ_dual = φ_dual ≫ (d • 𝟙 (X₁.fiber (X₁.ηU τ)))) ∧
      (∀ z : RMComplexSpace F, (X₁.u τ).expMap z ≫ φ = (X₂.u (γ • τ)).expMap (rmMoebiusMap 1 γ τ z)) ∧
      (∀ z : RMComplexSpace F, (X₂.u (γ • τ)).expMap z ≫ φ_dual =
        (X₁.u τ).expMap (rmMoebiusMap (Ideal.absNorm 𝔞 : F) γ⁻¹ (γ • τ) z)) ∧
      φ ≫ φ_dual = Ideal.absNorm 𝔞 • 𝟙 (X₁.fiber (X₁.ηU τ)) ∧
      φ_dual ≫ φ = Ideal.absNorm 𝔞 • 𝟙 (X₂.fiber (X₂.ηU (γ • τ))) ∧
      (∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X₁.fiber (X₁.ηU τ), x ≫ φ = 0 ↔ ∀ a ∈ 𝔞, a • x = 0) := by
  have hM0 : Ideal.absNorm 𝔞 ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp h𝔞
  have hN1_0 : r₁ * r₁ * n₁ ≠ 0 := mul_ne_zero (mul_ne_zero hr₁.pos.ne' hr₁.pos.ne') hn₁.pos.ne'
  have hN2_0 : r₂ * r₂ * n₂ ≠ 0 := mul_ne_zero (mul_ne_zero hr₂.pos.ne' hr₂.pos.ne') hn₂.pos.ne'
  have hγ_inv : γ⁻¹ ∈ GL2Plus F := (GL2Plus F).inv_mem hγ
  have hF1_lat : ∀ l ∈ rmLattice P₁ τ, rmMoebiusMap 1 γ τ l ∈ rmLattice P₂ (γ • τ) := by
    rintro _ ⟨v, hv, rfl⟩; rw [rmMoebiusMap_rmPeriodMap 1 hγ, one_smul]
    exact ⟨_, show _ ∈ polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F) from
      Submodule.smul_le_right ((hlat v).mp hv), rfl⟩
  have hF2_lat : ∀ l ∈ rmLattice P₂ (γ • τ),
      rmMoebiusMap (Ideal.absNorm 𝔞 : F) γ⁻¹ (γ • τ) l ∈ rmLattice P₁ τ := by
    rintro _ ⟨w, hw, rfl⟩
    have h := rmMoebiusMap_rmPeriodMap (Ideal.absNorm 𝔞 : F) hγ_inv (γ • τ) w; rw [inv_smul_smul] at h
    have hinv : ((γ⁻¹ : GL (Fin 2) F)⁻¹ : Matrix (Fin 2) (Fin 2) F) = (γ : Matrix (Fin 2) (Fin 2) F) := by
      rw [← Matrix.coe_units_inv, inv_inv]
    rw [h, hinv]; exact ⟨_, absNorm_smul_vecMul_mem_polarizationLattice_cross hlat hw, rfl⟩
  obtain ⟨q₁, a₁, hq₁, ha₁_pos, hriem₁⟩ :=
    exists_nat_rmAutomorphyForm_moebius_cross he₁.2.1 he₂.2.1 hN1_0 hN2_0 one_ne_zero hγ τ
  obtain ⟨q₂, a₂, hq₂, ha₂_pos, hriem₂⟩ :=
    exists_nat_rmAutomorphyForm_moebius_cross he₂.2.1 he₁.2.1 hN2_0 hN1_0 hM0 hγ_inv (γ • τ)
  obtain ⟨φ, hφ_add, hφ_lin, hφ_exp, -⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := hr3₁) hpad₁ hT₁ X₁ X₂ τ (γ • τ)
      (rmMoebiusMap 1 γ τ) hF1_lat (rmMoebiusMap_smul _ _ _) hq₁ ha₁_pos (by simpa using hriem₁)
  obtain ⟨φ_dual, hφd_add, hφd_lin, hφd_exp, -⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := hr3₂) hpad₂ hT₂ X₂ X₁ (γ • τ) τ
      (rmMoebiusMap (Ideal.absNorm 𝔞 : F) γ⁻¹ (γ • τ)) hF2_lat (rmMoebiusMap_smul _ _ _)
      hq₂ ha₂_pos (by simpa [inv_smul_smul] using hriem₂)
  have hcomp1 (z : RMComplexSpace F) :
      rmMoebiusMap (Ideal.absNorm 𝔞 : F) γ⁻¹ (γ • τ) (rmMoebiusMap 1 γ τ z) = Ideal.absNorm 𝔞 • z := by
    ext w; rw [rmMoebiusMap_inv_comp _ _ hγ, one_mul, map_natCast, Complex.ofReal_natCast, Pi.smul_apply, nsmul_eq_mul]
  have hcomp2 (z : RMComplexSpace F) :
      rmMoebiusMap 1 γ τ (rmMoebiusMap (Ideal.absNorm 𝔞 : F) γ⁻¹ (γ • τ) z) = Ideal.absNorm 𝔞 • z := by
    ext w; rw [rmMoebiusMap_comp_inv _ _ hγ, one_mul, map_natCast, Complex.ofReal_natCast, Pi.smul_apply, nsmul_eq_mul]
  have hunit {Y : Over (Spec (.of ℂ))} (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y) :
      toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x := by apply OverMorphism.ext; simp [ValuativeArc.genericPt]
  have h12 : φ ≫ φ_dual = Ideal.absNorm 𝔞 • 𝟙 (X₁.fiber (X₁.ηU τ)) := by
    refine (isSeparatingFamily_atGeneric_of_surjective (X₁.u τ).surjective).hom_ext fun z ↦ ?_
    simp_rw [hunit]; rw [← Category.assoc, hφ_exp, hφd_exp, hcomp1, map_nsmul, comp_nsmul, Category.comp_id]
  have h21 : φ_dual ≫ φ = Ideal.absNorm 𝔞 • 𝟙 (X₂.fiber (X₂.ηU (γ • τ))) := by
    refine (isSeparatingFamily_atGeneric_of_surjective (X₂.u (γ • τ)).surjective).hom_ext fun z ↦ ?_
    simp_rw [hunit]; rw [← Category.assoc, hφd_exp, hφ_exp, hcomp2, map_nsmul, comp_nsmul, Category.comp_id]
  refine ⟨φ, φ_dual, hM0, hφ_add, hφd_add, hφ_lin, hφd_lin, hφ_exp, hφd_exp, h12, h21, fun x ↦ ?_⟩
  obtain ⟨z, rfl⟩ := (X₁.u τ).surjective x
  rw [hφ_exp z, ← (X₂.u (γ • τ)).eq_zero_iff, X₂.u_lattice (γ • τ),
    rmMoebiusMap_mem_rmLattice_iff_forall_rmIntAction_cross hγ h𝔞 hlat τ z]
  exact forall₂_congr fun a _ ↦ by rw [← X₁.u_smul τ a z, ← (X₁.u τ).eq_zero_iff, X₁.u_lattice τ]

/-- Two-family complex ideal-quotient isomorphism: for any `𝔞`-quotient `Q₀` of `rmAbelianScheme X₁`,
`Q₀.quotient.baseChange (X₁.ηU τ) ≅ (rmAbelianScheme X₂).baseChange (X₂.ηU (γ • τ))`. -/
theorem exists_complex_idealQuotient_iso_cross
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0₁ p0₂ : ℕ} {e₁ e₂ : F}
    {he₁ : IsOddPolChoice P₁ p0₁ e₁} {he₂ : IsOddPolChoice P₂ p0₂ e₂}
    {n₁ r₁ n₂ r₂ : ℕ} {hn₁ : Odd n₁} {hr₁ : Odd r₁} {hr3₁ : 3 ≤ r₁} (hpad₁ : RMHasPadding F r₁ 1)
    {hn₂ : Odd n₂} {hr₂ : Odd r₂} {hr3₂ : 3 ≤ r₂} (hpad₂ : RMHasPadding F r₂ 1) {i₁ i₂ : ℕ}
    [Fintype (RMLevelIndex P₁ e₁ (r₁ * r₁ * n₁))] [Finite (RMLevelIndex P₁ e₁ (r₁ ^ i₁ * (r₁ * r₁ * n₁)))]
    [Fintype (RMLevelIndex P₂ e₂ (r₂ * r₂ * n₂))] [Finite (RMLevelIndex P₂ e₂ (r₂ ^ i₂ * (r₂ * r₂ * n₂)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    (hT₁ : IsUnit (Nat.card (RMLevelIndex P₁ e₁ (r₁ * r₁ * n₁)) : O))
    (hT₂ : IsUnit (Nat.card (RMLevelIndex P₂ e₂ (r₂ * r₂ * n₂)) : O))
    {C₁ : RMLevelClosure P₁ he₁ hn₁ hr₁ (by omega) i₁ ιO} {C₂ : RMLevelClosure P₂ he₂ hn₂ hr₂ (by omega) i₂ ιO}
    (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr₁ (by omega) i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr₂ (by omega) i₂ ιO C₂)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥)
    (hlat : ∀ v : Fin 2 → F, v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) ↔
      v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ 𝔞 • polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F))
    {g : ℕ} {hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(X₁.U_ab.toScheme, ⊤))}
    (Q₀ : QuotientAbelianData g (idealTorsion (rmAbelianScheme X₁) (rmActionOfConcreteFamily X₁) 𝔞 h𝔞 hN)
      (rmAbelianScheme X₁) (idealTorsionι (rmAbelianScheme X₁) (rmActionOfConcreteFamily X₁) 𝔞 h𝔞 hN))
    (τ : HilbertHalfSpace F) :
    ∃ (φ : X₁.fiber (X₁.ηU τ) ⟶ X₂.fiber (X₂.ηU (γ • τ)))
      (eQ : Q₀.quotient.baseChange (X₁.ηU τ) ≅ (rmAbelianScheme X₂).baseChange (X₂.ηU (γ • τ))),
      IsAdditive φ ∧
      (∀ d : 𝓞 F, (d • 𝟙 (X₁.fiber (X₁.ηU τ))) ≫ φ = φ ≫ (d • 𝟙 (X₂.fiber (X₂.ηU (γ • τ))))) ∧
      (∀ z : RMComplexSpace F, (X₁.u τ).expMap z ≫ φ = (X₂.u (γ • τ)).expMap (rmMoebiusMap 1 γ τ z)) ∧
      (∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X₁.fiber (X₁.ηU τ), x ≫ φ = 0 ↔ ∀ a ∈ 𝔞, a • x = 0) ∧
      TauCeti.AlgebraicGeometry.AbelianScheme.toOverHom
        (BoundaryFrame.baseChangeMap (X₁.ηU τ) Q₀.π ≫ eQ.hom) = φ := by
  obtain ⟨φ, φd, hM0, hadd, -, hlin, -, hexp, -, hl, hr', hker⟩ :=
    exists_rm_moebius_ideal_isogeny_cross (hr3₁ := hr3₁) (hr3₂ := hr3₂)
      hpad₁ hpad₂ hT₁ hT₂ X₁ X₂ hγ h𝔞 hlat τ
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X₁).toOver.hom := X₁.relDim
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (X₁.fiber (X₁.ηU τ)).hom :=
    smooth_baseChange (rmAbelianScheme X₁) _ _
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X₂).toOver.hom := X₂.relDim
  have : SmoothOfRelativeDimension (Module.finrank ℚ F)
      ((rmAbelianScheme X₂).baseChange (X₂.ηU (γ • τ))).toOver.hom :=
    smooth_baseChange (rmAbelianScheme X₂) _ _
  obtain ⟨eQ, heQ⟩ :=
    @exists_abelianIso_idealQuotient_baseChange_complex F _ _ X₁.U_ab.toScheme g
      (rmAbelianScheme X₁) inferInstance (rmActionOfConcreteFamily X₁) 𝔞 h𝔞 hN Q₀ (X₁.ηU τ)
      (inferInstance : AddObj (X₁.fiber (X₁.ηU τ))) (rmAbelianScheme_baseChange_mul_eq_add X₁ (X₁.ηU τ))
      (inferInstance : ModuleObj (𝓞 F) (X₁.fiber (X₁.ηU τ)))
      (fun a x ↦ rmConcreteFamily_fiber_rmAct_eq_smul X₁ (X₁.ηU τ) a x)
      ((rmAbelianScheme X₂).baseChange (X₂.ηU (γ • τ)))
      (inferInstance : New.IsAbelianScheme (X₂.fiber (X₂.ηU (γ • τ))))
      (rmAbelianScheme_baseChange_mul_eq_add X₂ (X₂.ηU (γ • τ))) φ φd hadd (Ideal.absNorm 𝔞) hM0 hl hr' hker
  exact ⟨φ, eQ, hadd, hlin, hexp, hker, heQ⟩

end CrossIdealQuotient

section CrossFieldBaseChange
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
open TauCeti TauCeti.AlgebraicGeometry Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
attribute [local instance] CategoryTheory.Hom.monoid

/-- Two-family field-base-change complex lift of `φ : X₁.fiber (X₁.ηU τ) ⟶ X₂.fiber (X₂.ηU τ')`. -/
theorem exists_abelianIso_idealQuotient_fieldBaseChange_complex_cross
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0₁ p0₂ : ℕ} {e₁ e₂ : F}
    {he₁ : IsOddPolChoice P₁ p0₁ e₁} {he₂ : IsOddPolChoice P₂ p0₂ e₂}
    {n₁ r₁ n₂ r₂ : ℕ} {hn₁ : Odd n₁} {hr₁ : Odd r₁} {hr1₁ : 1 < r₁}
    {hn₂ : Odd n₂} {hr₂ : Odd r₂} {hr1₂ : 1 < r₂} {i₁ i₂ : ℕ}
    [Finite (RMLevelIndex P₁ e₁ (r₁ ^ i₁ * (r₁ * r₁ * n₁)))]
    [Finite (RMLevelIndex P₂ e₂ (r₂ ^ i₂ * (r₂ * r₂ * n₂)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C₁ : RMLevelClosure P₁ he₁ hn₁ hr₁ hr1₁ i₁ ιO} {C₂ : RMLevelClosure P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO}
    (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr₁ hr1₁ i₁ ιO C₁) (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO C₂)
    {S : Scheme.{0}} (p : S ⟶ X₁.U_ab.toScheme) (η : Spec (.of ℂ) ⟶ S)
    {τ τ' : HilbertHalfSpace F} (hηp : η ≫ p = X₁.ηU τ) {g : ℕ} {𝔞 : Ideal (𝓞 F)} {h𝔞 : 𝔞 ≠ ⊥}
    {hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))}
    (Q : QuotientAbelianData g (idealTorsion ((rmAbelianScheme X₁).baseChange p)
      (rmActionBaseChange (rmActionOfConcreteFamily X₁) p) 𝔞 h𝔞 hN) ((rmAbelianScheme X₁).baseChange p)
      (idealTorsionι ((rmAbelianScheme X₁).baseChange p) (rmActionBaseChange (rmActionOfConcreteFamily X₁) p) 𝔞 h𝔞 hN))
    (φ : X₁.fiber (X₁.ηU τ) ⟶ X₂.fiber (X₂.ηU τ')) (φ_d : X₂.fiber (X₂.ηU τ') ⟶ X₁.fiber (X₁.ηU τ))
    [New.IsAdditive φ] {M : ℕ} (hM : M ≠ 0) (hφ_l : φ ≫ φ_d = M • 𝟙 (X₁.fiber (X₁.ηU τ)))
    (hφ_r : φ_d ≫ φ = M • 𝟙 (X₂.fiber (X₂.ηU τ')))
    (h_ker : ∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X₁.fiber (X₁.ηU τ), x ≫ φ = 0 ↔ ∀ a ∈ 𝔞, a • x = 0) :
    let eA : ((rmAbelianScheme X₁).baseChange p).baseChange η ≅ (rmAbelianScheme X₁).baseChange (X₁.ηU τ) :=
      abelianBaseChangeCompIso (rmAbelianScheme X₁) p η ≪≫ eqToIso (congrArg (rmAbelianScheme X₁).baseChange hηp)
    ∃ e : Q.quotient.baseChange η ≅ (rmAbelianScheme X₂).baseChange (X₂.ηU τ'),
      AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π ≫ e.hom) = AbelianScheme.toOverHom eA.hom ≫ φ := by
  intro eA; let A_ℂ := ((rmAbelianScheme X₁).baseChange p).baseChange η
  let _ : AddGrpObj A_ℂ.toOver := abelianSchemeAddGrpObj A_ℂ
  let _ : IsCommAddMonObj A_ℂ.toOver := abelianSchemeIsCommAddMonObj A_ℂ
  let _ : AddGrpObj (Q.quotient.baseChange η).toOver := abelianSchemeAddGrpObj _
  let _ : IsCommAddMonObj (Q.quotient.baseChange η).toOver := abelianSchemeIsCommAddMonObj _
  let _ : AddObj ((rmAbelianScheme X₁).baseChange (X₁.ηU τ)).toOver := inferInstanceAs (AddObj (X₁.fiber _))
  let _ : AddObj ((rmAbelianScheme X₂).baseChange (X₂.ηU τ')).toOver := inferInstanceAs (AddObj (X₂.fiber _))
  let eA_over : A_ℂ.toOver ≅ X₁.fiber (X₁.ηU τ) := AbelianScheme.toOverFunctor.mapIso eA
  have : New.IsAdditive eA_over.hom := isAdditive_toOverHom_of_mul_eq_add (A := A_ℂ)
    (Q := (rmAbelianScheme X₁).baseChange (X₁.ηU τ)) rfl (rmAbelianScheme_baseChange_mul_eq_add X₁ (X₁.ηU τ)) eA.hom
  have : New.IsAdditive eA_over.inv := isAdditive_toOverHom_of_mul_eq_add
    (A := (rmAbelianScheme X₁).baseChange (X₁.ηU τ)) (Q := A_ℂ) (rmAbelianScheme_baseChange_mul_eq_add X₁ (X₁.ηU τ)) rfl eA.inv
  let φA : A_ℂ.toOver ⟶ X₂.fiber (X₂.ηU τ') := eA_over.hom ≫ φ
  let φdA : X₂.fiber (X₂.ηU τ') ⟶ A_ℂ.toOver := φ_d ≫ eA_over.inv
  have : New.IsAdditive φA := isAdditive_comp eA_over.hom φ
  have heA_rm (a : 𝓞 F) :
      (rmActionBaseChange (rmActionBaseChange (rmActionOfConcreteFamily X₁) p) η).act a ≫ eA.hom =
        eA.hom ≫ (rmActionBaseChange (rmActionOfConcreteFamily X₁) (X₁.ηU τ)).act a := by
    have hcomp : ∀ {q : Spec (.of ℂ) ⟶ X₁.U_ab.toScheme} (hq : η ≫ p = q),
        let eq_iso := abelianBaseChangeCompIso (rmAbelianScheme X₁) p η ≪≫ eqToIso (congrArg (rmAbelianScheme X₁).baseChange hq)
        (rmActionBaseChange (rmActionBaseChange (rmActionOfConcreteFamily X₁) p) η).act a ≫ eq_iso.hom =
          eq_iso.hom ≫ (rmActionBaseChange (rmActionOfConcreteFamily X₁) q).act a := by
      intro q hq; subst hq
      simpa only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id] using
        abelianBaseChangeCompIso_rmAct (rmAbelianScheme X₁) (rmActionOfConcreteFamily X₁) p η a
    exact hcomp hηp
  obtain ⟨ψ, hψ_add, hψ_fac⟩ := exists_iso_of_complex_isogeny_same_kernel (A' := A_ℂ)
    (Q := Q.quotient.baseChange η) rfl (BoundaryFrame.baseChangeMap η Q.π) (BoundaryFrame.baseChangeMap η (quotientDual Q))
    (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞) (toOverHom_baseChangeMap_pi_comp_quotientDual η Q)
    (toOverHom_baseChangeMap_quotientDual_comp_pi η Q) φA φdA hM
    (by dsimp only [φA, φdA]; rw [Category.assoc, ← Category.assoc φ, hφ_l, ← Category.assoc eA_over.hom,
          AddMonObj.comp_nsmul, AddMonObj.nsmul_comp, Category.comp_id, eA_over.hom_inv_id])
    (by dsimp only [φA, φdA]; rw [Category.assoc, ← Category.assoc eA_over.inv, eA_over.inv_hom_id,
          Category.id_comp, hφ_r])
    (fun x ↦ by
      rw [baseChangeMap_quotient_kernel_point_iff η Q x, show x ≫ φA = (x ≫ eA_over.hom) ≫ φ from (Category.assoc ..).symm, h_ker]
      refine forall₂_congr fun a _ ↦ ?_
      have heA_inj : ∀ y : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A_ℂ.toOver, y = 1 ↔ y ≫ eA_over.hom = 0 := fun y ↦ by
        rw [point_one_eq_zero_of_mul_eq_add (A := A_ℂ) rfl]
        refine ⟨fun h ↦ by rw [h]; exact AddMonObj.zero_comp eA_over.hom, fun h ↦ ?_⟩
        have h' := congrArg (· ≫ eA_over.inv) h
        rw [Category.assoc, eA_over.hom_inv_id, Category.comp_id, AddMonObj.zero_comp] at h'; exact h'
      rw [heA_inj]
      have hrm : (x ≫ AbelianScheme.toOverHom
            ((rmActionBaseChange (rmActionBaseChange (rmActionOfConcreteFamily X₁) p) η).act a)) ≫
            eA_over.hom = a • (x ≫ eA_over.hom) := by
        have h1 := congrArg AbelianScheme.toOverHom (heA_rm a)
        rw [AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_comp] at h1; rw [Category.assoc]
        change x ≫ (AbelianScheme.toOverHom
          ((rmActionBaseChange (rmActionBaseChange (rmActionOfConcreteFamily X₁) p) η).act a) ≫
          AbelianScheme.toOverHom eA.hom) = _
        rw [h1, ← Category.assoc]; exact rmConcreteFamily_fiber_rmAct_eq_smul X₁ (X₁.ηU τ) a (x ≫ eA_over.hom)
      rw [hrm])
  let ψ' : (Q.quotient.baseChange η).toOver ≅ ((rmAbelianScheme X₂).baseChange (X₂.ηU τ')).toOver := ψ
  let _ : New.IsAdditive ψ'.hom := hψ_add
  refine ⟨abelianSchemeIsoOfAdditiveIso rfl (rmAbelianScheme_baseChange_mul_eq_add X₂ (X₂.ηU τ')) ψ', ?_⟩
  rw [AbelianScheme.toOverHom_comp]; erw [toOverHom_abelianSchemeIsoOfAdditiveIso_hom]; exact hψ_fac
end CrossFieldBaseChange

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
