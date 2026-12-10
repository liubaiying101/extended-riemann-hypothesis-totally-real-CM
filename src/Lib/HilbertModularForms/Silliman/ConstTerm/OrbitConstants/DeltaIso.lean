module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalCover
public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonGlobalSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionLatticeInvariance
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.OrbitIsoLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.AdelicCoords
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.AdelicLift
import Lib.HilbertModularForms.Silliman.ConstTerm.RMFiberIsogeny
import Lib.Shimura.ArcExtension
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Ring

/-!
# Multiplier Invariance and `SL₂` Möbius Isomorphism (`Constants/DeltaIso`)

1. `div_nat_mul_mem_integralAdeles_of_mem_completedIdeal`: dividing an element of `completedIdeal (N)`
   by `N` lands in `integralAdeles`.
2. `sigma_rmMultiplier_rmPeriodMap_eq`: `rmMultiplier` on lattice period vectors is `±1` and
   independent of `τ`, hence preserved by every `σ : ℂ ≃+* ℂ` and change of `τ`.
3. `exists_delta_moebius_iso`: constructs the additive isomorphism `φ_δ : A(δ • τ) ≅ A(τ)` for
   `δ ∈ SL₂(F)` whose `componentRep`-conjugate is adelically integral.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory Complex IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing Limits MonoidalCategory NumberField NumberField.InfinitePlace
  Over TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  New New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section DeltaIso

variable {F : Type} [Field F] [NumberField F]

/-- Dividing an element of `completedIdeal (N)` by `N` lands in `integralAdeles`. -/
lemma div_nat_mul_mem_integralAdeles_of_mem_completedIdeal {N : ℕ} (hN : N ≠ 0)
    {x : integralAdeles (𝓞 F) F} (hx : x ∈ completedIdeal F (natIdeal F hN).1) :
    algebraMap F 𝔸ᶠ[𝓞 F, F] ((N : F)⁻¹) * (x : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by
  let tN : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F (Units.mk0 (N : F) (Nat.cast_ne_zero.mpr hN))
  have hmem := (coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal (natIdeal_ne_bot hN) x).mpr hx
  rw [mem_finiteAdelicIdeal_iff tN (toFractionalIdeal_natUnit hN)] at hmem
  have htN_inv : (((tN⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) = algebraMap F 𝔸ᶠ[𝓞 F, F] ((N : F)⁻¹) := by
    simp [tN, ← map_inv, unitEmbedding_apply]
  rwa [htN_inv] at hmem

variable [NumberField.IsTotallyReal F]

/-- `rmMultiplier` on a lattice period vector takes values `±1` independently of `τ`, so it is
preserved by every `σ : ℂ ≃+* ℂ` and arbitrary change of `τ`. -/
theorem sigma_rmMultiplier_rmPeriodMap_eq
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) (n : ℕ)
    (σ : ℂ ≃+* ℂ) (τ₁ τ₂ : HilbertHalfSpace F) {v : Fin 2 → F}
    (hv : v ∈ polarizationLattice (P : FractionalIdeal (𝓞 F)⁰ F)) :
    σ (rmMultiplier e n τ₁ (rmPeriodMap τ₁ v)) = rmMultiplier e n τ₂ (rmPeriodMap τ₂ v) := by
  have hX (τ : HilbertHalfSpace F) (w : InfinitePlace F) :
      rmCoordX τ w (rmPeriodMap τ v) = realEmb w (v 0) := by
    simp only [rmCoordX, rmPeriodMap, LinearMap.coe_mk, AddHom.coe_mk, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_div_cancel_right₀ _ (τ w).im_pos.ne'
  have hY (τ : HilbertHalfSpace F) (w : InfinitePlace F) :
      rmCoordY τ w (rmPeriodMap τ v) = realEmb w (v 1) := by
    rw [rmCoordY, hX τ w]
    simp only [rmPeriodMap, LinearMap.coe_mk, AddHom.coe_mk, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact add_sub_cancel_left _ _
  obtain ⟨hv0, hv1⟩ := mem_polarizationLattice.mp hv
  have hey : e * v 0 * v 1 ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hxy := FractionalIdeal.mul_mem_mul (FractionalIdeal.mul_mem_mul he.1 hv0) hv1
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ P.ne_zero, one_mul] at hxy
    exact hxy
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hey 1
    (FractionalIdeal.one_mem_one _)
  have htr : ∑ w : InfinitePlace F, realEmb w (e * v 0 * v 1) = (k : ℝ) := by
    rw [sum_realEmb_eq_trace, show e * v 0 * v 1 = (e * v 0 * v 1) * 1 from (mul_one _).symm,
      ← Algebra.traceForm_apply, ← hk]; simp
  have heval (τ : HilbertHalfSpace F) :
      rmMultiplier e n τ (rmPeriodMap τ v) = (-1 : ℂ) ^ ((n : ℤ) * k) := by
    rw [rmMultiplier]
    have hsum : (∑ w : InfinitePlace F,
        (((n : ℝ) * realEmb w e * rmCoordX τ w (rmPeriodMap τ v) *
          rmCoordY τ w (rmPeriodMap τ v) : ℝ) : ℂ)) = (((n : ℤ) * k : ℤ) : ℂ) := by
      rw [← Complex.ofReal_sum]
      have hR : ∑ w : InfinitePlace F,
          (n : ℝ) * realEmb w e * rmCoordX τ w (rmPeriodMap τ v) *
            rmCoordY τ w (rmPeriodMap τ v) = (n : ℝ) * (k : ℝ) := by
        rw [← htr, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [hX, hY, map_mul, map_mul]; ring
      rw [hR]; push_cast; ring
    rw [hsum, mul_comm (Real.pi * Complex.I), Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
  rw [heval τ₁, heval τ₂, map_zpow₀, map_neg, map_one]

variable {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Additive isomorphism `φ_δ : A(δ • τ) ≅ A(τ)` induced by `rmMoebiusMap 1 δ⁻¹ (δ • τ)` when
`δ ∈ SL₂(F)` has adelically integral `componentRep`-conjugate. -/
theorem exists_delta_moebius_iso (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) {δ : GL (Fin 2) F} (hδ_det : δ.det = 1) (τ : HilbertHalfSpace F)
    (hH_int : ∀ i j : Fin 2,
      (((componentRep P c)⁻¹ * diagEmb δ * componentRep P c : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F) :
    ∃ φ_δ : (M.X c).fiber ((M.X c).ηU (δ • τ)) ≅ (M.X c).fiber ((M.X c).ηU τ),
      IsAdditive φ_δ.hom ∧
      (∀ l ∈ rmLattice (P.t c) (δ • τ),
        rmMoebiusMap (1 : F) δ⁻¹ (δ • τ) l ∈ rmLattice (P.t c) τ) ∧
      (∀ z : RMComplexSpace F,
        ((M.X c).u (δ • τ)).expMap z ≫ φ_δ.hom =
          ((M.X c).u τ).expMap (rmMoebiusMap (1 : F) δ⁻¹ (δ • τ) z)) := by
  let X := M.X c
  have hδ_plus : δ ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, hδ_det, Units.val_one]; exact NumberField.isTotallyPositive_one
  have hδ_inv_plus : δ⁻¹ ∈ GL2Plus F := (GL2Plus F).inv_mem hδ_plus
  let H : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (componentRep P c)⁻¹ * diagEmb δ * componentRep P c
  have hH_det : H.det = 1 := by
    simp [H, diagEmb, Matrix.GeneralLinearGroup.map_det, hδ_det]
  have hH_inv_int (i j : Fin 2) :
      ((H⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈
        integralAdeles (𝓞 F) F := by
    have hadj : ((H⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
        ((H : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).adjugate := by
      rw [Matrix.coe_units_inv, Matrix.inv_def, ← Matrix.GeneralLinearGroup.val_det_apply, hH_det]
      simp
    rw [hadj]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · exact hH_int 1 1
    · exact neg_mem (hH_int 0 1)
    · exact neg_mem (hH_int 1 0)
    · exact hH_int 0 0
  have hdecomp_inv : diagEmb δ⁻¹ * componentRep P c = componentRep P c * H⁻¹ * (scalarGL 1)⁻¹ := by
    simp [H, scalarGL, mul_assoc]
  have hdecomp_fwd : diagEmb δ * componentRep P c = componentRep P c * H * (scalarGL 1)⁻¹ := by
    simp [H, scalarGL, mul_assoc]
  let F_inv := rmMoebiusMap (1 : F) δ⁻¹ (δ • τ)
  let F_fwd := rmMoebiusMap (1 : F) δ τ
  have hF_inv_lat : ∀ l ∈ rmLattice (P.t c) (δ • τ), F_inv l ∈ rmLattice (P.t c) τ := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' : v ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) := hv
    have h1 := rmMoebiusMap_rmPeriodMap (1 : F) hδ_inv_plus (δ • τ) v
    rw [inv_smul_smul, one_smul] at h1
    refine ⟨v ᵥ* ((δ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F), ?_, by
      rw [h1, ← Matrix.coe_units_inv, inv_inv]⟩
    change _ ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F)
    rw [mem_polarizationLattice_iff_toAdel] at hv' ⊢
    have had := toAdel_moebius_eq P c c hdecomp_inv Nat.one_ne_zero v
    simp only [Nat.cast_one, one_smul, inv_inv, map_one, Units.mk0_one, one_mul, mul_one,
      mul_inv_cancel, Units.val_one] at had
    rw [had]
    intro i; simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    exact add_mem (mul_mem (hv' 0) (hH_int 0 i)) (mul_mem (hv' 1) (hH_int 1 i))
  have hF_fwd_lat : ∀ l ∈ rmLattice (P.t c) τ, F_fwd l ∈ rmLattice (P.t c) (δ • τ) := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' : v ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) := hv
    have h1 := rmMoebiusMap_rmPeriodMap (1 : F) hδ_plus τ v
    rw [one_smul] at h1
    refine ⟨v ᵥ* ((δ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F), ?_, by
      rw [h1, Matrix.coe_units_inv]⟩
    change _ ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F)
    rw [mem_polarizationLattice_iff_toAdel] at hv' ⊢
    have had := toAdel_moebius_eq P c c hdecomp_fwd Nat.one_ne_zero v
    simp only [Nat.cast_one, one_smul, map_one, Units.mk0_one, one_mul, mul_one,
      mul_inv_cancel, Units.val_one] at had
    rw [had]
    intro i; simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    exact add_mem (mul_mem (hv' 0) (hH_inv_int 0 i)) (mul_mem (hv' 1) (hH_inv_int 1 i))
  have hrm1 (z : RMComplexSpace F) : rmIntAction (1 : 𝓞 F) z = z := by ext w; simp [rmIntAction]
  have hriem_inv (u v : RMComplexSpace F) :
      ((1 : ℕ) : ℝ) * (rmAutomorphyForm (M.e c) (M.r c * M.r c * 1) τ).riemannForm
          (F_inv u) (F_inv v) =
        (rmAutomorphyForm (M.e c) (M.r c * M.r c * 1) (δ • τ)).riemannForm (rmIntAction 1 u) v := by
    have h1 := rmAutomorphyForm_moebius_of_det_one (M.e c) (M.r c * M.r c * 1) hδ_inv_plus
      (by rw [map_inv, hδ_det, inv_one]) (δ • τ) u v
    have h2 := rmAutomorphyForm_moebius_of_det_one (M.e c) (M.r c * M.r c * 1) hδ_inv_plus
      (by rw [map_inv, hδ_det, inv_one]) (δ • τ) v u
    rw [inv_smul_smul] at h1 h2
    simp only [New.riemannForm_def, F_inv, h1, h2, hrm1, Nat.cast_one, one_mul]
  have hriem_fwd (u v : RMComplexSpace F) :
      ((1 : ℕ) : ℝ) * (rmAutomorphyForm (M.e c) (M.r c * M.r c * 1) (δ • τ)).riemannForm
          (F_fwd u) (F_fwd v) =
        (rmAutomorphyForm (M.e c) (M.r c * M.r c * 1) τ).riemannForm (rmIntAction 1 u) v := by
    simp only [New.riemannForm_def, F_fwd, rmAutomorphyForm_moebius_of_det_one _ _ hδ_plus hδ_det τ,
      hrm1, Nat.cast_one, one_mul]
  have hT := M.isUnit_card_base c
  obtain ⟨φ_inv, hφi_add, -, hφi_exp, -⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := M.hr3 c) (M.hpad c) hT X X (δ • τ) τ
      F_inv hF_inv_lat (rmMoebiusMap_smul _ _ _) (q := 1) Nat.one_ne_zero (a := 1) (by simp) hriem_inv
  obtain ⟨φ_fwd, -, -, hφf_exp, -⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := M.hr3 c) (M.hpad c) hT X X τ (δ • τ)
      F_fwd hF_fwd_lat (rmMoebiusMap_smul _ _ _) (q := 1) Nat.one_ne_zero (a := 1) (by simp) hriem_fwd
  have hcoc (w : InfinitePlace F) :
      UpperHalfPlane.denom (toGLReal w δ⁻¹) ↑((δ • τ) w) *
        UpperHalfPlane.denom (toGLReal w δ) (τ w) = 1 := by
    have hσ : UpperHalfPlane.σ (toGLReal w δ) = .refl ℝ ℂ := by
      rw [UpperHalfPlane.σ, ite_eq_left (toGLReal_det_pos hδ_plus w)]
    have hc := UpperHalfPlane.denom_cocycle_σ (toGLReal w δ⁻¹) (toGLReal w δ) (τ w)
    rw [← map_mul, inv_mul_cancel, map_one, UpperHalfPlane.denom_one, hσ,
      ContinuousAlgEquiv.refl_apply] at hc
    exact hc.symm
  have h_fi (z : RMComplexSpace F) : F_fwd (F_inv z) = z := by
    ext w
    simp only [F_fwd, F_inv, rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, map_one, Complex.ofReal_one]
    rw [← mul_assoc, div_mul_div_comm, one_mul,
      mul_comm (UpperHalfPlane.denom (toGLReal w δ) _), hcoc w, div_one, one_mul]
  have h_if (z : RMComplexSpace F) : F_inv (F_fwd z) = z := by
    ext w
    simp only [F_fwd, F_inv, rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, map_one, Complex.ofReal_one]
    rw [← mul_assoc, div_mul_div_comm, one_mul, hcoc w, div_one, one_mul]
  have hunit {A : Over (Spec (.of ℂ))} (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A) :
      toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x := by
    apply OverMorphism.ext; simp [ValuativeArc.genericPt]
  have hIso : IsIso φ_inv := ⟨φ_fwd,
    (isSeparatingFamily_atGeneric_of_surjective (X.u (δ • τ)).surjective).hom_ext fun z ↦ by
      simp_rw [hunit]; rw [← Category.assoc, hφi_exp, hφf_exp, h_fi, Category.comp_id],
    (isSeparatingFamily_atGeneric_of_surjective (X.u τ).surjective).hom_ext fun z ↦ by
      simp_rw [hunit]; rw [← Category.assoc, hφf_exp, hφi_exp, h_if, Category.comp_id]⟩
  exact ⟨asIso φ_inv, hφi_add, hF_inv_lat, hφi_exp⟩

end DeltaIso

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
