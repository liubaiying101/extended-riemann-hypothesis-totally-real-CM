module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionApproxSL2
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionCover
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionIndex
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionLatticeInvariance
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.Setup
import Lib.HilbertModularForms.Silliman.ConstTerm.RMAlgebraicityAux
import Lib.HilbertModularForms.Silliman.ConstTerm.RMFiberIsogeny
import Lib.Shimura.ArcExtension
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All-`p` Fiber Invariance and `μ_𝔫`-Torsion Permutation (`MuTorsionFiberInvariance`)

Defines `gamma0MuTorsAct` and proves `rm_fiber_invariance_of_muTorsGamma`: for all primes `p`
(including `p = 2` with inert `2`), `(M.X c).ηU (γ₀ • τ) = (M.X c).ηU τ` and `rmTorsionComplexPt`
at `τ` matches `rmTorsionComplexPt` at `γ₀ • τ` with `t ↦ muTorsAct (crtRep p 𝔫 a) t`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField NumberField.InfinitePlace Over TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  New New.LineBundle New.ThetaTori New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section FiberInvariance

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Chosen strong-approximation lift `γ₀ ∈ SL₂(F)` realizing the `(𝓞 F / 𝔓)ˣ` action on
`U_1(c)` for all primes `p` (including `p = 2` with inert `2`). -/
def gamma0MuTorsAct {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) :
    {γ₀ : GL (Fin 2) F // ∃ α ε : 𝓞 F,
      γ₀.det = 1 ∧
      (γ₀ : Matrix (Fin 2) (Fin 2) F) 0 0 = algebraMap (𝓞 F) F α ∧
      (γ₀ : Matrix (Fin 2) (Fin 2) F) 1 1 = algebraMap (𝓞 F) F ε ∧
      let L_lev := M.r c ^ M.i c * (M.r c * M.r c * 1)
      let M_odd := L_lev * polDegree (P.t c) (M.e c)
      let hK0 : 2 * M_odd * torsNorm 𝔫 ≠ 0 := by
        have hr0 : M.r c ≠ 0 := (M.hr c).pos.ne'
        have hL0 : L_lev ≠ 0 := mul_ne_zero (pow_ne_zero _ hr0) (by positivity)
        have hpd0 : polDegree (P.t c) (M.e c) ≠ 0 :=
          (odd_polDegree_of_isOddPolChoice (M.he c)).pos.ne'
        exact mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero hL0 hpd0)) (torsNorm_ne_zero 𝔫)
      let hM0 : M_odd ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ (M.hr c).pos.ne') (by simp [(M.hr c).pos.ne']))
          (odd_polDegree_of_isOddPolChoice (M.he c)).pos.ne'
      (γ₀ : Matrix (Fin 2) (Fin 2) F) 0 1 ∈
        (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) * ((natIdeal F hK0).1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      (γ₀ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
        (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * ((natIdeal F hK0).1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      α - 1 ∈ (natIdeal F hM0 * primeToPPartIdeal p 𝔫).1 ∧
      ε - 1 ∈ (natIdeal F hM0 * primeToPPartIdeal p 𝔫).1 ∧
      α - crtRep p 𝔫 a ∈ (pPartIdeal p 𝔫).1} := by
  let L_lev : ℕ := M.r c ^ M.i c * (M.r c * M.r c * 1)
  let M_odd : ℕ := L_lev * polDegree (P.t c) (M.e c)
  have hL0 : L_lev ≠ 0 := mul_ne_zero (pow_ne_zero _ (M.hr c).pos.ne') (by simp [(M.hr c).pos.ne'])
  have hpd0 : polDegree (P.t c) (M.e c) ≠ 0 := (odd_polDegree_of_isOddPolChoice (M.he c)).pos.ne'
  have hM0 : M_odd ≠ 0 := mul_ne_zero hL0 hpd0
  have hK0 : 2 * M_odd * torsNorm 𝔫 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hM0) (torsNorm_ne_zero 𝔫)
  have hM_dvd : M_odd ∣ M.M_glob := by
    have hcard := M.hM_dvd_lev c
    have hsq := card_rmLevelIndex (P.t c) (M.he c) hL0
    have hL_pow : M_odd ∣ (L_lev ^ Module.finrank ℚ F * polDegree (P.t c) (M.e c)) ^ 2 := by
      have h1 : M_odd ∣ L_lev ^ Module.finrank ℚ F * polDegree (P.t c) (M.e c) :=
        mul_dvd_mul_right (dvd_pow_self _ Module.finrank_pos.ne') _
      exact h1.trans (dvd_pow_self _ two_ne_zero)
    exact hL_pow.trans (hsq ▸ hcard)
  have hcop : Nat.Coprime M_odd p :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      fun h ↦ M.hpM (h.trans hM_dvd)).symm
  have hdisj := disjoint_natIdeal_mul_primeToPPart p M_odd hM0 hcop 𝔫
  have hex := exists_gamma0_muTorsAct P c p 𝔫 (natIdeal F hK0)
    (natIdeal F hM0 * primeToPPartIdeal p 𝔫) hdisj a
  exact ⟨hex.choose, hex.choose_spec⟩

/-- All-`p` fiber invariance & `μ_𝔫`-torsion point permutation for `γ₀ = (gamma0MuTorsAct M c a).1`. -/
theorem rm_fiber_invariance_of_muTorsGamma {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰}
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) (τ : HilbertHalfSpace F) :
    let γ₀ := (gamma0MuTorsAct M c a).1
    (M.X c).ηU (γ₀ • τ) = (M.X c).ηU τ ∧
    ∀ t : MuTorsIdx P 𝔫 c,
      rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t) τ =
        rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c (muTorsAct (crtRep p 𝔫 a) t)) (γ₀ • τ) := by
  dsimp only
  set γ₀ := (gamma0MuTorsAct M c a).1
  obtain ⟨α, ε, hdet, h00, h11, h01, h10, hαI, hεI, hαP⟩ := (gamma0MuTorsAct M c a).2
  set L_lev : ℕ := M.r c ^ M.i c * (M.r c * M.r c * 1)
  set M_odd : ℕ := L_lev * polDegree (P.t c) (M.e c)
  have hL0 : L_lev ≠ 0 := mul_ne_zero (pow_ne_zero _ (M.hr c).pos.ne') (by simp [(M.hr c).pos.ne'])
  have hpd0 : polDegree (P.t c) (M.e c) ≠ 0 := (odd_polDegree_of_isOddPolChoice (M.he c)).pos.ne'
  have hM0 : M_odd ≠ 0 := mul_ne_zero hL0 hpd0
  have hK0 : 2 * M_odd * torsNorm 𝔫 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hM0) (torsNorm_ne_zero 𝔫)
  obtain ⟨β_b, hβ_b, hβ_bm⟩ := mem_mul_span_factor (one_dvd (2 * M_odd * torsNorm 𝔫)) hK0 h01
  obtain ⟨δ_b, hδ_b, hδ_bm⟩ := mem_mul_span_factor (one_dvd (2 * M_odd * torsNorm 𝔫)) hK0 h10
  have h01_bnd : (γ₀ : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hβ_b]; simpa using hβ_bm
  have h10_bnd : (γ₀ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    rw [hδ_b]; simpa using hδ_bm
  have h01_2 := mem_mul_span_factor (dvd_mul_of_dvd_left (dvd_mul_right 2 M_odd) (torsNorm 𝔫)) hK0 h01
  have h10_2 := mem_mul_span_factor (dvd_mul_of_dvd_left (dvd_mul_right 2 M_odd) (torsNorm 𝔫)) hK0 h10
  have h01_M := mem_mul_span_factor (dvd_mul_of_dvd_left (dvd_mul_left M_odd 2) (torsNorm 𝔫)) hK0 h01
  have h10_M := mem_mul_span_factor (dvd_mul_of_dvd_left (dvd_mul_left M_odd 2) (torsNorm 𝔫)) hK0 h10
  have h10_T := mem_mul_span_factor (dvd_mul_left (torsNorm 𝔫) (2 * M_odd)) hK0 h10
  have hγ₀ : γ₀ ∈ GL2Plus F := mem_GL2Plus_iff.mpr (by rw [hdet]; exact NumberField.isTotallyPositive_one)
  have hγ₀_inv : γ₀⁻¹ ∈ GL2Plus F := inv_mem hγ₀
  let X := M.X c
  let F_lin := rmMoebiusMap (1 : F) γ₀ τ
  let F_inv := rmMoebiusMap (1 : F) γ₀⁻¹ (γ₀ • τ)
  have hF_lat : ∀ l ∈ rmLattice (P.t c) τ, F_lin l ∈ rmLattice (P.t c) (γ₀ • τ) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [rmMoebiusMap_rmPeriodMap _ hγ₀, one_smul]
    exact ⟨_, vecMul_inv_mem_polarizationLattice_of_bounds P c hdet h00 h11 h01_bnd h10_bnd hu,
      congrArg (rmPeriodMap (γ₀ • τ)) (by dsimp only [γ₀]; simp [Matrix.coe_units_inv])⟩
  have hF_inv_lat : ∀ l ∈ rmLattice (P.t c) (γ₀ • τ), F_inv l ∈ rmLattice (P.t c) τ := by
    rintro _ ⟨u, hu, rfl⟩
    have h1 := rmMoebiusMap_rmPeriodMap (1 : F) hγ₀_inv (γ₀ • τ) u
    rw [inv_smul_smul, one_smul] at h1
    rw [h1]
    obtain ⟨hi00, hi01, hi10, hi11⟩ := inv_fin_two_entries hdet
    exact ⟨_, vecMul_inv_mem_polarizationLattice_of_bounds P c (by rw [map_inv, hdet, inv_one])
      (hi00.trans h11) (hi11.trans h00)
      (hi01 ▸ Submodule.neg_mem _ h01_bnd)
      (hi10 ▸ Submodule.neg_mem _ h10_bnd) hu,
      congrArg (rmPeriodMap τ) (by dsimp only [γ₀]; simp [Matrix.coe_units_inv])⟩
  have hN0 : M.r c * M.r c * 1 ≠ 0 := by simp [(M.hr c).pos.ne']
  have hrm1 : ∀ z : RMComplexSpace F, rmIntAction (1 : 𝓞 F) z = z := fun z ↦ by
    ext w; simp [rmIntAction]
  have hriem_eq : ∀ u v : RMComplexSpace F,
      ((1 : ℕ) : ℝ) * (rmAutomorphyForm (M.e c) (M.r c * M.r c * 1) (γ₀ • τ)).riemannForm
          (F_lin u) (F_lin v) =
        (rmAutomorphyForm (M.e c) (M.r c * M.r c * 1) τ).riemannForm (rmIntAction 1 u) v :=
    fun u v ↦ by
      simp only [New.riemannForm_def, F_lin, rmAutomorphyForm_moebius_of_det_one _ _ hγ₀ hdet τ,
        hrm1, Nat.cast_one, one_mul]
  have hriem_inv : ∀ u v : RMComplexSpace F,
      ((1 : ℕ) : ℝ) * (rmAutomorphyForm (M.e c) (M.r c * M.r c * 1) τ).riemannForm
          (F_inv u) (F_inv v) =
        (rmAutomorphyForm (M.e c) (M.r c * M.r c * 1) (γ₀ • τ)).riemannForm (rmIntAction 1 u) v :=
    fun u v ↦ by
      have h1 := rmAutomorphyForm_moebius_of_det_one (M.e c) (M.r c * M.r c * 1) hγ₀_inv
        (by rw [map_inv, hdet, inv_one]) (γ₀ • τ) u v
      have h2 := rmAutomorphyForm_moebius_of_det_one (M.e c) (M.r c * M.r c * 1) hγ₀_inv
        (by rw [map_inv, hdet, inv_one]) (γ₀ • τ) v u
      rw [inv_smul_smul] at h1 h2
      simp only [New.riemannForm_def, F_inv, h1, h2, hrm1, Nat.cast_one, one_mul]
  have hT := M.isUnit_card_base c
  obtain ⟨φ, hφ_add, -, hφ_exp, -⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := M.hr3 c) (M.hpad c) hT X X τ (γ₀ • τ)
      F_lin hF_lat (rmMoebiusMap_smul _ _ _) (q := 1) Nat.one_ne_zero (a := 1)
      (by simp) hriem_eq
  obtain ⟨φ_inv, -, -, hφi_exp, -⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := M.hr3 c) (M.hpad c) hT X X (γ₀ • τ) τ
      F_inv hF_inv_lat (rmMoebiusMap_smul _ _ _) (q := 1) Nat.one_ne_zero (a := 1)
      (by simp) hriem_inv
  have hvv (w : InfinitePlace F) : (realEmb w (1 : F) : ℂ) * (realEmb w (1 : F) : ℂ) = 1 := by simp
  have hcoc (w : InfinitePlace F) :
      UpperHalfPlane.denom (toGLReal w γ₀⁻¹) ↑((γ₀ • τ) w) *
        UpperHalfPlane.denom (toGLReal w γ₀) (τ w) = 1 := by
    have hσ : UpperHalfPlane.σ (toGLReal w γ₀) = .refl ℝ ℂ := by
      rw [UpperHalfPlane.σ, ite_eq_left (toGLReal_det_pos hγ₀ w)]
    have hc := UpperHalfPlane.denom_cocycle_σ (toGLReal w γ₀⁻¹) (toGLReal w γ₀) (τ w)
    rw [← map_mul, inv_mul_cancel, map_one, UpperHalfPlane.denom_one, hσ,
      ContinuousAlgEquiv.refl_apply] at hc
    exact hc.symm
  have h_inv_comp (z : RMComplexSpace F) : F_inv (F_lin z) = z := by
    ext w
    simp only [F_inv, F_lin, rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [← mul_assoc, div_mul_div_comm, mul_comm (realEmb w _ : ℂ), hvv w, hcoc w, div_one, one_mul]
  have h_comp_inv (z : RMComplexSpace F) : F_lin (F_inv z) = z := by
    ext w
    simp only [F_inv, F_lin, rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [← mul_assoc, div_mul_div_comm, hvv w,
      mul_comm (UpperHalfPlane.denom (toGLReal w γ₀) _), hcoc w, div_one, one_mul]
  have hunit {A : Over (Spec (.of ℂ))} (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A) :
      toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x := by
    apply OverMorphism.ext; simp [ValuativeArc.genericPt]
  have hφ_iso : IsIso φ := ⟨φ_inv,
    (isSeparatingFamily_atGeneric_of_surjective (X.u τ).surjective).hom_ext fun z ↦ by
      simp_rw [hunit]; rw [← Category.assoc, hφ_exp, hφi_exp, h_inv_comp, Category.comp_id],
    (isSeparatingFamily_atGeneric_of_surjective (X.u (γ₀ • τ)).surjective).hom_ext fun z ↦ by
      simp_rw [hunit]; rw [← Category.assoc, hφi_exp, hφ_exp, h_comp_inv, Category.comp_id]⟩
  have h_cls : (X.fiberBundle (X.ηU τ)).picClass =
      (X.fiberBundle (X.ηU (γ₀ • τ))).picClass.pull φ.left := by
    let u₁ := X.u τ; let N₁ := X.fiberBundle (X.ηU τ)
    let N₂ := (X.fiberBundle (X.ηU (γ₀ • τ))).pull φ.left
    have hN₂_emb : N₂.IsProjEmbedding (X.fiber (X.ηU τ)).hom := by
      have hemb := X.embeds.of_isPullback
        (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU (γ₀ • τ))).isPullback
      have h_sq : IsPullback φ.left (X.fiber (X.ηU τ)).hom
          (X.fiber (X.ηU (γ₀ • τ))).hom (𝟙 (Spec (.of ℂ))) :=
        IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact φ.w⟩
      exact hemb.of_isPullback h_sq
    have hPar₁ : N₁.picClass.ParallelogramLaw := fun _ x y ↦ by
      have hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)
      simpa only [N₁, RMConcreteFamily.fiberBundle, hbc.atPoint_picClass_pull, map_add, map_sub,
        map_zero] using X.parallelogram (hbc.pointEquiv x) (hbc.pointEquiv y)
    have hPar₂ : N₂.picClass.ParallelogramLaw := fun T x y ↦ by
      have hpy : (X.fiberBundle (X.ηU (γ₀ • τ))).picClass.ParallelogramLaw := fun _ a b ↦ by
        have hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU (γ₀ • τ))
        simpa only [RMConcreteFamily.fiberBundle, hbc.atPoint_picClass_pull, map_add, map_sub,
          map_zero] using X.parallelogram (hbc.pointEquiv a) (hbc.pointEquiv b)
      have hat (w : T ⟶ X.fiber (X.ηU τ)) : N₂.picClass.atPoint w =
          (X.fiberBundle (X.ηU (γ₀ • τ))).picClass.atPoint (w ≫ φ) := by
        simp only [N₂, Pic.atPoint, ← Pic.pull_picClass, Pic.pull_comp, Over.comp_left]
      have h_add : (x + y) ≫ φ = x ≫ φ + y ≫ φ := add_comp x y φ
      have h_sub : (x - y) ≫ φ = x ≫ φ - y ≫ φ := AddGrpObj.sub_comp x y φ
      have h_zero : (0 : T ⟶ X.fiber (X.ηU τ)) ≫ φ = 0 := AddMonObj.zero_comp φ
      simpa only [hat, h_add, h_sub, h_zero] using hpy (x ≫ φ) (y ≫ φ)
    let B₁ : ThetaTori.LatticeForm u₁.lattice := rmAutomorphyForm (M.e c) (M.r c * M.r c * 1) τ
    have : IsPosRiemann B₁ := rmAutomorphyForm_isPosRiemann (M.he c).2.1 hN0 τ
    have h_th₂ := (X.u_theta (γ₀ • τ)).pull (e' := atGeneric u₁.expMap) (f := φ.left) F_lin
      (fun z ↦ by rw [atGeneric_eq, atGeneric_eq, ← Over.comp_left, hφ_exp])
      (fun l hl ↦ (X.u_lattice (γ₀ • τ)).symm ▸ hF_lat l (X.u_lattice τ ▸ hl))
    let n_tors : ℕ := Nat.card (RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1))
    have hn_tors : n_tors ≠ 0 := by
      have : Nonempty (RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1)) := ⟨0⟩
      exact Nat.card_pos.ne'
    have h_tors_lift : ∀ a ∈ B₁.dualLattice,
        n_tors • a ∈ u₁.lattice ∧ ∃ Φ : Module.End ℂ (N₁.H0 ℂ),
          IsTranslationLift N₁ (u₁.expMap a) Φ := fun a ha ↦ by
      have ha' : a ∈ rmDualLattice (P.t c) (M.e c) (M.r c * M.r c * 1) τ :=
        fun l hl ↦ ha l (by rwa [X.u_lattice τ])
      exact ⟨by rw [X.u_lattice τ]; exact card_rmLevelIndex_nsmul_mem_rmLattice (P.t c) (M.he c) hN0 τ ha',
        rm_fiber_dualLevel_translationLift hT X τ ha'⟩
    rw [← Pic.pull_picClass]
    exact picClass_eq_of_hasThetaCoords_eq_riemannForm_and_char u₁ hN₂_emb hPar₁ hPar₂
      (X.u_theta τ) h_th₂ (LinearMap.ext₂ fun z w ↦ by
        simpa only [riemannForm_pullForm, hrm1, Nat.cast_one, one_mul] using (hriem_eq z w).symm)
      (fun l hl ↦ rmMultiplier_moebius_eq_of_even_offDiag P (M.he c) (M.r c * M.r c * 1)
        hγ₀ hdet h00 h11 h01_2 h10_2 τ (X.u_lattice τ ▸ hl))
      hn_tors h_tors_lift
  have h_fib_sec (τ' : HilbertHalfSpace F) (ω : RMLevelIndex (P.t c) (M.e c) L_lev) :
      X.fiberSections (X.ηU τ') ω = (X.u τ').expMap (rmLevelLift (P.t c) (M.e c) L_lev τ' ω) := by
    apply (isGroupBaseChange_counit (O := 𝓞 F) (X.ηU τ')).pointEquiv.injective
    rw [← X.σ_at ω τ']
    apply OverMorphism.ext
    simpa [IsGroupBaseChange.pointEquiv_apply, RMConcreteFamily.fiberSections] using
      (isGroupBaseChange_counit (O := 𝓞 F) (X.ηU τ')).pullSection_comp (X.σ ω)
  have h_sec (ω : RMLevelIndex (P.t c) (M.e c) L_lev) :
      X.fiberSections (X.ηU τ) ω ≫ φ = X.fiberSections (X.ηU (γ₀ • τ)) ω := by
    rw [h_fib_sec τ ω, h_fib_sec (γ₀ • τ) ω, hφ_exp]
    have hsub := levelLiftVec_sub_mem_polarizationLattice P c (M.he c) hL0 hdet h00 h11
      (Ideal.mul_le_left hαI) (Ideal.mul_le_left hεI) h01_M h10_M ω
    rw [rmLevelLift_eq_rmPeriodMap, rmLevelLift_eq_rmPeriodMap, rmMoebiusMap_rmPeriodMap _ hγ₀,
      one_smul]
    refine sub_eq_zero.mp ?_
    rw [← map_sub, ← (X.u (γ₀ • τ)).eq_zero_iff, X.u_lattice (γ₀ • τ), ← map_sub]
    exact ⟨_, hsub, congrArg (rmPeriodMap (γ₀ • τ))
      (by dsimp only [γ₀]; simp [Matrix.coe_units_inv])⟩
  obtain ⟨hη_eq, hfam_eq⟩ := rm_eq_and_toFamily_of_complex_iso hT X τ (γ₀ • τ) φ h_cls h_sec
  refine ⟨hη_eq.symm, fun t ↦ ?_⟩
  have hα_notp : α - crtRep p 𝔫 a ∈ (primeToPPartIdeal p 𝔫).1 := by
    have h1 : α - 1 ∈ (primeToPPartIdeal p 𝔫).1 := Ideal.mul_le_right hαI
    have h2 : crtRep p 𝔫 a - 1 ∈ (primeToPPartIdeal p 𝔫).1 := crtRep_sub_one_mem_primeToP p 𝔫 a
    have heq : α - crtRep p 𝔫 a = (α - 1) - (crtRep p 𝔫 a - 1) := by ring
    rw [heq]; exact (primeToPPartIdeal p 𝔫).1.sub_mem h1 h2
  have hα_n : α - crtRep p 𝔫 a ∈ 𝔫.1 := mem_ideal_of_mem_primeToP_of_mem_pPart p 𝔫 hα_notp hαP
  have hsub_t := muTorsVec_sub_mem_polarizationLattice P p 𝔫 c a hdet h00 h10_T hα_n t
  have hrep_sub (t₀ : MuTorsIdx P 𝔫 c) :
      torsIdxRep (muTorsToTorsIdx P 𝔫 c t₀) - ![0, muTorsRep t₀] ∈
        polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
    have hq := (Submodule.Quotient.mk_surjective _ (muTorsToTorsIdx P 𝔫 c t₀)).choose_spec
    have hmem_z : ![(0 : F), muTorsRep t₀] ∈ torsSubmod P 𝔫 c := by
      rw [torsSubmod, Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply,
        Submodule.restrictScalars_mem, mem_polarizationLattice]
      refine ⟨by simp, ?_⟩
      have hm := muTorsRep_torsNorm_mem P 𝔫 c t₀
      change _ ∈ muTorsFracIdeal P c at hm
      rw [muTorsFracIdeal] at hm
      simpa using hm
    have hmk : Submodule.Quotient.mk (⟨![0, muTorsRep t₀], hmem_z⟩ : torsSubmod P 𝔫 c) =
        muTorsToTorsIdx P 𝔫 c t₀ := by
      have hm := muTorsRep_mk_sub_mem P 𝔫 c t₀
      have hconv := congrArg (muTorsToTorsIdx P 𝔫 c) hm
      rw [muTorsToTorsIdx, LinearMap.toAddMonoidHom_coe, Submodule.liftQ_apply] at hconv
      exact hconv
    have heq := (Submodule.Quotient.eq
      ((Submodule.restrictScalars ℤ (polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F))).submoduleOf
        (torsSubmod P 𝔫 c))).mp (hq.trans hmk.symm)
    exact heq
  let t' := muTorsAct (crtRep p 𝔫 a) t
  have h_tot_sub :
      (torsIdxRep (muTorsToTorsIdx P 𝔫 c t) ᵥ*
        ((γ₀⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) -
      torsIdxRep (muTorsToTorsIdx P 𝔫 c t') ∈
        polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 := vecMul_inv_mem_polarizationLattice_of_bounds P c hdet h00 h11 h01_bnd h10_bnd
      (hrep_sub t)
    have h2 := hrep_sub t'
    have heq : (torsIdxRep (muTorsToTorsIdx P 𝔫 c t) ᵥ*
          ((γ₀⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) -
        torsIdxRep (muTorsToTorsIdx P 𝔫 c t') =
        ((torsIdxRep (muTorsToTorsIdx P 𝔫 c t) - ![0, muTorsRep t]) ᵥ*
          ((γ₀⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) +
        (![0, muTorsRep t] ᵥ* ((γ₀⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) -
          ![0, muTorsRep t']) -
        (torsIdxRep (muTorsToTorsIdx P 𝔫 c t') - ![0, muTorsRep t']) := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      fin_cases i <;> simp <;> ring
    rw [heq]
    exact Submodule.sub_mem _ (Submodule.add_mem _ h1 hsub_t) h2
  have hexp_pt : ((X.u τ).expMap (rmPeriodMap τ (torsIdxRep (muTorsToTorsIdx P 𝔫 c t)))) ≫ φ =
      (X.u (γ₀ • τ)).expMap (rmPeriodMap (γ₀ • τ) (torsIdxRep (muTorsToTorsIdx P 𝔫 c t'))) := by
    rw [hφ_exp, rmMoebiusMap_rmPeriodMap _ hγ₀, one_smul]
    refine sub_eq_zero.mp ?_
    rw [← map_sub, ← (X.u (γ₀ • τ)).eq_zero_iff, X.u_lattice (γ₀ • τ), ← map_sub]
    exact ⟨_, h_tot_sub, congrArg (rmPeriodMap (γ₀ • τ))
      (by dsimp only [γ₀]; simp [Matrix.coe_units_inv])⟩
  let gbc₁ := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)
  let gbc₂ := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU (γ₀ • τ))
  let w₁ := gbc₁.pointEquiv ((X.u τ).expMap (rmPeriodMap τ (torsIdxRep (muTorsToTorsIdx P 𝔫 c t))))
  let w₂ := gbc₂.pointEquiv ((X.u (γ₀ • τ)).expMap (rmPeriodMap (γ₀ • τ)
    (torsIdxRep (muTorsToTorsIdx P 𝔫 c t'))))
  have hw_left : w₁.left = w₂.left := by
    change ((X.u τ).expMap _).left ≫ (X.toFamily (X.ηU τ)).left =
      ((X.u (γ₀ • τ)).expMap _).left ≫ (X.toFamily (X.ηU (γ₀ • τ))).left
    rw [← hfam_eq, ← Category.assoc, ← Over.comp_left, hexp_pt]
  refine OverMorphism.ext ?_
  change (rmMTorsionLift X (torsNorm_ne_zero 𝔫) w₁ _).left =
    (rmMTorsionLift X (torsNorm_ne_zero 𝔫) w₂ _).left
  let pt₁ := rmMTorsionLift X (torsNorm_ne_zero 𝔫) w₁
    (by rw [← map_nsmul, ← map_nsmul, ← map_nsmul]
        have hl : rmPeriodMap τ (torsNorm 𝔫 • torsIdxRep (muTorsToTorsIdx P 𝔫 c t)) ∈
            (X.u τ).lattice := by
          rw [X.u_lattice τ]
          exact ⟨_, torsIdxRep_mem P 𝔫 c _, by rw [Nat.cast_smul_eq_nsmul]⟩
        rw [((X.u τ).eq_zero_iff _).mp hl, map_zero])
  let pt₂ := rmMTorsionLift X (torsNorm_ne_zero 𝔫) w₂
    (by rw [← map_nsmul, ← map_nsmul, ← map_nsmul]
        have hl : rmPeriodMap (γ₀ • τ) (torsNorm 𝔫 • torsIdxRep (muTorsToTorsIdx P 𝔫 c t')) ∈
            (X.u (γ₀ • τ)).lattice := by
          rw [X.u_lattice (γ₀ • τ)]
          exact ⟨_, torsIdxRep_mem P 𝔫 c _, by rw [Nat.cast_smul_eq_nsmul]⟩
        rw [((X.u (γ₀ • τ)).eq_zero_iff _).mp hl, map_zero])
  let pt₂' : Over.mk (X.ηU τ) ⟶ (rmMTorsion X (torsNorm_ne_zero 𝔫)).toOver :=
    Over.homMk pt₂.left (by rw [hη_eq]; exact pt₂.w)
  have hcomp : pt₁ ≫ rmMTorsionι X (torsNorm_ne_zero 𝔫) =
      pt₂' ≫ rmMTorsionι X (torsNorm_ne_zero 𝔫) := by
    apply OverMorphism.ext
    change (pt₁ ≫ rmMTorsionι X (torsNorm_ne_zero 𝔫)).left =
      pt₂.left ≫ (rmMTorsionι X (torsNorm_ne_zero 𝔫)).left
    rw [rmMTorsionLift_comp]
    have hcomp₂ : (pt₂ ≫ rmMTorsionι X (torsNorm_ne_zero 𝔫)).left = w₂.left :=
      congrArg CommaMorphism.left (rmMTorsionLift_comp X (torsNorm_ne_zero 𝔫) w₂ _)
    exact hw_left.trans hcomp₂.symm
  exact congrArg CommaMorphism.left ((mono_rmMTorsionι X (torsNorm_ne_zero 𝔫)).right_cancellation
    pt₁ pt₂' hcomp)

end FiberInvariance

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
