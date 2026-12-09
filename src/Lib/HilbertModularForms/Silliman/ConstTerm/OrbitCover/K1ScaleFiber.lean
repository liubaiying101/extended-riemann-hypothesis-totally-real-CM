module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionIndex
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ScaleApprox
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ScaleIdele
import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionLatticeInvariance
import Lib.HilbertModularForms.Silliman.ConstTerm.RMAlgebraicityAux
import Lib.HilbertModularForms.Silliman.ConstTerm.RMFiberIsogeny
import Lib.Shimura.ArcExtension
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Per-Factor Fiber Invariance and `μ`-Line Permutation

Proves `rm_fiber_invariance_of_orbitScaleGamma`: for any `M : S7CommonGlobalModels P p m_aux hpm`,
narrow class `c`, `a : (ZMod (pPartNorm p 𝔫))ˣ`, and `γ ∈ SL₂(F)` satisfying the congruences of
`exists_orbitScaleGamma0` at `c`, we have `(M.X c).ηU (γ • τ) = (M.X c).ηU τ` and
`rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx t) τ = rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx (muTorsAct (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a)) t)) (γ • τ)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField NumberField.InfinitePlace Over TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  New New.LineBundle New.ThetaTori New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section ScaleFiber

variable {F : Type} [Field F] [NumberField F]

/-- Sharper `μ`-torsion vector congruence needing only `γ 1 0 ∈ (periodIdeal P c)⁻¹ * 𝔫`
(rather than `torsNorm 𝔫 * (periodIdeal P c)⁻¹`). -/
lemma muTorsVec_sub_mem_polarizationLattice_of_ideal (P : PolarizationData F) (p : ℕ)
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ)
    {γ : GL (Fin 2) F} (hdet : γ.det = 1) {α : 𝓞 F}
    (h00 : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = algebraMap (𝓞 F) F α)
    (h10 : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
      (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F))
    (hα_mod : α - crtRep p 𝔫 a ∈ 𝔫.1) (t : MuTorsIdx P 𝔫 c) :
    (![0, muTorsRep t] ᵥ* ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) -
      ![0, muTorsRep (muTorsAct (crtRep p 𝔫 a) t)] ∈
        polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨-, -, hi10, hi11⟩ := inv_fin_two_entries hdet
  refine mem_polarizationLattice.mpr ⟨?_, ?_⟩
  · simp only [Pi.sub_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hi10,
      zero_mul, zero_add, sub_zero, Matrix.cons_val_one, Matrix.cons_val_zero, mul_neg]
    refine Submodule.neg_mem ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ?_
    have h10' : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
        (((periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) *
          ((𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) := by
      rw [← FractionalIdeal.coeToSubmodule_mul]; exact h10
    refine Submodule.mul_induction_on h10' (fun x hx y hy ↦ ?_) (fun u v hu hv ↦ ?_)
    · obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hy
      rw [show muTorsRep t * (x * algebraMap (𝓞 F) F r) =
          x * (algebraMap (𝓞 F) F r * muTorsRep t) by ring]
      have hm : (r : F) * muTorsRep t ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
        have h0 := muTorsRep_mem P 𝔫 c t r hr
        change _ ∈ muTorsFracIdeal P c at h0
        rw [muTorsFracIdeal, ← coe_polarizationCoordinateIdeal (P.t c)] at h0
        exact h0
      have hp := FractionalIdeal.mul_mem_mul hx hm
      rwa [inv_mul_cancel₀ (periodIdeal P c).ne_zero] at hp
    · rw [mul_add]; exact Submodule.add_mem _ hu hv
  · suffices h : ((![0, muTorsRep t] ᵥ* ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) -
        ![0, muTorsRep (muTorsAct (crtRep p 𝔫 a) t)]) 1 ∈
        (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) by simpa [periodIdeal] using h
    simp only [Pi.sub_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hi11, h00,
      zero_mul, zero_add, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show muTorsRep t * (α : F) - muTorsRep (muTorsAct (crtRep p 𝔫 a) t) =
        ((α - crtRep p 𝔫 a : 𝓞 F) : F) * muTorsRep t -
          (muTorsRep (muTorsAct (crtRep p 𝔫 a) t) - (crtRep p 𝔫 a : F) * muTorsRep t) by
      push_cast; ring]
    have hm1 : ((α - crtRep p 𝔫 a : 𝓞 F) : F) * muTorsRep t ∈
        (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
      have hm := muTorsRep_mem P 𝔫 c t _ hα_mod
      change _ ∈ muTorsFracIdeal P c at hm
      rwa [muTorsFracIdeal, ← coe_polarizationCoordinateIdeal (P.t c)] at hm
    have hm2 : muTorsRep (muTorsAct (crtRep p 𝔫 a) t) - (crtRep p 𝔫 a : F) * muTorsRep t ∈
        (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
      have hm := muTorsRep_smul_sub_mem (crtRep p 𝔫 a) t
      change _ ∈ muTorsFracIdeal P c at hm
      rwa [muTorsFracIdeal, ← coe_polarizationCoordinateIdeal (P.t c)] at hm
    exact Submodule.sub_mem _ hm1 hm2

variable [NumberField.IsTotallyReal F]

/-- Fiber invariance and `μ`-torsion permutation for any `γ ∈ SL₂(F)` satisfying the congruences of
`exists_orbitScaleGamma0` at class `c` (works for arbitrary `m_aux` prime to `p` and all primes `p`). -/
theorem rm_fiber_invariance_of_orbitScaleGamma
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    (a : (ZMod (pPartNorm p 𝔫))ˣ) {γ : GL (Fin 2) F} {α ε : 𝓞 F}
    (hdet : γ.det = 1)
    (h00 : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = algebraMap (𝓞 F) F α)
    (h11 : (γ : Matrix (Fin 2) (Fin 2) F) 1 1 = algebraMap (𝓞 F) F ε)
    (h01_bnd : (γ : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F))
    (h10_bnd : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹)
    (h01_2 : ∃ β' : F, (γ : Matrix (Fin 2) (Fin 2) F) 0 1 = 2 * β' ∧
      β' ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F))
    (h10_2 : ∃ δ' : F, (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 2 * δ' ∧
      δ' ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹)
    (hαM : α - 1 ∈ Ideal.span {((orbitMOdd M c : ℕ) : 𝓞 F)})
    (hεM : ε - 1 ∈ Ideal.span {((orbitMOdd M c : ℕ) : 𝓞 F)})
    (h01_M : ∃ β₁ : F, (γ : Matrix (Fin 2) (Fin 2) F) 0 1 = ((orbitMOdd M c : ℕ) : F) * β₁ ∧
      β₁ ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F))
    (h10_M : ∃ δ₁ : F, (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = ((orbitMOdd M c : ℕ) : F) * δ₁ ∧
      δ₁ ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹)
    (h10_n : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
      (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F))
    (hα_n : α - crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a) ∈ 𝔫.1)
    (τ : HilbertHalfSpace F) :
    (M.X c).ηU (γ • τ) = (M.X c).ηU τ ∧
    ∀ t : MuTorsIdx P 𝔫 c,
      rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t) τ =
        rmTorsionComplexPt M 𝔫 c
          (muTorsToTorsIdx P 𝔫 c (muTorsAct (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a)) t)) (γ • τ) := by
  set L_lev : ℕ := M.r c ^ M.i c * (M.r c * M.r c * 1)
  have hL0 : L_lev ≠ 0 := mul_ne_zero (pow_ne_zero _ (M.hr c).pos.ne') (by simp [(M.hr c).pos.ne'])
  have hγ : γ ∈ GL2Plus F := mem_GL2Plus_iff.mpr (by rw [hdet]; exact NumberField.isTotallyPositive_one)
  have hγ_inv : γ⁻¹ ∈ GL2Plus F := inv_mem hγ
  let X := M.X c
  let F_lin := rmMoebiusMap (1 : F) γ τ
  let F_inv := rmMoebiusMap (1 : F) γ⁻¹ (γ • τ)
  have hF_lat : ∀ l ∈ rmLattice (P.t c) τ, F_lin l ∈ rmLattice (P.t c) (γ • τ) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [rmMoebiusMap_rmPeriodMap _ hγ, one_smul]
    exact ⟨_, vecMul_inv_mem_polarizationLattice_of_bounds P c hdet h00 h11 h01_bnd h10_bnd hu,
      congrArg (rmPeriodMap (γ • τ)) (by simp [Matrix.coe_units_inv])⟩
  have hF_inv_lat : ∀ l ∈ rmLattice (P.t c) (γ • τ), F_inv l ∈ rmLattice (P.t c) τ := by
    rintro _ ⟨u, hu, rfl⟩
    have h1 := rmMoebiusMap_rmPeriodMap (1 : F) hγ_inv (γ • τ) u
    rw [inv_smul_smul, one_smul] at h1; rw [h1]
    obtain ⟨hi00, hi01, hi10, hi11⟩ := inv_fin_two_entries hdet
    exact ⟨_, vecMul_inv_mem_polarizationLattice_of_bounds P c (by rw [map_inv, hdet, inv_one])
      (hi00.trans h11) (hi11.trans h00)
      (hi01 ▸ Submodule.neg_mem _ h01_bnd) (hi10 ▸ Submodule.neg_mem _ h10_bnd) hu,
      congrArg (rmPeriodMap τ) (by simp [Matrix.coe_units_inv])⟩
  have hN0 : M.r c * M.r c * 1 ≠ 0 := by simp [(M.hr c).pos.ne']
  have hrm1 : ∀ z : RMComplexSpace F, rmIntAction (1 : 𝓞 F) z = z := fun z ↦ by
    ext w; simp [rmIntAction]
  have hriem_eq : ∀ u v : RMComplexSpace F,
      ((1 : ℕ) : ℝ) * (rmAutomorphyForm (M.e c) (M.r c * M.r c * 1) (γ • τ)).riemannForm
          (F_lin u) (F_lin v) =
        (rmAutomorphyForm (M.e c) (M.r c * M.r c * 1) τ).riemannForm (rmIntAction 1 u) v :=
    fun u v ↦ by
      simp only [New.riemannForm_def, F_lin, rmAutomorphyForm_moebius_of_det_one _ _ hγ hdet τ,
        hrm1, Nat.cast_one, one_mul]
  have hriem_inv : ∀ u v : RMComplexSpace F,
      ((1 : ℕ) : ℝ) * (rmAutomorphyForm (M.e c) (M.r c * M.r c * 1) τ).riemannForm
          (F_inv u) (F_inv v) =
        (rmAutomorphyForm (M.e c) (M.r c * M.r c * 1) (γ • τ)).riemannForm (rmIntAction 1 u) v :=
    fun u v ↦ by
      have h1 := rmAutomorphyForm_moebius_of_det_one (M.e c) (M.r c * M.r c * 1) hγ_inv
        (by rw [map_inv, hdet, inv_one]) (γ • τ) u v
      have h2 := rmAutomorphyForm_moebius_of_det_one (M.e c) (M.r c * M.r c * 1) hγ_inv
        (by rw [map_inv, hdet, inv_one]) (γ • τ) v u
      rw [inv_smul_smul] at h1 h2
      simp only [New.riemannForm_def, F_inv, h1, h2, hrm1, Nat.cast_one, one_mul]
  have hT := M.isUnit_card_base c
  obtain ⟨φ, hφ_add, -, hφ_exp, -⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := M.hr3 c) (M.hpad c) hT X X τ (γ • τ)
      F_lin hF_lat (rmMoebiusMap_smul _ _ _) (q := 1) Nat.one_ne_zero (a := 1) (by simp) hriem_eq
  obtain ⟨φ_inv, -, -, hφi_exp, -⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := M.hr3 c) (M.hpad c) hT X X (γ • τ) τ
      F_inv hF_inv_lat (rmMoebiusMap_smul _ _ _) (q := 1) Nat.one_ne_zero (a := 1) (by simp) hriem_inv
  have hcoc (w : InfinitePlace F) :
      UpperHalfPlane.denom (toGLReal w γ⁻¹) ↑((γ • τ) w) *
        UpperHalfPlane.denom (toGLReal w γ) (τ w) = 1 := by
    have hσ : UpperHalfPlane.σ (toGLReal w γ) = .refl ℝ ℂ := by
      rw [UpperHalfPlane.σ, ite_eq_left (toGLReal_det_pos hγ w)]
    have hc := UpperHalfPlane.denom_cocycle_σ (toGLReal w γ⁻¹) (toGLReal w γ) (τ w)
    rw [← map_mul, inv_mul_cancel, map_one, UpperHalfPlane.denom_one, hσ,
      ContinuousAlgEquiv.refl_apply] at hc
    exact hc.symm
  have h_inv_comp (z : RMComplexSpace F) : F_inv (F_lin z) = z := by
    ext w
    simp only [F_inv, F_lin, rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, map_one, Complex.ofReal_one]
    rw [← mul_assoc, div_mul_div_comm, one_mul, hcoc w, div_one, one_mul]
  have h_comp_inv (z : RMComplexSpace F) : F_lin (F_inv z) = z := by
    ext w
    simp only [F_inv, F_lin, rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, map_one, Complex.ofReal_one]
    rw [← mul_assoc, div_mul_div_comm, one_mul,
      mul_comm (UpperHalfPlane.denom (toGLReal w γ) _), hcoc w, div_one, one_mul]
  have hunit {A : Over (Spec (.of ℂ))} (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A) :
      toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x := by
    apply OverMorphism.ext; simp [ValuativeArc.genericPt]
  have hφ_iso : IsIso φ := ⟨φ_inv,
    (isSeparatingFamily_atGeneric_of_surjective (X.u τ).surjective).hom_ext fun z ↦ by
      simp_rw [hunit]; rw [← Category.assoc, hφ_exp, hφi_exp, h_inv_comp, Category.comp_id],
    (isSeparatingFamily_atGeneric_of_surjective (X.u (γ • τ)).surjective).hom_ext fun z ↦ by
      simp_rw [hunit]; rw [← Category.assoc, hφi_exp, hφ_exp, h_comp_inv, Category.comp_id]⟩
  have h_cls : (X.fiberBundle (X.ηU τ)).picClass =
      (X.fiberBundle (X.ηU (γ • τ))).picClass.pull φ.left := by
    let u₁ := X.u τ; let N₁ := X.fiberBundle (X.ηU τ)
    let N₂ := (X.fiberBundle (X.ηU (γ • τ))).pull φ.left
    have hN₂_emb : N₂.IsProjEmbedding (X.fiber (X.ηU τ)).hom := by
      have hemb := X.embeds.of_isPullback
        (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU (γ • τ))).isPullback
      have h_sq : IsPullback φ.left (X.fiber (X.ηU τ)).hom
          (X.fiber (X.ηU (γ • τ))).hom (𝟙 (Spec (.of ℂ))) :=
        IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact φ.w⟩
      exact hemb.of_isPullback h_sq
    have hPar₁ : N₁.picClass.ParallelogramLaw := fun _ x y ↦ by
      have hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)
      simpa only [N₁, RMConcreteFamily.fiberBundle, hbc.atPoint_picClass_pull, map_add, map_sub,
        map_zero] using X.parallelogram (hbc.pointEquiv x) (hbc.pointEquiv y)
    have hPar₂ : N₂.picClass.ParallelogramLaw := fun T x y ↦ by
      have hpy : (X.fiberBundle (X.ηU (γ • τ))).picClass.ParallelogramLaw := fun _ a b ↦ by
        have hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU (γ • τ))
        simpa only [RMConcreteFamily.fiberBundle, hbc.atPoint_picClass_pull, map_add, map_sub,
          map_zero] using X.parallelogram (hbc.pointEquiv a) (hbc.pointEquiv b)
      have hat (w : T ⟶ X.fiber (X.ηU τ)) : N₂.picClass.atPoint w =
          (X.fiberBundle (X.ηU (γ • τ))).picClass.atPoint (w ≫ φ) := by
        simp only [N₂, Pic.atPoint, ← Pic.pull_picClass, Pic.pull_comp, Over.comp_left]
      simpa only [hat, add_comp, AddGrpObj.sub_comp, AddMonObj.zero_comp] using hpy (x ≫ φ) (y ≫ φ)
    let B₁ : ThetaTori.LatticeForm u₁.lattice := rmAutomorphyForm (M.e c) (M.r c * M.r c * 1) τ
    have : IsPosRiemann B₁ := rmAutomorphyForm_isPosRiemann (M.he c).2.1 hN0 τ
    have h_th₂ := (X.u_theta (γ • τ)).pull (e' := atGeneric u₁.expMap) (f := φ.left) F_lin
      (fun z ↦ by rw [atGeneric_eq, atGeneric_eq, ← Over.comp_left, hφ_exp])
      (fun l hl ↦ (X.u_lattice (γ • τ)).symm ▸ hF_lat l (X.u_lattice τ ▸ hl))
    let n_tors : ℕ := Nat.card (RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1))
    have hn_tors : n_tors ≠ 0 := by
      have : Nonempty (RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1)) := ⟨0⟩
      exact Nat.card_pos.ne'
    have h_tors_lift : ∀ b ∈ B₁.dualLattice,
        n_tors • b ∈ u₁.lattice ∧ ∃ Φ : Module.End ℂ (N₁.H0 ℂ),
          IsTranslationLift N₁ (u₁.expMap b) Φ := fun b hb ↦ by
      have hb' : b ∈ rmDualLattice (P.t c) (M.e c) (M.r c * M.r c * 1) τ :=
        fun l hl ↦ hb l (by rwa [X.u_lattice τ])
      exact ⟨by rw [X.u_lattice τ]; exact card_rmLevelIndex_nsmul_mem_rmLattice (P.t c) (M.he c) hN0 τ hb',
        rm_fiber_dualLevel_translationLift hT X τ hb'⟩
    rw [← Pic.pull_picClass]
    exact picClass_eq_of_hasThetaCoords_eq_riemannForm_and_char u₁ hN₂_emb hPar₁ hPar₂
      (X.u_theta τ) h_th₂ (LinearMap.ext₂ fun z w ↦ by
        simpa only [riemannForm_pullForm, hrm1, Nat.cast_one, one_mul] using (hriem_eq z w).symm)
      (fun l hl ↦ rmMultiplier_moebius_eq_of_even_offDiag P (M.he c) (M.r c * M.r c * 1)
        hγ hdet h00 h11 h01_2 h10_2 τ (X.u_lattice τ ▸ hl))
      hn_tors h_tors_lift
  have h_fib_sec (τ' : HilbertHalfSpace F) (ω : RMLevelIndex (P.t c) (M.e c) L_lev) :
      X.fiberSections (X.ηU τ') ω = (X.u τ').expMap (rmLevelLift (P.t c) (M.e c) L_lev τ' ω) := by
    apply (isGroupBaseChange_counit (O := 𝓞 F) (X.ηU τ')).pointEquiv.injective
    rw [← X.σ_at ω τ']; apply OverMorphism.ext
    simpa [IsGroupBaseChange.pointEquiv_apply, RMConcreteFamily.fiberSections] using
      (isGroupBaseChange_counit (O := 𝓞 F) (X.ηU τ')).pullSection_comp (X.σ ω)
  have h_sec (ω : RMLevelIndex (P.t c) (M.e c) L_lev) :
      X.fiberSections (X.ηU τ) ω ≫ φ = X.fiberSections (X.ηU (γ • τ)) ω := by
    rw [h_fib_sec τ ω, h_fib_sec (γ • τ) ω, hφ_exp]
    have hsub := levelLiftVec_sub_mem_polarizationLattice P c (M.he c) hL0 hdet h00 h11
      hαM hεM h01_M h10_M ω
    rw [rmLevelLift_eq_rmPeriodMap, rmLevelLift_eq_rmPeriodMap, rmMoebiusMap_rmPeriodMap _ hγ, one_smul]
    refine sub_eq_zero.mp ?_
    rw [← map_sub, ← (X.u (γ • τ)).eq_zero_iff, X.u_lattice (γ • τ), ← map_sub]
    exact ⟨_, hsub, congrArg (rmPeriodMap (γ • τ)) (by simp [Matrix.coe_units_inv])⟩
  obtain ⟨hη_eq, hfam_eq⟩ := rm_eq_and_toFamily_of_complex_iso hT X τ (γ • τ) φ h_cls h_sec
  refine ⟨hη_eq.symm, fun t ↦ ?_⟩
  have hsub_t := muTorsVec_sub_mem_polarizationLattice_of_ideal P p 𝔫 c (zmodUnitToQuot p 𝔫 a)
    hdet h00 h10_n hα_n t
  have hrep_sub (t₀ : MuTorsIdx P 𝔫 c) :
      torsIdxRep (muTorsToTorsIdx P 𝔫 c t₀) - ![0, muTorsRep t₀] ∈
        polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
    have hq := (Submodule.Quotient.mk_surjective _ (muTorsToTorsIdx P 𝔫 c t₀)).choose_spec
    have hmem_z : ![(0 : F), muTorsRep t₀] ∈ torsSubmod P 𝔫 c := by
      rw [torsSubmod, Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply,
        Submodule.restrictScalars_mem, mem_polarizationLattice]
      refine ⟨by simp, ?_⟩
      have hm := muTorsRep_torsNorm_mem P 𝔫 c t₀
      change _ ∈ muTorsFracIdeal P c at hm; rw [muTorsFracIdeal] at hm; simpa using hm
    have hmk : Submodule.Quotient.mk (⟨![0, muTorsRep t₀], hmem_z⟩ : torsSubmod P 𝔫 c) =
        muTorsToTorsIdx P 𝔫 c t₀ := by
      have hconv := congrArg (muTorsToTorsIdx P 𝔫 c) (muTorsRep_mk_sub_mem P 𝔫 c t₀)
      rw [muTorsToTorsIdx, LinearMap.toAddMonoidHom_coe, Submodule.liftQ_apply] at hconv
      exact hconv
    exact (Submodule.Quotient.eq
      ((Submodule.restrictScalars ℤ (polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F))).submoduleOf
        (torsSubmod P 𝔫 c))).mp (hq.trans hmk.symm)
  let t' := muTorsAct (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a)) t
  have h_tot_sub :
      (torsIdxRep (muTorsToTorsIdx P 𝔫 c t) ᵥ*
        ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) -
      torsIdxRep (muTorsToTorsIdx P 𝔫 c t') ∈
        polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 := vecMul_inv_mem_polarizationLattice_of_bounds P c hdet h00 h11 h01_bnd h10_bnd (hrep_sub t)
    have h2 := hrep_sub t'
    rw [show (torsIdxRep (muTorsToTorsIdx P 𝔫 c t) ᵥ*
          ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) -
        torsIdxRep (muTorsToTorsIdx P 𝔫 c t') =
        ((torsIdxRep (muTorsToTorsIdx P 𝔫 c t) - ![0, muTorsRep t]) ᵥ*
          ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) +
        (![0, muTorsRep t] ᵥ* ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) - ![0, muTorsRep t']) -
        (torsIdxRep (muTorsToTorsIdx P 𝔫 c t') - ![0, muTorsRep t']) by
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      fin_cases i <;> simp <;> ring]
    exact Submodule.sub_mem _ (Submodule.add_mem _ h1 hsub_t) h2
  have hexp_pt : ((X.u τ).expMap (rmPeriodMap τ (torsIdxRep (muTorsToTorsIdx P 𝔫 c t)))) ≫ φ =
      (X.u (γ • τ)).expMap (rmPeriodMap (γ • τ) (torsIdxRep (muTorsToTorsIdx P 𝔫 c t'))) := by
    rw [hφ_exp, rmMoebiusMap_rmPeriodMap _ hγ, one_smul]
    refine sub_eq_zero.mp ?_
    rw [← map_sub, ← (X.u (γ • τ)).eq_zero_iff, X.u_lattice (γ • τ), ← map_sub]
    exact ⟨_, h_tot_sub, congrArg (rmPeriodMap (γ • τ)) (by simp [Matrix.coe_units_inv])⟩
  let gbc₁ := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)
  let gbc₂ := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU (γ • τ))
  let w₁ := gbc₁.pointEquiv ((X.u τ).expMap (rmPeriodMap τ (torsIdxRep (muTorsToTorsIdx P 𝔫 c t))))
  let w₂ := gbc₂.pointEquiv ((X.u (γ • τ)).expMap (rmPeriodMap (γ • τ)
    (torsIdxRep (muTorsToTorsIdx P 𝔫 c t'))))
  have hw_left : w₁.left = w₂.left := by
    change ((X.u τ).expMap _).left ≫ (X.toFamily (X.ηU τ)).left =
      ((X.u (γ • τ)).expMap _).left ≫ (X.toFamily (X.ηU (γ • τ))).left
    rw [← hfam_eq, ← Category.assoc, ← Over.comp_left, hexp_pt]
  refine OverMorphism.ext ?_
  change (rmMTorsionLift X (torsNorm_ne_zero 𝔫) w₁ _).left =
    (rmMTorsionLift X (torsNorm_ne_zero 𝔫) w₂ _).left
  let pt₁ := rmMTorsionLift X (torsNorm_ne_zero 𝔫) w₁
    (by rw [← map_nsmul, ← map_nsmul, ← map_nsmul]
        have hl : rmPeriodMap τ (torsNorm 𝔫 • torsIdxRep (muTorsToTorsIdx P 𝔫 c t)) ∈ (X.u τ).lattice := by
          rw [X.u_lattice τ]; exact ⟨_, torsIdxRep_mem P 𝔫 c _, by rw [Nat.cast_smul_eq_nsmul]⟩
        rw [((X.u τ).eq_zero_iff _).mp hl, map_zero])
  let pt₂ := rmMTorsionLift X (torsNorm_ne_zero 𝔫) w₂
    (by rw [← map_nsmul, ← map_nsmul, ← map_nsmul]
        have hl : rmPeriodMap (γ • τ) (torsNorm 𝔫 • torsIdxRep (muTorsToTorsIdx P 𝔫 c t')) ∈
            (X.u (γ • τ)).lattice := by
          rw [X.u_lattice (γ • τ)]; exact ⟨_, torsIdxRep_mem P 𝔫 c _, by rw [Nat.cast_smul_eq_nsmul]⟩
        rw [((X.u (γ • τ)).eq_zero_iff _).mp hl, map_zero])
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

end ScaleFiber

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
