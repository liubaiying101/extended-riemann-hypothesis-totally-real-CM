module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.RMConcreteFamilyGoodArc
public import Lib.HilbertModularForms.Silliman.Rationality.AugComplexModel
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtBaseQ0
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtSheetSep
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.AugSchemeSide
public import Lib.HilbertModularForms.Silliman.Rationality.SiegelClosedRange
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspIdeals
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspKoecherLimit
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspLimits
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspNonvanishing
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspSheets
import Lib.HilbertModularForms.Silliman.Rationality.AugThetaModularity
import Lib.HilbertModularForms.Silliman.Rationality.NoetherNormCover
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.DimensionEq
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.PrimitiveForm
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.PrimitiveFormAlgebra
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.PrimitiveFormTransfer
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.WronskianImmersion
import Lib.HilbertModularForms.Silliman.Rationality.SheetedCoverConstruction
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unconditional Cusp Limit Rays and Sheet Lifts for `C_ext` (`ExtCuspEscape`)

1. `ext_exists_rmConcreteFamily`: unconditionally constructs a concrete RM family over `K_ext ep`
   via `exists_rmConcreteFamily_goodArc` (zero external hypotheses).
2. `exists_finite_cusp_limit_rays_ext`: finitely many nonzero projective cusp limit rays
   `L_cusp : Fin M → ExtIndex ep → ℂ` for `rmExtNullCoords ep` under `extThetaLevelGroup ep`.
3. `ExtSheetPackage` / `exists_ext_sheet_lifts`: constructs `(f₀, f_basis)`, primitive coordinate
   `α = A / f₀^m = P_α(h / f₀)`, minimal polynomial `R`, explicit denominators `D_prim`, and
   `HasSheetLifts Γ₀` for `extThetaLevelGroup ep ≤ Γ₀ ≤ GammaPrincipal P 1 cl`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset MvPolynomial NumberField NumberField.InfinitePlace Polynomial Topology
  UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section CuspRaysAndConcreteFamily

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

lemma hr1_ep (ep : ExtParams P 𝔫 cl) : 1 < ep.r := by
  have := ep.hr3; omega

/-- Unconditional concrete RM family over the countable field `K_ext ep`. -/
theorem ext_exists_rmConcreteFamily (ep : ExtParams P 𝔫 cl) :
    let _ : Fintype (RMLevelIndex (P.t cl) ep.e (ep.r * ep.r * 1)) := ep.instFinBase
    let _ : Finite (RMLevelIndex (P.t cl) ep.e (ep.r ^ ep.i * (ep.r * ep.r * 1))) :=
      @Finite.of_fintype _ ep.instFinCut
    ∃ (C : RMLevelClosure (P.t cl) ep.he odd_one ep.hr (hr1_ep ep) ep.i (ιK_ext ep)),
      Nonempty (RMConcreteFamily (P.t cl) ep.he odd_one ep.hr (hr1_ep ep) ep.i (ιK_ext ep) C) := by
  let _ : Fintype (RMLevelIndex (P.t cl) ep.e (ep.r * ep.r * 1)) := ep.instFinBase
  let _ : Finite (RMLevelIndex (P.t cl) ep.e (ep.r ^ ep.i * (ep.r * ep.r * 1))) :=
    @Finite.of_fintype _ ep.instFinCut
  let _ : Countable (K_ext ep) :=
    Function.Injective.countable (Module.finBasis ℚ (K_ext ep)).equivFun.injective
  let C : RMLevelClosure (P.t cl) ep.he odd_one ep.hr (hr1_ep ep) ep.i (ιK_ext ep) :=
    Classical.arbitrary _
  let C0 : RMNullClosure (P.t cl) ep.he odd_one ep.hr (hr1_ep ep) ep.i (ιK_ext ep) :=
    Classical.arbitrary _
  have hT : IsUnit (Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r * ep.r * 1)) : K_ext ep) :=
    Ne.isUnit (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨X, -⟩ := exists_rmConcreteFamily_goodArc (P.t cl) ep.he odd_one ep.hr ep.hr3 ep.hpad ep.i
    ep.h_deg (ιK_ext ep) hT C C0
  exact ⟨C, ⟨X⟩⟩

/-- Finite set of nonzero projective cusp limit rays `L_cusp : Fin M → ExtIndex ep → ℂ` for
`rmExtNullCoords ep` under `extThetaLevelGroup ep`. -/
theorem exists_finite_cusp_limit_rays_ext (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl) :
    let w0 : ℤ := ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)
    ∃ (M : ℕ) (L : Fin M → ExtIndex ep → ℂ), (∀ ν, L ν (Sum.inl (Sum.inr ())) ≠ 0) ∧
      (∀ ν, ∃ δ ∈ GL2Plus F, ∀ j : ExtIndex ep,
        Tendsto (slash w0 δ (fun τ ↦ rmExtNullCoords ep τ j)) (atImInfty (F := F)) (𝓝 (L ν j))) ∧
      ∀ δ ∈ GL2Plus F, ∃ (ν : Fin M) (c : ℂ), c ≠ 0 ∧
        ∀ j : ExtIndex ep, Tendsto (slash w0 δ (fun τ ↦ rmExtNullCoords ep τ j))
          (atImInfty (F := F)) (𝓝 (c * L ν j)) := by
  intro w0
  have _ : (atImInfty (F := F)).NeBot := neBot_atImInfty
  let Γ₁ := extThetaLevelGroup ep
  have hΓ₁_le : Γ₁ ≤ GammaPrincipal P 1 cl := extThetaLevelGroup_le_one ep
  have _ : (Γ₁.subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex :=
    finiteIndex_extThetaLevelGroup_in_one ep
  obtain ⟨S, hS_pos, hS_cov⟩ := exists_finite_cusp_double_coset_reps P 1 cl Γ₁
  have hlim_all (δ : GL (Fin 2) F) (hδ : δ ∈ GL2Plus F) (j : ExtIndex ep) :
      ∃ L : ℂ, Tendsto (slash w0 δ (fun τ ↦ rmExtNullCoords ep τ j)) atImInfty (𝓝 L) := by
    rcases j with j₀ | s | p
    · refine exists_slash_tendsto_atImInfty_of_rmThetaCongSubgroup hF P cl ep.hM_aug
        (rmAugNullForm P cl ep.he odd_one ep.hr' j₀).2
        (fun γ hγ ↦ slash_rmAugNullCoords (P.t cl) ep.he odd_one ep.hr' ep.hr1' hγ j₀) hδ
    · exact exists_slash_tendsto_atImInfty_of_rmThetaCongSubgroup hF P cl ep.hM_even
        (rmExtNullForm ep (Sum.inr (Sum.inl s))).2
        (fun _ hγ ↦ rmExtNullForm_inr_slash hF ep s hγ) hδ
    · exact exists_slash_tendsto_atImInfty_of_rmThetaCongSubgroup hF P cl ep.hM_aug
        (rmExtNullForm ep (Sum.inr (Sum.inr p))).2
        (fun _ hγ ↦ slash_rmLevelRatioForm ep.he odd_one ep.hr (by have := ep.hr3; omega)
          ep.i hγ p.1 p.2) hδ
  choose Lfn hLfn using hlim_all
  let eS : Fin S.card ≃ {s // s ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨S.card, fun ν j ↦ Lfn (eS ν).1 (hS_pos _ (eS ν).2) j, fun ν ↦ ?_,
    fun ν ↦ ⟨(eS ν).1, hS_pos _ (eS ν).2, fun j ↦ hLfn _ _ j⟩, fun δ hδ ↦ ?_⟩
  · obtain ⟨L₀, hL₀_ne, hL₀_t⟩ := exists_slash_rmAugE0_tendsto_ne_zero (P.t cl) ep.he odd_one
      ep.hr' (hS_pos _ (eS ν).2)
    have heq := tendsto_nhds_unique (hLfn (eS ν).1 (hS_pos _ (eS ν).2) (Sum.inl (Sum.inr ()))) hL₀_t
    dsimp only; rwa [heq]
  · obtain ⟨γ, hγ, s, hsS, b, hb_pos, hb10, rfl⟩ := hS_cov δ hδ
    have hdet_eq : b 0 0 * b 1 1 = (b.det : F) := by
      have h := Matrix.det_fin_two (b : Matrix (Fin 2) (Fin 2) F)
      rw [hb10, mul_zero, sub_zero] at h; exact h.symm
    have hd_ne : b 1 1 ≠ 0 := fun h0 ↦ b.det.ne_zero (by rw [← hdet_eq, h0, mul_zero])
    let cb : ℂ := detNormFactor w0 b * ∏ w : InfinitePlace F, (realEmb w (b 1 1) : ℂ) ^ (-w0)
    have hcb_ne : cb ≠ 0 := mul_ne_zero (by
      rw [detNormFactor, Complex.ofReal_ne_zero]
      exact (Real.rpow_pos_of_pos (abs_pos.mpr (Rat.cast_ne_zero.mpr
        ((Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr b.det.ne_zero))) _).ne')
      (Finset.prod_ne_zero_iff.mpr fun w _ ↦
        zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hd_ne)))
    have hsmul_inf : Tendsto (fun τ : HilbertHalfSpace F ↦ b • τ) atImInfty atImInfty := by
      rw [atImInfty, Filter.tendsto_comap_iff, Filter.tendsto_pi]; intro w
      have him : Tendsto (fun τ : HilbertHalfSpace F ↦ (τ w).im) atImInfty atTop :=
        (Filter.tendsto_pi.mp (Filter.tendsto_comap :
          Tendsto (fun τ : HilbertHalfSpace F ↦ fun v ↦ (τ v).im) atImInfty (Filter.pi fun _ ↦ atTop))) w
      have hdet : 0 < realEmb w (b.det : F) := realEmb_det_pos_of_mem_GL2Plus hb_pos w
      have hdw : realEmb w (b 1 1) ≠ 0 := mt (map_eq_zero (realEmb w)).mp hd_ne
      have had : realEmb w (b 0 0) / realEmb w (b 1 1) =
          realEmb w (b.det : F) / (realEmb w (b 1 1)) ^ 2 := by
        have hm : realEmb w (b 0 0) * realEmb w (b 1 1) = realEmb w (b.det : F) := by rw [← map_mul, hdet_eq]
        field_simp [hdw]; linarith
      have him_eq : (fun τ : HilbertHalfSpace F ↦ ((b • τ) w).im) =
          fun τ ↦ (realEmb w (b 0 0) / realEmb w (b 1 1)) * (τ w).im := by
        ext τ
        rw [show ((b • τ) w).im = (((b • τ) w : ℂ)).im from rfl, smul_apply,
          UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hb_pos w)]
        have hsp : UpperHalfPlane.num (toGLReal w b) (τ w) / UpperHalfPlane.denom (toGLReal w b) (τ w) =
            ((realEmb w (b 0 0) / realEmb w (b 1 1) : ℝ) : ℂ) * (τ w : ℂ) +
              ((realEmb w (b 0 1) / realEmb w (b 1 1) : ℝ) : ℂ) := by
          simp only [toGLReal, UpperHalfPlane.num, UpperHalfPlane.denom,
            Matrix.GeneralLinearGroup.map_apply, hb10, map_zero, Complex.ofReal_zero, zero_mul, zero_add]
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hdw]
        rw [hsp, Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, UpperHalfPlane.coe_im]
      exact him_eq ▸ him.const_mul_atTop (by rw [had]; positivity)
    refine ⟨eS.symm ⟨s, hsS⟩, cb, hcb_ne, fun j ↦ ?_⟩
    have hγ_sl : slash w0 γ (fun τ ↦ rmExtNullCoords ep τ j) = fun τ ↦ rmExtNullCoords ep τ j :=
      (mem_classicalSubgroupForms_iff.mp (rmExtNullForm_mem hF ep j)).1 γ hγ
    have hsl_eq : slash w0 (γ * s * b) (fun τ ↦ rmExtNullCoords ep τ j) =
        fun τ ↦ cb * slash w0 s (fun τ ↦ rmExtNullCoords ep τ j) (b • τ) := by
      rw [slash_mul w0 (mul_mem (hΓ₁_le hγ).1 (hS_pos s hsS)) hb_pos,
        slash_mul w0 (hΓ₁_le hγ).1 (hS_pos s hsS), hγ_sl]
      ext τ; simp [slash, cb, automorphyFactor, toGLReal, UpperHalfPlane.denom, hb10]
    rw [hsl_eq]
    dsimp only
    rw [show Lfn (eS (eS.symm ⟨s, hsS⟩)).1 (hS_pos _ (eS (eS.symm ⟨s, hsS⟩)).2) j =
      Lfn s (hS_pos s hsS) j by congr 1; exact congrArg Subtype.val (eS.apply_symm_apply ⟨s, hsS⟩)]
    exact ((hLfn s (hS_pos s hsS) j).comp hsmul_inf).const_mul cb

/-- Bundled sheared Noether normalization, primitive form `α = P_α(h / f₀) = A / f₀^m`,
rational expressions `D_prim * (h_a / f₀) = N_prim(α)`, and `HasSheetLifts Γ₀` for `C_ext`. -/
structure ExtSheetPackage {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}
    (ep : ExtParams P 𝔫 cl) : Type where
  Λ' : Fin (Fintype.card (InfinitePlace F) + 1) →
    (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1) ⊕ Unit) → ℂ
  f₀ : HolomorphicHalfSpaceRing F
  hf₀_eq :
    letI : Finite (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) := ep.instFiniteAug
    letI : Fintype (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) := Fintype.ofFinite _
    f₀ = ∑ a, Λ' 0 a • rmAugNullForm P cl ep.he odd_one ep.hr' a
  f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F
  hf_eq :
    letI : Finite (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) := ep.instFiniteAug
    letI : Fintype (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) := Fintype.ofFinite _
    ∀ k, f_basis k = ∑ a, Λ' k.succ a • rmAugNullForm P cl ep.he odd_one ep.hr' a
  hf₀_mem : f₀ ∈ classicalSubgroupSubmodule (extThetaLevelGroup ep) (((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ))
  hf₀_ne : f₀ ≠ 0
  hf_mem : ∀ k, f_basis k ∈ classicalSubgroupSubmodule (extThetaLevelGroup ep) (((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ))
  hno_common : ∀ τ, f₀.1 τ ≠ 0 ∨ ∃ k, (f_basis k).1 τ ≠ 0
  hx_indep :
    letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
    Function.Injective (MvPolynomial.eval₂Hom
      (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
      (fun k ↦ algebraMap (HolomorphicHalfSpaceRing F) _ (f_basis k) /
        algebraMap (HolomorphicHalfSpaceRing F) _ f₀))
  m_prim : ℕ
  hm_prim : 0 < m_prim
  A_prim : HolomorphicHalfSpaceRing F
  hA_mem : A_prim ∈ classicalSubgroupSubmodule (extThetaLevelGroup ep)
    ((m_prim * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ)
  P_α : MvPolynomial (ExtIndex ep) ℂ
  hP_α :
    letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
    let ιH := algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
    MvPolynomial.eval₂ (algebraMap ℂ _) (fun a ↦ ιH (rmExtNullForm ep a) / ιH f₀) P_α =
      ιH A_prim / ιH (f₀ ^ m_prim)
  e_deg : ℕ
  he_pos : 0 < e_deg
  R : (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)[X]
  hR_monic : R.Monic
  hR_deg : R.natDegree = e_deg
  hR_irred : Irreducible (R.map (algebraMap (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)
    (FractionRing (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ))))
  D_prim : ExtIndex ep → MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ
  N_prim : ExtIndex ep → (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)[X]
  hDN :
    letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
    let ιH := algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
    let φ := MvPolynomial.eval₂Hom (algebraMap ℂ _) (fun k ↦ ιH (f_basis k) / ιH f₀)
    ∀ a : ExtIndex ep, D_prim a ≠ 0 ∧
      φ (D_prim a) * (ιH (rmExtNullForm ep a) / ιH f₀) = (N_prim a).eval₂ φ (ιH A_prim / ιH (f₀ ^ m_prim))
  B_all : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ
  hB_all : B_all ≠ 0
  Γ₀ : Subgroup (GL (Fin 2) F)
  hΓ₁Γ₀ : extThetaLevelGroup ep ≤ Γ₀
  hΓ₀G : Γ₀ ≤ GammaPrincipal P 1 cl
  hR_ann : ∀ τ, f₀.1 τ ≠ 0 →
    (R.map (MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ))).eval (A_prim.1 τ / f₀.1 τ ^ m_prim) = 0
  hinv : ∀ γ ∈ Γ₀, ∀ τ, f₀.1 τ ≠ 0 → f₀.1 (γ • τ) ≠ 0 ∧
    (∀ k, (f_basis k).1 (γ • τ) / f₀.1 (γ • τ) = (f_basis k).1 τ / f₀.1 τ) ∧
    A_prim.1 (γ • τ) / f₀.1 (γ • τ) ^ m_prim = A_prim.1 τ / f₀.1 τ ^ m_prim
  hlifts : HasSheetLifts Γ₀ f₀ f_basis (fun τ ↦ A_prim.1 τ / f₀.1 τ ^ m_prim) e_deg R B_all
  hsep_Γ₀ : ∀ τ₁ τ₂, f₀.1 τ₁ ≠ 0 → f₀.1 τ₂ ≠ 0 →
    MvPolynomial.eval (fun k ↦ (f_basis k).1 τ₁ / f₀.1 τ₁) (monicDiscriminant R e_deg * B_all) ≠ 0 →
    (fun k ↦ (f_basis k).1 τ₁ / f₀.1 τ₁) = (fun k ↦ (f_basis k).1 τ₂ / f₀.1 τ₂) →
    A_prim.1 τ₁ / f₀.1 τ₁ ^ m_prim = A_prim.1 τ₂ / f₀.1 τ₂ ^ m_prim →
    ∃ γ ∈ Γ₀, γ • τ₁ = τ₂

theorem exists_ext_sheet_lifts (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl) :
    Nonempty (ExtSheetPackage ep) := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let _ : Fintype (RMLevelIndex (P.t cl) ep.e (ep.r * ep.r * 1)) := ep.instFinBase
  let _ : Finite (RMLevelIndex (P.t cl) ep.e (ep.r ^ ep.i * (ep.r * ep.r * 1))) :=
    @Finite.of_fintype _ ep.instFinCut
  let _ : Finite (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) := ep.instFiniteAug
  let instFT_aug : Fintype (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) := Fintype.ofFinite _
  obtain ⟨C, ⟨X⟩⟩ := ext_exists_rmConcreteFamily ep
  obtain ⟨Λ, hΛ0, hNN⟩ : ∃ Λ : Fin (Fintype.card (InfinitePlace F) + 1) →
      RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1) ⊕ Unit → ℂ,
      (∑ a, Λ 0 a • rmAugNullForm P cl ep.he odd_one ep.hr' a ≠ 0) ∧
      TauCeti.IsNoetherNormalization ℂ Λ fun a ↦
        algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
          (rmAugNullForm P cl ep.he odd_one ep.hr' a) := by
    let _ : Finite (RMLevelIndex (P.t cl) ep.e (ep.r ^ ep.i * ep.r * (ep.r ^ ep.i * ep.r) * 1)) := ep.instFiniteAug
    let _ : Fintype (RMLevelIndex (P.t cl) ep.e (ep.r ^ ep.i * ep.r * (ep.r ^ ep.i * ep.r) * 1)) := instFT_aug
    obtain ⟨Λ, hΛ0, hNN⟩ := exists_aug_noetherNorm_card hF X ep.hr' ep.hr1' ep.hM_aug
    exact ⟨Λ, hΛ0, hNN⟩
  obtain ⟨Λ', B_cusp, hNN', hΛ'0, hno_common, hB_cusp, hcusp⟩ :=
    exists_aug_cusp_escape hF P cl ep.he odd_one ep.hr' ep.hr1' ep.hM_aug Fintype.card_pos hNN hΛ0
  let f₀ : HolomorphicHalfSpaceRing F := ∑ a, Λ' 0 a • rmAugNullForm P cl ep.he odd_one ep.hr' a
  let f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F :=
    fun k ↦ ∑ a, Λ' k.succ a • rmAugNullForm P cl ep.he odd_one ep.hr' a
  have hw : 0 < 2 * 2 ^ Module.finrank ℚ F := Nat.mul_pos two_pos (pow_pos two_pos _)
  have hθ_ext (j : ExtIndex ep) := rmExtNullForm_mem hF ep j
  have hf_sum_mem (a : RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1) ⊕ Unit → ℂ) :
      ∑ j, a j • rmAugNullForm P cl ep.he odd_one ep.hr' j ∈
        classicalSubgroupSubmodule (extThetaLevelGroup ep) (((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hθ_ext (Sum.inl j))
  have hf₀_mem := hf_sum_mem (Λ' 0)
  have hf_mem (k : Fin (Fintype.card (InfinitePlace F))) := hf_sum_mem (Λ' k.succ)
  let emb : HolomorphicHalfSpaceRing F →ₐ[ℂ] FractionRing (HolomorphicHalfSpaceRing F) :=
    IsScalarTower.toAlgHom ℂ _ _
  have hlin (j : Fin (Fintype.card (InfinitePlace F) + 1)) :
      ∑ a, Λ' j a • emb (rmAugNullForm P cl ep.he odd_one ep.hr' a) =
        emb (∑ a, Λ' j a • rmAugNullForm P cl ep.he odd_one ep.hr' a) := by simp [map_sum, map_smul]
  have hy0 : ∑ a, Λ' 0 a • emb (rmAugNullForm P cl ep.he odd_one ep.hr' a) ≠ 0 := by
    rw [hlin 0]; exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hΛ'0
  have hx_indep : Function.Injective (MvPolynomial.eval₂Hom
      (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F))) (fun k ↦ emb (f_basis k) / emb f₀)) := by
    have hEq : (fun k : Fin (Fintype.card (InfinitePlace F)) ↦ emb (f_basis k) / emb f₀) =
        fun j ↦ (∑ a, Λ' j.succ a • emb (rmAugNullForm P cl ep.he odd_one ep.hr' a)) /
          (∑ a, Λ' 0 a • emb (rmAugNullForm P cl ep.he odd_one ep.hr' a)) :=
      funext fun k ↦ (congrArg₂ (· / ·) (hlin k.succ) (hlin 0)).symm
    rw [hEq]; exact algIndep_ratios_of_isNoetherNormalization hNN' hy0
  have hinv_aug (a : RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1) ⊕ Unit → ℂ) (γ : GL (Fin 2) F)
      (hγ : γ ∈ rmThetaCongSubgroup (P.t cl) ep.e 1 ep.r') :
      slash (((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)) γ
        (∑ j, a j • rmAugNullForm P cl ep.he odd_one ep.hr' j).1 =
        (∑ j, a j • rmAugNullForm P cl ep.he odd_one ep.hr' j).1 := by
    funext τ; simp only [slash]
    rw [holomorphic_sum_smul_apply, holomorphic_sum_smul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h' := congrFun (slash_rmAugNullCoords (P.t cl) ep.he odd_one ep.hr' ep.hr1' hγ j) τ
    dsimp only [slash] at h'; exact (mul_left_comm _ _ _).trans (congrArg (a j * ·) h')
  have hfib : ∀ τ₀ : HilbertHalfSpace F, {τ | ∀ a b : RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1) ⊕ Unit,
      (rmAugNullForm P cl ep.he odd_one ep.hr' a).1 τ * (rmAugNullForm P cl ep.he odd_one ep.hr' b).1 τ₀ =
        (rmAugNullForm P cl ep.he odd_one ep.hr' b).1 τ * (rmAugNullForm P cl ep.he odd_one ep.hr' a).1 τ₀}.Countable := by
    let _ : Finite (RMLevelIndex (P.t cl) ep.e (ep.r ^ ep.i * ep.r * (ep.r ^ ep.i * ep.r) * 1)) := ep.instFiniteAug
    let _ : Fintype (RMLevelIndex (P.t cl) ep.e (ep.r ^ ep.i * ep.r * (ep.r ^ ep.i * ep.r) * 1)) := instFT_aug
    exact countable_rmAugNullForm_fiber X ep.hr' ep.hr1'
  have hJ := exists_hasFDerivAt_equiv_of_isNoetherNormalization (rmAugNullForm P cl ep.he odd_one ep.hr') hNN' hΛ'0 hfib
  obtain ⟨B_imm, hB_imm, himm⟩ := exists_immersion_badLocus_aug hF P cl ep.hM_aug hw
    (hinv_aug (Λ' 0)) (fun k ↦ hinv_aug (Λ' k.succ)) hΛ'0 hJ
  let L := FractionRing (HolomorphicHalfSpaceRing F)
  let ιH : HolomorphicHalfSpaceRing F →+* L := algebraMap (HolomorphicHalfSpaceRing F) L
  have hf₀L : ιH f₀ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hΛ'0
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  let x : Fin (Fintype.card (InfinitePlace F)) → L := fun k ↦ ιH (f_basis k) / ιH f₀
  let φ : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ →+* L := MvPolynomial.eval₂Hom (algebraMap ℂ L) x
  let y : ExtIndex ep → L := fun a ↦ ιH (rmExtNullForm ep a) / ιH f₀
  have hy_alg : ∀ a : ExtIndex ep, ∃ Q : (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)[X],
      Q ≠ 0 ∧ Q.eval₂ φ (y a) = 0 := fun a ↦ by
    obtain ⟨Q, hQ_ne, hQ_ev⟩ := exists_algDep_classicalSubgroup (hasSubpolyGrowth_extThetaLevelGroup ep)
      hw one_pos hf₀_mem hΛ'0 f_basis hf_mem (num := rmExtNullForm ep a) (by simpa using hθ_ext a)
    rw [pow_one] at hQ_ev; exact ⟨Q, hQ_ne, hQ_ev⟩
  let _ : Finite (ExtIndex ep) := ep.instFiniteExt; let _ : Fintype (ExtIndex ep) := Fintype.ofFinite _
  obtain ⟨α, R, D, N, hα_adj, hRm, hRpos, hRirr, hRα, hDN⟩ := exists_primitive_integral_poly_eval₂ x hx_indep y hy_alg
  have hx_mem_y (k : Fin (Fintype.card (InfinitePlace F))) : x k ∈ Algebra.adjoin ℂ (Set.range y) := by
    have heq : x k = ∑ a, Λ' k.succ a • y (Sum.inl a) := by
      change emb (∑ a, Λ' k.succ a • rmAugNullForm P cl ep.he odd_one ep.hr' a) / emb f₀ = _
      rw [map_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, smul_div_assoc]; rfl
    rw [heq]; exact Subalgebra.sum_mem _ fun a _ ↦
      Subalgebra.smul_mem _ (Algebra.subset_adjoin (⟨Sum.inl a, rfl⟩ : y (Sum.inl a) ∈ Set.range y)) _
  have hα_y : α ∈ Algebra.adjoin ℂ (Set.range y) := Algebra.adjoin_le
    (Set.union_subset (Set.range_subset_iff.mpr hx_mem_y) fun _ h ↦ Algebra.subset_adjoin h) hα_adj
  obtain ⟨P_α, hP_α⟩ : α ∈ (MvPolynomial.aeval (R := ℂ) y).range := by
    rwa [← Algebra.adjoin_range_eq_range_aeval]
  have hα_hom : α ∈ Algebra.adjoin ℂ (Set.range fun j ↦ ιH (Sum.elim f_basis (rmExtNullForm ep) j) / ιH f₀) :=
    Algebra.adjoin_mono (by rintro _ (⟨k, rfl⟩ | ⟨a, rfl⟩); exacts [⟨Sum.inl k, rfl⟩, ⟨Sum.inr a, rfl⟩]) hα_adj
  obtain ⟨m₀, A₀, hA₀mem, hA₀⟩ := exists_form_of_mem_ratio_adjoin hf₀_mem hΛ'0
    (Sum.elim f_basis (rmExtNullForm ep)) (by rintro (k | a); exacts [hf_mem k, hθ_ext a]) hα_hom
  have hAα : ιH (A₀ * f₀) / ιH (f₀ ^ (m₀ + 1)) = α := by
    rw [RingHom.map_mul, hA₀, pow_succ, RingHom.map_mul, mul_div_mul_right _ _ hf₀L]
    exact mul_div_cancel_right₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (pow_ne_zero _ hΛ'0))
  have hAmem : A₀ * f₀ ∈ classicalSubgroupSubmodule (extThetaLevelGroup ep)
      (((m₀ + 1) * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ) :=
    classicalSubgroupSubmodule_natMul_mul_mem hA₀mem (by simpa only [one_mul] using hf₀_mem)
  have hR_ann (τ : HilbertHalfSpace F) (hτ : f₀.1 τ ≠ 0) :
      (R.map (MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ))).eval
        ((A₀ * f₀).1 τ / f₀.1 τ ^ (m₀ + 1)) = 0 :=
    eval_algDep_at_halfSpace hΛ'0 (by
        change Polynomial.eval₂ φ (ιH (A₀ * f₀) / ιH (f₀ ^ (m₀ + 1))) R = 0
        rw [hAα]; exact hRα) hτ
      (x := fun k ↦ (f_basis k).1 τ / f₀.1 τ) (fun k ↦ (div_mul_cancel₀ _ hτ).symm)
  let B_prim : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ := ∏ a, D a
  have hB_prim : B_prim ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦ (hDN a).1
  have hsep : ∀ τ₁ τ₂, f₀.1 τ₁ ≠ 0 → f₀.1 τ₂ ≠ 0 →
      MvPolynomial.eval (fun k ↦ (f_basis k).1 τ₁ / f₀.1 τ₁) (B_imm * B_prim * B_cusp) ≠ 0 →
      (fun k ↦ (f_basis k).1 τ₁ / f₀.1 τ₁) = (fun k ↦ (f_basis k).1 τ₂ / f₀.1 τ₂) →
      (A₀ * f₀).1 τ₁ / f₀.1 τ₁ ^ (m₀ + 1) = (A₀ * f₀).1 τ₂ / f₀.1 τ₂ ^ (m₀ + 1) →
      ∃ γ ∈ GammaPrincipal P 1 cl, γ • τ₁ = τ₂ := by
    intro τ₁ τ₂ h1 h2 hB hx hα
    have hB_pr : MvPolynomial.eval (fun k ↦ (f_basis k).1 τ₁ / f₀.1 τ₁) B_prim ≠ 0 := by
      simp only [map_mul, mul_ne_zero_iff] at hB; exact hB.1.2
    have hrat (a : ExtIndex ep) : (rmExtNullForm ep a).1 τ₁ / f₀.1 τ₁ =
        (rmExtNullForm ep a).1 τ₂ / f₀.1 τ₂ := by
      have hrel : φ (D a) * (ιH (rmExtNullForm ep a) / ιH (f₀ ^ 1)) =
          (N a).eval₂ φ (ιH (A₀ * f₀) / ιH (f₀ ^ (m₀ + 1))) := by
        rw [hAα, pow_one]; exact (hDN a).2
      have e1 := eval_ratio_relation_at_halfSpace hΛ'0 f_basis (rmExtNullForm ep a) (A₀ * f₀) 1
        (m₀ + 1) (D a) (N a) hrel h1
      have e2 := eval_ratio_relation_at_halfSpace hΛ'0 f_basis (rmExtNullForm ep a) (A₀ * f₀) 1
        (m₀ + 1) (D a) (N a) hrel h2
      dsimp only [f₀] at hx hα; rw [← hx, ← hα] at e2
      have hDa : MvPolynomial.eval (fun k ↦ (f_basis k).1 τ₁ / f₀.1 τ₁) (D a) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp (by simpa [B_prim, map_prod] using hB_pr) a (Finset.mem_univ a)
      dsimp only [f₀] at hDa
      simpa only [pow_one] using mul_left_cancel₀ hDa (e1.trans e2.symm)
    obtain ⟨-, γ, hγ, hγτ⟩ := exists_gammaPrincipal_one_smul_eq_of_rmLevelRatioForm_eq P cl X h1 h2
      fun c c' ↦ hrat (Sum.inr (Sum.inr (c, c')))
    exact ⟨γ⁻¹, inv_mem hγ, by rw [← hγτ, inv_smul_smul]⟩
  have hΓ₁G : extThetaLevelGroup ep ≤ GammaPrincipal P 1 cl := extThetaLevelGroup_le_one ep
  have : ((extThetaLevelGroup ep).subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex :=
    finiteIndex_extThetaLevelGroup_in_one ep
  obtain ⟨Γ₀, B_orb, hΓ₁Γ₀, hΓ₀G, hB_orb, hinvΓ₀, hlifts, hsep_Γ₀⟩ :=
    exists_ratioStabilizer_sheet_lifts_le_sep P cl (hasSubpolyGrowth_extThetaLevelGroup ep)
      hΓ₁G le_rfl (fun _ hg _ hγ ↦ conj_mem_extThetaLevelGroup ep hg hγ) hw (Nat.succ_pos _)
      hf₀_mem hΛ'0 hf_mem hno_common hx_indep hAmem hRpos R hRm rfl hRirr
      (B_imm * B_prim * B_cusp) (mul_ne_zero (mul_ne_zero hB_imm hB_prim) hB_cusp)
      (fun τ hτ _ ↦ hR_ann τ hτ)
      (fun τ hτ h ↦ himm τ hτ (by simp only [map_mul, mul_ne_zero_iff] at h; exact h.2.1.1))
      (fun τ₁ τ₂ h1 h2 hB hx hα ↦ hsep τ₁ τ₂ h1 h2
        (by simp only [map_mul, mul_ne_zero_iff] at hB ⊢; exact hB.2) hx hα)
      (fun δ hδ z hz x hx ↦ hcusp δ hδ z hz x (by simp only [map_mul, mul_ne_zero_iff] at hx; exact hx.2.2))
  exact ⟨{
    Λ', f₀, hf₀_eq := rfl, f_basis, hf_eq := fun _ ↦ rfl, hf₀_mem, hf₀_ne := hΛ'0,
    hf_mem, hno_common, hx_indep, m_prim := m₀ + 1, hm_prim := Nat.succ_pos _,
    A_prim := A₀ * f₀, hA_mem := hAmem, P_α,
    hP_α := by change MvPolynomial.eval₂ (algebraMap ℂ L) y P_α = _; rw [hAα]; exact hP_α,
    e_deg := R.natDegree, he_pos := hRpos, R, hR_monic := hRm, hR_deg := rfl, hR_irred := hRirr,
    D_prim := D, N_prim := N,
    hDN := fun a ↦ ⟨(hDN a).1, by rw [hAα]; exact (hDN a).2⟩,
    B_all := (B_imm * B_prim * B_cusp) * B_orb,
    hB_all := mul_ne_zero (mul_ne_zero (mul_ne_zero hB_imm hB_prim) hB_cusp) hB_orb,
    Γ₀, hΓ₁Γ₀, hΓ₀G, hR_ann, hinv := hinvΓ₀, hlifts, hsep_Γ₀ }⟩

end CuspRaysAndConcreteFamily

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
