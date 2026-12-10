module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.OrbitK1AbLift
public import Lib.HilbertModularForms.Silliman.Rationality.ComplexSheetSurjectivity
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.DimensionEq
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.HolomorphicRank
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.NullFiberCount
public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupAlgDep
public import TauCeti.RingTheory.NoetherNormalization
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ChartQExpInj
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ComplexQExpRepAux
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.OrbitK1AbGen
import Lib.HilbertModularForms.Silliman.Rationality.AugComplexModel
import Lib.HilbertModularForms.Silliman.Rationality.HolomorphicRootBranches
import Lib.HilbertModularForms.Silliman.Rationality.SheetedCoverConstruction
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Linear Noether Normalization and Exact Dimension `g` on `ComplexChartB` (`ComplexChartNoether`)

1. `exists_mul_eq_algMap_of_isIntegral`: any nonzero element of an integral extension of domains
   has a nonzero multiple in the base subring.
2. `NoetherBData` & `exists_noetherBData`: builds an `MvPolynomial (Fin [F : ℚ]) ℂ`-Noether
   normalization of `B_ℂ` represented by weight-`(4 * tb.w₁)` `GammaPrincipal P M_core c_star`
   modular forms `(N₀_Fn, tb.Δ₀_Fn)` with countable fibers on `{tb.Δ₀_Fn ≠ 0 ∧ Q_bden ≠ 0}`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing MvPolynomial
  NumberField NumberField.InfinitePlace Polynomial Topology TauCeti TauCeti.GlobalNumberFields
  TauCeti.HilbertModular Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
open scoped Classical Matrix nonZeroDivisors NumberField Polynomial TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section NoetherHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Every nonzero element of a domain integral over an injected subring `R` has a nonzero multiple
in the image of `R`. -/
theorem exists_mul_eq_algMap_of_isIntegral {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] (hfin : Algebra.IsIntegral R S) {b : S} (hb : b ≠ 0) :
    ∃ (c : S) (r : R), r ≠ 0 ∧ b * c = algebraMap R S r := by
  have _ : Nontrivial R := ⟨⟨(1 : R), (0 : R), fun h10 ↦ one_ne_zero (α := S)
    ((map_one (algebraMap R S)).symm.trans ((congrArg (algebraMap R S) h10).trans (map_zero _)))⟩⟩
  obtain ⟨P, hPm, hPb⟩ := hfin.isIntegral b
  obtain ⟨Q, hQ_eq, hQ_dvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hPm.ne_zero 0
  rw [map_zero, sub_zero] at hQ_eq hQ_dvd
  have hQb : Polynomial.aeval b Q = 0 := by
    rw [Polynomial.aeval_def]; have h1 := hPb
    rw [hQ_eq, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hb)
  have hev := congrArg (Polynomial.aeval b) (show Q = Polynomial.C (Q.coeff 0) + Polynomial.X * Q.divX by
    rw [add_comm, Polynomial.X_mul_divX_add])
  rw [hQb, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hev
  refine ⟨-(Polynomial.aeval b Q.divX), Q.coeff 0, fun h0 ↦ hQ_dvd (Polynomial.X_dvd_iff.mpr h0), sub_eq_zero.mp ?_⟩
  rw [show b * (-Polynomial.aeval b Q.divX) - algebraMap R S (Q.coeff 0) =
    -(algebraMap R S (Q.coeff 0) + b * Polynomial.aeval b Q.divX) by ring, ← hev, neg_zero]

lemma hasSubpolyGrowth_gammaPrincipal (P : PolarizationData F) (M : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : HasSubpolyGrowth (GammaPrincipal P M c) := by
  have _ : ((GammaPrincipal P M c).subgroupOf (GammaPrincipal P M c)).FiniteIndex :=
    ⟨by rw [Subgroup.subgroupOf_self]; simp⟩
  exact hasSubpolyGrowth_of_commutator_le P M c le_rfl (fun g hg h hh ↦ (GammaPrincipal P M c).mul_mem
    ((GammaPrincipal P M c).mul_mem ((GammaPrincipal P M c).mul_mem hg hh) (inv_mem hg)) (inv_mem hh)) le_rfl

lemma card_infinitePlace_eq_finrank_q : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
  have hc0 := NumberField.IsTotallyReal.nrComplexPlaces_eq_zero F
  have hr : NumberField.InfinitePlace.nrRealPlaces F = Fintype.card (InfinitePlace F) := by
    rw [NumberField.InfinitePlace.nrRealPlaces]; exact Fintype.card_of_subtype _ fun w ↦ by simp [IsTotallyReal.isReal w]
  omega

/-- Linear Noether normalization data of exact dimension `[F : ℚ]` on an abstract `ℂ`-domain `B_ℂ`,
represented by weight-`4 * tb.w₁` `GammaPrincipal P M_core c_star`-modular forms. -/
structure NoetherBData (P : PolarizationData F) {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    (B_ℂ : Type) [CommRing B_ℂ] [IsDomain B_ℂ] [Algebra ℂ B_ℂ]
    (qExpB : B_ℂ →+* FormalQSeries F M ℂ) (tb : ThetaRatioBData P M M_core c_star B_ℂ qExpB) where
  ι_poly : MvPolynomial (Fin (Module.finrank ℚ F)) ℂ →ₐ[ℂ] B_ℂ
  hι_inj : Function.Injective ι_poly
  hfin_poly : letI : Algebra (MvPolynomial (Fin (Module.finrank ℚ F)) ℂ) B_ℂ := ι_poly.toRingHom.toAlgebra
    Module.Finite (MvPolynomial (Fin (Module.finrank ℚ F)) ℂ) B_ℂ
  N₀_S : Fin (Module.finrank ℚ F) → FormalQSeries F M ℂ
  N₀_Fn : Fin (Module.finrank ℚ F) → HilbertHalfSpace F → ℂ
  hN₀_conv : ∀ i, IsConvergentQSeries (N₀_S i) (N₀_Fn i)
  hN₀_mod : ∀ i, ClassicalModularForm (GammaPrincipal P M_core c_star) (4 * tb.w₁ : ℤ) (N₀_Fn i)
  hqExp_noeth : ∀ i, qExpB (ι_poly (MvPolynomial.X i)) * tb.Δ₀_S = N₀_S i
  hη₀_coord : ∀ τ (hτ : tb.Δ₀_Fn τ ≠ 0) i, tb.η₀ τ hτ (ι_poly (MvPolynomial.X i)) = N₀_Fn i τ / tb.Δ₀_Fn τ
  Q_bden : MvPolynomial (Fin (Module.finrank ℚ F)) ℂ
  hQ_bden_ne : Q_bden ≠ 0
  hfib_N₀ : ∀ c : Fin (Module.finrank ℚ F) → ℂ, {z : Fin (Fintype.card (InfinitePlace F)) → ℂ |
    z ∈ halfSpaceFinSet F ∧ tb.Δ₀_Fn (halfSpaceOfFin z) ≠ 0 ∧
    MvPolynomial.eval (fun i ↦ N₀_Fn i (halfSpaceOfFin z) / tb.Δ₀_Fn (halfSpaceOfFin z)) Q_bden ≠ 0 ∧
    (fun i ↦ N₀_Fn i (halfSpaceOfFin z) / tb.Δ₀_Fn (halfSpaceOfFin z)) = c}.Countable

private lemma mem_classicalSubgroupSubmodule_of_mod {Γ : Subgroup (GL (Fin 2) F)} {k : ℤ}
    {f : HolomorphicHalfSpaceRing F} (hf : ClassicalModularForm Γ k f.1) :
    f ∈ classicalSubgroupSubmodule Γ k :=
  mem_classicalSubgroupSubmodule_iff.mpr (mem_classicalSubgroupForms_iff.mpr ⟨hf.2.1, hf.1, hf.2.2⟩)

private lemma isConvergentQSeries_linearComb {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {n : ℕ} (c : Fin n → ℂ) (S : Fin n → FormalQSeries F M ℂ)
    (Fn : Fin n → HilbertHalfSpace F → ℂ) (hS : ∀ k, IsConvergentQSeries (S k) (Fn k)) :
    IsConvergentQSeries (∑ k : Fin n, FormalQSeries.constHom (c k) * S k)
      (fun τ ↦ ∑ k : Fin n, c k * Fn k τ) := by
  classical
  have hsum : ∀ s : Finset (Fin n), IsConvergentQSeries (∑ k ∈ s, FormalQSeries.constHom (c k) * S k)
      (fun τ ↦ ∑ k ∈ s, c k * Fn k τ) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simpa using isConvergentQSeries_constHom (M := M) (0 : ℂ)
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact isConvergentQSeries_add
        (hasSum_formalQSeries_mul (isConvergentQSeries_constHom (c a)) (hS a)) ih
  exact hsum Finset.univ

private lemma classicalModularForm_linearComb {Γ : Subgroup (GL (Fin 2) F)} {w : ℤ} {n : ℕ}
    (c : Fin n → ℂ) (Fn : Fin n → HilbertHalfSpace F → ℂ) (hFn : ∀ k, ClassicalModularForm Γ w (Fn k)) :
    ClassicalModularForm Γ w (fun τ ↦ ∑ k : Fin n, c k * Fn k τ) := by
  classical
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  have hmem : ∀ s : Finset (Fin n), ∃ f : HolomorphicHalfSpaceRing F,
      f ∈ classicalSubgroupSubmodule Γ w ∧ (f : HilbertHalfSpace F → ℂ) = fun τ ↦ ∑ k ∈ s, c k * Fn k τ := by
    intro s; induction s using Finset.induction with
    | empty => exact ⟨0, Submodule.zero_mem _, by ext τ; simp⟩
    | @insert a s ha ih =>
      rcases ih with ⟨g, hg_mem, hg_eq⟩
      refine ⟨c a • (⟨Fn a, (hFn a).1⟩ : HolomorphicHalfSpaceRing F) + g,
        Submodule.add_mem _ (Submodule.smul_mem _ (c a) (mem_classicalSubgroupSubmodule_of_mod (hFn a))) hg_mem,
        funext fun τ ↦ by simp [Finset.sum_insert ha, hg_eq, smul_eq_mul]⟩
  rcases hmem Finset.univ with ⟨f, hf_mem, hf_eq⟩
  have hsf := mem_classicalSubgroupForms_iff.mp (mem_classicalSubgroupSubmodule_iff.mp hf_mem)
  rw [← hf_eq]; exact ⟨hsf.2.1, hsf.1, hsf.2.2⟩

private lemma noetherB_algIndep {P : PolarizationData F} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    {B_ℂ : Type} [CommRing B_ℂ] [IsDomain B_ℂ] [Algebra ℂ B_ℂ]
    {qExpB : B_ℂ →+* FormalQSeries F M ℂ} (hqExpB_inj : Function.Injective qExpB)
    (hqExpB_alg : ∀ c : ℂ, qExpB (algebraMap ℂ B_ℂ c) = FormalQSeries.constHom c)
    (tb : ThetaRatioBData P M M_core c_star B_ℂ qExpB)
    {d : ℕ} {C_mat : Fin d → Fin tb.N_gen → ℂ}
    (hιd_inj : Function.Injective (MvPolynomial.aeval (R := ℂ) fun i ↦ ∑ k, C_mat i k • tb.x_gen k)) :
    let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
    let yN₀_Fn (i : Fin d) (τ : HilbertHalfSpace F) := ∑ k : Fin tb.N_gen, C_mat i k * tb.N'_Fn k τ
    let Δ_form : HolomorphicHalfSpaceRing F := ⟨tb.Δ₀_Fn, tb.hΔ₀_mod.1⟩
    let yN_form (i : Fin d) : HolomorphicHalfSpaceRing F :=
      ⟨yN₀_Fn i, (classicalModularForm_linearComb (C_mat i) tb.N'_Fn tb.hN'_mod).1⟩
    Function.Injective (MvPolynomial.aeval (R := ℂ) (fun i : Fin d ↦
      algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) (yN_form i) /
        algebraMap (HolomorphicHalfSpaceRing F) _ Δ_form)) := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let y_d : Fin d → B_ℂ := fun i ↦ ∑ k, C_mat i k • tb.x_gen k
  let ι_d : MvPolynomial (Fin d) ℂ →ₐ[ℂ] B_ℂ := MvPolynomial.aeval y_d
  let yN₀_S (i : Fin d) : FormalQSeries F M ℂ :=
    ∑ k : Fin tb.N_gen, FormalQSeries.constHom (C_mat i k) * tb.N'_S k
  let yN₀_Fn (i : Fin d) : HilbertHalfSpace F → ℂ := fun τ ↦ ∑ k : Fin tb.N_gen, C_mat i k * tb.N'_Fn k τ
  have hyN₀_conv (i : Fin d) : IsConvergentQSeries (yN₀_S i) (yN₀_Fn i) :=
    isConvergentQSeries_linearComb (C_mat i) tb.N'_S tb.N'_Fn tb.hN'_conv
  have hqExp_d (i : Fin d) : qExpB (y_d i) * tb.Δ₀_S = yN₀_S i := by
    dsimp only [y_d, yN₀_S]; rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Algebra.smul_def, map_mul, hqExpB_alg, mul_assoc, tb.hqExp_gen k]
  let Δ_form : HolomorphicHalfSpaceRing F := ⟨tb.Δ₀_Fn, tb.hΔ₀_mod.1⟩
  have hΔ_form_ne : Δ_form ≠ 0 := fun h0 ↦ tb.hΔ₀_ne (congrArg Subtype.val h0)
  let yN_form (i : Fin d) : HolomorphicHalfSpaceRing F :=
    ⟨yN₀_Fn i, (classicalModularForm_linearComb (C_mat i) tb.N'_Fn tb.hN'_mod).1⟩
  rw [← algebraicIndependent_iff_injective_aeval, algebraicIndependent_iff_injective_aeval]
  refine (RingHom.injective_iff_ker_eq_bot _).mpr <| (RingHom.ker_eq_bot_iff_eq_zero _).mpr fun Q hQ ↦ ?_
  obtain ⟨num, hnum_alg, hnum_ev⟩ := mvPoly_clear_denom_eval_halfSpace Q Δ_form yN_form
    hΔ_form_ne Q.totalDegree le_rfl
  have hnum_zero : num = 0 := by
    change MvPolynomial.eval₂Hom (algebraMap ℂ _) _ Q = 0 at hQ
    rw [hQ, zero_mul] at hnum_alg
    exact IsFractionRing.injective (HolomorphicHalfSpaceRing F) _ (hnum_alg.trans (map_zero _).symm)
  let H_S := homogEval (FormalQSeries.constHom : ℂ →+* FormalQSeries F M ℂ)
    Q.totalDegree tb.Δ₀_S yN₀_S Q
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀, tb.Δ₀_Fn τ₀ ≠ 0 := by by_contra! hall; exact tb.hΔ₀_ne (funext hall)
  have h_nhd : ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
      homogEval (RingHom.id ℂ) Q.totalDegree (tb.Δ₀_Fn (fun w ↦ UpperHalfPlane.ofComplex (z w)))
        (fun i ↦ yN₀_Fn i (fun w ↦ UpperHalfPlane.ofComplex (z w))) Q = 0 := by
    have hτ₀' : tb.Δ₀_Fn (fun w ↦ UpperHalfPlane.ofComplex (τ₀ w : ℂ)) ≠ 0 := by
      simpa [funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₀ w).im_pos] using hτ₀
    filter_upwards [(tb.hΔ₀_mod.1.continuousOn.continuousAt
      (isOpen_halfSpaceSet.mem_nhds (fun w ↦ (τ₀ w).im_pos))).eventually_ne hτ₀'] with z hz
    let τ' := fun w ↦ UpperHalfPlane.ofComplex (z w)
    have h1 := homogEval_eq_pow_mul_eval₂ (RingHom.id ℂ) hz (fun i ↦ yN₀_Fn i τ') (Q := Q) le_rfl
    have h2 := hnum_ev τ' (fun i ↦ yN₀_Fn i τ' / tb.Δ₀_Fn τ') hz fun i ↦ (div_mul_cancel₀ _ hz).symm
    rw [hnum_zero] at h2; change _ = _ ^ _ * MvPolynomial.eval _ Q at h1
    rw [h1, mul_right_cancel₀ (pow_ne_zero _ hz) (h2.symm.trans (zero_mul _).symm), mul_zero]
  have hHS0 : H_S = 0 := formalQSeries_eq_zero_of_isConvergentQSeries_nhd
    (fun _ _ h ↦ h : Function.Injective (RingHom.id ℂ))
    (by rw [show TateCuspData.mapFormalQSeries (RingHom.id ℂ) H_S = H_S from by ext ν; rfl]
        exact isConvergentQSeries_homogEval_constHom Q.totalDegree tb.hΔ₀_conv hyN₀_conv Q) h_nhd
  have hcl := cleared_aeval_eq_homogEval hqExpB_alg hqExp_d Q
  change _ = H_S at hcl; rw [hHS0] at hcl
  let _ : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
  have hq0 : qExpB (ι_d Q) = 0 := (mul_eq_zero.mp hcl).resolve_left (pow_ne_zero _ tb.hΔ₀_Sne)
  exact hιd_inj (hqExpB_inj (hq0.trans (map_zero qExpB).symm))

private lemma noetherB_hfib_d {P : PolarizationData F} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    {B_ℂ : Type} [CommRing B_ℂ] [IsDomain B_ℂ] [Algebra ℂ B_ℂ]
    {qExpB : B_ℂ →+* FormalQSeries F M ℂ} (tb : ThetaRatioBData P M M_core c_star B_ℂ qExpB)
    {d : ℕ} {C_mat : Fin d → Fin tb.N_gen → ℂ}
    (hιd_int : let _ : Algebra (MvPolynomial (Fin d) ℂ) B_ℂ :=
        (MvPolynomial.aeval fun i ↦ ∑ k, C_mat i k • tb.x_gen k).toAlgebra
      Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) B_ℂ)
    {ι_b : Type} [Fintype ι_b] (b_den : ι_b → B_ℂ) (Q_bden_d : MvPolynomial (Fin d) ℂ) (c_bden : B_ℂ)
    (hb_den_mul : (∏ fg, b_den fg) * c_bden =
      MvPolynomial.aeval (fun i ↦ ∑ k, C_mat i k • tb.x_gen k) Q_bden_d)
    (hsep : ∀ τ₁ τ₂ (hτ₁ : tb.Δ₀_Fn τ₁ ≠ 0) (hτ₂ : tb.Δ₀_Fn τ₂ ≠ 0),
      (∀ fg, tb.η₀ τ₁ hτ₁ (b_den fg) ≠ 0) →
      (∀ k, tb.η₀ τ₁ hτ₁ (tb.x_gen k) = tb.η₀ τ₂ hτ₂ (tb.x_gen k)) →
      ∃ γ ∈ GammaPrincipal P 1 c_star, γ • τ₁ = τ₂) (c : Fin d → ℂ) :
    let yN₀_Fn (i : Fin d) (τ : HilbertHalfSpace F) := ∑ k : Fin tb.N_gen, C_mat i k * tb.N'_Fn k τ
    {z : Fin (Fintype.card (InfinitePlace F)) → ℂ |
      z ∈ halfSpaceFinSet F ∧ tb.Δ₀_Fn (halfSpaceOfFin z) ≠ 0 ∧
      MvPolynomial.eval (fun i ↦ yN₀_Fn i (halfSpaceOfFin z) / tb.Δ₀_Fn (halfSpaceOfFin z)) Q_bden_d ≠ 0 ∧
      (fun i ↦ yN₀_Fn i (halfSpaceOfFin z) / tb.Δ₀_Fn (halfSpaceOfFin z)) = c}.Countable := by
  let y_d : Fin d → B_ℂ := fun i ↦ ∑ k, C_mat i k • tb.x_gen k
  let ι_d : MvPolynomial (Fin d) ℂ →ₐ[ℂ] B_ℂ := MvPolynomial.aeval y_d
  let _ : Algebra (MvPolynomial (Fin d) ℂ) B_ℂ := ι_d.toAlgebra
  let yN₀_Fn (i : Fin d) (τ : HilbertHalfSpace F) := ∑ k : Fin tb.N_gen, C_mat i k * tb.N'_Fn k τ
  have hη_d (τ) (hτ : tb.Δ₀_Fn τ ≠ 0) (i : Fin d) :
      tb.η₀ τ hτ (ι_d (MvPolynomial.X i)) = yN₀_Fn i τ / tb.Δ₀_Fn τ := by
    rw [MvPolynomial.aeval_X]; dsimp only [y_d, yN₀_Fn]; rw [map_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Algebra.smul_def, tb.hη₀_gen τ hτ k, mul_div_assoc]
  choose P_k hP_k_m hP_k_ev using fun k : Fin tb.N_gen ↦ hιd_int.isIntegral (tb.x_gen k)
  let V : Set (Fin tb.N_gen → ℂ) := Set.pi Set.univ fun k ↦ {y : ℂ | ((P_k k).map (MvPolynomial.eval c)).IsRoot y}
  have hV : V.Finite := Set.Finite.pi fun k ↦ Polynomial.finite_setOfPred_isRoot ((hP_k_m k).map _).ne_zero
  let Sμ (μ : Fin tb.N_gen → ℂ) : Set (Fin (Fintype.card (InfinitePlace F)) → ℂ) :=
    {z | z ∈ halfSpaceFinSet F ∧ ∃ hτ : tb.Δ₀_Fn (halfSpaceOfFin z) ≠ 0,
      MvPolynomial.eval (fun i ↦ yN₀_Fn i (halfSpaceOfFin z) / tb.Δ₀_Fn (halfSpaceOfFin z)) Q_bden_d ≠ 0 ∧
      ∀ k, tb.η₀ (halfSpaceOfFin z) hτ (tb.x_gen k) = μ k}
  have hSμ (μ : Fin tb.N_gen → ℂ) : (Sμ μ).Countable := by
    by_cases hne : (Sμ μ).Nonempty
    · obtain ⟨z₁, _, hτ₁, hQ₁, hμ₁⟩ := hne
      let τ₁ := halfSpaceOfFin z₁
      have hb_den₁ (fg) : tb.η₀ τ₁ hτ₁ (b_den fg) ≠ 0 := fun h0 ↦ hQ₁ <| by
        have hmul : tb.η₀ τ₁ hτ₁ ((∏ fg, b_den fg) * c_bden) = 0 := by
          rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ fg) h0, zero_mul]
        rw [hb_den_mul] at hmul
        have hc : (tb.η₀ τ₁ hτ₁).comp ι_d = MvPolynomial.aeval (fun i ↦ yN₀_Fn i τ₁ / tb.Δ₀_Fn τ₁) :=
          MvPolynomial.algHom_ext fun i ↦ by simpa [MvPolynomial.aeval_X] using hη_d τ₁ hτ₁ i
        rwa [← AlgHom.comp_apply, hc] at hmul
      refine ((countable_gl_orbit τ₁).image finOfHalfSpace).mono fun z₂ ⟨hz₂_m, hτ₂, _, hμ₂⟩ ↦ ?_
      obtain ⟨γ, _, hγτ⟩ := hsep τ₁ (halfSpaceOfFin z₂) hτ₁ hτ₂ hb_den₁ fun k ↦ (hμ₁ k).trans (hμ₂ k).symm
      exact ⟨halfSpaceOfFin z₂, ⟨γ⁻¹, by rw [← hγτ, inv_smul_smul]⟩, finOfHalfSpace_halfSpaceOfFin hz₂_m⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.countable_empty
  refine (hV.countable.biUnion fun μ _ ↦ hSμ μ).mono fun z ⟨hz_m, hτ, hQ, hzc⟩ ↦ ?_
  refine Set.mem_biUnion (x := fun k ↦ tb.η₀ (halfSpaceOfFin z) hτ (tb.x_gen k))
    (fun k _ ↦ ?_) ⟨hz_m, hτ, hQ, fun _ ↦ rfl⟩
  have hc : (tb.η₀ (halfSpaceOfFin z) hτ).comp ι_d = MvPolynomial.aeval c :=
    MvPolynomial.algHom_ext fun i ↦ by
      have hi := hη_d (halfSpaceOfFin z) hτ i; rw [congrFun hzc i] at hi; simpa [MvPolynomial.aeval_X] using hi
  have h0 := congrArg (tb.η₀ (halfSpaceOfFin z) hτ) (hP_k_ev k)
  change (tb.η₀ (halfSpaceOfFin z) hτ : B_ℂ →+* ℂ)
    ((P_k k).eval₂ ι_d.toRingHom (tb.x_gen k)) = (tb.η₀ (halfSpaceOfFin z) hτ) 0 at h0
  have hrc : (tb.η₀ (halfSpaceOfFin z) hτ : B_ℂ →+* ℂ).comp ι_d.toRingHom =
      (MvPolynomial.aeval c : MvPolynomial (Fin d) ℂ →ₐ[ℂ] ℂ).toRingHom :=
    RingHom.ext fun x ↦ by simpa using congrArg (fun f : MvPolynomial (Fin d) ℂ →ₐ[ℂ] ℂ ↦ f x) hc
  rw [Polynomial.hom_eval₂, hrc, map_zero, ← Polynomial.eval_map] at h0; exact h0

private theorem exists_noetherBData_abstract {P : PolarizationData F} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    (B_ℂ : Type) [CommRing B_ℂ] [IsDomain B_ℂ] [Algebra ℂ B_ℂ]
    (qExpB : B_ℂ →+* FormalQSeries F M ℂ) (hqExpB_inj : Function.Injective qExpB)
    (hqExpB_alg : ∀ c : ℂ, qExpB (algebraMap ℂ B_ℂ c) = FormalQSeries.constHom c)
    (tb : ThetaRatioBData P M M_core c_star B_ℂ qExpB)
    {ι_b : Type} [Fintype ι_b] (b_den : ι_b → B_ℂ) (hb_den_ne : ∀ fg, b_den fg ≠ 0)
    (hsep : ∀ τ₁ τ₂ (hτ₁ : tb.Δ₀_Fn τ₁ ≠ 0) (hτ₂ : tb.Δ₀_Fn τ₂ ≠ 0),
      (∀ fg, tb.η₀ τ₁ hτ₁ (b_den fg) ≠ 0) →
      (∀ k, tb.η₀ τ₁ hτ₁ (tb.x_gen k) = tb.η₀ τ₂ hτ₂ (tb.x_gen k)) →
      ∃ γ ∈ GammaPrincipal P 1 c_star, γ • τ₁ = τ₂) :
    Nonempty (NoetherBData P B_ℂ qExpB tb) := by
  let Γ_core := GammaPrincipal P M_core c_star
  obtain ⟨d, _, C_mat, hy_indep, hy_fin, _⟩ :=
    TauCeti.exists_linear_normalization (k := ℂ) tb.x_gen tb.hx_adjoin
  let y_d : Fin d → B_ℂ := fun i ↦ ∑ k, C_mat i k • tb.x_gen k
  let ι_d : MvPolynomial (Fin d) ℂ →ₐ[ℂ] B_ℂ := MvPolynomial.aeval y_d
  have hιd_inj : Function.Injective ι_d := algebraicIndependent_iff_injective_aeval.mp hy_indep
  let _ : Algebra (MvPolynomial (Fin d) ℂ) B_ℂ := ι_d.toAlgebra
  have hιd_fin : Module.Finite (MvPolynomial (Fin d) ℂ) B_ℂ := hy_fin
  let _ : Module.Finite (MvPolynomial (Fin d) ℂ) B_ℂ := hy_fin
  have hιd_int : Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) B_ℂ := Algebra.IsIntegral.of_finite _ _
  let yN₀_S (i : Fin d) : FormalQSeries F M ℂ :=
    ∑ k : Fin tb.N_gen, FormalQSeries.constHom (C_mat i k) * tb.N'_S k
  let yN₀_Fn (i : Fin d) : HilbertHalfSpace F → ℂ := fun τ ↦ ∑ k : Fin tb.N_gen, C_mat i k * tb.N'_Fn k τ
  have hyN₀_conv (i : Fin d) := isConvergentQSeries_linearComb (C_mat i) tb.N'_S tb.N'_Fn tb.hN'_conv
  have hyN₀_mod (i : Fin d) : ClassicalModularForm Γ_core ((4 * tb.w₁ : ℕ) : ℤ) (yN₀_Fn i) :=
    classicalModularForm_linearComb (C_mat i) tb.N'_Fn tb.hN'_mod
  have hqExp_d (i : Fin d) : qExpB (y_d i) * tb.Δ₀_S = yN₀_S i := by
    dsimp only [y_d, yN₀_S]; rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Algebra.smul_def, map_mul, hqExpB_alg, mul_assoc, tb.hqExp_gen k]
  have hη_d (τ) (hτ : tb.Δ₀_Fn τ ≠ 0) (i : Fin d) :
      tb.η₀ τ hτ (ι_d (MvPolynomial.X i)) = yN₀_Fn i τ / tb.Δ₀_Fn τ := by
    rw [MvPolynomial.aeval_X]; dsimp only [y_d, yN₀_Fn]; rw [map_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Algebra.smul_def, tb.hη₀_gen τ hτ k, mul_div_assoc]
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let Δ_form : HolomorphicHalfSpaceRing F := ⟨tb.Δ₀_Fn, tb.hΔ₀_mod.1⟩
  have hΔ_form_ne : Δ_form ≠ 0 := fun h0 ↦ tb.hΔ₀_ne (congrArg Subtype.val h0)
  let yN_form (i : Fin d) : HolomorphicHalfSpaceRing F := ⟨yN₀_Fn i, (hyN₀_mod i).1⟩
  have hyN_ind := noetherB_algIndep hqExpB_inj hqExpB_alg tb hιd_inj
  have hd_le_g : d ≤ Fintype.card (InfinitePlace F) :=
    card_le_of_algIndep_classicalSubgroup (hasSubpolyGrowth_gammaPrincipal P M_core c_star)
      (Nat.mul_pos (by decide) tb.hw₁) Δ_form (mem_classicalSubgroupSubmodule_of_mod tb.hΔ₀_mod)
      hΔ_form_ne yN_form (fun i ↦ mem_classicalSubgroupSubmodule_of_mod (hyN₀_mod i)) hyN_ind
  obtain ⟨c_bden, Q_bden_d, hQ_bden_d_ne, hb_den_mul⟩ :=
    exists_mul_eq_algMap_of_isIntegral hιd_int (Finset.prod_ne_zero_iff.mpr fun fg _ ↦ hb_den_ne fg)
  have hfib_d := noetherB_hfib_d tb hιd_int b_den Q_bden_d c_bden hb_den_mul hsep
  have hg_le_d : Fintype.card (InfinitePlace F) ≤ d := by
    by_contra hlt; rw [not_le] at hlt
    obtain ⟨hU₀, hφ₀⟩ := isOpen_and_differentiableOn_ratio Δ_form yN_form
    let U_open : Set (Fin (Fintype.card (InfinitePlace F)) → ℂ) :=
      {z | z ∈ halfSpaceFinSet F ∧ tb.Δ₀_Fn (halfSpaceOfFin z) ≠ 0} ∩
        ((fun x ↦ MvPolynomial.eval x Q_bden_d) ∘
          fun z i ↦ yN₀_Fn i (halfSpaceOfFin z) / tb.Δ₀_Fn (halfSpaceOfFin z)) ⁻¹' {y : ℂ | y ≠ 0}
    have hU_open : IsOpen U_open :=
      ((mvPoly_eval_contDiff Q_bden_d).continuous.comp_continuousOn hφ₀.continuousOn).isOpen_inter_preimage
        hU₀ (isOpen_ne : IsOpen {y : ℂ | y ≠ 0})
    obtain ⟨τ₀, hτ₀, hQ₀⟩ := exists_eval_ne_zero_of_algIndep hΔ_form_ne hyN_ind hQ_bden_d_ne
    obtain ⟨c, hc⟩ := exists_not_countable_fiber_of_lt hlt hU_open
      ⟨finOfHalfSpace τ₀, ⟨⟨finOfHalfSpace_mem τ₀, by simpa [halfSpaceOfFin_finOfHalfSpace] using hτ₀⟩,
        by simpa [halfSpaceOfFin_finOfHalfSpace] using hQ₀⟩⟩ (hφ₀.mono fun _ h ↦ h.1)
    refine hc ((hfib_d c).mono fun z hz ↦ ?_); exact ⟨hz.1.1.1, hz.1.1.2, hz.1.2, hz.2⟩
  have hd_eq : d = Module.finrank ℚ F := (le_antisymm hd_le_g hg_le_d).trans card_infinitePlace_eq_finrank_q
  let e_fin : Fin (Module.finrank ℚ F) ≃ Fin d := finCongr hd_eq.symm
  let ι_poly : MvPolynomial (Fin (Module.finrank ℚ F)) ℂ →ₐ[ℂ] B_ℂ := ι_d.comp (MvPolynomial.rename e_fin)
  let _ : Algebra (MvPolynomial (Fin (Module.finrank ℚ F)) ℂ) B_ℂ := ι_poly.toRingHom.toAlgebra
  have hfin_poly : Module.Finite (MvPolynomial (Fin (Module.finrank ℚ F)) ℂ) B_ℂ :=
    RingHom.finite_algebraMap.mp ((RingHom.finite_algebraMap.mpr hιd_fin).comp
      (RingHom.Finite.of_surjective _ (MvPolynomial.renameEquiv ℂ e_fin).toRingEquiv.surjective))
  refine ⟨{
    ι_poly := ι_poly
    hι_inj := hιd_inj.comp (MvPolynomial.rename_injective e_fin e_fin.injective)
    hfin_poly := hfin_poly
    N₀_S := fun i ↦ yN₀_S (e_fin i)
    N₀_Fn := fun i ↦ yN₀_Fn (e_fin i)
    hN₀_conv := fun i ↦ hyN₀_conv (e_fin i)
    hN₀_mod := fun i ↦ hyN₀_mod (e_fin i)
    hqExp_noeth := fun i ↦ by
      change qExpB (ι_d (MvPolynomial.rename e_fin (MvPolynomial.X i))) * tb.Δ₀_S = _
      rw [MvPolynomial.rename_X, MvPolynomial.aeval_X]; exact hqExp_d (e_fin i)
    hη₀_coord := fun τ hτ i ↦ by
      change tb.η₀ τ hτ (ι_d (MvPolynomial.rename e_fin (MvPolynomial.X i))) = _
      rw [MvPolynomial.rename_X]; exact hη_d τ hτ (e_fin i)
    Q_bden := MvPolynomial.rename e_fin.symm Q_bden_d
    hQ_bden_ne := (map_ne_zero_iff _ (MvPolynomial.rename_injective _ e_fin.symm.injective)).mpr hQ_bden_d_ne
    hfib_N₀ := fun c ↦ by refine (hfib_d (c ∘ e_fin.symm)).mono fun z hz ↦ ?_; exact ⟨hz.1, hz.2.1,
      by have h := hz.2.2.1; rw [MvPolynomial.eval_rename] at h
         simpa [yN₀_Fn, Function.comp_def, e_fin] using h,
      funext fun j ↦ by simpa [e_fin] using congrFun hz.2.2.2 (e_fin.symm j)⟩ }⟩
theorem exists_noetherBData {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux]
    {hpm : ¬ p ∣ m_aux} (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G) [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)]
    {M_core : (Ideal (𝓞 F))⁰} (mf : OrbitK1ModFormData U 𝔫 (orbitBaseClass 𝔫 o)
      (yOrbUnrStdTwistedQExp_comp U 𝔫 o j hpr).qd.ch (yOrbUnrStdCuspParams U 𝔫 o j)
      M_core (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
    (φ : FractionRing U.S.OUnr →+* ℂ) (hφ : (complexOUnrHom U φ).comp U.S.toUnr = U.G.ιO) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    let D := canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr
    letI : Algebra U.S.OUnr ℂ := (complexOUnrHom U φ).toAlgebra
    letI : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
    letI : IsDomain (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) := (chartB_instances U hg 𝔫 o D φ).1
    ∀ tb : ThetaRatioBData P D.M_hi M_core (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)
      (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) (chartQSeriesHomℂ D φ),
      (∀ τ, tb.Δ₀_Fn τ ≠ 0 → ∀ fg, mf.denFn (.ab j fg) τ ≠ 0) →
      Nonempty (NoetherBData P (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) (chartQSeriesHomℂ D φ) tb) := by
  intro D tb hΔ_den
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : Algebra U.S.OUnr ℂ := (complexOUnrHom U φ).toAlgebra
  let _ : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
  let _ : IsDomain (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) := (chartB_instances U hg 𝔫 o D φ).1
  choose b_num b_den hb_den_ne hcleared using fun fg ↦ abGen_exists_b_num_den U hg 𝔫 o j hpr mf φ hφ fg
  exact exists_noetherBData_abstract (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) (chartQSeriesHomℂ D φ)
    (fun _ _ hab ↦ chartQExpℂ_injective D φ D.genericChartHom_injective (Subtype.ext (Subtype.ext hab)))
    (fun c ↦ by
      change (chartQExpℂ D φ (algebraMap ℂ (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) c)).1.1 = _
      exact congrArg (fun x ↦ x.1.1) (chartQExpℂ_algebraMap D φ c))
    tb b_den hb_den_ne fun τ₁ τ₂ hτ₁ hτ₂ hb₁ hη ↦ exists_gammaPrincipal_one_of_eta0_eq_ab U hg 𝔫 o j hpr mf φ
      tb b_num b_den hcleared hτ₁ hτ₂ hb₁ (hΔ_den τ₁ hτ₁) (hΔ_den τ₂ hτ₂) (AlgHom.ext fun b ↦ by
        have hb : b ∈ Algebra.adjoin ℂ (Set.range tb.x_gen) := tb.hx_adjoin ▸ Algebra.mem_top
        induction hb using Algebra.adjoin_induction with
        | mem _ h => rcases h with ⟨k, rfl⟩; exact hη k
        | algebraMap r => exact (AlgHom.commutes _ r).trans (AlgHom.commutes _ r).symm
        | add _ _ _ _ ha hb => simp [map_add, ha, hb] | mul _ _ _ _ ha hb => simp [map_mul, ha, hb])
end NoetherHelpers
end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
