module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CanonicalFactorHodgeIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ComplexMinorEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ExactCuspMinorVoronoi
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ExactNormRatioAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.StabMinorAux
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Ring

/-!
# Scalar Comparison and Lattice Helpers for `QExpPrincipleCusp`

1. `factorCrossScalar`, `factorCrossSign`, `factorCross_const_ne_zero`: exact sign `s_j : ℤˣ`
   relating `factorCrossMat P p 𝔫 o j` and `orbitElem U.G 𝔫 c₀ j.1 j.2`.
2. `rmSlash1MinorFn_factorCross_mul_eq` and `factorCross_scalar_mul_eq_evenCusp`:
   `((detNormFactor 1 γ_j)⁻¹ * rmSlash1MinorFn (γ_j * g_q) m τ) * K =
    (evenCuspDlogConst P c_j γ' s_sign)⁻¹ * rmSlash1MinorFn γ' m τ`.
3. `isConvergentQSeries_of_formalQSeriesOfLe`, `formalQSeriesOfLe_ne_zero'`,
   `mapFormalQSeries_ne_zero`.
4. `eventually_landsIn_rmThetaOpen_factorCross`: eventual nonvanishing of `θ₀` along `γ_j • (g_q • τ)`.
-/

@[expose] public section

noncomputable section

open Complex Filter FractionalIdeal NumberField NumberField.InfinitePlace TauCeti
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  New
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section ScalarAndLattice

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Scalar `r_j : Fˣ` relating `factorCrossMat P p 𝔫 o j` to `orbitElem U.G 𝔫 c₀ j.1 j.2`. -/
def factorCrossScalar (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) : Fˣ :=
  (eq_scalarGLF_mul_of_smul_eq (factorCrossMat_mem_GL2Plus P p 𝔫 o j)
    (orbitElem_mem_GL2Plus (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) j.1 j.2)
    (factorCrossMat_smul P p 𝔫 o j)).choose

lemma factorCrossMat_eq_scalarGLF_mul (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    factorCrossMat P p 𝔫 o j =
      scalarGLF (factorCrossScalar P p 𝔫 o j) *
        orbitElem (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) j.1 j.2 :=
  (eq_scalarGLF_mul_of_smul_eq (factorCrossMat_mem_GL2Plus P p 𝔫 o j)
    (orbitElem_mem_GL2Plus (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) j.1 j.2)
    (factorCrossMat_smul P p 𝔫 o j)).choose_spec

/-- Canonical sign `s_j : ℤˣ` comparing `rmSlash1MinorFn` along `factorCrossMat` vs `orbitElem`. -/
def factorCrossSign (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) : ℤˣ :=
  normSignUnit (factorCrossScalar P p 𝔫 o j : F)

omit [NumberField.IsTotallyReal F] in
lemma detNormFactor_one_ne_zero (γ : GL (Fin 2) F) : detNormFactor 1 γ ≠ 0 := by
  unfold detNormFactor
  have h : (Algebra.norm ℚ (γ.det : F) : ℝ) ≠ 0 := by
    exact_mod_cast Algebra.norm_ne_zero_iff.mpr γ.det.ne_zero
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr h) _).ne'

lemma factorCross_const_ne_zero (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (γ' : GL (Fin 2) F) (s_sign : ℤˣ) :
    (evenCuspDlogConst P (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) γ' s_sign)⁻¹ *
        detNormFactor 1 (factorCrossMat P p 𝔫 o j) *
        ((factorCrossSign P p 𝔫 o j : ℤ) : ℂ) ≠ 0 :=
  mul_ne_zero
    (mul_ne_zero (inv_ne_zero (evenCuspDlogConst_ne_zero P _ γ' s_sign))
      (detNormFactor_one_ne_zero _))
    (Int.cast_ne_zero.mpr (Units.ne_zero _))

lemma rmSlash1MinorFn_factorCross_mul_eq (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    {g_q : GL (Fin 2) F} (hg_q : g_q ∈ GL2Plus F)
    (m : Fin (Module.finrank ℚ F) →
      RMLevelIndex (P.t (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
        ((mkTrueSetup P p 𝔫).G.e (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
        ((mkTrueSetup P p 𝔫).G.r (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) *
          (mkTrueSetup P p 𝔫).G.r (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) * 1))
    (τ : HilbertHalfSpace F) :
    let U := mkTrueSetup P p 𝔫; let c₀ := orbitBaseClass 𝔫 o; let c_j := orbitClass 𝔫 c₀ j.2
    rmSlash1MinorFn U.G c_j (factorCrossMat P p 𝔫 o j * g_q) m τ =
      ((factorCrossSign P p 𝔫 o j : ℤ) : ℂ) *
        rmSlash1MinorFn U.G c_j (orbitElem U.G 𝔫 c₀ j.1 j.2 * g_q) m τ := by
  intro U c₀ c_j
  let r_j := factorCrossScalar P p 𝔫 o j
  let γ_og := orbitElem U.G 𝔫 c₀ j.1 j.2 * g_q
  have hγ_og : γ_og ∈ GL2Plus F := mul_mem (orbitElem_mem_GL2Plus U.G 𝔫 c₀ j.1 j.2) hg_q
  have hmat : factorCrossMat P p 𝔫 o j * g_q = scalarGLF r_j * γ_og := by
    rw [factorCrossMat_eq_scalarGLF_mul P p 𝔫 o j, mul_assoc]
  have hsm : (factorCrossMat P p 𝔫 o j * g_q) • τ = γ_og • τ := by
    rw [hmat, gl2_mul_smul, scalarGLF_smul]
  rw [rmSlash1MinorFn_eq, rmSlash1MinorFn_eq, hsm, hmat,
    automorphyFactor_one_mul (scalarGLF_mem_GL2Plus r_j) hγ_og τ,
    automorphyFactor_one_scalarGLF r_j (γ_og • τ), mul_assoc]
  rfl

/-- Exact scalar comparison between the `ComplexFactorEval` minor value at `γ_j * g_q` and the
`ExactTightenedOptionCBridge` minor value at `γ' = E12 m_s * (orbitElem j * g_q)`. -/
lemma factorCross_scalar_mul_eq_evenCusp (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    {g_q : GL (Fin 2) F} (hg_q : g_q ∈ GL2Plus F)
    {m_s : F}
    (hm_s : m_s ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰
        ((2 * orbitMOdd (mkTrueSetup P p 𝔫).G (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) : ℕ) : F) *
      (periodIdeal P (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) : FractionalIdeal (𝓞 F)⁰ F))
    (s_sign : ℤˣ)
    (m : Fin (Module.finrank ℚ F) →
      RMLevelIndex (P.t (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
        ((mkTrueSetup P p 𝔫).G.e (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
        ((mkTrueSetup P p 𝔫).G.r (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) *
          (mkTrueSetup P p 𝔫).G.r (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) * 1))
    (τ : HilbertHalfSpace F)
    (hθ : LandsIn (((mkTrueSetup P p 𝔫).G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).ηU
      (factorCrossMat P p 𝔫 o j • (g_q • τ)))
      (rmThetaOpen ((mkTrueSetup P p 𝔫).G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) 0)) :
    let U := mkTrueSetup P p 𝔫; let c₀ := orbitBaseClass 𝔫 o; let c_j := orbitClass 𝔫 c₀ j.2
    let γ_j := factorCrossMat P p 𝔫 o j
    let γ' := E12 m_s * (orbitElem U.G 𝔫 c₀ j.1 j.2 * g_q)
    let K : ℂ :=
      (evenCuspDlogConst P c_j γ' s_sign)⁻¹ * detNormFactor 1 γ_j *
        ((factorCrossSign P p 𝔫 o j : ℤ) : ℂ)
    ((detNormFactor 1 γ_j)⁻¹ * rmSlash1MinorFn U.G c_j (γ_j * g_q) m τ) * K =
      (evenCuspDlogConst P c_j γ' s_sign)⁻¹ * rmSlash1MinorFn U.G c_j γ' m τ := by
  intro U c₀ c_j γ_j γ' K
  have hγ_og : orbitElem U.G 𝔫 c₀ j.1 j.2 * g_q ∈ GL2Plus F :=
    mul_mem (orbitElem_mem_GL2Plus U.G 𝔫 c₀ j.1 j.2) hg_q
  have hθ_ne : rmLevelThetaCoord (P.t c_j) (U.G.e c_j) 1 (U.G.r c_j)
      ((orbitElem U.G 𝔫 c₀ j.1 j.2 * g_q) • τ) 0 0 ≠ 0 := by
    rw [gl2_mul_smul, ← factorCrossMat_smul P p 𝔫 o j]
    exact thetaCoord_ne_zero_of_landsIn_rmThetaOpen (U.G.X c_j) 0 hθ
  have he12 := (e12_stab_etaU_and_slash1Minor U.G c_j hm_s hγ_og τ).2 hθ_ne m
  have hsc := rmSlash1MinorFn_factorCross_mul_eq P p 𝔫 o j hg_q m τ
  have hsq : ((factorCrossSign P p 𝔫 o j : ℤ) : ℂ) * ((factorCrossSign P p 𝔫 o j : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (factorCrossSign P p 𝔫 o j) with h | h <;> simp [h]
  have hdet := detNormFactor_one_ne_zero γ_j
  dsimp only [K, γ']
  rw [hsc, he12]
  calc ((detNormFactor 1 γ_j)⁻¹ * (((factorCrossSign P p 𝔫 o j : ℤ) : ℂ) *
          rmSlash1MinorFn U.G c_j (orbitElem U.G 𝔫 c₀ j.1 j.2 * g_q) m τ)) *
        ((evenCuspDlogConst P c_j γ' s_sign)⁻¹ * detNormFactor 1 γ_j *
          ((factorCrossSign P p 𝔫 o j : ℤ) : ℂ))
      = ((detNormFactor 1 γ_j)⁻¹ * detNormFactor 1 γ_j) *
        (((factorCrossSign P p 𝔫 o j : ℤ) : ℂ) * ((factorCrossSign P p 𝔫 o j : ℤ) : ℂ)) *
        ((evenCuspDlogConst P c_j γ' s_sign)⁻¹ *
          rmSlash1MinorFn U.G c_j (orbitElem U.G 𝔫 c₀ j.1 j.2 * g_q) m τ) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hdet, hsq, one_mul, one_mul]

/-- Pulling back `IsConvergentQSeries` along `formalQSeriesOfLe`. -/
lemma isConvergentQSeries_of_formalQSeriesOfLe {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) {q : FormalQSeries F M₁ ℂ}
    {f : HilbertHalfSpace F → ℂ} (h : IsConvergentQSeries (formalQSeriesOfLe hM ℂ q) f) :
    IsConvergentQSeries q f := by
  classical
  intro τ
  obtain ⟨hs, hh⟩ := h τ
  let ι : PosSupport M₁ → PosSupport M₂ := fun ν ↦ ⟨ν.1, hM ν.2.1, ν.2.2⟩
  have hι_inj : Function.Injective ι := fun a b hab ↦
    Subtype.ext (congrArg (Subtype.val : PosSupport M₂ → F) hab)
  have hcomp (ν : PosSupport M₁) :
      (formalQSeriesOfLe hM ℂ q).coeff (ι ν) * eF (ι ν).1 τ = q.coeff ν * eF ν.1 τ := by
    change (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then q.coeff ⟨ν.1, h, ν.2.2⟩ else 0) *
      eF ν.1 τ = _
    rw [dite_eq_left ν.2.1]
  have hzero : ∀ μ ∉ Set.range ι, (formalQSeriesOfLe hM ℂ q).coeff μ * eF μ.1 τ = 0 := by
    intro μ hμ
    have hnot : μ.1 ∉ (M₁ : FractionalIdeal (𝓞 F)⁰ F) := fun hm ↦ hμ ⟨⟨μ.1, hm, μ.2.2⟩, rfl⟩
    change (if h : μ.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then q.coeff ⟨μ.1, h, μ.2.2⟩ else 0) *
      eF μ.1 τ = 0
    rw [dite_eq_right hnot, zero_mul]
  refine ⟨?_, ?_⟩
  · have hs' : Summable (fun ν : PosSupport M₁ ↦
        ‖(formalQSeriesOfLe hM ℂ q).coeff (ι ν) * eF (ι ν).1 τ‖) :=
      hs.comp_injective hι_inj
    exact hs'.congr fun ν ↦ congrArg norm (hcomp ν)
  · have hh' := (Function.Injective.hasSum_iff hι_inj hzero).mpr hh
    exact hh'.congr_fun fun ν ↦ (hcomp ν).symm

lemma formalQSeriesOfLe_ne_zero' {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) {R : Type*} [CommRing R]
    {q : FormalQSeries F M₁ R} (hq : q ≠ 0) : formalQSeriesOfLe hM R q ≠ 0 := by
  intro h0; apply hq; ext ν
  have hc := congrArg (fun f : FormalQSeries F M₂ R ↦ f.coeff ⟨ν.1, hM ν.2.1, ν.2.2⟩) h0
  classical
  change (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then q.coeff ⟨ν.1, h, ν.2.2⟩ else 0) = 0 at hc
  rwa [dite_eq_left ν.2.1] at hc

lemma mapFormalQSeries_ne_zero {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S} (hφ : Function.Injective φ)
    {q : FormalQSeries F M R} (hq : q ≠ 0) :
    TateCuspData.mapFormalQSeries φ q ≠ 0 := by
  intro h0; apply hq; ext ν
  exact hφ ((congrArg (fun f : FormalQSeries F M S ↦ f.coeff ν) h0).trans (map_zero φ).symm)

/-- Eventually on `atImInfty`, `(U.G.X c_j).ηU (γ_j • (g_q • τ))` lands in `rmThetaOpen (U.G.X c_j) 0`. -/
lemma eventually_landsIn_rmThetaOpen_factorCross
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    {g_q : GL (Fin 2) F} (hg_q : g_q ∈ GL2Plus F)
    {m_s : F}
    (hm_s : m_s ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰
        ((2 * orbitMOdd (mkTrueSetup P p 𝔫).G (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) : ℕ) : F) *
      (periodIdeal P (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) : FractionalIdeal (𝓞 F)⁰ F))
    (hγ'_ev : IsEvenCuspMat P (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)
      (E12 m_s * (orbitElem (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) j.1 j.2 * g_q))) :
    let U := mkTrueSetup P p 𝔫; let c₀ := orbitBaseClass 𝔫 o; let c_j := orbitClass 𝔫 c₀ j.2
    ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      LandsIn ((U.G.X c_j).ηU (factorCrossMat P p 𝔫 o j • (g_q • τ)))
        (rmThetaOpen (U.G.X c_j) 0) := by
  intro U c₀ c_j
  let γ' := E12 m_s * (orbitElem U.G 𝔫 c₀ j.1 j.2 * g_q)
  obtain ⟨-, L₂, hθ_sq, -⟩ := evenCusp_minor_det_exact U.G c_j hγ'_ev
  have hϑ_ne : ∀ᶠ τ : HilbertHalfSpace F in atImInfty, evenCuspTheta0Fn U.G c_j hγ'_ev τ ≠ 0 := by
    have ht := tendsto_atImInfty_of_isConvergentQSeries
      (isConvergentQSeries_evenCuspTheta0QSeries U.G c_j hγ'_ev)
    have hc : FormalQSeries.constCoeffHom
        (TateCuspData.mapFormalQSeries U.G.ιO (evenCuspTheta0QSeries U.G c_j hγ'_ev)) = 1 := by
      change U.G.ιO ((evenCuspTheta0QSeries U.G c_j hγ'_ev).coeff (PosSupport.zero _)) = 1
      rw [evenCuspTheta0QSeries_coeff_zero, map_one]
    rw [hc] at ht; exact ht.eventually_ne one_ne_zero
  filter_upwards [hϑ_ne] with τ hϑ
  have hθ'_ne : rmLevelThetaCoord (P.t c_j) (U.G.e c_j) 1 (U.G.r c_j) (γ' • τ) 0 0 ≠ 0 := by
    intro h0
    have h := hθ_sq τ
    rw [h0, zero_pow two_ne_zero, mul_zero] at h
    exact (mul_ne_zero L₂.ne_zero (pow_ne_zero 2 hϑ)) h.symm
  have hL' : LandsIn ((U.G.X c_j).ηU (γ' • τ)) (rmThetaOpen (U.G.X c_j) 0) :=
    landsIn_rmThetaOpen_zero_of_ne_zero U c_j (γ' • τ) hθ'_ne
  have hη_eq : (U.G.X c_j).ηU (γ' • τ) = (U.G.X c_j).ηU (factorCrossMat P p 𝔫 o j • (g_q • τ)) := by
    have he12 := (e12_stab_etaU_and_slash1Minor U.G c_j hm_s
      (mul_mem (orbitElem_mem_GL2Plus U.G 𝔫 c₀ j.1 j.2) hg_q) τ).1
    exact he12.trans (congrArg (U.G.X c_j).ηU
      ((gl2_mul_smul (orbitElem U.G 𝔫 c₀ j.1 j.2) g_q τ).trans (factorCrossMat_smul P p 𝔫 o j (g_q • τ)).symm))
  rwa [← hη_eq]

end ScalarAndLattice

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
