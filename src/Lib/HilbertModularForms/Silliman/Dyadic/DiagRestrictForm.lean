module

public import Lib.HilbertModularForms.Analytic.Forms
public import Mathlib.NumberTheory.ModularForms.Basic
import Lib.HilbertModularForms.Silliman.Dyadic.DiagLevelCusp

/-!
# Diagonal Restriction of Hilbert Modular Forms to Classical `Γ₁(N)` Forms

Proves `mapGL_gamma1_mem_Gamma` (every `g ∈ Γ₁(N)` embeds into `Gamma P 𝔫 1` when `P.t 1 = 1`
and `N ∈ 𝔡_F * 𝔫`) and constructs `diagRestrictForm`, restricting `f ∈ ModularForms k (K1 𝔫)`
diagonally to `ModularForm (CongruenceSubgroup.Gamma1 N) ([F : ℚ] * k)`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

open Complex Filter IsDedekindDomain ModularForm NumberField NumberField.InfinitePlace
  UpperHalfPlane TauCeti.GlobalNumberFields Lib.HilbertModularForms
open scoped Matrix MatrixGroups ModularForm nonZeroDivisors NumberField

section DiagonalRestriction

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- Every `g ∈ Γ₁(N)` embedded diagonally into `GL₂(F)` lies in `Gamma P 𝔫 1` whenever
`P.t 1 = 1` and `N ∈ 𝔡_F * 𝔫`. -/
theorem mapGL_gamma1_mem_Gamma (P : PolarizationData F) (hP : P.t 1 = 1)
    {𝔫 : (Ideal (𝓞 F))⁰} {N : ℕ}
    (hN : ((N : 𝓞 F) : F) ∈ ((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
      (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F))
    {g : SL(2, ℤ)} (hg : g ∈ CongruenceSubgroup.Gamma1 N) :
    Matrix.SpecialLinearGroup.mapGL F g ∈ Gamma P 𝔫 1 := by
  have hN_𝔫 : ((N : 𝓞 F) : F) ∈ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hle : ((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ≤
        (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa using mul_le_mul_left (inv_periodIdeal_one_le_one P hP) (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)
    exact hle hN
  have hentry (i j : Fin 2) :
      ((Matrix.SpecialLinearGroup.mapGL F g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j =
        ((g i j : ℤ) : F) := by
    change (algebraMap ℤ F) (g i j) = _; simp
  obtain ⟨_, hg11, hg10⟩ := (CongruenceSubgroup.Gamma1_mem N g).mp hg
  rw [mem_Gamma_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [mem_GL2Plus_iff]
  · rw [hentry, FractionalIdeal.mem_one_iff]; exact ⟨(g 0 0 : 𝓞 F), by simp⟩
  · apply one_le_periodIdeal_one P hP
    rw [hentry, FractionalIdeal.mem_one_iff]; exact ⟨(g 0 1 : 𝓞 F), by simp⟩
  · obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (g 1 0) N).mp hg10
    rw [hentry, hk, Int.cast_mul, Int.cast_natCast]
    have hmul : (N : F) * (k : F) = (k : 𝓞 F) • ((N : 𝓞 F) : F) := by
      rw [Algebra.smul_def]; simp [mul_comm]
    rw [hmul]
    exact Submodule.smul_mem _ (k : 𝓞 F) hN
  · rw [hentry, FractionalIdeal.mem_one_iff]; exact ⟨(g 1 1 : 𝓞 F), by simp⟩
  · have hdvd : (N : ℤ) ∣ g 1 1 - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hg11]
    obtain ⟨k, hk⟩ := hdvd
    rw [hentry, show ((g 1 1 : ℤ) : F) - 1 = (((g 1 1 - 1 : ℤ) : F)) by push_cast; rfl,
      hk, Int.cast_mul, Int.cast_natCast]
    have hmul : (N : F) * (k : F) = (k : 𝓞 F) • ((N : 𝓞 F) : F) := by
      rw [Algebra.smul_def]; simp [mul_comm]
    rw [hmul]
    exact Submodule.smul_mem _ (k : 𝓞 F) hN_𝔫
  · exact ⟨1, Units.ext (by simp)⟩

/-- Diagonal restriction `τ ↦ component P 1 f (fun _ ↦ τ)` from `ℍ^F` to `ℍ`. -/
def diagRestrictFun (P : PolarizationData F) (f : AdelicFn F) : ℍ → ℂ :=
  fun τ ↦ component P 1 f (fun _ ↦ τ)

/-- Exact slash compatibility between diagonal restriction (weight `g * k`) and Hilbert slash
(parallel weight `k`) for any `σ ∈ SL₂(ℤ)`. -/
theorem diagRestrictFun_slash (P : PolarizationData F) (k : ℤ) (f : AdelicFn F)
    (σ : SL(2, ℤ)) (τ : ℍ) :
    (diagRestrictFun P f ∣[(Module.finrank ℚ F : ℤ) * k] σ) τ =
      slash k (Matrix.SpecialLinearGroup.mapGL F σ) (component P 1 f) (fun _ ↦ τ) := by
  have hcard : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero,
      ← NumberField.IsTotallyReal.finrank]
  have hreal (w : InfinitePlace F) :
      toGLReal w (Matrix.SpecialLinearGroup.mapGL F σ) = Matrix.SpecialLinearGroup.mapGL ℝ σ := by
    ext i j
    change realEmb w ((algebraMap ℤ F) (σ i j)) = (algebraMap ℤ ℝ) (σ i j)
    simp
  have hdet : detNormFactor k (Matrix.SpecialLinearGroup.mapGL F σ) = 1 := by
    simp [detNormFactor]
  have hprod : ∏ w : InfinitePlace F,
      (UpperHalfPlane.denom (toGLReal w (Matrix.SpecialLinearGroup.mapGL F σ)) τ) ^ (-k) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ σ) τ) ^ (-((Module.finrank ℚ F : ℤ) * k)) := by
    simp_rw [hreal, Finset.prod_const, Finset.card_univ, hcard, ← zpow_natCast, ← zpow_mul]
    congr 1; ring
  have hsmul : Matrix.SpecialLinearGroup.mapGL F σ • (fun _ : InfinitePlace F ↦ τ) =
      fun _ ↦ Matrix.SpecialLinearGroup.mapGL ℝ σ • τ := by
    ext1 w; rw [Lib.HilbertModularForms.smul_apply, hreal]
  rw [ModularForm.SL_slash_apply, slash, automorphyFactor, hdet, one_mul, hprod, hsmul, mul_comm]
  rfl

/-- Diagonal restriction of `f ∈ ModularForms k (K1 𝔫)` as a classical `ModularForm` of weight
`[F : ℚ] * k` on `Γ₁(N)`. -/
def diagRestrictForm (P : PolarizationData F) (hP : P.t 1 = 1) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {N : ℕ} [NeZero N]
    (hN : ((N : 𝓞 F) : F) ∈ ((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
      (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F))
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    ModularForm (CongruenceSubgroup.Gamma1 N) ((Module.finrank ℚ F : ℤ) * k) where
  toFun := diagRestrictFun P f
  slash_action_eq' := by
    rintro _ ⟨g, hg, rfl⟩
    ext τ
    change (diagRestrictFun P f ∣[(Module.finrank ℚ F : ℤ) * k] g) τ = diagRestrictFun P f τ
    rw [diagRestrictFun_slash]
    exact congrFun (component_slash_eq P hf (mapGL_gamma1_mem_Gamma P hP hN hg)) (fun _ ↦ τ)
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have hdiag : DifferentiableOn ℂ (fun z : ℂ ↦ fun _ : InfinitePlace F ↦ z) {z : ℂ | 0 < z.im} :=
      differentiableOn_pi.mpr fun _ ↦ differentiableOn_id
    have hmaps : Set.MapsTo (fun z : ℂ ↦ fun _ : InfinitePlace F ↦ z) {z : ℂ | 0 < z.im}
        (halfSpaceSet F) := fun _ hz _ ↦ hz
    exact (component_isHolomorphic P 1 hf).comp hdiag hmaps
  bdd_at_cusps' := by
    intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    refine (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun A _ ↦ ?_
    have htend : Tendsto (fun τ : ℍ ↦ fun _ : InfinitePlace F ↦ τ)
        UpperHalfPlane.atImInfty (Lib.HilbertModularForms.atImInfty (F := F)) := by
      rw [UpperHalfPlane.atImInfty, Lib.HilbertModularForms.atImInfty, Filter.tendsto_comap_iff]
      exact Filter.tendsto_pi.mpr fun _ ↦ Filter.tendsto_comap
    have hA : Matrix.SpecialLinearGroup.mapGL F A ∈ GL2Plus F := by simp [mem_GL2Plus_iff]
    have hrep : cuspRepToGL P ⟨Matrix.SpecialLinearGroup.mapGL F A, hA, 1⟩ =
        diagEmb (Matrix.SpecialLinearGroup.mapGL F A)⁻¹ * componentRep P 1 * 1 := by
      simp [cuspRepToGL]
    have heq : (diagRestrictFun P f ∣[(Module.finrank ℚ F : ℤ) * k] A) =
        fun τ : ℍ ↦ f (fun _ ↦ τ) (cuspRepToGL P ⟨Matrix.SpecialLinearGroup.mapGL F A, hA, 1⟩) := by
      ext τ
      rw [diagRestrictFun_slash, apply_eq_slash_inv_component P hf (inv_mem hA) (one_mem _) hrep, inv_inv]
    rw [UpperHalfPlane.IsBoundedAtImInfty, Filter.BoundedAtFilter, heq]
    have hO : (fun τ : ℍ ↦ f (fun _ ↦ τ) (cuspRepToGL P ⟨Matrix.SpecialLinearGroup.mapGL F A, hA, 1⟩))
        =O[UpperHalfPlane.atImInfty] (fun _ : ℍ ↦ (1 : ℂ)) :=
      (hf.2 (cuspRepToGL P ⟨Matrix.SpecialLinearGroup.mapGL F A, hA, 1⟩)).comp_tendsto htend
    exact (Asymptotics.isBigO_one_iff (F := ℝ)).mpr ((Asymptotics.isBigO_one_iff (F := ℂ)).mp hO)

end DiagonalRestriction

end Lib.HilbertModularForms.Silliman.Dyadic
