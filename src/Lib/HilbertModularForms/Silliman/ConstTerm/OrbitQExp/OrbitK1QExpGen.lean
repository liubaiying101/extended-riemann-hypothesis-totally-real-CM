module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.BigCycTower
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1Chart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpParams
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ThetaBridgeGeneral
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Cyclotomic `q`-Series Generators & Galois Shifts for `OrbitK1QExp` (`OrbitK1QExpGen`)

Given `ch : OrbitK1ChartData M 𝔫 c₀` and `cp : OrbitCuspParams M 𝔫 c₀ g`:
1. `analyticAt_bruhatAutomorphy_inv` & `analyticAt_bruhatLevelThetaFn`: proves analyticity on
   `halfSpaceSet F` of the complex functions associated to `bruhatLevelThetaQSeries`.
2. `levSeries`, `torsSeries`, and `(genNum, genDen)` in `FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)`
   with ALL coefficients `IsIntegral M.OGlob`, convergent to `(genNumFn, genDenFn)` on `ℍ^F`,
   satisfying `genNumFn idx τ = genDenFn idx τ * orbitK1GenVal ... 1 (g • τ) idx` whenever
   `LandsIn (point (g • τ)) ch.W_K1`.
3. `gen_gal_eval`: for every `σ ∈ Gal(CyclotomicField cp.D ℚ / M.KGlob)` (when `primeToPNorm p 𝔫 ∣ orbitDGlob M`),
   the `σ`-twisted series `(mapFormalQSeries σ (genNum idx), mapFormalQSeries σ (genDen idx))`
   converge to analytic functions `(F_N, F_D)` satisfying `F_D τ ≠ 0` and
   `F_N τ = F_D τ * orbitK1GenVal ... (orbitCycChar (restrictBigCycGal σ)) (g • τ) idx` whenever
   `LandsIn (point (g • τ) ≫ orbitK1ScaleAct (orbitCycChar (restrictBigCycGal σ))) ch.W_K1`!
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain NumberField
  NumberField.InfinitePlace Submodule TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  New New.PointFn
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section AnalyticHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `z ↦ (bruhatAutomorphy hγ hα (ofComplex z))⁻¹` is analytic on `halfSpaceSet F`. -/
lemma analyticAt_bruhatAutomorphy_inv {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0)
    {z₀ : InfinitePlace F → ℂ} (hz₀ : z₀ ∈ halfSpaceSet F) :
    AnalyticAt ℂ (fun z : InfinitePlace F → ℂ ↦
      (bruhatAutomorphy hγ hα (fun w ↦ UpperHalfPlane.ofComplex (z w)))⁻¹) z₀ := by
  have hs : NumberField.IsTotallyPositive
      ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 ^ 2 / (γ.det : F)) :=
    isTotallyPositive_div (NumberField.isTotallyPositive_sq hα) (mem_GL2Plus_iff.mp hγ)
  let bMat : GL (Fin 2) F := borelMat ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 ^ 2 / (γ.det : F))
    ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ.det : F))
    (ne_zero_of_isTotallyPositive hs)
  have hbm_pos : bMat ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff]
    have hd : (bMat.det : F) = (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ^ 2 / (γ.det : F) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      simp [bMat, borelMat_coe]
    rw [hd]; exact hs
  have hmob := analyticAt_gl2Plus_mobius hbm_pos hz₀
  let cF : F := (γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0
  have hfac (w : InfinitePlace F) : AnalyticAt ℂ (fun z : InfinitePlace F → ℂ ↦
      ((realEmb w cF : ℂ) * ((bMat • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ) + 1) ^
        (1 / 2 : ℂ)) z₀ := by
    have hlin : AnalyticAt ℂ (fun z : InfinitePlace F → ℂ ↦
        (realEmb w cF : ℂ) * ((bMat • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ) + 1) z₀ :=
      (analyticAt_const.mul
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace F ↦ ℂ) w).analyticAt _).comp
          hmob)).add analyticAt_const
    have hslit : (realEmb w cF : ℂ) * ((bMat • fun v ↦ UpperHalfPlane.ofComplex (z₀ v)) w : ℂ) + 1 ∈
        Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_cases hc0 : realEmb w cF = 0
      · left; simp [hc0]
      · right; simp only [Complex.add_im, Complex.one_im, add_zero, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, UpperHalfPlane.coe_im]
        exact mul_ne_zero hc0 ((bMat • fun v ↦ UpperHalfPlane.ofComplex (z₀ v)) w).im_pos.ne'
    exact hlin.cpow analyticAt_const hslit
  have hprod : AnalyticAt ℂ (fun z : InfinitePlace F → ℂ ↦
      bruhatAutomorphy hγ hα (fun w ↦ UpperHalfPlane.ofComplex (z w))) z₀ := by
    refine (Finset.analyticAt_prod Finset.univ fun w _ ↦ hfac w).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [bruhatAutomorphy, Finset.prod_apply, cF, bMat]
  exact hprod.inv (bruhatAutomorphy_ne_zero hγ hα _)

/-- `z ↦ (bruhatAutomorphy hγ hα τ)⁻¹ * rmShiftScaleFactor e (r*r*1) u₀ u₁ (γ • τ) *
rmLevelThetaCoord P e 1 r (γ • τ) s (rmPeriodMap (γ • τ) ![u₀, u₁])` is analytic on `halfSpaceSet F`. -/
lemma analyticAt_bruhatLevelThetaFn {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0)
    (P_id : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P_id p0 e)
    (r : ℕ) (u₀ u₁ : F) (s : RMLevelIndex P_id e (r * r * 1))
    {z₀ : InfinitePlace F → ℂ} (hz₀ : z₀ ∈ halfSpaceSet F) :
    AnalyticAt ℂ (fun z : InfinitePlace F → ℂ ↦
      let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
      (bruhatAutomorphy hγ hα τ)⁻¹ * rmShiftScaleFactor e (r * r * 1) u₀ u₁ (γ • τ) *
        rmLevelThetaCoord P_id e 1 r (γ • τ) s (rmPeriodMap (γ • τ) ![u₀, u₁])) z₀ := by
  let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
    fun z w ↦ ((γ • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
  have hmob_an : AnalyticAt ℂ mob z₀ := analyticAt_gl2Plus_mobius hγ hz₀
  have hmob_mem : mob z₀ ∈ halfSpaceSet F := fun w ↦
    ((γ • fun v ↦ UpperHalfPlane.ofComplex (z₀ v) : HilbertHalfSpace F) w).im_pos
  have htheta_an : AnalyticAt ℂ (fun z' : InfinitePlace F → ℂ ↦
      let τ' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z' w)
      (rmGaussFactor e (r * r * 1) τ' (rmPeriodMap τ' ![u₀, u₁]))⁻¹ *
        rmLevelThetaCoord P_id e 1 r τ' s (rmPeriodMap τ' ![u₀, u₁])) (mob z₀) :=
    rmLevelThetaCoord_scaled_analyticAt_tau P_id he one_ne_zero s ![u₀, u₁] hmob_mem
  have hexp_an : AnalyticAt ℂ (fun z' : InfinitePlace F → ℂ ↦
      Complex.exp (Real.pi * Complex.I * ((r * r * 1 : ℕ) : ℂ) *
        ∑ w : InfinitePlace F, (realEmb w e : ℂ) * (realEmb w u₀ : ℂ) ^ 2 * z' w) *
      Complex.exp (2 * Real.pi * Complex.I * ((r * r * 1 : ℕ) : ℂ) *
        ∑ w : InfinitePlace F, (realEmb w (e * u₀ * u₁) : ℂ))) (mob z₀) := by
    have hsum : AnalyticAt ℂ (fun z' : InfinitePlace F → ℂ ↦
        ∑ w : InfinitePlace F, (realEmb w e : ℂ) * (realEmb w u₀ : ℂ) ^ 2 * z' w) (mob z₀) :=
      (Finset.analyticAt_sum Finset.univ fun w _ ↦
        (analyticAt_const (v := (realEmb w e : ℂ) * (realEmb w u₀ : ℂ) ^ 2)).mul
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : InfinitePlace F ↦ ℂ) w).analyticAt (mob z₀))).congr
        (Filter.Eventually.of_forall fun z' ↦ by simp [Finset.sum_apply])
    exact ((analyticAt_const.mul hsum).cexp).mul analyticAt_const
  have hcomp : AnalyticAt ℂ (fun z : InfinitePlace F → ℂ ↦
      let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
      rmShiftScaleFactor e (r * r * 1) u₀ u₁ (γ • τ) *
        rmLevelThetaCoord P_id e 1 r (γ • τ) s (rmPeriodMap (γ • τ) ![u₀, u₁])) z₀ := by
    refine ((hexp_an.mul htheta_an).comp hmob_an).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    have hτeq : (fun w ↦ UpperHalfPlane.ofComplex (mob z w)) =
        γ • (fun w ↦ UpperHalfPlane.ofComplex (z w)) :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos
        ((γ • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos
    simp only [Function.comp_apply, Pi.mul_apply, hτeq, rmShiftScaleFactor]
    have hcoe (w : InfinitePlace F) : mob z w = ((γ • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ) := rfl
    simp_rw [hcoe]; ring
  refine ((analyticAt_bruhatAutomorphy_inv hγ hα hz₀).mul hcomp).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.mul_apply]; ring

end AnalyticHelpers

section OrbitK1Generators

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `M.OGlob →+* CyclotomicField D ℚ` factoring through `M.KGlob`. -/
def oGlobToBigCyc (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D) : M.OGlob →+* CyclotomicField D ℚ :=
  (kGlobToBigCyc M 𝔫 D hdiv).comp (algebraMap M.OGlob M.KGlob)

lemma bigCycToComplex_comp_oGlobToBigCyc (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D) :
    (bigCycToComplex M 𝔫 D hdiv).comp (oGlobToBigCyc M 𝔫 D hdiv) = M.ιO := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  ext o
  change bigCycToComplex M 𝔫 D hdiv (kGlobToBigCyc M 𝔫 D hdiv (algebraMap M.OGlob M.KGlob o)) = M.ιO o
  rw [← RingHom.comp_apply (bigCycToComplex M 𝔫 D hdiv), bigCycToComplex_comp_kGlobToBigCyc]
  exact IsFractionRing.lift_algebraMap (A := M.OGlob) M.hιO o

/-- Any `IsIntegral ℤ` element of `CyclotomicField D ℚ` is `IsIntegral M.OGlob`. -/
lemma isIntegral_oGlob_of_isIntegral_int (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D) {x : CyclotomicField D ℚ}
    (hx : IsIntegral ℤ x) :
    letI : Algebra M.OGlob (CyclotomicField D ℚ) := (oGlobToBigCyc M 𝔫 D hdiv).toAlgebra
    IsIntegral M.OGlob x := by
  let : Algebra M.OGlob (CyclotomicField D ℚ) := (oGlobToBigCyc M 𝔫 D hdiv).toAlgebra
  obtain ⟨q, hq_monic, hq_eval⟩ := hx
  refine ⟨q.map (Int.castRingHom M.OGlob), hq_monic.map _, ?_⟩
  rw [Polynomial.eval₂_map, show (algebraMap M.OGlob (CyclotomicField D ℚ)).comp
      (Int.castRingHom M.OGlob) = algebraMap ℤ (CyclotomicField D ℚ) from RingHom.ext_int _ _]
  exact hq_eval

/-- Bundled generator `q`-series data at cusp `g` for `ch : OrbitK1ChartData M 𝔫 c₀`. -/
structure OrbitK1GenQData (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (ch : OrbitK1ChartData M 𝔫 c₀)
    {g : GL (Fin 2) F} (cp : OrbitCuspParams M 𝔫 c₀ g) where
  genNum : OrbitK1GenIdx M 𝔫 c₀ → FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)
  genDen : OrbitK1GenIdx M 𝔫 c₀ → FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)
  genNumFn : OrbitK1GenIdx M 𝔫 c₀ → HilbertHalfSpace F → ℂ
  genDenFn : OrbitK1GenIdx M 𝔫 c₀ → HilbertHalfSpace F → ℂ
  hNum_int : letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI : Algebra M.OGlob (CyclotomicField cp.D ℚ) := (oGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
    ∀ idx ν, IsIntegral M.OGlob ((genNum idx).coeff ν)
  hDen_int : letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI : Algebra M.OGlob (CyclotomicField cp.D ℚ) := (oGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
    ∀ idx ν, IsIntegral M.OGlob ((genDen idx).coeff ν)
  hNum_conv : letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    ∀ idx, IsConvergentQSeries
      (TateCuspData.mapFormalQSeries (bigCycToComplex M 𝔫 cp.D cp.hD_div) (genNum idx)) (genNumFn idx)
  hDen_conv : letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    ∀ idx, IsConvergentQSeries
      (TateCuspData.mapFormalQSeries (bigCycToComplex M 𝔫 cp.D cp.hD_div) (genDen idx)) (genDenFn idx)
  hNum_an : ∀ idx, AnalyticOnNhd ℂ
    (fun z ↦ genNumFn idx (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F)
  hDen_an : ∀ idx, AnalyticOnNhd ℂ
    (fun z ↦ genDenFn idx (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F)
  hGen_eval : ∀ (idx : OrbitK1GenIdx M 𝔫 c₀) (τ : HilbertHalfSpace F),
    LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left ch.W_K1 →
    genDenFn idx τ ≠ 0 ∧
      genNumFn idx τ = genDenFn idx τ * orbitK1GenVal M 𝔫 c₀ ch.uab ch.tors 1 (g • τ) idx
  hGen_gal : letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (CyclotomicField cp.D ℚ) := (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
    primeToPNorm p 𝔫 ∣ orbitDGlob M →
    ∀ (σ : CyclotomicField cp.D ℚ ≃ₐ[M.KGlob] CyclotomicField cp.D ℚ) (idx : OrbitK1GenIdx M 𝔫 c₀),
      ∃ (fN fD : HilbertHalfSpace F → ℂ),
        IsConvergentQSeries (TateCuspData.mapFormalQSeries (bigCycToComplex M 𝔫 cp.D cp.hD_div)
          (TateCuspData.mapFormalQSeries σ.toRingHom (genNum idx))) fN ∧
        IsConvergentQSeries (TateCuspData.mapFormalQSeries (bigCycToComplex M 𝔫 cp.D cp.hD_div)
          (TateCuspData.mapFormalQSeries σ.toRingHom (genDen idx))) fD ∧
        AnalyticOnNhd ℂ (fun z ↦ fN (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) ∧
        AnalyticOnNhd ℂ (fun z ↦ fD (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) ∧
        ∀ τ : HilbertHalfSpace F,
          let a_σ := orbitCycChar M 𝔫 (restrictBigCycGal M 𝔫 cp.D cp.hD_div σ)
          LandsIn (((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left ≫
            (orbitK1ScaleAct M 𝔫 c₀ a_σ).asIso.hom) ch.W_K1 →
          fD τ ≠ 0 ∧ fN τ = fD τ * orbitK1GenVal M 𝔫 c₀ ch.uab ch.tors a_σ (g • τ) idx

lemma orbitAbRatio_eq_of_etaU_eq (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) {τ_c : HilbertHalfSpace F} (uab : FactorUabChart M c τ_c)
    {τ₁ τ₂ : HilbertHalfSpace F} (hη : (M.X c).ηU τ₁ = (M.X c).ηU τ₂)
    (h1 : LandsIn ((M.X c).ηU τ₁) uab.W_Uab) :
    (∀ g, orbitAbRatio M c uab.s₀ τ₁ g = orbitAbRatio M c uab.s₀ τ₂ g) ∧
      MvPolynomial.eval₂ M.ιO (orbitAbRatio M c uab.s₀ τ₁) uab.P_r =
        MvPolynomial.eval₂ M.ιO (orbitAbRatio M c uab.s₀ τ₂) uab.P_r := by
  have h2 : LandsIn ((M.X c).ηU τ₂) uab.W_Uab := hη ▸ h1
  have hab (g : OrbitΩ M c → OrbitT M c) : orbitAbRatio M c uab.s₀ τ₁ g = orbitAbRatio M c uab.s₀ τ₂ g := by
    have he1 := uab.hπ_Uab_eval τ₁ h1 (MvPolynomial.X (Sum.inl g))
    have he2 := uab.hπ_Uab_eval τ₂ h2 (MvPolynomial.X (Sum.inl g))
    simp only [MvPolynomial.eval₂_X, Sum.elim_inl] at he1 he2
    rw [← he1, ← he2, hη]
  exact ⟨hab, congrArg (fun f ↦ MvPolynomial.eval₂ M.ιO f uab.P_r) (funext hab)⟩

lemma torsRatio_eq_of_pt_eq (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) {τ_c : HilbertHalfSpace F} {uab : FactorUabChart M c τ_c}
    {t : MuTorsIdx P 𝔫 c} (tc : FactorTorsChart M 𝔫 c uab t) (t' : MuTorsIdx P 𝔫 c)
    {τ₁ τ₂ : HilbertHalfSpace F} (hη : (M.X c).ηU τ₁ = (M.X c).ηU τ₂)
    (hpt : rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t') τ₁ =
      rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t') τ₂)
    (h1 : LandsIn ((M.X c).ηU τ₁) uab.W_Uab)
    (hs1 : rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ₁ tc.s₀ (rmPeriodMap τ₁ ![0, muTorsRep t']) ≠ 0) :
    rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ₂ tc.s₀ (rmPeriodMap τ₂ ![0, muTorsRep t']) ≠ 0 ∧
    ∀ s : OrbitT M c,
      rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ₁ s (rmPeriodMap τ₁ ![0, muTorsRep t']) *
          (rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ₁ tc.s₀ (rmPeriodMap τ₁ ![0, muTorsRep t']))⁻¹ =
        rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ₂ s (rmPeriodMap τ₂ ![0, muTorsRep t']) *
          (rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ₂ tc.s₀ (rmPeriodMap τ₂ ![0, muTorsRep t']))⁻¹ := by
  have h2 : LandsIn ((M.X c).ηU τ₂) uab.W_Uab := hη ▸ h1
  have hl1 : LandsIn (rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t') τ₁).left tc.U_tors :=
    (tc.hU_tors_iff t' τ₁).mpr ⟨h1, hs1⟩
  have hl2 : LandsIn (rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t') τ₂).left tc.U_tors := hpt ▸ hl1
  refine ⟨((tc.hU_tors_iff t' τ₂).mp hl2).2, fun s ↦ ?_⟩
  have he1 := tc.hπ_tors_eval t' τ₁ hl1 h1 (MvPolynomial.X s)
  have he2 := tc.hπ_tors_eval t' τ₂ hl2 h2 (MvPolynomial.X s)
  simp only [MvPolynomial.eval₂_X] at he1 he2
  rw [← he1, ← he2, hpt]

end OrbitK1Generators

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
