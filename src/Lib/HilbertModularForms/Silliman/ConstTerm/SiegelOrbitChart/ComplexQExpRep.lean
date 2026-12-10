module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalQSeriesFracHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ComplexChartRing
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ComplexChartRingHom
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ComplexQExpRepSec
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.OrbitCompQExp
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination

/-!
# Convergent `q`-Series Representations for Elements of `ComplexChartB` (`ComplexQExpRep`)

Constructs `HasConvergentQExpRep` (over an arbitrary `FormalCuspChartData O' toBase`) and proves
`exists_convergent_qExp_rep_of_B`: every `b : ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)` admits a
cleared convergent `q`-series representation `(N_b, D_b, fN_b, fD_b)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsLocalRing NumberField TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section ConvergentQExpB

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Convergent `q`-series representation predicate for `b : ℂ ⊗[O'] Γ(Y, D.W)`. -/
def HasConvergentQExpRep {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}
    (D : FormalCuspChartData (F := F) O' toBase) (φ : FractionRing O' →+* ℂ)
    (b : letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
      letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
      ℂ ⊗[O'] Γ(Y, D.W)) : Prop :=
  ∃ (N_b D_b : FormalQSeries F D.M_hi ℂ) (fN_b fD_b : HilbertHalfSpace F → ℂ),
    D_b ≠ 0 ∧ IsConvergentQSeries N_b fN_b ∧ IsConvergentQSeries D_b fD_b ∧
      D_b * (chartQExpℂ D φ b).1.1 = N_b

lemma hasConvergentQExpRep_add {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}
    {D : FormalCuspChartData (F := F) O' toBase} {φ : FractionRing O' →+* ℂ}
    {b₁ b₂ : letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
      letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
      ℂ ⊗[O'] Γ(Y, D.W)}
    (h₁ : HasConvergentQExpRep D φ b₁) (h₂ : HasConvergentQExpRep D φ b₂) :
    HasConvergentQExpRep D φ (b₁ + b₂) := by
  let _ : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
  let _ : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
  let _ : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
  rcases h₁ with ⟨N₁, D₁, fN₁, fD₁, hD1, hcN1, hcD1, heq1⟩
  rcases h₂ with ⟨N₂, D₂, fN₂, fD₂, hD2, hcN2, hcD2, heq2⟩
  refine ⟨N₁ * D₂ + N₂ * D₁, D₁ * D₂, fun τ ↦ fN₁ τ * fD₂ τ + fN₂ τ * fD₁ τ,
    fun τ ↦ fD₁ τ * fD₂ τ, mul_ne_zero hD1 hD2,
    isConvergentQSeries_add (hasSum_formalQSeries_mul hcN1 hcD2) (hasSum_formalQSeries_mul hcN2 hcD1),
    hasSum_formalQSeries_mul hcD1 hcD2, ?_⟩
  rw [(chartQExpℂ D φ).map_add]
  change (D₁ * D₂) * ((chartQExpℂ D φ b₁).1.1 + (chartQExpℂ D φ b₂).1.1) = _
  linear_combination D₂ * heq1 + D₁ * heq2

lemma hasConvergentQExpRep_smul {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}
    {D : FormalCuspChartData (F := F) O' toBase} {φ : FractionRing O' →+* ℂ} (c : ℂ)
    {b : letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
      letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
      ℂ ⊗[O'] Γ(Y, D.W)}
    (h : HasConvergentQExpRep D φ b) :
    letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
    letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
    HasConvergentQExpRep D φ (algebraMap ℂ (ℂ ⊗[O'] Γ(Y, D.W)) c * b) := by
  let _ : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
  let _ : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
  rcases h with ⟨N_b, D_b, fN_b, fD_b, hDb, hcN, hcD, heq⟩
  refine ⟨FormalQSeries.constHom c * N_b, D_b, fun τ ↦ c * fN_b τ, fD_b, hDb,
    hasSum_formalQSeries_mul (isConvergentQSeries_constHom c) hcN, hcD, ?_⟩
  rw [(chartQExpℂ D φ).map_mul, chartQExpℂ_algebraMap]
  change D_b * ((FormalQSeries.constHom c) * (chartQExpℂ D φ b).1.1) = _
  rw [mul_left_comm, heq]

variable {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Every element `b : ComplexChartB U 𝔫 o D φ` admits a cleared convergent `q`-series representation
when `φ` extends `U.G.ιO` and `td` satisfies compositum compatibility `htd_comp`. -/
theorem exists_convergent_qExp_rep_of_B
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    {g_q : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g_q}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp)
    (htd_comp :
      letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
      letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
      ∀ x : OrbitTwistedField U.G 𝔫 (orbitBaseClass 𝔫 o),
        mapFracFormalQSeriesRing (f := oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div) cp.M_big
          (show Function.Injective (oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div) from
            (kGlobToBigCyc U.G 𝔫 cp.D cp.hD_div).injective.comp
              (IsFractionRing.injective U.G.OGlob U.G.KGlob))
          (td.qExpO x) = orbitCompQExpPub td.qd (orbitTwistedValHom U.G 𝔫 (orbitBaseClass 𝔫 o) x))
    (D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    (hM_le : (cp.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ D.M_hi)
    (hD_qExp :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      letI := isIntegral_yOrbUnr U 𝔫 o
      letI : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
      letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F D.M_hi U.S.OUnr) := isDomain_formalQSeries
      ∀ a : Γ(yOrbUnr U 𝔫 o, D.W),
        algebraMap (FormalQSeries F D.M_hi U.S.OUnr) _ (D.φ a).1.1 =
          formalQSeriesFracOfLe hM_le U.S.OUnr
            (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField D.W).hom a)))
    (φ : FractionRing U.S.OUnr →+* ℂ)
    (hφ : (complexOUnrHom U φ).comp U.S.toUnr = U.G.ιO)
    (b : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      letI : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
      letI : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
      ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    HasConvergentQExpRep D φ b := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let φO := complexOUnrHom U φ
  let _ : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
  let _ : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
  induction b using TensorProduct.inductionOn with
  | add x y hx hy => exact hasConvergentQExpRep_add hx hy
  | tmul c a =>
    rw [show c ⊗ₜ[U.S.OUnr] a = algebraMap ℂ (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) c * chartToB D φ a from by
      change c ⊗ₜ[U.S.OUnr] a = (c ⊗ₜ[U.S.OUnr] 1) * (1 ⊗ₜ[U.S.OUnr] a)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]
    refine hasConvergentQExpRep_smul c ?_
    let c₀ := orbitBaseClass 𝔫 o
    let _ : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
    let _ : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 c₀) := isIntegral_yOrbμ U.G 𝔫 c₀
    let _ : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    let _ : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
    let _ : IsDomain (FormalQSeries F D.M_hi U.S.OUnr) := isDomain_formalQSeries
    let _ : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
    let W_μ := (yOrbAffineChart U 𝔫 o).1
    let W_unr := yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W_μ
    have hW_unr_aff := (yOrbUnrChart_isAffine_and_mem U 𝔫 o).1
    have hW_unr_mem := (yOrbUnrChart_isAffine_and_mem U 𝔫 o).2
    let _ : Nonempty W_unr := ⟨⟨genericPoint (yOrbUnr U 𝔫 o), hW_unr_mem⟩⟩
    let _ : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
    let _ : Algebra Γ(yOrbUnr U 𝔫 o, W_unr) (yOrbUnr U 𝔫 o).functionField :=
      ((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom.toAlgebra
    have _ : IsFractionRing Γ(yOrbUnr U 𝔫 o, W_unr) (yOrbUnr U 𝔫 o).functionField :=
      functionField_isFractionRing_of_isAffineOpen (yOrbUnr U 𝔫 o) W_unr hW_unr_aff
    have hφO_inj : Function.Injective φO := complexOUnrHom_injective U φ
    have hunr_sec_rep (s : Γ(yOrbUnr U 𝔫 o, W_unr)) :
        HasConvergentFracRep (F := F) cp.M_big
          (mapFracFormalQSeriesRing cp.M_big hφO_inj
            (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom s))) :=
      unramified_sec_convergentFracRep U 𝔫 o td htd_comp φO hφO_inj hφ s
    obtain ⟨num_a, den_a, hden_a, hden_a_eq⟩ := IsFractionRing.div_surjective (A := Γ(yOrbUnr U 𝔫 o, W_unr))
      (((yOrbUnr U 𝔫 o).germToFunctionField D.W).hom a)
    have hden_a0 : den_a ≠ 0 := nonZeroDivisors.ne_zero hden_a
    obtain ⟨Nn, Dn, fNn, fDn, hDn0, hcNn, hcDn, heqn⟩ := hunr_sec_rep num_a
    obtain ⟨Nd, Dd, fNd, fDd, hDd0, hcNd, hcDd, heqd⟩ := hunr_sec_rep den_a
    have hNd0 : Nd ≠ 0 := fun h0 ↦ by
      have hg0 : ((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom den_a ≠ 0 :=
        (map_ne_zero_iff _ ((yOrbUnr U 𝔫 o).germToFunctionField_injective W_unr)).mpr hden_a0
      have hq0 : mapFracFormalQSeriesRing cp.M_big hφO_inj
          (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom den_a)) = 0 := by
        rw [heqd, h0, map_zero, zero_div]
      have hq1 : mapFracFormalQSeriesRing cp.M_big hφO_inj
          (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom den_a)) =
          mapFracFormalQSeriesRing cp.M_big hφO_inj 0 := hq0.trans (map_zero _).symm
      have hq2 : yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom den_a) =
          yOrbUnrQExpO U 𝔫 o td 0 :=
        ((mapFracFormalQSeriesRing cp.M_big hφO_inj).injective hq1).trans (map_zero _).symm
      exact hg0 ((yOrbUnrQExpO U 𝔫 o td).injective hq2)
    let N_hi := formalQSeriesOfLe hM_le ℂ (Nn * Dd)
    let D_hi := formalQSeriesOfLe hM_le ℂ (Dn * Nd)
    have hle_ne0 (x : FormalQSeries F cp.M_big ℂ) (hx : x ≠ 0) : formalQSeriesOfLe hM_le ℂ x ≠ 0 :=
      fun h0 ↦ hx ((formalQSeriesOfLe_inj hM_le ℂ) (h0.trans (map_zero _).symm))
    refine ⟨N_hi, D_hi, fun τ ↦ fNn τ * fDd τ, fun τ ↦ fDn τ * fNd τ, hle_ne0 _ (mul_ne_zero hDn0 hNd0),
      OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM_le (hasSum_formalQSeries_mul hcNn hcDd),
      OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM_le (hasSum_formalQSeries_mul hcDn hcNd), ?_⟩
    apply IsFractionRing.injective (FormalQSeries F D.M_hi ℂ) (FractionRing (FormalQSeries F D.M_hi ℂ))
    have hq_chart : algebraMap (FormalQSeries F D.M_hi ℂ) (FractionRing (FormalQSeries F D.M_hi ℂ))
        (chartQExpℂ D φ (chartToB D φ a)).1.1 =
        formalQSeriesFracOfLe hM_le ℂ (mapFracFormalQSeriesRing cp.M_big hφO_inj
          (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField D.W).hom a))) := by
      have h1 : (chartQExpℂ D φ (chartToB D φ a)).1.1 =
          TateCuspData.mapFormalQSeries φO (D.φ a).1.1 := by
        rw [chartQExpℂ_compat]
        ext ν
        change φ ((D.iotaT (D.φ a)).1.1.coeff ν) = φO ((D.φ a).1.1.coeff ν)
        rfl
      rw [h1]
      have h2 := congrArg (mapFracFormalQSeriesRing D.M_hi hφO_inj) (hD_qExp a)
      rw [mapFracFormalQSeriesRing_algebraMap] at h2
      refine h2.trans ?_
      exact formalQSeriesFracOfLe_comm_mapFrac hM_le hφO_inj _
    let ιC := algebraMap (FormalQSeries F D.M_hi ℂ) (FractionRing (FormalQSeries F D.M_hi ℂ))
    have hD_prod : ιC D_hi = ιC (formalQSeriesOfLe hM_le ℂ Dn) * ιC (formalQSeriesOfLe hM_le ℂ Nd) := by
      dsimp only [D_hi]; rw [map_mul, map_mul]
    have hN_prod : ιC N_hi = ιC (formalQSeriesOfLe hM_le ℂ Nn) * ιC (formalQSeriesOfLe hM_le ℂ Dd) := by
      dsimp only [N_hi]; rw [map_mul, map_mul]
    have hq_div : ιC (chartQExpℂ D φ (chartToB D φ a)).1.1 =
        (ιC (formalQSeriesOfLe hM_le ℂ Nn) / ιC (formalQSeriesOfLe hM_le ℂ Dn)) /
        (ιC (formalQSeriesOfLe hM_le ℂ Nd) / ιC (formalQSeriesOfLe hM_le ℂ Dd)) := by
      rw [hq_chart, ← hden_a_eq, map_div₀, map_div₀, map_div₀]
      change (formalQSeriesFracOfLe hM_le ℂ)
            ((mapFracFormalQSeriesRing cp.M_big hφO_inj)
              ((yOrbUnrQExpO U 𝔫 o td) (((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom num_a))) /
          (formalQSeriesFracOfLe hM_le ℂ)
            ((mapFracFormalQSeriesRing cp.M_big hφO_inj)
              ((yOrbUnrQExpO U 𝔫 o td) (((yOrbUnr U 𝔫 o).germToFunctionField W_unr).hom den_a))) = _
      rw [heqn, heqd, map_div₀, map_div₀,
        formalQSeriesFracOfLe_algebraMap, formalQSeriesFracOfLe_algebraMap,
        formalQSeriesFracOfLe_algebraMap, formalQSeriesFracOfLe_algebraMap]
    rw [map_mul, hD_prod, hN_prod]
    exact frac_mul_div_eq (algebraMap_qSeries_ne_zero (hle_ne0 _ hDn0))
      (algebraMap_qSeries_ne_zero (hle_ne0 _ hNd0))
      (algebraMap_qSeries_ne_zero (hle_ne0 _ hDd0)) hq_div

end ConvergentQExpB

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
