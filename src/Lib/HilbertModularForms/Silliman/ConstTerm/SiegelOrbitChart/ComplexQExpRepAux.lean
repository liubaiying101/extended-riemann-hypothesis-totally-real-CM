module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.UnramifiedOrbitCover
public import Lib.HilbertModularForms.Silliman.ConstTerm.MuNOrbitCoverGlobal
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.OrbitCompQExp
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Convergent Fractional `q`-Series Helpers (`ComplexQExpRepAux`)

Shared `HasConvergentFracRep` calculus (`zero`, `add`) and `exists_convergent_qExp_rep_compositum`
producing convergent numerator/denominator pairs on the compositum field.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section ConvergentFracHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Convergent fractional `q`-series representation in `Frac(FormalQSeries F M ℂ)`. -/
def HasConvergentFracRep (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (x : letI : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
      FractionRing (FormalQSeries F M ℂ)) : Prop :=
  letI : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
  ∃ (N D : FormalQSeries F M ℂ) (fN fD : HilbertHalfSpace F → ℂ),
    D ≠ 0 ∧ IsConvergentQSeries N fN ∧ IsConvergentQSeries D fD ∧
      x = algebraMap _ _ N / algebraMap _ _ D

lemma algebraMap_qSeries_ne_zero {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {D : FormalQSeries F M ℂ} (hD : D ≠ 0) :
    letI : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
    algebraMap (FormalQSeries F M ℂ) (FractionRing (FormalQSeries F M ℂ)) D ≠ 0 := by
  let _ : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD

lemma hasConvergentFracRep_zero (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    HasConvergentFracRep (F := F) M 0 := by
  let _ : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
  refine ⟨0, 1, fun _ ↦ 0, fun _ ↦ 1, one_ne_zero, ?_, ?_, by simp⟩
  · simpa using isConvergentQSeries_constHom (M := M) (0 : ℂ)
  · simpa using isConvergentQSeries_constHom (M := M) (1 : ℂ)

lemma isConvergentQSeries_add {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {f g : FormalQSeries F M ℂ} {Ffn Gfn : HilbertHalfSpace F → ℂ}
    (hf : IsConvergentQSeries f Ffn) (hg : IsConvergentQSeries g Gfn) :
    IsConvergentQSeries (f + g) (fun τ ↦ Ffn τ + Gfn τ) := fun τ ↦ by
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ ?_) ((hf τ).1.add (hg τ).1),
    ?_⟩
  · change ‖(f.coeff ν + g.coeff ν) * eF ν.1 τ‖ ≤ ‖f.coeff ν * eF ν.1 τ‖ + ‖g.coeff ν * eF ν.1 τ‖
    rw [add_mul]
    exact norm_add_le _ _
  · convert (hf τ).2.add (hg τ).2 using 1
    ext ν
    change (f.coeff ν + g.coeff ν) * eF ν.1 τ = _
    ring

lemma hasConvergentFracRep_add {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {x y : letI : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
      FractionRing (FormalQSeries F M ℂ)}
    (hx : HasConvergentFracRep (F := F) M x) (hy : HasConvergentFracRep (F := F) M y) :
    HasConvergentFracRep (F := F) M (x + y) := by
  let _ : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
  rcases hx with ⟨N₁, D₁, fN₁, fD₁, hD1, hcN1, hcD1, heq1⟩
  rcases hy with ⟨N₂, D₂, fN₂, fD₂, hD2, hcN2, hcD2, heq2⟩
  refine ⟨N₁ * D₂ + N₂ * D₁, D₁ * D₂, fun τ ↦ fN₁ τ * fD₂ τ + fN₂ τ * fD₁ τ,
    fun τ ↦ fD₁ τ * fD₂ τ, mul_ne_zero hD1 hD2,
    isConvergentQSeries_add (hasSum_formalQSeries_mul hcN1 hcD2) (hasSum_formalQSeries_mul hcN2 hcD1),
    hasSum_formalQSeries_mul hcD1 hcD2, ?_⟩
  rw [heq1, heq2, map_add, map_mul, map_mul, map_mul,
    div_add_div _ _ (algebraMap_qSeries_ne_zero hD1) (algebraMap_qSeries_ne_zero hD2)]
  ring

theorem exists_convergent_qExp_rep_compositum
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    {g_q : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g_q}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp)
    (z : OrbitCompositumRing U.G 𝔫 (orbitBaseClass 𝔫 o)) :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    HasConvergentFracRep (F := F) cp.M_big
      (mapFracFormalQSeries cp.M_big (bigCycToComplex U.G 𝔫 cp.D cp.hD_div).injective
        (orbitCompQExpPub td.qd z)) := by
  let c₀ := orbitBaseClass 𝔫 o
  let _ : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let U_K1 := orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
  let _ : AlgebraicGeometry.IsIntegral U_K1 := isIntegral_orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
  let _ : Algebra U.G.KGlob U_K1.functionField := kGlobAlgOrbitK1 U.G 𝔫 c₀ (muLine P 𝔫)
  let _ : Algebra U.G.KGlob (OrbitEcyc U.G 𝔫) := kGlobAlgOrbitEcyc U.G 𝔫
  let _ : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  let ιℂ := bigCycToComplex U.G 𝔫 cp.D cp.hD_div
  let _ : Nonempty td.qd.ch.W_K1 :=
    ⟨⟨((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point td.qd.ch.τ₀).left (closedPoint ℂ),
      td.qd.ch.hW_K1_pt trivial⟩⟩
  let _ : Algebra Γ(U_K1, td.qd.ch.W_K1) U_K1.functionField :=
    (U_K1.germToFunctionField td.qd.ch.W_K1).hom.toAlgebra
  have _ : IsFractionRing Γ(U_K1, td.qd.ch.W_K1) U_K1.functionField :=
    functionField_isFractionRing_of_isAffineOpen U_K1 td.qd.ch.W_K1 td.qd.ch.hW_K1_aff
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [(orbitCompQExpPub td.qd).map_add, (mapFracFormalQSeries cp.M_big ιℂ.injective).map_add]
    exact hasConvergentFracRep_add hx hy
  | tmul k e =>
    obtain ⟨num, den, hden, hden_eq⟩ := IsFractionRing.div_surjective (A := Γ(U_K1, td.qd.ch.W_K1)) k
    have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero hden
    obtain ⟨Na, Da, hDa0, _, _, hqa, fNa, fDa, hNa_c, hDa_c, _⟩ := td.qd.hqExp_eval_W num
    obtain ⟨Nb, Db, hDb0, _, _, hqb, fNb, fDb, hNb_c, hDb_c, _⟩ := td.qd.hqExp_eval_W den
    have hNb0 : Nb ≠ 0 := fun h0 ↦ by
      have hgerm0 : (U_K1.germToFunctionField td.qd.ch.W_K1).hom den ≠ 0 :=
        (map_ne_zero_iff _ (U_K1.germToFunctionField_injective _)).mpr hden0
      have hq0 : td.qd.qExp ((U_K1.germToFunctionField td.qd.ch.W_K1).hom den) = 0 := by
        rw [hqb, h0, map_zero, zero_div]
      exact hgerm0 (td.qd.qExp.injective (hq0.trans (map_zero _).symm))
    let eC := ιℂ (orbitEcycToBigCyc U.G 𝔫 cp.D cp.hD_div e)
    let N_u := TateCuspData.mapFormalQSeries ιℂ (Na * Db) * FormalQSeries.constHom eC
    let D_u := TateCuspData.mapFormalQSeries ιℂ (Da * Nb)
    have h_inj (x : FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) (hx : x ≠ 0) :
        TateCuspData.mapFormalQSeries ιℂ x ≠ 0 := fun h0 ↦ hx <|
      FormalQSeries.ext (funext fun ν ↦ ιℂ.injective
        ((congrArg (fun q : FormalQSeries F cp.M_big ℂ ↦ q.coeff ν) h0).trans (map_zero ιℂ).symm))
    refine ⟨N_u, D_u, fun τ ↦ (fNa τ * fDb τ) * eC, fun τ ↦ fDa τ * fNb τ,
      h_inj _ (mul_ne_zero hDa0 hNb0), ?_, ?_, ?_⟩
    · have h1 : TateCuspData.mapFormalQSeries ιℂ (Na * Db) =
          TateCuspData.mapFormalQSeries ιℂ Na * TateCuspData.mapFormalQSeries ιℂ Db := by rw [map_mul]
      rw [show N_u = (TateCuspData.mapFormalQSeries ιℂ Na * TateCuspData.mapFormalQSeries ιℂ Db) *
          FormalQSeries.constHom eC by dsimp only [N_u]; rw [h1]]
      exact hasSum_formalQSeries_mul (hasSum_formalQSeries_mul hNa_c hDb_c)
        (isConvergentQSeries_constHom eC)
    · have h1 : TateCuspData.mapFormalQSeries ιℂ (Da * Nb) =
          TateCuspData.mapFormalQSeries ιℂ Da * TateCuspData.mapFormalQSeries ιℂ Nb := by rw [map_mul]
      dsimp only [D_u]; rw [h1]; exact hasSum_formalQSeries_mul hDa_c hNb_c
    · rw [orbitCompQExpPub_tmul, ← hden_eq, map_div₀, map_mul,
        show algebraMap Γ(U_K1, td.qd.ch.W_K1) U_K1.functionField num =
          (U_K1.germToFunctionField td.qd.ch.W_K1).hom num from rfl,
        show algebraMap Γ(U_K1, td.qd.ch.W_K1) U_K1.functionField den =
          (U_K1.germToFunctionField td.qd.ch.W_K1).hom den from rfl,
        hqa, hqb, map_div₀]
      have hc : mapFracFormalQSeries cp.M_big ιℂ.injective
          (algebraMap (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) _
            (FormalQSeries.constHom (orbitEcycToBigCyc U.G 𝔫 cp.D cp.hD_div e))) =
          algebraMap (FormalQSeries F cp.M_big ℂ) _ (FormalQSeries.constHom eC) := by
        rw [mapFracFormalQSeries_algebraMap]; congr 1; apply FormalQSeries.ext; ext ν
        change ιℂ (if ν = PosSupport.zero cp.M_big then orbitEcycToBigCyc U.G 𝔫 cp.D cp.hD_div e else 0) =
          if ν = PosSupport.zero cp.M_big then eC else 0
        split_ifs
        · rfl
        · exact map_zero ιℂ
      rw [hc, map_div₀ (mapFracFormalQSeries cp.M_big ιℂ.injective),
        map_div₀ (mapFracFormalQSeries cp.M_big ιℂ.injective),
        mapFracFormalQSeries_algebraMap, mapFracFormalQSeries_algebraMap,
        mapFracFormalQSeries_algebraMap, mapFracFormalQSeries_algebraMap]
      have heqD : algebraMap (FormalQSeries F cp.M_big ℂ)
            (FractionRing (FormalQSeries F cp.M_big ℂ)) D_u =
          algebraMap (FormalQSeries F cp.M_big ℂ) _ (TateCuspData.mapFormalQSeries ιℂ Da) *
          algebraMap (FormalQSeries F cp.M_big ℂ) _ (TateCuspData.mapFormalQSeries ιℂ Nb) := by
        dsimp only [D_u]; rw [map_mul, map_mul]
      have heqN : algebraMap (FormalQSeries F cp.M_big ℂ)
            (FractionRing (FormalQSeries F cp.M_big ℂ)) N_u =
          algebraMap (FormalQSeries F cp.M_big ℂ) _ (TateCuspData.mapFormalQSeries ιℂ Na) *
          algebraMap (FormalQSeries F cp.M_big ℂ) _ (TateCuspData.mapFormalQSeries ιℂ Db) *
          algebraMap (FormalQSeries F cp.M_big ℂ) _ (FormalQSeries.constHom eC) := by
        dsimp only [N_u]; rw [map_mul, map_mul, map_mul]
      rw [heqD, heqN]
      field_simp [algebraMap_qSeries_ne_zero (h_inj _ hDa0),
        algebraMap_qSeries_ne_zero (h_inj _ hNb0), algebraMap_qSeries_ne_zero (h_inj _ hDb0)]

end ConvergentFracHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
