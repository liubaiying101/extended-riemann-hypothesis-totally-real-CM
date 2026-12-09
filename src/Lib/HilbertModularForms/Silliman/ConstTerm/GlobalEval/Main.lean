module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueComplexEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.DiamondEquiv
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.GammaEquiv
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.CrossAutomorphy
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitAbelianMatch
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination

/-!
# Unconditional `GlobalComplexHodgeEvalData` on `mkTrueSetup P p 𝔫` (`GlobalEval/Main`)

Exports:
1. **`evalDataGlob_trueSetup`**: unconditional `GlobalComplexHodgeEvalData` on
   `mkTrueSetup P p 𝔫` for ALL primes `p` (including `p = 2`), ALL totally real number fields `F`
   with `2 ≤ [F : ℚ]`, `P : PolarizationData F`, `𝔫 : (Ideal (𝓞 F))⁰`, and `hpos : HPosProp F p 𝔫`.
2. **`normFactor_mul_evalHodgeRaw_evalDataGlob_trueSetup`**: directly relates
   `normFactor P (k : ℤ) c * evalHodgeRaw ((evalDataGlob_trueSetup ...).ofCanonicalEmbedding ... φO hφO) k s c τ`
   to the unrescaled complex Hodge evaluation on `famUnres_trueSetup P p 𝔫 c`, yielding the exact
   `√N`-free rational factor `(N(P.t c)⁻¹)^k * evalViaTriv₁ ...`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section MainExport

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Unconditional `GlobalComplexHodgeEvalData` on `mkTrueSetup P p 𝔫`** for ALL primes `p`
(including `p = 2`), ALL totally real number fields `F` with `2 ≤ [F : ℚ]`, `P`, `𝔫`, `hpos`. -/
def evalDataGlob_trueSetup (hg : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) (hpos : HPosProp F p 𝔫) :
    GlobalComplexHodgeEvalData (mkTrueSetup P p 𝔫).G 𝔫
      (trueCoverHodgeLinInput_trueSetup P p 𝔫).ω_glob
      (trueCoverHodgeLinInput_trueSetup P p 𝔫).lin_glob
      (mkTrueSetup P p 𝔫).G.ιO := by
  have _ := hg
  have _ := hpos
  exact
    { fam := fam_trueSetup P p 𝔫
      q_glob := q_glob_trueSetup P p 𝔫
      hq_glob_over := hq_glob_over_trueSetup P p 𝔫
      eω_glob := eω_glob_trueSetup P p 𝔫
      hgamma₁_glob := hgamma₁_glob_trueSetup P p 𝔫
      hdia₁_glob := hdia₁_glob_trueSetup P p 𝔫 }

private lemma evalViaTriv₁_cast_evalData {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux} {hg : 2 ≤ Module.finrank ℚ F}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (Q : S7QuotientProjModel (levelCoverTrue U 𝔫))
    (ω_glob : InvertibleSheaf (yTrueAbelianOpenμ U.G 𝔫).toScheme)
    (lin_glob : SheafLinearization
      (restrictAction (yTrueActμ U.G 𝔫) (isInvariant_yTrueAbelianOpenμ U.G 𝔫)) ω_glob.obj)
    (m : ℕ) (hm : 0 < m) (φO : (levelCoverTrue U 𝔫).E.O' →+* ℂ)
    {ι : U.G.OGlob →+* ℂ} (hφO : φO.comp (trueToUnr U 𝔫) = ι)
    (Gdata : GlobalComplexHodgeEvalData U.G 𝔫 ω_glob lin_glob ι)
    (fam₀ : NarrowClassGroup F → HodgePullbackFamily F)
    (α : NarrowClassGroup F → ℂ) (hα : ∀ c, α c ≠ 0)
    (hfam : Gdata.fam = fun c ↦ rescaleHodgePullbackFamily (fam₀ c) (α c) (hα c))
    (k : ℕ)
    (s : Γ((TauCeti.tensorPow (mkS7HodgeSheafODataTrue hg U 𝔫 Q ω_glob lin_glob m hm).ω k).obj, ⊤))
    (c : NarrowClassGroup F) (τ : HilbertHalfSpace F) :
    let C := (hφO.symm ▸ Gdata).toComplexHodgeEvalData U 𝔫 Q ω_glob lin_glob m hm φO
    ∃ (q₀ : (fam₀ c).Y ⟶ (mkS7HodgeSheafODataTrue hg U 𝔫 Q ω_glob lin_glob m hm).U'.toScheme)
      (eω₀ : (InvertibleSheaf.pullback ((fam₀ c).U.ι ≫ q₀)).obj
          (mkS7HodgeSheafODataTrue hg U 𝔫 Q ω_glob lin_glob m hm).ω ≅
        (InvertibleSheaf.pullback (fam₀ c).p_U).obj
          (globalHodgeLine (fam₀ c).S (fam₀ c).A (fam₀ c).g)),
      HEq q₀ (C.q c) ∧ HEq eω₀ (C.eω c) ∧
      evalHodgeRaw C k s c τ =
        (((α c) ^ (fam₀ c).g)⁻¹) ^ k *
          evalViaTriv₁ ((fam₀ c).D.η τ ≫ (fam₀ c).U.ι ≫ q₀)
            (fiberTriv₁ (mkS7HodgeSheafODataTrue hg U 𝔫 Q ω_glob lin_glob m hm).ω
              (fam₀ c) q₀ eω₀ τ) k s := by
  subst hφO
  cases Gdata with
  | mk fam q_glob hq_glob_over eω_glob hgamma₁_glob hdia₁_glob =>
    dsimp only at hfam
    subst hfam
    intro C
    refine ⟨C.q c, C.eω c, HEq.rfl, HEq.rfl, ?_⟩
    rw [evalHodgeRaw_eq_evalViaTriv₁]
    exact evalViaTriv₁_rescale (mkS7HodgeSheafODataTrue hg U 𝔫 Q ω_glob lin_glob m hm).ω
      (fam₀ c) (C.q c) (C.eω c) (α c) (hα c) τ k s

private theorem famUnres_trueSetup_g (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    (famUnres_trueSetup P p 𝔫 c).g = Module.finrank ℚ F := rfl

/-- **Comparison between rescaled `evalHodgeRaw` and unrescaled `evalViaTriv₁`:**
multiplying `evalHodgeRaw` on `(evalDataGlob_trueSetup ...).ofCanonicalEmbedding ... φO hφO` by
`normFactor P (k : ℤ) c` yields the exact factor
`(N(P.t c)⁻¹ * (√|disc(F)|)⁻¹) ^ k` times the unrescaled `evalViaTriv₁` on `famUnres_trueSetup`,
cancelling `(rmThetaDualBasisMatrix (P.t c) he).det = ± N(P.t c) * √|disc(F)|` in all weights `k`. -/
theorem normFactor_mul_evalHodgeRaw_evalDataGlob_trueSetup
    {hg : 2 ≤ Module.finrank ℚ F} (P : PolarizationData F)
    (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) (hpos : HPosProp F p 𝔫)
    (Q : S7QuotientProjModel (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫))
    (m : ℕ) (hm : 0 < m)
    (φO : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' →+* ℂ)
    (hφO : φO.comp (trueToUnr (mkTrueSetup P p 𝔫) 𝔫) = (mkTrueSetup P p 𝔫).G.ιO)
    (k : ℕ)
    (s : Γ((TauCeti.tensorPow (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 Q
      (trueCoverHodgeLinInput_trueSetup P p 𝔫).ω_glob
      (trueCoverHodgeLinInput_trueSetup P p 𝔫).lin_glob m hm).ω k).obj, ⊤))
    (c : NarrowClassGroup F) (τ : HilbertHalfSpace F) :
    let U := mkTrueSetup P p 𝔫
    let ω_glob := (trueCoverHodgeLinInput_trueSetup P p 𝔫).ω_glob
    let lin_glob := (trueCoverHodgeLinInput_trueSetup P p 𝔫).lin_glob
    let C := (evalDataGlob_trueSetup hg P p 𝔫 hpos).ofCanonicalEmbedding U 𝔫 Q ω_glob lin_glob m hm φO hφO
    ∃ (q₀ : (famUnres_trueSetup P p 𝔫 c).Y ⟶ (mkS7HodgeSheafODataTrue hg U 𝔫 Q ω_glob lin_glob m hm).U'.toScheme)
      (eω₀ : (InvertibleSheaf.pullback ((famUnres_trueSetup P p 𝔫 c).U.ι ≫ q₀)).obj
          (mkS7HodgeSheafODataTrue hg U 𝔫 Q ω_glob lin_glob m hm).ω ≅
        (InvertibleSheaf.pullback (famUnres_trueSetup P p 𝔫 c).p_U).obj
          (globalHodgeLine (famUnres_trueSetup P p 𝔫 c).S (famUnres_trueSetup P p 𝔫 c).A
            (famUnres_trueSetup P p 𝔫 c).g)),
      HEq q₀ (C.q c) ∧ HEq eω₀ (C.eω c) ∧
      normFactor P (k : ℤ) c * evalHodgeRaw C k s c τ =
        ((((FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ)⁻¹ *
            ((Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)⁻¹)) ^ k) *
          evalViaTriv₁ ((famUnres_trueSetup P p 𝔫 c).D.η τ ≫ (famUnres_trueSetup P p 𝔫 c).U.ι ≫ q₀)
            (fiberTriv₁ (mkS7HodgeSheafODataTrue hg U 𝔫 Q ω_glob lin_glob m hm).ω
              (famUnres_trueSetup P p 𝔫 c) q₀ eω₀ τ) k s := by
  intro U ω_glob lin_glob C
  obtain ⟨q₀, eω₀, hq₀, heω₀, hev⟩ := evalViaTriv₁_cast_evalData (hg := hg) U 𝔫 Q ω_glob lin_glob m hm
    φO hφO (evalDataGlob_trueSetup hg P p 𝔫 hpos)
    (famUnres_trueSetup P p 𝔫) (fun c' ↦ (normFactorScale P c')⁻¹ * discrScale F)
    (fun c' ↦ mul_ne_zero (inv_ne_zero (normFactorScale_ne_zero P c')) (discrScale_ne_zero F))
    rfl k s c τ
  refine ⟨q₀, eω₀, hq₀, heω₀, ?_⟩
  dsimp only [C, GlobalComplexHodgeEvalData.ofCanonicalEmbedding]
  rw [hev, ← mul_assoc, famUnres_trueSetup_g P p 𝔫 c]
  congr 1
  rw [mul_pow, mul_inv, mul_pow, discrScale_pow_finrank F, mul_pow]
  have hnorm := normFactorScale_inv_pow_inv_mul_normFactor P c card_infinitePlace_eq_finrank k
  linear_combination ((Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)⁻¹) ^ k * hnorm

/-- Complex-point compatibility of `trueCoverHodgeLinInput_trueSetup.factorToAugOpen`:
sends `yOrbAbelianComplexPt ... τ ≫ (yTrueSubOpenIsoμ ...).inv` via `finiteToAbelianOfRmMinCompactAug`
to `(U.G.X c_j).ηU (orbitElem ... j.1 j.2 • τ)`. -/
theorem yOrbAbelianComplexPt_comp_factorToAugOpen_finiteToAbelian
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (τ : HilbertHalfSpace F) :
    let U := mkTrueSetup P p 𝔫
    let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
    yOrbAbelianComplexPt U.G 𝔫 (orbitBaseClass 𝔫 o) τ ≫
        (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).inv ≫
        (trueCoverHodgeLinInput_trueSetup P p 𝔫).factorToAugOpen o q j ≫
        finiteToAbelianOfRmMinCompactAug (U.G.X c_j) (U.G.C_aug c_j) (U.G.hA3 c_j) =
      (U.G.X c_j).ηU (orbitElem U.G 𝔫 (orbitBaseClass 𝔫 o) j.1 j.2 • τ) := by
  let U := mkTrueSetup P p 𝔫
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  dsimp only
  rw [trueCoverHodgeLinInput_trueSetup_factorToAugOpen_comp_finiteToAbelian P p 𝔫 o q j,
    Iso.inv_hom_id_assoc]
  exact yOrbAbelianComplexPt_comp_orbToAbelian U.G 𝔫 o j τ

end MainExport

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
