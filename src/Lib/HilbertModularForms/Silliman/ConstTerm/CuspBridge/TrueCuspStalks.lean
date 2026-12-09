module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueCuspMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.UnramifiedOrbitCover
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.CuspChartSplitO
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.AuxSetup
import Mathlib.Tactic.HaveI

/-!
# Completed-Stalk Identification, Stabilizer Invariants, and `hCharts` on `levelCoverTrue`

Adapts `CuspMap/CuspChartSplitO.lean` to `TrueSetup P p 𝔫` and `levelCoverTrue U 𝔫`:
1. `trueSetup_tameTransChar_sep` & `formalRingQ0Lat_stabInvariants_of_trueSetup`:
   `TrueSetup` analogues of `enlargedMAux_tameTransChar_sep` and
   `formalRingQ0Lat_stabInvariants_of_enlargedMAux` over any `U.S.OUnr`-algebra `A`
   (simultaneously covering `U.S.OUnr`, `FractionRing U.S.OUnr`, `cuspPointRing`, and char-`p`
   residue fields, without inverting `|Stab|`).
2. `trueCuspFiberIndex_equiv_diaOrbit`: identifies `CuspFiberIndex` with the single `G_dia`-orbit
   at both closed char-`p` and generic char-`0` boundary points under `hsep`.
3. `TrueCuspStalkIdentOfTateEval` → `S7CuspStalkFormalIdentData` → `hCharts_of_trueCuspStalkIdent`
   (`S7OLevelCuspChartInput`) & `cuspSplit_of_trueCover`: checks `hcomm_factor` directly against
   `E.factorHom` (independent of `hpos`) via `toS7CuspMapOInput_comp_proj`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits NumberField Opposite TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge

/-! ### 1. Stabilizer Invariants Over Any `U.S.OUnr`-Algebra for `TrueSetup P p 𝔫` -/

section TrueSetupStabInvariants

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `TrueSetup` analogue of `enlargedMAux_tameTransChar_sep`: any additive `ℤ`-pairing vanishing
mod `d ∣ primeToPAbsNorm p 𝔫` on `L_small` and separating `L_big \ L_small` mod `d` yields a tame
character family `χ` into `Aˣ` for ANY `U.S.OUnr`-algebra `A` with `IsUnit ((χ t ν : A) - 1)`. -/
theorem trueSetup_tameTransChar_sep
    {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (U : TrueSetup P p 𝔫) {d : ℕ} (hd : d ∣ primeToPAbsNorm p 𝔫)
    (A : Type*) [CommRing A] [Algebra U.S.OUnr A]
    {L_small L_big : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {N : Type*} (pair : N → PosSupport M_hi → ℤ)
    (hpair_zero : ∀ t, pair t (PosSupport.zero M_hi) = 0)
    (hpair_add : ∀ t ν₁ ν₂, pair t (PosSupport.add ν₁ ν₂) = pair t ν₁ + pair t ν₂)
    (hpair_triv : ∀ t ν, ν.1 ∈ L_small → (d : ℤ) ∣ pair t ν)
    (hpair_sep : ∀ ν, ν.1 ∈ L_big → ν.1 ∉ L_small → ∃ t : N, ¬ (d : ℤ) ∣ pair t ν) :
    ∃ χ : N → PosSupport M_hi → Aˣ,
      (∀ t, χ t (PosSupport.zero M_hi) = 1) ∧
      (∀ t ν₁ ν₂, χ t (PosSupport.add ν₁ ν₂) = χ t ν₁ * χ t ν₂) ∧
      (∀ t ν, ν.1 ∈ L_small → χ t ν = 1) ∧
      (∀ ν, ν.1 ∈ L_big → ν.1 ∉ L_small → ∃ t : N, IsUnit ((χ t ν : A) - 1)) := by
  obtain ⟨ζ, hprim, -, -, hz⟩ := exists_primitiveRoot_OUnr_trueSetup U hd
  let ζA : Aˣ := Units.map (algebraMap U.S.OUnr A).toMonoidHom ζ
  have hζd : ζA ^ (d : ℤ) = 1 := by
    apply Units.ext
    rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.coe_map]
    change (algebraMap U.S.OUnr A ζ) ^ d = 1
    rw [← RingHom.map_pow, hprim.pow_eq_one, RingHom.map_one]
  refine ⟨fun t ν ↦ ζA ^ pair t ν, fun t ↦ by dsimp only; rw [hpair_zero, zpow_zero],
    fun t ν₁ ν₂ ↦ by dsimp only; rw [hpair_add, zpow_add], fun t ν hν ↦ ?_, fun ν hbig hsmall ↦ ?_⟩
  · dsimp only
    obtain ⟨q, hq⟩ := hpair_triv t ν hν
    rw [hq, zpow_mul, hζd, one_zpow]
  · obtain ⟨t, ht⟩ := hpair_sep ν hbig hsmall
    refine ⟨t, ?_⟩
    have hu := (hz (pair t ν) ht).map (algebraMap U.S.OUnr A)
    have hm : Units.map (algebraMap U.S.OUnr A).toMonoidHom (ζ ^ pair t ν) = ζA ^ pair t ν :=
      map_zpow (Units.map (algebraMap U.S.OUnr A).toMonoidHom) ζ (pair t ν)
    have hval : algebraMap U.S.OUnr A (((ζ ^ pair t ν : U.S.OUnrˣ) : U.S.OUnr) - 1) =
        ((ζA ^ pair t ν : Aˣ) : A) - 1 := by
      rw [RingHom.map_sub, RingHom.map_one, ← hm]
      rfl
    rwa [hval] at hu

/-- Combined stabilizer invariants (`1 → N_trans → Stab → U₁/U' → 1`) over ANY `U.S.OUnr`-algebra
`A` for `U : TrueSetup P p 𝔫`. -/
theorem formalRingQ0Lat_stabInvariants_of_trueSetup
    {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (U : TrueSetup P p 𝔫) {d : ℕ} (hd : d ∣ primeToPAbsNorm p 𝔫)
    (A : Type*) [CommRing A] [Algebra U.S.OUnr A]
    {L_small L_big : Submodule ℤ F} (hL_le : L_small ≤ L_big)
    {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_big : L_big ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U' U₁ : Subgroup (𝓞 F)ˣ} (hle : U' ≤ U₁)
    {hU₁ : U₁ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL_small : ∀ u ∈ U₁, ∀ ν ∈ L_small, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_small}
    {hUL_big : ∀ u ∈ U₁, ∀ ν ∈ L_big, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_big}
    {N : Type*} (pair : N → PosSupport M_hi → ℤ)
    (hpair_zero : ∀ t, pair t (PosSupport.zero M_hi) = 0)
    (hpair_add : ∀ t ν₁ ν₂, pair t (PosSupport.add ν₁ ν₂) = pair t ν₁ + pair t ν₂)
    (hpair_triv : ∀ t ν, ν.1 ∈ L_small → (d : ℤ) ∣ pair t ν)
    (hpair_sep : ∀ ν, ν.1 ∈ L_big → ν.1 ∉ L_small → ∃ t : N, ¬ (d : ℤ) ∣ pair t ν) :
    ∃ (χ : N → PosSupport M_hi → Aˣ)
      (hχ_zero : ∀ t, χ t (PosSupport.zero M_hi) = 1)
      (hχ_add : ∀ t ν₁ ν₂, χ t (PosSupport.add ν₁ ν₂) = χ t ν₁ * χ t ν₂),
      Nonempty
        ((formalRingQ0LatTransInvariants (L_big := L_big) (M_hi := M_hi) (hL_big := hL_big)
            (U := U') (hU := hle.trans hU₁) (hUL_big := fun u hu ↦ hUL_big u (hle hu))
            χ hχ_zero hχ_add ⊓
          formalRingQ0LatUnitInvariants (L := L_big) (M_hi := M_hi) (hL := hL_big) hle
            (hU₁ := hU₁) (hUL₁ := hUL_big) A :
          Subring (FormalRingQ0Lat L_big M_hi hL_big U' (hle.trans hU₁)
            (fun u hu ↦ hUL_big u (hle hu)) A)) ≃+*
          FormalRingQ0Lat L_small M_hi (hL_le.trans hL_big) U₁ hU₁ hUL_small A) := by
  obtain ⟨χ, hχ_zero, hχ_add, hχ_triv, hχ_sep⟩ :=
    trueSetup_tameTransChar_sep U hd A pair hpair_zero hpair_add hpair_triv hpair_sep
  exact ⟨χ, hχ_zero, hχ_add,
    ⟨formalRingQ0Lat_stabInvariants_equiv hL_le hle (hU₁ := hU₁) (hUL_small := hUL_small)
      (hUL_big := hUL_big) χ hχ_zero hχ_add hχ_triv hχ_sep⟩⟩

end TrueSetupStabInvariants

/-! ### 2. `hpos`-Independent Completed-Stalk Identification & `hCharts` on `levelCoverTrue` -/

section TrueCuspStalks

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Single-orbit identification of `CuspFiberIndex` on `quotient (levelCoverTrue U 𝔫).σY'` at both
closed char-`p` and generic char-`0` boundary points under mod-`𝔭` separation `hsep`. -/
def trueCuspFiberIndex_equiv_diaOrbit (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {Q : S7QuotientProjModel (levelCoverTrue U 𝔫)}
    (OC : S7OrbitCuspChartData P (levelCoverTrue U 𝔫) Q)
    (hsep : ∀ c₁ c₂ : CuspPUnramFin p 𝔫, ¬ (cuspDiaSetoid p 𝔫).r c₁ c₂ →
      OC.toMultiCuspTateModel.sec c₁ (closedPoint (levelCoverTrue U 𝔫).E.O') ≠
        OC.toMultiCuspTateModel.sec c₂ (closedPoint (levelCoverTrue U 𝔫).E.O'))
    {c₀ : CuspPUnramFin p 𝔫} {y : quotient (levelCoverTrue U 𝔫).σY'}
    (hy : y ∈ Set.range (OC.toMultiCuspTateModel.sec c₀).base) :
    CuspFiberIndex OC.toMultiCuspTateModel.sec y ≃
      { c : CuspPUnramFin p 𝔫 // (cuspDiaSetoid p 𝔫).r c c₀ } :=
  cuspFiberIndex_equiv_diaOrbit OC.toMultiCuspTateModel hsep hy

/-- Completed-stalk identification datum at a boundary point `y : quotient (levelCoverTrue U 𝔫).σY'`
conditioned on `hpos : HPosProp F p 𝔫`, matched directly against `(E hpos).factorHom r i.1`. -/
structure TrueCuspStalkIdentOfTateEval (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {Q : S7QuotientProjModel (levelCoverTrue U 𝔫)}
    (OC : S7OrbitCuspChartData P (levelCoverTrue U 𝔫) Q)
    (H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q)
    (hpos : HPosProp F p 𝔫)
    (E : S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC) H hpos)
    (r : Fin H.m) (y : ↥(quotient (levelCoverTrue U 𝔫).σY')) : Type 1 where
  Lat : CuspFiberIndex OC.toMultiCuspTateModel.sec y → Submodule ℤ F
  M_hi : CuspFiberIndex OC.toMultiCuspTateModel.sec y → (FractionalIdeal (𝓞 F)⁰ F)ˣ
  hLat : ∀ i, Lat i ≤ ((M_hi i : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ
  U_grp : CuspFiberIndex OC.toMultiCuspTateModel.sec y → Subgroup (𝓞 F)ˣ
  hU : ∀ i, U_grp i ≤ NumberField.totallyPositiveIntegerUnits (K := F)
  hUL : ∀ i, ∀ u ∈ U_grp i, ∀ ν ∈ Lat i, ((u : (𝓞 F)ˣ) : F) * ν ∈ Lat i
  ρ_ring : ∀ i : CuspFiberIndex OC.toMultiCuspTateModel.sec y,
    AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
        ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y) →+*
      FormalRingQ0Lat (Lat i) (M_hi i) (hLat i) (U_grp i) (hU i) (hUL i)
        (cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.sBase y)
  hρ_ring_O : ∀ (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y) (c : (levelCoverTrue U 𝔫).E.O'),
    (ρ_ring i (globalToCompletedStalk (quotient (levelCoverTrue U 𝔫).σY') y
        (Q.sBase.appTop ((Scheme.ΓSpecIso (.of (levelCoverTrue U 𝔫).E.O')).inv c)))).1.1 =
      FormalQSeries.constHom (algebraMap (levelCoverTrue U 𝔫).E.O'
        (cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.sBase y) c)
  hρ_ring_const : ∀ (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y)
      (a : AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
        ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y)),
    FormalQSeries.constCoeffHom (ρ_ring i a).1.1 =
      secCompletedEval Q.sBase (OC.toMultiCuspTateModel.sec i.1)
        (OC.toMultiCuspTateModel.hsec_over i.1) i.2 a
  ρFR : NarrowRayClassGroup 𝔫 →* AddMonoid.End
    (∀ i : CuspFiberIndex OC.toMultiCuspTateModel.sec y,
      FormalRingQ0Lat (Lat i) (M_hi i) (hLat i) (U_grp i) (hU i) (hUL i)
        (cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.sBase y))
  hconst_eq_rayClassMk : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
      (x : CuspFiberIndex OC.toMultiCuspTateModel.sec y →
        cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.sBase y)
      (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y),
    (ρFR (rayClassMk (narrowRayModulus 𝔫) 𝔞) (fun j ↦ formalRingQ0LatConstSplit
        (L := Lat j) (M_hi := M_hi j) (hL := hLat j) (U := U_grp j) (hU := hU j) (hUL := hUL j)
        (cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.sBase y) (x j)) i).1.1 =
      FormalQSeries.constHom
        (algebraMap (levelCoverTrue U 𝔫).E.O' (cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.sBase y)
            (cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 i.1) *
          x ⟨cuspDiaAct p 𝔞 i.1, by
            have hsec : OC.toMultiCuspTateModel.sec (cuspDiaAct p 𝔞 i.1) =
                OC.toMultiCuspTateModel.sec i.1 :=
              sec_cuspDiaAct (sec := OC.toMultiCuspTateModel.sec) OC.hsec_dia 𝔞 i.1
            change y ∈ Set.range (OC.toMultiCuspTateModel.sec (cuspDiaAct p 𝔞 i.1)).base
            rw [hsec]; exact i.2⟩)
  eℰ : AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
      ((H.ℰ_O r).presheaf.stalk y) ≃+
    (∀ i : CuspFiberIndex OC.toMultiCuspTateModel.sec y,
      FormalRingQ0Lat (Lat i) (M_hi i) (hLat i) (U_grp i) (hU i) (hUL i)
        (cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.sBase y))
  heℰ_act : ∀ (a : AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
      ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y)) x i,
    (eℰ (a • x) i).1.1 = (ρ_ring i a).1.1 * (eℰ x i).1.1
  heℰ_eq : ∀ g x, eℰ (adicCompletionAction _ (stalkAction y (H.ρℰ_O r)) g x) = ρFR g (eℰ x)
  hcomm_eval :
    letI : IsProper Q.sBase := isProper_quotient_sBase (levelCoverTrue U 𝔫) Q
    ∀ x (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y),
      FormalQSeries.constCoeffHom (eℰ x i).1.1 =
        cuspFactorCompletedStalkEquiv Q.sBase (OC.toMultiCuspTateModel.sec i.1)
          (OC.toMultiCuspTateModel.hsec_over i.1) i.2
          (AdicCompletion.map (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
            ((E.factorHom r i.1).stalkₗ y) x)

/-- Converts `TrueCuspStalkIdentOfTateEval` into `S7CuspStalkFormalIdentData` for any `hpos`,
discharging `hcomm_factor` via `S7TateConstTermEvalData.toS7CuspMapOInput_comp_proj`. -/
def TrueCuspStalkIdentOfTateEval.toFormalIdentData
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {Q : S7QuotientProjModel (levelCoverTrue U 𝔫)}
    {OC : S7OrbitCuspChartData P (levelCoverTrue U 𝔫) Q}
    {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q}
    (E : ∀ hpos : HPosProp F p 𝔫, S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC) H hpos)
    {hpos : HPosProp F p 𝔫} {r : Fin H.m} {y : ↥(quotient (levelCoverTrue U 𝔫).σY')}
    (T : TrueCuspStalkIdentOfTateEval U 𝔫 OC H hpos (E hpos) r y) :
    S7CuspStalkFormalIdentData (mkOLevelBoundaryData_ofTateEval P OC H E) hpos r y where
  Lat := T.Lat
  M_hi := T.M_hi
  hLat := T.hLat
  U := T.U_grp
  hU := T.hU
  hUL := T.hUL
  ρ_ring := T.ρ_ring
  hρ_ring_O := T.hρ_ring_O
  hρ_ring_const := T.hρ_ring_const
  ρFR := T.ρFR
  hconst_eq_rayClassMk := T.hconst_eq_rayClassMk
  eℰ := T.eℰ
  heℰ_act := T.heℰ_act
  heℰ_eq := T.heℰ_eq
  hcomm_factor x i := by
    let : IsProper Q.sBase := isProper_quotient_sBase (levelCoverTrue U 𝔫) Q
    let CB := trueClosedBoundary U 𝔫 OC
    let := CB.instCommRingAO
    let := CB.instAlgAO
    let := cuspBdryModule (2 * r.1 + 1 : ℤ) CB.σ_O
    have hproj : ((S7TateConstTermEvalData.toS7CuspMapOInput P E).φ_O hpos r ≫
        cuspSkyscraperProj (2 * r.1 + 1 : ℤ) CB i.1) = (E hpos).factorHom r i.1 :=
      S7TateConstTermEvalData.toS7CuspMapOInput_comp_proj P E hpos r i.1
    exact (T.hcomm_eval x i).trans
      (congrArg (cuspFactorCompletedStalkEquiv Q.sBase (OC.toMultiCuspTateModel.sec i.1)
          (OC.toMultiCuspTateModel.hsec_over i.1) i.2)
        (congrArg (fun f : H.ℰ_O r ⟶ cuspFactorSheaf OC.toMultiCuspTateModel.sec i.1 ↦
          AdicCompletion.map (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
            (f.stalkₗ y) x) hproj.symm))

/-- Produces `hCharts` (`∀ hpos r y, ... → Nonempty (S7OLevelCuspChartInput ...)`) directly from
`TrueCuspStalkIdentOfTateEval`. -/
theorem hCharts_of_trueCuspStalkIdent
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {Q : S7QuotientProjModel (levelCoverTrue U 𝔫)}
    {OC : S7OrbitCuspChartData P (levelCoverTrue U 𝔫) Q}
    {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q}
    {E : ∀ hpos : HPosProp F p 𝔫, S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC) H hpos}
    (hIdent : ∀ (hpos : HPosProp F p 𝔫) (r : Fin H.m) (y : ↥(quotient (levelCoverTrue U 𝔫).σY')),
      y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base →
        Nonempty (TrueCuspStalkIdentOfTateEval U 𝔫 OC H hpos (E hpos) r y)) :
    ∀ hpos (r : Fin H.m) (y : ↥(quotient (levelCoverTrue U 𝔫).σY')),
      y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base →
        Nonempty (S7OLevelCuspChartInput (mkOLevelBoundaryData_ofTateEval P OC H E) hpos r y) :=
  fun hpos r y hy ↦ ⟨((hIdent hpos r y hy).some.toFormalIdentData E).toS7OLevelCuspChartInput⟩

/-- End-to-end `CuspSplit` discharge on EVERY `Y_{extRing (levelCoverTrue U 𝔫).E R}` from
`TrueCuspStalkIdentOfTateEval`. -/
theorem cuspSplit_of_trueCover
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {Q : S7QuotientProjModel (levelCoverTrue U 𝔫)}
    {OC : S7OrbitCuspChartData P (levelCoverTrue U 𝔫) Q}
    {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q}
    {E : ∀ hpos : HPosProp F p 𝔫, S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC) H hpos}
    (hIdent : ∀ (hpos : HPosProp F p 𝔫) (r : Fin H.m) (y : ↥(quotient (levelCoverTrue U 𝔫).σY')),
      y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base →
        Nonempty (TrueCuspStalkIdentOfTateEval U 𝔫 OC H hpos (E hpos) r y))
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : HPosProp F p 𝔫)
    (r : Fin H.m)
    (y' : ((mkOLevelBoundaryData_ofTateEval P OC H E).toQuotientBoundarySheafData.toBaseChangeInput
      R hpos).Y)
    (hy' : y' ∈ Set.range
      ((mkOLevelBoundaryData_ofTateEval P OC H E).toQuotientBoundarySheafData.toBaseChangeInput
        R hpos).iBdry.base) :
    ((mkOLevelBoundaryData_ofTateEval P OC H E).toQuotientBoundarySheafData.toBaseChangeInput
      R hpos).CuspSplit r y' :=
  cuspSplit_of_design2_cuspMap (mkOLevelBoundaryData_ofTateEval P OC H E)
    (fun hpos' r' y hy ↦ ⟨(hIdent hpos' r' y hy).some.toFormalIdentData E⟩)
    R hpos r y' hy'

end TrueCuspStalks

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
