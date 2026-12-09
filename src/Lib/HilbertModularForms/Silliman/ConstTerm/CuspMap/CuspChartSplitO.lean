module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.CuspStalkIdent
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.MultiCuspCharts
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspStabilizerInvariants
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.EnlargedMAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.OLevelCuspSplit
import Mathlib.Tactic.HaveI

/-!
# `S7OLevelCuspChartInput` and `cuspSplit` Construction

Constructs `S7OLevelCuspChartInput` and `cuspSplit` over any abstract `S7LevelCoverInput` /
`S7QuotientProjModel` / `S7OLevelBoundaryData`:
1. `enlargedMAux_tameTransChar_sep` & `formalRingQ0Lat_stabInvariants_of_enlargedMAux`:
   combines `EnlargedMAux` (`exists_primitiveRoot_OUnr_of_dvd_primeToPAbsNorm`) with
   `CuspStabilizerInvariants.formalRingQ0Lat_stabInvariants_equiv` over any `U.S.OUnr`-algebra `A`
   (simultaneously covering `U.S.OUnr`, `FractionRing U.S.OUnr`, `cuspPointRing`, and char-`p`
   residue fields, without inverting `|Stab|`).
2. `cuspFiberIndex_equiv_diaOrbit`: identifies `CuspFiberIndex M.sec y` with the single
   `G_dia`-orbit `{ c // (cuspDiaSetoid p 𝔫).r c c₀ }` via `ModPCuspSep` at both closed char-`p`
   and generic char-`0` boundary points.
3. `S7CuspStalkFormalIdentData` → `S7OLevelCuspChartInput` → `cuspSplit_of_design2_cuspMap`:
   constructs all `𝒬`-side fields (`I`, `R_i`, `ρR`, `e𝒬`, `he𝒬_act`, `he𝒬_eq`, `hcomm`) via
   `CuspStalkIdent` at both closed char-`p` and generic char-`0` points, and passes to
   `OLevelCuspSplit.cuspSplit_of_oLevel_charts`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits NumberField Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap

section EnlargedMAuxStabInvariants

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- From `EnlargedMAux`, any additive `ℤ`-pairing vanishing mod `d ∣ primeToPAbsNorm p 𝔫` on
`L_small` and separating `L_big \ L_small` mod `d` yields a tame character family `χ` into `Aˣ`
(for ANY `U.S.OUnr`-algebra `A`, covering `U.S.OUnr`, `FractionRing U.S.OUnr`, `cuspPointRing`,
and char-`p` residue fields uniformly) satisfying `hχ_sep` with `IsUnit ((χ t ν : A) - 1)`. -/
theorem enlargedMAux_tameTransChar_sep
    {P : PolarizationData F} {p : ℕ} [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    {m_aux₀ : ℕ} [NeZero m_aux₀] {hpm₀ : ¬ p ∣ m_aux₀}
    (U : S7CommonUnramifiedSetup P p (enlargedMAux p 𝔫 m_aux₀) (not_dvd_enlargedMAux 𝔫 hpm₀))
    {d : ℕ} (hd : d ∣ primeToPAbsNorm p 𝔫)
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
  obtain ⟨ζ, hprim, -, -, hz⟩ :=
    exists_primitiveRoot_OUnr_of_dvd_primeToPAbsNorm (hpm₀ := hpm₀) 𝔫 U hd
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
`A` via `EnlargedMAux` + `CuspStabilizerInvariants.formalRingQ0Lat_stabInvariants_equiv`. -/
theorem formalRingQ0Lat_stabInvariants_of_enlargedMAux
    {P : PolarizationData F} {p : ℕ} [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    {m_aux₀ : ℕ} [NeZero m_aux₀] {hpm₀ : ¬ p ∣ m_aux₀}
    (U : S7CommonUnramifiedSetup P p (enlargedMAux p 𝔫 m_aux₀) (not_dvd_enlargedMAux 𝔫 hpm₀))
    {d : ℕ} (hd : d ∣ primeToPAbsNorm p 𝔫)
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
    enlargedMAux_tameTransChar_sep (hpm₀ := hpm₀) 𝔫 U hd A pair hpair_zero hpair_add hpair_triv
      hpair_sep
  exact ⟨χ, hχ_zero, hχ_add,
    ⟨formalRingQ0Lat_stabInvariants_equiv hL_le hle (hU₁ := hU₁) (hUL_small := hUL_small)
      (hUL_big := hUL_big) χ hχ_zero hχ_add hχ_triv hχ_sep⟩⟩

end EnlargedMAuxStabInvariants

section FiberOrbitEquiv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Under mod-`𝔭` cusp separation, the cusp fiber `CuspFiberIndex M.sec y` at ANY boundary point
`y ∈ Set.range (M.sec c₀).base` (closed char `p` OR generic char `0`) is canonically equivalent
to the single `G_dia`-orbit of `c₀`. -/
def cuspFiberIndex_equiv_diaOrbit {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (M : MultiCuspTateModel P p 𝔫 O)
    (hsep : ∀ c₁ c₂ : CuspPUnramFin p 𝔫, ¬ (cuspDiaSetoid p 𝔫).r c₁ c₂ →
      M.sec c₁ (closedPoint O) ≠ M.sec c₂ (closedPoint O))
    {c₀ : CuspPUnramFin p 𝔫} {y : M.Y_base} (hy : y ∈ Set.range (M.sec c₀).base) :
    CuspFiberIndex M.sec y ≃ { c : CuspPUnramFin p 𝔫 // (cuspDiaSetoid p 𝔫).r c c₀ } :=
  Equiv.subtypeEquivRight (multiCusp_mem_range_sec_iff M hsep hy)

end FiberOrbitEquiv

section CuspChartSplitO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Properness of `Q.sBase : quotient L.σY' ⟶ Spec L.E.O'`, derived directly from
`isProjectiveOver_quotient L Q`. -/
theorem isProper_quotient_sBase {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (L : S7LevelCoverInput p F 𝔫) (Q : S7QuotientProjModel L) :
    IsProper Q.sBase := by
  let _ : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
  have _ : (quotient L.σY').IsProjectiveOver L.E.O' := isProjectiveOver_quotient L Q
  exact Scheme.IsProjectiveOver.isProper L.E.O'

/-- **Minimal `ℰ_O`-side Formal Stalk Identification Data** at a boundary point
`y : quotient L.σY'` (closed char `p` OR generic char `0`):
ALL `𝒬`-side fields (`I`, `R_i`, `ρR`, `e𝒬`, `he𝒬_act`, `he𝒬_eq`, `hcomm`) of
`S7OLevelCuspChartInput` are discharged automatically by `CuspStalkIdent`. -/
structure S7CuspStalkFormalIdentData {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    [IsAdicComplete (maximalIdeal L.E.O') L.E.O']
    (D : S7OLevelBoundaryData P L Q)
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (r : Fin D.hodge.m) (y : ↥(quotient L.σY')) : Type 1 where
  Lat : CuspFiberIndex D.sec y → Submodule ℤ F
  M_hi : CuspFiberIndex D.sec y → (FractionalIdeal (𝓞 F)⁰ F)ˣ
  hLat : ∀ i, Lat i ≤ ((M_hi i : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ
  U : CuspFiberIndex D.sec y → Subgroup (𝓞 F)ˣ
  hU : ∀ i, U i ≤ NumberField.totallyPositiveIntegerUnits (K := F)
  hUL : ∀ i, ∀ u ∈ U i, ∀ ν ∈ Lat i, ((u : (𝓞 F)ˣ) : F) * ν ∈ Lat i
  ρ_ring : ∀ i : CuspFiberIndex D.sec y,
    AdicCompletion (maximalIdeal ((quotient L.σY').presheaf.stalk y))
        ((quotient L.σY').presheaf.stalk y) →+*
      FormalRingQ0Lat (Lat i) (M_hi i) (hLat i) (U i) (hU i) (hUL i)
        (cuspPointRing L.E.O' Q.sBase y)
  hρ_ring_O : ∀ (i : CuspFiberIndex D.sec y) (c : L.E.O'),
    (ρ_ring i (globalToCompletedStalk (quotient L.σY') y
        (Q.sBase.appTop ((Scheme.ΓSpecIso (.of L.E.O')).inv c)))).1.1 =
      FormalQSeries.constHom (algebraMap L.E.O' (cuspPointRing L.E.O' Q.sBase y) c)
  hρ_ring_const : ∀ (i : CuspFiberIndex D.sec y)
      (a : AdicCompletion (maximalIdeal ((quotient L.σY').presheaf.stalk y))
        ((quotient L.σY').presheaf.stalk y)),
    FormalQSeries.constCoeffHom (ρ_ring i a).1.1 =
      secCompletedEval Q.sBase (D.sec i.1) (D.hsec_over i.1) i.2 a
  ρFR : NarrowRayClassGroup 𝔫 →* AddMonoid.End
    (∀ i : CuspFiberIndex D.sec y,
      FormalRingQ0Lat (Lat i) (M_hi i) (hLat i) (U i) (hU i) (hUL i)
        (cuspPointRing L.E.O' Q.sBase y))
  hconst_eq_rayClassMk : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
      (x : CuspFiberIndex D.sec y → cuspPointRing L.E.O' Q.sBase y)
      (i : CuspFiberIndex D.sec y),
    (ρFR (rayClassMk (narrowRayModulus 𝔫) 𝔞) (fun j ↦ formalRingQ0LatConstSplit
        (L := Lat j) (M_hi := M_hi j) (hL := hLat j) (U := U j) (hU := hU j) (hUL := hUL j)
        (cuspPointRing L.E.O' Q.sBase y) (x j)) i).1.1 =
      FormalQSeries.constHom
        (algebraMap L.E.O' (cuspPointRing L.E.O' Q.sBase y)
            (cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 i.1) *
          x ⟨cuspDiaAct p 𝔞 i.1, by rw [sec_cuspDiaAct D.hsec_dia 𝔞 i.1]; exact i.2⟩)
  eℰ : AdicCompletion (maximalIdeal ((quotient L.σY').presheaf.stalk y))
      ((D.hodge.ℰ_O r).presheaf.stalk y) ≃+
    (∀ i : CuspFiberIndex D.sec y,
      FormalRingQ0Lat (Lat i) (M_hi i) (hLat i) (U i) (hU i) (hUL i)
        (cuspPointRing L.E.O' Q.sBase y))
  heℰ_act : ∀ (a : AdicCompletion (maximalIdeal ((quotient L.σY').presheaf.stalk y))
      ((quotient L.σY').presheaf.stalk y)) x i,
    (eℰ (a • x) i).1.1 = (ρ_ring i a).1.1 * (eℰ x i).1.1
  heℰ_eq : ∀ g x,
    eℰ (adicCompletionAction _ (stalkAction y (D.hodge.ρℰ_O r)) g x) = ρFR g (eℰ x)
  hcomm_factor :
    letI : IsProper Q.sBase := isProper_quotient_sBase L Q
    letI := cuspBdryModule (2 * r.1 + 1 : ℤ) D.closedBoundary.σ_O
    ∀ x (i : CuspFiberIndex D.sec y),
      FormalQSeries.constCoeffHom (eℰ x i).1.1 =
        cuspFactorCompletedStalkEquiv Q.sBase (D.sec i.1) (D.hsec_over i.1) i.2
          (AdicCompletion.map (maximalIdeal ((quotient L.σY').presheaf.stalk y))
            (((D.cuspMap.φ_O hpos r) ≫
              cuspSkyscraperProj (2 * r.1 + 1 : ℤ) D.closedBoundary i.1).stalkₗ y) x)

/-- **Gap 4 Main Constructor:** builds `S7OLevelCuspChartInput D hpos r y` at ANY boundary point
`y : quotient L.σY'` (closed char `p` OR generic char `0`) from `S7CuspStalkFormalIdentData`. -/
def S7CuspStalkFormalIdentData.toS7OLevelCuspChartInput
    {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    [IsAdicComplete (maximalIdeal L.E.O') L.E.O']
    {D : S7OLevelBoundaryData P L Q}
    {hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F)}
    {r : Fin D.hodge.m} {y : ↥(quotient L.σY')}
    (Fdata : S7CuspStalkFormalIdentData D hpos r y) :
    S7OLevelCuspChartInput D hpos r y := by
  have : IsProper Q.sBase := isProper_quotient_sBase L Q
  have hk : ¬ Even (2 * (r.1 : ℤ) + 1) := Int.not_even_iff_odd.mpr ⟨r.1, rfl⟩
  exact
    { I := CuspFiberIndex D.sec y
      Lat := Fdata.Lat
      M_hi := Fdata.M_hi
      hLat := Fdata.hLat
      U := Fdata.U
      hU := Fdata.hU
      hUL := Fdata.hUL
      R_i := fun _ ↦ cuspPointRing L.E.O' Q.sBase y
      ρ_ring := Fdata.ρ_ring
      hρ_ring_O := Fdata.hρ_ring_O
      ρFR := Fdata.ρFR
      ρR := cuspSkyscraperDiaAct P hk D.hsec_over D.closedBoundary hpos y
      hconst_eq := fun g x i ↦ by
        obtain ⟨𝔞, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) g
        rw [cuspSkyscraperDiaAct_rayClassMk P hk D.hsec_over D.closedBoundary hpos D.hsec_dia y 𝔞 x i]
        exact Fdata.hconst_eq_rayClassMk 𝔞 x i
      eℰ := Fdata.eℰ
      e𝒬 := cuspSkyscraperCompletedStalkEquiv P hk D.hsec_over D.closedBoundary hpos y
      heℰ_act := Fdata.heℰ_act
      he𝒬_act := fun a x i ↦ by
        rw [cuspSkyscraperCompletedStalkEquiv_smul, Fdata.hρ_ring_const]
      heℰ_eq := Fdata.heℰ_eq
      he𝒬_eq := cuspSkyscraperCompletedStalkEquiv_diamond P hk D.hsec_over D.closedBoundary hpos y
      hcomm := fun x i ↦
        (Fdata.hcomm_factor x i).trans
          (cuspSkyscraperCompletedStalkEquiv_comp_factor P hk D.hsec_over D.closedBoundary hpos y
            (D.cuspMap.φ_O hpos r) x i).symm }

/-- **End-to-End `cuspSplit` Discharge on EVERY `Y_{extRing L.E R}`** (both closed char `p` and
generic char `0` boundary points) directly from `S7CuspStalkFormalIdentData` +
`S7OLevelCuspSplit.cuspSplit_of_oLevel_charts`. -/
theorem cuspSplit_of_design2_cuspMap
    {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    [IsAdicComplete (maximalIdeal L.E.O') L.E.O']
    (D : S7OLevelBoundaryData P L Q)
    (hIdent : ∀ hpos (r : Fin D.hodge.m) (y : ↥(quotient L.σY')),
      y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (D.sec c).base →
        Nonempty (S7CuspStalkFormalIdentData D hpos r y))
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (r : Fin D.hodge.m)
    (y' : (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).Y)
    (hy' : y' ∈ Set.range (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).iBdry.base) :
    (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).CuspSplit r y' :=
  cuspSplit_of_oLevel_charts D
    (fun hpos' r' y hy ↦ ⟨(hIdent hpos' r' y hy).some.toS7OLevelCuspChartInput⟩)
    R hpos r y' hy'

end CuspChartSplitO

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
