module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelSegreCoords
public import Lib.HilbertModularForms.Geometry.Engine.RMTateAugCuspSeries
public import Lib.HilbertModularForms.Geometry.Engine.RMTateLevelQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonTameCuspChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.GaloisIntegralDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpFrac
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpGen
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.AdicCompletionUnique
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.SplitIfs

/-!
# Fraction-Ring Lattice Inclusions, Openness, and Common Refinements (`FormalQSeriesFracHelpers`)

Provides:
1. `formalQSeriesOfLe_inj`, `formalQSeriesOfLe_constHom`, `formalQSeriesFracOfLe` and its
   compatibility with `algebraMap`, `mapFracFormalQSeriesRing`, and `smulUnitFrac`.
2. `rmLevelTorsionFracToSeries`, `rmLevelTorsionLatToSeries`, and `_comp_fracToLat`.
3. `landsIn_segreOpens_nhd` and `landsIn_orbitK1_g_nhd`.
4. `exists_commonLatticeRefinement`: given any two fractional ideals `M₀, M₁`, builds `0 < d` and
   `M_hi` with `M₀ ≤ M_hi`, `M₁ ≤ M_hi`, and `∀ x ∈ M_hi, (d : F) * x ∈ M₀`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsLocalRing Limits NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  New New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section LatticeFracHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma formalQSeriesOfLe_inj {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) (R : Type*) [CommRing R] :
    Function.Injective (formalQSeriesOfLe hM R) := fun f g hfg ↦ by
  apply FormalQSeries.ext; funext ν
  have h := congrArg (fun q : FormalQSeries F M₂ R ↦ q.coeff ⟨ν.1, hM ν.2.1, ν.2.2⟩) hfg
  change (if h' : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then f.coeff ⟨ν.1, h', ν.2.2⟩ else 0) =
    (if h' : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then g.coeff ⟨ν.1, h', ν.2.2⟩ else 0) at h
  rwa [dite_eq_left ν.2.1, dite_eq_left ν.2.1] at h

lemma formalQSeriesOfLe_constHom {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) (R : Type*) [CommRing R] (r : R) :
    formalQSeriesOfLe hM R (FormalQSeries.constHom r) = FormalQSeries.constHom r := by
  apply FormalQSeries.ext; funext ν
  change (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then
      if (⟨ν.1, h, ν.2.2⟩ : PosSupport M₁) = PosSupport.zero M₁ then r else 0 else 0) =
    if ν = PosSupport.zero M₂ then r else 0
  rcases eq_or_ne ν (PosSupport.zero M₂) with rfl | hne
  · have h0 : (PosSupport.zero M₂).1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) := FractionalIdeal.zero_mem _
    rw [dite_eq_left h0]
    simp only [show (⟨(PosSupport.zero M₂).1, h0, (PosSupport.zero M₂).2.2⟩ : PosSupport M₁) =
      PosSupport.zero M₁ from Subtype.ext rfl, ↓reduceIte]
  · split_ifs with h1 h2
    · exact absurd (Subtype.ext (congrArg (Subtype.val : PosSupport M₁ → F) h2) : ν = PosSupport.zero M₂) hne
    · rfl
    · rfl

/-- Fraction-ring inclusion `Frac(FormalQSeries F M₁ R) →+* Frac(FormalQSeries F M₂ R)` for `M₁ ≤ M₂`. -/
def formalQSeriesFracOfLe {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) (R : Type*) [CommRing R] [IsDomain R] :
    letI : IsDomain (FormalQSeries F M₁ R) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M₂ R) := isDomain_formalQSeries
    FractionRing (FormalQSeries F M₁ R) →+* FractionRing (FormalQSeries F M₂ R) :=
  letI : IsDomain (FormalQSeries F M₁ R) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F M₂ R) := isDomain_formalQSeries
  IsFractionRing.lift (A := FormalQSeries F M₁ R)
    (g := (algebraMap (FormalQSeries F M₂ R) _).comp (formalQSeriesOfLe hM R))
    ((IsFractionRing.injective (FormalQSeries F M₂ R) _).comp (formalQSeriesOfLe_inj hM R))

lemma formalQSeriesFracOfLe_algebraMap {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) (R : Type*) [CommRing R] [IsDomain R]
    (f : FormalQSeries F M₁ R) :
    letI : IsDomain (FormalQSeries F M₁ R) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M₂ R) := isDomain_formalQSeries
    formalQSeriesFracOfLe hM R (algebraMap (FormalQSeries F M₁ R) _ f) =
      algebraMap (FormalQSeries F M₂ R) _ (formalQSeriesOfLe hM R f) := by
  let _ : IsDomain (FormalQSeries F M₁ R) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M₂ R) := isDomain_formalQSeries
  exact IsFractionRing.lift_algebraMap _ f

lemma formalQSeriesFracOfLe_comm_mapFrac {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] {f : R →+* S} (hf : Function.Injective f) :
    letI : IsDomain (FormalQSeries F M₁ R) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M₂ R) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M₁ S) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M₂ S) := isDomain_formalQSeries
    ∀ x : FractionRing (FormalQSeries F M₁ R),
      mapFracFormalQSeriesRing M₂ hf (formalQSeriesFracOfLe hM R x) =
        formalQSeriesFracOfLe hM S (mapFracFormalQSeriesRing M₁ hf x) := by
  let _ : IsDomain (FormalQSeries F M₁ R) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M₂ R) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M₁ S) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M₂ S) := isDomain_formalQSeries
  have hbase (q : FormalQSeries F M₁ R) :
      mapFracFormalQSeriesRing M₂ hf (formalQSeriesFracOfLe hM R (algebraMap _ _ q)) =
        formalQSeriesFracOfLe hM S (mapFracFormalQSeriesRing M₁ hf (algebraMap _ _ q)) := by
    rw [formalQSeriesFracOfLe_algebraMap, mapFracFormalQSeriesRing_algebraMap,
      mapFracFormalQSeriesRing_algebraMap, formalQSeriesFracOfLe_algebraMap]
    congr 1; apply FormalQSeries.ext; funext ν
    change f (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then q.coeff ⟨ν.1, h, ν.2.2⟩ else 0) =
      if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then f (q.coeff ⟨ν.1, h, ν.2.2⟩) else 0
    by_cases h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F)
    · rw [dite_eq_left h, dite_eq_left h]
    · rw [dite_eq_right h, dite_eq_right h, map_zero]
  intro x
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := FormalQSeries F M₁ R) x
  rw [map_div₀, map_div₀, map_div₀, map_div₀, hbase a, hbase b]

lemma formalQSeriesFracOfLe_comm_smulUnitFrac {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) (R : Type*) [CommRing R] [IsDomain R]
    (u : (𝓞 F)ˣ) (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) :
    letI : IsDomain (FormalQSeries F M₁ R) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M₂ R) := isDomain_formalQSeries
    ∀ x : FractionRing (FormalQSeries F M₁ R),
      smulUnitFrac M₂ u hu (formalQSeriesFracOfLe hM R x) =
        formalQSeriesFracOfLe hM R (smulUnitFrac M₁ u hu x) := by
  let _ : IsDomain (FormalQSeries F M₁ R) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M₂ R) := isDomain_formalQSeries
  have hbase (q : FormalQSeries F M₁ R) :
      smulUnitFrac M₂ u hu (formalQSeriesFracOfLe hM R (algebraMap _ _ q)) =
        formalQSeriesFracOfLe hM R (smulUnitFrac M₁ u hu (algebraMap _ _ q)) := by
    rw [formalQSeriesFracOfLe_algebraMap, smulUnitFrac_algebraMap, smulUnitFrac_algebraMap,
      formalQSeriesFracOfLe_algebraMap, formalQSeriesOfLe_smulUnit]
  intro x
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := FormalQSeries F M₁ R) x
  rw [map_div₀, map_div₀, map_div₀, map_div₀, hbase a, hbase b]

/-- Embedding `Frac(RMLevelTorsionQ0Ring ...) →+* Frac(FormalQSeries F (rmLevelTorsionQLattice ...) R)`. -/
def rmLevelTorsionFracToSeries {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    (R : Type*) [CommRing R] [IsDomain R] :
    letI : IsDomain (RMLevelTorsionQ0Ring P he hn hr i R) := isDomain_formalRingQ0
    letI : IsDomain (FormalQSeries F (rmLevelTorsionQLattice P he hn hr i) R) := isDomain_formalQSeries
    FractionRing (RMLevelTorsionQ0Ring P he hn hr i R) →+*
      FractionRing (FormalQSeries F (rmLevelTorsionQLattice P he hn hr i) R) :=
  letI : IsDomain (RMLevelTorsionQ0Ring P he hn hr i R) := isDomain_formalRingQ0
  letI : IsDomain (FormalQSeries F (rmLevelTorsionQLattice P he hn hr i) R) := isDomain_formalQSeries
  IsFractionRing.lift (A := RMLevelTorsionQ0Ring P he hn hr i R)
    (g := (algebraMap (FormalQSeries F (rmLevelTorsionQLattice P he hn hr i) R) _).comp
      (FormalRingQ0 _ _ _ R).subtype)
    ((IsFractionRing.injective (FormalQSeries F (rmLevelTorsionQLattice P he hn hr i) R) _).comp
      Subtype.val_injective)

/-- Embedding `Frac(RMLevelTorsionQ0LatRing ...) →+* Frac(FormalQSeries F (rmLevelTorsionQLattice ...) R)`. -/
def rmLevelTorsionLatToSeries {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    (R : Type*) [CommRing R] [IsDomain R] :
    letI : IsDomain (RMLevelTorsionQ0LatRing P he hn hr i R) := isDomain_formalRingQ0Lat
    letI : IsDomain (FormalQSeries F (rmLevelTorsionQLattice P he hn hr i) R) := isDomain_formalQSeries
    FractionRing (RMLevelTorsionQ0LatRing P he hn hr i R) →+*
      FractionRing (FormalQSeries F (rmLevelTorsionQLattice P he hn hr i) R) :=
  letI : IsDomain (RMLevelTorsionQ0LatRing P he hn hr i R) := isDomain_formalRingQ0Lat
  letI : IsDomain (FormalQSeries F (rmLevelTorsionQLattice P he hn hr i) R) := isDomain_formalQSeries
  let sub : RMLevelTorsionQ0LatRing P he hn hr i R →+*
      FormalQSeries F (rmLevelTorsionQLattice P he hn hr i) R :=
    (FormalRingQ0 _ _ _ R).subtype.comp (FormalRingQ0Lat _ _ _ _ _ _ R).subtype
  have hsub_inj : Function.Injective sub := Subtype.val_injective.comp Subtype.val_injective
  IsFractionRing.lift (A := RMLevelTorsionQ0LatRing P he hn hr i R)
    (g := (algebraMap (FormalQSeries F (rmLevelTorsionQLattice P he hn hr i) R) _).comp sub)
    ((IsFractionRing.injective (FormalQSeries F (rmLevelTorsionQLattice P he hn hr i) R) _).comp
      hsub_inj)

lemma rmLevelTorsionLatToSeries_comp_fracToLat {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    {ι : R →+* S} (hι : Function.Injective ι) :
    letI : IsDomain (RMLevelTorsionQ0Ring P he hn hr i R) := isDomain_formalRingQ0
    letI : IsDomain (RMLevelTorsionQ0LatRing P he hn hr i S) := isDomain_formalRingQ0Lat
    letI : IsDomain (FormalQSeries F (rmLevelTorsionQLattice P he hn hr i) R) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (rmLevelTorsionQLattice P he hn hr i) S) := isDomain_formalQSeries
    ∀ z : FractionRing (RMLevelTorsionQ0Ring P he hn hr i R),
      rmLevelTorsionLatToSeries he hn hr i S (rmLevelTorsionFracToLat he hn hr i hι z) =
        mapFracFormalQSeriesRing (rmLevelTorsionQLattice P he hn hr i) hι
          (rmLevelTorsionFracToSeries he hn hr i R z) := by
  let _ : IsDomain (RMLevelTorsionQ0Ring P he hn hr i R) := isDomain_formalRingQ0
  let _ : IsDomain (RMLevelTorsionQ0LatRing P he hn hr i S) := isDomain_formalRingQ0Lat
  let _ : IsDomain (FormalQSeries F (rmLevelTorsionQLattice P he hn hr i) R) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F (rmLevelTorsionQLattice P he hn hr i) S) := isDomain_formalQSeries
  have hbase (f : RMLevelTorsionQ0Ring P he hn hr i R) :
      rmLevelTorsionLatToSeries he hn hr i S (rmLevelTorsionFracToLat he hn hr i hι (algebraMap _ _ f)) =
        mapFracFormalQSeriesRing (rmLevelTorsionQLattice P he hn hr i) hι
          (rmLevelTorsionFracToSeries he hn hr i R (algebraMap _ _ f)) := by
    dsimp only [rmLevelTorsionFracToLat, rmLevelTorsionLatToSeries, rmLevelTorsionFracToSeries]
    rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, IsFractionRing.lift_algebraMap,
      IsFractionRing.lift_algebraMap, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      mapFracFormalQSeriesRing_algebraMap]; rfl
  intro z
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := RMLevelTorsionQ0Ring P he hn hr i R) z
  rw [map_div₀, map_div₀, map_div₀, map_div₀, hbase a, hbase b]

omit [NumberField.IsTotallyReal F] in
/-- Common commensurable superlattice `M_hi ≥ M₀, M₁` with `d • M_hi ≤ M₀` (`0 < d`). -/
theorem exists_commonLatticeRefinement (M₀ M₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ (d : ℕ) (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ), 0 < d ∧
      (M₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi ∧
      (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi ∧
      ∀ x : F, x ∈ (M_hi : FractionalIdeal (𝓞 F)⁰ F) → (d : F) * x ∈ (M₀ : FractionalIdeal (𝓞 F)⁰ F) := by
  let I : FractionalIdeal (𝓞 F)⁰ F := (M₁ : FractionalIdeal (𝓞 F)⁰ F) * (M₀⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
  obtain ⟨a, ha, hI_frac⟩ := I.isFractional
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  let J : Ideal (𝓞 F) := Ideal.span {a}
  have hJ0 : J ≠ ⊥ := fun hbot ↦ ha0 (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton a)))
  let d : ℕ := Ideal.absNorm J
  have hd : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hJ0 (Ideal.absNorm_eq_zero_iff.mp h0)
  have hd_mem : (d : 𝓞 F) ∈ J := Ideal.absNorm_mem J
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hd_mem
  have hd_F : (d : F) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hI_clear : ∀ y ∈ I, (d : F) * y ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := fun y hy ↦ by
    obtain ⟨b, hb⟩ := hI_frac y hy
    rw [FractionalIdeal.mem_one_iff]
    refine ⟨r * b, ?_⟩
    rw [map_mul, hb, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_comm r a, ← hr, map_natCast]
  let dInv : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton (𝓞 F)⁰ (d : F)⁻¹
  have hM_ne : dInv * (M₀ : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (inv_ne_zero hd_F)) M₀.ne_zero
  let M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 (dInv * (M₀ : FractionalIdeal (𝓞 F)⁰ F)) hM_ne
  refine ⟨d, M_hi, hd, ?_, ?_, ?_⟩
  · intro x hx
    change x ∈ dInv * (M₀ : FractionalIdeal (𝓞 F)⁰ F)
    rw [show x = (d : F)⁻¹ * ((d : F) * x) by field_simp [hd_F]]
    refine FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) ?_
    simpa [Algebra.smul_def] using Submodule.smul_mem (M₀ : FractionalIdeal (𝓞 F)⁰ F).1 (d : 𝓞 F) hx
  · intro x hx
    have hdx_mem : (d : F) * x ∈ (M₀ : FractionalIdeal (𝓞 F)⁰ F) := by
      have hxI : x ∈ (I : Submodule (𝓞 F) F) * ((M₀ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) := by
        rw [← FractionalIdeal.coeToSubmodule_mul]
        change x ∈ I * (M₀ : FractionalIdeal (𝓞 F)⁰ F)
        dsimp only [I]; rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]; exact hx
      refine Submodule.mul_induction_on hxI (fun y hy z hz ↦ ?_) (fun u v hu hv ↦ by
        rw [mul_add]; exact Submodule.add_mem _ hu hv)
      rw [← mul_assoc]
      obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hI_clear y hy)
      rw [← hc]; simpa [Algebra.smul_def] using Submodule.smul_mem (M₀ : FractionalIdeal (𝓞 F)⁰ F).1 c hz
    change x ∈ dInv * (M₀ : FractionalIdeal (𝓞 F)⁰ F)
    rw [show x = (d : F)⁻¹ * ((d : F) * x) by field_simp [hd_F]]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hdx_mem
  · intro x hx
    have hx' : x ∈ (dInv : Submodule (𝓞 F) F) * ((M₀ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) := by
      rw [← FractionalIdeal.coeToSubmodule_mul]; exact hx
    refine Submodule.mul_induction_on hx' (fun y hy z hz ↦ ?_) (fun u v hu hv ↦ by
      rw [mul_add]; exact Submodule.add_mem _ hu hv)
    obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hy
    rw [show (d : F) * ((c • (d : F)⁻¹) * z) = (c : F) * z by
      rw [Algebra.smul_def]; field_simp [hd_F]]
    simpa [Algebra.smul_def] using Submodule.smul_mem (M₀ : FractionalIdeal (𝓞 F)⁰ F).1 c hz

end LatticeFracHelpers

section OpennessHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Openness of Segre-chart membership `LandsIn (C_aug.point τ).left (opens b₀)` near `τ₀`. -/
lemma landsIn_segreOpens_nhd {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (C_aug : RMAugLevelClosure C C0) (b₀ : (b : Bool) → RMAugLevelSegreIdx P e n r i b)
    (τ₀ : HilbertHalfSpace F)
    (hτ₀ : LandsIn (C_aug.point τ₀).left ((rmAugLevelSegreBundle C_aug).opens b₀)) :
    ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
      LandsIn (C_aug.point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left
        ((rmAugLevelSegreBundle C_aug).opens b₀) := by
  let ζ₁ := zetaLevelTorsionComplex P e n r i
  let ζ_T := zetaLevelComplex P e n r
  have hζ₁_pow : ζ₁ ^ Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) = 1 := by
    apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one]; dsimp only [ζ₁, zetaLevelTorsionComplex]
    rw [Units.val_mk0, ← Complex.exp_natCast_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), Complex.exp_two_pi_mul_I]
  have hζT_pow : ζ_T ^ Nat.card (RMLevelIndex P e (r * r * n)) = 1 := by
    apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one]; dsimp only [ζ_T, zetaLevelComplex]
    rw [Units.val_mk0, ← Complex.exp_natCast_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), Complex.exp_two_pi_mul_I]
  have hconv := isConvergentQSeries_segreNum he hn hr i (ιO := RingHom.id ℂ)
    (ζ₁ := ζ₁) (ζ_T := ζ_T) rfl rfl hζ₁_pow hζT_pow b₀
  have hdiff := differentiableOn_of_isConvergentQSeries hconv
  have hz₀_mem : (fun w ↦ (τ₀ w : ℂ)) ∈ halfSpaceSet F := fun w ↦ (τ₀ w).im_pos
  have hcont : ContinuousAt (fun z : InfinitePlace F → ℂ ↦
      segreFval P e n r i b₀ (fun w ↦ UpperHalfPlane.ofComplex (z w))) (fun w ↦ (τ₀ w : ℂ)) :=
    (hdiff.differentiableAt (isOpen_halfSpaceSet.mem_nhds hz₀_mem)).continuousAt
  have hne : segreFval P e n r i b₀ (fun w ↦ UpperHalfPlane.ofComplex (τ₀ w : ℂ)) ≠ 0 := by
    rw [show (fun w ↦ UpperHalfPlane.ofComplex (τ₀ w : ℂ)) = τ₀ from
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₀ w).im_pos]
    exact ((isHomogeneousCoords_segreFval he hn hr i C_aug τ₀).landsIn_iff_isUnit b₀).mp hτ₀ |>.ne_zero
  filter_upwards [hcont.eventually_ne hne] with z hz
  exact ((isHomogeneousCoords_segreFval he hn hr i C_aug _).landsIn_iff_isUnit b₀).mpr (Ne.isUnit hz)

/-- Openness of `LandsIn ((orbitK1Closure ...).point (g • τ)).left ch.W_K1` near `τ₀`. -/
lemma landsIn_orbitK1_g_nhd {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux]
    {hpm : ¬ p ∣ m_aux} {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} (ch : OrbitK1ChartData M 𝔫 c₀) {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F)
    (τ₀ : HilbertHalfSpace F)
    (hτ₀ : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ₀)).left ch.W_K1) :
    ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
      LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point
        (g • fun w ↦ UpperHalfPlane.ofComplex (z w))).left ch.W_K1 := by
  let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
    fun z w ↦ ((g • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
  have hcont : ContinuousAt mob (fun w ↦ (τ₀ w : ℂ)) :=
    (analyticAt_gl2Plus_mobius hg (fun w ↦ (τ₀ w).im_pos)).continuousAt
  have hmob_eq : mob (fun w ↦ (τ₀ w : ℂ)) = fun w ↦ ((g • τ₀) w : ℂ) := by
    ext w; dsimp only [mob]
    rw [show (fun v ↦ UpperHalfPlane.ofComplex (τ₀ v : ℂ)) = τ₀ from
      funext fun v ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₀ v).im_pos]
  filter_upwards [hcont.eventually (hmob_eq.symm ▸ ch.hW_K1_nhd (g • τ₀) hτ₀)] with z hz
  have heq : (fun w ↦ UpperHalfPlane.ofComplex (mob z w)) = g • fun w ↦ UpperHalfPlane.ofComplex (z w) :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos ((g • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos
  rwa [heq] at hz

end OpennessHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
