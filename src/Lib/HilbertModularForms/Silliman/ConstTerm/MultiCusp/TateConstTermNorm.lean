module

public import Lib.HilbertModularForms.Hecke.CuspConstantTerms
public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticAndCuspBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.ModPCuspSep
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.PrimeToPCuspRep
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.QExpNorm
import Lib.HilbertModularForms.Geometry.Engine.ComplexAnalyticCuspBridge
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Tate Constant-Term `p`-Unit Normalization `u₀`, `uNorm`, and `htate_norm`

1. `uNormOfCuspUnit` (`_K1`, `_borel`, `_dia`): lifts any `G_dia`-invariant cusp unit
   `u₀ : CuspPUnramFin p 𝔫 → Sˣ` to `GL₂(𝔸ᶠ) → Sˣ` satisfying `uNormOfCuspUnit_K1`,
   `uNormOfCuspUnit_borel`, and `uNormOfCuspUnit_dia`.
2. `PrimeToPCuspPackage`, `mkPrimeToPCuspPackage`, `tateU₀`, `tateUNorm`: orbit-invariant
   `p`-adic unit `u₀ : CuspPUnramFin p 𝔫 → Oˣ` (in particular `O = U.S.OUnr`) absorbing the
   different / `cuspB` / `normFactor` / `detNormFactor` weight-`2*m` cusp ratio.
3. `htate_norm_constTermMap` & `htate_norm`: parameterized over `MultiCuspTateModel P p 𝔫 O`,
   linking `constTermMap`, `normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm`, `uNorm`,
   `twoPiIPow`, and `(M.chart c).evalHom`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsLocalRing NumberField TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp

section TateUnitLiftAndNorm

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Lift any cusp unit family `u : CuspPUnramFin p 𝔫 → Sˣ` to `GL₂(𝔸ᶠ) → Sˣ`, equal to `1`
outside `CuspPUnram p 𝔫`. -/
def uNormOfCuspUnit {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {S : Type*} [CommRing S]
    (u : CuspPUnramFin p 𝔫 → Sˣ) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → Sˣ :=
  fun g ↦ open Classical in
    if h : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then u ⟨mkAdelicCusp 𝔫 g, h⟩ else 1

omit [NumberField.IsTotallyReal F] in
theorem uNormOfCuspUnit_K1 {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {S : Type*} [CommRing S]
    (u : CuspPUnramFin p 𝔫 → Sˣ) (g w : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (hw : w ∈ K1 𝔫) :
    uNormOfCuspUnit u (g * w) = uNormOfCuspUnit u g := by
  classical
  have hm : mkAdelicCusp 𝔫 (g * w) = mkAdelicCusp 𝔫 g :=
    Quotient.sound ⟨1, one_mem _, w⁻¹, inv_mem hw, by
      rw [map_one, one_mul, mul_assoc, mul_inv_cancel, mul_one]⟩
  dsimp only [uNormOfCuspUnit]
  by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫
  · have hg' : mkAdelicCusp 𝔫 (g * w) ∈ CuspPUnram p 𝔫 := hm.symm ▸ hg
    simp only [hg, hg', ↓reduceDIte]
    exact congrArg u (Subtype.ext hm)
  · have hg' : mkAdelicCusp 𝔫 (g * w) ∉ CuspPUnram p 𝔫 := by rwa [hm]
    simp only [hg, hg', ↓reduceDIte]

omit [NumberField.IsTotallyReal F] in
theorem uNormOfCuspUnit_borel {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {S : Type*} [CommRing S]
    (u : CuspPUnramFin p 𝔫 → Sˣ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (b : GL (Fin 2) F)
    (hb : b ∈ BorelPlus F) :
    uNormOfCuspUnit u (diagEmb b * g) = uNormOfCuspUnit u g := by
  classical
  have hm : mkAdelicCusp 𝔫 (diagEmb b * g) = mkAdelicCusp 𝔫 g :=
    Quotient.sound ⟨b⁻¹, inv_mem hb, 1, one_mem _, by
      rw [map_inv, ← mul_assoc, inv_mul_cancel, one_mul, mul_one]⟩
  dsimp only [uNormOfCuspUnit]
  by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫
  · have hg' : mkAdelicCusp 𝔫 (diagEmb b * g) ∈ CuspPUnram p 𝔫 := hm.symm ▸ hg
    simp only [hg, hg', ↓reduceDIte]
    exact congrArg u (Subtype.ext hm)
  · have hg' : mkAdelicCusp 𝔫 (diagEmb b * g) ∉ CuspPUnram p 𝔫 := by rwa [hm]
    simp only [hg, hg', ↓reduceDIte]

omit [NumberField.IsTotallyReal F] in
theorem uNormOfCuspUnit_dia {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {S : Type*} [CommRing S]
    (u : CuspPUnramFin p 𝔫 → Sˣ)
    (hu_dia : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      u ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ = u ⟨mkAdelicCusp 𝔫 g, hg⟩)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    uNormOfCuspUnit u (g * scalarGL (primeToIdele 𝔫 𝔞)) = uNormOfCuspUnit u g := by
  classical
  have hiff := mem_CuspPUnram_mul_scalarGL_iff p 𝔫 (primeToIdele 𝔫 𝔞) g
  dsimp only [uNormOfCuspUnit]
  by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫
  · have hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫 := hiff.mpr hg
    simp only [hg, hg', ↓reduceDIte]
    exact hu_dia 𝔞 g hg hg'
  · have hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∉ CuspPUnram p 𝔫 := mt hiff.mp hg
    simp only [hg, hg', ↓reduceDIte]

/-- Chosen prime-to-`p` polarization + per-orbit `p`-unit normalized cusp representatives for
`(p, 𝔫)`. -/
structure PrimeToPCuspPackage (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) : Type where
  P' : PolarizationData F
  hP' : IsPrimeToPPolarization p P'
  rep : Quotient (cuspDiaSetoid p 𝔫) → CuspRep F
  I : Quotient (cuspDiaSetoid p 𝔫) → (Ideal (𝓞 F))⁰
  J : Quotient (cuspDiaSetoid p 𝔫) → (Ideal (𝓞 F))⁰
  hrep_cusp : ∀ q, (rep q).toCusp P' 𝔫 = (Quotient.out q).1
  hrep_det : ∀ q, (rep q).mat.det = 1
  hrep_I : ∀ q, (P'.t (rep q).cl : FractionalIdeal (𝓞 F)⁰ F) =
    ((I q : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)
  hpI : ∀ q, ¬ p ∣ Ideal.absNorm (I q : Ideal (𝓞 F))
  hrep_J : ∀ q, (cuspB P' (rep q) : FractionalIdeal (𝓞 F)⁰ F) =
    ((J q : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)
  hpJ : ∀ q, ¬ p ∣ Ideal.absNorm (J q : Ideal (𝓞 F))

/-- Unconditional constructor for `PrimeToPCuspPackage F p 𝔫`. -/
def mkPrimeToPCuspPackage (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    PrimeToPCuspPackage F p 𝔫 := by
  classical
  let P' := (exists_primeToP_polarizationData (F := F) p).choose
  have hP' : IsPrimeToPPolarization p P' :=
    (exists_primeToP_polarizationData (F := F) p).choose_spec
  let ex (q : Quotient (cuspDiaSetoid p 𝔫)) :=
    exists_pUnitNormalized_cuspRep hP' 𝔫 (Quotient.out q).1
  exact
    { P' := P'
      hP' := hP'
      rep := fun q ↦ (ex q).choose
      I := fun q ↦ (ex q).choose_spec.choose
      J := fun q ↦ (ex q).choose_spec.choose_spec.choose
      hrep_cusp := fun q ↦ (ex q).choose_spec.choose_spec.choose_spec.1
      hrep_det := fun q ↦ (ex q).choose_spec.choose_spec.choose_spec.2.1
      hrep_I := fun q ↦ (ex q).choose_spec.choose_spec.choose_spec.2.2.1
      hpI := fun q ↦ (ex q).choose_spec.choose_spec.choose_spec.2.2.2.1
      hrep_J := fun q ↦ (ex q).choose_spec.choose_spec.choose_spec.2.2.2.2.1
      hpJ := fun q ↦ (ex q).choose_spec.choose_spec.choose_spec.2.2.2.2.2 }

/-- Orbit-level `p`-adic unit on `Quotient (cuspDiaSetoid p 𝔫)`. -/
def tateU₀Quot {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰} (pkg : PrimeToPCuspPackage F p 𝔫)
    (m : ℕ) (O : Type*) [CommRing O] [Algebra ℤ_[p] O] :
    Quotient (cuspDiaSetoid p 𝔫) → Oˣ :=
  fun q ↦ Units.map (algebraMap ℤ_[p] O).toMonoidHom
    (cuspStepPUnit p m (pkg.I q) (pkg.J q) (pkg.hpI q) (pkg.hpJ q))

/-- Orbit-invariant `p`-adic cusp unit `u₀ : CuspPUnramFin p 𝔫 → Oˣ` (for any `ℤ_[p]`-algebra `O`,
in particular `O = U.S.OUnr`), factoring through `Quotient (cuspDiaSetoid p 𝔫)`. -/
def tateU₀ {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰} (pkg : PrimeToPCuspPackage F p 𝔫)
    (m : ℕ) (O : Type*) [CommRing O] [Algebra ℤ_[p] O] : CuspPUnramFin p 𝔫 → Oˣ :=
  fun c ↦ tateU₀Quot pkg m O ⟦c⟧

theorem tateU₀_dia {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰} (pkg : PrimeToPCuspPackage F p 𝔫)
    (m : ℕ) (O : Type*) [CommRing O] [Algebra ℤ_[p] O]
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
    (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫) :
    tateU₀ pkg m O ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ =
      tateU₀ pkg m O ⟨mkAdelicCusp 𝔫 g, hg⟩ := by
  have hrel : (cuspDiaSetoid p 𝔫).r ⟨mkAdelicCusp 𝔫 g, hg⟩
      ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ :=
    Relation.EqvGen.rel _ _ ⟨𝔞, g, rfl, rfl⟩
  exact congrArg (tateU₀Quot pkg m O) (Quotient.sound hrel).symm

/-- `GL₂(𝔸ᶠ)` lift `uNorm` of `tateU₀` into any `O`-algebra `R'` (e.g. `R' = O` or `extRing E R`). -/
def tateUNorm {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰} (pkg : PrimeToPCuspPackage F p 𝔫)
    (m : ℕ) (O : Type*) [CommRing O] [Algebra ℤ_[p] O] (R' : Type*) [CommRing R'] [Algebra O R'] :
    GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R'ˣ :=
  uNormOfCuspUnit fun c ↦ Units.map (algebraMap O R').toMonoidHom (tateU₀ pkg m O c)

theorem tateUNorm_K1 {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰} (pkg : PrimeToPCuspPackage F p 𝔫)
    (m : ℕ) (O : Type*) [CommRing O] [Algebra ℤ_[p] O] (R' : Type*) [CommRing R'] [Algebra O R']
    (g w : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (hw : w ∈ K1 𝔫) :
    tateUNorm pkg m O R' (g * w) = tateUNorm pkg m O R' g :=
  uNormOfCuspUnit_K1 _ g w hw

theorem tateUNorm_borel {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (pkg : PrimeToPCuspPackage F p 𝔫) (m : ℕ) (O : Type*) [CommRing O] [Algebra ℤ_[p] O]
    (R' : Type*) [CommRing R'] [Algebra O R'] (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (b : GL (Fin 2) F) (hb : b ∈ BorelPlus F) :
    tateUNorm pkg m O R' (diagEmb b * g) = tateUNorm pkg m O R' g :=
  uNormOfCuspUnit_borel _ g b hb

theorem tateUNorm_dia {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (pkg : PrimeToPCuspPackage F p 𝔫) (m : ℕ) (O : Type*) [CommRing O] [Algebra ℤ_[p] O]
    (R' : Type*) [CommRing R'] [Algebra O R'] (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    tateUNorm pkg m O R' (g * scalarGL (primeToIdele 𝔫 𝔞)) = tateUNorm pkg m O R' g :=
  uNormOfCuspUnit_dia _
    (fun 𝔞' g' hg hg' ↦ congrArg (Units.map (algebraMap O R').toMonoidHom)
      (tateU₀_dia pkg m O 𝔞' g' hg hg')) 𝔞 g

/-- **Tate Constant-Term Normalization over `MultiCuspTateModel` (`htate_norm_constTermMap`):**
for ANY `M : MultiCuspTateModel P p 𝔫 O`, weight `k = 2*m*q + k₀`, modular form `f ∈ ModularForms k (K1 𝔫)`,
and `G_dia`-orbit representative `c₀ := Quotient.out ⟦c⟧`, `constTermMap P p k 𝔫 f` at
`g₀ := cuspRepToGL pkg.P' (pkg.rep ⟦c⟧)` equals `u₀(c)^q` times the base-weight `k₀` factor times
`rawConstTerm 𝔫 f g₀`. -/
theorem htate_norm_constTermMap {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Algebra ℤ_[p] O]
    (_M : MultiCuspTateModel P p 𝔫 O) (pkg : PrimeToPCuspPackage F p 𝔫)
    (φ : O →+* ℂ) (m q : ℕ) (k₀ : ℤ) {f : AdelicFn F}
    (hf : f ∈ ModularForms (2 * (m : ℤ) * q + k₀) (K1 𝔫)) (c : CuspPUnramFin p 𝔫) :
    let 𝒜 := pkg.rep ⟦c⟧
    let g₀ := cuspRepToGL pkg.P' 𝒜
    constTermMap P p (2 * (m : ℤ) * q + k₀) 𝔫 f g₀ =
      φ ((tateU₀ pkg m O c ^ q : Oˣ) : O) *
        (normFactor pkg.P' k₀ 𝒜.cl *
          ((((FractionalIdeal.absNorm (cuspB pkg.P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
            (-(k₀ : ℝ)) : ℝ) : ℂ)) *
        rawConstTerm 𝔫 f g₀ := by
  intro 𝒜 g₀
  have hmem : mkAdelicCusp 𝔫 g₀ ∈ CuspPUnram p 𝔫 := by
    change 𝒜.toCusp pkg.P' 𝔫 ∈ CuspPUnram p 𝔫
    rw [pkg.hrep_cusp ⟦c⟧]
    exact (Quotient.out (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫))).2
  rw [constTermMap_eq_of_polarization P pkg.P' p hf]
  simp only [constTermMap, hmem, ↓reduceIte,
    normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm pkg.P' hf]
  have hnc : diffNormFactor F (2 * (m : ℤ) * q + k₀) *
        adelicNormConstTerm (2 * (m : ℤ) * q + k₀) 𝔫 f g₀ =
      normConstTerm pkg.P' (2 * (m : ℤ) * q + k₀) 𝔫 f 𝒜 :=
    (normConstTerm_eq_diffNorm_mul_adelicNormConstTerm pkg.P' 𝒜).symm
  rw [hnc]
  unfold normConstTerm
  have hdet_mat : (𝒜.mat : Matrix (Fin 2) (Fin 2) F).det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, pkg.hrep_det ⟦c⟧, Units.val_one]
  have hdet0 : detNormFactor (2 * (m : ℤ) * q + k₀) 𝒜.mat = 1 := by
    simp [detNormFactor, hdet_mat]
  have hu_step := map_cuspStepPUnit_eq_normRatio φ pkg.P' m 𝒜 (pkg.hrep_det ⟦c⟧)
    (pkg.hrep_I ⟦c⟧) (pkg.hpI ⟦c⟧) (pkg.hrep_J ⟦c⟧) (pkg.hpJ ⟦c⟧)
  have hu_q : φ ((tateU₀ pkg m O c ^ q : Oˣ) : O) =
      (normFactor pkg.P' (2 * m : ℤ) 𝒜.cl *
        ((((FractionalIdeal.absNorm (cuspB pkg.P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          (-(2 * m : ℤ) : ℝ) : ℝ) : ℂ) *
        detNormFactor (2 * m : ℤ) 𝒜.mat) ^ q := by
    change φ ((tateU₀ pkg m O c : O) ^ q) = _
    rw [map_pow]
    exact congrArg (· ^ q) hu_step
  have hpos_t : (0 : ℝ) < FractionalIdeal.absNorm (pkg.P'.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  have hpos_B : (0 : ℝ) < FractionalIdeal.absNorm (cuspB pkg.P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  have hnf_split : normFactor pkg.P' (2 * (m : ℤ) * q + k₀) 𝒜.cl =
      normFactor pkg.P' (2 * m : ℤ) 𝒜.cl ^ q * normFactor pkg.P' k₀ 𝒜.cl := by
    unfold normFactor
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    rw [← Real.rpow_natCast _ q, ← Real.rpow_mul hpos_t.le, ← Real.rpow_add hpos_t]
    congr 1; push_cast; ring
  have hB_split : ((((FractionalIdeal.absNorm (cuspB pkg.P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
        (-((2 * (m : ℤ) * q + k₀ : ℤ) : ℝ)) : ℝ) : ℂ) =
      ((((FractionalIdeal.absNorm (cuspB pkg.P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          (-(2 * m : ℤ) : ℝ) : ℝ) : ℂ) ^ q *
        ((((FractionalIdeal.absNorm (cuspB pkg.P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          (-(k₀ : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    rw [← Real.rpow_natCast _ q, ← Real.rpow_mul hpos_B.le, ← Real.rpow_add hpos_B]
    congr 1; push_cast; ring
  have hdet2m : detNormFactor (2 * m : ℤ) 𝒜.mat = 1 := by
    simp [detNormFactor, hdet_mat]
  have hraw_eq : fourierCoeff (cuspPeriodIdeal 𝔫 (cuspRepToGL pkg.P' 𝒜))
      (fun z ↦ f z (cuspRepToGL pkg.P' 𝒜)) 0 = rawConstTerm 𝔫 f g₀ := rfl
  rw [hdet0, mul_one, hu_q, hdet2m, mul_one, mul_pow, hnf_split, hB_split, hraw_eq]
  ring

/-- **Main `htate_norm` Theorem Over Abstract `MultiCuspTateModel`:**
if the complex Fourier constant term `rawConstTerm 𝔫 f g₀` at the orbit representative
`c₀ := Quotient.out ⟦c⟧` matches `(2πi)^{kg}` times the algebraic Tate chart evaluation
`(M.chart c₀).evalHom s`, then `constTermMap P p (2*m*q + k₀) 𝔫 f g₀` equals
`twoPiIPow F k * baseFactor(k₀) * φ (u₀(c)^q * (M.chart c₀).evalHom s)`, with `M.sec c = M.sec c₀`
and `tateUNorm pkg m O O g₀ = tateU₀ pkg m O c`. -/
theorem htate_norm {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Algebra ℤ_[p] O]
    (M : MultiCuspTateModel P p 𝔫 O) (pkg : PrimeToPCuspPackage F p 𝔫)
    (φ : O →+* ℂ) (m q : ℕ) (k₀ : ℤ) {f : AdelicFn F}
    (hf : f ∈ ModularForms (2 * (m : ℤ) * q + k₀) (K1 𝔫))
    (c : CuspPUnramFin p 𝔫)
    (s : Γ(M.Y, (M.chart (Quotient.out (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫)))).W))
    (hraw :
      let c₀ := Quotient.out (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫))
      let g₀ := cuspRepToGL pkg.P' (pkg.rep ⟦c⟧)
      rawConstTerm 𝔫 f g₀ =
        twoPiIPow F (2 * (m : ℤ) * q + k₀) * φ ((M.chart c₀).evalHom s)) :
    let c₀ := Quotient.out (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫))
    let 𝒜 := pkg.rep ⟦c⟧
    let g₀ := cuspRepToGL pkg.P' 𝒜
    M.sec c = M.sec c₀ ∧
    tateUNorm pkg m O O g₀ = tateU₀ pkg m O c ∧
    constTermMap P p (2 * (m : ℤ) * q + k₀) 𝔫 f g₀ =
      twoPiIPow F (2 * (m : ℤ) * q + k₀) *
        (normFactor pkg.P' k₀ 𝒜.cl *
          ((((FractionalIdeal.absNorm (cuspB pkg.P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
            (-(k₀ : ℝ)) : ℝ) : ℂ)) *
        φ (((tateU₀ pkg m O c ^ q : Oˣ) : O) * (M.chart c₀).evalHom s) := by
  intro c₀ 𝒜 g₀
  have hrel : (cuspDiaSetoid p 𝔫).r c c₀ := Quotient.exact (Quotient.out_eq ⟦c⟧).symm
  have hsec : M.sec c = M.sec c₀ := cuspDiaSetoid_sec_eq M hrel
  have hu : tateUNorm pkg m O O g₀ = tateU₀ pkg m O c := by
    classical
    have hmem : mkAdelicCusp 𝔫 g₀ ∈ CuspPUnram p 𝔫 := by
      change 𝒜.toCusp pkg.P' 𝔫 ∈ CuspPUnram p 𝔫
      rw [pkg.hrep_cusp ⟦c⟧]
      exact c₀.2
    have hmk : (⟨mkAdelicCusp 𝔫 g₀, hmem⟩ : CuspPUnramFin p 𝔫) = c₀ :=
      Subtype.ext (pkg.hrep_cusp ⟦c⟧)
    have hq_eq : (⟦c₀⟧ : Quotient (cuspDiaSetoid p 𝔫)) = ⟦c⟧ := Quotient.out_eq ⟦c⟧
    dsimp only [tateUNorm, uNormOfCuspUnit]
    simp only [hmem, ↓reduceDIte, hmk]
    have hid : (algebraMap O O).toMonoidHom = MonoidHom.id O := rfl
    rw [hid, Units.map_id]
    dsimp only [MonoidHom.id_apply, tateU₀]
    rw [hq_eq]
  refine ⟨hsec, hu, ?_⟩
  rw [htate_norm_constTermMap M pkg φ m q k₀ hf c, hraw, map_mul]
  ring

/-- Orbit-level `cuspB`-only `p`-adic unit `N(J)^(-k) ∈ Oˣ` (no `√N(I)` factor; valid for all `p`). -/
def tateBOnlyWeightU₀Quot {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (pkg : PrimeToPCuspPackage F p 𝔫) (k : ℕ) (O : Type*) [CommRing O] [Algebra ℤ_[p] O] :
    Quotient (cuspDiaSetoid p 𝔫) → Oˣ :=
  fun q ↦ Units.map (algebraMap ℤ_[p] O).toMonoidHom (cuspBOnlyPUnit p k (pkg.J q) (pkg.hpJ q))

/-- Orbit-invariant `cuspB`-only `p`-adic cusp unit `N(J)^(-k) ∈ Oˣ`. -/
def tateBOnlyWeightU₀ {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (pkg : PrimeToPCuspPackage F p 𝔫) (k : ℕ) (O : Type*) [CommRing O] [Algebra ℤ_[p] O] :
    CuspPUnramFin p 𝔫 → Oˣ := fun c ↦ tateBOnlyWeightU₀Quot pkg k O ⟦c⟧

/-- Step-`2*m` (`uBdry`) and base-weight `k₀` (`E.ev`) `cuspB`-only cusp units in `Oˣ`. -/
abbrev tateBOnlyU₀ {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰} (pkg : PrimeToPCuspPackage F p 𝔫)
    (m : ℕ) (O : Type*) [CommRing O] [Algebra ℤ_[p] O] := tateBOnlyWeightU₀ pkg (2 * m) O
abbrev tateBOnlyBaseU₀ {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰} (pkg : PrimeToPCuspPackage F p 𝔫)
    (k₀ : ℕ) (O : Type*) [CommRing O] [Algebra ℤ_[p] O] := tateBOnlyWeightU₀ pkg k₀ O

theorem tateBOnlyWeightU₀_dia {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (pkg : PrimeToPCuspPackage F p 𝔫) (k : ℕ) (O : Type*) [CommRing O] [Algebra ℤ_[p] O]
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
    (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫) :
    tateBOnlyWeightU₀ pkg k O ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ =
      tateBOnlyWeightU₀ pkg k O ⟨mkAdelicCusp 𝔫 g, hg⟩ :=
  congrArg (tateBOnlyWeightU₀Quot pkg k O)
    (Quotient.sound (Relation.EqvGen.rel _ _ ⟨𝔞, g, rfl, rfl⟩)).symm

/-- **`cuspB`-Only Constant-Term Normalization (All `p`, Including `p = 2`):**
factors `constTermMap P p (2*m*q + k₀) 𝔫 f g₀` into `φ(tateBOnlyU₀^q) * φ(tateBOnlyBaseU₀)`
times `normFactor pkg.P' (2*m*q + k₀) 𝒜.cl * rawConstTerm 𝔫 f g₀`, with ZERO `√N(I)` in `O`. -/
theorem htate_norm_constTermMap_bOnly {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {O : Type} [CommRing O] [Algebra ℤ_[p] O]
    (pkg : PrimeToPCuspPackage F p 𝔫) (φ : O →+* ℂ) (m q k₀ : ℕ) {f : AdelicFn F}
    (hf : f ∈ ModularForms (2 * (m : ℤ) * q + (k₀ : ℤ)) (K1 𝔫)) (c : CuspPUnramFin p 𝔫) :
    let 𝒜 := pkg.rep ⟦c⟧
    let g₀ := cuspRepToGL pkg.P' 𝒜
    constTermMap P p (2 * (m : ℤ) * q + (k₀ : ℤ)) 𝔫 f g₀ =
      φ ((tateBOnlyU₀ pkg m O c ^ q : Oˣ) : O) * φ ((tateBOnlyBaseU₀ pkg k₀ O c : Oˣ) : O) *
        (normFactor pkg.P' (2 * (m : ℤ) * q + (k₀ : ℤ)) 𝒜.cl * rawConstTerm 𝔫 f g₀) := by
  intro 𝒜 g₀
  have hmem : mkAdelicCusp 𝔫 g₀ ∈ CuspPUnram p 𝔫 := by
    change 𝒜.toCusp pkg.P' 𝔫 ∈ CuspPUnram p 𝔫
    rw [pkg.hrep_cusp ⟦c⟧]; exact (Quotient.out (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫))).2
  rw [constTermMap_eq_of_polarization P pkg.P' p hf]
  simp only [constTermMap, hmem, ↓reduceIte,
    normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm pkg.P' hf]
  rw [← normConstTerm_eq_diffNorm_mul_adelicNormConstTerm (f := f) pkg.P' 𝒜]; unfold normConstTerm
  have hdet_mat : (𝒜.mat : Matrix (Fin 2) (Fin 2) F).det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, pkg.hrep_det ⟦c⟧, Units.val_one]
  have hdet_any : ∀ w : ℤ, detNormFactor w 𝒜.mat = 1 := fun w ↦ by simp [detNormFactor, hdet_mat]
  have hu_step := map_cuspBOnlyPUnit_eq φ pkg.P' (2 * m) 𝒜 (pkg.hrep_det ⟦c⟧) (pkg.hrep_J ⟦c⟧) (pkg.hpJ ⟦c⟧)
  have hu_base := map_cuspBOnlyPUnit_eq φ pkg.P' k₀ 𝒜 (pkg.hrep_det ⟦c⟧) (pkg.hrep_J ⟦c⟧) (pkg.hpJ ⟦c⟧)
  rw [hdet_any _, mul_one] at hu_step hu_base
  let b := ((FractionalIdeal.absNorm (cuspB pkg.P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)
  have hu_q' : φ ((tateBOnlyU₀ pkg m O c ^ q : Oˣ) : O) = ((b ^ (-((2 * m : ℕ) : ℤ) : ℝ) : ℝ) : ℂ) ^ q := by
    change φ ((tateBOnlyU₀ pkg m O c : O) ^ q) = _; rw [map_pow]; exact congrArg (· ^ q) hu_step
  have hpos_B : (0 : ℝ) < b := by
    dsimp only [b]; exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  have hB_split : ((b ^ (-((2 * (m : ℤ) * q + (k₀ : ℤ) : ℤ) : ℝ)) : ℝ) : ℂ) =
      ((b ^ (-((2 * m : ℕ) : ℤ) : ℝ) : ℝ) : ℂ) ^ q * ((b ^ (-(k₀ : ℤ) : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]; congr 1
    rw [← Real.rpow_natCast _ q, ← Real.rpow_mul hpos_B.le, ← Real.rpow_add hpos_B]
    congr 1; push_cast; ring
  rw [hdet_any _, mul_one, hu_q', show φ ((tateBOnlyBaseU₀ pkg k₀ O c : Oˣ) : O) = _ from hu_base,
    hB_split]; dsimp only [b]; change rawConstTerm 𝔫 f g₀ * _ * _ = _; ring

end TateUnitLiftAndNorm

end Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
