module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.GenericFiberCuspStalks
public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatSpecialFiber
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.CompletedLocIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.FormalCuspChartTransfer
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs

/-!
# Generic Boundary Point Data and Fraction-Field Bridge Lemmas (`GenericPointData`)

Given `D : FormalCuspChartData O toBase` over a complete DVR `O`:
1. `D.genericBasePoint := genericPoint (Spec (.of O))`, `D.genericPoint := D.section_ D.genericBasePoint`,
   `D.genericPoint_mem : D.genericPoint ∈ D.W`, and `D.genericPrimeIdeal_eq`.
2. `D.TK`, `D.iotaT`, `D.genericChartHom`, `D.genericStalkHom`, `D.genericAdicLiftHom`.
3. `D.genericStalkLocalizationEquiv : Localization.AtPrime (RingHom.ker D.evalStalkHom) ≃+* 𝒪_{Y, D.genericPoint}`
   and `ringKrullDim_genericStalk_le`.
4. Bridge lemmas `hfrac_of_local_frac_surj`, `hfrac_of_chart_frac_surj`,
   `hfrac_of_functionField_surj`, `hfrac_of_genericStalk_frac_surj`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField Order
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.FormalCuspChartData

section GenericPointData

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}

/-- Generic point of `Spec O`. -/
def genericBasePoint (_D : FormalCuspChartData (F := F) O toBase) : Spec (.of O) :=
  genericPoint (Spec (.of O))

/-- Generic boundary point `η := D.section_ (genericPoint (Spec O))` of the cusp chart `D`. -/
def genericPoint (D : FormalCuspChartData (F := F) O toBase) : Y :=
  D.section_ D.genericBasePoint

theorem genericPoint_mem (D : FormalCuspChartData (F := F) O toBase) :
    D.genericPoint ∈ D.W := by
  rw [← SetLike.mem_coe, ← D.hW.range_fromSpec]
  exact ⟨Spec.map (CommRingCat.ofHom D.evalHom) D.genericBasePoint, rfl⟩

theorem genericBasePoint_asIdeal (D : FormalCuspChartData (F := F) O toBase) :
    D.genericBasePoint.asIdeal = ⊥ :=
  congrArg PrimeSpectrum.asIdeal (genericPoint_eq_bot_of_affine (CommRingCat.of O))

theorem genericPrimeIdeal_eq (D : FormalCuspChartData (F := F) O toBase) :
    let _ : (RingHom.ker D.evalHom).IsPrime := by
      change ((⊥ : Ideal O).comap D.evalHom).IsPrime; infer_instance
    D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩ =
      ⟨RingHom.ker D.evalHom, inferInstance⟩ := by
  have _ : (RingHom.ker D.evalHom).IsPrime := by
    change ((⊥ : Ideal O).comap D.evalHom).IsPrime; infer_instance
  have hfrom : D.hW.fromSpec (D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩) =
      D.hW.fromSpec (Spec.map (CommRingCat.ofHom D.evalHom) D.genericBasePoint) :=
    D.hW.fromSpec_primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩
  have hinj : Function.Injective D.hW.fromSpec :=
    D.hW.isOpenImmersion_fromSpec.base_open.injective
  refine (hinj hfrom).trans ?_
  refine PrimeSpectrum.ext (Ideal.ext fun x ↦ ?_)
  change x ∈ Ideal.comap D.evalHom D.genericBasePoint.asIdeal ↔ _
  rw [D.genericBasePoint_asIdeal, Ideal.mem_comap, Ideal.mem_bot, RingHom.mem_ker]

/-- Generic-fiber formal `q`-expansion target `FormalRingQ0Lat ... (FractionRing O)`. -/
abbrev TK (D : FormalCuspChartData (F := F) O toBase) : Type :=
  FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL (FractionRing O)

/-- Coefficient base-change map `D.T →+* D.TK` (`O ↪ FractionRing O`). -/
def iotaT (D : FormalCuspChartData (F := F) O toBase) : D.T →+* D.TK :=
  formalRingQ0LatMap D.L D.M_hi D.hL D.U D.hU D.hUL (algebraMap O (FractionRing O))

theorem iotaT_injective (D : FormalCuspChartData (F := F) O toBase) :
    Function.Injective D.iotaT := by
  intro x y hxy
  refine Subtype.ext (Subtype.ext (FormalQSeries.ext (funext fun ν ↦ ?_)))
  apply IsFractionRing.injective O (FractionRing O)
  exact congrArg (fun z : D.TK ↦ z.1.1.coeff ν) hxy

theorem iotaT_constHom (D : FormalCuspChartData (F := F) O toBase) (o : O) :
    D.iotaT (FormalRingQ0Lat.constHom O o) =
      FormalRingQ0Lat.constHom (FractionRing O) (algebraMap O (FractionRing O) o) := by
  refine Subtype.ext (Subtype.ext (FormalQSeries.ext (funext fun ν ↦ ?_)))
  change algebraMap O (FractionRing O) (if ν = PosSupport.zero D.M_hi then o else 0) =
    if ν = PosSupport.zero D.M_hi then algebraMap O (FractionRing O) o else 0
  split_ifs <;> simp

/-- Affine-chart `q`-expansion into `D.TK`: `Γ(Y, D.W) →+* D.TK`. -/
def genericChartHom (D : FormalCuspChartData (F := F) O toBase) : Γ(Y, D.W) →+* D.TK :=
  D.iotaT.comp D.φ

theorem genericChartHom_injective (D : FormalCuspChartData (F := F) O toBase) :
    Function.Injective D.genericChartHom :=
  D.iotaT_injective.comp D.hφ_inj

private lemma constCoeff_constHom_eq (R : Type) [CommRing R]
    (D : FormalCuspChartData (F := F) O toBase) (r : R) :
    FormalRingQ0Lat.constCoeffHom (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
      (U := D.U) (hU := D.hU) (hUL := D.hUL) R (FormalRingQ0Lat.constHom R r) = r := by
  change (if PosSupport.zero D.M_hi = PosSupport.zero D.M_hi then r else 0) = r; simp

theorem genericChartHom_base (D : FormalCuspChartData (F := F) O toBase) (o : O) :
    D.genericChartHom (openBaseRingHom toBase D.W o) =
      FormalRingQ0Lat.constHom (FractionRing O) (algebraMap O (FractionRing O) o) := by
  rw [genericChartHom, RingHom.comp_apply, D.hφ_base, D.iotaT_constHom]

/-- Stalk `q`-expansion at the generic boundary point `D.genericPoint`: `𝒪_{Y, η} →+* D.TK`. -/
def genericStalkHom (D : FormalCuspChartData (F := F) O toBase) :
    Y.presheaf.stalk D.genericPoint →+* D.TK :=
  let _ : Algebra Γ(Y, D.W) (Y.presheaf.stalk D.genericPoint) :=
    (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem).hom.toAlgebra
  have _ : IsLocalization (D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩).asIdeal.primeCompl
      (Y.presheaf.stalk D.genericPoint) :=
    D.hW.isLocalization_stalk ⟨D.genericPoint, D.genericPoint_mem⟩
  IsLocalization.lift (M := (D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩).asIdeal.primeCompl)
      (S := Y.presheaf.stalk D.genericPoint) (g := D.genericChartHom) fun s ↦ by
    refine (isUnit_iff_constCoeff_formalRingQ0Lat (D.genericChartHom s.1)).mpr ?_
    change IsUnit (algebraMap O (FractionRing O) (D.evalHom s.1))
    refine IsUnit.mk0 (algebraMap O (FractionRing O) (D.evalHom s.1)) ?_
    have hs : s.1 ∉ RingHom.ker D.evalHom := by
      have _ : (RingHom.ker D.evalHom).IsPrime := by
        change ((⊥ : Ideal O).comap D.evalHom).IsPrime; infer_instance
      set x := s.1
      have hmem : x ∉ (D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩).asIdeal := s.2
      rwa [D.genericPrimeIdeal_eq] at hmem
    exact (map_ne_zero_iff _ (IsFractionRing.injective O (FractionRing O))).mpr
      (fun h0 ↦ hs (RingHom.mem_ker.mpr h0))

@[simp]
theorem genericStalkHom_germ (D : FormalCuspChartData (F := F) O toBase) (a : Γ(Y, D.W)) :
    D.genericStalkHom (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem a) =
      D.genericChartHom a := by
  let _ : Algebra Γ(Y, D.W) (Y.presheaf.stalk D.genericPoint) :=
    (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem).hom.toAlgebra
  have _ : IsLocalization (D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩).asIdeal.primeCompl
      (Y.presheaf.stalk D.genericPoint) :=
    D.hW.isLocalization_stalk ⟨D.genericPoint, D.genericPoint_mem⟩
  exact IsLocalization.lift_eq _ a

instance instIsLocalHom_genericStalkHom (D : FormalCuspChartData (F := F) O toBase) :
    let _ : IsLocalRing D.TK := isLocalRing_formalRingQ0Lat
    IsLocalHom D.genericStalkHom := by
  let M_η := (D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩).asIdeal.primeCompl
  let _ : IsLocalRing D.TK := isLocalRing_formalRingQ0Lat
  let _ : Algebra Γ(Y, D.W) (Y.presheaf.stalk D.genericPoint) :=
    (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem).hom.toAlgebra
  have _ : IsLocalization M_η (Y.presheaf.stalk D.genericPoint) :=
    D.hW.isLocalization_stalk ⟨D.genericPoint, D.genericPoint_mem⟩
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨⟨a, s⟩, hax⟩ := IsLocalization.surj M_η x
  have h1 : x * algebraMap Γ(Y, D.W) (Y.presheaf.stalk D.genericPoint) s.1 =
      algebraMap Γ(Y, D.W) (Y.presheaf.stalk D.genericPoint) a := hax
  have ha_u : IsUnit (D.genericChartHom a) := by
    have hm : IsUnit (D.genericStalkHom (x * algebraMap Γ(Y, D.W) _ s.1)) := by
      rw [map_mul]
      exact hx.mul (IsUnit.map D.genericStalkHom
        (IsLocalization.map_units (M := M_η) (Y.presheaf.stalk D.genericPoint) s))
    rwa [h1, show D.genericStalkHom (algebraMap Γ(Y, D.W) _ a) = D.genericChartHom a from
      D.genericStalkHom_germ a] at hm
  have ha_mem : a ∈ M_η := by
    have _ : (RingHom.ker D.evalHom).IsPrime := by
      change ((⊥ : Ideal O).comap D.evalHom).IsPrime; infer_instance
    change a ∉ (D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩).asIdeal
    rw [D.genericPrimeIdeal_eq]
    change ¬ D.evalHom a = 0
    have hcc := (isUnit_iff_constCoeff_formalRingQ0Lat (D.genericChartHom a)).mp ha_u
    intro h0
    have hcz : FormalRingQ0Lat.constCoeffHom (FractionRing O) (D.genericChartHom a) = 0 := by
      change algebraMap O (FractionRing O) (D.evalHom a) = 0; rw [h0, map_zero]
    change IsUnit (FormalRingQ0Lat.constCoeffHom (FractionRing O) (D.genericChartHom a)) at hcc
    rw [hcz] at hcc
    exact not_isUnit_zero hcc
  exact isUnit_of_mul_isUnit_left (h1 ▸ IsLocalization.map_units (M := M_η) _ ⟨a, ha_mem⟩)

/-- Canonical `𝔪_η`-adic lift at the generic boundary point:
`AdicCompletion (maximalIdeal 𝒪_{Y, η}) 𝒪_{Y, η} →+* D.TK`. -/
def genericAdicLiftHom (D : FormalCuspChartData (F := F) O toBase) :
    AdicCompletion (maximalIdeal (Y.presheaf.stalk D.genericPoint))
        (Y.presheaf.stalk D.genericPoint) →+* D.TK :=
  formalRingQ0LatAdicLiftHomOfField D.genericStalkHom

/-- The closed-point stalk localized at `ker D.evalStalkHom` is canonically isomorphic to
`Y.presheaf.stalk D.genericPoint`, provided `Y.presheaf.stalk D.c` is a domain. -/
def genericStalkLocalizationEquiv (D : FormalCuspChartData (F := F) O toBase)
    [IsDomain (Y.presheaf.stalk D.c)] :
    let _ : (RingHom.ker D.evalStalkHom).IsPrime := by
      have : RingHom.ker D.evalStalkHom = (⊥ : Ideal O).comap D.evalStalkHom := rfl
      rw [this]; exact Ideal.comap_isPrime _ ⊥
    Localization.AtPrime (RingHom.ker D.evalStalkHom) ≃+* Y.presheaf.stalk D.genericPoint := by
  haveI h𝔮_prime : (RingHom.ker D.evalStalkHom).IsPrime := by
    change ((⊥ : Ideal O).comap D.evalStalkHom).IsPrime; infer_instance
  haveI hker_prime : (RingHom.ker D.evalHom).IsPrime := by
    change ((⊥ : Ideal O).comap D.evalHom).IsPrime; infer_instance
  let R_c : Type := Y.presheaf.stalk D.c
  let R_η : Type := Y.presheaf.stalk D.genericPoint
  let R_loc : Type := Localization.AtPrime (RingHom.ker D.evalStalkHom)
  let g_c : Γ(Y, D.W) →+* R_c := (Y.presheaf.germ D.W D.c D.hc_mem).hom
  let g_η : Γ(Y, D.W) →+* R_η := (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem).hom
  let M_c := (D.hW.primeIdealOf ⟨D.c, D.hc_mem⟩).asIdeal.primeCompl
  let M_η := (D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩).asIdeal.primeCompl
  let f₁ : R_c →+* R_η := by
    letI : Algebra Γ(Y, D.W) R_c := g_c.toAlgebra
    haveI : IsLocalization M_c R_c := D.hW.isLocalization_stalk ⟨D.c, D.hc_mem⟩
    exact IsLocalization.lift (M := M_c) (S := R_c) (g := g_η) fun s ↦ by
      let _ : Algebra Γ(Y, D.W) R_η := g_η.toAlgebra
      have _ : IsLocalization M_η R_η := D.hW.isLocalization_stalk ⟨D.genericPoint, D.genericPoint_mem⟩
      refine IsLocalization.map_units (M := M_η) R_η ⟨s.1, fun hs_mem ↦ s.2 ?_⟩
      change s.1 ∈ (D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩).asIdeal at hs_mem
      rw [D.genericPrimeIdeal_eq] at hs_mem
      change s.1 ∈ (D.hW.primeIdealOf ⟨D.c, D.hc_mem⟩).asIdeal
      rw [D.primeIdeal_eq]
      exact Ideal.comap_mono bot_le hs_mem
  have hf₁_germ (a : Γ(Y, D.W)) : f₁ (g_c a) = g_η a := by
    let _ : Algebra Γ(Y, D.W) R_c := g_c.toAlgebra
    have _ : IsLocalization M_c R_c := D.hW.isLocalization_stalk ⟨D.c, D.hc_mem⟩
    exact IsLocalization.lift_eq _ a
  let toLoc : R_c →+* R_loc := algebraMap R_c R_loc
  let φ_loc : R_loc →+* R_η := IsLocalization.lift (M := (RingHom.ker D.evalStalkHom).primeCompl)
    (S := R_loc) (g := f₁) fun s ↦ by
      let _ : Algebra Γ(Y, D.W) R_c := g_c.toAlgebra
      have _ : IsLocalization M_c R_c := D.hW.isLocalization_stalk ⟨D.c, D.hc_mem⟩
      obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.surj M_c s.1
      have hst : s.1 * g_c t.1 = g_c a := hat
      have ha_nker : a ∉ RingHom.ker D.evalHom := by
        intro ha
        have hs_ker : s.1 * g_c t.1 ∈ RingHom.ker D.evalStalkHom := by
          rw [hst, RingHom.mem_ker, D.evalStalkHom_germ, RingHom.mem_ker.mp ha]
        rcases h𝔮_prime.mem_or_mem hs_ker with h1 | h2
        · exact s.2 h1
        · have ht_mem : t.1 ∈ (D.hW.primeIdealOf ⟨D.c, D.hc_mem⟩).asIdeal := by
            rw [D.primeIdeal_eq]
            change D.evalHom t.1 ∈ maximalIdeal O
            rw [← D.evalStalkHom_germ, RingHom.mem_ker.mp h2]
            exact Ideal.zero_mem _
          exact t.2 ht_mem
      have ha_mem_η : a ∈ M_η := by
        change a ∉ (D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩).asIdeal
        rwa [D.genericPrimeIdeal_eq]
      have hu_a : IsUnit (g_η a) := by
        let _ : Algebra Γ(Y, D.W) R_η := g_η.toAlgebra
        have _ : IsLocalization M_η R_η := D.hW.isLocalization_stalk ⟨D.genericPoint, D.genericPoint_mem⟩
        exact IsLocalization.map_units (M := M_η) R_η ⟨a, ha_mem_η⟩
      have heq : f₁ s.1 * g_η t.1 = g_η a := by
        rw [← hf₁_germ t.1, ← hf₁_germ a, ← map_mul, hst]
      exact isUnit_of_mul_isUnit_left (heq ▸ hu_a)
  have hφ_loc (x : R_c) : φ_loc (toLoc x) = f₁ x := IsLocalization.lift_eq _ x
  let φ_η : R_η →+* R_loc := by
    letI : Algebra Γ(Y, D.W) R_η := g_η.toAlgebra
    haveI : IsLocalization M_η R_η := D.hW.isLocalization_stalk ⟨D.genericPoint, D.genericPoint_mem⟩
    exact IsLocalization.lift (M := M_η) (S := R_η) (g := toLoc.comp g_c) fun s ↦ by
      refine IsLocalization.map_units (M := (RingHom.ker D.evalStalkHom).primeCompl) R_loc
        ⟨g_c s.1, fun hs ↦ s.2 ?_⟩
      change s.1 ∈ (D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩).asIdeal
      rw [D.genericPrimeIdeal_eq, RingHom.mem_ker, ← D.evalStalkHom_germ]
      exact RingHom.mem_ker.mp hs
  have hφ_η (a : Γ(Y, D.W)) : φ_η (g_η a) = toLoc (g_c a) := by
    let _ : Algebra Γ(Y, D.W) R_η := g_η.toAlgebra
    have _ : IsLocalization M_η R_η := D.hW.isLocalization_stalk ⟨D.genericPoint, D.genericPoint_mem⟩
    exact IsLocalization.lift_eq _ a
  refine RingEquiv.ofRingHom φ_loc φ_η ?_ ?_
  · let _ : Algebra Γ(Y, D.W) R_η := g_η.toAlgebra
    have _ : IsLocalization M_η R_η := D.hW.isLocalization_stalk ⟨D.genericPoint, D.genericPoint_mem⟩
    refine IsLocalization.ringHom_ext M_η ?_
    ext a
    change φ_loc (φ_η (g_η a)) = g_η a
    rw [hφ_η, hφ_loc, hf₁_germ]
  · refine IsLocalization.ringHom_ext (RingHom.ker D.evalStalkHom).primeCompl ?_
    let _ : Algebra Γ(Y, D.W) R_c := g_c.toAlgebra
    have _ : IsLocalization M_c R_c := D.hW.isLocalization_stalk ⟨D.c, D.hc_mem⟩
    refine IsLocalization.ringHom_ext M_c ?_
    ext a
    change φ_η (φ_loc (toLoc (g_c a))) = toLoc (g_c a)
    rw [hφ_loc, hf₁_germ, hφ_η]

@[simp]
theorem genericStalkLocalizationEquiv_germ (D : FormalCuspChartData (F := F) O toBase)
    [IsDomain (Y.presheaf.stalk D.c)] (a : Γ(Y, D.W)) :
    let _ : (RingHom.ker D.evalStalkHom).IsPrime := by
      change ((⊥ : Ideal O).comap D.evalStalkHom).IsPrime; infer_instance
    D.genericStalkLocalizationEquiv
        (algebraMap (Y.presheaf.stalk D.c)
          (Localization.AtPrime (RingHom.ker D.evalStalkHom))
          (Y.presheaf.germ D.W D.c D.hc_mem a)) =
      Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem a := by
  dsimp only [genericStalkLocalizationEquiv]
  let _ : Algebra Γ(Y, D.W) (Y.presheaf.stalk D.c) :=
    (Y.presheaf.germ D.W D.c D.hc_mem).hom.toAlgebra
  have _ : IsLocalization (D.hW.primeIdealOf ⟨D.c, D.hc_mem⟩).asIdeal.primeCompl
      (Y.presheaf.stalk D.c) := D.hW.isLocalization_stalk ⟨D.c, D.hc_mem⟩
  exact (IsLocalization.lift_eq _ _).trans (IsLocalization.lift_eq _ _)

theorem ringKrullDim_genericStalk_le (D : FormalCuspChartData (F := F) O toBase)
    [IsDomain (Y.presheaf.stalk D.c)] {d : ℕ}
    (hdim : ringKrullDim (Y.presheaf.stalk D.c) ≤ (d : WithBot ℕ∞) + 1) :
    ringKrullDim (Y.presheaf.stalk D.genericPoint) ≤ (d : WithBot ℕ∞) := by
  let R_c := Y.presheaf.stalk D.c
  let 𝔮 := RingHom.ker D.evalStalkHom
  have h𝔮_prime : 𝔮.IsPrime := by
    change ((⊥ : Ideal O).comap D.evalStalkHom).IsPrime; infer_instance
  let R_loc := Localization.AtPrime 𝔮
  let e := D.genericStalkLocalizationEquiv
  rw [← ringKrullDim_eq_of_ringEquiv e]
  have h𝔮_lt : 𝔮 < maximalIdeal R_c := by
    refine lt_of_le_of_ne (le_maximalIdeal h𝔮_prime.ne_top) fun heq ↦ ?_
    obtain ⟨ϖ, hϖ_irred⟩ := IsDiscreteValuationRing.exists_irreducible (R := O)
    let x := Y.presheaf.germ ⊤ D.c trivial (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ))
    have hx_eval : D.evalStalkHom x = ϖ := by
      change FormalRingQ0Lat.constCoeffHom O (D.ψ x) = ϖ
      rw [D.hϖ_compat, constCoeff_constHom_eq]
    have hx_max : x ∈ maximalIdeal R_c := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hxu : IsUnit ϖ := hx_eval ▸ hu.map D.evalStalkHom
      exact hϖ_irred.not_isUnit hxu
    rw [← heq, RingHom.mem_ker, hx_eval] at hx_max
    exact hϖ_irred.ne_zero hx_max
  refine iSup_le fun s ↦ ?_
  let q (i : Fin (s.length + 1)) : PrimeSpectrum R_c :=
    ⟨(s.toFun i).asIdeal.comap (algebraMap R_c R_loc), inferInstance⟩
  have hq_mono : StrictMono q := fun i j hij ↦
    lt_of_le_of_ne (Ideal.comap_mono (s.strictMono hij).le) fun heq ↦
      (s.strictMono hij).ne (PrimeSpectrum.localization_comap_injective R_loc 𝔮.primeCompl
        (PrimeSpectrum.ext (congrArg PrimeSpectrum.asIdeal heq)))
  have hlast_le : (q (Fin.last s.length)).asIdeal ≤ 𝔮 := by
    intro x hx
    by_contra hxn
    have hu : IsUnit (algebraMap R_c R_loc x) :=
      IsLocalization.map_units (M := 𝔮.primeCompl) R_loc ⟨x, hxn⟩
    exact (s.toFun (Fin.last s.length)).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hu)
  have hlast_lt : q (Fin.last s.length) < closedPoint R_c :=
    show (q (Fin.last s.length)).asIdeal < (closedPoint R_c).asIdeal from
      lt_of_le_of_lt hlast_le h𝔮_lt
  let t : Fin (s.length + 2) → PrimeSpectrum R_c := Fin.snoc q (closedPoint R_c)
  have ht_mono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    by_cases hi : i.1 < s.length
    · let i' : Fin s.length := ⟨i.1, hi⟩
      rw [show i.castSucc = i'.castSucc.castSucc from Fin.ext rfl,
        show i.succ = i'.succ.castSucc from Fin.ext rfl]
      simp only [t, Fin.snoc_castSucc]; exact hq_mono Fin.castSucc_lt_succ
    · have hi_eq : i = Fin.last s.length := Fin.ext (by dsimp [Fin.last]; omega)
      subst hi_eq; simp only [t, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      exact hlast_lt
  have hle : ((s.length + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R_c :=
    le_iSup_of_le (⟨s.length + 1, t, fun _ ↦ ht_mono Fin.castSucc_lt_succ⟩ :
      LTSeries (PrimeSpectrum R_c)) le_rfl
  have hbound : ((s.length + 1 : ℕ) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) + 1 := hle.trans hdim
  have hnat : s.length + 1 ≤ d + 1 := by exact_mod_cast hbound
  exact_mod_cast Nat.le_of_succ_le_succ hnat

end GenericPointData

end Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.FormalCuspChartData
