module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.BaseChangeChartInjective
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.LocalCompletionComparison
public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonGlobalSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.FormalCuspChartTransfer
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.AdicCompletionUnique
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# `CycAway` Ring-Iso Bridge and Base-Ring Transport for `FormalCuspChartData`

Relates `S7CommonUnramifiedSetup` (`OGlob = CycAway (M * m) (M * m)`) and `S2BaseChangePackage`
(`OGlob = CycAway (M * m) (M_T * M * m)` when `M_T ∣ M`):
1. `cycAwayIsoOfDvd`: canonical ring isomorphism `CycAway N N ≃+* CycAway N D` when `N ∣ D` and
   `D ∣ N * N`, commuting with `algebraMap (𝓞 (CyclotomicField N ℚ))` and `cycAwayComplexHom`.
2. `localCompletionSetupOfDvd` & `oUnrEquivOfDvd`: builds the matching `LocalCompletionSetup`
   at the same prime `S.v` and the canonical isomorphism `S.OUnr ≃+* S_D.OUnr` compatible with
   `toUnr`.
3. `formalRingQ0LatRingEquiv` & `chartMapBaseRing`: transports any `FormalCuspChartData` across
   a ring equivalence `e : O₁ ≃+* O₂` between complete DVRs, preserving `W`, `c`, `stalk`, and
   `ringKrullDim`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge

/-! ### 1. `CycAway N N ≃+* CycAway N D` when `N ∣ D` and `D ∣ N * N` -/

section CycAwayIso

/-- Canonical ring isomorphism `CycAway N N ≃+* CycAway N D` when `N ∣ D` and `D ∣ N * N`
(in particular `D = M_T * M * m` with `N = M * m` and `M_T ∣ M`). -/
def cycAwayIsoOfDvd (N D : ℕ) [NeZero N] [NeZero D] (hND : N ∣ D) (hDN : D ∣ N * N) :
    CycAway N N ≃+* CycAway N D :=
  let K := CyclotomicField N ℚ
  let hN_unit : IsUnit (algebraMap (𝓞 K) (CycAway N D) (N : 𝓞 K)) := by
    simpa only [map_natCast] using isUnit_natCast_cycAway_of_dvd N D N hND
  let hD_unit : IsUnit (algebraMap (𝓞 K) (CycAway N N) (D : 𝓞 K)) := by
    have hN2 : IsUnit ((N * N : ℕ) : CycAway N N) := by
      push_cast
      exact (isUnit_natCast_cycAway_of_dvd N N N dvd_rfl).mul
        (isUnit_natCast_cycAway_of_dvd N N N dvd_rfl)
    simpa only [map_natCast] using isUnit_of_dvd_unit (Nat.cast_dvd_cast hDN) hN2
  let f : CycAway N N →+* CycAway N D := IsLocalization.Away.lift (N : 𝓞 K) hN_unit
  let g : CycAway N D →+* CycAway N N := IsLocalization.Away.lift (D : 𝓞 K) hD_unit
  have hf_eq (a : 𝓞 K) : f (algebraMap (𝓞 K) (CycAway N N) a) = algebraMap (𝓞 K) (CycAway N D) a :=
    IsLocalization.lift_eq _ a
  have hg_eq (a : 𝓞 K) : g (algebraMap (𝓞 K) (CycAway N D) a) = algebraMap (𝓞 K) (CycAway N N) a :=
    IsLocalization.lift_eq _ a
  have hgf : g.comp f = RingHom.id (CycAway N N) :=
    IsLocalization.ringHom_ext (Submonoid.powers (N : 𝓞 K)) <| RingHom.ext fun a ↦ by
      simp only [RingHom.comp_apply, RingHom.id_apply, hf_eq, hg_eq]
  have hfg : f.comp g = RingHom.id (CycAway N D) :=
    IsLocalization.ringHom_ext (Submonoid.powers (D : 𝓞 K)) <| RingHom.ext fun a ↦ by
      simp only [RingHom.comp_apply, RingHom.id_apply, hg_eq, hf_eq]
  { toFun := f
    invFun := g
    left_inv := RingHom.congr_fun hgf
    right_inv := RingHom.congr_fun hfg
    map_mul' := f.map_mul
    map_add' := f.map_add }

theorem cycAwayIsoOfDvd_algebraMap (N D : ℕ) [NeZero N] [NeZero D] (hND : N ∣ D) (hDN : D ∣ N * N)
    (a : 𝓞 (CyclotomicField N ℚ)) :
    cycAwayIsoOfDvd N D hND hDN (algebraMap _ (CycAway N N) a) = algebraMap _ (CycAway N D) a := by
  dsimp only [cycAwayIsoOfDvd, RingEquiv.coe_mk, Equiv.coe_fn_mk]
  exact IsLocalization.lift_eq _ a

theorem cycAwayIsoOfDvd_symm_algebraMap (N D : ℕ) [NeZero N] [NeZero D] (hND : N ∣ D)
    (hDN : D ∣ N * N) (a : 𝓞 (CyclotomicField N ℚ)) :
    (cycAwayIsoOfDvd N D hND hDN).symm (algebraMap _ (CycAway N D) a) =
      algebraMap _ (CycAway N N) a :=
  (cycAwayIsoOfDvd N D hND hDN).injective <| by
    rw [RingEquiv.apply_symm_apply, cycAwayIsoOfDvd_algebraMap]

theorem cycAwayComplexHom_comp_cycAwayIsoOfDvd (N D : ℕ) [NeZero N] [NeZero D]
    (hND : N ∣ D) (hDN : D ∣ N * N) :
    (cycAwayComplexHom N D (NeZero.ne D)).comp (cycAwayIsoOfDvd N D hND hDN).toRingHom =
      cycAwayComplexHom N N (NeZero.ne N) :=
  IsLocalization.ringHom_ext (Submonoid.powers (N : 𝓞 (CyclotomicField N ℚ))) <| RingHom.ext fun a ↦ by
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      cycAwayIsoOfDvd_algebraMap, cycAwayComplexHom, awayLift_algebraMap]

end CycAwayIso

/-! ### 2. Matching `LocalCompletionSetup` at `S.v` and `S.OUnr ≃+* S_D.OUnr` -/

section LocalCompletionBridge

/-- Transfers `S : LocalCompletionSetup N N p hpN` to `LocalCompletionSetup N D p hpD` at the
exact same prime `S.v` whenever `N ∣ D` and `D ∣ N * N`. -/
def localCompletionSetupOfDvd {N D p : ℕ} [NeZero N] [NeZero D] [Fact p.Prime]
    {hpN : ¬ p ∣ N} (hpD : ¬ p ∣ D) (hND : N ∣ D) (hDN : D ∣ N * N)
    (S : LocalCompletionSetup N N p hpN) : LocalCompletionSetup N D p hpD :=
  let K := CyclotomicField N ℚ
  let e : CycAway N N ≃+* CycAway N D := cycAwayIsoOfDvd N D hND hDN
  let 𝔭D : Ideal (CycAway N D) := S.𝔭.map e.toRingHom
  have h𝔭_eq : 𝔭D = S.v.1.asIdeal.map (algebraMap (𝓞 K) (CycAway N D)) := by
    dsimp only [𝔭D]
    rw [S.h𝔭_eq, Ideal.map_map]
    congr 1
    exact RingHom.ext fun a ↦ cycAwayIsoOfDvd_algebraMap N D hND hDN a
  have h𝔭_prime : 𝔭D.IsPrime := Ideal.map_isPrime_of_equiv e
  have h𝔭_ne_bot : 𝔭D ≠ ⊥ := fun hbot ↦ S.h𝔭_ne_bot <| by
    rw [eq_bot_iff]; intro x hx
    have h1 : e x = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem e.toRingHom hx)
    exact Ideal.mem_bot.mpr (e.injective (h1.trans (map_zero e).symm))
  have hp_mem : (p : CycAway N D) ∈ 𝔭D := by
    simpa only [map_natCast] using Ideal.mem_map_of_mem e.toRingHom S.hp_mem
  ⟨S.v, 𝔭D, h𝔭_eq, h𝔭_prime, h𝔭_ne_bot, hp_mem⟩

/-- Canonical isomorphism `S.OUnr ≃+* (localCompletionSetupOfDvd ... S).OUnr` via the common
completion `S.v.1.adicCompletionIntegers (CyclotomicField N ℚ)`. -/
def oUnrEquivOfDvd {N D p : ℕ} [NeZero N] [NeZero D] [Fact p.Prime]
    {hpN : ¬ p ∣ N} (hpD : ¬ p ∣ D) (hND : N ∣ D) (hDN : D ∣ N * N)
    (S : LocalCompletionSetup N N p hpN) :
    S.OUnr ≃+* (localCompletionSetupOfDvd hpD hND hDN S).OUnr :=
  S.oUnrEquivIntegers.trans (localCompletionSetupOfDvd hpD hND hDN S).oUnrEquivIntegers.symm

private lemma oUnrEquivIntegers_toUnr {N D p : ℕ} [NeZero D] [Fact p.Prime] {hpD : ¬ p ∣ D}
    (S : LocalCompletionSetup N D p hpD) (x : CycAway N D) :
    S.oUnrEquivIntegers (S.toUnr x) = cycAwayToIntegers S x := by
  let K := CyclotomicField N ℚ
  let O_v := S.v.1.adicCompletionIntegers K
  let : Algebra S.RLoc O_v := (rLocToIntegers S).toAlgebra
  have h1 : S.oUnrEquivIntegers (algebraMap S.RLoc S.OUnr (algebraMap (CycAway N D) S.RLoc x)) =
      rLocToIntegers S (algebraMap (CycAway N D) S.RLoc x) := by
    dsimp only [LocalCompletionSetup.oUnrEquivIntegers, RingEquiv.trans_apply]
    have hm : AdicCompletion.mapₐ (Algebra.ofId S.RLoc O_v) (maximalIdeal_rLoc_le_comap S)
        (algebraMap S.RLoc S.OUnr (algebraMap (CycAway N D) S.RLoc x)) =
        algebraMap O_v (AdicCompletion (maximalIdeal O_v) O_v)
          (rLocToIntegers S (algebraMap (CycAway N D) S.RLoc x)) :=
      AdicCompletion.mapₐ_of _ _ _
    change (AdicCompletion.ofAlgEquiv (maximalIdeal O_v)).symm
      (AdicCompletion.mapₐ (Algebra.ofId S.RLoc O_v) (maximalIdeal_rLoc_le_comap S)
        (algebraMap S.RLoc S.OUnr (algebraMap (CycAway N D) S.RLoc x))) = _
    rw [hm]
    exact (AdicCompletion.ofAlgEquiv (maximalIdeal O_v)).symm_apply_apply _
  exact h1.trans (IsLocalization.lift_eq _ x)

theorem oUnrEquivOfDvd_toUnr {N D p : ℕ} [NeZero N] [NeZero D] [Fact p.Prime]
    {hpN : ¬ p ∣ N} (hpD : ¬ p ∣ D) (hND : N ∣ D) (hDN : D ∣ N * N)
    (S : LocalCompletionSetup N N p hpN) :
    (oUnrEquivOfDvd hpD hND hDN S).toRingHom.comp S.toUnr =
      (localCompletionSetupOfDvd hpD hND hDN S).toUnr.comp
        (cycAwayIsoOfDvd N D hND hDN).toRingHom := by
  let SD := localCompletionSetupOfDvd hpD hND hDN S
  refine IsLocalization.ringHom_ext (Submonoid.powers (N : 𝓞 (CyclotomicField N ℚ)))
    (RingHom.ext fun a ↦ SD.oUnrEquivIntegers.injective ?_)
  have hL : SD.oUnrEquivIntegers ((oUnrEquivOfDvd hpD hND hDN S) (S.toUnr
        (algebraMap _ (CycAway N N) a))) =
      algebraMap (𝓞 (CyclotomicField N ℚ)) (S.v.1.adicCompletionIntegers (CyclotomicField N ℚ)) a := by
    have h1 : SD.oUnrEquivIntegers ((oUnrEquivOfDvd hpD hND hDN S) (S.toUnr
          (algebraMap _ (CycAway N N) a))) =
        S.oUnrEquivIntegers (S.toUnr (algebraMap _ (CycAway N N) a)) :=
      SD.oUnrEquivIntegers.apply_symm_apply _
    rw [h1, oUnrEquivIntegers_toUnr S, cycAwayToIntegers_algebraMap S]
  have hR : SD.oUnrEquivIntegers (SD.toUnr (cycAwayIsoOfDvd N D hND hDN
        (algebraMap _ (CycAway N N) a))) =
      algebraMap (𝓞 (CyclotomicField N ℚ)) (SD.v.1.adicCompletionIntegers (CyclotomicField N ℚ)) a := by
    rw [cycAwayIsoOfDvd_algebraMap, oUnrEquivIntegers_toUnr SD, cycAwayToIntegers_algebraMap SD]
  exact hL.trans hR.symm

end LocalCompletionBridge

/-! ### 3. Base-Ring Equivalence Transport for `FormalCuspChartData` -/

section FormalCuspChartRingEquiv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Ring equivalence on `FormalRingQ0Lat` induced by a base-ring equivalence `e : O₁ ≃+* O₂`. -/
def formalRingQ0LatRingEquiv
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O₁ O₂ : Type*} [CommRing O₁] [CommRing O₂] (e : O₁ ≃+* O₂) :
    FormalRingQ0Lat L M_hi hL_hi U hU hUL O₁ ≃+*
      FormalRingQ0Lat L M_hi hL_hi U hU hUL O₂ where
  toFun := CuspCharts.formalRingQ0LatMap e.toRingHom
  invFun := CuspCharts.formalRingQ0LatMap e.symm.toRingHom
  left_inv f := Subtype.ext <| Subtype.ext <| FormalQSeries.ext <| funext fun ν ↦
    e.symm_apply_apply (f.1.1.coeff ν)
  right_inv f := Subtype.ext <| Subtype.ext <| FormalQSeries.ext <| funext fun ν ↦
    e.apply_symm_apply (f.1.1.coeff ν)
  map_mul' := (CuspCharts.formalRingQ0LatMap e.toRingHom).map_mul
  map_add' := (CuspCharts.formalRingQ0LatMap e.toRingHom).map_add

theorem formalRingQ0LatRingEquiv_constHom
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O₁ O₂ : Type*} [CommRing O₁] [CommRing O₂] (e : O₁ ≃+* O₂) (o : O₁) :
    formalRingQ0LatRingEquiv (L := L) (M_hi := M_hi) (hL_hi := hL_hi) (U := U) (hU := hU)
        (hUL := hUL) e (FormalRingQ0Lat.constHom O₁ o) =
      FormalRingQ0Lat.constHom O₂ (e o) := by
  apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
  change e (if ν = PosSupport.zero M_hi then o else 0) =
    if ν = PosSupport.zero M_hi then e o else 0
  split_ifs <;> simp

lemma isLocalHom_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    IsLocalHom e.toRingHom :=
  ⟨fun a ha ↦ by rw [← e.symm_apply_apply a]; exact ha.map e.symm.toRingHom⟩

theorem formalRingQ0LatAdicLiftHom_comp_ringEquiv
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {R O₁ O₂ : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing O₁] [IsLocalRing O₁] [IsAdicComplete (maximalIdeal O₁) O₁]
    [CommRing O₂] [IsLocalRing O₂] [IsAdicComplete (maximalIdeal O₂) O₂]
    (e : O₁ ≃+* O₂)
    (ψ : R →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O₁) [IsLocalHom ψ] :
    let eT := formalRingQ0LatRingEquiv (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
      (U := U) (hU := hU) (hUL := hUL) e
    haveI : IsLocalHom eT.toRingHom := isLocalHom_ringEquiv eT
    haveI : IsLocalHom (eT.toRingHom.comp ψ) := RingHom.isLocalHom_comp eT.toRingHom ψ
    formalRingQ0LatAdicLiftHom (eT.toRingHom.comp ψ) =
      eT.toRingHom.comp (formalRingQ0LatAdicLiftHom ψ) := by
  intro eT
  let _ : IsLocalRing (FormalRingQ0Lat L M_hi hL_hi U hU hUL O₁) := isLocalRing_formalRingQ0Lat
  let _ : IsLocalRing (FormalRingQ0Lat L M_hi hL_hi U hU hUL O₂) := isLocalRing_formalRingQ0Lat
  have _ : IsLocalHom eT.toRingHom := isLocalHom_ringEquiv eT
  have _ : IsLocalHom (eT.toRingHom.comp ψ) := RingHom.isLocalHom_comp eT.toRingHom ψ
  refine adicCompletion_hom_eq_of_of_eq _ _
    (fun m hm ↦ by
      rw [formalRingQ0LatAdicLiftHom_of]
      exact (mem_maximalIdeal _).mpr fun hu ↦
        (mem_maximalIdeal _).mp hm (isUnit_of_map_unit (eT.toRingHom.comp ψ) m hu))
    (fun m hm ↦ by
      rw [RingHom.comp_apply, formalRingQ0LatAdicLiftHom_of]
      exact (mem_maximalIdeal _).mpr fun hu ↦
        (mem_maximalIdeal _).mp hm (isUnit_of_map_unit (eT.toRingHom.comp ψ) m hu))
    fun r ↦ by
      rw [RingHom.comp_apply, formalRingQ0LatAdicLiftHom_of, formalRingQ0LatAdicLiftHom_of]
      rfl

/-- Transport a `FormalCuspChartData` across a ring equivalence `e : O₁ ≃+* O₂` between complete
DVRs on the SAME locally Noetherian scheme `Y` (`toBase₂ = toBase₁ ≫ Spec.map e.symm`),
preserving `W`, `c`, `stalk`, and `ringKrullDim`. -/
def chartMapBaseRing
    {O₁ O₂ : Type} [CommRing O₁] [IsDomain O₁] [IsDiscreteValuationRing O₁]
    [IsAdicComplete (maximalIdeal O₁) O₁]
    [CommRing O₂] [IsDomain O₂] [IsDiscreteValuationRing O₂]
    [IsAdicComplete (maximalIdeal O₂) O₂]
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] {toBase₁ : Y ⟶ Spec (.of O₁)}
    (D : FormalCuspChartData (F := F) O₁ toBase₁) (e : O₁ ≃+* O₂)
    {toBase₂ : Y ⟶ Spec (.of O₂)}
    (hto : toBase₂ = toBase₁ ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom)) :
    FormalCuspChartData (F := F) O₂ toBase₂ := by
  let eT := formalRingQ0LatRingEquiv (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
    (U := D.U) (hU := D.hU) (hUL := D.hUL) e
  let _ : IsLocalRing D.T := isLocalRing_formalRingQ0Lat
  let _ : IsLocalRing (FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL O₂) :=
    isLocalRing_formalRingQ0Lat
  have _ : IsLocalHom eT.toRingHom := isLocalHom_ringEquiv eT
  have _ : IsLocalHom (eT.toRingHom.comp D.ψ) := RingHom.isLocalHom_comp eT.toRingHom D.ψ
  have hbase_top (o₂ : O₂) :
      toBase₂.appTop ((Scheme.ΓSpecIso (.of O₂)).inv o₂) =
        toBase₁.appTop ((Scheme.ΓSpecIso (.of O₁)).inv (e.symm o₂)) := by
    rw [hto, Scheme.Hom.comp_appTop]
    change toBase₁.appTop ((Spec.map (CommRingCat.ofHom e.symm.toRingHom)).appTop
      ((Scheme.ΓSpecIso (.of O₂)).inv o₂)) = _
    have hnat := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom e.symm.toRingHom)).symm o₂
    exact congrArg toBase₁.appTop hnat
  have hbase_W (o₂ : O₂) : openBaseRingHom toBase₂ D.W o₂ = openBaseRingHom toBase₁ D.W (e.symm o₂) :=
    congrArg (Y.presheaf.map (homOfLE le_top).op) (hbase_top o₂)
  have hlift := formalRingQ0LatAdicLiftHom_comp_ringEquiv e D.ψ
  refine
    { L := D.L, M_hi := D.M_hi, hL := D.hL, U := D.U, hU := D.hU, hUL := D.hUL
      W := D.W, hW := D.hW
      φ := eT.toRingHom.comp D.φ
      hφ_inj := eT.injective.comp D.hφ_inj
      hφ_base := fun o₂ ↦ by
        rw [RingHom.comp_apply, hbase_W o₂, D.hφ_base]
        exact (formalRingQ0LatRingEquiv_constHom e (e.symm o₂)).trans
          (congrArg (FormalRingQ0Lat.constHom O₂) (e.apply_symm_apply o₂))
      c := D.c, hc_mem := D.hc_mem
      ψ := eT.toRingHom.comp D.ψ
      hψ_inj := eT.injective.comp D.hψ_inj
      hψ_germ := fun a ↦ by rw [RingHom.comp_apply, RingHom.comp_apply, D.hψ_germ]
      hϖ_compat := fun o₂ ↦ by
        rw [RingHom.comp_apply, hbase_top o₂, D.hϖ_compat]
        exact (formalRingQ0LatRingEquiv_constHom e (e.symm o₂)).trans
          (congrArg (FormalRingQ0Lat.constHom O₂) (e.apply_symm_apply o₂))
      hint := fun y ↦ by
        obtain ⟨q, hqm, hqe⟩ := D.hint (eT.symm y)
        refine ⟨q, hqm, ?_⟩
        rw [hlift]
        have hev := Polynomial.hom_eval₂ q (formalRingQ0LatAdicLiftHom D.ψ) eT.toRingHom (eT.symm y)
        change Polynomial.eval₂ (eT.toRingHom.comp (formalRingQ0LatAdicLiftHom D.ψ)) y q = 0
        rw [← eT.apply_symm_apply y]
        exact hev.symm.trans (by rw [hqe, map_zero])
      hinj := by rw [hlift]; exact eT.injective.comp D.hinj }

theorem ringKrullDim_chartMapBaseRing
    {O₁ O₂ : Type} [CommRing O₁] [IsDomain O₁] [IsDiscreteValuationRing O₁]
    [IsAdicComplete (maximalIdeal O₁) O₁]
    [CommRing O₂] [IsDomain O₂] [IsDiscreteValuationRing O₂]
    [IsAdicComplete (maximalIdeal O₂) O₂]
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] {toBase₁ : Y ⟶ Spec (.of O₁)}
    (D : FormalCuspChartData (F := F) O₁ toBase₁) (e : O₁ ≃+* O₂)
    {toBase₂ : Y ⟶ Spec (.of O₂)}
    (hto : toBase₂ = toBase₁ ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom))
    (hdim : ringKrullDim (Y.presheaf.stalk D.c) ≤ ringKrullDim D.T) :
    ringKrullDim (Y.presheaf.stalk (chartMapBaseRing D e hto).c) ≤
      ringKrullDim (chartMapBaseRing D e hto).T :=
  hdim.trans_eq (ringKrullDim_eq_of_ringEquiv (formalRingQ0LatRingEquiv e))

end FormalCuspChartRingEquiv

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
