module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FormalRing.PrimeFiber
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Voronoi.LeadingTerm
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.NormScheme
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.DualBasisDet
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.TameChartGeom
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FormalRing.Codim
import Lib.HilbertModularForms.Geometry.Engine.AnalyticallyNormalOfGRing
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.AdicCompletion.Flat.Basic

/-!
# Going-Down and Special-Fiber Generic Point on `Y_tame_unr` (`TameGoingDown`)

Proves unconditionally (without `IsNoetherianRing D.T`):
1. `eq_bot_of_lt_span_constHom_of_dvr` and `coheight_specialFiberPointOfDVR_le_one`: over any DVR
   `O` with uniformizer `ϖ`, the prime `Ideal.span {constHom O ϖ}` in `FormalRingQ0Lat ... O` has
   coheight `≤ 1`.
2. `coheight_comap_formalCuspChart_le_one`: Going-Down along `Γ(Y, D.W) → stalk D.c →
   AdicCompletion → D.T` bounds the coheight of the image `η_ϖ` of `specialFiberPointOfDVR` by `1`.
3. `specialFiberImage_mem_U_tame_unr`: `η_ϖ ∈ U_tame_unr U c` by codimension-2 boundary bound.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp

section TameGoingDown

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- If `ϖ ≠ 0` divides every coefficient of `f ∈ FormalRingQ0Lat ... O` (with `O` a domain),
then `f ∈ Ideal.span {FormalRingQ0Lat.constHom O ϖ}`. -/
lemma mem_span_constHom_of_dvd_coeff {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O : Type} [CommRing O] [IsDomain O] {ϖ : O} (hϖ0 : ϖ ≠ 0)
    {f : FormalRingQ0Lat L M_hi hL U_grp hU hUL O}
    (hdvd : ∀ ν : PosSupport M_hi, ϖ ∣ f.1.1.coeff ν) :
    f ∈ Ideal.span {(FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi) (hL_hi := hL)
      (U := U_grp) (hU := hU) (hUL := hUL) O ϖ)} := by
  classical
  let g_s : FormalQSeries F M_hi O := ⟨fun ν ↦ (hdvd ν).choose⟩
  have hg_mul : ∀ ν, f.1.1.coeff ν = ϖ * g_s.coeff ν := fun ν ↦ (hdvd ν).choose_spec
  have hg_inv : g_s ∈ FormalRingQ0 M_hi U_grp hU O := fun u ↦ by
    ext ν
    apply mul_left_cancel₀ hϖ0
    have hu := congrArg (fun q : FormalQSeries F M_hi O ↦ q.coeff ν) (f.1.2 u)
    change f.1.1.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) ν) = f.1.1.coeff ν at hu
    change ϖ * g_s.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) ν) = ϖ * g_s.coeff ν
    rw [← hg_mul, ← hg_mul]; exact hu
  have hg_lat : ∀ ν : PosSupport M_hi, ν.1 ∉ L → g_s.coeff ν = 0 := fun ν hνL ↦ by
    apply mul_left_cancel₀ hϖ0
    rw [mul_zero, ← hg_mul ν]; exact f.2 ν hνL
  let g : FormalRingQ0Lat L M_hi hL U_grp hU hUL O := ⟨⟨g_s, hg_inv⟩, hg_lat⟩
  rw [Ideal.mem_span_singleton]
  refine ⟨g, Subtype.ext <| Subtype.ext <| FormalQSeries.ext <| funext fun ν ↦ ?_⟩
  have hcm : (FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi) (hL_hi := hL)
      (U := U_grp) (hU := hU) (hUL := hUL) O ϖ * g).1.1.coeff ν = ϖ * g_s.coeff ν := by
    change (FormalQSeries.constHom ϖ * g_s).coeff ν = ϖ * g_s.coeff ν
    rw [FormalQSeries.coeff_constHom_mul]
  exact (hg_mul ν).trans hcm.symm

/-- Over a DVR `O` with uniformizer `ϖ`, every prime ideal strictly contained in
`Ideal.span {FormalRingQ0Lat.constHom O ϖ}` is `⊥` (NO `IsNoetherianRing` needed). -/
lemma eq_bot_of_lt_span_constHom_of_dvr {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ)
    {P : Ideal (FormalRingQ0Lat L M_hi hL U_grp hU hUL O)} [P.IsPrime]
    (hP_lt : P < Ideal.span {(FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi) (hL_hi := hL)
      (U := U_grp) (hU := hU) (hUL := hUL) O ϖ)}) :
    P = ⊥ := by
  classical
  let T := FormalRingQ0Lat L M_hi hL U_grp hU hUL O
  let cϖ : T := FormalRingQ0Lat.constHom O ϖ
  have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
  rw [eq_bot_iff]
  intro f hfP
  by_contra hf0
  have hex_nz : ∃ ν : PosSupport M_hi, f.1.1.coeff ν ≠ 0 := by
    by_contra hall; push Not at hall
    exact hf0 (Subtype.ext <| Subtype.ext <| FormalQSeries.ext (funext hall))
  obtain ⟨ν₀, hν₀⟩ := hex_nz
  have hS_ne : ∃ k : ℕ, ∃ ν : PosSupport M_hi, f.1.1.coeff ν ≠ 0 ∧ ¬ ϖ ^ (k + 1) ∣ f.1.1.coeff ν := by
    obtain ⟨n, u, hnu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hν₀ hϖ
    refine ⟨n, ν₀, hν₀, fun ⟨c, hc⟩ ↦ ?_⟩
    have hu_eq : (u : O) = ϖ * c := mul_left_cancel₀ (pow_ne_zero n hϖ0) <| by
      calc ϖ ^ n * (u : O) = (u : O) * ϖ ^ n := mul_comm _ _
        _ = f.1.1.coeff ν₀ := hnu.symm
        _ = ϖ ^ (n + 1) * c := hc
        _ = ϖ ^ n * (ϖ * c) := by ring
    exact hϖ.not_isUnit (IsUnit.of_mul_eq_one (c * (u⁻¹ : Oˣ)) (by
      rw [← mul_assoc, ← hu_eq]; exact u.mul_inv))
  let k := Nat.find hS_ne
  obtain ⟨ν₁, _, hν₁_ndvd⟩ := Nat.find_spec hS_ne
  have hdvd_k : ∀ ν : PosSupport M_hi, ϖ ^ k ∣ f.1.1.coeff ν := fun ν ↦ by
    by_cases h0 : f.1.1.coeff ν = 0
    · rw [h0]; exact dvd_zero _
    · by_contra hndvd
      cases hk : k with
      | zero => rw [hk, pow_zero] at hndvd; exact hndvd (one_dvd _)
      | succ m =>
        rw [hk] at hndvd
        exact Nat.find_min hS_ne (show m < k by omega) ⟨ν, h0, hndvd⟩
  let g_s : FormalQSeries F M_hi O := ⟨fun ν ↦ (hdvd_k ν).choose⟩
  have hg_mul : ∀ ν, f.1.1.coeff ν = ϖ ^ k * g_s.coeff ν := fun ν ↦ (hdvd_k ν).choose_spec
  have hϖk0 : ϖ ^ k ≠ 0 := pow_ne_zero k hϖ0
  have hg_inv : g_s ∈ FormalRingQ0 M_hi U_grp hU O := fun u ↦ by
    ext ν; apply mul_left_cancel₀ hϖk0
    have hu := congrArg (fun q : FormalQSeries F M_hi O ↦ q.coeff ν) (f.1.2 u)
    change f.1.1.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) ν) = f.1.1.coeff ν at hu
    change ϖ ^ k * g_s.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) ν) = ϖ ^ k * g_s.coeff ν
    rw [← hg_mul, ← hg_mul]; exact hu
  have hg_lat : ∀ ν : PosSupport M_hi, ν.1 ∉ L → g_s.coeff ν = 0 := fun ν hνL ↦ by
    apply mul_left_cancel₀ hϖk0; rw [mul_zero, ← hg_mul ν]; exact f.2 ν hνL
  let g : T := ⟨⟨g_s, hg_inv⟩, hg_lat⟩
  have hf_eq : f = cϖ ^ k * g := Subtype.ext <| Subtype.ext <| FormalQSeries.ext <| funext fun ν ↦ by
    have hpow : (cϖ ^ k).1.1 = FormalQSeries.constHom (ϖ ^ k) := by
      change (FormalQSeries.constHom (M := M_hi) ϖ) ^ k = _; exact (map_pow _ ϖ k).symm
    have hmul : (cϖ ^ k * g).1.1.coeff ν = ϖ ^ k * g_s.coeff ν := by
      change ((cϖ ^ k).1.1 * g_s).coeff ν = _; rw [hpow, FormalQSeries.coeff_constHom_mul]
    exact (hg_mul ν).trans hmul.symm
  rw [hf_eq] at hfP
  rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hfP with hcϖ_k | hgP
  · have hcϖP : cϖ ∈ P := Ideal.IsPrime.mem_of_pow_mem ‹P.IsPrime› k hcϖ_k
    exact hP_lt.not_ge (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hcϖP))
  · obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp (hP_lt.le hgP)
    refine hν₁_ndvd ⟨h.1.1.coeff ν₁, ?_⟩
    have hg1 : g_s.coeff ν₁ = ϖ * h.1.1.coeff ν₁ := by
      have := congrArg (fun t : T ↦ t.1.1.coeff ν₁) hh
      change g_s.coeff ν₁ = (FormalQSeries.constHom ϖ * h.1.1).coeff ν₁ at this
      rwa [FormalQSeries.coeff_constHom_mul] at this
    rw [hg_mul ν₁, hg1]; ring

/-- Over any DVR `O` with uniformizer `ϖ`, `specialFiberPointOfDVR` has coheight `≤ 1`
(NO `IsNoetherianRing` needed). -/
lemma coheight_specialFiberPointOfDVR_le_one {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (ϖ : O) (hϖ : Irreducible ϖ) :
    Order.coheight (specialFiberPointOfDVR L M_hi hL U_grp hU hUL O ϖ hϖ) ≤ 1 := by
  let T := FormalRingQ0Lat L M_hi hL U_grp hU hUL O
  let q : PrimeSpectrum T := specialFiberPointOfDVR L M_hi hL U_grp hU hUL O ϖ hϖ
  rw [coheight_eq_height]
  refine (PrimeSpectrum.height_eq_orderHeight q).le.trans (Order.height_le_iff.mpr fun s hs ↦ ?_)
  by_contra hgt
  have hlen : 1 < s.length := by
    by_contra hle; push Not at hle; exact hgt (by exact_mod_cast hle)
  have h01 : (s ⟨0, by omega⟩).asIdeal < (s ⟨1, by omega⟩).asIdeal :=
    s.strictMono (show (⟨0, by omega⟩ : Fin (s.length + 1)) < ⟨1, by omega⟩ from Nat.zero_lt_one)
  have h1l : s ⟨1, by omega⟩ < s.last :=
    s.strictMono (show (⟨1, by omega⟩ : Fin (s.length + 1)) < Fin.last s.length from hlen)
  have h1q : (s ⟨1, by omega⟩).asIdeal < Ideal.span {FormalRingQ0Lat.constHom O ϖ} := by
    have hlt : (s ⟨1, by omega⟩).asIdeal < q.asIdeal := h1l.trans_le hs
    simpa [q] using hlt
  have h1bot : (s ⟨1, by omega⟩).asIdeal = ⊥ := eq_bot_of_lt_span_constHom_of_dvr hϖ h1q
  exact not_lt_bot (h1bot ▸ h01)

private lemma generalizingMap_comap_of_isIntegral_domain {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) [IsDomain S] [IsIntegrallyClosed R] (hf_inj : Function.Injective f)
    (hf_int : f.IsIntegral) : GeneralizingMap (PrimeSpectrum.comap f) := by
  let _ : Algebra R S := f.toAlgebra
  have _ : Algebra.IsIntegral R S := ⟨hf_int⟩
  have _ : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hf_inj
  have _ : Algebra.HasGoingDown R S := inferInstance
  exact Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mp inferInstance

/-- Going-Down coheight bound for `FormalCuspChartData`: the image of `specialFiberPointOfDVR` in
`Y` has coheight `≤ 1` whenever `Y` is locally Noetherian, normal, and `stalk D.c` is a G-ring. -/
theorem coheight_comap_formalCuspChart_le_one {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (ϖ : O) (hϖ : Irreducible ϖ) {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y]
    {toBase : Y ⟶ Spec (.of O)} (D : FormalCuspChartData (F := F) O toBase)
    [IsGRing (Y.presheaf.stalk D.c)] :
    let q_sp : Spec (.of D.T) := specialFiberPointOfDVR D.L D.M_hi D.hL D.U D.hU D.hUL O ϖ hϖ
    Order.coheight (D.hW.fromSpec (Spec.map (CommRingCat.ofHom D.φ) q_sp)) ≤ 1 := by
  let q_sp : Spec (.of D.T) := specialFiberPointOfDVR D.L D.M_hi D.hL D.U D.hU D.hUL O ϖ hϖ
  let R_c := Y.presheaf.stalk D.c
  let A_hat := AdicCompletion (maximalIdeal R_c) R_c
  let g₁ : Γ(Y, D.W) →+* R_c := (Y.presheaf.germ D.W D.c D.hc_mem).hom
  let g₂ : R_c →+* A_hat := algebraMap R_c A_hat
  let g₃ : A_hat →+* D.T := formalRingQ0LatAdicLiftHom D.ψ
  have hcomp : D.φ = g₃.comp (g₂.comp g₁) := RingHom.ext fun a ↦ by
    change D.φ a = formalRingQ0LatAdicLiftHom D.ψ (AdicCompletion.of _ R_c (Y.presheaf.germ D.W D.c D.hc_mem a))
    rw [formalRingQ0LatAdicLiftHom_of, D.hψ_germ]
  have hgen₁ : GeneralizingMap (PrimeSpectrum.comap g₁) := by
    let _ : Algebra Γ(Y, D.W) R_c := g₁.toAlgebra
    have _ : IsLocalization (D.hW.primeIdealOf ⟨D.c, D.hc_mem⟩).asIdeal.primeCompl R_c :=
      D.hW.isLocalization_stalk ⟨D.c, D.hc_mem⟩
    have _ : Module.Flat Γ(Y, D.W) R_c :=
      IsLocalization.flat R_c (D.hW.primeIdealOf ⟨D.c, D.hc_mem⟩).asIdeal.primeCompl
    have _ : Algebra.HasGoingDown Γ(Y, D.W) R_c := Algebra.HasGoingDown.of_flat
    exact Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mp inferInstance
  have hgen₂ : GeneralizingMap (PrimeSpectrum.comap g₂) := by
    have _ : IsNoetherianRing R_c := inferInstance
    have _ : Module.Flat R_c A_hat := AdicCompletion.flat_of_isNoetherian (maximalIdeal R_c)
    have _ : Algebra.HasGoingDown R_c A_hat := Algebra.HasGoingDown.of_flat
    exact Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mp inferInstance
  have hgen₃ : GeneralizingMap (PrimeSpectrum.comap g₃) := by
    have _ : IsNoetherianRing R_c := inferInstance
    have _ : IsDomain R_c := IsNormalScheme.isDomain_stalk D.c
    have _ : IsIntegrallyClosed R_c := IsNormalScheme.isIntegrallyClosed_stalk D.c
    have hdom_ic := isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing (R := R_c)
    have _ : IsIntegrallyClosed A_hat := hdom_ic.2
    have _ : IsDomain D.T := isDomain_formalRingQ0Lat
    exact generalizingMap_comap_of_isIntegral_domain g₃ D.hinj D.hint
  have hgen : GeneralizingMap (Spec.map (CommRingCat.ofHom D.φ)) := by
    change GeneralizingMap (PrimeSpectrum.comap D.φ)
    intro x z hz
    have hfun : ∀ q : PrimeSpectrum D.T, PrimeSpectrum.comap D.φ q =
        PrimeSpectrum.comap g₁ (PrimeSpectrum.comap g₂ (PrimeSpectrum.comap g₃ q)) := fun q ↦ by
      rw [hcomp]; rfl
    rw [hfun x] at hz
    obtain ⟨y, hy, hyz⟩ := hgen₁ hz
    obtain ⟨w, hw, hwy⟩ := hgen₂ hy
    obtain ⟨u, hu, huw⟩ := hgen₃ hw
    exact ⟨u, hu, by rw [hfun u, huw, hwy, hyz]⟩
  have hco_spec : Order.coheight (Spec.map (CommRingCat.ofHom D.φ) q_sp) ≤ 1 :=
    (hgen.coheight_apply_le_coheight (Spec.map (CommRingCat.ofHom D.φ)).continuous q_sp).trans
      (coheight_specialFiberPointOfDVR_le_one ϖ hϖ)
  change Order.coheight (D.hW.fromSpec (Spec.map (CommRingCat.ofHom D.φ) q_sp)) ≤ 1
  rwa [coheight_eq_of_isOpenImmersion D.hW.fromSpec]

variable {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- The image `η_ϖ` of `specialFiberPointOfDVR` under `canonYTameUnrChart U hg c` lies in
`U_tame_unr U c` (codimension-2 complement). -/
theorem specialFiberImage_mem_U_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    let D_Z := canonYTameUnrChart U hg c
    let q_sp : Spec (.of D_Z.T) :=
      specialFiberPointOfDVR D_Z.L D_Z.M_hi D_Z.hL D_Z.U D_Z.hU D_Z.hUL U.S.OUnr
        (stdUniformizer U) (stdUniformizer_irreducible U)
    D_Z.hW.fromSpec (Spec.map (CommRingCat.ofHom D_Z.φ) q_sp) ∈ U_tame_unr U c := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : Algebra ℤ_[p] U.S.OUnr := U.S.algebraPadicInt
  have _ : Module.Finite ℤ_[p] U.S.OUnr := U.S.moduleFinite_padicInt
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ : IsDedekindDomain U.G.OGlob := U.G.isDedekindDomain_OGlob
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let _ : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  have _ : IsProper (sY_tame_unr U c) := isProper_sY_tame_unr U c
  have _ : IsLocallyNoetherian (Y_tame_unr U c) := LocallyOfFiniteType.isLocallyNoetherian (sY_tame_unr U c)
  have _ : IsNormalScheme (Y_tame_unr U c) := isNormalScheme_Y_tame_unr U c
  let D_Z := canonYTameUnrChart U hg c
  have _ : IsGRing ((Y_tame_unr U c).presheaf.stalk D_Z.c) :=
    isGRing_stalk_baseChange_padic U.S.toUnr p (U.G.X c) (U.G.C_aug c) (U.G.hA3 c) D_Z.c
  have hle1 := coheight_comap_formalCuspChart_le_one (stdUniformizer U)
    (stdUniformizer_irreducible U) D_Z
  by_contra hnot
  have hge2 := two_le_coheight_baseChange_rmMinCompactAug_boundary U.S.toUnr U.G.hιO hg
    (U.G.X c) (U.G.C_aug c) (U.G.hA3 c) U.S.flat_toUnr _ hnot
  have h21 : (2 : ℕ∞) ≤ 1 := hge2.trans hle1
  norm_num at h21

end TameGoingDown

end Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
