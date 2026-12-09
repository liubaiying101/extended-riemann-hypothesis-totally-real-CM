module

public import Lib.HilbertModularForms.Geometry.Engine.InvariantOpenQuotient
public import Lib.HilbertModularForms.Geometry.Engine.RMKeyFormulaBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeThetaBaseO
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.RMKeyFormulaOver
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.SheafLinTransport
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.HodgeLineLocalBaseChange
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaBase
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `O_unr`-Integral Hodge–Theta Key Formula, Cover Pullback, and `ℒ_even` Comparison

Exports:
1. `exists_integral_hodge_theta_iso_unramified` (and `exists_integral_hodge_theta_iso_unramified_odd`):
   unconditional integral isomorphism `ω_{U_c}^{⊗ expM} ≅ L_0|_{U_c}^{⊗ (2 * expM)}` and
   `ω_{U_c}^{⊗ (2·2^g·expM)} ≅ L_Y|_{U_c}^{⊗ expM}` on `U_c / O_unr` for all primes `p`
   (including `p = 2`, with no special-fiber irreducibility needed).
2. `unramifiedHodge_thetaLine_genFiber` &
   `exists_integral_hodge_theta_iso_unramified_of_irred_specialFiber`: generic-fiber and integral
   power isomorphisms valid for all primes `p` (including `p = 2`).
3. `pullback_hodge_iso_of_unramified` & `pullback_quotient_ℒ_even_hodge_iso`: pullback to any
   finite normal cover `U_Y ⟶ U_c` and explicit comparison with `S7QuotientProjPowModel.toQuot.ℒ_even`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Limits
  MonoidalCategory NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

section IntegralHodgeTheta

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `(2 : Γ(unramifiedCurve U c, ⊤)) ≠ 0` for ALL primes `p` (including `p = 2`), because
`unramifiedCurve U c` has a point lying over the generic point of `Spec U.S.OUnr` (char 0). -/
lemma two_ne_zero_unramifiedCurve (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    (2 : Γ(unramifiedCurve U c, ⊤)) ≠ 0 := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  have : CharZero U.G.OGlob := U.G.charZero_OGlob
  let Y := rmMinCompactAug (U.G.X c) (U.G.C_aug c)
  let sY := rmMinCompactAugBase (U.G.X c) (U.G.C_aug c)
  let U₀ := augMinCompactOpen (U.G.X c) (U.G.C_aug c)
  have : AlgebraicGeometry.IsIntegral Y := isIntegral_rmMinCompactAug (U.G.X c) (U.G.C_aug c)
  have : IsDominant sY := isDominant_augMinCompactBase U.G.hιO (U.G.X c) (U.G.C_aug c)
  have hne_U₀ : Nonempty U₀ := nonempty_augMinCompactOpen (U.G.X c) (U.G.C_aug c)
  have hη_mem : genericPoint Y ∈ U₀ := Scheme.genericPoint_mem U₀
  have hdom_u : IsDominant (unramifiedBaseMap U) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
      (by simp [(RingHom.injective_iff_ker_eq_bot _).mp U.S.toUnr_injective])⟩
  have hgen_eq :
      (U₀.ι ≫ sY) ⟨genericPoint Y, hη_mem⟩ =
      (unramifiedBaseMap U) (genericPoint (Spec (.of U.S.OUnr))) := by
    change sY (genericPoint Y) = _
    exact (sY.genericPoint_eq_of_isDominant).trans
      (unramifiedBaseMap U).genericPoint_eq_of_isDominant.symm
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := U₀.ι ≫ sY) (g := unramifiedBaseMap U)
    (⟨genericPoint Y, hη_mem⟩ : U₀.toScheme) (genericPoint (Spec (.of U.S.OUnr))) hgen_eq
  let z' : unramifiedCurve U c := z
  have hz' : unramifiedToBase U c z' = genericPoint (Spec (.of U.S.OUnr)) := hz
  have h2_O : (2 : U.S.OUnr) ≠ 0 := fun h0 ↦ by
    have h2' : (2 : U.G.OGlob) = 0 := U.S.toUnr_injective (by simpa [map_ofNat] using h0)
    exact (by norm_num : (2 : U.G.OGlob) ≠ 0) h2'
  have hmem : z' ∈ (unramifiedCurve U c).basicOpen
      ((unramifiedToBase U c).appTop ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv (2 : U.S.OUnr))) := by
    rw [← Scheme.preimage_basicOpen_top, Scheme.Hom.mem_preimage,
      AlgebraicGeometry.basicOpen_eq_of_affine, hz', genericPoint_eq_bot_of_affine]
    exact fun h ↦ h2_O (Ideal.mem_bot.mp h)
  rw [map_ofNat, map_ofNat] at hmem
  intro h0; rw [h0, Scheme.basicOpen_zero] at hmem; exact hmem

/-- **Unconditional Integral Hodge–Theta Key Formula on `U_c / O_unr` for ALL primes `p`
(including `p = 2`)**: directly instantiates `rm_keyFormula_over_of_primeUnit_forall` on `U_c`
with NO special-fiber irreducibility assumption, producing BOTH
`ω_{U_c}^{⊗ expM} ≅ L_0|_{U_c}^{⊗ (2 * expM)}` and
`ω_{U_c}^{⊗ (2·2^g·expM)} ≅ L_Y|_{U_c}^{⊗ expM}` integrally over `O_unr`. -/
theorem exists_integral_hodge_theta_iso_unramified (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)] :
    ∃ expM : ℕ, 0 < expM ∧
      Nonempty ((TauCeti.tensorPow (unramifiedHodgeLine U c) expM).obj ≅
        (TauCeti.tensorPow (unramifiedHalfThetaLine U c) (2 * expM)).obj) ∧
      Nonempty ((TauCeti.tensorPow (unramifiedHodgeLine U c)
          (2 * 2 ^ Module.finrank ℚ F * expM)).obj ≅
        (TauCeti.tensorPow (unramifiedThetaLine U c) expM).obj) := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  have : IsLocallyNoetherian (unramifiedCurve U c) := isLocallyNoetherian_unramifiedCurve U c
  have : IsNormalScheme (unramifiedCurve U c) := isNormalScheme_unramifiedCurve U c
  have h2_ne : (2 : Γ(unramifiedCurve U c, ⊤)) ≠ 0 := two_ne_zero_unramifiedCurve U c
  have hunits : ∀ q : ℕ, Nat.Prime q → q ≠ p → IsUnit (q : Γ(unramifiedCurve U c, ⊤)) := by
    intro q hq hqp
    have hpq : ¬ p ∣ q := fun hdvd ↦
      hqp ((Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime p) hq).mp hdvd).symm
    exact isUnit_natCast_unramifiedCurve U c q hpq
  obtain ⟨expM, hexpM, hraw⟩ := rm_keyFormula_over_of_primeUnit_forall hg (U.G.isUnit_card_base c)
    (U.G.X c) (unramifiedToUab U c) p h2_ne hunits
  have hL0 : LineBundleClass.mk (unramifiedHalfThetaLine U c) =
      LineBundleClass.mk ((InvertibleSheaf.pullback
        (unramifiedToUab U c ≫ (U.G.X c).U_ab.ι ≫ ((U.G.C c).proj 0).left ≫
          Limits.prod.fst)).obj (projSpaceTwistingSheafOne _)) := by
    let φ := finiteToAbelianOfRmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)
    have h1 : LineBundleClass.mk (augMinCompactHalfThetaOpen (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)) =
        LineBundleClass.pullback (φ ≫ (U.G.X c).U_ab.ι ≫ ((U.G.C c).proj 0).left ≫
          Limits.prod.fst) (LineBundleClass.mk (projSpaceTwistingSheafOne _)) :=
      (LineBundleClass.pullback_mk _ _).symm
    change LineBundleClass.mk ((InvertibleSheaf.pullback (unramifiedToOpen U c)).obj _) = _
    rw [← LineBundleClass.pullback_mk, h1, LineBundleClass.pullback_comp, ← Category.assoc,
      LineBundleClass.pullback_mk]; rfl
  have hhalf : Nonempty ((TauCeti.tensorPow (unramifiedHodgeLine U c) expM).obj ≅
      (TauCeti.tensorPow (unramifiedHalfThetaLine U c) (2 * expM)).obj) := by
    apply LineBundleClass.mk_eq_mk_iff.mp
    rw [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow, hL0,
      ← LineBundleClass.mk_tensorPow, ← LineBundleClass.mk_tensorPow]
    exact LineBundleClass.mk_eq_mk_iff.mpr hraw
  have htheta : Nonempty ((TauCeti.tensorPow (unramifiedHodgeLine U c)
        (2 * 2 ^ Module.finrank ℚ F * expM)).obj ≅
      (TauCeti.tensorPow (unramifiedThetaLine U c) expM).obj) := by
    apply LineBundleClass.mk_eq_mk_iff.mp
    have h1 : LineBundleClass.mk (unramifiedHodgeLine U c) ^ expM =
        LineBundleClass.mk (unramifiedHalfThetaLine U c) ^ (2 * expM) := by
      rw [← LineBundleClass.mk_tensorPow, ← LineBundleClass.mk_tensorPow]
      exact LineBundleClass.mk_eq_mk_iff.mpr hhalf
    have h2' : LineBundleClass.mk (unramifiedHalfThetaLine U c) ^ (4 * 2 ^ Module.finrank ℚ F) =
        LineBundleClass.mk (unramifiedThetaLine U c) := by
      rw [← LineBundleClass.mk_tensorPow]
      exact LineBundleClass.mk_eq_mk_iff.mpr (unramifiedHalfThetaLine_pow_iso_thetaLine hg U c)
    rw [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow,
      show 2 * 2 ^ Module.finrank ℚ F * expM = expM * (2 * 2 ^ Module.finrank ℚ F) by ring,
      pow_mul, h1, ← pow_mul,
      show 2 * expM * (2 * 2 ^ Module.finrank ℚ F) = (4 * 2 ^ Module.finrank ℚ F) * expM by ring,
      pow_mul, h2']
  exact ⟨expM, hexpM, hhalf, htheta⟩

/-- **Unconditional Integral Hodge–Theta Key Formula on `U_c / O_unr` for ALL odd primes `p`
(`¬ p ∣ 2`)**: backward-compatible wrapper around `exists_integral_hodge_theta_iso_unramified`. -/
theorem exists_integral_hodge_theta_iso_unramified_odd (hg : 2 ≤ Module.finrank ℚ F)
    (_hp2 : ¬ p ∣ 2) (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)] :
    ∃ expM : ℕ, 0 < expM ∧
      Nonempty ((TauCeti.tensorPow (unramifiedHodgeLine U c) expM).obj ≅
        (TauCeti.tensorPow (unramifiedHalfThetaLine U c) (2 * expM)).obj) ∧
      Nonempty ((TauCeti.tensorPow (unramifiedHodgeLine U c)
          (2 * 2 ^ Module.finrank ℚ F * expM)).obj ≅
        (TauCeti.tensorPow (unramifiedThetaLine U c) expM).obj) :=
  exists_integral_hodge_theta_iso_unramified hg U c

/-- **Generic-Fiber Hodge–Theta Key Formula on `D(ϖ) ⊆ U_c` (ALL primes `p`, including `p = 2`):**
using the uniform exponent `K.commonExp` from `mkS7CommonKeyFormulaPkg`. -/
theorem unramifiedHodge_thetaLine_genFiber (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    {ϖ : U.S.OUnr} (hϖ_mem : ϖ ∈ maximalIdeal U.S.OUnr) (hϖ_ne : ϖ ≠ 0) :
    let K := mkS7CommonKeyFormulaPkg hg U.G
    let D := (unramifiedCurve U c).basicOpen
      ((unramifiedToBase U c).appTop ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv ϖ))
    Nonempty ((TauCeti.tensorPow (unramifiedHodgeLine U c) K.commonExp).obj.restrict D.ι ≅
      (TauCeti.tensorPow (unramifiedHalfThetaLine U c) (2 * K.commonExp)).obj.restrict D.ι) ∧
    Nonempty ((TauCeti.tensorPow (unramifiedHodgeLine U c)
        (2 * 2 ^ Module.finrank ℚ F * K.commonExp)).obj.restrict D.ι ≅
      (TauCeti.tensorPow (unramifiedThetaLine U c) K.commonExp).obj.restrict D.ι) := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let K := mkS7CommonKeyFormulaPkg hg U.G
  let D := (unramifiedCurve U c).basicOpen
    ((unramifiedToBase U c).appTop ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv ϖ))
  let q := unramifiedBasicOpenToGenFiber U c hϖ_mem hϖ_ne
  let pK : augMinCompactOpenGenFiber (U.G.X c) (U.G.C_aug c) ⟶
      (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).toScheme := pullback.fst _ _
  have hqp : q ≫ pK = D.ι ≫ unramifiedToOpen U c := pullback.lift_fst _ _ _
  obtain ⟨r, hr⟩ := K.expM_dvd_commonExp c
  have h1 : LineBundleClass.pullback D.ι (LineBundleClass.mk (unramifiedHodgeLine U c)) ^ K.commonExp =
      LineBundleClass.pullback D.ι (LineBundleClass.mk (unramifiedHalfThetaLine U c)) ^
        (2 * K.commonExp) := by
    have h0 := LineBundleClass.mk_eq_mk_iff.mpr (K.keyFormula c).hodge_key_genFiber
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow,
      LineBundleClass.pullback_pow, LineBundleClass.pullback_pow] at h0
    have hq := congrArg (LineBundleClass.pullback q) h0
    rw [LineBundleClass.pullback_pow, LineBundleClass.pullback_pow,
      LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, hqp,
      ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp,
      LineBundleClass.pullback_mk (unramifiedToOpen U c),
      LineBundleClass.mk_eq_mk_iff.mpr (unramifiedHodgeLine_iso_pullback U c),
      LineBundleClass.pullback_mk (unramifiedToOpen U c)] at hq
    rw [hr, pow_mul, hq, ← pow_mul,
      show 2 * (K.keyFormula c).expM * r = 2 * ((K.keyFormula c).expM * r) by ring]
    rfl
  have h2 : LineBundleClass.pullback D.ι (LineBundleClass.mk (unramifiedHodgeLine U c)) ^
        (2 * 2 ^ Module.finrank ℚ F * K.commonExp) =
      LineBundleClass.pullback D.ι (LineBundleClass.mk (unramifiedThetaLine U c)) ^ K.commonExp := by
    have hth : LineBundleClass.mk (unramifiedHalfThetaLine U c) ^ (4 * 2 ^ Module.finrank ℚ F) =
        LineBundleClass.mk (unramifiedThetaLine U c) := by
      rw [← LineBundleClass.mk_tensorPow]
      exact LineBundleClass.mk_eq_mk_iff.mpr (unramifiedHalfThetaLine_pow_iso_thetaLine hg U c)
    rw [show 2 * 2 ^ Module.finrank ℚ F * K.commonExp = K.commonExp * (2 * 2 ^ Module.finrank ℚ F) by ring,
      pow_mul, h1, ← pow_mul,
      show 2 * K.commonExp * (2 * 2 ^ Module.finrank ℚ F) = (4 * 2 ^ Module.finrank ℚ F) * K.commonExp by ring,
      pow_mul, ← LineBundleClass.pullback_pow, hth]
  have toRestrict {L₁ L₂ : InvertibleSheaf (unramifiedCurve U c)}
      (h : LineBundleClass.pullback D.ι (LineBundleClass.mk L₁) =
        LineBundleClass.pullback D.ι (LineBundleClass.mk L₂)) :
      Nonempty (L₁.obj.restrict D.ι ≅ L₂.obj.restrict D.ι) := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk] at h
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp h
    exact ⟨(Scheme.Modules.restrictFunctorIsoPullback D.ι).app L₁.obj ≪≫ e ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback D.ι).app L₂.obj).symm⟩
  refine ⟨toRestrict ?_, toRestrict ?_⟩
  · simpa [LineBundleClass.mk_tensorPow, LineBundleClass.pullback_pow] using h1
  · simpa [LineBundleClass.mk_tensorPow, LineBundleClass.pullback_pow] using h2

/-- **All-Primes (Including `p = 2`) Integral Hodge–Theta Key Formula on `U_c / O_unr`** given
irreducible special fiber (kills vertical divisors via `nonempty_iso_unit_tensorPow_of_genericFiber_iso`). -/
theorem exists_integral_hodge_theta_iso_unramified_of_irred_specialFiber
    (hg : 2 ≤ Module.finrank ℚ F) (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    [CompactSpace (unramifiedCurve U c)] {ϖ : U.S.OUnr}
    (hϖ_mem : ϖ ∈ maximalIdeal U.S.OUnr) (hϖ_ne : ϖ ≠ 0)
    (hη : unramifiedToBase U c (genericPoint (unramifiedCurve U c)) ≠ closedPoint U.S.OUnr)
    (hirr : IsIrreducible (unramifiedToBase U c ⁻¹' {closedPoint U.S.OUnr}))
    (ξ : CodimensionOnePoint (unramifiedCurve U c))
    (hξ : unramifiedToBase U c ξ = closedPoint U.S.OUnr) :
    ∃ expM : ℕ, 0 < expM ∧
      Nonempty ((TauCeti.tensorPow (unramifiedHodgeLine U c) expM).obj ≅
        (TauCeti.tensorPow (unramifiedHalfThetaLine U c) (2 * expM)).obj) ∧
      Nonempty ((TauCeti.tensorPow (unramifiedHodgeLine U c)
          (2 * 2 ^ Module.finrank ℚ F * expM)).obj ≅
        (TauCeti.tensorPow (unramifiedThetaLine U c) expM).obj) := by
  have : IsLocallyNoetherian (unramifiedCurve U c) := isLocallyNoetherian_unramifiedCurve U c
  have : IsNormalScheme (unramifiedCurve U c) := isNormalScheme_unramifiedCurve U c
  let K := mkS7CommonKeyFormulaPkg hg U.G
  let D := (unramifiedCurve U c).basicOpen
    ((unramifiedToBase U c).appTop ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv ϖ))
  obtain ⟨⟨eH⟩, _⟩ := unramifiedHodge_thetaLine_genFiber hg U c hϖ_mem hϖ_ne
  let N : InvertibleSheaf (unramifiedCurve U c) :=
    InvertibleSheaf.tensorProduct (TauCeti.tensorPow (unramifiedHodgeLine U c) K.commonExp)
      (InvertibleSheaf.dual (TauCeti.tensorPow (unramifiedHalfThetaLine U c) (2 * K.commonExp)))
  have hND : Nonempty (N.obj.restrict D.ι ≅ 𝟙_ D.toScheme.Modules) := by
    have h1 : LineBundleClass.mk ((InvertibleSheaf.pullback D.ι).obj N) = 1 := by
      have heD : Nonempty (((InvertibleSheaf.pullback D.ι).obj
            (TauCeti.tensorPow (unramifiedHodgeLine U c) K.commonExp)).obj ≅
          ((InvertibleSheaf.pullback D.ι).obj
            (TauCeti.tensorPow (unramifiedHalfThetaLine U c) (2 * K.commonExp))).obj) :=
        ⟨((Scheme.Modules.restrictFunctorIsoPullback D.ι).app _).symm ≪≫ eH ≪≫
          (Scheme.Modules.restrictFunctorIsoPullback D.ι).app _⟩
      rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk,
        LineBundleClass.pullback_mul, LineBundleClass.pullback_inv, LineBundleClass.pullback_mk,
        LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff.mpr heD, mul_inv_cancel]
    exact ⟨(Scheme.Modules.restrictFunctorIsoPullback D.ι).app N.obj ≪≫
      (LineBundleClass.mk_eq_one_iff.mp h1).some⟩
  obtain ⟨he_pos, ⟨eN⟩⟩ := nonempty_iso_unit_tensorPow_of_genericFiber_iso hϖ_mem hϖ_ne
    (unramifiedToBase U c) hη hirr ξ hξ N hND
  set e := ((unramifiedCurve U c).ord ((unramifiedCurve U c).germToFunctionField ⊤
    ((unramifiedToBase U c).appTop ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv ϖ))) ξ).toNat
  have hpow : LineBundleClass.mk (unramifiedHodgeLine U c) ^ (K.commonExp * e) =
      LineBundleClass.mk (unramifiedHalfThetaLine U c) ^ (2 * (K.commonExp * e)) := by
    have h1 : LineBundleClass.mk N ^ e = 1 := by
      rw [← LineBundleClass.mk_tensorPow]; exact LineBundleClass.mk_eq_one_iff.mpr ⟨eN⟩
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, mul_pow, inv_pow,
      LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow, ← pow_mul, ← pow_mul,
      mul_inv_eq_one] at h1
    simpa [mul_assoc] using h1
  refine ⟨K.commonExp * e, Nat.mul_pos K.commonExp_pos he_pos, ?_, ?_⟩
  · apply LineBundleClass.mk_eq_mk_iff.mp
    rw [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow]; exact hpow
  · apply LineBundleClass.mk_eq_mk_iff.mp
    have hth : LineBundleClass.mk (unramifiedHalfThetaLine U c) ^ (4 * 2 ^ Module.finrank ℚ F) =
        LineBundleClass.mk (unramifiedThetaLine U c) := by
      rw [← LineBundleClass.mk_tensorPow]
      exact LineBundleClass.mk_eq_mk_iff.mpr (unramifiedHalfThetaLine_pow_iso_thetaLine hg U c)
    rw [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow,
      show 2 * 2 ^ Module.finrank ℚ F * (K.commonExp * e) =
        (K.commonExp * e) * (2 * 2 ^ Module.finrank ℚ F) by ring,
      pow_mul, hpow, ← pow_mul,
      show 2 * (K.commonExp * e) * (2 * 2 ^ Module.finrank ℚ F) =
        (4 * 2 ^ Module.finrank ℚ F) * (K.commonExp * e) by ring,
      pow_mul, hth]

end IntegralHodgeTheta

section CoverPullback

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Pullback of any Hodge–theta power isomorphism on `U_c` along a cover morphism
`f_Y : U_Y ⟶ U_c`, identifying `f_Y^* ω_{U_c}` with `globalHodgeLine U_Y (A_c.baseChange f_Y) g`. -/
theorem pullback_hodge_iso_of_unramified (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) {U_Y : Scheme.{0}} (f_Y : U_Y ⟶ unramifiedCurve U c)
    {L : InvertibleSheaf (unramifiedCurve U c)} {a b : ℕ}
    (hiso : Nonempty ((TauCeti.tensorPow (unramifiedHodgeLine U c) a).obj ≅
      (TauCeti.tensorPow L b).obj)) :
    letI : SmoothOfRelativeDimension (Module.finrank ℚ F)
        ((unramifiedAbelian U c).baseChange f_Y).toOver.hom :=
      MorphismProperty.of_isPullback
        (IsPullback.of_hasPullback (unramifiedAbelian U c).toOver.hom f_Y)
        (unramifiedSmooth U c)
    Nonempty ((TauCeti.tensorPow (globalHodgeLine U_Y ((unramifiedAbelian U c).baseChange f_Y)
        (Module.finrank ℚ F)) a).obj ≅
      (TauCeti.tensorPow ((InvertibleSheaf.pullback f_Y).obj L) b).obj) := by
  let : SmoothOfRelativeDimension (Module.finrank ℚ F)
      ((unramifiedAbelian U c).baseChange f_Y).toOver.hom :=
    MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback (unramifiedAbelian U c).toOver.hom f_Y)
      (unramifiedSmooth U c)
  have hbc := globalHodgeLine_baseChange (unramifiedAbelian U c) (Module.finrank ℚ F) f_Y
  have h1 := congrArg (LineBundleClass.pullback f_Y) (LineBundleClass.mk_eq_mk_iff.mpr hiso)
  rw [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow, LineBundleClass.pullback_pow,
    LineBundleClass.pullback_pow, LineBundleClass.pullback_mk, LineBundleClass.pullback_mk] at h1
  dsimp only [unramifiedHodgeLine] at h1
  rw [LineBundleClass.mk_eq_mk_iff.mpr hbc] at h1
  exact LineBundleClass.mk_eq_mk_iff.mp (by simpa [LineBundleClass.mk_tensorPow] using h1)

attribute [local instance] funLeftMulAction

/-- **Comparison with `S7QuotientProjPowModel.toQuot.ℒ_even` on a `G`-invariant open `U' ⊆ L.Y'`:**
if `[ω]^a = [f_theta^* 𝒪(1)|_{U'}]^b` and `G` preserves `[ω]` (e.g. from a `SheafLinearization`),
then `π^* ℒ_even|_{U'}^{⊗ b} ≅ ω^{⊗ (|G| * 2 * M_key * vg.D * a)}`. -/
theorem pullback_quotient_ℒ_even_hodge_iso {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫}
    {M_key : ℕ} (Q : S7QuotientProjPowModel L M_key) (U' : L.Y'.Opens)
    (hU'_inv : U'.IsInvariant L.σY') (ω : InvertibleSheaf U'.toScheme)
    (hω_inv : ∀ g : L.G,
      LineBundleClass.pullback (restrictAction L.σY' hU'_inv g⁻¹).asIso.hom
        (LineBundleClass.mk ω) = LineBundleClass.mk ω)
    {a b : ℕ}
    (hkey : LineBundleClass.mk ω ^ a =
      LineBundleClass.pullback (U'.ι ≫ L.f_theta)
        (LineBundleClass.mk (mvProjTwistingOne L.E.O' L.σ)) ^ b) :
    Nonempty ((TauCeti.tensorPow ((InvertibleSheaf.pullback
          (U'.ι ≫ projection L.σY' Q.toQuot.hσ)).obj Q.toQuot.ℒ_even) b).obj ≅
      (TauCeti.tensorPow ω (Fintype.card L.G * (2 * M_key * Q.toQuot.vg.D) * a)).obj) := by
  apply LineBundleClass.mk_eq_mk_iff.mp
  rw [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow,
    ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_comp, Q.hπ_ℒ,
    LineBundleClass.pullback_pow, ← LineBundleClass.pullbackHom_apply U'.ι, map_prod]
  simp only [LineBundleClass.pullbackHom_apply]
  have hterm : ∀ g : L.G,
      LineBundleClass.pullback U'.ι
        (LineBundleClass.pullback ((L.σY' g⁻¹).asIso.hom ≫ L.f_theta)
          (LineBundleClass.mk (mvProjTwistingOne L.E.O' L.σ))) ^ b =
      LineBundleClass.mk ω ^ a := fun g ↦ by
    rw [LineBundleClass.pullback_comp, ← Category.assoc,
      ← restrictAction_hom_ι L.σY' hU'_inv g⁻¹, Category.assoc,
      ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_pow, ← hkey,
      LineBundleClass.pullback_pow, hω_inv g]
  rw [← pow_mul, mul_comm (2 * M_key * Q.toQuot.vg.D) b, pow_mul, ← Finset.prod_pow]
  simp only [hterm, Finset.prod_const, Finset.card_univ, ← pow_mul]
  congr 1; ring

end CoverPullback

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
