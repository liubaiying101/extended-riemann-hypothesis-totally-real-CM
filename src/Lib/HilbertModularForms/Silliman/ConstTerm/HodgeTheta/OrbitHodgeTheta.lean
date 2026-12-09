module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeTheta.FactorPullback
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeTheta.QuotientPower
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.AuxSetup
import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeThetaIsoO
import Lib.HilbertModularForms.Silliman.ConstTerm.FullCover.FullCoverHodge
import Mathlib.Tactic.Choose
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Integral Hodge–Theta Comparison `eℒ` and Equivariance `heℒ` on `levelCoverTrue`

Assembles the direct weight-`2m` `G`-equivariant comparison
- `eℒ : (InvertibleSheaf.pullback (hodgeOpenProj H)).obj Q.ℒ_even ≅ TauCeti.tensorPow H.ω (2 * H.m)`
- `heℒ : LinearizationEquiv (pureDeckLinearization ... Q.ℒ_even.obj) (H.linω.tensorPow (2 * H.m)) eℒ.hom.hom`

for `levelCoverTrue U 𝔫` (matching `Design2AnalyticFrameContract.eℒ` and `.heℒ`):
1. `IntegralHodgeThetaKeyProp U c`: per-factor integral key-formula predicate on
   `unramifiedCurve U c` (valid for all primes `p`, including `p = 2`), proven in:
   - `integralHodgeThetaKeyProp_of_halfTheta` (from `ω^{⊗ expM} ≅ L_0^{⊗ (2 * expM)}`),
   - `integralHodgeThetaKeyProp_odd` (unconditional for all odd primes `p`),
   - `integralHodgeThetaKeyProp_of_irred_specialFiber` (all `p` given special-fiber irreducibility).
2. `exists_hodge_fTheta_true_of_keyProp`: uniform-weight Hodge–`f_theta` key formula on
   `levelCoverTrueAbelianOpen U 𝔫` for all `p` given `∀ c, IntegralHodgeThetaKeyProp U c` and
   `H_lin : TrueCoverHodgeLinInput U.G 𝔫`.
3. `TrueCoverHodgeThetaPackage` & `mkTrueCoverHodgeThetaPackage_of_keyProp`: all-`p` assembly of
   `(M_key, Q, m, eℒ, heℒ)` via `pullback_quotient_ℒ_even_hodge_iso_direct` + `equivHodgeQuotientIsoOfPower`.
4. `exists_hodge_fTheta_true_odd`, `mkTrueCoverHodgeThetaPackage_odd`, and
   `mkTrueCoverHodgeThetaPackage_trueSetup_odd`: unconditional odd-`p` specializations.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Limits
  MonoidalCategory NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.FullCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

attribute [local instance] funLeftMulAction

section KeyFormulaPredicate

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- **Per-factor integral Hodge–Theta key formula predicate on `unramifiedCurve U c` (ALL `p`,
including `p = 2`):** states that `ω_{U_c}^{⊗ (2·2^g·expM)} ≅ L_Y|_{U_c}^{⊗ expM}` integrally
over the entire abelian open `unramifiedCurve U c` for some `expM > 0`. -/
def IntegralHodgeThetaKeyProp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : Prop :=
  ∃ expM : ℕ, 0 < expM ∧
    Nonempty ((TauCeti.tensorPow (unramifiedHodgeLine U c)
        (2 * 2 ^ Module.finrank ℚ F * expM)).obj ≅
      (TauCeti.tensorPow (unramifiedThetaLine U c) expM).obj)

/-- Discharges `IntegralHodgeThetaKeyProp U c` (for ALL `p`, including `p = 2`) from the
half-theta integral key formula `ω_{U_c}^{⊗ expM} ≅ L_0|_{U_c}^{⊗ (2 * expM)}` (Path A output)
via the unconditional all-`p` isomorphism `L_0^{⊗ (4·2^g)} ≅ L_Y`. -/
theorem integralHodgeThetaKeyProp_of_halfTheta (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (hhalf : ∃ expM : ℕ, 0 < expM ∧
      Nonempty ((TauCeti.tensorPow (unramifiedHodgeLine U c) expM).obj ≅
        (TauCeti.tensorPow (unramifiedHalfThetaLine U c) (2 * expM)).obj)) :
    IntegralHodgeThetaKeyProp U c := by
  obtain ⟨expM, hexpM, he⟩ := hhalf
  refine ⟨expM, hexpM, LineBundleClass.mk_eq_mk_iff.mp ?_⟩
  have h1 : LineBundleClass.mk (unramifiedHodgeLine U c) ^ expM =
      LineBundleClass.mk (unramifiedHalfThetaLine U c) ^ (2 * expM) := by
    rw [← LineBundleClass.mk_tensorPow, ← LineBundleClass.mk_tensorPow]
    exact LineBundleClass.mk_eq_mk_iff.mpr he
  have h2 : LineBundleClass.mk (unramifiedHalfThetaLine U c) ^ (4 * 2 ^ Module.finrank ℚ F) =
      LineBundleClass.mk (unramifiedThetaLine U c) := by
    rw [← LineBundleClass.mk_tensorPow]
    exact LineBundleClass.mk_eq_mk_iff.mpr (unramifiedHalfThetaLine_pow_iso_thetaLine hg U c)
  rw [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow,
    show 2 * 2 ^ Module.finrank ℚ F * expM = expM * (2 * 2 ^ Module.finrank ℚ F) by ring,
    pow_mul, h1, ← pow_mul,
    show 2 * expM * (2 * 2 ^ Module.finrank ℚ F) = (4 * 2 ^ Module.finrank ℚ F) * expM by ring,
    pow_mul, h2]

/-- **Unconditional odd-`p` discharge of `IntegralHodgeThetaKeyProp U c`** via
`exists_integral_hodge_theta_iso_unramified_odd`. -/
theorem integralHodgeThetaKeyProp_odd (hg : 2 ≤ Module.finrank ℚ F) (hp2 : ¬ p ∣ 2)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)] :
    IntegralHodgeThetaKeyProp U c :=
  let ⟨expM, hexpM, _, hth⟩ := exists_integral_hodge_theta_iso_unramified_odd hg hp2 U c
  ⟨expM, hexpM, hth⟩

/-- **All-`p` (including `p = 2`) discharge of `IntegralHodgeThetaKeyProp U c`** from
special-fiber irreducibility via `exists_integral_hodge_theta_iso_unramified_of_irred_specialFiber`. -/
theorem integralHodgeThetaKeyProp_of_irred_specialFiber (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)] [CompactSpace (unramifiedCurve U c)]
    {ϖ : U.S.OUnr} (hϖ_mem : ϖ ∈ maximalIdeal U.S.OUnr) (hϖ_ne : ϖ ≠ 0)
    (hη : unramifiedToBase U c (genericPoint (unramifiedCurve U c)) ≠ closedPoint U.S.OUnr)
    (hirr : IsIrreducible (unramifiedToBase U c ⁻¹' {closedPoint U.S.OUnr}))
    (ξ : CodimensionOnePoint (unramifiedCurve U c))
    (hξ : unramifiedToBase U c ξ = closedPoint U.S.OUnr) :
    IntegralHodgeThetaKeyProp U c :=
  let ⟨expM, hexpM, _, hth⟩ :=
    exists_integral_hodge_theta_iso_unramified_of_irred_specialFiber hg U c hϖ_mem hϖ_ne hη hirr
      ξ hξ
  ⟨expM, hexpM, hth⟩

end KeyFormulaPredicate

section TrueCoverKeyFormula

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Uniform modular weight of `(levelCoverTrue U 𝔫).f_theta^* 𝒪(1)` across all components `(o, q)`:
`W_true := 2 * 2^g * (orbitWeightProd M 𝔫 * |OrbitQ 𝔫|)`. -/
def trueCoverThetaWeight (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) : ℕ :=
  2 * 2 ^ Module.finrank ℚ F * (orbitWeightProd M 𝔫 * Nat.card (OrbitQ 𝔫))

theorem trueCoverThetaWeight_pos (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    0 < trueCoverThetaWeight M 𝔫 := by
  dsimp only [trueCoverThetaWeight]
  exact Nat.mul_pos (Nat.mul_pos two_pos (pow_pos two_pos _))
    (Nat.mul_pos (orbitWeightProd_pos M 𝔫) Nat.card_pos)

/-- **All-`p` Integral Hodge–`f_theta` Key Formula on `levelCoverTrueAbelianOpen U 𝔫`:**
given `H_lin : TrueCoverHodgeLinInput U.G 𝔫` and `hkey : ∀ c, IntegralHodgeThetaKeyProp U c`,
produces a SINGLE uniform exponent `E > 0` with
`[ω_unr] ^ (trueCoverThetaWeight U.G 𝔫 * E) = [(U'.ι ≫ f_theta)^* 𝒪(1)] ^ E`. -/
theorem exists_hodge_fTheta_true_of_keyProp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (H_lin : TrueCoverHodgeLinInput U.G 𝔫)
    (hkey : ∀ c : NarrowClassGroup F, IntegralHodgeThetaKeyProp U c) :
    ∃ E : ℕ, 0 < E ∧
      LineBundleClass.mk
          ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob) ^
          (trueCoverThetaWeight U.G 𝔫 * E) =
        LineBundleClass.pullback
          ((levelCoverTrueAbelianOpen U 𝔫).ι ≫ (levelCoverTrue U 𝔫).f_theta)
          (LineBundleClass.mk (mvProjTwistingOne (levelCoverTrue U 𝔫).E.O'
            (levelCoverTrue U 𝔫).σ)) ^ E := by
  let : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  choose expM hexpM hth using hkey
  let E : ℕ := ∏ c : NarrowClassGroup F, expM c
  have hE_pos : 0 < E := Finset.prod_pos fun c _ ↦ hexpM c
  let ω_unr := (InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob
  refine ⟨E, hE_pos, ?_⟩
  rw [← LineBundleClass.mk_tensorPow, LineBundleClass.pullback_mk, ← LineBundleClass.mk_tensorPow]
  refine lineBundleClass_eq_of_disjointOpenCover (levelCoverTrueSubOpen U 𝔫)
    (pairwise_disjoint_levelCoverTrueSubOpen U 𝔫) (iSup_levelCoverTrueSubOpen U 𝔫) _ _ ?_
  rintro ⟨o, q⟩
  let : Fintype (OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) := Fintype.ofFinite _
  rw [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow,
    LineBundleClass.pullback_pow, LineBundleClass.pullback_pow,
    ← LineBundleClass.pullback_mk ((levelCoverTrueAbelianOpen U 𝔫).ι ≫ (levelCoverTrue U 𝔫).f_theta),
    LineBundleClass.pullback_comp, pullback_levelCoverTrueSubOpen_f_theta U 𝔫 H_lin o q,
    ← pow_mul, mul_comm (orbitSegreMult U.G 𝔫 o) E, ← Finset.prod_pow]
  have hfac (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
      LineBundleClass.pullback (trueSubOpenToUnramified U 𝔫 H_lin o q j)
          (LineBundleClass.mk (unramifiedThetaLine U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))) ^ E =
        LineBundleClass.pullback (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι
          (LineBundleClass.mk ω_unr) ^ (2 * 2 ^ Module.finrank ℚ F * E) := by
    let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
    obtain ⟨r, hr⟩ : expM c_j ∣ E := Finset.dvd_prod_of_mem expM (Finset.mem_univ c_j)
    have hbase : LineBundleClass.mk (unramifiedHodgeLine U c_j) ^
          (2 * 2 ^ Module.finrank ℚ F * expM c_j) =
        LineBundleClass.mk (unramifiedThetaLine U c_j) ^ expM c_j := by
      rw [← LineBundleClass.mk_tensorPow, ← LineBundleClass.mk_tensorPow]
      exact LineBundleClass.mk_eq_mk_iff.mpr (hth c_j)
    have hE_eq : LineBundleClass.mk (unramifiedThetaLine U c_j) ^ E =
        LineBundleClass.mk (unramifiedHodgeLine U c_j) ^ (2 * 2 ^ Module.finrank ℚ F * E) := by
      rw [hr, pow_mul, ← hbase, ← pow_mul, mul_assoc]
    rw [← LineBundleClass.pullback_pow, hE_eq, LineBundleClass.pullback_pow,
      pullback_trueSubOpenToUnramified_hodgeLine U 𝔫 H_lin o q j]
  have h1 (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
      LineBundleClass.pullback (trueSubOpenToUnramified U 𝔫 H_lin o q j)
          (LineBundleClass.mk (unramifiedThetaLine U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))) ^
          (E * orbitSegreMult U.G 𝔫 o) =
        LineBundleClass.pullback (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι
          (LineBundleClass.mk ω_unr) ^
          (2 * 2 ^ Module.finrank ℚ F * E * orbitSegreMult U.G 𝔫 o) := by
    rw [pow_mul, hfac j, ← pow_mul]
  rw [Finset.prod_congr rfl fun j _ ↦ h1 j, Finset.prod_const, Finset.card_univ, ← pow_mul]
  congr 1
  rw [← Nat.card_eq_fintype_card, Nat.card_prod]
  dsimp only [trueCoverThetaWeight]
  rw [show 2 * 2 ^ Module.finrank ℚ F * E * orbitSegreMult U.G 𝔫 o *
        (Nat.card (OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o)) * Nat.card (OrbitQ 𝔫)) =
      2 * 2 ^ Module.finrank ℚ F *
        (orbitSegreMult U.G 𝔫 o * Nat.card (OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o))) *
        Nat.card (OrbitQ 𝔫) * E by ring,
    orbitSegreMult_mul_card U.G 𝔫 o]
  ring

/-- **Unconditional odd-`p` Hodge–`f_theta` Key Formula on `levelCoverTrueAbelianOpen U 𝔫`.** -/
theorem exists_hodge_fTheta_true_odd (hg : 2 ≤ Module.finrank ℚ F) (hp2 : ¬ p ∣ 2)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    [∀ c : NarrowClassGroup F, AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) :
    ∃ E : ℕ, 0 < E ∧
      LineBundleClass.mk
          ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob) ^
          (trueCoverThetaWeight U.G 𝔫 * E) =
        LineBundleClass.pullback
          ((levelCoverTrueAbelianOpen U 𝔫).ι ≫ (levelCoverTrue U 𝔫).f_theta)
          (LineBundleClass.mk (mvProjTwistingOne (levelCoverTrue U 𝔫).E.O'
            (levelCoverTrue U 𝔫).σ)) ^ E :=
  exists_hodge_fTheta_true_of_keyProp U 𝔫 H_lin
    (fun c ↦ integralHodgeThetaKeyProp_odd hg hp2 U c)

end TrueCoverKeyFormula

section EquivariantAssembly

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Complete quotient-model + direct weight-`2m` equivariant Hodge–Theta comparison package
`(M_key, Q, m, eℒ, heℒ)` on `levelCoverTrue U 𝔫`, matching `Design2AnalyticFrameContract.eℒ` and
`.heℒ` definitionally for `H := mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob m hm`. -/
structure TrueCoverHodgeThetaPackage (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) : Type 2 where
  M_key : ℕ
  hM_key : 0 < M_key
  Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key
  m : ℕ
  hm : 0 < m
  eℒ :
    let H := mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob m hm
    (InvertibleSheaf.pullback (hodgeOpenProj H)).obj Q.toPow.toQuot.ℒ_even ≅
      TauCeti.tensorPow H.ω (2 * H.m)
  heℒ :
    let H := mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob m hm
    LinearizationEquiv
      (pureDeckLinearization (restrictAction (levelCoverTrue U 𝔫).σY' H.hU'_inv)
        (hodgeOpenProj H) (hodgeOpenProj_inv H) Q.toPow.toQuot.ℒ_even.obj)
      (H.linω.tensorPow (2 * H.m)) eℒ.hom.hom

/-- **All-`p` (including `p = 2`) Equivariant `eℒ` + `heℒ` Package on `levelCoverTrue U 𝔫`:**
assembled from `hkey : ∀ c, IntegralHodgeThetaKeyProp U c` and `H_lin : TrueCoverHodgeLinInput U.G 𝔫`
via `pullback_quotient_ℒ_even_hodge_iso_direct` + `equivHodgeQuotientIsoOfPower`. -/
def mkTrueCoverHodgeThetaPackage_of_keyProp (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫)
    (hkey : ∀ c : NarrowClassGroup F, IntegralHodgeThetaKeyProp U c) :
    TrueCoverHodgeThetaPackage hg U 𝔫 H_lin := by
  let L := levelCoverTrue U 𝔫
  have hEx := exists_hodge_fTheta_true_of_keyProp U 𝔫 H_lin hkey
  let E := hEx.choose
  have hE : 0 < E := hEx.choose_spec.1
  have hkey_true := hEx.choose_spec.2
  let Q₀ := mkS7QuotientProjPowModelOver L hE
  let cardG := Fintype.card L.G
  have hcardG : 0 < cardG := Fintype.card_pos
  let Q := quotientProjPowModelOverTensorPow Q₀ hcardG
  let m₀ := Fintype.card L.G * 1 * Q₀.toPow.toQuot.vg.D * (trueCoverThetaWeight U.G 𝔫 * E)
  have hm₀ : 0 < m₀ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hcardG Nat.one_pos) Q₀.toPow.toQuot.vg.hD)
      (Nat.mul_pos (trueCoverThetaWeight_pos U.G 𝔫) hE)
  let m := m₀ * cardG
  have hm : 0 < m := Nat.mul_pos hm₀ hcardG
  let H := mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob m hm
  have hω_inv : ∀ g : L.G,
      LineBundleClass.pullback (restrictAction L.σY' H.hU'_inv g⁻¹).asIso.hom
        (LineBundleClass.mk H.ω) = LineBundleClass.mk H.ω :=
    lineBundleClass_invariant_of_linearization H.linω
  have hne_e₀ : Nonempty ((InvertibleSheaf.pullback (hodgeOpenProj H)).obj
        Q₀.toPow.toQuot.ℒ_even ≅
      TauCeti.tensorPow H.ω (2 * m₀)) := by
    change Nonempty ((InvertibleSheaf.pullback (H.U'.ι ≫ projection L.σY' Q₀.toPow.toQuot.hσ)).obj
      Q₀.toPow.toQuot.ℒ_even ≅ TauCeti.tensorPow H.ω (2 * m₀))
    exact pullback_quotient_ℒ_even_hodge_iso_direct (t := 1) (by rw [mul_one]) Q₀.toPow
      H.U' H.hU'_inv H.ω hω_inv hkey_true
  let e₀ := hne_e₀.some
  let eℒ := equivHodgeQuotientIsoOfPower H Q₀.toPow.toQuot.ℒ_even (Iso.refl _) rfl e₀
  have heℒ := linearizationEquiv_equivHodgeQuotientIsoOfPower H Q₀.toPow.toQuot.ℒ_even
    (Iso.refl _) rfl e₀
  exact
    { M_key := E * cardG
      hM_key := Nat.mul_pos hE hcardG
      Q := Q
      m := m
      hm := hm
      eℒ := eℒ
      heℒ := heℒ }

/-- **Unconditional odd-`p` Equivariant `eℒ` + `heℒ` Package on `levelCoverTrue U 𝔫`** for any
`S7CommonUnramifiedSetup` whose `unramifiedCurve U c` are integral. -/
def mkTrueCoverHodgeThetaPackage_odd (hg : 2 ≤ Module.finrank ℚ F) (hp2 : ¬ p ∣ 2)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    [∀ c : NarrowClassGroup F, AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) :
    TrueCoverHodgeThetaPackage hg U 𝔫 H_lin :=
  mkTrueCoverHodgeThetaPackage_of_keyProp hg U 𝔫 H_lin
    (fun c ↦ integralHodgeThetaKeyProp_odd hg hp2 U c)

end EquivariantAssembly

section TrueSetupSpecialization

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Unconditional odd-`p` Equivariant `eℒ` + `heℒ` Package on `mkTrueSetup P p 𝔫`**
(automatically discharges `IsIntegral (unramifiedCurve _ c)` via `isIntegral_unramifiedCurve_mk`). -/
def mkTrueCoverHodgeThetaPackage_trueSetup_odd (hg : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (hp2 : ¬ p ∣ 2) (𝔫 : (Ideal (𝓞 F))⁰)
    (H_lin : TrueCoverHodgeLinInput (mkTrueSetup P p 𝔫).G 𝔫) :
    TrueCoverHodgeThetaPackage hg (mkTrueSetup P p 𝔫) 𝔫 H_lin :=
  letI : ∀ c : NarrowClassGroup F,
      AlgebraicGeometry.IsIntegral (unramifiedCurve (mkTrueSetup P p 𝔫) c) :=
    fun c ↦ isIntegral_unramifiedCurve_mk P p (mAuxTrue p 𝔫) (not_dvd_mAuxTrue p 𝔫) c
  mkTrueCoverHodgeThetaPackage_odd hg hp2 (mkTrueSetup P p 𝔫) 𝔫 H_lin

end TrueSetupSpecialization

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
