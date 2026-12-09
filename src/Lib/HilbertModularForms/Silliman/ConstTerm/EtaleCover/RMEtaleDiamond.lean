module

public import Lib.HilbertModularForms.Geometry.Engine.GAGA.Interface
public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonGlobalSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamondDet
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamondDetAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamondPrime
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitAbelianOpen
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Étale Diamond Isogenies and Hodge Isomorphisms on `U_c / O_unr`

Instantiates the étale diamond isogenies and Hodge isomorphisms on the `O_unr`-base-changed
universal RM abelian scheme `A_c → U_c`
(`U_c := augMinCompactOpen (M.X c) (M.C_aug c) ×_{M.OGlob} O_unr`):
1. `exists_primeTo_p_MGlob_n_ideal_in_rayClass`: picks integral ideal representatives `𝔞`
   prime to `p * U.G.M_glob * Ideal.absNorm 𝔫.1` for every class in
   `NarrowRayClassGroup (pPartIdeal p 𝔫)`.
2. `unramifiedCurve`, `unramifiedToUab`, `unramifiedAbelian`, `unramifiedRMAction`,
   `unramifiedClosedInProjSpace`, and `isUnit_natCast_unramifiedCurve`.
3. `rmIdealTorsion`, `rmIdealQuotient`, `rmDiamondHodgeIso`, `rmDiamondHodgeIso_comp`, and
   `rmDiamondHodgeIso_principal_normalized` (via `rmAbelianScheme_det_over_baseChange`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits IsDedekindDomain NumberField
open TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.NumberFieldArithmetic
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
open Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Silliman.ConstTerm
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover

section RayClassRepresentatives

variable {F : Type} [Field F] [NumberField F]

/-- Every class in `NarrowRayClassGroup (pPartIdeal p 𝔫)` admits a nonzero integral ideal
representative `𝔞` prime to `p * M_glob * Ideal.absNorm 𝔫.1`, hence with `¬ p ∣ Ideal.absNorm 𝔞.1`. -/
theorem exists_primeTo_p_MGlob_n_ideal_in_rayClass (p M_glob : ℕ) [Fact p.Prime] [NeZero M_glob]
    (𝔫 : (Ideal (𝓞 F))⁰) (d : NarrowRayClassGroup (pPartIdeal p 𝔫)) :
    let M := p * M_glob * Ideal.absNorm 𝔫.1
    have hM : M ≠ 0 := mul_ne_zero (mul_ne_zero (Fact.out : p.Prime).ne_zero (NeZero.ne M_glob))
      (Ideal.absNorm_pos_of_nonZeroDivisors 𝔫).ne'
    ∃ 𝔞 : integralIdealsPrimeTo (narrowRayModulus (levelMulNat (F := F) hM (pPartIdeal p 𝔫))),
      𝔞.1 ≠ ⊥ ∧
      (Ideal.absNorm 𝔞.1).Coprime M ∧
      ¬ p ∣ Ideal.absNorm 𝔞.1 ∧
      idealClass (narrowRayModulus (pPartIdeal p 𝔫))
        (integralIdealsPrimeToInclusion (narrowRayModulus_dvd_levelMulNat hM (pPartIdeal p 𝔫)) 𝔞) =
        d := by
  intro M hM
  obtain ⟨𝔞, h𝔞_ne, hcop, hd⟩ := exists_primeTo_integralIdeal_in_rayClass hM (pPartIdeal p 𝔫) d
  have hp_ndvd : ¬ p ∣ Ideal.absNorm 𝔞.1 := by
    intro hp
    have hcp_p : (Ideal.absNorm 𝔞.1).Coprime p :=
      hcop.coprime_dvd_right ((dvd_mul_right p M_glob).trans (dvd_mul_right _ _))
    exact (Fact.out : p.Prime).not_dvd_one (hcp_p.gcd_eq_one ▸ Nat.dvd_gcd hp dvd_rfl)
  exact ⟨𝔞, h𝔞_ne, hcop, hp_ndvd, hd⟩

lemma isUnit_algebraNorm_of_isUnit_absNorm {R : Type*} [CommRing R]
    {α : 𝓞 F} (hN : IsUnit ((Ideal.absNorm (Ideal.span {α}) : ℕ) : R)) :
    IsUnit ((Algebra.norm ℤ α : ℤ) : R) := by
  rw [Ideal.absNorm_span_singleton] at hN
  rcases Int.natAbs_eq (Algebra.norm ℤ α) with hpos | hneg
  · have hcast : (((Algebra.norm ℤ α).natAbs : ℕ) : R) = ((Algebra.norm ℤ α : ℤ) : R) := by
      rw [← Int.cast_natCast, ← hpos]
    rwa [← hcast]
  · have hcast : (((Algebra.norm ℤ α).natAbs : ℕ) : R) = -((Algebra.norm ℤ α : ℤ) : R) := by
      rw [← Int.cast_natCast]
      have : ((Algebra.norm ℤ α).natAbs : ℤ) = -Algebra.norm ℤ α := by omega
      rw [this, Int.cast_neg]
    rw [hcast] at hN
    have h1 := hN.neg
    rwa [neg_neg] at h1

end RayClassRepresentatives

section UnramifiedRMInstantiation

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Base-change morphism `Spec U.S.OUnr ⟶ Spec U.G.OGlob`. -/
def unramifiedBaseMap (U : S7CommonUnramifiedSetup P p m_aux hpm) :
    Spec (.of U.S.OUnr) ⟶ Spec (.of U.G.OGlob) :=
  Spec.map (CommRingCat.ofHom U.S.toUnr)

/-- Open abelian curve `U_c := augMinCompactOpen (M.X c) (M.C_aug c) ×_{M.OGlob} O_unr`. -/
def unramifiedCurve (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : Scheme.{0} :=
  letI := U.G.instFin1 c
  letI := U.G.instFin2 c
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  Limits.pullback
    ((augMinCompactOpen (U.G.X c) (U.G.C_aug c)).ι ≫
      rmMinCompactAugBase (U.G.X c) (U.G.C_aug c))
    (unramifiedBaseMap U)

/-- Canonical morphism `U_c ⟶ (U.G.X c).U_ab.toScheme` via `finiteToAbelianOfRmMinCompactAug`. -/
def unramifiedToUab (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    unramifiedCurve U c ⟶ (U.G.X c).U_ab.toScheme :=
  letI := U.G.instFin1 c
  letI := U.G.instFin2 c
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  Limits.pullback.fst
      ((augMinCompactOpen (U.G.X c) (U.G.C_aug c)).ι ≫
        rmMinCompactAugBase (U.G.X c) (U.G.C_aug c))
      (unramifiedBaseMap U) ≫
    finiteToAbelianOfRmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)

/-- Universal RM abelian scheme `A_c` pulled back to `U_c` over `O_unr`. -/
def unramifiedAbelian (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : AbelianScheme (unramifiedCurve U c) :=
  (rmAbelianScheme (U.G.X c)).baseChange (unramifiedToUab U c)

/-- Smooth relative dimension `g = [F : ℚ]` of `A_c → U_c`. -/
instance unramifiedSmooth (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    SmoothOfRelativeDimension (Module.finrank ℚ F) (unramifiedAbelian U c).toOver.hom :=
  MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback (U.G.X c).A_U.hom (unramifiedToUab U c)) (U.G.X c).relDim

/-- Canonical `𝓞 F`-multiplication action on `A_c → U_c`. -/
def unramifiedRMAction (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : RMAction F (unramifiedAbelian U c) :=
  rmActionBaseChange (rmActionOfConcreteFamily (U.G.X c)) (unramifiedToUab U c)

/-- `IsCommMonObj` instance on `unramifiedAbelian U c` inherited from base change. -/
instance unramifiedAbelian_isCommMonObj (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : IsCommMonObj (unramifiedAbelian U c).toOver :=
  inferInstanceAs
    (IsCommMonObj ((rmAbelianScheme (U.G.X c)).baseChange (unramifiedToUab U c)).toOver)

/-- Projective embedding witness `ClosedInProjSpace A_c.toScheme A_c.toOver.hom` obtained by
pulling back `(U.G.X c).embeds` along `unramifiedToUab U c`. -/
def unramifiedClosedInProjSpace (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    ClosedInProjSpace (unramifiedAbelian U c).toScheme (unramifiedAbelian U c).toOver.hom :=
  letI := U.G.instFin2 c
  let hex := (U.G.X c).embeds.exists_isClosedImmersion
  let C₀ : ClosedInProjSpace (rmAbelianScheme (U.G.X c)).toScheme
      (rmAbelianScheme (U.G.X c)).toOver.hom :=
    @ClosedInProjSpace.mk _ _ _ _ _ hex.choose hex.choose_spec.1 hex.choose_spec.2.1
  ClosedInProjSpace.baseChange C₀ (unramifiedToUab U c)

/-- Any natural number `N` not divisible by `p` becomes a unit on `U_c / O_unr`. -/
theorem isUnit_natCast_unramifiedCurve (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (N : ℕ) (hpN : ¬ p ∣ N) :
    IsUnit (N : Γ(unramifiedCurve U c, ⊤)) := by
  have hZp : IsUnit (N : ℤ_[p]) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast,
      ZMod.natCast_eq_zero_iff]
    exact hpN
  let : Algebra ℤ_[p] U.S.OUnr := U.E.algPadic
  have hO : IsUnit (N : U.S.OUnr) := by
    simpa [map_natCast] using hZp.map (algebraMap ℤ_[p] U.S.OUnr)
  have hSpec : IsUnit (N : Γ(Spec (.of U.S.OUnr), ⊤)) := by
    simpa [map_natCast] using hO.map (Scheme.ΓSpecIso (.of U.S.OUnr)).inv.hom
  let : Fintype (RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1)) := U.G.instFin1 c
  let : Fintype (RMLevelIndex (P.t c) (U.G.e c)
    (U.G.r c ^ U.G.i c * (U.G.r c * U.G.r c * 1))) := U.G.instFin2 c
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let q : unramifiedCurve U c ⟶ Spec (.of U.S.OUnr) :=
    Limits.pullback.snd
      ((augMinCompactOpen (U.G.X c) (U.G.C_aug c)).ι ≫
        rmMinCompactAugBase (U.G.X c) (U.G.C_aug c))
      (unramifiedBaseMap U)
  simpa [map_natCast] using hSpec.map q.appTop.hom

/-- The `𝔞`-torsion subgroup scheme `A_c[𝔞]` over `U_c / O_unr` for any nonzero `𝔞` prime to `p`. -/
abbrev rmIdealTorsion (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (𝔞 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥) (hp : ¬ p ∣ Ideal.absNorm 𝔞) :
    FiniteFlatCommGroupScheme (unramifiedCurve U c) :=
  idealTorsion (unramifiedAbelian U c) (unramifiedRMAction U c) 𝔞 h𝔞
    (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm 𝔞) hp)

/-- The finite étale quotient abelian scheme `A_c / A_c[𝔞]` over `U_c / O_unr`. -/
def rmIdealQuotient (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (𝔞 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥) (hp : ¬ p ∣ Ideal.absNorm 𝔞) :
    QuotientAbelianData (Module.finrank ℚ F)
      (rmIdealTorsion U c 𝔞 h𝔞 hp) (unramifiedAbelian U c)
      (idealTorsionι (unramifiedAbelian U c) (unramifiedRMAction U c) 𝔞 h𝔞
        (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm 𝔞) hp)) :=
  idealQuotient (Module.finrank ℚ F) (unramifiedAbelian U c) (unramifiedRMAction U c)
    (unramifiedClosedInProjSpace U c) 𝔞 h𝔞
    (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm 𝔞) hp)

/-- Canonical `𝓞 F`-action inherited by `A_c / A_c[𝔞]`. -/
def rmIdealQuotientRMAction (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (𝔞 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥) (hp : ¬ p ∣ Ideal.absNorm 𝔞) :
    RMAction F (rmIdealQuotient U c 𝔞 h𝔞 hp).quotient :=
  idealQuotientRMAction (Module.finrank ℚ F) (unramifiedAbelian U c) (unramifiedRMAction U c)
    (unramifiedClosedInProjSpace U c) 𝔞 h𝔞
    (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm 𝔞) hp)

/-- Canonical Hodge-line isomorphism `globalHodgeLine U_c (A_c / A_c[𝔞]) g ≅ globalHodgeLine U_c A_c g`
for any nonzero `𝔞 : Ideal (𝓞 F)` with `¬ p ∣ Ideal.absNorm 𝔞`. -/
def rmDiamondHodgeIso (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (𝔞 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥) (hp : ¬ p ∣ Ideal.absNorm 𝔞) :
    let Qa := rmIdealQuotient U c 𝔞 h𝔞 hp
    globalHodgeLine (unramifiedCurve U c) Qa.quotient (Module.finrank ℚ F) ≅
      globalHodgeLine (unramifiedCurve U c) (unramifiedAbelian U c) (Module.finrank ℚ F) :=
  let Qa := rmIdealQuotient U c 𝔞 h𝔞 hp
  let : SmoothOfRelativeDimension (Module.finrank ℚ F) Qa.quotient.toOver.hom := Qa.smoothDim
  let : Etale (AbelianScheme.toOverHom Qa.π).left := Qa.etale
  hodgeIso_of_etaleIsog (unramifiedCurve U c) (Module.finrank ℚ F) Qa.π

/-- Functoriality / cocycle coherence of `rmDiamondHodgeIso` under ideal multiplication `𝔞 * 𝔟`. -/
theorem rmDiamondHodgeIso_comp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) {𝔞 𝔟 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥)
    (hpa : ¬ p ∣ Ideal.absNorm 𝔞) (hpb : ¬ p ∣ Ideal.absNorm 𝔟) :
    have hpab : ¬ p ∣ Ideal.absNorm (𝔞 * 𝔟) := by
      rw [map_mul]
      exact fun h ↦ ((Fact.out : p.Prime).dvd_mul.mp h).elim hpa hpb
    let Qa := rmIdealQuotient U c 𝔞 h𝔞 hpa
    let Qab := rmIdealQuotient U c (𝔞 * 𝔟) (mul_ne_zero h𝔞 h𝔟) hpab
    let : SmoothOfRelativeDimension (Module.finrank ℚ F) Qa.quotient.toOver.hom := Qa.smoothDim
    let : SmoothOfRelativeDimension (Module.finrank ℚ F) Qab.quotient.toOver.hom := Qab.smoothDim
    let compHom := idealQuotientComp (Module.finrank ℚ F) (unramifiedAbelian U c)
      (unramifiedRMAction U c) (unramifiedClosedInProjSpace U c) h𝔞 h𝔟
      (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm 𝔞) hpa)
      (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm 𝔟) hpb)
    have : Etale (AbelianScheme.toOverHom compHom).left :=
      etale_idealQuotientComp (Module.finrank ℚ F) (unramifiedAbelian U c)
        (unramifiedRMAction U c) (unramifiedClosedInProjSpace U c) h𝔞 h𝔟
        (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm 𝔞) hpa)
        (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm 𝔟) hpb)
    rmDiamondHodgeIso U c (𝔞 * 𝔟) (mul_ne_zero h𝔞 h𝔟) hpab =
      hodgeIso_of_etaleIsog (unramifiedCurve U c) (Module.finrank ℚ F) compHom ≪≫
        rmDiamondHodgeIso U c 𝔞 h𝔞 hpa := by
  intro hpab
  exact hodgeIso_of_idealQuotientComp (Module.finrank ℚ F) (unramifiedAbelian U c)
    (unramifiedRMAction U c) (unramifiedClosedInProjSpace U c) 𝔞 𝔟 h𝔞 h𝔟
    (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm 𝔞) hpa)
    (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm 𝔟) hpb)

/-- Unconditional principal-ideal normalization on `(U_c, A_c)`: for any nonzero `α : 𝓞 F`
with `¬ p ∣ Ideal.absNorm (Ideal.span {α})`, normalizing by `(Algebra.norm ℤ α : Γ(U_c, ⊤))⁻¹`
turns the Hodge-line isomorphism of `Ideal.span {α}` into `𝟙`. -/
theorem rmDiamondHodgeIso_principal_normalized (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) {α : 𝓞 F} (hα : α ≠ 0)
    (hp : ¬ p ∣ Ideal.absNorm (Ideal.span {α})) :
    let S' := unramifiedCurve U c
    let A' := unramifiedAbelian U c
    let rm' := unramifiedRMAction U c
    let C' := unramifiedClosedInProjSpace U c
    let hN : IsUnit ((Ideal.absNorm (Ideal.span {α}) : ℕ) : Γ(S', ⊤)) :=
      isUnit_natCast_unramifiedCurve U c _ hp
    let r : (Γ(S', ⊤))ˣ := (isUnit_algebraNorm_of_isUnit_absNorm hN).unit
    let Qa := rmIdealQuotient U c (Ideal.span {α}) (Ideal.span_singleton_eq_bot.not.mpr hα) hp
    letI : SmoothOfRelativeDimension (Module.finrank ℚ F) Qa.quotient.toOver.hom := Qa.smoothDim
    let isoP := idealQuotientPrincipalIso (Module.finrank ℚ F) A' rm' C' hα hN
    have : Etale (AbelianScheme.toOverHom Qa.π).left := Qa.etale
    have : Etale (AbelianScheme.toOverHom isoP.hom).left := isIso_toOverHom_of_isIso isoP.hom
    (globalHodgeLine S' A' (Module.finrank ℚ F)).obj.globalSectionsSmul (r⁻¹ : (Γ(S', ⊤))ˣ) ≫
      (hodgeIso_of_etaleIsog S' (Module.finrank ℚ F) isoP.hom ≪≫
        rmDiamondHodgeIso U c (Ideal.span {α}) (Ideal.span_singleton_eq_bot.not.mpr hα) hp).hom.hom =
      𝟙 _ := by
  intro S' A' rm' C' hN r Qa isoP _ _
  exact hodgeIso_of_etaleIsog_principal_normalized (Module.finrank ℚ F) A' rm' C' hα hN
    (r := r) fun [_] ↦ by
      have hdet := rmAbelianScheme_det_over_baseChange (U.G.X c) (unramifiedToUab U c) α hα hN
      dsimp only [S', A', rm', r, unramifiedAbelian, unramifiedRMAction]
      rw [IsUnit.unit_spec]
      exact hdet

end UnramifiedRMInstantiation

end Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
