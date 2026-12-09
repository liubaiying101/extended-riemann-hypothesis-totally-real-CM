module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ComplexChartRing
import Mathlib.Tactic.HaveI
import TauCeti.FieldTheory.IsAlgClosed.Embedding

/-!
# Complex Embedding Extending `U.G.ιO` (`ComplexEmbedding`)

Constructs `exists_complex_embedding_extending_ιO`: a field embedding
`φ : FractionRing U.S.OUnr →+* ℂ` whose restriction `complexOUnrHom U φ` extends `U.G.ιO`,
via cardinality bounds `#(AdicCompletion I R) ≤ 𝔠` and `#(FractionRing R) ≤ 𝔠`.
-/

@[expose] public section

noncomputable section

open Complex IsLocalRing NumberField TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open scoped Cardinal nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section ComplexEmbedding

private lemma cardinal_adicCompletion_le_continuum (R : Type) [CommRing R] [Countable R]
    (I : Ideal R) : #(AdicCompletion I R) ≤ Cardinal.continuum := by
  have hinj : Function.Injective (fun (x : AdicCompletion I R) (n : ℕ) ↦ x.val n) :=
    fun _ _ hxy ↦ Subtype.ext (funext (congrFun hxy))
  refine (Cardinal.mk_le_of_injective hinj).trans ?_
  rw [Cardinal.mk_pi]
  refine (Cardinal.prod_le_prod _ (fun _ ↦ Cardinal.aleph0) fun n ↦ by
    have : Countable (R ⧸ (I ^ n • ⊤ : Submodule R R)) := Quotient.countable
    exact Cardinal.mk_le_aleph0).trans ?_
  rw [Cardinal.prod_const, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.aleph0_power_aleph0]

private lemma cardinal_fractionRing_le_continuum (R : Type) [CommRing R]
    (hR : #R ≤ Cardinal.continuum) : #(FractionRing R) ≤ Cardinal.continuum := by
  have hsurj : Function.Surjective (fun p : R × R⁰ ↦ IsLocalization.mk' (FractionRing R) p.1 p.2) :=
    fun x ↦ IsLocalization.mk'_surjective R⁰ x
  refine (Cardinal.mk_le_of_surjective hsurj).trans ?_
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  exact (mul_le_mul' hR (hR.trans' (Cardinal.mk_subtype_le _))).trans
    (Cardinal.mul_eq_self Cardinal.aleph0_le_continuum).le

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma countable_cycAway (N m : ℕ) : Countable (CycAway N m) := by
  let cycRing := 𝓞 (CyclotomicField N ℚ)
  have hsurj : Function.Surjective (fun p : cycRing × (Submonoid.powers (m : cycRing)) ↦
      IsLocalization.mk' (Localization.Away (m : cycRing)) p.1 p.2) :=
    fun x ↦ IsLocalization.mk'_surjective (Submonoid.powers (m : cycRing)) x
  exact hsurj.countable

private lemma countable_localization_atPrime {R : Type} [CommRing R] [Countable R]
    (𝔭 : Ideal R) [𝔭.IsPrime] : Countable (Localization.AtPrime 𝔭) := by
  have hsurj : Function.Surjective (fun p : R × 𝔭.primeCompl ↦
      IsLocalization.mk' (Localization.AtPrime 𝔭) p.1 p.2) :=
    fun x ↦ IsLocalization.mk'_surjective 𝔭.primeCompl x
  exact hsurj.countable

/-- Existence of a complex embedding `φ : FractionRing U.S.OUnr →+* ℂ` extending `U.G.ιO`. -/
theorem exists_complex_embedding_extending_ιO (U : S7CommonUnramifiedSetup P p m_aux hpm) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    ∃ φ : FractionRing U.S.OUnr →+* ℂ, (complexOUnrHom U φ).comp U.S.toUnr = U.G.ιO := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let f : U.G.OGlob →+* FractionRing U.S.OUnr :=
    (algebraMap U.S.OUnr (FractionRing U.S.OUnr)).comp U.S.toUnr
  have hf : Function.Injective f :=
    (IsFractionRing.injective U.S.OUnr (FractionRing U.S.OUnr)).comp U.S.toUnr_injective
  have _ : Countable U.G.OGlob := countable_cycAway (U.G.M_glob * m_aux) (U.G.M_glob * m_aux)
  have _ : Countable U.S.RLoc := countable_localization_atPrime U.S.𝔭
  have hcard_KUnr : #(FractionRing U.S.OUnr) ≤ Cardinal.continuum :=
    cardinal_fractionRing_le_continuum U.S.OUnr
      (cardinal_adicCompletion_le_continuum U.S.RLoc (maximalIdeal U.S.RLoc))
  obtain ⟨φ, -, hcomp⟩ := TauCeti.IsAlgClosed.exists_ringHom_extend_of_cardinal_le
    (Cardinal.mk_complex.symm ▸ Cardinal.aleph0_lt_continuum) hf U.G.hιO
    (by rw [Cardinal.mk_complex]; exact Cardinal.lift_le.2 hcard_KUnr)
  exact ⟨φ, hcomp⟩

end ComplexEmbedding

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
