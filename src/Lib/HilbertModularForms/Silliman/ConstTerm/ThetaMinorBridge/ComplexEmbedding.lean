module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonGlobalSetup
import Lib.RingTheory.GenericArc.Completion
import Mathlib.Tactic.Lemma
import TauCeti.FieldTheory.IsAlgClosed.Embedding

/-!
# Complex Embedding of `U.S.OUnr` Extending `U.G.ιO`

Proves `exists_complex_embedding_extending_ιO`: for every `U : S7CommonUnramifiedSetup P p m_aux hpm`,
there exists a ring homomorphism `φO : U.S.OUnr →+* ℂ` satisfying `φO.comp U.S.toUnr = U.G.ιO`.
Uses a cardinality bound `#(AdicCompletion I R) ≤ 𝔠` for countable commutative rings `R`
and `TauCeti.IsAlgClosed.exists_ringHom_extend_of_cardinal_le`.
-/

@[expose] public section

noncomputable section

open Cardinal IsLocalRing NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Silliman.ConstTerm

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section CardinalHelpers

private lemma countable_localization {R : Type} [CommRing R] [Countable R] (S : Submonoid R) :
    Countable (Localization S) :=
  (show Function.Surjective (fun p : R × S ↦ Localization.mk p.1 p.2) from
    fun x ↦ Localization.induction_on x fun p ↦ ⟨p, rfl⟩).countable

private lemma cardinal_adicCompletion_le_continuum {R : Type} [CommRing R] [Countable R]
    (I : Ideal R) : #(AdicCompletion I R) ≤ 𝔠 := by
  let evalAll : AdicCompletion I R → ∀ n : ℕ, R ⧸ (I ^ n • (⊤ : Submodule R R)) :=
    fun x n ↦ AdicCompletion.eval I R n x
  have hinj : Function.Injective evalAll := fun x y hxy ↦
    AdicCompletion.ext fun n ↦ congrFun hxy n
  have hq_le (n : ℕ) : #(R ⧸ (I ^ n • (⊤ : Submodule R R))) ≤ ℵ₀ := by
    have : Countable (R ⧸ (I ^ n • (⊤ : Submodule R R))) :=
      (Submodule.Quotient.mk_surjective _).countable
    exact Cardinal.mk_le_aleph0
  calc #(AdicCompletion I R)
      ≤ #(∀ n : ℕ, R ⧸ (I ^ n • (⊤ : Submodule R R))) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.prod (fun n : ℕ ↦ #(R ⧸ (I ^ n • (⊤ : Submodule R R)))) := Cardinal.mk_pi _
    _ ≤ Cardinal.prod (fun _ : ℕ ↦ (ℵ₀ : Cardinal.{0})) := Cardinal.prod_le_prod _ _ hq_le
    _ = (ℵ₀ : Cardinal.{0}) ^ (#ℕ : Cardinal.{0}) := by simp [Cardinal.prod_const]
    _ = (ℵ₀ : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0}) := by rw [Cardinal.mk_nat]
    _ = 𝔠 := Cardinal.aleph0_power_aleph0

end CardinalHelpers

section ExtendToComplex

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Every `S7CommonUnramifiedSetup` admits a ring homomorphism `φO : U.S.OUnr →+* ℂ` extending
the canonical global cyclotomic embedding `U.G.ιO : U.G.OGlob →+* ℂ`. -/
theorem exists_complex_embedding_extending_ιO (U : S7CommonUnramifiedSetup P p m_aux hpm) :
    ∃ φO : U.S.OUnr →+* ℂ, φO.comp U.S.toUnr = U.G.ιO := by
  have : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  have : Countable U.G.OGlob := U.G.countable_OGlob
  have : Countable U.S.RLoc := countable_localization U.S.𝔭.primeCompl
  have hO_card : #U.S.OUnr ≤ 𝔠 := cardinal_adicCompletion_le_continuum (maximalIdeal U.S.RLoc)
  let E : Type := FractionRing U.S.OUnr
  have hE_card : #E ≤ 𝔠 :=
    Lib.RingTheory.GenericArc.cardinal_fractionRing_le_continuum U.S.OUnr hO_card
  have hfE_inj : Function.Injective ((algebraMap U.S.OUnr E).comp U.S.toUnr) :=
    (IsFractionRing.injective U.S.OUnr E).comp U.S.toUnr_injective
  have hC_uncount : ℵ₀ < #ℂ := by
    rw [Cardinal.mk_complex]
    exact Cardinal.aleph0_lt_continuum
  obtain ⟨ι, -, hι_comp⟩ :=
    TauCeti.IsAlgClosed.exists_ringHom_extend_of_cardinal_le hC_uncount hfE_inj U.G.hιO
      (by simpa [Cardinal.mk_complex] using hE_card)
  refine ⟨ι.comp (algebraMap U.S.OUnr E), ?_⟩
  rw [RingHom.comp_assoc]
  exact hι_comp

end ExtendToComplex

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
