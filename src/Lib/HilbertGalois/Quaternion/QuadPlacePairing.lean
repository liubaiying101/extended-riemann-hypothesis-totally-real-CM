module

public import Lib.HilbertGalois.Quaternion.QuadTwistedActionBase
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Lib.ClassField.Places.ProfiniteGalois
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Pairing the real places of `F₀ = F(√d)` over those of `F`

For a totally real quadratic extension `F₀ = F(√d)` of a totally real field `F`, the Galois
involution `σ` acts on the infinite places of `F₀` without fixed points and preserves the fibres
of restriction to `F`.  Choosing a section of the restriction map gives

* `quadPlacePairEquiv`: `InfinitePlace F ⊕ InfinitePlace F ≃ InfinitePlace F₀`, sending
  `inl τ` to the chosen place above `τ` and `inr τ` to its `σ`-conjugate;
* `quadPairMeasurableEquiv`: the induced measure-preserving identification
  `(InfinitePlace F → ℍ × ℍ) ≃ᵐ HilbertHalfSpace F₀`.
-/

@[expose] public section
noncomputable section

open NumberField Lib.HilbertModularForms MeasureTheory
open scoped NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ}

omit [NumberField F] in
private lemma realEmb_quadSigmaInfPlace_aux' [NumberField.IsTotallyReal (quadExtField F d)]
    (w : InfinitePlace (quadExtField F d)) :
    realEmb (quadSigmaInfPlace F d w) = (realEmb w).comp (quadExtGalAut F d).toRingHom := by
  have hreal : (quadSigmaInfPlace F d w).embedding =
      w.embedding.comp (quadExtGalAut F d).toRingHom := by
    rcases InfinitePlace.mk_eq_iff.mp
      (InfinitePlace.mk_embedding (quadSigmaInfPlace F d w)) with h | h
    · exact h
    · have hconj : ComplexEmbedding.conjugate (quadSigmaInfPlace F d w).embedding =
          (quadSigmaInfPlace F d w).embedding :=
        InfinitePlace.isReal_iff.mp (IsTotallyReal.isReal (quadSigmaInfPlace F d w))
      rwa [hconj] at h
  refine RingHom.ext fun x ↦ Complex.ofReal_injective ?_
  simp [realEmb, InfinitePlace.embedding_of_isReal_apply, hreal]

omit [NumberField F] in
private lemma quadExtSqrtMem_ne_zero_aux' (h2 : Module.finrank F (quadExtField F d) = 2) :
    quadExtSqrtMem F d ≠ 0 := by
  intro h0
  have hr : Rational.realQuadSqrt d = 0 := congrArg Subtype.val h0
  have hb : quadExtField F d = ⊥ := by
    rw [quadExtField, hr, IntermediateField.adjoin_zero]
  have h1 := IntermediateField.finrank_eq_one_iff.mpr hb
  omega

/-- `σ` has no fixed points on the (real) infinite places of `F₀ = F(√d)`. -/
theorem quadSigmaInfPlace_ne [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : InfinitePlace (quadExtField F d)) : quadSigmaInfPlace F d w ≠ w := by
  intro h
  have hr := realEmb_quadSigmaInfPlace_aux' F w
  rw [h] at hr
  have h1 : realEmb w (quadExtSqrtMem F d) =
      realEmb w (quadExtGalAut F d (quadExtSqrtMem F d)) :=
    DFunLike.congr_fun hr (quadExtSqrtMem F d)
  rw [hσ, map_neg] at h1
  have h0 : realEmb w (quadExtSqrtMem F d) = 0 := by linarith
  exact quadExtSqrtMem_ne_zero_aux' F h2 ((map_eq_zero (realEmb w)).mp h0)

omit [NumberField F] in
/-- `σ` preserves the fibres of restriction of infinite places to `F`. -/
theorem comap_quadSigmaInfPlace (w : InfinitePlace (quadExtField F d)) :
    (quadSigmaInfPlace F d w).comap (algebraMap F (quadExtField F d)) =
      w.comap (algebraMap F (quadExtField F d)) := by
  conv_rhs => rw [← InfinitePlace.mk_embedding w]
  rw [quadSigmaInfPlace, InfinitePlace.comap_mk, InfinitePlace.comap_mk]
  congr 1
  ext x
  simp

/-- A chosen infinite place of `F₀ = F(√d)` above each infinite place of `F`. -/
def quadPlaceSection (d : ℕ) (τ : InfinitePlace F) : InfinitePlace (quadExtField F d) :=
  (InfinitePlace.comap_surjective (k := F) (K := quadExtField F d) τ).choose

theorem comap_quadPlaceSection (d : ℕ) (τ : InfinitePlace F) :
    (quadPlaceSection F d τ).comap (algebraMap F (quadExtField F d)) = τ :=
  (InfinitePlace.comap_surjective (k := F) (K := quadExtField F d) τ).choose_spec

private lemma card_infinitePlace_aux' (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] :
    Fintype.card (InfinitePlace K) = Module.finrank ℚ K := by
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, IsTotallyReal.finrank]

theorem quadPlacePair_bijective [NumberField.IsTotallyReal F]
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) :
    Function.Bijective (Sum.elim (quadPlaceSection F d)
      (fun τ ↦ quadSigmaInfPlace F d (quadPlaceSection F d τ))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · have key : ∀ τ τ' : InfinitePlace F,
        quadPlaceSection F d τ ≠ quadSigmaInfPlace F d (quadPlaceSection F d τ') := by
      intro τ τ' h
      have hc := congrArg (InfinitePlace.comap · (algebraMap F (quadExtField F d))) h
      simp only [comap_quadSigmaInfPlace, comap_quadPlaceSection] at hc
      subst hc
      exact quadSigmaInfPlace_ne F h2 hσ _ h.symm
    rintro (τ | τ) (τ' | τ') h
    · have hc := congrArg (InfinitePlace.comap · (algebraMap F (quadExtField F d))) h
      simp only [Sum.elim_inl, comap_quadPlaceSection] at hc
      rw [hc]
    · exact absurd h (key τ τ')
    · exact absurd h.symm (key τ' τ)
    · have hc := congrArg (InfinitePlace.comap · (algebraMap F (quadExtField F d))) h
      simp only [Sum.elim_inr, comap_quadSigmaInfPlace, comap_quadPlaceSection] at hc
      rw [hc]
  · rw [Fintype.card_sum, card_infinitePlace_aux', card_infinitePlace_aux',
      ← Module.finrank_mul_finrank ℚ F (quadExtField F d), h2]
    ring

/-- The infinite places of `F₀ = F(√d)` are two copies of those of `F`: a chosen place above
each `τ` and its `σ`-conjugate. -/
def quadPlacePairEquiv [NumberField.IsTotallyReal F]
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) :
    InfinitePlace F ⊕ InfinitePlace F ≃ InfinitePlace (quadExtField F d) :=
  Equiv.ofBijective _ (quadPlacePair_bijective F h2 hσ)

@[simp]
theorem quadPlacePairEquiv_inl [NumberField.IsTotallyReal F]
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (τ : InfinitePlace F) :
    quadPlacePairEquiv F h2 hσ (Sum.inl τ) = quadPlaceSection F d τ :=
  rfl

@[simp]
theorem quadPlacePairEquiv_inr [NumberField.IsTotallyReal F]
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (τ : InfinitePlace F) :
    quadPlacePairEquiv F h2 hσ (Sum.inr τ) =
      quadSigmaInfPlace F d (quadPlaceSection F d τ) :=
  rfl

/-- The identification `(InfinitePlace F → ℍ × ℍ) ≃ᵐ ℍ^{F₀}` induced by `quadPlacePairEquiv`:
the first coordinate at `τ` goes to the chosen place above `τ`, the second to its
`σ`-conjugate. -/
def quadPairMeasurableEquiv [NumberField.IsTotallyReal F]
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) :
    (InfinitePlace F → UpperHalfPlane × UpperHalfPlane) ≃ᵐ
      HilbertHalfSpace (quadExtField F d) :=
  (MeasurableEquiv.arrowProdEquivProdArrow UpperHalfPlane UpperHalfPlane (InfinitePlace F)).trans
    ((MeasurableEquiv.sumPiEquivProdPi
        (fun _ : InfinitePlace F ⊕ InfinitePlace F ↦ UpperHalfPlane)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : InfinitePlace (quadExtField F d) ↦ UpperHalfPlane)
        (quadPlacePairEquiv F h2 hσ)))

theorem measurePreserving_quadPairMeasurableEquiv [NumberField.IsTotallyReal F]
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) :
    MeasurePreserving (quadPairMeasurableEquiv F h2 hσ) volume volume :=
  (volume_measurePreserving_arrowProdEquivProdArrow UpperHalfPlane UpperHalfPlane
    (InfinitePlace F)).trans
    ((volume_measurePreserving_sumPiEquivProdPi_symm
        (fun _ : InfinitePlace F ⊕ InfinitePlace F ↦ UpperHalfPlane)).trans
      (volume_measurePreserving_piCongrLeft
        (fun _ : InfinitePlace (quadExtField F d) ↦ UpperHalfPlane)
        (quadPlacePairEquiv F h2 hσ)))

theorem quadPairMeasurableEquiv_section [NumberField.IsTotallyReal F]
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (x : InfinitePlace F → UpperHalfPlane × UpperHalfPlane) (τ : InfinitePlace F) :
    quadPairMeasurableEquiv F h2 hσ x (quadPlaceSection F d τ) = (x τ).1 := by
  rw [← quadPlacePairEquiv_inl F h2 hσ τ]
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ UpperHalfPlane)
    (quadPlacePairEquiv F h2 hσ) _ (Sum.inl τ)

theorem quadPairMeasurableEquiv_sigma_section [NumberField.IsTotallyReal F]
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (x : InfinitePlace F → UpperHalfPlane × UpperHalfPlane) (τ : InfinitePlace F) :
    quadPairMeasurableEquiv F h2 hσ x (quadSigmaInfPlace F d (quadPlaceSection F d τ)) =
      (x τ).2 := by
  rw [← quadPlacePairEquiv_inr F h2 hσ τ]
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ UpperHalfPlane)
    (quadPlacePairEquiv F h2 hσ) _ (Sum.inr τ)

end Lib.HilbertGalois
