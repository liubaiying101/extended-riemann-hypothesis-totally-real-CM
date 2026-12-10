module

public import Lib.BrumerStark.Core.SmoothPrime
public import Lib.BrumerStark.Statement.OddTarget
import Lib.Adelic.Adeles.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.NumberTheory.NumberField.ComplexConjugation.CMField

/-!
# CM and Totally Real Fixed-Field Helpers

Provides Galois-theoretic and `DKSData` functoriality for intermediate fixed fields `H^N`
(`IntermediateField.fixedField N`) used in Dasgupta–Kakde (2023), §§4–5:

* `isCMField_fixedField`, `restrictNormal_cmConjAut_fixedField`: when `c ∉ N`, `H^N` is a CM
  field with complex conjugation given by restricting `cmConjAut F H`.
* `isTotallyReal_fixedField`: when `c ∈ N`, `H^N` is totally real (used for `H_p = H^{G'}` in
  DK Lemma 5.3).
* `galFixedFieldEquiv`: canonical isomorphism `(H ≃ₐ[H^N] H) ≃* N`.
* `dksData_fixedField` & `ramifiedPrimeSet_fixedField`: subfield descent of `DKSData` and
  `IsRamifiedPrimeSet` from `H` to `H^N` (`c ∉ N`, used for `H_χ`, `H_ψ`, `H^I`).
* `dksData_baseAscent` & `ramifiedPrimeSet_baseAscent`: base-field ascent of `DKSData` and
  `IsRamifiedPrimeSet` from `(F, H)` to `(H^N, H)` (`c ∈ N`, used for `H / H_p` in Lemma 5.3).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField

namespace Lib.BrumerStark.ClassNumber

section FixedFields

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- Canonical Galois isomorphism `(H ≃ₐ[H^N] H) ≃* N`. -/
def galFixedFieldEquiv (N : Subgroup (H ≃ₐ[F] H)) :
    (H ≃ₐ[IntermediateField.fixedField N] H) ≃* N where
  toFun σ := ⟨σ.restrictScalars F, by
    have hmem : σ.restrictScalars F ∈
        IntermediateField.fixingSubgroup (IntermediateField.fixedField N) :=
      fun x ↦ σ.commutes x
    rwa [IntermediateField.fixingSubgroup_fixedField] at hmem⟩
  invFun g :=
    { toRingEquiv := g.1.toRingEquiv
      commutes' := fun x ↦ x.2 g }
  left_inv _ := AlgEquiv.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext (AlgEquiv.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (AlgEquiv.ext fun _ ↦ rfl)

/-- The fixed field `H^N` is a CM field whenever `cmConjAut F H ∉ N`. -/
theorem isCMField_fixedField (N : Subgroup (H ≃ₐ[F] H)) (hcN : cmConjAut F H ∉ N) :
    NumberField.IsCMField (IntermediateField.fixedField N) := by
  let _ : NumberField (IntermediateField.fixedField N) := NumberField.of_intermediateField _
  let _ : IsAbelianGalois F (IntermediateField.fixedField N) := IsAbelianGalois.tower_bot F _ H
  let K := IntermediateField.fixedField N
  let cK := AlgEquiv.restrictNormalHom (F := F) (K₁ := H) K (cmConjAut F H)
  refine TauCeti.NumberField.isCMField_of_forall_isConj (σ := cK.toRingEquiv.toRatAlgEquiv)
    (fun h1 ↦ hcN ?_) fun φ ↦ RingHom.ext fun x ↦ ?_
  · have hker : cmConjAut F H ∈ (AlgEquiv.restrictNormalHom (F := F) (K₁ := H) K).ker :=
      MonoidHom.mem_ker.mpr (AlgEquiv.ext fun x ↦ AlgEquiv.congr_fun h1 x)
    rwa [IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField] at hker
  · have h1 := congrArg (NumberField.ComplexEmbedding.lift H φ)
      (AlgEquiv.restrictNormal_commutes (cmConjAut F H) K x)
    erw [NumberField.ComplexEmbedding.lift_algebraMap_apply,
      NumberField.IsCMField.complexEmbedding_complexConj,
      NumberField.ComplexEmbedding.lift_algebraMap_apply] at h1
    exact h1.symm

/-- On `H^N` (`c ∉ N`), restricting `cmConjAut F H` yields `cmConjAut F (H^N)`. -/
theorem restrictNormal_cmConjAut_fixedField (N : Subgroup (H ≃ₐ[F] H)) (hcN : cmConjAut F H ∉ N) :
    letI : NumberField (IntermediateField.fixedField N) := NumberField.of_intermediateField _
    letI : NumberField.IsCMField (IntermediateField.fixedField N) := isCMField_fixedField N hcN
    AlgEquiv.restrictNormalHom (F := F) (K₁ := H) (IntermediateField.fixedField N)
      (cmConjAut F H) = cmConjAut F (IntermediateField.fixedField N) := by
  let _ : NumberField (IntermediateField.fixedField N) := NumberField.of_intermediateField _
  let _ : IsAbelianGalois F (IntermediateField.fixedField N) := IsAbelianGalois.tower_bot F _ H
  let _ : NumberField.IsCMField (IntermediateField.fixedField N) := isCMField_fixedField N hcN
  obtain ⟨φ⟩ := (inferInstance : Nonempty (IntermediateField.fixedField N →+* ℂ))
  refine AlgEquiv.ext fun x ↦ φ.injective ?_
  have hx := congrArg (NumberField.ComplexEmbedding.lift H φ)
    (AlgEquiv.restrictNormal_commutes (cmConjAut F H) (IntermediateField.fixedField N) x)
  erw [NumberField.ComplexEmbedding.lift_algebraMap_apply,
    NumberField.IsCMField.complexEmbedding_complexConj,
    NumberField.ComplexEmbedding.lift_algebraMap_apply] at hx
  exact hx.trans (NumberField.IsCMField.complexEmbedding_complexConj _ φ x).symm

/-- The fixed field `H^N` is totally real whenever `cmConjAut F H ∈ N`. -/
theorem isTotallyReal_fixedField (N : Subgroup (H ≃ₐ[F] H)) (hcN : cmConjAut F H ∈ N) :
    NumberField.IsTotallyReal (IntermediateField.fixedField N) := by
  let _ : NumberField (IntermediateField.fixedField N) := NumberField.of_intermediateField _
  refine ⟨fun w ↦ InfinitePlace.isReal_iff.mpr (RingHom.ext fun x ↦ ?_)⟩
  let Φ := NumberField.ComplexEmbedding.lift H w.embedding
  have hfix : cmConjAut F H (x : H) = (x : H) := x.2 ⟨cmConjAut F H, hcN⟩
  have h1 := NumberField.IsCMField.complexEmbedding_complexConj H Φ (x : H)
  change starRingEnd ℂ (w.embedding x) = w.embedding x
  have hΦ : Φ (x : H) = w.embedding x :=
    NumberField.ComplexEmbedding.lift_algebraMap_apply H w.embedding x
  rw [← hΦ, ← h1]
  exact congrArg Φ hfix

/-- `DKSData` descends from `H` to any CM fixed field `H^N` (`c ∉ N`). -/
def dksData_fixedField {ℓ : ℕ} [Fact ℓ.Prime] (D : DKSData ℓ F H)
    (N : Subgroup (H ≃ₐ[F] H)) (hcN : cmConjAut F H ∉ N) :
    letI : NumberField (IntermediateField.fixedField N) := NumberField.of_intermediateField _
    letI : IsAbelianGalois F (IntermediateField.fixedField N) := IsAbelianGalois.tower_bot F _ H
    letI : NumberField.IsCMField (IntermediateField.fixedField N) := isCMField_fixedField N hcN
    DKSData ℓ F (IntermediateField.fixedField N) :=
  letI : NumberField (IntermediateField.fixedField N) := NumberField.of_intermediateField _
  letI : IsAbelianGalois F (IntermediateField.fixedField N) := IsAbelianGalois.tower_bot F _ H
  letI : NumberField.IsCMField (IntermediateField.fixedField N) := isCMField_fixedField N hcN
  { hℓ_odd := D.hℓ_odd
    hram := fun v hv q hqp hql ↦ by
      obtain ⟨Q⟩ := (inferInstance : Nonempty (q.primesOver (𝓞 H)))
      have := Q.prop.1; have := Q.prop.2; have := Ideal.LiesOver.trans Q.val q v.asIdeal
      have : Algebra.IsUnramifiedAt (𝓞 F) Q.val := D.hram v hv Q.val Q.prop.1 this
      exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 F) q Q.val
    T := D.T
    hT_ℓ := D.hT_ℓ
    hT_cond1 := noRootsOfUnityCongOne_subfield_descent D.hT_cond1 }

/-- `Sram(H^N / F)` as a filtered subset of `Sram(H / F)`. -/
def ramifiedPrimeSet_fixedField (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (N : Subgroup (H ≃ₐ[F] H)) : Finset (HeightOneSpectrum (𝓞 F)) :=
  open Classical in
  letI : NumberField (IntermediateField.fixedField N) := NumberField.of_intermediateField _
  Sram.filter fun v ↦ ¬ Algebra.IsUnramifiedIn (𝓞 (IntermediateField.fixedField N)) v.asIdeal

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] [IsAbelianGalois F H] in
theorem isRamifiedPrimeSet_fixedField {Sram : Finset (HeightOneSpectrum (𝓞 F))}
    (hSram : IsRamifiedPrimeSet F H Sram) (N : Subgroup (H ≃ₐ[F] H)) :
    letI : NumberField (IntermediateField.fixedField N) := NumberField.of_intermediateField _
    IsRamifiedPrimeSet F (IntermediateField.fixedField N) (ramifiedPrimeSet_fixedField Sram N) := by
  classical
  let _ : NumberField (IntermediateField.fixedField N) := NumberField.of_intermediateField _
  intro v
  simp only [ramifiedPrimeSet_fixedField, Finset.mem_filter, and_iff_right_iff_imp]
  intro hramN
  refine (hSram v).mpr fun hunrH ↦ hramN fun q hqp hql ↦ ?_
  obtain ⟨Q⟩ := (inferInstance : Nonempty (q.primesOver (𝓞 H)))
  have := Q.prop.1; have := Q.prop.2; have := Ideal.LiesOver.trans Q.val q v.asIdeal
  have : Algebra.IsUnramifiedAt (𝓞 F) Q.val := hunrH Q.val Q.prop.1 this
  exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 F) q Q.val

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] [IsAbelianGalois F H] in
private theorem isUnramifiedAt_tower_top_ringOfIntegers (N : Subgroup (H ≃ₐ[F] H))
    (u : HeightOneSpectrum (𝓞 (IntermediateField.fixedField N)))
    (Q : Ideal (𝓞 H)) (hQp : Q.IsPrime) (hQl : Q.LiesOver u.asIdeal)
    (hunrF : Algebra.IsUnramifiedAt (𝓞 F) Q) :
    letI : NumberField (IntermediateField.fixedField N) := NumberField.of_intermediateField _
    Algebra.IsUnramifiedAt (𝓞 (IntermediateField.fixedField N)) Q := by
  let _ : NumberField (IntermediateField.fixedField N) := NumberField.of_intermediateField _
  have : Q.IsPrime := hQp
  have : Q.LiesOver u.asIdeal := hQl
  have : u.asIdeal.LiesOver (u.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have : Q.LiesOver (u.under (𝓞 F)).asIdeal := Ideal.LiesOver.trans Q u.asIdeal _
  have heF : Q.ramificationIdx (𝓞 F) = 1 := Ideal.ramificationIdx_eq_one_iff.mpr hunrF
  have ht := Ideal.ramificationIdx_tower (R := 𝓞 F) u.asIdeal Q
  rw [heF] at ht
  exact Ideal.ramificationIdx_eq_one_iff.mp (Nat.eq_one_of_mul_eq_one_left ht.symm)

/-- Base-field ascent of `DKSData` from `(F, H)` to `(H^N, H)` whenever `c ∈ N` (so `H^N` is
totally real, e.g. `H_p = H^{G'}` in DK Lemma 5.3). -/
def dksData_baseAscent {ℓ : ℕ} [Fact ℓ.Prime] (D : DKSData ℓ F H)
    (N : Subgroup (H ≃ₐ[F] H)) (hcN : cmConjAut F H ∈ N) :
    letI : NumberField (IntermediateField.fixedField N) := NumberField.of_intermediateField _
    letI : NumberField.IsTotallyReal (IntermediateField.fixedField N) :=
      isTotallyReal_fixedField N hcN
    letI : IsAbelianGalois (IntermediateField.fixedField N) H := IsAbelianGalois.tower_top F _ H
    DKSData ℓ (IntermediateField.fixedField N) H :=
  letI : NumberField (IntermediateField.fixedField N) := NumberField.of_intermediateField _
  letI : NumberField.IsTotallyReal (IntermediateField.fixedField N) :=
    isTotallyReal_fixedField N hcN
  letI : IsAbelianGalois (IntermediateField.fixedField N) H := IsAbelianGalois.tower_top F _ H
  { hℓ_odd := D.hℓ_odd
    hram := fun u hu Q hQp hQl ↦ by
      have hv_not : (ℓ : 𝓞 F) ∉ (u.under (𝓞 F)).asIdeal := fun hmem ↦ hu <| by
        rw [HeightOneSpectrum.under_asIdeal, Ideal.mem_comap, map_natCast] at hmem
        exact hmem
      have hloF : Q.LiesOver (u.under (𝓞 F)).asIdeal := Ideal.LiesOver.trans Q u.asIdeal _
      exact isUnramifiedAt_tower_top_ringOfIntegers N u Q hQp hQl
        (D.hram (u.under (𝓞 F)) hv_not Q hQp hloF)
    T := primesAboveFinset F (IntermediateField.fixedField N) D.T
    hT_ℓ := fun u hu hmem ↦ by
      rw [mem_primesAboveFinset] at hu
      exact D.hT_ℓ (u.under (𝓞 F)) hu (by
        rw [HeightOneSpectrum.under_asIdeal, Ideal.mem_comap, map_natCast]; exact hmem)
    hT_cond1 := (noRootsOfUnityCongOne_base_ascent D.T).mp D.hT_cond1 }

/-- `Sram(H / H^N)` as a filtered subset of `primesAboveFinset F H^N Sram`. -/
def ramifiedPrimeSet_baseAscent (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (N : Subgroup (H ≃ₐ[F] H)) :
    letI : NumberField (IntermediateField.fixedField N) := NumberField.of_intermediateField _
    Finset (HeightOneSpectrum (𝓞 (IntermediateField.fixedField N))) :=
  open Classical in
  letI : NumberField (IntermediateField.fixedField N) := NumberField.of_intermediateField _
  (primesAboveFinset F (IntermediateField.fixedField N) Sram).filter
    fun u ↦ ¬ Algebra.IsUnramifiedIn (𝓞 H) u.asIdeal

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] [IsAbelianGalois F H] in
theorem isRamifiedPrimeSet_baseAscent {Sram : Finset (HeightOneSpectrum (𝓞 F))}
    (hSram : IsRamifiedPrimeSet F H Sram) (N : Subgroup (H ≃ₐ[F] H)) :
    letI : NumberField (IntermediateField.fixedField N) := NumberField.of_intermediateField _
    IsRamifiedPrimeSet (IntermediateField.fixedField N) H
      (ramifiedPrimeSet_baseAscent Sram N) := by
  classical
  let _ : NumberField (IntermediateField.fixedField N) := NumberField.of_intermediateField _
  intro u
  simp only [ramifiedPrimeSet_baseAscent, Finset.mem_filter, mem_primesAboveFinset,
    and_iff_right_iff_imp]
  intro hramu
  refine (hSram (u.under (𝓞 F))).mpr fun hunrF ↦ hramu fun Q hQp hQl ↦ ?_
  have hloF : Q.LiesOver (u.under (𝓞 F)).asIdeal := Ideal.LiesOver.trans Q u.asIdeal _
  exact isUnramifiedAt_tower_top_ringOfIntegers N u Q hQp hQl (hunrF Q hQp hloF)

end FixedFields

end Lib.BrumerStark.ClassNumber
