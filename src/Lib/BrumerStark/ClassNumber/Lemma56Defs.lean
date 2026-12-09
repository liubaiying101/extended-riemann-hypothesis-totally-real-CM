module

public import Lib.BrumerStark.ClassNumber.ChiComponent
public import Lib.BrumerStark.ClassNumber.Lemma55
public import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Component

/-!
# Definitions for Dasgupta–Kakde Lemma 5.6

* `componentNormCharSet O G G' I χ`: `{α : G →* Oˣ | α|_{G'} = χ ∧ ¬ I ≤ α.ker}`.
* `chiComponentModNormEquivCharGroupRing`: DK Corollary 2.3.
* `primeToEllMapFixedFieldEquiv`: `G' ≃* G'.map π` for `π : Gal(H/F) → Gal(H^I/F)`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct nonZeroDivisors
  IsMulCommutative

namespace Lib.BrumerStark.ClassNumber

/-- The set `Ψ_χ ∩ Ψ_I = {α : G →* Oˣ | α|_{G'} = χ ∧ ¬ I ≤ α.ker}` (DK Cor. 2.3 & Lemma 5.6). -/
def componentNormCharSet (O G : Type) [CommRing O] [CommGroup G]
    (G' I : Subgroup G) (χ : G' →* Oˣ) : Set (G →* Oˣ) :=
  {α | α.comp G'.subtype = χ ∧ ¬ I ≤ α.ker}

/-- **DK Corollary 2.3** (`bs-refs/dk.txt` §2.2, L2054): canonical `O`-algebra isomorphism
`chiComponentModNorm O G G' χ I ≃ₐ[O] (componentNormCharSet O G G' I χ).charGroupRing`. -/
def chiComponentModNormEquivCharGroupRing {O G : Type} [CommRing O] [IsDomain O]
    [CommGroup G] [Finite G] [HasEnoughRootsOfUnity O (Monoid.exponent G)]
    (G' I : Subgroup G) (hG' : IsUnit (Nat.card G' : O)) (χ : G' →* Oˣ) :
    chiComponentModNorm O G G' χ I ≃ₐ[O] (componentNormCharSet O G G' I χ).charGroupRing := by
  letI : Fintype I := Fintype.ofFinite I
  let e := chiComponentEquivCharGroupRing G' hG' χ
  have hmap : Ideal.map e.toRingHom (chiComponentNormIdeal O G G' χ I) =
      Ideal.span {(Set.charGroupRing.proj (componentCharSet O G G' χ)
        (TauCeti.subgroupCharSum (1 : G →* O) I))} := by
    rw [chiComponentNormIdeal, Ideal.map_span, Set.image_singleton]
    congr 2
    have hZ : MonoidAlgebra.mapRingHom G (algebraMap ℤ O)
        (TauCeti.subgroupCharSum (1 : G →* ℤ) I) =
        TauCeti.subgroupCharSum (1 : G →* O) I := by
      classical
      ext g
      simp only [MonoidAlgebra.coeff_mapRingHom, TauCeti.subgroupCharSum_coeff]
      split_ifs <;> simp
    rw [← hZ]
    rfl
  exact (Ideal.quotientEquivAlg _ _ e hmap.symm).trans
    (Set.charGroupRing.componentQuotientSpanNormAlgEquiv G' I hG' χ)

section Lemma56

variable {ℓ : ℕ} [Fact ℓ.Prime]
  (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- Restricting from `H` to `H^I` (`I` an `ℓ`-subgroup) induces an isomorphism `G' ≃* G'.map π`
on any subgroup `G'` of order coprime to `ℓ`. -/
def primeToEllMapFixedFieldEquiv
    (G' : Subgroup (H ≃ₐ[F] H)) (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (I : Subgroup (H ≃ₐ[F] H)) (hI_ell : IsPGroup ℓ I) :
    letI : NumberField (IntermediateField.fixedField I) := NumberField.of_intermediateField _
    letI : IsAbelianGalois F (IntermediateField.fixedField I) := IsAbelianGalois.tower_bot F _ H
    let π := AlgEquiv.restrictNormalHom (F := F) (K₁ := H) (IntermediateField.fixedField I)
    G' ≃* G'.map π :=
  letI : NumberField (IntermediateField.fixedField I) := NumberField.of_intermediateField _
  letI : IsAbelianGalois F (IntermediateField.fixedField I) := IsAbelianGalois.tower_bot F _ H
  let π := AlgEquiv.restrictNormalHom (F := F) (K₁ := H) (IntermediateField.fixedField I)
  MulEquiv.ofBijective (π.subgroupMap G') (by
    refine ⟨fun a b hab ↦ Subtype.ext ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · have hker : a.1 * b.1⁻¹ ∈ I := by
        have hm : a.1 * b.1⁻¹ ∈ π.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
          exact congrArg Subtype.val hab
        rwa [IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField] at hm
      have hmemG' : a.1 * b.1⁻¹ ∈ G' := G'.mul_mem a.2 (G'.inv_mem b.2)
      obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hI_ell) ⟨a.1 * b.1⁻¹, hker⟩
      have hord_G' : Nat.Coprime (orderOf (a.1 * b.1⁻¹)) ℓ := by
        have hdvd : orderOf (⟨a.1 * b.1⁻¹, hmemG'⟩ : G') ∣ Nat.card G' := orderOf_dvd_natCard _
        rw [← Subgroup.orderOf_coe (⟨a.1 * b.1⁻¹, hmemG'⟩ : G')] at hdvd
        exact hG'_coprime.coprime_dvd_left hdvd
      have hord_eq : orderOf (a.1 * b.1⁻¹) = ℓ ^ k := by
        rw [← Subgroup.orderOf_coe (⟨a.1 * b.1⁻¹, hker⟩ : I)] at hk
        exact hk
      have h1 : orderOf (a.1 * b.1⁻¹) = 1 := by
        rw [hord_eq] at hord_G' ⊢
        rcases k with _ | k
        · simp
        · exfalso
          exact (Fact.out : ℓ.Prime).not_dvd_one
            (hord_G'.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self ℓ (Nat.succ_ne_zero k)) dvd_rfl)
      exact eq_of_mul_inv_eq_one (orderOf_eq_one_iff.mp h1)
    · obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨⟨x, hx⟩, rfl⟩)

end Lemma56

end Lib.BrumerStark.ClassNumber
