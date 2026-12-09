module

public import Lib.BrumerStark.Interface.RitterWeissDatum
public import Lib.BrumerStark.RitterWeiss.MinusPlacesLattice
import Lib.BrumerStark.RitterWeiss.MinusPlacesFinite
import Lib.BrumerStark.RitterWeiss.MinusPlacesOrbit
import Lib.BrumerStark.RitterWeiss.MinusRing

/-!
# Minus-Part Decomposition of `X_{H,Σ}` (DK §6.2, eq. (83))

Establishes the canonical `R`-linear decomposition
`R ⊗_{ℤ[G]} X_{H,Σ} ≃ ⨁_{v ∈ S} R / (g - 1 : g ∈ G_{w_v})` over `R = ℤ_ℓ[G]⁻` for an odd prime
`ℓ`, sending `xbar_v = ½(w_v - c·w_v)` to the generator `1` in the `v`-summand.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative Pointwise

namespace Lib.BrumerStark.RitterWeiss

variable (ℓ : ℕ) [Fact ℓ.Prime]
  (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- Canonical `R`-linear decomposition `R ⊗_{ℤ[G]} X_{H,Σ} ≃ ⨁_{v ∈ S} R / (g - 1 : g ∈ G_{w_v})`
sending `xbar_v = ½(w_v - c·w_v)` to the generator `1` in the `v`-summand (DK §6.2, eq. (83)). -/
theorem exists_degreeZeroPlaces_baseChange_equiv (hℓ_odd : ℓ ≠ 2)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    ∃ e : (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
        degreeZeroPlacesModule F H Finset.univ S) ≃ₗ[ellMinusGroupRing F H ℓ]
        (∀ v : S, placeQuotientModule ℓ F H (wFin v.1).1),
      ∀ (v : S) (xw : degreeZeroPlacesModule F H Finset.univ S),
        IsPlaceDiff F H Finset.univ S (cmConjAut F H)
          ⟨(wFin v.1).1, (HeightOneSpectrum.mem_primesAbove_iff (𝓞 F) (𝓞 H) (S : Set _)
            (wFin v.1).1).2 (by
              have h : (wFin v.1).1.under (𝓞 F) = v.1 := HeightOneSpectrum.ext (wFin v.1).2.over.symm
              rw [h]
              exact Finset.mem_coe.mpr v.2)⟩ xw →
        ∀ xbar : ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
            degreeZeroPlacesModule F H Finset.univ S,
          (2 : ellMinusGroupRing F H ℓ) • xbar = (1 : ellMinusGroupRing F H ℓ) ⊗ₜ xw →
          e xbar v = Ideal.Quotient.mk (decompAugIdeal ℓ F H (wFin v.1).1) 1 ∧
            ∀ v' : S, v' ≠ v → e xbar v' = 0 := by
  obtain ⟨e₁, he₁⟩ := baseChange_degreeZero_equiv_placeLattice ℓ F H hℓ_odd S
  obtain ⟨e₂, he₂⟩ := baseChange_placeLattice_equiv_fin ℓ F H hℓ_odd S
  obtain ⟨e₃, he₃⟩ := baseChange_finPlaces_equiv_pi ℓ F H S wFin
  refine ⟨e₁.trans (e₂.trans e₃), fun v xw hxw xbar hxbar ↦ ?_⟩
  let w_v : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))) :=
    ⟨(wFin v.1).1, (HeightOneSpectrum.mem_primesAbove_iff (𝓞 F) (𝓞 H) (S : Set _)
      (wFin v.1).1).2 (by
        have h : (wFin v.1).1.under (𝓞 F) = v.1 := HeightOneSpectrum.ext (wFin v.1).2.over.symm
        rw [h]; exact Finset.mem_coe.mpr v.2)⟩
  have h1 : (2 : ellMinusGroupRing F H ℓ) • e₂ (e₁ xbar) =
      (2 : ellMinusGroupRing F H ℓ) • ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ
        ((Representation.ofMulAction ℤ (H ≃ₐ[F] H)
          ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
            (S : Set (HeightOneSpectrum (𝓞 F))))).asModuleEquiv.symm
              (MonoidAlgebra.single w_v (1 : ℤ)))) := by
    rw [← map_smul, ← map_smul, hxbar, he₁ xw]
    change ((TauCeti.augmentationSubrepresentation ℤ (H ≃ₐ[F] H)
        (PlacesAbove F H Finset.univ S)).toRepresentation.asModuleEquiv xw :
          MonoidAlgebra ℤ (PlacesAbove F H Finset.univ S)) =
      MonoidAlgebra.single (Sum.inr w_v : PlacesAbove F H Finset.univ S) (1 : ℤ) -
        MonoidAlgebra.single (cmConjAut F H • (Sum.inr w_v : PlacesAbove F H Finset.univ S)) (1 : ℤ)
      at hxw
    have hc_sum : cmConjAut F H • (Sum.inr w_v : PlacesAbove F H Finset.univ S) =
        Sum.inr (cmConjAut F H • w_v) := rfl
    rw [hxw, hc_sum, map_sub, TensorProduct.tmul_sub, map_sub, he₂ w_v,
      he₂ (cmConjAut F H • w_v), ← smul_single_asModuleEquiv_symm,
      ← TensorProduct.smul_tmul, Algebra.smul_def, algebraMap_cmConjAut_ellMinusGroupRing,
      neg_mul, one_mul, TensorProduct.neg_tmul, sub_neg_eq_add, two_smul]
  have h2 := eq_of_two_smul_eq ℓ F H hℓ_odd h1
  simpa [LinearEquiv.trans_apply, h2] using he₃ v w_v rfl

end Lib.BrumerStark.RitterWeiss
