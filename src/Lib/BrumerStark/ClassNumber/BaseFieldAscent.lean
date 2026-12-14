module

public import Lib.BrumerStark.ClassNumber.FixedField
public import Lib.BrumerStark.ClassNumber.MinusCharDecomp
public import Lib.BrumerStark.ClassNumber.OddCharLValues
public import Lib.BrumerStark.ClassNumber.PerCharBound
public import Lib.BrumerStark.ClassNumber.RayDualAscent
public import Lib.BrumerStark.ClassNumber.RayDualMinusCard
public import Lib.BrumerStark.ClassNumber.SmoothedClassGroup
import Lib.BrumerStark.ClassNumber.PerCharFitting
import Lib.BrumerStark.Core.IndexProduct
import Lib.BrumerStark.Ribet.RingBridge
import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Card

/-!
# Dasgupta–Kakde Lemma 5.3: Ray-Dual Cardinality on a Faithful Odd `χ`-Component

`card_rayDual_chiComponent_eq` (Dasgupta–Kakde (2023), Lemma 5.3): assuming
`FittingInclusionProp`, `#(Cl^T(H)^∨)_R = #(O / (χ_p(Θ_p)))` for `R = O[G]_χ`, assembled from:

* `card_chiComponent_rayDual_baseAscent` (replace `F` by `H_p = H^{G'}`),
* `exists_bridged_dvd_card_rayDual_odd` (eq. (63) for every odd `α` of `Gal(H/H_p)`),
* `prod_card_chiComponent_top_odd_eq_card_minus` and `card_minusGroupRing_tensor_rayDual`
  (eq. (64), algebraic side),
* `prod_card_quotient_bridged_odd` (eq. (64), analytic side via DK Lemma 2.1).

The Artin-formalism and tower helpers are in `ArtinCharSum`, `ArtinLocalEuler`, and
`ArtinFormalism`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.ClassNumber

/-- **Dasgupta–Kakde Lemma 5.3** (Dasgupta–Kakde (2023)): assuming `FittingInclusionProp`,
for every `DKSData ℓ F H`, finite `ℤ_[ℓ]`-DVR `O` with enough `exponent G`-th roots of unity,
prime-to-`ℓ` subgroup `G' ≤ Gal(H/F)`, faithful odd character `χ : G' →* Oˣ`, and integral
Stickelberger element `Θ_p ∈ ℤ[Gal(H / H_p)]` for `(H_p, H, Sram_p, T_p)` where `H_p = H^{G'}`,
we have `#(Cl^T(H)^∨)_R = #(O ⧸ (χ_p(Θ_p)))`.

Proof sketch: `K := H_p` is totally real (`isTotallyReal_fixedField`, `c ∈ G'` by
`Ribet.cmConjAut_mem_G'`), `D_p := dksData_baseAscent D G' _`, `#Gal(H/K) = #G'` is prime to `ℓ`.
Rewrite the left side with `card_chiComponent_rayDual_baseAscent` (`T` unramified by `D.hram`,
`D.hT_ℓ`) as `m(χ_p) := #(O[Gal(H/K)]_{χ_p} ⊗ Cl^{T_p}(H)^∨)`. Fix a bridge `B` for `Gal(H/K)`
(`exists_charBridge`; transport `HasEnoughRootsOfUnity` along `galFixedFieldEquiv`). For each odd
`α`, `exists_bridged_dvd_card_rayDual_odd` gives `y_α` with `#O/(y_α) ∣ m(α)`; by
`prod_card_chiComponent_top_odd_eq_card_minus` + `card_minusGroupRing_tensor_rayDual` and
`prod_card_quotient_bridged_odd`, `∏ #O/(y_α) = ∏ m(α) = (#Cl^{T_p}(H)_ℓ⁻)^d ≠ 0`, so every
divisibility is an equality (`Finset.prod_dvd_prod_of_dvd` + `Nat.eq_of_dvd_of_prod_eq`-style
argument). For `α = χ_p` (odd, faithful), `exists_bridge_charEval_stickelberger` applied to `Θ_p`
(`isRamifiedPrimeSet_baseAscent`) shows `B.toC` of the bridge elements of `y_{χ_p}` and
`χ_p(Θ_p)` agree, so `y_{χ_p} = χ_p(Θ_p)` by `B.toC_injective`. -/
theorem card_rayDual_chiComponent_eq
    {C : BaseFieldClass} (hfit : FittingInclusionFor C)
    {ℓ : ℕ} [Fact ℓ.Prime]
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H] (hC : C.pred F)
    (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (hSram : IsRamifiedPrimeSet F H Sram)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    [HasEnoughRootsOfUnity O (Monoid.exponent (H ≃ₐ[F] H))]
    (G' : Subgroup (H ≃ₐ[F] H)) (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (χ : G' →* Oˣ) (hχ_faithful : Function.Injective χ)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (Θ_p : MonoidAlgebra ℤ (H ≃ₐ[IntermediateField.fixedField G'] H))
    (hΘ_p :
      letI : NumberField (IntermediateField.fixedField G') := NumberField.of_intermediateField _
      letI : IsAbelianGalois (IntermediateField.fixedField G') H := IsAbelianGalois.tower_top F _ H
      IsStickelbergerSharpT (IntermediateField.fixedField G') H
        (ramifiedPrimeSet_baseAscent Sram G') (primesAboveFinset F (IntermediateField.fixedField G') D.T)
        Θ_p) :
    let R := chiComponent O (H ≃ₐ[F] H) G' χ
    let χ_p : (H ≃ₐ[IntermediateField.fixedField G'] H) →* Oˣ :=
      χ.comp (galFixedFieldEquiv G').toMonoidHom
    Nat.card (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] tauCetiRayDualModuleT F H D.T) =
      Nat.card (O ⧸ Ideal.span
        {χ_p.charEval (MonoidAlgebra.mapRingHom _ (algebraMap ℤ O) Θ_p)}) := by
  classical
  let G := H ≃ₐ[F] H
  let H_p := IntermediateField.fixedField G'
  have hcG' : cmConjAut F H ∈ G' := Ribet.cmConjAut_mem_G' D.hℓ_odd hG'_index
  let _ : NumberField H_p := NumberField.of_intermediateField _
  let _ : NumberField.IsTotallyReal H_p := isTotallyReal_fixedField G' hcG'
  let _ : IsAbelianGalois H_p H := IsAbelianGalois.tower_top F _ H
  let D_p := dksData_baseAscent D G' hcG'
  have hSram_p : IsRamifiedPrimeSet H_p H (ramifiedPrimeSet_baseAscent Sram G') :=
    isRamifiedPrimeSet_baseAscent hSram G'
  have hT_unram : ∀ v ∈ D.T, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal :=
    fun v hv ↦ D.hram v (D.hT_ℓ v hv)
  let eGal := galFixedFieldEquiv G'
  let χ_p : (H ≃ₐ[H_p] H) →* Oˣ := χ.comp eGal.toMonoidHom
  have hχ_p_inj : Function.Injective χ_p := hχ_faithful.comp eGal.injective
  have hc_eq : (eGal (cmConjAut H_p H) : G) = cmConjAut F H :=
    AlgEquiv.ext fun _ ↦ rfl
  have hχ_p_odd : χ_p ∈ oddCharacters O (H ≃ₐ[H_p] H) (cmConjAut H_p H) :=
    hχ_odd _ hc_eq
  have hcop_p : Nat.Coprime (Nat.card (H ≃ₐ[H_p] H)) ℓ := by
    rw [Nat.card_congr eGal.toEquiv]
    exact hG'_coprime
  have hexp_dvd : Monoid.exponent (H ≃ₐ[H_p] H) ∣ Monoid.exponent G :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun σ ↦
      eGal.injective <| Subtype.ext <| by
        rw [map_pow, map_one, Subgroup.coe_pow, Subgroup.coe_one]
        exact Monoid.pow_exponent_eq_one (eGal σ : G)
  have _ : HasEnoughRootsOfUnity O (Monoid.exponent (H ≃ₐ[H_p] H)) :=
    HasEnoughRootsOfUnity.of_dvd O hexp_dvd
  obtain ⟨B⟩ := exists_charBridge (ℓ := ℓ) O (H ≃ₐ[H_p] H)
  let _ : Fintype (oddCharacters O (H ≃ₐ[H_p] H) (cmConjAut H_p H)) := Fintype.ofFinite _
  have hex : ∀ α : (H ≃ₐ[H_p] H) →* Oˣ, ∃ y : O,
      α ∈ oddCharacters O (H ≃ₐ[H_p] H) (cmConjAut H_p H) →
        (∃ b : B.baseRing, B.toO b = y ∧
          B.toC b = smoothedLValueT H_p H ∅ D_p.T (B.toComplex α)) ∧
        Nat.card (O ⧸ Ideal.span {y}) ∣
          Nat.card (chiComponent O (H ≃ₐ[H_p] H) ⊤
              (α.comp (⊤ : Subgroup (H ≃ₐ[H_p] H)).subtype) ⊗[MonoidAlgebra ℤ (H ≃ₐ[H_p] H)]
            tauCetiRayDualModuleT H_p H D_p.T) := by
    intro α
    by_cases hα : α ∈ oddCharacters O (H ≃ₐ[H_p] H) (cmConjAut H_p H)
    · obtain ⟨y, hy1, hy2⟩ :=
        exists_bridged_dvd_card_rayDual_odd hfit H_p H (C.mono hC) D_p O B hcop_p α hα
      exact ⟨y, fun _ ↦ ⟨hy1, hy2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hα⟩
  choose y hy using hex
  let a : oddCharacters O (H ≃ₐ[H_p] H) (cmConjAut H_p H) → ℕ :=
    fun α ↦ Nat.card (O ⧸ Ideal.span {y α.1})
  let b : oddCharacters O (H ≃ₐ[H_p] H) (cmConjAut H_p H) → ℕ :=
    fun α ↦ Nat.card (chiComponent O (H ≃ₐ[H_p] H) ⊤
      (α.1.comp (⊤ : Subgroup (H ≃ₐ[H_p] H)).subtype) ⊗[MonoidAlgebra ℤ (H ≃ₐ[H_p] H)]
      tauCetiRayDualModuleT H_p H D_p.T)
  have hdvd : ∀ α, a α ∣ b α := fun α ↦ (hy α.1 α.2).2
  have hprod_eq : ∏ α, a α = ∏ α, b α := by
    rw [prod_card_quotient_bridged_odd H_p H D_p O B y (fun α hα ↦ (hy α hα).1),
      prod_card_chiComponent_top_odd_eq_card_minus D_p.hℓ_odd hcop_p
        (cmConjAut_mul_self H_p H) (cmConjAut_ne_one H_p H) _,
      card_minusGroupRing_tensor_rayDual D_p.hℓ_odd H_p H D_p.T O]
  have hprod_ne0 : ∏ α, b α ≠ 0 := by
    rw [prod_card_chiComponent_top_odd_eq_card_minus D_p.hℓ_odd hcop_p
        (cmConjAut_mul_self H_p H) (cmConjAut_ne_one H_p H) _,
      card_minusGroupRing_tensor_rayDual D_p.hℓ_odd H_p H D_p.T O]
    exact pow_ne_zero _ Nat.card_pos.ne'
  let α₀ : oddCharacters O (H ≃ₐ[H_p] H) (cmConjAut H_p H) := ⟨χ_p, hχ_p_odd⟩
  have heq₀ : a α₀ = b α₀ := by
    have hrest_dvd : ∏ α ∈ Finset.univ.erase α₀, a α ∣ ∏ α ∈ Finset.univ.erase α₀, b α :=
      Finset.prod_dvd_prod_of_dvd _ _ fun α _ ↦ hdvd α
    obtain ⟨k, hk⟩ := hdvd α₀
    obtain ⟨m, hm⟩ := hrest_dvd
    have hmul : a α₀ * ∏ α ∈ Finset.univ.erase α₀, a α =
        b α₀ * ∏ α ∈ Finset.univ.erase α₀, b α := by
      rw [Finset.mul_prod_erase _ _ (Finset.mem_univ α₀),
        Finset.mul_prod_erase _ _ (Finset.mem_univ α₀)]
      exact hprod_eq
    have ha_prod_ne0 : a α₀ * ∏ α ∈ Finset.univ.erase α₀, a α ≠ 0 := by
      rw [hmul, Finset.mul_prod_erase _ _ (Finset.mem_univ α₀)]
      exact hprod_ne0
    rw [hk, hm, show a α₀ * k * ((∏ α ∈ Finset.univ.erase α₀, a α) * m) =
      (a α₀ * ∏ α ∈ Finset.univ.erase α₀, a α) * (k * m) from by ring] at hmul
    have hkm : k * m = 1 :=
      mul_left_cancel₀ ha_prod_ne0 (by rw [mul_one, ← hmul])
    have hk1 : k = 1 := Nat.eq_one_of_mul_eq_one_right hkm
    rw [hk, hk1, mul_one]
  have hT_eq : primesAboveFinset F H_p D.T = D_p.T := by
    ext w
    dsimp only [D_p, dksData_baseAscent]
    rw [mem_primesAboveFinset_iff, mem_primesAboveFinset]
    exact ⟨fun ⟨v, hv, hlo⟩ ↦ (under_eq_iff_liesOver F _ v w).mpr hlo ▸ hv,
      fun hw ↦ ⟨w.under (𝓞 F), hw, (under_eq_iff_liesOver F _ (w.under (𝓞 F)) w).mp rfl⟩⟩
  obtain ⟨b₁, hb₁_O, hb₁_C⟩ := (hy χ_p hχ_p_odd).1
  obtain ⟨b₂, hb₂_O, hb₂_C⟩ := exists_bridge_charEval_stickelberger H_p H
    (ramifiedPrimeSet_baseAscent Sram G') D_p.T hSram_p B χ_p hχ_p_inj Θ_p (hT_eq ▸ hΘ_p)
  have hy_eq : y χ_p = χ_p.charEval (MonoidAlgebra.mapRingHom _ (algebraMap ℤ O) Θ_p) := by
    rw [← hb₁_O, ← hb₂_O, B.toC_injective (hb₁_C.trans hb₂_C.symm)]
  dsimp only
  rw [card_chiComponent_rayDual_baseAscent F H D.T hT_unram O G' χ, hT_eq]
  exact heq₀.symm.trans (by dsimp only [a, α₀]; rw [hy_eq])

end Lib.BrumerStark.ClassNumber
