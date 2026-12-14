module

public import Lib.BrumerStark.ClassNumber.CharBridge
public import Lib.BrumerStark.ClassNumber.PerCharFitting
public import Lib.BrumerStark.ClassNumber.PrimeToEllDescent
public import Lib.BrumerStark.Statement.OddTarget
import Lib.BrumerStark.ClassNumber.ArtinFormalism
import Lib.BrumerStark.ClassNumber.FixedField
import Lib.BrumerStark.ClassNumber.PadicDVR
import Lib.BrumerStark.ClassNumber.StickelbergerIntegral
import Lib.BrumerStark.Core.LValueUnique
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Per-Character Bound for Every Odd Character (DK Lemma 5.3, eq. (63))

For a CM abelian extension `H / K` of degree prime to `ℓ` and any odd character
`α : Gal(H/K) →* Oˣ`, passes to `H_α = H^{ker α}` where `α` descends to a faithful odd character,
applies `card_quotient_charEval_dvd_card_rayDual`, and ascends back via Lemma 5.2
(`card_chiComponent_rayDual_intermediate_eq`, Dasgupta–Kakde (2023), Lemma 5.3, eq. (63)):
`#O / (L_{∅,T}(H/K, α, 0)) ∣ #(Cl^T(H)^∨ ⊗ O_α)`.

* `smoothedLValueT_intermediate_eq`: inflation invariance of `L_{S,T}(·, 0)`.
* `exists_bridged_dvd_card_rayDual_odd`: the divisibility bound, with `L_{∅,T}(H/K, α, 0)` realized
  in `O` through a `CharBridge`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.ClassNumber

/-- Inflation invariance of smoothed `L`-values: for `K ⊆ E ⊆ H` and `ρ : Gal(E/K) →* ℂˣ`,
`L_{S,T}(E/K, ρ, 0) = L_{S,T}(H/K, ρ ∘ res, 0)`.

Proof sketch: identical to the `hhecke`/`hL` steps inside
`isStickelbergerSharpT_mapDomain_restrictNormal` (`galCharToHecke K E ρ = galCharToHecke K H (ρ ∘ res)`
via `TauCeti.ClassFieldTheory.algEquivRestrictNormalHom_ideleClassArtinMap`). -/
theorem smoothedLValueT_intermediate_eq
    (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H] [Algebra K H]
    [IsAbelianGalois K H] (E : IntermediateField K H)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) (ρ : (E ≃ₐ[K] E) →* ℂˣ) :
    letI : NumberField E := NumberField.of_intermediateField E
    letI : IsAbelianGalois K E := IsAbelianGalois.tower_bot K E H
    smoothedLValueT K E S T ρ =
      smoothedLValueT K H S T (ρ.comp (AlgEquiv.restrictNormalHom (F := K) (K₁ := H) E)) := by
  classical
  let _ : NumberField E := NumberField.of_intermediateField E
  let _ : IsAbelianGalois K E := IsAbelianGalois.tower_bot K E H
  let π := AlgEquiv.restrictNormalHom (F := K) (K₁ := H) E
  let ρH : (H ≃ₐ[K] H) →* ℂˣ := ρ.comp π
  have hhecke : galCharToHecke K E ρ = galCharToHecke K H ρH := by
    ext c
    change (ρ (ideleClassArtinMap K E c) : ℂ) = (ρ (π (ideleClassArtinMap K H c)) : ℂ)
    rw [TauCeti.ClassFieldTheory.algEquivRestrictNormalHom_ideleClassArtinMap]
  unfold smoothedLValueT
  have key : ∀ (χ₁ χ₂ : NumberField.HeckeCharacter (𝓞 K) K)
      (h₁ : HeckeCharacterIsFiniteOrder χ₁) (h₂ : HeckeCharacterIsFiniteOrder χ₂),
      χ₁ = χ₂ →
      New.Tower.heckeLContinued χ₁ h₁ 0 *
        (∏ v ∈ S, ((1 : ℂ) - if χ₁.IsUnramifiedAt v then χ₁.localValue v else 0)) *
        (∏ v ∈ T, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) *
          if χ₁.IsUnramifiedAt v then χ₁.localValue v else 0)) =
      New.Tower.heckeLContinued χ₂ h₂ 0 *
        (∏ v ∈ S, ((1 : ℂ) - if χ₂.IsUnramifiedAt v then χ₂.localValue v else 0)) *
        (∏ v ∈ T, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) *
          if χ₂.IsUnramifiedAt v then χ₂.localValue v else 0)) := by
    rintro χ _ h₁ h₂ rfl; rfl
  exact key _ _ _ _ hhecke

private lemma charEval_comp_mapRingHom {R G₁ G₂ : Type*} [CommRing R] [CommGroup G₁] [CommGroup G₂]
    (π : G₁ →* G₂) (ψ : G₂ →* Rˣ) (Θ : MonoidAlgebra ℤ G₁) :
    (ψ.comp π).charEval (MonoidAlgebra.mapRingHom G₁ (algebraMap ℤ R) Θ) =
      ψ.charEval (MonoidAlgebra.mapRingHom G₂ (algebraMap ℤ R) (MonoidAlgebra.mapDomainRingHom ℤ π Θ)) := by
  induction Θ using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g z =>
    simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      MonoidAlgebra.mapRingHom_single, MonoidHom.charEval]

private lemma mapDomainRingHom_int_surjective {G₁ G₂ : Type*} [CommGroup G₁] [CommGroup G₂]
    (π : G₁ →* G₂) (hπ : Function.Surjective π) :
    Function.Surjective (MonoidAlgebra.mapDomainRingHom ℤ π) := by
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', map_add _ _ _⟩
  | single g z =>
    obtain ⟨σ, rfl⟩ := hπ g
    exact ⟨MonoidAlgebra.single σ z, by
      simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]⟩

/-- **DK eq. (63)** for an arbitrary odd `α`: there is `y ∈ O` realizing `L_{∅,T}(H/K, α, 0)`
through the bridge `B` with `#O / (y) ∣ #(O[G]_α ⊗_{ℤ[G]} Cl^T(H)^∨)`.

Proof sketch: `E := IntermediateField.fixedField α.ker`; `cmConjAut K H ∉ α.ker` (`hα_odd`, `-1 ≠ 1`
as `ℓ` odd), so `E` is CM (`isCMField_fixedField`), `D_E := dksData_fixedField D α.ker _`
(same `T`), `Sram_E := ramifiedPrimeSet_fixedField Sram α.ker` for any `Sram` with
`IsRamifiedPrimeSet K H Sram`, and `Θ_E` from `exists_stickelbergerSharpT`. Let
`β : Gal(E/K) →* Oˣ` with `β ∘ res = α` (`MonoidHom.liftOfSurjective`, kernel of `res` is
`α.ker` by `IntermediateField.fixingSubgroup_fixedField`); `β` is injective, odd
(`restrictNormal_cmConjAut_fixedField`), `[E : K] ∣ [H : K]` is prime to `ℓ`, and
`HasEnoughRootsOfUnity O (exponent Gal(E/K))` follows from `exponent ∣ exponent`. Apply
`card_quotient_charEval_dvd_card_rayDual` to `(K, E, β, Θ_E)` and
`card_chiComponent_rayDual_intermediate_eq` to `(K, H, E, β)`. For the bridge, pick a preimage
`Θ' ∈ ℤ[Gal(H/K)]` of `Θ_E` under `mapDomainRingHom res` (surjective), set
`b := (B.liftChar α).charEval Θ'`; then `B.toO b = β(Θ_E)` and
`B.toC b = (B.toComplex α)(Θ') = L_{Sram_E,T}(E/K, ρ, 0) = L_{∅,T}(E/K, ρ, 0) = L_{∅,T}(H/K, B.toComplex α, 0)`
with `ρ ∘ res = B.toComplex α` (`CharBridge.ker_toComplex`),
`smoothedLValueT_baseAscent_ramified_eq_empty` and `smoothedLValueT_intermediate_eq`. -/
theorem exists_bridged_dvd_card_rayDual_odd
    {C : BaseFieldClass} (hfit : FittingInclusionFor C) {ℓ : ℕ} [Fact ℓ.Prime]
    (K H : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra K H] [IsAbelianGalois K H]
    (hC : C.pred K) (D : DKSData ℓ K H)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    [HasEnoughRootsOfUnity O (Monoid.exponent (H ≃ₐ[K] H))]
    (B : CharBridge O (H ≃ₐ[K] H))
    (hcop : Nat.Coprime (Nat.card (H ≃ₐ[K] H)) ℓ)
    (α : (H ≃ₐ[K] H) →* Oˣ) (hα_odd : α (cmConjAut K H) = -1) :
    ∃ y : O, (∃ b : B.baseRing, B.toO b = y ∧
        B.toC b = smoothedLValueT K H ∅ D.T (B.toComplex α)) ∧
      Nat.card (O ⧸ Ideal.span {y}) ∣
        Nat.card (chiComponent O (H ≃ₐ[K] H) ⊤ (α.comp (⊤ : Subgroup (H ≃ₐ[K] H)).subtype) ⊗[MonoidAlgebra ℤ (H ≃ₐ[K] H)]
          tauCetiRayDualModuleT K H D.T) := by
  classical
  have : CharZero O := charZero_of_isDVR_padicInt ℓ O
  have hcN : cmConjAut K H ∉ α.ker := fun hmem ↦ by
    rw [MonoidHom.mem_ker, hα_odd] at hmem
    have h1 : (-1 : O) = 1 := congrArg Units.val hmem
    exact two_ne_zero (by linear_combination -h1 : (2 : O) = 0)
  let E : IntermediateField K H := IntermediateField.fixedField α.ker
  let _ : NumberField E := NumberField.of_intermediateField E
  let _ : IsAbelianGalois K E := IsAbelianGalois.tower_bot K E H
  let _ : NumberField.IsCMField E := isCMField_fixedField α.ker hcN
  let res : (H ≃ₐ[K] H) →* (E ≃ₐ[K] E) := AlgEquiv.restrictNormalHom (F := K) (K₁ := H) E
  have hres_surj : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective H
  have hres_ker : res.ker = α.ker := by
    rw [IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
  let D_E := dksData_fixedField D α.ker hcN
  let Sram_H : Finset (HeightOneSpectrum (𝓞 K)) :=
    (Ideal.finite_factors (show Ideal.span {(ℓ : 𝓞 K)} ≠ ⊥ by
      rw [Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
      exact (Fact.out : ℓ.Prime).ne_zero)).toFinset.filter
      fun v ↦ ¬ Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal
  have hSram_H : IsRamifiedPrimeSet K H Sram_H := fun v ↦ by
    simp only [Sram_H, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    by_contra hv
    exact h (D.hram v hv)
  let Sram_E := ramifiedPrimeSet_fixedField Sram_H α.ker
  have hSram_E : IsRamifiedPrimeSet K E Sram_E := isRamifiedPrimeSet_fixedField hSram_H α.ker
  obtain ⟨Θ_E, hΘ_E⟩ := exists_stickelbergerSharpT K E Sram_E D_E.T
    (fun v hv ↦ not_not.mp ((hSram_E v).not.mp hv))
    (Finset.disjoint_left.mpr fun v hvS hvT ↦ (hSram_E v).mp hvS (D_E.hram v (D_E.hT_ℓ v hvT)))
    D_E.hT_cond1
  let β : (E ≃ₐ[K] E) →* Oˣ := res.liftOfSurjective hres_surj ⟨α, hres_ker.le⟩
  have hβ_comp : β.comp res = α :=
    res.liftOfRightInverse_comp _ (Function.rightInverse_surjInv hres_surj) ⟨α, hres_ker.le⟩
  have hβ_inj : Function.Injective β := (injective_iff_map_eq_one β).mpr fun x hx ↦ by
    obtain ⟨σ, rfl⟩ := hres_surj x
    have hασ : σ ∈ α.ker := by
      rw [MonoidHom.mem_ker, ← hβ_comp, MonoidHom.comp_apply, hx]
    rw [← hres_ker, MonoidHom.mem_ker] at hασ
    exact hασ
  have hβ_odd : β (cmConjAut K E) = -1 := by
    rw [← restrictNormal_cmConjAut_fixedField α.ker hcN]
    change (β.comp res) (cmConjAut K H) = -1
    rw [hβ_comp, hα_odd]
  have hcop_E : Nat.Coprime (Nat.card (E ≃ₐ[K] E)) ℓ := hcop.coprime_dvd_left <| by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective res hres_surj).toEquiv]
    exact ⟨Nat.card res.ker, (Subgroup.card_mul_index res.ker).symm.trans (mul_comm _ _)⟩
  have : HasEnoughRootsOfUnity O (Monoid.exponent (E ≃ₐ[K] E)) :=
    HasEnoughRootsOfUnity.of_dvd O <| Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun x ↦ by
      obtain ⟨g, rfl⟩ := hres_surj x
      rw [← map_pow, Monoid.pow_exponent_eq_one, map_one]
  have hdvd_E := card_quotient_charEval_dvd_card_rayDual hfit K E hC D_E Sram_E hSram_E O
    hcop_E β hβ_inj hβ_odd Θ_E hΘ_E
  have heq_card := card_chiComponent_rayDual_intermediate_eq K H D.T
    (fun v hv ↦ D.hram v (D.hT_ℓ v hv)) O hcop E β
  dsimp only at heq_card
  rw [hβ_comp] at heq_card
  have hDT : D_E.T = D.T := rfl
  rw [hDT, heq_card] at hdvd_E
  obtain ⟨Θ', hΘ'⟩ := mapDomainRingHom_int_surjective res hres_surj Θ_E
  let b : B.baseRing :=
    (B.liftChar α).charEval (MonoidAlgebra.mapRingHom _ (algebraMap ℤ B.baseRing) Θ')
  let y : O := β.charEval (MonoidAlgebra.mapRingHom _ (algebraMap ℤ O) Θ_E)
  refine ⟨y, ⟨b, ?_, ?_⟩, hdvd_E⟩
  · rw [B.toO_charEval, ← hβ_comp, charEval_comp_mapRingHom, hΘ']
  · let ρ : (E ≃ₐ[K] E) →* ℂˣ :=
      res.liftOfSurjective hres_surj ⟨B.toComplex α, (hres_ker.trans (B.ker_toComplex α).symm).le⟩
    have hρ_comp : ρ.comp res = B.toComplex α :=
      res.liftOfRightInverse_comp _ (Function.rightInverse_surjInv hres_surj)
        ⟨B.toComplex α, (hres_ker.trans (B.ker_toComplex α).symm).le⟩
    have hρ_inj : Function.Injective ρ := (injective_iff_map_eq_one ρ).mpr fun x hx ↦ by
      obtain ⟨σ, rfl⟩ := hres_surj x
      have hσ : σ ∈ (B.toComplex α).ker := by
        rw [MonoidHom.mem_ker, ← hρ_comp, MonoidHom.comp_apply, hx]
      rw [B.ker_toComplex, ← hres_ker, MonoidHom.mem_ker] at hσ
      exact hσ
    rw [B.toC_charEval, ← hρ_comp, charEval_comp_mapRingHom, hΘ',
      show algebraMap ℤ ℂ = Int.castRingHom ℂ from RingHom.ext_int _ _,
      charEval_intCast_eq_sum, hΘ_E ρ,
      smoothedLValueT_baseAscent_ramified_eq_empty K E Sram_E D_E.T hSram_E hρ_inj, hDT,
      smoothedLValueT_intermediate_eq K H E ∅ D.T ρ]

end Lib.BrumerStark.ClassNumber
