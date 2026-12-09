module

public import Lib.BrumerStark.Galois.ArtinRecipChar
public import Lib.BrumerStark.Interface.OrdinaryHilbertGaloisRepDatum
public import Lib.ClassField.Global.Chebotarev
public import Lib.HilbertModularForms.Analytic.Adelic
public import Lib.HilbertModularForms.Eisenstein.QExpData
import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# `p`-Adic Embeddings and Chebotarev Determinant Power

Shared algebraic and Chebotarev lemmas for `Irreducibility` and `RibetWrench`:
* `nonempty_complex_ringEquiv_padicAlgCl`: existence of `ℂ ≃+* PadicAlgCl ℓ`.
* `exists_padicAlgCl_hom_of_finite_padicInt`: `ℤ_[ℓ]`-linear embedding `O' ↪ PadicAlgCl ℓ`.
* `det_pow_eq_cyclotomic`: by `New.chebotarev`, `det(ρ g) ^ M_ψ = ε_ℓ(g) ^ ((k - 1) * M_ψ)` for all
  `g ∈ Gal(New.Ω/F)`, where `M_ψ = Nat.card (NarrowRayClassGroup 𝔫)`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertModularForms
  TauCeti.GlobalNumberFields
open scoped NumberField Matrix nonZeroDivisors

namespace Lib.BrumerStark.Galois

/-- Existence of a ring isomorphism `ℂ ≃+* PadicAlgCl ℓ`. -/
lemma nonempty_complex_ringEquiv_padicAlgCl (ℓ : ℕ) [Fact ℓ.Prime] :
    Nonempty (ℂ ≃+* PadicAlgCl ℓ) := by
  obtain ⟨eC⟩ := nonempty_algClosure_fractionRing_ringEquiv_complex (p := ℓ) ℤ_[ℓ]
  let eFrac : FractionRing ℤ_[ℓ] ≃+* ℚ_[ℓ] :=
    (IsLocalization.algEquiv (ℤ_[ℓ])⁰ (FractionRing ℤ_[ℓ]) ℚ_[ℓ]).toRingEquiv
  let eAlg : AlgebraicClosure (FractionRing ℤ_[ℓ]) ≃+* PadicAlgCl ℓ :=
    IsAlgClosure.equivOfEquiv (AlgebraicClosure (FractionRing ℤ_[ℓ])) (PadicAlgCl ℓ) eFrac
  exact ⟨eC.symm.trans eAlg⟩

/-- Any finite `ℤ_[ℓ]`-DVR `O'` admits an injective ring homomorphism `j : O' →+* PadicAlgCl ℓ`
compatible with `algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)`. -/
lemma exists_padicAlgCl_hom_of_finite_padicInt (ℓ : ℕ) [Fact ℓ.Prime] (O' : Type)
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] :
    ∃ j : O' →+* PadicAlgCl ℓ, Function.Injective j ∧
      ∀ x : ℤ_[ℓ], j (algebraMap ℤ_[ℓ] O' x) = algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) x := by
  have hinj : Function.Injective (algebraMap ℤ_[ℓ] O') :=
    Lib.BrumerStark.Ribet.algebraMap_padicInt_injective_of_dvr
  let fQ : ℚ_[ℓ] →+* FractionRing O' :=
    IsLocalization.lift (M := (ℤ_[ℓ])⁰) (S := ℚ_[ℓ])
      (g := (algebraMap O' (FractionRing O')).comp (algebraMap ℤ_[ℓ] O')) fun r ↦
        isUnit_iff_ne_zero.mpr fun h0 ↦ nonZeroDivisors.ne_zero r.2 <|
          hinj <| IsFractionRing.injective O' (FractionRing O') (by simpa using h0)
  let _ : Algebra ℚ_[ℓ] (FractionRing O') := fQ.toAlgebra
  have htower : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] (FractionRing O') :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change algebraMap O' (FractionRing O') (algebraMap ℤ_[ℓ] O' r) = fQ (algebraMap ℤ_[ℓ] ℚ_[ℓ] r)
      exact (IsLocalization.lift_eq (M := (ℤ_[ℓ])⁰) (S := ℚ_[ℓ])
        (g := (algebraMap O' (FractionRing O')).comp (algebraMap ℤ_[ℓ] O')) _ r).symm
  have hAlg : Algebra.IsAlgebraic ℚ_[ℓ] (FractionRing O') := by
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O') z
    have hInt : ∀ c : O', IsIntegral ℚ_[ℓ] (algebraMap O' (FractionRing O') c) := fun c ↦ by
      obtain ⟨P, hPm, hPe⟩ := Algebra.IsIntegral.isIntegral (R := ℤ_[ℓ]) c
      refine ⟨P.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]), hPm.map _, ?_⟩
      rw [Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq ℤ_[ℓ] ℚ_[ℓ] (FractionRing O'),
        IsScalarTower.algebraMap_eq ℤ_[ℓ] O' (FractionRing O')]
      change Polynomial.eval₂ ((algebraMap O' (FractionRing O')).comp (algebraMap ℤ_[ℓ] O')) _ P = 0
      rw [← Polynomial.hom_eval₂ P (algebraMap ℤ_[ℓ] O') (algebraMap O' (FractionRing O')) c, hPe, map_zero]
    rw [div_eq_mul_inv, isAlgebraic_iff_isIntegral]
    exact (hInt a).mul (isAlgebraic_iff_isIntegral.mp (IsAlgebraic.inv_iff.mpr (hInt b).isAlgebraic))
  let e : FractionRing O' →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ := IsAlgClosed.lift
  refine ⟨e.toRingHom.comp (algebraMap O' (FractionRing O')),
    e.injective.comp (IsFractionRing.injective O' (FractionRing O')), fun x ↦ ?_⟩
  change e (algebraMap O' (FractionRing O') (algebraMap ℤ_[ℓ] O' x)) = _
  rw [← IsScalarTower.algebraMap_apply ℤ_[ℓ] O' (FractionRing O'),
    IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (FractionRing O'), e.commutes,
    ← IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)]

/-- Global determinant-power identity via Chebotarev: raising `det ρ` to `M_ψ = #NarrowRayClassGroup 𝔫`
kills the finite-order nebentypus `ψ`, yielding `det(ρ g) ^ M_ψ = ε_ℓ(g) ^ ((k - 1) * M_ψ)` for all
`g ∈ Gal(New.Ω/F)`. -/
theorem det_pow_eq_cyclotomic {ℓ : ℕ} [Fact ℓ.Prime] {F O' : Type} [Field F] [NumberField F]
    [Algebra F New.Ω] [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    {k : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {ψ : NarrowRayClassGroup 𝔫 →* O'ˣ}
    {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'} (hcont : IsAdicContinuousRep ρ)
    (hdet : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
      ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
        ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
          (ρ σ : Matrix (Fin 2) (Fin 2) O').det =
            charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1)) :
    let M : ℕ := Nat.card (NarrowRayClassGroup 𝔫)
    0 < M ∧ ∀ g : Gal(New.Ω/F),
      (ρ g : Matrix (Fin 2) (Fin 2) O').det ^ M =
        algebraMap ℤ_[ℓ] O' ((New.cyclotomicChar New.Ω ℓ g : ℤ_[ℓ]) ^ ((k - 1) * M)) := by
  classical
  let M : ℕ := Nat.card (NarrowRayClassGroup 𝔫)
  have hM_pos : 0 < M := Nat.card_pos
  refine ⟨hM_pos, fun g ↦ ?_⟩
  rw [← sub_eq_zero]
  refine (inferInstance : IsHausdorff (IsLocalRing.maximalIdeal O') O').haus _ fun n ↦ ?_
  rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]
  let Ucyc : Set Gal(New.Ω/F) :=
    {h | (New.cyclotomicChar New.Ω ℓ h : ℤ_[ℓ]) - 1 ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ n}}
  have hUcyc_open : IsOpen Ucyc := by
    have hEq : Ucyc = (fun h : Gal(New.Ω/F) ↦ (New.cyclotomicChar New.Ω ℓ h : ℤ_[ℓ]) - 1) ⁻¹'
        Metric.closedBall (0 : ℤ_[ℓ]) ((ℓ : ℝ) ^ (-(n : ℤ))) := by
      ext h
      change ((New.cyclotomicChar New.Ω ℓ h : ℤ_[ℓ]) - 1 ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ n}) ↔ _
      rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
        PadicInt.norm_le_pow_iff_mem_span_pow]
    rw [hEq]
    exact (IsUltrametricDist.isOpen_closedBall (0 : ℤ_[ℓ])
      (zpow_pos (Nat.cast_pos.mpr (Fact.out : ℓ.Prime).pos) _).ne').preimage
      ((Units.continuous_val.comp (New.continuous_cyclotomicChar ℓ)).sub continuous_const)
  let U : Set Gal(New.Ω/F) :=
    {h | ∀ i j : Fin 2, (ρ h : Matrix (Fin 2) (Fin 2) O') i j -
      (1 : Matrix (Fin 2) (Fin 2) O') i j ∈ IsLocalRing.maximalIdeal O' ^ n} ∩ Ucyc
  have hU_open : IsOpen U := (hcont n).inter hUcyc_open
  have hS_fin : ({v : New.FinPlace F | v.asIdeal ∣ 𝔫.1} ∪ {v : New.FinPlace F | (ℓ : 𝓞 F) ∈ v.asIdeal}).Finite :=
    (Ideal.finite_factors (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)).union
      (New.finite_natCast_mem (K := F) ℓ)
  have hW_open : IsOpen ((fun h ↦ g * h) '' U) := (Homeomorph.mulLeft g).isOpenMap U hU_open
  have hW_ne : ((fun h ↦ g * h) '' U).Nonempty :=
    ⟨g, 1, ⟨fun _ _ ↦ by rw [map_one, Units.val_one, sub_self]; exact zero_mem _, by simp [Ucyc]⟩,
      mul_one g⟩
  obtain ⟨v, hvS, -, A, hA, σ, hσW, hσ_frob, -⟩ := New.chebotarev hW_open hW_ne hS_fin
  obtain ⟨h, ⟨hρh, hcyh⟩, hgh⟩ := hσW
  have hv𝔫 : ¬ v.asIdeal ∣ 𝔫.1 := fun hd ↦ hvS (Or.inl hd)
  have hvℓ : (ℓ : 𝓞 F) ∉ v.asIdeal := fun hm ↦ hvS (Or.inr hm)
  have hψ_pow : charOnIdeal ψ v.asIdeal ^ M = 1 := by
    have hcop : v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := by
      rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
      refine ⟨v.ne_bot, ?_⟩
      change v.asIdeal ⊔ 𝔫.1 = ⊤
      by_contra hne
      exact hv𝔫 (Ideal.dvd_iff_le.mpr (le_sup_right.trans (v.isMaximal.eq_of_le hne le_sup_left).ge))
    have hch : charOnIdeal ψ v.asIdeal = (ψ (idealClass (narrowRayModulus 𝔫) ⟨v.asIdeal, hcop⟩) : O') := by
      simp [charOnIdeal, hcop]
    rw [hch]
    let _ : Fintype (NarrowRayClassGroup 𝔫) := Fintype.ofFinite _
    have hcard : Fintype.card (NarrowRayClassGroup 𝔫) = M := Nat.card_eq_fintype_card.symm
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← hcard, pow_card_eq_one, map_one, Units.val_one]
  have hAℓ : A.valuation (ℓ : New.Ω) = 1 := by
    have hle : A.valuation (ℓ : New.Ω) ≤ 1 := by
      rw [A.valuation_le_one_iff]
      simp
    refine le_antisymm hle (le_of_not_gt fun hlt ↦ hvℓ ?_)
    exact (hA (ℓ : 𝓞 F)).mp (by simpa using hlt)
  have hσ_eq : (ρ σ : Matrix (Fin 2) (Fin 2) O').det ^ M =
      algebraMap ℤ_[ℓ] O' ((New.cyclotomicChar New.Ω ℓ σ : ℤ_[ℓ]) ^ ((k - 1) * M)) := by
    rw [hdet v hv𝔫 hvℓ A hA σ hσ_frob, mul_pow, hψ_pow, one_mul, ← pow_mul,
      hσ_frob.cyclotomicChar_eq ℓ hAℓ, map_pow, map_natCast]
  have hdet_h : (ρ h : Matrix (Fin 2) (Fin 2) O').det - 1 ∈ IsLocalRing.maximalIdeal O' ^ n := by
    let π := Ideal.Quotient.mk (IsLocalRing.maximalIdeal O' ^ n)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, Matrix.det_fin_two, map_sub, map_mul,
      map_mul]
    have hm (i j : Fin 2) : π ((ρ h : Matrix (Fin 2) (Fin 2) O') i j) =
        π ((1 : Matrix (Fin 2) (Fin 2) O') i j) := Ideal.Quotient.eq.mpr (hρh i j)
    rw [hm 0 0, hm 1 1, hm 0 1, hm 1 0]; simp
  have hdet_diff : (ρ g : Matrix (Fin 2) (Fin 2) O').det ^ M -
      (ρ σ : Matrix (Fin 2) (Fin 2) O').det ^ M ∈ IsLocalRing.maximalIdeal O' ^ n := by
    rw [← hgh, map_mul, Units.val_mul, Matrix.det_mul, mul_pow]
    have hfac : (ρ g : Matrix (Fin 2) (Fin 2) O').det ^ M -
        (ρ g : Matrix (Fin 2) (Fin 2) O').det ^ M * (ρ h : Matrix (Fin 2) (Fin 2) O').det ^ M =
        (ρ g : Matrix (Fin 2) (Fin 2) O').det ^ M * (1 - (ρ h : Matrix (Fin 2) (Fin 2) O').det ^ M) := by ring
    rw [hfac]; refine Ideal.mul_mem_left _ _ ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_pow,
      Ideal.Quotient.eq.mpr hdet_h, map_one, one_pow, sub_self]
  have hcyc_h : algebraMap ℤ_[ℓ] O' ((New.cyclotomicChar New.Ω ℓ h : ℤ_[ℓ]) - 1) ∈
      IsLocalRing.maximalIdeal O' ^ n := by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hcyh
    rw [hq, map_mul, map_pow, map_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (ell_mem_maximalIdeal_of_finite_padicInt ℓ O') n)
  have hcyc_diff : algebraMap ℤ_[ℓ] O' ((New.cyclotomicChar New.Ω ℓ σ : ℤ_[ℓ]) ^ ((k - 1) * M)) -
      algebraMap ℤ_[ℓ] O' ((New.cyclotomicChar New.Ω ℓ g : ℤ_[ℓ]) ^ ((k - 1) * M)) ∈
      IsLocalRing.maximalIdeal O' ^ n := by
    rw [← hgh, map_mul, Units.val_mul, mul_pow, map_mul]
    have hfac : algebraMap ℤ_[ℓ] O' ((New.cyclotomicChar New.Ω ℓ g : ℤ_[ℓ]) ^ ((k - 1) * M)) *
          algebraMap ℤ_[ℓ] O' ((New.cyclotomicChar New.Ω ℓ h : ℤ_[ℓ]) ^ ((k - 1) * M)) -
        algebraMap ℤ_[ℓ] O' ((New.cyclotomicChar New.Ω ℓ g : ℤ_[ℓ]) ^ ((k - 1) * M)) =
        algebraMap ℤ_[ℓ] O' ((New.cyclotomicChar New.Ω ℓ g : ℤ_[ℓ]) ^ ((k - 1) * M)) *
          (algebraMap ℤ_[ℓ] O' (New.cyclotomicChar New.Ω ℓ h : ℤ_[ℓ]) ^ ((k - 1) * M) - 1) := by
      simp only [map_pow]; ring
    rw [hfac]; refine Ideal.mul_mem_left _ _ ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one,
      Ideal.Quotient.eq.mpr (by simpa [map_sub, map_one] using hcyc_h), map_one, one_pow, sub_self]
  have hcomb : (ρ g : Matrix (Fin 2) (Fin 2) O').det ^ M -
      algebraMap ℤ_[ℓ] O' ((New.cyclotomicChar New.Ω ℓ g : ℤ_[ℓ]) ^ ((k - 1) * M)) =
      ((ρ g : Matrix (Fin 2) (Fin 2) O').det ^ M - (ρ σ : Matrix (Fin 2) (Fin 2) O').det ^ M) +
      (algebraMap ℤ_[ℓ] O' ((New.cyclotomicChar New.Ω ℓ σ : ℤ_[ℓ]) ^ ((k - 1) * M)) -
        algebraMap ℤ_[ℓ] O' ((New.cyclotomicChar New.Ω ℓ g : ℤ_[ℓ]) ^ ((k - 1) * M))) := by
    rw [hσ_eq]; ring
  rw [hcomb]; exact Ideal.add_mem _ hdet_diff hcyc_diff

end Lib.BrumerStark.Galois
