module

public import TauCeti.NumberTheory.NumberField.TotallyPositive
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Tactic.Lemma

/-!
# The `2`-Elementary Quotient `U⁺ / U²` of Totally Positive Units

Constructs `UPlusQuot F = 𝓞_F^{×,+} / (𝓞_F^×)²`, proves finiteness via Dirichlet's unit theorem,
shows `IsPGroup 2 (UPlusQuot F)` and `Nat.card (UPlusQuot F) = 2 ^ r`, and defines `thetaWeight F`
along with canonical coset representatives `cosetRep`.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped NumberField

namespace Lib.HilbertModularForms.Silliman.Theta

section UnitCosets

variable (F : Type) [Field F] [NumberField F]

/-- Subgroup of squares `(𝓞 F)ˣ² ⊆ (𝓞 F)ˣ`. -/
def unitSqSubgroup : Subgroup (𝓞 F)ˣ :=
  (powMonoidHom 2 : (𝓞 F)ˣ →* (𝓞 F)ˣ).range

/-- Subgroup of squares inside totally positive integer units `U⁺ = totallyPositiveIntegerUnits`. -/
def tpuSqSubgroup : Subgroup (NumberField.totallyPositiveIntegerUnits (K := F)) :=
  (unitSqSubgroup F).comap (NumberField.totallyPositiveIntegerUnits (K := F)).subtype

/-- Finite quotient `U⁺ / U²` of totally positive units modulo all unit squares. -/
abbrev UPlusQuot : Type _ :=
  NumberField.totallyPositiveIntegerUnits (K := F) ⧸ tpuSqSubgroup F

omit [NumberField F] in
private lemma mem_unitSqSubgroup_pow_even {u : (𝓞 F)ˣ} {k : ℤ} (hk : k % 2 = 0) :
    u ^ k ∈ unitSqSubgroup F := by
  refine ⟨u ^ (k / 2), ?_⟩
  change (u ^ (k / 2)) ^ 2 = u ^ k
  rw [← zpow_natCast, ← zpow_mul, show k / 2 * ((2 : ℕ) : ℤ) = k by omega]

instance instFinite_unitQuot : Finite ((𝓞 F)ˣ ⧸ unitSqSubgroup F) := by
  let S := NumberField.Units.torsion F × (Fin (NumberField.Units.rank F) → Bool)
  let φ : S → (𝓞 F)ˣ ⧸ unitSqSubgroup F := fun p ↦
    QuotientGroup.mk ((p.1 : (𝓞 F)ˣ) *
      ∏ i, NumberField.Units.fundSystem F i ^ (if p.2 i then (1 : ℤ) else 0))
  refine Finite.of_surjective φ fun q ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨⟨ζ, f⟩, hx, _⟩ := NumberField.Units.exist_unique_eq_mul_prod F x
  refine ⟨(ζ, fun i ↦ decide (f i % 2 ≠ 0)), QuotientGroup.eq.mpr ?_⟩
  have hprod : (∏ i, NumberField.Units.fundSystem F i ^ (if decide (f i % 2 ≠ 0) then (1 : ℤ) else 0))⁻¹ *
      ∏ i, NumberField.Units.fundSystem F i ^ f i =
      ∏ i, NumberField.Units.fundSystem F i ^
        (f i - if decide (f i % 2 ≠ 0) then (1 : ℤ) else 0) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← zpow_neg, ← zpow_add, add_comm, sub_eq_add_neg]
  have hmem : (ζ.1 * ∏ i, NumberField.Units.fundSystem F i ^
        (if decide (f i % 2 ≠ 0) then (1 : ℤ) else 0))⁻¹ * x ∈ unitSqSubgroup F := by
    rw [hx, mul_inv_rev, mul_assoc, ← mul_assoc (ζ.1 : (𝓞 F)ˣ)⁻¹ (ζ.1 : (𝓞 F)ˣ), inv_mul_cancel,
      one_mul, hprod]
    refine Subgroup.prod_mem _ fun i _ ↦ mem_unitSqSubgroup_pow_even F ?_
    by_cases hmod : f i % 2 = 0
    · simp [hmod]
    · simp [hmod]; omega
  exact hmem

instance instFinite_UPlusQuot : Finite (UPlusQuot F) := by
  let ψ : UPlusQuot F →* (𝓞 F)ˣ ⧸ unitSqSubgroup F :=
    QuotientGroup.map (tpuSqSubgroup F) (unitSqSubgroup F)
      (NumberField.totallyPositiveIntegerUnits (K := F)).subtype (le_refl _)
  refine Finite.of_injective ψ ?_
  intro a b hab
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  have hab' : (QuotientGroup.mk x.1 : (𝓞 F)ˣ ⧸ unitSqSubgroup F) = QuotientGroup.mk y.1 := hab
  rw [QuotientGroup.eq] at hab' ⊢
  exact hab'

noncomputable instance instFintype_UPlusQuot : Fintype (UPlusQuot F) :=
  Fintype.ofFinite (UPlusQuot F)

omit [NumberField F] in
theorem isPGroup_UPlusQuot : IsPGroup 2 (UPlusQuot F) := by
  intro g
  refine ⟨1, ?_⟩
  obtain ⟨ε, rfl⟩ := QuotientGroup.mk_surjective g
  rw [pow_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  change (ε.1 ^ 2 : (𝓞 F)ˣ) ∈ unitSqSubgroup F
  exact ⟨ε.1, rfl⟩

theorem card_UPlusQuot_eq_two_pow : ∃ r : ℕ, Nat.card (UPlusQuot F) = 2 ^ r := by
  obtain ⟨n, hn⟩ := (isPGroup_UPlusQuot F).exists_card_dvd_pow
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hn
  exact ⟨r, hr⟩

/-- Base weight `k₀ = 4 * |U⁺ / U²|` of the symmetrized `E_8` theta product. -/
def thetaWeight : ℤ :=
  4 * (Nat.card (UPlusQuot F) : ℤ)

theorem thetaWeight_eq_two_pow : ∃ r : ℕ, thetaWeight F = 2 ^ (r + 2) := by
  obtain ⟨r, hr⟩ := card_UPlusQuot_eq_two_pow F
  refine ⟨r, ?_⟩
  rw [thetaWeight, hr]
  push_cast
  rw [pow_add]
  ring

omit [NumberField F] in
theorem four_dvd_thetaWeight : (4 : ℤ) ∣ thetaWeight F :=
  ⟨Nat.card (UPlusQuot F), rfl⟩

omit [NumberField F] in
theorem even_thetaWeight : Even (thetaWeight F) :=
  even_iff_two_dvd.mpr (dvd_trans (by norm_num : (2 : ℤ) ∣ 4) (four_dvd_thetaWeight F))

/-- Map a totally positive integer unit into `Fˣ`. -/
def toFUnit {F : Type} [Field F] [NumberField F]
    (ε : NumberField.totallyPositiveIntegerUnits (K := F)) : Fˣ :=
  Units.map (algebraMap (𝓞 F) F).toMonoidHom ε.1

/-- Canonical representative `ε_g ∈ U⁺` for a coset `g ∈ U⁺ / U²`. -/
def cosetRep {F : Type} [Field F] [NumberField F] (g : UPlusQuot F) :
    NumberField.totallyPositiveIntegerUnits (K := F) :=
  Quotient.out g

lemma mk_cosetRep {F : Type} [Field F] [NumberField F] (g : UPlusQuot F) :
    QuotientGroup.mk (cosetRep g) = g :=
  QuotientGroup.out_eq' g

end UnitCosets

end Lib.HilbertModularForms.Silliman.Theta
