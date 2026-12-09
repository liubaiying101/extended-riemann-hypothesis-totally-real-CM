module

public import Lib.HilbertModularForms.Geometry.Compactification.TateSemiAbelian
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Basic
import Lib.HilbertModularForms.Geometry.RMModuli.RationalCurveCase
import Mathlib.Tactic.TypeStar

/-!
# The `g = 1` (`F = ℚ`) Rational Curve Bridge into the Uniform `Engine` Architecture

Handles the codimension-`1` boundary case `g = [F : ℚ] = 1`:
1. Uniform dichotomy `finrank ℚ F = 1 ∨ 2 ≤ finrank ℚ F` and `F ≃+* ℚ` when `[F : ℚ] = 1`.
2. Identification `FormalRingQ0 (F := ℚ) 1 U hU R ≃+* PowerSeries R` (since `(𝓞 ℚ)ˣ_+ = {1}` and
   `PosSupport 1 ≃ ℕ`).
3. Unified `g = 1` Tate-curve differential, discriminant, Cartier–Hasse `qexp_C(H) = 1` (valid at
   `p = 2, 3`), and integral `q`-expansion bridge from `RMModuli.RationalCurveCase`.
-/

@[expose] public section

noncomputable section

open NumberField PowerSeries
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

theorem finrank_eq_one_or_two_le (F : Type) [Field F] [NumberField F] :
    Module.finrank ℚ F = 1 ∨ 2 ≤ Module.finrank ℚ F := by
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  omega

theorem nonempty_ringEquiv_rat_of_finrank_eq_one (F : Type) [Field F] [NumberField F]
    (h : Module.finrank ℚ F = 1) :
    Nonempty (F ≃+* ℚ) := by
  have hsurj : Function.Surjective (Algebra.ofId ℚ F) :=
    ((Algebra.linearMap ℚ F).injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_self, h])).mp (algebraMap ℚ F).injective
  exact ⟨(RingEquiv.ofBijective (Algebra.ofId ℚ F) ⟨(algebraMap ℚ F).injective, hsurj⟩).symm⟩

theorem rat_totallyPositiveIntegerUnits_eq_bot :
    NumberField.totallyPositiveIntegerUnits (K := ℚ) = ⊥ := by
  ext u
  rw [Subgroup.mem_bot]
  refine ⟨fun hu ↦ ?_, fun h ↦ h ▸ Subgroup.one_mem _⟩
  have hpos : 0 < ((u : 𝓞 ℚ) : ℚ) := by
    simpa using NumberField.isTotallyPositive_iff.mp
      (NumberField.mem_totallyPositiveIntegerUnits.mp hu) Rat.infinitePlace
      (NumberField.IsTotallyReal.isReal _)
  rcases Int.isUnit_iff.mp (u.isUnit.map Rat.ringOfIntegersEquiv) with h1 | hm1
  · ext1
    exact Rat.ringOfIntegersEquiv.injective (by simpa using h1)
  · have hu_neg : ((u : 𝓞 ℚ) : ℚ) = -1 := by
      have : (u : 𝓞 ℚ) = -1 := Rat.ringOfIntegersEquiv.injective (by simpa using hm1)
      simp [this]
    linarith

theorem nonempty_rat_posSupport_one_equiv_nat :
    ∃ e : PosSupport (F := ℚ) (1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) ≃ ℕ,
      e (PosSupport.zero 1) = 0 ∧
      ∀ a b, e (PosSupport.add a b) = e a + e b := by
  have hcast : ∀ ν : PosSupport (F := ℚ) (1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ),
      ∃ n : ℕ, (n : ℚ) = ν.1 := by
    intro ν
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 ℚ)⁰).mp ν.2.1
    let z : ℤ := Rat.ringOfIntegersEquiv a
    have hz : (z : ℚ) = ν.1 := by
      have ha' : a = Rat.ringOfIntegersEquiv.symm z := (Rat.ringOfIntegersEquiv.symm_apply_apply a).symm
      rw [← ha, ha']
      simp [z]
    have hnn : 0 ≤ ν.1 := ν.2.2.elim (fun h ↦ h.ge) fun h ↦ by
      simpa using (NumberField.isTotallyPositive_iff.mp h Rat.infinitePlace
        (NumberField.IsTotallyReal.isReal _)).le
    have hz_nn : 0 ≤ z := by exact_mod_cast hz.symm ▸ hnn
    refine ⟨z.toNat, ?_⟩
    rw [← hz]
    exact_mod_cast Int.toNat_of_nonneg hz_nn
  let toFun : PosSupport (F := ℚ) (1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) → ℕ :=
    fun ν ↦ Classical.choose (hcast ν)
  have htoFun (ν) : (toFun ν : ℚ) = ν.1 := Classical.choose_spec (hcast ν)
  let invFun : ℕ → PosSupport (F := ℚ) (1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) :=
    fun n ↦ ⟨(n : ℚ), (FractionalIdeal.mem_one_iff (𝓞 ℚ)⁰).mpr ⟨(n : 𝓞 ℚ), by simp⟩, by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Or.inl rfl
      · refine Or.inr (NumberField.isTotallyPositive_iff.mpr fun w _ ↦ ?_)
        simpa using (Nat.cast_pos.mpr hn : (0 : ℝ) < n)⟩
  refine ⟨⟨toFun, invFun, fun ν ↦ Subtype.ext (htoFun ν), fun n ↦ Nat.cast_injective (htoFun (invFun n))⟩,
    Nat.cast_injective (htoFun (PosSupport.zero 1)), fun a b ↦ Nat.cast_injective (R := ℚ) ?_⟩
  change (toFun (PosSupport.add a b) : ℚ) = ((toFun a + toFun b : ℕ) : ℚ)
  push_cast
  rw [htoFun, htoFun, htoFun]
  rfl

theorem nonempty_rat_formalQSeries_one_ringEquiv_powerSeries (R : Type*) [CommRing R] :
    ∃ e : FormalQSeries ℚ (1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) R ≃+* PowerSeries R,
      ∀ f, PowerSeries.constantCoeff (e f) = FormalQSeries.constCoeffHom f := by
  classical
  obtain ⟨e, he0, headd⟩ := nonempty_rat_posSupport_one_equiv_nat
  have hesymm_zero : e.symm 0 = PosSupport.zero 1 := e.symm_apply_eq.mpr he0.symm
  have hesymm_add (a b : ℕ) : PosSupport.add (e.symm a) (e.symm b) = e.symm (a + b) :=
    e.injective (by rw [headd, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply])
  refine ⟨{
    toFun := fun f ↦ PowerSeries.mk fun n ↦ f.coeff (e.symm n)
    invFun := fun g ↦ ⟨fun ν ↦ PowerSeries.coeff (e ν) g⟩
    left_inv := fun f ↦ by ext ν; simp
    right_inv := fun g ↦ by ext n; simp
    map_add' := fun f g ↦ by
      ext n
      rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      rfl
    map_mul' := fun f g ↦ by
      ext n
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mk]
      change ∑ p ∈ posPairs 1 (e.symm n), f.coeff p.1 * g.coeff p.2 = _
      refine Finset.sum_bij (fun p _ ↦ (e p.1, e p.2))
        (fun p hp ↦ Finset.HasAntidiagonal.mem_antidiagonal.mpr <| by
          rw [← headd]
          exact (congrArg e (show PosSupport.add p.1 p.2 = e.symm n from
            Subtype.ext (FormalQSeries.mem_posPairs.mp hp))).trans (e.apply_symm_apply n))
        (fun p _ q _ h ↦ Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h)))
        (fun p hp ↦ ⟨(e.symm p.1, e.symm p.2),
          FormalQSeries.mem_posPairs.mpr <| by
            have := congrArg Subtype.val (hesymm_add p.1 p.2)
            rwa [Finset.HasAntidiagonal.mem_antidiagonal.mp hp] at this,
          Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _)⟩)
        (fun _ _ ↦ by simp)
  }, fun f ↦ by
    change PowerSeries.constantCoeff (PowerSeries.mk fun n ↦ f.coeff (e.symm n)) = f.coeff (PosSupport.zero 1)
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, hesymm_zero]⟩

theorem nonempty_rat_formalRingQ0_one_ringEquiv_powerSeries
    (U : Subgroup (𝓞 ℚ)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := ℚ))
    (R : Type*) [CommRing R] :
    ∃ e : FormalRingQ0 (F := ℚ) (1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) U hU R ≃+* PowerSeries R,
      ∀ f, PowerSeries.constantCoeff (e f) = FormalQSeries.constCoeffHom f.1 := by
  obtain ⟨e, he⟩ := nonempty_rat_formalQSeries_one_ringEquiv_powerSeries R
  have hU_bot : U = ⊥ := le_bot_iff.mp (hU.trans rat_totallyPositiveIntegerUnits_eq_bot.le)
  have hmem (f : FormalQSeries ℚ (1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) R) :
      f ∈ FormalRingQ0 (F := ℚ) (1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) U hU R := fun u ↦ by
    have hu : u.1 = 1 := by
      have : u.1 ∈ (⊥ : Subgroup (𝓞 ℚ)ˣ) := hU_bot ▸ u.2
      exact Subgroup.mem_bot.mp this
    ext ν
    simp [FormalQSeries.smulUnit, PosSupport.smulUnit, hu]
  let eqv : FormalRingQ0 (F := ℚ) (1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) U hU R ≃+*
      FormalQSeries ℚ (1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) R :=
    { toFun := Subtype.val
      invFun := fun f ↦ ⟨f, hmem f⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact ⟨eqv.trans e, fun f ↦ he f.1⟩

theorem rat_tate_hasse_and_discriminant (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] :
    (tateCartierMatrix ℚ R p).det = 1 ∧
      ∃ u : ℤ⟦X⟧, TauCeti.tateCurve.Δ = PowerSeries.X * u ∧
        PowerSeries.constantCoeff u = 1 :=
  ⟨qexp_hasse_tate_eq_one R p, rat_tateCurve_discriminant_unit⟩

end Lib.HilbertModularForms.Geometry.Engine
