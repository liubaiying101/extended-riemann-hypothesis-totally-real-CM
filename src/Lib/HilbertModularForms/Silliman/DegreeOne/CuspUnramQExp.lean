module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramAction
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramBridge
public import TauCeti.NumberTheory.LSeries.ZMod
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Generators
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.QExpansion
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import Lib.Speed
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import TauCeti.Analysis.Fourier.ZMod

/-!
# `LOneK` Coefficient Subfield & `Frac(R_N⟦q_N⟧)` Embedding (`g = 1`)

1. For `F ∈ LOneK (pe * m) m` and `A ∈ SL(2, ℤ)` with `pe ∣ A 1 0`, `F ∘ A` has all its Laurent
   coefficients at `∞` (in `q_N`) in `ℚ(ζ_m) ⊆ ℂ` (`unop_modularFunctionAction_mem_coeffSubfield`).
2. Every element of `modularFunctionField N` maps under `laurentQExpansion (cuspDatumInftyGamma N)`
   into `Frac(R_N⟦q_N⟧)` inside `LaurentSeries ℂ`, where `R_N := Localization.AtPrime 𝔔` from
   `CuspLocalLiftBridge`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup MulOpposite NumberField
  Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped IntermediateField Matrix MatrixGroups ModularForm Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section FracRNPowerSeries

variable {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m} {B : RLocCyclotomicBridge p hm hcop E}
  {N : ℕ} [NeZero N] {hmN : m ∣ N} (C : CuspLocalLiftBridge B hmN)

/-- Injective ring homomorphism `C.RLocN⟦X⟧ →+* ℂ⸨X⸩`. -/
def laurentSeriesOfRN : PowerSeries C.RLocN →+* LaurentSeries ℂ :=
  (HahnSeries.ofPowerSeries ℤ ℂ).comp (PowerSeries.map C.rNToComplex)

theorem laurentSeriesOfRN_injective : Function.Injective (laurentSeriesOfRN C) :=
  HahnSeries.ofPowerSeries_injective.comp (PowerSeries.map_injective _ C.rNToComplex_injective)

/-- Subfield `Frac(C.RLocN⟦X⟧) ⊆ ℂ⸨X⸩`. -/
def fracRNPowerSeries : Subfield (LaurentSeries ℂ) :=
  Subfield.closure (Set.range (laurentSeriesOfRN C))

theorem powerSeries_mem_fracRNPowerSeries_of_forall_coeff_mem (P : PowerSeries ℂ)
    (hP : ∀ n : ℕ, P.coeff n ∈ Set.range C.rNToComplex) :
    HahnSeries.ofPowerSeries ℤ ℂ P ∈ fracRNPowerSeries C := by
  let Q : PowerSeries C.RLocN := PowerSeries.mk fun n ↦ (hP n).choose
  have hQ : laurentSeriesOfRN C Q = HahnSeries.ofPowerSeries ℤ ℂ P := by
    rw [laurentSeriesOfRN, RingHom.comp_apply]
    congr 1
    ext n
    simp [Q, (hP n).choose_spec]
  exact Subfield.subset_closure ⟨Q, hQ⟩

theorem mem_fracRNPowerSeries_of_forall_coeff_mem (L : LaurentSeries ℂ)
    (hL : ∀ n : ℤ, L.coeff n ∈ Set.range C.rNToComplex) :
    L ∈ fracRNPowerSeries C := by
  by_cases hL0 : L = 0
  · rw [hL0]; exact Subfield.zero_mem _
  have hP : HahnSeries.ofPowerSeries ℤ ℂ L.powerSeriesPart ∈ fracRNPowerSeries C := by
    refine powerSeries_mem_fracRNPowerSeries_of_forall_coeff_mem C L.powerSeriesPart fun n ↦ ?_
    simpa [LaurentSeries.powerSeriesPart, add_comm] using hL (n + L.order)
  have hX_pow (k : ℕ) : HahnSeries.single (k : ℤ) (1 : ℂ) ∈ fracRNPowerSeries C := by
    rw [← HahnSeries.ofPowerSeries_X_pow k]
    refine powerSeries_mem_fracRNPowerSeries_of_forall_coeff_mem C (PowerSeries.X ^ k) fun n ↦ ?_
    rw [PowerSeries.coeff_X_pow]; split_ifs <;> [exact ⟨1, map_one _⟩; exact ⟨0, map_zero _⟩]
  have hsing : HahnSeries.single (-L.order) (1 : ℂ) ∈ fracRNPowerSeries C := by
    by_cases ho : 0 ≤ -L.order
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le ho; exact hk ▸ hX_pow k
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ L.order by omega)
      have hinv : HahnSeries.single (-L.order) (1 : ℂ) = (HahnSeries.single (k : ℤ) (1 : ℂ))⁻¹ :=
        hk ▸ eq_inv_of_mul_eq_one_left (by simp)
      exact hinv ▸ Subfield.inv_mem _ (hX_pow k)
  have hmul : HahnSeries.single (-L.order) (1 : ℂ) * L =
      HahnSeries.ofPowerSeries ℤ ℂ L.powerSeriesPart :=
    (LaurentSeries.ofPowerSeries_powerSeriesPart L).symm
  rw [show L = HahnSeries.ofPowerSeries ℤ ℂ L.powerSeriesPart / HahnSeries.single (-L.order) (1 : ℂ)
    from (mul_div_cancel_left₀ L (by simp)).symm.trans (congrArg (· / _) hmul)]
  exact Subfield.div_mem _ hP hsing

private lemma hahnC_rNToComplex_mem (x : C.RLocN) :
    HahnSeries.C (C.rNToComplex x) ∈ fracRNPowerSeries C := by
  rw [← HahnSeries.ofPowerSeries_C]
  exact powerSeries_mem_fracRNPowerSeries_of_forall_coeff_mem C _ fun n ↦ by
    rw [PowerSeries.coeff_C]; split_ifs <;> [exact ⟨x, rfl⟩; exact ⟨0, map_zero _⟩]

theorem laurentQExpansion_modularFunctionField_mem_fracRNPowerSeries
    (G : modularFunctionField N) :
    laurentQExpansion (cuspDatumInftyGamma N) (G : MeromorphicFunction
      ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient) ∈
      fracRNPowerSeries C := by
  let S : Set (MeromorphicFunction
      ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient) :=
    Set.range (algebraMap (Subfield.closure {z : ℂ | z ^ N = 1})
        (MeromorphicFunction
          ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient)) ∪
      insert (Subgroup.compactifiedQuotientComap
        (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
        ModularGroup.jMeromorphicFunction)
        (frickeMeromorphicFunction '' {a : Fin 2 → ZMod N | a ≠ 0})
  have hG : (G : MeromorphicFunction
      ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient) ∈
      Subfield.closure S := by
    rw [← modularFunctionField_eq_closure]
    exact G.2
  suffices hle : Subfield.closure S ≤
      (fracRNPowerSeries C).comap (laurentQExpansion (cuspDatumInftyGamma N)).toRingHom from hle hG
  refine Subfield.closure_le.mpr ?_
  rintro F (⟨⟨c, hc⟩, rfl⟩ | rfl | ⟨a, _, rfl⟩)
  · change laurentQExpansion (cuspDatumInftyGamma N) _ ∈ fracRNPowerSeries C
    obtain ⟨cK, hcK⟩ := (cyclotomicFieldComplexEquiv N).surjective ⟨c, hc⟩
    obtain ⟨num, den, _, hdiv⟩ := IsFractionRing.div_surjective
      (A := 𝓞 (CyclotomicField N ℚ)) cK
    have hc_eq : c = C.rNToComplex (algebraMap (𝓞 (CyclotomicField N ℚ)) C.RLocN num) /
        C.rNToComplex (algebraMap (𝓞 (CyclotomicField N ℚ)) C.RLocN den) := by
      have hc0 : cyclotomicFieldToComplex N cK = c := by
        simpa [coe_cyclotomicFieldComplexEquiv] using congrArg Subtype.val hcK
      rw [← hc0, ← hdiv, map_div₀]
      congr 1 <;>
        simp [CuspLocalLiftBridge.rNToComplex, CuspLocalLiftBridge.rNToKN, IsLocalization.lift_eq]
    have halg : (algebraMap (↥(Subfield.closure {z : ℂ | z ^ N = 1}))
        (MeromorphicFunction ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient))
        ⟨c, hc⟩ = algebraMap ℂ _ c := rfl
    rw [halg, AlgHom.commutes, LaurentSeries.algebraMap_apply, hc_eq]
    change (HahnSeries.C : ℂ →+* LaurentSeries ℂ) (_ / _) ∈ _
    rw [map_div₀]
    exact Subfield.div_mem _ (hahnC_rNToComplex_mem C _) (hahnC_rNToComplex_mem C _)
  · change laurentQExpansion (cuspDatumInftyGamma N) _ ∈ fracRNPowerSeries C
    let d : ℕ+ := ⟨N, NeZero.pos N⟩
    have hcomp : laurentQExpansion (cuspDatumInftyGamma N)
        (Subgroup.compactifiedQuotientComap
          (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
          ModularGroup.jMeromorphicFunction) =
        LaurentSeries.expand ℂ d (laurentQExpansion ModularGroup.cuspDatumInfty
          ModularGroup.jMeromorphicFunction) :=
      laurentQExpansion_compactifiedQuotientComap (D := cuspDatumInftyGamma N)
        (E := ModularGroup.cuspDatumInfty) (d := d) _
        (by simp [cuspDatumInftyGamma_scaling, ModularGroup.cuspDatumInfty_scaling])
        (by rw [cuspDatumInftyGamma_width, ModularGroup.cuspDatumInfty_width, mul_one]; rfl)
        ModularGroup.jMeromorphicFunction
    rw [hcomp, ModularGroup.laurentQExpansion_jMeromorphicFunction]
    refine mem_fracRNPowerSeries_of_forall_coeff_mem C _ fun n ↦ ?_
    by_cases hdiv : (N : ℤ) ∣ n
    · obtain ⟨k, rfl⟩ := hdiv
      rw [show (N : ℤ) * k = (d : ℤ) * k from rfl, LaurentSeries.coeff_expand_mul]
      obtain ⟨z, hz⟩ := TauCeti.ModularForm.exists_laurentQExpansion_j_coeff_eq_intCast k
      exact ⟨(z : C.RLocN), by rw [hz, map_intCast]⟩
    · rw [LaurentSeries.coeff_expand_of_not_dvd d _ hdiv]
      exact ⟨0, map_zero _⟩
  · change laurentQExpansion (cuspDatumInftyGamma N) (frickeMeromorphicFunction a) ∈
      fracRNPowerSeries C
    rw [laurentQExpansion_frickeMeromorphicFunction]
    have hIntExpand : ∀ {k : ℤ} (f : _root_.ModularForm 𝒮ℒ k),
        (∀ m : ℕ, ∃ z : ℤ, (UpperHalfPlane.qExpansion 1 f).coeff m = z) →
        (UpperHalfPlane.qExpansion N f : LaurentSeries ℂ) ∈ fracRNPowerSeries C :=
      fun f hf ↦ powerSeries_mem_fracRNPowerSeries_of_forall_coeff_mem C _ fun n ↦ by
        have hper : UpperHalfPlane.qExpansion N f =
            PowerSeries.expand N (NeZero.ne N) (UpperHalfPlane.qExpansion 1 f) := by
          simpa using TauCeti.qExpansion_nat_mul one_ne_zero (NeZero.pos N)
            (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)
            (ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_strictPeriods_SL)
        rw [hper, PowerSeries.coeff_expand]; split_ifs
        · obtain ⟨z, hz⟩ := hf (n / N); exact ⟨(z : C.RLocN), by rw [map_intCast, hz]⟩
        · exact ⟨0, map_zero _⟩
    have hE4 := hIntExpand _root_.ModularForm.E₄
      TauCeti.ModularForm.exists_E₄_qExpansion_coeff_eq_intCast
    have hE6 := hIntExpand _root_.ModularForm.E₆ fun n ↦
      ⟨(1 - 504 * TauCeti.divisorSumSeries (R := ℤ) 5).coeff n, by
        rw [TauCeti.ModularForm.qExpansion_E₆_eq, PowerSeries.coeff_map]; rfl⟩
    have hΔ : (UpperHalfPlane.qExpansion N _root_.ModularForm.discriminant : LaurentSeries ℂ) ∈
        fracRNPowerSeries C :=
      powerSeries_mem_fracRNPowerSeries_of_forall_coeff_mem C _ fun n ↦ by
        have hq := TauCeti.ModularForm.qExpansion_natCast_discriminant_coeff_mem (N := N)
          (R := ⊥) n
        obtain ⟨z, hz⟩ := Subring.mem_bot.mp hq
        exact ⟨(z : C.RLocN), by rw [map_intCast, hz]⟩
    let R_ON : Subring ℂ :=
      ((cyclotomicFieldToComplex N).comp
        (algebraMap (𝓞 (CyclotomicField N ℚ)) (CyclotomicField N ℚ))).range
    have hR_ON : ∀ ζ : ℂ, ζ ^ N = 1 → ζ ∈ R_ON := fun ζ hζ ↦ by
      obtain ⟨ζK, hζK⟩ := (cyclotomicFieldComplexEquiv N).surjective ⟨ζ, Subfield.subset_closure hζ⟩
      have hint : IsIntegral ℤ ζK := ⟨Polynomial.X ^ N - 1, Polynomial.monic_X_pow_sub_C _ (NeZero.ne N),
        (cyclotomicFieldToComplex N).injective <| by
          have h1 : cyclotomicFieldToComplex N ζK = ζ := by
            simpa [coe_cyclotomicFieldComplexEquiv] using congrArg Subtype.val hζK
          simp [h1, hζ]⟩
      refine ⟨⟨ζK, hint⟩, ?_⟩
      change cyclotomicFieldToComplex N ζK = ζ
      simpa [coe_cyclotomicFieldComplexEquiv] using congrArg Subtype.val hζK
    obtain ⟨D, hD0, hD⟩ := ZMod.exists_natCast_mul_tsum_div_mem hR_ON (by omega : 2 ≤ 2)
    let M : ℕ := D * N ^ 4
    have hM0 : M ≠ 0 := mul_ne_zero hD0 (pow_ne_zero 4 (NeZero.ne N))
    let G₂ := UpperHalfPlane.qExpansion N (EisensteinSeries.weightedG2MF (Pi.single a (1 : ℂ)))
    have hG₂_mem : ((M : ℂ) • ((2 * π * I : ℂ) ^ 2)⁻¹ • (G₂ : LaurentSeries ℂ)) ∈
        fracRNPowerSeries C := by
      rw [← PowerSeries.coe_smul, ← PowerSeries.coe_smul]
      refine powerSeries_mem_fracRNPowerSeries_of_forall_coeff_mem C _ fun n ↦ ?_
      have hR_sub : (R_ON : Set ℂ) ⊆ Set.range C.rNToComplex := by
        rintro _ ⟨x, rfl⟩
        exact ⟨algebraMap _ C.RLocN x, by
          simp [CuspLocalLiftBridge.rNToComplex, CuspLocalLiftBridge.rNToKN, IsLocalization.lift_eq]⟩
      refine hR_sub ?_
      rw [PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul,
        EisensteinSeries.qExpansion_weightedG2MF_coeff]
      dsimp only
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      let W : (Fin 2 → ZMod N) → ℂ := Pi.single a (1 : ℂ)
      have hsumW : ∑ c : Fin 2 → ZMod N, W c = 1 := by simp [W]
      let Φ : (Fin 2 → ZMod N) → ℂ := fun b ↦ (N : ℂ) ^ 2 * W b - 1
      have hΦ_eq (b) : Φ b = (N : ℂ) ^ 2 * (W b - ((N : ℂ) ^ 2)⁻¹ * ∑ c, W c) := by
        rw [hsumW, mul_sub, mul_one, mul_inv_cancel₀ (pow_ne_zero 2 hN0)]
      have hΦ : ∀ b, Φ b ∈ R_ON := fun b ↦ by
        by_cases hb : b = a
        · simp only [Φ, W, hb, Pi.single_eq_same, mul_one]
          exact R_ON.sub_mem (pow_mem (natCast_mem R_ON N) 2) R_ON.one_mem
        · simp only [Φ, W, Pi.single_eq_of_ne hb, mul_zero]
          exact R_ON.sub_mem R_ON.zero_mem R_ON.one_mem
      split_ifs with hn
      · have hsum_eq : (∑' d : ℤ, (W ![0, (d : ZMod N)] -
            ((N : ℂ) ^ 2)⁻¹ * ∑ c, W c) * (d : ℂ) ^ (-2 : ℤ)) =
            ((N : ℂ) ^ 2)⁻¹ * ∑' d : ℤ, Φ ![0, (d : ZMod N)] * (d : ℂ) ^ (-2 : ℤ) := by
          rw [← tsum_mul_left]
          refine tsum_congr fun d ↦ ?_
          rw [hΦ_eq]
          field_simp [hN0]
        change (M : ℂ) * (((2 * π * I : ℂ) ^ 2)⁻¹ *
            ∑' d : ℤ, (W ![0, (d : ZMod N)] - ((N : ℂ) ^ 2)⁻¹ * ∑ c, W c) * (d : ℂ) ^ (-2 : ℤ)) ∈ R_ON
        rw [hsum_eq]
        have hterm : (M : ℂ) * (((2 * π * I : ℂ) ^ 2)⁻¹ *
            (((N : ℂ) ^ 2)⁻¹ * ∑' d : ℤ, Φ ![0, (d : ZMod N)] * (d : ℂ) ^ (-2 : ℤ))) =
            (N : ℂ) ^ 2 * (D * (∑' d : ℤ, Φ ![0, (d : ZMod N)] * (d : ℂ) ^ (-2 : ℤ)) /
              (2 * π * I) ^ 2) := by
          simp only [M]; push_cast
          field_simp [hN0, Real.pi_ne_zero, I_ne_zero]
        rw [hterm]
        exact R_ON.mul_mem (pow_mem (natCast_mem R_ON N) 2)
          (hD (fun d ↦ Φ ![0, d]) fun _ ↦ hΦ _)
      · have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
        have hterm : (M : ℂ) * (((2 * π * I : ℂ) ^ 2)⁻¹ *
            ((2 * π * I) ^ 2 / N ^ 2 * ∑ x ∈ n.divisorsAntidiagonal,
              ZMod.dft (fun d ↦ (W ![(x.1 : ZMod N), d] - ((N : ℂ) ^ 2)⁻¹ * ∑ c, W c) +
                (W ![-(x.1 : ZMod N), -d] - ((N : ℂ) ^ 2)⁻¹ * ∑ c, W c))
                (-(x.2 : ZMod N)) * (x.2 : ℂ))) =
            (D : ℂ) * ∑ x ∈ n.divisorsAntidiagonal,
              ZMod.dft (fun d ↦ Φ ![(x.1 : ZMod N), d] + Φ ![-(x.1 : ZMod N), -d])
                (-(x.2 : ZMod N)) * (x.2 : ℂ) := by
          have hdft (x : ℕ × ℕ) :
              ZMod.dft (fun d ↦ Φ ![(x.1 : ZMod N), d] + Φ ![-(x.1 : ZMod N), -d])
                (-(x.2 : ZMod N)) =
              (N : ℂ) ^ 2 * ZMod.dft (fun d ↦
                (W ![(x.1 : ZMod N), d] - ((N : ℂ) ^ 2)⁻¹ * ∑ c, W c) +
                (W ![-(x.1 : ZMod N), -d] - ((N : ℂ) ^ 2)⁻¹ * ∑ c, W c))
                (-(x.2 : ZMod N)) := by
            rw [ZMod.dft_apply, ZMod.dft_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            simp only [smul_eq_mul, hΦ_eq]; ring
          have hM_fac : (M : ℂ) * ((2 * π * I : ℂ) ^ 2)⁻¹ * ((2 * π * I) ^ 2 / (N : ℂ) ^ 2) =
              (D : ℂ) * (N : ℂ) ^ 2 := by
            simp only [M]; push_cast; field_simp [hN0, hπ]
          rw [← mul_assoc, ← mul_assoc, hM_fac, mul_assoc (D : ℂ) ((N : ℂ) ^ 2), Finset.mul_sum]
          refine congrArg ((D : ℂ) * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
          rw [← mul_assoc, mul_comm ((N : ℂ) ^ 2) _, hdft x]; ring
        change (M : ℂ) * (((2 * π * I : ℂ) ^ 2)⁻¹ *
            ((2 * π * I) ^ 2 / N ^ 2 * ∑ x ∈ n.divisorsAntidiagonal,
              ZMod.dft (fun d ↦ (W ![(x.1 : ZMod N), d] - ((N : ℂ) ^ 2)⁻¹ * ∑ c, W c) +
                (W ![-(x.1 : ZMod N), -d] - ((N : ℂ) ^ 2)⁻¹ * ∑ c, W c))
                (-(x.2 : ZMod N)) * (x.2 : ℂ))) ∈ R_ON
        rw [hterm]
        exact R_ON.mul_mem (natCast_mem R_ON D) (R_ON.sum_mem fun x _ ↦
          R_ON.mul_mem (ZMod.dft_apply_mem hR_ON (fun d ↦ R_ON.add_mem (hΦ _) (hΦ _)) _)
            (natCast_mem R_ON _))
    have hG₂_final : ((2 * π * I : ℂ) ^ 2)⁻¹ • (G₂ : LaurentSeries ℂ) ∈ fracRNPowerSeries C := by
      have hM_ne : (M : LaurentSeries ℂ) ≠ 0 := fun h0 ↦ hM0 (by
        have h1 : (HahnSeries.C (M : ℂ) : LaurentSeries ℂ).coeff (0 : ℤ) = 0 :=
          congrArg (fun L : LaurentSeries ℂ ↦ L.coeff (0 : ℤ))
            ((map_natCast (HahnSeries.C : ℂ →+* LaurentSeries ℂ) M).trans h0)
        rw [HahnSeries.C_apply, HahnSeries.coeff_single_same] at h1
        exact Nat.cast_eq_zero.mp h1)
      have heq : ((2 * π * I : ℂ) ^ 2)⁻¹ • (G₂ : LaurentSeries ℂ) =
          ((M : ℂ) • ((2 * π * I : ℂ) ^ 2)⁻¹ • (G₂ : LaurentSeries ℂ)) / (M : LaurentSeries ℂ) := by
        rw [Nat.cast_smul_eq_nsmul ℂ M, nsmul_eq_mul, mul_div_cancel_left₀ _ hM_ne]
      rw [heq]
      exact Subfield.div_mem _ hG₂_mem (by
        have h := hahnC_rNToComplex_mem C (M : C.RLocN)
        rwa [map_natCast] at h)
    exact Subfield.mul_mem _ (Subfield.div_mem _ (Subfield.mul_mem _ hE4 hE6) hΔ) hG₂_final
end FracRNPowerSeries
end Lib.HilbertModularForms.Silliman.DegreeOne
