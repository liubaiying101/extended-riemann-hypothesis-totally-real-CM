module

public import Lib.BrumerStark.Core.Defs
public import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.Tactic.TypeStar

/-!
# Local inputs for norm surjectivity on smoothed ideles

* `exists_unitFiltration_preimages_of_isUnramifiedAt`: an element of the `i`-th unit filtration
  step of `K_v` is a product of norms of elements of the `i`-th unit filtration steps of the
  completions above `v`, when one of those completions is unramified.
* `isUnramifiedAt_of_isUnramifiedIn_tower`: unramifiedness over `F` descends to the middle field.
* `smoothingModulusT_exponent_le_one`: the exponent of `𝔪_T` at a place unramified over `F` is
  at most `1`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.GlobalNumberFields
open scoped TensorProduct AdicCompletionExtension

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

section Local

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- A unit of `K_v` in the `i`-th unit filtration step is a product of norms of elements of the
`i`-th unit filtration steps above `v`, provided one completion above `v` is unramified. -/
theorem exists_unitFiltration_preimages_of_isUnramifiedAt (v : HeightOneSpectrum (𝓞 K)) (i : ℕ)
    (a : (v.adicCompletion K)ˣ) (ha : a ∈ unitFiltration (v.adicCompletion K) i)
    (hU : ∃ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
      Algebra.IsUnramifiedAt (𝓞 K) w.val.asIdeal) :
    ∃ u : (w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal}) →
        (w.val.adicCompletion L)ˣ,
      (∏ᶠ w, Algebra.normUnits (v.adicCompletion K) (u w)) = a ∧
        ∀ w, u w ∈ unitFiltration (w.val.adicCompletion L) i := by
  classical
  obtain ⟨w, hw⟩ := hU
  let : Algebra.IsUnramifiedAt (𝓞 K) w.val.asIdeal := hw
  rw [← map_normUnits_unitFiltration (v.adicCompletion K) (w.val.adicCompletion L) i] at ha
  obtain ⟨b, hb, hba⟩ := Subgroup.mem_map.mp ha
  refine ⟨Pi.mulSingle w b, ?_, ?_⟩
  · rw [finprod_eq_single _ w]
    · simpa using hba
    · intro w' hw'
      simp [Pi.mulSingle_eq_of_ne hw']
  · intro w'
    by_cases hw' : w' = w
    · subst w'
      simpa using hb
    · simp [Pi.mulSingle_eq_of_ne hw', one_mem]

end Local

section Tower

variable {F K H : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field H] [NumberField H] [Algebra F K] [Algebra K H] [Algebra F H] [IsScalarTower F K H]

omit [NumberField F] [NumberField K] [NumberField H] in
/-- Unramifiedness at a prime of `𝓞 H` over `𝓞 F` descends to unramifiedness over `𝓞 K`. -/
theorem isUnramifiedAt_of_isUnramifiedAt_tower (w : HeightOneSpectrum (𝓞 H))
    (hw : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal) : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
  let : Algebra.FormallyUnramified (𝓞 F) (Localization.AtPrime w.asIdeal) := hw
  Algebra.FormallyUnramified.of_restrictScalars (𝓞 F) (𝓞 K) _

end Tower

section Exponent

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- The exponent of `𝔪_T` at a prime `w` over a prime `v` unramified in `H` is at most `1`. -/
theorem smoothingModulusT_exponent_le_one (T : Finset (HeightOneSpectrum (𝓞 F)))
    {v : HeightOneSpectrum (𝓞 F)} (hv : Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) :
    (smoothingModulusT F H T).exponent w ≤ 1 := by
  classical
  refine Nat.lt_succ_iff.mp (not_le.mp fun h2 ↦ ?_)
  have hw2 : w.asIdeal ^ 2 ∣ ∏ v ∈ T, rayIdeal F H v :=
    (Modulus.pow_dvd_finitePart_iff_le_exponent _ w).mpr h2
  have hex : ∀ s : Finset (HeightOneSpectrum (𝓞 F)), w.asIdeal ^ 2 ∣ ∏ v ∈ s, rayIdeal F H v →
      ∃ v ∈ s, w.asIdeal ^ 2 ∣ rayIdeal F H v := fun s hds ↦ by
    induction s using Finset.induction_on with
    | empty =>
      exact absurd (eq_top_iff.mpr ((Ideal.isUnit_iff.mp (isUnit_of_dvd_one hds)).symm.le.trans
        (Ideal.pow_le_self (by decide)))) w.isPrime.ne_top
    | insert a t hat ih =>
      rw [Finset.prod_insert hat] at hds
      by_cases ha : w.asIdeal ∣ rayIdeal F H a
      · refine ⟨a, Finset.mem_insert_self _ _,
          (Ideal.isCoprime_iff_sup_eq.mpr ?_).pow_left.dvd_of_dvd_mul_right hds⟩
        by_contra hne
        have hle_t : ∏ v ∈ t, rayIdeal F H v ≤ w.asIdeal :=
          le_sup_right.trans (w.isMaximal.eq_of_le hne le_sup_left).ge
        obtain ⟨b, hb, hbw⟩ := w.isPrime.prod_le.mp hle_t
        exact hat (HeightOneSpectrum.ext ((a.isMaximal.eq_of_le
          (w.isPrime.comap (algebraMap (𝓞 F) (𝓞 H))).ne_top
            (Ideal.map_le_iff_le_comap.mp (Ideal.le_of_dvd ha))).trans
          (b.isMaximal.eq_of_le (w.isPrime.comap (algebraMap (𝓞 F) (𝓞 H))).ne_top
            (Ideal.map_le_iff_le_comap.mp hbw)).symm) ▸ hb)
      · obtain ⟨v, hv, hdv⟩ := ih ((Ideal.isCoprime_iff_sup_eq.mpr (by
          by_contra hne
          exact ha (Ideal.dvd_iff_le.mpr (le_sup_right.trans
            (w.isMaximal.eq_of_le hne le_sup_left).ge)))).pow_left.dvd_of_dvd_mul_left hds)
        exact ⟨v, Finset.mem_insert_of_mem hv, hdv⟩
  obtain ⟨t, -, ht2⟩ := hex T hw2
  have hlo : w.asIdeal.LiesOver t.asIdeal :=
    ⟨t.isMaximal.eq_of_le (w.isPrime.comap (algebraMap (𝓞 F) (𝓞 H))).ne_top
      (Ideal.map_le_iff_le_comap.mp (Ideal.le_of_dvd
        (dvd_trans (dvd_pow_self w.asIdeal (by norm_num : 2 ≠ 0)) ht2)))⟩
  have htv : t = v := HeightOneSpectrum.ext (hlo.1.trans hw.1.symm)
  subst htv
  have he1 : w.asIdeal.ramificationIdx (𝓞 F) = 1 :=
    Ideal.ramificationIdx_eq_one_iff.mpr (hv _ w.isPrime hlo)
  have hm := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
    (by simpa [Ideal.zero_eq_bot] using t.ne_bot) t.irreducible w.irreducible w.ne_bot
    (R := 𝓞 F) (S := 𝓞 H)
  have heq1 : t.asIdeal.ramificationIdx' w.asIdeal = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ t.ne_bot, he1]
  have hem : emultiplicity w.asIdeal (rayIdeal F H t) = 1 := by
    change emultiplicity w.asIdeal (Ideal.map (algebraMap (𝓞 F) (𝓞 H)) t.asIdeal) = 1
    rw [hm, heq1, Nat.cast_one, one_mul]
    exact (FiniteMultiplicity.of_prime_left t.prime
      (by simpa [Ideal.zero_eq_bot] using t.ne_bot)).emultiplicity_self
  have hle2 : (2 : ℕ∞) ≤ emultiplicity w.asIdeal (rayIdeal F H t) := le_emultiplicity_of_pow_dvd ht2
  rw [hem] at hle2
  exact absurd hle2 (by decide)

end Exponent

end Lib.BrumerStark.DyadicRW
