module

public import Lib.HilbertModularForms.Interface.HilbertNewforms
import Lib.HilbertModularForms.Newforms.DescentAux
import Lib.HilbertModularForms.Newforms.LocalCentralChar
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Auxiliary lemmas for `U_𝔭` level-lowering
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- When `𝔭 ∣ 𝔫`, `heckeU` at level `𝔫 * 𝔭` agrees with `heckeU` at level `𝔫` on `CuspForms k (K1 𝔫)`. -/
theorem heckeU_eq_of_dvd {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)}
    (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1) {h : AdelicFn F} (hh : h ∈ CuspForms k (K1 𝔫)) :
    heckeU k (𝔫 * primeIdeal0 𝔭) (primeIdeal0 𝔭) h = heckeU k 𝔫 (primeIdeal0 𝔭) h := by
  have : Finite (𝓞 F ⧸ (primeIdeal0 𝔭).1) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ 𝔭.ne_bot
  let : Fintype (𝓞 F ⧸ (primeIdeal0 𝔭).1) := Fintype.ofFinite _
  have hh_mul : h ∈ invariantSubmodule (K1 (𝔫 * primeIdeal0 𝔭)) :=
    (ModularForms_antitone k (level1_mono F Ideal.mul_le_left) hh.1).1.1.2
  rw [heckeU, heckeT_eq_sum_of_dvd k 𝔭.isPrime (dvd_mul_left _ _) hh_mul,
    heckeT_eq_sum_of_dvd k 𝔭.isPrime h𝔭 hh.1.1.1.2]

omit [NumberField.IsTotallyReal F] in
lemma singlePlaceGL_scalar_comm (𝔭 : HeightOneSpectrum (𝓞 F)) (u : (New.LocField 𝔭)ˣ)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.scalar (Fin 2) u) * g =
      g * singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.scalar (Fin 2) u) := by
  apply Units.ext; apply Matrix.ext; intro i j; apply FiniteAdeleRing.ext F; intro v
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, FiniteAdeleRing.add_apply,
    FiniteAdeleRing.mul_apply]
  by_cases hv : v = 𝔭
  · subst hv; fin_cases i <;> fin_cases j <;> simp [singlePlaceGL_apply_self, mul_comm]
  · fin_cases i <;> fin_cases j <;> simp [singlePlaceGL_apply_ne 𝔭 _ _ _ hv]

omit [NumberField.IsTotallyReal F] in
lemma localCentralChar_comp_narrowClassMap_eq_one {𝔫 𝔪 : (Ideal (𝓞 F))⁰}
    (hdiv : 𝔫.1 ∣ 𝔪.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔭 : HeightOneSpectrum (𝓞 F)) {u : (New.LocField 𝔭)ˣ}
    (hu1 : Valued.v (u : New.LocField 𝔭) = 1)
    (hcong : Valued.v ((u : New.LocField 𝔭) - 1) ≤
      WithZero.exp (-(FractionalIdeal.count F 𝔭 (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)))) :
    localCentralChar (ψ.comp (narrowClassMap hdiv)) 𝔭 u = 1 := by
  have h1 : localCentralChar (ψ.comp (narrowClassMap hdiv)) 𝔭 u = localCentralChar ψ 𝔭 u := by
    simp [localCentralChar, narrowClassMap]
  rw [h1]
  let x : IdeleGroup (𝓞 F) F := IdeleGroup.ofAdicCompletion (𝓞 F) F 𝔭 u
  have hx : x ∈ ideleCongrOneSubgroup (narrowRayModulus 𝔫) := by
    rw [mem_ideleCongrOneSubgroup_iff]
    refine ⟨fun v _ ↦ ?_, fun w _ ↦ by
      have hw1 : w.1.ideleInfiniteCoord x = 1 := by simp [x]
      rw [hw1]; simp⟩
    simp only [Modulus.exponent_def, narrowRayModulus_finitePart]
    by_cases hvp : v = 𝔭
    · subst hvp; simpa [x, HeightOneSpectrum.coe_ideleFiniteCoord,
        FractionalIdeal.count_coeIdeal F v (ne_zero_ideal0 𝔫)] using hcong
    · have hv1 : (v.ideleFiniteCoord x : v.adicCompletion F) = 1 := by simp [x, hvp]
      rw [hv1, sub_self, map_zero]; exact zero_le
  have hu_int : IdeleGroup.toFiniteIdele (𝓞 F) F x ∈ integralUnits (𝓞 F) F := by
    rw [mem_integralUnits_iff_val_mem_and_inv_mem, mem_integralAdeles, mem_integralAdeles]
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩ <;> rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    · by_cases hv : v = 𝔭
      · subst hv; simpa [x, HeightOneSpectrum.coe_ideleFiniteCoord] using hu1.le
      · simp [x, hv]
    · rw [valued_coe_units_inv_apply]
      by_cases hv : v = 𝔭
      · subst hv; simpa [x, HeightOneSpectrum.coe_ideleFiniteCoord] using (inv_le_one_of_one_le₀ hu1.ge)
      · simp [x, hv]
  have hfrac1 : toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 F) F x) = 1 := by
    rw [← MonoidHom.mem_ker, ker_toFractionalIdeal]; exact hu_int
  have hq : rayClassQuotient (narrowRayModulus 𝔫) (x : IdeleClassGroup (𝓞 F) F) = 1 := by
    rw [rayClassQuotient_mk_of_mem hx]; convert map_one (rayClassMk (narrowRayModulus 𝔫))
  change HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫) ψ
    (IdeleClassGroup.ofAdicCompletion (𝓞 F) F 𝔭 u) = 1
  rw [show IdeleClassGroup.ofAdicCompletion (𝓞 F) F 𝔭 u = (x : IdeleClassGroup (𝓞 F) F) by
      simp [x, IdeleClassGroup.ofAdicCompletion_apply],
    HeckeCharacter.ofRayClassCharacter_apply, hq, map_one]

omit [NumberField.IsTotallyReal F] in
lemma dvd_prime_of_dvd_pow {v 𝔭 : HeightOneSpectrum (𝓞 F)} {m : ℕ}
    (hd : v.asIdeal ∣ (primeIdeal0 𝔭 ^ m).1) : v = 𝔭 := by
  have hd' : v.asIdeal ∣ 𝔭.asIdeal := by
    induction m with
    | zero =>
      simp only [pow_zero, Submonoid.coe_one, Ideal.one_eq_top] at hd
      exact absurd (Ideal.eq_top_of_isUnit_mem _ (Ideal.le_of_dvd hd Submodule.mem_top) isUnit_one)
        v.isPrime.ne_top
    | succ m ih =>
      rw [pow_succ, Submonoid.coe_mul, primeIdeal0_val] at hd
      exact (v.isPrime.mul_le.mp (Ideal.le_of_dvd hd)).elim (fun h ↦ ih (Ideal.dvd_iff_le.mpr h))
        Ideal.dvd_iff_le.mpr
  exact HeightOneSpectrum.ext (𝔭.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd hd')).symm

omit [NumberField.IsTotallyReal F] in
lemma count_prime_pow (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) :
    FractionalIdeal.count F 𝔭 (((primeIdeal0 𝔭 ^ m : (Ideal (𝓞 F))⁰).1 : Ideal (𝓞 F)) :
      FractionalIdeal (𝓞 F)⁰ F) = m := by
  have hne : ∀ k : ℕ, (((primeIdeal0 𝔭 ^ k : (Ideal (𝓞 F))⁰).1 : Ideal (𝓞 F)) :
      FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := fun k ↦ by
    rw [← FractionalIdeal.coe_mk0 (K := F)]; exact Units.ne_zero _
  induction m with
  | zero => simp [FractionalIdeal.count_one]
  | succ m ih =>
    rw [pow_succ, Submonoid.coe_mul, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.count_mul F 𝔭 (hne m) (by simpa using hne 1), ih, primeIdeal0_val,
      FractionalIdeal.count_self F 𝔭]; omega

omit [NumberField.IsTotallyReal F] in
lemma count_prime_pow_ne {v 𝔭 : HeightOneSpectrum (𝓞 F)} (hv : v ≠ 𝔭) (m : ℕ) :
    FractionalIdeal.count F v (((primeIdeal0 𝔭 ^ m : (Ideal (𝓞 F))⁰).1 : Ideal (𝓞 F)) :
      FractionalIdeal (𝓞 F)⁰ F) = 0 :=
  count_eq_zero_of_not_dvd fun hd ↦ hv (dvd_prime_of_dvd_pow hd)


end Lib.HilbertModularForms
