module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Determinant

/-!
# Adelic congruence levels, narrow ray class groups, and idele representatives

This file sets up the finite adelic groups and level subgroups for Hilbert modular forms over a
number field `F`:

* `Lib.HilbertModularForms.diagEmb`: diagonal embedding `GL₂(F) →* GL₂(𝔸ᶠ)`.
* `Lib.HilbertModularForms.K1`, `Lib.HilbertModularForms.K0`: congruence levels `K₁(𝔫)` and
  `K₀(𝔫)` reusing Tau Ceti's `level1` and `level0`.
* `Lib.HilbertModularForms.scalarGL`, `Lib.HilbertModularForms.diagGL`,
  `Lib.HilbertModularForms.unipotentAdd`: standard matrix embeddings.
* `Lib.HilbertModularForms.narrowRayModulus`, `Lib.HilbertModularForms.NarrowRayClassGroup`: the
  narrow ray modulus `𝔫 · ∞_all` and its ray class group `G_𝔫^+`.
* `Lib.HilbertModularForms.idealIdele`, `Lib.HilbertModularForms.primeToIdele`: finite idele
  representatives of fractional ideals (with `= 1` at primes dividing `𝔫` for prime-to-`𝔫` ideals).
* `Lib.HilbertModularForms.charOnIdeal`: extension of a narrow ray class character to all integral
  ideals by `0` outside the prime-to-`𝔫` ideals (DK eq. (97)).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- The diagonal embedding `GL₂(F) →* GL₂(𝔸ᶠ)`. -/
def diagEmb : GL (Fin 2) F →* GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
  Matrix.GeneralLinearGroup.map (algebraMap F 𝔸ᶠ[𝓞 F, F])

/-- The congruence level `K₁(𝔫) ≤ GL₂(𝔸ᶠ)`: integral matrices with `c ∈ 𝔫Ô` and `d - 1 ∈ 𝔫Ô`. -/
abbrev K1 (𝔫 : (Ideal (𝓞 F))⁰) : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :=
  IsDedekindDomain.FiniteAdeleRing.level1 F 𝔫.1

/-- The congruence level `K₀(𝔫) ≤ GL₂(𝔸ᶠ)`: integral matrices with `c ∈ 𝔫Ô`. -/
abbrev K0 (𝔫 : (Ideal (𝓞 F))⁰) : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :=
  IsDedekindDomain.FiniteAdeleRing.level0 F 𝔫.1

/-- Scalar matrix embedding `𝔸ᶠˣ →* GL₂(𝔸ᶠ)`. -/
def scalarGL : 𝔸ᶠ[𝓞 F, F]ˣ →* GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
  Matrix.GeneralLinearGroup.scalar (Fin 2)

/-- Diagonal matrix `diag(a, b) ∈ GL₂(𝔸ᶠ)`. -/
def diagGL (a b : 𝔸ᶠ[𝓞 F, F]ˣ) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
  TauCeti.diagGL ![a, b]

/-- Upper-triangular unipotent embedding `F → GL₂(F)`, `β ↦ [[1, β], [0, 1]]`. -/
def unipotentAdd : Multiplicative F →* GL (Fin 2) F :=
  (Matrix.GeneralLinearGroup.upperRightHom (R := F)).toMonoidHom

/-- The narrow ray modulus `𝔫 · ∞_all` (DK §7.2.6): finite part `𝔫` and all real infinite places. -/
def narrowRayModulus (𝔫 : (Ideal (𝓞 F))⁰) : Modulus F :=
  { Modulus.ofIdeal 𝔫.1 (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2) with
    infinitePart := (narrowModulus F).infinitePart }

/-- The narrow ray class group `G_𝔫^+` of conductor `𝔫` (DK §7.2.6). -/
abbrev NarrowRayClassGroup (𝔫 : (Ideal (𝓞 F))⁰) : Type _ :=
  RayClassGroup (narrowRayModulus 𝔫)

/-- A chosen finite idele representing an invertible fractional ideal `I`. -/
def idealIdele (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : 𝔸ᶠ[𝓞 F, F]ˣ :=
  Classical.epsilon fun x : 𝔸ᶠ[𝓞 F, F]ˣ ↦ toFractionalIdeal x = I

/-- A chosen finite idele representing a fractional ideal `𝔞` prime to `𝔫`, equal to `1` at every
finite place dividing `𝔫`. -/
def primeToIdele (𝔫 : (Ideal (𝓞 F))⁰)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) : 𝔸ᶠ[𝓞 F, F]ˣ :=
  Classical.epsilon fun x : 𝔸ᶠ[𝓞 F, F]ˣ ↦
    toFractionalIdeal x = (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → (x : 𝔸ᶠ[𝓞 F, F]) v = 1

/-- Evaluate a narrow ray class character `ψ : G_𝔫^+ →* Aˣ` on an arbitrary integral ideal `𝔞`,
returning `0` when `𝔞` is zero or not coprime to `𝔫` (DK eq. (97)). -/
def charOnIdeal {A : Type*} [CommRing A] {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) (𝔞 : Ideal (𝓞 F)) : A :=
  open Classical in
  if h : 𝔞 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) then
    (ψ (idealClass (narrowRayModulus 𝔫) ⟨𝔞, h⟩) : A)
  else
    0

/-! ### Basic lemmas -/

@[simp]
theorem narrowRayModulus_finitePart (𝔫 : (Ideal (𝓞 F))⁰) :
    (narrowRayModulus 𝔫).finitePart = 𝔫.1 :=
  rfl

theorem narrowRayModulus_dvd_mul (𝔫 𝔮 : (Ideal (𝓞 F))⁰) :
    narrowRayModulus 𝔫 ∣ narrowRayModulus (𝔫 * 𝔮) :=
  Modulus.dvd_iff.mpr ⟨dvd_mul_right _ _, Finset.Subset.refl _⟩

theorem toFractionalIdeal_idealIdele (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    toFractionalIdeal (idealIdele I) = I :=
  Classical.epsilon_spec (toFractionalIdeal_surjective I)

theorem exists_primeToIdele (𝔫 : (Ideal (𝓞 F))⁰)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) :
    ∃ x : 𝔸ᶠ[𝓞 F, F]ˣ,
      toFractionalIdeal x = (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ∧
        ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → (x : 𝔸ᶠ[𝓞 F, F]) v = 1 := by
  classical
  obtain ⟨x₀, hx₀⟩ := toFractionalIdeal_surjective (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
  let S : Finset (HeightOneSpectrum (𝓞 F)) := (narrowRayModulus 𝔫).support
  let f : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F :=
    fun v ↦ if v ∈ S then 1 else (x₀ : 𝔸ᶠ[𝓞 F, F]) v
  have hint : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      f v ∈ v.adicCompletionIntegers F := by
    filter_upwards [eventually_valued_coe_units_apply_eq_one x₀] with v hv
    by_cases hvs : v ∈ S
    · simp [f, hvs, one_mem]
    · simp [f, hvs, HeightOneSpectrum.mem_adicCompletionIntegers, hv]
  let b : 𝔸ᶠ[𝓞 F, F] := ⟨f, hint⟩
  have hbapp (v : HeightOneSpectrum (𝓞 F)) : b v = f v := rfl
  have hunit : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, Valued.v (b v) = 1 := by
    filter_upwards [eventually_valued_coe_units_apply_eq_one x₀] with v hv
    rw [hbapp]
    by_cases hvs : v ∈ S
    · simp [f, hvs]
    · simp [f, hvs, hv]
  have hb : IsUnit b := isUnit_iff.mpr ⟨fun v ↦ by
    rw [hbapp]
    by_cases hvs : v ∈ S
    · simp [f, hvs]
    · simp [f, hvs, coe_units_apply_ne_zero x₀ v], hunit⟩
  refine ⟨hb.unit, ?_, fun v hv ↦ ?_⟩
  · have hord (v : HeightOneSpectrum (𝓞 F)) : adicOrd hb.unit v = adicOrd x₀ v := by
      by_cases hvs : v ∈ S
      · have hzero : adicOrd x₀ v = 0 := by
          rw [← count_coe_toFractionalIdeal x₀ v, hx₀]
          exact TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp 𝔞.property v hvs
        rw [adicOrd_def, IsUnit.unit_spec, hbapp, show f v = 1 by simp [f, hvs], map_one,
          WithZero.log_one, neg_zero, hzero]
      · simp [adicOrd_def, hbapp, f, hvs]
    rw [toFractionalIdeal_apply]
    simp_rw [hord]
    rw [← toFractionalIdeal_apply, hx₀]
  · have hvs : v ∈ S := (Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mpr hv
    change b v = 1
    simp [hbapp, f, hvs]

theorem toFractionalIdeal_primeToIdele (𝔫 : (Ideal (𝓞 F))⁰)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) :
    toFractionalIdeal (primeToIdele 𝔫 𝔞) = (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :=
  (Classical.epsilon_spec (exists_primeToIdele 𝔫 𝔞)).1

theorem primeToIdele_apply_eq_one (𝔫 : (Ideal (𝓞 F))⁰)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    {v : HeightOneSpectrum (𝓞 F)} (hv : v.asIdeal ∣ 𝔫.1) :
    ((primeToIdele 𝔫 𝔞 : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = 1 :=
  (Classical.epsilon_spec (exists_primeToIdele 𝔫 𝔞)).2 v hv

theorem det_K1 (𝔫 : (Ideal (𝓞 F))⁰) :
    (K1 𝔫).map Matrix.GeneralLinearGroup.det = integralUnits (𝓞 F) F :=
  map_det_level1 F 𝔫.1

theorem diagGL_mem_K1_of_mem_integralUnits (𝔫 : (Ideal (𝓞 F))⁰)
    {u : 𝔸ᶠ[𝓞 F, F]ˣ} (hu : u ∈ integralUnits (𝓞 F) F) :
    diagGL u 1 ∈ K1 𝔫 := by
  rw [← range_units_map_val_eq_integralUnits] at hu
  obtain ⟨u₀, hu₀⟩ := hu
  have heq : integralGL F (Fin 2) (TauCeti.diagGL ![u₀, 1]) = diagGL u 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagGL, ← hu₀]
  rw [← heq]
  exact integralGL_diagGL_mem_level1 𝔫.1 u₀

theorem scalarGL_mem_K1_of_sub_one_mem (𝔫 : (Ideal (𝓞 F))⁰)
    {u : 𝔸ᶠ[𝓞 F, F]ˣ} (hu : u ∈ integralUnits (𝓞 F) F)
    (hcong : (⟨(u : 𝔸ᶠ[𝓞 F, F]), (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1⟩ - 1 :
      integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1) :
    scalarGL u ∈ K1 𝔫 := by
  rw [K1, mem_level1_iff]
  obtain ⟨hu_mem, hu_inv⟩ := mem_integralUnits_iff_val_mem_and_inv_mem.mp hu
  have hg : ∀ i j : Fin 2,
      ((scalarGL u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈
        integralAdeles (𝓞 F) F := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [scalarGL, hu_mem, zero_mem]
  refine ⟨hg, ?_, ?_, ?_⟩
  · intro i j
    have hinv : (↑(scalarGL u)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
        Matrix.diagonal fun _ : Fin 2 ↦ ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) := by
      rw [← map_inv (scalarGL (F := F)) u]
      rfl
    rw [hinv]
    fin_cases i <;> fin_cases j <;> simp [hu_inv, zero_mem]
  · convert Submodule.zero_mem (completedIdeal F 𝔫.1) using 1
    ext
    simp [scalarGL]
  · convert hcong using 1
    congr 1

theorem charOnIdeal_map {A B : Type*} [CommRing A] [CommRing B] {𝔫 : (Ideal (𝓞 F))⁰}
    (φ : A →+* B) (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) (𝔞 : Ideal (𝓞 F)) :
    φ (charOnIdeal ψ 𝔞) = charOnIdeal ((Units.map φ.toMonoidHom).comp ψ) 𝔞 := by
  classical
  by_cases h : 𝔞 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫)
  · simp [charOnIdeal, h]
  · simp [charOnIdeal, h]

theorem charOnIdeal_eq_zero_of_not_coprime {A : Type*} [CommRing A] {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) {𝔞 : Ideal (𝓞 F)}
    (h : 𝔞 ∉ integralIdealsPrimeTo (narrowRayModulus 𝔫)) :
    charOnIdeal ψ 𝔞 = 0 := by
  classical
  simp [charOnIdeal, h]

end Lib.HilbertModularForms
