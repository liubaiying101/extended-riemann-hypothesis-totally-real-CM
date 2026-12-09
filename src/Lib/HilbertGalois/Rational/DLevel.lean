module

public import Lib.HilbertGalois.Rational.LiftChar
public import Lib.HilbertModularForms.Interface.HilbertNewforms
import Mathlib.Tactic.TypeStar

/-!
# The level `𝔫 · (d)` and its nebentypus

The explicit theta-kernel lift has Iwahori level at the ramified prime `𝔭_d` of `K_d = ℚ(√d)`, so
the Saito–Shintani lift is produced at level `liftLevel d (dLevel d 𝔫) = 𝔫 𝓞_{K_d} · (d)` with
nebentypus `liftChar d (dLevel d 𝔫) (dLevelChar d 𝔫 ψ)`.

* `dLevel d 𝔫 = 𝔫 · (d)` (`= 𝔫` if `d = 0`), `dLevelChar d 𝔫 ψ = ψ ∘ (G_{𝔫 d}^+ → G_𝔫^+)`.
* `charOnIdeal_liftChar_dLevel`: on primes `w ∤ 𝔫 d 𝓞_{K_d}` the two lifted characters agree.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms
  TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace Lib.HilbertGalois.Rational

/-- The level `𝔫 · (d)` (`𝔫` if `d = 0`). -/
def dLevel (d : ℕ) (𝔫 : (Ideal (𝓞 ℚ))⁰) : (Ideal (𝓞 ℚ))⁰ :=
  if h : d = 0 then 𝔫 else
    𝔫 * ⟨Ideal.span {(d : 𝓞 ℚ)}, mem_nonZeroDivisors_of_ne_zero (by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast h)⟩

theorem dvd_dLevel (d : ℕ) (𝔫 : (Ideal (𝓞 ℚ))⁰) : 𝔫.1 ∣ (dLevel d 𝔫).1 := by
  unfold dLevel
  split_ifs with h
  · exact dvd_rfl
  · exact ⟨_, rfl⟩

/-- The nebentypus `ψ` viewed modulo `𝔫 · (d)`. -/
def dLevelChar {A : Type*} [CommRing A] (d : ℕ) (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) : NarrowRayClassGroup (dLevel d 𝔫) →* Aˣ :=
  ψ.comp (narrowClassMap (dvd_dLevel d 𝔫))

theorem not_dvd_dLevel {d : ℕ} (hd : d ≠ 0) {𝔫 : (Ideal (𝓞 ℚ))⁰} {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : ¬ v.asIdeal ∣ 𝔫.1) (hvd : (d : 𝓞 ℚ) ∉ v.asIdeal) :
    ¬ v.asIdeal ∣ (dLevel d 𝔫).1 := by
  intro hdvd
  simp only [dLevel, hd, ↓reduceDIte, Submonoid.coe_mul] at hdvd
  rcases (Ideal.prime_of_isPrime v.ne_bot v.isPrime).dvd_or_dvd hdvd with h | h
  · exact hv h
  · exact hvd (Ideal.dvd_iff_le.mp h (Ideal.subset_span rfl))

theorem liftLevel_dvd_liftLevel_dLevel (d : ℕ) (𝔫 : (Ideal (𝓞 ℚ))⁰) :
    (liftLevel d 𝔫).1 ∣ (liftLevel d (dLevel d 𝔫)).1 :=
  Ideal.dvd_iff_le.mpr (Ideal.map_mono (Ideal.dvd_iff_le.mp (dvd_dLevel d 𝔫)))

theorem charOnIdeal_comp_narrowClassMap_of_mem {F : Type*} [Field F] [NumberField F]
    {A : Type*} [CommRing A] {𝔪 𝔫 : (Ideal (𝓞 F))⁰} (hdiv : 𝔪.1 ∣ 𝔫.1)
    (χ : NarrowRayClassGroup 𝔪 →* Aˣ) {I : Ideal (𝓞 F)}
    (hI : I ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫)) :
    charOnIdeal (χ.comp (narrowClassMap hdiv)) I = charOnIdeal χ I := by
  have hmod : narrowRayModulus 𝔪 ∣ narrowRayModulus 𝔫 :=
    Modulus.dvd_iff.mpr ⟨hdiv, Finset.Subset.refl _⟩
  have hm : I ∈ integralIdealsPrimeTo (narrowRayModulus 𝔪) := by
    have h := (integralIdealsPrimeToInclusion hmod ⟨I, hI⟩).2
    rwa [coe_integralIdealsPrimeToInclusion] at h
  simp only [charOnIdeal, hI, hm, ↓reduceDIte, MonoidHom.comp_apply, narrowClassMap]
  congr 2
  rw [classMap_idealClass]
  exact congrArg (idealClass (narrowRayModulus 𝔪))
    (Subtype.ext (coe_integralIdealsPrimeToInclusion _ _))

/-- On primes `w ∤ 𝔫 d 𝓞_{K_d}`, `(ψ' ∘ N)(w) = (ψ ∘ N)(w)` for `ψ' = dLevelChar d 𝔫 ψ`. -/
theorem charOnIdeal_liftChar_dLevel {A : Type*} [CommRing A] (d : ℕ) (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) (w : HeightOneSpectrum (𝓞 (realQuadField d)))
    (hw : ¬ w.asIdeal ∣ (liftLevel d (dLevel d 𝔫)).1) :
    charOnIdeal (liftChar d (dLevel d 𝔫) (dLevelChar d 𝔫 ψ)) w.asIdeal =
      charOnIdeal (liftChar d 𝔫 ψ) w.asIdeal := by
  have hw' : ¬ w.asIdeal ∣ (liftLevel d 𝔫).1 :=
    fun h ↦ hw (h.trans (liftLevel_dvd_liftLevel_dLevel d 𝔫))
  rw [charOnIdeal_liftChar d (dLevel d 𝔫) _ w hw, charOnIdeal_liftChar d 𝔫 ψ w hw', dLevelChar]
  exact charOnIdeal_comp_narrowClassMap_of_mem (dvd_dLevel d 𝔫) ψ
    (absNorm_mem_integralIdealsPrimeTo d (dLevel d 𝔫)
      (prime_mem_integralIdealsPrimeTo_of_not_dvd hw))

end Lib.HilbertGalois.Rational
