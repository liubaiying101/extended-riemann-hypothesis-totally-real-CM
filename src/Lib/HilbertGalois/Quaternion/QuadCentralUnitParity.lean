module

public import Lib.HilbertGalois.Quaternion.SplitQuadExtensionBase
import Lib.ClassField.Places.ProfiniteGalois
import Lib.HilbertGalois.Quaternion.QuadTwistedActionBase
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.TypeStar

/-!
# Central-unit parity on `F₀ = F(√d)` from central-unit parity on `F`

* `scalarGL_unit_mem_K1_iff`: for a unit `ε` of `𝓞 E`, the scalar matrix `ε` lies in `K₁(𝔪)` iff
  `ε ≡ 1 mod 𝔪`.
* `quadExt_centralUnit_parity`: if every central unit `ε` of `K₁(𝔫)` over `F` has positive norm or
  `k` is even (hypothesis `hZ` of the Bergman trace formula over `F`), then the same holds for the
  central units of `K₁(𝔫 𝓞_{F₀})` over `F₀`. The relative norm `η = N_{F₀/F}(ε) = ε σ(ε)` is a
  unit of `𝓞 F` with `η ≡ 1 mod 𝔫` and `N_{F/ℚ}(η) = N_{F₀/ℚ}(ε)`.
-/

@[expose] public section
noncomputable section

open NumberField Lib.HilbertModularForms IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

/-- The scalar matrix of a global unit `ε` lies in `K₁(𝔪)` iff `ε ≡ 1 mod 𝔪`. -/
theorem scalarGL_unit_mem_K1_iff {E : Type*} [Field E] [NumberField E] (𝔪 : (Ideal (𝓞 E))⁰)
    (ε : (𝓞 E)ˣ) :
    scalarGL (Units.map (algebraMap (𝓞 E) 𝔸ᶠ[𝓞 E, E]).toMonoidHom ε) ∈ K1 𝔪 ↔
      (ε : 𝓞 E) - 1 ∈ 𝔪.1 := by
  have h𝔪 : 𝔪.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
  set u := Units.map (algebraMap (𝓞 E) 𝔸ᶠ[𝓞 E, E]).toMonoidHom ε with hu
  have hval : (u : 𝔸ᶠ[𝓞 E, E]) = algebraMap (𝓞 E) 𝔸ᶠ[𝓞 E, E] (ε : 𝓞 E) := rfl
  have hmem : (u : 𝔸ᶠ[𝓞 E, E]) ∈ integralAdeles (𝓞 E) E := by
    rw [hval]; exact (integralAdeles (𝓞 E) E).algebraMap_mem _
  have hinv : ((u⁻¹ : 𝔸ᶠ[𝓞 E, E]ˣ) : 𝔸ᶠ[𝓞 E, E]) ∈ integralAdeles (𝓞 E) E := by
    rw [hu, ← map_inv]; exact (integralAdeles (𝓞 E) E).algebraMap_mem _
  have hint : u ∈ integralUnits (𝓞 E) E :=
    mem_integralUnits_iff_val_mem_and_inv_mem.mpr ⟨hmem, hinv⟩
  have hkey : ((⟨(u : 𝔸ᶠ[𝓞 E, E]), hmem⟩ - 1 : integralAdeles (𝓞 E) E) ∈
      completedIdeal E 𝔪.1) ↔ (ε : 𝓞 E) - 1 ∈ 𝔪.1 := by
    rw [← algebraMap_mem_completedIdeal_iff (K := E) h𝔪]
    have e : (⟨(u : 𝔸ᶠ[𝓞 E, E]), hmem⟩ - 1 : integralAdeles (𝓞 E) E) =
        algebraMap (𝓞 E) (integralAdeles (𝓞 E) E) ((ε : 𝓞 E) - 1) := by
      apply Subtype.ext
      rw [map_sub, map_one]
      rfl
    rw [e]
  constructor
  · intro h
    obtain ⟨hg, -, -, h11⟩ := mem_level1_iff.mp h
    have e11 : ((scalarGL u : GL (Fin 2) 𝔸ᶠ[𝓞 E, E]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 E, E]) 1 1 =
        (u : 𝔸ᶠ[𝓞 E, E]) := by
      simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar]
    have hsub : (⟨_, hg 1 1⟩ : integralAdeles (𝓞 E) E) = ⟨(u : 𝔸ᶠ[𝓞 E, E]), hmem⟩ :=
      Subtype.ext e11
    rw [hsub] at h11
    exact hkey.mp h11
  · intro h
    exact scalarGL_mem_K1_of_sub_one_mem 𝔪 hint (hkey.mpr h)

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- **Central-unit parity descends along `F₀ / F`.** -/
theorem quadExt_centralUnit_parity {d k : ℕ}
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    (ε : (𝓞 (quadExtField F d))ˣ)
    (hε : scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫)) :
    0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k := by
  let σ' : 𝓞 (quadExtField F d) ≃+* 𝓞 (quadExtField F d) :=
    NumberField.RingOfIntegers.mapRingEquiv (quadExtGalAut F d).toRingEquiv
  let η : (𝓞 F)ˣ := Units.map
    (NumberField.RingOfIntegers.norm F : 𝓞 (quadExtField F d) →* 𝓞 F) ε
  have hε1 : (ε : 𝓞 (quadExtField F d)) - 1 ∈ (quadExtLevel F d 𝔫).1 :=
    (scalarGL_unit_mem_K1_iff (quadExtLevel F d 𝔫) ε).mp hε
  have hnorm : algebraMap (𝓞 F) (𝓞 (quadExtField F d)) (η : 𝓞 F) =
      (ε : 𝓞 (quadExtField F d)) * σ' (ε : 𝓞 (quadExtField F d)) :=
    NumberField.RingOfIntegers.ext
      (algebraMap_norm_eq_mul_sigma F h2 hσ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d))
  have hσmem : σ' ((ε : 𝓞 (quadExtField F d)) - 1) ∈ (quadExtLevel F d 𝔫).1 := by
    have h := Ideal.mem_map_of_mem σ'.toRingHom hε1
    rwa [map_quadExtLevel F d 𝔫] at h
  have hmap : algebraMap (𝓞 F) (𝓞 (quadExtField F d)) ((η : 𝓞 F) - 1) ∈
      Ideal.map (algebraMap (𝓞 F) (𝓞 (quadExtField F d))) 𝔫.1 := by
    have e : algebraMap (𝓞 F) (𝓞 (quadExtField F d)) ((η : 𝓞 F) - 1) =
        ((ε : 𝓞 (quadExtField F d)) - 1) * σ' (ε : 𝓞 (quadExtField F d)) +
          σ' ((ε : 𝓞 (quadExtField F d)) - 1) := by
      rw [map_sub, map_one, hnorm, map_sub, map_one]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hε1) hσmem
  have hη1 : (η : 𝓞 F) - 1 ∈ 𝔫.1 := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := 𝓞 (quadExtField F d)) 𝔫.1]
    exact hmap
  rcases hZ η ((scalarGL_unit_mem_K1_iff 𝔫 η).mpr hη1) with h | h
  · left
    have e : Algebra.norm ℚ ((η : 𝓞 F) : F) =
        Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) := by
      rw [show ((η : 𝓞 F) : F) = Algebra.norm F ((ε : 𝓞 (quadExtField F d)) : quadExtField F d)
        from NumberField.RingOfIntegers.coe_norm F _, Algebra.norm_norm]
    rwa [e] at h
  · exact Or.inr h

end Lib.HilbertGalois
