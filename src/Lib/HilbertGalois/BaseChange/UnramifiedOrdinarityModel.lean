module

public import Lib.GaloisRep.Main.LocalConditions
import Lib.HilbertGalois.Local.HodgeJumpsBridge
import Lib.PadicHodge.Crystalline.HodgeTateJumps
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Auxiliary model representation for `UnramifiedOrdinarity`

Extracts the diagonal cyclotomic model representation `unramModelRep` and its Hodge–Tate jump
bounds over a free coefficient field `K' / ℚ_[ℓ]` so `UnramifiedOrdinarity` stays fast and clean.
-/

@[expose] public section

noncomputable section

open NumberField Polynomial
open scoped NumberField

namespace Lib.HilbertGalois.BaseChange

def unramModelRep {ℓ : ℕ} [New.ThePrime ℓ]
    {F : Type} [Field F] [Algebra F New.Ω] {A : New.ClosurePlace}
    [New.GaloisRep.PadicPlaceEmbedding F A ℓ]
    {K' : Type} [Field K'] [Algebra ℤ_[ℓ] K'] (k : ℕ) :
    Representation K' (New.decompGroup Gal(New.Ω/F) A) (Fin 2 → K') where
  toFun g :=
    ⟨⟨fun x ↦ ![x 0, ((New.Period.χ g ^ (-((k : ℤ) - 1)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x 1],
      fun x y ↦ by
        funext i; fin_cases i
        · rfl
        · exact smul_add (((New.Period.χ g ^ (-((k : ℤ) - 1)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) (x 1) (y 1)⟩,
      fun c x ↦ by
        funext i; fin_cases i
        · rfl
        · exact smul_comm (((New.Period.χ g ^ (-((k : ℤ) - 1)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) c (x 1)⟩
  map_one' := by
    apply LinearMap.ext; intro x; funext i; fin_cases i
    · rfl
    · change ((New.Period.χ (1 : New.decompGroup Gal(New.Ω/F) A) ^ (-((k : ℤ) - 1)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x 1 = x 1
      rw [map_one, one_zpow, Units.val_one, one_smul]
  map_mul' := fun g h ↦ by
    apply LinearMap.ext; intro x; funext i; fin_cases i
    · rfl
    · change ((New.Period.χ (g * h) ^ (-((k : ℤ) - 1)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x 1 =
        ((New.Period.χ g ^ (-((k : ℤ) - 1)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) •
          (((New.Period.χ h ^ (-((k : ℤ) - 1)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x 1)
      rw [map_mul, mul_zpow, Units.val_mul, smul_smul]

lemma unramModelRep_hasJumps {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {F : Type} [Field F] [Algebra F New.Ω] {A : New.ClosurePlace}
    [New.GaloisRep.PadicPlaceEmbedding F A ℓ]
    {K' : Type} [Field K'] [Algebra ℤ_[ℓ] K'] [Algebra ℚ_[ℓ] K']
    [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] K'] [Module.Finite ℚ_[ℓ] K']
    (k : ℕ) (γ : K' →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) :
    New.Period.HasJumps (unramModelRep (F := F) (A := A) (K' := K') k) γ {0, (k : ℤ) - 1} := by
  have _ : Algebra.IsAlgebraic ℤ_[ℓ] K' :=
    IsFractionRing.comap_isAlgebraic_iff.mpr (Algebra.IsAlgebraic.of_finite ℚ_[ℓ] K')
  let k_vec : Fin 2 → ℤ := ![0, (k : ℤ) - 1]
  have h_rows : ∀ᶠ g : New.decompGroup Gal(New.Ω/F) A in New.Period.nearOne _, ∀ i l : Fin 2,
      ((1 : GL (Fin 2) ℂ_[ℓ]).val *
        ((unramModelRep (F := F) (A := A) (K' := K') k g).toMatrix
          (Pi.basisFun K' (Fin 2)) (Pi.basisFun K' (Fin 2))).map γ) i l =
        ((New.Period.χ g ^ (-k_vec i) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • New.Period.toGp g •
          (1 : GL (Fin 2) ℂ_[ℓ]) i l :=
    Filter.Eventually.of_forall fun g i l ↦ by
      fin_cases i <;> fin_cases l <;>
        simp [unramModelRep, k_vec, Algebra.smul_def]
  simpa [k_vec, Fin.univ_succ, Multiset.insert_eq_cons] using
    (New.Period.hasJumps_of_rows (Pi.basisFun K' (Fin 2)) (1 : GL (Fin 2) ℂ_[ℓ]) k_vec h_rows).1

lemma unramModelRep_nonneg {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {F : Type} [Field F] [Algebra F New.Ω] {A : New.ClosurePlace}
    [New.GaloisRep.PadicPlaceEmbedding F A ℓ]
    {K' : Type} [Field K'] [Algebra ℤ_[ℓ] K'] [Algebra ℚ_[ℓ] K']
    [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] K'] [Module.Finite ℚ_[ℓ] K']
    (k : ℕ) (hk3 : 3 ≤ k) :
    ∀ u : ℤ, New.Period.jump (New.Period.overZp (unramModelRep (F := F) (A := A) (K' := K') k))
      (Algebra.ofId ℤ_[ℓ] ℂ_[ℓ]) u ≠ 0 → 0 ≤ u := by
  intro u hu
  rw [← Local.jump_overQp_eq_jump_overZp] at hu
  let k_vec : Fin 2 → ℤ := ![0, (k : ℤ) - 1]
  let τ : Fin 2 → Representation ℚ_[ℓ] (New.decompGroup Gal(New.Ω/F) A) (Fin 1 → K') := fun i ↦
    { toFun := fun g ↦ ⟨⟨fun x ↦ ((New.Period.χ g ^ (-k_vec i) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x,
        fun x y ↦ smul_add _ x y⟩, fun c x ↦ smul_comm _ c x⟩
      map_one' := by
        apply LinearMap.ext; intro x; funext j
        change ((New.Period.χ (1 : New.decompGroup Gal(New.Ω/F) A) ^ (-k_vec i) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x j = x j
        rw [map_one, one_zpow, Units.val_one, one_smul]
      map_mul' := fun g h ↦ by
        apply LinearMap.ext; intro x; funext j
        change ((New.Period.χ (g * h) ^ (-k_vec i) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x j =
          ((New.Period.χ g ^ (-k_vec i) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) •
            (((New.Period.χ h ^ (-k_vec i) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x j)
        rw [map_mul, mul_zpow, Units.val_mul, smul_smul] }
  let proj : ∀ i : Fin 2, (Fin 2 → K') →ₗ[ℚ_[ℓ]] (Fin 1 → K') :=
    fun i ↦ ⟨⟨fun x _ ↦ x i, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have _ : Algebra.IsAlgebraic ℤ_[ℓ] ℚ_[ℓ] :=
    IsFractionRing.comap_isAlgebraic_iff.mpr (Algebra.IsAlgebraic.of_finite ℚ_[ℓ] ℚ_[ℓ])
  obtain ⟨i, hi⟩ := New.Period.exists_jump_of_jointly_injective (τ := τ)
    (fun i ↦ New.Period.isAdmissible_of_cyclotomicGp_zpow (ρ := τ i) (-k_vec i) fun _ _ ↦ rfl)
    proj (fun i g x ↦ by
      funext _; fin_cases i
      · change x 0 = ((New.Period.χ g ^ (-k_vec 0) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x 0
        have h0 : k_vec 0 = 0 := rfl
        rw [h0, neg_zero, zpow_zero, Units.val_one, one_smul]
      · rfl) (fun x hx ↦ by funext i; exact congrFun (hx i) 0) hu
  rw [New.Period.hasJumps_of_cyclotomicGp_zpow (ρ := τ i)
    (γ := IsScalarTower.toAlgHom ℤ_[ℓ] ℚ_[ℓ] ℂ_[ℓ]) (-k_vec i) (fun _ _ ↦ rfl) u,
    Multiset.count_replicate] at hi
  split_ifs at hi with h_eq
  · subst h_eq; fin_cases i
    · simp [k_vec]
    · simp [k_vec]; omega
  · exact absurd rfl hi

end Lib.HilbertGalois.BaseChange
