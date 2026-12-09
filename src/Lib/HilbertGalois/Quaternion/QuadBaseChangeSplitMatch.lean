module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
import Lib.HilbertGalois.Quaternion.QuadBaseChangeSplitMatchP04

/-!
# Local twisted-to-ordinary orbital matching at split places (`v = w₁ w₂`)
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- Local Haar-weighted twisted-to-ordinary orbital matching at a **split** place `v = w₁ w₂`. -/
theorem local_twisted_orbital_split (v : New.FinPlace F)
    (K_v : Subgroup (GL (Fin 2) (New.LocField v)))
    (hK_open : IsOpen (K_v : Set (GL (Fin 2) (New.LocField v))))
    (hK_comp : IsCompact (K_v : Set (GL (Fin 2) (New.LocField v))))
    (φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ)
    (hφ₁ : (∀ u ∈ K_v, ∀ g, φ₁ (u * g) = φ₁ g) ∧ (∀ u ∈ K_v, ∀ g, φ₁ (g * u) = φ₁ g) ∧
      Set.Finite {q : GL (Fin 2) (New.LocField v) ⧸ K_v | φ₁ q.out ≠ 0})
    (hφ₂ : (∀ u ∈ K_v, ∀ g, φ₂ (u * g) = φ₂ g) ∧ (∀ u ∈ K_v, ∀ g, φ₂ (g * u) = φ₂ g) ∧
      Set.Finite {q : GL (Fin 2) (New.LocField v) ⧸ K_v | φ₂ q.out ≠ 0})
    (γ₁ γ₂ : GL (Fin 2) (New.LocField v))
    (hreg : ((γ₁ * γ₂ : GL (Fin 2) (New.LocField v)) : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace ^ 2 ≠
      4 * ((γ₁ * γ₂).det : New.LocField v)) :
    let Z_split : Subgroup (GL (Fin 2) (New.LocField v) × GL (Fin 2) (New.LocField v)) :=
      { carrier := {p | p.1 * γ₁ * p.2⁻¹ = γ₁ ∧ p.2 * γ₂ * p.1⁻¹ = γ₂}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦
          ⟨by calc a.1 * b.1 * γ₁ * (a.2 * b.2)⁻¹ = a.1 * (b.1 * γ₁ * b.2⁻¹) * a.2⁻¹ := by group
                _ = a.1 * γ₁ * a.2⁻¹ := by rw [hb.1]
                _ = γ₁ := ha.1,
           by calc a.2 * b.2 * γ₂ * (a.1 * b.1)⁻¹ = a.2 * (b.2 * γ₂ * b.1⁻¹) * a.1⁻¹ := by group
                _ = a.2 * γ₂ * a.1⁻¹ := by rw [hb.2]
                _ = γ₂ := ha.2⟩
        inv_mem' := fun {a} ha ↦
          ⟨by calc a.1⁻¹ * γ₁ * (a.2⁻¹)⁻¹ = a.1⁻¹ * (a.1 * γ₁ * a.2⁻¹) * a.2 := by rw [inv_inv, ha.1]
                _ = γ₁ := by group,
           by calc a.2⁻¹ * γ₂ * (a.1⁻¹)⁻¹ = a.2⁻¹ * (a.2 * γ₂ * a.1⁻¹) * a.1 := by rw [inv_inv, ha.2]
                _ = γ₂ := by group⟩ }
    let Z_prod : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {γ₁ * γ₂}
    ∑' q : DoubleCoset.Quotient (Z_split : Set _) (K_v.prod K_v : Set _),
      commensIndex (maxCompactSubgroup Z_split)
        (Z_split ⊓ (K_v.prod K_v).map (MulAut.conj q.out).toMonoidHom) *
      (φ₁ (q.out.1⁻¹ * γ₁ * q.out.2) * φ₂ (q.out.2⁻¹ * γ₂ * q.out.1)) =
    ∑' q : DoubleCoset.Quotient (Z_prod : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_prod)
        (Z_prod ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      (∑' r : GL (Fin 2) (New.LocField v) ⧸ K_v,
        φ₁ r.out * φ₂ (r.out⁻¹ * (q.out⁻¹ * (γ₁ * γ₂) * q.out))) := by
  exact QBCS.local_twisted_orbital_split F v K_v hK_open hK_comp φ₁ φ₂ hφ₁ hφ₂ γ₁ γ₂ hreg

end Lib.HilbertGalois
