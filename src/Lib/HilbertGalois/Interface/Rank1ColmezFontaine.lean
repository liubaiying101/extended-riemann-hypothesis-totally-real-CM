module

public import Lib.GaloisRep.Main.LocalConditions

/-!
# Rank-1 slope-0 Colmez–Fontaine theorem

Defines `Rank1Slope0ColmezFontaineProp` over `Lib.PadicHodge` (`New.Period.IsCrystalline`,
`New.Period.HasJumps`, `New.Period.IsKilledBy`, `New.GaloisRep.PadicPlaceEmbedding`), extracting the
unique unramified slope-0 line of a crystalline 2-dimensional local Galois representation.
-/

@[expose] public section

noncomputable section

open NumberField Polynomial
open scoped NumberField Matrix

namespace Lib.HilbertGalois

/-- The 1-dimensional determinant representation `g ↦ det(r g)` associated to a 2-dimensional
matrix representation `r : Γ →* GL (Fin 2) K'`, acting on `Fin 1 → K'`. -/
def detMatrixRep {Γ K' : Type*} [Group Γ] [CommRing K'] (r : Γ →* GL (Fin 2) K') :
    Representation K' Γ (Fin 1 → K') :=
  New.Period.matrixRep
    ((Matrix.GeneralLinearGroup.scalar (Fin 1)).comp (Matrix.GeneralLinearGroup.det.comp r))

/-- **Seam `G-#4a` (`Rank1Slope0ColmezFontaineProp`)**: rank-1 slope-0 Colmez–Fontaine theorem
for a crystalline 2-dimensional local Galois representation over a finite extension `K' / ℚ_ℓ`.

For any prime `ℓ` (including `ℓ = 2`), number field `F ⊆ New.Ω`, finite place `v ∣ ℓ` with
`v.q = ℓ ^ fL`, place `A` of `New.Ω` over `v` with local `p`-adic embedding datum
`PadicPlaceEmbedding F A ℓ`, finite coefficient field `K' / ℚ_ℓ` with embedding
`ιK : K' →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ`, and continuous 2D representation
`r : decompGroup Gal(New.Ω/F) A →* GL (Fin 2) K'`:
if `r` is crystalline (`IsCrystalline`), all of its `ℚ_ℓ`-Hodge–Tate jumps are nonnegative, its
Hodge–Tate jumps at the distinguished embedding `K' → ℚ̄_ℓ ↪ ℂ_ℓ` are `{0, k - 1}` (`3 ≤ k`),
and at a geometric Frobenius `s₀` (`IsFrob A v.q s₀⁻¹`) the linearized Frobenius of `r` is killed
by `(X - α)(X - β)` with `‖ιK α‖ = 1` (`v_ℓ(α) = 0`) and `‖ιK β‖ = ℓ ^ (-((k - 1) * fL))`
(`v_ℓ(β) = (k - 1) fL > 0`), while `linearFrob` on `det r` is killed by `X - α β`, then there
exists a **unique** 1-dimensional `decompGroup`-stable `K'`-subspace `V₀ ⊆ K'²` on which
`decompGroup` acts through the unramified character `η` satisfying `η(Frob_A^{geom}) = α`. -/
def Rank1Slope0ColmezFontaineProp : Prop :=
  ∀ (ℓ : ℕ) [New.ThePrime ℓ]
    (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
    (v : New.FinPlace F), (ℓ : 𝓞 F) ∈ v.asIdeal →
    ∀ (A : New.ClosurePlace), New.IsPlaceOver A v →
    ∀ [New.GaloisRep.PadicPlaceEmbedding F A ℓ]
    (fL : ℕ), v.q = ℓ ^ fL →
    ∀ (K' : Type) [Field K'] [Algebra ℤ_[ℓ] K'] [Algebra ℚ_[ℓ] K']
    [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] K'] [Module.Finite ℚ_[ℓ] K']
    (ιK : K' →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    (r : New.decompGroup Gal(New.Ω/F) A →* GL (Fin 2) K'),
    Continuous (fun g : New.decompGroup Gal(New.Ω/F) A ↦
      (r g : Matrix (Fin 2) (Fin 2) K').map ιK) →
    New.Period.IsCrystalline (New.Period.matrixRep r) →
    (∀ u : ℤ,
      New.Period.jump (New.Period.overZp (New.Period.matrixRep r))
        (Algebra.ofId ℤ_[ℓ] ℂ_[ℓ]) u ≠ 0 → 0 ≤ u) →
    ∀ (k : ℕ), 3 ≤ k →
    New.Period.HasJumps (New.Period.matrixRep r)
      ((IsScalarTower.toAlgHom ℤ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ]).comp (ιK.restrictScalars ℤ_[ℓ]))
      {0, (k : ℤ) - 1} →
    ∀ (α β : K'),
    ‖ιK α‖ = 1 →
    ‖ιK β‖ = (ℓ : ℝ) ^ (-(((k - 1) * fL : ℕ) : ℤ)) →
    ∀ (s₀ : New.decompGroup Gal(New.Ω/F) A), New.IsFrob A v.q s₀.val⁻¹ →
    New.Period.IsKilledBy (New.Period.matrixRep r) s₀ fL
      ((X - C α) * (X - C β)) →
    New.Period.IsKilledBy (detMatrixRep r) s₀ fL (X - C (α * β)) →
    ∃! V₀ : Submodule K' (Fin 2 → K'),
      Module.finrank K' V₀ = 1 ∧
      ∃ η : New.decompGroup Gal(New.Ω/F) A →* K'ˣ,
        (∀ (g : New.decompGroup Gal(New.Ω/F) A), ∀ x ∈ V₀,
          (r g : Matrix (Fin 2) (Fin 2) K') *ᵥ x = (η g : K') • x) ∧
        (∀ g : New.decompGroup Gal(New.Ω/F) A,
          g.val ∈ New.inertiaGroup Gal(New.Ω/F) A → η g = 1) ∧
        (∀ s : New.decompGroup Gal(New.Ω/F) A,
          New.IsFrob A v.q s.val⁻¹ → (η s : K') = α)

end Lib.HilbertGalois
