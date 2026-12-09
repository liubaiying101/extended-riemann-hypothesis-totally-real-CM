module

public import Lib.BrumerStark.Interface.OrdinaryHilbertGaloisRepDatum
public import Lib.GaloisRep.Main.LocalConditions
public import Lib.General.LinearAlgebra.MatrixPolynomials
public import Lib.HilbertModularForms.Analytic.Adelic
import Lib.HilbertGalois.Rational.GlueIntegralModel
import Lib.HilbertGalois.Rational.GlueOrdinarity
import Lib.HilbertGalois.Rational.GlueSemisimple

/-!
# Representation-theoretic helpers for `OddRankGlue`

Provides `dualGL2`, `ratAttachedPoly`, `exists_padicIso_compatible`,
`continuous_of_isAdicContinuousRep`, `exists_semisimplification_2d`, `exists_conj_of_trace_eq_2d`,
`exists_integral_model_of_odd_padic`, and `isOrdinaryBasisAt_of_semisimp_conj`, delegating proofs
to `GlueDvrHelpers`, `GlueSemisimple`, `GlueOrdinarity`, and `GlueIntegralModel`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Polynomial
  Lib.HilbertModularForms Lib.BrumerStark
open scoped NumberField nonZeroDivisors Matrix

namespace Lib.HilbertGalois.Rational

/-- Contragredient automorphism `g ↦ (g⁻¹)ᵀ` on `GL₂(R)` preserving characteristic polynomials. -/
def dualGL2 {R : Type*} [CommRing R] : GL (Fin 2) R →* GL (Fin 2) R where
  toFun g :=
    ⟨((g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)ᵀ, (g : Matrix (Fin 2) (Fin 2) R)ᵀ,
     by rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one],
     by rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one]⟩
  map_one' := by apply Units.ext; simp
  map_mul' g h := by
    apply Units.ext
    change (((g * h)⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)ᵀ =
      ((g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)ᵀ * ((h⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)ᵀ
    rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

/-- Degree-2 Hecke polynomial system `X² - ι(a v) X + ι(ψ(v) Nv^{k-1})` over `ℚ`. -/
def ratAttachedPoly {O' : Type*} [CommRing O'] (k : ℕ) (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (ι : O' →+* ℂ) (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ)
    (a : HeightOneSpectrum (𝓞 ℚ) → O') (v : New.FinPlace ℚ) : Polynomial ℂ :=
  X ^ 2 - C (ι (a v)) * X +
    C (ι (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1)))

/-- Compatible `ℤ_[ℓ]`-algebra embedding `j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ` and `New.PadicIso ℓ`
matching `ι : O' →+* ℂ` on any countable subset `S ⊆ O'`
(via `TauCeti.Padic.exists_ringEquiv_complex_apply_algebraMap`). -/
theorem exists_padicIso_compatible {ℓ : ℕ} [New.ThePrime ℓ]
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (ι : O' →+* ℂ) (hι : Function.Injective ι) {S : Set O'} (hS : S.Countable) :
    ∃ (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) (ιp : New.PadicIso ℓ),
      ∀ x ∈ S, ιp.ιℓ (ι x) = j x :=
  exists_padicIso_compatible_aux ι hι hS

/-- `IsAdicContinuousRep ρ` implies `Continuous (map j ∘ ρ)` for any `j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ`. -/
theorem continuous_of_isAdicContinuousRep {ℓ : ℕ} [New.ThePrime ℓ]
    {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)
    {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'} (hcont : IsAdicContinuousRep ρ) :
    Continuous ((Matrix.GeneralLinearGroup.map j.toRingHom).comp ρ) :=
  continuous_of_isAdicContinuousRep_aux j hcont

/-- Continuous 2D semisimplification preserving charpoly and kernel; either `r_ss = r` (already
semisimple) or `r_ss` is conjugate to a diagonal representation `diag(χ₁, χ₂)`. -/
theorem exists_semisimplification_2d {ℓ : ℕ} [New.ThePrime ℓ]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (r : G →* GL (Fin 2) (PadicAlgCl ℓ)) (hr : Continuous r) :
    ∃ r_ss : G →* GL (Fin 2) (PadicAlgCl ℓ),
      Continuous r_ss ∧ New.IsTraceNondeg r_ss ∧
      (∀ g : G, (r_ss g).val.charpoly = (r g).val.charpoly) ∧
      (∀ g : G, r g = 1 → r_ss g = 1) ∧
      (r_ss = r ∨ ∃ Q : GL (Fin 2) (PadicAlgCl ℓ),
        ∀ g : G, (Q * r_ss g * Q⁻¹).val 1 0 = 0 ∧ (Q * r_ss g * Q⁻¹).val 0 1 = 0) :=
  exists_semisimplification_2d_aux r hr

/-- 2D Brauer–Nesbitt via `New.IsTraceNondeg.exists_conj_of_trace_eq`. -/
theorem exists_conj_of_trace_eq_2d {ℓ : ℕ} [New.ThePrime ℓ] {G : Type} [Group G]
    {r₁ r₂ : G →* GL (Fin 2) (PadicAlgCl ℓ)}
    (h₁ : New.IsTraceNondeg r₁) (h₂ : New.IsTraceNondeg r₂)
    (htr : ∀ g : G, (r₁ g).val.trace = (r₂ g).val.trace) :
    ∃ P : GL (Fin 2) (PadicAlgCl ℓ), ∀ g : G, r₁ g = P * r₂ g * P⁻¹ :=
  exists_conj_of_trace_eq_2d_aux h₁ h₂ htr

/-- Odd 2D descent to `GL₂(O')` (`diag(1, -1)` descent to `FractionRing O'` + invariant DVR lattice). -/
theorem exists_integral_model_of_odd_padic {ℓ : ℕ} [New.ThePrime ℓ] (hℓ_odd : Odd ℓ)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)
    (R : New.GalRep ℓ ℚ (Fin 2)) (hR_cont : Continuous R) (hR_nd : New.IsTraceNondeg R)
    (htr : ∀ g : Gal(New.Ω/ℚ), ∃ t : O', (R g).val.trace = j t)
    (hodd : ∃ c : Gal(New.Ω/ℚ), c ^ 2 = 1 ∧ (R c).val.det = -1) :
    ∃ (ρ : Gal(New.Ω/ℚ) →* GL (Fin 2) O') (P : GL (Fin 2) (PadicAlgCl ℓ)),
      IsAdicContinuousRep ρ ∧
      ∀ g : Gal(New.Ω/ℚ), Matrix.GeneralLinearGroup.map j.toRingHom (ρ g) = P * R g * P⁻¹ :=
  exists_integral_model_of_odd_padic_aux hℓ_odd j R hR_cont hR_nd htr hodd

/-- Descent of `IsOrdinaryBasisAt` across `decompGroup Gal(New.Ω/ℚ) A ≤ K.fixingSubgroup` when
`map j ∘ ρ` on `K.fixingSubgroup` is conjugate to a semisimplification of `map j ∘ ρ₀` (either
`map j ∘ ρ₀` itself or diagonalized with matching charpoly). -/
theorem isOrdinaryBasisAt_of_semisimp_conj {ℓ : ℕ} [New.ThePrime ℓ]
    {K : IntermediateField ℚ New.Ω} [NumberField K]
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (A : ValuationSubring New.Ω) (hA : New.IsPlaceOver A v)
    (hdec : New.decompGroup Gal(New.Ω/ℚ) A ≤ K.fixingSubgroup) (u : O')
    {ρ : Gal(New.Ω/ℚ) →* GL (Fin 2) O'} {ρ₀ : Gal(New.Ω/K) →* GL (Fin 2) O'}
    (hconj :
      (∃ P : GL (Fin 2) (PadicAlgCl ℓ), ∀ g : K.fixingSubgroup,
        Matrix.GeneralLinearGroup.map j.toRingHom (ρ g.val) =
          P * Matrix.GeneralLinearGroup.map j.toRingHom (ρ₀ (K.fixingSubgroupEquiv g)) * P⁻¹) ∨
      ((∀ g : K.fixingSubgroup,
          (ρ g.val : Matrix (Fin 2) (Fin 2) O').charpoly =
            (ρ₀ (K.fixingSubgroupEquiv g) : Matrix (Fin 2) (Fin 2) O').charpoly) ∧
        ∃ Q : GL (Fin 2) (PadicAlgCl ℓ), ∀ g : K.fixingSubgroup,
          (Q * Matrix.GeneralLinearGroup.map j.toRingHom (ρ g.val) * Q⁻¹).val 1 0 = 0 ∧
          (Q * Matrix.GeneralLinearGroup.map j.toRingHom (ρ g.val) * Q⁻¹).val 0 1 = 0))
    (hord : ∃ M₀ : GL (Fin 2) (FractionRing O'),
      IsOrdinaryBasisAt ρ₀ A (Ideal.absNorm v.asIdeal) u M₀) :
    ∃ M : GL (Fin 2) (FractionRing O'),
      IsOrdinaryBasisAt ρ A (Ideal.absNorm v.asIdeal) u M :=
  isOrdinaryBasisAt_of_semisimp_conj_aux j v A hA hdec u hconj hord

end Lib.HilbertGalois.Rational
