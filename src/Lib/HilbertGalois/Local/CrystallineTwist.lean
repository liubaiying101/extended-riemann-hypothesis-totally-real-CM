module

public import Lib.HilbertGalois.Interface.Rank1ColmezFontaine
import Lib.HilbertGalois.Local.CrystallineChar
import Lib.HilbertGalois.Local.FrobFixedPeriod
import Lib.PadicHodge.Crystalline.Regularity
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Twisting 2D crystalline representations and determinant pairing

This file provides helper lemmas for `Rank1ColmezFontaine.lean`:
* `twistMatrixRep` and `twistMatrixRep_mulVec`: twisting `r : Γ →* GL (Fin 2) K'` by `η⁻¹`.
* `continuous_units_inv_comp`: continuity of `(Units.map ιK) ∘ η⁻¹` from continuity of `ιK ∘ η`.
* `det_pairing_eq_of_linearFrob_scalar`: if `linearFrob (matrixRep r) s₀ fL = coeffEnd c` and
  `X - α β` kills `detMatrixRep r`, then `c * c = α * β`.
* `twist_crystalline_and_linearFrob`: twisting a crystalline `r` by an unramified `η⁻¹` preserves
  crystallinity and scales `linearFrob` by `(η⁻¹ s₀ : K')`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertGalois.Local

open New New.Period New.GaloisRep Polynomial TensorProduct Matrix Filter Topology
open scoped NumberField Matrix

section TwistHelpers

variable {ℓ : ℕ} [New.ThePrime ℓ]
  {K' : Type} [Field K'] [Algebra ℤ_[ℓ] K'] [Algebra ℚ_[ℓ] K']
  [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] K']

private lemma gl_scalar_apply {n : Type*} [Fintype n] [DecidableEq n] (u : K'ˣ) (i j : n) :
    ((Matrix.GeneralLinearGroup.scalar n u : GL n K') : Matrix n n K') i j =
      if i = j then (u : K') else 0 := by
  simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, Matrix.diagonal_apply]

/-- The twisted 2D matrix representation `g ↦ η(g)⁻¹ • r(g)`. -/
def twistMatrixRep {Γ : Type*} [Group Γ] (r : Γ →* GL (Fin 2) K') (η : Γ →* K'ˣ) :
    Γ →* GL (Fin 2) K' where
  toFun g := Matrix.GeneralLinearGroup.scalar (Fin 2) (η⁻¹ g) * r g
  map_one' := by simp
  map_mul' g h := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Units.val_mul, map_mul, Matrix.mul_apply, gl_scalar_apply, Fin.sum_univ_two,
        Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      ring

/-- Action of `twistMatrixRep r η` on column vectors. -/
lemma twistMatrixRep_mulVec {Γ : Type*} [Group Γ] (r : Γ →* GL (Fin 2) K') (η : Γ →* K'ˣ)
    (g : Γ) (x : Fin 2 → K') :
    matrixRep (twistMatrixRep r η) g x = (η⁻¹ g : K') • matrixRep r g x := by
  ext i
  change (((twistMatrixRep r η g : GL (Fin 2) K') : Matrix (Fin 2) (Fin 2) K') *ᵥ x) i =
    (η⁻¹ g : K') * (((r g : GL (Fin 2) K') : Matrix (Fin 2) (Fin 2) K') *ᵥ x) i
  simp only [twistMatrixRep, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, gl_scalar_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

omit [Algebra ℤ_[ℓ] K'] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] K'] in
/-- Continuity of `(Units.map ιK) ∘ η⁻¹` from continuity of `g ↦ ιK (η g)`. -/
lemma continuous_units_inv_comp {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (ιK : K' →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) {η : Γ →* K'ˣ}
    (hη_cont : Continuous (fun g : Γ ↦ ιK (η g : K'))) :
    Continuous ((Units.map ιK.toMonoidHom).comp η⁻¹) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · change Continuous (fun g : Γ ↦ ((Units.map ιK.toMonoidHom (η⁻¹ g) : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ))
    have h_val : (fun g : Γ ↦ ((Units.map ιK.toMonoidHom (η⁻¹ g) : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ)) =
        fun g : Γ ↦ (ιK (η g : K'))⁻¹ := by
      ext g
      change ιK ((η g)⁻¹ : K'ˣ).val = (ιK (η g : K'))⁻¹
      rw [Units.val_inv_eq_inv_val, map_inv₀]
    rw [h_val]
    exact hη_cont.inv₀ fun g ↦ (map_ne_zero_iff ιK ιK.injective).mpr (η g).ne_zero
  · change Continuous (fun g : Γ ↦ (((Units.map ιK.toMonoidHom (η⁻¹ g))⁻¹ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ))
    have h_inv : (fun g : Γ ↦ (((Units.map ιK.toMonoidHom (η⁻¹ g))⁻¹ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ)) =
        fun g : Γ ↦ ιK (η g : K') := by
      ext g
      change ιK (((η g)⁻¹)⁻¹ : K'ˣ).val = ιK (η g : K')
      rw [inv_inv]
    rw [h_inv]
    exact hη_cont

variable {F : Type} [Field F] [Algebra F New.Ω]
  {A : New.ClosurePlace}
  [L : New.GaloisRep.PadicPlaceEmbedding F A ℓ]

/-- If `linearFrob (matrixRep r) s₀ fL = coeffEnd c` and `X - α β` kills `detMatrixRep r` at
`(s₀, fL)`, then `c * c = α * β`. -/
lemma det_pairing_eq_of_linearFrob_scalar [Module.Finite ℚ_[ℓ] K']
    (r : New.decompGroup Gal(New.Ω/F) A →* GL (Fin 2) K')
    {s₀ : New.decompGroup Gal(New.Ω/F) A} {fL : ℕ} (hs₀ : IsWeilPair (L.toGp s₀) fL)
    (hρ_pcr : IsPotentiallyCrystalline (matrixRep r))
    {α β c : K'}
    (hdet_kill : IsKilledBy (detMatrixRep r) s₀ fL (X - C (α * β)))
    (hc : linearFrob (matrixRep r) s₀ fL = coeffEnd K' (Fin 2 → K') c) :
    c * c = α * β := by
  let D := New.decompGroup Gal(New.Ω/F) A
  let Bdet : (Fin 2 → K') →ₗ[ℤ_[ℓ]] (Fin 2 → K') →ₗ[ℤ_[ℓ]] (Fin 1 → K') :=
    { toFun := fun x ↦
        { toFun := fun y _ ↦ x 0 * y 1 - x 1 * y 0
          map_add' := fun y₁ y₂ ↦ by ext _; simp; ring
          map_smul' := fun a y ↦ by ext _; simp [Algebra.smul_def]; ring }
      map_add' := fun x₁ x₂ ↦ by ext y _; simp; ring
      map_smul' := fun a x ↦ by ext y _; simp [Algebra.smul_def]; ring }
  have hB_equiv (g : D) (x y : Fin 2 → K') :
      Bdet (matrixRep r g x) (matrixRep r g y) = detMatrixRep r g (Bdet x y) := by
    ext j
    have h_lhs : Bdet (matrixRep r g x) (matrixRep r g y) j =
        ((r g).val *ᵥ x) 0 * ((r g).val *ᵥ y) 1 - ((r g).val *ᵥ x) 1 * ((r g).val *ᵥ y) 0 := rfl
    have h_rhs : detMatrixRep r g (Bdet x y) j = (r g).val.det * (x 0 * y 1 - x 1 * y 0) := by
      fin_cases j
      change (((Matrix.GeneralLinearGroup.scalar (Fin 1) (Matrix.GeneralLinearGroup.det (r g)) :
        GL (Fin 1) K') : Matrix (Fin 1) (Fin 1) K') *ᵥ (fun _ : Fin 1 ↦ x 0 * y 1 - x 1 * y 0)) 0 = _
      simp [Matrix.mulVec, dotProduct]
    rw [h_lhs, h_rhs]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  have h_pair := linearFrob_baseChangePairing hρ_pcr hs₀ hρ_pcr Bdet hB_equiv hdet_kill.1
  have hdet_frob : linearFrob (detMatrixRep r) s₀ fL = coeffEnd K' (Fin 1 → K') (α * β) := by
    have h2 := hdet_kill.2
    simp only [eval₂_sub, eval₂_X, eval₂_C, sub_eq_zero] at h2
    exact h2
  have h_eval := LinearMap.congr_fun₂ h_pair
    ((1 : Bmax) ⊗ₜ[ℤ_[ℓ]] (![1, 0] : Fin 2 → K'))
    ((1 : Bmax) ⊗ₜ[ℤ_[ℓ]] (![0, 1] : Fin 2 → K'))
  simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, hc, hdet_frob, coeffEnd_tmul] at h_eval
  have h_lhs : Lift.baseChangePairing Bdet ((1 : Bmax) ⊗ₜ[ℤ_[ℓ]] (c • ![1, 0]))
      ((1 : Bmax) ⊗ₜ[ℤ_[ℓ]] (c • ![0, 1])) =
      (1 : Bmax) ⊗ₜ[ℤ_[ℓ]] (fun _ : Fin 1 ↦ c * c) := by
    simp only [Lift.baseChangePairing, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, one_smul]
    refine congrArg ((1 : Bmax) ⊗ₜ[ℤ_[ℓ]] ·) ?_
    ext _
    simp [Bdet]
  have h_rhs : coeffEnd K' (Fin 1 → K') (α * β)
      (Lift.baseChangePairing Bdet ((1 : Bmax) ⊗ₜ[ℤ_[ℓ]] ![1, 0])
        ((1 : Bmax) ⊗ₜ[ℤ_[ℓ]] ![0, 1])) =
      (1 : Bmax) ⊗ₜ[ℤ_[ℓ]] (fun _ : Fin 1 ↦ α * β) := by
    have h_pair1 : Lift.baseChangePairing Bdet ((1 : Bmax) ⊗ₜ[ℤ_[ℓ]] ![1, 0])
        ((1 : Bmax) ⊗ₜ[ℤ_[ℓ]] ![0, 1]) = (1 : Bmax) ⊗ₜ[ℤ_[ℓ]] Bdet ![1, 0] ![0, 1] := by
      simp [Lift.baseChangePairing]
    rw [h_pair1, coeffEnd_tmul]
    refine congrArg ((1 : Bmax) ⊗ₜ[ℤ_[ℓ]] ·) ?_
    ext _
    simp [Bdet]
  rw [h_lhs, h_rhs] at h_eval
  let b1 := Module.finBasis ℚ_[ℓ] (Fin 1 → K')
  have h_vec : (fun _ : Fin 1 ↦ c * c) = (fun _ : Fin 1 ↦ α * β) := by
    apply b1.repr.injective
    ext i
    have hi := congrFun (congrArg (periodBasisEquiv b1) h_eval) i
    simp only [periodBasisEquiv_tmul, one_mul] at hi
    exact (FaithfulSMul.algebraMap_injective ℚ_[ℓ] Bmax) hi
  exact congrFun h_vec 0

/-- Twisting a crystalline 2D representation `r` by `η⁻¹` preserves crystallinity and scales
`linearFrob` by `(η⁻¹ s₀ : K')`. -/
lemma twist_crystalline_and_linearFrob
    (ιK : K' →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    (r : New.decompGroup Gal(New.Ω/F) A →* GL (Fin 2) K')
    (hr_crys : IsCrystalline (matrixRep r))
    {η : New.decompGroup Gal(New.Ω/F) A →* K'ˣ}
    (hη_cont : Continuous (fun g : New.decompGroup Gal(New.Ω/F) A ↦ ιK (η g : K')))
    (hη_inert : ∀ g : New.decompGroup Gal(New.Ω/F) A,
      g.val ∈ New.inertiaGroup Gal(New.Ω/F) A → η g = 1)
    {s₀ : New.decompGroup Gal(New.Ω/F) A} {fL : ℕ} (hs₀ : IsWeilPair (L.toGp s₀) fL) :
    IsCrystalline (matrixRep (twistMatrixRep r η)) ∧
    linearFrob (matrixRep (twistMatrixRep r η)) s₀ fL =
      coeffEnd K' (Fin 2 → K') (η⁻¹ s₀ : K') * linearFrob (matrixRep r) s₀ fL := by
  let D := New.decompGroup Gal(New.Ω/F) A
  have hηinv_cont : Continuous ((Units.map ιK.toMonoidHom).comp η⁻¹) :=
    continuous_units_inv_comp ιK hη_cont
  have hηinv_inert : ∀ g : D, g.val ∈ New.inertiaGroup Gal(New.Ω/F) A → η⁻¹ g = 1 :=
    fun g hg ↦ by simp [hη_inert g hg]
  let σ : Representation K' D (Fin 1 → K') :=
    matrixRep ((Matrix.GeneralLinearGroup.scalar (Fin 1)).comp η⁻¹)
  have hσ_crys : IsCrystalline σ :=
    isCrystalline_of_unramifiedChar ιK hηinv_cont hηinv_inert
  have hσ_kill : IsKilledBy σ s₀ fL (X - C (η⁻¹ s₀ : K')) :=
    isKilledBy_of_unramifiedChar ιK hηinv_cont hηinv_inert hs₀
  let Btwist : (Fin 1 → K') →ₗ[ℤ_[ℓ]] (Fin 2 → K') →ₗ[ℤ_[ℓ]] (Fin 2 → K') :=
    (Algebra.lsmul ℤ_[ℓ] ℤ_[ℓ] (Fin 2 → K')).toLinearMap ∘ₗ LinearMap.proj 0
  have hB_equiv (g : D) (u : Fin 1 → K') (x : Fin 2 → K') :
      Btwist (σ g u) (matrixRep r g x) = matrixRep (twistMatrixRep r η) g (Btwist u x) := by
    rw [twistMatrixRep_mulVec]
    have hσ_act : σ g u 0 = (η⁻¹ g : K') * u 0 := by
      change (((Matrix.GeneralLinearGroup.scalar (Fin 1) (η⁻¹ g) : GL (Fin 1) K') :
        Matrix (Fin 1) (Fin 1) K') *ᵥ u) 0 = _
      simp [Matrix.mulVec, dotProduct]
    change (σ g u 0) • matrixRep r g x = (η⁻¹ g : K') • matrixRep r g (u 0 • x)
    rw [hσ_act, map_smul, smul_smul]
  have h_surj : Function.Surjective (TensorProduct.lift Btwist) :=
    fun x ↦ ⟨1 ⊗ₜ x, by simp [Btwist]⟩
  have h_crys' : IsCrystalline (matrixRep (twistMatrixRep r η)) :=
    hσ_crys.of_bilinear Btwist hB_equiv hr_crys h_surj
  refine ⟨h_crys', ?_⟩
  have hσ_frob : linearFrob σ s₀ fL = coeffEnd K' (Fin 1 → K') (η⁻¹ s₀ : K') := by
    have h2 := hσ_kill.2
    simp only [eval₂_sub, eval₂_X, eval₂_C, sub_eq_zero] at h2
    exact h2
  let B := Lift.baseChangePairing (A := Bmax) Btwist
  have hB_coef (a : K') (x : Bmax ⊗[ℤ_[ℓ]] (Fin 2 → K')) :
      B (coeffEnd K' (Fin 1 → K') a (1 ⊗ₜ[ℤ_[ℓ]] 1)) x = coeffEnd K' (Fin 2 → K') a x := by
    change _ = LinearMap.baseChange Bmax (Algebra.lsmul ℤ_[ℓ] ℤ_[ℓ] (Fin 2 → K') a) x
    simp [B, Btwist, Lift.baseChangePairing]
  have hB_frob := linearFrob_baseChangePairing hr_crys.isPotentiallyCrystalline hs₀
    hσ_crys.isPotentiallyCrystalline Btwist hB_equiv h_crys'.isPotentiallyCrystalline
  refine LinearMap.ext fun x ↦ ?_
  have hB_one : B (1 ⊗ₜ[ℤ_[ℓ]] 1) x = x := by simpa using hB_coef 1 x
  simpa [B, hσ_frob, hB_one, ← hB_coef] using (LinearMap.congr_fun₂ hB_frob (1 ⊗ₜ[ℤ_[ℓ]] 1) x).symm

end TwistHelpers

end Lib.HilbertGalois.Local
