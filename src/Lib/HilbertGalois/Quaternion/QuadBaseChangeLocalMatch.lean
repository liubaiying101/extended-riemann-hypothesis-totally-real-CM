module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatch
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatch
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeSplitMatch

/-!
# Local base-change orbital matching umbrella (split, inert, and tamely ramified places)
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- **Exact Haar-weighted Shintani Fundamental Lemma** at inert and tamely ramified places for all
`n`-fold convolution powers `(T_w)^{⋆ n}`. -/
theorem local_twisted_orbital_inert_and_ramified (d : ℕ) (hd : d.Prime) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (n : ℕ) :
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let K_v := New.localIntGL (Fin 2) (w.below F)
    let Z_γ : Subgroup (GL (Fin 2) (New.LocField w)) :=
      { carrier := {g | g * γ * (σ_loc g)⁻¹ = γ}, one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change (a * b) * γ * (σ_loc (a * b))⁻¹ = γ
          calc (a * b) * γ * (σ_loc (a * b))⁻¹ = a * (b * γ * (σ_loc b)⁻¹) * (σ_loc a)⁻¹ := by rw [map_mul, mul_inv_rev]; group
            _ = a * γ * (σ_loc a)⁻¹ := by rw [hb]
            _ = γ := ha
        inv_mem' := fun {a} ha ↦ by
          change a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = γ
          calc a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = a⁻¹ * (a * γ * (σ_loc a)⁻¹) * σ_loc a := by rw [map_inv, inv_inv, ha]
            _ = γ := by group }
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField (w.below F))) := Subgroup.centralizer {δ}
    let TO (φ : GL (Fin 2) (New.LocField w) → ℂ) : ℂ :=
      ∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
        commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
        φ (q.out⁻¹ * γ * σ_loc q.out)
    let O (φ : GL (Fin 2) (New.LocField (w.below F)) → ℂ) : ℂ :=
      ∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        φ (q.out⁻¹ * δ * q.out)
    (w.q = (w.below F).q ^ 2 →
      TO (localConvPow w K_w (localSphericalHeckeT w) n) =
        O (localConvPow (w.below F) K_v (localInertBaseFn (w.below F)) n)) ∧
    (w.asIdeal.ramificationIdx (𝓞 F) = 2 →
      TO (localConvPow w K_w (localSphericalHeckeT w) n) =
        O (localKAvg (w.below F) (localRamBaseSubgroup (w.below F))
          (localRamHeckeTPow F d w hwσ n))) :=
  ⟨fun hinert ↦ local_twisted_orbital_inert F d hd hd8 h2 hσ w hwσ hinert γ δ hreg hnorm n,
   fun hram ↦ local_twisted_orbital_ramified F d hd hd8 h2 hσ w hwσ hram γ δ hreg hnorm n⟩

end Lib.HilbertGalois
