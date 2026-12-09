module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalEmbedding
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaJointHolomorphic
import Lib.HilbertModularForms.Silliman.Rationality.RMLatticeOrbit
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.TorsionUniformisation

/-!
# Unconditional Odd-Level Orbit Refinement (`SchemeModel.TorsionOddLevel`)

The concrete RM family `X` at level `i` carries the level sections `X.σ ω`,
`ω : RMLevelIndex (P.t cl) e M₀`, `M₀ = r ^ i * (r * r * n)`, whose values at the moduli point of
`τ` are the torsion points `rmLevelLift τ ω`. These contain the full `M₀`-torsion, so equality of
moduli points alone already pins the orbit down to the principal level `M₀`:

* `exists_gammaPrincipal_level_smul_eq_of_ηU_eq`:
  `X.ηU τ₁ = X.ηU τ₂ → ∃ γ ∈ GammaPrincipal P (natIdeal F hM₀) cl, γ • τ₂ = τ₁`.

This is the instance of the torsion-cover orbit refinement
`exists_gammaPrincipal_smul_eq_of_rmExpPt_eq` in which the torsion cover is `X.U_ab` itself.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField NumberField.InfinitePlace Over FractionalIdeal
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli New
  New.Variety TauCeti TauCeti.HilbertModular
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

variable {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ} {e : F}
  {he : IsOddPolChoice (P.t cl) p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex (P.t cl) e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}

/-- **Unconditional odd-level orbit refinement:** two points of `ℍ^F` with the same moduli point
in the level-`i` RM family lie in one orbit of the principal congruence subgroup of level
`M₀ = r ^ i * (r * r * n)`. -/
theorem exists_gammaPrincipal_level_smul_eq_of_ηU_eq
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C) (hM₀ : r ^ i * (r * r * n) ≠ 0)
    {τ₁ τ₂ : HilbertHalfSpace F} (h : X.ηU τ₁ = X.ηU τ₂) :
    ∃ γ ∈ GammaPrincipal P (natIdeal F hM₀) cl, γ • τ₂ = τ₁ := by
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hMF : ((r ^ i * (r * r * n) : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr hM₀
  have hne : ((r ^ i * (r * r * n) : ℕ) : F) * e ≠ 0 := mul_ne_zero hMF he0
  have hcoe : ((natIdeal F hM₀).1 : FractionalIdeal (𝓞 F)⁰ F) =
      spanSingleton (𝓞 F)⁰ ((r ^ i * (r * r * n) : ℕ) : F) := by
    rw [natIdeal, FractionalIdeal.coeIdeal_span_singleton, map_natCast]
  have hper : (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) =
      (P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * dual ℤ ℚ 1 := by
    rw [periodIdeal, coe_polarizationCoordinateIdeal]
  refine exists_gammaPrincipal_smul_eq_of_rmExpPt_eq X (natIdeal F hM₀) h fun v h0 h1 ↦ ?_
  rw [hcoe, spanSingleton_inv] at h0 h1
  -- The coordinates lie in the dual-lattice ideals of level `M₀`.
  have hd0 : v 0 ∈ rmDualIdeal0 (P.t cl) e (r ^ i * (r * r * n)) := by
    rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      spanSingleton_inv, mem_singleton_mul]
    obtain ⟨z, hz⟩ := (mem_spanSingleton (𝓞 F)⁰).mp h0
    refine ⟨z • e, ((P.t cl : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem z he.1, ?_⟩
    rw [← hz, Algebra.smul_def, Algebra.smul_def]
    field_simp
  have hd1 : v 1 ∈ rmDualIdeal1 e (r ^ i * (r * r * n)) := by
    rw [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      spanSingleton_inv, mem_singleton_mul]
    rw [mul_comm, mem_singleton_mul] at h1
    obtain ⟨b, hb, hvb⟩ := h1
    refine ⟨e * b, ?_, ?_⟩
    · have hmem := mul_mem_mul he.1 (hper ▸ hb)
      rwa [← mul_assoc, mul_inv_cancel₀ (P.t cl).ne_zero, one_mul] at hmem
    · rw [hvb]; field_simp
  let ω : RMLevelIndex (P.t cl) e (r ^ i * (r * r * n)) :=
    (Submodule.Quotient.mk ⟨v 0, hd0⟩, Submodule.Quotient.mk ⟨v 1, hd1⟩)
  let x₀ : F := if ω.1 = 0 then 0 else rmThetaLift (P.t cl) e (r ^ i * (r * r * n)) ω.1
  let x₁ : F := if ω.2 = 0 then 0 else rmDualLift1 (P.t cl) e (r ^ i * (r * r * n)) ω.2
  -- The chosen lifts differ from `v` by lattice vectors.
  have hx0 : v 0 - x₀ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    by_cases hω : ω.1 = 0
    · have h0' : (⟨v 0, hd0⟩ : rmDualIdeal0 (P.t cl) e (r ^ i * (r * r * n))) ∈
          (rmLatIdeal0 (F := F)).submoduleOf _ := (Submodule.Quotient.mk_eq_zero _).mp hω
      simp only [x₀, hω, ↓reduceIte, sub_zero]
      exact h0'
    · have hq : (Submodule.Quotient.mk (Quotient.out ω.1) :
          RMThetaIndex (P.t cl) e (r ^ i * (r * r * n))) = Submodule.Quotient.mk ⟨v 0, hd0⟩ :=
        Quotient.out_eq ω.1
      have h0' := (Submodule.Quotient.eq _).mp hq.symm
      simp only [x₀, hω, ↓reduceIte]
      exact h0'
  have hx1 : v 1 - x₁ ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) := by
    by_cases hω : ω.2 = 0
    · have h1' : (⟨v 1, hd1⟩ : rmDualIdeal1 e (r ^ i * (r * r * n))) ∈
          (rmLatIdeal1 (P.t cl)).submoduleOf _ := (Submodule.Quotient.mk_eq_zero _).mp hω
      simp only [x₁, hω, ↓reduceIte, sub_zero]
      exact h1'
    · have hq : (Submodule.Quotient.mk (Quotient.out ω.2) :
          RMDualIndex1 (P.t cl) e (r ^ i * (r * r * n))) = Submodule.Quotient.mk ⟨v 1, hd1⟩ :=
        Quotient.out_eq ω.2
      have h1' := (Submodule.Quotient.eq _).mp hq.symm
      simp only [x₁, hω, ↓reduceIte]
      exact h1'
  have hlift (τ : HilbertHalfSpace F) : rmPeriodMap τ v =
      rmLevelLift (P.t cl) e (r ^ i * (r * r * n)) τ ω + rmPeriodMap τ ![v 0 - x₀, v 1 - x₁] := by
    have hl : rmLevelLift (P.t cl) e (r ^ i * (r * r * n)) τ ω = rmPeriodMap τ ![x₀, x₁] := rfl
    rw [hl, ← map_add]
    congr 1
    funext j
    fin_cases j <;> simp
  have hlat (τ : HilbertHalfSpace F) :
      rmPeriodMap τ ![v 0 - x₀, v 1 - x₁] ∈ rmLattice (P.t cl) τ :=
    mem_rmLattice_iff.mpr ⟨_, hx0, hper ▸ hx1, rfl⟩
  rw [hlift τ₁, hlift τ₂, rmExpPt_add_of_mem_rmLattice X τ₁ _ (hlat τ₁),
    rmExpPt_add_of_mem_rmLattice X τ₂ _ (hlat τ₂), rmExpPt_rmLevelLift, rmExpPt_rmLevelLift, h]

end Lib.HilbertModularForms.Silliman.Rationality
