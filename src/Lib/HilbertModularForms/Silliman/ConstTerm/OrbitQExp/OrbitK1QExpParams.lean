module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ScaleIdele
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.OrbitCyclotomic
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1FactorCharts
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1FiberInv
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.PUnramCuspMat
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaWeylBase

/-!
# Uniform Cusp Parameter Specification for General-`γ` Fourier Expansions

Defines `dualOneFracUnit` and the structure `OrbitCuspParams M 𝔫 c₀ g` bundling a single uniform
tuple `(m_shift, M_W, M₀, M_L, M_big, D, C_unit)` across all orbit factors `k`, level indices
`(ω, s)`, and torsion indices `(t, s)` at a `p`-unramified cusp `g ∈ GL2Plus F`.
Existence (`exists_orbitCuspParams`) is proved in `OrbitK1QExpParamsBuild.lean`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace Submodule TauCeti
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section DualUnit

/-- Dual fractional ideal `(1 : FractionalIdeal (𝓞 F)⁰ F)^*` as a unit. -/
def dualOneFracUnit (F : Type) [Field F] [NumberField F] : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) (by
    intro h0
    have h1 : (1 : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (one_ne_zero : (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0)]
      rintro a ha; obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp ha
      exact ⟨Algebra.trace ℤ (𝓞 F) r, by
        rw [Algebra.traceForm_apply, one_mul]; exact Algebra.coe_trace_int r⟩
    rw [h0] at h1; simp at h1)

end DualUnit

section CuspParams

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Uniform cusp parameters for all orbit factors at a `p`-unramified cusp `g ∈ GL2Plus F`. -/
structure OrbitCuspParams (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (g : GL (Fin 2) F) where
  m_shift : (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) → F
  hm_shift : ∀ k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, m_shift k ∈
    FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * orbitMOdd M (orbitClass 𝔫 c₀ k.2) : ℕ) : F) *
      (periodIdeal P (orbitClass 𝔫 c₀ k.2) : FractionalIdeal (𝓞 F)⁰ F)
  hγ'_pu : ∀ k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, IsPUnramCuspMat P p 𝔫 (orbitClass 𝔫 c₀ k.2)
    (E12 (m_shift k) * (orbitElem M 𝔫 c₀ k.1 k.2 * g))
  hγ'_00 : ∀ k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
    ((E12 (m_shift k) * (orbitElem M 𝔫 c₀ k.1 k.2 * g) : GL (Fin 2) F) :
      Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0
  M_W : ℕ
  hMW : 0 < M_W
  M₀ : ℕ
  hM0 : 0 < M₀
  M_L : (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) → (FractionalIdeal (𝓞 F)⁰ F)ˣ
  hm_le : ∀ (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)}) (m : 𝓞 F),
    quadE21 (M.e (orbitClass 𝔫 c₀ k.2)) 1 M_W m x₀ ∈ (M_L k : FractionalIdeal (𝓞 F)⁰ F)
  M_big : (FractionalIdeal (𝓞 F)⁰ F)ˣ
  hMs : ∀ (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (ν : F), ν ∈ (M_L k : FractionalIdeal (𝓞 F)⁰ F) →
    let γ' := E12 (m_shift k) * (orbitElem M 𝔫 c₀ k.1 k.2 * g)
    (((γ' : Matrix (Fin 2) (Fin 2) F) 0 0) ^ 2 / (γ'.det : F)) * ν ∈ (M_big : FractionalIdeal (𝓞 F)⁰ F)
  hM_lev_le : ∀ k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
    (rmLevelLiftQLattice (P.t (orbitClass 𝔫 c₀ k.2)) (M.he (orbitClass 𝔫 c₀ k.2)) odd_one
      (M.hr (orbitClass 𝔫 c₀ k.2)) (M.i (orbitClass 𝔫 c₀ k.2)) : FractionalIdeal (𝓞 F)⁰ F) ≤
      (M_big : FractionalIdeal (𝓞 F)⁰ F)
  D : ℕ
  hD_pos : 0 < D
  hD_even : Even D
  hD_div : orbitMBig M 𝔫 ∣ D
  hMW_D : M_W ∣ (D / 2)
  hM0W_D : M₀ * M_W ∣ D
  hMT_D : ∀ k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, Nat.card (OrbitT M (orbitClass 𝔫 c₀ k.2)) ∣ D
  hMN1_D : ∀ k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, Nat.card (OrbitΩ M (orbitClass 𝔫 c₀ k.2)) ∣ D
  hModd_D : ∀ k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, orbitMOdd M (orbitClass 𝔫 c₀ k.2) ∣ D
  hDt : ∀ (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (ν : F), ν ∈ (M_L k : FractionalIdeal (𝓞 F)⁰ F) →
    let γ' := E12 (m_shift k) * (orbitElem M 𝔫 c₀ k.1 k.2 * g)
    (D : F) * (ν * (((γ' : Matrix (Fin 2) (Fin 2) F) 0 0) * ((γ' : Matrix (Fin 2) (Fin 2) F) 0 1) /
      (γ'.det : F))) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  hD_clear : ∀ k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
    let γ' := E12 (m_shift k) * (orbitElem M 𝔫 c₀ k.1 k.2 * g)
    let c_k := orbitClass 𝔫 c₀ k.2
    ∃ zD ∈ (periodIdeal P c_k : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F),
      (D : F) * (((γ' : Matrix (Fin 2) (Fin 2) F) 0 1) * ((γ' : Matrix (Fin 2) (Fin 2) F) 1 0) ^ 2 /
        (((γ' : Matrix (Fin 2) (Fin 2) F) 0 0) * (γ'.det : F))) = ((2 * orbitMOdd M c_k : ℕ) : F) * zD
  hc1 : ∀ (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (d_σ : ℕ),
    let γ' := E12 (m_shift k) * (orbitElem M 𝔫 c₀ k.1 k.2 * g)
    (M_W : F) ^ 2 * ((d_σ : F) * (((γ' : Matrix (Fin 2) (Fin 2) F) 1 0) / ((γ' : Matrix (Fin 2) (Fin 2) F) 0 0))) *
      (2 * ((1 : ℕ) : F) * M.e (orbitClass 𝔫 c₀ k.2))⁻¹ * 1 ∈
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹
  hlev_hb : ∀ (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (ω : OrbitΩ M (orbitClass 𝔫 c₀ k.2))
      (s : OrbitT M (orbitClass 𝔫 c₀ k.2)),
    let c_k := orbitClass 𝔫 c₀ k.2
    (M₀ : F) * (((1 : ℕ) : F) * M.e c_k * ((M.r c_k : F) *
      (rmLevelU1 (P.t c_k) (M.e c_k) (M.r c_k ^ M.i c_k * (M.r c_k * M.r c_k * 1)) ω +
       rmLevelU1 (P.t c_k) (M.e c_k) (M.r c_k * M.r c_k * 1) s))) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  hlev_ha : ∀ (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (ω : OrbitΩ M (orbitClass 𝔫 c₀ k.2))
      (s : OrbitT M (orbitClass 𝔫 c₀ k.2)),
    let c_k := orbitClass 𝔫 c₀ k.2
    (M_W : F) * ((M.r c_k : F) *
      (rmLevelU0 (P.t c_k) (M.e c_k) (M.r c_k ^ M.i c_k * (M.r c_k * M.r c_k * 1)) ω +
       rmLevelU0 (P.t c_k) (M.e c_k) (M.r c_k * M.r c_k * 1) s)) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)
  hlev_hc_cross : ∀ (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (d_σ : ℕ) (ω : OrbitΩ M (orbitClass 𝔫 c₀ k.2))
      (s : OrbitT M (orbitClass 𝔫 c₀ k.2)) (r₀ : dualOneZ F),
    let γ' := E12 (m_shift k) * (orbitElem M 𝔫 c₀ k.1 k.2 * g)
    let c_k := orbitClass 𝔫 c₀ k.2
    ((r₀ : F) - ((1 : ℕ) : F) * M.e c_k * ((M.r c_k : F) *
      (rmLevelU1 (P.t c_k) (M.e c_k) (M.r c_k ^ M.i c_k * (M.r c_k * M.r c_k * 1)) ω +
       rmLevelU1 (P.t c_k) (M.e c_k) (M.r c_k * M.r c_k * 1) s))) * (M_W : F) *
      ((d_σ : F) * (((γ' : Matrix (Fin 2) (Fin 2) F) 1 0) / ((γ' : Matrix (Fin 2) (Fin 2) F) 0 0))) *
      (((1 : ℕ) : F) * M.e c_k)⁻¹ ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹
  hlev_hD_quad : ∀ (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (ω : OrbitΩ M (orbitClass 𝔫 c₀ k.2))
      (s : OrbitT M (orbitClass 𝔫 c₀ k.2)) (r₀ : dualOneZ F),
    let γ' := E12 (m_shift k) * (orbitElem M 𝔫 c₀ k.1 k.2 * g)
    let c_k := orbitClass 𝔫 c₀ k.2
    ((D / 2 : ℕ) : F) * (((r₀ : F) - ((1 : ℕ) : F) * M.e c_k * ((M.r c_k : F) *
      (rmLevelU1 (P.t c_k) (M.e c_k) (M.r c_k ^ M.i c_k * (M.r c_k * M.r c_k * 1)) ω +
       rmLevelU1 (P.t c_k) (M.e c_k) (M.r c_k * M.r c_k * 1) s))) ^ 2 /
      (((1 : ℕ) : F) * M.e c_k) * (((γ' : Matrix (Fin 2) (Fin 2) F) 1 0) / ((γ' : Matrix (Fin 2) (Fin 2) F) 0 0))) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  hlev_hD_phase : ∀ (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (ω : OrbitΩ M (orbitClass 𝔫 c₀ k.2))
      (s : OrbitT M (orbitClass 𝔫 c₀ k.2)),
    let c_k := orbitClass 𝔫 c₀ k.2
    let N := M.r c_k * M.r c_k * 1
    (D : F) * (-((((Nat.card (OrbitT M c_k) + 1) / 2 : ℕ) : F) *
      ((N : F) * M.e c_k * rmLevelU0 (P.t c_k) (M.e c_k) N s * rmLevelU1 (P.t c_k) (M.e c_k) N s) +
      (N : F) * M.e c_k * rmLevelU0 (P.t c_k) (M.e c_k) (M.r c_k ^ M.i c_k * N) ω *
        rmLevelU1 (P.t c_k) (M.e c_k) N s)) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  htors_hb : ∀ (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2))
      (s : OrbitT M (orbitClass 𝔫 c₀ k.2)),
    let c_k := orbitClass 𝔫 c₀ k.2
    (M₀ : F) * (((1 : ℕ) : F) * M.e c_k * ((M.r c_k : F) *
      (muTorsRep t + rmLevelU1 (P.t c_k) (M.e c_k) (M.r c_k * M.r c_k * 1) s))) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  htors_ha : ∀ (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (s : OrbitT M (orbitClass 𝔫 c₀ k.2)),
    let c_k := orbitClass 𝔫 c₀ k.2
    (M_W : F) * ((M.r c_k : F) * (0 + rmLevelU0 (P.t c_k) (M.e c_k) (M.r c_k * M.r c_k * 1) s)) ∈
      (1 : FractionalIdeal (𝓞 F)⁰ F)
  htors_hc_cross : ∀ (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (d_σ : ℕ) (t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2))
      (s : OrbitT M (orbitClass 𝔫 c₀ k.2)) (r₀ : dualOneZ F),
    let γ' := E12 (m_shift k) * (orbitElem M 𝔫 c₀ k.1 k.2 * g)
    let c_k := orbitClass 𝔫 c₀ k.2
    ((r₀ : F) - ((1 : ℕ) : F) * M.e c_k * ((M.r c_k : F) *
      (muTorsRep t + rmLevelU1 (P.t c_k) (M.e c_k) (M.r c_k * M.r c_k * 1) s))) * (M_W : F) *
      ((d_σ : F) * (((γ' : Matrix (Fin 2) (Fin 2) F) 1 0) / ((γ' : Matrix (Fin 2) (Fin 2) F) 0 0))) *
      (((1 : ℕ) : F) * M.e c_k)⁻¹ ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹
  htors_hD_quad : ∀ (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2))
      (s : OrbitT M (orbitClass 𝔫 c₀ k.2)) (r₀ : dualOneZ F),
    let γ' := E12 (m_shift k) * (orbitElem M 𝔫 c₀ k.1 k.2 * g)
    let c_k := orbitClass 𝔫 c₀ k.2
    ((D / 2 : ℕ) : F) * (((r₀ : F) - ((1 : ℕ) : F) * M.e c_k * ((M.r c_k : F) *
      (muTorsRep t + rmLevelU1 (P.t c_k) (M.e c_k) (M.r c_k * M.r c_k * 1) s))) ^ 2 /
      (((1 : ℕ) : F) * M.e c_k) * (((γ' : Matrix (Fin 2) (Fin 2) F) 1 0) / ((γ' : Matrix (Fin 2) (Fin 2) F) 0 0))) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  htors_hD_phase : ∀ (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (s : OrbitT M (orbitClass 𝔫 c₀ k.2)),
    let c_k := orbitClass 𝔫 c₀ k.2
    let N := M.r c_k * M.r c_k * 1
    (D : F) * (-((((Nat.card (OrbitT M c_k) + 1) / 2 : ℕ) : F) *
      ((N : F) * M.e c_k * rmLevelU0 (P.t c_k) (M.e c_k) N s * rmLevelU1 (P.t c_k) (M.e c_k) N s) +
      (N : F) * M.e c_k * 0 * rmLevelU1 (P.t c_k) (M.e c_k) N s)) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  C_unit : ℕ
  hC_unit : 0 < C_unit
  hunit_inv : ∀ (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (u : (𝓞 F)ˣ),
    (u : 𝓞 F) - 1 ∈ Ideal.span {(C_unit : 𝓞 F)} →
    ∀ τ : HilbertHalfSpace F,
      let uF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom u
      (M.X (orbitClass 𝔫 c₀ k.2)).ηU ((orbitElem M 𝔫 c₀ k.1 k.2 * g * diagGLF (uF ^ 2) 1) • τ) =
        (M.X (orbitClass 𝔫 c₀ k.2)).ηU ((orbitElem M 𝔫 c₀ k.1 k.2 * g) • τ) ∧
      ∀ t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2),
        rmTorsionComplexPt M 𝔫 (orbitClass 𝔫 c₀ k.2) (muTorsToTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2) t)
            ((orbitElem M 𝔫 c₀ k.1 k.2 * g * diagGLF (uF ^ 2) 1) • τ) =
          rmTorsionComplexPt M 𝔫 (orbitClass 𝔫 c₀ k.2) (muTorsToTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2) t)
            ((orbitElem M 𝔫 c₀ k.1 k.2 * g) • τ)

end CuspParams

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
