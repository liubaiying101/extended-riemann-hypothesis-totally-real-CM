module

public import Lib.HilbertModularForms.Geometry.RMModuli.OddPolarization
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspBase
import Lib.HilbertModularForms.Geometry.Engine.RMLatticePoisson
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaDoublePoissonBase
import Mathlib.Tactic.Lemma

/-!
# Quadratic-Form Parity at Even Cusps

Proves `evenCusp_quad_mem_two_dual`: for a 2-adically even cusp matrix `γ` with `γ 1 0 ≠ 0` and an
odd polarization choice `he : IsOddPolChoice (P.t c) p0 e`, every `h : 𝓞 F` satisfying
`e * (γ 0 0 / γ 1 0) * h ∈ 𝔡⁻¹` satisfies `2⁻¹ * (e * (γ 0 0 / γ 1 0) * h²) ∈ 𝔡⁻¹`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section QuadraticParity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma valued_unitEmbedding_eq {x : F} (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 F)) :
    Valued.v ((unitEmbedding (𝓞 F) F (Units.mk0 x hx) : 𝔸ᶠ[𝓞 F, F]) v) = v.valuation F x :=
  valued_algebraMap_eq x v

omit [NumberField.IsTotallyReal F] in
private lemma valuation_int_eq_one_of_not_mem (v : HeightOneSpectrum (𝓞 F)) {a : 𝓞 F}
    (ha : a ∉ v.asIdeal) : v.valuation F (algebraMap (𝓞 F) F a) = 1 := by
  rw [v.valuation_of_algebraMap]
  exact le_antisymm (v.intValuation_le_one a)
    (not_lt.mp ((v.intValuation_lt_one_iff_mem a).not.mpr ha))

/-- Quadratic-form parity for even cusps: if `IsEvenCuspMat P c γ`, `γ 1 0 ≠ 0`, and `e` is an odd
polarization element (`IsOddPolChoice (P.t c) p0 e`), then any `h : 𝓞 F` with
`e * (γ 0 0 / γ 1 0) * h ∈ 𝔡⁻¹` satisfies `2⁻¹ * (e * (γ 0 0 / γ 1 0) * h²) ∈ 𝔡⁻¹`. -/
theorem evenCusp_quad_mem_two_dual {P : PolarizationData F} {p0 : ℕ} {e : F}
    {c : NarrowClassGroup F} (he : IsOddPolChoice (P.t c) p0 e)
    {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P c γ)
    (hc : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0)
    (h : 𝓞 F)
    (hh : e * ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 / (γ : Matrix (Fin 2) (Fin 2) F) 1 0) * (h : F) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    (2 : F)⁻¹ * (e * ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 /
        (γ : Matrix (Fin 2) (Fin 2) F) 1 0) * (h : F) ^ 2) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  let α := (γ : Matrix (Fin 2) (Fin 2) F) 0 0
  let g := (γ : Matrix (Fin 2) (Fin 2) F) 1 0
  let dU := dualOneUnit F
  obtain ⟨td, htd⟩ := toFractionalIdeal_surjective dU
  obtain ⟨-, M, x₁, x₂, hfac, hMint, hMdet, hev⟩ := hγ
  have hα_eq : algebraMap F 𝔸ᶠ[𝓞 F, F] α =
      (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 * (x₁ : 𝔸ᶠ[𝓞 F, F]) := by
    have hm := congrArg (fun u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦
      (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) hfac
    simpa [diagEmb, componentRep, diagGL, Matrix.mul_apply, Fin.sum_univ_two, α] using hm
  have hg_eq : algebraMap F 𝔸ᶠ[𝓞 F, F] g =
      (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 * (x₁ : 𝔸ᶠ[𝓞 F, F]) := by
    have hm := congrArg (fun u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦
      (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) hfac
    simpa [diagEmb, componentRep, diagGL, Matrix.mul_apply, Fin.sum_univ_two, g] using hm
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  let d_pol : ℕ := polDegree (P.t c) e
  have hd_odd : Odd d_pol := odd_polDegree_of_isOddPolChoice he
  have hd0 : (d_pol : F) ≠ 0 := Nat.cast_ne_zero.mpr hd_odd.pos.ne'
  have hper_eq : (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) =
      (P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (dU : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [periodIdeal, coe_polarizationCoordinateIdeal, FractionalIdeal.dual_eq_mul_inv,
      inv_one, mul_one]; rfl
  let ue : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F (Units.mk0 e he0)
  have heϖ_le (v : HeightOneSpectrum (𝓞 F)) :
      v.valuation F e * Valued.v ((P.ϖ c : 𝔸ᶠ[𝓞 F, F]) v) ≤ Valued.v ((td : 𝔸ᶠ[𝓞 F, F]) v) := by
    have hle_id : (toFractionalIdeal (ue * P.ϖ c) : FractionalIdeal (𝓞 F)⁰ F) ≤ dU := by
      rw [map_mul, toFractionalIdeal_unitEmbedding, P.toFractionalIdeal_ϖ,
        Units.val_mul, coe_toPrincipalIdeal]
      change FractionalIdeal.spanSingleton (𝓞 F)⁰ e * (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) ≤ dU
      rw [hper_eq, ← mul_assoc]
      calc FractionalIdeal.spanSingleton (𝓞 F)⁰ e * (P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * dU
          ≤ (P.t c : FractionalIdeal (𝓞 F)⁰ F) * (P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * dU := by
            gcongr; exact FractionalIdeal.spanSingleton_le_iff_mem.mpr he.1
        _ = dU := by rw [mul_inv_cancel₀ (P.t c).ne_zero, one_mul]
    have hmem : ((ue * P.ϖ c : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ∈ finiteAdelicIdeal dU := by
      rw [mem_finiteAdelicIdeal_iff td htd, ← Units.val_mul, ← toFractionalIdeal_le_one_iff,
        map_mul, map_inv, htd, Units.val_mul, Units.val_inv_eq_inv_val]
      exact (mul_le_mul_of_nonneg_left hle_id (FractionalIdeal.zero_le _)).trans_eq
        (inv_mul_cancel₀ dU.ne_zero)
    have hv := valued_le_of_mem_finiteAdelicIdeal htd hmem v
    rwa [Units.val_mul, FiniteAdeleRing.mul_apply, map_mul, valued_unitEmbedding_eq he0 v] at hv
  have htd_le_at_2 {v : HeightOneSpectrum (𝓞 F)} (hv2 : (2 : 𝓞 F) ∈ v.asIdeal) :
      Valued.v ((td : 𝔸ᶠ[𝓞 F, F]) v) ≤ v.valuation F e * Valued.v ((P.ϖ c : 𝔸ᶠ[𝓞 F, F]) v) := by
    let ud : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F (Units.mk0 (d_pol : F) hd0)
    have hle_id : (toFractionalIdeal (ud * td) : FractionalIdeal (𝓞 F)⁰ F) ≤
        toFractionalIdeal (ue * P.ϖ c) := by
      rw [map_mul, map_mul, toFractionalIdeal_unitEmbedding, toFractionalIdeal_unitEmbedding, htd,
        P.toFractionalIdeal_ϖ, Units.val_mul, Units.val_mul, coe_toPrincipalIdeal, coe_toPrincipalIdeal]
      change FractionalIdeal.spanSingleton (𝓞 F)⁰ (d_pol : F) * (dU : FractionalIdeal (𝓞 F)⁰ F) ≤
        FractionalIdeal.spanSingleton (𝓞 F)⁰ e * (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)
      rw [hper_eq, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (FractionalIdeal.zero_le _)
      have hpol := polDegree_mul_inv_e_P_le (P.t c) he
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpol
          (FractionalIdeal.zero_le (FractionalIdeal.spanSingleton (𝓞 F)⁰ e)))
        (FractionalIdeal.zero_le ((P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹))
      rw [mul_one, ← mul_assoc, ← map_mul, mul_left_comm, mul_inv_cancel₀ he0, mul_one,
        mul_assoc, mul_inv_cancel₀ (P.t c).ne_zero, mul_one] at hm
      exact hm
    have hmem : ((ud * td : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ∈
        finiteAdelicIdeal (toFractionalIdeal (ue * P.ϖ c)) := by
      rw [mem_finiteAdelicIdeal_iff _ rfl, ← Units.val_mul, ← toFractionalIdeal_le_one_iff,
        map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
      exact (mul_le_mul_of_nonneg_left hle_id (FractionalIdeal.zero_le _)).trans_eq
        (inv_mul_cancel₀ (toFractionalIdeal (ue * P.ϖ c)).ne_zero)
    have hv := valued_le_of_mem_finiteAdelicIdeal rfl hmem v
    rw [Units.val_mul, Units.val_mul, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply,
      map_mul, map_mul, valued_unitEmbedding_eq hd0 v, valued_unitEmbedding_eq he0 v] at hv
    have hdv_one : v.valuation F (d_pol : F) = 1 := by
      have hnot : (d_pol : 𝓞 F) ∉ v.asIdeal := by
        intro hmem_d
        obtain ⟨k, hk⟩ := hd_odd
        have h1 : (1 : 𝓞 F) = (d_pol : 𝓞 F) - (2 : 𝓞 F) * (k : 𝓞 F) := by
          rw [hk]; push_cast; ring
        exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
          (h1 ▸ v.asIdeal.sub_mem hmem_d (v.asIdeal.mul_mem_right _ hv2)) isUnit_one)
      rw [show (d_pol : F) = algebraMap (𝓞 F) F (d_pol : 𝓞 F) from (map_natCast _ _).symm]
      exact valuation_int_eq_one_of_not_mem v hnot
    rwa [hdv_one, one_mul] at hv
  refine (algebraMap_mem_finiteAdelicIdeal_iff dU _).mp
    (mem_finiteAdelicIdeal_of_forall_valued_le htd fun v ↦ ?_)
  have hh_le : v.valuation F (e * (α / g) * (h : F)) ≤ Valued.v ((td : 𝔸ᶠ[𝓞 F, F]) v) := by
    have := valued_le_of_mem_finiteAdelicIdeal htd
      ((algebraMap_mem_finiteAdelicIdeal_iff dU _).mpr hh) v
    rwa [valued_algebraMap_eq] at this
  have hvh_le : v.valuation F (h : F) ≤ 1 := by
    change v.valuation F (algebraMap (𝓞 F) F h) ≤ 1
    rw [v.valuation_of_algebraMap]; exact v.intValuation_le_one h
  have hv2_ne : v.valuation F (2 : F) ≠ 0 := (v.valuation F).ne_zero_iff.mpr two_ne_zero
  suffices hgoal : v.valuation F (e * (α / g) * (h : F)) * v.valuation F (h : F) ≤
      v.valuation F (2 : F) * Valued.v ((td : 𝔸ᶠ[𝓞 F, F]) v) by
    rw [valued_algebraMap_eq, show (2 : F)⁻¹ * (e * (α / g) * (h : F) ^ 2) =
        (2 : F)⁻¹ * ((e * (α / g) * (h : F)) * (h : F)) by ring,
      map_mul, map_inv₀, map_mul]
    exact (mul_le_mul_of_nonneg_left hgoal zero_le).trans_eq (inv_mul_cancel_left₀ hv2_ne _)
  by_cases hv2 : (2 : 𝓞 F) ∈ v.asIdeal
  · have hv2_lt : v.valuation F (2 : F) < 1 := by
      rw [show (2 : F) = algebraMap (𝓞 F) F (2 : 𝓞 F) from (map_ofNat _ 2).symm,
        v.valuation_of_algebraMap]
      exact (v.intValuation_lt_one_iff_mem (2 : 𝓞 F)).mpr hv2
    have hval_α : v.valuation F α =
        Valued.v ((P.ϖ c : 𝔸ᶠ[𝓞 F, F]) v) *
          Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) v) *
          Valued.v ((x₁ : 𝔸ᶠ[𝓞 F, F]) v) := by
      rw [← valued_algebraMap_eq, hα_eq, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply,
        map_mul, map_mul]
    have hval_g : v.valuation F g =
        Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v) *
          Valued.v ((x₁ : 𝔸ᶠ[𝓞 F, F]) v) := by
      rw [← valued_algebraMap_eq, hg_eq, FiniteAdeleRing.mul_apply, map_mul]
    have hx1_ne : Valued.v ((x₁ : 𝔸ᶠ[𝓞 F, F]) v) ≠ 0 :=
      Valued.v.ne_zero_iff.mpr (coe_units_apply_ne_zero x₁ v)
    have hval_ratio : v.valuation F (α / g) =
        Valued.v ((P.ϖ c : 𝔸ᶠ[𝓞 F, F]) v) *
          (Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) v) /
            Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v)) := by
      rw [map_div₀, hval_α, hval_g, mul_div_mul_right _ _ hx1_ne, mul_div_assoc]
    have heϖ_eq : v.valuation F e * Valued.v ((P.ϖ c : 𝔸ᶠ[𝓞 F, F]) v) =
        Valued.v ((td : 𝔸ᶠ[𝓞 F, F]) v) :=
      le_antisymm (heϖ_le v) (htd_le_at_2 hv2)
    rcases hev v hv2 with hm0 | hm1
    · have hm1_one := (valued_col0_unit_of_lt_one hMint hMdet v).2 (hm0.trans_lt hv2_lt)
      have hz_le : v.valuation F (e * (α / g)) ≤
          v.valuation F (2 : F) * Valued.v ((td : 𝔸ᶠ[𝓞 F, F]) v) := by
        rw [map_mul, hval_ratio, ← mul_assoc, heϖ_eq, hm1_one, div_one, mul_comm]
        exact mul_le_mul_of_nonneg_right hm0 zero_le
      calc v.valuation F (e * (α / g) * (h : F)) * v.valuation F (h : F)
          = v.valuation F (e * (α / g)) * (v.valuation F (h : F) * v.valuation F (h : F)) := by
            rw [map_mul, mul_assoc]
        _ ≤ (v.valuation F (2 : F) * Valued.v ((td : 𝔸ᶠ[𝓞 F, F]) v)) * (1 * 1) :=
            mul_le_mul hz_le (mul_le_mul hvh_le hvh_le zero_le zero_le) zero_le zero_le
        _ = v.valuation F (2 : F) * Valued.v ((td : 𝔸ᶠ[𝓞 F, F]) v) := by rw [one_mul, mul_one]
    · have hm0_one := (valued_col0_unit_of_lt_one hMint hMdet v).1 (hm1.trans_lt hv2_lt)
      have hm1_ne : Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v) ≠ 0 := by
        intro h0
        exact (v.valuation F).ne_zero_iff.mpr hc (by rw [hval_g, h0, zero_mul])
      have htd_ne : Valued.v ((td : 𝔸ᶠ[𝓞 F, F]) v) ≠ 0 :=
        Valued.v.ne_zero_iff.mpr (coe_units_apply_ne_zero td v)
      have hh_le_2 : v.valuation F (h : F) ≤ v.valuation F (2 : F) := by
        have h1 : Valued.v ((td : 𝔸ᶠ[𝓞 F, F]) v) *
            (Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v))⁻¹ *
            v.valuation F (h : F) ≤ Valued.v ((td : 𝔸ᶠ[𝓞 F, F]) v) := by
          simpa [map_mul, hval_ratio, ← mul_assoc, heϖ_eq, hm0_one, one_div] using hh_le
        have h2 : (Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v))⁻¹ *
            v.valuation F (h : F) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left h1 (zero_le (a := (Valued.v ((td : 𝔸ᶠ[𝓞 F, F]) v))⁻¹))
          rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ htd_ne, one_mul] at this
        have h3 := mul_le_mul_of_nonneg_left h2
          (zero_le (a := Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v)))
        rw [← mul_assoc, mul_inv_cancel₀ hm1_ne, one_mul, mul_one] at h3
        exact h3.trans hm1
      exact (mul_le_mul hh_le hh_le_2 zero_le zero_le).trans_eq (mul_comm _ _)
  · have hv2_one : v.valuation F (2 : F) = 1 := by
      rw [show (2 : F) = algebraMap (𝓞 F) F (2 : 𝓞 F) from (map_ofNat _ 2).symm]
      exact valuation_int_eq_one_of_not_mem v hv2
    rw [hv2_one, one_mul]
    exact (mul_le_mul hh_le hvh_le zero_le zero_le).trans_eq (mul_one _)

end QuadraticParity

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
