module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpParams
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspCRT
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
import Mathlib.Algebra.Order.Star.Real

/-!
# Orbit-Factor Selection for Even Cusps

Proves:
1. `isPUnramCuspMat_e12_mul_F`: strips `E12 (cp.m_shift k)` from `cp.hγ'_pu k`.
2. Stability of `IsEvenCuspMat` under `GammaPrincipal P (natIdeal F hM) c` (`2 ∣ M`) and
   `posCongrScalarSubgroup 𝔫`, hence under `orbitCore M 𝔫 c₀`.
3. `exists_orbit_factor_even_cusp`: under `hsqf : PrimeToPSquarefreeProp F p 𝔫`, selects
   `j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫` (`j.2 = 1`) such that
   `IsEvenCuspMat P (orbitClass 𝔫 c₀ j.2) (orbitElem M 𝔫 c₀ (j.1 * h_c) j.2 * g)`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section Stability

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- Left multiplication by `E12 b` (`b ∈ periodIdeal P c`) preserves `IsPUnramCuspMat`. -/
lemma isPUnramCuspMat_e12_mul_F {P : PolarizationData F} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {c : NarrowClassGroup F} {γ : GL (Fin 2) F} (h : IsPUnramCuspMat P p 𝔫 c γ) {b : F}
    (hb : b ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)) :
    IsPUnramCuspMat P p 𝔫 c (E12 b * γ) := by
  obtain ⟨hγ, M, x₁, x₂, hfac, hMint, hMdet, h10int, h10c⟩ := h
  let u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (componentRep P c)⁻¹ * diagEmb (E12 b) * componentRep P c
  let bT : 𝔸ᶠ[𝓞 F, F] := (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] b
  have hu_mat : (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = !![1, bT; 0, 1] := by
    apply Matrix.ext; intro i j
    rw [Units.val_mul, Units.val_mul, componentRep_inv_eq P c]
    have h12 (r s : Fin 2) : (diagEmb (E12 b) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) r s =
        algebraMap F 𝔸ᶠ[𝓞 F, F] ((E12 b : Matrix (Fin 2) (Fin 2) F) r s) := rfl
    fin_cases i <;> fin_cases j <;>
      simp [componentRep, diagGL, Matrix.mul_apply, Fin.sum_univ_two, h12, E12_coe, bT]
  have hbT_int : bT ∈ integralAdeles (𝓞 F) F :=
    (mem_finiteAdelicIdeal_iff (P.ϖ c) (P.toFractionalIdeal_ϖ c)).mp
      ((algebraMap_mem_finiteAdelicIdeal_iff (periodIdeal P c) b).mpr hb)
  have hu_int (i j : Fin 2) :
      (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
    rw [hu_mat]; fin_cases i <;> fin_cases j <;>
      first | exact one_mem _ | exact hbT_int | exact zero_mem _
  have hu_det : u.det = 1 := Units.ext <| by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hu_mat]; simp
  have h10eq : ((u * M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 =
      (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 := by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hu_mat]; simp
  refine ⟨mul_mem (E12_mem_GL2Plus b) hγ, u * M, x₁, x₂, ?_, ?_, ?_, h10eq ▸ h10int, ?_⟩
  · rw [map_mul, hfac]; dsimp only [u]; group
  · intro i j
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact add_mem (mul_mem (hu_int i 0) (hMint 0 j)) (mul_mem (hu_int i 1) (hMint 1 j))
  · rw [map_mul, hu_det, one_mul]; exact hMdet
  · have hsub : (⟨((u * M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0,
        h10eq ▸ h10int⟩ : integralAdeles (𝓞 F) F) = ⟨_, h10int⟩ := Subtype.ext h10eq
    exact hsub.symm ▸ h10c

omit [NumberField.IsTotallyReal F] in
private lemma isEvenCuspMat_of_gammaPrincipal_two {P : PolarizationData F} {c : NarrowClassGroup F}
    {M_nat : ℕ} (hM : M_nat ≠ 0) (h2 : 2 ∣ M_nat) {h γ : GL (Fin 2) F}
    (hh : h ∈ GammaPrincipal P (natIdeal F hM) c) (hγ : IsEvenCuspMat P c γ) :
    IsEvenCuspMat P c (h * γ) := by
  obtain ⟨hγ_pos, M, x₁, x₂, hfac, hMint, hMdet, hev⟩ := hγ
  let 𝔪 := natIdeal F hM
  obtain ⟨hh_pos, h00, -, h01, h10, h11, -, ⟨v_det, hv_det⟩⟩ :=
    (mem_GammaPrincipal_iff P 𝔪 c).mp hh
  have h𝔪_le : (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) ≤ FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) := by
    obtain ⟨q, rfl⟩ := h2
    rw [show 𝔪.1 = Ideal.span {((2 * q : ℕ) : 𝓞 F)} from rfl,
      FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.spanSingleton_le_iff_mem, FractionalIdeal.mem_spanSingleton]
    exact ⟨(q : 𝓞 F), by
      rw [Algebra.smul_def, map_natCast, map_natCast, Nat.cast_mul, Nat.cast_ofNat, mul_comm]⟩
  let u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (componentRep P c)⁻¹ * diagEmb h * componentRep P c
  let u₂ : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F (Units.mk0 (2 : F) two_ne_zero)
  have hu_mat : (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      !![algebraMap F 𝔸ᶠ[𝓞 F, F] ((h : Matrix (Fin 2) (Fin 2) F) 0 0),
         (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
           algebraMap F 𝔸ᶠ[𝓞 F, F] ((h : Matrix (Fin 2) (Fin 2) F) 0 1);
         (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) *
           algebraMap F 𝔸ᶠ[𝓞 F, F] ((h : Matrix (Fin 2) (Fin 2) F) 1 0),
         algebraMap F 𝔸ᶠ[𝓞 F, F] ((h : Matrix (Fin 2) (Fin 2) F) 1 1)] := by
    apply Matrix.ext; intro i j
    rw [Units.val_mul, Units.val_mul, componentRep_inv_eq P c]
    have hdh (r s : Fin 2) : (diagEmb h : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) r s =
        algebraMap F 𝔸ᶠ[𝓞 F, F] ((h : Matrix (Fin 2) (Fin 2) F) r s) := rfl
    fin_cases i <;> fin_cases j <;>
      simp only [componentRep, diagGL, Matrix.mul_apply, Fin.sum_univ_two, hdh,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Units.val_one, TauCeti.diagGL_apply, ↓reduceIte, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        zero_ne_one, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
    · rw [mul_right_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    · exact mul_comm _ _
  have hϖ : toFractionalIdeal (P.ϖ c) = periodIdeal P c := P.toFractionalIdeal_ϖ c
  have hu01_le (v : HeightOneSpectrum (𝓞 F)) :
      Valued.v (((((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
          algebraMap F 𝔸ᶠ[𝓞 F, F] ((h : Matrix (Fin 2) (Fin 2) F) 0 1)) v) ≤
        v.valuation F (2 : F) := by
    have hmem : (h : Matrix (Fin 2) (Fin 2) F) 0 1 ∈
        ((periodIdeal P c * toPrincipalIdeal (𝓞 F) F (Units.mk0 (2 : F) two_ne_zero) :
          (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [Units.val_mul, coe_toPrincipalIdeal]
      exact (mul_le_mul_of_nonneg_left h𝔪_le (FractionalIdeal.zero_le _)) h01
    have htf : toFractionalIdeal (P.ϖ c * u₂) =
        periodIdeal P c * toPrincipalIdeal (𝓞 F) F (Units.mk0 (2 : F) two_ne_zero) := by
      rw [map_mul, hϖ, toFractionalIdeal_unitEmbedding]
    have hle := valued_le_of_mem_finiteAdelicIdeal htf
      ((algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr hmem) v
    rw [Units.val_mul, FiniteAdeleRing.mul_apply, map_mul, valued_two_eq] at hle
    have hϖ0 : Valued.v ((P.ϖ c : 𝔸ᶠ[𝓞 F, F]) v) ≠ 0 :=
      Valued.v.ne_zero_iff.mpr (coe_units_apply_ne_zero (P.ϖ c) v)
    rw [FiniteAdeleRing.mul_apply, map_mul, valued_coe_units_inv_apply]
    exact (mul_le_mul_of_nonneg_left hle zero_le).trans_eq (inv_mul_cancel_left₀ hϖ0 _)
  have hu10_le (v : HeightOneSpectrum (𝓞 F)) :
      Valued.v (((P.ϖ c : 𝔸ᶠ[𝓞 F, F]) *
          algebraMap F 𝔸ᶠ[𝓞 F, F] ((h : Matrix (Fin 2) (Fin 2) F) 1 0)) v) ≤
        v.valuation F (2 : F) := by
    have hmem : (h : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
        (((periodIdeal P c)⁻¹ * toPrincipalIdeal (𝓞 F) F (Units.mk0 (2 : F) two_ne_zero) :
          (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, coe_toPrincipalIdeal]
      exact (mul_le_mul_of_nonneg_left h𝔪_le (FractionalIdeal.zero_le _)) h10
    have htf : toFractionalIdeal ((P.ϖ c)⁻¹ * u₂) =
        (periodIdeal P c)⁻¹ * toPrincipalIdeal (𝓞 F) F (Units.mk0 (2 : F) two_ne_zero) := by
      rw [map_mul, map_inv, hϖ, toFractionalIdeal_unitEmbedding]
    have hle := valued_le_of_mem_finiteAdelicIdeal htf
      ((algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr hmem) v
    rw [Units.val_mul, FiniteAdeleRing.mul_apply, map_mul, valued_coe_units_inv_apply,
      valued_two_eq] at hle
    have hϖ0 : Valued.v ((P.ϖ c : 𝔸ᶠ[𝓞 F, F]) v) ≠ 0 :=
      Valued.v.ne_zero_iff.mpr (coe_units_apply_ne_zero (P.ϖ c) v)
    rw [FiniteAdeleRing.mul_apply, map_mul]
    exact (mul_le_mul_of_nonneg_left hle zero_le).trans_eq (mul_inv_cancel_left₀ hϖ0 _)
  have hv2_le_one (v : HeightOneSpectrum (𝓞 F)) : v.valuation F (2 : F) ≤ 1 := by
    rw [show (2 : F) = algebraMap (𝓞 F) F (2 : 𝓞 F) from (map_ofNat _ 2).symm,
      v.valuation_of_algebraMap]
    exact v.intValuation_le_one (2 : 𝓞 F)
  have hu_int (i j : Fin 2) :
      (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
    rw [hu_mat]; fin_cases i <;> fin_cases j
    · obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp h00
      exact (algebraMap_mem_integralAdeles_iff _).mpr ⟨a, ha⟩
    · exact mem_integralAdeles.mpr fun v ↦
        (mem_adicCompletionIntegers (𝓞 F) F v).mpr ((hu01_le v).trans (hv2_le_one v))
    · exact mem_integralAdeles.mpr fun v ↦
        (mem_adicCompletionIntegers (𝓞 F) F v).mpr ((hu10_le v).trans (hv2_le_one v))
    · obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp h11
      exact (algebraMap_mem_integralAdeles_iff _).mpr ⟨a, ha⟩
  have hu_det : u.det ∈ integralUnits (𝓞 F) F := by
    have hd : u.det = unitEmbedding (𝓞 F) F h.det := by
      dsimp only [u, diagEmb]; rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel,
        one_mul, Matrix.GeneralLinearGroup.map_det]; rfl
    rw [hd, ← hv_det, mem_integralUnits_iff_val_mem_and_inv_mem]
    refine ⟨(algebraMap_mem_integralAdeles_iff _).mpr ⟨v_det, rfl⟩, ?_⟩
    rw [← map_inv, ← map_inv]
    exact (algebraMap_mem_integralAdeles_iff _).mpr ⟨(v_det⁻¹ : (𝓞 F)ˣ), rfl⟩
  refine ⟨mul_mem hh_pos hγ_pos, u * M, x₁, x₂, ?_, ?_, by rw [map_mul]; exact mul_mem hu_det hMdet, ?_⟩
  · rw [map_mul, hfac]; dsimp only [u]; group
  · intro i j
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact add_mem (mul_mem (hu_int i 0) (hMint 0 j)) (mul_mem (hu_int i 1) (hMint 1 j))
  · intro v hv2
    have hM_le (i j : Fin 2) : Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v) ≤ 1 :=
      (mem_adicCompletionIntegers (𝓞 F) F v).mp (mem_integralAdeles.mp (hMint i j) v)
    have hu_le (i j : Fin 2) : Valued.v (((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v) ≤ 1 :=
      (mem_adicCompletionIntegers (𝓞 F) F v).mp (mem_integralAdeles.mp (hu_int i j) v)
    rcases hev v hv2 with hm0 | hm1
    · left
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, FiniteAdeleRing.add_apply,
        FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply]
      refine (Valuation.map_add Valued.v _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        exact (mul_le_mul (hu_le 0 0) hm0 zero_le zero_le).trans_eq (one_mul _)
      · rw [map_mul, show ((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1) = _ by rw [hu_mat]]
        exact (mul_le_mul (hu01_le v) (hM_le 1 0) zero_le zero_le).trans_eq (mul_one _)
    · right
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, FiniteAdeleRing.add_apply,
        FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply]
      refine (Valuation.map_add Valued.v _ _).trans (max_le ?_ ?_)
      · rw [map_mul, show ((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) = _ by rw [hu_mat]]
        exact (mul_le_mul (hu10_le v) (hM_le 0 0) zero_le zero_le).trans_eq (mul_one _)
      · rw [map_mul]
        exact (mul_le_mul (hu_le 1 1) hm1 zero_le zero_le).trans_eq (one_mul _)

private lemma isEvenCuspMat_of_posCongrScalar {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {c : NarrowClassGroup F} {s γ : GL (Fin 2) F}
    (hs : s ∈ posCongrScalarSubgroup 𝔫) (hγ : IsEvenCuspMat P c γ) :
    IsEvenCuspMat P c (s * γ) := by
  obtain ⟨hγ_pos, M, x₁, x₂, hfac, hMint, hMdet, hev⟩ := hγ
  rcases hs with ⟨a, rfl⟩
  let s₀ : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ)
  change IsEvenCuspMat P c (s₀ * γ)
  have hs_pos : s₀ ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, NumberField.isTotallyPositive_iff]
    intro w _
    have hdet : (s₀.det : F) = ((a : Fˣ) : F) ^ 2 := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      simp [s₀, Matrix.GeneralLinearGroup.scalar, sq]
    rw [hdet, map_pow]
    exact sq_pos_of_ne_zero (mt (map_eq_zero (realEmb w)).mp (a : Fˣ).ne_zero)
  let ua : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F (a : Fˣ)
  refine ⟨mul_mem hs_pos hγ_pos, M, ua * x₁, ua * x₂, ?_, hMint, hMdet, hev⟩
  rw [map_mul, hfac]
  have hsc : diagEmb s₀ = scalarGL ua := by
    apply Units.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [s₀, diagEmb, scalarGL, Matrix.GeneralLinearGroup.scalar, ua]
  have hd : diagGL (ua * x₁) (ua * x₂) = diagGL x₁ x₂ * scalarGL ua := by
    apply Units.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [diagGL, scalarGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  rw [hsc, hd, ← mul_assoc (componentRep P c * M), scalarGL_comm ua (componentRep P c * M * diagGL x₁ x₂)]

/-- **Orbit-factor selection under `hsqf`:** for any `OrbitCuspParams M 𝔫 c₀ g` and any
`h_c : OrbitG0 M 𝔫 c₀`, selects `j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫` (`j.2 = 1`) such that
`orbitElem M 𝔫 c₀ (j.1 * h_c) j.2 * g` is a 2-adically even cusp matrix. -/
theorem exists_orbit_factor_even_cusp {P : PolarizationData F} {p m_aux : ℕ}
    [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsqf : PrimeToPSquarefreeProp F p 𝔫) (c₀ : NarrowClassGroup F)
    {g : GL (Fin 2) F} (cp : OrbitCuspParams M 𝔫 c₀ g) (h_c : OrbitG0 M 𝔫 c₀) :
    ∃ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
      IsEvenCuspMat P (orbitClass 𝔫 c₀ j.2) (orbitElem M 𝔫 c₀ (j.1 * h_c) j.2 * g) := by
  have hm_mem : -cp.m_shift (1, 1) ∈
      (periodIdeal P (orbitClass 𝔫 c₀ 1) : FractionalIdeal (𝓞 F)⁰ F) := by
    refine Submodule.neg_mem _ ?_
    obtain ⟨y, hy, hyeq⟩ := FractionalIdeal.mem_singleton_mul.mp (cp.hm_shift (1, 1))
    rw [hyeq, show (((2 * orbitMOdd M (orbitClass 𝔫 c₀ 1) : ℕ) : F) * y) =
      ((2 * orbitMOdd M (orbitClass 𝔫 c₀ 1) : ℕ) : 𝓞 F) • y by
        rw [Algebra.smul_def, map_natCast]]
    exact Submodule.smul_mem _ _ hy
  have hγ0_pu : IsPUnramCuspMat P p 𝔫 c₀ (orbitElem M 𝔫 c₀ 1 1 * g) := by
    have h1 := isPUnramCuspMat_e12_mul_F (cp.hγ'_pu (1, 1)) hm_mem
    rw [← mul_assoc, show E12 (-cp.m_shift (1, 1)) * E12 (cp.m_shift (1, 1)) = 1 by
      apply Units.ext; apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [E12_coe, Matrix.mul_apply, Fin.sum_univ_two],
      one_mul, orbitClass_one] at h1
    exact h1
  obtain ⟨γ_ev, hγ_ev, hev0⟩ := exists_even_cusp_elem_of_pUnram hsqf hγ0_pu
  let g_ev : diamondOrbitSubgroup P 𝔫 c₀ :=
    ⟨γ_ev, Gamma_le_diamondOrbitSubgroup P 𝔫 c₀ hγ_ev⟩ * orbitG0Rep M 𝔫 c₀ 1
  let k₁ : OrbitG0 M 𝔫 c₀ := QuotientGroup.mk g_ev
  refine ⟨(k₁ * h_c⁻¹, 1), ?_⟩
  rw [inv_mul_cancel_right, orbitClass_one]
  let z : diamondOrbitSubgroup P 𝔫 c₀ := orbitG0Rep M 𝔫 c₀ k₁ * g_ev⁻¹
  have hz_core : z ∈ orbitCore M 𝔫 c₀ := by
    rw [← QuotientGroup.eq_one_iff (N := orbitCore M 𝔫 c₀),
      QuotientGroup.mk_mul, QuotientGroup.mk_inv, mk_orbitG0Rep]
    exact mul_inv_cancel k₁
  obtain ⟨s, hs, h, hh, hzsh⟩ :=
    (mem_orbitPreCoreSubgroup_iff P 𝔫 c₀ (orbitPrincipalSubgroup M 𝔫) z).mp
      (Subgroup.normalCore_le _ hz_core)
  have hh_princ : h ∈ orbitPrincipalSubgroup M 𝔫 c₀ := by
    have h1 := (Subgroup.mem_iInf.mp hh) 1
    rwa [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, orbitRep_one,
      inv_one, one_mul, mul_one, orbitClass_one] at h1
  have h2_dvd : 2 ∣ rmPrincipalMod P (M.e c₀) 1 (M.r c₀) (M.i c₀) 𝔫 c₀ :=
    ⟨(M.r c₀ ^ M.i c₀ * (M.r c₀ * M.r c₀ * 1)) * polDegree (P.t c₀) (M.e c₀) * Ideal.absNorm 𝔫.1, by
      dsimp only [rmPrincipalMod]; ring⟩
  have hmat_eq : orbitElem M 𝔫 c₀ k₁ 1 * g = s * (h * (γ_ev * (orbitElem M 𝔫 c₀ 1 1 * g))) := by
    have hrep : (orbitG0Rep M 𝔫 c₀ k₁ : GL (Fin 2) F) =
        s * h * (γ_ev * (orbitG0Rep M 𝔫 c₀ 1 : GL (Fin 2) F)) := by
      have hz_eq : orbitG0Rep M 𝔫 c₀ k₁ = z * g_ev := (inv_mul_cancel_right _ _).symm
      rw [hz_eq, Subgroup.coe_mul, hzsh]; rfl
    simp only [orbitElem, orbitRep_one, one_mul, hrep, mul_assoc]
  rw [hmat_eq]
  exact isEvenCuspMat_of_posCongrScalar hs
    (isEvenCuspMat_of_gammaPrincipal_two _ h2_dvd hh_princ.1 hev0)

end Stability

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
