module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonGlobalSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.AdelicCoords
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Etale.IndEtale

/-!
# Ideal-Torsion Kernel of Orbit Möbius Isogenies (`Constants/OrbitKerIdeal`)

Proves `exists_ker_ideal_of_orbit_moebius`: for any relative orbit Möbius isogeny `φ₀ : A₁ ⟶ A₂`,
there exists an ideal `𝔞_j : Ideal (𝓞 F)` such that `x ≫ φ₀ = 0 ↔ ∀ α ∈ 𝔞_j, α • x = 0`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  Limits MonoidalCategory NumberField Over TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  New New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section OrbitKerIdeal

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Ideal-torsion characterization of `ker(φ₀)` for a relative orbit Möbius isogeny. -/
theorem exists_ker_ideal_of_orbit_moebius (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₁ c_q : NarrowClassGroup F) {γ' : GL (Fin 2) F} (hγ' : γ' ∈ GL2Plus F)
    {u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} {s' : 𝔸ᶠ[𝓞 F, F]ˣ} (hu' : u' ∈ K1 𝔫)
    (hdecomp : diagEmb γ' * componentRep P c₁ = componentRep P c_q * u' * (scalarGL s')⁻¹)
    (τ₁ : HilbertHalfSpace F) {s₁ M_ker : ℕ} (hs₁ : s₁ ≠ 0) (hM_ker : M_ker ≠ 0)
    (hs₁_lat : ∀ v ∈ polarizationLattice (P.t c₁ : FractionalIdeal (𝓞 F)⁰ F),
      (s₁ : F) • (v ᵥ* ((γ'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) ∈
        polarizationLattice (P.t c_q : FractionalIdeal (𝓞 F)⁰ F))
    (φ₀ : (M.X c₁).fiber ((M.X c₁).ηU τ₁) ⟶ (M.X c_q).fiber ((M.X c_q).ηU (γ' • τ₁)))
    (φd₀ : (M.X c_q).fiber ((M.X c_q).ηU (γ' • τ₁)) ⟶ (M.X c₁).fiber ((M.X c₁).ηU τ₁))
    (hφd₀_add : IsAdditive φd₀)
    (hφ₀_exp : ∀ z : RMComplexSpace F,
      ((M.X c₁).u τ₁).expMap z ≫ φ₀ = ((M.X c_q).u (γ' • τ₁)).expMap (rmMoebiusMap (s₁ : F) γ' τ₁ z))
    (h_l₀ : φ₀ ≫ φd₀ = M_ker • 𝟙 ((M.X c₁).fiber ((M.X c₁).ηU τ₁))) :
    ∃ 𝔞_j : Ideal (𝓞 F), ∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (M.X c₁).fiber ((M.X c₁).ηU τ₁),
      x ≫ φ₀ = 0 ↔ ∀ α ∈ 𝔞_j, α • x = 0 := by
  let : IsAdditive φd₀ := hφd₀_add
  let X₁ := M.X c₁; let X₂ := M.X c_q
  let c_j : 𝔸ᶠ[𝓞 F, F]ˣ :=
    unitEmbedding (𝓞 F) F (Units.mk0 (s₁ : F) (Nat.cast_ne_zero.mpr hs₁)) *
      P.ϖ c₁ * (P.ϖ c_q)⁻¹ * s'
  obtain ⟨hu'_int, hu'_inv_int, -, -⟩ := mem_level1_iff.mp hu'
  have hcj_int : (c_j : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F :=
    moebius_scalar_mem_integralAdeles P c₁ c_q hu' hdecomp hs₁ hs₁_lat
  let J_frac : (FractionalIdeal (𝓞 F)⁰ F)ˣ := toFractionalIdeal c_j
  have hJ_le_one : (J_frac : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 :=
    (toFractionalIdeal_le_one_iff c_j).mpr hcj_int
  let 𝔞_j : Ideal (𝓞 F) :=
    ((J_frac : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)
  refine ⟨𝔞_j, fun x ↦ ?_⟩
  obtain ⟨z, rfl⟩ := (X₁.u τ₁).surjective x
  have hker_mem : (X₁.u τ₁).expMap z ≫ φ₀ = 0 → M_ker • z ∈ rmLattice (P.t c₁) τ₁ := fun hx0 ↦ by
    rw [← X₁.u_lattice τ₁, (X₁.u τ₁).eq_zero_iff, map_nsmul]
    have h1 := congrArg (· ≫ φd₀) hx0
    rw [Category.assoc, h_l₀, comp_nsmul, Category.comp_id, AddMonObj.zero_comp] at h1
    exact h1
  constructor
  · intro hx0 α hα
    obtain ⟨w, -, hw_eq⟩ := hker_mem hx0
    have hMF : (M_ker : F) ≠ 0 := Nat.cast_ne_zero.mpr hM_ker
    let v : Fin 2 → F := (M_ker : F)⁻¹ • w
    have hz_eq : z = rmPeriodMap τ₁ v := by
      have h1 : (M_ker : ℂ) • z = (M_ker : ℂ) • rmPeriodMap τ₁ v := by
        rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← hw_eq, ← map_nsmul]
        congr 1; ext i; simp [v, nsmul_eq_mul, mul_inv_cancel_left₀ hMF]
      exact smul_right_injective (RMComplexSpace F) (Nat.cast_ne_zero.mpr hM_ker : (M_ker : ℂ) ≠ 0) h1
    rw [hz_eq, ← X₁.u_smul τ₁ α, ← (X₁.u τ₁).eq_zero_iff, X₁.u_lattice τ₁]
    rw [hz_eq, hφ₀_exp, rmMoebiusMap_rmPeriodMap _ hγ', ← (X₂.u (γ' • τ₁)).eq_zero_iff,
      X₂.u_lattice (γ' • τ₁)] at hx0
    obtain ⟨w₂, hw₂_lat, hw₂_eq⟩ := hx0
    have hv_im : (s₁ : F) • (v ᵥ* ((γ'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) ∈
        polarizationLattice (P.t c_q : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [Matrix.coe_units_inv]
      rwa [rmPeriodMap_injective (γ' • τ₁) hw₂_eq] at hw₂_lat
    have had := (mem_polarizationLattice_iff_toAdel P c_q _).mp hv_im
    rw [toAdel_moebius_eq P c₁ c_q hdecomp hs₁ v] at had
    have hcj_v (i : Fin 2) : (c_j : 𝔸ᶠ[𝓞 F, F]) * toAdel P c₁ v i ∈ integralAdeles (𝓞 F) F := by
      have heq : (c_j : 𝔸ᶠ[𝓞 F, F]) * toAdel P c₁ v i =
          (((c_j : 𝔸ᶠ[𝓞 F, F]) • (toAdel P c₁ v ᵥ*
              ((u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]))) 0) *
            ((u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 i +
          (((c_j : 𝔸ᶠ[𝓞 F, F]) • (toAdel P c₁ v ᵥ*
              ((u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]))) 1) *
            ((u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 i := by
        have hid0 := congrFun (congrFun u'.inv_mul 0) i
        have hid1 := congrFun (congrFun u'.inv_mul 1) i
        simp only [Matrix.mul_apply, Fin.sum_univ_two] at hid0 hid1
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at hid0 hid1
          linear_combination -(c_j : 𝔸ᶠ[𝓞 F, F]) * toAdel P c₁ v 0 * hid0 -
            (c_j : 𝔸ᶠ[𝓞 F, F]) * toAdel P c₁ v 1 * hid1
        · simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at hid0 hid1
          linear_combination -(c_j : 𝔸ᶠ[𝓞 F, F]) * toAdel P c₁ v 0 * hid0 -
            (c_j : 𝔸ᶠ[𝓞 F, F]) * toAdel P c₁ v 1 * hid1
      rw [heq]; exact add_mem (mul_mem (had 0) (hu'_int 0 i)) (mul_mem (had 1) (hu'_int 1 i))
    have hα_int : (((c_j⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (α : F)) ∈
        integralAdeles (𝓞 F) F :=
      (mem_finiteAdelicIdeal_iff c_j rfl).mp ((algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr hα)
    refine ⟨(α : F) • v, (mem_polarizationLattice_iff_toAdel P c₁ _).mpr fun i ↦ ?_,
      by ext pl; simp [rmIntAction, rmPeriodMap, Algebra.smul_def, map_mul, Complex.ofReal_mul]; ring⟩
    rw [toAdel_smul, Pi.smul_apply, smul_eq_mul,
      show algebraMap F 𝔸ᶠ[𝓞 F, F] (α : F) * toAdel P c₁ v i =
        ((((c_j⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (α : F)) *
          ((c_j : 𝔸ᶠ[𝓞 F, F]) * toAdel P c₁ v i)) by
        calc algebraMap F 𝔸ᶠ[𝓞 F, F] (α : F) * toAdel P c₁ v i
            = ((((c_j⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (c_j : 𝔸ᶠ[𝓞 F, F])) *
                (algebraMap F 𝔸ᶠ[𝓞 F, F] (α : F) * toAdel P c₁ v i)) := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          _ = _ := by ring]
    exact mul_mem hα_int (hcj_v i)
  · intro hall
    have hα_ne : ∃ α ∈ 𝔞_j, (α : F) ≠ 0 := by
      obtain ⟨y, hyJ, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (show ((J_frac : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ≠ ⊥ from fun hbot ↦
          J_frac.ne_zero (FractionalIdeal.coeToSubmodule_injective
            (hbot.trans FractionalIdeal.coeToSubmodule_zero.symm)))
      obtain ⟨α, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hJ_le_one hyJ)
      exact ⟨α, hyJ, hy0⟩
    obtain ⟨α₀, hα₀_mem, hα₀_ne⟩ := hα_ne
    have hα₀_lat : rmIntAction α₀ z ∈ rmLattice (P.t c₁) τ₁ := by
      rw [← X₁.u_lattice τ₁, (X₁.u τ₁).eq_zero_iff, X₁.u_smul τ₁ α₀]; exact hall α₀ hα₀_mem
    obtain ⟨w₀, -, hw₀_eq⟩ := hα₀_lat
    let v : Fin 2 → F := (α₀ : F)⁻¹ • w₀
    have hz_eq : z = rmPeriodMap τ₁ v := by
      ext pl
      have h1 := congrFun hw₀_eq pl
      simp only [rmIntAction, rmPeriodMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul,
        Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, v] at h1 ⊢
      have hne : (realEmb pl (α₀ : F) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by simpa using (map_ne_zero (realEmb pl)).mpr hα₀_ne)
      apply mul_left_cancel₀ hne
      rw [← h1]; simp [map_inv₀]; field_simp [hne]
    rw [hz_eq, hφ₀_exp, rmMoebiusMap_rmPeriodMap _ hγ', ← (X₂.u (γ' • τ₁)).eq_zero_iff,
      X₂.u_lattice (γ' • τ₁)]
    refine ⟨_, (mem_polarizationLattice_iff_toAdel P c_q _).mpr ?_, rfl⟩
    rw [← Matrix.coe_units_inv, toAdel_moebius_eq P c₁ c_q hdecomp hs₁ v]
    have hcj_v (i : Fin 2) : (c_j : 𝔸ᶠ[𝓞 F, F]) * toAdel P c₁ v i ∈ integralAdeles (𝓞 F) F := by
      have hmul_mem (α : 𝓞 F) (hα : α ∈ 𝔞_j) :
          (α : F) • v ∈ polarizationLattice (P.t c₁ : FractionalIdeal (𝓞 F)⁰ F) := by
        have h1 := hall α hα
        rw [hz_eq, ← X₁.u_smul τ₁ α, ← (X₁.u τ₁).eq_zero_iff, X₁.u_lattice τ₁] at h1
        obtain ⟨w, hw_lat, hw_eq⟩ := h1
        have h2 : rmPeriodMap τ₁ w = rmPeriodMap τ₁ ((α : F) • v) := by
          rw [hw_eq]; ext pl
          simp [rmIntAction, rmPeriodMap, Algebra.smul_def, map_mul, Complex.ofReal_mul]; ring
        rwa [rmPeriodMap_injective τ₁ h2] at hw_lat
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · have hv0 : v 0 ∈ ((J_frac⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
          have hle : (J_frac : FractionalIdeal (𝓞 F)⁰ F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ (v 0) ≤ 1 := by
            rw [FractionalIdeal.mul_le]
            intro x hx y hy
            obtain ⟨α, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hJ_le_one hx)
            obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hy
            rw [Algebra.smul_def, mul_left_comm]
            exact Submodule.smul_mem _ r (mem_polarizationLattice.mp (hmul_mem α hx)).1
          have hle' : ((J_frac⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) *
              ((J_frac : FractionalIdeal (𝓞 F)⁰ F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ (v 0)) ≤
              ((J_frac⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) * 1 :=
            FractionalIdeal.mul_le.mpr fun a ha b hb ↦ FractionalIdeal.mul_mem_mul ha (hle hb)
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_one] at hle'
          exact hle' (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ (v 0))
        have hfa := (mem_finiteAdelicIdeal_iff c_j⁻¹ (map_inv _ _)).mp
          ((algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr hv0)
        simpa [toAdel] using hfa
      · have hv1 : v 1 ∈ (((J_frac⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) * periodIdeal P c₁ :
            (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
          have hle : (J_frac : FractionalIdeal (𝓞 F)⁰ F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ (v 1) ≤
              (periodIdeal P c₁ : FractionalIdeal (𝓞 F)⁰ F) := by
            rw [FractionalIdeal.mul_le]
            intro x hx y hy
            obtain ⟨α, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hJ_le_one hx)
            obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hy
            rw [Algebra.smul_def, mul_left_comm]
            have h1 := (mem_polarizationLattice.mp (hmul_mem α hx)).2
            have h1' : (α : F) * v 1 ∈ (periodIdeal P c₁ : FractionalIdeal (𝓞 F)⁰ F) := by
              simpa [periodIdeal] using h1
            exact Submodule.smul_mem _ r h1'
          have hle' : ((J_frac⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) *
              ((J_frac : FractionalIdeal (𝓞 F)⁰ F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ (v 1)) ≤
              ((J_frac⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) *
                (periodIdeal P c₁ : FractionalIdeal (𝓞 F)⁰ F) :=
            FractionalIdeal.mul_le.mpr fun a ha b hb ↦ FractionalIdeal.mul_mem_mul ha (hle hb)
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hle'
          exact hle' (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ (v 1))
        have hfa := (mem_finiteAdelicIdeal_iff (c_j⁻¹ * P.ϖ c₁)
            (by rw [map_mul, map_inv, P.toFractionalIdeal_ϖ]; rfl)).mp
          ((algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr hv1)
        convert hfa using 1
        simp [toAdel, mul_inv_rev]; ring
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_add]
    rw [← mul_assoc, ← mul_assoc]
    exact add_mem (mul_mem (hcj_v 0) (hu'_inv_int 0 i)) (mul_mem (hcj_v 1) (hu'_inv_int 1 i))

end OrbitKerIdeal

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
