module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.CongUnitBasics
public import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.CuspStabilizer
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.SplitCuspShift
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.YOrbGamma
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaUnitInvar
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.BorelQSeries
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Split `ExactCuspStabilizer` Witness for `p`-Unramified Cusps (`SplitExactCuspStab`)

For any `p`-unramified cusp `g_q : GL (Fin 2) F` (`IsPUnramCuspMat P p 𝔫 c₀ g_q`), constructs an
unconditional **split** `ExactCuspStabilizer` witness on the principal congruence subgroup
`principalCongSubgroup M_0 ≤ (g_q)⁻¹ (yOrbThetaGamma M 𝔫 c₀) g_q` (with `s = 0` from
`exists_split_cusp_shift`), where `M_hi_0 = (M_0.1)⁻¹ * dual 1`, `L_0 = M_hi_0`, and
`U_0 = unitCongSubgroup M_0` (`[U_0.FiniteIndex]`, `L_0 ≠ ⊥`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section PrincipalCongSubgroup

variable {F : Type} [Field F] [NumberField F]

/-- Principal congruence subgroup `Γ(M) = GL₂⁺(F) ∩ diagEmb⁻¹(principalLevel F 2 M)` in `GL₂(F)`. -/
def principalCongSubgroup [NumberField.IsTotallyReal F] (M : (Ideal (𝓞 F))⁰) :
    Subgroup (GL (Fin 2) F) :=
  GL2Plus F ⊓ (principalLevel F (Fin 2) M.1).comap diagEmb

lemma mem_principalCongSubgroup_iff [NumberField.IsTotallyReal F] (M : (Ideal (𝓞 F))⁰)
    {γ : GL (Fin 2) F} :
    γ ∈ principalCongSubgroup M ↔
      γ ∈ GL2Plus F ∧ diagEmb γ ∈ principalLevel F (Fin 2) M.1 :=
  Iff.rfl

lemma principalCongSubgroup_le_GL2Plus [NumberField.IsTotallyReal F] (M : (Ideal (𝓞 F))⁰) :
    principalCongSubgroup M ≤ GL2Plus F :=
  inf_le_left

lemma principalCongSubgroup_mono [NumberField.IsTotallyReal F] {M₁ M₂ : (Ideal (𝓞 F))⁰}
    (h : M₁.1 ≤ M₂.1) : principalCongSubgroup M₁ ≤ principalCongSubgroup M₂ :=
  inf_le_inf_left _ (Subgroup.comap_mono (principalLevel_mono F (Fin 2) h))

lemma diagEmb_entry_mem_integralAdeles_iff {γ : GL (Fin 2) F} {i j : Fin 2} :
    ((diagEmb γ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈
        integralAdeles (𝓞 F) F ↔
      (γ : Matrix (Fin 2) (Fin 2) F) i j ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  change algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ : Matrix (Fin 2) (Fin 2) F) i j) ∈ integralAdeles (𝓞 F) F ↔ _
  rw [algebraMap_mem_integralAdeles_iff, FractionalIdeal.mem_one_iff, RingHom.mem_range]
lemma diagEmb_entry_sub_mem_completedIdeal_iff {M : (Ideal (𝓞 F))⁰}
    {γ : GL (Fin 2) F} {i j : Fin 2}
    (hint : ((diagEmb γ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈
      integralAdeles (𝓞 F) F) :
    (⟨((diagEmb γ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j, hint⟩ -
        (if i = j then 1 else 0) : integralAdeles (𝓞 F) F) ∈ completedIdeal F M.1 ↔
      (γ : Matrix (Fin 2) (Fin 2) F) i j - (if i = j then 1 else 0) ∈ (M.1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have hM0 : M.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero M.2
  obtain ⟨a, ha⟩ := (algebraMap_mem_integralAdeles_iff ((γ : Matrix (Fin 2) (Fin 2) F) i j)).mp hint
  let c : 𝓞 F := if i = j then 1 else 0
  have hc_int : algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] c = if i = j then 1 else 0 := by
    dsimp only [c]; split_ifs <;> simp
  have hsub_eq : (⟨((diagEmb γ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j,
        hint⟩ - (if i = j then 1 else 0) : integralAdeles (𝓞 F) F) =
      algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (a - c) := by
    apply Subtype.ext
    have h1 : ((⟨((diagEmb γ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j,
          hint⟩ - (if i = j then 1 else 0) : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) =
        algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ : Matrix (Fin 2) (Fin 2) F) i j) -
          (if i = j then (1 : 𝔸ᶠ[𝓞 F, F]) else 0) := by split_ifs <;> rfl
    have h2 : (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (a - c) : 𝔸ᶠ[𝓞 F, F]) =
        algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] a - algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] c := by
      change algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (a - c) = _; rw [map_sub]
    rw [h1, h2, ← ha, hc_int, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
  rw [hsub_eq, algebraMap_mem_completedIdeal_iff hM0, FractionalIdeal.mem_coeIdeal]
  have ha_sub : algebraMap (𝓞 F) F (a - c) = (γ : Matrix (Fin 2) (Fin 2) F) i j -
      (if i = j then 1 else 0) := by rw [map_sub, ha]; dsimp only [c]; split_ifs <;> simp
  refine ⟨fun h ↦ ⟨a - c, h, ha_sub⟩, fun ⟨r, hr, hrx⟩ ↦ ?_⟩
  rwa [show a - c = r from IsFractionRing.injective (𝓞 F) F (ha_sub.trans hrx.symm)]
lemma entry_mem_one_of_principalLevel {M : (Ideal (𝓞 F))⁰} {γ : GL (Fin 2) F}
    (hγ : diagEmb γ ∈ principalLevel F (Fin 2) M.1) (i j : Fin 2) :
    (γ : Matrix (Fin 2) (Fin 2) F) i j ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
  diagEmb_entry_mem_integralAdeles_iff.mp ((mem_principalLevel_iff.mp hγ).1 i j)
lemma entry_sub_mem_of_principalLevel {M : (Ideal (𝓞 F))⁰} {γ : GL (Fin 2) F}
    (hγ : diagEmb γ ∈ principalLevel F (Fin 2) M.1) (i j : Fin 2) :
    (γ : Matrix (Fin 2) (Fin 2) F) i j - (if i = j then 1 else 0) ∈ (M.1 : FractionalIdeal (𝓞 F)⁰ F) :=
  (diagEmb_entry_sub_mem_completedIdeal_iff ((mem_principalLevel_iff.mp hγ).1 i j)).mp
    ((mem_principalLevel_iff.mp hγ).2.2 i j)

lemma upper_unit_of_principalLevel {M : (Ideal (𝓞 F))⁰} {γ : GL (Fin 2) F}
    (hγ : diagEmb γ ∈ principalLevel F (Fin 2) M.1) (h10 : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) :
    ∃ a d : (𝓞 F)ˣ, (a : F) = (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ∧
      (d : F) = (γ : Matrix (Fin 2) (Fin 2) F) 1 1 ∧
      (a : 𝓞 F) - 1 ∈ M.1 ∧ (d : 𝓞 F) - 1 ∈ M.1 := by
  obtain ⟨u, hu_det, _⟩ := det_sub_one_mem_of_principalLevel hγ
  obtain ⟨a₀, ha₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (entry_mem_one_of_principalLevel hγ 0 0)
  obtain ⟨d₀, hd₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (entry_mem_one_of_principalLevel hγ 1 1)
  have hdet_eq : a₀ * d₀ = u := FaithfulSMul.algebraMap_injective (𝓞 F) F (by
    rw [map_mul, ha₀, hd₀, ← hu_det, Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.det_fin_two, h10, mul_zero, sub_zero])
  let a : (𝓞 F)ˣ := ⟨a₀, d₀ * u⁻¹, by rw [← mul_assoc, hdet_eq, Units.mul_inv],
    by calc d₀ * (u⁻¹ : (𝓞 F)ˣ).1 * a₀ = (a₀ * d₀) * (u⁻¹ : (𝓞 F)ˣ).1 := by ring
      _ = 1 := by rw [hdet_eq, Units.mul_inv]⟩
  let d : (𝓞 F)ˣ := ⟨d₀, a₀ * u⁻¹, by rw [← mul_assoc, mul_comm d₀ a₀, hdet_eq, Units.mul_inv],
    by calc a₀ * (u⁻¹ : (𝓞 F)ˣ).1 * d₀ = (a₀ * d₀) * (u⁻¹ : (𝓞 F)ˣ).1 := by ring
      _ = 1 := by rw [hdet_eq, Units.mul_inv]⟩
  have ha_sub : (a : 𝓞 F) - 1 ∈ M.1 := by
    have hm := entry_sub_mem_of_principalLevel hγ 0 0
    simp only [↓reduceIte, FractionalIdeal.mem_coeIdeal] at hm
    obtain ⟨r, hr, hrx⟩ := hm
    rwa [show (a : 𝓞 F) - 1 = r from IsFractionRing.injective (𝓞 F) F (by
      simpa [a, ha₀, map_sub, map_one] using hrx.symm)]
  have hd_sub : (d : 𝓞 F) - 1 ∈ M.1 := by
    have hm := entry_sub_mem_of_principalLevel hγ 1 1
    simp only [↓reduceIte, FractionalIdeal.mem_coeIdeal] at hm
    obtain ⟨r, hr, hrx⟩ := hm
    rwa [show (d : 𝓞 F) - 1 = r from IsFractionRing.injective (𝓞 F) F (by
      simpa [d, hd₀, map_sub, map_one] using hrx.symm)]
  exact ⟨a, d, ha₀, hd₀, ha_sub, hd_sub⟩

/-- `unitCongSubgroup M` has finite index in `(𝓞 F)ˣ`. -/
lemma finiteIndex_unitCongSubgroup [NumberField.IsTotallyReal F] (M : (Ideal (𝓞 F))⁰) :
    (unitCongSubgroup (F := F) M).FiniteIndex := by
  have hM0 : M.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero M.2
  have hN0 : Ideal.absNorm M.1 ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hM0
  have _ : (sqCongUnitSubgroup (F := F) (Ideal.absNorm M.1)).FiniteIndex :=
    sqCongUnitSubgroup_finiteIndex (C := _) hN0
  refine Subgroup.finiteIndex_of_le (H := sqCongUnitSubgroup (F := F) (Ideal.absNorm M.1))
    fun u hu ↦ ?_
  rw [sqCongUnitSubgroup_eq_map] at hu
  obtain ⟨v, hv, hvu⟩ := hu
  change (v : (𝓞 F)ˣ) ^ 2 = u at hvu
  refine ⟨?_, ?_⟩
  · rw [← hvu, NumberField.mem_totallyPositiveIntegerUnits]
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact NumberField.isTotallyPositive_sq
      ((map_ne_zero_iff (algebraMap (𝓞 F) F) (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr v.ne_zero)
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hv
    have hsub : (u : 𝓞 F) - 1 = ((v : 𝓞 F) + 1) * ((v : 𝓞 F) - 1) := by
      rw [← hvu]; push_cast; ring
    rw [hsub, hk]
    exact M.1.mul_mem_left _ (M.1.mul_mem_right _ (Ideal.absNorm_mem M.1))

end PrincipalCongSubgroup

section SplitExactCuspStabilizer

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Split `ExactCuspStabilizer` on `principalCongSubgroup M_0` with `L = M_hi = M_0⁻¹ * dual 1`
and `U = unitCongSubgroup M_0`. -/
def principalCongExactCuspStabilizer (M_0 : (Ideal (𝓞 F))⁰) :
    let dual1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
      Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
        (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
    let M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ := (FractionalIdeal.mk0 F M_0)⁻¹ * dual1
    let L : Submodule ℤ F := ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ
    let U : Subgroup (𝓞 F)ˣ := unitCongSubgroup M_0
    ExactCuspStabilizer (principalCongSubgroup M_0) L M_hi le_rfl U (fun _ hu ↦ hu.1)
      (fun u _ ν (hν : ν ∈ (M_hi : FractionalIdeal (𝓞 F)⁰ F)) ↦ by
        change ((u : (𝓞 F)ˣ) : F) * ν ∈ (M_hi : FractionalIdeal (𝓞 F)⁰ F)
        rw [← Algebra.smul_def (u : 𝓞 F) ν]
        exact (M_hi : FractionalIdeal (𝓞 F)⁰ F).1.smul_mem (u : 𝓞 F) hν) := by
  intro dual1 M_hi L U
  have hMhi_eq : (M_hi : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.dual ℤ ℚ (M_0.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    change ((FractionalIdeal.mk0 F M_0)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
        (dual1 : FractionalIdeal (𝓞 F)⁰ F) = _
    rw [show (dual1 : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) from rfl,
      FractionalIdeal.dual_eq_mul_inv ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
      inv_one, mul_one, FractionalIdeal.dual_eq_mul_inv ℤ ℚ (M_0.1 : FractionalIdeal (𝓞 F)⁰ F),
      mul_comm]
    rfl
  have hdual_Mhi : FractionalIdeal.dual ℤ ℚ (M_hi : FractionalIdeal (𝓞 F)⁰ F) =
      (M_0.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hMhi_eq, FractionalIdeal.dual_dual]
  have hupper (b : F) (hb : b ∈ (M_0.1 : FractionalIdeal (𝓞 F)⁰ F)) :
      Matrix.GeneralLinearGroup.upperRightHom b ∈ principalCongSubgroup M_0 := by
    refine (mem_principalCongSubgroup_iff M_0).mpr ⟨?_, ?_⟩
    · rw [mem_GL2Plus_iff]
      simp [Matrix.GeneralLinearGroup.upperRightHom]
    · rw [mem_principalLevel_iff]
      have h_ent (m : GL (Fin 2) F) (i j : Fin 2)
          (hm : (m : Matrix (Fin 2) (Fin 2) F) i j ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
          ((diagEmb m : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈
            integralAdeles (𝓞 F) F :=
        diagEmb_entry_mem_integralAdeles_iff.mpr hm
      have hb_one : b ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := FractionalIdeal.coeIdeal_le_one hb
      have hnb_one : -b ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
        (1 : FractionalIdeal (𝓞 F)⁰ F).1.neg_mem hb_one
      have h_inv_eq : (Matrix.GeneralLinearGroup.upperRightHom b)⁻¹ =
          Matrix.GeneralLinearGroup.upperRightHom (-b) := by
        refine (eq_inv_of_mul_eq_one_right ?_).symm
        apply Units.ext; ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.GeneralLinearGroup.upperRightHom, Matrix.mul_apply]
      refine ⟨fun i j ↦ h_ent _ i j ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.upperRightHom, hb_one]
      · rw [← map_inv, h_inv_eq]
        exact h_ent _ i j (by
          fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.upperRightHom, hnb_one])
      · refine (diagEmb_entry_sub_mem_completedIdeal_iff _).mpr ?_
        fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.upperRightHom, hb]
  refine
    { hΓ_pos := principalCongSubgroup_le_GL2Plus M_0
      hdet_norm := fun γ hγ ↦ by
        obtain ⟨u, hu, _⟩ := det_sub_one_mem_of_principalLevel hγ.2
        have h3 : IsUnit (Algebra.norm ℤ (u : 𝓞 F)) :=
          isUnit_iff_exists_inv.mpr ⟨Algebra.norm ℤ ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F), by
            rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]⟩
        have h4 : Algebra.norm ℚ ((u : 𝓞 F) : F) = (Algebra.norm ℤ (u : 𝓞 F) : ℚ) :=
          Algebra.norm_localization ℤ (nonZeroDivisors ℤ) (u : 𝓞 F)
        rw [hu, h4]; rcases Int.isUnit_iff.mp h3 with h | h <;> simp [h]
      I_row := 1
      hrow_mem := fun γ hγ i j ↦ by
        change (γ : Matrix (Fin 2) (Fin 2) F) i j ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)
        exact entry_mem_one_of_principalLevel hγ.2 i j
      M_cong := M_0
      hcong_le := fun γ hpos hlev ↦ ⟨hpos, hlev⟩
      hMhi_dual_trans := fun b hb ↦ hupper b (hdual_Mhi ▸ hb)
      hΓ₀_trans := fun γ hγ h10 _ ν hν ↦ by
        obtain ⟨_, d, _, hd, _, _⟩ := upper_unit_of_principalLevel hγ.2 h10
        have hb : (γ : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ (M_0.1 : FractionalIdeal (𝓞 F)⁰ F) := by
          simpa using entry_sub_mem_of_principalLevel hγ.2 0 1
        have hd_inv : ((γ : Matrix (Fin 2) (Fin 2) F) 1 1)⁻¹ =
            algebraMap (𝓞 F) F ((d⁻¹ : (𝓞 F)ˣ) : 𝓞 F) := by
          have hmul : algebraMap (𝓞 F) F ((d : 𝓞 F) * ((d⁻¹ : (𝓞 F)ˣ) : 𝓞 F)) = 1 := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
          rw [map_mul, hd] at hmul
          exact (eq_inv_of_mul_eq_one_right hmul).symm
        have hba : (γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ : Matrix (Fin 2) (Fin 2) F) 1 1 ∈
            (M_0.1 : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [div_eq_mul_inv, hd_inv, mul_comm, ← Algebra.smul_def ((d⁻¹ : (𝓞 F)ˣ) : 𝓞 F)]
          exact (M_0.1 : FractionalIdeal (𝓞 F)⁰ F).1.smul_mem _ hb
        have hmem : ν * ((γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ : Matrix (Fin 2) (Fin 2) F) 1 1) ∈
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          have hmul := FractionalIdeal.mul_mem_mul hν hba
          have hid : (M_hi : FractionalIdeal (𝓞 F)⁰ F) * (M_0.1 : FractionalIdeal (𝓞 F)⁰ F) =
              FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
            change ((FractionalIdeal.mk0 F M_0)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
                (dual1 : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.mk0 F M_0 : FractionalIdeal (𝓞 F)⁰ F) = _
            rw [mul_right_comm, inv_mul_cancel₀ (FractionalIdeal.mk0 F M_0).ne_zero, one_mul]; rfl
          exact hid ▸ hmul
        obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hmem 1
          (FractionalIdeal.one_mem_one _)
        rw [Algebra.traceForm_apply, mul_one] at hk
        exact ⟨k, hk.symm⟩
      hΓ₀_exact := fun _ hν _ ↦ hν
      hΓ_inf_unit_mem := fun γ hγ h10 ↦ by
        obtain ⟨a, d, ha, hd, ha_sub, hd_sub⟩ := upper_unit_of_principalLevel hγ.2 h10
        have hd_ne : (γ : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := by
          rw [← hd]
          exact (map_ne_zero_iff (algebraMap (𝓞 F) F)
            (FaithfulSMul.algebraMap_injective (𝓞 F) F)).mpr d.ne_zero
        have hd_inv : algebraMap (𝓞 F) F ((d⁻¹ : (𝓞 F)ˣ) : 𝓞 F) =
            ((γ : Matrix (Fin 2) (Fin 2) F) 1 1)⁻¹ := by
          have hd1 : (γ : Matrix (Fin 2) (Fin 2) F) 1 1 *
              algebraMap (𝓞 F) F ((d⁻¹ : (𝓞 F)ˣ) : 𝓞 F) = 1 := by
            have hmul : algebraMap (𝓞 F) F ((d : 𝓞 F) * ((d⁻¹ : (𝓞 F)ˣ) : 𝓞 F)) = 1 := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
            rw [map_mul, hd] at hmul
            exact hmul
          exact eq_inv_of_mul_eq_one_right hd1
        have hu_pos : a * d⁻¹ ∈ NumberField.totallyPositiveIntegerUnits (K := F) := by
          rw [NumberField.mem_totallyPositiveIntegerUnits, Units.val_mul, map_mul, ha, hd_inv,
            ← div_eq_mul_inv]
          have hdet_pos : NumberField.IsTotallyPositive (γ.det : F) := mem_GL2Plus_iff.mp hγ.1
          have hdet_eq : (γ.det : F) =
              (γ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 1 1 := by
            rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h10, mul_zero, sub_zero]
          rw [show (γ : Matrix (Fin 2) (Fin 2) F) 0 0 / (γ : Matrix (Fin 2) (Fin 2) F) 1 1 =
              (γ.det : F) / ((γ : Matrix (Fin 2) (Fin 2) F) 1 1) ^ 2 by rw [hdet_eq, sq]; field_simp [hd_ne]]
          exact isTotallyPositive_div hdet_pos (NumberField.isTotallyPositive_sq hd_ne)
        have hu_sub : ((a * d⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 ∈ M_0.1 := by
          have hd1 : (d : 𝓞 F) * ((d⁻¹ : (𝓞 F)ˣ) : 𝓞 F) = 1 := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          have hrew : ((a * d⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 =
              ((d⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * (((a : 𝓞 F) - 1) - ((d : 𝓞 F) - 1)) := by
            calc ((a * d⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1
                = (a : 𝓞 F) * ((d⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - (d : 𝓞 F) * ((d⁻¹ : (𝓞 F)ˣ) : 𝓞 F) := by
                    rw [Units.val_mul, hd1]
              _ = ((d⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * (((a : 𝓞 F) - 1) - ((d : 𝓞 F) - 1)) := by ring
          rw [hrew]
          exact M_0.1.mul_mem_left _ (M_0.1.sub_mem ha_sub hd_sub)
        refine ⟨a * d⁻¹, ⟨hu_pos, hu_sub⟩, ?_⟩
        change (γ : Matrix (Fin 2) (Fin 2) F) 0 0 / (γ : Matrix (Fin 2) (Fin 2) F) 1 1 =
          algebraMap (𝓞 F) F ((a * d⁻¹ : (𝓞 F)ˣ) : 𝓞 F)
        rw [Units.val_mul, map_mul, ha, hd_inv, div_eq_mul_inv]
      hΓ_inf_unit_lift := fun u hu ↦ by
        have hsc1 : Matrix.GeneralLinearGroup.scalar (Fin 2) (1 : Fˣ) = 1 := by
          apply Units.ext; ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.scalar]
        refine ⟨1, (mem_principalCongSubgroup_iff M_0).mpr ⟨?_, ?_⟩⟩
        · rw [hsc1, one_mul, mem_GL2Plus_iff]
          simpa [diagGLF] using hu.1
        · rw [hsc1, one_mul, mem_principalLevel_iff]
          have hint : ∀ i j, ((diagEmb (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u) 1) :
              GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F :=
            fun i j ↦ by
              fin_cases i <;> fin_cases j
              · simp [diagEmb, diagGLF]
              · simp [diagEmb, diagGLF, zero_mem]
              · simp [diagEmb, diagGLF, zero_mem]
              · simp [diagEmb, diagGLF, one_mem]
          have hinv : ∀ i j, ((↑(diagEmb (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u) 1))⁻¹ :
              GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F :=
            fun i j ↦ by
              have hi : (diagEmb (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u) 1))⁻¹ =
                  diagEmb (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u⁻¹) 1) := by
                rw [← map_inv (diagEmb (F := F))]
                congr 1; apply Units.ext; apply Matrix.ext; intro r s
                have h_e0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
                have h_e1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
                fin_cases r <;> fin_cases s <;>
                  simp [diagGLF, Matrix.inv_def, h_e0, h_e1]
              rw [hi]; fin_cases i <;> fin_cases j
              · simp [diagEmb, diagGLF]
                have hmul : algebraMap (𝓞 F) F ((u : 𝓞 F) * ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F)) = 1 := by
                  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
                rw [map_mul] at hmul
                exact ⟨((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F), eq_inv_of_mul_eq_one_right hmul⟩
              · simp [diagEmb, diagGLF, zero_mem]
              · simp [diagEmb, diagGLF, zero_mem]
              · simp [diagEmb, diagGLF, one_mem]
          refine ⟨hint, hinv, fun i j ↦ (diagEmb_entry_sub_mem_completedIdeal_iff _).mpr ?_⟩
          fin_cases i <;> fin_cases j
          · simpa [diagEmb, diagGLF, FractionalIdeal.mem_coeIdeal] using
              ⟨(u : 𝓞 F) - 1, hu.2, by simp [map_sub, map_one]⟩
          · simp [diagGLF, zero_mem]
          · simp [diagGLF, zero_mem]
          · simp [diagGLF, zero_mem] }

variable {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Split `ExactCuspStabilizer` witness for any `p`-unramified cusp `g_q` of `yOrbUnr`. -/
theorem exists_split_exactCuspStabilizer (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F}
    (hg_pu : IsPUnramCuspMat P p 𝔫 c₀ g_q) :
    ∃ (s : F) (M_0 : (Ideal (𝓞 F))⁰),
      s ∈ Set.range (algebraMap (𝓞 F) F) ∧
      (let g'_q := g_q * E12 s
       IsPUnramCuspMat P p 𝔫 c₀ g'_q ∧
       principalCongSubgroup M_0 ≤ Subgroup.comap (MulAut.conj g'_q).toMonoidHom (yOrbThetaGamma M 𝔫 c₀) ∧
       let dual1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
         Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
           (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
       let M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ := (FractionalIdeal.mk0 F M_0)⁻¹ * dual1
       let L : Submodule ℤ F := ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ
       let U : Subgroup (𝓞 F)ˣ := unitCongSubgroup M_0
       L ≠ ⊥ ∧ U.FiniteIndex ∧
       Nonempty (ExactCuspStabilizer (principalCongSubgroup M_0) L M_hi le_rfl U
         (fun _ hu ↦ hu.1) (fun u _ ν (hν : ν ∈ (M_hi : FractionalIdeal (𝓞 F)⁰ F)) ↦ by
           change ((u : (𝓞 F)ˣ) : F) * ν ∈ (M_hi : FractionalIdeal (𝓞 F)⁰ F)
           rw [← Algebra.smul_def (u : 𝓞 F) ν]
           exact (M_hi : FractionalIdeal (𝓞 F)⁰ F).1.smul_mem (u : 𝓞 F) hν))) := by
  obtain ⟨s, -, hs_int, hpu', _, _⟩ := exists_split_cusp_shift M 𝔫 c₀ hg_pu
  have hg'_pos : g_q * E12 s ∈ GL2Plus F := hpu'.1
  obtain ⟨M_0, hM0⟩ := exists_principalLevel_le_conj_yOrbThetaGamma M 𝔫 c₀ hg'_pos
  let dual1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
      (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
  let M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ := (FractionalIdeal.mk0 F M_0)⁻¹ * dual1
  have hL_ne : (((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ) ≠ ⊥ := fun hbot ↦ by
    apply M_hi.ne_zero; apply FractionalIdeal.ext; intro x
    have hx : x ∈ (M_hi : FractionalIdeal (𝓞 F)⁰ F) ↔ x = 0 := by
      change x ∈ (((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ) ↔ x = 0
      rw [hbot]; exact Submodule.mem_bot ℤ
    simpa [FractionalIdeal.mem_zero_iff] using hx
  exact ⟨s, M_0, hs_int, hpu', fun γ hγ ↦ hM0 γ hγ.1 hγ.2, hL_ne,
    finiteIndex_unitCongSubgroup M_0, ⟨principalCongExactCuspStabilizer M_0⟩⟩

end SplitExactCuspStabilizer

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
