module

public import Lib.HilbertModularForms.Eisenstein.Analytic.CuspDetOne
public import Lib.HilbertModularForms.Newforms.DescentAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.PUnramCuspMat
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ScaleIdele
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# General `p`-Unramified Cusp Matrices (`GeneralCuspLift`)

1. `exists_componentRep_change_polarization`: converts `componentRep P' cl` to `componentRep P cl`
   via a totally positive `x : Fˣ` and an integral unit `u_ϖ ∈ integralUnits (𝓞 F) F`.
2. `exists_pUnramCusp_mat_of_cusp`: for ANY polarization `P'` and ANY `p`-unramified cusp
   representative `𝒜 : CuspRep F` (`𝒜.toCusp P' 𝔫 ∈ CuspPUnram p 𝔫`, `𝒜.mat.det = 1`), builds
   `γ_g : GL (Fin 2) F`, `t : F`, `u ∈ K1 𝔫` such that
   - `IsPUnramCuspMat P p 𝔫 𝒜.cl γ_g`, and
   - `cuspRepToGL P' 𝒜 = diagEmb (E12 (-t)) * (diagEmb γ_g⁻¹ * componentRep P 𝒜.cl) * u`.
3. `isPUnramCuspMat_orbitElem_mul`: left-multiplying by `γ_k * γ_j⁻¹` preserves `IsPUnramCuspMat`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section GeneralCuspMat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma diagEmb_diagGLF (a b : Fˣ) :
    diagEmb (diagGLF a b) = diagGL (unitEmbedding (𝓞 F) F a) (unitEmbedding (𝓞 F) F b) :=
  Units.ext <| Matrix.ext fun i j ↦ by
    change algebraMap F 𝔸ᶠ[𝓞 F, F] ((diagGLF a b : Matrix (Fin 2) (Fin 2) F) i j) = _
    fin_cases i <;> fin_cases j <;> simp [diagGLF, diagGL]

omit [NumberField.IsTotallyReal F] in
private lemma diagGL_mul_entry (a b : 𝔸ᶠ[𝓞 F, F]ˣ) (A : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    ((diagGL a b : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * A) 0 0 = (a : 𝔸ᶠ[𝓞 F, F]) * A 0 0 ∧
    ((diagGL a b : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * A) 0 1 = (a : 𝔸ᶠ[𝓞 F, F]) * A 0 1 ∧
    ((diagGL a b : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * A) 1 0 = (b : 𝔸ᶠ[𝓞 F, F]) * A 1 0 ∧
    ((diagGL a b : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * A) 1 1 = (b : 𝔸ᶠ[𝓞 F, F]) * A 1 1 := by
  simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two]

omit [NumberField.IsTotallyReal F] in
private lemma mul_diagGL_entry (A : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) (c d : 𝔸ᶠ[𝓞 F, F]ˣ) :
    (A * (diagGL c d : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) 0 0 = A 0 0 * (c : 𝔸ᶠ[𝓞 F, F]) ∧
    (A * (diagGL c d : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) 0 1 = A 0 1 * (d : 𝔸ᶠ[𝓞 F, F]) ∧
    (A * (diagGL c d : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) 1 0 = A 1 0 * (c : 𝔸ᶠ[𝓞 F, F]) ∧
    (A * (diagGL c d : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) 1 1 = A 1 1 * (d : 𝔸ᶠ[𝓞 F, F]) := by
  simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two]

omit [NumberField.IsTotallyReal F] in
/-- Conversion of `componentRep P' cl` to `componentRep P cl` via a totally positive scalar `x : Fˣ`
and an integral unit `u_ϖ ∈ integralUnits (𝓞 F) F`. -/
lemma exists_componentRep_change_polarization (P P' : PolarizationData F) (cl : NarrowClassGroup F) :
    ∃ (x : Fˣ) (u_ϖ : 𝔸ᶠ[𝓞 F, F]ˣ),
      NumberField.IsTotallyPositive (x : F) ∧
      u_ϖ ∈ integralUnits (𝓞 F) F ∧
      componentRep P' cl = diagEmb (diagGLF x⁻¹ 1) * componentRep P cl * diagGL u_ϖ 1 := by
  have hmk : NarrowClassGroup.mk (P'.t cl) = NarrowClassGroup.mk (P.t cl) := by rw [P'.mk_t, P.mk_t]
  obtain ⟨z, hz, hz_eq⟩ := NarrowClassGroup.mk_eq_mk_iff.mp hmk
  obtain ⟨x₀, hx₀_pos, rfl⟩ := mem_narrowPrincipalSubgroup.mp hz
  let x : Fˣ := x₀⁻¹
  have hx_pos : NumberField.IsTotallyPositive (x : F) := by simpa [x] using hx₀_pos.inv
  have htx : P'.t cl = toPrincipalIdeal (𝓞 F) F x * P.t cl := by
    dsimp only [x]; rw [← hz_eq, map_inv, mul_comm (P'.t cl), ← mul_assoc, inv_mul_cancel, one_mul]
  let ux : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F x⁻¹
  let u_ϖ : 𝔸ᶠ[𝓞 F, F]ˣ := (ux * P.ϖ cl)⁻¹ * P'.ϖ cl
  have hper_eq : periodIdeal P' cl = toPrincipalIdeal (𝓞 F) F x⁻¹ * periodIdeal P cl := by
    apply Units.ext
    simp only [periodIdeal, coe_polarizationCoordinateIdeal, Units.val_mul, coe_toPrincipalIdeal]
    have ht : (P'.t cl : FractionalIdeal (𝓞 F)⁰ F) =
        (toPrincipalIdeal (𝓞 F) F x : FractionalIdeal (𝓞 F)⁰ F) * (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [htx, Units.val_mul]
    rw [ht, mul_inv, ← coe_toPrincipalIdeal, ← Units.val_inv_eq_inv_val, ← map_inv, mul_assoc]
  have hu_int : u_ϖ ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker]; dsimp only [u_ϖ, ux]
    rw [map_mul, map_inv, map_mul, toFractionalIdeal_unitEmbedding, P.toFractionalIdeal_ϖ, P'.toFractionalIdeal_ϖ]
    change (toPrincipalIdeal (𝓞 F) F x⁻¹ * periodIdeal P cl)⁻¹ * periodIdeal P' cl = 1
    rw [hper_eq, inv_mul_cancel]
  refine ⟨x, u_ϖ, hx_pos, hu_int, ?_⟩
  rw [diagEmb_diagGLF, show unitEmbedding (𝓞 F) F 1 = 1 from map_one _]
  simp only [componentRep, diagGL, ← map_mul]; congr 1
  apply funext; intro i; fin_cases i
  · change P'.ϖ cl = ux * P.ϖ cl * u_ϖ; dsimp only [u_ϖ]; group
  · simp

/-- For any `p`-unramified cusp representative `𝒜` (`det = 1`) relative to any polarization `P'`,
produces `γ_g : GL (Fin 2) F`, `t : F`, `u ∈ K1 𝔫` with `IsPUnramCuspMat P p 𝔫 𝒜.cl γ_g` and
`cuspRepToGL P' 𝒜 = diagEmb (E12 (-t)) * (diagEmb γ_g⁻¹ * componentRep P 𝒜.cl) * u`. -/
theorem exists_pUnramCusp_mat_of_cusp (P P' : PolarizationData F) {p : ℕ} [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (𝒜 : CuspRep F)
    (hpu : 𝒜.toCusp P' 𝔫 ∈ CuspPUnram p 𝔫) (hdet : 𝒜.mat.det = 1) :
    ∃ (γ_g : GL (Fin 2) F) (t : F) (u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
      IsPUnramCuspMat P p 𝔫 𝒜.cl γ_g ∧
      u ∈ K1 𝔫 ∧
      cuspRepToGL P' 𝒜 = diagEmb (E12 (-t)) * (diagEmb γ_g⁻¹ * componentRep P 𝒜.cl) * u := by
  obtain ⟨𝒜₁, -, ha₁, hc₁, hdet₁, hβ₁, hδ₁, -⟩ := exists_cuspRep_det_one P' 1 𝔫 1 𝒜
  have hg1 : (⟨(1 : (Ideal (𝓞 F))⁰).1 ⊔ cuspC P' 𝒜, mem_nonZeroDivisors_of_ne_zero fun h ↦ by
      simp [Ideal.one_eq_top] at h⟩ :
      (Ideal (𝓞 F))⁰) = 1 := Subtype.ext (by simp)
  have hβ₁' : ((𝒜₁.mat : Matrix (Fin 2) (Fin 2) F) 0 1) ∈
      (periodIdeal P' 𝒜.cl * (cuspB P' 𝒜)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by simpa [hg1] using hβ₁
  have hδ₁' : ((𝒜₁.mat : Matrix (Fin 2) (Fin 2) F) 1 1) ∈
      ((cuspB P' 𝒜)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by simpa [hg1] using hδ₁
  let a := 𝒜.a; let c := 𝒜.c
  let β := (𝒜.mat : Matrix (Fin 2) (Fin 2) F) 0 1; let δ := (𝒜.mat : Matrix (Fin 2) (Fin 2) F) 1 1
  let β₁ := (𝒜₁.mat : Matrix (Fin 2) (Fin 2) F) 0 1; let δ₁ := (𝒜₁.mat : Matrix (Fin 2) (Fin 2) F) 1 1
  let t : F := β * δ₁ - δ * β₁
  have hdet_eq : a * δ - β * c = 1 := by
    dsimp only [a, c, β, δ, CuspRep.a, CuspRep.c]
    rw [← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply, hdet, Units.val_one]
  have hdet1_eq : a * δ₁ - β₁ * c = 1 := by
    have h1 : 𝒜₁.a * δ₁ - β₁ * 𝒜₁.c = 1 := by
      dsimp only [β₁, δ₁, CuspRep.a, CuspRep.c]
      rw [← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply, hdet₁, Units.val_one]
    rwa [ha₁, hc₁] at h1
  have hE12_mul : 𝒜₁.mat * E12 t = 𝒜.mat := Units.ext <| Matrix.ext fun i j ↦ by
    have ha1' : (𝒜₁.mat : Matrix (Fin 2) (Fin 2) F) 0 0 = a := ha₁
    have hc1' : (𝒜₁.mat : Matrix (Fin 2) (Fin 2) F) 1 0 = c := hc₁
    change ((𝒜₁.mat : Matrix (Fin 2) (Fin 2) F) * (E12 t : Matrix (Fin 2) (Fin 2) F)) i j =
      (𝒜.mat : Matrix (Fin 2) (Fin 2) F) i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, E12_coe, ha1', hc1']
    · rfl
    · change a * t + β₁ = β; dsimp only [t]; linear_combination β * hdet1_eq - β₁ * hdet_eq
    · rfl
    · change c * t + δ₁ = δ; dsimp only [t]; linear_combination δ * hdet1_eq - δ₁ * hdet_eq
  obtain ⟨wB, hwB⟩ := toFractionalIdeal_surjective (cuspB P' 𝒜)
  let x₁ : 𝔸ᶠ[𝓞 F, F]ˣ := (P'.ϖ 𝒜.cl)⁻¹ * wB
  let x₂ : 𝔸ᶠ[𝓞 F, F]ˣ := wB⁻¹
  let M₁ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (componentRep P' 𝒜.cl)⁻¹ * diagEmb 𝒜₁.mat * diagGL x₁⁻¹ x₂⁻¹
  have hM₁_entries :
      (M₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
        ((wB⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] a ∧
      (M₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 =
        (((P'.ϖ 𝒜.cl * wB⁻¹)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] β₁ ∧
      (M₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 =
        ((((P'.ϖ 𝒜.cl)⁻¹ * wB)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] c ∧
      (M₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 =
        (((wB⁻¹)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] δ₁ := by
    have hci := componentRep_inv_eq P' 𝒜.cl
    have hL := diagGL_mul_entry (P'.ϖ 𝒜.cl)⁻¹ 1 (diagEmb 𝒜₁.mat : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])
    have hR := mul_diagGL_entry ((diagGL (P'.ϖ 𝒜.cl)⁻¹ 1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
      (diagEmb 𝒜₁.mat : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) x₁⁻¹ x₂⁻¹
    have hM : (M₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
        ((diagGL (P'.ϖ 𝒜.cl)⁻¹ 1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
          (diagEmb 𝒜₁.mat : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) *
          (diagGL x₁⁻¹ x₂⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
      dsimp only [M₁]; rw [Units.val_mul, Units.val_mul, hci]
    rw [hM, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2, hL.1, hL.2.1, hL.2.2.1, hL.2.2.2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_right_comm, ← Units.val_mul]
      have h00 : (diagEmb 𝒜₁.mat : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 = algebraMap F 𝔸ᶠ[𝓞 F, F] a := by
        change algebraMap F 𝔸ᶠ[𝓞 F, F] 𝒜₁.a = _; rw [ha₁]
      rw [h00]; congr 2; dsimp only [x₁]; rw [mul_inv_rev, inv_inv, mul_comm wB⁻¹, ← mul_assoc, inv_mul_cancel, one_mul]
    · rw [mul_right_comm, ← Units.val_mul]
      have h01 : (diagEmb 𝒜₁.mat : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 = algebraMap F 𝔸ᶠ[𝓞 F, F] β₁ := rfl
      rw [h01]; congr 2; dsimp only [x₂]; rw [mul_inv_rev, inv_inv, mul_comm]
    · rw [Units.val_one, one_mul, mul_comm]
      have h10 : (diagEmb 𝒜₁.mat : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 = algebraMap F 𝔸ᶠ[𝓞 F, F] c := by
        change algebraMap F 𝔸ᶠ[𝓞 F, F] 𝒜₁.c = _; rw [hc₁]
      rw [h10]
    · rw [Units.val_one, one_mul, mul_comm]; rfl
  have ha_mem : a ∈ (cuspB P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) :=
    (le_sup_left : FractionalIdeal.spanSingleton (𝓞 F)⁰ a ≤ (cuspB P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F))
      (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ a)
  have hc_mem : c ∈ ((periodIdeal P' 𝒜.cl)⁻¹ * cuspB P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hm := mul_le_mul_of_nonneg_left (le_sup_right :
      FractionalIdeal.spanSingleton (𝓞 F)⁰ c * (periodIdeal P' 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) ≤
        (cuspB P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F)) (zero_le : (0 : FractionalIdeal (𝓞 F)⁰ F) ≤ ↑(periodIdeal P' 𝒜.cl)⁻¹)
    have hinv : (periodIdeal P' 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) * ↑(periodIdeal P' 𝒜.cl)⁻¹ = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h1 : (↑(periodIdeal P' 𝒜.cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ c * (periodIdeal P' 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ c := by
      rw [mul_left_comm, mul_comm (↑(periodIdeal P' 𝒜.cl)⁻¹) (periodIdeal P' 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F),
        hinv, mul_one]
    exact (h1 ▸ hm) (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ c)
  have hM₁_int (i j : Fin 2) : (M₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
    match i, j with
    | 0, 0 => rw [hM₁_entries.1]; exact (mem_finiteAdelicIdeal_iff wB hwB).mp ((algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr ha_mem)
    | 0, 1 => rw [hM₁_entries.2.1]; exact (mem_finiteAdelicIdeal_iff (P'.ϖ 𝒜.cl * wB⁻¹) (by rw [map_mul, map_inv, P'.toFractionalIdeal_ϖ, hwB])).mp ((algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr hβ₁')
    | 1, 0 => rw [hM₁_entries.2.2.1]; exact (mem_finiteAdelicIdeal_iff ((P'.ϖ 𝒜.cl)⁻¹ * wB) (by rw [map_mul, map_inv, P'.toFractionalIdeal_ϖ, hwB])).mp ((algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr hc_mem)
    | 1, 1 => rw [hM₁_entries.2.2.2]; exact (mem_finiteAdelicIdeal_iff wB⁻¹ (by rw [map_inv, hwB])).mp ((algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr hδ₁')
  have hM₁_det : M₁.det = 1 := by
    have hde_det : (diagEmb 𝒜₁.mat).det = 1 := Units.ext <| by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      change algebraMap F 𝔸ᶠ[𝓞 F, F] ((𝒜₁.mat : Matrix (Fin 2) (Fin 2) F) 0 0) *
          algebraMap F 𝔸ᶠ[𝓞 F, F] ((𝒜₁.mat : Matrix (Fin 2) (Fin 2) F) 1 1) -
        algebraMap F 𝔸ᶠ[𝓞 F, F] ((𝒜₁.mat : Matrix (Fin 2) (Fin 2) F) 0 1) *
          algebraMap F 𝔸ᶠ[𝓞 F, F] ((𝒜₁.mat : Matrix (Fin 2) (Fin 2) F) 1 0) = 1
      rw [← map_mul, ← map_mul, ← map_sub, ← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply,
        hdet₁, Units.val_one, map_one]
    dsimp only [M₁]; rw [map_mul, map_mul, map_inv, hde_det, mul_one]
    simp only [componentRep, diagGL, TauCeti.det_diagGL, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, x₁, x₂, mul_inv_rev, inv_inv, mul_one]
    rw [mul_comm wB⁻¹ (P'.ϖ 𝒜.cl), mul_assoc (P'.ϖ 𝒜.cl), inv_mul_cancel, mul_one, inv_mul_cancel]
  have hM₁_10c : (⟨_, hM₁_int 1 0⟩ : integralAdeles (𝓞 F) F) ∈ completedIdeal F (pPartIdeal p 𝔫).1 := by
    rw [mem_completedIdeal_iff_forall_val]; intro v
    have hinvg : (cuspRepToGL P' 𝒜)⁻¹ = diagGL (P'.ϖ 𝒜.cl)⁻¹ 1 * diagEmb 𝒜.mat := by
      dsimp only [cuspRepToGL]; rw [mul_inv_rev, ← map_inv, inv_inv, componentRep_inv_eq]
    have hL := diagGL_mul_entry (P'.ϖ 𝒜.cl)⁻¹ 1 (diagEmb 𝒜.mat : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])
    have hi0 : invCol (cuspRepToGL P' 𝒜) 0 v =
        (((P'.ϖ 𝒜.cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v * algebraMap F (v.adicCompletion F) a := by
      dsimp only [invCol]; rw [hinvg, Units.val_mul, hL.1]; rfl
    have hi1 : invCol (cuspRepToGL P' 𝒜) 1 v = algebraMap F (v.adicCompletion F) c := by
      dsimp only [invCol]; rw [hinvg, Units.val_mul, hL.2.2.1, Units.val_one, one_mul]; rfl
    have hw_pos : 0 < Valued.v ((wB : 𝔸ᶠ[𝓞 F, F]) v) := pos_iff_ne_zero.mpr (valued_coe_units_apply_ne_zero wB v)
    have hϖ_pos : 0 < Valued.v ((P'.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]) v) :=
      pos_iff_ne_zero.mpr (valued_coe_units_apply_ne_zero (P'.ϖ 𝒜.cl) v)
    have hinv1 : (((P'.ϖ 𝒜.cl)⁻¹ * wB)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) = wB⁻¹ * P'.ϖ 𝒜.cl := by group
    have hval0 : Valued.v (((P'.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]) v) * invCol (cuspRepToGL P' 𝒜) 0 v) ≤
        Valued.v ((wB : 𝔸ᶠ[𝓞 F, F]) v) := by
      rw [hi0, ← mul_assoc, ← FiniteAdeleRing.mul_apply, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, FiniteAdeleRing.one_apply, one_mul]
      have h00 := (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp
        (mem_integralAdeles.mp (hM₁_int 0 0) v)
      rw [hM₁_entries.1, FiniteAdeleRing.mul_apply, map_mul, valued_coe_units_inv_apply] at h00
      have hm := mul_le_mul_of_nonneg_left h00 (le_of_lt hw_pos)
      rwa [← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul, mul_one] at hm
    have hval1 : Valued.v (((P'.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]) v) * invCol (cuspRepToGL P' 𝒜) 1 v) ≤
        Valued.v ((wB : 𝔸ᶠ[𝓞 F, F]) v) := by
      rw [hi1]
      have h10 := (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp
        (mem_integralAdeles.mp (hM₁_int 1 0) v)
      rw [hM₁_entries.2.2.1, hinv1, Units.val_mul, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply,
        map_mul, map_mul, valued_coe_units_inv_apply, mul_assoc, ← map_mul] at h10
      have hm := mul_le_mul_of_nonneg_left h10 (le_of_lt hw_pos)
      rwa [← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul, mul_one] at hm
    have hval_c : Valued.v (((M₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v) =
        (Valued.v ((wB : 𝔸ᶠ[𝓞 F, F]) v))⁻¹ *
          Valued.v ((P'.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]) v) * Valued.v (invCol (cuspRepToGL P' 𝒜) 1 v) := by
      rw [hM₁_entries.2.2.1, hi1, hinv1, Units.val_mul, FiniteAdeleRing.mul_apply,
        FiniteAdeleRing.mul_apply, map_mul, map_mul, valued_coe_units_inv_apply]; rfl
    have hcnt : FractionalIdeal.count F v ((pPartIdeal p 𝔫).1 : FractionalIdeal (𝓞 F)⁰ F) =
        ((narrowRayModulus (pPartIdeal p 𝔫)).exponent v : ℤ) := by
      rw [FractionalIdeal.count_coeIdeal (K := F) v (nonZeroDivisors.ne_zero (pPartIdeal p 𝔫).2),
        Modulus.exponent_def, narrowRayModulus_finitePart]
    have hexp_le : (narrowRayModulus (pPartIdeal p 𝔫)).exponent v ≤ (narrowRayModulus 𝔫).exponent v := by
      rw [Modulus.exponent_def, Modulus.exponent_def, narrowRayModulus_finitePart, narrowRayModulus_finitePart,
        congrArg Subtype.val (ideal_eq_primeToP_mul_pPart p 𝔫).1, Submonoid.coe_mul, ← Associates.mk_mul_mk,
        Associates.count_mul (Associates.mk_ne_zero.mpr (nonZeroDivisors.ne_zero (primeToPPartIdeal p 𝔫).2))
          (Associates.mk_ne_zero.mpr (nonZeroDivisors.ne_zero (pPartIdeal p 𝔫).2)) v.associates_irreducible]
      exact Nat.le_add_left _ _
    have hmax_mul (r x y : WithZero (Multiplicative ℤ)) : r * max x y = max (r * x) (r * y) := by
      rcases le_total x y with h | h
      · simp [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h zero_le)]
      · simp [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h zero_le)]
    change Valued.v (((M₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v) ≤ _
    rw [hval_c, hcnt, ← min_eq_left hexp_le]
    calc (Valued.v ((wB : 𝔸ᶠ[𝓞 F, F]) v))⁻¹ * Valued.v ((P'.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]) v) * Valued.v (invCol (cuspRepToGL P' 𝒜) 1 v)
        ≤ (Valued.v ((wB : 𝔸ᶠ[𝓞 F, F]) v))⁻¹ * Valued.v ((P'.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]) v) *
            (WithZero.exp (-((min ((narrowRayModulus (pPartIdeal p 𝔫)).exponent v) ((narrowRayModulus 𝔫).exponent v) : ℕ) : ℤ)) *
              max (Valued.v (invCol (cuspRepToGL P' 𝒜) 0 v)) (Valued.v (invCol (cuspRepToGL P' 𝒜) 1 v))) :=
          mul_le_mul_of_nonneg_left (hpu v) zero_le
      _ = WithZero.exp (-((min ((narrowRayModulus (pPartIdeal p 𝔫)).exponent v) ((narrowRayModulus 𝔫).exponent v) : ℕ) : ℤ)) *
            ((Valued.v ((wB : 𝔸ᶠ[𝓞 F, F]) v))⁻¹ *
              max (Valued.v ((P'.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]) v * invCol (cuspRepToGL P' 𝒜) 0 v))
                (Valued.v ((P'.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]) v * invCol (cuspRepToGL P' 𝒜) 1 v))) := by
          simp only [map_mul, ← hmax_mul]; rw [mul_left_comm _ (WithZero.exp _), mul_assoc (Valued.v ((wB : 𝔸ᶠ[𝓞 F, F]) v))⁻¹]
      _ ≤ WithZero.exp (-((min ((narrowRayModulus (pPartIdeal p 𝔫)).exponent v) ((narrowRayModulus 𝔫).exponent v) : ℕ) : ℤ)) *
            ((Valued.v ((wB : 𝔸ᶠ[𝓞 F, F]) v))⁻¹ * Valued.v ((wB : 𝔸ᶠ[𝓞 F, F]) v)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (max_le hval0 hval1) zero_le) zero_le
      _ = _ := by rw [inv_mul_cancel₀ hw_pos.ne', mul_one]
  obtain ⟨x, u_ϖ, hx_pos, hu_ϖ, hcomp_eq⟩ := exists_componentRep_change_polarization P P' 𝒜.cl
  let γ_g : GL (Fin 2) F := diagGLF x 1 * 𝒜₁.mat
  let u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := diagGL u_ϖ 1
  have hu_K1 : u ∈ K1 𝔫 := diagGL_mem_K1_of_mem_integralUnits 𝔫 hu_ϖ
  have hdiag_inv : diagGLF x 1 * diagGLF x⁻¹ 1 = 1 := Units.ext <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [diagGLF, Matrix.mul_apply, Fin.sum_univ_two]
  have hγ_fac : diagEmb γ_g = componentRep P 𝒜.cl * (u * M₁) * diagGL x₁ x₂ := by
    have hdx : diagGL x₁⁻¹ x₂⁻¹ * diagGL x₁ x₂ = 1 := by
      simp only [diagGL, ← map_mul]; convert map_one (TauCeti.diagGL (k := 𝔸ᶠ[𝓞 F, F]) (ι := Fin 2))
      ext i; fin_cases i <;> simp
    have hM1_fac : diagEmb 𝒜₁.mat = componentRep P' 𝒜.cl * M₁ * diagGL x₁ x₂ := by
      calc diagEmb 𝒜₁.mat = (componentRep P' 𝒜.cl * (componentRep P' 𝒜.cl)⁻¹) * diagEmb 𝒜₁.mat *
            (diagGL x₁⁻¹ x₂⁻¹ * diagGL x₁ x₂) := by rw [mul_inv_cancel, hdx, one_mul, mul_one]
        _ = componentRep P' 𝒜.cl * M₁ * diagGL x₁ x₂ := by dsimp only [M₁]; group
    calc diagEmb γ_g = diagEmb (diagGLF x 1) * (componentRep P' 𝒜.cl * M₁ * diagGL x₁ x₂) := by
          rw [map_mul, hM1_fac]
      _ = (diagEmb (diagGLF x 1) * diagEmb (diagGLF x⁻¹ 1)) * componentRep P 𝒜.cl * (u * M₁) * diagGL x₁ x₂ := by
          rw [hcomp_eq]; dsimp only [u]; group
      _ = componentRep P 𝒜.cl * (u * M₁) * diagGL x₁ x₂ := by rw [← map_mul, hdiag_inv, map_one, one_mul]
  have huM_int (i j : Fin 2) : ((u * M₁ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈
      integralAdeles (𝓞 F) F := by
    change ((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (M₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) i j ∈ _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact add_mem (mul_mem ((mem_level1_iff.mp hu_K1).1 i 0) (hM₁_int 0 j))
      (mul_mem ((mem_level1_iff.mp hu_K1).1 i 1) (hM₁_int 1 j))
  have huM_10 : ((u * M₁ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 =
      (M₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 := by
    change ((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (M₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) 1 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [u, diagGL]
  have hEinv : (E12 t)⁻¹ = E12 (-t) := inv_eq_of_mul_eq_one_left (Units.ext <| Matrix.ext fun i j ↦ by
    change ((E12 (-t) : Matrix (Fin 2) (Fin 2) F) * (E12 t : Matrix (Fin 2) (Fin 2) F)) i j = _
    fin_cases i <;> fin_cases j <;> simp [E12_coe, Matrix.mul_apply, Fin.sum_univ_two])
  have hγinv : γ_g⁻¹ = 𝒜₁.mat⁻¹ * diagGLF x⁻¹ 1 := by
    dsimp only [γ_g]; rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hdiag_inv]
  refine ⟨γ_g, t, u, ⟨mul_mem (by simpa [mem_GL2Plus_iff, diagGLF] using hx_pos) 𝒜₁.det_pos,
    u * M₁, x₁, x₂, hγ_fac, huM_int,
    by rw [map_mul, hM₁_det, mul_one]; simpa [u, diagGL, TauCeti.det_diagGL, Fin.prod_univ_two] using hu_ϖ,
    huM_int 1 0, by convert hM₁_10c using 1; exact Subtype.ext huM_10⟩, hu_K1, ?_⟩
  calc cuspRepToGL P' 𝒜 = diagEmb (𝒜₁.mat * E12 t)⁻¹ * componentRep P' 𝒜.cl := by
        dsimp only [cuspRepToGL]; rw [hE12_mul]
    _ = diagEmb (E12 (-t)) * diagEmb 𝒜₁.mat⁻¹ * (diagEmb (diagGLF x⁻¹ 1) * componentRep P 𝒜.cl * u) := by
        rw [mul_inv_rev, hEinv, map_mul, hcomp_eq]
    _ = diagEmb (E12 (-t)) * (diagEmb (𝒜₁.mat⁻¹ * diagGLF x⁻¹ 1) * componentRep P 𝒜.cl) * u := by
        rw [map_mul]; group
    _ = _ := by rw [← hγinv]

/-- Multiplying any `IsPUnramCuspMat` at component `c_j` on the left by `γ_k * γ_j⁻¹` preserves
`IsPUnramCuspMat` at component `c_k`. -/
theorem isPUnramCuspMat_orbitElem_mul
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (k j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) {γ_g : GL (Fin 2) F}
    (hγ : IsPUnramCuspMat P p 𝔫 (orbitClass 𝔫 c₀ j.2) γ_g) :
    IsPUnramCuspMat P p 𝔫 (orbitClass 𝔫 c₀ k.2)
      (orbitElem M 𝔫 c₀ k.1 k.2 * (orbitElem M 𝔫 c₀ j.1 j.2)⁻¹ * γ_g) := by
  obtain ⟨hγ_pos, M₂, x₁, x₂, hγ_fac, hM₂_int, hM₂_det, hM₂_10int, hM₂_10c⟩ := hγ
  obtain ⟨uk, sk, huk, hk_dec⟩ := orbitElem_adelic_decomp M 𝔫 c₀ k.1 k.2
  obtain ⟨uj, sj, huj, hj_dec⟩ := orbitElem_adelic_decomp M 𝔫 c₀ j.1 j.2
  have hu : uk * uj⁻¹ ∈ K1 𝔫 := mul_mem huk (inv_mem huj)
  obtain ⟨hu_int, hu_inv, hu_10c, -⟩ := mem_level1_iff.mp hu
  have hu_det : (uk * uj⁻¹).det ∈ integralUnits (𝓞 F) F := by
    rw [mem_integralUnits_iff_val_mem_and_inv_mem]; refine ⟨?_, ?_⟩
    · rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      exact sub_mem (mul_mem (hu_int 0 0) (hu_int 1 1)) (mul_mem (hu_int 0 1) (hu_int 1 0))
    · rw [← map_inv, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      exact sub_mem (mul_mem (hu_inv 0 0) (hu_inv 1 1)) (mul_mem (hu_inv 0 1) (hu_inv 1 0))
  have hfac : diagEmb (orbitElem M 𝔫 c₀ k.1 k.2 * (orbitElem M 𝔫 c₀ j.1 j.2)⁻¹ * γ_g) =
      componentRep P (orbitClass 𝔫 c₀ k.2) * ((uk * uj⁻¹) * M₂) *
        diagGL (sk⁻¹ * sj * x₁) (sk⁻¹ * sj * x₂) := by
    have hj_inv' : (componentRep P c₀)⁻¹ * diagEmb (orbitElem M 𝔫 c₀ j.1 j.2)⁻¹ =
        scalarGL sj * uj⁻¹ * (componentRep P (orbitClass 𝔫 c₀ j.2))⁻¹ := by
      simpa [mul_inv_rev, map_inv, inv_inv, mul_assoc] using congrArg Inv.inv hj_dec
    have hsc (z : 𝔸ᶠ[𝓞 F, F]ˣ) : scalarGL z = diagGL z z := Units.ext <| Matrix.ext fun r s ↦ by
      fin_cases r <;> fin_cases s <;> simp [scalarGL, diagGL]
    have hdm : scalarGL (sk⁻¹ * sj) * diagGL x₁ x₂ = diagGL (sk⁻¹ * sj * x₁) (sk⁻¹ * sj * x₂) := by
      rw [hsc]; simp only [diagGL, ← map_mul]; congr 1; ext i; fin_cases i <;> simp
    have h1 : diagEmb (orbitElem M 𝔫 c₀ k.1 k.2 * (orbitElem M 𝔫 c₀ j.1 j.2)⁻¹) =
        componentRep P (orbitClass 𝔫 c₀ k.2) * (uk * uj⁻¹) *
          (scalarGL (sk⁻¹ * sj) * (componentRep P (orbitClass 𝔫 c₀ j.2))⁻¹) := by
      have hc1 : scalarGL sk⁻¹ * (scalarGL sj * uj⁻¹) = uj⁻¹ * scalarGL (sk⁻¹ * sj) := by
        rw [← mul_assoc, ← map_mul scalarGL, scalarGL_comm]
      calc diagEmb (orbitElem M 𝔫 c₀ k.1 k.2 * (orbitElem M 𝔫 c₀ j.1 j.2)⁻¹)
          = (diagEmb (orbitElem M 𝔫 c₀ k.1 k.2) * componentRep P c₀) *
              ((componentRep P c₀)⁻¹ * diagEmb (orbitElem M 𝔫 c₀ j.1 j.2)⁻¹) := by rw [map_mul]; group
        _ = (componentRep P (orbitClass 𝔫 c₀ k.2) * uk * scalarGL sk⁻¹) *
              (scalarGL sj * uj⁻¹ * (componentRep P (orbitClass 𝔫 c₀ j.2))⁻¹) := by
            rw [hk_dec, hj_inv', ← map_inv scalarGL]
        _ = componentRep P (orbitClass 𝔫 c₀ k.2) * uk * (scalarGL sk⁻¹ * (scalarGL sj * uj⁻¹)) *
              (componentRep P (orbitClass 𝔫 c₀ j.2))⁻¹ := by group
        _ = _ := by rw [hc1]; group
    calc diagEmb (orbitElem M 𝔫 c₀ k.1 k.2 * (orbitElem M 𝔫 c₀ j.1 j.2)⁻¹ * γ_g)
        = componentRep P (orbitClass 𝔫 c₀ k.2) * (uk * uj⁻¹) * (scalarGL (sk⁻¹ * sj) * (componentRep P (orbitClass 𝔫 c₀ j.2))⁻¹) *
            (componentRep P (orbitClass 𝔫 c₀ j.2) * M₂ * diagGL x₁ x₂) := by rw [map_mul, h1, hγ_fac]
      _ = componentRep P (orbitClass 𝔫 c₀ k.2) * ((uk * uj⁻¹) * (scalarGL (sk⁻¹ * sj) * M₂)) * diagGL x₁ x₂ := by group
      _ = componentRep P (orbitClass 𝔫 c₀ k.2) * ((uk * uj⁻¹) * M₂) * (scalarGL (sk⁻¹ * sj) * diagGL x₁ x₂) := by
          rw [← scalarGL_comm (sk⁻¹ * sj) M₂]; group
      _ = _ := by rw [hdm]
  have hprod_int (i j : Fin 2) :
      (((uk * uj⁻¹) * M₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
    change (((uk * uj⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
      (M₂ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) i j ∈ _
    rw [Matrix.mul_apply, Fin.sum_univ_two]; exact add_mem (mul_mem (hu_int i 0) (hM₂_int 0 j)) (mul_mem (hu_int i 1) (hM₂_int 1 j))
  have h𝔫_le_P : 𝔫.1 ≤ (pPartIdeal p 𝔫).1 := by
    rw [congrArg Subtype.val (ideal_eq_primeToP_mul_pPart p 𝔫).1]; exact Ideal.mul_le_right
  have h10c : (⟨_, hprod_int 1 0⟩ : integralAdeles (𝓞 F) F) ∈ completedIdeal F (pPartIdeal p 𝔫).1 := by
    have heq : (⟨_, hprod_int 1 0⟩ : integralAdeles (𝓞 F) F) =
        ⟨_, hu_int 1 0⟩ * ⟨_, hM₂_int 0 0⟩ + ⟨_, hu_int 1 1⟩ * ⟨_, hM₂_10int⟩ := Subtype.ext (by
      change (((uk * uj⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
        (M₂ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) 1 0 = _; rw [Matrix.mul_apply, Fin.sum_univ_two]; rfl)
    rw [heq]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (completedIdeal_mono F h𝔫_le_P hu_10c)) (Ideal.mul_mem_left _ _ hM₂_10c)
  exact ⟨mul_mem (mul_mem (orbitElem_mem_GL2Plus M 𝔫 c₀ k.1 k.2) (inv_mem (orbitElem_mem_GL2Plus M 𝔫 c₀ j.1 j.2))) hγ_pos,
    (uk * uj⁻¹) * M₂, _, _, hfac, hprod_int, by rw [map_mul]; exact mul_mem hu_det hM₂_det, hprod_int 1 0, h10c⟩

end GeneralCuspMat

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
