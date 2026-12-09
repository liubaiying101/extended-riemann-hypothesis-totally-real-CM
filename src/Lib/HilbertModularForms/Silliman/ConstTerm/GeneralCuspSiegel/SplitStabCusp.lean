module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.RMStabHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpParams
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# `IsPUnramCuspMat` Recovery and Conjugated-`GammaPrincipal P 1` Bounds (`SplitStabCusp`)

1. `isPUnramCuspMat_factor_of_cp` and `isPUnramCuspMat_of_cp`: recover `IsPUnramCuspMat` for
   `orbitElem k * g_q` and `g_q` directly from `OrbitCuspParams`.
2. `upper_tri_mem_conj_gammaPrincipal_one`: upper-triangular elements of `g⁻¹ (GammaPrincipal P 1 c) g`
   have diagonal entries in `(𝓞 F)ˣ` and `(0, 1)`-entry in a fixed fractional ideal `I_b`.
3. `exists_row_ideal_of_conj_gammaPrincipal_one`: uniform fractional ideal `I_row` containing all
   entries of every element of `g⁻¹ (GammaPrincipal P 1 c) g`.
-/

@[expose] public section

noncomputable section

open FractionalIdeal IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section CuspBounds

variable {F : Type} [Field F] [NumberField F]

/-- Left multiplication by `E12 m` preserves `IsPUnramCuspMat` for any `m ∈ periodIdeal P c`. -/
lemma isPUnramCuspMat_e12_F_mul [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F}
    {γ : GL (Fin 2) F} (h : IsPUnramCuspMat P p 𝔫 c γ) {m : F}
    (hm : m ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)) :
    IsPUnramCuspMat P p 𝔫 c (E12 m * γ) := by
  obtain ⟨hγ, M, x₁, x₂, hfac, hMint, hMdet, h10int, h10c⟩ := h
  let u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (componentRep P c)⁻¹ * diagEmb (E12 m) * componentRep P c
  have hu_mat : (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      !![1, (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] m; 0, 1] := by
    have hci := componentRep_inv_eq P c
    apply Matrix.ext; intro i j
    dsimp only [u]; rw [Units.val_mul, Units.val_mul, hci]
    have hde (r s : Fin 2) : (↑(diagEmb (E12 m)) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) r s =
        algebraMap F 𝔸ᶠ[𝓞 F, F] ((E12 m : Matrix (Fin 2) (Fin 2) F) r s) := rfl
    fin_cases i <;> fin_cases j <;>
      simp [componentRep, diagGL, Matrix.mul_apply, Fin.sum_univ_two, hde, E12_coe]
  have hm_int : (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] m ∈
      integralAdeles (𝓞 F) F :=
    (mem_finiteAdelicIdeal_iff (P.ϖ c) (P.toFractionalIdeal_ϖ c)).mp
      ((algebraMap_mem_finiteAdelicIdeal_iff (periodIdeal P c) m).mpr hm)
  have hu_int (i j : Fin 2) : (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
    rw [hu_mat]; fin_cases i <;> fin_cases j
    · exact one_mem _
    · exact hm_int
    · exact ZeroMemClass.zero_mem _
    · exact one_mem _
  have hu_det : u.det = 1 := Units.ext <| by rw [Matrix.GeneralLinearGroup.val_det_apply, hu_mat]; simp
  refine ⟨mul_mem (E12_mem_GL2Plus m) hγ, u * M, x₁, x₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_mul, hfac]; dsimp only [u]; group
  · intro i j
    change ((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) i j ∈ _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact add_mem (mul_mem (hu_int i 0) (hMint 0 j)) (mul_mem (hu_int i 1) (hMint 1 j))
  · rw [map_mul, hu_det, one_mul]; exact hMdet
  · change ((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) 1 0 ∈ _
    rw [Matrix.mul_apply, Fin.sum_univ_two, hu_mat]; simpa using h10int
  · have h10eq : ((u * M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 =
        (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 := by
      change ((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) 1 0 = _
      rw [Matrix.mul_apply, Fin.sum_univ_two, hu_mat]; simp
    convert h10c using 1; exact Subtype.ext h10eq

omit [NumberField F] in
lemma E12_neg_mul_E12 (m : F) : E12 (-m) * E12 m = 1 := by
  apply Units.ext; ext i j
  change ((E12 (-m) : Matrix (Fin 2) (Fin 2) F) * (E12 m : Matrix (Fin 2) (Fin 2) F)) i j =
    (1 : Matrix (Fin 2) (Fin 2) F) i j
  rw [E12_coe, E12_coe]; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma isPUnramCuspMat_factor_of_cp [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F}
    {g_q : GL (Fin 2) F} (cp : OrbitCuspParams M 𝔫 c₀ g_q) (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    IsPUnramCuspMat P p 𝔫 (orbitClass 𝔫 c₀ k.2) (orbitElem M 𝔫 c₀ k.1 k.2 * g_q) := by
  obtain ⟨y, hy, hy_eq⟩ := mem_singleton_mul.mp (cp.hm_shift k)
  have hm : cp.m_shift k ∈ (periodIdeal P (orbitClass 𝔫 c₀ k.2) : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hy_eq, ← map_natCast (algebraMap (𝓞 F) F), ← Algebra.smul_def]
    exact ((periodIdeal P _ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ hy
  have h := isPUnramCuspMat_e12_F_mul (cp.hγ'_pu k)
    ((periodIdeal P (orbitClass 𝔫 c₀ k.2) : FractionalIdeal (𝓞 F)⁰ F).1.neg_mem hm)
  rwa [← mul_assoc, E12_neg_mul_E12, one_mul] at h

lemma isPUnramCuspMat_of_cp [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F}
    {g_q : GL (Fin 2) F} (hg_pos : g_q ∈ GL2Plus F) (cp : OrbitCuspParams M 𝔫 c₀ g_q) :
    IsPUnramCuspMat P p 𝔫 c₀ g_q := by
  obtain ⟨-, A, x₁, x₂, hfac, hAint, hAdet, hA10i, hA10c⟩ :=
    isPUnramCuspMat_factor_of_cp cp (1, 1)
  obtain ⟨u₁, s₁, hu₁, hdec⟩ := orbitElem_adelic_decomp M 𝔫 c₀ 1 1
  set e₁ := orbitElem M 𝔫 c₀ 1 1; set c₁ := orbitClass 𝔫 c₀ 1
  have hu₁i : u₁⁻¹ ∈ K1 𝔫 := Subgroup.inv_mem _ hu₁
  obtain ⟨huint, huinv, hu10, -⟩ := mem_level1_iff.mp hu₁i
  have hu_det : (u₁⁻¹).det ∈ integralUnits (𝓞 F) F := by
    rw [mem_integralUnits_iff_val_mem_and_inv_mem]; refine ⟨?_, ?_⟩
    · rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      exact sub_mem (mul_mem (huint 0 0) (huint 1 1)) (mul_mem (huint 0 1) (huint 1 0))
    · rw [← map_inv, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      exact sub_mem (mul_mem (huinv 0 0) (huinv 1 1)) (mul_mem (huinv 0 1) (huinv 1 0))
  have hdec_inv : (diagEmb e₁)⁻¹ * componentRep P c₁ = componentRep P c₀ * scalarGL s₁ * u₁⁻¹ := by
    have := congrArg (fun z ↦ (diagEmb e₁)⁻¹ * z * scalarGL s₁ * u₁⁻¹) hdec
    group at this ⊢; exact this.symm
  have hsc : scalarGL s₁ * diagGL x₁ x₂ = diagGL (s₁ * x₁) (s₁ * x₂) := by
    have hs : scalarGL s₁ = diagGL s₁ s₁ := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [scalarGL, diagGL]
    rw [hs]; simp only [diagGL, ← map_mul]; congr 1; ext i; fin_cases i <;> simp
  have hfac' : diagEmb g_q = componentRep P c₀ * (u₁⁻¹ * A) * diagGL (s₁ * x₁) (s₁ * x₂) := by
    calc diagEmb g_q = (diagEmb e₁)⁻¹ * diagEmb (e₁ * g_q) := by rw [map_mul]; group
      _ = ((diagEmb e₁)⁻¹ * componentRep P c₁) * A * diagGL x₁ x₂ := by rw [hfac]; group
      _ = componentRep P c₀ * (scalarGL s₁ * (u₁⁻¹ * A)) * diagGL x₁ x₂ := by rw [hdec_inv]; group
      _ = componentRep P c₀ * (u₁⁻¹ * A) * (scalarGL s₁ * diagGL x₁ x₂) := by
          rw [← scalarGL_comm s₁ (u₁⁻¹ * A)]; group
      _ = _ := by rw [hsc]
  have hprod_int (i j : Fin 2) :
      ((u₁⁻¹ * A : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈
        integralAdeles (𝓞 F) F := by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact add_mem (mul_mem (huint i 0) (hAint 0 j)) (mul_mem (huint i 1) (hAint 1 j))
  have h𝔫_le_P : 𝔫.1 ≤ (pPartIdeal p 𝔫).1 := by
    rw [congrArg Subtype.val (ideal_eq_primeToP_mul_pPart p 𝔫).1]; exact Ideal.mul_le_right
  refine ⟨hg_pos, u₁⁻¹ * A, s₁ * x₁, s₁ * x₂, hfac', hprod_int,
    by rw [map_mul]; exact mul_mem hu_det hAdet, hprod_int 1 0, ?_⟩
  have heq : (⟨_, hprod_int 1 0⟩ : integralAdeles (𝓞 F) F) =
      ⟨_, huint 1 0⟩ * ⟨_, hAint 0 0⟩ + ⟨_, huint 1 1⟩ * ⟨_, hA10i⟩ := Subtype.ext <| by
    change ((u₁⁻¹ * A : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 = _
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]; rfl
  rw [heq]
  exact add_mem (Ideal.mul_mem_right _ _ (completedIdeal_mono F h𝔫_le_P hu10))
    (Ideal.mul_mem_left _ _ hA10c)

/-- If `M ∈ GL₂(𝔸ᶠ)` has integral entries and determinant in `integralUnits`, then `M⁻¹` also has
integral entries. -/
lemma inv_entries_mem_integralAdeles {M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hMint : ∀ i j, (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F)
    (hMdet : M.det ∈ integralUnits (𝓞 F) F) (i j : Fin 2) :
    ((M⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈
      integralAdeles (𝓞 F) F := by
  have hd : ((M.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F :=
    (mem_integralUnits_iff_val_mem_and_inv_mem.mp hMdet).2
  have hinv : ((M⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      ((M.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).adjugate := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, ← Matrix.GeneralLinearGroup.val_det_apply,
      Ring.inverse_unit]
  rw [hinv, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  · exact mul_mem hd (hMint 1 1)
  · exact mul_mem hd (neg_mem (hMint 0 1))
  · exact mul_mem hd (neg_mem (hMint 1 0))
  · exact mul_mem hd (hMint 0 0)

/-- Entrywise fractional-ideal bounds for `g⁻¹ (GammaPrincipal P 1 c) g` given `IsPUnramCuspMat`. -/
lemma conj_gammaPrincipal_one_entry_bounds {P : PolarizationData F} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {c : NarrowClassGroup F} {g : GL (Fin 2) F} (hpu : IsPUnramCuspMat P p 𝔫 c g) :
    ∃ I_b : (FractionalIdeal (𝓞 F)⁰ F)ˣ,
      ∀ γ ∈ (GammaPrincipal P 1 c).comap (MulAut.conj g).toMonoidHom,
        (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
        (γ : Matrix (Fin 2) (Fin 2) F) 1 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
        (γ : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ (I_b : FractionalIdeal (𝓞 F)⁰ F) ∧
        (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ (I_b : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
  obtain ⟨-, M, x₁, x₂, hfac, hMint, hMdet, -⟩ := hpu
  have hMinv := inv_entries_mem_integralAdeles hMint hMdet
  let I_b := toFractionalIdeal (x₂ * x₁⁻¹)
  refine ⟨I_b, fun γ ⟨_, w, hw, hw_eq⟩ ↦ ?_⟩
  obtain ⟨hwint, -, -⟩ := mem_principalLevel_iff.mp hw
  let D := diagGL x₁ x₂
  have hconj : D * diagEmb γ * D⁻¹ = M⁻¹ * w * M := by
    have h1 : diagEmb g * diagEmb γ * (diagEmb g)⁻¹ = componentRep P c * w * (componentRep P c)⁻¹ := by
      simpa [MulAut.conj_apply, map_mul, map_inv] using hw_eq.symm
    rw [hfac] at h1
    have h2 := congrArg (fun z ↦ M⁻¹ * (componentRep P c)⁻¹ * z * componentRep P c * M) h1
    dsimp only [D]; group at h2 ⊢; exact h2
  have hD_int (i j : Fin 2) :
      ((D * diagEmb γ * D⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈
        integralAdeles (𝓞 F) F := by
    rw [hconj]
    change (((M⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
      (w : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
      (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) i j ∈ _
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact add_mem (mul_mem (add_mem (mul_mem (hMinv i 0) (hwint 0 0))
        (mul_mem (hMinv i 1) (hwint 1 0))) (hMint 0 j))
      (mul_mem (add_mem (mul_mem (hMinv i 0) (hwint 0 1))
        (mul_mem (hMinv i 1) (hwint 1 1))) (hMint 1 j))
  have h00 : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h := hD_int 0 0; dsimp only [D, diagGL] at h; rw [TauCeti.diagGL_mul_mul_inv_apply_self] at h
    exact (algebraMap_mem_finiteAdelicIdeal_iff 1 _).mp (by simpa [diagEmb] using h)
  have h11 : (γ : Matrix (Fin 2) (Fin 2) F) 1 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h := hD_int 1 1; dsimp only [D, diagGL] at h; rw [TauCeti.diagGL_mul_mul_inv_apply_self] at h
    exact (algebraMap_mem_finiteAdelicIdeal_iff 1 _).mp (by simpa [diagEmb] using h)
  have h01 : (γ : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ (I_b : FractionalIdeal (𝓞 F)⁰ F) := by
    have h := hD_int 0 1; dsimp only [D, diagGL] at h; rw [TauCeti.diagGL_mul_mul_inv_apply] at h
    rw [← algebraMap_mem_finiteAdelicIdeal_iff I_b, mem_finiteAdelicIdeal_iff (x₂ * x₁⁻¹) rfl]
    simpa [diagEmb, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm] using h
  have h10 : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ (I_b : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    have h := hD_int 1 0; dsimp only [D, diagGL] at h; rw [TauCeti.diagGL_mul_mul_inv_apply] at h
    have hinv_I : toFractionalIdeal (x₂ * x₁⁻¹)⁻¹ = I_b⁻¹ := map_inv _ _
    rw [← Units.val_inv_eq_inv_val, ← algebraMap_mem_finiteAdelicIdeal_iff I_b⁻¹,
      mem_finiteAdelicIdeal_iff (x₂ * x₁⁻¹)⁻¹ hinv_I]
    simpa [diagEmb, mul_assoc, mul_left_comm, mul_comm] using h
  exact ⟨h00, h11, h01, h10⟩

lemma upper_tri_diag_units {P : PolarizationData F} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {c : NarrowClassGroup F} {g : GL (Fin 2) F} (hpu : IsPUnramCuspMat P p 𝔫 c g)
    {γ : GL (Fin 2) F} (hγ : γ ∈ (GammaPrincipal P 1 c).comap (MulAut.conj g).toMonoidHom)
    (h10 : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) :
    ∃ a_u d_u : (𝓞 F)ˣ,
      (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = algebraMap (𝓞 F) F a_u ∧
      (γ : Matrix (Fin 2) (Fin 2) F) 1 1 = algebraMap (𝓞 F) F d_u := by
  obtain ⟨_, hbnd⟩ := conj_gammaPrincipal_one_entry_bounds hpu
  obtain ⟨ha, hd, -, -⟩ := hbnd γ hγ
  obtain ⟨hai, hdi, -, -⟩ := hbnd γ⁻¹ (Subgroup.inv_mem _ hγ)
  obtain ⟨a₀, ha₀⟩ := (mem_one_iff (𝓞 F)⁰).mp ha
  obtain ⟨d₀, hd₀⟩ := (mem_one_iff (𝓞 F)⁰).mp hd
  obtain ⟨a₁, ha₁⟩ := (mem_one_iff (𝓞 F)⁰).mp hai
  obtain ⟨d₁, hd₁⟩ := (mem_one_iff (𝓞 F)⁰).mp hdi
  have hmul := congrArg Units.val (mul_inv_cancel γ)
  have hmul' : (γ : Matrix (Fin 2) (Fin 2) F) * ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1 := hmul
  have hinv10 : ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]; simp [h10]
  have haa : a₀ * a₁ = 1 := IsFractionRing.injective (𝓞 F) F <| by
    have := congrFun (congrFun hmul' 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hinv10, mul_zero, add_zero, Matrix.one_apply_eq] at this
    rw [map_mul, map_one, ha₀, ha₁]; exact this
  have hdd : d₀ * d₁ = 1 := IsFractionRing.injective (𝓞 F) F <| by
    have := congrFun (congrFun hmul' 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, zero_mul, zero_add, Matrix.one_apply_eq] at this
    rw [map_mul, map_one, hd₀, hd₁]; exact this
  exact ⟨⟨a₀, a₁, haa, by rwa [mul_comm]⟩, ⟨d₀, d₁, hdd, by rwa [mul_comm]⟩, ha₀.symm, hd₀.symm⟩

lemma exists_row_ideal_of_conj_gammaPrincipal_one {P : PolarizationData F} {p : ℕ}
    {𝔫 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F} {g : GL (Fin 2) F}
    (hpu : IsPUnramCuspMat P p 𝔫 c g) :
    ∃ I_row : (FractionalIdeal (𝓞 F)⁰ F)ˣ,
      ∀ γ ∈ (GammaPrincipal P 1 c).comap (MulAut.conj g).toMonoidHom,
        ∀ i j : Fin 2, (γ : Matrix (Fin 2) (Fin 2) F) i j ∈ (I_row : FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨I_b, hbnd⟩ := conj_gammaPrincipal_one_entry_bounds hpu
  let J : FractionalIdeal (𝓞 F)⁰ F :=
    (1 : FractionalIdeal (𝓞 F)⁰ F) ⊔ (I_b : FractionalIdeal (𝓞 F)⁰ F) ⊔
      (I_b : FractionalIdeal (𝓞 F)⁰ F)⁻¹
  have hJ1 : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ J := le_sup_left.trans le_sup_left
  have hJb : (I_b : FractionalIdeal (𝓞 F)⁰ F) ≤ J := le_sup_right.trans le_sup_left
  have hJbi : (I_b : FractionalIdeal (𝓞 F)⁰ F)⁻¹ ≤ J := le_sup_right
  have hJ0 : J ≠ 0 := fun h0 ↦ by
    have h1 : (1 : F) ∈ (0 : FractionalIdeal (𝓞 F)⁰ F) := h0 ▸ hJ1 (one_mem_one _)
    simp [FractionalIdeal.mem_zero_iff] at h1
  refine ⟨Units.mk0 J hJ0, fun γ hγ i j ↦ ?_⟩
  obtain ⟨h00, h11, h01, h10⟩ := hbnd γ hγ
  change _ ∈ J
  fin_cases i <;> fin_cases j
  · exact hJ1 h00
  · exact hJb h01
  · exact hJbi h10
  · exact hJ1 h11

end CuspBounds

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
