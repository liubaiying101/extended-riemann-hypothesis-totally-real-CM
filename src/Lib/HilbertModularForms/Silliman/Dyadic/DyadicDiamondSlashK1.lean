module

public import Lib.HilbertModularForms.Analytic.PolarizationData
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Lib.HilbertModularForms.Newforms.DescentAux
import Lib.HilbertModularForms.Silliman.Dyadic.DiagLevelCusp
import Mathlib.Tactic.Lemma

/-!
# `Γ₀(N)`-matrices twisted by an idele land in `K₁(𝔫)`

For `γ = [[a, b], [c, d]] ∈ Γ₀(N) ≤ SL₂(ℤ)` with `N ∈ 𝔡_F 𝔫` (`P.t 1 = 1`), and a unit idele `y`
which equals a positive integer `α` with `α d ≡ 1 (mod N)` at every place dividing `𝔫`,
`y · g₁⁻¹ γ g₁ ∈ K₁(𝔫)`, where `g₁ = componentRep P 1 = diag(ϖ₁, 1)`.

* `DyadicDiamond.conj_componentRep_val`: the entries of `s · g_c⁻¹ M g_c`.
* `DyadicDiamond.scalar_conj_mem_K1`: the membership in `K₁(𝔫)`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

namespace DyadicDiamond

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
  CongruenceSubgroup
open scoped Matrix nonZeroDivisors NumberField MatrixGroups

variable {F : Type} [Field F] [NumberField F]

lemma scalarGL_mul_comm (s : 𝔸ᶠ[𝓞 F, F]ˣ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    scalarGL s * g = g * scalarGL s := by
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [scalarGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

lemma componentRep_inv (P : PolarizationData F) (c : NarrowClassGroup F) :
    (componentRep P c)⁻¹ = diagGL (P.ϖ c)⁻¹ 1 := by
  apply inv_eq_of_mul_eq_one_right
  rw [componentRep, diagGL, diagGL, ← map_mul]
  convert map_one (TauCeti.diagGL (k := 𝔸ᶠ[𝓞 F, F]) (ι := Fin 2))
  ext k; fin_cases k <;> simp

/-- Entries of `s · g_c⁻¹ M g_c`. -/
lemma conj_componentRep_val (P : PolarizationData F) (c : NarrowClassGroup F)
    (s : 𝔸ᶠ[𝓞 F, F]ˣ) (M : GL (Fin 2) F) :
    ((scalarGL s * (componentRep P c)⁻¹ * diagEmb M * componentRep P c :
        GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      !![(s : 𝔸ᶠ[𝓞 F, F]) * algebraMap F _ ((M : Matrix (Fin 2) (Fin 2) F) 0 0),
        (s : 𝔸ᶠ[𝓞 F, F]) * ((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) *
          algebraMap F _ ((M : Matrix (Fin 2) (Fin 2) F) 0 1);
        (s : 𝔸ᶠ[𝓞 F, F]) * (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) *
          algebraMap F _ ((M : Matrix (Fin 2) (Fin 2) F) 1 0),
        (s : 𝔸ᶠ[𝓞 F, F]) * algebraMap F _ ((M : Matrix (Fin 2) (Fin 2) F) 1 1)] := by
  have hϖ : (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) = 1 :=
    Units.inv_mul _
  rw [componentRep_inv]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [scalarGL, componentRep, diagGL, diagEmb, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination ((s : 𝔸ᶠ[𝓞 F, F]) *
      algebraMap F 𝔸ᶠ[𝓞 F, F] ((M : Matrix (Fin 2) (Fin 2) F) 0 0)) * hϖ
  · ring

lemma N_mem_ideal (P : PolarizationData F) (hP : P.t 1 = 1) {𝔫 : (Ideal (𝓞 F))⁰} {N : ℕ}
    (hN : ((N : 𝓞 F) : F) ∈ ((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
      (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)) : (N : 𝓞 F) ∈ 𝔫.1 := by
  have hle : ((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ≤
      (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa using mul_le_mul_left (inv_periodIdeal_one_le_one P hP) (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)
  obtain ⟨x, hx, hxN⟩ := (FractionalIdeal.mem_coeIdeal _).mp (hle hN)
  rwa [IsFractionRing.injective (𝓞 F) F hxN] at hx

/-- The lower-left entry of a `Γ₀(N)`-matrix lies in `𝔡 𝔫` when `N` does. -/
lemma lowerLeft_mem (P : PolarizationData F) {𝔫 : (Ideal (𝓞 F))⁰} {N : ℕ}
    (hN : ((N : 𝓞 F) : F) ∈ ((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
      (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ((γ 1 0 : ℤ) : F) ∈
      (((periodIdeal P 1)⁻¹ * FractionalIdeal.mk0 F 𝔫 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
        FractionalIdeal (𝓞 F)⁰ F) := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
  obtain ⟨t, ht⟩ := hγ
  rw [Units.val_mul, Units.val_inv_eq_inv_val, FractionalIdeal.coe_mk0, ht]
  have hmul : (((N : ℤ) * t : ℤ) : F) = (t : 𝓞 F) • ((N : 𝓞 F) : F) := by
    rw [Algebra.smul_def, map_intCast]; push_cast; ring
  rw [hmul]
  exact Submodule.smul_mem _ _ hN

lemma finiteAdelicIdeal_mono {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hIJ : (I : FractionalIdeal (𝓞 F)⁰ F) ≤ (J : FractionalIdeal (𝓞 F)⁰ F))
    {z : 𝔸ᶠ[𝓞 F, F]} (hz : z ∈ finiteAdelicIdeal I) : z ∈ finiteAdelicIdeal J := by
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective J
  obtain ⟨s, hs⟩ := toFractionalIdeal_surjective I
  rw [mem_finiteAdelicIdeal_iff t ht]; rw [mem_finiteAdelicIdeal_iff s hs] at hz
  have hts : ((t⁻¹ * s : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by
    rw [← toFractionalIdeal_le_one_iff, map_mul, map_inv, ht, hs, Units.val_mul,
      Units.val_inv_eq_inv_val]
    exact (mul_le_mul_of_nonneg_left hIJ (FractionalIdeal.zero_le _)).trans_eq
      (by rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, inv_mul_cancel, Units.val_one])
  convert mul_mem hts hz using 1
  simp only [Units.val_mul, mul_assoc, ← mul_assoc (s : 𝔸ᶠ[𝓞 F, F]), Units.mul_inv, one_mul]

/-- `ϖ₁ c ∈ 𝔫 Ô` for the lower-left entry `c` of a `Γ₀(N)`-matrix. -/
lemma ϖ_mul_lowerLeft_mem (P : PolarizationData F) {𝔫 : (Ideal (𝓞 F))⁰} {N : ℕ}
    (hN : ((N : 𝓞 F) : F) ∈ ((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
      (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    (P.ϖ 1 : 𝔸ᶠ[𝓞 F, F]) * algebraMap F _ ((γ 1 0 : ℤ) : F) ∈
      finiteAdelicIdeal (FractionalIdeal.mk0 F 𝔫) := by
  have h := mul_mem_finiteAdelicIdeal (coe_mem_finiteAdelicIdeal (P.ϖ 1))
    ((algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr (lowerLeft_mem P hN hγ))
  rwa [P.toFractionalIdeal_ϖ 1,
    show TauCeti.HilbertModular.polarizationCoordinateIdeal (P.t 1) = periodIdeal P 1 from rfl,
    mul_inv_cancel_left] at h

omit [NumberField F] in
lemma mapGL_apply (γ : SL(2, ℤ)) (i j : Fin 2) :
    ((Matrix.SpecialLinearGroup.mapGL F γ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j =
      ((γ i j : ℤ) : F) := by
  simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]

/-- The entries of `s g₁⁻¹ γ g₁` are integral for integral `s` and `γ ∈ Γ₀(N)`. -/
lemma conj_entries_integral (P : PolarizationData F) (hP : P.t 1 = 1) {𝔫 : (Ideal (𝓞 F))⁰}
    {N : ℕ} (hN : ((N : 𝓞 F) : F) ∈ ((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
      (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    {s : 𝔸ᶠ[𝓞 F, F]ˣ} (hs : (s : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F) (i j : Fin 2) :
    ((scalarGL s * (componentRep P 1)⁻¹ * diagEmb (Matrix.SpecialLinearGroup.mapGL F γ) *
      componentRep P 1 : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈
        integralAdeles (𝓞 F) F := by
  have hϖinv : (((P.ϖ 1)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by
    rw [← toFractionalIdeal_le_one_iff, map_inv, P.toFractionalIdeal_ϖ 1, Units.val_inv_eq_inv_val]
    exact inv_periodIdeal_one_le_one P hP
  have hϖc : (P.ϖ 1 : 𝔸ᶠ[𝓞 F, F]) * algebraMap F _ ((γ 1 0 : ℤ) : F) ∈
      integralAdeles (𝓞 F) F := by
    rw [← mem_finiteAdelicIdeal_one]
    exact finiteAdelicIdeal_mono
      (by rw [FractionalIdeal.coe_mk0]; exact FractionalIdeal.coeIdeal_le_one)
      (ϖ_mul_lowerLeft_mem P hN hγ)
  have hint (n : ℤ) : algebraMap F 𝔸ᶠ[𝓞 F, F] (n : F) ∈ integralAdeles (𝓞 F) F := by
    rw [map_intCast]; exact intCast_mem _ n
  rw [conj_componentRep_val]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      mapGL_apply]
  · exact mul_mem hs (hint _)
  · exact mul_mem (mul_mem hs hϖinv) (hint _)
  · rw [mul_assoc]; exact mul_mem hs hϖc
  · exact mul_mem hs (hint _)

/-- **`y · g₁⁻¹ γ g₁ ∈ K₁(𝔫)`** for `γ ∈ Γ₀(N)`, `N ∈ 𝔡 𝔫`, and a unit idele `y` equal to `α` at
the places dividing `𝔫`, where `α γ₁₁ ≡ 1 (mod N)`. -/
theorem scalar_conj_mem_K1 (P : PolarizationData F) (hP : P.t 1 = 1) {𝔫 : (Ideal (𝓞 F))⁰}
    {N : ℕ} (hN : ((N : 𝓞 F) : F) ∈ ((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
      (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) {α : ℕ}
    (hα : (N : ℤ) ∣ α * γ 1 1 - 1) {y : 𝔸ᶠ[𝓞 F, F]ˣ} (hy : toFractionalIdeal y = 1)
    (hyα : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 →
      (y : 𝔸ᶠ[𝓞 F, F]) v = (algebraMap F 𝔸ᶠ[𝓞 F, F] (α : F)) v) :
    scalarGL y * (componentRep P 1)⁻¹ * diagEmb (Matrix.SpecialLinearGroup.mapGL F γ) *
      componentRep P 1 ∈ K1 𝔫 := by
  have hyU : y ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, hy]
  obtain ⟨hy1, hy2⟩ := mem_integralUnits_iff_val_mem_and_inv_mem.mp hyU
  set u := scalarGL y * (componentRep P 1)⁻¹ * diagEmb (Matrix.SpecialLinearGroup.mapGL F γ) *
    componentRep P 1 with hu
  have hinv : u⁻¹ = scalarGL y⁻¹ * (componentRep P 1)⁻¹ *
      diagEmb (Matrix.SpecialLinearGroup.mapGL F γ⁻¹) * componentRep P 1 := by
    have hc : ∀ g, (scalarGL y)⁻¹ * g = g * (scalarGL y)⁻¹ := fun g ↦ by
      rw [← map_inv]; exact scalarGL_mul_comm _ g
    simp only [hu, mul_inv_rev, inv_inv, map_inv, mul_assoc]
    rw [hc]
    simp only [mul_assoc]
  have hval : ∀ i j, (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j =
      ((scalarGL y * (componentRep P 1)⁻¹ * diagEmb (Matrix.SpecialLinearGroup.mapGL F γ) *
        componentRep P 1 : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j :=
    fun _ _ ↦ rfl
  have h11 : (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 =
      (y : 𝔸ᶠ[𝓞 F, F]) * algebraMap F _ ((γ 1 1 : ℤ) : F) := by
    rw [hval, conj_componentRep_val]; simp [mapGL_apply]
  have h10 : (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 ∈
      finiteAdelicIdeal (FractionalIdeal.mk0 F 𝔫) := by
    rw [hval, conj_componentRep_val]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, mapGL_apply]
    rw [mul_assoc]
    simpa using mul_mem_finiteAdelicIdeal (mem_finiteAdelicIdeal_one.mpr hy1)
      (ϖ_mul_lowerLeft_mem P hN hγ)
  have hint : ∀ i j, (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F :=
    fun i j ↦ conj_entries_integral P hP hN hγ hy1 i j
  refine mem_level1_iff.mpr ⟨hint, fun i j ↦ ?_,
    (coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal (ne_zero_ideal0 𝔫) _).mp h10, ?_⟩
  · rw [hinv]; exact conj_entries_integral P hP hN (inv_mem hγ) hy2 i j
  · refine mem_completedIdeal_iff_forall_val.mpr fun v ↦ ?_
    change Valued.v (((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 - 1 : 𝔸ᶠ[𝓞 F, F]) v) ≤ _
    by_cases hv : v.asIdeal ∣ 𝔫.1
    · obtain ⟨t, ht⟩ := hα
      have hr : (((α : ℤ) * γ 1 1 - 1 : ℤ) : 𝓞 F) ∈ 𝔫.1 := by
        rw [ht]; push_cast; exact Ideal.mul_mem_right _ _ (N_mem_ideal P hP hN)
      have hw := mem_completedIdeal_iff_forall_val.mp
        (algebraMap_mem_completedIdeal (K := F) hr) v
      have hdec : ((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 - 1 : 𝔸ᶠ[𝓞 F, F]) =
          ((y : 𝔸ᶠ[𝓞 F, F]) - algebraMap F _ (α : F)) * algebraMap F _ ((γ 1 1 : ℤ) : F) +
            ((algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (((α : ℤ) * γ 1 1 - 1 : ℤ) : 𝓞 F) :
              integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) := by
        rw [h11]; simp only [map_natCast, map_intCast]; push_cast; ring
      rw [hdec, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, FiniteAdeleRing.sub_apply,
        hyα v hv, sub_self, zero_mul, zero_add]
      exact hw
    · rw [count_eq_zero_of_not_dvd hv, neg_zero, WithZero.exp_zero]
      exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ v).mp
        (mem_integralAdeles.mp (sub_mem (hint 1 1) (one_mem _)) v)

end DyadicDiamond

end Lib.HilbertModularForms.Silliman.Dyadic
