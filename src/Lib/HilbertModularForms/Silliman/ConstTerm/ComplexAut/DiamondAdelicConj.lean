module

public import Lib.HilbertModularForms.Analytic.Forms
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.AdelicConjHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.GeneralABruhatGal
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.GeneralABruhatMod
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Adelic `K₁(𝔫)` Conjugation for Diamond Operators (`DiamondAdelicConj`)

Decomposes `componentRep P cl * scalarGL (primeToIdele 𝔫 𝔞)` and constructs an auxiliary
modulus bound `N_extra > 0` such that `u_σ ∈ K1 𝔫` for EVERY `c_σ` coprime to `N_extra`
and EVERY Bézout shift `r ∈ (periodIdeal P cl_a)⁻¹ * 𝔫` with `c_σ ∣ (r * a + c)`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti TauCeti.GlobalNumberFields TauCeti.NumberFieldArithmetic
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut

section AdelicConj

variable {F : Type} [Field F] [NumberField F]

/-- Adelic conjugation data for `diamond 𝔫 𝔞` at component `cl`. -/
theorem exists_diamond_conj_K1 (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (cl : NarrowClassGroup F) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) :
    ∃ (cl_a : NarrowClassGroup F) (A : GL (Fin 2) F) (u₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (N_extra : ℕ),
      A ∈ GL2Plus F ∧ u₀ ∈ K1 𝔫 ∧ 0 < N_extra ∧
      componentRep P cl * scalarGL (primeToIdele 𝔫 𝔞) = diagEmb A⁻¹ * componentRep P cl_a * u₀ ∧
      ∀ {c_σ : ℕ} (hc_pos : 0 < c_σ), Nat.Coprime c_σ N_extra →
        ∀ {s r : F}, s ∈ (periodIdeal P cl_a : FractionalIdeal (𝓞 F)⁰ F) →
          r ∈ (periodIdeal P cl_a : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) →
          let A₀ := E12 s * A
          let A₁ := E21 r * A₀
          let A_σ := conjDiagCσ c_σ hc_pos.ne' A₁
          (∃ u_bez : ℤ, (A₁ : Matrix (Fin 2) (Fin 2) F) 1 0 =
            (c_σ : F) * ((u_bez : F) * (A₀ : Matrix (Fin 2) (Fin 2) F) 1 0)) →
          ∃ u_σ ∈ K1 𝔫,
            componentRep P cl * scalarGL (primeToIdele 𝔫 𝔞) =
              diagEmb A_σ⁻¹ * componentRep P cl_a * u_σ := by
  obtain ⟨cl_a, ⟨γ, hγ, u₀, hu₀, hfac⟩, -⟩ :=
    exists_eq_mul_componentRep_mul P 𝔫 (componentRep P cl * scalarGL (primeToIdele 𝔫 𝔞))
  let A := γ⁻¹
  have hA : A ∈ GL2Plus F := inv_mem hγ
  have hfac' : componentRep P cl * scalarGL (primeToIdele 𝔫 𝔞) =
      diagEmb A⁻¹ * componentRep P cl_a * u₀ := by
    simpa [A, inv_inv] using hfac
  let g₀ := componentRep P cl_a
  let g₁ := componentRep P cl * scalarGL (primeToIdele 𝔫 𝔞)
  let S_bad : Finset (HeightOneSpectrum (𝓞 F)) :=
    (gl2_finite_nonInt_places g₀).toFinset ∪ (gl2_finite_nonInt_places g₁).toFinset
  have hmA : ∀ p : Fin 2 × Fin 2, ∃ m : ℕ, 0 < m ∧
      (m : F) * ((A : Matrix (Fin 2) (Fin 2) F) p.1 p.2) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    fun p ↦ exists_pos_nat_mul_mem_frac 1 _
  have hmAi : ∀ p : Fin 2 × Fin 2, ∃ m : ℕ, 0 < m ∧
      (m : F) * ((↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) p.1 p.2) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    fun p ↦ exists_pos_nat_mul_mem_frac 1 _
  choose mA hmA_pos hmA_mem using hmA
  choose mAi hmAi_pos hmAi_mem using hmAi
  obtain ⟨D_per, hDper_pos, hDper⟩ :=
    exists_pos_nat_clear_frac (periodIdeal P cl_a : FractionalIdeal (𝓞 F)⁰ F)
  obtain ⟨D_perI, hDperI_pos, hDperI⟩ :=
    exists_pos_nat_clear_frac ((periodIdeal P cl_a : FractionalIdeal (𝓞 F)⁰ F)⁻¹)
  let N_S : ℕ := ∏ v ∈ S_bad, Ideal.absNorm v.asIdeal
  let N_A : ℕ := (∏ p : Fin 2 × Fin 2, mA p) * (∏ p : Fin 2 × Fin 2, mAi p)
  let N_extra : ℕ := Ideal.absNorm 𝔫.1 * N_S * N_A * D_per * D_perI
  have hNS_pos : 0 < N_S := Finset.prod_pos fun v _ ↦
    Ideal.absNorm_pos_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  have hNA_pos : 0 < N_A := mul_pos (Finset.prod_pos fun p _ ↦ hmA_pos p)
    (Finset.prod_pos fun p _ ↦ hmAi_pos p)
  have hN_pos : 0 < N_extra :=
    mul_pos (mul_pos (mul_pos (mul_pos (Ideal.absNorm_pos_of_nonZeroDivisors 𝔫) hNS_pos) hNA_pos)
      hDper_pos) hDperI_pos
  refine ⟨cl_a, A, u₀, N_extra, hA, hu₀, hN_pos, hfac', ?_⟩
  intro c_σ hc_pos hcop s r hs hr A₀ A₁ A_σ ⟨u_bez, hu_bez⟩
  let u_σ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (diagEmb A_σ⁻¹ * g₀)⁻¹ * g₁
  refine ⟨u_σ, ?_, ?_⟩
  · have hcF : (c_σ : F) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
    let d_rat : GL (Fin 2) F := diagGLF 1 (Units.mk0 (c_σ : F) hcF)
    let d : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
      diagGL 1 (unitEmbedding (𝓞 F) F (Units.mk0 (c_σ : F) hcF))
    have hd_emb : diagEmb d_rat = d := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
        simp [d_rat, d, diagEmb, diagGLF, diagGL, TauCeti.diagGL_apply, unitEmbedding_apply]
    have hcomm : d * g₁ = g₁ * d := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
        simp [d, g₁, componentRep, scalarGL, diagGL, Matrix.mul_apply,
          Fin.sum_univ_two, mul_comm]
    have hγL : E21 r * E12 s ∈ Gamma P 𝔫 cl_a :=
      (Gamma P 𝔫 cl_a).mul_mem (E21_mem_gamma P 𝔫 cl_a hr) (E12_mem_gamma P 𝔫 cl_a hs)
    have hK_L : g₀⁻¹ * diagEmb (E21 r * E12 s) * g₀ ∈ K1 𝔫 := by
      obtain ⟨x, hx, hxeq⟩ := (Subgroup.mem_inf.mp hγL).2
      rw [show g₀⁻¹ * diagEmb (E21 r * E12 s) * g₀ = x from by
        rw [← hxeq]; change g₀⁻¹ * (g₀ * x * g₀⁻¹) * g₀ = x; group]
      exact hx
    let u₁ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (g₀⁻¹ * diagEmb (E21 r * E12 s) * g₀) * u₀
    have hu₁ : u₁ ∈ K1 𝔫 := (K1 𝔫).mul_mem hK_L hu₀
    have huσ_conj : u_σ = d⁻¹ * u₁ * d := by
      have hAσ_def : A_σ = d_rat⁻¹ * A₁ * d_rat := rfl
      have hg_fac : g₁ = diagEmb A₁⁻¹ * g₀ * u₁ := by
        dsimp only [g₁, A₁, A₀, u₁, g₀]; rw [hfac', mul_inv_rev, mul_inv_rev, map_mul, map_mul, map_mul]
        rw [map_inv diagEmb (E21 r), map_inv diagEmb (E12 s)]; group
      dsimp only [u_σ]; rw [mul_inv_rev, ← map_inv, inv_inv]
      calc g₀⁻¹ * diagEmb A_σ * g₁
          = g₀⁻¹ * (d⁻¹ * diagEmb A₁ * d) * g₁ := by
            rw [hAσ_def, map_mul, map_mul, map_inv, hd_emb]
        _ = (g₀⁻¹ * d⁻¹) * diagEmb A₁ * (d * g₁) := by group
        _ = d⁻¹ * (g₀⁻¹ * diagEmb A₁ * g₁) * d := by
            have hcomm0 : Commute g₀ d := by
              rw [Commute, SemiconjBy]; apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
                simp [g₀, componentRep, d, diagGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
            have hcd : g₀⁻¹ * d⁻¹ = d⁻¹ * g₀⁻¹ := hcomm0.inv_left.inv_right.eq
            rw [hcd, hcomm]; group
        _ = d⁻¹ * u₁ * d := by
            rw [hg_fac]; simp only [mul_assoc]; rw [← mul_assoc (diagEmb A₁), ← map_mul, mul_inv_cancel, map_one]
            group
    have hint_Aσ : ∀ v : HeightOneSpectrum (𝓞 F), (N_extra : 𝓞 F) ∉ v.asIdeal →
        (∀ i j, ((u_σ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v ∈ v.adicCompletionIntegers F) ∧
        (∀ i j, ((↑u_σ⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v ∈ v.adicCompletionIntegers F) := by
      intro v hvN
      have hint_F (x : F) (m : ℕ) (hm0 : m ≠ 0) (hmd : m ∣ N_extra)
          (hx : (m : F) * x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
          algebraMap F (v.adicCompletion F) x ∈ v.adicCompletionIntegers F :=
        mem_adicInt_of_clear hm0 hx (not_mem_ideal_of_dvd hmd hvN)
      have hs_int : algebraMap F (v.adicCompletion F) s ∈ v.adicCompletionIntegers F :=
        hint_F s D_per hDper_pos.ne'
          (dvd_mul_of_dvd_left (dvd_mul_left D_per (Ideal.absNorm 𝔫.1 * N_S * N_A)) D_perI)
          (hDper s hs)
      have hr_int : algebraMap F (v.adicCompletion F) r ∈ v.adicCompletionIntegers F :=
        hint_F r D_perI hDperI_pos.ne' (dvd_mul_left D_perI (Ideal.absNorm 𝔫.1 * N_S * N_A * D_per))
          (hDperI r ((mul_le_of_le_one_right zero_le (fun _ h ↦ FractionalIdeal.coeIdeal_le_one h)
            : (periodIdeal P cl_a : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ≤
              (periodIdeal P cl_a : FractionalIdeal (𝓞 F)⁰ F)⁻¹) hr))
      have hNA_dvd : N_A ∣ N_extra :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left N_A (Ideal.absNorm 𝔫.1 * N_S)) D_per) D_perI
      have hA_int (i j : Fin 2) : algebraMap F (v.adicCompletion F)
          ((A : Matrix (Fin 2) (Fin 2) F) i j) ∈ v.adicCompletionIntegers F :=
        hint_F _ (mA (i, j)) (hmA_pos _).ne'
          (dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))) ((dvd_mul_right _ _).trans hNA_dvd))
          (hmA_mem (i, j))
      have hAi_int (i j : Fin 2) : algebraMap F (v.adicCompletion F)
          ((↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) i j) ∈ v.adicCompletionIntegers F :=
        hint_F _ (mAi (i, j)) (hmAi_pos _).ne'
          (dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))) ((dvd_mul_left _ _).trans hNA_dvd))
          (hmAi_mem (i, j))
      obtain ⟨hAσ_int, hAσi_int⟩ :=
        conjDiagCσ_E12_E21_mem_adicInt hc_pos.ne' u_bez hs_int hr_int hA_int hAi_int hu_bez
      have hv_not_S : v ∉ S_bad := fun hmem ↦ not_mem_ideal_of_dvd
        ((Finset.dvd_prod_of_mem _ hmem).trans
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_left N_S (Ideal.absNorm 𝔫.1)) N_A) D_per) D_perI))
        hvN (Ideal.absNorm_mem v.asIdeal)
      have hg0_int := not_not.mp fun h ↦ hv_not_S (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr h))
      have hg1_int := not_not.mp fun h ↦ hv_not_S (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr h))
      refine ⟨?_, ?_⟩
      · have hu_def : (u_σ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
            (↑g₀⁻¹ : Matrix _ _ _) * (diagEmb A_σ : Matrix _ _ _) * (g₁ : Matrix _ _ _) := by
          dsimp only [u_σ]; rw [mul_inv_rev, ← map_inv, inv_inv]; rfl
        rw [hu_def]; exact mat_mul_mem_adicInt (mat_mul_mem_adicInt hg0_int.2 hAσ_int) hg1_int.1
      · have hui_def : (↑u_σ⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
            (↑g₁⁻¹ : Matrix _ _ _) * ((diagEmb A_σ⁻¹ : Matrix _ _ _) * (g₀ : Matrix _ _ _)) := by
          dsimp only [u_σ]; rw [mul_inv_rev, inv_inv]; rfl
        rw [hui_def]; exact mat_mul_mem_adicInt hg1_int.2 (mat_mul_mem_adicInt hAσi_int hg0_int.1)
    have hnot_dvd_of_not_N : ∀ v : HeightOneSpectrum (𝓞 F), (N_extra : 𝓞 F) ∉ v.asIdeal → ¬ v.asIdeal ∣ 𝔫.1 :=
      fun v hvN hvn ↦ not_mem_ideal_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) hvN
        (Ideal.le_of_dvd hvn (Ideal.absNorm_mem 𝔫.1))
    have hc_val_of_N : ∀ v : HeightOneSpectrum (𝓞 F), (N_extra : 𝓞 F) ∈ v.asIdeal →
        Valued.v (algebraMap F (v.adicCompletion F) (c_σ : F)) = 1 := fun v hvN ↦
      nat_val_eq_one_of_not_mem hc_pos.ne' (nat_not_mem_of_coprime hcop hvN)
    have huσ_int : ∀ i j, ((u_σ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) ∈ integralAdeles (𝓞 F) F :=
      fun i j ↦ mem_integralAdeles.mpr fun v ↦
        if hvN : (N_extra : 𝓞 F) ∈ v.asIdeal then
          (HeightOneSpectrum.mem_adicCompletionIntegers _ _ v).mpr <| by
            rw [huσ_conj]; exact (conj_diag_K1_at_place hu₁ hc_pos (hc_val_of_N v hvN)).1 i j
        else (hint_Aσ v hvN).1 i j
    have huσ_inv_int : ∀ i j, ((↑u_σ⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) ∈ integralAdeles (𝓞 F) F :=
      fun i j ↦ mem_integralAdeles.mpr fun v ↦
        if hvN : (N_extra : 𝓞 F) ∈ v.asIdeal then
          (HeightOneSpectrum.mem_adicCompletionIntegers _ _ v).mpr <| by
            rw [huσ_conj]; exact (conj_diag_K1_at_place hu₁ hc_pos (hc_val_of_N v hvN)).2.1 i j
        else (hint_Aσ v hvN).2 i j
    rw [mem_level1_iff]
    refine ⟨huσ_int, huσ_inv_int, mem_completedIdeal_of_valued_le _ fun v hv ↦ ?_,
        mem_completedIdeal_of_valued_le _ fun v hv ↦ ?_⟩ <;>
      · have hvN : (N_extra : 𝓞 F) ∈ v.asIdeal := by
          by_contra hnot; exact hnot_dvd_of_not_N v hnot hv
        have hcd := conj_diag_K1_at_place hu₁ hc_pos (hc_val_of_N v hvN)
        first
        | exact (le_of_eq (congrArg Valued.v (show
            (↑(⟨(u_σ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0, huσ_int 1 0⟩ : integralAdeles (𝓞 F) F) :
              𝔸ᶠ[𝓞 F, F]) v =
            ((d⁻¹ * u₁ * d : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 v from by
            change (u_σ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 v = _
            rw [huσ_conj]))).trans (hcd.2.2 hv).1
        | exact (le_of_eq (congrArg Valued.v (show
            (↑(⟨(u_σ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1, huσ_int 1 1⟩ - 1 : integralAdeles (𝓞 F) F) :
              𝔸ᶠ[𝓞 F, F]) v =
            ((d⁻¹ * u₁ * d : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 v - 1 from by
            change (u_σ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 v - 1 = _
            rw [huσ_conj]))).trans (hcd.2.2 hv).2
  · dsimp only [u_σ, g₀, g₁]; group

end AdelicConj

end Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
