module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.CuspK1ConjHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.CuspRepConjPrep
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.GeneralABruhatMod
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.AdelicConjHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.AdelicFinMk
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Adelic `K₁(𝔫 * c.𝔠)` Conjugation at `CuspRep` Under `hsqf` (`CuspK1Conj`)

Constructs, for any `GoodCuspRep P p 𝔫 c 𝒜 g` under `hsqf`, a modulus bound `N_extra > 0`
such that for every `c_σ` coprime to `N_extra`, every `s ∈ periodIdeal P 𝒜.cl`, and every
Bézout-shifted `r ∈ (periodIdeal P 𝒜.cl)⁻¹ * (𝔫 * c.𝔠)` (`c_σ ∣ (r * a + c)`):
  `diagEmb A_σ⁻¹ * componentRep P 𝒜.cl = (cuspRepToGL P 𝒜 * diagGL 1 u_away) * k_full`
with `u_away ∈ integralUnits (𝓞 F) F` trivial at all `v ∣ p` (`diagGL 1 u_away ∈ K1 c.𝔠`) and
`k_full ∈ K1 (𝔫 * c.𝔠)`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti TauCeti.GlobalNumberFields TauCeti.NumberFieldArithmetic
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  Lib.HilbertModularForms.Silliman.Rationality.Descent
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut

section CuspK1Conj

variable {F : Type} [Field F] [NumberField F]

private lemma valued_le_exp_neg_one_of_mem {v : HeightOneSpectrum (𝓞 F)} {x : F}
    {r : 𝓞 F} (hr : r ∈ v.asIdeal) (hx : algebraMap (𝓞 F) F r = x) :
    Valued.v (algebraMap F (v.adicCompletion F) x) ≤ WithZero.exp (-1 : ℤ) := by
  by_cases hr0 : r = 0
  · simp [← hx, hr0]
  · have hlt : v.valuation F (algebraMap (𝓞 F) F r) < 1 := (v.valuation_lt_one_iff_mem r).mpr hr
    have hne : v.valuation F (algebraMap (𝓞 F) F r) ≠ 0 :=
      (v.valuation (K := F)).ne_zero_iff.mpr ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr hr0)
    have hval : Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F r)) =
        v.valuation F (algebraMap (𝓞 F) F r) :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
    rw [← WithZero.exp_log hne, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
    rw [← hx, hval, ← WithZero.exp_log hne, WithZero.exp_le_exp]; omega

private lemma valued_le_exp_neg_count_of_mem_ideal {v : HeightOneSpectrum (𝓞 F)}
    {J : Ideal (𝓞 F)} {x : F} {r : 𝓞 F} (hr : r ∈ J) (hx : algebraMap (𝓞 F) F r = x) :
    Valued.v (algebraMap F (v.adicCompletion F) x) ≤
      WithZero.exp (-FractionalIdeal.count F v (J : FractionalIdeal (𝓞 F)⁰ F)) := by
  by_cases hr0 : r = 0
  · simp [← hx, hr0]
  · have hx0 : x ≠ 0 := by rw [← hx]; exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr hr0
    have hmono := FractionalIdeal.count_mono F v
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx0)
      (FractionalIdeal.spanSingleton_le_iff_mem.mpr <| (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨r, hr, hx⟩)
    rw [show Valued.v (algebraMap F (v.adicCompletion F) x) = v.valuation F x from
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x, valuation_eq_exp_neg_count v hx0,
      WithZero.exp_le_exp]
    omega

private lemma cσ_val_bounds {v : HeightOneSpectrum (𝓞 F)} {c_σ : ℕ}
    (hc_val : Valued.v (algebraMap F (v.adicCompletion F) (c_σ : F)) = 1) :
    Valued.v ((algebraMap F (v.adicCompletion F) (c_σ : F))⁻¹) = 1 ∧
    Valued.v (1 - algebraMap F (v.adicCompletion F) (c_σ : F)) ≤ 1 ∧
    Valued.v (1 - (algebraMap F (v.adicCompletion F) (c_σ : F))⁻¹) ≤ 1 := by
  have hci : Valued.v ((algebraMap F (v.adicCompletion F) (c_σ : F))⁻¹) = 1 := by rw [map_inv₀, hc_val, inv_one]
  exact ⟨hci, (Valuation.map_sub _ _ _).trans (max_le (by simp) hc_val.le),
    (Valuation.map_sub _ _ _).trans (max_le (by simp) hci.le)⟩

private lemma exponent_mul_eq_add (𝔫 𝔠 : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) :
    (narrowRayModulus (𝔫 * 𝔠)).exponent v =
      (narrowRayModulus 𝔫).exponent v + (narrowRayModulus 𝔠).exponent v := by
  have h := FractionalIdeal.count_mul F v (FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero 𝔫.2))
    (FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero 𝔠.2))
  rw [← FractionalIdeal.coeIdeal_mul, show (𝔫.1 * 𝔠.1 : Ideal (𝓞 F)) = (𝔫 * 𝔠).1 from rfl,
    FractionalIdeal.count_coeIdeal F v (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (𝔫 * 𝔠).2),
    FractionalIdeal.count_coeIdeal F v (nonZeroDivisors.ne_zero 𝔫.2),
    FractionalIdeal.count_coeIdeal F v (nonZeroDivisors.ne_zero 𝔠.2),
    ← narrowRayModulus_finitePart, ← Modulus.exponent_def, ← narrowRayModulus_finitePart,
    ← Modulus.exponent_def, ← narrowRayModulus_finitePart, ← Modulus.exponent_def] at h; omega

/-- Main `K₁(𝔫 * c.𝔠)` conjugation theorem at any `GoodCuspRep` under `hsqf`. -/
theorem exists_cusp_k1_conj [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (hsqf : ∀ v : HeightOneSpectrum (𝓞 F),
      ¬ (p : 𝓞 F) ∈ v.asIdeal → (narrowRayModulus 𝔫).exponent v ≤ 1)
    (c : OddQuadShiftChar F) (hcop_c : IsCoprime c.𝔠.1 𝔫.1)
    {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (𝒜 : CuspRep F) (h𝒜 : GoodCuspRep P p 𝔫 c 𝒜 g) :
    ∃ N_extra : ℕ, 0 < N_extra ∧
      ∀ {c_σ : ℕ} (hc_pos : 0 < c_σ), Nat.Coprime c_σ N_extra →
        ∀ {s r : F}, s ∈ (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) →
          r ∈ (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
            ((𝔫 * c.𝔠).1 : FractionalIdeal (𝓞 F)⁰ F) →
          let A₀ := E12 s * 𝒜.mat
          let A₁ := E21 r * A₀
          let A_σ := conjDiagCσ c_σ hc_pos.ne' A₁
          (∃ u_bez : ℤ, (A₁ : Matrix (Fin 2) (Fin 2) F) 1 0 =
            (c_σ : F) * ((u_bez : F) * (A₀ : Matrix (Fin 2) (Fin 2) F) 1 0)) →
          ∃ (u_away : 𝔸ᶠ[𝓞 F, F]ˣ) (k_full : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
            u_away ∈ integralUnits (𝓞 F) F ∧
            (∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal →
              (u_away : 𝔸ᶠ[𝓞 F, F]) v = 1) ∧
            diagGL (F := F) 1 u_away ∈ K1 c.𝔠 ∧
            k_full ∈ K1 (𝔫 * c.𝔠) ∧
            diagEmb A_σ⁻¹ * componentRep P 𝒜.cl =
              (cuspRepToGL P 𝒜 * diagGL (F := F) 1 u_away) * k_full := by
  let 𝔫' : (Ideal (𝓞 F))⁰ := 𝔫 * c.𝔠
  let g₀ := componentRep P 𝒜.cl; let h₁ := cuspRepToGL P 𝒜
  let S_bad : Finset (HeightOneSpectrum (𝓞 F)) :=
    (gl2_finite_nonInt_places g₀).toFinset ∪ (gl2_finite_nonInt_places h₁).toFinset
  choose mA hmA_pos hmA_mem using fun q : Fin 2 × Fin 2 ↦
    exists_pos_nat_mul_mem_frac 1 ((𝒜.mat : Matrix (Fin 2) (Fin 2) F) q.1 q.2)
  choose mAi hmAi_pos hmAi_mem using fun q : Fin 2 × Fin 2 ↦
    exists_pos_nat_mul_mem_frac 1 ((↑𝒜.mat⁻¹ : Matrix (Fin 2) (Fin 2) F) q.1 q.2)
  obtain ⟨D_per, hDper_pos, hDper⟩ := exists_pos_nat_clear_frac (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)
  obtain ⟨D_perI, hDperI_pos, hDperI⟩ := exists_pos_nat_clear_frac ((periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹)
  let N_S : ℕ := ∏ v ∈ S_bad, Ideal.absNorm v.asIdeal
  let N_A : ℕ := (∏ q : Fin 2 × Fin 2, mA q) * (∏ q : Fin 2 × Fin 2, mAi q)
  let N_extra : ℕ := Ideal.absNorm 𝔫'.1 * N_S * N_A * D_per * D_perI
  have hNS_pos : 0 < N_S := Finset.prod_pos fun v _ ↦
    Ideal.absNorm_pos_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  have hNA_pos : 0 < N_A := mul_pos (Finset.prod_pos fun q _ ↦ hmA_pos q) (Finset.prod_pos fun q _ ↦ hmAi_pos q)
  refine ⟨N_extra, mul_pos (mul_pos (mul_pos (mul_pos (Ideal.absNorm_pos_of_nonZeroDivisors 𝔫')
    hNS_pos) hNA_pos) hDper_pos) hDperI_pos, ?_⟩
  intro c_σ hc_pos hcop s r hs hr A₀ A₁ A_σ ⟨u_bez, hu_bez⟩
  have hcF : (c_σ : F) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  let S₀ := S0Set P p 𝔫 𝒜
  let d_rat : GL (Fin 2) F := diagGLF 1 (Units.mk0 (c_σ : F) hcF)
  let d : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := diagGL 1 (unitEmbedding (𝓞 F) F (Units.mk0 (c_σ : F) hcF))
  have hd_emb : diagEmb d_rat = d := Units.ext <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [d_rat, d, diagEmb, diagGLF, diagGL, TauCeti.diagGL_apply, unitEmbedding_apply]
  have hc_val_of_N : ∀ v : HeightOneSpectrum (𝓞 F), (N_extra : 𝓞 F) ∈ v.asIdeal →
      Valued.v (algebraMap F (v.adicCompletion F) (c_σ : F)) = 1 := fun v hvN ↦
    nat_val_eq_one_of_not_mem hc_pos.ne' (nat_not_mem_of_coprime hcop hvN)
  have hN_of_dvd_n' : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫'.1 → (N_extra : 𝓞 F) ∈ v.asIdeal :=
    fun v hvn' ↦ not_not.mp fun hvN ↦ not_mem_ideal_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) hvN (Ideal.le_of_dvd hvn' (Ideal.absNorm_mem 𝔫'.1))
  have hc_val_S0 : ∀ v ∈ S₀, Valued.v (algebraMap F (v.adicCompletion F) (c_σ : F)) = 1 := fun v hv ↦
    hc_val_of_N v (hN_of_dvd_n' v (((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mp
      (Finset.mem_filter.mp hv).1).trans (dvd_mul_right 𝔫.1 c.𝔠.1)))
  let u_val (v : HeightOneSpectrum (𝓞 F)) := algebraMap F (v.adicCompletion F) (c_σ : F)
  let u_inv_val (v : HeightOneSpectrum (𝓞 F)) := (algebraMap F (v.adicCompletion F) (c_σ : F))⁻¹
  let h1_int (v : HeightOneSpectrum (𝓞 F)) (_ : v ∉ S₀) :
      algebraMap F (v.adicCompletion F) (1 : F) ∈ v.adicCompletionIntegers F := by rw [map_one]; exact one_mem _
  let u_ad : 𝔸ᶠ[𝓞 F, F] := mkFinAdele S₀ u_val 1 h1_int
  let u_inv_ad : 𝔸ᶠ[𝓞 F, F] := mkFinAdele S₀ u_inv_val 1 h1_int
  let matA (X : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] := X
  let u_away : 𝔸ᶠ[𝓞 F, F]ˣ := ⟨u_ad, u_inv_ad,
    FiniteAdeleRing.ext F fun v ↦ by
      change u_ad v * u_inv_ad v = 1
      by_cases hv : v ∈ S₀
      · rw [mkFinAdele_apply_mem _ _ _ _ hv, mkFinAdele_apply_mem _ _ _ _ hv]
        exact mul_inv_cancel₀ ((map_ne_zero _).mpr hcF)
      · rw [mkFinAdele_apply_notMem _ _ _ _ hv, mkFinAdele_apply_notMem _ _ _ _ hv]; simp,
    FiniteAdeleRing.ext F fun v ↦ by
      change u_inv_ad v * u_ad v = 1
      by_cases hv : v ∈ S₀
      · rw [mkFinAdele_apply_mem _ _ _ _ hv, mkFinAdele_apply_mem _ _ _ _ hv]
        exact inv_mul_cancel₀ ((map_ne_zero _).mpr hcF)
      · rw [mkFinAdele_apply_notMem _ _ _ _ hv, mkFinAdele_apply_notMem _ _ _ _ hv]; simp⟩
  have hu_int : u_away ∈ integralUnits (𝓞 F) F := by
    rw [mem_integralUnits_iff]; intro v
    by_cases hv : v ∈ S₀
    · change Valued.v (u_ad v) = 1; rw [mkFinAdele_apply_mem _ _ _ _ hv]; exact hc_val_S0 v hv
    · change Valued.v (u_ad v) = 1; rw [mkFinAdele_apply_notMem _ _ _ _ hv, map_one, map_one]
  have hdiag_inv : (diagGL (F := F) 1 u_away)⁻¹ = diagGL (F := F) 1 u_away⁻¹ :=
    inv_eq_of_mul_eq_one_right <| Units.ext <| Matrix.ext fun a b ↦ by
      fin_cases a <;> fin_cases b <;> simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two]
  have hdiag_u_int (v : HeightOneSpectrum (𝓞 F)) :
      (∀ i j, (matA (diagGL (F := F) 1 u_away) i j) v ∈ v.adicCompletionIntegers F) ∧
      (∀ i j, (matA (diagGL (F := F) 1 u_away)⁻¹ i j) v ∈ v.adicCompletionIntegers F) := by
    have hu1 : Valued.v ((u_away : 𝔸ᶠ[𝓞 F, F]) v) = 1 := mem_integralUnits_iff.mp hu_int v
    have ha : (u_away : 𝔸ᶠ[𝓞 F, F]) v ∈ v.adicCompletionIntegers F :=
      (mem_adicCompletionIntegers _ _ v).mpr hu1.le
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [matA, diagGL, zero_mem, one_mem]; exact ha,
      fun i j ↦ by
        rw [hdiag_inv]; fin_cases i <;> fin_cases j <;> simp [matA, diagGL, zero_mem, one_mem]
        rw [mem_adicCompletionIntegers, map_inv₀, hu1, inv_one]⟩
  have hu_p : ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → (u_away : 𝔸ᶠ[𝓞 F, F]) v = 1 :=
    fun v hvp ↦ by change u_ad v = 1; rw [mkFinAdele_apply_notMem _ _ _ _ fun hv ↦ (Finset.mem_filter.mp hv).2.1 hvp, map_one]
  have hu_c : diagGL (F := F) 1 u_away ∈ K1 c.𝔠 := by
    rw [mem_level1_iff]
    refine ⟨fun i j ↦ mem_integralAdeles.mpr fun v ↦ (hdiag_u_int v).1 i j,
      fun i j ↦ mem_integralAdeles.mpr fun v ↦ (hdiag_u_int v).2 i j, ?_, ?_⟩
    · refine mem_completedIdeal_of_valued_le _ fun v _ ↦ by
        change Valued.v (((diagGL (F := F) 1 u_away : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v) ≤ _
        simp [diagGL]
    · refine mem_completedIdeal_of_valued_le _ fun v hv ↦ ?_
      have hv_nS0 : v ∉ S₀ := fun hv0 ↦ v.isPrime.ne_top <| top_le_iff.mp <|
        Ideal.isCoprime_iff_sup_eq.mp hcop_c ▸ sup_le (Ideal.le_of_dvd hv)
          (Ideal.le_of_dvd ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mp (Finset.mem_filter.mp hv0).1))
      change Valued.v (((diagGL (F := F) 1 u_away : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1) v - 1) ≤ _
      have hu1 : (u_away : 𝔸ᶠ[𝓞 F, F]) v = 1 := by
        change u_ad v = 1; rw [mkFinAdele_apply_notMem _ _ _ _ hv_nS0, map_one]
      simp [diagGL, hu1]
  let u_L : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := g₀⁻¹ * diagEmb (E21 r * E12 s) * g₀
  have hu_L : u_L ∈ K1 𝔫' := by
    obtain ⟨x, hx, hxeq⟩ := (Subgroup.mem_inf.mp ((Gamma P 𝔫' 𝒜.cl).mul_mem
      (E21_mem_gamma P 𝔫' 𝒜.cl hr) (E12_mem_gamma P 𝔫' 𝒜.cl hs))).2
    rwa [show u_L = x from by dsimp only [u_L]; rw [← hxeq]; change g₀⁻¹ * (g₀ * x * g₀⁻¹) * g₀ = x; group]
  let U_σ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := d⁻¹ * u_L⁻¹ * d
  let M_conj : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := h₁⁻¹ * d⁻¹ * h₁ * d
  let W : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (diagGL (F := F) 1 u_away)⁻¹ * M_conj
  let k_full : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := W * U_σ
  have hcomm0 : Commute g₀ d := by
    rw [Commute, SemiconjBy]; apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [g₀, componentRep, d, diagGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hk_eq : diagEmb A_σ⁻¹ * g₀ = (h₁ * diagGL (F := F) 1 u_away) * k_full := by
    have hWU : (h₁ * diagGL (F := F) 1 u_away) * k_full = (d⁻¹ * h₁ * d) * U_σ := by
      dsimp only [k_full, W, M_conj]; group
    rw [hWU]
    have hA_inv : A_σ⁻¹ = d_rat⁻¹ * 𝒜.mat⁻¹ * (E21 r * E12 s)⁻¹ * d_rat := by
      dsimp only [A_σ, conjDiagCσ, A₁, A₀, d_rat]; simp only [mul_inv_rev, inv_inv, mul_assoc]
    calc diagEmb A_σ⁻¹ * g₀
        = (d⁻¹ * diagEmb 𝒜.mat⁻¹) * (diagEmb (E21 r * E12 s)⁻¹ * (d * g₀)) := by
          rw [hA_inv, map_mul, map_mul, map_mul, map_inv, hd_emb]; group
      _ = (d⁻¹ * diagEmb 𝒜.mat⁻¹) * (diagEmb (E21 r * E12 s)⁻¹ * (g₀ * d)) := by rw [hcomm0.eq]
      _ = (d⁻¹ * h₁ * d) * U_σ := by
          dsimp only [U_σ, u_L, h₁, cuspRepToGL, g₀]; simp only [mul_inv_rev, inv_inv, map_mul, map_inv]; group
  obtain ⟨hMc_det, hMc⟩ := M_conj_entries P 𝒜 h𝒜.det_one hc_pos
  obtain ⟨hab_int, ⟨r_bc, hr_bc, hbc_eq⟩, hwcd, hwcd_S0⟩ := cuspRep_local_bounds h𝒜
  have hW_place_int : ∀ {v : HeightOneSpectrum (𝓞 F)}, (N_extra : 𝓞 F) ∈ v.asIdeal →
      (∀ i j, (matA W i j) v ∈ v.adicCompletionIntegers F) ∧
      (∀ i j, (matA W⁻¹ i j) v ∈ v.adicCompletionIntegers F) := by
    intro v hvN
    obtain ⟨hci_val, h1c, h1ci⟩ := cσ_val_bounds (hc_val_of_N v hvN)
    have hbc_val : Valued.v (algebraMap F (v.adicCompletion F) ((𝒜.mat : Matrix (Fin 2) (Fin 2) F) 0 1 * 𝒜.c)) ≤ 1 := by
      have hval : Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F r_bc)) =
          v.valuation F (algebraMap (𝓞 F) F r_bc) := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
      rw [← hbc_eq, hval]; exact v.valuation_le_one (K := F) r_bc
    have hMc_int : ∀ i j, (matA M_conj i j) v ∈ v.adicCompletionIntegers F := by
      obtain ⟨e00, e01, e10, e11⟩ := hMc v
      intro i j; rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      dsimp only [matA, M_conj, h₁, d]
      match i, j with
      | 0, 0 =>
        rw [e00]; exact (Valuation.map_add _ _ _).trans (max_le (by simp)
          (by rw [map_mul]; exact mul_le_one' hbc_val h1ci))
      | 0, 1 =>
        rw [e01, map_mul]; exact mul_le_one'
          ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ v).mp (hab_int v)) h1c
      | 1, 0 =>
        rw [e10, map_mul]
        have hle1 : Valued.v ((P.ϖ 𝒜.cl).1 v * algebraMap F (v.adicCompletion F)
            (𝒜.c * (𝒜.mat : Matrix (Fin 2) (Fin 2) F) 1 1)) ≤ 1 := by
          refine (hwcd v).trans ?_; split_ifs with hc0
          · exact zero_le
          · have hne : cuspC P 𝒜 ≠ ⊥ := fun hbot ↦ by
              have hJ0 : (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) = 0 := by simp [hbot]
              rw [cuspC_coe_eq] at hJ0; simp [hc0, Units.ne_zero] at hJ0
            rw [FractionalIdeal.count_coeIdeal F v hne]
            exact WithZero.exp_le_exp.mpr (by omega)
        exact mul_le_one' hle1 h1ci
      | 1, 1 =>
        rw [e11]; exact (Valuation.map_add _ _ _).trans (max_le (by simp)
          (by rw [map_mul]; exact mul_le_one' hbc_val h1c))
    have hMci_int : ∀ i j, (matA M_conj⁻¹ i j) v ∈ v.adicCompletionIntegers F :=
      MConj_inv_mem_adicInt hMc_det hMc_int
    refine ⟨?_, ?_⟩
    · change ∀ i j, ((matA (diagGL (F := F) 1 u_away)⁻¹ * matA M_conj) i j) v ∈ _
      exact mat_mul_mem_adicInt (hdiag_u_int v).2 hMc_int
    · have hWi : W⁻¹ = M_conj⁻¹ * diagGL (F := F) 1 u_away := by dsimp only [W]; group
      rw [hWi]; change ∀ i j, ((matA M_conj⁻¹ * matA (diagGL (F := F) 1 u_away)) i j) v ∈ _
      exact mat_mul_mem_adicInt hMci_int (hdiag_u_int v).1
  have hk_int_out : ∀ {v : HeightOneSpectrum (𝓞 F)}, (N_extra : 𝓞 F) ∉ v.asIdeal →
      (∀ i j, (matA k_full i j) v ∈ v.adicCompletionIntegers F) ∧
      (∀ i j, (matA k_full⁻¹ i j) v ∈ v.adicCompletionIntegers F) := by
    intro v hvN
    have hint_F (x : F) (m : ℕ) (hm0 : m ≠ 0) (hmd : m ∣ N_extra)
        (hx : (m : F) * x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) := mem_adicInt_of_clear hm0 hx (not_mem_ideal_of_dvd hmd hvN)
    have hs_int := hint_F s D_per hDper_pos.ne' (dvd_mul_of_dvd_left (dvd_mul_left D_per _) D_perI) (hDper s hs)
    have hr_int := hint_F r D_perI hDperI_pos.ne' (dvd_mul_left D_perI _) (hDperI r
      ((mul_le_of_le_one_right zero_le (fun _ h ↦ FractionalIdeal.coeIdeal_le_one h) :
        (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫'.1 : FractionalIdeal (𝓞 F)⁰ F) ≤ _) hr))
    have hNA_dvd : N_A ∣ N_extra := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left N_A _) D_per) D_perI
    have hA_int (i j : Fin 2) := hint_F _ (mA (i, j)) (hmA_pos _).ne'
      (dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))) ((dvd_mul_right _ _).trans hNA_dvd)) (hmA_mem (i, j))
    have hAi_int (i j : Fin 2) := hint_F _ (mAi (i, j)) (hmAi_pos _).ne'
      (dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))) ((dvd_mul_left _ _).trans hNA_dvd)) (hmAi_mem (i, j))
    obtain ⟨hAσ_int, hAσi_int⟩ := conjDiagCσ_E12_E21_mem_adicInt hc_pos.ne' u_bez hs_int hr_int hA_int hAi_int hu_bez
    have hv_not_S : v ∉ S_bad := fun hmem ↦ not_mem_ideal_of_dvd ((Finset.dvd_prod_of_mem _ hmem).trans
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left N_S _) N_A) D_per) D_perI))
      hvN (Ideal.absNorm_mem v.asIdeal)
    have hg0_int := not_not.mp fun h ↦ hv_not_S (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr h))
    have hh1_int := not_not.mp fun h ↦ hv_not_S (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr h))
    have hk_expr : k_full = (diagGL (F := F) 1 u_away)⁻¹ * (h₁⁻¹ * diagEmb A_σ⁻¹ * g₀) := by
      simpa [mul_assoc] using (congrArg (fun x ↦ (diagGL (F := F) 1 u_away)⁻¹ * (h₁⁻¹ * x)) hk_eq).symm
    have hki_expr : k_full⁻¹ = g₀⁻¹ * diagEmb A_σ * h₁ * diagGL (F := F) 1 u_away := by
      rw [hk_expr]; simp only [mul_inv_rev, inv_inv, ← map_inv]; group
    refine ⟨?_, ?_⟩
    · rw [hk_expr]; change ∀ i j, ((matA (diagGL (F := F) 1 u_away)⁻¹ *
        (matA h₁⁻¹ * matA (diagEmb A_σ⁻¹) * matA g₀)) i j) v ∈ _
      exact mat_mul_mem_adicInt (hdiag_u_int v).2 (mat_mul_mem_adicInt (mat_mul_mem_adicInt hh1_int.2 hAσi_int) hg0_int.1)
    · rw [hki_expr]; change ∀ i j, ((matA g₀⁻¹ * matA (diagEmb A_σ) *
        matA h₁ * matA (diagGL (F := F) 1 u_away)) i j) v ∈ _
      exact mat_mul_mem_adicInt (mat_mul_mem_adicInt (mat_mul_mem_adicInt hg0_int.2 hAσ_int) hh1_int.1) (hdiag_u_int v).1
  have hk_int_in : ∀ {v : HeightOneSpectrum (𝓞 F)}, (N_extra : 𝓞 F) ∈ v.asIdeal →
      (∀ i j, (matA k_full i j) v ∈ v.adicCompletionIntegers F) ∧
      (∀ i j, (matA k_full⁻¹ i j) v ∈ v.adicCompletionIntegers F) := by
    intro v hvN
    have hU := conj_diag_K1_at_place (inv_mem hu_L) hc_pos (hc_val_of_N v hvN)
    have hW := hW_place_int hvN
    refine ⟨?_, ?_⟩
    · change ∀ i j, ((matA W * matA U_σ) i j) v ∈ _
      exact mat_mul_mem_adicInt hW.1 fun i j ↦ (HeightOneSpectrum.mem_adicCompletionIntegers _ _ v).mpr (hU.1 i j)
    · have hki : k_full⁻¹ = U_σ⁻¹ * W⁻¹ := by dsimp only [k_full]; group
      rw [hki]; change ∀ i j, ((matA U_σ⁻¹ * matA W⁻¹) i j) v ∈ _
      exact mat_mul_mem_adicInt (fun i j ↦ (HeightOneSpectrum.mem_adicCompletionIntegers _ _ v).mpr (hU.2.1 i j)) hW.2
  have hk_mod : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫'.1 →
      Valued.v ((matA k_full 1 0) v) ≤ WithZero.exp (-((narrowRayModulus 𝔫').exponent v : ℤ)) ∧
      Valued.v (((matA k_full 1 1) v) - 1) ≤ WithZero.exp (-((narrowRayModulus 𝔫').exponent v : ℤ)) := by
    intro v hv_dvd
    have hvN := hN_of_dvd_n' v hv_dvd
    obtain ⟨hci_val, h1c, h1ci⟩ := cσ_val_bounds (hc_val_of_N v hvN)
    obtain ⟨hU1, _, hUmod⟩ := conj_diag_K1_at_place (inv_mem hu_L) hc_pos (hc_val_of_N v hvN)
    obtain ⟨hU10, hU11⟩ := hUmod hv_dvd
    have hW_val (i j : Fin 2) : Valued.v ((matA W i j) v) ≤ 1 :=
      (HeightOneSpectrum.mem_adicCompletionIntegers _ _ v).mp ((hW_place_int hvN).1 i j)
    let t := WithZero.exp (-((narrowRayModulus 𝔫').exponent v : ℤ))
    have hW_mod : Valued.v ((matA W 1 0) v) ≤ t ∧ Valued.v (((matA W 1 1) v) - 1) ≤ t := by
      obtain ⟨_, _, e10, e11⟩ := hMc v
      have hdgi_10 : (matA (diagGL (F := F) 1 u_away)⁻¹ 1 0) v = 0 := by
        dsimp only [matA]; rw [hdiag_inv]; simp [diagGL]
      have hdgi_11 : (matA (diagGL (F := F) 1 u_away)⁻¹ 1 1) v = ((u_away⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v := by
        dsimp only [matA]; rw [hdiag_inv]; simp [diagGL]
      have hW10_eq : (matA W 1 0) v = ((u_away⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v * (matA M_conj 1 0) v := by
        change ((matA (diagGL (F := F) 1 u_away)⁻¹ * matA M_conj) 1 0) v = _
        rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [hdgi_10, hdgi_11]
      have hW11_eq : (matA W 1 1) v = ((u_away⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v * (matA M_conj 1 1) v := by
        change ((matA (diagGL (F := F) 1 u_away)⁻¹ * matA M_conj) 1 1) v = _
        rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [hdgi_10, hdgi_11]
      by_cases hvS : v ∈ S₀
      · have hvn : v.asIdeal ∣ 𝔫.1 := (Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mp (Finset.mem_filter.mp hvS).1
        have hvp : ¬ (p : 𝓞 F) ∈ v.asIdeal := (Finset.mem_filter.mp hvS).2.1
        have hv_nc : ¬ v.asIdeal ∣ c.𝔠.1 := fun hvc ↦ v.isPrime.ne_top <| top_le_iff.mp <|
          Ideal.isCoprime_iff_sup_eq.mp hcop_c ▸ sup_le (Ideal.le_of_dvd hvc) (Ideal.le_of_dvd hvn)
        have hn1 : (narrowRayModulus 𝔫).exponent v = 1 := le_antisymm (hsqf v hvp)
          (Modulus.exponent_pos_of_mem_support ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mpr hvn))
        have hnc : (narrowRayModulus c.𝔠).exponent v = 0 := Nat.eq_zero_of_not_pos fun hpos ↦ hv_nc <|
          ((dvd_pow_self v.asIdeal hpos.ne').trans ((narrowRayModulus c.𝔠).pow_exponent_dvd_finitePart v)).trans (by simp)
        have ht_eq : t = WithZero.exp (-1 : ℤ) := by simp [t, 𝔫', exponent_mul_eq_add, hn1, hnc]
        have hu_v : ((u_away⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = (algebraMap F (v.adicCompletion F) (c_σ : F))⁻¹ :=
          mkFinAdele_apply_mem S₀ u_inv_val 1 h1_int hvS
        rw [ht_eq]; refine ⟨?_, ?_⟩
        · rw [hW10_eq, hu_v, e10, map_mul, map_mul, hci_val, one_mul]
          simpa only [mul_one] using mul_le_mul' (hwcd_S0 v hvS) h1ci
        · obtain ⟨r_ad, hr_ad, had_eq⟩ := h𝒜.ad_mem_S0 v hvS
          have hdet' : 𝒜.a * (𝒜.mat : Matrix (Fin 2) (Fin 2) F) 1 1 -
              (𝒜.mat : Matrix (Fin 2) (Fin 2) F) 0 1 * 𝒜.c = 1 := by
            simpa [Matrix.det_fin_two, CuspRep.a, CuspRep.c] using congrArg Units.val h𝒜.det_one
          have hsub_eq : (matA W 1 1) v - 1 = (algebraMap F (v.adicCompletion F) (c_σ : F))⁻¹ *
              algebraMap F (v.adicCompletion F) (𝒜.a * (𝒜.mat : Matrix (Fin 2) (Fin 2) F) 1 1) *
              (1 - algebraMap F (v.adicCompletion F) (c_σ : F)) := by
            rw [hW11_eq, hu_v, e11]
            have hbc_ad : algebraMap F (v.adicCompletion F) ((𝒜.mat : Matrix (Fin 2) (Fin 2) F) 0 1 * 𝒜.c) =
                algebraMap F (v.adicCompletion F) (𝒜.a * (𝒜.mat : Matrix (Fin 2) (Fin 2) F) 1 1) - 1 := by
              rw [← map_one (algebraMap F (v.adicCompletion F)), ← map_sub]; congr 1; linear_combination -hdet'
            rw [hbc_ad]; have hcv_ne : algebraMap F (v.adicCompletion F) (c_σ : F) ≠ 0 := (map_ne_zero _).mpr hcF
            field_simp [hcv_ne]; ring
          rw [hsub_eq, map_mul, map_mul, hci_val, one_mul]
          simpa only [mul_one] using mul_le_mul' (valued_le_exp_neg_one_of_mem hr_ad had_eq) h1c
      · have hu_v : ((u_away⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = 1 := by
          change u_inv_ad v = 1; rw [mkFinAdele_apply_notMem _ _ _ _ hvS, map_one]
        rw [hW10_eq, hW11_eq, hu_v, one_mul, one_mul, e10, e11]
        by_cases hc0 : 𝒜.c = 0
        · simp [hc0]
        · have hexp_le := exponent_le_count_cuspC_of_notMem_S0 hcop_c hsqf h𝒜 hc0 hv_dvd hvS
          have hce : WithZero.exp (-FractionalIdeal.count F v (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F)) ≤ t :=
            WithZero.exp_le_exp.mpr (neg_le_neg hexp_le)
          refine ⟨?_, ?_⟩
          · rw [map_mul]; have hbd := hwcd v; simp only [hc0, ↓reduceIte] at hbd
            simpa only [mul_one] using mul_le_mul' (hbd.trans hce) h1ci
          · rw [add_sub_cancel_left, map_mul]
            simpa only [mul_one] using mul_le_mul' ((valued_le_exp_neg_count_of_mem_ideal hr_bc hbc_eq).trans hce) h1c
    have hk_eq_v : (matA k_full 1 0) v = (matA W 1 0) v * (matA U_σ 0 0) v + (matA W 1 1) v * (matA U_σ 1 0) v := by
      change ((matA W * matA U_σ) 1 0) v = _; rw [Matrix.mul_apply, Fin.sum_univ_two]; rfl
    have hk_11_v : (matA k_full 1 1) v - 1 = (matA W 1 0) v * (matA U_σ 0 1) v +
        (matA W 1 1) v * ((matA U_σ 1 1) v - 1) + ((matA W 1 1) v - 1) := by
      change ((matA W * matA U_σ) 1 1) v - 1 = _; rw [Matrix.mul_apply, Fin.sum_univ_two]; simp; ring
    refine ⟨?_, ?_⟩
    · rw [hk_eq_v]; exact (Valuation.map_add _ _ _).trans (max_le
        (by rw [map_mul]; exact (mul_le_mul' hW_mod.1 (hU1 0 0)).trans (by simp [t]))
        (by rw [map_mul]; exact (mul_le_mul' (hW_val 1 1) hU10).trans (by simp)))
    · rw [hk_11_v]; refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le
        (by rw [map_mul]; exact (mul_le_mul' hW_mod.1 (hU1 0 1)).trans (by simp [t]))
        (by rw [map_mul]; exact (mul_le_mul' (hW_val 1 1) hU11).trans (by simp)))) hW_mod.2)
  refine ⟨u_away, k_full, hu_int, hu_p, hu_c, mem_level1_iff.mpr ⟨
    fun i j ↦ mem_integralAdeles.mpr fun v ↦ if hvN : (N_extra : 𝓞 F) ∈ v.asIdeal then (hk_int_in hvN).1 i j else (hk_int_out hvN).1 i j,
    fun i j ↦ mem_integralAdeles.mpr fun v ↦ if hvN : (N_extra : 𝓞 F) ∈ v.asIdeal then (hk_int_in hvN).2 i j else (hk_int_out hvN).2 i j,
    mem_completedIdeal_of_valued_le _ (fun v hv ↦ (hk_mod v hv).1),
    mem_completedIdeal_of_valued_le _ (fun v hv ↦ (hk_mod v hv).2)⟩, hk_eq⟩

end CuspK1Conj

end Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
