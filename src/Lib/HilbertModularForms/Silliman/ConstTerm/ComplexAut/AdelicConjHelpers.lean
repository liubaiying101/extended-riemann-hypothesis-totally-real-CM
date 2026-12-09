module

public import Lib.HilbertModularForms.Analytic.Forms
public import Lib.HilbertModularForms.Geometry.Engine.ComplexAnalyticCuspBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.GeneralABruhatMod
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Adelic `K₁(𝔫)` Conjugation & Matrix Integrality Helpers (`AdelicConjHelpers`)

Shared helpers for `DiamondAdelicConj` and `ConstTermAutC`:
- Clearing denominators of fractional ideals by positive naturals (`exists_pos_nat_clear_frac`,
  `mem_adicInt_of_clear`).
- Cofiniteness of places where a `GL₂(𝔸ᶠ)` matrix or its inverse is non-integral
  (`gl2_finite_nonInt_places`).
- Conjugation of `u ∈ K1 𝔫` by `diag(1, c_σ)` at places coprime to `c_σ` (`conj_diag_K1_at_place`).
- Entry integrality of `A_σ` and `A_σ⁻¹` via `E12`/`E21`/`u_bez` (`E12_E21_conjDiagCσ_adicInt`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut

section AdelicConjHelpers

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
lemma not_mem_ideal_of_dvd {a b : ℕ} {v : HeightOneSpectrum (𝓞 F)} (hab : a ∣ b)
    (hb : (b : 𝓞 F) ∉ v.asIdeal) : (a : 𝓞 F) ∉ v.asIdeal := fun ha ↦ hb <| by
  obtain ⟨k, rfl⟩ := hab
  push_cast
  exact v.asIdeal.mul_mem_right _ ha

lemma nat_not_mem_of_coprime {c N : ℕ} (hcop : Nat.Coprime c N)
    {v : HeightOneSpectrum (𝓞 F)} (hNv : (N : 𝓞 F) ∈ v.asIdeal) :
    (c : 𝓞 F) ∉ v.asIdeal := fun hc ↦ by
  have hbez := Nat.gcd_eq_gcd_ab c N
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have h1 : (1 : 𝓞 F) = ((Nat.gcdA c N : ℤ) : 𝓞 F) * (c : 𝓞 F) +
      ((Nat.gcdB c N : ℤ) : 𝓞 F) * (N : 𝓞 F) := by
    exact_mod_cast (show (1 : ℤ) = Nat.gcdA c N * (c : ℤ) + Nat.gcdB c N * (N : ℤ) by linarith)
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
    (h1 ▸ v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hc) (v.asIdeal.mul_mem_left _ hNv)))

lemma nat_val_eq_one_of_not_mem {m : ℕ} (_hm0 : m ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (hm : (m : 𝓞 F) ∉ v.asIdeal) :
    Valued.v (algebraMap F (v.adicCompletion F) (m : F)) = 1 :=
  (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (m : F)).trans <| by
    rw [show (m : F) = algebraMap (𝓞 F) F (m : 𝓞 F) by simp]
    exact le_antisymm (v.valuation_le_one (K := F) (m : 𝓞 F))
      (not_lt.mp ((v.valuation_lt_one_iff_mem (m : 𝓞 F)).not.mpr hm))

lemma exists_pos_nat_clear_frac (I : FractionalIdeal (𝓞 F)⁰ F) :
    ∃ D : ℕ, 0 < D ∧ ∀ x ∈ I, (D : F) * x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨d, hd0, hd⟩ := I.isFractional
  let dI : (Ideal (𝓞 F))⁰ :=
    ⟨Ideal.span {d}, mem_nonZeroDivisors_of_ne_zero (by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact nonZeroDivisors.ne_zero hd0)⟩
  let D : ℕ := Ideal.absNorm dI.1
  have hD_pos : 0 < D := Ideal.absNorm_pos_of_nonZeroDivisors dI
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem dI.1)
  refine ⟨D, hD_pos, fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := hd x hx
  have hDx : (D : F) * x = algebraMap (𝓞 F) F (t * y) := by
    have hDF : (D : F) = (t : F) * (d : F) := by
      have : (D : 𝓞 F) = d * t := ht
      have h' : (D : F) = (d : F) * (t : F) := by exact_mod_cast this
      rw [h', mul_comm]
    rw [Algebra.smul_def] at hy
    rw [hDF, mul_assoc, ← hy]; push_cast; ring
  rw [← FractionalIdeal.coeIdeal_top, FractionalIdeal.mem_coeIdeal]
  exact ⟨t * y, trivial, hDx.symm⟩

lemma mem_adicInt_of_clear {v : HeightOneSpectrum (𝓞 F)} {m : ℕ} (hm0 : m ≠ 0) {x : F}
    (hx : (m : F) * x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) (hmv : (m : 𝓞 F) ∉ v.asIdeal) :
    algebraMap F (v.adicCompletion F) x ∈ v.adicCompletionIntegers F := by
  rw [← FractionalIdeal.coeIdeal_top, FractionalIdeal.mem_coeIdeal] at hx
  obtain ⟨y, -, hy⟩ := hx
  have hmF : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hxy : x = (y : F) / (m : F) := by
    rw [eq_div_iff hmF, mul_comm]; exact hy.symm
  rw [hxy, HeightOneSpectrum.mem_adicCompletionIntegers, map_div₀]
  have hy_le : Valued.v (algebraMap F (v.adicCompletion F) (y : F)) ≤ 1 :=
    (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (algebraMap (𝓞 F) F y)).trans_le
      (v.valuation_le_one (K := F) y)
  have hm_eq : Valued.v (m : v.adicCompletion F) = 1 := by
    simpa using nat_val_eq_one_of_not_mem hm0 hmv
  simpa [hm_eq] using hy_le

lemma gl2_finite_nonInt_places (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    {v : HeightOneSpectrum (𝓞 F) | ¬ (
      (∀ i j, ((g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v ∈ v.adicCompletionIntegers F) ∧
      (∀ i j, ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v ∈ v.adicCompletionIntegers F))}.Finite := by
  let S := (Finset.univ : Finset (Fin 2 × Fin 2)).biUnion fun p ↦
    ((g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) p.1 p.2).cofinite_mem_adicCompletionIntegers.toFinset ∪
    ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) p.1 p.2).cofinite_mem_adicCompletionIntegers.toFinset
  refine (Finset.finite_toSet S).subset fun v hv ↦ ?_
  by_contra hvS
  apply hv
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    · have hnot : v ∉ ((g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j).cofinite_mem_adicCompletionIntegers.toFinset ∪
          ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j).cofinite_mem_adicCompletionIntegers.toFinset :=
        fun hmem ↦ hvS (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hmem⟩))
      first
      | exact not_not.mp fun h ↦ hnot (Finset.mem_union_left _ (Set.Finite.mem_toFinset _ |>.mpr h))
      | exact not_not.mp fun h ↦ hnot (Finset.mem_union_right _ (Set.Finite.mem_toFinset _ |>.mpr h))

lemma mat_mul_mem_adicInt {v : HeightOneSpectrum (𝓞 F)} {M₁ M₂ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (h1 : ∀ i j, (M₁ i j) v ∈ v.adicCompletionIntegers F)
    (h2 : ∀ i j, (M₂ i j) v ∈ v.adicCompletionIntegers F) :
    ∀ i j, ((M₁ * M₂) i j) v ∈ v.adicCompletionIntegers F := fun i j ↦ by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact add_mem (mul_mem (h1 i 0) (h2 0 j)) (mul_mem (h1 i 1) (h2 1 j))

lemma mem_completedIdeal_of_valued_le {𝔫 : (Ideal (𝓞 F))⁰} (y : integralAdeles (𝓞 F) F)
    (hy : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 →
      Valued.v ((y : 𝔸ᶠ[𝓞 F, F]) v) ≤ WithZero.exp (-((narrowRayModulus 𝔫).exponent v : ℤ))) :
    y ∈ completedIdeal F 𝔫.1 := by
  have h𝔫0 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫0]
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔫)
  rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]
  intro v; rw [FiniteAdeleRing.mul_apply]
  by_cases hv : v.asIdeal ∣ 𝔫.1
  · have hord : adicOrd t v = ((narrowRayModulus 𝔫).exponent v : ℤ) := by
      rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0,
        FractionalIdeal.count_coeIdeal F v (nonZeroDivisors.ne_zero 𝔫.2),
        Modulus.exponent_def, narrowRayModulus_finitePart]
    rw [adicOrd_def] at hord
    have hv0 : Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v) ≠ 0 :=
      (Valued.v).zero_iff.not.mpr (coe_units_apply_ne_zero t v)
    have ht_val : Valued.v (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) =
        WithZero.exp ((narrowRayModulus 𝔫).exponent v : ℤ) := by
      rw [valued_coe_units_inv_apply, ← WithZero.exp_log hv0, ← WithZero.exp_neg, hord]
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, ht_val]
    exact (mul_le_mul' le_rfl (hy v hv)).trans_eq
      (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])
  · have hord : adicOrd t v = 0 := by
      rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0]
      exact (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero 𝔫.2)).mpr hv
    have htv : Valued.v (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) ≤ 1 := by
      rw [valued_coe_units_inv_apply, adicOrd_eq_zero_iff.mp hord, inv_one]
    exact mul_mem ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr htv)
      (mem_integralAdeles.mp (Subtype.prop y) v)

lemma conj_diag_K1_at_place {𝔫 : (Ideal (𝓞 F))⁰} {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hu : u ∈ K1 𝔫) {c_σ : ℕ} (hc_pos : 0 < c_σ)
    {v : HeightOneSpectrum (𝓞 F)}
    (hc_val : Valued.v (algebraMap F (v.adicCompletion F) (c_σ : F)) = 1) :
    let d : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
      diagGL 1 (unitEmbedding (𝓞 F) F (Units.mk0 (c_σ : F) (Nat.cast_ne_zero.mpr hc_pos.ne')))
    let uσ := d⁻¹ * u * d
    (∀ i j, Valued.v (((uσ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v) ≤ 1) ∧
    (∀ i j, Valued.v (((↑uσ⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v) ≤ 1) ∧
    (v.asIdeal ∣ 𝔫.1 →
      Valued.v (((uσ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v) ≤
        WithZero.exp (-((narrowRayModulus 𝔫).exponent v : ℤ)) ∧
      Valued.v ((((uσ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1) v) - 1) ≤
        WithZero.exp (-((narrowRayModulus 𝔫).exponent v : ℤ))) := by
  intro d uσ
  have hcF : (c_σ : F) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  have hc_val' : Valued.v (c_σ : v.adicCompletion F) = 1 := by simpa using hc_val
  have hc_inv_val' : Valued.v ((c_σ : v.adicCompletion F)⁻¹) = 1 := by
    rw [map_inv₀, hc_val', inv_one]
  have hd_inv : d⁻¹ = diagGL 1 (unitEmbedding (𝓞 F) F (Units.mk0 (c_σ : F) hcF)⁻¹) := by
    apply inv_eq_of_mul_eq_one_right
    dsimp only [d]; rw [diagGL, diagGL, ← map_mul]
    convert map_one (TauCeti.diagGL (k := 𝔸ᶠ[𝓞 F, F]) (ι := Fin 2))
    ext i; fin_cases i <;> simp
  have hconj_entry (w : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (hw : w ∈ K1 𝔫) (i j : Fin 2) :
      Valued.v ((((d⁻¹ * w * d : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v) ≤ 1 := by
    obtain ⟨hw_int, -⟩ := mem_level1_iff.mp hw
    have hwv (r s : Fin 2) : Valued.v (((w : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) r s) v) ≤ 1 :=
      (HeightOneSpectrum.mem_adicCompletionIntegers _ _ v).mp (mem_integralAdeles.mp (hw_int r s) v)
    fin_cases i <;> fin_cases j <;>
      · rw [Units.val_mul, Units.val_mul, hd_inv]
        simp [d, diagGL, Matrix.mul_apply, Fin.sum_univ_two,
          unitEmbedding_apply, map_mul, hc_val', hc_inv_val', hwv]
  have hinv_eq : uσ⁻¹ = d⁻¹ * u⁻¹ * d := by dsimp only [uσ]; group
  refine ⟨fun i j ↦ hconj_entry u hu i j, fun i j ↦ hinv_eq ▸ hconj_entry u⁻¹ (inv_mem hu) i j,
    fun hv ↦ ?_⟩
  obtain ⟨hu_int, _, hu10, hu11⟩ := mem_level1_iff.mp hu
  have h10_eq : (((uσ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v) =
      (algebraMap F (v.adicCompletion F) (c_σ : F))⁻¹ *
        ((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v := by
    dsimp only [uσ]
    rw [Units.val_mul, Units.val_mul, hd_inv]
    simp [d, diagGL, Matrix.mul_apply, Fin.sum_univ_two, unitEmbedding_apply]
  have h11_eq : (((uσ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1) v) =
      ((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1) v := by
    dsimp only [uσ]
    rw [Units.val_mul, Units.val_mul, hd_inv]
    simp [d, diagGL, Matrix.mul_apply, Fin.sum_univ_two, unitEmbedding_apply]
    have hc_comp_ne : (c_σ : v.adicCompletion F) ≠ 0 := by
      rw [← map_natCast (algebraMap F (v.adicCompletion F)), map_ne_zero]; exact hcF
    rw [mul_comm _ (c_σ : v.adicCompletion F), ← mul_assoc, mul_inv_cancel₀ hc_comp_ne, one_mul]
  constructor
  · rw [h10_eq, map_mul, map_inv₀, hc_val, inv_one, one_mul]
    exact valued_le_of_mem_completedIdeal
      (Ideal.le_of_dvd ((narrowRayModulus 𝔫).pow_exponent_dvd_finitePart v)) hu10
  · rw [h11_eq]
    exact valued_le_of_mem_completedIdeal
      (Ideal.le_of_dvd ((narrowRayModulus 𝔫).pow_exponent_dvd_finitePart v)) hu11

lemma conjDiagCσ_E12_E21_mem_adicInt {v : HeightOneSpectrum (𝓞 F)} {A : GL (Fin 2) F}
    {s r : F} {c_σ : ℕ} (hc0 : c_σ ≠ 0) (u_bez : ℤ)
    (hs_int : algebraMap F (v.adicCompletion F) s ∈ v.adicCompletionIntegers F)
    (hr_int : algebraMap F (v.adicCompletion F) r ∈ v.adicCompletionIntegers F)
    (hA_int : ∀ i j, algebraMap F (v.adicCompletion F)
      ((A : Matrix (Fin 2) (Fin 2) F) i j) ∈ v.adicCompletionIntegers F)
    (hAi_int : ∀ i j, algebraMap F (v.adicCompletion F)
      ((↑A⁻¹ : Matrix (Fin 2) (Fin 2) F) i j) ∈ v.adicCompletionIntegers F)
    (hu_bez : ((E21 r * (E12 s * A) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 =
      (c_σ : F) * ((u_bez : F) * ((E12 s * A : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0)) :
    let A_σ := conjDiagCσ c_σ hc0 (E21 r * (E12 s * A))
    (∀ i j, algebraMap F (v.adicCompletion F)
      ((A_σ : Matrix (Fin 2) (Fin 2) F) i j) ∈ v.adicCompletionIntegers F) ∧
    (∀ i j, algebraMap F (v.adicCompletion F)
      ((↑A_σ⁻¹ : Matrix (Fin 2) (Fin 2) F) i j) ∈ v.adicCompletionIntegers F) := by
  intro A_σ
  have hcF : (c_σ : F) ≠ 0 := Nat.cast_ne_zero.mpr hc0
  have hInt_map_int (z : ℤ) : algebraMap F (v.adicCompletion F) (z : F) ∈ v.adicCompletionIntegers F :=
    (HeightOneSpectrum.mem_adicCompletionIntegers _ _ v).mpr <|
      (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (algebraMap (𝓞 F) F (z : 𝓞 F))).trans_le
        (v.valuation_le_one (K := F) (z : 𝓞 F))
  have hA0_int (i j : Fin 2) : algebraMap F (v.adicCompletion F)
      (((E12 s * A : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j) ∈ v.adicCompletionIntegers F := by
    change algebraMap F (v.adicCompletion F)
      (((E12 s : Matrix (Fin 2) (Fin 2) F) * (A : Matrix (Fin 2) (Fin 2) F)) i j) ∈ v.adicCompletionIntegers F
    simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
    fin_cases i <;> fin_cases j <;> simp [E12_coe]
    · exact add_mem (hA_int 0 0) (mul_mem hs_int (hA_int 1 0))
    · exact add_mem (hA_int 0 1) (mul_mem hs_int (hA_int 1 1))
    · exact hA_int 1 0
    · exact hA_int 1 1
  have hA1_int (i j : Fin 2) : algebraMap F (v.adicCompletion F)
      (((E21 r * (E12 s * A) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j) ∈
        v.adicCompletionIntegers F := by
    change algebraMap F (v.adicCompletion F)
      (((E21 r : Matrix (Fin 2) (Fin 2) F) * ((E12 s * A : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) i j) ∈
        v.adicCompletionIntegers F
    simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
    fin_cases i <;> fin_cases j <;> simp [E21_coe]
    · exact hA0_int 0 0
    · exact hA0_int 0 1
    · exact add_mem (mul_mem hr_int (hA0_int 0 0)) (hA0_int 1 0)
    · exact add_mem (mul_mem hr_int (hA0_int 0 1)) (hA0_int 1 1)
  have hAσ_int (i j : Fin 2) : algebraMap F (v.adicCompletion F)
      ((A_σ : Matrix (Fin 2) (Fin 2) F) i j) ∈ v.adicCompletionIntegers F := by
    obtain ⟨e00, e01, e10, e11⟩ := conjDiagCσ_entry c_σ hc0 (E21 r * (E12 s * A))
    fin_cases i <;> fin_cases j <;> dsimp
    · rw [e00]; exact hA1_int 0 0
    · rw [e01, map_mul]; exact mul_mem (by exact_mod_cast hInt_map_int (c_σ : ℤ)) (hA1_int 0 1)
    · rw [e10, hu_bez, ← mul_assoc, inv_mul_cancel₀ hcF, one_mul, map_mul]
      exact mul_mem (hInt_map_int u_bez) (hA0_int 1 0)
    · rw [e11]; exact hA1_int 1 1
  have hdet_inv_int : algebraMap F (v.adicCompletion F) (A_σ.det : F)⁻¹ ∈ v.adicCompletionIntegers F := by
    have hdeq : (A_σ.det : F)⁻¹ = (↑A⁻¹ : Matrix (Fin 2) (Fin 2) F).det := by
      change (A_σ.det : F)⁻¹ = ((A⁻¹).det : F)
      rw [map_inv, Units.val_inv_eq_inv_val]
      dsimp only [A_σ]
      rw [conjDiagCσ_det, map_mul, map_mul]
      have h12 : (E12 s).det = 1 := Units.ext <| by simp [E12_coe, Matrix.det_fin_two]
      have h21 : (E21 r).det = 1 := Units.ext <| by simp [E21_coe, Matrix.det_fin_two]
      rw [h12, h21, one_mul, one_mul]
    rw [hdeq, Matrix.det_fin_two, map_sub, map_mul, map_mul]
    exact sub_mem (mul_mem (hAi_int 0 0) (hAi_int 1 1)) (mul_mem (hAi_int 0 1) (hAi_int 1 0))
  refine ⟨hAσ_int, fun i j ↦ ?_⟩
  let B : Matrix (Fin 2) (Fin 2) F := (A_σ.det : F)⁻¹ • !![(A_σ : Matrix (Fin 2) (Fin 2) F) 1 1,
      -(A_σ : Matrix (Fin 2) (Fin 2) F) 0 1;
      -(A_σ : Matrix (Fin 2) (Fin 2) F) 1 0,
      (A_σ : Matrix (Fin 2) (Fin 2) F) 0 0]
  have hinv_mat : ((↑(A_σ⁻¹) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = B := by
    have hdet : (A_σ : Matrix (Fin 2) (Fin 2) F) 0 0 * (A_σ : Matrix (Fin 2) (Fin 2) F) 1 1 -
        (A_σ : Matrix (Fin 2) (Fin 2) F) 0 1 * (A_σ : Matrix (Fin 2) (Fin 2) F) 1 0 =
        (A_σ : Matrix (Fin 2) (Fin 2) F).det :=
      (Matrix.det_fin_two _).symm
    have hdet_ne : (A_σ : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by
      simpa [Matrix.GeneralLinearGroup.val_det_apply] using A_σ.det.ne_zero
    have hBA : B * (A_σ : Matrix (Fin 2) (Fin 2) F) = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [B, Matrix.mul_apply, Fin.sum_univ_two]
      · rw [show (A_σ : Matrix (Fin 2) (Fin 2) F).det⁻¹ * (A_σ : Matrix (Fin 2) (Fin 2) F) 1 1 *
              (A_σ : Matrix (Fin 2) (Fin 2) F) 0 0 +
            -((A_σ : Matrix (Fin 2) (Fin 2) F).det⁻¹ * (A_σ : Matrix (Fin 2) (Fin 2) F) 0 1 *
              (A_σ : Matrix (Fin 2) (Fin 2) F) 1 0) =
            (A_σ : Matrix (Fin 2) (Fin 2) F).det⁻¹ * ((A_σ : Matrix (Fin 2) (Fin 2) F) 0 0 *
              (A_σ : Matrix (Fin 2) (Fin 2) F) 1 1 -
              (A_σ : Matrix (Fin 2) (Fin 2) F) 0 1 * (A_σ : Matrix (Fin 2) (Fin 2) F) 1 0) by ring,
          hdet, inv_mul_cancel₀ hdet_ne]
      · ring
      · ring
      · rw [show -((A_σ : Matrix (Fin 2) (Fin 2) F).det⁻¹ * (A_σ : Matrix (Fin 2) (Fin 2) F) 1 0 *
              (A_σ : Matrix (Fin 2) (Fin 2) F) 0 1) +
            (A_σ : Matrix (Fin 2) (Fin 2) F).det⁻¹ * (A_σ : Matrix (Fin 2) (Fin 2) F) 0 0 *
              (A_σ : Matrix (Fin 2) (Fin 2) F) 1 1 =
            (A_σ : Matrix (Fin 2) (Fin 2) F).det⁻¹ * ((A_σ : Matrix (Fin 2) (Fin 2) F) 0 0 *
              (A_σ : Matrix (Fin 2) (Fin 2) F) 1 1 -
              (A_σ : Matrix (Fin 2) (Fin 2) F) 0 1 * (A_σ : Matrix (Fin 2) (Fin 2) F) 1 0) by ring,
          hdet, inv_mul_cancel₀ hdet_ne]
    calc ((↑(A_σ⁻¹) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
        = 1 * ((↑(A_σ⁻¹) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := (one_mul _).symm
      _ = (B * (A_σ : Matrix (Fin 2) (Fin 2) F)) * ((↑(A_σ⁻¹) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
          rw [hBA]
      _ = B * ((A_σ : Matrix (Fin 2) (Fin 2) F) * ((↑(A_σ⁻¹) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) :=
          mul_assoc _ _ _
      _ = B := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  rw [hinv_mat]; fin_cases i <;> fin_cases j <;> dsimp
  · simpa [B] using mul_mem hdet_inv_int (hAσ_int 1 1)
  · simpa [B] using mul_mem hdet_inv_int (neg_mem (hAσ_int 0 1))
  · simpa [B] using mul_mem hdet_inv_int (neg_mem (hAσ_int 1 0))
  · simpa [B] using mul_mem hdet_inv_int (hAσ_int 0 0)

end AdelicConjHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
