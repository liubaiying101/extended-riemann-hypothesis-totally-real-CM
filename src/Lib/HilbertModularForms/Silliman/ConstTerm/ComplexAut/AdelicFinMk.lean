module

public import Lib.HilbertModularForms.Geometry.Engine.ComplexAnalyticCuspBridge
public import Lib.HilbertModularForms.Interface.CuspLabels
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.AdelicConjHelpers
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs

/-!
# Piecewise Finite-Adele & `GL₂(𝔸ᶠ)` Constructions (`AdelicFinMk`)

Provides:
- `mkFinAdele`: finite adele supported at `S : Finset (HeightOneSpectrum (𝓞 F))` with constant
  global value outside `S`.
- `mkFinGL2`: `GL₂(𝔸ᶠ)` matrix supported on `S` (`1` outside `S`).
- `adjust_at_coprime_infty`: for coprime ideals `𝔠, 𝔫`, moves any `g : GL₂(𝔸ᶠ)` into
  `cuspInftyPred 𝔠 𝔠 (g * w)` via some `w ∈ K1 𝔫`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut

section AdelicFinMk

variable {F : Type} [Field F] [NumberField F]

/-- Build an element of `𝔸ᶠ[𝓞 F, F]` matching `val v` on `v ∈ S` and `dval` outside `S`. -/
def mkFinAdele (S : Finset (HeightOneSpectrum (𝓞 F)))
    (val : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F) (dval : F)
    (h_int : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      algebraMap F (v.adicCompletion F) dval ∈ v.adicCompletionIntegers F) :
    𝔸ᶠ[𝓞 F, F] :=
  ⟨fun v ↦ if v ∈ S then val v else algebraMap F (v.adicCompletion F) dval,
    Filter.eventually_cofinite.mpr <| S.finite_toSet.subset fun v hv ↦ by
      by_contra hns
      have hns' : v ∉ S := hns
      exact hv (by simp [hns', h_int v hns'])⟩

@[simp] lemma mkFinAdele_apply_mem (S : Finset (HeightOneSpectrum (𝓞 F)))
    (val : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F) (dval : F)
    (h_int : ∀ v ∉ S, algebraMap F (v.adicCompletion F) dval ∈ v.adicCompletionIntegers F)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ S) :
    (mkFinAdele S val dval h_int : 𝔸ᶠ[𝓞 F, F]) v = val v := by
  change (if v ∈ S then val v else _) = _; simp [hv]

@[simp] lemma mkFinAdele_apply_notMem (S : Finset (HeightOneSpectrum (𝓞 F)))
    (val : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F) (dval : F)
    (h_int : ∀ v ∉ S, algebraMap F (v.adicCompletion F) dval ∈ v.adicCompletionIntegers F)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) :
    (mkFinAdele S val dval h_int : 𝔸ᶠ[𝓞 F, F]) v = algebraMap F (v.adicCompletion F) dval := by
  change (if v ∈ S then val v else _) = _; simp [hv]

lemma algebraMap_finTwo_id_mem_int (v : HeightOneSpectrum (𝓞 F)) (i j : Fin 2) :
    algebraMap F (v.adicCompletion F) (if i = j then (1 : F) else 0) ∈ v.adicCompletionIntegers F := by
  by_cases hij : i = j
  · simp [hij, one_mem]
  · simp [hij, zero_mem]

/-- Build a matrix in `GL₂(𝔸ᶠ)` supported on `S` (`1` outside `S`). -/
def mkFinGL2 (S : Finset (HeightOneSpectrum (𝓞 F)))
    (M Minv : ∀ v : HeightOneSpectrum (𝓞 F), Matrix (Fin 2) (Fin 2) (v.adicCompletion F))
    (hLR : ∀ v ∈ S, M v * Minv v = 1) (hRL : ∀ v ∈ S, Minv v * M v = 1) :
    GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
  let d (i j : Fin 2) : F := if i = j then 1 else 0
  let hd (i j : Fin 2) (v : HeightOneSpectrum (𝓞 F)) (_ : v ∉ S) := algebraMap_finTwo_id_mem_int v i j
  let A : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
    Matrix.of fun i j ↦ mkFinAdele S (fun v ↦ M v i j) (d i j) (hd i j)
  let Ai : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
    Matrix.of fun i j ↦ mkFinAdele S (fun v ↦ Minv v i j) (d i j) (hd i j)
  ⟨A, Ai,
    Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun v ↦ by
       simp only [A, Ai, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
         FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply]
       by_cases hv : v ∈ S
       · simp only [mkFinAdele_apply_mem _ _ _ _ hv]
         have h := congrFun (congrFun (hLR v hv) i) j
         by_cases hij : i = j <;>
           simpa [hij, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using h
       · simp only [mkFinAdele_apply_notMem _ _ _ _ hv, d]
         fin_cases i <;> fin_cases j <;> simp,
    Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun v ↦ by
       simp only [A, Ai, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
         FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply]
       by_cases hv : v ∈ S
       · simp only [mkFinAdele_apply_mem _ _ _ _ hv]
         have h := congrFun (congrFun (hRL v hv) i) j
         by_cases hij : i = j <;>
           simpa [hij, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using h
       · simp only [mkFinAdele_apply_notMem _ _ _ _ hv, d]
         fin_cases i <;> fin_cases j <;> simp⟩

lemma mkFinGL2_apply_mem (S : Finset (HeightOneSpectrum (𝓞 F)))
    (M Minv : ∀ v, Matrix (Fin 2) (Fin 2) (v.adicCompletion F))
    (hLR : ∀ v ∈ S, M v * Minv v = 1) (hRL : ∀ v ∈ S, Minv v * M v = 1)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ S) (i j : Fin 2) :
    ((mkFinGL2 S M Minv hLR hRL : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v = M v i j := by
  change (mkFinAdele S (fun v ↦ M v i j) (if i = j then (1 : F) else 0)
    (fun v _ ↦ algebraMap_finTwo_id_mem_int v i j) : 𝔸ᶠ[𝓞 F, F]) v = M v i j
  exact mkFinAdele_apply_mem _ _ _ _ hv

lemma mkFinGL2_apply_notMem (S : Finset (HeightOneSpectrum (𝓞 F)))
    (M Minv : ∀ v, Matrix (Fin 2) (Fin 2) (v.adicCompletion F))
    (hLR : ∀ v ∈ S, M v * Minv v = 1) (hRL : ∀ v ∈ S, Minv v * M v = 1)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) (i j : Fin 2) :
    ((mkFinGL2 S M Minv hLR hRL : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v =
      if i = j then 1 else 0 := by
  have h := mkFinAdele_apply_notMem S (fun v ↦ M v i j) (if i = j then (1 : F) else 0)
    (fun v _ ↦ algebraMap_finTwo_id_mem_int v i j) hv
  simpa [mkFinGL2] using (by rw [h]; split_ifs <;> simp)

lemma mkFinGL2_inv_apply_mem (S : Finset (HeightOneSpectrum (𝓞 F)))
    (M Minv : ∀ v, Matrix (Fin 2) (Fin 2) (v.adicCompletion F))
    (hLR : ∀ v ∈ S, M v * Minv v = 1) (hRL : ∀ v ∈ S, Minv v * M v = 1)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ S) (i j : Fin 2) :
    (((↑(mkFinGL2 S M Minv hLR hRL)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v = Minv v i j := by
  change (mkFinAdele S (fun v ↦ Minv v i j) (if i = j then (1 : F) else 0)
    (fun v _ ↦ algebraMap_finTwo_id_mem_int v i j) : 𝔸ᶠ[𝓞 F, F]) v = Minv v i j
  exact mkFinAdele_apply_mem _ _ _ _ hv

lemma mkFinGL2_inv_apply_notMem (S : Finset (HeightOneSpectrum (𝓞 F)))
    (M Minv : ∀ v, Matrix (Fin 2) (Fin 2) (v.adicCompletion F))
    (hLR : ∀ v ∈ S, M v * Minv v = 1) (hRL : ∀ v ∈ S, Minv v * M v = 1)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) (i j : Fin 2) :
    (((↑(mkFinGL2 S M Minv hLR hRL)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v = if i = j then 1 else 0 := by
  have h := mkFinAdele_apply_notMem S (fun v ↦ Minv v i j) (if i = j then (1 : F) else 0)
    (fun v _ ↦ algebraMap_finTwo_id_mem_int v i j) hv
  simpa [mkFinGL2] using (by rw [h]; split_ifs <;> simp)

/-- Move `g : GL₂(𝔸ᶠ)` into `cuspInftyPred 𝔠 𝔠 (g * w)` via `w ∈ K1 𝔫` when `IsCoprime 𝔠 𝔫`. -/
theorem adjust_at_coprime_infty {𝔠 𝔫 : (Ideal (𝓞 F))⁰} (hcop : IsCoprime 𝔠.1 𝔫.1)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    ∃ w ∈ K1 𝔫, cuspInftyPred 𝔠 𝔠 (g * w) := by
  let S := (narrowRayModulus 𝔠).support
  let x (v : HeightOneSpectrum (𝓞 F)) := invCol g 0 v
  let y (v : HeightOneSpectrum (𝓞 F)) := invCol g 1 v
  let M (v : HeightOneSpectrum (𝓞 F)) : Matrix (Fin 2) (Fin 2) (v.adicCompletion F) :=
    if Valued.v (y v) ≤ Valued.v (x v) then
      if x v = 0 then 1 else !![1, 0; y v / x v, 1]
    else !![x v / y v, -1; 1, 0]
  let Minv (v : HeightOneSpectrum (𝓞 F)) : Matrix (Fin 2) (Fin 2) (v.adicCompletion F) :=
    if Valued.v (y v) ≤ Valued.v (x v) then
      if x v = 0 then 1 else !![1, 0; -(y v / x v), 1]
    else !![0, 1; -1, x v / y v]
  have hxy_ne (v : HeightOneSpectrum (𝓞 F)) : ¬ (x v = 0 ∧ y v = 0) := by
    rintro ⟨hx0, hy0⟩
    have hdet0 : ((g⁻¹.det : 𝔸ᶠ[𝓞 F, F]) v) = 0 := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      change x v * _ - _ * y v = 0; simp [hx0, hy0]
    exact coe_units_apply_ne_zero g⁻¹.det v hdet0
  have hLR (v : HeightOneSpectrum (𝓞 F)) (_hv : v ∈ S) : M v * Minv v = 1 := by
    dsimp only [M, Minv]; split_ifs
    · simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hRL (v : HeightOneSpectrum (𝓞 F)) (_hv : v ∈ S) : Minv v * M v = 1 := by
    dsimp only [M, Minv]; split_ifs
    · simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  let w : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := mkFinGL2 S M Minv hLR hRL
  have hy_pos_of_gt : ∀ {v}, ¬ Valued.v (y v) ≤ Valued.v (x v) → 0 < Valued.v (y v) := fun {v} hle ↦
    (Valued.v).pos_iff.mpr fun h0 ↦ hle (by rw [h0, map_zero]; exact zero_le)
  have hM_int (v : HeightOneSpectrum (𝓞 F)) (i j : Fin 2) :
      M v i j ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    dsimp only [M]; split_ifs with hle hx0
    · fin_cases i <;> fin_cases j <;> simp
    · fin_cases i <;> fin_cases j <;> simp [map_div₀]
      rwa [div_le_one₀ ((Valued.v).pos_iff.mpr hx0)]
    · fin_cases i <;> fin_cases j <;> simp [map_div₀]
      exact (div_le_one₀ (hy_pos_of_gt hle)).mpr (not_le.mp hle).le
  have hMi_int (v : HeightOneSpectrum (𝓞 F)) (i j : Fin 2) :
      Minv v i j ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    dsimp only [Minv]; split_ifs with hle hx0
    · fin_cases i <;> fin_cases j <;> simp
    · fin_cases i <;> fin_cases j <;> simp [map_div₀]
      rwa [div_le_one₀ ((Valued.v).pos_iff.mpr hx0)]
    · fin_cases i <;> fin_cases j <;> simp [map_div₀]
      exact (div_le_one₀ (hy_pos_of_gt hle)).mpr (not_le.mp hle).le
  have hw_not_S : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → v ∉ S := fun v hvn hvS ↦ by
    have hvc : v.asIdeal ∣ 𝔠.1 := (Modulus.mem_support_iff _ v).mp hvS
    have htop : (⊤ : Ideal (𝓞 F)) ≤ v.asIdeal :=
      Ideal.isCoprime_iff_sup_eq.mp hcop ▸ sup_le (Ideal.le_of_dvd hvc) (Ideal.le_of_dvd hvn)
    exact v.isPrime.ne_top (top_le_iff.mp htop)
  refine ⟨w, ?_, fun v ↦ ?_⟩
  · rw [mem_level1_iff]
    have hw_int : ∀ i j, ((w : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) ∈ integralAdeles (𝓞 F) F :=
      fun i j ↦ mem_integralAdeles.mpr fun v ↦ by
        by_cases hv : v ∈ S
        · rw [mkFinGL2_apply_mem _ _ _ _ _ hv]; exact hM_int v i j
        · rw [mkFinGL2_apply_notMem _ _ _ _ _ hv]; split_ifs <;> [exact one_mem _; exact zero_mem _]
    have hwi_int : ∀ i j, ((↑w⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) ∈ integralAdeles (𝓞 F) F :=
      fun i j ↦ mem_integralAdeles.mpr fun v ↦ by
        by_cases hv : v ∈ S
        · rw [mkFinGL2_inv_apply_mem _ _ _ _ _ hv]; exact hMi_int v i j
        · rw [mkFinGL2_inv_apply_notMem _ _ _ _ _ hv]; split_ifs <;> [exact one_mem _; exact zero_mem _]
    refine ⟨hw_int, hwi_int, ?_, ?_⟩ <;>
      refine mem_completedIdeal_of_valued_le _ fun v hv ↦ ?_ <;>
      have hns := hw_not_S v hv
    · change Valued.v (((w : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v) ≤ _
      rw [mkFinGL2_apply_notMem _ _ _ _ _ hns]; simp
    · change Valued.v (((w : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1) v - (1 : 𝔸ᶠ[𝓞 F, F]) v) ≤ _
      rw [mkFinGL2_apply_notMem _ _ _ _ _ hns]; simp
  · by_cases hv : v ∈ S
    · have hinv_col : invCol (g * w) 1 v = 0 := by
        have hm : (↑(g * w)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
            (↑w⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
          rw [mul_inv_rev]; rfl
        change (((↑(g * w)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v) = 0
        rw [hm, Matrix.mul_apply, Fin.sum_univ_two]
        change (((↑w⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v) * x v +
          (((↑w⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1) v) * y v = 0
        rw [mkFinGL2_inv_apply_mem _ _ _ _ _ hv 1 0, mkFinGL2_inv_apply_mem _ _ _ _ _ hv 1 1]
        dsimp only [Minv]; split_ifs with hle hx0
        · exfalso; refine hxy_ne v ⟨hx0, (Valued.v).zero_iff.mp (le_antisymm ?_ zero_le)⟩
          simpa [hx0] using hle
        · simp [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hx0]
        · have hy0 : y v ≠ 0 := ((Valued.v).pos_iff.mp (hy_pos_of_gt hle))
          simp [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hy0]
      change Valued.v (invCol (g * w) 1 v) ≤ _
      rw [hinv_col, map_zero]; exact zero_le
    · have hexp : (narrowRayModulus 𝔠).exponent v = 0 := Nat.eq_zero_of_not_pos fun hpos ↦ hv <|
        (Modulus.mem_support_iff _ v).mpr <|
          ((dvd_pow_self v.asIdeal hpos.ne').trans
            ((narrowRayModulus 𝔠).pow_exponent_dvd_finitePart v)).trans (by simp)
      change Valued.v (invCol (g * w) 1 v) ≤ _
      simp only [hexp, min_self, Nat.cast_zero, neg_zero, WithZero.exp_zero, one_mul]
      exact le_max_right _ _

end AdelicFinMk

end Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
