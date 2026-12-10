module

public import Lib.HilbertModularForms.Interface.CuspLabels
import Lib.HilbertModularForms.FiniteDim.SiegelGeometry
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Iwasawa

/-!
# Adelic normalization weight `adelicConstWeight` and finiteness of `AdelicCusp F 𝔫`

Defines the purely adelic column idele `colIdele` and positive real normalization weight
`adelicConstWeight k g`, proves its `K₁(𝔫)`-invariance and `B⁺(F)`-covariance, and establishes
`finite_adelicCusp : Finite (AdelicCusp F 𝔫)`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-! ### Column idele `colIdele` and adelic normalization weight `adelicConstWeight` -/

theorem max_invCol_ne_zero (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (v : HeightOneSpectrum (𝓞 F)) :
    max (Valued.v (invCol g 0 v)) (Valued.v (invCol g 1 v)) ≠ 0 := by
  intro h0
  have h00 : invCol g 0 v = 0 :=
    (Valued.v).zero_iff.mp (le_antisymm ((le_max_left _ _).trans_eq h0) zero_le)
  have h10 : invCol g 1 v = 0 :=
    (Valued.v).zero_iff.mp (le_antisymm ((le_max_right _ _).trans_eq h0) zero_le)
  have hdet0 : ((↑g⁻¹.det : 𝔸ᶠ[𝓞 F, F]) v) = 0 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    change invCol g 0 v * _ - _ * invCol g 1 v = 0
    simp [h00, h10]
  exact coe_units_apply_ne_zero g⁻¹.det v hdet0

theorem eventually_max_invCol_eq_one (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      max (Valued.v (invCol g 0 v)) (Valued.v (invCol g 1 v)) = 1 := by
  set M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] := ↑g⁻¹
  filter_upwards [(M 0 0).cofinite_mem_adicCompletionIntegers,
    (M 0 1).cofinite_mem_adicCompletionIntegers,
    (M 1 0).cofinite_mem_adicCompletionIntegers,
    (M 1 1).cofinite_mem_adicCompletionIntegers,
    eventually_valued_coe_units_apply_eq_one g⁻¹.det] with v h00 h01 h10 h11 hdet
  rw [HeightOneSpectrum.mem_adicCompletionIntegers] at h00 h01 h10 h11
  have hle : max (Valued.v (invCol g 0 v)) (Valued.v (invCol g 1 v)) ≤ 1 := max_le h00 h10
  have hge : 1 ≤ max (Valued.v (invCol g 0 v)) (Valued.v (invCol g 1 v)) := by
    have hdet_eq : ((↑g⁻¹.det : 𝔸ᶠ[𝓞 F, F]) v) =
        invCol g 0 v * (M 1 1 v) - (M 0 1 v) * invCol g 1 v := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; rfl
    rw [hdet_eq] at hdet
    have h1 := (Valued.v).map_sub (invCol g 0 v * (M 1 1 v)) ((M 0 1 v) * invCol g 1 v)
    rw [hdet] at h1
    refine h1.trans (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_of_le_one_right zero_le h11).trans (le_max_left _ _)
    · rw [map_mul]; exact (mul_le_of_le_one_left zero_le h01).trans (le_max_right _ _)
  exact le_antisymm hle hge

/-- A finite idele whose `v`-adic valuation equals `max (v(invCol g 0 v)) (v(invCol g 1 v))`
at every finite place `v`. -/
def colIdele (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : 𝔸ᶠ[𝓞 F, F]ˣ :=
  open Classical in
  let f : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F :=
    fun v ↦ if Valued.v (invCol g 1 v) ≤ Valued.v (invCol g 0 v) then invCol g 0 v else invCol g 1 v
  have hf_val : ∀ v, Valued.v (f v) = max (Valued.v (invCol g 0 v)) (Valued.v (invCol g 1 v)) := fun v ↦ by
    dsimp only [f]; split_ifs with h
    · exact (max_eq_left h).symm
    · exact (max_eq_right (le_of_not_ge h)).symm
  let b : 𝔸ᶠ[𝓞 F, F] := ⟨f, by
    filter_upwards [eventually_max_invCol_eq_one g] with v hv
    change f v ∈ v.adicCompletionIntegers F
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, hf_val v, hv]⟩
  have hb : IsUnit b := FiniteAdeleRing.isUnit_iff.mpr
    ⟨fun v ↦ (Valued.v).zero_iff.not.mp (by rw [show b v = f v from rfl, hf_val v]; exact max_invCol_ne_zero g v),
     by filter_upwards [eventually_max_invCol_eq_one g] with v hv; rw [show b v = f v from rfl, hf_val v, hv]⟩
  hb.unit

theorem valued_colIdele (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (v : HeightOneSpectrum (𝓞 F)) :
    Valued.v (((colIdele g : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) =
      max (Valued.v (invCol g 0 v)) (Valued.v (invCol g 1 v)) := by
  classical
  have hval : ((colIdele g : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v =
      if Valued.v (invCol g 1 v) ≤ Valued.v (invCol g 0 v) then invCol g 0 v else invCol g 1 v := by
    simp only [colIdele]; rfl
  rw [hval]; split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (le_of_not_ge h)).symm

theorem toFractionalIdeal_eq_of_valued_eq {x y : 𝔸ᶠ[𝓞 F, F]ˣ}
    (h : ∀ v : HeightOneSpectrum (𝓞 F), Valued.v ((x : 𝔸ᶠ[𝓞 F, F]) v) = Valued.v ((y : 𝔸ᶠ[𝓞 F, F]) v)) :
    toFractionalIdeal x = toFractionalIdeal y := by
  rw [toFractionalIdeal_apply, toFractionalIdeal_apply]
  congr 1; ext v; simp only [adicOrd_def, h v]

theorem toFractionalIdeal_colIdele_mul_K1 {𝔫 : (Ideal (𝓞 F))⁰} {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hu : u ∈ K1 𝔫) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    toFractionalIdeal (colIdele (g * u)) = toFractionalIdeal (colIdele g) := by
  refine toFractionalIdeal_eq_of_valued_eq fun v ↦ ?_
  rw [valued_colIdele, valued_colIdele]
  have hle : ∀ (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) {w : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}, w ∈ K1 𝔫 →
      max (Valued.v (invCol (h * w) 0 v)) (Valued.v (invCol (h * w) 1 v)) ≤
        max (Valued.v (invCol h 0 v)) (Valued.v (invCol h 1 v)) := fun h {w} hw ↦ by
    have hmul : ∀ i : Fin 2, invCol (h * w) i v =
        (((↑w⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i 0) v) * invCol h 0 v +
        (((↑w⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i 1) v) * invCol h 1 v := fun i ↦ by
      have hm : (↑(h * w)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
          (↑w⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (↑h⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
        rw [mul_inv_rev]; rfl
      change (((↑(h * w)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i 0) v) = _
      rw [hm, Matrix.mul_apply, Fin.sum_univ_two]; rfl
    have hw_le : ∀ i j, Valued.v (((↑w⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v) ≤ 1 := fun i j ↦
      (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp
        (mem_integralAdeles.mp ((mem_level1_iff.mp (inv_mem hw)).1 i j) v)
    refine max_le ?_ ?_ <;> (
      rw [hmul]; refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul]; exact (mul_le_of_le_one_left' (hw_le _ 0)).trans (le_max_left _ _)
      · rw [map_mul]; exact (mul_le_of_le_one_left' (hw_le _ 1)).trans (le_max_right _ _))
  exact le_antisymm (hle g hu) (by simpa using hle (g * u) (inv_mem hu))

theorem borel_diag_entries_ne_zero {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F) :
    (b : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 ∧ (b : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := by
  have hdet : ((b.det : Fˣ) : F) =
      (b : Matrix (Fin 2) (Fin 2) F) 0 0 * (b : Matrix (Fin 2) (Fin 2) F) 1 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hb.2, mul_zero, sub_zero]
  exact mul_ne_zero_iff.mp (hdet ▸ b.det.ne_zero)

theorem borel_inv_00 {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F) :
    (↑b⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0 = ((b : Matrix (Fin 2) (Fin 2) F) 0 0)⁻¹ := by
  have h := congrFun (congrFun (Matrix.GeneralLinearGroup.coe_mul b⁻¹ b) 0) 0
  rw [inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply_eq,
    Matrix.mul_apply, Fin.sum_univ_two, hb.2, mul_zero, add_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem toFractionalIdeal_colIdele_mul_borel {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    toFractionalIdeal (colIdele (diagEmb b * g))⁻¹ =
      toFractionalIdeal (colIdele g)⁻¹ *
        toPrincipalIdeal (𝓞 F) F (Units.mk0 _ (borel_diag_entries_ne_zero hb).1) := by
  set a : Fˣ := Units.mk0 _ (borel_diag_entries_ne_zero hb).1
  rw [← toFractionalIdeal_unitEmbedding (R := 𝓞 F) (K := F) a, ← map_mul]
  refine toFractionalIdeal_eq_of_valued_eq fun v ↦ ?_
  have hinv_col : ∀ i : Fin 2, invCol (diagEmb b * g) i v =
      invCol g i v * algebraMap F (v.adicCompletion F) (a⁻¹ : Fˣ) := fun i ↦ by
    have hm : (↑(diagEmb b * g)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (↑(diagEmb b⁻¹) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
      rw [mul_inv_rev, ← map_inv]; rfl
    have h0 : ((↑(diagEmb b⁻¹) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v = 0 := by
      change (algebraMap F 𝔸ᶠ[𝓞 F, F] ((↑b⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0)) v = 0
      rw [(inv_mem hb).2, map_zero]; rfl
    change (((↑(diagEmb b * g)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i 0) v) = _
    rw [hm, Matrix.mul_apply, Fin.sum_univ_two]
    change invCol g i v * _ + _ * ((↑(diagEmb b⁻¹) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v = _
    rw [h0, mul_zero, add_zero]
    congr 1
    change algebraMap F (v.adicCompletion F) ((↑b⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0) = _
    rw [borel_inv_00 hb]; rfl
  have hmax : max (Valued.v (invCol (diagEmb b * g) 0 v)) (Valued.v (invCol (diagEmb b * g) 1 v)) =
      max (Valued.v (invCol g 0 v)) (Valued.v (invCol g 1 v)) *
        Valued.v (algebraMap F (v.adicCompletion F) (a⁻¹ : Fˣ)) := by
    rw [hinv_col 0, hinv_col 1, map_mul, map_mul]
    rcases le_total (Valued.v (invCol g 0 v)) (Valued.v (invCol g 1 v)) with h | h
    · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_right h zero_le)]
    · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_right h zero_le)]
  rw [Units.val_mul, FiniteAdeleRing.mul_apply, map_mul, valued_coe_units_inv_apply,
    valued_coe_units_inv_apply, valued_colIdele, valued_colIdele, hmax, mul_inv,
    unitEmbedding_apply, show (algebraMap F 𝔸ᶠ[𝓞 F, F] (a : F)) v =
      algebraMap F (v.adicCompletion F) (a : F) from rfl,
    show Valued.v (algebraMap F (v.adicCompletion F) (a⁻¹ : Fˣ)) =
      (Valued.v (algebraMap F (v.adicCompletion F) (a : F)))⁻¹ by
        rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀], inv_inv]

/-- Purely adelic positive real normalization weight for constant terms at weight `k`. -/
def adelicConstWeight (k : ℤ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : ℝ :=
  ((FractionalIdeal.absNorm (toFractionalIdeal (colIdele g)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ k) *
    ((FractionalIdeal.absNorm (toFractionalIdeal g.det : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ (-(k : ℝ) / 2))

theorem absNorm_toFractionalIdeal_pos (x : 𝔸ᶠ[𝓞 F, F]ˣ) :
    (0 : ℝ) < FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 F)⁰ F) := by
  exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
    (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))

theorem adelicConstWeight_pos (k : ℤ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    0 < adelicConstWeight k g :=
  mul_pos (zpow_pos (absNorm_toFractionalIdeal_pos _) k)
    (Real.rpow_pos_of_pos (absNorm_toFractionalIdeal_pos _) _)

theorem adelicConstWeight_mul_K1 {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hu : u ∈ K1 𝔫) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    adelicConstWeight k (g * u) = adelicConstWeight k g := by
  unfold adelicConstWeight
  have hdet : toFractionalIdeal (g * u).det = toFractionalIdeal g.det := by
    have hu_det : u.det ∈ integralUnits (𝓞 F) F := det_K1 𝔫 ▸ Subgroup.mem_map_of_mem _ hu
    rw [map_mul, map_mul, (ker_toFractionalIdeal (R := 𝓞 F) (K := F)).ge hu_det, mul_one]
  rw [map_inv, map_inv, toFractionalIdeal_colIdele_mul_K1 hu g, hdet]

theorem adelicConstWeight_mul_borel (k : ℤ) {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    adelicConstWeight k (diagEmb b * g) =
      |(Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 0 0) : ℝ)| ^ ((k : ℝ) / 2) *
        |(Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 1 1) : ℝ)| ^ (-(k : ℝ) / 2) *
        adelicConstWeight k g := by
  set a : Fˣ := Units.mk0 _ (borel_diag_entries_ne_zero hb).1
  set d : Fˣ := Units.mk0 _ (borel_diag_entries_ne_zero hb).2
  have hdet_b : b.det = a * d := Units.ext <| by
    rw [Units.val_mul, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hb.2,
      mul_zero, sub_zero]; rfl
  have hna : (0 : ℝ) < |(Algebra.norm ℚ (a : F) : ℝ)| :=
    abs_pos.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr a.ne_zero))
  have hnd : (0 : ℝ) < |(Algebra.norm ℚ (d : F) : ℝ)| :=
    abs_pos.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr d.ne_zero))
  have hcol : (FractionalIdeal.absNorm (toFractionalIdeal (colIdele (diagEmb b * g))⁻¹ :
        FractionalIdeal (𝓞 F)⁰ F) : ℝ) =
      (FractionalIdeal.absNorm (toFractionalIdeal (colIdele g)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : ℝ) *
        |(Algebra.norm ℚ (a : F) : ℝ)| := by
    rw [toFractionalIdeal_colIdele_mul_borel hb g, Units.val_mul, map_mul, coe_toPrincipalIdeal,
      FractionalIdeal.absNorm_span_singleton, Rat.cast_mul, Rat.cast_abs]
  have hdet : (FractionalIdeal.absNorm (toFractionalIdeal (diagEmb b * g).det :
        FractionalIdeal (𝓞 F)⁰ F) : ℝ) =
      (|(Algebra.norm ℚ (a : F) : ℝ)| * |(Algebra.norm ℚ (d : F) : ℝ)|) *
        (FractionalIdeal.absNorm (toFractionalIdeal g.det : FractionalIdeal (𝓞 F)⁰ F) : ℝ) := by
    have hd : (diagEmb b * g).det = unitEmbedding (𝓞 F) F (a * d) * g.det := by
      rw [map_mul, diagEmb, Matrix.GeneralLinearGroup.map_det, hdet_b]; rfl
    rw [hd, map_mul, toFractionalIdeal_unitEmbedding, Units.val_mul, map_mul, coe_toPrincipalIdeal,
      FractionalIdeal.absNorm_span_singleton, Units.val_mul, map_mul, abs_mul, Rat.cast_mul,
      Rat.cast_mul, Rat.cast_abs, Rat.cast_abs]
  unfold adelicConstWeight
  rw [hcol, hdet, mul_zpow, Real.mul_rpow (mul_nonneg hna.le hnd.le) (absNorm_toFractionalIdeal_pos _).le,
    Real.mul_rpow hna.le hnd.le, ← Real.rpow_intCast |(Algebra.norm ℚ (a : F) : ℝ)| k]
  have hpow : |(Algebra.norm ℚ (a : F) : ℝ)| ^ (k : ℝ) *
      |(Algebra.norm ℚ (a : F) : ℝ)| ^ (-(k : ℝ) / 2) =
      |(Algebra.norm ℚ (a : F) : ℝ)| ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_add hna]; congr 1; ring
  have hrearr :
      ((FractionalIdeal.absNorm (toFractionalIdeal (colIdele g)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ k *
        |(Algebra.norm ℚ (a : F) : ℝ)| ^ (k : ℝ)) *
      (|(Algebra.norm ℚ (a : F) : ℝ)| ^ (-(k : ℝ) / 2) *
        |(Algebra.norm ℚ (d : F) : ℝ)| ^ (-(k : ℝ) / 2) *
        (FractionalIdeal.absNorm (toFractionalIdeal g.det : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ (-(k : ℝ) / 2)) =
      ((|(Algebra.norm ℚ (a : F) : ℝ)| ^ (k : ℝ) * |(Algebra.norm ℚ (a : F) : ℝ)| ^ (-(k : ℝ) / 2)) *
        |(Algebra.norm ℚ (d : F) : ℝ)| ^ (-(k : ℝ) / 2)) *
      ((FractionalIdeal.absNorm (toFractionalIdeal (colIdele g)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ k *
        (FractionalIdeal.absNorm (toFractionalIdeal g.det : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ (-(k : ℝ) / 2)) := by
    ring
  rw [hrearr, hpow]; rfl

/-! ### Finiteness of `AdelicCusp F 𝔫` -/

theorem finite_adelicCusp [NumberField.IsTotallyReal F] (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) : Finite (AdelicCusp F 𝔫) := by
  classical
  have h𝔫 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  obtain ⟨U, hU⟩ := exists_finset_integralGL_cover 𝔫.1 h𝔫
  let ι := NarrowClassGroup F × NarrowClassGroup F × U
  let rep : ι → AdelicCusp F 𝔫 := fun t ↦
    mkAdelicCusp 𝔫 (diagGL (P.ϖ t.1) (P.ϖ t.2.1) * integralGL F (Fin 2) t.2.2.1)
  refine Finite.of_surjective rep fun C ↦ ?_
  obtain ⟨g, rfl⟩ := Quotient.exists_rep C
  obtain ⟨k₀, hk₀, _⟩ := exists_raisesDegree_mul_integralGL F (fun i : Fin 2 ↦ if i = 0 then (1 : ℤ) else 0) g.val
  let m : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := g * integralGL F (Fin 2) k₀
  have hm10 : (m : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 = 0 := hk₀.apply_eq_zero (r := 1) (s := 0) (by decide)
  have hdet_m : (m.det : 𝔸ᶠ[𝓞 F, F]) =
      (m : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 * (m : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hm10, mul_zero, sub_zero]
  have h00_u : IsUnit ((m : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) :=
    isUnit_of_mul_isUnit_left (hdet_m ▸ m.det.isUnit)
  have h11_u : IsUnit ((m : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1) :=
    isUnit_of_mul_isUnit_right (hdet_m ▸ m.det.isUnit)
  obtain ⟨c₁, ⟨α₁, hα₁, u₁, hu₁, ha₁⟩, -⟩ := exists_det_decomposition P h00_u.unit
  obtain ⟨c₂, ⟨α₂, hα₂, u₂, hu₂, ha₂⟩, -⟩ := exists_det_decomposition P h11_u.unit
  let x : 𝔸ᶠ[𝓞 F, F] := (m : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1
  let d₁ : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F α₁ * P.ϖ c₁
  let d₂ : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F α₂ * P.ϖ c₂
  let target : 𝔸ᶠ[𝓞 F, F] := ((d₂ * u₂)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val * x
  let Iopen : Set 𝔸ᶠ[𝓞 F, F] :=
    (fun y ↦ target + y) '' (finiteAdelicIdeal (toFractionalIdeal (d₁ * d₂⁻¹)) : Set 𝔸ᶠ[𝓞 F, F])
  have hIopen : IsOpen Iopen :=
    (Homeomorph.addLeft target).isOpenMap _ (isOpen_finiteAdelicIdeal _)
  have hIne : Iopen.Nonempty := ⟨target, ⟨0, Submodule.zero_mem _, by simp⟩⟩
  obtain ⟨y, hyI, q, hqy⟩ := (denseRange_algebraMap (𝓞 F) F).inter_open_nonempty Iopen hIopen hIne
  rcases hyI with ⟨z, hz, rfl⟩
  have hqz : ((d₁ * d₂⁻¹)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val * (target - algebraMap F 𝔸ᶠ[𝓞 F, F] q) ∈
      integralAdeles (𝓞 F) F := by
    have hsub : target - algebraMap F 𝔸ᶠ[𝓞 F, F] q = -z := by rw [hqy]; ring
    rw [hsub]
    exact (mem_finiteAdelicIdeal_iff (d₁ * d₂⁻¹) rfl).mp (Submodule.neg_mem _ hz)
  let b : GL (Fin 2) F := Matrix.GeneralLinearGroup.upperRightHom q * diagGLF α₁ α₂
  have hb : b ∈ BorelPlus F := by
    refine ⟨?_, ?_⟩
    · rw [mem_GL2Plus_iff, map_mul, Units.val_mul]
      have h1 : ((Matrix.GeneralLinearGroup.upperRightHom q).det : F) = 1 := by
        simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      have h2 : ((diagGLF α₁ α₂).det : F) = (α₁ : F) * (α₂ : F) := by simp [diagGLF]
      rw [h1, h2, one_mul]; exact hα₁.mul hα₂
    · simp [b, diagGLF, Matrix.mul_apply, Fin.sum_univ_two]
  let n : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (diagGL (P.ϖ c₁) (P.ϖ c₂))⁻¹ * ((diagEmb b)⁻¹ * m)
  have hn_eq : (n : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      !![(u₁ : 𝔸ᶠ[𝓞 F, F]), (d₁⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val * (x - algebraMap F 𝔸ᶠ[𝓞 F, F] q * (d₂ * u₂ : 𝔸ᶠ[𝓞 F, F]));
        0, (u₂ : 𝔸ᶠ[𝓞 F, F])] := by
    have h00 : (m : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 = (d₁ : 𝔸ᶠ[𝓞 F, F]) * (u₁ : 𝔸ᶠ[𝓞 F, F]) := by
      have := congrArg Units.val ha₁; simpa [h00_u.unit_spec, d₁, mul_assoc] using this
    have h11 : (m : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 = (d₂ * u₂ : 𝔸ᶠ[𝓞 F, F]) := by
      have := congrArg Units.val ha₂; simpa [h11_u.unit_spec, d₂, mul_assoc] using this
    have hcomb : (diagGL (P.ϖ c₁) (P.ϖ c₂))⁻¹ * (diagEmb b)⁻¹ =
        diagGL d₁⁻¹ d₂⁻¹ * Matrix.GeneralLinearGroup.upperRightHom (-algebraMap F 𝔸ᶠ[𝓞 F, F] q) := by
      rw [← mul_inv_rev]; apply inv_eq_of_mul_eq_one_left
      apply Units.ext; apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [b, d₁, d₂, diagEmb, diagGLF, diagGL, Matrix.mul_apply, Fin.sum_univ_two]
      · rw [← unitEmbedding_apply (R := 𝓞 F) (K := F) α₁, ← mul_assoc, ← Units.val_mul, ← Units.val_mul,
          ← Units.val_mul, show (P.ϖ c₁)⁻¹ * (unitEmbedding (𝓞 F) F α₁)⁻¹ * unitEmbedding (𝓞 F) F α₁ * P.ϖ c₁ = 1 by group]
        rfl
      · ring
      · rw [← unitEmbedding_apply (R := 𝓞 F) (K := F) α₂, ← mul_assoc, ← Units.val_mul, ← Units.val_mul,
          ← Units.val_mul, show (P.ϖ c₂)⁻¹ * (unitEmbedding (𝓞 F) F α₂)⁻¹ * unitEmbedding (𝓞 F) F α₂ * P.ϖ c₂ = 1 by group]
        rfl
    apply Matrix.ext; intro i j; dsimp only [n]; rw [← mul_assoc, hcomb, Units.val_mul, Units.val_mul]
    fin_cases i <;> fin_cases j <;>
      simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two, hm10, h00, h11, x]
    · rw [Units.val_mul]; ring
  have hu₁_int := mem_integralUnits_iff_val_mem_and_inv_mem.mp hu₁
  have hu₂_int := mem_integralUnits_iff_val_mem_and_inv_mem.mp hu₂
  have hn01_int : (n : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 ∈ integralAdeles (𝓞 F) F := by
    rw [hn_eq]
    have hcalc : ((d₁⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
        (x - algebraMap F 𝔸ᶠ[𝓞 F, F] q * (d₂ * u₂ : 𝔸ᶠ[𝓞 F, F])) =
        (u₂ : 𝔸ᶠ[𝓞 F, F]) * (((d₁ * d₂⁻¹)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val *
          (target - algebraMap F 𝔸ᶠ[𝓞 F, F] q)) := by
      dsimp only [target]
      have h1 : ((d₁ * d₂⁻¹)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val = (d₂ : 𝔸ᶠ[𝓞 F, F]) * (d₁⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val := by
        rw [mul_inv_rev, inv_inv, Units.val_mul]
      have h2 : (u₂ : 𝔸ᶠ[𝓞 F, F]) * (d₂ : 𝔸ᶠ[𝓞 F, F]) * ((d₂ * u₂)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val = 1 := by
        rw [mul_comm (u₂ : 𝔸ᶠ[𝓞 F, F]), ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [h1]; linear_combination ((d₁⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).val * x) * h2.symm
    change ((d₁⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
      (x - algebraMap F 𝔸ᶠ[𝓞 F, F] q * (d₂ * u₂ : 𝔸ᶠ[𝓞 F, F])) ∈ integralAdeles (𝓞 F) F
    rw [hcalc]
    exact mul_mem hu₂_int.1 hqz
  have hn_int : ∀ i j, (n : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
    intro i j; fin_cases i <;> fin_cases j
    · rw [hn_eq]; exact hu₁_int.1
    · exact hn01_int
    · rw [hn_eq]; exact zero_mem _
    · rw [hn_eq]; exact hu₂_int.1
  have hn_inv_int : ∀ i j, (↑n⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
    have hdet_n : n.det = u₁ * u₂ := Units.ext <| by
      rw [Matrix.GeneralLinearGroup.val_det_apply, hn_eq, Matrix.det_fin_two]; simp
    have hdet_inv : (((n.det)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by
      rw [hdet_n, mul_inv_rev, Units.val_mul]; exact mul_mem hu₂_int.2 hu₁_int.2
    have hinv_eq : (↑n⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
        (((n.det)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • Matrix.adjugate (n : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
      have h1 : (n : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * ((((n.det)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) •
          Matrix.adjugate (n : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) = 1 := by
        rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, ← Matrix.GeneralLinearGroup.val_det_apply,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      exact (by rw [h1, Matrix.mul_one] : (↑n⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
        ↑n⁻¹ * ((n : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * _)).trans
        (by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul])
    intro i j; rw [hinv_eq, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      exact mul_mem hdet_inv (by first | exact hn_int _ _ | exact neg_mem (hn_int _ _))
  obtain ⟨u_n, hu_n⟩ := (mem_range_integralGL_iff (K := F) (ι := Fin 2)).mpr ⟨hn_int, hn_inv_int⟩
  obtain ⟨u₀, hu₀, hcov⟩ := hU (u_n * k₀⁻¹)
  refine ⟨(c₁, c₂, ⟨u₀, hu₀⟩), Quotient.sound ⟨b, hb, integralGL F (Fin 2) (u₀⁻¹ * (u_n * k₀⁻¹)),
    principalLevel_le_level1 F 𝔫.1 hcov, ?_⟩⟩
  have hm_eq : g = m * (integralGL F (Fin 2) k₀)⁻¹ := by simp [m]
  have hn_m : m = diagEmb b * diagGL (P.ϖ c₁) (P.ϖ c₂) * n := by simp [n, mul_assoc]
  rw [hm_eq, hn_m, ← hu_n]
  simp only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left]

end Lib.HilbertModularForms
