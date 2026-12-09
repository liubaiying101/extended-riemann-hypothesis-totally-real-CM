module

public import Lib.HilbertModularForms.Hecke.CuspConstantTerms
import Lib.HilbertModularForms.Geometry.Engine.CuspOrbitAlgebra

/-!
# Complex Analytic Cusp Constant-Term Bridge (`normConstTerm` ↔ `adelicNormConstTerm` & `C_pkSpace`)

Establishes the exact normalization identity
`normConstTerm P k 𝔫 f 𝒜 = diffNormFactor F k * adelicNormConstTerm k 𝔫 f (cuspRepToGL P 𝒜)`
and deduces all analytic properties of `constTermMap` required by `AlgHMFData` (`constAlg_mem_C_pkSpace`,
`constAlg_diamondAlg`, `constAlg_mulAlg`, `constAlg_pullbackLevel`, `flatBridge_to_formsOverChar`,
and `flatBridge_of_complex`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields TauCeti.HilbertModular
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Global different-norm factor `N(𝔡⁻¹)^{-k/2} = N(dual ℤ ℚ 1)^{-k/2}` relating `normConstTerm`
to `adelicNormConstTerm`. -/
def diffNormFactor (F : Type) [Field F] [NumberField F] (k : ℤ) : ℂ :=
  ((((FractionalIdeal.absNorm
    (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) : ℚ) :
      ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ)

omit [NumberField.IsTotallyReal F] in
private theorem absNorm_pos {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) :
    (0 : ℝ) < FractionalIdeal.absNorm I :=
  Rat.cast_pos.mpr
    (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr hI)))

omit [NumberField.IsTotallyReal F] in
private theorem count_sup_eq_min {I J : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) (hJ : J ≠ 0)
    (v : HeightOneSpectrum (𝓞 F)) :
    FractionalIdeal.count F v (I ⊔ J) =
      min (FractionalIdeal.count F v I) (FractionalIdeal.count F v J) := by
  obtain ⟨a, ha0, ha⟩ := I.2; obtain ⟨b, hb0, hb⟩ := J.2
  have hd0 : algebraMap (𝓞 F) F (a * b) ≠ 0 := (IsFractionRing.to_map_eq_zero_iff.not).mpr
    (mul_ne_zero (nonZeroDivisors.ne_zero ha0) (nonZeroDivisors.ne_zero hb0))
  let c : (FractionalIdeal (𝓞 F)⁰ F)ˣ := toPrincipalIdeal (𝓞 F) F (Units.mk0 _ hd0)
  have hle1 : ∀ {K : FractionalIdeal (𝓞 F)⁰ F} {e : 𝓞 F},
      (∀ x ∈ K, IsLocalization.IsInteger (𝓞 F) (e • x)) →
      ∀ f : 𝓞 F, a * b = e * f → (c : FractionalIdeal (𝓞 F)⁰ F) * K ≤ 1 := fun {K e} he f hdf ↦ by
    rw [show (c : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F (a * b)) by simp [c, coe_toPrincipalIdeal],
      FractionalIdeal.mul_le]
    intro x hx y hy; rw [FractionalIdeal.mem_spanSingleton] at hx; obtain ⟨r, rfl⟩ := hx
    obtain ⟨s, hs⟩ := he y hy; refine (FractionalIdeal.mem_one_iff _).mpr ⟨r * f * s, ?_⟩
    have hhs : algebraMap (𝓞 F) F s = algebraMap (𝓞 F) F e * y := by simpa [Algebra.smul_def] using hs
    rw [map_mul, map_mul, mul_assoc, hhs, ← mul_assoc _ (algebraMap (𝓞 F) F e), ← map_mul,
      mul_comm f e, ← hdf, Algebra.smul_def, mul_assoc]
  let toIdeal : ∀ {K : FractionalIdeal (𝓞 F)⁰ F}, K ≤ 1 → K ≠ 0 →
      Σ M : Ideal (𝓞 F), { _h : M ≠ 0 // (M : FractionalIdeal (𝓞 F)⁰ F) = K } := fun {K} hK1 hK0 ↦
    let M : Ideal (𝓞 F) := Submodule.comap (Algebra.linearMap (𝓞 F) F) (K : Submodule (𝓞 F) F)
    have hMK : (M : FractionalIdeal (𝓞 F)⁰ F) = K := FractionalIdeal.ext fun x ↦ by
      rw [FractionalIdeal.mem_coeIdeal]
      refine ⟨fun ⟨r, hr, hrx⟩ ↦ hrx ▸ hr, fun hx ↦ ?_⟩
      obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp (hK1 hx)
      exact ⟨r, show Algebra.linearMap (𝓞 F) F r ∈ (K : Submodule (𝓞 F) F) from by rwa [Algebra.linearMap_apply, hr], hr⟩
    ⟨M, fun h0 ↦ hK0 (by rw [← hMK, h0]; rfl), hMK⟩
  obtain ⟨M, hM0, hMI⟩ := toIdeal (hle1 ha b rfl) (mul_ne_zero (Units.ne_zero c) hI)
  obtain ⟨N, hN0, hNJ⟩ := toIdeal (hle1 hb a (mul_comm a b)) (mul_ne_zero (Units.ne_zero c) hJ)
  have hsup : (c : FractionalIdeal (𝓞 F)⁰ F) * (I ⊔ J) = ((M ⊔ N : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [FractionalIdeal.coeIdeal_sup, hMI, hNJ]
    refine le_antisymm ?_ (sup_le (mul_le_mul_of_nonneg_left le_sup_left zero_le) (mul_le_mul_of_nonneg_left le_sup_right zero_le))
    rw [FractionalIdeal.mul_le]; intro x hx y hy; rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rw [mul_add]; exact Submodule.add_mem _ (Submodule.mem_sup_left (FractionalIdeal.mul_mem_mul hx hy₁))
      (Submodule.mem_sup_right (FractionalIdeal.mul_mem_mul hx hy₂))
  have hIJ0 : I ⊔ J ≠ 0 := fun h ↦ hI (le_antisymm (le_sup_left.trans h.le) bot_le)
  have hMN0 : M ⊔ N ≠ 0 := fun h ↦ hM0 (le_antisymm (le_sup_left.trans h.le) bot_le)
  have h_le : ∀ {K : Ideal (𝓞 F)} (hK : K ≠ 0) (k : ℕ),
      k ≤ (Associates.mk v.asIdeal).count (Associates.mk K).factors ↔ K ≤ v.asIdeal ^ k := fun hK k ↦ by
    rw [← Ideal.dvd_iff_le, ← Associates.mk_dvd_mk, Associates.mk_pow]
    exact (Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hK) v.associates_irreducible).symm
  have hcnt_sup : (Associates.mk v.asIdeal).count (Associates.mk (M ⊔ N)).factors =
      min ((Associates.mk v.asIdeal).count (Associates.mk M).factors) ((Associates.mk v.asIdeal).count (Associates.mk N).factors) :=
    le_antisymm (le_min ((h_le hM0 _).mpr (le_sup_left.trans ((h_le hMN0 _).mp le_rfl)))
        ((h_le hN0 _).mpr (le_sup_right.trans ((h_le hMN0 _).mp le_rfl))))
      ((h_le hMN0 _).mpr (sup_le ((h_le hM0 _).mp (min_le_left _ _)) ((h_le hN0 _).mp (min_le_right _ _))))
  have htot := congrArg (FractionalIdeal.count F v) hsup
  rw [FractionalIdeal.count_mul F v (Units.ne_zero c) hIJ0, FractionalIdeal.count_coeIdeal F v hMN0, hcnt_sup,
    Nat.cast_min, ← FractionalIdeal.count_coeIdeal F v hM0, ← FractionalIdeal.count_coeIdeal F v hN0,
    hMI, hNJ, FractionalIdeal.count_mul F v (Units.ne_zero c) hI, FractionalIdeal.count_mul F v (Units.ne_zero c) hJ] at htot; omega

theorem adelicConstWeight_mul_scalarGL (k : ℤ) (z : 𝔸ᶠ[𝓞 F, F]ˣ)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    adelicConstWeight k (g * scalarGL z) = adelicConstWeight k g := by
  let _ := ‹NumberField.IsTotallyReal F›
  have hinv (i : Fin 2) (v : HeightOneSpectrum (𝓞 F)) :
      invCol (g * scalarGL z) i v = ((z⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v * invCol g i v := by
    have hm : (↑(g * scalarGL z)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
        (Matrix.diagonal fun _ : Fin 2 ↦ ((z⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
      rw [mul_inv_rev, ← map_inv]; rfl
    change (((↑(g * scalarGL z)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i 0) v) = _
    rw [hm, Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> simp [invCol]
  have hcol : toFractionalIdeal (colIdele (g * scalarGL z))⁻¹ = toFractionalIdeal (colIdele g)⁻¹ * toFractionalIdeal z := by
    have hcol0 : toFractionalIdeal (colIdele (g * scalarGL z)) = toFractionalIdeal (z⁻¹ * colIdele g) := by
      refine toFractionalIdeal_eq_of_valued_eq fun v ↦ ?_
      rw [valued_colIdele, Units.val_mul, FiniteAdeleRing.mul_apply, map_mul, valued_colIdele, hinv 0 v, hinv 1 v, map_mul, map_mul]
      rcases le_total (Valued.v (invCol g 0 v)) (Valued.v (invCol g 1 v)) with h | h
      · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h zero_le)]
      · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h zero_le)]
    rw [map_inv, hcol0, map_mul, map_inv, mul_inv_rev, inv_inv, map_inv]
  have hdet : toFractionalIdeal (g * scalarGL z).det = toFractionalIdeal g.det * (toFractionalIdeal z) ^ 2 := by
    rw [map_mul, show (scalarGL z).det = z ^ 2 from Units.ext <| by simp [scalarGL, sq], map_mul, map_pow]
  have hB := absNorm_toFractionalIdeal_pos g.det; have hZ := absNorm_toFractionalIdeal_pos z
  set A : ℝ := (FractionalIdeal.absNorm (toFractionalIdeal (colIdele g)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : ℝ)
  set B : ℝ := (FractionalIdeal.absNorm (toFractionalIdeal g.det : FractionalIdeal (𝓞 F)⁰ F) : ℝ)
  set Z : ℝ := (FractionalIdeal.absNorm (toFractionalIdeal z : FractionalIdeal (𝓞 F)⁰ F) : ℝ)
  unfold adelicConstWeight
  rw [hcol, hdet, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_mul, map_pow,
    Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, mul_zpow, Real.mul_rpow hB.le (pow_nonneg hZ.le 2)]
  have hpow : Z ^ k * (Z ^ 2) ^ (-(k : ℝ) / 2) = 1 := by
    rw [← Real.rpow_natCast Z 2, ← Real.rpow_intCast Z k, ← Real.rpow_mul hZ.le, ← Real.rpow_add hZ,
      show (k : ℝ) + ((2 : ℕ) : ℝ) * (-(k : ℝ) / 2) = 0 by push_cast; ring, Real.rpow_zero]
  change (A ^ k * Z ^ k) * (B ^ (-(k : ℝ) / 2) * (Z ^ 2) ^ (-(k : ℝ) / 2)) = A ^ k * B ^ (-(k : ℝ) / 2)
  rw [show (A ^ k * Z ^ k) * (B ^ (-(k : ℝ) / 2) * (Z ^ 2) ^ (-(k : ℝ) / 2)) =
    (A ^ k * B ^ (-(k : ℝ) / 2)) * (Z ^ k * (Z ^ 2) ^ (-(k : ℝ) / 2)) by ring, hpow, mul_one]

omit [NumberField.IsTotallyReal F] in
private theorem toFractionalIdeal_colIdele_cuspRepToGL (P : PolarizationData F) (𝒜 : CuspRep F) :
    toFractionalIdeal (colIdele (cuspRepToGL P 𝒜)) = (periodIdeal P 𝒜.cl)⁻¹ * cuspB P 𝒜 := by
  have hinv_col : ∀ v : HeightOneSpectrum (𝓞 F),
      invCol (cuspRepToGL P 𝒜) 0 v =
        (((P.ϖ 𝒜.cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v * algebraMap F (v.adicCompletion F) 𝒜.a ∧
      invCol (cuspRepToGL P 𝒜) 1 v = algebraMap F (v.adicCompletion F) 𝒜.c := fun v ↦ by
    have hm : (↑(cuspRepToGL P 𝒜)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
        (↑(diagGL (P.ϖ 𝒜.cl)⁻¹ 1) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
          (↑(diagEmb 𝒜.mat) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
      have hcomp : (componentRep P 𝒜.cl)⁻¹ = diagGL (P.ϖ 𝒜.cl)⁻¹ 1 := by
        apply inv_eq_of_mul_eq_one_right; simp only [componentRep, diagGL, ← map_mul]
        convert map_one (TauCeti.diagGL (k := 𝔸ᶠ[𝓞 F, F]) (ι := Fin 2)); ext i; fin_cases i <;> simp
      rw [cuspRepToGL, mul_inv_rev, ← map_inv, inv_inv, hcomp]; rfl
    have hd (i : Fin 2) : ((↑(diagEmb 𝒜.mat) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i 0) v =
        algebraMap F (v.adicCompletion F) ((𝒜.mat : Matrix (Fin 2) (Fin 2) F) i 0) := rfl
    constructor
    · change (((↑(cuspRepToGL P 𝒜)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) v) = _
      rw [hm, Matrix.mul_apply, Fin.sum_univ_two]; simp [diagGL, TauCeti.diagGL_apply, hd, CuspRep.a]
    · change (((↑(cuspRepToGL P 𝒜)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v) = _
      rw [hm, Matrix.mul_apply, Fin.sum_univ_two]; simp [diagGL, TauCeti.diagGL_apply, hd, CuspRep.c]
  refine FractionalIdeal.units_ext_count fun v ↦ ?_
  rw [count_coe_toFractionalIdeal, adicOrd_def, valued_colIdele, (hinv_col v).1, (hinv_col v).2,
    Units.val_mul, Units.val_inv_eq_inv_val,
    FractionalIdeal.count_mul F v (inv_ne_zero (Units.ne_zero _)) (Units.ne_zero _),
    FractionalIdeal.count_inv]
  have hper_count : FractionalIdeal.count F v (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) =
      -WithZero.log (Valued.v ((P.ϖ 𝒜.cl : 𝔸ᶠ[𝓞 F, F]) v)) := by
    rw [periodIdeal, ← P.toFractionalIdeal_ϖ 𝒜.cl, count_coe_toFractionalIdeal, adicOrd_def]
  have hval (x : F) : Valued.v (algebraMap F (v.adicCompletion F) x) = v.valuation F x :=
    v.valuedAdicCompletion_eq_valuation' x
  by_cases ha : 𝒜.a = 0
  · have hc0 : 𝒜.c ≠ 0 := fun hc ↦ 𝒜.mat.det.ne_zero <| by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; change 𝒜.a * _ - _ * 𝒜.c = 0; simp [ha, hc]
    have hB : (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c * (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) := by
      simp [cuspB, ha]
    rw [ha, map_zero, mul_zero, map_zero, max_eq_right zero_le, hval, hB,
      FractionalIdeal.count_mul F v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hc0) (Units.ne_zero _),
      FractionalIdeal.count_spanSingleton_eq_neg_log_valuation]; ring
  · by_cases hc : 𝒜.c = 0
    · have hB : (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a := by
        simp [cuspB, hc]
      rw [hc, map_zero, map_zero, max_eq_left zero_le, map_mul, valued_coe_units_inv_apply, hval,
        WithZero.log_mul (inv_ne_zero (valued_coe_units_apply_ne_zero (P.ϖ 𝒜.cl) v))
          ((v.valuation F).zero_iff.not.mpr ha), WithZero.log_inv,
        hB, FractionalIdeal.count_spanSingleton_eq_neg_log_valuation, hper_count]; ring
    · have hB : (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) =
          FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a ⊔
            FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c * (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) := rfl
      rw [hB, count_sup_eq_min (FractionalIdeal.spanSingleton_ne_zero_iff.mpr ha)
          (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hc) (Units.ne_zero _)),
        FractionalIdeal.count_spanSingleton_eq_neg_log_valuation,
        FractionalIdeal.count_mul F v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hc) (Units.ne_zero _),
        FractionalIdeal.count_spanSingleton_eq_neg_log_valuation, hper_count]
      set x₀ := Valued.v ((((P.ϖ 𝒜.cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v * algebraMap F (v.adicCompletion F) 𝒜.a)
      set x₁ := Valued.v (algebraMap F (v.adicCompletion F) 𝒜.c)
      have hx₀ : x₀ ≠ 0 := by
        dsimp only [x₀]; rw [map_mul, hval]
        exact mul_ne_zero ((Valued.v).zero_iff.not.mpr (coe_units_apply_ne_zero _ v))
          ((v.valuation F).zero_iff.not.mpr ha)
      have hx₁ : x₁ ≠ 0 := by dsimp only [x₁]; rw [hval]; exact (v.valuation F).zero_iff.not.mpr hc
      have hmin : -WithZero.log (max x₀ x₁) = min (-WithZero.log x₀) (-WithZero.log x₁) := by
        rcases le_total x₀ x₁ with hle | hle
        · rw [max_eq_right hle, min_eq_right (neg_le_neg ((WithZero.log_le_log hx₀ hx₁).mpr hle))]
        · rw [max_eq_left hle, min_eq_left (neg_le_neg ((WithZero.log_le_log hx₁ hx₀).mpr hle))]
      rw [hmin]; dsimp only [x₀, x₁]
      rw [map_mul, valued_coe_units_inv_apply, hval, hval,
        WithZero.log_mul (inv_ne_zero (valued_coe_units_apply_ne_zero (P.ϖ 𝒜.cl) v))
          ((v.valuation F).zero_iff.not.mpr ha), WithZero.log_inv]; omega

theorem normConstTerm_eq_diffNorm_mul_adelicNormConstTerm (P : PolarizationData F) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (𝒜 : CuspRep F) :
    normConstTerm P k 𝔫 f 𝒜 =
      diffNormFactor F k * adelicNormConstTerm k 𝔫 f (cuspRepToGL P 𝒜) := by
  have hcol : toFractionalIdeal (colIdele (cuspRepToGL P 𝒜))⁻¹ = periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ := by
    rw [map_inv, toFractionalIdeal_colIdele_cuspRepToGL, mul_inv, inv_inv, mul_comm]
  have hdet : toFractionalIdeal (cuspRepToGL P 𝒜).det =
      toPrincipalIdeal (𝓞 F) F 𝒜.mat.det⁻¹ * periodIdeal P 𝒜.cl := by
    have hd : (cuspRepToGL P 𝒜).det = unitEmbedding (𝓞 F) F 𝒜.mat.det⁻¹ * P.ϖ 𝒜.cl := by
      simp only [cuspRepToGL, map_mul, diagEmb, Matrix.GeneralLinearGroup.map_det, map_inv,
        componentRep, diagGL, TauCeti.det_diagGL, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one]; rfl
    rw [hd, map_mul, toFractionalIdeal_unitEmbedding, P.toFractionalIdeal_ϖ]; rfl
  have hT := absNorm_pos (Units.ne_zero (P.t 𝒜.cl)); have hB := absNorm_pos (Units.ne_zero (cuspB P 𝒜))
  have hD := absNorm_pos (FractionalIdeal.dual_ne_zero ℤ ℚ (one_ne_zero : (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0))
  have hΔ : (0 : ℝ) < |(Algebra.norm ℚ (𝒜.mat.det : F) : ℝ)| :=
    abs_pos.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr 𝒜.mat.det.ne_zero))
  set T : ℝ := (FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ)
  set D : ℝ := (FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : ℝ)
  set B : ℝ := (FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℝ)
  set Δ : ℝ := |(Algebra.norm ℚ (𝒜.mat.det : F) : ℝ)|
  have hNcol : (FractionalIdeal.absNorm (toFractionalIdeal (colIdele (cuspRepToGL P 𝒜))⁻¹ :
      FractionalIdeal (𝓞 F)⁰ F) : ℝ) = T⁻¹ * D * B⁻¹ := by
    rw [hcol, Units.val_mul, Units.val_inv_eq_inv_val, periodIdeal, coe_polarizationCoordinateIdeal,
      map_mul, map_mul, map_inv₀, map_inv₀, Rat.cast_mul, Rat.cast_mul, Rat.cast_inv, Rat.cast_inv]
  have hNdet : (FractionalIdeal.absNorm (toFractionalIdeal (cuspRepToGL P 𝒜).det :
      FractionalIdeal (𝓞 F)⁰ F) : ℝ) = Δ⁻¹ * (T⁻¹ * D) := by
    rw [hdet, Units.val_mul, coe_toPrincipalIdeal, periodIdeal, coe_polarizationCoordinateIdeal,
      map_mul, map_mul, map_inv₀, FractionalIdeal.absNorm_span_singleton, Units.val_inv_eq_inv_val,
      Algebra.norm_inv, abs_inv, Rat.cast_mul, Rat.cast_mul, Rat.cast_inv, Rat.cast_inv, Rat.cast_abs]
  have hwt : D ^ (-(k : ℝ) / 2) * adelicConstWeight k (cuspRepToGL P 𝒜) =
      T ^ (-(k : ℝ) / 2) * B ^ (-(k : ℝ)) * Δ ^ ((k : ℝ) / 2) := by
    unfold adelicConstWeight
    rw [hNcol, hNdet, ← Real.rpow_intCast (T⁻¹ * D * B⁻¹) k,
      Real.mul_rpow (mul_nonneg (inv_nonneg.mpr hT.le) hD.le) (inv_nonneg.mpr hB.le),
      Real.mul_rpow (inv_nonneg.mpr hT.le) hD.le,
      Real.mul_rpow (inv_nonneg.mpr hΔ.le) (mul_nonneg (inv_nonneg.mpr hT.le) hD.le),
      Real.mul_rpow (inv_nonneg.mpr hT.le) hD.le]
    simp only [Real.inv_rpow hT.le, Real.inv_rpow hB.le, Real.inv_rpow hΔ.le,
      ← Real.rpow_neg hT.le, ← Real.rpow_neg hB.le, ← Real.rpow_neg hΔ.le]
    rw [show D ^ (-(k : ℝ) / 2) * ((T ^ (-(k : ℝ)) * D ^ (k : ℝ) * B ^ (-(k : ℝ))) *
        (Δ ^ (-(-(k : ℝ) / 2)) * (T ^ (-(-(k : ℝ) / 2)) * D ^ (-(k : ℝ) / 2)))) =
      (D ^ (-(k : ℝ) / 2) * D ^ (k : ℝ) * D ^ (-(k : ℝ) / 2)) *
        (T ^ (-(k : ℝ)) * T ^ (-(-(k : ℝ) / 2))) * B ^ (-(k : ℝ)) * Δ ^ (-(-(k : ℝ) / 2)) by ring,
      ← Real.rpow_add hD, ← Real.rpow_add hD, show -(k : ℝ) / 2 + (k : ℝ) + -(k : ℝ) / 2 = 0 by ring,
      Real.rpow_zero, one_mul, ← Real.rpow_add hT,
      show -(k : ℝ) + -(-(k : ℝ) / 2) = -(k : ℝ) / 2 by ring, show -(-(k : ℝ) / 2) = (k : ℝ) / 2 by ring]
  have hwtC := congrArg Complex.ofReal hwt
  unfold normConstTerm adelicNormConstTerm diffNormFactor normFactor detNormFactor
  change rawConstTerm 𝔫 f (cuspRepToGL P 𝒜) * (T ^ (-(k : ℝ) / 2) : ℝ) * (B ^ (-(k : ℝ)) : ℝ) * (Δ ^ ((k : ℝ) / 2) : ℝ) =
    (D ^ (-(k : ℝ) / 2) : ℝ) * ((adelicConstWeight k (cuspRepToGL P 𝒜) : ℝ) * rawConstTerm 𝔫 f (cuspRepToGL P 𝒜))
  rw [show rawConstTerm 𝔫 f (cuspRepToGL P 𝒜) * (T ^ (-(k : ℝ) / 2) : ℝ) * (B ^ (-(k : ℝ)) : ℝ) *
      (Δ ^ ((k : ℝ) / 2) : ℝ) = ((T ^ (-(k : ℝ) / 2) * B ^ (-(k : ℝ)) * Δ ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        rawConstTerm 𝔫 f (cuspRepToGL P 𝒜) by push_cast; ring, ← hwtC]; push_cast; ring

theorem normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm (P : PolarizationData F) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫))
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    normConstTermAdelic P k 𝔫 f g = diffNormFactor F k * adelicNormConstTerm k 𝔫 f g := by
  rw [normConstTermAdelic, normConstTerm_eq_diffNorm_mul_adelicNormConstTerm]
  obtain ⟨_, hu, hgeq⟩ := componentDecomp_spec P 𝔫 g
  conv_rhs => rw [show g = cuspRepToGL P (cuspRepOfGL P 𝔫 g) * (componentDecomp P 𝔫 g).2.2 by
    simpa [cuspRepToGL, cuspRepOfGL] using hgeq]
  rw [adelicNormConstTerm_mul_K1 hf hu]

theorem constTermMap_mem_C_pkSpace (P : PolarizationData F) (p : ℕ) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    constTermMap P p k 𝔫 f ∈ C_pkSpace p k 𝔫 ℂ := by
  classical
  refine ⟨fun g hg ↦ by simp [constTermMap, hg], fun g u hu ↦ ?_, fun g b hb ↦ ?_⟩
  · have hmk : mkAdelicCusp 𝔫 (g * u) = mkAdelicCusp 𝔫 g :=
      Quotient.sound ⟨1, one_mem _, u⁻¹, inv_mem hu, by simp [mul_assoc]⟩
    simp only [constTermMap, hmk]; split_ifs
    · rw [normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hf,
        normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hf, adelicNormConstTerm_mul_K1 hf hu]
    · rfl
  · have hmk : mkAdelicCusp 𝔫 (diagEmb b * g) = mkAdelicCusp 𝔫 g :=
      Quotient.sound ⟨b⁻¹, inv_mem hb, 1, one_mem _, by simp [← mul_assoc]⟩
    simp only [constTermMap, hmk]; split_ifs
    · rw [normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hf,
        normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hf, adelicNormConstTerm_mul_borel hf hb]; ring
    · simp

theorem constTermMap_diamond (P : PolarizationData F) (p : ℕ) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    constTermMap P p k 𝔫 (diamond 𝔫 𝔞 f) = diamondCusp 𝔫 𝔞 ℂ (constTermMap P p k 𝔫 f) := by
  classical
  have hcent : ∀ x : GL (Fin 2) 𝔸ᶠ[𝓞 F, F],
      x * scalarGL (primeToIdele 𝔫 𝔞) = scalarGL (primeToIdele 𝔫 𝔞) * x := fun x ↦ by
    apply Units.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [scalarGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hdia : diamond 𝔫 𝔞 f ∈ ModularForms k (K1 𝔫) :=
    ⟨⟨⟨mem_automorphicSubmodule_iff.mpr fun γ hγ g ↦ by
        simpa [diamond, rightTranslate, mul_assoc] using
          mem_automorphicSubmodule_iff.mp hf.1.1.1 γ hγ (g * scalarGL (primeToIdele 𝔫 𝔞)),
      mem_invariantSubmodule_iff.mpr fun u hu z g ↦ by
        have h := mem_invariantSubmodule_iff.mp hf.1.1.2 u hu z (g * scalarGL (primeToIdele 𝔫 𝔞))
        change f z (g * u * scalarGL (primeToIdele 𝔫 𝔞)) = f z (g * scalarGL (primeToIdele 𝔫 𝔞))
        rw [mul_assoc, hcent u, ← mul_assoc]; exact h⟩,
      fun g ↦ hf.1.2 (g * scalarGL (primeToIdele 𝔫 𝔞))⟩, fun g ↦ hf.2 (g * scalarGL (primeToIdele 𝔫 𝔞))⟩
  ext g; simp only [constTermMap, diamondCusp, LinearMap.coe_mk, AddHom.coe_mk, mem_CuspPUnram_mul_scalarGL_iff]
  split_ifs
  · rw [normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hdia,
      normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hf]
    congr 1; simp only [adelicNormConstTerm, adelicConstWeight_mul_scalarGL]; congr 1
    exact rawConstTerm_eq_of_tendsto hdia (tendsto_rawConstTerm hf (g * scalarGL (primeToIdele 𝔫 𝔞)))
  · rfl

theorem constTermMap_mulFn (P : PolarizationData F) (p : ℕ) {k₁ k₂ : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {f₁ f₂ : AdelicFn F}
    (hf₁ : f₁ ∈ ModularForms k₁ (K1 𝔫)) (hf₂ : f₂ ∈ ModularForms k₂ (K1 𝔫))
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    constTermMap P p (k₁ + k₂) 𝔫 (mulFn f₁ f₂) g =
      constTermMap P p k₁ 𝔫 f₁ g * constTermMap P p k₂ 𝔫 f₂ g := by
  classical
  simp only [constTermMap]; split_ifs
  · have hf₁₂ := mulFn_mem_ModularForms hf₁ hf₂
    rw [normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hf₁₂,
      normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hf₁,
      normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hf₂]
    have hD := absNorm_pos (FractionalIdeal.dual_ne_zero ℤ ℚ (one_ne_zero : (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0))
    have hdiff : diffNormFactor F (k₁ + k₂) = diffNormFactor F k₁ * diffNormFactor F k₂ := by
      simp only [diffNormFactor, ← Complex.ofReal_mul]; congr 1; rw [← Real.rpow_add hD]; congr 1; push_cast; ring
    have hwt : adelicConstWeight (k₁ + k₂) g = adelicConstWeight k₁ g * adelicConstWeight k₂ g := by
      unfold adelicConstWeight
      rw [zpow_add₀ (absNorm_toFractionalIdeal_pos _).ne',
        show -((k₁ + k₂ : ℤ) : ℝ) / 2 = -(k₁ : ℝ) / 2 + -(k₂ : ℝ) / 2 by push_cast; ring,
        Real.rpow_add (absNorm_toFractionalIdeal_pos _)]; ring
    have hraw := rawConstTerm_eq_of_tendsto hf₁₂ ((tendsto_rawConstTerm hf₁ g).mul (tendsto_rawConstTerm hf₂ g))
    simp only [adelicNormConstTerm, hwt, hraw, Complex.ofReal_mul]; rw [hdiff]; ring
  · simp

theorem constTermMap_pullback (P : PolarizationData F) (p : ℕ) {k : ℤ}
    (𝔫 : (Ideal (𝓞 F))⁰) {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 1))
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    constTermMap P p k 𝔫 f g =
      (open Classical in
        if mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then constTermMap P p k 1 f g else 0) := by
  classical
  have hf_n := ModularForms_antitone k (level1_mono F (by simp [Ideal.one_eq_top] : 𝔫.1 ≤ (1 : (Ideal (𝓞 F))⁰).1)) hf
  have h1 : mkAdelicCusp 1 g ∈ CuspPUnram p 1 := fun v ↦ by
    have hexp : (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)).exponent v = 0 := by
      by_contra hne
      have hdvd := (Modulus.mem_support_iff _ v).mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).mpr hne)
      exact v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd (by simpa using hdvd)))
    simp [hexp]
  simp only [constTermMap, h1, ↓reduceIte]; split_ifs
  · rw [normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hf_n,
      normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hf]
    congr 1; simp only [adelicNormConstTerm]; congr 1
    exact rawConstTerm_eq_of_tendsto hf_n (tendsto_rawConstTerm hf g)
  · rfl

theorem constTermMap_eq_zero_iff_forall_normConstTerm (P : PolarizationData F) (p : ℕ) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    constTermMap P p k 𝔫 f = 0 ↔
      ∀ 𝒜 : CuspRep F, 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫 → normConstTerm P k 𝔫 f 𝒜 = 0 := by
  classical
  constructor
  · intro h 𝒜 h𝒜
    have h0 := congrFun h (cuspRepToGL P 𝒜)
    change (if 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫 then normConstTermAdelic P k 𝔫 f (cuspRepToGL P 𝒜) else 0) = 0 at h0
    simp only [h𝒜, ↓reduceIte, normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hf,
      ← normConstTerm_eq_diffNorm_mul_adelicNormConstTerm] at h0
    exact h0
  · intro h; ext g; simp only [constTermMap, Pi.zero_apply]; split_ifs with hg
    · exact h (cuspRepOfGL P 𝔫 g) (by rwa [cuspRepOfGL_toCusp])
    · rfl

theorem constTermMap_componentRep (P : PolarizationData F) (p : ℕ) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫))
    (cl : NarrowClassGroup F) :
    constTermMap P p k 𝔫 f (componentRep P cl) = (qExp P k f).const cl := by
  classical
  have hrep : cuspRepToGL P (stdInftyCuspRep cl) = componentRep P cl := by simp [cuspRepToGL, stdInftyCuspRep]
  have hmem : mkAdelicCusp 𝔫 (componentRep P cl) ∈ CuspPUnram p 𝔫 :=
    hrep ▸ stdInftyCusp_mem_CuspPUnram P p 𝔫 cl
  simp only [constTermMap, hmem, ↓reduceIte]
  rw [normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hf, ← hrep,
    ← normConstTerm_eq_diffNorm_mul_adelicNormConstTerm]
  have hB : (cuspB P (stdInftyCuspRep cl) : FractionalIdeal (𝓞 F)⁰ F) = 1 := by
    simp [cuspB, stdInftyCuspRep, CuspRep.a, CuspRep.c]
  have hdet : detNormFactor k (stdInftyCuspRep cl).mat = 1 := by simp [detNormFactor, stdInftyCuspRep]
  have hper : IsPeriodic (periodIdeal P cl) (component P cl f) := fun β hβ z ↦ by
    have h := component_slash_eq P hf ((unipotentAdd_mem_Gamma_iff P 𝔫 cl β).mpr hβ)
    change slash k (Matrix.GeneralLinearGroup.upperRightHom β) (component P cl f) = _ at h
    exact (slash_upperRightHom k β (component P cl f) z).symm.trans (congrFun h z)
  have hfc : fourierCoeff (cuspPeriodIdeal 𝔫 (componentRep P cl)) (fun z ↦ f z (componentRep P cl)) 0 =
      fourierCoeff (periodIdeal P cl) (component P cl f) 0 :=
    rawConstTerm_eq_of_tendsto hf
      (tendsto_atImInfty_fourierCoeff_zero (component_isHolomorphic P cl hf) hper (component_isBigO P cl hf))
  rw [normConstTerm, hrep, hB, hdet, hfc]; simp [stdInftyCuspRep, qExp, QExpansion.const]

end Lib.HilbertModularForms.Geometry.Engine
