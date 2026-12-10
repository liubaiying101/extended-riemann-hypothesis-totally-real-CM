module

public import Lib.HilbertModularForms.Analytic.PolarizationData
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Tactic.TypeStar

/-!
# Geometry-of-numbers inputs for the finite Siegel cover on `ℍ^F × GL₂(𝔸ᶠ)`

This file establishes the four arithmetic-geometric ingredients behind the finite Siegel cover
for `GL₂⁺(F) \ (ℍ^F × GL₂(𝔸ᶠ)) / K₁(𝔫)`:

1. `exists_minkowski_denom_bound`: Minkowski's convex body theorem applied to the lattice
   `𝓞_F × 𝓞_F` yields `(c, d) ≠ (0, 0)` with `|τ_w(c) z_w + τ_w(d)|² / Im(z_w) ≤ C(F)` at every
   infinite place `w`.
2. `exists_totallyPositiveUnit_balance`: Dirichlet's unit theorem balances any positive real vector
   `y : InfinitePlace F → ℝ` by a totally positive unit `ε ∈ (𝓞_F)ˣ_+` up to a constant factor
   depending only on `F`.
3. `exists_sl2_completion_of_int_pair`: any nonzero pair `(c, d) ∈ 𝓞_F × 𝓞_F` rescales to the
   bottom row of a matrix `γ ∈ SL₂(F)` whose finite-adelic image lies in
   `diag(ϖ_cl, ϖ_cl⁻¹) · GL₂(Ô)` for a narrow class representative `cl ∈ Cl⁺(F)`.
4. `exists_finset_integralGL_cover`: `GL₂(Ô)` is covered by finitely many left cosets of the
   principal congruence level `K(M)` for every nonzero ideal `M`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Minkowski denominator bound on `ℍ^F`.** There is a positive constant `C` depending only on `F`
such that for every `z ∈ ℍ^F`, some nonzero pair `(c, d) ∈ 𝓞_F × 𝓞_F` satisfies
`|τ_w(c) z_w + τ_w(d)|² / Im(z_w) ≤ C` simultaneously at all infinite places `w`. -/
theorem exists_minkowski_denom_bound (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] :
    ∃ C : ℝ, 0 < C ∧ ∀ z : HilbertHalfSpace F,
      ∃ c d : 𝓞 F, (c ≠ 0 ∨ d ≠ 0) ∧
        ∀ w : InfinitePlace F,
          Complex.normSq ((realEmb w (c : F) : ℂ) * (z w : ℂ) + (realEmb w (d : F) : ℂ)) /
            (z w).im ≤ C := by
  classical
  let E := (InfinitePlace F → ℝ) × (InfinitePlace F → ℝ)
  have hempty : ∀ w : {w : InfinitePlace F // w.IsComplex}, False :=
    fun w ↦ (InfinitePlace.not_isReal_iff_isComplex.mpr w.2) (IsTotallyReal.isReal w.1)
  let eR : (InfinitePlace F → ℝ) ≃L[ℝ] NumberField.mixedEmbedding.mixedSpace F :=
    { toFun := fun f ↦ (fun w ↦ f w.1, 0), invFun := fun x w ↦ x.1 ⟨w, IsTotallyReal.isReal w⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Prod.ext rfl (funext fun w ↦ (hempty w).elim)
      map_add' := fun _ _ ↦ Prod.ext rfl (funext fun w ↦ (hempty w).elim)
      map_smul' := fun _ _ ↦ Prod.ext rfl (funext fun w ↦ (hempty w).elim)
      continuous_toFun := (continuous_pi fun w ↦ continuous_apply w.1).prodMk continuous_const
      continuous_invFun := continuous_pi fun w ↦ (continuous_apply _).comp continuous_fst }
  let bF := (NumberField.mixedEmbedding.latticeBasis F).map eR.symm.toLinearEquiv
  let bProd := bF.prod bF
  have : MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure E) := MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  have : Countable (Submodule.span ℤ (Set.range bProd)).toAddSubgroup := by change Countable (Submodule.span ℤ (Set.range bProd)); infer_instance
  have hfund := ZSpan.isAddFundamentalDomain' bProd MeasureTheory.volume
  have hfin : MeasureTheory.volume (ZSpan.fundamentalDomain bProd) * (2 : ENNReal) ^ Module.finrank ℝ E < ⊤ :=
    ENNReal.mul_lt_top (ZSpan.fundamentalDomain_isBounded bProd).measure_lt_top (ENNReal.pow_lt_top (by simp))
  let M : ℝ := (MeasureTheory.volume (ZSpan.fundamentalDomain bProd) * (2 : ENNReal) ^ Module.finrank ℝ E).toReal + 1
  let R : ℝ := max 1 M
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  refine ⟨2 * R ^ 2, by positivity, fun z ↦ ?_⟩
  let Tz : ((InfinitePlace F → ℝ) × (InfinitePlace F → ℝ)) ≃ₗ[ℝ] ((InfinitePlace F → ℝ) × (InfinitePlace F → ℝ)) :=
    { toFun := fun p ↦ (p.1, fun w ↦ (z w).re * p.1 w + p.2 w), invFun := fun p ↦ (p.1, fun w ↦ -(z w).re * p.1 w + p.2 w)
      left_inv := fun _ ↦ Prod.ext rfl (funext fun _ ↦ by ring), right_inv := fun _ ↦ Prod.ext rfl (funext fun _ ↦ by ring)
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ by simp only [Prod.mk_add_mk, Pi.add_apply]; ring)
      map_smul' := fun _ ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ by simp only [Prod.smul_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) }
  let Sz : ((InfinitePlace F → ℝ) × (InfinitePlace F → ℝ)) ≃ₗ[ℝ] ((InfinitePlace F → ℝ) × (InfinitePlace F → ℝ)) :=
    { toFun := fun p ↦ (fun w ↦ √(z w).im * p.1 w, fun w ↦ (√(z w).im)⁻¹ * p.2 w)
      invFun := fun p ↦ (fun w ↦ (√(z w).im)⁻¹ * p.1 w, fun w ↦ √(z w).im * p.2 w)
      left_inv := fun _ ↦ Prod.ext (funext fun w ↦ inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr (z w).im_pos) _) (funext fun w ↦ mul_inv_cancel_left₀ (Real.sqrt_ne_zero'.mpr (z w).im_pos) _)
      right_inv := fun _ ↦ Prod.ext (funext fun w ↦ mul_inv_cancel_left₀ (Real.sqrt_ne_zero'.mpr (z w).im_pos) _) (funext fun w ↦ inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr (z w).im_pos) _)
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp only [Prod.mk_add_mk, Pi.add_apply]; ring) (funext fun _ ↦ by simp only [Prod.mk_add_mk, Pi.add_apply]; ring)
      map_smul' := fun _ ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp only [Prod.smul_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) (funext fun _ ↦ by simp only [Prod.smul_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) }
  let Az : E ≃ₗ[ℝ] E := Tz.trans Sz
  let B := (Pi.basisFun ℝ (InfinitePlace F)).prod (Pi.basisFun ℝ (InfinitePlace F))
  have hdetT : LinearMap.det (Tz : E →ₗ[ℝ] E) = 1 := by
    rw [← LinearMap.det_toMatrix B, show LinearMap.toMatrix B B (Tz : E →ₗ[ℝ] E) =
        Matrix.fromBlocks 1 0 (Matrix.diagonal fun w ↦ (z w).re) 1 by
      ext i j; rcases i with i | i <;> rcases j with j | j <;>
        simp [LinearMap.toMatrix_apply, B, Tz, Matrix.one_apply, Matrix.diagonal_apply, Pi.single_apply, eq_comm],
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have hdetS : LinearMap.det (Sz : E →ₗ[ℝ] E) = 1 := by
    rw [← LinearMap.det_toMatrix B, show LinearMap.toMatrix B B (Sz : E →ₗ[ℝ] E) =
        Matrix.fromBlocks (Matrix.diagonal fun w ↦ √(z w).im) 0 0 (Matrix.diagonal fun w ↦ (√(z w).im)⁻¹) by
      ext i j; rcases i with i | i <;> rcases j with j | j <;>
        simp [LinearMap.toMatrix_apply, B, Sz, Matrix.diagonal_apply, Pi.single_apply, eq_comm],
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal, Matrix.det_diagonal, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun w _ ↦ mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (z w).im_pos)]
  have hdetA : LinearMap.det (Az.symm : E →ₗ[ℝ] E) = 1 := by
    rw [LinearEquiv.det_coe_symm, show (Az : E →ₗ[ℝ] E) = (Sz : E →ₗ[ℝ] E).comp (Tz : E →ₗ[ℝ] E) from rfl,
      LinearMap.det_comp, hdetS, hdetT, mul_one, inv_one]
  let box : Set E := (Set.univ.pi fun _ ↦ Set.Ioo (-R) R) ×ˢ (Set.univ.pi fun _ ↦ Set.Ioo (-R) R)
  have hsymm : ∀ p ∈ Az ⁻¹' box, -p ∈ Az ⁻¹' box := fun p hp ↦ by
    rw [Set.mem_preimage, map_neg]
    exact ⟨fun w _ ↦ by change -R < -((Az p).1 w) ∧ -((Az p).1 w) < R; exact ⟨by linarith [(hp.1 w trivial).2], by linarith [(hp.1 w trivial).1]⟩,
      fun w _ ↦ by change -R < -((Az p).2 w) ∧ -((Az p).2 w) < R; exact ⟨by linarith [(hp.2 w trivial).2], by linarith [(hp.2 w trivial).1]⟩⟩
  have hconv : Convex ℝ (Az ⁻¹' box) :=
    ((convex_pi fun _ _ ↦ convex_Ioo (-R) R).prod (convex_pi fun _ _ ↦ convex_Ioo (-R) R)).linear_preimage (Az : E →ₗ[ℝ] E)
  have hvol : MeasureTheory.volume (ZSpan.fundamentalDomain bProd) * (2 : ENNReal) ^ Module.finrank ℝ E <
      MeasureTheory.volume (Az ⁻¹' box) := by
    have hvol_box : MeasureTheory.volume box = ENNReal.ofReal ((2 * R) ^ (2 * Fintype.card (InfinitePlace F))) := by
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, MeasureTheory.volume_pi,
        MeasureTheory.Measure.pi_pi, Real.volume_Ioo, sub_neg_eq_add, ← two_mul, Finset.prod_const,
        Finset.card_univ, ← pow_add, ← two_mul, ← ENNReal.ofReal_pow (by positivity)]
    rw [MeasureTheory.Measure.addHaar_preimage_linearEquiv, hdetA, abs_one, ENNReal.ofReal_one, one_mul, hvol_box]
    have hpow : M ≤ (2 * R) ^ (2 * Fintype.card (InfinitePlace F)) := (by linarith [le_max_right 1 M] : M ≤ 2 * R).trans
      (le_self_pow₀ (by linarith [le_max_left 1 M]) (Nat.mul_pos two_pos Fintype.card_pos).ne')
    refine lt_of_lt_of_le ?_ (ENNReal.ofReal_le_ofReal hpow)
    rw [ENNReal.lt_ofReal_iff_toReal_lt hfin.ne]; simp [M]
  obtain ⟨⟨p, hpL⟩, hp0, hpbox⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hfund hsymm hconv hvol
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hpL
  have hspan_int : ∀ v ∈ Submodule.span ℤ (Set.range bF), ∃ a : 𝓞 F, (fun w ↦ realEmb w (a : F)) = v := fun v hv ↦ by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hv
    have hc' := congrArg eR hc
    simp only [map_sum, map_zsmul, bF, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.apply_symm_apply] at hc'
    obtain ⟨a, ha⟩ := (NumberField.mixedEmbedding.mem_span_latticeBasis F).mp ((Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨c, hc'⟩)
    change NumberField.mixedEmbedding F (a : F) = eR v at ha
    have ha' := congrArg eR.symm ha; rw [eR.symm_apply_apply] at ha'
    exact ⟨a, funext fun w ↦ by
      have hwa : (NumberField.mixedEmbedding F (a : F)).1 ⟨w, IsTotallyReal.isReal w⟩ = v w := congrFun ha' w
      rwa [NumberField.mixedEmbedding.mixedEmbedding_apply_isReal] at hwa⟩
  have hfst : ∑ i, k (Sum.inl i) • bF i = p.1 := by
    simpa [-zsmul_eq_mul, bProd, Module.Basis.prod_apply, Fintype.sum_sum_type, Prod.fst_sum, Prod.smul_mk] using congrArg Prod.fst hk
  have hsnd : ∑ i, k (Sum.inr i) • bF i = p.2 := by
    simpa [-zsmul_eq_mul, bProd, Module.Basis.prod_apply, Fintype.sum_sum_type, Prod.snd_sum, Prod.smul_mk] using congrArg Prod.snd hk
  obtain ⟨c, hc⟩ := hspan_int p.1 ((Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨_, hfst⟩)
  obtain ⟨d, hd⟩ := hspan_int p.2 ((Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨_, hsnd⟩)
  refine ⟨c, d, ?_, fun w ↦ ?_⟩
  · by_contra! hcd; exact hp0 (Subtype.ext (Prod.ext (by rw [← hc, hcd.1]; ext; simp) (by rw [← hd, hcd.2]; ext; simp)))
  · have h1 : √(z w).im * p.1 w ∈ Set.Ioo (-R) R := hpbox.1 w trivial
    have h2 : (√(z w).im)⁻¹ * ((z w).re * p.1 w + p.2 w) ∈ Set.Ioo (-R) R := hpbox.2 w trivial
    rw [← hc] at h1; rw [← hc, ← hd] at h2; dsimp only at h1 h2
    have h1sq : (√(z w).im * realEmb w (c : F)) ^ 2 < R ^ 2 := by nlinarith [h1.1, h1.2]
    have h2sq : ((√(z w).im)⁻¹ * ((z w).re * realEmb w (c : F) + realEmb w (d : F))) ^ 2 < R ^ 2 := by nlinarith [h2.1, h2.2]
    have him : (z w).im ≠ 0 := (z w).im_pos.ne'
    have hnorm : Complex.normSq ((realEmb w (c : F) : ℂ) * (z w : ℂ) + (realEmb w (d : F) : ℂ)) / (z w).im =
        (√(z w).im * realEmb w (c : F)) ^ 2 + ((√(z w).im)⁻¹ * ((z w).re * realEmb w (c : F) + realEmb w (d : F))) ^ 2 := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (z w).im_pos.le]
      dsimp only [UpperHalfPlane.re, UpperHalfPlane.im] at him ⊢; field_simp; ring
    linarith

/-- **Dirichlet balancing by totally positive units.** There is a positive constant `c` depending
only on `F` such that any strictly positive tuple `y : InfinitePlace F → ℝ` can be balanced by a
totally positive unit `ε ∈ (𝓞_F)ˣ_+` so that
`c · (∏_v y_v)^{1/[F:ℚ]} ≤ τ_w(ε) · y_w` at every infinite place `w`. -/
theorem exists_totallyPositiveUnit_balance (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] :
    ∃ c : ℝ, 0 < c ∧ ∀ y : InfinitePlace F → ℝ, (∀ w, 0 < y w) →
      ∃ ε ∈ NumberField.totallyPositiveIntegerUnits (K := F),
        ∀ w : InfinitePlace F,
          c * (∏ v : InfinitePlace F, y v) ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) ≤
            realEmb w ((ε : 𝓞 F) : F) * y w := by
  classical
  let m := NumberField.Units.rank F
  let εi : Fin m → (𝓞 F)ˣ := fun i ↦ (NumberField.Units.fundSystem F i) ^ 2
  have hεi : ∀ i, εi i ∈ NumberField.totallyPositiveIntegerUnits (K := F) :=
    fun i ↦ NumberField.sq_mem_totallyPositiveIntegerUnits _
  let vi : Fin m → (InfinitePlace F → ℝ) := fun i w ↦ Real.log (realEmb w ((εi i : 𝓞 F) : F))
  have hlog : ∀ i w, vi i w = 2 * Real.log (w ((NumberField.Units.fundSystem F i : 𝓞 F) : F)) := fun i w ↦ by
    simp only [vi, εi, Units.val_pow_eq_pow_val, map_pow]
    rw [← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal w), Real.norm_eq_abs, ← sq_abs, Real.log_pow, Nat.cast_ofNat]; rfl
  have hvi_sum : ∀ i, ∑ w : InfinitePlace F, vi i w = 0 := fun i ↦ by
    have hsum := NumberField.Units.sum_mult_mul_log (NumberField.Units.fundSystem F i)
    simp_rw [hlog, ← Finset.mul_sum]
    rw [show ∑ w : InfinitePlace F, Real.log (w ((NumberField.Units.fundSystem F i : 𝓞 F) : F)) = 0 by simpa using hsum, mul_zero]
  let w₀ := NumberField.Units.dirichletUnitTheorem.w₀ (K := F)
  let res : (InfinitePlace F → ℝ) →ₗ[ℝ] NumberField.Units.dirichletUnitTheorem.logSpace F :=
    { toFun := fun f w ↦ f w.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hspan : Submodule.span ℝ (Set.range (fun i ↦ res (vi i))) = ⊤ := by
    rw [eq_top_iff, ← NumberField.Units.dirichletUnitTheorem.unitLattice_span_eq_top F, Submodule.span_le]
    rintro x hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
      ((NumberField.Units.basisUnitLattice F).mem_span (⟨x, hx⟩ : NumberField.Units.unitLattice F))
    have hmem : x ∈ Submodule.span ℝ (Set.range (fun i ↦
        (NumberField.Units.basisUnitLattice F i : NumberField.Units.dirichletUnitTheorem.logSpace F))) :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨fun i ↦ (c i : ℝ), by
        ext w; simpa [Finset.sum_apply, zsmul_eq_mul] using congrFun (congrArg Subtype.val hc) w⟩
    refine Submodule.span_le.mpr ?_ hmem
    rintro _ ⟨i, rfl⟩
    have hres : res (vi i) = (2 : ℝ) • (NumberField.Units.basisUnitLattice F i :
        NumberField.Units.dirichletUnitTheorem.logSpace F) := by
      ext w; rw [← NumberField.Units.logEmbedding_fundSystem F i]
      simpa [res, NumberField.Units.dirichletUnitTheorem.logEmbedding_component] using hlog i w.1
    simpa [hres, smul_smul] using Submodule.smul_mem
      (Submodule.span ℝ (Set.range fun j ↦ res (vi j))) (2⁻¹ : ℝ) (Submodule.subset_span (Set.mem_range_self i))
  let B : ℝ := ∑ i : Fin m, ∑ w : InfinitePlace F, |vi i w|
  refine ⟨Real.exp (-B), Real.exp_pos _, fun y hy ↦ ?_⟩
  let n : ℕ := Fintype.card (InfinitePlace F)
  let G : ℝ := (∏ v : InfinitePlace F, y v) ^ (1 / (n : ℝ))
  have hGpos : 0 < G := Real.rpow_pos_of_pos (Finset.prod_pos fun v _ ↦ hy v) _
  let z : InfinitePlace F → ℝ := fun w ↦ Real.log (y w / G)
  have hz_sum : ∑ w : InfinitePlace F, z w = 0 := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hlogG : Real.log G = (1 / (n : ℝ)) * ∑ v : InfinitePlace F, Real.log (y v) := by
      rw [Real.log_rpow (Finset.prod_pos fun v _ ↦ hy v), Real.log_prod fun v _ ↦ (hy v).ne']
    simp_rw [z, Real.log_div (hy _).ne' hGpos.ne', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hlogG]
    change (∑ w, Real.log (y w)) - (n : ℝ) * ((1 / (n : ℝ)) * ∑ v, Real.log (y v)) = 0
    rw [← mul_assoc, mul_one_div_cancel hn0, one_mul, sub_self]
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (hspan ▸ Submodule.mem_top : res z ∈ Submodule.span ℝ (Set.range (fun i ↦ res (vi i))))
  have hz_eq : z = ∑ i : Fin m, r i • vi i := by
    ext w; by_cases hw : w = w₀
    · subst hw
      have hsum_vi : ∑ u : InfinitePlace F, (∑ i : Fin m, r i • vi i) u = 0 := by
        simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.mul_sum, hvi_sum i, mul_zero]
      have hz' := hz_sum
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w₀)] at hz' hsum_vi
      have hcompl : ∑ u ∈ Finset.univ.erase w₀, z u = ∑ u ∈ Finset.univ.erase w₀, (∑ i : Fin m, r i • vi i) u :=
        Finset.sum_congr rfl fun u hu ↦ by simpa [res, Finset.sum_apply] using (congrFun hr ⟨u, Finset.ne_of_mem_erase hu⟩).symm
      linarith
    · simpa [res, Finset.sum_apply] using (congrFun hr ⟨w, hw⟩).symm
  let k : Fin m → ℤ := fun i ↦ -⌊r i⌋
  let ε : (𝓞 F)ˣ := ∏ i : Fin m, εi i ^ k i
  have hε : ε ∈ NumberField.totallyPositiveIntegerUnits (K := F) := Subgroup.prod_mem _ fun i _ ↦ Subgroup.zpow_mem _ (hεi i) _
  refine ⟨ε, hε, fun w ↦ ?_⟩
  have heps_pos : 0 < realEmb w ((ε : 𝓞 F) : F) :=
    (NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp hε)) w (IsTotallyReal.isReal w)
  have hlog_eps : Real.log (realEmb w ((ε : 𝓞 F) : F)) = ∑ i : Fin m, (k i : ℝ) * vi i w := by
    let φw : (𝓞 F)ˣ →* ℝˣ := Units.map ((realEmb w).toMonoidHom.comp (algebraMap (𝓞 F) F).toMonoidHom)
    have hzpow : ∀ (u : ℝˣ) (a : ℤ), Real.log ((u ^ a : ℝˣ) : ℝ) = (a : ℝ) * Real.log (u : ℝ) := fun u a ↦ by
      cases a; · simp [Real.log_pow]
      · simp [Real.log_pow, Real.log_inv]; ring
    change Real.log (φw ε : ℝ) = _
    rw [map_prod, Units.coe_prod, Real.log_prod fun i _ ↦ (φw (εi i ^ k i)).ne_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zpow, hzpow]; rfl
  have hdiff : Real.log (realEmb w ((ε : 𝓞 F) : F) * y w / G) = ∑ i : Fin m, (r i + (k i : ℝ)) * vi i w := by
    rw [mul_div_assoc, Real.log_mul heps_pos.ne' (div_pos (hy w) hGpos).ne', hlog_eps]
    change (∑ i : Fin m, (k i : ℝ) * vi i w) + z w = _
    rw [hz_eq]; simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have habs : |Real.log (realEmb w ((ε : 𝓞 F) : F) * y w / G)| ≤ B := by
    rw [hdiff]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hik : |r i + (k i : ℝ)| ≤ 1 := abs_le.mpr ⟨by have := Int.floor_le (r i); simp only [k, Int.cast_neg]; linarith,
      by have := Int.lt_floor_add_one (r i); simp only [k, Int.cast_neg]; linarith⟩
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hik).trans (Finset.single_le_sum (fun u _ ↦ abs_nonneg (vi i u)) (Finset.mem_univ w))
  have hbound := neg_le.mp ((neg_le_abs _).trans habs)
  rw [← Real.exp_le_exp, Real.exp_log (div_pos (mul_pos heps_pos (hy w)) hGpos)] at hbound
  exact (le_div_iff₀ hGpos).mp hbound

/-- **Completion of a nonzero integral pair to `SL₂(F)`.** Every nonzero pair `(c, d) ∈ 𝓞_F × 𝓞_F`
rescales by the inverse of a totally positive generator `α` of `(c, d) · t_cl` (with
`N(t_cl) ≤ N(α)`) to the bottom row of a matrix `γ ∈ SL₂(F)` whose finite-adelic image factors as
`diag(ϖ_cl, ϖ_cl⁻¹) · integralGL u` with `u ∈ GL₂(Ô)`. -/
theorem exists_sl2_completion_of_int_pair (P : PolarizationData F)
    {c d : 𝓞 F} (hcd : c ≠ 0 ∨ d ≠ 0) :
    ∃ (cl : NarrowClassGroup F) (γ : GL (Fin 2) F) (u : GL (Fin 2) (integralAdeles (𝓞 F) F)),
      γ.det = 1 ∧
      (∃ α : F, NumberField.IsTotallyPositive α ∧
        FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) ≤ Algebra.norm ℚ α ∧
        (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = α⁻¹ * (c : F) ∧
        (γ : Matrix (Fin 2) (Fin 2) F) 1 1 = α⁻¹ * (d : F)) ∧
      diagEmb γ =
        diagGL (idealIdele (P.t cl)) (idealIdele (P.t cl))⁻¹ * integralGL F (Fin 2) u := by
  let _ := ‹NumberField.IsTotallyReal F›
  let I : Ideal (𝓞 F) := Ideal.span {c, d}
  have hI0 : I ≠ ⊥ := fun hbot ↦ by
    rcases hcd with h | h <;> exact h (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (by simp)))
  let IF : (FractionalIdeal (𝓞 F)⁰ F)ˣ := FractionalIdeal.mk0 F ⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩
  let cl : NarrowClassGroup F := (NarrowClassGroup.mk IF)⁻¹
  have hmk1 : NarrowClassGroup.mk (IF * P.t cl) = 1 := by rw [map_mul, P.mk_t cl]; exact mul_inv_cancel _
  obtain ⟨αu, hαpos, hαeq⟩ := NumberField.mem_narrowPrincipalSubgroup.mp (NarrowClassGroup.mk_eq_one_iff.mp hmk1)
  have hαcoe : FractionalIdeal.spanSingleton (𝓞 F)⁰ (αu : F) =
      (IF : FractionalIdeal (𝓞 F)⁰ F) * (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← _root_.coe_toPrincipalIdeal, hαeq, Units.val_mul]
  let Pt : Submodule (𝓞 F) F := ((P.t cl : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
  let S : Submodule (𝓞 F) F :=
    { carrier := {z : F | ∃ x y : F, x ∈ Pt ∧ y ∈ Pt ∧ z = (c : F) * x + (d : F) * y}
      zero_mem' := ⟨0, 0, Pt.zero_mem, Pt.zero_mem, by simp⟩
      add_mem' := fun ⟨x₁, y₁, hx₁, hy₁, ha⟩ ⟨x₂, y₂, hx₂, hy₂, hb⟩ ↦
        ⟨x₁ + x₂, y₁ + y₂, Pt.add_mem hx₁ hx₂, Pt.add_mem hy₁ hy₂, by rw [ha, hb]; ring⟩
      smul_mem' := fun r _ ⟨x, y, hx, hy, ha⟩ ↦
        ⟨r • x, r • y, Pt.smul_mem r hx, Pt.smul_mem r hy, by rw [ha]; simp [Algebra.smul_def]; ring⟩ }
  have hmul_le_S : (((IF : FractionalIdeal (𝓞 F)⁰ F) * (P.t cl : FractionalIdeal (𝓞 F)⁰ F) :
      FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ≤ S := by
    rw [FractionalIdeal.coeToSubmodule_mul, Submodule.mul_le]
    intro r hr x hx
    obtain ⟨r₀, hr₀, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hr
    obtain ⟨u₁, u₂, rfl⟩ := Ideal.mem_span_pair.mp hr₀
    exact ⟨u₁ • x, u₂ • x, Pt.smul_mem u₁ hx, Pt.smul_mem u₂ hx, by simp [Algebra.smul_def]; ring⟩
  obtain ⟨x, y, hx, hy, hαxy⟩ := hmul_le_S (hαcoe ▸ FractionalIdeal.mem_spanSingleton_self _ _ :
    (αu : F) ∈ ((IF : FractionalIdeal (𝓞 F)⁰ F) * (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F))
  have hdet : y * ((αu : F)⁻¹ * (d : F)) + x * ((αu : F)⁻¹ * (c : F)) = 1 := by
    rw [show y * ((αu : F)⁻¹ * (d : F)) + x * ((αu : F)⁻¹ * (c : F)) = (αu : F)⁻¹ * ((c : F) * x + (d : F) * y) by ring,
      ← hαxy, inv_mul_cancel₀ αu.ne_zero]
  let γ : GL (Fin 2) F := Matrix.GeneralLinearGroup.mk'' !![y, -x; (αu : F)⁻¹ * c, (αu : F)⁻¹ * d] (by
    have : !![y, -x; (αu : F)⁻¹ * c, (αu : F)⁻¹ * d].det = 1 := by simpa using hdet
    simp [this])
  let ϖ := idealIdele (P.t cl)
  have hϖ : toFractionalIdeal ϖ = P.t cl := toFractionalIdeal_idealIdele (P.t cl)
  let g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (diagGL ϖ ϖ⁻¹)⁻¹ * diagEmb γ
  have hmem_inv : ∀ r ∈ I, (αu : F)⁻¹ * (r : F) ∈ ((P.t cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := fun r hr ↦ by
    have hinv : FractionalIdeal.spanSingleton (𝓞 F)⁰ (αu : F)⁻¹ *
        (IF : FractionalIdeal (𝓞 F)⁰ F) = ((P.t cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [← mul_one (FractionalIdeal.spanSingleton (𝓞 F)⁰ (αu : F)⁻¹ * (IF : FractionalIdeal (𝓞 F)⁰ F)),
        ← mul_inv_cancel₀ (P.t cl).ne_zero, mul_assoc (FractionalIdeal.spanSingleton (𝓞 F)⁰ (αu : F)⁻¹),
        ← mul_assoc (IF : FractionalIdeal (𝓞 F)⁰ F), ← hαcoe, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ αu.ne_zero, map_one, one_mul]
    exact hinv ▸ FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _)
      ((FractionalIdeal.mem_coeIdeal _).mpr ⟨r, hr, rfl⟩)
  have hg_int : ∀ i j, (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
    have hdiag_inv : (diagGL ϖ ϖ⁻¹)⁻¹ = diagGL ϖ⁻¹ ϖ := by
      apply inv_eq_of_mul_eq_one_right; ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL]
    have hc_mem := (algebraMap_mem_finiteAdelicIdeal_iff (P.t cl)⁻¹ _).mpr
      (Units.val_inv_eq_inv_val (P.t cl) ▸ hmem_inv c (Ideal.subset_span (by simp)))
    have hd_mem := (algebraMap_mem_finiteAdelicIdeal_iff (P.t cl)⁻¹ _).mpr
      (Units.val_inv_eq_inv_val (P.t cl) ▸ hmem_inv d (Ideal.subset_span (by simp)))
    have ha_mem := (algebraMap_mem_finiteAdelicIdeal_iff (P.t cl) y).mpr hy
    have hb_mem := (algebraMap_mem_finiteAdelicIdeal_iff (P.t cl) (-x)).mpr (Pt.neg_mem hx)
    rw [mem_finiteAdelicIdeal_iff ϖ hϖ] at ha_mem hb_mem
    rw [mem_finiteAdelicIdeal_iff ϖ⁻¹ (by rw [map_inv, hϖ]), inv_inv] at hc_mem hd_mem
    intro i j
    have hg_eq : g = diagGL ϖ⁻¹ ϖ * diagEmb γ := by rw [← hdiag_inv]
    rw [hg_eq]
    fin_cases i <;> fin_cases j <;>
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, diagGL, TauCeti.diagGL_apply,
        diagEmb, Matrix.GeneralLinearGroup.map_apply, γ]
    · simpa [mul_comm] using ha_mem
    · simpa [mul_comm] using hb_mem
    · simpa [mul_comm] using hc_mem
    · simpa [mul_comm] using hd_mem
  have hg_det : Matrix.GeneralLinearGroup.det g = 1 := by
    have hγdet : γ.det = 1 := Units.ext (by simp [γ]; linear_combination hdet)
    have hddet : Matrix.GeneralLinearGroup.det (diagGL ϖ ϖ⁻¹) = 1 :=
      Units.ext (by simp [diagGL, TauCeti.det_diagGL, Fin.prod_univ_two])
    rw [map_mul, map_inv, hddet, inv_one, one_mul, diagEmb, Matrix.GeneralLinearGroup.map_det, hγdet, map_one]
  have hg_inv_int : ∀ i j, (↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
    have hinv : (↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).adjugate := by
      rw [Matrix.coe_units_inv, Matrix.inv_def, ← Matrix.GeneralLinearGroup.val_det_apply,
        hg_det, Units.val_one, Ring.inverse_one, one_smul]
    intro i j; rw [hinv]; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, hg_int]
  obtain ⟨u, hu⟩ := (mem_range_integralGL_iff (K := F) (ι := Fin 2)).mpr ⟨hg_int, hg_inv_int⟩
  have hnorm : FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) ≤ Algebra.norm ℚ (αu : F) := by
    have hspan : FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (αu : F)) = Algebra.norm ℚ (αu : F) := by
      rw [FractionalIdeal.absNorm_span_singleton, abs_of_pos (norm_pos_of_isTotallyPositive αu.ne_zero hαpos)]
    rw [hαcoe, map_mul, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm] at hspan
    have hIpos : (1 : ℚ) ≤ Ideal.absNorm I := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI0))
    exact hspan ▸ le_mul_of_one_le_left (FractionalIdeal.absNorm_nonneg _) hIpos
  refine ⟨cl, γ, u, Units.ext (by simp [γ]; linear_combination hdet),
    ⟨(αu : F), hαpos, hnorm, by simp [γ], by simp [γ]⟩, ?_⟩
  rw [hu]; simp [g, ϖ]

/-- **Finite coset cover of `GL₂(Ô)` modulo `K(M)`.** For every nonzero integral ideal `M`,
`GL₂(Ô)` is covered by finitely many left cosets of the principal congruence level `K(M)`. -/
theorem exists_finset_integralGL_cover (M : Ideal (𝓞 F)) (hM : M ≠ ⊥) :
    ∃ U : Finset (GL (Fin 2) (integralAdeles (𝓞 F) F)),
      ∀ u : GL (Fin 2) (integralAdeles (𝓞 F) F),
        ∃ u₀ ∈ U, integralGL F (Fin 2) (u₀⁻¹ * u) ∈ principalLevel F (Fin 2) M := by
  classical
  let _ := ‹NumberField.IsTotallyReal F›
  have : Finite (𝓞 F ⧸ M) := Ideal.finiteQuotientOfFreeOfNeBot M hM
  have : Finite (integralAdeles (𝓞 F) F ⧸ completedIdeal F M) := finite_quotient_completedIdeal F hM
  let φ : GL (Fin 2) (integralAdeles (𝓞 F) F) →*
      GL (Fin 2) (integralAdeles (𝓞 F) F ⧸ completedIdeal F M) :=
    Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (completedIdeal F M))
  have : Fintype (Set.range φ) := Fintype.ofFinite _
  choose inv_fn hinv using fun y : Set.range φ ↦ y.2
  refine ⟨Finset.univ.image inv_fn, fun u ↦
    ⟨inv_fn ⟨φ u, Set.mem_range_self u⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩⟩
  rw [principalLevel_eq_map_ker]
  refine Subgroup.mem_map_of_mem _ ?_
  rw [MonoidHom.mem_ker, map_mul, map_inv, hinv ⟨φ u, Set.mem_range_self u⟩, inv_mul_cancel]

end Lib.HilbertModularForms
