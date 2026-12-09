module

public import Lib.HilbertModularForms.Analytic.FourierTorus
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareSeries
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareBounds
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareConvergence
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareSeriesHolomorphy
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj
import TauCeti.RingTheory.Henselian.Basic

/-!
# Cusp Boundedness of Hilbert Poincaré Series (`PoincareBounded`)

Proves `classicalModularForm_poincareSeries`: for `E : ExactCuspStabilizer Γ L M_hi hL U hU hUL`,
`2 ≤ [F : ℚ]`, even `k ≥ 6`, and totally positive `ν ∈ L`, `poincareSeries E k hk ν hνL` is bounded
along `atImInfty` at every cusp `γ₀ ∈ GL₂⁺(F)`, hence lies in `ClassicalModularFormSpace Γ k`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField UpperHalfPlane
open Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField Topology UpperHalfPlane Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section PoincareBounded

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section WithStabilizer

variable {Γ : Subgroup (GL (Fin 2) F)}
  {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
  {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
  {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
  {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}

/-- Any `Γ`-invariant weight-`k` function slashed by `γ₀ ∈ GL₂⁺(F)` is periodic under some ideal `I_per`. -/
lemma exists_isPeriodic_slash_of_cong (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    {k : ℤ} {φ : HilbertHalfSpace F → ℂ} (hmod : ∀ γ ∈ Γ, slash k γ φ = φ)
    {γ₀ : GL (Fin 2) F} (hγ₀ : γ₀ ∈ GL2Plus F) :
    ∃ I_per : (FractionalIdeal (𝓞 F)⁰ F)ˣ, IsPeriodic I_per (slash k γ₀ φ) := by
  have hM0 : E.M_cong.1 ≠ ⊥ := by
    simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero E.M_cong.2
  obtain ⟨M_c, hMc0, hMc_conj⟩ := exists_map_conj_principalLevel_le F (diagEmb γ₀⁻¹) hM0
  let I_per : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    FractionalIdeal.mk0 F ⟨M_c, mem_nonZeroDivisors_iff_ne_zero.mpr
      (by simpa [Ideal.zero_eq_bot] using hMc0)⟩
  refine ⟨I_per, fun β hβ z ↦ ?_⟩
  rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hβ
  obtain ⟨a, haM, rfl⟩ := hβ
  let γ_tr : GL (Fin 2) F := Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) F a)
  have hγ_tr_pos : γ_tr ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff]; simp [γ_tr, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have hγ_tr_mem : diagEmb γ_tr ∈ principalLevel F (Fin 2) M_c := by
    have heq : diagEmb γ_tr =
        Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] a) := by
      apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [γ_tr, diagEmb, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
    rw [heq]; exact (upperRightHom_algebraMap_mem_principalLevel_iff hMc0).mpr haM
  have hconj : γ₀ * γ_tr * γ₀⁻¹ ∈ Γ := by
    refine E.hcong_le _ (mul_mem (mul_mem hγ₀ hγ_tr_pos) (inv_mem hγ₀)) ?_
    simpa [map_mul, map_inv] using hMc_conj ⟨diagEmb γ_tr, hγ_tr_mem, rfl⟩
  have h1 : slash k γ_tr (slash k γ₀ φ) = slash k γ₀ φ := by
    rw [← slash_mul k hγ₀ hγ_tr_pos, show γ₀ * γ_tr = (γ₀ * γ_tr * γ₀⁻¹) * γ₀ by group,
      slash_mul k (E.hΓ_pos hconj) hγ₀, hmod _ hconj]
  have h2 := congrFun h1 z
  dsimp only [γ_tr] at h2
  rwa [slash_upperRightHom] at h2

/-- Norm of `automorphyFactor k α z` and product of imaginary parts for arbitrary `α ∈ GL₂⁺(F)`. -/
private lemma fiber_bound_general (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    {k : ℤ} (hk : Even k) {ν : F} (hνL : ν ∈ L) (hν_pos : NumberField.IsTotallyPositive ν)
    {γ₀ : GL (Fin 2) F} (hγ₀ : γ₀ ∈ GL2Plus F) :
    ∃ C_U : ℝ, 0 < C_U ∧
      ∀ (q : Quotient (rightCosetSetoid (cuspStab Γ))) (z : HilbertHalfSpace F),
        let α := (fiberRep q).1 * γ₀
        (∑' u : U, ‖automorphyFactor k γ₀ z *
            poincareTermQuot E k hk ν hνL (cosetFiberEquiv E (u, q)) (γ₀ • z)‖) ≤
          C_U * |(Algebra.norm ℚ (γ₀.det : F) : ℝ)| ^ ((k : ℝ) / 2 - 1 / Fintype.card (InfinitePlace F)) *
            (∏ w : InfinitePlace F, (z w).im) ^ (-(1 : ℝ) / Fintype.card (InfinitePlace F)) *
            (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (z w)‖) ^
              ((2 : ℝ) / Fintype.card (InfinitePlace F) - (k : ℝ)) := by
  obtain ⟨C_U, hCU_pos, hCU⟩ := tsum_norm_eF_orbit_le hν_pos
  refine ⟨C_U, hCU_pos, fun q z ↦ ?_⟩
  let α : GL (Fin 2) F := (fiberRep q).1 * γ₀
  let g : ℕ := Fintype.card (InfinitePlace F)
  have hdet_α : |(Algebra.norm ℚ (α.det : F) : ℝ)| = |(Algebra.norm ℚ (γ₀.det : F) : ℝ)| := by
    dsimp only [α]
    rw [map_mul, Units.val_mul, map_mul, Rat.cast_mul, abs_mul,
      E.hdet_norm _ (fiberRep q).2, one_mul]
  have hdet_pos : 0 < |(Algebra.norm ℚ (γ₀.det : F) : ℝ)| :=
    abs_pos.mpr (Rat.cast_ne_zero.mpr ((Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr
      γ₀.det.ne_zero))
  have hterm (u : U) :
      automorphyFactor k γ₀ z * poincareTermQuot E k hk ν hνL (cosetFiberEquiv E (u, q)) (γ₀ • z) =
        automorphyFactor k α z * eF (((u.1 : 𝓞 F) : F) * ν) (α • z) := by
    change slash k γ₀ (slash k (unitLift E u * fiberRep q).1 (eF ν)) z = _
    rw [← slash_mul k (E.hΓ_pos (unitLift E u * fiberRep q).2) hγ₀, Subgroup.coe_mul, mul_assoc,
      slash_mul k (E.hΓ_pos (unitLift E u).2) (mul_mem (E.hΓ_pos (fiberRep q).2) hγ₀),
      slash_unitLift_eF E hk ν u]
    rfl
  simp_rw [hterm, norm_mul, tsum_mul_left]
  have haut_norm : ‖automorphyFactor k α z‖ =
      |(Algebra.norm ℚ (γ₀.det : F) : ℝ)| ^ ((k : ℝ) / 2) *
        (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (z w)‖) ^ (-(k : ℝ)) := by
    unfold automorphyFactor detNormFactor
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      hdet_α, norm_prod]
    simp_rw [norm_zpow, Finset.prod_zpow, ← Real.rpow_intCast, Int.cast_neg]
  have him_prod : ∏ w : InfinitePlace F, ((α • z) w).im =
      |(Algebra.norm ℚ (γ₀.det : F) : ℝ)| * (∏ w : InfinitePlace F, (z w).im) /
        (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (z w)‖) ^ 2 := by
    have hw (w : InfinitePlace F) : ((α • z) w).im =
        |realEmb w (α.det : F)| * (z w).im / ‖UpperHalfPlane.denom (toGLReal w α) (z w)‖ ^ 2 := by
      rw [smul_apply, UpperHalfPlane.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
      congr 3
      change ((realEmb w).mapMatrix (α : Matrix (Fin 2) (Fin 2) F)).det = _
      rw [← RingHom.map_det]; rfl
    simp_rw [hw, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow,
      ← Finset.abs_prod, prod_realEmb_eq_norm, hdet_α]
  have him_pos : 0 < ∏ w : InfinitePlace F, (z w).im := Finset.prod_pos fun w _ ↦ (z w).im_pos
  have hden_pos : 0 < ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (z w)‖ :=
    Finset.prod_pos fun w _ ↦ norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ _)
  refine (mul_le_mul_of_nonneg_left (hCU U hU (α • z)).2 (norm_nonneg _)).trans_eq ?_
  rw [haut_norm, him_prod, Real.div_rpow (mul_nonneg hdet_pos.le him_pos.le) (sq_nonneg _),
    Real.mul_rpow hdet_pos.le him_pos.le, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul hden_pos.le,
    div_eq_mul_inv (|(Algebra.norm ℚ (γ₀.det : F) : ℝ)| ^ (-(1 : ℝ) / (g : ℝ)) * _),
    ← Real.rpow_neg hden_pos.le,
    show -((2 : ℕ) * (-(1 : ℝ) / (g : ℝ))) = (2 : ℝ) / (g : ℝ) by push_cast; ring]
  have hD : |(Algebra.norm ℚ (γ₀.det : F) : ℝ)| ^ ((k : ℝ) / 2) *
      |(Algebra.norm ℚ (γ₀.det : F) : ℝ)| ^ (-(1 : ℝ) / (g : ℝ)) =
      |(Algebra.norm ℚ (γ₀.det : F) : ℝ)| ^ ((k : ℝ) / 2 - 1 / (g : ℝ)) := by
    rw [← Real.rpow_add hdet_pos]; congr 1; ring
  have hden : (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (z w)‖) ^ (-(k : ℝ)) *
      (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (z w)‖) ^ ((2 : ℝ) / (g : ℝ)) =
      (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (z w)‖) ^ ((2 : ℝ) / (g : ℝ) - (k : ℝ)) := by
    rw [← Real.rpow_add hden_pos]; congr 1; ring
  rw [← hD, ← hden]; ring

/-- **Cusp boundedness and modularity:** `poincareSeries E k hk ν hνL` is a classical weight-`k`
modular form for `Γ` (bounded at every cusp `γ₀ ∈ GL₂⁺(F)`). -/
theorem classicalModularForm_poincareSeries (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    (hg : 2 ≤ Fintype.card (InfinitePlace F)) {k : ℤ} (hk : Even k) (hk6 : 6 ≤ k)
    {ν : F} (hνL : ν ∈ L) (hν_pos : NumberField.IsTotallyPositive ν) :
    ClassicalModularForm Γ k (poincareSeries E k hk ν hνL) := by
  refine ⟨(isHolomorphic_poincareSeries_and_rem E hg hk hk6 hνL hν_pos).2,
    fun γ hγ ↦ slash_poincareSeries E hg hk hk6 hνL hν_pos hγ, fun γ₀ hγ₀ ↦ ?_⟩
  obtain ⟨I_per, hper⟩ := exists_isPeriodic_slash_of_cong E
    (fun γ hγ ↦ slash_poincareSeries E hg hk hk6 hνL hν_pos hγ) hγ₀
  obtain ⟨B_re, hBre_nn, hshift⟩ := exists_addReal_re_le I_per
  obtain ⟨I₀, hI₀⟩ := exists_fracIdeal_entries_mem γ₀
  obtain ⟨C_U, hCU_pos, hfib⟩ := fiber_bound_general E hk hνL hν_pos hγ₀
  let g : ℕ := Fintype.card (InfinitePlace F)
  let I_prod : (FractionalIdeal (𝓞 F)⁰ F)ˣ := E.I_row * I₀
  let δ' : ℝ := (FractionalIdeal.absNorm (I_prod : FractionalIdeal (𝓞 F)⁰ F) : ℚ)
  have hδ'_pos : 0 < δ' := Rat.cast_pos.mpr <| lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
    (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I_prod)))
  let exp_rem : ℝ := (2 : ℝ) / (g : ℝ) - (k : ℝ) + 4
  have hexp_neg : exp_rem ≤ 0 := by
    have hg2 : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    have h2g : (2 : ℝ) / (g : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hg2
    have hk6' : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
    dsimp only [exp_rem]; linarith
  let zI : HilbertHalfSpace F := fun _ ↦ UpperHalfPlane.I
  let D_γ₀ : ℝ := ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w γ₀) (zI w)‖
  have hDγ₀_pos : 0 < D_γ₀ := Finset.prod_pos fun w _ ↦ norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ _)
  let K_box : ℝ := (Real.sqrt (2 + 2 * B_re ^ 2)) ^ (4 * g) * D_γ₀ ^ (-4 : ℤ)
  let D_norm : ℝ := |(Algebra.norm ℚ (γ₀.det : F) : ℝ)| ^ ((k : ℝ) / 2 - 1 / (g : ℝ))
  let K_non : ℝ := C_U * D_norm * (δ' ^ exp_rem * K_box)
  let maj : Quotient (rightCosetSetoid (cuspStab Γ)) → ℝ := fun q ↦
    if (((fiberRep q).1 * γ₀ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 then
      C_U * D_norm * (∏ w : InfinitePlace F,
        ‖(realEmb w (((((fiberRep q).1 * γ₀ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1) : F) : ℂ)‖) ^
          ((2 : ℝ) / (g : ℝ) - (k : ℝ))
    else
      K_non * (∏ w : InfinitePlace F,
        ‖UpperHalfPlane.denom (toGLReal w (fiberRep q).1) ((γ₀ • zI) w)‖) ^ (-4 : ℤ)
  have hmaj_sum : Summable maj := by
    have hbase : Summable fun q : Quotient (rightCosetSetoid (cuspStab Γ)) ↦
        K_non * (∏ w : InfinitePlace F,
          ‖UpperHalfPlane.denom (toGLReal w (fiberRep q).1) ((γ₀ • zI) w)‖) ^ (-4 : ℤ) := by
      have h1 := (summable_denom_inv_pow_four E (γ₀ • zI)).mul_left K_non
      refine h1.congr_cofinite ?_
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      refine (Set.finite_singleton (⟦1⟧ : Quotient (rightCosetSetoid (cuspStab Γ)))).subset fun q hq ↦ ?_
      by_contra hne
      apply hq
      rw [show fiberRep q = Quotient.out q from ite_eq_right hne]
    refine hbase.congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    have hsub : Set.Subsingleton {q : Quotient (rightCosetSetoid (cuspStab Γ)) |
        (((fiberRep q).1 * γ₀ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0} := by
      intro q₁ hq₁ q₂ hq₂
      rw [← fiberRep_mk q₁, ← fiberRep_mk q₂]
      refine Quotient.sound ?_
      change (((fiberRep q₁ * (fiberRep q₂)⁻¹).1 : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
      have hprod_eq : (fiberRep q₁ * (fiberRep q₂)⁻¹).1 =
          ((fiberRep q₁).1 * γ₀) * ((fiberRep q₂).1 * γ₀)⁻¹ := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv]; group
      rw [hprod_eq]
      have hinv := (upperTri_inv_entries hq₂).1
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hq₁, hinv]; ring
    refine hsub.finite.subset fun q hq ↦ ?_
    by_contra hne
    have hne' : (((fiberRep q).1 * γ₀ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0 := hne
    exact hq (by dsimp only [maj]; rw [ite_eq_right hne'])
  let C_tot : ℝ := ∑' q, maj q
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_tot, ?_⟩
  rw [Filter.Eventually, atImInfty, Filter.mem_comap]
  refine ⟨Set.pi Set.univ fun _ ↦ Set.Ici (1 : ℝ),
    Filter.pi_mem_pi Set.finite_univ fun _ _ ↦ Filter.Ici_mem_atTop 1, fun z hz ↦ ?_⟩
  obtain ⟨β, hβ, hre_bd⟩ := hshift z
  let z' := addReal β z
  have hz'_im (w : InfinitePlace F) : 1 ≤ (z' w).im := by
    simpa [z', addReal] using hz w (Set.mem_univ w)
  have hper_eq : slash k γ₀ (poincareSeries E k hk ν hνL) z =
      slash k γ₀ (poincareSeries E k hk ν hνL) z' := (hper β hβ z).symm
  change ‖slash k γ₀ (poincareSeries E k hk ν hνL) z‖ ≤ C_tot * ‖(1 : ℂ)‖
  rw [norm_one, mul_one, hper_eq]
  have hnorm_prod := summable_norm_poincareTermQuot_prod E hg hk hk6 hνL hν_pos (γ₀ • z')
  have hswap : Summable fun p : Quotient (rightCosetSetoid (cuspStab Γ)) × U ↦
      ‖poincareTermQuot E k hk ν hνL (cosetFiberEquiv E (p.2, p.1)) (γ₀ • z')‖ :=
    hnorm_prod.comp_injective (Equiv.prodComm _ U).injective
  have hinner_sum (q) := ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hswap).1 q
  have houter_norm := ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hswap).2
  have houter_sum : Summable fun q ↦ poincareFiber E k hk ν hνL q (γ₀ • z') :=
    Summable.of_norm_bounded houter_norm fun q ↦ norm_tsum_le_tsum_norm (hinner_sum q)
  have hle_sum : ‖slash k γ₀ (poincareSeries E k hk ν hνL) z'‖ ≤
      ∑' q, ∑' u : U, ‖automorphyFactor k γ₀ z' *
        poincareTermQuot E k hk ν hνL (cosetFiberEquiv E (u, q)) (γ₀ • z')‖ := by
    unfold slash poincareSeries
    rw [norm_mul]
    calc ‖automorphyFactor k γ₀ z'‖ * ‖∑' q, poincareFiber E k hk ν hνL q (γ₀ • z')‖
        ≤ ‖automorphyFactor k γ₀ z'‖ * ∑' q, ‖poincareFiber E k hk ν hνL q (γ₀ • z')‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
              (fun q ↦ norm_tsum_le_tsum_norm (hinner_sum q)) houter_norm)) (norm_nonneg _)
      _ ≤ ‖automorphyFactor k γ₀ z'‖ * ∑' q, ∑' u : U,
            ‖poincareTermQuot E k hk ν hνL (cosetFiberEquiv E (u, q)) (γ₀ • z')‖ := by
          refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum
            (fun q ↦ norm_tsum_le_tsum_norm (hinner_sum q))
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
              (fun q ↦ norm_tsum_le_tsum_norm (hinner_sum q)) houter_norm) houter_norm) (norm_nonneg _)
      _ = ∑' q, ∑' u : U, ‖automorphyFactor k γ₀ z' *
            poincareTermQuot E k hk ν hνL (cosetFiberEquiv E (u, q)) (γ₀ • z')‖ := by
          rw [← tsum_mul_left]; refine tsum_congr fun q ↦ by simp_rw [← tsum_mul_left, norm_mul]
  refine hle_sum.trans (Summable.tsum_le_tsum (fun q ↦ ?_)
    (by simp_rw [norm_mul, tsum_mul_left]; exact houter_norm.mul_left _) hmaj_sum)
  have him_prod_ge : 1 ≤ ∏ w : InfinitePlace F, (z' w).im := by
    have hgen : ∀ s : Finset (InfinitePlace F), (1 : ℝ) ≤ ∏ w ∈ s, (z' w).im := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact one_le_mul_of_one_le_of_one_le (hz'_im a) ih
    exact hgen Finset.univ
  have him_pow_le : (∏ w : InfinitePlace F, (z' w).im) ^ (-(1 : ℝ) / (g : ℝ)) ≤ 1 := by
    calc (∏ w : InfinitePlace F, (z' w).im) ^ (-(1 : ℝ) / (g : ℝ))
        ≤ (1 : ℝ) ^ (-(1 : ℝ) / (g : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one him_prod_ge (by
            have : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
            exact div_nonpos_of_nonpos_of_nonneg (by norm_num) this.le)
      _ = 1 := Real.one_rpow _
  let α : GL (Fin 2) F := (fiberRep q).1 * γ₀
  have hstep1 := (hfib q z').trans (by
    have hD_nn : 0 ≤ C_U * D_norm := mul_nonneg hCU_pos.le (Real.rpow_nonneg (abs_nonneg _) _)
    have hden_nn : 0 ≤ (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (z' w)‖) ^
        ((2 : ℝ) / (g : ℝ) - (k : ℝ)) := Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) _
    calc C_U * D_norm * (∏ w : InfinitePlace F, (z' w).im) ^ (-(1 : ℝ) / (g : ℝ)) *
            (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (z' w)‖) ^
              ((2 : ℝ) / (g : ℝ) - (k : ℝ))
        ≤ C_U * D_norm * 1 *
            (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (z' w)‖) ^
              ((2 : ℝ) / (g : ℝ) - (k : ℝ)) := by gcongr
      _ = C_U * D_norm * (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (z' w)‖) ^
            ((2 : ℝ) / (g : ℝ) - (k : ℝ)) := by ring)
  refine hstep1.trans ?_
  dsimp only [maj]
  split_ifs with h10
  · refine le_of_eq ?_; congr 2
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have h1 : UpperHalfPlane.denom (toGLReal w α) (z' w) =
        (realEmb w ((α : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) * (z' w : ℂ) +
        (realEmb w ((α : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ) := by
      simp [UpperHalfPlane.denom, toGLReal]
    rw [h1, show (α : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 from h10]; simp [α]
  · have hα10_mem : (α : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ (I_prod : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show (α : Matrix (Fin 2) (Fin 2) F) 1 0 =
          ((fiberRep q).1 : Matrix (Fin 2) (Fin 2) F) 1 0 * (γ₀ : Matrix (Fin 2) (Fin 2) F) 0 0 +
          ((fiberRep q).1 : Matrix (Fin 2) (Fin 2) F) 1 1 * (γ₀ : Matrix (Fin 2) (Fin 2) F) 1 0 by
        simp [α, Matrix.mul_apply, Fin.sum_univ_two]]
      change _ ∈ (E.I_row : FractionalIdeal (𝓞 F)⁰ F) * (I₀ : FractionalIdeal (𝓞 F)⁰ F)
      exact Submodule.add_mem _
        (FractionalIdeal.mul_mem_mul (E.hrow_mem _ (fiberRep q).2 1 0) (hI₀ 0 0))
        (FractionalIdeal.mul_mem_mul (E.hrow_mem _ (fiberRep q).2 1 1) (hI₀ 1 0))
    set D_z := ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (z' w)‖
    set D_I := ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w α) (zI w)‖
    have hDz_pos : 0 < D_z := Finset.prod_pos fun w _ ↦ norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ _)
    have hDI_pos : 0 < D_I := Finset.prod_pos fun w _ ↦ norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ _)
    have hshim : δ' ≤ D_z := by
      have h1 := denom_prod_ge_of_c_ne_zero hα10_mem h10 z'
      exact (le_mul_of_one_le_right hδ'_pos.le him_prod_ge).trans h1
    have hcmp : D_I ≤ (Real.sqrt (2 + 2 * B_re ^ 2)) ^ g * D_z := by
      dsimp only [g, D_I, D_z]
      rw [← Finset.card_univ, ← Finset.prod_const (b := Real.sqrt (2 + 2 * B_re ^ 2)),
        ← Finset.prod_mul_distrib]
      gcongr with w
      have h1 : UpperHalfPlane.denom (toGLReal w α) (zI w) =
          (realEmb w ((α : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) * Complex.I +
          (realEmb w ((α : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ) := by
        simp [UpperHalfPlane.denom, toGLReal, zI]
      have h2 : UpperHalfPlane.denom (toGLReal w α) (z' w) =
          (realEmb w ((α : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) * (z' w : ℂ) +
          (realEmb w ((α : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ) := by
        simp [UpperHalfPlane.denom, toGLReal]
      rw [h1, h2]
      exact norm_denom_I_le_of_re_le_im_ge _ _ B_re hBre_nn (z' w) (hre_bd w) (hz'_im w)
    have hDI_eq : D_I = (∏ w : InfinitePlace F,
        ‖UpperHalfPlane.denom (toGLReal w (fiberRep q).1) ((γ₀ • zI) w)‖) * D_γ₀ := by
      dsimp only [D_I, D_γ₀]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [show toGLReal w α = toGLReal w (fiberRep q).1 * toGLReal w γ₀ from map_mul _ _ _,
        upperHalfPlane_denom_mul _ _ (toGLReal_det_pos hγ₀ w), norm_mul]; rfl
    have hpow : D_z ^ ((2 : ℝ) / (g : ℝ) - (k : ℝ)) ≤
        δ' ^ exp_rem * K_box * (∏ w : InfinitePlace F,
          ‖UpperHalfPlane.denom (toGLReal w (fiberRep q).1) ((γ₀ • zI) w)‖) ^ (-4 : ℤ) := by
      have hsplit : D_z ^ ((2 : ℝ) / (g : ℝ) - (k : ℝ)) = D_z ^ exp_rem * D_z ^ (-4 : ℤ) := by
        rw [← Real.rpow_intCast D_z (-4 : ℤ), ← Real.rpow_add hDz_pos]
        congr 1; dsimp only [exp_rem]; push_cast; ring
      have h1 : D_z ^ exp_rem ≤ δ' ^ exp_rem :=
        Real.rpow_le_rpow_of_nonpos hδ'_pos hshim hexp_neg
      have h2 : D_z ^ (-4 : ℤ) ≤ (Real.sqrt (2 + 2 * B_re ^ 2)) ^ (4 * g) * D_I ^ (-4 : ℤ) := by
        rw [zpow_neg, zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, zpow_natCast]
        have hp4 : D_I ^ 4 ≤ ((Real.sqrt (2 + 2 * B_re ^ 2)) ^ g * D_z) ^ 4 :=
          pow_le_pow_left₀ hDI_pos.le hcmp 4
        rw [mul_pow, ← pow_mul, mul_comm g 4] at hp4
        rw [le_mul_inv_iff₀ (pow_pos hDI_pos 4), inv_mul_eq_div, div_le_iff₀ (pow_pos hDz_pos 4)]
        linarith
      rw [hDI_eq, mul_zpow] at h2
      rw [hsplit]
      calc D_z ^ exp_rem * D_z ^ (-4 : ℤ)
          ≤ δ' ^ exp_rem * ((Real.sqrt (2 + 2 * B_re ^ 2)) ^ (4 * g) *
              ((∏ w : InfinitePlace F,
                ‖UpperHalfPlane.denom (toGLReal w (fiberRep q).1) ((γ₀ • zI) w)‖) ^ (-4 : ℤ) *
                D_γ₀ ^ (-4 : ℤ))) := by gcongr
        _ = δ' ^ exp_rem * K_box * (∏ w : InfinitePlace F,
              ‖UpperHalfPlane.denom (toGLReal w (fiberRep q).1) ((γ₀ • zI) w)‖) ^ (-4 : ℤ) := by
            dsimp only [K_box]; ring
    calc C_U * D_norm * D_z ^ ((2 : ℝ) / (g : ℝ) - (k : ℝ))
        ≤ C_U * D_norm * (δ' ^ exp_rem * K_box * (∏ w : InfinitePlace F,
            ‖UpperHalfPlane.denom (toGLReal w (fiberRep q).1) ((γ₀ • zI) w)‖) ^ (-4 : ℤ)) := by
          exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hCU_pos.le (Real.rpow_nonneg (abs_nonneg _) _))
      _ = K_non * (∏ w : InfinitePlace F,
            ‖UpperHalfPlane.denom (toGLReal w (fiberRep q).1) ((γ₀ • zI) w)‖) ^ (-4 : ℤ) := by
          dsimp only [K_non]; ring

end WithStabilizer

end PoincareBounded

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
