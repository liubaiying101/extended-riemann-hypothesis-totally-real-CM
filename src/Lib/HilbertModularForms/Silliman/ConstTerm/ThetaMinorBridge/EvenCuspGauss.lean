module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugCuspLocus
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugCuspWitness
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugNullMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspParity
public import Lib.HilbertModularForms.Silliman.Rationality.AugCuspCharacters
public import Lib.HilbertModularForms.Silliman.Rationality.AugCuspLimits
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Geometry.Engine.RMCuspLimitWitness
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspGaussNorm
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspPoisson
import Mathlib.Tactic.Lemma

/-!
# Even-Cusp `θ₀` Nonvanishing and `rmAugCuspCharLocus` Specialization

Combines `evenCusp_quad_mem_two_dual` with the Gauss-sum and Poisson summation lemmas
(`cuspGaussSum_ne_zero_iff`, `tendsto_slash_rmTwoTorsionTheta4_cNeZero`, `rmTwoTorsionTheta4_zero`,
`exists_finite_cusp_limit_rays`) to prove:
1. `cuspQuadChar_eq_zero_of_evenCusp`: `cuspQuadChar = 0` at every even cusp with `γ 1 0 ≠ 0`.
2. `exists_slash_theta0_pow4_tendsto_ne_zero` and `exists_slash_augNull_inl0_tendsto_ne_zero`:
   `slash (2 * 2^g) γ (rmAugNullCoords · (Sum.inl 0))` tends to a nonzero limit at `atImInfty` for
   every `IsEvenCuspMat P c γ` (both `γ 1 0 = 0` and `γ 1 0 ≠ 0`).
3. `eventually_theta0_ne_zero_of_evenCusp`: `θ₀(γ • τ, 0) ≠ 0` eventually along `atImInfty`.
4. `exists_augNull_slash_limit`: for `2 ≤ [F : ℚ]` and any `δ ∈ GL2Plus F`, all coordinates
   `slash (2 * 2^g) δ (rmAugNullCoords · j)` converge along `atImInfty` with nonzero `Sum.inr ()`.
5. `augCuspCharLocus_mem_chart_inl0_of_specializes` and
   `augCuspCharLocus_mem_chart_inr_of_specializes`: specialization inside `rmAugCuspCharLocus`
   preserves membership in `D₊(Sum.inl 0)` and `D₊(Sum.inr ())`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits NumberField NumberField.InfinitePlace
  New
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Silliman.Rationality
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section EvenCuspLimits

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma automorphyFactor_mul_nat_aux (k : ℤ) (m : ℕ) (γ : GL (Fin 2) F)
    (τ : HilbertHalfSpace F) :
    automorphyFactor (k * m) γ τ = automorphyFactor k γ τ ^ m := by
  induction m with
  | zero => simp [automorphyFactor, detNormFactor]
  | succ m ih =>
    have h := congrFun (slash_add_weight (k * m) k γ (fun _ ↦ 1) (fun _ ↦ 1)) τ
    simp only [slash, mul_one] at h
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, pow_succ, ← ih, h]

/-- At an even cusp `γ` with `γ 1 0 ≠ 0`, the quadratic character `cuspQuadChar` for `n = 1`
vanishes identically. -/
theorem cuspQuadChar_eq_zero_of_evenCusp {P : PolarizationData F} {p0 : ℕ} {e : F}
    {c : NarrowClassGroup F} (he : IsOddPolChoice (P.t c) p0 e)
    {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P c γ)
    (hc : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0) :
    cuspQuadChar (ne_zero_of_isTotallyPositive he.2.1) (n := 1) one_ne_zero
        ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 / (γ : Matrix (Fin 2) (Fin 2) F) 1 0) = 0 := by
  let he0 := ne_zero_of_isTotallyPositive he.2.1
  let ac := (γ : Matrix (Fin 2) (Fin 2) F) 0 0 / (γ : Matrix (Fin 2) (Fin 2) F) 1 0
  ext x
  induction x using Submodule.Quotient.induction_on with | _ h =>
  have hhac : e * ac * (h.1 : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 := cuspBaseUnit_mul_ac_le_dual he0 (n := 1) one_ne_zero ac
      (FractionalIdeal.mem_singleton_mul.mpr ⟨(h.1 : F), h.2, rfl⟩)
    simpa [Nat.cast_one, one_mul] using h1
  have hhalf : (2 : F)⁻¹ * (e * ac * (h.1 : F) ^ 2) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    evenCusp_quad_mem_two_dual he hγ hc h.1 hhac
  have hq : ((dualIntTrace (cusp_quad_mem_dual he0 (n := 1) one_ne_zero ac h) : ℤ) : ℚ) =
      ((2 * dualIntTrace hhalf : ℤ) : ℚ) := by
    push_cast
    rw [dualIntTrace_eq, dualIntTrace_eq,
      show (1 : F) * e * (h.1 : F) ^ 2 * ac =
          (2 : ℚ) • ((2 : F)⁻¹ * (e * ac * (h.1 : F) ^ 2)) by
        rw [Algebra.smul_def, map_ofNat, one_mul,
          ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]; ring,
      map_smul, smul_eq_mul]
  have hz : dualIntTrace (cusp_quad_mem_dual he0 (n := 1) one_ne_zero ac h) =
      2 * dualIntTrace hhalf := by exact_mod_cast hq
  change (dualIntTrace (cusp_quad_mem_dual he0 (n := 1) one_ne_zero ac h) : ZMod 2) = 0
  rw [hz]; push_cast; simp [show (2 : ZMod 2) = 0 from rfl]

/-- For every 2-adically even cusp matrix `γ`, `slash 2 γ (θ₀(·, 0)⁴)` converges along `atImInfty`
to a nonzero complex limit. -/
theorem exists_slash_theta0_pow4_tendsto_ne_zero {P : PolarizationData F} {p0 : ℕ} {e : F}
    {c : NarrowClassGroup F} (he : IsOddPolChoice (P.t c) p0 e) {r : ℕ} (hr : Odd r)
    {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P c γ) :
    ∃ L : ℂ, L ≠ 0 ∧
      Tendsto (slash 2 γ (fun τ ↦ rmLevelThetaCoord (P.t c) e 1 r τ 0 0 ^ 4))
        (atImInfty (F := F)) (𝓝 L) := by
  by_cases hc : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
  · have hdet_eq : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 1 1 =
        (γ.det : F) := by
      have h := Matrix.det_fin_two (γ : Matrix (Fin 2) (Fin 2) F)
      rw [hc, mul_zero, sub_zero] at h; exact h.symm
    have hd_ne : (γ : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 :=
      fun h0 ↦ γ.det.ne_zero (by rw [← hdet_eq, h0, mul_zero])
    let caf : ℂ := detNormFactor 2 γ *
      ∏ w : InfinitePlace F, (realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ) ^ (-(2 : ℤ))
    have haf_const (τ : HilbertHalfSpace F) : automorphyFactor 2 γ τ = caf := by
      simp [caf, automorphyFactor, toGLReal, UpperHalfPlane.denom, hc]
    have hcaf_ne : caf ≠ 0 := by
      refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun w _ ↦
        zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hd_ne)))
      rw [detNormFactor, Complex.ofReal_ne_zero]
      have hnorm_ne : (Algebra.norm ℚ (γ.det : F) : ℝ) ≠ 0 := by
        rw [Rat.cast_ne_zero]; exact Algebra.norm_ne_zero_iff.mpr γ.det.ne_zero
      exact (Real.rpow_pos_of_pos (abs_pos.mpr hnorm_ne) _).ne'
    have hsmul_inf : Tendsto (fun τ : HilbertHalfSpace F ↦ γ • τ) atImInfty atImInfty := by
      rw [atImInfty, Filter.tendsto_comap_iff, Filter.tendsto_pi]
      intro w
      have him : Tendsto (fun τ : HilbertHalfSpace F ↦ (τ w).im) atImInfty atTop :=
        (Filter.tendsto_pi.mp (Filter.tendsto_comap :
          Tendsto (fun τ : HilbertHalfSpace F ↦ fun v ↦ (τ v).im) atImInfty
            (Filter.pi fun _ ↦ atTop))) w
      have hdet : 0 < realEmb w (γ.det : F) := realEmb_det_pos_of_mem_GL2Plus hγ.1 w
      have hdw : realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 1) ≠ 0 :=
        mt (map_eq_zero (realEmb w)).mp hd_ne
      have had : realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 0 0) /
            realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 1) =
          realEmb w (γ.det : F) / (realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 1)) ^ 2 := by
        have hm : realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 0 0) *
            realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 1) = realEmb w (γ.det : F) := by
          rw [← map_mul, hdet_eq]
        field_simp [hdw]; linarith
      have hpos : 0 < realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 0 0) /
          realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 1) := by rw [had]; positivity
      have him_eq : (fun τ : HilbertHalfSpace F ↦ ((γ • τ) w).im) = fun τ ↦
          (realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 0 0) /
            realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 1)) * (τ w).im := by
        ext τ
        rw [show ((γ • τ) w).im = (((γ • τ) w : ℂ)).im from rfl, smul_apply,
          UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hγ.1 w)]
        have hsplit : UpperHalfPlane.num (toGLReal w γ) (τ w) /
              UpperHalfPlane.denom (toGLReal w γ) (τ w) =
            ((realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 0 0) /
              realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 1) : ℝ) : ℂ) * (τ w : ℂ) +
              ((realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 0 1) /
                realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 1) : ℝ) : ℂ) := by
          simp only [toGLReal, UpperHalfPlane.num, UpperHalfPlane.denom,
            Matrix.GeneralLinearGroup.map_apply, hc, map_zero, Complex.ofReal_zero,
            zero_mul, zero_add]
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hdw]
        rw [hsplit, Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, UpperHalfPlane.coe_im]
      exact him_eq ▸ him.const_mul_atTop hpos
    have hθ : Tendsto (fun τ ↦ rmLevelThetaCoord (P.t c) e 1 r τ 0 0 ^ 4) atImInfty (𝓝 1) := by
      simpa [rmCuspLimitVec_zero] using
        (tendsto_rmLevelThetaCoord_zero_atImInfty (P.t c) he odd_one hr 0).pow 4
    refine ⟨caf * 1, by simpa using hcaf_ne, ?_⟩
    have hfn : slash 2 γ (fun τ ↦ rmLevelThetaCoord (P.t c) e 1 r τ 0 0 ^ 4) =
        fun τ ↦ caf * rmLevelThetaCoord (P.t c) e 1 r (γ • τ) 0 0 ^ 4 :=
      funext fun τ ↦ by rw [slash, haf_const]
    rw [hfn]
    exact (hθ.comp hsmul_inf).const_mul caf
  · obtain ⟨C_γ, hC_ne, hlim⟩ :=
      tendsto_slash_rmTwoTorsionTheta4_cNeZero (P.t c) he odd_one hr hγ.1 hc
    let ac := (γ : Matrix (Fin 2) (Fin 2) F) 0 0 / (γ : Matrix (Fin 2) (Fin 2) F) 1 0
    have hG_ne : cuspGaussSum (P.t c) he 1 r odd_one ac 0 ≠ 0 := by
      rw [cuspGaussSum_ne_zero_iff (P.t c) he odd_one ac 0, map_zero]
      exact (cuspQuadChar_eq_zero_of_evenCusp he hγ hc).symm
    refine ⟨C_γ * cuspGaussSum (P.t c) he 1 r odd_one ac 0 ^ 4,
      mul_ne_zero hC_ne (pow_ne_zero 4 hG_ne), ?_⟩
    simpa only [rmTwoTorsionTheta4_zero] using hlim 0

/-- For every 2-adically even cusp matrix `γ`, `slash (2 * 2^g) γ (rmAugNullCoords · (Sum.inl 0))`
converges along `atImInfty` to a nonzero complex limit. -/
theorem exists_slash_augNull_inl0_tendsto_ne_zero {P : PolarizationData F} {p0 : ℕ} {e : F}
    {c : NarrowClassGroup F} (he : IsOddPolChoice (P.t c) p0 e) {r : ℕ} (hr : Odd r)
    {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P c γ) :
    ∃ L : ℂ, L ≠ 0 ∧
      Tendsto (slash ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) γ
          (fun τ ↦ rmAugNullCoords (P.t c) e 1 r τ (Sum.inl 0)))
        (atImInfty (F := F)) (𝓝 L) := by
  obtain ⟨L, hL, hlim⟩ := exists_slash_theta0_pow4_tendsto_ne_zero he hr hγ
  let g := Module.finrank ℚ F
  refine ⟨L ^ (2 ^ g), pow_ne_zero _ hL, ?_⟩
  have hfn : slash ((2 * 2 ^ g : ℕ) : ℤ) γ (fun τ ↦ rmAugNullCoords (P.t c) e 1 r τ (Sum.inl 0)) =
      fun τ ↦ (slash 2 γ (fun τ' ↦ rmLevelThetaCoord (P.t c) e 1 r τ' 0 0 ^ 4) τ) ^ (2 ^ g) := by
    funext τ
    simp only [slash, rmAugNullCoords, mul_pow, ← pow_mul]
    congr 1
    rw [show ((2 * 2 ^ g : ℕ) : ℤ) = (2 : ℤ) * ((2 ^ g : ℕ) : ℤ) by push_cast; ring]
    exact automorphyFactor_mul_nat_aux 2 (2 ^ g) γ τ
  rw [hfn]
  exact hlim.pow (2 ^ g)

/-- For every 2-adically even cusp matrix `γ`, `θ₀(γ • τ, 0) ≠ 0` eventually along `atImInfty`. -/
theorem eventually_theta0_ne_zero_of_evenCusp {P : PolarizationData F} {p0 : ℕ} {e : F}
    {c : NarrowClassGroup F} (he : IsOddPolChoice (P.t c) p0 e) {r : ℕ} (hr : Odd r)
    {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P c γ) :
    ∀ᶠ τ : HilbertHalfSpace F in atImInfty, rmLevelThetaCoord (P.t c) e 1 r (γ • τ) 0 0 ≠ 0 := by
  obtain ⟨L, hL, hlim⟩ := exists_slash_theta0_pow4_tendsto_ne_zero he hr hγ
  filter_upwards [hlim.eventually_ne hL] with τ hτ h0
  apply hτ
  simp [slash, h0]

/-- For `2 ≤ [F : ℚ]` and any `δ ∈ GL2Plus F`, all augmented theta-null coordinates
`slash (2 * 2^g) δ (rmAugNullCoords · j)` converge along `atImInfty` with nonzero `Sum.inr ()`. -/
theorem exists_augNull_slash_limit (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    {p0 : ℕ} {e : F} (cl : NarrowClassGroup F) (he : IsOddPolChoice (P.t cl) p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r)
    {δ : GL (Fin 2) F} (hδ : δ ∈ GL2Plus F) :
    ∃ v : RMLevelIndex (P.t cl) e (r * r * n) ⊕ Unit → ℂ,
      v (Sum.inr ()) ≠ 0 ∧
      ∀ j, Tendsto (slash ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) δ
          (fun τ ↦ rmAugNullCoords (P.t cl) e n r τ j))
        (atImInfty (F := F)) (𝓝 (v j)) := by
  have hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide)
      (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'))
      (odd_polDegree_of_isOddPolChoice he).pos.ne'
  obtain ⟨_, L, hL_ne, -, hcov⟩ := exists_finite_cusp_limit_rays hF P cl he hn hr hr1 hM
  obtain ⟨ν, c, hc_ne, hlim⟩ := hcov δ hδ
  exact ⟨fun j ↦ c * L ν j, mul_ne_zero hc_ne (hL_ne ν), hlim⟩

end EvenCuspLimits

section CuspLocusSpecialization

open scoped Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra

private lemma augCuspCharClosed_mem_chart_inl0_of_specializes
    {O : Type} [CommRing O] {T : Type} [AddCommGroup T]
    {H : AddSubgroup T} {a : T} {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    {x_gen x_cl : (ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) : Scheme.{0})}
    (hx_gen : x_gen ∈ augCuspCharClosed O H a m m') (hsp : x_gen ⤳ x_cl)
    (h0_gen : (prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ ProjSpace (T ⊕ Unit)) x_gen ∈
      (ProjSpace.hyperplaneBundle (T ⊕ Unit)).opens (Sum.inl (0 : T))) :
    (prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ ProjSpace (T ⊕ Unit)) x_cl ∈
      (ProjSpace.hyperplaneBundle (T ⊕ Unit)).opens (Sum.inl (0 : T)) := by
  let fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ ProjSpace (T ⊕ Unit) := prod.fst
  have h0_coset : (0 : T) ∈ a +ᵥ (H : Set T) :=
    by_contra fun hn ↦ augCuspCharClosed_not_mem_chart_inl_of_notMem hx_gen hn h0_gen
  obtain ⟨h, hh, h0_eq⟩ := h0_coset
  have h0_add : a + h = 0 := h0_eq
  have hx_cl : x_cl ∈ augCuspCharClosed O H a m m' :=
    hsp.mem_closed (isClosed_augCuspCharClosed O H a m m') hx_gen
  have ha_cl : fst x_cl ∈ (ProjSpace.hyperplaneBundle (T ⊕ Unit)).opens (Sum.inl a) :=
    augCuspCharClosed_subset_chart_a O H a hm hm' hx_cl
  intro h0_not
  let I := (fst x_cl).asHomogeneousIdeal.toIdeal
  have hX0 : MvPolynomial.X (Sum.inl (0 : T)) ∈ I := by
    simpa [ProjSpace.hyperplaneBundle, ProjectiveSpectrum.mem_basicOpen, I] using h0_not
  have hgen_mem :
      (MvPolynomial.X (Sum.inl (a + h)) * MvPolynomial.X (Sum.inl (a + (-h)))) ^ m -
        (MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inl (a + (h + (-h))))) ^ m ∈ I :=
    hx_cl (Ideal.subset_span (Or.inl (Or.inr ⟨⟨h, hh⟩, ⟨-h, H.neg_mem hh⟩, rfl⟩)))
  rw [h0_add, add_neg_cancel, add_zero] at hgen_mem
  have hpow_a : (MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inl a)) ^ m ∈ I := by
    have hlhs : (MvPolynomial.X (Sum.inl (0 : T)) * MvPolynomial.X (Sum.inl (a + -h))) ^ m ∈ I :=
      I.pow_mem_of_mem (I.mul_mem_right _ hX0) m hm
    simpa using I.sub_mem hlhs hgen_mem
  have hXa : MvPolynomial.X (Sum.inl a) ∈ I :=
    ((fst x_cl).isPrime.mem_or_mem ((fst x_cl).isPrime.mem_of_pow_mem m hpow_a)).elim id id
  exact ha_cl hXa

/-- Inside `rmAugCuspCharLocus O T`, specialization preserves membership in `D₊(Sum.inl 0)`. -/
theorem augCuspCharLocus_mem_chart_inl0_of_specializes
    {O : Type} [CommRing O] {T : Type} [AddCommGroup T] [Fintype T]
    {x_gen x_cl : (ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) : Scheme.{0})}
    (hx_gen : x_gen ∈ rmAugCuspCharLocus O T) (hsp : x_gen ⤳ x_cl)
    (h0_gen : (prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ ProjSpace (T ⊕ Unit)) x_gen ∈
      (ProjSpace.hyperplaneBundle (T ⊕ Unit)).opens (Sum.inl (0 : T))) :
    (prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ ProjSpace (T ⊕ Unit)) x_cl ∈
      (ProjSpace.hyperplaneBundle (T ⊕ Unit)).opens (Sum.inl (0 : T)) := by
  rcases hx_gen with hstar | hchar
  · exact absurd h0_gen (fun h ↦ h (hstar (Ideal.subset_span ⟨(0 : T), rfl⟩)))
  · simp only [Set.mem_iUnion] at hchar
    obtain ⟨H, -, a, hxH⟩ := hchar
    exact augCuspCharClosed_mem_chart_inl0_of_specializes
      (by have := Fintype.card_pos (α := T); omega)
      (by have := Fintype.card_pos (α := T); omega) hxH hsp h0_gen

/-- Inside `rmAugCuspCharLocus O T`, specialization preserves membership in `D₊(Sum.inr ())`. -/
theorem augCuspCharLocus_mem_chart_inr_of_specializes
    {O : Type} [CommRing O] {T : Type} [AddCommGroup T] [Fintype T]
    {x_gen x_cl : (ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) : Scheme.{0})}
    (hx_gen : x_gen ∈ rmAugCuspCharLocus O T) (hsp : x_gen ⤳ x_cl)
    (hr_gen : (prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ ProjSpace (T ⊕ Unit)) x_gen ∈
      (ProjSpace.hyperplaneBundle (T ⊕ Unit)).opens (Sum.inr ())) :
    (prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ ProjSpace (T ⊕ Unit)) x_cl ∈
      (ProjSpace.hyperplaneBundle (T ⊕ Unit)).opens (Sum.inr ()) := by
  let fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ ProjSpace (T ⊕ Unit) := prod.fst
  rcases hx_gen with hstar | hchar
  · have hstar_cl : x_cl ∈ rmAugStarClosed O T :=
      hsp.mem_closed (isClosed_rmAugStarClosed O T) hstar
    obtain ⟨j, hj⟩ := (ProjSpace.hyperplaneBundle (T ⊕ Unit)).isOpenCover.exists_mem (fst x_cl)
    rcases j with s | ⟨⟩
    · exact absurd (hstar_cl (Ideal.subset_span ⟨s, rfl⟩)) hj
    · exact hj
  · simp only [Set.mem_iUnion] at hchar
    obtain ⟨H, -, a, hxH⟩ := hchar
    have hm : 0 < 2 * Fintype.card T := by have := Fintype.card_pos (α := T); omega
    have hm' : 0 < 8 * Fintype.card T := by have := Fintype.card_pos (α := T); omega
    have h0_gen : fst x_gen ∈ (ProjSpace.hyperplaneBundle (T ⊕ Unit)).opens (Sum.inl (0 : T)) := by
      intro h0_not
      let Ig := (fst x_gen).asHomogeneousIdeal.toIdeal
      have hX0 : MvPolynomial.X (Sum.inl (0 : T)) ∈ Ig := by
        simpa [ProjSpace.hyperplaneBundle, ProjectiveSpectrum.mem_basicOpen, Ig] using h0_not
      have hsub : MvPolynomial.X (Sum.inr ()) ^ (8 * Fintype.card T) -
          MvPolynomial.X (Sum.inl (0 : T)) ^ (8 * Fintype.card T) ∈ Ig :=
        hxH (Ideal.subset_span (Or.inr rfl))
      have hXr : MvPolynomial.X (Sum.inr ()) ∈ Ig :=
        (fst x_gen).isPrime.mem_of_pow_mem _
          (show MvPolynomial.X (Sum.inr ()) ^ (8 * Fintype.card T) ∈ Ig by
            simpa using Ig.add_mem hsub (Ig.pow_mem_of_mem hX0 _ hm'))
      exact hr_gen hXr
    have h0_cl := augCuspCharClosed_mem_chart_inl0_of_specializes hm hm' hxH hsp h0_gen
    have hxH_cl : x_cl ∈ augCuspCharClosed O H a (2 * Fintype.card T) (8 * Fintype.card T) :=
      hsp.mem_closed (isClosed_augCuspCharClosed O H a _ _) hxH
    intro hr_not
    let Ic := (fst x_cl).asHomogeneousIdeal.toIdeal
    have hXr : MvPolynomial.X (Sum.inr ()) ∈ Ic := by
      simpa [ProjSpace.hyperplaneBundle, ProjectiveSpectrum.mem_basicOpen, Ic] using hr_not
    have hsub : MvPolynomial.X (Sum.inr ()) ^ (8 * Fintype.card T) -
        MvPolynomial.X (Sum.inl (0 : T)) ^ (8 * Fintype.card T) ∈ Ic :=
      hxH_cl (Ideal.subset_span (Or.inr rfl))
    have hX0 : MvPolynomial.X (Sum.inl (0 : T)) ∈ Ic :=
      (fst x_cl).isPrime.mem_of_pow_mem _
        (show MvPolynomial.X (Sum.inl (0 : T)) ^ (8 * Fintype.card T) ∈ Ic by
          simpa using Ic.sub_mem (Ic.pow_mem_of_mem hXr _ hm') hsub)
    exact h0_cl hX0

end CuspLocusSpecialization

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
