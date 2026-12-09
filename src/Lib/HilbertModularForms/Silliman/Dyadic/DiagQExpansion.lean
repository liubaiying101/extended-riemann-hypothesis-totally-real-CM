module

public import Lib.HilbertModularForms.FiniteDim.FourierTail
public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
public import Lib.HilbertModularForms.Silliman.Dyadic.DiagLevelCusp
public import Lib.HilbertModularForms.Silliman.Dyadic.DiagRestrictForm
public import Mathlib.NumberTheory.ModularForms.QExpansion
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Lib.HilbertModularForms.Hecke.CuspConstantTerms
import Lib.HilbertModularForms.Silliman.W1PUnramHelper
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Exact `q`-Expansion and `γ·∞` Constant Term of Diagonal Restriction

Proves:
- `diagRestrictForm_qExpansion`: exact `q`-expansion at `∞` of `diagRestrictForm` via dominated
  convergence on `[0, 1]`.
- `diagRestrictForm_W1_constTerm_gamma_eq_zero`: `Tendsto (diagRestrictForm(W₁) ∣[g] γ) atImInfty (𝓝 0)`
  at `γ = gammaLowerTwoPow b`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

open Complex Filter IsDedekindDomain ModularForm NumberField NumberField.InfinitePlace
  UpperHalfPlane TauCeti.GlobalNumberFields Lib.HilbertModularForms Lib.HilbertModularForms.Silliman
open scoped Matrix MatrixGroups ModularForm nonZeroDivisors NumberField Topology

section DiagQExpansion

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The finite set of totally positive algebraic integers `b ∈ 𝓞_F` with `Tr_{F/ℚ}(b) = n`. -/
def diagTraceFiber (P : PolarizationData F) (hP : P.t 1 = 1) (n : ℕ) : Finset F :=
  ((finite_dual_pos_trace_le (periodIdeal P 1) (n : ℝ)).subset fun b hb ↦ by
    refine ⟨(dual_periodIdeal P 1).symm ▸ (hP ▸ hb.1), Or.inr hb.2.1, ?_⟩
    exact le_of_eq hb.2.2).toFinset
    (s := {b : F | b ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧ NumberField.IsTotallyPositive b ∧
      ∑ w : InfinitePlace F, realEmb w b = (n : ℝ)})

theorem mem_diagTraceFiber (P : PolarizationData F) (hP : P.t 1 = 1) (n : ℕ) (b : F) :
    b ∈ diagTraceFiber P hP n ↔
      b ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧ NumberField.IsTotallyPositive b ∧
      ∑ w : InfinitePlace F, realEmb w b = (n : ℝ) := by
  simp [diagTraceFiber]

private theorem trace_eq_sum_realEmb_real (b : F) :
    (Algebra.trace ℚ F b : ℝ) = ∑ w : InfinitePlace F, realEmb w b := by
  have hC : ((Algebra.trace ℚ F b : ℚ) : ℂ) = ((∑ w : InfinitePlace F, realEmb w b : ℝ) : ℂ) := by
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.trace ℚ F b),
      _root_.trace_eq_sum_embeddings (L := F) ℂ (x := b),
      ← Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ b)
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ b) (fun _ ↦ rfl),
      ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ : F →+* ℂ ↦ φ b),
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hcard : (Finset.univ.filter fun φ : F →+* ℂ ↦ InfinitePlace.mk φ = w).card = 1 := by
      rw [InfinitePlace.card_filter_mk_eq, IsTotallyReal.mult_eq]
    have hmem : w.embedding ∈ Finset.univ.filter fun φ : F →+* ℂ ↦ InfinitePlace.mk φ = w := by
      simp [InfinitePlace.mk_embedding]
    rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun y hy ↦ Finset.card_le_one.mp hcard.le y hy _ hmem⟩,
      Finset.sum_singleton, ← InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal w)]
    rfl
  exact_mod_cast hC

/-- Exact `q`-expansion of the diagonal restriction `diagRestrictForm`:
* constant term = `(qExp P k f).const 1`,
* for `n ≥ 1`, `n`-th coefficient = finite trace sum `∑_{b ∈ 𝓞_F, b ≫ 0, Tr(b) = n} (qExp P k f).coeff (b)`. -/
theorem diagRestrictForm_qExpansion (P : PolarizationData F) (hP : P.t 1 = 1) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {N : ℕ} [NeZero N]
    (hN : ((N : 𝓞 F) : F) ∈ ((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
      (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F))
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    let Fcl := diagRestrictForm P hP hN hf
    (qExpansion 1 Fcl).coeff 0 = (qExp P k f).const 1 ∧
    ∀ n : ℕ, 1 ≤ n →
      (qExpansion 1 Fcl).coeff n =
        ∑ b ∈ diagTraceFiber P hP n, (qExp P k f).coeff (idealOfPosElem P 1 b) := by
  classical
  intro Fcl
  have hnf1 : normFactor P k 1 = 1 := by simp [normFactor, hP]
  have hdual1 : FractionalIdeal.dual ℤ ℚ (periodIdeal P 1 : FractionalIdeal (𝓞 F)⁰ F) = 1 := by
    rw [dual_periodIdeal, hP, Units.val_one]
  have htr_int (b : F) (hb : b ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
      ∃ m : ℤ, ∑ w : InfinitePlace F, realEmb w b = (m : ℝ) := by
    obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hb
    refine ⟨Algebra.trace ℤ (𝓞 F) a, ?_⟩
    rw [← trace_eq_sum_realEmb_real, ← Algebra.coe_trace_int (K := F) a]; simp
  let coeffN (n : ℕ) : ℂ :=
    if n = 0 then (qExp P k f).const 1
    else ∑ b ∈ diagTraceFiber P hP n, (qExp P k f).coeff (idealOfPosElem P 1 b)
  have hper : IsPeriodic (periodIdeal P 1) (component P 1 f) := fun β hβ z ↦ by
    have h := component_slash_eq P hf ((unipotentAdd_mem_Gamma_iff P 𝔫 1 β).mpr hβ)
    change slash k (Matrix.GeneralLinearGroup.upperRightHom β) (component P 1 f) = _ at h
    exact (slash_upperRightHom k β (component P 1 f) z).symm.trans (congrFun h z)
  have hunit : ∀ ε ∈ NumberField.totallyPositiveIntegerUnits (K := F),
      ∀ z, component P 1 f (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • z) =
        component P 1 f z := fun ε hε z ↦ by
    have hεpos := NumberField.mem_totallyPositiveIntegerUnits.mp hε
    have hnorm : Algebra.norm ℚ ((Units.map (algebraMap (𝓞 F) F).toMonoidHom ε : Fˣ) : F) = 1 := by
      simpa [← Algebra.coe_norm_int] using Units.norm_eq_one_of_isTotallyPositive ε hεpos
    have h := congrFun (component_slash_eq P hf (diag_unit_mem_Gamma P 𝔫 1 hε)) z
    have hdet : (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1).det =
        Units.map (algebraMap (𝓞 F) F).toMonoidHom ε := Units.ext (by simp [diagGLF])
    have hdn : detNormFactor k (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1) = 1 := by
      rw [detNormFactor, hdet, hnorm]; simp
    have hden (w : InfinitePlace F) :
        UpperHalfPlane.denom (toGLReal w (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1)) (z w) = 1 := by
      simp [UpperHalfPlane.denom, toGLReal, diagGLF, TauCeti.diagGL_apply]
    rw [slash, automorphyFactor, hdn, one_mul, Finset.prod_eq_one (fun w _ ↦ by rw [hden w, one_zpow]),
      one_mul] at h
    exact h
  have h1per : (1 : ℝ) ∈ (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    have hT : ModularGroup.T ∈ CongruenceSubgroup.Gamma1 N := by
      rw [CongruenceSubgroup.Gamma1_mem]; refine ⟨?_, ?_, ?_⟩ <;> simp [ModularGroup.T]
    refine ⟨ModularGroup.T, hT, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.T]
  have hq_all (n : ℕ) : (qExpansion 1 Fcl).coeff n = coeffN n := by
    have hq_int := ModularFormClass.qExpansion_coeff_eq_intervalIntegral Fcl zero_lt_one h1per n zero_lt_one
    rw [hq_int, show (1 : ℂ) / ((1 : ℝ) : ℂ) = 1 by simp, one_mul]
    let D := {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (periodIdeal P 1 : FractionalIdeal (𝓞 F)⁰ F)}
    have : Countable F := Countable.of_equiv _ (Module.finBasis ℚ F).equivFun.toEquiv.symm
    have : Countable D := Subtype.countable
    let zOf (u : ℝ) : HilbertHalfSpace F := fun _ ↦ ⟨(u : ℂ) + ((1 : ℝ) : ℂ) * Complex.I, by simp⟩
    let z0 : HilbertHalfSpace F := zOf 0
    have hsum0 := (hasSum_fourier (component_isHolomorphic P 1 hf) hper
      (component_isBigO P 1 hf) hunit z0).summable.norm
    have hqnorm (u : ℝ) : ‖1 / Function.Periodic.qParam 1 ((u : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) ^ n‖ =
        Real.exp (2 * Real.pi * n) := by
      simp only [Function.Periodic.qParam, one_div, norm_inv, norm_pow, Complex.norm_exp]
      rw [← Real.exp_natCast_mul, ← Real.exp_neg]
      congr 1; simp [Complex.mul_re]; ring
    have heF_eq (b : D) (u : ℝ) :
        (1 / Function.Periodic.qParam 1 ((u : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) ^ n) * eF b.1 (zOf u) =
          Complex.exp (2 * Real.pi * Complex.I *
            (((∑ w : InfinitePlace F, realEmb w b.1) - n : ℝ) : ℂ) * ((u : ℂ) + 1 * Complex.I)) := by
      simp only [Function.Periodic.qParam, one_div, eF, zOf, ← Complex.exp_natCast_mul,
        ← Complex.exp_neg, ← Complex.exp_add]
      congr 1
      have hsum : ∑ w : InfinitePlace F, (realEmb w b.1 : ℂ) * ((u : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) =
          ((∑ w : InfinitePlace F, realEmb w b.1 : ℝ) : ℂ) * ((u : ℂ) + 1 * Complex.I) := by
        rw [← Finset.sum_mul, Complex.ofReal_sum]; simp
      rw [hsum]; push_cast; ring
    have hnorm_eF (b : D) (u : ℝ) : ‖eF b.1 (zOf u)‖ = ‖eF b.1 z0‖ := by
      simp only [eF, zOf, z0, Complex.norm_exp]; congr 1
      simp [Complex.mul_re, Finset.mul_sum]
    let term (b : D) (u : ℝ) : ℂ :=
      (1 / Function.Periodic.qParam 1 ((u : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) ^ n) *
        (fourierCoeff (periodIdeal P 1) (component P 1 f) b.1 * eF b.1 (zOf u))
    have hterm_int (b : D) :
        (∫ u in (0 : ℝ)..1, term b u) =
          if ∑ w : InfinitePlace F, realEmb w b.1 = (n : ℝ) then
            fourierCoeff (periodIdeal P 1) (component P 1 f) b.1
          else 0 := by
      obtain ⟨m, hm⟩ := htr_int b.1 (hdual1 ▸ b.2)
      have hrewrite : ∀ u : ℝ, term b u =
          fourierCoeff (periodIdeal P 1) (component P 1 f) b.1 *
            Real.exp (-2 * Real.pi * (m - n : ℤ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((m - n : ℤ) : ℂ) * (u : ℂ)) := fun u ↦ by
        dsimp only [term]
        rw [mul_left_comm, heF_eq b u, hm]
        rw [mul_assoc (fourierCoeff (periodIdeal P 1) (component P 1 f) b.1)]
        congr 1
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
        have hII : (2 : ℂ) * ↑Real.pi * Complex.I * ((m - n : ℤ) : ℂ) * (1 * Complex.I) =
            -2 * ↑Real.pi * ((m - n : ℤ) : ℂ) := by
          linear_combination (2 * (Real.pi : ℂ) * ((m - n : ℤ) : ℂ)) * Complex.I_mul_I
        push_cast at hII ⊢; linear_combination hII
      simp_rw [hrewrite, intervalIntegral.integral_const_mul]
      by_cases hmn : m = n
      · subst hmn
        simp [hm]
      · have hne_real : ∑ w : InfinitePlace F, realEmb w b.1 ≠ (n : ℝ) := by
          rw [hm]; exact_mod_cast hmn
        have hne_z : ((m : ℂ) - (n : ℂ)) ≠ 0 := by
          have : ((m - (n : ℤ) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmn)
          simpa using this
        let c : ℂ := 2 * Real.pi * Complex.I * ((m - n : ℤ) : ℂ)
        have hc0 : c ≠ 0 := by
          simp [c, Real.pi_ne_zero, hne_z]
        have hint0 : (∫ u in (0 : ℝ)..1, Complex.exp (c * (u : ℂ))) = 0 := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x _ ↦ (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c).cexp.div_const c).congr_deriv
              (by simp [c]; field_simp [Real.pi_ne_zero, hne_z]))
            (Continuous.intervalIntegrable (by fun_prop) _ _)]
          have hexp : Complex.exp c = 1 := by
            simpa [c, mul_assoc, mul_comm, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I (m - n)
          simp [hexp]
        simp only [hne_real, ↓reduceIte]
        change fourierCoeff (periodIdeal P 1) (component P 1 f) b.1 * _ *
          (∫ u in (0 : ℝ)..1, Complex.exp (c * (u : ℂ))) = 0
        rw [hint0, mul_zero]
    have hhas : HasSum (fun b : D ↦ ∫ u in (0 : ℝ)..1, term b u)
        (∫ u in (0 : ℝ)..1, (1 / Function.Periodic.qParam 1 ((u : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) ^ n) *
          Fcl ⟨(u : ℂ) + ((1 : ℝ) : ℂ) * Complex.I, by simp⟩) := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      refine MeasureTheory.hasSum_integral_of_dominated_convergence
        (fun b _ ↦ Real.exp (2 * Real.pi * n) * ‖fourierCoeff (periodIdeal P 1) (component P 1 f) b.1 * eF b.1 z0‖)
        (fun b ↦ ?_) (fun b ↦ Filter.Eventually.of_forall fun u ↦ ?_)
        (Filter.Eventually.of_forall fun _ ↦ hsum0.mul_left _)
        (MeasureTheory.integrable_const _)
        (Filter.Eventually.of_forall fun u ↦ ?_)
      · refine Continuous.aestronglyMeasurable ?_
        have hrew : term b = fun u : ℝ ↦
            fourierCoeff (periodIdeal P 1) (component P 1 f) b.1 *
              Complex.exp (2 * Real.pi * Complex.I *
                (((∑ w : InfinitePlace F, realEmb w b.1) - n : ℝ) : ℂ) * ((u : ℂ) + 1 * Complex.I)) :=
          funext fun u ↦ by dsimp only [term]; rw [mul_left_comm, heF_eq]
        rw [hrew]; fun_prop
      · dsimp only [term]
        rw [norm_mul, hqnorm u, norm_mul, hnorm_eF b u, ← norm_mul]
      · exact (hasSum_fourier (component_isHolomorphic P 1 hf) hper
          (component_isBigO P 1 hf) hunit (zOf u)).mul_left _
    rw [← hhas.tsum_eq]
    simp_rw [hterm_int]
    have hsupp {b : F} (hb : fourierCoeff (periodIdeal P 1) (component P 1 f) b ≠ 0) :
        b = 0 ∨ NumberField.IsTotallyPositive b :=
      fourierCoeff_support_totallyPositive (component_isHolomorphic P 1 hf) hper
        (component_isBigO P 1 hf) hunit hb
    by_cases hn0 : n = 0
    · subst hn0
      have hts : (∑' b : D, if ∑ w : InfinitePlace F, realEmb w b.1 = (0 : ℝ) then
          fourierCoeff (periodIdeal P 1) (component P 1 f) b.1 else 0) =
          fourierCoeff (periodIdeal P 1) (component P 1 f) 0 := by
        rw [tsum_eq_single (⟨0, Submodule.zero_mem _⟩ : D)]
        · simp
        · intro b hb0
          split_ifs with htr
          · by_contra hfc
            have htp : NumberField.IsTotallyPositive b.1 :=
              (hsupp hfc).resolve_left fun h0 ↦ hb0 (Subtype.ext h0)
            have hpos : 0 < ∑ w : InfinitePlace F, realEmb w b.1 :=
              Finset.sum_pos (fun w _ ↦ NumberField.isTotallyPositive_iff.mp htp w (IsTotallyReal.isReal w))
                Finset.univ_nonempty
            linarith
          · rfl
      simp only [Nat.cast_zero]
      rw [hts]
      simp [coeffN, qExp, QExpansion.const, hnf1]
    · have hts : (∑' b : D, if ∑ w : InfinitePlace F, realEmb w b.1 = (n : ℝ) then
          fourierCoeff (periodIdeal P 1) (component P 1 f) b.1 else 0) =
          ∑ b ∈ diagTraceFiber P hP n, fourierCoeff (periodIdeal P 1) (component P 1 f) b := by
        let fEmb : {x : F // x ∈ diagTraceFiber P hP n} → D := fun x ↦
          ⟨x.1, hdual1.symm ▸ ((mem_diagTraceFiber P hP n x.1).mp x.2).1⟩
        let S : Finset D := (diagTraceFiber P hP n).attach.image fEmb
        rw [tsum_eq_sum (s := S) fun b hbS ↦ ?_]
        · dsimp only [S]
          rw [Finset.sum_image (f := fun b : D ↦
              if ∑ w : InfinitePlace F, realEmb w b.1 = (n : ℝ) then
                fourierCoeff (periodIdeal P 1) (component P 1 f) b.1
              else 0)
            (g := fEmb) (fun x _ y _ hxy ↦ Subtype.ext (congrArg (Subtype.val : D → F) hxy)),
            ← Finset.sum_attach (diagTraceFiber P hP n)]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hx := (mem_diagTraceFiber P hP n x.1).mp x.2
          simp [fEmb, hx.2.2]
        · split_ifs with htr
          · by_contra hfc
            apply hbS
            have htp : NumberField.IsTotallyPositive b.1 := by
              rcases hsupp hfc with h0 | htp
              · exfalso; simp [h0] at htr
                exact hn0 (Nat.cast_injective (R := ℝ) (by simpa using htr.symm))
              · exact htp
            have hmem : b.1 ∈ diagTraceFiber P hP n :=
              (mem_diagTraceFiber P hP n b.1).mpr ⟨hdual1 ▸ b.2, htp, htr⟩
            exact Finset.mem_image.mpr ⟨⟨b.1, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
          · rfl
      rw [hts]
      simp only [coeffN, hn0, ↓reduceIte]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb' := (mem_diagTraceFiber P hP n b).mp hb
      have hb0 : b ≠ 0 := fun h0 ↦ by
        have := NumberField.isTotallyPositive_iff.mp hb'.2.1 (Classical.arbitrary _) (IsTotallyReal.isReal _)
        simp [h0] at this
      set 𝔪 := idealOfPosElem P 1 b
      have hspec := idealOfPosElem_spec P 1 (hP.symm ▸ hb'.1) hb0
      have hc : posGeneratorClass 𝔪 = 1 := by
        have hmk : NarrowClassGroup.mk0 𝔪 = 1 := by
          rw [← NarrowClassGroup.mk_mk0]
          have hunit_i : FractionalIdeal.mk0 F 𝔪 = toPrincipalIdeal (𝓞 F) F (Units.mk0 b hb0) * (P.t 1)⁻¹ :=
            Units.ext (by simpa [FractionalIdeal.coe_mk0, coe_toPrincipalIdeal] using hspec)
          rw [hunit_i, map_mul, map_inv, P.mk_t, inv_one, mul_one,
            ← NarrowClassGroup.mkPrincipal_apply, NarrowClassGroup.mkPrincipal_eq_one_of_isTotallyPositive hb'.2.1]
        simp [posGeneratorClass, hmk]
      have hgen := posGenerator_spec P 𝔪
      have hsp : FractionalIdeal.spanSingleton (𝓞 F)⁰ b =
          FractionalIdeal.spanSingleton (𝓞 F)⁰ (posGenerator P 𝔪) := by
        rw [hgen.2, hc, hspec, mul_assoc, ← Units.val_inv_eq_inv_val, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, mul_one]
      obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hsp
      have hu' : ((u : 𝓞 F) : F) * b = posGenerator P 𝔪 := by
        simpa [Units.smul_def, Algebra.smul_def] using hu
      have hupos : u ∈ NumberField.totallyPositiveIntegerUnits (K := F) := by
        rw [NumberField.mem_totallyPositiveIntegerUnits, NumberField.isTotallyPositive_iff]
        intro w hw
        have h2 := NumberField.isTotallyPositive_iff.mp hgen.1 w hw
        rw [← hu', map_mul] at h2
        exact pos_of_mul_pos_left h2 (NumberField.isTotallyPositive_iff.mp hb'.2.1 w hw).le
      have hfc_eq : fourierCoeff (periodIdeal P 1) (component P 1 f) b =
          fourierCoeff (periodIdeal P 1) (component P 1 f) (posGenerator P 𝔪) := by
        rw [← hu']
        exact (fourierCoeff_unit_mul (component_isHolomorphic P 1 hf) hper hupos (hunit u hupos) b).symm
      simp only [qExp, QExpansion.coeff, hc, hnf1, mul_one, hfc_eq]
  exact ⟨hq_all 0, fun n hn ↦ by simpa [coeffN, show n ≠ 0 by omega] using hq_all n⟩

/-- At the cusp `γ = [[1, 0], [2^b, 1]]`, `const_{γ·∞}(diagRestrictForm(W₁)) = 0` via
`analyticWk_constTerm_pUnram_general`. -/
theorem diagRestrictForm_W1_constTerm_gamma_eq_zero
    (hEis : EisensteinConstTermProp) (P : PolarizationData F) (hP : P.t 1 = 1)
    {𝔠 : (Ideal (𝓞 F))⁰} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ) (hψ : IsTotallyOddChar ψ)
    (h𝔠_p : ∀ v ∈ (narrowRayModulus 𝔠).support, (2 : 𝓞 F) ∈ v.asIdeal)
    (h𝔠_ne1 : 𝔠 ≠ 1) (hT_p : ∀ v ∈ T, (2 : 𝓞 F) ∉ v.asIdeal)
    {b M' : ℕ} [NeZero (2 ^ b * M')]
    (hN : (((2 ^ b * M' : ℕ) : 𝓞 F) : F) ∈
      ((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
        ((wkLevel 𝔠 T ∅ .one).1 : FractionalIdeal (𝓞 F)⁰ F))
    (h𝒜_unram : (gammaLowerCuspRep (F := F) b).toCusp P (wkLevel 𝔠 T ∅ .one) ∈
      CuspPUnram 2 (wkLevel 𝔠 T ∅ .one))
    (h𝒜_notInf : (gammaLowerCuspRep (F := F) b).toCusp P (wkLevel 𝔠 T ∅ .one) ∉
      CInftySet (wkLevel 𝔠 T ∅ .one) (wkLevel 𝔠 T ∅ .one)) :
    let 𝔫 := wkLevel 𝔠 T ∅ .one
    let hhas : HasEisensteinVariant P 1 𝔠 ∅ ψ .one :=
      hEis.hasEisenstein F P 1 le_rfl 𝔠 1 ψ 1 (fun w ↦ by rw [hψ w]; simp [charSign, map_one]) (by omega)
    let W₁ := analyticWk P 1 𝔠 T ∅ ψ .one
    let hf : W₁ ∈ ModularForms 1 (K1 𝔫) :=
      ModularFormsChar_le 1 𝔫 _ (analyticWk_mem_char P 1 𝔠 T ∅ ψ .one hhas)
    let Fcl := diagRestrictForm P hP hN hf
    Tendsto (fun τ : ℍ ↦ ((Fcl : ℍ → ℂ) ∣[(Module.finrank ℚ F : ℤ) * 1] (gammaLowerTwoPow b)) τ)
      UpperHalfPlane.atImInfty (𝓝 0) := by
  intro 𝔫 hhas W₁ hf Fcl
  let 𝒜 := gammaLowerCuspRep (F := F) b
  have hnorm0 : normConstTerm P 1 𝔫 W₁ 𝒜 = 0 := by
    rw [analyticWk_constTerm_pUnram_general hEis P 2 ψ hψ h𝔠_p h𝔠_ne1 hT_p 𝒜 h𝒜_unram]
    have hd0 : deltaCInfty P 𝔫 𝔫 𝒜 = 0 := by
      unfold deltaCInfty; exact ite_eq_right h𝒜_notInf
    rw [hd0, zero_mul, zero_mul]
  have hraw0 : rawConstTerm 𝔫 W₁ (cuspRepToGL P 𝒜) = 0 :=
    (normConstTerm_eq_zero_iff_rawConstTerm P 𝒜).mp hnorm0
  have htend_H : Tendsto (fun z ↦ W₁ z (cuspRepToGL P 𝒜))
      (Lib.HilbertModularForms.atImInfty (F := F)) (𝓝 0) := by
    simpa [hraw0] using tendsto_rawConstTerm hf (cuspRepToGL P 𝒜)
  have htend_diag : Tendsto (fun τ : ℍ ↦ fun _ : InfinitePlace F ↦ τ)
      UpperHalfPlane.atImInfty (Lib.HilbertModularForms.atImInfty (F := F)) := by
    rw [UpperHalfPlane.atImInfty, Lib.HilbertModularForms.atImInfty, Filter.tendsto_comap_iff]
    exact Filter.tendsto_pi.mpr fun _ ↦ Filter.tendsto_comap
  have hfun : (fun τ : ℍ ↦ ((Fcl : ℍ → ℂ) ∣[(Module.finrank ℚ F : ℤ) * 1] (gammaLowerTwoPow b)) τ) =
      fun τ : ℍ ↦ W₁ (fun _ ↦ τ) (cuspRepToGL P 𝒜) := by
    ext τ
    change (diagRestrictFun P W₁ ∣[(Module.finrank ℚ F : ℤ) * 1] (gammaLowerTwoPow b)) τ = _
    rw [diagRestrictFun_slash]
    have hrep : cuspRepToGL P 𝒜 =
        diagEmb (Matrix.SpecialLinearGroup.mapGL F (gammaLowerTwoPow b))⁻¹ * componentRep P 1 * 1 := by
      simp [cuspRepToGL, 𝒜, gammaLowerCuspRep]
    rw [apply_eq_slash_inv_component P hf (inv_mem 𝒜.det_pos) (one_mem _) hrep, inv_inv]
    rfl
  rw [hfun]
  exact htend_H.comp htend_diag

end DiagQExpansion

end Lib.HilbertModularForms.Silliman.Dyadic
