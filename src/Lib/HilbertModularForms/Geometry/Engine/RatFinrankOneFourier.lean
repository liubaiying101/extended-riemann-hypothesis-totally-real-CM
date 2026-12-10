module

public import Lib.HilbertModularForms.Geometry.Engine.RatFinrankOneQExp
public import Lib.HilbertModularForms.Geometry.Engine.RatFinrankOneRay
import Lib.HilbertModularForms.Geometry.Engine.RatFinrankOneCusp
import Lib.HilbertModularForms.Geometry.Engine.RatModularCurveEngine
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# `[F : ℚ] = 1` Fourier Coefficient, `qExp`, `diamond`, and `formsOverChar` Transport

Proves `finrankOneQExpEquiv_qExp`, `finrankOne_diamond_equiv`, `finrankOne_modularFormsChar_iff`,
and `finrankOne_formsOverChar_iff`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section FourierAndChar

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma mem_one_frac_iff_f {K : Type} [Field K] [NumberField K] (y : K) :
    y ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) ↔ ∃ b : 𝓞 K, (b : K) = y := by
  change y ∈ ((⊤ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ↔ _
  simp

private lemma dual_one_rat_f :
    FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = 1 := by
  refine FractionalIdeal.ext fun y ↦ ?_
  rw [FractionalIdeal.mem_dual one_ne_zero]
  simp only [mem_one_frac_iff_f]
  exact ⟨fun h ↦ by
      obtain ⟨m, hm⟩ := h 1 ⟨1, rfl⟩
      exact ⟨(m : 𝓞 ℚ), by simpa [Algebra.traceForm_apply] using hm⟩,
    fun ⟨a, ha⟩ y ⟨q, hq⟩ ↦ by
      exact ⟨Rat.ringOfIntegersEquiv (a * q),
        by simp [← ha, ← hq, Algebra.traceForm_apply, Rat.ringOfIntegersEquiv_apply_coe]⟩⟩

private lemma finrankOne_eF_eq (C : FinrankOneCore F) (b : F) (z : HilbertHalfSpace F) :
    eF (C.e b) (finrankOneHalfSpaceEquiv C z) = eF b z := by
  unfold eF
  congr 2
  rw [Fintype.sum_eq_single C.wF (fun w hw ↦ absurd (C.hwF w) hw),
    Fintype.sum_eq_single Rat.infinitePlace (fun w hw ↦ absurd (rat_infinitePlace_uniq w) hw),
    C.hreal b]
  rfl

private lemma finrankOne_fourierCoeff_eq (C : FinrankOneCore F)
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ)
    (hper : IsPeriodic (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) φ) (b : F) :
    fourierCoeff (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) φ b =
      fourierCoeff (1 : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ)
        (fun z ↦ φ ((finrankOneHalfSpaceEquiv C).symm z)) (C.e b) := by
  let I_F : (FractionalIdeal (𝓞 F)⁰ F)ˣ := 1
  let I_Q : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ := 1
  have hdual_iff : b ∈ FractionalIdeal.dual ℤ ℚ (I_F : FractionalIdeal (𝓞 F)⁰ F) ↔
      C.e b ∈ FractionalIdeal.dual ℤ ℚ (I_Q : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
    have h1F : FractionalIdeal.dual ℤ ℚ (I_F : FractionalIdeal (𝓞 F)⁰ F) = 1 := C.hdual1
    have h1Q : FractionalIdeal.dual ℤ ℚ (I_Q : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = 1 := dual_one_rat_f
    rw [h1F, h1Q, mem_one_frac_iff_f, mem_one_frac_iff_f]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨C.eO a, by rw [← ha]; exact C.heO a⟩,
      fun ⟨q, hq⟩ ↦ ⟨C.eO.symm q, C.e.injective (by
        rw [← C.heO (C.eO.symm q), C.eO.apply_symm_apply, hq])⟩⟩
  by_cases hb : b ∈ FractionalIdeal.dual ℤ ℚ (I_F : FractionalIdeal (𝓞 F)⁰ F)
  · have hbQ := hdual_iff.mp hb
    rw [fourierCoeff_of_mem_dual _ hb, fourierCoeff_of_mem_dual _ hbQ]
    let eF₁ := basisOfFractionalIdeal F I_F
    let eQ₁ := basisOfFractionalIdeal ℚ I_Q
    have heF₁_mem : ∀ j, C.e (eF₁ j : F) ∈ (I_Q : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := fun j ↦ by
      have hm := (mem_span_basisOfFractionalIdeal (K := F) (I := I_F)).mp
        (Submodule.subset_span ⟨j, rfl⟩)
      obtain ⟨a, ha⟩ := (mem_one_frac_iff_f (eF₁ j : F)).mp hm
      exact (mem_one_frac_iff_f _).mpr ⟨C.eO a, by rw [← ha]; exact C.heO a⟩
    have heQ₁_mem : ∀ i, C.e.symm (eQ₁ i : ℚ) ∈ (I_F : FractionalIdeal (𝓞 F)⁰ F) := fun i ↦ by
      have hm := (mem_span_basisOfFractionalIdeal (K := ℚ) (I := I_Q)).mp
        (Submodule.subset_span ⟨i, rfl⟩)
      obtain ⟨q, hq⟩ := (mem_one_frac_iff_f (eQ₁ i : ℚ)).mp hm
      exact (mem_one_frac_iff_f _).mpr ⟨C.eO.symm q, C.e.injective (by
        rw [← C.heO (C.eO.symm q), C.eO.apply_symm_apply, hq, C.e.apply_symm_apply])⟩
    have hA_ex : ∀ j, ∃ c : _ →₀ ℤ, ∑ i, c i • (eQ₁ i : ℚ) = C.e (eF₁ j : F) := fun j ↦ by
      obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := ℤ)).mp
        ((mem_span_basisOfFractionalIdeal (K := ℚ) (I := I_Q)).mpr (heF₁_mem j))
      exact ⟨c, by simpa [Finsupp.sum_fintype] using hc⟩
    have hB_ex : ∀ k, ∃ c : _ →₀ ℤ, ∑ j, c j • (eF₁ j : F) = C.e.symm (eQ₁ k : ℚ) := fun k ↦ by
      obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := ℤ)).mp
        ((mem_span_basisOfFractionalIdeal (K := F) (I := I_F)).mpr (heQ₁_mem k))
      exact ⟨c, by simpa [Finsupp.sum_fintype] using hc⟩
    choose Afun hAfun using hA_ex
    choose Bfun hBfun using hB_ex
    let A i j := Afun j i
    let B j k := Bfun k j
    have hAB (k i) : ∑ j, (A i j : ℝ) * (B j k : ℝ) = if k = i then 1 else 0 := by
      have h_eq : ∑ i', ((∑ j, (A i' j : ℤ) * (B j k : ℤ) : ℤ) : ℚ) • (eQ₁ i' : ℚ) =
          (eQ₁ k : ℚ) := by
        have hsum_A : ∀ j, ∑ i', (A i' j : ℚ) • (eQ₁ i' : ℚ) = C.e (eF₁ j : F) := fun j ↦ by
          simpa [A, zsmul_eq_mul] using hAfun j
        have hsum_B : ∑ j, (B j k : ℚ) • C.e (eF₁ j : F) = (eQ₁ k : ℚ) := by
          have hb' := congrArg C.e (hBfun k)
          simpa [B, map_sum, zsmul_eq_mul, map_mul, map_intCast, C.e.apply_symm_apply] using hb'
        calc ∑ i', ((∑ j, (A i' j : ℤ) * (B j k : ℤ) : ℤ) : ℚ) • (eQ₁ i' : ℚ)
            = ∑ i', ∑ j, (B j k : ℚ) * ((A i' j : ℚ) • (eQ₁ i' : ℚ)) :=
              Finset.sum_congr rfl fun i' _ ↦ by
                simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul, smul_eq_mul]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ j, (B j k : ℚ) • ∑ i', (A i' j : ℚ) • (eQ₁ i' : ℚ) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ by simp only [smul_eq_mul, Finset.mul_sum]
          _ = (eQ₁ k : ℚ) := by simp_rw [hsum_A, hsum_B]
      have hcoeff : ∑ i', ((∑ j, (A i' j : ℤ) * (B j k : ℤ) : ℤ) : ℚ) • eQ₁ i' =
          ∑ i', (if k = i' then (1 : ℚ) else 0) • eQ₁ i' := by
        simpa [Finset.sum_ite_eq, Finset.mem_univ, eq_comm] using h_eq
      have hsub : ∑ i', (((∑ j, (A i' j : ℤ) * (B j k : ℤ) : ℤ) : ℚ) -
          if k = i' then (1 : ℚ) else 0) • eQ₁ i' = 0 := by
        simpa only [sub_smul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hcoeff
      have h5 : (∑ j, (A i j : ℤ) * (B j k : ℤ) : ℤ) = if k = i then 1 else 0 := by
        exact_mod_cast sub_eq_zero.mp
          ((Fintype.linearIndependent_iff.mp eQ₁.linearIndependent) _ hsub i)
      exact_mod_cast h5
    have hsurj : Function.Surjective
        (fun (t : Module.Free.ChooseBasisIndex ℤ (I_F : FractionalIdeal (𝓞 F)⁰ F) → ℝ) i ↦
          ∑ j, (A i j : ℝ) * t j) := fun s ↦ by
      refine ⟨fun j ↦ ∑ k, (B j k : ℝ) * s k, funext fun i ↦ ?_⟩
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hsum (k) : ∑ j, (A i j : ℝ) * ((B j k : ℝ) * s k) = (if k = i then 1 else 0) * s k := by
        simp_rw [← mul_assoc, ← Finset.sum_mul, hAB k i]
      simp_rw [hsum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hrealLin (t) : realLinComb I_Q (fun i ↦ ∑ j, (A i j : ℝ) * t j) =
        finrankOneHalfSpaceEquiv C (realLinComb I_F t) := by
      ext w'
      rw [rat_infinitePlace_uniq w']
      have hsum_j (j) : ∑ i, (A i j : ℝ) * realEmb Rat.infinitePlace (eQ₁ i : ℚ) =
          realEmb C.wF (eF₁ j : F) := by
        have hrepr : (C.e (eF₁ j : F) : ℚ) = ∑ i, A i j • (eQ₁ i : ℚ) := (hAfun j).symm
        have hemb := congrArg (realEmb Rat.infinitePlace) hrepr
        simpa [A, C.hreal, map_sum, zsmul_eq_mul, map_mul, map_intCast] using hemb.symm
      change ((∑ i, (∑ j, (A i j : ℝ) * t j) * realEmb Rat.infinitePlace (eQ₁ i) +ᵥ
          UpperHalfPlane.I : UpperHalfPlane) : ℂ) =
        ((∑ j, t j * realEmb C.wF (eF₁ j) +ᵥ UpperHalfPlane.I : UpperHalfPlane) : ℂ)
      congr 2
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [mul_right_comm _ (t j), ← Finset.sum_mul, hsum_j j, mul_comm]
    let gQ : HilbertHalfSpace ℚ → ℂ := fun z ↦ φ ((finrankOneHalfSpaceEquiv C).symm z)
    have hgQ_hol : IsHolomorphic gQ := by
      let L : (InfinitePlace ℚ → ℂ) →L[ℂ] (InfinitePlace F → ℂ) :=
        ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.proj Rat.infinitePlace
      intro x hx
      have hxF : L x ∈ halfSpaceSet F := fun _ ↦ hx Rat.infinitePlace
      have hcomp := (hhol (L x) hxF).comp x L.differentiableAt.differentiableWithinAt
        (fun z (hz : z ∈ halfSpaceSet ℚ) (_ : InfinitePlace F) ↦ hz Rat.infinitePlace)
      refine hcomp.congr (fun z _ ↦ ?_) ?_
      · change φ ((finrankOneHalfSpaceEquiv C).symm (fun w ↦ UpperHalfPlane.ofComplex (z w))) =
          φ (fun w ↦ UpperHalfPlane.ofComplex (L z w))
        congr 1
      · change φ ((finrankOneHalfSpaceEquiv C).symm (fun w ↦ UpperHalfPlane.ofComplex (x w))) =
          φ (fun w ↦ UpperHalfPlane.ofComplex (L x w))
        congr 1
    have hgQ_per : IsPeriodic I_Q gQ := fun β hβ z ↦ by
      obtain ⟨q, rfl⟩ := (mem_one_frac_iff_f β).mp hβ
      have hβF : ((C.eO.symm q : 𝓞 F) : F) ∈ (I_F : FractionalIdeal (𝓞 F)⁰ F) :=
        (mem_one_frac_iff_f _).mpr ⟨C.eO.symm q, rfl⟩
      have hadd : (finrankOneHalfSpaceEquiv C).symm (addReal (q : ℚ) z) =
          addReal ((C.eO.symm q : 𝓞 F) : F) ((finrankOneHalfSpaceEquiv C).symm z) := by
        ext w; rw [C.hwF w]
        simp [finrankOneHalfSpaceEquiv, addReal, C.hreal, ← C.heO, C.eO.apply_symm_apply]
      simpa [gQ, hadd] using hper _ hβF ((finrankOneHalfSpaceEquiv C).symm z)
    let fQ := fun s ↦ gQ (realLinComb I_Q s) * (eF (C.e b) (realLinComb I_Q s))⁻¹
    have hfQ_cont : Continuous fQ := by
      refine (continuous_comp_realLinComb hgQ_hol).mul (Continuous.inv₀ ?_ fun _ ↦
        Complex.exp_ne_zero _)
      unfold eF realLinComb
      simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_sum, Complex.ofReal_mul]
      fun_prop
    have hfQ_per (n : Module.Free.ChooseBasisIndex ℤ (I_Q : FractionalIdeal (𝓞 ℚ)⁰ ℚ) → ℤ)
        (s) : fQ (s + fun i ↦ (n i : ℝ)) = fQ s := by
      let β : ℚ := ∑ i, n i • (eQ₁ i : ℚ)
      have hβ : β ∈ (I_Q : FractionalIdeal (𝓞 ℚ)⁰ ℚ) :=
        (mem_span_basisOfFractionalIdeal (K := ℚ) (I := I_Q)).mp
          (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (n i) (Submodule.subset_span ⟨i, rfl⟩))
      have hlin : realLinComb I_Q (s + fun i ↦ (n i : ℝ)) = addReal β (realLinComb I_Q s) := by
        ext w
        simp [realLinComb, addReal, β, add_mul, Finset.sum_add_distrib, map_sum, zsmul_eq_mul,
          map_mul, map_intCast, vadd_vadd]
        ring
      simp only [fQ, hlin, hgQ_per _ hβ, eF_addReal_eq hbQ hβ]
    have hpt (t) : fQ (fun i ↦ ∑ j, (A i j : ℝ) * t j) =
        φ (realLinComb I_F t) * (eF b (realLinComb I_F t))⁻¹ := by
      simp only [fQ, hrealLin, gQ, (finrankOneHalfSpaceEquiv C).symm_apply_apply, finrankOne_eF_eq]
    simpa only [unitCube, hpt, fQ, gQ] using
      integral_piIcc_linearEquiv_int A hsurj hfQ_cont hfQ_per
  · have hbQ : C.e b ∉ FractionalIdeal.dual ℤ ℚ (I_Q : FractionalIdeal (𝓞 ℚ)⁰ ℚ) :=
      fun h ↦ hb (hdual_iff.mpr h)
    rw [fourierCoeff, fourierCoeff, ite_eq_right hb, ite_eq_right hbQ]

private lemma isPeriodic_component_f (C : FinrankOneCore F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    IsPeriodic (periodIdeal (finrankOnePolData C) 1) (component (finrankOnePolData C) 1 f) :=
  fun β hβ z ↦ by
    have hs := congrFun (component_slash_eq (finrankOnePolData C) hf
      ((unipotentAdd_mem_Gamma_iff (finrankOnePolData C) 𝔫 1 β).mpr hβ)) z
    dsimp [unipotentAdd] at hs
    erw [slash_upperRightHom] at hs
    exact hs

theorem finrankOneQExpEquiv_qExp (C : FinrankOneCore F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    finrankOneQExpEquiv C ℂ (qExp (finrankOnePolData C) k f) =
      qExp ratDefaultPolData k (finrankOneAdelicEquiv C f) := by
  have hnormF (c : NarrowClassGroup F) : normFactor (finrankOnePolData C) k c = 1 := by
    simp [normFactor, finrankOnePolData]
  have hnormQ (c : NarrowClassGroup ℚ) : normFactor ratDefaultPolData k c = 1 := by
    simp [normFactor, ratDefaultPolData]
  have hperF : periodIdeal (finrankOnePolData C) 1 = 1 := by
    ext x; simp [periodIdeal, finrankOnePolData, C.hdual1]
  have hperQ : periodIdeal ratDefaultPolData 1 = 1 := by
    ext x; simp [periodIdeal, ratDefaultPolData, dual_one_rat_f]
  have hcomp_eq : (fun z ↦ component (finrankOnePolData C) 1 f ((finrankOneHalfSpaceEquiv C).symm z)) =
      component ratDefaultPolData 1 (finrankOneAdelicEquiv C f) := by
    ext z
    change f ((finrankOneHalfSpaceEquiv C).symm z) (componentRep (finrankOnePolData C) 1) =
      f ((finrankOneHalfSpaceEquiv C).symm z)
        ((finrankOneAGLEquiv C).symm (componentRep ratDefaultPolData 1))
    have h1 : (finrankOneAGLEquiv C).symm (componentRep ratDefaultPolData 1) =
        componentRep (finrankOnePolData C) 1 := by
      apply (finrankOneAGLEquiv C).injective
      rw [(finrankOneAGLEquiv C).apply_symm_apply]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [componentRep, finrankOnePolData, ratDefaultPolData, diagGL, finrankOneAGLEquiv]
    rw [h1]
  refine Prod.ext (funext fun x' ↦ ?_) (funext fun cl' ↦ ?_)
  · let x := (finrankOneIdealEquiv C).symm x'
    change fourierCoeff (periodIdeal (finrankOnePolData C) (posGeneratorClass x))
          ((component (finrankOnePolData C) (posGeneratorClass x)) f)
          (posGenerator (finrankOnePolData C) x) *
        normFactor (finrankOnePolData C) k (posGeneratorClass x) =
      fourierCoeff (periodIdeal ratDefaultPolData (posGeneratorClass x'))
          ((component ratDefaultPolData (posGeneratorClass x')) (finrankOneAdelicEquiv C f))
          (posGenerator ratDefaultPolData x') *
        normFactor ratDefaultPolData k (posGeneratorClass x')
    rw [@Subsingleton.elim _ C.hsub_nc (posGeneratorClass x) 1,
      @Subsingleton.elim _ subsingleton_narrowClassGroup_rat (posGeneratorClass x') 1,
      hnormF, hnormQ, mul_one, mul_one, hperF, hperQ]
    rw [finrankOne_fourierCoeff_eq C (component_isHolomorphic (finrankOnePolData C) 1 hf)
      (by rw [← hperF]; exact isPeriodic_component_f C hf) _,
      finrankOne_posGenerator_eq C x', hcomp_eq]
  · change fourierCoeff (periodIdeal (finrankOnePolData C) 1)
          ((component (finrankOnePolData C) 1) f) 0 *
        normFactor (finrankOnePolData C) k 1 =
      fourierCoeff (periodIdeal ratDefaultPolData cl')
          ((component ratDefaultPolData cl') (finrankOneAdelicEquiv C f)) 0 *
        normFactor ratDefaultPolData k cl'
    rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat cl' 1]
    rw [hnormF, hnormQ, mul_one, mul_one, hperF, hperQ]
    rw [finrankOne_fourierCoeff_eq C (component_isHolomorphic (finrankOnePolData C) 1 hf)
      (by rw [← hperF]; exact isPeriodic_component_f C hf) 0,
      map_zero, hcomp_eq]

theorem finrankOne_diamond_equiv (C : FinrankOneCore F) (𝔫 : (Ideal (𝓞 F))⁰)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {k : ℤ} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) :
    finrankOneAdelicEquiv C (diamond 𝔫 𝔞 f) =
      diamond (finrankOneIdealEquiv C 𝔫) (finrankOneIdealsPrimeToEquiv C 𝔫 𝔞)
        (finrankOneAdelicEquiv C f) := by
  ext z g
  change f ((finrankOneHalfSpaceEquiv C).symm z)
      ((finrankOneAGLEquiv C).symm g * scalarGL (primeToIdele 𝔫 𝔞)) =
    f ((finrankOneHalfSpaceEquiv C).symm z)
      ((finrankOneAGLEquiv C).symm
        (g * scalarGL (primeToIdele (finrankOneIdealEquiv C 𝔫)
          (finrankOneIdealsPrimeToEquiv C 𝔫 𝔞))))
  let uℚ : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ] :=
    scalarGL (Units.map C.eA.toMonoidHom (primeToIdele 𝔫 𝔞) *
      (primeToIdele (finrankOneIdealEquiv C 𝔫) (finrankOneIdealsPrimeToEquiv C 𝔫 𝔞))⁻¹)
  have huF : (finrankOneAGLEquiv C).symm uℚ ∈ K1 𝔫 :=
    (finrankOneK1_iff C 𝔫 _).mpr (by
      simpa [uℚ, map_mul, map_inv] using finrankOnePrimeToIdele_mem_K1 C 𝔫 𝔞)
  have heq : (finrankOneAGLEquiv C).symm
        (g * scalarGL (primeToIdele (finrankOneIdealEquiv C 𝔫)
          (finrankOneIdealsPrimeToEquiv C 𝔫 𝔞))) *
      (finrankOneAGLEquiv C).symm uℚ =
      (finrankOneAGLEquiv C).symm g * scalarGL (primeToIdele 𝔫 𝔞) := by
    apply (finrankOneAGLEquiv C).injective
    simp only [map_mul, (finrankOneAGLEquiv C).apply_symm_apply, mul_assoc]
    congr 1
    dsimp only [uℚ]
    rw [← map_mul scalarGL, mul_left_comm, mul_inv_cancel, mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scalarGL, finrankOneAGLEquiv]
  rw [← heq]
  exact (mem_invariantSubmodule_iff.mp hf.1.1.2) _ huF ((finrankOneHalfSpaceEquiv C).symm z)
    ((finrankOneAGLEquiv C).symm (g * scalarGL (primeToIdele (finrankOneIdealEquiv C 𝔫)
      (finrankOneIdealsPrimeToEquiv C 𝔫 𝔞))))

theorem finrankOne_modularFormsChar_iff (C : FinrankOneCore F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (χ : NarrowRayClassGroup (finrankOneIdealEquiv C 𝔫) →* ℂˣ) (f : AdelicFn F) :
    f ∈ ModularFormsChar k 𝔫 (χ.comp (finrankOneRayEquiv C 𝔫).toMonoidHom) ↔
      finrankOneAdelicEquiv C f ∈ ModularFormsChar k (finrankOneIdealEquiv C 𝔫) χ := by
  simp only [ModularFormsChar, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  refine ⟨fun ⟨hfM, hdia⟩ ↦ ⟨(finrank_one_modForms_iff C k 𝔫 f).mp hfM, fun 𝔞ℚ ↦ ?_⟩,
    fun ⟨hfM, hdia⟩ ↦ ⟨(finrank_one_modForms_iff C k 𝔫 f).mpr hfM, fun 𝔞 ↦ ?_⟩⟩
  · let 𝔞 := (finrankOneIdealsPrimeToEquiv C 𝔫).symm 𝔞ℚ
    have h𝔞 : finrankOneIdealsPrimeToEquiv C 𝔫 𝔞 = 𝔞ℚ :=
      (finrankOneIdealsPrimeToEquiv C 𝔫).apply_symm_apply 𝔞ℚ
    rw [← h𝔞, ← finrankOne_diamond_equiv C 𝔫 𝔞 hfM, ← finrankOneRayEquiv_rayClassMk]
    have h := hdia 𝔞
    change diamond 𝔫 𝔞 f = ((χ (finrankOneRayEquiv C 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞)) : ℂˣ) : ℂ) • f at h
    rw [h, map_smul]
  · apply (finrankOneAdelicEquiv C).injective
    rw [finrankOne_diamond_equiv C 𝔫 𝔞 ((finrank_one_modForms_iff C k 𝔫 f).mpr hfM), map_smul]
    have h := hdia (finrankOneIdealsPrimeToEquiv C 𝔫 𝔞)
    rw [← finrankOneRayEquiv_rayClassMk] at h
    exact h

private lemma finrankOne_qExp_fwd (C : FinrankOneCore F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf_hol : f ∈ holomorphicSubmodule) (hfM : f ∈ ModularForms k (K1 𝔫))
    {A : Type*} [CommRing A] {φ : A →+* ℂ} {c : QExpansion F A}
    (hq : qExpLinear (finrankOnePolData C) k ⟨f, hf_hol⟩ = QExpansion.map φ c) :
    qExpLinear ratDefaultPolData k ⟨finrankOneAdelicEquiv C f,
      ModularForms_le_holomorphic k _ ((finrank_one_modForms_iff C k 𝔫 f).mp hfM)⟩ =
      QExpansion.map φ (finrankOneQExpEquiv C A c) := by
  change qExp ratDefaultPolData k (finrankOneAdelicEquiv C f) = _
  rw [← finrankOneQExpEquiv_qExp C hfM, show qExp (finrankOnePolData C) k f =
    qExpLinear (finrankOnePolData C) k ⟨f, hf_hol⟩ from rfl, hq, finrankOneQExpEquiv_map]

theorem finrankOne_formsOverChar_iff (C : FinrankOneCore F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    {A : Type*} [CommRing A] (ψ : NarrowRayClassGroup (finrankOneIdealEquiv C 𝔫) →* Aˣ)
    (c : QExpansion F A) :
    c ∈ formsOverChar (finrankOnePolData C) k 𝔫 A (ψ.comp (finrankOneRayEquiv C 𝔫).toMonoidHom) ↔
      finrankOneQExpEquiv C A c ∈ formsOverChar ratDefaultPolData k (finrankOneIdealEquiv C 𝔫) A ψ := by
  rw [mem_formsOverChar_iff, mem_formsOverChar_iff]
  have hforms : (formsOver (finrankOnePolData C) k (K1 𝔫) A).map
      (finrankOneQExpEquiv C A).toLinearMap =
      formsOver ratDefaultPolData k (K1 (finrankOneIdealEquiv C 𝔫)) A := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.map_le_iff_le_comap, formsOver, Submodule.span_le]
      rintro _ ⟨cZ, ⟨⟨f, hf_hol⟩, hfM, hcf⟩, rfl⟩
      refine Submodule.subset_span ⟨(finrankOneQExpAddEquiv C ℤ) cZ,
        ⟨⟨finrankOneAdelicEquiv C f, _⟩, (finrank_one_modForms_iff C k 𝔫 f).mp hfM,
          finrankOne_qExp_fwd C hf_hol hfM hcf⟩, rfl⟩
    · rw [formsOver, Submodule.span_le]
      rintro _ ⟨cZ, ⟨⟨fQ, hfQ_hol⟩, hfQ, hcfQ⟩, rfl⟩
      let f := (finrankOneAdelicEquiv C).symm fQ
      have hfM : f ∈ ModularForms k (K1 𝔫) :=
        (finrank_one_modForms_iff C k 𝔫 f).mpr (by simpa [f] using hfQ)
      refine Submodule.mem_map.mpr
        ⟨QExpansion.map (Int.castRingHom A) ((finrankOneQExpAddEquiv C ℤ).symm cZ),
        Submodule.subset_span ⟨(finrankOneQExpAddEquiv C ℤ).symm cZ,
          ⟨⟨f, ModularForms_le_holomorphic k _ hfM⟩, hfM, by
            apply (finrankOneQExpEquiv C ℂ).injective
            change finrankOneQExpEquiv C ℂ (qExp (finrankOnePolData C) k f) = _
            rw [finrankOneQExpEquiv_qExp C hfM, show finrankOneAdelicEquiv C f = fQ from
              (finrankOneAdelicEquiv C).apply_symm_apply fQ, show qExp ratDefaultPolData k fQ =
              qExpLinear ratDefaultPolData k ⟨fQ, hfQ_hol⟩ from rfl, hcfQ, finrankOneQExpEquiv_map]
            change _ = QExpansion.map (Int.castRingHom ℂ)
              ((finrankOneQExpAddEquiv C ℤ) ((finrankOneQExpAddEquiv C ℤ).symm cZ))
            rw [(finrankOneQExpAddEquiv C ℤ).apply_symm_apply]⟩, rfl⟩,
        by
          change finrankOneQExpEquiv C A _ = _
          rw [finrankOneQExpEquiv_map]
          change QExpansion.map (Int.castRingHom A)
            ((finrankOneQExpAddEquiv C ℤ) ((finrankOneQExpAddEquiv C ℤ).symm cZ)) = _
          rw [(finrankOneQExpAddEquiv C ℤ).apply_symm_apply]⟩
  refine and_congr ⟨fun h ↦ hforms ▸ Submodule.mem_map_of_mem h, fun h ↦ ?_⟩ ?_
  · rw [← hforms, Submodule.mem_map] at h
    obtain ⟨c', hc', hcc'⟩ := h
    rwa [← (finrankOneQExpEquiv C A).injective hcc']
  · refine forall_congr' fun φ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨⟨f, hf_hol⟩, hfC, hfq⟩ := h
      have hfM := ModularFormsChar_le k 𝔫 _ hfC
      exact ⟨⟨_, _⟩, (finrankOne_modularFormsChar_iff C k 𝔫 _ f).mp
        (by simpa [MonoidHom.comp_assoc] using hfC), finrankOne_qExp_fwd C hf_hol hfM hfq⟩
    · obtain ⟨⟨fQ, hfQ_hol⟩, hfC, hfq⟩ := h
      let f := (finrankOneAdelicEquiv C).symm fQ
      have hfC' := (finrankOne_modularFormsChar_iff C k 𝔫
        ((Units.map φ.toMonoidHom).comp ψ) f).mpr (by simpa [f] using hfC)
      have hfM := ModularFormsChar_le k 𝔫 _ (by simpa [MonoidHom.comp_assoc] using hfC')
      refine ⟨⟨f, ModularForms_le_holomorphic k _ hfM⟩,
        by simpa [MonoidHom.comp_assoc] using hfC', ?_⟩
      apply (finrankOneQExpEquiv C ℂ).injective
      change finrankOneQExpEquiv C ℂ (qExp (finrankOnePolData C) k f) = _
      rw [finrankOneQExpEquiv_qExp C hfM, show finrankOneAdelicEquiv C f = fQ from
        (finrankOneAdelicEquiv C).apply_symm_apply fQ, show qExp ratDefaultPolData k fQ =
        qExpLinear ratDefaultPolData k ⟨fQ, hfQ_hol⟩ from rfl, hfq, finrankOneQExpEquiv_map]

end FourierAndChar

end Lib.HilbertModularForms.Geometry.Engine
