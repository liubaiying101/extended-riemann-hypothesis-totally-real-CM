module

public import Lib.HilbertModularForms.Analytic.HalfSpace
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.NumberTheory.NumberField.FractionalIdeal
public import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.TypeStar

/-!
# Fourier coefficients and torus Haar-measure helpers on the Hilbert upper half-space

This file defines periodicity under horizontal translations by a fractional ideal `I`, the
fundamental slice `realLinComb`, the unit cube `unitCube`, and the Fourier coefficients
`fourierCoeff`, establishes their continuity, integrability, and linearity on holomorphic functions,
and provides the trace/basis embedding equivalences and Haar-invariance lemmas on the torus
`ι → UnitAddCircle` used downstream by `FourierShift` and `FourierExpansion`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Module NumberField UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology UpperHalfPlane

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Periodicity of `φ : ℍ^F → ℂ` under horizontal translations by a fractional ideal `I`. -/
def IsPeriodic (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (φ : HilbertHalfSpace F → ℂ) : Prop :=
  ∀ β ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ z : HilbertHalfSpace F, φ (addReal β z) = φ z

/-- The horizontal slice `t ↦ ∑_j t_j e_j + i · 1 ∈ ℍ^F`, where `e = basisOfFractionalIdeal F I`. -/
def realLinComb (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (t : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) :
    HilbertHalfSpace F :=
  fun w ↦
    (∑ j, t j * realEmb w (basisOfFractionalIdeal F I j)) +ᵥ UpperHalfPlane.I

/-- The unit cube `[0, 1]^n` in the basis coordinate space of `I`. -/
def unitCube (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Set (Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

/-- The `b`-th Fourier coefficient of `φ` with respect to the period lattice `I`:
`∫_{t ∈ [0, 1]^n} φ(∑ t_j e_j + i · 1) · e_F(b (∑ t_j e_j + i · 1))⁻¹ dt` for `b ∈ I^∨`, and `0`
for `b ∉ I^∨`. -/
def fourierCoeff (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (φ : HilbertHalfSpace F → ℂ) (b : F) : ℂ :=
  open Classical in
  if b ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) then
    ∫ t in unitCube I, φ (realLinComb I t) * (eF b (realLinComb I t))⁻¹
  else 0

theorem fourierCoeff_of_mem_dual {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (φ : HilbertHalfSpace F → ℂ)
    {b : F} (hb : b ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)) :
    fourierCoeff I φ b = ∫ t in unitCube I, φ (realLinComb I t) * (eF b (realLinComb I t))⁻¹ := by
  unfold fourierCoeff
  split_ifs
  · rfl
  · exact absurd hb ‹_›

/-! ### Continuity, integrability, and linearity on holomorphic functions -/

private theorem continuous_realLinComb_coe (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Continuous (fun t w ↦ (realLinComb I t w : ℂ)) := by
  refine continuous_pi fun w ↦ ?_
  have h : (fun t ↦ (realLinComb I t w : ℂ)) =
      fun t ↦ (↑(∑ j, t j * realEmb w (basisOfFractionalIdeal F I j)) : ℂ) + Complex.I := rfl
  rw [h]
  fun_prop

private theorem realLinComb_mem_halfSpaceSet (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (t : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) :
    (fun w ↦ (realLinComb I t w : ℂ)) ∈ halfSpaceSet F :=
  fun w ↦ (realLinComb I t w).im_pos

theorem continuous_comp_realLinComb {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) :
    Continuous (fun t ↦ φ (realLinComb I t)) := by
  have heq : (fun t ↦ φ (realLinComb I t)) =
      (fun z : InfinitePlace F → ℂ ↦ φ fun w ↦ UpperHalfPlane.ofComplex (z w)) ∘
        (fun t w ↦ (realLinComb I t w : ℂ)) := by
    ext t
    simp [UpperHalfPlane.ofComplex_apply]
  rw [heq]
  exact hhol.continuousOn.comp_continuous (continuous_realLinComb_coe I)
    (realLinComb_mem_halfSpaceSet I)

theorem integrableOn_fourierIntegrand (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (b : F) :
    IntegrableOn (fun t ↦ φ (realLinComb I t) * (eF b (realLinComb I t))⁻¹) (unitCube I) := by
  have hcont : Continuous (fun t ↦ φ (realLinComb I t) * (eF b (realLinComb I t))⁻¹) := by
    refine (continuous_comp_realLinComb hhol).mul ?_
    refine Continuous.inv₀ ?_ (fun t ↦ Complex.exp_ne_zero _)
    unfold eF
    have hcoe := continuous_realLinComb_coe I
    have hsum : Continuous (fun t ↦
        ∑ w : InfinitePlace F, (realEmb w b : ℂ) * (realLinComb I t w : ℂ)) := by
      classical
      have hterm (w : InfinitePlace F) : Continuous (fun t ↦ (realEmb w b : ℂ) * (realLinComb I t w : ℂ)) :=
        continuous_const.mul ((continuous_apply w).comp hcoe)
      refine Finset.induction_on (Finset.univ : Finset (InfinitePlace F))
        (by simpa using continuous_const) fun w s hw ih ↦ ?_
      simp_rw [Finset.sum_insert hw]
      exact (hterm w).add ih
    exact Complex.continuous_exp.comp (continuous_const.mul hsum)
  have hcomp : IsCompact (unitCube I) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hcont.continuousOn.integrableOn_compact hcomp

@[simp]
theorem fourierCoeff_zero (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (b : F) :
    fourierCoeff I (0 : HilbertHalfSpace F → ℂ) b = 0 := by
  simp [fourierCoeff]

theorem fourierCoeff_add (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {φ ψ : HilbertHalfSpace F → ℂ}
    (hφ : IsHolomorphic φ) (hψ : IsHolomorphic ψ) (b : F) :
    fourierCoeff I (φ + ψ) b = fourierCoeff I φ b + fourierCoeff I ψ b := by
  unfold fourierCoeff
  split_ifs
  · simp only [Pi.add_apply, add_mul]
    exact integral_add (integrableOn_fourierIntegrand I hφ b) (integrableOn_fourierIntegrand I hψ b)
  · simp

theorem fourierCoeff_smul (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (c : ℂ)
    (φ : HilbertHalfSpace F → ℂ) (b : F) :
    fourierCoeff I (c • φ) b = c * fourierCoeff I φ b := by
  unfold fourierCoeff
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  · simp

theorem fourierCoeff_eq_zero_of_not_mem_dual {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    {b : F} (hb : b ∉ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)) :
    fourierCoeff I φ b = 0 := by
  let _ := hhol; let _ := hper
  simp [fourierCoeff, hb]

omit [IsTotallyReal F] in
theorem volume_unitCube (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    volume (unitCube I) = 1 := by
  rw [unitCube, volume_pi, Measure.pi_pi]
  exact Finset.prod_eq_one fun _ _ ↦ by rw [Real.volume_Icc]; norm_num

/-! ### Trace, basis embedding equivalences, and torus Haar-invariance helpers -/

theorem trace_eq_sum_realEmb (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ w : InfinitePlace F, (realEmb w x : ℂ) := by
  rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.trace ℚ F x),
    trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := x),
    ← Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x)
      (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
  refine (Fintype.sum_bijective InfinitePlace.embedding ⟨InfinitePlace.embedding_injective F,
    fun φ ↦ ⟨InfinitePlace.mk φ, InfinitePlace.embedding_mk_eq_of_isReal
      (NumberField.IsTotallyReal.complexEmbedding_isReal φ)⟩⟩ _ _ fun w ↦ ?_).symm
  simp [realEmb, InfinitePlace.embedding_of_isReal_apply]

def infinitePlaceAlgEquiv : InfinitePlace F ≃ (F →ₐ[ℚ] ℂ) :=
  Equiv.ofBijective (fun w ↦ RingHom.equivRatAlgHom F ℂ (InfinitePlace.embedding w))
    ⟨fun w₁ w₂ h ↦ InfinitePlace.embedding_injective F ((RingHom.equivRatAlgHom F ℂ).injective h),
      fun σ ↦ ⟨InfinitePlace.mk ((RingHom.equivRatAlgHom F ℂ).symm σ), by
        ext x
        exact RingHom.congr_fun (InfinitePlace.embedding_mk_eq_of_isReal
          (NumberField.IsTotallyReal.complexEmbedding_isReal _)) x⟩⟩

theorem card_chooseBasis_eq_card_infinitePlace (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Fintype.card (Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F)) =
      Fintype.card (InfinitePlace F) := by
  rw [← Module.finrank_eq_card_basis (basisOfFractionalIdeal F I), NumberField.IsTotallyReal.finrank,
    NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]

def basisEmbMap (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℂ) →ₗ[ℂ]
      (InfinitePlace F → ℂ) where
  toFun ζ w := ∑ j, ζ j * (realEmb w (basisOfFractionalIdeal F I j) : ℂ)
  map_add' x y := by ext w; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by ext w; simp [Finset.mul_sum, mul_assoc]

def basisEmbEquiv (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℂ) ≃ₗ[ℂ]
      (InfinitePlace F → ℂ) := by
  classical
  let e_idx := Fintype.equivOfCardEq (card_chooseBasis_eq_card_infinitePlace I)
  let e := e_idx.trans (infinitePlaceAlgEquiv (F := F))
  let M := (Algebra.embeddingsMatrixReindex ℚ ℂ (basisOfFractionalIdeal F I) e).transpose
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_transpose, ← pow_ne_zero_iff two_ne_zero,
      ← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two]
    simpa using (Algebra.discr_not_zero_of_basis ℚ (basisOfFractionalIdeal F I))
  have hinj : Function.Injective (basisEmbMap I) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ζ hζ
    have hmul : M *ᵥ ζ = 0 := by
      ext k
      have hk := congr_fun (LinearMap.mem_ker.mp hζ) (e_idx k)
      simp only [Pi.zero_apply] at hk ⊢
      dsimp only [M, e]
      rw [Matrix.mulVec, dotProduct]
      convert hk using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm]
      congr 1
      simp only [Matrix.transpose_apply, Algebra.embeddingsMatrixReindex, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl, Equiv.symm_symm,
        Algebra.embeddingsMatrix_apply, Equiv.trans_apply, infinitePlaceAlgEquiv,
        RingHom.equivRatAlgHom_apply, InfinitePlace.embedding_of_isReal_apply, realEmb]
      rfl
    exact Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  have hfin : Module.finrank ℂ (Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℂ) =
      Module.finrank ℂ (InfinitePlace F → ℂ) := by
    simp [card_chooseBasis_eq_card_infinitePlace I]
  exact LinearEquiv.ofBijective (basisEmbMap I)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

def realShift (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (t : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ)
    (z : HilbertHalfSpace F) : HilbertHalfSpace F :=
  fun w ↦ (∑ j, t j * realEmb w (basisOfFractionalIdeal F I j)) +ᵥ z w

theorem eF_addReal_eq {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {b : F} (hb : b ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F))
    {β : F} (hβ : β ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) (z : HilbertHalfSpace F) :
    eF b (addReal β z) = eF b z := by
  have hI0 : (I : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := Units.ne_zero I
  obtain ⟨m, hm⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) hI0).mp hb β hβ
  have hsum : ∑ w : InfinitePlace F, (realEmb w b : ℂ) * (realEmb w β : ℂ) = (m : ℂ) := by
    have h1 : ∀ w : InfinitePlace F, (realEmb w b : ℂ) * (realEmb w β : ℂ) = (realEmb w (b * β) : ℂ) :=
      fun w ↦ by simp [map_mul]
    simp_rw [h1, ← trace_eq_sum_realEmb (b * β)]
    change ((Algebra.traceForm ℚ F b β : ℚ) : ℂ) = (m : ℂ)
    rw [← hm]; simp
  simp only [eF, addReal, UpperHalfPlane.coe_vadd, mul_add, Finset.sum_add_distrib, Complex.exp_add]
  have he : Complex.exp (2 * Real.pi * Complex.I *
      ∑ w : InfinitePlace F, (realEmb w b : ℂ) * (realEmb w β : ℂ)) = 1 := by
    rw [hsum]
    convert Complex.exp_int_mul_two_pi_mul_I m using 2
    ring
  rw [he, one_mul]

theorem integral_piIcc_eq_torus {ι : Type*} [Fintype ι]
    {g : (ι → UnitAddCircle) → ℂ} (hg : Measurable g) :
    (∫ t in Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1, g fun i ↦ (t i : UnitAddCircle)) =
      ∫ x : ι → UnitAddCircle, g x ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle) := by
  have hmp : MeasurePreserving (fun (t : ι → ℝ) i ↦ (t i : UnitAddCircle))
      ((volume : Measure (ι → ℝ)).restrict (Set.pi Set.univ fun _ ↦ Set.Ioc (0 : ℝ) 1))
      (Measure.pi fun _ ↦ AddCircle.haarAddCircle) := by
    have hpi : ((volume : Measure (ι → ℝ)).restrict (Set.pi Set.univ fun _ ↦ Set.Ioc (0 : ℝ) 1)) =
        Measure.pi (fun _ ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      rw [← Measure.restrict_pi_pi]; rfl
    rw [hpi]
    refine MeasureTheory.measurePreserving_pi _ _ fun _ ↦ ?_
    simpa [AddCircle.volume_eq_smul_haarAddCircle] using UnitAddCircle.measurePreserving_mk 0
  trans ∫ t in Set.pi Set.univ fun _ : ι ↦ Set.Ioc (0 : ℝ) 1, g fun i ↦ (t i : UnitAddCircle)
  · refine MeasureTheory.setIntegral_congr_set ?_
    rw [volume_pi]
    exact Measure.pi_Ioc_ae_eq_pi_Icc.symm
  · rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]

def periodicLift {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℂ)
    (x : ι → UnitAddCircle) : ℂ :=
  f fun i ↦ (AddCircle.equivIoc (1 : ℝ) 0 (x i) : ℝ)

theorem periodicLift_coe {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℂ}
    (hf : ∀ (n : ι → ℤ) (t : ι → ℝ), f (t + fun i ↦ (n i : ℝ)) = f t) (t : ι → ℝ) :
    periodicLift f (fun i ↦ (t i : UnitAddCircle)) = f t := by
  have hdiff : ∀ i : ι, ∃ n : ℤ, (AddCircle.equivIoc (1 : ℝ) 0 (t i : UnitAddCircle) : ℝ) =
      t i + (n : ℝ) := by
    intro i
    have hcoe : (((AddCircle.equivIoc (1 : ℝ) 0 (t i : UnitAddCircle) : ℝ) - t i : ℝ) :
        UnitAddCircle) = 0 := by
      simp [AddCircle.coe_equivIoc]
    rw [QuotientAddGroup.eq_zero_iff] at hcoe
    obtain ⟨n, hn⟩ := hcoe
    refine ⟨n, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hn
    linarith
  choose n hn using hdiff
  change f (fun i ↦ (AddCircle.equivIoc (1 : ℝ) 0 (t i : UnitAddCircle) : ℝ)) = f t
  rw [show (fun i ↦ (AddCircle.equivIoc (1 : ℝ) 0 (t i : UnitAddCircle) : ℝ)) =
      t + fun i ↦ (n i : ℝ) from funext hn]
  exact hf n t

theorem continuous_periodicLift {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℂ}
    (hfc : Continuous f)
    (hf : ∀ (n : ι → ℤ) (t : ι → ℝ), f (t + fun i ↦ (n i : ℝ)) = f t) :
    Continuous (periodicLift f) := by
  have hq : Topology.IsQuotientMap (Pi.map fun _ : ι ↦ ((↑) : ℝ → UnitAddCircle)) :=
    (IsOpenQuotientMap.piMap fun _ : ι ↦
      ⟨QuotientAddGroup.mk_surjective, continuous_quot_mk, QuotientAddGroup.isOpenMap_coe⟩).isQuotientMap
  rw [hq.continuous_iff]
  have heq : (periodicLift f ∘ Pi.map fun _ : ι ↦ ((↑) : ℝ → UnitAddCircle)) = f :=
    funext fun t ↦ periodicLift_coe hf t
  rwa [heq]

private instance {ι : Type*} [Fintype ι] :
    Measure.IsAddLeftInvariant (Measure.pi fun _ : ι ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
  refine ⟨fun c ↦ (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (by fun_prop) (.univ_pi hs)]
  have hpre : (c + ·) ⁻¹' Set.pi Set.univ s = Set.pi Set.univ fun i ↦ (c i + ·) ⁻¹' s i := by
    ext x; simp
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ MeasureTheory.measure_preimage_add AddCircle.haarAddCircle (c i) (s i)

theorem integral_piIcc_add_right {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℂ}
    (hfc : Continuous f) (hf : ∀ (n : ι → ℤ) (t : ι → ℝ), f (t + fun i ↦ (n i : ℝ)) = f t)
    (s : ι → ℝ) :
    (∫ t in Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1, f (t + s)) =
      ∫ t in Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1, f t := by
  have h1 : ∀ t : ι → ℝ, f (t + s) =
      periodicLift f ((fun i ↦ (t i : UnitAddCircle)) + fun i ↦ (s i : UnitAddCircle)) := by
    intro t
    change f (t + s) = periodicLift f (fun i ↦ (t i : UnitAddCircle) + (s i : UnitAddCircle))
    simp_rw [← QuotientAddGroup.mk_add]
    exact (periodicLift_coe hf (t + s)).symm
  have hm : Measurable (periodicLift f) :=
    hfc.measurable.comp <| measurable_pi_iff.mpr fun i ↦ measurable_subtypeVal.comp
      ((AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable.comp (measurable_pi_apply i))
  simp_rw [h1]
  rw [integral_piIcc_eq_torus (g := fun x ↦ periodicLift f (x + fun i ↦ (s i : UnitAddCircle)))
      (hm.comp (measurable_id.add_const (fun i ↦ (s i : UnitAddCircle)))),
    integral_add_right_eq_self, ← integral_piIcc_eq_torus hm]
  simp_rw [periodicLift_coe hf]

/-- Haar invariance of the `[0, 1]^n` integral of a `ℤ^n`-periodic continuous function under a
surjective `ℤ`-linear map (in particular, any unimodular `ℤ`-linear equivalence). -/
theorem integral_piIcc_linearEquiv_int {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : ι₂ → ι₁ → ℤ)
    (hsurj : Function.Surjective (fun (t : ι₁ → ℝ) (i : ι₂) ↦ ∑ j, (A i j : ℝ) * t j))
    {f : (ι₂ → ℝ) → ℂ} (hfc : Continuous f)
    (hf : ∀ (n : ι₂ → ℤ) (s : ι₂ → ℝ), f (s + fun i ↦ (n i : ℝ)) = f s) :
    (∫ t in Set.pi Set.univ fun _ : ι₁ ↦ Set.Icc (0 : ℝ) 1,
      f (fun i ↦ ∑ j, (A i j : ℝ) * t j)) =
      ∫ s in Set.pi Set.univ fun _ : ι₂ ↦ Set.Icc (0 : ℝ) 1, f s := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hvol₁ : (Measure.pi fun _ : ι₁ ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) = volume := by
    rw [volume_pi]; congr 1; funext _; simp [AddCircle.volume_eq_smul_haarAddCircle]
  have hvol₂ : (Measure.pi fun _ : ι₂ ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) = volume := by
    rw [volume_pi]; congr 1; funext _; simp [AddCircle.volume_eq_smul_haarAddCircle]
  have hm : Measurable (periodicLift f) :=
    hfc.measurable.comp <| measurable_pi_iff.mpr fun i ↦ measurable_subtypeVal.comp
      ((AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable.comp (measurable_pi_apply i))
  let Tbar : (ι₁ → UnitAddCircle) →+ (ι₂ → UnitAddCircle) :=
    ⟨⟨fun x i ↦ ∑ j, A i j • x j, by ext i; simp⟩,
     fun _ _ ↦ by ext i; simp [smul_add, Finset.sum_add_distrib]⟩
  have hTbar : ∀ t : ι₁ → ℝ, Tbar (fun j ↦ (t j : UnitAddCircle)) =
      fun i ↦ ((∑ j, (A i j : ℝ) * t j : ℝ) : UnitAddCircle) := fun t ↦ by
    ext i; simp [Tbar, ← zsmul_eq_mul, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul]
  have hcont : Continuous Tbar := by unfold Tbar; dsimp; fun_prop
  have hmp : MeasurePreserving Tbar volume volume := AddMonoidHom.measurePreserving hcont
    (fun y ↦ by
      choose s hs using fun i ↦ QuotientAddGroup.mk_surjective (y i)
      obtain ⟨t, ht⟩ := hsurj s
      exact ⟨fun j ↦ (t j : UnitAddCircle), by
        rw [hTbar]; ext i; exact (congrArg ((↑) : ℝ → UnitAddCircle) (congr_fun ht i)).trans (hs i)⟩) (by simp)
  have h1 : ∀ t : ι₁ → ℝ, f (fun i ↦ ∑ j, (A i j : ℝ) * t j) =
      (periodicLift f ∘ Tbar) (fun j ↦ (t j : UnitAddCircle)) := fun t ↦ by
    simp only [Function.comp_apply, hTbar]
    exact (periodicLift_coe hf _).symm
  simp_rw [h1]
  rw [integral_piIcc_eq_torus (hm.comp hcont.measurable), hvol₁,
    show (periodicLift f ∘ Tbar) = fun x ↦ periodicLift f (Tbar x) from rfl,
    ← integral_map hcont.measurable.aemeasurable (hmp.map_eq ▸ hm.aestronglyMeasurable),
    hmp.map_eq, ← hvol₂, ← integral_piIcc_eq_torus hm]
  simp_rw [periodicLift_coe hf]

end Lib.HilbertModularForms
