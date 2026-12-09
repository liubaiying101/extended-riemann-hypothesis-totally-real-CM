module

public import Lib.HilbertModularForms.Hecke.CosetDecomp
public import Lib.HilbertModularForms.Hecke.CuspFiniteness
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Lib.HilbertModularForms.FiniteDim.FourierTail
import Mathlib.Tactic.TypeStar

/-!
# Adelic cusp constant terms and `atImInfty` limit characterization

Develops the constant-term tools needed for DK21 Theorem 5.1 (Proof 2):
* `tendsto_atImInfty_fourierCoeff_zero`: unit-free limit `φ(z) → fourierCoeff I φ 0` along
  `atImInfty` for any holomorphic, `I`-periodic, bounded function `φ`.
* `rawConstTerm`: unnormalized constant term `fourierCoeff (cuspPeriodIdeal 𝔫 g) (f · g) 0`,
  characterized uniquely as the `atImInfty` limit of `z ↦ f z g`.
* `adelicNormConstTerm`: purely adelic normalized constant term `W(g) · c₀(f, g)`,
  `K₁(𝔫)`-invariant and `B⁺(F)`-equivariant by `borelSign k ℂ b`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Unit-free limit theorem: any holomorphic, `I`-periodic function bounded along `atImInfty`
converges to its constant Fourier coefficient `fourierCoeff I φ 0` along `atImInfty`. -/
theorem tendsto_atImInfty_fourierCoeff_zero {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    (hbdd : φ =O[atImInfty] fun _ ↦ (1 : ℂ)) :
    Tendsto φ atImInfty (𝓝 (fourierCoeff I φ 0)) := by
  classical
  set c₀ := fourierCoeff I φ 0
  let ψ : HilbertHalfSpace F → ℂ := fun z ↦ φ z - c₀
  suffices hψ : Tendsto ψ atImInfty (𝓝 0) by
    have hφ : φ = fun z ↦ ψ z + c₀ := funext fun z ↦ by simp [ψ]
    rw [hφ]; simpa using hψ.add tendsto_const_nhds
  have hhol' : IsHolomorphic ψ := by
    have hψeq : ψ = φ + (-1 : ℂ) • (fun _ ↦ c₀) := by ext z; simp [ψ, sub_eq_add_neg]
    rw [hψeq]; exact hhol.add ((isHolomorphic_const c₀).smul (-1))
  have hper' : IsPeriodic I ψ := fun β hβ z ↦ by simp [ψ, hper β hβ z]
  have hbdd' : ψ =O[atImInfty] fun _ ↦ (1 : ℂ) := hbdd.sub (isBigO_const_one ℂ c₀ atImInfty)
  have h0 : fourierCoeff I ψ 0 = 0 := by
    have h1 := fourierCoeff_add I hhol (isHolomorphic_const (-c₀)) 0
    have h2 : φ + (fun _ ↦ -c₀) = ψ := by ext z; simp [ψ, sub_eq_add_neg]
    have h3 : fourierCoeff I (fun _ : HilbertHalfSpace F ↦ -c₀) 0 = -c₀ := by
      rw [fourierCoeff_of_mem_dual _ (Submodule.zero_mem _)]
      simp [eF, MeasureTheory.measureReal_def, volume_unitCube]
    rw [← h2, h1, h3, add_neg_cancel]
  obtain ⟨C, M, hC0, hMpos, hCM⟩ := exists_atImInfty_bound hbdd'
  have hc : 0 < Real.pi * M := mul_pos Real.pi_pos hMpos
  let S₀ : ℝ := C * ∑' b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
    if NumberField.IsTotallyPositive b.1 then
      Real.exp (-(Real.pi * M) * ∑ w : InfinitePlace F, realEmb w b.1)
    else 0
  have hmin : ∃ δ : ℝ, 0 < δ ∧ ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
      NumberField.IsTotallyPositive b.1 → δ ≤ ∑ w : InfinitePlace F, realEmb w b.1 := by
    have hfin := finite_dual_pos_trace_le I 1
    let Tset : Set F := {b : F | b ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) ∧
        NumberField.IsTotallyPositive b ∧ ∑ w : InfinitePlace F, realEmb w b ≤ 1}
    by_cases hne : Tset.Nonempty
    · let hTfin := hfin.subset (fun b (hb : b ∈ Tset) ↦ ⟨hb.1, Or.inr hb.2.1, hb.2.2⟩)
      let s := hTfin.toFinset
      have hsne : s.Nonempty := by obtain ⟨b, hb⟩ := hne; exact ⟨b, hTfin.mem_toFinset.mpr hb⟩
      let δ := s.inf' hsne fun b ↦ ∑ w : InfinitePlace F, realEmb w b
      refine ⟨δ, (Finset.lt_inf'_iff hsne).mpr fun b hb ↦ ?_, fun b hb ↦ ?_⟩
      · have htp : NumberField.IsTotallyPositive b := (hTfin.mem_toFinset.mp hb).2.1
        exact Finset.sum_pos (fun w _ ↦ NumberField.isTotallyPositive_iff.mp htp w (IsTotallyReal.isReal w)) Finset.univ_nonempty
      · by_cases hle : ∑ w : InfinitePlace F, realEmb w b.1 ≤ 1
        · exact Finset.inf'_le (fun x ↦ ∑ w : InfinitePlace F, realEmb w x) (hTfin.mem_toFinset.mpr ⟨b.2, hb, hle⟩)
        · exact (Finset.inf'_le (fun x ↦ ∑ w : InfinitePlace F, realEmb w x) hsne.choose_spec).trans
            ((hTfin.mem_toFinset.mp hsne.choose_spec).2.2.trans (le_of_not_ge hle))
    · refine ⟨1, zero_lt_one, fun b hb ↦ ?_⟩
      by_contra hlt; exact hne ⟨b.1, b.2, hb, (not_le.mp hlt).le⟩
  obtain ⟨δ, hδpos, hδ⟩ := hmin
  have htend : Tendsto (fun Y : ℝ ↦ Real.exp (-Real.pi * δ * (Y - 2 * M)) * S₀) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using
      (Real.tendsto_exp_atBot.comp <| Filter.Tendsto.const_mul_atTop_of_neg
        (neg_lt_zero.mpr (mul_pos Real.pi_pos hδpos))
        (tendsto_id.atTop_add tendsto_const_nhds)).mul_const S₀
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp (htend.eventually_lt_const hε)
  let Y : ℝ := max (2 * M) Y₀
  rw [Filter.Eventually, atImInfty, Filter.mem_comap]
  refine ⟨Set.pi Set.univ fun _ ↦ Set.Ici Y,
    Filter.pi_mem_pi Set.finite_univ fun _ _ ↦ Filter.Ici_mem_atTop Y, fun z hz ↦ ?_⟩
  have hsum := hasSum_fourier_of_isBigO hhol' hper' hbdd' z
  have hbd (b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)}) :
      ‖fourierCoeff I ψ b.1 * eF b.1 z‖ ≤
        Real.exp (-Real.pi * δ * (Y - 2 * M)) * (C *
          if NumberField.IsTotallyPositive b.1 then
            Real.exp (-(Real.pi * M) * ∑ w : InfinitePlace F, realEmb w b.1)
          else 0) := by
    by_cases hfc : fourierCoeff I ψ b.1 = 0
    · simp only [hfc, zero_mul, norm_zero]; split_ifs <;> positivity
    have htp : NumberField.IsTotallyPositive b.1 :=
      (fourierCoeff_support_totallyPositive_of_isBigO hhol' hper' hbdd' hfc).resolve_left
        (fun hb0 ↦ hfc (hb0 ▸ h0))
    simp only [htp, ↓reduceIte]
    have hfc_bd := norm_fourierCoeff_le_exp hhol' hper' (fun _ ↦ M) (fun _ ↦ hMpos)
      (fun t _ ↦ hCM _ fun w ↦ by simp [realLinCombAt_im]) b.1
    have heF_norm : ‖eF b.1 z‖ =
        Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w b.1 * (z w).im) := by
      simp only [eF, Complex.norm_exp]; congr 1; simp [Complex.mul_re, Finset.mul_sum]
    rw [norm_mul, heF_norm]
    refine (mul_le_mul_of_nonneg_right hfc_bd (Real.exp_nonneg _)).trans ?_
    rw [mul_assoc, ← Real.exp_add, mul_left_comm _ C, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0
    set T := ∑ w : InfinitePlace F, realEmb w b.1
    have hT : ∑ w : InfinitePlace F, realEmb w b.1 * Y ≤
        ∑ w : InfinitePlace F, realEmb w b.1 * (z w).im :=
      Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hz w (Set.mem_univ w))
        (NumberField.isTotallyPositive_iff.mp htp w (IsTotallyReal.isReal w)).le
    have hT' : Y * T ≤ ∑ w : InfinitePlace F, realEmb w b.1 * (z w).im := by
      simpa [T, Finset.mul_sum, mul_comm] using hT
    have hM' : ∑ w : InfinitePlace F, realEmb w b.1 * M = M * T := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hY2M : 0 ≤ Y - 2 * M := sub_nonneg.mpr (le_max_left _ _)
    have h1 : Real.pi * δ * (Y - 2 * M) ≤ Real.pi * (Y - 2 * M) * T := by
      have := mul_le_mul_of_nonneg_left (hδ b htp) (mul_nonneg Real.pi_pos.le hY2M); linarith
    have hposT : 0 ≤ T := (hδpos.trans_le (hδ b htp)).le
    have h2 : Real.pi * (Y - M) * T ≥ 0 := mul_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) hposT
    rw [hM']; nlinarith [Real.pi_pos, hT', h1, h2]
  have hsum_bd : HasSum (fun b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} ↦
      Real.exp (-Real.pi * δ * (Y - 2 * M)) * (C *
        if NumberField.IsTotallyPositive b.1 then
          Real.exp (-(Real.pi * M) * ∑ w : InfinitePlace F, realEmb w b.1)
        else 0)) (Real.exp (-Real.pi * δ * (Y - 2 * M)) * S₀) :=
    (((summable_exp_neg_trace_dual I hc).hasSum).mul_left C).mul_left _
  exact lt_of_le_of_lt (by simpa [dist_zero_right] using hsum.norm_le_of_bounded hsum_bd hbd)
    (hY₀ Y (le_max_right _ _))

/-- Unnormalized constant term `c₀(f, g)` of `f` at `g ∈ GL₂(𝔸ᶠ)`. -/
def rawConstTerm (𝔫 : (Ideal (𝓞 F))⁰) (f : AdelicFn F) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : ℂ :=
  fourierCoeff (cuspPeriodIdeal 𝔫 g) (fun z ↦ f z g) 0

theorem tendsto_rawConstTerm {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    Tendsto (fun z ↦ f z g) atImInfty (𝓝 (rawConstTerm 𝔫 f g)) :=
  tendsto_atImInfty_fourierCoeff_zero (hf.1.2 g) (isPeriodic_at_cusp hf g) (hf.2 g)

theorem rawConstTerm_eq_of_tendsto {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} {c : ℂ}
    (hc : Tendsto (fun z ↦ f z g) atImInfty (𝓝 c)) :
    rawConstTerm 𝔫 f g = c := by
  have : Filter.NeBot (atImInfty (F := F)) := by
    rw [atImInfty]
    refine Filter.comap_neBot fun t ht ↦ ?_
    obtain ⟨_, T, hT, hTS⟩ := Filter.mem_pi'.mp ht
    choose m hm using fun w ↦ Filter.mem_atTop_sets.mp (hT w)
    let z : HilbertHalfSpace F := fun w ↦
      ⟨((max (1 : ℝ) (m w) : ℝ) : ℂ) * Complex.I, by simp⟩
    exact ⟨z, hTS fun w _ ↦ hm w _ (by simp [z])⟩
  exact tendsto_nhds_unique (tendsto_rawConstTerm hf g) hc

theorem rawConstTerm_add {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f₁ f₂ : AdelicFn F}
    (hf₁ : f₁ ∈ ModularForms k (K1 𝔫)) (hf₂ : f₂ ∈ ModularForms k (K1 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    rawConstTerm 𝔫 (f₁ + f₂) g = rawConstTerm 𝔫 f₁ g + rawConstTerm 𝔫 f₂ g :=
  rawConstTerm_eq_of_tendsto ((ModularForms k (K1 𝔫)).add_mem hf₁ hf₂)
    ((tendsto_rawConstTerm hf₁ g).add (tendsto_rawConstTerm hf₂ g))

theorem rawConstTerm_smul {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} (a : ℂ) {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    rawConstTerm 𝔫 (a • f) g = a * rawConstTerm 𝔫 f g :=
  rawConstTerm_eq_of_tendsto ((ModularForms k (K1 𝔫)).smul_mem a hf)
    ((tendsto_rawConstTerm hf g).const_mul a)

theorem rawConstTerm_mul_K1 {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    rawConstTerm 𝔫 f (g * u) = rawConstTerm 𝔫 f g :=
  rawConstTerm_eq_of_tendsto hf (by simpa only [mem_invariantSubmodule_iff.mp hf.1.1.2 u hu] using tendsto_rawConstTerm hf g)

theorem rawConstTerm_heckeU {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime) (hdvd : 𝔮.1 ∣ 𝔫.1)
    [Fintype (𝓞 F ⧸ 𝔮.1)] {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    rawConstTerm 𝔫 (heckeU k 𝔫 𝔮 f) g =
      heckeNormFactor k 𝔮 * ∑ r : 𝓞 F ⧸ 𝔮.1, rawConstTerm 𝔫 f (g * heckeCosetRep 𝔮 h𝔮 r) := by
  classical
  refine rawConstTerm_eq_of_tendsto (heckeU_mem_ModularForms hf) ?_
  have heq : (fun z ↦ heckeU k 𝔫 𝔮 f z g) =
      fun z ↦ heckeNormFactor k 𝔮 * ∑ r : 𝓞 F ⧸ 𝔮.1, f z (g * heckeCosetRep 𝔮 h𝔮 r) := by
    ext z; rw [heckeU, heckeT_eq_sum_of_dvd k h𝔮 hdvd hf.1.1.2]; simp [rightTranslate, Finset.sum_apply]
  have hsum : ∀ s : Finset (𝓞 F ⧸ 𝔮.1), Tendsto (fun z ↦ ∑ r ∈ s, f z (g * heckeCosetRep 𝔮 h𝔮 r))
      atImInfty (𝓝 (∑ r ∈ s, rawConstTerm 𝔫 f (g * heckeCosetRep 𝔮 h𝔮 r))) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | @insert r s hr ih => simp_rw [Finset.sum_insert hr]; exact (tendsto_rawConstTerm hf _).add ih
  rw [heq]; exact (hsum Finset.univ).const_mul _

theorem tendsto_atImInfty_borel {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F) :
    Tendsto (fun z : HilbertHalfSpace F ↦ b • z) atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff, Filter.tendsto_pi]; intro w
  have hdet_pos : 0 < ((toGLReal w b).det : ℝ) := toGLReal_det_pos hb.1 w
  have hd_ne : realEmb w ((b : Matrix (Fin 2) (Fin 2) F) 1 1) ≠ 0 :=
    (map_ne_zero_iff (realEmb w) (RingHom.injective _)).mpr (borel_diag_entries_ne_zero hb).2
  have him : ∀ z : HilbertHalfSpace F,
      ((b • z) w).im = ((toGLReal w b).det : ℝ) / (realEmb w ((b : Matrix (Fin 2) (Fin 2) F) 1 1)) ^ 2 * (z w).im := fun z ↦ by
    rw [smul_apply, UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hdet_pos,
      show UpperHalfPlane.denom (toGLReal w b) (z w) = (realEmb w ((b : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ) by
        simp [UpperHalfPlane.denom, toGLReal, hb.2], Complex.normSq_ofReal, sq]; ring
  simp only [Function.comp_def, him]
  exact ((Filter.tendsto_pi.mp (Filter.tendsto_comap : Tendsto (fun z : HilbertHalfSpace F ↦
    fun v ↦ (z v).im) atImInfty (Filter.pi fun _ ↦ Filter.atTop))) w).const_mul_atTop
    (div_pos hdet_pos (sq_pos_of_ne_zero hd_ne))

theorem rawConstTerm_mul_borel {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    rawConstTerm 𝔫 f (diagEmb b * g) =
      (((|(Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 0 0) : ℝ)| ^ (-(k : ℝ) / 2) *
        |(Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 1 1) : ℝ)| ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        borelSign k ℂ b) * rawConstTerm 𝔫 f g := by
  set a : F := (b : Matrix (Fin 2) (Fin 2) F) 0 0
  set d : F := (b : Matrix (Fin 2) (Fin 2) F) 1 1
  have ha0 : a ≠ 0 := (borel_diag_entries_ne_zero hb).1
  have hd0 : d ≠ 0 := (borel_diag_entries_ne_zero hb).2
  have hna0 : (Algebra.norm ℚ a : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr ha0)
  have hnd0 : (Algebra.norm ℚ d : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hd0)
  have hdet_eq : (b.det : F) = a * d := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hb.2, mul_zero, sub_zero]
  have hprod_emb : ∏ w : InfinitePlace F, realEmb w d = (Algebra.norm ℚ d : ℝ) := by
    have h : ((∏ w : InfinitePlace F, realEmb w d : ℝ) : ℂ) = ((Algebra.norm ℚ d : ℚ) : ℂ) := by
      rw [Complex.ofReal_prod]; simp only [realEmb, InfinitePlace.embedding_of_isReal_apply]
      rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ d), Algebra.norm_eq_prod_embeddings ℚ ℂ d,
        ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ d)
          (fun σ : F →ₐ[ℚ] ℂ ↦ σ d) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
      exact Fintype.prod_bijective InfinitePlace.embedding
        ⟨InfinitePlace.embedding_injective F, fun φ ↦
          ⟨InfinitePlace.mk φ, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩
        _ _ fun _ ↦ rfl
    exact_mod_cast h
  have haut_fac : ∀ z : HilbertHalfSpace F, automorphyFactor k b z =
      (((|(Algebra.norm ℚ a : ℝ)| ^ ((k : ℝ) / 2) *
        |(Algebra.norm ℚ d : ℝ)| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * borelSign k ℂ b) := fun z ↦ by
    have hprod : ∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w b) (z w)) ^ (-k) =
        ((Algebra.norm ℚ d : ℝ) : ℂ) ^ (-k) := by
      have hden (w : InfinitePlace F) : UpperHalfPlane.denom (toGLReal w b) (z w) = (realEmb w d : ℂ) := by
        simp [UpperHalfPlane.denom, toGLReal, hb.2, d]
      let powHom : ℂ →* ℂ := { toFun := (· ^ (-k)), map_one' := one_zpow _, map_mul' := fun x y ↦ mul_zpow x y (-k) }
      have hpow : ∏ w : InfinitePlace F, ((realEmb w d : ℝ) : ℂ) ^ (-k) =
          (∏ w : InfinitePlace F, ((realEmb w d : ℝ) : ℂ)) ^ (-k) :=
        (map_prod powHom (fun w : InfinitePlace F ↦ ((realEmb w d : ℝ) : ℂ)) Finset.univ).symm
      simp_rw [hden]; rw [hpow, ← Complex.ofReal_prod, hprod_emb]
    have hdet : detNormFactor k b =
        ((|(Algebra.norm ℚ a : ℝ)| ^ ((k : ℝ) / 2) * |(Algebra.norm ℚ d : ℝ)| ^ ((k : ℝ) / 2) : ℝ) : ℂ) := by
      simp only [detNormFactor, hdet_eq, map_mul, Rat.cast_mul, abs_mul,
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    have hsgn : ((Algebra.norm ℚ d : ℝ) : ℂ) ^ (-k) =
        ((|(Algebra.norm ℚ d : ℝ)| ^ (-k) : ℝ) : ℂ) * borelSign k ℂ b := by
      classical
      unfold borelSign
      change ((Algebra.norm ℚ d : ℝ) : ℂ) ^ (-k) =
        ((|(Algebra.norm ℚ d : ℝ)| ^ (-k) : ℝ) : ℂ) *
          if Even k ∨ 0 < Algebra.norm ℚ d then 1 else -1
      by_cases hpos : 0 < Algebra.norm ℚ d
      · have hposR : 0 < (Algebra.norm ℚ d : ℝ) := Rat.cast_pos.mpr hpos
        simp [hpos, abs_of_pos hposR]
      · have hnegR : (Algebra.norm ℚ d : ℝ) < 0 := lt_of_le_of_ne (Rat.cast_nonpos.mpr (not_lt.mp hpos)) hnd0
        rw [abs_of_neg hnegR, show ((Algebra.norm ℚ d : ℝ) : ℂ) = (-1 : ℂ) * (-(Algebra.norm ℚ d : ℝ) : ℝ) by push_cast; ring,
          mul_zpow, mul_comm, Complex.ofReal_zpow]
        congr 1; simp only [hpos, or_false]
        split_ifs with hev
        · exact hev.neg.neg_one_zpow
        · rw [zpow_neg, inv_eq_iff_eq_inv, show (-1 : ℂ)⁻¹ = -1 by norm_num]
          exact (Int.not_even_iff_odd.mp hev).neg_one_zpow
    rw [automorphyFactor, hdet, hprod, hsgn, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2; rw [mul_assoc, ← Real.rpow_intCast |(Algebra.norm ℚ d : ℝ)| (-k),
      ← Real.rpow_add (abs_pos.mpr hnd0)]; congr 2; push_cast; ring
  have hlim : rawConstTerm 𝔫 f g =
      (((|(Algebra.norm ℚ a : ℝ)| ^ ((k : ℝ) / 2) *
        |(Algebra.norm ℚ d : ℝ)| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * borelSign k ℂ b) *
        rawConstTerm 𝔫 f (diagEmb b * g) := by
    refine rawConstTerm_eq_of_tendsto hf ?_
    have hfun : (fun z ↦ f z g) = fun z ↦
        (((|(Algebra.norm ℚ a : ℝ)| ^ ((k : ℝ) / 2) *
          |(Algebra.norm ℚ d : ℝ)| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * borelSign k ℂ b) *
          f (b • z) (diagEmb b * g) := by
      ext z
      have h := congrFun (mem_automorphicSubmodule_iff.mp hf.1.1.1 b hb.1 g) z
      rw [← h, slash, haut_fac z]
    rw [hfun]
    exact ((tendsto_rawConstTerm hf (diagEmb b * g)).comp (tendsto_atImInfty_borel hb)).const_mul _
  have hinv_sgn : borelSign k ℂ b * borelSign k ℂ b = 1 := by
    classical unfold borelSign; split_ifs <;> norm_num
  have hinv_a : |(Algebra.norm ℚ a : ℝ)| ^ (-(k : ℝ) / 2) * |(Algebra.norm ℚ a : ℝ)| ^ ((k : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (abs_pos.mpr hna0), neg_div, neg_add_cancel, Real.rpow_zero]
  have hinv_d : |(Algebra.norm ℚ d : ℝ)| ^ ((k : ℝ) / 2) * |(Algebra.norm ℚ d : ℝ)| ^ (-(k : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (abs_pos.mpr hnd0), neg_div, add_neg_cancel, Real.rpow_zero]
  rw [hlim, ← mul_assoc]
  have h1 : (((|(Algebra.norm ℚ a : ℝ)| ^ (-(k : ℝ) / 2) * |(Algebra.norm ℚ d : ℝ)| ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
      borelSign k ℂ b) * (((|(Algebra.norm ℚ a : ℝ)| ^ ((k : ℝ) / 2) *
      |(Algebra.norm ℚ d : ℝ)| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * borelSign k ℂ b) = 1 := by
    calc _ = ((((|(Algebra.norm ℚ a : ℝ)| ^ (-(k : ℝ) / 2) * |(Algebra.norm ℚ a : ℝ)| ^ ((k : ℝ) / 2)) *
          (|(Algebra.norm ℚ d : ℝ)| ^ ((k : ℝ) / 2) * |(Algebra.norm ℚ d : ℝ)| ^ (-(k : ℝ) / 2)) : ℝ) : ℂ) *
          (borelSign k ℂ b * borelSign k ℂ b)) := by push_cast; ring
      _ = 1 := by rw [hinv_a, hinv_d, hinv_sgn]; norm_num
  rw [h1, one_mul]

/-- Purely adelic normalized constant term `C(f, g) = W(g) · c₀(f, g)`. -/
def adelicNormConstTerm (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (f : AdelicFn F)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : ℂ :=
  (adelicConstWeight k g : ℂ) * rawConstTerm 𝔫 f g

theorem adelicNormConstTerm_eq_zero_iff (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (f : AdelicFn F)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    adelicNormConstTerm k 𝔫 f g = 0 ↔ rawConstTerm 𝔫 f g = 0 := by
  simp [adelicNormConstTerm, (adelicConstWeight_pos k g).ne']

theorem adelicNormConstTerm_add {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f₁ f₂ : AdelicFn F}
    (hf₁ : f₁ ∈ ModularForms k (K1 𝔫)) (hf₂ : f₂ ∈ ModularForms k (K1 𝔫))
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    adelicNormConstTerm k 𝔫 (f₁ + f₂) g =
      adelicNormConstTerm k 𝔫 f₁ g + adelicNormConstTerm k 𝔫 f₂ g := by
  simp [adelicNormConstTerm, rawConstTerm_add hf₁ hf₂, mul_add]

theorem adelicNormConstTerm_smul {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} (a : ℂ) {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    adelicNormConstTerm k 𝔫 (a • f) g = a * adelicNormConstTerm k 𝔫 f g := by
  simp only [adelicNormConstTerm, rawConstTerm_smul a hf]; ring

theorem adelicNormConstTerm_mul_K1 {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    adelicNormConstTerm k 𝔫 f (g * u) = adelicNormConstTerm k 𝔫 f g := by
  simp [adelicNormConstTerm, adelicConstWeight_mul_K1 hu g, rawConstTerm_mul_K1 hf hu g]

theorem adelicNormConstTerm_mul_borel {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    adelicNormConstTerm k 𝔫 f (diagEmb b * g) = borelSign k ℂ b * adelicNormConstTerm k 𝔫 f g := by
  have hna : 0 < |(Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 0 0) : ℝ)| :=
    abs_pos.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr (borel_diag_entries_ne_zero hb).1))
  have hnd : 0 < |(Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 1 1) : ℝ)| :=
    abs_pos.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr (borel_diag_entries_ne_zero hb).2))
  have h1 : |(Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 0 0) : ℝ)| ^ ((k : ℝ) / 2) *
      |(Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 0 0) : ℝ)| ^ (-(k : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hna, neg_div, add_neg_cancel, Real.rpow_zero]
  have h2 : |(Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 1 1) : ℝ)| ^ (-(k : ℝ) / 2) *
      |(Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 1 1) : ℝ)| ^ ((k : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hnd, neg_div, neg_add_cancel, Real.rpow_zero]
  unfold adelicNormConstTerm; rw [adelicConstWeight_mul_borel k hb g, rawConstTerm_mul_borel hf hb g]
  have hrearr : ((|(Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 0 0) : ℝ)| ^ ((k : ℝ) / 2) *
        |(Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 1 1) : ℝ)| ^ (-(k : ℝ) / 2) *
        adelicConstWeight k g : ℝ) : ℂ) *
      ((((|(Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 0 0) : ℝ)| ^ (-(k : ℝ) / 2) *
        |(Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 1 1) : ℝ)| ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
        borelSign k ℂ b) * rawConstTerm 𝔫 f g) =
      ((((|(Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 0 0) : ℝ)| ^ ((k : ℝ) / 2) *
        |(Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 0 0) : ℝ)| ^ (-(k : ℝ) / 2)) *
        (|(Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 1 1) : ℝ)| ^ (-(k : ℝ) / 2) *
        |(Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 1 1) : ℝ)| ^ ((k : ℝ) / 2)) : ℝ) : ℂ) *
        (borelSign k ℂ b * ((adelicConstWeight k g : ℂ) * rawConstTerm 𝔫 f g))) := by push_cast; ring
  rw [hrearr, h1, h2]; norm_num

theorem mem_CuspForms_iff_rawConstTerm_eq_zero {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) :
    f ∈ CuspForms k (K1 𝔫) ↔ ∀ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], rawConstTerm 𝔫 f g = 0 :=
  ⟨fun h g ↦ rawConstTerm_eq_of_tendsto hf (h.2 g),
   fun h ↦ ⟨hf, fun g ↦ by simpa [h g] using tendsto_rawConstTerm hf g⟩⟩

theorem normConstTerm_eq_zero_iff_rawConstTerm (P : PolarizationData F) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (𝒜 : CuspRep F) :
    normConstTerm P k 𝔫 f 𝒜 = 0 ↔ rawConstTerm 𝔫 f (cuspRepToGL P 𝒜) = 0 := by
  have hpos : ∀ I : (FractionalIdeal (𝓞 F)⁰ F)ˣ, (0 : ℝ) < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) := fun I ↦ by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I)))
  have h1 : normFactor P k 𝒜.cl ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (hpos _) _).ne'
  have h2 : ((((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (hpos _) _).ne'
  have h3 : detNormFactor k 𝒜.mat ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr
    (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr 𝒜.mat.det.ne_zero))) _).ne'
  simp [normConstTerm, rawConstTerm, h1, h2, h3]

theorem rawConstTerm_eq_zero_of_normConstTerm (P : PolarizationData F) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫))
    {S : Set (AdelicCusp F 𝔫)}
    (h : ∀ 𝒜 : CuspRep F, 𝒜.toCusp P 𝔫 ∈ S → normConstTerm P k 𝔫 f 𝒜 = 0)
    {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hg : mkAdelicCusp 𝔫 g ∈ S) :
    rawConstTerm 𝔫 f g = 0 := by
  have h0 := (normConstTerm_eq_zero_iff_rawConstTerm P (cuspRepOfGL P 𝔫 g)).mp
    (h _ (by rwa [cuspRepOfGL_toCusp]))
  obtain ⟨_, hu, hgeq⟩ := componentDecomp_spec P 𝔫 g
  rw [show g = cuspRepToGL P (cuspRepOfGL P 𝔫 g) * (componentDecomp P 𝔫 g).2.2 by
    simpa [cuspRepToGL, cuspRepOfGL] using hgeq, rawConstTerm_mul_K1 hf hu, h0]

end Lib.HilbertModularForms
