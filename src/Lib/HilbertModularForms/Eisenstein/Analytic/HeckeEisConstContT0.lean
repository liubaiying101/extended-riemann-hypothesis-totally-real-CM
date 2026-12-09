module

public import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisConstContT0Rewrite
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharAlgebra
import Lib.Speed
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.RealParity

/-!
# Continuation of the `u ≠ 0, t = 0` constant term of `heckeEisRawS` at `∞`

Re-exports `heckeEisRawST0` from `HeckeEisConstContT0Rewrite` and proves
`exists_heckeEisRawS_t0_continuation` on `{Re s > -1/4} \ {1 - k/2}`, continuous at `s = 0`,
vanishing at `s = 0` for `k ≥ 2` and evaluating to the second term of `heckeEisAtInftyConst` at
`k = 1`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma card_infinitePlace_eq_finrank : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
  classical
  have h1 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
  have h2 : NumberField.InfinitePlace.nrComplexPlaces F = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun w ↦
    (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr w.2) (NumberField.IsTotallyReal.isReal w.1)⟩
  have h3 : NumberField.InfinitePlace.nrRealPlaces F = Fintype.card (InfinitePlace F) :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv NumberField.IsTotallyReal.isReal)
  omega

private lemma differentiableOn_prod_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℂ → ℂ} {t : Set ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) t) :
    DifferentiableOn ℂ (fun z ↦ ∏ i ∈ s, f i z) t := by
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | @insert a s has ih =>
    simp_rw [Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_prod_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℂ → ℂ} {x : ℂ} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun z ↦ ∏ i ∈ s, f i z) x := by
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | @insert a s has ih =>
    simp_rw [Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableOn_xiZeroCont {k : ℤ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    DifferentiableOn ℂ (fun s ↦ xiZeroCont k s y) {s : ℂ | -(1 / 4 : ℝ) < s.re} := by
  have hy2 : ((2 * y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  by_cases hk1 : k = 1
  · subst hk1
    have hfun : (fun s ↦ xiZeroCont 1 s y) = fun s ↦
        (-2 * (Real.pi : ℂ) * Complex.I) * ((2 * y : ℝ) : ℂ) ^ (-2 * s) *
          (Complex.Gamma (2 * s + 1) / (2 * Complex.Gamma (1 + s) ^ 2)) := by
      ext s
      simp only [xiZeroCont, ↓reduceIte]
      congr 1
      by_cases hs : s = 0
      · subst hs; simp [Complex.Gamma_one]
      · simp only [hs, ↓reduceIte]
        rw [Complex.Gamma_add_one (2 * s) (mul_ne_zero two_ne_zero hs),
          sq, add_comm (1 : ℂ) s, Complex.Gamma_add_one s hs,
          show 2 * (s * Complex.Gamma s * (s * Complex.Gamma s)) =
            (2 * s) * (s * Complex.Gamma s * Complex.Gamma s) by ring,
          mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hs)]
    rw [hfun]
    intro s hs
    have hsre : -(1 / 4 : ℝ) < s.re := hs
    have hpow : DifferentiableAt ℂ (fun s : ℂ ↦ ((2 * y : ℝ) : ℂ) ^ (-2 * s)) s :=
      (differentiableAt_id.const_mul (-2)).const_cpow (Or.inl hy2)
    have hnum : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma (2 * s + 1)) s :=
      (Complex.differentiableAt_Gamma _ fun m h ↦ by
        have hre := congr_arg Complex.re h; simp at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]).comp s ((differentiableAt_id.const_mul 2).add_const 1)
    have hden : DifferentiableAt ℂ (fun s : ℂ ↦ 2 * Complex.Gamma (1 + s) ^ 2) s :=
      (((Complex.differentiableAt_Gamma _ fun m h ↦ by
        have hre := congr_arg Complex.re h; simp at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]).comp s
        ((differentiableAt_const 1).add differentiableAt_id)).pow 2).const_mul 2
    have hden0 : 2 * Complex.Gamma (1 + s) ^ 2 ≠ 0 := by
      refine mul_ne_zero two_ne_zero (pow_ne_zero 2 (Complex.Gamma_ne_zero_of_re_pos ?_))
      simp; linarith
    exact ((hpow.const_mul _).mul (hnum.div hden hden0)).differentiableWithinAt
  · have hk2 : 2 ≤ k := by omega
    have hfun : (fun s ↦ xiZeroCont k s y) = fun s ↦
        (-Complex.I) ^ k * (2 * (Real.pi : ℂ)) * ((2 * y : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s) *
          Complex.Gamma ((k : ℂ) + 2 * s - 1) * (Complex.Gamma ((k : ℂ) + s))⁻¹ *
          (Complex.Gamma s)⁻¹ := by
      ext s; simp only [xiZeroCont, hk1, ↓reduceIte, div_eq_mul_inv, mul_inv]; ring
    rw [hfun]
    intro s hs
    have hsre : -(1 / 4 : ℝ) < s.re := hs
    have hpow : DifferentiableAt ℂ (fun s : ℂ ↦ ((2 * y : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s)) s :=
      ((differentiableAt_const _).sub (differentiableAt_id.const_mul 2)).const_cpow (Or.inl hy2)
    have hgam1 : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma ((k : ℂ) + 2 * s - 1)) s :=
      (Complex.differentiableAt_Gamma _ fun m h ↦ by
        have hre := congr_arg Complex.re h; simp at hre
        linarith [Nat.cast_nonneg (α := ℝ) m, show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk2]).comp s
        (((differentiableAt_const _).add (differentiableAt_id.const_mul 2)).sub_const 1)
    exact ((((hpow.const_mul _).mul hgam1).mul
      (Complex.differentiable_one_div_Gamma.differentiableAt.comp s
        ((differentiableAt_const _).add differentiableAt_id))).mul
      Complex.differentiable_one_div_Gamma.differentiableAt).differentiableWithinAt

private def xiZeroDivS (y : ℝ) (s : ℂ) : ℂ :=
  (-Complex.I) ^ (2 : ℤ) * (2 * (Real.pi : ℂ)) * ((2 * y : ℝ) : ℂ) ^ (1 - (2 : ℂ) - 2 * s) *
    Complex.Gamma ((2 : ℂ) + 2 * s - 1) * (Complex.Gamma ((2 : ℂ) + s))⁻¹ * (Complex.Gamma (s + 1))⁻¹

private lemma differentiableAt_xiZeroDivS {y : ℝ} (hy : 0 < y) : DifferentiableAt ℂ (xiZeroDivS y) 0 := by
  have hy2 : ((2 * y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hpow : DifferentiableAt ℂ (fun s : ℂ ↦ ((2 * y : ℝ) : ℂ) ^ (1 - (2 : ℂ) - 2 * s)) 0 :=
    ((differentiableAt_const _).sub (differentiableAt_id.const_mul 2)).const_cpow (Or.inl hy2)
  have hgam1 : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma ((2 : ℂ) + 2 * s - 1)) 0 :=
    (Complex.differentiableAt_Gamma _ fun m h ↦ by
      have hre := congr_arg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]).comp 0
      (((differentiableAt_const _).add (differentiableAt_id.const_mul 2)).sub_const 1)
  exact (((hpow.const_mul _).mul hgam1).mul
    (Complex.differentiable_one_div_Gamma.differentiableAt.comp 0
      ((differentiableAt_const _).add differentiableAt_id))).mul
    (Complex.differentiable_one_div_Gamma.differentiableAt.comp 0 (differentiableAt_id.add_const 1))

private lemma xiZeroCont_two_eq (y : ℝ) (s : ℂ) : xiZeroCont 2 s y = s * xiZeroDivS y s := by
  by_cases hs : s = 0
  · subst hs; simp [xiZeroCont, Complex.Gamma_zero]
  · simp only [xiZeroCont, show (2 : ℤ) ≠ 1 by decide, ↓reduceIte, xiZeroDivS, Int.cast_ofNat]
    rw [Complex.Gamma_add_one s hs]; field_simp [hs]

private lemma differentiable_heckeEisT0PreFactor (P : PolarizationData F) (k : ℤ)
    (cl : NarrowClassGroup F) (χ₂ : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) :
    Differentiable ℂ (heckeEisT0PreFactor P k cl χ₂) := by
  have ht_ne : (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Rat.cast_ne_zero]
    exact FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (P.t cl))
  unfold heckeEisT0PreFactor
  exact (((((differentiable_const (1 : ℂ)).sub differentiable_id).const_cpow (Or.inl ht_ne)).const_mul _).mul_const _).mul_const _

private lemma inducedProdChar_ne_one_of_finrank_one (hg1 : Module.finrank ℚ F = 1)
    {𝔫₁ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) (hprim : IsFinitePrimitive χ₂)
    (hnotex : ¬ (Module.finrank ℚ F = 1 ∧ (2 : ℤ) = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂ = Modulus.one F)) :
    inducedProdChar 𝔫₁ 1 χ₁ χ₂⁻¹ ≠ 1 := by
  classical
  intro hprod
  have hcard : Fintype.card {w : InfinitePlace F // w.IsReal} = 1 := by
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv NumberField.IsTotallyReal.isReal),
      card_infinitePlace_eq_finrank, hg1]
  obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card {w : InfinitePlace F // w.IsReal})
  let _ : Unique {w : InfinitePlace F // w.IsReal} := ⟨⟨w₀⟩, fun w ↦ Fintype.card_le_one_iff.mp hcard.le w w₀⟩
  have hsign2 : ∀ w : {w : InfinitePlace F // w.IsReal}, charSign χ₂ w = 0 := fun w ↦ by
    have hprod2 := charSign_prod_neg_one_eq_one rfl χ₂
    rw [Fintype.prod_unique] at hprod2
    have hlt := ZMod.val_lt (charSign χ₂ default)
    have hval0 : (charSign χ₂ default).val = 0 := by
      interval_cases hv : (charSign χ₂ default).val <;> [rfl; (simp at hprod2; norm_num at hprod2)]
    rw [Subsingleton.elim w default, ← ZMod.natCast_zmod_val (charSign χ₂ default), hval0, Nat.cast_zero]
  have hcond2 : RayClassCharacter.conductor χ₂ = Modulus.one F := by
    ext : 1
    · rw [Modulus.one_finitePart]; exact hprim.trans Ideal.one_eq_top
    · rw [Modulus.one_infinitePart, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [← HeckeCharacter.conductor_ofRayClassCharacter (χ₂ : RayClassCharacter (narrowRayModulus 1))
        (HeckeCharacter.isFiniteOrder_ofRayClassCharacter χ₂)] at hw
      exact (HeckeCharacter.realParity_infinityType_eq_zero_iff
        (HeckeCharacter.isFiniteOrder_ofRayClassCharacter χ₂) w).mp (hsign2 w) hw
  have hcomp : χ₁.comp (classMap (narrowRayModulus_dvd_mul 𝔫₁ 1)) =
      χ₂.comp (classMap (narrowRayModulus_dvd_mul_left 𝔫₁ 1)) := by
    refine MonoidHom.ext fun x ↦ ?_
    have hx := congrArg (fun f : NarrowRayClassGroup (𝔫₁ * 1) →* ℂˣ ↦ f x) hprod
    simp only [inducedProdChar, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.one_apply,
      MonoidHom.inv_apply] at hx
    exact mul_inv_eq_one.mp hx
  have h12 : RayClassCharacter.induced (narrowRayModulus_dvd_mul 𝔫₁ 1) χ₁ =
      RayClassCharacter.induced (narrowRayModulus_dvd_mul_left 𝔫₁ 1) χ₂ := by
    rw [← show χ₁.comp (classMap (narrowRayModulus_dvd_mul 𝔫₁ 1)) =
        RayClassCharacter.induced (narrowRayModulus_dvd_mul 𝔫₁ 1) χ₁ from MonoidHom.ext fun y ↦ by simp,
      ← show χ₂.comp (classMap (narrowRayModulus_dvd_mul_left 𝔫₁ 1)) =
        RayClassCharacter.induced (narrowRayModulus_dvd_mul_left 𝔫₁ 1) χ₂ from MonoidHom.ext fun y ↦ by simp,
      hcomp]
  have hcond1 : RayClassCharacter.conductor χ₁ = Modulus.one F := by
    rw [← RayClassCharacter.conductor_induced (narrowRayModulus_dvd_mul 𝔫₁ 1) χ₁, h12,
      RayClassCharacter.conductor_induced (narrowRayModulus_dvd_mul_left 𝔫₁ 1) χ₂, hcond2]
  exact hnotex ⟨hg1, rfl, hcond1, hcond2⟩

omit [NumberField.IsTotallyReal F] in
private lemma deltaC0_stdInftyCusp_eq_zero_of_ne_one (P : PolarizationData F)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (h𝔫₂ : 𝔫₂ ≠ 1) (cl : NarrowClassGroup F) :
    deltaC0 P 𝔫₂ (𝔫₁ * 𝔫₂) (stdInftyCuspRep cl) = 0 := by
  classical
  have hnot : (stdInftyCuspRep cl).toCusp P (𝔫₁ * 𝔫₂) ∉ C0Set 𝔫₂ (𝔫₁ * 𝔫₂) := by
    intro hmem
    have htop : 𝔫₂.1 ≠ ⊤ := fun h ↦ h𝔫₂ (Subtype.ext (h.trans Ideal.one_eq_top.symm))
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal 𝔫₂.1 htop
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) :=
      ⟨M, hM.isPrime, fun hb ↦ nonZeroDivisors.ne_zero 𝔫₂.2 (bot_unique (hb ▸ hle))⟩
    have hv2 : v.asIdeal ∣ 𝔫₂.1 := Ideal.dvd_iff_le.mpr hle
    have hvn : v.asIdeal ∣ (𝔫₁ * 𝔫₂).1 := dvd_mul_of_dvd_right hv2 _
    have hval := hmem v hv2 hvn
    obtain ⟨h0, h1⟩ := invCol_cuspRepToGL P (stdInftyCuspRep cl) v
    have hc0 : (stdInftyCuspRep cl).c = 0 := rfl
    have ha1 : (stdInftyCuspRep cl).a = 1 := rfl
    rw [h0, h1, ha1, hc0, map_one, mul_one, map_zero, map_zero] at hval
    exact absurd (le_antisymm hval zero_le)
      (Valued.v.pos_iff.mpr (IsDedekindDomain.FiniteAdeleRing.coe_units_apply_ne_zero (P.ϖ cl)⁻¹ v)).ne'
  simp [deltaC0, hnot]

/-- Analytic continuation and `s = 0` evaluation of `heckeEisRawST0` across all `k ≥ 1`. -/
theorem exists_heckeEisRawS_t0_continuation (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂)
    (hnotex : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂ = Modulus.one F))
    (cl : NarrowClassGroup F) :
    let 𝔫 := 𝔫₁ * 𝔫₂
    let 𝔞₀ := finiteConductor0 χ₁
    let 𝔞₁ := imprimitivePart χ₁
    let 𝒜 := stdInftyCuspRep cl
    ∃ T0 : HilbertHalfSpace F → ℂ → ℂ,
      (∀ z, DifferentiableOn ℂ (T0 z) ({s : ℂ | -(1 / 4 : ℝ) < s.re} \ {1 - (k : ℂ) / 2})) ∧
      (∀ z, ContinuousAt (T0 z) 0) ∧
      (∀ z s, 0 < s.re → 2 < 2 * s.re + (k : ℝ) → T0 z s = heckeEisRawST0 P k χ₁ χ₂ cl z s) ∧
      (∀ z, T0 z 0 =
        if k = 1 then
          (normFactor P 1 cl)⁻¹ *
            deltaCInfty P 𝔞₀ 𝔫 𝒜 * deltaC0 P 𝔫₂ 𝔫 𝒜 *
            eisPVal P 1 χ₂ χ₁ 𝒜 (JSetCompl P 𝔫 𝔞₁ 𝒜) ∅ *
            ∏ v ∈ JSet P 𝔫 𝔞₁ 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)
        else 0) := by
  classical
  by_cases h𝔫₂ : 𝔫₂ = 1
  · subst h𝔫₂
    intro 𝔫 𝔞₀ 𝔞₁ 𝒜
    let χ := inducedProdChar 𝔫₁ 1 χ₁ χ₂⁻¹
    obtain ⟨_, hcont⟩ := exists_eulerDepletedL_continuation (F := F)
    obtain ⟨hL_diff, W, hW_diff, hWL, hW1⟩ := hcont (𝔫₁ * 1) χ
    let S : Set ℂ := {s : ℂ | -(1 / 4 : ℝ) < s.re} \ {1 - (k : ℂ) / 2}
    let F0 : HilbertHalfSpace F → ℂ → ℂ := fun z s ↦
      heckeEisT0PreFactor P k cl χ₂ s * (∏ w : InfinitePlace F, xiZeroCont k s (z w).im) *
        eulerDepletedL χ ((k : ℂ) + 2 * (s - 1 / 2))
    have hF0_diff : ∀ z, DifferentiableOn ℂ (F0 z) S := fun z ↦ by
      have hpre := (differentiable_heckeEisT0PreFactor P k cl χ₂).differentiableOn (s := S)
      have hxi : DifferentiableOn ℂ (fun s ↦ ∏ w : InfinitePlace F, xiZeroCont k s (z w).im) S :=
        (differentiableOn_prod_finset Finset.univ fun w _ ↦
          differentiableOn_xiZeroCont hk (z w).im_pos).mono Set.sdiff_subset
      have hlin : DifferentiableOn ℂ (fun s : ℂ ↦ (k : ℂ) + 2 * (s - 1 / 2)) S :=
        ((differentiable_const (k : ℂ)).add
          ((differentiable_id.sub_const (1 / 2 : ℂ)).const_mul 2)).differentiableOn
      have hL : DifferentiableOn ℂ (fun s ↦ eulerDepletedL χ ((k : ℂ) + 2 * (s - 1 / 2))) S :=
        hL_diff.comp hlin fun s (hs : s ∈ S) heq ↦ hs.2 (by
          simp only [Set.mem_singleton_iff] at heq ⊢; linear_combination heq / 2)
      exact (hpre.mul hxi).mul hL
    have hS_open : IsOpen S := (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
    by_cases hk2 : k = 2
    · subst hk2
      let T0 : HilbertHalfSpace F → ℂ → ℂ := fun z s ↦ if s = 0 then 0 else F0 z s
      refine ⟨T0, ?_, ?_, ?_, fun _ ↦ by simp [T0]⟩
      · intro z
        exact (hF0_diff z).congr fun s hs ↦ by
          have hs0 : s ≠ 0 := fun h ↦ hs.2 (by simp [h])
          simp [T0, hs0]
      · intro z
        let g : ℕ := Fintype.card (InfinitePlace F)
        have hg_pos : 0 < g := by dsimp [g]; rw [card_infinitePlace_eq_finrank]; exact Module.finrank_pos
        let innerW : ℂ → ℂ := fun s ↦
          heckeEisT0PreFactor P 2 cl χ₂ s * ((∏ w : InfinitePlace F, xiZeroDivS (z w).im s) * s ^ (g - 1)) *
            (1 / 2 : ℂ) * W (1 + 2 * s)
        have hcontW : ContinuousAt innerW 0 :=
          ((((differentiable_heckeEisT0PreFactor P 2 cl χ₂).continuous.continuousAt).mul
            ((continuousAt_prod_finset Finset.univ fun w _ ↦
              (differentiableAt_xiZeroDivS (z w).im_pos).continuousAt).mul
              (continuous_pow (g - 1)).continuousAt)).mul continuousAt_const).mul
            (hW_diff.continuousAt.comp_of_eq (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
              (by norm_num))
        have heq : T0 z = innerW := by
          ext s
          by_cases hs0 : s = 0
          · subst hs0
            simp only [T0, ↓reduceIte, innerW, mul_zero, add_zero]
            by_cases hg1 : g = 1
            · have hne1 : χ ≠ 1 := inducedProdChar_ne_one_of_finrank_one
                (card_infinitePlace_eq_finrank.symm.trans hg1) χ₁ χ₂ hprim hnotex
              have hW1_0 : W 1 = 0 := by rw [hW1]; simp [hne1]
              rw [hW1_0, mul_zero]
            · simp [zero_pow (by omega : g - 1 ≠ 0)]
          · have hsp : 1 + 2 * s ≠ 1 := fun h ↦ hs0 (by linear_combination h / 2)
            have hW_eq : W (1 + 2 * s) = (2 * s) * eulerDepletedL χ ((2 : ℂ) + 2 * (s - 1 / 2)) := by
              rw [hWL _ hsp, show (1 + 2 * s - 1 : ℂ) = 2 * s by ring,
                show (2 : ℂ) + 2 * (s - 1 / 2) = 1 + 2 * s by ring]
            have hxi_prod : (∏ w : InfinitePlace F, xiZeroCont 2 s (z w).im) =
                ((∏ w : InfinitePlace F, xiZeroDivS (z w).im s) * s ^ (g - 1)) * s := by
              simp_rw [xiZeroCont_two_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
              rw [show s ^ g = s ^ (g - 1) * s by conv_lhs => rw [← Nat.sub_add_cancel hg_pos, pow_succ]]
              ring
            simp only [T0, hs0, ↓reduceIte, F0, innerW, hW_eq, hxi_prod]
            ring
        exact heq ▸ hcontW
      · intro z s hs hks
        have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
        simp only [T0, hs0, ↓reduceIte, F0]
        exact (heckeEisRawST0_n2_eq_one P hk χ₁ χ₂ hsgn cl z hks).symm
    · refine ⟨F0, hF0_diff, ?_, fun z s _ hks ↦ (heckeEisRawST0_n2_eq_one P hk χ₁ χ₂ hsgn cl z hks).symm, ?_⟩
      · intro z
        have h0mem : (0 : ℂ) ∈ S := ⟨by norm_num, fun h ↦
          hk2 (by exact_mod_cast (by linear_combination 2 * Set.mem_singleton_iff.mp h : (k : ℂ) = 2))⟩
        exact ((hF0_diff z).differentiableAt (hS_open.mem_nhds h0mem)).continuousAt
      · intro z
        by_cases hk1 : k = 1
        · subst hk1
          simp only [↓reduceIte, F0]
          simpa [zero_sub, mul_neg, mul_div_cancel₀, add_neg_cancel, 𝔫, 𝔞₀, 𝔞₁, 𝒜] using
            heckeEisT0_eq_one_at_zero P χ₁ χ₂ cl z
        · simp only [hk1, ↓reduceIte, F0]
          obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp
            (by rw [card_infinitePlace_eq_finrank]; exact Module.finrank_pos : 0 < Fintype.card (InfinitePlace F))
          have hxi0 : (∏ w : InfinitePlace F, xiZeroCont k 0 (z w).im) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ w₀) (by simp [xiZeroCont, hk1, Complex.Gamma_zero])
          rw [hxi0, mul_zero, zero_mul]
  · intro 𝔫 𝔞₀ 𝔞₁ 𝒜
    refine ⟨fun _ _ ↦ 0, fun _ ↦ differentiableOn_const _, fun _ ↦ continuousAt_const,
      fun z s _ _ ↦ (heckeEisRawST0_eq_zero_of_ne_one P k h𝔫₂ χ₁ χ₂ hprim cl z s).symm, fun _ ↦ ?_⟩
    split_ifs
    · rw [deltaC0_stdInftyCusp_eq_zero_of_ne_one P h𝔫₂ cl]; ring
    · rfl

end Lib.HilbertModularForms
