module

public import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisDefs
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Lib.HilbertModularForms.Eisenstein.Analytic.DepletionHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisDiamond
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisModular
import Lib.HilbertModularForms.FiniteDim.FourierTail
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Existence of analytic Hilbert Eisenstein series `E_k(χ₁, χ₂)` for all `k ≥ 1`

Extracts the `q`-expansion `eisNonconst` from `heckeEisAdelic`, identifies
`heckeEisAdelic = eisensteinSeries` when `χ₂` is finitely primitive, and proves
`hasEisenstein_all` for arbitrary sign-compatible `(χ₁, χ₂)` via right character depletion.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private theorem norm_charOnIdeal_le_one {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (𝔞 : Ideal (𝓞 F)) :
    ‖charOnIdeal ψ 𝔞‖ ≤ 1 := by
  classical
  unfold charOnIdeal
  split_ifs with h
  · obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (ψ.isOfFinOrder (isOfFinOrder_of_finite _))
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp
      (by rw [← norm_pow, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, norm_one]) |>.le
  · simp

omit [NumberField.IsTotallyReal F] in
private theorem card_idealDivisors_le_absNorm (𝔪 : (Ideal (𝓞 F))⁰) :
    (idealDivisors 𝔪).card ≤ Ideal.absNorm 𝔪.1 := by
  classical
  induction hn : Ideal.absNorm 𝔪.1 using Nat.strong_induction_on generalizing 𝔪 with
  | ind n ih =>
    by_cases htop : 𝔪.1 = ⊤
    · have hm1 : 𝔪 = 1 := Subtype.ext (by simpa using htop)
      subst hm1; simp [← hn]
    · obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal 𝔪.1 htop
      let 𝔮 : (Ideal (𝓞 F))⁰ := ⟨M, mem_nonZeroDivisors_of_ne_zero (fun h0 ↦
        nonZeroDivisors.ne_zero 𝔪.2 (by rw [Ideal.zero_eq_bot, ← le_bot_iff]; exact hle.trans (le_of_eq h0)))⟩
      have h𝔮 : 𝔮.1.IsPrime := hM.isPrime
      let 𝔞 := idealDiv 𝔪 𝔮
      have hm_eq : 𝔪 = 𝔮 * 𝔞 := idealDiv_spec (Ideal.dvd_iff_le.mpr hle)
      have h𝔮_ge : 2 ≤ Ideal.absNorm 𝔮.1 := by
        have := Ideal.absNorm_eq_zero_iff.not.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2)
        have := Ideal.absNorm_eq_one_iff.not.mpr h𝔮.ne_top
        omega
      have h𝔞_pos : 0 < Ideal.absNorm 𝔞.1 := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
        (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔞.2))
      have hnorm_eq : Ideal.absNorm 𝔪.1 = Ideal.absNorm 𝔮.1 * Ideal.absNorm 𝔞.1 := by
        rw [hm_eq, Submonoid.coe_mul, map_mul]
      have hlt : Ideal.absNorm 𝔞.1 < n := by rw [← hn, hnorm_eq]; nlinarith
      have hsub : idealDivisors 𝔪 ⊆ idealDivisors 𝔞 ∪ (idealDivisors 𝔞).image (𝔮 * ·) := by
        intro 𝔯 h𝔯; rw [mem_idealDivisors_iff] at h𝔯
        by_cases hqr : 𝔮.1 ∣ 𝔯.1
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨idealDiv 𝔯 𝔮, ?_, (idealDiv_spec hqr).symm⟩)
          rw [mem_idealDivisors_iff, ← mul_dvd_mul_iff_left (nonZeroDivisors.ne_zero 𝔮.2)]
          simpa only [← Submonoid.coe_mul, ← idealDiv_spec hqr, ← hm_eq] using h𝔯
        · obtain ⟨s, hs⟩ := h𝔯
          obtain ⟨t, ht⟩ := Ideal.dvd_iff_le.mpr ((h𝔮.mul_le.mp (Ideal.dvd_iff_le.mp
            ⟨𝔞.1, by rw [← hs, ← Submonoid.coe_mul, ← hm_eq]⟩)).resolve_left fun h ↦ hqr (Ideal.dvd_iff_le.mpr h))
          refine Finset.mem_union_left _ (mem_idealDivisors_iff.mpr ⟨t, mul_left_cancel₀ (nonZeroDivisors.ne_zero 𝔮.2) ?_⟩)
          calc 𝔮.1 * 𝔞.1 = 𝔯.1 * (𝔮.1 * t) := by rw [← Submonoid.coe_mul, ← hm_eq, hs, ht]
            _ = 𝔮.1 * (𝔯.1 * t) := by ac_rfl
      calc (idealDivisors 𝔪).card
          ≤ (idealDivisors 𝔞 ∪ (idealDivisors 𝔞).image (𝔮 * ·)).card := Finset.card_le_card hsub
        _ ≤ (idealDivisors 𝔞).card + ((idealDivisors 𝔞).image (𝔮 * ·)).card := Finset.card_union_le _ _
        _ ≤ (idealDivisors 𝔞).card + (idealDivisors 𝔞).card := Nat.add_le_add_left Finset.card_image_le _
        _ ≤ Ideal.absNorm 𝔞.1 + Ideal.absNorm 𝔞.1 := Nat.add_le_add (ih _ hlt 𝔞 rfl) (ih _ hlt 𝔞 rfl)
        _ ≤ Ideal.absNorm 𝔮.1 * Ideal.absNorm 𝔞.1 := by nlinarith
        _ = n := hn ▸ hnorm_eq.symm

omit [NumberField.IsTotallyReal F] in
private theorem norm_eisNonconst_le {k : ℤ} (hk : 1 ≤ k) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (𝔪 : (Ideal (𝓞 F))⁰) :
    ‖eisNonconst k 𝔫₁ 𝔫₂ χ₁ χ₂ 𝔪‖ ≤ (Ideal.absNorm 𝔪.1 : ℝ) ^ k.toNat := by
  unfold eisNonconst eisSum
  refine (norm_sum_le _ _).trans ?_
  have hm_pos : 0 < Ideal.absNorm 𝔪.1 := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
    (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2))
  refine (Finset.sum_le_sum (g := fun _ ↦ (Ideal.absNorm 𝔪.1 : ℝ) ^ (k - 1).toNat)
    fun 𝔯 h𝔯 ↦ ?_).trans ?_
  · have hle : (Ideal.absNorm 𝔯.1 : ℝ) ≤ Ideal.absNorm 𝔪.1 := by
      exact_mod_cast Nat.le_of_dvd hm_pos (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd (mem_idealDivisors_iff.mp h𝔯)))
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    calc ‖charOnIdeal χ₁ (idealDiv 𝔪 𝔯).1‖ * ‖charOnIdeal χ₂ 𝔯.1‖ * (Ideal.absNorm 𝔯.1 : ℝ) ^ (k - 1).toNat
        ≤ (1 * 1) * (Ideal.absNorm 𝔪.1 : ℝ) ^ (k - 1).toNat :=
          mul_le_mul (mul_le_mul (norm_charOnIdeal_le_one χ₁ _) (norm_charOnIdeal_le_one χ₂ _)
            (norm_nonneg _) zero_le_one) (pow_le_pow_left₀ (Nat.cast_nonneg _) hle _) (by positivity) (by positivity)
      _ = (Ideal.absNorm 𝔪.1 : ℝ) ^ (k - 1).toNat := by ring
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((idealDivisors 𝔪).card : ℝ) ≤ Ideal.absNorm 𝔪.1 := by exact_mod_cast card_idealDivisors_le_absNorm 𝔪
    calc ((idealDivisors 𝔪).card : ℝ) * (Ideal.absNorm 𝔪.1 : ℝ) ^ (k - 1).toNat
        ≤ (Ideal.absNorm 𝔪.1 : ℝ) * (Ideal.absNorm 𝔪.1 : ℝ) ^ (k - 1).toNat :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (Ideal.absNorm 𝔪.1 : ℝ) ^ k.toNat := by rw [← pow_succ']; congr 1; omega

private theorem absNorm_idealOfPosElem_le (P : PolarizationData F) (cl : NarrowClassGroup F)
    {b : F} (hb : b ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F))
    (hbpos : NumberField.IsTotallyPositive b) :
    (Ideal.absNorm (idealOfPosElem P cl b).1 : ℝ) ≤
      ((FractionalIdeal.absNorm ((P.t cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) *
        (∑ w : InfinitePlace F, realEmb w b) ^ Fintype.card (InfinitePlace F) := by
  have hb0 : b ≠ 0 := fun h ↦ by
    have := NumberField.isTotallyPositive_iff.mp hbpos (Classical.arbitrary _) (IsTotallyReal.isReal _)
    simp [h] at this
  have hnorm_eq : (Ideal.absNorm (idealOfPosElem P cl b).1 : ℚ) =
      |(Algebra.norm ℚ b : ℚ)| * FractionalIdeal.absNorm ((P.t cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← FractionalIdeal.coeIdeal_absNorm (K := F), idealOfPosElem_spec P cl hb hb0, map_mul,
      FractionalIdeal.absNorm_span_singleton]
  have hnorm_real : (Ideal.absNorm (idealOfPosElem P cl b).1 : ℝ) =
      ((FractionalIdeal.absNorm ((P.t cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) *
        |(Algebra.norm ℚ b : ℝ)| := by
    have h' := congrArg (Rat.cast (K := ℝ)) hnorm_eq; push_cast at h'; linarith
  have hnn : ∀ w : InfinitePlace F, 0 ≤ realEmb w b := fun w ↦
    (NumberField.isTotallyPositive_iff.mp hbpos w (IsTotallyReal.isReal w)).le
  rw [hnorm_real]; refine mul_le_mul_of_nonneg_left ?_
    (by exact_mod_cast FractionalIdeal.absNorm_nonneg ((P.t cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F))
  rw [← prod_realEmb_eq_norm, abs_of_nonneg (Finset.prod_nonneg fun w _ ↦ hnn w)]
  exact (Finset.prod_le_prod₀ (fun w _ ↦ hnn w) fun w _ ↦
    Finset.single_le_sum (fun v _ ↦ hnn v) (Finset.mem_univ w)).trans_eq (by rw [Finset.prod_const, Finset.card_univ])

open Classical in
private theorem summable_heckeEisComp_terms (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (cl : NarrowClassGroup F) :
    Summable fun x : {x : F // x ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) ∧ NumberField.IsTotallyPositive x} ↦
      ‖eisNonconst k 𝔫₁ 𝔫₂ χ₁ χ₂ (idealOfPosElem P cl x.1)‖ *
        Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w x.1) := by
  let C_t : ℝ := ((FractionalIdeal.absNorm ((P.t cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)
  have hCt : 0 ≤ C_t := by dsimp only [C_t]; exact_mod_cast FractionalIdeal.absNorm_nonneg ((P.t cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F)
  let d : ℕ := Fintype.card (InfinitePlace F)
  obtain ⟨D, hD, hD_bd⟩ := exists_rpow_mul_exp_bound (p := ((d * k.toNat : ℕ) : ℝ)) (Nat.cast_nonneg _) Real.pi_pos
  let B := {x : F // x ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) ∧ NumberField.IsTotallyPositive x}
  let emb : B → {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)} :=
    fun x ↦ ⟨x.1, (dual_periodIdeal P cl).symm ▸ x.2.1⟩
  have hsum_exp : Summable fun x : B ↦ Real.exp (-Real.pi * ∑ w : InfinitePlace F, realEmb w x.1) :=
    ((summable_exp_neg_trace_dual (periodIdeal P cl) Real.pi_pos).comp_injective
      (show Function.Injective emb from fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))).congr
      fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd x.2.2 h
  refine (hsum_exp.mul_left (C_t ^ k.toNat * D)).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) fun x ↦ ?_
  set T := ∑ w : InfinitePlace F, realEmb w x.1
  have hT_pos : 0 < T := Finset.sum_pos (fun w _ ↦
    NumberField.isTotallyPositive_iff.mp x.2.2 w (IsTotallyReal.isReal w)) Finset.univ_nonempty
  have hcoeff : ‖eisNonconst k 𝔫₁ 𝔫₂ χ₁ χ₂ (idealOfPosElem P cl x.1)‖ ≤ C_t ^ k.toNat * T ^ (d * k.toNat) :=
    (norm_eisNonconst_le hk χ₁ χ₂ (idealOfPosElem P cl x.1)).trans
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) (absNorm_idealOfPosElem_le P cl x.2.1 x.2.2) _).trans_eq (by rw [mul_pow, ← pow_mul]))
  have hexp_split : T ^ (d * k.toNat) * Real.exp (-2 * Real.pi * T) ≤ D * Real.exp (-Real.pi * T) := by
    have hpow : T ^ (d * k.toNat) * Real.exp (-Real.pi * T) ≤ D := by
      have h1 := hD_bd T hT_pos; rwa [Real.rpow_natCast] at h1
    rw [show (-2 * Real.pi * T : ℝ) = -Real.pi * T + -Real.pi * T by ring, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
  calc ‖eisNonconst k 𝔫₁ 𝔫₂ χ₁ χ₂ (idealOfPosElem P cl x.1)‖ * Real.exp (-2 * Real.pi * T)
      ≤ (C_t ^ k.toNat * T ^ (d * k.toNat)) * Real.exp (-2 * Real.pi * T) := mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
    _ = C_t ^ k.toNat * (T ^ (d * k.toNat) * Real.exp (-2 * Real.pi * T)) := by ring
    _ ≤ C_t ^ k.toNat * D * Real.exp (-Real.pi * T) := (mul_le_mul_of_nonneg_left hexp_split (pow_nonneg hCt k.toNat)).trans_eq (by ring)

open Classical in
private theorem integral_unitCube_eF_eq (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {d : F} (hd : d ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)) :
    (∫ t in unitCube I, eF d (realLinComb I t)) = if d = 0 then 1 else 0 := by
  split_ifs with hd0
  · subst hd0
    simp_rw [show ∀ t, eF (0 : F) (realLinComb I t) = 1 from fun _ ↦ by simp [eF],
      MeasureTheory.setIntegral_const, Complex.real_smul, mul_one, MeasureTheory.Measure.real_def,
      volume_unitCube, ENNReal.toReal_one, Complex.ofReal_one]
  · let m := dualEquiv I ⟨d, hd⟩
    have hm0 : m ≠ 0 := fun h ↦ hd0 <| congrArg Subtype.val <|
      (dualEquiv I).injective (a₁ := ⟨d, hd⟩) (a₂ := ⟨0, Submodule.zero_mem _⟩) <|
        h.trans (funext fun j ↦ Int.cast_injective (α := ℚ) (by simp [dualEquiv_apply])).symm
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hm0
    have hfac (t) : eF d (realLinComb I t) =
        (Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w d) : ℂ) *
          ∏ j, fourier (m j) (t j : UnitAddCircle) := by
      simpa [realLinCombAt_one, m] using eF_realLinCombAt_eq I (fun _ ↦ 1) (fun _ ↦ zero_lt_one) t ⟨d, hd⟩
    simp_rw [hfac, MeasureTheory.integral_const_mul]
    let p := fun j : Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) ↦ j = j₀
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ UnitAddCircle) p
    let : Unique {j // p j} := ⟨⟨⟨j₀, rfl⟩⟩, fun ⟨_, hj⟩ ↦ Subtype.ext hj⟩
    have hprod_eq (x : _ → UnitAddCircle) : (∏ j, fourier (m j) (x j)) =
        fourier (m j₀) ((e x).1 ⟨j₀, rfl⟩) * ∏ j : {j // ¬ p j}, fourier (m j.1) ((e x).2 j) := by
      rw [← Fintype.prod_subtype_mul_prod_subtype p fun j ↦ fourier (m j) (x j)]
      congr 1; convert Finset.prod_eq_single (⟨j₀, rfl⟩ : {j // p j})
        (fun y _ hy ↦ absurd (Subtype.ext y.2) hy) (fun h ↦ absurd (Finset.mem_univ _) h); rfl
    have h1d : ∫ u : UnitAddCircle, fourier (m j₀) u ∂AddCircle.haarAddCircle = 0 := by
      have hj₀' : m j₀ ≠ 0 := hj₀
      simpa [_root_.fourierCoeff, Pi.single_apply, hj₀'] using
        congr_fun (fourierCoeff_fourier (T := 1) 0) (-m j₀)
    have hpi1 : (∫ a : {j // p j} → UnitAddCircle, fourier (m j₀) (a ⟨j₀, rfl⟩)
        ∂MeasureTheory.Measure.pi fun _ ↦ AddCircle.haarAddCircle) = 0 :=
      ((MeasureTheory.measurePreserving_piUnique (fun _ : {j // p j} ↦ AddCircle.haarAddCircle)).integral_comp'
        (fun u ↦ (fourier (m j₀) u : ℂ))).trans h1d
    rw [show unitCube I = Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 from rfl,
      integral_piIcc_eq_torus (g := fun x ↦ ∏ j, fourier (m j) (x j)) (by fun_prop)]
    simp_rw [hprod_eq]
    rw [← (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
        (fun _ ↦ (AddCircle.haarAddCircle : MeasureTheory.Measure UnitAddCircle)) p).symm.integral_comp']
    dsimp only [e]; simp_rw [MeasurableEquiv.apply_symm_apply]
    rw [MeasureTheory.integral_prod_mul (fun a : {j // p j} → UnitAddCircle ↦ (fourier (m j₀) (a ⟨j₀, rfl⟩) : ℂ))
      (fun b : {j // ¬ p j} → UnitAddCircle ↦ ∏ j, (fourier (m j.1) (b j) : ℂ))]
    exact mul_eq_zero_of_right _ (mul_eq_zero_of_left (by convert hpi1) _)

theorem qExp_coeff_heckeEisAdelic (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂)
    (hnotex : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂ = Modulus.one F)) :
    (qExp P k (heckeEisAdelic P k χ₁ χ₂)).coeff = eisNonconst k 𝔫₁ 𝔫₂ χ₁ χ₂ := by
  classical
  have : Countable F := Countable.of_equiv _ (Module.finBasis ℚ F).equivFun.toEquiv.symm
  ext 𝔪
  let cl := posGeneratorClass 𝔪; let b := posGenerator P 𝔪; let I := periodIdeal P cl
  have hb_spec := posGenerator_spec P 𝔪
  have hb_t : b ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) :=
    FractionalIdeal.spanSingleton_le_iff_mem.mp <| by
      rw [hb_spec.2]
      simpa using mul_le_mul_of_nonneg_right
        (show (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 from fun _ hx ↦ FractionalIdeal.coeIdeal_le_one hx) zero_le
  have hb_dual : b ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) := by rwa [dual_periodIdeal]
  have hb0 : b ≠ 0 := fun h ↦ by
    have := NumberField.isTotallyPositive_iff.mp hb_spec.1 (Classical.arbitrary _) (IsTotallyReal.isReal _)
    rw [show posGenerator P 𝔪 = 0 from h, map_zero] at this; exact lt_irrefl 0 this
  have hcomp : component P cl (heckeEisAdelic P k χ₁ χ₂) = heckeEisComp P k χ₁ χ₂ cl :=
    component_ofComponents P (fun c γ hγ ↦ heckeEisComp_gamma_invariant P hk χ₁ χ₂ hsgn hprim hnotex c hγ) cl
  change fourierCoeff I (component P cl (heckeEisAdelic P k χ₁ χ₂)) b * normFactor P k cl = _
  rw [hcomp, fourierCoeff_of_mem_dual _ hb_dual]
  let B := {x : F // x ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) ∧ NumberField.IsTotallyPositive x}
  let a : B → ℂ := fun x ↦ eisNonconst k 𝔫₁ 𝔫₂ χ₁ χ₂ (idealOfPosElem P cl x.1)
  have heF_sub (x y : F) (z) : eF x z * (eF y z)⁻¹ = eF (x - y) z := by
    simp only [eF, ← Complex.exp_neg, ← Complex.exp_add, map_sub, Complex.ofReal_sub, sub_mul,
      Finset.sum_sub_distrib, mul_sub]; congr 1
  have heF_neg (y : F) (z) : (eF y z)⁻¹ = eF (-y) z := by
    simp only [eF, ← Complex.exp_neg, map_neg, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]
  have hnorm_eF (x : F) (t) : ‖eF x (realLinComb I t)‖ = Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w x) := by
    rw [← realLinCombAt_one I t, norm_eF_realLinCombAt]; simp
  have hsum_norm := summable_heckeEisComp_terms P hk χ₁ χ₂ cl
  have hint_eq : ∀ t, heckeEisComp P k χ₁ χ₂ cl (realLinComb I t) * (eF b (realLinComb I t))⁻¹ =
      (normFactor P k cl)⁻¹ * (heckeEisAtInftyConst P k χ₁ χ₂ cl * eF (-b) (realLinComb I t) +
        ∑' x : B, a x * eF (x.1 - b) (realLinComb I t)) := fun t ↦ by
    simp only [heckeEisComp, mul_assoc, add_mul, ← heF_sub, ← heF_neg]
    congr 2; rw [← tsum_mul_right]; exact tsum_congr fun x ↦ by rw [mul_assoc, heF_sub]
  simp_rw [hint_eq, MeasureTheory.integral_const_mul]
  have hint_int (f : (Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) → ℂ)
      (hf : Continuous f) : MeasureTheory.IntegrableOn f (unitCube I) :=
    hf.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hnorm_sub (x : B) (t) : ‖a x * eF (x.1 - b) (realLinComb I t)‖ =
      Real.exp (2 * Real.pi * ∑ w : InfinitePlace F, realEmb w b) *
        (‖a x‖ * Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w x.1)) := by
    rw [norm_mul, hnorm_eF, mul_left_comm, ← Real.exp_add]; congr 2; simp only [map_sub, Finset.sum_sub_distrib]; ring
  have hsum_int_norm : Summable fun x : B ↦ ∫ t in unitCube I, ‖a x * eF (x.1 - b) (realLinComb I t)‖ := by
    simp_rw [hnorm_sub, MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real_def,
      volume_unitCube, ENNReal.toReal_one, one_mul]; exact hsum_norm.mul_left _
  rw [MeasureTheory.integral_add
      (hint_int (fun t ↦ heckeEisAtInftyConst P k χ₁ χ₂ cl * eF (-b) (realLinComb I t))
        (continuous_const.mul (continuous_comp_realLinComb (isHolomorphic_eF (-b)))))
      (hint_int (fun t ↦ ∑' x : B, a x * eF (x.1 - b) (realLinComb I t))
        (continuous_tsum (fun x ↦ continuous_const.mul (continuous_comp_realLinComb (isHolomorphic_eF _)))
          (hsum_norm.mul_left _) fun x t ↦ (hnorm_sub x t).le)),
    MeasureTheory.integral_const_mul, integral_unitCube_eF_eq I (Submodule.neg_mem _ hb_dual),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (neg_ne_zero.mpr hb0)), mul_zero, zero_add,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun x ↦ hint_int (fun t ↦ a x * eF (x.1 - b) (realLinComb I t))
        (continuous_const.mul (continuous_comp_realLinComb (isHolomorphic_eF _)))) hsum_int_norm]
  have hterm_int (x : B) : (∫ t in unitCube I, a x * eF (x.1 - b) (realLinComb I t)) =
      if x = ⟨b, hb_t, hb_spec.1⟩ then a x else 0 := by
    rw [MeasureTheory.integral_const_mul,
      integral_unitCube_eF_eq I (Submodule.sub_mem _ ((dual_periodIdeal P cl).symm ▸ x.2.1) hb_dual), sub_eq_zero]
    split_ifs with h1 h2 h2
    exacts [mul_one _, absurd (Subtype.ext h1) h2, absurd (congrArg Subtype.val h2) h1, mul_zero _]
  simp_rw [hterm_int, tsum_ite_eq]
  have hid : idealOfPosElem P cl b = 𝔪 := Subtype.ext <| FractionalIdeal.coeIdeal_injective (R := 𝓞 F) (K := F) <| by
    change ((idealOfPosElem P cl b).1 : FractionalIdeal (𝓞 F)⁰ F) = (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F)
    rw [idealOfPosElem_spec P cl hb_t hb0, hb_spec.2, mul_assoc, ← Units.val_inv_eq_inv_val,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hnf_ne : normFactor P k cl ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (P.t cl))))) _).ne'
  change (normFactor P k cl)⁻¹ * a ⟨b, hb_t, hb_spec.1⟩ * normFactor P k cl = _
  simp only [a, hid]; rw [mul_comm (normFactor P k cl)⁻¹, mul_assoc, inv_mul_cancel₀ hnf_ne, mul_one]

theorem heckeEisAdelic_eq_eisensteinSeries (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂)
    (hnotex : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂ = Modulus.one F)) :
    heckeEisAdelic P k χ₁ χ₂ = eisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂ :=
  eisensteinSeries_unique P (by omega) 𝔫₁ 𝔫₂ χ₁ χ₂
    (heckeEisAdelic_mem_ModularFormsChar P hk χ₁ χ₂ hsgn hprim hnotex)
    (qExp_coeff_heckeEisAdelic P hk χ₁ χ₂ hsgn hprim hnotex)

/-- Existence of `E_k(χ₁, χ₂)` for all `k ≥ 1` and arbitrary sign-compatible `(χ₁, χ₂)`,
matching `EisensteinConstTermProp.hasEisenstein`. -/
theorem hasEisenstein_all (P : PolarizationData F) (k : ℤ) (hk : 1 ≤ k)
    (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰) (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hnotex : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂ = Modulus.one F)) :
    HasEisensteinSeries P k 𝔫₁ 𝔫₂ χ₁ χ₂ := by
  classical
  let 𝔟₀ := finiteConductor0 χ₂; let χ₂' := rayCharPrimFin χ₂
  have hprim₀ : IsFinitePrimitive χ₂' := by rw [IsFinitePrimitive, conductor_rayCharPrimFin]; rfl
  have hsgn₀ : HasCompatibleSign k χ₁ χ₂' := fun w ↦ by rw [charSign_rayCharPrimFin]; exact hsgn w
  have hnotex₀ : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧ RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂' = Modulus.one F) := by rwa [conductor_rayCharPrimFin]
  let E₀ := heckeEisAdelic P k χ₁ χ₂'
  have hE₀_char := heckeEisAdelic_mem_ModularFormsChar P hk χ₁ χ₂' hsgn₀ hprim₀ hnotex₀
  have hE₀_mod : E₀ ∈ ModularForms k (K1 (𝔫₁ * 𝔟₀)) := ModularFormsChar_le k _ _ hE₀_char
  have hE₀_q := qExp_coeff_heckeEisAdelic P hk χ₁ χ₂' hsgn₀ hprim₀ hnotex₀
  let S := (narrowRayModulus 𝔫₂).support \ (narrowRayModulus 𝔟₀).support
  let c := fun T ↦ (-1 : ℂ) ^ T.card * charOnIdeal χ₂' (prodIdeal T).1 *
    (Ideal.absNorm (prodIdeal T).1 : ℂ) ^ (k - 1).toNat
  refine ⟨∑ T ∈ S.powerset, c T • levelRaise k (prodIdeal T) E₀, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun T hT ↦ Submodule.smul_mem _ _ ?_
    have h𝔟₀_dvd : 𝔟₀.1 ∣ 𝔫₂.1 := (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₂)).1
    have hT_dvd : (prodIdeal T).1 ∣ (imprimitivePart χ₂).1 := prodIdeal_dvd_iff.mpr fun v hv ↦ by
      have hvS := Finset.mem_powerset.mp hT hv
      rw [Finset.mem_sdiff, Modulus.mem_support_iff, Modulus.mem_support_iff] at hvS
      have hmul : v.asIdeal ∣ 𝔟₀.1 * (imprimitivePart χ₂).1 := by
        dsimp only [imprimitivePart]
        simpa [Submonoid.coe_mul] using hvS.1.trans (dvd_of_eq (congrArg Subtype.val (idealDiv_spec h𝔟₀_dvd)))
      exact Ideal.dvd_iff_le.mpr ((v.isPrime.mul_le.mp (Ideal.dvd_iff_le.mp hmul)).resolve_left
        fun h ↦ hvS.2 (Ideal.dvd_iff_le.mpr h))
    have hdvd : (𝔫₁ * 𝔟₀ * prodIdeal T).1 ∣ (𝔫₁ * 𝔫₂).1 := by
      dsimp only [imprimitivePart] at hT_dvd
      rw [mul_assoc 𝔫₁ 𝔟₀ (prodIdeal T), Submonoid.coe_mul, Submonoid.coe_mul]
      refine mul_dvd_mul_left 𝔫₁.1 ?_
      rw [idealDiv_spec h𝔟₀_dvd]; simp_rw [Submonoid.coe_mul]
      exact mul_dvd_mul_left 𝔟₀.1 hT_dvd
    have hmono := ModularFormsChar_mono_level hdvd _ (levelRaise_mem_char (𝔮 := prodIdeal T) hE₀_char)
    convert hmono using 2
    have hcc : ∀ {𝔪₁ 𝔪₂ 𝔪₃ : Modulus F} (h₁ : 𝔪₁ ∣ 𝔪₂) (h₂ : 𝔪₂ ∣ 𝔪₃) (y),
        classMap h₁ (classMap h₂ y) = classMap (Modulus.dvd_iff.mpr
          ⟨dvd_trans (Modulus.dvd_iff.mp h₁).1 (Modulus.dvd_iff.mp h₂).1,
            (Modulus.dvd_iff.mp h₁).2.trans (Modulus.dvd_iff.mp h₂).2⟩) y :=
      fun h₁ h₂ y ↦ congrArg (· y) (classMap_comp_classMap h₁ h₂)
    refine MonoidHom.ext fun x ↦ ?_
    simp only [MonoidHom.comp_apply, inducedProdChar, MonoidHom.mul_apply, hcc]
    congr 1; conv_lhs => rw [← rayCharPrimFin_comp_classMap χ₂]
    simp only [MonoidHom.comp_apply, hcc]; rfl
  · ext 𝔪
    rw [qExp_coeff_linearComb S.powerset c (fun T ↦ prodIdeal T) hE₀_mod 𝔪, hE₀_q]
    have hchar₂ (𝔞 : Ideal (𝓞 F)) : charOnIdeal χ₂ 𝔞 = charDeplete S (charOnIdeal χ₂') 𝔞 := by
      conv_lhs => rw [← rayCharPrimFin_comp_classMap χ₂]
      rw [charOnIdeal_comp_classMap (narrowRayModulus_dvd_finiteConductor0 χ₂)]
      unfold charDeplete; split_ifs with h1 h2 h2
      · rfl
      · exfalso; exact h2 fun v hv ↦ h1 v (Finset.sdiff_subset hv)
      · push Not at h1; obtain ⟨v, hv, hva⟩ := h1
        have hv0 : v ∈ (narrowRayModulus 𝔟₀).support := by
          by_contra hnv; exact h2 v (Finset.mem_sdiff.mpr ⟨hv, hnv⟩) hva
        exact (charOnIdeal_eq_zero_of_dvd χ₂' ((Modulus.mem_support_iff (narrowRayModulus 𝔟₀) v).mp hv0) hva).symm
      · rfl
    let g₂ : Ideal (𝓞 F) → ℂ := fun 𝔞 ↦ charOnIdeal χ₂' 𝔞 * (Ideal.absNorm 𝔞 : ℂ) ^ (k - 1).toNat
    have hg₂_mul : ∀ a b, g₂ (a * b) = g₂ a * g₂ b := fun a b ↦ by
      simp only [g₂, charOnIdeal_mul, map_mul, Nat.cast_mul, mul_pow]; ring
    have heis_eq : eisNonconst k 𝔫₁ 𝔫₂ χ₁ χ₂ 𝔪 = eisSum 1 (charDeplete S g₂) (charOnIdeal χ₁) 𝔪 := by
      unfold eisNonconst; rw [eisSum_swap]
      refine Finset.sum_congr rfl fun 𝔯 _ ↦ ?_
      simp only [hchar₂, g₂, charDeplete]; split_ifs <;> ring
    rw [heis_eq, ← sum_powerset_eisSum_left 1 S g₂ (charOnIdeal χ₁) hg₂_mul 𝔪]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    split_ifs with hdiv
    · rw [← eisSum_swap k (charOnIdeal χ₁) (charOnIdeal χ₂') (idealDiv 𝔪 (prodIdeal T))]
      change c T * eisNonconst k 𝔫₁ 𝔟₀ χ₁ χ₂' (idealDiv 𝔪 (prodIdeal T)) = _
      simp only [c, g₂, eisNonconst]; ring
    · rfl

end Lib.HilbertModularForms
