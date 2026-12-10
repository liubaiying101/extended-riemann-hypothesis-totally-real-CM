module

public import Lib.HilbertModularForms.Analytic.QExpansion
public import TauCeti.NumberTheory.ModularForms.Integral.Diamond
import Lib.HilbertModularForms.Geometry.Engine.RatModularCurveEngine
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.ModularForms.Integral.Discriminant
import TauCeti.NumberTheory.ModularForms.Integral.Eisenstein

/-!
# The `g = 1` (`F = ℚ`) Modular-Curve Transport & Integral Lattice Bridge

Completes the `g = 1` (`Module.finrank ℚ F = 1`) bridge from `Lib.HilbertModularForms` to
classical elliptic modular forms in Tau Ceti:
1. Canonical identification `F ≃+* ℚ` transports `PolarizationData`, `QExpansion`, `ModularForms`,
   `CuspForms`, and `diamond` to `F = ℚ`.
2. Direct equivalence between `ModularForms k (K1 𝔫)` (resp. `CuspForms k (K1 𝔫)`) for `F = ℚ`
   (with `P.t 1 = 1`) and `ModularForm (CongruenceSubgroup.Gamma1 N) k` (resp. `CuspForm`),
   matching `qExp P k f` with classical `ModularForm.qExpansion 1`.
3. Weight-reduction (`+ 12`) and trace descent from `Γ(N)` to `Γ₁(N)` for `integralAtCusps` and
   `diamondIntegral` (`TauCeti.NumberTheory.ModularForms.Integral`).
-/

@[expose] public section

noncomputable section

open CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm NumberField UpperHalfPlane
open Lib.HilbertModularForms
open scoped MatrixGroups nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

/-- Classical elliptic modular form on `Γ₁(N)` attached to a weight-`k` Hilbert modular form for
`F = ℚ` (with trivial polarization `P.t 1 = 1`) via its single `cl = 1` component. -/
def ratComponentToFun (P : PolarizationData ℚ) (f : AdelicFn ℚ) : ℍ → ℂ :=
  fun z ↦ component P 1 f (fun _ ↦ z)

private lemma rat_infinitePlace_eq (w : InfinitePlace ℚ) : w = Rat.infinitePlace := by
  have hcard : Fintype.card (InfinitePlace ℚ) = 1 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero,
      ← NumberField.IsTotallyReal.finrank, Module.finrank_self]
  exact ((Fintype.card_eq_one_iff.mp hcard).choose_spec w).trans
    ((Fintype.card_eq_one_iff.mp hcard).choose_spec Rat.infinitePlace).symm

theorem rat_component_slash_gamma1 (P : PolarizationData ℚ) (hP : P.t 1 = 1) {k : ℤ}
    {𝔫 : (Ideal (𝓞 ℚ))⁰} {f : AdelicFn ℚ} (hf : f ∈ ModularForms k (K1 𝔫))
    (g : SL(2, ℤ)) (hg : g ∈ CongruenceSubgroup.Gamma1 (Ideal.absNorm 𝔫.1)) (z : ℍ) :
    (ratComponentToFun P f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ g)) z =
      ratComponentToFun P f z := by
  let γ : GL (Fin 2) ℚ := Matrix.SpecialLinearGroup.mapGL ℚ g
  have hγ_real : toGLReal Rat.infinitePlace γ = Matrix.SpecialLinearGroup.mapGL ℝ g := by
    ext i j
    change realEmb Rat.infinitePlace (((g : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ)) i j) =
      ((g : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℝ)) i j
    simp [realEmb]
  have hγ : γ ∈ Gamma P 𝔫 1 :=
    (rat_mem_gamma_iff_mem_gamma1 P hP 𝔫 γ).mpr ⟨g, hg, hγ_real⟩
  have hslash := congrFun (component_slash_eq P hf hγ) (fun _ ↦ z)
  have hdet : detNormFactor k γ = 1 := by
    have hγdet : (γ.det : ℚ) = 1 := by simp [γ]
    simp [detNormFactor, hγdet]
  have hprod : ∏ w : InfinitePlace ℚ,
      (UpperHalfPlane.denom (toGLReal w γ) ((fun _ : InfinitePlace ℚ ↦ z) w)) ^ (-k) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z) ^ (-k) := by
    refine (Finset.prod_eq_single Rat.infinitePlace (fun w _ hw ↦
      absurd (rat_infinitePlace_eq w) hw) (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
    rw [hγ_real]
  have hsmul : γ • (fun _ : InfinitePlace ℚ ↦ z) =
      fun _ ↦ (Matrix.SpecialLinearGroup.mapGL ℝ g) • z := by
    ext1 w
    rw [smul_apply, rat_infinitePlace_eq w, hγ_real]
  have hsl : (ratComponentToFun P f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ g)) z =
      ratComponentToFun P f ((Matrix.SpecialLinearGroup.mapGL ℝ g) • z) *
        (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z) ^ (-k) := by
    change (ratComponentToFun P f ∣[k] g) z = _
    rw [SL_slash_apply]
    rfl
  rw [hsl]
  calc ratComponentToFun P f ((Matrix.SpecialLinearGroup.mapGL ℝ g) • z) *
        (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z) ^ (-k)
      = (detNormFactor k γ * ∏ w : InfinitePlace ℚ,
          (UpperHalfPlane.denom (toGLReal w γ) ((fun _ : InfinitePlace ℚ ↦ z) w)) ^ (-k)) *
          component P 1 f (γ • fun _ : InfinitePlace ℚ ↦ z) := by
        rw [hdet, hprod, hsmul, one_mul, mul_comm]; rfl
    _ = component P 1 f (fun _ ↦ z) := hslash
    _ = ratComponentToFun P f z := rfl

private lemma rat_normFactor_eq_one (P : PolarizationData ℚ) (hP : P.t 1 = 1) (k : ℤ) :
    normFactor P k 1 = 1 := by
  simp [normFactor, hP]

private lemma rat_fourierCoeff_eq_qExpansion_coeff (P : PolarizationData ℚ)
    {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰} {f : AdelicFn ℚ}
    (Fcl : ModularForm ((CongruenceSubgroup.Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k)
    (hFcl : ∀ z : ℍ, Fcl z = ratComponentToFun P f z) (n : ℕ) :
    fourierCoeff 1 (component P 1 f) (n : ℚ) = (qExpansion 1 Fcl).coeff n := by
  have hd : (n : ℚ) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
    rw [rat_dual_one_eq_one, FractionalIdeal.mem_one_iff]
    exact ⟨(n : 𝓞 ℚ), by simp⟩
  rw [fourierCoeff_of_mem_dual _ hd]
  let I : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ := 1
  let ι := Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ)
  have hcard_ι : Fintype.card ι = 1 := by
    rw [card_chooseBasis_eq_card_infinitePlace I,
      InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero,
      ← NumberField.IsTotallyReal.finrank, Module.finrank_self]
  obtain ⟨j₀, hj₀⟩ := Fintype.card_eq_one_iff.mp hcard_ι
  let : Unique ι := ⟨⟨j₀⟩, hj₀⟩
  let e₀ : ℚ := basisOfFractionalIdeal ℚ I default
  have he₀_mem : e₀ ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) :=
    (mem_span_basisOfFractionalIdeal (K := ℚ) (I := I)).mp (Submodule.subset_span ⟨default, rfl⟩)
  obtain ⟨a₀, ha₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 ℚ)⁰).mp he₀_mem
  let z₀ : ℤ := Rat.ringOfIntegersEquiv a₀
  have hz₀ : (z₀ : ℚ) = e₀ := by
    rw [← ha₀]
    exact Rat.ringOfIntegersEquiv_apply_coe a₀
  have hone_mem : (1 : ℚ) ∈ Submodule.span ℤ (Set.range (basisOfFractionalIdeal ℚ I)) :=
    (mem_span_basisOfFractionalIdeal (K := ℚ) (I := I)).mpr
      ((FractionalIdeal.mem_one_iff (𝓞 ℚ)⁰).mpr ⟨1, map_one _⟩)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hone_mem
  have hcz : c default * z₀ = 1 := Int.cast_injective (α := ℚ) (by
    have hc' : (c default : ℤ) • e₀ = 1 := by
      simpa [Finsupp.sum_unique, e₀] using hc
    simpa [zsmul_eq_mul, hz₀] using hc')
  have he₀_pm : e₀ = 1 ∨ e₀ = -1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hcz with ⟨_, hz1⟩ | ⟨_, hz1⟩
    · left; rw [← hz₀, hz1]; norm_num
    · right; rw [← hz₀, hz1]; norm_num
  have hper_Fcl : Function.Periodic ((Fcl : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex Fcl
      (TauCeti.one_mem_strictPeriods_Gamma1_map (Ideal.absNorm 𝔫.1))
  let G : ℝ → ℂ := fun u ↦
    (1 / Function.Periodic.qParam 1 (u + 1 * Complex.I) ^ n) *
      Fcl ⟨u + 1 * Complex.I, by simp⟩
  have hq_eq : (qExpansion 1 Fcl).coeff n = ∫ u in (0 : ℝ)..1, G u := by
    simpa [G] using ModularFormClass.qExpansion_coeff_eq_intervalIntegral Fcl zero_lt_one
      (TauCeti.one_mem_strictPeriods_Gamma1_map (Ideal.absNorm 𝔫.1)) n zero_lt_one
  have hG_per : ∀ u : ℝ, G (u + 1) = G u := fun u ↦ by
    have hqp : Function.Periodic.qParam 1 ((u + 1 : ℝ) + 1 * Complex.I) =
        Function.Periodic.qParam 1 (u + 1 * Complex.I) := by
      simp only [Function.Periodic.qParam, Complex.ofReal_add, Complex.ofReal_one, div_one]
      rw [show 2 * ↑Real.pi * Complex.I * ((u : ℂ) + 1 + 1 * Complex.I) =
          2 * ↑Real.pi * Complex.I * ((u : ℂ) + 1 * Complex.I) + 2 * ↑Real.pi * Complex.I by ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hF : Fcl ⟨((u + 1 : ℝ) : ℂ) + 1 * Complex.I, by simp⟩ =
        Fcl ⟨(u : ℂ) + 1 * Complex.I, by simp⟩ := by
      have h1 : Fcl (UpperHalfPlane.ofComplex ((u : ℂ) + 1 * Complex.I + 1)) =
          Fcl (UpperHalfPlane.ofComplex ((u : ℂ) + 1 * Complex.I)) := hper_Fcl (u + 1 * Complex.I)
      have hz1 : UpperHalfPlane.ofComplex ((u : ℂ) + 1 * Complex.I + 1) =
          ⟨((u + 1 : ℝ) : ℂ) + 1 * Complex.I, by simp⟩ := by
        ext
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp : 0 < ((u : ℂ) + 1 * Complex.I + 1).im)]
        simp; ring
      have hz0 : UpperHalfPlane.ofComplex ((u : ℂ) + 1 * Complex.I) =
          ⟨(u : ℂ) + 1 * Complex.I, by simp⟩ := by
        ext
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp : 0 < ((u : ℂ) + 1 * Complex.I).im)]
      rw [hz1, hz0] at h1
      exact h1
    dsimp [G]
    rw [hqp, hF]
  let g_int : ℝ → ℂ := fun u ↦
    component P 1 f (realLinComb I (fun _ ↦ u)) * (eF (n : ℚ) (realLinComb I (fun _ ↦ u)))⁻¹
  have hint_unit :
      (∫ t in unitCube I, component P 1 f (realLinComb I t) * (eF (n : ℚ) (realLinComb I t))⁻¹) =
        ∫ u in (0 : ℝ)..1, g_int u := by
    let μ₀ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
    have hpi : (MeasureTheory.volume.restrict (unitCube I)) = MeasureTheory.Measure.pi (fun _ ↦ μ₀) := by
      rw [unitCube, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
    have heq_fn : (fun t : ι → ℝ ↦ component P 1 f (realLinComb I t) *
        (eF (n : ℚ) (realLinComb I t))⁻¹) = fun t : ι → ℝ ↦ g_int (t default) := by
      ext t
      have ht : t = fun _ ↦ t default := funext fun j ↦ congrArg t (Unique.eq_default j)
      dsimp only [g_int]
      conv_lhs => rw [ht]
    rw [heq_fn, hpi]
    refine ((MeasureTheory.measurePreserving_piUnique (fun _ : ι ↦ μ₀)).integral_comp' g_int).trans ?_
    dsimp only [μ₀]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have heF_eq : ∀ s : ℝ,
      (eF (n : ℚ) (fun _ : InfinitePlace ℚ ↦ (s : ℝ) +ᵥ UpperHalfPlane.I))⁻¹ =
        1 / Function.Periodic.qParam 1 (s + 1 * Complex.I) ^ n := by
    intro s
    have hsum : ∑ w : InfinitePlace ℚ,
        (realEmb w (n : ℚ) : ℂ) * (((s : ℝ) +ᵥ UpperHalfPlane.I : UpperHalfPlane) : ℂ) =
        (n : ℂ) * ((s : ℂ) + 1 * Complex.I) := by
      refine (Finset.sum_eq_single Rat.infinitePlace (fun w _ hw ↦
        absurd (rat_infinitePlace_eq w) hw) (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
      simp [realEmb, UpperHalfPlane.coe_vadd]
    simp only [eF, hsum, Function.Periodic.qParam, Complex.ofReal_one, one_div,
      ← Complex.exp_natCast_mul, ← Complex.exp_neg]
    congr 1
    ring
  rw [hint_unit, hq_eq]
  rcases he₀_pm with he1 | hem1
  · have hgG : ∀ u : ℝ, g_int u = G u := fun u ↦ by
      have hrl : realLinComb I (fun _ ↦ u) = fun _ ↦ (u : ℝ) +ᵥ UpperHalfPlane.I := by
        funext w
        ext1
        simp only [realLinComb, UpperHalfPlane.coe_vadd, Fintype.sum_unique]
        change ((u * realEmb w e₀ : ℝ) : ℂ) + Complex.I = (u : ℂ) + Complex.I
        rw [he1, map_one, mul_one]
      dsimp only [g_int, G]
      rw [hrl, heF_eq u, mul_comm]
      congr 1
      have hz_eq : ((u : ℝ) +ᵥ UpperHalfPlane.I : UpperHalfPlane) =
          ⟨(u : ℂ) + 1 * Complex.I, by simp⟩ := by
        ext; simp [UpperHalfPlane.coe_vadd]
      rw [← hz_eq, hFcl]
      rfl
    exact intervalIntegral.integral_congr fun u _ ↦ hgG u
  · have hgG : ∀ u : ℝ, g_int u = G (1 - u) := fun u ↦ by
      have hrl : realLinComb I (fun _ ↦ u) = fun _ ↦ (-u : ℝ) +ᵥ UpperHalfPlane.I := by
        funext w
        ext1
        simp only [realLinComb, UpperHalfPlane.coe_vadd, Fintype.sum_unique]
        change ((u * realEmb w e₀ : ℝ) : ℂ) + Complex.I = ((-u : ℝ) : ℂ) + Complex.I
        rw [hem1, map_neg, map_one, mul_neg_one]
      have hg_neg : g_int u = G (-u) := by
        dsimp only [g_int, G]
        rw [hrl, heF_eq (-u), mul_comm]
        congr 1
        have hz_eq : ((-u : ℝ) +ᵥ UpperHalfPlane.I : UpperHalfPlane) =
            ⟨((-u : ℝ) : ℂ) + 1 * Complex.I, by simp⟩ := by
          ext; simp [UpperHalfPlane.coe_vadd]
        rw [← hz_eq, hFcl]
        rfl
      rw [hg_neg, ← hG_per (-u)]
      simp [sub_eq_add_neg, add_comm]
    calc ∫ u in (0 : ℝ)..1, g_int u
        = ∫ u in (0 : ℝ)..1, G (1 - u) := intervalIntegral.integral_congr fun u _ ↦ hgG u
      _ = ∫ u in (0 : ℝ)..1, G u := by
        simp [intervalIntegral.integral_comp_sub_left G (1 : ℝ)]

theorem rat_qExp_eq_classical_qExpansion (P : PolarizationData ℚ) (hP : P.t 1 = 1) {k : ℤ}
    {𝔫 : (Ideal (𝓞 ℚ))⁰} {f : AdelicFn ℚ} (hf : f ∈ ModularForms k (K1 𝔫))
    (Fcl : ModularForm ((CongruenceSubgroup.Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k)
    (hFcl : ∀ z : ℍ, Fcl z = ratComponentToFun P f z) :
    (qExp P k f).const 1 = (qExpansion 1 Fcl).coeff 0 ∧
    ∀ 𝔪 : (Ideal (𝓞 ℚ))⁰,
      (qExp P k f).coeff 𝔪 = (qExpansion 1 Fcl).coeff (Ideal.absNorm 𝔪.1) := by
  let _ := hf
  have hper : periodIdeal P 1 = 1 := rat_periodIdeal_eq_one P hP
  have hnf : normFactor P k 1 = 1 := rat_normFactor_eq_one P hP k
  refine ⟨?_, fun 𝔪 ↦ ?_⟩
  · change fourierCoeff (periodIdeal P 1) (component P 1 f) 0 * normFactor P k 1 = _
    rw [hper, hnf, mul_one]
    simpa using rat_fourierCoeff_eq_qExpansion_coeff P Fcl hFcl 0
  · have hcl : posGeneratorClass 𝔪 = 1 := @Subsingleton.elim _ subsingleton_narrowClassGroup_rat _ _
    have hgen : posGenerator P 𝔪 = (Ideal.absNorm 𝔪.1 : ℚ) :=
      rat_posGenerator_eq_absNorm P hP 𝔪
    change fourierCoeff (periodIdeal P (posGeneratorClass 𝔪))
        (component P (posGeneratorClass 𝔪) f) (posGenerator P 𝔪) *
        normFactor P k (posGeneratorClass 𝔪) = _
    rw [hcl, hper, hnf, hgen, mul_one]
    exact rat_fourierCoeff_eq_qExpansion_coeff P Fcl hFcl (Ideal.absNorm 𝔪.1)

theorem rat_span_integralAtCusps_gamma1_of_add_twelve (N : ℕ) [NeZero N] (k : ℤ)
    (R : Subring ℂ)
    (h : Submodule.span ℂ
      (TauCeti.ModularForm.integralAtCusps R
        ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)) (k + 12) :
        Set (ModularForm ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)) (k + 12))) = ⊤) :
    Submodule.span ℂ
      (TauCeti.ModularForm.integralAtCusps R
        ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)) k :
        Set (ModularForm ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)) k)) = ⊤ :=
  TauCeti.ModularForm.span_integralAtCusps_eq_top_of_add_twelve
    (Subgroup.map_mono (CongruenceSubgroup.Gamma_le_Gamma1 N))
    (fun _ ⟨g, _, hg⟩ ↦ hg ▸ ⟨g, rfl⟩)
    h

theorem rat_span_diamondIntegral_int_eq_rat (N : ℕ) [NeZero N] (k : ℤ) :
    Submodule.span ℂ (TauCeti.CuspForm.diamondIntegral (Int.castRingHom ℂ).range N k :
        Set (CuspForm ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)) k)) =
      Submodule.span ℂ (TauCeti.CuspForm.diamondIntegral (Rat.castHom ℂ).range N k :
        Set (CuspForm ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)) k)) :=
  TauCeti.CuspForm.span_diamondIntegral_int_eq_span_diamondIntegral_rat

theorem rat_integralAtCusps_gamma1_of_cusps_ge_three (N : ℕ) [NeZero N] {k : ℕ} (hk : 3 ≤ (k : ℤ))
    (R : Subring ℂ) (hR : ∀ ζ : ℂ, ζ ^ (N * N.totient) = 1 → ζ ∈ R)
    (hcusp : ModularForm.cuspFormSubmodule (CongruenceSubgroup.Gamma N) k ≤
      Submodule.span ℂ
        (TauCeti.ModularForm.integralAtCusps R (CongruenceSubgroup.Gamma N) k :
          Set (ModularForm (CongruenceSubgroup.Gamma N) k))) :
    Submodule.span ℂ
      (TauCeti.ModularForm.integralAtCusps R
        ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)) k :
        Set (ModularForm ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)) k)) = ⊤ :=
  TauCeti.ModularForm.span_integralAtCusps_Gamma1_eq_top_of_cuspFormSubmodule_le hk hR hcusp

end Lib.HilbertModularForms.Geometry.Engine
