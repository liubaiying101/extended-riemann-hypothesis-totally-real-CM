module

public import Lib.HilbertModularForms.Eisenstein.Analytic.CuspSlashLattice
public import Lib.HilbertModularForms.Eisenstein.Analytic.CuspT0GaussMul
public import Lib.HilbertModularForms.Eisenstein.Analytic.OrbitZetaEulerHelper
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspCInftyChar
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspT0GaussProduct
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Lib.HilbertModularForms.Eisenstein.Analytic.DepletionHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.FracQuotCharHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.FracQuotCharSums
import Lib.HilbertModularForms.Eisenstein.Analytic.OrbitZetaConvergence
import Lib.HilbertModularForms.Eisenstein.Analytic.OrbitZetaLValue
import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharAlgebra
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Algebraic rewrite of `cuspSlashedT0` at `k = 1` into `eulerDepletedL` (`DK21` L948–980)

Defines `cuspT0Char` and `cuspT0PreFactor` and proves `cuspSlashedT0_eq_one_rewrite`, rewriting
`cuspSlashedT0 P 1 χ₁ χ₂ 𝒜' z s` for `0 < s.re, 2 < 2 * s.re + 1` as
`cuspT0PreFactor P χ₁ χ₂ 𝒜' z s * eulerDepletedL (cuspT0Char P χ₁ χ₂ 𝒜') (2 * s)`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Auxiliary product character `χ₁^* χ₂⁻¹` of modulus `(𝔞₀ * prodIdeal J_c) * 𝔫₂` appearing in
`cuspSlashedT0` at `k = 1` (`DK21` L976). -/
def cuspT0Char (P : PolarizationData F) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (𝒜' : CuspRep F) :
    NarrowRayClassGroup
      ((finiteConductor0 χ₁ * prodIdeal (JSetCompl P (𝔫₁ * 𝔫₂) (imprimitivePart χ₁) 𝒜')) * 𝔫₂) →*
      ℂˣ :=
  inducedProdChar
    (finiteConductor0 χ₁ * prodIdeal (JSetCompl P (𝔫₁ * 𝔫₂) (imprimitivePart χ₁) 𝒜')) 𝔫₂
    (inducedAuxChar χ₁ (prodIdeal (JSetCompl P (𝔫₁ * 𝔫₂) (imprimitivePart χ₁) 𝒜'))) χ₂⁻¹

/-- Holomorphic `s`-prefactor multiplying `eulerDepletedL (cuspT0Char ...) (2 * s)` in
`cuspSlashedT0` at `k = 1`. -/
def cuspT0PreFactor (P : PolarizationData F) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (𝒜' : CuspRep F) (z : HilbertHalfSpace F) (s : ℂ) : ℂ :=
  let 𝔫 := 𝔫₁ * 𝔫₂
  let 𝔞₀ := finiteConductor0 χ₁
  let 𝔞₁ := imprimitivePart χ₁
  let J_c := JSetCompl P 𝔫 𝔞₁ 𝒜'
  let M := cuspB P 𝒜' * (FractionalIdeal.mk0 F 𝔫₂)⁻¹
  let β : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1
  let δ : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1
  deltaCInfty P 𝔞₀ 𝔫 𝒜' * deltaC0 P 𝔫₂ 𝔫 𝒜' *
    (∏ v ∈ JSet P 𝔫 𝔞₁ 𝒜', ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) *
    ((Complex.Gamma (1 : ℂ)) ^ Module.finrank ℚ F /
      (-2 * (Real.pi : ℂ) * Complex.I) ^ (Module.finrank ℚ F : ℤ)) *
    normFactor P 1 𝒜'.cl *
    ((((FractionalIdeal.absNorm (P.t 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (1 - s)) *
    (((FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) *
    (Ideal.absNorm 𝔫₂.1 : ℂ)⁻¹ *
    ((((FractionalIdeal.absNorm (M : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (-2 * s)) *
    rayCharGaussSum χ₂ *
    evalSignedChar (inducedAuxChar χ₁ (prodIdeal J_c)) δ M *
    evalSignedChar χ₂⁻¹ β ((periodIdeal P 𝒜'.cl)⁻¹ * cuspB P 𝒜') *
    (∏ w : InfinitePlace F, xiZeroCont 1 s (z w).im)

omit [NumberField.IsTotallyReal F] in
private lemma cuspG_eq_one_of_deltaC0_ne_zero (P : PolarizationData F)
    (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰) (𝒜' : CuspRep F) (hne : deltaC0 P 𝔫₂ (𝔫₁ * 𝔫₂) 𝒜' ≠ 0) :
    cuspG P 𝔫₂ 𝒜' = 1 := by
  classical
  have hC0 : 𝒜'.toCusp P (𝔫₁ * 𝔫₂) ∈ C0Set 𝔫₂ (𝔫₁ * 𝔫₂) := by
    by_contra h; exact hne (by simp [deltaC0, h])
  apply Subtype.ext; change 𝔫₂.1 ⊔ cuspC P 𝒜' = 1; rw [Ideal.one_eq_top]; by_contra hnt
  obtain ⟨m, hm, hm_le⟩ := Ideal.exists_le_maximal _ hnt
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) :=
    ⟨m, hm.isPrime, fun hb ↦ nonZeroDivisors.ne_zero 𝔫₂.2 (bot_unique (hb ▸ le_sup_left.trans hm_le))⟩
  have hv2 : v.asIdeal ∣ 𝔫₂.1 := Ideal.dvd_iff_le.mpr (le_sup_left.trans hm_le)
  have hle := hC0 v hv2 (dvd_mul_of_dvd_right hv2 _)
  by_cases hc0 : 𝒜'.c = 0
  · have h10 : invCol (cuspRepToGL P 𝒜') 1 v = 0 := by rw [(invCol_cuspRepToGL P 𝒜' v).2, hc0, map_zero]
    have h00 : invCol (cuspRepToGL P 𝒜') 0 v = 0 := by
      rw [h10, map_zero] at hle; exact Valued.v.zero_iff.mp (le_antisymm hle zero_le)
    exact (invCol_ne_zero_pair (cuspRepToGL P 𝒜') v).elim (· h00) (· h10)
  · exact absurd ((cuspC_dvd_iff_val_lt P 𝒜' hc0 v).mp (Ideal.dvd_iff_le.mpr (le_sup_right.trans hm_le))) (not_lt_of_ge hle)

omit [NumberField.IsTotallyReal F] in
private lemma mul_mk0_le_self (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (𝔞 : (Ideal (𝓞 F))⁰) :
    ((I * FractionalIdeal.mk0 F 𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤
      (I : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [Units.val_mul, FractionalIdeal.coe_mk0]
  exact mul_le_of_le_one_right (FractionalIdeal.zero_le _) FractionalIdeal.coeIdeal_le_one

private lemma orbitZetaSum_add_mem (k : ℤ) (U : Subgroup (𝓞 F)ˣ) (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {x y : F} (hy : y ∈ (L : FractionalIdeal (𝓞 F)⁰ F)) (s : ℂ) :
    orbitZetaSum k U L (x + y) s = orbitZetaSum k U L x s := by
  let _ : MulAction U F := diagUnitActionF U; classical
  refine tsum_congr fun q ↦ ?_
  have hiff : Quotient.out q - (x + y) ∈ (L : FractionalIdeal (𝓞 F)⁰ F) ↔
      Quotient.out q - x ∈ (L : FractionalIdeal (𝓞 F)⁰ F) :=
    ⟨fun h ↦ by rw [show Quotient.out q - x = (Quotient.out q - (x + y)) + y by ring]; exact ((L : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem h hy,
     fun h ↦ by rw [show Quotient.out q - (x + y) = (Quotient.out q - x) - y by ring]; exact ((L : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem h hy⟩
  simp only [hiff]

private lemma orbitZetaSum_coset_collapse (k : ℤ) {U : Subgroup (𝓞 F)ˣ}
    (hU : U.FiniteIndex) (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    (K : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (𝔟 : (Ideal (𝓞 F))⁰) (x₀ : F)
    {s : ℂ} (hs : 1 < 2 * s.re + (k : ℝ)) :
    (∑ᶠ r : fracQuot K (K * FractionalIdeal.mk0 F 𝔟),
      orbitZetaSum k U (K * FractionalIdeal.mk0 F 𝔟) (x₀ + fracQuotRep r) s) =
      orbitZetaSum k U K x₀ s := by
  let _ : MulAction U F := diagUnitActionF U; classical
  let L := K * FractionalIdeal.mk0 F 𝔟
  have hLK : (L : FractionalIdeal (𝓞 F)⁰ F) ≤ (K : FractionalIdeal (𝓞 F)⁰ F) := mul_mk0_le_self K 𝔟
  have _ := finite_fracQuot hLK; let _ := Fintype.ofFinite (fracQuot K L)
  let Q := Quotient (MulAction.orbitRel U F)
  let f : fracQuot K L → Q → ℂ := fun r q ↦
    if Quotient.out q ≠ 0 ∧ Quotient.out q - (x₀ + fracQuotRep r) ∈ (L : FractionalIdeal (𝓞 F)⁰ F) then
      ∏ w : InfinitePlace F, (realEmb w (Quotient.out q) : ℂ) ^ (-k) *
        ((|realEmb w (Quotient.out q)| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)
    else 0
  have hf_sum : ∀ r : fracQuot K L, Summable (f r) := fun r ↦
    ((summable_norm_orbitZetaSum hU hUk L (x₀ + fracQuotRep r) hs).congr fun q ↦ by
      dsimp only [f]; split_ifs <;> simp).of_norm
  have hswap : ∀ (S : Finset (fracQuot K L)), (∑ r ∈ S, ∑' q : Q, f r q) = ∑' q : Q, ∑ r ∈ S, f r q := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert r S hr ih =>
      rw [Finset.sum_insert hr, ih, ← (hf_sum r).tsum_add (summable_sum fun i _ ↦ hf_sum i)]
      exact tsum_congr fun q ↦ (Finset.sum_insert (f := fun i ↦ f i q) hr).symm
  rw [finsum_eq_sum_of_fintype]; change (∑ r : fracQuot K L, ∑' q : Q, f r q) = _; rw [hswap]
  refine tsum_congr fun q ↦ ?_
  by_cases hq : Quotient.out q ≠ 0 ∧ Quotient.out q - x₀ ∈ (K : FractionalIdeal (𝓞 F)⁰ F)
  · rw [ite_eq_left hq]
    let r₀ : fracQuot K L := Submodule.Quotient.mk ⟨Quotient.out q - x₀, hq.2⟩
    rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ ?_) (fun h ↦ absurd (Finset.mem_univ r₀) h)]
    · have hmem : Quotient.out q - (x₀ + fracQuotRep r₀) ∈ (L : FractionalIdeal (𝓞 F)⁰ F) := by
        have heq : Submodule.Quotient.mk (Quotient.out r₀) = (r₀ : fracQuot K L) := Quotient.out_eq r₀
        rw [Submodule.Quotient.eq, Submodule.mem_comap] at heq
        rw [show Quotient.out q - (x₀ + fracQuotRep r₀) = -(fracQuotRep r₀ - (Quotient.out q - x₀)) by ring]
        exact ((L : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).neg_mem heq
      dsimp only [f]; exact ite_eq_left ⟨hq.1, hmem⟩
    · have hnot : ¬ (Quotient.out q ≠ 0 ∧ Quotient.out q - (x₀ + fracQuotRep r) ∈ (L : FractionalIdeal (𝓞 F)⁰ F)) :=
        fun h ↦ hr <| by
          rw [← Quotient.out_eq r]
          change Submodule.Quotient.mk (Quotient.out r) = Submodule.Quotient.mk ⟨Quotient.out q - x₀, hq.2⟩
          rw [Submodule.Quotient.eq, Submodule.mem_comap]
          change fracQuotRep r - (Quotient.out q - x₀) ∈ (L : FractionalIdeal (𝓞 F)⁰ F)
          rw [show fracQuotRep r - (Quotient.out q - x₀) = -(Quotient.out q - (x₀ + fracQuotRep r)) by ring]
          exact ((L : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).neg_mem h.2
      dsimp only [f]; exact ite_eq_right hnot
  · rw [ite_eq_right hq]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hnot : ¬ (Quotient.out q ≠ 0 ∧ Quotient.out q - (x₀ + fracQuotRep r) ∈ (L : FractionalIdeal (𝓞 F)⁰ F)) :=
      fun ⟨h1, h2⟩ ↦ hq ⟨h1, by
        rw [show Quotient.out q - x₀ = (Quotient.out q - (x₀ + fracQuotRep r)) + fracQuotRep r by ring]
        exact ((K : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem (hLK h2) (Quotient.out r).2⟩
    dsimp only [f]; exact ite_eq_right hnot

/-- Rewrite of `cuspSlashedT0 P 1 χ₁ χ₂ 𝒜' z s` in terms of `cuspT0PreFactor` and `eulerDepletedL`
in the convergence region `0 < s.re, 2 < 2 * s.re + 1`. -/
theorem cuspSlashedT0_eq_one_rewrite (P : PolarizationData F)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign 1 χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂) (hcop : IsCoprime 𝔫₁.1 𝔫₂.1)
    (𝒜' : CuspRep F) (hdet : 𝒜'.mat.det = 1)
    (hβ : ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1) ∈
      (periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ :
        FractionalIdeal (𝓞 F)⁰ F))
    (hδ : ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1) ∈
      (FractionalIdeal.mk0 F 𝔫₂ * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ :
        FractionalIdeal (𝓞 F)⁰ F))
    (z : HilbertHalfSpace F) {s : ℂ} (hs : 0 < s.re) (hks : 2 < 2 * s.re + (1 : ℝ)) :
    cuspSlashedT0 P 1 χ₁ χ₂ 𝒜' z s =
      cuspT0PreFactor P χ₁ χ₂ 𝒜' z s *
        eulerDepletedL (cuspT0Char P χ₁ χ₂ 𝒜') (2 * s) := by
  classical
  let _ := hs
  let 𝔫 := 𝔫₁ * 𝔫₂; let 𝔞₀ := finiteConductor0 χ₁; let 𝔞₁ := imprimitivePart χ₁
  let J_c := JSetCompl P 𝔫 𝔞₁ 𝒜'; let M := cuspB P 𝒜' * (FractionalIdeal.mk0 F 𝔫₂)⁻¹
  let U := eisUnits 𝔫 1; let β : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1
  let δ : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1
  let M₁' (c : ClassGroup (𝓞 F)) := wideClassRep c * cuspB P 𝒜' * FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜') * (FractionalIdeal.mk0 F 𝔫₂)⁻¹
  let L₁' (c : ClassGroup (𝓞 F)) := wideClassRep c * cuspB P 𝒜' * FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜') * FractionalIdeal.mk0 F 𝔫₁
  let M₂' (c : ClassGroup (𝓞 F)) := wideClassRep c * periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹
  let L₂' (c : ClassGroup (𝓞 F)) := M₂' c * FractionalIdeal.mk0 F 𝔫
  have hv0_step : ∀ (c : ClassGroup (𝓞 F)) (q₁ : fracQuot (M₁' c) (L₁' c)),
      (∑ᶠ q₂ : fracQuot (M₂' c) (L₂' c),
        evalSignedChar χ₁ (fracQuotRep q₁ * δ - fracQuotRep q₂ * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 0) (wideClassRep c)⁻¹ *
          evalSignedChar χ₂⁻¹ (fracQuotRep q₁ * β - fracQuotRep q₂ * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 0)
            (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜'.cl)⁻¹ * (wideClassRep c)⁻¹) *
          ((idealCovolume (L₂' c) : ℂ)⁻¹ * (∏ w : InfinitePlace F, xiZeroCont 1 s (z w).im) *
            orbitZetaSum 1 U (L₁' c) (fracQuotRep q₁) (s - 1 / 2))) =
      (deltaCInfty P 𝔞₀ 𝔫 𝒜' * deltaC0 P 𝔫₂ 𝔫 𝒜' * (Ideal.absNorm 𝔫₁.1 : ℂ) * (Ideal.absNorm 𝔫₂.1 : ℂ) *
        (∏ v ∈ JSet P 𝔫 𝔞₁ 𝒜', ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) *
        evalSignedChar (inducedAuxChar χ₁ (prodIdeal J_c)) (fracQuotRep q₁ * δ) (wideClassRep c)⁻¹ *
        evalSignedChar χ₂⁻¹ (fracQuotRep q₁ * β) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜'.cl)⁻¹ * (wideClassRep c)⁻¹)) *
      ((idealCovolume (L₂' c) : ℂ)⁻¹ * (∏ w : InfinitePlace F, xiZeroCont 1 s (z w).im) *
        orbitZetaSum 1 U (L₁' c) (fracQuotRep q₁) (s - 1 / 2)) := fun c q₁ ↦ by
    have _ := finite_fracQuot (mul_mk0_le_self (M₂' c) 𝔫); let _ := Fintype.ofFinite (fracQuot (M₂' c) (L₂' c))
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype]; congr 1
    exact cuspT0_v0_sum_eval P χ₁ χ₂ hprim hcop 𝒜' hdet hβ hδ (wideClassRep c) (Quotient.out q₁).2
  by_cases hzero : deltaCInfty P 𝔞₀ 𝔫 𝒜' = 0 ∨ deltaC0 P 𝔫₂ 𝔫 𝒜' = 0
  · have hLHS0 : cuspSlashedT0 P 1 χ₁ χ₂ 𝒜' z s = 0 := by
      unfold cuspSlashedT0; dsimp only
      rw [finsum_eq_zero_of_forall_eq_zero fun c ↦ mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun q₁ ↦ by
        rw [hv0_step c q₁]; rcases hzero with h | h <;> simp [h]), mul_zero]
    have hRHS0 : cuspT0PreFactor P χ₁ χ₂ 𝒜' z s * eulerDepletedL (cuspT0Char P χ₁ χ₂ 𝒜') (2 * s) = 0 := by
      unfold cuspT0PreFactor; dsimp only; rcases hzero with h | h <;> (dsimp only [𝔞₀, 𝔫] at h; rw [h]; simp)
    exact hLHS0.trans hRHS0.symm
  · push Not at hzero
    have h𝔤 : cuspG P 𝔫₂ 𝒜' = 1 := cuspG_eq_one_of_deltaC0_ne_zero P 𝔫₁ 𝔫₂ 𝒜' hzero.2
    have hβ' : β ∈ ((periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by simpa [β, h𝔤] using hβ
    have hδ' : δ ∈ ((M⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show M⁻¹ = FractionalIdeal.mk0 F 𝔫₂ * (cuspB P 𝒜')⁻¹ by dsimp [M]; rw [mul_inv, inv_inv, mul_comm]]; simpa [δ, h𝔤] using hδ
    let 𝔪₁ := 𝔞₀ * prodIdeal J_c; let 𝔪_star := 𝔪₁ * 𝔫₂
    have ha_eq : 𝔞₀ * 𝔞₁ = 𝔫₁ := (idealDiv_spec (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₁)).1).symm
    have hJc_dvd : (prodIdeal J_c).1 ∣ 𝔞₁.1 :=
      prodIdeal_dvd_iff.mpr fun v hv ↦ (Modulus.mem_support_iff _ v).mp (Finset.mem_filter.mp hv).1
    have hm_dvd : 𝔪_star.1 ∣ 𝔫.1 := by
      change (𝔪₁ * 𝔫₂).1 ∣ (𝔫₁ * 𝔫₂).1; rw [Submonoid.coe_mul, Submonoid.coe_mul]
      refine mul_dvd_mul_right ?_ _; change (𝔞₀ * prodIdeal J_c).1 ∣ 𝔫₁.1
      rw [← congrArg Subtype.val ha_eq, Submonoid.coe_mul, Submonoid.coe_mul]; exact mul_dvd_mul_left _ hJc_dvd
    let 𝔟_star := idealDiv 𝔫 𝔪_star
    have hm_spec : 𝔪_star * 𝔟_star = 𝔫 := (idealDiv_spec hm_dvd).symm
    have hUle : U ≤ eisUnits 𝔪_star 1 := fun u ⟨hu1, hu2⟩ ↦ ⟨Ideal.dvd_iff_le.mp hm_dvd hu1, hu2⟩
    have hU_fin : U.FiniteIndex := eisUnits_finiteIndex 𝔫 1
    have hchar_sgn : ∀ w : {w : InfinitePlace F // w.IsReal}, charSign (cuspT0Char P χ₁ χ₂ 𝒜') w = ((1 : ℤ) : ZMod 2) := fun w ↦ by
      rw [cuspT0Char, charSign_inducedProdChar, inducedAuxChar, charSign_comp_classMap, charSign_rayCharPrimFin]; exact hsgn w
    have hs' : 1 < 2 * (s - 1 / 2).re + ((1 : ℤ) : ℝ) := by simp only [sub_re, div_ofNat_re, one_re, Int.cast_one]; linarith [hks]
    let C₀ : ℂ := evalSignedChar (inducedAuxChar χ₁ (prodIdeal J_c)) δ M * evalSignedChar χ₂⁻¹ β ((periodIdeal P 𝒜'.cl)⁻¹ * cuspB P 𝒜')
    have hM₁_eq : ∀ c : ClassGroup (𝓞 F), M₁' c = M * wideClassRep c := fun c ↦ by
      dsimp only [M₁', M]; rw [h𝔤, show FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰) = 1 from Units.ext (by simp), mul_one]; ac_rfl
    have hL₁_eq : ∀ c : ClassGroup (𝓞 F), L₁' c = (M * wideClassRep c) * FractionalIdeal.mk0 F 𝔫 := fun c ↦ by
      dsimp only [L₁', M]; rw [h𝔤, show FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰) = 1 from Units.ext (by simp),
        show FractionalIdeal.mk0 F 𝔫 = FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂ from Units.ext (by simp [𝔫]), mul_one,
        ← mul_one (wideClassRep c * cuspB P 𝒜' * FractionalIdeal.mk0 F 𝔫₁), ← inv_mul_cancel (FractionalIdeal.mk0 F 𝔫₂)]; ac_rfl
    have hc_sum_aux : ∀ c : ClassGroup (𝓞 F),
        (∑ᶠ q₁ : fracQuot (M₁' c) (L₁' c),
          evalSignedChar (inducedAuxChar χ₁ (prodIdeal J_c)) (fracQuotRep q₁ * δ) (wideClassRep c)⁻¹ *
            evalSignedChar χ₂⁻¹ (fracQuotRep q₁ * β) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜'.cl)⁻¹ * (wideClassRep c)⁻¹) *
            orbitZetaSum 1 U (L₁' c) (fracQuotRep q₁) (s - 1 / 2)) =
        C₀ * ∑ᶠ r₁ : fracQuot (M * wideClassRep c) ((M * wideClassRep c) * FractionalIdeal.mk0 F 𝔪_star),
          evalSignedChar (cuspT0Char P χ₁ χ₂ 𝒜') (fracQuotRep r₁) (M * wideClassRep c)⁻¹ *
            orbitZetaSum 1 U ((M * wideClassRep c) * FractionalIdeal.mk0 F 𝔪_star) (fracQuotRep r₁) (s - 1 / 2) := fun c ↦ by
      set 𝔯 := wideClassRep c
      have aux : ∀ {A B : (FractionalIdeal (𝓞 F)⁰ F)ˣ}, A = M * 𝔯 → B = (M * 𝔯) * FractionalIdeal.mk0 F (𝔪_star * 𝔟_star) →
          (∑ᶠ q₁ : fracQuot A B, evalSignedChar (inducedAuxChar χ₁ (prodIdeal J_c)) (fracQuotRep q₁ * δ) 𝔯⁻¹ *
            evalSignedChar χ₂⁻¹ (fracQuotRep q₁ * β) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜'.cl)⁻¹ * 𝔯⁻¹) *
            orbitZetaSum 1 U B (fracQuotRep q₁) (s - 1 / 2)) =
          C₀ * ∑ᶠ r₁ : fracQuot (M * 𝔯) ((M * 𝔯) * FractionalIdeal.mk0 F 𝔪_star),
            evalSignedChar (cuspT0Char P χ₁ χ₂ 𝒜') (fracQuotRep r₁) (M * 𝔯)⁻¹ *
              orbitZetaSum 1 U ((M * 𝔯) * FractionalIdeal.mk0 F 𝔪_star) (fracQuotRep r₁) (s - 1 / 2) := by
        intro A B hA hB; subst hA hB; let 𝔯' := M * 𝔯
        have hterm : ∀ x ∈ (𝔯' : FractionalIdeal (𝓞 F)⁰ F),
            evalSignedChar (inducedAuxChar χ₁ (prodIdeal J_c)) (x * δ) 𝔯⁻¹ *
              evalSignedChar χ₂⁻¹ (x * β) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜'.cl)⁻¹ * 𝔯⁻¹) =
            C₀ * evalSignedChar (cuspT0Char P χ₁ χ₂ 𝒜') x 𝔯'⁻¹ := fun x hx ↦ by
          have h1 : evalSignedChar (inducedAuxChar χ₁ (prodIdeal J_c)) (x * δ) 𝔯⁻¹ =
              evalSignedChar (inducedAuxChar χ₁ (prodIdeal J_c)) x 𝔯'⁻¹ * evalSignedChar (inducedAuxChar χ₁ (prodIdeal J_c)) δ M := by
            rw [← show (𝔯' * M⁻¹)⁻¹ = 𝔯⁻¹ from congrArg (·⁻¹) (by dsimp [𝔯']; rw [mul_comm M 𝔯, mul_assoc, mul_inv_cancel, mul_one]),
              evalSignedChar_mul _ hx hδ', inv_inv]
          have h2 : evalSignedChar χ₂⁻¹ (x * β) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜'.cl)⁻¹ * 𝔯⁻¹) =
              evalSignedChar χ₂⁻¹ x 𝔯'⁻¹ * evalSignedChar χ₂⁻¹ β ((periodIdeal P 𝒜'.cl)⁻¹ * cuspB P 𝒜') := by
            have hI : (𝔯' * (periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹))⁻¹ = FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜'.cl)⁻¹ * 𝔯⁻¹ := by
              rw [show 𝔯' * (periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹) = 𝔯 * periodIdeal P 𝒜'.cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ by
                dsimp [𝔯', M]; rw [show cuspB P 𝒜' * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯 * (periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹) =
                  (cuspB P 𝒜' * (cuspB P 𝒜')⁻¹) * (𝔯 * periodIdeal P 𝒜'.cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹) by ac_rfl, mul_inv_cancel, one_mul],
                mul_inv, mul_inv, inv_inv]; ac_rfl
            have hJinv : (periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹)⁻¹ = (periodIdeal P 𝒜'.cl)⁻¹ * cuspB P 𝒜' := by rw [mul_inv, inv_inv, mul_comm]
            rw [← hI, evalSignedChar_mul _ hx hβ', hJinv]
          rw [h1, h2, show evalSignedChar (inducedAuxChar χ₁ (prodIdeal J_c)) x 𝔯'⁻¹ * _ * (evalSignedChar χ₂⁻¹ x 𝔯'⁻¹ * _) =
            C₀ * (evalSignedChar (inducedAuxChar χ₁ (prodIdeal J_c)) x 𝔯'⁻¹ * evalSignedChar χ₂⁻¹ x 𝔯'⁻¹) by dsimp [C₀]; ring,
            evalSignedChar_inducedProdChar]; rfl
        have _ := finite_fracQuot (mul_mk0_le_self 𝔯' (𝔪_star * 𝔟_star))
        let _ := Fintype.ofFinite (fracQuot 𝔯' (𝔯' * FractionalIdeal.mk0 F (𝔪_star * 𝔟_star)))
        have h_eq : (∑ᶠ q₁ : fracQuot 𝔯' (𝔯' * FractionalIdeal.mk0 F (𝔪_star * 𝔟_star)),
              evalSignedChar (inducedAuxChar χ₁ (prodIdeal J_c)) (fracQuotRep q₁ * δ) 𝔯⁻¹ *
                evalSignedChar χ₂⁻¹ (fracQuotRep q₁ * β) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜'.cl)⁻¹ * 𝔯⁻¹) *
                orbitZetaSum 1 U (𝔯' * FractionalIdeal.mk0 F (𝔪_star * 𝔟_star)) (fracQuotRep q₁) (s - 1 / 2)) =
            C₀ * ∑ᶠ q₁ : fracQuot 𝔯' (𝔯' * FractionalIdeal.mk0 F (𝔪_star * 𝔟_star)),
              evalSignedChar (cuspT0Char P χ₁ χ₂ 𝒜') (fracQuotRep q₁) 𝔯'⁻¹ *
                orbitZetaSum 1 U (𝔯' * FractionalIdeal.mk0 F (𝔪_star * 𝔟_star)) (fracQuotRep q₁) (s - 1 / 2) := by
          simp_rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q₁ _ ↦ by rw [hterm (fracQuotRep q₁) (Quotient.out q₁).2]; ring
        rw [h_eq]; congr 1
        have hinv_sum : ∀ x y : F, x ∈ (𝔯' : FractionalIdeal (𝓞 F)⁰ F) →
            y ∈ (𝔯' * FractionalIdeal.mk0 F (𝔪_star * 𝔟_star) : FractionalIdeal (𝓞 F)⁰ F) →
            evalSignedChar (cuspT0Char P χ₁ χ₂ 𝒜') (x + y) 𝔯'⁻¹ * orbitZetaSum 1 U (𝔯' * FractionalIdeal.mk0 F (𝔪_star * 𝔟_star)) (x + y) (s - 1 / 2) =
              evalSignedChar (cuspT0Char P χ₁ χ₂ 𝒜') x 𝔯'⁻¹ * orbitZetaSum 1 U (𝔯' * FractionalIdeal.mk0 F (𝔪_star * 𝔟_star)) x (s - 1 / 2) := fun x y hx hy ↦ by
          have hy_m : y ∈ (𝔯' * FractionalIdeal.mk0 F 𝔪_star : FractionalIdeal (𝓞 F)⁰ F) := by
            rw [← Units.val_mul] at hy
            exact mul_mk0_le_self (𝔯' * FractionalIdeal.mk0 F 𝔪_star) 𝔟_star (by
              rwa [show 𝔯' * FractionalIdeal.mk0 F 𝔪_star * FractionalIdeal.mk0 F 𝔟_star =
                𝔯' * FractionalIdeal.mk0 F (𝔪_star * 𝔟_star) from by
                rw [show FractionalIdeal.mk0 F (𝔪_star * 𝔟_star) = FractionalIdeal.mk0 F 𝔪_star * FractionalIdeal.mk0 F 𝔟_star from Units.ext (by simp), mul_assoc]])
          rw [evalSignedChar_add_mem _ hx hy_m, orbitZetaSum_add_mem 1 U _ hy (s - 1 / 2)]
        rw [finsum_fracQuot_mul_eq_double 𝔯' 𝔪_star 𝔟_star (fun x ↦ evalSignedChar (cuspT0Char P χ₁ χ₂ 𝒜') x 𝔯'⁻¹ *
          orbitZetaSum 1 U (𝔯' * FractionalIdeal.mk0 F (𝔪_star * 𝔟_star)) x (s - 1 / 2)) hinv_sum]
        refine finsum_congr fun r₁ ↦ ?_
        have hsplit : 𝔯' * FractionalIdeal.mk0 F (𝔪_star * 𝔟_star) = (𝔯' * FractionalIdeal.mk0 F 𝔪_star) * FractionalIdeal.mk0 F 𝔟_star := by
          rw [show FractionalIdeal.mk0 F (𝔪_star * 𝔟_star) = FractionalIdeal.mk0 F 𝔪_star * FractionalIdeal.mk0 F 𝔟_star from Units.ext (by simp)]; dsimp only [𝔯']; ac_rfl
        have aux_col : ∀ {Z : (FractionalIdeal (𝓞 F)⁰ F)ˣ}, Z = (𝔯' * FractionalIdeal.mk0 F 𝔪_star) * FractionalIdeal.mk0 F 𝔟_star →
            (∑ᶠ r₂ : fracQuot (𝔯' * FractionalIdeal.mk0 F 𝔪_star) Z,
              evalSignedChar (cuspT0Char P χ₁ χ₂ 𝒜') (fracQuotRep r₁ + fracQuotRep r₂) 𝔯'⁻¹ * orbitZetaSum 1 U Z (fracQuotRep r₁ + fracQuotRep r₂) (s - 1 / 2)) =
            evalSignedChar (cuspT0Char P χ₁ χ₂ 𝒜') (fracQuotRep r₁) 𝔯'⁻¹ * orbitZetaSum 1 U (𝔯' * FractionalIdeal.mk0 F 𝔪_star) (fracQuotRep r₁) (s - 1 / 2) := by
          intro Z hZ; subst hZ
          have _ := finite_fracQuot (mul_mk0_le_self (𝔯' * FractionalIdeal.mk0 F 𝔪_star) 𝔟_star); let _ := Fintype.ofFinite (fracQuot (𝔯' * FractionalIdeal.mk0 F 𝔪_star) ((𝔯' * FractionalIdeal.mk0 F 𝔪_star) * FractionalIdeal.mk0 F 𝔟_star))
          have hcon : ∀ r₂ : fracQuot (𝔯' * FractionalIdeal.mk0 F 𝔪_star) ((𝔯' * FractionalIdeal.mk0 F 𝔪_star) * FractionalIdeal.mk0 F 𝔟_star),
              evalSignedChar (cuspT0Char P χ₁ χ₂ 𝒜') (fracQuotRep r₁ + fracQuotRep r₂) 𝔯'⁻¹ * orbitZetaSum 1 U ((𝔯' * FractionalIdeal.mk0 F 𝔪_star) * FractionalIdeal.mk0 F 𝔟_star) (fracQuotRep r₁ + fracQuotRep r₂) (s - 1 / 2) =
              evalSignedChar (cuspT0Char P χ₁ χ₂ 𝒜') (fracQuotRep r₁) 𝔯'⁻¹ * orbitZetaSum 1 U ((𝔯' * FractionalIdeal.mk0 F 𝔪_star) * FractionalIdeal.mk0 F 𝔟_star) (fracQuotRep r₁ + fracQuotRep r₂) (s - 1 / 2) := fun r₂ ↦ by
            have hr2_mem : fracQuotRep r₂ ∈ (𝔯' : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.mk0 F 𝔪_star : FractionalIdeal (𝓞 F)⁰ F) := by rw [← Units.val_mul]; exact (Quotient.out r₂).2
            rw [evalSignedChar_add_mem _ (show fracQuotRep r₁ ∈ _ from (Quotient.out r₁).2) hr2_mem]
          simp_rw [hcon, finsum_eq_sum_of_fintype, ← Finset.mul_sum, ← finsum_eq_sum_of_fintype]
          exact congrArg (_ * ·) (orbitZetaSum_coset_collapse 1 hU_fin (fun _ h ↦ h.2) (𝔯' * FractionalIdeal.mk0 F 𝔪_star) 𝔟_star (fracQuotRep r₁) hs')
        exact aux_col hsplit
      exact aux (hM₁_eq c) ((hL₁_eq c).trans (by rw [hm_spec]))
    let absC (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : ℂ := (((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ)
    let K_c : ℂ := absC (P.t 𝒜'.cl) * (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ) * absC (cuspB P 𝒜') *
      (Ideal.absNorm 𝔫₁.1 : ℂ)⁻¹ * (Ideal.absNorm 𝔫₂.1 : ℂ)⁻¹ * (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)⁻¹
    have hcov : ∀ c : ClassGroup (𝓞 F), (idealCovolume (L₂' c) : ℂ)⁻¹ = (absC (wideClassRep c))⁻¹ * K_c := fun c ↦ by
      rw [show (idealCovolume (L₂' c) : ℂ) = absC (wideClassRep c) * ((absC (P.t 𝒜'.cl))⁻¹ * (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ)⁻¹ *
          (absC (cuspB P 𝒜'))⁻¹ * (Ideal.absNorm 𝔫₁.1 : ℂ) * (Ideal.absNorm 𝔫₂.1 : ℂ) * (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)) from by
        dsimp only [L₂', M₂', absC]; rw [idealCovolume, Complex.ofReal_mul, Complex.ofReal_ratCast, h𝔤,
          show FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰) = 1 from Units.ext (by simp), inv_one, mul_one]
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, FractionalIdeal.coe_mk0, map_mul, map_inv₀,
          FractionalIdeal.coeIdeal_absNorm, absNorm_periodIdeal, 𝔫]; push_cast; ring]
      dsimp only [K_c]; simp only [mul_inv, inv_inv]
    have hM_pos : (0 : ℝ) < (FractionalIdeal.absNorm (M : FractionalIdeal (𝓞 F)⁰ F) : ℚ) :=
      Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero M))))
    have hM_norm_eq : ∀ c : ClassGroup (𝓞 F),
        (absC (wideClassRep c) ^ ((1 : ℂ) + 2 * s)) * (absC (wideClassRep c))⁻¹ = (absC M ^ (-2 * s)) * (absC (M * wideClassRep c) ^ (2 * s)) := fun c ↦ by
      have hR_cne : absC (wideClassRep c) ≠ 0 := Complex.ofReal_ne_zero.mpr (Rat.cast_ne_zero.mpr (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
      have hM_cne : absC M ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
      rw [show (absC (wideClassRep c) ^ ((1 : ℂ) + 2 * s)) * (absC (wideClassRep c))⁻¹ = absC (wideClassRep c) ^ (2 * s) from by
        conv_lhs => rhs; rw [← Complex.cpow_neg_one]
        rw [← Complex.cpow_add _ _ hR_cne]; congr 1; ring]
      dsimp only [absC]
      rw [show (FractionalIdeal.absNorm ((M * wideClassRep c : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) : ℝ) =
          ((FractionalIdeal.absNorm (M : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) * ((FractionalIdeal.absNorm (wideClassRep c : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) by
        rw [Units.val_mul, map_mul]; push_cast; rfl, Complex.ofReal_mul, Complex.ofReal_mul_cpow hM_pos.le,
        ← mul_assoc, ← Complex.cpow_add _ _ hM_cne, show (-2 * s + 2 * s : ℂ) = 0 by ring, Complex.cpow_zero, one_mul]
    have hL_eval := orbitZetaSum_charWeighted_eq_rayCharLValue (cuspT0Char P χ₁ χ₂ 𝒜') hchar_sgn hU_fin hUle M hs'
    rw [show ((1 : ℤ) : ℂ) + 2 * (s - 1 / 2) = 2 * s by norm_num; ring] at hL_eval
    let S_pre : ℂ := deltaCInfty P 𝔞₀ 𝔫 𝒜' * deltaC0 P 𝔫₂ 𝔫 𝒜' * (Ideal.absNorm 𝔫₁.1 : ℂ) * (Ideal.absNorm 𝔫₂.1 : ℂ) *
      (∏ v ∈ JSet P 𝔫 𝔞₁ 𝒜', ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) * (∏ w : InfinitePlace F, xiZeroCont 1 s (z w).im) * C₀
    let R_sum (c : ClassGroup (𝓞 F)) : ℂ :=
      ∑ᶠ r₁ : fracQuot (M * wideClassRep c) ((M * wideClassRep c) * FractionalIdeal.mk0 F 𝔪_star),
        evalSignedChar (cuspT0Char P χ₁ χ₂ 𝒜') (fracQuotRep r₁) (M * wideClassRep c)⁻¹ *
          orbitZetaSum 1 U ((M * wideClassRep c) * FractionalIdeal.mk0 F 𝔪_star) (fracQuotRep r₁) (s - 1 / 2)
    have hpull_q1 : ∀ c : ClassGroup (𝓞 F),
        (∑ᶠ q₁ : fracQuot (M₁' c) (L₁' c),
          (deltaCInfty P 𝔞₀ 𝔫 𝒜' * deltaC0 P 𝔫₂ 𝔫 𝒜' * (Ideal.absNorm 𝔫₁.1 : ℂ) * (Ideal.absNorm 𝔫₂.1 : ℂ) *
            (∏ v ∈ JSet P 𝔫 𝔞₁ 𝒜', ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) *
            evalSignedChar (inducedAuxChar χ₁ (prodIdeal J_c)) (fracQuotRep q₁ * δ) (wideClassRep c)⁻¹ *
            evalSignedChar χ₂⁻¹ (fracQuotRep q₁ * β) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜'.cl)⁻¹ * (wideClassRep c)⁻¹)) *
          ((idealCovolume (L₂' c) : ℂ)⁻¹ * (∏ w : InfinitePlace F, xiZeroCont 1 s (z w).im) * orbitZetaSum 1 U (L₁' c) (fracQuotRep q₁) (s - 1 / 2))) =
        (idealCovolume (L₂' c) : ℂ)⁻¹ * S_pre * R_sum c := fun c ↦ by
      have _ := finite_fracQuot (show (L₁' c : FractionalIdeal (𝓞 F)⁰ F) ≤ (M₁' c : FractionalIdeal (𝓞 F)⁰ F) by rw [hM₁_eq c, hL₁_eq c]; exact mul_mk0_le_self (M * wideClassRep c) 𝔫); let _ := Fintype.ofFinite (fracQuot (M₁' c) (L₁' c))
      simp_rw [finsum_eq_sum_of_fintype]
      rw [show (∑ q₁ : fracQuot (M₁' c) (L₁' c), _) = ((idealCovolume (L₂' c) : ℂ)⁻¹ *
            (deltaCInfty P 𝔞₀ 𝔫 𝒜' * deltaC0 P 𝔫₂ 𝔫 𝒜' * (Ideal.absNorm 𝔫₁.1 : ℂ) * (Ideal.absNorm 𝔫₂.1 : ℂ) *
              (∏ v ∈ JSet P 𝔫 𝔞₁ 𝒜', ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) * (∏ w : InfinitePlace F, xiZeroCont 1 s (z w).im))) *
            ∑ q₁ : fracQuot (M₁' c) (L₁' c),
              evalSignedChar (inducedAuxChar χ₁ (prodIdeal J_c)) (fracQuotRep q₁ * δ) (wideClassRep c)⁻¹ *
                evalSignedChar χ₂⁻¹ (fracQuotRep q₁ * β) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜'.cl)⁻¹ * (wideClassRep c)⁻¹) *
                orbitZetaSum 1 U (L₁' c) (fracQuotRep q₁) (s - 1 / 2) from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        ← finsum_eq_sum_of_fintype, hc_sum_aux c]
      dsimp only [S_pre, R_sum]; ring
    have hc_pull : (∑ᶠ c : ClassGroup (𝓞 F), (absC (wideClassRep c) ^ ((1 : ℂ) + 2 * s)) * ((idealCovolume (L₂' c) : ℂ)⁻¹ * S_pre * R_sum c)) =
        (K_c * (absC M ^ (-2 * s)) * S_pre) * ∑ᶠ c : ClassGroup (𝓞 F), (absC (M * wideClassRep c) ^ (2 * s)) * R_sum c := by
      let _ := Fintype.ofFinite (ClassGroup (𝓞 F))
      simp_rw [finsum_eq_sum_of_fintype, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hcov c, show absC (wideClassRep c) ^ ((1 : ℂ) + 2 * s) * ((absC (wideClassRep c))⁻¹ * K_c * S_pre * R_sum c) =
        (absC (wideClassRep c) ^ ((1 : ℂ) + 2 * s) * (absC (wideClassRep c))⁻¹) * (K_c * S_pre * R_sum c) by ring, hM_norm_eq c]; ring
    unfold cuspSlashedT0; dsimp only; rw [Int.cast_one]
    trans heckeEisConst P 1 𝔫₁ 𝔫₂ 𝒜'.cl * (absC (P.t 𝒜'.cl) ^ (-s)) * rayCharGaussSum χ₂ * (K_c * (absC M ^ (-2 * s)) * S_pre * ∑ᶠ c : ClassGroup (𝓞 F), (absC (M * wideClassRep c) ^ (2 * s)) * R_sum c)
    · congr 1; refine (finsum_congr fun c ↦ ?_).trans hc_pull; congr 1; exact (finsum_congr fun q₁ ↦ hv0_step c q₁).trans (hpull_q1 c)
    dsimp only [R_sum]; rw [hL_eval]
    have hPt : ∀ x : ℂ, x ≠ 0 → x ^ (-s) * x = x ^ (1 - s) := fun x hx ↦ by
      rw [show x ^ (-s) * x = x ^ (-s) * x ^ (1 : ℂ) by rw [Complex.cpow_one], ← Complex.cpow_add _ _ hx, add_comm (-s) 1, ← sub_eq_add_neg]
    have hc : ∀ (x : ℂ), x ≠ 0 → ∀ (A B : ℂ), A * B = (x * x⁻¹ * A) * B := fun x hx A B ↦ by rw [mul_inv_cancel₀ hx, one_mul]
    unfold heckeEisConst cuspT0PreFactor eulerDepletedL; dsimp only [S_pre, C₀, K_c, absC, U, M, 𝔫, 𝔞₀, 𝔞₁, J_c, β, δ]
    rw [Int.cast_one, one_mul, ← hPt _ (Complex.ofReal_ne_zero.mpr (Rat.cast_ne_zero.mpr (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _))))]
    simp only [div_eq_mul_inv, mul_inv]
    conv_rhs =>
      rw [hc _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))))),
        hc _ (Nat.cast_ne_zero.mpr (eisUnits_finiteIndex (𝔫₁ * 𝔫₂) 1).index_ne_zero),
        hc _ (Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))))),
        hc _ (Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr 𝔫₁.2)),
        hc _ (Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr 𝔫₂.2))]
    ring
