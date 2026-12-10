module

public import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisDefs
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspCInftyChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsConstHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Lib.HilbertModularForms.Eisenstein.Analytic.FracQuotCharHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.GaussSumFE
import Lib.HilbertModularForms.Eisenstein.Analytic.OrbitZetaLValue
import Lib.HilbertModularForms.Eisenstein.Analytic.RayCharTateBridge
import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharAlgebra
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Continuation of the `u = 0` constant term of `heckeEisRawS` at `∞`

Defines `heckeEisRawSU0` and proves its analytic continuation to `{Re s > -1/4}` evaluating at
`s = 0` to `(normFactor P k cl)⁻¹ * deltaCInfty P 𝔫₂ 𝔫 (stdInftyCuspRep cl) * eisPVal ...`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The `u = 0` spectral sum of `heckeEisRawS` at the standard `∞`-cusp `(1, cl)`. -/
def heckeEisRawSU0 (P : PolarizationData F) (k : ℤ) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (cl : NarrowClassGroup F) (s : ℂ) : ℂ :=
  let U := eisUnits (𝔫₁ * 𝔫₂) k
  heckeEisConst P k 𝔫₁ 𝔫₂ cl *
    ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (-s)) *
    rayCharGaussSum χ₂ *
    ∑ᶠ c : ClassGroup (𝓞 F),
      let 𝔯 := wideClassRep c
      let J₁ := 𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)
      let I₂ := periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯
      let J₂ := periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯
      ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^
          ((k : ℂ) + 2 * s)) *
        ∑ᶠ q₁ : fracQuot 𝔯 J₁, ∑ᶠ q₂ : fracQuot I₂ J₂,
          evalSignedChar χ₁ (fracQuotRep q₁) 𝔯⁻¹ *
            evalSignedChar χ₂⁻¹ (-(fracQuotRep q₂))
              (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹) *
            open Classical in
            if fracQuotRep q₁ ∈ (J₁ : FractionalIdeal (𝓞 F)⁰ F) then
              orbitZetaSum k U J₂ (fracQuotRep q₂) s
            else 0

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma fracQuotRep_mem_sub_iff {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (q : fracQuot I J) :
    fracQuotRep q ∈ (J : FractionalIdeal (𝓞 F)⁰ F) ↔ q = 0 := by
  conv_rhs => rw [← show (Submodule.Quotient.mk (Quotient.out q) : fracQuot I J) = q from Quotient.out_eq q,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  rfl

omit [NumberField.IsTotallyReal F] in
private lemma charOnFracIdeal_mul_one {χ : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ}
    (A B : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : charOnFracIdeal χ (A * B) = charOnFracIdeal χ A * charOnFracIdeal χ B := by
  classical
  have hA := mem_idealsPrimeTo_one rfl A; have hB := mem_idealsPrimeTo_one rfl B; have hAB := mem_idealsPrimeTo_one rfl (A * B)
  simp only [charOnFracIdeal, hA, hB, hAB, ↓reduceDIte]
  rw [show (⟨A * B, hAB⟩ : idealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰))) = ⟨A, hA⟩ * ⟨B, hB⟩ from rfl,
    map_mul, map_mul, Units.val_mul]

private lemma card_infinitePlace_eq_finrank : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
  classical
  have h1 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
  have h2 : NumberField.InfinitePlace.nrComplexPlaces F = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun w ↦
    (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr w.2) (NumberField.IsTotallyReal.isReal w.1)⟩
  have h3 : NumberField.InfinitePlace.nrRealPlaces F = Fintype.card (InfinitePlace F) :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv NumberField.IsTotallyReal.isReal)
  omega

private lemma evalSignedChar_inv_neg_one {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    evalSignedChar χ⁻¹ (-1 : F) 1⁻¹ =
      ∏ w : InfinitePlace F, (-1 : ℂ) ^ (charSign χ ⟨w, NumberField.IsTotallyReal.isReal w⟩).val := by
  classical
  have hneg1 : (-1 : F) ≠ 0 := by norm_num
  have htp : toPrincipalIdeal (𝓞 F) F (Units.mk0 (-1 : F) hneg1) = 1 :=
    Units.ext <| by simp [coe_toPrincipalIdeal, spanSingleton_neg_eq]
  have hc1 : charOnFracIdeal χ⁻¹ 1 = 1 := by
    simp only [charOnFracIdeal, one_mem _, ↓reduceDIte]; change (χ⁻¹ (rayClassMk (narrowRayModulus 𝔫) 1) : ℂ) = 1; simp
  have hlt : ∀ w : {w : InfinitePlace F // w.IsReal}, ¬ (0 : ℝ) < realEmb w.1 (-1) := fun _ ↦ by
    rw [map_neg, map_one]; norm_num
  simp only [evalSignedChar, hneg1, ↓reduceDIte, inv_one, mul_one, htp, hc1, hlt, ↓reduceIte]
  exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv NumberField.IsTotallyReal.isReal) _ _ fun w ↦ by rw [charSign_inv]; rfl

private lemma evalSignedChar_one_one {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    evalSignedChar χ (1 : F) 1 = 1 := by
  classical
  have htp : toPrincipalIdeal (𝓞 F) F (Units.mk0 (1 : F) one_ne_zero) = 1 := Units.ext <| by simp
  have hpos : ∀ w : {w : InfinitePlace F // w.IsReal}, 0 < realEmb w.1 1 := fun _ ↦ by rw [map_one]; norm_num
  simp only [evalSignedChar, one_ne_zero, ↓reduceDIte, hpos, ↓reduceIte, Finset.prod_const_one,
    one_mul, htp, charOnFracIdeal, one_mem _]
  change (χ (rayClassMk (narrowRayModulus 𝔫) 1) : ℂ) = 1; simp

private lemma heckeEisRawSU0_eq_zero_of_ne_one (P : PolarizationData F) (k : ℤ)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (h𝔫₁ : 𝔫₁ ≠ 1) (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (cl : NarrowClassGroup F) (s : ℂ) :
    heckeEisRawSU0 P k χ₁ χ₂ cl s = 0 := by
  classical
  unfold heckeEisRawSU0
  have hsum : ∀ c : ClassGroup (𝓞 F), (∑ᶠ q₁ : fracQuot (wideClassRep c) (wideClassRep c * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)),
      ∑ᶠ q₂ : fracQuot (periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * wideClassRep c)
          (periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * wideClassRep c),
        evalSignedChar χ₁ (fracQuotRep q₁) (wideClassRep c)⁻¹ * evalSignedChar χ₂⁻¹ (-(fracQuotRep q₂))
          (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * (wideClassRep c)⁻¹) *
        if fracQuotRep q₁ ∈ ((wideClassRep c * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) :
            (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) then
          orbitZetaSum k (eisUnits (𝔫₁ * 𝔫₂) k) (periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * wideClassRep c)
            (fracQuotRep q₂) s else 0) = 0 := fun c ↦
    finsum_eq_zero_of_forall_eq_zero fun q₁ ↦ finsum_eq_zero_of_forall_eq_zero fun q₂ ↦ by
      by_cases hmem : fracQuotRep q₁ ∈ ((wideClassRep c * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) :
          (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)
      · rw [ite_eq_left hmem]
        have hle : ((wideClassRep c * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
            FractionalIdeal (𝓞 F)⁰ F) ≤ ((wideClassRep c * FractionalIdeal.mk0 F 𝔫₁ :
            (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [show FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) = FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂
              from Units.ext (by simp [FractionalIdeal.coe_mk0]), ← mul_assoc, Units.val_mul, FractionalIdeal.coe_mk0]
          simpa using mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := 𝔫₂.1)) (FractionalIdeal.zero_le _)
        have h0 := evalSignedChar_add_mem χ₁ (FractionalIdeal.zero_mem _) (hle hmem)
        rw [zero_add] at h0; rw [h0, evalSignedChar, dite_eq_left rfl, ite_eq_right h𝔫₁, zero_mul, zero_mul]
      · rw [ite_eq_right hmem, mul_zero]
  simp_rw [hsum, mul_zero, finsum_zero, mul_zero]

private noncomputable def u0Fun (P : PolarizationData F) (k : ℤ) {𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (cl : NarrowClassGroup F) (s : ℂ) : ℂ :=
  let χprod := inducedProdChar (1 : (Ideal (𝓞 F))⁰) 𝔫₂ χ₁ χ₂⁻¹
  heckeEisConst P k 1 𝔫₂ cl *
    ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + s)) *
    (((Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
    (((Ideal.absNorm 𝔫₂.1 : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) * rayCharGaussSum χ₂ *
    charOnFracIdeal χ₁ (periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹) *
    (∏ w : InfinitePlace F, (-1 : ℂ) ^ (charSign χ₂ ⟨w, NumberField.IsTotallyReal.isReal w⟩).val) *
    ((eisUnits (1 * 𝔫₂) k).index : ℂ) * rayCharLValue χprod ((k : ℂ) + 2 * s) *
    ∏ v ∈ primesDivNotDiv (1 * 𝔫₂) (finiteConductor0 χprod),
      ((1 : ℂ) - rayCharPrimEval χprod v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-((k : ℂ) + 2 * s)))

private lemma heckeEisRawSU0_eq_u0Fun (P : PolarizationData F) {k : ℤ} {𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (hsgn : HasCompatibleSign k χ₁ χ₂) (cl : NarrowClassGroup F) {s : ℂ}
    (hs : 1 < 2 * s.re + (k : ℝ)) : heckeEisRawSU0 P k χ₁ χ₂ cl s = u0Fun P k χ₁ χ₂ cl s := by
  classical
  let χprod := inducedProdChar (1 : (Ideal (𝓞 F))⁰) 𝔫₂ χ₁ χ₂⁻¹
  let M : (FractionalIdeal (𝓞 F)⁰ F)ˣ := periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹
  let U := eisUnits ((1 : (Ideal (𝓞 F))⁰) * 𝔫₂) k
  let s₂ : ℂ := ∏ w : InfinitePlace F, (-1 : ℂ) ^ (charSign χ₂ ⟨w, NumberField.IsTotallyReal.isReal w⟩).val
  let K : ℂ := (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
    (((Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
    (((Ideal.absNorm 𝔫₂.1 : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) * charOnFracIdeal χ₁ M * s₂
  have hmk1 : FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰) = 1 := Units.ext (by simp)
  unfold heckeEisRawSU0 u0Fun; dsimp only
  have hsum_eq : (∑ᶠ c : ClassGroup (𝓞 F),
      (((FractionalIdeal.absNorm (wideClassRep c : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
        ∑ᶠ q₁ : fracQuot (wideClassRep c) (wideClassRep c * FractionalIdeal.mk0 F ((1 : (Ideal (𝓞 F))⁰) * 𝔫₂)),
          ∑ᶠ q₂ : fracQuot (M * wideClassRep c) (periodIdeal P cl * FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰) * wideClassRep c),
            evalSignedChar χ₁ (fracQuotRep q₁) (wideClassRep c)⁻¹ * evalSignedChar χ₂⁻¹ (-(fracQuotRep q₂))
              (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * (wideClassRep c)⁻¹) *
            if fracQuotRep q₁ ∈ ((wideClassRep c * FractionalIdeal.mk0 F ((1 : (Ideal (𝓞 F))⁰) * 𝔫₂) :
                (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) then
              orbitZetaSum k U (periodIdeal P cl * FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰) * wideClassRep c) (fracQuotRep q₂) s else 0) =
      K * ∑ᶠ c : ClassGroup (𝓞 F), ((((FractionalIdeal.absNorm ((M * wideClassRep c : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
          FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
        ∑ᶠ q : fracQuot (M * wideClassRep c) ((M * wideClassRep c) * FractionalIdeal.mk0 F ((1 : (Ideal (𝓞 F))⁰) * 𝔫₂)),
          evalSignedChar χprod (fracQuotRep q) (M * wideClassRep c)⁻¹ *
            orbitZetaSum k U ((M * wideClassRep c) * FractionalIdeal.mk0 F ((1 : (Ideal (𝓞 F))⁰) * 𝔫₂)) (fracQuotRep q) s) := by
    let _ : Fintype (ClassGroup (𝓞 F)) := Fintype.ofFinite _; simp_rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    set 𝔯 := wideClassRep c; set J₁ := 𝔯 * FractionalIdeal.mk0 F ((1 : (Ideal (𝓞 F))⁰) * 𝔫₂); set I₂ := M * 𝔯
    have hJ₂_eq : periodIdeal P cl * FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰) * 𝔯 = I₂ * FractionalIdeal.mk0 F ((1 : (Ideal (𝓞 F))⁰) * 𝔫₂) := by
      calc periodIdeal P cl * FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰) * 𝔯
          = periodIdeal P cl * ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ * FractionalIdeal.mk0 F 𝔫₂) * 𝔯 := by rw [hmk1, mul_one, inv_mul_cancel, mul_one]
        _ = _ := by rw [one_mul]; dsimp only [I₂, M]; ac_rfl
    have hI₂_inv : FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹ = I₂⁻¹ := by dsimp only [I₂, M]; rw [mul_inv, mul_inv, inv_inv]; ac_rfl
    rw [hJ₂_eq]; set J₂ := I₂ * FractionalIdeal.mk0 F ((1 : (Ideal (𝓞 F))⁰) * 𝔫₂)
    have hq1_sum : (∑ᶠ q₁ : fracQuot 𝔯 J₁, ∑ᶠ q₂ : fracQuot I₂ J₂, evalSignedChar χ₁ (fracQuotRep q₁) 𝔯⁻¹ *
          evalSignedChar χ₂⁻¹ (-(fracQuotRep q₂)) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹) *
          if fracQuotRep q₁ ∈ (J₁ : FractionalIdeal (𝓞 F)⁰ F) then orbitZetaSum k U J₂ (fracQuotRep q₂) s else 0) =
        ∑ᶠ q₂ : fracQuot I₂ J₂, evalSignedChar χ₁ (fracQuotRep (0 : fracQuot 𝔯 J₁)) 𝔯⁻¹ *
          evalSignedChar χ₂⁻¹ (-(fracQuotRep q₂)) I₂⁻¹ * orbitZetaSum k U J₂ (fracQuotRep q₂) s := by
      rw [finsum_eq_single _ (0 : fracQuot 𝔯 J₁) fun q₁ hq₁ ↦ by simp [(fracQuotRep_mem_sub_iff q₁).not.mpr hq₁]]
      simp_rw [ite_eq_left ((fracQuotRep_mem_sub_iff (0 : fracQuot 𝔯 J₁)).mpr rfl), hI₂_inv]
    have hχ₁_0 : evalSignedChar χ₁ (fracQuotRep (0 : fracQuot 𝔯 J₁)) 𝔯⁻¹ = charOnFracIdeal χ₁ M * charOnFracIdeal χ₁ I₂⁻¹ := by
      have hJ₁_le : (J₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ ((𝔯 * FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰) :
          (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [hmk1, mul_one, show J₁ = 𝔯 * FractionalIdeal.mk0 F ((1 : (Ideal (𝓞 F))⁰) * 𝔫₂) from rfl, Units.val_mul, FractionalIdeal.coe_mk0]
        simpa using mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := ((1 : (Ideal (𝓞 F))⁰) * 𝔫₂).1)) (FractionalIdeal.zero_le _)
      have h0 := evalSignedChar_add_mem χ₁ (FractionalIdeal.zero_mem _) (hJ₁_le ((fracQuotRep_mem_sub_iff (0 : fracQuot 𝔯 J₁)).mpr rfl))
      rw [zero_add] at h0; rw [h0, evalSignedChar, dite_eq_left rfl, ite_eq_left rfl,
        show 𝔯⁻¹ = M * I₂⁻¹ by dsimp only [I₂]; rw [mul_inv, ← mul_assoc, mul_inv_cancel, one_mul], charOnFracIdeal_mul_one]
    have hq2_term : ∀ q₂ : fracQuot I₂ J₂, evalSignedChar χ₁ (fracQuotRep (0 : fracQuot 𝔯 J₁)) 𝔯⁻¹ *
          evalSignedChar χ₂⁻¹ (-(fracQuotRep q₂)) I₂⁻¹ * orbitZetaSum k U J₂ (fracQuotRep q₂) s =
        (charOnFracIdeal χ₁ M * s₂) * (evalSignedChar χprod (fracQuotRep q₂) I₂⁻¹ * orbitZetaSum k U J₂ (fracQuotRep q₂) s) := fun q₂ ↦ by
      have hq₂_mem : fracQuotRep q₂ ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F) := (Quotient.out q₂).2
      have hm1_mem : (-1 : F) ∈ ((1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := Submodule.neg_mem _ (FractionalIdeal.one_mem_one _)
      have hχ₂_q2 : evalSignedChar χ₂⁻¹ (-(fracQuotRep q₂)) I₂⁻¹ = s₂ * evalSignedChar χ₂⁻¹ (fracQuotRep q₂) I₂⁻¹ := by
        rw [show -(fracQuotRep q₂) = (-1 : F) * fracQuotRep q₂ by ring, show I₂⁻¹ = ((1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) * I₂)⁻¹ by rw [one_mul],
          evalSignedChar_mul χ₂⁻¹ hm1_mem hq₂_mem, evalSignedChar_inv_neg_one χ₂, one_mul]
      rw [hχ₁_0, (evalSignedChar_one_eq rfl χ₁ (fracQuotRep q₂) hq₂_mem).symm, hχ₂_q2]
      calc _ = (charOnFracIdeal χ₁ M * s₂) * ((evalSignedChar χ₁ (fracQuotRep q₂) I₂⁻¹ *
                evalSignedChar χ₂⁻¹ (fracQuotRep q₂) I₂⁻¹) * orbitZetaSum k U J₂ (fracQuotRep q₂) s) := by ring
        _ = _ := by rw [evalSignedChar_inducedProdChar χ₁ χ₂ (I := I₂) (fracQuotRep q₂)]
    have hJ₂_le : (J₂ : FractionalIdeal (𝓞 F)⁰ F) ≤ (I₂ : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show J₂ = I₂ * FractionalIdeal.mk0 F ((1 : (Ideal (𝓞 F))⁰) * 𝔫₂) from rfl, Units.val_mul, FractionalIdeal.coe_mk0]
      simpa using mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := ((1 : (Ideal (𝓞 F))⁰) * 𝔫₂).1)) (FractionalIdeal.zero_le _)
    have _ : Finite (fracQuot I₂ J₂) := finite_fracQuot hJ₂_le; let _ : Fintype (fracQuot I₂ J₂) := Fintype.ofFinite _
    have hq2_pull : (∑ᶠ q₂ : fracQuot I₂ J₂, (charOnFracIdeal χ₁ M * s₂) *
          (evalSignedChar χprod (fracQuotRep q₂) I₂⁻¹ * orbitZetaSum k U J₂ (fracQuotRep q₂) s)) =
        (charOnFracIdeal χ₁ M * s₂) * ∑ᶠ q₂ : fracQuot I₂ J₂, evalSignedChar χprod (fracQuotRep q₂) I₂⁻¹ * orbitZetaSum k U J₂ (fracQuotRep q₂) s := by
      simp_rw [finsum_eq_sum_of_fintype, ← Finset.mul_sum]
    have hI₂_norm : (FractionalIdeal.absNorm (I₂ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) =
        ((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ))⁻¹ * (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ)⁻¹ *
          (Ideal.absNorm 𝔫₂.1 : ℚ)⁻¹ * (FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) := by
      dsimp only [I₂, M]; rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_mul, map_inv₀,
        FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, absNorm_periodIdeal]
    have ht_ne : (FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) ≠ 0 := FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)
    have hd_ne : (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ) ≠ 0 := by
      exact_mod_cast Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F)))
    have hn_ne : (Ideal.absNorm 𝔫₂.1 : ℚ) ≠ 0 := by exact_mod_cast Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr 𝔫₂.2
    have hnorm_r : (FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℝ) =
        ((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) * ((Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ) : ℝ) *
          ((Ideal.absNorm 𝔫₂.1 : ℚ) : ℝ) * ((FractionalIdeal.absNorm (I₂ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) := by
      exact_mod_cast (by field_simp [ht_ne, hd_ne, hn_ne] at hI₂_norm ⊢; linarith :
        (FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) = (FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) *
          (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ) * (Ideal.absNorm 𝔫₂.1 : ℚ) * (FractionalIdeal.absNorm (I₂ : FractionalIdeal (𝓞 F)⁰ F) : ℚ))
    have ht_nn : (0 : ℝ) ≤ (FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) := by exact_mod_cast FractionalIdeal.absNorm_nonneg _
    have hcp : ∀ {x y : ℝ}, 0 ≤ x → ((x * y : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) = (x : ℂ) ^ ((k : ℂ) + 2 * s) * (y : ℂ) ^ ((k : ℂ) + 2 * s) :=
      fun hx ↦ by rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hx]
    rw [hq1_sum, finsum_congr hq2_term, hq2_pull, hnorm_r,
      hcp (mul_nonneg (mul_nonneg ht_nn (by positivity)) (by positivity)), hcp (mul_nonneg ht_nn (by positivity)), hcp ht_nn]
    dsimp only [K]; ring
  rw [hsum_eq, orbitZetaSum_charWeighted_eq_rayCharLValue χprod (fun w ↦ (charSign_inducedProdChar χ₁ χ₂ w).trans (hsgn w))
    (eisUnits_finiteIndex ((1 : (Ideal (𝓞 F))⁰) * 𝔫₂) k) le_rfl M hs]
  have ht_ne : (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Rat.cast_ne_zero]; exact FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)
  rw [← show (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (-s) *
      ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s)) =
      (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + s) from by
      rw [← Complex.cpow_add _ _ ht_ne]; congr 1; ring]; ring

private lemma u0Fun_differentiableOn (P : PolarizationData F) {k : ℤ} (_hk : 1 ≤ k)
    {𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂) (cl : NarrowClassGroup F) :
    DifferentiableOn ℂ (u0Fun P k χ₁ χ₂ cl) {s : ℂ | -(1 / 4 : ℝ) < s.re} := by
  let χprod := inducedProdChar (1 : (Ideal (𝓞 F))⁰) 𝔫₂ χ₁ χ₂⁻¹
  have ht_ne : (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Rat.cast_ne_zero]; exact FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)
  have hd_ne : (((Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F)))
  have hn_ne : (((Ideal.absNorm 𝔫₂.1 : ℚ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr 𝔫₂.2
  have hL_diff : DifferentiableOn ℂ (fun s : ℂ ↦ rayCharLValue χprod ((k : ℂ) + 2 * s)) {s : ℂ | -(1 / 4 : ℝ) < s.re} := by
    have hlin : Differentiable ℂ (fun s : ℂ ↦ (k : ℂ) + 2 * s) := (differentiable_id.const_mul (2 : ℂ)).const_add (k : ℂ)
    by_cases hk1 : k = 1
    · subst hk1
      have hne1 : rayCharToMathlibHecke χprod ≠ 1 := fun h1 ↦ by
        let w : {w : InfinitePlace F // w.IsReal} := ⟨Classical.arbitrary _, NumberField.IsTotallyReal.isReal _⟩
        have hs1 : charSign χprod w = (1 : ZMod 2) := (charSign_inducedProdChar χ₁ χ₂ w).trans (hsgn w)
        have hof1 : HeckeCharacter.ofRayClassCharacter (narrowRayModulus (1 * 𝔫₂)) χprod = 1 := by
          ext c; exact congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f c) h1
        rw [show charSign χprod w = 0 from by simp [charSign, hof1]] at hs1; exact one_ne_zero hs1.symm
      exact ((New.Tower.heckeLContinued_differentiable _ _ hne1).comp hlin).differentiableOn
    · refine (New.Tower.heckeLContinued_differentiableOn _ _).comp hlin.differentiableOn fun s hs h1 ↦ ?_
      have hre := congrArg Complex.re h1
      simp only [add_re, intCast_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re] at hre
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : (2 : ℤ) ≤ k)
      have hsR : -(1 / 4 : ℝ) < s.re := hs; linarith
  have hprod_diff : DifferentiableOn ℂ (fun s : ℂ ↦ ∏ v ∈ primesDivNotDiv (1 * 𝔫₂) (finiteConductor0 χprod),
      ((1 : ℂ) - rayCharPrimEval χprod v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-((k : ℂ) + 2 * s)))) {s : ℂ | -(1 / 4 : ℝ) < s.re} := by
    classical
    induction (primesDivNotDiv (1 * 𝔫₂) (finiteConductor0 χprod)) using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact differentiableOn_const _
    | @insert v S hv ih =>
      simp only [Finset.prod_insert hv]; exact (((((differentiable_id.const_mul (2 : ℂ)).const_add (k : ℂ)).neg.const_cpow
        (Or.inl (absNorm_ne_zero_C v))).const_mul _).const_sub _).differentiableOn.mul ih
  exact (((((((((differentiable_id.const_add (k : ℂ)).const_cpow (Or.inl ht_ne)).differentiableOn.const_mul _).mul
    (((differentiable_id.const_mul (2 : ℂ)).const_add (k : ℂ)).const_cpow (Or.inl hd_ne)).differentiableOn).mul
    (((differentiable_id.const_mul (2 : ℂ)).const_add (k : ℂ)).const_cpow (Or.inl hn_ne)).differentiableOn).mul_const
    _).mul_const _).mul_const _).mul_const _).mul hL_diff |>.mul hprod_diff

private lemma u0Fun_at_zero (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂) (cl : NarrowClassGroup F) :
    let 𝔫 := (1 : (Ideal (𝓞 F))⁰) * 𝔫₂
    let 𝔣 := finiteConductor0 (inducedProdChar (1 : (Ideal (𝓞 F))⁰) 𝔫₂ χ₁ χ₂⁻¹)
    let 𝒜 := stdInftyCuspRep cl
    u0Fun P k χ₁ χ₂ cl 0 = (normFactor P k cl)⁻¹ * deltaCInfty P 𝔫₂ 𝔫 𝒜 * eisPVal P k χ₁ χ₂ 𝒜 ∅ (primesDivNotDiv 𝔫 𝔣) := by
  classical
  intro 𝔫 𝔣 𝒜; let χprod := inducedProdChar (1 : (Ideal (𝓞 F))⁰) 𝔫₂ χ₁ χ₂⁻¹
  have hB : cuspB P 𝒜 = 1 := Units.ext <| by
    change FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a ⊔ FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c * (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) = 1
    simp [show 𝒜.a = 1 from rfl, show 𝒜.c = 0 from rfl]
  have h𝔟₀ : finiteConductor0 χ₂ = 𝔫₂ := Subtype.ext hprim
  have hsgn_prod : ∀ w : {w : InfinitePlace F // w.IsReal}, charSign χprod w = (k : ZMod 2) :=
    fun w ↦ (charSign_inducedProdChar χ₁ χ₂ w).trans (hsgn w)
  have hfe := rayCharLValue_functional_equation hk χprod hsgn_prod; let g : ℕ := Module.finrank ℚ F
  set s₂ : ℂ := ∏ w : InfinitePlace F, (-1 : ℂ) ^ (charSign χ₂ ⟨w, NumberField.IsTotallyReal.isReal w⟩).val
  have hgs2 : rayCharGaussSum χ₂ * rayCharGaussSum χ₂⁻¹ = s₂ * (Ideal.absNorm 𝔫₂.1 : ℂ) := by
    have h := rayCharGaussSum_mul_inv χ₂; rw [h𝔟₀] at h
    rwa [Fintype.prod_equiv (Equiv.subtypeUnivEquiv NumberField.IsTotallyReal.isReal) (fun w ↦ (-1 : ℂ) ^ (charSign χ₂ w).val)
      (fun w ↦ (-1 : ℂ) ^ (charSign χ₂ ⟨w, NumberField.IsTotallyReal.isReal w⟩).val) (fun _ ↦ rfl)] at h
  have hs₂_sq : s₂ * s₂ = 1 := by dsimp only [s₂]; rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun w _ ↦ by rw [← mul_pow]; norm_num
  have hgs_prod : rayCharGaussSum χprod * rayCharGaussSum χprod⁻¹ = (-1 : ℂ) ^ (k * (g : ℤ)) * (Ideal.absNorm 𝔣.1 : ℂ) := by
    have h := rayCharGaussSum_mul_inv χprod
    have hterm : ∀ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (charSign χprod w).val = (-1 : ℂ) ^ k := fun w ↦ by
      rw [hsgn_prod w]; rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [ZMod.intCast_eq_zero_iff_even.mpr ⟨m, hm⟩, ZMod.val_zero, pow_zero, hm, show m + m = 2 * m by ring, zpow_mul, zpow_two]; norm_num
      · rw [ZMod.intCast_eq_one_iff_odd.mpr ⟨m, hm⟩, ZMod.val_one, pow_one, hm, zpow_add₀ (by norm_num), zpow_mul, zpow_two]; norm_num
    rwa [show (∏ w : {w : InfinitePlace F // w.IsReal}, (-1 : ℂ) ^ (charSign χprod w).val) = (-1 : ℂ) ^ (k * (g : ℤ)) from by
      simp_rw [hterm]; rw [Fintype.prod_equiv (Equiv.subtypeUnivEquiv NumberField.IsTotallyReal.isReal) _ (fun _ ↦ (-1 : ℂ) ^ k) (fun _ ↦ rfl),
        Finset.prod_const, Finset.card_univ, card_infinitePlace_eq_finrank, ← zpow_natCast, ← zpow_mul]] at h
  have ht_pos : (0 : ℝ) < (FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  have hnf_mul : normFactor P k cl * ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k : ℂ)) = (normFactor P k cl)⁻¹ := by
    rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_cpow ht_pos.le]; simp only [normFactor, ← Complex.ofReal_mul, ← Complex.ofReal_inv]
    congr 1; rw [← Real.rpow_add ht_pos, show -(k : ℝ) / 2 + (k : ℝ) = -(-(k : ℝ) / 2) by ring, Real.rpow_neg ht_pos.le]
  have hDpos : (0 : ℝ) < |(NumberField.discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have hdisc_diff : (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ) = ((|(NumberField.discr F : ℝ)| : ℝ) : ℂ) :=
    congrArg Complex.ofReal (by rw [NumberField.absNorm_differentIdeal F (𝓞 F), Nat.cast_natAbs, Int.cast_abs])
  have hD_pow : ((Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ) / (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ) *
      (((Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ) : ℝ) : ℂ) ^ (k : ℂ) * ((|(NumberField.discr F : ℝ)| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (k : ℂ)) = 1 := by
    have hsqrt : ((Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ) = ((|(NumberField.discr F : ℝ)| : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hDpos.le]; push_cast; rfl
    have hD_ne : ((|(NumberField.discr F : ℝ)| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDpos.ne'
    rw [hdisc_diff, show (((Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ) : ℝ) : ℂ) = ((|(NumberField.discr F : ℝ)| : ℝ) : ℂ) by simpa using hdisc_diff,
      hsqrt, div_eq_mul_inv, ← cpow_neg_one, mul_assoc, mul_assoc, ← cpow_add _ _ hD_ne, ← cpow_add _ _ hD_ne, ← cpow_add _ _ hD_ne,
      show (1 / 2 : ℂ) + (-1 + ((k : ℂ) + ((1 / 2 : ℂ) - (k : ℂ)))) = 0 by ring, cpow_zero]
  have hnf_ne : normFactor P k cl ≠ 0 := by simp only [normFactor, Complex.ofReal_ne_zero]; exact (Real.rpow_pos_of_pos ht_pos _).ne'
  have hf_ne : (Ideal.absNorm 𝔣.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr 𝔣.2)
  have hd_ne : (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))))
  have hτ2_ne : rayCharGaussSum χ₂⁻¹ ≠ 0 := rayCharGaussSum_ne_zero χ₂⁻¹; have hτp0_ne : rayCharGaussSum χprod ≠ 0 := rayCharGaussSum_ne_zero χprod
  dsimp only [u0Fun]; rw [show deltaCInfty P 𝔫₂ 𝔫 𝒜 = 1 from by simp only [deltaCInfty]; exact ite_eq_left (stdInftyCusp_mem_CInftySet P 𝔫₂ 𝔫 cl),
    mul_one, eisPVal]; dsimp only
  rw [show evalSignedChar χ₁ (-𝒜.c) (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ * (FractionalIdeal.mk0 F (finiteConductor0 χ₂))⁻¹) =
      charOnFracIdeal χ₁ (periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹) by
      rw [show 𝒜.c = 0 from rfl, neg_zero, show 𝒜.cl = cl from rfl, hB, inv_one, mul_one, h𝔟₀, evalSignedChar, dite_eq_left rfl, ite_eq_left rfl],
    show evalSignedChar (rayCharPrimFin χ₂)⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ = 1 by rw [show 𝒜.a = 1 from rfl, hB, inv_one]; exact evalSignedChar_one_one _,
    rayCharLValue_eq_of_hecke (hecke_inv_congr (hecke_primFin χprod)) _, Finset.prod_empty, mul_one,
    show (k : ℂ) + 2 * 0 = (k : ℂ) by ring, show (k : ℂ) + 0 = (k : ℂ) by ring,
    show (∏ v ∈ primesDivNotDiv 𝔫 𝔣, ((1 : ℂ) - rayCharPrimEval (rayCharPrimFin χprod) v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-k))) =
      ∏ v ∈ primesDivNotDiv 𝔫 𝔣, ((1 : ℂ) - rayCharPrimEval χprod v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(k : ℂ))) from
      Finset.prod_congr rfl fun v _ ↦ by rw [← Int.cast_neg, cpow_intCast, rayCharPrimEval_eq_of_hecke (hecke_primFin χprod)], heckeEisConst]; dsimp only
  rw [hfe, show (((Ideal.absNorm 𝔫₂.1 : ℚ) : ℝ) : ℂ) ^ (k : ℂ) = (Ideal.absNorm 𝔫₂.1 : ℂ) ^ k by rw [cpow_intCast]; push_cast; rfl,
    show (-2 * (Real.pi : ℂ) * Complex.I) ^ (k * (g : ℤ)) = (-1 : ℂ) ^ (k * (g : ℤ)) * (2 * (Real.pi : ℂ) * Complex.I) ^ (k * (g : ℤ)) by
      rw [show (-2 * (Real.pi : ℂ) * Complex.I) = (-1 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring, mul_zpow],
    h𝔟₀, show (Ideal.absNorm 𝔣.1 : ℂ) ^ (1 - k) = (Ideal.absNorm 𝔣.1 : ℂ) * ((Ideal.absNorm 𝔣.1 : ℂ) ^ k)⁻¹ by rw [zpow_sub₀ hf_ne, zpow_one, div_eq_mul_inv],
    div_zpow, show (∏ w : InfinitePlace F, (-1 : ℂ) ^ (charSign χ₂ ⟨w, NumberField.IsTotallyReal.isReal w⟩).val) = s₂ from rfl,
    show Module.finrank ℚ F = g from rfl]
  set tNk := ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k : ℂ)); set nf := normFactor P k cl
  set D0 := ((Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ); set Dk := (((Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ) : ℝ) : ℂ) ^ (k : ℂ); set D1k := ((|(NumberField.discr F : ℝ)| : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (k : ℂ))
  set nd := (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ); set N2 := (Ideal.absNorm 𝔫₂.1 : ℂ); set Nf := (Ideal.absNorm 𝔣.1 : ℂ); set G := (Complex.Gamma (k : ℂ)) ^ g; set Ui := ((eisUnits (1 * 𝔫₂) k).index : ℂ)
  set P2 := (2 * (Real.pi : ℂ) * Complex.I) ^ (k * (g : ℤ)); set S := (-1 : ℂ) ^ (k * (g : ℤ)); set c1 := charOnFracIdeal χ₁ (periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹)
  set E := ∏ v ∈ primesDivNotDiv 𝔫 𝔣, ((1 : ℂ) - rayCharPrimEval χprod v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(k : ℂ))); set L := rayCharLValue χprod⁻¹ (1 - (k : ℂ))
  set tau2 := rayCharGaussSum χ₂; set tau2i := rayCharGaussSum χ₂⁻¹; set taup := rayCharGaussSum χprod; set taupi := rayCharGaussSum χprod⁻¹
  have hS_sq : S * S = 1 := by dsimp only [S]; rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]
  have hD_elim : D0 * Dk * D1k = nd := by field_simp [hd_ne] at hD_pow; exact hD_pow
  rw [← hnf_mul, eq_div_of_mul_eq hτ2_ne hgs2, eq_div_of_mul_eq hτp0_ne ((mul_comm taupi taup).trans hgs_prod)]
  have hUi : Ui ≠ 0 := Nat.cast_ne_zero.mpr (@Subgroup.FiniteIndex.index_ne_zero _ _ _ (eisUnits_finiteIndex ((1 : (Ideal (𝓞 F))⁰) * 𝔫₂) k))
  have hN2 : N2 ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr 𝔫₂.2)
  have hP2 : P2 ≠ 0 := zpow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
  have hG : G ≠ 0 := pow_ne_zero g (Complex.Gamma_ne_zero_of_re_pos (by rw [intCast_re]; exact_mod_cast hk))
  field_simp [hnf_ne, hUi, hd_ne, hN2, zpow_ne_zero (k * (g : ℤ)) (by norm_num : (-1 : ℂ) ≠ 0), hP2,
    pow_ne_zero g (two_ne_zero' ℂ), hG, hτ2_ne, zpow_ne_zero k hf_ne, hτp0_ne, hf_ne]
  rw [sq s₂, hs₂_sq, sq S, hS_sq, ← hD_elim, div_one]; ring

/-- Analytic continuation and `s = 0` evaluation of `heckeEisRawSU0` for all `k ≥ 1`. -/
theorem exists_heckeEisRawS_u0_continuation (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂) (cl : NarrowClassGroup F) :
    let 𝔫 := 𝔫₁ * 𝔫₂
    let 𝔣 := finiteConductor0 (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂⁻¹)
    let 𝒜 := stdInftyCuspRep cl
    ∃ U0 : ℂ → ℂ,
      DifferentiableOn ℂ U0 {s : ℂ | -(1 / 4 : ℝ) < s.re} ∧
      (∀ s, 0 < s.re → 2 < 2 * s.re + (k : ℝ) → U0 s = heckeEisRawSU0 P k χ₁ χ₂ cl s) ∧
      U0 0 =
        (normFactor P k cl)⁻¹ *
          deltaCInfty P 𝔫₂ 𝔫 𝒜 * eisPVal P k χ₁ χ₂ 𝒜 ∅ (primesDivNotDiv 𝔫 𝔣) := by
  classical
  intro 𝔫 𝔣 𝒜
  by_cases h𝔫₁ : 𝔫₁ = 1
  · subst h𝔫₁
    exact ⟨u0Fun P k χ₁ χ₂ cl, u0Fun_differentiableOn P hk χ₁ χ₂ hsgn cl,
      fun s _ hks ↦ (heckeEisRawSU0_eq_u0Fun P χ₁ χ₂ hsgn cl (by linarith)).symm, u0Fun_at_zero P hk χ₁ χ₂ hsgn hprim cl⟩
  · refine ⟨fun _ ↦ 0, differentiableOn_const _, fun s _ _ ↦ (heckeEisRawSU0_eq_zero_of_ne_one P k h𝔫₁ χ₁ χ₂ cl s).symm, ?_⟩
    have heval0 : evalSignedChar χ₁ (-𝒜.c) (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ * (FractionalIdeal.mk0 F (finiteConductor0 χ₂))⁻¹) = 0 := by
      rw [show 𝒜.c = 0 from rfl, neg_zero, evalSignedChar, dite_eq_left rfl, ite_eq_right h𝔫₁]
    simp only [eisPVal, heval0, mul_zero, zero_mul]

end Lib.HilbertModularForms