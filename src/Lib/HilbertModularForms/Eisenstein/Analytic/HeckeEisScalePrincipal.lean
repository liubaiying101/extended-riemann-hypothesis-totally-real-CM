module

public import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisDefs
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspCInftyChar
import Lib.HilbertModularForms.Eisenstein.Analytic.RayCharTateBridge
import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharAlgebra
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Principal-ideal scaling invariance of `eisTerm`, `partialEis`, and `heckeEisClassSum`

Proves `evalSignedChar_scale_principal`, `eisTerm_scale`, `partialEis_scale`, and
`heckeEisClassSum_scale_principal` for arbitrary `μ : Fˣ` using `HasCompatibleSign k χ₁ χ₂`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma mul_mem_principal_mul_iff (μ : Fˣ) (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x : F) :
    (μ : F) * x ∈ ((toPrincipalIdeal (𝓞 F) F μ * L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
      FractionalIdeal (𝓞 F)⁰ F) ↔ x ∈ (L : FractionalIdeal (𝓞 F)⁰ F) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by
    rw [Units.val_mul, coe_toPrincipalIdeal]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hx⟩
  have h1 := FractionalIdeal.mul_mem_mul
    (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ ((μ⁻¹ : Fˣ) : F)) hx
  have hL : (toPrincipalIdeal (𝓞 F) F μ⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
      ((toPrincipalIdeal (𝓞 F) F μ * L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
        FractionalIdeal (𝓞 F)⁰ F) = (L : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← Units.val_mul, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  rw [← coe_toPrincipalIdeal, hL, ← mul_assoc, show ((μ⁻¹ : Fˣ) : F) * (μ : F) = 1 from μ.inv_mul,
    one_mul] at h1
  exact h1

/-- Scaling `(x, I) ↦ (μ x, (μ) I)` multiplies `evalSignedChar χ x I⁻¹` by the real sign factor
of `μ` under `charSign χ`. -/
theorem evalSignedChar_scale_principal {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (μ : Fˣ) (x : F) :
    evalSignedChar χ ((μ : F) * x) (toPrincipalIdeal (𝓞 F) F μ * I)⁻¹ =
      (open Classical in
       ∏ w : {w : InfinitePlace F // w.IsReal},
         if 0 < realEmb w.1 (μ : F) then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ w).val) *
        evalSignedChar χ x I⁻¹ := by
  classical
  by_cases hx : x = 0
  · subst hx; rw [mul_zero]
    by_cases h𝔫 : 𝔫 = 1
    · subst h𝔫
      have hμmem : (μ : F) ∈ (toPrincipalIdeal (𝓞 F) F μ : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [coe_toPrincipalIdeal]; exact FractionalIdeal.mem_spanSingleton_self _ _
      have hm1 := mem_idealsPrimeTo_one (F := F) rfl
      have hμ_def : evalSignedChar χ (μ : F) (toPrincipalIdeal (𝓞 F) F μ)⁻¹ =
          (∏ w : {w : InfinitePlace F // w.IsReal},
            if 0 < realEmb w.1 (μ : F) then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ w).val) := by
        have h1eq : (⟨1, hm1 1⟩ : idealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰))) = 1 := rfl
        have hc1 : charOnFracIdeal χ 1 = 1 := by
          simp only [charOnFracIdeal, hm1 1, ↓reduceDIte, h1eq, map_one, Units.val_one]
        have htp : toPrincipalIdeal (𝓞 F) F (Units.mk0 (μ : F) μ.ne_zero) *
            (toPrincipalIdeal (𝓞 F) F μ)⁻¹ = 1 := by
          rw [show Units.mk0 (μ : F) μ.ne_zero = μ from Units.ext rfl, mul_inv_cancel]
        simp only [evalSignedChar, μ.ne_zero, ↓reduceDIte, htp, hc1, mul_one]
      have hμ_char : charOnFracIdeal χ (toPrincipalIdeal (𝓞 F) F μ)⁻¹ =
          ∏ w : {w : InfinitePlace F // w.IsReal},
            if 0 < realEmb w.1 (μ : F) then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ w).val :=
        (evalSignedChar_one_eq rfl χ (μ : F) hμmem).symm.trans hμ_def
      have hprod : (⟨(toPrincipalIdeal (𝓞 F) F μ * I)⁻¹, hm1 _⟩ :
            idealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰))) =
          ⟨(toPrincipalIdeal (𝓞 F) F μ)⁻¹, hm1 _⟩ * ⟨I⁻¹, hm1 _⟩ :=
        Subtype.ext (show (toPrincipalIdeal (𝓞 F) F μ * I)⁻¹ =
          (toPrincipalIdeal (𝓞 F) F μ)⁻¹ * I⁻¹ by rw [mul_inv, mul_comm])
      simp only [evalSignedChar, ↓reduceDIte, ↓reduceIte]
      rw [← hμ_char]
      simp only [charOnFracIdeal, hm1, ↓reduceDIte, hprod, map_mul, Units.val_mul]
    · simp [evalSignedChar, h𝔫]
  · have hμx : (μ : F) * x ≠ 0 := mul_ne_zero μ.ne_zero hx
    have htp : toPrincipalIdeal (𝓞 F) F (Units.mk0 ((μ : F) * x) hμx) *
        (toPrincipalIdeal (𝓞 F) F μ * I)⁻¹ =
        toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx) * I⁻¹ := by
      rw [show Units.mk0 ((μ : F) * x) hμx = μ * Units.mk0 x hx from Units.ext rfl,
        map_mul, mul_inv, mul_comm (toPrincipalIdeal (𝓞 F) F μ),
        mul_assoc, ← mul_assoc (toPrincipalIdeal (𝓞 F) F μ), mul_inv_cancel, one_mul]
    have hsgn : (∏ w : {w : InfinitePlace F // w.IsReal},
          if 0 < realEmb w.1 ((μ : F) * x) then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ w).val) =
        (∏ w : {w : InfinitePlace F // w.IsReal},
          if 0 < realEmb w.1 (μ : F) then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ w).val) *
        (∏ w : {w : InfinitePlace F // w.IsReal},
          if 0 < realEmb w.1 x then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ w).val) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [map_mul]
      rcases lt_or_gt_of_ne ((map_ne_zero (realEmb w.1)).mpr μ.ne_zero) with hμn | hμp <;>
        rcases lt_or_gt_of_ne ((map_ne_zero (realEmb w.1)).mpr hx) with hxn | hxp
      · simp [hμn.not_gt, hxn.not_gt, mul_pos_of_neg_of_neg hμn hxn, ← pow_add,
          show (charSign χ w).val + (charSign χ w).val = 2 * (charSign χ w).val by ring, pow_mul]
      · simp [hμn.not_gt, hxp, (mul_neg_of_neg_of_pos hμn hxp).not_gt]
      · simp [hμp, hxn.not_gt, (mul_neg_of_pos_of_neg hμp hxn).not_gt]
      · simp [hμp, hxp, mul_pos hμp hxp]
    simp only [evalSignedChar, hμx, hx, ↓reduceDIte, htp, hsgn]; ring

/-- Scaling `(u, v) ↦ (μ u, μ v)` multiplies `eisTerm k s u v z` by the real sign factor of `μ^k`
times `|N μ|^{-(k + 2s)}`. -/
theorem eisTerm_scale (k : ℤ) (s : ℂ) (μ : Fˣ) (u v : F) (z : HilbertHalfSpace F) :
    eisTerm k s ((μ : F) * u) ((μ : F) * v) z =
      (∏ w : InfinitePlace F, if 0 < realEmb w (μ : F) then (1 : ℂ) else (-1 : ℂ) ^ k) *
        ((|(Algebra.norm ℚ (μ : F) : ℝ)| : ℝ) : ℂ) ^ (-((k : ℂ) + 2 * s)) *
        eisTerm k s u v z := by
  classical
  simp only [eisTerm, mul_eq_zero, μ.ne_zero, false_or]
  split_ifs with h0
  · simp
  · have hterm : ∀ w : InfinitePlace F,
        ((realEmb w ((μ : F) * u) : ℂ) * (z w : ℂ) + (realEmb w ((μ : F) * v) : ℂ)) ^ (-k) *
          ((‖(realEmb w ((μ : F) * u) : ℂ) * (z w : ℂ) +
              (realEmb w ((μ : F) * v) : ℂ)‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s) =
        ((if 0 < realEmb w (μ : F) then (1 : ℂ) else (-1 : ℂ) ^ k) *
          ((|realEmb w (μ : F)| : ℝ) : ℂ) ^ (-((k : ℂ) + 2 * s))) *
        (((realEmb w u : ℂ) * (z w : ℂ) + (realEmb w v : ℂ)) ^ (-k) *
          ((‖(realEmb w u : ℂ) * (z w : ℂ) + (realEmb w v : ℂ)‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)) := by
      intro w
      set c : ℝ := realEmb w (μ : F)
      set ζ : ℂ := (realEmb w u : ℂ) * (z w : ℂ) + (realEmb w v : ℂ)
      have hc0 : c ≠ 0 := (map_ne_zero (realEmb w)).mpr μ.ne_zero
      have hζ : (realEmb w ((μ : F) * u) : ℂ) * (z w : ℂ) + (realEmb w ((μ : F) * v) : ℂ) =
          (c : ℂ) * ζ := by simp [c, ζ, map_mul]; ring
      have hc_zpow : (c : ℂ) ^ (-k) = (if 0 < c then (1 : ℂ) else (-1 : ℂ) ^ k) *
          ((|c| : ℝ) : ℂ) ^ (-(k : ℂ)) := by
        rw [Complex.cpow_neg, Complex.cpow_intCast, ← zpow_neg]
        rcases lt_or_gt_of_ne hc0 with hcn | hcp
        · simp only [hcn.not_gt, ↓reduceIte, abs_of_neg hcn]
          rw [show (c : ℂ) = (-1 : ℂ) * ((-c : ℝ) : ℂ) by push_cast; ring, mul_zpow,
            show (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k by
              rw [zpow_neg, inv_eq_iff_eq_inv, ← inv_zpow, inv_neg, inv_one]]
        · simp only [hcp, ↓reduceIte, one_mul, abs_of_pos hcp]
      have hc_sq : ((c ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s) = ((|c| : ℝ) : ℂ) ^ (-(2 * s)) := by
        rw [← sq_abs c, sq, Complex.ofReal_mul, Complex.ofReal_mul_cpow (abs_nonneg c),
          ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (abs_pos.mpr hc0).ne')]
        congr 1; ring
      have hc_comb : ((|c| : ℝ) : ℂ) ^ (-(k : ℂ)) * ((|c| : ℝ) : ℂ) ^ (-(2 * s)) =
          ((|c| : ℝ) : ℂ) ^ (-((k : ℂ) + 2 * s)) := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (abs_pos.mpr hc0).ne')]; congr 1; ring
      rw [hζ, mul_zpow, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Complex.ofReal_mul, Complex.ofReal_mul_cpow (sq_nonneg c), hc_zpow, hc_sq]
      linear_combination (if 0 < c then (1 : ℂ) else (-1 : ℂ) ^ k) *
        (ζ ^ (-k) * ((‖ζ‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)) * hc_comb
    simp_rw [hterm, Finset.prod_mul_distrib]
    rw [prod_ofReal_cpow Finset.univ (fun w ↦ |realEmb w (μ : F)|) (fun _ _ ↦ abs_nonneg _),
      ← Finset.abs_prod, prod_realEmb_eq_norm]

/-- Scaling `(L₁, L₂, u₀, v₀) ↦ ((μ) L₁, (μ) L₂, μ u₀, μ v₀)` in `partialEis`. -/
theorem partialEis_scale {k : ℤ} {U : Subgroup (𝓞 F)ˣ} (_hU : U.FiniteIndex)
    (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    (L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u₀ v₀ : F)
    (hU1 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F))
    (hU2 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F))
    (μ : Fˣ) (z : HilbertHalfSpace F) {s : ℂ} (_hs : 2 < 2 * s.re + (k : ℝ)) :
    ((|(Algebra.norm ℚ (μ : F) : ℝ)| : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
        partialEis k U (toPrincipalIdeal (𝓞 F) F μ * L₁) (toPrincipalIdeal (𝓞 F) F μ * L₂)
          ((μ : F) * u₀) ((μ : F) * v₀) z s =
      (∏ w : InfinitePlace F, if 0 < realEmb w (μ : F) then (1 : ℂ) else (-1 : ℂ) ^ k) *
        partialEis k U L₁ L₂ u₀ v₀ z s := by
  let _ : MulAction U (F × F) := diagUnitAction U
  classical
  have hU_in : ∀ (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x₀ : F),
      (∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * x₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F)) →
      ∀ (ε : U) (x : F), ((ε.1 : 𝓞 F) : F) * x - x₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) ↔
        x - x₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) := fun L x₀ hUx ε x ↦ by
    have hfwd : ∀ (δ : U) (y : F), y - x₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) →
        ((δ.1 : 𝓞 F) : F) * y - x₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) := fun δ y hy ↦ by
      rw [show ((δ.1 : 𝓞 F) : F) * y - x₀ =
        ((δ.1 : 𝓞 F) : F) * (y - x₀) + (((δ.1 : 𝓞 F) : F) - 1) * x₀ by ring]
      exact Submodule.add_mem _ (by simpa [Algebra.smul_def] using
        ((L : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (δ.1 : 𝓞 F) hy) (hUx δ.1 δ.2)
    refine ⟨fun h ↦ ?_, hfwd ε x⟩
    have h2 := hfwd ε⁻¹ (((ε.1 : 𝓞 F) : F) * x) h
    rwa [← mul_assoc, show (((ε⁻¹ : U).1 : 𝓞 F) : F) * ((ε.1 : 𝓞 F) : F) = 1 by
      rw [← map_mul, ← Units.val_mul]; simp, one_mul] at h2
  let Q := Quotient (MulAction.orbitRel U (F × F))
  let mulPair : Fˣ → F × F → F × F := fun c p ↦ ((c : F) * p.1, (c : F) * p.2)
  have hresp : ∀ (c : Fˣ) (p₁ p₂ : F × F), (MulAction.orbitRel U (F × F)).r p₁ p₂ →
      (MulAction.orbitRel U (F × F)).r (mulPair c p₁) (mulPair c p₂) := fun c p₁ p₂ ⟨ε, hε⟩ ↦ by
    have h1 : ((ε.1 : 𝓞 F) : F) * p₂.1 = p₁.1 := congrArg Prod.fst hε
    have h2 : ((ε.1 : 𝓞 F) : F) * p₂.2 = p₁.2 := congrArg Prod.snd hε
    exact ⟨ε, Prod.ext
      (by change ((ε.1 : 𝓞 F) : F) * ((c : F) * p₂.1) = (c : F) * p₁.1; rw [← h1]; ring)
      (by change ((ε.1 : 𝓞 F) : F) * ((c : F) * p₂.2) = (c : F) * p₁.2; rw [← h2]; ring)⟩
  let eQ : Q ≃ Q :=
    { toFun := Quotient.map (mulPair μ) (hresp μ)
      invFun := Quotient.map (mulPair μ⁻¹) (hresp μ⁻¹)
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ congrArg (Quotient.mk _) <|
        Prod.ext (by simp [mulPair]) (by simp [mulPair])
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ congrArg (Quotient.mk _) <|
        Prod.ext (by simp [mulPair]) (by simp [mulPair]) }
  have hcancel : ((|(Algebra.norm ℚ (μ : F) : ℝ)| : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
      ((|(Algebra.norm ℚ (μ : F) : ℝ)| : ℝ) : ℂ) ^ (-((k : ℂ) + 2 * s)) = 1 := by
    rw [← Complex.cpow_add _ _ (by
      rw [Complex.ofReal_ne_zero, abs_ne_zero, Rat.cast_ne_zero]
      exact (Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr μ.ne_zero),
      add_neg_cancel, Complex.cpow_zero]
  change _ * (∑' q : Q, _) = _ * (∑' q : Q, _)
  rw [← tsum_mul_left, ← tsum_mul_left, ← eQ.tsum_eq]
  refine tsum_congr fun q ↦ ?_
  obtain ⟨ε, hε⟩ : (MulAction.orbitRel U (F × F)).r (Quotient.out (eQ q)) (mulPair μ (Quotient.out q)) :=
    Quotient.exact <| (Quotient.out_eq (eQ q)).trans (congrArg eQ (Quotient.out_eq q).symm)
  have h1 : (Quotient.out (eQ q)).1 = ((ε.1 : 𝓞 F) : F) * ((μ : F) * (Quotient.out q).1) :=
    (congrArg Prod.fst hε).symm
  have h2 : (Quotient.out (eQ q)).2 = ((ε.1 : 𝓞 F) : F) * ((μ : F) * (Quotient.out q).2) :=
    (congrArg Prod.snd hε).symm
  have hU' : ∀ (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x₀ : F),
      (∀ δ ∈ U, (((δ : 𝓞 F) : F) - 1) * x₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F)) →
      ∀ δ ∈ U, (((δ : 𝓞 F) : F) - 1) * ((μ : F) * x₀) ∈
        ((toPrincipalIdeal (𝓞 F) F μ * L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) :=
    fun L x₀ hUx δ hδ ↦ by
      rw [show (((δ : 𝓞 F) : F) - 1) * ((μ : F) * x₀) = (μ : F) * ((((δ : 𝓞 F) : F) - 1) * x₀) by ring,
        mul_mem_principal_mul_iff]; exact hUx δ hδ
  have hiff : inCosetPair (toPrincipalIdeal (𝓞 F) F μ * L₁) (toPrincipalIdeal (𝓞 F) F μ * L₂)
      ((μ : F) * u₀) ((μ : F) * v₀) (Quotient.out (eQ q)) ↔
      inCosetPair L₁ L₂ u₀ v₀ (Quotient.out q) := by
    simp only [inCosetPair, h1, h2, hU_in _ _ (hU' L₁ u₀ hU1) ε, hU_in _ _ (hU' L₂ v₀ hU2) ε,
      ← mul_sub, mul_mem_principal_mul_iff]
  rw [if_congr hiff rfl rfl]
  split_ifs
  · rw [h1, h2, eisTerm_unit_smul (hUk ε.1 ε.2), eisTerm_scale]
    linear_combination (∏ w : InfinitePlace F, if 0 < realEmb w (μ : F) then (1 : ℂ) else (-1 : ℂ) ^ k) *
      eisTerm k s (Quotient.out q).1 (Quotient.out q).2 z * hcancel
  · simp

omit [NumberField.IsTotallyReal F] in
private lemma mkFracQuotScaleEquiv (μ : Fˣ) (A B A' B' : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hA' : A' = toPrincipalIdeal (𝓞 F) F μ * A) (hB' : B' = toPrincipalIdeal (𝓞 F) F μ * B) :
    ∃ e : fracQuot A B ≃ fracQuot A' B', ∀ q : fracQuot A B,
      fracQuotRep (e q) - (μ : F) * fracQuotRep q ∈ (B' : FractionalIdeal (𝓞 F)⁰ F) := by
  subst hA'; subst hB'
  have hmulA : ∀ x ∈ (A : FractionalIdeal (𝓞 F)⁰ F),
      (μ : F) * x ∈ ((toPrincipalIdeal (𝓞 F) F μ * A : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
        FractionalIdeal (𝓞 F)⁰ F) := fun x hx ↦ (mul_mem_principal_mul_iff μ A x).mpr hx
  have hmulAinv : ∀ x ∈ ((toPrincipalIdeal (𝓞 F) F μ * A : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
      FractionalIdeal (𝓞 F)⁰ F), ((μ⁻¹ : Fˣ) : F) * x ∈ (A : FractionalIdeal (𝓞 F)⁰ F) := fun x hx ↦ by
    rw [← mul_mem_principal_mul_iff μ A, ← mul_assoc, show (μ : F) * ((μ⁻¹ : Fˣ) : F) = 1 from μ.mul_inv,
      one_mul]; exact hx
  let toF : fracQuot A B → fracQuot (toPrincipalIdeal (𝓞 F) F μ * A) (toPrincipalIdeal (𝓞 F) F μ * B) :=
    Quotient.lift (fun x ↦ Submodule.Quotient.mk ⟨(μ : F) * x.1, hmulA x.1 x.2⟩)
      fun x y hxy ↦ (Submodule.Quotient.eq _).mpr <| by
        show (μ : F) * x.1 - (μ : F) * y.1 ∈
          ((toPrincipalIdeal (𝓞 F) F μ * B : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)
        rw [← mul_sub, mul_mem_principal_mul_iff]
        have h : (Submodule.Quotient.mk x : fracQuot A B) = Submodule.Quotient.mk y := Quotient.sound hxy
        rw [Submodule.Quotient.eq] at h; exact h
  let invF : fracQuot (toPrincipalIdeal (𝓞 F) F μ * A) (toPrincipalIdeal (𝓞 F) F μ * B) → fracQuot A B :=
    Quotient.lift (fun x ↦ Submodule.Quotient.mk ⟨((μ⁻¹ : Fˣ) : F) * x.1, hmulAinv x.1 x.2⟩)
      fun x y hxy ↦ (Submodule.Quotient.eq _).mpr <| by
        show ((μ⁻¹ : Fˣ) : F) * x.1 - ((μ⁻¹ : Fˣ) : F) * y.1 ∈ (B : FractionalIdeal (𝓞 F)⁰ F)
        rw [← mul_mem_principal_mul_iff μ B, mul_sub, ← mul_assoc, ← mul_assoc,
          show (μ : F) * ((μ⁻¹ : Fˣ) : F) = 1 from μ.mul_inv, one_mul, one_mul]
        have h : (Submodule.Quotient.mk x : fracQuot _ _) = Submodule.Quotient.mk y := Quotient.sound hxy
        rw [Submodule.Quotient.eq] at h; exact h
  refine ⟨⟨toF, invF, fun q ↦ Quotient.inductionOn q fun x ↦ (Submodule.Quotient.eq _).mpr <| by
      show ((μ⁻¹ : Fˣ) : F) * ((μ : F) * x.1) - x.1 ∈ (B : FractionalIdeal (𝓞 F)⁰ F)
      rw [← mul_assoc, show ((μ⁻¹ : Fˣ) : F) * (μ : F) = 1 from μ.inv_mul, one_mul, sub_self]
      exact Submodule.zero_mem _,
    fun q ↦ Quotient.inductionOn q fun x ↦ (Submodule.Quotient.eq _).mpr <| by
      show (μ : F) * (((μ⁻¹ : Fˣ) : F) * x.1) - x.1 ∈
        ((toPrincipalIdeal (𝓞 F) F μ * B : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)
      rw [← mul_assoc, show (μ : F) * ((μ⁻¹ : Fˣ) : F) = 1 from μ.mul_inv, one_mul, sub_self]
      exact Submodule.zero_mem _⟩, fun q ↦ ?_⟩
  have h1 : (Submodule.Quotient.mk (Quotient.out (toF q)) : fracQuot _ _) = toF q := Quotient.out_eq _
  have h2 : (Submodule.Quotient.mk (Quotient.out q) : fracQuot A B) = q := Quotient.out_eq _
  have hq : (Submodule.Quotient.mk (Quotient.out (toF q)) : fracQuot _ _) =
      Submodule.Quotient.mk ⟨(μ : F) * (Quotient.out q).1, hmulA _ (Quotient.out q).2⟩ :=
    h1.trans (congrArg toF h2.symm)
  rw [Submodule.Quotient.eq] at hq; exact hq

/-- Principal-ideal scaling invariance of `heckeEisClassSum` for any `μ ∈ Fˣ` and `Re(2s + k) > 2`. -/
theorem heckeEisClassSum_scale_principal (P : PolarizationData F) {k : ℤ} (_hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (cl : NarrowClassGroup F) (𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (μ : Fˣ)
    (z : HilbertHalfSpace F) {s : ℂ} (hs : 2 < 2 * s.re + (k : ℝ)) :
    ((|(Algebra.norm ℚ (μ : F) : ℝ)| : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
        heckeEisClassSum P k χ₁ χ₂ cl (toPrincipalIdeal (𝓞 F) F μ * 𝔯) z s =
      heckeEisClassSum P k χ₁ χ₂ cl 𝔯 z s := by
  classical
  let U := eisUnits (𝔫₁ * 𝔫₂) k; let 𝔯' := toPrincipalIdeal (𝓞 F) F μ * 𝔯
  let J₁ := 𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂); let J₁' := 𝔯' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)
  let I₂ := periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯
  let J₂ := periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯
  let I₂' := periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯'
  let J₂' := periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯'
  have hJ₁' : J₁' = toPrincipalIdeal (𝓞 F) F μ * J₁ := by simp only [J₁', J₁, 𝔯', mul_assoc]
  have hI₂' : I₂' = toPrincipalIdeal (𝓞 F) F μ * I₂ := by simp only [I₂', I₂, 𝔯']; ac_rfl
  have hJ₂' : J₂' = toPrincipalIdeal (𝓞 F) F μ * J₂ := by simp only [J₂', J₂, 𝔯']; ac_rfl
  have hJ₂_eq : J₂ = I₂ * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) := by
    rw [show FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) = FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂
      from Units.ext (by simp [FractionalIdeal.coe_mk0])]
    simp only [J₂, I₂]
    calc periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯
        = periodIdeal P cl * ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ * FractionalIdeal.mk0 F 𝔫₂) *
            FractionalIdeal.mk0 F 𝔫₁ * 𝔯 := by rw [inv_mul_cancel, mul_one]
      _ = _ := by ac_rfl
  have hle1 : (J₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ (𝔯 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show J₁ = 𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) from rfl, Units.val_mul, FractionalIdeal.coe_mk0]
    exact mul_le_of_le_one_right (FractionalIdeal.zero_le _) FractionalIdeal.coeIdeal_le_one
  have hle2 : (J₂ : FractionalIdeal (𝓞 F)⁰ F) ≤ (I₂ : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hJ₂_eq, Units.val_mul, FractionalIdeal.coe_mk0]
    exact mul_le_of_le_one_right (FractionalIdeal.zero_le _) FractionalIdeal.coeIdeal_le_one
  have : Finite (fracQuot 𝔯 J₁) := finite_fracQuot hle1; have : Finite (fracQuot I₂ J₂) := finite_fracQuot hle2
  have : Finite (fracQuot 𝔯' J₁') := finite_fracQuot (by
    rw [hJ₁', Units.val_mul, Units.val_mul]; exact mul_le_mul_of_nonneg_left hle1 (FractionalIdeal.zero_le _))
  have : Finite (fracQuot I₂' J₂') := finite_fracQuot (by
    rw [hJ₂', hI₂', Units.val_mul, Units.val_mul]; exact mul_le_mul_of_nonneg_left hle2 (FractionalIdeal.zero_le _))
  let : Fintype (fracQuot 𝔯 J₁) := Fintype.ofFinite _; let : Fintype (fracQuot I₂ J₂) := Fintype.ofFinite _
  let : Fintype (fracQuot 𝔯' J₁') := Fintype.ofFinite _; let : Fintype (fracQuot I₂' J₂') := Fintype.ofFinite _
  obtain ⟨e₁, he₁⟩ := mkFracQuotScaleEquiv μ 𝔯 J₁ 𝔯' J₁' rfl hJ₁'
  obtain ⟨e₂, he₂⟩ := mkFracQuotScaleEquiv μ I₂ J₂ I₂' J₂' hI₂' hJ₂'
  have hsgn_cancel :
      (∏ w : {w : InfinitePlace F // w.IsReal}, if 0 < realEmb w.1 (μ : F) then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ₁ w).val) *
      (∏ w : {w : InfinitePlace F // w.IsReal}, if 0 < realEmb w.1 (μ : F) then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ₂⁻¹ w).val) *
      (∏ w : InfinitePlace F, if 0 < realEmb w (μ : F) then (1 : ℂ) else (-1 : ℂ) ^ k) = 1 := by
    rw [← Fintype.prod_equiv (Equiv.subtypeUnivEquiv (NumberField.IsTotallyReal.isReal (K := F)))
      (fun w : {w : InfinitePlace F // w.IsReal} ↦ if 0 < realEmb w.1 (μ : F) then (1 : ℂ) else (-1 : ℂ) ^ k)
      (fun w : InfinitePlace F ↦ if 0 < realEmb w (μ : F) then (1 : ℂ) else (-1 : ℂ) ^ k) (fun _ ↦ rfl),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun w _ ↦ ?_
    split_ifs with hp
    · simp
    · rw [charSign_inv, ← pow_add, ← zpow_natCast, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      exact (even_iff_two_dvd.mpr <| (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp <| by
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hsgn w, ← two_mul]
        simp [show (2 : ZMod 2) = 0 from rfl]).neg_one_zpow
  change _ * (∑ᶠ q₁ : fracQuot 𝔯' J₁', ∑ᶠ q₂ : fracQuot I₂' J₂', _) =
    ∑ᶠ q₁ : fracQuot 𝔯 J₁, ∑ᶠ q₂ : fracQuot I₂ J₂, _
  simp_rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
  rw [← Fintype.sum_equiv e₁ _ _ (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  rw [← Fintype.sum_equiv e₂ _ _ (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  set a₀ := fracQuotRep q₁; set b₀ := fracQuotRep q₂
  set a₀' := fracQuotRep (e₁ q₁); set b₀' := fracQuotRep (e₂ q₂)
  have hU_mem : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) ∈ (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) : FractionalIdeal (𝓞 F)⁰ F) :=
    fun ε hε ↦ by
      rw [FractionalIdeal.coe_mk0]
      exact (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨(ε : 𝓞 F) - 1, hε.1, by rw [map_sub, map_one]⟩
  have hU1 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * a₀ ∈ (J₁ : FractionalIdeal (𝓞 F)⁰ F) := fun ε hε ↦ by
    rw [show J₁ = 𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) from rfl, Units.val_mul, mul_comm]
    exact FractionalIdeal.mul_mem_mul (hU_mem ε hε) (Quotient.out q₁).2
  have hU2 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * b₀ ∈ (J₂ : FractionalIdeal (𝓞 F)⁰ F) := fun ε hε ↦ by
    rw [hJ₂_eq, Units.val_mul, mul_comm]
    exact FractionalIdeal.mul_mem_mul (hU_mem ε hε) (Quotient.out q₂).2
  have hpe_shift : partialEis k U J₁' J₂' a₀' b₀' z s = partialEis k U J₁' J₂' ((μ : F) * a₀) ((μ : F) * b₀) z s := by
    unfold partialEis; refine tsum_congr fun q ↦ ?_
    have h1 : (Quotient.out q).1 - a₀' ∈ (J₁' : FractionalIdeal (𝓞 F)⁰ F) ↔
        (Quotient.out q).1 - (μ : F) * a₀ ∈ (J₁' : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show (Quotient.out q).1 - (μ : F) * a₀ = ((Quotient.out q).1 - a₀') + (a₀' - (μ : F) * a₀) by ring]
      exact (Submodule.add_mem_iff_left _ (he₁ q₁)).symm
    have h2 : (Quotient.out q).2 - b₀' ∈ (J₂' : FractionalIdeal (𝓞 F)⁰ F) ↔
        (Quotient.out q).2 - (μ : F) * b₀ ∈ (J₂' : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show (Quotient.out q).2 - (μ : F) * b₀ = ((Quotient.out q).2 - b₀') + (b₀' - (μ : F) * b₀) by ring]
      exact (Submodule.add_mem_iff_left _ (he₂ q₂)).symm
    exact if_congr (and_congr h1 h2) rfl rfl
  have hch1 : evalSignedChar χ₁ a₀' 𝔯'⁻¹ = evalSignedChar χ₁ ((μ : F) * a₀) 𝔯'⁻¹ := by
    have hle : (J₁' : FractionalIdeal (𝓞 F)⁰ F) ≤ (𝔯' * FractionalIdeal.mk0 F 𝔫₁ : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show J₁' = 𝔯' * FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂ from Units.ext (by
        simp [J₁', FractionalIdeal.coe_mk0, mul_assoc]), Units.val_mul, FractionalIdeal.coe_mk0]
      exact mul_le_of_le_one_right (FractionalIdeal.zero_le _) FractionalIdeal.coeIdeal_le_one
    rw [show a₀' = (μ : F) * a₀ + (a₀' - (μ : F) * a₀) by ring]
    exact evalSignedChar_add_mem χ₁ ((mul_mem_principal_mul_iff μ 𝔯 a₀).mpr (Quotient.out q₁).2) (hle (he₁ q₁))
  have hI₂_inv : FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹ = I₂⁻¹ := by simp only [I₂, mul_inv, inv_inv]; ac_rfl
  have hI₂'_inv : FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯'⁻¹ = I₂'⁻¹ := by simp only [I₂', mul_inv, inv_inv]; ac_rfl
  have hch2 : evalSignedChar χ₂⁻¹ (-b₀') (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯'⁻¹) =
      evalSignedChar χ₂⁻¹ (-((μ : F) * b₀)) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯'⁻¹) := by
    have hle : (J₂' : FractionalIdeal (𝓞 F)⁰ F) ≤ (I₂' * FractionalIdeal.mk0 F 𝔫₂ : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [hJ₂', hI₂', hJ₂_eq, show FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) =
        FractionalIdeal.mk0 F 𝔫₂ * FractionalIdeal.mk0 F 𝔫₁ from Units.ext (by
          simp [FractionalIdeal.coe_mk0, mul_comm]),
        show toPrincipalIdeal (𝓞 F) F μ * (I₂ * (FractionalIdeal.mk0 F 𝔫₂ * FractionalIdeal.mk0 F 𝔫₁)) =
          toPrincipalIdeal (𝓞 F) F μ * I₂ * FractionalIdeal.mk0 F 𝔫₂ * FractionalIdeal.mk0 F 𝔫₁ by ac_rfl,
        Units.val_mul, FractionalIdeal.coe_mk0]
      exact mul_le_of_le_one_right (FractionalIdeal.zero_le _) FractionalIdeal.coeIdeal_le_one
    have hmem : -((μ : F) * b₀) ∈ (I₂' : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [hI₂']; exact Submodule.neg_mem _ ((mul_mem_principal_mul_iff μ I₂ b₀).mpr (Quotient.out q₂).2)
    rw [hI₂'_inv, show -b₀' = -((μ : F) * b₀) + (-(b₀' - (μ : F) * b₀)) by ring]
    exact evalSignedChar_add_mem χ₂⁻¹ hmem (Submodule.neg_mem _ (hle (he₂ q₂)))
  rw [hpe_shift, hch1, hch2, hI₂'_inv, hI₂', hI₂_inv,
    show -((μ : F) * b₀) = (μ : F) * (-b₀) by ring,
    evalSignedChar_scale_principal χ₁ 𝔯 μ a₀, evalSignedChar_scale_principal χ₂⁻¹ I₂ μ (-b₀),
    hJ₁', hJ₂']
  have hps := partialEis_scale (eisUnits_finiteIndex (𝔫₁ * 𝔫₂) k) (fun ε hε ↦ hε.2) J₁ J₂ a₀ b₀ hU1 hU2 μ z hs
  linear_combination (evalSignedChar χ₁ a₀ 𝔯⁻¹ * evalSignedChar χ₂⁻¹ (-b₀) I₂⁻¹ *
      ((∏ w : {w : InfinitePlace F // w.IsReal}, if 0 < realEmb w.1 (μ : F) then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ₁ w).val) *
       (∏ w : {w : InfinitePlace F // w.IsReal}, if 0 < realEmb w.1 (μ : F) then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ₂⁻¹ w).val))) * hps +
    (evalSignedChar χ₁ a₀ 𝔯⁻¹ * evalSignedChar χ₂⁻¹ (-b₀) I₂⁻¹ * partialEis k U J₁ J₂ a₀ b₀ z s) * hsgn_cancel

end Lib.HilbertModularForms
