module

public import Lib.HilbertModularForms.Interface.CuspLabels
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.IwasawaAndCuspsAux
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaUnitProduct
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.AnalyticConstTerm
import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaDecomp
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Exact Cusp Constant Terms of `thetaForm D P` via Adelic Iwasawa

1. `normConstTerm_thetaForm`: `normConstTerm P (thetaWeight D) 1 (thetaForm D P) 𝒜 = 1` for every
   `𝒜 : CuspRep F`.
2. `constTermMap_thetaForm`: `constTermMap P p (thetaWeight D) 1 (thetaForm D P) g = 1` for every
   `p` and every `g ∈ GL₂(𝔸ᶠ)`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Module
  NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

open Lib.HilbertModularForms.Silliman.Theta (UPlusQuot toFUnit cosetRep norm_toFUnit
  diagEmbSL slPart toFractionalIdeal_det_K1 absNorm_toFractionalIdeal_pos
  distribHaarChar_finite_eq_inv_absNorm diagEmb_det_eq componentRep_det_eq absNorm_principal_eq)

section Cusps

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem normConstTerm_thetaForm {m p : ℕ} (D : ThetaLatticeData m p F) (P : PolarizationData F)
    (𝒜 : CuspRep F) :
    normConstTerm P (thetaWeight D) 1 (thetaForm D P) 𝒜 = 1 := by
  let g := cuspRepToGL P 𝒜
  obtain ⟨cl', ⟨γ, hγ, k, hk, hg⟩, _⟩ := exists_eq_mul_componentRep_mul P 1 g
  let diffInv : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  have hD_pos : (0 : ℝ) < FractionalIdeal.absNorm diffInv := by
    have hper := TauCeti.HilbertModular.coe_polarizationCoordinateIdeal (P.t cl')
    have hne : diffInv ≠ 0 := fun h0 ↦ Units.ne_zero (periodIdeal P cl') (by
      change (TauCeti.HilbertModular.polarizationCoordinateIdeal (P.t cl') :
        FractionalIdeal (𝓞 F)⁰ F) = 0
      dsimp only [diffInv] at h0; rw [hper, h0, mul_zero])
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr hne))
  have hper_eq : (periodIdeal P cl' : FractionalIdeal (𝓞 F)⁰ F) =
      (P.t cl' : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * diffInv := by simp [periodIdeal, diffInv]
  choose δ hδ_id hδ_tend using fun i : UPlusQuot F ↦ iwasawa_thetaFactor D P hγ hk hg i
  have hraw : rawConstTerm 1 (thetaForm D P) g =
      ((((FractionalIdeal.absNorm (P.t cl' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          ((thetaWeight D : ℝ) / 2) : ℝ) : ℂ) *
        ∏ i : UPlusQuot F,
          ((|(Algebra.norm ℚ (γ.det : F) : ℝ)|⁻¹ ^ (m / 2 : ℕ) : ℝ) : ℂ) *
            (((distribHaarChar 𝔸ᶠ[𝓞 F, F] (δ i) : ℝ)⁻¹ ^ m : ℝ) : ℂ) := by
    refine rawConstTerm_eq_of_tendsto (thetaForm_mem_ModularForms D P) ?_
    have hfun : (fun z ↦ thetaForm D P z g) = fun z ↦
        ((((FractionalIdeal.absNorm (P.t cl' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
            ((thetaWeight D : ℝ) / 2) : ℝ) : ℂ) *
          ∏ i : UPlusQuot F,
            ((|(Algebra.norm ℚ (γ.det : F) : ℝ)|⁻¹ ^ (m / 2 : ℕ) : ℝ) : ℂ) *
              thetaAdelic D (weilFinite D (diagEmbSL (slPart (toFUnit (cosetRep i)) γ))
                ((L_adelic D (P.t cl') : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1))
                (diagGLF (diagGLF (toFUnit (cosetRep i)) 1 * γ⁻¹).det 1 • z) :=
      funext fun z ↦ thetaForm_apply_decomp D P hγ hk hg z
    rw [hfun]
    have hprod : ∀ s : Finset (UPlusQuot F),
        Tendsto (fun z ↦ ∏ i ∈ s,
          ((|(Algebra.norm ℚ (γ.det : F) : ℝ)|⁻¹ ^ (m / 2 : ℕ) : ℝ) : ℂ) *
            thetaAdelic D (weilFinite D (diagEmbSL (slPart (toFUnit (cosetRep i)) γ))
              ((L_adelic D (P.t cl') : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1))
              (diagGLF (diagGLF (toFUnit (cosetRep i)) 1 * γ⁻¹).det 1 • z))
          atImInfty (𝓝 (∏ i ∈ s,
            ((|(Algebra.norm ℚ (γ.det : F) : ℝ)|⁻¹ ^ (m / 2 : ℕ) : ℝ) : ℂ) *
              (((distribHaarChar 𝔸ᶠ[𝓞 F, F] (δ i) : ℝ)⁻¹ ^ m : ℝ) : ℂ))) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact tendsto_const_nhds
      | @insert i s hi ih =>
        simp only [Finset.prod_insert hi]
        exact ((hδ_tend i).const_mul _).mul ih
    exact (hprod Finset.univ).const_mul _
  rw [normConstTerm_eq_diff_mul_adelicNormConstTerm P 1 (thetaForm D P) 𝒜]
  change ((((FractionalIdeal.absNorm diffInv : ℚ) : ℝ) ^ (-(thetaWeight D : ℝ) / 2) : ℝ) : ℂ) *
      (((((FractionalIdeal.absNorm (toFractionalIdeal (colIdele g)⁻¹ :
            FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (thetaWeight D : ℤ) *
        ((FractionalIdeal.absNorm (toFractionalIdeal g.det : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          (-(thetaWeight D : ℝ) / 2) : ℝ) : ℂ) *
        rawConstTerm 1 (thetaForm D P) g) = 1
  rw [hraw]
  have hcol_norm :
      (FractionalIdeal.absNorm (toFractionalIdeal (colIdele g)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : ℝ) =
      (FractionalIdeal.absNorm (toFractionalIdeal (colIdele g) : FractionalIdeal (𝓞 F)⁰ F) : ℝ)⁻¹ := by
    rw [map_inv, Units.val_inv_eq_inv_val]
    exact eq_inv_of_mul_eq_one_left (by
      rw [← Rat.cast_mul, ← map_mul, inv_mul_cancel₀ (Units.ne_zero _), map_one, Rat.cast_one])
  have ht_inv : FractionalIdeal.absNorm ((P.t cl' : FractionalIdeal (𝓞 F)⁰ F)⁻¹) =
      (FractionalIdeal.absNorm (P.t cl' : FractionalIdeal (𝓞 F)⁰ F))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by
      rw [← map_mul, ← Units.val_inv_eq_inv_val, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, map_one])
  have hg_det : (FractionalIdeal.absNorm (toFractionalIdeal g.det : FractionalIdeal (𝓞 F)⁰ F) : ℝ) =
      |(Algebra.norm ℚ (γ.det : F) : ℝ)| *
        (FractionalIdeal.absNorm (P.t cl' : FractionalIdeal (𝓞 F)⁰ F) : ℝ)⁻¹ *
        (FractionalIdeal.absNorm diffInv : ℝ) := by
    have hd : g.det = unitEmbedding (𝓞 F) F γ.det * P.ϖ cl' * k.det := by
      have hd1 := congrArg Matrix.GeneralLinearGroup.det hg
      simpa [map_mul, diagEmb_det_eq, componentRep_det_eq] using hd1
    have hid : (toFractionalIdeal g.det : FractionalIdeal (𝓞 F)⁰ F) =
        toPrincipalIdeal (𝓞 F) F γ.det * (periodIdeal P cl' : FractionalIdeal (𝓞 F)⁰ F) := by
      have hid1 := congrArg toFractionalIdeal hd
      simp only [map_mul, toFractionalIdeal_unitEmbedding, P.toFractionalIdeal_ϖ,
        toFractionalIdeal_det_K1 hk, mul_one] at hid1
      simpa [periodIdeal] using congrArg Units.val hid1
    rw [hid, hper_eq, mul_assoc, map_mul, map_mul]
    push_cast; rw [absNorm_principal_eq, ht_inv]; push_cast; ring
  have hδ_norm (i : UPlusQuot F) :
      (distribHaarChar 𝔸ᶠ[𝓞 F, F] (δ i) : ℝ)⁻¹ =
        (FractionalIdeal.absNorm (toFractionalIdeal (colIdele g) : FractionalIdeal (𝓞 F)⁰ F) : ℝ) *
        |(Algebra.norm ℚ (γ.det : F) : ℝ)| *
        (FractionalIdeal.absNorm (P.t cl' : FractionalIdeal (𝓞 F)⁰ F) : ℝ)⁻¹ *
        (FractionalIdeal.absNorm diffInv : ℝ) := by
    rw [distribHaarChar_finite_eq_inv_absNorm, inv_inv, hδ_id i, Units.val_mul, Units.val_mul,
      map_mul (FractionalIdeal.absNorm), map_mul (FractionalIdeal.absNorm), hper_eq,
      map_mul (FractionalIdeal.absNorm)]
    have hdi_norm : (FractionalIdeal.absNorm (toPrincipalIdeal (𝓞 F) F
          (diagGLF (toFUnit (cosetRep i)) 1 * γ⁻¹).det⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : ℝ) =
        |(Algebra.norm ℚ (γ.det : F) : ℝ)| := by
      have hd_u : (diagGLF (toFUnit (cosetRep i)) 1 * γ⁻¹).det⁻¹ =
          (toFUnit (cosetRep i))⁻¹ * γ.det := by
        rw [map_mul, map_inv, mul_inv_rev, inv_inv, mul_comm]; congr 1
        apply inv_eq_of_mul_eq_one_right; apply Units.ext
        rw [Units.val_mul, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
        simp [diagGLF]
      have hd_val : ((diagGLF (toFUnit (cosetRep i)) 1 * γ⁻¹).det⁻¹ : Fˣ).1 =
          ((toFUnit (cosetRep i) : F)⁻¹) * (γ.det : F) := by
        rw [hd_u, Units.val_mul, Units.val_inv_eq_inv_val]
      rw [absNorm_principal_eq, hd_val, map_mul, Rat.cast_mul, abs_mul, Algebra.norm_inv,
        Rat.cast_inv, abs_inv, norm_toFUnit (cosetRep i), Rat.cast_one, abs_one, inv_one, one_mul]
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, hdi_norm, ht_inv, Rat.cast_inv]; ring
  simp_rw [hδ_norm, ← Complex.ofReal_mul, Finset.prod_const, Finset.card_univ,
    ← Complex.ofReal_pow, ← mul_assoc, ← Complex.ofReal_mul]
  rw [← Complex.ofReal_one]; congr 1
  have hcol_pos := absNorm_toFractionalIdeal_pos (colIdele g)
  have hg_pos : (0 : ℝ) < |(Algebra.norm ℚ (γ.det : F) : ℝ)| :=
    abs_pos.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr γ.det.ne_zero))
  have ht_pos : (0 : ℝ) < FractionalIdeal.absNorm (P.t cl' : FractionalIdeal (𝓞 F)⁰ F) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  rw [hcol_norm, hg_det]
  obtain ⟨r, hr⟩ := D.hm_even
  have hr2 : m / 2 = r := by omega
  have hm2r : m = 2 * r := by omega
  have hkm : thetaWeight D = ↑(Fintype.card (UPlusQuot F) * (2 * r)) := by
    rw [thetaWeight, Nat.card_eq_fintype_card, hm2r]; push_cast; ring
  have hk_even : (thetaWeight D : ℝ) / 2 = ((Fintype.card (UPlusQuot F) * r : ℕ) : ℝ) := by
    rw [thetaWeight, Nat.card_eq_fintype_card, hm2r]; push_cast; ring
  simp_rw [neg_div, hk_even, hkm, hr2, hm2r]
  rw [Real.rpow_neg hD_pos.le,
    Real.rpow_neg (mul_pos (mul_pos hg_pos (inv_pos.mpr ht_pos)) hD_pos).le]
  simp_rw [Real.rpow_natCast, zpow_natCast, inv_pow, mul_pow, ← pow_mul]
  simp only [show Fintype.card (UPlusQuot F) * (2 * r) =
        r * Fintype.card (UPlusQuot F) + r * Fintype.card (UPlusQuot F) by ring,
    show 2 * r * Fintype.card (UPlusQuot F) =
        r * Fintype.card (UPlusQuot F) + r * Fintype.card (UPlusQuot F) by ring,
    show Fintype.card (UPlusQuot F) * r = r * Fintype.card (UPlusQuot F) from mul_comm _ _,
    pow_add, inv_pow]
  field_simp [hD_pos.ne', hcol_pos.ne', hg_pos.ne', ht_pos.ne']; ring

theorem constTermMap_thetaForm {m p : ℕ} (D : ThetaLatticeData m p F) (P : PolarizationData F)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    constTermMap P p (thetaWeight D) 1 (thetaForm D P) g = 1 := by
  have h1 : mkAdelicCusp (1 : (Ideal (𝓞 F))⁰) g ∈ CuspPUnram p 1 := fun v ↦ by
    have hexp : (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)).exponent v = 0 := by
      by_contra hne
      have hdvd := (Modulus.mem_support_iff _ v).mp
        ((Modulus.mem_support_iff_exponent_ne_zero _ v).mpr hne)
      exact v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd (by simpa using hdvd)))
    simp [hexp]
  simp only [constTermMap, h1, ↓reduceIte, normConstTermAdelic]
  exact normConstTerm_thetaForm D P (cuspRepOfGL P 1 g)

end Cusps

end Lib.HilbertModularForms.Silliman.ThetaGeneric
