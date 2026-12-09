module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalCyclotomic
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Complex Galois Lifts and Trace-Cyclotomic Exponential Reciprocity (`ThetaComplexGalLift`)

1. `exists_ringEquiv_complex_comp_ιK_glob` & `exists_cycloChar_coprime`: lifts any `σ : Gal(K_glob/ℚ)`
   to `σ_ℂ : ℂ ≃+* ℂ` and extracts cyclotomic exponents `c_σ, d_σ` compatible with `galCycloChar`.
2. `exp_two_pi_I_sigma`, `exp_pi_I_sigma`, `exp_pi_I_mul_cancel`: trace-denominator reciprocity.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section ComplexGaloisLift

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Lift any `σ : K ≃+* K` for a subfield `Algebra K ℂ` to `σ_ℂ : ℂ ≃+* ℂ`. -/
theorem exists_ringEquiv_complex_of_ringEquiv {K : Type*} [Field K] [Algebra K ℂ]
    (σ : K ≃+* K) :
    ∃ σ_ℂ : ℂ ≃+* ℂ,
      σ_ℂ.toRingHom.comp (algebraMap K ℂ) = (algebraMap K ℂ).comp σ.toRingHom := by
  obtain ⟨t, _, ht⟩ := exists_isTranscendenceBasis_superset (algebraicIndependent_empty (A := ℂ) (K := K))
  let A_sub : Subalgebra K ℂ := Algebra.adjoin K (Set.range ((↑) : t → ℂ))
  let e_poly : MvPolynomial t K ≃ₐ[K] A_sub := ht.1.aevalEquiv
  let L : IntermediateField K ℂ := IntermediateField.adjoin K (Set.range ((↑) : t → ℂ))
  have hA_le_L : A_sub ≤ L.toSubalgebra := by
    rw [Algebra.adjoin_le_iff]; exact IntermediateField.subset_adjoin K _
  let iAL : A_sub →+* L := (Subalgebra.inclusion hA_le_L).toRingHom
  let _ : Algebra A_sub L := iAL.toAlgebra
  have h_algMap_val (a : A_sub) : ((algebraMap A_sub L a : L) : ℂ) = (a : ℂ) := rfl
  have hfrac : IsFractionRing A_sub L := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact ((map_ne_zero_iff iAL (Subalgebra.inclusion_injective hA_le_L)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp x.2)).isUnit
    · intro z
      let liftHom : FractionRing A_sub →+* ℂ :=
        IsLocalization.lift (M := nonZeroDivisors A_sub) (g := A_sub.val.toRingHom) fun y ↦ by
          have hy : (y : A_sub) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
          exact (show ((y : A_sub) : ℂ) ≠ 0 from fun h0 ↦ hy (Subtype.ext h0)).isUnit
      let F_img : IntermediateField K ℂ :=
        { liftHom.fieldRange with
          algebraMap_mem' := fun c ↦
            ⟨algebraMap A_sub (FractionRing A_sub) ⟨algebraMap K ℂ c, A_sub.algebraMap_mem c⟩,
              by simp [liftHom]⟩ }
      have hle : L ≤ F_img := by
        rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨y, rfl⟩
        exact ⟨algebraMap A_sub (FractionRing A_sub)
          ⟨y.1, Algebra.subset_adjoin (Set.mem_range_self y)⟩, by simp [liftHom]⟩
      obtain ⟨q, hq⟩ := hle z.2
      obtain ⟨⟨a', ⟨b', hb'⟩⟩, hq'⟩ := IsLocalization.surj (nonZeroDivisors A_sub) q
      refine ⟨(a', ⟨b', hb'⟩), Subtype.ext ?_⟩
      have h1 := congrArg liftHom hq'
      simp only [map_mul, liftHom, IsLocalization.lift_eq, Subalgebra.coe_val,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
      change (z : ℂ) * (b' : ℂ) = (a' : ℂ); rw [← hq]; exact h1
    · intro x y hxy; exact ⟨1, by simpa using Subalgebra.inclusion_injective hA_le_L hxy⟩
  have hL_alg : Algebra.IsAlgebraic L ℂ := ht.isAlgebraic_field
  have : IsAlgClosure L ℂ := ⟨inferInstance, hL_alg⟩
  let e_mv : MvPolynomial t K ≃+* MvPolynomial t K := MvPolynomial.mapEquiv t σ
  let e_A : A_sub ≃+* A_sub := (e_poly.toRingEquiv.symm.trans e_mv).trans e_poly.toRingEquiv
  let e_L : L ≃+* L := IsLocalization.ringEquivOfRingEquiv (M := nonZeroDivisors A_sub)
    (T := nonZeroDivisors A_sub) L L e_A (by
      ext y; simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
      exact ⟨fun ⟨a, ha, hay⟩ ↦ by subst hay; exact (map_ne_zero_iff e_A e_A.injective).mpr ha,
        fun hy ↦ ⟨e_A.symm y, (map_ne_zero_iff e_A.symm e_A.symm.injective).mpr hy, e_A.apply_symm_apply y⟩⟩)
  let σ_ℂ : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ e_L
  refine ⟨σ_ℂ, RingHom.ext fun x ↦ ?_⟩
  have hσ_L (z : L) : σ_ℂ (z : ℂ) = (e_L z : ℂ) := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e_L z
  have hσ_A (a : A_sub) : σ_ℂ (a : ℂ) = (e_A a : ℂ) := by
    have h1 := hσ_L (algebraMap A_sub L a)
    have h2 : e_L (algebraMap A_sub L a) = algebraMap A_sub L (e_A a) :=
      IsLocalization.ringEquivOfRingEquiv_eq _ a
    rw [h_algMap_val, h2, h_algMap_val] at h1; exact h1
  let a0 : A_sub := algebraMap K A_sub x
  have ha0 : e_A a0 = algebraMap K A_sub (σ x) := by
    have hpa : e_poly.symm a0 = MvPolynomial.C x := by
      apply e_poly.injective; rw [e_poly.apply_symm_apply]
      apply Subtype.ext; change (algebraMap K ℂ x : ℂ) = MvPolynomial.aeval ((↑) : t → ℂ) (MvPolynomial.C x)
      simp
    change e_poly (e_mv (e_poly.symm a0)) = _
    rw [hpa]
    apply Subtype.ext
    change MvPolynomial.aeval ((↑) : t → ℂ) (e_mv (MvPolynomial.C x)) = algebraMap K ℂ (σ x)
    simp [e_mv]
  have h1 := hσ_A a0
  rw [ha0] at h1
  exact h1

/-- Lift any `σ : Gal(K_glob P 𝔫 / ℚ)` to a ring automorphism `σ_ℂ : ℂ ≃+* ℂ` compatible with
`ιK_glob P 𝔫`. -/
theorem exists_ringEquiv_complex_comp_ιK_glob (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (σ : Gal(K_glob P 𝔫 / ℚ)) :
    ∃ σ_ℂ : ℂ ≃+* ℂ, σ_ℂ.toRingHom.comp (ιK_glob P 𝔫) = (ιK_glob P 𝔫).comp σ.toRingHom := by
  let _ : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  exact exists_ringEquiv_complex_of_ringEquiv σ.toRingEquiv

/-- Extract `c_σ, d_σ : ℕ` for any `σ_ℂ : ℂ ≃+* ℂ` compatible with `σ : Gal(K_glob P 𝔫 / ℚ)`
and any positive multiple `D` of `m_glob P 𝔫`. -/
theorem exists_cycloChar_coprime {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {σ_ℂ : ℂ ≃+* ℂ} {σ : Gal(K_glob P 𝔫 / ℚ)}
    (hcompat : σ_ℂ.toRingHom.comp (ιK_glob P 𝔫) = (ιK_glob P 𝔫).comp σ.toRingHom)
    {D : ℕ} (hD : 0 < D) (hmD : m_glob P 𝔫 ∣ D) :
    ∃ c_σ d_σ : ℕ, 0 < c_σ ∧ Nat.Coprime c_σ D ∧ (c_σ * d_σ) % D = 1 % D ∧
      σ_ℂ (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) ^ c_σ ∧
      ∀ cl : NarrowClassGroup F,
        c_σ ≡ galCycloChar (ep_fn P 𝔫 cl) (resGal P 𝔫 cl σ) [MOD m_ext (ep_fn P 𝔫 cl)] := by
  have : NeZero D := ⟨hD.ne'⟩
  let ζD : ℂ := Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))
  have hζD : IsPrimitiveRoot ζD D := Complex.isPrimitiveRoot_exp D hD.ne'
  have hpow : σ_ℂ ζD ^ D = 1 := by
    rw [← map_pow, hζD.pow_eq_one, map_one]
  obtain ⟨c₀, -, hc₀⟩ := hζD.eq_pow_of_pow_eq_one hpow
  have hcop₀ : Nat.Coprime c₀ D := by
    have hprim : IsPrimitiveRoot (σ_ℂ ζD) D := hζD.map_of_injective σ_ℂ.injective
    rw [← hc₀] at hprim
    exact (hζD.pow_iff_coprime hD c₀).mp hprim
  let c_σ : ℕ := if c₀ = 0 then D + 1 else c₀
  have hc_pos : 0 < c_σ := by dsimp [c_σ]; split_ifs with h <;> omega
  have hcop : Nat.Coprime c_σ D := by
    dsimp only [c_σ]; split_ifs with h
    · have : D = 1 := by simpa [h] using hcop₀
      simp [this]
    · exact hcop₀
  have hζσ : σ_ℂ ζD = ζD ^ c_σ := by
    dsimp only [c_σ]; split_ifs with h
    · have hD1 : D = 1 := by simpa [h] using hcop₀
      have h1 : ζD = 1 := by simpa [hD1] using hζD.pow_eq_one
      rw [← hc₀, h, pow_zero, h1, one_pow]
    · exact hc₀.symm
  let d_σ : ℕ := ((ZMod.unitOfCoprime c_σ hcop)⁻¹ : (ZMod D)ˣ).val.val
  have hmod1 : (c_σ * d_σ) % D = 1 % D := by
    have hz : ((c_σ * d_σ : ℕ) : ZMod D) = ((1 : ℕ) : ZMod D) := by
      push_cast; simp [d_σ]
    exact (ZMod.natCast_eq_natCast_iff (c_σ * d_σ) 1 D).mp hz
  refine ⟨c_σ, d_σ, hc_pos, hcop, hmod1, hζσ, fun cl ↦ ?_⟩
  let ep := ep_fn P 𝔫 cl
  let : Fintype (NarrowClassGroup F) := Fintype.ofFinite (NarrowClassGroup F)
  have hm_div : m_ext ep ∣ D :=
    dvd_trans (Finset.dvd_prod_of_mem (fun x ↦ m_ext (ep_fn P 𝔫 x)) (Finset.mem_univ cl)) hmD
  obtain ⟨q, hq⟩ := hm_div
  let : NeZero (m_ext ep) := ⟨m_ext_ne_zero ep⟩
  have : NeZero ((m_ext ep : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (m_ext_ne_zero ep)⟩
  have : IsCyclotomicExtension {m_ext ep} ℚ (K_ext ep) :=
    CyclotomicField.isCyclotomicExtension (m_ext ep) ℚ
  obtain ⟨ζ_ext, hζ_ext⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (K_ext ep)
    (Set.mem_singleton (m_ext ep)) (m_ext_ne_zero ep)
  have hζC : IsPrimitiveRoot (ιK_ext ep ζ_ext) (m_ext ep) :=
    hζ_ext.map_of_injective (ιK_ext ep).injective
  have hζ_pow : ιK_ext ep ζ_ext ^ m_ext ep = 1 := hζC.pow_eq_one
  have hζD_m : IsPrimitiveRoot (ζD ^ q) (m_ext ep) :=
    hζD.pow hD (hq.trans (mul_comm _ _))
  obtain ⟨u, _, hu_eq⟩ := hζD_m.eq_pow_of_pow_eq_one hζ_pow
  have hact1 : σ_ℂ (ιK_ext ep ζ_ext) = (ιK_ext ep ζ_ext) ^ c_σ := by
    rw [← hu_eq, map_pow, map_pow, hζσ]; ring
  have hm_pos : 0 < m_ext ep := Nat.pos_of_ne_zero (m_ext_ne_zero ep)
  let ζO : O_ext ep := ⟨ζ_ext, IsIntegral.of_pow hm_pos (by rw [hζ_ext.pow_eq_one]; exact isIntegral_one)⟩
  let uO : (O_ext ep)ˣ :=
    ⟨ζO, ζO ^ (m_ext ep - 1),
     Subtype.ext (by
       change ζ_ext * ζ_ext ^ (m_ext ep - 1) = 1
       rw [← pow_succ', Nat.sub_add_cancel hm_pos, hζ_ext.pow_eq_one]),
     Subtype.ext (by
       change ζ_ext ^ (m_ext ep - 1) * ζ_ext = 1
       rw [← pow_succ, Nat.sub_add_cancel hm_pos, hζ_ext.pow_eq_one])⟩
  have huO_pow : uO ^ m_ext ep = 1 := Units.ext (Subtype.ext hζ_ext.pow_eq_one)
  have hgal_ζ : (resGal P 𝔫 cl σ) ζ_ext = ζ_ext ^ galCycloChar ep (resGal P 𝔫 cl σ) := by
    have hpowO := galCycloChar_pow ep (resGal P 𝔫 cl σ) (dvd_refl (m_ext ep)) huO_pow
    have hc := congrArg (fun x : O_ext ep ↦ (x : K_ext ep)) hpowO
    change (resGal P 𝔫 cl σ) ζ_ext = (ζO ^ galCycloChar ep (resGal P 𝔫 cl σ) : O_ext ep).1 at hc
    rwa [show (ζO ^ galCycloChar ep (resGal P 𝔫 cl σ) : O_ext ep).1 =
      ζ_ext ^ galCycloChar ep (resGal P 𝔫 cl σ) from
        map_pow (algebraMap (O_ext ep) (K_ext ep)) ζO _] at hc
  have hact2 : σ_ℂ (ιK_ext ep ζ_ext) = (ιK_ext ep ζ_ext) ^ galCycloChar ep (resGal P 𝔫 cl σ) := by
    have hcomp := congrFun (congrArg DFunLike.coe hcompat) (jK P 𝔫 cl ζ_ext)
    change σ_ℂ (ιK_glob P 𝔫 (jK P 𝔫 cl ζ_ext)) = ιK_glob P 𝔫 (σ (jK P 𝔫 cl ζ_ext)) at hcomp
    rw [ιK_glob_jK, ← jK_resGal, ιK_glob_jK] at hcomp
    rw [hcomp, hgal_ζ, map_pow]
  have heq_pow : ιK_ext ep ζ_ext ^ c_σ = ιK_ext ep ζ_ext ^ galCycloChar ep (resGal P 𝔫 cl σ) :=
    hact1.symm.trans hact2
  have hζne : ιK_ext ep ζ_ext ≠ 0 := hζC.ne_zero (m_ext_ne_zero ep)
  rcases le_total c_σ (galCycloChar ep (resGal P 𝔫 cl σ)) with hle | hle
  · have hd : ιK_ext ep ζ_ext ^ (galCycloChar ep (resGal P 𝔫 cl σ) - c_σ) = 1 :=
      mul_left_cancel₀ (pow_ne_zero c_σ hζne)
        (by rw [← pow_add, Nat.add_sub_of_le hle, mul_one]; exact heq_pow.symm)
    exact (Nat.modEq_iff_dvd' hle).mpr ((hζC.pow_eq_one_iff_dvd _).mp hd)
  · have hd : ιK_ext ep ζ_ext ^ (c_σ - galCycloChar ep (resGal P 𝔫 cl σ)) = 1 :=
      mul_left_cancel₀ (pow_ne_zero (galCycloChar ep (resGal P 𝔫 cl σ)) hζne)
        (by rw [← pow_add, Nat.add_sub_of_le hle, mul_one]; exact heq_pow)
    exact ((Nat.modEq_iff_dvd' hle).mpr ((hζC.pow_eq_one_iff_dvd _).mp hd)).symm

end ComplexGaloisLift

section TraceExponentialReciprocity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma rat_num_of_mem_dual {x : F}
    (hx : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    ((Algebra.trace ℚ F x).num : ℚ) = Algebra.trace ℚ F x := by
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hx 1
    (FractionalIdeal.one_mem_one _)
  rw [← (by simpa [Algebra.traceForm_apply] using hk : (k : ℚ) = Algebra.trace ℚ F x),
    Rat.num_intCast]

lemma exp_two_pi_I_sigma {σ_ℂ : ℂ ≃+* ℂ} {D c_σ : ℕ} (hD : 0 < D)
    (hζσ : σ_ℂ (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) ^ c_σ)
    {x : F} (hx : (D : F) * x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    σ_ℂ (Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w x : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w ((c_σ : F) * x) : ℂ)) := by
  let k : ℤ := (Algebra.trace ℚ F ((D : F) * x)).num
  have htr_D : (k : ℚ) = (D : ℚ) * Algebra.trace ℚ F x := by
    rw [rat_num_of_mem_dual hx, show (D : F) * x = (D : ℚ) • x by rw [Rat.smul_def]; simp,
      map_smul, smul_eq_mul]
  have hDC : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hsum_eq : 2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w x : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I / (D : ℂ)) := by
    have htr_R : ((k : ℤ) : ℝ) = (D : ℝ) * Algebra.trace ℚ F x := by exact_mod_cast htr_D
    rw [← sum_realEmb_eq_trace] at htr_R
    have hkC := congrArg Complex.ofReal htr_R
    simp only [Complex.ofReal_intCast, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum] at hkC
    rw [hkC]; field_simp [hDC]
  have hsum_c : 2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w ((c_σ : F) * x) : ℂ) =
      ((c_σ : ℤ) * k : ℤ) * (2 * Real.pi * Complex.I / (D : ℂ)) := by
    have hs : ∑ w : InfinitePlace F, (realEmb w ((c_σ : F) * x) : ℂ) =
        (c_σ : ℂ) * ∑ w : InfinitePlace F, (realEmb w x : ℂ) := by
      simp_rw [map_mul, map_natCast, Complex.ofReal_mul, Complex.ofReal_natCast, ← Finset.mul_sum]
    rw [hs]; push_cast; linear_combination (c_σ : ℂ) * hsum_eq
  let u : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) (Complex.exp_ne_zero _)
  have h1 : Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w x : ℂ)) =
      ((u ^ k : ℂˣ) : ℂ) := by
    rw [hsum_eq, Complex.exp_intCast_mul, Units.val_zpow_eq_zpow_val]; rfl
  have h2 : Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w ((c_σ : F) * x) : ℂ)) =
      ((u ^ ((c_σ : ℤ) * k) : ℂˣ) : ℂ) := by
    rw [hsum_c, Complex.exp_intCast_mul, Units.val_zpow_eq_zpow_val]; rfl
  rw [h1, h2]
  have huσ : Units.map σ_ℂ.toMonoidHom u = u ^ (c_σ : ℤ) := Units.ext <| by
    simpa [u, zpow_natCast] using hζσ
  change σ_ℂ.toMonoidHom ((u ^ k : ℂˣ) : ℂ) = _
  rw [← Units.coe_map, map_zpow, huσ, ← zpow_mul, mul_comm (c_σ : ℤ) k]

lemma exp_pi_I_sigma {σ_ℂ : ℂ ≃+* ℂ} {D c_σ : ℕ} (hD : 0 < D) (hEven : Even D)
    (hζσ : σ_ℂ (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) ^ c_σ)
    {x : F} (hx : ((D / 2 : ℕ) : F) * x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    σ_ℂ (Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w x : ℂ))) =
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w ((c_σ : F) * x) : ℂ)) := by
  have hD2 : (D : F) * (x / 2) = ((D / 2 : ℕ) : F) * x := by
    have : (D : F) = 2 * ((D / 2 : ℕ) : F) := by
      exact_mod_cast (show D = 2 * (D / 2) by obtain ⟨m, hm⟩ := hEven; omega)
    rw [this]; ring
  have h1 := exp_two_pi_I_sigma hD hζσ (x := x / 2) (hD2 ▸ hx)
  have heq1 : 2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w (x / 2) : ℂ) =
      Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w x : ℂ) := by
    simp only [map_div₀, map_ofNat, Complex.ofReal_div, Complex.ofReal_ofNat, ← Finset.sum_div]; ring
  have heq2 : 2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w ((c_σ : F) * (x / 2)) : ℂ) =
      Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w ((c_σ : F) * x) : ℂ) := by
    rw [show (c_σ : F) * (x / 2) = ((c_σ : F) * x) / 2 by ring]
    simp only [map_div₀, map_ofNat, Complex.ofReal_div, Complex.ofReal_ofNat, ← Finset.sum_div]; ring
  rwa [heq1, heq2] at h1

lemma exp_pi_I_mul_cancel {D c_σ d_σ : ℕ} (hD : 0 < D) (hEven : Even D)
    (hmod : (c_σ * d_σ) % D = 1 % D)
    {x : F} (hx : ((D / 2 : ℕ) : F) * x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w ((c_σ : F) * ((d_σ : F) * x)) : ℂ)) =
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w x : ℂ)) := by
  have h1le : 1 ≤ c_σ * d_σ := by
    by_contra h0; simp only [not_le, Nat.lt_one_iff] at h0
    rw [h0, Nat.zero_mod] at hmod
    obtain ⟨m, hm⟩ := hEven
    have h1 : 1 % D = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1] at hmod; omega
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' h1le).mp hmod.symm
  have hcd : (c_σ : ℤ) * (d_σ : ℤ) = 1 + (D : ℤ) * (q : ℤ) := by exact_mod_cast (show c_σ * d_σ = 1 + D * q by omega)
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hx 1
    (FractionalIdeal.one_mem_one _)
  have htr : (k : ℚ) = ((D / 2 : ℕ) : ℚ) * Algebra.trace ℚ F x := by
    have h1 := (by simpa [Algebra.traceForm_apply] using hk : (k : ℚ) = Algebra.trace ℚ F (((D / 2 : ℕ) : F) * x))
    rwa [show ((D / 2 : ℕ) : F) * x = ((D / 2 : ℕ) : ℚ) • x by rw [Rat.smul_def]; simp,
      map_smul, smul_eq_mul] at h1
  have hDeven : D = 2 * (D / 2) := by obtain ⟨m, hm⟩ := hEven; omega
  have hdiff : Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w ((c_σ : F) * ((d_σ : F) * x)) : ℂ) =
      Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w x : ℂ) +
        (((q : ℤ) * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hsum_tr : (∑ w : InfinitePlace F, (realEmb w x : ℂ)) = (Algebra.trace ℚ F x : ℂ) := by
      rw [← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum]
    have hcdF : ((c_σ : F) * ((d_σ : F) * x)) = ((c_σ * d_σ : ℕ) : F) * x := by push_cast; ring
    have hcd_nat : c_σ * d_σ = 1 + 2 * q * (D / 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel h1le, hq, hDeven]
      ring
    have hcd2 : ((c_σ * d_σ : ℕ) : F) = 1 + 2 * (q : F) * ((D / 2 : ℕ) : F) := by
      push_cast [hcd_nat]; ring
    rw [hcdF, hcd2]; simp only [add_mul, one_mul, map_add, map_mul, map_ofNat,
      map_natCast, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_tr]
    have htrC : ((D / 2 : ℕ) : ℂ) * (Algebra.trace ℚ F x : ℂ) = (k : ℂ) := by exact_mod_cast htr.symm
    push_cast; linear_combination (Real.pi * Complex.I * 2 * (q : ℂ)) * htrC
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end TraceExponentialReciprocity

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
