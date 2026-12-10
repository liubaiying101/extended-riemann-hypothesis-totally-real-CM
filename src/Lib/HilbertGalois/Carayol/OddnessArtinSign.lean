module

public import Lib.BrumerStark.Galois.DetCyclotomic
public import Lib.ClassField.Local.ArtinMap
public import Lib.GaloisRep.Main.LocalConditions
public import Lib.HilbertGalois.Carayol.ExistsCarayolPEL
public import Lib.HilbertGalois.Interface.CarayolShimura
public import Lib.HilbertGalois.Rational.GlueDvrHelpers
public import Lib.HilbertModularForms.Analytic.Forms
public import TauCeti.FieldTheory.IsSepClosed
import Lib.BrumerStark.Galois.ArtinRecipChar
import Lib.ClassField.Global.AlbertBrauerHasseNoether
import Lib.ClassField.Global.ArtinMap
import Lib.ClassField.Global.ArtinReciprocity
import Lib.ClassField.Global.Chebotarev
import Lib.ClassField.Places.DecompositionCompletion
import Lib.ClassField.Places.LocalFields
import Lib.General.NumberTheory.CoefficientRings
import Lib.PadicComparison.Descent.TestCategory
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Oddness `det(R c) = -1` via Hilbert automorphy and `F(√(-x))` Artin reciprocity (`W3c_Existence`, part 3)

Proves `det(R c) = -1` for every complex conjugation `c : Gal(New.Ω/F)` (`New.IsComplexConj c`),
for ALL primes `ℓ` (including `ℓ = 2`), all totally real `F` with `[F : ℚ] ≥ 2`, and all odd
weights `k ≥ 3`:
1. Constructs `x ∈ Fˣ` negative at a single real place `w₀`, positive at all `w ≠ w₀`, and
   `≡ 1 (mod m)` at all `v ∣ m`.
2. Evaluates `automorphyFactor k (diagGLF x x)` to `(-1)^k = -1`, forcing
   `ψ (rayClassMk (narrowRayModulus 𝔫) I_x) = -1` from `f ∈ CuspFormsChar k 𝔫 ψ_ℂ` (`f ≠ 0`).
3. Twists `det R` by `ε_ℓ^{-(k-1)}` to a continuous finite-order character `χ_ψ`.
4. Uses the quadratic field `K' = F(√(-x))` (whose only real places lie over `w₀`, with
   `Norm_{K'/F}(√(-x)) = x`) and `New.abelianLift_artinMap_principalIdele_eq_one` to rule out
   `χ_ψ c₀ = 1`, proving `(R c₀).val.det = -1` unconditionally.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix Polynomial
  Lib.HilbertModularForms Lib.HilbertGalois.Rational TauCeti.GlobalNumberFields
open scoped NumberField nonZeroDivisors Matrix

namespace Lib.HilbertGalois.Carayol

section OddnessProof

private lemma exists_infinitePlace_ne {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (hdeg : 2 ≤ Module.finrank ℚ F) (w₀ : InfinitePlace F) : ∃ w : InfinitePlace F, w ≠ w₀ := by
  have hcard : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
    rw [IsTotallyReal.finrank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
  exact Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card (InfinitePlace F)) w₀

private lemma val_nat_lt_one_of_mem {F : Type} [Field F] [NumberField F] (v : New.FinPlace F) {n : ℕ} (hn : (n : 𝓞 F) ∈ v.asIdeal) : Valued.v ((n : ℕ) : New.LocField v) < 1 := by
  rw [show ((n : ℕ) : New.LocField v) = algebraMap F (New.LocField v) (algebraMap (𝓞 F) F n) by simp, New.v_algebraMap_eq_intValuation]; exact (intValuation_lt_one_iff_mem v _).mpr hn

private lemma val_nat_le_exp_neg_one_of_mem {F : Type} [Field F] [NumberField F] (v : New.FinPlace F) {n : ℕ} (hn : (n : 𝓞 F) ∈ v.asIdeal) :
    Valued.v ((n : ℕ) : New.LocField v) ≤ WithZero.exp (-1 : ℤ) := by
  have hlt := val_nat_lt_one_of_mem v hn; by_cases h0 : Valued.v ((n : ℕ) : New.LocField v) = 0
  · rw [h0]; exact zero_le
  · rcases WithZero.ne_zero_iff_exists.mp h0 with ⟨k, hk⟩; have hk' : WithZero.exp k.toAdd = Valued.v ((n : ℕ) : New.LocField v) := hk
    rw [← hk'] at hlt ⊢; rw [WithZero.exp_le_exp]; have : k.toAdd < 0 := (by simpa [← WithZero.exp_zero, WithZero.exp_lt_exp] using hlt); omega

private lemma val_nat_le_one {F : Type} [Field F] [NumberField F] (v : New.FinPlace F) (n : ℕ) : Valued.v ((n : ℕ) : New.LocField v) ≤ 1 := by
  rw [show ((n : ℕ) : New.LocField v) = algebraMap F (New.LocField v) (algebraMap (𝓞 F) F n) by simp, New.v_algebraMap_eq_intValuation]; exact intValuation_le_one v _

/-- Every totally real number field `F ⊆ New.Ω` admits a complex conjugation `c : Gal(New.Ω/F)`
satisfying `New.IsComplexConj c` and `c ^ 2 = 1`. -/
theorem exists_complexConj_of_isTotallyReal {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Algebra F New.Ω] :
    ∃ c : Gal(New.Ω/F), New.IsComplexConj c ∧ c ^ 2 = 1 := by
  obtain ⟨c, hc⟩ := New.exists_isComplexConj Gal(New.Ω/F) (IsTotallyReal.isReal (InfinitePlace.mk (Classical.arbitrary (F →+* ℂ))))
  exact ⟨c, hc, by rw [sq, hc.mul_self]⟩

/-- For any totally real `F` with `[F : ℚ] ≥ 2`, real place `w₀`, and positive integer `m > 0`,
there exists `x : Fˣ` strictly negative at `w₀`, strictly positive at all `w ≠ w₀`, and locally
congruent to `1` modulo `m` at every finite place dividing `m`. -/
theorem exists_elem_neg_at_single_place_congr_one {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (hdeg : 2 ≤ Module.finrank ℚ F)
    (w₀ : InfinitePlace F) {m : ℕ} (hm : 0 < m) :
    ∃ x : Fˣ, realEmb w₀ x.val < 0 ∧ (∀ w : InfinitePlace F, w ≠ w₀ → 0 < realEmb w x.val) ∧
      (∀ v : New.FinPlace F, (m : 𝓞 F) ∈ v.asIdeal → Valued.v (algebraMap F (New.LocField v) (x.val - 1)) ≤ Valued.v (m : New.LocField v)) := by
  let _ : Algebra F New.Ω := (IsAlgClosed.lift (M := New.Ω) : F →ₐ[ℚ] New.Ω).toRingHom.toAlgebra
  obtain ⟨u, hu0, hu_gt⟩ := exists_real_approx_at_place w₀ (1 / Real.sqrt 4) (Real.sqrt (2 * m)) (by positivity)
  obtain ⟨w₁, hw₁⟩ := exists_infinitePlace_ne hdeg w₀
  have hu_ne : u ≠ 0 := fun h ↦ by have := lt_of_le_of_lt (Real.sqrt_nonneg _) (hu_gt w₁ hw₁); simp [h] at this
  obtain ⟨a, b, hb_mem, hq⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (u ^ 2)⁻¹
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem; have hb_emb (w : InfinitePlace F) : realEmb w (b : F) ≠ 0 := (map_ne_zero_iff _ (realEmb w).injective).mpr (by simpa using hb0)
  obtain ⟨N, hN⟩ := exists_nat_gt ((realEmb w₀ (b : F)) ^ 2)⁻¹; have hN_pos : 0 < (N : ℝ) := lt_trans (inv_pos.mpr (sq_pos_of_ne_zero (hb_emb w₀))) hN
  let α : 𝓞 F := (N : 𝓞 F) * a * b; let d : 𝓞 F := (N : 𝓞 F) * b ^ 2
  have hαd : (α : F) / (d : F) = (u ^ 2)⁻¹ := by
    rw [show (α : F) = (N : F) * a * b by simp [α], show (d : F) = (N : F) * (b : F) ^ 2 by simp [d], ← hq]; field_simp [Nat.cast_ne_zero.mpr (by exact_mod_cast hN_pos.ne' : N ≠ 0), (by simpa using hb0 : (b : F) ≠ 0)]
  have hd_pos (w : InfinitePlace F) : 0 < realEmb w (d : F) := by rw [show realEmb w (d : F) = (N : ℝ) * (realEmb w (b : F)) ^ 2 by simp [d]]; exact mul_pos hN_pos (sq_pos_of_ne_zero (hb_emb w))
  have hd_ge : 1 ≤ realEmb w₀ (d : F) := by have h1 := (inv_lt_iff_one_lt_mul₀ (sq_pos_of_ne_zero (hb_emb w₀))).mp hN; rw [show realEmb w₀ (d : F) = (N : ℝ) * (realEmb w₀ (b : F)) ^ 2 by simp [d]]; linarith
  let x_val : F := 1 - (m : F) * (α : F) / (1 + (m : F) * (d : F))
  have hden_pos (w : InfinitePlace F) : 0 < 1 + (m : ℝ) * realEmb w (d : F) := by have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; linarith [mul_pos this (hd_pos w)]
  have hα_rel (w : InfinitePlace F) : realEmb w (α : F) = realEmb w (d : F) / (realEmb w u) ^ 2 := by
    have huw : realEmb w u ≠ 0 := (map_ne_zero_iff _ (realEmb w).injective).mpr hu_ne; have h1 := congrArg (realEmb w) hαd; simp only [map_div₀, map_inv₀, map_pow] at h1; field_simp [(hd_pos w).ne', pow_ne_zero 2 huw] at h1 ⊢; linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx_w0 : realEmb w₀ x_val < 0 := by
    have huw0 : realEmb w₀ u ≠ 0 := (map_ne_zero_iff _ (realEmb w₀).injective).mpr hu_ne
    have hsq_lt : (realEmb w₀ u) ^ 2 < 1 / 4 := by rw [show (1 / 4 : ℝ) = (1 / Real.sqrt 4 : ℝ) ^ 2 by norm_num, ← sq_abs (realEmb w₀ u)]; exact sq_lt_sq' (by linarith [abs_nonneg (realEmb w₀ u)]) hu0
    have hfrac_ge : (1 / 2 : ℝ) ≤ (m : ℝ) * realEmb w₀ (d : F) / (1 + (m : ℝ) * realEmb w₀ (d : F)) := by rw [le_div_iff₀ (hden_pos w₀)]; nlinarith
    have hterm_gt : (1 : ℝ) < (m : ℝ) * realEmb w₀ (α : F) / (1 + (m : ℝ) * realEmb w₀ (d : F)) := by
      rw [hα_rel w₀, show (m : ℝ) * (realEmb w₀ (d : F) / (realEmb w₀ u) ^ 2) / (1 + (m : ℝ) * realEmb w₀ (d : F)) = ((m : ℝ) * realEmb w₀ (d : F) / (1 + (m : ℝ) * realEmb w₀ (d : F))) / (realEmb w₀ u) ^ 2 by ring, one_lt_div (sq_pos_of_ne_zero huw0)]; linarith
    simp only [x_val, map_sub, map_one, map_div₀, map_mul, map_add, map_natCast]; linarith
  have hx_pos (w : InfinitePlace F) (hw : w ≠ w₀) : 0 < realEmb w x_val := by
    have hsq_gt : 2 * (m : ℝ) < (realEmb w u) ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * (m : ℝ)), abs_nonneg (realEmb w u), sq_abs (realEmb w u), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * m), hu_gt w hw]
    have hfrac_lt : (m : ℝ) * realEmb w (d : F) / (1 + (m : ℝ) * realEmb w (d : F)) < 1 := by rw [div_lt_one (hden_pos w)]; linarith [mul_pos (Nat.cast_pos.mpr hm) (hd_pos w)]
    have hterm_lt : (m : ℝ) * realEmb w (α : F) / (1 + (m : ℝ) * realEmb w (d : F)) < 1 := by
      rw [hα_rel w, show (m : ℝ) * (realEmb w (d : F) / (realEmb w u) ^ 2) / (1 + (m : ℝ) * realEmb w (d : F)) = ((m : ℝ) * realEmb w (d : F) / (1 + (m : ℝ) * realEmb w (d : F))) / (realEmb w u) ^ 2 by ring, div_lt_one (by linarith)]; linarith
    simp only [x_val, map_sub, map_one, map_div₀, map_mul, map_add, map_natCast]; linarith
  refine ⟨Units.mk0 x_val (fun h ↦ by simp [h] at hx_w0), hx_w0, hx_pos, fun v hv ↦ ?_⟩; let φ : F →+* New.LocField v := algebraMap F (New.LocField v)
  have hα_le : Valued.v (φ (α : F)) ≤ 1 := by rw [New.v_algebraMap_eq_intValuation]; exact intValuation_le_one v α
  have hd_le : Valued.v (φ (d : F)) ≤ 1 := by rw [New.v_algebraMap_eq_intValuation]; exact intValuation_le_one v d
  have hmd_lt : Valued.v (φ ((m : F) * (d : F))) < Valued.v (1 : New.LocField v) := by simp only [map_mul, map_natCast, map_one]; exact (mul_le_mul_of_nonneg_left hd_le zero_le).trans_lt (by simpa using val_nat_lt_one_of_mem v hv)
  have hden_v : Valued.v (φ (1 + (m : F) * (d : F))) = 1 := by rw [map_add, map_one]; exact (Valuation.map_add_eq_of_lt_left Valued.v hmd_lt).trans (map_one _)
  change Valued.v (φ ((Units.mk0 x_val _ : F) - 1)) ≤ Valued.v (m : New.LocField v)
  rw [Units.val_mk0, show x_val - 1 = -((m : F) * α) / (1 + (m : F) * d) by simp only [x_val]; ring, map_div₀, map_neg, Valuation.map_div, Valuation.map_neg, hden_v, div_one, map_mul, map_natCast, Valuation.map_mul]; exact mul_le_of_le_one_right zero_le hα_le

/-- On a scalar matrix `diagGLF x x` (`x : Fˣ`), the weight-`k` automorphy factor equals the
product over all real places `w` of `(sign (realEmb w x)) ^ k`. -/
theorem automorphyFactor_diagGLF_eq_prod_sign {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (k : ℤ) (x : Fˣ) (z : HilbertHalfSpace F) :
    automorphyFactor k (diagGLF x x) z = ∏ w : InfinitePlace F, (if 0 < realEmb w x.val then (1 : ℂ) else -1) ^ k := by
  have hdiag : diagGLF x x = GeneralLinearGroup.scalar (Fin 2) x := by ext i j; fin_cases i <;> fin_cases j <;> simp [diagGLF, scalar_apply]
  rw [hdiag, automorphyFactor_scalar]
  have hprod_eq : (Algebra.norm ℚ x.val : ℝ) = ∏ w : InfinitePlace F, realEmb w x.val := by
    have h : ((∏ w : InfinitePlace F, realEmb w x.val : ℝ) : ℂ) = ((Algebra.norm ℚ x.val : ℚ) : ℂ) := by
      rw [Complex.ofReal_prod]; simp only [realEmb, InfinitePlace.embedding_of_isReal_apply]
      rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ x.val), Algebra.norm_eq_prod_embeddings ℚ ℂ x.val,
        ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x.val) (fun σ : F →ₐ[ℚ] ℂ ↦ σ x.val) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
      exact Fintype.prod_bijective InfinitePlace.embedding ⟨InfinitePlace.embedding_injective F, fun φ ↦ ⟨InfinitePlace.mk φ, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩ _ _ fun _ ↦ rfl
    exact_mod_cast h.symm
  let S : Finset (InfinitePlace F) := Finset.univ.filter (fun w ↦ realEmb w x.val < 0)
  have hsign_prod (w : InfinitePlace F) : ((if 0 < realEmb w x.val then (1 : ℂ) else -1) ^ k) = if realEmb w x.val < 0 then (-1 : ℂ) ^ k else 1 := by
    rcases lt_trichotomy (realEmb w x.val) 0 with hlt | heq | hgt; simp [hlt, not_lt.mpr hlt.le]; exact absurd heq ((map_ne_zero_iff _ (realEmb w).injective).mpr x.ne_zero); simp [hgt, not_lt.mpr hgt.le]
  simp_rw [hsign_prod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hsign_real : 0 < Algebra.norm ℚ x.val ↔ Even S.card := by
    have hpos : ∀ w ∉ S, 0 < realEmb w x.val := fun w hw ↦ lt_of_le_of_ne (not_lt.mp fun h ↦ hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) ((map_ne_zero_iff _ (realEmb w).injective).mpr x.ne_zero).symm
    rw [← Rat.cast_pos (K := ℝ), hprod_eq, ← Finset.prod_sdiff (Finset.subset_univ S), mul_comm, mul_pos_iff_of_pos_right (Finset.prod_pos fun w hw ↦ hpos w (Finset.mem_sdiff.mp hw).2)]
    have hneg : ∏ w ∈ S, realEmb w x.val = (-1 : ℝ) ^ S.card * ∏ w ∈ S, |realEmb w x.val| := by rw [← Finset.prod_const, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun w hw ↦ by rw [abs_of_neg (Finset.mem_filter.mp hw).2]; ring
    rw [hneg, mul_pos_iff_of_pos_right (Finset.prod_pos fun w _ ↦ abs_pos.mpr ((map_ne_zero_iff _ (realEmb w).injective).mpr x.ne_zero))]
    exact ⟨fun h ↦ by by_contra ho; have := (Nat.not_even_iff_odd.mp ho).neg_one_pow (α := ℝ); linarith, fun he ↦ by rw [he.neg_one_pow]; norm_num⟩
  change _ = ((-1 : ℂ) ^ k) ^ S.card; rw [← _root_.zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, _root_.zpow_natCast]
  split_ifs with h; rw [(hsign_real.mp h).neg_one_pow, _root_.one_zpow]; rw [(Nat.not_even_iff_odd.mp fun he ↦ h (hsign_real.mpr he)).neg_one_pow]

/-- For a nonzero `f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ)` of odd weight
`k`, any `x : Fˣ` negative at a single real place `w₀`, positive elsewhere, and locally
`≡ 1 (mod 𝔫)` satisfies `ψ (rayClassMk (narrowRayModulus 𝔫) I_x) = -1` (where `I_x` is the
principal fractional ideal `x 𝓞_F`, coprime to `𝔫`). -/
theorem nebentypus_principal_single_neg_eq_neg_one {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {k : ℕ} (hk_odd : Odd k) {𝔫 : (Ideal (𝓞 F))⁰}
    {O' : Type} [CommRing O'] [IsDomain O'] {ι : O' →+* ℂ} (hι : Function.Injective ι)
    {ψ : NarrowRayClassGroup 𝔫 →* O'ˣ} {f : AdelicFn F} (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ)) (hf0 : f ≠ 0)
    (w₀ : InfinitePlace F) {x : Fˣ} (hx_neg : realEmb w₀ x.val < 0) (hx_pos : ∀ w : InfinitePlace F, w ≠ w₀ → 0 < realEmb w x.val)
    (hx_cong : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → Valued.v (algebraMap F (New.LocField v) (x.val - 1)) ≤ Valued.v ((Ideal.absNorm 𝔫.1 : ℕ) : New.LocField v)) :
    ∃ (I_x : idealsPrimeTo (narrowRayModulus 𝔫)), (I_x : (FractionalIdeal (𝓞 F)⁰ F)ˣ) = IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal (New.principalIdele x) ∧
      ψ (rayClassMk (narrowRayModulus 𝔫) I_x) = -1 := by
  let x_id : (New.𝔸f F)ˣ := New.principalIdele x
  have hx_val1 (v : New.FinPlace F) (hv : v.asIdeal ∣ 𝔫.1) : Valued.v ((x_id : New.𝔸f F) v) = 1 := by
    have hsub_lt : Valued.v (algebraMap F (New.LocField v) x.val - 1) < Valued.v (1 : New.LocField v) := by simpa only [map_sub, map_one] using (hx_cong v hv).trans_lt (val_nat_lt_one_of_mem v ((Ideal.dvd_iff_le.mp hv) (Ideal.absNorm_mem 𝔫.1)))
    change Valued.v (algebraMap F (New.LocField v) x.val) = 1; rw [← sub_add_cancel (algebraMap F (New.LocField v) x.val) 1]; simpa using Valuation.map_add_eq_of_lt_right Valued.v hsub_lt
  have hI_cop : FiniteAdeleRing.toFractionalIdeal x_id ∈ idealsPrimeTo (narrowRayModulus 𝔫) := by
    rw [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff]; intro v hv; rw [FiniteAdeleRing.count_coe_toFractionalIdeal x_id v, FiniteAdeleRing.adicOrd_eq_zero_iff]; exact hx_val1 v ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mp hv)
  let I_x : idealsPrimeTo (narrowRayModulus 𝔫) := ⟨FiniteAdeleRing.toFractionalIdeal x_id, hI_cop⟩; refine ⟨I_x, rfl, ?_⟩; let y : (New.𝔸f F)ˣ := primeToIdele 𝔫 I_x
  have hu : y⁻¹ * x_id ∈ FiniteAdeleRing.integralUnits (𝓞 F) F := by rw [← FiniteAdeleRing.ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, toFractionalIdeal_primeToIdele 𝔫 I_x, inv_mul_cancel]
  have h𝔫 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  have hu_mem : (⟨((y⁻¹ * x_id : (New.𝔸f F)ˣ) : New.𝔸f F), (FiniteAdeleRing.mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1⟩ - 1 :
      FiniteAdeleRing.integralAdeles (𝓞 F) F) ∈ FiniteAdeleRing.completedIdeal F 𝔫.1 := by
    rw [← FiniteAdeleRing.coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫]; obtain ⟨t, ht⟩ := FiniteAdeleRing.toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔫)
    rw [FiniteAdeleRing.mem_finiteAdelicIdeal_iff t ht, FiniteAdeleRing.mem_integralAdeles]; intro v; rw [FiniteAdeleRing.mul_apply, mem_adicCompletionIntegers, map_mul]
    by_cases hv : v.asIdeal ∣ 𝔫.1
    · have hsub : ((⟨((y⁻¹ * x_id : (New.𝔸f F)ˣ) : New.𝔸f F), (FiniteAdeleRing.mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1⟩ - 1 :
          FiniteAdeleRing.integralAdeles (𝓞 F) F) : New.𝔸f F) v = algebraMap F (New.LocField v) (x.val - 1) := by
        simp only [Subalgebra.coe_sub, Subalgebra.coe_one, Units.val_mul, FiniteAdeleRing.sub_apply, FiniteAdeleRing.mul_apply, FiniteAdeleRing.coe_units_inv_apply, FiniteAdeleRing.one_apply, map_sub, map_one]
        rw [primeToIdele_apply_eq_one 𝔫 I_x hv, inv_one, one_mul]; rfl
      rw [hsub]; let P := (Ideal.finite_factors h𝔫).toFinset; let e (w : New.FinPlace F) := (Associates.mk w.asIdeal).count (Associates.mk 𝔫.1).factors
      have htv : Valued.v ((Ideal.absNorm 𝔫.1 : ℕ) : New.LocField v) ≤ Valued.v ((t : New.𝔸f F) v) := by
        have hcount_t : FiniteAdeleRing.adicOrd t v = (e v : ℤ) := by rw [← FiniteAdeleRing.count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0, FractionalIdeal.count_coeIdeal _ _ h𝔫]
        rw [show Valued.v ((t : New.𝔸f F) v) = WithZero.exp (-(e v : ℤ)) by rw [← hcount_t, FiniteAdeleRing.adicOrd_def, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff Valued.v).mpr (FiniteAdeleRing.coe_units_apply_ne_zero t v))],
          show ((Ideal.absNorm 𝔫.1 : ℕ) : New.LocField v) = algebraMap F (New.LocField v) (algebraMap (𝓞 F) F (Ideal.absNorm 𝔫.1 : 𝓞 F)) by simp, New.v_algebraMap_eq_intValuation, v.intValuation_le_pow_iff_mem _ (e v)]
        have hprod_n : ∏ w ∈ P, w.asIdeal ^ e w = 𝔫.1 := (Finset.prod_coe_sort P _).symm.trans (Ideal.prod_asIdeal_pow_count_eq h𝔫 P fun _ hw ↦ Ideal.count_eq_zero_of_notMem_finite_factors h𝔫 hw)
        exact (Ideal.dvd_iff_le.mp (hprod_n ▸ Finset.dvd_prod_of_mem _ ((Ideal.finite_factors h𝔫).mem_toFinset.mpr hv))) (Ideal.absNorm_mem 𝔫.1)
      have hz : (0 : WithZero (Multiplicative ℤ)) ≤ Valued.v (((t⁻¹ : (New.𝔸f F)ˣ) : New.𝔸f F) v) := zero_le
      have hmul_le := mul_le_mul_of_nonneg_left ((hx_cong v hv).trans htv) hz; rw [FiniteAdeleRing.valued_coe_units_inv_apply] at hmul_le ⊢
      rwa [inv_mul_cancel₀ ((Valuation.ne_zero_iff Valued.v).mpr (FiniteAdeleRing.coe_units_apply_ne_zero t v))] at hmul_le
    · have hord : FiniteAdeleRing.adicOrd t v = 0 := by rw [← FiniteAdeleRing.count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0]; exact (FractionalIdeal.count_coeIdeal_eq_zero_iff h𝔫).mpr hv
      exact mul_le_one' (by rw [FiniteAdeleRing.valued_coe_units_inv_apply, FiniteAdeleRing.adicOrd_eq_zero_iff.mp hord, inv_one]) ((mem_adicCompletionIntegers (𝓞 F) F v).mp (FiniteAdeleRing.mem_integralAdeles.mp (Subtype.prop _) v))
  have hdiam : diamond 𝔫 I_x f = (ι (ψ (rayClassMk (narrowRayModulus 𝔫) I_x)) : ℂ) • f := by have hker := (Submodule.mem_iInf _).1 hf.1.2 I_x; rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hker; simpa using hker
  have hγ_pos : diagGLF x x ∈ GL2Plus F := by rw [mem_GL2Plus_iff, isTotallyPositive_iff]; intro w hw; rw [show ((diagGLF x x).det : F) = x.val ^ 2 by simp [diagGLF, sq], map_pow]; exact sq_pos_of_ne_zero ((map_ne_zero_iff _ (InfinitePlace.embedding_of_isReal hw).injective).mpr x.ne_zero)
  have hγ_smul (z : HilbertHalfSpace F) : diagGLF x x • z = z := funext fun w ↦ by
    apply UpperHalfPlane.ext; rw [HilbertModularForms.smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hγ_pos w),
      show UpperHalfPlane.num (toGLReal w (diagGLF x x)) (z w) = realEmb w x.val * (z w : ℂ) by simp [UpperHalfPlane.num, toGLReal, diagGLF],
      show UpperHalfPlane.denom (toGLReal w (diagGLF x x)) (z w) = realEmb w x.val by simp [UpperHalfPlane.denom, toGLReal, diagGLF],
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ((map_ne_zero_iff _ (realEmb w).injective).mpr x.ne_zero))]
  have haut_factor (z : HilbertHalfSpace F) : automorphyFactor (k : ℤ) (diagGLF x x) z = -1 := by
    rw [automorphyFactor_diagGLF_eq_prod_sign, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀), Finset.prod_eq_one fun w hw ↦ by simp [hx_pos w (Finset.ne_of_mem_erase hw)]]; simp [not_lt.mpr hx_neg.le, zpow_natCast, hk_odd.neg_pow]
  obtain ⟨z, g, hzg⟩ : ∃ z g, f z g ≠ 0 := by by_contra hall; push Not at hall; exact hf0 (funext fun z ↦ funext fun g ↦ hall z g)
  have haut := congr_fun (mem_automorphicSubmodule_iff.mp hf.1.1.1.1.1 (diagGLF x x) hγ_pos g) z
  simp only [slash, haut_factor, hγ_smul, show diagEmb (diagGLF x x) = scalarGL x_id by ext i j; fin_cases i <;> fin_cases j <;> simp [diagEmb, diagGLF, scalarGL, x_id, scalar_apply]] at haut
  have hcomm : scalarGL x_id * g = g * scalarGL y * scalarGL (y⁻¹ * x_id) := by rw [mul_assoc g, ← map_mul, mul_inv_cancel_left]; ext i j; fin_cases i <;> fin_cases j <;> simp [scalarGL, scalar_apply, mul_comm]
  rw [hcomm, mem_invariantSubmodule_iff.mp hf.1.1.1.1.2 _ (scalarGL_mem_K1_of_sub_one_mem 𝔫 hu hu_mem), show f z (g * scalarGL y) = (ι (ψ (rayClassMk (narrowRayModulus 𝔫) I_x)) : ℂ) * f z g by simpa [diamond, rightTranslate] using congr_fun (congr_fun hdiam z) g] at haut
  have h1 : (ι (ψ (rayClassMk (narrowRayModulus 𝔫) I_x) : O') : ℂ) = -1 := ((mul_eq_zero.mp (by linear_combination haut : (-ι (ψ (rayClassMk (narrowRayModulus 𝔫) I_x) : O') - 1) * f z g = 0)).elim (fun h ↦ by linear_combination -h) (fun h ↦ absurd h hzg))
  exact Units.ext (hι (by simpa using h1 : ι _ = ι (-1)))

/-- **Global Artin sign obstruction via `K' = F(√(-x))`**: if `x : Fˣ` is strictly negative at
`w₀` and strictly positive at all `w ≠ w₀`, and `ξ : New.QZChar Gal(New.Ω/F)` satisfies
`New.QZChar.abelianLift ξ (New.artinMap Gal(New.Ω/F) (New.principalIdele x)) ≠ 1`, then
`ξ.val c₀ ≠ 0` for every complex conjugation `c₀` induced by an embedding over `w₀`. -/
theorem qzChar_ne_zero_at_complexConj_of_artin_ne_one {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Algebra F New.Ω] (hdeg : 2 ≤ Module.finrank ℚ F)
    {w₀ : InfinitePlace F} {x : Fˣ} (hx_neg : realEmb w₀ x.val < 0) (hx_pos : ∀ w : InfinitePlace F, w ≠ w₀ → 0 < realEmb w x.val)
    (ξ : New.QZChar Gal(New.Ω/F)) (hart : New.QZChar.abelianLift ξ (New.artinMap Gal(New.Ω/F) (New.principalIdele x)) ≠ 1)
    {c₀ : Gal(New.Ω/F)} {j₀ : New.Ω →+* ℂ} (hj₀ : ∀ z : New.Ω, j₀ (c₀ • z) = star (j₀ z)) (hw₀ : InfinitePlace.mk (j₀.comp (algebraMap F New.Ω)) = w₀) :
    ξ.val c₀ ≠ 0 := by
  let _ := hx_neg; intro hξ0; let p : F[X] := X ^ 2 + C x.val; have hp_monic : p.Monic := monic_X_pow_add_C x.val two_ne_zero; have hp2 : p.natDegree = 2 := natDegree_X_pow_add_C
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (p.map (algebraMap F New.Ω)) (by rw [degree_map_eq_of_injective (algebraMap F New.Ω).injective, degree_eq_natDegree hp_monic.ne_zero, hp2]; decide)
  have hy_sq : y ^ 2 = -algebraMap F New.Ω x.val := by rw [IsRoot.def, eval_map, ← aeval_def] at hy; simpa [p, add_eq_zero_iff_eq_neg] using hy
  have hy_int : IsIntegral F y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  let K' : IntermediateField F New.Ω := IntermediateField.adjoin F {y}; have : FiniteDimensional F K' := IntermediateField.adjoin.finiteDimensional hy_int; have : FiniteDimensional ℚ K' := Module.Finite.trans F K'; let : NumberField K' := NumberField.mk
  let y' : K' := ⟨y, IntermediateField.subset_adjoin F {y} (Set.mem_singleton y)⟩
  let y_unit : K'ˣ := Units.mk0 y' fun h ↦ x.ne_zero ((algebraMap F New.Ω).injective <| by have h0 := congrArg (fun z : K' ↦ (z : New.Ω) ^ 2) h; simpa [y', hy_sq] using h0.symm)
  have hnorm : Algebra.norm F y' = x.val := by
    let pb := IntermediateField.adjoin.powerBasis hy_int
    have hirr : Irreducible p := (hp_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr <| by
      rw [Multiset.eq_zero_iff_forall_notMem]; intro r hr; rw [mem_roots hp_monic.ne_zero, IsRoot.def, eval_add, eval_pow, eval_X, eval_C, add_eq_zero_iff_eq_neg] at hr
      obtain ⟨w₁, hw₁⟩ := exists_infinitePlace_ne hdeg w₀; have hr2 := congrArg (realEmb w₁) hr; simp only [map_pow, map_neg] at hr2; linarith [sq_nonneg (realEmb w₁ r), hx_pos w₁ hw₁]
    have hpb_dim : pb.dim = 2 := by rw [IntermediateField.adjoin.powerBasis_dim, ← minpoly.eq_of_irreducible_of_monic (x := y) hirr (by simp [p, hy_sq]) hp_monic, hp2]
    rw [show y' = pb.gen by rfl, Algebra.norm_eq_matrix_det pb.basis]; let e : Fin pb.dim ≃ Fin 2 := finCongr hpb_dim; rw [← Matrix.det_reindex_self e]
    have hpb1 : pb.basis (e.symm 0) = 1 := (by simp [pb, e]); have hpb_gen : pb.gen = pb.basis (e.symm 1) := by simp [pb, e]
    have hsq : pb.gen * pb.gen = (-x.val) • pb.basis (e.symm 0) := by ext; simp [pb, e, Algebra.smul_def, ← sq, hy_sq]
    have hentry (i j : Fin 2) : reindex e e (Algebra.leftMulMatrix pb.basis pb.gen) i j = pb.basis.repr (pb.gen * pb.basis (e.symm j)) (e.symm i) := by rw [reindex_apply, submatrix_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]; rfl
    rw [det_fin_two, show reindex e e (Algebra.leftMulMatrix pb.basis pb.gen) 0 0 = 0 by rw [hentry, hpb1, mul_one, hpb_gen, pb.basis.repr_self, Finsupp.single_eq_of_ne (by simp [e])],
      show reindex e e (Algebra.leftMulMatrix pb.basis pb.gen) 1 1 = 0 by rw [hentry, ← hpb_gen, hsq, map_smul, pb.basis.repr_self, Finsupp.smul_single, Finsupp.single_eq_of_ne (by simp [e])],
      show reindex e e (Algebra.leftMulMatrix pb.basis pb.gen) 0 1 = -x.val by rw [hentry, ← hpb_gen, hsq, map_smul, pb.basis.repr_self, Finsupp.smul_single, Finsupp.single_eq_same, smul_eq_mul, mul_one],
      show reindex e e (Algebra.leftMulMatrix pb.basis pb.gen) 1 0 = 1 by rw [hentry, hpb1, mul_one, hpb_gen, pb.basis.repr_self, Finsupp.single_eq_same]]; ring
  let res : Gal(New.Ω/K') →ₜ* Gal(New.Ω/F) := ⟨MulSemiringAction.toAlgAut Gal(New.Ω/K') F New.Ω, New.continuous_of_equivariant_emb 1 fun _ _ ↦ rfl⟩; let ξ' : New.QZChar Gal(New.Ω/K') := New.QZChar.comap res ξ
  have hconj' : ∀ c' : Gal(New.Ω/K'), New.IsComplexConj c' → ξ'.val c' = 0 := fun c' ⟨j, hj⟩ ↦ by
    have hjy_sq : ((j y).re : ℂ) ^ 2 = (j y) ^ 2 := by have him : (j y).im = 0 := Complex.conj_eq_iff_im.mp (by rw [← Complex.star_def, ← hj, show c' • y = y from AlgEquiv.commutes c' y']); apply Complex.ext <;> simp [him, sq]
    let w : InfinitePlace F := InfinitePlace.mk (j.comp (algebraMap F New.Ω)); have hj_real : ComplexEmbedding.IsReal (j.comp (algebraMap F New.Ω)) := by ext z; dsimp; rw [← Complex.star_def, ← hj, show c' • (algebraMap F New.Ω z) = algebraMap F New.Ω z from AlgEquiv.commutes (res c') z]
    have hw_eq : w = w₀ := by
      by_contra hne; have hxw : 0 < realEmb w x.val := hx_pos w hne
      have hjx : j (algebraMap F New.Ω x.val) = (realEmb w x.val : ℂ) := by change (j.comp (algebraMap F New.Ω)) x.val = _; rw [← InfinitePlace.embedding_mk_eq_of_isReal hj_real]; exact (InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal w) x.val).symm
      have hreal_sq : (j y).re ^ 2 = -realEmb w x.val := by exact_mod_cast (show ((j y).re : ℂ) ^ 2 = (-(realEmb w x.val) : ℂ) by rw [hjy_sq, ← map_pow, hy_sq, map_neg, hjx])
      linarith [sq_nonneg (j y).re]
    have hagree : j.comp (algebraMap F New.Ω) = j₀.comp (algebraMap F New.Ω) := by rw [← InfinitePlace.embedding_mk_eq_of_isReal hj_real, ← InfinitePlace.embedding_mk_eq_of_isReal (New.Cohomology.isReal_comp_algebraMap hj₀)]; exact congrArg InfinitePlace.embedding (hw_eq.trans hw₀.symm)
    obtain ⟨g, hg⟩ := New.exists_apply_smul_eq_of_comp_algebraMap_eq Gal(New.Ω/F) j j₀ hagree
    have hconj_rel : res c' * g = g * c₀ := (inferInstance : New.IsProGalois Gal(New.Ω/F) F New.Ω).faithful.1 fun z ↦ j.injective <| by rw [mul_smul, mul_smul, show res c' • (g • z) = c' • (g • z) from rfl, hj, hg, ← hj₀, ← hg]
    have hcomm_val : New.QZChar.toHom ξ (res c') = New.QZChar.toHom ξ c₀ := by rw [eq_mul_inv_of_mul_eq hconj_rel, map_mul, map_mul, map_inv, mul_comm (New.QZChar.toHom ξ g), mul_inv_cancel_right]
    exact Multiplicative.ofAdd.injective (hcomm_val.trans (congrArg Multiplicative.ofAdd hξ0))
  obtain ⟨g', hg'⟩ := QuotientGroup.mk_surjective (New.artinMap Gal(New.Ω/K') (New.principalIdele y_unit))
  have hnorm_art := New.artinMap_map_adeleNorm (Γ := Gal(New.Ω/F)) (Γ' := Gal(New.Ω/K')) hg'.symm (RingHom.id New.Ω) (g := res g') (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [New.map_adeleNorm_principalIdele, show y_unit.map (Algebra.norm F) = x from Units.ext hnorm] at hnorm_art
  apply hart; rw [hnorm_art, New.QZChar.abelianLift_mk]; exact (New.QZChar.abelianLift_mk ξ' g').symm.trans (hg' ▸ New.abelianLift_artinMap_principalIdele_eq_one ξ' y_unit hconj')

/-- **Oddness of the attached arithmetic-Frobenius Galois representation**: for any continuous
`R : New.GalRep ℓ F (Fin 2)` unramified off `𝔫ℓ` with arithmetic Frobenius determinant
`j (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal) ^ (k - 1))` coming from a nonzero
odd-weight cusp form `f ∈ CuspFormsChar k 𝔫 ψ_ℂ`, every complex conjugation `c` satisfies
`(R c).val.det = -1`. -/
theorem det_complexConj_eq_neg_one_of_cuspForm {ℓ : ℕ} [New.ThePrime ℓ]
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω] (hdeg : 2 ≤ Module.finrank ℚ F)
    {k : ℕ} (hk_odd : Odd k) {𝔫 : (Ideal (𝓞 F))⁰} {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    {ι : O' →+* ℂ} (hι : Function.Injective ι) (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) {ψ : NarrowRayClassGroup 𝔫 →* O'ˣ} {f : AdelicFn F}
    (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ)) (hf0 : f ≠ 0) {R : New.GalRep ℓ F (Fin 2)} (hR_cont : Continuous R)
    (hR_unr : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal → ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v → ∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, R g = 1)
    (hR_det : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal → ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
      ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ → (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = j (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1))) :
    ∀ c : Gal(New.Ω/F), New.IsComplexConj c → (R c : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = -1 := by
  classical
  let ε : Gal(New.Ω/F) →* (PadicAlgCl ℓ)ˣ := (Units.map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)).toMonoidHom).comp (New.cyclotomicChar New.Ω ℓ)
  let χ : Gal(New.Ω/F) →* (PadicAlgCl ℓ)ˣ := { toFun g := GeneralLinearGroup.det (R g) * (ε g ^ (k - 1))⁻¹, map_one' := by simp, map_mul' g h := by simp only [map_mul, mul_pow, mul_inv]; ac_rfl }
  have hε_cont : Continuous ε := (continuous_algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)).units_map.comp (New.continuous_cyclotomicChar ℓ)
  have hχ_cont : Continuous χ := (Units.continuous_iff.mpr ⟨(Units.continuous_val.comp hR_cont).matrix_det, ((Units.continuous_val.comp hR_cont).comp continuous_inv).matrix_det.congr fun g ↦ by simp [← map_inv]⟩).mul ((hε_cont.pow (k - 1)).inv)
  let M : ℕ := Nat.card (NarrowRayClassGroup 𝔫); have hM_pos : 0 < M := Nat.card_pos; have : NeZero M := ⟨hM_pos.ne'⟩
  let S : Set (New.FinPlace F) := {v | v.asIdeal ∣ 𝔫.1} ∪ {v | (ℓ : 𝓞 F) ∈ v.asIdeal}; have h𝔫_ne_bot : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  have hS_fin : S.Finite := (Ideal.finite_factors h𝔫_ne_bot).union (New.finite_natCast_mem (K := F) ℓ)
  have hv_cop : ∀ v ∉ S, v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := fun v hv ↦ by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]; refine ⟨v.ne_bot, ?_⟩; by_contra hne; exact hv (Or.inl (Ideal.dvd_iff_le.mpr (le_sup_right.trans (v.isMaximal.eq_of_le hne le_sup_left).ge)))
  have hχ_frob : ∀ v ∉ S, ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v → ∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ → (χ σ : PadicAlgCl ℓ) = j (charOnIdeal ψ v.asIdeal) := fun v hv A hA σ hσ ↦ by
    have hAℓ : A.valuation (ℓ : New.Ω) = 1 := le_antisymm ((A.valuation_le_one_iff _).mpr (by simp)) (le_of_not_gt fun hlt ↦ (fun h ↦ hv (Or.inr h)) ((hA (ℓ : 𝓞 F)).mp (by simpa using hlt)))
    have hε_val : (ε σ : PadicAlgCl ℓ) = (v.q : PadicAlgCl ℓ) := by simp [ε, hσ.cyclotomicChar_eq ℓ hAℓ]
    change ((GeneralLinearGroup.det (R σ) * (ε σ ^ (k - 1))⁻¹ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) = _
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, show (GeneralLinearGroup.det (R σ) : PadicAlgCl ℓ) = (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det from rfl,
      hR_det v (fun h ↦ hv (Or.inl h)) (fun h ↦ hv (Or.inr h)) A hA σ hσ, map_mul, map_pow, map_natCast, hε_val, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr v.q_ne_zero)), mul_one]
  have hχ_pow : ∀ g : Gal(New.Ω/F), χ g ^ M = 1 := fun g ↦ by
    by_contra hne; obtain ⟨v, hvS, -, A, hA, σ, hσW, hσ_frob, -⟩ := New.chebotarev (isOpen_ne.preimage ((continuous_pow M).comp hχ_cont)) ⟨g, hne⟩ hS_fin
    apply hσW; apply Units.ext; dsimp only [Function.comp_apply]; rw [Units.val_pow_eq_pow_val, hχ_frob v hvS A hA σ hσ_frob, ← map_pow]
    have hch : charOnIdeal ψ v.asIdeal = (ψ (idealClass (narrowRayModulus 𝔫) ⟨v.asIdeal, hv_cop v hvS⟩) : O') := by simp [charOnIdeal, hv_cop v hvS]
    let : Fintype (NarrowRayClassGroup 𝔫) := Fintype.ofFinite _; rw [hch, ← Units.val_pow_eq_pow_val, ← map_pow, show M = Fintype.card (NarrowRayClassGroup 𝔫) from Nat.card_eq_fintype_card, pow_card_eq_one, map_one, Units.val_one, map_one, Units.val_one]
  let eC : ℂ ≃+* PadicAlgCl ℓ := (Lib.BrumerStark.Galois.nonempty_complex_ringEquiv_padicAlgCl ℓ).some
  let ζ : PadicAlgCl ℓ := eC (Complex.exp (2 * Real.pi * Complex.I / M)); have hζ : IsPrimitiveRoot ζ M := (Complex.isPrimitiveRoot_exp M hM_pos.ne').map_of_injective eC.injective
  have hroot_idx : ∀ u : (PadicAlgCl ℓ)ˣ, u ^ M = 1 → ∃! a : ZMod M, ζ ^ a.val = (u : PadicAlgCl ℓ) := fun u hu ↦ by
    obtain ⟨n, hn, hpow⟩ := hζ.eq_pow_of_pow_eq_one (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu)
    refine ⟨(n : ZMod M), by simpa [ZMod.val_natCast_of_lt hn] using hpow, fun a ha ↦ ?_⟩; rw [← ZMod.natCast_zmod_val a, hζ.pow_inj (ZMod.val_lt a) hn (ha.trans hpow.symm)]
  let μM : Subgroup (PadicAlgCl ℓ)ˣ := { carrier := {u | u ^ M = 1}, one_mem' := one_pow M, mul_mem' := fun ha hb ↦ (by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [mul_pow, ha, hb, mul_one]), inv_mem' := fun ha ↦ (by simp only [Set.mem_ofPred_eq] at ha ⊢; rw [inv_pow, ha, inv_one]) }
  let ι_μ : μM →* Multiplicative New.QZ := MonoidHom.mk' (fun u ↦ Multiplicative.ofAdd (New.QZ.ofZMod M (hroot_idx u.1 u.2).choose)) fun u₁ u₂ ↦ by
    have h1 := (hroot_idx u₁.1 u₁.2).choose_spec.1; have h2 := (hroot_idx u₂.1 u₂.2).choose_spec.1
    have hmul : (hroot_idx (u₁ * u₂).1 (u₁ * u₂).2).choose = (hroot_idx u₁.1 u₁.2).choose + (hroot_idx u₂.1 u₂.2).choose := by
      refine (hroot_idx (u₁ * u₂).1 (u₁ * u₂).2).unique (hroot_idx (u₁ * u₂).1 (u₁ * u₂).2).choose_spec.1 ?_; rw [Subgroup.coe_mul, Units.val_mul]; conv_rhs => rw [← h1, ← h2]
      have hadd : (hroot_idx u₁.1 u₁.2).choose.val + (hroot_idx u₂.1 u₂.2).choose.val = M * (((hroot_idx u₁.1 u₁.2).choose.val + (hroot_idx u₂.1 u₂.2).choose.val) / M) + ((hroot_idx u₁.1 u₁.2).choose + (hroot_idx u₂.1 u₂.2).choose).val := by rw [ZMod.val_add]; exact (Nat.div_add_mod _ M).symm
      rw [← pow_add, hadd, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    rw [hmul, map_add]; rfl
  have hι_μ_inj : Function.Injective ι_μ := fun u₁ u₂ h ↦ Subtype.ext <| Units.ext <| by
    have h' : (hroot_idx u₁.1 u₁.2).choose = (hroot_idx u₂.1 u₂.2).choose := New.QZ.ofZMod_injective (Multiplicative.ofAdd.injective h); rw [← (hroot_idx u₁.1 u₁.2).choose_spec.1, h', (hroot_idx u₂.1 u₂.2).choose_spec.1]
  let ξ_fun : Gal(New.Ω/F) → New.QZ := fun g ↦ (ι_μ ⟨χ g, hχ_pow g⟩).toAdd
  have hker_open : IsOpen {g : Gal(New.Ω/F) | χ g = 1} := by
    have hfin_set : {u : (PadicAlgCl ℓ)ˣ | u ≠ 1 ∧ u ^ M = 1}.Finite := by
      let P : (PadicAlgCl ℓ)[X] := X ^ M - C 1; refine Set.Finite.of_finite_image (P.roots.toFinset.finite_toSet.subset fun z hz ↦ ?_) Units.val_injective.injOn; rcases hz with ⟨u, ⟨-, huM⟩, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (X_pow_sub_C_ne_zero hM_pos (1 : PadicAlgCl ℓ)), IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, ← Units.val_pow_eq_pow_val, huM, Units.val_one, sub_self]
    rw [show {g : Gal(New.Ω/F) | χ g = 1} = (χ ⁻¹' {u | u ≠ 1 ∧ u ^ M = 1})ᶜ by ext g; simp [hχ_pow g]]; exact (hfin_set.isClosed.preimage hχ_cont).isOpen_compl
  have hξ_cont : Continuous ξ_fun := by
    rw [continuous_discrete_rng]; intro r; by_cases hr : ∃ g₀, ξ_fun g₀ = r
    · obtain ⟨g₀, rfl⟩ := hr; have hpre : ξ_fun ⁻¹' {ξ_fun g₀} = (fun g ↦ g₀⁻¹ * g) ⁻¹' {g | χ g = 1} := by
        ext g; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, ξ_fun]; rw [Multiplicative.toAdd.injective.eq_iff, hι_μ_inj.eq_iff, Subtype.ext_iff, eq_comm (a := χ g), ← inv_mul_eq_one, ← map_inv, ← map_mul]
      rw [hpre]; exact hker_open.preimage (continuous_const_mul g₀⁻¹)
    · convert isOpen_empty; ext g; simp; intro h; exact hr ⟨g, h⟩
  let ξ : New.QZChar Gal(New.Ω/F) := ⟨ξ_fun, hξ_cont, fun g₁ g₂ ↦ by dsimp [ξ_fun]; rw [show (⟨χ (g₁ * g₂), hχ_pow (g₁ * g₂)⟩ : μM) = ⟨χ g₁, hχ_pow g₁⟩ * ⟨χ g₂, hχ_pow g₂⟩ from Subtype.ext (map_mul χ g₁ g₂), map_mul, toAdd_mul]⟩
  have hξ_eq_zero_iff (g : Gal(New.Ω/F)) : ξ.val g = 0 ↔ χ g = 1 := by change (ι_μ ⟨χ g, hχ_pow g⟩).toAdd = 0 ↔ χ g = 1; rw [← toAdd_one, Equiv.apply_eq_iff_eq, ← map_one ι_μ, hι_μ_inj.eq_iff, Subtype.ext_iff]; rfl
  have hξ_unr : ∀ v ∉ S, New.inertiaGroup Gal(New.Ω/F) (New.placeOver v) ≤ New.QZChar.ker ξ := fun v hv g hg ↦ by
    rw [New.QZChar.mem_ker_iff_val_eq_zero, hξ_eq_zero_iff]; have hAℓ : (New.placeOver v).valuation (ℓ : New.Ω) = 1 := le_antisymm (((New.placeOver v).valuation_le_one_iff _).mpr (by simp)) (le_of_not_gt fun hlt ↦ (fun h ↦ hv (Or.inr h)) ((v.isPlaceOver_placeOver (ℓ : 𝓞 F)).mp (by simpa using hlt)))
    ext1; simp [χ, hR_unr v (fun h ↦ hv (Or.inl h)) (fun h ↦ hv (Or.inr h)) _ v.isPlaceOver_placeOver g hg, ε, New.cyclotomicChar_eq_one_of_mem_inertiaGroup ℓ hg hAℓ]
  let S_finset : Finset (New.FinPlace F) := hS_fin.toFinset
  have hloc_kill : ∀ v : S_finset, ∃ E_v : ℕ, 0 < E_v ∧ ∀ u : (New.LocField v.1)ˣ, Valued.v (u.1 - 1) ≤ Valued.v (((ℓ * Ideal.absNorm 𝔫.1 : ℕ) ^ E_v : ℕ) : New.LocField v.1) → New.QZChar.abelianLift ξ (New.artinAt Gal(New.Ω/F) v.1 u) = 1 := fun v ↦ by
    let g_v : (New.LocField v.1)ˣ →* Multiplicative New.QZ := (New.QZChar.abelianLift ξ).comp (New.artinAt Gal(New.Ω/F) v.1)
    have hzero_nhds : {z : New.LocField v.1 | z + 1 ∈ (Units.val : (New.LocField v.1)ˣ → New.LocField v.1) '' (g_v.ker : Set _)} ∈ nhds (0 : New.LocField v.1) :=
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using (Units.isOpenEmbedding_val.isOpenMap _ (New.QZChar.continuous_iff_forall_isOpen_ker_comp.mp (New.continuous_hom_locField_units (New.artinAt Gal(New.Ω/F) v.1)) ξ)).mem_nhds ⟨1, one_mem _, rfl⟩)
    obtain ⟨γ, hγ⟩ := (Valued.mem_nhds_zero).mp hzero_nhds; obtain ⟨N, hN⟩ := WithZero.exists_exp_neg_natCast_lt ((map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective).mpr γ.ne_zero); refine ⟨N + 1, by omega, fun u hu ↦ ?_⟩
    have hv_mem : ((ℓ * Ideal.absNorm 𝔫.1 : ℕ) : 𝓞 F) ∈ v.1.asIdeal := by rw [Nat.cast_mul]; rcases hS_fin.mem_toFinset.mp v.2 with h𝔫v | hℓv; exact Ideal.mul_mem_left _ _ ((Ideal.dvd_iff_le.mp h𝔫v) (Ideal.absNorm_mem 𝔫.1)); exact Ideal.mul_mem_right _ _ hℓv
    have hpow_le : Valued.v (((ℓ * Ideal.absNorm 𝔫.1 : ℕ) ^ (N + 1) : ℕ) : New.LocField v.1) ≤ WithZero.exp (-(N + 1 : ℤ)) := by rw [Nat.cast_pow, map_pow]; exact (pow_le_pow_left' (val_nat_le_exp_neg_one_of_mem v.1 hv_mem) (N + 1)).trans_eq (by rw [← WithZero.exp_nsmul]; simp)
    have hlt : Valued.v.restrict (u.1 - 1) < γ.1 := by rw [Valuation.restrict_lt_iff_lt_embedding]; exact (hu.trans hpow_le).trans_lt ((WithZero.exp_lt_exp.mpr (by omega)).trans hN)
    obtain ⟨w, hw_ker, hw_val⟩ := hγ hlt; exact (Units.ext (by simpa [sub_add_cancel] using hw_val) : w = u) ▸ hw_ker
  choose E_fn _ hE_kill using hloc_kill; let E : ℕ := 1 + ∑ v : S_finset, E_fn v; let m : ℕ := (ℓ * Ideal.absNorm 𝔫.1) ^ E
  have hm_pos : 0 < m := pow_pos (mul_pos (Fact.out : ℓ.Prime).pos (Nat.pos_of_ne_zero fun h ↦ h𝔫_ne_bot (Ideal.absNorm_eq_zero_iff.mp h))) E
  intro c hc; have hc_sq : c * c = 1 := hc.mul_self; obtain ⟨j₀, hj₀⟩ := hc; let w₀ : InfinitePlace F := InfinitePlace.mk (j₀.comp (algebraMap F New.Ω))
  obtain ⟨x, hx_neg, hx_pos, hx_cong_m⟩ := exists_elem_neg_at_single_place_congr_one hdeg w₀ hm_pos
  have hmv_of_mem : ∀ v : New.FinPlace F, v ∈ S_finset → (m : 𝓞 F) ∈ v.asIdeal := fun v hv ↦ by
    obtain ⟨q, hq⟩ := dvd_pow_self (ℓ * Ideal.absNorm 𝔫.1) (by omega : E ≠ 0); dsimp only [m]; rw [hq, Nat.cast_mul, Nat.cast_mul]
    rcases hS_fin.mem_toFinset.mp hv with h𝔫v | hℓv; exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ((Ideal.dvd_iff_le.mp h𝔫v) (Ideal.absNorm_mem 𝔫.1))); exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hℓv)
  have hx_cong : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 → Valued.v (algebraMap F (New.LocField v) (x.val - 1)) ≤ Valued.v ((Ideal.absNorm 𝔫.1 : ℕ) : New.LocField v) := fun v hv ↦ by
    obtain ⟨q, hq⟩ := dvd_trans (dvd_mul_left (Ideal.absNorm 𝔫.1) ℓ) (dvd_pow_self _ (by omega : E ≠ 0)); refine (hx_cong_m v (hmv_of_mem v (hS_fin.mem_toFinset.mpr (Or.inl hv)))).trans ?_; dsimp only [m]; rw [hq, Nat.cast_mul, map_mul]; exact mul_le_of_le_one_right zero_le (val_nat_le_one v q)
  obtain ⟨I_x, hI_x, hψ_neg⟩ := nebentypus_principal_single_neg_eq_neg_one hk_odd hι hf hf0 w₀ hx_neg hx_pos hx_cong
  have hI_S_zero : ∀ v ∈ S_finset, FractionalIdeal.count F v ((I_x : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = 0 := fun v hv ↦ by
    rw [hI_x, FiniteAdeleRing.count_coe_toFractionalIdeal, FiniteAdeleRing.adicOrd_eq_zero_iff]
    have hsub_lt : Valued.v (algebraMap F (New.LocField v) x.val - 1) < Valued.v (1 : New.LocField v) := by simpa only [map_sub, map_one] using (hx_cong_m v (hmv_of_mem v hv)).trans_lt (val_nat_lt_one_of_mem v (hmv_of_mem v hv))
    change Valued.v (algebraMap F (New.LocField v) x.val) = 1; rw [← sub_add_cancel (algebraMap F (New.LocField v) x.val) 1]; simpa using Valuation.map_add_eq_of_lt_right Valued.v hsub_lt
  have hψ_mem : ∀ c : NarrowRayClassGroup 𝔫, (Units.map j.toRingHom.toMonoidHom (ψ c)) ∈ μM := fun c ↦ by
    let : Fintype (NarrowRayClassGroup 𝔫) := Fintype.ofFinite _; change (Units.map j.toRingHom.toMonoidHom (ψ c)) ^ M = 1; rw [show M = Fintype.card (NarrowRayClassGroup 𝔫) from Nat.card_eq_fintype_card, ← map_pow, ← map_pow ψ, pow_card_eq_one, map_one, map_one]
  have hart : New.QZChar.abelianLift ξ (New.artinMap Gal(New.Ω/F) (New.principalIdele x)) ≠ 1 := by
    rw [New.abelianLift_artinMap_eq_finprod]; let P_out : Finset (New.FinPlace F) := (FractionalIdeal.finite_factors ((I_x : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)).toFinset \ S_finset
    have hS_kill : ∀ v ∈ S_finset, New.QZChar.abelianLift ξ (New.artinAt Gal(New.Ω/F) v (New.ideleAt v (New.principalIdele x))) = 1 := fun v hv ↦ by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ((Finset.single_le_sum (f := E_fn) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨v, hv⟩ : S_finset))).trans (Nat.le_add_left _ 1))
      have hE : E = E_fn ⟨v, hv⟩ + d := by dsimp only [E]; omega
      have h_x := hx_cong_m v (hmv_of_mem v hv); rw [map_sub] at h_x; refine hE_kill ⟨v, hv⟩ (New.ideleAt v (New.principalIdele x)) (h_x.trans ?_); dsimp only [m]; rw [hE, pow_add, Nat.cast_mul, map_mul]; exact mul_le_of_le_one_right zero_le (val_nat_le_one v _)
    have hterm_out (v : New.FinPlace F) (hv : v ∉ S_finset) : New.QZChar.abelianLift ξ (New.artinAt Gal(New.Ω/F) v (New.ideleAt v (New.principalIdele x))) =
        (ι_μ ⟨Units.map j.toRingHom.toMonoidHom (ψ (idealClass (narrowRayModulus 𝔫) ⟨v.asIdeal, hv_cop v (fun h ↦ hv (hS_fin.mem_toFinset.mpr h))⟩)), hψ_mem _⟩) ^ (-FractionalIdeal.count F v ((I_x : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)) := by
      have hvS : v ∉ S := fun h ↦ hv (hS_fin.mem_toFinset.mpr h); obtain ⟨σ, hσ⟩ := v.isPlaceOver_placeOver.exists_isFrob Gal(New.Ω/F)
      rw [v.isPlaceOver_placeOver.abelianLift_artinAt_of_inertiaGroup_le_ker ξ (hξ_unr v hvS) hσ]
      have hlog : (v.valuation F x.val).log = -FractionalIdeal.count F v ((I_x : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [hI_x, FiniteAdeleRing.count_coe_toFractionalIdeal, FiniteAdeleRing.adicOrd_def, neg_neg]; change (v.valuation F x.val).log = (Valued.v (algebraMap F (New.LocField v) x.val)).log; rw [New.v_algebraMap_eq_valuation]
      have hχσ : χ σ = Units.map j.toRingHom.toMonoidHom (ψ (idealClass (narrowRayModulus 𝔫) ⟨v.asIdeal, hv_cop v hvS⟩)) := by apply Units.ext; rw [hχ_frob v hvS _ v.isPlaceOver_placeOver σ hσ]; simp [charOnIdeal, hv_cop v hvS]
      have hξσ : Multiplicative.ofAdd (ξ.val σ) = ι_μ ⟨Units.map j.toRingHom.toMonoidHom (ψ (idealClass (narrowRayModulus 𝔫) ⟨v.asIdeal, hv_cop v hvS⟩)), hψ_mem _⟩ := by change ι_μ ⟨χ σ, hχ_pow σ⟩ = _; congr 1; exact Subtype.ext hχσ
      rw [hlog, ofAdd_zsmul, hξσ]
    have hsupp : (Function.mulSupport fun v : New.FinPlace F ↦ New.QZChar.abelianLift ξ (New.artinAt Gal(New.Ω/F) v (New.ideleAt v (New.principalIdele x)))) ⊆ P_out := fun v hv ↦ by
      rw [Function.mem_mulSupport] at hv; by_cases hvS : v ∈ S_finset; exact absurd (hS_kill v hvS) hv
      refine Finset.mem_sdiff.mpr ⟨(FractionalIdeal.finite_factors _).mem_toFinset.mpr fun hc0 ↦ ?_, hvS⟩; apply hv; rw [hterm_out v hvS, hc0, neg_zero, zpow_zero]
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp, ← Finset.prod_attach P_out, Finset.prod_congr rfl fun v _ ↦ hterm_out v.1 (Finset.mem_sdiff.mp v.2).2]
    let p_away (v : New.FinPlace F) (hv : v ∈ P_out) : idealsPrimeTo (narrowRayModulus 𝔫) := TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F (narrowRayModulus 𝔫).support ⟨v.asIdeal, hv_cop v (fun h ↦ (Finset.mem_sdiff.mp hv).2 (hS_fin.mem_toFinset.mpr h))⟩
    have hI_eq : I_x = ∏ v ∈ P_out.attach, p_away v.1 v.2 ^ FractionalIdeal.count F v.1 ((I_x : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
      apply Subtype.ext; rw [GroundTheory.Global.fractionalIdealUnits_eq_iff]; intro w
      have hcoe : ((∏ v ∈ P_out.attach, p_away v.1 v.2 ^ FractionalIdeal.count F v.1 ((I_x : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) : idealsPrimeTo (narrowRayModulus 𝔫)) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) = ∏ v ∈ P_out.attach, (p_away v.1 v.2 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ^ FractionalIdeal.count F v.1 ((I_x : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) :=
        (map_prod (idealsPrimeTo (narrowRayModulus 𝔫)).subtype _ P_out.attach).trans (Finset.prod_congr rfl fun v _ ↦ by rw [map_zpow]; rfl)
      rw [hcoe, Units.coe_prod]; simp_rw [Units.val_zpow_eq_zpow_val]
      rw [FractionalIdeal.count_prod F w P_out.attach _ fun v _ ↦ zpow_ne_zero _ (Units.ne_zero _)]; simp_rw [FractionalIdeal.count_zpow, p_away, TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom]
      by_cases hw : w ∈ P_out
      · rw [Finset.sum_eq_single ⟨w, hw⟩]; rw [FractionalIdeal.count_self, mul_one]; intro v _ hne; rw [FractionalIdeal.count_maximal_coprime F w (fun h ↦ hne (Subtype.ext h)), mul_zero]; intro hmem; exact absurd (Finset.mem_attach _ _) hmem
      · rw [Finset.sum_eq_zero fun v _ ↦ by rw [FractionalIdeal.count_maximal_coprime F w (fun h ↦ hw (h ▸ v.2)), mul_zero]]; by_cases hwS : w ∈ S_finset; exact hI_S_zero w hwS; exact by_contra fun h ↦ hw (Finset.mem_sdiff.mpr ⟨(FractionalIdeal.finite_factors _).mem_toFinset.mpr h, hwS⟩)
    have hprod_eq : (∏ v ∈ P_out.attach, (ι_μ ⟨Units.map j.toRingHom.toMonoidHom (ψ (idealClass (narrowRayModulus 𝔫)
        ⟨v.1.asIdeal, hv_cop v.1 (fun h ↦ (Finset.mem_sdiff.mp v.2).2 (hS_fin.mem_toFinset.mpr h))⟩)), hψ_mem _⟩) ^ (-FractionalIdeal.count F v.1 ((I_x : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))) =
        (ι_μ ⟨Units.map j.toRingHom.toMonoidHom (ψ (rayClassMk (narrowRayModulus 𝔫) I_x)), hψ_mem _⟩)⁻¹ := by
      simp_rw [_root_.zpow_neg, Finset.prod_inv_distrib, ← map_zpow]; congr 1; rw [← map_prod ι_μ]; congr 1; apply Subtype.ext
      have hμ_coe : ((∏ v ∈ P_out.attach, (⟨Units.map j.toRingHom.toMonoidHom (ψ (idealClass (narrowRayModulus 𝔫) ⟨v.1.asIdeal, hv_cop v.1 (fun h ↦ (Finset.mem_sdiff.mp v.2).2 (hS_fin.mem_toFinset.mpr h))⟩)), hψ_mem _⟩ : μM) ^ FractionalIdeal.count F v.1 ((I_x : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) : μM) : (PadicAlgCl ℓ)ˣ) =
          ∏ v ∈ P_out.attach, (Units.map j.toRingHom.toMonoidHom (ψ (idealClass (narrowRayModulus 𝔫) ⟨v.1.asIdeal, hv_cop v.1 (fun h ↦ (Finset.mem_sdiff.mp v.2).2 (hS_fin.mem_toFinset.mpr h))⟩))) ^ FractionalIdeal.count F v.1 ((I_x : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := (map_prod μM.subtype _ P_out.attach).trans (Finset.prod_congr rfl fun v _ ↦ by rw [map_zpow]; rfl)
      rw [hμ_coe]; simp_rw [← map_zpow (Units.map j.toRingHom.toMonoidHom), ← map_zpow ψ]; rw [← map_prod (Units.map j.toRingHom.toMonoidHom), ← map_prod ψ]; congr 2
      (conv_rhs => rw [hI_eq, map_prod]); refine Finset.prod_congr rfl fun v _ ↦ by rw [map_zpow]; dsimp [p_away]; rw [idealClass_apply]
    have hneg_mem : Units.map j.toRingHom.toMonoidHom (-1 : O'ˣ) ∈ μM := hψ_neg ▸ hψ_mem (rayClassMk (narrowRayModulus 𝔫) I_x)
    rw [hprod_eq, show (⟨Units.map j.toRingHom.toMonoidHom (ψ (rayClassMk (narrowRayModulus 𝔫) I_x)), hψ_mem _⟩ : μM) = ⟨Units.map j.toRingHom.toMonoidHom (-1 : O'ˣ), hneg_mem⟩ from Subtype.ext (by dsimp; rw [hψ_neg]), inv_ne_one]; intro h1
    have hneg1 : ((Units.map j.toRingHom.toMonoidHom (-1 : O'ˣ) : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) = 1 := congrArg Units.val (Subtype.ext_iff.mp (hι_μ_inj (h1.trans (map_one ι_μ).symm)))
    simp only [Units.coe_map, Units.val_neg, Units.val_one] at hneg1; norm_num at hneg1
  have hξc : ξ.val c ≠ 0 := qzChar_ne_zero_at_complexConj_of_artin_ne_one hdeg hx_neg hx_pos ξ hart hj₀ rfl
  have hχc_neg : (χ c : PadicAlgCl ℓ) = -1 := (sq_eq_one_iff.mp (by rw [← Units.val_pow_eq_pow_val, sq, ← map_mul, hc_sq, map_one, Units.val_one])).resolve_left fun h ↦ hξc ((hξ_eq_zero_iff c).mpr (Units.ext h))
  have hεc_pow : ε c ^ (k - 1) = 1 := by obtain ⟨t, rfl⟩ := hk_odd; rw [Nat.add_sub_cancel, pow_mul, show ε c ^ 2 = 1 by rw [sq, ← map_mul, hc_sq, map_one], one_pow]
  change (R c : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = -1; rw [show (R c : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = (χ c : PadicAlgCl ℓ) * ((ε c ^ (k - 1) : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) by change (R c : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = ((R c : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det * ((ε c ^ (k - 1))⁻¹ : (PadicAlgCl ℓ)ˣ)) * _; rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one], hχc_neg, hεc_pow, Units.val_one, mul_one]

end OddnessProof

end Lib.HilbertGalois.Carayol
