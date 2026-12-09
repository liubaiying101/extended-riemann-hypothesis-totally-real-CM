module

public import Lib.HilbertGalois.Quaternion.CompactCover
public import Lib.HilbertGalois.Quaternion.IndefQuatDefs
import Lib.Adelic.Adeles.AdditiveCharacter
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Group.Units

/-!
# Compactness and finite-dimensionality of indefinite Shimura-curve quotients

For an indefinite Shimura-curve quaternion algebra `D` over a
totally real field `F` of degree `[F : ℚ] ≥ 2` (ramified at all `τ ≠ τ₀`, hence a division
algebra), proves absence of unipotent elements, finiteness of `IndefDoubleCoset D τ₀ K`, compact
fundamental covers of `Γ_g \ ℍ`, and `FiniteDimensional ℂ (IndefQuatForms D τ₀ hsplit w K)`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
  UpperHalfPlane
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma exists_ramInfPlace_ne (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) (hg : 2 ≤ Module.finrank ℚ F) :
    ∃ τ₁ : InfinitePlace F, τ₁ ≠ τ₀ ∧ ¬ D.IsSplitAtInfPlace τ₁ := by
  have hcard : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
    rw [← NumberField.Embeddings.card F ℂ]
    exact Fintype.card_of_bijective ⟨InfinitePlace.embedding_injective F, fun φ ↦
      ⟨InfinitePlace.mk φ, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩
  by_contra! h
  have hle : Fintype.card (InfinitePlace F) ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦ by
    have ha : a = τ₀ := by_contra fun hne ↦ hcurve.2 a hne (h a hne)
    have hb : b = τ₀ := by_contra fun hne ↦ hcurve.2 b hne (h b hne)
    rw [ha, hb]
  omega

lemma nrd_pos_of_ramInfPlace (D : QuatAlg F) (τ₁ : InfinitePlace F)
    (hram : ¬ D.IsSplitAtInfPlace τ₁) {x : D.Carrier} (hx : x ≠ 0) :
    0 < realEmb τ₁ (D.nrd x) := by
  have hle : realEmb τ₁ D.a ≤ 0 ∧ realEmb τ₁ D.b ≤ 0 := by simpa [D.isSplitAtInfPlace_iff τ₁] using hram
  have ha : realEmb τ₁ D.a < 0 := lt_of_le_of_ne hle.1 ((map_ne_zero _).mpr D.ha)
  have hb : realEmb τ₁ D.b < 0 := lt_of_le_of_ne hle.2 ((map_ne_zero _).mpr D.hb)
  have hre : realEmb τ₁ (D.nrd x) = (realEmb τ₁ x.re) ^ 2 + (-realEmb τ₁ D.a) * (realEmb τ₁ x.imI) ^ 2 +
      (-realEmb τ₁ D.b) * (realEmb τ₁ x.imJ) ^ 2 + (realEmb τ₁ D.a * realEmb τ₁ D.b) * (realEmb τ₁ x.imK) ^ 2 := by
    simp [QuatAlg.nrd, quatNrd]; ring
  have ha' := neg_pos.mpr ha; have hb' := neg_pos.mpr hb; have hab' := mul_pos_of_neg_of_neg ha hb
  refine lt_of_le_of_ne (by rw [hre]; positivity) (Ne.symm fun h0 ↦ hx ?_)
  rw [hre] at h0
  have h1 := sq_nonneg (realEmb τ₁ x.re); have h2 := mul_nonneg ha'.le (sq_nonneg (realEmb τ₁ x.imI))
  have h3 := mul_nonneg hb'.le (sq_nonneg (realEmb τ₁ x.imJ)); have h4 := mul_nonneg hab'.le (sq_nonneg (realEmb τ₁ x.imK))
  ext <;> apply (realEmb τ₁).injective <;> simp only [QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero,
    QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero, map_zero]
  · exact sq_eq_zero_iff.mp (by linarith)
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left ha'.ne')
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hb'.ne')
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hab'.ne')

/-- If `D` is ramified at least at one infinite place, it has no non-central parabolic/unipotent
elements (`(trd γ)² ≠ 4 nrd γ`). -/
theorem no_unipotent_of_ramInfPlace (D : QuatAlg F)
    (hram : ∃ τ₁ : InfinitePlace F, ¬ D.IsSplitAtInfPlace τ₁)
    {γ : D.Carrierˣ} (hnc : γ ∉ D.centerUnits) :
    (D.trd γ.val) ^ 2 ≠ 4 * D.nrd γ.val := by
  obtain ⟨τ₁, hτ₁⟩ := hram
  intro hsq
  let x : D.Carrier := ⟨0, γ.val.imI, γ.val.imJ, γ.val.imK⟩
  have hx0 : x ≠ 0 := fun h ↦ hnc (by
    have hre0 : γ.val.re ≠ 0 := fun hr ↦ γ.ne_zero (QuaternionAlgebra.ext hr
      (show γ.val.imI = 0 from congrArg QuaternionAlgebra.imI h)
      (show γ.val.imJ = 0 from congrArg QuaternionAlgebra.imJ h)
      (show γ.val.imK = 0 from congrArg QuaternionAlgebra.imK h))
    exact ⟨Units.mk0 γ.val.re hre0, Units.ext (QuaternionAlgebra.ext rfl
      (congrArg QuaternionAlgebra.imI h).symm (congrArg QuaternionAlgebra.imJ h).symm
      (congrArg QuaternionAlgebra.imK h).symm)⟩)
  have hnrd0 : D.nrd x = 0 := by
    have htr : D.trd γ.val = 2 * γ.val.re := rfl
    have hn : D.nrd γ.val = γ.val.re ^ 2 + D.nrd x := by simp [QuatAlg.nrd, quatNrd, x]; ring
    rw [htr, hn] at hsq; linear_combination -hsq / 4
  have hpos := nrd_pos_of_ramInfPlace D τ₁ hτ₁ hx0
  rw [hnrd0, map_zero] at hpos; exact lt_irrefl 0 hpos

lemma prod_realEmb_eq_norm' (x : F) :
    ∏ τ : InfinitePlace F, realEmb τ x = (Algebra.norm ℚ x : ℝ) := by
  have h : ((∏ w : InfinitePlace F, realEmb w x : ℝ) : ℂ) = ((Algebra.norm ℚ x : ℚ) : ℂ) := by
    rw [Complex.ofReal_prod]; simp only [realEmb, InfinitePlace.embedding_of_isReal_apply]
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ x), Algebra.norm_eq_prod_embeddings ℚ ℂ,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x)
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
    exact Fintype.prod_bijective InfinitePlace.embedding ⟨InfinitePlace.embedding_injective F, fun φ ↦
      ⟨InfinitePlace.mk φ, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩
      (fun w ↦ w.embedding x) (fun φ ↦ φ x) fun _ ↦ rfl
  exact_mod_cast h

omit [IsTotallyReal F] in
lemma exists_quatBox_denom (D : QuatAlg F) :
    ∃ d da' db' : 𝓞 F, d ≠ 0 ∧ (d : F) * D.a = da' ∧ (d : F) * D.b = db' := by
  obtain ⟨a₁, da, hda, ha_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 F) D.a
  obtain ⟨b₁, db, hdb, hb_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 F) D.b
  refine ⟨da * db, db * a₁, da * b₁,
    mul_ne_zero (nonZeroDivisors.ne_zero hda) (nonZeroDivisors.ne_zero hdb), ?_, ?_⟩
  · rw [← ha_eq]; push_cast; field_simp [IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hda]
  · rw [← hb_eq]; push_cast; field_simp [IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hdb]

def unitOfRamInfPlace (D : QuatAlg F) (τ₁ : InfinitePlace F)
    (hram : ¬ D.IsSplitAtInfPlace τ₁) {x : D.Carrier} (hx : x ≠ 0) : D.Carrierˣ :=
  have hnrd0 : D.nrd x ≠ 0 := fun h ↦ by
    have := nrd_pos_of_ramInfPlace D τ₁ hram hx; rw [h, map_zero] at this; exact lt_irrefl 0 this
  have hm1 : x * star x = (D.nrd x) • 1 := by ext <;> simp [QuatAlg.nrd, quatNrd, Algebra.smul_def] <;> ring
  have hm2 : star x * x = (D.nrd x) • 1 := by ext <;> simp [QuatAlg.nrd, quatNrd, Algebra.smul_def] <;> ring
  ⟨x, (D.nrd x)⁻¹ • star x,
    by rw [Algebra.mul_smul_comm, hm1, smul_smul, inv_mul_cancel₀ hnrd0, one_smul],
    by rw [Algebra.smul_mul_assoc, hm2, smul_smul, inv_mul_cancel₀ hnrd0, one_smul]⟩

lemma abs_realEmb_nrd_le (D : QuatAlg F) (d : 𝓞 F) (τ : InfinitePlace F)
    {v : Fin 4 → F} {r : ℝ} (hr : 0 < r) (hv : ∀ i : Fin 4, |realEmb τ (v i)| ≤ r) :
    |realEmb τ (D.nrd ⟨v 0, (d : F) * v 1, (d : F) * v 2, (d : F) ^ 2 * v 3⟩)| ≤
      (1 + |realEmb τ D.a| * (realEmb τ (d : F)) ^ 2 + |realEmb τ D.b| * (realEmb τ (d : F)) ^ 2 +
        |realEmb τ D.a * realEmb τ D.b| * (realEmb τ (d : F)) ^ 4) * r ^ 2 := by
  have hsq (i : Fin 4) : (realEmb τ (v i)) ^ 2 ≤ r ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos hr]; exact hv i)
  have hre : realEmb τ (D.nrd ⟨v 0, (d : F) * v 1, (d : F) * v 2, (d : F) ^ 2 * v 3⟩) =
      (realEmb τ (v 0)) ^ 2 - realEmb τ D.a * (realEmb τ (d : F)) ^ 2 * (realEmb τ (v 1)) ^ 2 -
        realEmb τ D.b * (realEmb τ (d : F)) ^ 2 * (realEmb τ (v 2)) ^ 2 +
        (realEmb τ D.a * realEmb τ D.b) * (realEmb τ (d : F)) ^ 4 * (realEmb τ (v 3)) ^ 2 := by
    simp [QuatAlg.nrd, quatNrd]; ring
  rw [hre]
  have htri : ∀ a b c e : ℝ, |a - b - c + e| ≤ |a| + |b| + |c| + |e| := fun a b c e ↦
    (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
  refine (htri _ _ _ _).trans ?_
  have ha0 : |(realEmb τ (v 0)) ^ 2| = (realEmb τ (v 0)) ^ 2 := abs_of_nonneg (sq_nonneg _)
  have ha1 : |realEmb τ D.a * (realEmb τ (d : F)) ^ 2 * (realEmb τ (v 1)) ^ 2| =
      |realEmb τ D.a| * (realEmb τ (d : F)) ^ 2 * (realEmb τ (v 1)) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (realEmb τ (d : F))), abs_of_nonneg (sq_nonneg (realEmb τ (v 1)))]
  have ha2 : |realEmb τ D.b * (realEmb τ (d : F)) ^ 2 * (realEmb τ (v 2)) ^ 2| =
      |realEmb τ D.b| * (realEmb τ (d : F)) ^ 2 * (realEmb τ (v 2)) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (realEmb τ (d : F))), abs_of_nonneg (sq_nonneg (realEmb τ (v 2)))]
  have ha3 : |(realEmb τ D.a * realEmb τ D.b) * (realEmb τ (d : F)) ^ 4 * (realEmb τ (v 3)) ^ 2| =
      |realEmb τ D.a * realEmb τ D.b| * (realEmb τ (d : F)) ^ 4 * (realEmb τ (v 3)) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (realEmb τ (d : F)) ^ 4),
      abs_of_nonneg (sq_nonneg (realEmb τ (v 3)))]
  rw [ha0, ha1, ha2, ha3]
  calc (realEmb τ (v 0)) ^ 2 + |realEmb τ D.a| * (realEmb τ (d : F)) ^ 2 * (realEmb τ (v 1)) ^ 2 +
        |realEmb τ D.b| * (realEmb τ (d : F)) ^ 2 * (realEmb τ (v 2)) ^ 2 +
        |realEmb τ D.a * realEmb τ D.b| * (realEmb τ (d : F)) ^ 4 * (realEmb τ (v 3)) ^ 2
      ≤ r ^ 2 + |realEmb τ D.a| * (realEmb τ (d : F)) ^ 2 * r ^ 2 +
        |realEmb τ D.b| * (realEmb τ (d : F)) ^ 2 * r ^ 2 +
        |realEmb τ D.a * realEmb τ D.b| * (realEmb τ (d : F)) ^ 4 * r ^ 2 :=
          add_le_add (add_le_add (add_le_add (hsq 0) (mul_le_mul_of_nonneg_left (hsq 1) (by positivity)))
            (mul_le_mul_of_nonneg_left (hsq 2) (by positivity)))
            (mul_le_mul_of_nonneg_left (hsq 3) (by positivity))
    _ = _ := by ring

omit [IsTotallyReal F] in
lemma exists_compact_quatBox_subset (D : QuatAlg F) (d da' db' : 𝓞 F)
    (hd : d ≠ 0) (hda' : (d : F) * D.a = da') (hdb' : (d : F) * D.b = db')
    (C_bd : ℝ) (hC_pos : 0 < C_bd) :
    ∃ C_comp : Set D.QuatAdelic, IsCompact C_comp ∧
      ∀ h_ad : D.QuatAdelic, (h_ad : D.AdelicRing) ∈ quatBoxSet D d hd →
        C_bd⁻¹ ≤ finIdeleNorm (D.adelicNrd h_ad) → h_ad ∈ C_comp := by
  let := (quatHomeo D).isEmbedding.t2Space
  let := isTopologicalRing_adelicRing D; let := continuousSMul_adelicRing D
  let Φd := quatScaleEquiv D d hd; let M₀ := quatBoxSet D d hd
  have hM₀_cpt : IsCompact M₀ := isCompact_quatBoxSet D d hd
  let N₀ : ℕ := Nat.factorial (max 1 (Nat.ceil C_bd))
  have hN₀_pos : 0 < N₀ := Nat.factorial_pos _
  let minv : New.𝔸f F := algebraMap F (New.𝔸f F) (N₀ : F)⁻¹
  refine ⟨Units.embedProduct D.AdelicRing ⁻¹'
      (M₀ ×ˢ (MulOpposite.opHomeomorph '' ((fun x ↦ minv • x) '' M₀))),
    Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hM₀_cpt.prod ((hM₀_cpt.image (continuous_const_smul minv)).image MulOpposite.opHomeomorph.continuous)),
    fun h_ad hh_M₀ hfin_lb ↦ ?_⟩
  have hy_Ô := nrd_mem_Ô_of_mem_quatBoxSet D d da' db' hd hda' hdb' hh_M₀
  have hy_int : D.adelicNrd h_ad ∈ integralFiniteIdeles (𝓞 F) F :=
    mem_integralFiniteIdeles.mpr (mem_integralAdeles.mpr fun v ↦ by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]; exact New.mem_Ô.mp hy_Ô v)
  let I := toIntegralIdeal ⟨D.adelicNrd h_ad, hy_int⟩
  have hI_le : Ideal.absNorm I.1 ≤ max 1 (Nat.ceil C_bd) := by
    have hI_real : (Ideal.absNorm I.1 : ℝ) = (finIdeleNorm (D.adelicNrd h_ad))⁻¹ := by
      rw [finIdeleNorm, inv_inv, ← coe_toIntegralIdeal ⟨D.adelicNrd h_ad, hy_int⟩,
        FractionalIdeal.coeIdeal_absNorm]; simp [I]
    rw [← Nat.ceil_natCast (R := ℝ) (Ideal.absNorm I.1)]
    exact le_max_of_le_right (Nat.ceil_mono (hI_real ▸ (inv_le_comm₀ (finIdeleNorm_pos _) hC_pos).mpr hfin_lb))
  have hI_pos : 0 < Ideal.absNorm I.1 :=
    Nat.pos_of_ne_zero fun h ↦ nonZeroDivisors.ne_zero I.2 (Ideal.absNorm_eq_zero_iff.mp h)
  have hN₀_mem_frac : (N₀ : F) ∈ ((toFractionalIdeal (D.adelicNrd h_ad) :
      (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hI_pos hI_le
    rw [← coe_toIntegralIdeal ⟨D.adelicNrd h_ad, hy_int⟩, FractionalIdeal.mem_coeIdeal]
    exact ⟨(N₀ : 𝓞 F), by simpa [N₀, hk] using I.1.mul_mem_right (k : 𝓞 F) (Ideal.absNorm_mem I.1), rfl⟩
  have hN₀_Ô : (algebraMap F (New.𝔸f F) (N₀ : F)) * ((D.adelicNrd h_ad)⁻¹ : (New.𝔸f F)ˣ).val ∈ New.Ô F := by
    rw [mul_comm]; refine New.mem_Ô.mpr fun v ↦ ?_
    rw [← HeightOneSpectrum.mem_adicCompletionIntegers]
    simpa using (mem_toFractionalIdeal_iff (D.adelicNrd h_ad)).mp hN₀_mem_frac v
  have hstar : h_ad.val * star h_ad.val = algebraMap (New.𝔸f F) D.AdelicRing (D.adelicNrd h_ad).val :=
    QuaternionAlgebra.mul_star_eq_coe h_ad.val
  have hinv_eq : (h_ad⁻¹ : D.QuatAdelic).val = ((D.adelicNrd h_ad)⁻¹ : (New.𝔸f F)ˣ).val • star h_ad.val := by
    have h1 := congrArg (fun z ↦ (h_ad⁻¹ : D.QuatAdelic).val * z) hstar
    have h2 : (h_ad⁻¹ : D.QuatAdelic).val * h_ad.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [← mul_assoc, h2, one_mul, show algebraMap (New.𝔸f F) D.AdelicRing (D.adelicNrd h_ad).val =
        (D.adelicNrd h_ad).val • (1 : D.AdelicRing) from Algebra.algebraMap_eq_smul_one _,
      Algebra.mul_smul_comm, mul_one] at h1
    have h3 := congrArg (fun z ↦ ((D.adelicNrd h_ad)⁻¹ : (New.𝔸f F)ˣ).val • z) h1
    rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, eq_comm] at h3
  have hh_inv : (h_ad⁻¹ : D.QuatAdelic).val ∈ (fun x ↦ minv • x) '' M₀ := by
    have hm1 : minv * algebraMap F (New.𝔸f F) (N₀ : F) = 1 := by
      dsimp [minv]; rw [← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN₀_pos.ne'), map_one]
    rw [show (h_ad⁻¹ : D.QuatAdelic).val = minv • ((algebraMap F (New.𝔸f F) (N₀ : F) *
        ((D.adelicNrd h_ad)⁻¹ : (New.𝔸f F)ˣ).val) • star h_ad.val) by rw [hinv_eq, smul_smul, ← mul_assoc, hm1, one_mul]]
    obtain ⟨w, hw, hw_eq⟩ := star_mem_quatBoxSet D d hd hh_M₀
    refine ⟨_, ?_, rfl⟩; rw [← hw_eq, ← map_smul Φd]; exact ⟨_, fun i ↦ mul_mem hN₀_Ô (hw i), rfl⟩
  exact ⟨hh_M₀, (h_ad⁻¹ : D.QuatAdelic).val, hh_inv, rfl⟩

lemma algEquiv_det_eq_quatNrd' {a b : ℝ}
    (φ : QuaternionAlgebra ℝ a 0 b ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (x : QuaternionAlgebra ℝ a 0 b) : (φ x).det = quatNrd x := by
  have hx : x ^ 2 - quatTrd x • x + quatNrd x • 1 = 0 := by
    rcases x with ⟨_, _, _, _⟩; ext <;> simp [quatTrd, quatNrd, pow_two] <;> ring
  have hM : (φ x) ^ 2 - quatTrd x • φ x + quatNrd x • 1 = 0 := by
    simpa [map_sub, map_add, map_pow, map_smul, map_one] using congrArg φ hx
  have hCH : (φ x) ^ 2 - (φ x).trace • φ x + (φ x).det • 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring
  have hlin : ((φ x).trace - quatTrd x) • φ x = ((φ x).det - quatNrd x) • 1 := by
    have h0 := congrArg₂ (· - ·) hM hCH; simp only [sub_zero] at h0
    rw [sub_smul, sub_smul]
    calc (φ x).trace • φ x - quatTrd x • φ x
        = (φ x ^ 2 - quatTrd x • φ x + quatNrd x • 1) -
          (φ x ^ 2 - (φ x).trace • φ x + (φ x).det • 1) +
          ((φ x).det • 1 - quatNrd x • 1) := by abel
      _ = (φ x).det • 1 - quatNrd x • 1 := by rw [h0, zero_add]
  by_cases h : (φ x).trace - quatTrd x = 0
  · rw [h, zero_smul] at hlin
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hlin
    simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    linarith
  · set r : ℝ := ((φ x).det - quatNrd x) / ((φ x).trace - quatTrd x)
    have hMr : φ x = r • 1 := by
      have := congrArg (((φ x).trace - quatTrd x)⁻¹ • ·) hlin
      simpa [smul_smul, h, r, div_eq_inv_mul] using this
    have hxr : x = r • (1 : QuaternionAlgebra ℝ a 0 b) :=
      φ.injective (by simpa [map_smul, map_one] using hMr)
    rw [hMr, hxr]; simp [quatNrd, pow_two]

lemma quatSpan_int_coord (u : Fin 4 → InfinitePlace F → ℝ)
    (hu : u ∈ Submodule.span ℤ (Set.range (quatRealBasis F))) :
    ∃ v : Fin 4 → 𝓞 F, ∀ i : Fin 4, (fun τ ↦ realEmb τ (v i : F)) = u i := by
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hu
  let eR := totallyRealMixedEquiv F
  let bF := (NumberField.mixedEmbedding.latticeBasis F).map eR.symm.toLinearEquiv
  have hi (i : Fin 4) : ∃ a : 𝓞 F, (fun τ ↦ realEmb τ (a : F)) = u i := by
    have hxi : u i ∈ Submodule.span ℤ (Set.range bF) := (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
      ⟨fun j ↦ k ⟨i, j⟩, by
        have hki := congrFun hk i
        rw [Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single i] at hki
        · simpa [quatRealBasis, bF, Pi.basis_apply, Finset.sum_apply] using hki
        · intro j _ hj; simp [quatRealBasis, Pi.basis_apply, hj]
        · intro h; exact absurd (Finset.mem_univ i) h⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hxi
    have hc' := congrArg eR hc
    simp only [bF, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      map_sum, map_zsmul, ContinuousLinearEquiv.apply_symm_apply] at hc'
    obtain ⟨a, ha⟩ := (NumberField.mixedEmbedding.mem_span_latticeBasis F).mp
      ((Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨c, hc'⟩)
    have ha' := congrArg eR.symm ha; rw [eR.symm_apply_apply] at ha'
    exact ⟨a, funext fun w ↦ by
      have hwa : (NumberField.mixedEmbedding F (a : F)).1 ⟨w, IsTotallyReal.isReal w⟩ = u i w := congrFun ha' w
      rwa [NumberField.mixedEmbedding.mixedEmbedding_apply_isReal] at hwa⟩
  choose v hv using hi; exact ⟨v, hv⟩

/-- Finiteness of the indefinite double-coset space `Dˣ(F)_+ \ Dˣ(𝔸_F^f) / K` for a Shimura-curve
quaternion algebra `D` (`[F : ℚ] ≥ 2`) and any open subgroup `K ≤ D.QuatAdelic`. -/
theorem finite_indefDoubleCoset (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) (hg : 2 ≤ Module.finrank ℚ F)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic)) :
    Finite (IndefDoubleCoset D τ₀ K) := by
  classical
  obtain ⟨τ₁, _, hram⟩ := exists_ramInfPlace_ne D τ₀ hcurve hg
  obtain ⟨d, da', db', hd, hda', hdb'⟩ := exists_quatBox_denom D
  let := isTopologicalRing_adelicRing D
  let Φd := quatScaleEquiv D d hd
  let R : ℝ := quatBoxRadius F; have hRpos : 0 < R := quatBoxRadius_pos F
  let Kτ (τ : InfinitePlace F) : ℝ := 1 + |realEmb τ D.a| * (realEmb τ (d : F)) ^ 2 +
    |realEmb τ D.b| * (realEmb τ (d : F)) ^ 2 + |realEmb τ D.a * realEmb τ D.b| * (realEmb τ (d : F)) ^ 4
  have hKτ_pos (τ : InfinitePlace F) : 0 < Kτ τ := by dsimp [Kτ]; positivity
  let C₁ : ℝ := (∑ τ : InfinitePlace F, Kτ τ) * R ^ 2
  have hC₁pos : 0 < C₁ := mul_pos (Finset.sum_pos (fun τ _ ↦ hKτ_pos τ) Finset.univ_nonempty) (sq_pos_of_pos hRpos)
  let n : ℕ := Fintype.card (InfinitePlace F)
  obtain ⟨C_comp, hC_cpt, hC_mem⟩ := exists_compact_quatBox_subset D d da' db' hd hda' hdb' (C₁ ^ n) (pow_pos hC₁pos n)
  have hcov : ∀ g : D.QuatAdelic, ∃ γ : D.Carrierˣ, D.diagEmb γ * g ∈ C_comp := fun g ↦ by
    let y_f : ℝ := finIdeleNorm (D.adelicNrd g); have hy_pos : 0 < y_f := finIdeleNorm_pos _
    let r : ℝ := R * y_f ^ (1 / (2 * (n : ℝ))); have hr_pos : 0 < r := mul_pos hRpos (Real.rpow_pos_of_pos hy_pos _)
    obtain ⟨v, hv0, hv_M₀, hv_bd⟩ := exists_minkowski_coord D d hd g
    let γ_val : D.Carrier := ⟨v 0, (d : F) * v 1, (d : F) * v 2, (d : F) ^ 2 * v 3⟩
    have hγ0 : γ_val ≠ 0 := fun h ↦ hv0 (funext fun i ↦ by
      have hre := congrArg QuaternionAlgebra.re h; have hi := congrArg QuaternionAlgebra.imI h
      have hj := congrArg QuaternionAlgebra.imJ h; have hk := congrArg QuaternionAlgebra.imK h
      fin_cases i <;> simp_all [γ_val])
    let γ := unitOfRamInfPlace D τ₁ hram hγ0
    have hnrd0 : D.nrd γ.val ≠ 0 := fun h ↦ by
      have := nrd_pos_of_ramInfPlace D τ₁ hram hγ0; change D.nrd γ_val = 0 at h; rw [h, map_zero] at this; exact lt_irrefl 0 this
    have hnrd_bd (τ : InfinitePlace F) : |realEmb τ (D.nrd γ.val)| ≤ C₁ * y_f ^ (1 / (n : ℝ)) := by
      have habs := abs_realEmb_nrd_le D d τ hr_pos fun i ↦ (hv_bd i τ).le
      have hr2 : r ^ 2 = R ^ 2 * y_f ^ (1 / (n : ℝ)) := by
        dsimp [r]; rw [mul_pow, ← Real.rpow_natCast (y_f ^ _), ← Real.rpow_mul hy_pos.le]; congr 2; ring
      calc |realEmb τ (D.nrd γ.val)| ≤ Kτ τ * r ^ 2 := habs
        _ ≤ (∑ τ' : InfinitePlace F, Kτ τ') * r ^ 2 :=
            mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun τ' _ ↦ (hKτ_pos τ').le) (Finset.mem_univ τ)) (sq_nonneg _)
        _ = C₁ * y_f ^ (1 / (n : ℝ)) := by rw [hr2]; dsimp [C₁]; ring
    have hnorm_le : |(Algebra.norm ℚ (D.nrd γ.val) : ℝ)| ≤ C₁ ^ n * y_f := by
      rw [← prod_realEmb_eq_norm', Finset.abs_prod]
      calc ∏ τ : InfinitePlace F, |realEmb τ (D.nrd γ.val)|
          ≤ ∏ _τ : InfinitePlace F, C₁ * y_f ^ (1 / (n : ℝ)) := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun τ _ ↦ hnrd_bd τ
        _ = C₁ ^ n * y_f := by rw [Finset.prod_const, Finset.card_univ, mul_pow, ← Real.rpow_natCast (y_f ^ _),
            ← Real.rpow_mul hy_pos.le, one_div_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Real.rpow_one]
    have h_ad_M₀ : ((D.diagEmb γ * g : D.QuatAdelic) : D.AdelicRing) ∈ quatBoxSet D d hd := by
      have hΦv : Φd (fun i ↦ algebraMap F (New.𝔸f F) (v i)) = (D.diagEmb γ : D.AdelicRing) := by
        ext <;> simp [Φd, quatScaleEquiv, γ, unitOfRamInfPlace, γ_val, QuatAlg.diagEmb, quatMap]
      change (D.diagEmb γ : D.AdelicRing) * g.val ∈ quatBoxSet D d hd; rwa [← hΦv]
    have hfin_lb : (C₁ ^ n)⁻¹ ≤ finIdeleNorm (D.adelicNrd (D.diagEmb γ * g)) := by
      have hnrd_eq : D.adelicNrd (D.diagEmb γ * g) = New.principalIdele (Units.mk0 (D.nrd γ.val) hnrd0) * D.adelicNrd g := by
        apply Units.ext; change quatNrd (quatMap (algebraMap F (New.𝔸f F)) γ.val * g.val) =
          algebraMap F (New.𝔸f F) (D.nrd γ.val) * quatNrd g.val
        rw [map_mul]; congr 1; simp [QuatAlg.nrd, quatNrd, quatMap]
      have hpf := finIdeleNorm_principal_mul_norm (Units.mk0 (D.nrd γ.val) hnrd0)
      have hnorm_pos : 0 < |(Algebra.norm ℚ (D.nrd γ.val) : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hnrd0))
      rw [hnrd_eq, finIdeleNorm_mul, show finIdeleNorm (New.principalIdele (Units.mk0 (D.nrd γ.val) hnrd0)) =
          |(Algebra.norm ℚ (D.nrd γ.val) : ℝ)|⁻¹ from eq_inv_of_mul_eq_one_left hpf]
      calc (C₁ ^ n)⁻¹ = (C₁ ^ n * y_f)⁻¹ * y_f := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hy_pos.ne', mul_one]
        _ ≤ |(Algebra.norm ℚ (D.nrd γ.val) : ℝ)|⁻¹ * y_f := mul_le_mul_of_nonneg_right (inv_anti₀ hnorm_pos hnorm_le) hy_pos.le
    exact ⟨γ, hC_mem _ h_ad_M₀ hfin_lb⟩
  obtain ⟨R_fin, hR_cov⟩ := hC_cpt.elim_finite_subcover (fun r : C_comp ↦ (r.1 * ·) '' (K : Set D.QuatAdelic))
    (fun r ↦ isOpenMap_mul_left r.1 _ hopen) fun r hr ↦ Set.mem_iUnion.mpr ⟨⟨r, hr⟩, 1, K.one_mem, mul_one r⟩
  have hfin_quat : Finite (QuatDoubleCoset D K) := by
    refine Set.finite_univ_iff.mp (Set.Finite.subset (R_fin.finite_toSet.image
      fun r : C_comp ↦ Quotient.mk (quatDoubleCosetSetoid D K) r.1) fun q _ ↦ ?_)
    obtain ⟨γ, hγ⟩ := hcov q.out; obtain ⟨r, hr, k, hk, hrk⟩ := Set.mem_iUnion₂.mp (hR_cov hγ)
    refine ⟨r, hr, ?_⟩; rw [← Quotient.out_eq q, eq_comm]
    exact Quotient.sound ⟨γ, ⟨k⁻¹, K.inv_mem hk⟩, by simpa [mul_assoc] using congrArg (· * k⁻¹) hrk⟩
  let φ : IndefDoubleCoset D τ₀ K → QuatDoubleCoset D K × Bool := fun q ↦
    (Quotient.mk (quatDoubleCosetSetoid D K) q.out,
      decide (0 < realEmb τ₀ (D.nrd (Classical.choose (quatDoubleCoset_eq_exists (D := D) (K := K) q.out)).val)))
  refine Finite.of_injective φ fun q₁ q₂ h ↦ ?_
  have hq : Quotient.mk (quatDoubleCosetSetoid D K) q₁.out = Quotient.mk (quatDoubleCosetSetoid D K) q₂.out := congrArg Prod.fst h
  have hb := congrArg Prod.snd h
  obtain ⟨u₁, hu₁⟩ := Classical.choose_spec (quatDoubleCoset_eq_exists (D := D) (K := K) q₁.out)
  obtain ⟨u₂, hu₂⟩ := Classical.choose_spec (quatDoubleCoset_eq_exists (D := D) (K := K) q₂.out)
  set γ₁ := Classical.choose (quatDoubleCoset_eq_exists (D := D) (K := K) q₁.out)
  set γ₂ := Classical.choose (quatDoubleCoset_eq_exists (D := D) (K := K) q₂.out)
  have hb' : decide (0 < realEmb τ₀ (D.nrd γ₁.val)) = decide (0 < realEmb τ₀ (D.nrd γ₂.val)) := hb
  have hn1 : realEmb τ₀ (D.nrd γ₁.val) ≠ 0 := (map_ne_zero _).mpr fun h0 ↦ by
    have := congrArg D.nrd (Units.mul_inv γ₁); rw [map_mul, h0, zero_mul, map_one] at this; exact zero_ne_one this
  have hn2 : realEmb τ₀ (D.nrd γ₂.val) ≠ 0 := (map_ne_zero _).mpr fun h0 ↦ by
    have := congrArg D.nrd (Units.mul_inv γ₂); rw [map_mul, h0, zero_mul, map_one] at this; exact zero_ne_one this
  have hpos : 0 < realEmb τ₀ (D.nrd (γ₂ * γ₁⁻¹).val) := by
    have hinv : D.nrd γ₁⁻¹.val = (D.nrd γ₁.val)⁻¹ := eq_inv_of_mul_eq_one_right
      (show D.nrd γ₁.val * D.nrd γ₁⁻¹.val = 1 from by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one])
    rw [Units.val_mul, map_mul, hinv, map_mul, map_inv₀]
    rcases lt_or_gt_of_ne hn1 with h1 | h1 <;> rcases lt_or_gt_of_ne hn2 with h2 | h2
    · exact mul_pos_of_neg_of_neg h2 (inv_lt_zero.mpr h1)
    · simp [h1.not_gt, h2] at hb'
    · simp [h1, h2.not_gt] at hb'
    · exact mul_pos h2 (inv_pos.mpr h1)
  rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
  refine Quotient.sound ⟨⟨γ₂ * γ₁⁻¹, hpos⟩, ⟨u₁⁻¹ * u₂, K.mul_mem (K.inv_mem u₁.2) u₂.2⟩, ?_⟩
  rw [hu₂, hu₁, hq]; simp [map_mul, map_inv, mul_assoc]


end Lib.HilbertGalois
