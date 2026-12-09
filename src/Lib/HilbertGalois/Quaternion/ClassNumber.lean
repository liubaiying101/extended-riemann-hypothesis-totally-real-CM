module

public import Lib.HilbertGalois.Quaternion.CompactCover
import Lib.Adelic.Adeles.AdditiveCharacter
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralIdeal

/-!
# Finite class number for definite quaternion algebras

Re-exports `QuatAlg.isOpen_adelicOrderUnits` and `QuatAlg.isCompact_adelicOrderUnits` (via
`CompactCover` → `AdelicOrder`) and proves `QuatAlg.finite_quatDoubleCoset_of_definite`:
finiteness of `Dˣ(F) \ Dˣ(𝔸_F^f) / K` for any open subgroup `K ≤ D.QuatAdelic` when
`D.IsDefiniteQuat`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F]

/-- **Finiteness of class number for definite quaternion algebras**: for `D.IsDefiniteQuat` and any
open subgroup `K ≤ D.QuatAdelic`, the double-coset space `Dˣ(F) \ Dˣ(𝔸_F^f) / K` is finite. -/
theorem QuatAlg.finite_quatDoubleCoset_of_definite [NumberField.IsTotallyReal F]
    (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic)) :
    Finite (QuatDoubleCoset D K) := by
  classical
  let := (quatHomeo D).isEmbedding.t2Space
  let := isTopologicalRing_adelicRing D; let := continuousSMul_adelicRing D
  obtain ⟨a₁, da, hda, ha_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 F) D.a
  obtain ⟨b₁, db, hdb, hb_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 F) D.b
  let d : 𝓞 F := da * db
  have hd : d ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero hda) (nonZeroDivisors.ne_zero hdb)
  have hdF : (d : F) ≠ 0 := by exact_mod_cast hd
  let da' : 𝓞 F := db * a₁; let db' : 𝓞 F := da * b₁
  have hda' : (d : F) * D.a = da' := by
    rw [← ha_eq]; push_cast [d, da']
    field_simp [IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hda]
  have hdb' : (d : F) * D.b = db' := by
    rw [← hb_eq]; push_cast [d, db']
    field_simp [IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hdb]
  let Φd := quatScaleEquiv D d hd
  let M₀ := quatBoxSet D d hd
  have hM₀_cpt : IsCompact M₀ := isCompact_quatBoxSet D d hd
  let R : ℝ := quatBoxRadius F
  have hRpos : 0 < R := quatBoxRadius_pos F
  let Kτ (τ : InfinitePlace F) : ℝ :=
    1 + (-realEmb τ D.a) * (realEmb τ (d : F)) ^ 2 + (-realEmb τ D.b) * (realEmb τ (d : F)) ^ 2 +
      (realEmb τ D.a * realEmb τ D.b) * (realEmb τ (d : F)) ^ 4
  have hKτ_pos (τ : InfinitePlace F) : 0 < Kτ τ := by
    have hle : realEmb τ D.a ≤ 0 ∧ realEmb τ D.b ≤ 0 := by simpa [D.isSplitAtInfPlace_iff τ] using hdef τ
    have ha : realEmb τ D.a < 0 := lt_of_le_of_ne hle.1 ((map_ne_zero _).mpr D.ha)
    have hb : realEmb τ D.b < 0 := lt_of_le_of_ne hle.2 ((map_ne_zero _).mpr D.hb)
    have : 0 < -realEmb τ D.a := neg_pos.mpr ha
    have : 0 < -realEmb τ D.b := neg_pos.mpr hb
    have : 0 < realEmb τ D.a * realEmb τ D.b := mul_pos_of_neg_of_neg ha hb
    dsimp [Kτ]; positivity
  let C₁ : ℝ := (∑ τ : InfinitePlace F, Kτ τ) * R ^ 2
  have hC₁pos : 0 < C₁ := mul_pos (Finset.sum_pos (fun τ _ ↦ hKτ_pos τ) Finset.univ_nonempty) (sq_pos_of_pos hRpos)
  let n : ℕ := Fintype.card (InfinitePlace F)
  let N₀ : ℕ := Nat.factorial (max 1 (Nat.ceil (C₁ ^ n)))
  have hN₀_pos : 0 < N₀ := Nat.factorial_pos _
  let minv : New.𝔸f F := algebraMap F (New.𝔸f F) (N₀ : F)⁻¹
  let C_comp : Set D.QuatAdelic := Units.embedProduct D.AdelicRing ⁻¹'
    (M₀ ×ˢ (MulOpposite.opHomeomorph '' ((fun x ↦ minv • x) '' M₀)))
  have hC_cpt : IsCompact C_comp := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hM₀_cpt.prod ((hM₀_cpt.image (continuous_const_smul minv)).image MulOpposite.opHomeomorph.continuous))
  have hcov : ∀ g : D.QuatAdelic, ∃ γ : D.Carrierˣ, D.diagEmb γ * g ∈ C_comp := fun g ↦ by
    let y_f : ℝ := finIdeleNorm (D.adelicNrd g)
    have hy_pos : 0 < y_f := finIdeleNorm_pos _
    let r : ℝ := R * y_f ^ (1 / (2 * (n : ℝ)))
    have hr_pos : 0 < r := mul_pos hRpos (Real.rpow_pos_of_pos hy_pos _)
    obtain ⟨v, hv0, hv_M₀, hv_bd⟩ := exists_minkowski_coord D d hd g
    let γ_val : D.Carrier := ⟨v 0, (d : F) * v 1, (d : F) * v 2, (d : F) ^ 2 * v 3⟩
    have hγ0 : γ_val ≠ 0 := fun h ↦ hv0 (funext fun i ↦ by
      have hre := congrArg QuaternionAlgebra.re h; have hi := congrArg QuaternionAlgebra.imI h
      have hj := congrArg QuaternionAlgebra.imJ h; have hk := congrArg QuaternionAlgebra.imK h
      fin_cases i <;> simp_all [γ_val])
    have hγ_nrd_pos : ∀ τ : InfinitePlace F, 0 < realEmb τ (D.nrd γ_val) := fun τ ↦ by
      have hle : realEmb τ D.a ≤ 0 ∧ realEmb τ D.b ≤ 0 := by simpa [D.isSplitAtInfPlace_iff τ] using hdef τ
      have ha : realEmb τ D.a < 0 := lt_of_le_of_ne hle.1 ((map_ne_zero _).mpr D.ha)
      have hb : realEmb τ D.b < 0 := lt_of_le_of_ne hle.2 ((map_ne_zero _).mpr D.hb)
      have hre : realEmb τ (D.nrd γ_val) = (realEmb τ γ_val.re) ^ 2 + (-realEmb τ D.a) * (realEmb τ γ_val.imI) ^ 2 +
          (-realEmb τ D.b) * (realEmb τ γ_val.imJ) ^ 2 + (realEmb τ D.a * realEmb τ D.b) * (realEmb τ γ_val.imK) ^ 2 := by
        simp [QuatAlg.nrd, quatNrd]; ring
      have hnn : 0 ≤ realEmb τ (D.nrd γ_val) := by
        have := neg_pos.mpr ha; have := neg_pos.mpr hb; have := mul_pos_of_neg_of_neg ha hb; rw [hre]; positivity
      refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ hγ0 ?_)
      rw [hre] at h0
      have h1 : (realEmb τ γ_val.re) ^ 2 = 0 := by
        linarith [mul_nonneg (neg_pos.mpr ha).le (sq_nonneg (realEmb τ γ_val.imI)),
          mul_nonneg (neg_pos.mpr hb).le (sq_nonneg (realEmb τ γ_val.imJ)),
          mul_nonneg (mul_pos_of_neg_of_neg ha hb).le (sq_nonneg (realEmb τ γ_val.imK)), sq_nonneg (realEmb τ γ_val.re)]
      have h2 : (-realEmb τ D.a) * (realEmb τ γ_val.imI) ^ 2 = 0 := by
        linarith [mul_nonneg (neg_pos.mpr ha).le (sq_nonneg (realEmb τ γ_val.imI)),
          mul_nonneg (neg_pos.mpr hb).le (sq_nonneg (realEmb τ γ_val.imJ)),
          mul_nonneg (mul_pos_of_neg_of_neg ha hb).le (sq_nonneg (realEmb τ γ_val.imK)), sq_nonneg (realEmb τ γ_val.re)]
      have h3 : (-realEmb τ D.b) * (realEmb τ γ_val.imJ) ^ 2 = 0 := by
        linarith [mul_nonneg (neg_pos.mpr ha).le (sq_nonneg (realEmb τ γ_val.imI)),
          mul_nonneg (neg_pos.mpr hb).le (sq_nonneg (realEmb τ γ_val.imJ)),
          mul_nonneg (mul_pos_of_neg_of_neg ha hb).le (sq_nonneg (realEmb τ γ_val.imK)), sq_nonneg (realEmb τ γ_val.re)]
      have h4 : (realEmb τ D.a * realEmb τ D.b) * (realEmb τ γ_val.imK) ^ 2 = 0 := by
        linarith [mul_nonneg (neg_pos.mpr ha).le (sq_nonneg (realEmb τ γ_val.imI)),
          mul_nonneg (neg_pos.mpr hb).le (sq_nonneg (realEmb τ γ_val.imJ)), sq_nonneg (realEmb τ γ_val.re)]
      ext <;> apply (realEmb τ).injective <;> simp only [QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero,
        QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero, map_zero]
      · exact sq_eq_zero_iff.mp h1
      · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left (by linarith))
      · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h3).resolve_left (by linarith))
      · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h4).resolve_left (mul_pos_of_neg_of_neg ha hb).ne')
    have hnrd0 : D.nrd γ_val ≠ 0 := fun h ↦ by
      obtain ⟨τ₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
      have := hγ_nrd_pos τ₀; rw [h, map_zero] at this; exact lt_irrefl 0 this
    have hmul_star : γ_val * star γ_val = (D.nrd γ_val) • 1 := by
      ext <;> simp [QuatAlg.nrd, quatNrd, Algebra.smul_def] <;> ring
    have hstar_mul : star γ_val * γ_val = (D.nrd γ_val) • 1 := by
      ext <;> simp [QuatAlg.nrd, quatNrd, Algebra.smul_def] <;> ring
    let γ : D.Carrierˣ :=
      ⟨γ_val, (D.nrd γ_val)⁻¹ • star γ_val, by
        rw [Algebra.mul_smul_comm, hmul_star, smul_smul, inv_mul_cancel₀ hnrd0, one_smul], by
        rw [Algebra.smul_mul_assoc, hstar_mul, smul_smul, inv_mul_cancel₀ hnrd0, one_smul]⟩
    let h_ad : D.QuatAdelic := D.diagEmb γ * g
    have hh_M₀ : (h_ad : D.AdelicRing) ∈ M₀ := by
      have hΦv : Φd (fun i ↦ algebraMap F (New.𝔸f F) (v i)) = (D.diagEmb γ : D.AdelicRing) := by
        ext <;> simp [Φd, quatScaleEquiv, γ, γ_val, QuatAlg.diagEmb, quatMap]
      change (D.diagEmb γ : D.AdelicRing) * g.val ∈ M₀
      rwa [← hΦv]
    have hnrd_bd (τ : InfinitePlace F) : realEmb τ (D.nrd γ.val) ≤ C₁ * y_f ^ (1 / (n : ℝ)) := by
      have hcoord (i : Fin 4) : (realEmb τ (v i)) ^ 2 ≤ r ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hr_pos]; exact (hv_bd i τ).le)
      have hle : realEmb τ D.a ≤ 0 ∧ realEmb τ D.b ≤ 0 := by simpa [D.isSplitAtInfPlace_iff τ] using hdef τ
      have ha : realEmb τ D.a < 0 := lt_of_le_of_ne hle.1 ((map_ne_zero _).mpr D.ha)
      have hb : realEmb τ D.b < 0 := lt_of_le_of_ne hle.2 ((map_ne_zero _).mpr D.hb)
      have hre : realEmb τ (D.nrd γ.val) = (realEmb τ (v 0)) ^ 2 +
          (-realEmb τ D.a) * (realEmb τ (d : F)) ^ 2 * (realEmb τ (v 1)) ^ 2 +
          (-realEmb τ D.b) * (realEmb τ (d : F)) ^ 2 * (realEmb τ (v 2)) ^ 2 +
          (realEmb τ D.a * realEmb τ D.b) * (realEmb τ (d : F)) ^ 4 * (realEmb τ (v 3)) ^ 2 := by
        simp [γ, γ_val, QuatAlg.nrd, quatNrd]; ring
      have hK_le : realEmb τ (D.nrd γ.val) ≤ Kτ τ * r ^ 2 := by
        have ha' : 0 ≤ -realEmb τ D.a * (realEmb τ (d : F)) ^ 2 := mul_nonneg (neg_pos.mpr ha).le (sq_nonneg _)
        have hb' : 0 ≤ -realEmb τ D.b * (realEmb τ (d : F)) ^ 2 := mul_nonneg (neg_pos.mpr hb).le (sq_nonneg _)
        have hab' : 0 ≤ realEmb τ D.a * realEmb τ D.b * (realEmb τ (d : F)) ^ 4 := mul_nonneg (mul_pos_of_neg_of_neg ha hb).le (by positivity)
        rw [hre]; dsimp [Kτ]; nlinarith [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
      have hr2 : r ^ 2 = R ^ 2 * y_f ^ (1 / (n : ℝ)) := by
        dsimp [r]; rw [mul_pow, ← Real.rpow_natCast (y_f ^ _), ← Real.rpow_mul hy_pos.le]; congr 2; ring
      have hK_sum : Kτ τ ≤ ∑ τ' : InfinitePlace F, Kτ τ' :=
        Finset.single_le_sum (fun τ' _ ↦ (hKτ_pos τ').le) (Finset.mem_univ τ)
      calc realEmb τ (D.nrd γ.val) ≤ Kτ τ * r ^ 2 := hK_le
        _ ≤ (∑ τ' : InfinitePlace F, Kτ τ') * r ^ 2 := mul_le_mul_of_nonneg_right hK_sum (sq_nonneg _)
        _ = C₁ * y_f ^ (1 / (n : ℝ)) := by rw [hr2]; dsimp [C₁]; ring
    have hnorm_le : |(Algebra.norm ℚ (D.nrd γ.val) : ℝ)| ≤ C₁ ^ n * y_f := by
      have hprod : ∏ τ : InfinitePlace F, realEmb τ (D.nrd γ.val) = (Algebra.norm ℚ (D.nrd γ.val) : ℝ) := by
        have h : ((∏ w : InfinitePlace F, realEmb w (D.nrd γ.val) : ℝ) : ℂ) = ((Algebra.norm ℚ (D.nrd γ.val) : ℚ) : ℂ) := by
          rw [Complex.ofReal_prod]; simp only [realEmb, InfinitePlace.embedding_of_isReal_apply]
          rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ (D.nrd γ.val)), Algebra.norm_eq_prod_embeddings ℚ ℂ,
            ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ (D.nrd γ.val))
              (fun σ : F →ₐ[ℚ] ℂ ↦ σ (D.nrd γ.val)) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
          exact Fintype.prod_bijective InfinitePlace.embedding ⟨InfinitePlace.embedding_injective F, fun φ ↦
            ⟨InfinitePlace.mk φ, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩
            (fun w ↦ w.embedding (D.nrd γ.val)) (fun φ ↦ φ (D.nrd γ.val)) fun _ ↦ rfl
        exact_mod_cast h
      have hpos_prod : 0 < (Algebra.norm ℚ (D.nrd γ.val) : ℝ) := hprod ▸ Finset.prod_pos fun τ _ ↦ hγ_nrd_pos τ
      rw [abs_of_pos hpos_prod, ← hprod]
      calc ∏ τ : InfinitePlace F, realEmb τ (D.nrd γ.val)
          ≤ ∏ _τ : InfinitePlace F, C₁ * y_f ^ (1 / (n : ℝ)) :=
            Finset.prod_le_prod₀ (fun τ _ ↦ (hγ_nrd_pos τ).le) fun τ _ ↦ hnrd_bd τ
        _ = C₁ ^ n * y_f := by
            rw [Finset.prod_const, Finset.card_univ, mul_pow, ← Real.rpow_natCast (y_f ^ _), ← Real.rpow_mul hy_pos.le,
              one_div_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Real.rpow_one]
    have hfin_lb : (C₁ ^ n)⁻¹ ≤ finIdeleNorm (D.adelicNrd h_ad) := by
      have hnrd_eq : D.adelicNrd h_ad = New.principalIdele (Units.mk0 (D.nrd γ.val) hnrd0) * D.adelicNrd g := by
        apply Units.ext
        change quatNrd (quatMap (algebraMap F (New.𝔸f F)) γ.val * g.val) =
          algebraMap F (New.𝔸f F) (D.nrd γ.val) * quatNrd g.val
        rw [map_mul]; congr 1; simp [QuatAlg.nrd, quatNrd, quatMap]
      rw [hnrd_eq, finIdeleNorm_mul]
      have hpf := finIdeleNorm_principal_mul_norm (Units.mk0 (D.nrd γ.val) hnrd0)
      have hnorm_pos : 0 < |(Algebra.norm ℚ (D.nrd γ.val) : ℝ)| :=
        abs_pos.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hnrd0))
      rw [show finIdeleNorm (New.principalIdele (Units.mk0 (D.nrd γ.val) hnrd0)) =
          |(Algebra.norm ℚ (D.nrd γ.val) : ℝ)|⁻¹ from eq_inv_of_mul_eq_one_left hpf]
      calc (C₁ ^ n)⁻¹ = (C₁ ^ n * y_f)⁻¹ * y_f := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hy_pos.ne', mul_one]
        _ ≤ |(Algebra.norm ℚ (D.nrd γ.val) : ℝ)|⁻¹ * y_f :=
            mul_le_mul_of_nonneg_right (inv_anti₀ hnorm_pos hnorm_le) hy_pos.le
    have hy_Ô : (D.adelicNrd h_ad : (New.𝔸f F)ˣ).val ∈ New.Ô F :=
      nrd_mem_Ô_of_mem_quatBoxSet D d da' db' hd hda' hdb' hh_M₀
    have hy_int : D.adelicNrd h_ad ∈ integralFiniteIdeles (𝓞 F) F :=
      mem_integralFiniteIdeles.mpr (mem_integralAdeles.mpr fun v ↦ by
        rw [HeightOneSpectrum.mem_adicCompletionIntegers]; exact New.mem_Ô.mp hy_Ô v)
    let I := toIntegralIdeal ⟨D.adelicNrd h_ad, hy_int⟩
    have hI_le : Ideal.absNorm I.1 ≤ max 1 (Nat.ceil (C₁ ^ n)) := by
      have hI_real : (Ideal.absNorm I.1 : ℝ) = (finIdeleNorm (D.adelicNrd h_ad))⁻¹ := by
        rw [finIdeleNorm, inv_inv, ← coe_toIntegralIdeal ⟨D.adelicNrd h_ad, hy_int⟩, FractionalIdeal.coeIdeal_absNorm]; simp [I]
      have hle_real : (Ideal.absNorm I.1 : ℝ) ≤ C₁ ^ n := by
        rw [hI_real]; exact (inv_le_comm₀ (finIdeleNorm_pos _) (pow_pos hC₁pos n)).mpr hfin_lb
      rw [← Nat.ceil_natCast (R := ℝ) (Ideal.absNorm I.1)]
      exact le_max_of_le_right (Nat.ceil_mono hle_real)
    have hI_pos : 0 < Ideal.absNorm I.1 :=
      Nat.pos_of_ne_zero fun h ↦ nonZeroDivisors.ne_zero I.2 (Ideal.absNorm_eq_zero_iff.mp h)
    have hN₀_mem : ((N₀ : ℕ) : 𝓞 F) ∈ I.1 := by
      obtain ⟨k, hk⟩ := Nat.dvd_factorial hI_pos hI_le
      simpa [N₀, hk] using I.1.mul_mem_right (k : 𝓞 F) (Ideal.absNorm_mem I.1)
    have hN₀_mem_frac : (N₀ : F) ∈ ((toFractionalIdeal (D.adelicNrd h_ad) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [← coe_toIntegralIdeal ⟨D.adelicNrd h_ad, hy_int⟩, FractionalIdeal.mem_coeIdeal]
      exact ⟨(N₀ : 𝓞 F), hN₀_mem, rfl⟩
    have hN₀_Ô : (algebraMap F (New.𝔸f F) (N₀ : F)) * ((D.adelicNrd h_ad)⁻¹ : (New.𝔸f F)ˣ).val ∈ New.Ô F := by
      rw [mul_comm]; refine New.mem_Ô.mpr fun v ↦ ?_
      rw [← HeightOneSpectrum.mem_adicCompletionIntegers]
      simpa using (mem_toFractionalIdeal_iff (D.adelicNrd h_ad)).mp hN₀_mem_frac v
    have hh_inv : (h_ad⁻¹ : D.QuatAdelic).val ∈ (fun x ↦ minv • x) '' M₀ := by
      have hstar : (h_ad.val) * star h_ad.val = algebraMap (New.𝔸f F) D.AdelicRing (D.adelicNrd h_ad).val :=
        QuaternionAlgebra.mul_star_eq_coe h_ad.val
      have hinv_eq : (h_ad⁻¹ : D.QuatAdelic).val = ((D.adelicNrd h_ad)⁻¹ : (New.𝔸f F)ˣ).val • star h_ad.val := by
        have h1 := congrArg (fun z ↦ (h_ad⁻¹ : D.QuatAdelic).val * z) hstar
        have h2 : (h_ad⁻¹ : D.QuatAdelic).val * h_ad.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        rw [← mul_assoc, h2, one_mul, show algebraMap (New.𝔸f F) D.AdelicRing (D.adelicNrd h_ad).val =
            (D.adelicNrd h_ad).val • (1 : D.AdelicRing) from Algebra.algebraMap_eq_smul_one _,
          Algebra.mul_smul_comm, mul_one] at h1
        have h3 := congrArg (fun z ↦ ((D.adelicNrd h_ad)⁻¹ : (New.𝔸f F)ˣ).val • z) h1
        rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, eq_comm] at h3
      have hminv_eq : (h_ad⁻¹ : D.QuatAdelic).val =
          minv • ((algebraMap F (New.𝔸f F) (N₀ : F) * ((D.adelicNrd h_ad)⁻¹ : (New.𝔸f F)ˣ).val) • star h_ad.val) := by
        rw [hinv_eq, smul_smul, ← mul_assoc]
        have hN₀F : (N₀ : F) ≠ 0 := Nat.cast_ne_zero.mpr hN₀_pos.ne'
        have hm1 : minv * algebraMap F (New.𝔸f F) (N₀ : F) = 1 := by
          dsimp [minv]; rw [← map_mul, inv_mul_cancel₀ hN₀F, map_one]
        rw [hm1, one_mul]
      rw [hminv_eq]; refine ⟨_, ?_, rfl⟩
      obtain ⟨w, hw, hw_eq⟩ := star_mem_quatBoxSet D d hd hh_M₀
      rw [← hw_eq, ← map_smul Φd]
      exact ⟨_, fun i ↦ mul_mem hN₀_Ô (hw i), rfl⟩
    exact ⟨γ, hh_M₀, (h_ad⁻¹ : D.QuatAdelic).val, hh_inv, rfl⟩
  obtain ⟨R_fin, hR_cov⟩ := hC_cpt.elim_finite_subcover
    (fun r : C_comp ↦ (r.1 * ·) '' (K : Set D.QuatAdelic))
    (fun r ↦ isOpenMap_mul_left r.1 _ hopen)
    fun r hr ↦ Set.mem_iUnion.mpr ⟨⟨r, hr⟩, 1, K.one_mem, mul_one r⟩
  have hfinite : (Set.univ : Set (QuatDoubleCoset D K)).Finite := by
    refine Set.Finite.subset (R_fin.finite_toSet.image (fun r : C_comp ↦ Quotient.mk (quatDoubleCosetSetoid D K) r.1)) fun q _ ↦ ?_
    obtain ⟨γ, hγ⟩ := hcov q.out
    obtain ⟨r, hr, k, hk, hrk⟩ := Set.mem_iUnion₂.mp (hR_cov hγ)
    refine ⟨r, hr, ?_⟩
    rw [← Quotient.out_eq q, eq_comm]; exact Quotient.sound ⟨γ, ⟨k⁻¹, K.inv_mem hk⟩, by
      have := congrArg (· * k⁻¹) hrk
      simpa [mul_assoc] using this⟩
  exact Set.finite_univ_iff.mp hfinite

end Lib.HilbertGalois
