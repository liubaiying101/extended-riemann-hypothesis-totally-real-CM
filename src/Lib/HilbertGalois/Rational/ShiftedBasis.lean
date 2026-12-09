module

public import Lib.HilbertGalois.Rational.KernelTransportDefs
public import Lib.HilbertGalois.Rational.ShiftedKernelDefs
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.KernelPolyProps
import Lib.HilbertGalois.Rational.RealQuadDifferent
import Lib.HilbertGalois.Rational.RealQuadOddNarrowClass
import Lib.HilbertGalois.Rational.SquareClassMatrixProps
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Shifted basis, period membership, and matrix helpers
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain Module NumberField Lib.HilbertModularForms UpperHalfPlane
  TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

lemma int_dvd_of_quadInt_dvd {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) {m n : ℤ}
    (h : (m : 𝓞 (realQuadField d)) ∣ (n : 𝓞 (realQuadField d))) : m ∣ n := by
  obtain ⟨x, hx⟩ := h; obtain ⟨⟨u, v⟩, rfl, -⟩ := exists_unique_int_omega hd hd8 x
  have h1 : (n : 𝓞 (realQuadField d)) + (0 : ℤ) * realQuadOmega d hd8 =
      ((m * u : ℤ) : 𝓞 (realQuadField d)) + ((m * v : ℤ) : 𝓞 (realQuadField d)) * realQuadOmega d hd8 := by
    rw [hx]; push_cast; ring
  have hu := (exists_unique_int_omega hd hd8 ((n : 𝓞 (realQuadField d)) + (0 : ℤ) * realQuadOmega d hd8)).choose_spec.2
  exact ⟨u, (Prod.mk.inj ((hu (n, 0) rfl).trans (hu (m * u, m * v) h1).symm)).1⟩

lemma realQuadSqrtMem_sq_and_ne {d : ℕ} (hd : d.Prime) :
    (realQuadSqrtMem d) ^ 2 = (d : realQuadField d) ∧ realQuadSqrtMem d ≠ 0 :=
  let hsq : (realQuadSqrtMem d) ^ 2 = (d : realQuadField d) := Subtype.ext (realQuadSqrt_sq d)
  ⟨hsq, fun h0 ↦ hd.ne_zero (Nat.cast_injective (R := realQuadField d) (by simpa [h0] using hsq.symm))⟩

lemma mem_conjIdeal_iff {d : ℕ} (hd : d.Prime) (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰)
    (x : 𝓞 (realQuadField d)) : x ∈ (conjIdeal d 𝔟).1 ↔ realQuadConj d x ∈ 𝔟.1 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have h : realQuadConj d x ∈ Ideal.map (realQuadConj d) (Ideal.map (realQuadConj d) 𝔟.1) := Ideal.mem_map_of_mem _ hx
    rwa [Ideal.map_map, show (realQuadConj d).comp (realQuadConj d) = RingHom.id _ from
      RingHom.ext (realQuadConj_involutive hd), Ideal.map_id] at h
  · change x ∈ Ideal.map (realQuadConj d) 𝔟.1
    simpa only [realQuadConj_involutive hd] using Ideal.mem_map_of_mem (realQuadConj d) hx

lemma mem_shiftedPeriod_iff {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (x : realQuadField d) :
    x ∈ (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) ↔
      ∃ y ∈ shiftedSqConjIdeal d 𝔟,
        (y : realQuadField d) = (Ideal.absNorm 𝔟.1 : realQuadField d) * realQuadSqrtMem d * quadGalAut d x := by
  have : Fact d.Prime := ⟨hd⟩; have hs_ne := (realQuadSqrtMem_sq_and_ne hd).2
  have hB_ne : (Ideal.absNorm 𝔟.1 : realQuadField d) ≠ 0 := Nat.cast_ne_zero.mpr (absNorm_quadIdeal_ne_zero 𝔟)
  have hmul : (FractionalIdeal.mk0 (realQuadField d) 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) *
      (FractionalIdeal.mk0 (realQuadField d) (conjIdeal d 𝔟) : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) =
      FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ (Ideal.absNorm 𝔟.1 : realQuadField d) := by
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0, ← FractionalIdeal.coeIdeal_mul,
      mul_conjIdeal_eq_span_absNorm hd8 𝔟, FractionalIdeal.coeIdeal_span_singleton]; rfl
  have hinv : ((FractionalIdeal.mk0 (realQuadField d) (conjIdeal d 𝔟) :
        FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)))⁻¹ =
      FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ (Ideal.absNorm 𝔟.1 : realQuadField d)⁻¹ *
        (FractionalIdeal.mk0 (realQuadField d) 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) :=
    inv_eq_of_mul_eq_one_right (by
      calc (FractionalIdeal.mk0 (realQuadField d) (conjIdeal d 𝔟) : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) *
            (FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ (Ideal.absNorm 𝔟.1 : realQuadField d)⁻¹ *
              (FractionalIdeal.mk0 (realQuadField d) 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)))
          = FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ (Ideal.absNorm 𝔟.1 : realQuadField d)⁻¹ *
              ((FractionalIdeal.mk0 (realQuadField d) 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) *
                (FractionalIdeal.mk0 (realQuadField d) (conjIdeal d 𝔟) : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))) := by ac_rfl
        _ = 1 := by rw [hmul, ← map_mul, inv_mul_cancel₀ hB_ne, map_one])
  have hper : (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) =
      FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ ((Ideal.absNorm 𝔟.1 : realQuadField d) * realQuadSqrtMem d)⁻¹ *
        ((𝔟.1 ^ 2 : Ideal (𝓞 (realQuadField d))) : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) := by
    rw [shiftedPeriod, Units.val_mul, Units.val_inv_eq_inv_val, shiftedIdeal, Units.val_mul, Units.val_inv_eq_inv_val,
      mul_inv, inv_inv, hinv, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, Units.val_one, inv_one, one_mul,
      realQuad_dual_one_eq hd hd8, FractionalIdeal.coeIdeal_pow, sq]
    calc (FractionalIdeal.mk0 (realQuadField d) 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) *
          (FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ (Ideal.absNorm 𝔟.1 : realQuadField d)⁻¹ *
            (FractionalIdeal.mk0 (realQuadField d) 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))) *
          FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ (realQuadSqrtMem d)⁻¹
        = (FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ (realQuadSqrtMem d)⁻¹ *
            FractionalIdeal.spanSingleton (𝓞 (realQuadField d))⁰ (Ideal.absNorm 𝔟.1 : realQuadField d)⁻¹) *
          ((FractionalIdeal.mk0 (realQuadField d) 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) *
            (FractionalIdeal.mk0 (realQuadField d) 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))) := by ac_rfl
      _ = _ := by rw [← map_mul, ← mul_inv, mul_comm (realQuadSqrtMem d), FractionalIdeal.coe_mk0]
  have hconj_sq : ∀ a : 𝓞 (realQuadField d), realQuadConj d a ∈ shiftedSqConjIdeal d 𝔟 ↔ a ∈ 𝔟.1 ^ 2 := fun a ↦ by
    change realQuadConj d a ∈ Ideal.map (realQuadConj d) 𝔟.1 ^ 2 ↔ a ∈ 𝔟.1 ^ 2
    rw [← Ideal.map_pow]; refine ⟨fun ha ↦ ?_, Ideal.mem_map_of_mem _⟩
    have h2 : realQuadConj d (realQuadConj d a) ∈ Ideal.map (realQuadConj d) (Ideal.map (realQuadConj d) (𝔟.1 ^ 2)) := Ideal.mem_map_of_mem _ ha
    rwa [Ideal.map_map, show (realQuadConj d).comp (realQuadConj d) = RingHom.id _ from RingHom.ext (realQuadConj_involutive hd),
      Ideal.map_id, realQuadConj_involutive hd] at h2
  rw [hper, FractionalIdeal.mem_singleton_mul]; constructor
  · rintro ⟨z, hz, hzx⟩; obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hz
    refine ⟨-realQuadConj d a, Submodule.neg_mem _ ((hconj_sq a).mpr ha), ?_⟩
    have hgal := congrArg (quadGalAut d) (show (Ideal.absNorm 𝔟.1 : realQuadField d) * realQuadSqrtMem d * x = a from by
      conv_lhs => rw [hzx]; rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hB_ne hs_ne), one_mul])
    rw [map_mul, map_mul, map_natCast, quadGalAut_sqrt hd] at hgal
    rw [show ((-realQuadConj d a : 𝓞 (realQuadField d)) : realQuadField d) = -(quadGalAut d (a : realQuadField d)) from rfl, ← hgal]; ring
  · rintro ⟨y, hy, hyx⟩
    refine ⟨((-realQuadConj d y : 𝓞 (realQuadField d)) : realQuadField d), (FractionalIdeal.mem_coeIdeal _).mpr
      ⟨_, Submodule.neg_mem _ ((hconj_sq (realQuadConj d y)).mp (by rwa [realQuadConj_involutive hd])), rfl⟩, ?_⟩
    have hgal := congrArg (quadGalAut d) hyx
    rw [map_mul, map_mul, map_natCast, quadGalAut_sqrt hd, quadGalAut_sq hd] at hgal
    apply mul_left_cancel₀ (mul_ne_zero hB_ne hs_ne); rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hB_ne hs_ne), one_mul]
    rw [show ((-realQuadConj d y : 𝓞 (realQuadField d)) : realQuadField d) = -(quadGalAut d (y : realQuadField d)) from rfl, hgal]; ring

/-- `shiftedBasisElem d 𝔟` is a `ℤ`-basis of `shiftedSqConjIdeal d 𝔟` with
`shiftedBasisElem d 𝔟 j = B · √d · β_j'`. -/
theorem shiftedBasisElem_spec_aux {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) :
    (∀ j, (shiftedBasisElem d 𝔟 j : realQuadField d) =
        (Ideal.absNorm 𝔟.1 : realQuadField d) * realQuadSqrtMem d *
          quadGalAut d (basisOfFractionalIdeal (realQuadField d) (shiftedPeriod d 𝔟) j) ∧
        shiftedBasisElem d 𝔟 j ∈ shiftedSqConjIdeal d 𝔟) ∧
      (∀ y : 𝓞 (realQuadField d), y ∈ shiftedSqConjIdeal d 𝔟 ↔
        ∃! c : Free.ChooseBasisIndex ℤ
            (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℤ,
          y = ∑ j, (c j : 𝓞 (realQuadField d)) * shiftedBasisElem d 𝔟 j) := by
  have hd : d.Prime := Fact.out; have hs_ne := (realQuadSqrtMem_sq_and_ne hd).2
  have hB_ne : (Ideal.absNorm 𝔟.1 : realQuadField d) ≠ 0 := Nat.cast_ne_zero.mpr (absNorm_quadIdeal_ne_zero 𝔟)
  let I := shiftedPeriod d 𝔟; let e := basisOfFractionalIdeal (realQuadField d) I
  have hspec : ∀ j, (shiftedBasisElem d 𝔟 j : realQuadField d) =
      (Ideal.absNorm 𝔟.1 : realQuadField d) * realQuadSqrtMem d * quadGalAut d (e j) ∧
      shiftedBasisElem d 𝔟 j ∈ shiftedSqConjIdeal d 𝔟 := fun j ↦ by
    obtain ⟨y, hy, hy_eq⟩ := (mem_shiftedPeriod_iff hd hd8 𝔟 (e j)).mp
      ((mem_span_basisOfFractionalIdeal (K := realQuadField d) (I := I)).mp (Submodule.subset_span ⟨j, rfl⟩))
    have hε : (shiftedBasisElem d 𝔟 j : realQuadField d) =
        (Ideal.absNorm 𝔟.1 : realQuadField d) * realQuadSqrtMem d * quadGalAut d (e j) :=
      Classical.epsilon_spec (p := fun y₀ : 𝓞 (realQuadField d) ↦
        (y₀ : realQuadField d) = (Ideal.absNorm 𝔟.1 : realQuadField d) * realQuadSqrtMem d * quadGalAut d (e j)) ⟨y, hy_eq⟩
    exact ⟨hε, (Subtype.ext (hε.trans hy_eq.symm) : shiftedBasisElem d 𝔟 j = y) ▸ hy⟩
  refine ⟨hspec, fun y ↦ ⟨fun hy ↦ ?_, fun ⟨c, hc, _⟩ ↦ hc ▸ Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (hspec j).2⟩⟩
  let x : realQuadField d := ((Ideal.absNorm 𝔟.1 : realQuadField d) * realQuadSqrtMem d)⁻¹ * (-quadGalAut d (y : realQuadField d))
  have hx_eq : (y : realQuadField d) = (Ideal.absNorm 𝔟.1 : realQuadField d) * realQuadSqrtMem d * quadGalAut d x := by
    dsimp only [x]; rw [map_mul, map_inv₀, map_neg, map_mul, map_natCast, quadGalAut_sqrt hd, quadGalAut_sq hd]; field_simp [hB_ne, hs_ne]
  obtain ⟨cF, hcF⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    ((mem_span_basisOfFractionalIdeal (K := realQuadField d) (I := I)).mpr ((mem_shiftedPeriod_iff hd hd8 𝔟 x).mpr ⟨y, hy, hx_eq⟩))
  have hy_sum : y = ∑ j, (cF j : 𝓞 (realQuadField d)) * shiftedBasisElem d 𝔟 j := by
    have h1 : (y : realQuadField d) = ∑ j, (cF j : realQuadField d) * (shiftedBasisElem d 𝔟 j : realQuadField d) := by
      rw [hx_eq, ← hcF, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [zsmul_eq_mul, map_sum, map_mul, map_intCast, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [(hspec j).1]; ring
    have hcoe : ((∑ j, (cF j : 𝓞 (realQuadField d)) * shiftedBasisElem d 𝔟 j : 𝓞 (realQuadField d)) : realQuadField d) =
        ∑ j, (cF j : realQuadField d) * (shiftedBasisElem d 𝔟 j : realQuadField d) := by push_cast; rfl
    exact Subtype.ext (h1.trans hcoe.symm)
  refine ⟨fun j ↦ cF j, hy_sum, fun c hc ↦ funext fun j ↦ ?_⟩
  have hsum_eq : ∑ i, (c i : realQuadField d) * (shiftedBasisElem d 𝔟 i : realQuadField d) =
      ∑ i, (cF i : realQuadField d) * (shiftedBasisElem d 𝔟 i : realQuadField d) := by
    simpa only [map_sum, map_mul, map_intCast] using congrArg (algebraMap (𝓞 (realQuadField d)) (realQuadField d)) (hc.symm.trans hy_sum)
  have he_eq : ∑ i, (c i : ℚ) • e i = ∑ i, (cF i : ℚ) • e i := by
    have h1 : (Ideal.absNorm 𝔟.1 : realQuadField d) * realQuadSqrtMem d * quadGalAut d (∑ i, (c i : ℚ) • e i) =
        (Ideal.absNorm 𝔟.1 : realQuadField d) * realQuadSqrtMem d * quadGalAut d (∑ i, (cF i : ℚ) • e i) := by
      simp only [Algebra.smul_def, map_sum, map_mul, map_intCast, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (hsum_eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)) <;>
        [change _ = (c i : realQuadField d) * (shiftedBasisElem d 𝔟 i : realQuadField d);
         change (cF i : realQuadField d) * (shiftedBasisElem d 𝔟 i : realQuadField d) = _] <;>
        rw [(hspec i).1] <;> ring
    exact (quadGalAut d).injective (mul_left_cancel₀ (mul_ne_zero hB_ne hs_ne) h1)
  exact Int.cast_injective (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp e.linearIndependent
    (fun i ↦ (c i - cF i : ℚ)) (by simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]; exact he_eq) j))

lemma absNorm_span_nat (n : ℕ) : Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
  rw [Ideal.absNorm_span_singleton]
  have hz : Algebra.norm ℤ (n : 𝓞 ℚ) = (n : ℤ) := by
    exact_mod_cast (by rw [Algebra.coe_norm_int]; simp : (Algebra.norm ℤ (n : 𝓞 ℚ) : ℚ) = n)
  rw [hz, Int.natAbs_natCast]

lemma absNorm_dLevel {d : ℕ} (hd : d ≠ 0) (𝔫 : (Ideal (𝓞 ℚ))⁰) :
    Ideal.absNorm (dLevel d 𝔫).1 = Ideal.absNorm 𝔫.1 * d := by
  unfold dLevel; split_ifs with h
  · exact absurd h hd
  · rw [Submonoid.coe_mul, map_mul, absNorm_span_nat]

lemma coe_ratNarrowRayEquivZMod_idealClass (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (I : integralIdealsPrimeTo (narrowRayModulus 𝔫)) :
    ((ratNarrowRayEquivZMod 𝔫 (idealClass (narrowRayModulus 𝔫) I) :
        (ZMod (Ideal.absNorm 𝔫.1))ˣ) : ZMod (Ideal.absNorm 𝔫.1)) = Ideal.absNorm (I : Ideal (𝓞 ℚ)) := by
  have aux : ∀ (𝔪 : Modulus ℚ) (h : 𝔪 = ratModulus (Ideal.absNorm 𝔫.1) (absNorm_ne_zero_of_mem 𝔫))
      (J : integralIdealsPrimeTo 𝔪),
      ((h.symm.rec (motive := fun 𝔪' _ ↦ RayClassGroup 𝔪' ≃* (ZMod (Ideal.absNorm 𝔫.1))ˣ)
          (ratModulusEquivZMod (Ideal.absNorm 𝔫.1) (absNorm_ne_zero_of_mem 𝔫))
          (idealClass 𝔪 J) : (ZMod (Ideal.absNorm 𝔫.1))ˣ) : ZMod (Ideal.absNorm 𝔫.1)) =
        Ideal.absNorm (J : Ideal (𝓞 ℚ)) := by rintro _ rfl J; exact coe_ratModulusEquivZMod_idealClass _ _ J
  exact aux (narrowRayModulus 𝔫) (narrowRayModulus_eq_ratModulus 𝔫) I

lemma charOnIdeal_liftNebentypus_squareClass {d : ℕ} [Fact d.Prime]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d), ∃ b, b⁻¹ ^ 2 = c)
    (c : NarrowClassGroup (realQuadField d)) :
    let 𝔟 := squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c
    let B := Ideal.absNorm 𝔟.1; let N := Ideal.absNorm 𝔫.1
    charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 = ratDirichletChar 𝔫 ψ (B : ZMod N) ∧
      IsCoprime (B : ℤ) ((N : ℤ) * d) ∧ ¬ d ∣ B ∧
      ratDirichletChar 𝔫 ψ (B : ZMod N) * starRingEnd ℂ (ratDirichletChar 𝔫 ψ (B : ZMod N)) = 1 := by
  have hd : d.Prime := Fact.out; have : NeZero (Ideal.absNorm 𝔫.1) := ⟨absNorm_ne_zero_of_mem 𝔫⟩
  let 𝔫' := liftLevel d (dLevel d 𝔫); let 𝔟 := squareClassIdeal d 𝔫' hsurj c
  have h𝔟 := squareClassIdeal_mem_primeTo d 𝔫' hsurj c
  have hBd := absNorm_mem_integralIdealsPrimeTo d (dLevel d 𝔫) h𝔟
  have hmod_dvd : narrowRayModulus 𝔫 ∣ narrowRayModulus (dLevel d 𝔫) :=
    Modulus.dvd_iff.mpr ⟨by simpa only [narrowRayModulus_finitePart] using dvd_dLevel d 𝔫, Finset.Subset.refl _⟩
  have hBN : Ideal.span {(Ideal.absNorm 𝔟.1 : 𝓞 ℚ)} ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := by
    simpa [coe_integralIdealsPrimeToInclusion] using (integralIdealsPrimeToInclusion hmod_dvd ⟨_, hBd⟩).2
  have hchar : charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 = ratDirichletChar 𝔫 ψ (Ideal.absNorm 𝔟.1 : ZMod (Ideal.absNorm 𝔫.1)) := by
    have h1 : charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 = charOnIdeal (dLevelChar d 𝔫 ψ) (Ideal.span {(Ideal.absNorm 𝔟.1 : 𝓞 ℚ)}) := by
      rw [charOnIdeal]; split_ifs with h1'
      · rw [charOnIdeal]; split_ifs with h2'
        · simp [liftNebentypus, liftChar, normRayClassMap_idealClass d (dLevel d 𝔫) 𝔟.1 h𝔟 hBd]
        · exact absurd hBd h2'
      · exact absurd h𝔟 h1'
    rw [h1, dLevelChar, charOnIdeal_comp_narrowClassMap_of_mem (dvd_dLevel d 𝔫) ψ hBd, charOnIdeal]; split_ifs with h3'
    · let I : integralIdealsPrimeTo (narrowRayModulus 𝔫) := ⟨Ideal.span {(Ideal.absNorm 𝔟.1 : 𝓞 ℚ)}, h3'⟩
      have hI : (Ideal.absNorm (I : Ideal (𝓞 ℚ)) : ZMod (Ideal.absNorm 𝔫.1)) = (Ideal.absNorm 𝔟.1 : ZMod (Ideal.absNorm 𝔫.1)) :=
        congrArg (Nat.cast : ℕ → ZMod (Ideal.absNorm 𝔫.1)) (absNorm_span_nat (Ideal.absNorm 𝔟.1))
      rw [← hI, ← coe_ratNarrowRayEquivZMod_idealClass 𝔫 I, ratDirichletChar, MulChar.ofUnitHom_coe,
        MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    · exact absurd hBN h3'
  have hsup := (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp hBd)).2
  rw [narrowRayModulus_finitePart, Ideal.eq_top_iff_one] at hsup
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hsup; obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hu
  have hdv : Ideal.absNorm 𝔫.1 * d ∣ (Rat.ringOfIntegersEquiv v).natAbs := by
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv))
    have hvn : Ideal.absNorm (Ideal.span {v}) = (Rat.ringOfIntegersEquiv v).natAbs := by
      rw [Ideal.absNorm_span_singleton]; congr 1; apply Int.cast_injective (α := ℚ); rw [Algebra.coe_norm_int]; simp
    rwa [absNorm_dLevel hd.ne_zero 𝔫, hvn] at hdvd
  obtain ⟨b, hb⟩ := Int.natCast_dvd.mpr hdv
  have hcop : IsCoprime (Ideal.absNorm 𝔟.1 : ℤ) ((Ideal.absNorm 𝔫.1 : ℤ) * d) := by
    refine ⟨Rat.ringOfIntegersEquiv a, b, ?_⟩
    have h := congrArg Rat.ringOfIntegersEquiv huv
    rw [ha, map_add, map_mul, map_natCast, map_one, hb] at h; push_cast at h; linarith
  have hndvd : ¬ d ∣ Ideal.absNorm 𝔟.1 := fun hdB ↦ hd.not_dvd_one (Int.natCast_dvd_natCast.mp
    (hcop.isUnit_of_dvd' (Int.natCast_dvd_natCast.mpr hdB) (dvd_mul_left _ _)).dvd)
  have huB : IsUnit (Ideal.absNorm 𝔟.1 : ZMod (Ideal.absNorm 𝔫.1)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (Int.isCoprime_iff_nat_coprime.mp hcop.of_mul_right_left)
  have hmul_conj : ratDirichletChar 𝔫 ψ (Ideal.absNorm 𝔟.1 : ZMod (Ideal.absNorm 𝔫.1)) *
      starRingEnd ℂ (ratDirichletChar 𝔫 ψ (Ideal.absNorm 𝔟.1 : ZMod (Ideal.absNorm 𝔫.1))) = 1 := by
    have hpow : (ratDirichletChar 𝔫 ψ (Ideal.absNorm 𝔟.1 : ZMod (Ideal.absNorm 𝔫.1))) ^ Fintype.card (ZMod (Ideal.absNorm 𝔫.1))ˣ = 1 := by
      rw [← huB.unit_spec, ← MulChar.coe_toUnitHom, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
    have hn : ‖ratDirichletChar 𝔫 ψ (Ideal.absNorm 𝔟.1 : ZMod (Ideal.absNorm 𝔫.1))‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp (by rw [← norm_pow, hpow, norm_one])
    exact (Complex.mul_conj _).trans (by rw [Complex.normSq_eq_norm_sq, hn]; simp)
  exact ⟨hchar, hcop, hndvd, hmul_conj⟩

def scaledShiftedMatrix (d N f' B : ℕ) (X : KernelVec d) : Matrix (Fin 2) (Fin 2) (realQuadField d) :=
  !![((N : realQuadField d) * f' * d) * X.a / B, (f' : realQuadField d) * realQuadSqrtMem d * (X.y / B);
     (f' : realQuadField d) * (-realQuadSqrtMem d) * (quadGalAut d X.y / B), (B : realQuadField d) * X.c]

lemma scaledShiftedMatrix_injective {d N f' B : ℕ} (hd : d.Prime) (hN : N ≠ 0) (hf' : f' ≠ 0) (hB : B ≠ 0) :
    Function.Injective (scaledShiftedMatrix d N f' B) := fun X₁ X₂ h ↦ by
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (realQuadField d) ↦ M 0 0) h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (realQuadField d) ↦ M 0 1) h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (realQuadField d) ↦ M 1 1) h
  simp only [scaledShiftedMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h01 h11
  have hB0 : (B : realQuadField d) ≠ 0 := Nat.cast_ne_zero.mpr hB
  exact KernelVec.ext (Int.cast_injective (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hN) (Nat.cast_ne_zero.mpr hf'))
      (Nat.cast_ne_zero.mpr hd.ne_zero)) ((div_left_inj₀ hB0).mp h00)))
    (Subtype.ext ((div_left_inj₀ hB0).mp (mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hf') (realQuadSqrtMem_sq_and_ne hd).2) h01)))
    (Int.cast_injective (mul_left_cancel₀ hB0 h11))

lemma scaledShiftedMatrix_det {d N f' N₁' B : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (hN : f' * N₁' = N) (hB : B ≠ 0) {X : KernelVec d} (hdvd : (B : ℤ) ^ 2 ∣ realQuadNorm d X.y) :
    (scaledShiftedMatrix d N f' B X).det = -(((f' : realQuadField d) ^ 2 * (d : realQuadField d)) * (shiftedQuadLat d N₁' B X : realQuadField d)) := by
  have hB0 : (B : realQuadField d) ≠ 0 := Nat.cast_ne_zero.mpr hB
  have hmul : (X.y : realQuadField d) * quadGalAut d (X.y : realQuadField d) = (realQuadNorm d X.y : realQuadField d) := by
    simpa [realQuadConj] using congrArg (algebraMap (𝓞 (realQuadField d)) (realQuadField d)) (realQuadConj_mul_self hd hd8 X.y)
  have hdiv : ((B : realQuadField d) ^ 2) * ((realQuadNorm d X.y / (B : ℤ) ^ 2 : ℤ) : realQuadField d) = (realQuadNorm d X.y : realQuadField d) := by
    exact_mod_cast Int.mul_ediv_cancel' hdvd
  have hN' : (N : realQuadField d) = (f' : realQuadField d) * (N₁' : realQuadField d) := by exact_mod_cast hN.symm
  simp only [scaledShiftedMatrix, shiftedQuadLat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast; rw [hN']; field_simp [hB0]; rw [mul_assoc _ (X.y : realQuadField d), hmul, ← hdiv, (realQuadSqrtMem_sq_and_ne hd).1]; ring

lemma kernelPolyMatrix_scaledShifted {d N f' : ℕ} [NumberField.IsTotallyReal (realQuadField d)]
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (X : KernelVec d) (z : HilbertHalfSpace (realQuadField d)) :
    kernelPolyMatrix d (scaledShiftedMatrix d N f' (Ideal.absNorm 𝔟.1) X) z =
      ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) * kernelPolyMatrix d (shiftedMatrix d N f' (Ideal.absNorm 𝔟.1) X) (scaleByAbsNormInv d 𝔟 z) := by
  have hBC0 : ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (absNorm_quadIdeal_ne_zero 𝔟)
  let u : (realQuadField d)ˣ := Units.mk0 (Ideal.absNorm 𝔟.1 : realQuadField d) (Nat.cast_ne_zero.mpr (absNorm_quadIdeal_ne_zero 𝔟))
  have hz_div (w : InfinitePlace (realQuadField d)) : ((scaleByAbsNormInv d 𝔟 z w : UpperHalfPlane) : ℂ) = (z w : ℂ) / ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) := by
    have hdiag : toGLReal w (diagGLF u⁻¹ 1) = TauCeti.diagGL ![Units.map (realEmb w).toMonoidHom u⁻¹, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, diagGLF]
    have hdet : 0 < ((toGLReal w (diagGLF u⁻¹ 1)).det : ℝ) := by
      rw [hdiag]; simp [u]; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (absNorm_quadIdeal_ne_zero 𝔟))
    change (((diagGLF u⁻¹ 1 • z) w : UpperHalfPlane) : ℂ) = _
    rw [HilbertModularForms.smul_apply, UpperHalfPlane.coe_smul_of_det_pos hdet, hdiag]; simp [UpperHalfPlane.num, UpperHalfPlane.denom, u]; ring
  simp only [kernelPolyMatrix, scaledShiftedMatrix, shiftedMatrix, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hz_div, map_div₀, map_mul,
    map_natCast, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  field_simp [hBC0]

lemma kMat_conj {R : Type*} [CommRing R] (N f' N₁' d s : R) (hs : s ^ 2 = d) (hN : N = f' * N₁')
    (p q r t sp sq sr st a y sy c : R) :
    !![p, N * s * q; N * d * s * r, t]ᵀ * !![N * f' * d * a, f' * s * y; f' * (-s) * sy, c] *
      !![sp, -N * s * sq; -N * d * s * sr, st] =
    !![N * f' * d * (a * p * sp - d * (p * sr * y + sp * r * sy) - N₁' * d ^ 2 * c * r * sr),
       f' * s * (-(N ^ 2 * d * a * p * sq) + N ^ 2 * d ^ 2 * r * sq * sy + p * st * y + N₁' * d * c * r * st);
       f' * (-s) * (-(N ^ 2 * d * a * sp * q) + N ^ 2 * d ^ 2 * sr * q * y + sp * t * sy + N₁' * d * c * sr * t),
       -(N ^ 3 * f' * d ^ 2 * a * q * sq) + N * f' * d * (q * st * y + sq * t * sy) + c * t * st] := by
  refine Matrix.ext fun | 0, 0 => ?_ | 0, 1 => ?_ | 1, 0 => ?_ | 1, 1 => ?_ <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    rw [← hs, hN] <;> ring

lemma det_conj_eq_one {d : ℕ} (g : GL (Fin 2) (realQuadField d)) (M : Matrix (Fin 2) (Fin 2) (realQuadField d))
    (hgd : g.det = 1) : ((g : Matrix (Fin 2) (Fin 2) (realQuadField d))ᵀ * M * (sigmaGL2 d g : Matrix (Fin 2) (Fin 2) (realQuadField d))).det = M.det := by
  have hσ : (sigmaGL2 d g : Matrix (Fin 2) (Fin 2) (realQuadField d)).det = 1 := by
    change ((quadGalAut d).toRingHom.mapMatrix (g : Matrix (Fin 2) (Fin 2) (realQuadField d))).det = 1
    rw [← RingHom.map_det]; simpa using congrArg (fun u : (realQuadField d)ˣ ↦ quadGalAut d (u : realQuadField d)) hgd
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hσ, show (g : Matrix (Fin 2) (Fin 2) (realQuadField d)).det = 1 from by
    simpa using congrArg Units.val hgd, one_mul, mul_one]

lemma quadIdeal_div_lemmas {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) :
    (∀ {x y : 𝓞 (realQuadField d)}, x ∈ 𝔟.1 → y ∈ (conjIdeal d 𝔟).1 → (Ideal.absNorm 𝔟.1 : 𝓞 (realQuadField d)) ∣ x * y) ∧
    (∀ {x y : 𝓞 (realQuadField d)}, x ∈ 𝔟.1 ^ 2 → y ∈ shiftedSqConjIdeal d 𝔟 → (((Ideal.absNorm 𝔟.1 : ℤ) ^ 2 : ℤ) : 𝓞 (realQuadField d)) ∣ x * y) ∧
    (∀ Y ∈ shiftedSqConjIdeal d 𝔟, realQuadConj d Y ∈ 𝔟.1 ^ 2) ∧
    (∀ Y ∈ shiftedSqConjIdeal d 𝔟, (Ideal.absNorm 𝔟.1 : ℤ) ^ 2 ∣ realQuadNorm d Y) ∧
    (∀ x : 𝓞 (realQuadField d), x ∈ 𝔟.1 ∨ x ∈ (conjIdeal d 𝔟).1 → (Ideal.absNorm 𝔟.1 : ℤ) ∣ realQuadNorm d x) ∧
    (∀ {x y : 𝓞 (realQuadField d)} (z : 𝓞 (realQuadField d)), x ∈ 𝔟.1 → y ∈ (conjIdeal d 𝔟).1 → (Ideal.absNorm 𝔟.1 : ℤ) ∣ realQuadTrace d (y * x * z)) := by
  have : Fact d.Prime := ⟨hd⟩
  have hdvd1 : ∀ {x y : 𝓞 (realQuadField d)}, x ∈ 𝔟.1 → y ∈ (conjIdeal d 𝔟).1 → (Ideal.absNorm 𝔟.1 : 𝓞 (realQuadField d)) ∣ x * y := fun hx hy ↦
    Ideal.mem_span_singleton.mp (mul_conjIdeal_eq_span_absNorm hd8 𝔟 ▸ Ideal.mul_mem_mul hx hy)
  have hdvd2 : ∀ {x y : 𝓞 (realQuadField d)}, x ∈ 𝔟.1 ^ 2 → y ∈ shiftedSqConjIdeal d 𝔟 → (((Ideal.absNorm 𝔟.1 : ℤ) ^ 2 : ℤ) : 𝓞 (realQuadField d)) ∣ x * y := fun hx hy ↦ by
    change _ ∈ (conjIdeal d 𝔟).1 ^ 2 at hy
    have hsp : 𝔟.1 ^ 2 * (conjIdeal d 𝔟).1 ^ 2 = Ideal.span {(((Ideal.absNorm 𝔟.1 : ℤ) ^ 2 : ℤ) : 𝓞 (realQuadField d))} := by
      rw [← mul_pow, mul_conjIdeal_eq_span_absNorm hd8 𝔟, Ideal.span_singleton_pow]; norm_cast
    exact Ideal.mem_span_singleton.mp (hsp ▸ Ideal.mul_mem_mul hx hy)
  have hconj_sq : ∀ Y ∈ shiftedSqConjIdeal d 𝔟, realQuadConj d Y ∈ 𝔟.1 ^ 2 := fun Y hY ↦ by
    change Y ∈ Ideal.map (realQuadConj d) 𝔟.1 ^ 2 at hY; rw [← Ideal.map_pow] at hY
    have h : realQuadConj d Y ∈ Ideal.map (realQuadConj d) (Ideal.map (realQuadConj d) (𝔟.1 ^ 2)) := Ideal.mem_map_of_mem _ hY
    rwa [Ideal.map_map, show (realQuadConj d).comp (realQuadConj d) = RingHom.id _ from RingHom.ext (realQuadConj_involutive hd), Ideal.map_id] at h
  refine ⟨hdvd1, hdvd2, hconj_sq, fun Y hY ↦ int_dvd_of_quadInt_dvd hd hd8 (by
      rw [← realQuadConj_mul_self hd hd8 Y, mul_comm]; exact hdvd2 (hconj_sq Y hY) hY),
    fun x hx ↦ int_dvd_of_quadInt_dvd hd hd8 (by
      rw [← realQuadConj_mul_self hd hd8 x]; rcases hx with hx | hx
      · exact hdvd1 hx ((mem_conjIdeal_iff hd 𝔟 _).mpr (by simpa [realQuadConj_involutive hd] using hx))
      · rw [mul_comm]; exact hdvd1 ((mem_conjIdeal_iff hd 𝔟 x).mp hx) hx),
    fun {x y} z hx hy ↦ ?_⟩
  obtain ⟨w, hw⟩ := hdvd1 hx hy
  exact ⟨realQuadTrace d (w * z), by rw [show y * x * z = Ideal.absNorm 𝔟.1 • (w * z) by rw [nsmul_eq_mul, mul_comm y x, hw, mul_assoc], realQuadTrace, map_nsmul, nsmul_eq_mul]; rfl⟩

noncomputable def quotInt {d : ℕ} (B : ℕ) (z : 𝓞 (realQuadField d))
    (h : (B : 𝓞 (realQuadField d)) ∣ z) : 𝓞 (realQuadField d) :=
  Classical.choose (show ∃ k, z = (B : 𝓞 (realQuadField d)) * k from h)

lemma quotInt_coe {d B : ℕ} (hB : (B : realQuadField d) ≠ 0) {z : 𝓞 (realQuadField d)}
    (h : (B : 𝓞 (realQuadField d)) ∣ z) : (quotInt B z h : realQuadField d) = (z : realQuadField d) / B := by
  have h0 := congrArg (algebraMap (𝓞 (realQuadField d)) (realQuadField d))
    (Classical.choose_spec (show ∃ k, z = (B : 𝓞 (realQuadField d)) * k from h))
  change (z : realQuadField d) = B * (quotInt B z h : realQuadField d) at h0
  rw [eq_div_iff hB, mul_comm, ← h0]

noncomputable def quotIntSq {d : ℕ} (B : ℕ) (z : 𝓞 (realQuadField d))
    (h : (((B : ℤ) ^ 2 : ℤ) : 𝓞 (realQuadField d)) ∣ z) : 𝓞 (realQuadField d) :=
  Classical.choose (show ∃ k, z = (((B : ℤ) ^ 2 : ℤ) : 𝓞 (realQuadField d)) * k from h)

lemma quotIntSq_coe {d B : ℕ} (hB : (B : realQuadField d) ≠ 0) {z : 𝓞 (realQuadField d)}
    (h : (((B : ℤ) ^ 2 : ℤ) : 𝓞 (realQuadField d)) ∣ z) : (quotIntSq B z h : realQuadField d) = (z : realQuadField d) / (B : realQuadField d) ^ 2 := by
  have h0 := congrArg (algebraMap (𝓞 (realQuadField d)) (realQuadField d))
    (Classical.choose_spec (show ∃ k, z = (((B : ℤ) ^ 2 : ℤ) : 𝓞 (realQuadField d)) * k from h))
  rw [map_mul, map_intCast, Int.cast_pow, Int.cast_natCast] at h0
  have h0' : (z : realQuadField d) = (B : realQuadField d) ^ 2 * (quotIntSq B z h : realQuadField d) := h0
  rw [eq_div_iff (pow_ne_zero 2 hB), mul_comm, ← h0']


end Lib.HilbertGalois.Rational
