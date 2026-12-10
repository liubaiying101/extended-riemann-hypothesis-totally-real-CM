module

public import Lib.HilbertGalois.Carayol.CarayolIntSplitGen
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverCurve
import Lib.HilbertGalois.Carayol.CarayolLevelCoverTheta
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import TauCeti.RingTheory.Valuation.Basic

/-!
# Auxiliary Lemmas for Base-Shifted Prefix-Order Kuga–Sato Word Galois Covers

1. `carayolLevelCover_kugaSato_hasProjEmbedding`: `HasProjEmbedding` for `L.G_Y`'s Kuga–Sato `A^ν`.
2. `carayolSimil_scaleVal_nat_and_inv_ann_of_mem_order`: integral elements `h ∈ adelicCarayolOrder`
   have positive integer similitude scale `μ` with `μ • h⁻¹ ∈ adelicCarayolOrder`.
3. `carayolIntWordIdxAppendEquiv`, `carayolIntWordElem_append`, `carayolIntWordElem_props`,
   and `carayolWord_hpull_pref`: prefix-order (`u ++ [g]`) word induction matching `carayolIntWordElem`
   with base shifts `u_base i`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section KugaSatoProjAndScale

variable {D : QuatAlg F} {τ₀ : InfinitePlace F}
  {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
  [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
  {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
  {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
  {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
  {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
  {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
    (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
    carayolLieDet (F := F) α_lev ∉ w.asIdeal}

local notation "𝓡" => carayolLevelLocRing D d S_bad pkg.r
  (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev

/-- Projective embedding of the Kuga–Sato variety `A^ν` attached to `L : CarayolLevelCoverDatum`. -/
lemma carayolLevelCover_kugaSato_hasProjEmbedding (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    (ν : ℕ) : New.Variety.HasProjEmbedding (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let X := L.toThetaFamily
  let _ : IsProper (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).hom := (L.h_kugaSato ν).2.1
  let target : Option (Fin ν) → Over (Spec (CommRingCat.of 𝓡)) :=
    fun l ↦ Option.elim l L.G_Y.base (fun _ ↦ (Over.map L.G_Y.base.hom).obj X.total)
  let eKS := (carayolKugaSatoIso L.G_Y X rfl ν).symm
  let proj : ∀ l : Option (Fin ν), L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν ⟶ target l :=
    fun l ↦ match l with
      | none => eKS.hom ≫ Over.homMk (X.fibrePower (Fin ν)).hom rfl
      | some i => eKS.hom ≫ (Over.map L.G_Y.base.hom).map (Limits.Pi.π _ i)
  have hsep : ∀ {C : Over (Spec (CommRingCat.of 𝓡))}
      {x y : C ⟶ L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν},
      (∀ l, x ≫ proj l = y ≫ proj l) → x = y := fun {C x y} h_eq ↦ by
    apply (cancel_mono eKS.hom).mp
    have h_base : (x ≫ eKS.hom).left ≫ (X.fibrePower (Fin ν)).hom =
        (y ≫ eKS.hom).left ≫ (X.fibrePower (Fin ν)).hom := congrArg CommaMorphism.left (h_eq none)
    let x' : Over.mk ((x ≫ eKS.hom).left ≫ (X.fibrePower (Fin ν)).hom) ⟶ X.fibrePower (Fin ν) :=
      Over.homMk (x ≫ eKS.hom).left rfl
    let y' : Over.mk ((x ≫ eKS.hom).left ≫ (X.fibrePower (Fin ν)).hom) ⟶ X.fibrePower (Fin ν) :=
      Over.homMk (y ≫ eKS.hom).left h_base.symm
    have hxy' : x' = y' := Limits.Pi.hom_ext _ _ fun i ↦ Over.OverMorphism.ext <| by
      have hi := congrArg CommaMorphism.left (h_eq (some i))
      change (x ≫ eKS.hom).left ≫ (Limits.Pi.π (fun _ : Fin ν ↦ X.total) i).left =
        (y ≫ eKS.hom).left ≫ (Limits.Pi.π (fun _ : Fin ν ↦ X.total) i).left at hi
      simpa only [Over.comp_left, x', y', Over.homMk_left] using hi
    have hxy_left : x'.left = y'.left := congrArg Over.Hom.left hxy'
    exact Over.OverMorphism.ext hxy_left
  have htarget (l : Option (Fin ν)) : New.Variety.HasProjEmbedding (target l).hom := by
    obtain ⟨I_M, P_M, _, hPM⟩ := (New.Variety.hasProjEmbedding_iff L.G_Y.base.hom).1 L.G_Y.projective_base
    cases l with
    | none => exact L.G_Y.projective_base
    | some _ => exact (New.Variety.hasProjEmbedding_iff _).2 ⟨_, _, inferInstance, X.embeds.mul hPM⟩
  choose μ Lb _ hLb using fun l ↦ (New.Variety.hasProjEmbedding_iff _).1 (htarget l)
  exact ⟨New.LineBundle.isProjEmbedding_pi proj hLb hsep⟩

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma exists_finPlace_of_prime (E : Type) [Field E] [NumberField E]
    {p : ℕ} (hp : p.Prime) : ∃ w : New.FinPlace E, (p : 𝓞 E) ∈ w.asIdeal := by
  have hI : Ideal.span {(p : 𝓞 E)} ≠ ⊤ := fun htop ↦ by
    have h1 := Ideal.absNorm_eq_one_iff.mpr htop
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, NumberField.RingOfIntegers.rank E,
      Int.natAbs_pow, Int.natAbs_natCast] at h1
    exact (one_lt_pow₀ hp.one_lt Module.finrank_pos.ne').ne' h1
  obtain ⟨M, hM_max, hM_le⟩ := Ideal.exists_le_maximal _ hI
  have hM_ne : M ≠ ⊥ := fun hbot ↦
    hp.ne_zero (Nat.cast_eq_zero.mp (Ideal.mem_bot.mp (hbot ▸ hM_le (Ideal.subset_span rfl))))
  exact ⟨⟨M, hM_max.isPrime, hM_ne⟩, hM_le (Ideal.subset_span rfl)⟩

/-- Any integral element `h ∈ adelicCarayolOrder 𝒪 d` has positive integer similitude scale `μ`
with `μ • h⁻¹ ∈ adelicCarayolOrder 𝒪 d`. -/
lemma carayolSimil_scaleVal_nat_and_inv_ann_of_mem_order {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {h : carayolSimilAdelic D d} (hh : h.val.val ∈ adelicCarayolOrder 𝒪 d) :
    ∃ μ : ℕ, 0 < μ ∧ carayolSimilScaleVal h = (μ : ℚ) ∧
      μ • (h⁻¹ : carayolSimilAdelic D d).val.val ∈ adelicCarayolOrder 𝒪 d := by
  let E := cmCompositum F d
  let c : ℚ := carayolSimilScaleVal h
  let ε : (New.Ô ℚ)ˣ := h.property.choose_spec.choose
  have hc_pos : 0 < c := carayolSimilScaleVal_pos h
  have hrel : h.val.val * carayolStarAdelic h.val.val =
      carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (algebraMap ℚ (New.𝔸f ℚ) c * (ε.val : New.𝔸f ℚ))) :=
    h.property.choose_spec.choose_spec.2
  have hx_ord : h.val.val * carayolStarAdelic h.val.val ∈ adelicCarayolOrder 𝒪 d :=
    (adelicCarayolOrder 𝒪 d).mul_mem hh (star_mem_adelicCarayolOrder 𝒪 d hh)
  have hden : c.den = 1 := by
    by_contra hne
    let p := c.den.minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hp_den : p ∣ c.den := Nat.minFac_dvd c.den
    have hp_ndvd_num : ¬ (p : ℤ) ∣ c.num := fun hd ↦ by
      have hd' : p ∣ c.num.natAbs := Int.natCast_dvd.mp hd
      exact hp.not_dvd_one (c.reduced.gcd_eq_one ▸ Nat.dvd_gcd hd' hp_den)
    obtain ⟨w, hpw⟩ := exists_finPlace_of_prime E hp
    have hv_p : Valued.v (p : New.LocField w) < 1 := by
      rw [show (p : New.LocField w) = algebraMap E (New.LocField w) ((p : 𝓞 E) : E) by simp,
        New.v_algebraMap_eq_intValuation]
      exact (w.intValuation_lt_one_iff_mem _).mpr hpw
    have hv_den : Valued.v (c.den : New.LocField w) < 1 := by
      obtain ⟨k, hk⟩ := hp_den
      rw [hk, Nat.cast_mul, map_mul]
      exact mul_lt_one_of_lt_of_le hv_p (Valuation.map_natCast_le_one _ _)
    have hv_num : Valued.v (c.num : New.LocField w) = 1 := by
      have hnot : (c.num : 𝓞 E) ∉ w.asIdeal := fun hm ↦ by
        have hcop : IsCoprime (p : ℤ) c.num :=
          Int.isCoprime_iff_nat_coprime.mpr (by
            simpa using hp.coprime_iff_not_dvd.mpr fun hd ↦ hp_ndvd_num (Int.natCast_dvd.mpr hd))
        obtain ⟨u, v, huv⟩ := hcop
        have h1 : (1 : 𝓞 E) ∈ w.asIdeal := by
          have hc := congrArg (algebraMap ℤ (𝓞 E)) huv
          simp only [map_add, map_mul, map_one] at hc
          rw [← hc]
          exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ (by simpa using hpw))
            (w.asIdeal.mul_mem_left _ hm)
        exact (w.asIdeal.eq_top_iff_one.not.mp w.isPrime.ne_top) h1
      simpa using New.v_algebraMap_eq_one hnot
    have hv_ε : Valued.v (New.evalAt w (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ))) = 1 := by
      rw [New.evalAt_apply, New.adeleMap_apply (algebraMap ℚ E) rfl]
      obtain ⟨r, -, hr⟩ := New.exists_v_locMap_eq_pow (algebraMap ℚ E) (rfl : w.below ℚ = w.below ℚ)
      rw [hr]
      have hv1 : Valued.v ((ε.val : New.𝔸f ℚ) (w.below ℚ)) = 1 := by
        have hle := New.mem_Ô.mp ε.val.2 (w.below ℚ)
        have hge := New.mem_Ô.mp (ε⁻¹ : (New.Ô ℚ)ˣ).val.2 (w.below ℚ)
        have hm : (ε.val : New.𝔸f ℚ) (w.below ℚ) * ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) (w.below ℚ) = 1 := by
          have h1 : (ε.val : New.𝔸f ℚ) * ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) = 1 := by
            exact_mod_cast (show (ε * ε⁻¹ : (New.Ô ℚ)ˣ).val.val = 1 by simp)
          simpa using congrArg (fun a : New.𝔸f ℚ ↦ a (w.below ℚ)) h1
        refine le_antisymm hle (not_lt.mp fun hlt ↦ ?_)
        have hlt1 : Valued.v (1 : New.LocField (w.below ℚ)) < 1 := by
          rw [← hm, map_mul]; exact mul_lt_one_of_lt_of_le hlt hge
        rw [map_one] at hlt1; exact lt_irrefl _ hlt1
      rw [hv1, one_pow]
    let x := h.val.val * carayolStarAdelic h.val.val
    have hx_re : x.re w = (c : New.LocField w) * New.evalAt w (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) := by
      have h1 := congrArg (fun z : carayolAdelicAlg D E ↦ z.re w) hrel
      have h2 : x.re w = ((New.finAdeleIncl ℚ E) ((algebraMap ℚ (New.𝔸f ℚ)) c)) w *
          ((New.finAdeleIncl ℚ E) (ε.val : New.𝔸f ℚ)) w := by
        change (h.val.val * carayolStarAdelic h.val.val).re w = _
        rw [h1]; simp [carayolCMInclAdelic, map_mul]
      rw [h2]; congr 1
      let f : ℚ →+* New.LocField w := (New.evalAt w).comp ((New.finAdeleIncl ℚ E).comp (algebraMap ℚ (New.𝔸f ℚ)))
      exact map_ratCast f c
    have hgt1 : 1 < Valued.v (x.re w) := by
      rw [hx_re, map_mul, hv_ε, mul_one, ← Rat.num_div_den c, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
        map_div₀, hv_num, one_div]
      have hden_pos : 0 < Valued.v (c.den : New.LocField w) :=
        (Valuation.pos_iff _).mpr (Nat.cast_ne_zero.mpr c.pos.ne')
      exact one_lt_inv_iff₀.mpr ⟨hden_pos, hv_den⟩
    let r := Valued.v (x.re w)
    have hr_ne : r ≠ 0 := (zero_lt_one.trans hgt1).ne'
    have hU_open (n : ℕ) : IsOpen {y : carayolAdelicAlg D E | Valued.v (y.re w) < r ^ n} := by
      have hcont_re : Continuous (fun y : carayolAdelicAlg D E ↦ y.re) :=
        (continuous_apply (0 : Fin 4)).comp (continuous_induced_dom (f := QuaternionAlgebra.equivTuple
          (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.a) 0
          (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.b)))
      have hcont : Continuous (fun y : carayolAdelicAlg D E ↦ y.re w) :=
        (New.continuous_evalAt w).comp hcont_re
      have hb : IsOpen {z : New.LocField w | Valued.v z < r ^ n} := by
        convert Valued.isOpen_ball (New.LocField w) (Valued.v.restrict (x.re w ^ n)) using 1
        ext z; change Valued.v z < r ^ n ↔ Valued.v.restrict z < Valued.v.restrict (x.re w ^ n)
        rw [Valued.v.restrict_lt_iff, map_pow]
      exact hb.preimage hcont
    have hcover : (adelicCarayolOrder 𝒪 d : Set (carayolAdelicAlg D E)) ⊆
        ⋃ n : ℕ, {y | Valued.v (y.re w) < r ^ n} := fun y _ ↦ by
      rw [Set.mem_iUnion]
      obtain ⟨k, hk⟩ : ∃ k : ℤ, r = WithZero.coe (Multiplicative.ofAdd k) := by
        rcases WithZero.ne_zero_iff_exists.mp hr_ne with ⟨u, hu⟩
        exact ⟨Multiplicative.toAdd u, by simpa using hu.symm⟩
      have hk_pos : 0 < k := by
        have h1 : (1 : WithZero (Multiplicative ℤ)) < WithZero.coe (Multiplicative.ofAdd k) := hk ▸ hgt1
        exact WithZero.coe_lt_coe.mp h1
      by_cases hy0 : Valued.v (y.re w) = 0
      · exact ⟨0, by change Valued.v (y.re w) < r ^ 0; rw [hy0, pow_zero]; exact zero_lt_one⟩
      · rcases WithZero.ne_zero_iff_exists.mp hy0 with ⟨v, hv⟩
        let m : ℤ := Multiplicative.toAdd v
        refine ⟨m.toNat + 1, ?_⟩
        change Valued.v (y.re w) < r ^ (m.toNat + 1)
        rw [← hv, hk, ← WithZero.coe_pow, ← ofAdd_nsmul]
        refine WithZero.coe_lt_coe.mpr ?_
        change m < ((m.toNat + 1 : ℕ) : ℤ) * k
        have hm_le : m ≤ (m.toNat : ℤ) := by omega
        push_cast
        nlinarith
    obtain ⟨s, hs⟩ := (isCompact_adelicCarayolOrder 𝒪 d).elim_finite_subcover _ hU_open hcover
    let N := s.sup id + 1
    have hxN : x ^ N ∈ adelicCarayolOrder 𝒪 d := (adelicCarayolOrder 𝒪 d).pow_mem hx_ord N
    obtain ⟨n, hn_s, hlt⟩ := Set.mem_iUnion₂.mp (hs hxN)
    have hxN_re : (x ^ N).re w = (x.re w) ^ N := by
      let a_c : New.𝔸f E := New.finAdeleIncl ℚ E (algebraMap ℚ (New.𝔸f ℚ) c * (ε.val : New.𝔸f ℚ))
      have hx_a : x = carayolCMInclAdelic D E a_c := hrel
      have hxN_a : x ^ N = carayolCMInclAdelic D E (a_c ^ N) := by rw [hx_a, map_pow]
      have hx_re_a : x.re = a_c := congrArg QuaternionAlgebra.re hx_a
      rw [hxN_a, hx_re_a]; rfl
    change Valued.v ((x ^ N).re w) < r ^ n at hlt
    rw [hxN_re, map_pow] at hlt
    have hn_le : n ≤ N := Nat.le_succ_of_le (Finset.le_sup (f := id) hn_s)
    exact (pow_le_pow_right₀ hgt1.le hn_le).not_gt hlt
  let μ : ℕ := c.num.toNat
  have hμ_pos : 0 < μ := by
    have hnum_pos : 0 < c.num := Rat.num_pos.mpr hc_pos
    omega
  have hc_eq : c = (μ : ℚ) := by
    have h1 : c = (c.num : ℚ) / (c.den : ℚ) := (Rat.num_div_den c).symm
    rw [hden, Nat.cast_one, div_one] at h1
    rw [h1]; exact_mod_cast (Int.toNat_of_nonneg (Rat.num_pos.mpr hc_pos).le).symm
  refine ⟨μ, hμ_pos, hc_eq, ?_⟩
  let invε : carayolAdelicAlg D E := carayolCMInclAdelic D E
    (New.finAdeleIncl ℚ E (((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ)))
  have hinvε_ord : invε ∈ adelicCarayolOrder 𝒪 d := fun w ↦ by
    have hv : New.evalAt w (New.finAdeleIncl ℚ E (((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))) ∈ New.LocInt w := by
      rw [New.evalAt_apply, New.adeleMap_apply (algebraMap ℚ E) rfl, New.mem_LocInt]
      obtain ⟨r, -, hr⟩ := New.exists_v_locMap_eq_pow (algebraMap ℚ E) (rfl : w.below ℚ = w.below ℚ)
      rw [hr]; exact pow_le_one₀ zero_le (New.mem_Ô.mp (ε⁻¹ : (New.Ô ℚ)ˣ).val.2 _)
    exact Subring.subset_closure (Or.inl ⟨⟨_, hv⟩, rfl⟩)
  have heq : μ • (h⁻¹ : carayolSimilAdelic D d).val.val = invε * carayolStarAdelic h.val.val := by
    have hmul : h.val.val * (invε * carayolStarAdelic h.val.val) = (μ : carayolAdelicAlg D E) := by
      have hcomm : h.val.val * invε = invε * h.val.val := by
        let a_inv : New.𝔸f E := New.finAdeleIncl ℚ E (((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))
        change h.val.val * carayolCMInclAdelic D E a_inv = carayolCMInclAdelic D E a_inv * h.val.val
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
          simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
            QuaternionAlgebra.imK_mul, carayolCMInclAdelic, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            mul_zero, zero_mul, add_zero, zero_add, sub_zero] <;> ring
      rw [← mul_assoc, hcomm, mul_assoc, hrel, ← map_mul, ← map_mul, ← mul_assoc,
        mul_comm _ (algebraMap ℚ (New.𝔸f ℚ) c), mul_assoc]
      have hε1 : ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) * (ε.val : New.𝔸f ℚ) = 1 := by
        exact_mod_cast (show (ε⁻¹ * ε : (New.Ô ℚ)ˣ).val.val = 1 by simp)
      rw [hε1, mul_one, hc_eq, map_natCast, map_natCast, map_natCast]
    have h2 := congrArg ((h⁻¹ : carayolSimilAdelic D d).val.val * ·) hmul
    have hinv_h : (h⁻¹ : carayolSimilAdelic D d).val.val * h.val.val = 1 :=
      congrArg (fun u : carayolSimilAdelic D d ↦ u.val.val) (inv_mul_cancel h)
    rw [← mul_assoc, hinv_h, one_mul] at h2
    rw [nsmul_eq_mul']; exact h2.symm
  rw [heq]
  exact (adelicCarayolOrder 𝒪 d).mul_mem hinvε_ord (star_mem_adelicCarayolOrder 𝒪 d hh)

end KugaSatoProjAndScale

section PrefixWordHelpers

variable {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {v₁ : New.FinPlace F} {d : ℕ}
  [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
  {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ}

/-- Splitting `CarayolIntWordIdx gen (u ++ [g])` at the rightmost letter `g`. -/
def carayolIntWordIdxAppendEquiv {σ : Type}
    (gen : σ → CarayolIntSplitGen D K v₁ d χ₀ a_T a_S) :
    ∀ (u : List σ) (g : σ),
      CarayolIntWordIdx gen (u ++ [g]) ≃ CarayolIntWordIdx gen u × CarayolIntGenIdx (gen g)
  | [], _g =>
    { toFun := fun p ↦ ((), p.1)
      invFun := fun p ↦ (p.2, ())
      left_inv := fun ⟨_, ⟨⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨⟩, _⟩ ↦ rfl }
  | _s :: u, g =>
    (Equiv.prodCongr (Equiv.refl _) (carayolIntWordIdxAppendEquiv gen u g)).trans
      (Equiv.prodAssoc _ _ _).symm

/-- `carayolIntWordElem` multiplies on the right when appending `[g]`. -/
lemma carayolIntWordElem_append {σ : Type}
    (gen : σ → CarayolIntSplitGen D K v₁ d χ₀ a_T a_S) :
    ∀ (u : List σ) (g : σ) (p : CarayolIntWordIdx gen (u ++ [g])),
      carayolIntWordElem gen (u ++ [g]) p =
        carayolIntWordElem gen u (carayolIntWordIdxAppendEquiv gen u g p).1 *
          carayolIntGenElem (gen g) (carayolIntWordIdxAppendEquiv gen u g p).2
  | [], _, ⟨a, ()⟩ => by simp [carayolIntWordElem, carayolIntWordIdxAppendEquiv]; rfl
  | s :: u, g, ⟨a, p⟩ => by
    change carayolIntGenElem (gen s) a * carayolIntWordElem gen (u ++ [g]) p =
      (carayolIntGenElem (gen s) a *
        carayolIntWordElem gen u (carayolIntWordIdxAppendEquiv gen u g p).1) *
        carayolIntGenElem (gen g) (carayolIntWordIdxAppendEquiv gen u g p).2
    rw [carayolIntWordElem_append gen u g p, mul_assoc]

/-- Prefix-recursive unshifted word morphism `W' ⟶ Y` starting from a base morphism `u_base`. -/
def carayolWordUnshMapPref {R : Type} [CommRing R] {σ : Type}
    (gen : σ → CarayolIntSplitGen D K v₁ d χ₀ a_T a_S)
    {W : σ → Over (Spec (CommRingCat.of R))} {Y W' : Over (Spec (CommRingCat.of R))}
    (u_base : W' ⟶ Y) (u_g : ∀ g, CarayolIntGenIdx (gen g) → (W g ⟶ Y))
    {S_pref : Finset (List σ)} {S_gens : Finset σ}
    (h_pref : ∀ {u g}, u ++ [g] ∈ S_pref → g ∈ S_gens ∧ u ∈ S_pref)
    (q_map : ∀ p : { g : σ // g ∈ S_gens } × Σ w : { u : List σ // u ∈ S_pref }, CarayolIntWordIdx gen w.1,
      W' ⟶ W p.1.1) :
    ∀ (w : List σ), w ∈ S_pref → CarayolIntWordIdx gen w → (W' ⟶ Y) :=
  fun w ↦ List.reverseRecOn w
    (fun _ _ ↦ u_base)
    (fun u g _ hw p ↦
      let e := carayolIntWordIdxAppendEquiv gen u g p
      q_map ⟨⟨g, (h_pref hw).1⟩, ⟨u, (h_pref hw).2⟩, e.1⟩ ≫ u_g g e.2)

omit [IsTotallyReal F] in
/-- Cohomological pullback identity for prefix-order word morphisms starting from `u_base`. -/
lemma carayolWord_hpull_pref {R : Type} [CommRing R] [Algebra R New.Ω] {ℓ : ℕ} [New.ThePrime ℓ]
    {σ : Type} (gen : σ → CarayolIntSplitGen D K v₁ d χ₀ a_T a_S)
    [∀ g, Fintype (CarayolIntGenIdx (gen g))] [∀ w, Fintype (CarayolIntWordIdx gen w)]
    {W : σ → Over (Spec (CommRingCat.of R))} {Y W' : Over (Spec (CommRingCat.of R))}
    (u_base : W' ⟶ Y) (π_g : ∀ g, W g ⟶ Y) (u_g : ∀ g, CarayolIntGenIdx (gen g) → (W g ⟶ Y))
    {S_pref : Finset (List σ)} {S_gens : Finset σ}
    (h_pref : ∀ {u g}, u ++ [g] ∈ S_pref → g ∈ S_gens ∧ u ∈ S_pref)
    (q_map : ∀ p : { g : σ // g ∈ S_gens } × Σ w : { u : List σ // u ∈ S_pref }, CarayolIntWordIdx gen w.1,
      W' ⟶ W p.1.1)
    (hqπ : ∀ u g (hw : u ++ [g] ∈ S_pref) p',
      q_map ⟨⟨g, (h_pref hw).1⟩, ⟨u, (h_pref hw).2⟩, p'⟩ ≫ π_g g =
        carayolWordUnshMapPref gen u_base u_g h_pref q_map u (h_pref hw).2 p')
    (n : ℕ) (T_op : σ → Module.End ℚ_[ℓ]
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op Y)))
    (hT_op : ∀ g, IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω n (π_g g) (u_g g) (T_op g))
    (w : List σ) (hw : w ∈ S_pref) {M_ab : Type*} [AddCommGroup M_ab]
    (Φ : ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op Y) →ₗ[ℚ_[ℓ]]
      (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op W')) →+ M_ab) :
    (∑ p : CarayolIntWordIdx gen w, Φ ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).map
        (carayolWordUnshMapPref gen u_base u_g h_pref q_map w hw p).op).hom) =
      Φ (((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).map u_base.op).hom ∘ₗ
        (w.map T_op).prod) := by
  let H := New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n
  induction w using List.reverseRecOn generalizing M_ab with
  | nil =>
    let _ : Unique (CarayolIntWordIdx gen []) := inferInstanceAs (Unique Unit)
    rw [Fintype.sum_unique]
    simp [carayolWordUnshMapPref]; rfl
  | append_singleton u g ih =>
    rw [Fintype.sum_equiv (carayolIntWordIdxAppendEquiv gen u g) _
      (fun q ↦ Φ ((H.map (q_map ⟨⟨g, (h_pref hw).1⟩, ⟨u, (h_pref hw).2⟩, q.1⟩ ≫ u_g g q.2).op).hom))
      (fun p ↦ by simp only [carayolWordUnshMapPref, List.reverseRecOn_concat]; rfl)]
    rw [Fintype.sum_prod_type]
    have h_step (p' : CarayolIntWordIdx gen u) :
        (∑ j : CarayolIntGenIdx (gen g),
          Φ ((H.map (q_map ⟨⟨g, (h_pref hw).1⟩, ⟨u, (h_pref hw).2⟩, p'⟩ ≫ u_g g j).op).hom)) =
        Φ ((H.map (carayolWordUnshMapPref gen u_base u_g h_pref q_map u (h_pref hw).2 p').op).hom ∘ₗ T_op g) := by
      let q' := q_map ⟨⟨g, (h_pref hw).1⟩, ⟨u, (h_pref hw).2⟩, p'⟩
      let Φ₁ : (H.obj (.op Y) →ₗ[ℚ_[ℓ]] H.obj (.op (W g))) →+ M_ab :=
        { toFun := fun f ↦ Φ ((H.map q'.op).hom ∘ₗ f), map_zero' := by simp
          map_add' := fun f₁ f₂ ↦ by rw [LinearMap.comp_add, Φ.map_add] }
      have hsum (j : CarayolIntGenIdx (gen g)) :
          Φ ((H.map (q' ≫ u_g g j).op).hom) = Φ₁ ((H.map (u_g g j).op).hom) := by
        rw [op_comp, H.map_comp, ModuleCat.hom_comp]; rfl
      rw [Finset.sum_congr rfl fun j _ ↦ hsum j, ← map_sum Φ₁]
      have hcorr : (∑ j : CarayolIntGenIdx (gen g), (H.map (u_g g j).op).hom) =
          (H.map (π_g g).op).hom ∘ₗ T_op g := by simpa using (hT_op g).symm
      rw [hcorr]; change Φ ((H.map q'.op).hom ∘ₗ ((H.map (π_g g).op).hom ∘ₗ T_op g)) = _
      rw [← LinearMap.comp_assoc, ← ModuleCat.hom_comp, ← H.map_comp, ← op_comp, hqπ u g hw p']
    rw [Finset.sum_congr rfl fun p' _ ↦ h_step p']
    let Φ₂ : (H.obj (.op Y) →ₗ[ℚ_[ℓ]] H.obj (.op W')) →+ M_ab :=
      { toFun := fun f ↦ Φ (f ∘ₗ T_op g), map_zero' := by simp
        map_add' := fun f₁ f₂ ↦ by rw [LinearMap.add_comp, Φ.map_add] }
    have h_ih := ih (h_pref hw).2 Φ₂
    simpa [Φ₂, List.map_append, List.prod_append, LinearMap.comp_assoc, Module.End.mul_eq_comp] using h_ih

end PrefixWordHelpers

end Lib.HilbertGalois.Carayol
