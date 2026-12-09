module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0Lat
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Geometry.Compactification.DualPosBasis
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivision
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionCover
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDomination
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Full-Rank Lattice Property and Noetherianity for `FormalRingQ0Lat`

Proves:
1. `exists_fracIdeal_le_of_ne_bot`: for `2 ≤ [F : ℚ]`, any nonzero `U`-invariant submodule
   `L ≤ M_hi` (`[U.FiniteIndex]`, `U ≤ (𝓞 F)ˣ_+`) contains a fractional ideal `M_lo ≤ L`.
2. `isNoetherianRing_formalRingQ0Lat_of_ne_bot`: over any Noetherian ring `A`, `FormalRingQ0Lat`
   is Noetherian when `L ≠ ⊥` and `2 ≤ [F : ℚ]`.
-/

@[expose] public section

noncomputable section

open IsLocalRing NumberField NumberField.InfinitePlace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp

section FullRank

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma span_rat_eq_top_of_ne_bot (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {U : Subgroup (𝓞 F)ˣ}
    (hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L) [U.FiniteIndex]
    (hL_ne : L ≠ ⊥) :
    Submodule.span ℚ (L : Set F) = ⊤ := by
  classical
  let S : Submodule ℚ F := Submodule.span ℚ (L : Set F)
  have hS_ne : S ≠ ⊥ := fun hbot ↦ hL_ne <| (Submodule.eq_bot_iff L).mpr fun x hx ↦ by
    have hmem : x ∈ (⊥ : Submodule ℚ F) := hbot ▸ Submodule.subset_span hx
    exact (Submodule.mem_bot ℚ).mp hmem
  obtain ⟨ν₀, hν₀_mem, hν₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_ne
  let K_sub : Subalgebra ℚ F :=
    { carrier := {x : F | ∀ s ∈ S, x * s ∈ S}
      mul_mem' := fun {a b} ha hb s hs ↦ by rw [mul_assoc]; exact ha _ (hb s hs)
      one_mem' := fun s hs ↦ by rwa [one_mul]
      add_mem' := fun {a b} ha hb s hs ↦ by rw [add_mul]; exact S.add_mem (ha s hs) (hb s hs)
      zero_mem' := fun _ _ ↦ by rw [zero_mul]; exact S.zero_mem
      algebraMap_mem' := fun q s hs ↦ by rw [← Algebra.smul_def]; exact S.smul_mem q hs }
  let K : IntermediateField ℚ F := K_sub.toIntermediateField fun {x} hx ↦
    K_sub.inv_mem_of_algebraic (Algebra.IsAlgebraic.isAlgebraic ((⟨x, hx⟩ : K_sub) : F))
  have hu_mem_K (u : U) : ((u.1 : 𝓞 F) : F) ∈ K := fun s hs ↦
    Submodule.span_induction (fun y hy ↦ Submodule.subset_span (hUL u.1 u.2 y hy))
      (by rw [mul_zero]; exact S.zero_mem)
      (fun a b _ _ ha hb ↦ by rw [mul_add]; exact S.add_mem ha hb)
      (fun q a _ ha ↦ by rw [mul_smul_comm]; exact S.smul_mem q ha) hs
  by_contra hS_ne_top
  have hK_lt_top : K < ⊤ := lt_of_le_of_ne le_top fun htop ↦ hS_ne_top <| eq_top_iff.mpr fun x _ ↦ by
    have hmul : (x * ν₀⁻¹) * ν₀ ∈ S := (htop ▸ Set.mem_univ (x * ν₀⁻¹) : x * ν₀⁻¹ ∈ K) ν₀ hν₀_mem
    rwa [mul_assoc, inv_mul_cancel₀ hν₀_ne, mul_one] at hmul
  let _ : NumberField K := NumberField.of_intermediateField K
  have hK_real : NumberField.IsTotallyReal K := ⟨fun w ↦ InfinitePlace.isReal_iff.mpr (RingHom.ext fun x ↦ by
    let Φ := NumberField.ComplexEmbedding.lift F w.embedding
    have h1 := NumberField.IsTotallyReal.complexEmbedding_isReal Φ
    have h2 : starRingEnd ℂ (Φ (x : F)) = Φ (x : F) := RingHom.congr_fun h1 (x : F)
    change starRingEnd ℂ (w.embedding x) = w.embedding x
    rwa [← NumberField.ComplexEmbedding.lift_algebraMap_apply F w.embedding x])⟩
  have hfin_K_lt : Module.finrank ℚ K < Module.finrank ℚ F := by
    have hmul := Module.finrank_mul_finrank ℚ K F
    obtain ⟨x, hxK⟩ : ∃ x : F, x ∉ K := by
      by_contra h; push Not at h; exact hK_lt_top.ne (eq_top_iff.mpr fun y _ ↦ h y)
    have hli : LinearIndependent K ![((1 : K) : F), x] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hsum : g 0 • (1 : F) + g 1 • x = 0 := by simpa [Fin.sum_univ_two] using hg
      have hg1 : g 1 = 0 := by
        by_contra hne
        have hmem : x = ((-g 0 / g 1 : K) : F) := by
          have hmul_inv : ((g 1 : K) : F) ≠ 0 := by
            intro h0; apply hne; exact Subtype.ext h0
          have h1' : ((g 1 : K) : F) * x = -((g 0 : K) : F) := by
            have := hsum
            simp only [Algebra.smul_def, mul_one] at this
            exact eq_neg_of_add_eq_zero_right this
          push_cast
          rw [eq_div_iff hmul_inv]
          linear_combination h1'
        exact hxK (hmem ▸ (-g 0 / g 1).2)
      have hg0 : g 0 = 0 := by
        have := hsum
        rw [hg1, zero_smul, add_zero, Algebra.smul_def, mul_one] at this
        exact Subtype.ext this
      fin_cases i <;> assumption
    have h1 : 1 < Module.finrank K F := by
      have hle := hli.fintype_card_le_finrank
      simp only [Fintype.card_fin] at hle
      omega
    have hk_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
    nlinarith
  have hcard_K : Fintype.card (InfinitePlace K) = Module.finrank ℚ K :=
    card_infinitePlace_eq_finrank
  have hcard_F : Fintype.card (InfinitePlace F) = Module.finrank ℚ F :=
    card_infinitePlace_eq_finrank
  have hrank_lt : NumberField.Units.rank K < NumberField.Units.rank F := by
    rw [NumberField.Units.rank, NumberField.Units.rank, hcard_K, hcard_F]
    omega
  have : Finite ((𝓞 F)ˣ ⧸ U) := Subgroup.finite_quotient_of_finiteIndex
  let m : ℕ := U.index
  have hm_pos : 0 < m := Subgroup.index_pos
  have hpow_mem (u : (𝓞 F)ˣ) : u ^ m ∈ U := Subgroup.pow_index_mem U u
  let toK (i : Fin (NumberField.Units.rank F)) : (𝓞 K)ˣ :=
    let u : (𝓞 F)ˣ := NumberField.Units.fundSystem F i ^ m
    have hu_K : ((u : 𝓞 F) : F) ∈ K := by
      simpa [u] using hu_mem_K ⟨u, hpow_mem _⟩
    have huinv_K : (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) ∈ K := by
      simpa [u] using hu_mem_K ⟨u⁻¹, U.inv_mem (hpow_mem _)⟩
    let a : K := ⟨((u : 𝓞 F) : F), hu_K⟩
    let b : K := ⟨(((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F), huinv_K⟩
    have ha_int : IsIntegral ℤ a := isIntegral_algebraMap_iff.mp (by
      change IsIntegral ℤ ((u : 𝓞 F) : F); exact RingOfIntegers.isIntegral_coe _)
    have hb_int : IsIntegral ℤ b := isIntegral_algebraMap_iff.mp (by
      change IsIntegral ℤ (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F); exact RingOfIntegers.isIntegral_coe _)
    ⟨⟨a, ha_int⟩, ⟨b, hb_int⟩, Subtype.ext (Subtype.ext (by
      change ((u : 𝓞 F) : F) * (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) = 1
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one])),
     Subtype.ext (Subtype.ext (by
      change (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ((u : 𝓞 F) : F) = 1
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]))⟩
  let ι_K : (𝓞 K)ˣ →* (𝓞 F)ˣ :=
    Units.map (RingOfIntegers.mapRingHom (algebraMap K F)).toMonoidHom
  have hι_K (i : Fin (NumberField.Units.rank F)) :
      ι_K (toK i) = NumberField.Units.fundSystem F i ^ m := by
    ext; rfl
  let qK := (MonoidHom.toAdditive (QuotientGroup.mk' (NumberField.Units.torsion K))).toIntLinearMap
  have hli_K : LinearIndependent ℤ (fun i ↦ qK (Additive.ofMul (toK i))) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    let f_KF : Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K) →ₗ[ℤ]
        Additive ((𝓞 F)ˣ ⧸ NumberField.Units.torsion F) :=
      (MonoidHom.toAdditive (QuotientGroup.map (NumberField.Units.torsion K)
        (NumberField.Units.torsion F) ι_K fun x hx ↦ by
          rw [Subgroup.mem_comap]
          obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
          exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, hpow, map_one]⟩)).toIntLinearMap
    have hfc := congrArg f_KF hc
    rw [map_sum] at hfc
    have hfi (j : Fin (NumberField.Units.rank F)) :
        f_KF (qK (Additive.ofMul (toK j))) = (m : ℤ) • NumberField.Units.basisModTorsion F j := by
      change Additive.ofMul (QuotientGroup.mk (ι_K (toK j))) = _
      rw [hι_K j, QuotientGroup.mk_pow, ← zpow_natCast, ← NumberField.Units.fundSystem_mk F j]
      simp
    simp_rw [map_smul, hfi, smul_smul] at hfc
    have h0 := (Fintype.linearIndependent_iff.mp
      (NumberField.Units.basisModTorsion F).linearIndependent) _ hfc i
    exact (mul_eq_zero.mp h0).resolve_right (Int.natCast_ne_zero.mpr hm_pos.ne')
  have hle_rank := hli_K.fintype_card_le_finrank
  have hfin_K : Module.finrank ℤ (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)) =
      NumberField.Units.rank K :=
    (Module.finrank_eq_card_basis (NumberField.Units.basisModTorsion K)).trans (Fintype.card_fin _)
  rw [Fintype.card_fin, hfin_K] at hle_rank
  omega

/-- Any nonzero `U`-invariant submodule `L ≤ M_hi` (`[U.FiniteIndex]`, `2 ≤ [F : ℚ]`) contains
a fractional ideal `M_lo = (d₀ : F) * 𝓞 F ≤ L`. -/
theorem exists_fracIdeal_le_of_ne_bot (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {U : Subgroup (𝓞 F)ˣ}
    (hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L) [U.FiniteIndex]
    (hL_ne : L ≠ ⊥) :
    ∃ M_lo : (FractionalIdeal (𝓞 F)⁰ F)ˣ,
      ((M_lo : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ ≤ L := by
  have hspan : Submodule.span ℚ (L : Set F) = ⊤ := span_rat_eq_top_of_ne_bot hg hUL hL_ne
  obtain ⟨S_Z, hS_Z⟩ := Module.Finite.fg_top (R := ℤ) (M := 𝓞 F)
  have h_mem (b : S_Z) : ∃ d : ℕ, 0 < d ∧ (d : F) * (b.1 : F) ∈ L := by
    have hb : (b.1 : F) ∈ Submodule.span ℚ (L : Set F) := hspan ▸ Submodule.mem_top
    obtain ⟨c, hc_supp, hc_eq⟩ := Submodule.mem_span_set.mp hb
    have hcoeff (x : F) : ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, (n : ℚ) * c x = z :=
      ⟨(c x).den, (c x).pos, (c x).num, by rw [← Rat.mul_den_eq_num]; ring⟩
    choose n hn_pos z hz_eq using hcoeff
    let D : ℕ := ∏ x ∈ c.support, n x
    have hD_pos : 0 < D := Finset.prod_pos fun x _ ↦ hn_pos x
    refine ⟨D, hD_pos, ?_⟩
    rw [← hc_eq, Finsupp.sum, Finset.mul_sum]
    refine Submodule.sum_mem L fun x hx ↦ ?_
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n hx
    have hcx : (D : ℚ) * c x = (k : ℤ) * z x := by
      dsimp only [D]
      rw [hk, Nat.cast_mul, mul_assoc, mul_left_comm, hz_eq x]
      norm_cast
    have hterm : (D : F) * (c x • x) = (((k : ℤ) * z x : ℤ) • x) := by
      rw [Rat.smul_def, ← mul_assoc, show (D : F) * ((c x : ℚ) : F) = (((D : ℚ) * c x : ℚ) : F) by
        push_cast; rfl, hcx]
      simp [zsmul_eq_mul]
    rw [hterm]
    exact L.smul_mem _ (hc_supp hx)
  choose d_b hd_pos hd_mem using h_mem
  let d₀ : ℕ := ∏ b : S_Z, d_b b
  have hd₀_pos : 0 < d₀ := Finset.prod_pos fun b _ ↦ hd_pos b
  have hd₀_all (x : 𝓞 F) : (d₀ : F) * (x : F) ∈ L := by
    have hx : x ∈ Submodule.span ℤ (S_Z : Set (𝓞 F)) := hS_Z ▸ Submodule.mem_top
    refine Submodule.span_induction (fun y hy ↦ ?_)
      (by
        change (d₀ : F) * (algebraMap (𝓞 F) F 0) ∈ L
        rw [map_zero, mul_zero]
        exact L.zero_mem)
      (fun a b _ _ ha hb ↦ by
        change (d₀ : F) * (algebraMap (𝓞 F) F (a + b)) ∈ L
        rw [map_add, mul_add]
        exact L.add_mem ha hb)
      (fun n a _ ha ↦ by
        change (d₀ : F) * (algebraMap (𝓞 F) F (n • a)) ∈ L
        rw [zsmul_eq_mul, map_mul, map_intCast, mul_left_comm, ← zsmul_eq_mul]
        exact L.smul_mem n ha) hx
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem d_b (Finset.mem_univ ⟨y, hy⟩)
    change (d₀ : F) * (y : F) ∈ L
    have hd₀_eq : d₀ = k * d_b ⟨y, hy⟩ := hk.trans (mul_comm _ _)
    rw [hd₀_eq, Nat.cast_mul, mul_assoc, ← Int.cast_natCast k, ← zsmul_eq_mul]
    exact L.smul_mem (k : ℤ) (hd_mem ⟨y, hy⟩)
  have hd₀_ne : (d₀ : F) ≠ 0 := Nat.cast_ne_zero.mpr hd₀_pos.ne'
  refine ⟨Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ (d₀ : F))
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hd₀_ne), fun x hx ↦ ?_⟩
  obtain ⟨a, ha⟩ := (FractionalIdeal.mem_spanSingleton (S := (𝓞 F)⁰)).mp hx
  rw [← ha, Algebra.smul_def, mul_comm]
  exact hd₀_all a

omit [NumberField.IsTotallyReal F] in
private lemma exists_pos_nat_mem_fracIdeal' (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ d₀ : ℕ, 0 < d₀ ∧ (d₀ : F) ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ (I : FractionalIdeal (𝓞 F)⁰ F), z ≠ 0 := by
    by_contra! h
    exact Units.ne_zero I (FractionalIdeal.ext fun x ↦ ⟨fun hx ↦ by simp [h x hx], fun hx ↦ by
      rw [FractionalIdeal.mem_zero_iff] at hx; rw [hx]; exact (I : FractionalIdeal (𝓞 F)⁰ F).zero_mem⟩)
  obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.mk'_surjective (𝓞 F)⁰ z
  have ha0 : a ≠ 0 := fun h0 ↦ hz0 (by rw [← ha, h0]; simp)
  have ha_mem : (a : F) ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 := ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem s.1 hz
    rwa [Algebra.smul_def, ← ha, IsLocalization.mk'_spec' F a s] at h1
  let J : Ideal (𝓞 F) := Ideal.span {a}
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem J)
  refine ⟨J.absNorm, Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
    (mt Ideal.span_singleton_eq_bot.mp ha0)), ?_⟩
  have h2 := ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem y ha_mem
  rwa [Algebra.smul_def, ← map_mul, mul_comm y a, ← hy, map_natCast] at h2

/-- Over any Noetherian ring `A`, `FormalRingQ0Lat L M_hi hL U hU hUL A` is Noetherian when
`2 ≤ [F : ℚ]`, `[U.FiniteIndex]`, and `L ≠ ⊥`. -/
theorem isNoetherianRing_formalRingQ0Lat_of_ne_bot (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    (hL_ne : L ≠ ⊥) (A : Type*) [CommRing A] [IsNoetherianRing A] :
    IsNoetherianRing (FormalRingQ0Lat L M_hi hL U hU hUL A) := by
  obtain ⟨M_lo, hM_lo⟩ := exists_fracIdeal_le_of_ne_bot hg hUL hL_ne
  obtain ⟨d₀, hd₀_pos, hd₀_mem⟩ := exists_pos_nat_mem_fracIdeal' M_lo
  obtain ⟨ε, t₀, hε, hε_lt, ht₀, ht₀_half, hdom⟩ := exists_norm_domination_params U hU 2 one_lt_two
  obtain ⟨K, a, ha_pos, -, ha_net⟩ :=
    exists_torus_eps_net_coprime U hU 1 isTotallyPositive_one 1 one_ne_zero ε hε
  have hμ_tot (j : Fin K) : NumberField.IsTotallyPositive ((d₀ : F) * ((a j : 𝓞 F) : F) ^ 2) :=
    (isTotallyPositive_iff.mpr fun _ _ ↦ by simpa using hd₀_pos).mul
      (by simpa [sq] using (ha_pos j).mul (ha_pos j))
  have hμ_mem_lo (j : Fin K) :
      (d₀ : F) * ((a j : 𝓞 F) : F) ^ 2 ∈ (M_lo : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [mul_comm, ← map_pow]
    exact ((M_lo : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (a j ^ 2) hd₀_mem
  have hμ_mem (j : Fin K) : (d₀ : F) * ((a j : 𝓞 F) : F) ^ 2 ∈ L := hM_lo (hμ_mem_lo j)
  let μ (j : Fin K) : PosSupport M_hi :=
    ⟨(d₀ : F) * ((a j : 𝓞 F) : F) ^ 2, hL (hμ_mem j), Or.inr (hμ_tot j)⟩
  have hμ_ne (j : Fin K) : μ j ≠ PosSupport.zero M_hi := fun h0 ↦
    (isTotallyPositive_iff.mp (hμ_tot j) (Classical.arbitrary _) (IsTotallyReal.isReal _)).ne'
      (by have heq := congrArg (fun x : PosSupport M_hi ↦ realEmb (Classical.arbitrary _) x.1) h0
          rwa [show (PosSupport.zero M_hi).1 = (0 : F) from rfl, map_zero] at heq)
  refine isNoetherianRing_of_normDivisionSystem
    { y := fun j ↦ orbitSumLat A (μ j) (hμ_mem j), μ := μ, r_gap := 2, hr_gap := one_lt_two,
      hμ_ne := hμ_ne, hμ_L := hμ_mem,
      hy_unit := fun j ↦ by
        rw [coeff_orbitSumLat, ite_eq_left ⟨1, Subtype.ext (by simp [PosSupport.smulUnit])⟩]
        exact isUnit_one,
      hy_support := fun j ν hνc ↦ Or.inl (by
        rw [coeff_orbitSumLat] at hνc; by_contra h; exact hνc (ite_eq_right h)),
      ε := ε, t₀ := t₀, hε_pos := hε, hε_lt := hε_lt, ht₀_pos := ht₀, ht₀_half := ht₀_half,
      hdom := fun j ν hν ht ↦ hdom M_hi (μ j) (hμ_ne j) ν hν ht,
      hcover := fun ν hν ↦ by
        obtain ⟨j, u, hj⟩ := ha_net ν.1 (ν.2.2.resolve_left fun h ↦ hν (Subtype.ext h))
        refine ⟨j, u, ?_⟩
        have hr_eq := rayApprox_pos_rat_mul (c := d₀) (by exact_mod_cast hd₀_pos) hj
          (by simpa [sq] using (ha_pos j).mul (ha_pos j))
          ((mem_totallyPositiveIntegerUnits.mp (hU u.2)).mul
            (ν.2.2.resolve_left fun h ↦ hν (Subtype.ext h)))
        dsimp only [RayApprox, posNormReal] at hr_eq ⊢
        simpa only [one_div, μ, PosSupport.smulUnit, map_mul, map_natCast, one_mul, map_one,
          Rat.cast_natCast, map_ratCast] using hr_eq }

end FullRank

end Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
