module

public import Lib.ClassField.Places.GaloisDefs
public import Lib.ClassField.Places.Ideles
import Lib.ClassField.Local.ArtinMap
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Shared helpers for totally real cyclic prime-degree extensions

Provides:
1. `exists_isTotallyPositive_approx`: weak approximation with totally positive output.
2. `exists_local_index_prime_subgroup`: open index-`p` subgroup `H ≤ F_vˣ` containing uniformizer
   `x` whose unit part maps into the index-`p` subgroup of `χ.range`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField nonZeroDivisors Pointwise

namespace Lib.HilbertGalois.BaseChange

section TotallyRealHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Totally positive weak approximation on a finite set `S` of finite places of a totally real
number field `F`. -/
theorem exists_isTotallyPositive_approx (S : Finset (New.FinPlace F))
    (U : ∀ u : S, Set (New.LocField u.1))
    (hU_open : ∀ u : S, IsOpen (U u)) (hU_ne : ∀ u : S, (U u).Nonempty) :
    ∃ d : F, New.IsTotallyPositive d ∧
      ∀ (u : New.FinPlace F) (hu : u ∈ S), algebraMap F (New.LocField u) d ∈ U ⟨u, hu⟩ := by
  have _ := ‹NumberField.IsTotallyReal F›
  have _ := ‹Algebra F New.Ω›
  let y : New.𝔸f F := ∑ u : S, New.singleAdele u.1 (hU_ne u).some
  let V : Set (New.𝔸f F) := ⋂ u : S, New.evalAt u.1 ⁻¹' U u
  have hV_open : IsOpen V :=
    isOpen_iInter_of_finite fun u ↦ (hU_open u).preimage (New.continuous_evalAt u.1)
  have hyV : y ∈ V := Set.mem_iInter.mpr fun u ↦ by
    simp only [Set.mem_preimage, y, map_sum]
    rw [Finset.sum_eq_single u]
    · simpa [New.evalAt_apply] using (hU_ne u).some_mem
    · intro w _ hwu
      simp [New.evalAt_apply, New.singleAdele_of_ne (Subtype.coe_ne_coe.mpr hwu).symm]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  obtain ⟨x, hxV⟩ := New.denseRange_algebraMap_finAdele.exists_mem_open hV_open ⟨y, hyV⟩
  have hxU (u : S) : algebraMap F (New.LocField u.1) x ∈ U u := Set.mem_iInter.mp hxV u
  let P : ℕ := 2 * ∏ u ∈ S, u.q
  have hP_ge : 2 ≤ P := Nat.le_mul_of_pos_right 2 (Finset.prod_pos fun u _ ↦ New.FinPlace.q_pos u)
  have h_loc (u : S) : ∀ᶠ k : ℕ in Filter.atTop,
      algebraMap F (New.LocField u.1) (x + (P : F) ^ k) ∈ U u := by
    have hq_mem : (u.1.q : 𝓞 F) ∈ u.1.asIdeal := Ideal.absNorm_mem u.1.asIdeal
    obtain ⟨m, hm⟩ : u.1.q ∣ P := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ u.2) 2
    have hP_mem : (P : 𝓞 F) ∈ u.1.asIdeal := by
      rw [hm, Nat.cast_mul]; exact u.1.asIdeal.mul_mem_right _ hq_mem
    have hPv : Valued.v (algebraMap F (New.LocField u.1) (P : F)) < 1 := by
      rw [show (P : F) = algebraMap (𝓞 F) F (P : 𝓞 F) from rfl, New.v_algebraMap_eq_intValuation]
      exact (intValuation_lt_one_iff_mem u.1 _).mpr hP_mem
    have hPv_le : Valued.v (algebraMap F (New.LocField u.1) (P : F)) ≤ WithZero.exp (-1) := by
      rcases eq_or_ne (Valued.v (algebraMap F (New.LocField u.1) (P : F))) 0 with h0 | hne
      · rw [h0]; exact zero_le
      · obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hne
        have hg' : WithZero.exp g.toAdd = Valued.v (algebraMap F (New.LocField u.1) (P : F)) := hg
        rw [← hg'] at hPv ⊢
        rw [WithZero.exp_le_exp]
        have hlt : g.toAdd < 0 := by simpa [← WithZero.exp_zero, WithZero.exp_lt_exp] using hPv
        omega
    have h_zero : Filter.Tendsto (fun k : ℕ ↦ (algebraMap F (New.LocField u.1) (P : F)) ^ k)
        Filter.atTop (nhds 0) := by
      rw [Filter.tendsto_iff_forall_eventually_mem]
      intro W hW
      obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hW
      have hγ_ne : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 :=
        (map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective).mpr
          γ.ne_zero
      obtain ⟨g₀, hg₀⟩ := WithZero.ne_zero_iff_exists.mp hγ_ne
      refine Filter.eventually_atTop.mpr ⟨Int.toNat (-g₀.toAdd) + 1, fun k hk ↦ hγ ?_⟩
      change Valued.v.restrict ((algebraMap F (New.LocField u.1) (P : F)) ^ k) < γ.1
      rw [Valuation.restrict_lt_iff_lt_embedding]
      have hpow : Valued.v ((algebraMap F (New.LocField u.1) (P : F)) ^ k) ≤
          WithZero.exp (-(k : ℤ)) := by
        rw [map_pow]
        calc (Valued.v (algebraMap F (New.LocField u.1) (P : F))) ^ k
            ≤ (WithZero.exp (-1)) ^ k := pow_le_pow_left' hPv_le k
          _ = WithZero.exp (-(k : ℤ)) := by
              rw [← WithZero.exp_nsmul, nsmul_eq_mul]; congr 1; omega
      refine hpow.trans_lt ?_
      rw [← hg₀]
      change WithZero.exp (-(k : ℤ)) < WithZero.exp g₀.toAdd
      rw [WithZero.exp_lt_exp]
      omega
    have h_tendsto : Filter.Tendsto
        (fun k : ℕ ↦ algebraMap F (New.LocField u.1) (x + (P : F) ^ k))
        Filter.atTop (nhds (algebraMap F (New.LocField u.1) x)) := by
      simpa only [map_add, map_pow, add_zero] using tendsto_const_nhds.add h_zero
    exact h_tendsto.eventually ((hU_open u).mem_nhds (hxU u))
  have h_pos (φ : F →+* ℝ) : ∀ᶠ k : ℕ in Filter.atTop, 0 < φ (x + (P : F) ^ k) := by
    have hP1 : (1 : ℝ) < P := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.one_lt_two hP_ge)
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hP1).eventually_gt_atTop (-φ x)] with k hk
    simpa [map_add, map_pow, add_comm] using neg_lt_iff_pos_add.mp hk
  obtain ⟨k, hk_pos, hk_loc⟩ :=
    ((Filter.eventually_all.mpr h_pos).and (Filter.eventually_all.mpr h_loc)).exists
  exact ⟨x + (P : F) ^ k, hk_pos, fun u hu ↦ hk_loc ⟨u, hu⟩⟩

/-- Given a nontrivial continuous local unit character `χ : 𝓞_vˣ →* ℂˣ`, a uniformizer `x ∈ F_vˣ`,
and a prime `p ∣ #χ.range`, constructs an open index-`p` subgroup `H ≤ F_vˣ` containing `x` whose
intersection with `𝓞_vˣ` maps into the index-`p` subgroup of `χ.range`. -/
theorem exists_local_index_prime_subgroup (v : New.FinPlace F)
    (χ : (New.LocInt v)ˣ →* ℂˣ) (hχ_open : IsOpen (χ.ker : Set (New.LocInt v)ˣ))
    (hχ_ne : χ ≠ 1) (x : (New.LocField v)ˣ) (hx : Valued.v x.val = WithZero.exp (-1))
    (p : ℕ) (hp : p.Prime) (hp_dvd : p ∣ Nat.card χ.range) :
    ∃ H : Subgroup (New.LocField v)ˣ,
      IsOpen (H : Set (New.LocField v)ˣ) ∧ H.index = p ∧ x ∈ H ∧
      (∃ u : (New.LocInt v)ˣ, Units.map (New.LocInt v).subtype.toMonoidHom u ∉ H) ∧
      ∀ u : (New.LocInt v)ˣ, Units.map (New.LocInt v).subtype.toMonoidHom u ∈ H →
        χ u ^ (Nat.card χ.range / p) = 1 := by
  have _ := ‹NumberField.IsTotallyReal F›
  have _ := ‹Algebra F New.Ω›
  have _ := hχ_ne
  let : CompactSpace (New.LocInt v) := New.compactSpace_LocInt v
  have h_comp : IsCompact (Set.univ : Set (New.LocInt v)ˣ) := by
    rw [← Set.preimage_univ (f := Units.embedProduct (New.LocInt v))]
    exact Units.isClosedEmbedding_embedProduct.isCompact_preimage isCompact_univ
  have h_compact : CompactSpace (New.LocInt v)ˣ := ⟨h_comp⟩
  have : DiscreteTopology ((New.LocInt v)ˣ ⧸ χ.ker) := QuotientGroup.discreteTopology hχ_open
  have : Finite ((New.LocInt v)ˣ ⧸ χ.ker) := finite_of_compact_of_discrete
  have : Finite χ.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange χ).toEquiv
  let m : ℕ := Nat.card χ.range / p
  let K₀ : Subgroup χ.range := (powMonoidHom m).ker
  have hK₀_idx : K₀.index = p := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := χ.range)
    have hrange : (powMonoidHom m : χ.range →* χ.range).range = Subgroup.zpowers (g ^ m) := by
      ext z
      refine ⟨?_, ?_⟩
      · rintro ⟨w, rfl⟩
        obtain ⟨k, rfl⟩ := hg w
        exact ⟨k, by simp only [powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm]⟩
      · rintro ⟨k, rfl⟩
        exact ⟨g ^ k, by simp only [powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm]⟩
    rw [Subgroup.index_ker, hrange, Nat.card_zpowers, orderOf_pow,
      orderOf_eq_card_of_forall_mem_zpowers hg]
    have hm_dvd : m ∣ Nat.card χ.range := Nat.div_dvd_of_dvd hp_dvd
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd Nat.card_pos hp_dvd) hp.pos
    rw [Nat.gcd_eq_right hm_dvd]
    have hcard_eq : Nat.card χ.range = p * m := (Nat.mul_div_cancel' hp_dvd).symm
    rw [hcard_eq, Nat.mul_div_left p hm_pos]
  let K : Subgroup (New.LocInt v)ˣ := K₀.comap χ.rangeRestrict
  have hK_idx : K.index = p := by
    rw [Subgroup.index_comap_of_surjective _ χ.rangeRestrict_surjective, hK₀_idx]
  have hv_unit (g : (New.LocField v)ˣ) :
      Valued.v (g * x ^ WithZero.log (Valued.v g.val)).val = 1 := by
    rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hx]
    have hg0 : Valued.v g.val ≠ 0 := by simp
    conv_lhs => lhs; rw [← WithZero.exp_log hg0]
    rw [← WithZero.exp_zsmul, ← WithZero.exp_add]
    simp
  let proj : (New.LocField v)ˣ →* (New.LocInt v)ˣ :=
    { toFun := fun g ↦
        ⟨⟨(g * x ^ WithZero.log (Valued.v g.val)).val, New.mem_LocInt.mpr (hv_unit g).le⟩,
         ⟨(g * x ^ WithZero.log (Valued.v g.val))⁻¹.val, New.mem_LocInt.mpr
           (by rw [Units.val_inv_eq_inv_val, map_inv₀, hv_unit g, inv_one])⟩,
         Subtype.ext (by
           rw [MulMemClass.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
             OneMemClass.coe_one]),
         Subtype.ext (by
           rw [MulMemClass.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
             OneMemClass.coe_one])⟩
      map_one' := by apply Units.ext; apply Subtype.ext; simp
      map_mul' := fun a b ↦ by
        apply Units.ext; apply Subtype.ext
        change (a * b * x ^ WithZero.log (Valued.v (a * b).val)).val =
          (a * x ^ WithZero.log (Valued.v a.val)).val *
            (b * x ^ WithZero.log (Valued.v b.val)).val
        have ha0 : Valued.v a.val ≠ 0 := by simp
        have hb0 : Valued.v b.val ≠ 0 := by simp
        rw [Units.val_mul (a := a) (b := b), map_mul, WithZero.log_mul ha0 hb0, zpow_add]
        simp only [Units.val_mul]
        ring }
  let H : Subgroup (New.LocField v)ˣ := K.comap proj
  have h_proj_ι (u : (New.LocInt v)ˣ) :
      proj (Units.map (New.LocInt v).subtype.toMonoidHom u) = u := by
    have hu1 : Valued.v (Units.map (New.LocInt v).subtype.toMonoidHom u).val = 1 := by
      have h1 : Valued.v (u.val : New.LocField v) ≤ 1 := New.mem_LocInt.mp u.val.prop
      have h2 : Valued.v ((u⁻¹).val : New.LocField v) ≤ 1 := New.mem_LocInt.mp (u⁻¹).val.prop
      have hmul : (u.val : New.LocField v) * ((u⁻¹).val : New.LocField v) = 1 := by
        rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, OneMemClass.coe_one]
      refine le_antisymm h1 (not_lt.mp fun hlt ↦ ?_)
      have : Valued.v (1 : New.LocField v) < 1 := by
        rw [← hmul, Valuation.map_mul]; exact mul_lt_one_of_lt_of_le hlt h2
      simp at this
    apply Units.ext; apply Subtype.ext
    change ((Units.map (New.LocInt v).subtype.toMonoidHom u) *
      x ^ WithZero.log (Valued.v (Units.map (New.LocInt v).subtype.toMonoidHom u).val)).val =
      (u.val : New.LocField v)
    rw [hu1, WithZero.log_one, zpow_zero, mul_one]
    rfl
  have h_proj_surj : Function.Surjective proj := fun u ↦ ⟨_, h_proj_ι u⟩
  have hH_idx : H.index = p := by
    rw [Subgroup.index_comap_of_surjective _ h_proj_surj, hK_idx]
  have hH_open : IsOpen (H : Set (New.LocField v)ˣ) := by
    refine New.isOpen_of_forall_pow_mem hp.ne_zero fun y ↦ ?_
    rw [← hH_idx]
    exact H.pow_index_mem y
  refine ⟨H, hH_open, hH_idx, ?_, ?_, ?_⟩
  · change proj x ∈ K
    have hx_proj : proj x = 1 := by
      apply Units.ext; apply Subtype.ext
      change (x * x ^ WithZero.log (Valued.v x.val)).val = 1
      simp [hx]
    rw [hx_proj]
    exact one_mem K
  · have hK_ne_top : K ≠ ⊤ := fun htop ↦ by
      rw [htop, Subgroup.index_top] at hK_idx
      exact hp.ne_one hK_idx.symm
    obtain ⟨u, hu⟩ : ∃ u : (New.LocInt v)ˣ, u ∉ K := by
      by_contra! hall
      exact hK_ne_top (eq_top_iff.mpr fun u _ ↦ hall u)
    exact ⟨u, fun hmem ↦ hu (by
      change proj (Units.map (New.LocInt v).subtype.toMonoidHom u) ∈ K at hmem
      rwa [h_proj_ι] at hmem)⟩
  · intro u hu
    change proj (Units.map (New.LocInt v).subtype.toMonoidHom u) ∈ K at hu
    rw [h_proj_ι] at hu
    change (χ.rangeRestrict u) ^ m = 1 at hu
    exact congrArg Subtype.val hu

end TotallyRealHelpers

end Lib.HilbertGalois.BaseChange
