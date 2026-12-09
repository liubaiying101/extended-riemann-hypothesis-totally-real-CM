module

public import Lib.HilbertModularForms.Newforms.LocalBorelAvgBase
import Lib.HilbertModularForms.Hecke.CosetDecomp
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# `diag(ϖ_𝔭, 1)` intertwining of `localBorelAvg` with `q_𝔭^{-k/2} · U_𝔭`

Proves `localBorelAvg_diag_uniformizer_eq_heckeU` and assembles `exists_localBorelAvg_heckeU_compat`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma inv_localB1_entries {𝔭 : HeightOneSpectrum (𝓞 F)} (a : localB1 𝔭) :
    a⁻¹.1.1 0 0 = (a.1.1 0 0)⁻¹ ∧ a⁻¹.1.1 0 1 = -(a.1.1 0 0)⁻¹ * a.1.1 0 1 := by
  have hmul : a⁻¹.1.1 * a.1.1 = 1 := by change (a.1⁻¹ * a.1).1 = 1; simp
  have h00 : a⁻¹.1.1 0 0 = (a.1.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_left <| by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, a.2.2.2.1] using congrFun (congrFun hmul 0) 0
  have h := congrFun (congrFun hmul 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, a.2.2.2.2, mul_one, h00,
    show (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) 0 1 = 0 by rfl] at h
  exact ⟨h00, by rw [eq_neg_of_add_eq_zero_right h, neg_mul]⟩

private def localB1CongH (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) : Subgroup (localB1 𝔭) where
  carrier := {g | Valued.v (g.1.1 0 0 - 1) ≤ WithZero.exp (-(m : ℤ)) ∧
    Valued.v (g.1.1 0 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ))}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have h00 : (a * b).1.1 0 0 - 1 = (a.1.1 0 0 - 1) * b.1.1 0 0 + (b.1.1 0 0 - 1) := by
      change (a.1.1 * b.1.1) 0 0 - 1 = _; simp [Matrix.mul_apply, Fin.sum_univ_two, b.2.2.2.1]; ring
    have h01 : (a * b).1.1 0 1 = a.1.1 0 0 * b.1.1 0 1 + a.1.1 0 1 := by
      change (a.1.1 * b.1.1) 0 1 = _; simp [Matrix.mul_apply, Fin.sum_univ_two, b.2.2.2.2]
    exact ⟨h00 ▸ (Valued.v.map_add _ _).trans (max_le (by rw [map_mul, b.2.1, mul_one]; exact ha.1) hb.1),
      h01 ▸ (Valued.v.map_add _ _).trans (max_le (by rw [map_mul, a.2.1, one_mul]; exact hb.2) ha.2)⟩
  inv_mem' {a} ha := by
    obtain ⟨h00, h01⟩ := inv_localB1_entries a
    have ha_ne : a.1.1 0 0 ≠ 0 := fun h0 ↦ by have hv := a.2.1; simp [h0] at hv
    have hval : Valued.v (a.1.1 0 0)⁻¹ = 1 := by rw [map_inv₀, a.2.1, inv_one]
    exact ⟨by rw [h00, show (a.1.1 0 0)⁻¹ - 1 = -(a.1.1 0 0)⁻¹ * (a.1.1 0 0 - 1) by
        field_simp [ha_ne]; ring, map_mul, Valuation.map_neg, hval, one_mul]; exact ha.1,
      by rw [h01, map_mul, Valuation.map_neg, hval, one_mul]; exact ha.2⟩

omit [NumberField.IsTotallyReal F] in
private lemma mem_localB1Cong_iff (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) (g : localB1 𝔭) :
    g ∈ localB1Cong 𝔭 m ↔ Valued.v (g.1.1 0 0 - 1) ≤ WithZero.exp (-(m : ℤ)) ∧
      Valued.v (g.1.1 0 1) ≤ WithZero.exp (-(m : ℤ)) := by
  rw [localB1Cong, Subgroup.mem_comap, Subgroup.coe_subtype, mem_localPrincipalCong_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ ⟨by simpa using h 0 0, by simpa using h 0 1⟩, fun ⟨h00, h01⟩ ↦ ?_⟩
  have mem_loc : ∀ {x : localB1 𝔭} (i j : Fin 2), x.1.1 i j ∈ New.LocInt 𝔭 := fun {x} i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [New.mem_LocInt, x.2.1.le, x.2.2.1, x.2.2.2.1, x.2.2.2.2, zero_mem, one_mem]
  refine ⟨mem_loc, fun i j ↦ mem_loc (x := g⁻¹) i j, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [h00, h01, g.2.2.2.1, g.2.2.2.2]

omit [NumberField.IsTotallyReal F] in
private lemma diag_conj_entries {𝔭 : HeightOneSpectrum (𝓞 F)} (ϖ : (New.LocField 𝔭)ˣ)
    (h : localB1 𝔭) (i j : Fin 2) :
    ((TauCeti.diagGL ![ϖ, 1])⁻¹ * h.1 * TauCeti.diagGL ![ϖ, 1]).1 i j =
      !![h.1.1 0 0, (ϖ⁻¹ : New.LocField 𝔭) * h.1.1 0 1; 0, 1] i j := by
  have hd_inv : (TauCeti.diagGL ![ϖ, 1])⁻¹ = TauCeti.diagGL ![ϖ⁻¹, 1] := inv_eq_of_mul_eq_one_left <| by
    ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [Units.val_mul, Units.val_mul, hd_inv]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h.2.2.2.1, h.2.2.2.2]
  linear_combination h.1.1 0 0 * inv_mul_cancel₀ ϖ.ne_zero

omit [NumberField.IsTotallyReal F] in
private lemma conj_localB1CongH_mem_localPrincipalCong {𝔭 : HeightOneSpectrum (𝓞 F)} {m : ℕ}
    {h : localB1 𝔭} (hh : h ∈ localB1CongH 𝔭 m) :
    (TauCeti.diagGL ![New.uniformizer 𝔭, 1])⁻¹ * h.1 *
        TauCeti.diagGL ![New.uniformizer 𝔭, 1] ∈ localPrincipalCong 𝔭 m := by
  let ϖ := New.uniformizer 𝔭
  have hvϖ : Valued.v ((ϖ : New.LocField 𝔭)⁻¹) = WithZero.exp 1 := by
    rw [map_inv₀, New.v_uniformizer, ← WithZero.exp_neg, neg_neg]
  have hval : ∀ {x : localB1 𝔭}, x ∈ localB1CongH 𝔭 m →
      Valued.v ((ϖ : New.LocField 𝔭)⁻¹ * x.1.1 0 1) ≤ WithZero.exp (-(m : ℤ)) := fun hx ↦ by
    rw [map_mul, hvϖ]; exact (mul_le_mul' le_rfl hx.2).trans_eq (by rw [← WithZero.exp_add]; congr 1; omega)
  have mem_dconj : ∀ {x : localB1 𝔭}, x ∈ localB1CongH 𝔭 m → ∀ i j,
      ((TauCeti.diagGL ![ϖ, 1])⁻¹ * x.1 * TauCeti.diagGL ![ϖ, 1]).1 i j ∈ New.LocInt 𝔭 := fun {x} hx i j ↦ by
    rw [diag_conj_entries]; fin_cases i <;> fin_cases j <;> dsimp <;> rw [New.mem_LocInt]
    · exact x.2.1.le
    · exact (hval hx).trans (WithZero.exp_le_exp.mpr (by omega))
    · simp
    · simp
  have hinv : ((TauCeti.diagGL ![ϖ, 1])⁻¹ * h.1 * TauCeti.diagGL ![ϖ, 1])⁻¹ =
      (TauCeti.diagGL ![ϖ, 1])⁻¹ * (h⁻¹ : localB1 𝔭).1 * TauCeti.diagGL ![ϖ, 1] := by rw [Subgroup.coe_inv]; group
  rw [mem_localPrincipalCong_iff]
  refine ⟨mem_dconj hh, fun i j ↦ hinv ▸ mem_dconj ((localB1CongH 𝔭 m).inv_mem hh) i j, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> rw [diag_conj_entries] <;> simp [hh.1]
  rw [← hvϖ, ← map_mul]; exact hval hh

private noncomputable def quotEquivProd {G : Type*} [Group G] {K H : Subgroup G} (hKH : K ≤ H) :
    (G ⧸ K) ≃ (G ⧸ H) × (H ⧸ K.subgroupOf H) :=
  let π : G ⧸ K → G ⧸ H := Quotient.lift QuotientGroup.mk
    fun _ _ hab ↦ QuotientGroup.eq.mpr (hKH (QuotientGroup.leftRel_apply.mp hab))
  have hπ_out : ∀ q : G ⧸ K, (π q).out⁻¹ * q.out ∈ H := fun q ↦ QuotientGroup.eq.mp <| by
    rw [QuotientGroup.out_eq']; change π q = π (QuotientGroup.mk q.out); rw [QuotientGroup.out_eq']
  { toFun := fun q ↦ (π q, QuotientGroup.mk ⟨(π q).out⁻¹ * q.out, hπ_out q⟩)
    invFun := fun p ↦ QuotientGroup.mk (p.1.out * p.2.out.1)
    left_inv := fun q ↦ by
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      have h1 := QuotientGroup.eq.mp (QuotientGroup.out_eq'
        (QuotientGroup.mk ⟨(π q).out⁻¹ * q.out, hπ_out q⟩ : H ⧸ K.subgroupOf H))
      rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at h1
      exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using h1)
    right_inv := fun ⟨c, hb⟩ ↦ by
      let q : G ⧸ K := QuotientGroup.mk (c.out * hb.out.1)
      have hπ : π q = c := by
        change QuotientGroup.mk (c.out * hb.out.1) = c; rw [← QuotientGroup.out_eq' c, QuotientGroup.eq]; simp [hb.out.2]
      refine Prod.ext hπ ?_
      have hq : (c.out * hb.out.1)⁻¹ * q.out ∈ K := QuotientGroup.eq.mp (QuotientGroup.out_eq' q).symm
      conv_rhs => rw [← QuotientGroup.out_eq' hb]
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
      change ((π q).out⁻¹ * q.out)⁻¹ * hb.out.1 ∈ K; rw [congrArg Quotient.out hπ]; simpa [mul_assoc] using K.inv_mem hq }

omit [NumberField.IsTotallyReal F] in
private lemma val_le_exp_neg_succ_iff {𝔭 : HeightOneSpectrum (𝓞 F)} (m : ℕ) (y : New.LocField 𝔭) :
    Valued.v y ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) ↔
      Valued.v (((New.uniformizer 𝔭 : New.LocField 𝔭)⁻¹) ^ m * y) < 1 := by
  have hv : Valued.v (((New.uniformizer 𝔭 : New.LocField 𝔭)⁻¹) ^ m) = WithZero.exp (m : ℤ) := by
    rw [map_pow, map_inv₀, New.v_uniformizer, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul]; simp
  rw [map_mul, hv]; rcases eq_or_ne (Valued.v y) 0 with hy0 | hy0
  · simp [hy0]
  · rw [← WithZero.exp_log hy0, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp, WithZero.exp_lt_exp]; omega

omit [NumberField.IsTotallyReal F] in
private lemma card_localB1CongH (𝔭 : HeightOneSpectrum (𝓞 F)) {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (localB1 𝔭 ⧸ localB1CongH 𝔭 m) = Ideal.absNorm 𝔭.asIdeal * Nat.card (localB1 𝔭 ⧸ localB1Cong 𝔭 m) ∧
      Nat.card (localB1CongH 𝔭 m ⧸ (localB1Cong 𝔭 (m + 1)).subgroupOf (localB1CongH 𝔭 m)) = Ideal.absNorm 𝔭.asIdeal := by
  have _ := finite_localB1_quot 𝔭 (m + 1); have _ := finite_localB1_quot 𝔭 m; let H := localB1CongH 𝔭 m
  have hH_le : H ≤ localB1Cong 𝔭 m := fun g hg ↦ (mem_localB1Cong_iff 𝔭 m g).mpr ⟨hg.1, hg.2.trans (WithZero.exp_le_exp.mpr (by omega))⟩
  have hsucc_le : localB1Cong 𝔭 (m + 1) ≤ H := fun g hg ↦ by rw [mem_localB1Cong_iff] at hg; exact ⟨hg.1.trans (WithZero.exp_le_exp.mpr (by omega)), hg.2⟩
  have hcard1 : Nat.card (localB1 𝔭 ⧸ H) = Nat.card (localB1 𝔭 ⧸ localB1Cong 𝔭 m) *
      Nat.card (localB1Cong 𝔭 m ⧸ H.subgroupOf (localB1Cong 𝔭 m)) := by rw [Nat.card_congr (quotEquivProd hH_le), Nat.card_prod]
  have hcard2 : Nat.card (localB1 𝔭 ⧸ localB1Cong 𝔭 (m + 1)) =
      Nat.card (localB1 𝔭 ⧸ H) * Nat.card (H ⧸ (localB1Cong 𝔭 (m + 1)).subgroupOf H) := by rw [Nat.card_congr (quotEquivProd hsucc_le), Nat.card_prod]
  let ϖ : New.LocField 𝔭 := New.uniformizer 𝔭
  have hv_pow : Valued.v (ϖ⁻¹ ^ m) = WithZero.exp (m : ℤ) := by
    rw [map_pow, map_inv₀, New.v_uniformizer, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul]; simp
  have h_sub_01 : ∀ a b : localB1 𝔭, Valued.v ((a⁻¹ * b).1.1 0 1) = Valued.v (a.1.1 0 1 - b.1.1 0 1) := fun a b ↦ by
    obtain ⟨h00, h01⟩ := inv_localB1_entries a
    rw [show (a⁻¹ * b).1.1 0 1 = -(a.1.1 0 0)⁻¹ * (a.1.1 0 1 - b.1.1 0 1) by
        change (a⁻¹.1.1 * b.1.1) 0 1 = _; rw [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, b.2.2.2.2]; ring,
      map_mul, Valuation.map_neg, map_inv₀, a.2.1, inv_one, one_mul]
  have h_sub_00 : ∀ a b : localB1 𝔭, Valued.v ((a⁻¹ * b).1.1 0 0 - 1) = Valued.v ((a.1.1 0 0 - 1) - (b.1.1 0 0 - 1)) := fun a b ↦ by
    obtain ⟨h00, _⟩ := inv_localB1_entries a
    have ha_ne : a.1.1 0 0 ≠ 0 := fun h0 ↦ by have hv := a.2.1; simp [h0] at hv
    rw [show (a⁻¹ * b).1.1 0 0 - 1 = -(a.1.1 0 0)⁻¹ * ((a.1.1 0 0 - 1) - (b.1.1 0 0 - 1)) by
        change (a⁻¹.1.1 * b.1.1) 0 0 - 1 = _; rw [Matrix.mul_apply, Fin.sum_univ_two, h00, b.2.2.2.1, mul_zero, add_zero]; field_simp [ha_ne]; ring,
      map_mul, Valuation.map_neg, map_inv₀, a.2.1, inv_one, one_mul]
  have hres : ∀ x y : New.LocInt 𝔭, IsLocalRing.residue (New.LocInt 𝔭) x = IsLocalRing.residue (New.LocInt 𝔭) y ↔
      Valued.v ((x : New.LocField 𝔭) - y) < 1 := fun x y ↦ by erw [New.residue_eq_iff_valuation_sub_lt_one]
  have : Finite (New.ResField 𝔭) := New.instFiniteResField 𝔭
  have hle_q : ∀ {K₁ K₂ : Subgroup (localB1 𝔭)} (f : K₁ → New.ResField 𝔭),
      (∀ a b, (a⁻¹ * b : K₁).1 ∈ K₂ ↔ f a = f b) → Nat.card (K₁ ⧸ K₂.subgroupOf K₁) ≤ Ideal.absNorm 𝔭.asIdeal :=
    fun f hf ↦ (Nat.card_le_card_of_injective (Quotient.lift f fun _ _ h ↦ (hf _ _).mp <| by
      simpa [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] using h)
      (Quotient.ind₂ fun _ _ h ↦ Quotient.sound <| by
      simpa [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] using
        (hf _ _).mpr h)).trans_eq (New.card_ResField 𝔭)
  have hA_le : Nat.card (localB1Cong 𝔭 m ⧸ H.subgroupOf (localB1Cong 𝔭 m)) ≤ Ideal.absNorm 𝔭.asIdeal := by
    let ψ : localB1Cong 𝔭 m → New.ResField 𝔭 := fun g ↦ IsLocalRing.residue (New.LocInt 𝔭) ⟨ϖ⁻¹ ^ m * g.1.1.1 0 1, New.mem_LocInt.mpr <| by
      rw [map_mul, hv_pow]; exact (mul_le_mul' le_rfl ((mem_localB1Cong_iff 𝔭 m g.1).mp g.2).2).trans_eq (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])⟩
    refine hle_q ψ fun g₁ g₂ ↦ ?_
    have h1 : ψ g₁ = ψ g₂ ↔ Valued.v (ϖ⁻¹ ^ m * (g₁.1.1.1 0 1 - g₂.1.1.1 0 1)) < 1 := by
      rw [hres]; change Valued.v (ϖ⁻¹ ^ m * g₁.1.1.1 0 1 - ϖ⁻¹ ^ m * g₂.1.1.1 0 1) < 1 ↔ _; rw [← mul_sub]
    rw [h1, ← val_le_exp_neg_succ_iff m, ← h_sub_01]
    exact ⟨fun hg ↦ hg.2, fun h01 ↦ ⟨((mem_localB1Cong_iff 𝔭 m _).mp ((localB1Cong 𝔭 m).mul_mem ((localB1Cong 𝔭 m).inv_mem g₁.2) g₂.2)).1, h01⟩⟩
  have hB_le : Nat.card (H ⧸ (localB1Cong 𝔭 (m + 1)).subgroupOf H) ≤ Ideal.absNorm 𝔭.asIdeal := by
    let ψ : H → New.ResField 𝔭 := fun h ↦ IsLocalRing.residue (New.LocInt 𝔭) ⟨ϖ⁻¹ ^ m * (h.1.1.1 0 0 - 1), New.mem_LocInt.mpr <| by
      rw [map_mul, hv_pow]; exact (mul_le_mul' le_rfl h.2.1).trans_eq (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])⟩
    refine hle_q ψ fun h₁ h₂ ↦ ?_
    have h1 : ψ h₁ = ψ h₂ ↔ Valued.v (ϖ⁻¹ ^ m * ((h₁.1.1.1 0 0 - 1) - (h₂.1.1.1 0 0 - 1))) < 1 := by
      rw [hres]; change Valued.v (ϖ⁻¹ ^ m * (h₁.1.1.1 0 0 - 1) - ϖ⁻¹ ^ m * (h₂.1.1.1 0 0 - 1)) < 1 ↔ _; rw [← mul_sub]
    rw [mem_localB1Cong_iff, h1, ← val_le_exp_neg_succ_iff m, ← h_sub_00]
    exact ⟨fun hg ↦ hg.1, fun h00 ↦ ⟨h00, (H.mul_mem (H.inv_mem h₁.2) h₂.2).2⟩⟩
  have hprod : Nat.card (localB1Cong 𝔭 m ⧸ H.subgroupOf (localB1Cong 𝔭 m)) *
      Nat.card (H ⧸ (localB1Cong 𝔭 (m + 1)).subgroupOf H) = (Ideal.absNorm 𝔭.asIdeal) ^ 2 :=
    Nat.mul_left_cancel Nat.card_pos <| by rw [← mul_assoc, ← hcard1, ← hcard2, card_localB1_quot_succ 𝔭 hm, mul_comm]
  have hq : 0 < Ideal.absNorm 𝔭.asIdeal := New.FinPlace.q_pos 𝔭; rw [sq] at hprod
  exact ⟨by rw [hcard1, show Nat.card (localB1Cong 𝔭 m ⧸ H.subgroupOf (localB1Cong 𝔭 m)) = Ideal.absNorm 𝔭.asIdeal by nlinarith, mul_comm], by nlinarith⟩

omit [NumberField.IsTotallyReal F] in
private lemma rightTranslate_mul (a b : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (v : AdelicFn F) :
    rightTranslate (a * b) v = rightTranslate a (rightTranslate b v) := by ext z x; simp [rightTranslate, mul_assoc]

theorem localBorelAvg_diag_uniformizer_eq_heckeU {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ} {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1)
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 ψ)
    {m : ℕ} (hm : 1 ≤ m) {v : AdelicFn F} (hv : v ∈ localSubrep 𝔭 f)
    (hfix : ∀ u ∈ localPrincipalCong 𝔭 m, rightTranslate (singlePlaceGL 𝔭 u) v = v) :
    localBorelAvg 𝔭 (m + 1)
        (rightTranslate (singlePlaceGL 𝔭 (TauCeti.diagGL ![New.uniformizer 𝔭, 1])) v) =
      (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) •
        heckeU k (𝔫 * primeIdeal0 𝔭 ^ (m + 1)) (primeIdeal0 𝔭) (localBorelAvg 𝔭 m v) := by
  classical
  let 𝔮 := primeIdeal0 𝔭; have h𝔮_prime : 𝔮.1.IsPrime := 𝔭.isPrime
  have hp_eq : primePlace 𝔮 h𝔮_prime = 𝔭 := HeightOneSpectrum.ext rfl
  let ϖ := New.uniformizer 𝔭; let d : GL (Fin 2) (New.LocField 𝔭) := TauCeti.diagGL ![ϖ, 1]; let H := localB1CongH 𝔭 m
  have hcoset_fix : ∀ x y : localB1 𝔭, x⁻¹ * y ∈ H →
      rightTranslate (singlePlaceGL 𝔭 x.1) (rightTranslate (singlePlaceGL 𝔭 d) v) =
        rightTranslate (singlePlaceGL 𝔭 y.1) (rightTranslate (singlePlaceGL 𝔭 d) v) := fun x y hxy ↦ by
    have hH : rightTranslate (singlePlaceGL 𝔭 (x⁻¹ * y).1) (rightTranslate (singlePlaceGL 𝔭 d) v) = rightTranslate (singlePlaceGL 𝔭 d) v := by
      rw [← rightTranslate_mul, ← map_mul, show (x⁻¹ * y).1 * d = d * (d⁻¹ * (x⁻¹ * y).1 * d) by group,
        map_mul, rightTranslate_mul, hfix _ (conj_localB1CongH_mem_localPrincipalCong hxy)]
    rw [show y.1 = x.1 * (x⁻¹ * y).1 by rw [← Subgroup.coe_mul, mul_inv_cancel_left], map_mul, rightTranslate_mul, hH]
  have _ := finite_localB1_quot 𝔭 (m + 1); have _ := finite_localB1_quot 𝔭 m
  have hsucc_le : localB1Cong 𝔭 (m + 1) ≤ H := fun g hg ↦ by rw [mem_localB1Cong_iff] at hg; exact ⟨hg.1.trans (WithZero.exp_le_exp.mpr (by omega)), hg.2⟩
  let e_H := quotEquivProd hsucc_le
  have _ : Finite ((localB1 𝔭 ⧸ H) × (H ⧸ (localB1Cong 𝔭 (m + 1)).subgroupOf H)) := Finite.of_equiv _ e_H
  have _ : Finite (localB1 𝔭 ⧸ H) := Finite.of_injective (fun c ↦ (c, (QuotientGroup.mk 1 : H ⧸ (localB1Cong 𝔭 (m + 1)).subgroupOf H))) fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have _ : Finite (H ⧸ (localB1Cong 𝔭 (m + 1)).subgroupOf H) := Finite.of_injective (fun b ↦ ((QuotientGroup.mk 1 : localB1 𝔭 ⧸ H), b)) fun _ _ h ↦ (Prod.ext_iff.mp h).2
  let _ : Fintype (localB1 𝔭 ⧸ localB1Cong 𝔭 (m + 1)) := Fintype.ofFinite _; let _ : Fintype (localB1 𝔭 ⧸ localB1Cong 𝔭 m) := Fintype.ofFinite _
  let _ : Fintype (localB1 𝔭 ⧸ H) := Fintype.ofFinite _; let _ : Fintype (H ⧸ (localB1Cong 𝔭 (m + 1)).subgroupOf H) := Fintype.ofFinite _
  have hcardH := card_localB1CongH 𝔭 hm
  have hcard_H : Nat.card (H ⧸ (localB1Cong 𝔭 (m + 1)).subgroupOf H) = Ideal.absNorm 𝔭.asIdeal := hcardH.2
  have hLHS : localBorelAvg 𝔭 (m + 1) (rightTranslate (singlePlaceGL 𝔭 d) v) =
      ((Ideal.absNorm 𝔭.asIdeal : ℂ)⁻¹ * (Nat.card (localB1 𝔭 ⧸ localB1Cong 𝔭 m) : ℂ)⁻¹) •
      ∑ c : localB1 𝔭 ⧸ H, rightTranslate (singlePlaceGL 𝔭 (c.out.1 * d)) v := by
    rw [localBorelAvg, LinearMap.smul_apply, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
    have hterm : ∀ q : localB1 𝔭 ⧸ localB1Cong 𝔭 (m + 1),
        rightTranslate (singlePlaceGL 𝔭 q.out.1) (rightTranslate (singlePlaceGL 𝔭 d) v) = rightTranslate (singlePlaceGL 𝔭 ((e_H q).1.out.1 * d)) v := fun q ↦ by
      have hrel : (e_H q).1.out⁻¹ * q.out ∈ H := QuotientGroup.eq.mp <| by
        rw [QuotientGroup.out_eq']; change Quotient.lift QuotientGroup.mk _ q = QuotientGroup.mk q.out
        (conv_lhs => rw [← QuotientGroup.out_eq' q]); rfl
      rw [← hcoset_fix _ _ hrel, ← rightTranslate_mul, ← map_mul]
    simp_rw [hterm]
    rw [Fintype.sum_equiv e_H _ (fun p ↦ rightTranslate (singlePlaceGL 𝔭 (p.1.out.1 * d)) v) (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard_H]
    rw [← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, card_localB1_quot_succ 𝔭 hm]; congr 1
    have hq0 : (Ideal.absNorm 𝔭.asIdeal : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (New.FinPlace.q_ne_zero 𝔭)
    have hN0 : (Nat.card (localB1 𝔭 ⧸ localB1Cong 𝔭 m) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    push_cast; field_simp [hq0, hN0]
  have hw_inv : localBorelAvg 𝔭 m v ∈ invariantSubmodule (K1 (𝔫 * 𝔮 ^ (m + 1))) := by
    have hK1_le : K1 (F := F) (𝔫 * 𝔮 ^ (m + 1)) ≤ K1 (𝔫 * 𝔮 ^ m) := fun u hu ↦ by
      rw [K1, mem_level1_iff] at hu ⊢
      have hle : completedIdeal F (𝔫 * 𝔮 ^ (m + 1)).1 ≤ completedIdeal F (𝔫 * 𝔮 ^ m).1 := by
        rw [completedIdeal_def, completedIdeal_def]; exact Ideal.map_mono (Ideal.le_of_dvd (mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.le_succ m))))
      exact ⟨hu.1, hu.2.1, hle hu.2.2.1, hle hu.2.2.2⟩
    exact (ModularForms_antitone k hK1_le (CuspFormsChar_le_CuspForms k (𝔫 * 𝔮 ^ m) _ (localBorelAvg_mem_cuspFormsChar h𝔭 hf hm hv hfix)).1).1.1.2
  have hdvd : 𝔮.1 ∣ (𝔫 * 𝔮 ^ (m + 1)).1 := dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero m)) _
  have _ : Finite (𝓞 F ⧸ 𝔮.1) := Ideal.finiteQuotientOfFreeOfNeBot _ 𝔭.ne_bot; let _ : Fintype (𝓞 F ⧸ 𝔮.1) := Fintype.ofFinite _
  have hRHS_expand : (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) •
      heckeU k (𝔫 * 𝔮 ^ (m + 1)) 𝔮 (localBorelAvg 𝔭 m v) =
      ((Ideal.absNorm 𝔭.asIdeal : ℂ)⁻¹ * (Nat.card (localB1 𝔭 ⧸ localB1Cong 𝔭 m) : ℂ)⁻¹) •
      ∑ p : (𝓞 F ⧸ 𝔮.1) × (localB1 𝔭 ⧸ localB1Cong 𝔭 m),
        rightTranslate (heckeCosetRep 𝔮 h𝔮_prime p.1 * singlePlaceGL 𝔭 p.2.out.1) v := by
    rw [heckeU, heckeT_eq_sum_of_dvd k h𝔮_prime hdvd hw_inv]
    have hscal : (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * heckeNormFactor k 𝔮 = (Ideal.absNorm 𝔭.asIdeal : ℂ)⁻¹ := by
      have hpos : (0 : ℝ) < Ideal.absNorm 𝔭.asIdeal := by exact_mod_cast New.FinPlace.q_pos 𝔭
      rw [heckeNormFactor, show 𝔮.1 = 𝔭.asIdeal from rfl, ← Complex.ofReal_mul, ← Real.rpow_add hpos,
        show -(k : ℝ) / 2 + ((k : ℝ) / 2 - 1) = -1 by ring, Real.rpow_neg_one, Complex.ofReal_inv, Complex.ofReal_natCast]
    simp_rw [localBorelAvg, LinearMap.smul_apply, finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_smul, map_sum, ← rightTranslate_mul]
    rw [← Finset.smul_sum, Fintype.sum_prod_type, smul_smul, smul_smul, hscal]
  let ϖ₀ := primeUniformizer 𝔮 h𝔮_prime; let ϖ_hec : (New.LocField 𝔭)ˣ := Units.map (New.evalAt 𝔭).toMonoidHom ϖ₀
  let u₀ : (New.LocField 𝔭)ˣ := ϖ⁻¹ * ϖ_hec
  have hv_hec : Valued.v (ϖ_hec : New.LocField 𝔭) = WithZero.exp (-1) := by
    have hord : adicOrd ϖ₀ 𝔭 = 1 := by
      rw [← count_coe_toFractionalIdeal, toFractionalIdeal_primeUniformizer, FractionalIdeal.coe_mk0]; exact FractionalIdeal.count_self F 𝔭
    change Valued.v ((ϖ₀ : 𝔸ᶠ[𝓞 F, F]) 𝔭) = _
    rw [← WithZero.exp_log (valued_coe_units_apply_ne_zero ϖ₀ 𝔭), ← neg_neg (WithZero.log _), ← adicOrd_def, hord]
  have hv_u0 : Valued.v (u₀ : New.LocField 𝔭) = 1 := by
    change Valued.v ((ϖ⁻¹ : (New.LocField 𝔭)ˣ).1 * (ϖ_hec : New.LocField 𝔭)) = 1
    rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀, New.v_uniformizer, hv_hec, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  let rep : 𝓞 F ⧸ 𝔮.1 → localB1 𝔭 → GL (Fin 2) (New.LocField 𝔭) := fun r b ↦
    Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) (New.LocField 𝔭) r.out) * TauCeti.diagGL ![u₀, 1] * (d * b.1 * d⁻¹)
  have hrep_ent : ∀ r b, (rep r b).1 0 0 = (u₀ : New.LocField 𝔭) * b.1.1 0 0 ∧
      (rep r b).1 0 1 = (u₀ : New.LocField 𝔭) * ((ϖ : New.LocField 𝔭) * b.1.1 0 1) + algebraMap (𝓞 F) (New.LocField 𝔭) r.out ∧
      (rep r b).1 1 0 = 0 ∧ (rep r b).1 1 1 = 1 := fun r b ↦ by
    have hd_inv : (TauCeti.diagGL ![ϖ⁻¹, 1])⁻¹ = d := inv_eq_of_mul_eq_one_left <| by ext s t; fin_cases s <;> fin_cases t <;> simp [d, Matrix.mul_apply, Fin.sum_univ_two]
    have hconj : (d * b.1 * d⁻¹).1 = !![b.1.1 0 0, (ϖ : New.LocField 𝔭) * b.1.1 0 1; 0, 1] := by ext s t; rw [← hd_inv, inv_inv, diag_conj_entries]; simp
    have hleft : (Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) (New.LocField 𝔭) r.out) * TauCeti.diagGL ![u₀, 1]).1 =
        !![(u₀ : New.LocField 𝔭), algebraMap (𝓞 F) (New.LocField 𝔭) r.out; 0, 1] := by ext s t; fin_cases s <;> fin_cases t <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hmul : (rep r b).1 = !![(u₀ : New.LocField 𝔭), algebraMap (𝓞 F) (New.LocField 𝔭) r.out; 0, 1] * !![b.1.1 0 0, (ϖ : New.LocField 𝔭) * b.1.1 0 1; 0, 1] := by
      change (Matrix.GeneralLinearGroup.upperRightHom _ * TauCeti.diagGL ![u₀, 1]).1 * (d * b.1 * d⁻¹).1 = _; rw [hleft, hconj]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> · rw [hmul]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hrep_mem : ∀ r b, rep r b ∈ localB1 𝔭 := fun r b ↦
    ⟨by rw [(hrep_ent r b).1, map_mul, hv_u0, b.2.1, mul_one],
     by rw [(hrep_ent r b).2.1]; refine (Valued.v.map_add _ _).trans (max_le ?_ (by
          rw [IsScalarTower.algebraMap_apply (𝓞 F) F (New.LocField 𝔭), New.v_algebraMap_eq_intValuation]; exact 𝔭.intValuation_le_one _))
        rw [map_mul, map_mul, hv_u0, one_mul, New.v_uniformizer]; exact (mul_le_mul' le_rfl b.2.2.1).trans (by simp),
     (hrep_ent r b).2.2.1, (hrep_ent r b).2.2.2⟩
  have hrep_eq : ∀ r b, heckeCosetRep 𝔮 h𝔮_prime r * singlePlaceGL 𝔭 b.1 = singlePlaceGL 𝔭 (rep r b * d) := fun r b ↦ by
    have hd_prod : TauCeti.diagGL ![u₀, 1] * d = TauCeti.diagGL ![ϖ_hec, 1] := by
      apply Units.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [d, Matrix.mul_apply, Fin.sum_univ_two, u₀]
      field_simp [ϖ.ne_zero]
    have h_localAdele : localAdele (primePlace 𝔮 h𝔮_prime) r.out 𝔭 = algebraMap (𝓞 F) (New.LocField 𝔭) r.out :=
      (show ∀ p₁ p₂ : HeightOneSpectrum (𝓞 F), p₁ = p₂ →
          localAdele p₁ r.out p₂ = algebraMap (𝓞 F) (p₂.adicCompletion F) r.out from by
        rintro p _ rfl; exact single_apply_self p _) _ _ hp_eq
    have hcoset : heckeCosetRep 𝔮 h𝔮_prime r = singlePlaceGL 𝔭
        (Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) (New.LocField 𝔭) r.out) * TauCeti.diagGL ![ϖ_hec, 1]) := by
      apply Units.ext; apply Matrix.ext; intro i j; apply FiniteAdeleRing.ext F; intro w
      by_cases hw : w = 𝔭
      · rw [hw, singlePlaceGL_apply_self]; fin_cases i <;> fin_cases j <;> simp [heckeCosetRep, diagGL, Matrix.mul_apply, Fin.sum_univ_two, h_localAdele, ϖ_hec, New.evalAt_apply, ϖ₀]
      · rw [heckeCosetRep_apply_ne 𝔮 h𝔮_prime r (fun h ↦ hw (h.trans hp_eq)) i j, singlePlaceGL_apply_ne 𝔭 _ i j hw]; fin_cases i <;> fin_cases j <;> rfl
    rw [hcoset, ← map_mul, show rep r b * d = Matrix.GeneralLinearGroup.upperRightHom
        (algebraMap (𝓞 F) (New.LocField 𝔭) r.out) * TauCeti.diagGL ![ϖ_hec, 1] * b.1 by dsimp only [rep]; rw [← hd_prod]; group]
  let Φ : (𝓞 F ⧸ 𝔮.1) × (localB1 𝔭 ⧸ localB1Cong 𝔭 m) → localB1 𝔭 ⧸ H := fun p ↦ QuotientGroup.mk ⟨rep p.1 p.2.out, hrep_mem p.1 p.2.out⟩
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨r₁, q₁⟩ ⟨r₂, q₂⟩ h; rw [QuotientGroup.eq] at h; let b₁ := q₁.out; let b₂ := q₂.out
    let k₁ : localB1 𝔭 := ⟨rep r₁ b₁, hrep_mem r₁ b₁⟩; let k₂ : localB1 𝔭 := ⟨rep r₂ b₂, hrep_mem r₂ b₂⟩
    obtain ⟨hk1_00, hk1_01⟩ := inv_localB1_entries k₁; obtain ⟨hb1_00, hb1_01⟩ := inv_localB1_entries b₁
    have hk_00 : (k₁⁻¹ * k₂).1.1 0 0 = (b₁⁻¹ * b₂).1.1 0 0 := by
      change (k₁⁻¹.1.1 * k₂.1.1) 0 0 = (b₁⁻¹.1.1 * b₂.1.1) 0 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two, hk1_00, hb1_00, k₂.2.2.2.1, b₂.2.2.2.1, mul_zero, add_zero, mul_zero, add_zero]
      change ((rep r₁ b₁).1 0 0)⁻¹ * (rep r₂ b₂).1 0 0 = _
      rw [(hrep_ent r₁ b₁).1, (hrep_ent r₂ b₂).1, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ u₀.ne_zero]
    have hdiff_01 : k₂.1.1 0 1 - k₁.1.1 0 1 = (u₀ : New.LocField 𝔭) * (ϖ : New.LocField 𝔭) * (b₂.1.1 0 1 - b₁.1.1 0 1) +
        algebraMap (𝓞 F) (New.LocField 𝔭) (r₂.out - r₁.out) := by
      change (rep r₂ b₂).1 0 1 - (rep r₁ b₁).1 0 1 = _; rw [(hrep_ent r₂ b₂).2.1, (hrep_ent r₁ b₁).2.1, map_sub]; ring
    have hk_val_01 : Valued.v (k₂.1.1 0 1 - k₁.1.1 0 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
      have h1 : Valued.v ((k₁⁻¹ * k₂).1.1 0 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) := h.2
      have hk_01 : (k₁⁻¹ * k₂).1.1 0 1 = (k₁.1.1 0 0)⁻¹ * (k₂.1.1 0 1 - k₁.1.1 0 1) := by
        change (k₁⁻¹.1.1 * k₂.1.1) 0 1 = _; rw [Matrix.mul_apply, Fin.sum_univ_two, hk1_00, hk1_01, k₂.2.2.2.2]; ring
      rwa [hk_01, map_mul, map_inv₀, k₁.2.1, inv_one, one_mul] at h1
    have hr_val : Valued.v (algebraMap (𝓞 F) (New.LocField 𝔭) (r₂.out - r₁.out)) ≤ WithZero.exp (-1) := by
      have hterm : Valued.v ((u₀ : New.LocField 𝔭) * (ϖ : New.LocField 𝔭) * (b₂.1.1 0 1 - b₁.1.1 0 1)) ≤ WithZero.exp (-1) := by
        rw [map_mul, map_mul, hv_u0, one_mul, New.v_uniformizer]; exact (mul_le_mul' le_rfl ((Valued.v.map_sub _ _).trans (max_le b₂.2.2.1 b₁.2.2.1))).trans (by simp)
      rw [show algebraMap (𝓞 F) (New.LocField 𝔭) (r₂.out - r₁.out) =
          (k₂.1.1 0 1 - k₁.1.1 0 1) - (u₀ : New.LocField 𝔭) * (ϖ : New.LocField 𝔭) * (b₂.1.1 0 1 - b₁.1.1 0 1) by linear_combination -hdiff_01]
      exact (Valued.v.map_sub _ _).trans (max_le (hk_val_01.trans (WithZero.exp_le_exp.mpr (by omega))) hterm)
    have hr_eq : r₁ = r₂ := by
      rw [IsScalarTower.algebraMap_apply (𝓞 F) F (New.LocField 𝔭), New.v_algebraMap_eq_intValuation] at hr_val
      rw [← Quotient.out_eq r₁, ← Quotient.out_eq r₂]
      exact (Ideal.Quotient.eq.mpr (show r₂.out - r₁.out ∈ 𝔭.asIdeal from by simpa [pow_one] using (𝔭.intValuation_le_pow_iff_mem _ 1).mp hr_val)).symm
    subst hr_eq
    have hb_01 : Valued.v (b₂.1.1 0 1 - b₁.1.1 0 1) ≤ WithZero.exp (-(m : ℤ)) := by
      rw [hdiff_01, sub_self, map_zero, add_zero, map_mul, map_mul, hv_u0, one_mul, New.v_uniformizer] at hk_val_01
      have hmul := mul_le_mul' (le_refl (WithZero.exp 1)) hk_val_01
      rwa [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul, ← WithZero.exp_add, show (1 : ℤ) + -((m + 1 : ℕ) : ℤ) = -(m : ℤ) by omega] at hmul
    refine Prod.ext rfl ?_
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq, mem_localB1Cong_iff]
    refine ⟨hk_00 ▸ h.1, ?_⟩
    have hb_diff : (b₁⁻¹ * b₂).1.1 0 1 = (b₁.1.1 0 0)⁻¹ * (b₂.1.1 0 1 - b₁.1.1 0 1) := by
      change (b₁⁻¹.1.1 * b₂.1.1) 0 1 = _; rw [Matrix.mul_apply, Fin.sum_univ_two, hb1_00, hb1_01, b₂.2.2.2.2]; ring
    rw [hb_diff, map_mul, map_inv₀, b₁.2.1, inv_one, one_mul]; exact hb_01
  have hΦ_bij : Function.Bijective Φ := (Fintype.bijective_iff_injective_and_card Φ).mpr
    ⟨hΦ_inj, by rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard, show 𝔮.1 = 𝔭.asIdeal from rfl, hcardH.1]⟩
  rw [hLHS, hRHS_expand]; congr 1; symm; refine Fintype.sum_bijective Φ hΦ_bij _ _ fun p ↦ ?_
  rw [hrep_eq, map_mul, rightTranslate_mul, hcoset_fix _ _ (QuotientGroup.eq.mp (QuotientGroup.out_eq' (Φ p)).symm), ← rightTranslate_mul, ← map_mul]

/-- Packaged `B₁(𝓞_𝔭)`-averaging family `A_m` on `localSubrep 𝔭 f`, including depth consistency
`A (m + 1) v = A m v` on `localPrincipalCong 𝔭 m`-fixed vectors. -/
theorem exists_localBorelAvg_heckeU_compat
    {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1)
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 ψ) :
    ∃ A : ℕ → AdelicFn F →ₗ[ℂ] AdelicFn F,
      (∀ m, 1 ≤ m → ∀ v ∈ localSubrep 𝔭 f,
        (∀ u ∈ localPrincipalCong 𝔭 m, rightTranslate (singlePlaceGL 𝔭 u) v = v) →
        A m v ∈ CuspFormsChar k (𝔫 * primeIdeal0 𝔭 ^ m)
          (ψ.comp (narrowClassMap (dvd_mul_right 𝔫.1 (primeIdeal0 𝔭 ^ m).1)))) ∧
      (∀ m, ∀ v ∈ CuspForms k (K1 (𝔫 * primeIdeal0 𝔭 ^ m)), A m v = v) ∧
      (∀ m, 1 ≤ m → ∀ v ∈ localSubrep 𝔭 f,
        (∀ u ∈ localPrincipalCong 𝔭 m, rightTranslate (singlePlaceGL 𝔭 u) v = v) →
        ∀ (a : (New.LocInt 𝔭)ˣ) (b : New.LocInt 𝔭),
          A m (rightTranslate (singlePlaceGL 𝔭
            (TauCeti.diagGL ![Units.map (New.LocInt 𝔭).subtype.toMonoidHom a, 1] *
              Matrix.GeneralLinearGroup.upperRightHom (b : New.LocField 𝔭))) v) = A m v) ∧
      (∀ m, 1 ≤ m → ∀ v ∈ localSubrep 𝔭 f,
        (∀ u ∈ localPrincipalCong 𝔭 m, rightTranslate (singlePlaceGL 𝔭 u) v = v) →
        A (m + 1) (rightTranslate (singlePlaceGL 𝔭 (TauCeti.diagGL ![New.uniformizer 𝔭, 1])) v) =
          (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) •
            heckeU k (𝔫 * primeIdeal0 𝔭 ^ (m + 1)) (primeIdeal0 𝔭) (A m v)) ∧
      (∀ m v, (∀ u ∈ localPrincipalCong 𝔭 m, rightTranslate (singlePlaceGL 𝔭 u) v = v) →
        A (m + 1) v = A m v) :=
  ⟨localBorelAvg 𝔭,
    fun _ hm _ hv hfix ↦ localBorelAvg_mem_cuspFormsChar h𝔭 hf hm hv hfix,
    fun m _ hv ↦ localBorelAvg_eq_self_of_mem_cuspForms m hv,
    fun _ hm _ _ hfix a b ↦ localBorelAvg_rightTranslate_localB1 hm hfix a b,
    fun _ hm _ hv hfix ↦ localBorelAvg_diag_uniformizer_eq_heckeU h𝔭 hf hm hv hfix,
    fun m _ hfix ↦ localBorelAvg_succ_eq m hfix⟩

end Lib.HilbertModularForms
