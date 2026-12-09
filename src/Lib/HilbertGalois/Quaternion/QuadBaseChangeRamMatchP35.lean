module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP32
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP09
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP34
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma maxCompactSubgroup_diag_eq {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) {δ : GL (Fin 2) (New.LocField u)} {lam₁ lam₂ : New.LocField u}
    (hne : lam₁ ≠ lam₂) (hδ : δ.1 = Matrix.diagonal ![lam₁, lam₂]) :
    maxCompactSubgroup (Subgroup.centralizer {δ}) =
      Subgroup.centralizer {δ} ⊓ New.localIntGL (Fin 2) u := by
  let Z := Subgroup.centralizer {δ}
  let K_u := New.localIntGL (Fin 2) u
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun U hUZ ↦ iSup_le fun hUc ↦ fun g hgU ↦ ⟨hUZ hgU, ?_⟩
    obtain ⟨N, hN⟩ := compact_entry_bound u hUc
    have hdiag_mem (a : GL (Fin 2) (New.LocField u)) (haU : a ∈ U) :
        a.1 0 1 = 0 ∧ a.1 1 0 = 0 :=
      (mem_centralizer_diag_iff hne hδ a).mp (hUZ haU)
    have hpow_diag (a : GL (Fin 2) (New.LocField u)) (haU : a ∈ U) (m : ℕ) :
        (a ^ m).1 0 0 = (a.1 0 0) ^ m ∧ (a ^ m).1 1 1 = (a.1 1 1) ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        obtain ⟨h01, h10⟩ := hdiag_mem a haU
        refine ⟨?_, ?_⟩
        · rw [pow_succ', Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h01, ih.1]
          ring
        · rw [pow_succ', Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h10, ih.2]
          ring
    have hv_le_one (f : GL (Fin 2) (New.LocField u) → New.LocField u)
        (hf : ∀ a ∈ U, ∀ m : ℕ, f (a ^ m) = (f a) ^ m)
        (hf_le : ∀ a ∈ U, Valued.v (f a) ≤ WithZero.exp (N : ℤ))
        (a : GL (Fin 2) (New.LocField u)) (haU : a ∈ U) :
        Valued.v (f a) ≤ 1 := by
      by_contra! hgt
      have hge1 : WithZero.exp (1 : ℤ) ≤ Valued.v (f a) := by
        have hfa0 : f a ≠ 0 := fun h0 ↦
          not_lt_of_ge zero_le (by rwa [h0, Valuation.map_zero] at hgt)
        obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hfa0)
        rw [← hk, WithZero.exp, WithZero.coe_le_coe]
        rw [← hk, ← WithZero.coe_one, WithZero.coe_lt_coe] at hgt
        have hlog := Multiplicative.toAdd_lt.mpr hgt
        change 0 < Multiplicative.toAdd k at hlog
        exact Multiplicative.toAdd_le.mp (by simp; omega)
      have hpow_ge : WithZero.exp ((N + 1 : ℕ) : ℤ) ≤ Valued.v (f (a ^ (N + 1))) := by
        rw [hf a haU (N + 1), map_pow]
        calc WithZero.exp ((N + 1 : ℕ) : ℤ) = WithZero.exp (1 : ℤ) ^ (N + 1) := by
              simp only [WithZero.exp]
              rw [← WithZero.coe_pow, WithZero.coe_inj]
              exact Multiplicative.toAdd.injective (by simp)
          _ ≤ Valued.v (f a) ^ (N + 1) := pow_le_pow_left' hge1 (N + 1)
      have hbad := hpow_ge.trans (hf_le (a ^ (N + 1)) (U.pow_mem haU (N + 1)))
      rw [WithZero.exp_le_exp] at hbad
      omega
    have h00_le : Valued.v (g.1 0 0) ≤ 1 :=
      hv_le_one (fun a ↦ a.1 0 0) (fun a ha m ↦ (hpow_diag a ha m).1)
        (fun a ha ↦ (hN a ha).1 0 0) g hgU
    have h11_le : Valued.v (g.1 1 1) ≤ 1 :=
      hv_le_one (fun a ↦ a.1 1 1) (fun a ha m ↦ (hpow_diag a ha m).2)
        (fun a ha ↦ (hN a ha).1 1 1) g hgU
    have h00_inv : Valued.v (g⁻¹.1 0 0) ≤ 1 :=
      hv_le_one (fun a ↦ a.1 0 0) (fun a ha m ↦ (hpow_diag a ha m).1)
        (fun a ha ↦ (hN a ha).1 0 0) g⁻¹ (U.inv_mem hgU)
    have h11_inv : Valued.v (g⁻¹.1 1 1) ≤ 1 :=
      hv_le_one (fun a ↦ a.1 1 1) (fun a ha m ↦ (hpow_diag a ha m).2)
        (fun a ha ↦ (hN a ha).1 1 1) g⁻¹ (U.inv_mem hgU)
    obtain ⟨hg01, hg10⟩ := hdiag_mem g hgU
    have hg_mul00 : g.1 0 0 * g⁻¹.1 0 0 = 1 := by
      have h1 : (g.1 * g⁻¹.1) 0 0 = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
      rw [Matrix.mul_apply, Fin.sum_univ_two, hg01, zero_mul, add_zero] at h1
      exact h1
    have hg_mul11 : g.1 1 1 * g⁻¹.1 1 1 = 1 := by
      have h1 : (g.1 * g⁻¹.1) 1 1 = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
      rw [Matrix.mul_apply, Fin.sum_univ_two, hg10, zero_mul, zero_add] at h1
      exact h1
    have h00_eq : Valued.v (g.1 0 0) = 1 := le_antisymm h00_le (by
      calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (g.1 0 0 * g⁻¹.1 0 0) := by
            rw [hg_mul00, Valuation.map_one]
        _ = Valued.v (g.1 0 0) * Valued.v (g⁻¹.1 0 0) := map_mul _ _ _
        _ ≤ Valued.v (g.1 0 0) * 1 := mul_le_mul_of_nonneg_left h00_inv zero_le
        _ = Valued.v (g.1 0 0) := mul_one _)
    have h11_eq : Valued.v (g.1 1 1) = 1 := le_antisymm h11_le (by
      calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (g.1 1 1 * g⁻¹.1 1 1) := by
            rw [hg_mul11, Valuation.map_one]
        _ = Valued.v (g.1 1 1) * Valued.v (g⁻¹.1 1 1) := map_mul _ _ _
        _ ≤ Valued.v (g.1 1 1) * 1 := mul_le_mul_of_nonneg_left h11_inv zero_le
        _ = Valued.v (g.1 1 1) := mul_one _)
    refine (mem_localIntGL_iff_det u g).mpr ⟨fun i j ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [hg01, hg10, h00_eq, h11_eq]
    · change Valued.v g.1.det = 1
      rw [Matrix.det_fin_two, hg01, hg10, mul_zero, sub_zero, map_mul, h00_eq, h11_eq, mul_one]
  · have hKc : IsCompact (Z ⊓ K_u : Set (GL (Fin 2) (New.LocField u))) := by
      have hset : (Z ⊓ K_u : Set (GL (Fin 2) (New.LocField u))) =
          (K_u : Set (GL (Fin 2) (New.LocField u))) ∩ (Z : Set (GL (Fin 2) (New.LocField u))) := by
        ext x; simp [and_comm]
      rw [hset]
      exact (New.isCompact_localIntGL u).inter_right (isClosed_centralizer_singleton δ)
    exact le_iSup_of_le (Z ⊓ K_u) (le_iSup_of_le inf_le_left (le_iSup_of_le hKc le_rfl))

lemma commensIndex_eq_natCard_of_le {G : Type*} [Group G] (A C : Subgroup G) (hCA : C ≤ A) :
    commensIndex A C = (Nat.card (A ⧸ C.subgroupOf A) : ℂ) := by
  have h1 : Nat.card (C ⧸ C.subgroupOf C) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨Quotient.ind₂ fun x y ↦ QuotientGroup.eq.mpr (C.mul_mem (C.inv_mem x.2) y.2)⟩,
      ⟨QuotientGroup.mk (1 : C)⟩⟩
  simp only [commensIndex, inf_of_le_right hCA, h1, Nat.cast_one, div_one]

lemma split_ball_count_V {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) {c_diff d₀ : ℕ} (hd₀ : d₀ ≤ c_diff) (val : ℂ) :
    let B_c := locIntBallSubgroup u (-(c_diff : ℤ))
    let B₀ := (locIntBallSubgroup u 0).addSubgroupOf B_c
    ∀ [Fintype (B_c ⧸ B₀)],
    (∑ x : B_c ⧸ B₀, if Valued.v x.out.1 ≤ WithZero.exp (d₀ : ℤ) then val else 0) =
      (u.q : ℂ) ^ d₀ * val := by
  intro B_c B₀ _
  let B_d := locIntBallSubgroup u (-(d₀ : ℤ))
  let S_d := B_d.addSubgroupOf B_c ⧸ B₀.addSubgroupOf (B_d.addSubgroupOf B_c)
  have hB_d_le : B_d ≤ B_c := fun y hy ↦ by
    rw [mem_locIntBallSubgroup] at hy ⊢
    exact hy.trans (WithZero.exp_le_exp.mpr (by omega))
  have hcard_Sd : Nat.card S_d = u.q ^ d₀ := by
    let f_d : B_d →+ B_d.addSubgroupOf B_c :=
      { toFun := fun y ↦ ⟨⟨y.1, hB_d_le y.2⟩, y.2⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    let e_d : B_d ≃+ B_d.addSubgroupOf B_c :=
      AddEquiv.ofBijective f_d ⟨fun a b h ↦ Subtype.ext (congrArg (fun u ↦ u.1.1) h),
        fun ⟨⟨y, _⟩, hy⟩ ↦ ⟨⟨y, hy⟩, rfl⟩⟩
    have hmap_d : ((locIntBallSubgroup u 0).addSubgroupOf B_d).map e_d.toAddMonoidHom =
        B₀.addSubgroupOf (B_d.addSubgroupOf B_c) := by
      ext ⟨⟨y, hyc⟩, hyd⟩
      simp only [AddSubgroup.mem_map, AddEquiv.toAddMonoidHom_eq_coe, AddSubgroup.mem_addSubgroupOf]
      constructor
      · rintro ⟨⟨a, ha⟩, ha0, h_eq⟩
        have hya : a = y := congrArg (fun t ↦ t.1.1) h_eq
        subst hya
        exact ha0
      · intro hy
        exact ⟨⟨y, hyd⟩, hy, rfl⟩
    have he_d : B_d ⧸ (locIntBallSubgroup u 0).addSubgroupOf B_d ≃ S_d :=
      (addQuotientEquivOfAddEquiv e_d _).toEquiv.trans
        (QuotientAddGroup.quotientAddEquivOfEq hmap_d).toEquiv
    rw [← Nat.card_congr he_d]
    simpa [B_d] using card_locIntBall_interval u (a := -(d₀ : ℤ)) (b := 0) (by omega)
  have hfin_Sd : Finite S_d := Nat.finite_of_card_ne_zero (by
    rw [hcard_Sd]; exact pow_ne_zero d₀ (finPlace_q_pos u).ne')
  let _ : Fintype S_d := Fintype.ofFinite S_d
  let ι_Sd : S_d → (B_c ⧸ B₀) := Quotient.lift (fun y : B_d.addSubgroupOf B_c ↦
      QuotientAddGroup.mk y.1) fun a b h ↦ QuotientAddGroup.eq.mpr
        (AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.leftRel_apply.mp h))
  have hι_inj : Function.Injective ι_Sd := Quotient.ind fun a ↦ Quotient.ind fun b h ↦
    QuotientAddGroup.eq.mpr (AddSubgroup.mem_addSubgroupOf.mpr (QuotientAddGroup.eq.mp h))
  have hι_img (x : B_c ⧸ B₀) : Valued.v x.out.1 ≤ WithZero.exp (d₀ : ℤ) ↔ x ∈ Set.range ι_Sd := by
    constructor
    · intro hx
      have hxBd : x.out ∈ B_d.addSubgroupOf B_c := by
        rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup]
        simpa using hx
      exact ⟨QuotientAddGroup.mk ⟨x.out, hxBd⟩, Quotient.out_eq' x⟩
    · rintro ⟨s, rfl⟩
      induction s using Quotient.ind with
      | _ y =>
        have hq : Valued.v (-(y.1.1) + (ι_Sd (QuotientAddGroup.mk y)).out.1) ≤ 1 := by
          have h1 := QuotientAddGroup.eq.mp (Quotient.out_eq' (ι_Sd (QuotientAddGroup.mk y)))
          rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup_zero] at h1
          rw [show -(y.1.1) + (ι_Sd (QuotientAddGroup.mk y)).out.1 =
              -(-(ι_Sd (QuotientAddGroup.mk y)).out.1 + y.1.1) by ring, Valuation.map_neg]
          exact h1
        have hy_le : Valued.v y.1.1 ≤ WithZero.exp (d₀ : ℤ) := by
          have hy' : y.1.1 ∈ B_d := y.2
          rw [mem_locIntBallSubgroup] at hy'
          simpa using hy'
        have h1_le : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (d₀ : ℤ) :=
          WithZero.one_le_exp_iff.mpr (by omega)
        rw [show (ι_Sd (QuotientAddGroup.mk y)).out.1 =
            y.1.1 + (-(y.1.1) + (ι_Sd (QuotientAddGroup.mk y)).out.1) by ring]
        exact (Valuation.map_add _ _ _).trans (max_le hy_le (hq.trans h1_le))
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι_Sd)) (fun x _ hx ↦ by
    rw [Finset.mem_image] at hx
    have hnot : ¬ Valued.v x.out.1 ≤ WithZero.exp (d₀ : ℤ) := fun h ↦ hx (by
      obtain ⟨s, hs⟩ := (hι_img x).mp h
      exact ⟨s, Finset.mem_univ s, hs⟩)
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot),
    Finset.sum_image (fun a _ b _ h ↦ hι_inj h)]
  have hsum_val : ∀ s : S_d,
      (if Valued.v (ι_Sd s).out.1 ≤ WithZero.exp (d₀ : ℤ) then val else 0) = val := fun s ↦
    ite_eq_left_iff.mpr fun h ↦ absurd ((hι_img (ι_Sd s)).mpr ⟨s, rfl⟩) h
  simp_rw [hsum_val]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, hcard_Sd,
    Nat.cast_pow]

lemma split_diag_M_properties {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) (δ : GL (Fin 2) (New.LocField u))
    {lam₁ lam₂ : New.LocField u} (hne : lam₁ ≠ lam₂)
    (hδ : δ.1 = Matrix.diagonal ![lam₁, lam₂])
    (m : ↥(Subgroup.centralizer {δ} ⊓ New.localIntGL (Fin 2) u)) :
    m.1.1 0 1 = 0 ∧ m.1.1 1 0 = 0 ∧
      Valued.v (m.1.1 0 0) = 1 ∧ Valued.v (m.1.1 1 1) = 1 := by
  obtain ⟨h01, h10⟩ := (mem_centralizer_diag_iff hne hδ m.1).mp m.2.1
  have hmk := (mem_localIntGL_iff_det u m.1).mp m.2.2
  have hdet1 : Valued.v (m.1.1 0 0) * Valued.v (m.1.1 1 1) = 1 := by
    have h1 : m.1.1 0 0 * m.1.1 1 1 = m.1.1.det := by
      rw [Matrix.det_fin_two, h10, mul_zero, sub_zero]
    rw [← map_mul, h1]
    exact hmk.2
  have h00_eq : Valued.v (m.1.1 0 0) = 1 := le_antisymm (hmk.1 0 0) (by
    by_contra! hlt
    exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt (hmk.1 1 1) zero_le zero_lt_one).ne hdet1)
  have h11_eq : Valued.v (m.1.1 1 1) = 1 := le_antisymm (hmk.1 1 1) (by
    by_contra! hlt
    have hbad : Valued.v (m.1.1 0 0) * Valued.v (m.1.1 1 1) < 1 := by
      calc Valued.v (m.1.1 0 0) * Valued.v (m.1.1 1 1) ≤ 1 * Valued.v (m.1.1 1 1) :=
            mul_le_mul_of_nonneg_right (hmk.1 0 0) zero_le
        _ < 1 * 1 := mul_lt_mul_of_pos_left hlt zero_lt_one
        _ = 1 := mul_one 1
    exact hbad.ne hdet1)
  exact ⟨h01, h10, h00_eq, h11_eq⟩

lemma split_same_dc_raw {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) (δ : GL (Fin 2) (New.LocField u))
    {lam₁ lam₂ : New.LocField u} (hne : lam₁ ≠ lam₂)
    (hδ : δ.1 = Matrix.diagonal ![lam₁, lam₂]) (x₁ x₂ : New.LocField u) :
    DoubleCoset.mk (Subgroup.centralizer {δ}) (New.localIntGL (Fin 2) u) (glUpperOne u x₁) =
      DoubleCoset.mk (Subgroup.centralizer {δ}) (New.localIntGL (Fin 2) u) (glUpperOne u x₂) ↔
      ∃ m : ↥(Subgroup.centralizer {δ} ⊓ New.localIntGL (Fin 2) u),
        Valued.v (-(m.1.1 0 0 * (m.1.1 1 1)⁻¹ * x₁) + x₂) ≤ 1 := by
  let K_u := New.localIntGL (Fin 2) u
  let Z_δ := Subgroup.centralizer {δ}
  change DoubleCoset.mk Z_δ K_u (glUpperOne u x₁) =
      DoubleCoset.mk Z_δ K_u (glUpperOne u x₂) ↔
      ∃ m : ↥(Z_δ ⊓ K_u),
        Valued.v (-(m.1.1 0 0 * (m.1.1 1 1)⁻¹ * x₁) + x₂) ≤ 1
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨z, hz, k, hk, heq⟩
    have hk_eq : k.1 = !![((z.1 0 0)⁻¹), (z.1 0 0)⁻¹ * x₂ - (z.1 1 1)⁻¹ * x₁;
        0, (z.1 1 1)⁻¹] := by
      have hk' : k = (glUpperOne u x₁)⁻¹ * z⁻¹ * glUpperOne u x₂ := by
        calc k = (glUpperOne u x₁)⁻¹ * z⁻¹ * (z * glUpperOne u x₁ * k) := by group
          _ = (glUpperOne u x₁)⁻¹ * z⁻¹ * glUpperOne u x₂ := by rw [heq]
      obtain ⟨hz01, hz10⟩ := (mem_centralizer_diag_iff hne hδ z).mp hz
      have hz_inv : z⁻¹.1 = !![(z.1 0 0)⁻¹, 0; 0, (z.1 1 1)⁻¹] := by
        have h00 : z.1 0 0 ≠ 0 := fun h0 ↦ z.det.ne_zero (by
          change z.1.det = 0; rw [Matrix.det_fin_two, h0, hz10]; ring)
        have h11 : z.1 1 1 ≠ 0 := fun h0 ↦ z.det.ne_zero (by
          change z.1.det = 0; rw [Matrix.det_fin_two, h0, hz01]; ring)
        have hmul : z.1 * !![(z.1 0 0)⁻¹, 0; 0, (z.1 1 1)⁻¹] = 1 := by
          rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
          exact ⟨⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, hz01, h00],
            by simp [Matrix.mul_apply, Fin.sum_univ_two, hz01]⟩,
            ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, hz10],
            by simp [Matrix.mul_apply, Fin.sum_univ_two, hz10, h11]⟩⟩
        calc (z⁻¹).1 = (z⁻¹).1 * 1 := (Matrix.mul_one _).symm
          _ = (z⁻¹).1 * (z.1 * !![(z.1 0 0)⁻¹, 0; 0, (z.1 1 1)⁻¹]) := by rw [hmul]
          _ = (z⁻¹ * z).1 * !![(z.1 0 0)⁻¹, 0; 0, (z.1 1 1)⁻¹] := by rw [← Matrix.mul_assoc, Units.val_mul]
          _ = !![(z.1 0 0)⁻¹, 0; 0, (z.1 1 1)⁻¹] := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
      have hx1_inv : (glUpperOne u x₁)⁻¹.1 = !![1, -x₁; 0, 1] := by
        have hmul : (glUpperOne u x₁).1 * !![1, -x₁; 0, 1] = 1 := by
          rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
          exact ⟨⟨by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two],
            by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two]⟩,
            ⟨by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two],
            by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two]⟩⟩
        calc ((glUpperOne u x₁)⁻¹).1 = ((glUpperOne u x₁)⁻¹).1 * 1 := (Matrix.mul_one _).symm
          _ = ((glUpperOne u x₁)⁻¹).1 * ((glUpperOne u x₁).1 * !![1, -x₁; 0, 1]) := by rw [hmul]
          _ = ((glUpperOne u x₁)⁻¹ * glUpperOne u x₁).1 * !![1, -x₁; 0, 1] := by
              rw [← Matrix.mul_assoc, Units.val_mul]
          _ = !![1, -x₁; 0, 1] := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
      rw [hk', Units.val_mul, Units.val_mul, hx1_inv, hz_inv]
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    have hk_int := (mem_localIntGL_iff_det u k).mp hk
    have h00_le := hk_int.1 0 0
    have h11_le := hk_int.1 1 1
    have h01_le := hk_int.1 0 1
    have hdet_eq : Valued.v k.1.det = 1 := hk_int.2
    rw [hk_eq] at h00_le h11_le h01_le hdet_eq
    change Valued.v (z.1 0 0)⁻¹ ≤ 1 at h00_le
    change Valued.v (z.1 1 1)⁻¹ ≤ 1 at h11_le
    change Valued.v ((z.1 0 0)⁻¹ * x₂ - (z.1 1 1)⁻¹ * x₁) ≤ 1 at h01_le
    change Valued.v (!![(z.1 0 0)⁻¹, (z.1 0 0)⁻¹ * x₂ - (z.1 1 1)⁻¹ * x₁; 0, (z.1 1 1)⁻¹]).det = 1 at hdet_eq
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, map_mul] at hdet_eq
    have h00_inv : (Valued.v (z.1 0 0))⁻¹ ≤ 1 := by rwa [← map_inv₀]
    have h11_inv : (Valued.v (z.1 1 1))⁻¹ ≤ 1 := by rwa [← map_inv₀]
    have h00_vne : Valued.v (z.1 0 0) ≠ 0 := by
      intro h0; rw [map_inv₀, h0, inv_zero, zero_mul] at hdet_eq; exact zero_ne_one hdet_eq
    have h11_vne : Valued.v (z.1 1 1) ≠ 0 := by
      intro h0; rw [show Valued.v (z.1 1 1)⁻¹ = (Valued.v (z.1 1 1))⁻¹ from map_inv₀ _ _,
        h0, inv_zero, mul_zero] at hdet_eq; exact zero_ne_one hdet_eq
    have hz00 : Valued.v (z.1 0 0) = 1 := le_antisymm (by
      by_contra! hgt
      have hlt : Valued.v (z.1 0 0)⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt h11_le zero_le zero_lt_one).ne hdet_eq)
      (by
        by_contra! hlt
        have hmul_lt := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt h00_inv zero_le zero_lt_one
        rw [mul_inv_cancel₀ h00_vne, mul_one] at hmul_lt
        exact hmul_lt.ne rfl)
    have hz11 : Valued.v (z.1 1 1) = 1 := le_antisymm (by
      by_contra! hgt
      have hlt : Valued.v (z.1 1 1)⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      exact (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h00_le hlt zero_le zero_lt_one).ne hdet_eq)
      (by
        by_contra! hlt
        have hmul_lt := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt h11_inv zero_le zero_lt_one
        rw [mul_inv_cancel₀ h11_vne, mul_one] at hmul_lt
        exact hmul_lt.ne rfl)
    have hzK : z ∈ K_u := (mem_localIntGL_iff_det u z).mpr ⟨fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [(mem_centralizer_diag_iff hne hδ z).mp hz |>.1,
          (mem_centralizer_diag_iff hne hδ z).mp hz |>.2, hz00, hz11],
      by change Valued.v z.1.det = 1
         rw [Matrix.det_fin_two, (mem_centralizer_diag_iff hne hδ z).mp hz |>.1, zero_mul, sub_zero,
           map_mul, hz00, hz11, mul_one]⟩
    refine ⟨⟨z, hz, hzK⟩, ?_⟩
    have h00ne : z.1 0 0 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [hz00]; exact one_ne_zero)
    have h11ne : z.1 1 1 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [hz11]; exact one_ne_zero)
    have heq_mul : -(z.1 0 0 * (z.1 1 1)⁻¹ * x₁) + x₂ =
        z.1 0 0 * ((z.1 0 0)⁻¹ * x₂ - (z.1 1 1)⁻¹ * x₁) := by
      field_simp [h00ne, h11ne]; ring
    rw [heq_mul, map_mul, hz00, one_mul]
    exact h01_le
  · rintro ⟨m, hdiff_le⟩
    obtain ⟨hm01, hm10, hm00, hm11⟩ := split_diag_M_properties u δ hne hδ m
    have hm11_ne : m.1.1 1 1 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [hm11]; exact one_ne_zero)
    have hm00_ne : m.1.1 0 0 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [hm00]; exact one_ne_zero)
    let k₀m : Matrix (Fin 2) (Fin 2) (New.LocField u) :=
      !![(m.1.1 0 0)⁻¹, (m.1.1 0 0)⁻¹ * x₂ - (m.1.1 1 1)⁻¹ * x₁; 0, (m.1.1 1 1)⁻¹]
    have hk0_det : k₀m.det = (m.1.1 0 0)⁻¹ * (m.1.1 1 1)⁻¹ := by
      dsimp only [k₀m]; rw [Matrix.det_fin_two_of]; ring
    let k₀ : GL (Fin 2) (New.LocField u) := Matrix.GeneralLinearGroup.mk'' k₀m
      (by rw [hk0_det]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero (inv_ne_zero hm00_ne) (inv_ne_zero hm11_ne)))
    have hk0_mem : k₀ ∈ K_u := (mem_localIntGL_iff_det u k₀).mpr ⟨fun i j ↦ by
      change Valued.v (k₀m i j) ≤ 1
      fin_cases i <;> fin_cases j <;> simp [k₀m, hm00, hm11]
      have heq_mul : (m.1.1 0 0)⁻¹ * x₂ - (m.1.1 1 1)⁻¹ * x₁ =
          (m.1.1 0 0)⁻¹ * (-(m.1.1 0 0 * (m.1.1 1 1)⁻¹ * x₁) + x₂) := by
        field_simp [hm00_ne, hm11_ne]; ring
      rw [heq_mul, map_mul, map_inv₀, hm00, inv_one, one_mul]
      exact hdiff_le,
      by change Valued.v k₀m.det = 1; rw [hk0_det, map_mul, map_inv₀, map_inv₀, hm00, hm11]; simp⟩
    refine ⟨m.1, m.2.1, k₀, hk0_mem, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
    rw [Units.val_mul, Units.val_mul]
    symm
    change (m.1.1 * (glUpperOne u x₁).1 * k₀m) i j = (glUpperOne u x₂).1 i j
    fin_cases i <;> fin_cases j <;>
      simp [glUpperOne, k₀m, Matrix.mul_apply, Fin.sum_univ_two, hm01, hm10]
    · exact mul_inv_cancel₀ hm00_ne
    · field_simp [hm00_ne, hm11_ne]; ring
    · exact mul_inv_cancel₀ hm11_ne

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
