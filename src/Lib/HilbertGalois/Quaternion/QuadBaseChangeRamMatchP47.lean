module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP32
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP34
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP35
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP45
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma elliptic_doubleCoset_sum_eq {G α : Type*} [Group G] [Fintype α]
    (Z K_u M_Z : Subgroup G) (c_Δ : ℕ) (hc : c_Δ = 1 ∨ c_Δ = 2)
    [MulAction M_Z α] (rep : α → G)
    (τ : α ≃ α)
    (_hτ_inv : ∀ a : α, τ (τ a) = a)
    (_hτ_comm : ∀ (m : M_Z) (a : α), τ (m • a) = m • τ a)
    (hτ_free : c_Δ = 2 → ∀ (m : M_Z) (a : α), m • τ a ≠ a)
    (hStab : ∀ a : α, (Z ⊓ K_u.map (MulAut.conj (rep a)).toMonoidHom) ≤ M_Z ∧
      MulAction.stabilizer M_Z a =
        (Z ⊓ K_u.map (MulAut.conj (rep a)).toMonoidHom).subgroupOf M_Z)
    (hrel : ∀ a b : α,
      DoubleCoset.mk Z K_u (rep a) = DoubleCoset.mk Z K_u (rep b) ↔
        if c_Δ = 1 then ∃ m : M_Z, m • a = b
        else (∃ m : M_Z, m • a = b) ∨ (∃ m : M_Z, m • τ a = b))
    (W : DoubleCoset.Quotient (Z : Set G) (K_u : Set G) → ℂ)
    (f : α → ℂ)
    (hf_M : ∀ (m : M_Z) (a : α), f (m • a) = f a)
    (hW_zero : ∀ q : DoubleCoset.Quotient (Z : Set G) (K_u : Set G),
      (∀ a : α, DoubleCoset.mk Z K_u (rep a) ≠ q) → W q = 0)
    (hW_val : ∀ a : α,
      W (DoubleCoset.mk Z K_u (rep a)) =
        commensIndex M_Z (Z ⊓ K_u.map (MulAut.conj (rep a)).toMonoidHom) * f a) :
    (c_Δ : ℂ) * (∑' q : DoubleCoset.Quotient (Z : Set G) (K_u : Set G), W q) = ∑ a : α, f a := by
  let Orb := Quotient (MulAction.orbitRel M_Z α)
  let _ : Fintype Orb := Fintype.ofFinite Orb
  let toDC : Orb → DoubleCoset.Quotient (Z : Set G) (K_u : Set G) :=
    Quotient.lift (fun a ↦ DoubleCoset.mk Z K_u (rep a)) fun a b hab ↦
      (hrel a b).mpr (by
        obtain ⟨m, hm⟩ := MulAction.mem_orbit_iff.mp hab
        have ho : ∃ m' : M_Z, m' • a = b := ⟨m⁻¹, by rw [← hm, inv_smul_smul]⟩
        rcases hc with rfl | rfl
        · exact ho
        · simp only [OfNat.ofNat_ne_one, ↓reduceIte]; exact Or.inl ho)
  have hsum_orb : (∑' orb : Orb, W (toDC orb)) = ∑ a : α, f a := by
    refine tsum_orbit_card_eq_card f hf_M (fun orb ↦ W (toDC orb)) fun orb ↦ ?_
    have hto : toDC orb = DoubleCoset.mk Z K_u (rep orb.out) := by
      conv_lhs => rw [← Quotient.out_eq' orb]
      rfl
    rw [hto, hW_val orb.out, commensIndex_eq_natCard_of_le _ _ (hStab orb.out).1, (hStab orb.out).2]
  rw [tsum_fintype] at hsum_orb
  let S_dc : Finset (DoubleCoset.Quotient (Z : Set G) (K_u : Set G)) := Finset.univ.image toDC
  have htsum_dc : (∑' q : DoubleCoset.Quotient (Z : Set G) (K_u : Set G), W q) = ∑ q ∈ S_dc, W q :=
    tsum_eq_sum fun q hq ↦ hW_zero q fun a ha ↦ hq (Finset.mem_image.mpr
      ⟨Quotient.mk'' a, Finset.mem_univ _, ha⟩)
  rw [htsum_dc]
  rcases hc with rfl | rfl
  · have hinj : Function.Injective toDC := by
      refine Quotient.ind₂ fun a b h ↦ Quotient.sound (MulAction.mem_orbit_iff.mpr ?_)
      obtain ⟨m, hm⟩ : ∃ m : M_Z, m • a = b := by simpa using (hrel a b).mp h
      exact ⟨m⁻¹, by rw [← hm, inv_smul_smul]⟩
    rw [Finset.sum_image (fun a _ b _ h ↦ hinj h), hsum_orb, Nat.cast_one, one_mul]
  · rw [← Finset.sum_fiberwise_of_maps_to (t := S_dc)
      (fun orb _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ orb)) (fun orb ↦ W (toDC orb))] at hsum_orb
    have hfib : ∀ q ∈ S_dc,
        (∑ orb ∈ Finset.univ.filter (fun orb ↦ toDC orb = q), W (toDC orb)) = 2 * W q := by
      intro q hq
      obtain ⟨orb₀, _, rfl⟩ := Finset.mem_image.mp hq
      let a₀ : α := orb₀.out
      let orb₁ : Orb := Quotient.mk (MulAction.orbitRel M_Z α) (τ a₀)
      have h0_eq : toDC orb₀ = DoubleCoset.mk Z K_u (rep a₀) := by
        conv_lhs => rw [← Quotient.out_eq' orb₀]
        rfl
      have h1_eq : toDC orb₁ = toDC orb₀ := by
        rw [h0_eq]
        change DoubleCoset.mk Z K_u (rep (τ a₀)) = DoubleCoset.mk Z K_u (rep a₀)
        exact ((hrel a₀ (τ a₀)).mpr (by
          simp only [OfNat.ofNat_ne_one, ↓reduceIte]; exact Or.inr ⟨1, one_smul _ _⟩)).symm
      have h01_ne : orb₁ ≠ orb₀ := by
        intro heq
        have hrel' : Quotient.mk (MulAction.orbitRel M_Z α) (τ a₀) =
            Quotient.mk (MulAction.orbitRel M_Z α) a₀ :=
          heq.trans (Quotient.out_eq' orb₀).symm
        obtain ⟨m, hm⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact hrel')
        exact hτ_free rfl m⁻¹ a₀ (by rw [← hm, inv_smul_smul])
      have hset : Finset.univ.filter (fun orb : Orb ↦ toDC orb = toDC orb₀) = {orb₀, orb₁} := by
        ext orb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro heq
          have heq' : DoubleCoset.mk Z K_u (rep a₀) = DoubleCoset.mk Z K_u (rep orb.out) := by
            rw [← h0_eq, ← heq]
            exact (congrArg toDC (Quotient.out_eq' orb)).symm
          have hmem := (hrel a₀ orb.out).mp heq'
          simp only [OfNat.ofNat_ne_one, ↓reduceIte] at hmem
          rcases hmem with ⟨m, hm⟩ | ⟨m, hm⟩
          · left
            rw [← Quotient.out_eq' orb, ← Quotient.out_eq' orb₀]
            exact Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨m, hm⟩)
          · right
            rw [← Quotient.out_eq' orb]
            exact Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨m, hm⟩)
        · rintro (rfl | rfl); exact rfl; exact h1_eq
      rw [hset, Finset.sum_pair h01_ne.symm, h1_eq, two_mul]
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum] at hsum_orb
    simpa [Nat.cast_ofNat] using hsum_orb

lemma card_ball_quot_filter {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) {m₀ m : ℕ} (hle : m₀ ≤ m) :
    let B₀ := locIntBallSubgroup u 0
    let Bm := (locIntBallSubgroup u (m : ℤ)).addSubgroupOf B₀
    Nat.card {x : B₀ ⧸ Bm // Valued.v x.out.1 ≤ WithZero.exp (-(m₀ : ℤ))} = u.q ^ (m - m₀) := by
  intro B₀ Bm
  let Bd := locIntBallSubgroup u (m₀ : ℤ)
  have hBd_le : Bd ≤ B₀ := fun x hx ↦ by
    rw [mem_locIntBallSubgroup] at hx; rw [mem_locIntBallSubgroup_zero]
    exact hx.trans (WithZero.exp_le_one_iff.mpr (by omega))
  have hBm_le : locIntBallSubgroup u (m : ℤ) ≤ Bd := fun x hx ↦ by
    rw [mem_locIntBallSubgroup] at hx ⊢
    exact hx.trans (WithZero.exp_le_exp.mpr (by omega))
  let Bm' := (locIntBallSubgroup u (m : ℤ)).addSubgroupOf Bd
  have hcard : Nat.card (Bd ⧸ Bm') = u.q ^ (m - m₀) := by
    have h := card_locIntBall_interval u (show (m₀ : ℤ) ≤ (m : ℤ) by omega)
    rw [show ((m : ℤ) - (m₀ : ℤ)).toNat = m - m₀ by omega] at h
    exact h
  have hBm_sub : (locIntBallSubgroup u (m : ℤ)) ≤ locIntBallSubgroup u (m₀ : ℤ) := hBm_le
  let f : Bd →+ B₀ :=
    { toFun := fun x ↦ ⟨x.1, hBd_le x.2⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let toQ : (Bd ⧸ Bm') → {x : B₀ ⧸ Bm // Valued.v x.out.1 ≤ WithZero.exp (-(m₀ : ℤ))} :=
    Quotient.lift (fun x : Bd ↦ ⟨QuotientAddGroup.mk (f x), by
      have hq : Valued.v (-(f x).1 + (QuotientAddGroup.mk (f x) : B₀ ⧸ Bm).out.1) ≤
          WithZero.exp (-(m : ℤ)) := by
        have h1 := QuotientAddGroup.eq.mp (Quotient.out_eq' (QuotientAddGroup.mk (f x) : B₀ ⧸ Bm))
        rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup] at h1
        rw [show -(f x).1 + (QuotientAddGroup.mk (f x) : B₀ ⧸ Bm).out.1 =
            -(-(QuotientAddGroup.mk (f x) : B₀ ⧸ Bm).out.1 + (f x).1) by ring, Valuation.map_neg]
        exact h1
      rw [show (QuotientAddGroup.mk (f x) : B₀ ⧸ Bm).out.1 =
          (f x).1 + (-(f x).1 + (QuotientAddGroup.mk (f x) : B₀ ⧸ Bm).out.1) by ring]
      exact (Valuation.map_add _ _ _).trans (max_le ((mem_locIntBallSubgroup u _).mp x.2)
        (hq.trans (WithZero.exp_le_exp.mpr (by omega))))⟩) fun a b hab ↦ Subtype.ext (QuotientAddGroup.eq.mpr (by
      have h1 := QuotientAddGroup.leftRel_apply.mp hab
      rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup] at h1 ⊢
      exact h1))
  have hbij : Function.Bijective toQ := by
    constructor
    · intro x y h
      induction x using Quotient.inductionOn' with | h a =>
      induction y using Quotient.inductionOn' with | h b =>
      refine QuotientAddGroup.eq.mpr ?_
      have h1 := QuotientAddGroup.eq.mp (congrArg Subtype.val h)
      rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup] at h1 ⊢
      exact h1
    · rintro ⟨x, hx⟩
      exact ⟨QuotientAddGroup.mk ⟨x.out.1, (mem_locIntBallSubgroup u _).mpr hx⟩,
        Subtype.ext (Quotient.out_eq' x)⟩
  rw [← Nat.card_congr (Equiv.ofBijective toQ hbij), hcard]

noncomputable def ballQuotSuccEquiv {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) (m : ℕ) :
    ((locIntBallSubgroup u 0 ⧸ (locIntBallSubgroup u (m : ℤ)).addSubgroupOf (locIntBallSubgroup u 0)) ×
      New.ResField u) ≃
    (locIntBallSubgroup u 0 ⧸
      (locIntBallSubgroup u ((m + 1 : ℕ) : ℤ)).addSubgroupOf (locIntBallSubgroup u 0)) :=
  let ϖ : (New.LocField u)ˣ := New.uniformizer u
  let B₀ := locIntBallSubgroup u 0
  let Bm := (locIntBallSubgroup u (m : ℤ)).addSubgroupOf B₀
  let Bm1 := (locIntBallSubgroup u ((m + 1 : ℕ) : ℤ)).addSubgroupOf B₀
  let shift (x : B₀ ⧸ Bm) (c : New.ResField u) : B₀ :=
    ⟨x.out.1 + (ϖ : New.LocField u) ^ (m : ℤ) * (repRes u c : New.LocInt u),
      (mem_locIntBallSubgroup_zero u).mpr ((Valuation.map_add _ _ _).trans (max_le
        ((mem_locIntBallSubgroup_zero u).mp x.out.2) (by
          rw [map_mul, map_zpow₀, New.v_uniformizer u, ← WithZero.exp_zsmul]
          calc WithZero.exp ((m : ℤ) • (-1 : ℤ)) * Valued.v ((repRes u c : New.LocInt u) : New.LocField u)
              ≤ 1 * 1 := mul_le_mul' (WithZero.exp_le_one_iff.mpr (by simp)) (repRes u c).2
            _ = 1 := one_mul 1)))⟩
  { toFun := fun p ↦ QuotientAddGroup.mk (shift p.1 p.2)
    invFun := fun y ↦
      let q_y : B₀ ⧸ Bm := QuotientAddGroup.mk ⟨y.out.1, y.out.2⟩
      have hdiff_le : Valued.v ((ϖ : New.LocField u) ^ (-(m : ℤ)) * (y.out.1 - q_y.out.1)) ≤ 1 := by
        have h1 := QuotientAddGroup.eq.mp (Quotient.out_eq' q_y)
        rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup] at h1
        rw [show y.out.1 - q_y.out.1 = -(q_y.out.1) + y.out.1 by ring, map_mul, map_zpow₀,
          New.v_uniformizer u, ← WithZero.exp_zsmul]
        calc WithZero.exp ((-(m : ℤ)) • (-1 : ℤ)) * Valued.v (-q_y.out.1 + y.out.1)
            ≤ WithZero.exp (m : ℤ) * WithZero.exp (-(m : ℤ)) := by
              rw [show (-(m : ℤ)) • (-1 : ℤ) = (m : ℤ) by simp]
              exact mul_le_mul_of_nonneg_left h1 zero_le
          _ = 1 := by rw [← WithZero.exp_add]; simp
      (q_y, IsLocalRing.residue (New.LocInt u) ⟨_, hdiff_le⟩)
    left_inv := fun ⟨x, c⟩ ↦ by
      dsimp only
      let y : B₀ ⧸ Bm1 := QuotientAddGroup.mk (shift x c)
      have hdiff_mem : Valued.v (-(shift x c).1 + y.out.1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
        have h1 := QuotientAddGroup.eq.mp (Quotient.out_eq' y)
        rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup] at h1
        rw [show -(shift x c).1 + y.out.1 = -(-(y.out.1) + (shift x c).1) by ring, Valuation.map_neg]
        simpa [AddSubgroup.coe_add, AddSubgroup.coe_neg] using h1
      have hq : QuotientAddGroup.mk ⟨y.out.1, y.out.2⟩ = x := by
        rw [← Quotient.out_eq' x]
        refine QuotientAddGroup.eq.mpr ?_
        rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup]
        have hsub : ((⟨y.out.1, y.out.2⟩ : B₀) : New.LocField u) + (-(x.out) : B₀).1 =
            (-(shift x c).1 + y.out.1) + (ϖ : New.LocField u) ^ (m : ℤ) * (repRes u c : New.LocInt u) := by
          simp only [AddSubgroup.coe_neg, shift]; ring
        change Valued.v (((-(⟨y.out.1, y.out.2⟩ : B₀) + x.out) : B₀).1) ≤ WithZero.exp (-(m : ℤ))
        rw [show ((-(⟨y.out.1, y.out.2⟩ : B₀) + x.out) : B₀).1 =
            -(((-(shift x c).1 + y.out.1) + (ϖ : New.LocField u) ^ (m : ℤ) *
              (repRes u c : New.LocInt u))) by simp [AddSubgroup.coe_add, shift]; ring,
          Valuation.map_neg]
        refine (Valuation.map_add _ _ _).trans (max_le
          (hdiff_mem.trans (WithZero.exp_le_exp.mpr (by omega))) ?_)
        rw [map_mul, map_zpow₀, New.v_uniformizer u, ← WithZero.exp_zsmul]
        calc WithZero.exp ((m : ℤ) • (-1 : ℤ)) * Valued.v ((repRes u c : New.LocInt u) : New.LocField u)
            ≤ WithZero.exp (-(m : ℤ)) * 1 := by
              rw [show (m : ℤ) • (-1 : ℤ) = -(m : ℤ) by simp]
              exact mul_le_mul_of_nonneg_left (repRes u c).2 zero_le
          _ = WithZero.exp (-(m : ℤ)) := mul_one _
      refine Prod.ext hq ?_
      change IsLocalRing.residue (New.LocInt u) _ = c
      conv_rhs => rw [← residue_repRes u c]
      rw [← v_sub_lt_one_iff_residue_eq u]
      have hq_out : (QuotientAddGroup.mk ⟨y.out.1, y.out.2⟩ : B₀ ⧸ Bm).out.1 = x.out.1 := by
        rw [hq]
      have hsub : (ϖ : New.LocField u) ^ (-(m : ℤ)) *
            (y.out.1 - (QuotientAddGroup.mk ⟨y.out.1, y.out.2⟩ : B₀ ⧸ Bm).out.1) -
            ((repRes u c : New.LocInt u) : New.LocField u) =
          (ϖ : New.LocField u) ^ (-(m : ℤ)) * (-(shift x c).1 + y.out.1) := by
        rw [hq_out]
        dsimp only [shift]
        rw [show y.out.1 - x.out.1 = (-(x.out.1 + (ϖ : New.LocField u) ^ (m : ℤ) *
            (repRes u c : New.LocInt u)) + y.out.1) +
            (ϖ : New.LocField u) ^ (m : ℤ) * (repRes u c : New.LocInt u) by ring,
          mul_add, ← mul_assoc ((ϖ : New.LocField u) ^ (-(m : ℤ))), ← zpow_add₀ ϖ.ne_zero]
        simp
      change Valued.v _ < 1
      rw [hsub, map_mul, map_zpow₀, New.v_uniformizer u, ← WithZero.exp_zsmul]
      calc WithZero.exp ((-(m : ℤ)) • (-1 : ℤ)) * Valued.v (-(shift x c).1 + y.out.1)
          ≤ WithZero.exp (m : ℤ) * WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
            rw [show (-(m : ℤ)) • (-1 : ℤ) = (m : ℤ) by simp]
            exact mul_le_mul_of_nonneg_left hdiff_mem zero_le
        _ = WithZero.exp (-1) := by rw [← WithZero.exp_add]; congr 1; omega
        _ < 1 := WithZero.exp_lt_one_iff.mpr (by omega)
    right_inv := fun y ↦ by
      dsimp only
      set q_y : B₀ ⧸ Bm := QuotientAddGroup.mk ⟨y.out.1, y.out.2⟩
      have hdiff_le : Valued.v ((ϖ : New.LocField u) ^ (-(m : ℤ)) * (y.out.1 - q_y.out.1)) ≤ 1 := by
        have h1 := QuotientAddGroup.eq.mp (Quotient.out_eq' q_y)
        rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup] at h1
        rw [show y.out.1 - q_y.out.1 = -(q_y.out.1) + y.out.1 by ring, map_mul, map_zpow₀,
          New.v_uniformizer u, ← WithZero.exp_zsmul]
        calc WithZero.exp ((-(m : ℤ)) • (-1 : ℤ)) * Valued.v (-q_y.out.1 + y.out.1)
            ≤ WithZero.exp (m : ℤ) * WithZero.exp (-(m : ℤ)) := by
              rw [show (-(m : ℤ)) • (-1 : ℤ) = (m : ℤ) by simp]
              exact mul_le_mul_of_nonneg_left h1 zero_le
          _ = 1 := by rw [← WithZero.exp_add]; simp
      set c := IsLocalRing.residue (New.LocInt u) ⟨_, hdiff_le⟩
      conv_rhs => rw [← Quotient.out_eq' y]
      refine QuotientAddGroup.eq.mpr ?_
      rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup]
      have hres_lt : Valued.v ((ϖ : New.LocField u) ^ (-(m : ℤ)) * (y.out.1 - q_y.out.1) -
          (repRes u c : New.LocInt u)) < 1 := by
        change Valued.v (((⟨_, hdiff_le⟩ : New.LocInt u) : New.LocField u) - (repRes u c : New.LocInt u)) < 1
        rw [v_sub_lt_one_iff_residue_eq u, residue_repRes u c]
      have hres_le : Valued.v ((ϖ : New.LocField u) ^ (-(m : ℤ)) * (y.out.1 - q_y.out.1) -
          (repRes u c : New.LocInt u)) ≤ WithZero.exp (-1) :=
        val_le_exp_neg_one_of_lt_one u hres_lt
      have hsub_eq : -(shift q_y c).1 + y.out.1 = (ϖ : New.LocField u) ^ (m : ℤ) *
          ((ϖ : New.LocField u) ^ (-(m : ℤ)) * (y.out.1 - q_y.out.1) -
            (repRes u c : New.LocInt u)) := by
        dsimp only [shift]
        rw [mul_sub, ← mul_assoc ((ϖ : New.LocField u) ^ (m : ℤ)), ← zpow_add₀ ϖ.ne_zero]
        simp; ring
      have hval_goal : Valued.v (-(shift q_y c).1 + y.out.1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
        rw [hsub_eq, map_mul, map_zpow₀, New.v_uniformizer u, ← WithZero.exp_zsmul]
        calc WithZero.exp ((m : ℤ) • (-1 : ℤ)) * Valued.v _
            ≤ WithZero.exp (-(m : ℤ)) * WithZero.exp (-1) := by
              rw [show (m : ℤ) • (-1 : ℤ) = -(m : ℤ) by simp]
              exact mul_le_mul_of_nonneg_left hres_le zero_le
          _ = WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
      exact hval_goal }

omit [Algebra F New.Ω] in
lemma elliptic_F_vertex_decomp (v : New.FinPlace F)
    (g : GL (Fin 2) (New.LocField v)) :
    ∃ (m : ℤ) (x : New.LocField v) (c : (New.LocField v)ˣ) (k : New.localIntGL (Fin 2) v),
      g = Matrix.GeneralLinearGroup.scalar (Fin 2) c *
        glUpperBot v ((New.uniformizer v) ^ m) 1 x * k.1 := by
  let ϖ : (New.LocField v)ˣ := New.uniformizer v
  let K_v := New.localIntGL (Fin 2) v
  obtain ⟨b, k_r, hb10, hk_r, rfl⟩ := exists_upperTri_mul_K v g
  have hb00_ne : b.1 0 0 ≠ 0 := fun h0 ↦ b.det.ne_zero (by
    change b.1.det = 0; rw [Matrix.det_fin_two, h0, hb10]; ring)
  have hb11_ne : b.1 1 1 ≠ 0 := fun h0 ↦ b.det.ne_zero (by
    change b.1.det = 0; rw [Matrix.det_fin_two, h0, hb10]; ring)
  obtain ⟨n₀, u₀, hu₀, hy₀⟩ := val_unit_decomp v (Units.mk0 (b.1 0 0) hb00_ne)
  obtain ⟨n₁, u₁, hu₁, hy₁⟩ := val_unit_decomp v (Units.mk0 (b.1 1 1) hb11_ne)
  let m : ℤ := n₀ - n₁
  let c : (New.LocField v)ˣ := ϖ ^ n₁
  let k_u : GL (Fin 2) (New.LocField v) := glDiagUnit v u₀ u₁
  have hk_u : k_u ∈ K_v := glDiagUnit_mem v hu₀ hu₁
  let x : New.LocField v := (ϖ ^ (-n₁) : (New.LocField v)ˣ).1 * b.1 0 1 * u₁.1⁻¹
  have hb_eq : b = Matrix.GeneralLinearGroup.scalar (Fin 2) c *
      glUpperBot v (ϖ ^ m) 1 x * k_u := by
    have h00_val : b.1 0 0 = (ϖ : New.LocField v) ^ n₀ * u₀.1 := by
      simpa [Units.val_zpow_eq_zpow_val] using congrArg Units.val hy₀
    have h11_val : b.1 1 1 = (ϖ : New.LocField v) ^ n₁ * u₁.1 := by
      simpa [Units.val_zpow_eq_zpow_val] using congrArg Units.val hy₁
    apply Units.ext
    rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
    have hsc : (Matrix.GeneralLinearGroup.scalar (Fin 2) c).1 =
        !![(ϖ : New.LocField v) ^ n₁, 0; 0, (ϖ : New.LocField v) ^ n₁] := by
      rw [scalar_gl_val]; simp [c, Units.val_zpow_eq_zpow_val]
    have hup : (glUpperBot v (ϖ ^ m) 1 x).1 = !![(ϖ : New.LocField v) ^ m, x; 0, 1] := by
      simp [glUpperBot, Units.val_zpow_eq_zpow_val]
    have hku : k_u.1 = !![u₀.1, 0; 0, u₁.1] := rfl
    rw [Units.val_mul, Units.val_mul, hsc, hup, hku]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, h00_val, m, ← zpow_add₀ ϖ.ne_zero]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, mul_zero, zero_mul, add_zero, zero_add, x,
        Units.val_zpow_eq_zpow_val]
      rw [← mul_assoc ((ϖ : New.LocField v) ^ n₁), ← mul_assoc ((ϖ : New.LocField v) ^ n₁),
        ← zpow_add₀ ϖ.ne_zero, add_neg_cancel, zpow_zero, one_mul, mul_assoc (b.1 0 1),
        inv_mul_cancel₀ u₁.ne_zero, mul_one]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hb10]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, h11_val]
  refine ⟨m, x, c, ⟨k_u * k_r, K_v.mul_mem hk_u hk_r⟩, ?_⟩
  change _ * _ = _ * (glUpperBot v (ϖ ^ m) 1 x) * (k_u * k_r)
  rw [hb_eq]; group

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
