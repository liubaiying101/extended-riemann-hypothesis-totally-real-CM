module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP17
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP18
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP04
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP13
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section OrbitalMatching

omit [IsTotallyReal F] in
lemma card_units_quot_congUnits (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)]
    (r : ℕ) (hr : 1 ≤ r) :
    Finite ((New.LocInt v₀)ˣ ⧸ congUnitsSubgroup v₀ r) ∧
      Nat.card ((New.LocInt v₀)ˣ ⧸ congUnitsSubgroup v₀ r) = (v₀.q - 1) * v₀.q ^ (r - 1) := by
  let R := New.LocInt v₀
  let K := New.LocField v₀
  let ϖ : K := New.uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  let resMon : Rˣ →* (New.ResField v₀)ˣ :=
    Units.map (IsLocalRing.residue R).toMonoidHom
  have hres_surj : Function.Surjective resMon := fun y ↦ by
    obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective y.1
    have hne : IsLocalRing.residue R x ≠ 0 := hx ▸ y.ne_zero
    have hv1 : Valued.v (x : K) = 1 := by
      refine le_antisymm (New.mem_LocInt.mp x.2) ?_
      by_contra! hlt
      exact hne ((residue_eq_zero_iff_v_lt_one x).mpr hlt)
    have hx0 : (x : K) ≠ 0 := Valued.v.zero_iff.not.mp (hv1 ▸ one_ne_zero)
    let xinv : R := ⟨(x : K)⁻¹, New.mem_LocInt.mpr (by rw [map_inv₀, hv1, inv_one])⟩
    let ux : Rˣ := ⟨x, xinv, Subtype.ext (mul_inv_cancel₀ hx0), Subtype.ext (inv_mul_cancel₀ hx0)⟩
    exact ⟨ux, Units.ext (by simpa [resMon, ux] using hx)⟩
  have hres_ker : resMon.ker = congUnitsSubgroup v₀ 1 := by
    ext u
    rw [MonoidHom.mem_ker, Units.ext_iff]
    change IsLocalRing.residue R u.1 = 1 ↔ Valued.v ((u : K) - 1) ≤ WithZero.exp (-1 : ℤ)
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue R), ← map_sub, residue_eq_zero_iff_v_lt_one,
      v_lt_one_iff_le_exp_neg_one]
    rfl
  have h1_equiv : (Rˣ ⧸ congUnitsSubgroup v₀ 1) ≃ (New.ResField v₀)ˣ :=
    (QuotientGroup.quotientMulEquivOfEq hres_ker.symm).toEquiv.trans
      (QuotientGroup.quotientKerEquivOfSurjective resMon hres_surj).toEquiv
  have h1_fin : Finite (Rˣ ⧸ congUnitsSubgroup v₀ 1) := Finite.of_equiv _ h1_equiv.symm
  have h1_card : Nat.card (Rˣ ⧸ congUnitsSubgroup v₀ 1) = v₀.q - 1 := by
    rw [Nat.card_congr h1_equiv, Nat.card_eq_fintype_card, Fintype.card_units,
      ← Nat.card_eq_fintype_card, New.card_ResField]
  have step : ∀ k : ℕ, 1 ≤ k →
      (congUnitsSubgroup v₀ (k + 1)).relIndex (congUnitsSubgroup v₀ k) = v₀.q ∧
        Finite ((congUnitsSubgroup v₀ k) ⧸
          (congUnitsSubgroup v₀ (k + 1)).subgroupOf (congUnitsSubgroup v₀ k)) := by
    intro k hk
    have hle : congUnitsSubgroup v₀ (k + 1) ≤ congUnitsSubgroup v₀ k := fun u hu ↦
      le_trans hu (WithZero.exp_le_exp.mpr (by omega))
    let qk := (congUnitsSubgroup v₀ (k + 1)).subgroupOf (congUnitsSubgroup v₀ k)
    let ψ : (congUnitsSubgroup v₀ k) →* Multiplicative (New.ResField v₀) :=
      { toFun := fun u ↦ Multiplicative.ofAdd <| IsLocalRing.residue R ⟨ϖ⁻¹ ^ k * ((u.1 : K) - 1), by
          rw [New.mem_LocInt, map_mul, map_pow, map_inv₀, New.v_uniformizer]
          calc (WithZero.exp (-1 : ℤ))⁻¹ ^ k * Valued.v ((u.1 : K) - 1)
              ≤ WithZero.exp (k : ℤ) * WithZero.exp (-(k : ℤ)) := by
                rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
                exact mul_le_mul_of_nonneg_left u.2 zero_le
            _ = 1 := by rw [← WithZero.exp_add]; simp⟩
        map_one' := by
          have h0 : (⟨ϖ⁻¹ ^ k * (((1 : congUnitsSubgroup v₀ k).1 : K) - 1), by
              rw [New.mem_LocInt]; simp⟩ : R) = 0 :=
            Subtype.ext (by change ϖ⁻¹ ^ k * ((1 : K) - 1) = 0; simp)
          change Multiplicative.ofAdd (IsLocalRing.residue R _) = 1
          rw [h0, map_zero]; rfl
        map_mul' := fun a b ↦ by
          change Multiplicative.ofAdd (IsLocalRing.residue R _) =
            Multiplicative.ofAdd (IsLocalRing.residue R _) * Multiplicative.ofAdd (IsLocalRing.residue R _)
          rw [← ofAdd_add, ← map_add]
          congr 1
          rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff_v_lt_one, v_lt_one_iff_le_exp_neg_one]
          have ha : Valued.v ((a.1 : K) - 1) ≤ WithZero.exp (-(k : ℤ)) := a.2
          have hb : Valued.v ((b.1 : K) - 1) ≤ WithZero.exp (-(k : ℤ)) := b.2
          have hex : ϖ⁻¹ ^ k * (((a.1 * b.1 : Rˣ) : K) - 1) -
              (ϖ⁻¹ ^ k * ((a.1 : K) - 1) + ϖ⁻¹ ^ k * ((b.1 : K) - 1)) =
              ϖ⁻¹ ^ k * (((a.1 : K) - 1) * ((b.1 : K) - 1)) := by
            push_cast; ring
          change Valued.v (ϖ⁻¹ ^ k * (((a.1 * b.1 : Rˣ) : K) - 1) -
              (ϖ⁻¹ ^ k * ((a.1 : K) - 1) + ϖ⁻¹ ^ k * ((b.1 : K) - 1))) ≤ WithZero.exp (-1 : ℤ)
          rw [hex, map_mul, map_mul, map_pow, map_inv₀, New.v_uniformizer,
            show (WithZero.exp (-1 : ℤ))⁻¹ ^ k = WithZero.exp (k : ℤ) from by
              rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]]
          calc WithZero.exp (k : ℤ) * (Valued.v ((a.1 : K) - 1) * Valued.v ((b.1 : K) - 1))
              ≤ WithZero.exp (k : ℤ) * (WithZero.exp (-(k : ℤ)) * WithZero.exp (-(k : ℤ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul' ha hb) zero_le
            _ ≤ WithZero.exp (-1 : ℤ) := by
                rw [← WithZero.exp_add, ← WithZero.exp_add, WithZero.exp_le_exp]; omega }
    have hψ_surj : Function.Surjective ψ := fun c ↦ by
      obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective (Multiplicative.toAdd c)
      let val : K := 1 + ϖ ^ k * (x : K)
      have hv1 : Valued.v (ϖ ^ k * (x : K)) ≤ WithZero.exp (-1 : ℤ) := by
        rw [map_mul, map_pow, New.v_uniformizer]
        calc (WithZero.exp (-1 : ℤ)) ^ k * Valued.v (x : K)
            ≤ WithZero.exp (-(k : ℤ)) * 1 := by
              rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
              exact mul_le_mul_of_nonneg_left (New.mem_LocInt.mp x.2) zero_le
          _ ≤ WithZero.exp (-1 : ℤ) := by rw [mul_one, WithZero.exp_le_exp]; omega
      have hvu : Valued.v val = 1 := v_eq_one_of_v_sub_one_lt_one
        (by change Valued.v (1 + ϖ ^ k * (x : K) - 1) < 1
            rw [add_sub_cancel_left]
            exact hv1.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega))
      have hne0 : val ≠ 0 := Valued.v.zero_iff.not.mp (by rw [hvu]; exact one_ne_zero)
      let ux : Rˣ :=
        ⟨⟨val, New.mem_LocInt.mpr hvu.le⟩,
         ⟨val⁻¹, New.mem_LocInt.mpr (by rw [map_inv₀, hvu, inv_one])⟩,
         Subtype.ext (mul_inv_cancel₀ hne0), Subtype.ext (inv_mul_cancel₀ hne0)⟩
      have hux_mem : ux ∈ congUnitsSubgroup v₀ k := by
        change Valued.v ((1 + ϖ ^ k * (x : K)) - 1) ≤ WithZero.exp (-(k : ℤ))
        rw [add_sub_cancel_left, map_mul, map_pow, New.v_uniformizer,
          ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
        exact mul_le_of_le_one_right zero_le (New.mem_LocInt.mp x.2)
      refine ⟨⟨ux, hux_mem⟩, ?_⟩
      apply Multiplicative.toAdd.injective
      change IsLocalRing.residue R ⟨ϖ⁻¹ ^ k * (val - 1), _⟩ = Multiplicative.toAdd c
      rw [← hx]; congr 1; apply Subtype.ext
      change ϖ⁻¹ ^ k * ((1 + ϖ ^ k * (x : K)) - 1) = (x : K)
      rw [add_sub_cancel_left, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hϖ_ne, one_pow, one_mul]
    have hψ_ker : ψ.ker = qk := by
      ext u
      rw [MonoidHom.mem_ker]
      change Multiplicative.ofAdd (IsLocalRing.residue R _) = 1 ↔ u.1 ∈ congUnitsSubgroup v₀ (k + 1)
      rw [show (1 : Multiplicative (New.ResField v₀)) = Multiplicative.ofAdd 0 from rfl,
        Multiplicative.ofAdd.injective.eq_iff, residue_eq_zero_iff_v_lt_one, v_lt_one_iff_le_exp_neg_one]
      change Valued.v (ϖ⁻¹ ^ k * ((u.1 : K) - 1)) ≤ WithZero.exp (-1 : ℤ) ↔
        Valued.v ((u.1 : K) - 1) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ))
      rw [map_mul, map_pow, map_inv₀, New.v_uniformizer,
        show (WithZero.exp (-1 : ℤ))⁻¹ ^ k = WithZero.exp (k : ℤ) from by
          rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]]
      constructor
      · intro h
        have h' := mul_le_mul_of_nonneg_left h (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-(k : ℤ)))
        rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul,
          ← WithZero.exp_add] at h'
        exact h'.trans_eq (congrArg WithZero.exp (by omega))
      · intro h
        calc WithZero.exp (k : ℤ) * Valued.v ((u.1 : K) - 1)
            ≤ WithZero.exp (k : ℤ) * WithZero.exp (-((k + 1 : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_left h zero_le
          _ = WithZero.exp (-1 : ℤ) := by rw [← WithZero.exp_add]; congr 1; omega
    have heq : ((congUnitsSubgroup v₀ k) ⧸ qk) ≃ New.ResField v₀ :=
      (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).toEquiv.trans
        ((QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv.trans Multiplicative.toAdd)
    refine ⟨?_, Finite.of_equiv _ heq.symm⟩
    change Nat.card ((congUnitsSubgroup v₀ k) ⧸ qk) = v₀.q
    rw [Nat.card_congr heq, New.card_ResField]
  have hrel_step : ∀ k : ℕ, 1 ≤ k →
      (congUnitsSubgroup v₀ k).index = (v₀.q - 1) * v₀.q ^ (k - 1) ∧
        (v₀.q - 1) * v₀.q ^ (k - 1) ≠ 0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [Subgroup.index_eq_card, h1_card, Nat.sub_self, pow_zero, mul_one]
      exact ⟨rfl, v₀.q_sub_one_pos.ne'⟩
    | succ k hk ih =>
      obtain ⟨hidx, hne0⟩ := ih
      have hle : congUnitsSubgroup v₀ (k + 1) ≤ congUnitsSubgroup v₀ k := fun u hu ↦
        le_trans hu (WithZero.exp_le_exp.mpr (by omega))
      obtain ⟨hstep, _⟩ := step k hk
      have hmul := Subgroup.relIndex_mul_index hle
      rw [hstep, hidx] at hmul
      refine ⟨?_, ?_⟩
      · rw [← hmul, show k + 1 - 1 = k by omega]
        calc v₀.q * ((v₀.q - 1) * v₀.q ^ (k - 1))
            = (v₀.q - 1) * (v₀.q ^ (k - 1) * v₀.q) := by ring
          _ = (v₀.q - 1) * v₀.q ^ (k - 1 + 1) := by rw [pow_succ]
          _ = (v₀.q - 1) * v₀.q ^ k := by rw [show k - 1 + 1 = k by omega]
      · rw [show k + 1 - 1 = k by omega]
        exact mul_ne_zero v₀.q_sub_one_pos.ne' (pow_ne_zero k v₀.q_ne_zero)
  obtain ⟨hcard, hne0⟩ := hrel_step r hr
  rw [Subgroup.index_eq_card] at hcard
  exact ⟨Nat.finite_of_card_ne_zero (hcard ▸ hne0), hcard⟩

omit [IsTotallyReal F] in
lemma K_tree_conj_finite (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)]
    (g : GL (Fin 2) (New.LocField v₀)) :
    Finite (K_tree v₀ ⧸
      (K_tree v₀ ⊓ (K_tree v₀).map (MulAut.conj g).toMonoidHom).subgroupOf (K_tree v₀)) := by
  let K := New.LocField v₀
  let ϖ : K := New.uniformizer v₀
  have hbound : ∃ M : ℕ, (∀ i j : Fin 2, Valued.v (g.1 i j) ≤ WithZero.exp (M : ℤ)) ∧
      (∀ i j : Fin 2, Valued.v (g.inv i j) ≤ WithZero.exp (M : ℤ)) := by
    let S : Finset (Fin 2 × Fin 2) := Finset.univ
    have hex1 (i j : Fin 2) : ∃ m : ℕ, Valued.v (g.1 i j) ≤ WithZero.exp (m : ℤ) := by
      by_cases h0 : Valued.v (g.1 i j) = 0
      · exact ⟨0, by rw [h0]; simp⟩
      · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp h0
        refine ⟨(Multiplicative.toAdd k).toNat, ?_⟩
        rw [← hk, show (k : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd k) from rfl,
          WithZero.exp_le_exp]; omega
    have hex2 (i j : Fin 2) : ∃ m : ℕ, Valued.v (g.inv i j) ≤ WithZero.exp (m : ℤ) := by
      by_cases h0 : Valued.v (g.inv i j) = 0
      · exact ⟨0, by rw [h0]; simp⟩
      · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp h0
        refine ⟨(Multiplicative.toAdd k).toNat, ?_⟩
        rw [← hk, show (k : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd k) from rfl,
          WithZero.exp_le_exp]; omega
    let M := S.sup (fun p ↦ max (hex1 p.1 p.2).choose (hex2 p.1 p.2).choose)
    refine ⟨M, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have hle : (hex1 i j).choose ≤ M :=
        le_trans (le_max_left _ _) (Finset.le_sup (f := fun p : Fin 2 × Fin 2 ↦
          max (hex1 p.1 p.2).choose (hex2 p.1 p.2).choose) (Finset.mem_univ (i, j)))
      exact (hex1 i j).choose_spec.trans (WithZero.exp_le_exp.mpr (by omega))
    · have hle : (hex2 i j).choose ≤ M :=
        le_trans (le_max_right _ _) (Finset.le_sup (f := fun p : Fin 2 × Fin 2 ↦
          max (hex1 p.1 p.2).choose (hex2 p.1 p.2).choose) (Finset.mem_univ (i, j)))
      exact (hex2 i j).choose_spec.trans (WithZero.exp_le_exp.mpr (by omega))
  obtain ⟨M, hM1, hM2⟩ := hbound
  let N := 2 * M
  have hcong_conj : ∀ h ∈ New.localCongruence (Fin 2) v₀ N,
      g⁻¹ * h * g ∈ New.localIntGL (Fin 2) v₀ := by
    intro h hh
    have h_sub (i j : Fin 2) : Valued.v ((h.1 - 1) i j) ≤ WithZero.exp (-((N + 1 : ℕ) : ℤ)) :=
      hh.2 i j
    have hgi : (g⁻¹ : GL (Fin 2) K).1 = g.inv := rfl
    have hmul_eq : (g⁻¹ * h * g).1 = 1 + g.inv * (h.1 - 1) * g.1 := by
      rw [Units.val_mul, Units.val_mul, hgi]
      calc g.inv * h.1 * g.1 = g.inv * (1 + (h.1 - 1)) * g.1 := by rw [add_sub_cancel]
        _ = g.inv * g.1 + g.inv * (h.1 - 1) * g.1 := by noncomm_ring
        _ = 1 + g.inv * (h.1 - 1) * g.1 := by rw [g.inv_val]
    rw [mem_localIntGL_iff_det]
    refine ⟨fun i j ↦ ?_, ?_⟩
    · rw [hmul_eq, Matrix.add_apply]
      refine (Valuation.map_add _ _ _).trans (max_le (by
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]) ?_)
      have hXg : ∀ a b, Valued.v (((h.1 - 1) * g.1) a b) ≤
          WithZero.exp (-((N + 1 : ℕ) : ℤ)) * WithZero.exp (M : ℤ) :=
        fun a b ↦ v_mat_mul_le h_sub hM1 a b
      rw [Matrix.mul_assoc]
      calc Valued.v ((g.inv * ((h.1 - 1) * g.1)) i j)
          ≤ WithZero.exp (M : ℤ) * (WithZero.exp (-((N + 1 : ℕ) : ℤ)) * WithZero.exp (M : ℤ)) :=
            v_mat_mul_le hM2 hXg i j
        _ = WithZero.exp (-1 : ℤ) := by
            rw [← WithZero.exp_add, ← WithZero.exp_add]; congr 1; dsimp [N]; omega
        _ ≤ 1 := by simp
    · simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, map_inv₀]
      rw [mul_right_comm, inv_mul_cancel₀ (Valued.v.zero_iff.not.mpr g.det.ne_zero), one_mul]
      exact ((mem_localIntGL_iff_det v₀ h).mp hh.1).2
  let Q₀ := New.localIntGL (Fin 2) v₀ ⧸
    (New.localCongruence (Fin 2) v₀ N).subgroupOf (New.localIntGL (Fin 2) v₀)
  have hQ₀_fin : Finite Q₀ := quotK0_finite v₀ N
  let I := K_tree v₀ ⊓ (K_tree v₀).map (MulAut.conj g).toMonoidHom
  let ψ : Q₀ → K_tree v₀ ⧸ I.subgroupOf (K_tree v₀) :=
    Quotient.lift (fun k : New.localIntGL (Fin 2) v₀ ↦
        QuotientGroup.mk ⟨k.1, Subgroup.mem_sup_right k.2⟩)
      fun a b hab ↦ by
        have hab' : a⁻¹ * b ∈
            (New.localCongruence (Fin 2) v₀ N).subgroupOf (New.localIntGL (Fin 2) v₀) :=
          QuotientGroup.leftRel_apply.mp hab
        rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
        refine ⟨Subgroup.mem_sup_right ((New.localIntGL (Fin 2) v₀).mul_mem
          ((New.localIntGL (Fin 2) v₀).inv_mem a.2) b.2), ?_⟩
        refine ⟨g⁻¹ * (a⁻¹ * b).1 * g, Subgroup.mem_sup_right (hcong_conj _ hab'), ?_⟩
        change g * (g⁻¹ * (a.1⁻¹ * b.1) * g) * g⁻¹ = a.1⁻¹ * b.1
        group
  have hψ_surj : Function.Surjective ψ := fun q ↦ by
    induction q using Quotient.inductionOn' with | _ x =>
    have hnorm : (Subgroup.center (GL (Fin 2) K)).Normal := Subgroup.normal_of_characteristic _
    have hx := x.2
    rw [subgroup_mem_sup_of_normal _ _ hnorm] at hx
    obtain ⟨z, hz, k, hk, hzk⟩ := hx
    refine ⟨QuotientGroup.mk ⟨k, hk⟩, ?_⟩
    change (QuotientGroup.mk ⟨k, Subgroup.mem_sup_right hk⟩ : K_tree v₀ ⧸ I.subgroupOf (K_tree v₀)) =
      QuotientGroup.mk x
    rw [QuotientGroup.eq]
    have hxk : (⟨k, Subgroup.mem_sup_right hk⟩⁻¹ * x : K_tree v₀).1 = z := by
      change k⁻¹ * x.1 = z
      rw [hzk, ← Subgroup.mem_center_iff.mp hz k, ← mul_assoc, inv_mul_cancel, one_mul]
    have hmem_z : (⟨k, Subgroup.mem_sup_right hk⟩⁻¹ * x : K_tree v₀).1 ∈ Subgroup.center (GL (Fin 2) K) :=
      hxk.symm ▸ hz
    refine ⟨Subgroup.mem_sup_left hmem_z, z, Subgroup.mem_sup_left hz, ?_⟩
    change g * z * g⁻¹ = (⟨k, Subgroup.mem_sup_right hk⟩⁻¹ * x : K_tree v₀).1
    rw [hxk, Subgroup.mem_center_iff.mp hz g]; group
  exact Finite.of_surjective ψ hψ_surj

omit [IsTotallyReal F] in
lemma subgroup_relIndex_ne_zero_of_le_finite {G : Type*} [Group G]
    {H K : Subgroup G} {K₀ L₀ : Subgroup G}
    (hHK : H ≤ K₀) (hKL : K ≤ L₀) (hHL : H ⊓ L₀ ≤ K)
    (hfin : Finite (K₀ ⧸ (K₀ ⊓ L₀).subgroupOf K₀)) :
    K.relIndex H ≠ 0 := by
  let inj : H ⧸ K.subgroupOf H → K₀ ⧸ (K₀ ⊓ L₀).subgroupOf K₀ :=
    Quotient.lift (fun x : H ↦ QuotientGroup.mk ⟨x.1, hHK x.2⟩) fun a b hab ↦ by
      have hab' : a⁻¹ * b ∈ K.subgroupOf H := QuotientGroup.leftRel_apply.mp hab
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      exact ⟨K₀.mul_mem (K₀.inv_mem (hHK a.2)) (hHK b.2), hKL hab'⟩
  have hinj : Function.Injective inj := fun a b hab ↦ by
    induction a using Quotient.inductionOn' with | _ a =>
    induction b using Quotient.inductionOn' with | _ b =>
    have h1 : (QuotientGroup.mk ⟨a.1, hHK a.2⟩ : K₀ ⧸ (K₀ ⊓ L₀).subgroupOf K₀) =
        QuotientGroup.mk ⟨b.1, hHK b.2⟩ := hab
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h1 ⊢
    exact hHL ⟨H.mul_mem (H.inv_mem a.2) b.2, h1.2⟩
  have _ : Finite (H ⧸ K.subgroupOf H) := Finite.of_injective inj hinj
  rw [Subgroup.relIndex]
  exact Nat.card_ne_zero.mpr ⟨⟨QuotientGroup.mk 1⟩, Finite.of_injective inj hinj⟩

omit [IsTotallyReal F] in
lemma subgroup_relIndex_ratio_chain {G : Type*} [Group G] (A B C : Subgroup G)
    (hIA : (A ⊓ B ⊓ C).relIndex A ≠ 0)
    (hIB : (A ⊓ B ⊓ C).relIndex B ≠ 0)
    (hIC : (A ⊓ B ⊓ C).relIndex C ≠ 0) :
    ((B.relIndex A : ℂ) / (A.relIndex B : ℂ)) =
      ((C.relIndex A : ℂ) / (A.relIndex C : ℂ)) * ((B.relIndex C : ℂ) / (C.relIndex B : ℂ)) := by
  have hk1A : C.relIndex (A ⊓ B) * B.relIndex A = (C ⊓ B).relIndex A := by
    rw [inf_comm A B, Subgroup.relIndex_inf_mul_relIndex]
  have hk2A : B.relIndex (C ⊓ A) * C.relIndex A = (B ⊓ C).relIndex A :=
    Subgroup.relIndex_inf_mul_relIndex B C A
  have h1 : C.relIndex (A ⊓ B) * B.relIndex A = B.relIndex (C ⊓ A) * C.relIndex A := by
    rw [hk1A, hk2A, inf_comm C B]
  have hk1B : C.relIndex (A ⊓ B) * A.relIndex B = A.relIndex (C ⊓ B) * C.relIndex B := by
    rw [Subgroup.relIndex_inf_mul_relIndex, Subgroup.relIndex_inf_mul_relIndex, inf_comm C A]
  have hk2C : A.relIndex (B ⊓ C) * B.relIndex C = B.relIndex (A ⊓ C) * A.relIndex C := by
    rw [Subgroup.relIndex_inf_mul_relIndex, Subgroup.relIndex_inf_mul_relIndex, inf_comm A B]
  have h_eqA : (C ⊓ B).relIndex A = (A ⊓ B ⊓ C).relIndex A := by
    rw [← Subgroup.inf_relIndex_right (C ⊓ B) A, ← Subgroup.inf_relIndex_right (A ⊓ B ⊓ C) A]
    congr 1; ac_rfl
  have h_eqB : (C ⊓ A).relIndex B = (A ⊓ B ⊓ C).relIndex B := by
    rw [← Subgroup.inf_relIndex_right (C ⊓ A) B, ← Subgroup.inf_relIndex_right (A ⊓ B ⊓ C) B]
    congr 1; ac_rfl
  have h_eqC : (B ⊓ A).relIndex C = (A ⊓ B ⊓ C).relIndex C := by
    rw [← Subgroup.inf_relIndex_right (B ⊓ A) C, ← Subgroup.inf_relIndex_right (A ⊓ B ⊓ C) C]
    congr 1; ac_rfl
  have hk1_ne : C.relIndex (A ⊓ B) ≠ 0 := fun hz ↦ hIA (by rw [← h_eqA, ← hk1A, hz, zero_mul])
  have hAB_ne : A.relIndex B ≠ 0 := fun hz ↦ hIB (by
    have hmul : C.relIndex (A ⊓ B) * A.relIndex B = (C ⊓ A).relIndex B :=
      Subgroup.relIndex_inf_mul_relIndex C A B
    rw [← h_eqB, ← hmul, hz, mul_zero])
  have hAC_ne : A.relIndex C ≠ 0 := fun hz ↦ hIC (by
    rw [← h_eqC, ← Subgroup.relIndex_inf_mul_relIndex B A C, hz, mul_zero])
  have hCB_ne : C.relIndex B ≠ 0 := fun hz ↦ hIB (by
    rw [← h_eqB, inf_comm C A, ← Subgroup.relIndex_inf_mul_relIndex A C B, hz, mul_zero])
  have hc_k1 : (C.relIndex (A ⊓ B) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk1_ne
  have hc_AB : (A.relIndex B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hAB_ne
  have hc_AC : (A.relIndex C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hAC_ne
  have hc_CB : (C.relIndex B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hCB_ne
  have h1c : (C.relIndex (A ⊓ B) : ℂ) * (B.relIndex A : ℂ) =
      (B.relIndex (C ⊓ A) : ℂ) * (C.relIndex A : ℂ) := by exact_mod_cast h1
  have h2c : (C.relIndex (A ⊓ B) : ℂ) * (A.relIndex B : ℂ) =
      (A.relIndex (C ⊓ B) : ℂ) * (C.relIndex B : ℂ) := by exact_mod_cast hk1B
  have h3c : (A.relIndex (C ⊓ B) : ℂ) * (B.relIndex C : ℂ) =
      (B.relIndex (C ⊓ A) : ℂ) * (A.relIndex C : ℂ) := by
    have heq := hk2C
    rw [inf_comm B C, inf_comm A C] at heq
    exact_mod_cast heq
  have hmain : (B.relIndex A : ℂ) * (A.relIndex C : ℂ) * (C.relIndex B : ℂ) =
      (C.relIndex A : ℂ) * (B.relIndex C : ℂ) * (A.relIndex B : ℂ) := by
    apply mul_left_cancel₀ hc_k1
    calc (C.relIndex (A ⊓ B) : ℂ) * ((B.relIndex A : ℂ) * (A.relIndex C : ℂ) * (C.relIndex B : ℂ))
        = ((C.relIndex (A ⊓ B) : ℂ) * (B.relIndex A : ℂ)) * (A.relIndex C : ℂ) * (C.relIndex B : ℂ) := by ring
      _ = ((B.relIndex (C ⊓ A) : ℂ) * (C.relIndex A : ℂ)) * (A.relIndex C : ℂ) * (C.relIndex B : ℂ) := by rw [h1c]
      _ = (C.relIndex A : ℂ) * (C.relIndex B : ℂ) * ((B.relIndex (C ⊓ A) : ℂ) * (A.relIndex C : ℂ)) := by ring
      _ = (C.relIndex A : ℂ) * (C.relIndex B : ℂ) * ((A.relIndex (C ⊓ B) : ℂ) * (B.relIndex C : ℂ)) := by rw [← h3c]
      _ = (C.relIndex A : ℂ) * (B.relIndex C : ℂ) * ((A.relIndex (C ⊓ B) : ℂ) * (C.relIndex B : ℂ)) := by ring
      _ = (C.relIndex A : ℂ) * (B.relIndex C : ℂ) * ((C.relIndex (A ⊓ B) : ℂ) * (A.relIndex B : ℂ)) := by rw [← h2c]
      _ = (C.relIndex (A ⊓ B) : ℂ) * ((C.relIndex A : ℂ) * (B.relIndex C : ℂ) * (A.relIndex B : ℂ)) := by ring
  rw [div_mul_div_comm, div_eq_div_iff hc_AB (mul_ne_zero hc_AC hc_CB)]
  linear_combination hmain

omit [IsTotallyReal F] in
lemma companion_conj_of_vec_local {K : Type*} [CommRing K] (A : Matrix (Fin 2) (Fin 2) K)
    (x y : K) :
    !![x, A 0 0 * x + A 0 1 * y; y, A 1 0 * x + A 1 1 * y] * !![0, -A.det; 1, A.trace] =
      A * !![x, A 0 0 * x + A 0 1 * y; y, A 1 0 * x + A 1 1 * y] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two] <;> ring

end OrbitalMatching

end Lib.HilbertGalois.LDM
