module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaProj
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaSectCoords
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaSectPull
public import Lib.HilbertModularForms.Geometry.Engine.RMLagrangianTheta
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaStructure
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# RM Key Formula Section Index, Dimension Count, and Global Theta Sections

Defines the coset index `rmThetaSectionIndex := RMLevelIndex P e (r * r * n) ⧸ rmLagrangian P he hn r`,
proves `Nat.card (rmLagrangian P he hn r) = (r * r * n) ^ g * polDegree P e` and
`rmThetaSectionCount P he hn r = (r * r * n) ^ g * polDegree P e`, proves the dimension bound
`rm_hd : g + 2 ≤ rmThetaSectionCount P he hn r`, chooses coset representatives
`rmThetaSectionRep`, defines the global sections `rmThetaSections` of `rmThetaSheafOver X f`, and
computes their nonvanishing loci.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory NumberField
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine New New.LineBundle New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section IndexAndCount

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma rmDualIdeal0_mul_eq (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} (he0 : e ≠ 0)
    {N₁ N₂ : ℕ} (h1 : N₁ ≠ 0) (h2 : N₂ ≠ 0) {c : F} (hc : (N₂ : F) * c = N₁)
    {x : F} (hx : x ∈ rmDualIdeal0 P e N₁) : c * x ∈ rmDualIdeal0 P e N₂ := by
  simp only [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
    FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hx ⊢
  obtain ⟨u, hu, rfl⟩ := hx
  have h1' : (N₁ : F) ≠ 0 := Nat.cast_ne_zero.mpr h1
  have h2' : (N₂ : F) ≠ 0 := Nat.cast_ne_zero.mpr h2
  exact ⟨u, hu, by
    rw [show c * (((N₁ : F) * e)⁻¹ * u) =
        ((N₂ : F) * e)⁻¹ * u * ((N₂ : F) * c * (N₁ : F)⁻¹) by field_simp [he0, h1', h2'],
      hc, mul_inv_cancel₀ h1', mul_one]⟩

omit [NumberField.IsTotallyReal F] in
private lemma rmDualIdeal1_mul_eq {e : F} (he0 : e ≠ 0) {N₁ N₂ : ℕ} (h1 : N₁ ≠ 0) (h2 : N₂ ≠ 0)
    {c : F} (hc : (N₂ : F) * c = N₁) {x : F} (hx : x ∈ rmDualIdeal1 e N₁) :
    c * x ∈ rmDualIdeal1 e N₂ := by
  simp only [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
    FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hx ⊢
  obtain ⟨u, hu, rfl⟩ := hx
  have h1' : (N₁ : F) ≠ 0 := Nat.cast_ne_zero.mpr h1
  have h2' : (N₂ : F) ≠ 0 := Nat.cast_ne_zero.mpr h2
  exact ⟨u, hu, by
    rw [show c * (((N₁ : F) * e)⁻¹ * u) =
        ((N₂ : F) * e)⁻¹ * u * ((N₂ : F) * c * (N₁ : F)⁻¹) by field_simp [he0, h1', h2'],
      hc, mul_inv_cancel₀ h1', mul_one]⟩

/-- Cardinality of `rmLagrangian P he hn r` is `(r * r * n) ^ [F : ℚ] * polDegree P e`. -/
theorem card_rmLagrangian_eq (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) :
    Nat.card (rmLagrangian P he hn r) = (r * r * n) ^ Module.finrank ℚ F * polDegree P e := by
  let N := r * r * n
  let N' := r * n
  have hr0 := hr.pos.ne'
  have hn0 := hn.pos.ne'
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr0 hr0) hn0
  have hN'0 : N' ≠ 0 := mul_ne_zero hr0 hn0
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  let A : AddSubgroup (RMThetaIndex P e N) :=
    { carrier := {a | r • a = 0}
      zero_mem' := smul_zero r
      add_mem' := fun {a b} ha hb ↦ show r • (a + b) = 0 by rw [smul_add, ha, hb, add_zero]
      neg_mem' := fun {a} ha ↦ show r • (-a) = 0 by rw [smul_neg, ha, neg_zero] }
  let B : AddSubgroup (RMDualIndex1 P e N) :=
    { carrier := {b | (r : F) * rmDualLift1 P e N b ∈ rmDualIdeal1 e n}
      zero_mem' := (rmLagrangian P he hn r).zero_mem.2
      add_mem' := fun {a b} ha hb ↦
        ((rmLagrangian P he hn r).add_mem (x := (0, a)) (y := (0, b))
          ⟨smul_zero r, ha⟩ ⟨smul_zero r, hb⟩).2
      neg_mem' := fun {a} ha ↦
        ((rmLagrangian P he hn r).neg_mem (x := (0, a)) ⟨smul_zero r, ha⟩).2 }
  let eL : rmLagrangian P he hn r ≃ A × B :=
    ⟨fun ⟨⟨a, b⟩, h⟩ ↦ ⟨⟨a, h.1⟩, ⟨b, h.2⟩⟩,
      fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨(a, b), ha, hb⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  have hmulR : ∀ x ∈ rmDualIdeal0 P e N, (r : F) * x ∈ rmDualIdeal0 P e N' := fun x hx ↦
    rmDualIdeal0_mul_eq P he0 hN0 hN'0 (by push_cast [N, N']; ring) hx
  let linR : rmDualIdeal0 P e N →ₗ[ℤ] RMThetaIndex P e N' :=
    { toFun := fun x ↦ Submodule.Quotient.mk ⟨(r : F) * x.1, hmulR x.1 x.2⟩
      map_add' := fun _ _ ↦ (Submodule.Quotient.eq _).mpr (by
        change (r : F) * (_ + _) - ((r : F) * _ + (r : F) * _) ∈ rmLatIdeal0 (F := F)
        rw [mul_add, sub_self]; exact zero_mem _)
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        apply (Submodule.Quotient.eq _).mpr
        change (r : F) * ((c : ℤ) • x).1 -
            ((c : ℤ) • (⟨(r : F) * x.1, hmulR x.1 x.2⟩ : rmDualIdeal0 P e N')).1 ∈
          rmLatIdeal0 (F := F)
        rw [SetLike.val_smul, SetLike.val_smul, zsmul_eq_mul, zsmul_eq_mul, mul_left_comm,
          sub_self]
        exact zero_mem _ }
  let mulR : RMThetaIndex P e N →+ RMThetaIndex P e N' :=
    (((rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P e N)).liftQ linR fun x hx ↦ by
      change (Submodule.Quotient.mk ⟨(r : F) * x.1, hmulR x.1 x.2⟩ : RMThetaIndex P e N') = 0
      rw [Submodule.Quotient.mk_eq_zero]
      change (r : F) * x.1 ∈ rmLatIdeal0 (F := F)
      simpa [zsmul_eq_mul] using (rmLatIdeal0 (F := F)).smul_mem (r : ℤ) hx).toAddMonoidHom
  have hmulR_surj : Function.Surjective mulR := fun b ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    refine ⟨Submodule.Quotient.mk ⟨(r : F)⁻¹ * y.1,
      rmDualIdeal0_mul_eq P he0 hN'0 hN0 (by push_cast [N, N']; field_simp [hr0]) y.2⟩,
      (Submodule.Quotient.eq _).mpr ?_⟩
    change (r : F) * ((r : F)⁻¹ * y.1) - y.1 ∈ rmLatIdeal0 (F := F)
    rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hr0), sub_self]
    exact zero_mem _
  have hmulR_ker : mulR.ker = A := by
    ext a
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    change (Submodule.Quotient.mk ⟨(r : F) * x.1, _⟩ : RMThetaIndex P e N') = 0 ↔
      r • (Submodule.Quotient.mk x : RMThetaIndex P e N) = 0
    rw [Submodule.Quotient.mk_eq_zero, ← natCast_zsmul (Submodule.Quotient.mk x) r,
      ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    change (r : F) * x.1 ∈ rmLatIdeal0 (F := F) ↔ ((r : ℤ) • x).1 ∈ rmLatIdeal0 (F := F)
    simp
  have : Finite (RMThetaIndex P e N) := finite_rmThetaIndex P he hN0
  have : Finite (RMThetaIndex P e N') := finite_rmThetaIndex P he hN'0
  have hN'pos : 0 < N' ^ Module.finrank ℚ F * polDegree P e :=
    mul_pos (pow_pos (Nat.pos_of_ne_zero hN'0) _)
      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
        (polIndexIdeal_ne_bot_of_mem_ne_zero P he.1 he0)))
  have hA_card : Nat.card A = r ^ Module.finrank ℚ F := by
    have hidx := AddSubgroup.index_mul_card mulR.ker
    rw [AddSubgroup.index_eq_card,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective mulR hmulR_surj).toEquiv,
      hmulR_ker, card_rmThetaIndex P he hN0, card_rmThetaIndex P he hN'0] at hidx
    exact mul_left_cancel₀ hN'pos.ne' (by rw [hidx]; simp only [N, N', mul_pow]; ring)
  let incl1 : RMDualIndex1 P e N' →+ RMDualIndex1 P e N :=
    (Submodule.mapQ ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e N'))
      ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e N))
      (Submodule.inclusion (rmDualIdeal_le_of_dvd P e ⟨r, by ring⟩ hN0).2)
      (fun _ hx ↦ hx)).toAddMonoidHom
  have hincl1_inj : Function.Injective incl1 := (injective_iff_map_eq_zero incl1).mpr fun b hb ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    change (Submodule.Quotient.mk ⟨y.1, _⟩ : RMDualIndex1 P e N) = 0 at hb
    rw [Submodule.Quotient.mk_eq_zero] at hb ⊢
    exact hb
  have hincl1_range : incl1.range = B := by
    ext b
    constructor
    · rintro ⟨b', rfl⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b'
      have hdiff : rmDualLift1 P e N (incl1 (Submodule.Quotient.mk y)) - y.1 ∈ rmLatIdeal1 P :=
        (Submodule.Quotient.eq ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e N))).mp
          (Quotient.out_eq _)
      change (r : F) * rmDualLift1 P e N (incl1 (Submodule.Quotient.mk y)) ∈ rmDualIdeal1 e n
      simpa [zsmul_eq_mul, mul_sub] using add_mem
        ((rmDualIdeal1 e n).smul_mem (r : ℤ)
          (rmLatIdeal1_le_rmDualIdeal1 P he.1 he0 hn0 hdiff))
        (rmDualIdeal1_mul_eq he0 hN'0 hn0 (c := (r : F)) (by push_cast [N']; ring) y.2)
    · intro hb
      have hrF : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr0
      exact ⟨Submodule.Quotient.mk ⟨rmDualLift1 P e N b, by
        simpa [inv_mul_cancel_left₀ hrF] using
          rmDualIdeal1_mul_eq he0 hn0 hN'0 (c := (r : F)⁻¹)
            (by push_cast [N']; field_simp [hr0]) hb⟩,
        Quotient.out_eq b⟩
  have hB_card : Nat.card B = N' ^ Module.finrank ℚ F * polDegree P e := by
    let eR : RMDualIndex1 P e N' ≃ incl1.range :=
      Equiv.ofBijective incl1.rangeRestrict
        ⟨fun a b h ↦ hincl1_inj (congrArg Subtype.val h), fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
    rw [← hincl1_range, Nat.card_congr eR.symm]
    have hL := card_rmLevelIndex P he hN'0
    rw [RMLevelIndex, Nat.card_prod, card_rmThetaIndex P he hN'0, sq] at hL
    exact mul_left_cancel₀ hN'pos.ne' hL
  rw [Nat.card_congr eL, Nat.card_prod, hA_card, hB_card]
  simp only [N', mul_pow]
  ring

/-- Index type for the non-redundant RM theta sections: cosets `RMLevelIndex P e (r²n) ⧸ rmLagrangian`. -/
abbrev rmThetaSectionIndex (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n : ℕ} (hn : Odd n) (r : ℕ) : Type :=
  RMLevelIndex P e (r * r * n) ⧸ rmLagrangian P he hn r

/-- Number of non-redundant RM theta sections (`d = (r²n)^g · polDegree P e`). -/
def rmThetaSectionCount (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n : ℕ} (hn : Odd n) (r : ℕ) : ℕ :=
  Nat.card (rmThetaSectionIndex P he hn r)

/-- Exact formula `rmThetaSectionCount P he hn r = (r * r * n) ^ [F : ℚ] * polDegree P e`. -/
theorem rmThetaSectionCount_eq (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) :
    rmThetaSectionCount P he hn r = (r * r * n) ^ Module.finrank ℚ F * polDegree P e := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have : Finite (RMLevelIndex P e (r * r * n)) := finite_rmLevelIndex P he hN0
  let Lg := rmLagrangian P he hn r
  have hLg_pos : 0 < Nat.card Lg := Nat.card_pos
  have hmul : rmThetaSectionCount P he hn r * Nat.card Lg =
      ((r * r * n) ^ Module.finrank ℚ F * polDegree P e) * Nat.card Lg := by
    change Nat.card (RMLevelIndex P e (r * r * n) ⧸ Lg) * Nat.card Lg = _
    rw [← AddSubgroup.index_eq_card, Lg.index_mul_card, card_rmLevelIndex P he hN0,
      card_rmLagrangian_eq P he hn hr, sq]
  exact mul_right_cancel₀ hLg_pos.ne' hmul

/-- **Dimension bound `rm_hd`**: `g + 2 ≤ d` for `2 ≤ g`, `1 < r`, `Odd r`, `Odd n`. -/
theorem rm_hd (hg : 2 ≤ Module.finrank ℚ F)
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) :
    Module.finrank ℚ F + 2 ≤ rmThetaSectionCount P he hn r := by
  rw [rmThetaSectionCount_eq P he hn hr]
  have hr3 : 3 ≤ r := by
    obtain ⟨k, rfl⟩ := hr
    omega
  have hn1 : 1 ≤ n := hn.pos
  have h9 : 9 ≤ r * r * n := by nlinarith
  have hpol1 : 1 ≤ polDegree P e :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
      (polIndexIdeal_ne_bot_of_mem_ne_zero P he.1 (ne_zero_of_isTotallyPositive he.2.1)))
  have hpow : ∀ m : ℕ, 2 ≤ m → m + 2 ≤ 9 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m _ ih =>
      calc m + 1 + 2 ≤ 9 * (m + 2) := by omega
        _ ≤ 9 * 9 ^ m := Nat.mul_le_mul_left 9 ih
        _ = 9 ^ (m + 1) := by ring
  calc Module.finrank ℚ F + 2 ≤ 9 ^ Module.finrank ℚ F := hpow _ hg
    _ ≤ (r * r * n) ^ Module.finrank ℚ F := Nat.pow_le_pow_left h9 _
    _ = (r * r * n) ^ Module.finrank ℚ F * 1 := (mul_one _).symm
    _ ≤ (r * r * n) ^ Module.finrank ℚ F * polDegree P e := Nat.mul_le_mul_left _ hpol1

/-- Chosen equivalence `rmThetaSectionIndex P he hn r ≃ Fin (rmThetaSectionCount P he hn r)`. -/
def rmThetaSectionEquiv (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n : ℕ} (hn : Odd n) (r : ℕ)
    [Finite (RMLevelIndex P e (r * r * n))] :
    rmThetaSectionIndex P he hn r ≃ Fin (rmThetaSectionCount P he hn r) :=
  Finite.equivFinOfCardEq rfl

/-- Chosen coset representative in `RMLevelIndex P e (r * r * n)` for `j : Fin d`. -/
def rmThetaSectionRep (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n : ℕ} (hn : Odd n) (r : ℕ)
    [Finite (RMLevelIndex P e (r * r * n))] :
    Fin (rmThetaSectionCount P he hn r) → RMLevelIndex P e (r * r * n) :=
  fun j ↦ Quotient.out ((rmThetaSectionEquiv P he hn r).symm j)

lemma rmThetaSectionRep_injective (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n : ℕ} (hn : Odd n) (r : ℕ)
    [Finite (RMLevelIndex P e (r * r * n))] :
    Function.Injective (rmThetaSectionRep P he hn r) := by
  intro j₁ j₂ h
  have hq : (QuotientAddGroup.mk (rmThetaSectionRep P he hn r j₁) : rmThetaSectionIndex P he hn r) =
      QuotientAddGroup.mk (rmThetaSectionRep P he hn r j₂) := congrArg QuotientAddGroup.mk h
  have h1 : (QuotientAddGroup.mk (rmThetaSectionRep P he hn r j₁) : rmThetaSectionIndex P he hn r) =
      (rmThetaSectionEquiv P he hn r).symm j₁ := Quotient.out_eq _
  have h2 : (QuotientAddGroup.mk (rmThetaSectionRep P he hn r j₂) : rmThetaSectionIndex P he hn r) =
      (rmThetaSectionEquiv P he hn r).symm j₂ := Quotient.out_eq _
  rw [h1, h2] at hq
  exact (rmThetaSectionEquiv P he hn r).symm.injective hq

lemma rmThetaSectionRep_sub_not_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n : ℕ} (hn : Odd n) (r : ℕ)
    [Finite (RMLevelIndex P e (r * r * n))]
    {j₁ j₂ : Fin (rmThetaSectionCount P he hn r)} (hne : j₁ ≠ j₂) :
    rmThetaSectionRep P he hn r j₁ - rmThetaSectionRep P he hn r j₂ ∉ rmLagrangian P he hn r := by
  intro hmem
  have hmk : (QuotientAddGroup.mk (rmThetaSectionRep P he hn r j₁) :
      rmThetaSectionIndex P he hn r) = QuotientAddGroup.mk (rmThetaSectionRep P he hn r j₂) :=
    (QuotientAddGroup.eq).mpr (by
      simpa [neg_add_eq_sub] using (rmLagrangian P he hn r).neg_mem hmem)
  have h1 : (QuotientAddGroup.mk (rmThetaSectionRep P he hn r j₁) : rmThetaSectionIndex P he hn r) =
      (rmThetaSectionEquiv P he hn r).symm j₁ := Quotient.out_eq _
  have h2 : (QuotientAddGroup.mk (rmThetaSectionRep P he hn r j₂) : rmThetaSectionIndex P he hn r) =
      (rmThetaSectionEquiv P he hn r).symm j₂ := Quotient.out_eq _
  rw [h1, h2] at hmk
  exact hne ((rmThetaSectionEquiv P he hn r).symm.injective hmk)

lemma exists_rmThetaSectionRep_sub_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n : ℕ} (hn : Odd n) (r : ℕ)
    [Finite (RMLevelIndex P e (r * r * n))] (s : RMLevelIndex P e (r * r * n)) :
    ∃ j : Fin (rmThetaSectionCount P he hn r),
      s - rmThetaSectionRep P he hn r j ∈ rmLagrangian P he hn r := by
  let eqv := rmThetaSectionEquiv P he hn r
  refine ⟨eqv (QuotientAddGroup.mk s), ?_⟩
  have hmk : (QuotientAddGroup.mk (rmThetaSectionRep P he hn r (eqv (QuotientAddGroup.mk s))) :
      rmThetaSectionIndex P he hn r) = QuotientAddGroup.mk s := by
    change QuotientAddGroup.mk (Quotient.out (eqv.symm (eqv (QuotientAddGroup.mk s)))) =
      QuotientAddGroup.mk s
    rw [eqv.symm_apply_apply]
    exact Quotient.out_eq' _
  have hmem : -rmThetaSectionRep P he hn r (eqv (QuotientAddGroup.mk s)) + s ∈
      rmLagrangian P he hn r := (QuotientAddGroup.eq).mp hmk
  simpa [neg_add_eq_sub] using hmem

end IndexAndCount

/-- Public version of `ThetaGroup.IsThetaStructure.coordSection_add_of_mem`: for `l ∈ Lg`,
`coordSection hN (t + l) = c t (-l) • coordSection hN t`. -/
lemma isThetaStructure_coordSection_add_of_mem {R : Type} [CommRing R] {H : Type} [AddCommGroup H]
    {A : Over (Spec (CommRingCat.of R))} [AddObj A] {Lg : AddSubgroup H}
    {η : H →+ (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A)}
    {N : LineBundle A.left H} {hN : N.IsLinearSystem} {c : H → AddChar H R}
    (h : IsThetaStructure Lg η hN c) {l : H} (hl : l ∈ Lg) (t : H) :
    coordSection hN (t + l) = c t (-l) • coordSection hN t := by
  obtain ⟨U, -, hU⟩ := h.theta_law 1 t
  have hUt := congrArg (fun x ↦ c t (-l) • U x) (h.coordSection_eq_of_mem l hl)
  simpa [hU, ← AddChar.map_add_eq_mul, smul_smul] using hUt

section GlobalSections

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

/-- The `d` non-redundant global theta sections of `rmThetaSheafOver X f`, obtained by pulling back
the coordinate sections of `X.N_U` at the coset representatives `rmThetaSectionRep`. -/
def rmThetaSections (X : RMConcreteFamily P he hn hr hr1 i ιO C) {S' : Scheme.{0}}
    (f : S' ⟶ X.U_ab.toScheme) :
    Fin (rmThetaSectionCount P he hn r) → Γ((rmThetaSheafOver X f).obj, ⊤) :=
  let p₁ : (rmAbelianSchemeOver X f).toScheme ⟶ X.A_U.left :=
    pullback.fst (rmAbelianScheme X).toOver.hom f
  fun j ↦ (eqToIso (InvertibleSheaf.pullback_obj_obj p₁ (rmThetaInvertibleSheaf X)).symm).hom.app ⊤
    (p₁.pullbackSections (lineBundleToModule X.N_U) ⊤
      (lineBundleCoordSection X.N_U X.embeds.isLinearSystem (rmThetaSectionRep P he hn r j)))

/-- Nonvanishing locus of `rmThetaSections X f j` is `(X.N_U.pull p₁).opens (rep j)`. -/
theorem nonvanishingLocus_rmThetaSections (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' : Scheme.{0}} (f : S' ⟶ X.U_ab.toScheme)
    (j : Fin (rmThetaSectionCount P he hn r)) :
    (rmThetaSheafOver X f).obj.nonvanishingLocus (rmThetaSections X f j) =
      (X.N_U.pull (pullback.fst (rmAbelianScheme X).toOver.hom f)).opens
        (rmThetaSectionRep P he hn r j) := by
  let p₁ : (rmAbelianSchemeOver X f).toScheme ⟶ X.A_U.left :=
    pullback.fst (rmAbelianScheme X).toOver.hom f
  let iso : (Scheme.Modules.pullback p₁).obj (lineBundleToModule X.N_U) ≅
      (rmThetaSheafOver X f).obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj p₁ (rmThetaInvertibleSheaf X)).symm
  have h1 : (rmThetaSheafOver X f).obj.nonvanishingLocus (rmThetaSections X f j) =
      ((Scheme.Modules.pullback p₁).obj (lineBundleToModule X.N_U)).nonvanishingLocus
        (p₁.pullbackSections (lineBundleToModule X.N_U) ⊤
          (lineBundleCoordSection X.N_U X.embeds.isLinearSystem
            (rmThetaSectionRep P he hn r j))) := by
    change (rmThetaSheafOver X f).obj.nonvanishingLocus (iso.hom.app (p₁ ⁻¹ᵁ ⊤) _) = _
    exact Scheme.Modules.nonvanishingLocus_hom_app iso _
  rw [h1, Scheme.Hom.nonvanishingLocus_pullbackSections,
    nonvanishingLocus_lineBundleCoordSection X.N_U X.embeds.isLinearSystem]
  rfl

end GlobalSections

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
