module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.CyclotomicRootCover
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Character Orthogonality and Root-of-Unity Rigidity for `ℓ^s`-Torsion

1. `orderOf_primitivePrimePowRoot` and `zpowersMulEquivZMod`: `orderOf ζ = ℓ^s`.
2. `card_and_sep_monoidHom_zpowers`, `sum_char_eval_eq_zero`, `sum_eval_char_eq_zero`:
   character cardinality, separation, and orthogonality in `R`.
3. `eq_pow_of_pow_eq_one_of_connected`: connected-scheme `ℓ^s`-th root rigidity.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial
open scoped BigOperators

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- If `eval ζ (cyclotomic (ℓ ^ s) R) = 0` in a nontrivial commutative ring `R` with prime `ℓ`
invertible (`s ≥ 1`), then `orderOf ζ = ℓ ^ s`. -/
theorem orderOf_primitivePrimePowRoot {R : Type*} [CommRing R] [Nontrivial R]
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : R)) {s : ℕ} (hs : 1 ≤ s) {ζ : Rˣ}
    (hζ : eval (ζ : R) (cyclotomic (ℓ ^ s) R) = 0) : orderOf ζ = ℓ ^ s := by
  have hℓpos : 0 < ℓ := hℓ.pos
  obtain ⟨hpow, hunit⟩ := primitivePrimePowRoot_props hℓ hℓu hs hζ
  have hζpow : ζ ^ (ℓ ^ s) = 1 := Units.ext (by simpa using hpow)
  have hdvd : orderOf ζ ∣ ℓ ^ s := orderOf_dvd_of_pow_eq_one hζpow
  have hpos : 0 < orderOf ζ := Nat.pos_of_dvd_of_pos hdvd (by positivity)
  have hle : orderOf ζ ≤ ℓ ^ s := Nat.le_of_dvd (by positivity) hdvd
  by_contra hne
  have hu : IsUnit ((ζ : R) ^ orderOf ζ - 1) := hunit (orderOf ζ) hpos (lt_of_le_of_ne hle hne)
  have h0 : (ζ : R) ^ orderOf ζ - 1 = 0 := by
    have h1 := congrArg Units.val (pow_orderOf_eq_one ζ)
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h1
    exact sub_eq_zero.mpr h1
  rw [h0] at hu
  exact not_isUnit_zero hu

/-- Equivalence between `Subgroup.zpowers ζ` and `Multiplicative (ZMod (ℓ ^ s))`. -/
def zpowersMulEquivZMod {R : Type*} [CommRing R] [Nontrivial R]
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : R)) {s : ℕ} (hs : 1 ≤ s) {ζ : Rˣ}
    (hζ : eval (ζ : R) (cyclotomic (ℓ ^ s) R) = 0) :
    Subgroup.zpowers ζ ≃* Multiplicative (ZMod (ℓ ^ s)) := by
  have hℓpos : 0 < ℓ := hℓ.pos
  have hord : orderOf ζ = ℓ ^ s := orderOf_primitivePrimePowRoot hℓ hℓu hs hζ
  have : NeZero (ℓ ^ s) := ⟨by positivity⟩
  let e : Multiplicative (ZMod (ℓ ^ s)) →* Subgroup.zpowers ζ :=
    { toFun := fun a ↦ ⟨ζ ^ (Multiplicative.toAdd a).val, by
        rw [← zpow_natCast]; exact Subgroup.zpow_mem_zpowers ζ _⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext <| by
        change ζ ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
          ζ ^ (Multiplicative.toAdd a).val * ζ ^ (Multiplicative.toAdd b).val
        rw [← pow_add, ZMod.val_add]
        have hm := pow_mod_orderOf ζ ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val)
        rw [hord] at hm
        exact hm }
  have hbij : Function.Bijective e := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · have hval : ζ ^ (Multiplicative.toAdd a).val = ζ ^ (Multiplicative.toAdd b).val :=
        congrArg Subtype.val hab
      have hmod := pow_inj_mod.mp hval
      rw [hord, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
      exact Multiplicative.toAdd.injective (ZMod.val_injective _ hmod)
    · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
      refine ⟨Multiplicative.ofAdd (k : ZMod (ℓ ^ s)), Subtype.ext ?_⟩
      change ζ ^ ((k : ZMod (ℓ ^ s)).val) = ζ ^ k
      rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hord]
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp)
  exact (MulEquiv.ofBijective e hbij).symm

private lemma zpowersMulEquivZMod_symm_val {R : Type*} [CommRing R] [Nontrivial R]
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : R)) {s : ℕ} (hs : 1 ≤ s) {ζ : Rˣ}
    (hζ : eval (ζ : R) (cyclotomic (ℓ ^ s) R) = 0) (a : Multiplicative (ZMod (ℓ ^ s))) :
    (((zpowersMulEquivZMod hℓ hℓu hs hζ).symm a : Rˣ) : R) = (ζ : R) ^ (Multiplicative.toAdd a).val := by
  have h : ((zpowersMulEquivZMod hℓ hℓu hs hζ).symm a : Rˣ) = ζ ^ (Multiplicative.toAdd a).val := rfl
  rw [h, Units.val_pow_eq_pow_val]

/-- For `d ∣ N` with `0 < d` and `0 < N`, `ZMod d →+ ZMod N` has cardinality `d` and separates
nonzero elements of `ZMod d`. -/
private lemma zmod_addMonoidHom_card_and_sep {d N : ℕ} (hd : 0 < d) (hN : 0 < N) (hdvd : d ∣ N) :
    Nat.card (ZMod d →+ ZMod N) = d ∧
      ∀ a : ZMod d, a ≠ 0 → ∃ f : ZMod d →+ ZMod N, f a ≠ 0 := by
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨q, hq⟩ := hdvd
  have hqpos : 0 < q := Nat.pos_of_ne_zero fun h ↦ hN.ne' (by rw [hq, h, mul_zero])
  let embed : ZMod d → (ZMod d →+ ZMod N) := fun c ↦
    ZMod.lift d ⟨AddMonoidHom.mk' (fun k : ℤ ↦ ((k : ZMod N) * (c.val * q : ZMod N)))
      (fun a b ↦ by push_cast; ring), by
      have h0 : (d : ZMod N) * (q : ZMod N) = 0 := by rw [← Nat.cast_mul, ← hq, ZMod.natCast_self]
      change ((d : ℤ) : ZMod N) * ((c.val : ZMod N) * (q : ZMod N)) = 0
      calc ((d : ℤ) : ZMod N) * ((c.val : ZMod N) * (q : ZMod N))
          = (c.val : ZMod N) * ((d : ZMod N) * (q : ZMod N)) := by push_cast; ring
        _ = 0 := by rw [h0, mul_zero]⟩
  have hembed_int (c : ZMod d) (k : ℤ) : embed c (k : ZMod d) = (k : ZMod N) * (c.val * q : ZMod N) := by
    change ZMod.lift d _ (k : ZMod d) = _; rw [ZMod.lift_coe]; rfl
  have hembed_one (c : ZMod d) : embed c 1 = (c.val * q : ZMod N) := by simpa using hembed_int c 1
  have hzmod_ext : ∀ {f g : ZMod d →+ ZMod N}, f 1 = g 1 → f = g := fun {f g} h1 ↦
    AddMonoidHom.ext fun a ↦ by
      have ha : a = a.val • (1 : ZMod d) := by rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rw [ha, map_nsmul, map_nsmul, h1]
  have hbij : Function.Bijective embed := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun f ↦ ?_⟩
    · have h1 := congrArg (fun g : ZMod d →+ ZMod N ↦ g 1) h
      rw [hembed_one, hembed_one, ← Nat.cast_mul, ← Nat.cast_mul] at h1
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
      rw [Nat.ModEq, Nat.mod_eq_of_lt (hq ▸ Nat.mul_lt_mul_of_pos_right (ZMod.val_lt c₁) hqpos),
        Nat.mod_eq_of_lt (hq ▸ Nat.mul_lt_mul_of_pos_right (ZMod.val_lt c₂) hqpos)] at hmod
      exact ZMod.val_injective d (Nat.eq_of_mul_eq_mul_right hqpos hmod)
    · have hdf : d • f 1 = 0 := by rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
      have hdiv : d * q ∣ d * (f 1).val := hq ▸ (ZMod.natCast_eq_zero_iff _ _).mp
        (by simpa [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val] using hdf)
      obtain ⟨k, hk⟩ := (Nat.mul_dvd_mul_iff_left hd).mp hdiv
      have hklt : k < d := Nat.lt_of_mul_lt_mul_right <| by
        rw [← mul_comm q, ← hk]; exact hq ▸ ZMod.val_lt (f 1)
      refine ⟨(k : ZMod d), hzmod_ext ?_⟩
      rw [hembed_one, ZMod.val_natCast_of_lt hklt, ← Nat.cast_mul, mul_comm k q, ← hk, ZMod.natCast_zmod_val]
  refine ⟨(Nat.card_congr (Equiv.ofBijective embed hbij)).symm.trans (by simp), fun a ha ↦ ⟨embed 1, ?_⟩⟩
  have ha1 : a.val ≠ 0 := fun h0 ↦ ha (ZMod.val_injective d (by simpa using h0))
  have halt : a.val * q < N := hq ▸ Nat.mul_lt_mul_of_pos_right (ZMod.val_lt a) hqpos
  have hd1 : d ≠ 1 := fun h1 ↦ ha (by subst h1; exact Subsingleton.elim a 0)
  have hval : embed 1 a = ((a.val * q : ℕ) : ZMod N) := by
    have ha' : a = ((a.val : ℤ) : ZMod d) := by simp
    conv_lhs => rw [ha']
    rw [hembed_int 1 (a.val : ℤ), ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
    simp [Nat.cast_mul]
  rw [hval]
  intro h0
  exact absurd (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero ha1) hqpos)
    ((ZMod.natCast_eq_zero_iff _ _).mp h0)) (not_le_of_gt halt)

/-- For a finite abelian group `G` killed by `ℓ^s` and a primitive `ℓ^s`-th root `ζ` in a nontrivial
commutative ring `R` with prime `ℓ` invertible, `|G →* zpowers ζ| = |G|` and characters separate
points. -/
theorem card_and_sep_monoidHom_zpowers {R : Type*} [CommRing R] [Nontrivial R]
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : R)) {s : ℕ} (hs : 1 ≤ s) {ζ : Rˣ}
    (hζ : eval (ζ : R) (cyclotomic (ℓ ^ s) R) = 0)
    {G : Type*} [CommGroup G] [Finite G] (hexp : ∀ y : G, y ^ (ℓ ^ s) = 1) :
    Nat.card (G →* Subgroup.zpowers ζ) = Nat.card G ∧
      ∀ y : G, y ≠ 1 → ∃ χ : G →* Subgroup.zpowers ζ, χ y ≠ 1 := by
  have hℓpos : 0 < ℓ := hℓ.pos
  let eμ := zpowersMulEquivZMod hℓ hℓu hs hζ
  let eChar : (G →* Subgroup.zpowers ζ) ≃ (Additive G →+ ZMod (ℓ ^ s)) :=
    { toFun := fun χ ↦
        { toFun := fun x ↦ Multiplicative.toAdd (eμ (χ (Additive.toMul x)))
          map_zero' := by simp
          map_add' := fun a b ↦ by
            change Multiplicative.toAdd (eμ (χ (Additive.toMul a * Additive.toMul b))) = _
            rw [map_mul, map_mul, toAdd_mul] }
      invFun := fun f ↦
        { toFun := fun x ↦ eμ.symm (Multiplicative.ofAdd (f (Additive.ofMul x)))
          map_one' := by simp
          map_mul' := fun a b ↦ by
            change eμ.symm (Multiplicative.ofAdd (f (Additive.ofMul a + Additive.ofMul b))) = _
            rw [map_add, ofAdd_add, map_mul] }
      left_inv := fun χ ↦ by ext x; simp
      right_inv := fun f ↦ by ext x; simp }
  classical
  obtain ⟨ι, hfinι, p, hp, e, ⟨eA⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (Additive G)
  let _ : Fintype ι := hfinι
  let d : ι → ℕ := fun i ↦ p i ^ e i
  have hd_pos (i : ι) : 0 < d i := pow_pos (hp i).pos (e i)
  have _ (i : ι) : NeZero (d i) := ⟨(hd_pos i).ne'⟩
  have hdvd (i : ι) : d i ∣ ℓ ^ s := by
    let x : Additive G := eA.symm (DirectSum.of (fun j ↦ ZMod (d j)) i 1)
    have hx : (ℓ ^ s) • x = 0 := hexp (Additive.toMul x)
    have h0 := congrArg (fun u ↦ eA u i) hx
    simp only [map_nsmul, map_zero, DirectSum.zero_apply, x, AddEquiv.apply_symm_apply] at h0
    rw [DirectSum.smul_apply, DirectSum.of_eq_same] at h0
    exact (ZMod.natCast_eq_zero_iff (ℓ ^ s) (d i)).mp (by simpa [nsmul_eq_mul] using h0)
  let eHom : (Additive G →+ ZMod (ℓ ^ s)) ≃ ∀ i : ι, (ZMod (p i ^ e i) →+ ZMod (ℓ ^ s)) :=
    { toFun := fun f i ↦ f.comp (eA.symm.toAddMonoidHom.comp (DirectSum.of (fun j ↦ ZMod (p j ^ e j)) i))
      invFun := fun g ↦ (DirectSum.toAddMonoid g).comp eA.toAddMonoidHom
      left_inv := fun f ↦ AddMonoidHom.ext fun x ↦ by
        have hx := eA.symm_apply_apply x; conv_rhs => rw [← hx]
        dsimp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
        generalize eA x = y
        induction y using DirectSum.induction_on with
        | zero => simp | of i a => simp | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      right_inv := fun g ↦ funext fun i ↦ AddMonoidHom.ext fun a ↦ by simp }
  have hcard : Nat.card (G →* Subgroup.zpowers ζ) = Nat.card G := by
    rw [Nat.card_congr eChar, Nat.card_congr eHom, Nat.card_pi]
    have hGcard : Nat.card G = ∏ i : ι, d i := by
      rw [Nat.card_congr Additive.ofMul, Nat.card_congr eA.toEquiv]
      change Nat.card (Π₀ i : ι, ZMod (d i)) = ∏ i : ι, d i
      rw [Nat.card_congr (DFinsupp.equivFunOnFintype (β := fun i ↦ ZMod (d i))), Nat.card_pi]
      exact Finset.prod_congr rfl fun i _ ↦ by simp
    rw [hGcard]
    exact Finset.prod_congr rfl fun i _ ↦ (zmod_addMonoidHom_card_and_sep (hd_pos i) (by positivity) (hdvd i)).1
  refine ⟨hcard, fun y hy ↦ ?_⟩
  have hne : eA (Additive.ofMul y) ≠ 0 := fun h0 ↦ hy <|
    Additive.ofMul.injective (eA.injective (h0.trans (map_zero eA).symm))
  have hex : ∃ i : ι, eA (Additive.ofMul y) i ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (DFinsupp.ext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  obtain ⟨fi₀, hfi₀⟩ := (zmod_addMonoidHom_card_and_sep (hd_pos i₀) (by positivity) (hdvd i₀)).2 _ hi₀
  let g : ∀ i : ι, (ZMod (p i ^ e i) →+ ZMod (ℓ ^ s)) := fun i ↦ if h : i = i₀ then h ▸ fi₀ else 0
  let f : Additive G →+ ZMod (ℓ ^ s) := eHom.symm g
  refine ⟨eChar.symm f, fun h1 ↦ hfi₀ ?_⟩
  have hf0 : f (Additive.ofMul y) = 0 := by
    have := congrArg (fun u : Subgroup.zpowers ζ ↦ Multiplicative.toAdd (eμ u)) h1
    simpa [eChar] using this
  have hsum : ∀ z : DirectSum ι (fun i ↦ ZMod (p i ^ e i)), DirectSum.toAddMonoid g z = fi₀ (z i₀) :=
    fun z ↦ by
      induction z using DirectSum.induction_on with
      | zero => simp
      | of j a =>
        simp only [DirectSum.toAddMonoid_of]
        by_cases hj : j = i₀
        · subst hj; simp [g]
        · simp only [g, hj, ↓reduceDIte, AddMonoidHom.zero_apply]
          rw [DirectSum.of_eq_of_ne (β := fun i ↦ ZMod (p i ^ e i)) j i₀ a (Ne.symm hj), map_zero]
      | add a b ha hb => simp [ha, hb]
  exact (hsum (eA (Additive.ofMul y))).symm.trans hf0

private lemma isUnit_sub_one_of_ne_one_zpowers {R : Type*} [CommRing R] [Nontrivial R]
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : R)) {s : ℕ} (hs : 1 ≤ s) {ζ : Rˣ}
    (hζ : eval (ζ : R) (cyclotomic (ℓ ^ s) R) = 0) {u : Subgroup.zpowers ζ} (hu : u ≠ 1) :
    IsUnit (((u : Rˣ) : R) - 1) := by
  have hℓpos : 0 < ℓ := hℓ.pos
  have : NeZero (ℓ ^ s) := ⟨by positivity⟩
  let eμ := zpowersMulEquivZMod hℓ hℓu hs hζ
  let k := (Multiplicative.toAdd (eμ u)).val
  have hklt : k < ℓ ^ s := ZMod.val_lt _
  have hkpos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hadd0 : Multiplicative.toAdd (eμ u) = 0 :=
      ZMod.val_injective (ℓ ^ s) (hk0.trans (ZMod.val_zero).symm)
    exact hu (eμ.injective (Multiplicative.toAdd.injective (by rw [map_one, toAdd_one]; exact hadd0)))
  have hval : ((u : Rˣ) : R) = (ζ : R) ^ k := by
    have hsymm := eμ.symm_apply_apply u
    rw [← hsymm]
    exact zpowersMulEquivZMod_symm_val hℓ hℓu hs hζ (eμ u)
  rw [hval]
  exact (primitivePrimePowRoot_props hℓ hℓu hs hζ).2 k hkpos hklt

/-- Character orthogonality (sum over `G`): for `χ ≠ 1`, `∑ y : G, χ y = 0`. -/
theorem sum_char_eval_eq_zero {R : Type*} [CommRing R] [Nontrivial R]
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : R)) {s : ℕ} (hs : 1 ≤ s) {ζ : Rˣ}
    (hζ : eval (ζ : R) (cyclotomic (ℓ ^ s) R) = 0)
    {G : Type*} [CommGroup G] [Fintype G] {χ : G →* Subgroup.zpowers ζ} (hχ : χ ≠ 1) :
    ∑ y : G, ((χ y : Rˣ) : R) = 0 := by
  have hex : ∃ y₀ : G, χ y₀ ≠ 1 := by
    by_contra hall; push Not at hall; exact hχ (MonoidHom.ext hall)
  obtain ⟨y₀, hy₀⟩ := hex
  have hu := isUnit_sub_one_of_ne_one_zpowers hℓ hℓu hs hζ hy₀
  have hmul : (((χ y₀ : Rˣ) : R) - 1) * ∑ y : G, ((χ y : Rˣ) : R) = 0 := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    have hshift : ∑ y : G, ((χ y₀ : Rˣ) : R) * ((χ y : Rˣ) : R) = ∑ y : G, ((χ y : Rˣ) : R) := by
      refine Fintype.sum_equiv (Equiv.mulLeft y₀) _ _ fun y ↦ ?_
      simp [map_mul]
    rw [hshift, sub_self]
  exact hu.mul_right_eq_zero.mp hmul

/-- Character orthogonality (sum over `G^∨`): for `y ≠ 1`, `∑ χ, χ y = 0`. -/
theorem sum_eval_char_eq_zero {R : Type*} [CommRing R] [Nontrivial R]
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : R)) {s : ℕ} (hs : 1 ≤ s) {ζ : Rˣ}
    (hζ : eval (ζ : R) (cyclotomic (ℓ ^ s) R) = 0)
    {G : Type*} [CommGroup G] [Fintype G] (hexp : ∀ y : G, y ^ (ℓ ^ s) = 1)
    [Fintype (G →* Subgroup.zpowers ζ)] {y : G} (hy : y ≠ 1) :
    ∑ χ : G →* Subgroup.zpowers ζ, ((χ y : Rˣ) : R) = 0 := by
  obtain ⟨_, hsep⟩ := card_and_sep_monoidHom_zpowers hℓ hℓu hs hζ hexp
  obtain ⟨χ₀, hχ₀⟩ := hsep y hy
  have hu := isUnit_sub_one_of_ne_one_zpowers hℓ hℓu hs hζ hχ₀
  have hmul : (((χ₀ y : Rˣ) : R) - 1) * ∑ χ : G →* Subgroup.zpowers ζ, ((χ y : Rˣ) : R) = 0 := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    have hshift : ∑ χ : G →* Subgroup.zpowers ζ, ((χ₀ y : Rˣ) : R) * ((χ y : Rˣ) : R) =
        ∑ χ : G →* Subgroup.zpowers ζ, ((χ y : Rˣ) : R) := by
      refine Fintype.sum_equiv (Equiv.mulLeft χ₀) _ _ fun χ ↦ ?_; simp
    rw [hshift, sub_self]
  exact hu.mul_right_eq_zero.mp hmul

/-- **Connected-scheme `ℓ^s`-th root rigidity:** over a connected scheme `X` with prime `ℓ`
invertible and `eval ζ (cyclotomic (ℓ ^ s) _) = 0`, every global section `u : Γ(X, ⊤)` with
`u ^ (ℓ^s) = 1` equals `ζ ^ k` for some `k < ℓ^s`. -/
theorem eq_pow_of_pow_eq_one_of_connected {X : Scheme.{0}} [ConnectedSpace X]
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : Γ(X, ⊤))) {s : ℕ} (hs : 1 ≤ s) {ζ : Γ(X, ⊤)ˣ}
    (hζ : eval (ζ : Γ(X, ⊤)) (cyclotomic (ℓ ^ s) Γ(X, ⊤)) = 0) {u : Γ(X, ⊤)}
    (hu : u ^ (ℓ ^ s) = 1) :
    ∃ k < ℓ ^ s, u = (ζ : Γ(X, ⊤)) ^ k := by
  have hprod : ∏ k ∈ Finset.range (ℓ ^ s), (u - (ζ : Γ(X, ⊤)) ^ k) = 0 := by
    rw [prod_sub_pow_eq_pow_sub_one_cyclotomic (pow_pos hℓ.pos s) hζ, hu, sub_self]
  let D (k : ℕ) : X.Opens := X.basicOpen (u - (ζ : Γ(X, ⊤)) ^ k)
  have hdiff_unit : ∀ j k, j < ℓ ^ s → k < ℓ ^ s → j ≠ k →
      IsUnit ((u - (ζ : Γ(X, ⊤)) ^ j) - (u - (ζ : Γ(X, ⊤)) ^ k)) := fun j k hj hk hjk ↦ by
    rw [show (u - (ζ : Γ(X, ⊤)) ^ j) - (u - (ζ : Γ(X, ⊤)) ^ k) =
      (ζ : Γ(X, ⊤)) ^ k - (ζ : Γ(X, ⊤)) ^ j by ring]
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [show (ζ : Γ(X, ⊤)) ^ k - (ζ : Γ(X, ⊤)) ^ j =
          (ζ : Γ(X, ⊤)) ^ j * ((ζ : Γ(X, ⊤)) ^ (k - j) - 1) by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le]]
      exact (ζ.isUnit.pow j).mul ((primitivePrimePowRoot_props hℓ hℓu hs hζ).2 (k - j) (by omega) (by omega))
    · rw [show (ζ : Γ(X, ⊤)) ^ k - (ζ : Γ(X, ⊤)) ^ j =
          -((ζ : Γ(X, ⊤)) ^ k * ((ζ : Γ(X, ⊤)) ^ (j - k) - 1)) by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hgt.le]; ring]
      exact ((ζ.isUnit.pow k).mul
        ((primitivePrimePowRoot_props hℓ hℓu hs hζ).2 (j - k) (by omega) (by omega))).neg
  have hcov : ∀ j k, j < ℓ ^ s → k < ℓ ^ s → j ≠ k → (D j : Set X) ∪ (D k : Set X) = Set.univ :=
    fun j k hj hk hjk ↦ by
      ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, SetLike.mem_coe]
      by_contra h; push Not at h
      have h1 := (Scheme.mem_basicOpen_top X _ x).not.mp h.1
      have h2' := (Scheme.mem_basicOpen_top X _ x).not.mp h.2
      have hsub : X.presheaf.germ ⊤ x trivial ((u - (ζ : Γ(X, ⊤)) ^ j) - (u - (ζ : Γ(X, ⊤)) ^ k)) ∈
          IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
        rw [map_sub]
        exact Ideal.sub_mem _ ((IsLocalRing.mem_maximalIdeal _).mpr h1)
          ((IsLocalRing.mem_maximalIdeal _).mpr h2')
      exact (IsLocalRing.mem_maximalIdeal _).mp hsub
        ((hdiff_unit j k hj hk hjk).map (X.presheaf.germ ⊤ x trivial).hom)
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have hex : ∃ k < ℓ ^ s, x₀ ∉ (D k : Set X) := by
    by_contra hall; push Not at hall
    have hmem : x₀ ∈ X.basicOpen (∏ k ∈ Finset.range (ℓ ^ s), (u - (ζ : Γ(X, ⊤)) ^ k)) := by
      rw [Scheme.mem_basicOpen_top, map_prod]
      exact Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun k hk ↦
        (Scheme.mem_basicOpen_top X _ x₀).mp (hall k (Finset.mem_range.mp hk))
    rw [hprod, Scheme.basicOpen_zero] at hmem; exact hmem
  obtain ⟨k₀, hk₀, hx₀⟩ := hex
  have hclopen : IsClopen ((D k₀ : Set X)ᶜ) := by
    refine ⟨(D k₀).isOpen.isClosed_compl, ?_⟩
    have heq : (D k₀ : Set X)ᶜ = ⋂ j ∈ (Finset.range (ℓ ^ s)).erase k₀, (D j : Set X) := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_iInter, Finset.mem_erase, Finset.mem_range]
      refine ⟨fun hx j ⟨hne, hj⟩ ↦ (Set.eq_univ_iff_forall.mp (hcov j k₀ hj hk₀ hne) x).resolve_right hx,
        fun hall hx ↦ ?_⟩
      have hmem : x ∈ X.basicOpen (∏ k ∈ Finset.range (ℓ ^ s), (u - (ζ : Γ(X, ⊤)) ^ k)) := by
        rw [Scheme.mem_basicOpen_top, map_prod]
        refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun j hj ↦ ?_
        by_cases hjk : j = k₀
        · subst hjk; exact (Scheme.mem_basicOpen_top X _ x).mp hx
        · exact (Scheme.mem_basicOpen_top X _ x).mp (hall j ⟨hjk, Finset.mem_range.mp hj⟩)
      rw [hprod, Scheme.basicOpen_zero] at hmem; exact hmem
    rw [heq]; exact isOpen_biInter_finset fun j _ ↦ (D j).isOpen
  have huniv : (D k₀ : Set X)ᶜ = Set.univ := hclopen.eq_univ ⟨x₀, hx₀⟩
  have hfac : (u - (ζ : Γ(X, ⊤)) ^ k₀) * ∏ j ∈ (Finset.range (ℓ ^ s)).erase k₀, (u - (ζ : Γ(X, ⊤)) ^ j) = 0 := by
    rw [Finset.mul_prod_erase (Finset.range (ℓ ^ s)) (fun k ↦ u - (ζ : Γ(X, ⊤)) ^ k)
      (Finset.mem_range.mpr hk₀)]; exact hprod
  refine ⟨k₀, hk₀, sub_eq_zero.mp (TopCat.Presheaf.section_ext X.sheaf ⊤ _ 0 fun x _ ↦ ?_)⟩
  have hprod_x : IsUnit (X.presheaf.germ ⊤ x trivial
      (∏ j ∈ (Finset.range (ℓ ^ s)).erase k₀, (u - (ζ : Γ(X, ⊤)) ^ j))) := by
    rw [map_prod]
    refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun j hj ↦ ?_
    obtain ⟨hne, hjlt⟩ := Finset.mem_erase.mp hj
    exact (Scheme.mem_basicOpen_top X _ x).mp <|
      (Set.eq_univ_iff_forall.mp (hcov j k₀ (Finset.mem_range.mp hjlt) hk₀ hne) x).resolve_right
        (Set.eq_univ_iff_forall.mp huniv x)
  have hmul0 : X.presheaf.germ ⊤ x trivial (u - (ζ : Γ(X, ⊤)) ^ k₀) *
      X.presheaf.germ ⊤ x trivial (∏ j ∈ (Finset.range (ℓ ^ s)).erase k₀, (u - (ζ : Γ(X, ⊤)) ^ j)) = 0 := by
    rw [← map_mul, hfac, map_zero]
  exact (hprod_x.mul_left_eq_zero.mp hmul0).trans (map_zero _).symm

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
