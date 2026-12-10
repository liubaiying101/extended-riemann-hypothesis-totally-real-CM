module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.GlobalCyclotomicSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonGlobalSetup
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Enlarged Auxiliary Level `m_aux` Absorbing Prime-to-`p` Cusp Roots of Unity

Enlarges `m_aux` to `enlargedMAux p 𝔫 m_aux₀ := m_aux₀ * (Ideal.absNorm 𝔫.1).ordCompl[p]`
(coprime to `p`), ensuring that `U.S.OUnr` (for `U : S7CommonUnramifiedSetup P p m_aux hpm`)
contains primitive `d`-th roots of unity `ζ ∈ U.S.OUnrˣ` with `IsUnit (d : U.S.OUnr)` and
`IsUnit ((ζ : U.S.OUnr) ^ a - 1)` whenever `¬ d ∣ a` for every `d ∣ (Ideal.absNorm 𝔫.1).ordCompl[p]`
(and indeed every `d ∣ U.G.M_glob * m_aux`).
-/

@[expose] public section

noncomputable section

open NumberField Polynomial
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp

section EnlargedMAuxDef

variable {F : Type} [Field F] [NumberField F]

/-- Prime-to-`p` part of `Ideal.absNorm 𝔫.1`. -/
def primeToPAbsNorm (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : ℕ :=
  Ideal.absNorm 𝔫.1 / p ^ (Ideal.absNorm 𝔫.1).factorization p

theorem absNorm_ne_zero (𝔫 : (Ideal (𝓞 F))⁰) : Ideal.absNorm 𝔫.1 ≠ 0 := by
  intro h0
  exact nonZeroDivisors.ne_zero 𝔫.2 (Ideal.absNorm_eq_zero_iff.mp h0)

theorem primeToPAbsNorm_pos (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    0 < primeToPAbsNorm p 𝔫 :=
  Nat.ordCompl_pos p (absNorm_ne_zero 𝔫)

instance instNeZeroPrimeToPAbsNorm (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    NeZero (primeToPAbsNorm p 𝔫) :=
  ⟨(primeToPAbsNorm_pos p 𝔫).ne'⟩

theorem not_dvd_primeToPAbsNorm (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    ¬ p ∣ primeToPAbsNorm p 𝔫 :=
  Nat.not_dvd_ordCompl (Fact.out : p.Prime) (absNorm_ne_zero 𝔫)

theorem coprime_primeToPAbsNorm (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    Nat.Coprime (primeToPAbsNorm p 𝔫) p :=
  (Nat.coprime_ordCompl (Fact.out : p.Prime) (absNorm_ne_zero 𝔫)).symm

/-- Enlarged auxiliary modulus `m_aux₀ * (Ideal.absNorm 𝔫.1).ordCompl[p]`, absorbing all
prime-to-`p` roots of unity required at prime-to-`p` cusps of `K₁(𝔫)`. -/
def enlargedMAux (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (m_aux₀ : ℕ := 1) : ℕ :=
  m_aux₀ * primeToPAbsNorm p 𝔫

theorem enlargedMAux_pos (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (m_aux₀ : ℕ) [NeZero m_aux₀] :
    0 < enlargedMAux p 𝔫 m_aux₀ :=
  Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne m_aux₀)) (primeToPAbsNorm_pos p 𝔫)

instance instNeZeroEnlargedMAux (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (m_aux₀ : ℕ) [NeZero m_aux₀] :
    NeZero (enlargedMAux p 𝔫 m_aux₀) :=
  ⟨(enlargedMAux_pos p 𝔫 m_aux₀).ne'⟩

theorem not_dvd_enlargedMAux {p : ℕ} [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) {m_aux₀ : ℕ}
    (hpm₀ : ¬ p ∣ m_aux₀) : ¬ p ∣ enlargedMAux p 𝔫 m_aux₀ := by
  intro h
  rcases (Fact.out : p.Prime).dvd_mul.mp h with h1 | h2
  · exact hpm₀ h1
  · exact not_dvd_primeToPAbsNorm p 𝔫 h2

theorem coprime_enlargedMAux {p : ℕ} [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) {m_aux₀ : ℕ}
    (hpm₀ : ¬ p ∣ m_aux₀) : Nat.Coprime (enlargedMAux p 𝔫 m_aux₀) p :=
  ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (not_dvd_enlargedMAux 𝔫 hpm₀)).symm

theorem primeToPAbsNorm_dvd_enlargedMAux (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (m_aux₀ : ℕ) :
    primeToPAbsNorm p 𝔫 ∣ enlargedMAux p 𝔫 m_aux₀ :=
  dvd_mul_left _ _

theorem m_aux₀_dvd_enlargedMAux (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (m_aux₀ : ℕ) :
    m_aux₀ ∣ enlargedMAux p 𝔫 m_aux₀ :=
  dvd_mul_right _ _

end EnlargedMAuxDef

section PrimitiveRootUnits

private lemma prod_X_sub_C_dvd_of_isRoot {K : Type*} [Field K] {ι : Type*}
    (s : Finset ι) (r : ι → K) (hr : Set.InjOn r (s : Set ι)) (f : K[X])
    (hroot : ∀ i ∈ s, f.IsRoot (r i)) :
    (∏ i ∈ s, (X - C (r i))) ∣ f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hta : Set.InjOn r (t : Set ι) := hr.mono (Finset.subset_insert a t)
    obtain ⟨g, hg⟩ := ih hta (fun i hi ↦ hroot i (Finset.mem_insert_of_mem hi))
    have hfa : f.eval (r a) = 0 := hroot a (Finset.mem_insert_self a t)
    rw [hg, Polynomial.eval_mul, Polynomial.eval_prod] at hfa
    have hprod_ne : (∏ i ∈ t, (X - C (r i)).eval (r a)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i hi h0
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at h0
      exact ha (hr (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi) h0 ▸ hi)
    have hga : g.IsRoot (r a) := (mul_eq_zero.mp hfa).resolve_left hprod_ne
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hga
    exact ⟨q, by rw [hg]; ring⟩

/-- Over any integral domain `R`, if `ζ` is a primitive `d`-th root of unity and `(d : R)` is a
unit, then `ζ ^ a - 1` is a unit in `R` whenever `¬ d ∣ a`. -/
theorem isUnit_pow_sub_one_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} {d : ℕ} (hζ : IsPrimitiveRoot ζ d) (hd_unit : IsUnit (d : R))
    {a : ℕ} (ha : ¬ d ∣ a) : IsUnit (ζ ^ a - 1) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hd_unit
    exact not_isUnit_zero hd_unit
  have hr_ne : a % d ≠ 0 := fun h0 ↦ ha (Nat.dvd_of_mod_eq_zero h0)
  have hr_mem : a % d ∈ Finset.Ico 1 d :=
    Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hr_ne, Nat.mod_lt a hd_pos⟩
  have hpow_mod : ζ ^ a = ζ ^ (a % d) := by
    conv_lhs => rw [← Nat.div_add_mod a d]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  rw [hpow_mod]
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι : Function.Injective ι := IsFractionRing.injective R K
  let f : R[X] := ∑ j ∈ Finset.range d, X ^ j
  let g : R[X] := ∏ j ∈ Finset.Ico 1 d, (X - C (ζ ^ j))
  have hf_eq_g : f = g := by
    apply Polynomial.map_injective ι hι
    let fK := f.map ι
    let gK := g.map ι
    have hgK_eq : gK = ∏ j ∈ Finset.Ico 1 d, (X - C (ι (ζ ^ j))) := by
      simp [gK, g, Polynomial.map_prod]
    have hζK : IsPrimitiveRoot (ι ζ) d := hζ.map_of_injective hι
    have hinj : Set.InjOn (fun j : ℕ ↦ ι (ζ ^ j)) (Finset.Ico 1 d : Set ℕ) := by
      intro i hi j hj hij
      dsimp only at hij
      rw [map_pow, map_pow] at hij
      exact hζK.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)) hij
    have hroots : ∀ j ∈ Finset.Ico 1 d, fK.IsRoot (ι (ζ ^ j)) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjd : j < d := (Finset.mem_Ico.mp hj).2
      have hne1 : ι (ζ ^ j) ≠ 1 := by
        rw [map_pow]
        intro h1
        have hdvd := hζK.dvd_of_pow_eq_one j h1
        exact absurd (Nat.le_of_dvd (by omega) hdvd) (not_le_of_gt hjd)
      have hmul : (ι (ζ ^ j) - 1) * fK.eval (ι (ζ ^ j)) = 0 := by
        have hgeom : (X - 1 : K[X]) * fK = X ^ d - 1 := by
          have : fK = ∑ i ∈ Finset.range d, (X : K[X]) ^ i := by
            simp [fK, f, Polynomial.map_sum]
          rw [this, mul_comm]
          exact geom_sum_mul (X : K[X]) d
        have he := congrArg (Polynomial.eval (ι (ζ ^ j))) hgeom
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_one, Polynomial.eval_pow] at he
        rw [he, map_pow, ← pow_mul, mul_comm j d, pow_mul, hζK.pow_eq_one, one_pow, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)
    have hdvd : gK ∣ fK := hgK_eq ▸ prod_X_sub_C_dvd_of_isRoot _ _ hinj fK hroots
    have hgK_monic : gK.Monic := by
      rw [hgK_eq]
      exact Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
    have hfK_eq : fK = ∑ i ∈ Finset.range d, (X : K[X]) ^ i := by
      simp [fK, f, Polynomial.map_sum]
    have hfK_split : fK = (X : K[X]) ^ (d - 1) + ∑ x ∈ Finset.range (d - 1), (X : K[X]) ^ x := by
      rw [hfK_eq]
      conv_lhs => rw [← Nat.sub_add_cancel hd_pos]
      rw [Finset.sum_range_succ, add_comm]
    have hfK_monic : fK.Monic := by
      rw [hfK_split]
      refine (Polynomial.monic_X_pow (d - 1)).add_of_left ?_
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Polynomial.degree_X_pow, Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro i hi
      rw [Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)
    have hfK_deg : fK.natDegree = d - 1 := by
      rw [hfK_split]
      by_cases h0 : d - 1 = 0
      · simp [h0]
      · have hlt : (∑ x ∈ Finset.range (d - 1), (X : K[X]) ^ x).natDegree <
            ((X : K[X]) ^ (d - 1)).natDegree := by
          rw [Polynomial.natDegree_X_pow]
          refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
          rw [Finset.fold_max_lt]
          exact ⟨Nat.pos_of_ne_zero h0, fun i hi ↦ by
            dsimp only [Function.comp_apply]
            rw [Polynomial.natDegree_X_pow]
            exact Finset.mem_range.mp hi⟩
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hgK_deg : gK.natDegree = d - 1 := by
      rw [hgK_eq, Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _,
        Finset.sum_congr rfl fun j _ ↦ Polynomial.natDegree_X_sub_C (ι (ζ ^ j))]
      simp
    obtain ⟨q, hq⟩ := hdvd
    have hq_monic : q.Monic := by
      have h1 : (gK * q).leadingCoeff = 1 := hq ▸ hfK_monic.leadingCoeff
      rw [Polynomial.leadingCoeff_mul, hgK_monic.leadingCoeff, one_mul] at h1
      exact h1
    have hq_deg : q.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul hgK_monic.ne_zero hq_monic.ne_zero, hfK_deg, hgK_deg] at h1
      omega
    have hq_one : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
    change fK = gK
    rw [hq, hq_one, mul_one]
  have heval : (d : R) = ∏ j ∈ Finset.Ico 1 d, (1 - ζ ^ j) := by
    have h := congrArg (Polynomial.evalRingHom (1 : R)) hf_eq_g
    simp only [f, g, map_sum, map_prod, map_sub, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, Polynomial.eval_C, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at h
    exact h
  have hunit_sub : IsUnit (1 - ζ ^ (a % d)) :=
    isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun j ↦ 1 - ζ ^ j) hr_mem) (heval ▸ hd_unit)
  simpa [neg_sub] using hunit_sub.neg

/-- `ℤ`-exponent version of `isUnit_pow_sub_one_of_isPrimitiveRoot`. -/
theorem isUnit_zpow_sub_one_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R]
    {ζ : Rˣ} {d : ℕ} (hζ : IsPrimitiveRoot (ζ : R) d) (hd_unit : IsUnit (d : R))
    {a : ℤ} (ha : ¬ (d : ℤ) ∣ a) : IsUnit (((ζ ^ a : Rˣ) : R) - 1) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hd_unit
    exact not_isUnit_zero hd_unit
  have hdZ_pos : (0 : ℤ) < d := Int.natCast_pos.mpr hd_pos
  let r : ℕ := (a % (d : ℤ)).toNat
  have hr_eq : (r : ℤ) = a % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hdZ_pos.ne')
  have hzpow : ζ ^ a = ζ ^ r := by
    have h1 : ζ ^ d = 1 := Units.ext (by simpa using hζ.pow_eq_one)
    conv_lhs => rw [← Int.emod_add_mul_ediv a (d : ℤ)]
    rw [zpow_add, zpow_mul, zpow_natCast, h1, one_zpow, mul_one, ← hr_eq, zpow_natCast]
  have hndvd : ¬ d ∣ r := by
    intro hdvd
    have hZ : (d : ℤ) ∣ (r : ℤ) := Int.ofNat_dvd.mpr hdvd
    rw [hr_eq] at hZ
    have ha_eq : a = a % (d : ℤ) + (d : ℤ) * (a / (d : ℤ)) := (Int.emod_add_mul_ediv a (d : ℤ)).symm
    exact ha (ha_eq ▸ dvd_add hZ (dvd_mul_right _ _))
  rw [hzpow, Units.val_pow_eq_pow_val]
  exact isUnit_pow_sub_one_of_isPrimitiveRoot hζ hd_unit hndvd

/-- Any divisor `d ∣ N` yields a primitive `d`-th root of unity in `(CycAway N D)ˣ`. -/
theorem exists_primitiveRoot_cycAway_of_dvd {N D d : ℕ} [NeZero N] [NeZero D] (hd : d ∣ N) :
    ∃ ζ : (CycAway N D)ˣ,
      IsPrimitiveRoot (ζ : CycAway N D) d ∧
      ∀ (S : Type*) [CommRing S] [Nontrivial S] (φ : CycAway N D →+* S),
        Function.Injective φ → IsPrimitiveRoot (φ ζ) d := by
  obtain ⟨q, hq⟩ := hd
  have hq' : q * d = N := by rw [mul_comm, ← hq]
  have hd_ne : d ≠ 0 := fun h0 ↦ NeZero.ne N (by rw [hq, h0, zero_mul])
  have hq_ne : q ≠ 0 := fun h0 ↦ NeZero.ne N (by rw [hq, h0, mul_zero])
  have : NeZero d := ⟨hd_ne⟩
  have : NeZero q := ⟨hq_ne⟩
  subst hq'
  exact exists_primitiveRoot_cycAway q d D

end PrimitiveRootUnits

section CommonUnramifiedRoots

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Every divisor `d ∣ U.G.M_glob * m_aux` becomes a unit in `U.S.OUnr`. -/
theorem isUnit_natCast_OUnr_of_dvd {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux} (U : S7CommonUnramifiedSetup P p m_aux hpm)
    {d : ℕ} (hd : d ∣ U.G.M_glob * m_aux) : IsUnit (d : U.S.OUnr) := by
  have h1 : IsUnit (d : U.G.OGlob) :=
    isUnit_natCast_cycAway_of_dvd (U.G.M_glob * m_aux) (U.G.M_glob * m_aux) d hd
  simpa only [map_natCast] using h1.map U.S.toUnr

/-- Every divisor `d ∣ U.G.M_glob * m_aux` yields a primitive `d`-th root of unity in `U.S.OUnrˣ`,
with `IsUnit ((ζ : U.S.OUnr) ^ a - 1)` for all `¬ d ∣ a` (and hence in every `U.S.OUnr`-algebra
`A`, including char `p` residue fields). -/
theorem exists_primitiveRoot_OUnr_of_dvd {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux} (U : S7CommonUnramifiedSetup P p m_aux hpm)
    {d : ℕ} (hd : d ∣ U.G.M_glob * m_aux) :
    ∃ ζ : U.S.OUnrˣ,
      IsPrimitiveRoot (ζ : U.S.OUnr) d ∧
      (∀ (a : ℕ), ¬ d ∣ a → IsUnit ((ζ : U.S.OUnr) ^ a - 1)) ∧
      (∀ (a : ℤ), ¬ (d : ℤ) ∣ a → IsUnit (((ζ ^ a : U.S.OUnrˣ) : U.S.OUnr) - 1)) := by
  obtain ⟨ζ₀, -, hprim_inj⟩ := exists_primitiveRoot_cycAway_of_dvd (D := U.G.M_glob * m_aux) hd
  let ζ : U.S.OUnrˣ := Units.map U.S.toUnr.toMonoidHom ζ₀
  have hprim : IsPrimitiveRoot (ζ : U.S.OUnr) d := hprim_inj U.S.OUnr U.S.toUnr U.S.toUnr_injective
  have hd_u : IsUnit (d : U.S.OUnr) := isUnit_natCast_OUnr_of_dvd U hd
  exact ⟨ζ, hprim,
    fun _ ha ↦ isUnit_pow_sub_one_of_isPrimitiveRoot hprim hd_u ha,
    fun _ ha ↦ isUnit_zpow_sub_one_of_isPrimitiveRoot hprim hd_u ha⟩

/-- Specialization to `m_aux = enlargedMAux p 𝔫 m_aux₀`: every divisor `d` of
`(Ideal.absNorm 𝔫.1).ordCompl[p]` has a primitive `d`-th root of unity in `U.S.OUnrˣ` with
`IsUnit (ζ^a - 1)` whenever `¬ d ∣ a` (discharging `hχ_sep` at prime-to-`p` cusps of `K₁(𝔫)`). -/
theorem exists_primitiveRoot_OUnr_of_dvd_primeToPAbsNorm
    {P : PolarizationData F} {p : ℕ} [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    {m_aux₀ : ℕ} [NeZero m_aux₀] {hpm₀ : ¬ p ∣ m_aux₀}
    (U : S7CommonUnramifiedSetup P p (enlargedMAux p 𝔫 m_aux₀) (not_dvd_enlargedMAux 𝔫 hpm₀))
    {d : ℕ} (hd : d ∣ primeToPAbsNorm p 𝔫) :
    ∃ ζ : U.S.OUnrˣ,
      IsPrimitiveRoot (ζ : U.S.OUnr) d ∧
      IsUnit (d : U.S.OUnr) ∧
      (∀ (a : ℕ), ¬ d ∣ a → IsUnit ((ζ : U.S.OUnr) ^ a - 1)) ∧
      (∀ (a : ℤ), ¬ (d : ℤ) ∣ a → IsUnit (((ζ ^ a : U.S.OUnrˣ) : U.S.OUnr) - 1)) := by
  have hd_all : d ∣ U.G.M_glob * enlargedMAux p 𝔫 m_aux₀ :=
    hd.trans ((primeToPAbsNorm_dvd_enlargedMAux p 𝔫 m_aux₀).trans (dvd_mul_left _ _))
  obtain ⟨ζ, hprim, hnat, hz⟩ := exists_primitiveRoot_OUnr_of_dvd U hd_all
  exact ⟨ζ, hprim, isUnit_natCast_OUnr_of_dvd U hd_all, hnat, hz⟩

/-- Unconditional `S7CommonUnramifiedSetup` with enlarged `m_aux = enlargedMAux p 𝔫 m_aux₀`. -/
def mkS7EnlargedUnramifiedSetup (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (m_aux₀ : ℕ := 1) [NeZero m_aux₀] (hpm₀ : ¬ p ∣ m_aux₀) :
    S7CommonUnramifiedSetup P p (enlargedMAux p 𝔫 m_aux₀) (not_dvd_enlargedMAux 𝔫 hpm₀) :=
  mkS7CommonUnramifiedSetup P p (enlargedMAux p 𝔫 m_aux₀) (not_dvd_enlargedMAux 𝔫 hpm₀)

end CommonUnramifiedRoots

end Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
