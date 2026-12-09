module

public import Lib.BrumerStark.Statement.DyadicTarget
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport

/-!
# Helper part 2 for `Cor72CocycleDescent`
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative Matrix

namespace Lib.BrumerStark.DyadicRibet

namespace Cor72CocycleDescentHelper

section DescentTheorems

lemma odd_orderOf_of_wild_inertia {F H L : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H] {D : DyadicData F H}
    [Field L] [NumberField L] [Algebra F L] [Algebra H L] [IsScalarTower F H L]
    {v : HeightOneSpectrum (𝓞 F)} (hvT : v ∈ D.T)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] (τ : L ≃ₐ[H] L)
    (hτ : ∀ y : 𝓞 L, RingOfIntegers.mapRingEquiv τ.toRingEquiv y - y ∈ Q ^ 2) :
    ¬ 2 ∣ orderOf τ := by
  intro hdvd
  have _ : Finite (L ≃ₐ[H] L) := inferInstance
  have hord_pos : 0 < orderOf τ := orderOf_pos τ
  let σ : L ≃ₐ[H] L := τ ^ (orderOf τ / 2)
  have hσ2 : σ ^ 2 = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hdvd, pow_orderOf_eq_one]
  have hσ_ne : σ ≠ 1 := by
    have hlt : orderOf τ / 2 < orderOf τ := Nat.div_lt_self hord_pos (by norm_num)
    have hpos : 0 < orderOf τ / 2 := Nat.div_pos (Nat.le_of_dvd hord_pos hdvd) (by norm_num)
    exact pow_ne_one_of_lt_orderOf hpos.ne' hlt
  have hτ_pow : ∀ k : ℕ, ∀ y : 𝓞 L,
      RingOfIntegers.mapRingEquiv (τ ^ k).toRingEquiv y - y ∈ Q ^ 2 := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      have h1 : RingOfIntegers.mapRingEquiv (τ ^ (k + 1)).toRingEquiv y - y =
          RingOfIntegers.mapRingEquiv τ.toRingEquiv
            (RingOfIntegers.mapRingEquiv (τ ^ k).toRingEquiv y - y) +
            (RingOfIntegers.mapRingEquiv τ.toRingEquiv y - y) := by
        rw [pow_succ']; ext1
        change ((τ * τ ^ k) (y : L)) - (y : L) =
          τ (((τ ^ k) (y : L)) - (y : L)) + (τ (y : L) - (y : L))
        simp [AlgEquiv.mul_apply, sub_add_sub_cancel]
      have hQmap : Ideal.map (RingOfIntegers.mapRingEquiv τ.toRingEquiv).toRingHom Q ≤ Q := by
        rw [Ideal.map_le_iff_le_comap]; intro x hx
        rw [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          ← sub_add_cancel (RingOfIntegers.mapRingEquiv τ.toRingEquiv x) x]
        exact Ideal.add_mem Q (Ideal.pow_le_self (by norm_num) (hτ x)) hx
      have hQ2 : ∀ n : ℕ, RingOfIntegers.mapRingEquiv τ.toRingEquiv
          (RingOfIntegers.mapRingEquiv (τ ^ k).toRingEquiv y - y) ∈ Q ^ 2 := fun _ ↦ by
        have hmp : ∀ n : ℕ, Ideal.map (RingOfIntegers.mapRingEquiv τ.toRingEquiv).toRingHom (Q ^ n) ≤ Q ^ n := by
          intro n; induction n with
          | zero => simp
          | succ n ihn => rw [pow_succ, Ideal.map_mul]; exact Ideal.mul_mono ihn hQmap
        exact hmp 2 (Ideal.mem_map_of_mem _ (ih y))
      rw [h1]
      exact Ideal.add_mem (Q ^ 2) (hQ2 2) (hτ y)
  have hσ_wild : ∀ y : 𝓞 L, RingOfIntegers.mapRingEquiv σ.toRingEquiv y - y ∈ Q ^ 2 := hτ_pow _
  have h2_nmem : (2 : 𝓞 L) ∉ Q := fun h2Q ↦ by
    have hover : v.asIdeal = Q.under (𝓞 F) := Ideal.LiesOver.over
    have h2F : (2 : 𝓞 F) ∈ v.asIdeal := by
      rw [hover, Ideal.mem_comap, map_ofNat]; exact h2Q
    exact Finset.disjoint_left.mp D.hST (D.hS_all v h2F) hvT
  let Q_fp : HeightOneSpectrum (𝓞 L) := ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  obtain ⟨π, hπ⟩ := Q_fp.intValuation_exists_uniformizer
  let σe := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hσe_inv : ∀ y : 𝓞 L, σe (σe y) = y := fun y ↦ by
    apply Subtype.ext
    change ((σ * σ) (y : L)) = (y : L)
    rw [← sq, hσ2]; rfl
  let c : 𝓞 L := σe π - π
  let π₀ : 𝓞 L := 2 * π + c
  have hσ_π₀ : σe π₀ = π₀ := by
    simp only [π₀, c, map_add, map_mul, map_ofNat, map_sub, hσe_inv]; ring
  have hval_2 : Q_fp.intValuation 2 = 1 := Q_fp.intValuation_eq_one_iff.mpr h2_nmem
  have hval_c : Q_fp.intValuation c < Q_fp.intValuation (2 * π) := by
    rw [map_mul, hval_2, one_mul, hπ]
    calc Q_fp.intValuation c ≤ WithZero.exp (-2 : ℤ) :=
          (Q_fp.intValuation_le_pow_iff_mem c 2).mpr (hσ_wild π)
      _ < WithZero.exp (-1 : ℤ) := WithZero.exp_lt_exp.mpr (by norm_num)
  have hval_π₀ : Q_fp.intValuation π₀ = WithZero.exp (-1 : ℤ) := by
    rw [show π₀ = 2 * π + c from rfl, Valuation.map_add_of_distinct_val _ hval_c.ne',
      max_eq_left hval_c.le, map_mul, hval_2, one_mul, hπ]
  have hy_ex : ∃ y : 𝓞 L, σe y ≠ y := by
    by_contra hall; push Not at hall; apply hσ_ne; ext x
    obtain ⟨n, d, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x
    have hn : (σe n : L) = (n : L) := congrArg Subtype.val (hall n)
    have hd_val : (σe d : L) = (d : L) := congrArg Subtype.val (hall d)
    rw [map_div₀]; change (σe n : L) / (σe d : L) = (n : L) / (d : L); rw [hn, hd_val]
  obtain ⟨y, hy⟩ := hy_ex
  let z : 𝓞 L := σe y - y
  have hz_ne : z ≠ 0 := sub_ne_zero.mpr hy
  have hσ_z : σe z = -z := by simp only [z, map_sub, hσe_inv]; ring
  let k : ℕ := multiplicity Q_fp.asIdeal (Ideal.span {z})
  have hval_z : Q_fp.intValuation z = WithZero.exp (-(k : ℤ)) :=
    Q_fp.intValuation_eq_exp_neg_multiplicity hz_ne
  let u : L := (z : L) / (π₀ : L) ^ k
  have hval_u : Q_fp.valuation L u = 1 := by
    change Q_fp.valuation L ((z : L) / (π₀ : L) ^ k) = 1
    rw [map_div₀, map_pow, Q_fp.valuation_of_algebraMap, Q_fp.valuation_of_algebraMap,
      hval_z, hval_π₀, ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, mul_one, div_self]
    exact WithZero.coe_ne_zero
  obtain ⟨a, b, hbu⟩ := Q_fp.exists_primeCompl_mul_eq_of_integer u hval_u.le
  have hb_nmem : (b : 𝓞 L) ∉ Q := b.2
  have hσb_nmem : σe b ∉ Q := fun hmem ↦ hb_nmem (by
    rw [← sub_sub_cancel (σe b) b]
    exact Q.sub_mem hmem (Ideal.pow_le_self (by norm_num) (hσ_wild b)))
  have hσu : σ u = -u := by
    change σ ((z : L) / (π₀ : L) ^ k) = -((z : L) / (π₀ : L) ^ k)
    rw [map_div₀, map_pow]
    change (σe z : L) / (σe π₀ : L) ^ k = -((z : L) / (π₀ : L) ^ k)
    rw [hσ_z, hσ_π₀, show ((-z : 𝓞 L) : L) = -(z : L) from rfl, neg_div]
  have hLHS : (σ u - u) * (algebraMap (𝓞 L) L b) * (algebraMap (𝓞 L) L (σe b)) =
      algebraMap (𝓞 L) L (b * σe a - a * σe b) := by
    have hσbu : σ u * algebraMap (𝓞 L) L (σe b) = algebraMap (𝓞 L) L (σe a) := by
      have h1 := congrArg σ hbu
      rw [map_mul] at h1; exact h1
    calc (σ u - u) * algebraMap (𝓞 L) L b * algebraMap (𝓞 L) L (σe b)
        = algebraMap (𝓞 L) L b * (σ u * algebraMap (𝓞 L) L (σe b)) -
            algebraMap (𝓞 L) L (σe b) * (u * algebraMap (𝓞 L) L b) := by ring
      _ = algebraMap (𝓞 L) L (b * σe a - a * σe b) := by
        rw [hσbu, hbu]; push_cast; ring
  have hlt : Q_fp.valuation L ((σ u - u) * algebraMap (𝓞 L) L b * algebraMap (𝓞 L) L (σe b)) < 1 := by
    rw [hLHS, Q_fp.valuation_of_algebraMap, Q_fp.intValuation_lt_one_iff_mem]
    rw [show b * σe a - a * σe b = (b : 𝓞 L) * (σe a - a) - a * (σe b - b) by ring]
    exact Q.sub_mem (Q.mul_mem_left _ (Ideal.pow_le_self (by norm_num) (hσ_wild a)))
      (Q.mul_mem_left _ (Ideal.pow_le_self (by norm_num) (hσ_wild b)))
  have heq1 : Q_fp.valuation L ((σ u - u) * algebraMap (𝓞 L) L b * algebraMap (𝓞 L) L (σe b)) = 1 := by
    rw [hσu, show (-u - u) = -(2 : L) * u by ring, map_mul, map_mul, map_mul, Valuation.map_neg,
      show (2 : L) = algebraMap (𝓞 L) L 2 by rfl, Q_fp.valuation_of_algebraMap,
      Q_fp.valuation_of_algebraMap, Q_fp.valuation_of_algebraMap, hval_2, hval_u,
      Q_fp.intValuation_eq_one_iff.mpr hb_nmem, Q_fp.intValuation_eq_one_iff.mpr hσb_nmem]
    simp
  exact lt_irrefl 1 (heq1 ▸ hlt)

end DescentTheorems

end Cor72CocycleDescentHelper

end Lib.BrumerStark.DyadicRibet
