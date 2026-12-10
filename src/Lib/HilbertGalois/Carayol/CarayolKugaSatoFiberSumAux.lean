module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.GroupTheory.Index
import Lib.HilbertGalois.Carayol.CarayolSimilComplexCoinc
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Abstract Fiber-Grouped Woods Hole Coincidence Count (`CarayolKugaSatoFiberSumAux`)

Pure group-theoretic core of the local fixed-point contribution `h_fiber_sum` of
`CarayolFiberCoincidencePkgE` on a deep-level Galois cover `W' → Y` of a Kuga–Sato variety:

* `carayolAbstractHeckeWeight`: the Hecke weight `x ↦ ∑ q, [x * h q ∈ K'] β q` of a finitely
  supported kernel `(β, h)` (abstract form of `gPrimeHeckeWeight`).
* `carayol_fiberSum_of_orbit_parametrization`: if complex points of `W'` are parametrized by moduli
  triples `(z, g, m)` modulo `Γ`, the deep level `N ≤ K'` and period lattices `Λ g z`, then the
  `β`-weighted number of coincidence points lying over one elliptic orbit `(c₀, o, z₀)` equals
  `[K' : N] * (∏ i, [Λ : (1 - A i)⁻¹ Λ]) * weight (c₀⁻¹ * ι o * c₀)`.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace Lib.HilbertGalois.Carayol

section FiberSumAux

variable {Γ G X V W Q : Type*} [Group Γ] [Group G] [AddCommGroup V] {ν : ℕ}

/-- Abstract Hecke weight `x ↦ ∑ q ∈ β.support, [x * h q ∈ K'] β q` of a finitely supported
kernel `(β, h)` on a group `G` relative to a level subgroup `K'`. -/
def carayolAbstractHeckeWeight (K' : Subgroup G) (h : Q → G) (β : Q →₀ ℂ) (x : G) : ℂ :=
  ∑ q ∈ β.support, if x * h q ∈ K' then β q else 0

/-- Coincidence points of class `(c₀, o, z₀)`: pairs `(q, y)` with `y = pt (z₀, c₀ * κ, m)` for
some `κ ∈ K'` with `c₀⁻¹ * ι o * c₀ * κ * h q ∈ K'` and marked vectors `m` fixed by `A` modulo
the period lattice `Λ c₀ z₀`. -/
def carayolOrbitClassSet (ι : Γ →* G) (K' : Subgroup G) (Λ : G → X → AddSubgroup V)
    (pt : X × G × (Fin ν → V) → W) (h : Q → G) (β : Q →₀ ℂ) (c₀ : G) (o : Γ) (z₀ : X)
    (A : Fin ν → V →+ V) : Set (Σ _ : β.support, W) :=
  {y | ∃ κ ∈ K', ∃ m : Fin ν → V, y.2 = pt (z₀, c₀ * κ, m) ∧
    c₀⁻¹ * ι o * c₀ * κ * h y.1 ∈ K' ∧ ∀ i, m i - A i (m i) ∈ Λ c₀ z₀}

/-- Coset representatives of `K' ⧸ N` differ from any lift by an element of `N`. -/
private lemma inv_mul_out_mem {K' N : Subgroup G} (κ : G) (hκ : κ ∈ K') :
    κ⁻¹ * ((QuotientGroup.mk ⟨κ, hκ⟩ : K' ⧸ N.subgroupOf K').out : K').1 ∈ N := by
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf K') (⟨κ, hκ⟩ : K')
  have hval : ((QuotientGroup.mk ⟨κ, hκ⟩ : K' ⧸ N.subgroupOf K').out : K').1 = κ * n.1.1 :=
    congrArg Subtype.val hn
  rw [hval, inv_mul_cancel_left]
  exact Subgroup.mem_subgroupOf.mp n.2

/-- **Abstract fiber-grouped coincidence count.** Complex points of a deep-level cover are
`pt (z, g, m)` with `pt a = pt b` iff `a, b` differ by `γ ∈ Γ`, `n ∈ N` and the lattice `Λ`.
For an orbit datum `(c₀, o, z₀)` on which the level stabilizer acts freely, the `β`-weighted
count of `carayolOrbitClassSet` is `[K' : N] * ∏ i, relIndex * weight (c₀⁻¹ * ι o * c₀)`. -/
theorem carayol_fiberSum_of_orbit_parametrization
    (ι : Γ →* G) (act : Γ → X → X) (hact1 : ∀ z, act 1 z = z)
    (K' N : Subgroup G) (hNK : N ≤ K') [Finite (K' ⧸ N.subgroupOf K')]
    (Λ : G → X → AddSubgroup V) (ρ : Γ → X → V →+ V)
    (pt : X × G × (Fin ν → V) → W)
    (hpt : ∀ a b : X × G × (Fin ν → V), pt a = pt b ↔
      ∃ (γ : Γ) (n : G), n ∈ N ∧ act γ a.1 = b.1 ∧ ι γ * a.2.1 * n = b.2.1 ∧
        ∀ i, b.2.2 i - ρ γ a.1 (a.2.2 i) ∈ Λ b.2.1 b.1)
    (hρ1 : ∀ z v, ρ 1 z v = v)
    (hΛK : ∀ g z, ∀ k ∈ K', Λ (g * k) z = Λ g z)
    (h : Q → G) (β : Q →₀ ℂ)
    (hdeep : ∀ q ∈ β.support, ∀ n ∈ N, (h q)⁻¹ * n * h q ∈ K')
    (hW : ∀ x, ∀ k ∈ K',
      carayolAbstractHeckeWeight K' h β (x * k) = carayolAbstractHeckeWeight K' h β x)
    (c₀ : G) (o : Γ) (z₀ : X) (A : Fin ν → V →+ V)
    (hA : ∀ i, Λ c₀ z₀ ≤ (Λ c₀ z₀).comap (A i))
    (hfree : ∀ γ : Γ, c₀⁻¹ * ι γ * c₀ ∈ K' → act γ z₀ = z₀ → γ = 1)
    (hfix : (∏ i, (Λ c₀ z₀).relIndex ((Λ c₀ z₀).comap (AddMonoidHom.id V - A i))) ≠ 0) :
    ∑ᶠ y ∈ carayolOrbitClassSet ι K' Λ pt h β c₀ o z₀ A, β y.1 =
      (Nat.card (K' ⧸ N.subgroupOf K') : ℂ) *
        ((∏ i, (Λ c₀ z₀).relIndex ((Λ c₀ z₀).comap (AddMonoidHom.id V - A i)) : ℕ) : ℂ) *
        carayolAbstractHeckeWeight K' h β (c₀⁻¹ * ι o * c₀) := by
  set Λ₀ : AddSubgroup V := Λ c₀ z₀ with hΛ₀
  let Fix := {x : Fin ν → V ⧸ Λ₀ // ∀ i, QuotientAddGroup.map Λ₀ Λ₀ (A i) (hA i) (x i) = x i}
  have hcardFix : Nat.card Fix = ∏ i, Λ₀.relIndex (Λ₀.comap (AddMonoidHom.id V - A i)) :=
    carayol_pi_quotient_fixedPts_card Λ₀ A hA
  have _ : Finite Fix := Nat.finite_of_card_ne_zero (hcardFix ▸ hfix)
  let _ : Fintype Fix := Fintype.ofFinite _
  let _ : Fintype (K' ⧸ N.subgroupOf K') := Fintype.ofFinite _
  let rep : K' ⧸ N.subgroupOf K' → G := fun κ ↦ (κ.out : K').1
  have hrep_mem (κ : K' ⧸ N.subgroupOf K') : rep κ ∈ K' := κ.out.2
  have hΛrep (κ : K' ⧸ N.subgroupOf K') : Λ (c₀ * rep κ) z₀ = Λ₀ := hΛK c₀ z₀ _ (hrep_mem κ)
  let Φ : (β.support × (K' ⧸ N.subgroupOf K') × Fix) → Σ _ : β.support, W :=
    fun t ↦ ⟨t.1, pt (z₀, c₀ * rep t.2.1, fun i ↦ (t.2.2.1 i).out)⟩
  let T : Set (β.support × (K' ⧸ N.subgroupOf K') × Fix) :=
    {t | c₀⁻¹ * ι o * c₀ * rep t.2.1 * h t.1 ∈ K'}
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨q, κ, x⟩ ⟨q', κ', x'⟩ heq
    obtain ⟨hq, hpt_eq⟩ := Sigma.mk.inj_iff.mp heq
    obtain ⟨γ, n, hn, hγz, hg, hlat⟩ := (hpt _ _).mp (eq_of_heq hpt_eq)
    change act γ z₀ = z₀ at hγz
    change ι γ * (c₀ * rep κ) * n = c₀ * rep κ' at hg
    have hγK : c₀⁻¹ * ι γ * c₀ ∈ K' := by
      have hrep' : rep κ' = c₀⁻¹ * (ι γ * (c₀ * rep κ) * n) := by rw [hg, inv_mul_cancel_left]
      have hrw : c₀⁻¹ * ι γ * c₀ = rep κ' * n⁻¹ * (rep κ)⁻¹ := by rw [hrep']; group
      rw [hrw]
      exact K'.mul_mem (K'.mul_mem (hrep_mem κ') (K'.inv_mem (hNK hn))) (K'.inv_mem (hrep_mem κ))
    obtain rfl : γ = 1 := hfree γ hγK hγz
    rw [map_one, one_mul, mul_assoc, mul_right_inj] at hg
    obtain rfl : κ = κ' := by
      rw [← QuotientGroup.out_eq' κ, ← QuotientGroup.out_eq' κ', QuotientGroup.eq]
      refine Subgroup.mem_subgroupOf.mpr ?_
      have hval : ((κ.out)⁻¹ * κ'.out : K').1 = n := by
        change (rep κ)⁻¹ * rep κ' = n
        rw [← hg, inv_mul_cancel_left]
      rw [hval]; exact hn
    obtain rfl : x = x' := by
      refine Subtype.ext (funext fun i ↦ ?_)
      have hi := hlat i
      change (x'.1 i).out - ρ 1 z₀ ((x.1 i).out) ∈ Λ (c₀ * rep κ) z₀ at hi
      rw [hρ1, hΛrep] at hi
      rw [← QuotientAddGroup.out_eq' (x.1 i), ← QuotientAddGroup.out_eq' (x'.1 i),
        QuotientAddGroup.eq, neg_add_eq_sub]
      exact hi
    obtain rfl : q = q' := hq
    rfl
  have hS : carayolOrbitClassSet ι K' Λ pt h β c₀ o z₀ A = Φ '' T := by
    ext y
    constructor
    · rintro ⟨κ, hκ, m, hy, hmem, hm⟩
      have hnN := inv_mul_out_mem (N := N) κ hκ
      have hx_fix (i : Fin ν) : QuotientAddGroup.map Λ₀ Λ₀ (A i) (hA i)
          (QuotientAddGroup.mk (m i)) = QuotientAddGroup.mk (m i) := by
        rw [QuotientAddGroup.map_mk, QuotientAddGroup.eq, neg_add_eq_sub]; exact hm i
      refine ⟨(y.1, QuotientGroup.mk ⟨κ, hκ⟩, ⟨fun i ↦ QuotientAddGroup.mk (m i), hx_fix⟩), ?_, ?_⟩
      · change c₀⁻¹ * ι o * c₀ * rep (QuotientGroup.mk ⟨κ, hκ⟩) * h y.1 ∈ K'
        have hrw : c₀⁻¹ * ι o * c₀ * rep (QuotientGroup.mk ⟨κ, hκ⟩) * h y.1 =
            (c₀⁻¹ * ι o * c₀ * κ * h y.1) *
              ((h y.1)⁻¹ * (κ⁻¹ * rep (QuotientGroup.mk ⟨κ, hκ⟩)) * h y.1) := by group
        rw [hrw]; exact K'.mul_mem hmem (hdeep _ y.1.2 _ hnN)
      · refine Sigma.ext rfl (heq_of_eq ?_)
        change pt (z₀, c₀ * rep (QuotientGroup.mk ⟨κ, hκ⟩),
          fun i ↦ (QuotientAddGroup.mk (m i) : V ⧸ Λ₀).out) = y.2
        rw [hy]
        refine ((hpt _ _).mpr ⟨1, κ⁻¹ * rep (QuotientGroup.mk ⟨κ, hκ⟩), hnN, hact1 z₀, ?_,
          fun i ↦ ?_⟩).symm
        · change ι 1 * (c₀ * κ) * (κ⁻¹ * rep (QuotientGroup.mk ⟨κ, hκ⟩)) = c₀ * rep _
          rw [map_one]; group
        · change (QuotientAddGroup.mk (m i) : V ⧸ Λ₀).out - ρ 1 z₀ (m i) ∈ Λ (c₀ * rep _) z₀
          rw [hρ1, hΛrep, ← neg_add_eq_sub, ← QuotientAddGroup.eq, QuotientAddGroup.out_eq']
    · rintro ⟨⟨q, κ, x⟩, ht, rfl⟩
      refine ⟨rep κ, hrep_mem κ, fun i ↦ (x.1 i).out, rfl, ht, fun i ↦ ?_⟩
      have hi := x.2 i
      rw [← QuotientAddGroup.out_eq' (x.1 i), QuotientAddGroup.map_mk, QuotientAddGroup.eq,
        neg_add_eq_sub] at hi
      exact hi
  have hκ_sum (κ : K' ⧸ N.subgroupOf K') :
      ∑ q : β.support, ∑ _x : Fix, (if c₀⁻¹ * ι o * c₀ * rep κ * h q ∈ K' then β q else 0) =
        (Nat.card Fix : ℂ) * carayolAbstractHeckeWeight K' h β (c₀⁻¹ * ι o * c₀) := by
    rw [← hW _ (rep κ) (hrep_mem κ), carayolAbstractHeckeWeight, Finset.mul_sum,
      ← Finset.sum_coe_sort β.support]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  rw [hS, finsum_mem_image hΦ_inj.injOn]
  calc ∑ᶠ t ∈ T, β (Φ t).1
      = ∑ q : β.support, ∑ κ : K' ⧸ N.subgroupOf K', ∑ _x : Fix,
          (if c₀⁻¹ * ι o * c₀ * rep κ * h q ∈ K' then β q else 0) := by
        rw [finsum_mem_def, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun x _ ↦
          Set.indicator_apply _ _ _
    _ = ∑ κ : K' ⧸ N.subgroupOf K', ∑ q : β.support, ∑ _x : Fix,
          (if c₀⁻¹ * ι o * c₀ * rep κ * h q ∈ K' then β q else 0) := Finset.sum_comm
    _ = (Nat.card (K' ⧸ N.subgroupOf K') : ℂ) *
          ((∏ i, Λ₀.relIndex (Λ₀.comap (AddMonoidHom.id V - A i)) : ℕ) : ℂ) *
          carayolAbstractHeckeWeight K' h β (c₀⁻¹ * ι o * c₀) := by
        rw [Finset.sum_congr rfl fun κ _ ↦ hκ_sum κ, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, hcardFix, Nat.card_eq_fintype_card]
        ring

end FiberSumAux

end Lib.HilbertGalois.Carayol
