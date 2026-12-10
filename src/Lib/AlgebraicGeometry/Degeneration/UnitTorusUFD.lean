module

public import Lib.AlgebraicGeometry.Degeneration.UnitTorusSlice
public import Mathlib.Analysis.SpecificLimits.Normed
public import TauCeti.RingTheory.Polynomial.Rueckert
import Lib.AlgebraicGeometry.Degeneration.RankOneProjectiveFree
import Lib.AlgebraicGeometry.Degeneration.UnitTorusWeierstrass
import Lib.AlgebraicGeometry.Degeneration.UnitsLaurentTate
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Factoriality and Noetherianity of the Unit Poly-Torus Algebra

Proves that `Polyannulus K g (PolyannulusRadii.unit g)` over a complete ultrametric normed field `K`
is a Noetherian unique factorization domain, by induction on `g` via Rückert's descent
(`RingHom.IsRueckert`) with `GL_{g+1}(ℤ)` shear automorphism and Banach contraction preparation.

## Main results

* `Lib.AlgebraicGeometry.Degeneration.unitPolyannulusZeroEquiv`: `g = 0` identification with `K`.
* `Lib.AlgebraicGeometry.Degeneration.isRueckert_unitPolyEmbed`: Rückert hypotheses for
  `unitPolyEmbed` and `unitWeierstrassSet`.
* `Lib.AlgebraicGeometry.Degeneration.uniqueFactorizationMonoid_unitPolyannulus`: UFD instance.
* `Lib.AlgebraicGeometry.Degeneration.isNoetherianRing_unitPolyannulus`: Noetherian instance.
* `Lib.AlgebraicGeometry.Degeneration.exists_linearEquiv_self_of_rankOne_unitPolyannulus`:
  rank-one finite projective modules over `Polyannulus K g (PolyannulusRadii.unit g)` are free.
-/

@[expose] public section
noncomputable section

open Filter Polynomial
open scoped Topology TensorProduct

namespace Lib.AlgebraicGeometry.Degeneration

private lemma eq_zero_of_base_sum_eq_zero {D : ℕ} (hD : 0 < D) :
    ∀ {n : ℕ} {a : Fin n → ℤ}, (∀ j, |a j| < D) → (∑ j : Fin n, (D : ℤ) ^ j.val * a j = 0) → a = 0
  | 0, _, _, _ => Subsingleton.elim _ _
  | n + 1, a, ha, hsum => by
    simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ] at hsum
    have hsum' : a 0 + (D : ℤ) * ∑ i : Fin n, (D : ℤ) ^ i.val * a i.succ = 0 := by
      have hm : (D : ℤ) * ∑ i : Fin n, (D : ℤ) ^ i.val * a i.succ =
          ∑ i : Fin n, (D : ℤ) ^ (i.val + 1) * a i.succ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring
      linarith
    have ha0 : a 0 = 0 := by
      obtain ⟨k, hk⟩ : (D : ℤ) ∣ a 0 := ⟨-(∑ i : Fin n, (D : ℤ) ^ i.val * a i.succ), by linarith⟩
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa using hk
      · exfalso; have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
        have hlt := ha 0; rw [hk, abs_mul, abs_of_pos (Nat.cast_pos.mpr hD)] at hlt; nlinarith
    have htail : ∑ i : Fin n, (D : ℤ) ^ i.val * a i.succ = 0 :=
      (mul_eq_zero.mp (by rwa [ha0, zero_add] at hsum')).resolve_left (Nat.cast_ne_zero.mpr hD.ne')
    have hsucc := eq_zero_of_base_sum_eq_zero hD (fun i ↦ ha i.succ) htail
    ext j; exact Fin.cases ha0 (fun i ↦ congrFun hsucc i) j

section UnitTorusUFD

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

local notation "UPoly " n:max => Polyannulus K n (PolyannulusRadii.unit n)

/-- In dimension `0`, the unit poly-torus algebra is isomorphic to `K`. -/
def unitPolyannulusZeroEquiv : UPoly 0 ≃+* K where
  toFun f := f.coeff 0
  invFun c := Polyannulus.monomial (PolyannulusRadii.unit 0) 0 c
  left_inv f := Polyannulus.ext fun m ↦ by rw [Subsingleton.elim m 0, Polyannulus.monomial_coeff]; simp
  right_inv c := by simp
  map_mul' f h := by
    rw [Polyannulus.mul_coeff,
      tsum_eq_single (0 : Fin 0 → ℤ) fun a ha ↦ (ha (Subsingleton.elim a 0)).elim]; simp
  map_add' _ _ := rfl

section Prep
variable {g : ℕ}

private def reindexEquiv (e : (Fin (g + 1) → ℤ) ≃+ (Fin (g + 1) → ℤ)) :
    UPoly (g + 1) ≃+* UPoly (g + 1) where
  toFun f := ⟨fun n ↦ f.coeff (e.symm n), by
    simpa only [unit_weight, mul_one, Function.comp_def] using
      (tendsto_coeff_zero_unit f).comp e.symm.injective.tendsto_cofinite⟩
  invFun f := ⟨fun n ↦ f.coeff (e n), by
    simpa only [unit_weight, mul_one, Function.comp_def] using
      (tendsto_coeff_zero_unit f).comp e.injective.tendsto_cofinite⟩
  left_inv f := Polyannulus.ext fun n ↦ by simp
  right_inv f := Polyannulus.ext fun n ↦ by simp
  map_mul' f₁ f₂ := Polyannulus.ext fun n ↦ by
    change (f₁ * f₂).coeff (e.symm n) = ∑' a, f₁.coeff (e.symm a) * f₂.coeff (e.symm (n - a))
    rw [Polyannulus.mul_coeff, ← e.symm.toEquiv.tsum_eq]; exact tsum_congr fun a ↦ by simp [map_sub]
  map_add' _ _ := Polyannulus.ext fun _ ↦ rfl

private lemma norm_reindexEquiv (e : (Fin (g + 1) → ℤ) ≃+ (Fin (g + 1) → ℤ)) (f : UPoly (g + 1)) :
    ‖reindexEquiv e f‖ = ‖f‖ :=
  le_antisymm (norm_le_iff_unit.mpr fun n ↦ norm_coeff_le_unit f (e.symm n))
    (norm_le_iff_unit.mpr fun n ↦ by
      simpa [reindexEquiv] using norm_coeff_le_unit (reindexEquiv e f) (e n))

private def shearAddEquiv (D : ℕ) : (Fin (g + 1) → ℤ) ≃+ (Fin (g + 1) → ℤ) where
  toFun m := unitSnocZ (Fin.init m)
    (m (Fin.last g) + ∑ i : Fin g, (D : ℤ) ^ (i.val + 1) * m (Fin.castSucc i))
  invFun m := unitSnocZ (Fin.init m)
    (m (Fin.last g) - ∑ i : Fin g, (D : ℤ) ^ (i.val + 1) * m (Fin.castSucc i))
  left_inv m := by
    have hi : ∀ i : Fin g, (unitSnocZ (Fin.init m) (m (Fin.last g) +
        ∑ i : Fin g, (D : ℤ) ^ (i.val + 1) * m (Fin.castSucc i))) (Fin.castSucc i) =
        m (Fin.castSucc i) := fun i ↦ unitSnocZ_castSucc _ _ i
    simp_rw [init_unitSnocZ, unitSnocZ_last, hi, add_sub_cancel_right]; exact unitSnocZ_init_self m
  right_inv m := by
    have hi : ∀ i : Fin g, (unitSnocZ (Fin.init m) (m (Fin.last g) -
        ∑ i : Fin g, (D : ℤ) ^ (i.val + 1) * m (Fin.castSucc i))) (Fin.castSucc i) =
        m (Fin.castSucc i) := fun i ↦ unitSnocZ_castSucc _ _ i
    simp_rw [init_unitSnocZ, unitSnocZ_last, hi, sub_add_cancel]; exact unitSnocZ_init_self m
  map_add' m₁ m₂ := funext fun j ↦
    Fin.lastCases (by simp only [Pi.add_apply, unitSnocZ_last, mul_add, Finset.sum_add_distrib]; ring)
      (fun i ↦ by simp only [Pi.add_apply, unitSnocZ_castSucc, Fin.init_def]) j

private lemma weierstrass_prep {b : UPoly (g + 1)} (hb : b ≠ 0) :
    ∃ (α : UPoly (g + 1) ≃+* UPoly (g + 1)) (u : (UPoly (g + 1))ˣ),
      ∃ w ∈ unitWeierstrassSet, (u : UPoly (g + 1)) * α b = unitPolyEmbed w := by
  classical
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hSfin : {m : Fin (g + 1) → ℤ | ‖b.coeff m‖ = ‖b‖}.Finite :=
    (show {m | ‖b‖ ≤ ‖b.coeff m‖}.Finite by
      simpa only [unit_weight, mul_one] using b.finite_norm_coeff_mul_weight_ge hbpos).subset fun _ hm ↦ hm.ge
  let F : Finset (Fin (g + 1) → ℤ) := hSfin.toFinset
  obtain ⟨m_dom, hm_dom⟩ := exists_norm_coeff_eq_norm_unit b
  have hFne : F.Nonempty := ⟨m_dom, hSfin.mem_toFinset.mpr hm_dom⟩
  let M : ℕ := F.sup fun m ↦ Finset.univ.sup fun j : Fin (g + 1) ↦ (m j).natAbs
  let D : ℕ := 2 * M + 1; have hDpos : 0 < D := Nat.succ_pos _
  let e := shearAddEquiv (g := g) D; let α := reindexEquiv (K := K) e; let b₁ := α b
  have hb₁_norm : ‖b₁‖ = ‖b‖ := norm_reindexEquiv e b
  let F' : Finset (Fin (g + 1) → ℤ) := F.image e; have hF'ne : F'.Nonempty := hFne.image e
  have hmemF' : ∀ n, n ∈ F' ↔ ‖b₁.coeff n‖ = ‖b₁‖ := fun n ↦ by
    simp only [F', Finset.mem_image, F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hb₁_norm]
    exact ⟨fun ⟨m, hm, hmn⟩ ↦ by subst hmn; simpa [b₁, α, reindexEquiv] using hm,
      fun hn ↦ ⟨e.symm n, hn, e.apply_symm_apply n⟩⟩
  have hinj_last : ∀ n₁ ∈ F', ∀ n₂ ∈ F', n₁ (Fin.last g) = n₂ (Fin.last g) → n₁ = n₂ := by
    intro n₁ hn₁ n₂ hn₂ hlast
    obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hn₁; obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp hn₂
    have hbound : ∀ j : Fin (g + 1), |m₁ j - m₂ j| < D := fun j ↦ by
      have h1 : |m₁ j| ≤ (M : ℤ) := by
        rw [← Int.natCast_natAbs]; exact Nat.cast_le.mpr <|
          (Finset.le_sup (f := fun j ↦ (m₁ j).natAbs) (Finset.mem_univ j)).trans
            (Finset.le_sup (f := fun m ↦ Finset.univ.sup fun j ↦ (m j).natAbs) hm₁)
      have h2 : |m₂ j| ≤ (M : ℤ) := by
        rw [← Int.natCast_natAbs]; exact Nat.cast_le.mpr <|
          (Finset.le_sup (f := fun j ↦ (m₂ j).natAbs) (Finset.mem_univ j)).trans
            (Finset.le_sup (f := fun m ↦ Finset.univ.sup fun j ↦ (m j).natAbs) hm₂)
      have := abs_sub (m₁ j) (m₂ j); dsimp [D]; omega
    let a : Fin (g + 1) → ℤ :=
      Fin.cases (m₁ (Fin.last g) - m₂ (Fin.last g)) (fun i ↦ m₁ (Fin.castSucc i) - m₂ (Fin.castSucc i))
    have ha0 : a = 0 := eq_zero_of_base_sum_eq_zero hDpos (Fin.cases (hbound _) fun i ↦ hbound _) (by
      simp only [Fin.sum_univ_succ, a, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, pow_zero,
        one_mul, Fin.val_succ, mul_sub, Finset.sum_sub_distrib]
      simp only [e, shearAddEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, unitSnocZ_last] at hlast; linarith)
    congr 1; ext j
    exact Fin.lastCases (sub_eq_zero.mp (congrFun ha0 0)) (fun i ↦ sub_eq_zero.mp (congrFun ha0 i.succ)) j
  obtain ⟨m_max, hm_max, hmax⟩ := Finset.exists_max_image F' (fun n ↦ n (Fin.last g)) hF'ne
  obtain ⟨m_min, hm_min, hmin⟩ := Finset.exists_min_image F' (fun n ↦ n (Fin.last g)) hF'ne
  let kmax := m_max (Fin.last g); let kmin := m_min (Fin.last g)
  have hkmin_le : kmin ≤ kmax := hmin m_max hm_max
  let d : ℕ := (kmax - kmin).toNat; have hd_eq : (d : ℤ) = kmax - kmin := Int.toNat_of_nonneg (by omega)
  let shift : Fin (g + 1) → ℤ := unitSnocZ (Fin.init m_max) kmin; let c : K := b₁.coeff m_max
  have hc_norm : ‖c‖ = ‖b₁‖ := (hmemF' m_max).mp hm_max
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (hc_norm ▸ hb₁_norm ▸ hbpos.ne')
  let ushift : (UPoly (g + 1))ˣ :=
    (Polyannulus.isUnit_monomial (PolyannulusRadii.unit (g + 1)) (-shift) (inv_ne_zero hc0)).unit
  let b' : UPoly (g + 1) := (ushift : UPoly (g + 1)) * b₁
  have hb'_coeff : ∀ n, b'.coeff n = c⁻¹ * b₁.coeff (n + shift) := fun n ↦ by
    change (Polyannulus.monomial (PolyannulusRadii.unit (g + 1)) (-shift) c⁻¹ * b₁).coeff n = _
    rw [Polyannulus.mul_coeff, tsum_eq_single (-shift) fun a ha ↦ by simp [ha]]; simp [sub_neg_eq_add]
  have hb'_norm : ‖b'‖ = 1 := by
    rw [norm_mul_unit, show ‖(ushift : UPoly (g + 1))‖ = ‖c⁻¹‖ by
      have h := Polyannulus.norm_monomial (PolyannulusRadii.unit (g + 1)) (-shift) c⁻¹
      rwa [unit_weight, mul_one] at h, norm_inv, hc_norm, inv_mul_cancel₀ (hb₁_norm ▸ hbpos.ne')]
  have hb'_lt : ∀ n, n + shift ∉ F' → ‖b'.coeff n‖ < 1 := fun n hn ↦ by
    rw [hb'_coeff, norm_mul, norm_inv, hc_norm, inv_mul_lt_iff₀ (hb₁_norm ▸ hbpos), mul_one]
    exact lt_of_le_of_ne (norm_coeff_le_unit b₁ _) (mt (hmemF' _).mpr hn)
  have hsnoc_max : unitSnocZ (0 : Fin g → ℤ) (d : ℤ) + shift = m_max := by
    rw [show unitSnocZ (0 : Fin g → ℤ) (d : ℤ) + unitSnocZ (Fin.init m_max) kmin =
      unitSnocZ (0 + Fin.init m_max) ((d : ℤ) + kmin) from
      ((unitSnocAddEquiv g).map_add (0, (d : ℤ)) (Fin.init m_max, kmin)).symm,
      zero_add, hd_eq, sub_add_cancel]; exact unitSnocZ_init_self m_max
  let w₀ : Polynomial (UPoly g) := X ^ d + ∑ j ∈ Finset.range d, C (unitSlice j b') * X ^ j
  have hw₀_coeff : ∀ k : ℕ, w₀.coeff k = if k = d then 1 else if k < d then unitSlice k b' else 0 := fun k ↦ by
    have hsum_c : (∑ j ∈ Finset.range d, C (unitSlice j b') * X ^ j).coeff k =
        if k < d then unitSlice k b' else 0 := by
      change (Polynomial.lcoeff (UPoly g) k) (∑ j ∈ Finset.range d, C (unitSlice j b') * X ^ j) = _
      rw [map_sum]; simp [Polynomial.lcoeff_apply]
    rw [coeff_add, coeff_X_pow, hsum_c]
    by_cases h1 : k = d
    · simp [h1]
    · by_cases h2 : k < d <;> simp [h1, h2]
  have hw₀_deg : w₀.natDegree = d := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [hw₀_coeff, ite_eq_right (by omega), ite_eq_right (by omega)])
    (by rw [hw₀_coeff, ite_eq_left rfl]; exact one_ne_zero)
  let m₀ : Fin g → ℤ := Fin.init m_min - Fin.init m_max
  have hm₀ : unitSnocZ m₀ 0 + shift = m_min := by
    rw [show unitSnocZ m₀ 0 + unitSnocZ (Fin.init m_max) kmin =
      unitSnocZ (m₀ + Fin.init m_max) (0 + kmin) from
      ((unitSnocAddEquiv g).map_add (m₀, 0) (Fin.init m_max, kmin)).symm,
      sub_add_cancel, zero_add]; exact unitSnocZ_init_self m_min
  have hdom : ‖(unitSlice 0 b').coeff m₀‖ = 1 := by
    change ‖b'.coeff (unitSnocZ m₀ 0)‖ = 1
    rw [hb'_coeff, hm₀, norm_mul, norm_inv, hc_norm, (hmemF' m_min).mp hm_min,
      inv_mul_cancel₀ (hb₁_norm ▸ hbpos.ne')]
  have hw₀_mem : w₀ ∈ unitWeierstrassSet := by
    refine ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hw₀_deg, hw₀_coeff, ite_eq_left rfl],
      fun k ↦ by rw [hw₀_coeff]; split_ifs <;> simp [hb'_norm ▸ norm_unitSlice_le b' _], ?_, ?_⟩
    · rw [hw₀_coeff]; rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · simp [hd0]
      · rw [ite_eq_right hdpos.ne, ite_eq_left hdpos]
        refine (Polyannulus.isUnit_sphere_iff (unitSlice 0 b')).mpr
          ⟨m₀, norm_ne_zero_iff.mp (by rw [hdom]; exact one_ne_zero), fun m hm ↦ ?_⟩
        rw [polyannulusWeight_one, polyannulusWeight_one, mul_one, mul_one, hdom]
        refine hb'_lt (unitSnocZ m 0) fun hmem ↦ hm ?_
        have heq := hinj_last _ hmem m_min hm_min (by simp [shift, unitSnocZ_last, kmin])
        simpa [init_unitSnocZ] using congrArg Fin.init (add_right_cancel (heq.trans hm₀.symm))
    · rw [hw₀_coeff]; rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · simp [hd0]
      · rw [ite_eq_right hdpos.ne, ite_eq_left hdpos]
        exact le_antisymm ((norm_unitSlice_le b' 0).trans_eq hb'_norm)
          (hdom ▸ norm_coeff_le_unit (unitSlice 0 b') m₀)
  let η : UPoly (g + 1) := b' - unitPolyEmbed w₀
  have hη : ‖η‖ < 1 := by
    obtain ⟨n, hn⟩ := exists_norm_coeff_eq_norm_unit η; rw [← hn, ← unitSnocZ_init_self n]
    let k := n (Fin.last g); let m := Fin.init n
    change ‖(unitSlice k b' - unitSlice k (unitPolyEmbed w₀)).coeff m‖ < 1; rw [unitSlice_polyEmbed]
    by_cases hk0 : 0 ≤ k
    · rw [ite_eq_left hk0, hw₀_coeff]; by_cases hkd : k.toNat = d
      · rw [ite_eq_left hkd]; have hkeq : k = d := by omega
        rcases eq_or_ne m 0 with hm0 | hm0
        · rw [hm0, hkeq, Polyannulus.sub_coeff]
          change ‖b'.coeff (unitSnocZ 0 (d : ℤ)) -
            (Polyannulus.monomial (PolyannulusRadii.unit g) 0 (1 : K)).coeff 0‖ < 1
          rw [hb'_coeff, hsnoc_max, inv_mul_cancel₀ hc0, Polyannulus.monomial_coeff]; simp
        · rw [Polyannulus.sub_coeff, show (1 : UPoly g).coeff m = 0 from by
            rw [← Polyannulus.monomial_zero_one, Polyannulus.monomial_coeff, ite_eq_right hm0], sub_zero]
          refine hb'_lt (unitSnocZ m k) fun hmem ↦ hm0 ?_
          have heq := hinj_last _ hmem m_max hm_max (by simp [shift, unitSnocZ_last, hkeq, hd_eq, kmax])
          simpa [init_unitSnocZ] using congrArg Fin.init
            (add_right_cancel ((by rwa [hkeq] at heq : unitSnocZ m d + shift = m_max).trans hsnoc_max.symm))
      · rw [ite_eq_right hkd]; by_cases hlt : k.toNat < d
        · rw [ite_eq_left hlt, Int.toNat_of_nonneg hk0, sub_self, Polyannulus.zero_coeff, norm_zero]
          exact zero_lt_one
        · rw [ite_eq_right hlt, sub_zero]; refine hb'_lt (unitSnocZ m k) fun hmem ↦ ?_
          have h1 := hmax _ hmem; simp only [shift, Pi.add_apply, unitSnocZ_last] at h1; omega
    · rw [ite_eq_right hk0, sub_zero]; refine hb'_lt (unitSnocZ m k) fun hmem ↦ ?_
      have h1 := hmin _ hmem; simp only [shift, Pi.add_apply, unitSnocZ_last] at h1; omega
  choose Q R hQR hRdeg hQnorm hRnorm using unitWeierstrass_div hw₀_mem
  have hQsub : ∀ x y, Q (x - y) = Q x - Q y := fun x y ↦ sub_eq_zero.mp <|
    (unitWeierstrass_unique hw₀_mem (q := Q (x - y) - (Q x - Q y)) (r := R x - R y - R (x - y))
      (fun m hm ↦ by simp [hRdeg x m hm, hRdeg y m hm, hRdeg (x - y) m hm]) (by
        have hx := hQR x; have hy := hQR y; have hxy := hQR (x - y)
        rw [map_sub, map_sub]; linear_combination hx - hy - hxy)).1
  let T : UPoly (g + 1) → UPoly (g + 1) := fun q ↦ Q (-η - η * q)
  have hT : ContractingWith ⟨‖η‖, norm_nonneg η⟩ T := ⟨hη, LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖T q₁ - T q₂‖ = ‖Q ((-η - η * q₁) - (-η - η * q₂))‖ := by rw [← hQsub]
      _ ≤ ‖(-η - η * q₁) - (-η - η * q₂)‖ := hQnorm _
      _ = ‖η‖ * ‖q₁ - q₂‖ := by
        rw [show (-η - η * q₁) - (-η - η * q₂) = -(η * (q₁ - q₂)) by ring, norm_neg, norm_mul_unit]⟩
  obtain ⟨q, hqfix, -, -⟩ := hT.exists_fixedPoint 0 (edist_ne_top _ _)
  have hq_lt : ‖q‖ < 1 := by
    have h1 : ‖q‖ ≤ max ‖η‖ (‖η‖ * ‖q‖) := by
      calc ‖q‖ = ‖Q (-η - η * q)‖ := congrArg norm hqfix.symm
        _ ≤ ‖-η - η * q‖ := hQnorm _
        _ ≤ max ‖-η‖ ‖η * q‖ := norm_sub_le_max_ultra _ _
        _ = max ‖η‖ (‖η‖ * ‖q‖) := by rw [norm_neg, norm_mul_unit]
    rcases le_max_iff.mp h1 with h | h
    · exact h.trans_lt hη
    · have : ‖q‖ = 0 := by nlinarith [norm_nonneg q]
      rw [this]; exact zero_lt_one
  let r : Polynomial (UPoly g) := -R (-η - η * q)
  have hr_lt : ‖unitPolyEmbed r‖ < 1 := by
    rw [map_neg, norm_neg]
    exact ((hRnorm _).trans ((norm_sub_le_max_ultra _ _).trans (max_le (by simp) (by
      rw [norm_mul_unit]
      exact (mul_le_mul_of_nonneg_left hq_lt.le (norm_nonneg _)).trans_eq (mul_one _))))).trans_lt hη
  have hw_new : w₀ + r ∈ unitWeierstrassSet := by
    have hdeg_new : (w₀ + r).natDegree = d := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rw [coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt (hw₀_deg.symm ▸ hk), coeff_neg,
          hRdeg _ k (hw₀_deg.symm ▸ hk.le), neg_zero, add_zero])
      (by rw [coeff_add, hw₀_coeff, ite_eq_left rfl, coeff_neg, hRdeg _ d (hw₀_deg.symm ▸ le_rfl),
        neg_zero, add_zero]; exact one_ne_zero)
    let u₀ := hw₀_mem.2.2.1.unit; have hu₀ : (u₀ : UPoly g) = w₀.coeff 0 := hw₀_mem.2.2.1.unit_spec
    have hr0_lt : ‖r.coeff 0‖ < 1 := (norm_coeff_le_unitPolyEmbed r 0).trans_lt hr_lt
    have hpert : ‖-(((u₀⁻¹ : (UPoly g)ˣ) : UPoly g) * r.coeff 0)‖ < 1 := by
      rw [norm_neg, norm_mul_unit, norm_inv_eq_one_unit u₀ (hu₀ ▸ hw₀_mem.2.2.2), one_mul]; exact hr0_lt
    refine ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_new, coeff_add, hw₀_coeff, ite_eq_left rfl,
        coeff_neg, hRdeg _ d (hw₀_deg.symm ▸ le_rfl), neg_zero, add_zero],
      fun k ↦ by
        rw [coeff_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (hw₀_mem.2.1 k) ((norm_coeff_le_unitPolyEmbed r k).trans hr_lt.le)),
      by rw [coeff_add, show w₀.coeff 0 + r.coeff 0 = (u₀ : UPoly g) *
            (1 - (-(((u₀⁻¹ : (UPoly g)ˣ) : UPoly g) * r.coeff 0))) by
          rw [sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul, hu₀]]
         exact u₀.isUnit.mul (Units.oneSub _ hpert).isUnit,
      by rw [coeff_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
            (hr0_lt.trans_eq hw₀_mem.2.2.2.symm).ne',
          hw₀_mem.2.2.2, max_eq_left hr0_lt.le]⟩
  let uq : (UPoly (g + 1))ˣ := Units.oneSub (-q) (by simpa using hq_lt)
  refine ⟨α, uq * ushift, w₀ + r, hw_new, ?_⟩
  have heq_div := hQR (-η - η * q)
  change -η - η * q = T q * unitPolyEmbed w₀ + unitPolyEmbed (R (-η - η * q)) at heq_div
  rw [hqfix.eq] at heq_div
  rw [Units.val_mul, mul_assoc, show (ushift : UPoly (g + 1)) * α b = b' from rfl,
    show (uq : UPoly (g + 1)) = 1 + q by simp [uq, sub_neg_eq_add],
    show b' = unitPolyEmbed w₀ + η from by simp [η], map_add unitPolyEmbed w₀ r,
    show unitPolyEmbed r = -unitPolyEmbed (R (-η - η * q)) from map_neg unitPolyEmbed _]
  linear_combination -heq_div

/-- **Rückert hypotheses** for `unitPolyEmbed` and `unitWeierstrassSet`. -/
theorem isRueckert_unitPolyEmbed :
    (unitPolyEmbed (K := K) (g := g)).IsRueckert unitWeierstrassSet where
  injective := unitPolyEmbed_injective
  monic hw := hw.1
  mem_of_dvd := mem_unitWeierstrassSet_of_dvd
  dvd_iff := unitWeierstrass_dvd_iff
  exists_dvd_sub hw b := by
    obtain ⟨q, r, heq, -, -, -⟩ := unitWeierstrass_div hw b
    exact ⟨r, q, by rw [mul_comm, ← eq_sub_iff_add_eq.mpr heq.symm]⟩
  exists_mul_eq := weierstrass_prep

end Prep

/-- **The unit poly-torus algebra `Polyannulus K g (PolyannulusRadii.unit g)` is a UFD.** -/
instance uniqueFactorizationMonoid_unitPolyannulus :
    ∀ g : ℕ, UniqueFactorizationMonoid (Polyannulus K g (PolyannulusRadii.unit g))
  | 0 => unitPolyannulusZeroEquiv.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  | g + 1 => by
    have := uniqueFactorizationMonoid_unitPolyannulus g
    exact (isRueckert_unitPolyEmbed (K := K) (g := g)).uniqueFactorizationMonoid

/-- **The unit poly-torus algebra `Polyannulus K g (PolyannulusRadii.unit g)` is Noetherian.** -/
instance isNoetherianRing_unitPolyannulus :
    ∀ g : ℕ, IsNoetherianRing (Polyannulus K g (PolyannulusRadii.unit g))
  | 0 => isNoetherianRing_of_ringEquiv K unitPolyannulusZeroEquiv.symm
  | g + 1 => by
    have := isNoetherianRing_unitPolyannulus g
    exact (isRueckert_unitPolyEmbed (K := K) (g := g)).isNoetherianRing

/-- Every finitely generated projective module of generic rank `1` over the unit poly-torus
algebra `Polyannulus K g (PolyannulusRadii.unit g)` is free of rank `1`. -/
theorem exists_linearEquiv_self_of_rankOne_unitPolyannulus {M : Type*} {g : ℕ} [AddCommGroup M]
    [Module (UPoly g) M] [Module.Finite (UPoly g) M] [Module.Projective (UPoly g) M]
    (h : Module.rank (FractionRing (UPoly g)) (FractionRing (UPoly g) ⊗[UPoly g] M) = 1) :
    Nonempty (M ≃ₗ[UPoly g] UPoly g) :=
  exists_linearEquiv_self_of_rankOne_ufd h

end UnitTorusUFD
end Lib.AlgebraicGeometry.Degeneration
