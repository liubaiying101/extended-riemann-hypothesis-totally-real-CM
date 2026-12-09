module

public import Lib.AlgebraicGeometry.Degeneration.Polyannulus
public import TauCeti.RingTheory.Affinoid.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval

/-!
# Affinoidness of Rational-Power Polyannuli

* `IsRatPowerRadii`: radii of the form `‖ϖ‖ ^ (z / m)` for a fixed `ϖ : K` with `0 < ‖ϖ‖ < 1`.
* `isAffinoidAlgebra_polyannulus_of_ratPower`: closed polyannuli with rational-power radii are
  `K`-affinoid algebras without extending `K`.
* `exists_ratPowerRadii_around_unit`: existence of rational-power polyannuli arbitrarily close to
  the unit sphere.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace Lib.AlgebraicGeometry.Degeneration

private lemma monomial_pow {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} (r : PolyannulusRadii g) (m : Fin g → ℤ) (a : K) (k : ℕ) :
    Polyannulus.monomial r m a ^ k = Polyannulus.monomial r (k • m) (a ^ k) := by
  induction k with
  | zero => simp [Polyannulus.monomial_zero_one]
  | succ k ih => rw [pow_succ, ih, Polyannulus.monomial_mul, succ_nsmul, pow_succ]

private lemma monomial_prod {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} (r : PolyannulusRadii g) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (m : ι → Fin g → ℤ) (c : ι → K) :
    ∏ i ∈ s, Polyannulus.monomial r (m i) (c i) = Polyannulus.monomial r (∑ i ∈ s, m i) (∏ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simp [Polyannulus.monomial_zero_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, ih, Polyannulus.monomial_mul, Finset.sum_insert ha, Finset.prod_insert ha]

/-- Rational-power radii condition: all inner and outer radii are rational powers `‖ϖ‖ ^ (z / m)`
of a single nonzero element `ϖ : K` with `0 < ‖ϖ‖ < 1`. -/
def IsRatPowerRadii (K : Type*) [NormedField K] {g : ℕ} (r : PolyannulusRadii g) : Prop :=
  ∃ (ϖ : K) (_ : 0 < ‖ϖ‖) (_ : ‖ϖ‖ < 1) (m : ℕ) (_ : 0 < m) (a b : Fin g → ℤ),
    ∀ i, r.ρ i = ‖ϖ‖ ^ ((a i : ℝ) / m) ∧ r.R i = ‖ϖ‖ ^ ((b i : ℝ) / m)

private def ratToExp4 {g : ℕ} (m : ℕ) (n : Fin g → ℤ) : Fin 4 × Fin g → ℕ
  | (0, i) => if 0 ≤ n i then (n i).toNat / m else 0
  | (1, i) => if 0 ≤ n i then (n i).toNat % m else 0
  | (2, i) => if n i < 0 then (-n i).toNat / m else 0
  | (3, i) => if n i < 0 then (-n i).toNat % m else 0

private def ratToExp {g : ℕ} (m : ℕ) (n : Fin g → ℤ) : Fin (4 * g) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun k ↦ ratToExp4 m n (finProdFinEquiv.symm k))

private def ratFromExp {g : ℕ} (m : ℕ) (t : Fin (4 * g) →₀ ℕ) : Fin g → ℤ := fun i ↦
  ((t (finProdFinEquiv (0, i)) : ℤ) * m + t (finProdFinEquiv (1, i))) -
    ((t (finProdFinEquiv (2, i)) : ℤ) * m + t (finProdFinEquiv (3, i)))

private def ratReduced {g : ℕ} (m : ℕ) (t : Fin (4 * g) →₀ ℕ) : Prop :=
  ∀ i : Fin g, (t (finProdFinEquiv (1, i)) < m ∧ t (finProdFinEquiv (3, i)) < m) ∧
    ((t (finProdFinEquiv (0, i)) = 0 ∧ t (finProdFinEquiv (1, i)) = 0) ∨
      (t (finProdFinEquiv (2, i)) = 0 ∧ t (finProdFinEquiv (3, i)) = 0))

private lemma ratToExp_apply {g : ℕ} (m : ℕ) (n : Fin g → ℤ) (j : Fin 4) (i : Fin g) :
    ratToExp m n (finProdFinEquiv (j, i)) = ratToExp4 m n (j, i) := by
  dsimp [ratToExp]; simp

private lemma ratFromExp_ratToExp {g : ℕ} (m : ℕ) (n : Fin g → ℤ) :
    ratFromExp m (ratToExp m n) = n := by
  ext i; simp only [ratFromExp, ratToExp_apply, ratToExp4]
  by_cases hni : 0 ≤ n i
  · have hnot : ¬ n i < 0 := by omega
    simp only [hni, hnot, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero, sub_zero]
    have hdiv : ((n i).toNat / m) * m + (n i).toNat % m = (n i).toNat := by
      rw [mul_comm]; exact Nat.div_add_mod _ _
    omega
  · have hlt : n i < 0 := by omega
    simp only [hni, hlt, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero, zero_sub]
    have hdiv : ((-n i).toNat / m) * m + (-n i).toNat % m = (-n i).toNat := by
      rw [mul_comm]; exact Nat.div_add_mod _ _
    omega

private lemma ratReduced_ratToExp {g : ℕ} {m : ℕ} (hm : 0 < m) (n : Fin g → ℤ) :
    ratReduced m (ratToExp m n) := fun i ↦ by
  by_cases hni : 0 ≤ n i
  · have hnot : ¬ n i < 0 := by omega
    simp [ratToExp_apply, ratToExp4, hni, hnot, Nat.mod_lt _ hm, hm]
  · have hlt : n i < 0 := by omega
    simp [ratToExp_apply, ratToExp4, hni, hlt, Nat.mod_lt _ hm, hm]

private lemma ratToExp_ratFromExp {g : ℕ} {m : ℕ} (hm : 0 < m) {t : Fin (4 * g) →₀ ℕ}
    (ht : ratReduced m t) : ratToExp m (ratFromExp m t) = t := by
  have hdiv_mod (q r : ℕ) (hr : r < m) : (q * m + r) / m = q ∧ (q * m + r) % m = r :=
    ⟨by rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero],
     by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
  ext k; obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k; rw [ratToExp_apply]
  rcases ht i with ⟨⟨h1, h3⟩, ⟨h0, h1z⟩ | ⟨h2, h3z⟩⟩
  · have hval : ratFromExp m t i = -((t (finProdFinEquiv (2, i)) : ℤ) * m + t (finProdFinEquiv (3, i))) := by
      simp [ratFromExp, h0, h1z]
    by_cases hz : t (finProdFinEquiv (2, i)) = 0 ∧ t (finProdFinEquiv (3, i)) = 0
    · fin_cases j <;> simp [ratToExp4, hval, h0, h1z, hz.1, hz.2]
    · have hpos : 0 < t (finProdFinEquiv (2, i)) * m + t (finProdFinEquiv (3, i)) := by
        rcases eq_or_ne (t (finProdFinEquiv (2, i))) 0 with h20 | h20
        · have h30 : t (finProdFinEquiv (3, i)) ≠ 0 := fun h ↦ hz ⟨h20, h⟩
          omega
        · exact add_pos_of_pos_of_nonneg (Nat.mul_pos (Nat.pos_of_ne_zero h20) hm) (Nat.zero_le _)
      have hneg : ratFromExp m t i < 0 := by rw [hval]; omega
      have hnot : ¬ 0 ≤ ratFromExp m t i := by omega
      have hto : (-ratFromExp m t i).toNat = t (finProdFinEquiv (2, i)) * m + t (finProdFinEquiv (3, i)) := by
        rw [hval]; omega
      obtain ⟨hd, hmo⟩ := hdiv_mod (t (finProdFinEquiv (2, i))) (t (finProdFinEquiv (3, i))) h3
      fin_cases j <;> simp [ratToExp4, hnot, hneg, h0, h1z, hto, hd, hmo]
  · have hval : ratFromExp m t i = (t (finProdFinEquiv (0, i)) : ℤ) * m + t (finProdFinEquiv (1, i)) := by
      simp [ratFromExp, h2, h3z]
    have hnn : 0 ≤ ratFromExp m t i := by rw [hval]; positivity
    have hnot : ¬ ratFromExp m t i < 0 := by omega
    have hto : (ratFromExp m t i).toNat = t (finProdFinEquiv (0, i)) * m + t (finProdFinEquiv (1, i)) := by
      rw [hval, ← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast]
    obtain ⟨hd, hmo⟩ := hdiv_mod (t (finProdFinEquiv (0, i))) (t (finProdFinEquiv (1, i))) h1
    fin_cases j <;> simp [ratToExp4, hnn, hnot, h2, h3z, hto, hd, hmo]

/-- A closed polyannulus with rational-power radii `‖ϖ‖ ^ (z / m)` is a `K`-affinoid algebra. -/
theorem isAffinoidAlgebra_polyannulus_of_ratPower {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {r : PolyannulusRadii g}
    (hr : IsRatPowerRadii K r) : TauCeti.IsAffinoidAlgebra K (Polyannulus K g r) := by
  classical
  rw [TauCeti.isAffinoidAlgebra_iff]
  obtain ⟨ϖ, hϖ0, hϖ1, m, hm, a, b, hr_eq⟩ := hr
  have hϖ_ne : ϖ ≠ 0 := norm_pos_iff.mp hϖ0
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hw_single (i : Fin g) (z : ℤ) :
      polyannulusWeight r.ρ r.R (Pi.single i z) = (if 0 ≤ z then r.R i else r.ρ i) ^ z :=
    (Finset.prod_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)).trans (by simp)
  let es : Fin g → ℤ := fun i ↦ max (-b i) 0
  let et : Fin g → ℤ := fun i ↦ max (a i) 0
  have hes (i : Fin g) : 0 ≤ (es i : ℝ) + (b i : ℝ) / m := by
    by_cases hb : b i ≤ 0
    · have : (es i : ℝ) = -(b i : ℝ) := by simp [es, hb]
      rw [this, show -(b i : ℝ) + (b i : ℝ) / m = (-(b i : ℝ)) * (1 - 1 / m) by ring]
      exact mul_nonneg (neg_nonneg.mpr (by exact_mod_cast hb)) (sub_nonneg.mpr (div_le_one_of_le₀ hm1 hmR.le))
    · have hb' : 0 ≤ (b i : ℝ) := by exact_mod_cast (by omega : 0 ≤ b i)
      have : (es i : ℝ) = 0 := by simp [es]; omega
      rw [this, zero_add]; exact div_nonneg hb' hmR.le
  have het (i : Fin g) : 0 ≤ (et i : ℝ) - (a i : ℝ) / m := by
    by_cases ha : 0 ≤ a i
    · have : (et i : ℝ) = (a i : ℝ) := by simp [et, ha]
      rw [this, show (a i : ℝ) - (a i : ℝ) / m = (a i : ℝ) * (1 - 1 / m) by ring]
      exact mul_nonneg (by exact_mod_cast ha) (sub_nonneg.mpr (div_le_one_of_le₀ hm1 hmR.le))
    · have ha' : (a i : ℝ) ≤ 0 := by exact_mod_cast (by omega : a i ≤ 0)
      have : (et i : ℝ) = 0 := by simp [et]; omega
      rw [this, zero_sub, neg_nonneg]; exact div_nonpos_of_nonpos_of_nonneg ha' hmR.le
  let gen4 : Fin 4 × Fin g → Polyannulus K g r
    | (0, i) => Polyannulus.monomial r (Pi.single i (m : ℤ)) (ϖ ^ (-b i))
    | (1, i) => Polyannulus.monomial r (Pi.single i 1) (ϖ ^ es i)
    | (2, i) => Polyannulus.monomial r (Pi.single i (-(m : ℤ))) (ϖ ^ (a i))
    | (3, i) => Polyannulus.monomial r (Pi.single i (-1)) (ϖ ^ et i)
  let gen : Fin (4 * g) → Polyannulus K g r := fun k ↦ gen4 (finProdFinEquiv.symm k)
  have hgen : ∀ k : Fin (4 * g), ‖gen k‖ ≤ (1 : ℝ) := fun k ↦ by
    obtain ⟨⟨j, i⟩, hk⟩ := finProdFinEquiv.surjective k
    have hR : r.R i = ‖ϖ‖ ^ ((b i : ℝ) / m) := (hr_eq i).2
    have hρ : r.ρ i = ‖ϖ‖ ^ ((a i : ℝ) / m) := (hr_eq i).1
    dsimp [gen]; rw [← hk, finProdFinEquiv.symm_apply_apply]
    fin_cases j
    · simp only [gen4, Polyannulus.norm_monomial, hw_single, Nat.cast_nonneg, ↓reduceIte, norm_zpow, hR]
      rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul hϖ0.le, ← Real.rpow_add hϖ0]
      simp [div_mul_cancel₀ _ hmR.ne']
    · simp only [gen4, Polyannulus.norm_monomial, hw_single, zero_le_one, ↓reduceIte, zpow_one, norm_zpow, hR]
      rw [← Real.rpow_intCast, ← Real.rpow_add hϖ0]
      exact Real.rpow_le_one hϖ0.le hϖ1.le (hes i)
    · have hnm : ¬ (0 : ℤ) ≤ -(m : ℤ) := by omega
      simp only [gen4, Polyannulus.norm_monomial, hw_single, hnm, ↓reduceIte, norm_zpow, hρ]
      rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul hϖ0.le, ← Real.rpow_add hϖ0]
      simp [div_mul_cancel₀ _ hmR.ne']
    · have hn1 : ¬ (0 : ℤ) ≤ -1 := by omega
      simp only [gen4, Polyannulus.norm_monomial, hw_single, hn1, ↓reduceIte, zpow_neg, zpow_one, norm_zpow, hρ]
      rw [← Real.rpow_intCast, ← Real.rpow_neg_one, ← Real.rpow_mul hϖ0.le, ← Real.rpow_add hϖ0,
        mul_neg_one, ← sub_eq_add_neg]
      exact Real.rpow_le_one hϖ0.le hϖ1.le (het i)
  let π : _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin (4 * g) ↦ 1) →ₐ[K] Polyannulus K g r :=
    { toRingHom := _root_.MvPowerSeries.restrictedEval₂ (algebraMap K (Polyannulus K g r)) gen
        (fun c ↦ by simp [Polyannulus.algebraMap_eq_monomial]) hgen
      commutes' c := _root_.MvPowerSeries.restrictedEval₂_algebraMap _ _ _ _ c }
  refine ⟨4 * g, π, fun f ↦ ?_⟩
  let scFac (n : Fin g → ℤ) (i : Fin g) : K :=
    if 0 ≤ n i then ϖ ^ (b i * ↑((n i).toNat / m) - es i * ↑((n i).toNat % m))
    else ϖ ^ (-a i * ↑((-n i).toNat / m) - et i * ↑((-n i).toNat % m))
  let scaleCoeff (n : Fin g → ℤ) : K := ∏ i : Fin g, scFac n i
  let F : _root_.MvPowerSeries (Fin (4 * g)) K :=
    fun t ↦ if ratReduced m t then f.coeff (ratFromExp m t) * scaleCoeff (ratFromExp m t) else 0
  have hFcoeff (n : Fin g → ℤ) : _root_.MvPowerSeries.coeff (ratToExp m n) F = f.coeff n * scaleCoeff n := by
    change (if ratReduced m (ratToExp m n) then _ else 0) = _
    simp [ratReduced_ratToExp hm n, ratFromExp_ratToExp m n]
  let Ci (i : Fin g) : ℝ :=
    max (‖ϖ‖ ^ (-((es i : ℝ) + (b i : ℝ) / m) * m)) (‖ϖ‖ ^ (-((et i : ℝ) - (a i : ℝ) / m) * m))
  let C : ℝ := ∏ i : Fin g, Ci i
  have hCpos : 0 < C := Finset.prod_pos fun i _ ↦ lt_max_of_lt_left (Real.rpow_pos_of_pos hϖ0 _)
  have hscale_le (n : Fin g → ℤ) : ‖scaleCoeff n‖ ≤ C * polyannulusWeight r.ρ r.R n := by
    simp only [scaleCoeff, norm_prod, C, polyannulusWeight, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    dsimp only [scFac]
    split_ifs with hni
    · let q : ℕ := (n i).toNat / m; let rem : ℕ := (n i).toNat % m
      have hdiv : (n i : ℝ) = (q : ℝ) * m + rem := by
        have : q * m + rem = (n i).toNat := by rw [mul_comm]; exact Nat.div_add_mod _ _
        exact_mod_cast (by omega : n i = (q : ℤ) * m + rem)
      have hR : r.R i ^ n i = ‖ϖ‖ ^ ((b i : ℝ) * q + (b i : ℝ) / m * rem) := by
        rw [(hr_eq i).2, ← Real.rpow_intCast, ← Real.rpow_mul hϖ0.le, hdiv]
        congr 1; field_simp
      have hrem : (rem : ℝ) ≤ m := le_of_lt (Nat.cast_lt.mpr (Nat.mod_lt _ hm))
      have hexp : -((es i : ℝ) + (b i : ℝ) / m) * m ≤ -((es i : ℝ) + (b i : ℝ) / m) * rem := by
        nlinarith [hes i]
      calc ‖ϖ ^ (b i * (q : ℤ) - es i * (rem : ℤ))‖
          = ‖ϖ‖ ^ ((b i : ℝ) * q - (es i : ℝ) * rem) := by rw [norm_zpow, ← Real.rpow_intCast]; push_cast; rfl
        _ = ‖ϖ‖ ^ (-((es i : ℝ) + (b i : ℝ) / m) * rem) * r.R i ^ n i := by
            rw [hR, ← Real.rpow_add hϖ0]; congr 1; ring
        _ ≤ Ci i * r.R i ^ n i :=
            mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_ge hϖ0 hϖ1.le hexp).trans (le_max_left _ _))
              (zpow_nonneg ((hr_eq i).2 ▸ Real.rpow_pos_of_pos hϖ0 _).le _)
    · let q : ℕ := (-n i).toNat / m; let rem : ℕ := (-n i).toNat % m
      have hdiv : (n i : ℝ) = -((q : ℝ) * m + rem) := by
        have : q * m + rem = (-n i).toNat := by rw [mul_comm]; exact Nat.div_add_mod _ _
        exact_mod_cast (by omega : n i = -((q : ℤ) * m + rem))
      have hρ : r.ρ i ^ n i = ‖ϖ‖ ^ (-(a i : ℝ) * q - (a i : ℝ) / m * rem) := by
        rw [(hr_eq i).1, ← Real.rpow_intCast, ← Real.rpow_mul hϖ0.le, hdiv]
        congr 1; field_simp; ring
      have hrem : (rem : ℝ) ≤ m := le_of_lt (Nat.cast_lt.mpr (Nat.mod_lt _ hm))
      have hexp : -((et i : ℝ) - (a i : ℝ) / m) * m ≤ -((et i : ℝ) - (a i : ℝ) / m) * rem := by
        nlinarith [het i]
      calc ‖ϖ ^ (-a i * (q : ℤ) - et i * (rem : ℤ))‖
          = ‖ϖ‖ ^ (-(a i : ℝ) * q - (et i : ℝ) * rem) := by rw [norm_zpow, ← Real.rpow_intCast]; push_cast; rfl
        _ = ‖ϖ‖ ^ (-((et i : ℝ) - (a i : ℝ) / m) * rem) * r.ρ i ^ n i := by
            rw [hρ, ← Real.rpow_add hϖ0]; congr 1; ring
        _ ≤ Ci i * r.ρ i ^ n i :=
            mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_ge hϖ0 hϖ1.le hexp).trans (le_max_right _ _))
              (zpow_nonneg ((hr_eq i).1 ▸ Real.rpow_pos_of_pos hϖ0 _).le _)
  have hF : _root_.MvPowerSeries.IsRestricted (fun _ : Fin (4 * g) ↦ (1 : ℝ)) F := by
    rw [_root_.MvPowerSeries.IsRestricted, Metric.tendsto_nhds]; intro ε hε
    have hf := f.tendsto_zero.eventually (gt_mem_nhds (div_pos hε hCpos))
    rw [eventually_cofinite] at hf ⊢
    refine (hf.image (ratToExp m)).subset fun t ht ↦ ?_
    have hprod : (t.prod fun _ e ↦ (1 : ℝ) ^ e) = 1 := by simp [Finsupp.prod]
    simp only [Set.mem_ofPred_eq, not_lt, dist_zero_right, norm_mul, norm_norm] at ht
    rw [hprod, norm_one, mul_one] at ht
    by_cases hred : ratReduced m t
    · refine ⟨ratFromExp m t, ?_, ratToExp_ratFromExp hm hred⟩
      have hcoeff_eq : _root_.MvPowerSeries.coeff t F =
          f.coeff (ratFromExp m t) * scaleCoeff (ratFromExp m t) := by
        change (if ratReduced m t then _ else 0) = _; simp [hred]
      have hle : ‖_root_.MvPowerSeries.coeff t F‖ ≤
          C * (‖f.coeff (ratFromExp m t)‖ * polyannulusWeight r.ρ r.R (ratFromExp m t)) := by
        rw [hcoeff_eq, norm_mul, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hscale_le _) (norm_nonneg _)
      have hle' := ht.trans hle
      simpa only [Set.mem_ofPred_eq, not_lt] using (div_le_iff₀' hCpos).mpr hle'
    · exfalso
      have h0 : _root_.MvPowerSeries.coeff t F = 0 := by change (if ratReduced m t then _ else 0) = 0; simp [hred]
      rw [h0, norm_zero] at ht; exact not_lt.mpr ht hε
  refine ⟨⟨F, hF⟩, Polyannulus.ext fun n ↦ ?_⟩
  let coeffHom : Polyannulus K g r →+ K := { toFun := (·.coeff n), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hcont : Continuous coeffHom := AddMonoidHomClass.continuous_of_bound coeffHom (polyannulusWeight r.ρ r.R n)⁻¹ fun g ↦ by
    rw [inv_mul_eq_div, le_div_iff₀ (polyannulusWeight_pos r.pos r.le n)]; exact Polyannulus.norm_coeff_mul_weight_le g n
  have hsum := (_root_.MvPowerSeries.hasSum_restrictedEval₂ (algebraMap K (Polyannulus K g r)) gen
    (fun c ↦ by simp [Polyannulus.algebraMap_eq_monomial]) hgen ⟨F, hF⟩).map coeffHom hcont
  have hterm (k : Fin g → ℤ) :
      TauCeti.Huber.weightedEvalTerm (algebraMap K (Polyannulus K g r)) gen F (ratToExp m k) =
        Polyannulus.monomial r k (f.coeff k) := by
    rw [TauCeti.Huber.weightedEvalTerm_def, hFcoeff, Polyannulus.algebraMap_eq_monomial]
    have hprod_eq : (∏ x : Fin (4 * g), gen x ^ ratToExp m k x) =
        ∏ i : Fin g, ∏ j : Fin 4, gen4 (j, i) ^ ratToExp4 m k (j, i) := by
      rw [← Fintype.prod_equiv (finProdFinEquiv (m := 4) (n := g))
          (fun p ↦ gen (finProdFinEquiv p) ^ ratToExp m k (finProdFinEquiv p))
          (fun x ↦ gen x ^ ratToExp m k x) (fun _ ↦ rfl),
        Fintype.prod_prod_type, Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [gen, ratToExp_apply, finProdFinEquiv.symm_apply_apply]
    have hcoord (i : Fin g) :
        (∏ j : Fin 4, gen4 (j, i) ^ ratToExp4 m k (j, i)) =
          Polyannulus.monomial r (Pi.single i (k i)) (scFac k i)⁻¹ := by
      rw [Fin.prod_univ_four]
      by_cases hki : 0 ≤ k i
      · have hnot : ¬ k i < 0 := by omega
        have hdiv : (↑((k i).toNat / m) : ℤ) * m + ↑((k i).toNat % m) = k i := by
          have hnat : (k i).toNat / m * m + (k i).toNat % m = (k i).toNat := by
            rw [mul_comm]; exact Nat.div_add_mod _ _
          have hz : (↑((k i).toNat / m) : ℤ) * m + ↑((k i).toNat % m) = ((k i).toNat : ℤ) := by exact_mod_cast hnat
          simpa [Int.toNat_of_nonneg hki] using hz
        simp only [ratToExp4, hki, hnot, ↓reduceIte, pow_zero, mul_one, gen4, monomial_pow,
          Polyannulus.monomial_mul, scFac]
        congr 1
        · ext j; by_cases hj : j = i
          · subst hj; simpa [add_comm] using hdiv
          · simp [hj]
        · rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hϖ_ne, ← zpow_neg]
          congr 1; ring
      · have hlt : k i < 0 := by omega
        have hdiv : -((↑((-k i).toNat / m) : ℤ) * m + ↑((-k i).toNat % m)) = k i := by
          have hnat : (-k i).toNat / m * m + (-k i).toNat % m = (-k i).toNat := by
            rw [mul_comm]; exact Nat.div_add_mod _ _
          have hz : (↑((-k i).toNat / m) : ℤ) * m + ↑((-k i).toNat % m) = ((-k i).toNat : ℤ) := by exact_mod_cast hnat
          rw [Int.toNat_of_nonneg (by omega : 0 ≤ -k i)] at hz; omega
        simp only [ratToExp4, hki, hlt, ↓reduceIte, pow_zero, one_mul, gen4, monomial_pow,
          Polyannulus.monomial_mul, scFac]
        congr 1
        · ext j; by_cases hj : j = i
          · subst hj; rw [Pi.single_eq_same]
            change (((-k j).toNat / m) • (Pi.single (M := fun _ ↦ ℤ) j (-(m : ℤ)) j) +
              ((-k j).toNat % m) • (Pi.single (M := fun _ ↦ ℤ) j (-1) j)) = k j
            simp only [Pi.single_eq_same, nsmul_eq_mul]; linarith [hdiv]
          · simp [hj]
        · rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hϖ_ne, ← zpow_neg]
          congr 1; ring
    simp_rw [hprod_eq, hcoord, monomial_prod, Polyannulus.monomial_mul, zero_add]
    have hcancel : scaleCoeff k * ∏ i : Fin g, (scFac k i)⁻¹ = 1 := by
      simp only [scaleCoeff, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ ↦ mul_inv_cancel₀ ?_
      dsimp only [scFac]; split_ifs <;> exact zpow_ne_zero _ hϖ_ne
    rw [show (∑ i : Fin g, Pi.single i (k i)) = k from funext fun j ↦ by simp, mul_assoc, hcancel, mul_one]
  have hres : coeffHom (π ⟨F, hF⟩) =
      coeffHom (TauCeti.Huber.weightedEvalTerm (algebraMap K (Polyannulus K g r)) gen F (ratToExp m n)) :=
    hsum.unique (hasSum_single (ratToExp m n) fun t ht ↦ by
      change coeffHom (TauCeti.Huber.weightedEvalTerm (algebraMap K (Polyannulus K g r)) gen F t) = 0
      by_cases hred : ratReduced m t
      · have hne : ratFromExp m t ≠ n := fun h ↦ ht (by rw [← h, ratToExp_ratFromExp hm hred])
        rw [← ratToExp_ratFromExp hm hred, hterm]
        dsimp [coeffHom]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm
      · have h0 : _root_.MvPowerSeries.coeff t F = 0 := by change (if ratReduced m t then _ else 0) = 0; simp [hred]
        rw [TauCeti.Huber.weightedEvalTerm_def, h0, map_zero, zero_mul, map_zero])
  rw [hterm n] at hres; simpa [coeffHom, Polyannulus.monomial_coeff] using hres

/-- Existence of rational-power polyannuli arbitrarily close to the unit sphere `[1 - δ, 1 + δ]`. -/
theorem exists_ratPowerRadii_around_unit {K : Type*} [NontriviallyNormedField K] {g : ℕ}
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : PolyannulusRadii g, IsRatPowerRadii K r ∧
      (∀ i, 1 - δ < r.ρ i ∧ r.ρ i < 1 ∧ 1 < r.R i ∧ r.R i < 1 + δ) := by
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := NormedField.exists_norm_lt_one K
  have hcont : ContinuousAt (fun x : ℝ ↦ ‖ϖ‖ ^ x) 0 :=
    ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl hϖ0.ne')
  have hlim1 : Tendsto (fun m : ℕ ↦ ‖ϖ‖ ^ ((1 : ℝ) / m)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using hcont.tendsto.comp h0
  have hlim2 : Tendsto (fun m : ℕ ↦ ‖ϖ‖ ^ ((-1 : ℝ) / m)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun m : ℕ ↦ (-1 : ℝ) / m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using hcont.tendsto.comp h0
  obtain ⟨m, hm1, hm_lo, hm_hi⟩ := ((eventually_ge_atTop 1).and
    ((hlim1.eventually (lt_mem_nhds (sub_lt_self 1 hδ))).and
      (hlim2.eventually (gt_mem_nhds (lt_add_of_pos_right 1 hδ))))).exists
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hρ1 : ‖ϖ‖ ^ ((1 : ℝ) / m) < 1 := Real.rpow_lt_one hϖ0.le hϖ1 (div_pos zero_lt_one hmR)
  have hR1 : 1 < ‖ϖ‖ ^ ((-1 : ℝ) / m) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hϖ0 hϖ1 (div_neg_of_neg_of_pos neg_one_lt_zero hmR)
  refine ⟨⟨fun _ ↦ ‖ϖ‖ ^ ((1 : ℝ) / m), fun _ ↦ ‖ϖ‖ ^ ((-1 : ℝ) / m),
      fun _ ↦ Real.rpow_pos_of_pos hϖ0 _, fun _ ↦ (hρ1.trans hR1).le⟩,
    ⟨ϖ, hϖ0, hϖ1, m, hm1, fun _ ↦ 1, fun _ ↦ -1, fun _ ↦ ⟨by simp, by simp⟩⟩,
    fun _ ↦ ⟨hm_lo, hρ1, hR1, hm_hi⟩⟩

end Lib.AlgebraicGeometry.Degeneration
