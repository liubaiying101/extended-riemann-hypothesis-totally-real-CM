module

public import Lib.AlgebraicGeometry.Degeneration.PolyannulusOps
public import Lib.General.Geometry.ProjectiveSpace
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Lib.AlgebraicGeometry.Degeneration.UnitTorusWeierstrass
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Multi-Dimensional Torus Identity Theorem and Box-Grid Projective Assembly
1. `unitSeq`, `polyannulus_eq_zero_of_eval_seq_zero`, `polyannulus_eq_zero_of_eval_unit_seq_zero`,
   `polyannulus_eq_zero_of_eval_sphere_seq_zero`: multi-D identity theorems on `Polyannulus K g r`.
2. `entireLaurent_isHomogeneousCoords_of_normedAlgebra`: evaluates box-assembled entire tuples over `F₁ / K`.
3. `exists_entireLaurent_of_finite_coset_boxes`: assembles finite coset-box homogeneous coordinates to `EntireLaurent K g`.
-/

@[expose] public section
noncomputable section

open Filter CategoryTheory Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Topology

namespace Lib.AlgebraicGeometry.Degeneration

section IdentityTheorem

/-- Sequence of unit-norm elements `1 + ϖ ^ (n + 1) : Kˣ` for `0 < ‖ϖ‖ < 1`. -/
def unitSeq {K : Type*} [NormedField K] [IsUltrametricDist K] (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) (n : ℕ) : Kˣ :=
  have hlt : ‖ϖ ^ (n + 1)‖ < ‖(1 : K)‖ := by rw [norm_pow, norm_one]; exact pow_lt_one₀ hϖ0.le hϖ1 (Nat.succ_ne_zero n)
  have hnorm : ‖1 + ϖ ^ (n + 1)‖ = 1 := by rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, norm_one]
  Units.mk0 (1 + ϖ ^ (n + 1)) (norm_pos_iff.mp (hnorm.symm ▸ zero_lt_one))

theorem unitSeq_coe {K : Type*} [NormedField K] [IsUltrametricDist K] (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) (n : ℕ) :
    (unitSeq ϖ hϖ0 hϖ1 n : K) = 1 + ϖ ^ (n + 1) := rfl

theorem norm_unitSeq {K : Type*} [NormedField K] [IsUltrametricDist K] (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) (n : ℕ) :
    ‖(unitSeq ϖ hϖ0 hϖ1 n : K)‖ = 1 := by
  have hlt : ‖ϖ ^ (n + 1)‖ < ‖(1 : K)‖ := by rw [norm_pow, norm_one]; exact pow_lt_one₀ hϖ0.le hϖ1 (Nat.succ_ne_zero n)
  rw [unitSeq_coe, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, norm_one]

theorem unitSeq_injective {K : Type*} [NormedField K] [IsUltrametricDist K] (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) :
    Function.Injective (unitSeq ϖ hϖ0 hϖ1) := fun n₁ n₂ h ↦ by
  have hpow : ‖ϖ‖ ^ (n₁ + 1) = ‖ϖ‖ ^ (n₂ + 1) := by simpa [unitSeq_coe, norm_pow] using congrArg (fun x : Kˣ ↦ ‖(x : K) - 1‖) h
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (pow_lt_pow_right_of_lt_one₀ hϖ0 hϖ1 (Nat.succ_lt_succ hlt)).ne' hpow
  · exact (pow_lt_pow_right_of_lt_one₀ hϖ0 hϖ1 (Nat.succ_lt_succ hlt)).ne hpow

private lemma lex_fin1_le_iff (a b : Lex (Fin 1 → ℤ)) : a ≤ b ↔ ofLex a 0 ≤ ofLex b 0 := by
  constructor
  · intro h; rcases eq_or_lt_of_le h with rfl | ⟨i, _, hi⟩; exacts [le_rfl, by fin_cases i; exact hi.le]
  · intro h; rcases eq_or_lt_of_le h with heq | hlt
    exacts [le_of_eq (ofLex.injective (funext fun i ↦ by fin_cases i; exact heq)), le_of_lt ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), hlt⟩]

private lemma exists_div_linear_of_eval_zero {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {x₀ : Kˣ} (hx₀ : ‖(x₀ : K)‖ = 1) {h : Polyannulus K 1 (PolyannulusRadii.unit 1)} (hne : h ≠ 0)
    (hzero : Polyannulus.eval (PolyannulusRadii.unit 1) (fun _ ↦ x₀) (fun _ ↦ ⟨hx₀.ge, hx₀.le⟩) h = 0) :
    ∃ q : Polyannulus K 1 (PolyannulusRadii.unit 1), q ≠ 0 ∧
      h = q * (Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ 1) 1 - Polyannulus.monomial (PolyannulusRadii.unit 1) 0 (x₀ : K)) ∧
      ofLex (Polyannulus.lexMax h) 0 = ofLex (Polyannulus.lexMax q) 0 + 1 ∧
      ofLex (Polyannulus.lexMin h) 0 = ofLex (Polyannulus.lexMin q) 0 := by
  let c₀ : Polyannulus K 0 (PolyannulusRadii.unit 0) := Polyannulus.monomial (PolyannulusRadii.unit 0) 0 (x₀ : K)
  let w : Polynomial (Polyannulus K 0 (PolyannulusRadii.unit 0)) := Polynomial.X - Polynomial.C c₀
  have hc₀_norm : ‖c₀‖ = 1 := by rw [Polyannulus.norm_monomial, hx₀, polyannulusWeight_zero, mul_one]
  have hw_deg : w.natDegree = 1 := Polynomial.natDegree_X_sub_C c₀
  have hw : w ∈ unitWeierstrassSet := by
    refine ⟨Polynomial.monic_X_sub_C c₀, fun k ↦ ?_, ?_, by simp [w, hc₀_norm]⟩
    · rcases k with _ | _ | k <;> simp [w, hc₀_norm, Polynomial.coeff_X]
    · rw [show w.coeff 0 = -c₀ by simp [w]]; exact (Polyannulus.isUnit_monomial (PolyannulusRadii.unit 0) 0 x₀.ne_zero).neg
  let lin : Polyannulus K 1 (PolyannulusRadii.unit 1) :=
    Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ 1) 1 - Polyannulus.monomial (PolyannulusRadii.unit 1) 0 (x₀ : K)
  have hu_eq : unitPolyEmbed w = lin := by
    rw [show w = Polynomial.X - Polynomial.C c₀ from rfl, map_sub, unitPolyEmbed_X, unitPolyEmbed_C]
    ext m; simp only [lin, Polyannulus.sub_coeff, Polyannulus.monomial_coeff]; have hinit : Fin.init m = 0 := Subsingleton.elim _ _
    have hterm (z : ℤ) (a : Polyannulus K 0 (PolyannulusRadii.unit 0)) :
        (unitEmbedTerm z a).coeff m = if m = (fun _ ↦ z) then a.coeff 0 else 0 := by
      change (if m (Fin.last 0) = z then a.coeff (Fin.init m) else 0) = _
      have hmeq : m = (fun _ ↦ z) ↔ m (Fin.last 0) = z := ⟨fun hm ↦ by simp [hm], fun hm ↦ funext fun i ↦ by fin_cases i; exact hm⟩
      by_cases h' : m (Fin.last 0) = z
      · rw [ite_eq_left h', ite_eq_left (hmeq.mpr h'), hinit]
      · rw [ite_eq_right h', ite_eq_right (fun hm ↦ h' (hmeq.mp hm))]
    rw [hterm 1 1, hterm 0 c₀, show (1 : Polyannulus K 0 (PolyannulusRadii.unit 0)).coeff 0 = 1 from by rw [← Polyannulus.monomial_zero_one]; simp,
      show c₀.coeff 0 = (x₀ : K) from by simp [c₀]]; rfl
  obtain ⟨q, r, hqr, hr_deg, -, -⟩ := unitWeierstrass_div hw h
  have hr_eq : unitPolyEmbed r = Polyannulus.monomial (PolyannulusRadii.unit 1) 0 ((r.coeff 0).coeff 0) := by
    ext m
    have hm_slice : (unitPolyEmbed r).coeff m = (unitSlice (m 0) (unitPolyEmbed r)).coeff (Fin.init m) := by
      change (unitPolyEmbed r).coeff m = (unitPolyEmbed r).coeff (unitSnocZ (Fin.init m) (m (Fin.last 0))); rw [unitSnocZ_init_self]
    rw [hm_slice, unitSlice_polyEmbed, Polyannulus.monomial_coeff]; have hinit : Fin.init m = 0 := Subsingleton.elim _ _
    by_cases hm0 : m = 0
    · subst hm0; simp [hinit]
    · rw [ite_eq_right hm0]; have hne0 : m 0 ≠ 0 := fun h0 ↦ hm0 (funext fun i ↦ by fin_cases i; exact h0)
      split_ifs with hge; exacts [by rw [hr_deg (m 0).toNat (by omega), Polyannulus.zero_coeff], rfl]
  have hr_val : (r.coeff 0).coeff 0 = 0 := by
    have hev := congrArg (Polyannulus.eval (PolyannulusRadii.unit 1) (fun _ ↦ x₀) (fun _ ↦ ⟨hx₀.ge, hx₀.le⟩)) hqr
    rw [hzero, map_add, map_mul, hu_eq, hr_eq, show Polyannulus.eval (PolyannulusRadii.unit 1) (fun _ ↦ x₀)
      (fun _ ↦ ⟨hx₀.ge, hx₀.le⟩) lin = 0 by simp [lin, evalChar], mul_zero, zero_add, Polyannulus.eval_monomial] at hev
    simpa [evalChar] using hev.symm
  have hmul : h = q * lin := by
    rw [hqr, hu_eq, hr_eq, hr_val, show Polyannulus.monomial (PolyannulusRadii.unit 1) 0 (0 : K) = 0 from Polyannulus.ext fun _ ↦ by simp, add_zero]
  have hlin_norm : ‖lin‖ = 1 := hu_eq ▸ norm_unitPolyEmbed_eq_one_of_mem hw
  have hlin_ne : lin ≠ 0 := fun h0 ↦ by simp [h0] at hlin_norm
  have hq_ne : q ≠ 0 := fun hq0 ↦ hne (by rw [hmul, hq0, zero_mul])
  have hdom_mem : ∀ m ∈ Polyannulus.dominantExponents lin, m 0 = 0 ∨ m 0 = 1 := fun m hm ↦ by
    by_contra hnot; push Not at hnot
    have hcoeff : lin.coeff m = 0 := by
      simp only [lin, Polyannulus.sub_coeff, Polyannulus.monomial_coeff]
      rw [ite_eq_right (fun h1 ↦ hnot.2 (congrFun h1 0)), ite_eq_right (fun h0 ↦ hnot.1 (congrFun h0 0)), sub_self]
    change ‖lin.coeff m‖ * polyannulusWeight _ _ m = ‖lin‖ at hm
    rw [hlin_norm, polyannulusWeight_one, mul_one, hcoeff, norm_zero] at hm; exact zero_ne_one hm
  have h1_dom : (fun _ : Fin 1 ↦ (1 : ℤ)) ∈ Polyannulus.dominantExponents lin := by
    change ‖lin.coeff (fun _ ↦ 1)‖ * polyannulusWeight _ _ _ = ‖lin‖; rw [hlin_norm, polyannulusWeight_one, mul_one]
    have h10 : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0); simp [lin, h10]
  have h0_dom : (0 : Fin 1 → ℤ) ∈ Polyannulus.dominantExponents lin := by
    change ‖lin.coeff 0‖ * polyannulusWeight _ _ _ = ‖lin‖; rw [hlin_norm, polyannulusWeight_one, mul_one]
    have h01 : (0 : Fin 1 → ℤ) ≠ (fun _ ↦ 1) := fun h0 ↦ zero_ne_one (congrFun h0 0); simp [lin, h01, hx₀]
  have hmax_lin : ofLex (Polyannulus.lexMax lin) 0 = 1 := by
    have hge : 1 ≤ ofLex (Polyannulus.lexMax lin) 0 := (lex_fin1_le_iff _ _).mp (Polyannulus.le_lexMax hlin_ne h1_dom)
    rcases hdom_mem _ (Polyannulus.ofLex_lexMax_mem hlin_ne) with h0 | h1 <;> omega
  have hmin_lin : ofLex (Polyannulus.lexMin lin) 0 = 0 := by
    have hle : ofLex (Polyannulus.lexMin lin) 0 ≤ 0 := (lex_fin1_le_iff _ _).mp (Polyannulus.lexMin_le hlin_ne h0_dom)
    rcases hdom_mem _ (Polyannulus.ofLex_lexMin_mem hlin_ne) with h0 | h1 <;> omega
  have hmax : ofLex (Polyannulus.lexMax h) 0 = ofLex (Polyannulus.lexMax q) 0 + ofLex (Polyannulus.lexMax lin) 0 :=
    congrArg (fun v : Lex (Fin 1 → ℤ) ↦ ofLex v 0) (hmul ▸ Polyannulus.lexMax_mul_sphere hq_ne hlin_ne)
  have hmin : ofLex (Polyannulus.lexMin h) 0 = ofLex (Polyannulus.lexMin q) 0 + ofLex (Polyannulus.lexMin lin) 0 :=
    congrArg (fun v : Lex (Fin 1 → ℤ) ↦ ofLex v 0) (hmul ▸ Polyannulus.lexMin_mul_sphere hq_ne hlin_ne)
  exact ⟨q, hq_ne, hmul, by rw [hmax, hmax_lin], by rw [hmin, hmin_lin, add_zero]⟩

private lemma polyannulus_eq_zero_of_eval_seq_zero_one {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (S : ℕ → Kˣ) (hS_inj : Function.Injective S) (hS_norm : ∀ n, ‖(S n : K)‖ = 1)
    (h : Polyannulus K 1 (PolyannulusRadii.unit 1))
    (hh : ∀ n : ℕ, Polyannulus.eval (PolyannulusRadii.unit 1) (fun _ ↦ S n) (fun _ ↦ ⟨(hS_norm n).ge, (hS_norm n).le⟩) h = 0) :
    h = 0 := by
  suffices key : ∀ d : ℕ, ∀ (S' : ℕ → Kˣ), Function.Injective S' → ∀ (hS_norm' : ∀ n, ‖(S' n : K)‖ = 1),
      ∀ (h' : Polyannulus K 1 (PolyannulusRadii.unit 1)) (_hne : h' ≠ 0),
        (ofLex (Polyannulus.lexMax h') 0 - ofLex (Polyannulus.lexMin h') 0).toNat = d →
        (∀ n : ℕ, Polyannulus.eval (PolyannulusRadii.unit 1) (fun _ ↦ S' n) (fun _ ↦ ⟨(hS_norm' n).ge, (hS_norm' n).le⟩) h' = 0) → False by
    by_contra hne; exact key _ S hS_inj hS_norm h hne rfl hh
  intro d; induction d with
  | zero =>
    intro S' _ hS_norm' h' hne hd hh'
    obtain ⟨q, hq_ne, -, hmax, hmin⟩ := exists_div_linear_of_eval_zero (hS_norm' 0) hne (hh' 0)
    have hle := (lex_fin1_le_iff _ _).mp (Polyannulus.lexMin_le_lexMax hq_ne); omega
  | succ d ih =>
    intro S' hS_inj' hS_norm' h' hne hd hh'
    obtain ⟨q, hq_ne, hmul, hmax, hmin⟩ := exists_div_linear_of_eval_zero (hS_norm' 0) hne (hh' 0)
    have hle := (lex_fin1_le_iff _ _).mp (Polyannulus.lexMin_le_lexMax hq_ne)
    refine ih (fun n ↦ S' (n + 1)) (fun a b hab ↦ Nat.succ.inj (hS_inj' hab)) (fun n ↦ hS_norm' (n + 1)) q hq_ne (by omega) fun n ↦ ?_
    have hev := hh' (n + 1); rw [hmul, map_mul, map_sub, Polyannulus.eval_monomial, Polyannulus.eval_monomial] at hev
    exact (mul_eq_zero.mp (by simpa [evalChar] using hev)).resolve_right
      (sub_ne_zero.mpr fun heq ↦ hS_inj'.ne (Nat.succ_ne_zero n) (Units.ext heq))

/-- Multi-dimensional identity theorem on `Polyannulus K g (unit g)` for any injective sequence `S : ℕ → Kˣ` with `‖S n‖ = 1`. -/
theorem polyannulus_eq_zero_of_eval_seq_zero {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} (S : ℕ → Kˣ) (hS_inj : Function.Injective S) (hS_norm : ∀ n, ‖(S n : K)‖ = 1)
    (f : Polyannulus K g (PolyannulusRadii.unit g))
    (hf : ∀ n : Fin g → ℕ, Polyannulus.eval (PolyannulusRadii.unit g) (fun i ↦ S (n i))
      (fun i ↦ ⟨(hS_norm (n i)).ge, (hS_norm (n i)).le⟩) f = 0) : f = 0 := by
  induction g with
  | zero =>
    have h0 := hf Fin.elim0
    rw [Polyannulus.eval_apply, tsum_eq_single (0 : Fin 0 → ℤ) (fun m hm ↦ absurd (Subsingleton.elim m 0) hm)] at h0
    simp only [Algebra.algebraMap_self_apply, evalChar_zero, Units.val_one, mul_one] at h0
    exact Polyannulus.ext fun m ↦ by rw [Subsingleton.elim m 0, h0]; rfl
  | succ g ih =>
    have hslice_zero : ∀ k : ℤ, unitSlice k f = 0 := fun k ↦ ih (unitSlice k f) fun m ↦ by
      let x_init : Fin g → Kˣ := fun i ↦ S (m i)
      have hx_init : ∀ i, (PolyannulusRadii.unit g).ρ i ≤ ‖(x_init i : K)‖ ∧ ‖(x_init i : K)‖ ≤ (PolyannulusRadii.unit g).R i :=
        fun i ↦ ⟨(hS_norm (m i)).ge, (hS_norm (m i)).le⟩
      let h1 : Polyannulus K 1 (PolyannulusRadii.unit 1) :=
        ⟨fun a ↦ Polyannulus.eval (PolyannulusRadii.unit g) x_init hx_init (unitSlice (a 0) f),
         tendsto_const_nhds.squeeze ((tendsto_unitSlice_zero f).comp
           (Function.Injective.tendsto_cofinite fun a b hab ↦ funext fun i ↦ by fin_cases i; exact hab))
           (fun a ↦ mul_nonneg (norm_nonneg _) (polyannulusWeight_pos (PolyannulusRadii.unit 1).pos (PolyannulusRadii.unit 1).le a).le)
           fun a ↦ by simpa [PolyannulusRadii.unit, polyannulusWeight_one] using Polyannulus.norm_eval_le _ x_init hx_init (unitSlice (a 0) f)⟩
      have hh1 : h1 = 0 := polyannulus_eq_zero_of_eval_seq_zero_one S hS_inj hS_norm h1 fun j ↦ by
        let n : Fin (g + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) m j
        have hsnoc : (fun i : Fin (g + 1) ↦ S (n i)) = Fin.snoc (α := fun _ ↦ Kˣ) x_init (S j) :=
          funext fun i ↦ Fin.lastCases (by simp [n]) (fun l ↦ by simp [n, x_init]) i
        let e : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) := (Equiv.prodComm ℤ (Fin g → ℤ)).trans (unitSnocAddEquiv g).toEquiv
        have hS_prod : Summable fun p : ℤ × (Fin g → ℤ) ↦ algebraMap K K (f.coeff (e p)) * (evalChar (e p) (fun i ↦ S (n i))).val :=
          e.summable_iff.mpr (Polyannulus.summable_evalTerm _ (fun i ↦ S (n i)) (fun i ↦ ⟨(hS_norm (n i)).ge, (hS_norm (n i)).le⟩) f)
        have hev_eq : Polyannulus.eval (PolyannulusRadii.unit 1) (fun _ ↦ S j) (fun _ ↦ ⟨(hS_norm j).ge, (hS_norm j).le⟩) h1 =
            Polyannulus.eval (PolyannulusRadii.unit (g + 1)) (fun i ↦ S (n i)) (fun i ↦ ⟨(hS_norm (n i)).ge, (hS_norm (n i)).le⟩) f := by
          rw [Polyannulus.eval_apply, Polyannulus.eval_apply, ← e.tsum_eq,
            hS_prod.tsum_prod' fun l ↦ hS_prod.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2, ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
          refine tsum_congr fun l ↦ ?_
          change Polyannulus.eval _ x_init hx_init (unitSlice l f) * (evalChar (fun _ ↦ l) (fun _ ↦ S j)).val = _
          rw [Polyannulus.eval_apply, ← tsum_mul_right]; refine tsum_congr fun a ↦ ?_
          have hch : evalChar (e (l, a)) (fun i ↦ S (n i)) = evalChar a x_init * S j ^ l := by
            rw [hsnoc, evalChar, Fin.prod_univ_castSucc]; congr 1
            · exact Finset.prod_congr rfl fun i _ ↦ by simp [e, unitSnocAddEquiv, unitSnocZ_castSucc]
            · simp [e, unitSnocAddEquiv, unitSnocZ_last]
          rw [hch, Units.val_mul, show (evalChar (fun _ : Fin 1 ↦ l) (fun _ ↦ S j)).val = (S j ^ l).val by simp [evalChar]]
          change f.coeff (unitSnocZ a l) * (evalChar a x_init).val * (S j ^ l).val =
            f.coeff (unitSnocZ a l) * ((evalChar a x_init).val * (S j ^ l).val); ring
        exact hev_eq.trans (hf n)
      exact congrArg (fun p : Polyannulus K 1 (PolyannulusRadii.unit 1) ↦ p.coeff (fun _ ↦ k)) hh1
    exact Polyannulus.ext fun n ↦ by
      rw [← unitSnocZ_init_self n]; change (unitSlice (n (Fin.last g)) f).coeff (Fin.init n) = 0
      rw [hslice_zero (n (Fin.last g)), Polyannulus.zero_coeff]

/-- **Multi-D identity theorem on `Polyannulus K g (unit g)`**: vanishing on `unitSeq ϖ` grid implies `f = 0`. -/
theorem polyannulus_eq_zero_of_eval_unit_seq_zero {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) {g : ℕ} (f : Polyannulus K g (PolyannulusRadii.unit g))
    (hf : ∀ n : Fin g → ℕ, Polyannulus.eval (PolyannulusRadii.unit g) (fun i ↦ unitSeq ϖ hϖ0 hϖ1 (n i))
      (fun i ↦ ⟨(norm_unitSeq ϖ hϖ0 hϖ1 (n i)).ge, (norm_unitSeq ϖ hϖ0 hϖ1 (n i)).le⟩) f = 0) : f = 0 :=
  polyannulus_eq_zero_of_eval_seq_zero (unitSeq ϖ hϖ0 hϖ1) (unitSeq_injective ϖ hϖ0 hϖ1) (norm_unitSeq ϖ hϖ0 hϖ1) f hf

/-- **Sphere-grid identity theorem on `Polyannulus K g r`**: vanishing on `a * unitSeq ϖ` grid implies `f = 0`. -/
theorem polyannulus_eq_zero_of_eval_sphere_seq_zero {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) {g : ℕ} {r : PolyannulusRadii g}
    (a : Fin g → Kˣ) (ha : ∀ i, r.ρ i ≤ ‖(a i : K)‖ ∧ ‖(a i : K)‖ ≤ r.R i) (f : Polyannulus K g r)
    (hf : ∀ n : Fin g → ℕ, Polyannulus.eval r (fun i ↦ a i * unitSeq ϖ hϖ0 hϖ1 (n i))
      (fun i ↦ by rw [Units.val_mul, norm_mul, norm_unitSeq, mul_one]; exact ha i) f = 0) : f = 0 := by
  have hle : (PolyannulusRadii.unit g).scaleUnits a ≤ r := fun i ↦ by simpa [PolyannulusRadii.scale, PolyannulusRadii.unit] using ha i
  have htr : Polyannulus.translate a (PolyannulusRadii.unit g) (Polyannulus.restrict hle f) = 0 :=
    polyannulus_eq_zero_of_eval_unit_seq_zero ϖ hϖ0 hϖ1 _ fun n ↦ by rw [Polyannulus.eval_translate, Polyannulus.eval_restrict]; exact hf n
  exact Polyannulus.restrict_injective hle ((Polyannulus.translate a (PolyannulusRadii.unit g)).injective (htr.trans (map_zero _).symm))

end IdentityTheorem
section BoxGridAssembly

/-- Any two homogeneous coordinate vectors of the same point over a field cross-multiply equally. -/
theorem isHomogeneousCoords_cross_mul_eq {K κ : Type} [Field K] {X : Scheme}
    {L : New.LineBundle X κ} {t : Spec (CommRingCat.of K) ⟶ X} {v w : κ → K}
    (hv : L.IsHomogeneousCoords t v) (hw : L.IsHomogeneousCoords t w) (j₁ j₂ : κ) : v j₁ * w j₂ = v j₂ * w j₁ := by
  obtain ⟨i, hi⟩ := L.exists_landsIn t
  have hvi : IsUnit (v i) := (hv.landsIn_iff_isUnit i).mp hi; have hwi : IsUnit (w i) := (hw.landsIn_iff_isUnit i).mp hi
  rw [← hv.transition_mul_eq hvi j₁, ← hv.transition_mul_eq hvi j₂, ← hw.transition_mul_eq hwi j₁, ← hw.transition_mul_eq hwi j₂]; ring

/-- Scaling `unitBox q 0` by `π₁ ^ k i * (w.1 i)⁻¹` (`‖π₁‖ = q`, `‖w.1 i‖ = 1`) yields `unitBox q k`. -/
theorem unitBox_zero_scale_unit_eq {K : Type*} [NormedField K] {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {g : ℕ} {π₁ : Kˣ} (hπ₁ : ‖(π₁ : K)‖ = q) (k : Fin g → ℤ) (w : unitTorusSubgroup K g) :
    (unitBox q hq0 hq1 (0 : Fin g → ℤ)).scale (fun i ↦ ‖((π₁ ^ k i * (w.1 i)⁻¹ : Kˣ) : K)‖)
      (fun i ↦ norm_pos_iff.mpr (π₁ ^ k i * (w.1 i)⁻¹).ne_zero) = unitBox q hq0 hq1 k := by
  ext i <;> simp [PolyannulusRadii.scale, unitBox, boxRadii, Units.val_mul, Units.val_zpow_eq_zpow_val,
    Units.val_inv_eq_inv_val, norm_mul, norm_zpow, norm_inv, hπ₁, w.2 i, zpow_add_one₀ hq0.ne']

private lemma exists_unitBox_mem {K : Type*} [NormedField K] {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {g : ℕ} (x : Fin g → Kˣ) :
    ∃ k : Fin g → ℤ, ∀ i, (unitBox q hq0 hq1 k).ρ i ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ (unitBox q hq0 hq1 k).R i := by
  refine ⟨fun i ↦ ⌊Real.log ‖(x i : K)‖ / Real.log q⌋, fun i ↦ ?_⟩
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1; have hxi : 0 < ‖(x i : K)‖ := norm_pos_iff.mpr (x i).ne_zero
  set k : ℤ := ⌊Real.log ‖(x i : K)‖ / Real.log q⌋; refine ⟨?_, ?_⟩
  · change q ^ (k + 1) ≤ ‖(x i : K)‖; rw [← Real.log_le_log_iff (zpow_pos hq0 _) hxi, Real.log_zpow, Int.cast_add, Int.cast_one]
    exact le_of_lt ((mul_lt_mul_of_neg_right (Int.lt_floor_add_one _) hlogq).trans_eq (div_mul_cancel₀ _ hlogq.ne))
  · change ‖(x i : K)‖ ≤ q ^ k; rw [← Real.log_le_log_iff hxi (zpow_pos hq0 _), Real.log_zpow]
    exact (div_mul_cancel₀ _ hlogq.ne).symm.trans_le (mul_le_mul_of_nonpos_right (Int.floor_le _) hlogq.le)

private lemma isHomogeneousCoords_box_scale {K F₁ κ : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁] [NormedAlgebra K F₁]
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {g : ℕ} (π₁ : Kˣ) (hπ₁ : ‖(π₁ : K)‖ = q)
    {A : Over (Spec (CommRingCat.of F₁))} [GrpObj A] {L : New.LineBundle A.left κ}
    {u : (Fin g → F₁ˣ) →* (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ A)} {pν : Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ A}
    {Gν : κ → Polyannulus K g (unitBox q hq0 hq1 0)}
    (hG : ∀ (x : Fin g → F₁ˣ) (hx : ∀ i, (unitBox q hq0 hq1 0).ρ i ≤ ‖(x i : F₁)‖ ∧ ‖(x i : F₁)‖ ≤ (unitBox q hq0 hq1 0).R i),
      L.IsHomogeneousCoords (pν * u x).left (fun j ↦ Polyannulus.eval (L := F₁) (unitBox q hq0 hq1 0) x hx (Gν j)))
    (k : Fin g → ℤ) (w : unitTorusSubgroup K g)
    (hνw : u (Units.map (algebraMap K F₁ : K →* F₁) ∘ fun i ↦ π₁ ^ k i) = pν * u (Units.map (algebraMap K F₁ : K →* F₁) ∘ w.1))
    (x : Fin g → F₁ˣ) (hx : ∀ i, (unitBox q hq0 hq1 k).ρ i ≤ ‖(x i : F₁)‖ ∧ ‖(x i : F₁)‖ ≤ (unitBox q hq0 hq1 k).R i) :
    L.IsHomogeneousCoords (u x).left fun j ↦ Polyannulus.eval (L := F₁) (unitBox q hq0 hq1 k) x hx
      (Polyannulus.restrict (unitBox_zero_scale_unit_eq hq0 hq1 hπ₁ k w).ge
        (Polyannulus.scaleEquiv (fun i ↦ π₁ ^ k i * (w.1 i)⁻¹) (unitBox q hq0 hq1 0) (Gν j))) := by
  let a : Fin g → Kˣ := fun i ↦ π₁ ^ k i * (w.1 i)⁻¹; let hle := (unitBox_zero_scale_unit_eq hq0 hq1 hπ₁ k w).ge
  have hx_sc : ∀ i, ((unitBox q hq0 hq1 0).scaleUnits a).ρ i ≤ ‖(x i : F₁)‖ ∧ ‖(x i : F₁)‖ ≤ ((unitBox q hq0 hq1 0).scaleUnits a).R i :=
    fun i ↦ ⟨(hle i).1.trans (hx i).1, (hx i).2.trans (hle i).2⟩
  let y : Fin g → F₁ˣ := (Units.map (algebraMap K F₁ : K →* F₁) ∘ a)⁻¹ * x
  have hy : ∀ i, (unitBox q hq0 hq1 0).ρ i ≤ ‖(y i : F₁)‖ ∧ ‖(y i : F₁)‖ ≤ (unitBox q hq0 hq1 0).R i := fun i ↦ by
    have hai : 0 < ‖(a i : K)‖ := norm_pos_iff.mpr (a i).ne_zero
    simpa [y, PolyannulusRadii.scale, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv,
      norm_algebraMap', inv_mul_le_iff₀ hai, le_inv_mul_iff₀ hai] using hx_sc i
  have hpt : pν * u y = u x := by
    have hy' : y = (Units.map (algebraMap K F₁ : K →* F₁) ∘ w.1) * ((Units.map (algebraMap K F₁ : K →* F₁) ∘ fun i ↦ π₁ ^ k i)⁻¹ * x) :=
      funext fun i ↦ by simp [y, a, map_mul, mul_assoc]
    rw [hy', map_mul, ← mul_assoc, ← hνw, ← map_mul, mul_inv_cancel_left]
  have hfix : (fun i ↦ Units.map (algebraMap K F₁ : K →* F₁) (a i) * y i) = x := funext fun i ↦ by simp [y]
  have hev : (fun j ↦ Polyannulus.eval (L := F₁) (unitBox q hq0 hq1 k) x hx
      (Polyannulus.restrict hle (Polyannulus.scaleEquiv a (unitBox q hq0 hq1 0) (Gν j)))) =
      fun j ↦ Polyannulus.eval (L := F₁) (unitBox q hq0 hq1 0) y hy (Gν j) := funext fun j ↦ by
    rw [Polyannulus.eval_restrict]
    have h1 := Polyannulus.eval_translate (L := F₁) a (unitBox q hq0 hq1 0) y hy (Polyannulus.scaleEquiv a (unitBox q hq0 hq1 0) (Gν j))
    rw [show Polyannulus.translate a _ (Polyannulus.scaleEquiv a _ (Gν j)) = Gν j from (Polyannulus.translate a _).apply_symm_apply _] at h1
    have hcongr (x₁ x₂ : Fin g → F₁ˣ) (hx₁ : _) (hx₂ : _) (h : x₁ = x₂) :
        Polyannulus.eval (L := F₁) ((unitBox q hq0 hq1 0).scaleUnits a) x₁ hx₁ (Polyannulus.scaleEquiv a _ (Gν j)) =
          Polyannulus.eval (L := F₁) ((unitBox q hq0 hq1 0).scaleUnits a) x₂ hx₂ (Polyannulus.scaleEquiv a _ (Gν j)) := by subst h; rfl
    exact (hcongr _ _ _ _ hfix.symm).trans h1.symm
  rw [hev, ← hpt]; exact hG y hy

/-- Evaluating a box-assembled entire tuple `F : κ → EntireLaurent K g` over any complete
ultrametric normed field extension `F₁ / K` gives homogeneous coordinates at every `x : Fin g → F₁ˣ`. -/
theorem entireLaurent_isHomogeneousCoords_of_normedAlgebra {K F₁ κ : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁] [NormedAlgebra K F₁]
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {g N : ℕ} (π₁ : Kˣ) (hπ₁ : ‖(π₁ : K)‖ = q)
    (A : Over (Spec (CommRingCat.of F₁))) [GrpObj A] (L : New.LineBundle A.left κ)
    (u : (Fin g → F₁ˣ) →* (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ A)) (p : Fin N → (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ A))
    (G : Fin N → κ → Polyannulus K g (unitBox q hq0 hq1 0))
    (hG_coords : ∀ (ν : Fin N) (x : Fin g → F₁ˣ)
      (hx : ∀ i, (unitBox q hq0 hq1 0).ρ i ≤ ‖(x i : F₁)‖ ∧ ‖(x i : F₁)‖ ≤ (unitBox q hq0 hq1 0).R i),
      L.IsHomogeneousCoords (p ν * u x).left (fun j ↦ Polyannulus.eval (L := F₁) (unitBox q hq0 hq1 0) x hx (G ν j)))
    (F : κ → EntireLaurent K g)
    (hF_box : ∀ k : Fin g → ℤ, ∃ (ν : Fin N) (w : unitTorusSubgroup K g) (u_box : (Polyannulus K g (unitBox q hq0 hq1 k))ˣ),
      u (Units.map (algebraMap K F₁ : K →* F₁) ∘ fun i ↦ π₁ ^ k i) = p ν * u (Units.map (algebraMap K F₁ : K →* F₁) ∘ w.1) ∧
      ∀ j : κ, (F j).toPolyannulus (unitBox q hq0 hq1 k) = (u_box : Polyannulus K g (unitBox q hq0 hq1 k)) *
        Polyannulus.restrict (unitBox_zero_scale_unit_eq hq0 hq1 hπ₁ k w).ge
          (Polyannulus.scaleEquiv (fun i ↦ π₁ ^ k i * (w.1 i)⁻¹) (unitBox q hq0 hq1 0) (G ν j))) (x : Fin g → F₁ˣ) :
    L.IsHomogeneousCoords (u x).left (fun j ↦ EntireLaurent.eval (K := K) (L := F₁) x (F j)) := by
  obtain ⟨k, hx⟩ := exists_unitBox_mem hq0 hq1 x; obtain ⟨ν, w, u_box, hνw, hu_box⟩ := hF_box k
  let c : F₁ := Polyannulus.eval (L := F₁) (unitBox q hq0 hq1 k) x hx (u_box : Polyannulus K g _)
  have hev : (fun j ↦ EntireLaurent.eval (K := K) (L := F₁) x (F j)) =
      c • fun j ↦ Polyannulus.eval (L := F₁) (unitBox q hq0 hq1 k) x hx
        (Polyannulus.restrict (unitBox_zero_scale_unit_eq hq0 hq1 hπ₁ k w).ge
          (Polyannulus.scaleEquiv (fun i ↦ π₁ ^ k i * (w.1 i)⁻¹) (unitBox q hq0 hq1 0) (G ν j))) := funext fun j ↦ by
    have hsph : PolyannulusRadii.sphere (fun i ↦ ‖(x i : F₁)‖) (fun i ↦ norm_pos_iff.mpr (x i).ne_zero) ≤ unitBox q hq0 hq1 k := hx
    change Polyannulus.eval (L := F₁) _ x (fun _ ↦ ⟨le_rfl, le_rfl⟩) (Polyannulus.restrict hsph ((F j).toPolyannulus _)) = _
    rw [Polyannulus.eval_restrict, hu_box j, map_mul]; rfl
  rw [hev]; exact (isHomogeneousCoords_box_scale hq0 hq1 π₁ hπ₁ (hG_coords ν) k w hνw x hx).smul
    (u_box.isUnit.map (Polyannulus.eval (L := F₁) (unitBox q hq0 hq1 k) x hx))

/-- **Box-grid projective assembly to `EntireLaurent K g`**: assembles finite coset-box homogeneous
coordinate tuples on `unitBox q 0` into global `F : κ → EntireLaurent K g` spanning `⊤` on every
`symmBox`, giving homogeneous coordinates of `(u x).left` on `(Kˣ)^g`, and matching scaled `G ν` up
to a unit on every `unitBox q k`. -/
theorem exists_entireLaurent_of_finite_coset_boxes
    {K κ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Fintype κ]
    (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) {m_rat : ℕ} (hm_rat : 0 < m_rat)
    (π₁ : Kˣ) (hπ₁ : ‖(π₁ : K)‖ = ‖ϖ‖ ^ (1 / (m_rat : ℝ)))
    {g N : ℕ} (A : Over (Spec (CommRingCat.of K))) [GrpObj A] (L : New.LineBundle A.left κ)
    (u : (Fin g → Kˣ) →* (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ A)) (p : Fin N → (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ A))
    (hcoset : ∀ k : Fin g → ℤ, ∃ (ν : Fin N) (w : unitTorusSubgroup K g), u (fun i ↦ π₁ ^ k i) = p ν * u w.1)
    (G : Fin N → κ → Polyannulus K g (unitBox (‖ϖ‖ ^ (1 / (m_rat : ℝ)))
      (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) 0))
    (hG_span : ∀ ν, Ideal.span (Set.range (G ν)) = ⊤)
    (hG_coords : ∀ (ν : Fin N) (x : Fin g → Kˣ)
      (hx : ∀ i, (unitBox (‖ϖ‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _)
        (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) 0).ρ i ≤ ‖(x i : K)‖ ∧
        ‖(x i : K)‖ ≤ (unitBox (‖ϖ‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _)
          (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) 0).R i),
      L.IsHomogeneousCoords (p ν * u x).left (fun j ↦ Polyannulus.eval _ x hx (G ν j))) :
    let q := ‖ϖ‖ ^ (1 / (m_rat : ℝ))
    have hq0 : 0 < q := Real.rpow_pos_of_pos hϖ0 _; have hq1 : q < 1 := Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)
    ∃ F : κ → EntireLaurent K g,
      (∀ N_box : ℕ, 1 ≤ N_box → Ideal.span (Set.range fun j ↦ (F j).toPolyannulus (symmBox q hq0 hq1 g N_box)) = ⊤) ∧
      (∀ x : Fin g → Kˣ, L.IsHomogeneousCoords (u x).left (fun j ↦ EntireLaurent.eval x (F j))) ∧
      (∀ k : Fin g → ℤ, ∃ (ν : Fin N) (w : unitTorusSubgroup K g) (u_box : (Polyannulus K g (unitBox q hq0 hq1 k))ˣ),
        u (fun i ↦ π₁ ^ k i) = p ν * u w.1 ∧
        ∀ j : κ, (F j).toPolyannulus (unitBox q hq0 hq1 k) = (u_box : Polyannulus K g (unitBox q hq0 hq1 k)) *
          Polyannulus.restrict (unitBox_zero_scale_unit_eq hq0 hq1 hπ₁ k w).ge
            (Polyannulus.scaleEquiv (fun i ↦ π₁ ^ k i * (w.1 i)⁻¹) (unitBox q hq0 hq1 0) (G ν j))) := by
  let q := ‖ϖ‖ ^ (1 / (m_rat : ℝ))
  have hq0 : 0 < q := Real.rpow_pos_of_pos hϖ0 _; have hq1 : q < 1 := Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)
  have hπ₁' : ‖(π₁ : K)‖ = q := hπ₁; choose ν w hνw using hcoset
  let F_box (k : Fin g → ℤ) (j : κ) : Polyannulus K g (unitBox q hq0 hq1 k) :=
    Polyannulus.restrict (unitBox_zero_scale_unit_eq hq0 hq1 hπ₁ k (w k)).ge
      (Polyannulus.scaleEquiv (fun i ↦ π₁ ^ k i * ((w k).1 i)⁻¹) (unitBox q hq0 hq1 0) (G (ν k) j))
  have hF_span (k : Fin g → ℤ) : Ideal.span (Set.range (F_box k)) = ⊤ := by
    change Ideal.span (Set.range (⇑(Polyannulus.restrict _) ∘ fun j ↦ Polyannulus.scaleEquiv _ (unitBox q hq0 hq1 0) (G (ν k) j))) = ⊤
    rw [Set.range_comp, ← Ideal.map_span, Polyannulus.ideal_span_scaleEquiv_eq_top _ _ _ (hG_span (ν k)), Ideal.map_top]
  have hF_coords (k : Fin g → ℤ) (x : Fin g → Kˣ)
      (hx : ∀ i, (unitBox q hq0 hq1 k).ρ i ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ (unitBox q hq0 hq1 k).R i) :=
    isHomogeneousCoords_box_scale hq0 hq1 π₁ hπ₁ (hG_coords (ν k)) k (w k) (by simpa [Algebra.algebraMap_self] using hνw k) x hx
  obtain ⟨F, hF_box, hF_symm⟩ := exists_entireLaurent_of_box_grid ϖ hϖ0 hϖ1 hm_rat F_box hF_span fun k i j₁ j₂ ↦ by
    let h_adj := unitBox_adj_h (hq0 := hq0) (hq1 := hq1) k i; let h_neq := unitBox_adj_hneq (hq0 := hq0) (hq1 := hq1) k i
    have ha_ov : ∀ l : Fin g, (PolyannulusRadii.glueOverlap h_adj h_neq).ρ l ≤ ‖((π₁ ^ k l : Kˣ) : K)‖ ∧
        ‖((π₁ ^ k l : Kˣ) : K)‖ ≤ (PolyannulusRadii.glueOverlap h_adj h_neq).R l := fun l ↦ by
      change (unitBox q hq0 hq1 (Function.update k i (k i - 1))).ρ l ≤ ‖((π₁ ^ k l : Kˣ) : K)‖ ∧
        ‖((π₁ ^ k l : Kˣ) : K)‖ ≤ (unitBox q hq0 hq1 k).R l
      rw [Units.val_zpow_eq_zpow_val, norm_zpow, hπ₁']; rcases eq_or_ne l i with rfl | hl
      · simp [unitBox, boxRadii]
      · simp only [unitBox, boxRadii, Function.update_of_ne hl]
        exact ⟨zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (le_add_of_nonneg_right zero_le_one), le_rfl⟩
    refine sub_eq_zero.mp (polyannulus_eq_zero_of_eval_sphere_seq_zero ϖ hϖ0 hϖ1 (fun l ↦ π₁ ^ k l) ha_ov _ fun n ↦ ?_)
    have hL := PolyannulusRadii.glueOverlap_le_left h_adj h_neq; have hR := PolyannulusRadii.glueOverlap_le_right h_adj h_neq
    have hx_ov (l : Fin g) : (PolyannulusRadii.glueOverlap h_adj h_neq).ρ l ≤ ‖((π₁ ^ k l * unitSeq ϖ hϖ0 hϖ1 (n l) : Kˣ) : K)‖ ∧
        ‖((π₁ ^ k l * unitSeq ϖ hϖ0 hϖ1 (n l) : Kˣ) : K)‖ ≤ (PolyannulusRadii.glueOverlap h_adj h_neq).R l := by
      rw [Units.val_mul, norm_mul, norm_unitSeq, mul_one]; exact ha_ov l
    rw [map_sub, map_mul, map_mul, Polyannulus.eval_restrict, Polyannulus.eval_restrict,
      Polyannulus.eval_restrict, Polyannulus.eval_restrict, sub_eq_zero]
    exact isHomogeneousCoords_cross_mul_eq
      (hF_coords k _ fun l ↦ ⟨(hL l).1.trans (hx_ov l).1, (hx_ov l).2.trans (hL l).2⟩)
      (hF_coords (Function.update k i (k i - 1)) _ fun l ↦ ⟨(hR l).1.trans (hx_ov l).1, (hx_ov l).2.trans (hR l).2⟩) j₁ j₂
  refine ⟨F, hF_symm, fun x ↦ entireLaurent_isHomogeneousCoords_of_normedAlgebra hq0 hq1 π₁ hπ₁ A L u p G hG_coords F
    (fun k ↦ let ⟨u_box, hu_box⟩ := hF_box k; ⟨ν k, w k, u_box, by simpa [Algebra.algebraMap_self] using hνw k, hu_box⟩) x,
    fun k ↦ let ⟨u_box, hu_box⟩ := hF_box k; ⟨ν k, w k, u_box, hνw k, hu_box⟩⟩

end BoxGridAssembly
end Lib.AlgebraicGeometry.Degeneration
