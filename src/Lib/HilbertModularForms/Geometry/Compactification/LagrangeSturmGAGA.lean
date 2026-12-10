module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# Elementary Lagrange–Sturm GAGA

Assembles the elementary GAGA engine for a connected Hilbert modular component
`M_𝒫(m, ζ)_ℂ^{min}` (with analytic sheet-rationality supplied by `PolyGrowthExtension` and
`SheetedCoverLagrange`, and `o(N^{g+1})` dimension growth by `SturmPrincipal`):
1. `weight_shift_mem`: `w ∤ k` weight shift;
2. `exists_algDep_of_subpoly_dim`: algebraic dependence from `dim_ℂ M_N = o(N^{g+1})`;
3. `regular_of_codimOne_regular`: algebraic Hartogs on normal Noetherian domains (Stacks 031T(2));
4. `lagrangeSturmGAGA_bijective`: `H⁰(M_𝒫(m, ζ)_ℂ^{min}, ℒ_k) ≃ M_k^{hol}`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter Polynomial
open scoped Polynomial Topology

namespace Lib.HilbertModularForms.Geometry.Compactification

/-- Abstract graded `ℂ`-algebra of modular forms with `o(N^{g+1})` dimension growth. -/
structure GradedModularRing (g : ℕ) where
  /-- Ambient integral domain of holomorphic functions (e.g., holomorphic functions on `ℍ^g`). -/
  Ring : Type
  [commRing : CommRing Ring]
  [isDomain : IsDomain Ring]
  [algebra : Algebra ℂ Ring]
  /-- Weight-`k` modular form subspace `M_k ⊆ Ring`. -/
  M : ℤ → Submodule ℂ Ring
  one_mem : (1 : Ring) ∈ M 0
  mul_mem : ∀ {a b : ℤ} {x y : Ring}, x ∈ M a → y ∈ M b → x * y ∈ M (a + b)
  /-- Each nonnegative weight piece `M_N` is finite-dimensional over `ℂ`. -/
  [finiteDim : ∀ N : ℕ, FiniteDimensional ℂ (M (N : ℤ))]
  /-- Sub-polynomial growth `dim_ℂ M_N = o(N^{g+1})` (supplied by `SturmPrincipal`). -/
  dim_subpoly : (fun N : ℕ ↦ (Module.finrank ℂ (M (N : ℤ)) : ℝ)) =o[atTop]
    fun N : ℕ ↦ (N : ℝ) ^ (g + 1)

attribute [instance] GradedModularRing.commRing GradedModularRing.isDomain
  GradedModularRing.algebra GradedModularRing.finiteDim

/-- Bundled bridge from `H⁰(Y, ℒ_k)` to `M_k^{hol}(Γ_𝒫(m), ℂ)` on normal `Y = M_𝒫(m, ζ)_ℂ^{min}`. -/
structure GAGAComponentBridge (g : ℕ) (k : ℤ) where
  G : GradedModularRing g
  AlgSections : Type
  [addCommGroup : AddCommGroup AlgSections]
  [module : Module ℂ AlgSections]
  an : AlgSections →ₗ[ℂ] G.M k
  an_injective : Function.Injective an
  w : ℕ
  hw : 0 < w
  f₀ : G.Ring
  hf₀_mem : f₀ ∈ G.M w
  hf₀_ne : f₀ ≠ 0
  f_basis : Fin g → G.Ring
  hf_basis_mem : ∀ i, f_basis i ∈ G.M w
  exists_shift : ∃ (r : ℕ) (h : G.Ring), 0 < r ∧ h ∈ G.M ((r * w : ℕ) - k) ∧ h ≠ 0
  rational_to_global :
    ∀ (f : G.M k) (r : ℕ) (h : G.Ring), 0 < r → h ∈ G.M ((r * w : ℕ) - k) → h ≠ 0 →
      (∃ (Q : (MvPolynomial (Fin g) ℂ)[X]), Q ≠ 0 ∧
        Q.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℂ (FractionRing G.Ring))
          (fun i ↦ algebraMap G.Ring (FractionRing G.Ring) (f_basis i) /
            algebraMap G.Ring (FractionRing G.Ring) f₀))
          (algebraMap G.Ring (FractionRing G.Ring) (f.1 * h) /
            algebraMap G.Ring (FractionRing G.Ring) (f₀ ^ r)) = 0) →
      ∃ s : AlgSections, an s = f

attribute [instance] GAGAComponentBridge.addCommGroup GAGAComponentBridge.module

/-! ### Main theorems -/

/-- **`Audit A Gap 1` item 1 (`w ∤ k` shift):** multiplying `f ∈ M_k` by `h ∈ M_{rw - k}` lands
in `M_{rw}`. -/
theorem weight_shift_mem {g : ℕ} (G : GradedModularRing g) {k : ℤ} {r w : ℕ}
    {f h : G.Ring} (hf : f ∈ G.M k) (hh : h ∈ G.M ((r * w : ℕ) - k)) :
    f * h ∈ G.M ((r * w : ℕ) : ℤ) := by
  have hmem := G.mul_mem hf hh
  rwa [add_sub_cancel] at hmem

/-- **Step (ii) — Algebraic dependence from `dim_ℂ M_N = o(N^{g+1})`:** any weight-`rw` quotient
`u = num / f₀^r` is algebraically dependent over `ℂ(x_1, ..., x_g)`. -/
theorem exists_algDep_of_subpoly_dim {g : ℕ} (G : GradedModularRing g) {w r : ℕ}
    (hw : 0 < w) (hr : 0 < r) {f₀ num : G.Ring} (hf₀ : f₀ ∈ G.M w) (hf₀_ne : f₀ ≠ 0)
    (f : Fin g → G.Ring) (hf : ∀ i, f i ∈ G.M w) (hnum : num ∈ G.M ((r * w : ℕ) : ℤ)) :
    ∃ Q : (MvPolynomial (Fin g) ℂ)[X], Q ≠ 0 ∧
      Q.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℂ (FractionRing G.Ring))
        (fun i ↦ algebraMap G.Ring (FractionRing G.Ring) (f i) /
          algebraMap G.Ring (FractionRing G.Ring) f₀))
        (algebraMap G.Ring (FractionRing G.Ring) num /
          algebraMap G.Ring (FractionRing G.Ring) (f₀ ^ r)) = 0 := by
  let I (d : ℕ) := (Fin g → Fin (d + 1)) × Fin (d + 1)
  have hpow : ∀ {x : G.Ring} {a : ℤ} (n : ℕ), x ∈ G.M a → x ^ n ∈ G.M ((n : ℤ) * a) := by
    intro x a n hx
    induction n with
    | zero => simpa using G.one_mem
    | succ n ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact G.mul_mem ih hx
  have hprod : ∀ (s : Finset (Fin g)) (x : Fin g → G.Ring) (a : Fin g → ℤ),
      (∀ i ∈ s, x i ∈ G.M (a i)) → (∏ i ∈ s, x i) ∈ G.M (∑ i ∈ s, a i) := by
    intro s x a hx
    induction s using Finset.induction with
    | empty => simpa using G.one_mem
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact G.mul_mem (hx i (Finset.mem_insert_self _ _))
        (ih fun j hj ↦ hx j (Finset.mem_insert_of_mem hj))
  let c₀ : ℝ := ((g + r) * w : ℝ) ^ (g + 1)
  have hc₀ : 0 < c₀ := pow_pos (by positivity) _
  have hbound := G.dim_subpoly.bound (show 0 < (2 * c₀)⁻¹ by positivity)
  rw [Filter.eventually_atTop] at hbound
  rcases hbound with ⟨d, hd⟩
  have hfin : Module.finrank ℂ (G.M (((g + r) * w * d : ℕ) : ℤ)) < Fintype.card (I d) := by
    have h1 := hd ((g + r) * w * d) (Nat.le_mul_of_pos_left d (Nat.mul_pos (by omega) hw))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)] at h1
    have hcard : (Fintype.card (I d) : ℝ) = ((d : ℝ) + 1) ^ (g + 1) := by
      simp [I, Fintype.card_prod, pow_succ]
    have h2 : (Module.finrank ℂ (G.M (((g + r) * w * d : ℕ) : ℤ)) : ℝ) < (Fintype.card (I d) : ℝ) :=
      calc (Module.finrank ℂ _ : ℝ)
          ≤ (2 * c₀)⁻¹ * (((g + r) * w * d : ℕ) : ℝ) ^ (g + 1) := h1
        _ = (1 / 2 : ℝ) * (d : ℝ) ^ (g + 1) := by
          have hpow' : (((g + r) * w * d : ℕ) : ℝ) ^ (g + 1) = c₀ * (d : ℝ) ^ (g + 1) := by
            push_cast; simp only [c₀]; rw [mul_pow]
          rw [hpow']; field_simp
        _ < ((d : ℝ) + 1) ^ (g + 1) := by
          have : (d : ℝ) ^ (g + 1) ≤ ((d : ℝ) + 1) ^ (g + 1) := by gcongr; linarith
          linarith [pow_pos (by positivity : (0 : ℝ) < d + 1) (g + 1)]
        _ = (Fintype.card (I d) : ℝ) := hcard.symm
    exact_mod_cast h2
  have hsum_le : ∀ p : I d, ∑ i : Fin g, (p.1 i : ℕ) + r * (p.2 : ℕ) ≤ (g + r) * d := fun p ↦ by
    have h1 : ∑ i : Fin g, (p.1 i : ℕ) ≤ g * d :=
      (Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp (p.1 i).2).trans (by simp)
    have h2 : r * (p.2 : ℕ) ≤ r * d := Nat.mul_le_mul_left r (Nat.lt_succ_iff.mp p.2.2)
    nlinarith
  let e₀ (p : I d) := (g + r) * d - (∑ i, (p.1 i : ℕ) + r * (p.2 : ℕ))
  let m (p : I d) : G.Ring := f₀ ^ e₀ p * (∏ i, f i ^ (p.1 i : ℕ)) * num ^ (p.2 : ℕ)
  have hm : ∀ p : I d, m p ∈ G.M (((g + r) * w * d : ℕ) : ℤ) := fun p ↦ by
    have hwt : (e₀ p : ℤ) * w + (∑ i : Fin g, ((p.1 i : ℕ) : ℤ) * w) +
        (p.2 : ℤ) * ((r * w : ℕ) : ℤ) = (((g + r) * w * d : ℕ) : ℤ) := by
      calc (e₀ p : ℤ) * w + (∑ i : Fin g, ((p.1 i : ℕ) : ℤ) * w) + (p.2 : ℤ) * ((r * w : ℕ) : ℤ)
          = ((e₀ p + (∑ i : Fin g, (p.1 i : ℕ) + r * (p.2 : ℕ)) : ℕ) : ℤ) * w := by
            push_cast; rw [← Finset.sum_mul]; ring
        _ = (((g + r) * w * d : ℕ) : ℤ) := by
            rw [Nat.sub_add_cancel (hsum_le p)]; push_cast; ring
    rw [← hwt]
    exact G.mul_mem (G.mul_mem (hpow _ hf₀)
      (hprod Finset.univ _ _ fun i _ ↦ hpow _ (hf i))) (hpow _ hnum)
  have hnot : ¬ LinearIndependent ℂ (fun p : I d ↦ (⟨m p, hm p⟩ : G.M (((g + r) * w * d : ℕ) : ℤ))) :=
    fun hv ↦ hv.fintype_card_le_finrank.not_gt hfin
  rw [Fintype.linearIndependent_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨c, hcsum, p₀, hp₀⟩
  have hcsum' : ∑ p : I d, c p • m p = 0 := by
    simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hcsum
  let Q : (MvPolynomial (Fin g) ℂ)[X] :=
    ∑ b : Fin (d + 1), Polynomial.C (∑ a : Fin g → Fin (d + 1),
      MvPolynomial.C (c (a, b)) * ∏ i : Fin g, MvPolynomial.X i ^ (a i : ℕ)) *
      Polynomial.X ^ (b : ℕ)
  refine ⟨Q, ?_, ?_⟩
  · intro hQ
    apply hp₀
    have hcb : (Q.coeff (p₀.2 : ℕ)).coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (p₀.1 i : ℕ)) = 0 := by
      simp [hQ]
    rw [← hcb]
    have hcoeffQ : Q.coeff (p₀.2 : ℕ) = ∑ a : Fin g → Fin (d + 1),
        MvPolynomial.C (c (a, p₀.2)) * ∏ i : Fin g, MvPolynomial.X i ^ (a i : ℕ) := by
      change (Polynomial.lcoeff _ (p₀.2 : ℕ)) Q = _
      dsimp only [Q]; rw [map_sum]
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Fin.val_inj]
      simp
    rw [hcoeffQ, MvPolynomial.coeff_sum]
    have hprod_mon : ∀ a : Fin g → Fin (d + 1),
        (∏ i : Fin g, MvPolynomial.X i ^ (a i : ℕ) : MvPolynomial (Fin g) ℂ) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (a i : ℕ)) 1 := by
      intro a
      rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_pow]
      congr 1
    have hinj : ∀ a : Fin g → Fin (d + 1),
        (Finsupp.equivFunOnFinite.symm (fun i ↦ (a i : ℕ)) =
          Finsupp.equivFunOnFinite.symm (fun i ↦ (p₀.1 i : ℕ))) ↔ a = p₀.1 := fun a ↦ by
      rw [Equiv.apply_eq_iff_eq, funext_iff]
      simp only [Fin.val_inj, ← funext_iff]
    rw [Finset.sum_eq_single p₀.1 (fun a _ ha ↦ by
      simp [MvPolynomial.coeff_C_mul, hprod_mon, MvPolynomial.coeff_monomial, hinj, ha])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [MvPolynomial.coeff_C_mul, hprod_mon]
  · let K := FractionRing G.Ring
    let ι := algebraMap G.Ring K
    have hf₀K : ι f₀ ≠ 0 := fun h ↦
      hf₀_ne (IsFractionRing.injective G.Ring K (h.trans (map_zero ι).symm))
    let φ := MvPolynomial.eval₂Hom (algebraMap ℂ K) (fun i ↦ ι (f i) / ι f₀)
    have heval_mul : Q.eval₂ φ (ι num / ι (f₀ ^ r)) * (ι f₀) ^ ((g + r) * d) = 0 := by
      have hcalc : Q.eval₂ φ (ι num / ι (f₀ ^ r)) = ∑ p : I d, algebraMap ℂ K (c p) *
          (∏ i, (ι (f i) / ι f₀) ^ (p.1 i : ℕ)) * (ι num / ι (f₀ ^ r)) ^ (p.2 : ℕ) := by
        change (Polynomial.eval₂RingHom φ (ι num / ι (f₀ ^ r))) Q = _
        dsimp only [Q]
        rw [map_sum, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
          map_sum, map_mul, map_pow, map_prod, Finset.sum_mul, mul_assoc, φ,
          MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
      rw [hcalc, Finset.sum_mul]
      calc ∑ p : I d, algebraMap ℂ K (c p) * (∏ i, (ι (f i) / ι f₀) ^ (p.1 i : ℕ)) *
            (ι num / ι (f₀ ^ r)) ^ (p.2 : ℕ) * (ι f₀) ^ ((g + r) * d)
          = ∑ p : I d, ι (c p • m p) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            have hexp : (ι f₀) ^ ((g + r) * d) =
                (ι f₀) ^ e₀ p * (∏ i : Fin g, (ι f₀) ^ (p.1 i : ℕ)) * (ι (f₀ ^ r)) ^ (p.2 : ℕ) := by
              rw [map_pow ι f₀ r, ← pow_mul, Finset.prod_pow_eq_pow_sum, ← pow_add, ← pow_add,
                add_assoc, Nat.sub_add_cancel (hsum_le p)]
            have h1 : (∏ i : Fin g, (ι (f i) / ι f₀) ^ (p.1 i : ℕ)) *
                (∏ i : Fin g, (ι f₀) ^ (p.1 i : ℕ)) = ι (∏ i : Fin g, f i ^ (p.1 i : ℕ)) := by
              rw [← Finset.prod_mul_distrib, map_prod]
              exact Finset.prod_congr rfl fun i _ ↦ by
                rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hf₀K), map_pow]
            have h2 : (ι num / ι (f₀ ^ r)) ^ (p.2 : ℕ) * (ι (f₀ ^ r)) ^ (p.2 : ℕ) =
                ι (num ^ (p.2 : ℕ)) := by
              rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (by rw [map_pow]; exact pow_ne_zero _ hf₀K)),
                map_pow]
            calc algebraMap ℂ K (c p) * (∏ i, (ι (f i) / ι f₀) ^ (p.1 i : ℕ)) *
                  (ι num / ι (f₀ ^ r)) ^ (p.2 : ℕ) * (ι f₀) ^ ((g + r) * d)
                = algebraMap ℂ K (c p) * (ι f₀) ^ e₀ p *
                    ((∏ i, (ι (f i) / ι f₀) ^ (p.1 i : ℕ)) * (∏ i, (ι f₀) ^ (p.1 i : ℕ))) *
                    ((ι num / ι (f₀ ^ r)) ^ (p.2 : ℕ) * (ι (f₀ ^ r)) ^ (p.2 : ℕ)) := by
                  rw [hexp]; ring
              _ = ι (c p • m p) := by
                  rw [h1, h2, ← map_pow ι f₀ (e₀ p), Algebra.smul_def, map_mul ι,
                    ← IsScalarTower.algebraMap_apply ℂ G.Ring K]
                  simp only [m, map_mul]; ring
        _ = ι (∑ p : I d, c p • m p) := (map_sum ι _ _).symm
        _ = 0 := by rw [hcsum', map_zero]
    exact (mul_eq_zero.mp heval_mul).resolve_right (pow_ne_zero _ hf₀K)

/-- **Step (iv) — Algebraic Hartogs on normal Noetherian domains:** wraps
`TauCeti.mem_range_algebraMap_of_forall_height_eq_one` for effective divisors on `M_𝒫(m, ζ)_ℂ^{min}`. -/
theorem regular_of_codimOne_regular {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {z : K}
    (hz : ∀ P : Ideal R, P.IsPrime → P.height = 1 →
      ∃ s ∉ P, algebraMap R K s * z ∈ (algebraMap R K).range) :
    z ∈ (algebraMap R K).range :=
  TauCeti.mem_range_algebraMap_of_forall_height_eq_one hz

/-- **Elementary Lagrange–Sturm GAGA:** analytification `H⁰(M_𝒫(m, ζ)_ℂ^{min}, ℒ_k) ≃ M_k^{hol}`
is a linear equivalence. -/
theorem lagrangeSturmGAGA_bijective {g : ℕ} {k : ℤ} (B : GAGAComponentBridge g k) :
    Function.Bijective B.an := by
  refine ⟨B.an_injective, fun f ↦ ?_⟩
  rcases B.exists_shift with ⟨r, h, hr, hh, hh_ne⟩
  exact B.rational_to_global f r h hr hh hh_ne
    (exists_algDep_of_subpoly_dim B.G B.hw hr B.hf₀_mem B.hf₀_ne B.f_basis B.hf_basis_mem
      (weight_shift_mem B.G f.2 hh))

end Lib.HilbertModularForms.Geometry.Compactification
