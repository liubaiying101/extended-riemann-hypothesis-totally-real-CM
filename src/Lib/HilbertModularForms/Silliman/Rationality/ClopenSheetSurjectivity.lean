module

public import Lib.HilbertModularForms.Silliman.Rationality.DiscriminantPoly
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Lib.HilbertModularForms.Geometry.Compactification.PolyGrowthExtension
import Lib.HilbertModularForms.Geometry.Engine.RMComponentGAGAHelpers
import Lib.HilbertModularForms.Silliman.Rationality.HolomorphicRootBranches
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Clopen Sheet Surjectivity via `PolyGrowthExtension` and Irreducibility

Proves that for a monic polynomial `R : (MvPolynomial (Fin g) ℂ)[X]` of degree `e > 0` that is
irreducible over `Frac(MvPolynomial (Fin g) ℂ)`, any nonempty clopen sub-locus `S` of the `e`-sheeted
cover over `Ω = ℂ^g \ V(Δ · B_bad)` MUST contain ALL `e` sheets over every point of `Ω`:
1. `norm_coeff_prod_X_sub_C_le`: coefficient norm bound `‖(∏_{α ∈ s} (X - C α)).coeff k‖ ≤ (1 + M)^|s|`.
2. `differentiableOn_coeff_prod_X_sub_C`: holomorphicity of coefficients of `∏_{j ∈ J} (X - C (f j x))`.
3. `sheet_subset_eq_univ_of_clopen_irreducible`: constancy of sheet count on connected `Ω`,
   polynomial extension of the sub-factor `R_S` via `isPolynomial_of_polyGrowth_compl_zeroLocus`,
   divisibility `R_S ∣ R` via `modByMonic`, and irreducibility of `R` force `S` to hit all `e` roots.
-/

@[expose] public section

noncomputable section

open Complex Filter MvPolynomial Polynomial Topology
open Lib.HilbertModularForms.Geometry.Compactification Lib.HilbertModularForms.Geometry.Engine
open scoped Classical Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

section SymmPolyHelpers

private lemma norm_coeff_prod_X_sub_C_le (s : Finset ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ α ∈ s, ‖α‖ ≤ M) (k : ℕ) :
    ‖(∏ α ∈ s, (Polynomial.X - Polynomial.C α)).coeff k‖ ≤ (1 + M) ^ s.card := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero]
    rw [Polynomial.coeff_one]; split_ifs <;> simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    set p : ℂ[X] := ∏ α ∈ s, (Polynomial.X - Polynomial.C α)
    have hp : ∀ j, ‖p.coeff j‖ ≤ (1 + M) ^ s.card :=
      fun j ↦ ih (fun α hα ↦ hs α (Finset.mem_insert_of_mem hα)) j
    have haM : ‖a‖ ≤ M := hs a (Finset.mem_insert_self a s)
    have hmul : (Polynomial.X - Polynomial.C a) * p = Polynomial.X * p - Polynomial.C a * p :=
      sub_mul _ _ _
    rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hX : ‖(Polynomial.X * p).coeff k‖ ≤ (1 + M) ^ s.card := by
      cases k with
      | zero => simp [pow_nonneg (by linarith : 0 ≤ 1 + M)]
      | succ k' => simpa [Polynomial.coeff_X_mul] using hp k'
    have hCa : ‖a * p.coeff k‖ ≤ M * (1 + M) ^ s.card := by
      rw [norm_mul]
      exact mul_le_mul haM (hp k) (norm_nonneg _) hM
    calc ‖(Polynomial.X * p).coeff k - a * p.coeff k‖
        ≤ ‖(Polynomial.X * p).coeff k‖ + ‖a * p.coeff k‖ := norm_sub_le _ _
      _ ≤ (1 + M) ^ s.card + M * (1 + M) ^ s.card := add_le_add hX hCa
      _ = (1 + M) ^ s.card * (1 + M) := by ring

private lemma differentiableOn_coeff_prod_X_sub_C {g : ℕ} {ι : Type*} (J : Finset ι)
    {W : Set (Fin g → ℂ)} (f : ι → (Fin g → ℂ) → ℂ)
    (hf : ∀ j ∈ J, DifferentiableOn ℂ (f j) W) (k : ℕ) :
    DifferentiableOn ℂ (fun x ↦ (∏ j ∈ J, (Polynomial.X - Polynomial.C (f j x))).coeff k) W := by
  induction J using Finset.induction_on generalizing k with
  | empty =>
    simpa only [Finset.prod_empty] using differentiableOn_const _
  | insert a s ha ih =>
    have hmul : ∀ x, ((∏ j ∈ insert a s, (Polynomial.X - Polynomial.C (f j x))).coeff k) =
        (if k = 0 then 0 else (∏ j ∈ s, (Polynomial.X - Polynomial.C (f j x))).coeff (k - 1)) -
        f a x * (∏ j ∈ s, (Polynomial.X - Polynomial.C (f j x))).coeff k := fun x ↦ by
      rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k <;> simp
    simp_rw [hmul]
    have hs_diff : ∀ j, DifferentiableOn ℂ
        (fun x ↦ (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i x))).coeff j) W :=
      fun j ↦ ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) j
    refine DifferentiableOn.sub ?_ ((hf a (Finset.mem_insert_self a s)).mul (hs_diff k))
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]; exact differentiableOn_const 0
    · simp only [hk, ↓reduceIte]; exact hs_diff (k - 1)

end SymmPolyHelpers

section ClopenSheetSurj

/-- **Clopen Sheet Surjectivity Theorem:**
let `R : (MvPolynomial (Fin g) ℂ)[X]` be monic of degree `e > 0`, irreducible over
`Frac(MvPolynomial (Fin g) ℂ)`, with discriminant `Δ = monicDiscriminant R e`, and let `B_bad ≠ 0`.
On `Ω = {x | eval x (Δ * B_bad) ≠ 0}`, any nonempty subset `S x ⊆ roots(R_x)` that is clopen along
local holomorphic root branches of `R` MUST contain ALL `e` roots of `R_x` for every `x ∈ Ω`. -/
theorem sheet_subset_eq_univ_of_clopen_irreducible {g e : ℕ} (he_pos : 0 < e)
    (R : (MvPolynomial (Fin g) ℂ)[X]) (hR_monic : R.Monic) (hR_deg : R.natDegree = e)
    (hR_irred : Irreducible (R.map (algebraMap (MvPolynomial (Fin g) ℂ)
      (FractionRing (MvPolynomial (Fin g) ℂ)))))
    (B_bad : MvPolynomial (Fin g) ℂ) (hB_bad : B_bad ≠ 0)
    (S : (Fin g → ℂ) → Set ℂ)
    (hS_sub : ∀ x, MvPolynomial.eval x (monicDiscriminant R e * B_bad) ≠ 0 →
      ∀ α ∈ S x, (R.map (MvPolynomial.eval x)).eval α = 0)
    (hS_ne : ∃ x₀, MvPolynomial.eval x₀ (monicDiscriminant R e * B_bad) ≠ 0 ∧ (S x₀).Nonempty)
    (hS_clopen : ∀ x₀, MvPolynomial.eval x₀ (monicDiscriminant R e * B_bad) ≠ 0 →
      ∀ W ∈ 𝓝 x₀, ∀ α' : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ α' W →
        (∀ x ∈ W, (R.map (MvPolynomial.eval x)).eval (α' x) = 0) →
        (α' x₀ ∈ S x₀ → ∀ᶠ x in 𝓝 x₀, α' x ∈ S x) ∧
        (α' x₀ ∉ S x₀ → ∀ᶠ x in 𝓝 x₀, α' x ∉ S x)) :
    ∀ x, MvPolynomial.eval x (monicDiscriminant R e * B_bad) ≠ 0 →
      ∀ α : ℂ, (R.map (MvPolynomial.eval x)).eval α = 0 → α ∈ S x := by
  let A := MvPolynomial (Fin g) ℂ; let K_x := FractionRing A
  let Δ := monicDiscriminant R e; let P := Δ * B_bad
  let Ω : Set (Fin g → ℂ) := {x | MvPolynomial.eval x P ≠ 0}
  have _ : CharZero A := charZero_of_injective_algebraMap (MvPolynomial.C_injective (Fin g) ℂ)
  have _ : CharZero K_x := charZero_of_injective_algebraMap (IsFractionRing.injective A K_x)
  have hR_sep : (R.map (algebraMap A K_x)).Separable := hR_irred.separable
  have hΔ_ne : Δ ≠ 0 := monicDiscriminant_ne_zero_of_separable hR_monic hR_deg hR_sep
  have hP_ne : P ≠ 0 := mul_ne_zero hΔ_ne hB_bad
  have hΩ_open : IsOpen Ω := (mvPoly_eval_contDiff P).continuous.isOpen_preimage _ isOpen_ne
  have hR_ne (x : Fin g → ℂ) : R.map (MvPolynomial.eval x) ≠ 0 := (hR_monic.map _).ne_zero
  have hS_fin (x : Fin g → ℂ) (hx : x ∈ Ω) : (S x).Finite :=
    ((R.map (MvPolynomial.eval x)).roots.toFinset.finite_toSet).subset fun α hα ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hR_ne x)).mpr (hS_sub x hx α hα))
  let T (x : Fin g → ℂ) : Finset ℂ := if hx : x ∈ Ω then (hS_fin x hx).toFinset else ∅
  have hmem_T {x : Fin g → ℂ} (hx : x ∈ Ω) {α : ℂ} : α ∈ T x ↔ α ∈ S x := by
    simp [T, hx]
  -- Local holomorphic branch decomposition of `T x` near any `x₀ ∈ Ω`.
  have hlocal : ∀ x₀ ∈ Ω, ∃ W ∈ 𝓝 x₀, ∃ (J₀ : Finset (Fin e)) (α' : (Fin g → ℂ) → Fin e → ℂ),
      (∀ j, DifferentiableOn ℂ (fun x ↦ α' x j) W) ∧
      (∀ x ∈ W, x ∈ Ω ∧ Function.Injective (α' x) ∧ T x = J₀.image (α' x) ∧
        R.map (MvPolynomial.eval x) = ∏ j : Fin e, (Polynomial.X - Polynomial.C (α' x j))) := by
    intro x₀ hx₀
    have hΔ₀ : MvPolynomial.eval x₀ Δ ≠ 0 := fun h0 ↦ hx₀ (by simp [P, map_mul, h0])
    obtain ⟨W₀, hW₀_nhds, α', hα'_diff, hα'_inj, hα'_split⟩ :=
      exists_holomorphic_root_branches R hR_monic hR_deg x₀ hΔ₀
    let J₀ : Finset (Fin e) := Finset.univ.filter fun j ↦ α' x₀ j ∈ S x₀
    have hbranch (j : Fin e) : ∀ᶠ x in 𝓝 x₀, (α' x j ∈ S x ↔ j ∈ J₀) := by
      have hroot_j : ∀ x ∈ W₀, (R.map (MvPolynomial.eval x)).eval (α' x j) = 0 := fun x hx ↦ by
        rw [hα'_split x hx, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      have hcl := hS_clopen x₀ hx₀ W₀ hW₀_nhds (fun x ↦ α' x j) (hα'_diff j) hroot_j
      by_cases hj : α' x₀ j ∈ S x₀
      · exact (hcl.1 hj).mono fun x hx ↦ by simp [J₀, hj, hx]
      · exact (hcl.2 hj).mono fun x hx ↦ by simp [J₀, hj, hx]
    have hall : ∀ᶠ x in 𝓝 x₀, x ∈ W₀ ∧ x ∈ Ω ∧ ∀ j : Fin e, (α' x j ∈ S x ↔ j ∈ J₀) :=
      Filter.Eventually.and (Filter.eventually_of_mem hW₀_nhds fun _ h ↦ h)
        (Filter.Eventually.and (Filter.eventually_of_mem (hΩ_open.mem_nhds hx₀) fun _ h ↦ h)
          (Filter.eventually_all.mpr hbranch))
    obtain ⟨W, hW_nhds, hW⟩ := Filter.eventually_iff_exists_mem.mp hall
    refine ⟨W, hW_nhds, J₀, α', fun j ↦ (hα'_diff j).mono fun x hx ↦ (hW x hx).1,
      fun x hx ↦ ⟨(hW x hx).2.1, hα'_inj x (hW x hx).1, ?_, hα'_split x (hW x hx).1⟩⟩
    ext α
    rw [hmem_T (hW x hx).2.1, Finset.mem_image]
    constructor
    · intro hαS
      have hroot := hS_sub x (hW x hx).2.1 α hαS
      rw [hα'_split x (hW x hx).1, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
      obtain ⟨j, -, hj0⟩ := hroot
      have hα_eq : α = α' x j := sub_eq_zero.mp (by simpa using hj0)
      subst hα_eq
      exact ⟨j, ((hW x hx).2.2 j).mp hαS, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ((hW x hx).2.2 j).mpr hj
  -- Step 1: `(T x).card` is constant `= e'` (`1 ≤ e' ≤ e`) on the connected open set `Ω`.
  obtain ⟨x_wit, hx_wit, α_wit, hα_wit⟩ := hS_ne
  let e' : ℕ := (T x_wit).card
  have he'_pos : 0 < e' := Finset.card_pos.mpr ⟨α_wit, (hmem_T hx_wit).mpr hα_wit⟩
  have hcard_const : ∀ x ∈ Ω, (T x).card = e' := by
    let U : Set (Fin g → ℂ) := interior {x ∈ Ω | (T x).card = e'}
    let V : Set (Fin g → ℂ) := interior {x ∈ Ω | (T x).card ≠ e'}
    have hloc_eq : ∀ x ∈ Ω, ∀ᶠ y in 𝓝 x, (T y).card = (T x).card := fun x hx ↦ by
      obtain ⟨W, hW_nhds, J₀, α', -, hW⟩ := hlocal x hx
      have hxW : x ∈ W := mem_of_mem_nhds hW_nhds
      have hcx : (T x).card = J₀.card := by
        rw [(hW x hxW).2.2.1, Finset.card_image_of_injective _ (hW x hxW).2.1]
      exact Filter.eventually_of_mem hW_nhds fun y hy ↦ by
        rw [(hW y hy).2.2.1, Finset.card_image_of_injective _ (hW y hy).2.1, ← hcx]
    have hΩ_sub : Ω ⊆ U ∪ V := fun x hx ↦ by
      have hΩ_ev : ∀ᶠ y in 𝓝 x, y ∈ Ω := Filter.eventually_of_mem (hΩ_open.mem_nhds hx) fun _ h ↦ h
      by_cases h : (T x).card = e'
      · exact Or.inl (mem_interior_iff_mem_nhds.mpr ((hΩ_ev.and (hloc_eq x hx)).mono
          fun y hy ↦ ⟨hy.1, hy.2.trans h⟩))
      · exact Or.inr (mem_interior_iff_mem_nhds.mpr ((hΩ_ev.and (hloc_eq x hx)).mono
          fun y hy ↦ ⟨hy.1, hy.2.symm ▸ h⟩))
    intro x hx
    by_contra hne
    have hU_ne : (Ω ∩ U).Nonempty := ⟨x_wit, hx_wit, (hΩ_sub hx_wit).resolve_right fun hV ↦
      (interior_subset hV).2 rfl⟩
    have hV_ne : (Ω ∩ V).Nonempty := ⟨x, hx, (hΩ_sub hx).resolve_left fun hU ↦ hne (interior_subset hU).2⟩
    obtain ⟨w, -, hwU, hwV⟩ := isPreconnected_compl_zeroLocus P U V isOpen_interior isOpen_interior
      hΩ_sub hU_ne hV_ne
    exact (interior_subset hwV).2 (interior_subset hwU).2
  -- Step 2: Each coefficient of `∏_{α ∈ T x} (X - C α)` is holomorphic on `Ω` with poly growth.
  let c (k : ℕ) (x : Fin g → ℂ) : ℂ := (∏ α ∈ T x, (Polynomial.X - Polynomial.C α)).coeff k
  have hc_hol (k : ℕ) : DifferentiableOn ℂ (c k) Ω := fun x₀ hx₀ ↦ by
    obtain ⟨W, hW_nhds, J₀, α', hα'_diff, hW⟩ := hlocal x₀ hx₀
    have hprod_eq : ∀ x ∈ W, c k x =
        (∏ j ∈ J₀, (Polynomial.X - Polynomial.C (α' x j))).coeff k := fun x hx ↦ by
      dsimp only [c]
      rw [(hW x hx).2.2.1, Finset.prod_image fun a _ b _ hab ↦ (hW x hx).2.1 hab]
    have hd_at : DifferentiableAt ℂ
        (fun x ↦ (∏ j ∈ J₀, (Polynomial.X - Polynomial.C (α' x j))).coeff k) x₀ :=
      (differentiableOn_coeff_prod_X_sub_C J₀ (fun j x ↦ α' x j) (fun j _ ↦ hα'_diff j) k).differentiableAt hW_nhds
    exact (hd_at.congr_of_eventuallyEq (Filter.eventually_of_mem hW_nhds hprod_eq)).differentiableWithinAt
  obtain ⟨M_bd, d_bd, C_bd, hC_bd, hroot_bd⟩ := poly_root_poly_bound R (hR_deg ▸ he_pos)
  have hc_bd (k : ℕ) : ∀ x, MvPolynomial.eval x P ≠ 0 →
      ‖c k x‖ ≤ (1 + C_bd) ^ e' * (1 + ∑ i : Fin g, ‖x i‖) ^ (d_bd * e') := fun x hx ↦ by
    have hα_bd : ∀ α ∈ T x, ‖α‖ ≤ C_bd * (1 + ∑ i : Fin g, ‖x i‖) ^ d_bd := fun α hα ↦ by
      have h1 := hroot_bd x (by simp [hR_monic.leadingCoeff]) α (hS_sub x hx α ((hmem_T hx).mp hα))
      simpa [hR_monic.leadingCoeff] using h1
    have h1 := norm_coeff_prod_X_sub_C_le (T x) (by positivity) hα_bd k
    rw [hcard_const x hx] at h1
    have hsum_ge : 1 ≤ (1 + ∑ i : Fin g, ‖x i‖) ^ d_bd :=
      one_le_pow₀ (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (x i)])
    have h2 : 1 + C_bd * (1 + ∑ i : Fin g, ‖x i‖) ^ d_bd ≤
        (1 + C_bd) * (1 + ∑ i : Fin g, ‖x i‖) ^ d_bd := by nlinarith
    calc ‖c k x‖ ≤ (1 + C_bd * (1 + ∑ i : Fin g, ‖x i‖) ^ d_bd) ^ e' := h1
      _ ≤ ((1 + C_bd) * (1 + ∑ i : Fin g, ‖x i‖) ^ d_bd) ^ e' := pow_le_pow_left₀ (by positivity) h2 e'
      _ = (1 + C_bd) ^ e' * (1 + ∑ i : Fin g, ‖x i‖) ^ (d_bd * e') := by rw [mul_pow, ← pow_mul]
  -- Step 3: Extend coefficients to `MvPolynomial` via `PolyGrowthExtension`, form monic `R_S ∣ R`.
  choose Ak hAk using fun k : ℕ ↦
    isPolynomial_of_polyGrowth_compl_zeroLocus hP_ne (hc_hol k) (hc_bd k)
  let R_S : A[X] :=
    (∑ k ∈ Finset.range e', Polynomial.monomial k (Ak k)) + Polynomial.monomial e' 1
  have hRS_coeff (k : ℕ) : R_S.coeff k = if k < e' then Ak k else if k = e' then 1 else 0 := by
    change (Polynomial.lcoeff A k) R_S = _
    dsimp only [R_S]
    rw [map_add, map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hk : k < e'
    · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (fun h ↦ absurd (Finset.mem_range.mpr hk) h),
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne hk.ne, add_zero]; simp [hk]
    · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ k from fun h ↦ hk (h ▸ Finset.mem_range.mp hj)],
        zero_add]
      by_cases hke : k = e'
      · subst hke; simp
      · simp [hk, hke]
  have hRS_deg : R_S.natDegree = e' := le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by rw [hRS_coeff]; simp [not_lt.mpr hk.le, hk.ne'])
    (Polynomial.le_natDegree_of_ne_zero (by rw [hRS_coeff]; simp))
  have hRS_monic : R_S.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hRS_deg, hRS_coeff]; simp
  have hRS_eval (x : Fin g → ℂ) (hx : x ∈ Ω) :
      R_S.map (MvPolynomial.eval x) = ∏ α ∈ T x, (Polynomial.X - Polynomial.C α) := by
    let q : ℂ[X] := ∏ α ∈ T x, (Polynomial.X - Polynomial.C α)
    have hq_monic : q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hq_deg : q.natDegree = e' := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      simp [hcard_const x hx]
    ext k
    change (R_S.map (MvPolynomial.eval x)).coeff k = q.coeff k
    rw [Polynomial.coeff_map, hRS_coeff]
    split_ifs with hk1 hk2
    · exact (hAk k x hx).symm
    · subst hk2; rw [map_one, ← hq_deg, Polynomial.coeff_natDegree, hq_monic.leadingCoeff]
    · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < k)]
  have hRS_dvd : R_S ∣ R := by
    let Rem : A[X] := R %ₘ R_S
    have hRem0 : Rem = 0 := by
      by_contra hRem_ne
      let k : ℕ := Rem.natDegree
      have hne : Rem.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hRem_ne
      obtain ⟨x, hx⟩ := exists_mvPoly_eval_ne_zero (mul_ne_zero hP_ne hne)
      have hxΩ : x ∈ Ω := fun h0 ↦ hx (by simp [map_mul, h0])
      have hxRem : MvPolynomial.eval x (Rem.coeff k) ≠ 0 := fun h0 ↦ hx (by simp [map_mul, h0])
      have hdvd_x : R_S.map (MvPolynomial.eval x) ∣ R.map (MvPolynomial.eval x) := by
        rw [hRS_eval x hxΩ]
        exact Finset.prod_dvd_of_coprime
          (fun a _ b _ hab ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit)
          fun α hα ↦ Polynomial.dvd_iff_isRoot.mpr (hS_sub x hxΩ α ((hmem_T hxΩ).mp hα))
      have hmod0 : Rem.map (MvPolynomial.eval x) = 0 := by
        dsimp only [Rem]
        rw [Polynomial.map_modByMonic _ hRS_monic, Polynomial.modByMonic_eq_zero_iff_dvd (hRS_monic.map _)]
        exact hdvd_x
      have hc0 := congrArg (fun p : ℂ[X] ↦ p.coeff k) hmod0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc0
      exact hxRem hc0
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hRS_monic).mp hRem0
  -- Step 4: Irreducibility of `R` over `K_x` forces `e' = e`, hence `T x = roots(R_x)`.
  have he'_eq : e' = e := by
    have hdvdK : R_S.map (algebraMap A K_x) ∣ R.map (algebraMap A K_x) := Polynomial.map_dvd _ hRS_dvd
    have hnotu : ¬ IsUnit (R_S.map (algebraMap A K_x)) := fun hu ↦ by
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [hRS_monic.natDegree_map, hRS_deg] at h0
      omega
    rcases hdvdK with ⟨Q, hQ⟩
    have hQu : IsUnit Q := (hR_irred.isUnit_or_isUnit hQ).resolve_left hnotu
    have hdeg := congrArg Polynomial.natDegree hQ
    rw [hR_monic.natDegree_map, hR_deg,
      Polynomial.natDegree_mul (hRS_monic.map _).ne_zero hQu.ne_zero,
      hRS_monic.natDegree_map, hRS_deg, Polynomial.natDegree_eq_zero_of_isUnit hQu, add_zero] at hdeg
    exact hdeg.symm
  intro x hx α hα
  have hsub : T x ⊆ (R.map (MvPolynomial.eval x)).roots.toFinset := fun β hβ ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hR_ne x)).mpr (hS_sub x hx β ((hmem_T hx).mp hβ)))
  have hcard_le : (R.map (MvPolynomial.eval x)).roots.toFinset.card ≤ (T x).card := by
    rw [hcard_const x hx, he'_eq]
    exact (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (by rw [hR_monic.natDegree_map, hR_deg]))
  have heq_set : T x = (R.map (MvPolynomial.eval x)).roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub hcard_le
  exact (hmem_T hx).mp (heq_set ▸ Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hR_ne x)).mpr hα))

end ClopenSheetSurj

end Lib.HilbertModularForms.Silliman.Rationality
