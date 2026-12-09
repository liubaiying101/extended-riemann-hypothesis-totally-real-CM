module

public import Lib.HilbertModularForms.Silliman.Rationality.DiscriminantPoly
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Lemma

/-!
# Holomorphic Root Branches and Connectivity of `ℂ^g \ V(P)`

1. `mvPoly_eval_contDiff`: complex evaluation of any `MvPolynomial (Fin g) ℂ` is `ContDiff ℂ ⊤`.
2. `exists_holomorphic_root_branch`: via the complex Inverse Function Theorem
   (`ContDiffAt.to_localInverse`) on `(x, z) ↦ (x, R_x(z))`, any simple root `α₀` of `R_{x₀}`
   extends to a unique local holomorphic root branch `α' : W → ℂ` on a neighborhood `W ∈ 𝓝 x₀`.
3. `exists_holomorphic_root_branches`: whenever `MvPolynomial.eval x₀ (monicDiscriminant R e) ≠ 0`,
   the `e` distinct complex roots of `R_{x₀}` extend to `e` pairwise-distinct holomorphic root
   branches splitting `R_x` on an open neighborhood `W ∈ 𝓝 x₀`.
4. `isPreconnected_compl_zeroLocus`: for any nonzero `P : MvPolynomial (Fin g) ℂ`, the open
   complement `{x : Fin g → ℂ | MvPolynomial.eval x P ≠ 0}` is preconnected.
-/

@[expose] public section

noncomputable section

open Complex Filter MvPolynomial Polynomial Topology
open scoped Classical Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

section ContDiffAndRoots

/-- Every multivariate polynomial `P : MvPolynomial (Fin g) ℂ` evaluates as a `ContDiff ℂ 1`
function `(Fin g → ℂ) → ℂ`. -/
theorem mvPoly_eval_contDiff {g : ℕ} (P : MvPolynomial (Fin g) ℂ) :
    ContDiff ℂ (1 : ℕ∞) (fun x : Fin g → ℂ ↦ MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const (c := a)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (contDiff_apply ℂ (fun _ : Fin g ↦ ℂ) i)

/-- Every `P ≠ 0` in `MvPolynomial (Fin g) ℂ` is nonzero at some complex point `x : Fin g → ℂ`. -/
theorem exists_mvPoly_eval_ne_zero {g : ℕ} {P : MvPolynomial (Fin g) ℂ} (hP : P ≠ 0) :
    ∃ x : Fin g → ℂ, MvPolynomial.eval x P ≠ 0 := by
  induction g with
  | zero =>
    have hC (Q : MvPolynomial (Fin 0) ℂ) : Q = MvPolynomial.C (MvPolynomial.eval Fin.elim0 Q) := by
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => rw [map_add]; conv_lhs => rw [hp, hq]; rw [← map_add]
      | mul_X _ i => exact i.elim0
    exact ⟨Fin.elim0, fun h ↦ hP (by rw [hC P, h, map_zero])⟩
  | succ g ih =>
    let Q := MvPolynomial.finSuccEquiv ℂ g P
    have hQ : Q ≠ 0 := fun h ↦ hP ((MvPolynomial.finSuccEquiv ℂ g).injective (by simpa [Q] using h))
    obtain ⟨y, hy⟩ := ih (Polynomial.leadingCoeff_ne_zero.mpr hQ)
    let py : ℂ[X] := Q.map (MvPolynomial.eval y)
    have hpy : py ≠ 0 := fun h ↦ hy <| by
      have hc : py.coeff Q.natDegree = 0 := by rw [h, Polynomial.coeff_zero]
      simpa [py, Polynomial.coeff_map, Polynomial.coeff_natDegree] using hc
    have hfin : (py.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    obtain ⟨t, ht⟩ := (Set.Infinite.sdiff Set.infinite_univ hfin).nonempty
    refine ⟨Fin.cons t y, fun h0 ↦ ht.2 ?_⟩
    have hev : py.eval t = MvPolynomial.eval (Fin.cons t y) P := by
      clear h0 ht hfin hpy hy hQ hP
      dsimp only [py, Q]
      induction P using MvPolynomial.induction_on with
      | C a => simp [MvPolynomial.finSuccEquiv_apply]
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]; congr 1
        cases i using Fin.cases with
        | zero => simp [MvPolynomial.finSuccEquiv_X_zero]
        | succ j => simp [MvPolynomial.finSuccEquiv_X_succ]
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpy).mpr (by rw [Polynomial.IsRoot, hev, h0]))

private lemma eval_poly_contDiff {g : ℕ} (R : (MvPolynomial (Fin g) ℂ)[X]) :
    ContDiff ℂ (1 : ℕ∞)
      (fun p : (Fin g → ℂ) × ℂ ↦ (R.map (MvPolynomial.eval p.1)).eval p.2) := by
  have heq : (fun p : (Fin g → ℂ) × ℂ ↦ (R.map (MvPolynomial.eval p.1)).eval p.2) =
      fun p ↦ ∑ k ∈ Finset.range (R.natDegree + 1),
        MvPolynomial.eval p.1 (R.coeff k) * p.2 ^ k := by
    ext p
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [heq]
  exact ContDiff.sum fun k _ ↦
    ((mvPoly_eval_contDiff (R.coeff k)).comp contDiff_fst).mul (contDiff_snd.pow k)

/-- **Complex Implicit Function Theorem for simple polynomial roots:**
if `α₀` is a simple root of `R_{x₀}` (`(R.map (eval x₀)).derivative.eval α₀ ≠ 0`), then on an open
neighborhood `W ∈ 𝓝 x₀` there exists a holomorphic branch `α' : W → ℂ` with `α' x₀ = α₀` and
`R_x(α' x) = 0` for all `x ∈ W`. -/
theorem exists_holomorphic_root_branch {g : ℕ} (R : (MvPolynomial (Fin g) ℂ)[X])
    (x₀ : Fin g → ℂ) (α₀ : ℂ)
    (hroot : (R.map (MvPolynomial.eval x₀)).eval α₀ = 0)
    (hderiv : (R.map (MvPolynomial.eval x₀)).derivative.eval α₀ ≠ 0) :
    ∃ W ∈ 𝓝 x₀, ∃ α' : (Fin g → ℂ) → ℂ,
      α' x₀ = α₀ ∧ DifferentiableOn ℂ α' W ∧
      ∀ x ∈ W, (R.map (MvPolynomial.eval x)).eval (α' x) = 0 := by
  let E := (Fin g → ℂ) × ℂ
  let Φ : E → E := fun p ↦ (p.1, (R.map (MvPolynomial.eval p.1)).eval p.2)
  have hΦ_cd : ContDiff ℂ (1 : ℕ∞) Φ :=
    contDiff_fst.prodMk (eval_poly_contDiff R)
  have hΦ_diff : HasFDerivAt Φ (fderiv ℂ Φ (x₀, α₀)) (x₀, α₀) :=
    (hΦ_cd.differentiable one_ne_zero (x₀, α₀)).hasFDerivAt
  have hfst_d : ∀ u : E, (fderiv ℂ Φ (x₀, α₀) u).1 = u.1 := fun u ↦ by
    have h1 : HasFDerivAt (Prod.fst ∘ Φ) (ContinuousLinearMap.fst ℂ (Fin g → ℂ) ℂ) (x₀, α₀) :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (Prod.fst ∘ Φ)
        ((ContinuousLinearMap.fst ℂ (Fin g → ℂ) ℂ).comp (fderiv ℂ Φ (x₀, α₀))) (x₀, α₀) :=
      hasFDerivAt_fst.comp (x₀, α₀) hΦ_diff
    exact congrArg (fun L : E →L[ℂ] (Fin g → ℂ) ↦ L u) (h2.unique h1)
  have hsnd_d : ∀ w : ℂ, (fderiv ℂ Φ (x₀, α₀) (0, w)).2 =
      (R.map (MvPolynomial.eval x₀)).derivative.eval α₀ * w := fun w ↦ by
    let g₁ : ℂ → E := fun t ↦ (x₀, t)
    have hg₁ : HasFDerivAt g₁ (ContinuousLinearMap.inr ℂ (Fin g → ℂ) ℂ) α₀ :=
      hasFDerivAt_prodMk_right x₀ α₀
    have hcomp1 : HasFDerivAt (Prod.snd ∘ (Φ ∘ g₁))
        ((ContinuousLinearMap.snd ℂ (Fin g → ℂ) ℂ).comp
          ((fderiv ℂ Φ (x₀, α₀)).comp (ContinuousLinearMap.inr ℂ (Fin g → ℂ) ℂ))) α₀ :=
      hasFDerivAt_snd.comp α₀ (hΦ_diff.comp α₀ hg₁)
    have hcomp2 : HasDerivAt (Prod.snd ∘ (Φ ∘ g₁))
        ((R.map (MvPolynomial.eval x₀)).derivative.eval α₀) α₀ :=
      (R.map (MvPolynomial.eval x₀)).hasDerivAt α₀
    have huniq := congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L w) (hcomp1.unique hcomp2.hasFDerivAt)
    change (fderiv ℂ Φ (x₀, α₀) (0, w)).2 =
      w • (R.map (MvPolynomial.eval x₀)).derivative.eval α₀ at huniq
    rw [huniq, smul_eq_mul, mul_comm]
  have hinj : Function.Injective (fderiv ℂ Φ (x₀, α₀)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, w⟩ hvw
    have hv : v = 0 := (hfst_d (v, w)).symm.trans (congrArg Prod.fst hvw)
    subst hv
    have hw : (R.map (MvPolynomial.eval x₀)).derivative.eval α₀ * w = 0 := by
      simpa [hsnd_d w] using congrArg Prod.snd hvw
    exact Prod.ext rfl ((mul_eq_zero.mp hw).resolve_left hderiv)
  let D : E ≃L[ℂ] E := ((fderiv ℂ Φ (x₀, α₀)).toLinearMap.linearEquivOfInjective hinj rfl).toContinuousLinearEquiv
  have hD : HasFDerivAt Φ (D : E →L[ℂ] E) (x₀, α₀) := hΦ_diff
  have hΦ₀ : Φ (x₀, α₀) = (x₀, 0) := Prod.ext rfl hroot
  let invΦ : E → E := hΦ_cd.contDiffAt.localInverse hD one_ne_zero
  have hinv_at : invΦ (x₀, 0) = (x₀, α₀) := by
    rw [← hΦ₀]; exact hΦ_cd.contDiffAt.localInverse_apply_image hD one_ne_zero
  have hinv_cd : ContDiffAt ℂ (1 : ℕ∞) invΦ (x₀, 0) := by
    rw [← hΦ₀]; exact hΦ_cd.contDiffAt.to_localInverse hD one_ne_zero
  have hrinv : ∀ᶠ q in 𝓝 (x₀, (0 : ℂ)), Φ (invΦ q) = q := by
    rw [← hΦ₀]; exact (hΦ_cd.contDiffAt.hasStrictFDerivAt hD one_ne_zero).eventually_right_inverse
  let α' : (Fin g → ℂ) → ℂ := fun x ↦ (invΦ (x, 0)).2
  have hcont_emb : Continuous (fun x : Fin g → ℂ ↦ (x, (0 : ℂ))) :=
    continuous_id.prodMk continuous_const
  have hdiff_ev : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℂ α' x := by
    have h1 : ∀ᶠ q in 𝓝 (x₀, (0 : ℂ)), DifferentiableAt ℂ invΦ q :=
      (hinv_cd.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt one_ne_zero
    exact (hcont_emb.continuousAt.eventually h1).mono fun x hx ↦
      (hx.comp x (differentiableAt_id.prodMk (differentiableAt_const 0))).snd
  have hroot_ev : ∀ᶠ x in 𝓝 x₀, (R.map (MvPolynomial.eval x)).eval (α' x) = 0 := by
    refine (hcont_emb.continuousAt.eventually hrinv).mono fun x hx ↦ ?_
    have hfst : (invΦ (x, 0)).1 = x := congrArg Prod.fst hx
    have hsnd : (R.map (MvPolynomial.eval (invΦ (x, 0)).1)).eval (invΦ (x, 0)).2 = 0 :=
      congrArg Prod.snd hx
    simpa [α', hfst] using hsnd
  obtain ⟨W, hW_nhds, hW⟩ := Filter.eventually_iff_exists_mem.mp (hdiff_ev.and hroot_ev)
  exact ⟨W, hW_nhds, α', congrArg Prod.snd hinv_at,
    fun x hx ↦ (hW x hx).1.differentiableWithinAt, fun x hx ↦ (hW x hx).2⟩

/-- **Simultaneous holomorphic root branches off `V(Δ)`:**
for any monic `R : (MvPolynomial (Fin g) ℂ)[X]` of degree `e > 0` and any `x₀` with
`MvPolynomial.eval x₀ (monicDiscriminant R e) ≠ 0`, there exist an open neighborhood `W ∈ 𝓝 x₀`
and `e` pairwise-distinct holomorphic branches `α' : W → Fin e → ℂ` splitting `R_x` on `W`. -/
theorem exists_holomorphic_root_branches {g e : ℕ} (R : (MvPolynomial (Fin g) ℂ)[X])
    (hR_monic : R.Monic) (hR_deg : R.natDegree = e) (x₀ : Fin g → ℂ)
    (hΔ : MvPolynomial.eval x₀ (monicDiscriminant R e) ≠ 0) :
    ∃ W ∈ 𝓝 x₀, ∃ α' : (Fin g → ℂ) → Fin e → ℂ,
      (∀ j, DifferentiableOn ℂ (fun x ↦ α' x j) W) ∧
      (∀ x ∈ W, Function.Injective (α' x)) ∧
      (∀ x ∈ W, R.map (MvPolynomial.eval x) = ∏ j : Fin e, (Polynomial.X - Polynomial.C (α' x j))) := by
  let p₀ : ℂ[X] := R.map (MvPolynomial.eval x₀)
  have hp₀_monic : p₀.Monic := hR_monic.map _
  have hp₀_deg : p₀.natDegree = e := by rw [hR_monic.natDegree_map, hR_deg]
  have hp₀_roots_card : p₀.roots.card = e := by
    rw [← (IsAlgClosed.splits p₀).natDegree_eq_card_roots, hp₀_deg]
  let α₀ : Fin e → ℂ := fun j ↦ p₀.roots.toList.get ⟨j.1, by simp [hp₀_roots_card]⟩
  have hsplit₀ : p₀ = ∏ j : Fin e, (Polynomial.X - Polynomial.C (α₀ j)) := by
    have h1 : p₀ = (p₀.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (hp₀_roots_card.trans hp₀_deg.symm)
      rw [hp₀_monic.leadingCoeff, map_one, one_mul] at h
      exact h.symm
    have h2 : (p₀.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
        ∏ j : Fin e, (Polynomial.X - Polynomial.C (α₀ j)) := by
      rw [← Multiset.coe_toList p₀.roots, Multiset.map_coe, Multiset.prod_coe,
        ← List.prod_ofFn]
      congr 1
      apply List.ext_get (by simp [hp₀_roots_card])
      intro i hi₁ hi₂
      simp [α₀]
    exact h1.trans h2
  have hinj₀ : Function.Injective α₀ :=
    injective_roots_of_eval_monicDiscriminant_ne_zero hsplit₀ hΔ
  have hroot₀ (j : Fin e) : p₀.eval (α₀ j) = 0 := by
    rw [hsplit₀, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hderiv₀ (j : Fin e) : p₀.derivative.eval (α₀ j) ≠ 0 := by
    have hfac : p₀ = (Polynomial.X - Polynomial.C (α₀ j)) *
        ∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α₀ i)) := by
      rw [hsplit₀, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    rw [hfac, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, Polynomial.eval_one, one_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
      Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
      simp [sub_ne_zero, hinj₀.ne (Finset.ne_of_mem_erase hi).symm]
  choose Wj hWj_nhds αj hαj₀ hαj_diff hαj_root using
    fun j : Fin e ↦ exists_holomorphic_root_branch R x₀ (α₀ j) (hroot₀ j) (hderiv₀ j)
  have hcont (j : Fin e) : ContinuousAt (αj j) x₀ :=
    (hαj_diff j).continuousOn.continuousAt (hWj_nhds j)
  have hpair_ev : ∀ i j : Fin e, i ≠ j → ∀ᶠ x in 𝓝 x₀, αj i x ≠ αj j x := fun i j hij ↦ by
    have hne : αj i x₀ ≠ αj j x₀ := by rw [hαj₀ i, hαj₀ j]; exact hinj₀.ne hij
    exact ((hcont i).sub (hcont j)).eventually_ne (sub_ne_zero.mpr hne) |>.mono fun _ hx ↦ sub_ne_zero.mp hx
  have hall_ev : ∀ᶠ x in 𝓝 x₀, (∀ j : Fin e, x ∈ Wj j) ∧ Function.Injective (fun j ↦ αj j x) := by
    have hW_all : ∀ᶠ x in 𝓝 x₀, ∀ j : Fin e, x ∈ Wj j :=
      Filter.eventually_all.mpr fun j ↦ hWj_nhds j
    have hinj_all : ∀ᶠ x in 𝓝 x₀, ∀ i j : Fin e, i ≠ j → αj i x ≠ αj j x :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ by
        by_cases hij : i = j
        · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
        · exact (hpair_ev i j hij).mono fun _ h _ ↦ h
    exact hW_all.and (hinj_all.mono fun x hx i j heq ↦ by_contra fun hij ↦ hx i j hij heq)
  obtain ⟨W, hW_nhds, hW⟩ := Filter.eventually_iff_exists_mem.mp hall_ev
  refine ⟨W, hW_nhds, fun x j ↦ αj j x,
    fun j ↦ (hαj_diff j).mono fun x hx ↦ (hW x hx).1 j,
    fun x hx ↦ (hW x hx).2, fun x hx ↦ ?_⟩
  let px : ℂ[X] := R.map (MvPolynomial.eval x)
  let qx : ℂ[X] := ∏ j : Fin e, (Polynomial.X - Polynomial.C (αj j x))
  have hqx_monic : qx.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
  have hqx_deg : qx.natDegree = e := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hqx_dvd : qx ∣ px := by
    have hcop : Pairwise fun i j : Fin e ↦
        IsCoprime (Polynomial.X - Polynomial.C (αj i x)) (Polynomial.X - Polynomial.C (αj j x)) :=
      fun i j hij ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr ((hW x hx).2.ne hij)).isUnit
    exact Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ hcop hij) fun j _ ↦
      Polynomial.dvd_iff_isRoot.mpr (hαj_root j x ((hW x hx).1 j))
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hqx_monic (hR_monic.map _) hqx_dvd
    (by rw [hR_monic.natDegree_map, hR_deg, hqx_deg])

end ContDiffAndRoots

section Connectivity

private lemma isPreconnected_compl_finset_complex (Z : Finset ℂ) :
    IsPreconnected ((Z : Set ℂ)ᶜ) := by
  intro U V hU hV hsub ⟨z₀, hz₀_c, hz₀U⟩ ⟨z₁, hz₁_c, hz₁V⟩
  let R₀ : ℝ := 1 + |z₀.re| + |z₁.re|
  have hR₀_z0 : z₀.re < R₀ := by linarith [le_abs_self z₀.re, abs_nonneg z₁.re]
  have hR₀_z1 : z₁.re < R₀ := by linarith [le_abs_self z₁.re, abs_nonneg z₀.re]
  let mid : ℝ → ℂ := fun r ↦ (R₀ : ℂ) + (r : ℂ) * Complex.I
  have hseg_fin : ∀ (a : ℂ) (ha_lt : a.re < R₀) (w : ℂ) (haw : a ≠ w),
      {r : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t : ℝ) • a + (t : ℝ) • mid r = w}.Finite := by
    intro a ha_lt w haw
    refine Set.Subsingleton.finite fun r₁ hr₁ r₂ hr₂ ↦ ?_
    rcases hr₁ with ⟨t₁, _, h1⟩; rcases hr₂ with ⟨t₂, _, h2⟩
    have ht1_ne : t₁ ≠ 0 := fun h0 ↦ haw (by simpa [h0] using h1)
    have hre1 : (1 - t₁) * a.re + t₁ * R₀ = w.re := by
      simpa [mid, Complex.real_smul] using congrArg Complex.re h1
    have hre2 : (1 - t₂) * a.re + t₂ * R₀ = w.re := by
      simpa [mid, Complex.real_smul] using congrArg Complex.re h2
    have ht_eq : t₁ = t₂ := by
      have hdiff : (t₁ - t₂) * (R₀ - a.re) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr ha_lt.ne'))
    subst ht_eq
    have him1 : (1 - t₁) * a.im + t₁ * r₁ = w.im := by
      simpa [mid, Complex.real_smul] using congrArg Complex.im h1
    have him2 : (1 - t₁) * a.im + t₁ * r₂ = w.im := by
      simpa [mid, Complex.real_smul] using congrArg Complex.im h2
    exact mul_left_cancel₀ ht1_ne (by linarith)
  let bad0 : Set ℝ := ⋃ w ∈ (Z : Set ℂ),
    {r : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t : ℝ) • z₀ + (t : ℝ) • mid r = w}
  let bad1 : Set ℝ := ⋃ w ∈ (Z : Set ℂ),
    {r : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t : ℝ) • z₁ + (t : ℝ) • mid r = w}
  have hbad_fin : (bad0 ∪ bad1).Finite :=
    (Z.finite_toSet.biUnion fun w hw ↦ hseg_fin z₀ hR₀_z0 w (fun h ↦ hz₀_c (h ▸ hw))).union
      (Z.finite_toSet.biUnion fun w hw ↦ hseg_fin z₁ hR₀_z1 w (fun h ↦ hz₁_c (h ▸ hw)))
  obtain ⟨r, -, hr_not⟩ := (Set.Infinite.sdiff Set.infinite_univ hbad_fin).nonempty
  let s0 : ℝ → ℂ := fun t ↦ (1 - t : ℝ) • z₀ + (t : ℝ) • mid r
  let s1 : ℝ → ℂ := fun t ↦ (1 - t : ℝ) • z₁ + (t : ℝ) • mid r
  have hs0_cont : Continuous s0 :=
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  have hs1_cont : Continuous s1 :=
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  have hs0_sub : s0 '' Set.Icc (0 : ℝ) 1 ⊆ (Z : Set ℂ)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hw
    exact hr_not (Or.inl (Set.mem_biUnion hw ⟨t, ht, rfl⟩))
  have hs1_sub : s1 '' Set.Icc (0 : ℝ) 1 ⊆ (Z : Set ℂ)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hw
    exact hr_not (Or.inr (Set.mem_biUnion hw ⟨t, ht, rfl⟩))
  have hconn : IsPreconnected ((s0 '' Set.Icc (0 : ℝ) 1) ∪ (s1 '' Set.Icc (0 : ℝ) 1)) :=
    (isPreconnected_Icc.image s0 hs0_cont.continuousOn).union (mid r)
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [s0]⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [s1]⟩
      (isPreconnected_Icc.image s1 hs1_cont.continuousOn)
  have hunion_sub : (s0 '' Set.Icc (0 : ℝ) 1) ∪ (s1 '' Set.Icc (0 : ℝ) 1) ⊆ (Z : Set ℂ)ᶜ :=
    Set.union_subset hs0_sub hs1_sub
  obtain ⟨w, hw_u, hw_UV⟩ := hconn U V hU hV (hunion_sub.trans hsub)
    ⟨z₀, Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [s0]⟩, hz₀U⟩
    ⟨z₁, Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [s1]⟩, hz₁V⟩
  exact ⟨w, hunion_sub hw_u, hw_UV⟩

/-- **Connectivity of `ℂ^g \ V(P)`:** for any nonzero `P : MvPolynomial (Fin g) ℂ`, the complement
`{x : Fin g → ℂ | MvPolynomial.eval x P ≠ 0}` is preconnected. -/
theorem isPreconnected_compl_zeroLocus {g : ℕ} (P : MvPolynomial (Fin g) ℂ) :
    IsPreconnected {x : Fin g → ℂ | MvPolynomial.eval x P ≠ 0} := by
  intro U V hU hV hsub ⟨x₀, hx₀P, hx₀U⟩ ⟨x₁, hx₁P, hx₁V⟩
  let γ : ℂ → (Fin g → ℂ) := fun t ↦ x₀ + t • (x₁ - x₀)
  let lineP : ℂ[X] := MvPolynomial.eval₂Hom Polynomial.C
    (fun i ↦ Polynomial.C (x₀ i) + Polynomial.X * Polynomial.C (x₁ i - x₀ i)) P
  have hline_eval : ∀ (R' : MvPolynomial (Fin g) ℂ) (t : ℂ),
      (MvPolynomial.eval₂Hom Polynomial.C
        (fun i ↦ Polynomial.C (x₀ i) + Polynomial.X * Polynomial.C (x₁ i - x₀ i)) R').eval t =
      MvPolynomial.eval (γ t) R' := fun R' t ↦ by
    induction R' using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, Polynomial.eval_add]; rw [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, Polynomial.eval_mul]; rw [hp]
      simp [γ, mul_comm t]
  have hline_ne : lineP ≠ 0 := fun h0 ↦ hx₀P <| by
    have h1 : lineP.eval 0 = 0 := by simp [h0]
    rwa [hline_eval P 0, show γ 0 = x₀ by ext i; simp [γ]] at h1
  let Z : Finset ℂ := lineP.roots.toFinset
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hγ_sub : γ '' (Z : Set ℂ)ᶜ ⊆ {x : Fin g → ℂ | MvPolynomial.eval x P ≠ 0} := by
    rintro _ ⟨t, ht, rfl⟩ h0
    exact ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hline_ne).mpr
      (by rw [Polynomial.IsRoot, hline_eval P t]; exact h0)))
  have hconn : IsPreconnected (γ '' (Z : Set ℂ)ᶜ) :=
    (isPreconnected_compl_finset_complex Z).image γ hγ_cont.continuousOn
  have hx0_mem : x₀ ∈ γ '' (Z : Set ℂ)ᶜ := ⟨0, fun h ↦ hx₀P <| by
    have h1 := (Polynomial.mem_roots hline_ne).mp (Multiset.mem_toFinset.mp h)
    rwa [Polynomial.IsRoot, hline_eval P 0, show γ 0 = x₀ by ext i; simp [γ]] at h1,
    by ext i; simp [γ]⟩
  have hx1_mem : x₁ ∈ γ '' (Z : Set ℂ)ᶜ := ⟨1, fun h ↦ hx₁P <| by
    have h1 := (Polynomial.mem_roots hline_ne).mp (Multiset.mem_toFinset.mp h)
    rwa [Polynomial.IsRoot, hline_eval P 1, show γ 1 = x₁ by ext i; simp [γ]] at h1,
    by ext i; simp [γ]⟩
  obtain ⟨w, hw_g, hw_UV⟩ := hconn U V hU hV (hγ_sub.trans hsub) ⟨x₀, hx0_mem, hx₀U⟩ ⟨x₁, hx1_mem, hx₁V⟩
  exact ⟨w, hγ_sub hw_g, hw_UV⟩

end Connectivity

end Lib.HilbertModularForms.Silliman.Rationality
