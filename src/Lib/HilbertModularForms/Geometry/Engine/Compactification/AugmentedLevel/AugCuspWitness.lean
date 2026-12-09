module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugCuspLocus
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.TwoTorsionAnalytic
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspLimitWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Finset.Functor
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Even-Cusp (`i∞`) Witness for the Augmented Cusp Character Locus (`m' = 8 * |T|`)

Proves the `atImInfty` limits of `rmTwoTorsionTheta4 P e n r τ δ`, `rmAugE0 P e n r τ`, and the
projective ratio `rmAugE0 / θ₀(0)^(4 · 2^g)`, defines the augmented cusp limit vector
`rmAugCuspLimitVec`, and verifies that it lands in `rmAugCuspCharLocus` (confirming both
`m = 2 * |T|` and `m' = 8 * |T|`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits NumberField NumberField.InfinitePlace
  Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.ProjSpace
open scoped Pointwise Real nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma rmTwoTorsionLift0_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (δ : RMTwoTorsionIndex P) : rmTwoTorsionLift0 P δ ∈ rmHalfIdeal0 F := by
  classical dsimp only [rmTwoTorsionLift0]; split_ifs
  · exact zero_mem _
  · exact (Quotient.out δ.1 : rmHalfIdeal0 F).2

omit [NumberField.IsTotallyReal F] in
private lemma mk_rmTwoTorsionLift0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (δ : RMTwoTorsionIndex P) :
    (Submodule.Quotient.mk ⟨rmTwoTorsionLift0 P δ, rmTwoTorsionLift0_mem P δ⟩ :
      rmHalfIdeal0 F ⧸ (rmLatIdeal0 (F := F)).submoduleOf (rmHalfIdeal0 F)) = δ.1 := by
  classical by_cases h : δ = 0
  · subst h; simp only [rmTwoTorsionLift0, ↓reduceIte]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.zero_mem _)
  · simp [rmTwoTorsionLift0, h]

omit [NumberField.IsTotallyReal F] in
private lemma two_mul_mem_one {x : F} (hx : x ∈ rmHalfIdeal0 F) :
    (2 : F) * x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [rmHalfIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
    FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rwa [← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]

omit [NumberField.IsTotallyReal F] in
private lemma odd_smul_rmTwoTorsionFst_eq_zero_iff (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {r : ℕ} (hr : Odd r) (δ : RMTwoTorsionIndex P) :
    (r : F) * rmTwoTorsionLift0 P δ ∈ rmLatIdeal0 (F := F) ↔ δ.1 = 0 := by
  have h2 : (2 : ℕ) • δ.1 = 0 := by
    rw [← Quotient.out_eq δ.1]
    change (2 : ℕ) • Submodule.Quotient.mk (Quotient.out δ.1) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    change ((2 : ℕ) • (Quotient.out δ.1 : rmHalfIdeal0 F)).1 ∈ rmLatIdeal0 (F := F)
    rw [AddSubgroupClass.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
    exact two_mul_mem_one (Quotient.out δ.1).2
  obtain ⟨k, rfl⟩ := hr
  have hr_eq : (2 * k + 1) • δ.1 = δ.1 := by
    rw [add_smul, one_smul, mul_comm 2 k, mul_smul, h2, smul_zero, zero_add]
  rw [← hr_eq, ← mk_rmTwoTorsionLift0 P δ, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero]
  simp [Submodule.submoduleOf, nsmul_eq_mul]

/-- Limit of `rmTwoTorsionTheta4 P e n r τ δ` along `atImInfty`. -/
theorem tendsto_rmTwoTorsionTheta4_atImInfty (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (δ : RMTwoTorsionIndex P) :
    open Classical in
    Tendsto (fun τ ↦ rmTwoTorsionTheta4 P e n r τ δ)
      (atImInfty (F := F)) (𝓝 (if δ.1 = 0 then (1 : ℂ) else 0)) := by
  classical
  let α := rmTwoTorsionLift0 P δ
  let zβ : RMComplexSpace F := fun w ↦ (r : ℂ) * (realEmb w (rmTwoTorsionLift1 P δ) : ℂ)
  have hnorm (τ : HilbertHalfSpace F) (m : 𝓞 F) :
      ‖rmThetaTerm e n τ ((r : F) * α) zβ m‖ =
        Real.exp (-∑ w : InfinitePlace F, Real.pi * (n : ℝ) * realEmb w e *
          (realEmb w ((m : F) + (r : F) * α)) ^ 2 * (τ w).im) := by
    rw [rmThetaTerm, Complex.norm_exp, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re,
      Complex.im_sum, mul_neg, Finset.mul_sum]
    exact congrArg Real.exp (congrArg Neg.neg (Finset.sum_congr rfl fun w _ ↦ by
      simp [zβ, sq, Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_im]; ring))
  let τ₁ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
  let bound : 𝓞 F → ℝ := fun m ↦ ‖rmThetaTerm e n τ₁ ((r : F) * α) zβ m‖
  have hsum_bd : Summable bound := (summable_rmThetaTerm he.2.1 hn.pos.ne' τ₁ ((r : F) * α) zβ).norm
  let lim : 𝓞 F → ℂ := fun m ↦ if (m : F) + (r : F) * α = 0 then 1 else 0
  have hlim_bd (m : 𝓞 F) : ‖lim m‖ ≤ bound m := by
    dsimp [lim, bound]; rw [hnorm]; split_ifs with hm <;> simp [hm, (Real.exp_pos _).le]
  have him (w : InfinitePlace F) : Tendsto (fun τ : HilbertHalfSpace F ↦ (τ w).im) atImInfty atTop :=
    (Filter.tendsto_pi.mp (Filter.tendsto_comap :
      Tendsto (fun τ : HilbertHalfSpace F ↦ fun v ↦ (τ v).im) atImInfty (Filter.pi fun _ ↦ Filter.atTop))) w
  have hbound : ∀ᶠ τ in atImInfty, ∀ m : 𝓞 F, ‖rmThetaTerm e n τ ((r : F) * α) zβ m‖ ≤ bound m := by
    filter_upwards [Filter.eventually_all.mpr fun w ↦ (him w).eventually_ge_atTop 1] with τ hτ m
    dsimp [bound]; rw [hnorm, hnorm]
    refine Real.exp_le_exp.mpr (neg_le_neg (Finset.sum_le_sum fun w _ ↦ ?_))
    rw [show (τ₁ w).im = 1 from Complex.I_im]
    exact mul_le_mul_of_nonneg_left (hτ w) (mul_nonneg (mul_nonneg
      (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n))
      (NumberField.isTotallyPositive_iff.mp he.2.1 w (IsTotallyReal.isReal w)).le) (sq_nonneg _))
  have hterm (m : 𝓞 F) : Tendsto (fun τ ↦ rmThetaTerm e n τ ((r : F) * α) zβ m) atImInfty (𝓝 (lim m)) := by
    dsimp [lim]; split_ifs with hm
    · exact (funext fun τ ↦ by simp [rmThetaTerm, hm] :
        (fun τ ↦ rmThetaTerm e n τ ((r : F) * α) zβ m) = fun _ ↦ 1) ▸ tendsto_const_nhds
    · let w₀ : InfinitePlace F := Classical.arbitrary _
      have hw₀ : 0 < Real.pi * (n : ℝ) * realEmb w₀ e * (realEmb w₀ ((m : F) + (r : F) * α)) ^ 2 :=
        mul_pos (mul_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hn.pos))
          (NumberField.isTotallyPositive_iff.mp he.2.1 w₀ (IsTotallyReal.isReal w₀)))
          (sq_pos_iff.mpr fun h0 ↦ hm ((injective_iff_map_eq_zero (realEmb w₀)).mp (RingHom.injective _) _ h0))
      refine squeeze_zero_norm (fun τ ↦ ?_)
        (Real.tendsto_exp_atBot.comp ((him w₀).const_mul_atTop_of_neg (neg_lt_zero.mpr hw₀)))
      rw [hnorm]; exact Real.exp_le_exp.mpr <| by
        have hle := Finset.single_le_sum (f := fun w : InfinitePlace F ↦
            Real.pi * (n : ℝ) * realEmb w e * (realEmb w ((m : F) + (r : F) * α)) ^ 2 * (τ w).im)
          (fun w _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n))
            (NumberField.isTotallyPositive_iff.mp he.2.1 w (IsTotallyReal.isReal w)).le)
            (sq_nonneg _)) (τ w).im_pos.le) (Finset.mem_univ w₀)
        linarith
  have htsum : Tendsto (fun τ ↦ ∑' m : 𝓞 F, rmThetaTerm e n τ ((r : F) * α) zβ m)
      atImInfty (𝓝 (∑' m : 𝓞 F, lim m)) := by
    have hlim_sum : Summable lim := Summable.of_norm_bounded hsum_bd hlim_bd
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero (fun m ↦ 2 * bound m))).2 (ε / 2) (half_pos hε))
    filter_upwards [(Metric.tendsto_nhds.mp (tendsto_finsetSum T fun m _ ↦ hterm m)) (ε / 2) (half_pos hε),
      hbound] with τ hτf hτb
    have hτ_sum := Summable.of_norm_bounded hsum_bd hτb
    have htail : ‖∑' m : (Tᶜ : Set (𝓞 F)), (rmThetaTerm e n τ ((r : F) * α) zβ m.1 - lim m.1)‖ < ε / 2 :=
      (tsum_of_norm_bounded ((hsum_bd.mul_left 2).subtype _).hasSum fun m ↦ by
        simpa only [Function.comp_apply] using (norm_sub_le _ _).trans (by linarith [hτb m.1, hlim_bd m.1])).trans_lt
        (hT T le_rfl)
    rw [dist_eq_norm, ← hτ_sum.tsum_sub hlim_sum, ← (hτ_sum.sub hlim_sum).sum_add_tsum_compl (s := T)]
    exact (norm_add_le _ _).trans_lt ((add_lt_add (by rwa [Finset.sum_sub_distrib, ← dist_eq_norm]) htail).trans_eq
      (add_halves ε))
  have hlim_val : ∑' m : 𝓞 F, lim m = if δ.1 = 0 then (1 : ℂ) else 0 := by
    split_ifs with h0
    · obtain ⟨m₀, hm₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp
        ((odd_smul_rmTwoTorsionFst_eq_zero_iff P hr δ).mpr h0)
      have hm₀F : algebraMap (𝓞 F) F m₀ = (r : F) * α := hm₀
      rw [tsum_eq_single (-m₀) fun m hm ↦ by
        simp [lim, show (m : F) + (r : F) * α ≠ 0 from fun hsum ↦ hm <| Subtype.ext <| by
          change (m : F) = algebraMap (𝓞 F) F (-m₀)
          rw [map_neg, hm₀F]; exact eq_neg_of_add_eq_zero_left hsum]]
      simp [lim, hm₀F]
    · simp only [lim, show ∀ m : 𝓞 F, (m : F) + (r : F) * α ≠ 0 from fun m hsum ↦ h0 <|
        (odd_smul_rmTwoTorsionFst_eq_zero_iff P hr δ).mp <| (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr
          ⟨-m, by change algebraMap (𝓞 F) F (-m) = (r : F) * α; rw [map_neg]; exact (eq_neg_of_add_eq_zero_right hsum).symm⟩,
        ↓reduceIte, tsum_zero]
  have heq : (fun τ ↦ rmTwoTorsionTheta4 P e n r τ δ) =
      fun τ ↦ (∑' m : 𝓞 F, rmThetaTerm e n τ ((r : F) * α) zβ m) ^ 4 := by
    ext τ; rw [rmTwoTorsionTheta4_eq_fourier P he hn hr τ δ]; rfl
  rw [heq, show (if δ.1 = 0 then (1 : ℂ) else 0) = (if δ.1 = 0 then (1 : ℂ) else 0) ^ 4 by split_ifs <;> simp]
  exact (hlim_val ▸ htsum).pow 4

private lemma tendsto_prod_X_sub_C_coeff {ι α : Type*} {l : Filter α}
    (f : ι → α → ℂ) (g : ι → ℂ) (hf : ∀ i, Tendsto (f i) l (𝓝 (g i))) (s : Finset ι) (k : ℕ) :
    Tendsto (fun x ↦ (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i x))).coeff k)
      l (𝓝 ((∏ i ∈ s, (Polynomial.X - Polynomial.C (g i))).coeff k)) := by
  classical
  induction s using Finset.induction generalizing k with
  | empty => simp only [Finset.prod_empty]; exact tendsto_const_nhds
  | @insert a s has ih =>
      simp_rw [Finset.prod_insert has, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with
      | zero =>
          simp only [Polynomial.coeff_X_mul_zero, zero_sub]
          exact ((hf a).mul (ih 0)).neg
      | succ k' =>
          simp only [Polynomial.coeff_X_mul]
          exact (ih k').sub ((hf a).mul (ih (k' + 1)))

omit [NumberField.IsTotallyReal F] in
private lemma card_rmHalfIdeal0_quot :
    Nat.card (rmHalfIdeal0 F ⧸ (rmLatIdeal0 (F := F)).submoduleOf (rmHalfIdeal0 F)) =
      2 ^ Module.finrank ℚ F := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
  let b : Module.Basis ι ℤ (𝓞 F) := Module.Free.chooseBasis ℤ (𝓞 F)
  let twoMulFun (x : rmHalfIdeal0 F) : 𝓞 F :=
    Classical.choose ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (two_mul_mem_one x.2))
  have htwoMul (x : rmHalfIdeal0 F) : (twoMulFun x : F) = 2 * x.1 :=
    Classical.choose_spec ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (two_mul_mem_one x.2))
  let twoMul : rmHalfIdeal0 F →ₗ[ℤ] 𝓞 F :=
    { toFun := twoMulFun
      map_add' := fun x y ↦ Subtype.ext <| by
        change (twoMulFun (x + y) : F) = (twoMulFun x : F) + (twoMulFun y : F)
        rw [htwoMul, htwoMul, htwoMul]; push_cast; ring
      map_smul' := fun c x ↦ Subtype.ext <| by
        change (twoMulFun (c • x) : F) = algebraMap (𝓞 F) F (c • twoMulFun x)
        rw [htwoMul, map_zsmul, AddSubgroupClass.coe_zsmul, zsmul_eq_mul, zsmul_eq_mul]
        change (2 : F) * ((c : F) * x.1) = (c : F) * (twoMulFun x : F)
        rw [htwoMul]; ring }
  let ψ : rmHalfIdeal0 F →ₗ[ℤ] (ι → ZMod 2) :=
    { toFun := fun x i ↦ (b.repr (twoMul x) i : ZMod 2)
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by
        ext i; dsimp
        rw [map_zsmul, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
          zsmul_eq_mul] }
  have hsurj : Function.Surjective ψ := by
    intro f
    let y : 𝓞 F := b.repr.symm (Finsupp.equivFunOnFinite.symm fun i ↦ ((f i).val : ℤ))
    have hx : (2 : F)⁻¹ * (y : F) ∈ rmHalfIdeal0 F := by
      rw [rmHalfIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
        FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
      exact ⟨(y : F), (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨y, rfl⟩, rfl⟩
    refine ⟨⟨(2 : F)⁻¹ * (y : F), hx⟩, funext fun i ↦ ?_⟩
    have hy : twoMul ⟨(2 : F)⁻¹ * (y : F), hx⟩ = y := Subtype.ext <| by
      change (twoMulFun ⟨(2 : F)⁻¹ * (y : F), hx⟩ : F) = (y : F)
      rw [htwoMul, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hy]; simp [y]
  have hker : LinearMap.ker ψ = (rmLatIdeal0 (F := F)).submoduleOf (rmHalfIdeal0 F) := by
    ext x; simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, ψ, LinearMap.coe_mk,
      AddHom.coe_mk, ZMod.intCast_zmod_eq_zero_iff_dvd, Submodule.submoduleOf, Submodule.mem_comap,
      Submodule.coe_subtype]
    constructor
    · intro hdvd
      have hdvd' : ∀ i : ι, ∃ k : ℤ, b.repr (twoMul x) i = 2 * k := hdvd
      choose c hc using hdvd'
      let y₀ : 𝓞 F := b.repr.symm (Finsupp.equivFunOnFinite.symm c)
      have hy₀ : twoMul x = (2 : ℤ) • y₀ := by
        apply b.repr.injective; ext i
        rw [map_zsmul]; simp [y₀, hc i]
      have hx_eq : x.1 = (y₀ : F) := mul_left_cancel₀ (two_ne_zero : (2 : F) ≠ 0) <| by
        calc (2 : F) * x.1 = (twoMul x : F) := (htwoMul x).symm
          _ = algebraMap (𝓞 F) F ((2 : ℤ) • y₀) := congrArg _ hy₀
          _ = (2 : F) * (y₀ : F) := by rw [map_zsmul, zsmul_eq_mul, Int.cast_ofNat]
      exact hx_eq ▸ (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨y₀, rfl⟩
    · intro hx i
      obtain ⟨y₀, hy₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hx
      have hy_eq : twoMul x = (2 : ℤ) • y₀ := Subtype.ext <| by
        change (twoMulFun x : F) = algebraMap (𝓞 F) F ((2 : ℤ) • y₀)
        rw [htwoMul, map_zsmul, zsmul_eq_mul, Int.cast_ofNat, ← hy₀]
      exact ⟨b.repr y₀ i, by rw [hy_eq, map_zsmul]; simp⟩
  have hcard_fin : Fintype.card ι = Module.finrank ℚ F := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank F]
  rw [← hker, Nat.card_congr (LinearMap.quotKerEquivOfSurjective ψ hsurj).toEquiv,
    Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, hcard_fin]

private lemma card_filter_fst_eq_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    [Fintype (RMTwoTorsionIndex P)] :
    open Classical in
    (Finset.univ.filter fun δ : RMTwoTorsionIndex P ↦ δ.1 = 0).card = 2 ^ Module.finrank ℚ F := by
  classical
  let Q₁ := rmHalfIdeal1 P ⧸ (rmLatIdeal1 P).submoduleOf (rmHalfIdeal1 P)
  have : Finite Q₁ := Finite.of_injective (fun q : Q₁ ↦ ((0, q) : RMTwoTorsionIndex P))
    fun _ _ h ↦ (Prod.ext_iff.mp h).2
  let _ : Fintype Q₁ := Fintype.ofFinite Q₁
  have heq : (Finset.univ.filter fun δ : RMTwoTorsionIndex P ↦ δ.1 = 0).card = Nat.card Q₁ := by
    rw [← Fintype.card_coe, Nat.card_eq_fintype_card]
    exact Fintype.card_congr
      { toFun := fun ⟨δ, _⟩ ↦ δ.2
        invFun := fun q ↦ ⟨(0, q), by simp⟩
        left_inv := fun ⟨δ, hδ⟩ ↦ Subtype.ext <| Prod.ext
          ((Finset.mem_filter.mp hδ).2.symm) rfl
        right_inv := fun _ ↦ rfl }
  have hprod : 2 ^ Module.finrank ℚ F * Nat.card Q₁ =
      2 ^ Module.finrank ℚ F * 2 ^ Module.finrank ℚ F := by
    conv_lhs => lhs; rw [← card_rmHalfIdeal0_quot (F := F)]
    rw [← Nat.card_prod, card_rmTwoTorsionIndex P, two_mul, pow_add]
  exact heq.trans (Nat.eq_of_mul_eq_mul_left (by positivity) hprod)

/-- Limit of `rmAugE0 P e n r τ` along `atImInfty`. -/
theorem tendsto_rmAugE0_atImInfty (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) :
    Tendsto (fun τ ↦ rmAugE0 P e n r τ) (atImInfty (F := F)) (𝓝 1) := by
  classical
  let _ := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex P)
  simp_rw [rmAugE0_eq_coeff_prod]
  let g := Module.finrank ℚ F
  let k := 2 ^ (2 * g) - 2 ^ g
  have hlim_eq :
      (∏ δ : RMTwoTorsionIndex P,
        (Polynomial.X - Polynomial.C (if δ.1 = 0 then (1 : ℂ) else 0))).coeff k = 1 := by
    let S₀ := Finset.univ.filter fun δ : RMTwoTorsionIndex P ↦ δ.1 = 0
    let S₁ := Finset.univ.filter fun δ : RMTwoTorsionIndex P ↦ δ.1 ≠ 0
    have hS₀ : S₀.card = 2 ^ g := card_filter_fst_eq_zero P
    have hcard_T : Fintype.card (RMTwoTorsionIndex P) = 2 ^ (2 * g) :=
      Nat.card_eq_fintype_card.symm.trans (card_rmTwoTorsionIndex P)
    have hS₁ : S₁.card = k := by
      have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun δ : RMTwoTorsionIndex P ↦ δ.1 = 0)
      change S₀.card + S₁.card = Fintype.card (RMTwoTorsionIndex P) at hsum
      omega
    have hprod :
        ∏ δ : RMTwoTorsionIndex P,
          (Polynomial.X - Polynomial.C (if δ.1 = 0 then (1 : ℂ) else 0)) =
        (Polynomial.X - 1 : Polynomial ℂ) ^ (2 ^ g) * Polynomial.X ^ k := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun δ : RMTwoTorsionIndex P ↦ δ.1 = 0)]
      have h0 : ∏ δ ∈ S₀, (Polynomial.X - Polynomial.C (if δ.1 = 0 then (1 : ℂ) else 0)) =
          (Polynomial.X - 1 : Polynomial ℂ) ^ (2 ^ g) := by
        rw [← hS₀, ← Finset.prod_const]
        exact Finset.prod_congr rfl fun δ hδ ↦ by
          simp [(Finset.mem_filter.mp hδ).2]
      have h1 : ∏ δ ∈ S₁, (Polynomial.X - Polynomial.C (if δ.1 = 0 then (1 : ℂ) else 0)) =
          Polynomial.X ^ k := by
        rw [← hS₁, ← Finset.prod_const]
        exact Finset.prod_congr rfl fun δ hδ ↦ by
          simp [(Finset.mem_filter.mp hδ).2]
      exact congrArg₂ (· * ·) h0 h1
    have heven : Even (2 ^ g) :=
      even_iff_two_dvd.mpr (dvd_pow_self 2 (Module.finrank_pos (R := ℚ) (M := F)).ne')
    rw [hprod]; nth_rw 2 [← zero_add k]
    rw [Polynomial.coeff_mul_X_pow, Polynomial.coeff_zero_eq_eval_zero]
    simp [heven.neg_one_pow]
  rw [← hlim_eq]
  exact tendsto_prod_X_sub_C_coeff _ _
    (fun δ ↦ tendsto_rmTwoTorsionTheta4_atImInfty P he hn hr δ) Finset.univ k

/-- Limit of `rmAugE0 / θ₀(0)^(4 · 2^g)` along `atImInfty`. -/
theorem tendsto_rmAugE0_div_theta0_pow_atImInfty (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) :
    Tendsto (fun τ ↦ rmAugE0 P e n r τ /
      (rmLevelThetaCoord P e n r τ 0 0) ^ (4 * 2 ^ Module.finrank ℚ F))
      (atImInfty (F := F)) (𝓝 1) := by
  have h0 : Tendsto (fun τ ↦ (rmLevelThetaCoord P e n r τ 0 0) ^ (4 * 2 ^ Module.finrank ℚ F))
      (atImInfty (F := F)) (𝓝 1) := by
    simpa [rmCuspLimitVec_zero] using
      (tendsto_rmLevelThetaCoord_zero_atImInfty P he hn hr 0).pow (4 * 2 ^ Module.finrank ℚ F)
  rw [show (fun τ ↦ rmAugE0 P e n r τ /
      (rmLevelThetaCoord P e n r τ 0 0) ^ (4 * 2 ^ Module.finrank ℚ F)) =
      (fun τ ↦ rmAugE0 P e n r τ) /
        (fun τ ↦ (rmLevelThetaCoord P e n r τ 0 0) ^ (4 * 2 ^ Module.finrank ℚ F)) from rfl]
  simpa [div_one] using (tendsto_rmAugE0_atImInfty P he hn hr).div h0 one_ne_zero

omit [NumberField.IsTotallyReal F] in
/-- Augmented cusp limit vector in `ProjSpace (RMLevelIndex P e (r² n) ⊕ Unit)`. -/
def rmAugCuspLimitVec (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) :
    RMLevelIndex P e (r * r * n) ⊕ Unit → ℂ
  | Sum.inl s => rmCuspLimitVec P e n r s ^ (4 * 2 ^ Module.finrank ℚ F)
  | Sum.inr () => 1

/-- Any `ℂ`-point with homogeneous coordinates `rmAugCuspLimitVec` lands in
`rmAugCuspCharLocus` (confirming both `m = 2 * |T|` and `m' = 8 * |T|`). -/
theorem rmAugCuspLimitVec_landsIn_rmAugCuspCharLocus (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hr1 : 1 < r) (hn : Odd n)
    (hr : Odd r) [Fintype (RMLevelIndex P e (r * r * n))]
    {O : Type} [CommRing O]
    (t : Spec (CommRingCat.of ℂ) ⟶
      ProjSpace (RMLevelIndex P e (r * r * n) ⊕ Unit) ⨯ Spec (CommRingCat.of O))
    (ht : ((ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n) ⊕ Unit)).pull prod.fst).IsHomogeneousCoords
      t (rmAugCuspLimitVec P e n r)) :
    t (IsLocalRing.closedPoint ℂ) ∈ rmAugCuspCharLocus O (RMLevelIndex P e (r * r * n)) := by
  refine Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨rmCuspLimitH P e n r,
    Set.mem_iUnion.mpr ⟨rmCuspLimitH_ne_top P he hr1 hn hr,
      Set.mem_iUnion.mpr ⟨0, ?_⟩⟩⟩)
  have hpow0 : 4 * 2 ^ Module.finrank ℚ F ≠ 0 := by positivity
  refine coords_landsIn_augCuspCharClosed t ht
    (by simp [rmAugCuspLimitVec, rmCuspLimitVec_zero])
    (fun {k} hk ↦ by
      simp [rmAugCuspLimitVec, rmCuspLimitVec_eq_zero_of_notMem P e n r (by simpa [zero_vadd] using hk),
        hpow0])
    (fun h₁ h₂ ↦ ?_)
    (by simp [rmAugCuspLimitVec, rmCuspLimitVec_zero])
  simp only [rmAugCuspLimitVec, zero_add, ← mul_pow, pow_right_comm _ (4 * 2 ^ Module.finrank ℚ F)]
  rw [rmCuspLimitVec_pow_binomial P he hn hr h₁ h₂]

end Lib.HilbertModularForms.Geometry.Engine
