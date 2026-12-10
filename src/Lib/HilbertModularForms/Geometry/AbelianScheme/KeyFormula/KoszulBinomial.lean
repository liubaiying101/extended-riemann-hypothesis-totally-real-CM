module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GlobalBasisAnyChar
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.KoszulAcyclic
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.KoszulComplex
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.KoszulCore
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ParallelogramPow
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PicRat
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ScalingIdentity
public import Mathlib.Order.CompletePartialOrder
public import TauCeti.AlgebraicGeometry.AbelianScheme.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DetExactPi
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Link 4: Koszul Forward-Difference Vanishing, Exact Ranks, and Binomial Identities

Combines:
- Exact twisted Koszul complex (`KoszulComplex`),
- Acyclic resolution alternating rank/det identity (`KoszulAcyclic`),
- Global ample vanishing (`GrauertAmple`),
- Link 3 `[2^s]^*` scaling (`ScalingIdentity`),
- Integer Vandermonde & binomial core (`KoszulCore`)

to prove:
1. `rank_pushforwardTensorPow_eq`: `rank(π_* M^{⊗ r}) = r^g * d` for all `r ≥ 1`.
2. `link4_koszul_binomial_identities`: in `Pic(S) ⊗ ℚ` (`PicRatEq`),
   - `∏ k ∈ Finset.range d, Q(k + 1)^{(-1)^k C(d, k + 1)} = 1`,
   - `∏ r ∈ Finset.Ico 1 d, Q(r)^{(-1)^(r - 1) C(d, r + 1)} = P(1)^{(-1)^(g + 1) * 2}`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry
open scoped MonoidalCategory MonObj

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

private lemma iterFwdDelta_pow_eq_zero {d k : ℕ} (hk : k < d) (n : ℕ) :
    iterFwdDelta d (fun r : ℕ ↦ (r : ℤ) ^ k) n = 0 := by
  rw [iterFwdDelta_eq_sum]
  have h1 : ∑ j ∈ Finset.range (d + 1), ((-1 : ℤ) ^ (d - j) * (d.choose j : ℤ)) • ((n + j : ℕ) : ℤ) ^ k =
      (-1 : ℤ) ^ d * ∑ j ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ j * (d.choose j : ℤ) * (1 * (j : ℤ) + (n : ℤ)) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsign : (-1 : ℤ) ^ (d - j) = (-1 : ℤ) ^ d * (-1 : ℤ) ^ j := by
      have : (-1 : ℤ) ^ d = (-1 : ℤ) ^ (d - j) * (-1 : ℤ) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjd]
      rw [this, mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
    simp only [zsmul_eq_mul, Int.cast_id, Nat.cast_add, one_mul, add_comm (n : ℤ) (j : ℤ)]
    rw [hsign]; ring
  rw [h1, alt_binom_pow_eq_zero_general hk 1 (n : ℤ), mul_zero]

private lemma iterFwdDelta_pushforward_rank_and_det
    {S : Scheme.{0}} [ConnectedSpace S] [IsLocallyNoetherian S] [IsReduced S]
    (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {d : ℕ} (hd : 1 ≤ d)
    (s : Fin d → Γ(M.obj, ⊤)) (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤)
    (x₀ : S) :
    let rk : ℕ → ℕ := fun r ↦
      if hr : 0 < r then (pushforwardTensorPow_anyChar A M hpar hproj hr).rank x₀ else 0
    let Q : ℕ → LineBundleClass S := fun r ↦
      if hr : 0 < r then
        LineBundleClass.mk (FiniteLocallyFreeSheaf.det (pushforwardTensorPow_anyChar A M hpar hproj hr))
      else 1
    (∀ {r : ℕ} (hr : 0 < r) (x : S), (pushforwardTensorPow_anyChar A M hpar hproj hr).rank x = rk r) ∧
    (∀ n ≥ 1, iterFwdDelta d (fun r ↦ (rk r : ℤ)) n = 0) ∧
    (∀ n ≥ 1, iterFwdDelta d (fun r ↦ Additive.ofMul (Q r)) n = 0) := by
  intro rk Q
  have hrk_const : ∀ {r : ℕ} (hr : 0 < r) (x : S),
      (pushforwardTensorPow_anyChar A M hpar hproj hr).rank x = rk r := by
    intro r hr x
    simp only [rk, dite_eq_left_of_eq_true (eq_true hr)]
    exact (pushforwardTensorPow_anyChar A M hpar hproj hr).rank.isLocallyConstant.apply_eq_of_isPreconnected
      isPreconnected_univ (Set.mem_univ x) (Set.mem_univ x₀)
  have hKoszul (n : ℕ) (hn : 1 ≤ n) :
      (∑ p ∈ Finset.range (d + 1), (-1 : ℤ) ^ p * ((d.choose p * rk (n + d - p) : ℕ) : ℤ) = 0) ∧
      (∏ p ∈ Finset.range (d + 1), (Q (n + d - p)) ^ ((-1 : ℤ) ^ p * (d.choose p : ℤ)) = 1) := by
    let m := n + d
    let K : ℕ → A.toScheme.Modules := fun p ↦ koszulTwistedObj M d p (TauCeti.tensorPow M m)
    let diff : ∀ p, K (p + 1) ⟶ K p := fun p ↦ koszulTwistedDiff M s p (TauCeti.tensorPow M m)
    have hcomp : ∀ p, diff (p + 1) ≫ diff p = 0 := fun p ↦ koszulTwistedDiff_comp M s p _
    have hexact : ∀ p, (ShortComplex.mk (diff (p + 1)) (diff p) (hcomp p)).Exact :=
      fun p ↦ exact_koszulTwistedDiff M s hcov p _
    have hepi : Epi (diff 0) := epi_koszulTwistedDiff_zero M s hcov _
    have hmono : Mono (diff (d - 1)) := mono_koszulTwistedDiff_top hd M s hcov _
    have hacyc : ∀ p ≤ d, ∀ q > 0, IsZero ((A.toOver.hom.higherDirectImage q).obj (K p)) := by
      intro p hp q hq
      obtain ⟨eK⟩ := nonempty_koszulTwistedObj_tensorPow_iso M (d := d) (p := p) (m := m) (by omega)
      refine IsZero.of_iso ?_ ((A.toOver.hom.higherDirectImage q).mapIso eK)
      exact isZero_higherDirectImage_biproduct A.toOver.hom q _ fun _ ↦
        isZero_higherDirectImage_tensorPow_anyChar A M hpar hproj (by omega) hq
    let E : ℕ → FiniteLocallyFreeSheaf S := fun p ↦
      if hp : p ≤ d then
        ⨁ (fun _ : KIdx d p ↦ pushforwardTensorPow_anyChar A M hpar hproj (by omega : 0 < m - p))
      else FiniteLocallyFreeSheaf.free S PEmpty
    have eE : ∀ p ≤ d, (Scheme.Modules.pushforward A.toOver.hom).obj (K p) ≅ (E p).obj := by
      intro p hp
      let eK := (nonempty_koszulTwistedObj_tensorPow_iso M (d := d) (p := p) (m := m) (by omega)).some
      have : (Scheme.Modules.pushforward A.toOver.hom).Additive :=
        (Scheme.Modules.pushforward A.toOver.hom).additive_of_preserves_binary_products
      let pfE := pushforwardTensorPow_anyChar A M hpar hproj (by omega : 0 < m - p)
      let e1 : (Scheme.Modules.pushforward A.toOver.hom).obj (K p) ≅
          ⨁ (fun _ : KIdx d p ↦ pfE.obj) :=
        (Scheme.Modules.pushforward A.toOver.hom).mapIso eK ≪≫
          (Scheme.Modules.pushforward A.toOver.hom).mapBiproduct _
      have hEp : E p = ⨁ (fun _ : KIdx d p ↦ pfE) := by
        dsimp only [E]; rw [dite_eq_left_of_eq_true (eq_true hp)]
      exact e1 ≪≫ ((Scheme.Modules.isFiniteLocallyFree S).ι.mapBiproduct
        (fun _ : KIdx d p ↦ pfE)).symm ≪≫ eqToIso (congrArg ObjectProperty.FullSubcategory.obj hEp.symm)
    have hrE : ∀ p ≤ d, ∀ x : S, (E p).rank x = d.choose p * rk (m - p) := by
      intro p hp x
      dsimp only [E]; rw [dite_eq_left_of_eq_true (eq_true hp)]
      rw [rank_biproduct_const _ (rk (m - p)) (hrk_const (by omega)) x, card_KIdx]
    have hdetE (p : ℕ) (hp : p ≤ d) :
        LineBundleClass.mk (FiniteLocallyFreeSheaf.det (E p)) =
          (Q (m - p)) ^ (d.choose p) := by
      let pfE := pushforwardTensorPow_anyChar A M hpar hproj (by omega : 0 < m - p)
      have hEp : E p = ⨁ (fun _ : KIdx d p ↦ pfE) := by
        dsimp only [E]; rw [dite_eq_left_of_eq_true (eq_true hp)]
      have h1 : LineBundleClass.mk (FiniteLocallyFreeSheaf.det (E p)) =
          ∏ _ : KIdx d p, LineBundleClass.mk (FiniteLocallyFreeSheaf.det pfE) := by
        refine det_pi (fun _ : KIdx d p ↦ pfE) (fun _ ↦ rk (m - p))
          (fun _ x ↦ hrk_const (by omega) x) (E p) (fun x ↦ ?_) ?_
        · rw [hrE p hp x, Finset.sum_const, Finset.card_univ, card_KIdx, smul_eq_mul]
        · exact eqToIso (congrArg ObjectProperty.FullSubcategory.obj hEp) ≪≫
            (Scheme.Modules.isFiniteLocallyFree S).ι.mapBiproduct (fun _ : KIdx d p ↦ pfE)
      rw [h1, Finset.prod_const, Finset.card_univ, card_KIdx]
      simp only [Q, dite_eq_left_of_eq_true (eq_true (by omega : 0 < m - p))]
      rfl
    have hres := det_and_rank_alt_sum_of_acyclic_resolution A.toOver.hom hd K
      (fun p ↦ isQuasicoherent_koszulTwistedObj M d p _) diff hcomp hexact hepi hmono hacyc
      E eE (fun p ↦ d.choose p * rk (m - p)) hrE
    refine ⟨?_, ?_⟩
    · have h0 := hres.1 x₀
      refine (Finset.sum_congr rfl fun p hp ↦ ?_).symm.trans h0
      rw [hrE p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) x₀]
    · have h0 := hres.2
      refine (Finset.prod_congr rfl fun p hp ↦ ?_).symm.trans h0
      rw [hdetE p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)), ← zpow_natCast, ← zpow_mul, mul_comm]
  refine ⟨hrk_const, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rw [iterFwdDelta_eq_sum]
    have hrev : ∑ j ∈ Finset.range (d + 1), ((-1 : ℤ) ^ (d - j) * (d.choose j : ℤ)) • (rk (n + j) : ℤ) =
        ∑ p ∈ Finset.range (d + 1), (-1 : ℤ) ^ p * ((d.choose p * rk (n + d - p) : ℕ) : ℤ) := by
      refine Finset.sum_bij (fun j _ ↦ d - j)
        (fun j hj ↦ by simp only [Finset.mem_range] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_range] at hj₁ hj₂; omega)
        (fun p hp ↦ ⟨d - p, by simp only [Finset.mem_range] at hp ⊢; omega, by
          simp only [Finset.mem_range] at hp; omega⟩)
        (fun j hj ↦ ?_)
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.choose_symm hjd, show n + d - (d - j) = n + j by omega]
      simp only [zsmul_eq_mul, Int.cast_id, Nat.cast_mul]; ring
    rw [hrev]; exact (hKoszul n hn).1
  · rw [iterFwdDelta_eq_sum]
    change Additive.ofMul (∏ j ∈ Finset.range (d + 1),
      (Q (n + j)) ^ ((-1 : ℤ) ^ (d - j) * (d.choose j : ℤ))) = Additive.ofMul (1 : LineBundleClass S)
    congr 1
    have hrev : ∏ j ∈ Finset.range (d + 1), (Q (n + j)) ^ ((-1 : ℤ) ^ (d - j) * (d.choose j : ℤ)) =
        ∏ p ∈ Finset.range (d + 1), (Q (n + d - p)) ^ ((-1 : ℤ) ^ p * (d.choose p : ℤ)) := by
      refine Finset.prod_bij (fun j _ ↦ d - j)
        (fun j hj ↦ by simp only [Finset.mem_range] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_range] at hj₁ hj₂; omega)
        (fun p hp ↦ ⟨d - p, by simp only [Finset.mem_range] at hp ⊢; omega, by
          simp only [Finset.mem_range] at hp; omega⟩)
        (fun j hj ↦ ?_)
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.choose_symm hjd, show n + d - (d - j) = n + j by omega]
    rw [hrev]; exact (hKoszul n hn).2

/-- **Exact pushforward ranks:** `rank(π_* M^{⊗ r}) = r^g * d` for every `r ≥ 1`. -/
theorem rank_pushforwardTensorPow_eq
    {S : Scheme.{0}} [ConnectedSpace S] [IsLocallyNoetherian S] [IsReduced S]
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : Γ(S, ⊤)))
    (A : AbelianScheme S) [IsCommMonObj A.toOver]
    {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M)
    {d : ℕ} (hd : g < d)
    (hrk1 : ∀ x : S, (pushforwardTensorPow_anyChar A M hpar hproj Nat.one_pos).rank x = d)
    (s : Fin d → Γ(M.obj, ⊤)) (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤)
    (hker : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S) (t : ℕ)
      (a : 𝟙_ (Over (Spec (.of Ω))) ⟶ (A.baseChange x).toOver),
      a ^ (ℓ ^ t) = 1 →
      LineBundleClass.pullback (translateOver (A.baseChange x) a).left
        (LineBundleClass.pullback (pullback.fst A.toOver.hom x) (LineBundleClass.mk M)) =
      LineBundleClass.pullback (pullback.fst A.toOver.hom x) (LineBundleClass.mk M) →
      a = 1)
    {r : ℕ} (hr : 0 < r) (x : S) :
    (pushforwardTensorPow_anyChar A M hpar hproj hr).rank x = r ^ g * d := by
  have hℓpos : 0 < ℓ := hℓ.pos
  have hℓ2_gt : 1 < ℓ ^ 2 := by have := hℓ.two_le; nlinarith
  obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨hrk_const, hΔrk, -⟩ :=
    iterFwdDelta_pushforward_rank_and_det A M hpar hproj (by omega : 1 ≤ d) s hcov x₀
  let rk : ℕ → ℕ := fun m ↦
    if hm : 0 < m then (pushforwardTensorPow_anyChar A M hpar hproj hm).rank x₀ else 0
  let h : ℕ → ℤ := fun m ↦ (rk m : ℤ) - (m : ℤ) ^ g * (d : ℤ)
  have hΔ : ∀ n ≥ 1, iterFwdDelta d h n = 0 := by
    intro n hn
    rw [iterFwdDelta_eq_sum]
    have hsplit : ∑ j ∈ Finset.range (d + 1),
          ((-1 : ℤ) ^ (d - j) * (d.choose j : ℤ)) • h (n + j) =
        iterFwdDelta d (fun m ↦ (rk m : ℤ)) n -
          (d : ℤ) * iterFwdDelta d (fun m ↦ (m : ℤ) ^ g) n := by
      rw [iterFwdDelta_eq_sum, iterFwdDelta_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [h, zsmul_eq_mul]; ring
    rw [hsplit, hΔrk n hn, iterFwdDelta_pow_eq_zero hd n, mul_zero, sub_self]
  have hvan : ∀ i : Fin d, h ((ℓ ^ 2) ^ (i : ℕ)) = 0 := by
    intro i
    have h4 := rank_pushforwardTensorPow_sqPow (g := g) hℓ hℓu A M hpar hproj hrk1 hker i x₀
    dsimp only [h, rk]
    rw [dite_eq_left_of_eq_true (eq_true (by positivity : 0 < (ℓ ^ 2) ^ (i : ℕ))), h4]
    push_cast; rw [← pow_mul]; ring
  obtain ⟨M₀, hM₀, hkill⟩ := exists_pos_nsmul_eq_zero_of_iterFwdDelta_eq_zero (by omega : 1 ≤ d) hΔ
    (fun i : Fin d ↦ (ℓ ^ 2) ^ (i : ℕ)) (fun i ↦ Nat.one_le_pow _ _ (by omega))
    (fun i j hij ↦ Fin.ext (Nat.pow_right_injective hℓ2_gt hij)) hvan
  have hr0 : h r = 0 := by
    have hk := hkill r hr
    rw [nsmul_eq_mul] at hk
    exact (mul_eq_zero.mp hk).resolve_left (by omega)
  have hr_eq : rk r = r ^ g * d := by
    have : (rk r : ℤ) = (r : ℤ) ^ g * (d : ℤ) := sub_eq_zero.mp hr0
    exact_mod_cast this
  exact (hrk_const hr x).trans hr_eq

/-- **Link 4 (Koszul binomial determinant identities in `Pic(S) ⊗ ℚ`):**
for `g ≥ 1` and `d > g + 1`, with `Q(r) = det(π_* M^{⊗ r})` and `P(1) = det(π_* M₀)`:
1. `det(C_{(d)}^•) = ∏_{k=0}^{d-1} Q(k + 1)^{(-1)^k C(d, k + 1)} = 1` in `Pic(S) ⊗ ℚ`,
2. `det(C_{(d-1)}^•) = ∏_{r=1}^{d-1} Q(r)^{(-1)^(r - 1) C(d, r + 1)} = P(1)^{(-1)^(g + 1) * 2}`
   in `Pic(S) ⊗ ℚ`. -/
theorem link4_koszul_binomial_identities
    {S : Scheme.{0}} [ConnectedSpace S] [IsLocallyNoetherian S] [IsReduced S]
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : Γ(S, ⊤)))
    (A : AbelianScheme S) [IsCommMonObj A.toOver]
    {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom] (hg : 1 ≤ g)
    (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M)
    {d : ℕ} (hd : g + 1 < d)
    (s : Fin d → Γ(M.obj, ⊤)) (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤)
    (hfree : Nonempty (FiniteLocallyFreeSheaf.free S (Fin d) ≅
      pushforwardTensorPow_anyChar A M hpar hproj Nat.one_pos))
    (hker : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S) (t : ℕ)
      (a : 𝟙_ (Over (Spec (.of Ω))) ⟶ (A.baseChange x).toOver),
      a ^ (ℓ ^ t) = 1 →
      LineBundleClass.pullback (translateOver (A.baseChange x) a).left
        (LineBundleClass.pullback (pullback.fst A.toOver.hom x) (LineBundleClass.mk M)) =
      LineBundleClass.pullback (pullback.fst A.toOver.hom x) (LineBundleClass.mk M) →
      a = 1) :
    let Q : ℕ → LineBundleClass S := fun r ↦
      if hr : 0 < r then
        LineBundleClass.mk (FiniteLocallyFreeSheaf.det (pushforwardTensorPow_anyChar A M hpar hproj hr))
      else 1
    let P1 : LineBundleClass S :=
      LineBundleClass.mk (FiniteLocallyFreeSheaf.det
        (pushforwardTensorPowNormalized_anyChar A M hpar hproj Nat.one_pos))
    PicRatEq
      (∏ k ∈ Finset.range d, (Q (k + 1)) ^ ((-1 : ℤ) ^ k * (d.choose (k + 1) : ℤ))) 1 ∧
    PicRatEq
      (∏ r ∈ Finset.Ico 1 d, (Q r) ^ ((-1 : ℤ) ^ (r - 1) * (d.choose (r + 1) : ℤ)))
      (P1 ^ ((-1 : ℤ) ^ (g + 1) * 2)) := by
  intro Q P1
  have hℓpos : 0 < ℓ := hℓ.pos
  have hℓ2_gt : 1 < ℓ ^ 2 := by have := hℓ.two_le; nlinarith
  obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨eFree⟩ := hfree
  have hrk1 : ∀ x : S, (pushforwardTensorPow_anyChar A M hpar hproj Nat.one_pos).rank x = d := fun x ↦ by
    have h1 := DFunLike.congr_fun (FiniteLocallyFreeSheaf.rank_eq_of_iso
      ((Scheme.Modules.isFiniteLocallyFree S).ι.mapIso eFree.symm)) x
    exact h1.trans (by rw [FiniteLocallyFreeSheaf.rank_free_apply, Nat.card_eq_fintype_card,
      Fintype.card_fin])
  have hrk_all : ∀ {r : ℕ} (hr : 0 < r) (x : S),
      (pushforwardTensorPow_anyChar A M hpar hproj hr).rank x = r ^ g * d :=
    fun hr x ↦ rank_pushforwardTensorPow_eq hℓ hℓu A M hpar hproj (by omega) hrk1 s hcov hker hr x
  obtain ⟨-, -, hΔQ⟩ :=
    iterFwdDelta_pushforward_rank_and_det A M hpar hproj (by omega : 1 ≤ d) s hcov x₀
  have hP1_eq : P1 = (LineBundleClass.mk (rigidificationLine A M)) ^ (-(d : ℤ)) :=
    (det_pushforwardTensorPowNormalized_one_eq_anyChar A M hpar hproj ⟨eFree⟩).2
  -- At each node `(ℓ^2)^i` (`i : Fin d`), `PicRatEq (Q ((ℓ^2)^i)) (P1 ^ (((ℓ^2)^i)^g - ((ℓ^2)^i)^(g+1)))`.
  have hnode : ∀ i : Fin d, ∃ N : ℕ, 0 < N ∧
      (Q ((ℓ ^ 2) ^ (i : ℕ))) ^ N =
        (P1 ^ (((((ℓ ^ 2) ^ (i : ℕ) : ℕ) : ℤ) ^ g - (((ℓ ^ 2) ^ (i : ℕ) : ℕ) : ℤ) ^ (g + 1)))) ^ N := by
    intro i
    have h4pos : 0 < (ℓ ^ 2) ^ (i : ℕ) := by positivity
    obtain ⟨N, hN, hNP⟩ :=
      picRatEq_det_pushforwardTensorPowNormalized_sqPow (g := g) hℓ hℓu A M hpar hproj hrk1 hker i
    refine ⟨N, hN, ?_⟩
    have hQ4 : Q ((ℓ ^ 2) ^ (i : ℕ)) =
        LineBundleClass.mk (FiniteLocallyFreeSheaf.det
          (pushforwardTensorPowNormalized_anyChar A M hpar hproj h4pos)) *
          (LineBundleClass.mk (rigidificationLine A M)) ^ (((ℓ ^ 2) ^ (i : ℕ)) ^ g * d * (ℓ ^ 2) ^ (i : ℕ)) := by
      simp only [Q, dite_eq_left_of_eq_true (eq_true h4pos)]
      exact det_pushforwardTensorPow_eq_normalized_anyChar A M hpar hproj h4pos (hrk_all h4pos)
    have hL_eq : (LineBundleClass.mk (rigidificationLine A M)) ^ (((ℓ ^ 2) ^ (i : ℕ)) ^ g * d * (ℓ ^ 2) ^ (i : ℕ)) =
        P1 ^ (-((((ℓ ^ 2) ^ (i : ℕ) : ℕ) : ℤ) ^ (g + 1))) := by
      rw [hP1_eq, ← zpow_mul, ← zpow_natCast]
      congr 1; push_cast; rw [pow_succ]; ring
    rw [hQ4, hL_eq, mul_pow, hNP, ← mul_pow, ← zpow_natCast P1, ← zpow_add]
    congr 2; push_cast; rw [← pow_mul]; ring
  choose N hN_pos hN_eq using hnode
  let N₀ : ℕ := ∏ i : Fin d, N i
  have hN₀_pos : 0 < N₀ := Finset.prod_pos fun i _ ↦ hN_pos i
  let h : ℕ → Additive (LineBundleClass S) := fun r ↦
    N₀ • (Additive.ofMul (Q r) - ((r : ℤ) ^ g - (r : ℤ) ^ (g + 1)) • Additive.ofMul P1)
  have hΔh : ∀ n ≥ 1, iterFwdDelta d h n = 0 := by
    intro n hn
    rw [iterFwdDelta_eq_sum]
    have hsplit : ∑ j ∈ Finset.range (d + 1),
          ((-1 : ℤ) ^ (d - j) * (d.choose j : ℤ)) • h (n + j) =
        N₀ • (iterFwdDelta d (fun r ↦ Additive.ofMul (Q r)) n -
          (iterFwdDelta d (fun r ↦ (r : ℤ) ^ g) n -
            iterFwdDelta d (fun r ↦ (r : ℤ) ^ (g + 1)) n) • Additive.ofMul P1) := by
      rw [iterFwdDelta_eq_sum, iterFwdDelta_eq_sum, iterFwdDelta_eq_sum,
        ← Finset.sum_sub_distrib, Finset.sum_smul, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [h]
      rw [smul_comm]
      congr 1
      rw [smul_sub, smul_smul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_id]; congr 2; ring
    rw [hsplit, hΔQ n hn, iterFwdDelta_pow_eq_zero (by omega) n, iterFwdDelta_pow_eq_zero hd n,
      sub_self, zero_smul, sub_zero, smul_zero]
  have hvan : ∀ i : Fin d, h ((ℓ ^ 2) ^ (i : ℕ)) = 0 := by
    intro i
    obtain ⟨q, hq⟩ : N i ∣ N₀ := Finset.dvd_prod_of_mem N (Finset.mem_univ i)
    dsimp only [h]
    rw [hq, mul_comm, mul_smul]
    suffices N i • (Additive.ofMul (Q ((ℓ ^ 2) ^ (i : ℕ))) -
        (((((ℓ ^ 2) ^ (i : ℕ) : ℕ) : ℤ) ^ g - (((ℓ ^ 2) ^ (i : ℕ) : ℕ) : ℤ) ^ (g + 1)) • Additive.ofMul P1)) = 0 by
      rw [this, smul_zero]
    rw [smul_sub, sub_eq_zero]
    change Additive.ofMul ((Q ((ℓ ^ 2) ^ (i : ℕ))) ^ N i) =
      Additive.ofMul ((P1 ^ (((((ℓ ^ 2) ^ (i : ℕ) : ℕ) : ℤ) ^ g - (((ℓ ^ 2) ^ (i : ℕ) : ℕ) : ℤ) ^ (g + 1)))) ^ N i)
    rw [hN_eq i]
  obtain ⟨M₁, hM₁_pos, hkill⟩ := exists_pos_nsmul_eq_zero_of_iterFwdDelta_eq_zero (by omega : 1 ≤ d)
    hΔh (fun i : Fin d ↦ (ℓ ^ 2) ^ (i : ℕ)) (fun i ↦ Nat.one_le_pow _ _ (by omega))
    (fun i j hij ↦ Fin.ext (Nat.pow_right_injective hℓ2_gt hij)) hvan
  let Mtot : ℕ := M₁ * N₀
  have hMtot_pos : 0 < Mtot := Nat.mul_pos hM₁_pos hN₀_pos
  have hQ_all : ∀ r ≥ 1,
      Mtot • Additive.ofMul (Q r) =
        ((r : ℤ) ^ g - (r : ℤ) ^ (g + 1)) • (Mtot • Additive.ofMul P1) := by
    intro r hr
    have hk := hkill r hr
    dsimp only [h] at hk
    rw [← mul_smul, smul_sub, sub_eq_zero] at hk
    rw [hk, smul_comm]
  have hcore := koszul_key_formula_algebraic_core hg hd (Mtot • Additive.ofMul P1)
  refine ⟨⟨Mtot, hMtot_pos, ?_⟩, ⟨Mtot, hMtot_pos, ?_⟩⟩
  · rw [one_pow]
    change Additive.toMul (Mtot • Additive.ofMul
      (∏ k ∈ Finset.range d, (Q (k + 1)) ^ ((-1 : ℤ) ^ k * (d.choose (k + 1) : ℤ)))) =
      Additive.toMul (0 : Additive (LineBundleClass S))
    congr 1
    have hsum : Mtot • Additive.ofMul
        (∏ k ∈ Finset.range d, (Q (k + 1)) ^ ((-1 : ℤ) ^ k * (d.choose (k + 1) : ℤ))) =
        (-1 : ℤ) ^ (d - 1) • ∑ j ∈ Finset.range d, ((-1 : ℤ) ^ j * (d.choose j : ℤ)) •
          (((d - j : ℤ) ^ g - (d - j : ℤ) ^ (g + 1)) • (Mtot • Additive.ofMul P1)) := by
      change Mtot • (∑ k ∈ Finset.range d,
        ((-1 : ℤ) ^ k * (d.choose (k + 1) : ℤ)) • Additive.ofMul (Q (k + 1))) = _
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_bij (fun k _ ↦ d - 1 - k)
        (fun k hk ↦ by simp only [Finset.mem_range] at hk ⊢; omega)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_range] at hk₁ hk₂; omega)
        (fun j hj ↦ ⟨d - 1 - j, by simp only [Finset.mem_range] at hj ⊢; omega, by
          simp only [Finset.mem_range] at hj; omega⟩)
        (fun k hk ↦ ?_)
      have hkd : k < d := Finset.mem_range.mp hk
      rw [smul_comm Mtot, hQ_all (k + 1) (by omega), smul_smul, smul_smul, smul_smul]
      have hch : d.choose (d - 1 - k) = d.choose (k + 1) := by
        rw [← Nat.choose_symm (by omega : k + 1 ≤ d)]
        congr 1; omega
      have hsub : (d : ℤ) - ((d - 1 - k : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) := by omega
      have hsign : (-1 : ℤ) ^ (d - 1) * (-1 : ℤ) ^ (d - 1 - k) = (-1 : ℤ) ^ k := by
        rw [← pow_add, show d - 1 + (d - 1 - k) = 2 * (d - 1 - k) + k by omega, pow_add,
          pow_mul]; norm_num
      rw [hch, hsub]; congr 1; rw [← mul_assoc ((-1 : ℤ) ^ (d - 1)), hsign]
    rw [hsum, hcore.1, smul_zero]
  · change Additive.toMul (Mtot • Additive.ofMul
        (∏ r ∈ Finset.Ico 1 d, (Q r) ^ ((-1 : ℤ) ^ (r - 1) * (d.choose (r + 1) : ℤ)))) =
      Additive.toMul (Mtot • (((-1 : ℤ) ^ (g + 1) * 2) • Additive.ofMul P1))
    congr 1
    change Mtot • (∑ r ∈ Finset.Ico 1 d,
        ((-1 : ℤ) ^ (r - 1) * (d.choose (r + 1) : ℤ)) • Additive.ofMul (Q r)) = _
    rw [Finset.smul_sum, smul_comm Mtot]
    rw [← hcore.2]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    rw [smul_comm Mtot, hQ_all r hr1]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
