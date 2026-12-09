module

public import Lib.HilbertGalois.Carayol.CarayolPELDatum
public import Lib.HilbertGalois.Carayol.ImaginaryQuadSplit
import Lib.HilbertGalois.Carayol.CarayolProperCurve
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Unconditional existence of Carayol's division-algebra PEL datum `(B, †, V, ψ)`

Constructs, for any totally real number field `F`, any indefinite Shimura-curve quaternion
algebra `D` split at `τ₀` and ramified at all `τ ≠ τ₀`, and any `d ≡ 3 [MOD 4]`, an explicit
`CarayolPELDatum F D τ₀ (cmCompositum F d)` (zero `HasPrimitiveRoot5040`, zero `WeilData`):
* `γ = √-d` (central in `B = D ⊗_F E_d`, skew-Hermitian for every `carayolInv α`),
* `α = u + (√-d) · e` (`e ∈ {i, j, k}` chosen by the signs of `(τ₀(D.a), τ₀(D.b))`, with `u ∈ F`
  approximating `0` at `τ₀` and `∞` at every `τ ≠ τ₀` via a primitive element of `F / ℚ`),
  yielding an explicit sum-of-squares positivity proof at every infinite place `w` of `E_d`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Lib.HilbertModularForms
open scoped Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable (F : Type) [Field F] [Algebra F New.Ω] (D : QuatAlg F) (d : ℕ)

/-- Central skew-Hermitian element `γ = √-d ∈ B = D ⊗_F E_d`. -/
def carayolSkewElem : carayolAlg D (cmCompositum F d) :=
  ⟨sqrtNegDGen F d, 0, 0, 0⟩

/-- Hermitian twist `u + (√-d) · i ∈ B` (used when `τ₀(a) < 0 < τ₀(b)`). -/
def carayolTwistI (u : F) : carayolAlg D (cmCompositum F d) :=
  ⟨algebraMap F (cmCompositum F d) u, sqrtNegDGen F d, 0, 0⟩

/-- Hermitian twist `u + (√-d) · j ∈ B` (used when `τ₀(b) < 0 < τ₀(a)`). -/
def carayolTwistJ (u : F) : carayolAlg D (cmCompositum F d) :=
  ⟨algebraMap F (cmCompositum F d) u, 0, sqrtNegDGen F d, 0⟩

/-- Hermitian twist `u + (√-d) · k ∈ B` (used when `0 < τ₀(a)` and `0 < τ₀(b)`). -/
def carayolTwistK (u : F) : carayolAlg D (cmCompositum F d) :=
  ⟨algebraMap F (cmCompositum F d) u, 0, 0, sqrtNegDGen F d⟩

section ExistenceOfPELDatum

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Complex conjugation on `E_d = F(√-d)` negates the generator `√-d`. -/
theorem cmCompositum_star_sqrtNegDGen (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] :
    star (sqrtNegDGen F d) = -sqrtNegDGen F d := by
  let _ := ‹NumberField.IsTotallyReal F›
  have hd : d ≠ 0 := by have := Fact.out (p := d % 4 = 3); omega
  let φ : cmCompositum F d →+* ℂ := Classical.choice inferInstance
  have hre0 : (φ (sqrtNegDGen F d)).re = 0 := by
    have hsq : (φ (sqrtNegDGen F d)) ^ 2 = -(d : ℂ) := by rw [← map_pow, sqrtNegDGen_sq, map_neg, map_natCast]
    have him := congrArg Complex.im hsq; have hre := congrArg Complex.re hsq
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.natCast_re, Complex.neg_im, Complex.natCast_im, neg_zero] at him hre
    rcases mul_eq_zero.mp (by linarith : 2 * (φ (sqrtNegDGen F d)).re * (φ (sqrtNegDGen F d)).im = 0) with _ | _ <;>
      nlinarith [show (0 : ℝ) < d from Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)]
  exact φ.injective (by rw [New.map_star_complex, map_neg]; exact Complex.ext (by simp [hre0]) (by simp))

/-- For `d ≡ 3 [MOD 4]`, `carayolSkewElem F D d` is a unit in `B = D ⊗_F E_d` and satisfies
`carayolInv α γ = -γ` for every unit `α ∈ Bˣ`. -/
theorem carayolSkewElem_isUnit_and_skew (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] :
    IsUnit (carayolSkewElem F D d) ∧
    ∀ α : (carayolAlg D (cmCompositum F d))ˣ,
      carayolInv α (carayolSkewElem F D d) = -carayolSkewElem F D d := by
  have hd : d ≠ 0 := by have := Fact.out (p := d % 4 = 3); omega
  have hs_ne : sqrtNegDGen F d ≠ 0 := fun h ↦ by
    have hsq := sqrtNegDGen_sq F d; rw [h, zero_pow two_ne_zero] at hsq
    exact (Nat.cast_ne_zero.mpr hd) (neg_eq_zero.mp hsq.symm)
  let γ := carayolSkewElem F D d; let γinv : carayolAlg D (cmCompositum F d) := ⟨(sqrtNegDGen F d)⁻¹, 0, 0, 0⟩
  have hL : γinv * γ = 1 := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [γ, γinv, carayolSkewElem, inv_mul_cancel₀ hs_ne]
  have hR : γ * γinv = 1 := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [γ, γinv, carayolSkewElem, mul_inv_cancel₀ hs_ne]
  refine ⟨⟨⟨γ, γinv, hR, hL⟩, rfl⟩, fun α ↦ ?_⟩
  have hstar : carayolStar γ = -γ := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [γ, carayolSkewElem, carayolStar, cmCompositum_star_sqrtNegDGen]
  have hcomm : (α⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val * (-γ) = (-γ) * (α⁻¹ : _).val := by
    rcases (α⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [γ, carayolSkewElem] <;> ring
  rw [carayolInv, hstar, hcomm, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

omit [NumberField F] [Algebra F New.Ω] in
private lemma realEmb_inj_place {τ₁ τ₂ : InfinitePlace F} (h : realEmb τ₁ = realEmb τ₂) : τ₁ = τ₂ := by
  apply InfinitePlace.ext; intro x
  have h1 := InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ₁) x
  have h2 := InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ₂) x
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq, ← h1, ← h2]
  change ‖((realEmb τ₁ x : ℝ) : ℂ)‖ = ‖((realEmb τ₂ x : ℝ) : ℂ)‖; rw [h]

/-- Elementary real approximation at a single real place `τ₀` of a totally real field `F`: for
any `ε > 0` and `M : ℝ`, there exists `u ∈ F` with `|τ₀(u)| < ε` and `M < |τ(u)|` for all
`τ ≠ τ₀`. -/
theorem exists_real_approx_at_place (τ₀ : InfinitePlace F) (ε M : ℝ) (hε : 0 < ε) :
    ∃ u : F, |realEmb τ₀ u| < ε ∧ ∀ τ : InfinitePlace F, τ ≠ τ₀ → M < |realEmb τ u| := by
  let _ := ‹Algebra F New.Ω›; obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ F
  have hθ_sep : ∀ τ : InfinitePlace F, τ ≠ τ₀ → realEmb τ θ ≠ realEmb τ₀ θ := fun τ hτ heq ↦ by
    refine hτ (realEmb_inj_place (RingHom.ext fun x ↦ ?_))
    let E : IntermediateField ℚ F :=
      { carrier := {y | realEmb τ y = realEmb τ₀ y}, algebraMap_mem' r := by simp [map_ratCast],
        mul_mem' ha hb := by simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; rw [ha, hb],
        add_mem' ha hb := by simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; rw [ha, hb],
        inv_mem' {a} ha := by simp only [Set.mem_ofPred_eq, map_inv₀] at ha ⊢; rw [ha] }
    exact (hθ ▸ IntermediateField.adjoin_le_iff.mpr (by simpa [E] using heq) : ⊤ ≤ E) trivial
  by_cases hne : ∃ τ : InfinitePlace F, τ ≠ τ₀
  · let S : Finset (InfinitePlace F) := Finset.univ.filter (· ≠ τ₀)
    have hS : S.Nonempty := let ⟨τ, hτ⟩ := hne; ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩⟩
    let dmin : ℝ := S.inf' hS fun τ ↦ |realEmb τ θ - realEmb τ₀ θ|
    have hdmin : 0 < dmin := (Finset.lt_inf'_iff hS).mpr fun τ hτ ↦ abs_pos.mpr (sub_ne_zero.mpr (hθ_sep τ (Finset.mem_filter.mp hτ).2))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : realEmb τ₀ θ - dmin / 4 < realEmb τ₀ θ + dmin / 4)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (by linarith : dmin / 4 < dmin / 2)
    have hr0 : (0 : ℝ) < r := by linarith
    let x : F := (θ - (q : F)) / (r : F)
    have hx_eq (τ : InfinitePlace F) : realEmb τ x = (realEmb τ θ - q) / r := by simp [x, map_div₀, map_sub, map_ratCast]
    have hsub : |realEmb τ₀ θ - q| < dmin / 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hx0 : |realEmb τ₀ x| < 1 := by rw [hx_eq, abs_div, abs_of_pos hr0, div_lt_one hr0]; linarith
    have hx_gt : ∀ τ ∈ S, 1 < |realEmb τ x| := fun τ hτ ↦ by
      have hdτ : dmin ≤ |realEmb τ θ - realEmb τ₀ θ| := Finset.inf'_le (fun τ ↦ |realEmb τ θ - realEmb τ₀ θ|) hτ
      have htri : |realEmb τ θ - realEmb τ₀ θ| ≤ |realEmb τ θ - q| + |realEmb τ₀ θ - q| := by
        have := abs_sub_le (realEmb τ θ) (q : ℝ) (realEmb τ₀ θ); rwa [abs_sub_comm (q : ℝ) (realEmb τ₀ θ)] at this
      rw [hx_eq, abs_div, abs_of_pos hr0, one_lt_div hr0]; linarith
    obtain ⟨n, hn0, hn1⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hx0).eventually (gt_mem_nhds hε)).and
      ((tendsto_pow_atTop_atTop_of_one_lt ((Finset.lt_inf'_iff hS).mpr hx_gt)).eventually (Filter.eventually_gt_atTop M))).exists
    refine ⟨x ^ n, by simpa [map_pow, abs_pow] using hn0, fun τ hτ ↦ ?_⟩
    simpa [map_pow, abs_pow] using lt_of_lt_of_le hn1 (pow_le_pow_left₀ (by linarith [(Finset.lt_inf'_iff hS).mpr hx_gt])
      (Finset.inf'_le (fun τ ↦ |realEmb τ x|) (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ⟩)) n)
  · exact ⟨0, by simpa using hε, fun τ hτ ↦ absurd ⟨τ, hτ⟩ hne⟩

/-- At a split real place `τ₀` of `D`, at least one of `realEmb τ₀ D.a` or `realEmb τ₀ D.b` is
strictly positive. -/
theorem realEmb_a_or_b_pos_of_split {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hsplit : D.IsSplitAtInfPlace τ₀) :
    0 < realEmb τ₀ D.a ∨ 0 < realEmb τ₀ D.b := by
  let _ := ‹NumberField F›; let _ := ‹Algebra F New.Ω›; by_contra h
  have ha : realEmb τ₀ D.a < 0 := lt_of_le_of_ne (not_lt.mp fun h' ↦ h (Or.inl h')) ((map_ne_zero_iff _ (realEmb τ₀).injective).mpr D.ha)
  have hb : realEmb τ₀ D.b < 0 := lt_of_le_of_ne (not_lt.mp fun h' ↦ h (Or.inr h')) ((map_ne_zero_iff _ (realEmb τ₀).injective).mpr D.hb)
  obtain ⟨e⟩ := hsplit; let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]; let x : D.atInfPlace τ₀ := e.symm M
  have hx0 : x ≠ 0 := fun hx ↦ one_ne_zero (congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 0 1) (by simpa [x] using congrArg e hx : M = 0))
  have hx2 : x * x = 0 := e.injective (by rw [map_mul, map_zero, AlgEquiv.apply_symm_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp [M])
  have hnrd0 : quatNrd x = 0 := mul_self_eq_zero.mp (by rw [← map_mul, hx2, map_zero])
  rcases x with ⟨r, i, j, k⟩
  have hne : r ≠ 0 ∨ i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0 := by by_contra h0; push Not at h0; exact hx0 (by ext <;> simp [h0])
  have heq : quatNrd (⟨r, i, j, k⟩ : D.atInfPlace τ₀) = r ^ 2 + (-realEmb τ₀ D.a) * i ^ 2 +
      (-realEmb τ₀ D.b) * j ^ 2 + (-realEmb τ₀ D.a) * (-realEmb τ₀ D.b) * k ^ 2 := by simp [quatNrd]; ring
  have h0 := sq_nonneg r; have h1 := mul_nonneg (neg_pos.mpr ha).le (sq_nonneg i)
  have h2 := mul_nonneg (neg_pos.mpr hb).le (sq_nonneg j); have h3 := mul_nonneg (mul_nonneg (neg_pos.mpr ha).le (neg_pos.mpr hb).le) (sq_nonneg k)
  rcases hne with h' | h' | h' | h' <;>
    first | linarith [sq_pos_iff.mpr h'] | linarith [mul_pos (neg_pos.mpr ha) (sq_pos_iff.mpr h')] |
      linarith [mul_pos (neg_pos.mpr hb) (sq_pos_iff.mpr h')] | linarith [mul_pos (mul_pos (neg_pos.mpr ha) (neg_pos.mpr hb)) (sq_pos_iff.mpr h')]

/-- All three Hermitian twists `carayolTwistI`, `carayolTwistJ`, `carayolTwistK` are fixed by
`carayolStar`. -/
theorem carayolTwist_herm (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] (u : F) :
    carayolStar (carayolTwistI F D d u) = carayolTwistI F D d u ∧
    carayolStar (carayolTwistJ F D d u) = carayolTwistJ F D d u ∧
    carayolStar (carayolTwistK F D d u) = carayolTwistK F D d u := by
  refine ⟨?_, ?_, ?_⟩ <;> refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [carayolTwistI, carayolTwistJ, carayolTwistK, carayolStar, cmCompositum_star_algebraMap, cmCompositum_star_sqrtNegDGen]

private lemma infPlace_realEmb_of_cm (d : ℕ) [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)]
    (w : InfinitePlace (cmCompositum F d)) :
    ∃ τ : InfinitePlace F, ∀ c : F, w.embedding (algebraMap F (cmCompositum F d) c) = ((realEmb τ c : ℝ) : ℂ) := by
  let φ : F →+* ℂ := w.embedding.comp (algebraMap F (cmCompositum F d))
  have hφ : ComplexEmbedding.IsReal φ := ComplexEmbedding.isReal_iff.mpr <| RingHom.ext fun c ↦ by
    change starRingEnd ℂ (w.embedding (algebraMap F (cmCompositum F d) c)) = _; rw [← Complex.star_def, ← New.map_star_complex, cmCompositum_star_algebraMap]; rfl
  refine ⟨InfinitePlace.mk φ, fun c ↦ ?_⟩
  change w.embedding (algebraMap F (cmCompositum F d) c) = ((InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal (InfinitePlace.mk φ)) c : ℝ) : ℂ)
  rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal hφ]; rfl

private lemma sum_four_pos {c₀ c₁ c₂ c₃ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    {z₀ z₁ z₂ z₃ : ℂ} (hne : z₀ ≠ 0 ∨ z₁ ≠ 0 ∨ z₂ ≠ 0 ∨ z₃ ≠ 0) :
    0 < c₀ * Complex.normSq z₀ + c₁ * Complex.normSq z₁ + c₂ * Complex.normSq z₂ + c₃ * Complex.normSq z₃ := by
  have := Complex.normSq_nonneg z₀; have := Complex.normSq_nonneg z₁; have := Complex.normSq_nonneg z₂; have := Complex.normSq_nonneg z₃
  rcases hne with h | h | h | h <;> have := Complex.normSq_pos.mpr h <;> nlinarith

omit [Algebra F New.Ω] in
private lemma twist_denom_ne_zero {f : F} (h : ∀ τ : InfinitePlace F, ∃ c : ℝ, 0 < c / realEmb τ f) : f ≠ 0 := fun h0 ↦ by
  let τ : InfinitePlace F := InfinitePlace.mk (Classical.choice inferInstance)
  obtain ⟨c, hc⟩ := h τ; rw [h0, map_zero, div_zero] at hc; exact lt_irrefl 0 hc

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma unit_of_twist_norm {D : QuatAlg F} {d : ℕ} (α : carayolAlg D (cmCompositum F d)) {Δ : F} (hΔ : Δ ≠ 0)
    (hmul : α * star α = ⟨algebraMap F (cmCompositum F d) Δ, 0, 0, 0⟩) (hstar : star α * α = ⟨algebraMap F (cmCompositum F d) Δ, 0, 0, 0⟩) :
    ∃ uα : (carayolAlg D (cmCompositum F d))ˣ,
      uα.val = α ∧ (uα⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val = (algebraMap F (cmCompositum F d) Δ)⁻¹ • star α := by
  have hΔE : algebraMap F (cmCompositum F d) Δ ≠ 0 := (map_ne_zero_iff _ (algebraMap F (cmCompositum F d)).injective).mpr hΔ
  exact ⟨⟨α, (algebraMap F (cmCompositum F d) Δ)⁻¹ • star α,
    by rw [mul_smul_comm, hmul]; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [inv_mul_cancel₀ hΔE],
    by rw [smul_mul_assoc, hstar]; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [inv_mul_cancel₀ hΔE]⟩, rfl, rfl⟩

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma ne_zero_of_places {D : QuatAlg F} {d : ℕ} {x₀ x₁ x₂ x₃ : cmCompositum F d} {w : InfinitePlace (cmCompositum F d)}
    (hx : (⟨x₀, x₁, x₂, x₃⟩ : carayolAlg D (cmCompositum F d)) ≠ 0)
    (h0 : w.embedding x₀ = 0) (h1 : w.embedding x₁ = 0) (h2 : w.embedding x₂ = 0) (h3 : w.embedding x₃ = 0) : False :=
  hx (QuaternionAlgebra.ext (w.embedding.injective (by simpa using h0)) (w.embedding.injective (by simpa using h1))
    (w.embedding.injective (by simpa using h2)) (w.embedding.injective (by simpa using h3)))

private lemma embed_quatTrd_twist {D : QuatAlg F} {d : ℕ} [NumberField.IsCMField (cmCompositum F d)]
    (w : InfinitePlace (cmCompositum F d)) {α : (carayolAlg D (cmCompositum F d))ˣ} {u Δ : F} {e₁ e₂ e₃ : cmCompositum F d}
    (hα : α.val = ⟨algebraMap F (cmCompositum F d) u, e₁, e₂, e₃⟩)
    (hαinv : (α⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val = (algebraMap F (cmCompositum F d) Δ)⁻¹ • star ⟨algebraMap F (cmCompositum F d) u, e₁, e₂, e₃⟩)
    {τ : InfinitePlace F} (hτ : ∀ c : F, w.embedding (algebraMap F (cmCompositum F d) c) = ((realEmb τ c : ℝ) : ℂ)) (x₀ x₁ x₂ x₃ : cmCompositum F d) :
    w.embedding (quatTrd (⟨x₀, x₁, x₂, x₃⟩ * carayolInv α ⟨x₀, x₁, x₂, x₃⟩)) =
    2 * (⟨w.embedding x₀, w.embedding x₁, w.embedding x₂, w.embedding x₃⟩ *
      (((((realEmb τ Δ : ℝ) : ℂ)⁻¹ • star (⟨((realEmb τ u : ℝ) : ℂ), w.embedding e₁, w.embedding e₂, w.embedding e₃⟩ :
        ℍ[ℂ, ((realEmb τ D.a : ℝ) : ℂ), ((realEmb τ D.b : ℝ) : ℂ)])) *
        ⟨star (w.embedding x₀), -star (w.embedding x₁), -star (w.embedding x₂), -star (w.embedding x₃)⟩ *
        ⟨((realEmb τ u : ℝ) : ℂ), w.embedding e₁, w.embedding e₂, w.embedding e₃⟩))).re := by
  simp only [carayolInv, hαinv, hα, carayolStar, quatTrd, LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_add, map_sub,
    map_neg, map_inv₀, map_ofNat, map_zero, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star,
    QuaternionAlgebra.imK_star, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
    QuaternionAlgebra.imK_smul, smul_eq_mul, hτ, New.map_star_complex]

/-- Positivity of `carayolTwistJ`: when `b < 0` at all real places and `u² + d b` has opposite
sign to `a` at every real place, `carayolTwistJ F D d u` is a unit defining a positive involution
at every infinite place of `E_d`. -/
theorem exists_unit_pos_of_twistJ {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] {u : F}
    (hb : ∀ τ : InfinitePlace F, realEmb τ D.b < 0)
    (hsign : ∀ τ : InfinitePlace F, 0 < -realEmb τ D.a / (realEmb τ u ^ 2 + (d : ℝ) * realEmb τ D.b)) :
    ∃ α : (carayolAlg D (cmCompositum F d))ˣ, α.val = carayolTwistJ F D d u ∧
      ∀ w : InfinitePlace (cmCompositum F d), IsPositiveInvAt α w := by
  let Δ : F := u ^ 2 + (d : F) * D.b
  have hΔ : Δ ≠ 0 := twist_denom_ne_zero fun τ ↦ ⟨-realEmb τ D.a, by simpa [Δ] using hsign τ⟩
  have hsq : sqrtNegDGen F d * sqrtNegDGen F d = -(d : cmCompositum F d) := by simpa [sq] using sqrtNegDGen_sq F d
  obtain ⟨α, hα, hαinv⟩ := unit_of_twist_norm (carayolTwistJ F D d u) hΔ
    (by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolTwistJ, Δ, mul_assoc, hsq] <;> ring)
    (by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolTwistJ, Δ, mul_assoc, hsq] <;> ring)
  refine ⟨α, hα, fun w x hx ↦ ?_⟩; obtain ⟨τ, hτ⟩ := infPlace_realEmb_of_cm d w
  let a := realEmb τ D.a; let b := realEmb τ D.b; let uR := realEmb τ u; let ΔR := uR ^ 2 + (d : ℝ) * b
  have hΔR : ΔR ≠ 0 := by simpa [Δ, ΔR, a, b, uR] using (map_ne_zero_iff _ (realEmb τ).injective).mpr hΔ
  rcases x with ⟨x₀, x₁, x₂, x₃⟩
  let z₀ := w.embedding x₀; let z₁ := w.embedding x₁; let z₂ := w.embedding x₂; let z₃ := w.embedding x₃; let σ := w.embedding (sqrtNegDGen F d)
  have hσ2 : σ ^ 2 = -(d : ℂ) := by rw [← map_pow, sqrtNegDGen_sq, map_neg, map_natCast]
  have hσs : starRingEnd ℂ (w.embedding (sqrtNegDGen F d)) = -w.embedding (sqrtNegDGen F d) := by
    rw [← Complex.star_def, ← New.map_star_complex, cmCompositum_star_sqrtNegDGen, map_neg]
  have h_id : w.embedding (quatTrd (⟨x₀, x₁, x₂, x₃⟩ * carayolInv α ⟨x₀, x₁, x₂, x₃⟩)) =
      (((2 : ℝ) * Complex.normSq z₀ + 2 * (-b) * Complex.normSq z₂ +
        2 * (-a / ΔR) * Complex.normSq ((uR : ℂ) * z₁ - σ * (b : ℂ) * z₃) +
        2 * (-a / ΔR) * (-b) * Complex.normSq (σ * z₁ - (uR : ℂ) * z₃) : ℝ) : ℂ) := by
    have hΔ_C : ((uR : ℂ) ^ 2 + (d : ℂ) * (b : ℂ)) ≠ 0 := by exact_mod_cast hΔR
    rw [embed_quatTrd_twist w hα hαinv hτ]
    have hnorm (z : ℂ) : (Complex.normSq z : ℂ) = z * star z := by simpa [Complex.star_def] using (Complex.mul_conj z).symm
    dsimp only [z₀, z₁, z₂, z₃, σ, a, b, uR, ΔR] at hσ2 hΔ_C ⊢
    rw [show realEmb τ Δ = realEmb τ u ^ 2 + (d : ℝ) * realEmb τ D.b by simp [Δ]]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_ofNat, map_zero, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul]
    simp only [hnorm, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal, hσs]
    field_simp [hΔ_C]
    linear_combination -(realEmb τ D.b : ℂ) * (-(realEmb τ D.b : ℂ) * (w.embedding x₂ * starRingEnd ℂ (w.embedding x₂)) + w.embedding x₀ * starRingEnd ℂ (w.embedding x₀)) * hσ2
  rw [h_id, Complex.ofReal_re]
  refine sum_four_pos (by norm_num) (by linarith [hb τ]) (by linarith [hsign τ]) (mul_pos (by linarith [hsign τ]) (neg_pos.mpr (hb τ))) ?_
  by_contra h; push Not at h; rcases h with ⟨h0, h2, hw1, hw2⟩
  have hΔR_C : (ΔR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔR
  have hz1 : z₁ = 0 := mul_left_cancel₀ (neg_ne_zero.mpr hΔR_C) <| by dsimp only [ΔR]; push_cast; linear_combination -(uR : ℂ) * hw1 + σ * (b : ℂ) * hw2 - (b : ℂ) * z₁ * hσ2
  have hz3 : z₃ = 0 := mul_left_cancel₀ (neg_ne_zero.mpr hΔR_C) <| by dsimp only [ΔR]; push_cast; linear_combination -σ * hw1 + (uR : ℂ) * hw2 - (b : ℂ) * z₃ * hσ2
  exact ne_zero_of_places hx h0 hz1 h2 hz3

/-- Positivity of `carayolTwistI`: when `a < 0` at all real places and `u² + d a` has opposite
sign to `b` at every real place, `carayolTwistI F D d u` is a unit defining a positive involution
at every infinite place of `E_d`. -/
theorem exists_unit_pos_of_twistI {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] {u : F}
    (ha : ∀ τ : InfinitePlace F, realEmb τ D.a < 0)
    (hsign : ∀ τ : InfinitePlace F, 0 < -realEmb τ D.b / (realEmb τ u ^ 2 + (d : ℝ) * realEmb τ D.a)) :
    ∃ α : (carayolAlg D (cmCompositum F d))ˣ, α.val = carayolTwistI F D d u ∧
      ∀ w : InfinitePlace (cmCompositum F d), IsPositiveInvAt α w := by
  let D' : QuatAlg F := ⟨D.b, D.a, D.hb, D.ha⟩
  obtain ⟨α', hα', hpos'⟩ := exists_unit_pos_of_twistJ (D := D') ha hsign
  let e : carayolAlg D (cmCompositum F d) ≃ₐ[cmCompositum F d] carayolAlg D' (cmCompositum F d) :=
    { toFun x := ⟨x.re, x.imJ, x.imI, -x.imK⟩, invFun y := ⟨y.re, y.imJ, y.imI, -y.imK⟩,
      left_inv x := by rcases x with ⟨_, _, _, _⟩; exact QuaternionAlgebra.ext rfl rfl rfl (neg_neg _),
      right_inv y := by rcases y with ⟨_, _, _, _⟩; exact QuaternionAlgebra.ext rfl rfl rfl (neg_neg _),
      map_mul' x y := by rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [D'] <;> ring,
      map_add' _ _ := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [add_comm],
      commutes' _ := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp }
  have he_star (x : carayolAlg D (cmCompositum F d)) : e (carayolStar x) = carayolStar (e x) := by
    rcases x with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [e, carayolStar]
  refine ⟨Units.map e.symm.toMonoidHom α', by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [e, hα', carayolTwistJ, carayolTwistI], fun w x hx ↦ ?_⟩
  have h1 (y : carayolAlg D (cmCompositum F d)) : (e y).re = y.re := rfl
  have hinv : e ((Units.map e.symm.toMonoidHom α')⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val = (α'⁻¹ : (carayolAlg D' (cmCompositum F d))ˣ).val := by rw [← map_inv]; simp
  have hval : e ((Units.map e.symm.toMonoidHom α' : (carayolAlg D (cmCompositum F d))ˣ).val) = α'.val := by simp
  have htrd : quatTrd (x * carayolInv (Units.map e.symm.toMonoidHom α') x) = quatTrd (e x * carayolInv α' (e x)) := by
    simp only [quatTrd, LinearMap.coe_mk, AddHom.coe_mk, ← h1, map_mul, carayolInv, he_star, hinv, hval]
  rw [htrd]; exact hpos' w (e x) (fun h0 ↦ hx (e.injective (by simpa using h0)))

/-- Positivity of `carayolTwistK`: when `a * b > 0` at all real places and `u² - d a b` has
opposite sign to `a` at every real place, `carayolTwistK F D d u` is a unit defining a positive
involution at every infinite place of `E_d`. -/
theorem exists_unit_pos_of_twistK {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] {u : F}
    (hab : ∀ τ : InfinitePlace F, 0 < realEmb τ D.a * realEmb τ D.b)
    (hsign : ∀ τ : InfinitePlace F, 0 < -realEmb τ D.a / (realEmb τ u ^ 2 - (d : ℝ) * realEmb τ D.a * realEmb τ D.b)) :
    ∃ α : (carayolAlg D (cmCompositum F d))ˣ, α.val = carayolTwistK F D d u ∧
      ∀ w : InfinitePlace (cmCompositum F d), IsPositiveInvAt α w := by
  let Δ : F := u ^ 2 - (d : F) * D.a * D.b
  have hΔ : Δ ≠ 0 := twist_denom_ne_zero fun τ ↦ ⟨-realEmb τ D.a, by simpa [Δ] using hsign τ⟩
  have hsq : sqrtNegDGen F d * sqrtNegDGen F d = -(d : cmCompositum F d) := by simpa [sq] using sqrtNegDGen_sq F d
  obtain ⟨α, hα, hαinv⟩ := unit_of_twist_norm (carayolTwistK F D d u) hΔ
    (by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolTwistK, Δ, mul_assoc, hsq] <;> ring)
    (by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolTwistK, Δ, mul_assoc, hsq] <;> ring)
  refine ⟨α, hα, fun w x hx ↦ ?_⟩; obtain ⟨τ, hτ⟩ := infPlace_realEmb_of_cm d w
  let a := realEmb τ D.a; let b := realEmb τ D.b; let uR := realEmb τ u; let ΔR := uR ^ 2 - (d : ℝ) * a * b
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab τ).ne'
  have hΔR : ΔR ≠ 0 := by simpa [Δ, ΔR, a, b, uR] using (map_ne_zero_iff _ (realEmb τ).injective).mpr hΔ
  have hb_pos : 0 < -b / ΔR := by rw [show -b / ΔR = (-a / ΔR) * (a * b) / a ^ 2 by field_simp [ha0]]; exact div_pos (mul_pos (hsign τ) (hab τ)) (sq_pos_iff.mpr ha0)
  rcases x with ⟨x₀, x₁, x₂, x₃⟩
  let z₀ := w.embedding x₀; let z₁ := w.embedding x₁; let z₂ := w.embedding x₂; let z₃ := w.embedding x₃; let σ := w.embedding (sqrtNegDGen F d)
  have hσ2 : σ ^ 2 = -(d : ℂ) := by rw [← map_pow, sqrtNegDGen_sq, map_neg, map_natCast]
  have hσs : starRingEnd ℂ (w.embedding (sqrtNegDGen F d)) = -w.embedding (sqrtNegDGen F d) := by
    rw [← Complex.star_def, ← New.map_star_complex, cmCompositum_star_sqrtNegDGen, map_neg]
  have h_id : w.embedding (quatTrd (⟨x₀, x₁, x₂, x₃⟩ * carayolInv α ⟨x₀, x₁, x₂, x₃⟩)) =
      (((2 : ℝ) * Complex.normSq z₀ + 2 * (a * b) * Complex.normSq z₃ +
        2 * (-a / ΔR) * Complex.normSq ((uR : ℂ) * z₁ + σ * (b : ℂ) * z₂) +
        2 * (-b / ΔR) * Complex.normSq ((a : ℂ) * σ * z₁ - (uR : ℂ) * z₂) : ℝ) : ℂ) := by
    have hΔ_C : ((uR : ℂ) ^ 2 - (d : ℂ) * (a : ℂ) * (b : ℂ)) ≠ 0 := by exact_mod_cast hΔR
    rw [embed_quatTrd_twist w hα hαinv hτ]
    have hnorm (z : ℂ) : (Complex.normSq z : ℂ) = z * star z := by simpa [Complex.star_def] using (Complex.mul_conj z).symm
    dsimp only [z₀, z₁, z₂, z₃, σ, a, b, uR, ΔR] at hσ2 hΔ_C ⊢
    rw [show realEmb τ Δ = realEmb τ u ^ 2 - (d : ℝ) * realEmb τ D.a * realEmb τ D.b by simp [Δ]]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat, map_zero, QuaternionAlgebra.re_mul,
      QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star,
      QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, QuaternionAlgebra.re_smul,
      QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul]
    simp only [hnorm, star_add, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal, hσs]
    field_simp [hΔ_C]
    linear_combination (realEmb τ D.a : ℂ) * (realEmb τ D.b : ℂ) *
      ((realEmb τ D.a : ℂ) * (realEmb τ D.b : ℂ) * (w.embedding x₃ * starRingEnd ℂ (w.embedding x₃)) + w.embedding x₀ * starRingEnd ℂ (w.embedding x₀)) * hσ2
  rw [h_id, Complex.ofReal_re]
  refine sum_four_pos (by norm_num) (by linarith [hab τ]) (by linarith [hsign τ]) (by linarith) ?_
  by_contra h; push Not at h; rcases h with ⟨h0, h3, hw1, hw2⟩
  have hΔR_C : (ΔR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔR
  have hz1 : z₁ = 0 := mul_left_cancel₀ (neg_ne_zero.mpr hΔR_C) <| by dsimp only [ΔR]; push_cast; linear_combination -(uR : ℂ) * hw1 - σ * (b : ℂ) * hw2 + (a : ℂ) * (b : ℂ) * z₁ * hσ2
  have hz2 : z₂ = 0 := mul_left_cancel₀ (neg_ne_zero.mpr hΔR_C) <| by dsimp only [ΔR]; push_cast; linear_combination -(a : ℂ) * σ * hw1 + (uR : ℂ) * hw2 + (a : ℂ) * (b : ℂ) * z₂ * hσ2
  exact ne_zero_of_places hx h0 hz1 hz2 h3

private lemma exists_u_of_sign_cond (τ₀ : InfinitePlace F) (A B : InfinitePlace F → ℝ)
    (hA0 : 0 < A τ₀) (hA_neg : ∀ τ, τ ≠ τ₀ → A τ < 0) (hB0 : B τ₀ < 0) :
    ∃ u : F, ∀ τ : InfinitePlace F, 0 < -A τ / (realEmb τ u ^ 2 + B τ) := by
  let ε := Real.sqrt (-B τ₀); let M := Real.sqrt (∑ τ : InfinitePlace F, |B τ|)
  obtain ⟨u, hu0, hu_gt⟩ := exists_real_approx_at_place τ₀ ε M (Real.sqrt_pos.mpr (neg_pos.mpr hB0))
  refine ⟨u, fun τ ↦ ?_⟩; by_cases h : τ = τ₀
  · rw [h]; have hsq : realEmb τ₀ u ^ 2 < -B τ₀ := by
      rw [← sq_abs (realEmb τ₀ u)]; exact (pow_lt_pow_left₀ hu0 (abs_nonneg _) two_ne_zero).trans_eq (Real.sq_sqrt (neg_pos.mpr hB0).le)
    exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hA0) (by linarith)
  · have hle : |B τ| ≤ M ^ 2 := by rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]; exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (B x)) (Finset.mem_univ τ)
    have hsq : M ^ 2 < realEmb τ u ^ 2 := by rw [← sq_abs (realEmb τ u)]; exact pow_lt_pow_left₀ (hu_gt τ h) (Real.sqrt_nonneg _) two_ne_zero
    exact div_pos (neg_pos.mpr (hA_neg τ h)) (by linarith [neg_le_abs (B τ)])

/-- **Unconditional Carayol PEL Datum Existence**: for any totally real number field `F`, any
indefinite Shimura-curve quaternion algebra `D` split at `τ₀` and ramified at all `τ ≠ τ₀`, and
any `d ≡ 3 [MOD 4]`, there exists a `CarayolPELDatum F D τ₀ (cmCompositum F d)`. -/
theorem exists_carayolPELDatum (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] :
    Nonempty (CarayolPELDatum F D τ₀ (cmCompositum F d)) := by
  have hd : d ≠ 0 := by have := Fact.out (p := d % 4 = 3); omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  obtain ⟨hγ_unit, hγ_skew⟩ := carayolSkewElem_isUnit_and_skew D d
  have ha0 : realEmb τ₀ D.a ≠ 0 := (map_ne_zero_iff _ (realEmb τ₀).injective).mpr D.ha
  have hb0 : realEmb τ₀ D.b ≠ 0 := (map_ne_zero_iff _ (realEmb τ₀).injective).mpr D.hb
  have hram : ∀ τ : InfinitePlace F, τ ≠ τ₀ → realEmb τ D.a < 0 ∧ realEmb τ D.b < 0 := fun τ hτ ↦ realEmb_a_b_neg_of_not_split (hindef.2 τ hτ)
  let mkDatum : ∀ (α : (carayolAlg D (cmCompositum F d))ˣ), carayolStar α.val = α.val → (∀ w, IsPositiveInvAt α w) →
      Nonempty (CarayolPELDatum F D τ₀ (cmCompositum F d)) :=
    fun α h_herm h_pos ↦ ⟨⟨cmCompositum_finrank_eq_two F hd, cmCompositum_star_algebraMap F d, α, h_herm, h_pos, hγ_unit.unit, hγ_skew α⟩⟩
  rcases lt_or_gt_of_ne hb0 with hb_neg | hb_pos
  · have ha_pos := (realEmb_a_or_b_pos_of_split hindef.1).resolve_right (not_lt.mpr hb_neg.le)
    obtain ⟨u, hsign⟩ := exists_u_of_sign_cond τ₀ (fun τ ↦ realEmb τ D.a) (fun τ ↦ (d : ℝ) * realEmb τ D.b) ha_pos (fun τ h ↦ (hram τ h).1) (by nlinarith)
    obtain ⟨α, hα, hpos⟩ := exists_unit_pos_of_twistJ (fun τ ↦ if h : τ = τ₀ then h ▸ hb_neg else (hram τ h).2) hsign
    exact mkDatum α (hα ▸ (carayolTwist_herm D d u).2.1) hpos
  · rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
    · obtain ⟨u, hsign⟩ := exists_u_of_sign_cond τ₀ (fun τ ↦ realEmb τ D.b) (fun τ ↦ (d : ℝ) * realEmb τ D.a) hb_pos (fun τ h ↦ (hram τ h).2) (by nlinarith)
      obtain ⟨α, hα, hpos⟩ := exists_unit_pos_of_twistI (fun τ ↦ if h : τ = τ₀ then h ▸ ha_neg else (hram τ h).1) hsign
      exact mkDatum α (hα ▸ (carayolTwist_herm D d u).1) hpos
    · have hpos3 : 0 < (d : ℝ) * realEmb τ₀ D.a * realEmb τ₀ D.b := mul_pos (mul_pos hd_pos ha_pos) hb_pos
      obtain ⟨u, hsign⟩ := exists_u_of_sign_cond τ₀ (fun τ ↦ realEmb τ D.a) (fun τ ↦ -(d : ℝ) * realEmb τ D.a * realEmb τ D.b) ha_pos (fun τ h ↦ (hram τ h).1) (by linarith)
      obtain ⟨α, hα, hpos⟩ := exists_unit_pos_of_twistK
        (fun τ ↦ if h : τ = τ₀ then h ▸ mul_pos ha_pos hb_pos else mul_pos_of_neg_of_neg (hram τ h).1 (hram τ h).2)
        (fun τ ↦ by simpa [sub_eq_add_neg, neg_mul] using hsign τ)
      exact mkDatum α (hα ▸ (carayolTwist_herm D d u).2.2) hpos

end ExistenceOfPELDatum

end Lib.HilbertGalois.Carayol
