module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.LineBundlePow
public import Lib.Shimura.ArcExtension
public import Lib.Shimura.GoodReduction.TorsionSizes
import Lib.Shimura.AbelianScheme.Pairings
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Canonical `[m]^* L ≅ L^{⊗ m²}` Trivialisation and Torsion Valuation Identity

Proves the algebraic isomorphism `[m]^* L ≅ lineBundlePow L (m ^ 2)` for line bundles satisfying
the parallelogram law over a local ring, its compatibility under base change, the constancy of the
associated theta-function ratio along a complex uniformisation, and the resulting complex and
valuation identities at `m`-torsion points.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Over
open New New.LineBundle New.ThetaTori New.Variety
open scoped NNReal

namespace Lib.HilbertModularForms.Geometry.Engine

section Algebraic

/-- Over a local ring, if `L` satisfies the parallelogram law then `[m]^* L ≅ L^{⊗ m²}`. -/
theorem pull_nsmul_isIsomorphic_lineBundlePow
    {R : Type} [CommRing R] [IsLocalRing R] {A : Over (Spec (.of R))} [AddObj A]
    {ι : Type} (L : New.LineBundle A.left ι) (h_par : L.picClass.ParallelogramLaw) (m : ℕ) :
    (L.pull (m • 𝟙 A).left).IsIsomorphic (lineBundlePow L (m ^ 2)) := by
  rw [← New.LineBundle.picClass_eq_iff, ← New.Pic.pull_picClass,
    New.Variety.pull_nsmul_eq_sq_smul h_par m, lineBundlePow_picClass]

/-- Pulling back the difference bundle `([m]^* L) ⊗ (L^{⊗ m²})⁻¹` along a morphism `p`
commuting with `[m]` gives the corresponding difference bundle for `L.pull p`. -/
lemma pull_nsmul_mul_pow_inv_pull
    {S S' : Scheme.{0}} {𝒜 : Over S'} [AddObj 𝒜] {A_ℂ : Over S} [AddObj A_ℂ]
    {ι : Type} (L : New.LineBundle 𝒜.left ι) (m : ℕ) {p : A_ℂ.left ⟶ 𝒜.left}
    (hp : (m • 𝟙 A_ℂ).left ≫ p = p ≫ (m • 𝟙 𝒜).left) :
    ((L.pull (m • 𝟙 𝒜).left).mul (lineBundlePow L (m ^ 2)).inv).pull p =
      ((L.pull p).pull (m • 𝟙 A_ℂ).left).mul (lineBundlePow (L.pull p) (m ^ 2)).inv := by
  ext i
  · simp only [LineBundle.pull_opens, LineBundle.mul_opens, LineBundle.inv_opens,
      lineBundlePow_opens, Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, hp]
  · simp only [LineBundle.pull_transition, LineBundle.mul_transition, LineBundle.inv_transition,
      lineBundlePow_transition, New.PointFn.pull, Pi.mul_apply, Pi.pow_apply, Category.assoc, hp]

/-- Pulling back a frame of `([m]^* L) ⊗ (L^{⊗ m²})⁻¹` along a morphism commuting with `[m]`
produces a frame of `([m]^* (L.pull p)) ⊗ ((L.pull p)^{⊗ m²})⁻¹`. -/
theorem isFrame_pull_nsmul_mul_pow_inv_pull
    {S S' : Scheme.{0}} {𝒜 : Over S'} [AddObj 𝒜] {A_ℂ : Over S} [AddObj A_ℂ]
    {ι : Type} {L : New.LineBundle 𝒜.left ι} {m : ℕ} {p : A_ℂ.left ⟶ 𝒜.left}
    (hp : (m • 𝟙 A_ℂ).left ≫ p = p ≫ (m • 𝟙 𝒜).left)
    {w : ι × ι → New.PointFn 𝒜.left}
    (hw : ((L.pull (m • 𝟙 𝒜).left).mul (lineBundlePow L (m ^ 2)).inv).IsFrame w) :
    (((L.pull p).pull (m • 𝟙 A_ℂ).left).mul (lineBundlePow (L.pull p) (m ^ 2)).inv).IsFrame
      (fun idx ↦ (w idx).pull p) :=
  pull_nsmul_mul_pow_inv_pull L m hp ▸ hw.pull p

/-- Pulling back a frame of `([m]^* L) ⊗ (L^{⊗ m²})⁻¹` along a group base change produces a
frame of `([m]^* (L.pull p.left)) ⊗ ((L.pull p.left)^{⊗ m²})⁻¹`. -/
theorem isFrame_pull_nsmul_mul_pow_inv_baseChange
    {S S' : Scheme.{0}} {b : S ⟶ S'} {O : Type} [CommRing O]
    {𝒜 : Over S'} [AddObj 𝒜] [ModuleObj O 𝒜] {A_ℂ : Over S} [AddObj A_ℂ] [ModuleObj O A_ℂ]
    {p : (Over.map b).obj A_ℂ ⟶ 𝒜} (hbc : New.IsGroupBaseChange (R := O) b p)
    {ι : Type} {L : New.LineBundle 𝒜.left ι} {m : ℕ}
    {w : ι × ι → New.PointFn 𝒜.left}
    (hw : ((L.pull (m • 𝟙 𝒜).left).mul (lineBundlePow L (m ^ 2)).inv).IsFrame w) :
    (((L.pull p.left).pull (m • 𝟙 A_ℂ).left).mul (lineBundlePow (L.pull p.left) (m ^ 2)).inv).IsFrame
      (fun idx ↦ (w idx).pull p.left) :=
  isFrame_pull_nsmul_mul_pow_inv_pull (hbc.nsmul_id_comp m) hw

end Algebraic

section MultiplierHelpers

/-- On a lattice `Λ`, an Appell–Humbert multiplier satisfies `χ (m • l) = χ l ^ m`. -/
lemma isAppellHumbert_apply_nsmul {V : Type} [FinComplexSpace V] {Λ : Submodule ℤ V}
    {B : ThetaTori.LatticeForm Λ} {χ : V → ℂ} (hAH : IsAppellHumbert B χ)
    {l : V} (hl : l ∈ Λ) (m : ℕ) : χ (m • l) = χ l ^ m := by
  have hχ0 : χ 0 = 1 := by
    have hsc := hAH.semicharacter 0 Λ.zero_mem 0 Λ.zero_mem
    have hne : χ 0 ≠ 0 := fun h0 ↦ by simpa [h0] using hAH.norm_eq_one 0 Λ.zero_mem
    simpa [riemannForm_self, hne] using hsc.symm
  induction m with
  | zero => simpa using hχ0
  | succ k ih =>
    have hsc := hAH.semicharacter (k • l) (nsmul_mem hl k) l hl
    have hR : B.riemannForm l (k • l) = 0 := by
      rw [map_nsmul, nsmul_eq_mul, riemannForm_self, mul_zero]
    rw [succ_nsmul, hsc, hR, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ih, pow_succ]

/-- When `χ ^ 2 = 1` on `Λ`, `χ (m • l) = χ l ^ (m ^ 2)` for all `m : ℕ`. -/
lemma isAppellHumbert_apply_nsmul_eq_pow_sq_of_sq_eq_one
    {V : Type} [FinComplexSpace V] {Λ : Submodule ℤ V}
    {B : ThetaTori.LatticeForm Λ} {χ : V → ℂ} (hAH : IsAppellHumbert B χ)
    (hχ2 : ∀ l ∈ Λ, χ l ^ 2 = 1) (m : ℕ) {l : V} (hl : l ∈ Λ) :
    χ (m • l) = χ l ^ (m ^ 2) := by
  rw [isAppellHumbert_apply_nsmul hAH hl m]
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : χ l ^ (k + k) = 1 := by
      rw [← two_mul, pow_mul, hχ2 l hl, one_pow]
    have hsq : χ l ^ ((k + k) ^ 2) = 1 := by
      rw [show (k + k) ^ 2 = 2 * (2 * k ^ 2) by ring, pow_mul, hχ2 l hl, one_pow]
    rw [h2k, hsq]
  · have h2k1 : χ l ^ (2 * k + 1) = χ l := by
      rw [pow_add, pow_mul, hχ2 l hl, one_pow, one_mul, pow_one]
    have hsq : χ l ^ ((2 * k + 1) ^ 2) = χ l := by
      rw [show (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 by ring, pow_add, pow_mul,
        hχ2 l hl, one_pow, one_mul, pow_one]
    rw [h2k1, hsq]

/-- When `χ ^ d = 1` on `Λ` and `d ∣ m ∨ d ∣ m - 1`, `χ (m • l) = χ l ^ (m ^ 2)`. -/
lemma isAppellHumbert_apply_nsmul_eq_pow_sq_of_dvd
    {V : Type} [FinComplexSpace V] {Λ : Submodule ℤ V}
    {B : ThetaTori.LatticeForm Λ} {χ : V → ℂ} (hAH : IsAppellHumbert B χ)
    {d : ℕ} (hχd : ∀ l ∈ Λ, χ l ^ d = 1) {m : ℕ} (hm : d ∣ m ∨ d ∣ m - 1)
    {l : V} (hl : l ∈ Λ) :
    χ (m • l) = χ l ^ (m ^ 2) := by
  rw [isAppellHumbert_apply_nsmul hAH hl m]
  rcases hm with ⟨k, rfl⟩ | ⟨k, hk⟩
  · have hk1 : χ l ^ (d * k) = 1 := by rw [pow_mul, hχd l hl, one_pow]
    have hk2 : χ l ^ ((d * k) ^ 2) = 1 := by
      rw [show (d * k) ^ 2 = d * (d * k ^ 2) by ring, pow_mul, hχd l hl, one_pow]
    rw [hk1, hk2]
  · cases m with
    | zero => simp
    | succ n =>
      have hn : n = d * k := by simpa using hk
      have hsq : χ l ^ ((n + 1) ^ 2) = χ l ^ (n + 1) := by
        rw [show (n + 1) ^ 2 = (n + 1) + d * (k * (n + 1)) by rw [hn]; ring,
          pow_add, pow_mul, hχd l hl, one_pow, mul_one]
      exact hsq.symm

end MultiplierHelpers

section AnalyticAndValuation

private lemma atGeneric_nsmul {V : Type} [FinComplexSpace V]
    {A_ℂ : Over (Spec (.of ℂ))} [New.IsAbelianScheme A_ℂ]
    (u : Uniformisation A_ℂ V) (m : ℕ) (z : V) :
    atGeneric u.expMap z ≫ (m • 𝟙 A_ℂ).left = atGeneric u.expMap (m • z) := by
  change (u.expMap z).left ≫ (m • 𝟙 A_ℂ).left = (u.expMap (m • z)).left
  rw [← Over.comp_left, AddMonObj.comp_nsmul, Category.comp_id, map_nsmul]

private lemma isAppellHumbert_apply_ne_zero {V : Type} [FinComplexSpace V] {Λ : Submodule ℤ V}
    {B : ThetaTori.LatticeForm Λ} {χ : V → ℂ} (hAH : IsAppellHumbert B χ)
    {l : V} (hl : l ∈ Λ) : χ l ≠ 0 := fun h0 ↦ by
  simpa [h0] using hAH.norm_eq_one l hl

private lemma latticeForm_nsmul_apply {V : Type} [FinComplexSpace V]
    {Λ : Submodule ℤ V} (B : ThetaTori.LatticeForm Λ) (m : ℕ) (u v : V) :
    B (m • u) (m • v) = (m : ℂ) ^ 2 * B u v := by
  rw [map_nsmul B m u, _root_.smul_apply, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- Along a uniformisation `u`, any frame `w` of `([m]^* L) ⊗ (L^{⊗ m²})⁻¹` has constant
theta-coordinate ratio `w (p, j) (exp z) * θ (m • z) p / θ z j ^ (m ^ 2)` across all
charts `(p, j)` and points `z : V`. -/
theorem frame_theta_ratio_const
    {V : Type} [FinComplexSpace V]
    {A_ℂ : Over (Spec (.of ℂ))} [New.IsAbelianScheme A_ℂ]
    {u : Uniformisation A_ℂ V} {ι : Type} {L : New.LineBundle A_ℂ.left ι}
    {B : ThetaTori.LatticeForm u.lattice} {χ : V → ℂ} {θ : V → ι → ℂ}
    (h : HasThetaCoords u.lattice (atGeneric u.expMap) L B χ θ)
    {m : ℕ} (h_chi : ∀ l ∈ u.lattice, χ (m • l) = χ l ^ (m ^ 2))
    {w : ι × ι → New.PointFn A_ℂ.left}
    (hw : ((L.pull (m • 𝟙 A_ℂ).left).mul (lineBundlePow L (m ^ 2)).inv).IsFrame w)
    {z : V} {p j p₀ j₀ : ι}
    (hp : θ (m • z) p ≠ 0) (hj : θ z j ≠ 0)
    (hp₀ : θ 0 p₀ ≠ 0) (hj₀ : θ 0 j₀ ≠ 0) :
    w (p, j) (.of ℂ) (atGeneric u.expMap z) * θ (m • z) p / θ z j ^ (m ^ 2) =
      w (p₀, j₀) (.of ℂ) (atGeneric u.expMap 0) * θ 0 p₀ / θ 0 j₀ ^ (m ^ 2) := by
  let M := (L.pull (m • 𝟙 A_ℂ).left).mul (lineBundlePow L (m ^ 2)).inv
  have hθ_add : ∀ (i : ι) (l : V), l ∈ u.lattice → ∀ (y : V),
      θ (y + l) i = χ l * Complex.exp (B l y + B l l / 2) * θ y i :=
    fun i l hl y ↦ (h.mem_thetaSpace i).2 l hl y
  have hlands (q : ι × ι) (y : V) :
      New.LandsIn (atGeneric u.expMap y) (M.opens q) ↔ θ (m • y) q.1 ≠ 0 ∧ θ y q.2 ≠ 0 := by
    simp only [M, LineBundle.mul_opens, LineBundle.inv_opens, lineBundlePow_opens,
      LineBundle.pull_opens, New.landsIn_inf, New.landsIn_preimage, atGeneric_nsmul]
    rw [(h.hasFieldCoords (m • y)).landsIn_iff_isUnit,
      (h.hasFieldCoords y).landsIn_iff_isUnit, isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  choose q hq using fun y : V ↦ M.exists_landsIn (atGeneric u.expMap y)
  let g (y : V) : ℂ :=
    w (q y) (.of ℂ) (atGeneric u.expMap y) * θ (m • y) (q y).1 / θ y (q y).2 ^ (m ^ 2)
  have hg_eq (idx : ι × ι) (y : V)
      (hidx : New.LandsIn (atGeneric u.expMap y) (M.opens idx)) :
      g y = w idx (.of ℂ) (atGeneric u.expMap y) * θ (m • y) idx.1 / θ y idx.2 ^ (m ^ 2) := by
    obtain ⟨h1q, h2q⟩ := (hlands (q y) y).mp (hq y)
    obtain ⟨h1i, h2i⟩ := (hlands idx y).mp hidx
    have htr := hw.1.2 (q y) idx (.of ℂ) (atGeneric u.expMap y) (hq y) hidx
    change w (q y) (.of ℂ) (atGeneric u.expMap y) =
      (L.transition (q y).1 idx.1 (.of ℂ) (atGeneric u.expMap y ≫ (m • 𝟙 A_ℂ).left) *
        L.transition idx.2 (q y).2 (.of ℂ) (atGeneric u.expMap y) ^ (m ^ 2)) *
        w idx (.of ℂ) (atGeneric u.expMap y) at htr
    rw [atGeneric_nsmul,
      (h.hasFieldCoords (m • y)).transition_eq_mul_inverse h1q.isUnit,
      (h.hasFieldCoords y).transition_eq_mul_inverse h2i.isUnit,
      Ring.inverse_eq_inv', mul_pow, inv_pow] at htr
    dsimp only [g]
    rw [htr]
    field_simp [h1q, h2q, h1i, h2i]
  have hg_diff : Differentiable ℂ g := fun y₀ ↦ by
    obtain ⟨h_near, h_an⟩ := u.holomorphicAt y₀ (hw.1.1 (q y₀)) (hq y₀)
    obtain ⟨_, h2q⟩ := (hlands (q y₀) y₀).mp (hq y₀)
    have hθ1 : DifferentiableAt ℂ (fun y : V ↦ θ (m • y) (q y₀).1) y₀ :=
      ((h.mem_thetaSpace (q y₀).1).1).differentiableAt.comp y₀
        ((differentiableAt_id.const_smul (m : ℂ)).congr_of_eventuallyEq
          (.of_forall fun y ↦ (Nat.cast_smul_eq_nsmul ℂ m y).symm))
    have hθ2 : DifferentiableAt ℂ (fun y : V ↦ (θ y (q y₀).2 ^ (m ^ 2))⁻¹) y₀ :=
      ((((h.mem_thetaSpace (q y₀).2).1 y₀).fun_pow (m ^ 2)).fun_inv
        (pow_ne_zero (m ^ 2) h2q))
    exact (show DifferentiableAt ℂ (fun y : V ↦
        w (q y₀) (.of ℂ) (atGeneric u.expMap y) * θ (m • y) (q y₀).1 /
          θ y (q y₀).2 ^ (m ^ 2)) y₀ by
      simpa only [div_eq_mul_inv] using (h_an.differentiableAt.fun_mul hθ1).fun_mul hθ2).congr_of_eventuallyEq
      (h_near.mono fun y hy ↦ hg_eq (q y₀) y hy)
  have hg_per (l : V) (hl : l ∈ u.lattice) (y : V) : g (y + l) = g y := by
    have hq_add : New.LandsIn (atGeneric u.expMap (y + l)) (M.opens (q y)) := by
      rw [u.atGeneric_add_of_mem l hl y]
      exact hq y
    have hθ1 : θ (m • (y + l)) (q y).1 =
        (χ l * Complex.exp (B l y + B l l / 2)) ^ (m ^ 2) * θ (m • y) (q y).1 := by
      rw [smul_add, hθ_add (q y).1 (m • l) (nsmul_mem hl m) (m • y),
        h_chi l hl, latticeForm_nsmul_apply, latticeForm_nsmul_apply, mul_pow, ← Complex.exp_natCast_mul]
      congr 2
      push_cast
      ring_nf
    have hθ2 : θ (y + l) (q y).2 ^ (m ^ 2) =
        (χ l * Complex.exp (B l y + B l l / 2)) ^ (m ^ 2) * θ y (q y).2 ^ (m ^ 2) := by
      rw [hθ_add (q y).2 l hl y, mul_pow]
    have hfac_ne : (χ l * Complex.exp (B l y + B l l / 2)) ^ (m ^ 2) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (isAppellHumbert_apply_ne_zero h.isAppellHumbert hl)
        (Complex.exp_ne_zero _))
    rw [hg_eq (q y) (y + l) hq_add, u.atGeneric_add_of_mem l hl y, hθ1, hθ2]
    dsimp only [g]
    rw [show w (q y) (.of ℂ) (atGeneric u.expMap y) *
          ((χ l * Complex.exp (B l y + B l l / 2)) ^ (m ^ 2) * θ (m • y) (q y).1) =
        (χ l * Complex.exp (B l y + B l l / 2)) ^ (m ^ 2) *
          (w (q y) (.of ℂ) (atGeneric u.expMap y) * θ (m • y) (q y).1) by ring,
      mul_div_mul_left _ _ hfac_ne]
  have hg_const : g z = g 0 := by
    have h0_AH : IsAppellHumbert (L := u.lattice) (0 : ThetaTori.LatticeForm u.lattice) 1 := by
      simp [isAppellHumbert_iff]
    simpa using h0_AH.apply_smul_of_nonpos ⟨hg_diff, fun l hl y ↦ by simpa using hg_per l hl y⟩
      z (by simp) 1
  rw [hg_eq (p, j) z ((hlands (p, j) z).mpr ⟨hp, hj⟩),
    hg_eq (p₀, j₀) 0 ((hlands (p₀, j₀) 0).mpr ⟨by simpa using hp₀, hj₀⟩), smul_zero] at hg_const
  exact hg_const

/-- Complex identity evaluating a global section `F : L.H0 ℂ` and a canonical trivialisation
frame `w` at an `m`-torsion point `x` (`m • x = l ∈ u.lattice`). -/
theorem frame_thetaEval_torsion_eq
    {V : Type} [FinComplexSpace V]
    {A_ℂ : Over (Spec (.of ℂ))} [New.IsAbelianScheme A_ℂ]
    {u : Uniformisation A_ℂ V} {ι : Type} {L : New.LineBundle A_ℂ.left ι}
    {B : ThetaTori.LatticeForm u.lattice} {χ : V → ℂ} {θ : V → ι → ℂ}
    (h : HasThetaCoords u.lattice (atGeneric u.expMap) L B χ θ)
    {m : ℕ} (h_chi : ∀ l ∈ u.lattice, χ (m • l) = χ l ^ (m ^ 2))
    {w : ι × ι → New.PointFn A_ℂ.left}
    (hw : ((L.pull (m • 𝟙 A_ℂ).left).mul (lineBundlePow L (m ^ 2)).inv).IsFrame w)
    (F : L.H0 ℂ) {x l : V} (hl : l ∈ u.lattice) (hx : m • x = l)
    {p₀ j j₀ : ι} (hp₀ : θ 0 p₀ ≠ 0) (hj : θ x j ≠ 0) (hj₀ : θ 0 j₀ ≠ 0) :
    w (p₀, j) (.of ℂ) (atGeneric u.expMap x) * χ l * Complex.exp ((m : ℂ) ^ 2 * B x x / 2) *
        (F.val j (.of ℂ) (atGeneric u.expMap x)) ^ (m ^ 2) * thetaEval h F 0 ^ (m ^ 2) =
      w (p₀, j₀) (.of ℂ) (atGeneric u.expMap 0) *
        (F.val j₀ (.of ℂ) (atGeneric u.expMap 0)) ^ (m ^ 2) * thetaEval h F x ^ (m ^ 2) := by
  have hθ_mx : θ (m • x) p₀ = χ l * Complex.exp ((m : ℂ) ^ 2 * B x x / 2) * θ 0 p₀ := by
    have hBll : B l l = (m : ℂ) ^ 2 * B x x := by rw [← hx, latticeForm_nsmul_apply]
    calc θ (m • x) p₀ = θ (0 + l) p₀ := by rw [zero_add, hx]
      _ = χ l * Complex.exp (B l 0 + B l l / 2) * θ 0 p₀ := (h.mem_thetaSpace p₀).2 l hl 0
      _ = χ l * Complex.exp ((m : ℂ) ^ 2 * B x x / 2) * θ 0 p₀ := by rw [map_zero, zero_add, hBll]
  have hp : θ (m • x) p₀ ≠ 0 := by
    rw [hθ_mx]
    exact mul_ne_zero (mul_ne_zero (isAppellHumbert_apply_ne_zero h.isAppellHumbert hl)
      (Complex.exp_ne_zero _)) hp₀
  have hratio := frame_theta_ratio_const h h_chi hw hp hj hp₀ hj₀
  rw [hθ_mx, div_eq_div_iff (pow_ne_zero _ hj) (pow_ne_zero _ hj₀)] at hratio
  have hratio' :
      w (p₀, j) (.of ℂ) (atGeneric u.expMap x) * χ l * Complex.exp ((m : ℂ) ^ 2 * B x x / 2) *
          θ 0 j₀ ^ (m ^ 2) =
        w (p₀, j₀) (.of ℂ) (atGeneric u.expMap 0) * θ x j ^ (m ^ 2) :=
    mul_right_cancel₀ hp₀ (by linear_combination hratio)
  have hx_eval : thetaEval h F x = F.val j (.of ℂ) (atGeneric u.expMap x) * θ x j := by
    rw [(thetaEval_eq_iff h F (thetaEval h F)).mp rfl j x hj, div_mul_cancel₀ _ hj]
  have h0_eval : thetaEval h F 0 = F.val j₀ (.of ℂ) (atGeneric u.expMap 0) * θ 0 j₀ := by
    rw [(thetaEval_eq_iff h F (thetaEval h F)).mp rfl j₀ 0 hj₀, div_mul_cancel₀ _ hj₀]
  rw [hx_eval, h0_eval, mul_pow, mul_pow]
  linear_combination (F.val j (.of ℂ) (atGeneric u.expMap x)) ^ (m ^ 2) *
    (F.val j₀ (.of ℂ) (atGeneric u.expMap 0)) ^ (m ^ 2) * hratio'

/-- Valuation identity at an `m`-torsion point `x` (`m ≠ 0`, `m • x = l ∈ u.lattice`):
when `χ l`, `w (p₀, j) (exp x)`, and `w (p₀, j₀) (exp 0)` are `v`-units,
`B.sizeAt v f x * v (F.val j₀ (exp 0)) = B.sizeAt v f 0 * v (F.val j (exp x))`. -/
theorem sizeAt_mul_val_eq_of_torsion
    {V : Type} [FinComplexSpace V]
    {A_ℂ : Over (Spec (.of ℂ))} [New.IsAbelianScheme A_ℂ]
    {u : Uniformisation A_ℂ V} {ι : Type} {L : New.LineBundle A_ℂ.left ι}
    {B : ThetaTori.LatticeForm u.lattice} {χ : V → ℂ} {θ : V → ι → ℂ}
    (h : HasThetaCoords u.lattice (atGeneric u.expMap) L B χ θ)
    {m : ℕ} (hm : m ≠ 0) (h_chi : ∀ l ∈ u.lattice, χ (m • l) = χ l ^ (m ^ 2))
    {w : ι × ι → New.PointFn A_ℂ.left}
    (hw : ((L.pull (m • 𝟙 A_ℂ).left).mul (lineBundlePow L (m ^ 2)).inv).IsFrame w)
    (v : Valuation ℂ ℝ≥0) (F : L.H0 ℂ) {x l : V} (hl : l ∈ u.lattice) (hx : m • x = l)
    {p₀ j j₀ : ι} (hp₀ : θ 0 p₀ ≠ 0) (hj : θ x j ≠ 0) (hj₀ : θ 0 j₀ ≠ 0)
    (hv_chi : v (χ l) = 1)
    (hv_wx : v (w (p₀, j) (.of ℂ) (atGeneric u.expMap x)) = 1)
    (hv_w0 : v (w (p₀, j₀) (.of ℂ) (atGeneric u.expMap 0)) = 1) :
    B.sizeAt v (thetaEval h F) ⟨x, Submodule.mem_torsionPoints_iff.mpr ⟨m, hm, hx ▸ hl⟩⟩ *
        v (F.val j₀ (.of ℂ) (atGeneric u.expMap 0)) =
      B.sizeAt v (thetaEval h F) 0 *
        v (F.val j (.of ℂ) (atGeneric u.expMap x)) := by
  let f := thetaEval h F
  let tx : torsionPoints u.lattice := ⟨x, Submodule.mem_torsionPoints_iff.mpr ⟨m, hm, hx ▸ hl⟩⟩
  have hid := congrArg v (frame_thetaEval_torsion_eq h h_chi hw F hl hx hp₀ hj hj₀)
  simp only [map_mul, map_pow, hv_wx, hv_chi, hv_w0, one_mul] at hid
  have hexp_cancel :
      v (Complex.exp ((m : ℂ) ^ 2 * B x x / 2)) *
        v (Complex.exp (-(B x x / 2))) ^ (m ^ 2) = 1 := by
    rw [← map_pow, ← map_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add,
      show (m : ℂ) ^ 2 * B x x / 2 + ((m ^ 2 : ℕ) : ℂ) * -(B x x / 2) = 0 by push_cast; ring,
      Complex.exp_zero, map_one]
  have hpow :
      (B.sizeAt v f 0 * v (F.val j (.of ℂ) (atGeneric u.expMap x))) ^ (m ^ 2) =
        (B.sizeAt v f tx * v (F.val j₀ (.of ℂ) (atGeneric u.expMap 0))) ^ (m ^ 2) := by
    have h0 : B.sizeAt v f 0 = v (f 0) := by simp [LatticeForm.sizeAt]
    have hx_sz : B.sizeAt v f tx = v (Complex.exp (-(B x x / 2))) * v (f x) := by
      simp [tx, LatticeForm.sizeAt, thetaShift_apply]
    calc (B.sizeAt v f 0 * v (F.val j (.of ℂ) (atGeneric u.expMap x))) ^ (m ^ 2)
        = (v (Complex.exp ((m : ℂ) ^ 2 * B x x / 2)) *
            v (F.val j (.of ℂ) (atGeneric u.expMap x)) ^ (m ^ 2) * v (f 0) ^ (m ^ 2)) *
            v (Complex.exp (-(B x x / 2))) ^ (m ^ 2) := by
          rw [h0, mul_pow]
          calc v (f 0) ^ (m ^ 2) * v (F.val j (.of ℂ) (atGeneric u.expMap x)) ^ (m ^ 2)
              = 1 * (v (F.val j (.of ℂ) (atGeneric u.expMap x)) ^ (m ^ 2) * v (f 0) ^ (m ^ 2)) := by ring
            _ = (v (Complex.exp ((m : ℂ) ^ 2 * B x x / 2)) * v (Complex.exp (-(B x x / 2))) ^ (m ^ 2)) *
                (v (F.val j (.of ℂ) (atGeneric u.expMap x)) ^ (m ^ 2) * v (f 0) ^ (m ^ 2)) := by
              rw [hexp_cancel]
            _ = _ := by ring
      _ = (v (F.val j₀ (.of ℂ) (atGeneric u.expMap 0)) ^ (m ^ 2) * v (f x) ^ (m ^ 2)) *
            v (Complex.exp (-(B x x / 2))) ^ (m ^ 2) := by rw [hid]
      _ = (B.sizeAt v f tx * v (F.val j₀ (.of ℂ) (atGeneric u.expMap 0))) ^ (m ^ 2) := by
          rw [hx_sz]
          ring
  exact (pow_left_inj₀ zero_le zero_le (pow_ne_zero 2 hm)).mp hpow.symm

end AnalyticAndValuation

end Lib.HilbertModularForms.Geometry.Engine
