module

public import Lib.HilbertGalois.Quaternion.HilbertQuotMeasure
public import Lib.HilbertGalois.Quaternion.SiegelTrunc
import Lib.HilbertGalois.Quaternion.GL2TruncCover
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Cusps `P¹(F)`, cusp horoballs, disjointness, and finiteness of cusp orbits

Round-6 shared helper skeleton: `P1Cusp F` actions, `siegelHeightCusp`, `cuspHoroball`,
`siegelHeightCusp_mul_le` (horoball disjointness), and `finite_cuspOrbits`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Projective line setoid on nonzero pairs `(x, y) ∈ F² \ {0}`. -/
def p1CuspSetoid (F : Type*) [Field F] : Setoid {v : F × F // v.1 ≠ 0 ∨ v.2 ≠ 0} where
  r u v := u.1.1 * v.1.2 = v.1.1 * u.1.2
  iseqv :=
    ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun {u v w} h1 h2 ↦ by
      rcases v.2 with hv1 | hv2
      · exact mul_left_cancel₀ hv1 (by linear_combination u.1.1 * h2 + w.1.1 * h1)
      · exact mul_left_cancel₀ hv2 (by linear_combination w.1.2 * h1 + u.1.2 * h2)⟩

/-- Projective line of cusps `P¹(F)`. -/
abbrev P1Cusp (F : Type*) [Field F] : Type _ := Quotient (p1CuspSetoid F)

/-- Left row-vector action `(x, y) ↦ (x, y) · g⁻¹` on `F² \ {0}`. -/
def cuspRowAct (g : GL (Fin 2) F) (v : {v : F × F // v.1 ≠ 0 ∨ v.2 ≠ 0}) :
    {v : F × F // v.1 ≠ 0 ∨ v.2 ≠ 0} :=
  ⟨(v.1.1 * g⁻¹.1 0 0 + v.1.2 * g⁻¹.1 1 0, v.1.1 * g⁻¹.1 0 1 + v.1.2 * g⁻¹.1 1 1), by
    by_contra h; push Not at h
    have hg : g⁻¹.1 * g.1 = 1 := by rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel]; rfl
    have hmul : Matrix.vecMul ![v.1.1, v.1.2] (g⁻¹.1 * g.1) = ![v.1.1, v.1.2] := by rw [hg]; simp
    have h0 : Matrix.vecMul ![v.1.1, v.1.2] g⁻¹.1 = 0 := by
      ext j; fin_cases j <;> [simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h.1;
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h.2]
    rw [← Matrix.vecMul_vecMul, h0, Matrix.zero_vecMul] at hmul
    rcases v.2 with hv | hv <;> [exact hv (congrFun hmul 0).symm; exact hv (congrFun hmul 1).symm]⟩
/-- Left action of `GL₂(F)` on `P1Cusp F` compatible with `siegelHeightAt`. -/
instance instMulActionGL2P1Cusp : MulAction (GL (Fin 2) F) (P1Cusp F) where
  smul g κ := Quotient.liftOn' κ (fun v ↦ Quotient.mk (p1CuspSetoid F) (cuspRowAct g v)) fun u v h ↦
    Quotient.sound (by
      show (u.1.1 * g⁻¹.1 0 0 + u.1.2 * g⁻¹.1 1 0) * (v.1.1 * g⁻¹.1 0 1 + v.1.2 * g⁻¹.1 1 1) =
        (v.1.1 * g⁻¹.1 0 0 + v.1.2 * g⁻¹.1 1 0) * (u.1.1 * g⁻¹.1 0 1 + u.1.2 * g⁻¹.1 1 1)
      have h' : u.1.1 * v.1.2 = v.1.1 * u.1.2 := h
      linear_combination (g⁻¹.1 0 0 * g⁻¹.1 1 1 - g⁻¹.1 1 0 * g⁻¹.1 0 1) * h')
  one_smul κ := Quotient.inductionOn' κ fun v ↦ Quotient.sound (by simp [cuspRowAct])
  mul_smul g₁ g₂ κ := Quotient.inductionOn' κ fun v ↦ Quotient.sound (by
    change _ * _ = _ * _
    simp only [cuspRowAct, mul_inv_rev, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring)
/-- Left action of `projGamma P 𝔫 c` on `P1Cusp F`. -/
instance instMulActionProjGammaP1Cusp (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : MulAction (projGamma P 𝔫 c) (P1Cusp F) where
  smul q κ := Quotient.liftOn' q (fun δ : Gamma P 𝔫 c ↦ δ.1 • κ) fun δ₁ δ₂ h ↦ by
    obtain ⟨⟨a, ha⟩, _⟩ := Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h)
    have hδ₂ : δ₂.1 = δ₁.1 * Matrix.GeneralLinearGroup.scalar (Fin 2) a := by
      have h1 : δ₁.1⁻¹ * δ₂.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) a := ha.symm
      rw [← h1, mul_inv_cancel_left]
    induction κ using Quotient.inductionOn' with
    | h v =>
      rw [hδ₂]; apply Quotient.sound; change _ * _ = _ * _
      simp only [cuspRowAct, mul_inv_rev, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, show (Matrix.GeneralLinearGroup.scalar (Fin 2) a)⁻¹ =
          Matrix.GeneralLinearGroup.scalar (Fin 2) a⁻¹ from
            inv_eq_of_mul_eq_one_left (by ext i j; simp), Matrix.GeneralLinearGroup.coe_scalar]
      simp; ring
  one_smul κ := one_smul (GL (Fin 2) F) κ
  mul_smul q₁ q₂ κ := QuotientGroup.induction_on q₁ fun δ₁ ↦
    QuotientGroup.induction_on q₂ fun δ₂ ↦ by rw [← QuotientGroup.mk_mul]; exact mul_smul δ₁.1 δ₂.1 κ
/-- Cusp represented by row `i` (`0` = top/`σ⁻¹ • 0`, `1` = bottom/`σ⁻¹ • ∞`) of `σ ∈ GL₂(F)`. -/
def cuspOfRow (σ : GL (Fin 2) F) (i : Fin 2) : P1Cusp F :=
  Quotient.mk (p1CuspSetoid F) ⟨(σ.1 i 0, σ.1 i 1), by
    by_contra h; push Not at h
    have hd : σ.1.det = 0 := by
      fin_cases i
      · simp [Matrix.det_fin_two, show σ.1 0 0 = 0 from h.1, show σ.1 0 1 = 0 from h.2]
      · simp [Matrix.det_fin_two, show σ.1 1 0 = 0 from h.1, show σ.1 1 1 = 0 from h.2]
    exact σ.det.ne_zero (by simpa [Matrix.GeneralLinearGroup.val_det_apply] using hd)⟩
abbrev cuspOfBottomRow (σ : GL (Fin 2) F) : P1Cusp F := cuspOfRow σ 1
abbrev cuspOfTopRow (σ : GL (Fin 2) F) : P1Cusp F := cuspOfRow σ 0
/-- Canonical cusp height `siegelHeightCusp P c z κ` on `P1Cusp F`. -/
def siegelHeightCusp (P : PolarizationData F) (c : NarrowClassGroup F)
    (z : HilbertHalfSpace F) (κ : P1Cusp F) : ℝ :=
  siegelHeightAt P c z κ.out.1.1 κ.out.1.2
/-- Open cusp horoball `{z | T < siegelHeightCusp P c z κ}`. -/
def cuspHoroball (P : PolarizationData F) (c : NarrowClassGroup F)
    (κ : P1Cusp F) (T : ℝ) : Set (HilbertHalfSpace F) :=
  {z | T < siegelHeightCusp P c z κ}

private lemma prod_realEmb_eq_norm' (x : F) :
    ∏ w : InfinitePlace F, realEmb w x = (Algebra.norm ℚ x : ℝ) := by
  have h : ((∏ w : InfinitePlace F, realEmb w x : ℝ) : ℂ) = ((Algebra.norm ℚ x : ℚ) : ℂ) := by
    rw [Complex.ofReal_prod]; simp only [realEmb, InfinitePlace.embedding_of_isReal_apply]
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ x), Algebra.norm_eq_prod_embeddings ℚ ℂ x,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x)
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
    refine Fintype.prod_bijective InfinitePlace.embedding ⟨InfinitePlace.embedding_injective F, fun φ ↦
      ⟨InfinitePlace.mk φ, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩ _ _ fun _ ↦ rfl
  exact_mod_cast h

omit [IsTotallyReal F] in
private lemma rowIdeal_ne_zero (P : PolarizationData F) (c : NarrowClassGroup F)
    {x y : F} (hxy : x ≠ 0 ∨ y ≠ 0) : rowIdeal P c x y ≠ 0 := by
  rcases hxy with hx | hy
  · intro h0; have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ x *
        (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) ≤ rowIdeal P c x y := le_sup_left
    rw [h0] at hle
    exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx) (periodIdeal P c).ne_zero (le_antisymm hle bot_le)
  · intro h0; have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ y ≤ rowIdeal P c x y := le_sup_right
    rw [h0] at hle; exact (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy) (le_antisymm hle bot_le)

omit [IsTotallyReal F] in
private lemma absNorm_anti_le {I J : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) (hle : I ≤ J) :
    FractionalIdeal.absNorm J ≤ FractionalIdeal.absNorm I := by
  have hJ : J ≠ 0 := fun h0 ↦ hI (le_antisymm (h0 ▸ hle) bot_le)
  have hle1 : J⁻¹ * I ≤ 1 := by calc J⁻¹ * I ≤ J⁻¹ * J := by gcongr
    _ = 1 := inv_mul_cancel₀ hJ
  obtain ⟨𝔞, h𝔞⟩ : ∃ 𝔞 : Ideal (𝓞 F), (𝔞 : FractionalIdeal (𝓞 F)⁰ F) = J⁻¹ * I := by
    refine ⟨(J⁻¹ * I : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule.comap (Algebra.linearMap (𝓞 F) F), ?_⟩
    ext x; rw [FractionalIdeal.mem_coeIdeal]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx; have hx1 := hle1 hx; rw [FractionalIdeal.mem_one_iff] at hx1
      obtain ⟨a, rfl⟩ := hx1; exact ⟨a, hx, rfl⟩
  have h𝔞_ne : 𝔞 ≠ ⊥ := fun h0 ↦ mul_ne_zero (inv_ne_zero hJ) hI (by rw [← h𝔞, h0, FractionalIdeal.coeIdeal_bot])
  have h1 : (1 : ℚ) ≤ FractionalIdeal.absNorm (J⁻¹ * I) := by
    rw [← h𝔞, FractionalIdeal.coeIdeal_absNorm]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞_ne)
  calc FractionalIdeal.absNorm J = FractionalIdeal.absNorm J * 1 := (mul_one _).symm
    _ ≤ FractionalIdeal.absNorm J * FractionalIdeal.absNorm (J⁻¹ * I) :=
        mul_le_mul_of_nonneg_left h1 (FractionalIdeal.absNorm_nonneg J)
    _ = FractionalIdeal.absNorm I := by rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ hJ, one_mul]

private lemma siegelHeightAt_scale (P : PolarizationData F) (c : NarrowClassGroup F)
    (z : HilbertHalfSpace F) {t : F} (ht : t ≠ 0) (x y : F) :
    siegelHeightAt P c z (t * x) (t * y) = siegelHeightAt P c z x y := by
  have hrow : rowIdeal P c (t * x) (t * y) = FractionalIdeal.spanSingleton (𝓞 F)⁰ t * rowIdeal P c x y := by
    simp only [rowIdeal, map_mul, mul_add, mul_assoc]
  have hnorm : ((FractionalIdeal.absNorm (rowIdeal P c (t * x) (t * y)) : ℝ) ^ 2) =
      ((Algebra.norm ℚ t : ℝ) ^ 2) * ((FractionalIdeal.absNorm (rowIdeal P c x y) : ℝ) ^ 2) := by
    rw [hrow, map_mul, FractionalIdeal.absNorm_span_singleton, Rat.cast_mul, Rat.cast_abs, mul_pow, sq_abs]
  have hden : (∏ τ : InfinitePlace F, Complex.normSq ((realEmb τ (t * x) : ℂ) * (z τ : ℂ) + (realEmb τ (t * y) : ℂ))) =
      ((Algebra.norm ℚ t : ℝ) ^ 2) * ∏ τ : InfinitePlace F, Complex.normSq ((realEmb τ x : ℂ) * (z τ : ℂ) + (realEmb τ y : ℂ)) := by
    have hterm (τ : InfinitePlace F) :
        Complex.normSq ((realEmb τ (t * x) : ℂ) * (z τ : ℂ) + (realEmb τ (t * y) : ℂ)) =
          (realEmb τ t) ^ 2 * Complex.normSq ((realEmb τ x : ℂ) * (z τ : ℂ) + (realEmb τ y : ℂ)) := by
      have hfac : (realEmb τ (t * x) : ℂ) * (z τ : ℂ) + (realEmb τ (t * y) : ℂ) =
          (realEmb τ t : ℂ) * ((realEmb τ x : ℂ) * (z τ : ℂ) + (realEmb τ y : ℂ)) := by
        simp only [map_mul, Complex.ofReal_mul]; ring
      rw [hfac, Complex.normSq_mul, Complex.normSq_ofReal, sq]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow, prod_realEmb_eq_norm']
  have htN : (Algebra.norm ℚ t : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (Algebra.norm_ne_zero_iff.mpr ht))
  rw [siegelHeightAt, siegelHeightAt, hnorm, hden, ← mul_assoc, mul_comm (prodIm z) _, mul_assoc, mul_div_mul_left _ _ htN]

theorem siegelHeightCusp_mk (P : PolarizationData F) (c : NarrowClassGroup F)
    (z : HilbertHalfSpace F) (v : {v : F × F // v.1 ≠ 0 ∨ v.2 ≠ 0}) :
    siegelHeightCusp P c z (Quotient.mk (p1CuspSetoid F) v) = siegelHeightAt P c z v.1.1 v.1.2 := by
  let u := (Quotient.mk (p1CuspSetoid F) v).out
  have hrel : u.1.1 * v.1.2 = v.1.1 * u.1.2 := Quotient.exact (Quotient.out_eq (Quotient.mk (p1CuspSetoid F) v))
  have ht : ∃ t : F, t ≠ 0 ∧ u.1.1 = t * v.1.1 ∧ u.1.2 = t * v.1.2 := by
    rcases v.2 with hv | hv
    · refine ⟨u.1.1 / v.1.1, fun h0 ↦ ?_, (div_mul_cancel₀ _ hv).symm, by field_simp [hv]; linear_combination -hrel⟩
      have hu1 : u.1.1 = 0 := by simpa [hv] using h0
      exact u.2.elim (· hu1) (· ((mul_eq_zero.mp (by simpa [hu1] using hrel.symm)).resolve_left hv))
    · refine ⟨u.1.2 / v.1.2, fun h0 ↦ ?_, by field_simp [hv]; linear_combination hrel, (div_mul_cancel₀ _ hv).symm⟩
      have hu2 : u.1.2 = 0 := by simpa [hv] using h0
      exact u.2.elim (· ((mul_eq_zero.mp (by simpa [hu2] using hrel)).resolve_right hv)) (· hu2)
  obtain ⟨t, ht0, hx, hy⟩ := ht
  change siegelHeightAt P c z u.1.1 u.1.2 = siegelHeightAt P c z v.1.1 v.1.2
  rw [hx, hy, siegelHeightAt_scale P c z ht0]

theorem siegelHeightCusp_smul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) {δ : GL (Fin 2) F} (hδ : δ ∈ Gamma P 𝔫 c)
    (z : HilbertHalfSpace F) (κ : P1Cusp F) :
    siegelHeightCusp P c (δ • z) (δ • κ) = siegelHeightCusp P c z κ := by
  induction κ using Quotient.inductionOn' with
  | h v =>
    change siegelHeightCusp P c (δ • z) (Quotient.mk (p1CuspSetoid F) (cuspRowAct δ v)) =
      siegelHeightCusp P c z (Quotient.mk (p1CuspSetoid F) v)
    rw [siegelHeightCusp_mk, siegelHeightCusp_mk, siegelHeightAt_smul_gamma P 𝔫 c hδ]
    have hinv : δ⁻¹.1 * δ.1 = 1 := by rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel]; rfl
    have h00 : δ⁻¹.1 0 0 * δ.1 0 0 + δ⁻¹.1 0 1 * δ.1 1 0 = 1 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hinv 0) 0
    have h01 : δ⁻¹.1 0 0 * δ.1 0 1 + δ⁻¹.1 0 1 * δ.1 1 1 = 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hinv 0) 1
    have h10 : δ⁻¹.1 1 0 * δ.1 0 0 + δ⁻¹.1 1 1 * δ.1 1 0 = 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hinv 1) 0
    have h11 : δ⁻¹.1 1 0 * δ.1 0 1 + δ⁻¹.1 1 1 * δ.1 1 1 = 1 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hinv 1) 1
    rw [show (cuspRowAct δ v).1.1 * δ.1 0 0 + (cuspRowAct δ v).1.2 * δ.1 1 0 = v.1.1 by dsimp [cuspRowAct]; linear_combination v.1.1 * h00 + v.1.2 * h10,
      show (cuspRowAct δ v).1.1 * δ.1 0 1 + (cuspRowAct δ v).1.2 * δ.1 1 1 = v.1.2 by dsimp [cuspRowAct]; linear_combination v.1.1 * h01 + v.1.2 * h11]

theorem cuspOfBottomRow_fixed_iff (σ γ : GL (Fin 2) F) :
    γ • cuspOfBottomRow σ = cuspOfBottomRow σ ↔ (σ * γ * σ⁻¹).1 1 0 = 0 := by
  let _ := ‹NumberField.IsTotallyReal F›
  rw [eq_comm, ← inv_smul_eq_iff]
  have hrel : γ⁻¹ • cuspOfBottomRow σ = cuspOfBottomRow σ ↔
      (σ.1 1 0 * γ.1 0 0 + σ.1 1 1 * γ.1 1 0) * σ.1 1 1 = σ.1 1 0 * (σ.1 1 0 * γ.1 0 1 + σ.1 1 1 * γ.1 1 1) := by
    change Quotient.mk (p1CuspSetoid F) (cuspRowAct γ⁻¹ _) = Quotient.mk (p1CuspSetoid F) _ ↔ _
    rw [Quotient.eq]; simp only [cuspRowAct, inv_inv]; rfl
  have hσinv : σ⁻¹.1 = (σ.det : F)⁻¹ • σ.1.adjugate := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, ← Matrix.GeneralLinearGroup.val_det_apply, Ring.inverse_eq_inv]
  have h00 : σ⁻¹.1 0 0 = (σ.det : F)⁻¹ * σ.1 1 1 := by simp [hσinv, Matrix.adjugate_fin_two]
  have h10 : σ⁻¹.1 1 0 = (σ.det : F)⁻¹ * (-σ.1 1 0) := by simp [hσinv, Matrix.adjugate_fin_two]
  have hentry : (σ * γ * σ⁻¹).1 1 0 = (σ.det : F)⁻¹ *
      ((σ.1 1 0 * γ.1 0 0 + σ.1 1 1 * γ.1 1 0) * σ.1 1 1 - σ.1 1 0 * (σ.1 1 0 * γ.1 0 1 + σ.1 1 1 * γ.1 1 1)) := by
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h00, h10]; ring
  rw [hrel, hentry, mul_eq_zero, or_iff_right (inv_ne_zero σ.det.ne_zero), sub_eq_zero]

/-- Product of cusp heights at any two distinct cusps is `≤ N(periodIdeal P c)²`. -/
theorem siegelHeightCusp_mul_le (P : PolarizationData F) (c : NarrowClassGroup F)
    (z : HilbertHalfSpace F) {κ₁ κ₂ : P1Cusp F} (hne : κ₁ ≠ κ₂) :
    siegelHeightCusp P c z κ₁ * siegelHeightCusp P c z κ₂ ≤
      ((FractionalIdeal.absNorm (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ 2) := by
  let v₁ := κ₁.out; let v₂ := κ₂.out
  set x₁ := v₁.1.1; set y₁ := v₁.1.2; set x₂ := v₂.1.1; set y₂ := v₂.1.2
  set Δ : F := x₁ * y₂ - x₂ * y₁
  have hΔ : Δ ≠ 0 := fun h0 ↦ hne <| by
    rw [← Quotient.out_eq κ₁, ← Quotient.out_eq κ₂]; exact Quotient.sound (sub_eq_zero.mp h0)
  set I : FractionalIdeal (𝓞 F)⁰ F := (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)
  have hI_ne : I ≠ 0 := (periodIdeal P c).ne_zero
  set R₁ := rowIdeal P c x₁ y₁; set R₂ := rowIdeal P c x₂ y₂
  have hmem_div (x y : F) : x ∈ (rowIdeal P c x y * I⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
    have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ x ≤ rowIdeal P c x y * I⁻¹ := by
      calc FractionalIdeal.spanSingleton (𝓞 F)⁰ x = FractionalIdeal.spanSingleton (𝓞 F)⁰ x * I * I⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hI_ne, mul_one]
        _ ≤ rowIdeal P c x y * I⁻¹ := by gcongr; exact le_sup_left
    exact hle (FractionalIdeal.mem_spanSingleton_self _ _)
  have hmem_y (x y : F) : y ∈ rowIdeal P c x y :=
    (le_sup_right : FractionalIdeal.spanSingleton (𝓞 F)⁰ y ≤ rowIdeal P c x y)
      (FractionalIdeal.mem_spanSingleton_self _ _)
  have hΔ_mem : Δ ∈ (R₁ * R₂ * I⁻¹ : FractionalIdeal (𝓞 F)⁰ F) :=
    ((R₁ * R₂ * I⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem
      (by rw [mul_right_comm]; exact FractionalIdeal.mul_mem_mul (hmem_div x₁ y₁) (hmem_y x₂ y₂))
      (by rw [mul_assoc, mul_comm x₂ y₁]; exact FractionalIdeal.mul_mem_mul (hmem_y x₁ y₁) (hmem_div x₂ y₂))
  have hnorm_ideal : (FractionalIdeal.absNorm R₁ : ℝ) ^ 2 * (FractionalIdeal.absNorm R₂ : ℝ) ^ 2 ≤
      (Algebra.norm ℚ Δ : ℝ) ^ 2 * (FractionalIdeal.absNorm I : ℝ) ^ 2 := by
    have hq := absNorm_anti_le (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hΔ) (FractionalIdeal.spanSingleton_le_iff_mem.mpr hΔ_mem)
    rw [FractionalIdeal.absNorm_span_singleton, map_mul, map_mul] at hq
    have hI_pos : (0 : ℝ) < FractionalIdeal.absNorm I := by
      exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm (by rwa [ne_eq, FractionalIdeal.absNorm_eq_zero_iff]))
    have hinv_I : (FractionalIdeal.absNorm I⁻¹ : ℝ) = (FractionalIdeal.absNorm I : ℝ)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by exact_mod_cast (show FractionalIdeal.absNorm I * FractionalIdeal.absNorm I⁻¹ = 1 by
        rw [← map_mul, mul_inv_cancel₀ hI_ne, map_one]))
    have hr : (FractionalIdeal.absNorm R₁ : ℝ) * (FractionalIdeal.absNorm R₂ : ℝ) ≤ |(Algebra.norm ℚ Δ : ℝ)| * (FractionalIdeal.absNorm I : ℝ) :=
      (div_le_iff₀ hI_pos).mp (by rw [div_eq_mul_inv, ← hinv_I]; exact_mod_cast hq)
    simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (mul_nonneg (by exact_mod_cast FractionalIdeal.absNorm_nonneg _)
      (by exact_mod_cast FractionalIdeal.absNorm_nonneg _)) hr 2
  have hden_le : (prodIm z) ^ 2 * (Algebra.norm ℚ Δ : ℝ) ^ 2 ≤
      (∏ τ : InfinitePlace F, Complex.normSq ((realEmb τ x₁ : ℂ) * (z τ : ℂ) + (realEmb τ y₁ : ℂ))) *
      (∏ τ : InfinitePlace F, Complex.normSq ((realEmb τ x₂ : ℂ) * (z τ : ℂ) + (realEmb τ y₂ : ℂ))) := by
    rw [← prod_realEmb_eq_norm', prodIm, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun τ _ ↦ ?_
    set w₁ : ℂ := (realEmb τ x₁ : ℂ) * (z τ : ℂ) + (realEmb τ y₁ : ℂ)
    set w₂ : ℂ := (realEmb τ x₂ : ℂ) * (z τ : ℂ) + (realEmb τ y₂ : ℂ)
    have him : (w₁ * conj w₂).im = (z τ).im * realEmb τ Δ := by
      simp only [w₁, w₂, Δ, map_sub, map_mul, Complex.mul_im, Complex.conj_im, Complex.conj_re,
        Complex.add_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]; ring
    calc (z τ).im ^ 2 * realEmb τ Δ ^ 2 = ((w₁ * conj w₂).im) ^ 2 := by rw [him, mul_pow]
      _ ≤ Complex.normSq (w₁ * conj w₂) := by rw [Complex.normSq_apply]; linarith [sq_nonneg (w₁ * conj w₂).re]
      _ = Complex.normSq w₁ * Complex.normSq w₂ := by rw [Complex.normSq_mul, Complex.normSq_conj]
  have hprod_pos : 0 < prodIm z := by unfold prodIm; exact Finset.prod_pos fun τ _ ↦ (z τ).im_pos
  have hC_pos : 0 < (prodIm z) ^ 2 * (Algebra.norm ℚ Δ : ℝ) ^ 2 :=
    mul_pos (sq_pos_of_pos hprod_pos) (sq_pos_of_ne_zero (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hΔ))
  change siegelHeightAt P c z x₁ y₁ * siegelHeightAt P c z x₂ y₂ ≤ (FractionalIdeal.absNorm I : ℝ) ^ 2
  simp only [siegelHeightAt, div_mul_div_comm]; rw [div_le_iff₀ (lt_of_lt_of_le hC_pos hden_le)]
  calc prodIm z * (FractionalIdeal.absNorm R₁ : ℝ) ^ 2 * (prodIm z * (FractionalIdeal.absNorm R₂ : ℝ) ^ 2)
      = (prodIm z) ^ 2 * ((FractionalIdeal.absNorm R₁ : ℝ) ^ 2 * (FractionalIdeal.absNorm R₂ : ℝ) ^ 2) := by ring
    _ ≤ (prodIm z) ^ 2 * ((Algebra.norm ℚ Δ : ℝ) ^ 2 * (FractionalIdeal.absNorm I : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hnorm_ideal (sq_nonneg _)
    _ = (FractionalIdeal.absNorm I : ℝ) ^ 2 * ((prodIm z) ^ 2 * (Algebra.norm ℚ Δ : ℝ) ^ 2) := by ring
    _ ≤ (FractionalIdeal.absNorm I : ℝ) ^ 2 * _ := mul_le_mul_of_nonneg_left hden_le (sq_nonneg _)

private lemma siegelHeightAt_bottomRow (P : PolarizationData F) (c : NarrowClassGroup F)
    {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F) (z : HilbertHalfSpace F) :
    siegelHeightAt P c z (g.1 1 0) (g.1 1 1) * (Algebra.norm ℚ (g.det : F) : ℝ) =
      ((FractionalIdeal.absNorm (rowIdeal P c (g.1 1 0) (g.1 1 1)) : ℝ) ^ 2) * prodIm (g • z) := by
  have hdet_pos (τ : InfinitePlace F) : 0 < realEmb τ (g.det : F) :=
    NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hg) τ (IsTotallyReal.isReal τ)
  have hterm (τ : InfinitePlace F) : ((g • z) τ).im = realEmb τ (g.det : F) * (z τ).im /
      Complex.normSq ((realEmb τ (g.1 1 0) : ℂ) * (z τ : ℂ) + (realEmb τ (g.1 1 1) : ℂ)) := by
    have hdet_eq : ((toGLReal τ g).det : ℝ) = realEmb τ (g.det : F) := by simp [toGLReal, RingHom.map_det]
    rw [HilbertModularForms.smul_apply, UpperHalfPlane.im_smul_eq_div_normSq, hdet_eq, abs_of_pos (hdet_pos τ)]
    rfl
  have hprodIm : prodIm (g • z) = (Algebra.norm ℚ (g.det : F) : ℝ) * prodIm z /
      ∏ τ : InfinitePlace F, Complex.normSq ((realEmb τ (g.1 1 0) : ℂ) * (z τ : ℂ) + (realEmb τ (g.1 1 1) : ℂ)) := by
    simp only [prodIm, hterm, Finset.prod_div_distrib, Finset.prod_mul_distrib, prod_realEmb_eq_norm']
  rw [siegelHeightAt, hprodIm]; ring

/-- `P¹(F)` has only finitely many `projGamma P 𝔫 c`-orbits. -/
theorem finite_cuspOrbits (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) :
    Finite (MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (P1Cusp F)) := by
  obtain ⟨y₀, R, S, hy₀, _, hS_plus, hcover⟩ := exists_siegel_fund_cover P 𝔫 c
  obtain ⟨_, σ₀, hσ₀, _⟩ := hcover (fun _ ↦ UpperHalfPlane.I)
  have hS_ne : S.Nonempty := ⟨σ₀, hσ₀⟩
  let n : ℕ := Fintype.card (InfinitePlace F)
  let bdy (σ : GL (Fin 2) F) : ℝ :=
    ((FractionalIdeal.absNorm (rowIdeal P c (σ.1 1 0) (σ.1 1 1)) : ℝ) ^ 2) * y₀ ^ n / (Algebra.norm ℚ (σ.det : F) : ℝ)
  have hNdet_pos : ∀ σ ∈ S, (0 : ℝ) < Algebra.norm ℚ (σ.det : F) := fun σ hσ ↦ by
    rw [← prod_realEmb_eq_norm']; exact Finset.prod_pos fun τ _ ↦
      NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp (hS_plus σ hσ)) τ (IsTotallyReal.isReal τ)
  have hbdy_pos : ∀ σ ∈ S, 0 < bdy σ := fun σ hσ ↦ by
    have hrow0 : rowIdeal P c (σ.1 1 0) (σ.1 1 1) ≠ 0 := rowIdeal_ne_zero P c (by_contra fun h0 ↦ by
      push Not at h0; exact σ.det.ne_zero (by simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h0.1, h0.2]))
    have hNrow_pos : (0 : ℝ) < FractionalIdeal.absNorm (rowIdeal P c (σ.1 1 0) (σ.1 1 1)) := by
      exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
        (Ne.symm (by simpa [FractionalIdeal.absNorm_eq_zero_iff] using hrow0))
    have := hNdet_pos σ hσ; positivity
  let c₀ : ℝ := S.inf' hS_ne bdy
  have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff hS_ne).mpr hbdy_pos
  have hsurj : ∀ κ : P1Cusp F, ∃ q : projGamma P 𝔫 c, ∃ σ ∈ S, q • κ = cuspOfBottomRow σ := by
    intro κ; let v := κ.out; set x := v.1.1; set y := v.1.2
    have hτ : ∃ τ_κ : GL (Fin 2) F, τ_κ.det = 1 ∧ τ_κ.1 1 0 = x ∧ τ_κ.1 1 1 = y := by
      rcases v.2 with hx | hy
      · have hx' : x ≠ 0 := hx
        exact ⟨Matrix.GeneralLinearGroup.mk'' !![0, -x⁻¹; x, y] (by simp [Matrix.det_fin_two, hx']),
          Units.ext (by simp [Matrix.det_fin_two, hx']), by simp, by simp⟩
      · have hy' : y ≠ 0 := hy
        exact ⟨Matrix.GeneralLinearGroup.mk'' !![y⁻¹, 0; x, y] (by simp [Matrix.det_fin_two, hy']),
          Units.ext (by simp [Matrix.det_fin_two, hy']), by simp, by simp⟩
    obtain ⟨τ_κ, hτdet, hτ10, hτ11⟩ := hτ
    have hτ_plus : τ_κ ∈ GL2Plus F := by rw [mem_GL2Plus_iff, hτdet, Units.val_one]; exact NumberField.isTotallyPositive_one
    have hA_pos : 0 < (FractionalIdeal.absNorm (rowIdeal P c x y) : ℝ) ^ 2 := sq_pos_of_pos <| by
      exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
        (Ne.symm (by simpa [FractionalIdeal.absNorm_eq_zero_iff] using rowIdeal_ne_zero P c v.2))
    set B : ℝ := (FractionalIdeal.absNorm (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ 2
    set M : ℝ := max 1 (B / (c₀ * (FractionalIdeal.absNorm (rowIdeal P c x y) : ℝ) ^ 2) + 1)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let z₀ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I * M, by simp [hM_pos]⟩
    let z_M : HilbertHalfSpace F := τ_κ⁻¹ • z₀
    obtain ⟨q, σ, hσ, hσ_im, _⟩ := hcover z_M
    refine ⟨q, σ, hσ, by_contra fun hne ↦ ?_⟩
    have h1 : ((FractionalIdeal.absNorm (rowIdeal P c x y) : ℝ) ^ 2) * M ^ n = siegelHeightCusp P c (q • z_M) (q • κ) := by
      obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective q
      change _ = siegelHeightCusp P c (δ.1 • z_M) (δ.1 • κ); rw [siegelHeightCusp_smul P 𝔫 c δ.2]
      have hbot := siegelHeightAt_bottomRow P c hτ_plus z_M
      rw [hτ10, hτ11, hτdet, Units.val_one, map_one, Rat.cast_one, mul_one,
        show τ_κ • z_M = z₀ by rw [← mul_smul, mul_inv_cancel, one_smul],
        show prodIm z₀ = M ^ n by simp [prodIm, z₀, n, Finset.prod_const, Finset.card_univ]] at hbot
      rw [← Quotient.out_eq κ, siegelHeightCusp_mk]; exact hbot.symm
    have h2 : c₀ ≤ siegelHeightCusp P c (q • z_M) (cuspOfBottomRow σ) := by
      have hbot := siegelHeightAt_bottomRow P c (hS_plus σ hσ) (q • z_M)
      have him_prod : y₀ ^ n ≤ prodIm (σ • (q • z_M)) := by
        have h := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (InfinitePlace F)))
          (fun _ _ ↦ hy₀.le) (fun τ _ ↦ hσ_im τ)
        simp only [Finset.prod_const, Finset.card_univ] at h; exact h
      have hle : bdy σ ≤ siegelHeightAt P c (q • z_M) (σ.1 1 0) (σ.1 1 1) := by
        dsimp only [bdy]; rw [div_le_iff₀ (hNdet_pos σ hσ), hbot]; exact mul_le_mul_of_nonneg_left him_prod (sq_nonneg _)
      exact (Finset.inf'_le bdy hσ).trans (by simpa [cuspOfBottomRow, cuspOfRow, siegelHeightCusp_mk] using hle)
    have hMn : M ≤ M ^ n := le_self_pow₀ (le_max_left _ _) (Nat.ne_of_gt Fintype.card_pos)
    have hM_gt : B < ((FractionalIdeal.absNorm (rowIdeal P c x y) : ℝ) ^ 2) * M ^ n * c₀ := by
      have hlt : B < M * (c₀ * (FractionalIdeal.absNorm (rowIdeal P c x y) : ℝ) ^ 2) :=
        (div_lt_iff₀ (mul_pos hc₀_pos hA_pos)).mp (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
      calc B < (FractionalIdeal.absNorm (rowIdeal P c x y) : ℝ) ^ 2 * M * c₀ := by linarith
        _ ≤ (FractionalIdeal.absNorm (rowIdeal P c x y) : ℝ) ^ 2 * M ^ n * c₀ := by gcongr
    have hle' : ((FractionalIdeal.absNorm (rowIdeal P c x y) : ℝ) ^ 2) * M ^ n * c₀ ≤ B := by
      calc ((FractionalIdeal.absNorm (rowIdeal P c x y) : ℝ) ^ 2) * M ^ n * c₀
          ≤ siegelHeightCusp P c (q • z_M) (q • κ) * siegelHeightCusp P c (q • z_M) (cuspOfBottomRow σ) := by
            rw [← h1]; exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg _) (pow_nonneg hM_pos.le _))
        _ ≤ B := siegelHeightCusp_mul_le P c (q • z_M) hne
    linarith
  refine Finite.of_surjective (fun σ : S ↦ Quotient.mk'' (cuspOfBottomRow σ.1)) fun y ↦ ?_
  obtain ⟨κ, rfl⟩ := Quotient.exists_rep y
  obtain ⟨q, σ, hσ, hq⟩ := hsurj κ
  exact ⟨⟨σ, hσ⟩, Quotient.sound ⟨q, hq⟩⟩

end Lib.HilbertGalois
