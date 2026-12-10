module

public import Lib.HilbertModularForms.Geometry.Igusa.OrdinaryCMTorusBase
public import Mathlib.Algebra.AffineMonoid.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Hermitian Action and Full-Rank Period Lattice for Ordinary CM Tori

Constructs the standard integral period lattice `stdIntegralLattice P hv = Φ_ord(𝓞_K) ⊆ CMVec F`,
proves it is a full-rank `ℤ`-lattice with explicit `ℝ`-basis `stdIntegralBasis P hv`, computes
the Riemann form of `cmHermitianForm P hv α` as `-Tr_{K/ℚ}(ξ · star x · y)`, and establishes
`New.ThetaTori.IsHermitianAction`.
-/

@[expose] public section

noncomputable section

open NumberField Complex NNReal Ideal Submodule
open scoped NumberField nonZeroDivisors

namespace Lib.HilbertModularForms.Geometry.Igusa

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
variable {p r m n a : ℕ} {u : (𝓞 F ⧸ pPowIdeal F p n)ˣ}

/-- The standard integral period lattice `Φ_ord(𝓞 K) ⊆ CMVec F`. -/
def stdIntegralLattice (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) : Submodule ℤ (CMVec F) :=
  periodLattice P hv (Submodule.span ℤ (Set.range (NumberField.integralBasis P.CMField)))

lemma mem_stdIntegralLattice (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) (x : CMVec F) :
    x ∈ stdIntegralLattice P hv ↔ ∃ y : 𝓞 P.CMField, cmEmbed P hv (y : P.CMField) = x := by
  change (∃ y ∈ Submodule.span ℤ (Set.range (NumberField.integralBasis P.CMField)),
    (cmEmbed P hv).toIntLinearMap y = x) ↔ _
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [NumberField.mem_span_integralBasis] at hw
    obtain ⟨y, rfl⟩ := hw
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(y : P.CMField), (NumberField.mem_span_integralBasis P.CMField).mpr ⟨y, rfl⟩, rfl⟩

lemma linearIndependent_stdIntegralBasis (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) :
    LinearIndependent ℝ (fun i ↦ cmEmbed P hv (NumberField.integralBasis P.CMField i)) := by
  let vK := NumberField.integralBasis P.CMField
  let bK := fun i ↦ cmEmbed P hv (vK i)
  exact Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
    have h0 : ∑ w : InfinitePlace F,
        2 * (ordinaryCMType P hv w (vK.traceDual j) *
          ∑ i, (c i : ℂ) * ordinaryCMType P hv w (vK i)).re = 0 := by
      have hc' (w : InfinitePlace F) : ∑ i, (c i : ℂ) * ordinaryCMType P hv w (vK i) = 0 := by
        simpa only [vK, bK, cmEmbed, RingHom.pi_apply, Finset.sum_apply, Pi.smul_apply,
          Complex.real_smul, Pi.zero_apply] using congrFun hc w
      simp [hc']
    have h1 : ∑ i, c i * ∑ w : InfinitePlace F,
        2 * (ordinaryCMType P hv w (vK.traceDual j * vK i)).re = 0 := by
      calc ∑ i, c i * ∑ w : InfinitePlace F, 2 * (ordinaryCMType P hv w (vK.traceDual j * vK i)).re
        _ = ∑ i, ∑ w : InfinitePlace F,
            2 * (ordinaryCMType P hv w (vK.traceDual j) * ((c i : ℂ) * ordinaryCMType P hv w (vK i))).re := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [map_mul, mul_left_comm (c i) 2, ← Complex.re_ofReal_mul (c i), mul_left_comm]
        _ = ∑ w : InfinitePlace F, 2 * (ordinaryCMType P hv w (vK.traceDual j) *
            ∑ i, (c i : ℂ) * ordinaryCMType P hv w (vK i)).re := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
        _ = 0 := h0
    simp_rw [← trace_cmField_eq_sum P hv, Module.Basis.trace_traceDual_mul] at h1
    simpa only [apply_ite (Rat.cast (K := ℝ)), Rat.cast_one, Rat.cast_zero, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h1

lemma card_stdIntegralBasis (P : OrdinaryCMParams F p r m n a u) :
    Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 P.CMField)) = Module.finrank ℝ (CMVec F) := by
  let vK := NumberField.integralBasis P.CMField
  have hcardF : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
    rw [NumberField.IsTotallyReal.finrank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
  have hdeg : Module.finrank F P.CMField = 2 := by
    rw [(AdjoinRoot.powerBasis P.irreducible_weilPoly.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      OrdinaryCMParams.weilPoly]
    compute_degree!
  rw [← Module.finrank_eq_card_basis vK, ← Module.finrank_mul_finrank ℚ F P.CMField, hdeg,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Complex.finrank_real_complex, hcardF]

/-- Explicit `ℝ`-basis of `CMVec F` given by `Φ_ord` of the integral basis of `𝓞 K`. -/
def stdIntegralBasis (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) :
    Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 P.CMField)) ℝ (CMVec F) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_stdIntegralBasis P hv)
    (card_stdIntegralBasis P)

lemma stdIntegralLattice_eq_span (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) :
    stdIntegralLattice P hv = Submodule.span ℤ (Set.range (stdIntegralBasis P hv)) := by
  change periodLattice P hv (Submodule.span ℤ (Set.range (NumberField.integralBasis P.CMField))) = _
  rw [periodLattice, Submodule.map_span, ← Set.range_comp, stdIntegralBasis,
    coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

lemma fullRank_stdIntegralLattice (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) :
    New.IsFullRankLattice (stdIntegralLattice P hv) := by
  rw [stdIntegralLattice_eq_span P hv]
  have : DiscreteTopology (Submodule.span ℤ (Set.range (stdIntegralBasis P hv))) := inferInstance
  have : IsZLattice ℝ (Submodule.span ℤ (Set.range (stdIntegralBasis P hv))) :=
    ⟨ZSpan.span_top (stdIntegralBasis P hv)⟩
  exact inferInstance

lemma cmHermitianForm_conj_symm (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) (α : F) (x y : CMVec F) :
    cmHermitianForm P hv α x y = star (cmHermitianForm P hv α y x) := by
  simp only [cmHermitianForm, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [starRingEnd_self_apply]; ring

lemma cmHermitianForm_riemannForm (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) (α : F) (x y : P.CMField) :
    (cmHermitianForm P hv α).riemannForm (cmEmbed P hv x) (cmEmbed P hv y) =
      Algebra.trace ℚ P.CMField
        (-(AdjoinRoot.of P.weilPoly α * (P.frobRoot - star P.frobRoot)) * star x * y) := by
  let B := cmHermitianForm P hv α
  let ξ : P.CMField := AdjoinRoot.of P.weilPoly α * (P.frobRoot - star P.frobRoot)
  have hξ_star : star ξ = -ξ := by
    have hα_star : star (AdjoinRoot.of P.weilPoly α) = AdjoinRoot.of P.weilPoly α :=
      P.conjHom.commutes α
    simp [ξ, star_mul', hα_star, star_sub]; ring
  rw [New.riemannForm_def, cmHermitianForm_conj_symm P hv α (cmEmbed P hv y) (cmEmbed P hv x),
    Complex.star_def]
  have him2 : (B (cmEmbed P hv x) (cmEmbed P hv y) -
      starRingEnd ℂ (B (cmEmbed P hv x) (cmEmbed P hv y))).im =
      2 * (B (cmEmbed P hv x) (cmEmbed P hv y)).im := by
    simp [Complex.sub_im, Complex.conj_im]; ring
  rw [him2]
  have hB_im : (B (cmEmbed P hv x) (cmEmbed P hv y)).im = ∑ w : InfinitePlace F,
      2 * Real.pi * (ordinaryCMType P hv w ξ).im *
        (star (ordinaryCMType P hv w x) * ordinaryCMType P hv w y).im := by
    simp only [B, cmHermitianForm, cmEmbed, RingHom.pi_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Complex.im_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [mul_assoc, Complex.im_ofReal_mul]
  rw [hB_im, Finset.mul_sum, Finset.sum_div, trace_cmField_eq_sum P hv]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hre_ξ : (ordinaryCMType P hv w ξ).re = 0 := by
    have h := congrArg Complex.re (ordinaryCMType_star P hv w ξ)
    rw [hξ_star, map_neg, Complex.neg_re, Complex.star_def, Complex.conj_re] at h
    linarith
  have hτ_re : (ordinaryCMType P hv w (-ξ * star x * y)).re =
      (ordinaryCMType P hv w ξ).im *
        (star (ordinaryCMType P hv w x) * ordinaryCMType P hv w y).im := by
    rw [map_mul, map_mul, map_neg, ordinaryCMType_star, mul_assoc, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, hre_ξ]
    ring
  rw [hτ_re]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

lemma isHermitianAction_stdIntegralLattice (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) {α : F} {β : 𝓞 P.CMField}
    (hα_pos : ∀ w : InfinitePlace F,
      0 < (w.embedding α).re * (ordinaryCMType P hv w (P.frobRoot - star P.frobRoot)).im)
    (hα_int : ∀ d ∈ differentIdeal ℤ (𝓞 F), ∃ x : 𝓞 F, (x : F) = α * d)
    (hβ : star β = 1 - β) :
    New.ThetaTori.IsHermitianAction (stdIntegralLattice P hv) (cmHermitianForm P hv α)
      (cmAction P hv) β := by
  let L := stdIntegralLattice P hv
  let B := cmHermitianForm P hv α
  have hcoeff_pos (w : InfinitePlace F) :
      0 < 2 * Real.pi * (ordinaryCMType P hv w
        (AdjoinRoot.of P.weilPoly α * (P.frobRoot - star P.frobRoot))).im := by
    have him : (ordinaryCMType P hv w
        (AdjoinRoot.of P.weilPoly α * (P.frobRoot - star P.frobRoot))).im =
        (w.embedding α).re * (ordinaryCMType P hv w (P.frobRoot - star P.frobRoot)).im := by
      rw [map_mul, ordinaryCMType_comp_of, Complex.mul_im, embedding_im_eq_zero w α, zero_mul,
        add_zero]
    rw [him]
    exact mul_pos (mul_pos two_pos Real.pi_pos) (hα_pos w)
  have hpos : ∀ x ≠ (0 : CMVec F), 0 < (B x x).re := fun x hx ↦ by
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, x w₀ ≠ 0 := by
      by_contra! h; exact hx (funext h)
    have hre : (B x x).re = ∑ w : InfinitePlace F,
        2 * Real.pi * (ordinaryCMType P hv w
          (AdjoinRoot.of P.weilPoly α * (P.frobRoot - star P.frobRoot))).im *
          Complex.normSq (x w) := by
      simp only [B, cmHermitianForm, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, Complex.re_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [mul_assoc, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hre]
    exact Finset.sum_pos' (fun w _ ↦ mul_nonneg (hcoeff_pos w).le (Complex.normSq_nonneg _))
      ⟨w₀, Finset.mem_univ w₀, mul_pos (hcoeff_pos w₀) (Complex.normSq_pos.mpr hw₀)⟩
  have hadj (a : 𝓞 P.CMField) (x y : CMVec F) :
      B (cmAction P hv a x) y = B x (cmAction P hv (star a) y) := by
    simp only [B, cmHermitianForm, cmAction, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      NumberField.RingOfIntegers.coe_eq_algebraMap]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hstar : star (algebraMap (𝓞 P.CMField) P.CMField a) =
        algebraMap (𝓞 P.CMField) P.CMField (star a) := rfl
    rw [star_mul', ← hstar, ← ordinaryCMType_star P hv w]
    ring
  have hα_dual : ∀ r : 𝓞 F, ∃ k : ℤ, Algebra.trace ℚ F (α * r) = k := fun r ↦ by
    have hmem : α ∈ (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
      rw [FractionalIdeal.mem_inv_iff (by simpa using differentIdeal_ne_bot)]
      intro y hy
      obtain ⟨d, hd, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
      obtain ⟨x, hx⟩ := hα_int d hd
      exact (FractionalIdeal.mem_one_iff _).mpr ⟨x, hx⟩
    rw [coeIdeal_differentIdeal ℤ ℚ F, inv_inv] at hmem
    have hr_mem : α * (r : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [mul_comm, ← Algebra.smul_def]
      exact Submodule.smul_mem _ r hmem
    obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (by simp : (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0)).mp
      hr_mem 1 (FractionalIdeal.one_mem_one _)
    rw [Algebra.traceForm_apply, mul_one] at hk
    exact ⟨k, by simpa using hk.symm⟩
  have hriem_int : ∀ l₁ ∈ L, ∀ l₂ ∈ L, ∃ k : ℤ, B.riemannForm l₁ l₂ = k := by
    intro l₁ hl₁ l₂ hl₂
    obtain ⟨x, rfl⟩ := (mem_stdIntegralLattice P hv l₁).mp hl₁
    obtain ⟨y, rfl⟩ := (mem_stdIntegralLattice P hv l₂).mp hl₂
    rw [cmHermitianForm_riemannForm]
    let u₀ : 𝓞 P.CMField := -(P.frobRootInt - star P.frobRootInt) * star x * y
    let t : F := Algebra.trace F P.CMField (u₀ : P.CMField)
    have ht_int : IsIntegral (𝓞 F) t :=
      Algebra.isIntegral_trace (IsIntegral.tower_top (R := ℤ) (A := 𝓞 F) u₀.2)
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht_int
    have htr : Algebra.trace ℚ P.CMField
        (-(AdjoinRoot.of P.weilPoly α * (P.frobRoot - star P.frobRoot)) *
          star (x : P.CMField) * (y : P.CMField)) = Algebra.trace ℚ F (α * r) := by
      have heq : -(AdjoinRoot.of P.weilPoly α * (P.frobRoot - star P.frobRoot)) *
          star (x : P.CMField) * (y : P.CMField) = algebraMap F P.CMField α * (u₀ : P.CMField) := by
        change -(AdjoinRoot.of P.weilPoly α * (P.frobRoot - P.conjHom P.frobRoot)) *
            star (x : P.CMField) * y =
          AdjoinRoot.of P.weilPoly α * (-(P.frobRoot - P.conjHom P.frobRoot) *
            star (x : P.CMField) * y)
        ring
      dsimp only [t] at hr
      rw [heq, ← Algebra.trace_trace (R := ℚ) (S := F) (T := P.CMField), ← Algebra.smul_def,
        (Algebra.trace F P.CMField).map_smul, smul_eq_mul, ← hr]
    obtain ⟨k, hk⟩ := hα_dual r
    exact ⟨k, by rw [htr, hk]; rfl⟩
  exact
    { map_mem := fun a _ hl ↦ by
        obtain ⟨y, rfl⟩ := (mem_stdIntegralLattice P hv _).mp hl
        refine (mem_stdIntegralLattice P hv _).mpr ⟨a * y, ?_⟩
        ext w; simp [cmAction, cmEmbed]
      conj_symm := cmHermitianForm_conj_symm P hv α
      pos := hpos
      adjoint := hadj
      riemannForm_integral := hriem_int
      star_eq_one_sub := hβ }

end Lib.HilbertModularForms.Geometry.Igusa
