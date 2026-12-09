module

public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitGroupInvariance
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioModFrac
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularity
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ComplexQExpRepAux
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Transcendental Half-Space Points and `γ`-Invariant Ratio Subfield (`TranscendentalPoint`)

1. `exists_transcendental_in_open`: every nonempty open subset of `halfSpaceSet F` contains a point
   `τ` whose `w₀`-coordinate is transcendental over `ℚ` (hence over `F`).
2. `not_isAlgebraic_smul`: `GL2Plus F` preserves transcendence of `τ w₀` over `ℚ`.
3. `eq_zero_of_quad_eq_zero_of_not_isAlgebraic`: a transcendental point cannot satisfy a nonzero
   quadratic relation with coefficients in `F`.
4. `invRatioSubfield`: subfield of `FractionRing (FormalQSeries F M ℂ)` of convergent holomorphic
   ratios invariant under `τ ↦ γ • τ`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric NumberField NumberField.InfinitePlace Topology
  TauCeti TauCeti.HilbertModular
  Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section Transcendental

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma countable_algebraic_complex : ({c : ℂ | IsAlgebraic ℚ c} : Set ℂ).Countable := by
  have hsub : ({c : ℂ | IsAlgebraic ℚ c} : Set ℂ) ⊆
      ⋃ P : {P : Polynomial ℚ // P ≠ 0},
        {c : ℂ | (P.1.map (algebraMap ℚ ℂ)).IsRoot c} := by
    rintro c ⟨P, hP0, hPc⟩
    refine Set.mem_iUnion.mpr ⟨⟨P, hP0⟩, ?_⟩
    change (P.map (algebraMap ℚ ℂ)).eval c = 0
    rwa [Polynomial.eval_map]
  refine (Set.countable_iUnion fun P ↦ ?_).mono hsub
  exact (Polynomial.finite_setOfPred_isRoot
    (Polynomial.map_ne_zero P.2)).countable

omit [NumberField.IsTotallyReal F] in
/-- Every nonempty open subset of `halfSpaceSet F` contains a point `τ` with `τ w₀` transcendental
over `ℚ`. -/
theorem exists_transcendental_in_open (w₀ : InfinitePlace F)
    {U : Set (InfinitePlace F → ℂ)} (hU_open : IsOpen U) (hU_sub : U ⊆ halfSpaceSet F)
    (hU_ne : U.Nonempty) :
    ∃ τ : HilbertHalfSpace F, (fun w ↦ (τ w : ℂ)) ∈ U ∧ ¬ IsAlgebraic ℚ (τ w₀ : ℂ) := by
  classical
  obtain ⟨z₀, hz₀⟩ := hU_ne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀
  let I : Set ℝ := Set.Ioo (-(ε / 2)) (ε / 2)
  have hI_unc : ¬ I.Countable := fun hc ↦ by
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    let f : ℝ → ℝ := fun x ↦ (ε / Real.pi) * Real.arctan x
    have hf_mem (x : ℝ) : f x ∈ I := by
      have h1 := Real.neg_pi_div_two_lt_arctan x
      have h2 := Real.arctan_lt_pi_div_two x
      have hpos : 0 < ε / Real.pi := div_pos hε hpi
      refine ⟨?_, ?_⟩
      · calc -(ε / 2) = (ε / Real.pi) * (-(Real.pi / 2)) := by field_simp
          _ < (ε / Real.pi) * Real.arctan x := mul_lt_mul_of_pos_left h1 hpos
      · calc (ε / Real.pi) * Real.arctan x < (ε / Real.pi) * (Real.pi / 2) :=
              mul_lt_mul_of_pos_left h2 hpos
          _ = ε / 2 := by field_simp
    have hf_inj : Function.Injective f := fun x y h ↦
      Real.arctan_injective (mul_left_cancel₀ (div_pos hε hpi).ne' h)
    have _ : Countable I := hc
    have hR : Countable ℝ :=
      Function.Injective.countable (f := fun x : ℝ ↦ (⟨f x, hf_mem x⟩ : I))
        (fun x y h ↦ hf_inj (congrArg Subtype.val h))
    exact not_countable hR
  have hex : ∃ t ∈ I, ¬ IsAlgebraic ℚ (z₀ w₀ + (t : ℂ)) := by
    by_contra! hall
    apply hI_unc
    have hinj : Function.Injective (fun t : ℝ ↦ z₀ w₀ + (t : ℂ)) := fun t₁ t₂ h ↦
      Complex.ofReal_injective (add_left_cancel h)
    have _ : Countable ({c : ℂ | IsAlgebraic ℚ c} : Set ℂ) := countable_algebraic_complex
    exact Function.Injective.countable
      (f := fun x : I ↦ (⟨z₀ w₀ + (x.1 : ℂ), hall x.1 x.2⟩ : {c : ℂ | IsAlgebraic ℚ c}))
      (fun x y h ↦ Subtype.ext (hinj (congrArg Subtype.val h)))
  obtain ⟨t, ht, htr⟩ := hex
  let z : InfinitePlace F → ℂ := Function.update z₀ w₀ (z₀ w₀ + (t : ℂ))
  have hz_ball : z ∈ Metric.ball z₀ ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro w
    by_cases hw : w = w₀
    · subst hw
      simp only [z, Function.update_self, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · simp only [z, Function.update_of_ne hw, dist_self]; exact hε
  have hz_U : z ∈ U := hball hz_ball
  have hz_hs : z ∈ halfSpaceSet F := hU_sub hz_U
  refine ⟨fun w ↦ UpperHalfPlane.ofComplex (z w), ?_, ?_⟩
  · rwa [show (fun w ↦ (UpperHalfPlane.ofComplex (z w) : ℂ)) = z from
      funext fun w ↦ congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hz_hs w))]
  · change ¬ IsAlgebraic ℚ (UpperHalfPlane.ofComplex (z w₀) : ℂ)
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hz_hs w₀)]
    simpa [z] using htr

private lemma isAlgebraic_realEmb_coe (w : InfinitePlace F) (x : F) :
    IsAlgebraic ℚ (realEmb w x : ℂ) := by
  let f : F →ₐ[ℚ] ℂ :=
    { toRingHom := Complex.ofRealHom.comp (realEmb w)
      commutes' := fun q ↦ by simp }
  obtain ⟨P, hP0, hPx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x
  exact ⟨P, hP0, by rw [show (realEmb w x : ℂ) = f x from rfl, Polynomial.aeval_algHom_apply, hPx, map_zero]⟩

private lemma isAlgebraic_inv_complex {u : ℂ} (hu : IsAlgebraic ℚ u) (hu0 : u ≠ 0) :
    IsAlgebraic ℚ u⁻¹ := by
  obtain ⟨P, hP0, hPu⟩ := hu
  refine ⟨P.reverse, by rwa [ne_eq, Polynomial.reverse_eq_zero], ?_⟩
  let _ : Invertible u := invertibleOfNonzero hu0
  have h1 := (Polynomial.eval₂_reverse_eq_zero_iff (algebraMap ℚ ℂ) u P).mpr hPu
  rw [Polynomial.aeval_def]
  simpa only [invOf_eq_inv] using h1

/-- `GL2Plus F` preserves transcendence of `τ w₀` over `ℚ`. -/
theorem not_isAlgebraic_smul (w₀ : InfinitePlace F) {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F)
    {τ : HilbertHalfSpace F} (hτ : ¬ IsAlgebraic ℚ (τ w₀ : ℂ)) :
    ¬ IsAlgebraic ℚ ((g • τ) w₀ : ℂ) := by
  intro hy
  have hdet_pos : 0 < ((toGLReal w₀ g).det : ℝ) := toGLReal_det_pos hg w₀
  let a : ℂ := (realEmb w₀ ((g : Matrix (Fin 2) (Fin 2) F) 0 0) : ℂ)
  let b : ℂ := (realEmb w₀ ((g : Matrix (Fin 2) (Fin 2) F) 0 1) : ℂ)
  let c : ℂ := (realEmb w₀ ((g : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ)
  let d : ℂ := (realEmb w₀ ((g : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ)
  let z : ℂ := (τ w₀ : ℂ)
  let y : ℂ := ((g • τ) w₀ : ℂ)
  have hden : c * z + d ≠ 0 := UpperHalfPlane.denom_ne_zero (toGLReal w₀ g) (τ w₀)
  have hy_eq : y = (a * z + b) / (c * z + d) :=
    UpperHalfPlane.coe_smul_of_det_pos hdet_pos (τ w₀)
  have hrel : (c * y - a) * z = b - d * y := by
    have h1 : y * (c * z + d) = a * z + b := (eq_div_iff hden).mp hy_eq
    linear_combination h1
  have hcoeff_ne : c * y - a ≠ 0 := fun h0 ↦ by
    have hdet0 : a * d - b * c = 0 := by
      have h1 : y * (c * z + d) = a * z + b := (eq_div_iff hden).mp hy_eq
      have h2 : c * y = a := sub_eq_zero.mp h0
      linear_combination c * h1 - (c * z + d) * h2
    have hdet_r : ((toGLReal w₀ g).det : ℂ) = a * d - b * c := by
      change (((realEmb w₀).mapMatrix (g : Matrix (Fin 2) (Fin 2) F)).det : ℂ) = a * d - b * c
      rw [Matrix.det_fin_two]; push_cast; rfl
    have : ((toGLReal w₀ g).det : ℝ) = 0 := Complex.ofReal_injective (hdet_r.trans hdet0)
    linarith
  have hz_eq : z = (b - d * y) / (c * y - a) := (eq_div_iff hcoeff_ne).mpr (by rw [mul_comm]; exact hrel)
  apply hτ
  change IsAlgebraic ℚ z
  rw [hz_eq, div_eq_mul_inv]
  have ha := isAlgebraic_realEmb_coe w₀ ((g : Matrix (Fin 2) (Fin 2) F) 0 0)
  have hb := isAlgebraic_realEmb_coe w₀ ((g : Matrix (Fin 2) (Fin 2) F) 0 1)
  have hc := isAlgebraic_realEmb_coe w₀ ((g : Matrix (Fin 2) (Fin 2) F) 1 0)
  have hd := isAlgebraic_realEmb_coe w₀ ((g : Matrix (Fin 2) (Fin 2) F) 1 1)
  exact (hb.sub (hd.mul hy)).mul (isAlgebraic_inv_complex ((hc.mul hy).sub ha) hcoeff_ne)

/-- A point `z : ℂ` transcendental over `ℚ` cannot satisfy a nonzero quadratic equation over `F`. -/
theorem eq_zero_of_quad_eq_zero_of_not_isAlgebraic (w₀ : InfinitePlace F) {z : ℂ}
    (hz : ¬ IsAlgebraic ℚ z) {A B C : F}
    (heq : (realEmb w₀ A : ℂ) * z ^ 2 + (realEmb w₀ B : ℂ) * z + (realEmb w₀ C : ℂ) = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  by_contra hne
  apply hz
  let emb : F →+* ℂ := Complex.ofRealHom.comp (realEmb w₀)
  let _ : Algebra F ℂ := emb.toAlgebra
  let P : Polynomial F := Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C
  have hP0 : P ≠ 0 := fun h0 ↦ hne ⟨by
    have := congrArg (fun Q ↦ Q.coeff 2) h0; simpa [P] using this, by
    have := congrArg (fun Q ↦ Q.coeff 1) h0; simpa [P] using this, by
    have := congrArg (fun Q ↦ Q.coeff 0) h0; simpa [P] using this⟩
  have hPz : Polynomial.aeval z P = 0 := by
    simp only [P, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    change (realEmb w₀ A : ℂ) * z ^ 2 + (realEmb w₀ B : ℂ) * z + (realEmb w₀ C : ℂ) = 0
    exact heq
  have halg_F : IsAlgebraic F z := ⟨P, hP0, hPz⟩
  have _ : IsScalarTower ℚ F ℂ := IsScalarTower.of_algebraMap_eq fun q ↦ by
    change (q : ℂ) = emb (q : F); simp [emb]
  let S := Algebra.adjoin F ({z} : Set ℂ)
  have _ : Module.Finite F S := Module.Finite.iff_fg.mpr
    (fg_adjoin_of_finite (Set.finite_singleton z) (fun _ h ↦ h ▸ halg_F.isIntegral))
  have _ : IsScalarTower ℚ F S :=
    IsScalarTower.of_algebraMap_eq fun q ↦ Subtype.ext (IsScalarTower.algebraMap_apply ℚ F ℂ q)
  have _ : Module.Finite ℚ S := Module.Finite.trans F S
  let zS : S := ⟨z, Algebra.self_mem_adjoin_singleton F z⟩
  let valQ : S →ₐ[ℚ] ℂ := { toRingHom := S.val.toRingHom, commutes' := fun _ ↦ rfl }
  obtain ⟨Q, hQ0, hQz⟩ := IsAlgebraic.of_finite ℚ zS
  exact ⟨Q, hQ0, by
    rw [show z = valQ zS from rfl, Polynomial.aeval_algHom_apply, hQz, map_zero]⟩

/-- Any `γ ∈ GL2Plus F` fixing a transcendental point `τ` must be a scalar matrix. -/
theorem eq_scalar_of_smul_eq_of_not_isAlgebraic (w₀ : InfinitePlace F)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) {τ : HilbertHalfSpace F}
    (hτ : ¬ IsAlgebraic ℚ (τ w₀ : ℂ)) (hfix : γ • τ = τ) :
    (γ : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 ∧
    (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
    (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = (γ : Matrix (Fin 2) (Fin 2) F) 1 1 := by
  let a := (γ : Matrix (Fin 2) (Fin 2) F) 0 0
  let b := (γ : Matrix (Fin 2) (Fin 2) F) 0 1
  let c := (γ : Matrix (Fin 2) (Fin 2) F) 1 0
  let d := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
  let z : ℂ := (τ w₀ : ℂ)
  have hdet_pos : 0 < ((toGLReal w₀ γ).det : ℝ) := toGLReal_det_pos hγ w₀
  have hden : (realEmb w₀ c : ℂ) * z + (realEmb w₀ d : ℂ) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero (toGLReal w₀ γ) (τ w₀)
  have hsm : ((realEmb w₀ a : ℂ) * z + (realEmb w₀ b : ℂ)) /
      ((realEmb w₀ c : ℂ) * z + (realEmb w₀ d : ℂ)) = z :=
    (UpperHalfPlane.coe_smul_of_det_pos hdet_pos (τ w₀)).symm.trans
      (congrArg (fun (x : HilbertHalfSpace F) ↦ (x w₀ : ℂ)) hfix)
  have hmul : (realEmb w₀ a : ℂ) * z + (realEmb w₀ b : ℂ) =
      z * ((realEmb w₀ c : ℂ) * z + (realEmb w₀ d : ℂ)) := (div_eq_iff hden).mp hsm
  have hquad : (realEmb w₀ c : ℂ) * z ^ 2 + (realEmb w₀ (d - a) : ℂ) * z +
      (realEmb w₀ (-b) : ℂ) = 0 := by
    push_cast [map_sub, map_neg]; linear_combination -hmul
  obtain ⟨hc, hda, hb⟩ := eq_zero_of_quad_eq_zero_of_not_isAlgebraic w₀ hτ hquad
  exact ⟨neg_eq_zero.mp hb, hc, (sub_eq_zero.mp hda).symm⟩

end Transcendental

section InvRatioSubfield

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Subfield of `FractionRing (FormalQSeries F M ℂ)` consisting of ratios of convergent holomorphic
`q`-series whose quotient is invariant under `τ ↦ γ • τ`. -/
def invRatioSubfield (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (γ : GL (Fin 2) F) :
    letI : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
    Subfield (FractionRing (FormalQSeries F M ℂ)) :=
  letI : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
  { carrier := {q | ∃ (N_S D_S : FormalQSeries F M ℂ) (fN fD : HilbertHalfSpace F → ℂ),
      D_S ≠ 0 ∧ fD ≠ 0 ∧ IsHolomorphic fN ∧ IsHolomorphic fD ∧
      IsConvergentQSeries N_S fN ∧ IsConvergentQSeries D_S fD ∧
      (∀ τ, fN (γ • τ) * fD τ = fN τ * fD (γ • τ)) ∧
      q = algebraMap (FormalQSeries F M ℂ) _ N_S / algebraMap (FormalQSeries F M ℂ) _ D_S}
    zero_mem' := ⟨0, 1, fun _ ↦ 0, fun _ ↦ 1, one_ne_zero, fun h ↦ one_ne_zero (congrFun h (fun _ ↦ UpperHalfPlane.I)),
      isHolomorphic_const 0, isHolomorphic_const 1,
      by simpa using isConvergentQSeries_constHom (M := M) (0 : ℂ),
      by simpa using isConvergentQSeries_constHom (M := M) (1 : ℂ),
      fun _ ↦ by ring, by simp⟩
    one_mem' := ⟨1, 1, fun _ ↦ 1, fun _ ↦ 1, one_ne_zero, fun h ↦ one_ne_zero (congrFun h (fun _ ↦ UpperHalfPlane.I)),
      isHolomorphic_const 1, isHolomorphic_const 1,
      by simpa using isConvergentQSeries_constHom (M := M) (1 : ℂ),
      by simpa using isConvergentQSeries_constHom (M := M) (1 : ℂ),
      fun _ ↦ by ring, by simp⟩
    neg_mem' := by
      rintro _ ⟨N, D, fN, fD, hD, hfD, hhN, hhD, hcN, hcD, hinv, rfl⟩
      refine ⟨-N, D, fun τ ↦ -fN τ, fD, hD, hfD,
        (hhN.smul (-1 : ℂ)).congr (fun _ _ ↦ by simp), hhD,
        by simpa using hasSum_formalQSeries_mul (isConvergentQSeries_constHom (-1 : ℂ)) hcN,
        hcD, fun τ ↦ by linear_combination -(hinv τ), by simp [neg_div]⟩
    add_mem' := by
      rintro _ _ ⟨N₁, D₁, fN₁, fD₁, hD₁, hfD₁, hhN₁, hhD₁, hcN₁, hcD₁, hi₁, rfl⟩
        ⟨N₂, D₂, fN₂, fD₂, hD₂, hfD₂, hhN₂, hhD₂, hcN₂, hcD₂, hi₂, rfl⟩
      have haD₁ : algebraMap (FormalQSeries F M ℂ) (FractionRing (FormalQSeries F M ℂ)) D₁ ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD₁
      have haD₂ : algebraMap (FormalQSeries F M ℂ) (FractionRing (FormalQSeries F M ℂ)) D₂ ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD₂
      refine ⟨N₁ * D₂ + N₂ * D₁, D₁ * D₂,
        fun τ ↦ fN₁ τ * fD₂ τ + fN₂ τ * fD₁ τ, fun τ ↦ fD₁ τ * fD₂ τ,
        mul_ne_zero hD₁ hD₂,
        fun h0 ↦ (mul_eq_zero_of_isHolomorphic hhD₁ hhD₂ (congrFun h0)).elim hfD₁ hfD₂,
        (hhN₁.mul hhD₂).add (hhN₂.mul hhD₁), hhD₁.mul hhD₂,
        isConvergentQSeries_add (hasSum_formalQSeries_mul hcN₁ hcD₂) (hasSum_formalQSeries_mul hcN₂ hcD₁),
        hasSum_formalQSeries_mul hcD₁ hcD₂,
        fun τ ↦ by linear_combination fD₂ (γ • τ) * fD₂ τ * hi₁ τ + fD₁ (γ • τ) * fD₁ τ * hi₂ τ,
        by rw [div_add_div _ _ haD₁ haD₂, map_add, map_mul, map_mul, map_mul]; ring⟩
    mul_mem' := by
      rintro _ _ ⟨N₁, D₁, fN₁, fD₁, hD₁, hfD₁, hhN₁, hhD₁, hcN₁, hcD₁, hi₁, rfl⟩
        ⟨N₂, D₂, fN₂, fD₂, hD₂, hfD₂, hhN₂, hhD₂, hcN₂, hcD₂, hi₂, rfl⟩
      refine ⟨N₁ * N₂, D₁ * D₂, fun τ ↦ fN₁ τ * fN₂ τ, fun τ ↦ fD₁ τ * fD₂ τ,
        mul_ne_zero hD₁ hD₂,
        fun h0 ↦ (mul_eq_zero_of_isHolomorphic hhD₁ hhD₂ (congrFun h0)).elim hfD₁ hfD₂,
        hhN₁.mul hhN₂, hhD₁.mul hhD₂,
        hasSum_formalQSeries_mul hcN₁ hcN₂, hasSum_formalQSeries_mul hcD₁ hcD₂,
        fun τ ↦ by linear_combination fN₂ (γ • τ) * fD₂ τ * hi₁ τ + fN₁ τ * fD₁ (γ • τ) * hi₂ τ,
        by rw [div_mul_div_comm, map_mul, map_mul]⟩
    inv_mem' := by
      rintro _ ⟨N, D, fN, fD, hD, hfD, hhN, hhD, hcN, hcD, hinv, rfl⟩
      by_cases hN : N = 0
      · subst hN
        exact ⟨0, 1, fun _ ↦ 0, fun _ ↦ 1, one_ne_zero,
          fun h ↦ one_ne_zero (congrFun h (fun _ ↦ UpperHalfPlane.I)),
          isHolomorphic_const 0, isHolomorphic_const 1,
          by simpa using isConvergentQSeries_constHom (M := M) (0 : ℂ),
          by simpa using isConvergentQSeries_constHom (M := M) (1 : ℂ),
          fun _ ↦ by ring, by simp⟩
      · have hfN : fN ≠ 0 := fun h0 ↦ hN <|
          formalQSeries_eq_zero_of_isConvergentQSeries_nhd (φ := RingHom.id ℂ)
            Function.injective_id
            (by rw [show TateCuspData.mapFormalQSeries (RingHom.id ℂ) N = N from
                FormalQSeries.ext (funext fun _ ↦ rfl)]; exact hcN)
            (τ₀ := fun _ ↦ UpperHalfPlane.I)
            (Filter.Eventually.of_forall fun z ↦ congrFun h0 _)
        exact ⟨D, N, fD, fN, hN, hfN, hhD, hhN, hcD, hcN,
          fun τ ↦ by linear_combination -(hinv τ), by rw [inv_div]⟩ }

lemma constHom_mem_invRatioSubfield (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (γ : GL (Fin 2) F) (c : ℂ) :
    letI : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
    algebraMap (FormalQSeries F M ℂ) _ (FormalQSeries.constHom c) ∈ invRatioSubfield M γ := by
  let _ : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
  exact ⟨FormalQSeries.constHom c, 1, fun _ ↦ c, fun _ ↦ 1, one_ne_zero,
    fun h ↦ one_ne_zero (congrFun h (fun _ ↦ UpperHalfPlane.I)),
    isHolomorphic_const c, isHolomorphic_const 1,
    isConvergentQSeries_constHom c,
    by simpa using isConvergentQSeries_constHom (M := M) (1 : ℂ),
    fun _ ↦ by ring, by simp⟩

lemma ratio_inv_of_mem_invRatioSubfield {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    {N_S D_S : FormalQSeries F M ℂ} {fN fD : HilbertHalfSpace F → ℂ}
    (hD : D_S ≠ 0) (hhN : IsHolomorphic fN) (hhD : IsHolomorphic fD)
    (hcN : IsConvergentQSeries N_S fN) (hcD : IsConvergentQSeries D_S fD)
    (hmem : letI : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
      algebraMap (FormalQSeries F M ℂ) _ N_S / algebraMap (FormalQSeries F M ℂ) _ D_S ∈
        invRatioSubfield M γ) (τ : HilbertHalfSpace F) :
    fN (γ • τ) * fD τ = fN τ * fD (γ • τ) := by
  let _ : IsDomain (FormalQSeries F M ℂ) := isDomain_formalQSeries
  obtain ⟨N', D', fN', fD', hD', hfD', -, hhD', hcN', hcD', hinv', heq⟩ := hmem
  have haD : algebraMap (FormalQSeries F M ℂ) (FractionRing (FormalQSeries F M ℂ)) D_S ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD
  have haD' : algebraMap (FormalQSeries F M ℂ) (FractionRing (FormalQSeries F M ℂ)) D' ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD'
  rw [div_eq_div_iff haD haD', ← map_mul, ← map_mul] at heq
  have hS : N_S * D' = N' * D_S := IsFractionRing.injective _ _ heq
  have hfn (z : HilbertHalfSpace F) : fN z * fD' z = fN' z * fD z := by
    have hL := hasSum_formalQSeries_mul hcN hcD'
    have hR := hasSum_formalQSeries_mul hcN' hcD
    rw [hS] at hL; exact (hL z).2.unique (hR z).2
  have hcomp_hol {f : HilbertHalfSpace F → ℂ} (hf : IsHolomorphic f) :
      IsHolomorphic (fun z ↦ f (γ • z)) := by
    have h := hf.slash 0 hγ
    refine h.congr fun z _ ↦ ?_
    simp [slash, automorphyFactor, detNormFactor]
  have hdiff_hol : IsHolomorphic (fun z ↦ fN (γ • z) * fD z - fN z * fD (γ • z)) :=
    ((hcomp_hol hhN).mul hhD).sub (hhN.mul (hcomp_hol hhD))
  have hprod_hol : IsHolomorphic (fun z ↦ fD' (γ • z) * fD' z) := (hcomp_hol hhD').mul hhD'
  have hprod_ne : (fun z ↦ fD' (γ • z) * fD' z) ≠ 0 := fun h0 ↦
    (mul_eq_zero_of_isHolomorphic (hcomp_hol hhD') hhD' (congrFun h0)).elim
      (fun hc ↦ hfD' (funext fun z ↦ by
        have := congrFun hc (γ⁻¹ • z); simpa [← gl2_mul_smul] using this)) hfD'
  have hzero (z : HilbertHalfSpace F) :
      (fN (γ • z) * fD z - fN z * fD (γ • z)) * (fD' (γ • z) * fD' z) = 0 := by
    linear_combination fD z * fD' z * hfn (γ • z) - fD (γ • z) * fD' (γ • z) * hfn z +
      fD z * fD (γ • z) * hinv' z
  exact sub_eq_zero.mp
    (congrFun ((mul_eq_zero_of_isHolomorphic hdiff_hol hprod_hol hzero).resolve_right hprod_ne) τ)

end InvRatioSubfield

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
