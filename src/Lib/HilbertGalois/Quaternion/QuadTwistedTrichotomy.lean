module

public import Lib.HilbertGalois.Quaternion.QuadTwistedConj
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Trichotomy for twisted classes of `GL₂(F₀)`, `F₀ = F(√d)`

The twisted norm `N_σ(γ) = γ σ(γ)` has trace `t` and determinant `D` in `F`
(`IsQuadTwistedNormData`). A class is

* twisted central or parabolic if `t² = 4 D` (`quadTwisted_central_or_parabolic_iff`),
* `IsQuadTwistedHypAt` if `t_τ² > 4 D_τ` at some real place `τ` of `F`,
* `IsQuadTwistedElliptic` if `t_τ² < 4 D_τ` at every real place `τ` of `F`.

Main results: the trichotomy `quadTwisted_trichotomy`, its exclusivity, the identification of
`IsQuadTwistedElliptic` with the condition used in `quadTwistedEllOrbitalTerm`
(`isQuadTwistedElliptic_iff`), invariance of the three types under `quadTwistedConjSetoid`, and
invariance under `γ ↦ σ(γ)` (which exchanges `γ σ(γ)` and `σ(γ) γ`).
-/

@[expose] public section
noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

private lemma coe_mul_scalar_apply {K : Type*} [Field K] (M : GL (Fin 2) K) (c : Kˣ)
    (i j : Fin 2) :
    ((M * Matrix.GeneralLinearGroup.scalar (Fin 2) c : GL (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K) i j = M.1 i j * c := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Fin.sum_univ_two]

private lemma trace_conj_coe {K : Type*} [Field K] (h M : GL (Fin 2) K) :
    Matrix.trace ((h * M * h⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      Matrix.trace (M : Matrix (Fin 2) (Fin 2) K) := by
  change Matrix.trace (h.1 * M.1 * h⁻¹.1) = Matrix.trace M.1
  rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- `t, D ∈ F` are the trace and determinant of the twisted norm of `γ`. -/
def IsQuadTwistedNormData (d : ℕ) (γ : GL (Fin 2) (quadExtField F d)) (t D : F) : Prop :=
  algebraMap F (quadExtField F d) t =
      Matrix.trace (quadTwistedNormGL2 F d γ : Matrix (Fin 2) (Fin 2) (quadExtField F d)) ∧
    algebraMap F (quadExtField F d) D = ((quadTwistedNormGL2 F d γ).det : quadExtField F d)

omit [NumberField F] in
theorem IsQuadTwistedNormData.unique {d : ℕ} {γ : GL (Fin 2) (quadExtField F d)} {t D t' D' : F}
    (h : IsQuadTwistedNormData F d γ t D) (h' : IsQuadTwistedNormData F d γ t' D') :
    t = t' ∧ D = D' :=
  ⟨(algebraMap F (quadExtField F d)).injective (h.1.trans h'.1.symm),
    (algebraMap F (quadExtField F d)).injective (h.2.trans h'.2.symm)⟩

omit [NumberField F] in
/-- Norm data transfer along `N_σ(γ') = h N_σ(γ) h⁻¹ · c`. -/
theorem IsQuadTwistedNormData.of_conj_scalar {d : ℕ} {γ γ' h : GL (Fin 2) (quadExtField F d)}
    {c : (quadExtField F d)ˣ} {η : F}
    (hN : quadTwistedNormGL2 F d γ' =
      h * quadTwistedNormGL2 F d γ * h⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) c)
    (hη : algebraMap F (quadExtField F d) η = c) {t D : F}
    (hd : IsQuadTwistedNormData F d γ t D) : IsQuadTwistedNormData F d γ' (η * t) (η ^ 2 * D) := by
  refine ⟨?_, ?_⟩
  · rw [hN, Matrix.trace_fin_two, coe_mul_scalar_apply, coe_mul_scalar_apply, ← add_mul,
      ← Matrix.trace_fin_two, trace_conj_coe, map_mul, hη, hd.1, mul_comm]
  · have hdet : ((h * quadTwistedNormGL2 F d γ * h⁻¹).det : quadExtField F d) =
        ((quadTwistedNormGL2 F d γ).det : quadExtField F d) := by
      rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]
    rw [hN, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, coe_mul_scalar_apply,
      coe_mul_scalar_apply, coe_mul_scalar_apply, coe_mul_scalar_apply, map_mul, map_pow, hη,
      hd.2, ← hdet, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    ring

omit [NumberField F] in
/-- Twisted central or parabolic means `tr(N_σ γ)² = 4 det(N_σ γ)`. -/
theorem quadTwisted_central_or_parabolic_iff {d : ℕ} (γ : GL (Fin 2) (quadExtField F d)) :
    (IsQuadTwistedCentral F d γ ∨ IsQuadTwistedParabolic F d γ) ↔
      (Matrix.trace (quadTwistedNormGL2 F d γ :
        Matrix (Fin 2) (Fin 2) (quadExtField F d))) ^ 2 =
        4 * ((quadTwistedNormGL2 F d γ).det : quadExtField F d) := by
  constructor
  · rintro (⟨c, hc⟩ | ⟨h, -⟩)
    · rw [Matrix.GeneralLinearGroup.val_det_apply, hc]
      simp [Matrix.trace, Matrix.GeneralLinearGroup.coe_scalar]; ring
    · exact h
  · intro h
    by_cases hc : IsQuadTwistedCentral F d γ
    · exact Or.inl hc
    · exact Or.inr ⟨h, hc⟩

variable [NumberField.IsTotallyReal F]

/-- Totally imaginary elliptic twisted class: `t_τ² < 4 D_τ` at every real place of `F`. -/
def IsQuadTwistedElliptic (d : ℕ) (γ : GL (Fin 2) (quadExtField F d)) : Prop :=
  ∃ t D : F, IsQuadTwistedNormData F d γ t D ∧
    ∀ τ : InfinitePlace F, (realEmb τ t) ^ 2 < 4 * realEmb τ D

/-- Twisted class hyperbolic at some real place of `F`: `t_τ² > 4 D_τ`. -/
def IsQuadTwistedHypAt (d : ℕ) (γ : GL (Fin 2) (quadExtField F d)) : Prop :=
  ∃ t D : F, IsQuadTwistedNormData F d γ t D ∧
    ∃ τ : InfinitePlace F, 4 * realEmb τ D < (realEmb τ t) ^ 2

/-- **Twisted trichotomy.** -/
theorem quadTwisted_trichotomy {d : ℕ}
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (γ : GL (Fin 2) (quadExtField F d)) :
    (IsQuadTwistedCentral F d γ ∨ IsQuadTwistedParabolic F d γ) ∨
      IsQuadTwistedHypAt F d γ ∨ IsQuadTwistedElliptic F d γ := by
  obtain ⟨t, D, hdata⟩ := exists_trace_det_twistedNorm F h2 hσ γ
  by_cases hell : ∀ τ : InfinitePlace F, (realEmb τ t) ^ 2 < 4 * realEmb τ D
  · exact Or.inr (Or.inr ⟨t, D, hdata, hell⟩)
  · push Not at hell
    obtain ⟨τ, hτ⟩ := hell
    rcases hτ.lt_or_eq with hlt | heq
    · exact Or.inr (Or.inl ⟨t, D, hdata, τ, hlt⟩)
    · refine Or.inl ((quadTwisted_central_or_parabolic_iff F γ).mpr ?_)
      have htD : t ^ 2 = 4 * D := (realEmb τ).injective (by
        rw [map_pow, map_mul, map_ofNat]; exact heq.symm)
      rw [← hdata.1, ← hdata.2, ← map_pow, htD, map_mul, map_ofNat]

/-- Elliptic classes are neither central/parabolic nor hyperbolic at any place. -/
theorem IsQuadTwistedElliptic.not_central_parabolic_hyp {d : ℕ}
    {γ : GL (Fin 2) (quadExtField F d)} (h : IsQuadTwistedElliptic F d γ) :
    ¬ (IsQuadTwistedCentral F d γ ∨ IsQuadTwistedParabolic F d γ) ∧
      ¬ IsQuadTwistedHypAt F d γ := by
  obtain ⟨t, D, hdata, hell⟩ := h
  refine ⟨fun hcp ↦ ?_, ?_⟩
  · have heq := (quadTwisted_central_or_parabolic_iff F γ).mp hcp
    rw [← hdata.1, ← hdata.2, ← map_pow, ← map_ofNat (algebraMap F (quadExtField F d)) 4,
      ← map_mul] at heq
    have htD := (algebraMap F (quadExtField F d)).injective heq
    obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have h1 := hell τ
    rw [← map_pow, htD, map_mul, map_ofNat] at h1
    exact lt_irrefl _ h1
  · rintro ⟨t', D', hdata', τ, hτ⟩
    obtain ⟨rfl, rfl⟩ := hdata.unique F hdata'
    exact lt_asymm (hell τ) hτ

/-- `IsQuadTwistedElliptic` is the condition appearing in `quadTwistedEllOrbitalTerm`. -/
theorem isQuadTwistedElliptic_iff {d : ℕ}
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (γ : GL (Fin 2) (quadExtField F d)) :
    IsQuadTwistedElliptic F d γ ↔
      ∃ (δ_F : GL (Fin 2) F) (h_conj : GL (Fin 2) (quadExtField F d)),
        Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ_F =
          h_conj * quadTwistedNormGL2 F d γ * h_conj⁻¹ ∧
        IsTotallyImaginaryElliptic δ_F := by
  have key (δ_F : GL (Fin 2) F) (h_conj : GL (Fin 2) (quadExtField F d))
      (hconj : Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ_F =
        h_conj * quadTwistedNormGL2 F d γ * h_conj⁻¹) :
      IsQuadTwistedNormData F d γ (Matrix.trace (δ_F : Matrix (Fin 2) (Fin 2) F)) (δ_F.det : F) := by
    refine ⟨?_, ?_⟩
    · rw [← trace_conj_coe h_conj, ← hconj, Matrix.trace_fin_two, Matrix.trace_fin_two, map_add,
        Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.map_apply]
    · have hdet : ((h_conj * quadTwistedNormGL2 F d γ * h_conj⁻¹).det : quadExtField F d) =
          ((quadTwistedNormGL2 F d γ).det : quadExtField F d) := by
        rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]
      rw [← hdet, ← hconj, Matrix.GeneralLinearGroup.map_det]; rfl
  constructor
  · rintro ⟨t, D, hdata, hell⟩
    obtain ⟨δ_F, h_conj, hconj⟩ := exists_conj_twistedNorm_mem_base F h2 hσ γ
    obtain ⟨rfl, rfl⟩ := hdata.unique F (key δ_F h_conj hconj)
    exact ⟨δ_F, h_conj, hconj, hell⟩
  · rintro ⟨δ_F, h_conj, hconj, hell⟩
    exact ⟨_, _, key δ_F h_conj hconj, hell⟩

omit [NumberField F] [NumberField.IsTotallyReal F] in
/-- The twisted norm of `g γ σ(g)⁻¹ a` for a scalar `a`. -/
theorem quadTwistedNormGL2_twistedConj_scalar {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (g γ : GL (Fin 2) (quadExtField F d)) (a : (quadExtField F d)ˣ) :
    quadTwistedNormGL2 F d
        (g * γ * (quadSigmaGL2 F d g)⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) a) =
      g * quadTwistedNormGL2 F d γ * g⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2)
        (a * Units.map (quadExtGalAut F d).toRingHom.toMonoidHom a) := by
  have hS : quadSigmaGL2 F d (Matrix.GeneralLinearGroup.scalar (Fin 2) a) =
      Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.map (quadExtGalAut F d).toRingHom.toMonoidHom a) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quadSigmaGL2, Matrix.GeneralLinearGroup.map_apply,
        Matrix.GeneralLinearGroup.coe_scalar]
  have hcomm (x : GL (Fin 2) (quadExtField F d)) :
      Matrix.GeneralLinearGroup.scalar (Fin 2) a * x =
        x * Matrix.GeneralLinearGroup.scalar (Fin 2) a := by
    apply Units.ext; ext i j
    simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul,
      mul_comm]
  simp only [quadTwistedNormGL2, map_mul, map_inv, quadSigmaGL2_involutive F hσ, hS]
  calc g * γ * (quadSigmaGL2 F d g)⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) a *
        (quadSigmaGL2 F d g * quadSigmaGL2 F d γ * g⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.map (quadExtGalAut F d).toRingHom.toMonoidHom a))
      = g * γ * (quadSigmaGL2 F d g)⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) a *
          (quadSigmaGL2 F d g * quadSigmaGL2 F d γ * g⁻¹)) *
          Matrix.GeneralLinearGroup.scalar (Fin 2)
            (Units.map (quadExtGalAut F d).toRingHom.toMonoidHom a) := by group
    _ = g * γ * (quadSigmaGL2 F d g)⁻¹ * ((quadSigmaGL2 F d g * quadSigmaGL2 F d γ * g⁻¹) *
          Matrix.GeneralLinearGroup.scalar (Fin 2) a) *
          Matrix.GeneralLinearGroup.scalar (Fin 2)
            (Units.map (quadExtGalAut F d).toRingHom.toMonoidHom a) := by rw [hcomm]
    _ = g * (γ * quadSigmaGL2 F d γ) * g⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) a *
          Matrix.GeneralLinearGroup.scalar (Fin 2)
            (Units.map (quadExtGalAut F d).toRingHom.toMonoidHom a)) := by group

omit [NumberField F] [NumberField.IsTotallyReal F] in
/-- Norm data of a twisted conjugate `g γ σ(g)⁻¹ a`: scaled by `η = N_{F₀/F}(a)`. -/
theorem exists_normData_twistedConj {d : ℕ}
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (g γ : GL (Fin 2) (quadExtField F d)) (a : (quadExtField F d)ˣ) {t D : F}
    (hd : IsQuadTwistedNormData F d γ t D) :
    ∃ η : F, η ≠ 0 ∧ IsQuadTwistedNormData F d
      (g * γ * (quadSigmaGL2 F d g)⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) a)
      (η * t) (η ^ 2 * D) := by
  have hη : algebraMap F (quadExtField F d) (Algebra.norm F (a : quadExtField F d)) =
      ((a * Units.map (quadExtGalAut F d).toRingHom.toMonoidHom a : (quadExtField F d)ˣ) :
        quadExtField F d) := algebraMap_norm_eq_mul_sigma F h2 hσ _
  refine ⟨Algebra.norm F (a : quadExtField F d), fun h0 ↦ ?_,
    hd.of_conj_scalar F (quadTwistedNormGL2_twistedConj_scalar F hσ g γ a) hη⟩
  rw [h0, map_zero] at hη
  exact (Units.ne_zero _) hη.symm

/-- The three types are preserved by twisted conjugation up to scalars. -/
theorem quadTwisted_type_twistedConj {d : ℕ}
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (g γ : GL (Fin 2) (quadExtField F d)) (a : (quadExtField F d)ˣ) :
    ((IsQuadTwistedCentral F d γ ∨ IsQuadTwistedParabolic F d γ) →
      (IsQuadTwistedCentral F d (g * γ * (quadSigmaGL2 F d g)⁻¹ *
          Matrix.GeneralLinearGroup.scalar (Fin 2) a) ∨
        IsQuadTwistedParabolic F d (g * γ * (quadSigmaGL2 F d g)⁻¹ *
          Matrix.GeneralLinearGroup.scalar (Fin 2) a))) ∧
    (IsQuadTwistedHypAt F d γ → IsQuadTwistedHypAt F d (g * γ * (quadSigmaGL2 F d g)⁻¹ *
        Matrix.GeneralLinearGroup.scalar (Fin 2) a)) ∧
    (IsQuadTwistedElliptic F d γ → IsQuadTwistedElliptic F d (g * γ * (quadSigmaGL2 F d g)⁻¹ *
        Matrix.GeneralLinearGroup.scalar (Fin 2) a)) := by
  have hpos (η : F) (hη : η ≠ 0) (τ : InfinitePlace F) : 0 < (realEmb τ η) ^ 2 :=
    sq_pos_of_ne_zero ((map_ne_zero _).mpr hη)
  refine ⟨fun hcp ↦ ?_, ?_, ?_⟩
  · obtain ⟨t, D, hdata⟩ := exists_trace_det_twistedNorm F h2 hσ γ
    obtain ⟨η, -, hdata'⟩ := exists_normData_twistedConj F h2 hσ g γ a hdata
    have heq := (quadTwisted_central_or_parabolic_iff F γ).mp hcp
    rw [← hdata.1, ← hdata.2] at heq
    refine (quadTwisted_central_or_parabolic_iff F _).mpr ?_
    rw [← hdata'.1, ← hdata'.2, map_mul, map_mul, map_pow, mul_pow, heq]; ring
  · rintro ⟨t, D, hdata, τ, hτ⟩
    obtain ⟨η, hη, hdata'⟩ := exists_normData_twistedConj F h2 hσ g γ a hdata
    refine ⟨_, _, hdata', τ, ?_⟩
    rw [map_mul, map_mul, map_pow, mul_pow]
    nlinarith [hpos η hη τ]
  · rintro ⟨t, D, hdata, hell⟩
    obtain ⟨η, hη, hdata'⟩ := exists_normData_twistedConj F h2 hσ g γ a hdata
    refine ⟨_, _, hdata', fun τ ↦ ?_⟩
    rw [map_mul, map_mul, map_pow, mul_pow]
    nlinarith [hpos η hη τ, hell τ]

/-- The three types are invariants of `quadTwistedConjSetoid` classes. -/
theorem quadTwisted_type_of_rel {d : ℕ}
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) {γ₁ γ₂ : GL (Fin 2) (quadExtField F d)}
    (hrel : (quadTwistedConjSetoid F d 𝔫).r γ₁ γ₂) :
    ((IsQuadTwistedCentral F d γ₁ ∨ IsQuadTwistedParabolic F d γ₁) ↔
      (IsQuadTwistedCentral F d γ₂ ∨ IsQuadTwistedParabolic F d γ₂)) ∧
    (IsQuadTwistedHypAt F d γ₁ ↔ IsQuadTwistedHypAt F d γ₂) ∧
    (IsQuadTwistedElliptic F d γ₁ ↔ IsQuadTwistedElliptic F d γ₂) := by
  have one_dir {γ γ' : GL (Fin 2) (quadExtField F d)}
      (h : (quadTwistedConjSetoid F d 𝔫).r γ γ') :
      ((IsQuadTwistedCentral F d γ ∨ IsQuadTwistedParabolic F d γ) →
        (IsQuadTwistedCentral F d γ' ∨ IsQuadTwistedParabolic F d γ')) ∧
      (IsQuadTwistedHypAt F d γ → IsQuadTwistedHypAt F d γ') ∧
      (IsQuadTwistedElliptic F d γ → IsQuadTwistedElliptic F d γ') := by
    obtain ⟨g, z, rfl⟩ := h
    obtain ⟨a, ha⟩ := z.2.1
    rw [← ha]
    exact quadTwisted_type_twistedConj F h2 hσ g γ a
  have h12 := one_dir hrel
  have h21 := one_dir ((quadTwistedConjSetoid F d 𝔫).symm hrel)
  exact ⟨⟨h12.1, h21.1⟩, ⟨h12.2.1, h21.2.1⟩, ⟨h12.2.2, h21.2.2⟩⟩

omit [NumberField F] [NumberField.IsTotallyReal F] in
/-- **Convention bridge.** `σ(γ)` has the same norm data as `γ`: its twisted norm `σ(γ) γ` is
`γ⁻¹ (γ σ(γ)) γ`. -/
theorem isQuadTwistedNormData_sigma {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {γ : GL (Fin 2) (quadExtField F d)} {t D : F} (hd : IsQuadTwistedNormData F d γ t D) :
    IsQuadTwistedNormData F d (quadSigmaGL2 F d γ) t D := by
  have hN : quadTwistedNormGL2 F d (quadSigmaGL2 F d γ) =
      γ⁻¹ * quadTwistedNormGL2 F d γ * γ⁻¹⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) 1 := by
    simp only [quadTwistedNormGL2, quadSigmaGL2_involutive F hσ, map_one]
    group
  simpa using hd.of_conj_scalar F hN (map_one _)

end Lib.HilbertGalois
