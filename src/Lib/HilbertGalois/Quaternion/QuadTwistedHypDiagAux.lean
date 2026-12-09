module

public import Lib.HilbertGalois.Quaternion.GL2Cusps
public import Lib.HilbertGalois.Quaternion.QuadTwistedGammaAction
public import Lib.HilbertGalois.Quaternion.QuadTwistedTrichotomy
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Lib.HilbertModularForms.FiniteDim.Bound
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Twisted cusp action, split-hyperbolic/mixed dichotomy, and two-cusp truncation domain

* `quadSigmaCusp`: involution `σ` on `P¹(F₀)` (`F₀ = F(√d)`), equivariant with `quadSigmaGL2`.
* `IsQuadTwistedSplitHyp` / `IsQuadTwistedMixed`: dichotomy inside `IsQuadTwistedHypAt` by
  existence of a `σ`-twisted fixed cusp `γ • κ = quadSigmaCusp F d κ`.
* `quadTwistedHypTruncDomain`: two-cusp truncation domain `{z | ∀ κ, γ • κ = σ κ → height ≤ T}`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-! ### Galois action on `P¹(F₀)` -/

/-- Galois involution `σ` acting on the cusps `P¹(F₀)`. -/
def quadSigmaCusp (d : ℕ) : P1Cusp (quadExtField F d) → P1Cusp (quadExtField F d) :=
  Quotient.map' (fun v ↦ ⟨(quadExtGalAut F d v.1.1, quadExtGalAut F d v.1.2),
    v.2.elim (fun h ↦ Or.inl fun h0 ↦ h ((quadExtGalAut F d).injective (by simpa using h0)))
      (fun h ↦ Or.inr fun h0 ↦ h ((quadExtGalAut F d).injective (by simpa using h0)))⟩)
    fun u v (h : u.1.1 * v.1.2 = v.1.1 * u.1.2) ↦ by
      change quadExtGalAut F d u.1.1 * quadExtGalAut F d v.1.2 =
        quadExtGalAut F d v.1.1 * quadExtGalAut F d u.1.2
      rw [← map_mul, ← map_mul, h]

omit [NumberField F] in
theorem quadSigmaCusp_involutive {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (κ : P1Cusp (quadExtField F d)) :
    quadSigmaCusp F d (quadSigmaCusp F d κ) = κ := by
  induction κ using Quotient.inductionOn' with
  | h v =>
    apply Quotient.sound
    change quadExtGalAut F d (quadExtGalAut F d v.1.1) * v.1.2 =
      v.1.1 * quadExtGalAut F d (quadExtGalAut F d v.1.2)
    rw [quadExtGalAut_sq F hσ, quadExtGalAut_sq F hσ]

omit [NumberField F] in
theorem quadSigmaCusp_smul {d : ℕ} (g : GL (Fin 2) (quadExtField F d))
    (κ : P1Cusp (quadExtField F d)) :
    quadSigmaCusp F d (g • κ) = quadSigmaGL2 F d g • quadSigmaCusp F d κ := by
  induction κ using Quotient.inductionOn' with
  | h v =>
    apply Quotient.sound
    change (quadExtGalAut F d (v.1.1 * g⁻¹.1 0 0 + v.1.2 * g⁻¹.1 1 0)) *
        (quadExtGalAut F d v.1.1 * (quadSigmaGL2 F d g)⁻¹.1 0 1 +
          quadExtGalAut F d v.1.2 * (quadSigmaGL2 F d g)⁻¹.1 1 1) =
      (quadExtGalAut F d v.1.1 * (quadSigmaGL2 F d g)⁻¹.1 0 0 +
          quadExtGalAut F d v.1.2 * (quadSigmaGL2 F d g)⁻¹.1 1 0) *
        (quadExtGalAut F d (v.1.1 * g⁻¹.1 0 1 + v.1.2 * g⁻¹.1 1 1))
    have hinv (i j : Fin 2) : (quadSigmaGL2 F d g)⁻¹.1 i j = quadExtGalAut F d (g⁻¹.1 i j) := by
      rw [← map_inv]; rfl
    simp only [hinv, map_add, map_mul]

omit [NumberField F] in
theorem quadSigmaCusp_cuspOfRow {d : ℕ} (σ : GL (Fin 2) (quadExtField F d)) (i : Fin 2) :
    quadSigmaCusp F d (cuspOfRow σ i) = cuspOfRow (quadSigmaGL2 F d σ) i :=
  Quotient.sound rfl

omit [NumberField F] in
theorem quadSigmaCusp_cuspOfBottomRow {d : ℕ} (σ : GL (Fin 2) (quadExtField F d)) :
    quadSigmaCusp F d (cuspOfBottomRow σ) = cuspOfBottomRow (quadSigmaGL2 F d σ) :=
  quadSigmaCusp_cuspOfRow F σ 1

omit [NumberField F] in
theorem quadSigmaCusp_cuspOfTopRow {d : ℕ} (σ : GL (Fin 2) (quadExtField F d)) :
    quadSigmaCusp F d (cuspOfTopRow σ) = cuspOfTopRow (quadSigmaGL2 F d σ) :=
  quadSigmaCusp_cuspOfRow F σ 0

omit [NumberField F] in
theorem quadTwisted_cuspOfBottomRow_fixed_iff {d : ℕ} (σ γ : GL (Fin 2) (quadExtField F d)) :
    γ • cuspOfBottomRow σ = quadSigmaCusp F d (cuspOfBottomRow σ) ↔
      (quadSigmaGL2 F d σ * γ * σ⁻¹).1 1 0 = 0 := by
  rw [quadSigmaCusp_cuspOfBottomRow, eq_comm, ← inv_smul_eq_iff]
  set σ' := quadSigmaGL2 F d σ
  have hrel : γ⁻¹ • cuspOfBottomRow σ' = cuspOfBottomRow σ ↔
      (σ'.1 1 0 * γ.1 0 0 + σ'.1 1 1 * γ.1 1 0) * σ.1 1 1 =
        σ.1 1 0 * (σ'.1 1 0 * γ.1 0 1 + σ'.1 1 1 * γ.1 1 1) := by
    change Quotient.mk (p1CuspSetoid (quadExtField F d)) (cuspRowAct γ⁻¹ _) =
      Quotient.mk (p1CuspSetoid (quadExtField F d)) _ ↔ _
    rw [Quotient.eq]; simp only [cuspRowAct, inv_inv]; rfl
  have hσinv : σ⁻¹.1 = (σ.det : quadExtField F d)⁻¹ • σ.1.adjugate := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, ← Matrix.GeneralLinearGroup.val_det_apply,
      Ring.inverse_eq_inv]
  have h00 : σ⁻¹.1 0 0 = (σ.det : quadExtField F d)⁻¹ * σ.1 1 1 := by simp [hσinv, Matrix.adjugate_fin_two]
  have h10 : σ⁻¹.1 1 0 = (σ.det : quadExtField F d)⁻¹ * (-σ.1 1 0) := by simp [hσinv, Matrix.adjugate_fin_two]
  have hentry : (σ' * γ * σ⁻¹).1 1 0 = (σ.det : quadExtField F d)⁻¹ *
      ((σ'.1 1 0 * γ.1 0 0 + σ'.1 1 1 * γ.1 1 0) * σ.1 1 1 -
        σ.1 1 0 * (σ'.1 1 0 * γ.1 0 1 + σ'.1 1 1 * γ.1 1 1)) := by
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h00, h10]; ring
  rw [hrel, hentry, mul_eq_zero, or_iff_right (inv_ne_zero σ.det.ne_zero), sub_eq_zero]

omit [NumberField F] in
theorem quadTwisted_scalar_smul_cusp {d : ℕ} (a : (quadExtField F d)ˣ)
    (κ : P1Cusp (quadExtField F d)) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) a • κ = κ := by
  induction κ using Quotient.inductionOn' with
  | h v =>
    apply Quotient.sound; change _ * _ = _ * _
    simp only [cuspRowAct, show (Matrix.GeneralLinearGroup.scalar (Fin 2) a)⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin 2) a⁻¹ from
        inv_eq_of_mul_eq_one_left (by ext i j; simp), Matrix.GeneralLinearGroup.coe_scalar]
    simp; ring

/-! ### Split-hyperbolic vs Mixed dichotomy -/

section Dichotomy

variable [NumberField.IsTotallyReal F]

/-- Twisted hyperbolic at some real place, with a `σ`-twisted fixed cusp `γ • κ = σ κ`. -/
def IsQuadTwistedSplitHyp (d : ℕ) (γ : GL (Fin 2) (quadExtField F d)) : Prop :=
  IsQuadTwistedHypAt F d γ ∧ ∃ κ : P1Cusp (quadExtField F d), γ • κ = quadSigmaCusp F d κ

/-- Twisted hyperbolic at some real place, with no `σ`-twisted fixed cusp. -/
def IsQuadTwistedMixed (d : ℕ) (γ : GL (Fin 2) (quadExtField F d)) : Prop :=
  IsQuadTwistedHypAt F d γ ∧ ¬ IsQuadTwistedSplitHyp F d γ

omit [NumberField F] in
theorem offDiag_of_isQuadTwistedMixed {d : ℕ} {γ : GL (Fin 2) (quadExtField F d)}
    (hγ : IsQuadTwistedMixed F d γ) (σ : GL (Fin 2) (quadExtField F d)) :
    (quadSigmaGL2 F d σ * γ * σ⁻¹).1 1 0 ≠ 0 := fun h0 ↦
  hγ.2 ⟨hγ.1, cuspOfBottomRow σ, (quadTwisted_cuspOfBottomRow_fixed_iff F σ γ).mpr h0⟩

theorem isQuadTwistedSplitHyp_conj_scalar {d : ℕ}
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (δ γ : GL (Fin 2) (quadExtField F d)) (a : (quadExtField F d)ˣ)
    (hγ : IsQuadTwistedSplitHyp F d γ) :
    IsQuadTwistedSplitHyp F d
      (quadSigmaGL2 F d δ * γ * δ⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) a) := by
  refine ⟨?_, ?_⟩
  · have hinv := (quadTwisted_type_twistedConj F h2 hσ (quadSigmaGL2 F d δ) γ a).2.1 hγ.1
    rwa [quadSigmaGL2_involutive F hσ] at hinv
  · obtain ⟨κ, hκ⟩ := hγ.2
    refine ⟨δ • κ, ?_⟩
    rw [mul_smul, quadTwisted_scalar_smul_cusp, mul_smul, mul_smul, inv_smul_smul, hκ,
      quadSigmaCusp_smul]

theorem isQuadTwistedSplitHyp_mul_center {d : ℕ}
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {𝔫 : (Ideal (𝓞 F))⁰} {γ z : GL (Fin 2) (quadExtField F d)}
    (hz : z ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫)) :
    IsQuadTwistedSplitHyp F d (γ * z) ↔ IsQuadTwistedSplitHyp F d γ := by
  obtain ⟨⟨a, ha⟩, _⟩ := hz; rw [← ha]
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa using isQuadTwistedSplitHyp_conj_scalar F h2 hσ 1 γ a h⟩
  simpa [mul_assoc, ← map_mul] using
    isQuadTwistedSplitHyp_conj_scalar F h2 hσ 1 (γ * Matrix.GeneralLinearGroup.scalar (Fin 2) a) a⁻¹ h

theorem isQuadTwistedSplitHyp_out_smul_iff {d : ℕ}
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup (quadExtField F d))
    (q : projGamma P₀ (quadExtLevel F d 𝔫) c) (y : QuadTwistedQuot F d 𝔫) :
    IsQuadTwistedSplitHyp F d (QuadTwistedQuot.out F (q • y)).1 ↔
      IsQuadTwistedSplitHyp F d (QuadTwistedQuot.out F y).1 := by
  have one_dir (q' : projGamma P₀ (quadExtLevel F d 𝔫) c) (y' : QuadTwistedQuot F d 𝔫)
      (hy : IsQuadTwistedSplitHyp F d (QuadTwistedQuot.out F y').1) :
      IsQuadTwistedSplitHyp F d (QuadTwistedQuot.out F (q' • y')).1 := by
    set γ' := quadTwistedConjPlus F ⟨q'.out.1, q'.out.2.1⟩ (QuadTwistedQuot.out F y')
    have hqy : q' • y' = QuadTwistedQuot.mk F 𝔫 γ' := by
      conv_lhs => rw [← QuotientGroup.out_eq' q', ← QuadTwistedQuot.mk_out F y']
      rfl
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul
      ((gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf (GL2Plus (quadExtField F d))) γ'
    have ha_mem : a.1.1 ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫) := Subgroup.mem_subgroupOf.mp a.2
    rw [show (QuadTwistedQuot.out F (q' • y')).1 = γ'.1 * a.1.1 from by rw [hqy]; exact congrArg Subtype.val ha,
      isQuadTwistedSplitHyp_mul_center F h2 hσ ha_mem]
    have hγ'_eq : γ'.1 = quadSigmaGL2 F d q'.out.1 * (QuadTwistedQuot.out F y').1 * q'.out.1⁻¹ *
        Matrix.GeneralLinearGroup.scalar (Fin 2) 1 := by
      simp [γ', quadTwistedConjPlus]
    rw [hγ'_eq]
    exact isQuadTwistedSplitHyp_conj_scalar F h2 hσ q'.out.1 (QuadTwistedQuot.out F y').1 1 hy
  exact ⟨fun h ↦ by simpa using one_dir q⁻¹ (q • y) h, one_dir q y⟩

theorem isQuadTwistedMixed_out_smul_iff {d : ℕ}
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup (quadExtField F d))
    (q : projGamma P₀ (quadExtLevel F d 𝔫) c) (y : QuadTwistedQuot F d 𝔫) :
    IsQuadTwistedMixed F d (QuadTwistedQuot.out F (q • y)).1 ↔
      IsQuadTwistedMixed F d (QuadTwistedQuot.out F y).1 := by
  have hhyp : IsQuadTwistedHypAt F d (QuadTwistedQuot.out F (q • y)).1 ↔
      IsQuadTwistedHypAt F d (QuadTwistedQuot.out F y).1 := by
    set γ' := quadTwistedConjPlus F ⟨q.out.1, q.out.2.1⟩ (QuadTwistedQuot.out F y)
    have hqy : q • y = QuadTwistedQuot.mk F 𝔫 γ' := by
      conv_lhs => rw [← QuotientGroup.out_eq' q, ← QuadTwistedQuot.mk_out F y]
      rfl
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul
      ((gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf (GL2Plus (quadExtField F d))) γ'
    have hrel : (quadTwistedConjSetoid F d 𝔫).r (QuadTwistedQuot.out F y).1
        (QuadTwistedQuot.out F (q • y)).1 := by
      refine ⟨quadSigmaGL2 F d q.out.1, ⟨a.1.1, Subgroup.mem_subgroupOf.mp a.2⟩, ?_⟩
      rw [quadSigmaGL2_involutive F hσ, hqy]; exact (congrArg Subtype.val ha).symm
    exact (quadTwisted_type_of_rel F h2 hσ 𝔫 hrel).2.1.symm
  simp only [IsQuadTwistedMixed, hhyp, isQuadTwistedSplitHyp_out_smul_iff F h2 hσ P₀ 𝔫 c q y]

end Dichotomy

/-! ### Twisted two-cusp truncation domain -/

section TruncDomain

/-- Two-cusp truncation domain `{z | ∀ κ, γ • κ = σ κ → siegelHeightCusp P₀ c z κ ≤ T}`. -/
def quadTwistedHypTruncDomain {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]
    (P₀ : PolarizationData (quadExtField F d))
    (c : NarrowClassGroup (quadExtField F d)) (γ : GL (Fin 2) (quadExtField F d)) (T : ℝ) :
    Set (HilbertHalfSpace (quadExtField F d)) :=
  {z | ∀ κ : P1Cusp (quadExtField F d), γ • κ = quadSigmaCusp F d κ →
    siegelHeightCusp P₀ c z κ ≤ T}

theorem siegelTruncSet_subset_quadTwistedHypTruncDomain {d : ℕ}
    [NumberField.IsTotallyReal (quadExtField F d)]
    (P₀ : PolarizationData (quadExtField F d))
    (c : NarrowClassGroup (quadExtField F d)) (γ : GL (Fin 2) (quadExtField F d)) (T : ℝ) :
    siegelTruncSet P₀ c T ⊆ quadTwistedHypTruncDomain F P₀ c γ T := by
  intro z hz κ _
  rw [← Quotient.out_eq κ, siegelHeightCusp_mk]
  exact hz κ.out.1.1 κ.out.1.2 κ.out.2

theorem quadTwistedHypTruncDomain_mul_center {d : ℕ}
    [NumberField.IsTotallyReal (quadExtField F d)]
    (P₀ : PolarizationData (quadExtField F d))
    (c : NarrowClassGroup (quadExtField F d)) {𝔫 : (Ideal (𝓞 F))⁰}
    {γ z : GL (Fin 2) (quadExtField F d)} (hz : z ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫))
    (T : ℝ) :
    quadTwistedHypTruncDomain F P₀ c (γ * z) T = quadTwistedHypTruncDomain F P₀ c γ T := by
  obtain ⟨⟨a, ha⟩, _⟩ := hz; rw [← ha]; ext w
  simp only [quadTwistedHypTruncDomain, Set.mem_ofPred_eq, mul_smul, quadTwisted_scalar_smul_cusp]

theorem quadTwistedHypTruncDomain_smul_iff {d : ℕ}
    [NumberField.IsTotallyReal (quadExtField F d)]
    (P₀ : PolarizationData (quadExtField F d))
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup (quadExtField F d))
    (q : projGamma P₀ (quadExtLevel F d 𝔫) c) (y : QuadTwistedQuot F d 𝔫) (T : ℝ)
    (z : HilbertHalfSpace (quadExtField F d)) :
    q • z ∈ quadTwistedHypTruncDomain F P₀ c (QuadTwistedQuot.out F (q • y)).1 T ↔
      z ∈ quadTwistedHypTruncDomain F P₀ c (QuadTwistedQuot.out F y).1 T := by
  have hq_smul : q • z = q.out.1 • z := by
    funext w; rw [HilbertModularForms.smul_apply]
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  set γ' := quadTwistedConjPlus F ⟨q.out.1, q.out.2.1⟩ (QuadTwistedQuot.out F y)
  have hqy : q • y = QuadTwistedQuot.mk F 𝔫 γ' := by
    conv_lhs => rw [← QuotientGroup.out_eq' q, ← QuadTwistedQuot.mk_out F y]
    rfl
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul
    ((gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf (GL2Plus (quadExtField F d))) γ'
  have ha_mem : a.1.1 ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫) := Subgroup.mem_subgroupOf.mp a.2
  rw [hq_smul, show (QuadTwistedQuot.out F (q • y)).1 = γ'.1 * a.1.1 from by
    rw [hqy]; exact congrArg Subtype.val ha, quadTwistedHypTruncDomain_mul_center F P₀ c ha_mem]
  have hfix (κ : P1Cusp (quadExtField F d)) :
      γ'.1 • κ = quadSigmaCusp F d κ ↔
        (QuadTwistedQuot.out F y).1 • (q.out.1⁻¹ • κ) = quadSigmaCusp F d (q.out.1⁻¹ • κ) := by
    change (quadSigmaGL2 F d q.out.1 * (QuadTwistedQuot.out F y).1 * q.out.1⁻¹) • κ =
        quadSigmaCusp F d κ ↔ _
    rw [quadSigmaCusp_smul, map_inv, mul_smul, mul_smul]
    exact ⟨fun h ↦ by simpa [← mul_smul] using congrArg ((quadSigmaGL2 F d q.out.1)⁻¹ • ·) h,
      fun h ↦ by simpa [← mul_smul] using congrArg (quadSigmaGL2 F d q.out.1 • ·) h⟩
  refine ⟨fun hz κ hκ ↦ ?_, fun hz κ hκ ↦ ?_⟩
  · simpa [siegelHeightCusp_smul P₀ (quadExtLevel F d 𝔫) c q.out.2 z κ] using
      hz (q.out.1 • κ) (by rw [hfix, inv_smul_smul]; exact hκ)
  · have h1 := hz (q.out.1⁻¹ • κ) ((hfix κ).mp hκ)
    rwa [← siegelHeightCusp_smul P₀ (quadExtLevel F d 𝔫) c q.out.2 z (q.out.1⁻¹ • κ),
      smul_inv_smul] at h1

theorem measurableSet_quadTwistedHypTruncDomain {d : ℕ}
    [NumberField.IsTotallyReal (quadExtField F d)]
    (P₀ : PolarizationData (quadExtField F d))
    (c : NarrowClassGroup (quadExtField F d)) (γ : GL (Fin 2) (quadExtField F d)) (T : ℝ) :
    MeasurableSet (quadTwistedHypTruncDomain F P₀ c γ T) := by
  have hF₀ : Countable (quadExtField F d) := by
    let b := Module.Basis.ofVectorSpace ℚ (quadExtField F d)
    have : Finite (Module.Basis.ofVectorSpaceIndex ℚ (quadExtField F d)) := Module.Finite.finite_basis b
    exact Function.Injective.countable b.equivFun.injective
  have hP1 : Countable (P1Cusp (quadExtField F d)) := Quotient.countable
  rw [show quadTwistedHypTruncDomain F P₀ c γ T =
      ⋂ κ : {κ : P1Cusp (quadExtField F d) // γ • κ = quadSigmaCusp F d κ},
        {z | siegelHeightCusp P₀ c z κ.1 ≤ T} from by ext z; simp [quadTwistedHypTruncDomain]]
  refine MeasurableSet.iInter fun κ ↦ IsClosed.measurableSet ?_
  change IsClosed {z | siegelHeightAt P₀ c z κ.1.out.1.1 κ.1.out.1.2 ≤ T}
  refine isClosed_le ?_ continuous_const
  have hprod_cont : Continuous (prodIm (F := quadExtField F d)) := by unfold prodIm; fun_prop
  have hden_cont : Continuous fun z : HilbertHalfSpace (quadExtField F d) ↦
      ∏ w : InfinitePlace (quadExtField F d),
        Complex.normSq ((realEmb w κ.1.out.1.1 : ℂ) * (z w : ℂ) + (realEmb w κ.1.out.1.2 : ℂ)) := by
    fun_prop
  have hden_ne (z : HilbertHalfSpace (quadExtField F d)) :
      ∏ w : InfinitePlace (quadExtField F d),
        Complex.normSq ((realEmb w κ.1.out.1.1 : ℂ) * (z w : ℂ) + (realEmb w κ.1.out.1.2 : ℂ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun w _ ↦ (Complex.normSq_pos.mpr ?_).ne'
    intro h0; rcases κ.1.out.2 with hx | hy
    · have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, UpperHalfPlane.coe_im, Complex.zero_im] at him
      exact mul_ne_zero ((map_ne_zero (realEmb w)).mpr hx) (z w).im_pos.ne' him
    · have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, UpperHalfPlane.coe_im, Complex.zero_im] at him
      have hx0 : realEmb w κ.1.out.1.1 = 0 := (mul_eq_zero.mp him).resolve_right (z w).im_pos.ne'
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        hx0, zero_mul, sub_self, zero_add, Complex.zero_re] at hre
      exact (map_ne_zero (realEmb w)).mpr hy hre
  exact (hprod_cont.mul continuous_const).div hden_cont hden_ne

end TruncDomain

section StabHelpers

omit [Algebra F New.Ω] [NumberField F] in
lemma tp_pos_qths [NumberField.IsTotallyReal F]
    (ε : NumberField.totallyPositiveIntegerUnits (K := F)) (τ : InfinitePlace F) :
    0 < realEmb τ ((ε.1 : 𝓞 F) : F) :=
  NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp ε.2) τ (IsTotallyReal.isReal τ)

omit [Algebra F New.Ω] in
lemma sum_log_tpUnit_qths [NumberField.IsTotallyReal F]
    (ε : NumberField.totallyPositiveIntegerUnits (K := F)) :
    ∑ τ : InfinitePlace F, Real.log (realEmb τ ((ε.1 : 𝓞 F) : F)) = 0 := by
  have h1 : |(∏ τ : InfinitePlace F, realEmb τ ((ε.1 : 𝓞 F) : F))| = 1 := by
    rw [Lib.HilbertModularForms.prod_realEmb_eq_norm, show (Algebra.norm ℚ ((ε.1 : 𝓞 F) : F) : ℚ) =
      (Algebra.norm ℤ (ε.1 : 𝓞 F) : ℚ) from (Algebra.coe_norm_int (ε.1 : 𝓞 F)).symm]
    rcases Int.isUnit_iff.mp (ε.1.isUnit.map (Algebra.norm ℤ)) with h | h <;> simp [h]
  rw [abs_of_pos (Finset.prod_pos fun τ _ ↦ tp_pos_qths F ε τ)] at h1
  rw [← Real.log_prod fun τ _ ↦ (tp_pos_qths F ε τ).ne', h1, Real.log_one]

omit [NumberField F] in
lemma realEmb_algebraMap_comap_qths {d : ℕ} [NumberField.IsTotallyReal F]
    [NumberField.IsTotallyReal (quadExtField F d)] (w : InfinitePlace (quadExtField F d)) (x : F) :
    realEmb w (algebraMap F (quadExtField F d) x) = realEmb (w.comap (algebraMap F (quadExtField F d))) x := by
  apply Complex.ofReal_injective
  rw [realEmb, realEmb, InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_of_isReal_apply]
  have hc : w.comap (algebraMap F (quadExtField F d)) =
      InfinitePlace.mk (w.embedding.comp (algebraMap F (quadExtField F d))) := by
    conv_lhs => rw [← InfinitePlace.mk_embedding w]; rw [InfinitePlace.comap_mk]
  rw [hc, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _)]; rfl

omit [NumberField F] in
lemma scalar_inv_comm_qths {d : ℕ} (σ : GL (Fin 2) (quadExtField F d)) (α : (quadExtField F d)ˣ) :
    σ⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) α = Matrix.GeneralLinearGroup.scalar (Fin 2) α * σ⁻¹ := by
  apply Units.ext; apply Matrix.ext; intro i j; simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm]

def posLex_qths {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) (v : ι → ℝ) : Prop :=
  ∃ i : Fin n, (∀ j < i, v (e.symm j) = 0) ∧ 0 < v (e.symm i)

lemma posLex_trichotomy_qths {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) (v : ι → ℝ) :
    (v = 0 ∧ ¬ posLex_qths e v ∧ ¬ posLex_qths e (-v)) ∨ (posLex_qths e v ∧ ¬ posLex_qths e (-v) ∧ v ≠ 0) ∨
      (posLex_qths e (-v) ∧ ¬ posLex_qths e v ∧ v ≠ 0) := by
  by_cases h0 : v = 0; · exact Or.inl ⟨h0, fun ⟨i, _, hi⟩ ↦ by simp [h0] at hi, fun ⟨i, _, hi⟩ ↦ by simp [h0] at hi⟩
  have hex : ∃ k : ℕ, ∃ hk : k < n, v (e.symm ⟨k, hk⟩) ≠ 0 := by by_contra ha; push Not at ha; exact h0 (funext fun x ↦ by simpa using ha (e x).1 (e x).2)
  let idx : Fin n := ⟨Nat.find hex, (Nat.find_spec hex).1⟩
  have hzero : ∀ j < idx, v (e.symm j) = 0 := fun j hj ↦ by by_contra hne; exact Nat.find_min hex hj ⟨j.2, hne⟩
  have hdisj (w : ι → ℝ) : posLex_qths e w → posLex_qths e (-w) → False := fun ⟨i₁, h₁, hp₁⟩ ⟨i₂, h₂, hp₂⟩ ↦ by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have := h₂ i₁ hlt; simp at this; linarith
    · simp at hp₂; linarith
    · have := h₁ i₂ hgt; simp at hp₂; linarith
  rcases lt_or_gt_of_ne (Nat.find_spec hex).2 with hneg | hpos
  · exact Or.inr (Or.inr ⟨⟨idx, fun j hj ↦ by simp [hzero j hj], by simp; linarith⟩,
      fun h ↦ hdisj v h ⟨idx, fun j hj ↦ by simp [hzero j hj], by simp; linarith⟩, h0⟩)
  · exact Or.inr (Or.inl ⟨⟨idx, hzero, hpos⟩, fun h ↦ hdisj v ⟨idx, hzero, hpos⟩ h, h0⟩)

lemma posLex_add_qths {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) {v w : ι → ℝ}
    (hv : posLex_qths e v) (hw : posLex_qths e w) : posLex_qths e (v + w) := by
  obtain ⟨i₁, h₁, hp₁⟩ := hv; obtain ⟨i₂, h₂, hp₂⟩ := hw; rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact ⟨i₁, fun j hj ↦ by simp [h₁ j hj, h₂ j (hj.trans hlt)], by simp [h₂ i₁ hlt, hp₁]⟩
  · exact ⟨i₁, fun j hj ↦ by simp [h₁ j hj, h₂ j hj], by simp; linarith⟩
  · exact ⟨i₂, fun j hj ↦ by simp [h₁ j (hj.trans hgt), h₂ j hj], by simp [h₁ i₂ hgt, hp₂]⟩

end StabHelpers

end Lib.HilbertGalois
