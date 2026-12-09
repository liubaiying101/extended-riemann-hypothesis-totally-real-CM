module

public import Lib.HilbertGalois.Quaternion.GL2EllipticOrbit
public import Lib.HilbertModularForms.Petersson.InnerProduct
import Lib.HilbertModularForms.Petersson.ProperAction
import Mathlib.Tactic.TypeStar
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField

/-!
# Hilbert quotient measure, Petersson inner product, and Poincaré Bergman kernel

Built on `Lib.HilbertModularForms.Petersson`:
* Projective arithmetic group `projGamma P 𝔫 c` with equivariant isomorphism
  `projGammaEquivPGammaAt` to `PGammaAt (K1 𝔫) (componentRep P c)`.
* Quotient measure `hilbertQuotMeasure P 𝔫 c := quotMeasureAt (K1 𝔫) (componentRep P c)` with
  unfolding theorem `orbitMeasure_unfold_hilbertHalfSpace` from `hasOrbitCutoff_PGammaAt_of_isCompact`.
* `hilbertPetersson`, `hilbertPetersson_eq_peterssonInner`, and `hilbertPetersson_self_pos`.
* `bergmanPoincareKernel`: Poincaré-averaged Bergman kernel on `ℍ^F × ℍ^F`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Projective arithmetic group `PΓ_c(𝔫) = Γ_c(𝔫) / (Γ_c(𝔫) ∩ Z_{K₁(𝔫)})`. -/
abbrev projGamma (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) : Type _ :=
  Gamma P 𝔫 c ⧸ (gl2CenterUnitsIn 𝔫).subgroupOf (Gamma P 𝔫 c)

/-- Well-defined Möbius action of `PΓ_c(𝔫)` on `HilbertHalfSpace F`. -/
instance instMulActionProjGamma (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : MulAction (projGamma P 𝔫 c) (HilbertHalfSpace F) where
  smul q z := Quotient.liftOn' q (fun γ : Gamma P 𝔫 c ↦ γ.1 • z) fun γ₁ γ₂ h ↦ by
    obtain ⟨⟨a, ha⟩, _⟩ := Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h)
    have hγ₂ : γ₂.1 = γ₁.1 * Matrix.GeneralLinearGroup.scalar (Fin 2) a := by
      have h1 : γ₁.1⁻¹ * γ₂.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) a := ha.symm
      rw [← h1, mul_inv_cancel_left]
    have hcent : Matrix.GeneralLinearGroup.scalar (Fin 2) a ∈ Subgroup.center (GL (Fin 2) F) :=
      Subgroup.mem_center_iff.mpr fun M ↦ Units.ext (Matrix.ext fun i j ↦ by
        simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])
    rw [hγ₂, mul_smul, smul_eq_self_of_mem_center hcent]
  one_smul z := one_smul (GL (Fin 2) F) z
  mul_smul q₁ q₂ z := QuotientGroup.induction_on q₁ fun γ₁ ↦
    QuotientGroup.induction_on q₂ fun γ₂ ↦ mul_smul γ₁.1 γ₂.1 z

/-- Canonical isomorphism `projGamma P 𝔫 c ≃* PGammaAt (K1 𝔫) (componentRep P c)`. -/
def projGammaEquivPGammaAt (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) :
    projGamma P 𝔫 c ≃* PGammaAt (K1 𝔫) (componentRep P c) := by
  let φ : Gamma P 𝔫 c →* PGammaAt (K1 𝔫) (componentRep P c) :=
    { toFun := fun γ ↦ ⟨pgl2Mk γ.1, γ.1, γ.2, rfl⟩
      map_one' := Subtype.ext (map_one pgl2Mk)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul pgl2Mk _ _) }
  have hsurj : Function.Surjective φ := fun ⟨q, γ, hγ, hq⟩ ↦ ⟨⟨γ, hγ⟩, Subtype.ext hq⟩
  have hker : φ.ker = (gl2CenterUnitsIn 𝔫).subgroupOf (Gamma P 𝔫 c) := by
    ext γ
    simp only [MonoidHom.mem_ker, Subtype.ext_iff, φ, MonoidHom.coe_mk, OneHom.coe_mk,
      OneMemClass.coe_one, pgl2Mk, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      Subgroup.mem_subgroupOf]
    constructor
    · intro hcent
      obtain ⟨a, ha⟩ := mem_center_GL2_isScalar hcent
      refine ⟨⟨a, ha.symm⟩, ?_⟩
      obtain ⟨_, u, hu, hu_eq⟩ := γ.2
      have hcomm : componentRep P c * diagEmb γ.1 = diagEmb γ.1 * componentRep P c := by
        rw [ha]; apply Units.ext; ext i j
        simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal,
          Matrix.diagonal_mul, mul_comm]
      have h1 : componentRep P c * u * (componentRep P c)⁻¹ = diagEmb γ.1 := hu_eq
      have h2 : componentRep P c * u = diagEmb γ.1 * componentRep P c := by rw [← h1]; group
      have hdu : diagEmb γ.1 = u := mul_left_cancel (a := componentRep P c) (hcomm.trans h2.symm)
      show diagEmb γ.1 ∈ K1 𝔫
      rwa [hdu]
    · rintro ⟨⟨a, ha⟩, _⟩
      rw [← ha]
      exact Subgroup.mem_center_iff.mpr fun M ↦ Units.ext (Matrix.ext fun i j ↦ by
        simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)

theorem projGammaEquivPGammaAt_smul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (q : projGamma P 𝔫 c) (z : HilbertHalfSpace F) :
    (projGammaEquivPGammaAt P 𝔫 c q) • z = q • z := by
  induction q using QuotientGroup.induction_on with
  | H γ =>
    change (pgl2Mk γ.1 : PGL2 F) • z = γ.1 • z
    exact pgl2Mk_smul γ.1 z

/-- Quotient measure on `PΓ_c(𝔫) \ ℍ^F`, wired directly to `T-NEWF`'s `quotMeasureAt`. -/
def hilbertQuotMeasure (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    Measure (HilbertHalfSpace F) :=
  quotMeasureAt (K1 𝔫) (componentRep P c)

/-- Unfolding an integrable function on `ℍ^F` along `projGamma P 𝔫 c` and `hilbertQuotMeasure`. -/
theorem orbitMeasure_unfold_hilbertHalfSpace (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) {G : HilbertHalfSpace F → ℂ} (hG : Integrable G volume) :
    Integrable (fun w : HilbertHalfSpace F ↦ ∑' δ : projGamma P 𝔫 c, G (δ • w))
      (hilbertQuotMeasure P 𝔫 c) ∧
      (∀ᵐ w ∂(hilbertQuotMeasure P 𝔫 c), Summable fun δ : projGamma P 𝔫 c ↦ G (δ • w)) ∧
      ∫ w : HilbertHalfSpace F, (∑' δ : projGamma P 𝔫 c, G (δ • w)) ∂(hilbertQuotMeasure P 𝔫 c) =
        ∫ w : HilbertHalfSpace F, G w ∂volume := by
  let Γ := PGammaAt (K1 𝔫) (componentRep P c)
  let _ : MeasurableSpace Γ := ⊤
  have : Countable Γ := countable_PGammaAt (K1 𝔫) (componentRep P c)
  have : MeasurableSMul₂ Γ (HilbertHalfSpace F) :=
    ⟨measurable_from_prod_countable_right fun q ↦ by
      obtain ⟨γ, _, hγ⟩ := q.2; refine measurable_pi_iff.mpr fun w ↦ ?_
      have hact : (fun z : HilbertHalfSpace F ↦ (q • z) w) = fun z ↦ toGLReal w γ • z w :=
        funext fun z ↦ by change (q.1 • z) w = _; rw [← hγ, pgl2Mk_smul, HilbertModularForms.smul_apply]
      change Measurable fun z : HilbertHalfSpace F ↦ (q • z) w
      rw [hact]; exact (continuous_const_smul (toGLReal w γ)).measurable.comp (measurable_pi_apply w)⟩
  have : SMulInvariantMeasure Γ (HilbertHalfSpace F) volume :=
    ⟨fun q _ hs ↦ (measurePreserving_smul_PGL2 q.1).measure_preimage hs.nullMeasurableSet⟩
  have : HasOrbitCutoff (Measure.count : Measure Γ) (HilbertHalfSpace F) :=
    hasOrbitCutoff_PGammaAt_of_isCompact (isCompact_level1 F 𝔫.1) (componentRep P c)
  have : SFinite (hilbertQuotMeasure P 𝔫 c) :=
    inferInstanceAs (SFinite (Measure.cutoffMeasure _ _))
  have hmp : MeasurePreserving (fun p : HilbertHalfSpace F × Γ ↦ p.2 • p.1)
      ((hilbertQuotMeasure P 𝔫 c).prod Measure.count) volume :=
    measurePreserving_cutoffMeasure
  have h_prod : Integrable (fun p : HilbertHalfSpace F × Γ ↦ G (p.2 • p.1))
      ((hilbertQuotMeasure P 𝔫 c).prod Measure.count) := hmp.integrable_comp_of_integrable hG
  let e := projGammaEquivPGammaAt P 𝔫 c
  have htsum_eq (w : HilbertHalfSpace F) :
      (∑' δ : projGamma P 𝔫 c, G (δ • w)) = ∑' q : Γ, G (q • w) := by
    rw [← e.toEquiv.tsum_eq (fun q : Γ ↦ G (q • w))]
    exact tsum_congr fun δ ↦ by
      change G (δ • w) = G ((projGammaEquivPGammaAt P 𝔫 c δ) • w)
      rw [projGammaEquivPGammaAt_smul]
  simp_rw [htsum_eq]
  refine ⟨integrable_tsum_of_integrable_prod_count h_prod, ?_, ?_⟩
  · filter_upwards [((integrable_prod_iff h_prod.aestronglyMeasurable).mp h_prod).1] with w hw
    have hsum : Summable (fun q : Γ ↦ G (q • w)) := (hasSum_integral_count hw).summable
    exact (e.toEquiv.summable_iff.mpr hsum).congr fun δ ↦ by
      change G ((projGammaEquivPGammaAt P 𝔫 c δ) • w) = G (δ • w)
      rw [projGammaEquivPGammaAt_smul]
  · rw [← integral_prod_count_eq_integral_tsum h_prod, ← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hG.aestronglyMeasurable)]

/-- Adelic Hilbert Petersson inner product on `S_k(K₁(𝔫))` summed over `Cl⁺(F)`. -/
def hilbertPetersson (P : PolarizationData F) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (f₁ f₂ : AdelicFn F) : ℂ :=
  ∑' c : NarrowClassGroup F,
    ∫ z : HilbertHalfSpace F,
      conj (f₁ z (componentRep P c)) * f₂ z (componentRep P c) * ((prodIm z) ^ k : ℂ)
        ∂(hilbertQuotMeasure P 𝔫 c)

/-- Agreement of `hilbertPetersson` with `T-NEWF`'s proved `peterssonInner`. -/
theorem hilbertPetersson_eq_peterssonInner (P : PolarizationData F) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    {f₁ f₂ : AdelicFn F} (hf₁ : f₁ ∈ CuspForms (k : ℤ) (K1 𝔫))
    (hf₂ : f₂ ∈ CuspForms (k : ℤ) (K1 𝔫)) :
    hilbertPetersson P k 𝔫 f₁ f₂ = peterssonInner (k : ℤ) 𝔫 ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ := by
  let _ : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  rw [peterssonInner_eq_sum_narrowClass P (k : ℤ) 𝔫 ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩,
    hilbertPetersson, tsum_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1; funext z
  simp [peterssonIntegrand, prodIm]

/-- Positive definiteness of `hilbertPetersson` on `CuspForms (k : ℤ) (K1 𝔫)`. -/
theorem hilbertPetersson_self_pos (P : PolarizationData F) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    {f : AdelicFn F} (hf : f ∈ CuspForms (k : ℤ) (K1 𝔫)) (hne : f ≠ 0) :
    0 < (hilbertPetersson P k 𝔫 f f).re := by
  rw [hilbertPetersson_eq_peterssonInner P k 𝔫 hf hf]
  exact (peterssonInner_pos_def ⟨f, hf⟩ fun h ↦ hne (congrArg Subtype.val h)).1

/-- Poincaré-averaged Bergman kernel `K_{k, φ}^{(c, c')}(z, w)` on `ℍ^F × ℍ^F`. -/
def bergmanPoincareKernel (P : PolarizationData F) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) (c c' : NarrowClassGroup F)
    (z w : HilbertHalfSpace F) : ℂ :=
  ∑' γ : GL2Plus F ⧸ (gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F),
    φ ((componentRep P c)⁻¹ * diagEmb γ.out.1 * componentRep P c') *
      bergmanKernel F k z (γ.out.1 • w) * conj (automorphyFactor (k : ℤ) γ.out.1 w)

end Lib.HilbertGalois
