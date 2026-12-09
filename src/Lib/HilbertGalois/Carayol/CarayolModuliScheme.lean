module

public import Lib.Cohomology.Etale.EllAdicCohomology
public import Lib.General.Geometry.EtaleCharts
public import Lib.General.Geometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Lib.General.Geometry.GaloisCovers
import Lib.PadicComparison.Primitive.ComparisonTheorem
import Mathlib.RingTheory.Henselian

/-!
# Smooth proper 1-dimensional integral Carayol Shimura curve `M_{D, E_d}`

Packages the projective smooth 1-dimensional integral curve `M_{D, E_d} → Spec R` (compact
division-algebra Shimura curve with zero cusps), wires it directly to
`Lib.PadicComparison.Primitive.ComparisonTheorem` (`finite_padic_cohomology` and
`continuous_galoisAction`), and transfers smoothness along Galois level covers via
`Lib.General.Geometry.GaloisCovers.IsGaloisCovering.smoothOfRelativeDimension_baseChange`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField ModuleCat.Algebra
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

/-- Smooth projective 1-dimensional integral Shimura curve datum over `Spec R` (`R ⊆ E` a
subalgebra of `E` containing `𝓞 E`). -/
structure CarayolModuliCurveDatum (E : Type) [Field E] [NumberField E]
    (R : Subalgebra (𝓞 E) E) where
  /-- The Shimura curve `M` over `Spec R`. -/
  curve : Over (Spec (CommRingCat.of R))
  /-- `M` is smooth of relative dimension `1` over `Spec R`. -/
  smooth_curve : SmoothOfRelativeDimension 1 curve.hom
  /-- `M` is proper over `Spec R` (compact division-algebra Shimura curve, zero cusps). -/
  [proper_curve : IsProper curve.hom]
  /-- `M` admits a projective embedding over `Spec R`. -/
  [projective_curve : New.Variety.HasProjEmbedding curve.hom]
  /-- `M` is reduced. -/
  [reduced_curve : AlgebraicGeometry.IsReduced curve.left]
  /-- `M` is charted (built from charts étale over tori) over `R`. -/
  [charted_curve : New.Variety.IsCharted curve (CommRingCat.of R)]

attribute [instance] CarayolModuliCurveDatum.proper_curve CarayolModuliCurveDatum.projective_curve
  CarayolModuliCurveDatum.reduced_curve CarayolModuliCurveDatum.charted_curve

section ModuliCurveProperties

variable {E : Type} [Field E] [NumberField E] {R : Subalgebra (𝓞 E) E}
  (M : CarayolModuliCurveDatum E R)

/-- `M.curve` is separated over `Spec R`. -/
theorem CarayolModuliCurveDatum.isSeparated :
    IsSeparated M.curve.hom := by
  infer_instance

/-- `M.curve` is smooth over `Spec R`. -/
theorem CarayolModuliCurveDatum.smooth :
    Smooth M.curve.hom := by
  exact M.smooth_curve.smooth

/-- `M.curve` is locally of finite type over `Spec R`. -/
theorem CarayolModuliCurveDatum.locallyOfFiniteType :
    LocallyOfFiniteType M.curve.hom := by
  infer_instance

/-- The underlying topological space of `M.curve` is compact. -/
theorem CarayolModuliCurveDatum.compactSpace :
    CompactSpace M.curve.left := by
  exact QuasiCompact.compactSpace_of_compactSpace M.curve.hom

/-- For any prime `ℓ` and charting of `M.curve` over `New.Ω`, the `ℓ`-adic cohomology
`H^n(M_Ω, ℚ_ℓ)` is finite-dimensional over `ℚ_ℓ`. -/
theorem CarayolModuliCurveDatum.finite_ellAdicCohom {ℓ : ℕ} [New.ThePrime ℓ] [Algebra E New.Ω]
    [New.Variety.IsCharted M.curve (CommRingCat.of New.Ω)] (n : ℕ) :
    Module.Finite ℚ_[ℓ]
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op M.curve)) := by
  infer_instance

/-- For any prime `ℓ` and charting of `M.curve` over `New.Ω`, the `Gal(New.Ω/E)`-action on
`H^n(M_Ω, ℚ_ℓ)` is continuous along every `ℚ_ℓ`-linear projection to `Fin N → PadicAlgCl ℓ`. -/
theorem CarayolModuliCurveDatum.continuous_galoisAction {ℓ : ℕ} [New.ThePrime ℓ] [Algebra E New.Ω]
    [New.Variety.IsCharted M.curve (CommRingCat.of New.Ω)] (n : ℕ)
    (x : (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op M.curve))
    {N : ℕ}
    (l : (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op M.curve) →ₗ[ℚ_[ℓ]]
      Fin N → PadicAlgCl ℓ) :
    Continuous fun g : Gal(New.Ω/E) ↦
      l (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
        Gal(New.Ω/E) M.curve n g x) := by
  exact New.Variety.ellAdicCohom.continuous_galoisAction n E x l

/-- Any finite Galois level cover `π : W ⟶ M.curve` (with `W` proper and reduced over `Spec R`)
has smooth 1-dimensional generic fibre over any field `K` of characteristic `0` extending `R`. -/
theorem CarayolModuliCurveDatum.galoisCover_smooth_baseChange
    {W : Over (Spec (CommRingCat.of R))} [IsProper W.hom] [AlgebraicGeometry.IsReduced W.left]
    {Δ : FiniteGrp} {α : Δ →* CategoryTheory.End W} {π : W ⟶ M.curve}
    (hcov : New.Variety.IsGaloisCovering π α)
    (K : Type) [Field K] [CharZero K] [Algebra R K] :
    SmoothOfRelativeDimension 1
      (Limits.pullback.snd W.hom (Spec.map (CommRingCat.ofHom (algebraMap R K)))) := by
  have : IsSeparated M.curve.hom := M.isSeparated
  have : SmoothOfRelativeDimension 1 M.curve.hom := M.smooth_curve
  have : FaithfulSMul (CommRingCat.of R) K :=
    (faithfulSMul_iff_algebraMap_injective (CommRingCat.of R) K).2 <|
      (injective_iff_map_eq_zero _).2 fun r hr ↦ by
      by_contra hr0
      obtain ⟨⟨a, s, hs⟩, has⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 E)) (r : E)
      have ha0 : a ≠ 0 := by
        intro ha
        have hmul : (r : E) * (s : E) = 0 := by simpa [ha] using has
        rcases mul_eq_zero.1 hmul with hrE | hsE
        · exact hr0 (Subtype.ext hrE)
        · exact mem_nonZeroDivisors_iff_ne_zero.1 hs (Subtype.ext hsE)
      have hR : r * algebraMap (𝓞 E) R s = algebraMap (𝓞 E) R a := Subtype.ext has
      have haK : algebraMap R K (algebraMap (𝓞 E) R a) = 0 := by
        rw [← hR, map_mul, hr, zero_mul]
      let f : 𝓞 E →+* K := (algebraMap R K).comp (algebraMap (𝓞 E) R)
      have h_aeval : Polynomial.eval₂ (algebraMap ℤ K) (f a) (minpoly ℤ a) = 0 := by
        have hf : f.comp (algebraMap ℤ (𝓞 E)) = algebraMap ℤ K := RingHom.ext_int _ _
        rw [← hf, ← Polynomial.hom_eval₂]
        change f (Polynomial.aeval a (minpoly ℤ a)) = 0
        rw [minpoly.aeval, map_zero]
      rw [show f a = 0 from haK, Polynomial.eval₂_at_zero, eq_intCast, Int.cast_eq_zero] at h_aeval
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.2 h_aeval
      have hq_monic : q.Monic := by
        have hm := minpoly.monic (IsIntegral.of_finite ℤ a)
        rw [hq] at hm
        exact Polynomial.monic_X.of_mul_monic_left hm
      have hq_aeval : Polynomial.aeval a q = 0 := by
        have h := minpoly.aeval ℤ a
        rw [hq, map_mul, Polynomial.aeval_X] at h
        exact (mul_eq_zero.1 h).resolve_left ha0
      have h_le : (minpoly ℤ a).natDegree ≤ q.natDegree :=
        Polynomial.natDegree_le_natDegree (minpoly.min ℤ a hq_monic hq_aeval)
      have h_deg : (minpoly ℤ a).natDegree = q.natDegree + 1 := by
        rw [hq, Polynomial.natDegree_X_mul hq_monic.ne_zero]
      omega
  exact hcov.smoothOfRelativeDimension_baseChange 1 K

end ModuliCurveProperties

end Lib.HilbertGalois.Carayol
