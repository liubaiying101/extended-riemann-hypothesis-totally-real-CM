module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1AffineKunneth
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1CechPullback
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH0FieldDim
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1Kunneth
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Degree-1 Primitivity and `(p, 1)` External Cup Injectivity for Abelian Schemes

For an abelian scheme `A` over `Spec K` (`K` any field, including `char K = 2`), proves:
1. `abelian_pullbackHom_mul_degree_one`: `m^*(x) = p₁^*(x) + p₂^*(x)` for all `x ∈ H¹(A, 𝒪_A)`.
2. `abelian_externalCup_injective`: `a ⊗ b ↦ p₁^*(e_p a) ∪ p₂^*(e_1 b)` is injective on
   `H^p(U, 𝒪_A) ⊗[K] H¹(U, 𝒪_A) →ₗ[K] H^{p+1}(A ×_K A, 𝒪)`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry TopologicalSpace Opposite
open scoped TensorProduct
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open AlgebraicGeometry.Scheme.Modules MonObj

universe u

namespace Lib.HilbertModularForms.Geometry.Crystalline

section AbelianConsequences

variable (K : Type u) [Field K] (A : AbelianScheme (Spec (.of K)))

@[expose, instance_reducible] def abelianOver : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩

theorem abelian_nonempty : Nonempty A.toScheme := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal K
  exact ⟨A.zeroSection.base ⟨m, hm.isPrime⟩⟩

theorem abelian_compactSpace : CompactSpace A.toScheme := by
  let _ := abelianOver K A
  have : QuasiCompact A.toOver.hom := inferInstance
  have hcp : IsCompact (A.toOver.hom ⁻¹ᵁ (⊤ : Opens (Spec (.of K)))).1 :=
    (A.toOver.hom).isCompact_preimage (isCompact_univ : IsCompact (⊤ : Opens (Spec (.of K))).1)
  exact ⟨by simpa using hcp⟩

theorem abelian_isSeparated :
    letI := abelianOver K A
    IsSeparated (A.toScheme ↘ Spec (.of K)) :=
  inferInstanceAs (IsSeparated A.toOver.hom)

/-- Multiplication morphism `A ×_K A ⟶ A` over `Spec K`. -/
def abelianMul :
    letI := abelianOver K A
    prodScheme K A.toScheme A.toScheme ⟶ A.toScheme :=
  μ[A.toOver].left

theorem abelianMul_isOver :
    letI := abelianOver K A
    (abelianMul K A).IsOver (Spec (.of K)) := by
  let _ := abelianOver K A
  exact ⟨μ[A.toOver].w⟩

private def abelianInL :
    letI := abelianOver K A
    A.toScheme ⟶ prodScheme K A.toScheme A.toScheme :=
  letI := abelianOver K A
  ((ρ_ A.toOver).inv ≫ (𝟙 A.toOver ⊗ₘ η[A.toOver])).left

private def abelianInR :
    letI := abelianOver K A
    A.toScheme ⟶ prodScheme K A.toScheme A.toScheme :=
  letI := abelianOver K A
  ((λ_ A.toOver).inv ≫ (η[A.toOver] ⊗ₘ 𝟙 A.toOver)).left

private lemma abelianInL_isOver :
    letI := abelianOver K A
    (abelianInL K A).IsOver (Spec (.of K)) := by
  let _ := abelianOver K A
  exact ⟨((ρ_ A.toOver).inv ≫ (𝟙 A.toOver ⊗ₘ η[A.toOver])).w⟩

private lemma abelianInR_isOver :
    letI := abelianOver K A
    (abelianInR K A).IsOver (Spec (.of K)) := by
  let _ := abelianOver K A
  exact ⟨((λ_ A.toOver).inv ≫ (η[A.toOver] ⊗ₘ 𝟙 A.toOver)).w⟩

private lemma abelianInL_mul :
    letI := abelianOver K A
    abelianInL K A ≫ abelianMul K A = 𝟙 A.toScheme := by
  let _ := abelianOver K A
  change Over.Hom.left (((ρ_ A.toOver).inv ≫ (𝟙 A.toOver ⊗ₘ η[A.toOver])) ≫ μ[A.toOver]) =
    Over.Hom.left (𝟙 A.toOver)
  rw [Category.assoc, MonObj.mul_one_hom, Iso.inv_hom_id_assoc]

private lemma abelianInR_mul :
    letI := abelianOver K A
    abelianInR K A ≫ abelianMul K A = 𝟙 A.toScheme := by
  let _ := abelianOver K A
  change Over.Hom.left (((λ_ A.toOver).inv ≫ (η[A.toOver] ⊗ₘ 𝟙 A.toOver)) ≫ μ[A.toOver]) =
    Over.Hom.left (𝟙 A.toOver)
  rw [Category.assoc, MonObj.one_mul_hom, Iso.inv_hom_id_assoc]

private lemma abelianInL_fst :
    letI := abelianOver K A
    abelianInL K A ≫ prodFst K A.toScheme A.toScheme = 𝟙 A.toScheme := by
  let _ := abelianOver K A
  change Over.Hom.left (((ρ_ A.toOver).inv ≫ (𝟙 A.toOver ⊗ₘ η[A.toOver])) ≫ fst A.toOver A.toOver) =
    Over.Hom.left (𝟙 A.toOver)
  simp

private lemma abelianInL_snd :
    letI := abelianOver K A
    abelianInL K A ≫ prodSnd K A.toScheme A.toScheme = A.toOver.hom ≫ A.zeroSection := by
  let _ := abelianOver K A
  change Over.Hom.left (((ρ_ A.toOver).inv ≫ (𝟙 A.toOver ⊗ₘ η[A.toOver])) ≫ snd A.toOver A.toOver) =
    Over.Hom.left (toUnit A.toOver ≫ η[A.toOver])
  simp

private lemma abelianInR_fst :
    letI := abelianOver K A
    abelianInR K A ≫ prodFst K A.toScheme A.toScheme = A.toOver.hom ≫ A.zeroSection := by
  let _ := abelianOver K A
  change Over.Hom.left (((λ_ A.toOver).inv ≫ (η[A.toOver] ⊗ₘ 𝟙 A.toOver)) ≫ fst A.toOver A.toOver) =
    Over.Hom.left (toUnit A.toOver ≫ η[A.toOver])
  simp

private lemma abelianInR_snd :
    letI := abelianOver K A
    abelianInR K A ≫ prodSnd K A.toScheme A.toScheme = 𝟙 A.toScheme := by
  let _ := abelianOver K A
  change Over.Hom.left (((λ_ A.toOver).inv ≫ (η[A.toOver] ⊗ₘ 𝟙 A.toOver)) ≫ snd A.toOver A.toOver) =
    Over.Hom.left (𝟙 A.toOver)
  simp

private lemma abelian_h0_eq_smul (u : Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) :
    letI := abelianOver K A
    letI : Nonempty A.toScheme := abelian_nonempty K A
    letI : CompactSpace A.toScheme := abelian_compactSpace K A
    letI : IsSeparated (A.toScheme ↘ Spec (.of K)) := abelian_isSeparated K A
    letI : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) :=
      cohomologyBaseModule K A.toScheme _ 0
    ∃ c : K, u = c • cohomologyOne K A.toScheme := by
  let _ := abelianOver K A
  have := abelian_nonempty K A
  have := abelian_compactSpace K A
  have := abelian_isSeparated K A
  let : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) :=
    cohomologyBaseModule K A.toScheme _ 0
  have h1 : Module.finrank K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) = 1 :=
    finrank_cohomology_zero_abelian_field K A
  have hne : cohomologyOne K A.toScheme ≠ 0 := cohomologyOne_ne_zero K A.toScheme
  have htop : K ∙ cohomologyOne K A.toScheme = ⊤ :=
    (finrank_eq_one_iff_of_ne_zero (cohomologyOne K A.toScheme) hne).mp h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Submodule.eq_top_iff'.mp htop u)
  exact ⟨c, hc.symm⟩

/-- Primitivity in degree 1: `m^*(x) = p₁^*(x) + p₂^*(x)` for all `x ∈ H¹(A, 𝒪_A)`. -/
theorem abelian_pullbackHom_mul_degree_one
    (x : Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :
    letI := abelianOver K A
    letI : CompactSpace A.toScheme := abelian_compactSpace K A
    letI : IsSeparated (A.toScheme ↘ Spec (.of K)) := abelian_isSeparated K A
    letI : CompactSpace (prodScheme K A.toScheme A.toScheme) :=
      compactSpace_prodScheme K A.toScheme A.toScheme
    letI : IsSeparated (prodScheme K A.toScheme A.toScheme ↘ Spec (.of K)) :=
      inferInstance
    letI := abelianMul_isOver K A
    letI : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
      cohomologyBaseModule K A.toScheme _ 1
    letI : Module K (Cohomology (SheafOfModules.unit (prodScheme K A.toScheme A.toScheme).ringCatSheaf) 1) :=
      cohomologyBaseModule K (prodScheme K A.toScheme A.toScheme) _ 1
    cechPullbackHom K (abelianMul K A) 1 x =
      cechPullbackHom K (prodFst K A.toScheme A.toScheme) 1 x +
        cechPullbackHom K (prodSnd K A.toScheme A.toScheme) 1 x := by
  let _ := abelianOver K A
  have := abelian_nonempty K A
  have := abelian_compactSpace K A
  have := abelian_isSeparated K A
  have := compactSpace_prodScheme K A.toScheme A.toScheme
  have := abelianMul_isOver K A
  have := abelianInL_isOver K A
  have := abelianInR_isOver K A
  let : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) :=
    cohomologyBaseModule K A.toScheme _ 0
  let : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
    cohomologyBaseModule K A.toScheme _ 1
  let : Module K (Cohomology (SheafOfModules.unit (prodScheme K A.toScheme A.toScheme).ringCatSheaf) 0) :=
    cohomologyBaseModule K (prodScheme K A.toScheme A.toScheme) _ 0
  let : Module K (Cohomology (SheafOfModules.unit (prodScheme K A.toScheme A.toScheme).ringCatSheaf) 1) :=
    cohomologyBaseModule K (prodScheme K A.toScheme A.toScheme) _ 1
  let E := kunnethCechEquiv K A.toScheme A.toScheme 1
  let e0 := cechCohomologyLinearEquiv K A.toScheme (canonCover A.toScheme)
    (canonCover_affine K A.toScheme) (canonCover_iSup A.toScheme) 0
  let e1 := cechCohomologyLinearEquiv K A.toScheme (canonCover A.toScheme)
    (canonCover_affine K A.toScheme) (canonCover_iSup A.toScheme) 1
  let w := E.symm (cechPullbackHom K (abelianMul K A) 1 x)
  have h1 : ∀ z : ((cechAlgebraComplex (canonCover A.toScheme)
        (structureAlgPresheaf K A.toScheme)).homology 0) ⊗[K]
      ((cechAlgebraComplex (canonCover A.toScheme)
        (structureAlgPresheaf K A.toScheme)).homology 1),
      ∃ b : Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1,
        E (DirectSum.lof K (Finset.antidiagonal 1) _ ⟨(0, 1), Finset.mem_antidiagonal.mpr rfl⟩ z) =
          cechPullbackHom K (prodSnd K A.toScheme A.toScheme) 1 b := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
        obtain ⟨c, hc⟩ := abelian_h0_eq_smul K A (e0 a)
        refine ⟨c • e1 b, ?_⟩
        change E (DirectSum.of _ ⟨(0, 1), Finset.mem_antidiagonal.mpr rfl⟩ (a ⊗ₜ[K] b)) = _
        rw [kunnethCechEquiv_apply_tmul K A.toScheme A.toScheme (rfl : 0 + 1 = 1) a b]
        change cohomologyCup K (prodScheme K A.toScheme A.toScheme) 0 1 1 rfl
            (cechPullbackHom K (prodFst K A.toScheme A.toScheme) 0 (e0 a))
            (cechPullbackHom K (prodSnd K A.toScheme A.toScheme) 1 (e1 b)) = _
        rw [hc, _root_.map_smul, cechPullbackHom_one, _root_.map_smul, LinearMap.smul_apply,
          cohomologyOne_cup, _root_.map_smul]
    | add z₁ z₂ h₁ h₂ =>
        obtain ⟨b₁, hb₁⟩ := h₁
        obtain ⟨b₂, hb₂⟩ := h₂
        refine ⟨b₁ + b₂, ?_⟩
        rw [map_add, map_add, hb₁, hb₂, map_add]
  have h2 : ∀ z : ((cechAlgebraComplex (canonCover A.toScheme)
        (structureAlgPresheaf K A.toScheme)).homology 1) ⊗[K]
      ((cechAlgebraComplex (canonCover A.toScheme)
        (structureAlgPresheaf K A.toScheme)).homology 0),
      ∃ a : Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1,
        E (DirectSum.lof K (Finset.antidiagonal 1) _ ⟨(1, 0), Finset.mem_antidiagonal.mpr rfl⟩ z) =
          cechPullbackHom K (prodFst K A.toScheme A.toScheme) 1 a := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
        obtain ⟨c, hc⟩ := abelian_h0_eq_smul K A (e0 b)
        refine ⟨c • e1 a, ?_⟩
        change E (DirectSum.of _ ⟨(1, 0), Finset.mem_antidiagonal.mpr rfl⟩ (a ⊗ₜ[K] b)) = _
        rw [kunnethCechEquiv_apply_tmul K A.toScheme A.toScheme (rfl : 1 + 0 = 1) a b]
        change cohomologyCup K (prodScheme K A.toScheme A.toScheme) 1 0 1 rfl
            (cechPullbackHom K (prodFst K A.toScheme A.toScheme) 1 (e1 a))
            (cechPullbackHom K (prodSnd K A.toScheme A.toScheme) 0 (e0 b)) = _
        rw [hc, _root_.map_smul, cechPullbackHom_one, _root_.map_smul, cohomologyCup_one,
          _root_.map_smul]
    | add z₁ z₂ h₁ h₂ =>
        obtain ⟨a₁, ha₁⟩ := h₁
        obtain ⟨a₂, ha₂⟩ := h₂
        refine ⟨a₁ + a₂, ?_⟩
        rw [map_add, map_add, ha₁, ha₂, map_add]
  have hw : w = DirectSum.lof K (Finset.antidiagonal 1) _
      ⟨(0, 1), Finset.mem_antidiagonal.mpr rfl⟩
      (w ⟨(0, 1), Finset.mem_antidiagonal.mpr rfl⟩) +
      DirectSum.lof K (Finset.antidiagonal 1) _
      ⟨(1, 0), Finset.mem_antidiagonal.mpr rfl⟩
      (w ⟨(1, 0), Finset.mem_antidiagonal.mpr rfl⟩) := by
    ext ⟨⟨p, q⟩, hpq⟩
    simp only [Finset.mem_antidiagonal] at hpq
    rcases (by omega : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.of_eq_of_ne]
    · simp [DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.of_eq_of_ne]
  obtain ⟨b, hb⟩ := h1 (w ⟨(0, 1), Finset.mem_antidiagonal.mpr rfl⟩)
  obtain ⟨a, ha⟩ := h2 (w ⟨(1, 0), Finset.mem_antidiagonal.mpr rfl⟩)
  have hsum : cechPullbackHom K (abelianMul K A) 1 x =
      cechPullbackHom K (prodFst K A.toScheme A.toScheme) 1 a +
        cechPullbackHom K (prodSnd K A.toScheme A.toScheme) 1 b := by
    calc cechPullbackHom K (abelianMul K A) 1 x = E w := (E.apply_symm_apply _).symm
      _ = E (DirectSum.lof K (Finset.antidiagonal 1) _ ⟨(0, 1), _⟩ _) +
          E (DirectSum.lof K (Finset.antidiagonal 1) _ ⟨(1, 0), _⟩ _) := by
          conv_lhs => rw [hw, map_add]
      _ = cechPullbackHom K (prodSnd K A.toScheme A.toScheme) 1 b +
          cechPullbackHom K (prodFst K A.toScheme A.toScheme) 1 a := by rw [hb, ha]
      _ = _ := add_comm _ _
  have : (A.toOver.hom ≫ A.zeroSection).IsOver (Spec (.of K)) := by
    rw [← abelianInL_snd K A]; infer_instance
  have : A.zeroSection.IsOver (Spec (.of K)) := ⟨by
    change A.zeroSection ≫ A.toOver.hom = _
    rw [AbelianScheme.zeroSection_comp_toOver_hom, specOverSpec_over]
    simp⟩
  have ha_eq : a = x := by
    have hL := congrArg (cechPullbackHom K (abelianInL K A) 1) hsum
    rw [← LinearMap.comp_apply, ← cechPullbackHom_comp,
      cechPullbackHom_congr K (abelianInL_mul K A) 1, cechPullbackHom_id, LinearMap.id_apply,
      map_add, ← LinearMap.comp_apply, ← cechPullbackHom_comp,
      cechPullbackHom_congr K (abelianInL_fst K A) 1, cechPullbackHom_id, LinearMap.id_apply,
      ← LinearMap.comp_apply, ← cechPullbackHom_comp,
      cechPullbackHom_congr K (abelianInL_snd K A) 1,
      cechPullbackHom_eq_zero_of_factors_through_spec K (A.toOver.hom ≫ A.zeroSection)
        A.zeroSection rfl 0,
      add_zero] at hL
    exact hL.symm
  have hb_eq : b = x := by
    have hR := congrArg (cechPullbackHom K (abelianInR K A) 1) hsum
    rw [← LinearMap.comp_apply, ← cechPullbackHom_comp,
      cechPullbackHom_congr K (abelianInR_mul K A) 1, cechPullbackHom_id, LinearMap.id_apply,
      map_add, ← LinearMap.comp_apply, ← cechPullbackHom_comp,
      cechPullbackHom_congr K (abelianInR_fst K A) 1,
      cechPullbackHom_eq_zero_of_factors_through_spec K (A.toOver.hom ≫ A.zeroSection)
        A.zeroSection rfl 0,
      zero_add, ← LinearMap.comp_apply, ← cechPullbackHom_comp,
      cechPullbackHom_congr K (abelianInR_snd K A) 1, cechPullbackHom_id, LinearMap.id_apply] at hR
    exact hR.symm
  rw [hsum, ha_eq, hb_eq]

/-- Injectivity of the external cup product on `(p, 1)` for `A ×_K A`:
`H^p(U, 𝒪_A) ⊗_K H¹(U, 𝒪_A) →ₗ[K] H^{p+1}(A ×_K A, 𝒪)`. -/
theorem abelian_externalCup_injective (p : ℕ) :
    letI := abelianOver K A
    letI : CompactSpace A.toScheme := abelian_compactSpace K A
    letI : IsSeparated (A.toScheme ↘ Spec (.of K)) := abelian_isSeparated K A
    letI : CompactSpace (prodScheme K A.toScheme A.toScheme) :=
      compactSpace_prodScheme K A.toScheme A.toScheme
    letI : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) p) :=
      cohomologyBaseModule K A.toScheme _ p
    letI : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
      cohomologyBaseModule K A.toScheme _ 1
    letI : Module K (Cohomology (SheafOfModules.unit (prodScheme K A.toScheme A.toScheme).ringCatSheaf)
      p) := cohomologyBaseModule K (prodScheme K A.toScheme A.toScheme) _ p
    letI : Module K (Cohomology (SheafOfModules.unit (prodScheme K A.toScheme A.toScheme).ringCatSheaf)
      1) := cohomologyBaseModule K (prodScheme K A.toScheme A.toScheme) _ 1
    letI : Module K (Cohomology (SheafOfModules.unit (prodScheme K A.toScheme A.toScheme).ringCatSheaf)
      (p + 1)) := cohomologyBaseModule K (prodScheme K A.toScheme A.toScheme) _ (p + 1)
    let ep := cechCohomologyLinearEquiv K A.toScheme (canonCover A.toScheme)
      (canonCover_affine K A.toScheme) (canonCover_iSup A.toScheme) p
    let e1 := cechCohomologyLinearEquiv K A.toScheme (canonCover A.toScheme)
      (canonCover_affine K A.toScheme) (canonCover_iSup A.toScheme) 1
    Function.Injective (TensorProduct.lift
      (((cohomologyCup K (prodScheme K A.toScheme A.toScheme) p 1 (p + 1) rfl).compl₂
        ((cechPullbackHom K (prodSnd K A.toScheme A.toScheme) 1).comp e1.toLinearMap)).comp
      ((cechPullbackHom K (prodFst K A.toScheme A.toScheme) p).comp ep.toLinearMap))) := by
  let _ := abelianOver K A
  have := abelian_compactSpace K A
  have := abelian_isSeparated K A
  have := compactSpace_prodScheme K A.toScheme A.toScheme
  let : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) p) :=
    cohomologyBaseModule K A.toScheme _ p
  let : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
    cohomologyBaseModule K A.toScheme _ 1
  let : Module K (Cohomology (SheafOfModules.unit (prodScheme K A.toScheme A.toScheme).ringCatSheaf)
    p) := cohomologyBaseModule K (prodScheme K A.toScheme A.toScheme) _ p
  let : Module K (Cohomology (SheafOfModules.unit (prodScheme K A.toScheme A.toScheme).ringCatSheaf)
    1) := cohomologyBaseModule K (prodScheme K A.toScheme A.toScheme) _ 1
  let : Module K (Cohomology (SheafOfModules.unit (prodScheme K A.toScheme A.toScheme).ringCatSheaf)
    (p + 1)) := cohomologyBaseModule K (prodScheme K A.toScheme A.toScheme) _ (p + 1)
  let ep := cechCohomologyLinearEquiv K A.toScheme (canonCover A.toScheme)
    (canonCover_affine K A.toScheme) (canonCover_iSup A.toScheme) p
  let e1 := cechCohomologyLinearEquiv K A.toScheme (canonCover A.toScheme)
    (canonCover_affine K A.toScheme) (canonCover_iSup A.toScheme) 1
  have hcomp : (TensorProduct.lift
      (((cohomologyCup K (prodScheme K A.toScheme A.toScheme) p 1 (p + 1) rfl).compl₂
        ((cechPullbackHom K (prodSnd K A.toScheme A.toScheme) 1).comp e1.toLinearMap)).comp
      ((cechPullbackHom K (prodFst K A.toScheme A.toScheme) p).comp ep.toLinearMap))) =
      (kunnethCechEquiv K A.toScheme A.toScheme (p + 1)).toLinearMap.comp
        (DirectSum.lof K (Finset.antidiagonal (p + 1)) _
          ⟨(p, 1), Finset.mem_antidiagonal.mpr rfl⟩) := by
    refine TensorProduct.ext' fun a b ↦ ?_
    change _ = kunnethCechEquiv K A.toScheme A.toScheme (p + 1)
      (DirectSum.of _ ⟨(p, 1), Finset.mem_antidiagonal.mpr rfl⟩ (a ⊗ₜ[K] b))
    exact (kunnethCechEquiv_apply_tmul K A.toScheme A.toScheme (rfl : p + 1 = p + 1) a b).symm
  dsimp only
  rw [hcomp]
  exact (kunnethCechEquiv K A.toScheme A.toScheme (p + 1)).injective.comp fun a b h ↦ by
    have h' := congrArg (fun f ↦ f ⟨(p, 1), Finset.mem_antidiagonal.mpr rfl⟩) h
    simpa [DirectSum.lof_eq_of] using h'

end AbelianConsequences

end Lib.HilbertModularForms.Geometry.Crystalline
