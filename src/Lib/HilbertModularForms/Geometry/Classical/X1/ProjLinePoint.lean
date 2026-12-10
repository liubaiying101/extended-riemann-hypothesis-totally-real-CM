module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# Coordinate Gluing for `projectiveLine.polynomialPoint`

Evaluates `projectiveLine.polynomialPoint R f i a` on `affineCoordinate R i` and proves
`polynomialPoint R f 0 (a : A) = polynomialPoint R f 1 ((a⁻¹ : Aˣ) : A)` for any unit `a : Aˣ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Classical.X1

lemma mem_preimage_polynomialChartι_of_unit {R A : Type} [CommRing R] [CommRing A]
    (f : R →+* A) (i : Fin 2) (a : Aˣ) (x : Spec (.of A)) :
    projectiveLine.polynomialPoint R f i (a : A) x ∈
      projectiveLine.polynomialChartι R i.rev ''ᵁ ⊤ := by
  have hpre : projectiveLine.polynomialChartι R i ⁻¹ᵁ
      (projectiveLine.polynomialChartι R i.rev ''ᵁ ⊤) = PrimeSpectrum.basicOpen Polynomial.X := by
    rw [Scheme.Hom.image_top_eq_opensRange, projectiveLine.opensRange_polynomialChartι]
    exact projectiveLine.polynomialChartι_preimage_basicOpen_rev R i
  rw [projectiveLine.polynomialPoint_def]
  change (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom f (a : A))) x) ∈
    projectiveLine.polynomialChartι R i ⁻¹ᵁ (projectiveLine.polynomialChartι R i.rev ''ᵁ ⊤)
  rw [hpre]
  change Polynomial.X ∉
    (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom f (a : A))) x).asIdeal
  intro hmem
  change Polynomial.eval₂RingHom f (a : A) Polynomial.X ∈ x.asIdeal at hmem
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at hmem
  exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem x.asIdeal hmem a.isUnit)

lemma awayι_image_top_eq_basicOpen (R : Type) [CommRing R] (i : Fin 2) :
    projectiveLine.awayι R i ''ᵁ ⊤ =
      Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
        (projectiveLine.coord R i) := by
  rw [Scheme.Hom.image_top_eq_opensRange]
  exact Proj.opensRange_awayι _ _ (projectiveLine.coord_mem R i) one_pos

private lemma polynomialPoint_appLE_affineCoordinate {R A : Type} [CommRing R] [CommRing A]
    (f : R →+* A) (i : Fin 2) (a : A)
    (hle : (⊤ : (Spec (.of A)).Opens) ≤ projectiveLine.polynomialPoint R f i a ⁻¹ᵁ
      Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
        (projectiveLine.coord R i)) :
    (projectiveLine.polynomialPoint R f i a).appLE
      (Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
        (projectiveLine.coord R i)) ⊤ hle
      (projectiveLine.affineCoordinate R i) = (Scheme.ΓSpecIso (.of A)).inv a := by
  let P := projectiveLine R
  let 𝒜 := SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
  let U := Proj.basicOpen 𝒜 (projectiveLine.coord R i)
  have heq : projectiveLine.awayι R i ''ᵁ ⊤ = U := awayι_image_top_eq_basicOpen R i
  have hX : P.presheaf.map (eqToHom heq).op (projectiveLine.affineCoordinate R i) =
      (projectiveLine.chartSectionsEquiv R i).symm Polynomial.X := by
    apply (projectiveLine.chartSectionsEquiv R i).injective
    rw [RingEquiv.apply_symm_apply, projectiveLine.affineCoordinate_def,
      projectiveLine.chartSectionsEquiv_awayToSection, AlgEquiv.apply_symm_apply]
  have hle_a : (⊤ : _) ≤ (projectiveLine.awayι R i) ⁻¹ᵁ U := fun x _ ↦ by
    rw [← heq]; exact ⟨x, trivial, rfl⟩
  have hsymm : (projectiveLine.awayι R i).appLE U ⊤ hle_a
      (projectiveLine.affineCoordinate R i) =
      (Scheme.ΓSpecIso _).inv (HomogeneousLocalization.Away.mk 𝒜 (projectiveLine.coord_mem R i)
        1 (projectiveLine.coord R i.rev) (projectiveLine.coord_mem R i.rev)) := by
    have h1 := congrArg (Scheme.ΓSpecIso _).inv (projectiveLine.chartSectionsEquiv_symm_X R i)
    rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply, ← hX,
      Scheme.Hom.appIso_hom'] at h1
    rw [← h1, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
  let φ := HomogeneousLocalization.Away.lift 𝒜 (projectiveLine.pointCoordinates R f i a)
    (by rw [projectiveLine.pointCoordinates_coord_self]; exact isUnit_one)
  have hpeq : projectiveLine.polynomialPoint R f i a =
      Spec.map (CommRingCat.ofHom φ) ≫ projectiveLine.awayι R i :=
    projectiveLine.polynomialPoint_eq_awayLift R f i a
  generalize hp : projectiveLine.polynomialPoint R f i a = p at hle hpeq ⊢
  subst hpeq
  let g := Spec.map (CommRingCat.ofHom φ)
  have hle' : (⊤ : (Spec (.of A)).Opens) ≤ g ⁻¹ᵁ ((projectiveLine.awayι R i) ⁻¹ᵁ U) := hle
  rw [Scheme.Hom.comp_appLE g (projectiveLine.awayι R i) U ⊤ hle,
    Scheme.Hom.app_eq_appLE (projectiveLine.awayι R i),
    ← (projectiveLine.awayι R i).appLE_map hle_a (homOfLE (le_top : (projectiveLine.awayι R i) ⁻¹ᵁ U ≤ ⊤)).op,
    Category.assoc]
  have hmap : (Spec (.of _)).presheaf.map (homOfLE (le_top : (projectiveLine.awayι R i) ⁻¹ᵁ U ≤ ⊤)).op ≫
      g.appLE ((projectiveLine.awayι R i) ⁻¹ᵁ U) ⊤ hle' = g.appTop := by
    rw [Scheme.Hom.map_appLE]; rfl
  change ((projectiveLine.awayι R i).appLE U ⊤ hle_a ≫
    ((Spec (.of _)).presheaf.map (homOfLE (le_top : (projectiveLine.awayι R i) ⁻¹ᵁ U ≤ ⊤)).op ≫
      g.appLE ((projectiveLine.awayι R i) ⁻¹ᵁ U) ⊤ hle')) (projectiveLine.affineCoordinate R i) = _
  rw [hmap, CommRingCat.comp_apply, hsymm]
  change g.appTop ((Scheme.ΓSpecIso _).inv _) = _
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
  change (Scheme.ΓSpecIso (.of A)).inv (φ (HomogeneousLocalization.Away.mk 𝒜
    (projectiveLine.coord_mem R i) 1 (projectiveLine.coord R i.rev) (projectiveLine.coord_mem R i.rev))) = _
  dsimp only [φ]
  rw [HomogeneousLocalization.Away.lift_mk]; simp [projectiveLine.pointCoordinates_coord_rev]

/-- On any `Spec A`, `[1 : a] = [a⁻¹ : 1]` in `ℙ¹_R` for every unit `a : Aˣ`. -/
theorem polynomialPoint_zero_eq_one_inv {R A : Type} [CommRing R] [CommRing A]
    (f : R →+* A) (a : Aˣ) :
    projectiveLine.polynomialPoint R f 0 (a : A) =
      projectiveLine.polynomialPoint R f 1 ((a⁻¹ : Aˣ) : A) := by
  let P := projectiveLine R
  let U₀ := Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
    (projectiveLine.coord R 0)
  let U₁ := Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
    (projectiveLine.coord R 1)
  let U₀₁ := P.basicOpen (projectiveLine.affineCoordinate R 0)
  have hU₀ : IsAffineOpen U₀ := by
    dsimp [U₀]; rw [← awayι_image_top_eq_basicOpen R 0]; exact projectiveLine.isAffineOpen_image_awayι_top R 0
  have hU₀₁_eq : U₀₁ = U₀ ⊓ U₁ :=
    (projectiveLine.basicOpen_affineCoordinate R 0).trans (Proj.basicOpen_mul _ _ _)
  have hU₀₁ : IsAffineOpen U₀₁ := hU₀.basicOpen (projectiveLine.affineCoordinate R 0)
  let p₀ := projectiveLine.polynomialPoint R f 0 (a : A)
  let p₁ := projectiveLine.polynomialPoint R f 1 ((a⁻¹ : Aˣ) : A)
  have hU₀_eq : U₀ = projectiveLine.polynomialChartι R 0 ''ᵁ ⊤ := by
    dsimp [U₀]; rw [Scheme.Hom.image_top_eq_opensRange, projectiveLine.opensRange_polynomialChartι]
  have hU₁_eq : U₁ = projectiveLine.polynomialChartι R 1 ''ᵁ ⊤ := by
    dsimp [U₁]; rw [Scheme.Hom.image_top_eq_opensRange, projectiveLine.opensRange_polynomialChartι]
  have hp₀ : Set.range p₀.base ⊆ (U₀₁ : Set P) := by
    rintro _ ⟨x, rfl⟩; rw [hU₀₁_eq]; refine ⟨?_, ?_⟩
    · rw [hU₀_eq]; refine ⟨Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom f (a : A))) x,
        trivial, ?_⟩
      simp [p₀, projectiveLine.polynomialPoint_def]
    · rw [hU₁_eq]; exact mem_preimage_polynomialChartι_of_unit f 0 a x
  have hp₁ : Set.range p₁.base ⊆ (U₀₁ : Set P) := by
    rintro _ ⟨x, rfl⟩; rw [hU₀₁_eq]; refine ⟨?_, ?_⟩
    · rw [hU₀_eq]; exact mem_preimage_polynomialChartι_of_unit f 1 a⁻¹ x
    · rw [hU₁_eq]; refine ⟨Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom f ((a⁻¹ : Aˣ) : A))) x,
        trivial, ?_⟩
      simp [p₁, projectiveLine.polynomialPoint_def]
  have hle₀ : (⊤ : (Spec (.of A)).Opens) ≤ p₀ ⁻¹ᵁ U₀₁ := fun x _ ↦ hp₀ ⟨x, rfl⟩
  have hle₁ : (⊤ : (Spec (.of A)).Opens) ≤ p₁ ⁻¹ᵁ U₀₁ := fun x _ ↦ hp₁ ⟨x, rfl⟩
  change p₀ = p₁
  rw [← p₀.toSpecΓ_SpecMap_appLE_fromSpec hU₀₁ hle₀, ← p₁.toSpecΓ_SpecMap_appLE_fromSpec hU₀₁ hle₁]
  congr 2; apply congrArg Spec.map; apply CommRingCat.hom_ext
  have hle01 : U₀₁ ≤ U₀ := P.basicOpen_le (projectiveLine.affineCoordinate R 0)
  have hle01' : U₀₁ ≤ U₁ := le_trans (le_of_eq hU₀₁_eq) inf_le_right
  let _ : Algebra Γ(P, U₀) Γ(P, U₀₁) := (P.presheaf.map (homOfLE hle01).op).hom.toAlgebra
  have hloc : IsLocalization.Away (projectiveLine.affineCoordinate R 0) Γ(P, U₀₁) :=
    hU₀.isLocalization_basicOpen (projectiveLine.affineCoordinate R 0)
  refine IsLocalization.ringHom_ext (Submonoid.powers (projectiveLine.affineCoordinate R 0)) ?_
  let e₀ := (projectiveLine.chartSectionsEquiv R 0).symm
  let i₀ : Γ(P, projectiveLine.awayι R 0 ''ᵁ ⊤) ≃+* Γ(P, U₀) :=
    (P.presheaf.mapIso (eqToIso (awayι_image_top_eq_basicOpen R 0)).op).symm.commRingCatIsoToRingEquiv
  let e₀' : Polynomial R ≃+* Γ(P, U₀) := e₀.trans i₀
  suffices hs : ((p₀.appLE U₀₁ ⊤ hle₀).hom.comp
      (P.presheaf.map (homOfLE hle01).op).hom).comp e₀'.toRingHom =
      ((p₁.appLE U₀₁ ⊤ hle₁).hom.comp
      (P.presheaf.map (homOfLE hle01).op).hom).comp e₀'.toRingHom by
    ext x
    have h := RingHom.congr_fun hs (e₀'.symm x)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply] at h
    exact h
  refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
  · have h₀ := congrArg (fun g ↦ g.appTop ((Scheme.ΓSpecIso (.of R)).inv r))
      (projectiveLine.polynomialPoint_over R f 0 (a : A))
    have h₁ := congrArg (fun g ↦ g.appTop ((Scheme.ΓSpecIso (.of R)).inv r))
      (projectiveLine.polynomialPoint_over R f 1 ((a⁻¹ : Aˣ) : A))
    have he₀ : e₀' (Polynomial.C r) = (P ↘ Spec (.of R)).appLE ⊤ U₀ le_top
        ((Scheme.ΓSpecIso (.of R)).inv r) := by
      have hc : e₀ (Polynomial.C r) = (P ↘ Spec (.of R)).appLE
          ⊤ (projectiveLine.awayι R 0 ''ᵁ ⊤) le_top ((Scheme.ΓSpecIso (.of R)).inv r) := by
        apply (projectiveLine.chartSectionsEquiv R 0).injective
        dsimp only [e₀]; rw [RingEquiv.apply_symm_apply, projectiveLine.chartSectionsEquiv_appLE,
          Iso.inv_hom_id_apply]
      change i₀ (e₀ (Polynomial.C r)) = _
      rw [hc]
      exact congrArg (· ((Scheme.ΓSpecIso (.of R)).inv r))
        ((P ↘ Spec (.of R)).appLE_map le_top (eqToHom (awayι_image_top_eq_basicOpen R 0).symm).op)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, he₀]
    have hres01 : (P ↘ Spec (.of R)).appLE ⊤ U₀ le_top ≫ P.presheaf.map (homOfLE hle01).op =
        (P ↘ Spec (.of R)).appLE ⊤ U₀₁ le_top :=
      (P ↘ Spec (.of R)).appLE_map (U := ⊤) (V := U₀) (V' := U₀₁)
        (le_top : U₀ ≤ (P ↘ Spec (.of R)) ⁻¹ᵁ ⊤) (homOfLE hle01).op
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Category.assoc, hres01]
    have hc (p : Spec (.of A) ⟶ P) (hle : ⊤ ≤ p ⁻¹ᵁ U₀₁) :
        (P ↘ Spec (.of R)).appLE ⊤ U₀₁ le_top ≫ p.appLE U₀₁ ⊤ hle =
          (p ≫ (P ↘ Spec (.of R))).appTop := by
      have htop01 : (P ↘ Spec (.of R)).appLE ⊤ ⊤ le_top ≫ P.presheaf.map (homOfLE le_top).op =
          (P ↘ Spec (.of R)).appLE ⊤ U₀₁ le_top :=
        (P ↘ Spec (.of R)).appLE_map (U := ⊤) (V := ⊤) (V' := U₀₁)
          (le_top : ⊤ ≤ (P ↘ Spec (.of R)) ⁻¹ᵁ ⊤) (homOfLE (le_top : U₀₁ ≤ ⊤)).op
      rw [← htop01, Category.assoc, p.map_appLE hle (homOfLE (le_top : U₀₁ ≤ ⊤)).op]; rfl
    change (((P ↘ Spec (.of R)).appLE ⊤ U₀₁ le_top ≫ p₀.appLE U₀₁ ⊤ hle₀))
        ((Scheme.ΓSpecIso (.of R)).inv r) =
      (((P ↘ Spec (.of R)).appLE ⊤ U₀₁ le_top ≫ p₁.appLE U₀₁ ⊤ hle₁))
        ((Scheme.ΓSpecIso (.of R)).inv r)
    rw [hc p₀ hle₀, hc p₁ hle₁, h₀, h₁]
  · have hX₀ : e₀' Polynomial.X = projectiveLine.affineCoordinate R 0 := by
      dsimp [e₀', e₀, i₀]
      have hX : P.presheaf.map (eqToHom (awayι_image_top_eq_basicOpen R 0)).op
          (projectiveLine.affineCoordinate R 0) = (projectiveLine.chartSectionsEquiv R 0).symm Polynomial.X := by
        apply (projectiveLine.chartSectionsEquiv R 0).injective
        rw [RingEquiv.apply_symm_apply, projectiveLine.affineCoordinate_def,
          projectiveLine.chartSectionsEquiv_awayToSection, AlgEquiv.apply_symm_apply]
      rw [← hX]
      change (P.presheaf.mapIso (eqToIso (awayι_image_top_eq_basicOpen R 0)).op).inv
        ((P.presheaf.mapIso (eqToIso (awayι_image_top_eq_basicOpen R 0)).op).hom
          (projectiveLine.affineCoordinate R 0)) = _
      rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hX₀]
    have hmul := projectiveLine.affineCoordinate_res_mul R U₀₁ hle01 hle01'
    have hlhs : (p₀.appLE U₀₁ ⊤ hle₀) (P.presheaf.map (homOfLE hle01).op
        (projectiveLine.affineCoordinate R 0)) = (Scheme.ΓSpecIso (.of A)).inv (a : A) := by
      have hle0 : (⊤ : (Spec (.of A)).Opens) ≤ p₀ ⁻¹ᵁ U₀ := fun x _ ↦ hU₀_eq ▸
        ⟨Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom f (a : A))) x, trivial,
          by simp [p₀, projectiveLine.polynomialPoint_def]⟩
      rw [← CommRingCat.comp_apply, p₀.map_appLE hle₀ (homOfLE hle01).op]
      exact polynomialPoint_appLE_affineCoordinate f 0 (a : A) hle0
    have hrhs_inv : (p₁.appLE U₀₁ ⊤ hle₁) (P.presheaf.map (homOfLE hle01').op
        (projectiveLine.affineCoordinate R 1)) = (Scheme.ΓSpecIso (.of A)).inv ((a⁻¹ : Aˣ) : A) := by
      have hle1 : (⊤ : (Spec (.of A)).Opens) ≤ p₁ ⁻¹ᵁ U₁ := fun x _ ↦ hU₁_eq ▸
        ⟨Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom f ((a⁻¹ : Aˣ) : A))) x, trivial,
          by simp [p₁, projectiveLine.polynomialPoint_def]⟩
      rw [← CommRingCat.comp_apply, p₁.map_appLE hle₁ (homOfLE hle01').op]
      exact polynomialPoint_appLE_affineCoordinate f 1 ((a⁻¹ : Aˣ) : A) hle1
    have hmulA := congrArg (p₁.appLE U₀₁ ⊤ hle₁) hmul
    rw [map_mul, map_one, hrhs_inv] at hmulA
    rw [hlhs]; symm
    have hunit : (Scheme.ΓSpecIso (.of A)).inv ((a⁻¹ : Aˣ) : A) *
        (Scheme.ΓSpecIso (.of A)).inv (a : A) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rw [← mul_one ((p₁.appLE U₀₁ ⊤ hle₁) (P.presheaf.map (homOfLE hle01).op
      (projectiveLine.affineCoordinate R 0))), ← hunit, ← mul_assoc, hmulA, one_mul]

end Lib.HilbertModularForms.Geometry.Classical.X1
