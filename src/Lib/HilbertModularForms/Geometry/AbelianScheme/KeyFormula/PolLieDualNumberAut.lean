module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieDualNumber
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieDualNumberPoint
public import Mathlib.Order.CompletePartialOrder
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.HodgeLineLocalSections
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange

/-!
# Translation Infinitesimal Automorphisms Match `lieToPolDer`

Over a field `K` and an abelian scheme `B : AbelianScheme (Spec (.of K))`:

1. `autOfDualNumberPoint`: turns a `K[ε]`-point `y` of `B_ε` reducing to the zero section
   modulo `ε` into the translation infinitesimal automorphism
   `translateBySection B_ε y ∈ infinitesimalAut (B.toScheme ↘ Spec (.of K))`.
2. `polDerOfInfinitesimalAut_autOfDualNumberPoint_dualNumberPointOfLie`:
   `polDerOfInfinitesimalAut K B.toScheme (autOfDualNumberPoint B (dualNumberPointOfLie K B v) _) =
     lieToPolDer K B v`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory MonObj Opposite TopologicalSpace DualNumber TrivSqZeroExt
open TauCeti TauCeti.AlgebraicGeometry Lib.HilbertModularForms.Geometry.Crystalline
open scoped DualNumber

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section AutOfDualNumberPoint

/-- The dual-number zero reduction `Spec K ⟶ Spec K[ε]`. -/
abbrev dualNumberBaseIncl (K : Type) [Field K] : Spec (.of K) ⟶ Spec (.of K[ε]) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom)

lemma dualNumberPointOfLie_spec_incl (K : Type) [Field K] (B : AbelianScheme (Spec (.of K)))
    (v : lieAlg K B) :
    dualNumberBaseIncl K ≫
      (dualNumberPointOfLie K B v).left ≫ pullback.fst B.toOver.hom (dualNumberBaseProj K) =
      B.zeroSection := by
  rw [dualNumberPointOfLie_left_fst, dualNumberPointOfLie_scheme, ← Category.assoc,
    ← Spec.map_comp, zeroSection_eq_specMap_fromSpec]
  congr 2
  apply CommRingCat.hom_ext
  refine RingHom.ext fun a ↦ ?_
  change (TrivSqZeroExt.fstHom K K K).toRingHom
      (inl (zeroEvalRingHom K B a) + inr (lieDerivAtZero K B v a)) = zeroEvalRingHom K B a
  simp

def transOver {S : Scheme.{0}} (G : Over S) [GrpObj G] (z : 𝟙_ (Over S) ⟶ G) :
    G ⟶ G :=
  lift (𝟙 G) (toUnit G ≫ z) ≫ μ[G]

lemma transOver_comp {S : Scheme.{0}} (G : Over S) [GrpObj G]
    (z₁ z₂ : 𝟙_ (Over S) ⟶ G) :
    transOver G z₁ ≫ transOver G z₂ = transOver G (z₁ * z₂) := by
  dsimp only [transOver]
  have hunit : (lift (𝟙 G) (toUnit G ≫ z₁) ≫ μ[G]) ≫ toUnit G ≫ z₂ = toUnit G ≫ z₂ := by
    rw [← Category.assoc]; congr 1; apply toUnit_unique
  have h1 : (lift (𝟙 G) (toUnit G ≫ z₁) ≫ μ[G]) ≫ lift (𝟙 G) (toUnit G ≫ z₂) =
      lift (lift (𝟙 G) (toUnit G ≫ z₁) ≫ μ[G]) (toUnit G ≫ z₂) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id, lift_fst]
    · rw [Category.assoc, lift_snd, lift_snd, hunit]
  rw [← Category.assoc, h1]
  have hassoc : lift (lift (𝟙 G) (toUnit G ≫ z₁) ≫ μ[G]) (toUnit G ≫ z₂) ≫ μ[G] =
      lift (𝟙 G) (lift (toUnit G ≫ z₁) (toUnit G ≫ z₂) ≫ μ[G]) ≫ μ[G] := by
    have hL : lift (lift (𝟙 G) (toUnit G ≫ z₁) ≫ μ[G]) (toUnit G ≫ z₂) =
        lift (lift (𝟙 G) (toUnit G ≫ z₁)) (toUnit G ≫ z₂) ≫ (μ[G] ▷ G) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hR : lift (𝟙 G) (lift (toUnit G ≫ z₁) (toUnit G ≫ z₂) ≫ μ[G]) =
        lift (𝟙 G) (lift (toUnit G ≫ z₁) (toUnit G ≫ z₂)) ≫ (G ◁ μ[G]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hα : lift (lift (𝟙 G) (toUnit G ≫ z₁)) (toUnit G ≫ z₂) ≫ (α_ G G G).hom =
        lift (𝟙 G) (lift (toUnit G ≫ z₁) (toUnit G ≫ z₂)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hL, Category.assoc, MonObj.mul_assoc, ← Category.assoc _ (α_ G G G).hom, hα,
      ← Category.assoc _ (G ◁ μ[G]), ← hR]
  rw [hassoc]
  congr 2
  rw [Hom.mul_def, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp

lemma transOver_one {S : Scheme.{0}} (G : Over S) [GrpObj G] :
    transOver G (1 : 𝟙_ (Over S) ⟶ G) = 𝟙 G := by
  dsimp only [transOver]
  rw [Hom.one_def, ← Category.assoc, toUnit_unique (toUnit G ≫ toUnit _) (toUnit G)]
  have h : lift (𝟙 G) (toUnit G ≫ η[G]) = (ρ_ G).inv ≫ (G ◁ η[G]) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h, Category.assoc, MonObj.mul_one, Iso.inv_hom_id]

/-- Turns a `K[ε]`-point `y` of `B_ε` reducing to the zero section modulo `ε` into the
translation infinitesimal automorphism `t_y ∈ infinitesimalAut (B.toScheme ↘ Spec (.of K))`. -/
def autOfDualNumberPoint {K : Type} [Field K] (B : AbelianScheme (Spec (.of K)))
    (y : 𝟙_ (Over (Spec (.of K[ε]))) ⟶ (B.baseChange (dualNumberBaseProj K)).toOver)
    (hy : dualNumberBaseIncl K ≫ y.left ≫ pullback.fst B.toOver.hom (dualNumberBaseProj K) =
      B.zeroSection) :
    let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
    infinitesimalAut (B.toScheme ↘ Spec (.of K)) := by
  let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
  let G := (B.baseChange (dualNumberBaseProj K)).toOver
  let iso : G ≅ G :=
    { hom := transOver G y
      inv := transOver G y⁻¹
      hom_inv_id := by rw [transOver_comp, mul_inv_cancel, transOver_one]
      inv_hom_id := by rw [transOver_comp, inv_mul_cancel, transOver_one] }
  refine ⟨Aut.of iso, (mem_infinitesimalAut_iff _ _).mpr ?_⟩
  change dualNumberIncl K B.toScheme ≫ (transOver G y).left = dualNumberIncl K B.toScheme
  apply pullback.hom_ext
  · have hmul := TauCeti.GroupScheme.pullback_mapGrp_mul_left_fst (dualNumberBaseProj K)
      (Grp.mk B.toOver) G (𝟙 G) (toUnit G ≫ y)
    have hm : (𝟙 G * (toUnit G ≫ y)).left = (transOver G y).left := rfl
    erw [hm] at hmul
    erw [Category.assoc, hmul, ← Category.assoc]
    have hw_pair : (𝟙 G.left ≫ pullback.fst B.toOver.hom (dualNumberBaseProj K)) ≫ B.toOver.hom =
        ((toUnit G ≫ y).left ≫ pullback.fst B.toOver.hom (dualNumberBaseProj K)) ≫ B.toOver.hom := by
      erw [Category.assoc, Category.assoc, pullback.condition,
        ← Category.assoc _ (pullback.snd _ _), ← Category.assoc _ (pullback.snd _ _)]
      exact (congrArg (· ≫ _) (Over.w (𝟙 G))).trans (congrArg (· ≫ _) (Over.w (toUnit G ≫ y))).symm
    have hpair : dualNumberIncl K B.toScheme ≫ pullback.lift
        (𝟙 G.left ≫ pullback.fst B.toOver.hom (dualNumberBaseProj K))
        ((toUnit G ≫ y).left ≫ pullback.fst B.toOver.hom (dualNumberBaseProj K)) hw_pair =
        prodZeroSectionLeft K B := by
      apply pullback.hom_ext
      · erw [Category.assoc, pullback.lift_fst, Category.id_comp, dualNumberDeformationι_fst,
          prodZeroSectionLeft, Over.lift_left, pullback.lift_fst]
        rfl
      · erw [Category.assoc, pullback.lift_snd, prodZeroSectionLeft_comp_snd]
        change dualNumberIncl K B.toScheme ≫
          (G.hom ≫ (y.left ≫ pullback.fst B.toOver.hom (dualNumberBaseProj K))) = _
        erw [← Category.assoc, dualNumberDeformationι_snd, Category.assoc, hy]
        rfl
    erw [hpair, prodZeroSectionLeft_comp_mul, dualNumberDeformationι_fst]
  · erw [Category.assoc, (transOver G y).w]
    rfl

end AutOfDualNumberPoint

section MatchLieToPolDer

lemma dualNumberLiftCotangentHom_proj_eq_zero {K : Type} [Field K] (X : Scheme.{0})
    [X.Over (Spec (.of K))] :
    dualNumberLiftCotangentHom (dualNumberDeformationProj K X) (𝟙 X) rfl
      (dualNumberIncl_comp_proj K X) = 0 := by
  apply pullback_relativeDifferentials_hom_ext
  intro V b
  erw [dualNumberLiftCotangentHom_app_pullbackSections_d]
  have hV_id : ((𝟙 X : X ⟶ X) ⁻¹ᵁ V) = V := by ext; rfl
  let j : ((𝟙 X : X ⟶ X) ⁻¹ᵁ V) ⟶ V := eqToHom hV_id
  have h1 : (dualNumberDeformationProj K X).appLE V
        (dualNumberDeformationProj K X ⁻¹ᵁ ((𝟙 X : X ⟶ X) ⁻¹ᵁ V))
        (preimage_dualNumber_lift_eq (dualNumberDeformationProj K X) (𝟙 X)
          (dualNumberIncl_comp_proj K X) V).ge =
      (dualNumberDeformationProj K X).app V ≫
        (dualNumberDeformationScheme K X).presheaf.map
          ((Opens.map (dualNumberDeformationProj K X).base).map j).op := by
    rw [← Scheme.Hom.appLE_eq_app (dualNumberDeformationProj K X), Scheme.Hom.appLE_map]
  rw [ConcreteCategory.congr_hom h1 b]
  have hnat := dualNumberSectionsEquiv_symm_natural K X j ((dualNumberDeformationProj K X).app V b)
  change ((dualNumberSectionsEquiv K X ((𝟙 X : X ⟶ X) ⁻¹ᵁ V)).symm
    (((dualNumberDeformationScheme K X).presheaf.map
      ((Opens.map (dualNumberDeformationProj K X).base).map j).op).hom
      ((dualNumberDeformationProj K X).app V b))).snd = 0
  rw [hnat, dualNumberSectionsEquiv_symm_inl]
  simp only [snd_add, snd_inl, snd_inr, map_zero, zero_add]

lemma zero_open_preimage_eq_bot_or_top {K : Type} [Field K]
    (B : AbelianScheme (Spec (.of K))) (V : B.toScheme.Opens) :
    B.zeroSection ⁻¹ᵁ V = ⊥ ∨ B.zeroSection ⁻¹ᵁ V = ⊤ := by
  have := spec_subsingleton_of_field K
  by_cases h : (⟨⊥, Ideal.isPrime_bot⟩ : Spec (.of K)) ∈ B.zeroSection ⁻¹ᵁ V
  · right; ext q; rw [Subsingleton.elim q ⟨⊥, Ideal.isPrime_bot⟩]
    exact ⟨fun _ ↦ trivial, fun _ ↦ h⟩
  · left; ext q; rw [Subsingleton.elim q ⟨⊥, Ideal.isPrime_bot⟩]
    exact ⟨fun hq ↦ h hq, False.elim⟩

lemma pullback_unit_subsingleton_of_eq_bot {X : Scheme.{0}} {W : X.Opens} (hW : W = ⊥) :
    Subsingleton Γ(𝟙_ X.Modules, W) := by
  subst hW
  refine ⟨fun a b ↦ ?_⟩
  apply TopCat.Presheaf.section_ext X.sheaf ⊥
  intro x hx
  exact False.elim hx

private lemma dualNumberDeformationOver_appLE_dualNumber {K : Type} [Field K]
    (X : Scheme.{0}) [X.Over (Spec (.of K))] (r₁ r₂ : K) :
    ((dualNumberSectionsEquiv K X ⊤).symm
      ((dualNumberDeformationOver K X).appLE ⊤ (dualNumberDeformationProj K X ⁻¹ᵁ ⊤)
        (le_top.trans (Scheme.Hom.preimage_top _).ge)
        ((Scheme.ΓSpecIso (.of K[ε])).inv (inl r₁ + inr r₂)))).snd =
      ((X.baseRingToStructurePresheaf K).app (op ⊤)).hom r₂ := by
  let _ := dualNumberOver K X
  let _ : (dualNumberDeformationScheme K X).Over (Spec (.of K)) :=
    ⟨dualNumberDeformationProj K X ≫ (X ↘ Spec (.of K))⟩
  have hbase : (dualNumberDeformationOver K X).appLE ⊤ (dualNumberDeformationProj K X ⁻¹ᵁ ⊤)
        (le_top.trans (Scheme.Hom.preimage_top _).ge)
        ((Scheme.ΓSpecIso (.of K[ε])).inv (inl r₁ + inr r₂)) =
      ((dualNumberDeformationScheme K X).baseRingToStructurePresheaf K[ε] |>.app
        (op (dualNumberDeformationProj K X ⁻¹ᵁ ⊤))).hom (inl r₁ + inr r₂) := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.comp_apply]
    rfl
  rw [hbase]
  have hsplit : (inl r₁ + inr r₂ : K[ε]) =
      algebraMap K K[ε] r₁ + algebraMap K K[ε] r₂ * ε := by
    ext <;> simp [algebraMap_eq_inl]
  rw [hsplit, map_add, map_mul, map_add, map_mul]
  have h_alg (c : K) : ((dualNumberSectionsEquiv K X ⊤).symm
      (((dualNumberDeformationScheme K X).baseRingToStructurePresheaf K[ε] |>.app
        (op (dualNumberDeformationProj K X ⁻¹ᵁ ⊤))).hom (algebraMap K K[ε] c))) =
      inl (((X.baseRingToStructurePresheaf K).app (op ⊤)).hom c) := by
    have hproj : dualNumberDeformationOver K X ≫
          Spec.map (CommRingCat.ofHom (algebraMap K K[ε])) =
        dualNumberDeformationProj K X ≫ (X ↘ Spec (.of K)) := pullback.condition.symm
    have heq := Scheme.baseRingToStructurePresheaf_app_algebraMap (X := dualNumberDeformationScheme K X)
      (R := K) (S := K[ε]) hproj (dualNumberDeformationProj K X ⁻¹ᵁ ⊤) c
    rw [heq]
    have hcomp2 : ((dualNumberDeformationScheme K X).baseRingToStructurePresheaf K).app
          (op (dualNumberDeformationProj K X ⁻¹ᵁ ⊤)) =
        (X.baseRingToStructurePresheaf K).app (op ⊤) ≫ (dualNumberDeformationProj K X).app ⊤ := by
      rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE,
        Scheme.baseRingToStructurePresheaf_app_eq_appLE, Category.assoc]
      congr 1
      rw [← Scheme.Hom.appLE_eq_app (dualNumberDeformationProj K X)]
      exact (Scheme.Hom.appLE_comp_appLE (dualNumberDeformationProj K X) (X ↘ Spec (.of K))
        ⊤ ⊤ (dualNumberDeformationProj K X ⁻¹ᵁ ⊤)
        (Scheme.Hom.preimage_top (X ↘ Spec (.of K))).ge le_rfl).symm
    rw [hcomp2, CommRingCat.comp_apply, dualNumberSectionsEquiv_symm_inl]
  rw [h_alg r₁, h_alg r₂, dualNumberSectionsEquiv_symm_eps]
  simp only [snd_add, snd_inl, DualNumber.snd_mul, fst_inl, fst_eps, snd_eps, _root_.mul_one,
    mul_zero, zero_add, add_zero]

lemma dualNumberLiftCotangentHom_zeroSection_comp_point_U {K : Type} [Field K]
    (B : AbelianScheme (Spec (.of K))) (v : lieAlg K B) :
    let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
    let y₀ := dualNumberPointOfLie_scheme K B v
    let g := dualNumberDeformationOver K B.toScheme ≫ y₀
    let g₀ := B.toOver.hom ≫ B.zeroSection
    have hg_over : g ≫ B.toOver.hom = dualNumberDeformationProj K B.toScheme ≫ B.toOver.hom := by
      rw [Category.assoc, dualNumberPointOfLie_scheme_over]
      exact pullback.condition.symm
    have hg₀ : dualNumberIncl K B.toScheme ≫ g = g₀ := by
      have h2 : dualNumberBaseIncl K ≫ y₀ = B.zeroSection := by
        dsimp only [y₀]; rw [← dualNumberPointOfLie_left_fst K B v]
        exact dualNumberPointOfLie_spec_incl K B v
      rw [← Category.assoc,
        show dualNumberIncl K B.toScheme ≫ dualNumberDeformationOver K B.toScheme =
          B.toOver.hom ≫ dualNumberBaseIncl K from dualNumberDeformationι_snd B.toOver.hom,
        Category.assoc, h2]
    let φ₁ := dualNumberLiftCotangentHom g g₀ hg_over hg₀
    let φ₂ : (Scheme.Modules.pullback g₀).obj (B.toScheme.relativeDifferentials K) ⟶
        𝟙_ B.toScheme.Modules :=
      (Scheme.Modules.pullbackComp B.toOver.hom B.zeroSection).inv.app _ ≫
        (Scheme.Modules.pullback B.toOver.hom).map (hodgeDualSheafHom K B v) ≫
        (Scheme.Modules.pullbackObjUnitIso B.toOver.hom).hom
    ∀ (s : Γ(B.toScheme, (zeroAffineOpen B).1)),
      φ₁.app (g₀ ⁻¹ᵁ (zeroAffineOpen B).1)
          (g₀.pullbackSections (B.toScheme.relativeDifferentials K) (zeroAffineOpen B).1
            ((B.toScheme.universalDerivation K).d (X := op (zeroAffineOpen B).1) s)) =
        φ₂.app (g₀ ⁻¹ᵁ (zeroAffineOpen B).1)
          (g₀.pullbackSections (B.toScheme.relativeDifferentials K) (zeroAffineOpen B).1
            ((B.toScheme.universalDerivation K).d (X := op (zeroAffineOpen B).1) s)) := by
  intro _ y₀ g g₀ hg_over hg₀ φ₁ φ₂ s
  let U := zeroAffineOpen B
  let hU := zeroSection_preimage_zeroAffineOpen B
  have hg₀_U : g₀ ⁻¹ᵁ U.1 = ⊤ := by
    rw [show g₀ = B.toOver.hom ≫ B.zeroSection from rfl, Scheme.Hom.comp_preimage]
    exact top_unique (Scheme.Hom.preimage_mono (f := B.toOver.hom) hU)
  let hU_aff : IsAffineOpen U.1 := U.2
  have hLHS : φ₁.app (g₀ ⁻¹ᵁ U.1)
      (g₀.pullbackSections (B.toScheme.relativeDifferentials K) U.1
        ((B.toScheme.universalDerivation K).d (X := op U.1) s)) =
      (B.toScheme.presheaf.map (eqToHom hg₀_U).op).hom
        (((B.toScheme.baseRingToStructurePresheaf K).app (op ⊤)).hom (lieDerivAtZero K B v s)) := by
    erw [dualNumberLiftCotangentHom_app_pullbackSections_d]
    let π := dualNumberDeformationProj K B.toScheme
    let i : g₀ ⁻¹ᵁ U.1 ⟶ ⊤ := eqToHom hg₀_U
    have happ : (g.appLE U.1 (π ⁻¹ᵁ (g₀ ⁻¹ᵁ U.1))
          (preimage_dualNumber_lift_eq g g₀ hg₀ U.1).ge).hom s =
        ((dualNumberDeformationScheme K B.toScheme).presheaf.map ((Opens.map π.base).map i).op).hom
          ((dualNumberDeformationOver K B.toScheme).appLE ⊤ (π ⁻¹ᵁ ⊤)
              (le_top.trans (Scheme.Hom.preimage_top _).ge)
            ((Spec.map (CommRingCat.ofHom (dualNumberRingHomOfLie K B v))).appTop
              ((Scheme.ΓSpecIso Γ(B.toScheme, U.1)).inv s))) := by
      let ψ := CommRingCat.ofHom (dualNumberRingHomOfLie K B v)
      have h1 : g.appLE U.1 (π ⁻¹ᵁ (g₀ ⁻¹ᵁ U.1))
            (preimage_dualNumber_lift_eq g g₀ hg₀ U.1).ge =
          (Scheme.ΓSpecIso Γ(B.toScheme, U.1)).inv ≫ (Spec.map ψ).appTop ≫
            (dualNumberDeformationOver K B.toScheme).appLE ⊤ (π ⁻¹ᵁ ⊤)
              (le_top.trans (Scheme.Hom.preimage_top _).ge) ≫
            (dualNumberDeformationScheme K B.toScheme).presheaf.map ((Opens.map π.base).map i).op := by
        have h_top1 : (Spec.map ψ).appTop =
            (Spec.map ψ).appLE ⊤ ⊤ (Scheme.Hom.preimage_top _).ge :=
          (Scheme.Hom.appLE_eq_app (Spec.map ψ)).symm
        rw [← fromSpec_appLE_top hU_aff hU_aff.fromSpec_preimage_self.ge, h_top1,
          Scheme.Hom.appLE_map (dualNumberDeformationOver K B.toScheme)
            (le_top.trans (Scheme.Hom.preimage_top _).ge) ((Opens.map π.base).map i).op,
          Scheme.Hom.appLE_comp_appLE (dualNumberDeformationOver K B.toScheme) (Spec.map ψ)
            ⊤ ⊤ (π ⁻¹ᵁ (g₀ ⁻¹ᵁ U.1)) (Scheme.Hom.preimage_top _).ge
            (le_top.trans (Scheme.Hom.preimage_top _).ge),
          Scheme.Hom.appLE_comp_appLE (dualNumberDeformationOver K B.toScheme ≫ Spec.map ψ)
            U.2.fromSpec U.1 ⊤ (π ⁻¹ᵁ (g₀ ⁻¹ᵁ U.1)) hU_aff.fromSpec_preimage_self.ge
            (le_top.trans (Scheme.Hom.preimage_top _).ge)]
        exact Scheme.Hom.congr_appLE g
          (Category.assoc (dualNumberDeformationOver K B.toScheme) (Spec.map ψ) U.2.fromSpec).symm
          U.1 (π ⁻¹ᵁ (g₀ ⁻¹ᵁ U.1)) _ _
      exact ConcreteCategory.congr_hom h1 s
    rw [happ, dualNumberSectionsEquiv_symm_natural]
    have hspec : (Spec.map (CommRingCat.ofHom (dualNumberRingHomOfLie K B v))).appTop
          ((Scheme.ΓSpecIso Γ(B.toScheme, U.1)).inv s) =
        (Scheme.ΓSpecIso (.of K[ε])).inv
          (inl (zeroEvalRingHom K B s) + inr (lieDerivAtZero K B v s)) :=
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (dualNumberRingHomOfLie K B v))).symm s).trans rfl
    rw [hspec, dualNumberDeformationOver_appLE_dualNumber]
    simp only [snd_add, snd_inl, snd_inr, zero_add]; rfl
  have hRHS : φ₂.app (g₀ ⁻¹ᵁ U.1)
      (g₀.pullbackSections (B.toScheme.relativeDifferentials K) U.1
        ((B.toScheme.universalDerivation K).d (X := op U.1) s)) =
      (B.toScheme.presheaf.map (eqToHom hg₀_U).op).hom
        (((B.toScheme.baseRingToStructurePresheaf K).app (op ⊤)).hom (lieDerivAtZero K B v s)) := by
    let x' := g₀.pullbackSectionsLE (B.toScheme.relativeDifferentials K) U.1 ⊤ hg₀_U.ge
      ((B.toScheme.universalDerivation K).d (X := op U.1) s)
    have h_back : ((Scheme.Modules.pullback g₀).obj (B.toScheme.relativeDifferentials K)).presheaf.map
          (eqToHom hg₀_U).op x' =
        g₀.pullbackSections (B.toScheme.relativeDifferentials K) U.1
          ((B.toScheme.universalDerivation K).d (X := op U.1) s) := by
      dsimp only [x']
      erw [Scheme.Hom.pullbackSectionsLE_apply]
      rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
        Subsingleton.elim (eqToHom hg₀_U ≫ homOfLE _) (𝟙 (g₀ ⁻¹ᵁ U.1)), op_id,
        CategoryTheory.Functor.map_id]
      rfl
    have hnat := PresheafOfModules.naturality_apply φ₂.val (eqToHom hg₀_U).op x'
    have htop : φ₂.app ⊤ x' =
        ((B.toScheme.baseRingToStructurePresheaf K).app (op ⊤)).hom (lieDerivAtZero K B v s) := by
      dsimp only [φ₂, x']
      simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
      have htop_pre : (⊤ : B.toScheme.Opens) ≤ B.toOver.hom ⁻¹ᵁ ⊤ :=
        (Scheme.Hom.preimage_top B.toOver.hom).ge
      have h_comp := Scheme.Hom.pullbackSectionsLE_comp B.zeroSection
        (B.toScheme.relativeDifferentials K) U.1 B.toOver.hom ⊤ hU htop_pre
        ((B.toScheme.universalDerivation K).d (X := op U.1) s)
      change ((Scheme.Modules.pullbackObjUnitIso B.toOver.hom).hom.app ⊤)
          (((Scheme.Modules.pullback B.toOver.hom).map (hodgeDualSheafHom K B v)).app ⊤
            (((Scheme.Modules.pullbackComp B.toOver.hom B.zeroSection).inv.app
                (B.toScheme.relativeDifferentials K)).app ⊤
              (g₀.pullbackSectionsLE (B.toScheme.relativeDifferentials K) U.1 ⊤ hg₀_U.ge
                ((B.toScheme.universalDerivation K).d (X := op U.1) s)))) = _
      rw [h_comp, Scheme.Hom.pullbackSectionsLE_apply]
      erw [PresheafOfModules.naturality_apply
          ((Scheme.Modules.pullback B.toOver.hom).map (hodgeDualSheafHom K B v)).val
          (homOfLE htop_pre).op _,
        Scheme.Hom.pullbackSections_naturality (g := B.toOver.hom) (f := hodgeDualSheafHom K B v)]
      have happ_top : (hodgeDualSheafHom K B v).app ⊤
          (B.zeroSection.pullbackSectionsLE (B.toScheme.relativeDifferentials K) U.1 ⊤ hU
            ((B.toScheme.universalDerivation K).d (X := op U.1) s)) =
          (Scheme.ΓSpecIso (.of K)).inv (lieDerivAtZero K B v s) := by
        apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).hom).injective
        erw [hodgeDualSheafHom_app_top K B v]
        exact ((Scheme.ΓSpecIso (.of K)).inv_hom_id_apply (lieDerivAtZero K B v s)).symm
      rw [happ_top]
      erw [PresheafOfModules.naturality_apply
        (Scheme.Modules.pullbackObjUnitIso B.toOver.hom).hom.val (homOfLE htop_pre).op _]
      have hε := B.toOver.hom.pullbackObjUnitIso_hom_app_pullbackSections_ε ⊤
        ((Scheme.ΓSpecIso (.of K)).inv (lieDerivAtZero K B v s))
      simp only [Scheme.Modules.sectionsFunctor_ε] at hε
      erw [ConcreteCategory.id_apply, ConcreteCategory.id_apply] at hε
      erw [hε]
      have hbase_top : (B.toOver.hom.app ⊤) ((Scheme.ΓSpecIso (.of K)).inv (lieDerivAtZero K B v s)) =
          ((B.toScheme.baseRingToStructurePresheaf K).app (op (B.toOver.hom ⁻¹ᵁ ⊤))).hom
            (lieDerivAtZero K B v s) := by
        rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, ← Scheme.Hom.appLE_eq_app]; rfl
      have hbase_nat := ConcreteCategory.congr_hom
        ((B.toScheme.baseRingToStructurePresheaf K).naturality (homOfLE htop_pre).op)
        (lieDerivAtZero K B v s)
      simp only [Functor.const_obj_map] at hbase_nat
      erw [hbase_top, ← hbase_nat]; rfl
    rw [← h_back]
    erw [hnat, htop]
    rfl
  exact hLHS.trans hRHS.symm

end MatchLieToPolDer

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
