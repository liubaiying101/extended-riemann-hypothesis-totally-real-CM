module

public import Lib.HilbertModularForms.Geometry.Engine.EquivariantPiSegre
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitGroupInvariance
import Lib.HilbertModularForms.Geometry.Engine.EquivariantPiSegreClosed
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# Orbit Base Closure `Z_{c₀}`, `Proj` Embedding, Integrality, and `OrbitG0` Action

Constructs the base orbit closure `Z_{c₀} := orbitBaseClosure M 𝔫 c₀` inside
`∏_{(g, q)} (M.C0_aug (orbitClass 𝔫 c₀ q)).scheme` over `Spec M.OGlob` for any nonzero ideal `𝔫`
(even or odd) and proves:
1. `isProper_orbitBaseBase`: `Z_{c₀} ⟶ Spec M.OGlob` is proper.
2. `orbitBaseProjMap` & `isClosedImmersion_orbitBaseProjMap`: closed immersion
   `Z_{c₀} ↪ Proj M.OGlob[X_{OrbitBaseSegreCoord}]` over `Spec M.OGlob`.
3. `holomorphicAt_orbitBaseClosure_point`, `exists_generic_orbitBaseClosure`, and
   `isIntegral_orbitBaseScheme`: `Z_{c₀}` is integral with a single dense complex point.
4. `orbitBaseAct : OrbitG0 M 𝔫 c₀ →* Aut (orbitBaseScheme M 𝔫 c₀)`: finite equivariant group
   action over `Spec M.OGlob` permuting the factors `(g, q) ↦ (g * h, q)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MvPolynomial NumberField
  NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.Variety
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] MvPolynomial.gradedAlgebra

section OrbitBaseClosure

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Target family `{(M.C0_aug c_q).scheme}_{(g, q) : OrbitG0 × OrbitQ}` over `Spec M.OGlob`. -/
abbrev orbitBaseTarget (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    Over (Spec (.of M.OGlob)) :=
  (M.C0_aug (orbitClass 𝔫 c₀ j.2)).scheme

/-- Complex points `τ ↦ (M.C0_aug c_q).point (orbitElem g q • τ)`. -/
def orbitBasePts (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (τ : HilbertHalfSpace F) :
    Over.mk (Spec.map (CommRingCat.ofHom M.ιO)) ⟶ orbitBaseTarget M 𝔫 c₀ j :=
  (M.C0_aug (orbitClass 𝔫 c₀ j.2)).point (orbitElem M 𝔫 c₀ j.1 j.2 • τ)

/-- Base orbit closure `Z_{c₀} ⊆ ∏_{(g, q)} (M.C0_aug c_q).scheme` over `Spec M.OGlob`. -/
def orbitBaseClosure (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : ReducedClosure (orbitBasePts M 𝔫 c₀) :=
  Classical.arbitrary _

/-- Underlying scheme of `Z_{c₀}`. -/
abbrev orbitBaseScheme (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Scheme.{0} :=
  (orbitBaseClosure M 𝔫 c₀).scheme.left

/-- Structure morphism `Z_{c₀} ⟶ Spec M.OGlob`. -/
abbrev orbitBaseBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : orbitBaseScheme M 𝔫 c₀ ⟶ Spec (.of M.OGlob) :=
  (orbitBaseClosure M 𝔫 c₀).scheme.hom

theorem isProper_orbitBaseBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : IsProper (orbitBaseBase M 𝔫 c₀) := by
  let MProp : MorphismProperty Scheme.{0} := @IsProper
  let Q : ObjectProperty (Over (Spec (.of M.OGlob))) := MorphismProperty.overObj MProp
  have : MProp.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : Q.IsClosedUnderIsomorphisms :=
    inferInstanceAs <| (MProp.overObj (X := Spec (.of M.OGlob))).IsClosedUnderIsomorphisms
  have : Q.IsClosedUnderLimitsOfShape (Discrete PEmpty.{1}) :=
    inferInstanceAs <| (MProp.overObj (X := Spec (.of M.OGlob))).IsClosedUnderLimitsOfShape _
  have : Q.IsClosedUnderBinaryProducts := by
    refine .mk' ?_; rintro _ ⟨G, hG⟩
    have : HasLimit (Limits.pair (G.obj ⟨.left⟩) (G.obj ⟨.right⟩)) :=
      Limits.hasLimit_of_iso (Limits.diagramIsoPair G)
    have h_pb := Over.isPullback_of_binaryFan_isLimit _
      (Limits.limit.isLimit (Limits.pair (G.obj ⟨.left⟩) (G.obj ⟨.right⟩)))
    have h_mem := MorphismProperty.comp_mem @IsProper _ _
      (MorphismProperty.of_isPullback h_pb (hG ⟨.left⟩)) (hG ⟨.right⟩)
    rw [Over.w] at h_mem
    exact Q.prop_of_iso (Limits.HasLimit.isoOfNatIso (Limits.diagramIsoPair G)).symm h_mem
  have : Q.IsClosedUnderFiniteProducts := .mk'
  have h_fac : ∀ j, IsProper (orbitBaseTarget M 𝔫 c₀ j).hom := fun j ↦
    isProper_rmAugNullClosure (M.C0_aug (orbitClass 𝔫 c₀ j.2))
  change IsProper (orbitBaseClosure M 𝔫 c₀).scheme.hom
  rw [← (orbitBaseClosure M 𝔫 c₀).incl.w]
  exact MorphismProperty.comp_mem @IsProper (orbitBaseClosure M 𝔫 c₀).incl.left _
    inferInstance (Q.prop_product h_fac)

/-- Per-coset coordinate type `T_{c_q} ⊕ Unit`. -/
abbrev OrbitBaseFactorType (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (q : OrbitQ 𝔫) : Type :=
  RMLevelIndex (P.t (orbitClass 𝔫 c₀ q)) (M.e (orbitClass 𝔫 c₀ q))
    (M.r (orbitClass 𝔫 c₀ q) * M.r (orbitClass 𝔫 c₀ q) * 1) ⊕ Unit

/-- Common coordinate type `Σ q, (T_{c_q} ⊕ Unit)` for all factors of `Z_{c₀}`. -/
abbrev OrbitBaseFactorCoord (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Type :=
  Σ q : OrbitQ 𝔫, OrbitBaseFactorType M 𝔫 c₀ q

/-- Segre coordinate type `(OrbitG0 × OrbitQ) → OrbitBaseFactorCoord` for `Z_{c₀}`. -/
abbrev OrbitBaseSegreCoord (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Type :=
  (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) → OrbitBaseFactorCoord M 𝔫 c₀

instance finite_orbitBaseFactorCoord (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Finite (OrbitBaseFactorCoord M 𝔫 c₀) := inferInstance

instance finite_orbitBaseSegreCoord (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Finite (OrbitBaseSegreCoord M 𝔫 c₀) := inferInstance

/-- Underlying closed immersion of each factor `(M.C0_aug c_q).scheme ↪ Proj M.OGlob[X_{σ_fac}]`. -/
def orbitBaseFactorProjHom (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    (orbitBaseTarget M 𝔫 c₀ j).left ⟶
      Proj (homogeneousSubmodule (OrbitBaseFactorCoord M 𝔫 c₀) M.OGlob) :=
  letI : DecidableEq (OrbitQ 𝔫) := Classical.decEq _
  ((M.C0_aug (orbitClass 𝔫 c₀ j.2)).proj ()).left ≫
    (projSpaceProdSpecIsoProjMvPoly M.OGlob (OrbitBaseFactorType M 𝔫 c₀ j.2)).hom ≫
    projSigmaCoordIncl M.OGlob (OrbitBaseFactorType M 𝔫 c₀) j.2

/-- Closed immersion of each factor `(M.C0_aug c_q).scheme ↪ Proj M.OGlob[X_{σ_fac}]` over
`Spec M.OGlob`. -/
def orbitBaseFactorProj (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    orbitBaseTarget M 𝔫 c₀ j ⟶
      Over.mk (Proj.toSpecCoeff (homogeneousSubmodule (OrbitBaseFactorCoord M 𝔫 c₀) M.OGlob)) :=
  Over.homMk (orbitBaseFactorProjHom M 𝔫 c₀ j) (by
    let : DecidableEq (OrbitQ 𝔫) := Classical.decEq _
    dsimp only [Over.mk_hom, orbitBaseFactorProjHom]
    rw [Category.assoc, Category.assoc, projSigmaCoordIncl_toSpecCoeff,
      projSpaceProdSpecIsoProjMvPoly_hom_toSpecCoeff]
    exact ((M.C0_aug (orbitClass 𝔫 c₀ j.2)).proj ()).w)

instance isClosedImmersion_orbitBaseFactorProj (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    IsClosedImmersion (orbitBaseFactorProj M 𝔫 c₀ j).left := by
  let : DecidableEq (OrbitQ 𝔫) := Classical.decEq _
  have : IsClosedImmersion ((M.C0_aug (orbitClass 𝔫 c₀ j.2)).proj ()).left :=
    isClosedImmersion_rmAugNullClosure_proj (M.C0_aug (orbitClass 𝔫 c₀ j.2))
  have : IsClosedImmersion
      (projSpaceProdSpecIsoProjMvPoly M.OGlob (OrbitBaseFactorType M 𝔫 c₀ j.2)).hom :=
    inferInstance
  have : IsClosedImmersion (projSigmaCoordIncl M.OGlob (OrbitBaseFactorType M 𝔫 c₀) j.2) :=
    isClosedImmersion_projSigmaCoordIncl M.OGlob (OrbitBaseFactorType M 𝔫 c₀) j.2
  change IsClosedImmersion
    (((M.C0_aug (orbitClass 𝔫 c₀ j.2)).proj ()).left ≫
      (projSpaceProdSpecIsoProjMvPoly M.OGlob (OrbitBaseFactorType M 𝔫 c₀ j.2)).hom ≫
      projSigmaCoordIncl M.OGlob (OrbitBaseFactorType M 𝔫 c₀) j.2)
  infer_instance

/-- Segre closed immersion `Z_{c₀} ↪ Proj M.OGlob[X_{OrbitBaseSegreCoord}]` over `Spec M.OGlob`. -/
def orbitBaseProjMap (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    orbitBaseScheme M 𝔫 c₀ ⟶
      Proj (homogeneousSubmodule (OrbitBaseSegreCoord M 𝔫 c₀) M.OGlob) :=
  letI : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  (Pi.lift (fun j ↦ (orbitBaseClosure M 𝔫 c₀).proj j ≫ orbitBaseFactorProj M 𝔫 c₀ j) :
      (orbitBaseClosure M 𝔫 c₀).scheme ⟶
        piProj M.OGlob (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (OrbitBaseFactorCoord M 𝔫 c₀)).left ≫
    piSegre M.OGlob (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (OrbitBaseFactorCoord M 𝔫 c₀)

theorem orbitBaseProjMap_toSpecCoeff (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    orbitBaseProjMap M 𝔫 c₀ ≫
        Proj.toSpecCoeff (homogeneousSubmodule (OrbitBaseSegreCoord M 𝔫 c₀) M.OGlob) =
      orbitBaseBase M 𝔫 c₀ := by
  let : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  rw [orbitBaseProjMap, Category.assoc, piSegre_toSpecCoeff]
  exact Over.w _

theorem isClosedImmersion_orbitBaseProjMap (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    IsClosedImmersion (orbitBaseProjMap M 𝔫 c₀) := by
  let : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  let : Fintype (OrbitBaseSegreCoord M 𝔫 c₀) := Fintype.ofFinite _
  let φ : (orbitBaseClosure M 𝔫 c₀).scheme ⟶
      piProj M.OGlob (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (OrbitBaseFactorCoord M 𝔫 c₀) :=
    Pi.lift fun j ↦ (orbitBaseClosure M 𝔫 c₀).proj j ≫ orbitBaseFactorProj M 𝔫 c₀ j
  have : Mono φ.left := ⟨fun {T} a b hab ↦ by
    let T_O : Over (Spec (.of M.OGlob)) := Over.mk (a ≫ orbitBaseBase M 𝔫 c₀)
    have hb_w : b ≫ orbitBaseBase M 𝔫 c₀ = T_O.hom := by
      change b ≫ (orbitBaseClosure M 𝔫 c₀).scheme.hom = a ≫ (orbitBaseClosure M 𝔫 c₀).scheme.hom
      rw [← φ.w, ← Category.assoc, ← Category.assoc, hab]
    have h_over : (Over.homMk a rfl : T_O ⟶ (orbitBaseClosure M 𝔫 c₀).scheme) =
        Over.homMk b hb_w := by
      refine (orbitBaseClosure M 𝔫 c₀).hom_ext fun j ↦ ?_
      have hj := congrArg (· ≫ (Pi.π _ j : piProj M.OGlob (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
          (OrbitBaseFactorCoord M 𝔫 c₀) ⟶ _).left) hab
      have hπ : φ.left ≫ (Pi.π _ j : piProj M.OGlob (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
          (OrbitBaseFactorCoord M 𝔫 c₀) ⟶ _).left =
          ((orbitBaseClosure M 𝔫 c₀).proj j).left ≫ (orbitBaseFactorProj M 𝔫 c₀ j).left := by
        change (φ ≫ Pi.π _ j).left = _; simp [φ]
      rw [Category.assoc, Category.assoc, hπ, ← Category.assoc, ← Category.assoc] at hj
      exact Over.OverMorphism.ext ((cancel_mono (orbitBaseFactorProj M 𝔫 c₀ j).left).mp hj)
    exact congrArg Over.Hom.left h_over⟩
  have hmono : Mono (orbitBaseProjMap M 𝔫 c₀) := mono_comp φ.left (piSegre M.OGlob _ _)
  have hprop_base : IsProper (orbitBaseBase M 𝔫 c₀) := isProper_orbitBaseBase M 𝔫 c₀
  have : IsSeparated (Proj.toSpecCoeff (homogeneousSubmodule
      (OrbitBaseSegreCoord M 𝔫 c₀) M.OGlob)) := by
    have : IsProper (Proj.toSpecCoeff (homogeneousSubmodule
        (OrbitBaseSegreCoord M 𝔫 c₀) M.OGlob)) := by
      have : Algebra.IsIntegral M.OGlob (homogeneousSubmodule (OrbitBaseSegreCoord M 𝔫 c₀) M.OGlob 0) :=
        ⟨fun x ↦ RingHom.isIntegral_of_surjective _ (fun p ↦ ⟨p.1.coeff 0, Subtype.ext <| by
          rw [SetLike.GradeZero.coe_algebraMap]
          change MvPolynomial.C (p.1.coeff 0) = p.1
          rw [p.1.as_sum, Finset.sum_eq_single 0]
          · simp [MvPolynomial.monomial_zero']
          · intro d hd hd0; exfalso
            have hdeg := ((mem_homogeneousSubmodule _ _).mp p.2) (Finsupp.mem_support_iff.mp hd)
            simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hdeg
            apply hd0; ext i; by_contra hi
            have hpos : 0 < ∑ j ∈ d.support, d j :=
              Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
                ⟨i, Finsupp.mem_support_iff.mpr hi, Nat.pos_of_ne_zero hi⟩
            omega
          · intro h0; simp [Finsupp.notMem_support_iff.mp h0]⟩) x⟩
      infer_instance
    infer_instance
  have : IsProper (orbitBaseProjMap M 𝔫 c₀ ≫
      Proj.toSpecCoeff (homogeneousSubmodule (OrbitBaseSegreCoord M 𝔫 c₀) M.OGlob)) := by
    rwa [orbitBaseProjMap_toSpecCoeff]
  have hprop : IsProper (orbitBaseProjMap M 𝔫 c₀) :=
    IsProper.of_comp (orbitBaseProjMap M 𝔫 c₀)
      (Proj.toSpecCoeff (homogeneousSubmodule (OrbitBaseSegreCoord M 𝔫 c₀) M.OGlob))
  exact (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨hprop, hmono⟩

theorem holomorphicAt_orbitBaseClosure_point (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    HolomorphicAt
      (fun z : InfinitePlace F → ℂ ↦
        ((orbitBaseClosure M 𝔫 c₀).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left) τ₀ := by
  have : IsProper (orbitBaseClosure M 𝔫 c₀).scheme.hom := isProper_orbitBaseBase M 𝔫 c₀
  have h_emb (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
      HasProjEmbedding (orbitBaseTarget M 𝔫 c₀ j).hom := by
    let c_q := orbitClass 𝔫 c₀ j.2
    let C0 := M.C0_aug c_q
    have : IsClosedImmersion (C0.proj ()).left := isClosedImmersion_rmAugNullClosure_proj C0
    let N := ((ProjSpace.hyperplaneBundle _).pull Limits.prod.fst).pull (C0.proj ()).left
    exact ⟨{ isLinearSystem := isProjEmbedding_projSpace.isLinearSystem.pull (C0.proj ()).left
             isProper := isProper_rmAugNullClosure C0
             eq_of_transition_eq {i A a b} ha hb h_coord h_base :=
               (cancel_mono (C0.proj ()).left).1 <|
                 isProjEmbedding_projSpace.eq_of_transition_eq ha hb h_coord (by
                   have hw : (C0.proj ()).left ≫
                       (Limits.prod.snd : ProjSpace _ ⨯ Spec (.of M.OGlob) ⟶ _) = C0.scheme.hom :=
                     (C0.proj ()).w
                   rw [Category.assoc, Category.assoc, hw, h_base]) }⟩
  refine HasGermAt.of_jointly_mono (orbitBaseClosure M 𝔫 c₀).proj (h_emb := h_emb)
    (fun h ↦ (orbitBaseClosure M 𝔫 c₀).hom_ext h) (fun j ↦ ?_) (fun _ ↦ Over.w _)
  let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
    fun z w ↦ ((orbitElem M 𝔫 c₀ j.1 j.2 • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
  have hcomp : (fun z : InfinitePlace F → ℂ ↦
      ((orbitBaseClosure M 𝔫 c₀).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left ≫
        ((orbitBaseClosure M 𝔫 c₀).proj j).left) =
      (fun τ : InfinitePlace F → ℂ ↦
        ((M.C0_aug (orbitClass 𝔫 c₀ j.2)).point (fun w ↦ UpperHalfPlane.ofComplex (τ w))).left) ∘ mob := by
    funext z
    rw [← Over.comp_left, (orbitBaseClosure M 𝔫 c₀).point_comp_proj]
    dsimp only [orbitBasePts, Function.comp_apply, mob]
    congr 2; funext w
    exact (UpperHalfPlane.ofComplex_apply_of_im_pos
      ((orbitElem M 𝔫 c₀ j.1 j.2 • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos).symm
  rw [hcomp]
  have hmem : mob τ₀ ∈ halfSpaceSet F := fun w ↦
    ((orbitElem M 𝔫 c₀ j.1 j.2 • fun v ↦ UpperHalfPlane.ofComplex (τ₀ v) : HilbertHalfSpace F) w).im_pos
  exact (holomorphicAt_rmAugNullClosure_point (M.C0_aug (orbitClass 𝔫 c₀ j.2)) hmem).comp
    (g := mob) (analyticAt_gl2Plus_mobius (orbitElem_mem_GL2Plus M 𝔫 c₀ j.1 j.2) hτ₀)

theorem exists_generic_orbitBaseClosure (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    ∃ τ₀ : HilbertHalfSpace F,
      (∀ τ : HilbertHalfSpace F,
        ((orbitBaseClosure M 𝔫 c₀).point τ₀).left (IsLocalRing.closedPoint ℂ) ⤳
          ((orbitBaseClosure M 𝔫 c₀).point τ).left (IsLocalRing.closedPoint ℂ)) ∧
      IsDenseFamily (fun _ : Unit ↦ ((orbitBaseClosure M 𝔫 c₀).point τ₀).left) := by
  have : IsProper (orbitBaseBase M 𝔫 c₀) := isProper_orbitBaseBase M 𝔫 c₀
  have : Countable M.OGlob := M.countable_OGlob
  obtain ⟨b, -, hb⟩ := Variety.exists_generic_member (orbitBaseBase M 𝔫 c₀) isOpen_halfSpaceSet
    isConnected_halfSpaceSet fun _ hτ ↦ holomorphicAt_orbitBaseClosure_point M 𝔫 c₀ hτ
  let τ₀ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (b w)
  have h_spec (τ : HilbertHalfSpace F) :
      ((orbitBaseClosure M 𝔫 c₀).point τ₀).left (IsLocalRing.closedPoint ℂ) ⤳
        ((orbitBaseClosure M 𝔫 c₀).point τ).left (IsLocalRing.closedPoint ℂ) := by
    have hτ_mem : (fun w ↦ (τ w : ℂ)) ∈ halfSpaceSet F := fun w ↦ (τ w).im_pos
    have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
    simpa only [τ₀, hτ_eq] using hb (fun w ↦ (τ w : ℂ)) hτ_mem
  exact ⟨τ₀, h_spec, (orbitBaseClosure M 𝔫 c₀).isSeparatingFamily.2.of_specializes fun τ ↦ ⟨(), h_spec τ⟩⟩

theorem isIntegral_orbitBaseScheme (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := by
  obtain ⟨τ₀, -, hdense⟩ := exists_generic_orbitBaseClosure M 𝔫 c₀
  have : IrreducibleSpace (orbitBaseScheme M 𝔫 c₀) := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← hdense.closure_range]
    have h_rng : Set.range (fun _ : Unit ↦
        ((orbitBaseClosure M 𝔫 c₀).point τ₀).left (IsLocalRing.closedPoint ℂ)) =
        {((orbitBaseClosure M 𝔫 c₀).point τ₀).left (IsLocalRing.closedPoint ℂ)} := by ext x; simp
    rw [h_rng]; exact isIrreducible_singleton.closure
  have : IsReduced (orbitBaseScheme M 𝔫 c₀) := (orbitBaseClosure M 𝔫 c₀).isSeparatingFamily.1
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem exists_orbitBaseActOver (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) :
    ∃ g : (orbitBaseClosure M 𝔫 c₀).scheme ⟶ (orbitBaseClosure M 𝔫 c₀).scheme,
      (∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
        g ≫ (orbitBaseClosure M 𝔫 c₀).proj j = (orbitBaseClosure M 𝔫 c₀).proj (j.1 * h, j.2)) ∧
      ∀ τ : HilbertHalfSpace F,
        (orbitBaseClosure M 𝔫 c₀).point τ ≫ g =
          (orbitBaseClosure M 𝔫 c₀).point ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ) :=
  (orbitBaseClosure M 𝔫 c₀).exists_lift
    (fun τ ↦ (orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ)
    (fun j ↦ (orbitBaseClosure M 𝔫 c₀).proj (j.1 * h, j.2))
    fun τ j ↦ by
      rw [ReducedClosure.point_comp_proj]
      dsimp only [orbitBasePts]
      have hmul : orbitElem M 𝔫 c₀ j.1 j.2 • (orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ =
          (orbitRep P 𝔫 c₀ j.2 *
            ((orbitG0Rep M 𝔫 c₀ j.1 * orbitG0Rep M 𝔫 c₀ h : diamondOrbitSubgroup P 𝔫 c₀) :
              GL (Fin 2) F)) • τ := by
        rw [← gl2_mul_smul]; simp [orbitElem, mul_assoc]
      rw [hmul]
      exact (etaU_and_torsion_eq_of_mk_eq M 𝔫 c₀
        (γ₁ := orbitG0Rep M 𝔫 c₀ (j.1 * h)) (γ₂ := orbitG0Rep M 𝔫 c₀ j.1 * orbitG0Rep M 𝔫 c₀ h)
        (by rw [mk_orbitG0Rep, QuotientGroup.mk_mul, mk_orbitG0Rep, mk_orbitG0Rep]) j.2 τ).2.2

/-- Equivariant `Over (Spec M.OGlob)` endomorphism of `Z_{c₀}` induced by `h : OrbitG0 M 𝔫 c₀`. -/
def orbitBaseActOver (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) :
    (orbitBaseClosure M 𝔫 c₀).scheme ⟶ (orbitBaseClosure M 𝔫 c₀).scheme :=
  (exists_orbitBaseActOver M 𝔫 c₀ h).choose

theorem orbitBaseActOver_proj (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    orbitBaseActOver M 𝔫 c₀ h ≫ (orbitBaseClosure M 𝔫 c₀).proj j =
      (orbitBaseClosure M 𝔫 c₀).proj (j.1 * h, j.2) :=
  (exists_orbitBaseActOver M 𝔫 c₀ h).choose_spec.1 j

theorem orbitBaseActOver_point (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) (τ : HilbertHalfSpace F) :
    (orbitBaseClosure M 𝔫 c₀).point τ ≫ orbitBaseActOver M 𝔫 c₀ h =
      (orbitBaseClosure M 𝔫 c₀).point ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ) :=
  (exists_orbitBaseActOver M 𝔫 c₀ h).choose_spec.2 τ

lemma orbitBaseActOver_one (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : orbitBaseActOver M 𝔫 c₀ 1 = 𝟙 _ :=
  (orbitBaseClosure M 𝔫 c₀).hom_ext fun j ↦ by
    rw [orbitBaseActOver_proj, mul_one, Category.id_comp]

lemma orbitBaseActOver_mul (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h₁ h₂ : OrbitG0 M 𝔫 c₀) :
    orbitBaseActOver M 𝔫 c₀ (h₁ * h₂) =
      orbitBaseActOver M 𝔫 c₀ h₂ ≫ orbitBaseActOver M 𝔫 c₀ h₁ :=
  (orbitBaseClosure M 𝔫 c₀).hom_ext fun j ↦ by
    rw [orbitBaseActOver_proj, Category.assoc, orbitBaseActOver_proj, orbitBaseActOver_proj, mul_assoc]

/-- Automorphism action `OrbitG0 M 𝔫 c₀ →* Aut (orbitBaseScheme M 𝔫 c₀)` over `Spec M.OGlob`. -/
def orbitBaseAct (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : OrbitG0 M 𝔫 c₀ →* Aut (orbitBaseScheme M 𝔫 c₀) where
  toFun h :=
    ⟨{ hom := (orbitBaseActOver M 𝔫 c₀ h).left
       inv := (orbitBaseActOver M 𝔫 c₀ h⁻¹).left
       hom_inv_id := by
         rw [← Over.comp_left, ← orbitBaseActOver_mul, inv_mul_cancel, orbitBaseActOver_one]; rfl
       inv_hom_id := by
         rw [← Over.comp_left, ← orbitBaseActOver_mul, mul_inv_cancel, orbitBaseActOver_one]; rfl }⟩
  map_one' := by
    apply Aut.ext; apply Iso.ext; exact congrArg Over.Hom.left (orbitBaseActOver_one M 𝔫 c₀)
  map_mul' h₁ h₂ := by
    apply Aut.ext; apply Iso.ext; exact congrArg Over.Hom.left (orbitBaseActOver_mul M 𝔫 c₀ h₁ h₂)

theorem orbitBaseAct_over (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) :
    (orbitBaseAct M 𝔫 c₀ h).asIso.hom ≫ orbitBaseBase M 𝔫 c₀ = orbitBaseBase M 𝔫 c₀ :=
  (orbitBaseActOver M 𝔫 c₀ h).w

end OrbitBaseClosure

end Lib.HilbertModularForms.Silliman.ConstTerm
