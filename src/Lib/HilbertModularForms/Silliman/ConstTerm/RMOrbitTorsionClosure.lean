module

public import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NCover
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitBaseClosure
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitTorsionPoints
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Silliman.ConstTerm.PiProductAffineHolomorphic
import Mathlib.Tactic.Ext

/-!
# Open `M_𝔫`-Torsion Orbit Closure `U'_{c₀}`, Integrality, Dominance, and `OrbitG0` Action

For `M : S7CommonGlobalModels P p m_aux hpm`, any nonzero ideal `𝔫 : (Ideal (𝓞 F))⁰` (even or
odd), and any narrow class `c₀ : NarrowClassGroup F`, builds the reduced closure `U'_{c₀}` inside
`(∏_{(g, q)} U_{ab, c_q}) × (∏_{(g, q, t)} A_{U, c_q}[M_𝔫])` over `Spec M.OGlob` and proves:
1. `locallyOfFiniteType_orbitTorsionBase`: `U'_{c₀} ⟶ Spec M.OGlob` is locally of finite type.
2. `holomorphicAt_orbitTorsionClosure_point`, `exists_generic_orbitTorsionClosure`, and
   `isIntegral_orbitTorsionScheme`: `U'_{c₀}` is integral with a single dense complex point.
3. `orbitTorsionToBase` & `isDominant_orbitTorsionToBase`: dominant morphism `U'_{c₀} ⟶ Z_{c₀}`.
4. `orbitTorsionAct`: finite equivariant `OrbitG0`-action commuting with `orbitTorsionToBase` and
   `orbitBaseAct`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField NumberField.InfinitePlace Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.Variety
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section OrbitTorsionClosure

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Combined factor index for `U'_{c₀}`: abelian open factors `(g, q)` plus torsion factors `(g, q, t)`. -/
abbrev OrbitTorsIdx (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Type :=
  (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) ⊕
    (Σ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, TorsIdx P 𝔫 (orbitClass 𝔫 c₀ j.2))

instance finite_orbitTorsIdx (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Finite (OrbitTorsIdx M 𝔫 c₀) := inferInstance

/-- Target scheme family for `U'_{c₀}` over `Spec M.OGlob`. -/
abbrev orbitTorsionTarget (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : OrbitTorsIdx M 𝔫 c₀ → Over (Spec (.of M.OGlob))
  | Sum.inl j =>
    Over.mk ((M.X (orbitClass 𝔫 c₀ j.2)).U_ab.ι ≫ (M.C (orbitClass 𝔫 c₀ j.2)).scheme.hom)
  | Sum.inr ⟨j, _⟩ =>
    Over.mk ((rmMTorsion (M.X (orbitClass 𝔫 c₀ j.2)) (torsNorm_ne_zero 𝔫)).structureMap ≫
      (M.X (orbitClass 𝔫 c₀ j.2)).U_ab.ι ≫ (M.C (orbitClass 𝔫 c₀ j.2)).scheme.hom)

/-- Complex point family for `U'_{c₀}`. -/
def orbitTorsionPts (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    (k : OrbitTorsIdx M 𝔫 c₀) → HilbertHalfSpace F →
      (Over.mk (Spec.map (CommRingCat.ofHom M.ιO)) ⟶ orbitTorsionTarget M 𝔫 c₀ k)
  | Sum.inl j, τ =>
    Over.homMk ((M.X (orbitClass 𝔫 c₀ j.2)).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • τ)) (by
      dsimp only [orbitTorsionTarget, Over.mk_hom]
      rw [← Category.assoc, (M.X (orbitClass 𝔫 c₀ j.2)).ηU_eq]
      exact ((M.C (orbitClass 𝔫 c₀ j.2)).point _).w)
  | Sum.inr ⟨j, t⟩, τ =>
    rmTorsionComplexPt M 𝔫 (orbitClass 𝔫 c₀ j.2) t (orbitElem M 𝔫 c₀ j.1 j.2 • τ)

/-- Open `M_𝔫`-torsion orbit closure `U'_{c₀}` over `Spec M.OGlob`. -/
def orbitTorsionClosure (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : ReducedClosure (orbitTorsionPts M 𝔫 c₀) :=
  Classical.arbitrary _

/-- Underlying scheme of `U'_{c₀}`. -/
abbrev orbitTorsionScheme (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Scheme.{0} :=
  (orbitTorsionClosure M 𝔫 c₀).scheme.left

/-- Structure morphism `U'_{c₀} ⟶ Spec M.OGlob`. -/
abbrev orbitTorsionBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : orbitTorsionScheme M 𝔫 c₀ ⟶ Spec (.of M.OGlob) :=
  (orbitTorsionClosure M 𝔫 c₀).scheme.hom

theorem locallyOfFiniteType_orbitTorsionBase (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    LocallyOfFiniteType (orbitTorsionBase M 𝔫 c₀) := by
  let MProp : MorphismProperty Scheme.{0} := @LocallyOfFiniteType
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
    have h_mem := MorphismProperty.comp_mem @LocallyOfFiniteType _ _
      (MorphismProperty.of_isPullback h_pb (hG ⟨.left⟩)) (hG ⟨.right⟩)
    rw [Over.w] at h_mem
    exact Q.prop_of_iso (Limits.HasLimit.isoOfNatIso (Limits.diagramIsoPair G)).symm h_mem
  have : Q.IsClosedUnderFiniteProducts := .mk'
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  have h_fac : ∀ k, LocallyOfFiniteType (orbitTorsionTarget M 𝔫 c₀ k).hom := by
    rintro (j | ⟨j, _⟩)
    · have : IsProper (M.C (orbitClass 𝔫 c₀ j.2)).scheme.hom :=
        (rmLevelClosure_proper_and_noetherian _ _ _ _ _ _ _ _).1
      exact MorphismProperty.comp_mem @LocallyOfFiniteType _ _ inferInstance inferInstance
    · have : IsProper (M.C (orbitClass 𝔫 c₀ j.2)).scheme.hom :=
        (rmLevelClosure_proper_and_noetherian _ _ _ _ _ _ _ _).1
      have : IsFinite (rmMTorsion (M.X (orbitClass 𝔫 c₀ j.2)) (torsNorm_ne_zero 𝔫)).structureMap :=
        (rmMTorsion _ _).finite
      exact MorphismProperty.comp_mem @LocallyOfFiniteType _ _ inferInstance
        (MorphismProperty.comp_mem @LocallyOfFiniteType _ _ inferInstance inferInstance)
  change LocallyOfFiniteType (orbitTorsionClosure M 𝔫 c₀).scheme.hom
  rw [← (orbitTorsionClosure M 𝔫 c₀).incl.w]
  exact MorphismProperty.comp_mem @LocallyOfFiniteType (orbitTorsionClosure M 𝔫 c₀).incl.left _
    inferInstance (Q.prop_product h_fac)

theorem holomorphicAt_orbitTorsionClosure_point (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    HolomorphicAt
      (fun z : InfinitePlace F → ℂ ↦
        ((orbitTorsionClosure M 𝔫 c₀).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left) τ₀ := by
  let : Fintype (OrbitTorsIdx M 𝔫 c₀) := Fintype.ofFinite _
  refine holomorphicAt_of_isClosedImmersion_pi M.ιO (orbitTorsionClosure M 𝔫 c₀).incl
    (fun _ ↦ Over.w _) fun k ↦ ?_
  rcases k with j | ⟨j, t⟩
  · let c_q := orbitClass 𝔫 c₀ j.2
    let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
      fun z w ↦ ((orbitElem M 𝔫 c₀ j.1 j.2 • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
    have hcomp : (fun z : InfinitePlace F → ℂ ↦
        ((orbitTorsionClosure M 𝔫 c₀).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left ≫
          ((orbitTorsionClosure M 𝔫 c₀).incl ≫ Pi.π _ (Sum.inl j)).left) =
        (fun τ : InfinitePlace F → ℂ ↦ (M.X c_q).ηU fun w ↦ UpperHalfPlane.ofComplex (τ w)) ∘ mob := by
      funext z
      rw [← Over.comp_left]
      change ((orbitTorsionClosure M 𝔫 c₀).point _ ≫ (orbitTorsionClosure M 𝔫 c₀).proj (Sum.inl j)).left = _
      rw [ReducedClosure.point_comp_proj]
      change (M.X c_q).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • fun w ↦ UpperHalfPlane.ofComplex (z w)) =
        (M.X c_q).ηU fun w ↦ UpperHalfPlane.ofComplex (mob z w)
      congr 1; funext w
      exact (UpperHalfPlane.ofComplex_apply_of_im_pos
        ((orbitElem M 𝔫 c₀ j.1 j.2 • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos).symm
    rw [hcomp]
    have hτ' : mob τ₀ = fun w ↦ (((orbitElem M 𝔫 c₀ j.1 j.2 •
        fun v ↦ UpperHalfPlane.ofComplex (τ₀ v)) w : UpperHalfPlane) : ℂ) := rfl
    exact (hτ' ▸ rmHalfSpace_holomorphicAt (P.t c_q) (M.he c_q) odd_one (M.hr c_q)
      (by have := M.hr3 c_q; omega) (M.i c_q) M.ιO (M.X c_q) _).comp (g := mob)
      (analyticAt_gl2Plus_mobius (orbitElem_mem_GL2Plus M 𝔫 c₀ j.1 j.2) hτ₀)
  · let c_q := orbitClass 𝔫 c₀ j.2
    let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
      fun z w ↦ ((orbitElem M 𝔫 c₀ j.1 j.2 • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
    have hcomp : (fun z : InfinitePlace F → ℂ ↦
        ((orbitTorsionClosure M 𝔫 c₀).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left ≫
          ((orbitTorsionClosure M 𝔫 c₀).incl ≫ Pi.π _ (Sum.inr ⟨j, t⟩)).left) =
        (fun τ : InfinitePlace F → ℂ ↦
          (rmTorsionComplexPt M 𝔫 c_q t (fun w ↦ UpperHalfPlane.ofComplex (τ w))).left) ∘ mob := by
      funext z
      rw [← Over.comp_left]
      change ((orbitTorsionClosure M 𝔫 c₀).point _ ≫ (orbitTorsionClosure M 𝔫 c₀).proj (Sum.inr ⟨j, t⟩)).left = _
      rw [ReducedClosure.point_comp_proj]
      change (rmTorsionComplexPt M 𝔫 c_q t (orbitElem M 𝔫 c₀ j.1 j.2 •
          fun w ↦ UpperHalfPlane.ofComplex (z w))).left =
        (rmTorsionComplexPt M 𝔫 c_q t (fun w ↦ UpperHalfPlane.ofComplex (mob z w))).left
      congr 2; funext w
      exact (UpperHalfPlane.ofComplex_apply_of_im_pos
        ((orbitElem M 𝔫 c₀ j.1 j.2 • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos).symm
    rw [hcomp]
    have hmem : mob τ₀ ∈ halfSpaceSet F := fun w ↦
      ((orbitElem M 𝔫 c₀ j.1 j.2 • fun v ↦ UpperHalfPlane.ofComplex (τ₀ v) : HilbertHalfSpace F) w).im_pos
    exact (holomorphicAt_rmTorsionComplexPt M 𝔫 c_q t hmem).comp (g := mob)
      (analyticAt_gl2Plus_mobius (orbitElem_mem_GL2Plus M 𝔫 c₀ j.1 j.2) hτ₀)

theorem exists_generic_orbitTorsionClosure (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    ∃ τ₀ : HilbertHalfSpace F,
      (∀ τ : HilbertHalfSpace F,
        ((orbitTorsionClosure M 𝔫 c₀).point τ₀).left (IsLocalRing.closedPoint ℂ) ⤳
          ((orbitTorsionClosure M 𝔫 c₀).point τ).left (IsLocalRing.closedPoint ℂ)) ∧
      IsDenseFamily (fun _ : Unit ↦ ((orbitTorsionClosure M 𝔫 c₀).point τ₀).left) := by
  have : LocallyOfFiniteType (orbitTorsionBase M 𝔫 c₀) :=
    locallyOfFiniteType_orbitTorsionBase M 𝔫 c₀
  have : Countable M.OGlob := M.countable_OGlob
  obtain ⟨b, -, hb⟩ := Variety.exists_generic_member (orbitTorsionBase M 𝔫 c₀) isOpen_halfSpaceSet
    isConnected_halfSpaceSet fun _ hτ ↦ holomorphicAt_orbitTorsionClosure_point M 𝔫 c₀ hτ
  let τ₀ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (b w)
  have h_spec (τ : HilbertHalfSpace F) :
      ((orbitTorsionClosure M 𝔫 c₀).point τ₀).left (IsLocalRing.closedPoint ℂ) ⤳
        ((orbitTorsionClosure M 𝔫 c₀).point τ).left (IsLocalRing.closedPoint ℂ) := by
    have hτ_mem : (fun w ↦ (τ w : ℂ)) ∈ halfSpaceSet F := fun w ↦ (τ w).im_pos
    have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
    simpa only [τ₀, hτ_eq] using hb (fun w ↦ (τ w : ℂ)) hτ_mem
  exact ⟨τ₀, h_spec, (orbitTorsionClosure M 𝔫 c₀).isSeparatingFamily.2.of_specializes fun τ ↦ ⟨(), h_spec τ⟩⟩

theorem isIntegral_orbitTorsionScheme (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    AlgebraicGeometry.IsIntegral (orbitTorsionScheme M 𝔫 c₀) := by
  obtain ⟨τ₀, -, hdense⟩ := exists_generic_orbitTorsionClosure M 𝔫 c₀
  have : IrreducibleSpace (orbitTorsionScheme M 𝔫 c₀) := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← hdense.closure_range]
    have h_rng : Set.range (fun _ : Unit ↦
        ((orbitTorsionClosure M 𝔫 c₀).point τ₀).left (IsLocalRing.closedPoint ℂ)) =
        {((orbitTorsionClosure M 𝔫 c₀).point τ₀).left (IsLocalRing.closedPoint ℂ)} := by ext x; simp
    rw [h_rng]; exact isIrreducible_singleton.closure
  have : IsReduced (orbitTorsionScheme M 𝔫 c₀) := (orbitTorsionClosure M 𝔫 c₀).isSeparatingFamily.1
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem exists_orbitTorsionToBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    ∃ π : (orbitTorsionClosure M 𝔫 c₀).scheme ⟶ (orbitBaseClosure M 𝔫 c₀).scheme,
      (∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
        (π ≫ (orbitBaseClosure M 𝔫 c₀).proj j).left =
          ((orbitTorsionClosure M 𝔫 c₀).proj (Sum.inl j)).left ≫
            rmAugNullMapToC0 (M.X (orbitClass 𝔫 c₀ j.2)) (M.C0_aug (orbitClass 𝔫 c₀ j.2))) ∧
      ∀ τ : HilbertHalfSpace F,
        (orbitTorsionClosure M 𝔫 c₀).point τ ≫ π = (orbitBaseClosure M 𝔫 c₀).point τ := by
  let f (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
      (orbitTorsionClosure M 𝔫 c₀).scheme ⟶ orbitBaseTarget M 𝔫 c₀ j :=
    (orbitTorsionClosure M 𝔫 c₀).proj (Sum.inl j) ≫
      Over.homMk (rmAugNullMapToC0 (M.X (orbitClass 𝔫 c₀ j.2)) (M.C0_aug (orbitClass 𝔫 c₀ j.2))) (by
        let c_q := orbitClass 𝔫 c₀ j.2
        have h1 : rmAugNullMapToC0 (M.X c_q) (M.C0_aug c_q) ≫ (M.C0_aug c_q).scheme.hom =
            rmAugNullMap (M.X c_q) ≫ Limits.prod.snd := by
          rw [← ((M.C0_aug c_q).proj ()).w, ← Category.assoc, rmAugNullMapToC0_comp_proj]; rfl
        exact h1.trans (rmAugNullMap_snd (M.X c_q)))
  obtain ⟨π, hπ_proj, hπ_pt⟩ := (orbitBaseClosure M 𝔫 c₀).exists_lift id f fun τ j ↦ by
    apply Over.OverMorphism.ext
    dsimp only [f]
    rw [Over.comp_left, Over.comp_left, ← Category.assoc, ← Over.comp_left, ReducedClosure.point_comp_proj]
    exact rmAugNullMapToC0_comp_ηU (M.X (orbitClass 𝔫 c₀ j.2)) (M.C0_aug (orbitClass 𝔫 c₀ j.2)) _
  exact ⟨π, fun j ↦ congrArg Over.Hom.left (hπ_proj j), hπ_pt⟩

/-- Dominant `Over (Spec M.OGlob)` morphism `U'_{c₀} ⟶ Z_{c₀}`. -/
def orbitTorsionToBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    (orbitTorsionClosure M 𝔫 c₀).scheme ⟶ (orbitBaseClosure M 𝔫 c₀).scheme :=
  (exists_orbitTorsionToBase M 𝔫 c₀).choose

theorem orbitTorsionToBase_proj (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    (orbitTorsionToBase M 𝔫 c₀ ≫ (orbitBaseClosure M 𝔫 c₀).proj j).left =
      ((orbitTorsionClosure M 𝔫 c₀).proj (Sum.inl j)).left ≫
        rmAugNullMapToC0 (M.X (orbitClass 𝔫 c₀ j.2)) (M.C0_aug (orbitClass 𝔫 c₀ j.2)) :=
  (exists_orbitTorsionToBase M 𝔫 c₀).choose_spec.1 j

theorem orbitTorsionToBase_point (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (τ : HilbertHalfSpace F) :
    (orbitTorsionClosure M 𝔫 c₀).point τ ≫ orbitTorsionToBase M 𝔫 c₀ =
      (orbitBaseClosure M 𝔫 c₀).point τ :=
  (exists_orbitTorsionToBase M 𝔫 c₀).choose_spec.2 τ

theorem isDominant_orbitTorsionToBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : IsDominant (orbitTorsionToBase M 𝔫 c₀).left := by
  refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset (closure_mono ?_)
    (orbitBaseClosure M 𝔫 c₀).isSeparatingFamily.2.closure_range)⟩
  rintro _ ⟨τ, rfl⟩
  let pt : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  exact ⟨((orbitTorsionClosure M 𝔫 c₀).point τ).left pt, by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, orbitTorsionToBase_point]⟩

theorem exists_orbitTorsionActOver (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) :
    ∃ g : (orbitTorsionClosure M 𝔫 c₀).scheme ⟶ (orbitTorsionClosure M 𝔫 c₀).scheme,
      (∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
        g ≫ (orbitTorsionClosure M 𝔫 c₀).proj (Sum.inl j) =
          (orbitTorsionClosure M 𝔫 c₀).proj (Sum.inl (j.1 * h, j.2))) ∧
      (∀ (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : TorsIdx P 𝔫 (orbitClass 𝔫 c₀ j.2)),
        g ≫ (orbitTorsionClosure M 𝔫 c₀).proj (Sum.inr ⟨j, t⟩) =
          (orbitTorsionClosure M 𝔫 c₀).proj (Sum.inr ⟨(j.1 * h, j.2), t⟩)) ∧
      ∀ τ : HilbertHalfSpace F,
        (orbitTorsionClosure M 𝔫 c₀).point τ ≫ g =
          (orbitTorsionClosure M 𝔫 c₀).point ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ) := by
  let f : (k : OrbitTorsIdx M 𝔫 c₀) →
      ((orbitTorsionClosure M 𝔫 c₀).scheme ⟶ orbitTorsionTarget M 𝔫 c₀ k)
    | Sum.inl j => (orbitTorsionClosure M 𝔫 c₀).proj (Sum.inl (j.1 * h, j.2))
    | Sum.inr ⟨j, t⟩ => (orbitTorsionClosure M 𝔫 c₀).proj (Sum.inr ⟨(j.1 * h, j.2), t⟩)
  obtain ⟨g, hg_proj, hg_pt⟩ := (orbitTorsionClosure M 𝔫 c₀).exists_lift
    (fun τ ↦ (orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ) f fun τ k ↦ by
      rcases k with j | ⟨j, t⟩
      · rw [ReducedClosure.point_comp_proj]
        apply Over.OverMorphism.ext
        change (M.X (orbitClass 𝔫 c₀ j.2)).ηU (orbitElem M 𝔫 c₀ (j.1 * h) j.2 • τ) =
          (M.X (orbitClass 𝔫 c₀ j.2)).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • (orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ)
        have hmul : orbitElem M 𝔫 c₀ j.1 j.2 • (orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ =
            (orbitRep P 𝔫 c₀ j.2 *
              ((orbitG0Rep M 𝔫 c₀ j.1 * orbitG0Rep M 𝔫 c₀ h : diamondOrbitSubgroup P 𝔫 c₀) :
                GL (Fin 2) F)) • τ := by
          rw [← gl2_mul_smul]; simp [orbitElem, mul_assoc]
        rw [hmul]
        exact (etaU_and_torsion_eq_of_mk_eq M 𝔫 c₀
          (γ₁ := orbitG0Rep M 𝔫 c₀ (j.1 * h)) (γ₂ := orbitG0Rep M 𝔫 c₀ j.1 * orbitG0Rep M 𝔫 c₀ h)
          (by rw [mk_orbitG0Rep, QuotientGroup.mk_mul, mk_orbitG0Rep, mk_orbitG0Rep]) j.2 τ).1
      · rw [ReducedClosure.point_comp_proj]
        have hmul : orbitElem M 𝔫 c₀ j.1 j.2 • (orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ =
            (orbitRep P 𝔫 c₀ j.2 *
              ((orbitG0Rep M 𝔫 c₀ j.1 * orbitG0Rep M 𝔫 c₀ h : diamondOrbitSubgroup P 𝔫 c₀) :
                GL (Fin 2) F)) • τ := by
          rw [← gl2_mul_smul]; simp [orbitElem, mul_assoc]
        have hinv := etaU_and_torsion_eq_of_mk_eq M 𝔫 c₀
          (γ₁ := orbitG0Rep M 𝔫 c₀ (j.1 * h)) (γ₂ := orbitG0Rep M 𝔫 c₀ j.1 * orbitG0Rep M 𝔫 c₀ h)
          (by rw [mk_orbitG0Rep, QuotientGroup.mk_mul, mk_orbitG0Rep, mk_orbitG0Rep]) j.2 τ
        have : IsClosedImmersion (rmMTorsionι (M.X (orbitClass 𝔫 c₀ j.2)) (torsNorm_ne_zero 𝔫)).left :=
          isClosedImmersion_rmMTorsionι (M.X (orbitClass 𝔫 c₀ j.2)) (torsNorm_ne_zero 𝔫)
        apply Over.OverMorphism.ext
        refine (cancel_mono (rmMTorsionι (M.X (orbitClass 𝔫 c₀ j.2)) (torsNorm_ne_zero 𝔫)).left).1 ?_
        change (rmTorsionComplexPt M 𝔫 (orbitClass 𝔫 c₀ j.2) t (orbitElem M 𝔫 c₀ (j.1 * h) j.2 • τ)).left ≫ _ =
          (rmTorsionComplexPt M 𝔫 (orbitClass 𝔫 c₀ j.2) t
            (orbitElem M 𝔫 c₀ j.1 j.2 • (orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ)).left ≫ _
        rw [hmul, rmTorsionComplexPt_comp_ι, rmTorsionComplexPt_comp_ι]
        exact hinv.2.1 (torsIdxRep t) (torsIdxRep_mem P 𝔫 (orbitClass 𝔫 c₀ j.2) t)
  exact ⟨g, fun j ↦ hg_proj (Sum.inl j), fun j t ↦ hg_proj (Sum.inr ⟨j, t⟩), hg_pt⟩

/-- Equivariant `Over (Spec M.OGlob)` endomorphism of `U'_{c₀}` induced by `h : OrbitG0 M 𝔫 c₀`. -/
def orbitTorsionActOver (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) :
    (orbitTorsionClosure M 𝔫 c₀).scheme ⟶ (orbitTorsionClosure M 𝔫 c₀).scheme :=
  (exists_orbitTorsionActOver M 𝔫 c₀ h).choose

theorem orbitTorsionActOver_proj_inl (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    orbitTorsionActOver M 𝔫 c₀ h ≫ (orbitTorsionClosure M 𝔫 c₀).proj (Sum.inl j) =
      (orbitTorsionClosure M 𝔫 c₀).proj (Sum.inl (j.1 * h, j.2)) :=
  (exists_orbitTorsionActOver M 𝔫 c₀ h).choose_spec.1 j

theorem orbitTorsionActOver_proj_inr (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
    (t : TorsIdx P 𝔫 (orbitClass 𝔫 c₀ j.2)) :
    orbitTorsionActOver M 𝔫 c₀ h ≫ (orbitTorsionClosure M 𝔫 c₀).proj (Sum.inr ⟨j, t⟩) =
      (orbitTorsionClosure M 𝔫 c₀).proj (Sum.inr ⟨(j.1 * h, j.2), t⟩) :=
  (exists_orbitTorsionActOver M 𝔫 c₀ h).choose_spec.2.1 j t

theorem orbitTorsionActOver_toBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) :
    orbitTorsionActOver M 𝔫 c₀ h ≫ orbitTorsionToBase M 𝔫 c₀ =
      orbitTorsionToBase M 𝔫 c₀ ≫ orbitBaseActOver M 𝔫 c₀ h := by
  refine (orbitBaseClosure M 𝔫 c₀).hom_ext fun j ↦ Over.OverMorphism.ext ?_
  rw [Category.assoc, Category.assoc, orbitBaseActOver_proj]
  change (orbitTorsionActOver M 𝔫 c₀ h).left ≫ (orbitTorsionToBase M 𝔫 c₀ ≫
      (orbitBaseClosure M 𝔫 c₀).proj j).left =
    (orbitTorsionToBase M 𝔫 c₀ ≫ (orbitBaseClosure M 𝔫 c₀).proj (j.1 * h, j.2)).left
  rw [orbitTorsionToBase_proj M 𝔫 c₀ j, orbitTorsionToBase_proj M 𝔫 c₀ (j.1 * h, j.2),
    ← Category.assoc, ← Over.comp_left, orbitTorsionActOver_proj_inl]

/-- Automorphism action `OrbitG0 M 𝔫 c₀ →* Aut (orbitTorsionScheme M 𝔫 c₀)` over `Spec M.OGlob`. -/
def orbitTorsionAct (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : OrbitG0 M 𝔫 c₀ →* Aut (orbitTorsionScheme M 𝔫 c₀) :=
  have hone : orbitTorsionActOver M 𝔫 c₀ 1 = 𝟙 _ :=
    (orbitTorsionClosure M 𝔫 c₀).hom_ext fun k ↦ by
      rcases k with j | ⟨j, t⟩
      · rw [orbitTorsionActOver_proj_inl, mul_one, Category.id_comp]
      · rw [orbitTorsionActOver_proj_inr, mul_one, Category.id_comp]
  have hmul (h₁ h₂ : OrbitG0 M 𝔫 c₀) :
      orbitTorsionActOver M 𝔫 c₀ (h₁ * h₂) =
        orbitTorsionActOver M 𝔫 c₀ h₂ ≫ orbitTorsionActOver M 𝔫 c₀ h₁ :=
    (orbitTorsionClosure M 𝔫 c₀).hom_ext fun k ↦ by
      rcases k with j | ⟨j, t⟩
      · rw [orbitTorsionActOver_proj_inl, Category.assoc, orbitTorsionActOver_proj_inl,
          orbitTorsionActOver_proj_inl, mul_assoc]
      · rw [orbitTorsionActOver_proj_inr, Category.assoc, orbitTorsionActOver_proj_inr,
          orbitTorsionActOver_proj_inr, mul_assoc]
  { toFun := fun h ↦
      ⟨{ hom := (orbitTorsionActOver M 𝔫 c₀ h).left
         inv := (orbitTorsionActOver M 𝔫 c₀ h⁻¹).left
         hom_inv_id := by
           rw [← Over.comp_left, ← hmul, inv_mul_cancel, hone]; rfl
         inv_hom_id := by
           rw [← Over.comp_left, ← hmul, mul_inv_cancel, hone]; rfl }⟩
    map_one' := by apply Aut.ext; apply Iso.ext; exact congrArg Over.Hom.left hone
    map_mul' := fun h₁ h₂ ↦ by
      apply Aut.ext; apply Iso.ext; exact congrArg Over.Hom.left (hmul h₁ h₂) }

end OrbitTorsionClosure

end Lib.HilbertModularForms.Silliman.ConstTerm
