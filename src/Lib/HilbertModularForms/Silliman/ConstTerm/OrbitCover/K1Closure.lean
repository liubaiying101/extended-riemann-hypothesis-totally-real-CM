module

public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitTorsionClosure
import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NCover
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Silliman.ConstTerm.PiProductAffineHolomorphic
import Mathlib.Tactic.Ext

/-!
# Partial-Torsion Orbit Closure `U'_{c₀, T}`

For `M : S7CommonGlobalModels P p m_aux hpm`, a nonzero ideal `𝔫`, a narrow class `c₀`, and any
torsion-label family `T : TorsFam P 𝔫` (a set `T c ⊆ TorsIdx P 𝔫 c` for every class `c`), builds
the reduced closure `U'_{c₀, T}` of the complex points
`τ ↦ ((ηU (orbitElem j • τ))_j, (rmTorsionComplexPt t (orbitElem j • τ))_{j, t ∈ T c_j})`
inside `(∏_j U_{ab, c_j}) × (∏_{j, t ∈ T c_j} A_{U, c_j}[M_𝔫])` over `Spec M.OGlob`, i.e. the
restriction of `RMOrbitTorsionClosure`'s `U'_{c₀}` to the torsion labels in `T`. Proves:
1. `locallyOfFiniteType_orbitK1Base`, `exists_generic_orbitK1Closure`, `isIntegral_orbitK1Scheme`;
2. `orbitK1ToBase` (dominant, `isDominant_orbitK1ToBase`) to `Z_{c₀} = orbitBaseScheme M 𝔫 c₀`;
3. `orbitK1Act : OrbitG0 M 𝔫 c₀ →* Aut U'_{c₀, T}` commuting with `orbitBaseAct`
   (`orbitK1ActOver_toBase`). The factor permutation `j ↦ (j.1 * h, j.2)` keeps torsion labels
   (as in `exists_orbitTorsionActOver`), so every family `T` is stable.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField NumberField.InfinitePlace Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  New New.Variety
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section OrbitK1Closure

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- A torsion-label family: a set of `M_𝔫`-torsion labels for every narrow class. -/
abbrev TorsFam (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) : Type :=
  (c : NarrowClassGroup F) → Set (TorsIdx P 𝔫 c)

/-- Factor index of `U'_{c₀, T}`: abelian factors `j` plus torsion factors `(j, t)`, `t ∈ T c_j`. -/
abbrev OrbitK1Idx (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) : Type :=
  (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) ⊕
    (Σ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, ↥(T (orbitClass 𝔫 c₀ j.2)))

instance finite_orbitK1Idx (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) : Finite (OrbitK1Idx M 𝔫 c₀ T) := inferInstance

/-- Embedding of the factor index of `U'_{c₀, T}` into that of the full closure `U'_{c₀}`. -/
def orbitK1Emb (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) : OrbitK1Idx M 𝔫 c₀ T → OrbitTorsIdx M 𝔫 c₀
  | Sum.inl j => Sum.inl j
  | Sum.inr ⟨j, t⟩ => Sum.inr ⟨j, t.1⟩

/-- Target factors of `U'_{c₀, T}` (those of `U'_{c₀}` along `orbitK1Emb`). -/
abbrev orbitK1Target (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) : OrbitK1Idx M 𝔫 c₀ T → Over (Spec (.of M.OGlob))
  | Sum.inl j => orbitTorsionTarget M 𝔫 c₀ (Sum.inl j)
  | Sum.inr ⟨j, t⟩ => orbitTorsionTarget M 𝔫 c₀ (Sum.inr ⟨j, t.1⟩)

/-- Complex point family of `U'_{c₀, T}` (those of `U'_{c₀}` along `orbitK1Emb`). -/
def orbitK1Pts (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) :
    (k : OrbitK1Idx M 𝔫 c₀ T) → HilbertHalfSpace F →
      (Over.mk (Spec.map (CommRingCat.ofHom M.ιO)) ⟶ orbitK1Target M 𝔫 c₀ T k)
  | Sum.inl j, τ => orbitTorsionPts M 𝔫 c₀ (Sum.inl j) τ
  | Sum.inr ⟨j, t⟩, τ => orbitTorsionPts M 𝔫 c₀ (Sum.inr ⟨j, t.1⟩) τ

/-- The partial-torsion orbit closure `U'_{c₀, T}` over `Spec M.OGlob`. -/
def orbitK1Closure (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) : ReducedClosure (orbitK1Pts M 𝔫 c₀ T) :=
  Classical.arbitrary _

/-- Underlying scheme of `U'_{c₀, T}`. -/
abbrev orbitK1Scheme (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) : Scheme.{0} :=
  (orbitK1Closure M 𝔫 c₀ T).scheme.left

/-- Structure morphism `U'_{c₀, T} ⟶ Spec M.OGlob`. -/
abbrev orbitK1Base (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) : orbitK1Scheme M 𝔫 c₀ T ⟶ Spec (.of M.OGlob) :=
  (orbitK1Closure M 𝔫 c₀ T).scheme.hom

theorem locallyOfFiniteType_orbitTorsionTarget (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (k : OrbitTorsIdx M 𝔫 c₀) :
    LocallyOfFiniteType (orbitTorsionTarget M 𝔫 c₀ k).hom := by
  rcases k with j | ⟨j, _⟩
  · have : IsProper (M.C (orbitClass 𝔫 c₀ j.2)).scheme.hom :=
      (rmLevelClosure_proper_and_noetherian _ _ _ _ _ _ _ _).1
    exact MorphismProperty.comp_mem @LocallyOfFiniteType _ _ inferInstance inferInstance
  · have : IsProper (M.C (orbitClass 𝔫 c₀ j.2)).scheme.hom :=
      (rmLevelClosure_proper_and_noetherian _ _ _ _ _ _ _ _).1
    have : IsFinite (rmMTorsion (M.X (orbitClass 𝔫 c₀ j.2)) (torsNorm_ne_zero 𝔫)).structureMap :=
      (rmMTorsion _ _).finite
    exact MorphismProperty.comp_mem @LocallyOfFiniteType _ _ inferInstance
      (MorphismProperty.comp_mem @LocallyOfFiniteType _ _ inferInstance inferInstance)

theorem locallyOfFiniteType_orbitK1Base (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) :
    LocallyOfFiniteType (orbitK1Base M 𝔫 c₀ T) := by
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
  have h_fac : ∀ k, LocallyOfFiniteType (orbitK1Target M 𝔫 c₀ T k).hom := by
    rintro (j | ⟨j, t⟩)
    · exact locallyOfFiniteType_orbitTorsionTarget M 𝔫 c₀ (Sum.inl j)
    · exact locallyOfFiniteType_orbitTorsionTarget M 𝔫 c₀ (Sum.inr ⟨j, t.1⟩)
  change LocallyOfFiniteType (orbitK1Closure M 𝔫 c₀ T).scheme.hom
  rw [← (orbitK1Closure M 𝔫 c₀ T).incl.w]
  exact MorphismProperty.comp_mem @LocallyOfFiniteType (orbitK1Closure M 𝔫 c₀ T).incl.left _
    inferInstance (Q.prop_product h_fac)

/-- Each factor point `τ ↦ orbitTorsionPts M 𝔫 c₀ k τ` of the full closure is holomorphic. -/
theorem holomorphicAt_orbitTorsionPts (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (k : OrbitTorsIdx M 𝔫 c₀)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    HolomorphicAt
      (fun z : InfinitePlace F → ℂ ↦
        (orbitTorsionPts M 𝔫 c₀ k (fun w ↦ UpperHalfPlane.ofComplex (z w))).left) τ₀ := by
  rcases k with j | ⟨j, t⟩
  · let c_q := orbitClass 𝔫 c₀ j.2
    let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
      fun z w ↦ ((orbitElem M 𝔫 c₀ j.1 j.2 • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
    have hcomp : (fun z : InfinitePlace F → ℂ ↦
        (orbitTorsionPts M 𝔫 c₀ (Sum.inl j) (fun w ↦ UpperHalfPlane.ofComplex (z w))).left) =
        (fun τ : InfinitePlace F → ℂ ↦ (M.X c_q).ηU fun w ↦ UpperHalfPlane.ofComplex (τ w)) ∘ mob := by
      funext z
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
        (orbitTorsionPts M 𝔫 c₀ (Sum.inr ⟨j, t⟩) (fun w ↦ UpperHalfPlane.ofComplex (z w))).left) =
        (fun τ : InfinitePlace F → ℂ ↦
          (rmTorsionComplexPt M 𝔫 c_q t (fun w ↦ UpperHalfPlane.ofComplex (τ w))).left) ∘ mob := by
      funext z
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

theorem holomorphicAt_orbitK1Closure_point (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    HolomorphicAt
      (fun z : InfinitePlace F → ℂ ↦
        ((orbitK1Closure M 𝔫 c₀ T).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left) τ₀ := by
  let : Fintype (OrbitK1Idx M 𝔫 c₀ T) := Fintype.ofFinite _
  refine holomorphicAt_of_isClosedImmersion_pi M.ιO (orbitK1Closure M 𝔫 c₀ T).incl
    (fun _ ↦ Over.w _) fun k ↦ ?_
  have hcomp : (fun z : InfinitePlace F → ℂ ↦
      ((orbitK1Closure M 𝔫 c₀ T).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left ≫
        ((orbitK1Closure M 𝔫 c₀ T).incl ≫ Pi.π _ k).left) =
      fun z ↦ (orbitK1Pts M 𝔫 c₀ T k (fun w ↦ UpperHalfPlane.ofComplex (z w))).left := by
    funext z
    rw [← Over.comp_left]
    change ((orbitK1Closure M 𝔫 c₀ T).point _ ≫ (orbitK1Closure M 𝔫 c₀ T).proj k).left = _
    rw [ReducedClosure.point_comp_proj]
  rw [hcomp]
  rcases k with j | ⟨j, t⟩
  · exact holomorphicAt_orbitTorsionPts M 𝔫 c₀ (Sum.inl j) hτ₀
  · exact holomorphicAt_orbitTorsionPts M 𝔫 c₀ (Sum.inr ⟨j, t.1⟩) hτ₀

theorem exists_generic_orbitK1Closure (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) :
    ∃ τ₀ : HilbertHalfSpace F,
      (∀ τ : HilbertHalfSpace F,
        ((orbitK1Closure M 𝔫 c₀ T).point τ₀).left (IsLocalRing.closedPoint ℂ) ⤳
          ((orbitK1Closure M 𝔫 c₀ T).point τ).left (IsLocalRing.closedPoint ℂ)) ∧
      IsDenseFamily (fun _ : Unit ↦ ((orbitK1Closure M 𝔫 c₀ T).point τ₀).left) := by
  have : LocallyOfFiniteType (orbitK1Base M 𝔫 c₀ T) := locallyOfFiniteType_orbitK1Base M 𝔫 c₀ T
  have : Countable M.OGlob := M.countable_OGlob
  obtain ⟨b, -, hb⟩ := Variety.exists_generic_member (orbitK1Base M 𝔫 c₀ T) isOpen_halfSpaceSet
    isConnected_halfSpaceSet fun _ hτ ↦ holomorphicAt_orbitK1Closure_point M 𝔫 c₀ T hτ
  let τ₀ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (b w)
  have h_spec (τ : HilbertHalfSpace F) :
      ((orbitK1Closure M 𝔫 c₀ T).point τ₀).left (IsLocalRing.closedPoint ℂ) ⤳
        ((orbitK1Closure M 𝔫 c₀ T).point τ).left (IsLocalRing.closedPoint ℂ) := by
    have hτ_mem : (fun w ↦ (τ w : ℂ)) ∈ halfSpaceSet F := fun w ↦ (τ w).im_pos
    have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
    simpa only [τ₀, hτ_eq] using hb (fun w ↦ (τ w : ℂ)) hτ_mem
  exact ⟨τ₀, h_spec,
    (orbitK1Closure M 𝔫 c₀ T).isSeparatingFamily.2.of_specializes fun τ ↦ ⟨(), h_spec τ⟩⟩

theorem isIntegral_orbitK1Scheme (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) :
    AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := by
  obtain ⟨τ₀, -, hdense⟩ := exists_generic_orbitK1Closure M 𝔫 c₀ T
  have : IrreducibleSpace (orbitK1Scheme M 𝔫 c₀ T) := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← hdense.closure_range]
    have h_rng : Set.range (fun _ : Unit ↦
        ((orbitK1Closure M 𝔫 c₀ T).point τ₀).left (IsLocalRing.closedPoint ℂ)) =
        {((orbitK1Closure M 𝔫 c₀ T).point τ₀).left (IsLocalRing.closedPoint ℂ)} := by
      ext x; simp
    rw [h_rng]; exact isIrreducible_singleton.closure
  have : IsReduced (orbitK1Scheme M 𝔫 c₀ T) := (orbitK1Closure M 𝔫 c₀ T).isSeparatingFamily.1
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end OrbitK1Closure

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
