module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexFunctionFieldEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionIndex
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameGlobQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitTorsionClosure
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitTorsionPoints
import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NCover
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNullFiniteCriterion
import Lib.HilbertModularForms.Silliman.ConstTerm.PiProductAffineHolomorphic
import Mathlib.Tactic.Ext

/-!
# Single-Component `μ_𝔫`-Torsion Closure `U_1(c)` and Function Field Finiteness

For `M : S7CommonGlobalModels P p m_aux hpm`, any nonzero ideal `𝔫 : (Ideal (𝓞 F))⁰`, and any
narrow class `c : NarrowClassGroup F`, builds the single-component `μ_𝔫`-torsion closure
`U_1 M 𝔫 c` inside `(M.X c).U_ab × ∏_{t : MuTorsIdx P 𝔫 c} (rmMTorsion (M.X c) _).carrier`
over `Spec M.OGlob`, proves integrality (`isIntegral_U_1`), dominance `u1ToUab` onto `(M.X c).U_ab`,
and `FiniteDimensional ((M.X c).U_ab.toScheme).functionField (U_1 M 𝔫 c).functionField`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField NumberField.InfinitePlace Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.PointFn New.Variety
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section MuTorsionCover

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Product factor index for `U_1(c)`: the base abelian locus `()` plus `MuTorsIdx P 𝔫 c`. -/
abbrev MuTorsTargetIdx (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    Type :=
  Unit ⊕ MuTorsIdx P 𝔫 c

instance finite_muTorsTargetIdx (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : Finite (MuTorsTargetIdx P 𝔫 c) :=
  inferInstance

/-- Target scheme family for `U_1(c)` over `Spec M.OGlob`. -/
abbrev muTorsTarget (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : MuTorsTargetIdx P 𝔫 c → Over (Spec (.of M.OGlob))
  | Sum.inl () => Over.mk ((M.X c).U_ab.ι ≫ (M.C c).scheme.hom)
  | Sum.inr _ =>
    Over.mk ((rmMTorsion (M.X c) (torsNorm_ne_zero 𝔫)).structureMap ≫
      (M.X c).U_ab.ι ≫ (M.C c).scheme.hom)

/-- Complex point family for `U_1(c)`: `(X.ηU τ)` on `inl ()` and
`rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx t) τ` on `inr t`. -/
def muTorsPts (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) :
    (k : MuTorsTargetIdx P 𝔫 c) → HilbertHalfSpace F →
      (Over.mk (Spec.map (CommRingCat.ofHom M.ιO)) ⟶ muTorsTarget M 𝔫 c k)
  | Sum.inl (), τ =>
    Over.homMk ((M.X c).ηU τ) (by
      dsimp only [muTorsTarget, Over.mk_hom]
      rw [← Category.assoc, (M.X c).ηU_eq]
      exact ((M.C c).point τ).w)
  | Sum.inr t, τ =>
    rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t) τ

/-- Single-component `μ_𝔫`-torsion closure `U_1(c)` over `Spec M.OGlob`. -/
def muTorsClosure (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : ReducedClosure (muTorsPts M 𝔫 c) :=
  Classical.arbitrary _

/-- Underlying scheme `U_1(c)` over `Spec M.OGlob`. -/
abbrev U_1 (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : Scheme.{0} :=
  (muTorsClosure M 𝔫 c).scheme.left

/-- Structure morphism `U_1(c) ⟶ Spec M.OGlob`. -/
abbrev sU_1 (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : U_1 M 𝔫 c ⟶ Spec (.of M.OGlob) :=
  (muTorsClosure M 𝔫 c).scheme.hom

/-- Projection `U_1(c) ⟶ (M.X c).U_ab.toScheme`. -/
abbrev u1ToUab (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : U_1 M 𝔫 c ⟶ (M.X c).U_ab.toScheme :=
  ((muTorsClosure M 𝔫 c).proj (Sum.inl ())).left

/-- Projection `U_1(c) ⟶ (rmMTorsion (M.X c) _).carrier` at torsion index `t`. -/
abbrev u1ToTorsion (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (t : MuTorsIdx P 𝔫 c) :
    U_1 M 𝔫 c ⟶ (rmMTorsion (M.X c) (torsNorm_ne_zero 𝔫)).carrier :=
  ((muTorsClosure M 𝔫 c).proj (Sum.inr t)).left

theorem u1ToUab_base (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) :
    u1ToUab M 𝔫 c ≫ ((M.X c).U_ab.ι ≫ (M.C c).scheme.hom) = sU_1 M 𝔫 c :=
  Over.w ((muTorsClosure M 𝔫 c).proj (Sum.inl ()))

theorem locallyOfFiniteType_sU_1 (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : LocallyOfFiniteType (sU_1 M 𝔫 c) := by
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
  have h_fac : ∀ k, LocallyOfFiniteType (muTorsTarget M 𝔫 c k).hom := by
    rintro (_ | t)
    · have : IsProper (M.C c).scheme.hom :=
        (rmLevelClosure_proper_and_noetherian _ _ _ _ _ _ _ _).1
      exact MorphismProperty.comp_mem @LocallyOfFiniteType _ _ inferInstance inferInstance
    · have : IsProper (M.C c).scheme.hom :=
        (rmLevelClosure_proper_and_noetherian _ _ _ _ _ _ _ _).1
      have : IsFinite (rmMTorsion (M.X c) (torsNorm_ne_zero 𝔫)).structureMap :=
        (rmMTorsion _ _).finite
      exact MorphismProperty.comp_mem @LocallyOfFiniteType _ _ inferInstance
        (MorphismProperty.comp_mem @LocallyOfFiniteType _ _ inferInstance inferInstance)
  change LocallyOfFiniteType (muTorsClosure M 𝔫 c).scheme.hom
  rw [← (muTorsClosure M 𝔫 c).incl.w]
  exact MorphismProperty.comp_mem @LocallyOfFiniteType (muTorsClosure M 𝔫 c).incl.left _
    inferInstance (Q.prop_product h_fac)

theorem holomorphicAt_muTorsClosure_point (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    HolomorphicAt
      (fun z : InfinitePlace F → ℂ ↦
        ((muTorsClosure M 𝔫 c).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left) τ₀ := by
  let : Fintype (MuTorsTargetIdx P 𝔫 c) := Fintype.ofFinite _
  refine holomorphicAt_of_isClosedImmersion_pi M.ιO (muTorsClosure M 𝔫 c).incl
    (fun _ ↦ Over.w _) fun k ↦ ?_
  rcases k with ⟨⟩ | t
  · have hcomp : (fun z : InfinitePlace F → ℂ ↦
        ((muTorsClosure M 𝔫 c).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left ≫
          ((muTorsClosure M 𝔫 c).incl ≫ Pi.π _ (Sum.inl ())).left) =
        (fun τ : InfinitePlace F → ℂ ↦ (M.X c).ηU fun w ↦ UpperHalfPlane.ofComplex (τ w)) := by
      funext z
      rw [← Over.comp_left]
      change ((muTorsClosure M 𝔫 c).point _ ≫ (muTorsClosure M 𝔫 c).proj (Sum.inl ())).left = _
      rw [ReducedClosure.point_comp_proj]; rfl
    rw [hcomp]
    have hτ_eq : (fun w ↦ ((UpperHalfPlane.ofComplex (τ₀ w) : UpperHalfPlane) : ℂ)) = τ₀ :=
      funext fun w ↦ congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hτ₀ w))
    exact hτ_eq ▸ rmHalfSpace_holomorphicAt (P.t c) (M.he c) odd_one (M.hr c)
      (by have := M.hr3 c; omega) (M.i c) M.ιO (M.X c) (fun w ↦ UpperHalfPlane.ofComplex (τ₀ w))
  · have hcomp : (fun z : InfinitePlace F → ℂ ↦
        ((muTorsClosure M 𝔫 c).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left ≫
          ((muTorsClosure M 𝔫 c).incl ≫ Pi.π _ (Sum.inr t)).left) =
        (fun τ : InfinitePlace F → ℂ ↦
          (rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t)
            (fun w ↦ UpperHalfPlane.ofComplex (τ w))).left) := by
      funext z
      rw [← Over.comp_left]
      change ((muTorsClosure M 𝔫 c).point _ ≫ (muTorsClosure M 𝔫 c).proj (Sum.inr t)).left = _
      rw [ReducedClosure.point_comp_proj]; rfl
    rw [hcomp]
    exact holomorphicAt_rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t) hτ₀

theorem exists_generic_muTorsClosure (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    ∃ τ₀ : HilbertHalfSpace F,
      (∀ τ : HilbertHalfSpace F,
        ((muTorsClosure M 𝔫 c).point τ₀).left (IsLocalRing.closedPoint ℂ) ⤳
          ((muTorsClosure M 𝔫 c).point τ).left (IsLocalRing.closedPoint ℂ)) ∧
      IsDenseFamily (fun _ : Unit ↦ ((muTorsClosure M 𝔫 c).point τ₀).left) := by
  have : LocallyOfFiniteType (sU_1 M 𝔫 c) := locallyOfFiniteType_sU_1 M 𝔫 c
  have : Countable M.OGlob := M.countable_OGlob
  obtain ⟨b, -, hb⟩ := Variety.exists_generic_member (sU_1 M 𝔫 c) isOpen_halfSpaceSet
    isConnected_halfSpaceSet fun _ hτ ↦ holomorphicAt_muTorsClosure_point M 𝔫 c hτ
  let τ₀ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (b w)
  have h_spec (τ : HilbertHalfSpace F) :
      ((muTorsClosure M 𝔫 c).point τ₀).left (IsLocalRing.closedPoint ℂ) ⤳
        ((muTorsClosure M 𝔫 c).point τ).left (IsLocalRing.closedPoint ℂ) := by
    have hτ_mem : (fun w ↦ (τ w : ℂ)) ∈ halfSpaceSet F := fun w ↦ (τ w).im_pos
    have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
    simpa only [τ₀, hτ_eq] using hb (fun w ↦ (τ w : ℂ)) hτ_mem
  exact ⟨τ₀, h_spec,
    (muTorsClosure M 𝔫 c).isSeparatingFamily.2.of_specializes fun τ ↦ ⟨(), h_spec τ⟩⟩

scoped instance isIntegral_U_1 (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := by
  obtain ⟨τ₀, -, hdense⟩ := exists_generic_muTorsClosure M 𝔫 c
  have : IrreducibleSpace (U_1 M 𝔫 c) := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← hdense.closure_range]
    have h_rng : Set.range (fun _ : Unit ↦
        ((muTorsClosure M 𝔫 c).point τ₀).left (IsLocalRing.closedPoint ℂ)) =
        {((muTorsClosure M 𝔫 c).point τ₀).left (IsLocalRing.closedPoint ℂ)} := by ext x; simp
    rw [h_rng]; exact isIrreducible_singleton.closure
  have : IsReduced (U_1 M 𝔫 c) := (muTorsClosure M 𝔫 c).isSeparatingFamily.1
  exact isIntegral_of_irreducibleSpace_of_isReduced _

scoped instance isIntegral_u1_U_ab (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := by
  have : Countable M.OGlob := M.countable_OGlob
  have : AlgebraicGeometry.IsIntegral (M.C c).scheme.left := isIntegral_rmLevelClosure (M.C c)
  have : Nonempty (M.X c).U_ab := ⟨⟨(M.X c).U_ab.ι ((M.X c).ηU (M.X c).τ₀ (IsLocalRing.closedPoint ℂ)), by
    have h := Set.mem_range_self (f := (M.X c).U_ab.ι) ((M.X c).ηU (M.X c).τ₀ (IsLocalRing.closedPoint ℂ))
    rwa [Scheme.Opens.range_ι] at h⟩⟩
  exact isIntegral_of_isOpenImmersion (M.X c).U_ab.ι

scoped instance isDominant_u1ToUab (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : IsDominant (u1ToUab M 𝔫 c) := by
  refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset (closure_mono ?_)
    (M.X c).τ₀_dense.closure_range)⟩
  rintro y ⟨⟨⟩, rfl⟩
  let pt : Spec (.of ℂ) ⟶ U_1 M 𝔫 c := ((muTorsClosure M 𝔫 c).point (M.X c).τ₀).left
  have hcomp : pt ≫ u1ToUab M 𝔫 c = (M.X c).ηU (M.X c).τ₀ := by
    rw [← Over.comp_left]
    change ((muTorsClosure M 𝔫 c).point (M.X c).τ₀ ≫
      (muTorsClosure M 𝔫 c).proj (Sum.inl ())).left = _
    rw [ReducedClosure.point_comp_proj]; rfl
  refine ⟨pt (IsLocalRing.closedPoint ℂ), ?_⟩
  exact (Scheme.Hom.comp_apply pt (u1ToUab M 𝔫 c) (IsLocalRing.closedPoint ℂ)).symm.trans
    (congrArg (fun m : Spec (.of ℂ) ⟶ (M.X c).U_ab.toScheme ↦ m (IsLocalRing.closedPoint ℂ)) hcomp)

theorem rmTorsionComplexPt_comp_structureMap (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) (t : TorsIdx P 𝔫 c) (τ : HilbertHalfSpace F) :
    (rmTorsionComplexPt M 𝔫 c t τ).left ≫
      (rmMTorsion (M.X c) (torsNorm_ne_zero 𝔫)).structureMap = (M.X c).ηU τ := by
  have hw : (rmMTorsionι (M.X c) (torsNorm_ne_zero 𝔫)).left ≫ (M.X c).A_U.hom =
      (rmMTorsion (M.X c) (torsNorm_ne_zero 𝔫)).structureMap :=
    Over.w (rmMTorsionι (M.X c) (torsNorm_ne_zero 𝔫))
  calc (rmTorsionComplexPt M 𝔫 c t τ).left ≫
        (rmMTorsion (M.X c) (torsNorm_ne_zero 𝔫)).structureMap
      = (rmTorsionComplexPt M 𝔫 c t τ).left ≫
          (rmMTorsionι (M.X c) (torsNorm_ne_zero 𝔫)).left ≫ (M.X c).A_U.hom :=
        congrArg ((rmTorsionComplexPt M 𝔫 c t τ).left ≫ ·) hw.symm
    _ = (((M.X c).u τ).expMap (rmPeriodMap τ (torsIdxRep t))).left ≫
          ((M.X c).toFamily ((M.X c).ηU τ)).left ≫ (M.X c).A_U.hom := by
        rw [← Category.assoc, rmTorsionComplexPt_comp_ι, Category.assoc]
    _ = (M.X c).ηU τ := by
        rw [Over.w ((M.X c).toFamily ((M.X c).ηU τ)), Over.map_obj_hom, ← Category.assoc,
          Over.w (((M.X c).u τ).expMap (rmPeriodMap τ (torsIdxRep t)))]
        exact Category.id_comp _

end MuTorsionCover

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
