module

public import Lib.HilbertModularForms.Silliman.ConstTerm.PiProductAffineHolomorphic
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitBaseClosure
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic

/-!
# Augmented Orbit Closure `orbitAugClosure` and Surjection `orbitAugToBase`

Constructs the reduced closure `orbitAugClosure M 𝔫 c₀` of
`τ ↦ ((M.C_aug (orbitClass 𝔫 c₀ j.2)).point (orbitElem M 𝔫 c₀ j.1 j.2 • τ))_j`
inside `∏_j (M.C_aug (orbitClass 𝔫 c₀ j.2)).scheme` over `Spec M.OGlob`, and proves:
1. `isProper_orbitAugBase` & `locallyOfFiniteType_orbitAugBase`;
2. `holomorphicAt_rmAugLevelClosure_point`, `holomorphicAt_orbitAugClosure_point`,
   `exists_generic_orbitAugClosure` (dense complex point);
3. `isDominant_orbitAugClosure_proj`: every factor projection to `(M.C_aug c_q).scheme.left`
   is dominant;
4. `orbitAugToBase : (orbitAugClosure M 𝔫 c₀).scheme ⟶ (orbitBaseClosure M 𝔫 c₀).scheme`
   compatible with `rmAugProjNull` on every factor (`orbitAugToBase_proj`), proper, dominant,
   and surjective (`surjective_orbitAugToBase`).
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

section OrbitAugClosure

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Target family `{(M.C_aug c_q).scheme}_{(g, q) : OrbitG0 × OrbitQ}` over `Spec M.OGlob`. -/
abbrev orbitAugTarget (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    Over (Spec (.of M.OGlob)) :=
  (M.C_aug (orbitClass 𝔫 c₀ j.2)).scheme

/-- Complex points `τ ↦ (M.C_aug c_q).point (orbitElem g q • τ)`. -/
def orbitAugPts (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (τ : HilbertHalfSpace F) :
    Over.mk (Spec.map (CommRingCat.ofHom M.ιO)) ⟶ orbitAugTarget M 𝔫 c₀ j :=
  (M.C_aug (orbitClass 𝔫 c₀ j.2)).point (orbitElem M 𝔫 c₀ j.1 j.2 • τ)

/-- Augmented orbit closure `⊆ ∏_{(g, q)} (M.C_aug c_q).scheme` over `Spec M.OGlob`. -/
def orbitAugClosure (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : ReducedClosure (orbitAugPts M 𝔫 c₀) :=
  Classical.arbitrary _

/-- Underlying scheme of `orbitAugClosure M 𝔫 c₀`. -/
abbrev orbitAugScheme (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Scheme.{0} :=
  (orbitAugClosure M 𝔫 c₀).scheme.left

/-- Structure morphism `orbitAugScheme M 𝔫 c₀ ⟶ Spec M.OGlob`. -/
abbrev orbitAugBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : orbitAugScheme M 𝔫 c₀ ⟶ Spec (.of M.OGlob) :=
  (orbitAugClosure M 𝔫 c₀).scheme.hom

theorem isProper_orbitAugBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : IsProper (orbitAugBase M 𝔫 c₀) := by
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
  have h_fac : ∀ j, IsProper (orbitAugTarget M 𝔫 c₀ j).hom := fun j ↦
    isProper_rmAugLevelClosure (M.C_aug (orbitClass 𝔫 c₀ j.2))
  change IsProper (orbitAugClosure M 𝔫 c₀).scheme.hom
  rw [← (orbitAugClosure M 𝔫 c₀).incl.w]
  exact MorphismProperty.comp_mem @IsProper (orbitAugClosure M 𝔫 c₀).incl.left _
    inferInstance (Q.prop_product h_fac)

theorem locallyOfFiniteType_orbitAugBase (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    LocallyOfFiniteType (orbitAugBase M 𝔫 c₀) := by
  have : IsProper (orbitAugBase M 𝔫 c₀) := isProper_orbitAugBase M 𝔫 c₀
  infer_instance

/-- The complex point family `τ ↦ ((M.C_aug c).point τ).left` is holomorphic on `halfSpaceSet F`. -/
theorem holomorphicAt_rmAugLevelClosure_point (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    HolomorphicAt
      (fun z : InfinitePlace F → ℂ ↦
        ((M.C_aug c).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left) τ₀ := by
  refine holomorphicAt_of_isClosedImmersion_pi M.ιO (M.C_aug c).incl (fun _ ↦ Over.w _) fun b ↦ ?_
  have hcomp : (fun z : InfinitePlace F → ℂ ↦
      ((M.C_aug c).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left ≫
        ((M.C_aug c).incl ≫ Pi.π _ b).left) =
      fun z ↦ (rmAugLevelPts (M.C c) (M.C0_aug c) b (fun w ↦ UpperHalfPlane.ofComplex (z w))).left := by
    funext z
    rw [← Over.comp_left]
    change ((M.C_aug c).point _ ≫ (M.C_aug c).proj b).left = _
    rw [ReducedClosure.point_comp_proj]
  rw [hcomp]
  cases b
  · exact holomorphicAt_rmLevelClosure_point (P.t c) (M.he c) odd_one (M.hr c)
      (by have := M.hr3 c; omega) (M.i c) M.ιO (M.C c) hτ₀
  · exact holomorphicAt_rmAugNullClosure_point (M.C0_aug c) hτ₀

theorem holomorphicAt_orbitAugClosure_point (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    HolomorphicAt
      (fun z : InfinitePlace F → ℂ ↦
        ((orbitAugClosure M 𝔫 c₀).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left) τ₀ := by
  let : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  refine holomorphicAt_of_isClosedImmersion_pi M.ιO (orbitAugClosure M 𝔫 c₀).incl
    (fun _ ↦ Over.w _) fun j ↦ ?_
  let c_q := orbitClass 𝔫 c₀ j.2
  let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
    fun z w ↦ ((orbitElem M 𝔫 c₀ j.1 j.2 • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
  have hcomp : (fun z : InfinitePlace F → ℂ ↦
      ((orbitAugClosure M 𝔫 c₀).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left ≫
        ((orbitAugClosure M 𝔫 c₀).incl ≫ Pi.π _ j).left) =
      (fun τ : InfinitePlace F → ℂ ↦
        ((M.C_aug c_q).point (fun w ↦ UpperHalfPlane.ofComplex (τ w))).left) ∘ mob := by
    funext z
    rw [← Over.comp_left]
    change ((orbitAugClosure M 𝔫 c₀).point _ ≫ (orbitAugClosure M 𝔫 c₀).proj j).left = _
    rw [ReducedClosure.point_comp_proj]
    dsimp only [orbitAugPts, Function.comp_apply, mob, c_q]
    congr 2; funext w
    exact (UpperHalfPlane.ofComplex_apply_of_im_pos
      ((orbitElem M 𝔫 c₀ j.1 j.2 • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos).symm
  rw [hcomp]
  have hmem : mob τ₀ ∈ halfSpaceSet F := fun w ↦
    ((orbitElem M 𝔫 c₀ j.1 j.2 • fun v ↦ UpperHalfPlane.ofComplex (τ₀ v) : HilbertHalfSpace F) w).im_pos
  exact (holomorphicAt_rmAugLevelClosure_point M c_q hmem).comp (g := mob)
    (analyticAt_gl2Plus_mobius (orbitElem_mem_GL2Plus M 𝔫 c₀ j.1 j.2) hτ₀)

/-- Dense complex point `τ₀` of `orbitAugClosure M 𝔫 c₀`. -/
theorem exists_generic_orbitAugClosure (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    ∃ τ₀ : HilbertHalfSpace F,
      (∀ τ : HilbertHalfSpace F,
        ((orbitAugClosure M 𝔫 c₀).point τ₀).left (IsLocalRing.closedPoint ℂ) ⤳
          ((orbitAugClosure M 𝔫 c₀).point τ).left (IsLocalRing.closedPoint ℂ)) ∧
      IsDenseFamily (fun _ : Unit ↦ ((orbitAugClosure M 𝔫 c₀).point τ₀).left) := by
  have : LocallyOfFiniteType (orbitAugBase M 𝔫 c₀) := locallyOfFiniteType_orbitAugBase M 𝔫 c₀
  have : Countable M.OGlob := M.countable_OGlob
  obtain ⟨b, -, hb⟩ := Variety.exists_generic_member (orbitAugBase M 𝔫 c₀) isOpen_halfSpaceSet
    isConnected_halfSpaceSet fun _ hτ ↦ holomorphicAt_orbitAugClosure_point M 𝔫 c₀ hτ
  let τ₀ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (b w)
  have h_spec (τ : HilbertHalfSpace F) :
      ((orbitAugClosure M 𝔫 c₀).point τ₀).left (IsLocalRing.closedPoint ℂ) ⤳
        ((orbitAugClosure M 𝔫 c₀).point τ).left (IsLocalRing.closedPoint ℂ) := by
    have hτ_mem : (fun w ↦ (τ w : ℂ)) ∈ halfSpaceSet F := fun w ↦ (τ w).im_pos
    have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
    simpa only [τ₀, hτ_eq] using hb (fun w ↦ (τ w : ℂ)) hτ_mem
  exact ⟨τ₀, h_spec,
    (orbitAugClosure M 𝔫 c₀).isSeparatingFamily.2.of_specializes fun τ ↦ ⟨(), h_spec τ⟩⟩

/-- Each factor projection `orbitAugScheme ⟶ (M.C_aug c_q).scheme.left` is dominant. -/
theorem isDominant_orbitAugClosure_proj (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    IsDominant ((orbitAugClosure M 𝔫 c₀).proj j).left := by
  let c_q := orbitClass 𝔫 c₀ j.2
  refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset (closure_mono ?_)
    (M.C_aug c_q).isSeparatingFamily.2.closure_range)⟩
  rintro _ ⟨τ, rfl⟩
  let γ := orbitElem M 𝔫 c₀ j.1 j.2
  let τ' : HilbertHalfSpace F := γ⁻¹ • τ
  have hγτ : γ • τ' = τ := by
    dsimp only [τ']
    rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
  let pt : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  refine ⟨((orbitAugClosure M 𝔫 c₀).point τ').left pt, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ReducedClosure.point_comp_proj]
  change ((M.C_aug c_q).point (γ • τ')).left pt = _
  rw [hγτ]

theorem exists_orbitAugToBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    ∃ π : (orbitAugClosure M 𝔫 c₀).scheme ⟶ (orbitBaseClosure M 𝔫 c₀).scheme,
      (∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
        π ≫ (orbitBaseClosure M 𝔫 c₀).proj j =
          (orbitAugClosure M 𝔫 c₀).proj j ≫ rmAugProjNull (M.C_aug (orbitClass 𝔫 c₀ j.2))) ∧
      ∀ τ : HilbertHalfSpace F,
        (orbitAugClosure M 𝔫 c₀).point τ ≫ π = (orbitBaseClosure M 𝔫 c₀).point τ :=
  (orbitBaseClosure M 𝔫 c₀).exists_lift id
    (fun j ↦ (orbitAugClosure M 𝔫 c₀).proj j ≫ rmAugProjNull (M.C_aug (orbitClass 𝔫 c₀ j.2)))
    fun τ j ↦ by
      rw [← Category.assoc, ReducedClosure.point_comp_proj]
      exact rmAugProjNull_comp_point (M.C_aug (orbitClass 𝔫 c₀ j.2)) _

/-- Comparison morphism `orbitAugClosure ⟶ orbitBaseClosure` over `Spec M.OGlob` induced by
`rmAugProjNull` on every factor. -/
def orbitAugToBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    (orbitAugClosure M 𝔫 c₀).scheme ⟶ (orbitBaseClosure M 𝔫 c₀).scheme :=
  (exists_orbitAugToBase M 𝔫 c₀).choose

theorem orbitAugToBase_proj (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    orbitAugToBase M 𝔫 c₀ ≫ (orbitBaseClosure M 𝔫 c₀).proj j =
      (orbitAugClosure M 𝔫 c₀).proj j ≫ rmAugProjNull (M.C_aug (orbitClass 𝔫 c₀ j.2)) :=
  (exists_orbitAugToBase M 𝔫 c₀).choose_spec.1 j

theorem orbitAugToBase_point (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (τ : HilbertHalfSpace F) :
    (orbitAugClosure M 𝔫 c₀).point τ ≫ orbitAugToBase M 𝔫 c₀ =
      (orbitBaseClosure M 𝔫 c₀).point τ :=
  (exists_orbitAugToBase M 𝔫 c₀).choose_spec.2 τ

theorem isDominant_orbitAugToBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : IsDominant (orbitAugToBase M 𝔫 c₀).left := by
  refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset (closure_mono ?_)
    (orbitBaseClosure M 𝔫 c₀).isSeparatingFamily.2.closure_range)⟩
  rintro _ ⟨τ, rfl⟩
  let pt : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  exact ⟨((orbitAugClosure M 𝔫 c₀).point τ).left pt, by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, orbitAugToBase_point]⟩

theorem isProper_orbitAugToBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : IsProper (orbitAugToBase M 𝔫 c₀).left := by
  have : IsProper (orbitAugBase M 𝔫 c₀) := isProper_orbitAugBase M 𝔫 c₀
  have : IsProper (orbitBaseBase M 𝔫 c₀) := isProper_orbitBaseBase M 𝔫 c₀
  have hcomp : IsProper ((orbitAugToBase M 𝔫 c₀).left ≫ orbitBaseBase M 𝔫 c₀) := by
    rwa [Over.w (orbitAugToBase M 𝔫 c₀)]
  exact IsProper.of_comp (orbitAugToBase M 𝔫 c₀).left (orbitBaseBase M 𝔫 c₀)

/-- `orbitAugToBase` is surjective (proper with dense image). -/
theorem surjective_orbitAugToBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Function.Surjective (orbitAugToBase M 𝔫 c₀).left := by
  have : IsProper (orbitAugToBase M 𝔫 c₀).left := isProper_orbitAugToBase M 𝔫 c₀
  have hdom : IsDominant (orbitAugToBase M 𝔫 c₀).left := isDominant_orbitAugToBase M 𝔫 c₀
  have hcl : IsClosed (Set.range (orbitAugToBase M 𝔫 c₀).left) :=
    (Scheme.Hom.isClosedMap (orbitAugToBase M 𝔫 c₀).left).isClosed_range
  rw [← Set.range_eq_univ, ← hcl.closure_eq]
  exact hdom.denseRange.closure_range

end OrbitAugClosure

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
