module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import TauCeti.AlgebraicGeometry.Limits.Affine.Localization
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation
import TauCeti.AlgebraicGeometry.LineBundle.Hom
import TauCeti.AlgebraicGeometry.LineBundle.Limit

/-!
# Stalk Limit Presentations and Generic-Point Extensionality

For a point `x` of a scheme `X`:
1. `stalkCone x`, `stalkConeIsLimit x`: `Spec 𝒪_{X,x}` as the cofiltered limit of the principal
   affine open neighbourhoods `D(f) ⊆ stalkAffine x` of `x`, with open immersions
   `stalkStage x s : D(f_s) ⟶ X` satisfying `stalkCone_π_stalkStage` and
   `stalkDiagram_map_stalkStage`, and `x ∈ (stalkStage x s).opensRange`.
2. `overHom_ext_of_generic`: on an integral `X`, two morphisms `u v : Z ⟶ Y` in `Over X` (with
   `Z ⟶ X` quasi-compact, universally open, `Z` reduced, `Y ⟶ X` locally of finite type and
   separated) agreeing after base change to `Spec K(X)` are equal.
3. `invertibleHom_ext_of_generic`: on an integral `X`, two morphisms of invertible sheaves agreeing
   after pullback to `Spec K(X)` are equal.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

universe u

section StalkLimit

variable {X : Scheme.{u}} (x : X)

lemma exists_affine_nbhd :
    ∃ U ∈ X.affineOpens, x ∈ U ∧ U ≤ (⊤ : X.Opens) :=
  Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (show x ∈ (⊤ : X.Opens) from trivial)

/-- A chosen affine open neighbourhood of `x`. -/
def stalkAffine : X.Opens := (exists_affine_nbhd x).choose

lemma isAffineOpen_stalkAffine : IsAffineOpen (stalkAffine x) :=
  (exists_affine_nbhd x).choose_spec.1

lemma mem_stalkAffine : x ∈ stalkAffine x :=
  (exists_affine_nbhd x).choose_spec.2.1

/-- The complement of the prime of `x` in `Γ(X, stalkAffine x)`. -/
abbrev stalkSubmonoid : Submonoid Γ(X, stalkAffine x) :=
  ((isAffineOpen_stalkAffine x).primeIdealOf ⟨x, mem_stalkAffine x⟩).asIdeal.primeCompl

/-- The germ algebra structure of `𝒪_{X,x}` over `Γ(X, stalkAffine x)`. -/
abbrev stalkAlgebra : Algebra Γ(X, stalkAffine x) (X.presheaf.stalk x) :=
  TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, mem_stalkAffine x⟩

lemma isLocalization_stalkAlgebra :
    @IsLocalization _ _ (stalkSubmonoid x) (X.presheaf.stalk x) _ (stalkAlgebra x) :=
  letI := stalkAlgebra x
  (isAffineOpen_stalkAffine x).isLocalization_stalk ⟨x, mem_stalkAffine x⟩

/-- The cofiltered diagram of principal affine neighbourhoods `D(∏ s)` of `x`. -/
abbrev stalkDiagram : (Finset (stalkSubmonoid x))ᵒᵖ ⥤ Scheme.{u} :=
  (stalkSubmonoid x).localizationAwaySpecDiagram

/-- The cone `Spec 𝒪_{X,x} ⟶ D(∏ s)`. -/
def stalkCone : Cone (stalkDiagram x) :=
  letI := stalkAlgebra x
  haveI := isLocalization_stalkAlgebra x
  (stalkSubmonoid x).localizationAwaySpecCone (X.presheaf.stalk x)

lemma stalkCone_pt : (stalkCone x).pt = Spec (X.presheaf.stalk x) := rfl

/-- `Spec 𝒪_{X,x}` is the limit of the principal affine neighbourhoods of `x`. -/
def stalkConeIsLimit : IsLimit (stalkCone x) :=
  letI := stalkAlgebra x
  haveI := isLocalization_stalkAlgebra x
  (stalkSubmonoid x).localizationAwaySpecConeIsLimit (X.presheaf.stalk x)

/-- The open immersion `D(∏ s) ⟶ X`. -/
def stalkStage (s : (Finset (stalkSubmonoid x))ᵒᵖ) : (stalkDiagram x).obj s ⟶ X :=
  (stalkSubmonoid x).localizationAwaySpecToSpec s ≫ (isAffineOpen_stalkAffine x).fromSpec

instance (s : (Finset (stalkSubmonoid x))ᵒᵖ) : IsOpenImmersion (stalkStage x s) := by
  unfold stalkStage; infer_instance

@[reassoc]
lemma stalkDiagram_map_stalkStage {s s' : (Finset (stalkSubmonoid x))ᵒᵖ} (f : s ⟶ s') :
    (stalkDiagram x).map f ≫ stalkStage x s' = stalkStage x s := by
  unfold stalkStage
  exact (stalkSubmonoid x).localizationAwaySpecDiagram_map_localizationAwaySpecToSpec_assoc f _

@[reassoc]
lemma stalkCone_π_stalkStage (s : (Finset (stalkSubmonoid x))ᵒᵖ) :
    (stalkCone x).π.app s ≫ stalkStage x s = X.fromSpecStalk x := by
  let := stalkAlgebra x
  have := isLocalization_stalkAlgebra x
  have halg : CommRingCat.ofHom (algebraMap Γ(X, stalkAffine x) (X.presheaf.stalk x)) =
      X.presheaf.germ (stalkAffine x) x (mem_stalkAffine x) := by
    rw [TopCat.Presheaf.stalk_open_algebraMap X.presheaf ⟨x, mem_stalkAffine x⟩,
      CommRingCat.ofHom_hom]
  change ((stalkSubmonoid x).localizationAwaySpecCone (X.presheaf.stalk x)).π.app s ≫
    (stalkSubmonoid x).localizationAwaySpecToSpec s ≫ (isAffineOpen_stalkAffine x).fromSpec = _
  rw [Submonoid.localizationAwaySpecCone_π_app_localizationAwaySpecToSpec_assoc,
    ← (isAffineOpen_stalkAffine x).fromSpecStalk_eq_fromSpecStalk (mem_stalkAffine x),
    IsAffineOpen.fromSpecStalk, halg]

lemma mem_opensRange_stalkStage (s : (Finset (stalkSubmonoid x))ᵒᵖ) :
    x ∈ (stalkStage x s).opensRange := by
  have h₁ : ((stalkCone x).π.app s ≫ stalkStage x s)
      (IsLocalRing.closedPoint (X.presheaf.stalk x)) = x := by
    rw [stalkCone_π_stalkStage]; exact Scheme.fromSpecStalk_closedPoint
  exact Scheme.Hom.mem_opensRange.mpr ⟨_, (Scheme.Hom.comp_apply _ _ _).symm.trans h₁⟩

end StalkLimit

section GenericExt

variable {X : Scheme.{u}} [IsIntegral X]

/-- The generic point `Spec K(X) ⟶ X` of an integral scheme. -/
abbrev genericPt (X : Scheme.{u}) [IsIntegral X] :
    Spec X.functionField ⟶ X :=
  X.fromSpecStalk (genericPoint X)

lemma dense_opensRange_of_nonempty {V : Scheme.{u}} (j : V ⟶ X) [IsOpenImmersion j]
    [Nonempty V] : Dense (Set.range j) :=
  j.isOpenEmbedding.isOpenMap.isOpen_range.dense (Set.range_nonempty _)

/-- Naturally isomorphic functors identify the same pairs of morphisms. -/
lemma map_eq_map_iff_of_iso {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (e : F ≅ G)
    {A B : C} {a b : A ⟶ B} : F.map a = F.map b ↔ G.map a = G.map b := by
  constructor <;> intro h
  · rw [← cancel_epi (e.hom.app A), ← e.hom.naturality, ← e.hom.naturality, h]
  · rw [← cancel_epi (e.inv.app A), ← e.inv.naturality, ← e.inv.naturality, h]

omit [IsIntegral X] in
lemma nonempty_of_mem_opensRange {V : Scheme.{u}} (j : V ⟶ X) [IsOpenImmersion j] {y : X}
    (hy : y ∈ j.opensRange) :
    Nonempty V :=
  ⟨(Scheme.Hom.mem_opensRange.mp hy).choose⟩

omit [IsIntegral X] in
lemma overPullback_map_eq_of_eq {A : Scheme.{u}} {f f' : A ⟶ X} (hf : f = f') {Z Y : Over X}
    {u v : Z ⟶ Y} (h : (Over.pullback f).map u = (Over.pullback f).map v) :
    (Over.pullback f').map u = (Over.pullback f').map v := by
  subst hf; exact h

/-- **Generic-point extensionality for `Over`-morphisms.** -/
theorem overHom_ext_of_generic {Z Y : Over X} [QuasiCompact Z.hom] [UniversallyOpen Z.hom]
    [IsReduced Z.left] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom] {u v : Z ⟶ Y}
    (h : (Over.pullback (genericPt X)).map u = (Over.pullback (genericPt X)).map v) :
    u = v := by
  let x := genericPoint X
  let s₀ : (Finset (stalkSubmonoid x))ᵒᵖ := Opposite.op ∅
  rw [show genericPt X = (stalkCone x).π.app s₀ ≫ stalkStage x s₀ from
    (stalkCone_π_stalkStage x s₀).symm] at h
  have h₀ := (map_eq_map_iff_of_iso (Over.pullbackComp _ _)).mp h
  have : QuasiCompact ((Over.pullback (stalkStage x s₀)).obj Z).hom :=
    inferInstanceAs (QuasiCompact (pullback.snd _ _))
  have : LocallyOfFiniteType ((Over.pullback (stalkStage x s₀)).obj Y).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd _ _))
  obtain ⟨k, f, hk⟩ := (stalkConeIsLimit x).exists_overPullback_map_eq_map
    ((Over.pullback (stalkStage x s₀)).map u) ((Over.pullback (stalkStage x s₀)).map v) h₀
  have hk' := (map_eq_map_iff_of_iso (Over.pullbackComp ((stalkDiagram x).map f)
    (stalkStage x s₀))).mpr hk
  replace hk' := overPullback_map_eq_of_eq (stalkDiagram_map_stalkStage x f) hk'
  have : Nonempty ((stalkDiagram x).obj k) :=
    nonempty_of_mem_opensRange (stalkStage x k) (mem_opensRange_stalkStage x k)
  have hdom : IsDominant (pullback.fst Z.hom (stalkStage x k)) := ⟨by
    rw [DenseRange, Scheme.Pullback.range_fst]
    exact (dense_opensRange_of_nonempty (stalkStage x k)).preimage Z.hom.isOpenMap⟩
  have hfst (w : Z ⟶ Y) : ((Over.pullback (stalkStage x k)).map w).left ≫
      pullback.fst Y.hom (stalkStage x k) = pullback.fst Z.hom (stalkStage x k) ≫ w.left :=
    pullback.lift_fst ..
  ext1
  refine ext_of_isDominant_of_isSeparated Y.hom ((Over.w u).trans (Over.w v).symm)
    (pullback.fst Z.hom (stalkStage x k)) ?_
  rw [← hfst, ← hfst, hk']

/-- **Generic-point extensionality for morphisms of invertible sheaves.** -/
theorem invertibleHom_ext_of_generic {L M : TauCeti.AlgebraicGeometry.InvertibleSheaf X}
    {a b : L ⟶ M}
    (h : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (genericPt X)).map a =
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (genericPt X)).map b) :
    a = b := by
  let x := genericPoint X
  let s₀ : (Finset (stalkSubmonoid x))ᵒᵖ := Opposite.op ∅
  rw [show genericPt X = (stalkCone x).π.app s₀ ≫ stalkStage x s₀ from
    (stalkCone_π_stalkStage x s₀).symm] at h
  have h₀ := (map_eq_map_iff_of_iso
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackComp _ _).symm).mp h
  obtain ⟨k, f, hk⟩ :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_pullback_map_eq_of_isLimit
      (stalkConeIsLimit x) h₀
  have hk' := (map_eq_map_iff_of_iso (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackComp
    ((stalkDiagram x).map f) (stalkStage x s₀)).symm).mpr hk
  rw [stalkDiagram_map_stalkStage] at hk'
  set j := stalkStage x k with hj
  have : Nonempty (j.opensRange : X.Opens) :=
    ⟨⟨x, mem_opensRange_stalkStage x k⟩⟩
  rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_map_eq_pullback_map_iff,
    ← map_eq_map_iff_of_iso (Scheme.Modules.restrictFunctorIsoPullback j)] at hk'
  refine ObjectProperty.hom_ext _ ?_
  refine TauCeti.AlgebraicGeometry.InvertibleSheaf.hom_ext_of_app M j.opensRange fun V hV ↦ ?_
  have hV' : j ''ᵁ (j ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf]; exact inf_eq_right.mpr hV
  have happ := congrArg (fun φ ↦ (L.obj.restrictAppIso j (j ⁻¹ᵁ V)).inv ≫
    (Scheme.Modules.Hom.app φ (j ⁻¹ᵁ V)) ≫ (M.obj.restrictAppIso j (j ⁻¹ᵁ V)).hom) hk'
  simp only [Scheme.Modules.restrictFunctor_map_app_restrictAppIso_hom,
    Iso.inv_hom_id_assoc] at happ
  rw [← hV']
  exact happ

end GenericExt

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
