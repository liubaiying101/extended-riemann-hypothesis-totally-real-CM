module

public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.IdealTorsionEtaleAux
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

/-!
# Prime-to-`p` `𝔞`-Torsion Subgroup Scheme `A[𝔞]`

Public interface for `idealTorsion A rm 𝔞 h𝔞 hN : FiniteFlatCommGroupScheme S`, proving it is
finite locally free and étale over `S`, embeds as a closed subgroup scheme of `A` with the
expected functor of points, and admits natural inclusions (`𝔟 ≤ 𝔞`) and `𝓞 F`-action.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.GroupScheme
open Lib.HilbertModularForms.Geometry.RMModuli
open scoped NumberField MonObj

namespace Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover

section IdealTorsion

variable {F : Type*} [Field F] [NumberField F]

/-- The `𝔞`-torsion subgroup scheme `A[𝔞]` of `(A, rm)` over `S`, for nonzero `𝔞` with
`IsUnit (Ideal.absNorm 𝔞 : Γ(S, ⊤))`. -/
def idealTorsion {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (rm : RMAction F A) (𝔞 : Ideal (𝓞 F)) (_h𝔞 : 𝔞 ≠ ⊥)
    (hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))) : FiniteFlatCommGroupScheme S :=
  let D := buildListKernel A rm hN (idealGenList 𝔞)
  let ι_full : D.grp.X ⟶ A.toOver := D.incl.hom.hom ≫ torsionι (CommGrp.mk A.toOver) _
  have hmono_incl : Mono D.incl.hom.hom := by
    have := D.closed
    have : Mono D.incl.hom.hom.left := inferInstance
    exact ⟨fun _ _ h ↦ Over.OverMorphism.ext ((cancel_mono D.incl.hom.hom.left).mp
      (congrArg CommaMorphism.left h))⟩
  have hmono : Mono ι_full := inferInstance
  have hcomm : IsCommMonObj D.grp.X :=
    { mul_comm := (cancel_mono ι_full).mp <| by
        rw [Category.assoc, IsMonHom.mul_hom ι_full, ← BraidedCategory.braiding_naturality_assoc,
          IsCommMonObj.mul_comm, ← IsMonHom.mul_hom ι_full] }
  have hfin_N : IsFinite (torsion (CommGrp.mk A.toOver) (Ideal.absNorm 𝔞 : ℤ)).X.hom :=
    isFinite_torsion_of_isUnit A hN
  have hflat_N : Flat (torsion (CommGrp.mk A.toOver) (Ideal.absNorm 𝔞 : ℤ)).X.hom :=
    have := etale_torsion_of_isUnit A hN; inferInstance
  have hlfp_N : LocallyOfFinitePresentation
      (torsion (CommGrp.mk A.toOver) (Ideal.absNorm 𝔞 : ℤ)).X.hom :=
    have := etale_torsion_of_isUnit A hN; inferInstance
  have hcl := D.closed
  have hop := D.open_
  have hw : D.incl.hom.hom.left ≫
      (torsion (CommGrp.mk A.toOver) (Ideal.absNorm 𝔞 : ℤ)).X.hom = D.grp.X.hom :=
    Over.w D.incl.hom.hom
  { carrier := D.grp.X.left
    structureMap := D.grp.X.hom
    grp := D.grp.grp
    comm := hcomm
    finite := by rw [← hw]; exact MorphismProperty.comp_mem @IsFinite _ _ inferInstance hfin_N
    flat := by rw [← hw]; exact MorphismProperty.comp_mem @Flat _ _ inferInstance hflat_N
    locallyOfFinitePresentation := by
      rw [← hw]
      exact MorphismProperty.comp_mem @LocallyOfFinitePresentation _ _ inferInstance hlfp_N }

lemma idealTorsion_toOver {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (rm : RMAction F A) (𝔞 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥)
    (hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))) :
    (idealTorsion A rm 𝔞 h𝔞 hN).toOver =
      (buildListKernel A rm hN (idealGenList 𝔞)).grp.X :=
  rfl

/-- `A[𝔞] → S` is étale when `Ideal.absNorm 𝔞` is a unit on `S`. -/
theorem etale_idealTorsion {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (rm : RMAction F A) (𝔞 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥)
    (hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))) :
    Etale (idealTorsion A rm 𝔞 h𝔞 hN).structureMap := by
  let D := buildListKernel A rm hN (idealGenList 𝔞)
  have hop := D.open_
  have hEt_N : Etale (torsion (CommGrp.mk A.toOver) (Ideal.absNorm 𝔞 : ℤ)).X.hom :=
    etale_torsion_of_isUnit A hN
  change Etale D.grp.X.hom
  rw [← Over.w D.incl.hom.hom]
  exact MorphismProperty.comp_mem @Etale _ _ inferInstance hEt_N

/-- The canonical subgroup scheme inclusion `A[𝔞] ⟶ A` over `S`. -/
def idealTorsionι {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (rm : RMAction F A) (𝔞 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥)
    (hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))) :
    (idealTorsion A rm 𝔞 h𝔞 hN).toOver ⟶ A.toOver :=
  (buildListKernel A rm hN (idealGenList 𝔞)).incl.hom.hom ≫
    torsionι (CommGrp.mk A.toOver) (Ideal.absNorm 𝔞 : ℤ)

instance isMonHom_idealTorsionι {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (rm : RMAction F A) (𝔞 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥)
    (hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))) :
    IsMonHom (idealTorsionι A rm 𝔞 h𝔞 hN) := by
  let D := buildListKernel A rm hN (idealGenList 𝔞)
  have hD : IsMonHom D.incl.hom.hom := D.incl.hom.isMonHom_hom
  change IsMonHom (D.incl.hom.hom ≫ torsionι (CommGrp.mk A.toOver) (Ideal.absNorm 𝔞 : ℤ))
  exact
    ⟨by rw [← Category.assoc, hD.one_hom, IsMonHom.one_hom],
     by rw [← Category.assoc, hD.mul_hom, Category.assoc, IsMonHom.mul_hom,
         ← tensorHom_comp_tensorHom_assoc]⟩

theorem isClosedImmersion_idealTorsionι {S : Scheme.{0}} (A : AbelianScheme S)
    [IsCommMonObj A.toOver] (rm : RMAction F A) (𝔞 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥)
    (hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))) :
    IsClosedImmersion (idealTorsionι A rm 𝔞 h𝔞 hN).left := by
  have hst : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have h1 := (buildListKernel A rm hN (idealGenList 𝔞)).closed
  have h2 := isClosedImmersion_torsionι A (Ideal.absNorm 𝔞 : ℤ)
  exact MorphismProperty.comp_mem @IsClosedImmersion _ _ h1 h2

instance mono_idealTorsionι {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (rm : RMAction F A) (𝔞 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥)
    (hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))) :
    Mono (idealTorsionι A rm 𝔞 h𝔞 hN) := by
  have : IsClosedImmersion (idealTorsionι A rm 𝔞 h𝔞 hN).left :=
    isClosedImmersion_idealTorsionι A rm 𝔞 h𝔞 hN
  have : Mono (idealTorsionι A rm 𝔞 h𝔞 hN).left := inferInstance
  exact ⟨fun _ _ h ↦ Over.OverMorphism.ext ((cancel_mono _).mp (congrArg CommaMorphism.left h))⟩

/-- Functor of points of `A[𝔞]`: a `Z`-point of `A` factors through `A[𝔞]` iff it is killed by
`rm.act a` for every `a ∈ 𝔞`. -/
theorem idealTorsion_point_iff {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (rm : RMAction F A) (𝔞 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥)
    (hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))) {Z : Over S} (x : Z ⟶ A.toOver) :
    (∃ y : Z ⟶ (idealTorsion A rm 𝔞 h𝔞 hN).toOver,
        y ≫ idealTorsionι A rm 𝔞 h𝔞 hN = x) ↔
      ∀ a ∈ 𝔞, x ≫ AbelianScheme.toOverHom (rm.act a) = 1 := by
  rw [kill_ideal_iff_kill_genList A rm 𝔞 x]
  let D := buildListKernel A rm hN (idealGenList 𝔞)
  constructor
  · rintro ⟨y, hy⟩ a ha
    change (y ≫ D.incl.hom.hom) ≫ torsionι (CommGrp.mk A.toOver) (Ideal.absNorm 𝔞 : ℤ) = x at hy
    have hD := (D.point_iff (y ≫ D.incl.hom.hom)).mp ⟨y, rfl⟩ a ha
    rwa [← Category.assoc, hy] at hD
  · intro hx
    have hxN : x ^ (Ideal.absNorm 𝔞 : ℤ) = 1 := by
      have hmem : ((Ideal.absNorm 𝔞 : ℕ) : 𝓞 F) ∈ 𝔞 := by
        simpa using Ideal.absNorm_mem 𝔞
      have hkill := ((kill_ideal_iff_kill_genList A rm 𝔞 x).mpr hx) _ hmem
      have hact : AbelianScheme.toOverHom (rm.act ((Ideal.absNorm 𝔞 : ℕ) : 𝓞 F)) =
          (𝟙 A.toOver) ^ (Ideal.absNorm 𝔞 : ℤ) :=
        toOverHom_rmAct_natCast A rm (Ideal.absNorm 𝔞)
      rw [hact, GrpObj.comp_zpow, Category.comp_id] at hkill
      exact hkill
    obtain ⟨xN, hxN_eq⟩ := (exists_comp_torsionι_iff (G := CommGrp.mk A.toOver)
      (n := (Ideal.absNorm 𝔞 : ℤ)) x).mpr hxN
    obtain ⟨y, hy⟩ := (D.point_iff xN).mpr fun a ha ↦ by
      rw [← Category.assoc, hxN_eq]
      exact hx a ha
    refine ⟨y, ?_⟩
    change y ≫ D.incl.hom.hom ≫ torsionι (CommGrp.mk A.toOver) (Ideal.absNorm 𝔞 : ℤ) = x
    rw [← Category.assoc, hy, hxN_eq]

/-- Lift a point of `A` annihilated by `𝔞` uniquely to `A[𝔞]`. -/
def idealTorsionLift {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (rm : RMAction F A) (𝔞 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥)
    (hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))) {Z : Over S} (x : Z ⟶ A.toOver)
    (hx : ∀ a ∈ 𝔞, x ≫ AbelianScheme.toOverHom (rm.act a) = 1) :
    Z ⟶ (idealTorsion A rm 𝔞 h𝔞 hN).toOver :=
  Classical.choose ((idealTorsion_point_iff A rm 𝔞 h𝔞 hN x).mpr hx)

@[simp, reassoc]
theorem idealTorsionLift_ι {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (rm : RMAction F A) (𝔞 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥)
    (hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))) {Z : Over S} (x : Z ⟶ A.toOver)
    (hx : ∀ a ∈ 𝔞, x ≫ AbelianScheme.toOverHom (rm.act a) = 1) :
    idealTorsionLift A rm 𝔞 h𝔞 hN x hx ≫ idealTorsionι A rm 𝔞 h𝔞 hN = x :=
  Classical.choose_spec ((idealTorsion_point_iff A rm 𝔞 h𝔞 hN x).mpr hx)

theorem idealTorsion_hom_ext {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (rm : RMAction F A) (𝔞 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥)
    (hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))) {Z : Over S}
    {y₁ y₂ : Z ⟶ (idealTorsion A rm 𝔞 h𝔞 hN).toOver}
    (h : y₁ ≫ idealTorsionι A rm 𝔞 h𝔞 hN = y₂ ≫ idealTorsionι A rm 𝔞 h𝔞 hN) :
    y₁ = y₂ :=
  (cancel_mono (idealTorsionι A rm 𝔞 h𝔞 hN)).mp h

theorem idealTorsionι_comp_rmAct {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (rm : RMAction F A) (𝔞 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥)
    (hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))) {a : 𝓞 F} (ha : a ∈ 𝔞) :
    idealTorsionι A rm 𝔞 h𝔞 hN ≫ AbelianScheme.toOverHom (rm.act a) = 1 :=
  (idealTorsion_point_iff A rm 𝔞 h𝔞 hN (idealTorsionι A rm 𝔞 h𝔞 hN)).mp
    ⟨𝟙 _, Category.id_comp _⟩ a ha

/-- If `𝔟 ≤ 𝔞`, then `A[𝔞]` includes into `A[𝔟]` as an open and closed subgroup scheme. -/
def idealTorsionInclusion {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (rm : RMAction F A) {𝔞 𝔟 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥)
    (hNa : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤)))
    (hNb : IsUnit ((Ideal.absNorm 𝔟 : ℕ) : Γ(S, ⊤))) (hle : 𝔟 ≤ 𝔞) :
    (idealTorsion A rm 𝔞 h𝔞 hNa).toOver ⟶ (idealTorsion A rm 𝔟 h𝔟 hNb).toOver :=
  idealTorsionLift A rm 𝔟 h𝔟 hNb (idealTorsionι A rm 𝔞 h𝔞 hNa) fun _ hb ↦
    idealTorsionι_comp_rmAct A rm 𝔞 h𝔞 hNa (hle hb)

@[simp, reassoc]
theorem idealTorsionInclusion_ι {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (rm : RMAction F A) {𝔞 𝔟 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥)
    (hNa : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤)))
    (hNb : IsUnit ((Ideal.absNorm 𝔟 : ℕ) : Γ(S, ⊤))) (hle : 𝔟 ≤ 𝔞) :
    idealTorsionInclusion A rm h𝔞 h𝔟 hNa hNb hle ≫ idealTorsionι A rm 𝔟 h𝔟 hNb =
      idealTorsionι A rm 𝔞 h𝔞 hNa :=
  idealTorsionLift_ι _ _ _ _ _ _ _

instance isMonHom_idealTorsionInclusion {S : Scheme.{0}} (A : AbelianScheme S)
    [IsCommMonObj A.toOver] (rm : RMAction F A) {𝔞 𝔟 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥)
    (h𝔟 : 𝔟 ≠ ⊥) (hNa : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤)))
    (hNb : IsUnit ((Ideal.absNorm 𝔟 : ℕ) : Γ(S, ⊤))) (hle : 𝔟 ≤ 𝔞) :
    IsMonHom (idealTorsionInclusion A rm h𝔞 h𝔟 hNa hNb hle) :=
  ⟨idealTorsion_hom_ext A rm 𝔟 h𝔟 hNb (by simp [IsMonHom.one_hom]),
   idealTorsion_hom_ext A rm 𝔟 h𝔟 hNb (by
     simp only [Category.assoc, idealTorsionInclusion_ι, IsMonHom.mul_hom,
       tensorHom_comp_tensorHom_assoc])⟩

/-- Any `b : 𝓞 F` acts on `A[𝔞]` by restriction of `rm.act b`. -/
def idealTorsionMap {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (rm : RMAction F A) (𝔞 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥)
    (hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))) (b : 𝓞 F) :
    (idealTorsion A rm 𝔞 h𝔞 hN).toOver ⟶ (idealTorsion A rm 𝔞 h𝔞 hN).toOver :=
  idealTorsionLift A rm 𝔞 h𝔞 hN
    (idealTorsionι A rm 𝔞 h𝔞 hN ≫ AbelianScheme.toOverHom (rm.act b)) fun a ha ↦ by
      rw [Category.assoc, toOverHom_rmAct_comm A rm b a, ← Category.assoc,
        idealTorsionι_comp_rmAct A rm 𝔞 h𝔞 hN ha, MonObj.one_comp]

@[simp, reassoc]
theorem idealTorsionMap_ι {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (rm : RMAction F A) (𝔞 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥)
    (hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))) (b : 𝓞 F) :
    idealTorsionMap A rm 𝔞 h𝔞 hN b ≫ idealTorsionι A rm 𝔞 h𝔞 hN =
      idealTorsionι A rm 𝔞 h𝔞 hN ≫ AbelianScheme.toOverHom (rm.act b) :=
  idealTorsionLift_ι _ _ _ _ _ _ _

end IdealTorsion

end Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
