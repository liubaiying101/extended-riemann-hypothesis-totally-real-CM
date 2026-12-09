module

public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleAbelianQuotient
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMDiamondOrbitGroup
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale
public import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.FormallySmooth
public import TauCeti.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.CategoryTheory.Comma.Over

/-!
# Principal Ideal Isomorphism and Polarization Shift for `A / A[𝔞]`

- `surjective_mulByNat_of_isUnit`: `[m]_A` is surjective when `(m : Γ(S, ⊤))` is a unit.
- `etale_rmAct_of_isUnit_absNorm`: `rm.act α` is étale and surjective when
  `IsUnit (Ideal.absNorm (Ideal.span {α}) : Γ(S, ⊤))`.
- `idealQuotientPrincipalIso`: canonical isomorphism `A / A[(α)] ≅ A` intertwining `φ_{(α)}`
  with `rm.act α`.
- `shiftedPolClass`: natural polarization class shift `c ↦ (NarrowClassGroup.mk 𝔞)⁻¹ ^ 2 * c`,
  matching `RMDiamondOrbitGroup.sqClass`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open IsDedekindDomain NumberField
open Lib.HilbertModularForms
open Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Silliman.ConstTerm
open scoped NumberField MonObj nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover

section PrincipalAndPol

variable {F : Type*} [Field F] [NumberField F]

/-- Multiplication by `m : ℕ` on an abelian scheme is surjective when `(m : Γ(S, ⊤))` is a unit. -/
theorem surjective_mulByNat_of_isUnit {S : Scheme.{0}} (A : AbelianScheme S)
    [IsCommMonObj A.toOver] {m : ℕ} (hm : IsUnit (m : Γ(S, ⊤))) :
    Surjective (mulByNatOver A m).left := by
  have : Etale (mulByNatOver A m).left := etale_mulByNatHom_of_isUnit A hm
  have : IsFinite (mulByNatOver A m).left := isFinite_mulByNatHom_of_isUnit A hm
  have hclopen : IsClopen (Set.range (mulByNatOver A m).left) :=
    ⟨(mulByNatOver A m).left.isClosedMap.isClosed_range,
      (mulByNatOver A m).left.isOpenMap.isOpen_range⟩
  refine ⟨fun x ↦ ?_⟩
  let s := A.toOver.hom x
  let ι_s := A.toOver.hom.fiberι s
  have hcl_fib : IsClopen (ι_s ⁻¹' Set.range (mulByNatOver A m).left) :=
    hclopen.preimage ι_s.continuous
  have hconn : ConnectedSpace (A.toOver.hom.fiber s) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (IsPullback.of_hasPullback _ _)
  let z₀ := A.zeroSection s
  have hz₀_fib : z₀ ∈ A.toOver.hom ⁻¹' {s} := by
    change (A.zeroSection ≫ A.toOver.hom) s = s
    rw [show A.zeroSection = η[A.toOver].left from rfl, Over.w η[A.toOver]]
    simp
  let zfib : A.toOver.hom.fiber s := (A.toOver.hom.fiberHomeo s).symm ⟨z₀, hz₀_fib⟩
  have hne : (ι_s ⁻¹' Set.range (mulByNatOver A m).left).Nonempty := by
    refine ⟨zfib, z₀, ?_⟩
    rw [Scheme.Hom.fiberι_fiberHomeo_symm]
    change (A.zeroSection ≫ (mulByNatOver A m).left) s = A.zeroSection s
    have hzero : η[A.toOver] ≫ mulByNatOver A m = η[A.toOver] :=
      IsMonHom.one_hom (mulByNatHom A m).hom.hom.hom
    have := congrArg Over.Hom.left hzero
    exact congrFun (congrArg (fun f (y : S) ↦ f y) this) s
  have huniv : ι_s ⁻¹' Set.range (mulByNatOver A m).left = Set.univ :=
    hcl_fib.eq_univ hne
  let xfib : A.toOver.hom.fiber s := (A.toOver.hom.fiberHomeo s).symm ⟨x, rfl⟩
  have hmem : xfib ∈ ι_s ⁻¹' Set.range (mulByNatOver A m).left := by rw [huniv]; trivial
  simpa [Set.mem_preimage, xfib, ι_s, Scheme.Hom.fiberι_fiberHomeo_symm] using hmem

/-- For `α : 𝓞 F` with `IsUnit (Ideal.absNorm (Ideal.span {α}) : Γ(S, ⊤))`, `rm.act α` is
étale and surjective over `S`. -/
theorem etale_rmAct_of_isUnit_absNorm {S : Scheme.{0}} (A : AbelianScheme S)
    [IsCommMonObj A.toOver] (rm : RMAction F A) {α : 𝓞 F}
    (hN : IsUnit ((Ideal.absNorm (Ideal.span {α}) : ℕ) : Γ(S, ⊤))) :
    Etale (AbelianScheme.toOverHom (rm.act α)).left ∧
      Surjective (AbelianScheme.toOverHom (rm.act α)).left := by
  let N := Ideal.absNorm (Ideal.span {α})
  have hmem : (N : 𝓞 F) ∈ Ideal.span {α} := Ideal.absNorm_mem _
  obtain ⟨β, hβα⟩ := Ideal.mem_span_singleton.mp hmem
  have hcomp₁ : AbelianScheme.toOverHom (rm.act α) ≫ AbelianScheme.toOverHom (rm.act β) =
      mulByNatOver A N := by
    rw [← AbelianScheme.toOverHom_comp, ← rm.act_mul, mul_comm β α, ← hβα,
      toOverHom_rmAct_natCast, mulByNatHom_eq_zpow]
  have hcomp₂ : AbelianScheme.toOverHom (rm.act β) ≫ AbelianScheme.toOverHom (rm.act α) =
      mulByNatOver A N := by
    rw [← AbelianScheme.toOverHom_comp, ← rm.act_mul, ← hβα,
      toOverHom_rmAct_natCast, mulByNatHom_eq_zpow]
  have hEtN : Etale (mulByNatOver A N).left := etale_mulByNatHom_of_isUnit A hN
  have hSurjN : Surjective (mulByNatOver A N).left := surjective_mulByNat_of_isUnit A hN
  have hSurjα : Surjective (AbelianScheme.toOverHom (rm.act α)).left := by
    have : Surjective ((AbelianScheme.toOverHom (rm.act β)).left ≫
        (AbelianScheme.toOverHom (rm.act α)).left) := by
      rw [← Over.comp_left, hcomp₂]; exact hSurjN
    exact Surjective.of_comp (AbelianScheme.toOverHom (rm.act β)).left _
  have : Etale (mulByNatOver A N).left := hEtN
  have : FormallyEtale (mulByNatOver A N).left := inferInstance
  have hFE1 : FormallyEtale ((AbelianScheme.toOverHom (rm.act α)).left ≫
      (AbelianScheme.toOverHom (rm.act β)).left) := by
    rw [← Over.comp_left, hcomp₁]; infer_instance
  have hFU2 : FormallyUnramified ((AbelianScheme.toOverHom (rm.act β)).left ≫
      (AbelianScheme.toOverHom (rm.act α)).left) := by
    rw [← Over.comp_left, hcomp₂]; infer_instance
  have hFUβ : FormallyUnramified (AbelianScheme.toOverHom (rm.act β)).left :=
    FormallyUnramified.of_comp _ (AbelianScheme.toOverHom (rm.act α)).left
  have hFEα : FormallyEtale (AbelianScheme.toOverHom (rm.act α)).left :=
    FormallyEtale.of_comp_of_formallyUnramified _ (AbelianScheme.toOverHom (rm.act β)).left
  have hSmα : Smooth (AbelianScheme.toOverHom (rm.act α)).left :=
    smooth_of_formallySmooth _
  exact ⟨Etale.of_formallyUnramified_of_flat _, hSurjα⟩

lemma idealQuotientPrincipal_ker {S : Scheme.{0}} (g : ℕ) (A : AbelianScheme S)
    [IsCommMonObj A.toOver] [SmoothOfRelativeDimension g A.toOver.hom] (rm : RMAction F A)
    {α : 𝓞 F} (hα : α ≠ 0)
    (hN : IsUnit ((Ideal.absNorm (Ideal.span {α}) : ℕ) : Γ(S, ⊤))) :
    idealTorsionι A rm (Ideal.span {α}) (Ideal.span_singleton_eq_bot.not.mpr hα) hN ≫
        AbelianScheme.toOverHom (rm.act α) =
      toUnit (idealTorsion A rm (Ideal.span {α})
          (Ideal.span_singleton_eq_bot.not.mpr hα) hN).toOver ≫
        η[A.toOver] := by
  rw [idealTorsionι_comp_rmAct A rm (Ideal.span {α})
    (Ideal.span_singleton_eq_bot.not.mpr hα) hN (Ideal.subset_span rfl), Hom.one_def]

def idealQuotientPrincipalHom {S : Scheme.{0}} (g : ℕ) (A : AbelianScheme S)
    [IsCommMonObj A.toOver] [SmoothOfRelativeDimension g A.toOver.hom] (rm : RMAction F A)
    (C : ClosedInProjSpace A.toScheme A.toOver.hom) {α : 𝓞 F} (hα : α ≠ 0)
    (hN : IsUnit ((Ideal.absNorm (Ideal.span {α}) : ℕ) : Γ(S, ⊤))) :
    let h𝔞 : Ideal.span ({α} : Set (𝓞 F)) ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hα
    (idealQuotient g A rm C (Ideal.span {α}) h𝔞 hN).quotient ⟶ A :=
  ((idealQuotient g A rm C (Ideal.span {α})
    (Ideal.span_singleton_eq_bot.not.mpr hα) hN).desc A
    (rm.act α) (idealQuotientPrincipal_ker g A rm hα hN)).choose

lemma idealQuotientPrincipalHom_fac {S : Scheme.{0}} (g : ℕ) (A : AbelianScheme S)
    [IsCommMonObj A.toOver] [SmoothOfRelativeDimension g A.toOver.hom] (rm : RMAction F A)
    (C : ClosedInProjSpace A.toScheme A.toOver.hom) {α : 𝓞 F} (hα : α ≠ 0)
    (hN : IsUnit ((Ideal.absNorm (Ideal.span {α}) : ℕ) : Γ(S, ⊤))) :
    (idealQuotient g A rm C (Ideal.span {α})
        (Ideal.span_singleton_eq_bot.not.mpr hα) hN).π ≫
        idealQuotientPrincipalHom g A rm C hα hN =
      rm.act α :=
  ((idealQuotient g A rm C (Ideal.span {α})
    (Ideal.span_singleton_eq_bot.not.mpr hα) hN).desc A
    (rm.act α) (idealQuotientPrincipal_ker g A rm hα hN)).choose_spec.1

lemma isIso_idealQuotientPrincipalHom {S : Scheme.{0}} (g : ℕ) (A : AbelianScheme S)
    [IsCommMonObj A.toOver] [SmoothOfRelativeDimension g A.toOver.hom] (rm : RMAction F A)
    (C : ClosedInProjSpace A.toScheme A.toOver.hom) {α : 𝓞 F} (hα : α ≠ 0)
    (hN : IsUnit ((Ideal.absNorm (Ideal.span {α}) : ℕ) : Γ(S, ⊤))) :
    IsIso (AbelianScheme.toOverHom (idealQuotientPrincipalHom g A rm C hα hN)) := by
  let h𝔞 : Ideal.span ({α} : Set (𝓞 F)) ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hα
  let Q := idealQuotient g A rm C (Ideal.span {α}) h𝔞 hN
  let φ := idealQuotientPrincipalHom g A rm C hα hN
  have hφ : Q.π ≫ φ = rm.act α := idealQuotientPrincipalHom_fac g A rm C hα hN
  obtain ⟨hEtα, hSurjα⟩ := etale_rmAct_of_isUnit_absNorm A rm hN
  have hEtφ : Etale (AbelianScheme.toOverHom φ).left := by
    have : Etale ((AbelianScheme.toOverHom Q.π).left ≫ (AbelianScheme.toOverHom φ).left) := by
      rw [← Over.comp_left, ← AbelianScheme.toOverHom_comp, hφ]; exact hEtα
    exact Etale.of_comp_surjective (AbelianScheme.toOverHom Q.π).left _
  have hSurjφ : Surjective (AbelianScheme.toOverHom φ).left := by
    have : Surjective ((AbelianScheme.toOverHom Q.π).left ≫ (AbelianScheme.toOverHom φ).left) := by
      rw [← Over.comp_left, ← AbelianScheme.toOverHom_comp, hφ]; exact hSurjα
    exact Surjective.of_comp (AbelianScheme.toOverHom Q.π).left _
  have hMonoφ : Mono (AbelianScheme.toOverHom φ).left := by
    refine ⟨fun {Z} f₁ f₂ hf ↦ ?_⟩
    let Z_over : Over S := Over.mk (f₁ ≫ Q.quotient.toOver.hom)
    let _ : Group (Z_over ⟶ Q.quotient.toOver) := Hom.group
    let _ : Group (Z_over ⟶ A.toOver) := Hom.group
    let f₁_over : Z_over ⟶ Q.quotient.toOver := Over.homMk f₁ rfl
    let f₂_over : Z_over ⟶ Q.quotient.toOver := Over.homMk f₂ (by
      dsimp [Z_over]
      rw [← Over.w (AbelianScheme.toOverHom φ), ← Category.assoc, ← hf, Category.assoc,
        Over.w (AbelianScheme.toOverHom φ)])
    have hdiff : (f₁_over * f₂_over⁻¹) ≫ AbelianScheme.toOverHom φ = 1 := by
      have hfeq : f₁_over ≫ AbelianScheme.toOverHom φ = f₂_over ≫ AbelianScheme.toOverHom φ :=
        Over.OverMorphism.ext hf
      rw [MonObj.mul_comp, GrpObj.inv_comp, hfeq, mul_inv_cancel]
    have hdiff_id : f₁_over * f₂_over⁻¹ = 1 := by
      obtain ⟨hEpi_p, hp⟩ := pullback_epi_of_surjective_flat Q.π (f₁_over * f₂_over⁻¹)
      let Z' : Over S := Over.mk
        (pullback.fst (f₁_over * f₂_over⁻¹).left (AbelianScheme.toOverHom Q.π).left ≫ Z_over.hom)
      let p : Z' ⟶ Z_over := Over.homMk
        (pullback.fst (f₁_over * f₂_over⁻¹).left (AbelianScheme.toOverHom Q.π).left) rfl
      let u : Z' ⟶ A.toOver := Over.homMk
        (pullback.snd (f₁_over * f₂_over⁻¹).left (AbelianScheme.toOverHom Q.π).left)
        (by rw [← Over.w (AbelianScheme.toOverHom Q.π), ← Category.assoc, ← pullback.condition,
          Category.assoc, Over.w]; rfl)
      have : Epi p := hEpi_p
      apply (cancel_epi p).1
      rw [MonObj.comp_one, hp]
      have hu_span : ∀ a ∈ Ideal.span ({α} : Set (𝓞 F)),
          u ≫ AbelianScheme.toOverHom (rm.act a) = 1 := fun a ha ↦ by
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
        rw [mul_comm α r, rm.act_mul, AbelianScheme.toOverHom_comp, ← Category.assoc,
          ← hφ, AbelianScheme.toOverHom_comp, ← Category.assoc, ← hp,
          Category.assoc p _ (AbelianScheme.toOverHom φ), hdiff,
          MonObj.comp_one, MonObj.one_comp]
      obtain ⟨v, hv⟩ := (idealTorsion_point_iff A rm (Ideal.span {α}) h𝔞 hN u).mpr hu_span
      change u ≫ AbelianScheme.toOverHom Q.π = 1
      rw [← hv, Category.assoc, Q.kernel_incl, ← Category.assoc,
        toUnit_unique (v ≫ toUnit _) (toUnit _), ← Hom.one_def]
    exact congrArg CommaMorphism.left ((@mul_inv_eq_one (Z_over ⟶ Q.quotient.toOver) Hom.group _ _).mp hdiff_id)
  have : IsOpenImmersion (AbelianScheme.toOverHom φ).left :=
    IsOpenImmersion.of_flat_of_mono _
  have : IsIso (AbelianScheme.toOverHom φ).left :=
    (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, hSurjφ⟩
  exact Over.isIso_of_isIso_left _

/-- For a nonzero principal ideal `𝔞 = Ideal.span {α}` with `IsUnit (absNorm 𝔞 : Γ(S, ⊤))`, the
quotient `A / A[(α)]` is canonically isomorphic to `A` via `rm.act α`. -/
def idealQuotientPrincipalIso {S : Scheme.{0}} (g : ℕ) (A : AbelianScheme S)
    [IsCommMonObj A.toOver] [SmoothOfRelativeDimension g A.toOver.hom] (rm : RMAction F A)
    (C : ClosedInProjSpace A.toScheme A.toOver.hom) {α : 𝓞 F} (hα : α ≠ 0)
    (hN : IsUnit ((Ideal.absNorm (Ideal.span {α}) : ℕ) : Γ(S, ⊤))) :
    let h𝔞 : Ideal.span ({α} : Set (𝓞 F)) ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hα
    (idealQuotient g A rm C (Ideal.span {α}) h𝔞 hN).quotient ≅ A :=
  let _ : IsIso (AbelianScheme.toOverHom (idealQuotientPrincipalHom g A rm C hα hN)) :=
    isIso_idealQuotientPrincipalHom g A rm C hα hN
  AbelianScheme.isoMk (asIso (AbelianScheme.toOverHom (idealQuotientPrincipalHom g A rm C hα hN)))

theorem idealQuotientPrincipalIso_hom_fac {S : Scheme.{0}} (g : ℕ) (A : AbelianScheme S)
    [IsCommMonObj A.toOver] [SmoothOfRelativeDimension g A.toOver.hom] (rm : RMAction F A)
    (C : ClosedInProjSpace A.toScheme A.toOver.hom) {α : 𝓞 F} (hα : α ≠ 0)
    (hN : IsUnit ((Ideal.absNorm (Ideal.span {α}) : ℕ) : Γ(S, ⊤))) :
    (idealQuotient g A rm C (Ideal.span {α})
        (Ideal.span_singleton_eq_bot.not.mpr hα) hN).π ≫
        (idealQuotientPrincipalIso g A rm C hα hN).hom =
      rm.act α := by
  apply AbelianScheme.toOverHom_injective
  dsimp only [idealQuotientPrincipalIso]
  rw [AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_isoMk_hom, asIso_hom,
    ← AbelianScheme.toOverHom_comp]
  exact congrArg AbelianScheme.toOverHom (idealQuotientPrincipalHom_fac g A rm C hα hN)

/-- Shifted narrow polarization class `c ↦ (NarrowClassGroup.mk 𝔞)⁻¹ ^ 2 * c` under the étale
isogeny `φ_𝔞 : A ⟶ A / A[𝔞]`, matching `RMDiamondOrbitGroup.sqClass` (`RMDiamondOrbitGroup.lean:56-65`). -/
def shiftedPolClass (c : NarrowClassGroup F) (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    NarrowClassGroup F :=
  (NarrowClassGroup.mk 𝔞)⁻¹ ^ 2 * c

theorem shiftedPolClass_rayClassMk {F : Type} [Field F] [NumberField F]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) :
    shiftedPolClass c (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) =
      sqClass 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞) * c := by
  dsimp only [shiftedPolClass, sqClass, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [narrowRayToNarrowClass_rayClassMk]

end PrincipalAndPol

end Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
