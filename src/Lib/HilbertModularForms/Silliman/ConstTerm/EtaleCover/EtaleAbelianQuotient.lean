module

public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleAbelianQuotientGrp
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.IdealTorsionEtale
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Lift
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

/-!
# Ideal Quotients `A / A[𝔞]` of RM Abelian Schemes over Arbitrary Bases

Specializes `etaleQuotientOfClosedInProjSpace` to `G = idealTorsion A rm 𝔞 h𝔞 hN`:
- `idealQuotient`: constructs `A' := A / A[𝔞]` and the finite étale isogeny `φ_𝔞 : A ⟶ A'` with
  kernel `A[𝔞]`.
- `idealQuotientRMAction`: inherited `RMAction F A'` making `φ_𝔞` `𝓞 F`-equivariant.
- `idealQuotientComp`: for `𝔞, 𝔟 ≠ ⊥`, constructs `φ_{𝔞,𝔟} : A/A[𝔞] ⟶ A/A[𝔞*𝔟]` with
  `φ_𝔞 ≫ φ_{𝔞,𝔟} = φ_{𝔞*𝔟}` and kernel `(A/A[𝔞])[𝔟]`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.RMModuli
open scoped NumberField MonObj

namespace Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover

section Helpers

lemma ker_lift_of_hkp {S : Scheme.{0}}
    {G : FiniteFlatCommGroupScheme S} {A : AbelianScheme S} [IsCommMonObj A.toOver]
    {i : G.toOver ⟶ A.toOver} [IsMonHom i]
    {Q : Over S} {π : A.toOver ⟶ Q} [GrpObj Q] [IsMonHom π]
    (hkp : let _ := subgroupModObj i
      IsKernelPair π.left (snd G.toOver A.toOver).left
        (ModObj.smul (M := G.toOver) (X := A.toOver)).left)
    {Z : Over S} (a : Z ⟶ A.toOver) (ha : a ≫ π = toUnit Z ≫ η[Q]) :
    ∃ g : Z ⟶ G.toOver, g ≫ i = a := by
  let _ := subgroupModObj i
  have hc : (toUnit Z ≫ η[A.toOver]).left ≫ π.left = a.left ≫ π.left := by
    rw [← Over.comp_left, Category.assoc, IsMonHom.one_hom π, ← Over.comp_left, ha]
  let ℓ := hkp.lift (toUnit Z ≫ η[A.toOver]).left a.left hc
  have hℓ₁ : ℓ ≫ (snd G.toOver A.toOver).left = (toUnit Z ≫ η[A.toOver]).left :=
    hkp.lift_fst _ _ _
  have hℓ₂ : ℓ ≫ (ModObj.smul (M := G.toOver) (X := A.toOver)).left = a.left :=
    hkp.lift_snd _ _ _
  let ℓ₀ : Z ⟶ G.toOver ⊗ A.toOver := Over.homMk ℓ (by
    rw [← Over.w (snd G.toOver A.toOver), ← Category.assoc, hℓ₁, Over.w (toUnit Z ≫ η[A.toOver])])
  refine ⟨ℓ₀ ≫ fst G.toOver A.toOver, ?_⟩
  have hcomm : ℓ₀ ≫ ModObj.smul (M := G.toOver) (X := A.toOver) =
      (ℓ₀ ≫ fst G.toOver A.toOver ≫ i) * (toUnit Z ≫ η[A.toOver]) := by
    rw [subgroupModObj_smul, Hom.mul_def]
    have : ℓ₀ ≫ (i ⊗ₘ 𝟙 A.toOver) = lift (ℓ₀ ≫ fst G.toOver A.toOver ≫ i)
        (toUnit Z ≫ η[A.toOver]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · rw [lift_snd]; simp only [Category.assoc, tensorHom_snd, Category.comp_id]
        exact Over.OverMorphism.ext hℓ₁
    rw [← Category.assoc, this]
  calc (ℓ₀ ≫ fst G.toOver A.toOver) ≫ i
      = (ℓ₀ ≫ fst G.toOver A.toOver ≫ i) * 1 := by simp [(_root_.mul_one _)]
    _ = (ℓ₀ ≫ fst G.toOver A.toOver ≫ i) * (toUnit Z ≫ η[A.toOver]) := by rw [← Hom.one_def]
    _ = ℓ₀ ≫ ModObj.smul (M := G.toOver) (X := A.toOver) := hcomm.symm
    _ = a := Over.OverMorphism.ext hℓ₂

lemma pullback_epi_of_surjective_flat {S : Scheme.{0}}
    {A Q : AbelianScheme S} (π : A ⟶ Q)
    [Flat (AbelianScheme.toOverHom π).left] [Surjective (AbelianScheme.toOverHom π).left]
    {Z : Over S} (x : Z ⟶ Q.toOver) :
    let Z' : Over S := Over.mk (pullback.fst x.left (AbelianScheme.toOverHom π).left ≫ Z.hom)
    let p : Z' ⟶ Z := Over.homMk (pullback.fst x.left (AbelianScheme.toOverHom π).left) rfl
    let u : Z' ⟶ A.toOver := Over.homMk (pullback.snd x.left (AbelianScheme.toOverHom π).left)
      (by rw [← Over.w (AbelianScheme.toOverHom π), ← Category.assoc, ← pullback.condition,
        Category.assoc, Over.w x]; rfl)
    Epi p ∧ p ≫ x = u ≫ AbelianScheme.toOverHom π := by
  intro Z' p u
  have hpb := (IsPullback.of_hasPullback x.left (AbelianScheme.toOverHom π).left).flip
  have : Flat p.left := MorphismProperty.of_isPullback hpb inferInstance
  have : Surjective p.left := MorphismProperty.of_isPullback hpb inferInstance
  have : Epi p.left := Flat.epi_of_flat_of_surjective _
  exact ⟨Over.epi_of_epi_left p, Over.OverMorphism.ext pullback.condition⟩

end Helpers

section IdealQuotient

variable {F : Type*} [Field F] [NumberField F]

/-- Construct the quotient abelian scheme `A / A[𝔞]` and finite étale isogeny `φ_𝔞 : A ⟶ A / A[𝔞]`
for any nonzero ideal `𝔞 : Ideal (𝓞 F)` with `IsUnit (Ideal.absNorm 𝔞 : Γ(S, ⊤))`. -/
def idealQuotient {S : Scheme.{0}} (g : ℕ) (A : AbelianScheme S) [IsCommMonObj A.toOver]
    [SmoothOfRelativeDimension g A.toOver.hom] (rm : RMAction F A)
    (C : ClosedInProjSpace A.toScheme A.toOver.hom)
    (𝔞 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥) (hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))) :
    QuotientAbelianData g (idealTorsion A rm 𝔞 h𝔞 hN) A (idealTorsionι A rm 𝔞 h𝔞 hN) :=
  let _ : Etale (idealTorsion A rm 𝔞 h𝔞 hN).structureMap := etale_idealTorsion A rm 𝔞 h𝔞 hN
  let _ : IsClosedImmersion (idealTorsionι A rm 𝔞 h𝔞 hN).left :=
    isClosedImmersion_idealTorsionι A rm 𝔞 h𝔞 hN
  etaleQuotientOfClosedInProjSpace g (idealTorsion A rm 𝔞 h𝔞 hN) A C (idealTorsionι A rm 𝔞 h𝔞 hN)

lemma idealQuotient_rmAct_kernel {S : Scheme.{0}} (g : ℕ) (A : AbelianScheme S)
    [IsCommMonObj A.toOver] [SmoothOfRelativeDimension g A.toOver.hom] (rm : RMAction F A)
    (C : ClosedInProjSpace A.toScheme A.toOver.hom)
    (𝔞 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥) (hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤)))
    (b : 𝓞 F) :
    let Q := idealQuotient g A rm C 𝔞 h𝔞 hN
    idealTorsionι A rm 𝔞 h𝔞 hN ≫ AbelianScheme.toOverHom (rm.act b ≫ Q.π) =
      toUnit (idealTorsion A rm 𝔞 h𝔞 hN).toOver ≫ η[Q.quotient.toOver] := by
  intro Q
  rw [AbelianScheme.toOverHom_comp, ← Category.assoc, ← idealTorsionMap_ι A rm 𝔞 h𝔞 hN b,
    Category.assoc, Q.kernel_incl, ← Category.assoc,
    toUnit_unique (idealTorsionMap A rm 𝔞 h𝔞 hN b ≫ toUnit _) (toUnit _)]

/-- The `𝓞 F`-equivariant descended action `RMAction F (A / A[𝔞])`. -/
def idealQuotientRMAction {S : Scheme.{0}} (g : ℕ) (A : AbelianScheme S) [IsCommMonObj A.toOver]
    [SmoothOfRelativeDimension g A.toOver.hom] (rm : RMAction F A)
    (C : ClosedInProjSpace A.toScheme A.toOver.hom)
    (𝔞 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥) (hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))) :
    RMAction F (idealQuotient g A rm C 𝔞 h𝔞 hN).quotient :=
  let Q := idealQuotient g A rm C 𝔞 h𝔞 hN
  let actFun (b : 𝓞 F) : Q.quotient ⟶ Q.quotient :=
    (Q.desc Q.quotient (rm.act b ≫ Q.π) (idealQuotient_rmAct_kernel g A rm C 𝔞 h𝔞 hN b)).choose
  have hact (b : 𝓞 F) : Q.π ≫ actFun b = rm.act b ≫ Q.π :=
    (Q.desc Q.quotient (rm.act b ≫ Q.π) (idealQuotient_rmAct_kernel g A rm C 𝔞 h𝔞 hN b)).choose_spec.1
  have : Epi (AbelianScheme.toOverHom Q.π).left := Flat.epi_of_flat_of_surjective _
  have : Epi Q.π := ⟨fun {B} f g h ↦ AbelianScheme.toOverHom_injective (Over.OverMorphism.ext
    ((cancel_epi (AbelianScheme.toOverHom Q.π).left).1
      (congrArg (fun x ↦ (AbelianScheme.toOverHom x).left) h)))⟩
  { act := actFun
    act_one := (cancel_epi Q.π).1 (by rw [hact 1, rm.act_one, Category.id_comp, Category.comp_id])
    act_mul := fun a b ↦ (cancel_epi Q.π).1 (by
      rw [hact (a * b), rm.act_mul, Category.assoc, ← hact a, ← Category.assoc, ← hact b,
        Category.assoc])
    act_add := fun a b ↦ by
      have : Epi (AbelianScheme.toOverHom Q.π) := Over.epi_of_epi_left _
      apply (cancel_epi (AbelianScheme.toOverHom Q.π)).1
      rw [← AbelianScheme.toOverHom_comp, hact (a + b), AbelianScheme.toOverHom_comp, rm.act_add,
        Category.assoc, IsMonHom.mul_hom (AbelianScheme.toOverHom Q.π)]
      have hcomm (x : 𝓞 F) :
          AbelianScheme.toOverHom Q.π ≫ AbelianScheme.toOverHom (actFun x) =
            AbelianScheme.toOverHom (rm.act x) ≫ AbelianScheme.toOverHom Q.π := by
        rw [← AbelianScheme.toOverHom_comp, hact x, AbelianScheme.toOverHom_comp]
      rw [← Category.assoc, lift_map, ← hcomm a, ← hcomm b, comp_lift_assoc] }

/-- The quotient isogeny `φ_𝔞 : A ⟶ A / A[𝔞]` is `𝓞 F`-equivariant. -/
theorem idealQuotientπ_rmEquiv {S : Scheme.{0}} (g : ℕ) (A : AbelianScheme S) [IsCommMonObj A.toOver]
    [SmoothOfRelativeDimension g A.toOver.hom] (rm : RMAction F A)
    (C : ClosedInProjSpace A.toScheme A.toOver.hom)
    (𝔞 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥) (hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))) (b : 𝓞 F) :
    rm.act b ≫ (idealQuotient g A rm C 𝔞 h𝔞 hN).π =
      (idealQuotient g A rm C 𝔞 h𝔞 hN).π ≫
        (idealQuotientRMAction g A rm C 𝔞 h𝔞 hN).act b :=
  ((idealQuotient g A rm C 𝔞 h𝔞 hN).desc _ _ (idealQuotient_rmAct_kernel g A rm C 𝔞 h𝔞 hN b)).choose_spec.1.symm

omit [NumberField F] in
lemma ideal_mul_ne_bot {𝔞 𝔟 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥) : 𝔞 * 𝔟 ≠ ⊥ :=
  mul_ne_zero h𝔞 h𝔟

lemma isUnit_absNorm_mul {S : Scheme.{0}} {𝔞 𝔟 : Ideal (𝓞 F)}
    (hNa : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤)))
    (hNb : IsUnit ((Ideal.absNorm 𝔟 : ℕ) : Γ(S, ⊤))) :
    IsUnit ((Ideal.absNorm (𝔞 * 𝔟) : ℕ) : Γ(S, ⊤)) := by
  rw [map_mul Ideal.absNorm 𝔞 𝔟, Nat.cast_mul]
  exact hNa.mul hNb

lemma idealQuotient_mul_kernel {S : Scheme.{0}} (g : ℕ) (A : AbelianScheme S)
    [IsCommMonObj A.toOver] [SmoothOfRelativeDimension g A.toOver.hom] (rm : RMAction F A)
    (C : ClosedInProjSpace A.toScheme A.toOver.hom)
    {𝔞 𝔟 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥)
    (hNa : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤)))
    (hNb : IsUnit ((Ideal.absNorm 𝔟 : ℕ) : Γ(S, ⊤))) :
    let Qab := idealQuotient g A rm C (𝔞 * 𝔟) (ideal_mul_ne_bot h𝔞 h𝔟) (isUnit_absNorm_mul hNa hNb)
    idealTorsionι A rm 𝔞 h𝔞 hNa ≫ AbelianScheme.toOverHom Qab.π =
      toUnit (idealTorsion A rm 𝔞 h𝔞 hNa).toOver ≫ η[Qab.quotient.toOver] := by
  intro Qab
  rw [← idealTorsionInclusion_ι A rm h𝔞 (ideal_mul_ne_bot h𝔞 h𝔟) hNa (isUnit_absNorm_mul hNa hNb)
    Ideal.mul_le_left, Category.assoc, Qab.kernel_incl, ← Category.assoc,
    toUnit_unique (idealTorsionInclusion A rm h𝔞 (ideal_mul_ne_bot h𝔞 h𝔟) hNa
      (isUnit_absNorm_mul hNa hNb) Ideal.mul_le_left ≫ toUnit _) (toUnit _)]

/-- Induced finite étale isogeny `φ_{𝔞,𝔟} : A / A[𝔞] ⟶ A / A[𝔞 * 𝔟]` satisfying
`φ_𝔞 ≫ φ_{𝔞,𝔟} = φ_{𝔞*𝔟}`. -/
def idealQuotientComp {S : Scheme.{0}} (g : ℕ) (A : AbelianScheme S) [IsCommMonObj A.toOver]
    [SmoothOfRelativeDimension g A.toOver.hom] (rm : RMAction F A)
    (C : ClosedInProjSpace A.toScheme A.toOver.hom)
    {𝔞 𝔟 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥)
    (hNa : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤)))
    (hNb : IsUnit ((Ideal.absNorm 𝔟 : ℕ) : Γ(S, ⊤))) :
    (idealQuotient g A rm C 𝔞 h𝔞 hNa).quotient ⟶
      (idealQuotient g A rm C (𝔞 * 𝔟) (ideal_mul_ne_bot h𝔞 h𝔟) (isUnit_absNorm_mul hNa hNb)).quotient :=
  let Qa := idealQuotient g A rm C 𝔞 h𝔞 hNa
  let Qab := idealQuotient g A rm C (𝔞 * 𝔟) (ideal_mul_ne_bot h𝔞 h𝔟) (isUnit_absNorm_mul hNa hNb)
  (Qa.desc Qab.quotient Qab.π (idealQuotient_mul_kernel g A rm C h𝔞 h𝔟 hNa hNb)).choose

@[simp, reassoc]
theorem idealQuotientComp_fac {S : Scheme.{0}} (g : ℕ) (A : AbelianScheme S) [IsCommMonObj A.toOver]
    [SmoothOfRelativeDimension g A.toOver.hom] (rm : RMAction F A)
    (C : ClosedInProjSpace A.toScheme A.toOver.hom)
    {𝔞 𝔟 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥)
    (hNa : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤)))
    (hNb : IsUnit ((Ideal.absNorm 𝔟 : ℕ) : Γ(S, ⊤))) :
    (idealQuotient g A rm C 𝔞 h𝔞 hNa).π ≫ idealQuotientComp g A rm C h𝔞 h𝔟 hNa hNb =
      (idealQuotient g A rm C (𝔞 * 𝔟) (ideal_mul_ne_bot h𝔞 h𝔟) (isUnit_absNorm_mul hNa hNb)).π :=
  ((idealQuotient g A rm C 𝔞 h𝔞 hNa).desc _ _ (idealQuotient_mul_kernel g A rm C h𝔞 h𝔟 hNa hNb)).choose_spec.1

theorem etale_idealQuotientComp {S : Scheme.{0}} (g : ℕ) (A : AbelianScheme S)
    [IsCommMonObj A.toOver] [SmoothOfRelativeDimension g A.toOver.hom] (rm : RMAction F A)
    (C : ClosedInProjSpace A.toScheme A.toOver.hom)
    {𝔞 𝔟 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥)
    (hNa : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤)))
    (hNb : IsUnit ((Ideal.absNorm 𝔟 : ℕ) : Γ(S, ⊤))) :
    Etale (AbelianScheme.toOverHom (idealQuotientComp g A rm C h𝔞 h𝔟 hNa hNb)).left := by
  let Qa := idealQuotient g A rm C 𝔞 h𝔞 hNa
  let Qab := idealQuotient g A rm C (𝔞 * 𝔟) (ideal_mul_ne_bot h𝔞 h𝔟) (isUnit_absNorm_mul hNa hNb)
  have hcomp : Etale ((AbelianScheme.toOverHom Qa.π).left ≫
      (AbelianScheme.toOverHom (idealQuotientComp g A rm C h𝔞 h𝔟 hNa hNb)).left) := by
    rw [← Over.comp_left, ← AbelianScheme.toOverHom_comp, idealQuotientComp_fac]
    exact Qab.etale
  exact Etale.of_comp_surjective (AbelianScheme.toOverHom Qa.π).left
    (AbelianScheme.toOverHom (idealQuotientComp g A rm C h𝔞 h𝔟 hNa hNb)).left

theorem surjective_idealQuotientComp {S : Scheme.{0}} (g : ℕ) (A : AbelianScheme S)
    [IsCommMonObj A.toOver] [SmoothOfRelativeDimension g A.toOver.hom] (rm : RMAction F A)
    (C : ClosedInProjSpace A.toScheme A.toOver.hom)
    {𝔞 𝔟 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥)
    (hNa : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤)))
    (hNb : IsUnit ((Ideal.absNorm 𝔟 : ℕ) : Γ(S, ⊤))) :
    Surjective (AbelianScheme.toOverHom (idealQuotientComp g A rm C h𝔞 h𝔟 hNa hNb)).left := by
  let Qa := idealQuotient g A rm C 𝔞 h𝔞 hNa
  let Qab := idealQuotient g A rm C (𝔞 * 𝔟) (ideal_mul_ne_bot h𝔞 h𝔟) (isUnit_absNorm_mul hNa hNb)
  have hsurj : Surjective ((AbelianScheme.toOverHom Qa.π).left ≫
      (AbelianScheme.toOverHom (idealQuotientComp g A rm C h𝔞 h𝔟 hNa hNb)).left) := by
    rw [← Over.comp_left, ← AbelianScheme.toOverHom_comp, idealQuotientComp_fac]
    exact Qab.surj
  exact Surjective.of_comp (AbelianScheme.toOverHom Qa.π).left
    (AbelianScheme.toOverHom (idealQuotientComp g A rm C h𝔞 h𝔟 hNa hNb)).left

/-- Kernel characterization of `idealQuotientComp`: `x` is killed by `φ_{𝔞,𝔟}` iff `x` lies in
`(A / A[𝔞])[𝔟]`. -/
theorem idealQuotientComp_kernel_point_iff {S : Scheme.{0}} (g : ℕ) (A : AbelianScheme S)
    [IsCommMonObj A.toOver] [SmoothOfRelativeDimension g A.toOver.hom] (rm : RMAction F A)
    (C : ClosedInProjSpace A.toScheme A.toOver.hom)
    {𝔞 𝔟 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥)
    (hNa : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤)))
    (hNb : IsUnit ((Ideal.absNorm 𝔟 : ℕ) : Γ(S, ⊤)))
    {Z : Over S} (x : Z ⟶ (idealQuotient g A rm C 𝔞 h𝔞 hNa).quotient.toOver) :
    x ≫ AbelianScheme.toOverHom (idealQuotientComp g A rm C h𝔞 h𝔟 hNa hNb) = 1 ↔
      ∃ y : Z ⟶ (idealTorsion (idealQuotient g A rm C 𝔞 h𝔞 hNa).quotient
          (idealQuotientRMAction g A rm C 𝔞 h𝔞 hNa) 𝔟 h𝔟 hNb).toOver,
        y ≫ idealTorsionι _ _ _ _ _ = x := by
  let Qa := idealQuotient g A rm C 𝔞 h𝔞 hNa
  let Qab := idealQuotient g A rm C (𝔞 * 𝔟) (ideal_mul_ne_bot h𝔞 h𝔟) (isUnit_absNorm_mul hNa hNb)
  let rm' := idealQuotientRMAction g A rm C 𝔞 h𝔞 hNa
  rw [idealTorsion_point_iff Qa.quotient rm' 𝔟 h𝔟 hNb x]
  obtain ⟨hEpi_p, hpx⟩ := pullback_epi_of_surjective_flat Qa.π x
  let Z' : Over S := Over.mk (pullback.fst x.left (AbelianScheme.toOverHom Qa.π).left ≫ Z.hom)
  let p : Z' ⟶ Z := Over.homMk (pullback.fst x.left (AbelianScheme.toOverHom Qa.π).left) rfl
  let u : Z' ⟶ A.toOver := Over.homMk (pullback.snd x.left (AbelianScheme.toOverHom Qa.π).left)
    (by rw [← Over.w (AbelianScheme.toOverHom Qa.π), ← Category.assoc, ← pullback.condition,
      Category.assoc, Over.w x]; rfl)
  have : Epi p := hEpi_p
  constructor
  · intro hx b hb
    apply (cancel_epi p).1
    rw [MonObj.comp_one, ← Category.assoc, hpx, Category.assoc,
      ← AbelianScheme.toOverHom_comp, ← idealQuotientπ_rmEquiv, AbelianScheme.toOverHom_comp]
    have huab : u ≫ AbelianScheme.toOverHom Qab.π = toUnit _ ≫ η[Qab.quotient.toOver] := by
      rw [← idealQuotientComp_fac g A rm C h𝔞 h𝔟 hNa hNb, AbelianScheme.toOverHom_comp,
        ← Category.assoc, ← hpx, Category.assoc, hx, MonObj.comp_one, Hom.one_def]
    obtain ⟨u0, hu0⟩ := ker_lift_of_hkp Qab.hkp u huab
    have hkill : (u ≫ AbelianScheme.toOverHom (rm.act b)) ≫ AbelianScheme.toOverHom Qa.π =
        toUnit _ ≫ η[Qa.quotient.toOver] := by
      have : ∀ a ∈ 𝔞, (u ≫ AbelianScheme.toOverHom (rm.act b)) ≫
          AbelianScheme.toOverHom (rm.act a) = 1 := fun a ha ↦ by
        rw [Category.assoc, ← AbelianScheme.toOverHom_comp, ← rm.act_mul, ← hu0, Category.assoc,
          idealTorsionι_comp_rmAct A rm (𝔞 * 𝔟) _ _ (Ideal.mul_mem_mul ha hb), MonObj.comp_one]
      obtain ⟨v, hv⟩ := (idealTorsion_point_iff A rm 𝔞 h𝔞 hNa
        (u ≫ AbelianScheme.toOverHom (rm.act b))).mpr this
      rw [← hv, Category.assoc, Qa.kernel_incl, ← Category.assoc,
        toUnit_unique (v ≫ toUnit _) (toUnit _)]
    simpa [← Category.assoc, ← Hom.one_def] using hkill
  · intro hx
    apply (cancel_epi p).1
    rw [MonObj.comp_one, ← Category.assoc, hpx, Category.assoc, ← AbelianScheme.toOverHom_comp,
      idealQuotientComp_fac]
    have hu_ab : ∀ c ∈ 𝔞 * 𝔟, u ≫ AbelianScheme.toOverHom (rm.act c) = 1 := by
      intro c hc
      rw [Submodule.mul_eq_span_mul_set] at hc
      induction hc using Submodule.span_induction with
      | mem _ hmem =>
        rcases hmem with ⟨a, ha, b, hb, rfl⟩
        have hba : (u ≫ AbelianScheme.toOverHom (rm.act b)) ≫ AbelianScheme.toOverHom Qa.π =
            toUnit _ ≫ η[Qa.quotient.toOver] := by
          rw [Category.assoc, ← AbelianScheme.toOverHom_comp, idealQuotientπ_rmEquiv,
            AbelianScheme.toOverHom_comp, ← Category.assoc, ← hpx, Category.assoc, hx b hb,
            MonObj.comp_one, Hom.one_def]
        obtain ⟨v, hv⟩ := ker_lift_of_hkp Qa.hkp (u ≫ AbelianScheme.toOverHom (rm.act b)) hba
        rw [rm.act_mul, AbelianScheme.toOverHom_comp, ← Category.assoc, ← hv, Category.assoc,
          idealTorsionι_comp_rmAct A rm 𝔞 h𝔞 hNa ha, MonObj.comp_one]
      | zero =>
        rw [show AbelianScheme.toOverHom (rm.act 0) = 1 from by
          simpa using toOverHom_rmAct_natCast A rm 0, MonObj.comp_one]
      | add x₁ x₂ _ _ hx₁ hx₂ =>
        rw [rm.act_add, ← Hom.mul_def, MonObj.comp_mul, hx₁, hx₂, _root_.mul_one]
      | smul r x₁ _ hx₁ =>
        change u ≫ AbelianScheme.toOverHom (rm.act (r * x₁)) = 1
        rw [rm.act_mul, AbelianScheme.toOverHom_comp, ← Category.assoc, hx₁, MonObj.one_comp]
    obtain ⟨v, hv⟩ := (idealTorsion_point_iff A rm (𝔞 * 𝔟) (ideal_mul_ne_bot h𝔞 h𝔟)
      (isUnit_absNorm_mul hNa hNb) u).mpr hu_ab
    change u ≫ AbelianScheme.toOverHom Qab.π = 1
    rw [← hv, Category.assoc, Qab.kernel_incl, ← Category.assoc,
      toUnit_unique (v ≫ toUnit _) (toUnit _), ← Hom.one_def]

end IdealQuotient

end Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
