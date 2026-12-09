module

public import Lib.HilbertModularForms.Geometry.Engine.GAGA.Interface
public import Lib.HilbertModularForms.Silliman.ConstTerm.MuNExactCoverGlobal
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Normalization.Basic

/-!
# Orbit Abelian Open `orbitGaloisAbelianOpen` and Morphisms to `rmMinCompactAug`

Constructs the strictly group-invariant abelian open subscheme on the orbit base `Z_{c₀}` and its
Galois closure normalization `Y''_{c₀, glob} := orbitGaloisScheme M 𝔫 c₀`, together with canonical
morphisms to every component `M.Y c_q = rmMinCompactAug (M.X c_q) (M.C_aug c_q)`:
1. `orbitBaseAbelianOpen M 𝔫 c₀`: finite intersection `⋂_j p_j⁻¹(rmAugCuspLocusCompl (M.C0_aug c_q))`
   inside `orbitBaseScheme M 𝔫 c₀`; proved nonempty and strictly `OrbitG0`-invariant.
2. `orbitGaloisAbelianOpen M 𝔫 c₀`: pullback to `orbitGaloisScheme M 𝔫 c₀`; proved nonempty and
   strictly `OrbitFullGaloisGroup`-invariant (hence strictly `OrbitBorelGroup`-invariant).
3. `orbitGaloisToMinCompact M 𝔫 c₀ j : orbitGaloisScheme M 𝔫 c₀ ⟶ M.Y c_q`: lifts
   `orbitGaloisToBase ≫ p_j` across `rmMinCompactAugToNull` via `Scheme.Hom.normalizationDesc`.
4. `orbitGaloisOpenToAugOpen M 𝔫 c₀ j` and `orbitGaloisHodgeOpen M 𝔫 c₀ j`: restriction to
   `augMinCompactOpen` and pullback Hodge line bundle `ω_j` on `orbitGaloisAbelianOpen M 𝔫 c₀`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine New.Variety
open Lib.HilbertModularForms.Geometry.Engine.GAGA
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section OrbitAbelianOpen

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma mem_finset_inf_opens {α : Type*} {X : Scheme.{0}} [DecidableEq α]
    (s : Finset α) (f : α → X.Opens) (x : X) :
    x ∈ s.inf f ↔ ∀ a ∈ s, x ∈ f a := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.inf_insert]
    change (x ∈ f a ∧ x ∈ s.inf f) ↔ ∀ b ∈ insert a s, x ∈ f b
    rw [ih]
    simp only [Finset.mem_insert, forall_eq_or_imp]

/-- Strictly `OrbitG0`-invariant abelian open subscheme of `Z_{c₀} = orbitBaseScheme M 𝔫 c₀`. -/
def orbitBaseAbelianOpen (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : (orbitBaseScheme M 𝔫 c₀).Opens :=
  letI : DecidableEq (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Classical.decEq _
  letI : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  Finset.univ.inf fun j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫 ↦
    ((orbitBaseClosure M 𝔫 c₀).proj j).left ⁻¹ᵁ rmAugCuspLocusCompl (M.C0_aug (orbitClass 𝔫 c₀ j.2))

theorem mem_orbitBaseAbelianOpen_iff (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (x : orbitBaseScheme M 𝔫 c₀) :
    x ∈ orbitBaseAbelianOpen M 𝔫 c₀ ↔
      ∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
        ((orbitBaseClosure M 𝔫 c₀).proj j).left x ∈
          rmAugCuspLocusCompl (M.C0_aug (orbitClass 𝔫 c₀ j.2)) := by
  classical
  let : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  dsimp only [orbitBaseAbelianOpen]
  rw [mem_finset_inf_opens]
  simp only [Finset.mem_univ, forall_true_left, Scheme.Hom.mem_preimage]

theorem orbitBaseAbelianOpen_le_preimage (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    orbitBaseAbelianOpen M 𝔫 c₀ ≤
      ((orbitBaseClosure M 𝔫 c₀).proj j).left ⁻¹ᵁ
        rmAugCuspLocusCompl (M.C0_aug (orbitClass 𝔫 c₀ j.2)) :=
  fun x hx ↦ (mem_orbitBaseAbelianOpen_iff M 𝔫 c₀ x).mp hx j

theorem nonempty_orbitBaseAbelianOpen (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    (orbitBaseAbelianOpen M 𝔫 c₀ : Set (orbitBaseScheme M 𝔫 c₀)).Nonempty := by
  let τ₀ : HilbertHalfSpace F := (M.X c₀).τ₀
  let pt : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  refine ⟨((orbitBaseClosure M 𝔫 c₀).point τ₀).left pt, ?_⟩
  rw [SetLike.mem_coe, mem_orbitBaseAbelianOpen_iff]
  intro j
  let c_q := orbitClass 𝔫 c₀ j.2
  have hpt : ((orbitBaseClosure M 𝔫 c₀).proj j).left (((orbitBaseClosure M 𝔫 c₀).point τ₀).left pt) =
      ((M.C0_aug c_q).point (orbitElem M 𝔫 c₀ j.1 j.2 • τ₀)).left pt := by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ReducedClosure.point_comp_proj]; rfl
  rw [hpt, ← rmAugNullMapToC0_comp_ηU (M.X c_q) (M.C0_aug c_q), Scheme.Hom.comp_apply]
  change ((M.C0_aug c_q).proj ()).left (rmAugNullMapToC0 (M.X c_q) (M.C0_aug c_q) _) ∉
    rmAugCuspCharLocus M.OGlob _
  rw [← Scheme.Hom.comp_apply, rmAugNullMapToC0_comp_proj]
  exact rmAugNullMap_disjoint_rmAugCuspCharLocus (M.X c_q) _

theorem orbitBaseAct_preimage_abelianOpen (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) :
    (orbitBaseAct M 𝔫 c₀ h).asIso.hom ⁻¹ᵁ orbitBaseAbelianOpen M 𝔫 c₀ =
      orbitBaseAbelianOpen M 𝔫 c₀ := by
  apply SetLike.ext; intro x
  rw [Scheme.Hom.mem_preimage, mem_orbitBaseAbelianOpen_iff, mem_orbitBaseAbelianOpen_iff]
  have hproj (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
      ((orbitBaseClosure M 𝔫 c₀).proj j).left ((orbitBaseAct M 𝔫 c₀ h).asIso.hom x) =
        ((orbitBaseClosure M 𝔫 c₀).proj (j.1 * h, j.2)).left x := by
    rw [← Scheme.Hom.comp_apply]
    exact congrArg (fun f : orbitBaseScheme M 𝔫 c₀ ⟶ _ ↦ f x)
      (congrArg Over.Hom.left (orbitBaseActOver_proj M 𝔫 c₀ h j))
  refine ⟨fun hx j ↦ ?_, fun hx j ↦ ?_⟩
  · have h1 := hx (j.1 * h⁻¹, j.2)
    rw [hproj] at h1
    dsimp only at h1
    rw [inv_mul_cancel_right] at h1
    exact h1
  · rw [hproj]; exact hx (j.1 * h, j.2)

/-- Strictly `OrbitFullGaloisGroup`-invariant abelian open subscheme of `orbitGaloisScheme M 𝔫 c₀`. -/
def orbitGaloisAbelianOpen (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : (orbitGaloisScheme M 𝔫 c₀).Opens :=
  orbitGaloisToBase M 𝔫 c₀ ⁻¹ᵁ orbitBaseAbelianOpen M 𝔫 c₀

theorem nonempty_orbitGaloisAbelianOpen (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    (orbitGaloisAbelianOpen M 𝔫 c₀ : Set (orbitGaloisScheme M 𝔫 c₀)).Nonempty := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (orbitTorsionScheme M 𝔫 c₀) :=
    isIntegral_orbitTorsionScheme M 𝔫 c₀
  let : IsDominant (orbitTorsionToBase M 𝔫 c₀).left := isDominant_orbitTorsionToBase M 𝔫 c₀
  have : IsAffineHom (galoisNormSrc (orbitTorsionToBase M 𝔫 c₀).left (orbitBaseAct M 𝔫 c₀)
      (orbitGaloisFieldData M 𝔫 c₀)) := isAffineHom_galoisNormSrc _ _ _
  have : AlgebraicGeometry.IsIntegral (orbitGaloisScheme M 𝔫 c₀) := isIntegral_galoisScheme _ _ _
  have hdom_src : IsDominant (galoisNormSrc (orbitTorsionToBase M 𝔫 c₀).left (orbitBaseAct M 𝔫 c₀)
      (orbitGaloisFieldData M 𝔫 c₀)) := by
    have : IsDominant (Spec.map (CommRingCat.ofHom
        (algebraMap (orbitBaseScheme M 𝔫 c₀).functionField (orbitGaloisFieldData M 𝔫 c₀).L))) := by
      refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr ?_⟩
      simp [(RingHom.injective_iff_ker_eq_bot _).mp
        (algebraMap (orbitBaseScheme M 𝔫 c₀).functionField (orbitGaloisFieldData M 𝔫 c₀).L).injective]
    have : IsDominant ((orbitBaseScheme M 𝔫 c₀).fromSpecStalk
        (genericPoint (orbitBaseScheme M 𝔫 c₀))) := isDominant_fromSpecStalk_genericPoint
    change IsDominant (Spec.map _ ≫ _)
    exact (IsDominant.comp_iff _ _).mpr inferInstance
  have hdom_toBase : IsDominant (orbitGaloisToBase M 𝔫 c₀) :=
    Scheme.Hom.isDominant_fromNormalization _
  have hη_Z : genericPoint (orbitBaseScheme M 𝔫 c₀) ∈ orbitBaseAbelianOpen M 𝔫 c₀ :=
    ((genericPoint_spec (orbitBaseScheme M 𝔫 c₀)).mem_open_set_iff
      (orbitBaseAbelianOpen M 𝔫 c₀).2).mpr
      (let ⟨x, hx⟩ := nonempty_orbitBaseAbelianOpen M 𝔫 c₀; ⟨x, trivial, hx⟩)
  refine ⟨genericPoint (orbitGaloisScheme M 𝔫 c₀), ?_⟩
  change orbitGaloisToBase M 𝔫 c₀ (genericPoint (orbitGaloisScheme M 𝔫 c₀)) ∈
    orbitBaseAbelianOpen M 𝔫 c₀
  rwa [Scheme.Hom.genericPoint_eq_of_isDominant (orbitGaloisToBase M 𝔫 c₀)]

theorem orbitGaloisAct_preimage_abelianOpen (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (g : OrbitFullGaloisGroup M 𝔫 c₀) :
    (orbitGaloisAct M 𝔫 c₀ g).asIso.hom ⁻¹ᵁ orbitGaloisAbelianOpen M 𝔫 c₀ =
      orbitGaloisAbelianOpen M 𝔫 c₀ := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (orbitTorsionScheme M 𝔫 c₀) :=
    isIntegral_orbitTorsionScheme M 𝔫 c₀
  let : IsDominant (orbitTorsionToBase M 𝔫 c₀).left := isDominant_orbitTorsionToBase M 𝔫 c₀
  apply SetLike.ext; intro x
  change orbitGaloisToBase M 𝔫 c₀ ((galoisActHom _ _ _ g) x) ∈ orbitBaseAbelianOpen M 𝔫 c₀ ↔
    orbitGaloisToBase M 𝔫 c₀ x ∈ orbitBaseAbelianOpen M 𝔫 c₀
  rw [← Scheme.Hom.comp_apply, galoisActHom_toBase, Scheme.Hom.comp_apply]
  have hinv := orbitBaseAct_preimage_abelianOpen M 𝔫 c₀ g.1.2
  exact SetLike.ext_iff.mp hinv (orbitGaloisToBase M 𝔫 c₀ x)

end OrbitAbelianOpen

section OrbitGaloisToMinCompact

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Dominant morphism `U'_{c₀} ⟶ (M.C_aug c_q).scheme.left` on factor `j = (g, q)`. -/
def orbitTorsionToAugLevel (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    orbitTorsionScheme M 𝔫 c₀ ⟶ (M.C_aug (orbitClass 𝔫 c₀ j.2)).scheme.left :=
  ((orbitTorsionClosure M 𝔫 c₀).proj (Sum.inl j)).left ≫
    rmAugGraphSection (M.X (orbitClass 𝔫 c₀ j.2)) (M.C_aug (orbitClass 𝔫 c₀ j.2))

theorem orbitTorsionToAugLevel_comp_projNull (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    orbitTorsionToAugLevel M 𝔫 c₀ j ≫ (rmAugProjNull (M.C_aug (orbitClass 𝔫 c₀ j.2))).left =
      (orbitTorsionToBase M 𝔫 c₀).left ≫ ((orbitBaseClosure M 𝔫 c₀).proj j).left := by
  dsimp only [orbitTorsionToAugLevel]
  rw [Category.assoc, rmAugGraphSection_comp_projNull, ← orbitTorsionToBase_proj M 𝔫 c₀ j]; rfl

theorem isDominant_orbitTorsionToAugLevel (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    IsDominant (orbitTorsionToAugLevel M 𝔫 c₀ j) := by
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
  refine ⟨((orbitTorsionClosure M 𝔫 c₀).point τ').left pt, ?_⟩
  rw [← Scheme.Hom.comp_apply]
  have hcomp : ((orbitTorsionClosure M 𝔫 c₀).point τ').left ≫ orbitTorsionToAugLevel M 𝔫 c₀ j =
      ((M.C_aug c_q).point τ).left := by
    dsimp only [orbitTorsionToAugLevel]
    rw [← Category.assoc, ← Over.comp_left, ReducedClosure.point_comp_proj]
    change (M.X c_q).ηU (γ • τ') ≫ rmAugGraphSection (M.X c_q) (M.C_aug c_q) = _
    rw [hγτ, rmAugGraphSection_comp_ηU]
  exact congrArg (fun f : Spec (.of ℂ) ⟶ _ ↦ f pt) hcomp

/-- Canonical generic-point morphism `Spec K(M.C_aug c) ⟶ M.Y c` into the minimal compactification. -/
def rmAugGenToMinCompact (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.C_aug c).scheme.left :=
      (rmAugMinCompactData (M.X c) (M.C_aug c)).integral_up
    Spec (M.C_aug c).scheme.left.functionField ⟶ M.Y c :=
  letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  haveI : IsProper (M.C_aug c).scheme.hom := (rmAugMinCompactData (M.X c) (M.C_aug c)).proper_up
  letI : IsLocallyNoetherian (M.C_aug c).scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian (M.C_aug c).scheme.hom
  (rmAugMinCompactData (M.X c) (M.C_aug c)).genMap.toNormalization

theorem rmAugGenToMinCompact_comp_toNull (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) :
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.C_aug c).scheme.left :=
      (rmAugMinCompactData (M.X c) (M.C_aug c)).integral_up
    rmAugGenToMinCompact M c ≫ rmMinCompactAugToNull (M.X c) (M.C_aug c) =
      (M.C_aug c).scheme.left.fromSpecStalk (genericPoint (M.C_aug c).scheme.left) ≫
        (rmAugProjNull (M.C_aug c)).left := by
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  have : IsProper (M.C_aug c).scheme.hom := (rmAugMinCompactData (M.X c) (M.C_aug c)).proper_up
  let : IsLocallyNoetherian (M.C_aug c).scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian (M.C_aug c).scheme.hom
  exact Scheme.Hom.toNormalization_fromNormalization
    (rmAugMinCompactData (M.X c) (M.C_aug c)).genMap

/-- Generic-point morphism `Spec L_{c₀} ⟶ M.Y c_q` for factor `j = (g, q)`. -/
def orbitGaloisSpecToMinCompact (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
    letI := isDominant_orbitTorsionToBase M 𝔫 c₀
    Spec (CommRingCat.of (orbitGaloisFieldData M 𝔫 c₀).L) ⟶ M.Y (orbitClass 𝔫 c₀ j.2) :=
  letI := isIntegral_orbitBaseScheme M 𝔫 c₀
  letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
  letI := isDominant_orbitTorsionToBase M 𝔫 c₀
  letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let c_q := orbitClass 𝔫 c₀ j.2
  letI : AlgebraicGeometry.IsIntegral (M.C_aug c_q).scheme.left :=
    (rmAugMinCompactData (M.X c_q) (M.C_aug c_q)).integral_up
  letI : IsDominant (orbitTorsionToAugLevel M 𝔫 c₀ j) := isDominant_orbitTorsionToAugLevel M 𝔫 c₀ j
  Spec.map (CommRingCat.ofHom (algebraMap (orbitTorsionScheme M 𝔫 c₀).functionField
      (orbitGaloisFieldData M 𝔫 c₀).L)) ≫
    Spec.map (dominantFunctionFieldMap (orbitTorsionToAugLevel M 𝔫 c₀ j)) ≫
    rmAugGenToMinCompact M c_q

theorem orbitGaloisSpecToMinCompact_comp_toNull (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
    letI := isDominant_orbitTorsionToBase M 𝔫 c₀
    orbitGaloisSpecToMinCompact M 𝔫 c₀ j ≫
        rmMinCompactAugToNull (M.X (orbitClass 𝔫 c₀ j.2)) (M.C_aug (orbitClass 𝔫 c₀ j.2)) =
      galoisNormSrc (orbitTorsionToBase M 𝔫 c₀).left (orbitBaseAct M 𝔫 c₀)
          (orbitGaloisFieldData M 𝔫 c₀) ≫
        ((orbitBaseClosure M 𝔫 c₀).proj j).left := by
  let := isIntegral_orbitBaseScheme M 𝔫 c₀
  let := isIntegral_orbitTorsionScheme M 𝔫 c₀
  let := isDominant_orbitTorsionToBase M 𝔫 c₀
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let c_q := orbitClass 𝔫 c₀ j.2
  let : AlgebraicGeometry.IsIntegral (M.C_aug c_q).scheme.left :=
    (rmAugMinCompactData (M.X c_q) (M.C_aug c_q)).integral_up
  let : IsDominant (orbitTorsionToAugLevel M 𝔫 c₀ j) := isDominant_orbitTorsionToAugLevel M 𝔫 c₀ j
  have hcomp_ZL : CommRingCat.ofHom
        (algebraMap (orbitBaseScheme M 𝔫 c₀).functionField (orbitGaloisFieldData M 𝔫 c₀).L) =
      dominantFunctionFieldMap (orbitTorsionToBase M 𝔫 c₀).left ≫
        CommRingCat.ofHom
          (algebraMap (orbitTorsionScheme M 𝔫 c₀).functionField (orbitGaloisFieldData M 𝔫 c₀).L) :=
    CommRingCat.hom_ext <| RingHom.ext fun z ↦ (orbitGaloisFieldData M 𝔫 c₀).hcomp_ZU z
  dsimp only [orbitGaloisSpecToMinCompact]
  rw [Category.assoc, Category.assoc, rmAugGenToMinCompact_comp_toNull M c_q,
    ← Category.assoc (Spec.map (dominantFunctionFieldMap (orbitTorsionToAugLevel M 𝔫 c₀ j))),
    specMap_dominantFunctionFieldMap_comp_fromSpecStalk, Category.assoc,
    orbitTorsionToAugLevel_comp_projNull M 𝔫 c₀ j,
    ← Category.assoc ((orbitTorsionScheme M 𝔫 c₀).fromSpecStalk _),
    ← specMap_dominantFunctionFieldMap_comp_fromSpecStalk (orbitTorsionToBase M 𝔫 c₀).left,
    ← Category.assoc, ← Category.assoc, ← Spec.map_comp]
  dsimp only [galoisNormSrc]
  exact congrArg (fun f ↦ (Spec.map f ≫
    (orbitBaseScheme M 𝔫 c₀).fromSpecStalk (genericPoint (orbitBaseScheme M 𝔫 c₀))) ≫
    ((orbitBaseClosure M 𝔫 c₀).proj j).left) hcomp_ZL.symm

/-- Canonical morphism `orbitGaloisScheme M 𝔫 c₀ ⟶ M.Y c_q` lifting `orbitGaloisToBase ≫ p_j`
across `rmMinCompactAugToNull`, constructed by relative normalization universal property. -/
def orbitGaloisToMinCompact (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    orbitGaloisScheme M 𝔫 c₀ ⟶ M.Y (orbitClass 𝔫 c₀ j.2) :=
  letI := isIntegral_orbitBaseScheme M 𝔫 c₀
  letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
  letI := isDominant_orbitTorsionToBase M 𝔫 c₀
  letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  let c_q := orbitClass 𝔫 c₀ j.2
  let p_j := ((orbitBaseClosure M 𝔫 c₀).proj j).left
  let ν := rmMinCompactAugToNull (M.X c_q) (M.C_aug c_q)
  letI : IsFinite ν := (isFinite_and_isProper_rmMinCompactAug (M.X c_q) (M.C_aug c_q) (M.hA3 c_q)).1
  letI : IsIntegralHom (pullback.fst p_j ν) := inferInstance
  letI : IsAffineHom (galoisNormSrc (orbitTorsionToBase M 𝔫 c₀).left (orbitBaseAct M 𝔫 c₀)
      (orbitGaloisFieldData M 𝔫 c₀)) := isAffineHom_galoisNormSrc _ _ _
  let hLift : Spec (CommRingCat.of (orbitGaloisFieldData M 𝔫 c₀).L) ⟶ pullback p_j ν :=
    pullback.lift
      (galoisNormSrc (orbitTorsionToBase M 𝔫 c₀).left (orbitBaseAct M 𝔫 c₀)
        (orbitGaloisFieldData M 𝔫 c₀))
      (orbitGaloisSpecToMinCompact M 𝔫 c₀ j)
      (orbitGaloisSpecToMinCompact_comp_toNull M 𝔫 c₀ j).symm
  (galoisNormSrc (orbitTorsionToBase M 𝔫 c₀).left (orbitBaseAct M 𝔫 c₀)
      (orbitGaloisFieldData M 𝔫 c₀)).normalizationDesc
      hLift (pullback.fst p_j ν) (pullback.lift_fst _ _ _).symm ≫
    pullback.snd p_j ν

theorem orbitGaloisToMinCompact_toNull (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    orbitGaloisToMinCompact M 𝔫 c₀ j ≫
        rmMinCompactAugToNull (M.X (orbitClass 𝔫 c₀ j.2)) (M.C_aug (orbitClass 𝔫 c₀ j.2)) =
      orbitGaloisToBase M 𝔫 c₀ ≫ ((orbitBaseClosure M 𝔫 c₀).proj j).left := by
  let := isIntegral_orbitBaseScheme M 𝔫 c₀
  let := isIntegral_orbitTorsionScheme M 𝔫 c₀
  let := isDominant_orbitTorsionToBase M 𝔫 c₀
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  let c_q := orbitClass 𝔫 c₀ j.2
  let p_j := ((orbitBaseClosure M 𝔫 c₀).proj j).left
  let ν := rmMinCompactAugToNull (M.X c_q) (M.C_aug c_q)
  have : IsFinite ν := (isFinite_and_isProper_rmMinCompactAug (M.X c_q) (M.C_aug c_q) (M.hA3 c_q)).1
  have : IsIntegralHom (pullback.fst p_j ν) := inferInstance
  have : IsAffineHom (galoisNormSrc (orbitTorsionToBase M 𝔫 c₀).left (orbitBaseAct M 𝔫 c₀)
      (orbitGaloisFieldData M 𝔫 c₀)) := isAffineHom_galoisNormSrc _ _ _
  dsimp only [orbitGaloisToMinCompact]
  rw [Category.assoc, ← pullback.condition, ← Category.assoc,
    Scheme.Hom.normalizationDesc_comp]

theorem orbitGaloisAbelianOpen_le_preimage_augOpen (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    orbitGaloisAbelianOpen M 𝔫 c₀ ≤
      orbitGaloisToMinCompact M 𝔫 c₀ j ⁻¹ᵁ
        augMinCompactOpen (M.X (orbitClass 𝔫 c₀ j.2)) (M.C_aug (orbitClass 𝔫 c₀ j.2)) := by
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  intro x hx
  change rmMinCompactAugToNull (M.X (orbitClass 𝔫 c₀ j.2)) (M.C_aug (orbitClass 𝔫 c₀ j.2))
      (orbitGaloisToMinCompact M 𝔫 c₀ j x) ∈
    rmAugCuspLocusCompl (M.C0_aug (orbitClass 𝔫 c₀ j.2))
  rw [← Scheme.Hom.comp_apply, orbitGaloisToMinCompact_toNull, Scheme.Hom.comp_apply]
  exact orbitBaseAbelianOpen_le_preimage M 𝔫 c₀ j hx

/-- Restricted morphism from `orbitGaloisAbelianOpen M 𝔫 c₀` to `augMinCompactOpen` on factor `j`. -/
def orbitGaloisOpenToAugOpen (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    (orbitGaloisAbelianOpen M 𝔫 c₀).toScheme ⟶
      (augMinCompactOpen (M.X (orbitClass 𝔫 c₀ j.2)) (M.C_aug (orbitClass 𝔫 c₀ j.2))).toScheme :=
  letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  (orbitGaloisToMinCompact M 𝔫 c₀ j).resLE
    (augMinCompactOpen (M.X (orbitClass 𝔫 c₀ j.2)) (M.C_aug (orbitClass 𝔫 c₀ j.2)))
    (orbitGaloisAbelianOpen M 𝔫 c₀)
    (orbitGaloisAbelianOpen_le_preimage_augOpen M 𝔫 c₀ j)

/-- Canonical pullback Hodge line bundle `ω_j` on `orbitGaloisAbelianOpen M 𝔫 c₀` from factor `j`. -/
def orbitGaloisHodgeOpen (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    InvertibleSheaf (orbitGaloisAbelianOpen M 𝔫 c₀).toScheme :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  let c_q := orbitClass 𝔫 c₀ j.2
  (InvertibleSheaf.pullback (orbitGaloisOpenToAugOpen M 𝔫 c₀ j)).obj
    (augMinCompactHodgeOpen (M.X c_q) (M.C_aug c_q) (M.hA3 c_q))

end OrbitGaloisToMinCompact

end Lib.HilbertModularForms.Silliman.ConstTerm
