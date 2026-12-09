module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugMinCompact
public import Lib.HilbertModularForms.Geometry.Engine.OpenImmersionAmple
public import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactGRing
public import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactProjEmbed
public import Lib.HilbertModularForms.Geometry.Engine.UniversallyJapanesePID
public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.MvPolynomial.SymmetricPresentation
public import TauCeti.RingTheory.RegularLocalRing.GRing
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-!
# Global Projective, G-Ring, and Boundary-Triviality Properties of `rmMinCompactAug`

Assembles the global properties of `rmMinCompactAug X C_aug` (under `RMBadReductionCuspAug`):
explicit twisting-sheaf comparison on `ProjSpace T ⨯ Spec R ≅ Proj (Sym_R (T →₀ R))`,
projective embedding of `rmMinCompactAug`, analytic normality of every stalk, and triviality
of invertible sheaves on finite schemes over a local ring and their base changes.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory NumberField Over
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.Ring
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Twisting-sheaf comparison for `ProjSpace T ⨯ Spec R ≅ Proj (Sym_R (T →₀ R))` -/

theorem mvPoly_baseChange_mem_iff (R T : Type) [CommRing R] (n : ℕ) (x : R ⊗[ℤ] MvPolynomial T ℤ) :
    x ∈ (MvPolynomial.homogeneousSubmodule.{0} T ℤ n).baseChange R ↔
      MvPolynomial.algebraTensorAlgEquiv (σ := T) ℤ R x ∈ MvPolynomial.homogeneousSubmodule T R n := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule.{0} T ℤ
  let eqv := MvPolynomial.algebraTensorAlgEquiv (σ := T) ℤ R
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hle : (𝒜 n).baseChange R ≤
        (MvPolynomial.homogeneousSubmodule T R n).comap eqv.toLinearMap := by
      rw [Submodule.baseChange_le_iff_le_comap]
      intro p hp
      change eqv (1 ⊗ₜ[ℤ] p) ∈ MvPolynomial.homogeneousSubmodule T R n
      rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.IsHomogeneous.map hp (algebraMap ℤ R)
    exact hle hx
  · have hbwd : ∀ y : MvPolynomial T R, y.IsHomogeneous n →
        eqv.symm y ∈ (𝒜 n).baseChange R := fun y hy ↦ by
      induction hy using MvPolynomial.IsWeightedHomogeneous.induction_on with
      | zero => simp
      | add _ _ _ _ hp hq => simpa only [map_add] using Submodule.add_mem _ hp hq
      | monomial d r hr =>
        rw [MvPolynomial.algebraTensorAlgEquiv_symm_monomial]
        refine Submodule.tmul_mem_baseChange_of_mem r ?_
        rw [MvPolynomial.mem_homogeneousSubmodule]
        exact MvPolynomial.isHomogeneous_monomial 1 (by rwa [Finsupp.degree_eq_weight_one])
    simpa [eqv.symm_apply_apply] using hbwd (eqv x) hx

/-- Graded homomorphism `R ⊗[ℤ] ℤ[X_t] →+*ᵍ R[X_t]`. -/
def mvPolyBaseChangeGradedHom (R T : Type) [CommRing R] :
    (fun n ↦ (MvPolynomial.homogeneousSubmodule.{0} T ℤ n).baseChange R) →+*ᵍ
      MvPolynomial.homogeneousSubmodule T R where
  toRingHom := (MvPolynomial.algebraTensorAlgEquiv (σ := T) ℤ R).toRingHom
  map_mem := fun hx ↦ (mvPoly_baseChange_mem_iff R T _ _).mp hx

/-- Inverse graded homomorphism `R[X_t] →+*ᵍ R ⊗[ℤ] ℤ[X_t]`. -/
def mvPolyBaseChangeGradedHomSymm (R T : Type) [CommRing R] :
    MvPolynomial.homogeneousSubmodule T R →+*ᵍ
      (fun n ↦ (MvPolynomial.homogeneousSubmodule.{0} T ℤ n).baseChange R) where
  toRingHom := (MvPolynomial.algebraTensorAlgEquiv (σ := T) ℤ R).symm.toRingHom
  map_mem := fun hy ↦ (mvPoly_baseChange_mem_iff R T _ _).mpr (by simpa using hy)

lemma mvPolyBaseChangeGradedHom_rightInverse (R T : Type) [CommRing R] :
    Function.RightInverse (mvPolyBaseChangeGradedHom R T) (mvPolyBaseChangeGradedHomSymm R T) :=
  fun x ↦ (MvPolynomial.algebraTensorAlgEquiv (σ := T) ℤ R).symm_apply_apply x

lemma mvPolyBaseChangeGradedHom_leftInverse (R T : Type) [CommRing R] :
    Function.LeftInverse (mvPolyBaseChangeGradedHom R T) (mvPolyBaseChangeGradedHomSymm R T) :=
  fun y ↦ (MvPolynomial.algebraTensorAlgEquiv (σ := T) ℤ R).apply_symm_apply y

/-- `Proj` isomorphism identifying `Proj (R ⊗[ℤ] ℤ[X_t])` with `Proj R[X_t]`. -/
def mvPolyBaseChangeIso (R T : Type) [CommRing R] :
    Proj (fun n ↦ (MvPolynomial.homogeneousSubmodule.{0} T ℤ n).baseChange R) ≅
      Proj (MvPolynomial.homogeneousSubmodule T R) :=
  Proj.mapIso (mvPolyBaseChangeGradedHomSymm R T) (mvPolyBaseChangeGradedHom R T)
    (mvPolyBaseChangeGradedHom_rightInverse R T) (mvPolyBaseChangeGradedHom_leftInverse R T)

theorem isPullback_projSpace_prod_spec (R T : Type) [CommRing R] :
    IsPullback (prod.fst : New.ProjSpace T ⨯ Spec (.of R) ⟶ _) prod.snd
      (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule.{0} T ℤ))
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ R))) := by
  have h := IsPullback.of_is_product' (prodIsProd (New.ProjSpace T) (Spec (.of R))) specZIsTerminal
  rwa [specZIsTerminal.hom_ext (specZIsTerminal.from _) (Proj.toSpecCoeff _),
    specZIsTerminal.hom_ext (specZIsTerminal.from _) (Spec.map (CommRingCat.ofHom (algebraMap ℤ R)))] at h

/-- Explicit isomorphism `New.ProjSpace T ⨯ Spec (.of R) ≅ Proj (MvPolynomial.homogeneousSubmodule T R)`
commuting with the projections to `Spec (.of R)` and preserving `𝒪(1)`. -/
def projSpaceProdSpecIsoProjMvPoly (R T : Type) [CommRing R] :
    New.ProjSpace T ⨯ Spec (.of R) ≅ Proj (MvPolynomial.homogeneousSubmodule T R) :=
  (isPullback_projSpace_prod_spec R T).isoPullback ≪≫
    (Proj.baseChangeIso (MvPolynomial.homogeneousSubmodule.{0} T ℤ) R).symm ≪≫
    mvPolyBaseChangeIso R T

theorem projSpaceProdSpecIsoProjMvPoly_hom_toSpecCoeff (R T : Type) [CommRing R] :
    (projSpaceProdSpecIsoProjMvPoly R T).hom ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule T R) =
      Limits.prod.snd := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule.{0} T ℤ
  have hmap : (mvPolyBaseChangeIso R T).hom ≫
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule T R) =
      Proj.toSpecCoeff (fun n ↦ (𝒜 n).baseChange R) := by
    dsimp [mvPolyBaseChangeIso]
    rw [Proj.mapIso_hom (mvPolyBaseChangeGradedHomSymm R T) (mvPolyBaseChangeGradedHom R T)]
    exact Proj.map_toSpecCoeff (MvPolynomial.homogeneousSubmodule T R) _ _ fun r ↦ Subtype.ext <|
      (MvPolynomial.algebraTensorAlgEquiv (σ := T) ℤ R).symm.commutes r
  rw [projSpaceProdSpecIsoProjMvPoly, Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
    hmap, ← Proj.baseChangeIso_hom_snd 𝒜 R, Iso.symm_hom, Iso.inv_hom_id_assoc,
    (isPullback_projSpace_prod_spec R T).isoPullback_hom_snd]

/-- Canonical `Proj.map` presentation `Proj R[X_t] ⟶ Proj (Sym_R (T →₀ R))`. -/
def polySymProjMap (R T : Type) [CommRing R] :
    Proj (MvPolynomial.homogeneousSubmodule T R) ⟶
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (T →₀ R)) :=
  Proj.map (MvPolynomial.symmetricPresentation R T)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (MvPolynomial.symmetricPresentation_surjective R T))

/-- Explicit closed immersion `Y ⟶ Proj (Sym_R (T →₀ R))` via `projSpaceProdSpecIsoProjMvPoly`. -/
def projSymImmersionExplicit (R T : Type) [CommRing R] {Y : Scheme.{0}}
    (i : Y ⟶ New.ProjSpace T ⨯ Spec (.of R)) :
    Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (T →₀ R)) :=
  i ≫ (projSpaceProdSpecIsoProjMvPoly R T).hom ≫ polySymProjMap R T

instance isClosedImmersion_projSymImmersionExplicit (R T : Type) [CommRing R] {Y : Scheme.{0}}
    (i : Y ⟶ New.ProjSpace T ⨯ Spec (.of R)) [IsClosedImmersion i] :
    IsClosedImmersion (projSymImmersionExplicit R T i) := by
  have : IsClosedImmersion (polySymProjMap R T) :=
    Proj.isClosedImmersion_map _ _ (MvPolynomial.symmetricPresentation_surjective R T)
  dsimp [projSymImmersionExplicit]; infer_instance

theorem projSymImmersionExplicit_projToSpec (R T : Type) [CommRing R] {Y : Scheme.{0}}
    (i : Y ⟶ New.ProjSpace T ⨯ Spec (.of R)) :
    projSymImmersionExplicit R T i ≫ TauCeti.SymmetricAlgebra.projToSpec R (T →₀ R) =
      i ≫ Limits.prod.snd := by
  have hpres : polySymProjMap R T ≫ TauCeti.SymmetricAlgebra.projToSpec R (T →₀ R) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule T R) := by
    rw [TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def]
    exact Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext (by simp)
  rw [projSymImmersionExplicit, Category.assoc, Category.assoc, hpres,
    projSpaceProdSpecIsoProjMvPoly_hom_toSpecCoeff]

private lemma pullback_mvPolyBaseChangeIso_twistingSheaf (R T : Type) [CommRing R] :
    Nonempty ((Scheme.Modules.pullback (mvPolyBaseChangeIso R T).hom).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule T R) 1) ≅
      Proj.twistingSheaf (fun n ↦ (MvPolynomial.homogeneousSubmodule.{0} T ℤ n).baseChange R) 1) := by
  dsimp [mvPolyBaseChangeIso]
  rw [Proj.mapIso_hom (mvPolyBaseChangeGradedHomSymm R T) (mvPolyBaseChangeGradedHom R T)]
  exact ⟨Proj.pullbackTwistingSheafIso _ _ (MvPolynomial.X : T → MvPolynomial T R)
    (fun t ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X R t))
    (Proj.iSup_basicOpen_eq_top _ _ (MvPolynomial.irrelevant_eq_span_X T R).le) 1⟩

private lemma pullback_baseChangeProj_twistingSheaf (R T : Type) [CommRing R] :
    Nonempty ((Scheme.Modules.pullback
        (Proj.baseChangeProjection (MvPolynomial.homogeneousSubmodule.{0} T ℤ) R)).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule.{0} T ℤ) 1) ≅
      Proj.twistingSheaf
        (fun n ↦ (MvPolynomial.homogeneousSubmodule.{0} T ℤ n).baseChange R) 1) := by
  rw [Proj.baseChangeProjection_def]
  exact ⟨Proj.pullbackTwistingSheafIso _ _ (MvPolynomial.X : T → MvPolynomial T ℤ)
    (fun t ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X ℤ t))
    (New.ProjSpace.hyperplaneBundle T).cover 1⟩

private lemma pullback_emb_twistingSheaf (R T : Type) [CommRing R] :
    Nonempty ((Scheme.Modules.pullback (polySymProjMap R T)).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (T →₀ R)) 1) ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule T R) 1) :=
  ⟨@asIso _ _ _ _
    (Proj.pullbackTwistingSheafMap (MvPolynomial.symmetricPresentation R T)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (MvPolynomial.symmetricPresentation_surjective R T)) 1)
    (TauCeti.SymmetricAlgebra.isIso_pullbackTwistingSheafMap
      (MvPolynomial.symmetricPresentation R T) _ 1)⟩

/-- Twisting-sheaf comparison for `projSymImmersionExplicit R T i`. -/
theorem pullback_projSymImmersionExplicit_twistingSheaf_iso (R T : Type) [CommRing R]
    {Y : Scheme.{0}} (i : Y ⟶ New.ProjSpace T ⨯ Spec (.of R)) :
    Nonempty ((Scheme.Modules.pullback (projSymImmersionExplicit R T i)).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (T →₀ R)) 1) ≅
      ((InvertibleSheaf.pullback (i ≫ Limits.prod.fst)).obj (projSpaceTwistingSheafOne T)).obj) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule.{0} T ℤ
  obtain ⟨hemb⟩ := pullback_emb_twistingSheaf R T
  obtain ⟨he₃⟩ := pullback_mvPolyBaseChangeIso_twistingSheaf R T
  obtain ⟨hbc⟩ := pullback_baseChangeProj_twistingSheaf R T
  let g12 : New.ProjSpace T ⨯ Spec (.of R) ⟶ Proj (fun n ↦ (𝒜 n).baseChange R) :=
    (isPullback_projSpace_prod_spec R T).isoPullback.hom ≫ (Proj.baseChangeIso 𝒜 R).inv
  have hfst : g12 ≫ Proj.baseChangeProjection 𝒜 R = Limits.prod.fst := by
    dsimp [g12]; rw [Category.assoc, ← Proj.baseChangeIso_hom_fst 𝒜 R, Iso.inv_hom_id_assoc,
      (isPullback_projSpace_prod_spec R T).isoPullback_hom_fst]
  have h12 : (Scheme.Modules.pullback g12).obj (Proj.twistingSheaf (fun n ↦ (𝒜 n).baseChange R) 1) ≅
      (Scheme.Modules.pullback (Limits.prod.fst : New.ProjSpace T ⨯ Spec (.of R) ⟶ _)).obj
        (Proj.twistingSheaf 𝒜 1) :=
    ((Scheme.Modules.pullback g12).mapIso hbc.symm) ≪≫
      ((Scheme.Modules.pullbackComp g12 (Proj.baseChangeProjection 𝒜 R)).app _) ≪≫ eqToIso (by rw [hfst])
  have h123 : (Scheme.Modules.pullback (projSpaceProdSpecIsoProjMvPoly R T).hom).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule T R) 1) ≅
      (Scheme.Modules.pullback (Limits.prod.fst : New.ProjSpace T ⨯ Spec (.of R) ⟶ _)).obj
        (Proj.twistingSheaf 𝒜 1) :=
    eqToIso (by simp [projSpaceProdSpecIsoProjMvPoly, g12, Category.assoc]; rfl) ≪≫
      ((Scheme.Modules.pullbackComp g12 (mvPolyBaseChangeIso R T).hom).symm.app _) ≪≫
      ((Scheme.Modules.pullback g12).mapIso he₃) ≪≫ h12
  have hcomp : (Scheme.Modules.pullback ((projSpaceProdSpecIsoProjMvPoly R T).hom ≫
        polySymProjMap R T)).obj
      (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (T →₀ R)) 1) ≅
      (Scheme.Modules.pullback (Limits.prod.fst : New.ProjSpace T ⨯ Spec (.of R) ⟶ _)).obj
        (projSpaceTwistingSheafOne T).obj :=
    ((Scheme.Modules.pullbackComp (projSpaceProdSpecIsoProjMvPoly R T).hom
      (polySymProjMap R T)).symm.app _) ≪≫
      ((Scheme.Modules.pullback (projSpaceProdSpecIsoProjMvPoly R T).hom).mapIso hemb) ≪≫ h123
  refine ⟨((Scheme.Modules.pullbackComp i _).symm.app _) ≪≫
    ((Scheme.Modules.pullback i).mapIso hcomp) ≪≫
    ((Scheme.Modules.pullbackComp i Limits.prod.fst).app (projSpaceTwistingSheafOne T).obj) ≪≫
    eqToIso (InvertibleSheaf.pullback_obj_obj (i ≫ Limits.prod.fst)
      (projSpaceTwistingSheafOne T)).symm⟩

/-! ### 2. Projective embedding of `rmMinCompactAug X C_aug` -/

section RMMinCompactAug

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
  {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}

/-- Under `hA3 : RMBadReductionCuspAug X C_aug` over a Noetherian universally Japanese ring `O`,
`rmMinCompactAug X C_aug` embeds as a closed subscheme of `New.ProjSpace T' ⨯ Spec (.of O)` over
`Spec (.of O)` with `𝒪(1)` isomorphic to a positive tensor power of the pullback of `𝒪_{C0}(1)`. -/
theorem exists_projSpace_closedImmersion_rmMinCompactAug
    [IsNoetherianRing O] [IsUniversallyJapanese O]
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug) :
    ∃ (T' : Type) (_ : Finite T') (d : ℕ) (_ : 0 < d)
      (j : rmMinCompactAug X C_aug ⟶ New.ProjSpace T' ⨯ Spec (.of O)),
      IsClosedImmersion j ∧
      j ≫ Limits.prod.snd = rmMinCompactAugToNull X C_aug ≫ C0.scheme.hom ∧
      Nonempty ((TauCeti.tensorPow ((InvertibleSheaf.pullback
          (rmMinCompactAugToNull X C_aug ≫ (C0.proj ()).left ≫ Limits.prod.fst)).obj
          (projSpaceTwistingSheafOne _)) d).obj ≅
        ((InvertibleSheaf.pullback (j ≫ Limits.prod.fst)).obj
          (projSpaceTwistingSheafOne T')).obj) ∧
      Nonempty ((TauCeti.tensorPow ((InvertibleSheaf.pullback
          (rmMinCompactAugToNull X C_aug ≫ (C0.proj ()).left ≫ Limits.prod.fst)).obj
          (projSpaceTwistingSheafOne _)) d).obj ≅
        (Scheme.Modules.pullback (projSymImmersionExplicit O T' j)).obj
          (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule O (T' →₀ O)) 1)) := by
  have : IsFinite (rmMinCompactAugToNull X C_aug) :=
    (isFinite_and_isProper_rmMinCompactAug X C_aug hA3).1
  have : IsClosedImmersion (C0.proj ()).left := isClosedImmersion_rmAugNullClosure_proj C0
  obtain ⟨T', _, d, hd, j, hj_cl, hj_snd, ⟨hiso⟩⟩ :=
    exists_closedImmersion_projSpace_of_isFinite_projSpace (C0.proj ()).left
      (rmMinCompactAugToNull X C_aug)
  obtain ⟨hcomp⟩ := pullback_projSymImmersionExplicit_twistingSheaf_iso O T' j
  refine ⟨T', inferInstance, d, hd, j, hj_cl, ?_, ⟨hiso⟩, ⟨hiso ≪≫ hcomp.symm⟩⟩
  rw [hj_snd]
  exact congrArg (rmMinCompactAugToNull X C_aug ≫ ·) (Over.w (C0.proj ()))

/-! ### 3. Analytic normality of every stalk of `rmMinCompactAug X C_aug` -/

/-- Every stalk of `rmMinCompactAug X C_aug` over `O = Localization.Away a` (`a : ℤ`) has an
integrally closed domain as its maximal-ideal adic completion. -/
theorem isDomain_and_isIntegrallyClosed_adicCompletion_stalk_rmMinCompactAug_away
    (a : ℤ) {ιO : Localization.Away a →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug) (x : rmMinCompactAug X C_aug) :
    IsDomain (AdicCompletion (IsLocalRing.maximalIdeal ((rmMinCompactAug X C_aug).presheaf.stalk x))
      ((rmMinCompactAug X C_aug).presheaf.stalk x)) ∧
    IsIntegrallyClosed
      (AdicCompletion (IsLocalRing.maximalIdeal ((rmMinCompactAug X C_aug).presheaf.stalk x))
        ((rmMinCompactAug X C_aug).presheaf.stalk x)) :=
  have := isUniversallyJapanese_localization_away_int a
  have := (isFinite_and_isProper_rmMinCompactAug X C_aug hA3).2
  have := isNormalScheme_rmMinCompactAug X C_aug
  isDomain_and_isIntegrallyClosed_adicCompletion_stalk_of_locallyOfFiniteType_away a
    (rmMinCompactAugToNull X C_aug ≫ C0.scheme.hom) x

/-- Every stalk of `rmMinCompactAug X C_aug` over a Noetherian universally Japanese G-ring `O`
whose polynomial rings `O[x₁..xₙ]` are G-rings has an integrally closed domain as its
maximal-ideal adic completion. -/
theorem isDomain_and_isIntegrallyClosed_adicCompletion_stalk_rmMinCompactAug_of_isGRing
    [IsGRing O] [IsNoetherianRing O] [IsUniversallyJapanese O]
    (hpoly : ∀ n : ℕ, IsGRing (MvPolynomial (Fin n) O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug) (x : rmMinCompactAug X C_aug) :
    IsDomain (AdicCompletion (IsLocalRing.maximalIdeal ((rmMinCompactAug X C_aug).presheaf.stalk x))
      ((rmMinCompactAug X C_aug).presheaf.stalk x)) ∧
    IsIntegrallyClosed
      (AdicCompletion (IsLocalRing.maximalIdeal ((rmMinCompactAug X C_aug).presheaf.stalk x))
        ((rmMinCompactAug X C_aug).presheaf.stalk x)) :=
  have := (isFinite_and_isProper_rmMinCompactAug X C_aug hA3).2
  have := isNormalScheme_rmMinCompactAug X C_aug
  isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing_base hpoly
    (rmMinCompactAugToNull X C_aug ≫ C0.scheme.hom) x

end RMMinCompactAug

/-! ### 4. Triviality of invertible sheaves on finite schemes over a local ring -/

private lemma finite_maximalSpectrum_of_module_finite_over_localRing
    {O R : Type*} [CommRing O] [IsLocalRing O] [CommRing R] [Algebra O R] [Module.Finite O R] :
    Finite (MaximalSpectrum R) := by
  let 𝔪 := IsLocalRing.maximalIdeal O
  let J := 𝔪.map (algebraMap O R)
  have hle : ∀ P : MaximalSpectrum R, J ≤ P.asIdeal := fun P ↦ Ideal.map_le_iff_le_comap.mpr <| by
    rw [IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
      (algebraMap O R) (Algebra.isIntegral_def.mp inferInstance) P.asIdeal)]
  let _ : Field (O ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let _ : Algebra (O ⧸ 𝔪) (R ⧸ J) := (Ideal.quotientMap J (algebraMap O R) Ideal.le_comap_map).toAlgebra
  have _ : IsScalarTower O (O ⧸ 𝔪) (R ⧸ J) := .of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Finite O (R ⧸ J) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ O J).toLinearMap Ideal.Quotient.mk_surjective
  have _ : Module.Finite (O ⧸ 𝔪) (R ⧸ J) := Module.Finite.of_restrictScalars_finite O (O ⧸ 𝔪) (R ⧸ J)
  have _ : IsArtinianRing (R ⧸ J) := isArtinian_of_tower (O ⧸ 𝔪) inferInstance
  have hcomap : ∀ I : Ideal R, J ≤ I → (I.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J) = I :=
    fun I hI ↦ by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker, sup_eq_left.mpr hI]
  have hmax : ∀ P : MaximalSpectrum R, (P.asIdeal.map (Ideal.Quotient.mk J)).IsMaximal := fun P ↦
    ⟨⟨fun htop ↦ P.isMaximal.ne_top (top_unique <| by
        simpa [hcomap P.asIdeal (hle P)] using Ideal.comap_mono (f := Ideal.Quotient.mk J) htop.ge),
      fun K hK ↦ by
        by_cases htop : K.comap (Ideal.Quotient.mk J) = ⊤
        · rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective K, htop, Ideal.map_top]
        · exact absurd (by rw [P.isMaximal.eq_of_le htop (le_trans Ideal.le_comap_map
            (Ideal.comap_mono hK.le)), Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective])
            hK.ne⟩⟩
  refine Finite.of_injective (fun P : MaximalSpectrum R ↦
    (⟨P.asIdeal.map (Ideal.Quotient.mk J), hmax P⟩ : MaximalSpectrum (R ⧸ J))) fun P Q hPQ ↦ ?_
  exact MaximalSpectrum.ext <| by
    simpa [hcomap P.asIdeal (hle P), hcomap Q.asIdeal (hle Q)] using
      congrArg (Ideal.comap (Ideal.Quotient.mk J) ∘ MaximalSpectrum.asIdeal) hPQ

private lemma subsingleton_pic_of_finite_maximalSpectrum (R : Type*) [CommRing R]
    [Finite (MaximalSpectrum R)] : Subsingleton (CommRing.Pic R) where
  allEq x y := by
    suffices ∀ z : CommRing.Pic R, z = 1 from (this x).trans (this y).symm
    intro z; rw [← z.mk_eq_self, CommRing.Pic.mk_eq_one_iff_free]
    exact Module.free_of_flat_of_finrank_eq R z 1 fun P ↦ by
      let _ : Field (R ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
      exact Module.Invertible.finrank_eq_one (R ⧸ P.asIdeal) ((R ⧸ P.asIdeal) ⊗[R] z)

/-- Every invertible sheaf on a scheme `Z` finite over `Spec (.of O)` (for a local ring `O`) is
isomorphic to the trivial invertible sheaf `InvertibleSheaf.trivial Z`. -/
theorem nonempty_invertibleSheaf_iso_trivial_of_isFinite_over_localRing
    {O : Type} [CommRing O] [IsLocalRing O] {Z : Scheme.{0}}
    (f : Z ⟶ Spec (.of O)) [IsFinite f] (ℒ : InvertibleSheaf Z) :
    Nonempty (ℒ ≅ InvertibleSheaf.trivial Z) := by
  have : IsAffine Z := isAffine_of_isAffineHom f
  let _ : Algebra O Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of O)).inv ≫ f.appTop).hom.toAlgebra
  have hfin : Module.Finite O Γ(Z, ⊤) := by
    rw [← RingHom.finite_algebraMap]
    exact RingHom.Finite.comp f.finite_appTop
      (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (.of O)).inv).2)
  have := finite_maximalSpectrum_of_module_finite_over_localRing (O := O) (R := Γ(Z, ⊤))
  have := subsingleton_pic_of_finite_maximalSpectrum Γ(Z, ⊤)
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp (Subsingleton.elim
    (LineBundleClass.mk ℒ) (LineBundleClass.mk (InvertibleSheaf.trivial Z)))
  exact ⟨ObjectProperty.isoMk _ e⟩

/-- Base-change corollary: if `Z_O ⟶ Spec (.of O)` is finite (`O` local), `ℒ_O : InvertibleSheaf Z_O`,
and `g : Z_R ⟶ Z_O` is any morphism, then `(InvertibleSheaf.pullback g).obj ℒ_O` is isomorphic to
`InvertibleSheaf.trivial Z_R`. -/
theorem nonempty_pullback_invertibleSheaf_iso_trivial_of_baseChange
    {O : Type} [CommRing O] [IsLocalRing O] {Z_O Z_R : Scheme.{0}}
    (f : Z_O ⟶ Spec (.of O)) [IsFinite f] (ℒ_O : InvertibleSheaf Z_O) (g : Z_R ⟶ Z_O) :
    Nonempty ((InvertibleSheaf.pullback g).obj ℒ_O ≅ InvertibleSheaf.trivial Z_R) := by
  obtain ⟨e⟩ := nonempty_invertibleSheaf_iso_trivial_of_isFinite_over_localRing f ℒ_O
  have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj ℒ_O) =
      LineBundleClass.mk (InvertibleSheaf.trivial Z_R) := by
    rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff.mpr
      ⟨(TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z_O).ι.mapIso e⟩,
      LineBundleClass.mk_trivial, LineBundleClass.pullback_one g, ← LineBundleClass.mk_trivial]
  obtain ⟨e'⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact ⟨ObjectProperty.isoMk _ e'⟩

end Lib.HilbertModularForms.Geometry.Engine
