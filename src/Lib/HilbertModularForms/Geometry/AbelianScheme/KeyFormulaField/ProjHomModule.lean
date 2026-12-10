module

public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TopDual
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-!
# Base Hom-Module Structure and Trace Functional on `ℙ^d_L`

Defines the `L`-module structure on `F ⟶ G` over a `Spec L`-scheme `X`, proves compatibility
with `whiskerRight`, defines `projTopTrace` and `projTopDualMap`, and records `IsIso` restriction
vanishing for cokernels.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.SymmetricAlgebra
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

/-- `L`-module structure on `F ⟶ G` for `𝒪_X`-modules on a `Spec L`-scheme `X`. -/
@[instance_reducible]
scoped instance baseHomModule (L : Type) [CommRing L] {X : Scheme.{0}} [X.Over (Spec (.of L))]
    (F G : X.Modules) : Module L (F ⟶ G) where
  smul r φ := φ ≫ G.globalSectionsSmul (baseRingToGlobalSections L X r)
  one_smul φ := by
    change φ ≫ G.globalSectionsSmul (baseRingToGlobalSections L X 1) = φ
    rw [map_one, globalSectionsSmul_one, Category.comp_id]
  mul_smul r s φ := by
    change φ ≫ G.globalSectionsSmul (baseRingToGlobalSections L X (r * s)) =
      (φ ≫ G.globalSectionsSmul (baseRingToGlobalSections L X s)) ≫
        G.globalSectionsSmul (baseRingToGlobalSections L X r)
    rw [map_mul, globalSectionsSmul_mul, Category.assoc]
  smul_zero r := Limits.zero_comp
  smul_add r φ ψ := Preadditive.add_comp _ _ _ _ _ _
  add_smul r s φ := by
    change φ ≫ G.globalSectionsSmul (baseRingToGlobalSections L X (r + s)) = _
    rw [map_add, globalSectionsSmul_add, Preadditive.comp_add]; rfl
  zero_smul φ := by
    change φ ≫ G.globalSectionsSmul (baseRingToGlobalSections L X 0) = 0
    rw [map_zero, globalSectionsSmul_zero, Limits.comp_zero]

attribute [local instance] baseHomModule

lemma baseHomModule_smul_def (L : Type) [CommRing L] {X : Scheme.{0}} [X.Over (Spec (.of L))]
    {F G : X.Modules} (r : L) (φ : F ⟶ G) :
    r • φ = φ ≫ G.globalSectionsSmul (baseRingToGlobalSections L X r) := rfl

lemma baseHom_comp_left_smul (L : Type) [CommRing L] {X : Scheme.{0}} [X.Over (Spec (.of L))]
    {E F G : X.Modules} (u : E ⟶ F) (r : L) (φ : F ⟶ G) :
    u ≫ (r • φ) = r • (u ≫ φ) := by
  rw [baseHomModule_smul_def, baseHomModule_smul_def, Category.assoc]

lemma baseHom_comp_right_smul (L : Type) [CommRing L] {X : Scheme.{0}} [X.Over (Spec (.of L))]
    {F G H : X.Modules} (r : L) (φ : F ⟶ G) (v : G ⟶ H) :
    (r • φ) ≫ v = r • (φ ≫ v) := by
  rw [baseHomModule_smul_def, baseHomModule_smul_def, Category.assoc,
    globalSectionsSmul_naturality, Category.assoc]

lemma cohomologyMapBaseLinear_baseHom_smul (L : Type) [CommRing L] {X : Scheme.{0}}
    [X.Over (Spec (.of L))] {F G : X.Modules} (r : L) (φ : F ⟶ G) (q : ℕ) :
    cohomologyMapBaseLinear L X (r • φ) q = r • cohomologyMapBaseLinear L X φ q := by
  ext x
  rw [baseHomModule_smul_def, cohomologyMapBaseLinear_comp, LinearMap.comp_apply,
    LinearMap.smul_apply, cohomologyMapBaseLinear_apply, cohomologyMapBaseLinear_apply,
    cohomologyFunctor_map, cohomologyFunctor_map]
  exact (cohomologyMap_globalSectionsSmul_apply G q (baseRingToGlobalSections L X r)
    (cohomologyMap φ q x)).trans (base_smul_cohomology L X G q r (cohomologyMap φ q x)).symm

lemma globalSectionsSmul_whiskerRight {X : Scheme.{0}} (M N : X.Modules) (r : Γ(X, ⊤)) :
    M.globalSectionsSmul r ▷ N = (M ⊗ N).globalSectionsSmul r := by
  let f₁ : M ⊗ N ⟶ M ⊗ N := M.globalSectionsSmul r ▷ N
  let f₂ : M ⊗ N ⟶ M ⊗ N := (M ⊗ N).globalSectionsSmul r
  suffices h : (M.tensorUnderlyingIso N).inv ≫ f₁ = (M.tensorUnderlyingIso N).inv ≫ f₂ by
    exact (cancel_epi (M.tensorUnderlyingIso N).inv).mp h
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  apply (adj.homEquiv (M.val ⊗ N.val) (M ⊗ N)).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  refine PresheafOfModules.hom_ext fun U ↦ ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  refine TensorProduct.inductionOn p (fun t e ↦ ?_) (fun x y hx hy ↦ ?_)
  · let t' : Γ(M, U.unop) := t
    let e' : Γ(N, U.unop) := e
    have h1 := congrArg (Hom.app (X := X) ((M.tensorUnderlyingIso N).inv ≫ f₁) U.unop)
      (tensorUnderlyingIso_hom_app_tmulRight M (L := N) (U := U.unop) e' t')
    have h2 := congrArg (Hom.app (X := X) ((M.tensorUnderlyingIso N).inv ≫ f₂) U.unop)
      (tensorUnderlyingIso_hom_app_tmulRight M (L := N) (U := U.unop) e' t')
    have hhi (y : Γ(M ⊗ N, U.unop)) :
        Hom.app (X := X) (M.tensorUnderlyingIso N).inv U.unop
          (Hom.app (X := X) (M.tensorUnderlyingIso N).hom U.unop y) = y := by
      have hid := ConcreteCategory.congr_hom
        (congrArg (fun k ↦ Hom.app (X := X) k U.unop) (M.tensorUnderlyingIso N).hom_inv_id) y
      erw [Hom.comp_app (φ := (M.tensorUnderlyingIso N).hom)
        (ψ := (M.tensorUnderlyingIso N).inv), ConcreteCategory.comp_apply] at hid
      exact hid
    have hc1 : Hom.app (X := X) ((M.tensorUnderlyingIso N).inv ≫ f₁) U.unop
        (Hom.app (X := X) (M.tensorUnderlyingIso N).hom U.unop (tmulRight M e' t')) =
        Hom.app (X := X) f₁ U.unop (tmulRight M e' t') := by
      rw [Hom.comp_app (φ := (M.tensorUnderlyingIso N).inv) (ψ := f₁),
        ConcreteCategory.comp_apply, hhi]
    have hc2 : Hom.app (X := X) ((M.tensorUnderlyingIso N).inv ≫ f₂) U.unop
        (Hom.app (X := X) (M.tensorUnderlyingIso N).hom U.unop (tmulRight M e' t')) =
        Hom.app (X := X) f₂ U.unop (tmulRight M e' t') := by
      rw [Hom.comp_app (φ := (M.tensorUnderlyingIso N).inv) (ψ := f₂),
        ConcreteCategory.comp_apply, hhi]
    rw [hc1] at h1
    rw [hc2] at h2
    change Hom.app (X := X) ((M.tensorUnderlyingIso N).inv ≫ f₁) U.unop
        (((adj.unit.app (M.val ⊗ N.val)).app U) (t' ⊗ₜ e')) =
      Hom.app (X := X) ((M.tensorUnderlyingIso N).inv ≫ f₂) U.unop
        (((adj.unit.app (M.val ⊗ N.val)).app U) (t' ⊗ₜ e'))
    rw [← h1, ← h2]
    have hwl : Hom.app (X := X) f₁ U.unop (tmulRight M e' t') =
        tmulRight M e' ((M.globalSectionsSmul r).app U.unop t') := by
      have h := congrArg (fun φ ↦ φ.hom (t' ⊗ₜ e'))
        (Functor.LaxMonoidal.μ_natural_left (sectionsFunctor U.unop) (M.globalSectionsSmul r) N)
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
        LinearMap.comp_apply] at h
      rw [tmulRight_apply M e' t', tmulRight_apply M e' ((M.globalSectionsSmul r).app U.unop t')]
      exact h.symm
    have hsm : (M.globalSectionsSmul r).app U.unop t' =
        X.presheaf.map U.unop.leTop.op r • t' := by
      rw [globalSectionsSmul_app]; exact M.smul_apply _ t'
    have hsm2 : Hom.app (X := X) f₂ U.unop (tmulRight M e' t') =
        X.presheaf.map U.unop.leTop.op r • tmulRight M e' t' := by
      change ((M ⊗ N).globalSectionsSmul r).app U.unop (tmulRight M e' t') = _
      rw [globalSectionsSmul_app]; exact (M ⊗ N).smul_apply _ (tmulRight M e' t')
    rw [hwl, hsm, hsm2]
    exact LinearMap.map_smul (tmulRight M e') (X.presheaf.map U.unop.leTop.op r) t'
  · let φ₁ : ((M.val ⊗ N.val).obj U : _) →ₗ[X.ringCatSheaf.obj.obj U] _ :=
      ((adj.unit.app (M.val ⊗ N.val) ≫
        (SheafOfModules.forget X.ringCatSheaf ⋙
          PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)).map
            ((M.tensorUnderlyingIso N).inv ≫ f₁)).app U).hom
    let φ₂ : ((M.val ⊗ N.val).obj U : _) →ₗ[X.ringCatSheaf.obj.obj U] _ :=
      ((adj.unit.app (M.val ⊗ N.val) ≫
        (SheafOfModules.forget X.ringCatSheaf ⋙
          PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)).map
            ((M.tensorUnderlyingIso N).inv ≫ f₂)).app U).hom
    exact (φ₁.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (φ₂.map_add x y).symm)

def unitHomEquivGlobalSections (L : Type) [Field L] {X : Scheme.{0}} [X.Over (Spec (.of L))]
    (M : X.Modules) : (𝟙_ X.Modules ⟶ M) ≃ₗ[L] Γ(M, ⊤) where
  toFun ψ := M.unitHomEquivTop ψ
  invFun s := M.unitHomEquivTop.symm s
  left_inv ψ := M.unitHomEquivTop.left_inv ψ
  right_inv s := M.unitHomEquivTop.right_inv s
  map_add' φ ψ := by
    have h (f : 𝟙_ X.Modules ⟶ M) :
        M.unitHomEquivTop f = f.val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤)) :=
      unitHomEquivTop_apply M f
    change M.unitHomEquivTop (φ + ψ) = M.unitHomEquivTop φ + M.unitHomEquivTop ψ
    rw [h, h, h]; rfl
  map_smul' r ψ := by
    have h1 : M.unitHomEquivTop (ψ ≫ M.globalSectionsSmul (baseRingToGlobalSections L X r)) =
        (M.globalSectionsSmul (baseRingToGlobalSections L X r)).app ⊤ (M.unitHomEquivTop ψ) :=
      unitHomEquivTop_comp M ψ _
    rw [RingHom.id_apply, baseHomModule_smul_def]
    change M.unitHomEquivTop (ψ ≫ M.globalSectionsSmul (baseRingToGlobalSections L X r)) =
      r • M.unitHomEquivTop ψ
    rw [h1, globalSectionsSmul_app_top_apply, base_smul_globalSections]

def projCoord {L : Type} [Field L] {m : ℕ} (i : Fin m) :
    SymmetricAlgebra L (Fin m → L) :=
  _root_.SymmetricAlgebra.ι L (Fin m → L) (Pi.basisFun L (Fin m) i)

lemma projCoord_mem {L : Type} [Field L] {m : ℕ} (i : Fin m) :
    projCoord (L := L) i ∈ homogeneousSubmodule L (Fin m → L) 1 :=
  ι_mem_homogeneousSubmodule L _ _

lemma iSup_basicOpen_projCoord_eq_top {L : Type} [Field L] (m : ℕ) :
    ⨆ i : Fin m, Proj.basicOpen (homogeneousSubmodule L (Fin m → L)) (projCoord i) = ⊤ :=
  by simpa only [projCoord, ← Pi.basisFun_apply] using
    iSup_basicOpen_ι_eq_top L (Fin m → L) (Pi.basisFun L _) (Pi.basisFun L _).span_eq

def twistingSheafInv {L : Type} [Field L] {d : ℕ} (k : ℤ) :
    InvertibleSheaf (Proj (homogeneousSubmodule L (Fin (d + 1) → L))) :=
  ⟨Proj.twistingSheaf (homogeneousSubmodule L (Fin (d + 1) → L)) k,
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top
      (_root_.SymmetricAlgebra.ι L (Fin (d + 1) → L))
      (ι_mem_homogeneousSubmodule L _)
      (iSup_basicOpen_ι_eq_top L (Fin (d + 1) → L) id (by simp)) k⟩

/-- Canonical trace functional `Cohomology 𝒪(-(n + 2)) (n + 1) ≃ₗ[L] L` on `ℙ^{n+1}_L`. -/
def projTopTrace (L : Type) [Field L] (n : ℕ) :
    Cohomology (Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L))
      (-((n + 2 : ℕ) : ℤ))) (n + 1) ≃ₗ[L] L :=
  ((Pi.basisFun L (Fin (n + 2))).nonempty_linearEquiv_cohomology_top_twistingSheaf_neg_card
    (by rw [Fintype.card_fin])).some

/-- General trace-induced duality map on any `Spec L`-scheme `X` with `tr : H^d(X, ω) ≃ₗ[L] L`. -/
def dualMapOfTrace (L : Type) [Field L] {X : Scheme.{0}} [X.Over (Spec (.of L))]
    (d : ℕ) (ω : X.Modules) (tr : Cohomology ω d ≃ₗ[L] L) (F : X.Modules) :
    (F ⟶ ω) →ₗ[L] Module.Dual L (Cohomology F d) where
  toFun φ := tr.toLinearMap.comp (cohomologyMapBaseLinear L X φ d)
  map_add' φ ψ := by
    ext x
    rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      Scheme.Modules.cohomologyMapBaseLinear_add, LinearMap.add_apply, _root_.map_add]
  map_smul' r φ := by
    ext x
    rw [RingHom.id_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      cohomologyMapBaseLinear_baseHom_smul, LinearMap.smul_apply, _root_.map_smul]

lemma dualMapOfTrace_naturality (L : Type) [Field L] {X : Scheme.{0}} [X.Over (Spec (.of L))]
    (d : ℕ) (ω : X.Modules) (tr : Cohomology ω d ≃ₗ[L] L) {F G : X.Modules}
    (u : F ⟶ G) (φ : G ⟶ ω) :
    dualMapOfTrace L d ω tr F (u ≫ φ) =
      (dualMapOfTrace L d ω tr G φ).comp (cohomologyMapBaseLinear L X u d) := by
  ext x
  simp only [dualMapOfTrace, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    cohomologyMapBaseLinear_comp]

/-- The Grothendieck-Serre top-duality map on `ℙ^{n+1}_L`: sends `φ : F ⟶ ω_P` to
`projTopTrace ∘ H^{n+1}(φ)`. -/
def projTopDualMap (L : Type) [Field L] (n : ℕ)
    (F : (Proj (homogeneousSubmodule L (Fin (n + 2) → L))).Modules) :
    (F ⟶ Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (-((n + 2 : ℕ) : ℤ))) →ₗ[L]
      Module.Dual L (Cohomology F (n + 1)) :=
  dualMapOfTrace L (n + 1) _ (projTopTrace L n) F

lemma projTopDualMap_naturality (L : Type) [Field L] (n : ℕ)
    {F G : (Proj (homogeneousSubmodule L (Fin (n + 2) → L))).Modules}
    (u : F ⟶ G)
    (φ : G ⟶ Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (-((n + 2 : ℕ) : ℤ))) :
    projTopDualMap L n F (u ≫ φ) =
      (projTopDualMap L n G φ).comp (cohomologyMapBaseLinear L _ u (n + 1)) :=
  dualMapOfTrace_naturality L (n + 1) _ (projTopTrace L n) u φ

private lemma isIso_app_of_eq {X : Scheme.{0}} {M N : X.Modules} (φ : M ⟶ N)
    {U V : X.Opens} (h : U = V) (hi : IsIso (φ.app U)) : IsIso (φ.app V) := by
  cases h; exact hi

lemma isIso_app_of_isIso_restrict {X : Scheme.{0}} {M N : X.Modules}
    (φ : M ⟶ N) {W₁ V : X.Opens} (hW₁ : IsIso ((Scheme.Modules.restrictFunctor W₁.ι).map φ))
    (hVW₁ : V ≤ W₁) : IsIso (φ.app V) := by
  have himg : W₁.ι ''ᵁ (W₁.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, W₁.opensRange_ι, inf_eq_right.mpr hVW₁]
  have hi : IsIso (φ.app (W₁.ι ''ᵁ (W₁.ι ⁻¹ᵁ V))) := Hom.isIso_iff_isIso_app.mp hW₁ (W₁.ι ⁻¹ᵁ V)
  exact isIso_app_of_eq φ himg hi

lemma subsingleton_cohomologyOn_of_isIso_restrict {X : Scheme.{0}} {M N : X.Modules}
    (φ : M ⟶ N) (W₁ : X.Opens) (hW₁ : IsIso ((Scheme.Modules.restrictFunctor W₁.ι).map φ))
    (U : X.Opens) (hUW₁ : U ≤ W₁) (q : ℕ) :
    Subsingleton (cohomologyOn (cokernel φ) q U) := by
  have : IsIso ((Scheme.Modules.restrictFunctor U.ι).map φ) :=
    isIso_restrictFunctor_map_of_isIso_app φ U fun V hV ↦
      isIso_app_of_isIso_restrict φ hW₁ (hV.trans hUW₁)
  let e1 : (cokernel φ).restrict U.ι ≅ (Scheme.Modules.pullback U.ι).obj (cokernel φ) :=
    (Scheme.Modules.restrictFunctorIsoPullback U.ι).app (cokernel φ)
  let e2 : (Scheme.Modules.pullback U.ι).obj (cokernel φ) ≅
      cokernel ((Scheme.Modules.pullback U.ι).map φ) :=
    PreservesCokernel.iso (Scheme.Modules.pullback U.ι) φ
  have : IsIso ((Scheme.Modules.pullback U.ι).map φ) :=
    ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
      (Arrow.isoMk ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M)
        ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app N)
        ((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.naturality φ).symm)).mp ‹_›
  have hz : IsZero ((cokernel φ).restrict U.ι) :=
    (Limits.isZero_cokernel_of_epi ((Scheme.Modules.pullback U.ι).map φ)).of_iso (e1 ≪≫ e2)
  have hcoZ : IsZero ((cohomologyFunctor U.toScheme q).obj ((cokernel φ).restrict U.ι)) :=
    (cohomologyFunctor U.toScheme q).map_isZero hz
  have hsub : Subsingleton (Cohomology ((cokernel φ).restrict U.ι) q) := ⟨fun x y ↦ by
    have h0 := hcoZ.eq_of_src (𝟙 _) 0
    exact (ConcreteCategory.congr_hom h0 x).trans (ConcreteCategory.congr_hom h0 y).symm⟩
  have he : cohomologyOn (cokernel φ) q U ≅ AddCommGrpCat.of (Cohomology ((cokernel φ).restrict U.ι) q) :=
    eqToIso (congrArg _ U.opensRange_ι.symm) ≪≫ cohomologyOnOpensRangeIso U.ι (cokernel φ) q
  exact ⟨fun a b ↦ he.addCommGroupIsoToAddEquiv.injective (@Subsingleton.elim _ hsub _ _)⟩

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
