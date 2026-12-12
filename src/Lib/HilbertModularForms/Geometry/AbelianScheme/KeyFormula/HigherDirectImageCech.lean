module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.AffineGluing
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ExposedCechOps
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.OpenImmersionCech
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.LocalScalars
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Quasicoherent
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Comp
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Opens
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic

/-!
# Higher Direct Images vs Exposed Čech Cohomology on Affine Opens

For an abelian scheme `π : A → S` and any affine open `U ⊆ S`, constructs the `Γ(S, U)`-linear
equivalence `higherDirectImageSectionsLinearEquiv A n hU : Γ(R^n π_* 𝒪_A, U) ≃ₗ[Γ(S, U)] H^n(π⁻¹ U, 𝒪)`
and proves that for `V ≤ U` affine opens, restriction `Γ(R^n π_* 𝒪_A, U) → Γ(R^n π_* 𝒪_A, V)`
intertwines with `exposedCechPullbackHom Γ(S, U) j n` along `j : π⁻¹ V ↪ π⁻¹ U`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section OverAffine

lemma compactSpace_preimage_of_affine {S : Scheme.{0}} (A : AbelianScheme S)
    {U : S.Opens} (hU : IsAffineOpen U) : CompactSpace (A.toOver.hom ⁻¹ᵁ U).toScheme :=
  let _ : IsAffine U.toScheme := hU; QuasiCompact.compactSpace_of_compactSpace (A.toOver.hom ∣_ U)

lemma isSeparated_preimage_of_affine {S : Scheme.{0}} (A : AbelianScheme S)
    {U : S.Opens} (hU : IsAffineOpen U) :
    @IsSeparated _ _ ((A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom) := by
  have : IsProper (A.toOver.hom ∣_ U) := inferInstance
  have : IsSeparated hU.isoSpec.hom := inferInstance
  infer_instance

lemma topIso_inv_app_eq_baseRing {S : Scheme.{0}} (A : AbelianScheme S)
    {U : S.Opens} (hU : IsAffineOpen U) (r : Γ(S, U)) :
    let W := A.toOver.hom ⁻¹ᵁ U
    letI : W.toScheme.Over (Spec (.of Γ(S, U))) := ⟨(A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom⟩
    W.topIso.inv (A.toOver.hom.app U r) = baseRingToGlobalSections Γ(S, U) W.toScheme r := by
  dsimp only
  let W := A.toOver.hom ⁻¹ᵁ U
  let _ : W.toScheme.Over (Spec (.of Γ(S, U))) := ⟨(A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom⟩
  rw [baseRingToGlobalSections_apply]
  have happ : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) (h : ⊤ ≤ f ⁻¹ᵁ ⊤), f.appLE ⊤ ⊤ h = f.appTop :=
    fun {X _} f h ↦ by
      simp only [Scheme.Hom.appTop, Scheme.Hom.appLE]
      have hmap : X.presheaf.map (homOfLE h).op = 𝟙 _ :=
        (congrArg X.presheaf.map (Subsingleton.elim (homOfLE h).op (𝟙 _))).trans
          (X.presheaf.map_id _)
      exact (congrArg (f.app ⊤ ≫ ·) hmap).trans (Category.comp_id _)
  have htop_open : ∀ {X : Scheme.{0}} (V : X.Opens), V.ι.appLE V ⊤ V.ι_preimage_self.ge = V.topIso.inv :=
    fun {X} V ↦ by
      have hL : V.ι.appLE V ⊤ V.ι_preimage_self.ge =
          X.presheaf.map (homOfLE (x := V.ι ''ᵁ ⊤) (Set.image_subset_iff.mpr V.ι_preimage_self.ge)).op :=
        Scheme.Opens.ι_appLE V V ⊤ V.ι_preimage_self.ge
      have hR : V.topIso.inv = X.presheaf.map (eqToIso V.ι_image_top.symm).op.inv := by
        rw [Scheme.Opens.topIso]; exact Functor.mapIso_inv _ _
      rw [hL, hR]; exact congrArg X.presheaf.map (Subsingleton.elim _ _)
  have h1 : (Scheme.ΓSpecIso (.of Γ(S, U))).inv ≫ hU.isoSpec.hom.appTop = U.topIso.inv := by
    have hfrom := hU.fromSpec_appLE_self (by simp [hU.fromSpec_preimage_self])
    have hinv : hU.isoSpec.inv ≫ U.ι = hU.fromSpec := IsAffineOpen.isoSpec_inv_ι hU
    have hcon := Scheme.Hom.congr_appLE (hU.isoSpec.inv ≫ U.ι) hinv U ⊤ (by rw [hinv]; simp) (by simp)
    rw [hfrom, ← Scheme.Hom.appLE_comp_appLE (hU.isoSpec.inv) U.ι U ⊤ ⊤ U.ι_preimage_self.ge (by simp)] at hcon
    erw [happ hU.isoSpec.inv] at hcon; rw [htop_open U] at hcon
    have hcancel := congrArg (· ≫ hU.isoSpec.hom.appTop) hcon.symm
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop, Category.comp_id] at hcancel
    exact hcancel
  have h2 : U.topIso.inv ≫ (A.toOver.hom ∣_ U).appTop = A.toOver.hom.app U ≫ W.topIso.inv := by
    have hr := morphismRestrict_ι A.toOver.hom U
    have hpre : ⊤ ≤ (A.toOver.hom ∣_ U ≫ U.ι) ⁻¹ᵁ U := by
      rw [Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hr, Scheme.Hom.comp_preimage]
      exact W.ι_preimage_self.ge
    have hcon := Scheme.Hom.congr_appLE (A.toOver.hom ∣_ U ≫ U.ι) hr U ⊤ hpre
      (by rw [Scheme.Hom.comp_preimage]; exact W.ι_preimage_self.ge)
    rw [← Scheme.Hom.appLE_comp_appLE (A.toOver.hom ∣_ U) U.ι U ⊤ ⊤ U.ι_preimage_self.ge (by simp),
      ← Scheme.Hom.appLE_comp_appLE W.ι A.toOver.hom U W ⊤ (le_refl W) W.ι_preimage_self.ge,
      Scheme.Hom.appLE_eq_app, htop_open U, htop_open W] at hcon
    erw [happ (A.toOver.hom ∣_ U)] at hcon; exact hcon
  change W.topIso.inv (A.toOver.hom.app U r) =
    (((A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom).appTop).hom ((Scheme.ΓSpecIso (.of Γ(S, U))).inv.hom r)
  rw [Scheme.Hom.comp_appTop]
  exact ConcreteCategory.congr_hom (h2.symm.trans (congrArg (· ≫ (A.toOver.hom ∣_ U).appTop) h1.symm)) r

/-- `Γ(S, U)`-linear equivalence between `Γ(R^n π_* 𝒪_A, U)` and `H^n(π⁻¹ U, 𝒪)` over an
affine open `U ⊆ S`. -/
def higherDirectImageSectionsLinearEquiv {S : Scheme.{0}} (A : AbelianScheme S) (n : ℕ)
    {U : S.Opens} (hU : IsAffineOpen U) :
    let W := A.toOver.hom ⁻¹ᵁ U
    letI : W.toScheme.Over (Spec (.of Γ(S, U))) := ⟨(A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom⟩
    letI : Module Γ(S, U) (Cohomology (SheafOfModules.unit W.toScheme.ringCatSheaf) n) :=
      cohomologyBaseModule Γ(S, U) W.toScheme _ n
    Γ((A.toOver.hom.higherDirectImage n).obj (SheafOfModules.unit A.toScheme.ringCatSheaf), U) ≃ₗ[Γ(S, U)]
      Cohomology (SheafOfModules.unit W.toScheme.ringCatSheaf) n := by
  dsimp only
  let W := A.toOver.hom ⁻¹ᵁ U
  let _ : W.toScheme.Over (Spec (.of Γ(S, U))) := ⟨(A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom⟩
  let _ : Module Γ(S, U) (Cohomology (SheafOfModules.unit W.toScheme.ringCatSheaf) n) :=
    cohomologyBaseModule Γ(S, U) W.toScheme _ n
  let MA : A.toScheme.Modules := SheafOfModules.unit A.toScheme.ringCatSheaf
  let e1 := (A.toOver.hom.higherDirectImageSectionsAddEquiv MA n hU).symm
  let e2 := AddEquiv.ofBijective _ (W.cohomologyOnPullbackι_bijective MA n)
  let e3 : cohomologyOn ((Scheme.Modules.pullback W.ι).obj MA) n ⊤ ≃+
      cohomologyOn (𝟙_ W.toScheme.Modules) n ⊤ :=
    ((cohomologyOnFunctor W.toScheme n ⊤).mapIso (Scheme.Modules.pullbackObjUnitIso W.ι)).addCommGroupIsoToAddEquiv
  let e4 : cohomologyOn (𝟙_ W.toScheme.Modules) n ⊤ ≃+ Cohomology (SheafOfModules.unit W.toScheme.ringCatSheaf) n :=
    (cohomologyOnTopIso (𝟙_ W.toScheme.Modules) n).addCommGroupIsoToAddEquiv
  refine (e1.trans (e2.trans (e3.trans e4))).toLinearEquiv fun r y ↦ ?_
  have hs1' : e2 (e1 (r • y)) = W.topIso.inv (A.toOver.hom.app U r) • e2 (e1 y) :=
    A.toOver.hom.cohomologyOnPullbackι_higherDirectImageSectionsAddEquiv_symm_smul MA n hU r y
  rw [topIso_inv_app_eq_baseRing A hU r] at hs1'
  dsimp only [AddEquiv.trans_apply]; rw [hs1']
  let _ := Scheme.Modules.cohomologyOnModule (𝟙_ W.toScheme.Modules) n ⊤
  have hsm3 : e3 (baseRingToGlobalSections Γ(S, U) W.toScheme r • e2 (e1 y)) =
      baseRingToGlobalSections Γ(S, U) W.toScheme r • e3 (e2 (e1 y)) := by
    have hm := (Scheme.Modules.cohomologyOnMapLinear (Scheme.Modules.pullbackObjUnitIso W.ι).hom n ⊤).map_smul
      (baseRingToGlobalSections Γ(S, U) W.toScheme r) (e2 (e1 y))
    erw [Scheme.Modules.cohomologyOnMapLinear_apply, Scheme.Modules.cohomologyOnMapLinear_apply] at hm
    exact hm
  rw [hsm3]
  erw [← Scheme.Modules.base_smul_cohomologyOn (R := Γ(S, U)) (M := 𝟙_ W.toScheme.Modules)]
  have hsm4 := (Scheme.Modules.cohomologyOnTopBaseLinearEquiv
    (𝟙_ W.toScheme.Modules) Γ(S, U) n).map_smul r (e3 (e2 (e1 y)))
  erw [Scheme.Modules.cohomologyOnTopBaseLinearEquiv_apply,
    Scheme.Modules.cohomologyOnTopBaseLinearEquiv_apply] at hsm4
  exact hsm4

lemma higherDirectImageSectionsLinearEquiv_apply {S : Scheme.{0}} (A : AbelianScheme S) (n : ℕ)
    {U : S.Opens} (hU : IsAffineOpen U)
    (y : Γ((A.toOver.hom.higherDirectImage n).obj (SheafOfModules.unit A.toScheme.ringCatSheaf), U)) :
    let W := A.toOver.hom ⁻¹ᵁ U
    higherDirectImageSectionsLinearEquiv A n hU y =
      (cohomologyOnTopIso (𝟙_ W.toScheme.Modules) n).hom
        (cohomologyOnMap (Scheme.Modules.pullbackObjUnitIso W.ι).hom n ⊤
          (W.cohomologyOnPullbackι (SheafOfModules.unit A.toScheme.ringCatSheaf) n
            ((A.toOver.hom.higherDirectImageSectionsAddEquiv
              (SheafOfModules.unit A.toScheme.ringCatSheaf) n hU).symm y))) := rfl

end OverAffine

section Restriction

lemma higherDirectImageSectionsAddEquiv_res {X Y : Scheme.{0}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (M : X.Modules) [M.IsQuasicoherent] (n : ℕ)
    {V U : Y.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U) (hVU : V ≤ U)
    (y : Γ((f.higherDirectImage n).obj M, U)) :
    (f.higherDirectImageSectionsAddEquiv M n hV).symm
        (((f.higherDirectImage n).obj M).presheaf.map (homOfLE hVU).op y) =
      cohomologyOnRes M n (f.preimage_mono hVU) ((f.higherDirectImageSectionsAddEquiv M n hU).symm y) := by
  apply (f.higherDirectImageSectionsAddEquiv M n hV).injective; rw [AddEquiv.apply_symm_apply]
  obtain ⟨c, rfl⟩ := (f.higherDirectImageSectionsAddEquiv M n hU).surjective y
  rw [AddEquiv.symm_apply_apply, f.higherDirectImageSectionsAddEquiv_eq_presheafToSheaf M n hU c,
    f.higherDirectImageSectionsAddEquiv_eq_presheafToSheaf M n hV]
  have hnat1 := ConcreteCategory.congr_hom (((f.higherDirectImagePresheafToSheaf n).app M).naturality (homOfLE hVU).op)
    ((f.higherDirectImagePresheafToPresheafIso M n).inv.app (op U) c)
  have hnat2 := ConcreteCategory.congr_hom ((f.higherDirectImagePresheafToPresheafIso M n).inv.naturality (homOfLE hVU).op) c
  refine hnat1.symm.trans ?_
  change (((f.higherDirectImagePresheafToSheaf n).app M).app (op V)) _ = _
  congr 1; exact hnat2.symm

def preimageInclusion {S : Scheme.{0}} (A : AbelianScheme S) {V U : S.Opens} (hVU : V ≤ U) :
    (A.toOver.hom ⁻¹ᵁ V).toScheme ⟶ (A.toOver.hom ⁻¹ᵁ U).toScheme :=
  Scheme.Hom.resLE (𝟙 A.toScheme) (A.toOver.hom ⁻¹ᵁ U) (A.toOver.hom ⁻¹ᵁ V) (by simpa using A.toOver.hom.preimage_mono hVU)

lemma preimageInclusion_comp_ι {S : Scheme.{0}} (A : AbelianScheme S) {V U : S.Opens} (hVU : V ≤ U) :
    preimageInclusion A hVU ≫ (A.toOver.hom ⁻¹ᵁ U).ι = (A.toOver.hom ⁻¹ᵁ V).ι := by
  have h := Scheme.Hom.resLE_comp_ι (𝟙 A.toScheme) (by simpa using A.toOver.hom.preimage_mono hVU)
  erw [Category.comp_id] at h; exact h

lemma isOpenImmersion_resInclusion {S : Scheme.{0}} (A : AbelianScheme S) {V U : S.Opens} (hVU : V ≤ U) :
    IsOpenImmersion (preimageInclusion A hVU) :=
  let _ : IsOpenImmersion (preimageInclusion A hVU ≫ (A.toOver.hom ⁻¹ᵁ U).ι) := by
    rw [preimageInclusion_comp_ι]; infer_instance
  IsOpenImmersion.of_comp (preimageInclusion A hVU) (A.toOver.hom ⁻¹ᵁ U).ι

lemma isAffineHom_resInclusion {S : Scheme.{0}} (A : AbelianScheme S)
    {V U : S.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U) (hVU : V ≤ U) :
    IsAffineHom (preimageInclusion A hVU) := by
  let W := A.toOver.hom ⁻¹ᵁ U
  let W' := A.toOver.hom ⁻¹ᵁ V
  let j := preimageInclusion A hVU
  have : IsOpenImmersion j := isOpenImmersion_resInclusion A hVU
  have hj : j ≫ W.ι = W'.ι := preimageInclusion_comp_ι A hVU
  let jS : V.toScheme ⟶ U.toScheme := Scheme.Hom.resLE (𝟙 S) U V (by simpa using hVU)
  have hjS : jS ≫ U.ι = V.ι := by
    simpa only [Category.comp_id] using Scheme.Hom.resLE_comp_ι (𝟙 S) (by simpa using hVU)
  have hpi : j ≫ (A.toOver.hom ∣_ U) = (A.toOver.hom ∣_ V) ≫ jS := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, Category.assoc, hjS,
      morphismRestrict_ι, ← Category.assoc, hj]
  refine ⟨fun T hT ↦ ?_⟩
  have hT' : IsAffineOpen (T.ι ⁻¹ᵁ j.opensRange) := by
    have h_jS : IsOpenImmersion jS := by
      have : IsOpenImmersion (jS ≫ U.ι) := by rw [hjS]; infer_instance
      exact IsOpenImmersion.of_comp jS U.ι
    let V0 : U.toScheme.Opens := U.ι ⁻¹ᵁ V
    have hV0_range : V0 = jS.opensRange := by
      ext x; change x ∈ V0 ↔ x ∈ jS.opensRange; rw [@Scheme.Hom.mem_opensRange _ _ jS h_jS]; simp only [V0]
      constructor
      · intro hxV
        refine ⟨⟨x.1, hxV⟩, Subtype.ext ?_⟩
        have h1 := congrArg (fun φ : V.toScheme ⟶ S ↦ φ ⟨x.1, hxV⟩) hjS
        change U.ι (jS ⟨x.1, hxV⟩) = V.ι ⟨x.1, hxV⟩ at h1; exact h1
      · rintro ⟨y, rfl⟩
        have h1 := congrArg (fun φ : V.toScheme ⟶ S ↦ φ y) hjS
        change U.ι (jS y) = V.ι y at h1; change U.ι (jS y) ∈ V; rw [h1]; exact y.2
    have : IsAffine U.toScheme := hU; have : IsAffine V.toScheme := hV
    have hV0 : IsAffineOpen V0 := by
      rw [hV0_range, ← @Scheme.Hom.image_top_eq_opensRange _ _ jS h_jS]
      exact (@Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion _ _ jS h_jS).mpr (isAffineOpen_top V.toScheme)
    have hAffMap : IsAffineHom (T.ι ≫ (A.toOver.hom ∣_ U)) :=
      let _ : IsAffine T.toScheme := hT; isAffineHom_of_isAffine _
    have hpre_eq : T.ι ⁻¹ᵁ j.opensRange = (T.ι ≫ (A.toOver.hom ∣_ U)) ⁻¹ᵁ V0 := by
      ext x; simp only [Scheme.Hom.comp_preimage, SetLike.mem_coe]
      constructor
      · intro hx
        obtain ⟨y, hy⟩ := Scheme.Hom.mem_opensRange.mp hx
        have h1 := congrArg (fun φ : W.toScheme ⟶ S ↦ φ (T.ι x)) (morphismRestrict_ι A.toOver.hom U)
        have h2 := congrArg (fun φ : W'.toScheme ⟶ A.toScheme ↦ φ y) hj
        rw [Scheme.Hom.comp_apply, hy] at h2
        change U.ι ((A.toOver.hom ∣_ U) (T.ι x)) ∈ V; erw [h1]
        change A.toOver.hom (W.ι (T.ι x)) ∈ V; rw [h2]; exact y.2
      · intro hxV0
        have hxW' : W.ι (T.ι x) ∈ W' := by
          have h1 := congrArg (fun φ : W.toScheme ⟶ S ↦ φ (T.ι x)) (morphismRestrict_ι A.toOver.hom U)
          change U.ι ((A.toOver.hom ∣_ U) (T.ι x)) ∈ V at hxV0
          change A.toOver.hom (W.ι (T.ι x)) ∈ V; erw [← h1]; exact hxV0
        refine Scheme.Hom.mem_opensRange.mpr ⟨⟨W.ι (T.ι x), hxW'⟩, ?_⟩
        apply W.ι.isOpenEmbedding.injective
        exact (Scheme.Hom.comp_apply j W.ι _).symm.trans
          (congrArg (fun φ : W'.toScheme ⟶ A.toScheme ↦ φ ⟨W.ι (T.ι x), hxW'⟩) hj)
    rw [hpre_eq]; exact hV0.preimage (T.ι ≫ (A.toOver.hom ∣_ U))
  have him_eq : j ''ᵁ (j ⁻¹ᵁ T) = T.ι ''ᵁ (T.ι ⁻¹ᵁ j.opensRange) := by
    rw [j.image_preimage_eq_opensRange_inf, T.ι.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_comm]
  exact j.isAffineOpen_iff_of_isOpenImmersion.mp (him_eq ▸ T.ι.isAffineOpen_iff_of_isOpenImmersion.mpr hT')

/-- Restriction of sections of `R^n π_* 𝒪_A` between affine opens `V ≤ U` matches
`exposedCechPullbackHom Γ(S, U) j n` along `j : π⁻¹ V ↪ π⁻¹ U` under
`higherDirectImageSectionsLinearEquiv`. -/
theorem higherDirectImageSectionsLinearEquiv_res {S : Scheme.{0}} (A : AbelianScheme S) (n : ℕ)
    {V U : S.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U) (hVU : V ≤ U)
    (y : Γ((A.toOver.hom.higherDirectImage n).obj (SheafOfModules.unit A.toScheme.ringCatSheaf), U)) :
    let W := A.toOver.hom ⁻¹ᵁ U
    let W' := A.toOver.hom ⁻¹ᵁ V
    let j := preimageInclusion A hVU
    let _ : W.toScheme.Over (Spec (.of Γ(S, U))) := ⟨(A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom⟩
    let _ : W'.toScheme.Over (Spec (.of Γ(S, U))) := ⟨j ≫ (W.toScheme ↘ Spec (.of Γ(S, U)))⟩
    let _ : j.IsOver (Spec (.of Γ(S, U))) := ⟨rfl⟩
    let _ : CompactSpace W.toScheme := compactSpace_preimage_of_affine A hU
    let _ : CompactSpace W'.toScheme := compactSpace_preimage_of_affine A hV
    let _ : IsSeparated (W.toScheme ↘ Spec (.of Γ(S, U))) := isSeparated_preimage_of_affine A hU
    let _ : IsOpenImmersion j := isOpenImmersion_resInclusion A hVU
    let _ : IsSeparated (W'.toScheme ↘ Spec (.of Γ(S, U))) :=
      inferInstanceAs (IsSeparated (j ≫ (W.toScheme ↘ Spec (.of Γ(S, U)))))
    higherDirectImageSectionsLinearEquiv A n hV
        (((A.toOver.hom.higherDirectImage n).obj (SheafOfModules.unit A.toScheme.ringCatSheaf)).presheaf.map
          (homOfLE hVU).op y) =
      exposedCechPullbackHom Γ(S, U) j n (higherDirectImageSectionsLinearEquiv A n hU y) := by
  dsimp only
  let W := A.toOver.hom ⁻¹ᵁ U; let W' := A.toOver.hom ⁻¹ᵁ V; let j := preimageInclusion A hVU
  let _ : W.toScheme.Over (Spec (.of Γ(S, U))) := ⟨(A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom⟩
  let _ : W'.toScheme.Over (Spec (.of Γ(S, U))) := ⟨j ≫ (W.toScheme ↘ Spec (.of Γ(S, U)))⟩
  let _ : j.IsOver (Spec (.of Γ(S, U))) := ⟨rfl⟩
  have : CompactSpace (A.toOver.hom ⁻¹ᵁ U).toScheme := compactSpace_preimage_of_affine A hU
  have : CompactSpace (A.toOver.hom ⁻¹ᵁ V).toScheme := compactSpace_preimage_of_affine A hV
  have : IsSeparated (W.toScheme ↘ Spec (.of Γ(S, U))) := isSeparated_preimage_of_affine A hU
  have : IsOpenImmersion j := isOpenImmersion_resInclusion A hVU
  have : IsAffineHom j := isAffineHom_resInclusion A hV hU hVU
  have : IsSeparated (W'.toScheme ↘ Spec (.of Γ(S, U))) := inferInstanceAs (IsSeparated (j ≫ (W.toScheme ↘ Spec (.of Γ(S, U)))))
  rw [← openImmersion_cohomologyPullback_eq_exposedCechPullbackHom Γ(S, U) j n]
  let MA : A.toScheme.Modules := 𝟙_ A.toScheme.Modules
  let x₀ : cohomologyOn MA n W := (A.toOver.hom.higherDirectImageSectionsAddEquiv MA n hU).symm y
  have hj : j ≫ W.ι = W'.ι := preimageInclusion_comp_ι A hVU
  have hL : higherDirectImageSectionsLinearEquiv A n hV
        (((A.toOver.hom.higherDirectImage n).obj (SheafOfModules.unit A.toScheme.ringCatSheaf)).presheaf.map (homOfLE hVU).op y) =
      (cohomologyOnTopIso (𝟙_ W'.toScheme.Modules) n).hom (cohomologyOnMap (Scheme.Modules.pullbackObjUnitIso W'.ι).hom n ⊤
          (W'.cohomologyOnPullbackι MA n (cohomologyOnRes MA n (A.toOver.hom.preimage_mono hVU) x₀))) := by
    rw [higherDirectImageSectionsLinearEquiv_apply A n hV, higherDirectImageSectionsAddEquiv_res A.toOver.hom _ n hV hU hVU y]; rfl
  rw [hL]
  have hres1 : W'.cohomologyOnPullbackι MA n (cohomologyOnRes MA n (A.toOver.hom.preimage_mono hVU) x₀) =
      cohomologyOnRes _ n (W'.ι_preimage_self.ge.trans (W'.ι.preimage_mono (A.toOver.hom.preimage_mono hVU)))
        (W'.ι.cohomologyOnPullback MA n W x₀) := by
    have hrc := ConcreteCategory.congr_hom (Scheme.Hom.cohomologyOnRes_comp_cohomologyOnPullback W'.ι MA n
      (A.toOver.hom.preimage_mono hVU)) x₀
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hrc
    rw [Scheme.Opens.cohomologyOnPullbackι_apply, hrc, Scheme.Modules.cohomologyOnRes_comp_apply]
  have hcong : W'.ι.cohomologyOnPullback MA n W x₀ = cohomologyOnRes _ n (congrArg (· ⁻¹ᵁ W) hj).ge
      (cohomologyOnMap ((Scheme.Modules.pullbackCongr hj).hom.app MA) n (j ⁻¹ᵁ W.ι ⁻¹ᵁ W)
        ((j ≫ W.ι).cohomologyOnPullback MA n W x₀)) :=
    ConcreteCategory.congr_hom (Scheme.Hom.cohomologyOnPullback_congr hj MA n W).symm x₀
  have hcomp : (j ≫ W.ι).cohomologyOnPullback MA n W x₀ = cohomologyOnMap ((Scheme.Modules.pullbackComp j W.ι).hom.app MA) n
      (j ⁻¹ᵁ W.ι ⁻¹ᵁ W) (j.cohomologyOnPullback ((Scheme.Modules.pullback W.ι).obj MA) n (W.ι ⁻¹ᵁ W)
        (W.ι.cohomologyOnPullback MA n W x₀)) :=
    ConcreteCategory.congr_hom (Scheme.Hom.cohomologyOnPullback_comp j W.ι MA n W) x₀
  have htop : j.cohomologyOnPullback ((Scheme.Modules.pullback W.ι).obj MA) n ⊤ (W.cohomologyOnPullbackι MA n x₀) =
      cohomologyOnRes _ n (j.preimage_mono W.ι_preimage_self.ge) (j.cohomologyOnPullback
        ((Scheme.Modules.pullback W.ι).obj MA) n (W.ι ⁻¹ᵁ W) (W.ι.cohomologyOnPullback MA n W x₀)) := by
    rw [Scheme.Opens.cohomologyOnPullbackι_apply]
    exact ConcreteCategory.congr_hom (Scheme.Hom.cohomologyOnRes_comp_cohomologyOnPullback j _ n W.ι_preimage_self.ge) _
  have hjTop : cohomologyMap (Scheme.Modules.pullbackObjUnitIso j).hom n
        (j.cohomologyPullback (SheafOfModules.unit W.toScheme.ringCatSheaf) n (higherDirectImageSectionsLinearEquiv A n hU y)) =
      (cohomologyOnTopIso (𝟙_ W'.toScheme.Modules) n).hom (cohomologyOnMap
        ((Scheme.Modules.pullback j).map (Scheme.Modules.pullbackObjUnitIso W.ι).hom ≫ (Scheme.Modules.pullbackObjUnitIso j).hom) n ⊤
          (cohomologyOnRes _ n j.preimage_top.ge (j.cohomologyOnPullback ((Scheme.Modules.pullback W.ι).obj MA) n ⊤
            (W.cohomologyOnPullbackι MA n x₀)))) := by
    let αW := (Scheme.Modules.pullbackObjUnitIso W.ι).hom
    let q0 : cohomologyOn (𝟙_ W.toScheme.Modules) n ⊤ := cohomologyOnMap αW n ⊤ (W.cohomologyOnPullbackι MA n x₀)
    rw [higherDirectImageSectionsLinearEquiv_apply A n hU y]
    change cohomologyMap (Scheme.Modules.pullbackObjUnitIso j).hom n
        (j.cohomologyPullback (𝟙_ W.toScheme.Modules) n ((cohomologyOnTopIso (𝟙_ W.toScheme.Modules) n).hom q0)) = _
    rw [← Scheme.Hom.cohomologyOnTopIso_hom_cohomologyOnPullback]
    have hmap := Scheme.Modules.cohomologyOnTopIso_hom_cohomologyOnMap ((Scheme.Modules.pullback j).obj (𝟙_ W.toScheme.Modules))
      (Scheme.Modules.pullbackObjUnitIso j).hom n (j.cohomologyOnPullback (𝟙_ W.toScheme.Modules) n ⊤ q0)
    rw [Scheme.Modules.cohomologyFunctor_map] at hmap
    change _ = cohomologyMap (Scheme.Modules.pullbackObjUnitIso j).hom n
        ((cohomologyOnTopIso ((Scheme.Modules.pullback j).obj (𝟙_ W.toScheme.Modules)) n).hom
          (j.cohomologyOnPullback (𝟙_ W.toScheme.Modules) n ⊤ q0)) at hmap
    rw [← hmap]
    have hnat := ConcreteCategory.congr_hom (Scheme.Hom.cohomologyOnMap_comp_cohomologyOnPullback j αW n ⊤)
      (W.cohomologyOnPullbackι MA n x₀)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
    change _ = cohomologyOnMap ((Scheme.Modules.pullback j).map αW) n ⊤ _ at hnat
    have hid : cohomologyOnRes ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback W.ι).obj MA)) n j.preimage_top.ge
        (j.cohomologyOnPullback ((Scheme.Modules.pullback W.ι).obj MA) n ⊤ (W.cohomologyOnPullbackι MA n x₀)) =
        j.cohomologyOnPullback ((Scheme.Modules.pullback W.ι).obj MA) n ⊤ (W.cohomologyOnPullbackι MA n x₀) :=
      ConcreteCategory.congr_hom (Scheme.Modules.cohomologyOnRes_refl _ n ⊤) _
    congr 1; rw [hnat, hid, Scheme.Modules.cohomologyOnMap_comp]
    exact (ConcreteCategory.comp_apply (cohomologyOnMap ((Scheme.Modules.pullback j).map αW) n ⊤)
      (cohomologyOnMap (Scheme.Modules.pullbackObjUnitIso j).hom n ⊤) _).symm
  rw [hjTop]; congr 1
  have hunit_iso : (Scheme.Modules.pullbackComp j W.ι).hom.app MA ≫ (Scheme.Modules.pullbackCongr hj).hom.app MA ≫
      (Scheme.Modules.pullbackObjUnitIso W'.ι).hom =
      (Scheme.Modules.pullback j).map (Scheme.Modules.pullbackObjUnitIso W.ι).hom ≫ (Scheme.Modules.pullbackObjUnitIso j).hom := by
    have h1 := Scheme.Modules.pullbackObjUnitIso_congr hj
    have h2 := Scheme.Modules.pullbackObjUnitIso_comp j W.ι
    rw [← h1] at h2
    have h3 := congrArg ((Scheme.Modules.pullbackComp j W.ι).hom.app MA ≫ ·) h2
    rw [Iso.hom_inv_id_app_assoc] at h3; exact h3.symm
  let α₁ := (Scheme.Modules.pullbackComp j W.ι).hom.app MA
  let α₂ := (Scheme.Modules.pullbackCongr hj).hom.app MA
  let α₃ := (Scheme.Modules.pullbackObjUnitIso W'.ι).hom
  let β := (Scheme.Modules.pullback j).map (Scheme.Modules.pullbackObjUnitIso W.ι).hom ≫ (Scheme.Modules.pullbackObjUnitIso j).hom
  have hpush {M₁ M₂ : W'.toScheme.Modules} (α : M₁ ⟶ M₂) {U₁ U₂ : W'.toScheme.Opens} (h : U₁ ≤ U₂) (z : cohomologyOn M₁ n U₂) :
      cohomologyOnMap α n U₁ (cohomologyOnRes M₁ n h z) = cohomologyOnRes M₂ n h (cohomologyOnMap α n U₂ z) :=
    Scheme.Modules.cohomologyOnMap_cohomologyOnRes α n h z
  have hmap_c {M₁ M₂ M₃ : W'.toScheme.Modules} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) (U₁ : W'.toScheme.Opens) (z : cohomologyOn M₁ n U₁) :
      cohomologyOnMap g n U₁ (cohomologyOnMap f n U₁ z) = cohomologyOnMap (f ≫ g) n U₁ z :=
    (ConcreteCategory.congr_hom (Scheme.Modules.cohomologyOnMap_comp _ f g n U₁) z).symm
  let z₀ := j.cohomologyOnPullback ((Scheme.Modules.pullback W.ι).obj MA) n (W.ι ⁻¹ᵁ W) (W.ι.cohomologyOnPullback MA n W x₀)
  have hpre_eq : W'.ι ⁻¹ᵁ W = j ⁻¹ᵁ W.ι ⁻¹ᵁ W := by rw [← hj, Scheme.Hom.comp_preimage]
  have hcong' : W'.ι.cohomologyOnPullback MA n W x₀ = cohomologyOnRes _ n hpre_eq.le
      (cohomologyOnMap α₂ n (j ⁻¹ᵁ W.ι ⁻¹ᵁ W) (cohomologyOnMap α₁ n (j ⁻¹ᵁ W.ι ⁻¹ᵁ W) z₀)) := by
    rw [hcong, hcomp]; rfl
  calc cohomologyOnMap α₃ n ⊤ (W'.cohomologyOnPullbackι MA n (cohomologyOnRes MA n (A.toOver.hom.preimage_mono hVU) x₀))
      = cohomologyOnMap α₃ n ⊤ (cohomologyOnRes _ n _ (W'.ι.cohomologyOnPullback MA n W x₀)) := congrArg (cohomologyOnMap α₃ n ⊤) hres1
    _ = cohomologyOnRes _ n _ (cohomologyOnMap α₃ n _ (W'.ι.cohomologyOnPullback MA n W x₀)) := hpush α₃ _ _
    _ = cohomologyOnRes _ n _ (cohomologyOnMap α₃ n _ (cohomologyOnRes _ n hpre_eq.le
          (cohomologyOnMap α₂ n (j ⁻¹ᵁ W.ι ⁻¹ᵁ W) (cohomologyOnMap α₁ n (j ⁻¹ᵁ W.ι ⁻¹ᵁ W) z₀)))) :=
        congrArg (cohomologyOnRes _ n _ ∘ cohomologyOnMap α₃ n _) hcong'
    _ = cohomologyOnRes _ n _ (cohomologyOnRes _ n hpre_eq.le
          (cohomologyOnMap α₃ n (j ⁻¹ᵁ W.ι ⁻¹ᵁ W) (cohomologyOnMap α₂ n (j ⁻¹ᵁ W.ι ⁻¹ᵁ W) (cohomologyOnMap α₁ n (j ⁻¹ᵁ W.ι ⁻¹ᵁ W) z₀)))) :=
        congrArg (cohomologyOnRes _ n _) (hpush α₃ hpre_eq.le _)
    _ = cohomologyOnRes (𝟙_ W'.toScheme.Modules) n
          ((W'.ι_preimage_self.ge.trans (W'.ι.preimage_mono (A.toOver.hom.preimage_mono hVU))).trans hpre_eq.le)
          (cohomologyOnMap (α₁ ≫ α₂ ≫ α₃) n (j ⁻¹ᵁ W.ι ⁻¹ᵁ W) z₀) := by
        rw [Scheme.Modules.cohomologyOnRes_comp_apply,
          hmap_c α₂ α₃ (j ⁻¹ᵁ W.ι ⁻¹ᵁ W) _, hmap_c α₁ (α₂ ≫ α₃) (j ⁻¹ᵁ W.ι ⁻¹ᵁ W) z₀]
    _ = cohomologyOnRes (𝟙_ W'.toScheme.Modules) n
          ((W'.ι_preimage_self.ge.trans (W'.ι.preimage_mono (A.toOver.hom.preimage_mono hVU))).trans hpre_eq.le)
          (cohomologyOnMap β n (j ⁻¹ᵁ W.ι ⁻¹ᵁ W) z₀) :=
        congrArg (fun φ ↦ cohomologyOnRes (𝟙_ W'.toScheme.Modules) n _ (cohomologyOnMap φ n (j ⁻¹ᵁ W.ι ⁻¹ᵁ W) z₀)) hunit_iso
    _ = cohomologyOnRes (𝟙_ W'.toScheme.Modules) n (j.preimage_top.ge.trans (j.preimage_mono W.ι_preimage_self.ge))
          (cohomologyOnMap β n (j ⁻¹ᵁ W.ι ⁻¹ᵁ W) z₀) :=
        congrArg (fun h ↦ cohomologyOnRes (𝟙_ W'.toScheme.Modules) n h (cohomologyOnMap β n (j ⁻¹ᵁ W.ι ⁻¹ᵁ W) z₀))
          (Subsingleton.elim _ _)
    _ = cohomologyOnRes _ n j.preimage_top.ge (cohomologyOnRes _ n (j.preimage_mono W.ι_preimage_self.ge)
          (cohomologyOnMap β n (j ⁻¹ᵁ W.ι ⁻¹ᵁ W) z₀)) :=
        (Scheme.Modules.cohomologyOnRes_comp_apply _ n j.preimage_top.ge (j.preimage_mono W.ι_preimage_self.ge) _).symm
    _ = cohomologyOnRes _ n j.preimage_top.ge (cohomologyOnMap β n (j ⁻¹ᵁ ⊤)
          (cohomologyOnRes _ n (j.preimage_mono W.ι_preimage_self.ge) z₀)) :=
        congrArg (cohomologyOnRes _ n j.preimage_top.ge) (hpush β (j.preimage_mono W.ι_preimage_self.ge) z₀).symm
    _ = cohomologyOnMap β n ⊤ (cohomologyOnRes _ n j.preimage_top.ge
          (j.cohomologyOnPullback _ n ⊤ (W.cohomologyOnPullbackι MA n x₀))) :=
        (hpush β j.preimage_top.ge _).symm.trans
          (congrArg (cohomologyOnMap β n ⊤ ∘ cohomologyOnRes _ n j.preimage_top.ge) htop.symm)

end Restriction

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
