module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugMinCompact
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.Interface
public import Lib.HilbertModularForms.Geometry.Engine.MinCompactDataProps
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonGlobalSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexFunctionFieldEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedBirational
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Birational Clearing & Finiteness Helpers (`UnramifiedBirationalOpen`)

Provides scheme-level finiteness and fraction-field denominator clearing helpers
(`isFinite_nullMap_resLE`, `exists_clear_denom_W_loc`, `denseRange_C0_point_τ₀`,
`clear_denom_eval₂_bir`) used to construct `BirationalFiniteToAbelianData U c`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsLocalRing Limits NumberField
  NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section BirationalHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma app_injective_of_isDominant {A B : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B]
    (π : A ⟶ B) [IsDominant π] (U : B.Opens) [Nonempty U] [Nonempty (π ⁻¹ᵁ U : A.Opens)] :
    Function.Injective (π.app U).hom := by
  intro x y hxy
  apply B.germToFunctionField_injective U
  apply (dominantFunctionFieldMap π).hom.injective
  have hx : (dominantFunctionFieldMap π).hom ((B.germToFunctionField U).hom x) =
      (A.germToFunctionField (π ⁻¹ᵁ U)).hom ((π.app U).hom x) :=
    ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap π U) x
  have hy : (dominantFunctionFieldMap π).hom ((B.germToFunctionField U).hom y) =
      (A.germToFunctionField (π ⁻¹ᵁ U)).hom ((π.app U).hom y) :=
    ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap π U) y
  rw [hx, hy, hxy]

lemma isDominant_rmAugNullMapToC0 (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    IsDominant (rmAugNullMapToC0 (U.G.X c) (U.G.C0_aug c)) := by
  let X := U.G.X c; let C_aug := U.G.C_aug c; let C0 := U.G.C0_aug c
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let D := rmAugMinCompactData X C_aug
  have : AlgebraicGeometry.IsIntegral C_aug.scheme.left := isIntegral_rmAugLevelClosure X C_aug
  have : Nonempty (rmAugOpenAbelianLocus X C_aug) :=
    ⟨(rmAugOpenAbelianIso X C_aug).inv (X.ηU X.τ₀ (closedPoint ℂ))⟩
  have hdom_ι : IsDominant (rmAugOpenAbelianLocus X C_aug).ι := isDominant_of_isOpenImmersion _
  have hdom_π : IsDominant (rmAugProjNull C_aug).left := D.dominant_π
  have heq : (rmAugOpenAbelianIso X C_aug).inv ≫ (rmAugOpenAbelianLocus X C_aug).ι ≫
      (rmAugProjNull C_aug).left = rmAugNullMapToC0 X C0 := by
    have h_fac : (rmAugOpenAbelianIso X C_aug).inv ≫ (rmAugOpenAbelianLocus X C_aug).ι =
        rmAugGraphSection X C_aug := IsOpenImmersion.lift_fac _ _ _
    rw [← Category.assoc, h_fac, rmAugGraphSection_comp_projNull]
  have : IsDominant (rmAugOpenAbelianIso X C_aug).inv := inferInstance
  have hdom_comp : IsDominant ((rmAugOpenAbelianIso X C_aug).inv ≫
      (rmAugOpenAbelianLocus X C_aug).ι ≫ (rmAugProjNull C_aug).left) := inferInstance
  rwa [heq] at hdom_comp

lemma denseRange_C0_point_τ₀ (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    DenseRange ((U.G.C0_aug c).point (U.G.X c).τ₀).left := by
  let X := U.G.X c
  let C0 := U.G.C0_aug c
  have hdom_null := (isDominant_rmAugNullMapToC0 U c).denseRange
  have hη_dense : DenseRange (X.ηU X.τ₀) := by
    have h_rng : Set.range (X.ηU X.τ₀) = {(X.ηU X.τ₀) (closedPoint ℂ)} := by
      ext z; exact ⟨fun ⟨y, hy⟩ ↦ by rw [← hy, Subsingleton.elim y (closedPoint ℂ)]; rfl,
        fun hz ↦ ⟨closedPoint ℂ, hz.symm⟩⟩
    rw [denseRange_iff_closure_range, h_rng]
    simpa using X.τ₀_dense.closure_range
  rw [← rmAugNullMapToC0_comp_ηU X C0 X.τ₀, Scheme.Hom.comp_base, TopCat.coe_comp]
  exact hdom_null.comp hη_dense (rmAugNullMapToC0 X C0).continuous

private lemma isDominant_of_comp_ι {Y Z : Scheme.{0}} {V : Y.Opens} (f : Z ⟶ V.toScheme)
    (hd : IsDominant (f ≫ V.ι)) : IsDominant f := by
  refine ⟨fun x ↦ mem_closure_iff.mpr fun s hs hx ↦ ?_⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, ⟨z, hz⟩⟩ := mem_closure_iff.mp (hd.denseRange (V.ι x))
    (V.ι '' s) (V.ι.isOpenEmbedding.isOpenMap s hs) ⟨x, hx, rfl⟩
  exact ⟨y, hy, ⟨z, V.ι.isOpenEmbedding.injective hz⟩⟩

lemma denseRange_C0_mem_open {C0_sch : Scheme.{0}} {f : Spec (.of ℂ) ⟶ C0_sch}
    (hf : DenseRange f) {U : C0_sch.Opens} (hU : Nonempty U) :
    f (closedPoint ℂ) ∈ U := by
  obtain ⟨x, hx⟩ := hf.exists_mem_open U.isOpen ⟨hU.some.1, hU.some.2⟩
  rwa [Subsingleton.elim (closedPoint ℂ) x]

private lemma isIso_compl_resLE {S : Scheme.{0}} (V_compl V_loc : S.Opens)
    (hle : V_loc ≤ V_compl) :
    IsIso (V_compl.ι.resLE V_loc (V_compl.ι ⁻¹ᵁ V_loc) le_rfl) := by
  have : IsOpenImmersion (V_compl.ι.resLE V_loc (V_compl.ι ⁻¹ᵁ V_loc) le_rfl) := by
    rw [Scheme.Hom.resLE_eq_morphismRestrict]; infer_instance
  refine isIso_of_isOpenImmersion_of_opensRange_eq_top _ (TopologicalSpace.Opens.ext ?_)
  ext x
  refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨⟨x.1, hle x.2⟩, x.2⟩, ?_⟩⟩
  apply V_loc.ι.isOpenEmbedding.injective
  change (V_compl.ι.resLE V_loc (V_compl.ι ⁻¹ᵁ V_loc) le_rfl ≫ V_loc.ι) ⟨⟨x.1, hle x.2⟩, x.2⟩ =
    V_loc.ι x
  rw [Scheme.Hom.resLE_comp_ι]; rfl

lemma isFinite_nullMap_resLE (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) {V_loc : (U.G.C0_aug c).scheme.left.Opens}
    (hV_loc_aff : IsAffineOpen V_loc) (hV_loc_compl : V_loc ≤ rmAugCuspLocusCompl (U.G.C0_aug c)) :
    let X := U.G.X c
    let C0 := U.G.C0_aug c
    let W_loc_ab : X.U_ab.toScheme.Opens := rmAugNullMapToC0 X C0 ⁻¹ᵁ V_loc
    IsAffineOpen W_loc_ab ∧ IsFinite ((rmAugNullMapToC0 X C0).resLE V_loc W_loc_ab le_rfl) := by
  let X := U.G.X c; let C_aug := U.G.C_aug c; let C0 := U.G.C0_aug c; let hA3 := U.G.hA3 c
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let D := rmAugMinCompactData X C_aug; let V_compl : D.X_lo.left.Opens := rmAugCuspLocusCompl C0
  let V_loc_D : D.X_lo.left.Opens := V_loc
  let W_loc_ab : X.U_ab.toScheme.Opens := rmAugNullMapToC0 X C0 ⁻¹ᵁ V_loc_D
  let V_loc' : V_compl.toScheme.Opens := V_compl.ι ⁻¹ᵁ V_loc_D
  have h_eq : D.U = D.π.left ⁻¹ᵁ V_compl := D.U_eq_preimage_compl hA3
  let f_V : D.U.toScheme ⟶ V_compl.toScheme := D.π.left.resLE V_compl D.U h_eq.le
  have : IsFinite f_V := D.isFinite_resLE hA3
  let e_ab : D.U.toScheme ≅ X.U_ab.toScheme := rmAugOpenAbelianIso X C_aug
  have he_ab_comp : e_ab.hom ≫ rmAugNullMapToC0 X C0 = f_V ≫ V_compl.ι := by
    let e_ab' := rmAugOpenAbelianIso X C_aug
    have h_fac : e_ab'.inv ≫ (rmAugOpenAbelianLocus X C_aug).ι =
        rmAugGraphSection X C_aug := IsOpenImmersion.lift_fac _ _ _
    have h_eq1 : e_ab'.inv ≫ (rmAugOpenAbelianLocus X C_aug).ι ≫
        (rmAugProjNull C_aug).left = rmAugNullMapToC0 X C0 := by
      rw [← Category.assoc, h_fac, rmAugGraphSection_comp_projNull]
    let p_null : X.U_ab.toScheme ⟶ D.X_lo.left := rmAugNullMapToC0 X C0
    have h_eq2 : e_ab.inv ≫ D.U.ι ≫ D.π.left = p_null := h_eq1
    have h1 : e_ab.hom ≫ p_null = D.U.ι ≫ D.π.left := by
      rw [← h_eq2, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    exact h1.trans (Scheme.Hom.resLE_comp_ι D.π.left h_eq.le).symm
  have hV_loc'_iso : IsIso (V_compl.ι.resLE V_loc_D V_loc' le_rfl) :=
    isIso_compl_resLE V_compl V_loc_D hV_loc_compl
  have hV_loc'_aff : IsAffineOpen V_loc' := by
    have : IsAffine V_loc_D.toScheme := hV_loc_aff
    have : IsIso (V_compl.ι.resLE V_loc_D V_loc' le_rfl) := hV_loc'_iso
    exact isAffine_of_isAffineHom (V_compl.ι.resLE V_loc_D V_loc' le_rfl)
  have hW_pre_eq : f_V ⁻¹ᵁ V_loc' = e_ab.hom ⁻¹ᵁ W_loc_ab := by
    let p_null : X.U_ab.toScheme ⟶ D.X_lo.left := rmAugNullMapToC0 X C0
    have he' : e_ab.hom ≫ p_null = f_V ≫ V_compl.ι := he_ab_comp
    calc f_V ⁻¹ᵁ (V_compl.ι ⁻¹ᵁ V_loc_D)
        = (f_V ≫ V_compl.ι) ⁻¹ᵁ V_loc_D := (Scheme.Hom.comp_preimage _ _ _).symm
      _ = (e_ab.hom ≫ p_null) ⁻¹ᵁ V_loc_D := by rw [he']
      _ = e_ab.hom ⁻¹ᵁ W_loc_ab := rfl
  have hW_inv_eq : W_loc_ab = e_ab.inv ⁻¹ᵁ (f_V ⁻¹ᵁ V_loc') := by
    rw [hW_pre_eq, ← Scheme.Hom.comp_preimage, Iso.inv_hom_id]; rfl
  have hW_loc_ab_aff : IsAffineOpen W_loc_ab := by
    rw [hW_inv_eq]
    have : IsAffineHom f_V := inferInstance
    exact (hV_loc'_aff.preimage f_V).preimage e_ab.inv
  have : IsFinite (f_V.resLE V_loc' (f_V ⁻¹ᵁ V_loc') le_rfl) := by
    rw [Scheme.Hom.resLE_eq_morphismRestrict f_V]
    infer_instance
  have hres_eq :
      (rmAugNullMapToC0 X C0).resLE V_loc W_loc_ab le_rfl =
        (e_ab.inv.resLE (f_V ⁻¹ᵁ V_loc') W_loc_ab hW_inv_eq.le) ≫
          (f_V.resLE V_loc' (f_V ⁻¹ᵁ V_loc') le_rfl) ≫
          (V_compl.ι.resLE V_loc_D V_loc' le_rfl) := by
    apply (cancel_mono V_loc.ι).mp
    rw [Scheme.Hom.resLE_comp_ι]
    change _ = ((e_ab.inv.resLE (f_V ⁻¹ᵁ V_loc') W_loc_ab hW_inv_eq.le) ≫
      (f_V.resLE V_loc' (f_V ⁻¹ᵁ V_loc') le_rfl) ≫
      (V_compl.ι.resLE V_loc_D V_loc' le_rfl)) ≫ V_loc_D.ι
    rw [Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι,
      ← Category.assoc (f_V.resLE V_loc' (f_V ⁻¹ᵁ V_loc') le_rfl), Scheme.Hom.resLE_comp_ι,
      ← Category.assoc (e_ab.inv.resLE (f_V ⁻¹ᵁ V_loc') W_loc_ab hW_inv_eq.le),
      ← Category.assoc (e_ab.inv.resLE (f_V ⁻¹ᵁ V_loc') W_loc_ab hW_inv_eq.le),
      Scheme.Hom.resLE_comp_ι]
    have h_mid : e_ab.inv ≫ f_V ≫ V_compl.ι = rmAugNullMapToC0 X C0 := by
      let p_null : X.U_ab.toScheme ⟶ D.X_lo.left := rmAugNullMapToC0 X C0
      have he' : e_ab.hom ≫ p_null = f_V ≫ V_compl.ι := he_ab_comp
      change e_ab.inv ≫ f_V ≫ V_compl.ι = p_null
      rw [← he', ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    change W_loc_ab.ι ≫ rmAugNullMapToC0 X C0 =
      W_loc_ab.ι ≫ e_ab.inv ≫ f_V ≫ V_compl.ι
    rw [h_mid]; rfl
  have : IsIso (V_compl.ι.resLE V_loc_D V_loc' le_rfl) := hV_loc'_iso
  have : IsIso (e_ab.inv.resLE (f_V ⁻¹ᵁ V_loc') W_loc_ab hW_inv_eq.le) := by
    refine ⟨⟨e_ab.hom.resLE W_loc_ab (f_V ⁻¹ᵁ V_loc') hW_pre_eq.le, ?_, ?_⟩⟩
    · apply (cancel_mono W_loc_ab.ι).mp
      rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
        Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    · apply (cancel_mono (f_V ⁻¹ᵁ V_loc').ι).mp
      rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
        Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  have hfin1 : IsFinite (e_ab.inv.resLE (f_V ⁻¹ᵁ V_loc') W_loc_ab hW_inv_eq.le) := inferInstance
  have hfin2 : IsFinite (f_V.resLE V_loc' (f_V ⁻¹ᵁ V_loc') le_rfl) := inferInstance
  have hfin3 : IsFinite (V_compl.ι.resLE V_loc_D V_loc' le_rfl) := inferInstance
  refine ⟨hW_loc_ab_aff, hres_eq ▸ MorphismProperty.comp_mem @IsFinite _ _ hfin1
    (MorphismProperty.comp_mem @IsFinite _ _ hfin2 hfin3)⟩

lemma exists_clear_denom_W_loc (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) {V_loc : (U.G.C0_aug c).scheme.left.Opens}
    (hV_loc_aff : IsAffineOpen V_loc) (hV_loc_compl : V_loc ≤ rmAugCuspLocusCompl (U.G.C0_aug c))
    (hW_ne : Nonempty (rmAugNullMapToC0 (U.G.X c) (U.G.C0_aug c) ⁻¹ᵁ V_loc)) :
    let X := U.G.X c
    let C_aug := U.G.C_aug c
    let C0 := U.G.C0_aug c
    let W_loc_ab := rmAugNullMapToC0 X C0 ⁻¹ᵁ V_loc
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
    let p_aug := finiteToAbelianOfRmMinCompactAug X C_aug (U.G.hA3 c)
    Function.Injective (p_aug.app W_loc_ab).hom ∧
      ∃ d_W : Γ(X.U_ab.toScheme, W_loc_ab), d_W ≠ 0 ∧
        ∀ y : Γ((augMinCompactOpen X C_aug).toScheme, p_aug ⁻¹ᵁ W_loc_ab),
          ∃ r : Γ(X.U_ab.toScheme, W_loc_ab), (p_aug.app W_loc_ab).hom d_W * y =
            (p_aug.app W_loc_ab).hom r := by
  let X := U.G.X c; let C_aug := U.G.C_aug c; let C0 := U.G.C0_aug c; let hA3 := U.G.hA3 c
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let D := rmAugMinCompactData X C_aug; let aug_open := augMinCompactOpen X C_aug
  let p_aug := finiteToAbelianOfRmMinCompactAug X C_aug hA3
  let W_loc_ab := rmAugNullMapToC0 X C0 ⁻¹ᵁ V_loc
  have hW_aff : IsAffineOpen W_loc_ab := (isFinite_nullMap_resLE U c hV_loc_aff hV_loc_compl).1
  have : AlgebraicGeometry.IsIntegral X.U_ab.toScheme := isIntegral_rmUab U c
  have : AlgebraicGeometry.IsIntegral aug_open.toScheme := isIntegral_augMinCompactOpen U c
  have : AlgebraicGeometry.IsIntegral C_aug.scheme.left := isIntegral_rmAugLevelClosure X C_aug
  have : IsFinite p_aug := isFinite_finiteToAbelianOfRmMinCompactAug X C_aug hA3
  have : IsDomain Γ(X.U_ab.toScheme, W_loc_ab) :=
    W_loc_ab.topIso.symm.commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  let K_field := D.X_up.left.functionField
  let η_C := D.X_up.left.fromSpecStalk (genericPoint D.X_up.left)
  let hA3_D : D.BadReductionCusp := hA3
  let V_compl : D.X_lo.left.Opens := rmAugCuspLocusCompl C0
  let f_V' := D.π.left.resLE D.C_finCompl D.U (D.U_eq_preimage_compl hA3_D).le
  have hlands_norm : ∀ x, D.genMap.toNormalization x ∈ aug_open := fun x ↦ by
    change (D.genMap.toNormalization ≫ D.genMap.fromNormalization) x ∈ V_compl
    rw [Scheme.Hom.toNormalization_fromNormalization, D.genMap_eq_genU hA3_D]
    exact (f_V' (D.genU x)).2
  let g_norm : Spec (.of K_field) ⟶ aug_open.toScheme :=
    IsOpenImmersion.lift aug_open.ι D.genMap.toNormalization
      (by rintro _ ⟨x, rfl⟩; exact ⟨⟨D.genMap.toNormalization x, hlands_norm x⟩, rfl⟩)
  have hg_fac : g_norm ≫ aug_open.ι = D.genMap.toNormalization := IsOpenImmersion.lift_fac _ _ _
  have hg_dom : IsDominant g_norm := by
    have : IsProper C_aug.scheme.hom := isProper_rmAugLevelClosure C_aug
    have : IsLocallyNoetherian C_aug.scheme.left :=
      LocallyOfFiniteType.isLocallyNoetherian C_aug.scheme.hom
    have hd0 : IsDominant D.genMap.toNormalization := inferInstance
    exact isDominant_of_comp_ι g_norm (hg_fac ▸ hd0)
  let e_ab : D.U.toScheme ≅ X.U_ab.toScheme := rmAugOpenAbelianIso X C_aug
  have hg_U : (g_norm : Spec (.of K_field) ⟶ (D.toLo ⁻¹ᵁ D.C_finCompl).toScheme) ≫
      D.finiteToU hA3_D = D.genU :=
    (D.finiteToU_spec hA3_D).2.2.2 _ hg_fac
  have hg_p : g_norm ≫ p_aug = D.genU ≫ e_ab.hom := by
    change ((g_norm : Spec (.of K_field) ⟶ (D.toLo ⁻¹ᵁ D.C_finCompl).toScheme) ≫
      D.finiteToU hA3_D) ≫ e_ab.hom = D.genU ≫ e_ab.hom
    rw [hg_U]
  let W_D : D.U.toScheme.Opens := e_ab.hom ⁻¹ᵁ W_loc_ab
  let W_C : D.X_up.left.Opens := D.U.ι ''ᵁ W_D
  have : IsOpenImmersion D.U.ι := inferInstance
  have hW_D_aff : IsAffineOpen W_D := hW_aff.preimage e_ab.hom
  have hW_C_aff : IsAffineOpen W_C := hW_D_aff.image_of_isOpenImmersion D.U.ι
  have hW_C_ne : Nonempty W_C :=
    let ⟨w, hw⟩ := hW_ne
    ⟨⟨D.U.ι (e_ab.inv w), ⟨e_ab.inv w, by
      change e_ab.hom (e_ab.inv w) ∈ W_loc_ab
      rw [← Scheme.Hom.comp_apply, e_ab.inv_hom_id]; exact hw, rfl⟩⟩⟩
  have hη_mem : η_C (closedPoint K_field) ∈ W_C := by
    have hgen : η_C (closedPoint K_field) = genericPoint D.X_up.left := by
      change D.X_up.left.fromSpecStalk (genericPoint _) (closedPoint _) = _; simp
    rw [hgen]; exact TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W_C
  have hW_D_eq : D.U.ι ⁻¹ᵁ W_C = W_D := by
    ext x; exact ⟨fun ⟨y, hy, hyx⟩ ↦ (D.U.ι.isOpenEmbedding.injective hyx) ▸ hy,
      fun hx ↦ ⟨x, hx, rfl⟩⟩
  have h_top_η : ⊤ = η_C ⁻¹ᵁ W_C :=
    (eq_top_iff.mpr fun x _ ↦ (Subsingleton.elim x (closedPoint K_field)).symm ▸ hη_mem).symm
  have h_top_p : ⊤ = g_norm ⁻¹ᵁ (p_aug ⁻¹ᵁ W_loc_ab) := by
    rw [← Scheme.Hom.comp_preimage, hg_p, Scheme.Hom.comp_preimage,
      show e_ab.hom ⁻¹ᵁ W_loc_ab = W_D from rfl, ← hW_D_eq,
      ← Scheme.Hom.comp_preimage, D.genU_comp_ι, ← h_top_η]
  have : Nonempty (p_aug ⁻¹ᵁ W_loc_ab : aug_open.toScheme.Opens) :=
    ⟨⟨g_norm (closedPoint K_field), by change closedPoint K_field ∈ g_norm ⁻¹ᵁ (p_aug ⁻¹ᵁ W_loc_ab); rw [← h_top_p]; trivial⟩⟩
  have : IsDomain Γ(aug_open.toScheme, p_aug ⁻¹ᵁ W_loc_ab) :=
    (p_aug ⁻¹ᵁ W_loc_ab).topIso.symm.commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  have hη_dom : IsDominant η_C := by
    rw [isDominant_iff, denseRange_iff_closure_range]
    have hclo : closure (Set.range η_C) = closure {genericPoint D.X_up.left} := by
      congr 1; ext z
      have hpt : η_C (closedPoint K_field) = genericPoint D.X_up.left := by
        change D.X_up.left.fromSpecStalk (genericPoint _) (closedPoint _) = _; simp
      exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, Subsingleton.elim x (closedPoint K_field), hpt]; rfl,
        fun hz ↦ ⟨closedPoint K_field, hz.symm ▸ hpt⟩⟩
    rw [hclo, genericPoint_spec D.X_up.left]
  have hgenU_dom' : IsDominant D.genU :=
    isDominant_of_comp_ι D.genU (by rw [D.genU_comp_ι]; exact hη_dom)
  have hgenU_dom : IsDominant (D.genU ≫ e_ab.hom) :=
    ⟨e_ab.hom.homeomorph.surjective.denseRange.comp hgenU_dom'.denseRange e_ab.hom.continuous⟩
  have : IsDominant (g_norm ≫ p_aug) := by rw [hg_p]; exact hgenU_dom
  have : IsDominant p_aug := IsDominant.of_comp g_norm p_aug
  have hp_inj : Function.Injective (p_aug.app W_loc_ab).hom :=
    app_injective_of_isDominant p_aug W_loc_ab
  let e_spec : Γ(Spec (.of K_field), g_norm ⁻¹ᵁ (p_aug ⁻¹ᵁ W_loc_ab)) ≃+* K_field :=
    ((Spec (.of K_field)).presheaf.mapIso (eqToIso h_top_p).op ≪≫
      Scheme.ΓSpecIso (.of K_field)).commRingCatIsoToRingEquiv
  let sK : Γ(aug_open.toScheme, p_aug ⁻¹ᵁ W_loc_ab) →+* K_field :=
    e_spec.toRingHom.comp (g_norm.app (p_aug ⁻¹ᵁ W_loc_ab)).hom
  have hsK_inj : Function.Injective sK :=
    e_spec.injective.comp (app_injective_of_isDominant g_norm (p_aug ⁻¹ᵁ W_loc_ab))
  let : Algebra Γ(D.X_up.left, W_C) Γ(Spec (.of K_field), η_C ⁻¹ᵁ W_C) :=
    (η_C.app W_C).hom.toAlgebra
  have hfrac_η : IsFractionRing Γ(D.X_up.left, W_C) Γ(Spec (.of K_field), η_C ⁻¹ᵁ W_C) :=
    TauCeti.AlgebraicGeometry.Scheme.isFractionRing_app_fromSpecStalk_genericPoint hW_C_aff
  let e_η_top : Γ(Spec (.of K_field), η_C ⁻¹ᵁ W_C) ≃+* K_field :=
    ((Spec (.of K_field)).presheaf.mapIso (eqToIso h_top_η).op ≪≫
      Scheme.ΓSpecIso (.of K_field)).commRingCatIsoToRingEquiv
  let : Algebra Γ(D.X_up.left, W_C) K_field :=
    (e_η_top.toRingHom.comp (η_C.app W_C).hom).toAlgebra
  have hfrac_C : IsFractionRing Γ(D.X_up.left, W_C) K_field :=
    IsLocalization.isLocalization_of_algEquiv _
      ({ toRingEquiv := e_η_top, commutes' := fun _ ↦ rfl } :
        Γ(Spec (.of K_field), η_C ⁻¹ᵁ W_C) ≃ₐ[Γ(D.X_up.left, W_C)] K_field)
  have : IsIso (e_ab.hom.app W_loc_ab) :=
    Scheme.Hom.isIso_app e_ab.hom W_loc_ab (by simp [Scheme.Hom.opensRange_of_isIso])
  let e_left : Γ(X.U_ab.toScheme, W_loc_ab) ≃+* Γ(D.X_up.left, W_C) :=
    (asIso (e_ab.hom.app W_loc_ab) ≪≫ (D.U.ι.appIso W_D).symm).commRingCatIsoToRingEquiv
  let : Algebra Γ(X.U_ab.toScheme, W_loc_ab) K_field := (sK.comp (p_aug.app W_loc_ab).hom).toAlgebra
  have hfrac_W : IsFractionRing Γ(X.U_ab.toScheme, W_loc_ab) K_field := by
    refine IsFractionRing.of_ringEquiv_left e_left fun x ↦ ?_
    change sK ((p_aug.app W_loc_ab).hom x) = e_η_top ((η_C.app W_C).hom (e_left x))
    have hcomp_gp := Scheme.Hom.congr_app hg_p W_loc_ab
    have hcomp_de := Scheme.Hom.congr_app D.genU_comp_ι W_C
    have hD_app : (D.U.ι.appIso W_D).hom =
        D.U.ι.app W_C ≫ D.U.toScheme.presheaf.map (eqToHom hW_D_eq.symm).op :=
      Scheme.Hom.appIso_hom _ _
    let h_de : D.genU ⁻¹ᵁ W_D = η_C ⁻¹ᵁ W_C := by
      rw [← hW_D_eq, ← Scheme.Hom.comp_preimage, D.genU_comp_ι]
    have h_op : ∀ {U₁ U₂ U₃ : (Spec (.of K_field)).Opensᵒᵖ} (f : U₁ ⟶ U₂) (g : U₂ ⟶ U₃)
        (h : U₁ ⟶ U₃), (Spec (.of K_field)).presheaf.map f ≫
          (Spec (.of K_field)).presheaf.map g = (Spec (.of K_field)).presheaf.map h :=
      fun f g h ↦ by rw [← CategoryTheory.Functor.map_comp, Subsingleton.elim (f ≫ g) h]
    have h2 : (D.U.ι.appIso W_D).hom ≫ D.genU.app W_D =
        η_C.app W_C ≫ (Spec (.of K_field)).presheaf.map (eqToHom h_de).op := by
      rw [hD_app, Category.assoc, D.genU.naturality, ← Category.assoc, ← Scheme.Hom.comp_app,
        hcomp_de]
      change (η_C.app W_C ≫ (Spec (.of K_field)).presheaf.map _) ≫
          (Spec (.of K_field)).presheaf.map _ = _
      rw [Category.assoc]; exact congrArg (η_C.app W_C ≫ ·) (h_op _ _ _)
    have h_eq2 : (e_ab.hom.app W_loc_ab).hom x = (D.U.ι.appIso W_D).hom.hom (e_left x) := by
      change (e_ab.hom.app W_loc_ab).hom x =
        ((e_ab.hom.app W_loc_ab ≫ (D.U.ι.appIso W_D).inv) ≫ (D.U.ι.appIso W_D).hom).hom x
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hpre_de_gp : g_norm ⁻¹ᵁ (p_aug ⁻¹ᵁ W_loc_ab) = D.genU ⁻¹ᵁ W_D := by
      rw [← Scheme.Hom.comp_preimage, hg_p, Scheme.Hom.comp_preimage]
    have h_lhs : (p_aug.app W_loc_ab ≫ g_norm.app (p_aug ⁻¹ᵁ W_loc_ab) ≫
        (Spec (.of K_field)).presheaf.map (eqToIso h_top_p).op.hom ≫
        (Scheme.ΓSpecIso (.of K_field)).hom).hom x =
        ((D.U.ι.appIso W_D).hom ≫ D.genU.app W_D ≫
          ((Spec (.of K_field)).presheaf.map (eqToHom hpre_de_gp).op ≫
            (Spec (.of K_field)).presheaf.map (eqToIso h_top_p).op.hom) ≫
          (Scheme.ΓSpecIso (.of K_field)).hom).hom (e_left x) := by
      rw [← Category.assoc (p_aug.app W_loc_ab), ← Scheme.Hom.comp_app, hcomp_gp,
        Scheme.Hom.comp_app]
      change (((Spec (.of K_field)).presheaf.map (eqToHom _).op ≫
        (Spec (.of K_field)).presheaf.map (eqToIso h_top_p).op.hom) ≫
        (Scheme.ΓSpecIso (.of K_field)).hom).hom
          ((D.genU.app W_D).hom ((e_ab.hom.app W_loc_ab).hom x)) = _
      rw [h_eq2]; rfl
    change (p_aug.app W_loc_ab ≫ g_norm.app (p_aug ⁻¹ᵁ W_loc_ab) ≫
      (Spec (.of K_field)).presheaf.map (eqToIso h_top_p).op.hom ≫
      (Scheme.ΓSpecIso (.of K_field)).hom).hom x =
      (η_C.app W_C ≫ (Spec (.of K_field)).presheaf.map (eqToIso h_top_η).op.hom ≫
        (Scheme.ΓSpecIso (.of K_field)).hom).hom (e_left x)
    have h_maps : (Spec (.of K_field)).presheaf.map (eqToHom h_de).op ≫
        (Spec (.of K_field)).presheaf.map (eqToHom hpre_de_gp).op ≫
          (Spec (.of K_field)).presheaf.map (eqToIso h_top_p).op.hom ≫
          (Scheme.ΓSpecIso (.of K_field)).hom =
        (Spec (.of K_field)).presheaf.map (eqToIso h_top_η).op.hom ≫
          (Scheme.ΓSpecIso (.of K_field)).hom := by
      rw [← Category.assoc ((Spec (.of K_field)).presheaf.map (eqToHom hpre_de_gp).op),
        h_op (eqToHom hpre_de_gp).op (eqToIso h_top_p).op.hom
          (eqToHom (by rw [hpre_de_gp] : op (D.genU ⁻¹ᵁ W_D) = op (g_norm ⁻¹ᵁ (p_aug ⁻¹ᵁ W_loc_ab))) ≫
            (eqToIso h_top_p).op.hom),
        ← Category.assoc ((Spec (.of K_field)).presheaf.map (eqToHom h_de).op),
        h_op _ _ (eqToIso h_top_η).op.hom]
    rw [h_lhs, ← Category.assoc ((D.U.ι.appIso W_D).hom), h2]
    simp only [Category.assoc, h_maps]
  refine ⟨hp_inj, exists_clear_denom_of_finite (p_aug.app W_loc_ab).hom
    (p_aug.finite_app W_loc_ab hW_aff) sK hsK_inj rfl⟩

end BirationalHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
