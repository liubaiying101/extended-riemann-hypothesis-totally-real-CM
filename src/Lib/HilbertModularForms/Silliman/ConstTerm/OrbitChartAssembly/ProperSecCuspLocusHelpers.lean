module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.ProperChartTransfer
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.ProperChartAugIdeal
import Mathlib.Tactic.HaveI

/-!
# Abstract Section Compatibility Along `FormalCuspChartData.ofProperFiniteFibre`

Proves `ofProperFiniteFibre_section_comp` over free schemes `Y Z : Scheme.{0}`,
splitting `ofFiniteCover`, `restrictToOpen`, and `restrictBasicOpen` into small
abstract lemmas so downstream concrete instantiations never unfold scheme towers.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly

section ProperSecCuspLocusAux

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

theorem specMap_fromSpec_eq {X Y : Scheme.{0}} (f : X ⟶ Y) {U : Y.Opens}
    {V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h_eq : f ⁻¹ᵁ U = V)
    (g : Γ(Y, U) →+* Γ(X, V)) (hg : HEq g (f.app U).hom) :
    Spec.map (CommRingCat.ofHom g) ≫ hU.fromSpec = hV.fromSpec ≫ f := by
  subst h_eq; rw [eq_of_heq hg]
  change Spec.map (f.app U) ≫ hU.fromSpec = hV.fromSpec ≫ f
  simpa only [Scheme.Hom.appLE_eq_app] using hU.SpecMap_appLE_fromSpec f hV le_rfl

theorem ofFiniteCover_section_comp [CharZero O]
    {Y Z : Scheme.{0}} [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]
    [AlgebraicGeometry.IsIntegral Y]
    {toYBase : Y ⟶ Spec (.of O)} {toZBase : Z ⟶ Spec (.of O)}
    (D_Z : FormalCuspChartData (F := F) O toZBase)
    (hdim_Z : ringKrullDim (Z.presheaf.stalk D_Z.c) ≤ ringKrullDim D_Z.T)
    (hnorm_Y : IsNormalScheme Y) (hGR_Y : ∀ y : Y, IsGRing (Y.presheaf.stalk y))
    (toZ : Y ⟶ Z) [IsFinite toZ] (htoZ_over : toZ ≫ toZBase = toYBase)
    (hW_ne : Nonempty (toZ ⁻¹ᵁ D_Z.W : Y.Opens))
    {L' : Submodule ℤ F} {M_hi' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL' : L' ≤ ((M_hi' : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U' : Subgroup (𝓞 F)ˣ} {hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL' : ∀ u ∈ U', ∀ ν ∈ L', ((u : (𝓞 F)ˣ) : F) * ν ∈ L'} [U'.FiniteIndex]
    (ι_T : D_Z.T →+* FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O)
    (hι_inj : Function.Injective ι_T) (hι_int : ι_T.IsIntegral)
    (hι_const : ∀ o : O,
      ι_T (FormalRingQ0Lat.constHom O o) = FormalRingQ0Lat.constHom O o)
    (qExpK :
      letI : IsDomain (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O) := isDomain_formalRingQ0Lat
      Y.functionField →+* FractionRing (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O))
    (hqExpK : ∀ b : Γ(Z, D_Z.W),
      letI : IsDomain (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O) := isDomain_formalRingQ0Lat
      qExpK (Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W) (toZ.app D_Z.W b)) =
        algebraMap _ _ (ι_T (D_Z.φ b)))
    (hev_const : ∀ x, FormalRingQ0Lat.constCoeffHom O (ι_T x) =
      FormalRingQ0Lat.constCoeffHom O x) :
    (FormalCuspChartData.ofFiniteCover D_Z hdim_Z hnorm_Y hGR_Y toZ htoZ_over hW_ne
        ι_T hι_inj hι_int hι_const qExpK hqExpK).section_ ≫ toZ =
      D_Z.section_ := by
  have : IsDomain (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O) := isDomain_formalRingQ0Lat
  have : IsIntegrallyClosed (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O) :=
    isIntegrallyClosed_formalRingQ0Lat_of_dvr
  let D_pre := FormalCuspChartData.ofFiniteCover D_Z hdim_Z hnorm_Y hGR_Y toZ htoZ_over hW_ne
    ι_T hι_inj hι_int hι_const qExpK hqExpK
  let f1 : Γ(Z, D_Z.W) →+* Γ(Y, D_pre.W) := (toZ.app D_Z.W).hom
  have hev : D_pre.evalHom.comp f1 = D_Z.evalHom :=
    RingHom.ext fun b ↦ by
      change FormalRingQ0Lat.constCoeffHom O (D_pre.φ (toZ.app D_Z.W b)) =
        FormalRingQ0Lat.constCoeffHom O (D_Z.φ b)
      rw [show D_pre.φ (toZ.app D_Z.W b) = ι_T (D_Z.φ b) from
        finiteCoverSectionHom_comp toZ D_Z.hW hW_ne (ι_T.comp D_Z.φ) qExpK hqExpK b]
      exact hev_const (D_Z.φ b)
  have hW' : Spec.map (CommRingCat.ofHom f1) ≫ D_Z.hW.fromSpec = D_pre.hW.fromSpec ≫ toZ :=
    specMap_fromSpec_eq toZ D_Z.hW D_pre.hW rfl f1 HEq.rfl
  dsimp only [FormalCuspChartData.section_]
  rw [Category.assoc, ← hW', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hev]

theorem restrictToOpen_section_comp {Z : Scheme.{0}} {toZBase : Z ⟶ Spec (.of O)}
    (D_s : FormalCuspChartData (F := F) O toZBase) (V : Z.Opens) (hs_le : D_s.W ≤ V) :
    (D_s.restrictToOpen V hs_le).section_ ≫ V.ι = D_s.section_ := by
  let D_V := D_s.restrictToOpen V hs_le
  have himg : V.ι ''ᵁ (V.ι ⁻¹ᵁ D_s.W) = D_s.W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, V.opensRange_ι]
    exact inf_of_le_right hs_le
  let isoΓ := Z.presheaf.mapIso (eqToIso himg).op ≪≫ V.ι.appIso (V.ι ⁻¹ᵁ D_s.W)
  have hiso_hom : isoΓ.hom = V.ι.app D_s.W := by
    dsimp only [isoΓ, Iso.trans_hom, Functor.mapIso_hom]
    rw [Scheme.Hom.appIso_hom]
    change Z.presheaf.map (eqToHom himg).op ≫ V.ι.appLE (V.ι ''ᵁ (V.ι ⁻¹ᵁ D_s.W)) (V.ι ⁻¹ᵁ D_s.W) _ =
      V.ι.app D_s.W
    rw [Scheme.Hom.appLE, ← Category.assoc, V.ι.naturality (eqToHom himg).op, Category.assoc,
      ← V.toScheme.presheaf.map_comp, ← op_comp,
      Subsingleton.elim (homOfLE (V.ι.preimage_image_eq _).ge ≫ _) (𝟙 _),
      op_id, V.toScheme.presheaf.map_id, Category.comp_id]
  have : IsIso (V.ι.app D_s.W) := by rw [← hiso_hom]; infer_instance
  let f2 : Γ(Z, D_s.W) →+* Γ(V.toScheme, D_V.W) := (V.ι.app D_s.W).hom
  have hev : D_V.evalHom.comp f2 = D_s.evalHom := RingHom.ext fun a ↦ by
    change FormalRingQ0Lat.constCoeffHom O (D_s.φ ((V.ι.app D_s.W ≫ inv (V.ι.app D_s.W)) a)) = _
    rw [IsIso.hom_inv_id, ConcreteCategory.id_apply]; rfl
  have hW' : Spec.map (CommRingCat.ofHom f2) ≫ D_s.hW.fromSpec = D_V.hW.fromSpec ≫ V.ι :=
    specMap_fromSpec_eq V.ι D_s.hW D_V.hW rfl f2 HEq.rfl
  dsimp only [FormalCuspChartData.section_]
  rw [Category.assoc, ← hW', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hev]

theorem restrictBasicOpen_section_eq {Z : Scheme.{0}} {toZBase : Z ⟶ Spec (.of O)}
    (D_Z : FormalCuspChartData (F := F) O toZBase) (s : Γ(Z, D_Z.W))
    (hcs : D_Z.c ∈ Z.basicOpen s) :
    (D_Z.restrictBasicOpen s hcs).section_ = D_Z.section_ := by
  let D_s := D_Z.restrictBasicOpen s hcs
  let res : Γ(Z, D_Z.W) →+* Γ(Z, D_s.W) :=
    (Z.presheaf.map (homOfLE (Z.basicOpen_le s)).op).hom
  have hev : D_s.evalHom.comp res = D_Z.evalHom := RingHom.ext fun a ↦ by
    change FormalRingQ0Lat.constCoeffHom O
        ((D_Z.restrictBasicOpen s hcs).φ (Z.presheaf.map (homOfLE (Z.basicOpen_le s)).op a)) = _
    rw [D_Z.restrictBasicOpen_app_res a]; rfl
  have hW := D_Z.hW.SpecMap_appLE_fromSpec (𝟙 _) D_s.hW (Z.basicOpen_le s)
  have hW' : Spec.map (CommRingCat.ofHom res) ≫ D_Z.hW.fromSpec = D_s.hW.fromSpec := by
    unfold Scheme.Hom.appLE at hW; simp only [Category.comp_id] at hW; exact hW
  dsimp only [FormalCuspChartData.section_]
  rw [← hW', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hev]

theorem ofProperFiniteFibre_section_comp [CharZero O]
    {Y Z : Scheme.{0}} [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]
    [IsNormalScheme Y] [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Z]
    {toYBase : Y ⟶ Spec (.of O)} {toZBase : Z ⟶ Spec (.of O)}
    (D_Z : FormalCuspChartData (F := F) O toZBase)
    (hdim_Z : ringKrullDim (Z.presheaf.stalk D_Z.c) ≤ ringKrullDim D_Z.T)
    (hGR_Y : ∀ y : Y, IsGRing (Y.presheaf.stalk y))
    (toZ : Y ⟶ Z) [IsProper toZ] (htoZ_over : toZ ≫ toZBase = toYBase)
    (hsurj : Function.Surjective toZ)
    (hfin : (toZ ⁻¹' {D_Z.c}).Finite)
    {L' : Submodule ℤ F} {M_hi' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL' : L' ≤ ((M_hi' : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U' : Subgroup (𝓞 F)ˣ} {hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL' : ∀ u ∈ U', ∀ ν ∈ L', ((u : (𝓞 F)ˣ) : F) * ν ∈ L'} [U'.FiniteIndex]
    (ι_T : D_Z.T →+* FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O)
    (hι_inj : Function.Injective ι_T) (hι_int : ι_T.IsIntegral)
    (hι_const : ∀ o : O,
      ι_T (FormalRingQ0Lat.constHom O o) = FormalRingQ0Lat.constHom O o)
    (qExpK :
      letI : IsDomain (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O) := isDomain_formalRingQ0Lat
      Y.functionField →+* FractionRing (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O))
    (hqExpK : ∀ b : Γ(Z, D_Z.W),
      letI : IsDomain (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O) := isDomain_formalRingQ0Lat
      have : Nonempty (toZ ⁻¹ᵁ D_Z.W : Y.Opens) := by
        obtain ⟨y, hy⟩ := hsurj D_Z.c
        exact ⟨⟨y, show toZ y ∈ D_Z.W by rw [hy]; exact D_Z.hc_mem⟩⟩
      qExpK (Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W) (toZ.app D_Z.W b)) =
        algebraMap _ _ (ι_T (D_Z.φ b)))
    (hev_const : ∀ x, FormalRingQ0Lat.constCoeffHom O (ι_T x) =
      FormalRingQ0Lat.constCoeffHom O x) :
    (D_Z.ofProperFiniteFibre hdim_Z hGR_Y toZ htoZ_over hsurj hfin
        ι_T hι_inj hι_int hι_const qExpK hqExpK).section_ ≫ toZ =
      D_Z.section_ := by
  classical
  have : IsDomain (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O) := isDomain_formalRingQ0Lat
  let wZ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton toZ D_Z.c hfin
  let V : Z.Opens := wZ.choose
  have hcV : D_Z.c ∈ V := wZ.choose_spec.1
  have : IsFinite (toZ ∣_ V) := wZ.choose_spec.2
  let hs_ex := D_Z.hW.exists_basicOpen_le ⟨D_Z.c, hcV⟩ D_Z.hc_mem
  let s : Γ(Z, D_Z.W) := hs_ex.choose
  have hs_le : Z.basicOpen s ≤ V := hs_ex.choose_spec.1
  have hcs : D_Z.c ∈ Z.basicOpen s := hs_ex.choose_spec.2
  let D_s := D_Z.restrictBasicOpen s hcs
  let D_V := D_s.restrictToOpen V hs_le
  have hdim_V : ringKrullDim (V.toScheme.presheaf.stalk D_V.c) ≤ ringKrullDim D_V.T := by
    have heq := ringKrullDim_eq_of_ringEquiv (asIso (V.ι.stalkMap D_V.c)).commRingCatIsoToRingEquiv
    exact heq.symm.le.trans hdim_Z
  let U_Y : Y.Opens := toZ ⁻¹ᵁ V
  have : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
  have : IsLocallyNoetherian U_Y.toScheme := isLocallyNoetherian_of_isOpenImmersion U_Y.ι
  have hnorm_UY : IsNormalScheme U_Y.toScheme := IsNormalScheme.of_isOpenImmersion U_Y.ι
  have hGR_UY : ∀ y : U_Y.toScheme, IsGRing (U_Y.toScheme.presheaf.stalk y) := fun y ↦
    have := hGR_Y (U_Y.ι y)
    IsGRing.of_ringEquiv (asIso (U_Y.ι.stalkMap y)).commRingCatIsoToRingEquiv
  have he_base : (toZ ∣_ V) ≫ (V.ι ≫ toZBase) = U_Y.ι ≫ toYBase := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, htoZ_over]
  let hy₀_ex := hsurj D_Z.c
  let y₀ : Y := hy₀_ex.choose
  have hy₀ : toZ y₀ = D_Z.c := hy₀_ex.choose_spec
  let y₀_sub : U_Y := ⟨y₀, show toZ y₀ ∈ V by rw [hy₀]; exact hcV⟩
  have : Nonempty U_Y := ⟨y₀_sub⟩
  have hW_ne_UY : Nonempty ((toZ ∣_ V) ⁻¹ᵁ D_V.W : U_Y.toScheme.Opens) := by
    refine ⟨⟨y₀_sub, ?_⟩⟩
    change V.ι ((toZ ∣_ V) y₀_sub) ∈ Z.basicOpen s
    have hm : V.ι ((toZ ∣_ V) y₀_sub) = toZ y₀ :=
      congrArg (fun f : (toZ ⁻¹ᵁ V).toScheme ⟶ Z ↦ f y₀_sub) (morphismRestrict_ι toZ V)
    rw [hm, hy₀]; exact hcs
  let isoFF_UY : U_Y.toScheme.functionField ≅ Y.functionField :=
    (asIso (U_Y.ι.stalkMap (genericPoint U_Y.toScheme))).symm ≪≫
      eqToIso (congrArg Y.presheaf.stalk (genericPoint_eq_of_isOpenImmersion U_Y.ι))
  let qExpK_UY := qExpK.comp isoFF_UY.commRingCatIsoToRingEquiv.toRingHom
  have hqExpK_UY := fun b_V ↦ ofProperFiniteFibre_hqExpK D_Z toZ hsurj V hcV s hs_le hcs
    ι_T hι_inj qExpK hqExpK b_V
  let D_pre := FormalCuspChartData.ofFiniteCover D_V hdim_V hnorm_UY hGR_UY
    (toZ ∣_ V) he_base hW_ne_UY ι_T hι_inj hι_int hι_const qExpK_UY hqExpK_UY
  change (chartOfOpenImmersion D_pre U_Y.ι rfl).section_ ≫ toZ = D_Z.section_
  have h1 : D_pre.section_ ≫ (toZ ∣_ V) = D_V.section_ :=
    ofFiniteCover_section_comp D_V hdim_V hnorm_UY hGR_UY (toZ ∣_ V) he_base hW_ne_UY
      ι_T hι_inj hι_int hι_const qExpK_UY hqExpK_UY hev_const
  have h2 : D_V.section_ ≫ V.ι = D_s.section_ := restrictToOpen_section_comp D_s V hs_le
  have h3 : D_s.section_ = D_Z.section_ := restrictBasicOpen_section_eq D_Z s hcs
  rw [chartOfOpenImmersion_section, Category.assoc, ← morphismRestrict_ι toZ V,
    ← Category.assoc, h1, h2, h3]

end ProperSecCuspLocusAux

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
