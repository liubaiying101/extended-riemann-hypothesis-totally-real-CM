module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtCuspQExp
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGalY0
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus

/-!
# Chart Ratios & `galY0Ext` Compatibility on `Y0Ext_O` (`ExtChartRatio`)

1. Open cover `{W_ext ep i}` of `Y0Ext_O ep`, base map `y0BaseMap`, and local ratios
   `extractRatio_W ep d i s` on `W_ext ep i`.
2. Coordinate transition relations `g1_ext_i_rel` and `extractRatio_W_compat` for `ratio_Y0 ep i j`.
3. `galY0Ext_preimage_W` and `ratio_Y0_galY0Ext`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory New New.LineBundle NumberField
  Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section ChartRatios

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

private lemma appLE_congr_l0 {X Y : Scheme} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) : f.appLE U V hf = g.appLE U V hg := by
  subst h; rfl

/-- Standard affine open chart `W_ext ep i` on `Y0Ext_O ep`. -/
abbrev W_ext (ep : ExtParams P 𝔫 cl) (i : ExtIndex ep) : (Y0Ext_O ep).Opens :=
  πY0_ext ep ⁻¹ᵁ (ProjSpace.hyperplaneBundle (ExtIndex ep)).opens i

lemma isOpenCover_W_ext (ep : ExtParams P 𝔫 cl) : TopologicalSpace.IsOpenCover (W_ext ep) :=
  New.isOpenCover_preimage (ProjSpace.hyperplaneBundle (ExtIndex ep)).cover (πY0_ext ep)

/-- Base ring map `O_ext ep ⟶ Γ(Y0Ext_O ep, W)` for any open `W`. -/
abbrev y0BaseMap (ep : ExtParams P 𝔫 cl) (W : (Y0Ext_O ep).Opens) :
    CommRingCat.of (O_ext ep) ⟶ Γ(Y0Ext_O ep, W) :=
  (Scheme.ΓSpecIso (.of (O_ext ep))).inv ≫ (sY0Ext (C_ext_O ep)).appLE ⊤ W le_top

lemma y0BaseMap_res (ep : ExtParams P 𝔫 cl) {U V : (Y0Ext_O ep).Opens} (i : V ⟶ U) (o : O_ext ep) :
    ((Y0Ext_O ep).presheaf.map i.op).hom (y0BaseMap ep U o) = y0BaseMap ep V o := by
  dsimp only [y0BaseMap]
  change ((Y0Ext_O ep).presheaf.map i.op).hom
      (((sY0Ext (C_ext_O ep)).appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of (O_ext ep))).inv o)) =
    ((sY0Ext (C_ext_O ep)).appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (.of (O_ext ep))).inv o)
  exact congrArg (fun φ : Γ(Spec (.of (O_ext ep)), ⊤) ⟶ Γ(Y0Ext_O ep, V) ↦
    φ.hom ((Scheme.ΓSpecIso (.of (O_ext ep))).inv o)) ((sY0Ext (C_ext_O ep)).appLE_map le_top i.op)

lemma galY0Ext_appLE_y0BaseMap (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ))
    {U V : (Y0Ext_O ep).Opens} (hUV : V ≤ galY0Ext ep σ ⁻¹ᵁ U) (o : O_ext ep) :
    ((galY0Ext ep σ).appLE U V hUV).hom (y0BaseMap ep U o) =
      y0BaseMap ep V (ringOfIntegersAlgEquiv σ o) :=
  galY0Ext_appLE_base ep σ hUV o

/-- Global section `gP_ext_i ep i` of `𝒪(1)` on `ProjSpace (ExtIndex ep)` for `X_i`. -/
def gP_ext_i (ep : ExtParams P 𝔫 cl) (i : ExtIndex ep) :
    Γ((projSpaceTwistingSheafOne (ExtIndex ep)).obj, ⊤) :=
  letI := MvPolynomial.gradedAlgebra (R := ℤ) (σ := ExtIndex ep)
  Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule.{0} (ExtIndex ep) ℤ)
    Nat.cast_one ⊤ ⟨MvPolynomial.X i, ProjSpace.X_mem_homogeneousSubmodule i⟩

/-- Global section `g1_ext_i ep i` of `L0Ext_O ep` with nonvanishing locus `W_ext ep i`. -/
def g1_ext_i (ep : ExtParams P 𝔫 cl) (i : ExtIndex ep) : Γ((L0Ext_O ep).obj, ⊤) :=
  (πY0_ext ep).pullbackSectionsLE (projSpaceTwistingSheafOne (ExtIndex ep)).obj ⊤ ⊤
    (by simp) (gP_ext_i ep i)

lemma nonvanishingLocus_g1_ext_i (ep : ExtParams P 𝔫 cl) (i : ExtIndex ep) :
    (L0Ext_O ep).obj.nonvanishingLocus (g1_ext_i ep i) = W_ext ep i := by
  let := MvPolynomial.gradedAlgebra (R := ℤ) (σ := ExtIndex ep)
  have hP : (projSpaceTwistingSheafOne (ExtIndex ep)).obj.nonvanishingLocus (gP_ext_i ep i) =
      (ProjSpace.hyperplaneBundle (ExtIndex ep)).opens i := by
    have : TauCeti.SheafOfModules.IsInvertible
        (R := (Proj (MvPolynomial.homogeneousSubmodule.{0} (ExtIndex ep) ℤ)).ringCatSheaf)
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule.{0} (ExtIndex ep) ℤ) (1 : ℕ)) :=
      (projSpaceTwistingSheafOne (ExtIndex ep)).property
    change (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule.{0} (ExtIndex ep) ℤ) (1 : ℕ)).nonvanishingLocus
      (Proj.toTwistingSheaf _ rfl ⊤ ⟨MvPolynomial.X i, _⟩) = _
    rw [Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf (fun k : ExtIndex ep ↦ MvPolynomial.X k)
      (fun k ↦ ProjSpace.X_mem_homogeneousSubmodule k) (ProjSpace.hyperplaneBundle (ExtIndex ep)).cover
      1 ⟨MvPolynomial.X i, ProjSpace.X_mem_homogeneousSubmodule i⟩]
    rfl
  dsimp only [g1_ext_i, L0Ext]
  exact ((πY0_ext ep).nonvanishingLocus_pullbackSectionsLE (by simp) (gP_ext_i ep i)).trans <| by
    rw [hP, top_inf_eq]

/-- Restricted basis section `g1_W_ext_i ep i` of `L0Ext_O ep` on `W_ext ep i`. -/
def g1_W_ext_i (ep : ExtParams P 𝔫 cl) (i : ExtIndex ep) : Γ((L0Ext_O ep).obj, W_ext ep i) :=
  (L0Ext_O ep).obj.presheaf.map (homOfLE le_top : W_ext ep i ⟶ ⊤).op (g1_ext_i ep i)

lemma injective_smul_sectionTensorPow_g1_ext (ep : ExtParams P 𝔫 cl) (d : ℕ) (i : ExtIndex ep)
    {V : (Y0Ext_O ep).Opens} (hV : V ≤ W_ext ep i) :
    Function.Injective (fun a : Γ(Y0Ext_O ep, V) ↦
      a • sectionTensorPow (L0Ext_O ep) d
        ((L0Ext_O ep).obj.presheaf.map (homOfLE (hV.trans le_top)).op (g1_ext_i ep i))) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · intro a b hab
    change a * (1 : Γ(Y0Ext_O ep, V)) = b * (1 : Γ(Y0Ext_O ep, V)) at hab
    simpa only [mul_one] using hab
  · have hnv : V ≤ ((TauCeti.tensorPow (L0Ext_O ep) d).obj).nonvanishingLocus
        (sectionTensorPow (L0Ext_O ep) d
          ((L0Ext_O ep).obj.presheaf.map (homOfLE (hV.trans le_top)).op (g1_ext_i ep i))) := by
      rw [sectionTensorPow_eq_tensorPowSection, ← Iso.symm_hom,
        Scheme.Modules.nonvanishingLocus_hom_app, Scheme.Modules.nonvanishingLocus_tensorPowSection _ hd,
        Scheme.Modules.nonvanishingLocus_map, nonvanishingLocus_g1_ext_i]
      exact le_inf le_rfl hV
    exact Scheme.Modules.injective_smul_of_le_nonvanishingLocus hnv

/-- Unique local ratio `extractRatio_W ep d i s ∈ Γ(Y0Ext_O ep, W_ext ep i)` on `W_ext ep i`. -/
def extractRatio_W (ep : ExtParams P 𝔫 cl) (d : ℕ) (i : ExtIndex ep)
    (s : Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤)) : Γ(Y0Ext_O ep, W_ext ep i) :=
  (exists_smul_sectionTensorPow (L0Ext_O ep) (g1_ext_i ep i)
    (nonvanishingLocus_g1_ext_i ep i).ge d
    ((TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map (homOfLE le_top : W_ext ep i ⟶ ⊤).op s)).choose

lemma extractRatio_W_spec (ep : ExtParams P 𝔫 cl) (d : ℕ) (i : ExtIndex ep)
    (s : Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤)) :
    (TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map (homOfLE le_top : W_ext ep i ⟶ ⊤).op s =
      extractRatio_W ep d i s • sectionTensorPow (L0Ext_O ep) d (g1_W_ext_i ep i) :=
  (exists_smul_sectionTensorPow (L0Ext_O ep) (g1_ext_i ep i)
    (nonvanishingLocus_g1_ext_i ep i).ge d _).choose_spec

lemma extractRatio_W_zero (ep : ExtParams P 𝔫 cl) (d : ℕ)
    (s : Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤)) :
    extractRatio_W ep d (Sum.inl (Sum.inl 0)) s = extractRatio_W0_ext ep d s :=
  ((extractRatio_W0_ext_eq_iff ep d s (extractRatio_W ep d (Sum.inl (Sum.inl 0)) s)).mpr
    (extractRatio_W_spec ep d (Sum.inl (Sum.inl 0)) s)).symm

/-- Coordinate ratio `X j / X i` pulled back to `W_ext ep i` on `Y0Ext_O ep`. -/
def ratio_Y0 (ep : ExtParams P 𝔫 cl) (i j : ExtIndex ep) : Γ(Y0Ext_O ep, W_ext ep i) :=
  ((πY0_ext ep).appLE ((ProjSpace.hyperplaneBundle (ExtIndex ep)).opens i) (W_ext ep i) le_rfl).hom
    (ProjSpace.coordSection i j)

private lemma gP_rel_projSpace (T : Type) (i j : T) :
    let := MvPolynomial.gradedAlgebra (R := ℤ) (σ := T)
    let U := (ProjSpace.hyperplaneBundle T).opens i ⊓ (ProjSpace.hyperplaneBundle T).opens j
    (projSpaceTwistingSheafOne T).obj.presheaf.map (homOfLE le_top : U ⟶ ⊤).op
        (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule.{0} T ℤ)
          Nat.cast_one ⊤ ⟨MvPolynomial.X j, ProjSpace.X_mem_homogeneousSubmodule j⟩) =
      ((ProjSpace T).presheaf.map (homOfLE inf_le_left : U ⟶ _).op
          (ProjSpace.coordSection i j)) •
        (projSpaceTwistingSheafOne T).obj.presheaf.map (homOfLE le_top : U ⟶ ⊤).op
          (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule.{0} T ℤ)
            Nat.cast_one ⊤ ⟨MvPolynomial.X i, ProjSpace.X_mem_homogeneousSubmodule i⟩) := by
  intro _ U
  refine Proj.twistingSheaf.ext fun x ↦ ?_
  change (Proj.toTwistingSheaf _ Nat.cast_one U ⟨MvPolynomial.X j, _⟩).val x =
    (((ProjSpace T).presheaf.map (homOfLE inf_le_left : U ⟶ _).op
        (ProjSpace.coordSection i j)) •
      Proj.toTwistingSheaf _ Nat.cast_one U ⟨MvPolynomial.X i, _⟩).val x
  rw [Proj.twistingSheaf.smul_apply, Proj.toTwistingSheaf_apply_apply,
    Proj.toTwistingSheaf_apply_apply]
  have hcoord : (((ProjSpace T).presheaf.map (homOfLE inf_le_left : U ⟶ _).op
      (ProjSpace.coordSection i j)).val x).val =
      Localization.mk (MvPolynomial.X (R := ℤ) j ^ 1) ⟨MvPolynomial.X (R := ℤ) i ^ 1,
        fun h ↦ x.2.1 (x.1.isPrime.mem_of_pow_mem 1 h)⟩ := rfl
  erw [hcoord, Localization.mk_mul]
  refine (Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)).symm
  dsimp only
  simp only [pow_one, OneMemClass.coe_one, mul_one, one_mul, mul_comm]

private lemma gP_ext_i_rel (ep : ExtParams P 𝔫 cl) (i j : ExtIndex ep) :
    let U := (ProjSpace.hyperplaneBundle (ExtIndex ep)).opens i ⊓
      (ProjSpace.hyperplaneBundle (ExtIndex ep)).opens j
    (projSpaceTwistingSheafOne (ExtIndex ep)).obj.presheaf.map (homOfLE le_top : U ⟶ ⊤).op (gP_ext_i ep j) =
      ((ProjSpace (ExtIndex ep)).presheaf.map (homOfLE inf_le_left : U ⟶ _).op
          (ProjSpace.coordSection i j)) •
        (projSpaceTwistingSheafOne (ExtIndex ep)).obj.presheaf.map
          (homOfLE le_top : U ⟶ ⊤).op (gP_ext_i ep i) :=
  gP_rel_projSpace (ExtIndex ep) i j

lemma g1_ext_i_rel (ep : ExtParams P 𝔫 cl) (i j : ExtIndex ep) :
    let W := W_ext ep i ⊓ W_ext ep j
    (L0Ext_O ep).obj.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (g1_ext_i ep j) =
      ((Y0Ext_O ep).presheaf.map (homOfLE inf_le_left : W ⟶ W_ext ep i).op (ratio_Y0 ep i j)) •
        (L0Ext_O ep).obj.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (g1_ext_i ep i) := by
  intro W
  let U := (ProjSpace.hyperplaneBundle (ExtIndex ep)).opens i ⊓
    (ProjSpace.hyperplaneBundle (ExtIndex ep)).opens j
  have hW : W ≤ πY0_ext ep ⁻¹ᵁ U := (Scheme.Hom.preimage_inf (πY0_ext ep)).ge
  have h1 : (L0Ext_O ep).obj.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (g1_ext_i ep j) =
      (πY0_ext ep).pullbackSectionsLE _ U W hW
        ((projSpaceTwistingSheafOne (ExtIndex ep)).obj.presheaf.map (homOfLE le_top : U ⟶ ⊤).op (gP_ext_i ep j)) :=
    (Scheme.Hom.presheaf_map_pullbackSectionsLE (πY0_ext ep) (projSpaceTwistingSheafOne (ExtIndex ep)).obj
      ⊤ ⊤ le_top (homOfLE le_top : W ⟶ ⊤) (gP_ext_i ep j)).trans
      (Scheme.Hom.pullbackSectionsLE_map (πY0_ext ep) (projSpaceTwistingSheafOne (ExtIndex ep)).obj
        ⊤ W le_top (homOfLE le_top : U ⟶ ⊤) hW (gP_ext_i ep j)).symm
  have h2 : (L0Ext_O ep).obj.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (g1_ext_i ep i) =
      (πY0_ext ep).pullbackSectionsLE _ U W hW
        ((projSpaceTwistingSheafOne (ExtIndex ep)).obj.presheaf.map (homOfLE le_top : U ⟶ ⊤).op (gP_ext_i ep i)) :=
    (Scheme.Hom.presheaf_map_pullbackSectionsLE (πY0_ext ep) (projSpaceTwistingSheafOne (ExtIndex ep)).obj
      ⊤ ⊤ le_top (homOfLE le_top : W ⟶ ⊤) (gP_ext_i ep i)).trans
      (Scheme.Hom.pullbackSectionsLE_map (πY0_ext ep) (projSpaceTwistingSheafOne (ExtIndex ep)).obj
        ⊤ W le_top (homOfLE le_top : U ⟶ ⊤) hW (gP_ext_i ep i)).symm
  have hr : ((πY0_ext ep).appLE U W hW).hom
      ((ProjSpace (ExtIndex ep)).presheaf.map (homOfLE inf_le_left : U ⟶ _).op
        (ProjSpace.coordSection i j)) =
      (Y0Ext_O ep).presheaf.map (homOfLE inf_le_left : W ⟶ W_ext ep i).op (ratio_Y0 ep i j) := by
    dsimp only [ratio_Y0]
    have h_l : (ProjSpace (ExtIndex ep)).presheaf.map
          (homOfLE inf_le_left : U ⟶ (ProjSpace.hyperplaneBundle (ExtIndex ep)).opens i).op ≫
        (πY0_ext ep).appLE U W hW =
        (πY0_ext ep).appLE _ W (hW.trans ((πY0_ext ep).preimage_mono inf_le_left)) :=
      Scheme.Hom.map_appLE (πY0_ext ep) hW
        (homOfLE inf_le_left : U ⟶ (ProjSpace.hyperplaneBundle (ExtIndex ep)).opens i).op
    have h_r : (πY0_ext ep).appLE ((ProjSpace.hyperplaneBundle (ExtIndex ep)).opens i) (W_ext ep i) le_rfl ≫
        (Y0Ext_O ep).presheaf.map (homOfLE inf_le_left : W ⟶ W_ext ep i).op =
        (πY0_ext ep).appLE _ W (inf_le_left.trans le_rfl) :=
      Scheme.Hom.appLE_map (πY0_ext ep) le_rfl (homOfLE inf_le_left : W ⟶ W_ext ep i).op
    exact ConcreteCategory.congr_hom (h_l.trans h_r.symm) (ProjSpace.coordSection i j)
  rw [h1, h2, gP_ext_i_rel ep i j, map_smulₛₗ, hr]; rfl

lemma sectionTensorPow_smul {X : Scheme.{0}} (L : InvertibleSheaf X) (d : ℕ)
    {W : X.Opens} (a : Γ(X, W)) (σ : Γ(L.obj, W)) :
    sectionTensorPow L d (a • σ) = a ^ d • sectionTensorPow L d σ := by
  induction d with
  | zero =>
    rw [sectionTensorPow_zero, sectionTensorPow_zero, pow_zero]
    change (1 : Γ(X, W)) = (1 : Γ(X, W)) • (1 : Γ(X, W))
    rw [smul_eq_mul, one_mul]
  | succ d ih =>
    rw [sectionTensorPow_succ, sectionTensorPow_succ, ih,
      Scheme.Modules.tmulRight_apply L.obj (a ^ d • sectionTensorPow L d σ) (a • σ),
      Scheme.Modules.tmulRight_apply L.obj (sectionTensorPow L d σ) σ]
    change mulSections L.obj (TauCeti.tensorPow L d).obj W (a • σ) (a ^ d • sectionTensorPow L d σ) =
      a ^ (d + 1) • mulSections L.obj (TauCeti.tensorPow L d).obj W σ (sectionTensorPow L d σ)
    rw [mulSections_smul_left, mulSections_smul_right, smul_smul, pow_succ']

lemma extractRatio_W_compat (ep : ExtParams P 𝔫 cl) (d : ℕ) (i j : ExtIndex ep)
    (s : Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤)) :
    let W := W_ext ep i ⊓ W_ext ep j
    (Y0Ext_O ep).presheaf.map (homOfLE inf_le_left : W ⟶ W_ext ep i).op (extractRatio_W ep d i s) =
      ((Y0Ext_O ep).presheaf.map (homOfLE inf_le_left : W ⟶ W_ext ep i).op (ratio_Y0 ep i j)) ^ d *
        (Y0Ext_O ep).presheaf.map (homOfLE inf_le_right : W ⟶ W_ext ep j).op (extractRatio_W ep d j s) := by
  intro W
  refine injective_smul_sectionTensorPow_g1_ext ep d i inf_le_left ?_
  dsimp only
  have hs_i := congrArg ((TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map
    (homOfLE inf_le_left : W ⟶ W_ext ep i).op) (extractRatio_W_spec ep d i s)
  have hs_j := congrArg ((TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map
    (homOfLE inf_le_right : W ⟶ W_ext ep j).op) (extractRatio_W_spec ep d j s)
  have hm_i : ((TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map
      (homOfLE inf_le_left : W ⟶ W_ext ep i).op)
      (extractRatio_W ep d i s • sectionTensorPow (L0Ext_O ep) d (g1_W_ext_i ep i)) =
      (Y0Ext_O ep).presheaf.map (homOfLE inf_le_left : W ⟶ W_ext ep i).op (extractRatio_W ep d i s) •
        ((TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map (homOfLE inf_le_left : W ⟶ W_ext ep i).op)
          (sectionTensorPow (L0Ext_O ep) d (g1_W_ext_i ep i)) :=
    ((TauCeti.tensorPow (L0Ext_O ep) d).obj.val.map _).hom.map_smul _ _
  have hm_j : ((TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map
      (homOfLE inf_le_right : W ⟶ W_ext ep j).op)
      (extractRatio_W ep d j s • sectionTensorPow (L0Ext_O ep) d (g1_W_ext_i ep j)) =
      (Y0Ext_O ep).presheaf.map (homOfLE inf_le_right : W ⟶ W_ext ep j).op (extractRatio_W ep d j s) •
        ((TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map (homOfLE inf_le_right : W ⟶ W_ext ep j).op)
          (sectionTensorPow (L0Ext_O ep) d (g1_W_ext_i ep j)) :=
    ((TauCeti.tensorPow (L0Ext_O ep) d).obj.val.map _).hom.map_smul _ _
  have hg1_i : (L0Ext_O ep).obj.presheaf.map (homOfLE inf_le_left : W ⟶ W_ext ep i).op (g1_W_ext_i ep i) =
      (L0Ext_O ep).obj.presheaf.map (homOfLE (inf_le_left.trans le_top) : W ⟶ ⊤).op (g1_ext_i ep i) := by
    dsimp only [g1_W_ext_i]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
  have hg1_j : (L0Ext_O ep).obj.presheaf.map (homOfLE inf_le_right : W ⟶ W_ext ep j).op (g1_W_ext_i ep j) =
      (L0Ext_O ep).obj.presheaf.map (homOfLE (inf_le_right.trans le_top) : W ⟶ ⊤).op (g1_ext_i ep j) := by
    dsimp only [g1_W_ext_i]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp] at hs_i hs_j
  rw [hm_i, map_sectionTensorPow, hg1_i] at hs_i
  rw [hm_j, map_sectionTensorPow, hg1_j] at hs_j
  have heq : (Y0Ext_O ep).presheaf.map (homOfLE inf_le_left : W ⟶ W_ext ep i).op
        (extractRatio_W ep d i s) •
      sectionTensorPow (L0Ext_O ep) d
        ((L0Ext_O ep).obj.presheaf.map (homOfLE (inf_le_left.trans le_top) : W ⟶ ⊤).op (g1_ext_i ep i)) =
      (Y0Ext_O ep).presheaf.map (homOfLE inf_le_right : W ⟶ W_ext ep j).op
        (extractRatio_W ep d j s) •
      sectionTensorPow (L0Ext_O ep) d
        ((L0Ext_O ep).obj.presheaf.map (homOfLE (inf_le_right.trans le_top) : W ⟶ ⊤).op (g1_ext_i ep j)) := by
    rw [← hs_i, ← hs_j]; rfl
  have hg1 : ((L0Ext_O ep).obj.presheaf.map (homOfLE (inf_le_right.trans le_top) : W ⟶ ⊤).op (g1_ext_i ep j)) =
      (Y0Ext_O ep).presheaf.map (homOfLE inf_le_left : W ⟶ W_ext ep i).op (ratio_Y0 ep i j) •
        (L0Ext_O ep).obj.presheaf.map (homOfLE (inf_le_left.trans le_top) : W ⟶ ⊤).op (g1_ext_i ep i) :=
    g1_ext_i_rel ep i j
  rw [heq, hg1, sectionTensorPow_smul, smul_smul, mul_comm]

lemma galY0Ext_preimage_W (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) (i : ExtIndex ep) :
    galY0Ext ep σ ⁻¹ᵁ W_ext ep i = W_ext ep (galIndexPerm ep σ i) := by
  dsimp only [W_ext, πY0_ext]
  have h1 : ν0Ext (C_ext_O ep) ≫ ((C_ext_O ep).proj ()).left ≫ Limits.prod.fst =
      ν0Ext (C_ext_O ep) ≫ i_emb ep ≫ Limits.prod.fst := rfl
  rw [h1, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
    ← Scheme.Hom.comp_preimage (galY0Ext ep σ), galY0Ext_comp_ν0,
    Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage (galCExt ep σ), galCExt_comp_i_emb,
    Scheme.Hom.comp_preimage]
  change ν0Ext (C_ext_O ep) ⁻¹ᵁ i_emb ep ⁻¹ᵁ galProjSpaceHom ep σ ⁻¹ᵁ (ambientBundle ep).opens i = _
  rw [galProjSpaceHom_preimage_opens]
  rfl

lemma ratio_Y0_galY0Ext (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) (i j : ExtIndex ep) :
    ((galY0Ext ep σ).appLE (W_ext ep i) (W_ext ep (galIndexPerm ep σ i))
        (galY0Ext_preimage_W ep σ i).ge).hom (ratio_Y0 ep i j) =
      y0BaseMap ep (W_ext ep (galIndexPerm ep σ i))
          ((galPhaseUnit ep σ j * (galPhaseUnit ep σ i)⁻¹ : (O_ext ep)ˣ) : O_ext ep) *
        ratio_Y0 ep (galIndexPerm ep σ i) (galIndexPerm ep σ j) := by
  let p := ν0Ext (C_ext_O ep) ≫ i_emb ep
  let k' := galIndexPerm ep σ i
  have hp_fst : πY0_ext ep = p ≫ Limits.prod.fst := rfl
  have h_comm : galY0Ext ep σ ≫ p = p ≫ galProjSpaceHom ep σ := by
    dsimp only [p]; rw [← Category.assoc, galY0Ext_comp_ν0, Category.assoc, galCExt_comp_i_emb, Category.assoc]
  have hratio (a b : ExtIndex ep) :
      ratio_Y0 ep a b = (p.appLE ((ambientBundle ep).opens a) (W_ext ep a) le_rfl).hom
        (ambientCoordSection ep a b) := by
    dsimp only [ratio_Y0, ambientCoordSection]
    exact ConcreteCategory.congr_hom
      ((appLE_congr_l0 hp_fst _ _ le_rfl le_rfl).trans
        (Scheme.Hom.appLE_comp_appLE p Limits.prod.fst
          ((ProjSpace.hyperplaneBundle (ExtIndex ep)).opens a) ((ambientBundle ep).opens a)
          (W_ext ep a) le_rfl le_rfl).symm) _
  have hbase : (p.appLE ((ambientBundle ep).opens k') (W_ext ep k') le_rfl).hom
      (ambientBaseMap ep ((ambientBundle ep).opens k')
        ((galPhaseUnit ep σ j * (galPhaseUnit ep σ i)⁻¹ : (O_ext ep)ˣ) : O_ext ep)) =
      y0BaseMap ep (W_ext ep k')
        ((galPhaseUnit ep σ j * (galPhaseUnit ep σ i)⁻¹ : (O_ext ep)ˣ) : O_ext ep) := by
    dsimp only [ambientBaseMap, y0BaseMap]
    have hps : p ≫ (Limits.prod.snd : ambientProjSpace ep ⟶ Spec (.of (O_ext ep))) = sY0Ext (C_ext_O ep) := by
      dsimp only [p, sY0Ext]; rw [Category.assoc]; congr 1; exact ((C_ext_O ep).proj ()).w
    have hm : ((Scheme.ΓSpecIso (.of (O_ext ep))).inv ≫
          (Limits.prod.snd : ambientProjSpace ep ⟶ Spec (.of (O_ext ep))).appLE ⊤
            ((ambientBundle ep).opens k') le_top) ≫
          p.appLE ((ambientBundle ep).opens k') (W_ext ep k') le_rfl =
        (Scheme.ΓSpecIso (.of (O_ext ep))).inv ≫ (sY0Ext (C_ext_O ep)).appLE ⊤ (W_ext ep k') le_top := by
      rw [Category.assoc, Scheme.Hom.appLE_comp_appLE p Limits.prod.snd ⊤ _ (W_ext ep k') le_top le_rfl]
      congr 1; exact appLE_congr_l0 hps ⊤ (W_ext ep k') le_top le_top
    exact ConcreteCategory.congr_hom hm _
  rw [hratio i j, hratio k' (galIndexPerm ep σ j), ← CommRingCat.comp_apply,
    Scheme.Hom.appLE_comp_appLE (galY0Ext ep σ) p ((ambientBundle ep).opens i) (W_ext ep i) (W_ext ep k')
      le_rfl (galY0Ext_preimage_W ep σ i).ge,
    appLE_congr_l0 h_comm ((ambientBundle ep).opens i) (W_ext ep k') _ (by
      rw [Scheme.Hom.comp_preimage, galProjSpaceHom_preimage_opens]; exact le_rfl),
    ← Scheme.Hom.appLE_comp_appLE p (galProjSpaceHom ep σ) ((ambientBundle ep).opens i)
      ((ambientBundle ep).opens k') (W_ext ep k') (galProjSpaceHom_preimage_opens ep σ i).ge le_rfl,
    CommRingCat.comp_apply, galProjSpaceHom_appLE_ambientCoordSection, map_mul, hbase]

end ChartRatios

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
