module

public import Lib.HilbertModularForms.Geometry.Engine.HyperplaneBundleBridge
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtBaseQ0
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.TensorAddEval
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.TensorMulEval
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.TensorPowEval
public import TauCeti.AlgebraicGeometry.LineBundle.Germ
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Global `q`-Expansion `qOExt` on `Y0Ext_O` (`ExtCuspQExp`)

1. Pulls back `X_{inl (inl 0)}` to `g1_ext ep : Γ(L0Ext_O ep, ⊤)` with nonvanishing locus `W0_ext ep`.
2. Extracts the unique ratio `extractRatio_W0_ext ep d s ∈ Γ(Y0Ext_O ep, W0_ext ep)` (`s|_{W0} = r_s • g1_W0^d`).
3. Defines the `O_ext ep`-linear injective homomorphism
   `qOExt ep d : Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤) →ₗ[O_ext ep] Q0_ext ep`
   and proves multiplicativity `qOExt_mul` under `tensorPowAddIso`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory NumberField
  NumberField.InfinitePlace Opposite Submodule TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.LineBundle New.ProjSpace
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section GlobalQExp

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

/-- Global section `g_P` of `𝒪(1)` on `ProjSpace (ExtIndex ep)` corresponding to `X_{inl (inl 0)}`. -/
def gP_ext (ep : ExtParams P 𝔫 cl) : Γ((projSpaceTwistingSheafOne (ExtIndex ep)).obj, ⊤) :=
  letI := MvPolynomial.gradedAlgebra (R := ℤ) (σ := ExtIndex ep)
  Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule.{0} (ExtIndex ep) ℤ)
    Nat.cast_one ⊤ ⟨MvPolynomial.X (Sum.inl (Sum.inl 0)), ProjSpace.X_mem_homogeneousSubmodule _⟩

/-- Projection `Y0Ext_O ep ⟶ ProjSpace (ExtIndex ep)`. -/
abbrev πY0_ext (ep : ExtParams P 𝔫 cl) : Y0Ext_O ep ⟶ ProjSpace (ExtIndex ep) :=
  ν0Ext (C_ext_O ep) ≫ ((C_ext_O ep).proj ()).left ≫ prod.fst

/-- Global section `g1_ext ep` of `L0Ext_O ep` whose nonvanishing locus is `W0_ext ep`. -/
def g1_ext (ep : ExtParams P 𝔫 cl) : Γ((L0Ext_O ep).obj, ⊤) :=
  (πY0_ext ep).pullbackSectionsLE (projSpaceTwistingSheafOne (ExtIndex ep)).obj ⊤ ⊤
    (by simp) (gP_ext ep)

lemma nonvanishingLocus_g1_ext (ep : ExtParams P 𝔫 cl) :
    (L0Ext_O ep).obj.nonvanishingLocus (g1_ext ep) = W0_ext ep := by
  let := MvPolynomial.gradedAlgebra (R := ℤ) (σ := ExtIndex ep)
  have hP : (projSpaceTwistingSheafOne (ExtIndex ep)).obj.nonvanishingLocus (gP_ext ep) =
      (ProjSpace.hyperplaneBundle (ExtIndex ep)).opens (Sum.inl (Sum.inl 0)) := by
    have : TauCeti.SheafOfModules.IsInvertible
        (R := (Proj (MvPolynomial.homogeneousSubmodule.{0} (ExtIndex ep) ℤ)).ringCatSheaf)
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule.{0} (ExtIndex ep) ℤ) (1 : ℕ)) :=
      (projSpaceTwistingSheafOne (ExtIndex ep)).property
    change (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule.{0} (ExtIndex ep) ℤ) (1 : ℕ)).nonvanishingLocus
      (Proj.toTwistingSheaf _ rfl ⊤ ⟨MvPolynomial.X _, _⟩) = _
    rw [Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf (fun i : ExtIndex ep ↦ MvPolynomial.X i)
      (fun i ↦ ProjSpace.X_mem_homogeneousSubmodule i) (ProjSpace.hyperplaneBundle (ExtIndex ep)).cover
      1 ⟨MvPolynomial.X _, ProjSpace.X_mem_homogeneousSubmodule _⟩]
    rfl
  dsimp only [g1_ext, L0Ext]
  exact ((πY0_ext ep).nonvanishingLocus_pullbackSectionsLE (by simp) (gP_ext ep)).trans <| by
    rw [hP, top_inf_eq, πY0_ext, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage]; rfl

/-- Restricted basis section `g1_W0_ext ep` of `L0Ext_O ep` on `W0_ext ep`. -/
def g1_W0_ext (ep : ExtParams P 𝔫 cl) : Γ((L0Ext_O ep).obj, W0_ext ep) :=
  (L0Ext_O ep).obj.presheaf.map (homOfLE le_top : W0_ext ep ⟶ ⊤).op (g1_ext ep)

lemma nonvanishingLocus_g1_W0_ext (ep : ExtParams P 𝔫 cl) :
    (L0Ext_O ep).obj.nonvanishingLocus (g1_W0_ext ep) = W0_ext ep := by
  rw [g1_W0_ext, Scheme.Modules.nonvanishingLocus_map, nonvanishingLocus_g1_ext, inf_idem]

lemma injective_smul_sectionTensorPow_g1_W0 (ep : ExtParams P 𝔫 cl) (d : ℕ) :
    Function.Injective (fun a : Γ(Y0Ext_O ep, W0_ext ep) ↦
      a • sectionTensorPow (L0Ext_O ep) d (g1_W0_ext ep)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · intro a b hab
    change a * (1 : Γ(Y0Ext_O ep, W0_ext ep)) = b * (1 : Γ(Y0Ext_O ep, W0_ext ep)) at hab
    simpa only [mul_one] using hab
  · have hnv : ((TauCeti.tensorPow (L0Ext_O ep) d).obj).nonvanishingLocus
        (sectionTensorPow (L0Ext_O ep) d (g1_W0_ext ep)) = W0_ext ep := by
      rw [sectionTensorPow_eq_tensorPowSection, ← Iso.symm_hom,
        Scheme.Modules.nonvanishingLocus_hom_app, Scheme.Modules.nonvanishingLocus_tensorPowSection _ hd,
        nonvanishingLocus_g1_W0_ext]
    exact Scheme.Modules.injective_smul_of_le_nonvanishingLocus hnv.ge

/-- Extracts the unique ratio `r_s ∈ Γ(Y0Ext_O ep, W0_ext ep)` such that `s|_{W0} = r_s • g1_W0^d`. -/
def extractRatio_W0_ext (ep : ExtParams P 𝔫 cl) (d : ℕ)
    (s : Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤)) : Γ(Y0Ext_O ep, W0_ext ep) :=
  (exists_smul_sectionTensorPow (L0Ext_O ep) (g1_ext ep) (nonvanishingLocus_g1_ext ep).ge d
    ((TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map (homOfLE le_top : W0_ext ep ⟶ ⊤).op s)).choose

lemma extractRatio_W0_ext_spec (ep : ExtParams P 𝔫 cl) (d : ℕ)
    (s : Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤)) :
    (TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map (homOfLE le_top : W0_ext ep ⟶ ⊤).op s =
      extractRatio_W0_ext ep d s • sectionTensorPow (L0Ext_O ep) d (g1_W0_ext ep) :=
  (exists_smul_sectionTensorPow (L0Ext_O ep) (g1_ext ep) (nonvanishingLocus_g1_ext ep).ge d _).choose_spec

lemma extractRatio_W0_ext_eq_iff (ep : ExtParams P 𝔫 cl) (d : ℕ)
    (s : Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤)) (a : Γ(Y0Ext_O ep, W0_ext ep)) :
    extractRatio_W0_ext ep d s = a ↔
      (TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map (homOfLE le_top : W0_ext ep ⟶ ⊤).op s =
        a • sectionTensorPow (L0Ext_O ep) d (g1_W0_ext ep) :=
  ⟨fun h ↦ h ▸ extractRatio_W0_ext_spec ep d s,
   fun h ↦ injective_smul_sectionTensorPow_g1_W0 ep d ((extractRatio_W0_ext_spec ep d s).symm.trans h)⟩

private lemma mulSections_eq_tmulRight {X : Scheme.{0}} (M N : X.Modules) (W : X.Opens)
    (s : Γ(M, W)) (t : Γ(N, W)) :
    mulSections M N W s t = Scheme.Modules.tmulRight M t s :=
  (Scheme.Modules.tmulRight_apply M t s).symm

private lemma associator_hom_app_mulSections {X : Scheme.{0}} (A B C : X.Modules) (W : X.Opens)
    (x : Γ(A, W)) (y : Γ(B, W)) (z : Γ(C, W)) :
    (α_ A B C).hom.app W (mulSections (A ⊗ B) C W (mulSections A B W x y) z) =
      mulSections A (B ⊗ C) W x (mulSections B C W y z) := by
  rw [mulSections_eq_tmulRight, mulSections_eq_tmulRight,
    mulSections_eq_tmulRight, mulSections_eq_tmulRight]
  exact Scheme.Modules.associator_hom_app_tmulRight A z y x

private lemma eqToIso_tensorPow_inv_app_eq {X : Scheme.{0}} (L : InvertibleSheaf X)
    (U : X.Opens) {a b : ℕ} (h : a = b)
    (s₁ : Γ((TauCeti.tensorPow L b).obj, U)) (s₂ : Γ((TauCeti.tensorPow L a).obj, U))
    (hs : HEq s₁ s₂) :
    (eqToIso (congrArg (TauCeti.tensorPow L) h)).inv.hom.app U s₁ = s₂ := by
  subst h
  obtain rfl : s₁ = s₂ := eq_of_heq hs
  rw [eqToIso_refl, Iso.refl_inv, ObjectProperty.FullSubcategory.id_hom,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]

private lemma tensorPowAddIso_inv_mulSections_sectionTensorPow {X : Scheme.{0}}
    (L : InvertibleSheaf X) {U : X.Opens} (σ : Γ(L.obj, U)) :
    ∀ a b : ℕ,
      (HodgeFrame.tensorPowAddIso L a b).inv.hom.app U
          (mulSections (TauCeti.tensorPow L a).obj (TauCeti.tensorPow L b).obj U
            (sectionTensorPow L a σ) (sectionTensorPow L b σ)) =
        sectionTensorPow L (a + b) σ
  | 0, b => by
    have hinv : (HodgeFrame.tensorPowAddIso L 0 b).inv =
        (λ_ (TauCeti.tensorPow L b)).hom ≫
          (eqToIso (congrArg (TauCeti.tensorPow L) (Nat.zero_add b))).inv := rfl
    rw [hinv, ObjectProperty.FullSubcategory.comp_hom, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply]
    have hl : ((λ_ (TauCeti.tensorPow L b)).hom.hom.app U)
        (mulSections (TauCeti.tensorPow L 0).obj (TauCeti.tensorPow L b).obj U
          (sectionTensorPow L 0 σ) (sectionTensorPow L b σ)) = sectionTensorPow L b σ := by
      have hm : mulSections (𝟙_ X.Modules) (TauCeti.tensorPow L b).obj U (1 : Γ(X, U))
          (sectionTensorPow L b σ) =
          Scheme.Modules.tmulRight (𝟙_ X.Modules) (sectionTensorPow L b σ) (1 : Γ(X, U)) :=
        (Scheme.Modules.tmulRight_apply (𝟙_ X.Modules) (sectionTensorPow L b σ) (1 : Γ(X, U))).symm
      change ((λ_ (TauCeti.tensorPow L b).obj).hom.app U)
        (mulSections (𝟙_ X.Modules) (TauCeti.tensorPow L b).obj U (1 : Γ(X, U))
          (sectionTensorPow L b σ)) = _
      rw [hm, Scheme.Modules.leftUnitor_hom_app_tmulRight, one_smul]
    rw [hl]
    exact eqToIso_tensorPow_inv_app_eq L U (Nat.zero_add b) (sectionTensorPow L b σ)
      (sectionTensorPow L (0 + b) σ) (by rw [Nat.zero_add])
  | a + 1, b => by
    have hinv : (HodgeFrame.tensorPowAddIso L (a + 1) b).inv =
        (α_ L (TauCeti.tensorPow L a) (TauCeti.tensorPow L b)).hom ≫
          (Iso.refl L ⊗ᵢ HodgeFrame.tensorPowAddIso L a b).inv ≫
          (eqToIso (congrArg (TauCeti.tensorPow L) (Nat.succ_add a b))).inv := rfl
    rw [hinv, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    have hm1 : sectionTensorPow L (a + 1) σ =
        mulSections L.obj (TauCeti.tensorPow L a).obj U σ (sectionTensorPow L a σ) :=
      (Scheme.Modules.tmulRight_apply L.obj (sectionTensorPow L a σ) σ)
    rw [hm1]
    have hass : (α_ (L.obj) (TauCeti.tensorPow L a).obj (TauCeti.tensorPow L b).obj).hom.app U
        (mulSections (L.obj ⊗ (TauCeti.tensorPow L a).obj) (TauCeti.tensorPow L b).obj U
          (mulSections L.obj (TauCeti.tensorPow L a).obj U σ (sectionTensorPow L a σ))
          (sectionTensorPow L b σ)) =
        mulSections L.obj ((TauCeti.tensorPow L a).obj ⊗ (TauCeti.tensorPow L b).obj) U σ
          (mulSections (TauCeti.tensorPow L a).obj (TauCeti.tensorPow L b).obj U
            (sectionTensorPow L a σ) (sectionTensorPow L b σ)) :=
      associator_hom_app_mulSections _ _ _ U _ _ _
    have hten : (Iso.refl L ⊗ᵢ HodgeFrame.tensorPowAddIso L a b).inv.hom =
        L.obj ◁ (HodgeFrame.tensorPowAddIso L a b).inv.hom := by
      rw [← id_tensorHom]; rfl
    change (eqToIso (congrArg (TauCeti.tensorPow L) (Nat.succ_add a b))).inv.hom.app U
        ((Iso.refl L ⊗ᵢ HodgeFrame.tensorPowAddIso L a b).inv.hom.app U
          ((α_ L.obj (TauCeti.tensorPow L a).obj (TauCeti.tensorPow L b).obj).hom.app U
            (mulSections (L.obj ⊗ (TauCeti.tensorPow L a).obj) (TauCeti.tensorPow L b).obj U
              (mulSections L.obj (TauCeti.tensorPow L a).obj U σ (sectionTensorPow L a σ))
              (sectionTensorPow L b σ)))) = _
    rw [hass, hten, mulSections_eq_tmulRight, Scheme.Modules.whiskerLeft_app_tmulRight,
      ← mulSections_eq_tmulRight, tensorPowAddIso_inv_mulSections_sectionTensorPow L σ a b]
    have hm2 : mulSections L.obj (TauCeti.tensorPow L (a + b)).obj U σ (sectionTensorPow L (a + b) σ) =
        sectionTensorPow L (a + b + 1) σ :=
      (Scheme.Modules.tmulRight_apply L.obj (sectionTensorPow L (a + b) σ) σ).symm
    rw [hm2]
    exact eqToIso_tensorPow_inv_app_eq L U (Nat.succ_add a b) (sectionTensorPow L (a + b + 1) σ)
      (sectionTensorPow L (a + 1 + b) σ) (by rw [Nat.succ_add])

/-- Constant-series homomorphism `O_ext ep →+* Q0_ext ep`. -/
def constHomRingQ0 (ep : ExtParams P 𝔫 cl) : O_ext ep →+* Q0_ext ep where
  toFun o := ⟨FormalQSeries.constHom o, constHom_mem_formalRingQ0 _ _ _ o⟩
  map_one' := rfl
  map_zero' := Subtype.ext (FormalQSeries.constHom.map_zero)
  map_add' _ _ := Subtype.ext (FormalQSeries.constHom.map_add _ _)
  map_mul' _ _ := Subtype.ext (FormalQSeries.constHom.map_mul _ _)

instance instAlgebraOExtQ0 (ep : ExtParams P 𝔫 cl) : Algebra (O_ext ep) (Q0_ext ep) :=
  (constHomRingQ0 ep).toAlgebra

lemma pow_order_eq_one_of_iota {O : Type} [CommRing O] {ι : O →+* ℂ} (hι : Function.Injective ι)
    {u : Oˣ} {M : ℕ} {z : ℂ} (hιu : ι u = z) (hz : z ^ M = 1) : u ^ M = 1 :=
  Units.ext <| hι <| by rw [Units.val_pow_eq_pow_val, map_pow, hιu, hz, Units.val_one, map_one]

/-- Denominator `q`-series `rmExtDenomQSeries` inside `Q0_ext ep`. -/
def denomQ0_ext (ep : ExtParams P 𝔫 cl) : Q0_ext ep :=
  ⟨rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep),
    rmExtCoordQSeries_mem_formalRingQ0 ep (Sum.inl (Sum.inl 0))
      (pow_order_eq_one_of_iota (hιO_ext ep) (hζ_aug_ext ep) (pow_zetaLevelComplex_aug ep))
      (pow_order_eq_one_of_iota (hιO_ext ep) (hζ_ev_ext ep) (pow_zetaEvenComplex ep))
      (pow_order_eq_one_of_iota (hιO_ext ep) (hζ_sep_ext ep) (pow_zetaSepComplex ep))⟩

lemma denomQ0_ext_ne_zero (ep : ExtParams P 𝔫 cl) : denomQ0_ext ep ≠ 0 := fun h ↦ by
  obtain ⟨u, hu⟩ := isUnit_rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)
  have h0 : rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep) = 0 := congrArg Subtype.val h
  have h1 : (0 : FormalQSeries F (rmExtQLattice ep) (O_ext ep)) = 1 := by
    calc (0 : FormalQSeries F (rmExtQLattice ep) (O_ext ep))
        = (0 : FormalQSeries F (rmExtQLattice ep) (O_ext ep)) * ↑u⁻¹ := (zero_mul _).symm
      _ = rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep) * ↑u⁻¹ := by rw [h0]
      _ = (u : FormalQSeries F (rmExtQLattice ep) (O_ext ep)) * ↑u⁻¹ := by rw [hu]
      _ = 1 := u.mul_inv
  have h2 := congrArg (FormalQSeries.constCoeffHom (M := rmExtQLattice ep)) h1
  rw [map_zero, map_one] at h2
  exact zero_ne_one h2

lemma qOExt_smul_aux (ep : ExtParams P 𝔫 cl) (d : ℕ)
    [(Y0Ext_O ep).Over (Spec (.of (O_ext ep)))]
    (hOver : (Y0Ext_O ep ↘ Spec (.of (O_ext ep))) = sY0Ext (C_ext_O ep))
    (o : O_ext ep) (s : Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤)) :
    letI : Module (O_ext ep) Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) d).obj ⊤
    qO_V0_ext ep (extractRatio_W0_ext ep d (o • s)) * denomQ0_ext ep ^ d =
      constHomRingQ0 ep o * (qO_V0_ext ep (extractRatio_W0_ext ep d s) * denomQ0_ext ep ^ d) := by
  let j_res : W0_ext ep ⟶ ⊤ := homOfLE le_top
  have hbase : ((Y0Ext_O ep).presheaf.map j_res.op) (((sY0Ext (C_ext_O ep)).appTop).hom
      ((Scheme.ΓSpecIso (.of (O_ext ep))).inv o)) =
      ((sY0Ext (C_ext_O ep)).appLE ⊤ (W0_ext ep) (by simp)).hom
        ((Scheme.ΓSpecIso (.of (O_ext ep))).inv o) := by
    have hc : (sY0Ext (C_ext_O ep)).appTop ≫ (Y0Ext_O ep).presheaf.map j_res.op =
        (sY0Ext (C_ext_O ep)).appLE ⊤ (W0_ext ep) (by simp) := by
      simp only [Scheme.Hom.appTop, Scheme.Hom.appLE]; congr 2
    exact congrArg (fun φ : Γ(Spec (.of (O_ext ep)), ⊤) ⟶ Γ(Y0Ext_O ep, W0_ext ep) ↦
      φ.hom ((Scheme.ΓSpecIso (.of (O_ext ep))).inv o)) hc
  have hsm : extractRatio_W0_ext ep d
      ((Scheme.Modules.sectionsBaseModule (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) d).obj ⊤).smul o s) =
      ((sY0Ext (C_ext_O ep)).appLE ⊤ (W0_ext ep) (by simp)).hom ((Scheme.ΓSpecIso (.of (O_ext ep))).inv o) *
        extractRatio_W0_ext ep d s := by
    rw [extractRatio_W0_ext_eq_iff]
    have hs_eq :
        (Scheme.Modules.sectionsBaseModule (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) d).obj ⊤).smul o s =
          ((sY0Ext (C_ext_O ep)).appTop).hom ((Scheme.ΓSpecIso (.of (O_ext ep))).inv o) • s := by
      have hbg :
          (Scheme.Modules.sectionsBaseModule (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) d).obj ⊤).smul o s =
            (((Y0Ext_O ep).baseRingToStructurePresheaf (O_ext ep)).app (op ⊤)).hom o • s := rfl
      have h2 : Scheme.Modules.baseRingToGlobalSections (O_ext ep) (Y0Ext_O ep) o =
          ((sY0Ext (C_ext_O ep)).appTop).hom ((Scheme.ΓSpecIso (.of (O_ext ep))).inv o) := by
        rw [Scheme.Modules.baseRingToGlobalSections_apply (O_ext ep) (Y0Ext_O ep) o, hOver]
      rw [hbg, Scheme.baseRingToStructurePresheaf_app_top, CommRingCat.hom_ofHom, h2]
    have hs' : ((TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map j_res.op)
        ((Scheme.Modules.sectionsBaseModule (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) d).obj ⊤).smul o s) =
        ((sY0Ext (C_ext_O ep)).appLE ⊤ (W0_ext ep) (by simp)).hom ((Scheme.ΓSpecIso (.of (O_ext ep))).inv o) •
          ((TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map j_res.op) s := by
      rw [hs_eq]
      have hms : ((TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map j_res.op)
          (((sY0Ext (C_ext_O ep)).appTop).hom ((Scheme.ΓSpecIso (.of (O_ext ep))).inv o) • s) =
          ((Y0Ext_O ep).presheaf.map j_res.op) (((sY0Ext (C_ext_O ep)).appTop).hom
            ((Scheme.ΓSpecIso (.of (O_ext ep))).inv o)) •
            ((TauCeti.tensorPow (L0Ext_O ep) d).obj.presheaf.map j_res.op) s :=
        ((TauCeti.tensorPow (L0Ext_O ep) d).obj.val.map j_res.op).hom.map_smul _ s
      rw [hms]; exact congrArg (· • _) hbase
    rw [hs', extractRatio_W0_ext_spec, smul_smul]
  rw [show (Scheme.Modules.sectionsBaseModule (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) d).obj ⊤).smul o s =
      (by
        letI : Module (O_ext ep) Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤) :=
          Scheme.Modules.sectionsBaseModule (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) d).obj ⊤
        exact o • s) from rfl] at hsm
  change qO_V0_ext ep (extractRatio_W0_ext ep d _) * denomQ0_ext ep ^ d = _
  rw [hsm, map_mul, show ((sY0Ext (C_ext_O ep)).appLE ⊤ (W0_ext ep) (by simp)) =
    (sY0Ext (C_ext_O ep)).appLE ⊤ (W0_ext ep) le_top from rfl, qO_V0_ext_base]
  change constHomRingQ0 ep o * _ * _ = constHomRingQ0 ep o * _
  rw [mul_assoc]

/-- `O_ext ep`-linear injective global `q`-expansion `qOExt ep d : Γ(L0Ext^{⊗ d}, ⊤) →ₗ[O_ext ep] Q0_ext ep`. -/
def qOExt (ep : ExtParams P 𝔫 cl) (d : ℕ) :
    letI : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
    letI : Module (O_ext ep) Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) d).obj ⊤
    Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤) →ₗ[O_ext ep] Q0_ext ep :=
  letI : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
  letI : Module (O_ext ep) Γ((TauCeti.tensorPow (L0Ext_O ep) d).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule (O_ext ep) (TauCeti.tensorPow (L0Ext_O ep) d).obj ⊤
  { toFun s := qO_V0_ext ep (extractRatio_W0_ext ep d s) * denomQ0_ext ep ^ d
    map_add' s₁ s₂ := by
      have hadd : extractRatio_W0_ext ep d (s₁ + s₂) =
          extractRatio_W0_ext ep d s₁ + extractRatio_W0_ext ep d s₂ := by
        rw [extractRatio_W0_ext_eq_iff, map_add, extractRatio_W0_ext_spec, extractRatio_W0_ext_spec, add_smul]
      rw [hadd, map_add, add_mul]
    map_smul' o s := qOExt_smul_aux ep d rfl o s }

theorem qOExt_injective (ep : ExtParams P 𝔫 cl) (d : ℕ) : Function.Injective (qOExt ep d) := by
  have : IsProper (C_ext_O ep).scheme.hom := isProper_rmExtNullClosure (C_ext_O ep)
  have : IsLocallyNoetherian (C_ext_O ep).scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian (C_ext_O ep).scheme.hom
  have : AlgebraicGeometry.IsIntegral (Y0Ext_O ep) := isIntegral_Y0Ext (C_ext_O ep)
  intro s₁ s₂ h
  have hd0 : denomQ0_ext ep ^ d ≠ 0 := pow_ne_zero d (denomQ0_ext_ne_zero ep)
  have hr : extractRatio_W0_ext ep d s₁ = extractRatio_W0_ext ep d s₂ :=
    qO_V0_ext_injective ep (mul_right_cancel₀ hd0 h)
  refine InvertibleSheaf.map_injective_of_isIntegral (TauCeti.tensorPow (L0Ext_O ep) d)
    (homOfLE le_top : W0_ext ep ⟶ ⊤) ?_
  rw [extractRatio_W0_ext_spec, extractRatio_W0_ext_spec, hr]

theorem qOExt_mul (ep : ExtParams P 𝔫 cl) (d₁ d₂ : ℕ)
    (s₁ : Γ((TauCeti.tensorPow (L0Ext_O ep) d₁).obj, ⊤))
    (s₂ : Γ((TauCeti.tensorPow (L0Ext_O ep) d₂).obj, ⊤)) :
    qOExt ep (d₁ + d₂) ((HodgeFrame.tensorPowAddIso (L0Ext_O ep) d₁ d₂).inv.hom.app ⊤
        (mulSections _ _ ⊤ s₁ s₂)) =
      qOExt ep d₁ s₁ * qOExt ep d₂ s₂ := by
  let j : W0_ext ep ⟶ ⊤ := homOfLE le_top
  let L := L0Ext_O ep; let φ := (HodgeFrame.tensorPowAddIso L d₁ d₂).inv.hom
  have hnat : (TauCeti.tensorPow L (d₁ + d₂)).obj.presheaf.map j.op (φ.app ⊤ (mulSections _ _ ⊤ s₁ s₂)) =
      φ.app (W0_ext ep) (((TauCeti.tensorPow L d₁).obj ⊗ (TauCeti.tensorPow L d₂).obj).presheaf.map j.op
        (mulSections _ _ ⊤ s₁ s₂)) := by
    exact (ConcreteCategory.congr_hom (φ.val.naturality j.op) (mulSections _ _ ⊤ s₁ s₂)).symm
  have hres_mul : ((TauCeti.tensorPow L d₁).obj ⊗ (TauCeti.tensorPow L d₂).obj).presheaf.map j.op
      (mulSections _ _ ⊤ s₁ s₂) = mulSections _ _ (W0_ext ep)
        ((TauCeti.tensorPow L d₁).obj.presheaf.map j.op s₁)
        ((TauCeti.tensorPow L d₂).obj.presheaf.map j.op s₂) := by
    have h1 := Scheme.Modules.map_tmulRight (TauCeti.tensorPow L d₁).obj j s₂ s₁
    have h2 : mulSections (TauCeti.tensorPow L d₁).obj (TauCeti.tensorPow L d₂).obj ⊤ s₁ s₂ =
        Scheme.Modules.tmulRight (TauCeti.tensorPow L d₁).obj s₂ s₁ :=
      (Scheme.Modules.tmulRight_apply (TauCeti.tensorPow L d₁).obj s₂ s₁).symm
    have h3 : mulSections (TauCeti.tensorPow L d₁).obj (TauCeti.tensorPow L d₂).obj (W0_ext ep)
          ((TauCeti.tensorPow L d₁).obj.presheaf.map j.op s₁)
          ((TauCeti.tensorPow L d₂).obj.presheaf.map j.op s₂) =
        Scheme.Modules.tmulRight (TauCeti.tensorPow L d₁).obj
          ((TauCeti.tensorPow L d₂).obj.presheaf.map j.op s₂)
          ((TauCeti.tensorPow L d₁).obj.presheaf.map j.op s₁) :=
      (Scheme.Modules.tmulRight_apply (TauCeti.tensorPow L d₁).obj _ _).symm
    rw [h2, h3]; exact h1
  have hr : extractRatio_W0_ext ep (d₁ + d₂) (φ.app ⊤ (mulSections _ _ ⊤ s₁ s₂)) =
      extractRatio_W0_ext ep d₁ s₁ * extractRatio_W0_ext ep d₂ s₂ := by
    rw [extractRatio_W0_ext_eq_iff]
    change (TauCeti.tensorPow L (d₁ + d₂)).obj.presheaf.map j.op (φ.app ⊤ (mulSections _ _ ⊤ s₁ s₂)) = _
    have hmap_smul : Scheme.Modules.Hom.app φ (W0_ext ep)
        ((extractRatio_W0_ext ep d₁ s₁ * extractRatio_W0_ext ep d₂ s₂) •
          mulSections (TauCeti.tensorPow L d₁).obj (TauCeti.tensorPow L d₂).obj (W0_ext ep)
            (sectionTensorPow L d₁ (g1_W0_ext ep)) (sectionTensorPow L d₂ (g1_W0_ext ep))) =
        (extractRatio_W0_ext ep d₁ s₁ * extractRatio_W0_ext ep d₂ s₂) •
          Scheme.Modules.Hom.app φ (W0_ext ep)
            (mulSections (TauCeti.tensorPow L d₁).obj (TauCeti.tensorPow L d₂).obj (W0_ext ep)
              (sectionTensorPow L d₁ (g1_W0_ext ep)) (sectionTensorPow L d₂ (g1_W0_ext ep))) :=
      (φ.val.app (op (W0_ext ep))).hom.map_smul _ _
    rw [hnat, hres_mul, extractRatio_W0_ext_spec, extractRatio_W0_ext_spec,
      mulSections_smul_left, mulSections_smul_right, smul_smul, hmap_smul,
      tensorPowAddIso_inv_mulSections_sectionTensorPow]
  change qO_V0_ext ep (extractRatio_W0_ext ep (d₁ + d₂) _) * denomQ0_ext ep ^ (d₁ + d₂) =
    (qO_V0_ext ep (extractRatio_W0_ext ep d₁ s₁) * denomQ0_ext ep ^ d₁) *
      (qO_V0_ext ep (extractRatio_W0_ext ep d₂ s₂) * denomQ0_ext ep ^ d₂)
  rw [hr, map_mul, pow_add]; ring

end GlobalQExp

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
