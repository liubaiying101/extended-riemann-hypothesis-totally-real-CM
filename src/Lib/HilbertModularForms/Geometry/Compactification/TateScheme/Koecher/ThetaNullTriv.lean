module

public import Lib.HilbertModularForms.Geometry.Engine.HyperplaneBundleBridge
public import Lib.HilbertModularForms.Geometry.Engine.OpenImmersionAmple
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaJointHolomorphic
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.TensorPowEval
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus

/-!
# Analytic Trivialisation `e_can(τ)` of the Weight-`1/2` Theta-Null Line Bundle `L₀`

For a morphism `π : S ⟶ ProjSpace T` and `L₀ := (InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T)`,
any `ℂ`-point `q : Spec (.of ℂ) ⟶ S` with homogeneous coordinates
`hθ : ((ProjSpace.hyperplaneBundle T).pull π).IsHomogeneousCoords q θ` determines:

1. `thetaNullCoordSection π s`: global pullback of the `s`-th projective coordinate section of `𝒪(1)`.
2. `thetaNullFiberBasis π q hθ`: the unique nonzero analytic basis vector `e_can` of `q^* L₀`
   satisfying `thetaNullFiberCoord π q j = θ j • e_can` for all `j : T`.
3. `thetaNullFiberIso π q hθ : 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ≅ (InvertibleSheaf.pullback q).obj L₀`,
   `thetaNullCanPowSection π q hθ k`, and `pullback_sectionTensorPow_thetaNullCoord`.
4. Specialization to `RMConcreteFamily`: `rmThetaNullProj X`, `rmThetaNullLine X`, and
   `rmThetaNull_isHomogeneousCoords(_over)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.LineBundle New.PointFn New.Variety
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section ProjSpaceCoord

/-- Global coordinate section `X_s` of `𝒪(1) = projSpaceTwistingSheafOne T` on `ProjSpace T`. -/
def projSpaceCoordSection (T : Type) (s : T) :
    Γ((projSpaceTwistingSheafOne T).obj, ⊤) :=
  letI := MvPolynomial.gradedAlgebra (R := ℤ) (σ := T)
  Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule.{0} T ℤ)
    Nat.cast_one ⊤ ⟨MvPolynomial.X s, ProjSpace.X_mem_homogeneousSubmodule s⟩

lemma nonvanishingLocus_projSpaceCoordSection (T : Type) (s : T) :
    (projSpaceTwistingSheafOne T).obj.nonvanishingLocus (projSpaceCoordSection T s) =
      (ProjSpace.hyperplaneBundle T).opens s := by
  let := MvPolynomial.gradedAlgebra (R := ℤ) (σ := T)
  have : TauCeti.SheafOfModules.IsInvertible
      (R := (Proj (MvPolynomial.homogeneousSubmodule.{0} T ℤ)).ringCatSheaf)
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule.{0} T ℤ) (1 : ℕ)) :=
    (projSpaceTwistingSheafOne T).property
  change (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule.{0} T ℤ) (1 : ℕ)).nonvanishingLocus
      (Proj.toTwistingSheaf _ rfl ⊤ ⟨MvPolynomial.X s, _⟩) = _
  rw [Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf (fun k : T ↦ MvPolynomial.X k)
    (fun k ↦ ProjSpace.X_mem_homogeneousSubmodule k) (ProjSpace.hyperplaneBundle T).cover
    1 ⟨MvPolynomial.X s, ProjSpace.X_mem_homogeneousSubmodule s⟩]
  rfl

/-- Over the standard chart `D₊(X_s)`, `X_j = (X_j / X_s) • X_s` in `𝒪(1)`. -/
lemma projSpaceCoordSection_rel_on_opens (T : Type) (s j : T) :
    let U := (ProjSpace.hyperplaneBundle T).opens s
    let c : Γ(ProjSpace T, U) := ProjSpace.coordSection s j
    (projSpaceTwistingSheafOne T).obj.presheaf.map (homOfLE le_top : U ⟶ ⊤).op
        (projSpaceCoordSection T j) =
      c • (projSpaceTwistingSheafOne T).obj.presheaf.map (homOfLE le_top : U ⟶ ⊤).op
          (projSpaceCoordSection T s) := by
  intro U c
  let := MvPolynomial.gradedAlgebra (R := ℤ) (σ := T)
  refine Proj.twistingSheaf.ext fun x ↦ ?_
  change (Proj.toTwistingSheaf _ Nat.cast_one U ⟨MvPolynomial.X j, _⟩).val x =
    (c • Proj.toTwistingSheaf _ Nat.cast_one U ⟨MvPolynomial.X s, _⟩).val x
  rw [Proj.twistingSheaf.smul_apply, Proj.toTwistingSheaf_apply_apply,
    Proj.toTwistingSheaf_apply_apply]
  have hcoord : (c.val x).val =
      Localization.mk (MvPolynomial.X (R := ℤ) j ^ 1) ⟨MvPolynomial.X (R := ℤ) s ^ 1,
        fun h ↦ x.2 (x.1.isPrime.mem_of_pow_mem 1 h)⟩ := rfl
  erw [hcoord, Localization.mk_mul]
  refine (Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)).symm
  dsimp only
  simp only [pow_one, OneMemClass.coe_one, mul_one, one_mul, mul_comm]

end ProjSpaceCoord

section AbstractThetaNullTriv

variable {S : Scheme.{0}} {T : Type}

/-- Global `s`-th theta-coordinate section on `S` pulled back from `𝒪(1)` along `π : S ⟶ ProjSpace T`. -/
def thetaNullCoordSection (π : S ⟶ ProjSpace T) (s : T) :
    Γ(((InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T)).obj, ⊤) :=
  π.pullbackSectionsLE (projSpaceTwistingSheafOne T).obj ⊤ ⊤ (by simp) (projSpaceCoordSection T s)

lemma nonvanishingLocus_thetaNullCoordSection (π : S ⟶ ProjSpace T) (s : T) :
    ((InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T)).obj.nonvanishingLocus
        (thetaNullCoordSection π s) =
      π ⁻¹ᵁ (ProjSpace.hyperplaneBundle T).opens s := by
  dsimp only [thetaNullCoordSection]
  exact (π.nonvanishingLocus_pullbackSectionsLE (by simp) (projSpaceCoordSection T s)).trans <| by
    rw [nonvanishingLocus_projSpaceCoordSection, top_inf_eq]

/-- Pullback of `thetaNullCoordSection π s` to `Spec (.of ℂ)` along `q : Spec (.of ℂ) ⟶ S`. -/
def thetaNullFiberCoord (π : S ⟶ ProjSpace T) (q : Spec (.of ℂ) ⟶ S) (s : T) :
    Γ(((InvertibleSheaf.pullback q).obj
      ((InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T))).obj, ⊤) :=
  q.pullbackSectionsLE ((InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T)).obj
    ⊤ ⊤ (by simp) (thetaNullCoordSection π s)

lemma thetaNullFiberCoord_ne_zero (π : S ⟶ ProjSpace T) (q : Spec (.of ℂ) ⟶ S)
    {θ : T → ℂ} (hθ : ((ProjSpace.hyperplaneBundle T).pull π).IsHomogeneousCoords q θ)
    {s : T} (hs : θ s ≠ 0) :
    thetaNullFiberCoord π q s ≠ 0 := by
  let L₀ := (InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T)
  have hland : New.LandsIn q (π ⁻¹ᵁ (ProjSpace.hyperplaneBundle T).opens s) :=
    (hθ s).1.mpr hs.isUnit
  have hnv : ((Scheme.Modules.pullback q).obj L₀.obj).nonvanishingLocus
      (thetaNullFiberCoord π q s) = ⊤ := by
    dsimp only [thetaNullFiberCoord]
    rw [q.nonvanishingLocus_pullbackSectionsLE (by simp) (thetaNullCoordSection π s),
      nonvanishingLocus_thetaNullCoordSection, top_inf_eq]
    exact (landsIn_iff_preimage_eq_top q _).mp hland
  intro h0
  erw [h0, Scheme.Modules.nonvanishingLocus_zero] at hnv
  have hmem : (IsLocalRing.closedPoint ℂ : Spec (.of ℂ)) ∈ (⊥ : (Spec (.of ℂ)).Opens) := by
    rw [hnv]; trivial
  exact hmem

/-- Ratio identity in the complex fiber `q^* L₀`: whenever `θ s ≠ 0`,
`q^* θ_j = (θ j * (θ s)⁻¹) • q^* θ_s`. -/
lemma thetaNullFiberCoord_rel (π : S ⟶ ProjSpace T) (q : Spec (.of ℂ) ⟶ S)
    {θ : T → ℂ} (hθ : ((ProjSpace.hyperplaneBundle T).pull π).IsHomogeneousCoords q θ)
    {s : T} (hs : θ s ≠ 0) (j : T) :
    let L₀ := (InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T)
    letI : Module ℂ Γ(((InvertibleSheaf.pullback q).obj L₀).obj, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    thetaNullFiberCoord π q j = (θ j * (θ s)⁻¹) • thetaNullFiberCoord π q s := by
  intro L₀
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback q).obj L₀).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  let U := (ProjSpace.hyperplaneBundle T).opens s
  let W := π ⁻¹ᵁ U
  have hland : New.LandsIn q W := (hθ s).1.mpr hs.isUnit
  have hland_π : New.LandsIn (q ≫ π) U := New.landsIn_preimage.mp hland
  have hle : (⊤ : (Spec (.of ℂ)).Opens) ≤ q ⁻¹ᵁ W := ((landsIn_iff_preimage_eq_top q W).mp hland).ge
  have hle_π : (⊤ : (Spec (.of ℂ)).Opens) ≤ (q ≫ π) ⁻¹ᵁ U :=
    ((landsIn_iff_preimage_eq_top (q ≫ π) U).mp hland_π).ge
  have hW_rel : L₀.obj.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (thetaNullCoordSection π j) =
      ((π.appLE U W le_rfl).hom (ProjSpace.coordSection s j)) •
        L₀.obj.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (thetaNullCoordSection π s) := by
    have h1 (k : T) : L₀.obj.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (thetaNullCoordSection π k) =
        π.pullbackSectionsLE (projSpaceTwistingSheafOne T).obj U W le_rfl
          ((projSpaceTwistingSheafOne T).obj.presheaf.map (homOfLE le_top : U ⟶ ⊤).op
            (projSpaceCoordSection T k)) :=
      (Scheme.Hom.presheaf_map_pullbackSectionsLE π (projSpaceTwistingSheafOne T).obj
        ⊤ ⊤ (by simp) (homOfLE le_top : W ⟶ ⊤) (projSpaceCoordSection T k)).trans
        (Scheme.Hom.pullbackSectionsLE_map π (projSpaceTwistingSheafOne T).obj
          ⊤ W (by simp) (homOfLE le_top : U ⟶ ⊤) le_rfl (projSpaceCoordSection T k)).symm
    rw [h1 j, h1 s, projSpaceCoordSection_rel_on_opens T s j]
    erw [map_smulₛₗ]
    rfl
  have hpb_eq (k : T) : thetaNullFiberCoord π q k =
      q.pullbackSectionsLE L₀.obj W ⊤ hle
        (L₀.obj.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (thetaNullCoordSection π k)) :=
    (Scheme.Hom.pullbackSectionsLE_map q L₀.obj ⊤ ⊤ (by simp) (homOfLE le_top : W ⟶ ⊤) hle
      (thetaNullCoordSection π k)).symm
  have happ : (q.appLE W ⊤ hle).hom ((π.appLE U W le_rfl).hom (ProjSpace.coordSection s j)) =
      Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ)) (θ j * (θ s)⁻¹) := by
    have hcomp := ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_comp_appLE q π U W ⊤ le_rfl hle) (ProjSpace.coordSection s j)
    have hval : ofSection (ProjSpace.coordSection s j) (.of ℂ) (q ≫ π) = θ j * (θ s)⁻¹ := by
      have ht : ofSection (ProjSpace.coordSection s j) (.of ℂ) (q ≫ π) =
          θ j * Ring.inverse (θ s) := hθ.transition_eq_mul_inverse hs.isUnit j
      simpa only [Ring.inverse_eq_inv'] using ht
    have hspec : ((q ≫ π).appLE U ⊤ hle_π).hom (ProjSpace.coordSection s j) =
        toSpecℂ ⊤ (ofSection (ProjSpace.coordSection s j) (.of ℂ) (q ≫ π)) := by
      have h1 := toSpecℂ_ofSection (q ≫ π) hland_π (ProjSpace.coordSection s j)
      have h2 := congrArg (fun x ↦ ((Spec (.of ℂ)).presheaf.map (homOfLE hle_π).op).hom x) h1
      change ((Spec (.of ℂ)).presheaf.map (homOfLE hle_π).op).hom
          (((Spec (.of ℂ)).presheaf.map (homOfLE le_top).op).hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom _)) =
        ((q ≫ π).appLE U ⊤ hle_π).hom (ProjSpace.coordSection s j) at h2
      rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp,
        Subsingleton.elim (homOfLE (le_trans hle_π le_top)) (homOfLE le_top)] at h2
      exact h2.symm
    exact hcomp.trans (hspec.trans (by rw [hval, ← baseRingToGlobalSections_specC]))
  rw [hpb_eq j, hW_rel, map_smulₛₗ, ← hpb_eq s, happ]
  erw [← Scheme.Modules.base_smul_globalSections]

/-- Canonical analytic basis vector `e_can ∈ Γ(q^* L₀, ⊤)` determined by `θ : T → ℂ`,
characterized uniquely by `thetaNullFiberCoord π q j = θ j • e_can` for all `j : T`. -/
def thetaNullFiberBasis (π : S ⟶ ProjSpace T) (q : Spec (.of ℂ) ⟶ S)
    {θ : T → ℂ} (hθ : ((ProjSpace.hyperplaneBundle T).pull π).IsHomogeneousCoords q θ) :
    Γ(((InvertibleSheaf.pullback q).obj
      ((InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T))).obj, ⊤) :=
  letI : Module ℂ Γ(((InvertibleSheaf.pullback q).obj
      ((InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T))).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  let s₀ : T := hθ.exists_ne_zero.choose
  (θ s₀)⁻¹ • thetaNullFiberCoord π q s₀

/-- Defining property of `thetaNullFiberBasis`: every coordinate section pulls back to `θ j • e_can`. -/
theorem thetaNullFiberCoord_eq_smul_basis (π : S ⟶ ProjSpace T) (q : Spec (.of ℂ) ⟶ S)
    {θ : T → ℂ} (hθ : ((ProjSpace.hyperplaneBundle T).pull π).IsHomogeneousCoords q θ) (j : T) :
    letI : Module ℂ Γ(((InvertibleSheaf.pullback q).obj
        ((InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T))).obj, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    thetaNullFiberCoord π q j = θ j • thetaNullFiberBasis π q hθ := by
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback q).obj
      ((InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T))).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  let s₀ : T := hθ.exists_ne_zero.choose
  have hs₀ : θ s₀ ≠ 0 := hθ.exists_ne_zero.choose_spec
  dsimp only [thetaNullFiberBasis]
  rw [smul_smul]
  exact thetaNullFiberCoord_rel π q hθ hs₀ j

theorem thetaNullFiberBasis_ne_zero (π : S ⟶ ProjSpace T) (q : Spec (.of ℂ) ⟶ S)
    {θ : T → ℂ} (hθ : ((ProjSpace.hyperplaneBundle T).pull π).IsHomogeneousCoords q θ) :
    thetaNullFiberBasis π q hθ ≠ 0 := by
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback q).obj
      ((InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T))).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  let s₀ : T := hθ.exists_ne_zero.choose
  have hs₀ : θ s₀ ≠ 0 := hθ.exists_ne_zero.choose_spec
  intro h0
  have h1 := thetaNullFiberCoord_eq_smul_basis π q hθ s₀
  rw [h0, smul_zero] at h1
  exact thetaNullFiberCoord_ne_zero π q hθ hs₀ h1

/-- Canonical analytic trivialisation `𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ≅ q^* L₀` sending `1 ↦ e_can`. -/
def thetaNullFiberIso (π : S ⟶ ProjSpace T) (q : Spec (.of ℂ) ⟶ S)
    {θ : T → ℂ} (hθ : ((ProjSpace.hyperplaneBundle T).pull π).IsHomogeneousCoords q θ) :
    𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ≅
      (InvertibleSheaf.pullback q).obj
        ((InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T)) :=
  let Lq := (InvertibleSheaf.pullback q).obj
    ((InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T))
  let φ : 𝟙_ (Spec (.of ℂ)).Modules ⟶ Lq.obj :=
    Lq.obj.unitHomEquiv.symm (Lq.obj.sectionsEquivTop.symm (thetaNullFiberBasis π q hθ))
  have h_iso : IsIso φ :=
    isIso_unitHomEquiv_symm_of_ne_zero Lq (thetaNullFiberBasis π q hθ)
      (thetaNullFiberBasis_ne_zero π q hθ)
  ObjectProperty.isoMk _ (@asIso _ _ _ _ _ h_iso)

/-- Canonical basis section `e_can^{⊗ k}` inside `Γ(q^* (L₀^{⊗ k}), ⊤)`. -/
def thetaNullCanPowSection (π : S ⟶ ProjSpace T) (q : Spec (.of ℂ) ⟶ S)
    {θ : T → ℂ} (hθ : ((ProjSpace.hyperplaneBundle T).pull π).IsHomogeneousCoords q θ) (k : ℕ) :
    Γ(((InvertibleSheaf.pullback q).obj
      (TauCeti.tensorPow ((InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T)) k)).obj, ⊤) :=
  let L₀ := (InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T)
  (monoidalTensorPowIso (InvertibleSheaf.pullback q) L₀ k).inv.hom.app ⊤
    (sectionTensorPow ((InvertibleSheaf.pullback q).obj L₀) k (thetaNullFiberBasis π q hθ))

lemma sectionTensorPow_smul_ring {X : Scheme.{0}} (L : InvertibleSheaf X) (k : ℕ)
    {W : X.Opens} (a : Γ(X, W)) (σ : Γ(L.obj, W)) :
    sectionTensorPow L k (a • σ) = a ^ k • sectionTensorPow L k σ := by
  induction k with
  | zero =>
    rw [sectionTensorPow_zero, sectionTensorPow_zero, pow_zero]
    change (1 : Γ(X, W)) = (1 : Γ(X, W)) • (1 : Γ(X, W))
    rw [smul_eq_mul, one_mul]
  | succ k ih =>
    rw [sectionTensorPow_succ, sectionTensorPow_succ, ih,
      Scheme.Modules.tmulRight_apply, Scheme.Modules.tmulRight_apply]
    let x : (Scheme.Modules.sectionsFunctor W).obj L.obj := σ
    let y : (Scheme.Modules.sectionsFunctor W).obj (TauCeti.tensorPow L k).obj :=
      sectionTensorPow L k σ
    change (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L.obj
        (TauCeti.tensorPow L k).obj) ((a • x) ⊗ₜ[Γ(X, W)] (a ^ k • y)) =
      a ^ (k + 1) • (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L.obj
        (TauCeti.tensorPow L k).obj) (x ⊗ₜ[Γ(X, W)] y)
    rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, _root_.map_smul, pow_succ]

lemma sectionTensorPow_baseSmul_specC (L : InvertibleSheaf (Spec (.of ℂ))) (k : ℕ) (c : ℂ)
    (σ : Γ(L.obj, ⊤)) :
    letI : Module ℂ Γ(L.obj, ⊤) := Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) L.obj
    letI : Module ℂ Γ((TauCeti.tensorPow L k).obj, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) (TauCeti.tensorPow L k).obj
    sectionTensorPow L k (c • σ) = c ^ k • sectionTensorPow L k σ := by
  let _ : Module ℂ Γ(L.obj, ⊤) := Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) L.obj
  let _ : Module ℂ Γ((TauCeti.tensorPow L k).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) (TauCeti.tensorPow L k).obj
  rw [Scheme.Modules.base_smul_globalSections ℂ (Spec (.of ℂ)) L.obj c σ,
    sectionTensorPow_smul_ring L k (Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ)) c) σ,
    ← map_pow, ← Scheme.Modules.base_smul_globalSections]

/-- In the fiber `q^* (L₀^{⊗ k})`, the pullback of `(thetaNullCoordSection π j)^{⊗ k}` equals
`(θ j)^k • thetaNullCanPowSection π q hθ k`. -/
theorem pullback_sectionTensorPow_thetaNullCoord (π : S ⟶ ProjSpace T) (q : Spec (.of ℂ) ⟶ S)
    {θ : T → ℂ} (hθ : ((ProjSpace.hyperplaneBundle T).pull π).IsHomogeneousCoords q θ)
    (k : ℕ) (j : T) :
    let L₀ := (InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T)
    letI : Module ℂ Γ(((InvertibleSheaf.pullback q).obj (TauCeti.tensorPow L₀ k)).obj, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    q.pullbackSectionsLE (TauCeti.tensorPow L₀ k).obj ⊤ ⊤ (by simp)
        (sectionTensorPow L₀ k (thetaNullCoordSection π j)) =
      (θ j) ^ k • thetaNullCanPowSection π q hθ k := by
  intro L₀
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback q).obj (TauCeti.tensorPow L₀ k)).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  let m := monoidalTensorPowIso (InvertibleSheaf.pullback q) L₀ k
  have h1 := monoidalTensorPowIso_pullback_sectionTensorPow q L₀ k (U := ⊤) (V := ⊤) (by simp)
    (thetaNullCoordSection π j)
  have h2 := congrArg (m.inv.hom.app ⊤) h1
  let x : Γ(((InvertibleSheaf.pullback q).obj (TauCeti.tensorPow L₀ k)).obj, ⊤) :=
    q.pullbackSectionsLE (TauCeti.tensorPow L₀ k).obj ⊤ ⊤ (by simp)
      (sectionTensorPow L₀ k (thetaNullCoordSection π j))
  have hcancel : m.inv.hom.app ⊤ (m.hom.hom.app ⊤ x) = x := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
    have hcomp : m.hom.hom ≫ m.inv.hom = 𝟙 _ := by
      change (m.hom ≫ m.inv).hom = _; rw [m.hom_inv_id]; rfl
    rw [hcomp, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  rw [hcancel] at h2
  change x = _
  rw [h2]
  change m.inv.hom.app ⊤ (sectionTensorPow ((InvertibleSheaf.pullback q).obj L₀) k
      (thetaNullFiberCoord π q j)) = _
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback q).obj L₀).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  let _ : Module ℂ Γ((TauCeti.tensorPow ((InvertibleSheaf.pullback q).obj L₀) k).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  rw [thetaNullFiberCoord_eq_smul_basis π q hθ j,
    sectionTensorPow_baseSmul_specC ((InvertibleSheaf.pullback q).obj L₀) k (θ j),
    Scheme.Modules.base_smul_globalSections, m.inv.hom.app_smul,
    ← Scheme.Modules.base_smul_globalSections]
  rfl

end AbstractThetaNullTriv

section RMThetaNullSpecialization

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

/-- The theta-null map `X.U_ab ⟶ ProjSpace (RMLevelIndex P e (r * r * n))` on `X.U_ab`. -/
abbrev rmThetaNullProj (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    X.U_ab.toScheme ⟶ ProjSpace (RMLevelIndex P e (r * r * n)) :=
  X.U_ab.ι ≫ (C.proj 0).left ≫ Limits.prod.fst

/-- The weight-`1/2` theta-null line bundle `L₀` on `X.U_ab`. -/
abbrev rmThetaNullLine (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    InvertibleSheaf X.U_ab.toScheme :=
  (InvertibleSheaf.pullback (rmThetaNullProj X)).obj
    (projSpaceTwistingSheafOne (RMLevelIndex P e (r * r * n)))

/-- At `X.ηU τ`, the theta-null bundle has homogeneous coordinates `rmLevelThetaCoord P e n r τ · 0`. -/
lemma rmThetaNull_isHomogeneousCoords (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) :
    ((ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n))).pull
      (rmThetaNullProj X)).IsHomogeneousCoords (X.ηU τ)
      (fun s ↦ rmLevelThetaCoord P e n r τ s 0) := by
  have h0 : ((levelCoordBundle C 0).pull X.U_ab.ι).IsHomogeneousCoords (X.ηU τ)
      (fun k ↦ rmLevelThetaCoord P e n r τ k 0) := by
    rw [← X.σ_pull 0, IsHomogeneousCoords.pull_iff]
    have hpt : X.ηU τ ≫ (X.σ 0).left =
        ((X.u τ).expMap 0).left ≫ ((Over.mapPullbackAdj (X.ηU τ)).counit.app X.A_U).left := by
      have h := congrArg CommaMorphism.left (X.σ_at 0 τ)
      rw [rmLevelLift_zero,
        (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pointEquiv_apply] at h
      exact h
    rw [hpt]
    exact (X.u_theta τ).hasFieldCoords 0
  simpa only [levelCoordBundle, LineBundle.pull_comp, Category.assoc] using h0

/-- Pullback of `rmThetaNull_isHomogeneousCoords` to any scheme `S'` along `f : S' ⟶ X.U_ab`
and a complex lift `η` with `η ≫ f = X.ηU τ`. -/
lemma rmThetaNull_isHomogeneousCoords_over (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' : Scheme.{0}} (f : S' ⟶ X.U_ab.toScheme) (η : Spec (.of ℂ) ⟶ S')
    {τ : HilbertHalfSpace F} (hηf : η ≫ f = X.ηU τ) :
    ((ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n))).pull
      (f ≫ rmThetaNullProj X)).IsHomogeneousCoords η
      (fun s ↦ rmLevelThetaCoord P e n r τ s 0) := by
  change (((ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n))).pull
    (rmThetaNullProj X)).pull f).IsHomogeneousCoords η _
  rw [LineBundle.IsHomogeneousCoords.pull_iff, hηf]
  exact rmThetaNull_isHomogeneousCoords X τ

end RMThetaNullSpecialization

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
