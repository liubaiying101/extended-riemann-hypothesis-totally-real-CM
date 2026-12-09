module

public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Lib.HilbertModularForms.Geometry.Engine.RMThetaStructure
import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaDimension
import Lib.HilbertModularForms.Silliman.ConstTerm.RMAlgebraicityAux
import Lib.HilbertModularForms.Silliman.ConstTerm.RMTorsionGeneralFlat
import TauCeti.AlgebraicGeometry.GroupScheme.Etale
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

/-!
# Complex Fiber Automorphism Orbit Helpers

Three building blocks for `RMDiamondAlgebraicity.lean`:
1. `rm_etale_nsmul_complex`: `m • 𝟙 (X.fiber (X.ηU τ))` is étale for any `m ≠ 0`.
2. `rm_eq_of_complex_iso_pic_level`: rigidity of complex `σ`-conjugates `specMap σ ≫ X.ηU τ` under
   an additive morphism preserving `fiberBundle.picClass` and `fiberSections`.
3. `rm_sigma_lift_isogeny`: base-change of a Möbius isogeny pair `(φ, φ_dual)` along `specMap σ`
   for `σ ∈ Aut_K(ℂ)` fixing `X₁.ηU τ`, preserving `IsAdditive`, `M_ker • 𝟙`, and the `σ`-independent
   Picard identity.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section FiberAutOrbitHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Multiplication by `m ≠ 0` on a complex RM fiber `X.fiber (X.ηU τ)` is étale. -/
theorem rm_etale_nsmul_complex
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) {m : ℕ} (hm : m ≠ 0) :
    Etale (m • 𝟙 (X.fiber (X.ηU τ))).left := by
  let A := X.fiber (X.ηU τ)
  have h_isog : IsIsogeny (m • 𝟙 A) := rmConcreteFamily_isIsogeny_nsmul X (X.ηU τ) hm
  let gm : addObjToGrp A ⟶ addObjToGrp A := isAdditiveToGrpHom (m • 𝟙 A)
  have : Flat gm.hom.hom.left := by change Flat (m • 𝟙 A).left; infer_instance
  have : AlgebraicGeometry.Surjective gm.hom.hom.left := by
    change AlgebraicGeometry.Surjective (m • 𝟙 A).left; infer_instance
  have : IsFinite gm.hom.hom.left := by change IsFinite (m • 𝟙 A).left; infer_instance
  have : QuasiCompact gm.hom.hom.left := inferInstance
  suffices hK : Etale (kernel gm).X.hom from (Grp.etale_iff_etale_kernel gm).2 hK
  let Gℂ : Over (Spec (.of ℂ)) := (Over.pullback (X.ηU τ)).obj (rmMTorsion X hm).toOver
  have h_et_G : Etale Gℂ.hom := rmMTorsion_baseChange_etale_of_charZero X hm (X.ηU τ)
  let h_gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)
  let ι_ℂ : Gℂ ⟶ A := (Over.pullback (X.ηU τ)).map (rmMTorsionι X hm)
  have h_mono_ι : Mono ι_ℂ := by
    have := mono_rmMTorsionι X hm
    exact (Over.pullback (X.ηU τ)).map_mono (rmMTorsionι X hm)
  have h_mι : ι_ℂ ≫ (m • 𝟙 A) = 0 := by
    rw [comp_nsmul, Category.comp_id]
    apply h_gbc.pointEquiv.injective
    rw [map_nsmul, map_zero]
    have h1 : h_gbc.pointEquiv ι_ℂ =
        ((Over.mapPullbackAdj (X.ηU τ)).counit.app (rmMTorsion X hm).toOver) ≫
          rmMTorsionι X hm := by
      apply OverMorphism.ext; simp [ι_ℂ, IsGroupBaseChange.pointEquiv_apply]
    rw [h1, ← comp_nsmul, rmMTorsionι_nsmul X hm, AddMonObj.comp_zero]
  have h_pb := TauCeti.GroupScheme.isPullback_kernel_hom gm
  let kι : (kernel gm).X ⟶ A := (kernel.ι gm).hom.hom
  let f : Gℂ ⟶ (kernel gm).X :=
    h_pb.lift ι_ℂ (toUnit Gℂ) (by
      change ι_ℂ ≫ (m • 𝟙 A) = toUnit Gℂ ≫ AddMonObj.zero (X := A)
      rw [h_mι]; exact (AddMonObj.comp_zero _).symm)
  have hf_comp : f ≫ kι = ι_ℂ := h_pb.lift_fst _ _ _
  have h_k_nsmul : m • kι = 0 := by
    have hk := congrArg (fun k : kernel gm ⟶ addObjToGrp A ↦ k.hom.hom) (kernel.condition gm)
    have hk' : kι ≫ (m • 𝟙 A) = toUnit (kernel gm).X ≫ AddMonObj.zero (X := A) := hk
    rw [comp_nsmul, Category.comp_id] at hk'
    exact hk'
  let g : (kernel gm).X ⟶ Gℂ :=
    ((Over.mapPullbackAdj (X.ηU τ)).homEquiv _ _)
      (rmMTorsionLift X hm (h_gbc.pointEquiv kι) (by rw [← map_nsmul, h_k_nsmul, map_zero]))
  have hg_comp : g ≫ ι_ℂ = kι := by
    apply h_gbc.pointEquiv.injective
    have haux : h_gbc.pointEquiv (g ≫ ι_ℂ) =
        ((Over.mapPullbackAdj (X.ηU τ)).homEquiv _ _).symm g ≫ rmMTorsionι X hm := by
      apply OverMorphism.ext
      simp [ι_ℂ, IsGroupBaseChange.pointEquiv_apply, Adjunction.homEquiv_symm_apply]
    rw [haux]; dsimp only [g]; erw [Equiv.symm_apply_apply]
    exact rmMTorsionLift_comp X hm _ _
  have h_mono_k : Mono kι := (Grp.forget _).map_mono (kernel.ι gm)
  have hfg : f ≫ g = 𝟙 Gℂ := (cancel_mono ι_ℂ).1 (by rw [Category.assoc, hg_comp, hf_comp, Category.id_comp])
  have hgf : g ≫ f = 𝟙 (kernel gm).X :=
    (cancel_mono kι).1 (by rw [Category.assoc, hf_comp, hg_comp, Category.id_comp])
  have : IsIso g.left :=
    ⟨⟨f.left, by rw [← Over.comp_left, hgf]; rfl, by rw [← Over.comp_left, hfg]; rfl⟩⟩
  have h_et_comp : Etale (g.left ≫ Gℂ.hom) :=
    MorphismProperty.comp_mem @Etale g.left Gℂ.hom inferInstance h_et_G
  simpa [Over.w g] using h_et_comp

/-- Rigidity of `σ`-conjugates `specMap σ ≫ X.ηU τ`: an additive morphism `j` between their fibers
preserving `fiberBundle.picClass` and all `fiberSections` forces equality of the two `ℂ`-points. -/
theorem rm_eq_of_complex_iso_pic_level
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    {C : RMLevelClosure P he hn hr hr1 i ιO} (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) {K : Subfield ℂ} (hK_O : ∀ c : O, ιO c ∈ K)
    (σ₁ σ₂ : ℂ ≃ₐ[K] ℂ)
    (j : X.fiber (specMap σ₁.toRingHom ≫ X.ηU τ) ⟶ X.fiber (specMap σ₂.toRingHom ≫ X.ηU τ))
    [IsAdditive j]
    (h_cls : (X.fiberBundle (specMap σ₁.toRingHom ≫ X.ηU τ)).picClass =
      (X.fiberBundle (specMap σ₂.toRingHom ≫ X.ηU τ)).picClass.pull j.left)
    (h_sec : ∀ ω : RMLevelIndex P e (r ^ i * (r * r * n)),
      X.fiberSections (specMap σ₁.toRingHom ≫ X.ηU τ) ω ≫ j =
        X.fiberSections (specMap σ₂.toRingHom ≫ X.ηU τ) ω) :
    specMap σ₁.toRingHom ≫ X.ηU τ = specMap σ₂.toRingHom ≫ X.ηU τ := by
  let y₁ := specMap σ₁.toRingHom ≫ X.ηU τ
  let y₂ := specMap σ₂.toRingHom ≫ X.ηU τ
  have h_struct (σ : ℂ ≃ₐ[K] ℂ) :
      (specMap σ.toRingHom ≫ X.ηU τ) ≫ X.U_ab.ι ≫ C.scheme.hom = Spec.map (CommRingCat.ofHom ιO) := by
    rw [Category.assoc, ← Category.assoc (X.ηU τ), X.ηU_eq, (C.point τ).w]
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom ιO) = _
    rw [← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; ext c
    exact σ.commutes ⟨ιO c, hK_O c⟩
  have h_base : y₁ ≫ X.U_ab.ι ≫ C.scheme.hom = y₂ ≫ X.U_ab.ι ≫ C.scheme.hom :=
    (h_struct σ₁).trans (h_struct σ₂).symm
  have h_arc : ValuativeArc.genericPt (O := ℂ) ≫ X.ηU τ = X.ηU τ := by
    simp [ValuativeArc.genericPt_eq, specMap]
  have h_rig := rm_hasSpanningCoords_of_arc P he hn hr hr1 i ιO hT X h_arc σ₁.toRingHom
  have h_rig_eq : ∀ (t : Spec (.of ℂ) ⟶ X.U_ab.toScheme) (_ : t = y₁),
      (HasConstFunctions (X.fiber t).hom ∧
        Submodule.span ℂ (Set.range (coordSection
          (X.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) t).isPullback).isLinearSystem)) = ⊤) →
      HasConstFunctions (X.fiber y₁).hom ∧
        Submodule.span ℂ (Set.range (coordSection
          (X.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) y₁).isPullback).isLinearSystem)) = ⊤ := by
    rintro _ rfl h; exact h
  obtain ⟨h_const, h_span⟩ := h_rig_eq (𝟙 (Spec (.of ℂ)) ≫ y₁) (Category.id_comp y₁)
    (h_rig (𝟙 (Spec (.of ℂ))))
  obtain ⟨_, h_theta₁⟩ := exists_rm_isThetaStructure P he hn hr hr1 i ιO hT X y₁
    (isGroupBaseChange_counit (O := 𝓞 F) y₁)
  obtain ⟨_, h_theta₂⟩ := exists_rm_isThetaStructure P he hn hr hr1 i ιO hT X y₂
    (isGroupBaseChange_counit (O := 𝓞 F) y₂)
  have h_odd : Odd (Nat.card (RMLevelIndex P e (r * r * n))) := by
    have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
    obtain ⟨e1⟩ := nonempty_rmDualTorsion_addEquiv_prod P he hN0 τ
    rw [← Nat.card_congr e1.toEquiv, card_rmDualTorsion P he hN0 τ]
    exact (((hr.mul hr).mul hn).pow.mul (odd_polDegree_of_isOddPolChoice he)).pow
  have h_pull : (X.fiberBundle y₂).pull j.left = X.fiberBundle y₁ :=
    h_theta₁.pull_eq_of_picClass_eq h_const h_span h_theta₂ h_odd j (fun _ ↦ h_sec _) h_cls
  refine rm_eq_of_level_coords_eq P he hn hr hr1 i ιO X y₁ y₂ h_base fun ω ↦ ?_
  have h_coord (z' : Spec (.of ℂ) ⟶ X.U_ab.toScheme) :
      X.N_U.pull (z' ≫ (X.σ ω).left) = (X.fiberBundle z').pull (X.fiberSections z' ω).left := by
    rw [RMConcreteFamily.fiberBundle, ← LineBundle.pull_comp]
    dsimp only [RMConcreteFamily.fiberSections]
    rw [(isGroupBaseChange_counit (O := 𝓞 F) z').pullSection_comp (X.σ ω)]
  rw [h_coord y₁, h_coord y₂, ← h_pull, ← LineBundle.pull_comp, ← Over.comp_left, h_sec ω]

/-- Base-change of an `𝓞_F`-linear Möbius isogeny pair `(φ, φ_dual)` along `specMap σ` for
`σ : ℂ ≃ₐ[K] ℂ` fixing `X₁.ηU τ₁`. -/
theorem rm_sigma_lift_isogeny
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0₁ p0₂ : ℕ} {e₁ e₂ : F}
    {he₁ : IsOddPolChoice P₁ p0₁ e₁} {he₂ : IsOddPolChoice P₂ p0₂ e₂}
    {n₁ r₁ n₂ r₂ : ℕ} {hn₁ : Odd n₁} {hr₁ : Odd r₁} {hr₁_1 : 1 < r₁}
    {hn₂ : Odd n₂} {hr₂ : Odd r₂} {hr₂_1 : 1 < r₂} {i₁ i₂ : ℕ}
    [Fintype (RMLevelIndex P₁ e₁ (r₁ * r₁ * n₁))] [Finite (RMLevelIndex P₁ e₁ (r₁ ^ i₁ * (r₁ * r₁ * n₁)))]
    [Fintype (RMLevelIndex P₂ e₂ (r₂ * r₂ * n₂))] [Finite (RMLevelIndex P₂ e₂ (r₂ ^ i₂ * (r₂ * r₂ * n₂)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C₁ : RMLevelClosure P₁ he₁ hn₁ hr₁ hr₁_1 i₁ ιO}
    {C₂ : RMLevelClosure P₂ he₂ hn₂ hr₂ hr₂_1 i₂ ιO}
    (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr₁ hr₁_1 i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr₂ hr₂_1 i₂ ιO C₂)
    {τ₁ τ₂ : HilbertHalfSpace F}
    {φ : X₁.fiber (X₁.ηU τ₁) ⟶ X₂.fiber (X₂.ηU τ₂)}
    {φ_dual : X₂.fiber (X₂.ηU τ₂) ⟶ X₁.fiber (X₁.ηU τ₁)}
    [IsLinear (R := 𝓞 F) φ] [IsLinear (R := 𝓞 F) φ_dual]
    {M_ker q : ℕ} {a : 𝓞 F}
    (h_l : φ ≫ φ_dual = M_ker • 𝟙 (X₁.fiber (X₁.ηU τ₁)))
    (h_r : φ_dual ≫ φ = M_ker • 𝟙 (X₂.fiber (X₂.ηU τ₂)))
    (h_pic : (4 * q) • (X₂.fiberBundle (X₂.ηU τ₂)).picClass.pull φ.left +
        2 • (X₁.fiberBundle (X₁.ηU τ₁)).picClass.pull (a • 𝟙 (X₁.fiber (X₁.ηU τ₁))).left +
        2 • (X₁.fiberBundle (X₁.ηU τ₁)).picClass =
      2 • (X₁.fiberBundle (X₁.ηU τ₁)).picClass.pull ((a + 1) • 𝟙 (X₁.fiber (X₁.ηU τ₁))).left)
    {K : Subfield ℂ} (σ : ℂ ≃ₐ[K] ℂ) (hx : specMap σ.toRingHom ≫ X₁.ηU τ₁ = X₁.ηU τ₁) :
    ∃ (φ_σ : X₁.fiber (X₁.ηU τ₁) ⟶ X₂.fiber (specMap σ.toRingHom ≫ X₂.ηU τ₂))
      (φ_dual_σ : X₂.fiber (specMap σ.toRingHom ≫ X₂.ηU τ₂) ⟶ X₁.fiber (X₁.ηU τ₁)),
      IsAdditive φ_σ ∧
      φ_σ ≫ φ_dual_σ = M_ker • 𝟙 (X₁.fiber (X₁.ηU τ₁)) ∧
      φ_dual_σ ≫ φ_σ = M_ker • 𝟙 (X₂.fiber (specMap σ.toRingHom ≫ X₂.ηU τ₂)) ∧
      (4 * q) • (X₂.fiberBundle (specMap σ.toRingHom ≫ X₂.ηU τ₂)).picClass.pull φ_σ.left +
        2 • (X₁.fiberBundle (X₁.ηU τ₁)).picClass.pull (a • 𝟙 (X₁.fiber (X₁.ηU τ₁))).left +
        2 • (X₁.fiberBundle (X₁.ηU τ₁)).picClass =
      2 • (X₁.fiberBundle (X₁.ηU τ₁)).picClass.pull ((a + 1) • 𝟙 (X₁.fiber (X₁.ηU τ₁))).left := by
  let A₁ := X₁.fiber (X₁.ηU τ₁)
  let A₂ := X₂.fiber (X₂.ηU τ₂)
  let A₂σ := X₂.fiber (specMap σ.toRingHom ≫ X₂.ηU τ₂)
  let p₁ := X₁.fiberMap hx
  let p₂ := X₂.fiberMap (rfl : specMap σ.toRingHom ≫ X₂.ηU τ₂ = specMap σ.toRingHom ≫ X₂.ηU τ₂)
  have h1 := rmConcreteFamily_fiberMap_isGroupBaseChange X₁ hx
  have h2 := rmConcreteFamily_fiberMap_isGroupBaseChange X₂
    (rfl : specMap σ.toRingHom ≫ X₂.ηU τ₂ = specMap σ.toRingHom ≫ X₂.ηU τ₂)
  let φ_σ : A₁ ⟶ A₂σ :=
    Over.homMk (h2.isPullback.lift (p₁.left ≫ φ.left) A₁.hom
        (by rw [Category.assoc, φ.w, p₁.w]; rfl))
      (h2.isPullback.lift_snd _ _ _)
  have hφ_σ_p : (Over.map (specMap σ.toRingHom)).map φ_σ ≫ p₂ = p₁ ≫ φ :=
    OverMorphism.ext (h2.isPullback.lift_fst _ _ _)
  let φ_dual_σ : A₂σ ⟶ A₁ :=
    Over.homMk (h1.isPullback.lift (p₂.left ≫ φ_dual.left) A₂σ.hom
        (by rw [Category.assoc, φ_dual.w, p₂.w]; rfl))
      (h1.isPullback.lift_snd _ _ _)
  have hφd_σ_p : (Over.map (specMap σ.toRingHom)).map φ_dual_σ ≫ p₁ = p₂ ≫ φ_dual :=
    OverMorphism.ext (h1.isPullback.lift_fst _ _ _)
  have hφ_σ_add : IsAdditive φ_σ := isAdditive_of_universal <| h2.pointEquiv.injective <| by
    have h_ev (w : A₁ ⊗ A₁ ⟶ A₁) : h2.pointEquiv (w ≫ φ_σ) = h1.pointEquiv w ≫ φ := by
      rw [IsGroupBaseChange.pointEquiv_apply, IsGroupBaseChange.pointEquiv_apply,
        CategoryTheory.Functor.map_comp, Category.assoc, hφ_σ_p, Category.assoc]
    rw [h_ev, h2.pointEquiv.map_add, h_ev, h_ev, h1.pointEquiv.map_add, add_comp]
  have h_lσ : φ_σ ≫ φ_dual_σ = M_ker • 𝟙 A₁ := h1.pointEquiv.injective <| by
    have h_id1 : h1.pointEquiv (M_ker • 𝟙 A₁) = M_ker • p₁ := by
      rw [map_nsmul, IsGroupBaseChange.pointEquiv_apply, CategoryTheory.Functor.map_id,
        Category.id_comp]
    rw [IsGroupBaseChange.pointEquiv_apply, CategoryTheory.Functor.map_comp, Category.assoc,
      hφd_σ_p, ← Category.assoc, hφ_σ_p, Category.assoc, h_l, h_id1, comp_nsmul, Category.comp_id]
  have h_rσ : φ_dual_σ ≫ φ_σ = M_ker • 𝟙 A₂σ := h2.pointEquiv.injective <| by
    have h_id2 : h2.pointEquiv (M_ker • 𝟙 A₂σ) = M_ker • p₂ := by
      rw [map_nsmul, IsGroupBaseChange.pointEquiv_apply, CategoryTheory.Functor.map_id,
        Category.id_comp]
    rw [IsGroupBaseChange.pointEquiv_apply, CategoryTheory.Functor.map_comp, Category.assoc,
      hφ_σ_p, ← Category.assoc, hφd_σ_p, Category.assoc, h_r, h_id2, comp_nsmul, Category.comp_id]
  have h_N1 : (X₁.fiberBundle (X₁.ηU τ₁)).pull p₁.left = X₁.fiberBundle (X₁.ηU τ₁) := by
    rw [RMConcreteFamily.fiberBundle, ← LineBundle.pull_comp]
    exact congrArg X₁.N_U.pull ((isGroupBaseChange_counit (O := 𝓞 F) (A := X₁.A_U) (X₁.ηU τ₁)).isPullback.lift_fst _ _ _)
  have h_N2 : (X₂.fiberBundle (X₂.ηU τ₂)).pull p₂.left =
      X₂.fiberBundle (specMap σ.toRingHom ≫ X₂.ηU τ₂) := by
    rw [RMConcreteFamily.fiberBundle, ← LineBundle.pull_comp]
    exact congrArg X₂.N_U.pull ((isGroupBaseChange_counit (O := 𝓞 F) (A := X₂.A_U) (X₂.ηU τ₂)).isPullback.lift_fst _ _ _)
  have h_pull_p1 := congrArg (Pic.pull p₁.left) h_pic
  have h_smul_p1 (c : 𝓞 F) : (c • 𝟙 A₁).left ≫ p₁.left = p₁.left ≫ (c • 𝟙 A₁).left :=
    h1.smul_id_comp c
  have h_N1_pic : (X₁.fiberBundle (X₁.ηU τ₁)).picClass.pull p₁.left =
      (X₁.fiberBundle (X₁.ηU τ₁)).picClass :=
    (Pic.pull_picClass ..).symm.trans (congrArg LineBundle.picClass h_N1)
  have h_N2_pic : (X₂.fiberBundle (X₂.ηU τ₂)).picClass.pull p₂.left =
      (X₂.fiberBundle (specMap σ.toRingHom ≫ X₂.ηU τ₂)).picClass :=
    (Pic.pull_picClass ..).symm.trans (congrArg LineBundle.picClass h_N2)
  have h_pic_σ :
      (4 * q) • (X₂.fiberBundle (specMap σ.toRingHom ≫ X₂.ηU τ₂)).picClass.pull φ_σ.left +
        2 • (X₁.fiberBundle (X₁.ηU τ₁)).picClass.pull (a • 𝟙 A₁).left +
        2 • (X₁.fiberBundle (X₁.ηU τ₁)).picClass =
      2 • (X₁.fiberBundle (X₁.ηU τ₁)).picClass.pull ((a + 1) • 𝟙 A₁).left := by
    have hφ_σ_left : p₁.left ≫ φ.left = φ_σ.left ≫ p₂.left :=
      (congrArg CommaMorphism.left hφ_σ_p).symm
    simp only [map_add, map_nsmul, ← Pic.pull_comp] at h_pull_p1
    rw [hφ_σ_left, Pic.pull_comp, h_N2_pic, ← h_smul_p1 a, Pic.pull_comp,
      ← h_smul_p1 (a + 1), Pic.pull_comp, h_N1_pic] at h_pull_p1
    exact h_pull_p1
  exact ⟨φ_σ, φ_dual_σ, hφ_σ_add, h_lσ, h_rσ, h_pic_σ⟩

/-- Conjugating an additive isomorphism `ψ : X.fiber y₀ ≅ X.fiber y₁` along a morphism
`b : Spec ℂ ⟶ Spec ℂ` yields an additive isomorphism `X.fiber y₀' ≅ X.fiber y₁'` compatible with
`X.fiberMap`. -/
theorem exists_fiber_iso_conjugate
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {y₀ y₁ y₀' y₁' : Spec (.of ℂ) ⟶ X.U_ab.toScheme}
    {b : Spec (.of ℂ) ⟶ Spec (.of ℂ)}
    (h₀ : b ≫ y₀ = y₀') (h₁ : b ≫ y₁ = y₁')
    (ψ : X.fiber y₀ ≅ X.fiber y₁) [IsAdditive ψ.hom] :
    ∃ ψ' : X.fiber y₀' ≅ X.fiber y₁',
      IsAdditive ψ'.hom ∧
      (Over.map b).map ψ'.hom ≫ X.fiberMap h₁ = X.fiberMap h₀ ≫ ψ.hom := by
  let q₀ := X.fiberMap h₀
  let q₁ := X.fiberMap h₁
  have hq₀ := rmConcreteFamily_fiberMap_isGroupBaseChange X h₀
  have hq₁ := rmConcreteFamily_fiberMap_isGroupBaseChange X h₁
  let f : X.fiber y₀' ⟶ X.fiber y₁' :=
    Over.homMk (hq₁.isPullback.lift (q₀.left ≫ ψ.hom.left) (X.fiber y₀').hom
        (by rw [Category.assoc, ψ.hom.w, q₀.w]; rfl))
      (hq₁.isPullback.lift_snd _ _ _)
  have hf_p : (Over.map b).map f ≫ q₁ = q₀ ≫ ψ.hom :=
    OverMorphism.ext (hq₁.isPullback.lift_fst _ _ _)
  let g : X.fiber y₁' ⟶ X.fiber y₀' :=
    Over.homMk (hq₀.isPullback.lift (q₁.left ≫ ψ.inv.left) (X.fiber y₁').hom
        (by rw [Category.assoc, ψ.inv.w, q₁.w]; rfl))
      (hq₀.isPullback.lift_snd _ _ _)
  have hg_p : (Over.map b).map g ≫ q₀ = q₁ ≫ ψ.inv :=
    OverMorphism.ext (hq₀.isPullback.lift_fst _ _ _)
  have hfg : f ≫ g = 𝟙 (X.fiber y₀') := hq₀.pointEquiv.injective <| by
    rw [IsGroupBaseChange.pointEquiv_apply, IsGroupBaseChange.pointEquiv_apply,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.assoc, hg_p, ← Category.assoc, hf_p, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hgf : g ≫ f = 𝟙 (X.fiber y₁') := hq₁.pointEquiv.injective <| by
    rw [IsGroupBaseChange.pointEquiv_apply, IsGroupBaseChange.pointEquiv_apply,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.assoc, hf_p, ← Category.assoc, hg_p, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hf_add : IsAdditive f := isAdditive_of_universal <| hq₁.pointEquiv.injective <| by
    have h_ev (w : X.fiber y₀' ⊗ X.fiber y₀' ⟶ X.fiber y₀') :
        hq₁.pointEquiv (w ≫ f) = hq₀.pointEquiv w ≫ ψ.hom := by
      rw [IsGroupBaseChange.pointEquiv_apply, IsGroupBaseChange.pointEquiv_apply,
        CategoryTheory.Functor.map_comp, Category.assoc, hf_p, Category.assoc]
    rw [h_ev, hq₁.pointEquiv.map_add, h_ev, h_ev, hq₀.pointEquiv.map_add, add_comp]
  exact ⟨{ hom := f, inv := g, hom_inv_id := hfg, inv_hom_id := hgf }, hf_add, hf_p⟩

end FiberAutOrbitHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm
