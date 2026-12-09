module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaHker
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaInstDefs
public import Lib.Shimura.AbelianScheme.TangentCoordinates
public import TauCeti.RingTheory.TrivSqZeroExt
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaSectGrp
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaSectPull
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaSpan
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundlePullback
import Lib.HilbertModularForms.Geometry.Engine.RMThetaStructure
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.CohenMacaulay.Ring

/-!
# RM Key Formula `hpol`: Polarization Injectivity on Dual-Number Points

Proves `rm_hpol : PolFiberInjective (rmAbelianSchemeOver X f) (rmThetaSheafOver X f)`: for any
field point `x : Spec K ⟶ U_K`, any infinitesimal section `y` over `Spec K[ε]` reducing to zero
mod `ε` and fixing `M_{K[ε]}` by translation is the zero section.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory NumberField
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  New New.LineBundle New.Variety
open scoped CategoryTheory.MonObj DualNumber nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section DualNumberHelpers

private def dualNumberRingHom {K k : Type} [Field K] [Field k] (j : K →+* k) : K[ε] →+* k[ε] where
  toFun z := TrivSqZeroExt.inl (j z.fst) + TrivSqZeroExt.inr (j z.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [map_mul, map_add]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [map_add]

private lemma dualNumberRingHom_injective {K k : Type} [Field K] [Field k] (j : K →+* k) :
    Function.Injective (dualNumberRingHom j) := by
  intro a b h
  refine TrivSqZeroExt.ext (j.injective ?_) (j.injective ?_)
  · simpa [dualNumberRingHom] using congrArg TrivSqZeroExt.fst h
  · simpa [dualNumberRingHom] using congrArg TrivSqZeroExt.snd h

private instance isLocalHom_dualNumberRingHom {K k : Type} [Field K] [Field k] (j : K →+* k) :
    IsLocalHom (dualNumberRingHom j) :=
  ⟨fun z hz ↦ by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst] at hz ⊢
    exact isUnit_of_map_unit j z.fst (by simpa [dualNumberRingHom] using hz)⟩

private lemma dualNumberRingHom_comp_algebraMap {K k : Type} [Field K] [Field k] (j : K →+* k) :
    (dualNumberRingHom j).comp (algebraMap K K[ε]) = (algebraMap k k[ε]).comp j :=
  RingHom.ext fun x ↦ by simp [dualNumberRingHom, TrivSqZeroExt.algebraMap_eq_inl]

private lemma fstHom_comp_dualNumberRingHom {K k : Type} [Field K] [Field k] (j : K →+* k) :
    (TrivSqZeroExt.fstHom k k k).toRingHom.comp (dualNumberRingHom j) =
      j.comp (TrivSqZeroExt.fstHom K K K).toRingHom :=
  RingHom.ext fun x ↦ by simp [dualNumberRingHom]

end DualNumberHelpers

section RM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsNoetherianRing O]
  [TauCeti.Ring.IsUniversallyJapanese O] {ιO : O →+* ℂ}
  {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}

/-- **`rm_hpol`**: polarization injectivity on every dual-number fiber of
`(rmAbelianSchemeOver X f, rmThetaSheafOver X f)` over `U_K = augMinCompactOpenGenFiber X C_aug`. -/
theorem rm_hpol (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug) :
    PolFiberInjective (rmAbelianSchemeOver X (rmGenFiberToAbelian X C_aug hA3))
      (rmThetaSheafOver X (rmGenFiberToAbelian X C_aug hA3)) := by
  intro K _ x y hy_mod hy_inv
  let f := rmGenFiberToAbelian X C_aug hA3
  let x_ε : Spec (.of K[ε]) ⟶ augMinCompactOpenGenFiber X C_aug := dualNumberPoint K x
  let eComp := abelianSchemeBaseChangeCompOverIso (rmAbelianScheme X) f x_ε
  let y₀ : 𝟙_ (Over (Spec (.of K[ε]))) ⟶ X.fiber (x_ε ≫ f) := y ≫ eComp.hom
  let π_K : Spec (.of K) ⟶ Spec (.of K[ε]) :=
    specMap (TrivSqZeroExt.fstHom K K K).toRingHom
  have hy₀_mod : π_K ≫ y₀.left =
      π_K ≫ (0 : 𝟙_ (Over (Spec (.of K[ε]))) ⟶ X.fiber (x_ε ≫ f)).left := by
    have h0 : ((rmAbelianSchemeOver X f).baseChange x_ε).zeroSection =
        (1 : 𝟙_ (Over (Spec (.of K[ε]))) ⟶
          ((rmAbelianSchemeOver X f).baseChange x_ε).toOver).left := by
      rw [AbelianScheme.zeroSection, Hom.one_def,
        Subsingleton.elim (SemiCartesianMonoidalCategory.toUnit _) (𝟙 _), Category.id_comp]
    have h1 : (1 : 𝟙_ (Over (Spec (.of K[ε]))) ⟶
          ((rmAbelianSchemeOver X f).baseChange x_ε).toOver).left ≫ eComp.hom.left =
        (0 : 𝟙_ (Over (Spec (.of K[ε]))) ⟶ X.fiber (x_ε ≫ f)).left := by
      rw [← Over.comp_left, Hom.one_def, Category.assoc, IsMonHom.one_hom, ← Hom.one_def]
      exact congrArg Over.Hom.left (rmAbelianScheme_baseChange_point_one_eq_zero X (x_ε ≫ f) _)
    refine (Category.assoc π_K y.left eComp.hom.left).symm.trans ?_
    rw [hy_mod, h0, Category.assoc]
    exact congrArg (π_K ≫ ·) h1
  have hy₀_inv : (X.fiberBundle (x_ε ≫ f)).picClass.pull (translation y₀).left =
      (X.fiberBundle (x_ε ≫ f)).picClass := by
    have hcls : LineBundleClass.pullback eComp.hom.left (lineBundleToClass (X.fiberBundle (x_ε ≫ f))) =
        LineBundleClass.pullback (pullback.fst (rmAbelianSchemeOver X f).toOver.hom x_ε)
          (LineBundleClass.mk (rmThetaSheafOver X f)) := by
      have h1 : lineBundleToClass (X.fiberBundle (x_ε ≫ f)) =
          LineBundleClass.pullback (X.toFamily (x_ε ≫ f)).left (lineBundleToClass X.N_U) :=
        lineBundleToClass_pull X.N_U (X.toFamily (x_ε ≫ f)).left
      have h2 : LineBundleClass.mk (rmThetaSheafOver X f) =
          LineBundleClass.pullback (pullback.fst (rmAbelianScheme X).toOver.hom f)
            (lineBundleToClass X.N_U) :=
        (LineBundleClass.pullback_mk _ _).symm
      have hp : eComp.hom.left ≫ (X.toFamily (x_ε ≫ f)).left =
          pullback.fst (rmAbelianSchemeOver X f).toOver.hom x_ε ≫
            pullback.fst (rmAbelianScheme X).toOver.hom f := by
        rw [pullback_fst_rmAbelianScheme_eq_toFamily]
        exact abelianSchemeBaseChangeCompOverIso_hom_left_fst (rmAbelianScheme X) f x_ε
      exact (congrArg (LineBundleClass.pullback eComp.hom.left) h1).trans
        ((LineBundleClass.pullback_comp _ _ _).trans
          ((congrArg (fun p ↦ LineBundleClass.pullback p (lineBundleToClass X.N_U)) hp).trans
            ((LineBundleClass.pullback_comp _ _ _).symm.trans
              (congrArg (LineBundleClass.pullback
                (pullback.fst (rmAbelianSchemeOver X f).toOver.hom x_ε)) h2.symm))))
    have hcls_inv : LineBundleClass.pullback
          (translateBySection ((rmAbelianSchemeOver X f).baseChange x_ε).toOver y)
          (LineBundleClass.pullback (pullback.fst (rmAbelianSchemeOver X f).toOver.hom x_ε)
            (LineBundleClass.mk (rmThetaSheafOver X f))) =
        LineBundleClass.pullback (pullback.fst (rmAbelianSchemeOver X f).toOver.hom x_ε)
          (LineBundleClass.mk (rmThetaSheafOver X f)) :=
      (congrArg (LineBundleClass.pullback
        (translateBySection ((rmAbelianSchemeOver X f).baseChange x_ε).toOver y))
        (LineBundleClass.pullback_mk (pullback.fst (rmAbelianSchemeOver X f).toOver.hom x_ε)
          (rmThetaSheafOver X f))).trans
        ((LineBundleClass.pullback_mk
          (translateBySection ((rmAbelianSchemeOver X f).baseChange x_ε).toOver y)
          ((InvertibleSheaf.pullback (pullback.fst (rmAbelianSchemeOver X f).toOver.hom x_ε)).obj
            (rmThetaSheafOver X f))).trans
        ((LineBundleClass.mk_eq_mk_iff.mpr hy_inv).trans
        (LineBundleClass.pullback_mk (pullback.fst (rmAbelianSchemeOver X f).toOver.hom x_ε)
          (rmThetaSheafOver X f)).symm))
    have htr : translateBySection ((rmAbelianSchemeOver X f).baseChange x_ε).toOver y ≫
          eComp.hom.left =
        eComp.hom.left ≫ translateBySection ((rmAbelianScheme X).baseChange (x_ε ≫ f)).toOver y₀ :=
      translateBySection_comp_abelianSchemeBaseChangeCompOverIso (rmAbelianScheme X) f x_ε y
    have hpull_hom : LineBundleClass.pullback eComp.hom.left
          (LineBundleClass.pullback
            (translateBySection ((rmAbelianScheme X).baseChange (x_ε ≫ f)).toOver y₀)
            (lineBundleToClass (X.fiberBundle (x_ε ≫ f)))) =
        LineBundleClass.pullback eComp.hom.left (lineBundleToClass (X.fiberBundle (x_ε ≫ f))) :=
      (LineBundleClass.pullback_comp _ _ _).trans
        ((congrArg (fun p ↦ LineBundleClass.pullback p (lineBundleToClass (X.fiberBundle (x_ε ≫ f))))
          htr.symm).trans
        ((LineBundleClass.pullback_comp _ _ _).symm.trans
        ((congrArg (LineBundleClass.pullback
          (translateBySection ((rmAbelianSchemeOver X f).baseChange x_ε).toOver y)) hcls).trans
        (hcls_inv.trans hcls.symm))))
    have hinv_comp : eComp.inv.left ≫ eComp.hom.left = 𝟙 _ := by
      rw [← Over.comp_left, eComp.inv_hom_id, Over.id_left]
    have h1 := congrArg (LineBundleClass.pullback eComp.inv.left) hpull_hom
    rw [LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, hinv_comp,
      Category.id_comp, LineBundleClass.pullback_comp, hinv_comp,
      LineBundleClass.pullback_id] at h1
    rw [rmAbelianScheme_baseChange_translateBySection_eq X (x_ε ≫ f) y₀] at h1
    change LineBundleClass.pullback (translation y₀).left
        (lineBundleToClass (X.fiberBundle (x_ε ≫ f))) =
      lineBundleToClass (X.fiberBundle (x_ε ≫ f)) at h1
    rw [← lineBundleToClass_pull, lineBundleToClass_eq_iff, ← LineBundle.picClass_eq_iff,
      ← Pic.pull_picClass] at h1
    exact h1
  obtain ⟨k, _, _, j, hk_span⟩ := rm_exists_algClosed_hasSpanningCoords hT X (x ≫ f)
  let j_ε : K[ε] →+* k[ε] := dualNumberRingHom j
  let b_ε : Spec (.of k[ε]) ⟶ Spec (.of K[ε]) := specMap j_ε
  let b_0 : Spec (.of k) ⟶ Spec (.of K) := specMap j
  let z_k : Spec (.of k) ⟶ X.U_ab.toScheme := b_0 ≫ x ≫ f
  let z_ε : Spec (.of k[ε]) ⟶ X.U_ab.toScheme := specMap (algebraMap k k[ε]) ≫ z_k
  have hb_eq : b_ε ≫ (x_ε ≫ f) = z_ε := by
    have hring : b_ε ≫ specMap (algebraMap K K[ε]) = specMap (algebraMap k k[ε]) ≫ b_0 := by
      dsimp only [b_ε, b_0, specMap]
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (dualNumberRingHom_comp_algebraMap j))
    dsimp only [z_ε, z_k, x_ε, dualNumberPoint]
    rw [← Category.assoc, ← Category.assoc, hring, Category.assoc, Category.assoc]
  have hpi_comm : specMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ b_ε = b_0 ≫ π_K := by
    dsimp only [b_ε, b_0, π_K, specMap]
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (fstHom_comp_dualNumberRingHom j))
  let hbc := rmConcreteFamily_fiberMap_isGroupBaseChange X hb_eq
  let y_k : 𝟙_ (Over (Spec (.of k[ε]))) ⟶ X.fiber z_ε := hbc.pullSection y₀
  have hvanish : SemiCartesianMonoidalCategory.toUnit
      (Over.mk (specMap (TrivSqZeroExt.fstHom k k k).toRingHom)) ≫ y_k = 0 := by
    apply Over.OverMorphism.ext
    refine hbc.isPullback.hom_ext ?_ ?_
    · have h0_comp := hbc.pullSection_comp (0 : 𝟙_ (Over (Spec (.of K[ε]))) ⟶ X.fiber (x_ε ≫ f))
      rw [map_zero] at h0_comp
      change (specMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ y_k.left) ≫
          (X.fiberMap hb_eq).left =
        (specMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫
          (0 : 𝟙_ (Over (Spec (.of k[ε]))) ⟶ X.fiber z_ε).left) ≫ (X.fiberMap hb_eq).left
      rw [Category.assoc, Category.assoc, hbc.pullSection_comp,
        ← Category.assoc, hpi_comm, Category.assoc, hy₀_mod,
        ← Category.assoc, ← hpi_comm, Category.assoc, ← h0_comp]
    · change specMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫
          y_k.left ≫ (X.fiber z_ε).hom =
        (0 : Over.mk (specMap (TrivSqZeroExt.fstHom k k k).toRingHom) ⟶ X.fiber z_ε).left ≫
          (X.fiber z_ε).hom
      rw [Over.w y_k,
        Over.w (0 : Over.mk (specMap (TrivSqZeroExt.fstHom k k k).toRingHom) ⟶ X.fiber z_ε)]
      simp
  have hker_k : (X.fiberBundle z_ε).picClass.pairing
      (SemiCartesianMonoidalCategory.toUnit (X.fiber z_ε) ≫ y_k) (𝟙 (X.fiber z_ε)) = 0 := by
    have htr : (translation y_k).left ≫ (X.fiberMap hb_eq).left =
        (X.fiberMap hb_eq).left ≫ (translation y₀).left := hbc.translation_comp y₀
    have hfb : (X.fiberBundle (x_ε ≫ f)).pull (X.fiberMap hb_eq).left = X.fiberBundle z_ε := by
      rw [RMConcreteFamily.fiberBundle, ← LineBundle.pull_comp]
      congr 1
      exact congrArg Over.Hom.left
        ((isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (x_ε ≫ f)).pointEquiv.apply_symm_apply
          (Over.homMk (U := (Over.map (x_ε ≫ f)).obj ((Over.map b_ε).obj (X.fiber z_ε)))
            (V := X.A_U) (X.toFamily z_ε).left (by simp [pullback.condition, hb_eq])))
    have hy_k_inv : (X.fiberBundle z_ε).picClass.pull (translation y_k).left =
        (X.fiberBundle z_ε).picClass := by
      have hpull := congrArg (Pic.pull (X.fiberMap hb_eq).left) hy₀_inv
      rw [← Pic.pull_comp, ← htr, Pic.pull_comp, Pic.pull_picClass, hfb] at hpull
      exact hpull
    have hpair : (X.fiberBundle z_ε).picClass.pairing
        (SemiCartesianMonoidalCategory.toUnit (X.fiber z_ε) ≫ y_k) (𝟙 (X.fiber z_ε)) =
        (X.fiberBundle z_ε).picClass.atPoint (translation y_k) -
        (X.fiberBundle z_ε).picClass.atPoint (𝟙 (X.fiber z_ε)) := by
      simp [Pic.pairing, atPoint_toUnit_comp_eq_zero, atPoint_zero, add_comm]
    rw [hpair, Pic.atPoint, Pic.atPoint, Over.id_left, Pic.pull_id, hy_k_inv, sub_self]
  have : IsLocalRing k[ε] := TrivSqZeroExt.isLocalRing
  have : IsNoetherianRing k[ε] := inferInstance
  obtain ⟨_, h_theta⟩ := exists_rm_isThetaStructure P he hn hr hr1 i ιO hT X z_ε
    (isGroupBaseChange_counit (O := 𝓞 F) z_ε)
  obtain ⟨hconst, hspan⟩ := hk_span (specMap (algebraMap k k[ε]))
  have h_card : Nat.card (RMLevelIndex P e (r * r * n)) • y_k = 0 :=
    h_theta.card_nsmul_eq_zero_of_isTranslationLift hconst hspan
      (X.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) z_ε).isPullback)
      (exists_isTranslationLift_iff.mpr hker_k).choose_spec
  have hy_k_zero : y_k = 0 :=
    eq_zero_of_nsmul_eq_zero_of_comp_eq_zero
      (rmConcreteFamily_fiber_smoothOfRelativeDimension X z_ε) h_theta.isUnit_card h_card hvanish
  have hy₀_zero : y₀ = 0 := by
    refine eq_zero_of_specMap_comp_eq_zero (dualNumberRingHom_injective j) y₀ ?_
    have h1 := hbc.pullSection_comp y₀
    have h2 := hbc.pullSection_comp (0 : 𝟙_ (Over (Spec (.of K[ε]))) ⟶ X.fiber (x_ε ≫ f))
    rw [show hbc.pullSection y₀ = 0 from hy_k_zero] at h1
    rw [map_zero] at h2
    exact h1.symm.trans h2
  have hy_eq : y ≫ eComp.hom = η[((rmAbelianSchemeOver X f).baseChange x_ε).toOver] ≫ eComp.hom := by
    have h_eta : η[((rmAbelianSchemeOver X f).baseChange x_ε).toOver] ≫ eComp.hom =
        (0 : 𝟙_ (Over (Spec (.of K[ε]))) ⟶ X.fiber (x_ε ≫ f)) := by
      rw [← Category.id_comp η[((rmAbelianSchemeOver X f).baseChange x_ε).toOver],
        ← Subsingleton.elim (SemiCartesianMonoidalCategory.toUnit _) (𝟙 _), ← Hom.one_def,
        Hom.one_def, Category.assoc, IsMonHom.one_hom,
        ← Category.id_comp η[((rmAbelianScheme X).baseChange (x_ε ≫ f)).toOver],
        ← Subsingleton.elim (SemiCartesianMonoidalCategory.toUnit _) (𝟙 _), ← Hom.one_def]
      exact rmAbelianScheme_baseChange_point_one_eq_zero X (x_ε ≫ f) _
    exact hy₀_zero.trans h_eta.symm
  exact (cancel_mono eComp.hom).mp hy_eq

end RM

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
