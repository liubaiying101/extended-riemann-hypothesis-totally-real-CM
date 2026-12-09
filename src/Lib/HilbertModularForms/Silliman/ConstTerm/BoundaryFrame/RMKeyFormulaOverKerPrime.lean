module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaHker
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaProj
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaSectGrp
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaSectPull
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaSpan
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundlePullback
import Lib.HilbertModularForms.Geometry.Engine.RMOddPolTwoTorsionIso
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.CohenMacaulay.Ring

/-!
# Generalized RM Key Formula `hker` for Coprime `ℓ^t`-Torsion over Arbitrary Base `S' ⟶ X.U_ab`

Proves `rm_hker_over_coprime`: for any `ℓ : ℕ` coprime to `Nat.card (RMLevelIndex P e (r * r * n))`,
an `ℓ^t`-torsion geometric-fiber point fixing the theta line bundle is trivial.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory NumberField
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
  New New.LineBundle New.Variety
open scoped CategoryTheory.MonObj nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

section KerCoprimeOver

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma rm_theta_pullback_comp_cls_over (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' T : Scheme.{0}} (f : S' ⟶ X.U_ab.toScheme) (x : T ⟶ S') :
    let eComp := abelianSchemeBaseChangeCompOverIso (rmAbelianScheme X) f x
    LineBundleClass.pullback eComp.hom.left
        (lineBundleToClass (X.fiberBundle (x ≫ f))) =
      LineBundleClass.pullback (pullback.fst (rmAbelianSchemeOver X f).toOver.hom x)
        (LineBundleClass.mk (rmThetaSheafOver X f)) := by
  intro eComp
  have h1 : lineBundleToClass (X.fiberBundle (x ≫ f)) =
      LineBundleClass.pullback (X.toFamily (x ≫ f)).left (lineBundleToClass X.N_U) :=
    lineBundleToClass_pull X.N_U (X.toFamily (x ≫ f)).left
  have h2 : LineBundleClass.mk (rmThetaSheafOver X f) =
      LineBundleClass.pullback (pullback.fst (rmAbelianScheme X).toOver.hom f)
        (lineBundleToClass X.N_U) := (LineBundleClass.pullback_mk _ _).symm
  have hp : eComp.hom.left ≫ (X.toFamily (x ≫ f)).left =
      pullback.fst (rmAbelianSchemeOver X f).toOver.hom x ≫
        pullback.fst (rmAbelianScheme X).toOver.hom f := by
    rw [pullback_fst_rmAbelianScheme_eq_toFamily]
    exact abelianSchemeBaseChangeCompOverIso_hom_left_fst (rmAbelianScheme X) f x
  exact (congrArg (LineBundleClass.pullback eComp.hom.left) h1).trans
    ((LineBundleClass.pullback_comp _ _ _).trans
      ((congrArg (fun p ↦ LineBundleClass.pullback p (lineBundleToClass X.N_U)) hp).trans
        ((LineBundleClass.pullback_comp _ _ _).symm.trans
          (congrArg (LineBundleClass.pullback
            (pullback.fst (rmAbelianSchemeOver X f).toOver.hom x)) h2.symm))))

omit [Fintype (RMLevelIndex P e (r * r * n))] in
private lemma rm_hasSpanningCoords_of_eq_over_aux (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {k : Type} [Field k] {x₀ : Spec (.of k) ⟶ X.U_ab.toScheme} (hx : RMHasSpanningCoords X x₀)
    {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {b : Spec (.of B) ⟶ Spec (.of k)} {z₀ : Spec (.of B) ⟶ X.U_ab.toScheme} (hz : b ≫ x₀ = z₀) :
    HasConstFunctions (X.fiber z₀).hom ∧ Submodule.span B (Set.range (coordSection
      (X.embeds.of_isPullback
        (isGroupBaseChange_counit (O := 𝓞 F) z₀).isPullback).isLinearSystem)) = ⊤ := by
  subst hz; exact hx b

private lemma rm_fiber_coprimePow_eq_zero_over
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {k : Type} [Field k] {z : Spec (.of k) ⟶ X.U_ab.toScheme}
    (hx : RMHasSpanningCoords X z)
    {ℓ : ℕ} (hℓcop : Nat.Coprime (Nat.card (RMLevelIndex P e (r * r * n))) ℓ) :
    ∀ (t : ℕ) (a : 𝟙_ (Over (Spec (.of k))) ⟶ X.fiber z),
      (ℓ ^ t) • a = 0 →
      (X.fiberBundle z).picClass.pairing (SemiCartesianMonoidalCategory.toUnit (X.fiber z) ≫ a)
        (𝟙 (X.fiber z)) = 0 →
      a = 0 := by
  intro t
  induction t with
  | zero => intro a ha _; simpa using ha
  | succ t ih =>
    intro a ha hker
    obtain ⟨hconst, hspan⟩ := rm_hasSpanningCoords_of_eq_over_aux X hx (Category.id_comp z)
    let y : 𝟙_ (Over (Spec (.of k))) ⟶ X.fiber z := (ℓ ^ t) • a
    have hyℓ : ℓ • y = 0 := by
      dsimp only [y]; rw [← mul_nsmul', show ℓ * ℓ ^ t = ℓ ^ (t + 1) by ring]; exact ha
    have hker_y : (X.fiberBundle z).picClass.pairing
        (SemiCartesianMonoidalCategory.toUnit (X.fiber z) ≫ y) (𝟙 (X.fiber z)) = 0 := by
      have hpar : (X.fiberBundle z).picClass.ParallelogramLaw := by
        have hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) z
        simp [Pic.ParallelogramLaw, ↓hbc.atPoint_picClass_pull, X.parallelogram _]
      dsimp only [y]
      rw [AddMonObj.comp_nsmul, hpar.pairing_nsmul_left, hker, smul_zero]
    exact ih a (rm_coprimeTorsion_pairing_eq_zero_imp_zero hT X z hconst hspan y hℓcop hyℓ hker_y) hker

/-- Generalized `rm_hker` for arbitrary `ℓ^t`-torsion with `ℓ` coprime to
`Nat.card (RMLevelIndex P e (r * r * n))`, over any morphism `f : S' ⟶ X.U_ab.toScheme`. -/
theorem rm_hker_over_coprime [IsNoetherianRing O]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {S' : Scheme.{0}}
    (f : S' ⟶ X.U_ab.toScheme)
    (ℓ : ℕ) (hℓcop : Nat.Coprime (Nat.card (RMLevelIndex P e (r * r * n))) ℓ)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ S') (t : ℕ)
    (a : 𝟙_ (Over (Spec (.of Ω))) ⟶ ((rmAbelianSchemeOver X f).baseChange x).toOver)
    (ha_pow : a ^ (ℓ ^ t) = 1)
    (ha_inv : LineBundleClass.pullback
        (translateOver ((rmAbelianSchemeOver X f).baseChange x) a).left
        (LineBundleClass.pullback (pullback.fst (rmAbelianSchemeOver X f).toOver.hom x)
          (LineBundleClass.mk (rmThetaSheafOver X f))) =
      LineBundleClass.pullback (pullback.fst (rmAbelianSchemeOver X f).toOver.hom x)
        (LineBundleClass.mk (rmThetaSheafOver X f))) :
    a = 1 := by
  let eComp := abelianSchemeBaseChangeCompOverIso (rmAbelianScheme X) f x
  let a₀ : 𝟙_ (Over (Spec (.of Ω))) ⟶ X.fiber (x ≫ f) := a ≫ eComp.hom
  have ha₀_pow : (ℓ ^ t) • a₀ = 0 := by
    have one_comp : (1 : 𝟙_ (Over (Spec (.of Ω))) ⟶
        ((rmAbelianSchemeOver X f).baseChange x).toOver) ≫ eComp.hom =
        (1 : 𝟙_ (Over (Spec (.of Ω))) ⟶ ((rmAbelianScheme X).baseChange (x ≫ f)).toOver) := by
      rw [Hom.one_def, Hom.one_def, Category.assoc, IsMonHom.one_hom]
    have mul_comp (u v : 𝟙_ (Over (Spec (.of Ω))) ⟶
        ((rmAbelianSchemeOver X f).baseChange x).toOver) :
        (u * v) ≫ eComp.hom = (u ≫ eComp.hom) * (v ≫ eComp.hom) := by
      have hlift : CartesianMonoidalCategory.lift u v ≫ (eComp.hom ⊗ₘ eComp.hom) =
          CartesianMonoidalCategory.lift (u ≫ eComp.hom) (v ≫ eComp.hom) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [Hom.mul_def, Hom.mul_def, Category.assoc, IsMonHom.mul_hom, ← Category.assoc, hlift]
    have map_pow_comp : ∀ (m : ℕ) (u : 𝟙_ (Over (Spec (.of Ω))) ⟶
        ((rmAbelianSchemeOver X f).baseChange x).toOver),
        (u ^ m) ≫ eComp.hom = (u ≫ eComp.hom) ^ m := by
      intro m u; induction m with
      | zero => simp [one_comp]
      | succ m ihm => rw [pow_succ, pow_succ, mul_comp, ihm]
    have hpow : (a ≫ eComp.hom) ^ (ℓ ^ t) =
        (1 : 𝟙_ (Over (Spec (.of Ω))) ⟶ ((rmAbelianScheme X).baseChange (x ≫ f)).toOver) := by
      rw [← map_pow_comp, ha_pow, one_comp]
    exact (@over_pow_eq_one_iff_nsmul_eq_zero (Spec (.of Ω))
      ((rmAbelianScheme X).baseChange (x ≫ f)).toOver _
      (inferInstanceAs (AddObj (X.fiber (x ≫ f))))
      (rmAbelianScheme_baseChange_one_eq_zero X (x ≫ f))
      (rmAbelianScheme_baseChange_mul_eq_add X (x ≫ f))
      (𝟙_ (Over (Spec (.of Ω)))) a₀ (ℓ ^ t)).mp hpow
  have hcls := rm_theta_pullback_comp_cls_over X f x
  have ha₀_inv : LineBundleClass.pullback
      (translateOver ((rmAbelianScheme X).baseChange (x ≫ f)) a₀).left
      (lineBundleToClass (X.fiberBundle (x ≫ f))) =
      lineBundleToClass (X.fiberBundle (x ≫ f)) := by
    have htr : (translateOver ((rmAbelianSchemeOver X f).baseChange x) a).left ≫ eComp.hom.left =
        eComp.hom.left ≫ (translateOver ((rmAbelianScheme X).baseChange (x ≫ f)) a₀).left :=
      congrArg Over.Hom.left
        (translateOver_comp_abelianSchemeBaseChangeCompOverIso (rmAbelianScheme X) f x a)
    have hpull_hom : LineBundleClass.pullback eComp.hom.left
          (LineBundleClass.pullback
            (translateOver ((rmAbelianScheme X).baseChange (x ≫ f)) a₀).left
            (lineBundleToClass (X.fiberBundle (x ≫ f)))) =
        LineBundleClass.pullback eComp.hom.left (lineBundleToClass (X.fiberBundle (x ≫ f))) := by
      rw [LineBundleClass.pullback_comp, ← htr, ← LineBundleClass.pullback_comp, hcls]
      exact ha_inv
    have hinv_comp : eComp.inv.left ≫ eComp.hom.left = 𝟙 _ := by
      rw [← Over.comp_left, eComp.inv_hom_id, Over.id_left]
    have h1 := congrArg (LineBundleClass.pullback eComp.inv.left) hpull_hom
    rw [LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, hinv_comp, Category.id_comp,
      LineBundleClass.pullback_comp, hinv_comp, LineBundleClass.pullback_id] at h1
    exact h1
  obtain ⟨k, _, _, j, hk_span⟩ := rm_exists_algClosed_hasSpanningCoords hT X (x ≫ f)
  let b : Spec (.of k) ⟶ Spec (.of Ω) := specMap j
  let hbc := rmConcreteFamily_fiberMap_isGroupBaseChange X (rfl : b ≫ (x ≫ f) = b ≫ (x ≫ f))
  let a_k : 𝟙_ (Over (Spec (.of k))) ⟶ X.fiber (b ≫ (x ≫ f)) := hbc.pullSection a₀
  have ha_k_pow : (ℓ ^ t) • a_k = 0 := by dsimp only [a_k]; rw [← map_nsmul, ha₀_pow, map_zero]
  have ha_k_inv : (X.fiberBundle (b ≫ (x ≫ f))).picClass.pull (translation a_k).left =
      (X.fiberBundle (b ≫ (x ≫ f))).picClass := by
    have h_tr : (translation a_k).left ≫ (X.fiberMap (rfl : b ≫ (x ≫ f) = b ≫ (x ≫ f))).left =
        (X.fiberMap rfl).left ≫ (translation a₀).left := hbc.translation_comp a₀
    have hinv_pic : (X.fiberBundle (x ≫ f)).picClass.pull (translation a₀).left =
        (X.fiberBundle (x ≫ f)).picClass := by
      have h1 : LineBundleClass.pullback (New.translation a₀).left
            (lineBundleToClass (X.fiberBundle (x ≫ f))) =
          lineBundleToClass (X.fiberBundle (x ≫ f)) := by
        rw [← rmAbelianScheme_baseChange_translateOver_eq X (x ≫ f) a₀]; exact ha₀_inv
      have h2 : ((X.fiberBundle (x ≫ f)).pull (translation a₀).left).picClass =
          (X.fiberBundle (x ≫ f)).picClass := by
        rw [LineBundle.picClass_eq_iff, ← lineBundleToClass_eq_iff]
        exact (lineBundleToClass_pull (X.fiberBundle (x ≫ f)) (translation a₀).left).trans h1
      exact (Pic.pull_picClass (X.fiberBundle (x ≫ f)) (translation a₀).left).trans h2
    have hfb : (X.fiberBundle (x ≫ f)).pull
          (X.fiberMap (rfl : b ≫ (x ≫ f) = b ≫ (x ≫ f))).left = X.fiberBundle (b ≫ (x ≫ f)) := by
      rw [RMConcreteFamily.fiberBundle, ← LineBundle.pull_comp]
      congr 1
      exact congrArg Over.Hom.left
        ((isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (x ≫ f)).pointEquiv.apply_symm_apply
          (Over.homMk (U := (Over.map (x ≫ f)).obj ((Over.map b).obj (X.fiber (b ≫ (x ≫ f)))))
            (V := X.A_U) (X.toFamily (b ≫ (x ≫ f))).left (by simp [pullback.condition])))
    have hpull := congrArg (Pic.pull (X.fiberMap (rfl : b ≫ (x ≫ f) = b ≫ (x ≫ f))).left) hinv_pic
    rw [← Pic.pull_comp, ← h_tr, Pic.pull_comp, Pic.pull_picClass, hfb] at hpull
    exact hpull
  have ha_k_pair : (X.fiberBundle (b ≫ (x ≫ f))).picClass.pairing
      (SemiCartesianMonoidalCategory.toUnit (X.fiber (b ≫ (x ≫ f))) ≫ a_k)
      (𝟙 (X.fiber (b ≫ (x ≫ f)))) = 0 := by
    have hpair : (X.fiberBundle (b ≫ (x ≫ f))).picClass.pairing
        (SemiCartesianMonoidalCategory.toUnit (X.fiber (b ≫ (x ≫ f))) ≫ a_k)
        (𝟙 (X.fiber (b ≫ (x ≫ f)))) =
        (X.fiberBundle (b ≫ (x ≫ f))).picClass.atPoint (translation a_k) -
        (X.fiberBundle (b ≫ (x ≫ f))).picClass.atPoint (𝟙 (X.fiber (b ≫ (x ≫ f)))) := by
      simp [Pic.pairing, atPoint_toUnit_comp_eq_zero, atPoint_zero, add_comm]
    rw [hpair, Pic.atPoint, Pic.atPoint, Over.id_left, Pic.pull_id, ha_k_inv, sub_self]
  have ha_k_zero : a_k = 0 :=
    rm_fiber_coprimePow_eq_zero_over hT X hk_span hℓcop t a_k ha_k_pow ha_k_pair
  have ha₀_zero : a₀ = 0 := by
    refine eq_zero_of_specMap_comp_eq_zero j.injective a₀ ?_
    have h1 := hbc.pullSection_comp a₀
    have h2 := hbc.pullSection_comp (0 : 𝟙_ (Over (Spec (.of Ω))) ⟶ X.fiber (x ≫ f))
    rw [show hbc.pullSection a₀ = 0 from ha_k_zero] at h1; rw [map_zero] at h2; exact h1.symm.trans h2
  have ha_eq : a ≫ eComp.hom = 1 ≫ eComp.hom := by
    have h01 : (0 : 𝟙_ (Over (Spec (.of Ω))) ⟶ X.fiber (x ≫ f)) =
        (1 : 𝟙_ (Over (Spec (.of Ω))) ⟶ ((rmAbelianScheme X).baseChange (x ≫ f)).toOver) :=
      (rmAbelianScheme_baseChange_point_one_eq_zero X (x ≫ f) _).symm
    have hone : (1 : 𝟙_ (Over (Spec (.of Ω))) ⟶
        ((rmAbelianSchemeOver X f).baseChange x).toOver) ≫ eComp.hom =
        (1 : 𝟙_ (Over (Spec (.of Ω))) ⟶ ((rmAbelianScheme X).baseChange (x ≫ f)).toOver) := by
      rw [Hom.one_def, Hom.one_def, Category.assoc, IsMonHom.one_hom]
    exact (show a ≫ eComp.hom = a₀ from rfl).trans (ha₀_zero.trans (h01.trans hone.symm))
  exact (cancel_mono eComp.hom).mp ha_eq

end KerCoprimeOver

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
