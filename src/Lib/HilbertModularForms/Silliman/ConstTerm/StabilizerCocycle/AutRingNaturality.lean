module

public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.HFracTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.FiberAutRing
import Mathlib.Tactic.Ext

/-!
# Open-Immersion Naturality of `formalCuspRingEquivOfAut`

Scheme and adic-completion naturality lemmas for `formalCuspRingEquivOfAut`:
- `formalCuspRingEquivOfAut_openImmersion` (naturality across `f₁ ≫ ι₂ = ι₁ ≫ f₂`),
- `formalCuspRingEquivOfAut_id`, `_congr`, `_comp`,
- `formalCuspRingEquivOfAut_transport_eq_refl` (triviality along transported charts).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing
open Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle

private lemma stalkMap_congr_eqToHom {X Y : Scheme.{0}} {k₁ k₂ : X ⟶ Y} (hk : k₁ = k₂)
    {x : X} {y : Y} (h₁ : k₁ x = y) (h₂ : k₂ x = y) :
    eqToHom (congrArg Y.presheaf.stalk h₁.symm) ≫ k₁.stalkMap x =
      eqToHom (congrArg Y.presheaf.stalk h₂.symm) ≫ k₂.stalkMap x := by
  subst hk; rfl

private lemma stalkIsoOfOpenImmersionEq_apply {Y₁ Y₂ : Scheme.{0}} (ι : Y₁ ⟶ Y₂)
    [IsOpenImmersion ι] {p₁ : Y₁} {p₂ : Y₂} (hpt : p₂ = ι p₁) (r : Y₂.presheaf.stalk p₂) :
    stalkIsoOfOpenImmersionEq ι hpt r =
      (eqToHom (congrArg Y₂.presheaf.stalk hpt) ≫ ι.stalkMap p₁).hom r := by
  subst hpt; rfl

private lemma adicCompletionRingEquivOfIso_val {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S)
    (x : AdicCompletion (maximalIdeal R) R) (n : ℕ) (r : R)
    (hr : x.val n = Ideal.Quotient.mk _ r) :
    (adicCompletionRingEquivOfIso e x).val n = Ideal.Quotient.mk _ (e r) :=
  adicCompletionLiftQuotHom_val (maximalIdeal R) (maximalIdeal S) e.toRingHom
    (map_maximalIdeal_le_of_ringEquiv e) x n r hr

private lemma stalkAutAdic_val {Y : Scheme.{0}} (f : Y ⟶ Y) [IsIso f] {z₁ z₂ : Y} (hz : f z₁ = z₂)
    (x : AdicCompletion (maximalIdeal (Y.presheaf.stalk z₂)) (Y.presheaf.stalk z₂))
    (n : ℕ) (r : Y.presheaf.stalk z₂) (hr : x.val n = Ideal.Quotient.mk _ r) :
    (stalkAutAdic f hz x).val n =
      Ideal.Quotient.mk _ ((eqToHom (congrArg Y.presheaf.stalk hz.symm) ≫ f.stalkMap z₁).hom r) :=
  adicCompletionLiftQuotHom_val _ _ _
    (map_maximalIdeal_le_of_ringEquiv
      (eqToIso (congrArg Y.presheaf.stalk hz.symm) ≪≫ asIso (f.stalkMap z₁)).commRingCatIsoToRingEquiv)
    x n r hr

private lemma stalkIso_comm_stalkMap {Y₁ Y₂ : Scheme.{0}}
    (ι₁ ι₂ : Y₁ ⟶ Y₂) [IsOpenImmersion ι₁] [IsOpenImmersion ι₂]
    (f₁ : Y₁ ⟶ Y₁) (f₂ : Y₂ ⟶ Y₂) (hsq : f₁ ≫ ι₂ = ι₁ ≫ f₂)
    {z₁ w₁ : Y₁} {z₂ w₂ : Y₂} (hz : z₂ = ι₁ z₁) (hw : w₂ = ι₂ w₁)
    (hf₁ : f₁ z₁ = w₁) (hf₂ : f₂ z₂ = w₂) (r : Y₂.presheaf.stalk w₂) :
    stalkIsoOfOpenImmersionEq ι₁ hz
        ((eqToHom (congrArg Y₂.presheaf.stalk hf₂.symm) ≫ f₂.stalkMap z₂).hom r) =
      (eqToHom (congrArg Y₁.presheaf.stalk hf₁.symm) ≫ f₁.stalkMap z₁).hom
        (stalkIsoOfOpenImmersionEq ι₂ hw r) := by
  subst hz hw hf₁
  rw [stalkIsoOfOpenImmersionEq_apply, stalkIsoOfOpenImmersionEq_apply]
  simp only [eqToHom_refl, Category.id_comp]
  have h1 : (ι₁ ≫ f₂) z₁ = ι₂ (f₁ z₁) := hf₂
  have h2 : (f₁ ≫ ι₂) z₁ = ι₂ (f₁ z₁) := rfl
  have hc := ConcreteCategory.congr_hom (stalkMap_congr_eqToHom hsq.symm h1 h2) r
  simp only [Scheme.Hom.stalkMap_comp] at hc
  exact hc

/-- Open-immersion naturality of `formalCuspRingEquivOfAut` across `f₁ ≫ ι₂ = ι₁ ≫ f₂`. -/
theorem formalCuspRingEquivOfAut_openImmersion {Y₁ Y₂ : Scheme.{0}}
    (ι₁ ι₂ : Y₁ ⟶ Y₂) [IsOpenImmersion ι₁] [IsOpenImmersion ι₂]
    (f₁ : Y₁ ⟶ Y₁) [IsIso f₁] (f₂ : Y₂ ⟶ Y₂) [IsIso f₂] (hsq : f₁ ≫ ι₂ = ι₁ ≫ f₂)
    {z₁ w₁ : Y₁} {z₂ w₂ : Y₂} (hz : z₂ = ι₁ z₁) (hw : w₂ = ι₂ w₁)
    (hf₁ : f₁ z₁ = w₁) (hf₂ : f₂ z₂ = w₂) {T₁ T₂ : Type} [CommRing T₁] [CommRing T₂]
    (e₁ : AdicCompletion (maximalIdeal (Y₁.presheaf.stalk z₁)) (Y₁.presheaf.stalk z₁) ≃+* T₁)
    (e₁' : AdicCompletion (maximalIdeal (Y₁.presheaf.stalk w₁)) (Y₁.presheaf.stalk w₁) ≃+* T₂) :
    formalCuspRingEquivOfAut f₂ hf₂
        ((adicCompletionRingEquivOfIso (stalkIsoOfOpenImmersionEq ι₁ hz)).trans e₁)
        ((adicCompletionRingEquivOfIso (stalkIsoOfOpenImmersionEq ι₂ hw)).trans e₁') =
      formalCuspRingEquivOfAut f₁ hf₁ e₁ e₁' := by
  let e₂' := (adicCompletionRingEquivOfIso (stalkIsoOfOpenImmersionEq ι₂ hw)).trans e₁'
  ext t
  obtain ⟨x, rfl⟩ := e₂'.surjective t
  rw [formalCuspRingEquivOfAut_eq, formalCuspRingEquivOfAut_eq]
  change e₁ (adicCompletionRingEquivOfIso (stalkIsoOfOpenImmersionEq ι₁ hz)
      (stalkAutAdic f₂ hf₂ (e₂'.symm (e₂' x)))) =
    e₁ (stalkAutAdic f₁ hf₁
      (e₁'.symm (e₁' (adicCompletionRingEquivOfIso (stalkIsoOfOpenImmersionEq ι₂ hw) x))))
  rw [e₂'.symm_apply_apply, e₁'.symm_apply_apply]
  congr 1; apply AdicCompletion.ext; intro n
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [adicCompletionRingEquivOfIso_val _ _ n _ (stalkAutAdic_val f₂ hf₂ x n r hr.symm),
    stalkAutAdic_val f₁ hf₁ _ n _ (adicCompletionRingEquivOfIso_val _ x n r hr.symm),
    stalkIso_comm_stalkMap ι₁ ι₂ f₁ f₂ hsq hz hw hf₁ hf₂ r]

theorem formalCuspRingEquivOfAut_id {Y : Scheme.{0}} {z : Y} {T : Type} [CommRing T]
    (e : AdicCompletion (maximalIdeal (Y.presheaf.stalk z)) (Y.presheaf.stalk z) ≃+* T) :
    formalCuspRingEquivOfAut (𝟙 Y) rfl e e = RingEquiv.refl T := by
  ext t; obtain ⟨x, rfl⟩ := e.surjective t
  change e (stalkAutAdic (𝟙 Y) rfl (e.symm (e x))) = e x
  rw [e.symm_apply_apply]
  congr 1; apply AdicCompletion.ext; intro n
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [stalkAutAdic_val (𝟙 Y) rfl x n r hr.symm, eqToHom_refl, Category.id_comp,
    Scheme.Hom.stalkMap_id, hr.symm]
  rfl

theorem formalCuspRingEquivOfAut_congr {Y : Scheme.{0}} {f₁ f₂ : Y ⟶ Y} [IsIso f₁] [IsIso f₂]
    (hf : f₁ = f₂) {z₁ z₂ : Y} (h₁ : f₁ z₁ = z₂) (h₂ : f₂ z₁ = z₂)
    {T₁ T₂ : Type} [CommRing T₁] [CommRing T₂]
    (e₁ : AdicCompletion (maximalIdeal (Y.presheaf.stalk z₁)) (Y.presheaf.stalk z₁) ≃+* T₁)
    (e₂ : AdicCompletion (maximalIdeal (Y.presheaf.stalk z₂)) (Y.presheaf.stalk z₂) ≃+* T₂) :
    formalCuspRingEquivOfAut f₁ h₁ e₁ e₂ = formalCuspRingEquivOfAut f₂ h₂ e₁ e₂ := by
  subst hf; rfl

theorem formalCuspRingEquivOfAut_comp {Y : Scheme.{0}} (f₁ f₂ : Y ⟶ Y) [IsIso f₁] [IsIso f₂]
    {z₁ z₂ z₃ : Y} (h₁ : f₁ z₁ = z₂) (h₂ : f₂ z₂ = z₃) (h₁₂ : (f₁ ≫ f₂) z₁ = z₃)
    {T₁ T₂ T₃ : Type} [CommRing T₁] [CommRing T₂] [CommRing T₃]
    (e₁ : AdicCompletion (maximalIdeal (Y.presheaf.stalk z₁)) (Y.presheaf.stalk z₁) ≃+* T₁)
    (e₂ : AdicCompletion (maximalIdeal (Y.presheaf.stalk z₂)) (Y.presheaf.stalk z₂) ≃+* T₂)
    (e₃ : AdicCompletion (maximalIdeal (Y.presheaf.stalk z₃)) (Y.presheaf.stalk z₃) ≃+* T₃) :
    formalCuspRingEquivOfAut (f₁ ≫ f₂) h₁₂ e₁ e₃ =
      (formalCuspRingEquivOfAut f₂ h₂ e₂ e₃).trans
        (formalCuspRingEquivOfAut f₁ h₁ e₁ e₂) := by
  ext t; obtain ⟨x, rfl⟩ := e₃.surjective t
  simp only [RingEquiv.trans_apply, formalCuspRingEquivOfAut_eq, e₃.symm_apply_apply,
    e₂.symm_apply_apply]
  congr 1; apply AdicCompletion.ext; intro n
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [stalkAutAdic_val (f₁ ≫ f₂) h₁₂ x n r hr.symm,
    stalkAutAdic_val f₁ h₁ _ n _ (stalkAutAdic_val f₂ h₂ x n r hr.symm)]
  congr 1; subst h₁ h₂
  change (eqToHom rfl ≫ (f₁ ≫ f₂).stalkMap z₁).hom r =
    (eqToHom rfl ≫ f₁.stalkMap z₁).hom ((eqToHom rfl ≫ f₂.stalkMap (f₁ z₁)).hom r)
  simp only [eqToHom_refl, Category.id_comp, Scheme.Hom.stalkMap_comp]; rfl

theorem formalCuspRingEquivOfAut_transport_eq_refl {Y : Scheme.{0}}
    (f : Y ⟶ Y) [IsIso f] {z₁ z₂ : Y} (hz : z₂ = f z₁) (hf : f z₁ = z₂)
    {T : Type} [CommRing T]
    (e₁ : AdicCompletion (maximalIdeal (Y.presheaf.stalk z₁)) (Y.presheaf.stalk z₁) ≃+* T) :
    formalCuspRingEquivOfAut f hf e₁
        ((adicCompletionRingEquivOfIso (stalkIsoOfOpenImmersionEq f hz)).trans e₁) =
      RingEquiv.refl T := by
  let e₂ := (adicCompletionRingEquivOfIso (stalkIsoOfOpenImmersionEq f hz)).trans e₁
  ext t; obtain ⟨x, rfl⟩ := e₂.surjective t
  rw [formalCuspRingEquivOfAut_eq, e₂.symm_apply_apply, RingEquiv.refl_apply]
  change e₁ (stalkAutAdic f hf x) =
    e₁ (adicCompletionRingEquivOfIso (stalkIsoOfOpenImmersionEq f hz) x)
  congr 1; apply AdicCompletion.ext; intro n
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [stalkAutAdic_val f hf x n r hr.symm,
    adicCompletionRingEquivOfIso_val _ x n r hr.symm, stalkIsoOfOpenImmersionEq_apply]

end Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
