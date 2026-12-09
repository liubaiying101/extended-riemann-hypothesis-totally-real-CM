module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.AnalyticEval
import Mathlib.Tactic.Lemma

/-!
# Abstract Hartogs Restriction Bijectivity Helpers (`HartogsHelpers`)

Provides `openImmersion_appLE_bijective_of_codim_two`: for any open immersion `j : X ⟶ Y` and open
`W : Y.Opens` with `W.toScheme` normal and locally Noetherian such that every point of
`W \ (W ∩ j.opensRange)` has coheight `≥ 2`, the pullback map `Γ(Y, W) →+* Γ(X, j ⁻¹ᵁ W)` is
bijective. Abstracting over free scheme variables prevents kernel ζ-expansion on concrete models.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp

/-- Abstract Hartogs bijectivity along an open immersion `j : X ⟶ Y` whose complement in `W` has
codimension `≥ 2`. -/
lemma openImmersion_appLE_bijective_of_codim_two {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j]
    (W : Y.Opens) (V : X.Opens) (hpre : j ⁻¹ᵁ W = V)
    [IsLocallyNoetherian W.toScheme] [IsNormalScheme W.toScheme]
    (hcodim : ∀ x ∉ W.ι ⁻¹ᵁ j.opensRange, 2 ≤ Order.coheight x) :
    Function.Bijective ((j.appLE W V hpre.ge).hom) := by
  let f : Γ(Y, W) →+* Γ(X, V) := (j.appLE W V hpre.ge).hom
  let U_W : W.toScheme.Opens := W.ι ⁻¹ᵁ j.opensRange
  have hbij_hartogs : Function.Bijective (W.toScheme.presheaf.map U_W.leTop.op).hom :=
    (hartogsRingEquivOfCodimTwo U_W hcodim).bijective
  have hrng_sub : Set.range (V.ι ≫ j) ⊆ Set.range (U_W.ι ≫ W.ι) := by
    rintro _ ⟨y, rfl⟩
    have hyW : j (V.ι y) ∈ W := by
      have hyV : V.ι y ∈ (V : Set X) := y.2
      exact (congrArg (fun O : X.Opens ↦ V.ι y ∈ (O : Set X)) hpre.symm).mp hyV
    exact ⟨⟨⟨j (V.ι y), hyW⟩, ⟨V.ι y, rfl⟩⟩, rfl⟩
  let ι_res : V.toScheme ⟶ U_W.toScheme := IsOpenImmersion.lift (U_W.ι ≫ W.ι) (V.ι ≫ j) hrng_sub
  have hι_res_comp : ι_res ≫ U_W.ι ≫ W.ι = V.ι ≫ j := IsOpenImmersion.lift_fac _ _ hrng_sub
  have hι_res_iso : IsIso ι_res := by
    have : IsOpenImmersion ι_res := IsOpenImmersion.of_comp ι_res (U_W.ι ≫ W.ι)
    refine isIso_of_isOpenImmersion_of_opensRange_eq_top _ (TopologicalSpace.Opens.ext ?_)
    ext ⟨⟨x, hxW⟩, hxU⟩
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨y, hy⟩ := hxU
    have hyV : y ∈ V := by
      rw [← hpre]
      change j y ∈ (W : Set Y)
      have hy' : j y = x := hy
      rwa [hy']
    refine ⟨⟨y, hyV⟩, ?_⟩
    apply (U_W.ι ≫ W.ι).isOpenEmbedding.injective
    exact (congrArg (fun g : V.toScheme ⟶ Y ↦ g ⟨y, hyV⟩) hι_res_comp).trans hy
  have hbij_ι : Function.Bijective ι_res.appTop.hom := by
    let e_iso : V.toScheme ≅ U_W.toScheme := asIso ι_res
    have hL : e_iso.inv.appTop ≫ ι_res.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop]; change (e_iso.hom ≫ e_iso.inv).appTop = _
      rw [e_iso.hom_inv_id]; exact Scheme.Hom.id_appTop
    have hR : ι_res.appTop ≫ e_iso.inv.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop]; change (e_iso.inv ≫ e_iso.hom).appTop = _
      rw [e_iso.inv_hom_id]; exact Scheme.Hom.id_appTop
    exact Function.bijective_iff_has_inverse.mpr ⟨e_iso.inv.appTop.hom,
      fun x ↦ ConcreteCategory.congr_hom hR x, fun x ↦ ConcreteCategory.congr_hom hL x⟩
  have hcongr : ∀ {g₁ g₂ : V.toScheme ⟶ Y} (h : g₁ = g₂)
      (h₁ : ⊤ ≤ g₁ ⁻¹ᵁ W) (h₂ : ⊤ ≤ g₂ ⁻¹ᵁ W),
      g₁.appLE W ⊤ h₁ = g₂.appLE W ⊤ h₂ := by rintro g₁ _ rfl _ _; rfl
  have hpre_V : ⊤ ≤ V.ι ⁻¹ᵁ V := V.ι_preimage_self.ge
  have hpre_W : ⊤ ≤ W.ι ⁻¹ᵁ W := W.ι_preimage_self.ge
  have htop_inv (Z : Scheme.{0}) (O : Z.Opens) (hO : ⊤ ≤ O.ι ⁻¹ᵁ O) :
      O.ι.appLE O ⊤ hO = O.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl
  have htop_open (Z : Scheme.{0}) (O : Z.Opens) :
      O.ι.appLE ⊤ ⊤ (Scheme.Hom.preimage_top O.ι).ge =
        Z.presheaf.map O.leTop.op ≫ O.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    exact (congrArg Z.presheaf.map (Subsingleton.elim _ _)).trans (Z.presheaf.map_comp _ _)
  have h_eq : j.appLE W V hpre.ge ≫ V.topIso.inv =
      W.topIso.inv ≫ W.toScheme.presheaf.map U_W.leTop.op ≫ U_W.topIso.inv ≫ ι_res.appTop := by
    rw [← htop_inv X V hpre_V, Scheme.Hom.appLE_comp_appLE (f := V.ι) (g := j),
      hcongr hι_res_comp.symm _ (by rw [hι_res_comp, Scheme.Hom.comp_preimage, hpre]; exact hpre_V),
      ← Scheme.Hom.appLE_comp_appLE (f := ι_res) (g := U_W.ι ≫ W.ι) (U := W) (V := ⊤) (W := ⊤)
        (by rw [Scheme.Hom.comp_preimage]; exact (U_W.ι.preimage_mono hpre_W).trans' le_top)
        (Scheme.Hom.preimage_top ι_res).ge,
      ← Scheme.Hom.appLE_comp_appLE (f := U_W.ι) (g := W.ι) (U := W) (V := ⊤) (W := ⊤)
        hpre_W (Scheme.Hom.preimage_top U_W.ι).ge,
      htop_inv Y W hpre_W, htop_open W.toScheme U_W]
    have hι_top : ι_res.appLE ⊤ ⊤ (Scheme.Hom.preimage_top ι_res).ge = ι_res.appTop :=
      Scheme.Hom.appLE_eq_app ι_res
    rw [hι_top]
    simp only [Category.assoc]
  have hfac : f = ((V.topIso.hom).hom.comp
      ((ι_res.appTop.hom.comp ((U_W.topIso.inv).hom.comp
        ((W.toScheme.presheaf.map U_W.leTop.op).hom.comp (W.topIso.inv).hom))))) := by
    ext a
    have h1 := congrArg V.topIso.hom.hom (ConcreteCategory.congr_hom h_eq a)
    have hinv : V.topIso.hom.hom (V.topIso.inv.hom (f a)) = f a := by
      change (V.topIso.inv ≫ V.topIso.hom).hom (f a) = f a
      rw [Iso.inv_hom_id]; rfl
    exact hinv.symm.trans h1
  change Function.Bijective f
  rw [hfac]
  exact ((ConcreteCategory.bijective_of_isIso V.topIso.hom).comp
    (hbij_ι.comp ((ConcreteCategory.bijective_of_isIso U_W.topIso.inv).comp
      (hbij_hartogs.comp (ConcreteCategory.bijective_of_isIso W.topIso.inv)))))

end Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
