module

public import Lib.General.Geometry.LineBundles
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.MinorSeries.CotangentChartPullback
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-!
# Scheme and Open-Immersion Helpers for `ThetaMinorRel`
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Compactification.TateScheme New New.PointFn
open scoped Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section ThetaRelHelpers

lemma appLE_res_theta {X Y : Scheme.{0}} (f : Y ⟶ X) {V' V : X.Opens} (hV'V : V' ≤ V)
    {W : Y.Opens} (hW : W ≤ f ⁻¹ᵁ V') (a₀ : Γ(X, V)) :
    (f.appLE V' W hW).hom (X.presheaf.map (homOfLE hV'V).op a₀) =
      (f.appLE V W (hW.trans (f.preimage_mono hV'V))).hom a₀ := by
  dsimp only [Scheme.Hom.appLE]
  have hnat := ConcreteCategory.congr_hom (f.toShHom.hom.c.naturality (homOfLE hV'V).op) a₀
  change (f.app V').hom (X.presheaf.map (homOfLE hV'V).op a₀) =
    (Y.presheaf.map (homOfLE (f.preimage_mono hV'V)).op).hom ((f.app V).hom a₀) at hnat
  rw [ConcreteCategory.comp_apply, CommRingCat.hom_comp, RingHom.comp_apply, hnat,
    ← RingHom.comp_apply, ← CommRingCat.hom_comp, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma appLE_comp_theta {X Y Z : Scheme.{0}} (g : Z ⟶ Y) (f : Y ⟶ X)
    {U : X.Opens} {V : Y.Opens} {W : Z.Opens} (hV : V ≤ f ⁻¹ᵁ U) (hW : W ≤ g ⁻¹ᵁ V) (a : Γ(X, U)) :
    (g.appLE V W hW).hom ((f.appLE U V hV).hom a) =
      ((g ≫ f).appLE U W (hW.trans (g.preimage_mono hV))).hom a := by
  dsimp only [Scheme.Hom.appLE]
  have hnat := ConcreteCategory.congr_hom (g.toShHom.hom.c.naturality (homOfLE hV).op) ((f.app U).hom a)
  change (g.app V).hom (Y.presheaf.map (homOfLE hV).op ((f.app U).hom a)) =
    (Z.presheaf.map (homOfLE (g.preimage_mono hV)).op).hom ((g.app (f ⁻¹ᵁ U)).hom ((f.app U).hom a)) at hnat
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, CommRingCat.hom_comp,
    RingHom.comp_apply, hnat, ← RingHom.comp_apply, ← CommRingCat.hom_comp,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma ofSection_appLE_comp_eq {S S' : Scheme.{0}} {W : S.Opens} {U₀ : S'.Opens}
    (p : S' ⟶ S) (q : Spec (.of ℂ) ⟶ S') (hU₀W : U₀ ≤ p ⁻¹ᵁ W)
    (hqU₀ : New.LandsIn q U₀) (x : Γ(S, W)) :
    ofSection ((p.appLE W U₀ hU₀W).hom x) (.of ℂ) q = ofSection x (.of ℂ) (q ≫ p) := by
  have hqU₀_top : (⊤ : (Spec (.of ℂ)).Opens) ≤ q ⁻¹ᵁ U₀ :=
    ((landsIn_iff_preimage_eq_top_gen q U₀).mp hqU₀).ge
  have hqpW : New.LandsIn (q ≫ p) W := fun z hz ↦ hU₀W (hqU₀ hz)
  rw [ofSection_eq hqU₀, ofSection_eq hqpW]
  exact congrArg (Scheme.ΓSpecIso (.of ℂ)).hom.hom (appLE_comp_theta q p hU₀W hqU₀_top x)

lemma mem_basicOpen_of_ofSection_ne_zero_theta {S : Scheme.{0}} {V : S.Opens}
    (q : Spec (.of ℂ) ⟶ S) (hqV : New.LandsIn q V) {a : Γ(S, V)}
    (ha : ofSection a (.of ℂ) q ≠ 0) :
    New.LandsIn q (S.basicOpen a) := by
  have hle : (⊤ : (Spec (.of ℂ)).Opens) ≤ q ⁻¹ᵁ V :=
    ((landsIn_iff_preimage_eq_top_gen q V).mp hqV).ge
  let c : Γ(Spec (.of ℂ), ⊤) := (q.appLE V ⊤ hle).hom a
  have hc_unit : IsUnit c := by
    have hval : ofSection a (.of ℂ) q = (Scheme.ΓSpecIso (.of ℂ)).hom.hom c := by
      rw [ofSection_eq hqV a]; rfl
    have hc0 : (Scheme.ΓSpecIso (.of ℂ)).hom.hom c ≠ 0 := hval ▸ ha
    have hinv : IsUnit ((Scheme.ΓSpecIso (.of ℂ)).inv.hom ((Scheme.ΓSpecIso (.of ℂ)).hom.hom c)) :=
      (Ne.isUnit hc0).map _
    simpa [← ConcreteCategory.comp_apply, ← RingHom.comp_apply] using hinv
  have htop : (Spec (.of ℂ)).basicOpen c = ⊤ := (Spec (.of ℂ)).basicOpen_of_isUnit hc_unit
  have htop' : (Spec (.of ℂ)).basicOpen ((q.app V).hom a) = ⊤ := by
    have hres_top : (Spec (.of ℂ)).basicOpen c ≤ (Spec (.of ℂ)).basicOpen ((q.app V).hom a) := by
      change (Spec (.of ℂ)).basicOpen
        ((Spec (.of ℂ)).presheaf.map (homOfLE hle).op ((q.app V).hom a)) ≤ _
      rw [(Spec (.of ℂ)).basicOpen_res ((q.app V).hom a) (homOfLE hle).op]
      exact inf_le_right
    exact top_le_iff.mp (htop ▸ hres_top)
  intro pt _
  change pt ∈ q ⁻¹ᵁ S.basicOpen a
  rw [q.preimage_basicOpen a, htop']
  trivial

lemma eq_zero_of_res_eq_zero_theta {Y : Scheme.{0}} [IsIntegral Y]
    (L : Y.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y L]
    {W₀ : Y.Opens} (hW₀ : (W₀ : Set Y).Nonempty) {s : Γ(L, ⊤)}
    (hs : L.presheaf.map W₀.leTop.op s = 0) :
    s = 0 := by
  refine TopCat.Presheaf.section_ext (⟨L.presheaf, L.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat Y)
    ⊤ s 0 fun x _ ↦ ?_
  rw [map_zero]
  obtain ⟨V, tr, hxV⟩ := Scheme.Modules.exists_mem_trivialization L x
  let b : Γ(L, V) := Scheme.Modules.trivializationGenerator L tr
  have hb : L.nonvanishingLocus b = V :=
    Scheme.Modules.nonvanishingLocus_trivializationGenerator tr
  obtain ⟨c, hc⟩ :=
    Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hb.ge (L.presheaf.map V.leTop.op s)
  change c • b = L.presheaf.map V.leTop.op s at hc
  obtain ⟨y, _, hyV, hyW₀⟩ := PreirreducibleSpace.isPreirreducible_univ (X := Y) (V : Set Y) W₀
    V.isOpen W₀.isOpen ⟨x, Set.mem_univ _, hxV⟩ ⟨hW₀.some, Set.mem_univ _, hW₀.some_mem⟩
  let W₁ : Y.Opens := V ⊓ W₀
  have hcb : Y.presheaf.map (homOfLE (inf_le_left : W₁ ≤ V)).op c •
      L.presheaf.map (homOfLE (inf_le_left : W₁ ≤ V)).op b = 0 := by
    rw [← Scheme.Modules.map_smul, hc, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    have heq : (homOfLE (inf_le_left : W₁ ≤ V) ≫ V.leTop : W₁ ⟶ ⊤) =
        homOfLE (inf_le_right : W₁ ≤ W₀) ≫ W₀.leTop := rfl
    rw [← op_comp, heq, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hs, map_zero]
  have hc_res : Y.presheaf.map (homOfLE (inf_le_left : W₁ ≤ V)).op c = 0 :=
    ((Scheme.Modules.le_nonvanishingLocus_iff b (𝟙 V)).mp (by rw [hb]) W₁
      (homOfLE inf_le_left)).injective (by
        rw [Category.comp_id, zero_smul]; exact hcb)
  have hc_germ : Y.presheaf.germ V y hyV c = 0 := by
    rw [← TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE (inf_le_left : W₁ ≤ V)) y ⟨hyV, hyW₀⟩ c,
      hc_res, map_zero]
  have hc0 : c = 0 := germ_injective_of_isIntegral Y y hyV
    (hc_germ.trans (map_zero (Y.presheaf.germ V y hyV).hom).symm)
  have hsV : L.presheaf.map V.leTop.op s = 0 := by rw [← hc, hc0, zero_smul]
  rw [← TopCat.Presheaf.germ_res_apply L.presheaf V.leTop x hxV s, hsV, map_zero]

lemma res_eq_zero_of_pullbackSectionsLE_ι_eq_zero {Y : Scheme.{0}} (M : Y.Modules)
    (W : Y.Opens) (s : Γ(M, ⊤))
    (hs : W.ι.pullbackSectionsLE M ⊤ ⊤ (by simp) s = 0) :
    M.presheaf.map W.leTop.op s = 0 := by
  have himg : W.ι ''ᵁ ⊤ = W := by
    rw [W.ι.image_top_eq_opensRange, W.opensRange_ι]
  have hle_top : ⊤ ≤ W.ι ⁻¹ᵁ (W.ι ''ᵁ ⊤) := by
    rw [W.ι.image_top_eq_opensRange, W.ι.preimage_opensRange]
  have h1 : W.ι.pullbackSectionsLE M ⊤ ⊤ (by simp) s =
      W.ι.pullbackSectionsLE M (W.ι ''ᵁ ⊤) ⊤ hle_top
        (M.presheaf.map (eqToHom himg ≫ W.leTop).op s) :=
    (W.ι.pullbackSectionsLE_map M ⊤ ⊤ (by simp) (eqToHom himg ≫ W.leTop) hle_top s).symm
  rw [h1] at hs
  have hinj : Function.Injective (W.ι.pullbackSectionsLE M (W.ι ''ᵁ ⊤) ⊤ hle_top) := by
    have h2 : (W.ι.pullbackSectionsLE M (W.ι ''ᵁ ⊤) ⊤ hle_top :
        Γ(M, W.ι ''ᵁ ⊤) → _) =
        ((Scheme.Modules.restrictFunctorIsoPullback W.ι).hom.app M).app ⊤ ∘
          (M.restrictAppIso W.ι ⊤).inv :=
      funext fun x ↦ (M.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv W.ι ⊤ x).symm
    rw [h2]
    exact (ConcreteCategory.bijective_of_isIso _).1.comp (ConcreteCategory.bijective_of_isIso _).1
  have hmap0 : M.presheaf.map (eqToHom himg ≫ W.leTop).op s = 0 :=
    hinj (hs.trans (map_zero _).symm)
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at hmap0
  exact (ConcreteCategory.bijective_of_isIso _).1 (hmap0.trans (map_zero _).symm)

lemma isLocalization_clear_denom_theta {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (a₀ : R) (hloc : IsLocalization.Away a₀ S) (c : S) :
    ∃ (b₀ : R) (p : ℕ), algebraMap R S (a₀ ^ p) * c = algebraMap R S b₀ := by
  obtain ⟨⟨b₀, s⟩, hbp⟩ := IsLocalization.surj (Submonoid.powers a₀) c
  obtain ⟨p, hp⟩ := s.2
  change a₀ ^ p = ↑s at hp
  exact ⟨b₀, p, by rw [mul_comm, hp]; exact hbp⟩

end ThetaRelHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
