module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PushforwardExact
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TopDirectImageAux
public import Mathlib.AlgebraicGeometry.AffineScheme
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Flasque
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.CategoryTheory.Abelian.AcyclicResolution
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion

/-!
# Acyclic Resolutions Compute Higher Direct Images (Link 6)

Proves `higherDirectImageIsoHomologyOfAcyclic`: any resolution `ι : ℱ[0] ⟶ K` on `X` whose terms
have vanishing positive cohomology over `f⁻¹ U` for every affine open `U ⊆ Y` computes `R^n f_* ℱ`
as `H^n(f_* K)` in `Y.Modules` (via `CategoryTheory.Functor.rightDerivedObjIsoOfResolution`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- The class of `𝒪_X`-modules with vanishing positive cohomology over `f⁻¹ U` for every affine
open `U ⊆ Y`. -/
def isAffinePreimageAcyclic {X Y : Scheme.{0}} (f : X ⟶ Y) : ObjectProperty X.Modules :=
  fun M ↦ ∀ (U : Y.Opens) (q : ℕ), IsAffineOpen U → 0 < q →
    Subsingleton (Cohomology (M.restrict (f ⁻¹ᵁ U).ι) q)

instance isAffinePreimageAcyclic_isClosedUnderIsomorphisms {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (isAffinePreimageAcyclic f).IsClosedUnderIsomorphisms where
  of_iso {_ _} e hM U q hU hq :=
    have := hM U q hU hq
    (Scheme.Modules.cohomologyAddEquivOfIso
      ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).mapIso e) q).symm.injective.subsingleton

lemma isAffinePreimageAcyclic_of_injective {X Y : Scheme.{0}} (f : X ⟶ Y)
    (M : X.Modules) [Injective M] : isAffinePreimageAcyclic f M := by
  intro U q _ hq
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq)
  have : TopCat.Presheaf.IsFlasque M.presheaf := Scheme.Modules.isFlasque_of_injective M
  have : Subsingleton (cohomologyOn M (k + 1) (f ⁻¹ᵁ U).ι.opensRange) :=
    Scheme.Modules.subsingleton_cohomologyOn_succ_of_isFlasque M k (f ⁻¹ᵁ U).ι.opensRange
  exact ((Scheme.Modules.cohomologyOnOpensRangeIso (f ⁻¹ᵁ U).ι M (k + 1)).addCommGroupIsoToAddEquiv.symm).injective.subsingleton

lemma isAffinePreimageAcyclic_X₃ {X Y : Scheme.{0}} (f : X ⟶ Y)
    (SC : ShortComplex X.Modules) (hSC : SC.ShortExact)
    (h₁ : isAffinePreimageAcyclic f SC.X₁) (h₂ : isAffinePreimageAcyclic f SC.X₂) :
    isAffinePreimageAcyclic f SC.X₃ := by
  intro U q hU hq
  exact subsingleton_cohomology_X₃ (shortExact_map_restrictFunctor (f ⁻¹ᵁ U).ι hSC) q (q + 1) rfl
    (h₂ U q hU hq) (h₁ U (q + 1) hU (Nat.succ_pos q))

lemma shortExact_pushforward_of_isAffinePreimageAcyclic {X Y : Scheme.{0}} (f : X ⟶ Y)
    (SC : ShortComplex X.Modules) (hSC : SC.ShortExact)
    (h₁ : isAffinePreimageAcyclic f SC.X₁) (_ : isAffinePreimageAcyclic f SC.X₂) :
    (SC.map (Scheme.Modules.pushforward f)).ShortExact := by
  have : (Scheme.Modules.pushforward f).Additive :=
    (Scheme.Modules.pushforward f).additive_of_preserves_binary_products
  have h := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    (Scheme.Modules.pushforward f)).mp inferInstance SC hSC
  have hepi : Epi ((Scheme.Modules.pushforward f).map SC.g) := by
    apply Scheme.Modules.Hom.epi_of_surjective_on_affineOpens
    intro U hU
    rw [Scheme.Modules.pushforward_map_app]
    let j := (f ⁻¹ᵁ U).ι
    have hSj : (SC.map (Scheme.Modules.restrictFunctor j)).ShortExact :=
      shortExact_map_restrictFunctor j hSC
    have hsurjTop : Function.Surjective (((Scheme.Modules.restrictFunctor j).map SC.g).app ⊤) :=
      sections_surjective hSj (h₁ U 1 hU zero_lt_one)
    have himg : j ''ᵁ (⊤ : (f ⁻¹ᵁ U).toScheme.Opens) = f ⁻¹ᵁ U := by
      ext x; constructor
      · rintro ⟨y, -, rfl⟩; exact y.2
      · intro hx; exact ⟨⟨x, hx⟩, trivial, rfl⟩
    have hcomm := Scheme.Modules.restrictFunctor_map_app_restrictAppIso_hom j SC.g ⊤
    intro y
    change ∃ z : Γ(SC.X₂, f ⁻¹ᵁ U), SC.g.app (f ⁻¹ᵁ U) z = y
    let e2 : Γ(SC.X₂.restrict j, ⊤) ≅ Γ(SC.X₂, f ⁻¹ᵁ U) :=
      SC.X₂.restrictAppIso j ⊤ ≪≫ eqToIso (congrArg (fun V ↦ Γ(SC.X₂, V)) himg)
    let e3 : Γ(SC.X₃.restrict j, ⊤) ≅ Γ(SC.X₃, f ⁻¹ᵁ U) :=
      SC.X₃.restrictAppIso j ⊤ ≪≫ eqToIso (congrArg (fun V ↦ Γ(SC.X₃, V)) himg)
    obtain ⟨x, hx⟩ := hsurjTop (e3.inv y)
    refine ⟨e2.hom x, ?_⟩
    have hsq : ((Scheme.Modules.restrictFunctor j).map SC.g).app ⊤ ≫ e3.hom =
        e2.hom ≫ SC.g.app (f ⁻¹ᵁ U) := by
      have hnat_eq : ∀ {V₁ V₂ : X.Opens} (h : V₁ = V₂),
          SC.g.app V₁ ≫ (eqToIso (congrArg (fun V ↦ Γ(SC.X₃, V)) h)).hom =
            (eqToIso (congrArg (fun V ↦ Γ(SC.X₂, V)) h)).hom ≫ SC.g.app V₂ := by
        rintro V _ rfl; simp
      dsimp only [e2, e3, Iso.trans_hom]
      rw [← Category.assoc, hcomm, Category.assoc, hnat_eq himg, ← Category.assoc]
    have hstep := ConcreteCategory.congr_hom hsq x
    simp only [ConcreteCategory.comp_apply] at hstep
    exact (hstep.symm.trans (congrArg e3.hom hx)).trans (Iso.inv_hom_id_apply e3 y)
  exact { exact := h.1, mono_f := h.2, epi_g := hepi }

/-- **Acyclic resolutions compute higher direct images in `Y.Modules`:**
given a resolution `ι : ℱ[0] ⟶ K` whose terms are `isAffinePreimageAcyclic f`,
`R^n f_* ℱ ≅ H^n(f_* K)` in `Y.Modules` for every `n : ℕ`. -/
def higherDirectImageIsoHomologyOfAcyclic {X Y : Scheme.{0}} (f : X ⟶ Y)
    {ℱ : X.Modules} {K : CochainComplex X.Modules ℕ}
    (ι : (CochainComplex.single₀ X.Modules).obj ℱ ⟶ K) [QuasiIso ι]
    (hK : ∀ n, isAffinePreimageAcyclic f (K.X n)) (n : ℕ) :
    (f.higherDirectImage n).obj ℱ ≅
      (HomologicalComplex.homologyFunctor Y.Modules (ComplexShape.up ℕ) n).obj
        (((Scheme.Modules.pushforward f).mapHomologicalComplex _).obj K) :=
  letI := (Scheme.Modules.pushforward f).additive_of_preserves_binary_products
  Functor.rightDerivedObjIsoOfResolution (Scheme.Modules.pushforward f)
    (isAffinePreimageAcyclic f) (isAffinePreimageAcyclic_of_injective f)
    (isAffinePreimageAcyclic_X₃ f) (shortExact_pushforward_of_isAffinePreimageAcyclic f) ι hK n

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
