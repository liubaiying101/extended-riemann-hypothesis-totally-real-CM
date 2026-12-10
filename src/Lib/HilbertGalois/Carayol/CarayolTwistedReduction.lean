module

public import Lib.General.Geometry.SerreTheorem
public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
import Lib.General.Geometry.GeometricPoints
import Lib.HilbertGalois.Carayol.CarayolThetaStructure
import Lib.Shimura.AbelianScheme.IsogenyFlatness
import Lib.Shimura.AbelianScheme.Pairings
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Frobenius-twisted reductions & rigidity factoring for `CarayolThetaObject` (PEL-free)

Carayol `𝒪_B`-port of `Lib/Shimura/CongruenceRelation/HeckeNeighbours.lean:470–677` (zero
`New.PEL E`):
* `carayolFrobeniusTwist` and `CarayolTwistedReduction`: `l^f`-Frobenius-twisted reduction
  `g : x₀.groupScheme ⟶ x.groupScheme` of an `𝓞 E_d`-linear map `ψ : y.groupScheme ⟶ y'.groupScheme`,
* `exists_carayolTwistedReduction_isIsogeny`: twisted reduction of a linear isogeny with multiplier
  `r` is an isogeny with multiplier `l^f * r`,
* `CarayolTwistedReduction.comp_nsmul_id_eq_zero`: kernel annihilation passes from `ψ` to `g`
  under `CarayolHasSpanningCoords`,
* `carayol_exists_factor_of_conj_pow_smul_factors` & `carayol_eq_of_comp_eq_of_pull_picClass_eq`:
  mutual `(star β_d - b)^n`-factoring of equal-multiplier isogenies identifies `x' = x`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MonoidalCategory
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section TwistedReductionDefs

/-- Absolute `l^f`-Frobenius on `k`-schemes as a natural transformation from the `F^{l^f} ∘ π`-base
change to the `π`-base change over `Spec V`. -/
def carayolFrobeniusTwist {V k : Type} [CommRing V] [Field k] (π : V →+* k)
    (l : ℕ) [Fact l.Prime] [CharP k l] (f : ℕ) :
    Over.map (New.specMap ((iterateFrobenius k l f).comp π)) ⟶ Over.map (New.specMap π) where
  app T := Over.homMk (New.Variety.absFrobenius f T) (by
    have h_frob : New.Variety.absFrobenius f T ≫ T.hom =
        T.hom ≫ New.specMap (iterateFrobenius k l f) :=
      (New.Variety.absFrobenius_comm f T (Over.mk (𝟙 _)) T.hom).trans
        (T.hom ≫= by simpa using! New.Variety.comp_absFrobenius f (Over.mk (𝟙 _)) (𝟙 _))
    simpa [New.specMap] using! h_frob =≫ New.specMap π)
  naturality := by
    intro X Y g
    ext
    exact (New.Variety.absFrobenius_comm (k := k) (l := l) f X Y g.left).symm

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- `g : x₀.groupScheme ⟶ x.groupScheme` is the `l^f`-Frobenius-twisted reduction of
`ψ : y.groupScheme ⟶ y'.groupScheme` along `π : V →+* k`. -/
structure CarayolTwistedReduction {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H]
    {Lg : AddSubgroup H} {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
    {inclH : H →+ Lev} {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {V k : Type} [CommRing V] [Field k] {π : V →+* k} {l f : ℕ} [Fact l.Prime] [CharP k l]
    {y y' : CarayolThetaObject X (Spec (CommRingCat.of V))}
    {x₀ x : CarayolThetaObject X (Spec (CommRingCat.of k))}
    {hx₀ : New.specMap π ≫ y = x₀}
    {hx : New.specMap ((iterateFrobenius k l f).comp π) ≫ y' = x}
    (qx₀ : New.IsGroupBaseChange (New.specMap π) (y.pullbackMap hx₀))
    (qx : New.IsGroupBaseChange (New.specMap ((iterateFrobenius k l f).comp π)) (y'.pullbackMap hx))
    (ψ : y.groupScheme ⟶ y'.groupScheme) (g : x₀.groupScheme ⟶ x.groupScheme) : Prop where
  pointEquiv_comp : ∀ {T : Over (Spec (CommRingCat.of k))} (u : T ⟶ x₀.groupScheme),
    qx.pointEquiv (u ≫ g) = (carayolFrobeniusTwist π l f).app T ≫ qx₀.pointEquiv u ≫ ψ
  isLinear : New.IsLinear (R := 𝓞 (cmCompositum F d)) g
  pullSection_comp : ∀ a : 𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y.groupScheme,
    qx₀.pullSection a ≫ g = qx.pullSection (a ≫ ψ)

end TwistedReductionDefs

section Helpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
  {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
  [NumberField.IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H]
  {Lg : AddSubgroup H} {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
  {inclH : H →+ Lev} {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
  {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}

omit [NumberField.IsTotallyReal F] in
private lemma carayol_hasClassLaws {T : Scheme} (x : CarayolThetaObject X T) :
    CarayolClassLaws (F := F) (d := d) x.lineBundle.picClass :=
  ⟨fun U u v ↦ by simpa [CarayolThetaObject.lineBundle, x.isGroupBaseChange.atPoint_picClass_pull]
    using X.class_laws.1 (x.isGroupBaseChange.pointEquiv u) (x.isGroupBaseChange.pointEquiv v),
   fun U u v ↦ by simpa [New.Pic.pairing, CarayolThetaObject.lineBundle,
      x.isGroupBaseChange.atPoint_picClass_pull]
    using X.class_laws.2 (x.isGroupBaseChange.pointEquiv u) (x.isGroupBaseChange.pointEquiv v)⟩

omit [NumberField.IsTotallyReal F] in
private lemma carayol_isGroupBaseChange_pullbackMap {T₀ T : Scheme}
    {x₀ : CarayolThetaObject X T₀} {x : CarayolThetaObject X T} {f : T₀ ⟶ T} (hf : f ≫ x = x₀) :
    New.IsGroupBaseChange f (x.pullbackMap hf) := by
  have h_comp : (x.pullbackMap hf).left ≫ x.toFamily.left = x₀.toFamily.left :=
    x.isGroupBaseChange.isPullback.lift_fst _ _ _
  have h_square : IsPullback ((x.pullbackMap hf).left ≫ x.toFamily.left)
      x₀.groupScheme.hom X.total.hom x₀ := by
    simpa only [h_comp] using x₀.isGroupBaseChange.isPullback
  have hx₀_bc := x₀.isGroupBaseChange
  subst hf
  refine ⟨.of_right h_square (x.pullbackMap rfl).w x.isGroupBaseChange.isPullback, fun {U} ↦ ?_⟩
  let e := hx₀_bc.pointEquiv ≪≫ₗ (x.isGroupBaseChange.pointEquiv (T := (Over.map f).obj U)).symm
  have he u : (Over.map f).map u ≫ x.pullbackMap rfl = e u :=
    x.isGroupBaseChange.pointEquiv.eq_symm_apply.mpr (Over.OverMorphism.ext (u.left ≫= h_comp))
  exact ⟨fun u v ↦ by rw [he, he, he, e.map_add], fun c u ↦ by rw [he, he, e.map_smul]⟩

omit [NumberField.IsTotallyReal F] in
private lemma carayol_lineBundle_eq_pull {T₀ T : Scheme}
    {x₀ : CarayolThetaObject X T₀} {x : CarayolThetaObject X T} {f : T₀ ⟶ T} (hf : f ≫ x = x₀) :
    x₀.lineBundle = x.lineBundle.pull (x.pullbackMap hf).left :=
  (congrArg X.lineBundle.pull (x.isGroupBaseChange.isPullback.lift_fst _ _ _).symm).trans
    (New.LineBundle.pull_comp _ _ _)

omit [NumberField.IsTotallyReal F] in
private lemma carayol_pairing_smul_eq_of_comp_eq_smul {k : Type} [Field k] [IsAlgClosed k] {μ : ℕ}
    {x₀ x x' : CarayolThetaObject X (Spec (CommRingCat.of k))}
    (g : x₀.groupScheme ⟶ x.groupScheme) (g' : x₀.groupScheme ⟶ x'.groupScheme)
    [New.IsLinear (R := 𝓞 (cmCompositum F d)) g] [New.IsLinear (R := 𝓞 (cmCompositum F d)) g']
    [New.IsIsogeny g]
    (hg : New.Pic.pull g.left x.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (hg' : New.Pic.pull g'.left x'.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    {j : x.groupScheme ⟶ x'.groupScheme} (c : 𝓞 (cmCompositum F d)) (hj : g ≫ j = c • g')
    ⦃T : Over (Spec (CommRingCat.of k))⦄ (u : T ⟶ x.groupScheme) (v : T ⟶ x₀.groupScheme) :
    x.lineBundle.picClass.pairing (u ≫ (c • 𝟙 x.groupScheme)) (v ≫ g) =
      x'.lineBundle.picClass.pairing (u ≫ j) (v ≫ g') := by
  refine New.Variety.pairing_eq_of_fpqc_cover (.id_horiz _) g (c • 𝟙 x.groupScheme) g j g' ?_ u v
  simp [hj, hg, hg', ← New.IsLinear.smul_comp, ← New.Variety.pairing_comp]

private lemma carayol_eq_zero_of_pairing_eq_zero_self {k B : Type} [Field k] {l : ℕ}
    [Fact l.Prime] [CharP k l] [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
    {x : CarayolThetaObject X (Spec (CommRingCat.of k))} (hrig : CarayolHasSpanningCoords x)
    (hcard_unit : IsUnit (Nat.card H : k)) (y : New.specOver k B ⟶ x.groupScheme) (m : ℕ)
    {C : CommRingCat} (a : Spec C ⟶ Spec (CommRingCat.of B)) [Nontrivial C]
    (h_pow_zero : l ^ m • (Over.homMk a : Over.mk (a ≫ (New.specOver k B).hom) ⟶
      New.specOver k B) ≫ y = 0)
    (hpair : ∀ ⦃T' : Over (Spec (CommRingCat.of k))⦄ (u : T' ⟶ New.specOver k B)
      (w : T' ⟶ x.groupScheme), x.lineBundle.picClass.pairing (u ≫ y) w = 0) :
    y = 0 := by
  have h_gen : ∀ (x₁ : CarayolThetaObject X (Spec (CommRingCat.of k))) (hx₁ : x = x₁),
      (l ^ m • (Over.homMk a : Over.mk (a ≫ (New.specOver k B).hom) ⟶ New.specOver k B) ≫
        (y ≫ eqToHom (congrArg CarayolThetaObject.groupScheme hx₁)) = 0) ∧
      (∀ ⦃T' : Over (Spec (CommRingCat.of k))⦄ (u : T' ⟶ New.specOver k B)
        (w : T' ⟶ x₁.groupScheme),
        x₁.lineBundle.picClass.pairing
          (u ≫ y ≫ eqToHom (congrArg CarayolThetaObject.groupScheme hx₁)) w = 0) := by
    rintro x₁ rfl; exact ⟨by simpa using h_pow_zero, fun T' u w ↦ by simpa using hpair u w⟩
  obtain ⟨h1, h2⟩ := h_gen (𝟙 _ ≫ x) (Category.id_comp x).symm
  have h_res := carayol_eq_zero_of_pairing_eq_zero hrig hcard_unit (b := 𝟙 _)
    (t := (New.specOver k B).hom) _ m a h1 h2
  have h_un : ∀ (x₁ : CarayolThetaObject X (Spec (CommRingCat.of k))) (hx₁ : x = x₁),
      y ≫ eqToHom (congrArg CarayolThetaObject.groupScheme hx₁) = 0 → y = 0 := by
    rintro x₁ rfl; simp
  exact h_un (𝟙 _ ≫ x) (Category.id_comp x).symm h_res

end Helpers

section TwistedReductionTheorems

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
  {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
  [NumberField.IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H]
  {Lg : AddSubgroup H} {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
  {inclH : H →+ Lev} {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
  {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}

/-- Existence of a twisted reduction isogeny `g` with multiplier `l^f * r = M ≠ 0` from a linear
isogeny `ψ : y.groupScheme ⟶ y'.groupScheme` over `V` with multiplier `r`. -/
theorem exists_carayolTwistedReduction_isIsogeny {V k : Type} [CommRing V] [Field k]
    [IsAlgClosed k] {π : V →+* k} (hπ : Function.Surjective π) {l f : ℕ} [Fact l.Prime]
    [CharP k l] {y y' : CarayolThetaObject X (Spec (CommRingCat.of V))}
    {x₀ : CarayolThetaObject X (Spec (CommRingCat.of k))} (hx₀ : New.specMap π ≫ y = x₀)
    (ψ : y.groupScheme ⟶ y'.groupScheme) [New.IsIsogeny ψ]
    [New.IsLinear (R := 𝓞 (cmCompositum F d)) ψ] {r M : ℕ} [NeZero M]
    (hψ_cls : New.Pic.pull ψ.left y'.lineBundle.picClass = r • y.lineBundle.picClass)
    (h_mul : l ^ f * r = M) :
    ∃ (x : CarayolThetaObject X (Spec (CommRingCat.of k)))
      (hx : New.specMap ((iterateFrobenius k l f).comp π) ≫ y' = x)
      (qx₀ : New.IsGroupBaseChange (New.specMap π) (y.pullbackMap hx₀))
      (qx : New.IsGroupBaseChange (New.specMap ((iterateFrobenius k l f).comp π)) (y'.pullbackMap hx))
      (g : x₀.groupScheme ⟶ x.groupScheme),
      CarayolTwistedReduction qx₀ qx ψ g ∧
      New.Pic.pull g.left x.lineBundle.picClass = M • x₀.lineBundle.picClass ∧
      New.IsIsogeny g := by
  let _ := ‹NumberField.IsTotallyReal F›
  let x : CarayolThetaObject X (Spec (CommRingCat.of k)) :=
    New.specMap ((iterateFrobenius k l f).comp π) ≫ y'
  have hx : New.specMap ((iterateFrobenius k l f).comp π) ≫ y' = x := rfl
  have qx₀ : New.IsGroupBaseChange (New.specMap π) (y.pullbackMap hx₀) :=
    carayol_isGroupBaseChange_pullbackMap hx₀
  have qx : New.IsGroupBaseChange (New.specMap ((iterateFrobenius k l f).comp π))
      (y'.pullbackMap hx) :=
    carayol_isGroupBaseChange_pullbackMap hx
  obtain ⟨g, h_pt, h_lin, h_sec⟩ :=
    qx₀.exists_hom_baseChange qx (carayolFrobeniusTwist π l f) ψ
  have hg : CarayolTwistedReduction qx₀ qx ψ g := ⟨h_pt, h_lin, h_sec⟩
  have hg_cls : New.Pic.pull g.left x.lineBundle.picClass = M • x₀.lineBundle.picClass := by
    have h_frob : l ^ f • x₀.lineBundle.picClass =
        (x₀.lineBundle.pull (New.Variety.absFrobenius f x₀.groupScheme)).picClass :=
      New.Variety.picClass_pull_absFrobenius f x₀.groupScheme
        (X.embeds.of_isPullback x₀.isGroupBaseChange.isPullback).isLinearSystem
    rw [← h_mul, mul_nsmul, h_frob,
      carayol_lineBundle_eq_pull hx, carayol_lineBundle_eq_pull hx₀]
    have h_pull : New.Pic.pull (qx.pointEquiv (𝟙 x₀.groupScheme ≫ g)).left
        y'.lineBundle.picClass =
      New.Pic.pull ((carayolFrobeniusTwist π l f).app x₀.groupScheme ≫
        qx₀.pointEquiv (𝟙 x₀.groupScheme) ≫ ψ).left y'.lineBundle.picClass := by
      rw [hg.pointEquiv_comp]
    simpa [← New.Pic.pull_picClass, New.Pic.pull_comp, hψ_cls,
      New.IsGroupBaseChange.pointEquiv_apply, carayolFrobeniusTwist] using h_pull
  have hg_surj : Surjective g.left := by
    have : IsClosedImmersion (y'.pullbackMap hx).left :=
      IsClosedImmersion.isStableUnderBaseChange.of_isPullback qx.isPullback.flip
        (.spec_of_surjective _ ((bijective_iterateFrobenius k l f).surjective.comp hπ))
    refine ⟨fun c' ↦ ?_⟩
    obtain ⟨a, ha⟩ := ψ.left.surjective ((y'.pullbackMap hx).left c')
    obtain ⟨c, hc, -⟩ := Scheme.exists_preimage_of_isPullback qx₀.isPullback a _
      (by simpa [New.specMap, ← ψ.w, ha, -Over.w] using
        congrArg (fun φ ↦ φ.base c') (y'.pullbackMap hx).w)
    refine ⟨c, (y'.pullbackMap hx).left.isClosedEmbedding.injective ?_⟩
    simpa [ha, hc, carayolFrobeniusTwist, New.Variety.absFrobenius_apply,
      New.IsGroupBaseChange.pointEquiv_apply] using
      congrArg (fun φ ↦ φ.left c) (hg.pointEquiv_comp (𝟙 x₀.groupScheme))
  have hg_isog : New.IsIsogeny g :=
    New.Variety.isIsogeny_of_locallyQuasiFinite g
      (New.Variety.locallyQuasiFinite_of_pull_picClass
        (X.embeds.of_isPullback x₀.isGroupBaseChange.isPullback) NeZero.out hg_cls)
      hg_surj
  exact ⟨x, hx, qx₀, qx, g, hg, hg_cls, hg_isog⟩

/-- Kernel annihilation descends from `ψ` to a twisted reduction `g` under rigidity
`CarayolHasSpanningCoords x₀`. -/
theorem CarayolTwistedReduction.comp_nsmul_id_eq_zero {V k : Type} [CommRing V] [Field k]
    {π : V →+* k} {l f : ℕ} [Fact l.Prime] [CharP k l]
    {y y' : CarayolThetaObject X (Spec (CommRingCat.of V))}
    {x₀ x : CarayolThetaObject X (Spec (CommRingCat.of k))}
    {hx₀ : New.specMap π ≫ y = x₀}
    {hx : New.specMap ((iterateFrobenius k l f).comp π) ≫ y' = x}
    {qx₀ : New.IsGroupBaseChange (New.specMap π) (y.pullbackMap hx₀)}
    {qx : New.IsGroupBaseChange (New.specMap ((iterateFrobenius k l f).comp π)) (y'.pullbackMap hx)}
    {ψ : y.groupScheme ⟶ y'.groupScheme} {g : x₀.groupScheme ⟶ x.groupScheme}
    (hg : CarayolTwistedReduction qx₀ qx ψ g) (h_rigid : CarayolHasSpanningCoords x₀)
    (hcard_unit : IsUnit (Nat.card H : k)) {μ : ℕ}
    (h_cls : New.Pic.pull g.left x.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (h_ker : ∀ ⦃T : Over (Spec (CommRingCat.of V))⦄ (a : T ⟶ y.groupScheme),
      a ≫ ψ = 0 → a ≫ (μ • 𝟙 y.groupScheme) = 0)
    (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
    (u : New.specOver k B ⟶ x₀.groupScheme) (hu : u ≫ g = 0) :
    u ≫ (μ • 𝟙 x₀.groupScheme) = 0 := by
  have hg_lin := hg.isLinear
  let a₀ : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of B) :=
    ((carayolFrobeniusTwist π l f).app (New.specOver k B)).left
  refine carayol_eq_zero_of_pairing_eq_zero_self h_rigid hcard_unit _ 0 a₀ ?_ fun T' v w ↦ ?_
  · simp only [pow_zero, one_smul]
    refine qx₀.pointEquiv.map_eq_zero_iff.mp ?_
    have h_frob_ψ : ((carayolFrobeniusTwist π l f).app (New.specOver k B) ≫
        qx₀.pointEquiv u) ≫ ψ = 0 := by
      simp [← hg.pointEquiv_comp, hu]
    simpa [New.Variety.eq_zero_iff_factors_zero_section,
      New.IsGroupBaseChange.pointEquiv_apply, qx₀.nsmul_id_comp] using h_ker _ h_frob_ψ
  · obtain ⟨h_parallelogram, -⟩ := carayol_hasClassLaws x₀
    have h_pair : (μ • x₀.lineBundle.picClass).pairing (v ≫ u) w =
        x.lineBundle.picClass.pairing ((v ≫ u) ≫ g) (w ≫ g) := by
      rw [← h_cls, New.Variety.pairing_comp]
    rw [New.comp_nsmul, Category.comp_id, New.comp_nsmul,
      ← h_parallelogram.nsmul_pairing_eq_pairing_nsmul, h_pair]
    simp [Category.assoc, hu, New.Pic.pairing.eq_1]

/-- Mutual `(star β_d - b)^n`-factoring of equal-multiplier linear isogenies `g, g'` out of `x₀`
over `k` (`l^n` killing `ker g'`, `x` rigid) implies `g` factors directly through `g'`. -/
theorem carayol_exists_factor_of_conj_pow_smul_factors {k : Type} [Field k] [IsAlgClosed k]
    {l n : ℕ} [Fact l.Prime] [CharP k l] {b : ℤ} {μ : ℕ}
    {x₀ x x' : CarayolThetaObject X (Spec (CommRingCat.of k))}
    (g : x₀.groupScheme ⟶ x.groupScheme) (g' : x₀.groupScheme ⟶ x'.groupScheme)
    [New.IsLinear (R := 𝓞 (cmCompositum F d)) g] [New.IsLinear (R := 𝓞 (cmCompositum F d)) g']
    [New.IsIsogeny g] [New.IsIsogeny g']
    (h_cop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (h_rigid : CarayolHasSpanningCoords x) (hcard_unit : IsUnit (Nat.card H : k))
    (hg : New.Pic.pull g.left x.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (hg' : New.Pic.pull g'.left x'.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (h_killed : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
      (u : New.specOver k B ⟶ x₀.groupScheme), u ≫ g' = 0 → u ≫ (l ^ n • 𝟙 x₀.groupScheme) = 0)
    {ν : x.groupScheme ⟶ x'.groupScheme}
    (hν : g ≫ ν = (star (carayolHalfInt F d) - b) ^ n • g')
    {ν' : x'.groupScheme ⟶ x.groupScheme} [New.IsAdditive ν']
    (hν' : g' ≫ ν' = (star (carayolHalfInt F d) - b) ^ n • g) :
    ∃ j : x'.groupScheme ⟶ x.groupScheme, New.IsAdditive j ∧ g' ≫ j = g := by
  refine New.Variety.exists_isAdditive_comp_eq_of_isIsogeny g' g
    fun B _ _ _ _ _ u hu ↦ ?_
  have h_conj : u ≫ ((star (carayolHalfInt F d) - b) ^ n • g) = 0 := by
    simp [← hν', reassoc_of% hu]
  have h_self : u ≫ ((carayolHalfInt F d - b) ^ n • g) = 0 := by
    refine carayol_eq_zero_of_pairing_eq_zero_self h_rigid hcard_unit _ n (𝟙 _) ?_ fun T a c ↦ ?_
    · have h_l_pow : l ^ n • u = 0 := by simpa [New.comp_nsmul] using h_killed B u hu
      rw [← New.comp_nsmul, ← New.nsmul_comp, h_l_pow]
      simp
    · have h_ν : x.lineBundle.picClass.pairing
            ((a ≫ u) ≫ g) ((star (carayolHalfInt F d) - b) ^ n • c) = 0 := by
        have h0 := carayol_pairing_smul_eq_of_comp_eq_smul g g' hg hg' _ hν c (a ≫ u)
        rw [New.Variety.pairing_comm, New.ModuleObj.comp_smul, Category.comp_id] at h0
        simpa [Category.assoc, hu, New.Pic.pairing.eq_1] using h0
      rw [New.ModuleObj.comp_smul, New.ModuleObj.comp_smul,
        (carayol_hasClassLaws x).pairing_pow_smul_adjoint]
      simpa [Category.assoc] using h_ν
  obtain ⟨c₁, c₂, h_bezout⟩ :
      ∃ c₁ c₂ : 𝓞 (cmCompositum F d),
        c₁ * (carayolHalfInt F d - b) ^ n + c₂ * (star (carayolHalfInt F d) - b) ^ n = 1 :=
    h_cop.pow
  have h_comb :
      u ≫ ((c₁ * (carayolHalfInt F d - b) ^ n + c₂ * (star (carayolHalfInt F d) - b) ^ n) • g) =
        u ≫ ((1 : 𝓞 (cmCompositum F d)) • g) := by
    rw [h_bezout]
  simpa [add_smul, mul_smul, h_conj, h_self, New.comp_add] using h_comb.symm

/-- Rigidity identification of two equal-multiplier isogeny targets `x', x` related by `g' ≫ j = g`
preserving base map and level points. -/
theorem carayol_eq_of_comp_eq_of_pull_picClass_eq {k : Type} [Field k] [IsAlgClosed k] {μ : ℕ}
    {x₀ x x' : CarayolThetaObject X (Spec (CommRingCat.of k))}
    (g : x₀.groupScheme ⟶ x.groupScheme) (g' : x₀.groupScheme ⟶ x'.groupScheme)
    [New.IsLinear (R := 𝓞 (cmCompositum F d)) g] [New.IsLinear (R := 𝓞 (cmCompositum F d)) g']
    [New.IsIsogeny g'] (h_rigid : CarayolHasSpanningCoords x')
    (hg : New.Pic.pull g.left x.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (hg' : New.Pic.pull g'.left x'.lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (h_base : x' ≫ τ = x ≫ τ) {j : x'.groupScheme ⟶ x.groupScheme} [New.IsAdditive j]
    (hj : g' ≫ j = g) (h_level : ∀ s : Lev, x'.levelPoints s ≫ j = x.levelPoints s) :
    x' = x ∧ j.left ≫ x.toFamily.left = x'.toFamily.left := by
  let _ := ‹NumberField.IsTotallyReal F›
  have hj_lin : New.IsLinear (R := 𝓞 (cmCompositum F d)) j := by
    refine ⟨fun c ↦ (Over.epi_of_epi_left g').left_cancellation _ _ ?_⟩
    simpa [← Category.assoc, ← hj] using New.IsLinear.smul_id_comp (f := g) c
  have hj_one : g' ≫ j = (1 : 𝓞 (cmCompositum F d)) • g := by rw [one_smul, hj]
  have hj_pair : ∀ ⦃T : Over (Spec (CommRingCat.of k))⦄ (u v : T ⟶ x'.groupScheme),
      x'.lineBundle.picClass.pairing u v = x.lineBundle.picClass.pairing (u ≫ j) (v ≫ j) :=
    New.Variety.pairing_eq_of_fpqc_cover (.id_horiz _) g' (𝟙 _) (𝟙 _) j j fun T a v ↦ by
      simpa [New.Variety.pairing_comm, hj] using
        carayol_pairing_smul_eq_of_comp_eq_smul g' g hg' hg 1 hj_one v a
  have h_cls : x'.lineBundle.picClass.atPoint (𝟙 x'.groupScheme) = x.lineBundle.picClass.atPoint j :=
    calc
      _ = x'.lineBundle.picClass.pairing (carayolHalfInt F d • 𝟙 x'.groupScheme) (𝟙 x'.groupScheme) +
          x'.lineBundle.picClass.atPoint 0 := ((carayol_hasClassLaws x').2 0 (𝟙 _)).2
      _ = x.lineBundle.picClass.pairing (carayolHalfInt F d • j) j +
          x.lineBundle.picClass.atPoint 0 := by
        simpa using hj_pair (carayolHalfInt F d • 𝟙 x'.groupScheme) (𝟙 x'.groupScheme)
      _ = _ := ((carayol_hasClassLaws x).2 0 j).2.symm
  have h_gen : ∀ (z : CarayolThetaObject X (Spec (CommRingCat.of k))), z = x' →
      (New.HasConstFunctions z.groupScheme.hom ∧
        Submodule.span k (Set.range (New.Variety.coordSection
          (X.embeds.isLinearSystem.pull z.toFamily.left))) = ⊤) →
      New.HasConstFunctions x'.groupScheme.hom ∧
      Submodule.span k (Set.range (New.Variety.coordSection
        (X.embeds.isLinearSystem.pull x'.toFamily.left))) = ⊤ := by
    rintro z rfl h; exact h
  have h_rig' := h_gen (New.specMap (RingHom.id k) ≫ x')
    (by simp [New.specMap, Spec.map_id]) (h_rigid k (RingHom.id k))
  obtain ⟨c₁, hc₁⟩ := X.theta_law x' x'.isGroupBaseChange
  obtain ⟨c₂, hc₂⟩ := X.theta_law x x.isGroupBaseChange
  have h_pull : x.lineBundle.pull j.left = x'.lineBundle :=
    hc₁.pull_eq_of_picClass_eq h_rig'.1 h_rig'.2 hc₂ X.odd_card_H j
      (fun s ↦ h_level (inclH s)) h_cls
  have h_eq : x' = x := by
    refine X.eq_of_level_coords_eq x' x h_base fun l ↦ ?_
    have h_coord (z : CarayolThetaObject X (Spec (CommRingCat.of k))) :
        X.lineBundle.pull (z ≫ (X.levelPoints l).left) =
          z.lineBundle.pull (z.levelPoints l).left := by
      rw [← z.isGroupBaseChange.pullSection_comp (X.levelPoints l), New.LineBundle.pull_comp]
      rfl
    rw [h_coord x', h_coord x, ← h_pull, ← New.LineBundle.pull_comp, ← Over.comp_left, h_level l]
  have h_w : (j.left ≫ x.toFamily.left) ≫ X.total.hom = x'.toFamily.left ≫ X.total.hom := by
    rw [Category.assoc, x.toFamily.w]
    dsimp only [Over.map_obj_hom]
    rw [← Category.assoc, j.w, ← h_eq]
    exact x'.toFamily.w.symm
  exact ⟨h_eq, X.embeds.ext ((New.LineBundle.pull_comp _ _ _).trans h_pull) h_w⟩

end TwistedReductionTheorems

end Lib.HilbertGalois.Carayol
