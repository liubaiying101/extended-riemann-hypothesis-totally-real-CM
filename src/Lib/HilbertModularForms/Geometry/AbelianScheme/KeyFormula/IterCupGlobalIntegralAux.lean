module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.FieldFiberDualityInput
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.HigherDirectImageCech
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.IterCupTwoTorsionFree
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.AffineGluing
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.CechBaseChange
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TopDirectImageIso
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDim
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Invertible

/-!
# Affine Bijectivity of `exposedIterCupExtOfTF` over Integral Schemes with `2 ≠ 0`

Replaces `IsUnit (2 : Γ(S, U))` in `IterCupGlobalAux.exposedIterCupExt_bijective_over_affine` with
`[IsIntegral S]` and `(2 : Γ(S, ⊤)) ≠ 0`, handling characteristic-2 residue fields via
`exposedIterCupExtOfTF_baseChange_injective_field`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

lemma twoTorsionFree_of_projective_of_two_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) {M : Type*} [AddCommGroup M] [Module R M] [Module.Projective R M] :
    ∀ y : M, y + y = 0 → y = 0 := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (Finsupp.linearCombination R (id : M → M)) LinearMap.id
    (fun m ↦ ⟨Finsupp.single m 1, by simp⟩)
  intro y hy
  have h2y : (2 : R) • y = 0 := by rwa [two_smul]
  have h2sy : (2 : R) • s y = 0 := by rw [← _root_.map_smul, h2y, map_zero]
  have hsy0 : s y = 0 := by
    ext m
    have hm : (2 : R) * (s y m) = 0 := by
      have := congrArg (fun f : M →₀ R ↦ f m) h2sy
      simpa [Finsupp.smul_apply, smul_eq_mul] using this
    exact (mul_eq_zero.mp hm).resolve_left h2
  have hid := LinearMap.congr_fun hs y
  rw [LinearMap.comp_apply, LinearMap.id_apply, hsy0, map_zero] at hid
  exact hid.symm

lemma twoTorsionFree_of_linearEquiv {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    (htf : ∀ y : M, y + y = 0 → y = 0) : ∀ z : N, z + z = 0 → z = 0 := by
  intro z hz
  apply e.symm.injective
  rw [map_zero]
  exact htf (e.symm z) (by rw [← map_add, hz, map_zero])

private lemma twoTorsionFree_of_linearEquiv_anyMod {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] {mN : Module R N}
    (e : @LinearEquiv R R _ _ (RingHom.id R) (RingHom.id R) _ _ M N _ _ _ mN)
    (htf : ∀ y : M, y + y = 0 → y = 0) : ∀ z : N, z + z = 0 → z = 0 :=
  @twoTorsionFree_of_linearEquiv R _ M N _ _ _ mN e htf

private lemma twoTorsionFree_of_injective_addMonoidHom {M N : Type*} [AddCommGroup M]
    [AddCommGroup N] (f : M →+ N) (hf : Function.Injective f)
    (htf : ∀ z : N, z + z = 0 → z = 0) : ∀ y : M, y + y = 0 → y = 0 := by
  intro y hy
  apply hf
  rw [map_zero]
  exact htf (f y) (by rw [← map_add, hy, map_zero])

lemma twoTorsionFree_of_projective_open {S : Scheme.{0}} [IsIntegral S]
    (h2_ne : (2 : Γ(S, ⊤)) ≠ 0) {U : S.Opens} (hU : IsAffineOpen U)
    {M : Type*} [AddCommGroup M] [Module Γ(S, U) M] [Module.Projective Γ(S, U) M] :
    ∀ y : M, y + y = 0 → y = 0 := by
  by_cases hne : Nonempty U
  · have : IsDomain Γ(S, U) := IsIntegral.component_integral U
    have h2U : (2 : Γ(S, U)) ≠ 0 := fun h0 ↦
      h2_ne (map_injective_of_isIntegral S (homOfLE le_top : U ⟶ ⊤)
        (by simpa only [map_ofNat, map_zero] using h0))
    exact twoTorsionFree_of_projective_of_two_ne_zero h2U
  · have hEmpty : IsEmpty U := not_nonempty_iff.mp hne
    have hSubR : Subsingleton Γ(S, U) := by
      by_contra hnt
      rw [not_subsingleton_iff_nontrivial] at hnt
      obtain ⟨m, hm⟩ := Ideal.exists_maximal Γ(S, U)
      let p : PrimeSpectrum Γ(S, U) := ⟨m, hm.isPrime⟩
      exact hEmpty.false (hU.isoSpec.inv p)
    intro y _
    have h10 : (1 : Γ(S, U)) = 0 := Subsingleton.elim 1 0
    calc y = (1 : Γ(S, U)) • y := (one_smul _ y).symm
      _ = (0 : Γ(S, U)) • y := by rw [h10]
      _ = 0 := zero_smul _ y

lemma twoTorsionFree_topCoh_preimage {S : Scheme.{0}} [IsLocallyNoetherian S] [IsIntegral S]
    (h2_ne : (2 : Γ(S, ⊤)) ≠ 0) (A : AbelianScheme S) {g : ℕ}
    [SmoothOfRelativeDimension g A.toOver.hom] {M : InvertibleSheaf A.toScheme} {d : ℕ}
    {s : Fin d → Γ(M.obj, ⊤)} (hF : FieldFiberDualityInput A g M s)
    {U : S.Opens} (hU : IsAffineOpen U) :
    ∀ y : Cohomology (SheafOfModules.unit (A.toOver.hom ⁻¹ᵁ U).toScheme.ringCatSheaf) g,
      y + y = 0 → y = 0 :=
  have _ : Module.Projective Γ(S, U) Γ((topDirectImageUnit A hF).obj, U) :=
    ((Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen _).mp
      ((InvertibleSheaf.toFiniteLocallyFree S).obj (topDirectImageUnit A hF)).property U hU).2
  twoTorsionFree_of_linearEquiv_anyMod (higherDirectImageSectionsLinearEquiv A g hU)
    (twoTorsionFree_of_projective_open h2_ne hU (M := Γ((topDirectImageUnit A hF).obj, U)))

private lemma rankAtStalk_ext_of_proj' {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] (n : ℕ) (p : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) (⋀[R]^n M) p = (Module.rankAtStalk (R := R) M p).choose n :=
  exteriorPower.rankAtStalk_eq_choose n p

private lemma smooth_baseChange_loc' {S S' : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (f : S' ⟶ S) :
    SmoothOfRelativeDimension g (A.baseChange f).toOver.hom := by
  rw [AbelianScheme.smoothOfRelativeDimension_iff]
  intro q
  rw [AbelianScheme.relativeDimension_baseChange]
  exact (AbelianScheme.smoothOfRelativeDimension_iff (A := A) (n := g)).mp ‹_› _

/-- Sections of a finite locally free sheaf of constant rank `r` over an affine open `U` form a
finite projective `Γ(S, U)`-module of constant rank `r` at every prime of `Γ(S, U)`. -/
private lemma sections_finite_proj_rank {S : Scheme.{0}} (F : FiniteLocallyFreeSheaf S)
    (r : ℕ) (hr : ∀ x : S, F.rank x = r) {U : S.Opens} (hU : IsAffineOpen U) :
    Module.Finite Γ(S, U) Γ(F.obj, U) ∧ Module.Projective Γ(S, U) Γ(F.obj, U) ∧
      ∀ p : PrimeSpectrum Γ(S, U), Module.rankAtStalk (R := Γ(S, U)) Γ(F.obj, U) p = r := by
  have hfp := (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen F.obj).mp F.property U hU
  refine ⟨hfp.1, hfp.2, fun p ↦ ?_⟩
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let FU := (FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj F
  have h1 : FU.rank p = r :=
    (FiniteLocallyFreeSheaf.rank_pullback_apply hU.fromSpec F p).trans (hr _)
  rw [FiniteLocallyFreeSheaf.rank_apply_eq_rankAtStalk FU p] at h1
  let e1 : Γ(F.obj, U) ≃ₗ[Γ(S, U)] moduleSpecΓFunctor.obj (F.obj.restrict hU.fromSpec) :=
    F.obj.fromSpecSectionsEquiv hU
  let e2 : moduleSpecΓFunctor.obj (F.obj.restrict hU.fromSpec) ≃ₗ[Γ(S, U)]
      moduleSpecΓFunctor.obj FU.obj :=
    ((moduleSpecΓFunctor (R := Γ(S, U))).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app F.obj ≪≫
        eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec F).symm)).toLinearEquiv
  exact (congrFun (Module.rankAtStalk_eq_of_equiv (e1.trans e2)) p).trans h1

private lemma bijective_conj_of_comp_eq_id {R M N : Type*} [CommRing R] [AddCommGroup M]
    {mM : Module R M} [AddCommGroup N] {mN : Module R N}
    (eM : @LinearEquiv R R _ _ (RingHom.id R) (RingHom.id R) _ _ M M _ _ mM mM)
    (eN : @LinearEquiv R R _ _ (RingHom.id R) (RingHom.id R) _ _ N N _ _ mN mN)
    {φ : @LinearMap R R _ _ (RingHom.id R) M N _ _ mM mN}
    {ψ : @LinearMap R R _ _ (RingHom.id R) N M _ _ mN mM}
    (h1 : ψ.comp φ = LinearMap.id) (h2 : φ.comp ψ = LinearMap.id) :
    Function.Bijective (eN.toLinearMap.comp (φ.comp eM.symm.toLinearMap)) := by
  let _ := mM; let _ := mN
  have hφ : Function.Bijective φ :=
    ⟨Function.LeftInverse.injective (LinearMap.congr_fun h1),
      Function.RightInverse.surjective (LinearMap.congr_fun h2)⟩
  exact eN.bijective.comp (hφ.comp eM.symm.bijective)

/-- Pullback on exposed Čech cohomology along any isomorphism over `Spec R` is bijective, with
two-sided inverse given by pullback along `inv f`. -/
private lemma exposedCechPullbackHom_bijective_of_isIso (R : Type) [CommRing R]
    {W X : Scheme.{0}} [W.Over (Spec (.of R))] [X.Over (Spec (.of R))]
    [CompactSpace W] [CompactSpace X]
    [IsSeparated (W ↘ Spec (.of R))] [IsSeparated (X ↘ Spec (.of R))]
    (f : W ⟶ X) [IsIso f] [hf : f.IsOver (Spec (.of R))] (n : ℕ) :
    Function.Bijective (exposedCechPullbackHom R f n) :=
  have _ : (inv f).IsOver (Spec (.of R)) := ⟨by
    rw [← hf.1, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]⟩
  bijective_conj_of_comp_eq_id (cohTwist R X n) (cohTwist R W n)
    ((cechPullbackHom_comp R (inv f) f n).symm.trans
      ((cechPullbackHom_congr R (IsIso.inv_hom_id f) n).trans (cechPullbackHom_id R n)))
    ((cechPullbackHom_comp R f (inv f) n).symm.trans
      ((cechPullbackHom_congr R (IsIso.hom_inv_id f) n).trans (cechPullbackHom_id R n)))

/-- For an abelian scheme `AU → Spec R` of relative dimension `g`, `H¹(AU_p, 𝒪)` has dimension `g`
over every residue field `κ(p)`. -/
private lemma finrank_fiber_one_abelian {R : Type} [CommRing R]
    (AU : AbelianScheme (Spec (.of R))) (g : ℕ) [SmoothOfRelativeDimension g AU.toOver.hom] :
    letI : AU.toScheme.Over (Spec (.of R)) := ⟨AU.toOver.hom⟩
    ∀ p : PrimeSpectrum R,
      Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (AU.toScheme ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj
            (SheafOfModules.unit AU.toScheme.ringCatSheaf)) 1) = g := by
  intro p
  let K := p.asIdeal.ResidueField
  let fp : Spec (.of K) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let Ap := AU.baseChange fp
  have := smooth_baseChange_loc' AU g fp
  let _ : AU.toScheme.Over (Spec (.of R)) := ⟨AU.toOver.hom⟩
  let _ : Module K (Cohomology (SheafOfModules.unit Ap.toScheme.ringCatSheaf) 1) :=
    cohomologyBaseModule K Ap.toScheme _ 1
  exact (cohomologyBaseLinearEquivOfIso K
    (Scheme.Modules.pullbackObjUnitIso
      (pullback.fst (AU.toScheme ↘ Spec (.of R)) fp)) 1).finrank_eq.trans
      (finrank_cohomology_one_abelian_field K Ap g)

/-- Bijectivity of `exposedIterCupExtOfTF` on any scheme `W` isomorphic over `Spec R` to an
abelian scheme `AU → Spec R` over a reduced Noetherian ring `R`, given linear equivalences
identifying `H¹(W, 𝒪)` and `H^g(W, 𝒪)` with finite projective `R`-modules of ranks `g` and `1`. -/
private lemma exposedIterCupExtOfTF_bijective_of_overIso {R : Type} [CommRing R]
    [IsNoetherianRing R] [IsReduced R] (AU : AbelianScheme (Spec (.of R))) {g : ℕ}
    [SmoothOfRelativeDimension g AU.toOver.hom]
    {W : Scheme.{0}} [W.Over (Spec (.of R))] [CompactSpace W]
    [IsSeparated (W ↘ Spec (.of R))]
    (gInv : W ⟶ AU.toScheme) [IsIso gInv]
    (hgInv : letI : AU.toScheme.Over (Spec (.of R)) := ⟨AU.toOver.hom⟩
      gInv.IsOver (Spec (.of R)))
    {Γ1 Γg : Type*} [AddCommGroup Γ1] [Module R Γ1] [AddCommGroup Γg] [Module R Γg]
    (hΓ1 : Module.Finite R Γ1 ∧ Module.Projective R Γ1 ∧
      ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) Γ1 p = g)
    (hΓg : Module.Finite R Γg ∧ Module.Projective R Γg ∧
      ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) Γg p = 1)
    (e1 : letI : Module R (Cohomology (SheafOfModules.unit W.ringCatSheaf) 1) :=
        cohomologyBaseModule R W _ 1
      Γ1 ≃ₗ[R] Cohomology (SheafOfModules.unit W.ringCatSheaf) 1)
    (eg : letI : Module R (Cohomology (SheafOfModules.unit W.ringCatSheaf) g) :=
        cohomologyBaseModule R W _ g
      Γg ≃ₗ[R] Cohomology (SheafOfModules.unit W.ringCatSheaf) g)
    (htfW : ∀ y : Cohomology (SheafOfModules.unit W.ringCatSheaf) g, y + y = 0 → y = 0) :
    Function.Bijective (exposedIterCupExtOfTF R W g htfW) := by
  have hfp1 := finrank_fiber_one_abelian AU g
  let _ : AU.toScheme.Over (Spec (.of R)) := ⟨AU.toOver.hom⟩
  have : CompactSpace AU.toScheme := QuasiCompact.compactSpace_of_compactSpace AU.toOver.hom
  have : IsSeparated (AU.toScheme ↘ Spec (.of R)) := inferInstanceAs (IsSeparated AU.toOver.hom)
  have : gInv.IsOver (Spec (.of R)) := hgInv
  let _ : Module R (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) 1) :=
    cohomologyBaseModule R AU.toScheme _ 1
  let _ : Module R (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) g) :=
    cohomologyBaseModule R AU.toScheme _ g
  let _ : Module R (Cohomology (SheafOfModules.unit W.ringCatSheaf) 1) :=
    cohomologyBaseModule R W _ 1
  let _ : Module R (Cohomology (SheafOfModules.unit W.ringCatSheaf) g) :=
    cohomologyBaseModule R W _ g
  have hpb1 := exposedCechPullbackHom_bijective_of_isIso R gInv 1
  have hpbg := exposedCechPullbackHom_bijective_of_isIso R gInv g
  let eq1 : Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) 1 ≃ₗ[R]
      Cohomology (SheafOfModules.unit W.ringCatSheaf) 1 :=
    LinearEquiv.ofBijective (exposedCechPullbackHom R gInv 1) hpb1
  let eqg : Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) g ≃ₗ[R]
      Cohomology (SheafOfModules.unit W.ringCatSheaf) g :=
    LinearEquiv.ofBijective (exposedCechPullbackHom R gInv g) hpbg
  let f1 := e1.trans eq1.symm
  let fg := eg.trans eqg.symm
  obtain ⟨_, _, hrk1⟩ := hΓ1
  obtain ⟨_, _, hrkg⟩ := hΓg
  have : Module.Finite R (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) 1) :=
    Module.Finite.equiv f1
  have : Module.Projective R (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) 1) :=
    Module.Projective.of_equiv f1
  have : Module.Finite R (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) g) :=
    Module.Finite.equiv fg
  have : Module.Projective R (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) g) :=
    Module.Projective.of_equiv fg
  have hrkExt : ∀ p : PrimeSpectrum R,
      Module.rankAtStalk (R := R)
        (⋀[R]^g (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) 1)) p =
      Module.rankAtStalk (R := R)
        (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) g) p := by
    intro p
    rw [rankAtStalk_ext_of_proj' g p,
      (congrFun (Module.rankAtStalk_eq_of_equiv f1.symm) p).trans (hrk1 p),
      Nat.choose_self,
      (congrFun (Module.rankAtStalk_eq_of_equiv fg.symm) p).trans (hrkg p)]
  have htfAU : ∀ y : Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) g,
      y + y = 0 → y = 0 :=
    twoTorsionFree_of_injective_addMonoidHom
      (exposedCechPullbackHom R gInv g).toAddMonoidHom hpbg.1 htfW
  have hAU_bij : Function.Bijective (exposedIterCupExtOfTF R AU.toScheme g htfAU) := by
    refine bijective_of_residueField_baseChange_injective_proj
      (exposedIterCupExtOfTF R AU.toScheme g htfAU) hrkExt fun p ↦ ?_
    let K := p.asIdeal.ResidueField
    let fp : Spec (.of K) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R K))
    let Ap := AU.baseChange fp
    let _ : Ap.toScheme.Over (Spec (.of K)) := ⟨Ap.toOver.hom⟩
    have : CompactSpace Ap.toScheme := QuasiCompact.compactSpace_of_compactSpace Ap.toOver.hom
    have : IsSeparated (Ap.toScheme ↘ Spec (.of K)) := inferInstanceAs (IsSeparated Ap.toOver.hom)
    let g_p : Ap.toScheme ⟶ AU.toScheme := pullback.fst AU.toOver.hom fp
    let Hp : IsPullback g_p (Ap.toScheme ↘ Spec (.of K)) AU.toOver.hom fp :=
      IsPullback.of_hasPullback AU.toOver.hom fp
    have := smooth_baseChange_loc' AU g fp
    have hb1 : Function.Bijective (cechPullbackBaseChange R K g_p Hp 1) :=
      cechPullbackBaseChange_bijective R K AU g_p Hp 1 g hfp1
    exact exposedIterCupExtOfTF_baseChange_injective_field R K Ap g g_p Hp htfAU hb1
  have hL_bij : Function.Bijective
      ((exposedCechPullbackHom R gInv g).comp (exposedIterCupExtOfTF R AU.toScheme g htfAU)) :=
    hpbg.comp hAU_bij
  rw [exposedCechPullbackHom_iterCupExtOfTF R gInv g htfW htfAU] at hL_bij
  exact (Function.Bijective.of_comp_iff
    (exposedIterCupExtOfTF R W g htfW)
    (eq1.exteriorPower g).bijective).mp hL_bij

/-- Pure scheme geometry: over an affine open `U ⊆ S`, `π⁻¹ U` is isomorphic over `Spec Γ(S, U)`
to the base change `A ×_S Spec Γ(S, U)`. -/
private lemma exists_preimage_iso_baseChange {S : Scheme.{0}} (A : AbelianScheme S)
    {U : S.Opens} (hU : IsAffineOpen U) :
    let W := A.toOver.hom ⁻¹ᵁ U
    let fU : Spec (.of Γ(S, U)) ⟶ S := hU.fromSpec
    letI : W.toScheme.Over (Spec (.of Γ(S, U))) := ⟨(A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom⟩
    letI : (A.baseChange fU).toScheme.Over (Spec (.of Γ(S, U))) := ⟨(A.baseChange fU).toOver.hom⟩
    ∃ (gInv : W.toScheme ⟶ (A.baseChange fU).toScheme),
      IsIso gInv ∧ gInv.IsOver (Spec (.of Γ(S, U))) := by
  dsimp only
  let W := A.toOver.hom ⁻¹ᵁ U
  let fU : Spec (.of Γ(S, U)) ⟶ S := hU.fromSpec
  let AU : AbelianScheme (Spec (.of Γ(S, U))) := A.baseChange fU
  have : IsAffine U.toScheme := hU
  have hpbRest := (isPullback_morphismRestrict A.toOver.hom U).flip
  let gU : AU.toScheme ⟶ W.toScheme :=
    hpbRest.lift (pullback.fst A.toOver.hom fU) (AU.toOver.hom ≫ hU.isoSpec.inv)
      (by rw [Category.assoc]; exact pullback.condition)
  have hgU_fst : gU ≫ (A.toOver.hom ⁻¹ᵁ U).ι = pullback.fst A.toOver.hom fU :=
    hpbRest.lift_fst _ _ _
  have hgU_snd : gU ≫ (A.toOver.hom ∣_ U) = AU.toOver.hom ≫ hU.isoSpec.inv :=
    hpbRest.lift_snd _ _ _
  have hpb' : IsPullback gU AU.toOver.hom (A.toOver.hom ∣_ U) hU.isoSpec.inv :=
    IsPullback.of_right (by rw [hgU_fst]; exact IsPullback.of_hasPullback _ _) hgU_snd hpbRest
  have : IsIso gU := MorphismProperty.of_isPullback hpb'.flip inferInstance
  refine ⟨inv gU, inferInstance, ?_⟩
  let _ : W.toScheme.Over (Spec (.of Γ(S, U))) := ⟨(A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom⟩
  let _ : AU.toScheme.Over (Spec (.of Γ(S, U))) := ⟨AU.toOver.hom⟩
  refine ⟨?_⟩
  have hgU_over : gU ≫ ((A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom) = AU.toOver.hom := by
    rw [← Category.assoc, hgU_snd, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change inv gU ≫ AU.toOver.hom = (A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom
  rw [← hgU_over, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

/-- Over every affine open `U ⊆ S` of a locally Noetherian integral scheme `S` with
`(2 : Γ(S, ⊤)) ≠ 0`, `exposedIterCupExtOfTF` is bijective (including over char 2 fibers!). -/
theorem exposedIterCupExtOfTF_bijective_over_affine {S : Scheme.{0}} [IsLocallyNoetherian S]
    [IsIntegral S] (h2_ne : (2 : Γ(S, ⊤)) ≠ 0) (A : AbelianScheme S) {g : ℕ}
    [SmoothOfRelativeDimension g A.toOver.hom] {M : InvertibleSheaf A.toScheme} {d : ℕ}
    {s : Fin d → Γ(M.obj, ⊤)} (hF : FieldFiberDualityInput A g M s) {U : S.Opens}
    (hU : IsAffineOpen U) :
    let W := A.toOver.hom ⁻¹ᵁ U
    letI : W.toScheme.Over (Spec (.of Γ(S, U))) := ⟨(A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom⟩
    have : CompactSpace W.toScheme := compactSpace_preimage_of_affine A hU
    have : IsSeparated (W.toScheme ↘ Spec (.of Γ(S, U))) := isSeparated_preimage_of_affine A hU
    Function.Bijective (exposedIterCupExtOfTF Γ(S, U) W.toScheme g
      (twoTorsionFree_topCoh_preimage h2_ne A hF hU)) := by
  intro W
  have : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : _root_.IsReduced Γ(S, U) := IsReduced.component_reduced U
  let fU : Spec (.of Γ(S, U)) ⟶ S := hU.fromSpec
  let AU : AbelianScheme (Spec (.of Γ(S, U))) := A.baseChange fU
  have := smooth_baseChange_loc' A g fU
  have h1 := sections_finite_proj_rank
    (firstDirectImageUnit A g) g (firstDirectImageUnit_rank A g) hU
  have hg := sections_finite_proj_rank
    ((InvertibleSheaf.toFiniteLocallyFree S).obj (topDirectImageUnit A hF)) 1
    (fun x ↦ InvertibleSheaf.rank_toFiniteLocallyFree_apply (topDirectImageUnit A hF) x) hU
  obtain ⟨gInv, _, hgInv⟩ := exists_preimage_iso_baseChange A hU
  exact @exposedIterCupExtOfTF_bijective_of_overIso Γ(S, U) _ _ _ AU g _
    W.toScheme ⟨(A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom⟩
    (compactSpace_preimage_of_affine A hU) (isSeparated_preimage_of_affine A hU)
    gInv _ hgInv _ _ _ _ _ _ h1 hg
    (higherDirectImageSectionsLinearEquiv A 1 hU)
    (higherDirectImageSectionsLinearEquiv A g hU)
    (twoTorsionFree_topCoh_preimage h2_ne A hF hU)

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
