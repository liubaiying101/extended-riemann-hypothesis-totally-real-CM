module

public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Cohomology.AffinenessCriterion
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.AffineChart
import TauCeti.CategoryTheory.Thin

/-!
# Affineness of Nilpotent Thickenings

Proves that a nilpotent thickening of an affine scheme is affine (EGA I / Stacks 01ZT), via
Serre's affineness criterion
(`AlgebraicGeometry.Scheme.isAffine_of_subsingleton_cohomology_one_idealSheaf`).

## Main results

* `Lib.AlgebraicGeometry.Degeneration.isAffine_of_isFirstOrderThickening`: a first-order
  thickening of an affine scheme is affine.
* `Lib.AlgebraicGeometry.Degeneration.isAffine_of_isThickening_ker_pow_eq_bot`: any thickening of
  an affine scheme whose ideal sheaf is nilpotent is affine.
* `Lib.AlgebraicGeometry.Degeneration.isAffine_of_isPullback_thickening`: base change of a
  nilpotent thickening with affine total space has affine target.
* `Lib.AlgebraicGeometry.Degeneration.isAffineOpen_of_isAffineOpen_preimage`: an open subset
  whose preimage along a nilpotent thickening is affine is itself affine.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.AlgebraicGeometry.Degeneration

universe u

section Helpers

private lemma map_mem_ideal_smul_top {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (I : Ideal R) {x : A} (hx : x ∈ I • (⊤ : Submodule R A)) :
    f x ∈ I • (⊤ : Submodule R B) := by
  refine Submodule.smul_induction_on hx (fun r hr y _ ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by rw [_root_.map_add]; exact add_mem h₁ h₂)
  rw [_root_.map_smul]
  exact Submodule.smul_mem_smul hr Submodule.mem_top

private lemma mem_ideal_smul_top_iff_of_linearEquiv {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (e : A ≃ₗ[R] B) (I : Ideal R) (x : A) :
    e x ∈ I • (⊤ : Submodule R B) ↔ x ∈ I • (⊤ : Submodule R A) :=
  ⟨fun hx ↦ by simpa using map_mem_ideal_smul_top e.symm.toLinearMap I hx,
    fun hx ↦ map_mem_ideal_smul_top e.toLinearMap I hx⟩

private lemma isPullback_affineChart {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    {U : X.Opens} (hU : IsAffineOpen U) :
    IsPullback (i.affineChart ⟨U, hU⟩)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (i.ker.ideal ⟨U, hU⟩))))
      i hU.fromSpec := by
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  refine ⟨⟨i.affineChart_comp ⟨U, hU⟩⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ ?_) ?_ ?_ ?_⟩⟩
  · refine IsOpenImmersion.lift (i.affineChart ⟨U, hU⟩) s.fst fun z ⟨y, hy⟩ ↦ ?_
    subst hy
    rw [i.mem_range_affineChart_iff ⟨U, hU⟩, ← Scheme.Hom.comp_apply, s.condition,
      Scheme.Hom.comp_apply]
    have hmem : hU.fromSpec (s.snd y) ∈ Set.range hU.fromSpec := ⟨s.snd y, rfl⟩
    rw [hU.range_fromSpec] at hmem
    exact hmem
  · intro s
    exact IsOpenImmersion.lift_fac _ _ _
  · intro s
    let l := IsOpenImmersion.lift (i.affineChart ⟨U, hU⟩) s.fst
      (fun z ⟨y, hy⟩ ↦ by
        subst hy
        rw [i.mem_range_affineChart_iff ⟨U, hU⟩, ← Scheme.Hom.comp_apply, s.condition,
          Scheme.Hom.comp_apply]
        have hmem : hU.fromSpec (s.snd y) ∈ Set.range hU.fromSpec := ⟨s.snd y, rfl⟩
        rw [hU.range_fromSpec] at hmem
        exact hmem)
    have hl : l ≫ i.affineChart ⟨U, hU⟩ = s.fst := IsOpenImmersion.lift_fac _ _ _
    refine (cancel_mono hU.fromSpec).mp ?_
    calc l ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (i.ker.ideal ⟨U, hU⟩))) ≫
          hU.fromSpec
        = l ≫ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (i.ker.ideal ⟨U, hU⟩))) ≫
            hU.fromSpec) := (Category.assoc _ _ _).symm
      _ = l ≫ (i.affineChart ⟨U, hU⟩ ≫ i) := by rw [i.affineChart_comp ⟨U, hU⟩]
      _ = (l ≫ i.affineChart ⟨U, hU⟩) ≫ i := (Category.assoc _ _ _).symm
      _ = s.fst ≫ i := by rw [hl]
      _ = s.snd ≫ hU.fromSpec := s.condition
  · intro s m hm₁ _
    exact (cancel_mono (i.affineChart ⟨U, hU⟩)).mp
      (hm₁.trans (IsOpenImmersion.lift_fac _ _ _).symm)

private noncomputable def fromSpecPullbackΓEquiv {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (N : X.Modules) :
    Γ(N, U) ≃ₗ[Γ(X, U)]
      (moduleSpecΓFunctor (R := Γ(X, U))).obj ((Scheme.Modules.pullback hU.fromSpec).obj N) :=
  let _ : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let e₁ := N.fromSpecSectionsEquiv hU
  let iso := (restrictFunctorIsoPullback hU.fromSpec).app N
  let Q := (Scheme.Modules.pullback hU.fromSpec).obj N
  { toFun x := Q.moduleSpecΓAddEquiv.symm (iso.hom.app ⊤ (e₁ x))
    invFun y := e₁.symm (iso.inv.app ⊤ (Q.moduleSpecΓAddEquiv y))
    left_inv x := by
      dsimp only
      rw [Q.moduleSpecΓAddEquiv.apply_symm_apply]
      have h : iso.inv.app ⊤ (iso.hom.app ⊤ (e₁ x)) = e₁ x := by
        rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, iso.hom_inv_id,
          Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
      rw [h, e₁.symm_apply_apply]
    right_inv y := by
      dsimp only
      rw [e₁.apply_symm_apply]
      have h : iso.hom.app ⊤ (iso.inv.app ⊤ (Q.moduleSpecΓAddEquiv y)) = Q.moduleSpecΓAddEquiv y := by
        rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, iso.inv_hom_id,
          Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
      rw [h, Q.moduleSpecΓAddEquiv.symm_apply_apply]
    map_add' x₁ x₂ := by simp only [map_add]
    map_smul' r x := by
      dsimp only
      rw [RingHom.id_apply, e₁.map_smul, Scheme.Modules.smul_Spec_def,
        Functor.map_apply_eq_self, Hom.app_smul, Q.moduleSpecΓAddEquiv_symm_smul] }

private lemma fromSpecPullbackΓEquiv_naturality {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {M N : X.Modules} (ψ : M ⟶ N) (x : Γ(M, U)) :
    fromSpecPullbackΓEquiv hU N (ψ.app U x) =
      (moduleSpecΓFunctor (R := Γ(X, U))).map ((Scheme.Modules.pullback hU.fromSpec).map ψ)
        (fromSpecPullbackΓEquiv hU M x) := by
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  change ((Scheme.Modules.pullback hU.fromSpec).obj N).moduleSpecΓAddEquiv.symm
      (((restrictFunctorIsoPullback hU.fromSpec).app N).hom.app ⊤ (N.fromSpecSectionsEquiv hU (ψ.app U x))) =
    (moduleSpecΓFunctor (R := Γ(X, U))).map ((Scheme.Modules.pullback hU.fromSpec).map ψ)
      (((Scheme.Modules.pullback hU.fromSpec).obj M).moduleSpecΓAddEquiv.symm
        (((restrictFunctorIsoPullback hU.fromSpec).app M).hom.app ⊤ (M.fromSpecSectionsEquiv hU x)))
  rw [← Hom.fromSpecSectionsEquiv_naturality M ψ hU x]
  have hnat := congr($( (restrictFunctorIsoPullback hU.fromSpec).hom.naturality ψ ).app ⊤
    (M.fromSpecSectionsEquiv hU x))
  simp only [Hom.comp_app, ConcreteCategory.comp_apply] at hnat
  change ((restrictFunctorIsoPullback hU.fromSpec).app N).hom.app ⊤
      (((restrictFunctor hU.fromSpec).map ψ).app ⊤ (M.fromSpecSectionsEquiv hU x)) =
    ((Scheme.Modules.pullback hU.fromSpec).map ψ).app ⊤
      (((restrictFunctorIsoPullback hU.fromSpec).app M).hom.app ⊤ (M.fromSpecSectionsEquiv hU x))
    at hnat
  rw [hnat, Hom.moduleSpecΓAddEquiv_symm_naturality]

private lemma unit_app_surjective_and_ker {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (N : X.Modules) [N.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) :
    let u : N ⟶ (pushforward i).obj ((Scheme.Modules.pullback i).obj N) :=
      (pullbackPushforwardAdjunction i).unit.app N
    Function.Surjective (u.app U) ∧
      LinearMap.ker ((sectionsFunctor U).map u).hom = i.ker.ideal ⟨U, hU⟩ • ⊤ := by
  intro u
  let jU := hU.fromSpec
  have : IsOpenImmersion jU := hU.isOpenImmersion_fromSpec
  let jZ := i.affineChart ⟨U, hU⟩
  let φ : Γ(X, U) ⟶ CommRingCat.of (Γ(X, U) ⧸ i.ker.ideal ⟨U, hU⟩) :=
    CommRingCat.ofHom (Ideal.Quotient.mk (i.ker.ideal ⟨U, hU⟩))
  have hpb := isPullback_affineChart i hU
  have : IsIso ((pushforwardBaseChange hpb.toCommSq).app ((Scheme.Modules.pullback i).obj N)) :=
    isIso_pushforwardBaseChange_app hpb ((Scheme.Modules.pullback i).obj N)
  have hunit := pullback_map_unit_comp_pushforwardBaseChange_app hpb.toCommSq N
  let τ : (Scheme.Modules.pullback (Spec.map φ)).obj ((Scheme.Modules.pullback jU).obj N) ⟶
      (Scheme.Modules.pullback jZ).obj ((Scheme.Modules.pullback i).obj N) :=
    (pullbackComp (Spec.map φ) jU).hom.app N ≫
      (pullbackCongr hpb.w.symm).hom.app N ≫
      (pullbackComp jZ i).inv.app N
  have : IsIso τ := inferInstance
  have hunitΓ :
      moduleSpecΓFunctor.map ((Scheme.Modules.pullback jU).map u) ≫
          moduleSpecΓFunctor.map
            ((pushforwardBaseChange hpb.toCommSq).app ((Scheme.Modules.pullback i).obj N)) =
        moduleSpecΓFunctor.map ((pullbackPushforwardAdjunction (Spec.map φ)).unit.app
            ((Scheme.Modules.pullback jU).obj N)) ≫
          moduleSpecΓFunctor.map ((pushforward (Spec.map φ)).map τ) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (moduleSpecΓFunctor (R := Γ(X, U))).map hunit
  let e₁ := fromSpecPullbackΓEquiv hU N
  let e₂ := fromSpecPullbackΓEquiv hU ((pushforward i).obj ((Scheme.Modules.pullback i).obj N))
  have hnat : e₂.toLinearMap ∘ₗ ((sectionsFunctor U).map u).hom =
      ((moduleSpecΓFunctor (R := Γ(X, U))).map ((Scheme.Modules.pullback jU).map u)).hom ∘ₗ
        e₁.toLinearMap := by
    ext x
    exact fromSpecPullbackΓEquiv_naturality hU u x
  have hφsurj : Function.Surjective φ.hom := Ideal.Quotient.mk_surjective
  have hspec_surj : Function.Surjective
      (moduleSpecΓFunctor.map ((pullbackPushforwardAdjunction (Spec.map φ)).unit.app
        ((Scheme.Modules.pullback jU).obj N))) :=
    CommRingCat.Hom.moduleSpecΓFunctor_map_unit_surjective hφsurj _
  have hspec_ker : LinearMap.ker
      (moduleSpecΓFunctor.map ((pullbackPushforwardAdjunction (Spec.map φ)).unit.app
        ((Scheme.Modules.pullback jU).obj N))).hom = i.ker.ideal ⟨U, hU⟩ • ⊤ := by
    rw [CommRingCat.Hom.ker_moduleSpecΓFunctor_map_unit hφsurj _]
    simp [φ, Ideal.mk_ker]
  have hbij_b := ConcreteCategory.bijective_of_isIso
    (moduleSpecΓFunctor.map
      ((pushforwardBaseChange hpb.toCommSq).app ((Scheme.Modules.pullback i).obj N)))
  have hbij_p := ConcreteCategory.bijective_of_isIso
    (moduleSpecΓFunctor.map ((pushforward (Spec.map φ)).map τ))
  have hf_surj : Function.Surjective
      (moduleSpecΓFunctor.map ((Scheme.Modules.pullback jU).map u)) := by
    have hrhs : Function.Surjective
        (moduleSpecΓFunctor.map ((pullbackPushforwardAdjunction (Spec.map φ)).unit.app
            ((Scheme.Modules.pullback jU).obj N)) ≫
          moduleSpecΓFunctor.map ((pushforward (Spec.map φ)).map τ)) :=
      hbij_p.surjective.comp hspec_surj
    rw [← hunitΓ] at hrhs
    intro y
    obtain ⟨x, hx⟩ := hrhs (moduleSpecΓFunctor.map
      ((pushforwardBaseChange hpb.toCommSq).app ((Scheme.Modules.pullback i).obj N)) y)
    exact ⟨x, hbij_b.injective hx⟩
  refine ⟨?_, ?_⟩
  · intro y
    obtain ⟨z, hz⟩ := hf_surj (e₂ y)
    refine ⟨e₁.symm z, e₂.injective ?_⟩
    have hcomp := LinearMap.congr_fun hnat (e₁.symm z)
    change e₂ (u.app U (e₁.symm z)) =
      moduleSpecΓFunctor.map ((Scheme.Modules.pullback jU).map u) (e₁ (e₁.symm z)) at hcomp
    rw [e₁.apply_symm_apply] at hcomp
    exact hcomp.trans hz
  · have hker_f : LinearMap.ker
        (moduleSpecΓFunctor.map ((Scheme.Modules.pullback jU).map u)).hom =
        i.ker.ideal ⟨U, hU⟩ • ⊤ := by
      have h1 : LinearMap.ker
          (moduleSpecΓFunctor.map ((Scheme.Modules.pullback jU).map u)).hom =
          LinearMap.ker (moduleSpecΓFunctor.map ((Scheme.Modules.pullback jU).map u) ≫
            moduleSpecΓFunctor.map
              ((pushforwardBaseChange hpb.toCommSq).app ((Scheme.Modules.pullback i).obj N))).hom := by
        ext x
        simp only [LinearMap.mem_ker, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
        exact ⟨fun hx ↦ by rw [hx, map_zero],
          fun hx ↦ hbij_b.injective (hx.trans (map_zero _).symm)⟩
      have h2 : LinearMap.ker (moduleSpecΓFunctor.map
            ((pullbackPushforwardAdjunction (Spec.map φ)).unit.app
              ((Scheme.Modules.pullback jU).obj N)) ≫
            moduleSpecΓFunctor.map ((pushforward (Spec.map φ)).map τ)).hom =
          i.ker.ideal ⟨U, hU⟩ • ⊤ := by
        rw [← hspec_ker]
        ext x
        simp only [LinearMap.mem_ker, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
        exact ⟨fun hx ↦ hbij_p.injective (hx.trans (map_zero _).symm),
          fun hx ↦ by rw [hx, map_zero]⟩
      rw [h1, hunitΓ, h2]
    ext x
    have hcomp : e₂ (((sectionsFunctor U).map u).hom x) =
        (moduleSpecΓFunctor.map ((Scheme.Modules.pullback jU).map u)).hom (e₁ x) :=
      LinearMap.congr_fun hnat x
    have hmem : x ∈ LinearMap.ker ((sectionsFunctor U).map u).hom ↔
        e₁ x ∈ LinearMap.ker (moduleSpecΓFunctor.map ((Scheme.Modules.pullback jU).map u)).hom := by
      rw [LinearMap.mem_ker, LinearMap.mem_ker]
      refine ⟨fun hx ↦ ?_, fun hx ↦ e₂.injective ?_⟩
      · rw [← hcomp, hx]
        exact _root_.map_zero e₂
      · rw [hcomp, hx]
        exact (_root_.map_zero e₂).symm
    rw [hmem, hker_f]
    exact mem_ideal_smul_top_iff_of_linearEquiv e₁ (i.ker.ideal ⟨U, hU⟩) x

end Helpers

/-- A first-order thickening of an affine scheme is affine. -/
theorem isAffine_of_isFirstOrderThickening {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsFirstOrderThickening i] [IsAffine Z] : IsAffine X := by
  have hi : IsHomeomorph i.base := IsUniversalHomeomorphism.isHomeomorph i
  have : CompactSpace X := ⟨by
    simpa only [Set.image_univ_of_surjective hi.surjective] using
      isCompact_univ.image hi.continuous⟩
  refine Scheme.isAffine_of_subsingleton_cohomology_one_idealSheaf X fun J ↦ ?_
  let M : X.Modules := J.sheaf
  let u : M ⟶ (pushforward i).obj ((Scheme.Modules.pullback i).obj M) :=
    (pullbackPushforwardAdjunction i).unit.app M
  have : Epi u := Hom.epi_of_surjective_on_affineOpens u fun U hU ↦
    (unit_app_surjective_and_ker i M hU).1
  let K : X.Modules := kernel u
  have : K.IsQuasicoherent := isQuasicoherent_kernel u
  let uK : K ⟶ (pushforward i).obj ((Scheme.Modules.pullback i).obj K) :=
    (pullbackPushforwardAdjunction i).unit.app K
  have : IsIso uK := by
    refine Hom.isIso_of_isBasis uK (B := fun U : X.affineOpens ↦ U.val)
      (by rw [Subtype.range_coe]; exact X.isBasis_affineOpens) fun U ↦ ?_
    rw [ConcreteCategory.isIso_iff_bijective]
    have ⟨hsurj, hker⟩ := unit_app_surjective_and_ker i K U.property
    refine ⟨?_, hsurj⟩
    have hsmul : (i.ker.ideal U) • (⊤ : Submodule Γ(X, U) ((sectionsFunctor U.val).obj K)) = ⊥ := by
      rw [eq_bot_iff]
      intro k hk
      refine Submodule.smul_induction_on hk (fun a ha x _ ↦ ?_) (fun _ _ hx hy ↦ add_mem hx hy)
      have hι : ((sectionsFunctor U.val).map (kernel.ι u)).hom x ∈
          LinearMap.ker ((sectionsFunctor U.val).map u).hom := by
        rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp,
          kernel.condition, Functor.map_zero]
        rfl
      rw [(unit_app_surjective_and_ker i M U.property).2] at hι
      have ha0 : a • ((sectionsFunctor U.val).map (kernel.ι u)).hom x = 0 := by
        refine Submodule.smul_induction_on hι (fun b hb y _ ↦ ?_) (fun _ _ h₁ h₂ ↦ by
          rw [smul_add, h₁, h₂, add_zero])
        rw [smul_smul]
        have hab : a * b ∈ (i.ker * i.ker).ideal U := Ideal.mul_mem_mul ha hb
        rw [IsFirstOrderThickening.ker_mul_self, Scheme.IdealSheafData.ideal_bot] at hab
        rw [Ideal.mem_bot.mp hab, zero_smul]
      have hmono : Mono ((sectionsFunctor U.val).map (kernel.ι u)) := Functor.map_mono _ _
      have hinj : Function.Injective ((sectionsFunctor U.val).map (kernel.ι u)).hom :=
        (ModuleCat.mono_iff_injective _).mp hmono
      apply hinj
      rw [_root_.map_smul, ha0, _root_.map_zero]
    rw [hsmul] at hker
    have hinj' : Function.Injective ((sectionsFunctor U.val).map uK).hom :=
      LinearMap.ker_eq_bot.mp hker
    exact fun x y hxy ↦ hinj' hxy
  have hM : Subsingleton (Cohomology ((pushforward i).obj ((Scheme.Modules.pullback i).obj M)) 1) :=
    (cohomologyPushforwardIso i _ 1).addCommGroupIsoToAddEquiv.toEquiv.subsingleton
  have hK : Subsingleton (Cohomology K 1) := by
    have hK' : Subsingleton (Cohomology
        ((pushforward i).obj ((Scheme.Modules.pullback i).obj K)) 1) :=
      (cohomologyPushforwardIso i _ 1).addCommGroupIsoToAddEquiv.toEquiv.subsingleton
    exact (Equiv.subsingleton_congr
      ((cohomologyFunctor X 1).mapIso (asIso uK)).addCommGroupIsoToAddEquiv.toEquiv).mpr hK'
  exact subsingleton_cohomology_X₂ (TauCeti.kernelSequence_shortExact u) 1 hK hM

private lemma isAffine_of_isThickening_ker_pow_eq_bot_aux :
    ∀ (n : ℕ) {Z X : Scheme.{u}} (i : Z ⟶ X) [IsThickening i] [IsAffine Z],
      i.ker ^ n = ⊥ → IsAffine X
  | 0, _, X, i, _, _, hn => by
    have : IsEmpty X := by
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
      have h1 : (1 : Γ(X, U)) ∈ (i.ker ^ 0).ideal ⟨U, hU⟩ := by
        rw [pow_zero]
        exact Submodule.mem_top
      rw [hn, Scheme.IdealSheafData.ideal_bot] at h1
      have hsub : Subsingleton Γ(X, U) := subsingleton_of_zero_eq_one h1.symm
      exact (PrimeSpectrum.instIsEmptyOfSubsingleton (R := Γ(X, U))).false
        (hU.isoSpec.hom ⟨x, hxU⟩)
    exact isAffine_of_isEmpty
  | 1, _, _, i, _, _, hn => by
    have : IsFirstOrderThickening i := ⟨by
      rw [← pow_two]
      exact le_bot_iff.mp ((i.ker.pow_le_pow_right (by omega)).trans_eq hn)⟩
    exact isAffine_of_isFirstOrderThickening i
  | m + 2, _, _, i, _, _, hn => by
    obtain ⟨hfirst, hthick, hker⟩ := IsThickening.factor_firstOrder i hn
    let X' := (i.ker ^ (m + 1)).subscheme
    let i' := IsClosedImmersion.lift (i.ker ^ (m + 1)).subschemeι i
      (i.ker.ker_subschemeι_pow_le m.succ_ne_zero)
    have : IsAffine X' := isAffine_of_isThickening_ker_pow_eq_bot_aux (m + 1) i' hker
    exact isAffine_of_isFirstOrderThickening (i.ker ^ (m + 1)).subschemeι

/-- Any thickening of an affine scheme whose ideal sheaf is nilpotent is affine. -/
theorem isAffine_of_isThickening_ker_pow_eq_bot {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsThickening i] {n : ℕ} (hn : i.ker ^ n = ⊥) [IsAffine Z] : IsAffine X :=
  isAffine_of_isThickening_ker_pow_eq_bot_aux n i hn

/-- Base change of a nilpotent thickening with affine total space has affine target. -/
theorem isAffine_of_isPullback_thickening {Z X S₀ S : Scheme.{u}} {iS : S₀ ⟶ S}
    [IsThickening iS] {n : ℕ} (hn : iS.ker ^ n = ⊥)
    {f : X ⟶ S} {g : Z ⟶ S₀} {i : Z ⟶ X} (hpb : IsPullback i g f iS) [IsAffine Z] :
    IsAffine X := by
  have : IsThickening i := MorphismProperty.of_isPullback hpb.flip inferInstance
  have hker : i.ker ^ n = ⊥ := by
    rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback iS hpb,
      ← Scheme.IdealSheafData.comap_pow, hn, Scheme.IdealSheafData.comap_bot]
  exact isAffine_of_isThickening_ker_pow_eq_bot i hker

/-- An open subscheme of a scheme whose preimage along a nilpotent thickening is affine is itself
affine. -/
theorem isAffineOpen_of_isAffineOpen_preimage {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsThickening i] {n : ℕ} (hn : i.ker ^ n = ⊥) {U : X.Opens}
    (hU : IsAffineOpen (i ⁻¹ᵁ U)) : IsAffineOpen U := by
  have : IsAffine (i ⁻¹ᵁ U).toScheme := hU
  exact isAffine_of_isPullback_thickening hn (isPullback_morphismRestrict i U)

end Lib.AlgebraicGeometry.Degeneration
