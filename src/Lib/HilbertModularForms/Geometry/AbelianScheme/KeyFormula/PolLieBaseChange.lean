module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.CechBaseChangeDef
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolChernExposed
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieDerivation
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolBaseRingChange
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieBaseChangeAux
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieBaseChangeCoh
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieBaseChangeProd
import Mathlib.Tactic.Lemma

/-!
# Base-Change Compatibility of `invCotangentProj`, `lieToPolDer`, and `polLieChern`

For any ring homomorphism `R → R'`, `A : AbelianScheme (Spec (.of R))`, and `v : lieAlg R A`:
1. `invCotangentProj_baseChange`: base-change compatibility of `invCotangentProj`.
2. `lieToCotangentHom_baseChange`: base-change compatibility of `lieToCotangentHom`.
3. `lieToPolDer_isRelated`: `PolDer.IsRelated gpb (lieToPolDer R A v) (lieToPolDer R' A' v')`.
4. `polLieChern`: the `R`-linear composition `exposedPolChern ∘ₗ lieToPolDer`.
5. `polLieChern_baseChange`: compatibility of `polLieChern` with arbitrary base change `R → R'`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open TauCeti.CategoryTheory
open AlgebraicGeometry.Scheme.Modules MonoidalCategory CartesianMonoidalCategory MonObj
open Lib.HilbertModularForms.Geometry.Crystalline
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

private lemma invCotangentProj_baseChange_abs {A A' P P' B B' : Scheme.{0}}
    (gpb : A' ⟶ A) (gP : P' ⟶ P) (f : B' ⟶ B)
    (σ : A ⟶ P) (σ' : A' ⟶ P') (m : P ⟶ A) (m' : P' ⟶ A')
    (p₂ : P ⟶ A) (p₂' : P' ⟶ A') (π : A ⟶ B) (π' : A' ⟶ B') (e : B ⟶ A) (e' : B' ⟶ A')
    (hσm : σ ≫ m = 𝟙 A) (hσm' : σ' ≫ m' = 𝟙 A')
    (hσp₂ : σ ≫ p₂ = π ≫ e) (hσp₂' : σ' ≫ p₂' = π' ≫ e')
    (hσ_w : gpb ≫ σ = σ' ≫ gP) (hm_w : gP ≫ m = m' ≫ gpb)
    (hp₂_w : gP ≫ p₂ = p₂' ≫ gpb) (hπ_w : gpb ≫ π = π' ≫ f) (he_w : e' ≫ gpb = f ≫ e)
    (Ω : A.Modules) (Ω' : A'.Modules) (α : (Scheme.Modules.pullback gpb).obj Ω ≅ Ω')
    (mid : (Scheme.Modules.pullback m).obj Ω ⟶ (Scheme.Modules.pullback p₂).obj Ω)
    (mid' : (Scheme.Modules.pullback m').obj Ω' ⟶ (Scheme.Modules.pullback p₂').obj Ω')
    (hmid : mid' =
      ((Scheme.Modules.pullback m').map α.inv ≫
          (Scheme.Modules.pullbackComp m' gpb).hom.app Ω ≫
          (Scheme.Modules.pullbackCongr hm_w).inv.app Ω ≫
          (Scheme.Modules.pullbackComp gP m).inv.app Ω) ≫
        (Scheme.Modules.pullback gP).map mid ≫
        ((Scheme.Modules.pullbackComp gP p₂).hom.app Ω ≫
          (Scheme.Modules.pullbackCongr hp₂_w).hom.app Ω ≫
          (Scheme.Modules.pullbackComp p₂' gpb).inv.app Ω ≫
          (Scheme.Modules.pullback p₂').map α.hom)) :
    let sq : CommSq σ π p₂ e := ⟨hσp₂⟩
    let sq' : CommSq σ' π' p₂' e' := ⟨hσp₂'⟩
    let lhs := (Scheme.Modules.pullbackCompIsoId hσm).inv.app Ω ≫
      (Scheme.Modules.pullback σ).map mid ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app Ω
    let rhs := (Scheme.Modules.pullbackCompIsoId hσm').inv.app Ω' ≫
      (Scheme.Modules.pullback σ').map mid' ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq sq').hom.app Ω'
    let hbc := (Scheme.Modules.pullbackComp f e).hom.app Ω ≫
      (Scheme.Modules.pullbackCongr he_w.symm).hom.app Ω ≫
      (Scheme.Modules.pullbackComp e' gpb).inv.app Ω ≫
      (Scheme.Modules.pullback e').map α.hom
    α.hom ≫ rhs =
      (Scheme.Modules.pullback gpb).map lhs ≫
        (Scheme.Modules.pullbackComp gpb π).hom.app ((Scheme.Modules.pullback e).obj Ω) ≫
        (Scheme.Modules.pullbackCongr hπ_w).hom.app ((Scheme.Modules.pullback e).obj Ω) ≫
        (Scheme.Modules.pullbackComp π' f).inv.app ((Scheme.Modules.pullback e).obj Ω) ≫
        (Scheme.Modules.pullback π').map hbc := by
  intro sq sq' lhs rhs hbc
  have hnat_mid : (Scheme.Modules.pullbackComp gpb σ).hom.app ((Scheme.Modules.pullback m).obj Ω) ≫
        (Scheme.Modules.pullbackCongr hσ_w).hom.app ((Scheme.Modules.pullback m).obj Ω) ≫
        (Scheme.Modules.pullbackComp σ' gP).inv.app ((Scheme.Modules.pullback m).obj Ω) ≫
        (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullback gP).map mid) =
      (Scheme.Modules.pullback gpb).map ((Scheme.Modules.pullback σ).map mid) ≫
        (Scheme.Modules.pullbackComp gpb σ).hom.app ((Scheme.Modules.pullback p₂).obj Ω) ≫
        (Scheme.Modules.pullbackCongr hσ_w).hom.app ((Scheme.Modules.pullback p₂).obj Ω) ≫
        (Scheme.Modules.pullbackComp σ' gP).inv.app ((Scheme.Modules.pullback p₂).obj Ω) := by
    have hnat1 := (Scheme.Modules.pullbackComp σ' gP).inv.naturality mid
    dsimp only [Functor.comp_map] at hnat1
    rw [← hnat1]
    have hnat2 := (Scheme.Modules.pullbackCongr hσ_w).hom.naturality mid
    rw [← Category.assoc ((Scheme.Modules.pullbackCongr hσ_w).hom.app _), ← hnat2,
      ← Category.assoc ((Scheme.Modules.pullbackComp gpb σ).hom.app _)]
    have hnat3 := (Scheme.Modules.pullbackComp gpb σ).hom.naturality mid
    dsimp only [Functor.comp_map] at hnat3
    rw [← Category.assoc ((Scheme.Modules.pullbackComp gpb σ).hom.app _), ← hnat3]
    simp only [Category.assoc]
  have hleft := pullback_sectionRetract_coh gpb gP σ σ' m m' hσm hσm' hσ_w hm_w Ω Ω' α
  have hright := pullback_commSq_coh gpb gP f σ σ' p₂ p₂' π π' e e'
    hσp₂ hσp₂' hσ_w hp₂_w hπ_w he_w Ω Ω' α
  dsimp only [lhs, rhs, hbc]
  rw [hmid, Functor.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.pullbackCompIsoId hσm').inv.app Ω'),
    ← Category.assoc α.hom, hleft]
  rw [Functor.map_comp (Scheme.Modules.pullback σ') ((Scheme.Modules.pullback gP).map mid)]
  simp only [Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.pullbackComp σ' gP).inv.app _),
    ← Category.assoc ((Scheme.Modules.pullbackCongr hσ_w).hom.app _),
    ← Category.assoc ((Scheme.Modules.pullbackComp gpb σ).hom.app _),
    hnat_mid]
  simp only [Category.assoc]
  rw [hright, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  simp only [Category.assoc]

lemma invCotangentProj_baseChange (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R']
    (A : AbelianScheme (Spec (.of R))) :
    let φ : CommRingCat.of R ⟶ CommRingCat.of R' := CommRingCat.ofHom (algebraMap R R')
    let f : Spec (.of R') ⟶ Spec (.of R) := Spec.map φ
    let A' := A.baseChange f
    let gpb : A'.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom f
    let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    let _ : A'.toScheme.Over (Spec (.of R')) := ⟨A'.toOver.hom⟩
    let H_A : IsPullback gpb (A'.toScheme ↘ Spec (.of R')) (A.toScheme ↘ Spec (.of R)) f :=
      IsPullback.of_hasPullback A.toOver.hom f
    (relativeDifferentialsBaseChangeIso H_A).hom ≫ invCotangentProj R' A' =
      (Scheme.Modules.pullback gpb).map (invCotangentProj R A) ≫
        (Scheme.Modules.pullbackComp gpb A.toOver.hom).hom.app (abelianHodgeSheaf R A) ≫
        (Scheme.Modules.pullbackCongr H_A.w).hom.app (abelianHodgeSheaf R A) ≫
        (Scheme.Modules.pullbackComp A'.toOver.hom f).inv.app (abelianHodgeSheaf R A) ≫
        (Scheme.Modules.pullback A'.toOver.hom).map (abelianHodgeSheafBaseChangeIso R R' A).hom := by
  intro φ f A' gpb _ _ H_A
  let gP : (A'.prod A').toScheme ⟶ (A.prod A).toScheme := prodBaseChangeMap A f
  let m : (A.prod A).toScheme ⟶ A.toScheme := μ[A.toOver].left
  let m' : (A'.prod A').toScheme ⟶ A'.toScheme := μ[A'.toOver].left
  let p₂ : (A.prod A).toScheme ⟶ A.toScheme := pullback.snd A.toOver.hom A.toOver.hom
  let p₂' : (A'.prod A').toScheme ⟶ A'.toScheme := pullback.snd A'.toOver.hom A'.toOver.hom
  have hm_w : gP ≫ m = m' ≫ gpb := prodBaseChangeMap_comp_mul A f
  have hp₂_w : gP ≫ p₂ = p₂' ≫ gpb := prodBaseChangeMap_comp_snd A f
  have hσ_w : gpb ≫ prodZeroSectionLeft R A = prodZeroSectionLeft R' A' ≫ gP :=
    (prodZeroSectionLeft_baseChange R R' A).symm
  have he_w : A'.zeroSection ≫ gpb = f ≫ A.zeroSection := by
    rw [A.zeroSection_baseChange f]
    exact pullback.lift_fst _ _ _
  have hmid : prodCotangentMulProj R' A' =
      ((Scheme.Modules.pullback m').map (relativeDifferentialsBaseChangeIso H_A).inv ≫
          (Scheme.Modules.pullbackComp m' gpb).hom.app (A.toScheme.relativeDifferentials R) ≫
          (Scheme.Modules.pullbackCongr hm_w).inv.app (A.toScheme.relativeDifferentials R) ≫
          (Scheme.Modules.pullbackComp gP m).inv.app (A.toScheme.relativeDifferentials R)) ≫
        (Scheme.Modules.pullback gP).map (prodCotangentMulProj R A) ≫
        ((Scheme.Modules.pullbackComp gP p₂).hom.app (A.toScheme.relativeDifferentials R) ≫
          (Scheme.Modules.pullbackCongr hp₂_w).hom.app (A.toScheme.relativeDifferentials R) ≫
          (Scheme.Modules.pullbackComp p₂' gpb).inv.app (A.toScheme.relativeDifferentials R) ≫
          (Scheme.Modules.pullback p₂').map (relativeDifferentialsBaseChangeIso H_A).hom) := by
    have hm1 : prodCotangentMulProj R' A' =
        (cotangentSourceBaseChangeIso H_A hm_w).inv ≫
          (Scheme.Modules.pullback gP).map (prodCotangentMulProj R A) ≫
          (cotangentSourceBaseChangeIso H_A hp₂_w).hom := by
      rw [← cancel_epi (cotangentSourceBaseChangeIso H_A hm_w).hom, Iso.hom_inv_id_assoc]
      exact prodCotangentMulProj_baseChange R R' A
    rw [hm1, cotangentSourceBaseChangeIso_inv, cotangentSourceBaseChangeIso_hom,
      ← relativeDifferentialsBaseChangeIso_hom H_A]
  exact invCotangentProj_baseChange_abs gpb gP f (prodZeroSectionLeft R A)
    (prodZeroSectionLeft R' A') m m' p₂ p₂' A.toOver.hom A'.toOver.hom A.zeroSection A'.zeroSection
    (prodZeroSectionLeft_comp_mul R A) (prodZeroSectionLeft_comp_mul R' A')
    (prodZeroSectionLeft_comp_snd R A) (prodZeroSectionLeft_comp_snd R' A')
    hσ_w hm_w hp₂_w H_A.w he_w _ _ (relativeDifferentialsBaseChangeIso H_A)
    (prodCotangentMulProj R A) (prodCotangentMulProj R' A') hmid

private lemma lieToCotangentHom_baseChange_abs {A A' B B' : Scheme.{0}}
    (gpb : A' ⟶ A) (f : B' ⟶ B) (π : A ⟶ B) (π' : A' ⟶ B') (hπ_w : gpb ≫ π = π' ≫ f)
    {Ω : A.Modules} {Ω' : A'.Modules} (α : (Scheme.Modules.pullback gpb).obj Ω ≅ Ω')
    {ω : B.Modules} {ω' : B'.Modules} (β : (Scheme.Modules.pullback f).obj ω ≅ ω')
    (invP : Ω ⟶ (Scheme.Modules.pullback π).obj ω)
    (invP' : Ω' ⟶ (Scheme.Modules.pullback π').obj ω')
    (hinv : α.hom ≫ invP' =
      (Scheme.Modules.pullback gpb).map invP ≫
        (Scheme.Modules.pullbackComp gpb π).hom.app ω ≫
        (Scheme.Modules.pullbackCongr hπ_w).hom.app ω ≫
        (Scheme.Modules.pullbackComp π' f).inv.app ω ≫
        (Scheme.Modules.pullback π').map β.hom)
    (d : ω ⟶ 𝟙_ B.Modules) (d' : ω' ⟶ 𝟙_ B'.Modules)
    (hd : β.hom ≫ d' = (Scheme.Modules.pullback f).map d ≫ (Scheme.Modules.pullbackObjUnitIso f).hom) :
    α.hom ≫ invP' ≫ (Scheme.Modules.pullback π').map d' ≫ (Scheme.Modules.pullbackObjUnitIso π').hom =
      (Scheme.Modules.pullback gpb).map
          (invP ≫ (Scheme.Modules.pullback π).map d ≫ (Scheme.Modules.pullbackObjUnitIso π).hom) ≫
        (Scheme.Modules.pullbackObjUnitIso gpb).hom := by
  rw [← Category.assoc, hinv, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  congr 1
  rw [← Category.assoc ((Scheme.Modules.pullback π').map β.hom), ← Functor.map_comp, hd,
    Functor.map_comp]
  simp only [Category.assoc]
  have hnat1 := (Scheme.Modules.pullbackComp π' f).inv.naturality d
  have hnat2 := (Scheme.Modules.pullbackCongr hπ_w).hom.naturality d
  have hnat3 := (Scheme.Modules.pullbackComp gpb π).hom.naturality d
  dsimp only [Functor.comp_map] at hnat1 hnat2 hnat3
  rw [← Category.assoc ((Scheme.Modules.pullbackComp π' f).inv.app _), ← hnat1,
    Category.assoc, ← Category.assoc ((Scheme.Modules.pullbackCongr hπ_w).hom.app _), ← hnat2,
    Category.assoc, ← Category.assoc ((Scheme.Modules.pullbackComp gpb π).hom.app _), ← hnat3]
  simp only [Category.assoc]
  congr 1
  rw [Scheme.Modules.pullbackObjUnitIso_comp,
    Scheme.Modules.pullbackObjUnitIso_congr hπ_w,
    ← cancel_epi ((Scheme.Modules.pullbackComp gpb π).inv.app (𝟙_ B.Modules)),
    Iso.inv_hom_id_app_assoc, Scheme.Modules.pullbackObjUnitIso_comp]

lemma lieToCotangentHom_baseChange (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R']
    (A : AbelianScheme (Spec (.of R))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (v : lieAlg R A) :
    let φ : CommRingCat.of R ⟶ CommRingCat.of R' := CommRingCat.ofHom (algebraMap R R')
    let f : Spec (.of R') ⟶ Spec (.of R) := Spec.map φ
    let A' := A.baseChange f
    let gpb : A'.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom f
    let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    let _ : A'.toScheme.Over (Spec (.of R')) := ⟨A'.toOver.hom⟩
    let H_A : IsPullback gpb (A'.toScheme ↘ Spec (.of R')) (A.toScheme ↘ Spec (.of R)) f :=
      IsPullback.of_hasPullback A.toOver.hom f
    let v' : lieAlg R' A' := lieAlgBaseChangeEquiv R R' A g ((1 : R') ⊗ₜ[R] v)
    (relativeDifferentialsBaseChangeIso H_A).hom ≫ lieToCotangentHom R' A' v' =
      (Scheme.Modules.pullback gpb).map (lieToCotangentHom R A v) ≫
        (Scheme.Modules.pullbackObjUnitIso gpb).hom := by
  intro φ f A' gpb _ _ H_A v'
  exact lieToCotangentHom_baseChange_abs gpb f A.toOver.hom A'.toOver.hom H_A.w
    (relativeDifferentialsBaseChangeIso H_A) (abelianHodgeSheafBaseChangeIso R R' A)
    (invCotangentProj R A) (invCotangentProj R' A') (invCotangentProj_baseChange R R' A)
    (hodgeDualSheafHom R A v) (hodgeDualSheafHom R' A' v')
    (hodgeDualSheafHom_baseChange R R' A g v)

lemma lieToPolDer_isRelated (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R']
    (A : AbelianScheme (Spec (.of R))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (v : lieAlg R A) :
    let φ : CommRingCat.of R ⟶ CommRingCat.of R' := CommRingCat.ofHom (algebraMap R R')
    let f : Spec (.of R') ⟶ Spec (.of R) := Spec.map φ
    let A' := A.baseChange f
    let gpb : A'.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom f
    let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    let _ : A'.toScheme.Over (Spec (.of R')) := ⟨A'.toOver.hom⟩
    let v' : lieAlg R' A' := lieAlgBaseChangeEquiv R R' A g ((1 : R') ⊗ₜ[R] v)
    PolDer.IsRelated gpb (lieToPolDer R A v) (lieToPolDer R' A' v') := by
  intro φ f A' gpb _ _ v' W a
  let H_A : IsPullback gpb (A'.toScheme ↘ Spec (.of R')) (A.toScheme ↘ Spec (.of R)) f :=
    IsPullback.of_hasPullback A.toOver.hom f
  have hhom := congrArg (fun α ↦ α.app (gpb ⁻¹ᵁ W)
    (gpb.pullbackSections (A.toScheme.relativeDifferentials R) W
      ((A.toScheme.universalDerivation R).d (X := op W) a)))
    (lieToCotangentHom_baseChange R R' A g v)
  conv_lhs at hhom => rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  conv_rhs at hhom => rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  erw [relativeDifferentialsBaseChangeIso_hom,
    relativeDifferentialsPullbackHom_app_pullbackSections_d] at hhom
  have hnat := gpb.pullbackSections_naturality (A.toScheme.relativeDifferentials R) W
    (lieToCotangentHom R A v) ((A.toScheme.universalDerivation R).d (X := op W) a)
  erw [hnat] at hhom
  have hε := gpb.pullbackObjUnitIso_hom_app_pullbackSections_ε W
    ((lieToCotangentHom R A v).app W ((A.toScheme.universalDerivation R).d (X := op W) a))
  simp only [Scheme.Modules.sectionsFunctor_ε] at hε
  erw [hε, ConcreteCategory.id_apply] at hhom
  dsimp only [lieToPolDer, LinearMap.coe_mk, AddHom.coe_mk, polDerOfDerivation_d]
  rw [Scheme.relativeDifferentialsHomEquiv_apply, Scheme.relativeDifferentialsHomEquiv_apply]
  exact hhom

/-- The `R`-linear Chern-class contraction `Lie(A/R) →ₗ[R] H¹(A, 𝒪_A)` induced by `M`. -/
def polLieChern (R : Type) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (M : InvertibleSheaf A.toScheme) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
      cohomologyBaseModule R A.toScheme _ 1
    lieAlg R A →ₗ[R] Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1 :=
  letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  haveI : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
  haveI : IsSeparated (A.toScheme ↘ Spec (.of R)) := inferInstanceAs (IsSeparated A.toOver.hom)
  (exposedPolChern R A.toScheme M.obj).comp (lieToPolDer R A)

theorem polLieChern_baseChange (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R']
    (A : AbelianScheme (Spec (.of R))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme) :
    let φ : CommRingCat.of R ⟶ CommRingCat.of R' := CommRingCat.ofHom (algebraMap R R')
    let f : Spec (.of R') ⟶ Spec (.of R) := Spec.map φ
    let A' := A.baseChange f
    let gpb : A'.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom f
    let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    let _ : A'.toScheme.Over (Spec (.of R')) := ⟨A'.toOver.hom⟩
    let H_A : IsPullback gpb (A'.toScheme ↘ Spec (.of R')) (A.toScheme ↘ Spec (.of R)) f :=
      IsPullback.of_hasPullback A.toOver.hom f
    let _ : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
      cohomologyBaseModule R A.toScheme _ 1
    let _ : Module R' (Cohomology (SheafOfModules.unit A'.toScheme.ringCatSheaf) 1) :=
      cohomologyBaseModule R' A'.toScheme _ 1
    let _ : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
    let _ : CompactSpace A'.toScheme := QuasiCompact.compactSpace_of_compactSpace A'.toOver.hom
    let _ : IsSeparated (A.toScheme ↘ Spec (.of R)) := inferInstanceAs (IsSeparated A.toOver.hom)
    let _ : IsSeparated (A'.toScheme ↘ Spec (.of R')) := inferInstanceAs (IsSeparated A'.toOver.hom)
    (cechPullbackBaseChange R R' gpb H_A 1).comp ((polLieChern R A M).baseChange R') =
      (polLieChern R' A' ((InvertibleSheaf.pullback gpb).obj M)).comp
        (lieAlgBaseChangeEquiv R R' A g).toLinearMap := by
  intro φ f A' gpb _ _ H_A _ _ _ _ _ _
  refine LinearMap.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
  | tmul r' v =>
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [LinearMap.baseChange_tmul, cechPullbackBaseChange_tmul]
    let : A'.toScheme.Over (Spec (.of R)) := overOfBaseChange R R' (Y := A'.toScheme)
    have _ : IsSeparated (A'.toScheme ↘ Spec (.of R)) := isSeparatedOfBaseChange R R'
    have _ : gpb.IsOver (Spec (.of R)) := isOverOfBaseChange R R' gpb H_A
    have _ : IsAffineHom f := inferInstance
    have _ : IsAffineHom gpb := MorphismProperty.of_isPullback H_A.flip inferInstance
    let v' : lieAlg R' A' := lieAlgBaseChangeEquiv R R' A g ((1 : R') ⊗ₜ[R] v)
    have hrel : PolDer.IsRelated gpb (lieToPolDer R A v) (lieToPolDer R' A' v') :=
      lieToPolDer_isRelated R R' A g v
    let D'_R : @PolDer R _ A'.toScheme (overOfBaseChange R R') :=
      { d := (lieToPolDer R' A' v').d
        d_mul := (lieToPolDer R' A' v').d_mul
        d_map := (lieToPolDer R' A' v').d_map
        d_base := fun W r ↦ by
          have hbm : @baseSec R _ A'.toScheme (overOfBaseChange R R') W r =
              baseSec R' A'.toScheme W (algebraMap R R' r) := by
            dsimp only [baseSec]
            exact (A'.toScheme.baseRingToStructurePresheaf_app_algebraMap (R := R) (S := R')
              (by rfl) W r).symm
          rw [hbm]
          exact (lieToPolDer R' A' v').d_base W (algebraMap R R' r) }
    have hrel_R : @PolDer.IsRelated R _ A.toScheme _ R _ A'.toScheme (overOfBaseChange R R')
        gpb (lieToPolDer R A v) D'_R :=
      fun W a ↦ hrel W a
    have h1 := @exposedCechPullbackHom_exposedPolChern R _ A.toScheme A'.toScheme _
      (overOfBaseChange R R') _ _ _ (isSeparatedOfBaseChange R R') gpb
      (isOverOfBaseChange R R' gpb H_A) _ M.obj _ (lieToPolDer R A v) D'_R hrel_R
    have hv' : lieAlgBaseChangeEquiv R R' A g (r' ⊗ₜ[R] v) = r' • v' := by
      dsimp only [v']
      rw [← LinearEquiv.map_smul, TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one]
    change r' • _ = exposedPolChern R' A'.toScheme (((InvertibleSheaf.pullback gpb).obj M).obj)
      (lieToPolDer R' A' (lieAlgBaseChangeEquiv R R' A g (r' ⊗ₜ[R] v)))
    rw [hv', LinearMap.map_smul, LinearMap.map_smul]
    congr 1
    change @exposedCechPullbackHom R _ A'.toScheme A.toScheme (overOfBaseChange R R') _ _ _
        (isSeparatedOfBaseChange R R') _ gpb (isOverOfBaseChange R R' gpb H_A) 1
        (exposedPolChern R A.toScheme M.obj (lieToPolDer R A v)) =
      exposedPolChern R' A'.toScheme ((Scheme.Modules.pullback gpb).obj M.obj) (lieToPolDer R' A' v')
    rw [h1]
    obtain ⟨𝔗⟩ := nonempty_polTrivAtlas R' A'.toScheme ((Scheme.Modules.pullback gpb).obj M.obj)
    let 𝔄 := 𝔗.toAtlas
    rw [@exposedPolChern_eq R _ A'.toScheme (overOfBaseChange R R') _ (isSeparatedOfBaseChange R R') _ _ 𝔄,
      exposedPolChern_eq R' 𝔄]
    rw [@dlogClass_apply R _ A'.toScheme (overOfBaseChange R R') _ 𝔄.U 𝔄.F.cocycle D'_R,
      dlogClass_apply (R := R') 𝔄.F.cocycle (lieToPolDer R' A' v')]
    refine exposedCechEquiv_changeBase A'.toScheme 𝔄.U R' R
      inferInstance (overOfBaseChange R R') 𝔄.hU 𝔄.hcov 1 _ _ fun a ↦ ?_
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
    change (cechComponent a (dlogCochain D'_R 𝔄.F.cocycle) : Γ(A'.toScheme, _)) =
      cechComponent a (dlogCochain (lieToPolDer R' A' v') 𝔄.F.cocycle)
    rw [cechComponent_dlogCochain, cechComponent_dlogCochain]
    rfl

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
