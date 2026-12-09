module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Algebraic de Rham and Hodge Exact Sequence for Abelian Schemes

For an abelian scheme `A : AbelianScheme (Spec (.of R))` of relative dimension `g`, defines
`abelianHodgeOmega R A := Γ(Spec (.of R), e^* Ω¹_{A/R})`, proves finite projectivity of rank `g`
and arbitrary base change, identifies `Ω¹_{A/R} ≅ A^* ω_{A/R}`, and establishes degree-1
Hodge-to-de Rham degeneration `0 → ω_{A/R} → H¹_dR(A/R) → H¹(A, 𝒪_A) → 0`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TensorProduct TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

/-- The Hodge sheaf `ω_{A/R} = e^* Ω¹_{A/R}` on `Spec (.of R)` for an abelian scheme `A`. -/
def abelianHodgeSheaf (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R))) :
    (Spec (.of R)).Modules :=
  letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  (Scheme.Modules.pullback A.zeroSection).obj (A.toScheme.relativeDifferentials R)

/-- The `R`-module of invariant 1-forms `ω_{A/R} = Γ(Spec R, e^* Ω¹_{A/R})`. -/
def abelianHodgeOmega (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R))) :
    ModuleCat.{u} R :=
  letI : Algebra R Γ(Spec (.of R), ⊤) :=
    ((Spec (.of R)).baseRingToStructurePresheaf R).app (Opposite.op ⊤) |>.hom.toAlgebra
  ModuleCat.of R Γ(abelianHodgeSheaf R A, ⊤)

private def globalSectionsLinearEquivOfEq {R : Type u} [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] {M N : X.Modules} (h : M = N) :
    Γ(M, ⊤) ≃ₗ[R] Γ(N, ⊤) := by
  subst h; exact LinearEquiv.refl R _

private def abelianHodgeModuleSpecΓEquiv (R : Type u) [CommRing R]
    (A : AbelianScheme (Spec (.of R))) :
    abelianHodgeOmega R A ≃ₗ[R] moduleSpecΓFunctor.obj (abelianHodgeSheaf R A) where
  toFun x := (x : Γ(abelianHodgeSheaf R A, ⊤))
  invFun x := (x : abelianHodgeOmega R A)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    let : Algebra R Γ(Spec (.of R), ⊤) :=
      ((Spec (.of R)).baseRingToStructurePresheaf R).app (Opposite.op ⊤) |>.hom.toAlgebra
    have hid : ((Spec (.of R)) ↘ Spec (.of R)) = 𝟙 _ := by
      change Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 _; simp
    let y : Γ(abelianHodgeSheaf R A, ⊤) := x
    have h1 : (r • x : Γ(abelianHodgeSheaf R A, ⊤)) =
        Scheme.Modules.baseRingToGlobalSections R (Spec (.of R)) r • y :=
      Scheme.Modules.base_smul_globalSections R (Spec (.of R)) (abelianHodgeSheaf R A) r y
    have h2 : Scheme.Modules.baseRingToGlobalSections R (Spec (.of R)) r =
        (Scheme.ΓSpecIso (.of R)).inv r := by
      rw [Scheme.Modules.baseRingToGlobalSections_apply, hid, Scheme.Hom.id_appTop,
        CommRingCat.id_apply]
    rw [RingHom.id_apply]
    erw [h1, h2]
    rfl

private def abelianHodgeOmegaBaseChangeEquiv (R R' : Type u) [CommRing R] [CommRing R']
    [Algebra R R'] (A : AbelianScheme (Spec (.of R))) :
    let f : Spec (.of R') ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R R'))
    (R' ⊗[R] abelianHodgeOmega R A) ≃ₗ[R'] abelianHodgeOmega R' (A.baseChange f) := by
  let φ : CommRingCat.of R ⟶ CommRingCat.of R' := CommRingCat.ofHom (algebraMap R R')
  let f : Spec (.of R') ⟶ Spec (.of R) := Spec.map φ
  let A' := A.baseChange f
  letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  letI : A'.toScheme.Over (Spec (.of R')) := ⟨A'.toOver.hom⟩
  let gpb : A'.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom f
  have hcomp : A'.zeroSection ≫ gpb = f ≫ A.zeroSection := by
    rw [A.zeroSection_baseChange f]
    exact pullback.lift_fst _ _ _
  have H_A : IsPullback gpb (A'.toScheme ↘ Spec (.of R')) (A.toScheme ↘ Spec (.of R)) f :=
    IsPullback.of_hasPullback A.toOver.hom f
  let isoShf : (Scheme.Modules.pullback f).obj (abelianHodgeSheaf R A) ≅ abelianHodgeSheaf R' A' :=
    (Scheme.Modules.pullbackComp f A.zeroSection).app _ ≪≫
      (Scheme.Modules.pullbackCongr hcomp.symm).app _ ≪≫
      ((Scheme.Modules.pullbackComp A'.zeroSection gpb).app _).symm ≪≫
      (Scheme.Modules.pullback A'.zeroSection).mapIso (relativeDifferentialsBaseChangeIso H_A)
  haveI : (A.toScheme.relativeDifferentials R).IsQuasicoherent := inferInstance
  haveI : (abelianHodgeSheaf R A).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pullback A.zeroSection _
  let e1 := (abelianHodgeModuleSpecΓEquiv R A).baseChange R R' _ _
  let e2 := (ModuleCat.extendScalarsAlgebraMapIso
      (moduleSpecΓFunctor.obj (abelianHodgeSheaf R A))).symm.toLinearEquiv ≪≫ₗ
    (CommRingCat.Hom.moduleSpecΓPullbackIso φ (abelianHodgeSheaf R A)).toLinearEquiv
  let e3 := (moduleSpecΓFunctor.mapIso isoShf).toLinearEquiv
  exact e1 ≪≫ₗ e2 ≪≫ₗ e3 ≪≫ₗ (abelianHodgeModuleSpecΓEquiv R' A').symm

/-- `abelianHodgeOmega R A` is a finite projective `R`-module of constant rank `g`. -/
theorem finite_projective_abelianHodgeOmega (R : Type u) [CommRing R]
    (A : AbelianScheme (Spec (.of R))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    Module.Finite R (abelianHodgeOmega R A) ∧
      Module.Projective R (abelianHodgeOmega R A) ∧
      ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) (abelianHodgeOmega R A) p = g := by
  classical
  let : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  have : Smooth (A.toScheme ↘ Spec (.of R)) := SmoothOfRelativeDimension.smooth g A.toOver.hom
  have : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
  let E : FiniteLocallyFreeSheaf (Spec (.of R)) :=
    (FiniteLocallyFreeSheaf.pullback A.zeroSection).obj
      (FiniteLocallyFreeSheaf.relativeDifferentials R A.toScheme)
  let N := E.obj
  have hN : N = abelianHodgeSheaf R A :=
    (FiniteLocallyFreeSheaf.pullback_obj_obj _ _).trans
      (congrArg _ (FiniteLocallyFreeSheaf.relativeDifferentials_obj R A.toScheme))
  have : N.IsQuasicoherent := inferInstanceAs E.obj.IsQuasicoherent
  let A₀ := Γ(Spec (.of R), ⊤)
  let eR : R ≃+* A₀ := (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  have heR (r : R) : eR r = Scheme.Modules.baseRingToGlobalSections R (Spec (.of R)) r := by
    rw [Scheme.Modules.baseRingToGlobalSections_apply]
    have hid : ((Spec (.of R)) ↘ Spec (.of R)) = 𝟙 _ := by
      change Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 _; simp
    rw [hid, Scheme.Hom.id_appTop, CommRingCat.id_apply]; rfl
  let : Algebra R A₀ := eR.toRingHom.toAlgebra
  have hMod (r : R) (x : Γ(N, ⊤)) : eR r • x = r • x := by
    rw [Scheme.Modules.base_smul_globalSections R (Spec (.of R)) N r x, heR]
  have : IsScalarTower R A₀ Γ(N, ⊤) :=
    IsScalarTower.of_algebraMap_smul fun r x ↦ hMod r x
  have hbasic (r : R) : (Spec (.of R)).basicOpen (eR r) = PrimeSpectrum.basicOpen r := by
    have heq : (Scheme.ΓSpecIso (.of R)).hom (eR r) = r :=
      (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.apply_symm_apply r
    ext q; simp [heq]
  have hloc : ∀ x : Spec (.of R), ∃ (s : A₀), x ∈ (Spec (.of R)).basicOpen s ∧
      ∃ (ι : Type u) (_ : Fintype ι), Fintype.card ι = g ∧
        Nonempty (Γ(N, (Spec (.of R)).basicOpen s) ≃ₗ[Γ(Spec (.of R), (Spec (.of R)).basicOpen s)]
          (ι → Γ(Spec (.of R), (Spec (.of R)).basicOpen s))) := by
    intro x
    obtain ⟨ι, _, hcard, V, hxV, t, ht⟩ := E.exists_bijective_linearCombination x
    have hrank : E.rank x = g := by
      rw [FiniteLocallyFreeSheaf.rank_pullback_apply,
        FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R g]
    rw [hrank] at hcard
    obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hxr, hrV⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hxV V.isOpen
    let s : A₀ := eR r
    have hDs : (Spec (.of R)).basicOpen s = PrimeSpectrum.basicOpen r := hbasic r
    have hle : (Spec (.of R)).basicOpen s ≤ V := hDs ▸ hrV
    let D := (Spec (.of R)).basicOpen s
    let eSec := (LinearEquiv.ofBijective (Fintype.linearCombination Γ(Spec (.of R), D)
      fun k ↦ N.presheaf.map (homOfLE hle).op (t k)) (ht D (homOfLE hle))).symm
    refine ⟨s, hDs ▸ hxr, ι, inferInstance, hcard, ⟨eSec⟩⟩
  choose s_fn hs_mem hs_free using hloc
  obtain ⟨F, hF⟩ := (isCompact_univ (X := Spec (.of R))).elim_finite_subcover
    (fun x ↦ ((Spec (.of R)).basicOpen (s_fn x) : Set (Spec (.of R))))
    (fun x ↦ ((Spec (.of R)).basicOpen (s_fn x)).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hs_mem x⟩)
  let S₀ : Set A₀ := (F.image s_fn : Finset A₀)
  have hcov_S₀ : ∀ p : PrimeSpectrum A₀, ∃ s ∈ S₀, s ∉ p.asIdeal := by
    intro p
    let x : PrimeSpectrum R := p.comap eR.toRingHom
    obtain ⟨y, hyF, hyx⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ (x : Spec (.of R))))
    refine ⟨s_fn y, Finset.mem_coe.mpr (Finset.mem_image_of_mem s_fn hyF), ?_⟩
    have hyx' : x ∈ PrimeSpectrum.basicOpen (eR.symm (s_fn y)) := by
      rw [← hbasic, RingEquiv.apply_symm_apply]
      exact hyx
    rw [PrimeSpectrum.mem_basicOpen] at hyx'
    intro hmem
    apply hyx'
    show (eR : R →+* A₀) (eR.symm (s_fn y)) ∈ p.asIdeal
    simpa using hmem
  have hspan : Ideal.span S₀ = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    by_contra h1
    have hne : Ideal.span S₀ ≠ ⊤ := fun htop ↦ h1 (htop ▸ trivial)
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span S₀) hne
    obtain ⟨s, hsS, hsm⟩ := hcov_S₀ ⟨m, hm.isPrime⟩
    exact hsm (hle (Ideal.subset_span hsS))
  let Rₚ (g₀ : S₀) := Γ(Spec (.of R), (Spec (.of R)).basicOpen g₀.1)
  let Mₚ (g₀ : S₀) := Γ(N, (Spec (.of R)).basicOpen g₀.1)
  have (g₀ : S₀) : IsLocalization.Away g₀.1 (Rₚ g₀) :=
    (isAffineOpen_top (Spec (.of R))).isLocalization_basicOpen g₀.1
  have (g₀ : S₀) : IsLocalizedModule (Submonoid.powers g₀.1) (N.basicOpenRestrict g₀.1) :=
    N.isLocalizedModule_basicOpenRestrict (isAffineOpen_top (Spec (.of R))) g₀.1
  have hFinPres_g (g₀ : S₀) : Module.FinitePresentation (Rₚ g₀) (Mₚ g₀) := by
    have hg₀ : g₀.1 ∈ F.image s_fn := g₀.2
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hg₀
    have hfy := hs_free y
    rw [hy] at hfy
    obtain ⟨ι, _, _, ⟨e⟩⟩ := hfy
    exact Module.FinitePresentation.of_equiv e.symm
  have hFPA₀ : Module.FinitePresentation A₀ Γ(N, ⊤) :=
    Module.FinitePresentation.of_localizationSpan' S₀ hspan (fun g₀ ↦ N.basicOpenRestrict g₀.1)
      hFinPres_g
  have hFinA₀ : Module.Finite A₀ Γ(N, ⊤) := inferInstance
  have hProjA₀ : Module.Projective A₀ Γ(N, ⊤) := by
    refine Module.projective_of_localization_maximal fun I hI ↦ ?_
    obtain ⟨s, hsS, hsI⟩ := hcov_S₀ ⟨I, hI.isPrime⟩
    have hsF : s ∈ F.image s_fn := hsS
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hsF
    have hfy := hs_free y
    rw [hy] at hfy
    obtain ⟨ι, _, _, ⟨e⟩⟩ := hfy
    let S₁ : Submonoid A₀ := Submonoid.powers s
    let Rₛ := Γ(Spec (.of R), (Spec (.of R)).basicOpen s)
    let Mₛ := Γ(N, (Spec (.of R)).basicOpen s)
    have hRL : IsLocalization S₁ Rₛ := (isAffineOpen_top (Spec (.of R))).isLocalization_basicOpen s
    have hIL : IsLocalizedModule S₁ (N.basicOpenRestrict s) :=
      N.isLocalizedModule_basicOpenRestrict (isAffineOpen_top (Spec (.of R))) s
    have hFreeMₛ : Module.Free Rₛ Mₛ := Module.Free.of_equiv e.symm
    have hle' : S₁ ≤ I.primeCompl := by
      rintro z ⟨n, rfl⟩ hzn; exact hsI (hI.isPrime.mem_of_pow_mem n hzn)
    let : Algebra Rₛ (Localization.AtPrime I) := IsLocalization.localizationAlgebraOfSubmonoidLe
      Rₛ (Localization.AtPrime I) S₁ I.primeCompl hle'
    have : IsScalarTower A₀ Rₛ (Localization.AtPrime I) :=
      IsScalarTower.of_algebraMap_eq fun r ↦ by
        change algebraMap A₀ (Localization.AtPrime I) r =
          (IsLocalization.lift (M := S₁) (fun y ↦ IsLocalization.map_units (Localization.AtPrime I)
            ⟨y.1, hle' y.2⟩)) (algebraMap A₀ Rₛ r)
        rw [IsLocalization.lift_eq]
    let eLoc : Localization.AtPrime I ⊗[Rₛ] Mₛ ≃ₗ[Localization.AtPrime I]
        LocalizedModule I.primeCompl Γ(N, ⊤) :=
      (AlgebraTensorModule.congr (LinearEquiv.refl _ _)
        (IsLocalizedModule.isBaseChange S₁ Rₛ (N.basicOpenRestrict s)).equiv.symm) ≪≫ₗ
      (AlgebraTensorModule.cancelBaseChange A₀ Rₛ (Localization.AtPrime I) _ Γ(N, ⊤)) ≪≫ₗ
      (IsLocalizedModule.isBaseChange I.primeCompl (Localization.AtPrime I)
        (LocalizedModule.mkLinearMap I.primeCompl Γ(N, ⊤))).equiv
    have : Module.Free (Localization.AtPrime I) (Localization.AtPrime I ⊗[Rₛ] Mₛ) := inferInstance
    exact Module.Projective.of_equiv eLoc
  let eTop' : abelianHodgeOmega R A ≃ₗ[R] Γ(N, ⊤) :=
    globalSectionsLinearEquivOfEq (Spec (.of R)) hN.symm
  let : Algebra A₀ R := eR.symm.toRingHom.toAlgebra
  have hModInv (a : A₀) (x : Γ(N, ⊤)) : a • x = eR.symm a • x := by
    obtain ⟨r, rfl⟩ := eR.surjective a
    rw [eR.symm_apply_apply, hMod r x]
  have : Module.Finite R A₀ :=
    Module.Finite.of_surjective (Algebra.linearMap R A₀) eR.surjective
  have : Module.Finite R Γ(N, ⊤) := Module.Finite.trans A₀ Γ(N, ⊤)
  let eTens : (R ⊗[A₀] Γ(N, ⊤)) ≃ₗ[R] Γ(N, ⊤) :=
    { toFun := TensorProduct.lift
        { toFun := fun r ↦
            { toFun := fun x ↦ r • x
              map_add' := fun x y ↦ smul_add r x y
              map_smul' := fun a x ↦ by
                rw [RingHom.id_apply, hModInv a x, hModInv a (r • x), smul_comm] }
          map_add' := fun r₁ r₂ ↦ LinearMap.ext fun x ↦ add_smul r₁ r₂ x
          map_smul' := fun a r ↦ LinearMap.ext fun x ↦ by
            rw [RingHom.id_apply, LinearMap.smul_apply]
            change (a • r) • x = a • (r • x)
            rw [hModInv a (r • x), Algebra.smul_def, mul_smul]; rfl }
      invFun := fun x ↦ (1 : R) ⊗ₜ[A₀] x
      left_inv := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul r x =>
          change (1 : R) ⊗ₜ[A₀] (TensorProduct.lift _ (r ⊗ₜ[A₀] x)) = r ⊗ₜ[A₀] x
          rw [TensorProduct.lift.tmul]
          change (1 : R) ⊗ₜ[A₀] (r • x) = r ⊗ₜ[A₀] x
          rw [← hMod r x, ← TensorProduct.smul_tmul (R := A₀) (eR r) (1 : R) x]
          change (eR r • (1 : R)) ⊗ₜ[A₀] x = r ⊗ₜ[A₀] x
          rw [Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra]; simp
        | add x y hx hy =>
          dsimp at hx hy ⊢
          rw [map_add, TensorProduct.tmul_add, hx, hy]
      right_inv := fun x ↦ by simp
      map_add' := map_add _
      map_smul' := fun r t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul s x =>
          rw [TensorProduct.smul_tmul']
          change TensorProduct.lift _ ((r * s) ⊗ₜ[A₀] x) =
            (RingHom.id R r) • TensorProduct.lift _ (s ⊗ₜ[A₀] x)
          rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul, RingHom.id_apply]
          exact mul_smul r s x
        | add x y hx hy =>
          rw [smul_add, map_add, map_add, hx, hy, RingHom.id_apply, smul_add] }
  have : Module.Projective A₀ Γ(N, ⊤) := hProjA₀
  have : Module.Projective R ((ModuleCat.extendScalars eR.symm.toRingHom).obj (ModuleCat.of A₀ Γ(N, ⊤))) :=
    ModuleCat.projective_extendScalars_obj eR.symm.toRingHom (ModuleCat.of A₀ Γ(N, ⊤))
  let eExt : (ModuleCat.extendScalars eR.symm.toRingHom).obj (ModuleCat.of A₀ Γ(N, ⊤)) ≃ₗ[R]
      abelianHodgeOmega R A :=
    (ModuleCat.extendScalarsAlgebraMapIso (ModuleCat.of A₀ Γ(N, ⊤))).toLinearEquiv ≪≫ₗ
      eTens ≪≫ₗ eTop'.symm
  have hFinΩ : Module.Finite R (abelianHodgeOmega R A) := Module.Finite.equiv eTop'.symm
  have hProjΩ : Module.Projective R (abelianHodgeOmega R A) := Module.Projective.of_equiv eExt
  have : Module.Flat R (abelianHodgeOmega R A) := Module.Flat.of_projective
  refine ⟨hFinΩ, hProjΩ, fun p ↦ ?_⟩
  let K := p.asIdeal.ResidueField
  let fK : Spec (.of K) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let AK := A.baseChange fK
  let : AK.toScheme.Over (Spec (.of K)) := ⟨AK.toOver.hom⟩
  have : Smooth (AK.toScheme ↘ Spec (.of K)) := AK.smooth
  have hsmK : SmoothOfRelativeDimension g (AK.toScheme ↘ Spec (.of K)) := by
    change SmoothOfRelativeDimension g AK.toOver.hom
    rw [AbelianScheme.smoothOfRelativeDimension_iff]
    intro q
    rw [AbelianScheme.relativeDimension_baseChange]
    exact (AbelianScheme.smoothOfRelativeDimension_iff (A := A) (n := g)).mp
      ‹SmoothOfRelativeDimension g A.toOver.hom› _
  let EK : FiniteLocallyFreeSheaf (Spec (.of K)) :=
    (FiniteLocallyFreeSheaf.pullback AK.zeroSection).obj
      (FiniteLocallyFreeSheaf.relativeDifferentials K AK.toScheme)
  obtain ⟨ι, _, hcard, V, _, t, ht⟩ := EK.exists_bijective_linearCombination default
  have hrankK : EK.rank default = g := by
    rw [FiniteLocallyFreeSheaf.rank_pullback_apply,
      FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply K g]
  have hVtop : V = ⊤ := le_antisymm le_top fun q _ ↦ by
    rwa [Subsingleton.elim q default]
  let bK := (LinearEquiv.ofBijective (Fintype.linearCombination Γ(Spec (.of K), ⊤)
    fun k ↦ EK.obj.presheaf.map (homOfLE hVtop.ge).op (t k)) (ht ⊤ (homOfLE hVtop.ge))).symm
  let eK0 : abelianHodgeOmega K AK ≃ₗ[K] (ι → K) := by
    let eKΓ : Γ(Spec (.of K), ⊤) ≃+* K := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
    have heKΓ (c : K) : eKΓ.symm c = Scheme.Modules.baseRingToGlobalSections K (Spec (.of K)) c := by
      rw [Scheme.Modules.baseRingToGlobalSections_apply]
      have hid : ((Spec (.of K)) ↘ Spec (.of K)) = 𝟙 _ := by
        change Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 _; simp
      rw [hid, Scheme.Hom.id_appTop, CommRingCat.id_apply]; rfl
    let eS : abelianHodgeOmega K AK ≃ₗ[K] Γ(EK.obj, ⊤) :=
      globalSectionsLinearEquivOfEq (Spec (.of K))
        ((FiniteLocallyFreeSheaf.pullback_obj_obj _ _).trans
          (congrArg _ (FiniteLocallyFreeSheaf.relativeDifferentials_obj K AK.toScheme))).symm
    refine eS.trans { toFun := fun x i ↦ eKΓ (bK x i)
                      invFun := fun v ↦ bK.symm (fun i ↦ eKΓ.symm (v i))
                      left_inv := fun x ↦ by simp
                      right_inv := fun v ↦ by ext i; simp
                      map_add' := fun x y ↦ by ext i; simp
                      map_smul' := fun c x ↦ ?_ }
    ext i
    rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Scheme.Modules.base_smul_globalSections]
    rw [← heKΓ c, bK.map_smul, Pi.smul_apply, smul_eq_mul, map_mul, eKΓ.apply_symm_apply]
  rw [Module.rankAtStalk_eq, (abelianHodgeOmegaBaseChangeEquiv R K A).finrank_eq,
    eK0.finrank_eq, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    smul_eq_mul, mul_one, Finset.card_univ, hcard, hrankK]

/-- Arbitrary base change `R' ⊗[R] ω_{A/R} ≃ₗ[R'] ω_{A_{R'}/R'}` for any ring map `R → R'`. -/
theorem nonempty_abelianHodgeOmega_baseChange_iso (R R' : Type u) [CommRing R] [CommRing R']
    [Algebra R R'] (A : AbelianScheme (Spec (.of R))) :
    let f : Spec (.of R') ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R R'))
    Nonempty ((R' ⊗[R] abelianHodgeOmega R A) ≃ₗ[R'] abelianHodgeOmega R' (A.baseChange f)) :=
  ⟨abelianHodgeOmegaBaseChangeEquiv R R' A⟩


end Lib.HilbertModularForms.Geometry.Crystalline
