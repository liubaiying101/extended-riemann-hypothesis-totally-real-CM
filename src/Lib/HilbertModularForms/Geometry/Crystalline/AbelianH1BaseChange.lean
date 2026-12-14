module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH0FieldDim
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDim
import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
import TauCeti.AlgebraicGeometry.Cohomology.Grauert
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-!
# Local Freeness and Arbitrary Base Change of `H⁰` and `H¹(𝒪)`

Uses Grauert's theorem over a reduced Noetherian base `Spec R` (`IsReduced R`) plus
`AbelianH1FieldDim` to prove finite projectivity and arbitrary (possibly non-reduced!) base change
`R → R'` for `H⁰(A, 𝒪_A)` and `H¹(A, 𝒪_A)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TensorProduct TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline
universe u

private abbrev unitMod (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf


private lemma abelian_flat_stalk (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    [A.toScheme.Over (Spec (.of R))] (hOver : A.toScheme ↘ Spec (.of R) = A.toOver.hom) :
    ∀ x : A.toScheme, Module.Flat R ((unitMod A.toScheme).presheaf.stalk x) := by
  intro x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    A.toScheme.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let U' : A.toScheme.Opens := U
  have hAff : IsAffine U'.toScheme := hU; have hflat : Flat (U'.ι ≫ A.toOver.hom) := inferInstance
  have hφFlat : ((Scheme.ΓSpecIso (.of R)).inv ≫ (U'.ι ≫ A.toOver.hom).appTop).hom.Flat := by
    rw [CommRingCat.hom_comp]
    exact (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)).comp
      (Scheme.Hom.flat_appTop (U'.ι ≫ A.toOver.hom))
  let _ : Algebra R Γ(U'.toScheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (U'.ι ≫ A.toOver.hom).appTop).hom.toAlgebra
  have : Module.Flat R Γ(U'.toScheme, ⊤) := RingHom.flat_algebraMap_iff.mp hφFlat
  let V : A.toScheme.Opens := U'.ι ''ᵁ ⊤
  have hVU : V = U := U'.ι.image_top_eq_opensRange.trans U'.opensRange_ι
  let _ : Module R Γ(unitMod A.toScheme, V) := sectionsBaseModule R (unitMod A.toScheme) V
  let e : Γ(unitMod A.toScheme, V) ≃ₗ[R] Γ(U'.toScheme, ⊤) :=
    { toFun := fun s ↦ s, invFun := fun s ↦ s, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun r s ↦ by
        have hact : ((A.toScheme.baseRingToStructurePresheaf R).app (Opposite.op V)).hom r =
            algebraMap R Γ(U'.toScheme, ⊤) r := by
          rw [Scheme.baseRingToStructurePresheaf_app]
          have hbase : CommRingCat.ofHom (baseRingToGlobalSections R A.toScheme) =
              (Scheme.ΓSpecIso (.of R)).inv ≫ (A.toScheme ↘ Spec (.of R)).appTop := by
            ext c; exact baseRingToGlobalSections_apply R A.toScheme c
          change A.toScheme.presheaf.map V.leTop.op (baseRingToGlobalSections R A.toScheme r) =
            ((Scheme.ΓSpecIso (.of R)).inv ≫ (U'.ι ≫ A.toOver.hom).appTop).hom r
          rw [Scheme.Hom.comp_appTop, ← hOver, ← Category.assoc, ← hbase,
            CommRingCat.comp_apply, CommRingCat.ofHom_apply, Scheme.Opens.ι_appTop]; rfl
        rw [RingHom.id_apply]
        change (show Γ(U'.toScheme, ⊤) from ((A.toScheme.baseRingToStructurePresheaf R).app
          (Opposite.op V)).hom r) * (show Γ(U'.toScheme, ⊤) from s) =
          algebraMap R Γ(U'.toScheme, ⊤) r * (show Γ(U'.toScheme, ⊤) from s)
        exact congrArg (· * (show Γ(U'.toScheme, ⊤) from s)) hact }
  have : Module.Flat R Γ(unitMod A.toScheme, V) := Module.Flat.of_linearEquiv e
  have : (unitMod A.toScheme).IsQuasicoherent := AlgebraicGeometry.isQuasicoherent_structureSheaf _
  exact flat_stalk_of_flat_sections R (unitMod A.toScheme) (hVU ▸ hU) ⟨x, hVU ▸ hxU⟩

private def abelianPullbackUnitEquiv (R R' : Type u) [CommRing R] [CommRing R'] [Algebra R R']
    (A : AbelianScheme (Spec (.of R))) (n : ℕ) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R R')); let A' := A.baseChange f
    let _ : (pullback A.toOver.hom f).Over (Spec (.of R')) := ⟨pullback.snd _ _⟩
    let _ : A'.toScheme.Over (Spec (.of R')) := ⟨A'.toOver.hom⟩
    Cohomology ((Scheme.Modules.pullback (pullback.fst A.toOver.hom f)).obj (unitMod A.toScheme)) n ≃ₗ[R']
      Cohomology (unitMod A'.toScheme) n :=
  let f := Spec.map (CommRingCat.ofHom (algebraMap R R'))
  let _ : (pullback A.toOver.hom f).Over (Spec (.of R')) := ⟨pullback.snd _ _⟩
  cohomologyBaseLinearEquivOfIso R' (Scheme.Modules.pullbackObjUnitIso (pullback.fst A.toOver.hom f)) n

private lemma finrank_fiber_one (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (p : PrimeSpectrum R) : let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    Module.finrank p.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback (pullback.fst
      (A.toScheme ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj
        (unitMod A.toScheme)) 1) = A.relativeDimension p := by
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let fp := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)); let Ap := A.baseChange fp
  let _ : (pullback (A.toScheme ↘ Spec (.of R)) fp).Over (Spec (.of p.asIdeal.ResidueField)) := ⟨pullback.snd _ _⟩
  let _ : Ap.toScheme.Over (Spec (.of p.asIdeal.ResidueField)) := ⟨Ap.toOver.hom⟩
  have hsm : SmoothOfRelativeDimension (A.relativeDimension p) Ap.toOver.hom := by
    rw [AbelianScheme.smoothOfRelativeDimension_iff]; intro q; rw [AbelianScheme.relativeDimension_baseChange]
    congr 1; apply PrimeSpectrum.ext
    have hq : q.asIdeal = ⊥ := (Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top
    change Ideal.comap (algebraMap R p.asIdeal.ResidueField) q.asIdeal = p.asIdeal
    rw [hq]; exact Ideal.ker_algebraMap_residueField p.asIdeal
  exact (cohomologyBaseLinearEquivOfIso p.asIdeal.ResidueField
    (Scheme.Modules.pullbackObjUnitIso (pullback.fst _ fp)) 1).finrank_eq.trans
    (finrank_cohomology_one_abelian_field p.asIdeal.ResidueField Ap (A.relativeDimension p))

private lemma isLocallyConstant_finrank_fiber_one (R : Type u) [CommRing R]
    (A : AbelianScheme (Spec (.of R))) : let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    IsLocallyConstant fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField (Cohomology
      ((Scheme.Modules.pullback (pullback.fst (A.toScheme ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom
        (algebraMap R p.asIdeal.ResidueField))))).obj (unitMod A.toScheme)) 1) := by
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  change IsLocallyConstant _
  rw [show (fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback
      (pullback.fst (A.toScheme ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom
        (algebraMap R p.asIdeal.ResidueField))))).obj (unitMod A.toScheme)) 1)) = A.relativeDimension
    from funext (finrank_fiber_one R A)]
  exact A.isLocallyConstant_relativeDimension

private lemma abelianH0_free_base (R : Type u) [CommRing R] [IsNoetherianRing R] [IsReduced R]
    (A : AbelianScheme (Spec (.of R)))
    (hfin : let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      ∀ n, let _ : Module R (Cohomology (unitMod A.toScheme) n) := cohomologyBaseModule R A.toScheme _ n
      Module.Finite R (Cohomology (unitMod A.toScheme) n)) :
    let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    let _ : Module R (Cohomology (unitMod A.toScheme) 0) := cohomologyBaseModule R A.toScheme _ 0
    Nonempty (Cohomology (unitMod A.toScheme) 0 ≃ₗ[R] R) := by
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  have : (unitMod A.toScheme).IsQuasicoherent := AlgebraicGeometry.isQuasicoherent_structureSheaf _
  have : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
  have : A.toScheme.IsSeparated := Scheme.IsSeparated.of_isSeparated A.toOver.hom
  let _ : Algebra R Γ(A.toScheme, ⊤) := ((A.toScheme.baseRingToStructurePresheaf R).app (Opposite.op ⊤)).hom.toAlgebra
  let e0 : Cohomology (unitMod A.toScheme) 0 ≃ₗ[R] Γ(A.toScheme, ⊤) :=
    (cohomologyZeroBaseLinearEquiv R A.toScheme (unitMod A.toScheme)).trans (structureSheafSectionsBaseLinearEquiv R A.toScheme)
  let π0 : Γ(A.toScheme, ⊤) ⟶ CommRingCat.of R := A.zeroSection.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom
  have hπ0 (r : R) : π0.hom (algebraMap R Γ(A.toScheme, ⊤) r) = r := by
    change ((A.toScheme.baseRingToStructurePresheaf R).app (Opposite.op ⊤) ≫ π0) r = r
    rw [Scheme.baseRingToStructurePresheaf_app_top]
    have hcomp : A.toOver.hom.appTop ≫ A.zeroSection.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, A.zeroSection_comp_toOver_hom, Scheme.Hom.id_appTop]
    have hbase : CommRingCat.ofHom (baseRingToGlobalSections R A.toScheme) = (Scheme.ΓSpecIso (.of R)).inv ≫ A.toOver.hom.appTop := by
      ext c; exact baseRingToGlobalSections_apply R A.toScheme c
    change (CommRingCat.ofHom (baseRingToGlobalSections R A.toScheme) ≫ π0) r = r
    rw [hbase, Category.assoc]; dsimp only [π0]
    rw [← Category.assoc (A.toOver.hom.appTop), hcomp, Category.id_comp, Iso.inv_hom_id]; rfl
  let π : Γ(A.toScheme, ⊤) →ₗ[R] R :=
    { toFun := π0.hom, map_add' := map_add π0.hom
      map_smul' r x := by rw [Algebra.smul_def, map_mul, hπ0 r, smul_eq_mul, RingHom.id_apply] }
  let ι : R →ₗ[R] Γ(A.toScheme, ⊤) := Algebra.linearMap R Γ(A.toScheme, ⊤)
  have hπι : π ∘ₗ ι = LinearMap.id := LinearMap.ext fun r ↦ hπ0 r
  have hfinΓ : Module.Finite R Γ(A.toScheme, ⊤) := have := hfin 0; Module.Finite.equiv e0
  let pmap : Γ(A.toScheme, ⊤) →ₗ[R] LinearMap.ker π :=
    LinearMap.codRestrict (LinearMap.ker π) (LinearMap.id - ι ∘ₗ π) fun x ↦ by simp [← LinearMap.comp_apply π ι, hπι]
  have hfinK : Module.Finite R (LinearMap.ker π) :=
    Module.Finite.of_surjective pmap fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext (by simp [pmap, LinearMap.mem_ker.mp hx])⟩
  have hsubK : Subsingleton (LinearMap.ker π) := by
    refine (Module.support_eq_empty_iff (R := R)).mp (Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_)
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hp
    let K := p.asIdeal.ResidueField; let fp := Spec.map (CommRingCat.ofHom (algebraMap R K))
    let _ : (A.baseChange fp).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange fp).toOver.hom⟩
    let _ : (pullback (A.toScheme ↘ Spec (.of R)) fp).Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
    let eSplit : Γ(A.toScheme, ⊤) ≃ₗ[R] R × LinearMap.ker π :=
      { toFun x := (π x, pmap x), invFun y := ι y.1 + y.2.1, left_inv x := by simp [pmap]
        right_inv y := by have hy1 : π (ι y.1) = y.1 := LinearMap.congr_fun hπι y.1; ext <;> simp [pmap, hy1, LinearMap.mem_ker.mp y.2.2]
        map_add' _ _ := by simp [pmap], map_smul' _ _ := by simp [pmap] }
    obtain ⟨eBC⟩ := nonempty_linearEquiv_tensor_cohomology_pullback_of_succ (unitMod A.toScheme) (abelian_flat_stalk R A rfl)
      hfin (n := 0) (isLocallyConstant_finrank_fiber_one R A) K (Y := pullback (A.toScheme ↘ Spec (.of R)) fp) (IsPullback.of_hasPullback _ _)
    have hdim0 : Module.finrank K (K ⊗[R] LinearMap.ker π) = 0 := by
      have h0 : Module.finrank K (K ⊗[R] Γ(A.toScheme, ⊤)) = 1 := by
        rw [(e0.baseChange R K _ _).symm.finrank_eq, eBC.finrank_eq]
        exact (cohomologyBaseLinearEquivOfIso K (Scheme.Modules.pullbackObjUnitIso _) 0).finrank_eq.trans
          (finrank_cohomology_zero_abelian_field K (A.baseChange fp))
      have h1 : Module.finrank K (K ⊗[R] R) = 1 := by rw [(AlgebraTensorModule.rid R K K).finrank_eq, Module.finrank_self]
      have h2 := ((eSplit.baseChange R K _ _).trans (TensorProduct.prodRight R K K R _)).finrank_eq
      rw [Module.finrank_prod, h1, h0] at h2; omega
    have : Module.Finite K (K ⊗[R] LinearMap.ker π) := Module.Finite.base_change R K (LinearMap.ker π)
    exact not_nontrivial_iff_subsingleton.mpr (Module.finrank_zero_iff.mp hdim0) hp
  let e1 : Γ(A.toScheme, ⊤) ≃ₗ[R] R :=
    { toFun := π, invFun := ι, map_add' := π.map_add, map_smul' := π.map_smul, right_inv := LinearMap.congr_fun hπι
      left_inv := fun x ↦ (sub_eq_zero.mp (congrArg Subtype.val (Subsingleton.elim (pmap x) 0))).symm }
  exact ⟨e0.trans e1⟩

/-- Projectivity over `Spec R` gives `Module.Finite R` on structure-sheaf cohomology. -/
theorem abelian_cohomology_finite_of_isProjectiveOver (R : Type u) [CommRing R]
    [IsNoetherianRing R] (A : AbelianScheme (Spec (.of R)))
    (hproj : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      A.toScheme.IsProjectiveOver R) (n : ℕ) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) n) :=
      cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) n
    Module.Finite R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) n) := by
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩; have : A.toScheme.IsProjectiveOver R := hproj
  let _ : Module R (Cohomology (unitMod A.toScheme) n) := cohomologyBaseModule R A.toScheme _ n
  have hres : Module.Finite R (Cohomology (unitMod A.toScheme) n) :=
    Module.Finite.equiv (trivialCohomologyBaseLinearEquiv R A.toScheme n)
  exact hres

/-- Over reduced Noetherian `Spec R`, `H⁰(A, 𝒪_A) ≃ R` and remains `≃ R'` after EVERY base change. -/
theorem abelianH0_free_baseChange (R R' : Type u) [CommRing R] [IsNoetherianRing R] [IsReduced R]
    [CommRing R'] [Algebra R R'] (A : AbelianScheme (Spec (.of R)))
    (hfin : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      ∀ n, letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) n) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) n
      Module.Finite R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) n)) :
    let f : Spec (.of R') ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R R'))
    let A' := A.baseChange f
    letI : A'.toScheme.Over (Spec (.of R')) := ⟨A'.toOver.hom⟩
    letI : Module R' (Cohomology (SheafOfModules.unit A'.toScheme.ringCatSheaf) 0) :=
      cohomologyBaseModule R' A'.toScheme (SheafOfModules.unit A'.toScheme.ringCatSheaf) 0
    Nonempty (Cohomology (SheafOfModules.unit A'.toScheme.ringCatSheaf) 0 ≃ₗ[R'] R') := by
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  have : (unitMod A.toScheme).IsQuasicoherent := AlgebraicGeometry.isQuasicoherent_structureSheaf _
  have : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
  have : A.toScheme.IsSeparated := Scheme.IsSeparated.of_isSeparated A.toOver.hom
  let f := Spec.map (CommRingCat.ofHom (algebraMap R R')); let A' := A.baseChange f
  let _ : A'.toScheme.Over (Spec (.of R')) := ⟨A'.toOver.hom⟩
  obtain ⟨eBC⟩ := nonempty_linearEquiv_tensor_cohomology_pullback_of_succ (unitMod A.toScheme)
    (abelian_flat_stalk R A rfl) hfin (n := 0) (isLocallyConstant_finrank_fiber_one R A) R'
    (Y := A'.toScheme) (IsPullback.of_hasPullback A.toOver.hom f)
  obtain ⟨e0⟩ := abelianH0_free_base R A hfin
  exact ⟨(abelianPullbackUnitEquiv R R' A 0).symm ≪≫ₗ eBC.symm ≪≫ₗ
    (e0.baseChange R R' _ _) ≪≫ₗ AlgebraTensorModule.rid R R' R'⟩

/-- Over reduced Noetherian `Spec R`, `H¹(A, 𝒪_A)` is finite projective of rank `g` and commutes
with EVERY base change `R → R'`. -/
theorem abelianH1_free_baseChange (R R' : Type u) [CommRing R] [IsNoetherianRing R] [IsReduced R]
    [CommRing R'] [Algebra R R'] (A : AbelianScheme (Spec (.of R))) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom]
    (hfin : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      ∀ n, letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) n) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) n
      Module.Finite R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) n)) :
    let A' := A.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R R')))
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    letI : A'.toScheme.Over (Spec (.of R')) := ⟨A'.toOver.hom⟩
    letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
      cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 1
    letI : Module R' (Cohomology (SheafOfModules.unit A'.toScheme.ringCatSheaf) 1) :=
      cohomologyBaseModule R' A'.toScheme (SheafOfModules.unit A'.toScheme.ringCatSheaf) 1
    Module.Finite R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) ∧
      Module.Projective R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) ∧
      (∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R)
        (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) p = g) ∧
      Nonempty ((R' ⊗[R] Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) ≃ₗ[R']
        Cohomology (SheafOfModules.unit A'.toScheme.ringCatSheaf) 1) := by
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  have : (unitMod A.toScheme).IsQuasicoherent := AlgebraicGeometry.isQuasicoherent_structureSheaf _
  have : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
  have : A.toScheme.IsSeparated := Scheme.IsSeparated.of_isSeparated A.toOver.hom
  have hM := abelian_flat_stalk R A rfl
  have hfg (p : PrimeSpectrum R) : Module.finrank p.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback
      (pullback.fst (A.toScheme ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom
        (algebraMap R p.asIdeal.ResidueField))))).obj (unitMod A.toScheme)) 1) = g := by
    rw [finrank_fiber_one R A p]; exact (A.smoothOfRelativeDimension_iff g).mp ‹_› p
  have hlc : IsLocallyConstant fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (A.toScheme ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj (unitMod A.toScheme)) 1) := by
    convert IsLocallyConstant.const (X := PrimeSpectrum R) g using 1; funext p; exact hfg p
  refine ⟨hfin 1, projective_cohomology_of_isLocallyConstant_finrank_cohomology_fiber
      (unitMod A.toScheme) hM hfin hlc, fun p ↦ ?_, ?_⟩
  · rw [rankAtStalk_cohomology_eq_finrank_cohomology_fiber (unitMod A.toScheme) hM hfin hlc p, hfg p]
  · let f := Spec.map (CommRingCat.ofHom (algebraMap R R')); let A' := A.baseChange f
    let _ : A'.toScheme.Over (Spec (.of R')) := ⟨A'.toOver.hom⟩
    obtain ⟨eBC⟩ := nonempty_linearEquiv_tensor_cohomology_pullback (unitMod A.toScheme) hM hfin hlc R'
      (Y := A'.toScheme) (IsPullback.of_hasPullback A.toOver.hom f)
    exact ⟨eBC ≪≫ₗ abelianPullbackUnitEquiv R R' A 1⟩

end Lib.HilbertModularForms.Geometry.Crystalline
