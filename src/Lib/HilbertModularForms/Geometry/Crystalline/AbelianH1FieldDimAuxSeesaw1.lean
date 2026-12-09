module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
import TauCeti.AlgebraicGeometry.LineBundle.Stalk

/-!
# Cohomology base-change helpers for the Seesaw principle
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

/-- Explicit finiteness of cohomology for proper schemes over Noetherian affine bases. -/
def ProperCohomologyFinite : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))] (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] (q : ℕ), Module.Finite R (Cohomology M q)

lemma flat_stalk_of_isInvertible {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [Flat (X ↘ Spec (.of R))] (M : InvertibleSheaf X) (x : X) :
    Module.Flat R (M.obj.presheaf.stalk x) := by
  let f := X ↘ Spec (.of R)
  let : Algebra ((Spec (.of R)).presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have _ := RingHom.flat_algebraMap_iff.mp (Flat.stalkMap f x)
  let : Algebra Γ(Spec (.of R), ⊤) ((Spec (.of R)).presheaf.stalk (f x)) :=
    ((Spec (.of R)).presheaf.germ ⊤ (f x) trivial).hom.toAlgebra
  have _ := (isAffineOpen_top (Spec (.of R))).isLocalization_stalk ⟨f x, trivial⟩
  have _ : Module.Flat Γ(Spec (.of R), ⊤) ((Spec (.of R)).presheaf.stalk (f x)) :=
    IsLocalization.flat _ ((isAffineOpen_top _).primeIdealOf ⟨f x, trivial⟩).asIdeal.primeCompl
  let : Algebra R Γ(Spec (.of R), ⊤) := (((Spec (.of R)).baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  have hiso : ((Spec (.of R)).baseRingToStructurePresheaf R).app (op ⊤) = (Scheme.ΓSpecIso (.of R)).inv := by
    rw [Scheme.baseRingToStructurePresheaf_app_top]; ext r
    simp [Scheme.Modules.baseRingToGlobalSections_apply, show (Spec (.of R) ↘ Spec (.of R)) = 𝟙 _ by simp [specOverSpec_over]]
  have _ : Module.Flat R Γ(Spec (.of R), ⊤) := Module.Flat.of_linearEquiv
    (AlgEquiv.ofRingEquiv (f := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm) fun r ↦ by
      change (Scheme.ΓSpecIso (.of R)).inv.hom r = (((Spec (.of R)).baseRingToStructurePresheaf R).app (op ⊤)).hom r; rw [hiso]).toLinearEquiv.symm
  have _ := (Spec (.of R)).isScalarTower_base_section_stalk R (⟨f x, trivial⟩ : (⊤ : (Spec (.of R)).Opens))
  have _ := Module.Flat.trans R Γ(Spec (.of R), ⊤) ((Spec (.of R)).presheaf.stalk (f x))
  have _ : f.IsOver (Spec (.of R)) := ⟨by change f ≫ (Spec (.of R) ↘ Spec (.of R)) = f; simp [specOverSpec_over]⟩
  have _ : IsScalarTower R ((Spec (.of R)).presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    .of_algebraMap_eq fun r ↦ (Scheme.Hom.stalkMap_algebraMap R f x r).symm
  have _ := Module.Flat.trans R ((Spec (.of R)).presheaf.stalk (f x)) (X.presheaf.stalk x)
  obtain ⟨e⟩ := nonempty_linearEquiv_stalk_of_isInvertible M.obj x; exact Module.Flat.of_linearEquiv (e.restrictScalars R).symm

/-- Canonical `R'`-linear base-change map `R' ⊗[R] Γ(N, ⊤) →ₗ[R'] Γ(f^* N, ⊤)`. -/
def baseChangeGlobalSectionsMap {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] (N : (Spec (.of R)).Modules) :
    R' ⊗[R] Γ(N, ⊤) →ₗ[R'] Γ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R R')))).obj N, ⊤) :=
  let f := Spec.map (CommRingCat.ofHom (algebraMap R R'))
  have hf_over : f.IsOver (Spec (.of R)) := ⟨by simp [f, specOverSpec_over]⟩
  have hcomp_R : (Spec (.of R') ↘ Spec (.of R')) ≫ f = (Spec (.of R') ↘ Spec (.of R)) := by simp [f, specOverSpec_over]
  have happ : ∀ r : R, (f.appLE ⊤ ⊤ le_top).hom (baseRingToGlobalSections R (Spec (.of R)) r) =
      baseRingToGlobalSections R' (Spec (.of R')) (algebraMap R R' r) := fun r ↦ by
    have h1 := Scheme.Modules.app_baseRingToStructurePresheaf R f ⊤ r
    have h2 := (Spec (.of R')).baseRingToStructurePresheaf_app_algebraMap hcomp_R ⊤ r
    rw [Scheme.baseRingToStructurePresheaf_app_top] at h1 h2; exact h1.trans h2.symm
  have htower : IsScalarTower R R' Γ((Scheme.Modules.pullback f).obj N, ⊤) := .of_algebraMap_smul fun r s ↦ by
    have h2 := (Spec (.of R')).baseRingToStructurePresheaf_app_algebraMap hcomp_R ⊤ r
    rw [Scheme.baseRingToStructurePresheaf_app_top, Scheme.baseRingToStructurePresheaf_app_top] at h2
    change baseRingToGlobalSections R' (Spec (.of R')) (algebraMap R R' r) = baseRingToGlobalSections R (Spec (.of R')) r at h2
    rw [base_smul_globalSections, base_smul_globalSections, h2]
  let bilin : R' →ₗ[R] Γ(N, ⊤) →ₗ[R] Γ((Scheme.Modules.pullback f).obj N, ⊤) :=
    { toFun r' :=
        { toFun γ := r' • (f.pullbackSectionsLE N ⊤ ⊤ (by simp) γ)
          map_add' _ _ := by simp [_root_.map_add, smul_add]
          map_smul' r γ := by
            have h1 : f.pullbackSectionsLE N ⊤ ⊤ (by simp) (r • γ) = (f.appLE ⊤ ⊤ le_top).hom
                (baseRingToGlobalSections R (Spec (.of R)) r) • (f.pullbackSectionsLE N ⊤ ⊤ (by simp) γ) := by
              rw [base_smul_globalSections, map_smulₛₗ]
            simp only [RingHom.id_apply]; rw [h1, happ, ← base_smul_globalSections, smul_comm, algebraMap_smul] }
      map_add' _ _ := LinearMap.ext fun _ ↦ by simp [add_smul]
      map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [Algebra.smul_def, mul_smul, algebraMap_smul] }
  { toFun := TensorProduct.lift bilin
    map_add' := _root_.map_add _
    map_smul' r' x := by
      simp only [RingHom.id_apply]; induction x using TensorProduct.inductionOn with
      | tmul _ _ => rw [TensorProduct.smul_tmul', TensorProduct.lift.tmul, TensorProduct.lift.tmul]; dsimp [bilin]; rw [map_mul, mul_smul]
      | add _ _ h₁ h₂ => simp [smul_add, _root_.map_add, h₁, h₂] }

lemma baseChangeGlobalSectionsMap_tmul {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
    (N : (Spec (.of R)).Modules) (r' : R') (γ : Γ(N, ⊤)) : baseChangeGlobalSectionsMap N (r' ⊗ₜ[R] γ) =
      r' • ((Spec.map (CommRingCat.ofHom (algebraMap R R'))).pullbackSectionsLE N ⊤ ⊤ (by simp) γ) := by
  unfold baseChangeGlobalSectionsMap; simp

private def cycleMap0 {C : Type*} [Category* C] [Abelian C] {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex C c) {i₀ : ι} (h0 : (K.sc i₀).f = 0) : K.homology i₀ ⟶ K.X i₀ :=
  ((K.sc i₀).asIsoHomologyπ h0).inv ≫ K.iCycles i₀

private lemma homologyMap_comp_cycleMap0 {C : Type*} [Category* C] [Abelian C] {ι : Type*}
    {c : ComplexShape ι} {K₁ K₂ : HomologicalComplex C c} (φ : K₁ ⟶ K₂) {i₀ : ι}
    (h1 : (K₁.sc i₀).f = 0) (h2 : (K₂.sc i₀).f = 0) :
    HomologicalComplex.homologyMap φ i₀ ≫ cycleMap0 K₂ h2 = cycleMap0 K₁ h1 ≫ φ.f i₀ := by
  rw [← cancel_epi ((K₁.sc i₀).asIsoHomologyπ h1).hom]; dsimp [cycleMap0]
  have hL : ((K₁.sc i₀).asIsoHomologyπ h1).hom ≫ (((K₁.sc i₀).asIsoHomologyπ h1).inv ≫ K₁.iCycles i₀) ≫ φ.f i₀ =
      K₁.iCycles i₀ ≫ φ.f i₀ := by simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hnat : (K₁.sc i₀).homologyπ ≫ HomologicalComplex.homologyMap φ i₀ =
      HomologicalComplex.cyclesMap φ i₀ ≫ (K₂.sc i₀).homologyπ := HomologicalComplex.homologyπ_naturality φ i₀
  rw [hL, ShortComplex.asIsoHomologyπ_hom, ← Category.assoc, hnat, Category.assoc,
    ← ShortComplex.asIsoHomologyπ_hom (S := K₂.sc i₀) h2, Iso.hom_inv_id_assoc]; exact HomologicalComplex.cyclesMap_i φ i₀

private def restrictToTopBaseLinear (R : Type u) [CommRing R] {S : Scheme.{u}} [S.Over (Spec (.of R))] (N : S.Modules)
    {U : S.Opens} (hU : ⊤ ≤ U) : letI : Algebra R Γ(S, U) := ((S.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
    letI := sectionsBaseModule R N U; Γ(N, U) →ₗ[R] Γ(N, ⊤) := by
  letI : Algebra R Γ(S, U) := ((S.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  letI := sectionsBaseModule R N U
  exact
    { toFun s := N.presheaf.map (homOfLE hU).op s
      map_add' _ _ := map_add _ _ _
      map_smul' r a := by
        simp only [RingHom.id_apply]
        have hnat : S.presheaf.map (homOfLE hU).op (((S.baseRingToStructurePresheaf R).app (op U)).hom r) =
            baseRingToGlobalSections R S r := by
          have h1 := ConcreteCategory.congr_hom ((S.baseRingToStructurePresheaf R).naturality (homOfLE hU).op).symm r
          rwa [Scheme.baseRingToStructurePresheaf_app_top] at h1
        change N.presheaf.map (homOfLE hU).op (((S.baseRingToStructurePresheaf R).app (op U)).hom r • a) =
          baseRingToGlobalSections R S r • N.presheaf.map (homOfLE hU).op a
        rw [N.map_smul, hnat] }

/-- Finite projective `P^0 → P^1` presentation for `H⁰` with base change and section evaluation. -/
lemma exists_finite_projective_complex_h0_eval {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] {ι : Type u} [LinearOrder ι] [Finite ι]
    (U : ι → X.Opens) (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (M : X.Modules) [M.IsQuasicoherent] (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (hfin : ∀ n, Module.Finite R (Cohomology M n)) (i₀ : ι) (z : Spec (.of R) ⟶ X)
    (hz : z ≫ (X ↘ Spec (.of R)) = 𝟙 _) (hzU : Set.range z.base ⊆ (U i₀ : Set X)) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (qtilde : P.X 0 →ₗ[R] Γ((Scheme.Modules.pullback z).obj M, ⊤)),
      P.IsStrictlyGE 0 ∧ (∀ i, Module.Finite R (P.X i) ∧ Module.Projective R (P.X i)) ∧
      ∀ (R' : Type u) [CommRing R'] [Algebra R R'] (Y : Scheme.{u}) [Y.Over (Spec (.of R'))] (g : Y ⟶ X),
        IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R R'))) →
        ∀ (zY : Spec (.of R') ⟶ Y), zY ≫ (Y ↘ Spec (.of R')) = 𝟙 _ →
        ∀ (hzg : zY ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ z),
        ∃ e : LinearMap.ker ((((ModuleCat.extendScalars.{u, u, u} (algebraMap R R')).mapHomologicalComplex
            _).obj P).d 0 1).hom ≃ₗ[R'] Γ((Scheme.Modules.pullback g).obj M, ⊤),
          ∀ x, zY.pullbackSections ((Scheme.Modules.pullback g).obj M) ⊤ (e x) =
            (((Scheme.Modules.pullbackComp zY g ≪≫ Scheme.Modules.pullbackCongr hzg ≪≫
              (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap R R'))) z).symm).app
                M).inv.app ⊤) (baseChangeGlobalSectionsMap ((Scheme.Modules.pullback z).obj M)
                ((LinearMap.baseChange R' qtilde) ((ModuleCat.extendScalarsAlgebraMapIso (P.X 0)).hom x.1))) := by
  obtain ⟨P, ψ, hP₀, -, hP, -, hψ, _⟩ := exists_finite_projective_complex_cohomology_pullback U M hU hcover hM hfin
  let Psec := (sectionsBasePresheafFunctor R).obj M; let O := (strictMonoCechComplexFunctor U).obj Psec
  let ι₀ : U i₀ ⟶ (∏ᶜ fun _ : Fin 1 ↦ U i₀) := Limits.Pi.lift fun _ ↦ 𝟙 (U i₀)
  let β₀ : P.X 0 ⟶ Psec.obj (op (U i₀)) := ψ.f 0 ≫ (HomologicalComplex.extendXIso O ComplexShape.embeddingUpNat
    (ComplexShape.embeddingUpNat_f 0)).hom ≫ ((fromStrictMonoCechComplex U).app Psec).f 0 ≫
    Pi.π (fun a : Fin 1 → ι ↦ Psec.obj (op (∏ᶜ fun j ↦ U (a j)))) (fun _ ↦ i₀) ≫ Psec.map ι₀.op
  have hzpre : ⊤ ≤ z ⁻¹ᵁ U i₀ := fun p _ ↦ hzU ⟨p, rfl⟩
  have hsq : CommSq z (Spec (.of R) ↘ Spec (.of R)) (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R R))) :=
    CommSq.mk (by simp [hz, specOverSpec_over])
  let : Algebra R Γ(X, U i₀) := ((X.baseRingToStructurePresheaf R).app (op (U i₀))).hom.toAlgebra
  let _ := sectionsBaseModule R M (U i₀)
  have _ : IsScalarTower R Γ(X, U i₀) Γ(M, U i₀) := .of_algebraMap_smul fun _ _ ↦ rfl
  let : Algebra R Γ(Spec (.of R), z ⁻¹ᵁ U i₀) := (((Spec (.of R)).baseRingToStructurePresheaf R).app (op (z ⁻¹ᵁ U i₀))).hom.toAlgebra
  let _ := sectionsBaseModule R ((Scheme.Modules.pullback z).obj M) (z ⁻¹ᵁ U i₀)
  have _ : IsScalarTower R Γ(Spec (.of R), z ⁻¹ᵁ U i₀) Γ((Scheme.Modules.pullback z).obj M, z ⁻¹ᵁ U i₀) := .of_algebraMap_smul fun _ _ ↦ rfl
  let qtilde : P.X 0 →ₗ[R] Γ((Scheme.Modules.pullback z).obj M, ⊤) := (restrictToTopBaseLinear R
    ((Scheme.Modules.pullback z).obj M) hzpre).comp ((z.pullbackSectionsBaseLinear M (U i₀) hsq).comp (β₀.hom : P.X 0 →ₗ[R] Γ(M, U i₀)))
  refine ⟨P, qtilde, hP₀, hP, fun R' _ _ Y _ g H zY hzY hzg ↦ ?_⟩
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R R'); let P' := (F.mapHomologicalComplex _).obj P
  let M' := (Scheme.Modules.pullback g).obj M; have _ : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have hP'0d : P'.d (-1) 0 = 0 := (F.map_isZero (P.isZero_of_isStrictlyGE 0 (-1) (by omega))).eq_of_src _ _
  have hP'0 : (P'.sc 0).f = 0 := by change P'.d ((ComplexShape.up ℤ).prev 0) 0 = 0; rw [show (ComplexShape.up ℤ).prev 0 = -1 by simp]; exact hP'0d
  let e_ker := P'.homologyEquivOfIncomingDEqZero (i := -1) (j := 0) (k := 1) (by simp) (by simp) (LinearEquiv.refl _ _) hP'0d (Submodule.map_id _)
  have := hψ R' (algebraMap R R')
  let e_ψ := (asIso (HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map ψ) 0)).toLinearEquiv
  let e₁ : ((F.mapHomologicalComplex _).obj (orderedCechComplex R U M)).homology 0 ≅
      (((F.mapHomologicalComplex _).obj O).extend ComplexShape.embeddingUpNat).homology 0 :=
    HomologicalComplex.homologyMapIso (HomologicalComplex.mapExtendIso F O _) 0
  let e₂ : (((F.mapHomologicalComplex _).obj O).extend ComplexShape.embeddingUpNat).homology 0 ≅
      ((F.mapHomologicalComplex _).obj O).homology 0 := HomologicalComplex.extendHomologyIso _ _ (ComplexShape.embeddingUpNat_f 0)
  let e₃ : ((F.mapHomologicalComplex _).obj O).homology 0 ≅ ((F.mapHomologicalComplex _).obj ((cechComplexFunctor U).obj Psec)).homology 0 :=
    ((F.mapHomotopyEquiv (strictMonoCechComplexHomotopyEquiv U Psec)).toHomologyIso 0).symm
  let e_bc : ((F.mapHomologicalComplex _).obj ((cechComplexFunctor U).obj Psec)).homology 0 ≅
      ((cechComplexFunctor (fun i ↦ g ⁻¹ᵁ U i)).obj ((sectionsBasePresheafFunctor R').obj M')).homology 0 :=
    HomologicalComplex.homologyMapIso (cechComplexBaseChangeIso H U M hU) 0
  have hcoverY : ⨆ i, g ⁻¹ᵁ U i = ⊤ := by rw [← Scheme.Hom.preimage_iSup, hcover, Scheme.Hom.preimage_top]
  let S_M' : Sheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} R') := ⟨(sectionsBasePresheafFunctor R').obj M', isSheaf_sectionsBasePresheafFunctor_obj R' M'⟩
  let aug := TauCeti.CategoryTheory.cechAugmentation (fun i ↦ g ⁻¹ᵁ U i) isTerminalTop S_M'.obj
  have _ : QuasiIsoAt aug 0 := TauCeti.CategoryTheory.quasiIsoAt_cechAugmentation_zero_of_coversTop _
    isTerminalTop ((Opens.coversTop_iff Y (fun i ↦ g ⁻¹ᵁ U i)).2 hcoverY) S_M'
  let e_top : S_M'.obj.obj (op ⊤) ≃ₗ[R'] Γ(M', ⊤) :=
    { toFun s := s, map_add' _ _ := rfl, invFun s := s, left_inv _ := rfl, right_inv _ := rfl
      map_smul' r s := by simp only [RingHom.id_apply]; let s' : Γ(M', ⊤) := s; have hr := base_smul_globalSections R' Y M' r s'
                          change ((Y.baseRingToStructurePresheaf R').app (op ⊤)).hom r • s' = r • s'; rw [hr, Scheme.baseRingToStructurePresheaf_app_top, CommRingCat.hom_ofHom] }
  let e_glob := ((asIso (HomologicalComplex.homologyMap aug 0)).symm ≪≫ HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 (S_M'.obj.obj (op ⊤))).toLinearEquiv ≪≫ₗ e_top
  let e := e_ker.symm ≪≫ₗ e_ψ ≪≫ₗ (e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e_bc).toLinearEquiv ≪≫ₗ e_glob; refine ⟨e, fun x ↦ ?_⟩
  let C_cech := (cechComplexFunctor (fun i ↦ g ⁻¹ᵁ U i)).obj S_M'.obj
  let h_cech : C_cech.homology 0 := (e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e_bc).hom (e_ψ (e_ker.symm x))
  have hcycle_ker : (cycleMap0 P' hP'0).hom (e_ker.symm x) = x.1 := by
    obtain ⟨z₀, hz₀⟩ := (ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi (P'.homologyπ 0)) (e_ker.symm x)
    have hc1 : (cycleMap0 P' hP'0).hom (P'.homologyπ 0 z₀) = (P'.iCycles 0).hom z₀ := by
      dsimp [cycleMap0]; change (((P'.sc 0).asIsoHomologyπ hP'0).inv ≫ P'.iCycles 0).hom ((P'.sc 0).homologyπ z₀) = _
      rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_comp_asIsoHomologyπ_inv_assoc]
    have hc2 := P'.coe_homologyEquivOfIncomingDEqZero_homologyπ (i := -1) (j := 0) (k := 1) (by simp) (by simp) (LinearEquiv.refl R' (P'.X 0)) hP'0d (Submodule.map_id _) z₀
    change _ = (x : P'.X 0); rw [← hz₀, hc1, ← e_ker.apply_symm_apply x, ← hz₀]; exact hc2.symm
  have hC0 : (C_cech.sc 0).f = 0 := rfl
  have h_res_glob : M'.presheaf.map (homOfLE (le_top : (∏ᶜ fun _ : Fin 1 ↦ g ⁻¹ᵁ U i₀) ≤ ⊤)).op (e x) =
      Pi.π (fun a : Fin 1 → ι ↦ S_M'.obj.obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U (a j)))) (fun _ ↦ i₀) ((cycleMap0 C_cech hC0).hom h_cech) := by
    let x_top : S_M'.obj.obj (op ⊤) := e_top.symm (e x)
    have hcech_eq : h_cech = HomologicalComplex.homologyMap aug 0 ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 (S_M'.obj.obj (op ⊤))).inv x_top) := by
      have h1 : e_glob h_cech = e x := rfl
      have h2 := congrArg (HomologicalComplex.homologyMap aug 0 ∘ (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 (S_M'.obj.obj (op ⊤))).inv ∘ e_top.symm) h1
      dsimp [e_glob] at h2; rw [e_top.symm_apply_apply, ← ConcreteCategory.comp_apply _ (HomologicalComplex.singleObjHomologySelfIso _ 0 _).inv,
        Iso.hom_inv_id, ConcreteCategory.id_apply, ← ConcreteCategory.comp_apply, IsIso.inv_hom_id, ConcreteCategory.id_apply] at h2; exact h2
    rw [hcech_eq]
    have hs0 : (((CochainComplex.single₀ (ModuleCat.{u} R')).obj (S_M'.obj.obj (op ⊤))).sc 0).f = 0 := by simp
    have hcmp := ConcreteCategory.congr_hom (homologyMap_comp_cycleMap0 aug hs0 hC0) ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 (S_M'.obj.obj (op ⊤))).inv x_top)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hcmp
    have hsingle : (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 (S_M'.obj.obj (op ⊤))).inv ≫ cycleMap0 _ hs0 =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 _).inv := by
      rw [← cancel_epi (HomologicalComplex.singleObjHomologySelfIso _ 0 _).hom, Iso.hom_inv_id_assoc,
        ← cancel_epi (((CochainComplex.single₀ (ModuleCat.{u} R')).obj _).homologyπ 0), HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom_assoc]
      change (((CochainComplex.single₀ (ModuleCat.{u} R')).obj _).sc 0).homologyπ ≫ (((CochainComplex.single₀ (ModuleCat.{u} R')).obj _).sc 0 |>.asIsoHomologyπ hs0).inv ≫ _ = _
      rw [ShortComplex.homologyπ_comp_asIsoHomologyπ_inv_assoc]; simp [HomologicalComplex.singleObjCyclesSelfIso, HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
    have haug_π := ConcreteCategory.congr_hom (TauCeti.CategoryTheory.cechAugmentation_f_zero_comp_π (fun i ↦ g ⁻¹ᵁ U i) isTerminalTop S_M'.obj (fun _ ↦ i₀))
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (S_M'.obj.obj (op ⊤))).inv x_top)
    erw [ConcreteCategory.comp_apply] at haug_π; rw [hcmp, ← ConcreteCategory.comp_apply (HomologicalComplex.singleObjHomologySelfIso _ 0 _).inv (cycleMap0 _ hs0), hsingle]
    erw [haug_π]; simp [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
    rw [Subsingleton.elim (isTerminalTop.from (∏ᶜ fun j ↦ g ⁻¹ᵁ U i₀)) (homOfLE (le_top : (∏ᶜ fun _ : Fin 1 ↦ g ⁻¹ᵁ U i₀) ≤ ⊤))]; rfl
  have hcycle_cech : (cycleMap0 C_cech hC0).hom h_cech = ((cechComplexBaseChangeIso H U M hU).hom.f 0).hom
      ((F.map (((fromStrictMonoCechComplex U).app Psec).f 0)).hom ((F.map (HomologicalComplex.extendXIso O ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0)).hom).hom ((F.map (ψ.f 0)).hom x.1))) := by
    have h_f3 : (((F.mapHomologicalComplex _).obj ((cechComplexFunctor U).obj Psec)).sc 0).f = 0 := by change F.map (((cechComplexFunctor U).obj Psec).d _ 0) = 0; simp
    have h_fO : (((F.mapHomologicalComplex _).obj O).sc 0).f = 0 := by change F.map (O.d _ 0) = 0; simp
    have h_fext : ((((F.mapHomologicalComplex _).obj O).extend ComplexShape.embeddingUpNat).sc 0).f = 0 := (HomologicalComplex.isZero_extend_X _ _ _ (by simp)).eq_of_src _ _
    have h_ford : (((F.mapHomologicalComplex _).obj (orderedCechComplex R U M)).sc 0).f = 0 := (F.map_isZero ((orderedCechComplex R U M).isZero_of_isStrictlyGE 0 _ (by simp))).eq_of_src _ _
    dsimp [h_cech, e_bc]; rw [HomologicalComplex.homologyMapIso_hom, ← ConcreteCategory.comp_apply, homologyMap_comp_cycleMap0 _ h_f3 hC0]
    change ((cechComplexBaseChangeIso H U M hU).hom.f 0).hom ((cycleMap0 _ h_f3).hom (e₃.hom ((e₁ ≪≫ e₂).hom (e_ψ (e_ker.symm x))))) = _; congr 1
    change (cycleMap0 _ h_f3).hom (HomologicalComplex.homologyMap (F.mapHomotopyEquiv (strictMonoCechComplexHomotopyEquiv U Psec)).inv 0 ((e₁ ≪≫ e₂).hom (e_ψ (e_ker.symm x)))) = _
    rw [← ConcreteCategory.comp_apply, homologyMap_comp_cycleMap0 _ h_fO h_f3, ConcreteCategory.comp_apply,
      show (F.mapHomotopyEquiv (strictMonoCechComplexHomotopyEquiv U Psec)).inv.f 0 = F.map (((fromStrictMonoCechComplex U).app Psec).f 0) by simp [Functor.mapHomotopyEquiv]]; congr 1
    have he2 : e₂.hom ≫ cycleMap0 ((F.mapHomologicalComplex _).obj O) h_fO = cycleMap0 (((F.mapHomologicalComplex _).obj O).extend ComplexShape.embeddingUpNat) h_fext ≫
        (HomologicalComplex.extendXIso ((F.mapHomologicalComplex _).obj O) ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0)).hom := by
      rw [← cancel_epi ((((F.mapHomologicalComplex _).obj O).extend ComplexShape.embeddingUpNat).homologyπ 0)]
      dsimp [e₂, cycleMap0]; rw [HomologicalComplex.homologyπ_extendHomologyIso_hom_assoc]
      change ((((F.mapHomologicalComplex _).obj O).extendCyclesIso _ _).hom ≫ ((((F.mapHomologicalComplex _).obj O).sc 0).homologyπ ≫
        ((((F.mapHomologicalComplex _).obj O).sc 0).asIsoHomologyπ h_fO).inv ≫ ((F.mapHomologicalComplex _).obj O).iCycles 0)) = _
      rw [ShortComplex.homologyπ_comp_asIsoHomologyπ_inv_assoc, HomologicalComplex.extendCyclesIso_hom_iCycles]
      erw [← Category.assoc (((((F.mapHomologicalComplex _).obj O).extend ComplexShape.embeddingUpNat).sc 0).homologyπ), ShortComplex.homologyπ_comp_asIsoHomologyπ_inv_assoc]
    rw [← ConcreteCategory.comp_apply, Iso.trans_hom, Category.assoc, he2, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]; dsimp [e₁]
    have hmap : ((HomologicalComplex.mapExtendIso F O ComplexShape.embeddingUpNat).hom.f 0) ≫ (HomologicalComplex.extendXIso ((F.mapHomologicalComplex _).obj O) ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0)).hom =
        F.map (HomologicalComplex.extendXIso O ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0)).hom := by
      have hmf : (HomologicalComplex.mapExtendIso F O ComplexShape.embeddingUpNat).hom.f 0 = F.map (O.extendXIso ComplexShape.embeddingUpNat (rfl : ComplexShape.embeddingUpNat.f 0 = 0)).hom ≫
          (((F.mapHomologicalComplex _).obj O).extendXIso ComplexShape.embeddingUpNat (rfl : ComplexShape.embeddingUpNat.f 0 = 0)).inv :=
        HomologicalComplex.mapExtendIso_hom_f F O ComplexShape.embeddingUpNat (rfl : ComplexShape.embeddingUpNat.f 0 = 0)
      rw [hmf, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    erw [HomologicalComplex.homologyMapIso_hom, ConcreteCategory.comp_apply (cycleMap0 _ h_fext) _, ← ConcreteCategory.comp_apply (HomologicalComplex.homologyMap (HomologicalComplex.mapExtendIso F O ComplexShape.embeddingUpNat).hom 0) (cycleMap0 _ h_fext),
      homologyMap_comp_cycleMap0 _ h_ford h_fext, ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply ((HomologicalComplex.mapExtendIso F O _).hom.f 0), hmap]; congr 1
    change (cycleMap0 _ h_ford).hom (HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map ψ) 0 (e_ker.symm x)) = _
    erw [← ConcreteCategory.comp_apply, homologyMap_comp_cycleMap0 ((F.mapHomologicalComplex _).map ψ) hP'0 h_ford, ConcreteCategory.comp_apply]; exact congrArg (F.map (ψ.f 0)).hom hcycle_ker
  let ι₀_Y : g ⁻¹ᵁ U i₀ ⟶ (∏ᶜ fun _ : Fin 1 ↦ g ⁻¹ᵁ U i₀) := Limits.Pi.lift fun _ ↦ 𝟙 _
  have h_res_Y : M'.presheaf.map (homOfLE (by simp : g ⁻¹ᵁ U i₀ ≤ ⊤)).op (e x) = ((sectionsPullbackExtend H.toCommSq M).app (op (U i₀))).hom ((F.map β₀).hom x.1) := by
    have h1 := congrArg (S_M'.obj.map ι₀_Y.op) h_res_glob
    have h1' : M'.presheaf.map (homOfLE (by simp : g ⁻¹ᵁ U i₀ ≤ ⊤)).op (e x) = (S_M'.obj.map ι₀_Y.op).hom (M'.presheaf.map (homOfLE (le_top : (∏ᶜ fun _ : Fin 1 ↦ g ⁻¹ᵁ U i₀) ≤ ⊤)).op (e x)) := by
      change _ = M'.presheaf.map ι₀_Y.op (M'.presheaf.map _ (e x)); rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
    rw [h1', h1, hcycle_cech]
    have hbc2 := ConcreteCategory.congr_hom (cechComplexBaseChangeIso_hom_f_π_assoc H U M hU 0 (fun _ ↦ i₀) (S_M'.obj.map ι₀_Y.op))
      ((F.map (((fromStrictMonoCechComplex U).app Psec).f 0)).hom ((F.map (HomologicalComplex.extendXIso O ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0)).hom).hom ((F.map (ψ.f 0)).hom x.1)))
    rw [← Category.assoc] at hbc2; erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hbc2; erw [hbc2, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    have hmap_comp (s : S_M'.obj.obj (op (g ⁻¹ᵁ ∏ᶜ fun j : Fin 1 ↦ U i₀))) : (S_M'.obj.map ι₀_Y.op).hom ((S_M'.obj.map (homOfLE (g.preimage_finite_product fun j ↦ U i₀).ge).op).hom s) =
        (S_M'.obj.map ((TopologicalSpace.Opens.map g.base).map ι₀).op).hom s := by rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
    rw [hmap_comp]
    have hnat := ConcreteCategory.congr_hom ((sectionsPullbackExtend H.toCommSq M).naturality ι₀.op).symm ((F.map (Pi.π (fun a : Fin 1 → ι ↦ Psec.obj (op (∏ᶜ fun j ↦ U (a j)))) (fun _ ↦ i₀))).hom
      ((F.map (((fromStrictMonoCechComplex U).app Psec).f 0)).hom ((F.map (HomologicalComplex.extendXIso O ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0)).hom).hom ((F.map (ψ.f 0)).hom x.1))))
    rw [Functor.comp_map, Functor.comp_map] at hnat; dsimp only [β₀, F, Psec, M', S_M'] at hnat ⊢; simp only [Functor.map_comp, ConcreteCategory.comp_apply] at hnat ⊢
    have h_pi_iota : (ModuleCat.extendScalars (algebraMap R R')).map (Pi.π (fun a : Fin 1 → ι ↦ ((sectionsBasePresheafFunctor R).obj M).obj (op (∏ᶜ fun j ↦ U (a j)))) (fun _ ↦ i₀) ≫
        ((sectionsBasePresheafFunctor R).obj M).map ι₀.op) = (ModuleCat.extendScalars (algebraMap R R')).map (Pi.π (fun a : Fin 1 → ι ↦ ((sectionsBasePresheafFunctor R).obj M).obj
        (op (∏ᶜ fun j ↦ U (a j)))) (fun _ ↦ i₀)) ≫ (ModuleCat.extendScalars (algebraMap R R')).map (((sectionsBasePresheafFunctor R).obj M).map ι₀.op) := Functor.map_comp _ _ _
    erw [h_pi_iota, ConcreteCategory.comp_apply]; exact hnat
  have hzYpre : ⊤ ≤ zY ⁻¹ᵁ (g ⁻¹ᵁ U i₀) := fun p _ ↦ by change (zY ≫ g).base p ∈ U i₀; rw [hzg]; exact hzU ⟨_, rfl⟩
  have hzg_pre : ⊤ ≤ (zY ≫ g) ⁻¹ᵁ U i₀ := fun q _ ↦ by change (zY ≫ g).base q ∈ U i₀; rw [hzg]; exact hzU ⟨_, rfl⟩
  let f' := Spec.map (CommRingCat.ofHom (algebraMap R R')); have hfz_pre : ⊤ ≤ (f' ≫ z) ⁻¹ᵁ U i₀ := fun q _ ↦ hzU ⟨_, rfl⟩
  let iso := Scheme.Modules.pullbackComp zY g ≪≫ Scheme.Modules.pullbackCongr hzg ≪≫ (Scheme.Modules.pullbackComp f' z).symm
  have hsqY : CommSq zY (Spec (.of R') ↘ Spec (.of R')) (Y ↘ Spec (.of R')) (Spec.map (CommRingCat.ofHom (algebraMap R' R'))) := CommSq.mk (by simp [hzY, specOverSpec_over])
  let : Algebra R' Γ(Y, g ⁻¹ᵁ U i₀) := ((Y.baseRingToStructurePresheaf R').app (op (g ⁻¹ᵁ U i₀))).hom.toAlgebra
  let _ := sectionsBaseModule R' M' (g ⁻¹ᵁ U i₀); have _ : IsScalarTower R' Γ(Y, g ⁻¹ᵁ U i₀) Γ(M', g ⁻¹ᵁ U i₀) := .of_algebraMap_smul fun _ _ ↦ rfl
  let : Algebra R' Γ(Spec (.of R'), zY ⁻¹ᵁ (g ⁻¹ᵁ U i₀)) := (((Spec (.of R')).baseRingToStructurePresheaf R').app (op (zY ⁻¹ᵁ (g ⁻¹ᵁ U i₀)))).hom.toAlgebra
  let _ := sectionsBaseModule R' ((Scheme.Modules.pullback zY).obj M') (zY ⁻¹ᵁ (g ⁻¹ᵁ U i₀))
  have _ : IsScalarTower R' Γ(Spec (.of R'), zY ⁻¹ᵁ (g ⁻¹ᵁ U i₀)) Γ((Scheme.Modules.pullback zY).obj M', zY ⁻¹ᵁ (g ⁻¹ᵁ U i₀)) := .of_algebraMap_smul fun _ _ ↦ rfl
  let ext0 : R' ⊗[R] P.X 0 →ₗ[R'] Γ(M', g ⁻¹ᵁ U i₀) :=
    { toFun y := ((sectionsPullbackExtend H.toCommSq M).app (op (U i₀))).hom ((F.map β₀).hom ((ModuleCat.extendScalarsAlgebraMapIso (P.X 0)).inv y))
      map_add' _ _ := by erw [_root_.map_add, _root_.map_add, _root_.map_add]; rfl
      map_smul' _ _ := by erw [_root_.map_smul, _root_.map_smul, LinearMap.map_smul]; rfl }
  let L₁ := (restrictToTopBaseLinear R' ((Scheme.Modules.pullback zY).obj M') hzYpre) ∘ₗ (zY.pullbackSectionsBaseLinear M' (g ⁻¹ᵁ U i₀) hsqY) ∘ₗ ext0
  let iso_lin : Γ((Scheme.Modules.pullback f').obj ((Scheme.Modules.pullback z).obj M), ⊤) →ₗ[R'] Γ((Scheme.Modules.pullback zY).obj M', ⊤) :=
    { toFun s := ((iso.app M).inv.app ⊤) s
      map_add' _ _ := map_add _ _ _
      map_smul' r' s := by simp only [RingHom.id_apply]; rw [base_smul_globalSections, base_smul_globalSections]; exact ((iso.app M).inv).app_smul _ _ }
  let L₂ := iso_lin ∘ₗ (baseChangeGlobalSectionsMap ((Scheme.Modules.pullback z).obj M)) ∘ₗ (LinearMap.baseChange R' qtilde)
  have hL : L₁ = L₂ := by
    apply LinearMap.ext; intro y; induction y using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp [_root_.map_add, h₁, h₂]
    | tmul r' p =>
      rw [show r' ⊗ₜ[R] p = r' • ((1 : R') ⊗ₜ[R] p) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], L₁.map_smul, L₂.map_smul]; congr 1
      dsimp only [L₁, L₂, iso_lin, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.baseChange_tmul]
      have hex0 : ext0 ((1 : R') ⊗ₜ[R] p) = ((sectionsPullbackExtend H.toCommSq M).app (op (U i₀))).hom ((F.map β₀).hom ((ModuleCat.extendScalarsAlgebraMapIso (P.X 0)).inv ((1 : R') ⊗ₜ[R] p))) := rfl
      rw [hex0]; have hnat_β := ConcreteCategory.congr_hom (ModuleCat.extendScalarsAlgebraMapIso_inv_naturality β₀) ((1 : R') ⊗ₜ[R] p)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, LinearMap.baseChange_tmul] at hnat_β; let s0 : Γ(M, U i₀) := β₀.hom p
      have h_app1 : ((sectionsPullbackExtend H.toCommSq M).app (op (U i₀))).hom ((F.map β₀).hom ((ModuleCat.extendScalarsAlgebraMapIso (P.X 0)).inv ((1 : R') ⊗ₜ[R] p))) = g.pullbackSections M (U i₀) s0 := by
        rw [← hnat_β, ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
        exact (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply _ _).symm.trans (extendRestrictScalarsAdj_homEquiv_sectionsPullbackExtend_app_hom_apply H.toCommSq M (op (U i₀)) s0)
      rw [h_app1, baseChangeGlobalSectionsMap_tmul, one_smul]
      have h_le_eq : (restrictToTopBaseLinear R' ((Scheme.Modules.pullback zY).obj M') hzYpre) ((zY.pullbackSectionsBaseLinear M' (g ⁻¹ᵁ U i₀) hsqY) (g.pullbackSections M (U i₀) s0)) =
          zY.pullbackSectionsLE M' (g ⁻¹ᵁ U i₀) ⊤ hzYpre (g.pullbackSections M (U i₀) s0) := by
        rw [Scheme.Hom.pullbackSectionsLE_apply]; simp [restrictToTopBaseLinear, Scheme.Hom.pullbackSectionsBaseLinear_apply]
      rw [h_le_eq, ← Scheme.Hom.pullbackSectionsLE_self (g := g), ← g.pullbackSectionsLE_comp M (U i₀) zY (g ⁻¹ᵁ U i₀) le_rfl hzYpre s0]
      have hq_eq : qtilde p = ((Scheme.Modules.pullback z).obj M).presheaf.map (homOfLE hzpre).op (z.pullbackSections M (U i₀) s0) := by
        dsimp only [qtilde, LinearMap.comp_apply, restrictToTopBaseLinear, LinearMap.coe_mk, AddHom.coe_mk]; erw [Scheme.Hom.pullbackSectionsBaseLinear_apply]; rfl
      have hfz_pre' : ⊤ ≤ f' ⁻¹ᵁ (z ⁻¹ᵁ U i₀) := hfz_pre
      have hf_res : f'.pullbackSectionsLE ((Scheme.Modules.pullback z).obj M) (z ⁻¹ᵁ U i₀) ⊤ hfz_pre' (z.pullbackSections M (U i₀) s0) =
          f'.pullbackSectionsLE ((Scheme.Modules.pullback z).obj M) ⊤ ⊤ (by simp) (qtilde p) := by
        rw [hq_eq]; exact (f'.pullbackSectionsLE_map ((Scheme.Modules.pullback z).obj M) (z ⁻¹ᵁ U i₀) ⊤ hfz_pre' (homOfLE hzpre) (by simp) (z.pullbackSections M (U i₀) s0)).symm
      rw [← hf_res, ← Scheme.Hom.pullbackSectionsLE_self (g := z), ← z.pullbackSectionsLE_comp M (U i₀) f' (z ⁻¹ᵁ U i₀) le_rfl hfz_pre' s0]
      have h_cancel_f : (((pullbackComp f' z).hom.app M).app ⊤) ((((pullbackComp f' z).inv.app M).app ⊤) (Scheme.Hom.pullbackSectionsLE (f' ≫ z) M (U i₀) ⊤ hfz_pre s0)) =
          Scheme.Hom.pullbackSectionsLE (f' ≫ z) M (U i₀) ⊤ hfz_pre s0 := by
        rw [← ConcreteCategory.comp_apply]; change ((((pullbackComp f' z).inv.app M ≫ (pullbackComp f' z).hom.app M).app ⊤)) _ = _; simp
      have hcongr_inv : ((Scheme.Modules.pullbackCongr hzg).inv.app M).app ⊤ (Scheme.Hom.pullbackSectionsLE (f' ≫ z) M (U i₀) ⊤ hfz_pre s0) =
          Scheme.Hom.pullbackSectionsLE (zY ≫ g) M (U i₀) ⊤ hzg_pre s0 := by
        rw [← Scheme.Hom.pullbackSectionsLE_congr (zY ≫ g) M (U i₀) ⊤ hzg_pre hzg s0, ← ConcreteCategory.comp_apply]
        change ((((pullbackCongr hzg).hom.app M ≫ (pullbackCongr hzg).inv.app M).app ⊤)) _ = _; simp
      have h_iso_eval (t : Γ((Scheme.Modules.pullback f').obj ((Scheme.Modules.pullback z).obj M), ⊤)) : ((iso.app M).inv.app ⊤) t =
          (((pullbackComp zY g).inv.app M).app ⊤) ((((pullbackCongr hzg).inv.app M).app ⊤) ((((pullbackComp f' z).hom.app M).app ⊤) t)) := by simp [iso]
      rw [h_iso_eval, h_cancel_f, hcongr_inv]
  have h_zY : zY.pullbackSections M' ⊤ (e x) = zY.pullbackSectionsLE M' (g ⁻¹ᵁ U i₀) ⊤ hzYpre (((sectionsPullbackExtend H.toCommSq M).app (op (U i₀))).hom ((F.map β₀).hom x.1)) := by
    rw [← h_res_Y, ← zY.pullbackSectionsLE_top]; exact (zY.pullbackSectionsLE_map M' ⊤ ⊤ (by simp) (homOfLE (by simp : g ⁻¹ᵁ U i₀ ≤ ⊤)) hzYpre (e x)).symm
  have hx1 : (restrictToTopBaseLinear R' ((Scheme.Modules.pullback zY).obj M') hzYpre) ((zY.pullbackSectionsBaseLinear M' (g ⁻¹ᵁ U i₀) hsqY)
      (((sectionsPullbackExtend H.toCommSq M).app (op (U i₀))).hom ((F.map β₀).hom ((ModuleCat.extendScalarsAlgebraMapIso (P.X 0)).inv ((ModuleCat.extendScalarsAlgebraMapIso (P.X 0)).hom x.1))))) =
      ((iso.app M).inv.app ⊤) (baseChangeGlobalSectionsMap ((Scheme.Modules.pullback z).obj M) ((LinearMap.baseChange R' qtilde) ((ModuleCat.extendScalarsAlgebraMapIso (P.X 0)).hom x.1))) :=
    congrArg (· ((ModuleCat.extendScalarsAlgebraMapIso (P.X 0)).hom x.1)) hL
  rw [show (ModuleCat.extendScalarsAlgebraMapIso (P.X 0)).inv ((ModuleCat.extendScalarsAlgebraMapIso (P.X 0)).hom x.1) = x.1 by
    rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]] at hx1
  have h_lhs_eq (s : Γ(M', g ⁻¹ᵁ U i₀)) : zY.pullbackSectionsLE M' (g ⁻¹ᵁ U i₀) ⊤ hzYpre s =
      (restrictToTopBaseLinear R' ((Scheme.Modules.pullback zY).obj M') hzYpre) ((zY.pullbackSectionsBaseLinear M' (g ⁻¹ᵁ U i₀) hsqY) s) := by
    rw [Scheme.Hom.pullbackSectionsLE_apply]; simp [restrictToTopBaseLinear, Scheme.Hom.pullbackSectionsBaseLinear_apply]
  rw [h_zY]; erw [h_lhs_eq]; exact hx1

end Lib.HilbertModularForms.Geometry.Crystalline
