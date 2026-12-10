module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxSeesaw1
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity

/-!
# Seesaw helper lemmas: residue fields, trivialization on `Spec`, and closed fiber triviality
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct
open MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

lemma residueField_ringEquiv_of_isMaximal_of_isAlgClosed {L R : Type u} [Field L] [IsAlgClosed L]
    [CommRing R] [Algebra L R] [Algebra.FiniteType L R] (p : PrimeSpectrum R) [p.asIdeal.IsMaximal] :
    ∃ e : p.asIdeal.ResidueField ≃+* L,
      (e.toRingHom.comp (algebraMap R p.asIdeal.ResidueField)).comp (algebraMap L R) = RingHom.id L := by
  let _ := Ideal.Quotient.field p.asIdeal
  have _ : Algebra.FiniteType L (R ⧸ p.asIdeal) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ L p.asIdeal) Ideal.Quotient.mk_surjective
  have _ : Module.Finite L (R ⧸ p.asIdeal) := finite_of_finite_type_of_isJacobsonRing L (R ⧸ p.asIdeal)
  have _ : Algebra.IsIntegral L (R ⧸ p.asIdeal) := Algebra.IsIntegral.of_finite L (R ⧸ p.asIdeal)
  have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := L) (K := R ⧸ p.asIdeal)
  let eQL : (R ⧸ p.asIdeal) ≃+* L := (RingEquiv.ofBijective (algebraMap L (R ⧸ p.asIdeal)) hbij).symm
  let eQR : (R ⧸ p.asIdeal) ≃+* p.asIdeal.ResidueField := RingEquiv.ofBijective
    (algebraMap (R ⧸ p.asIdeal) p.asIdeal.ResidueField)
    ((IsFractionRing.self_iff_bijective (R := R ⧸ p.asIdeal) p.asIdeal.ResidueField).mp inferInstance)
  refine ⟨eQR.symm.trans eQL, RingHom.ext fun c ↦ ?_⟩
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.id_apply]
  change eQL (eQR.symm (algebraMap R p.asIdeal.ResidueField (algebraMap L R c))) = c
  rw [← IsScalarTower.algebraMap_apply L R p.asIdeal.ResidueField,
    IsScalarTower.algebraMap_apply L (R ⧸ p.asIdeal) p.asIdeal.ResidueField,
    show (algebraMap (R ⧸ p.asIdeal) p.asIdeal.ResidueField) (algebraMap L (R ⧸ p.asIdeal) c) =
      eQR (algebraMap L (R ⧸ p.asIdeal) c) from rfl, eQR.symm_apply_apply]
  exact show eQL (eQL.symm c) = c by rw [eQL.apply_symm_apply]

lemma trivialObj_of_nonvanishingLocus_eq_top {X : Scheme.{u}} (M : InvertibleSheaf X)
    (s : Γ(M.obj, ⊤)) (hs : M.obj.nonvanishingLocus s = ⊤) : Nonempty (M.obj ≅ 𝟙_ X.Modules) := by
  have _ : IsIso (M.obj.unitHomEquiv.symm (M.obj.sectionsEquivTop.symm s)) :=
    TauCeti.SheafOfModules.isIso_unitHomEquiv_symm (M.obj.sectionsEquivTop.symm s) fun W ↦ by
      rw [PresheafOfModules.sections.eval, Scheme.Modules.sectionsEquivTop_symm_val]
      exact (Scheme.Modules.le_nonvanishingLocus_iff s (𝟙 ⊤)).mp (by rw [hs]) W.unop W.unop.leTop
  exact ⟨(asIso (M.obj.unitHomEquiv.symm (M.obj.sectionsEquivTop.symm s))).symm⟩

lemma finrank_fiber_eq_one_of_algClosed {L R : Type u} [Field L] [IsAlgClosed L]
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [Algebra L R] [Algebra.FiniteType L R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))] [Flat (X ↘ Spec (.of R))]
    (M : InvertibleSheaf X) (hfin : ∀ n, Module.Finite R (Cohomology M.obj n))
    (hclosed : ∀ (p : PrimeSpectrum R), p.asIdeal.IsMaximal →
      Module.finrank p.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback
        (pullback.fst (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj
          M.obj) 0) = 1)
    (p : PrimeSpectrum R) :
    Module.finrank p.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback
      (pullback.fst (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj
        M.obj) 0) = 1 := by
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have _ : IsSeparated (terminal.from X) := by rw [← terminal.comp_from (X ↘ Spec (.of R))]; infer_instance
  have husc := upperSemicontinuous_finrank_cohomology_fiber (R := R) M.obj (flat_stalk_of_isInvertible M) hfin 0
  let f := fun q : PrimeSpectrum R ↦ Module.finrank q.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback
    (pullback.fst (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))))).obj M.obj) 0)
  have hge2 : {q | 2 ≤ f q} = ∅ := by
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    by_contra hq
    obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp
      (UpperSemicontinuous.isClosed_preimage husc (2 : ℕ))
    have hqI : (I : Set R) ⊆ q.asIdeal :=
      (PrimeSpectrum.mem_zeroLocus q (I : Set R)).mp
        ((Set.ext_iff.mp hI q).mp (by change 2 ≤ f q; omega))
    obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    have hm2 : 2 ≤ f ⟨m, hm.isPrime⟩ :=
      (Set.ext_iff.mp hI ⟨m, hm.isPrime⟩).mpr ((PrimeSpectrum.mem_zeroLocus _ _).mpr (hqI.trans hqm))
    have hm1 := hclosed ⟨m, hm.isPrime⟩ hm
    change f ⟨m, hm.isPrime⟩ = 1 at hm1
    omega
  have hge1 : {q | 1 ≤ f q} = Set.univ := by
    obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp
      (UpperSemicontinuous.isClosed_preimage husc (1 : ℕ))
    have hIJ : I ≤ Ideal.jacobson (⊥ : Ideal R) := le_sInf fun m ⟨_, hm⟩ ↦ by
      have hm1 : ⟨m, hm.isPrime⟩ ∈ PrimeSpectrum.zeroLocus (I : Set R) :=
        (Set.ext_iff.mp hI ⟨m, hm.isPrime⟩).mp (by
          change 1 ≤ f ⟨m, hm.isPrime⟩
          have heq1 : f ⟨m, hm.isPrime⟩ = 1 := hclosed ⟨m, hm.isPrime⟩ hm
          omega)
      exact (PrimeSpectrum.mem_zeroLocus _ _).mp hm1
    have hJac : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := L)
    have hIbot : I = ⊥ := le_bot_iff.mp (hIJ.trans (hJac.out Ideal.isRadical_bot).le)
    have hpre : f ⁻¹' Set.Ici 1 = Set.univ := by rw [hI, hIbot]; exact PrimeSpectrum.zeroLocus_bot
    exact hpre
  have h1 : 1 ≤ f p := (Set.ext_iff.mp hge1 p).mpr (Set.mem_univ p)
  have h2 : ¬ 2 ≤ f p := fun h ↦ ((Set.ext_iff.mp hge2 p).mp h).elim
  change f p = 1; omega

def specUnitTopEquiv {R : Type u} [CommRing R] (M : (Spec (.of R)).Modules)
    (iso : M ≅ 𝟙_ (Spec (.of R)).Modules) :
    let _ := globalSectionsBaseModule R (Spec (.of R)) M
    Γ(M, ⊤) ≃ₗ[R] R := by
  let _ := globalSectionsBaseModule R (Spec (.of R)) M
  exact
    { toFun s := (Scheme.ΓSpecIso (.of R)).hom.hom ((iso.hom.app ⊤).hom s : Γ(Spec (.of R), ⊤))
      invFun r := (iso.inv.app ⊤).hom (((Scheme.ΓSpecIso (.of R)).inv.hom r : Γ(Spec (.of R), ⊤)))
      left_inv s := by
        have h1 : (Scheme.ΓSpecIso (.of R)).inv.hom ((Scheme.ΓSpecIso (.of R)).hom.hom
            ((iso.hom.app ⊤).hom s : Γ(Spec (.of R), ⊤))) = (iso.hom.app ⊤).hom s :=
          ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).hom_inv_id ((iso.hom.app ⊤).hom s)
        have h2 : (iso.inv.app ⊤).hom ((iso.hom.app ⊤).hom s) = s := by
          change (iso.hom.app ⊤ ≫ iso.inv.app ⊤).hom s = _
          rw [← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id]; rfl
        change (iso.inv.app ⊤).hom ((Scheme.ΓSpecIso (.of R)).inv.hom ((Scheme.ΓSpecIso (.of R)).hom.hom
            ((iso.hom.app ⊤).hom s : Γ(Spec (.of R), ⊤)))) = s
        rw [h1, h2]
      right_inv r := by
        have h1 : (iso.hom.app ⊤).hom ((iso.inv.app ⊤).hom
            ((Scheme.ΓSpecIso (.of R)).inv.hom r : Γ(𝟙_ (Spec (.of R)).Modules, ⊤))) =
            (Scheme.ΓSpecIso (.of R)).inv.hom r := by
          change (iso.inv.app ⊤ ≫ iso.hom.app ⊤).hom _ = _
          rw [← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id]; rfl
        change (Scheme.ΓSpecIso (.of R)).hom.hom ((iso.hom.app ⊤).hom ((iso.inv.app ⊤).hom
            ((Scheme.ΓSpecIso (.of R)).inv.hom r : Γ(𝟙_ (Spec (.of R)).Modules, ⊤)))) = r
        rw [h1]; exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).inv_hom_id r
      map_add' x y := by
        have h1 : ((iso.hom.app ⊤).hom (x + y) : Γ(Spec (.of R), ⊤)) =
            ((iso.hom.app ⊤).hom x : Γ(Spec (.of R), ⊤)) + ((iso.hom.app ⊤).hom y : Γ(Spec (.of R), ⊤)) :=
          map_add (iso.hom.app ⊤).hom x y
        change (Scheme.ΓSpecIso (.of R)).hom.hom ((iso.hom.app ⊤).hom (x + y) : Γ(Spec (.of R), ⊤)) = _
        rw [h1]; exact map_add (Scheme.ΓSpecIso (.of R)).hom.hom _ _
      map_smul' r s := by
        simp only [RingHom.id_apply]
        have h1 : (iso.hom.app ⊤).hom (baseRingToGlobalSections R (Spec (.of R)) r • s) =
            baseRingToGlobalSections R (Spec (.of R)) r • (iso.hom.app ⊤).hom s :=
          iso.hom.app_smul (baseRingToGlobalSections R (Spec (.of R)) r) s
        have h2 : baseRingToGlobalSections R (Spec (.of R)) r = (Scheme.ΓSpecIso (.of R)).inv.hom r := by
          rw [Scheme.Modules.baseRingToGlobalSections_apply]
          change ((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R) ↘ Spec (.of R)).appTop).hom r = _
          rw [show (Spec (.of R) ↘ Spec (.of R)) = 𝟙 _ by simp [specOverSpec_over], Scheme.Hom.id_appTop,
            Category.comp_id]
        change (Scheme.ΓSpecIso (.of R)).hom.hom ((iso.hom.app ⊤).hom
          (baseRingToGlobalSections R (Spec (.of R)) r • s) : Γ(Spec (.of R), ⊤)) = _
        rw [h1, h2]
        let a : Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).inv.hom r
        let b : Γ(Spec (.of R), ⊤) := (iso.hom.app ⊤).hom s
        have h3 : ((a • (b : Γ(𝟙_ (Spec (.of R)).Modules, ⊤)) : Γ(𝟙_ (Spec (.of R)).Modules, ⊤)) :
            Γ(Spec (.of R), ⊤)) = a * b := rfl
        change (Scheme.ΓSpecIso (.of R)).hom.hom (((a • (b : Γ(𝟙_ (Spec (.of R)).Modules, ⊤)) :
          Γ(𝟙_ (Spec (.of R)).Modules, ⊤)) : Γ(Spec (.of R), ⊤))) = _
        rw [h3, map_mul]
        exact congrArg (· * _) (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).inv_hom_id r) }

lemma specUnitTopEquiv_eq {R : Type u} [CommRing R] (M : (Spec (.of R)).Modules)
    (iso : M ≅ 𝟙_ (Spec (.of R)).Modules) (s : Γ(M, ⊤)) :
    (iso.hom.app ⊤).hom s =
      (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (X := Spec (.of R)) ⊤)).hom
        ((Scheme.ΓSpecIso (.of R)).inv.hom (specUnitTopEquiv M iso s)) := by
  simp only [Scheme.Modules.sectionsFunctor_ε]
  dsimp only [specUnitTopEquiv, LinearEquiv.coe_mk]
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).hom_inv_id
    ((iso.hom.app ⊤).hom s : Γ(Spec (.of R), ⊤))).symm

lemma pullbackObjUnitIso_hom_app_pullbackSectionsLE {A B : Scheme.{u}} (g : A ⟶ B)
    (U : B.Opens) (hle : ⊤ ≤ g ⁻¹ᵁ U) (s : Γ(B, U)) :
    ((pullbackObjUnitIso g).hom.app ⊤).hom
      (g.pullbackSectionsLE (𝟙_ B.Modules) U ⊤ hle (s : Γ(𝟙_ B.Modules, U))) =
      ((g.appLE U ⊤ hle).hom s : Γ(𝟙_ A.Modules, ⊤)) := by
  let s' : Γ(𝟙_ B.Modules, U) := s
  change ((pullbackObjUnitIso g).hom.app ⊤).hom (g.pullbackSectionsLE (𝟙_ B.Modules) U ⊤ hle s') = _
  rw [Scheme.Hom.pullbackSectionsLE_apply]
  have hnat := Scheme.Modules.Hom.naturality_apply (pullbackObjUnitIso g).hom (homOfLE hle)
    (g.pullbackSections (𝟙_ B.Modules) U s')
  have hε := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε (g := g) (U := U) s
  rw [Scheme.Modules.sectionsFunctor_ε, Scheme.Modules.sectionsFunctor_ε] at hε
  change ((pullbackObjUnitIso g).hom.app (g ⁻¹ᵁ U)).hom (g.pullbackSections (𝟙_ B.Modules) U s') =
    ((g.app U).hom s : Γ(𝟙_ A.Modules, g ⁻¹ᵁ U)) at hε
  change ((pullbackObjUnitIso g).hom.app ⊤).hom _ = _
  rw [hnat, hε]; rfl

def extendScalarsKerEquiv {R S' : Type u} [CommRing R] [CommRing S'] [Algebra R S']
    (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    LinearMap.ker ((((ModuleCat.extendScalars (algebraMap R S')).mapHomologicalComplex _).obj P).d 0 1).hom ≃ₗ[S']
      LinearMap.ker ((P.d 0 1).hom.baseChange S') := by
  let e0 := (ModuleCat.extendScalarsAlgebraMapIso (S := S') (P.X 0)).toLinearEquiv
  let e1 := (ModuleCat.extendScalarsAlgebraMapIso (S := S') (P.X 1)).toLinearEquiv
  have hcomm (x) : e1 (((((ModuleCat.extendScalars (algebraMap R S')).mapHomologicalComplex _).obj P).d 0 1).hom x) =
      (P.d 0 1).hom.baseChange S' (e0 x) :=
    ConcreteCategory.congr_hom (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (S := S') (P.d 0 1)) x
  refine LinearEquiv.ofBijective (LinearMap.codRestrict _ (e0.toLinearMap.comp (LinearMap.ker _).subtype)
    fun ⟨x, hx⟩ ↦ by simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Submodule.coe_subtype, ← hcomm]; rw [hx, map_zero]) ⟨fun a b h ↦ Subtype.ext (e0.injective
      (congrArg Subtype.val h)), fun ⟨y, hy⟩ ↦ ⟨⟨e0.symm y, by
        apply e1.injective; rw [hcomm, e0.apply_symm_apply, hy, map_zero]⟩,
      Subtype.ext (e0.apply_symm_apply y)⟩⟩

def fieldKernelBaseChangeEquiv {L R' : Type u} [Field L] [CommRing R'] [Algebra L R']
    {V₀ V₁ : Type u} [AddCommGroup V₀] [Module L V₀] [AddCommGroup V₁] [Module L V₁]
    (d₀ : V₀ →ₗ[L] V₁) :
    R' ⊗[L] LinearMap.ker d₀ ≃ₗ[R'] LinearMap.ker (d₀.baseChange R') := by
  let hσ_ex : ∃ σ : LinearMap.range d₀ →ₗ[L] V₀, d₀.rangeRestrict.comp σ = LinearMap.id :=
    Module.projective_lifting_property d₀.rangeRestrict LinearMap.id fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  let σ := hσ_ex.choose; have hσ := hσ_ex.choose_spec
  let hπ_ex := LinearMap.exists_leftInverse_of_injective (LinearMap.range d₀).subtype (Submodule.ker_subtype _)
  let π := hπ_ex.choose; have hπ := hπ_ex.choose_spec
  let ret0 : V₀ →ₗ[L] LinearMap.ker d₀ :=
    { toFun x := ⟨x - σ (d₀.rangeRestrict x), by
        simp only [LinearMap.mem_ker, map_sub]
        have h1 : d₀ (σ (d₀.rangeRestrict x)) = (d₀.rangeRestrict (σ (d₀.rangeRestrict x)) : V₁) := rfl
        have h2 := LinearMap.congr_fun hσ (d₀.rangeRestrict x)
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
        rw [h1, h2]; exact sub_self (d₀ x)⟩
      map_add' x y := Subtype.ext (by simp [sub_add_sub_comm])
      map_smul' r x := Subtype.ext (by simp [smul_sub]) }
  have hret0 : ret0.comp (LinearMap.ker d₀).subtype = LinearMap.id := by
    ext ⟨x, hx⟩; have hx' : d₀.rangeRestrict x = 0 := Subtype.ext (LinearMap.mem_ker.mp hx); simp [ret0, hx']
  let incl := (LinearMap.ker d₀).subtype.baseChange R'; let retr := ret0.baseChange R'
  have hretr : retr.comp incl = LinearMap.id := by rw [← LinearMap.baseChange_comp, hret0, LinearMap.baseChange_id]
  refine LinearEquiv.ofBijective (LinearMap.codRestrict _ incl fun y ↦ by
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      show d₀.comp (LinearMap.ker d₀).subtype = 0 from by ext ⟨_, hx⟩; exact hx,
      LinearMap.baseChange_zero, LinearMap.zero_apply])
    ⟨fun a b h ↦ (LinearMap.congr_fun hretr a).symm.trans
        ((congrArg retr (congrArg Subtype.val h)).trans (LinearMap.congr_fun hretr b)),
     fun ⟨y, hy⟩ ↦ ?_⟩
  have hy_range : (d₀.rangeRestrict.baseChange R') y = 0 := by
    have h1 : (π.comp d₀).baseChange R' y = 0 := by
      rw [LinearMap.baseChange_comp, LinearMap.comp_apply, LinearMap.mem_ker.mp hy, map_zero]
    rwa [show π.comp d₀ = π.comp ((LinearMap.range d₀).subtype.comp d₀.rangeRestrict) from rfl,
      ← LinearMap.comp_assoc, hπ, LinearMap.id_comp] at h1
  have hid : incl.comp retr + (σ.comp d₀.rangeRestrict).baseChange R' = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_add]
    have hsum : (LinearMap.ker d₀).subtype.comp ret0 + σ.comp d₀.rangeRestrict = LinearMap.id := by
      ext x; change (x - σ (d₀.rangeRestrict x)) + σ (d₀.rangeRestrict x) = x; exact sub_add_cancel _ _
    rw [hsum, LinearMap.baseChange_id]
  refine ⟨retr y, Subtype.ext ?_⟩
  have hy_id := LinearMap.congr_fun hid y
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.baseChange_comp,
    LinearMap.comp_apply, hy_range, map_zero, add_zero, LinearMap.id_apply] at hy_id
  exact hy_id

lemma seesaw_closed_fiber_iso {L R : Type u} [Field L] [IsAlgClosed L]
    [CommRing R] [Algebra L R] [Algebra.FiniteType L R]
    {S : Scheme.{u}} [S.Over (Spec (.of L))] (B : AbelianVariety L)
    (N : InvertibleSheaf (pullback (S ↘ Spec (.of L)) B.toOver.hom))
    (hfib : ∀ (s : Spec (.of L) ⟶ S) (hs : s ≫ (S ↘ Spec (.of L)) = 𝟙 _), Nonempty ((Scheme.Modules.pullback
      (pullback.lift (B.toOver.hom ≫ s) (𝟙 B.toScheme) (by simp [Category.assoc, hs]))).obj N.obj ≅ 𝟙_ B.toScheme.Modules))
    (fromV : Spec (.of R) ⟶ S)
    (hfV' : fromV ≫ (S ↘ Spec (.of L)) = Spec.map (CommRingCat.ofHom (algebraMap L R)))
    (p : PrimeSpectrum R) (hp : p.asIdeal.IsMaximal) :
    let fV := fromV ≫ (S ↘ Spec (.of L))
    let X_V := pullback fV B.toOver.hom
    let gV : X_V ⟶ pullback (S ↘ Spec (.of L)) B.toOver.hom :=
      pullback.lift (pullback.fst fV B.toOver.hom ≫ fromV) (pullback.snd fV B.toOver.hom)
        (by rw [Category.assoc]; exact pullback.condition)
    let M_V : InvertibleSheaf X_V := (InvertibleSheaf.pullback gV).obj N
    let κ := p.asIdeal.ResidueField
    let πp := Spec.map (CommRingCat.ofHom (algebraMap R κ))
    let Xp := pullback (pullback.fst fV B.toOver.hom) πp
    let _ : Xp.Over (Spec (.of κ)) := ⟨pullback.snd _ _⟩
    ∃ (gL : B.toScheme ⟶ Xp), IsIso gL ∧
      Module.finrank κ (Cohomology ((Scheme.Modules.pullback (pullback.fst (pullback.fst fV B.toOver.hom) πp)).obj M_V.obj) 0) = 1 ∧
      Nonempty ((Scheme.Modules.pullback (pullback.fst (pullback.fst fV B.toOver.hom) πp)).obj M_V.obj ≅ 𝟙_ Xp.Modules) := by
  intro fV X_V gV M_V κ πp Xp _
  obtain ⟨e, he⟩ := residueField_ringEquiv_of_isMaximal_of_isAlgClosed (L := L) p
  let _ : Algebra κ L := e.toRingHom.toAlgebra
  let _ : B.toScheme.Over (Spec (.of L)) := ⟨B.toOver.hom⟩
  let φp : Spec (.of L) ⟶ Spec (.of κ) := Spec.map (CommRingCat.ofHom (algebraMap κ L))
  let sm : Spec (.of L) ⟶ S := φp ≫ πp ≫ fromV
  have hφ_fV : (φp ≫ πp) ≫ fV = 𝟙 (Spec (.of L)) := by
    dsimp only [fV]
    rw [Category.assoc, hfV', ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, ← RingHom.comp_assoc]
    have hcomp : ((algebraMap κ L).comp (algebraMap R κ)).comp (algebraMap L R) = RingHom.id L := he
    rw [hcomp, CommRingCat.ofHom_id, Spec.map_id]
  have hsm : sm ≫ (S ↘ Spec (.of L)) = 𝟙 _ := by
    rw [← Category.assoc] at hφ_fV
    simpa [sm, fV, Category.assoc] using hφ_fV
  let g₀ : B.toScheme ⟶ X_V := pullback.lift (B.toOver.hom ≫ φp ≫ πp) (𝟙 B.toScheme)
    (by rw [Category.assoc, hφ_fV, Category.comp_id, Category.id_comp])
  have sq_top : IsPullback (g₀ ≫ pullback.snd fV B.toOver.hom) B.toOver.hom B.toOver.hom ((φp ≫ πp) ≫ fV) := by
    dsimp only [g₀]; rw [pullback.lift_snd, hφ_fV]
    exact IsPullback.of_horiz_isIso (⟨by simp⟩ : CommSq (𝟙 B.toScheme) B.toOver.hom B.toOver.hom (𝟙 (Spec (.of L))))
  have hBX : IsPullback g₀ B.toOver.hom (pullback.fst fV B.toOver.hom) (φp ≫ πp) :=
    IsPullback.of_right sq_top (pullback.lift_fst (B.toOver.hom ≫ φp ≫ πp) (𝟙 B.toScheme) _)
      (IsPullback.of_hasPullback fV B.toOver.hom).flip
  let gL : B.toScheme ⟶ Xp := pullback.lift g₀ (B.toOver.hom ≫ φp)
    (pullback.lift_fst (B.toOver.hom ≫ φp ≫ πp) (𝟙 B.toScheme) _)
  have hBX' : IsPullback (gL ≫ pullback.fst (pullback.fst fV B.toOver.hom) πp) B.toOver.hom
      (pullback.fst fV B.toOver.hom) (φp ≫ πp) := by
    have hgfst : gL ≫ pullback.fst (pullback.fst fV B.toOver.hom) πp = g₀ := pullback.lift_fst _ _ _
    rw [hgfst]; exact hBX
  have hgL_sq : IsPullback gL B.toOver.hom (Xp ↘ Spec (.of κ)) φp :=
    IsPullback.of_right hBX' (pullback.lift_snd g₀ (B.toOver.hom ≫ φp) _)
      (IsPullback.of_hasPullback (pullback.fst fV B.toOver.hom) πp)
  have h_id1 : e.symm.toRingHom.comp (algebraMap κ L) = RingHom.id κ := RingHom.ext fun x ↦ e.symm_apply_apply x
  have h_id2 : (algebraMap κ L).comp e.symm.toRingHom = RingHom.id L := RingHom.ext fun x ↦ e.apply_symm_apply x
  have _ : IsIso φp := ⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom),
    by dsimp only [φp]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h_id2, CommRingCat.ofHom_id, Spec.map_id],
    by dsimp only [φp]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h_id1, CommRingCat.ofHom_id, Spec.map_id]⟩
  have _ : IsIso gL := MorphismProperty.of_isPullback hgL_sq.flip inferInstance
  let π_p := pullback.fst (pullback.fst fV B.toOver.hom) πp
  have hg_eq : (gL ≫ π_p) ≫ gV = pullback.lift (B.toOver.hom ≫ sm) (𝟙 B.toScheme) (by simp [Category.assoc, hsm]) := by
    refine pullback.hom_ext ?_ ?_
    · have h1 : gL ≫ π_p = g₀ := pullback.lift_fst _ _ _
      have hfst : gV ≫ pullback.fst (S ↘ Spec (.of L)) B.toOver.hom = pullback.fst fV B.toOver.hom ≫ fromV :=
        pullback.lift_fst _ _ _
      rw [Category.assoc, hfst, ← Category.assoc, h1]
      change (g₀ ≫ pullback.fst fV B.toOver.hom) ≫ fromV = _
      rw [pullback.lift_fst, pullback.lift_fst]; simp [sm, Category.assoc]
    · have h1 : gL ≫ π_p = g₀ := pullback.lift_fst _ _ _
      rw [Category.assoc, pullback.lift_snd, h1, pullback.lift_snd, pullback.lift_snd]
  obtain ⟨efib⟩ := hfib sm hsm
  let iso_B : (Scheme.Modules.pullback gL).obj ((Scheme.Modules.pullback π_p).obj M_V.obj) ≅
      𝟙_ B.toScheme.Modules :=
    ((Scheme.Modules.pullbackComp gL π_p).app M_V.obj) ≪≫
      ((Scheme.Modules.pullbackComp (gL ≫ π_p) gV).app N.obj) ≪≫
      ((Scheme.Modules.pullbackCongr hg_eq).app N.obj) ≪≫ efib
  let gLi := inv gL
  let iso_Xp : (Scheme.Modules.pullback π_p).obj M_V.obj ≅ 𝟙_ Xp.Modules :=
    ((Scheme.Modules.pullbackId Xp).symm.app ((Scheme.Modules.pullback π_p).obj M_V.obj)) ≪≫
      ((Scheme.Modules.pullbackCongr (by simp [gLi] : gLi ≫ gL = 𝟙 Xp)).symm.app
        ((Scheme.Modules.pullback π_p).obj M_V.obj)) ≪≫
      ((Scheme.Modules.pullbackComp gLi gL).symm.app ((Scheme.Modules.pullback π_p).obj M_V.obj)) ≪≫
      ((Scheme.Modules.pullback gLi).mapIso iso_B) ≪≫ pullbackObjUnitIso gLi
  have _ : IsProper (B.toScheme ↘ Spec (.of L)) := B.isProper
  have _ : GeometricallyIntegral (B.toScheme ↘ Spec (.of L)) := B.geometricallyIntegral
  have hfin_B : Module.finrank L (Cohomology (𝟙_ B.toScheme.Modules) 0) = 1 := by
    have h1 := finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral L (X := B.toScheme)
    let uIso := TauCeti.SheafOfModules.freePUnitIsoUnit B.toScheme.ringCatSheaf
    let etriv : (InvertibleSheaf.trivial B.toScheme).obj ≅ 𝟙_ B.toScheme.Modules :=
      (eqToIso (InvertibleSheaf.trivial_obj B.toScheme)).trans uIso
    rw [(cohomologyBaseLinearEquivOfIso L etriv 0).finrank_eq] at h1; exact h1
  have hfin_Xp : Module.finrank L (Cohomology ((Scheme.Modules.pullback gL).obj
      ((Scheme.Modules.pullback π_p).obj M_V.obj)) 0) = 1 := by
    let hiso := (Scheme.Modules.pullback gL).mapIso iso_Xp ≪≫ pullbackObjUnitIso gL
    rw [(cohomologyBaseLinearEquivOfIso L hiso 0).finrank_eq]; exact hfin_B
  have _ : CompactSpace Xp := QuasiCompact.compactSpace_of_compactSpace (Xp ↘ Spec (.of κ))
  have _ : QuasiSeparatedSpace Xp := quasiSeparatedSpace_of_quasiSeparated (Xp ↘ Spec (.of κ))
  have hgL_sq' : IsPullback gL (B.toScheme ↘ Spec (.of L)) (Xp ↘ Spec (.of κ))
      (Spec.map (CommRingCat.ofHom (algebraMap κ L))) := hgL_sq
  have hfin_κ : Module.finrank κ (Cohomology ((Scheme.Modules.pullback π_p).obj M_V.obj) 0) = 1 := by
    rw [← finrank_cohomology_zero_pullback_eq_of_isPullback hgL_sq' ((Scheme.Modules.pullback π_p).obj M_V.obj)]
    exact hfin_Xp
  exact ⟨gL, inferInstance, hfin_κ, ⟨iso_Xp⟩⟩

end Lib.HilbertModularForms.Geometry.Crystalline
