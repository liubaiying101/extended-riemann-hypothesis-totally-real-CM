module

public import Lib.HilbertModularForms.Geometry.Crystalline.DeRhamPullbackBicomplex
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Lib.HilbertModularForms.Geometry.Crystalline.DeRhamAffineFormsIso
import Lib.HilbertModularForms.Geometry.Crystalline.DeRhamCechIso
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Homology.TotalComplex.UpNat
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.Topology.Sheaves.Leray.Basic

/-!
# Cover Refinement Invariance and Canonical `deRhamPullbackHom`

Proves that any affine cover refinement `τ : Fin M → Fin N` induces an isomorphism on
`DeRhamCohomology` (using the landed `cechDeRhamBicomplexIso` and `isIso_affineDeRhamToForms`),
constructs common affine refinements on separated schemes, and defines canonical `deRhamPullbackHom`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

private noncomputable def affineDeRhamToFormsNatTrans (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (q : ℕ) :
    affineDeRhamPresheaf R X ⋙
        HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) q ⟶
      (Scheme.Modules.sectionsBasePresheafFunctor R).obj
        (TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q) where
  app V := affineDeRhamToForms R X q V.unop
  naturality _ _ f := by
    have h := affineDeRhamToForms_naturality R X q f.unop.le
    rwa [Subsingleton.elim (homOfLE f.unop.le).op f] at h

private lemma isIso_cechComplexFunctor_map_affineDeRhamToForms (R : Type u) [CommRing R]
    (X : Scheme.{u}) [X.Over (Spec (.of R))] {N : ℕ} (U : Fin N → X.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U)) (q : ℕ) :
    IsIso ((CategoryTheory.cechComplexFunctor
        (fun i : ULift.{u} (Fin N) ↦ U i.down)).map
      (affineDeRhamToFormsNatTrans R X q)) := by
  let U' : ULift.{u} (Fin N) → X.Opens := fun i ↦ U i.down
  have hterm : ∀ (p : ℕ) (a : Fin (p + 1) → ULift.{u} (Fin N)),
      IsIso ((affineDeRhamToFormsNatTrans R X q).app
        (Opposite.op (∏ᶜ fun j ↦ U' (a j)))) := by
    intro p a
    have haff : IsAffineOpen (∏ᶜ fun j ↦ U' (a j)) := by
      classical
      rw [CompleteLattice.finite_product_eq_finset_image_inf U' a, Finset.inf_image]
      have himg : (Finset.univ.image (fun j ↦ (a j).down)).Nonempty :=
        ⟨(a 0).down, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
      simpa [Finset.inf_image, Function.comp_def, U'] using hU _ himg
    exact isIso_affineDeRhamToForms R X q haff
  have hcomp (p : ℕ) : IsIso (((CategoryTheory.cechComplexFunctor U').map
      (affineDeRhamToFormsNatTrans R X q)).f p) := by
    rw [TauCeti.CategoryTheory.cechComplexFunctor_map_f]
    exact (Limits.Pi.mapIso fun a ↦ @asIso _ _ _ _ _ (hterm p a)).isIso_hom
  exact HomologicalComplex.Hom.isIso_of_components _

private lemma quasiIso_cechComplexMap_differentialForms (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] {N M : ℕ} (U : Fin N → X.Opens) (W : Fin M → X.Opens)
    (τ : Fin M → Fin N) (hτ : ∀ j, W j ≤ U (τ j))
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hW : ∀ s : Finset (Fin M), s.Nonempty → IsAffineOpen (s.inf W))
    (hUcov : ⨆ i, U i = ⊤) (hWcov : ⨆ j, W j = ⊤) (q : ℕ) :
    QuasiIso (TauCeti.CategoryTheory.cechComplexMap
      ((Scheme.Modules.sectionsBasePresheafFunctor R).obj
        (TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q))
      (⟨fun j ↦ ⟨τ j.down⟩, fun j ↦ homOfLE (hτ j.down)⟩ :
        FormalCoproduct.mk _ (fun j : ULift.{u} (Fin M) ↦ W j.down) ⟶
          FormalCoproduct.mk _ (fun i : ULift.{u} (Fin N) ↦ U i.down))) := by
  let U' : ULift.{u} (Fin N) → X.Opens := fun i ↦ U i.down
  let W' : ULift.{u} (Fin M) → X.Opens := fun j ↦ W j.down
  let φ : FormalCoproduct.mk _ W' ⟶ FormalCoproduct.mk _ U' :=
    ⟨fun j ↦ ⟨τ j.down⟩, fun j ↦ homOfLE (hτ j.down)⟩
  let Mq := TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q
  let Q := (Scheme.Modules.sectionsBasePresheafFunctor R).obj Mq
  let G := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  have : Mq.IsQuasicoherent := isQuasicoherent_differentialForms R X q
  have hU' : ∀ s : Finset (ULift.{u} (Fin N)), s.Nonempty → IsAffineOpen (s.inf U') := fun s hs ↦ by
    classical
    simpa [Finset.inf_image, Function.comp_def, U'] using hU (s.image ULift.down) (hs.image _)
  have hW' : ∀ s : Finset (ULift.{u} (Fin M)), s.Nonempty → IsAffineOpen (s.inf W') := fun s hs ↦ by
    classical
    simpa [Finset.inf_image, Function.comp_def, W'] using hW (s.image ULift.down) (hs.image _)
  have hUcov' : ⨆ i : ULift.{u} (Fin N), U' i = ⊤ :=
    le_antisymm le_top (hUcov ▸ iSup_le fun i ↦ le_iSup U' ⟨i⟩)
  have hWcov' : ⨆ j : ULift.{u} (Fin M), W' j = ⊤ :=
    le_antisymm le_top (hWcov ▸ iSup_le fun j ↦ le_iSup W' ⟨j⟩)
  rw [quasiIso_iff]
  intro p
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hG_sheaf : IsIso (HomologicalComplex.homologyMap
      (TauCeti.CategoryTheory.cechComplexMap Mq.presheaf φ) p) := by
    let isoU := TauCeti.Topology.homologyCechComplexIsoH U' hUcov'
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj Mq)
      (fun s hs k ↦ AlgebraicGeometry.Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen
        Mq (hU' s hs) k) p
    let isoW := TauCeti.Topology.homologyCechComplexIsoH W' hWcov'
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj Mq)
      (fun s hs k ↦ AlgebraicGeometry.Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen
        Mq (hW' s hs) k) p
    have hle := TauCeti.Topology.homologyMap_cechComplexMap_comp_homologyCechComplexIsoH_hom
      W' hWcov' U' hUcov' ((SheafOfModules.toSheaf X.ringCatSheaf).obj Mq)
      (fun s hs k ↦ AlgebraicGeometry.Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen
        Mq (hW' s hs) k)
      (fun s hs k ↦ AlgebraicGeometry.Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen
        Mq (hU' s hs) k)
      φ p
    have heq : HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechComplexMap Mq.presheaf φ) p =
        isoU.hom ≫ isoW.inv :=
      (Iso.eq_comp_inv isoW).2 hle
    rw [heq]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ isoU.isIso_hom isoW.isIso_inv
  have e := Scheme.Modules.sectionsBasePresheafCompForget₂Iso R Mq
  have hnat := congrArg (HomologicalComplex.homologyMap · p)
    (TauCeti.CategoryTheory.cechComplexMap_naturality (Q ⋙ G) e.hom φ)
  simp only [HomologicalComplex.homologyMap_comp] at hnat
  have hG_Q : IsIso (HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechComplexMap (Q ⋙ G) φ) p) := by
    let eW := HomologicalComplex.homologyMapIso
      ((CategoryTheory.cechComplexFunctor W').mapIso e) p
    let eU := HomologicalComplex.homologyMapIso
      ((CategoryTheory.cechComplexFunctor U').mapIso e) p
    have heq : HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechComplexMap (Q ⋙ G) φ) p =
        eU.hom ≫ HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechComplexMap Mq.presheaf φ) p ≫
          eW.inv :=
      (Iso.eq_comp_inv eW).2 hnat.symm
    rw [heq]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ eU.isIso_hom
      (@IsIso.comp_isIso _ _ _ _ _ _ _ hG_sheaf eW.isIso_inv)
  have hcomm := TauCeti.CategoryTheory.cechComplexFunctorMapHomologyIso_hom_comp_homologyMap_cechComplexMap
    W' G Q φ p
  have hGmap : IsIso (G.map (HomologicalComplex.homologyMap
      (TauCeti.CategoryTheory.cechComplexMap Q φ) p)) := by
    let cU := TauCeti.CategoryTheory.cechComplexFunctorMapHomologyIso U' G Q p
    let cW := TauCeti.CategoryTheory.cechComplexFunctorMapHomologyIso W' G Q p
    have heq : G.map (HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechComplexMap Q φ) p) =
        cU.hom ≫ HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechComplexMap (Q ⋙ G) φ) p ≫
          cW.inv :=
      (Iso.eq_comp_inv cW).2 hcomm
    rw [heq]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ cU.isIso_hom
      (@IsIso.comp_isIso _ _ _ _ _ _ _ hG_Q cW.isIso_inv)
  have hbij : Function.Bijective
      (HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechComplexMap Q φ) p).hom :=
    (ConcreteCategory.isIso_iff_bijective
      (G.map (HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechComplexMap Q φ) p))).mp hGmap
  exact (ConcreteCategory.isIso_iff_bijective _).mpr hbij

/-- Refinement invariance: any affine cover refinement `W ≤ U ∘ τ` induces a bijection on
`DeRhamCohomology` in every degree `k`. -/
theorem bijective_deRhamPullback_refinement (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] {N M : ℕ} (U : Fin N → X.Opens) (W : Fin M → X.Opens)
    (τ : Fin M → Fin N) (hτ : ∀ j, W j ≤ U (τ j))
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hW : ∀ s : Finset (Fin M), s.Nonempty → IsAffineOpen (s.inf W))
    (hUcov : ⨆ i, U i = ⊤) (hWcov : ⨆ j, W j = ⊤) (k : ℕ) :
    Function.Bijective (deRhamPullback R (𝟙 X) U W τ (by simpa using hτ) k) := by
  let : Limits.HasProducts.{u} (CochainComplex (ModuleCat.{u} R) ℕ) := {}
  have hτ' : ∀ j, W j ≤ (𝟙 X) ⁻¹ᵁ U (τ j) := by simpa using hτ
  have htot : QuasiIso (HomologicalComplex₂.total.map
      (cechDeRhamBicomplexPullback R (𝟙 X) U W τ hτ') (ComplexShape.up ℕ)) := by
    refine HomologicalComplex₂.quasiIso_total_map_of_rows_up _ fun q ↦ ?_
    set evalQ := HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) q
    set F := evalQ.mapHomologicalComplex (ComplexShape.up ℕ)
    set P := affineDeRhamPresheaf R X
    let U' : ULift.{u} (Fin N) → X.Opens := fun i ↦ U i.down
    let W' : ULift.{u} (Fin M) → X.Opens := fun j ↦ W j.down
    let φ : FormalCoproduct.mk _ W' ⟶ FormalCoproduct.mk _ U' :=
      ⟨fun j ↦ ⟨τ j.down⟩, fun j ↦ homOfLE (hτ' j.down)⟩
    have hpb := congrArg F.map (cechDeRhamBicomplexIso_pullback R X U W τ hτ')
    simp only [Functor.map_comp] at hpb
    have h1 : F.map (cechDeRhamBicomplexPullback R (𝟙 X) U W τ hτ') ≫
          F.map (cechDeRhamBicomplexIso R X W).hom ≫ (evalStrictMonoIso W' P q).hom =
        F.map (cechDeRhamBicomplexIso R X U).hom ≫ (evalStrictMonoIso U' P q).hom ≫
          (TauCeti.CategoryTheory.fromStrictMonoCechComplex U').app (P ⋙ evalQ) ≫
          TauCeti.CategoryTheory.cechComplexMap (P ⋙ evalQ) φ ≫
          (TauCeti.CategoryTheory.toStrictMonoCechComplex W').app (P ⋙ evalQ) := by
      have hfrom := evalStrictMonoIso_from U' P q
      have hto := evalStrictMonoIso_to W' P q
      have hmap := TauCeti.CategoryTheory.cechComplexFunctorMapIso_hom_app_comp_cechComplexMap
        W' evalQ P φ
      calc F.map (cechDeRhamBicomplexPullback R (𝟙 X) U W τ hτ') ≫
            F.map (cechDeRhamBicomplexIso R X W).hom ≫ (evalStrictMonoIso W' P q).hom
          = (F.map (cechDeRhamBicomplexPullback R (𝟙 X) U W τ hτ') ≫
              F.map (cechDeRhamBicomplexIso R X W).hom) ≫ (evalStrictMonoIso W' P q).hom :=
            (Category.assoc _ _ _).symm
        _ = (F.map (cechDeRhamBicomplexIso R X U).hom ≫
              F.map ((TauCeti.CategoryTheory.fromStrictMonoCechComplex U').app P) ≫
              F.map (TauCeti.CategoryTheory.cechComplexMap P φ) ≫
              F.map ((TauCeti.CategoryTheory.toStrictMonoCechComplex W').app P)) ≫
              (evalStrictMonoIso W' P q).hom := by rw [hpb]
        _ = F.map (cechDeRhamBicomplexIso R X U).hom ≫
              F.map ((TauCeti.CategoryTheory.fromStrictMonoCechComplex U').app P) ≫
              F.map (TauCeti.CategoryTheory.cechComplexMap P φ) ≫
              (F.map ((TauCeti.CategoryTheory.toStrictMonoCechComplex W').app P) ≫
                (evalStrictMonoIso W' P q).hom) := by simp only [Category.assoc]
        _ = F.map (cechDeRhamBicomplexIso R X U).hom ≫
              F.map ((TauCeti.CategoryTheory.fromStrictMonoCechComplex U').app P) ≫
              (F.map (TauCeti.CategoryTheory.cechComplexMap P φ) ≫
                (TauCeti.CategoryTheory.cechComplexFunctorMapIso W' evalQ).hom.app P) ≫
              (TauCeti.CategoryTheory.toStrictMonoCechComplex W').app (P ⋙ evalQ) := by
            rw [← hto]; rfl
        _ = F.map (cechDeRhamBicomplexIso R X U).hom ≫
              (F.map ((TauCeti.CategoryTheory.fromStrictMonoCechComplex U').app P) ≫
                (TauCeti.CategoryTheory.cechComplexFunctorMapIso U' evalQ).hom.app P) ≫
              TauCeti.CategoryTheory.cechComplexMap (P ⋙ evalQ) φ ≫
              (TauCeti.CategoryTheory.toStrictMonoCechComplex W').app (P ⋙ evalQ) := by
            rw [hmap]; simp only [Category.assoc]
        _ = F.map (cechDeRhamBicomplexIso R X U).hom ≫ (evalStrictMonoIso U' P q).hom ≫
              (TauCeti.CategoryTheory.fromStrictMonoCechComplex U').app (P ⋙ evalQ) ≫
              TauCeti.CategoryTheory.cechComplexMap (P ⋙ evalQ) φ ≫
              (TauCeti.CategoryTheory.toStrictMonoCechComplex W').app (P ⋙ evalQ) := by
            rw [hfrom]; rfl
    have hq_map : QuasiIso (TauCeti.CategoryTheory.cechComplexMap (P ⋙ evalQ) φ) := by
      let α := affineDeRhamToFormsNatTrans R X q
      have hnat := TauCeti.CategoryTheory.cechComplexMap_naturality (P ⋙ evalQ) α φ
      have hUiso := isIso_cechComplexFunctor_map_affineDeRhamToForms R X U hU q
      have hWiso := isIso_cechComplexFunctor_map_affineDeRhamToForms R X W hW q
      have hQiso := quasiIso_cechComplexMap_differentialForms R X U W τ hτ hU hW hUcov hWcov q
      have hcomp : QuasiIso (TauCeti.CategoryTheory.cechComplexMap (P ⋙ evalQ) φ ≫
          (CategoryTheory.cechComplexFunctor W').map α) := by
        rw [← hnat]
        infer_instance
      exact (quasiIso_iff_comp_right _ ((CategoryTheory.cechComplexFunctor W').map α)).1
        hcomp
    have hRHS : QuasiIso (F.map (cechDeRhamBicomplexIso R X U).hom ≫ (evalStrictMonoIso U' P q).hom ≫
        (TauCeti.CategoryTheory.fromStrictMonoCechComplex U').app (P ⋙ evalQ) ≫
        TauCeti.CategoryTheory.cechComplexMap (P ⋙ evalQ) φ ≫
        (TauCeti.CategoryTheory.toStrictMonoCechComplex W').app (P ⋙ evalQ)) := by
      have := hq_map
      infer_instance
    rw [← h1] at hRHS
    have hmid : QuasiIso (F.map (cechDeRhamBicomplexPullback R (𝟙 X) U W τ hτ') ≫
        (F.map (cechDeRhamBicomplexIso R X W).hom ≫ (evalStrictMonoIso W' P q).hom)) := by
      simpa only [Category.assoc] using hRHS
    exact (quasiIso_iff_comp_right _
      (F.map (cechDeRhamBicomplexIso R X W).hom ≫ (evalStrictMonoIso W' P q).hom)).1 hmid
  have hiso : IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) k).map
      (HomologicalComplex₂.total.map (cechDeRhamBicomplexPullback R (𝟙 X) U W τ hτ')
        (ComplexShape.up ℕ))) := by
    rw [HomologicalComplex.homologyFunctor_map]
    exact (quasiIsoAt_iff_isIso_homologyMap _ k).1 (htot.quasiIsoAt k)
  exact (ConcreteCategory.isIso_iff_bijective _).mp hiso

/-- On separated schemes over `Spec R`, any affine covers `U` of `Y` and `V` of `X` admit a finite
common affine refinement `W` of `f⁻¹ U` and `V`. -/
theorem exists_common_affine_refinement (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    [IsSeparated (X ↘ Spec (.of R))] [IsSeparated (Y ↘ Spec (.of R))]
    {N M : ℕ} (U : Fin N → Y.Opens) (V : Fin M → X.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset (Fin M), s.Nonempty → IsAffineOpen (s.inf V))
    (hUcov : ⨆ i, U i = ⊤) (hVcov : ⨆ j, V j = ⊤) :
    ∃ (L : ℕ) (W : Fin L → X.Opens) (τ₁ : Fin L → Fin N) (τ₂ : Fin L → Fin M),
      (∀ k, W k ≤ f ⁻¹ᵁ U (τ₁ k)) ∧ (∀ k, W k ≤ V (τ₂ k)) ∧
      (∀ s : Finset (Fin L), s.Nonempty → IsAffineOpen (s.inf W)) ∧ (⨆ k, W k = ⊤) := by
  classical
  let _ := hU
  have hVaff (j : Fin M) : IsAffineOpen (V j) := by
    simpa using hV {j} (Finset.singleton_nonempty j)
  have hpt : ∀ x : X, ∃ (i : Fin N) (j : Fin M) (a : Γ(X, V j)),
      X.basicOpen a ≤ f ⁻¹ᵁ U i ⊓ V j ∧ x ∈ X.basicOpen a := by
    intro x
    have hxV : x ∈ ⨆ j, V j := hVcov.symm ▸ trivial
    have hxU : x ∈ ⨆ i, f ⁻¹ᵁ U i := by
      have : f x ∈ ⨆ i, U i := hUcov.symm ▸ trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp this
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
    obtain ⟨j, hxj⟩ := TopologicalSpace.Opens.mem_iSup.mp hxV
    obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.mp hxU
    obtain ⟨a, ha, hxa⟩ :=
      (hVaff j).exists_basicOpen_le (V := f ⁻¹ᵁ U i ⊓ V j) ⟨x, ⟨hxi, hxj⟩⟩ hxj
    exact ⟨i, j, a, ha, hxa⟩
  choose i j a ha hxa using hpt
  have hcomp : IsCompact (Set.univ : Set X) := by
    have huniv : (Set.univ : Set X) = ⋃ k : Fin M, (V k : Set X) := by
      ext x; simp only [Set.mem_univ, Set.mem_iUnion, SetLike.mem_coe, true_iff]
      exact TopologicalSpace.Opens.mem_iSup.mp (hVcov.symm ▸ trivial)
    rw [huniv]
    exact isCompact_iUnion fun k ↦ (hVaff k).isCompact
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover (fun x : X ↦ (X.basicOpen (a x) : Set X))
    (fun x ↦ (X.basicOpen (a x)).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxa x⟩)
  let e : Fin s.card ≃ s := s.equivFin.symm
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from (X ↘ Spec (.of R))]; infer_instance
  refine ⟨s.card, fun k ↦ X.basicOpen (a (e k).1), fun k ↦ i (e k).1, fun k ↦ j (e k).1,
    fun k ↦ (ha (e k).1).trans inf_le_left, fun k ↦ (ha (e k).1).trans inf_le_right,
    fun t ht ↦ IsAffineOpen.finset_inf t ht fun k _ ↦ (hVaff (j (e k).1)).basicOpen _,
    le_antisymm le_top fun x _ ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact TopologicalSpace.Opens.mem_iSup.mpr
    ⟨e.symm ⟨y, hy⟩, by dsimp only; rw [e.apply_symm_apply]; exact hxy⟩

/-- Canonical pullback `H^k_dR(Y/R) →ₗ[R] H^k_dR(X/R)` along `f : X ⟶ Y` over `Spec R`, defined
using any common affine refinement of `f⁻¹ U` and `V`. -/
def deRhamPullbackHom (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    [IsSeparated (X ↘ Spec (.of R))] [IsSeparated (Y ↘ Spec (.of R))]
    {N M : ℕ} (U : Fin N → Y.Opens) (V : Fin M → X.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset (Fin M), s.Nonempty → IsAffineOpen (s.inf V))
    (hUcov : ⨆ i, U i = ⊤) (hVcov : ⨆ j, V j = ⊤) (k : ℕ) :
    DeRhamCohomology R Y U k →ₗ[R] DeRhamCohomology R X V k :=
  let hw := exists_common_affine_refinement R f U V hU hV hUcov hVcov
  let W := hw.choose_spec.choose; let τ₁ := hw.choose_spec.choose_spec.choose
  let τ₂ := hw.choose_spec.choose_spec.choose_spec.choose
  let h := hw.choose_spec.choose_spec.choose_spec.choose_spec
  let rV := LinearEquiv.ofBijective (deRhamPullback R (𝟙 X) V W τ₂ (by simpa using h.2.1) k)
    (bijective_deRhamPullback_refinement R X V W τ₂ h.2.1 hV h.2.2.1 hVcov h.2.2.2 k)
  rV.symm.toLinearMap.comp (deRhamPullback R f U W τ₁ h.1 k)

end Lib.HilbertModularForms.Geometry.Crystalline
