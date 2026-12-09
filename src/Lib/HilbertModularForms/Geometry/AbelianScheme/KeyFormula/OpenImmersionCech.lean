module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ExposedCechOps
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.CechComponentPi
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.OpenEmbeddingLeray
import Mathlib.Tactic.Lemma
import TauCeti.Topology.Sheaves.Cohomology.Instances

/-!
# Open-Immersion Compatibility of Čech Pullback and Sheaf Cohomology Pullback
Proves `isIso_toSheafPullbackComparison_of_isOpenImmersion` and
`openImmersion_cohomologyPullback_eq_exposedCechPullbackHom`.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
  TopologicalSpace Topology TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
  TauCeti.AlgebraicGeometry.Scheme.Modules Lib.HilbertModularForms.Geometry.Crystalline

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section ToSheafIso

/-- For an open immersion `j : W ⟶ Z`, the abelian-to-module pullback comparison
`j⁻¹ (toSheaf M) ⟶ toSheaf (j^* M)` is an isomorphism. -/
theorem isIso_toSheafPullbackComparison_of_isOpenImmersion {W Z : Scheme.{0}}
    (j : W ⟶ Z) [IsOpenImmersion j] (M : Z.Modules) :
    IsIso ((Scheme.Hom.toSheafPullbackComparison j).app M) := by
  let FZ := (Scheme.Modules.toSheaf Z).obj M
  let adj_ab := (Opens.map j.base).sheafAdjunctionContinuous AddCommGrpCat.{0}
    (Opens.grothendieckTopology Z) (Opens.grothendieckTopology W)
  let adj_res := openEmbeddingPushforwardAdj j.isOpenEmbedding
  let e₁ := (Adjunction.leftAdjointUniq adj_ab adj_res).app FZ
  let e_op : (j.isOpenEmbedding.functor.sheafPushforwardContinuous AddCommGrpCat.{0}
      (Opens.grothendieckTopology W) (Opens.grothendieckTopology Z)).obj FZ ≅
      (Scheme.Modules.toSheaf W).obj ((restrictFunctor j).obj M) :=
    { hom := ⟨{ app := fun V ↦ FZ.obj.map (eqToHom (show j ''ᵁ V.unop = j.isOpenEmbedding.functor.obj V.unop from Opens.ext rfl)).op
                naturality := fun {_ _} i ↦ by
                  change FZ.obj.map _ ≫ FZ.obj.map _ = FZ.obj.map _ ≫ FZ.obj.map _
                  rw [← FZ.obj.map_comp, ← FZ.obj.map_comp]
                  exact congrArg FZ.obj.map (Subsingleton.elim _ _) }⟩
      inv := ⟨{ app := fun V ↦ FZ.obj.map (eqToHom (show j.isOpenEmbedding.functor.obj V.unop = j ''ᵁ V.unop from Opens.ext rfl)).op
                naturality := fun {_ _} i ↦ by
                  change FZ.obj.map _ ≫ FZ.obj.map _ = FZ.obj.map _ ≫ FZ.obj.map _
                  rw [← FZ.obj.map_comp, ← FZ.obj.map_comp]
                  exact congrArg FZ.obj.map (Subsingleton.elim _ _) }⟩
      hom_inv_id := Sheaf.hom_ext (NatTrans.ext (funext fun V ↦ by
        change FZ.obj.map _ ≫ FZ.obj.map _ = 𝟙 _
        rw [← FZ.obj.map_comp]; exact (congrArg FZ.obj.map (Subsingleton.elim _ (𝟙 _))).trans (FZ.obj.map_id _)))
      inv_hom_id := Sheaf.hom_ext (NatTrans.ext (funext fun V ↦ by
        change FZ.obj.map _ ≫ FZ.obj.map _ = 𝟙 _
        rw [← FZ.obj.map_comp]; exact (congrArg FZ.obj.map (Subsingleton.elim _ (𝟙 _))).trans (FZ.obj.map_id _))) }
  let e₂ := (Scheme.Modules.toSheaf W).mapIso
    ((Scheme.Modules.restrictFunctorIsoPullback j).app M)
  have hcomp : (Scheme.Hom.toSheafPullbackComparison j).app M = e₁.hom ≫ e_op.hom ≫ e₂.hom := by
    apply (adj_ab.homEquiv FZ ((Scheme.Modules.toSheaf W).obj
      ((Scheme.Modules.pullback j).obj M))).injective
    rw [Adjunction.homEquiv_unit]; erw [Adjunction.homEquiv_unit]
    erw [← Scheme.Hom.toSheafPullbackComparison_unit j M]
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc]
    have hu₁ : adj_ab.unit.app FZ ≫
        ((Opens.map j.base).sheafPushforwardContinuous AddCommGrpCat.{0}
          (Opens.grothendieckTopology Z) (Opens.grothendieckTopology W)).map e₁.hom =
        adj_res.unit.app FZ := Adjunction.unit_leftAdjointUniq_hom_app adj_ab adj_res FZ
    rw [hu₁]
    have hres : adj_res.unit.app FZ ≫
        ((Opens.map j.base).sheafPushforwardContinuous AddCommGrpCat.{0}
          (Opens.grothendieckTopology Z) (Opens.grothendieckTopology W)).map e_op.hom =
        (Scheme.Modules.toSheaf Z).map ((Scheme.Modules.restrictAdjunction j).unit.app M) := by
      refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun V ↦ ?_)); ext x
      refine Eq.trans ?_ (rfl : ((Scheme.Modules.restrictAdjunction j).unit.app M).app V.unop x =
        ((Scheme.Modules.toSheaf Z).map ((Scheme.Modules.restrictAdjunction j).unit.app M)).hom.app V x)
      rw [Scheme.Modules.restrictAdjunction_unit_app_app]
      change FZ.obj.map _ (FZ.obj.map _ x) = _
      rw [← ConcreteCategory.comp_apply, ← FZ.obj.map_comp]
      exact ConcreteCategory.congr_hom (congrArg FZ.obj.map (Subsingleton.elim _ _)) x
    rw [hres]
    have hu₂ : (Scheme.Modules.restrictAdjunction j).unit.app M ≫
        (Scheme.Modules.pushforward j).map
          ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app M) =
        (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M :=
      Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction j)
        (Scheme.Modules.pullbackPushforwardAdjunction j) M
    change (Scheme.Modules.toSheaf Z).map _ = (Scheme.Modules.toSheaf Z).map _ ≫
      (Scheme.Modules.toSheaf Z).map ((Scheme.Modules.pushforward j).map
        ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app M))
    rw [← Functor.map_comp, hu₂]
  rw [hcomp]
  have : IsIso e₁.hom := Iso.isIso_hom e₁
  have : IsIso e_op.hom := Iso.isIso_hom e_op
  have : IsIso e₂.hom := Iso.isIso_hom e₂
  exact IsIso.comp_isIso

end ToSheafIso

section CoverBridge

private abbrev unitSheaf (X : Scheme.{0}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private def algToUnitIso (R : Type) [CommRing R] (X : Scheme.{0}) [X.Over (Spec (.of R))] :
    (structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)) ⋙
        forget₂ (ModuleCat.{0} R) Ab ≅
      (unitSheaf X).presheaf :=
  Functor.isoWhiskerRight (structureAlgPresheafForgetIso R X) (forget₂ (ModuleCat.{0} R) Ab) ≪≫
    exposedSectionsForgetIso R (unitSheaf X)

private def cechAlgToAbIsoOfCover (R : Type) [CommRing R] (X : Scheme.{0}) [X.Over (Spec (.of R))]
    {ι : Type} (V : ι → X.Opens) :
    ((forget₂ (ModuleCat.{0} R) Ab).mapHomologicalComplex _).obj
        (cechAlgebraComplex V (structureAlgPresheaf R X)) ≅
      (cechComplexFunctor V).obj (unitSheaf X).presheaf :=
  (cechComplexFunctorMapIso V (forget₂ (ModuleCat.{0} R) Ab)).app _ ≪≫
    (cechComplexFunctor V).mapIso (algToUnitIso R X)

private lemma cechAlgToAbIsoOfCover_hom_f_π (R : Type) [CommRing R] (X : Scheme.{0})
    [X.Over (Spec (.of R))] {ι : Type} (V : ι → X.Opens) (k : ℕ) (a : Fin (k + 1) → ι)
    (c : (cechAlgebraComplex V (structureAlgPresheaf R X)).X k) :
    (Pi.π (fun i ↦ (unitSheaf X).presheaf.obj (op (∏ᶜ fun m ↦ V (i m)))) a)
        (((cechAlgToAbIsoOfCover R X V).hom.f k) c) =
      (cechComponent a c : Γ(X, ∏ᶜ fun m ↦ V (a m))) := by
  let G := forget₂ (ModuleCat.{0} R) Ab
  let P := structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)
  have h1 := ConcreteCategory.congr_hom
    (cechComplexFunctor_map_f_π V (P ⋙ G) (algToUnitIso R X).hom k a)
    ((((cechComplexFunctorMapIso V G).hom.app P).f k) c)
  have h2 := ConcreteCategory.congr_hom
    (cechComplexFunctorMapIso_hom_app_f_π V G P k a) c
  change (Pi.π (fun i ↦ (unitSheaf X).presheaf.obj (op (∏ᶜ fun m ↦ V (i m)))) a)
      ((((cechComplexFunctor V).map (algToUnitIso R X).hom).f k)
        ((((cechComplexFunctorMapIso V G).hom.app P).f k) c)) = _
  erw [h1]
  change ((algToUnitIso R X).hom.app _)
      ((Pi.π (fun i ↦ (P ⋙ G).obj (op (∏ᶜ fun m ↦ V (i m)))) a)
        ((((cechComplexFunctorMapIso V G).hom.app P).f k) c)) = _
  erw [h2]
  exact (cechComponent_eq_π V (structureAlgPresheaf R X) a c).symm

private lemma exposedCechEquiv_eq_ab_of_cover (R : Type) [CommRing R] (X : Scheme.{0})
    [X.Over (Spec (.of R))] {ι : Type} (V : ι → X.Opens)
    (hV : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf V)) (hVcov : ⨆ i, V i = ⊤) (n : ℕ)
    (x : (cechAlgebraComplex V (structureAlgPresheaf R X)).homology n) :
    let G := forget₂ (ModuleCat.{0} R) Ab
    let K := cechAlgebraComplex V (structureAlgPresheaf R X)
    exposedCechEquiv R X V hV hVcov n x =
      (homologyCechComplexIsoCohomology V hV hVcov (unitSheaf X) n).hom
        ((HomologicalComplex.homologyMap (cechAlgToAbIsoOfCover R X V).hom n)
          (((K.sc n).mapHomologyIso G).inv x)) := by
  intro G K
  let P₁ := structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)
  let P₂ := (sectionsBasePresheafFunctor R).obj (unitSheaf X)
  let e : P₁ ≅ P₂ := structureAlgPresheafForgetIso R X
  change exposedHomologyCechLinearEquiv V hV hVcov (unitSheaf X) n
    ((HomologicalComplex.homologyMap ((cechComplexFunctor V).map e.hom) n).hom x) = _
  rw [exposedHomologyCechLinearEquiv_apply]
  congr 1
  have hnat : G.map (HomologicalComplex.homologyMap ((cechComplexFunctor V).map e.hom) n) ≫
      ((((cechComplexFunctor V).obj P₂).sc n).mapHomologyIso G).inv = ((K.sc n).mapHomologyIso G).inv ≫
      HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map ((cechComplexFunctor V).map e.hom)) n :=
    ShortComplex.mapHomologyIso_inv_naturality _ _
  have hcomp : (G.mapHomologicalComplex _).map ((cechComplexFunctor V).map e.hom) ≫
      (cechComplexFunctorMapIso V G).hom.app P₂ ≫
      (cechComplexFunctor V).map (exposedSectionsForgetIso R (unitSheaf X)).hom = (cechAlgToAbIsoOfCover R X V).hom := by
    rw [← Category.assoc]; erw [(cechComplexFunctorMapIso V G).hom.naturality e.hom, Category.assoc]
    erw [← (cechComplexFunctor V).map_comp]; rfl
  have hH := congrArg (fun τ ↦ HomologicalComplex.homologyMap τ n) hcomp
  have hx := congrArg (fun φ ↦ (HomologicalComplex.homologyMap
    ((cechComplexFunctorMapIso V G).hom.app P₂ ≫
      (cechComplexFunctor V).map (exposedSectionsForgetIso R (unitSheaf X)).hom) n) (φ x)) hnat
  have hx2 := congrArg (fun φ ↦ φ (((K.sc n).mapHomologyIso G).inv x))
    ((HomologicalComplex.homologyMap_comp _ _ n).symm.trans hH)
  exact hx.trans (by simpa only [HomologicalComplex.homologyMap_comp, ConcreteCategory.comp_apply] using hx2)

end CoverBridge

section SchemeLevel

private lemma openImmersion_hchain (R : Type) [CommRing R]
    {W Z : Scheme.{0}} [W.Over (Spec (.of R))] [Z.Over (Spec (.of R))]
    [CompactSpace W] [CompactSpace Z]
    [IsSeparated (W ↘ Spec (.of R))] [IsSeparated (Z ↘ Spec (.of R))]
    (j : W ⟶ Z) [j.IsOver (Spec (.of R))] (U : canonCoverIdx Z → Z.Opens)
    (φ_ab : (unitSheaf Z).presheaf ⟶
      (TopCat.Presheaf.pushforward Ab j.base).obj (unitSheaf W).presheaf)
    (hφ_app : ∀ (V : Z.Opens) (r : Γ(Z, V)), φ_ab.app (op V) r = (j.app V).hom r) :
    ((forget₂ (ModuleCat.{0} R) Ab).mapHomologicalComplex _).map (cechPullbackChain R j U) ≫
        (cechAlgToAbIsoOfCover R W (fun i ↦ j ⁻¹ᵁ U i)).hom =
      (cechAlgToAbIsoOfCover R Z U).hom ≫ j.base.cechComplexPullback U φ_ab := by
  refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
  apply Pi.hom_ext; intro a; ext c
  let U' : canonCoverIdx Z → W.Opens := fun i ↦ j ⁻¹ᵁ U i
  have hL1 := cechAlgToAbIsoOfCover_hom_f_π R W U' k a
    (((forget₂ (ModuleCat.{0} R) Ab).map ((cechPullbackChain R j U).f k)) c)
  have hL2 := cechComponent_eq_π U' (structureAlgPresheaf R W) a (((cechPullbackChain R j U).f k) c)
  have hpi := ConcreteCategory.congr_hom
    (j.base.cechComplexPullback_f_π U (structureAlgComapMod R j) k a) c
  have hR1 := ConcreteCategory.congr_hom (j.base.cechComplexPullback_f_π U φ_ab k a)
    (((cechAlgToAbIsoOfCover R Z U).hom.f k) c)
  have hR2 := cechAlgToAbIsoOfCover_hom_f_π R Z U k a c
  have hZ := (cechComponent_eq_π U (structureAlgPresheaf R Z) a c).symm
  refine Eq.trans ?_ (Eq.trans hL1 (hL2.trans ?_))
  · change (Pi.π (fun i : Fin (k + 1) → canonCoverIdx Z ↦
        (unitSheaf W).presheaf.obj (op (∏ᶜ fun m ↦ U' (i m)))) a)
      (((cechAlgToAbIsoOfCover R W U').hom.f k) _) = _; rfl
  · refine Eq.trans ?_ (Eq.trans hR1.symm rfl)
    have hLπ : (Pi.π (fun i : Fin (k + 1) → canonCoverIdx Z ↦
          (structureAlgPresheaf R W ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)).obj
            (op (∏ᶜ fun m ↦ U' (i m)))) a).hom (((cechPullbackChain R j U).f k) c) =
        ((unitSheaf W).presheaf.map (inv (piComparison (Opens.map j.base) fun m ↦ U (a m))).op)
          (φ_ab.app (op (∏ᶜ fun m ↦ U (a m))) (cechComponent a c)) := by
      refine Eq.trans hpi ?_
      change ((unitSheaf W).presheaf.map (inv (piComparison (Opens.map j.base) fun m ↦ U (a m))).op)
        ((j.app (∏ᶜ fun m ↦ U (a m))).hom
          ((Pi.π (fun i : Fin (k + 1) → canonCoverIdx Z ↦
            (structureAlgPresheaf R Z ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)).obj
              (op (∏ᶜ fun m ↦ U (i m)))) a).hom c)) = _
      erw [hZ]; congr 1; exact (hφ_app _ _).symm
    exact hLπ.trans (congrArg (fun z ↦ ((unitSheaf W).presheaf.map
      (inv (piComparison (Opens.map j.base) fun m ↦ U (a m))).op)
      (φ_ab.app (op (∏ᶜ fun m ↦ U (a m))) z)) hR2.symm)

private lemma schemeCohomologyPullback_eq {W Z : Scheme.{0}} (j : W ⟶ Z) (M : Z.Modules) (n : ℕ)
    (x : Cohomology M n) :
    j.cohomologyPullback M n x =
      CategoryTheory.Sheaf.H.map ((Scheme.Hom.toSheafPullbackComparison j).app M) n
        (j.base.cohomologyPullback ((Scheme.Modules.toSheaf Z).obj M) n x) := by
  let x₀ : cohomologyOn M n ⊤ := (Scheme.Modules.cohomologyOnTopIso M n).inv x
  have hx : (Scheme.Modules.cohomologyOnTopIso M n).hom x₀ = x :=
    Iso.inv_hom_id_apply (Scheme.Modules.cohomologyOnTopIso M n) x
  rw [← hx, ← Scheme.Hom.cohomologyOnTopIso_hom_cohomologyOnPullback j M n x₀,
    Scheme.Hom.cohomologyOnPullback_apply]
  let pb := (Opens.map j.base).sheafPullback AddCommGrpCat.{0}
    (Opens.grothendieckTopology Z) (Opens.grothendieckTopology W)
  let c := (Opens.map j.base).freeYonedaSheafToSheafPullback
    (Opens.grothendieckTopology Z) (Opens.grothendieckTopology W)
  let y : CategoryTheory.Sheaf.H'.{0} (pb.obj ((Scheme.Modules.toSheaf Z).obj M)) n ⊤ :=
    CategoryTheory.Sheaf.H'.pullback pb c ((Scheme.Modules.toSheaf Z).obj M) n
      (U := ⊤) (V := ⊤) (𝟙 _) x₀
  have h := ConcreteCategory.congr_hom
    ((CategoryTheory.Sheaf.cohomologyPresheafEvaluationIsoFunctorH
      (Opens.grothendieckTopology W) n isTerminalTop).hom.naturality
        ((Scheme.Hom.toSheafPullbackComparison j).app M)) y
  exact h.trans (congrArg (CategoryTheory.Sheaf.H.map ((Scheme.Hom.toSheafPullbackComparison j).app M) n)
    (j.base.cohomologyPresheafObjIsoH_hom_pullback ((Scheme.Modules.toSheaf Z).obj M) n x₀))

/-- For an affine open immersion `j : W ⟶ Z` between compact separated schemes over `Spec (.of R)`,
the sheaf cohomology pullback `j.cohomologyPullback (unit Z) n` (composed with `pullbackObjUnitIso j`)
equals the Čech pullback `exposedCechPullbackHom R j n`. -/
theorem openImmersion_cohomologyPullback_eq_exposedCechPullbackHom (R : Type) [CommRing R]
    {W Z : Scheme.{0}} [W.Over (Spec (.of R))] [Z.Over (Spec (.of R))]
    [CompactSpace W] [CompactSpace Z]
    [IsSeparated (W ↘ Spec (.of R))] [IsSeparated (Z ↘ Spec (.of R))]
    (j : W ⟶ Z) [j.IsOver (Spec (.of R))] [IsOpenImmersion j] [IsAffineHom j]
    (n : ℕ) (x : Cohomology (SheafOfModules.unit Z.ringCatSheaf) n) :
    cohomologyMap (Scheme.Modules.pullbackObjUnitIso j).hom n
        (j.cohomologyPullback (SheafOfModules.unit Z.ringCatSheaf) n x) =
      exposedCechPullbackHom R j n x := by
  let MZ : Z.Modules := unitSheaf Z
  let MW : W.Modules := unitSheaf W
  let U := canonCover Z
  let hU := canonCover_affine R Z
  let hUcov := canonCover_iSup Z
  let U' : canonCoverIdx Z → W.Opens := fun i ↦ j ⁻¹ᵁ U i
  have hU' := j.isAffineOpen_finset_inf_preimage hU
  have hU'cov : ⨆ i, U' i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hUcov, Scheme.Hom.preimage_top]
  let y := (exposedCechEquiv R Z U hU hUcov n).symm x
  have hy : exposedCechEquiv R Z U hU hUcov n y = x := LinearEquiv.apply_symm_apply _ x
  have hpull_eq : exposedCechPullbackHom R j n x =
      exposedCechEquiv R W U' hU' hU'cov n
        ((HomologicalComplex.homologyMap (cechPullbackChain R j U) n).hom y) := by
    rw [← hy, exposedCechPullbackHom_eq R j U U' hU hU' hUcov hU'cov (𝟙 _) n y,
      TauCeti.CategoryTheory.cechComplexMap_id, HomologicalComplex.homologyMap_id]
    rfl
  rw [hpull_eq]
  let FZ := (Scheme.Modules.toSheaf Z).obj MZ
  let FW := (Scheme.Modules.toSheaf W).obj MW
  let pb := (Opens.map j.base).sheafPullback AddCommGrpCat.{0}
    (Opens.grothendieckTopology Z) (Opens.grothendieckTopology W)
  let adj := (Opens.map j.base).sheafAdjunctionContinuous AddCommGrpCat.{0}
    (Opens.grothendieckTopology Z) (Opens.grothendieckTopology W)
  let α : pb.obj FZ ⟶ FW :=
    (Scheme.Hom.toSheafPullbackComparison j).app MZ ≫
      (Scheme.Modules.toSheaf W).map (Scheme.Modules.pullbackObjUnitIso j).hom
  have h_cmp : IsIso ((Scheme.Hom.toSheafPullbackComparison j).app MZ) :=
    isIso_toSheafPullbackComparison_of_isOpenImmersion j MZ
  have hα : IsIso α := @IsIso.comp_isIso _ _ _ _ _ _ _ h_cmp (Functor.map_isIso _ _)
  have hF_leray : ∀ s : Finset (canonCoverIdx Z), s.Nonempty → ∀ k,
      Subsingleton (FZ.H' (k + 1) (s.inf U)) :=
    fun s hs k ↦ subsingleton_cohomologyOn_succ_of_isAffineOpen MZ (hU s hs) k
  have hFW_leray : ∀ s : Finset (canonCoverIdx Z), s.Nonempty → ∀ k,
      Subsingleton (FW.H' (k + 1) (s.inf U')) :=
    fun s hs k ↦ subsingleton_cohomologyOn_succ_of_isAffineOpen MW (hU' s hs) k
  have hpb_leray : ∀ s : Finset (canonCoverIdx Z), s.Nonempty → ∀ k,
      Subsingleton ((pb.obj FZ).H' (k + 1) (s.inf U')) := fun s hs k ↦
    (((CategoryTheory.Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology W) (k + 1)).mapIso
        (@asIso _ _ _ _ α hα)).app (op (s.inf U'))).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr
      (hFW_leray s hs k)
  let G := forget₂ (ModuleCat.{0} R) Ab
  let KZ := cechAlgebraComplex U (structureAlgPresheaf R Z)
  let KW := cechAlgebraComplex U' (structureAlgPresheaf R W)
  -- Step 1: Identify `(adj.unit.app FZ) ≫ j_* α` on sections with `j.app`.
  let φ_ab : FZ.obj ⟶ (TopCat.Presheaf.pushforward Ab j.base).obj FW.obj :=
    (adj.unit.app FZ).hom ≫
      ((Opens.map j.base).sheafPushforwardContinuous AddCommGrpCat.{0} _ _ |>.map α).hom
  have hφ_app : ∀ (V : Z.Opens) (r : Γ(Z, V)), φ_ab.app (op V) r = (j.app V).hom r := by
    intro V r
    have hunit : adj.unit.app FZ ≫
        ((Opens.map j.base).sheafPushforwardContinuous AddCommGrpCat.{0}
          (Opens.grothendieckTopology Z) (Opens.grothendieckTopology W)).map α =
        (Scheme.Modules.toSheaf Z).map
          ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app MZ ≫
            (Scheme.Modules.pushforward j).map (Scheme.Modules.pullbackObjUnitIso j).hom) := by
      have hR : ((Opens.map j.base).sheafPushforwardContinuous AddCommGrpCat.{0}
            (Opens.grothendieckTopology Z) (Opens.grothendieckTopology W)).map
              ((Scheme.Modules.toSheaf W).map (Scheme.Modules.pullbackObjUnitIso j).hom) =
          (Scheme.Modules.toSheaf Z).map
            ((Scheme.Modules.pushforward j).map (Scheme.Modules.pullbackObjUnitIso j).hom) := rfl
      dsimp only [α, FZ, FW]
      rw [Functor.map_comp, ← Category.assoc, ← Scheme.Hom.toSheafPullbackComparison_unit j MZ, hR]
      exact ((Scheme.Modules.toSheaf Z).map_comp _ _).symm
    have hval := ConcreteCategory.congr_hom (congrArg (fun t : FZ ⟶
      ((Opens.map j.base).sheafPushforwardContinuous AddCommGrpCat.{0}
        (Opens.grothendieckTopology Z) (Opens.grothendieckTopology W)).obj FW ↦ t.hom.app (op V)) hunit) r
    have hε : ((Scheme.Modules.toSheaf Z).map
        ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app MZ ≫
          (Scheme.Modules.pushforward j).map (Scheme.Modules.pullbackObjUnitIso j).hom)).hom.app
          (op V) r = (j.app V).hom r := by
      have h0 := j.pullbackObjUnitIso_hom_app_pullbackSections_ε V r
      simp only [Scheme.Modules.sectionsFunctor_ε] at h0
      erw [ConcreteCategory.id_apply, ConcreteCategory.id_apply, j.pullbackSections_apply] at h0
      change ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app MZ ≫
          (Scheme.Modules.pushforward j).map (Scheme.Modules.pullbackObjUnitIso j).hom).app V r = _
      rw [Scheme.Modules.Hom.comp_app]; exact h0
    exact hval.trans hε
  -- Step 2: Chain map square between `cechPullbackChain R j U` and `j.base.cechComplexPullback`.
  have hchain : (G.mapHomologicalComplex _).map (cechPullbackChain R j U) ≫
        (cechAlgToAbIsoOfCover R W U').hom =
      (cechAlgToAbIsoOfCover R Z U).hom ≫
        j.base.cechComplexPullback U (adj.unit.app FZ).hom ≫
        (cechComplexFunctor U').map α.hom := by
    have hchain_rhs := congrArg ((cechAlgToAbIsoOfCover R Z U).hom ≫ ·) (show
        j.base.cechComplexPullback U (adj.unit.app FZ).hom ≫ (cechComplexFunctor U').map α.hom =
          j.base.cechComplexPullback U φ_ab by
        have h := j.base.cechComplexPullback_naturality U (adj.unit.app FZ).hom φ_ab (𝟙 _) α.hom
          (by rw [Category.id_comp]; rfl)
        erw [(cechComplexFunctor U).map_id, Category.id_comp] at h; exact h.symm)
    exact (openImmersion_hchain R j U φ_ab hφ_app).trans hchain_rhs.symm
  -- Step 3: Pass to homology and compose with Leray + `openEmbedding_cechPullback_leray`.
  rw [exposedCechEquiv_eq_ab_of_cover R W U' hU' hU'cov n]
  have h1 : HomologicalComplex.homologyMap (j.base.cechComplexPullback U (adj.unit.app FZ).hom) n ≫
      (TauCeti.Topology.homologyCechComplexIsoH U' hU'cov (pb.obj FZ) hpb_leray n).hom =
      (TauCeti.Topology.homologyCechComplexIsoH U hUcov FZ hF_leray n).hom ≫
        AddCommGrpCat.ofHom (j.base.cohomologyPullback FZ n) :=
    openEmbedding_cechPullback_leray j.isOpenEmbedding U hUcov n FZ hF_leray hpb_leray
  have h2 := TauCeti.Topology.homologyMap_comp_homologyCechComplexIsoH_hom U' hU'cov hpb_leray
    hFW_leray α n
  have hnatG : G.map (HomologicalComplex.homologyMap (cechPullbackChain R j U) n) ≫
      ((KW.sc n).mapHomologyIso G).inv = ((KZ.sc n).mapHomologyIso G).inv ≫
        HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map (cechPullbackChain R j U)) n :=
    ShortComplex.mapHomologyIso_inv_naturality _ _
  have hmap_eq : HomologicalComplex.homologyMap
        ((G.mapHomologicalComplex _).map (cechPullbackChain R j U)) n ≫
      HomologicalComplex.homologyMap (cechAlgToAbIsoOfCover R W U').hom n =
      HomologicalComplex.homologyMap (cechAlgToAbIsoOfCover R Z U).hom n ≫
        HomologicalComplex.homologyMap (j.base.cechComplexPullback U (adj.unit.app FZ).hom) n ≫
        HomologicalComplex.homologyMap ((cechComplexFunctor U').map α.hom) n := by
    rw [← HomologicalComplex.homologyMap_comp, hchain]
    erw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
    congr 1; exact HomologicalComplex.homologyMap_comp _ _ _
  have hLHS : ((homologyCechComplexIsoCohomology U' hU'cov (hU := hU') MW n).hom)
      ((HomologicalComplex.homologyMap (cechAlgToAbIsoOfCover R W U').hom n)
        (((KW.sc n).mapHomologyIso G).inv
          ((HomologicalComplex.homologyMap (cechPullbackChain R j U) n).hom y))) =
      (CategoryTheory.Sheaf.H.map α n)
        (j.base.cohomologyPullback FZ n (exposedCechEquiv R Z U hU hUcov n y)) := by
    rw [exposedCechEquiv_eq_ab_of_cover R Z U hU hUcov n y,
      homologyCechComplexIsoCohomology_def U hU hUcov MZ hF_leray n,
      homologyCechComplexIsoCohomology_def U' hU' hU'cov MW hFW_leray n]
    let y₀ := ((KZ.sc n).mapHomologyIso G).inv y
    let z₀ := (HomologicalComplex.homologyMap (cechAlgToAbIsoOfCover R Z U).hom n) y₀
    exact (congrArg (fun z ↦ (TauCeti.Topology.homologyCechComplexIsoH U' hU'cov FW hFW_leray n).hom
        ((HomologicalComplex.homologyMap (cechAlgToAbIsoOfCover R W U').hom n) z))
        (ConcreteCategory.congr_hom hnatG y)).trans
      ((congrArg (TauCeti.Topology.homologyCechComplexIsoH U' hU'cov FW hFW_leray n).hom
          (ConcreteCategory.congr_hom hmap_eq y₀)).trans
        ((ConcreteCategory.congr_hom h2
            ((HomologicalComplex.homologyMap (j.base.cechComplexPullback U (adj.unit.app FZ).hom) n) z₀)).trans
          (congrArg (CategoryTheory.Sheaf.H.map α n) (ConcreteCategory.congr_hom h1 z₀))))
  rw [hLHS, hy, Scheme.Modules.cohomologyMap_eq]
  erw [schemeCohomologyPullback_eq j MZ n x, ← CategoryTheory.Sheaf.H.map_comp_apply]
end SchemeLevel

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
