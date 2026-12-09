module

public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Linear
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Cup.Homology
import Mathlib.Tactic.Lemma
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Cup.Commutativity

/-!
# Graded-Commutative Čech Cup Product on `H^*(X, 𝒪_X)`

Equips `H^*(X, 𝒪_X)` of a compact separated scheme `X` over `Spec R` with a graded-commutative
cup product `cohomologyCup` and unit `cohomologyOne` via Čech cohomology of finite affine covers,
valid in all characteristics (including `char = 2`).
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open TauCeti TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

section StructureAlgPresheaf

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

/-- The structure sheaf of `X` over `Spec (.of R)` viewed as a presheaf of `R`-algebras. -/
@[expose] def structureAlgPresheaf : X.Opensᵒᵖ ⥤ AlgCat.{u} R where
  obj W :=
    letI : Algebra R Γ(X, W.unop) := ((X.baseRingToStructurePresheaf R).app W).hom.toAlgebra
    AlgCat.of R Γ(X, W.unop)
  map {W V} i :=
    letI : Algebra R Γ(X, W.unop) := ((X.baseRingToStructurePresheaf R).app W).hom.toAlgebra
    letI : Algebra R Γ(X, V.unop) := ((X.baseRingToStructurePresheaf R).app V).hom.toAlgebra
    AlgCat.ofHom
      { toFun := (X.presheaf.map i).hom
        map_one' := map_one _
        map_mul' := map_mul _
        map_zero' := map_zero _
        map_add' := map_add _
        commutes' := fun r ↦ by
          have h := congrArg (fun φ ↦ φ.hom r) ((X.baseRingToStructurePresheaf R).naturality i)
          simpa [RingHom.algebraMap_toAlgebra] using h.symm }
  map_id W := by
    let : Algebra R Γ(X, W.unop) := ((X.baseRingToStructurePresheaf R).app W).hom.toAlgebra
    apply AlgCat.hom_ext; ext x; exact congrArg (fun φ ↦ φ.hom x) (X.presheaf.map_id W)
  map_comp {W V Z} i j := by
    let : Algebra R Γ(X, W.unop) := ((X.baseRingToStructurePresheaf R).app W).hom.toAlgebra
    let : Algebra R Γ(X, Z.unop) := ((X.baseRingToStructurePresheaf R).app Z).hom.toAlgebra
    apply AlgCat.hom_ext; ext x; exact congrArg (fun φ ↦ φ.hom x) (X.presheaf.map_comp i j)

/-- Underlying presheaf of `R`-modules of `structureAlgPresheaf` agrees with sections of `𝒪_X`. -/
@[expose] def structureAlgPresheafForgetIso :
    structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R) ≅
      (sectionsBasePresheafFunctor R).obj (SheafOfModules.unit X.ringCatSheaf) :=
  NatIso.ofComponents
    (fun W ↦
      letI : Algebra R Γ(X, W.unop) := ((X.baseRingToStructurePresheaf R).app W).hom.toAlgebra
      letI := sectionsBaseModule R (SheafOfModules.unit X.ringCatSheaf) W.unop
      LinearEquiv.toModuleIso
        { toFun := fun (x : Γ(X, W.unop)) ↦ (x : Γ(SheafOfModules.unit X.ringCatSheaf, W.unop))
          invFun := fun (x : Γ(SheafOfModules.unit X.ringCatSheaf, W.unop)) ↦ (x : Γ(X, W.unop))
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun r (x : Γ(X, W.unop)) ↦ by
            change ((X.baseRingToStructurePresheaf R).app W).hom r * x =
              ((X.baseRingToStructurePresheaf R).app W).hom r • x
            rw [smul_eq_mul] })
    (fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))

/-- `R`-linear equivalence between Čech cohomology of `structureAlgPresheaf R X` on an affine
cover `U` and `Cohomology (SheafOfModules.unit X.ringCatSheaf) n`. -/
@[expose] def cechCohomologyLinearEquiv {ι : Type u} (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤) (n : ℕ) :
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) :=
      cohomologyBaseModule R X (SheafOfModules.unit X.ringCatSheaf) n
    (cechAlgebraComplex U (structureAlgPresheaf R X)).homology n ≃ₗ[R]
      Cohomology (SheafOfModules.unit X.ringCatSheaf) n :=
  letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) :=
    cohomologyBaseModule R X (SheafOfModules.unit X.ringCatSheaf) n
  let eC := (cechComplexFunctor U).mapIso (structureAlgPresheafForgetIso R X)
  (HomologicalComplex.homologyMapIso eC n).toLinearEquiv ≪≫ₗ
    homologyCechComplexLinearEquiv U hU hcover (SheafOfModules.unit X.ringCatSheaf) n

lemma cechCohomologyLinearEquiv_refinement {ι κ : Type u}
    (U : ι → X.Opens) (W : κ → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hW : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf W))
    (hUcov : ⨆ i, U i = ⊤) (hWcov : ⨆ j, W j = ⊤)
    (φ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ U) (n : ℕ)
    (x : (cechAlgebraComplex U (structureAlgPresheaf R X)).homology n) :
    cechCohomologyLinearEquiv R X W hW hWcov n
      ((HomologicalComplex.homologyMap (cechComplexMap
        (structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) φ) n).hom x) =
      cechCohomologyLinearEquiv R X U hU hUcov n x := by
  let P₁ := structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let P₂ := (sectionsBasePresheafFunctor R).obj M
  let e := structureAlgPresheafForgetIso R X
  let G := forget₂ (ModuleCat.{u} R) Ab
  have h1 : HomologicalComplex.homologyMap (cechComplexMap P₁ φ) n ≫
        HomologicalComplex.homologyMap ((cechComplexFunctor W).map e.hom) n =
      HomologicalComplex.homologyMap ((cechComplexFunctor U).map e.hom) n ≫
        HomologicalComplex.homologyMap (cechComplexMap P₂ φ) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    congr 1
    exact (TauCeti.CategoryTheory.cechComplexMap_naturality P₁ e.hom φ).symm
  have hL : cechCohomologyLinearEquiv R X W hW hWcov n
      ((HomologicalComplex.homologyMap (cechComplexMap P₁ φ) n).hom x) =
      homologyCechComplexLinearEquiv W hW hWcov M n
        ((HomologicalComplex.homologyMap (cechComplexMap P₂ φ) n).hom
          ((HomologicalComplex.homologyMap ((cechComplexFunctor U).map e.hom) n).hom x)) := by
    have hx := congrArg (fun f ↦ homologyCechComplexLinearEquiv W hW hWcov M n (f.hom x)) h1
    exact hx
  rw [hL]
  let y := (HomologicalComplex.homologyMap ((cechComplexFunctor U).map e.hom) n).hom x
  change homologyCechComplexLinearEquiv W hW hWcov M n
      ((HomologicalComplex.homologyMap (cechComplexMap P₂ φ) n).hom y) =
    homologyCechComplexLinearEquiv U hU hUcov M n y
  rw [homologyCechComplexLinearEquiv_apply, homologyCechComplexLinearEquiv_apply]
  let eW := (((cechComplexFunctor W).obj P₂).sc n).mapHomologyIso G
  let eU := (((cechComplexFunctor U).obj P₂).sc n).mapHomologyIso G
  let cW := (cechComplexFunctorMapIso W G).app P₂ ≪≫
    (cechComplexFunctor W).mapIso (sectionsBasePresheafCompForget₂Iso R M)
  let cU := (cechComplexFunctorMapIso U G).app P₂ ≪≫
    (cechComplexFunctor U).mapIso (sectionsBasePresheafCompForget₂Iso R M)
  have hA : G.map (HomologicalComplex.homologyMap (cechComplexMap P₂ φ) n) ≫ eW.inv =
      eU.inv ≫ HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map (cechComplexMap P₂ φ)) n :=
    ShortComplex.mapHomologyIso_inv_naturality _ _
  have hB : ((G.mapHomologicalComplex _).map (cechComplexMap P₂ φ)) ≫ cW.hom =
      cU.hom ≫ cechComplexMap M.presheaf φ := by
    rw [Iso.trans_hom, Iso.trans_hom, Iso.app_hom, Iso.app_hom, Functor.mapIso_hom, Functor.mapIso_hom,
      ← Category.assoc,
      cechComplexFunctorMapIso_hom_app_comp_cechComplexMap W G P₂ φ,
      Category.assoc,
      ← TauCeti.CategoryTheory.cechComplexMap_naturality (P₂ ⋙ G)
        (sectionsBasePresheafCompForget₂Iso R M).hom φ,
      ← Category.assoc]
  have hB' : HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map (cechComplexMap P₂ φ)) n ≫
      HomologicalComplex.homologyMap cW.hom n =
      HomologicalComplex.homologyMap cU.hom n ≫ HomologicalComplex.homologyMap (cechComplexMap M.presheaf φ) n := by
    rw [← HomologicalComplex.homologyMap_comp, hB, HomologicalComplex.homologyMap_comp]
  have hC : HomologicalComplex.homologyMap (cechComplexMap M.presheaf φ) n ≫
        (homologyCechComplexIsoCohomology W hW hWcov M n).hom =
      (homologyCechComplexIsoCohomology U hU hUcov M n).hom := by
    rw [homologyCechComplexIsoCohomology_def W hW hWcov M
        (fun s hs k ↦ subsingleton_cohomologyOn_succ_of_isAffineOpen M (hW s hs) k) n,
      homologyCechComplexIsoCohomology_def U hU hUcov M
        (fun s hs k ↦ subsingleton_cohomologyOn_succ_of_isAffineOpen M (hU s hs) k) n]
    exact TauCeti.Topology.homologyMap_cechComplexMap_comp_homologyCechComplexIsoH_hom
      W hWcov U hUcov ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) _ _ φ n
  calc (homologyCechComplexIsoCohomology W hW hWcov M n).hom
        ((HomologicalComplex.homologyMap cW.hom n).hom
          (eW.inv.hom ((HomologicalComplex.homologyMap (cechComplexMap P₂ φ) n).hom y)))
      = (homologyCechComplexIsoCohomology W hW hWcov M n).hom
          (((HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map (cechComplexMap P₂ φ)) n ≫
            HomologicalComplex.homologyMap cW.hom n).hom) (eU.inv.hom y)) := by
          change (homologyCechComplexIsoCohomology W hW hWcov M n).hom ((HomologicalComplex.homologyMap cW.hom n).hom
            ((G.map (HomologicalComplex.homologyMap (cechComplexMap P₂ φ) n) ≫ eW.inv).hom y)) = _
          rw [hA]; rfl
    _ = ((HomologicalComplex.homologyMap (cechComplexMap M.presheaf φ) n ≫
          (homologyCechComplexIsoCohomology W hW hWcov M n).hom).hom)
            ((HomologicalComplex.homologyMap cU.hom n).hom (eU.inv.hom y)) := by rw [hB']; rfl
    _ = (homologyCechComplexIsoCohomology U hU hUcov M n).hom
          ((HomologicalComplex.homologyMap cU.hom n).hom (eU.inv.hom y)) :=
        congrArg (fun f ↦ f.hom ((HomologicalComplex.homologyMap cU.hom n).hom (eU.inv.hom y))) hC

end StructureAlgPresheaf

section CupProduct

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
  [CompactSpace X] [IsSeparated (X ↘ Spec (.of R))]

include R in
omit [CompactSpace X] in
lemma isSeparated_terminal_from : IsSeparated (terminal.from X) := by
  rw [← terminal.comp_from (X ↘ Spec (.of R))]; infer_instance

include R in
omit [CompactSpace X] in
lemma affine_intersections_of_affine {ι : Type u} (U : ι → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) :
    ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U) := by
  have := isSeparated_terminal_from R X
  exact fun s hs ↦ IsAffineOpen.finset_inf s hs fun i _ ↦ hU i

include R in
omit [CompactSpace X] in
lemma inf_affine_cover {ι κ : Type u} (U : ι → X.Opens) (V : κ → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V)) :
    ∀ s : Finset (ι × κ), s.Nonempty → IsAffineOpen (s.inf fun (p : ι × κ) ↦ U p.1 ⊓ V p.2) := by
  refine affine_intersections_of_affine R X (fun (p : ι × κ) ↦ U p.1 ⊓ V p.2) fun p ↦ ?_
  have := isSeparated_terminal_from R X
  have hu : IsAffineOpen (U p.1) := by simpa using hU {p.1} (Finset.singleton_nonempty p.1)
  have hv : IsAffineOpen (V p.2) := by simpa using hV {p.2} (Finset.singleton_nonempty p.2)
  exact hu.inf hv

omit [CompactSpace X] [IsSeparated (X ↘ Spec (.of R))] in
lemma iSup_inf_cover {ι κ : Type u} (U : ι → X.Opens) (V : κ → X.Opens)
    (hUcov : ⨆ i, U i = ⊤) (hVcov : ⨆ j, V j = ⊤) : ⨆ p : ι × κ, U p.1 ⊓ V p.2 = ⊤ := by
  refine le_antisymm le_top fun x _ ↦ ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hUcov.symm ▸ trivial : x ∈ ⨆ i, U i)
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hVcov.symm ▸ trivial : x ∈ ⨆ j, V j)
  exact Opens.mem_iSup.mpr ⟨(i, j), hi, hj⟩

abbrev canonCoverIdx : Type u := (X.affineCover.finiteSubcover).I₀
@[expose] def canonCover : canonCoverIdx X → X.Opens := fun i ↦ (X.affineCover.finiteSubcover.f i).opensRange
include R in
lemma canonCover_affine :
    ∀ s : Finset (canonCoverIdx X), s.Nonempty → IsAffineOpen (s.inf (canonCover X)) :=
  affine_intersections_of_affine R X (canonCover X) fun _ ↦ isAffineOpen_opensRange _
lemma canonCover_iSup : ⨆ i, canonCover X i = ⊤ := X.affineCover.finiteSubcover.iSup_opensRange

/-- The unit class `1 ∈ H⁰(X, 𝒪_X)`. -/
@[expose] def cohomologyOne : Cohomology (SheafOfModules.unit X.ringCatSheaf) 0 :=
  cechCohomologyLinearEquiv R X (canonCover X) (canonCover_affine R X) (canonCover_iSup X) 0
    (cechOneHomology (canonCover X) (structureAlgPresheaf R X))

/-- The cup product `H^p(X, 𝒪_X) →ₗ[R] H^q(X, 𝒪_X) →ₗ[R] H^n(X, 𝒪_X)` for `p + q = n`. -/
@[expose] def cohomologyCup (p q n : ℕ) (h : p + q = n) :
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) p) := cohomologyBaseModule R X _ p
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) q) := cohomologyBaseModule R X _ q
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) := cohomologyBaseModule R X _ n
    Cohomology (SheafOfModules.unit X.ringCatSheaf) p →ₗ[R]
      Cohomology (SheafOfModules.unit X.ringCatSheaf) q →ₗ[R]
      Cohomology (SheafOfModules.unit X.ringCatSheaf) n :=
  let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) p) := cohomologyBaseModule R X _ p
  let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) q) := cohomologyBaseModule R X _ q
  let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) := cohomologyBaseModule R X _ n
  let e (k : ℕ) := cechCohomologyLinearEquiv R X (canonCover X) (canonCover_affine R X) (canonCover_iSup X) k
  { toFun := fun u ↦ (e n).toLinearMap.comp
      ((cechCupHomology (canonCover X) (structureAlgPresheaf R X) p q n h
        ((e p).symm u)).comp (e q).symm.toLinearMap)
    map_add' := fun u₁ u₂ ↦ by ext v; simp
    map_smul' := fun r u ↦ by ext v; simp }

/-- Any affine cover `U` computes `cohomologyOne`. -/
theorem cechCohomologyLinearEquiv_one {ι : Type u} (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤) :
    cechCohomologyLinearEquiv R X U hU hcover 0
        (cechOneHomology U (structureAlgPresheaf R X)) = cohomologyOne R X := by
  let V := canonCover X; let W : ι × canonCoverIdx X → X.Opens := fun p ↦ U p.1 ⊓ V p.2
  have hW := inf_affine_cover R X U V hU (canonCover_affine R X)
  have hWcov := iSup_inf_cover X U V hcover (canonCover_iSup X)
  let φ₁ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ U := ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩
  let φ₂ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ V := ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩
  have h1 := cechCohomologyLinearEquiv_refinement R X U W hU hW hcover hWcov φ₁ 0
    (cechOneHomology U (structureAlgPresheaf R X))
  have h2 := cechCohomologyLinearEquiv_refinement R X V W (canonCover_affine R X) hW
    (canonCover_iSup X) hWcov φ₂ 0 (cechOneHomology V (structureAlgPresheaf R X))
  rw [homologyMap_cechComplexMap_cechOneHomology] at h1 h2
  exact h1.symm.trans h2

/-- Any affine cover `U` computes `cohomologyCup`. -/
theorem cechCohomologyLinearEquiv_cup {ι : Type u} (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    {p q n : ℕ} (h : p + q = n)
    (a : (cechAlgebraComplex U (structureAlgPresheaf R X)).homology p)
    (b : (cechAlgebraComplex U (structureAlgPresheaf R X)).homology q) :
    cechCohomologyLinearEquiv R X U hU hcover n
        (cechCupHomology U (structureAlgPresheaf R X) p q n h a b) =
      cohomologyCup R X p q n h
        (cechCohomologyLinearEquiv R X U hU hcover p a)
        (cechCohomologyLinearEquiv R X U hU hcover q b) := by
  let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) p) := cohomologyBaseModule R X _ p
  let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) q) := cohomologyBaseModule R X _ q
  let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) := cohomologyBaseModule R X _ n
  let P := structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)
  let V := canonCover X; let W : ι × canonCoverIdx X → X.Opens := fun p ↦ U p.1 ⊓ V p.2
  have hW := inf_affine_cover R X U V hU (canonCover_affine R X)
  have hWcov := iSup_inf_cover X U V hcover (canonCover_iSup X)
  let φ₁ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ U := ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩
  let φ₂ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ V := ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩
  let eU (k : ℕ) := cechCohomologyLinearEquiv R X U hU hcover k
  let eV (k : ℕ) := cechCohomologyLinearEquiv R X V (canonCover_affine R X) (canonCover_iSup X) k
  let aV := (eV p).symm (eU p a); let bV := (eV q).symm (eU q b)
  have haW : (HomologicalComplex.homologyMap (cechComplexMap P φ₁) p).hom a =
      (HomologicalComplex.homologyMap (cechComplexMap P φ₂) p).hom aV := by
    apply (cechCohomologyLinearEquiv R X W hW hWcov p).injective
    rw [cechCohomologyLinearEquiv_refinement R X U W hU hW hcover hWcov φ₁ p a,
      cechCohomologyLinearEquiv_refinement R X V W (canonCover_affine R X) hW
        (canonCover_iSup X) hWcov φ₂ p aV]
    exact ((eV p).apply_symm_apply (eU p a)).symm
  have hbW : (HomologicalComplex.homologyMap (cechComplexMap P φ₁) q).hom b =
      (HomologicalComplex.homologyMap (cechComplexMap P φ₂) q).hom bV := by
    apply (cechCohomologyLinearEquiv R X W hW hWcov q).injective
    rw [cechCohomologyLinearEquiv_refinement R X U W hU hW hcover hWcov φ₁ q b,
      cechCohomologyLinearEquiv_refinement R X V W (canonCover_affine R X) hW
        (canonCover_iSup X) hWcov φ₂ q bV]
    exact ((eV q).apply_symm_apply (eU q b)).symm
  rw [← cechCohomologyLinearEquiv_refinement R X U W hU hW hcover hWcov φ₁ n _,
    homologyMap_cechComplexMap_cechCupHomology, haW, hbW,
    ← homologyMap_cechComplexMap_cechCupHomology,
    cechCohomologyLinearEquiv_refinement R X V W (canonCover_affine R X) hW
      (canonCover_iSup X) hWcov φ₂ n _]
  rfl

/-- Associativity of `cohomologyCup`. -/
theorem cohomologyCup_assoc {p q r m l n : ℕ} (h₁ : p + q = m) (h₂ : m + r = n)
    (h₃ : q + r = l) (h₄ : p + l = n)
    (u : Cohomology (SheafOfModules.unit X.ringCatSheaf) p)
    (v : Cohomology (SheafOfModules.unit X.ringCatSheaf) q)
    (w : Cohomology (SheafOfModules.unit X.ringCatSheaf) r) :
    cohomologyCup R X m r n h₂ (cohomologyCup R X p q m h₁ u v) w =
      cohomologyCup R X p l n h₄ u (cohomologyCup R X q r l h₃ v w) := by
  let e (k : ℕ) := cechCohomologyLinearEquiv R X (canonCover X) (canonCover_affine R X) (canonCover_iSup X) k
  change (e n) (cechCupHomology _ _ m r n h₂ ((e m).symm ((e m)
      (cechCupHomology _ _ p q m h₁ ((e p).symm u) ((e q).symm v)))) ((e r).symm w)) =
    (e n) (cechCupHomology _ _ p l n h₄ ((e p).symm u) ((e l).symm ((e l)
      (cechCupHomology _ _ q r l h₃ ((e q).symm v) ((e r).symm w)))))
  rw [(e m).symm_apply_apply, (e l).symm_apply_apply, cechCupHomology_assoc]

/-- Graded commutativity of `cohomologyCup` in ALL characteristics (including char 2). -/
theorem cohomologyCup_comm {p q n : ℕ} (h : p + q = n) (h' : q + p = n)
    (u : Cohomology (SheafOfModules.unit X.ringCatSheaf) p)
    (v : Cohomology (SheafOfModules.unit X.ringCatSheaf) q) :
    cohomologyCup R X q p n h' v u = (-1 : ℤ) ^ (p * q) • cohomologyCup R X p q n h u v := by
  let e (k : ℕ) := cechCohomologyLinearEquiv R X (canonCover X) (canonCover_affine R X) (canonCover_iSup X) k
  have hcomm : ∀ W (x y : (structureAlgPresheaf R X).obj W), x * y = y * x := by
    intro W x y
    exact mul_comm (show Γ(X, W.unop) from x) (show Γ(X, W.unop) from y)
  change (e n) (cechCupHomology _ _ q p n h' ((e q).symm v) ((e p).symm u)) =
    (-1 : ℤ) ^ (p * q) • (e n) (cechCupHomology _ _ p q n h ((e p).symm u) ((e q).symm v))
  rw [cechCupHomology_comm hcomm h h', map_zsmul]

@[simp]
theorem cohomologyOne_cup {q : ℕ} (v : Cohomology (SheafOfModules.unit X.ringCatSheaf) q) :
    cohomologyCup R X 0 q q (zero_add q) (cohomologyOne R X) v = v := by
  let e (k : ℕ) := cechCohomologyLinearEquiv R X (canonCover X) (canonCover_affine R X) (canonCover_iSup X) k
  change (e q) (cechCupHomology _ _ 0 q q (zero_add q) ((e 0).symm (e 0 (cechOneHomology _ _)))
    ((e q).symm v)) = v
  rw [(e 0).symm_apply_apply, cechOneHomology_cechCupHomology, (e q).apply_symm_apply]

@[simp]
theorem cohomologyCup_one {p : ℕ} (u : Cohomology (SheafOfModules.unit X.ringCatSheaf) p) :
    cohomologyCup R X p 0 p (add_zero p) u (cohomologyOne R X) = u := by
  let e (k : ℕ) := cechCohomologyLinearEquiv R X (canonCover X) (canonCover_affine R X) (canonCover_iSup X) k
  change (e p) (cechCupHomology _ _ p 0 p (add_zero p) ((e p).symm u)
    ((e 0).symm (e 0 (cechOneHomology _ _)))) = u
  rw [(e 0).symm_apply_apply, cechCupHomology_cechOneHomology, (e p).apply_symm_apply]

theorem cohomologyOne_ne_zero [Nonempty X] : cohomologyOne R X ≠ 0 := by
  intro h0
  let U := canonCover X; let F := structureAlgPresheaf R X
  have h1 : cechOneHomology U F = 0 :=
    (cechCohomologyLinearEquiv R X U (canonCover_affine R X) (canonCover_iSup X) 0).injective
      (by simpa [cohomologyOne] using h0)
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((canonCover_iSup X).symm ▸ trivial : x ∈ ⨆ i, U i)
  have hne : Nonempty (U i) := ⟨⟨x, hi⟩⟩
  have hnt : Nontrivial Γ(X, U i) := X.component_nontrivial _
  let K := cechAlgebraComplex U F
  let z := K.moduleCatCyclesMk (cechOne U F) 1 (by simp) d_cechOne
  have hto : K.toCycles 0 0 = 0 := by
    rw [← cancel_mono (K.iCycles 0), K.toCycles_i, zero_comp]
    exact K.shape 0 0 (by simp)
  let πinv : K.homology 0 ⟶ K.cycles 0 :=
    (K.homologyIsCokernel 0 (j := 0) (by simp)).desc
      (CokernelCofork.ofπ (𝟙 (K.cycles 0)) (by rw [hto, zero_comp]))
  have hπ : K.homologyπ 0 ≫ πinv = 𝟙 (K.cycles 0) :=
    (K.homologyIsCokernel 0 (j := 0) (by simp)).fac _ WalkingParallelPair.one
  have hz : z = 0 := by
    have hz1 : (K.homologyπ 0).hom z = 0 := by simpa [cechOneHomology_def, K, z] using h1
    have hz2 := congrArg (fun u ↦ πinv.hom u) hz1
    rw [map_zero, ← ModuleCat.comp_apply, hπ, ModuleCat.id_apply] at hz2
    exact hz2
  have hcech : cechOne U F = 0 := by
    simpa [K, z] using congrArg (fun c ↦ (K.iCycles 0).hom c) hz
  have hcomp := congrArg (cechComponent (fun _ ↦ i)) hcech
  rw [cechComponent_cechOne, map_zero] at hcomp
  change (1 : Γ(X, ∏ᶜ fun _ : Fin 1 ↦ U i)) = 0 at hcomp
  let φ : Γ(X, ∏ᶜ fun _ : Fin 1 ↦ U i) →+* Γ(X, U i) :=
    (X.presheaf.map (Pi.lift fun _ : Fin 1 ↦ 𝟙 (U i)).op).hom
  have h10 : φ 1 = φ 0 := congrArg φ hcomp
  rw [map_one, map_zero] at h10
  exact one_ne_zero h10

end CupProduct

end Lib.HilbertModularForms.Geometry.Crystalline