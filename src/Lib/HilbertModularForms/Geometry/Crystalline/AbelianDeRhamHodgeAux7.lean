module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianDeRhamHodgeAux1
public import Lib.HilbertModularForms.Geometry.Crystalline.DeRhamCechIso
public import Lib.HilbertModularForms.Geometry.Crystalline.HodgeFiltrationSeq
public import Mathlib.Order.CompletePartialOrder
public import TauCeti.Topology.Sheaves.Cech.Pullback
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianDeRhamHodgeAux2
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianOmegaPullbackAux2
import Lib.HilbertModularForms.Geometry.Crystalline.DeRhamPullbackAux
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Tactic.Lemma

/-!
# Auxiliary Lemmas for Char-2-Safe Degree-1 Hodge Degeneration (Part 7)

Universe-lifted covers `uCov`, the degree-1 injectivity `hodge_injective_deg1`, the presheaf
pullback `evalPresheafPullback`, the row-to-Čech comparison `rowToCech`, and its pullback
compatibility `rowToCech_pullback`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules MonoidalCategory
open CartesianMonoidalCategory MonObj
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

abbrev uCov {X : Scheme.{u}} {N : ℕ} (U : Fin N → X.Opens) : ULift.{u} (Fin N) → X.Opens :=
  fun i ↦ U i.down

lemma uCov_aff {X : Scheme.{u}} {N : ℕ} {U : Fin N → X.Opens}
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (s : Finset (ULift.{u} (Fin N))) (hs : s.Nonempty) : IsAffineOpen (s.inf (uCov U)) := by
  simpa [uCov, Finset.inf_image, Function.comp_def] using hU (s.image ULift.down) (hs.image _)

lemma uCov_sup {X : Scheme.{u}} {N : ℕ} {U : Fin N → X.Opens} (hc : ⨆ i, U i = ⊤) :
    ⨆ i, uCov U i = ⊤ :=
  le_antisymm le_top (hc ▸ iSup_le fun i ↦ le_iSup (uCov U) ⟨i⟩)

theorem hodge_injective_deg1 (R : Type u) [CommRing R]
    (A : AbelianScheme (Spec (.of R))) {N : ℕ} (U : Fin N → A.toScheme.Opens)
    (hcover : ⨆ i, U i = ⊤)
    (h0 : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (unitMod A.toScheme) 0) :=
        cohomologyBaseModule R A.toScheme (unitMod A.toScheme) 0
      Nonempty (Cohomology (unitMod A.toScheme) 0 ≃ₗ[R] R)) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    Function.Injective
      ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) 1).map
        (hodgeFiltrationShortComplex R A.toScheme U).f) := by
  let X := A.toScheme; let _ : X.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  have hAppTop : IsIso A.toOver.hom.appTop := isIso_appTop_abelian_of_h0 A h0
  let S := hodgeFiltrationShortComplex R X U; have hS : S.ShortExact := HomologicalComplex₂.rowsSuccUpShortComplex_shortExact _
  let K := cechDeRhamBicomplex R X U
  have hg_surj : Function.Surjective
      ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) 0).map S.g).hom := by
    intro z; obtain ⟨c, rfl⟩ := S.X₃.moduleCat_homologyπ_surjective 0 z
    let c₀ : (K.X 0).X 0 := (S.X₃.iCycles 0).hom c
    have hc_ker : ((cechDeRhamDelta R X U 0).f 0).hom c₀ = 0 := by
      change (S.X₃.iCycles 0 ≫ S.X₃.d 0 1).hom c = 0; rw [S.X₃.iCycles_d]; rfl
    let F0 : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨(unitMod X).presheaf, (unitMod X).isSheaf⟩
    let toR (V : X.Opens) : (affineDeRhamComplex R X V).X 0 →+ F0.obj.obj (op V) :=
      (letI := sectionsAlgebraOver R X V; exteriorPower.zeroEquiv Γ(X, V) Ω[Γ(X, V)⁄R]).toAddMonoidHom
    obtain ⟨f, hf, -⟩ := glueRowQGen X U hcover 0 F0 toR (fun {V₁ V₂} h x ↦ by
      let _ := sectionsAlgebraOver R X V₁; let _ := sectionsAlgebraOver R X V₂
      exact (congrArg (toR V₂) (TauCeti.DeRham.complexMap_f_apply (sectionsResAlgHom R X h) 0 x)).trans
        (TauCeti.DeRham.zeroEquiv_pullback (sectionsResAlgHom R X h) x)) c₀ hc_ker
    have heqBase : (X.baseRingToStructurePresheaf R).app (op ⊤) = (Scheme.ΓSpecIso (.of R)).inv ≫ A.toOver.hom.appTop := by
      rw [Scheme.baseRingToStructurePresheaf_app_top]
      exact CommRingCat.hom_ext (RingHom.ext fun r ↦ Scheme.Modules.baseRingToGlobalSections_apply R X r)
    have : IsIso ((X.baseRingToStructurePresheaf R).app (op ⊤)) := by rw [heqBase]; infer_instance
    obtain ⟨r, hr⟩ := (ConcreteCategory.bijective_of_isIso ((X.baseRingToStructurePresheaf R).app (op ⊤))).2 (f : Γ(X, ⊤))
    let ι0 : (K.X 0).X 0 ⟶ (K.total (.up ℕ)).X 0 := K.ιTotal (.up ℕ) 0 0 0 (zero_add 0)
    have hy_vert : ((K.X 0).d 0 1).hom c₀ = 0 := by
      refine col_ext (p := 0) (q := 1) fun σ ↦ ?_; erw [_root_.map_zero]
      have hcomm : (colProj (U := U) 0 1 σ).hom (((K.X 0).d 0 1).hom c₀) =
          ((affineDeRhamComplex R X (tupleOpen U σ)).d 0 1).hom ((colProj (U := U) 0 0 σ).hom c₀) :=
        ConcreteCategory.congr_hom ((Pi.π (fun τ ↦ affineDeRhamComplex R X (tupleOpen U τ)) σ).comm 0 1).symm c₀
      rw [hcomm]; let _ := sectionsAlgebraOver R X (tupleOpen U σ); let r₀ : R := r
      have htop_r : F0.obj.map (tupleOpen U σ).leTop.op f = ((X.baseRingToStructurePresheaf R).app (op (tupleOpen U σ))).hom r := by
        rw [← hr]; exact (congrArg (fun φ : CommRingCat.of R ⟶ _ ↦ φ.hom r)
          ((X.baseRingToStructurePresheaf R).naturality (tupleOpen U σ).leTop.op)).symm
      rw [(exteriorPower.zeroEquiv Γ(X, tupleOpen U σ) Ω[Γ(X, tupleOpen U σ)⁄R]).injective
        ((glueRowQGen_sigma U 0 F0 toR c₀ f hf σ).trans (htop_r.trans
          (LinearEquiv.apply_symm_apply (exteriorPower.zeroEquiv Γ(X, tupleOpen U σ) Ω[Γ(X, tupleOpen U σ)⁄R]) _).symm))]
      exact TauCeti.DeRham.d_algebraMap r₀
    have hy_ker : (S.X₂.d 0 1).hom (ι0.hom c₀) = 0 := by
      change ((K.total (.up ℕ)).d 0 1).hom (ι0.hom c₀) = 0; rw [K.total_d (.up ℕ) 0 1]
      have h1 : ι0 ≫ K.D₁ (.up ℕ) 0 1 = (1 : ℤˣ) • ((K.d 0 1).f 0 ≫ K.ιTotal (.up ℕ) 1 0 1 rfl) := by
        rw [K.ι_D₁ (.up ℕ) 0 1 0 0 rfl, K.d₁_eq (.up ℕ) (ComplexShape.up_mk 0 1 rfl) 0 1 rfl]; rfl
      have h2 : ι0 ≫ K.D₂ (.up ℕ) 0 1 = (1 : ℤˣ) • (((K.X 0).d 0 1) ≫ K.ιTotal (.up ℕ) 0 1 1 rfl) := by
        rw [K.ι_D₂ (.up ℕ) 0 1 0 0 rfl, K.d₂_eq (.up ℕ) 0 (ComplexShape.up_mk 0 1 rfl) 1 rfl]; rfl
      change (ι0 ≫ K.D₁ (.up ℕ) 0 1).hom c₀ + (ι0 ≫ K.D₂ (.up ℕ) 0 1).hom c₀ = 0
      rw [h1, h2, one_smul, one_smul, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
      erw [hc_ker, hy_vert, _root_.map_zero, _root_.map_zero, add_zero]
    refine ⟨(K.total (.up ℕ)).homologyπ 0 ((K.total (.up ℕ)).moduleCatCyclesMk (ι0.hom c₀) 1
      ((ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk 0 1 rfl)) hy_ker), ?_⟩
    erw [HomologicalComplex.homologyFunctor_map, HomologicalComplex.moduleCat_homologyMap_homologyπ]
    congr 1; apply S.X₃.moduleCat_iCycles_injective
    erw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, HomologicalComplex.iCycles_moduleCatCyclesMk,
      ← ConcreteCategory.comp_apply]
    dsimp only [S, hodgeFiltrationShortComplex, ι0]
    erw [HomologicalComplex₂.ιTotal_rowZeroUpπ_f_zero K 0 0 (zero_add 0)]; rfl
  exact (ModuleCat.mono_iff_injective _).mp
    ((hS.homology_exact₁ 0 1 rfl).mono_g ((hS.homology_exact₃ 0 1 rfl).epi_f_iff.mp ((ModuleCat.epi_iff_surjective _).mpr hg_surj)))

def evalPresheafPullback (R : Type u) [CommRing R] {X P : Scheme.{u}}
    [X.Over (Spec (.of R))] [P.Over (Spec (.of R))] (g : P ⟶ X) [g.IsOver (Spec (.of R))] (q : ℕ) :
    (affineDeRhamPresheaf R X ⋙ HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) q) ⟶
      (TopCat.Presheaf.pushforward (ModuleCat.{u} R) g.base).obj
        (affineDeRhamPresheaf R P ⋙ HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) q) where
  app _ := (affineDeRhamPullback R g le_rfl).f q
  naturality V₁ V₂ h := by
    let _ := sectionsAlgebraOver R X V₁.unop; let _ := sectionsAlgebraOver R X V₂.unop
    let _ := sectionsAlgebraOver R P (g ⁻¹ᵁ V₁.unop); let _ := sectionsAlgebraOver R P (g ⁻¹ᵁ V₂.unop)
    have ha : (sectionsResAlgHom R P (g.preimage_mono h.unop.le)).comp (sectionsPullbackAlgHom R g le_rfl) =
        (sectionsPullbackAlgHom R g le_rfl).comp (sectionsResAlgHom R X h.unop.le) := by
      ext x; change (g.appLE _ _ le_rfl ≫ P.presheaf.map _).hom x = (X.presheaf.map _ ≫ g.appLE _ _ le_rfl).hom x
      rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    have hnat : affineDeRhamPullback R g (le_rfl : g ⁻¹ᵁ V₁.unop ≤ g ⁻¹ᵁ V₁.unop) ≫
          affineDeRhamRestriction R P (g.preimage_mono h.unop.le) =
        affineDeRhamRestriction R X h.unop.le ≫ affineDeRhamPullback R g (le_rfl : g ⁻¹ᵁ V₂.unop ≤ g ⁻¹ᵁ V₂.unop) := by
      dsimp only [affineDeRhamPullback, affineDeRhamRestriction]
      erw [← TauCeti.DeRham.complexMap_comp, ← TauCeti.DeRham.complexMap_comp, ha]
    exact (congrArg (fun φ : affineDeRhamComplex R X _ ⟶ affineDeRhamComplex R P _ ↦ φ.f q) hnat).symm

def rowToCech (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {N : ℕ} (U : Fin N → X.Opens) (q : ℕ) :
    ((HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) q).mapHomologicalComplex (.up ℕ)).obj (cechDeRhamBicomplex R X U) ⟶
      (cechComplexFunctor (uCov U)).obj (affineDeRhamPresheaf R X ⋙ HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) q) :=
  ((HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) q).mapHomologicalComplex (.up ℕ)).map (cechDeRhamBicomplexIso R X U).hom ≫
    (evalStrictMonoIso (uCov U) (affineDeRhamPresheaf R X) q).hom ≫ (fromStrictMonoCechComplex (uCov U)).app _

instance (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {N : ℕ} (U : Fin N → X.Opens) (q : ℕ) : QuasiIso (rowToCech R X U q) := by dsimp only [rowToCech]; infer_instance

private lemma fromStrictMono_app_f_π_eq {R : Type u} [CommRing R] {X : Scheme.{u}}
    {N : ℕ} (U : ULift.{u} (Fin N) → X.Opens) (F : X.Opensᵒᵖ ⥤ ModuleCat.{u} R)
    (p : ℕ) {b : Fin (p + 1) → ULift.{u} (Fin N)} (hb : Function.Injective b)
    (a : {a : Fin (p + 1) → ULift.{u} (Fin N) // StrictMono a})
    (ha : a = ⟨b ∘ Tuple.sort b, Tuple.strictMono_comp_sort hb⟩) :
    ((fromStrictMonoCechComplex U).app F).f p ≫ (cechXIso U F p).hom ≫ Pi.π _ b =
      (-1 : ℤ) ^ (Finset.univ.inversions b).card •
        (strictMonoCechComplexπ U F a ≫
          F.map (eqToHom (congrArg (fun a' : {a : Fin (p + 1) → ULift.{u} (Fin N) // StrictMono a} ↦
            op (∏ᶜ fun j ↦ U (a'.1 j))) ha) ≫
            (Pi.lift fun j ↦ Pi.π (fun j ↦ U (b j)) (Tuple.sort b j)).op)) := by
  subst ha
  rw [eqToHom_refl, Category.id_comp]
  exact (_ ≫= cechXIso_hom_π U F p b).trans (fromStrictMonoCechComplex_app_f_π U F p hb)

private lemma rowToCech_pullback_left {R : Type u} [CommRing R] {X P : Scheme.{u}}
    [X.Over (Spec (.of R))] [P.Over (Spec (.of R))] (g : P ⟶ X) [g.IsOver (Spec (.of R))]
    {N : ℕ} (U : Fin N → X.Opens) (q : ℕ) :
    let V : Fin N → P.Opens := fun i ↦ g ⁻¹ᵁ U i
    let E_Q := (HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) q).mapHomologicalComplex (.up ℕ)
    E_Q.map (cechDeRhamBicomplexPullback R g U V id (fun _ ↦ le_rfl)) ≫ rowToCech R P V q =
      rowToCech R X U q ≫ g.base.cechComplexPullback (uCov U) (evalPresheafPullback R g q) := by
  classical
  intro V E_Q
  let evalQ := HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) q
  let P_X := affineDeRhamPresheaf R X ⋙ evalQ
  let P_P := affineDeRhamPresheaf R P ⋙ evalQ
  ext p : 1
  rw [← cancel_mono (cechXIso (uCov V) P_P p).hom]
  refine Pi.hom_ext _ _ fun b ↦ ?_
  dsimp only [rowToCech]; simp only [HomologicalComplex.comp_f, Category.assoc]
  have hRπ : (g.base.cechComplexPullback (uCov U) (evalPresheafPullback R g q)).f p ≫
      (cechXIso (uCov V) P_P p).hom ≫ Pi.π _ b =
      (cechXIso (uCov U) P_X p).hom ≫ Pi.π _ b ≫ (evalPresheafPullback R g q).app (op (∏ᶜ fun j ↦ uCov U (b j))) ≫
        P_P.map (inv (piComparison (TopologicalSpace.Opens.map g.base) fun j ↦ uCov U (b j))).op :=
    (_ ≫= cechXIso_hom_π (uCov V) P_P p b).trans
      ((g.base.cechComplexPullback_f_π (uCov U) (evalPresheafPullback R g q) p b).trans
        ((cechXIso_hom_π (uCov U) P_X p b).symm =≫ _))
  rw [hRπ]
  by_cases hb : Function.Injective b
  · let σ : OrderedTuple N p := ⟨fun j ↦ (b (Tuple.sort b j)).down, fun _ _ hij ↦ Tuple.strictMono_comp_sort hb hij⟩
    let ord := orderedTupleULiftEquiv.{u} N p σ
    have hord : ord = ⟨b ∘ Tuple.sort b, Tuple.strictMono_comp_sort hb⟩ := rfl
    let resP := P_P.map (eqToHom (congrArg (fun a' : {a : Fin (p + 1) → ULift.{u} (Fin N) // StrictMono a} ↦
      op (∏ᶜ fun j ↦ uCov V (a'.1 j))) hord) ≫ (Pi.lift fun j ↦ Pi.π (fun j ↦ uCov V (b j)) (Tuple.sort b j)).op)
    let resX := P_X.map (eqToHom (congrArg (fun a' : {a : Fin (p + 1) → ULift.{u} (Fin N) // StrictMono a} ↦
      op (∏ᶜ fun j ↦ uCov U (a'.1 j))) hord) ≫ (Pi.lift fun j ↦ Pi.π (fun j ↦ uCov U (b j)) (Tuple.sort b j)).op)
    have hLπ : ((fromStrictMonoCechComplex (uCov V)).app P_P).f p ≫
        (cechXIso (uCov V) P_P p).hom ≫ Pi.π _ b =
        (-1 : ℤ) ^ (Finset.univ.inversions b).card • (strictMonoCechComplexπ (uCov V) P_P ord ≫ resP) :=
      fromStrictMono_app_f_π_eq (uCov V) P_P p hb ord hord
    have hRπ1 : ((fromStrictMonoCechComplex (uCov U)).app P_X).f p ≫
        (cechXIso (uCov U) P_X p).hom ≫ Pi.π _ b =
        (-1 : ℤ) ^ (Finset.univ.inversions b).card • (strictMonoCechComplexπ (uCov U) P_X ord ≫ resX) :=
      fromStrictMono_app_f_π_eq (uCov U) P_X p hb ord hord
    let eqP := (affineDeRhamPresheaf R P).map (eqToHom (congrArg Opposite.op (tupleOpen_eq_pi P V σ).symm))
    let eqX := (affineDeRhamPresheaf R X).map (eqToHom (congrArg Opposite.op (tupleOpen_eq_pi X U σ).symm))
    have hpiP := congrArg evalQ.map (cechDeRhamBicomplexIso_hom_f_π R P V p σ)
    have hpiX := congrArg evalQ.map (cechDeRhamBicomplexIso_hom_f_π R X U p σ)
    simp only [Functor.map_comp] at hpiP hpiX
    have hevP : (evalStrictMonoIso (uCov V) (affineDeRhamPresheaf R P) q).hom.f p ≫ strictMonoCechComplexπ (uCov V) P_P ord =
        evalQ.map (strictMonoCechComplexπ (uCov V) (affineDeRhamPresheaf R P) ord) :=
      evalStrictMonoIso_hom_f_π (uCov V) (affineDeRhamPresheaf R P) q p ord
    have hevX : (evalStrictMonoIso (uCov U) (affineDeRhamPresheaf R X) q).hom.f p ≫ strictMonoCechComplexπ (uCov U) P_X ord =
        evalQ.map (strictMonoCechComplexπ (uCov U) (affineDeRhamPresheaf R X) ord) :=
      evalStrictMonoIso_hom_f_π (uCov U) (affineDeRhamPresheaf R X) q p ord
    have hLHS : (E_Q.map (cechDeRhamBicomplexPullback R g U V id (fun _ ↦ le_rfl))).f p ≫
          (E_Q.map (cechDeRhamBicomplexIso R P V).hom).f p ≫ (evalStrictMonoIso (uCov V) (affineDeRhamPresheaf R P) q).hom.f p ≫
          ((fromStrictMonoCechComplex (uCov V)).app P_P).f p ≫ (cechXIso (uCov V) P_P p).hom ≫ Pi.π _ b =
        (-1 : ℤ) ^ (Finset.univ.inversions b).card • (evalQ.map (cechDeRhamColPullback R g U V id (fun _ ↦ le_rfl) p ≫
          Pi.π (fun σ' ↦ affineDeRhamComplex R P (tupleOpen V σ')) σ) ≫ evalQ.map eqP ≫ resP) := by
      rw [hLπ, Preadditive.comp_zsmul, Preadditive.comp_zsmul, Preadditive.comp_zsmul]
      refine congrArg ((-1 : ℤ) ^ (Finset.univ.inversions b).card • ·) ?_
      rw [← Category.assoc _ (strictMonoCechComplexπ (uCov V) P_P ord) resP, hevP]
      change (E_Q.map (cechDeRhamBicomplexPullback R g U V id (fun _ ↦ le_rfl))).f p ≫
        (evalQ.map ((cechDeRhamBicomplexIso R P V).hom.f p) ≫ evalQ.map (strictMonoCechComplexπ (uCov V) (affineDeRhamPresheaf R P) ord)) ≫ resP = _
      rw [hpiP]; erw [evalQ.map_comp]; rw [Category.assoc]; erw [← Category.assoc ((E_Q.map _).f p), ← evalQ.map_comp]
    have hRHS : (E_Q.map (cechDeRhamBicomplexIso R X U).hom).f p ≫ (evalStrictMonoIso (uCov U) (affineDeRhamPresheaf R X) q).hom.f p ≫
          ((fromStrictMonoCechComplex (uCov U)).app P_X).f p ≫ (cechXIso (uCov U) P_X p).hom ≫ Pi.π _ b ≫
          (evalPresheafPullback R g q).app (op (∏ᶜ fun j ↦ uCov U (b j))) ≫
          P_P.map (inv (piComparison (TopologicalSpace.Opens.map g.base) fun j ↦ uCov U (b j))).op =
        (-1 : ℤ) ^ (Finset.univ.inversions b).card • (evalQ.map (Pi.π (fun σ' ↦ affineDeRhamComplex R X (tupleOpen U σ')) σ) ≫
          evalQ.map eqX ≫ resX ≫ (evalPresheafPullback R g q).app (op (∏ᶜ fun j ↦ uCov U (b j))) ≫
          P_P.map (inv (piComparison (TopologicalSpace.Opens.map g.base) fun j ↦ uCov U (b j))).op) := by
      rw [← Category.assoc _ _ ((evalPresheafPullback R g q).app _ ≫ _), ← Category.assoc (((fromStrictMonoCechComplex (uCov U)).app P_X).f p),
        hRπ1, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Preadditive.comp_zsmul]
      refine congrArg ((-1 : ℤ) ^ (Finset.univ.inversions b).card • ·) ?_
      rw [Category.assoc (strictMonoCechComplexπ (uCov U) P_X ord) resX, ← Category.assoc _ (strictMonoCechComplexπ (uCov U) P_X ord), hevX,
        ← Category.assoc _ (evalQ.map (strictMonoCechComplexπ (uCov U) (affineDeRhamPresheaf R X) ord))]
      change (evalQ.map ((cechDeRhamBicomplexIso R X U).hom.f p) ≫ evalQ.map (strictMonoCechComplexπ (uCov U) (affineDeRhamPresheaf R X) ord)) ≫ _ = _
      rw [hpiX]; erw [evalQ.map_comp]; rfl
    rw [hLHS, hRHS]; refine congrArg ((-1 : ℤ) ^ (Finset.univ.inversions b).card • ·) ?_
    have hid : Function.Injective (id ∘ σ.1) := fun _ _ h ↦ σ.2.injective h
    have hsort : (⟨(id ∘ σ.1) ∘ Tuple.sort (id ∘ σ.1), Tuple.strictMono_comp_sort hid⟩ : OrderedTuple N p) = σ := by
      apply Subtype.ext; funext k
      exact congrArg (fun (e : Equiv.Perm (Fin (p + 1))) ↦ σ.1 (e k))
        ((Tuple.strictMono_comp_perm_iff_sort_eq hid (Equiv.refl _)).mp σ.2)
    have hle_pull : tupleOpen V σ ≤ g ⁻¹ᵁ tupleOpen U σ :=
      (tupleOpen_le_preimage_sorted g U V id (fun _ ↦ le_rfl) σ hid).trans
        (le_of_eq (congrArg (fun τ ↦ g ⁻¹ᵁ tupleOpen U τ) hsort))
    have hpull : cechDeRhamColPullback R g U V id (fun _ ↦ le_rfl) p ≫
          Pi.π (fun σ' ↦ affineDeRhamComplex R P (tupleOpen V σ')) σ =
        Pi.π (fun σ' ↦ affineDeRhamComplex R X (tupleOpen U σ')) σ ≫ affineDeRhamPullback R g hle_pull := by
      dsimp only [cechDeRhamColPullback]; erw [Pi.lift_comp_π]
      have hinv0 : (Finset.inversions (id ∘ σ.1) Finset.univ).card = 0 := by
        rw [Finset.inversions_eq_empty_of_monotone (show Monotone (id ∘ σ.1) from σ.2.monotone), Finset.card_empty]
      simp only [hid, ↓reduceDIte, hinv0, pow_zero, one_zsmul]
      have heq_sub : ∀ (τ₁ τ₂ : OrderedTuple N p) (_ : τ₁ = τ₂)
          (h1 : tupleOpen V σ ≤ g ⁻¹ᵁ tupleOpen U τ₁) (h2 : tupleOpen V σ ≤ g ⁻¹ᵁ tupleOpen U τ₂),
          Pi.π (fun σ' ↦ affineDeRhamComplex R X (tupleOpen U σ')) τ₁ ≫ affineDeRhamPullback R g h1 =
            Pi.π (fun σ' ↦ affineDeRhamComplex R X (tupleOpen U σ')) τ₂ ≫ affineDeRhamPullback R g h2 := by
        intro τ₁ τ₂ h12 h1 h2; subst h12; rfl
      exact heq_sub _ σ hsort _ hle_pull
    rw [hpull]; erw [evalQ.map_comp]; rw [Category.assoc]; congr 1
    have hleP : (∏ᶜ fun j ↦ uCov V (b j)) ≤ tupleOpen V σ :=
      (leOfHom (Pi.lift fun j ↦ Pi.π (fun j ↦ uCov V (b j)) (Tuple.sort b j))).trans (tupleOpen_eq_pi P V σ).le
    have hleX : (∏ᶜ fun j ↦ uCov U (b j)) ≤ tupleOpen U σ :=
      (leOfHom (Pi.lift fun j ↦ Pi.π (fun j ↦ uCov U (b j)) (Tuple.sort b j))).trans (tupleOpen_eq_pi X U σ).le
    have hresP : evalQ.map eqP ≫ resP = (affineDeRhamRestriction R P hleP).f q := by
      dsimp only [eqP, resP, P_P, evalQ, Functor.comp_map]
      rw [← evalQ.map_comp, ← (affineDeRhamPresheaf R P).map_comp]
      exact congrArg (fun f ↦ ((affineDeRhamPresheaf R P).map f).f q) (Subsingleton.elim _ (homOfLE hleP).op)
    have hresX : evalQ.map eqX ≫ resX = (affineDeRhamRestriction R X hleX).f q := by
      dsimp only [eqX, resX, P_X, evalQ, Functor.comp_map]
      rw [← evalQ.map_comp, ← (affineDeRhamPresheaf R X).map_comp]
      exact congrArg (fun f ↦ ((affineDeRhamPresheaf R X).map f).f q) (Subsingleton.elim _ (homOfLE hleX).op)
    have hinvP : P_P.map (inv (piComparison (TopologicalSpace.Opens.map g.base) fun j ↦ uCov U (b j))).op =
        (affineDeRhamRestriction R P (leOfHom (inv (piComparison (TopologicalSpace.Opens.map g.base)
          fun j ↦ uCov U (b j))))).f q := by
      dsimp only [P_P, evalQ]
      exact congrArg (fun f ↦ ((affineDeRhamPresheaf R P).map f).f q)
        (Subsingleton.elim _ (homOfLE (leOfHom (inv (piComparison (TopologicalSpace.Opens.map g.base) fun j ↦ uCov U (b j))))).op)
    erw [hresP, ← Category.assoc (evalQ.map eqX), hresX, hinvP]
    dsimp only [evalQ, evalPresheafPullback, P_P, P_X]
    erw [HomologicalComplex.eval_map, ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f,
      ← HomologicalComplex.comp_f]
    refine congrArg (fun (ψ : affineDeRhamComplex R X (tupleOpen U σ) ⟶
        affineDeRhamComplex R P (∏ᶜ fun j ↦ uCov V (b j))) ↦ ψ.f q) ?_
    let _ := sectionsAlgebraOver R X (tupleOpen U σ); let _ := sectionsAlgebraOver R X (∏ᶜ fun j ↦ uCov U (b j))
    let _ := sectionsAlgebraOver R P (tupleOpen V σ); let _ := sectionsAlgebraOver R P (∏ᶜ fun j ↦ uCov V (b j))
    let _ := sectionsAlgebraOver R P (g ⁻¹ᵁ ∏ᶜ fun j ↦ uCov U (b j))
    have ha : (sectionsResAlgHom R P hleP).comp (sectionsPullbackAlgHom R g hle_pull) =
        (sectionsResAlgHom R P (leOfHom (inv (piComparison (TopologicalSpace.Opens.map g.base)
          fun j ↦ uCov U (b j))))).comp ((sectionsPullbackAlgHom R g le_rfl).comp (sectionsResAlgHom R X hleX)) := by
      ext x
      change (g.appLE _ _ hle_pull ≫ P.presheaf.map _).hom x =
        (X.presheaf.map _ ≫ g.appLE _ _ le_rfl ≫ P.presheaf.map _).hom x
      rw [Scheme.Hom.appLE_map, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    dsimp only [affineDeRhamPullback, affineDeRhamRestriction]
    erw [← TauCeti.DeRham.complexMap_comp, ← TauCeti.DeRham.complexMap_comp,
      ← TauCeti.DeRham.complexMap_comp, ha]; rfl
  · have hLπ0 : ((fromStrictMonoCechComplex (uCov V)).app P_P).f p ≫
        (cechXIso (uCov V) P_P p).hom ≫ Pi.π _ b = 0 :=
      (_ ≫= cechXIso_hom_π (uCov V) P_P p b).trans
        (fromStrictMonoCechComplex_app_f_π_of_not_injective (uCov V) P_P p hb)
    have hRπ0 : ((fromStrictMonoCechComplex (uCov U)).app P_X).f p ≫
        (cechXIso (uCov U) P_X p).hom ≫ Pi.π _ b = 0 :=
      (_ ≫= cechXIso_hom_π (uCov U) P_X p b).trans
        (fromStrictMonoCechComplex_app_f_π_of_not_injective (uCov U) P_X p hb)
    rw [hLπ0, comp_zero, comp_zero, comp_zero, reassoc_of% hRπ0, zero_comp, comp_zero, comp_zero]

private lemma rowToCech_pullback_right {R : Type u} [CommRing R] (P : Scheme.{u}) [P.Over (Spec (.of R))]
    {N L : ℕ} (V : Fin N → P.Opens) (W : Fin L → P.Opens) (τ : Fin L → Fin N)
    (hτV : ∀ l, W l ≤ (𝟙 P) ⁻¹ᵁ V (τ l)) (q : ℕ) :
    let evalQ := HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) q
    let P_P := affineDeRhamPresheaf R P ⋙ evalQ
    let E_Q := evalQ.mapHomologicalComplex (.up ℕ)
    let φ' : FormalCoproduct.mk _ (uCov W) ⟶ FormalCoproduct.mk _ (uCov V) :=
      ⟨fun l ↦ ⟨τ l.down⟩, fun l ↦ homOfLE (hτV l.down)⟩
    HomologicalComplex.homologyMap (E_Q.map (cechDeRhamBicomplexPullback R (𝟙 P) V W τ hτV)) 1 ≫
        HomologicalComplex.homologyMap (rowToCech R P W q) 1 =
      HomologicalComplex.homologyMap (rowToCech R P V q) 1 ≫ HomologicalComplex.homologyMap (cechComplexMap P_P φ') 1 := by
  intro evalQ P_P E_Q φ'
  have hpb := congrArg E_Q.map (cechDeRhamBicomplexIso_pullback R P V W τ hτV)
  simp only [Functor.map_comp] at hpb
  have h1 : E_Q.map (cechDeRhamBicomplexPullback R (𝟙 P) V W τ hτV) ≫
        E_Q.map (cechDeRhamBicomplexIso R P W).hom ≫ (evalStrictMonoIso (uCov W) (affineDeRhamPresheaf R P) q).hom =
      E_Q.map (cechDeRhamBicomplexIso R P V).hom ≫ (evalStrictMonoIso (uCov V) (affineDeRhamPresheaf R P) q).hom ≫
        (fromStrictMonoCechComplex (uCov V)).app P_P ≫ cechComplexMap P_P φ' ≫
        (toStrictMonoCechComplex (uCov W)).app P_P := by
    have hfrom := evalStrictMonoIso_from (uCov V) (affineDeRhamPresheaf R P) q
    have hto := evalStrictMonoIso_to (uCov W) (affineDeRhamPresheaf R P) q
    have hmap := CategoryTheory.cechComplexFunctorMapIso_hom_app_comp_cechComplexMap
      (uCov W) evalQ (affineDeRhamPresheaf R P) φ'
    calc E_Q.map (cechDeRhamBicomplexPullback R (𝟙 P) V W τ hτV) ≫
          E_Q.map (cechDeRhamBicomplexIso R P W).hom ≫ (evalStrictMonoIso (uCov W) (affineDeRhamPresheaf R P) q).hom
        = (E_Q.map (cechDeRhamBicomplexPullback R (𝟙 P) V W τ hτV) ≫
            E_Q.map (cechDeRhamBicomplexIso R P W).hom) ≫ (evalStrictMonoIso (uCov W) (affineDeRhamPresheaf R P) q).hom :=
          (Category.assoc _ _ _).symm
      _ = (E_Q.map (cechDeRhamBicomplexIso R P V).hom ≫ E_Q.map ((fromStrictMonoCechComplex (uCov V)).app (affineDeRhamPresheaf R P)) ≫
            E_Q.map (cechComplexMap (affineDeRhamPresheaf R P) φ') ≫ E_Q.map ((toStrictMonoCechComplex (uCov W)).app (affineDeRhamPresheaf R P))) ≫
            (evalStrictMonoIso (uCov W) (affineDeRhamPresheaf R P) q).hom := by rw [hpb]
      _ = E_Q.map (cechDeRhamBicomplexIso R P V).hom ≫ E_Q.map ((fromStrictMonoCechComplex (uCov V)).app (affineDeRhamPresheaf R P)) ≫
            E_Q.map (cechComplexMap (affineDeRhamPresheaf R P) φ') ≫
            (E_Q.map ((toStrictMonoCechComplex (uCov W)).app (affineDeRhamPresheaf R P)) ≫ (evalStrictMonoIso (uCov W) (affineDeRhamPresheaf R P) q).hom) := by
          simp only [Category.assoc]
      _ = E_Q.map (cechDeRhamBicomplexIso R P V).hom ≫ E_Q.map ((fromStrictMonoCechComplex (uCov V)).app (affineDeRhamPresheaf R P)) ≫
            (E_Q.map (cechComplexMap (affineDeRhamPresheaf R P) φ') ≫ (cechComplexFunctorMapIso (uCov W) evalQ).hom.app (affineDeRhamPresheaf R P)) ≫
            (toStrictMonoCechComplex (uCov W)).app P_P := by rw [← hto]; rfl
      _ = E_Q.map (cechDeRhamBicomplexIso R P V).hom ≫
            (E_Q.map ((fromStrictMonoCechComplex (uCov V)).app (affineDeRhamPresheaf R P)) ≫ (cechComplexFunctorMapIso (uCov V) evalQ).hom.app (affineDeRhamPresheaf R P)) ≫
            cechComplexMap P_P φ' ≫ (toStrictMonoCechComplex (uCov W)).app P_P := by rw [hmap]; simp only [Category.assoc]; rfl
      _ = E_Q.map (cechDeRhamBicomplexIso R P V).hom ≫ (evalStrictMonoIso (uCov V) (affineDeRhamPresheaf R P) q).hom ≫
            (fromStrictMonoCechComplex (uCov V)).app P_P ≫ cechComplexMap P_P φ' ≫ (toStrictMonoCechComplex (uCov W)).app P_P := by rw [hfrom]; rfl
  have h2 := congrArg (fun f ↦ HomologicalComplex.homologyMap (f ≫ (fromStrictMonoCechComplex (uCov W)).app P_P) 1) h1
  simp only [Category.assoc, HomologicalComplex.homologyMap_comp] at h2
  have hinv : HomologicalComplex.homologyMap ((toStrictMonoCechComplex (uCov W)).app P_P) 1 ≫
        HomologicalComplex.homologyMap ((fromStrictMonoCechComplex (uCov W)).app P_P) 1 = 𝟙 _ := by
    rw [← strictMonoCechComplexHomotopyEquiv_hom, ← strictMonoCechComplexHomotopyEquiv_inv,
      ← HomologicalComplex.homologyMap_comp]
    exact ((strictMonoCechComplexHomotopyEquiv (uCov W) P_P).homotopyHomInvId.homologyMap_eq 1).trans
      (HomologicalComplex.homologyMap_id _ 1)
  rw [hinv, Category.comp_id] at h2
  dsimp only [rowToCech]
  simp only [HomologicalComplex.homologyMap_comp, Category.assoc]
  exact h2

lemma rowToCech_pullback {R : Type u} [CommRing R] {X P : Scheme.{u}}
    [X.Over (Spec (.of R))] [P.Over (Spec (.of R))] (g : P ⟶ X) [g.IsOver (Spec (.of R))]
    {N L : ℕ} (U : Fin N → X.Opens) (W : Fin L → P.Opens) (τ : Fin L → Fin N)
    (hτ : ∀ l, W l ≤ g ⁻¹ᵁ U (τ l)) (q : ℕ) :
    let φ : FormalCoproduct.mk _ (uCov W) ⟶ FormalCoproduct.mk _ (fun i ↦ g ⁻¹ᵁ uCov U i) :=
      ⟨fun l ↦ ⟨τ l.down⟩, fun l ↦ homOfLE (hτ l.down)⟩
    HomologicalComplex.homologyMap (((HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) q).mapHomologicalComplex
        (.up ℕ)).map (cechDeRhamBicomplexPullback R g U W τ hτ)) 1 ≫ HomologicalComplex.homologyMap (rowToCech R P W q) 1 =
      HomologicalComplex.homologyMap (rowToCech R X U q) 1 ≫
        HomologicalComplex.homologyMap (g.base.cechComplexPullback (uCov U) (evalPresheafPullback R g q) ≫ cechComplexMap _ φ) 1 := by
  intro φ; let V : Fin N → P.Opens := fun i ↦ g ⁻¹ᵁ U i
  let P_P := affineDeRhamPresheaf R P ⋙ HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) q
  let E_Q := (HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) q).mapHomologicalComplex (.up ℕ)
  have hτV : ∀ l, W l ≤ (𝟙 P) ⁻¹ᵁ V (τ l) := fun l ↦ by simpa [V] using hτ l
  have hfac : cechDeRhamBicomplexPullback R g U W τ hτ =
      cechDeRhamBicomplexPullback R g U V id (fun _ ↦ le_rfl) ≫ cechDeRhamBicomplexPullback R (𝟙 P) V W τ hτV := by
    rw [← cechDeRhamBicomplexPullback_comp R (𝟙 P) g U V W id τ (fun _ ↦ le_rfl) hτV (by simpa using hτ)]
    have hc : ∀ {f₁ f₂ : P ⟶ X} (hf : f₁ = f₂) [f₁.IsOver (Spec (.of R))] [f₂.IsOver (Spec (.of R))]
        (h₁' : ∀ l, W l ≤ f₁ ⁻¹ᵁ U (τ l)) (h₂' : ∀ l, W l ≤ f₂ ⁻¹ᵁ U (τ l)),
        cechDeRhamBicomplexPullback R f₁ U W τ h₁' = cechDeRhamBicomplexPullback R f₂ U W τ h₂' := fun hf ↦ by subst hf; intros; rfl
    exact hc (Category.id_comp g).symm _ _
  let φ' : FormalCoproduct.mk _ (uCov W) ⟶ FormalCoproduct.mk _ (uCov V) :=
    ⟨fun l ↦ ⟨τ l.down⟩, fun l ↦ homOfLE (hτV l.down)⟩
  have hR_hom : HomologicalComplex.homologyMap (E_Q.map (cechDeRhamBicomplexPullback R (𝟙 P) V W τ hτV)) 1 ≫
        HomologicalComplex.homologyMap (rowToCech R P W q) 1 =
      HomologicalComplex.homologyMap (rowToCech R P V q) 1 ≫ HomologicalComplex.homologyMap (cechComplexMap P_P φ) 1 :=
    (rowToCech_pullback_right P V W τ hτV q).trans
      (congrArg (HomologicalComplex.homologyMap (rowToCech R P V q) 1 ≫ ·)
        ((CategoryTheory.cechComplexMapHomotopy P_P φ' φ).homologyMap_eq 1))
  rw [hfac, Functor.map_comp, HomologicalComplex.homologyMap_comp, Category.assoc, hR_hom, ← Category.assoc,
    ← HomologicalComplex.homologyMap_comp, rowToCech_pullback_left g U q, HomologicalComplex.homologyMap_comp,
    Category.assoc, HomologicalComplex.homologyMap_comp]

end Lib.HilbertModularForms.Geometry.Crystalline
