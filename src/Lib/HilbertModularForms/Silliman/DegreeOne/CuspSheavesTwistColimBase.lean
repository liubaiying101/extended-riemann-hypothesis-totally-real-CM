module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesActionBase
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistEquiv
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistProj
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Chartwise Evaluation and Generator Helpers for `colimTwistIso` (`g = 1`)

Provides:
1. `pairProjIdx`, `whiskerRight_app_μ`, `surjective_app_of_isIso`, `haInf_colim_aux`, `hcoord_colim_aux`.
2. `colimTwistIso_app_chart`: evaluates `(D'.π (.some q))` on `colimTwistIso` over opens `V`
   with `ι_q ⁻¹ᵁ V = ⊤`.
3. `chart_gen_of_pullbackSectionsLE` and `surjective_gen_opensRange`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CongruenceSubgroup
  MonoidalCategory Opposite TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf TauCeti.SymmetricAlgebra UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups ModularForm nonZeroDivisors TensorProduct

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section ColimTwistChartBase

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

def pairProjIdx : WalkingPair → Fin 2
  | .left => 0
  | .right => 1

lemma whiskerRight_app_μ {X : Scheme.{0}} (U : X.Opens) {A B : X.Modules}
    (f : A ⟶ B) (C : X.Modules) (a : Γ(A, U)) (c : Γ(C, U)) :
    (f ▷ C).app U ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) A C).hom (a ⊗ₜ c)) =
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) B C).hom (f.app U a ⊗ₜ c) := by
  rw [← tensorHom_id, μ_natural_apply]; rfl

lemma surjective_app_of_isIso {X : Scheme.{0}} (σ : X ⟶ X) [IsIso σ] (U : X.Opens) :
    Function.Surjective (σ.app U).hom := by
  intro r
  have h_pre : inv σ ⁻¹ᵁ σ ⁻¹ᵁ U = U := by
    rw [← Scheme.Hom.comp_preimage, IsIso.inv_hom_id, Scheme.Hom.id_preimage]
  refine ⟨(inv σ).appLE (σ ⁻¹ᵁ U) U h_pre.ge r, ?_⟩
  have hcomp := Scheme.Hom.appLE_comp_appLE σ (inv σ) (σ ⁻¹ᵁ U) U (σ ⁻¹ᵁ U) h_pre.ge le_rfl
  rw [show σ.app U = σ.appLE U (σ ⁻¹ᵁ U) le_rfl from by simp [Scheme.Hom.appLE],
    ← ConcreteCategory.comp_apply, hcomp]
  have hid : ∀ (fg : X ⟶ X) (_ : fg = 𝟙 X) h, fg.appLE (σ ⁻¹ᵁ U) (σ ⁻¹ᵁ U) h = 𝟙 _ := by
    rintro _ rfl h; ext x
    change X.presheaf.map (homOfLE h).op (Scheme.Hom.app (𝟙 X) (σ ⁻¹ᵁ U) x) = x
    rw [Scheme.Hom.id_app]; erw [ConcreteCategory.id_apply]
    change X.presheaf.map (eqToHom (Scheme.Hom.id_preimage (σ ⁻¹ᵁ U))).op x = x
    erw [eqToHom_refl, op_id]; exact ConcreteCategory.congr_hom (X.presheaf.map_id (op (σ ⁻¹ᵁ U))) x
  exact ConcreteCategory.congr_hom (hid _ (IsIso.hom_inv_id σ) _) r

lemma haInf_colim_aux (B : RLocCyclotomicBridge p hm hcop E) {pe w n : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (W' : BaseCuspWeightForm B pe (w + 12 * n))
    (haInf : (W'.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) =
      (W.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) *
        ((((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ : _) :
          LOneK (pe * m) m (dvd_mul_left m pe)) ^ (12 * n))) :
    let C := mkChartBundle B pe
    let _ := C.crInf; let _ := C.crOv; let _ := C.fK; let _ := C.algInf; let _ := C.algOv
    algebraMap C.A_inf C.K W'.aInf =
      algebraMap C.A_inf C.K W.aInf * (algebraMap C.A_ov C.K (C.rInf C.uInf)) ^ (12 * n) := by
  intro C _ _ _ _ _
  have hu : (algebraMap C.A_ov C.K) (C.rInf C.uInf) =
      ((((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ : _) :
        LOneK (pe * m) m (dvd_mul_left m pe))) := by
    let hmN := dvd_mul_left m pe
    let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    change ((projectiveLineNormalization.infinityChartRestriction B.RLoc (jUnit hmN)
      (((jUnit hmN)⁻¹).integralClosureAdjoinGen B.RLoc) : _) : LOneK (pe * m) m hmN) = _
    rw [projectiveLineNormalization.coe_infinityChartRestriction, Units.coe_integralClosureAdjoinGen]
  change (W'.aInf.1 : LOneK (pe * m) m (dvd_mul_left m pe)) = _
  rw [haInf, hu]; rfl

lemma hcoord_colim_aux (B : RLocCyclotomicBridge p hm hcop E) {pe : ℕ} [NeZero pe] :
    let C := mkChartBundle B pe
    let _ := C.crOv
    (colimit.ι (colimF B pe) .zero ≫ νColim B).appLE
        (Proj.basicOpen (homogeneousSubmodule B.RLoc (Fin 2 → B.RLoc)) (projectiveLine.coord B.RLoc 0))
        ⊤ (preimage_colimit_ι_comp_νColim B (pe := pe)).2.2.1.ge
        (projectiveLine.affineCoordinate B.RLoc 0) =
      (Scheme.ΓSpecIso (.of C.A_ov)).inv (C.rFin C.uFin) := by
  let C := mkChartBundle B pe; let _ := C.crFin; let _ := C.crOv; let _ := C.algBaseFin
  let _ : Algebra B.RLoc C.A_ov := (C.rFin.comp (algebraMap B.RLoc C.A_fin)).toAlgebra
  have hpre := preimage_colimit_ι_comp_νColim B (pe := pe)
  have hfac := colimit_ι_zero_comp_νColim_fin B (pe := pe)
  have hpre_pt := polynomialPoint_preimage_basicOpen (algebraMap B.RLoc C.A_ov) 0 (C.rFin C.uFin)
  have hp : ∀ {f g : Spec (.of C.A_ov) ⟶ projectiveLine B.RLoc} (U : (projectiveLine B.RLoc).Opens) (h : f = g)
      (hf : ⊤ ≤ f ⁻¹ᵁ U) (hg : ⊤ ≤ g ⁻¹ᵁ U), f.appLE U ⊤ hf = g.appLE U ⊤ hg := by
    rintro _ _ _ rfl _ _; rfl
  exact (congrArg (fun φ : Γ(projectiveLine B.RLoc, _) ⟶ Γ(Spec (.of C.A_ov), _) ↦
      φ (projectiveLine.affineCoordinate B.RLoc 0)) (hp _ hfac hpre.2.2.1.ge hpre_pt.ge)).trans
    (polynomialPoint_appLE_affineCoordinate (algebraMap B.RLoc C.A_ov) (C.rFin C.uFin) hpre_pt)

lemma preimage_colimit_ι_pair_νColim (B : RLocCyclotomicBridge p hm hcop E) {pe : ℕ} [NeZero pe]
    (q : WalkingPair) :
    (colimit.ι (colimF B pe) (.some q) ≫ νColim B (pe := pe)) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule B.RLoc (Fin 2 → B.RLoc))
        (projectiveLine.coord B.RLoc (pairProjIdx q)) = ⊤ := by
  have hpre := preimage_colimit_ι_comp_νColim B (pe := pe)
  cases q with | left => exact hpre.1 | right => exact hpre.2.1

private lemma colimTwist_app_chart_abs {X U : Scheme.{0}} (ι : U ⟶ X)
    (L : X.Modules) (L_u : U.Modules) (iso_u : (Scheme.Modules.pullback ι).obj L ≅ L_u)
    (A B : X.Modules) (A_u B_u : U.Modules)
    (π_A : A ⟶ (Scheme.Modules.pushforward ι).obj A_u)
    (π_B : B ⟶ (Scheme.Modules.pushforward ι).obj B_u)
    (φ_u : L_u ⊗ A_u ≅ B_u) (f : L ⊗ A ⟶ B)
    (hf : f ≫ π_B = ((Scheme.Modules.pullbackPushforwardAdjunction ι).homEquiv _ _)
      (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ι) L A ≫
        (iso_u.hom ⊗ₘ ((Scheme.Modules.pullbackPushforwardAdjunction ι).homEquiv _ _).symm π_A) ≫
        φ_u.hom))
    (V : X.Opens) (hV : ι ⁻¹ᵁ V = ⊤) (e : Γ(L, V)) (d : Γ(A, V)) :
    let e_top : Γ(L_u, ⊤) := L_u.presheaf.map (eqToHom hV.symm).op
      (iso_u.hom.app (ι ⁻¹ᵁ V) (ι.pullbackSections L V e))
    let d_top : Γ(A_u, ⊤) := A_u.presheaf.map (eqToHom hV.symm).op (π_A.app V d)
    B_u.presheaf.map (eqToHom hV.symm).op (π_B.app V (f.app V
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) L A).hom (e ⊗ₜ d)))) =
      φ_u.hom.app ⊤ ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) L_u A_u).hom
        (e_top ⊗ₜ d_top)) := by
  intro e_top d_top
  let adj := Scheme.Modules.pullbackPushforwardAdjunction ι
  have happ : π_B.app V (f.app V ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) L A).hom
      (e ⊗ₜ d))) = ((adj.homEquiv _ _ _).app V)
      ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) L A).hom (e ⊗ₜ d)) :=
    congrArg (fun g : L ⊗ A ⟶ _ ↦ g.app V _) hf
  have hadj := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply ι
    (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ι) L A ≫
      (iso_u.hom ⊗ₘ ((adj.homEquiv A A_u).symm π_A)) ≫ φ_u.hom) V
    ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) L A).hom (e ⊗ₜ d))
  change B_u.presheaf.map (eqToHom hV.symm).op (π_B.app V (f.app V
      ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) L A).hom (e ⊗ₜ d)))) = _
  rw [happ, hadj]
  erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have hδ := Scheme.Hom.δ_app_pullbackSections_μ ι L V A e d
  erw [hδ, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, μ_natural_apply]
  have hnat := NatTrans.naturality_apply φ_u.hom.mapPresheaf (eqToHom hV.symm).op
  erw [← hnat, show ((adj.homEquiv A A_u).symm π_A).app (ι ⁻¹ᵁ V) (ι.pullbackSections A V d) =
    π_A.app V d from by erw [← Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply, Equiv.apply_symm_apply]]
  exact congrArg (φ_u.hom.app ⊤) (tensor_presheaf_map_eqToHom_μ L_u A_u hV.symm _ _)

lemma colimTwistIso_app_chart (B : RLocCyclotomicBridge p hm hcop E) {pe w n : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (W' : BaseCuspWeightForm B pe (w + 12 * n))
    (haFin : W'.aFin = W.aFin)
    (haInf : (W'.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) =
      (W.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) *
        ((((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ : _) :
          LOneK (pe * m) m (dvd_mul_left m pe)) ^ (12 * n)))
    (q : WalkingPair) (V : (colimit (colimF B pe)).Opens)
    (hV : colimit.ι (colimF B pe) (.some q) ⁻¹ᵁ V = ⊤) :
    let C := mkChartBundle B pe
    let _ := C.crFin; let _ := C.domFin; let _ := C.icFin; let _ := C.crInf; let _ := C.domInf
    let _ := C.icInf; let _ := C.crOv; let _ := C.domOv; let _ := C.icOv; let _ := C.fK
    let _ := C.algFin; let _ := C.fracFin; let _ := C.algInf; let _ := C.fracInf
    let _ := C.algOv; let _ := C.fracOv; have _ := C.openFin; have _ := C.openInf
    let ι_q := colimit.ι (colimF B pe) (.some q)
    let D := chartGlueDataW B W; let D' := chartGlueDataW B W'
    let hpre := preimage_colimit_ι_comp_νColim B (pe := pe)
    let φ := absChartTwistIso C.rFin C.rInf C.hFin C.hInf (νColim B) hpre.1 hpre.2.1 hpre.2.2.1
      W.aFin W'.aFin W.aInf W'.aInf (C.rFin C.uFin) (C.rInf C.uInf) w n
      (hj_mul_aux B (pe := pe)) (hrel_aux B W) (hrel_aux B W') haFin (haInf_colim_aux B W W' haInf)
    let L_q := absChartL C.rFin C.rInf (νColim B) n (.some q)
    let L := (Scheme.Modules.pullback (νColim B (pe := pe))).obj (𝒪_proj1 B.RLoc (n : ℤ)).obj
    ∀ (e : Γ(L, V)) (d : Γ(D.glued, V)),
      let e_top : Γ(L_q, ⊤) := L_q.presheaf.map (eqToHom hV.symm).op
        (((Scheme.Modules.pullbackComp ι_q (νColim B)).hom.app (𝒪_proj1 B.RLoc (n : ℤ)).obj).app
          (ι_q ⁻¹ᵁ V) (ι_q.pullbackSections L V e))
      let d_top : Γ(D.obj (.some q), ⊤) :=
        (D.obj (.some q)).presheaf.map (eqToHom hV.symm).op ((D.π (.some q)).app V d)
      (D'.obj (.some q)).presheaf.map (eqToHom hV.symm).op
          (((D'.π (.some q)).app V) ((colimTwistIso B W W' haFin haInf).hom.app V
            ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) L D.glued).hom (e ⊗ₜ d)))) =
        (φ (.some q)).hom.app ⊤
          ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) L_q (D.obj (.some q))).hom
            (e_top ⊗ₜ d_top)) := by
  intro C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ι_q D D' hpre φ L_q L e d e_top d_top
  have hpi := absColimTwistHom_pi C.rFin C.rInf C.hFin C.hInf (νColim B) hpre.1 hpre.2.1 hpre.2.2.1
    hpre.2.2.2 W.aFin W'.aFin W.aInf W'.aInf (C.rFin C.uFin) (C.rInf C.uInf) w n
    (hj_mul_aux B (pe := pe)) (hrel_aux B W) (hrel_aux B W') haFin
    (haInf_colim_aux B W W' haInf) (hcoord_colim_aux B) (.some q)
  have hf_eq : (colimTwistIso B W W' haFin haInf).hom = absColimTwistHom C.rFin C.rInf C.hFin C.hInf
      (νColim B) hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2 W.aFin W'.aFin W.aInf W'.aInf
      (C.rFin C.uFin) (C.rInf C.uInf) w n (hj_mul_aux B (pe := pe)) (hrel_aux B W)
      (hrel_aux B W') haFin (haInf_colim_aux B W W' haInf) (hcoord_colim_aux B) := rfl
  rw [hf_eq]
  exact colimTwist_app_chart_abs ι_q L L_q
    ((Scheme.Modules.pullbackComp ι_q (νColim B)).app (𝒪_proj1 B.RLoc (n : ℤ)).obj)
    D.glued D'.glued (D.obj (.some q)) (D'.obj (.some q)) (D.π (.some q)) (D'.π (.some q))
    (φ (.some q)) _ hpi V hV e d

lemma chart_gen_of_pullbackSectionsLE (B : RLocCyclotomicBridge p hm hcop E)
    {pe n : ℕ} [NeZero pe] (q : WalkingPair) (V : (colimit (colimF B pe)).Opens)
    (hV : colimit.ι (colimF B pe) (.some q) ⁻¹ᵁ V = ⊤)
    (hV_proj : V ≤ νColim B (pe := pe) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule B.RLoc (Fin 2 → B.RLoc))
        (projectiveLine.coord B.RLoc (pairProjIdx q))) :
    let ι_q := colimit.ι (colimF B pe) (.some q)
    let U_proj := Proj.basicOpen (homogeneousSubmodule B.RLoc (Fin 2 → B.RLoc))
      (projectiveLine.coord B.RLoc (pairProjIdx q))
    let s_q := Proj.twistingSheaf.chartGenerator (n : ℤ) (projectiveLine.coord B.RLoc (pairProjIdx q))
      (projectiveLine.coord_mem B.RLoc (pairProjIdx q)) U_proj le_rfl
    let L := (Scheme.Modules.pullback (νColim B (pe := pe))).obj (𝒪_proj1 B.RLoc (n : ℤ)).obj
    let L_q := (Scheme.Modules.pullback (ι_q ≫ νColim B (pe := pe))).obj (𝒪_proj1 B.RLoc (n : ℤ)).obj
    let hpre_q : (ι_q ≫ νColim B (pe := pe)) ⁻¹ᵁ U_proj = ⊤ := preimage_colimit_ι_pair_νColim B q
    L_q.presheaf.map (eqToHom hV.symm).op
        (((Scheme.Modules.pullbackComp ι_q (νColim B)).hom.app (𝒪_proj1 B.RLoc (n : ℤ)).obj).app
          (ι_q ⁻¹ᵁ V) (ι_q.pullbackSections L V
            ((νColim B).pullbackSectionsLE (𝒪_proj1 B.RLoc (n : ℤ)).obj U_proj V hV_proj s_q))) =
      (ι_q ≫ νColim B).pullbackSectionsLE (𝒪_proj1 B.RLoc (n : ℤ)).obj U_proj ⊤ hpre_q.ge s_q := by
  intro ι_q U_proj s_q L L_q hpre_q
  rw [← ι_q.pullbackSectionsLE_self L V _,
    Scheme.Hom.pullbackSectionsLE_comp_hom (νColim B) (𝒪_proj1 B.RLoc (n : ℤ)).obj U_proj ι_q V hV_proj le_rfl s_q]
  erw [Scheme.Hom.presheaf_map_pullbackSectionsLE]

instance instIsOpenImmersion_colimF_pair (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ)
    [NeZero pe] (q : WalkingPair) :
    IsOpenImmersion (colimit.ι (colimF B pe) (.some q)) := by
  let C := mkChartBundle B pe
  let _ := C.crFin; let _ := C.crInf; let _ := C.crOv
  have _ := C.openFin; have _ := C.openInf
  dsimp only [colimF]
  cases q <;> infer_instance

lemma surjective_gen_opensRange (B : RLocCyclotomicBridge p hm hcop E) {pe n : ℕ} [NeZero pe]
    (q : WalkingPair) :
    let F := colimF B pe
    let ι_q := colimit.ι F (.some q)
    let U_q := ι_q.opensRange
    let L := (Scheme.Modules.pullback (νColim B (pe := pe))).obj (𝒪_proj1 B.RLoc (n : ℤ)).obj
    let U_proj := Proj.basicOpen (homogeneousSubmodule B.RLoc (Fin 2 → B.RLoc))
      (projectiveLine.coord B.RLoc (pairProjIdx q))
    let hU_proj : U_q ≤ νColim B ⁻¹ᵁ U_proj := fun _ ⟨y, hy⟩ ↦
      hy ▸ (preimage_colimit_ι_pair_νColim B (pe := pe) q ▸ trivial : y ∈ (ι_q ≫ νColim B) ⁻¹ᵁ U_proj)
    let gen_Uq : Γ(L, U_q) := (νColim B).pullbackSectionsLE (𝒪_proj1 B.RLoc (n : ℤ)).obj U_proj U_q
      hU_proj (Proj.twistingSheaf.chartGenerator (n : ℤ) (projectiveLine.coord B.RLoc (pairProjIdx q))
        (projectiveLine.coord_mem B.RLoc (pairProjIdx q)) U_proj le_rfl)
    ∀ e : Γ(L, U_q), ∃ c : Γ(colimit F, U_q), e = c • gen_Uq := by
  intro F ι_q U_q L U_proj hU_proj gen_Uq e
  let C := mkChartBundle B pe
  let _ := C.crFin; let _ := C.crInf; have _ := C.openFin; have _ := C.openInf
  have himg : ι_q ''ᵁ ⊤ = U_q := by ext x; simp [U_q]
  have hV : ι_q ⁻¹ᵁ U_q = ⊤ := by ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩
  let hpre_q := preimage_colimit_ι_pair_νColim B (pe := pe) q
  let s_q := Proj.twistingSheaf.chartGenerator (n : ℤ) (projectiveLine.coord B.RLoc (pairProjIdx q))
    (projectiveLine.coord_mem B.RLoc (pairProjIdx q)) U_proj le_rfl
  let L_q := (Scheme.Modules.pullback (ι_q ≫ νColim B (pe := pe))).obj (𝒪_proj1 B.RLoc (n : ℤ)).obj
  let b_q : Γ(L_q, ⊤) := (ι_q ≫ νColim B).pullbackSectionsLE _ U_proj ⊤ hpre_q.ge s_q
  have hb_bij : Function.Bijective (LinearMap.toSpanSingleton Γ(F.obj (.some q), ⊤) Γ(L_q, ⊤) b_q) := by
    cases q <;> exact pullback_chartGenerator_bijective B.RLoc n _ (ι_q ≫ νColim B) hpre_q
  let iso_q := (Scheme.Modules.pullbackComp ι_q (νColim B)).app (𝒪_proj1 B.RLoc (n : ℤ)).obj
  let fwd : Γ(L, U_q) → Γ(L_q, ⊤) := fun x ↦
    L_q.presheaf.map (eqToHom hV.symm).op ((iso_q.hom.app (ι_q ⁻¹ᵁ U_q)) (ι_q.pullbackSections L U_q x))
  have hfwd_eq : ∀ x : Γ(L, U_q), fwd x = (iso_q.hom.app ⊤) (ι_q.pullbackSectionsLE L U_q ⊤ hV.ge x) := fun x ↦ by
    have hnat := NatTrans.naturality_apply iso_q.hom.mapPresheaf (eqToHom hV.symm).op
    dsimp only [Scheme.Modules.mapPresheaf_app, unop_op] at hnat
    exact (hnat _).symm.trans (congrArg (iso_q.hom.app ⊤) (by rw [Scheme.Hom.pullbackSectionsLE_apply]; congr 1))
  have hpb_bij : Function.Bijective (ι_q.pullbackSectionsLE L U_q ⊤ hV.ge) := by
    have he : Function.Bijective (ι_q.pullbackSectionsLE L (ι_q ''ᵁ ⊤) ⊤ (by simp)) := by
      rw [show (ι_q.pullbackSectionsLE L (ι_q ''ᵁ ⊤) ⊤ (by simp) : Γ(L, ι_q ''ᵁ ⊤) → _) =
        ((Scheme.Modules.restrictFunctorIsoPullback ι_q).hom.app L).app ⊤ ∘ (L.restrictAppIso ι_q ⊤).inv from
          funext fun s ↦ (L.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv ι_q ⊤ s).symm]
      exact (ConcreteCategory.bijective_of_isIso _).comp (ConcreteCategory.bijective_of_isIso _)
    rw [show (ι_q.pullbackSectionsLE L U_q ⊤ hV.ge : Γ(L, U_q) → _) =
      ι_q.pullbackSectionsLE L (ι_q ''ᵁ ⊤) ⊤ (by simp) ∘ L.presheaf.map (eqToHom himg).op from
        funext fun s ↦ (ι_q.pullbackSectionsLE_map L U_q ⊤ hV.ge (eqToHom himg) (by simp) s).symm]
    exact he.comp (ConcreteCategory.bijective_of_isIso (L.presheaf.mapIso (eqToIso himg).op).hom)
  have hfwd_inj : Function.Injective fwd := by
    rw [show fwd = fun x ↦ (iso_q.hom.app ⊤) (ι_q.pullbackSectionsLE L U_q ⊤ hV.ge x) from funext hfwd_eq]
    exact (ConcreteCategory.bijective_of_isIso (iso_q.hom.app ⊤)).1.comp hpb_bij.1
  obtain ⟨r, hr⟩ := hb_bij.2 (fwd e)
  let c : Γ(colimit F, U_q) := (colimit F).presheaf.map (eqToHom himg.symm).op ((ι_q.appIso ⊤).inv r)
  have hc_app : (ι_q.appLE U_q ⊤ hV.ge).hom c = r := by
    have hι : (ι_q.appIso ⊤).hom ((ι_q.appIso ⊤).inv r) = r := ConcreteCategory.congr_hom (ι_q.appIso ⊤).inv_hom_id r
    have hle : (colimit F).presheaf.map (eqToHom himg.symm).op ≫ ι_q.appLE U_q ⊤ hV.ge =
        ι_q.appLE (ι_q ''ᵁ ⊤) ⊤ (ι_q.preimage_image_eq ⊤).ge := by rw [Scheme.Hom.map_appLE']
    change (ι_q.appLE U_q ⊤ hV.ge).hom ((colimit F).presheaf.map (eqToHom himg.symm).op ((ι_q.appIso ⊤).inv r)) = r
    rw [← ConcreteCategory.comp_apply, hle, ← ι_q.appIso_hom', hι]
  refine ⟨c, hfwd_inj ?_⟩
  have hfwd_smul : fwd (c • gen_Uq) = (ι_q.appLE U_q ⊤ hV.ge).hom c • fwd gen_Uq := by
    rw [hfwd_eq, hfwd_eq, map_smulₛₗ, Scheme.Modules.Hom.app_smul]
  rw [hfwd_smul, hc_app, show fwd gen_Uq = b_q from chart_gen_of_pullbackSectionsLE B q U_q hV hU_proj]
  exact hr.symm
lemma injective_pushforward_map_opensRange_top {X Y : Scheme.{0}} (ι : X ⟶ Y)
    [IsOpenImmersion ι] (M : X.Modules) :
    Function.Injective (((Scheme.Modules.pushforward ι).obj M).presheaf.map
      (homOfLE (le_top : ι.opensRange ≤ ⊤)).op) := by
  have h_pre_Uq : ι ⁻¹ᵁ ι.opensRange = ⊤ := by ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩
  have h_pre_top : ι ⁻¹ᵁ ⊤ = ⊤ := Scheme.Hom.preimage_top ι
  change Function.Injective (M.presheaf.map (homOfLE (by rw [h_pre_Uq, h_pre_top])).op)
  rw [show (homOfLE (by rw [h_pre_Uq, h_pre_top]) : ι ⁻¹ᵁ ι.opensRange ⟶ ι ⁻¹ᵁ ⊤) =
      eqToHom h_pre_Uq ≫ eqToHom h_pre_top.symm from Subsingleton.elim _ _, op_comp, Functor.map_comp]
  exact (ConcreteCategory.bijective_of_isIso (M.presheaf.mapIso (eqToIso h_pre_Uq).op).hom).1.comp
    (ConcreteCategory.bijective_of_isIso (M.presheaf.mapIso (eqToIso h_pre_top.symm).op).hom).1
private lemma absChartTwistPair_common {A K : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Algebra A K] [IsFractionRing A K] {a a' : A}
    (sh : root12Submodule A K a ≃ₗ[A] root12Submodule A K a')
    (L₀ : (Spec (.of A)).Modules) [L₀.IsQuasicoherent] (g₀ : Γ(L₀, ⊤))
    (hg₀ : Function.Bijective (LinearMap.toSpanSingleton Γ(Spec (.of A), ⊤) Γ(L₀, ⊤) g₀))
    (τ τ' : A →+* A) (φK φK' : K →+ K)
    (hφ : ∀ {x : K}, x ∈ root12Submodule A K a → φK x ∈ root12Submodule A K a)
    (hφ' : ∀ {x : K}, x ∈ root12Submodule A K a' → φK' x ∈ root12Submodule A K a')
    (hsmul : ∀ (r : A) (x : K), φK (algebraMap A K (τ r) * x) = algebraMap A K r * φK x)
    (hsmul' : ∀ (r : A) (x : K), φK' (algebraMap A K (τ' r) * x) = algebraMap A K r * φK' x)
    (hcomm : ∀ x : root12Submodule A K a, φK' (sh x).1 = (sh ⟨φK x.1, hφ x.2⟩).1) :
    let M₀ := tilde (R := CommRingCat.of A) (ModuleCat.of A (root12Submodule A K a))
    let N₀ := tilde (R := CommRingCat.of A) (ModuleCat.of A (root12Submodule A K a'))
    let φ₀ := affineTensorIsoOfSection L₀ M₀ N₀ g₀ hg₀ (tildeGlobalLinearEquiv sh)
    let α := chartSemilinearLift A (K := K) a τ φK hφ hsmul
    let α' := chartSemilinearLift A (K := K) a' τ' φK' hφ' hsmul'
    ∀ d_top : Γ(M₀, ⊤), α'.app ⊤ (φ₀.hom.app ⊤ ((Functor.LaxMonoidal.μ
        (Scheme.Modules.sectionsFunctor ⊤) _ _).hom (g₀ ⊗ₜ d_top))) =
      φ₀.hom.app ⊤ ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) _ _).hom
        (g₀ ⊗ₜ α.app ⊤ d_top)) := by
  intro M₀ N₀ φ₀ α α' d_top; let ct := @chartTopEquiv K _ A _ _ _ _ _
  obtain ⟨x₀, rfl⟩ := (ct a).surjective d_top
  have hφ_app (y : root12Submodule A K a) : φ₀.hom.app ⊤ ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) _ _).hom
        (g₀ ⊗ₜ ct a y)) = ct a' (sh y) :=
    (affineTensorIsoOfSection_hom_app_top L₀ M₀ N₀ g₀ hg₀ (tildeGlobalLinearEquiv sh)
      (ct a y)).trans (tildeGlobalLinearEquiv_chartTopEquiv sh y)
  have hα' := chartSemilinearLift_app_top A (K := K) a' τ' φK' hφ' hsmul' (sh x₀)
  have hα := chartSemilinearLift_app_top A (K := K) a τ φK hφ hsmul x₀
  change α'.app ⊤ (φ₀.hom.app ⊤ ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) _ _).hom (g₀ ⊗ₜ ct a x₀))) =
    φ₀.hom.app ⊤ ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) _ _).hom (g₀ ⊗ₜ α.app ⊤ (ct a x₀)))
  rw [hφ_app x₀, hα', hα, hφ_app ⟨φK x₀.1, hφ x₀.2⟩]; congr 1; exact Subtype.ext (hcomm x₀)

lemma colimTwistIso_chart_pair (B : RLocCyclotomicBridge p hm hcop E) {pe w n : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (W' : BaseCuspWeightForm B pe (w + 12 * n))
    (haFin : W'.aFin = W.aFin)
    (haInf : (W'.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) =
      (W.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) *
        ((((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ : _) :
          LOneK (pe * m) m (dvd_mul_left m pe)) ^ (12 * n)))
    (hF' : ∀ τ : ℍ, W'.F τ = W.F τ * _root_.ModularForm.discriminant τ ^ n)
    (a : (ZMod (pe * m))ˣ) (q : WalkingPair) :
    let C := mkChartBundle B pe
    let _ := C.crFin; let _ := C.domFin; let _ := C.icFin; let _ := C.crInf; let _ := C.domInf
    let _ := C.icInf; let _ := C.crOv; let _ := C.domOv; let _ := C.icOv; let _ := C.fK
    let _ := C.algFin; let _ := C.fracFin; let _ := C.algInf; let _ := C.fracInf
    let _ := C.algOv; let _ := C.fracOv; have _ := C.openFin; have _ := C.openInf
    let S := baseChartActionData B W a; let S' := baseChartActionData B W' a
    let hpre := preimage_colimit_ι_comp_νColim B (pe := pe)
    let φ := absChartTwistIso C.rFin C.rInf C.hFin C.hInf (νColim B) hpre.1 hpre.2.1 hpre.2.2.1
      W.aFin W'.aFin W.aInf W'.aInf (C.rFin C.uFin) (C.rInf C.uInf) w n
      (hj_mul_aux B (pe := pe)) (hrel_aux B W) (hrel_aux B W') haFin (haInf_colim_aux B W W' haInf)
    let D := chartGlueDataW B W
    ∀ d_top : Γ(D.obj (.some q), ⊤),
      (S'.α_j C.hFin C.hInf (C.rFin C.uFin) (C.rInf C.uInf) (w + 12 * n)
          (hj_mul_aux B (pe := pe)) (hrel_aux B W') (.some q)).app ⊤
          ((φ (.some q)).hom.app ⊤ ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) _ _).hom
            (absChartGen C.rFin C.rInf (νColim B) hpre.1 hpre.2.1 hpre.2.2.1 n (.some q) ⊗ₜ d_top))) =
        (φ (.some q)).hom.app ⊤ ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) _ _).hom
          (absChartGen C.rFin C.rInf (νColim B) hpre.1 hpre.2.1 hpre.2.2.1 n (.some q) ⊗ₜ
            ((S.α_j C.hFin C.hInf (C.rFin C.uFin) (C.rInf C.uInf) w (hj_mul_aux B (pe := pe))
              (hrel_aux B W) (.some q)).app ⊤ d_top))) := by
  intro C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S S' hpre φ D d_top
  let hmN := dvd_mul_left m pe
  let g_ := absChartGen C.rFin C.rInf (νColim B) hpre.1 hpre.2.1 hpre.2.2.1 n
  cases q with
  | left =>
    have _ : (absChartL C.rFin C.rInf (νColim B) n .left).IsQuasicoherent :=
      isQuasicoherent_absChartL C.rFin C.rInf (νColim B) n .left
    exact absChartTwistPair_common (@absRoot12ShiftFin C.A_fin C.K C.crFin C.domFin C.icFin C.fK
        C.algFin C.fracFin W.aFin W'.aFin haFin)
      (absChartL C.rFin C.rInf (νColim B) n .left) (g_ .left)
      (absChartGen_bijective C.rFin C.rInf (νColim B) hpre.1 hpre.2.1 hpre.2.2.1 n .left)
      S.τFin S'.τFin S.φK S'.φK S.hφ_fin S'.hφ_fin S.hsmul_fin S'.hsmul_fin
      (fun x₀ ↦ σ_act_mul_discriminant B W W' hF' a x₀.1) d_top
  | right =>
    have _ : (absChartL C.rFin C.rInf (νColim B) n .right).IsQuasicoherent :=
      isQuasicoherent_absChartL C.rFin C.rInf (νColim B) n .right
    exact absChartTwistPair_common (absRoot12ShiftInf (C.rFin C.uFin) (C.rInf C.uInf) n
        (hj_mul_aux B (pe := pe)) (haInf_colim_aux B W W' haInf))
      (absChartL C.rFin C.rInf (νColim B) n .right) (g_ .right)
      (absChartGen_bijective C.rFin C.rInf (νColim B) hpre.1 hpre.2.1 hpre.2.2.1 n .right)
      S.τInf S'.τInf S.φK S'.φK S.hφ_inf S'.hφ_inf S.hsmul_inf S'.hsmul_inf (fun x₀ ↦ by
        let xK : LOneK (pe * m) m hmN := x₀.1
        let jK : LOneK (pe * m) m hmN := algebraMap C.A_ov C.K (C.rFin C.uFin)
        have hj_eq : jK = (jUnit (N := pe * m) hmN : LOneK (pe * m) m hmN) := by
          let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
          exact (projectiveLineNormalization.coe_finiteChartRestriction B.RLoc (jUnit hmN) _).trans
            (Units.coe_integralClosureAdjoinGen _)
        have hj_fix : gActionLOneK hmN a (jK ^ n) = jK ^ n := by
          rw [map_pow, hj_eq]; erw [gActionLOneK_fixes_jLOneK hmN a]; rfl
        change σ_act W' a (xK * jK ^ n) = σ_act W a xK * jK ^ n
        rw [σ_act, σ_act, map_mul, hj_fix, mul_right_comm, ← baseCocycle_mul_discriminant B W W' hF' a]) d_top
end ColimTwistChartBase

end Lib.HilbertModularForms.Silliman.DegreeOne
