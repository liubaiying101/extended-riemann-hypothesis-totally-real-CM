module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistColimBase
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistProj
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistPullback
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistEquiv
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma

/-!
# Equivariance of `colimTwistIso` on Global Sections (`g = 1`)

Proves `colimTwistIso_equivariant` on global sections `⊤` of `colimit (colimF B pe)` by
restricting along affine open charts `U_q := (colimit.ι (colimF B pe) (.some q)).opensRange`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CongruenceSubgroup MonoidalCategory Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf TauCeti.SymmetricAlgebra
  UpperHalfPlane Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups ModularForm nonZeroDivisors TensorProduct

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section ColimTwistEquivariance

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

private lemma modules_hom_naturality_apply {X : Scheme.{0}} {M N : X.Modules}
    (φ : M ⟶ N) {U V : X.Opens} (i : U ⟶ V) (s : Γ(M, V)) :
    N.presheaf.map i.op (φ.app V s) = φ.app U (M.presheaf.map i.op s) :=
  (PresheafOfModules.naturality_apply φ.val i.op s).symm

lemma hσ_ν_aux (B : RLocCyclotomicBridge p hm hcop E) {pe : ℕ} [NeZero pe] (a : (ZMod (pe * m))ˣ) :
    let C := mkChartBundle B pe; let hmN := dvd_mul_left m pe
    (C.isoY0.inv ≫ (yZeroAut B hmN a⁻¹).asIso.hom ≫ C.isoY0.hom) ≫ νColim B = νColim B := by
  intro C hmN
  change (C.isoY0.inv ≫ (yZeroAut B hmN a⁻¹).asIso.hom ≫ C.isoY0.hom) ≫ (C.isoY0.inv ≫ yZeroProj B hmN) = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc, yZeroAut_comp_yZeroProj]; rfl

instance instIsOpenImmersion_colimF_map (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ)
    [NeZero pe] : ∀ {i j : WalkingSpan} (f : i ⟶ j), IsOpenImmersion ((colimF B pe).map f) := by
  intro i j f
  let C := mkChartBundle B pe; let _ := C.crFin; let _ := C.crInf; let _ := C.crOv
  have _ := C.openFin; have _ := C.openInf; dsimp only [colimF]
  rcases (f : WidePushoutShape.Hom i j) with i | q
  · rw [show (span (Spec.map (CommRingCat.ofHom C.rFin)) (Spec.map (CommRingCat.ofHom C.rInf))).map
      (WidePushoutShape.Hom.id i) = 𝟙 _ from (span _ _).map_id i]; infer_instance
  · cases q with | left => exact C.openFin | right => exact C.openInf

private lemma chartGlueData_lift_end_π_app {J : Type} [SmallCategory J] {F : J ⥤ Scheme.{0}}
    [HasColimit F] (D : TauCeti.ModulesGlueData F) [∀ {i j} (f : i ⟶ j), IsOpenImmersion (F.map f)]
    [(F ⋙ Scheme.forget).IsLocallyDirected] [Quiver.IsThin J]
    (σ : colimit F ⟶ colimit F) (σ_j : ∀ j, F.obj j ⟶ F.obj j)
    (hw : ∀ j, σ_j j ≫ colimit.ι F j = colimit.ι F j ≫ σ)
    (α_j : ∀ j, (Scheme.Modules.pushforward (σ_j j)).obj (D.obj j) ⟶ D.obj j)
    (hcompat : ChartLiftCompat D σ σ_j hw α_j) (j : J)
    (U : (colimit F).Opens) (hU : colimit.ι F j ⁻¹ᵁ U = ⊤) (hσU : colimit.ι F j ⁻¹ᵁ σ ⁻¹ᵁ U = ⊤)
    (y : Γ((Scheme.Modules.pushforward σ).obj D.glued, U)) :
    (D.obj j).presheaf.map (eqToHom hU.symm).op
        ((D.π j).app U ((chartGlueData_lift_end D σ σ_j hw α_j hcompat).app U y)) =
      (α_j j).app ⊤ ((D.obj j).presheaf.map (eqToHom hσU.symm).op ((D.π j).app (σ ⁻¹ᵁ U) y)) := by
  have h1 := ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · U)
    (D.lift_π (chartLiftFamily D σ σ_j hw α_j) (chartLiftFamily_compat D σ σ_j hw α_j hcompat) j)) y
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h1
  let y' : Γ(D.glued, σ ⁻¹ᵁ U) := y
  change (D.obj j).presheaf.map (eqToHom hU.symm).op
      ((D.π j).app U ((chartGlueData_lift_end D σ σ_j hw α_j hcompat).app U y)) = _
  rw [chartGlueData_lift_end, h1]
  change (D.obj j).presheaf.map (eqToHom hU.symm).op
      ((α_j j).app (colimit.ι F j ⁻¹ᵁ U) ((D.obj j).presheaf.map
        (eqToHom (lift_preimage_w σ σ_j hw j U)).op ((D.π j).app (σ ⁻¹ᵁ U) y'))) = _
  have hnat := (NatTrans.naturality_apply (α_j j).mapPresheaf (eqToHom hU.symm).op)
    ((D.obj j).presheaf.map (eqToHom (lift_preimage_w σ σ_j hw j U)).op ((D.π j).app (σ ⁻¹ᵁ U) y'))
  have hL : ∀ (U₁ U₂ : (F.obj j).Opens) (p : U₂ = U₁) (z : (D.obj j).presheaf.obj (op (σ_j j ⁻¹ᵁ U₁))),
      ((Scheme.Modules.pushforward (σ_j j)).obj (D.obj j)).presheaf.map (eqToHom p).op z =
        (D.obj j).presheaf.map (eqToHom (congrArg (σ_j j ⁻¹ᵁ ·) p)).op z := fun _ _ _ _ ↦ rfl
  have hnat' : (D.obj j).presheaf.map (eqToHom hU.symm).op
      ((α_j j).app (colimit.ι F j ⁻¹ᵁ U) ((D.obj j).presheaf.map
        (eqToHom (lift_preimage_w σ σ_j hw j U)).op ((D.π j).app (σ ⁻¹ᵁ U) y'))) =
      (α_j j).app ⊤ ((D.obj j).presheaf.map (eqToHom (congrArg (σ_j j ⁻¹ᵁ ·) hU.symm)).op
        ((D.obj j).presheaf.map (eqToHom (lift_preimage_w σ σ_j hw j U)).op
          ((D.π j).app (σ ⁻¹ᵁ U) y'))) := by rw [← hL]; exact hnat.symm
  rw [hnat']; congr 1
  let z : Γ(D.obj j, colimit.ι F j ⁻¹ᵁ σ ⁻¹ᵁ U) := (D.π j).app (σ ⁻¹ᵁ U) y'
  change (D.obj j).presheaf.map _ ((D.obj j).presheaf.map _ z) = (D.obj j).presheaf.map _ z
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans]
  rfl

private lemma pushforward_μ_smul {X : Scheme.{0}} (σ : X ⟶ X) (E D : X.Modules)
    (U : X.Opens) (r : Γ(X, U)) (c : Γ(X, σ ⁻¹ᵁ U)) (hc : (σ.app U).hom r = c)
    (e g : ↑((Scheme.Modules.sectionsFunctor (σ ⁻¹ᵁ U)).obj E))
    (d : ↑((Scheme.Modules.sectionsFunctor (σ ⁻¹ᵁ U)).obj D)) (he : e = c • g) :
    (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (σ ⁻¹ᵁ U)) E D).hom (e ⊗ₜ d) =
      ((σ.app U).hom r) • (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (σ ⁻¹ᵁ U)) E D).hom (g ⊗ₜ d) := by
  let μ := Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (σ ⁻¹ᵁ U)) E D
  change μ.hom (e ⊗ₜ d) = (σ.app U).hom r • μ.hom (g ⊗ₜ d)
  have ht : ((σ.app U).hom r • g) ⊗ₜ[Γ(X, σ ⁻¹ᵁ U)] d = (σ.app U).hom r • (g ⊗ₜ[Γ(X, σ ⁻¹ᵁ U)] d) :=
    (TensorProduct.smul_tmul' ((σ.app U).hom r) g d).symm
  rw [he, ← hc, ht, map_smul]

private lemma colimTwist_eqToIso_comp {X : Scheme.{0}} {L E D D' : X.Modules}
    (eL : L ≅ E) (φ : L ⊗ D ≅ D') (U : X.Opens) (x : ↑((Scheme.Modules.sectionsFunctor U).obj E))
    (d : ↑((Scheme.Modules.sectionsFunctor U).obj D)) :
    ((eL.symm ⊗ᵢ Iso.refl D) ≪≫ φ).hom.app U
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) E D).hom (x ⊗ₜ d)) =
      φ.hom.app U ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) L D).hom
        ((eL.inv.app U x) ⊗ₜ d)) := by
  rw [Iso.trans_hom, MonoidalCategory.tensorIso_hom, Iso.refl_hom, tensorHom_id,
    Scheme.Modules.Hom.comp_app]
  exact (ConcreteCategory.comp_apply ((eL.symm.hom ▷ D).app U) (φ.hom.app U) _).trans
    (congrArg (φ.hom.app U) (whiskerRight_app_μ U eL.symm.hom D x d))

private lemma modulesGlueData_pair_ext {F : WalkingSpan ⥤ Scheme.{0}}
    [∀ {i j : WalkingSpan} (f : i ⟶ j), IsOpenImmersion (F.map f)]
    [(F ⋙ Scheme.forget).IsLocallyDirected]
    (D' : TauCeti.ModulesGlueData F) (x y : Γ(D'.glued, ⊤))
    (hpair : ∀ q : WalkingPair, (D'.π (.some q)).app ⊤ x = (D'.π (.some q)).app ⊤ y) : x = y := by
  refine D'.π_ext fun j ↦ ?_
  rcases j with _ | q
  · exact (D'.transition_app_π_app WalkingSpan.Hom.fst ⊤ x).symm.trans
      ((congrArg ((D'.transition WalkingSpan.Hom.fst).app ⊤) (hpair .left)).trans
        (D'.transition_app_π_app WalkingSpan.Hom.fst ⊤ y))
  · exact hpair q

private lemma pushforward_hom_naturality_le_top {X : Scheme.{0}} {σ : X ⟶ X} {M : X.Modules}
    (L : (Scheme.Modules.pushforward σ).obj M ⟶ M) {U : X.Opens} (s : Γ(M, σ ⁻¹ᵁ ⊤)) :
    M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (L.app ⊤ s) =
      L.app U (M.presheaf.map (homOfLE (σ.preimage_mono (le_top : U ≤ ⊤))).op s) :=
  (NatTrans.naturality_apply L.mapPresheaf (homOfLE (le_top : U ≤ ⊤)).op s).symm

theorem colimTwistIso_equivariant (B : RLocCyclotomicBridge p hm hcop E) {pe w n : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (W' : BaseCuspWeightForm B pe (w + 12 * n)) (haFin : W'.aFin = W.aFin)
    (haInf : (W'.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) =
      (W.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) *
        ((((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ : _) : LOneK (pe * m) m (dvd_mul_left m pe)) ^ (12 * n)))
    (hF' : ∀ τ : ℍ, W'.F τ = W.F τ * _root_.ModularForm.discriminant τ ^ n) (a : (ZMod (pe * m))ˣ) :
    let C := mkChartBundle B pe
    let _ := C.crFin; let _ := C.domFin; let _ := C.icFin; let _ := C.crInf; let _ := C.domInf; let _ := C.icInf
    let _ := C.crOv; let _ := C.domOv; let _ := C.icOv; let _ := C.fK; let _ := C.algFin; let _ := C.fracFin
    let _ := C.algInf; let _ := C.fracInf; let _ := C.algOv; let _ := C.fracOv; have _ := C.openFin; have _ := C.openInf
    let S := baseChartActionData B W a; let S' := baseChartActionData B W' a
    let σ : colimit (colimF B pe) ⟶ colimit (colimF B pe) := S.σ
    let E₀ : FiniteLocallyFreeSheaf (projectiveLine B.RLoc) :=
      (InvertibleSheaf.toFiniteLocallyFree (projectiveLine B.RLoc)).obj (𝒪_proj1 B.RLoc (n : ℤ))
    let E_colim := (FiniteLocallyFreeSheaf.pullback (νColim B (pe := pe))).obj E₀
    let L := (Scheme.Modules.pullback (νColim B (pe := pe))).obj (𝒪_proj1 B.RLoc (n : ℤ)).obj
    let eL : L ≅ E_colim.obj := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (νColim B) E₀).symm
    let κ_colim : E_colim.obj ⟶ ((FiniteLocallyFreeSheaf.pullback σ).obj E_colim).obj :=
      eL.inv ≫ (pullbackInvTri σ (νColim B) (hσ_ν_aux B a) E₀.obj).hom ≫
        (Scheme.Modules.pullback σ).map eL.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ E_colim).symm
    let D : TauCeti.ModulesGlueData (colimF B pe) := chartGlueDataW B W
    let D' : TauCeti.ModulesGlueData (colimF B pe) := chartGlueDataW B W'
    let D_act : (Scheme.Modules.pushforward σ).obj D.glued ⟶ D.glued := chartGlueDataOfRel_lift_end C.rFin
      C.rInf C.hFin C.hInf W.aFin W.aInf (C.rFin C.uFin) (C.rInf C.uInf) w (hj_mul_aux B (pe := pe)) (hrel_aux B W) S
    let D'_act : (Scheme.Modules.pushforward σ).obj D'.glued ⟶ D'.glued := chartGlueDataOfRel_lift_end C.rFin
      C.rInf C.hFin C.hInf W'.aFin W'.aInf (C.rFin C.uFin) (C.rInf C.uInf) (w + 12 * n)
      (hj_mul_aux B (pe := pe)) (hrel_aux B W') S'
    let L_twist : (Scheme.Modules.pushforward σ).obj (E_colim.obj ⊗ D.glued) ⟶ E_colim.obj ⊗ D.glued :=
      (Scheme.Modules.pushforward σ).map (κ_colim ▷ D.glued) ≫ (pfTensorLeftIso σ E_colim).inv.app D.glued ≫
        (E_colim.obj ◁ D_act)
    let φ_colim : E_colim.obj ⊗ D.glued ≅ D'.glued := (eL.symm ⊗ᵢ Iso.refl D.glued) ≪≫ colimTwistIso B W W' haFin haInf
    ∀ s : Γ(E_colim.obj ⊗ D.glued, ⊤),
      D'_act.app ⊤ (φ_colim.hom.app ⊤ s) = φ_colim.hom.app ⊤ (L_twist.app ⊤ s) := by
  intro C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S S' σ E₀ E_colim L eL κ_colim D D' D_act D'_act L_twist φ_colim s
  refine modulesGlueData_pair_ext D' _ _ fun q ↦ ?_
  let ι_q := colimit.ι (colimF B pe) (.some q); let U_q := ι_q.opensRange
  let i_q : U_q ⟶ ⊤ := homOfLE le_top
  refine injective_pushforward_map_opensRange_top ι_q (D'.obj (.some q)) ?_
  let φs : Γ(D'.glued, ⊤) := φ_colim.hom.app ⊤ s
  have hpf_top : D'.glued.presheaf.map (homOfLE (σ.preimage_mono (le_top : U_q ≤ ⊤))).op φs =
      ((Scheme.Modules.pushforward σ).map φ_colim.hom).app U_q
        (((Scheme.Modules.pushforward σ).obj (E_colim.obj ⊗ D.glued)).presheaf.map i_q.op s) :=
    modules_hom_naturality_apply φ_colim.hom (homOfLE (σ.preimage_mono le_top)) s
  rw [modules_hom_naturality_apply (D'.π (.some q)) i_q, modules_hom_naturality_apply (D'.π (.some q)) i_q]
  change (D'.π (.some q)).app U_q (D'.glued.presheaf.map i_q.op (D'_act.app ⊤ φs)) =
    (D'.π (.some q)).app U_q (D'.glued.presheaf.map i_q.op (φ_colim.hom.app ⊤ (L_twist.app ⊤ s)))
  rw [pushforward_hom_naturality_le_top D'_act φs, hpf_top,
    modules_hom_naturality_apply φ_colim.hom i_q, pushforward_hom_naturality_le_top L_twist s]
  let t : Γ((Scheme.Modules.pushforward σ).obj (E_colim.obj ⊗ D.glued), U_q) :=
    ((Scheme.Modules.pushforward σ).obj (E_colim.obj ⊗ D.glued)).presheaf.map i_q.op s
  let hmN := dvd_mul_left m pe
  have hσ : IsIso σ := by
    change IsIso (C.isoY0.inv ≫ (yZeroAut B hmN a⁻¹).asIso.hom ≫ C.isoY0.hom); infer_instance
  have hσ_q : IsIso (S.σ_j (.some q)) := by
    let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    cases q with
    | left => change IsIso (Scheme.Spec.mapIso (gActionFinChart B hmN a⁻¹).toRingEquiv.toCommRingCatIso.op).hom; infer_instance
    | right => change IsIso (Scheme.Spec.mapIso (gActionInfChart B hmN a⁻¹).toRingEquiv.toCommRingCatIso.op).hom; infer_instance
  let V_q := σ ⁻¹ᵁ U_q
  have hUq : V_q = U_q := @preimage_opensRange_eq_of_commSq (colimF B pe) _ q σ hσ (S.σ_j (.some q)) hσ_q
    (instIsOpenImmersion_colimF_pair B pe q) (S.hw (.some q))
  have haff_q : IsAffine ((colimF B pe).obj (.some q)) := by cases q <;> exact inferInstanceAs (IsAffine (Spec _))
  have hV_q_aff : IsAffineOpen V_q := by rw [hUq]; exact @IsAffine.of_isIso _ _ ι_q.isoOpensRange.inv inferInstance haff_q
  have _ : (𝒪_proj1 B.RLoc (n : ℤ)).obj.IsQuasicoherent := inferInstance
  have _ : L.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback _ _
  have _ : E_colim.obj.IsQuasicoherent := (FiniteLocallyFreeSheaf.toQuasicoherent _ |>.obj E_colim).property
  have _ : D.glued.IsQuasicoherent := (chartGlueDataW_qc_ft B W).1
  let μ_V := Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V_q) E_colim.obj D.glued
  let μEquiv : Γ(E_colim.obj, V_q) ⊗[Γ(colimit (colimF B pe), V_q)] Γ(D.glued, V_q) ≃ₗ[Γ(colimit (colimF B pe), V_q)]
      Γ(E_colim.obj ⊗ D.glued, V_q) :=
    LinearEquiv.ofBijective μ_V.hom (Scheme.Modules.bijective_μ_sectionsFunctor E_colim.obj D.glued hV_q_aff)
  obtain ⟨u, hu⟩ := μEquiv.surjective (t : Γ(E_colim.obj ⊗ D.glued, V_q))
  suffices h : ∀ x : Γ(E_colim.obj, V_q) ⊗[Γ(colimit (colimF B pe), V_q)] Γ(D.glued, V_q),
      (D'.π (.some q)).app U_q (D'_act.app U_q (((Scheme.Modules.pushforward σ).map φ_colim.hom).app U_q (μEquiv x))) =
      (D'.π (.some q)).app U_q (φ_colim.hom.app U_q (L_twist.app U_q (μEquiv x))) by
    change (D'.π (.some q)).app U_q (D'_act.app U_q (((Scheme.Modules.pushforward σ).map φ_colim.hom).app U_q t)) =
      (D'.π (.some q)).app U_q (φ_colim.hom.app U_q (L_twist.app U_q t))
    rw [← hu]; exact h u
  intro x
  induction x using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ =>
    let F_L : Γ((Scheme.Modules.pushforward σ).obj (E_colim.obj ⊗ D.glued), U_q) →+
        Γ((Scheme.Modules.pushforward (colimit.ι (colimF B pe) (.some q))).obj (D'.obj (.some q)), U_q) :=
      (Scheme.Modules.Hom.app (D'.π (.some q)) U_q).hom.comp ((Scheme.Modules.Hom.app D'_act U_q).hom.comp
        (Scheme.Modules.Hom.app ((Scheme.Modules.pushforward σ).map φ_colim.hom) U_q).hom)
    let F_R : Γ((Scheme.Modules.pushforward σ).obj (E_colim.obj ⊗ D.glued), U_q) →+
        Γ((Scheme.Modules.pushforward (colimit.ι (colimF B pe) (.some q))).obj (D'.obj (.some q)), U_q) :=
      (Scheme.Modules.Hom.app (D'.π (.some q)) U_q).hom.comp ((Scheme.Modules.Hom.app φ_colim.hom U_q).hom.comp
        (Scheme.Modules.Hom.app L_twist U_q).hom)
    have hx : μEquiv (u₁ + u₂) = μEquiv u₁ + μEquiv u₂ := LinearEquiv.map_add μEquiv u₁ u₂
    exact (congrArg F_L hx).trans <| (map_add F_L (μEquiv u₁) (μEquiv u₂)).trans <|
      (congrArg₂ (· + ·) hu₁ hu₂).trans <| (map_add F_R (μEquiv u₁) (μEquiv u₂)).symm.trans (congrArg F_R hx).symm
  | tmul e_V d_V =>
    let U_proj := Proj.basicOpen (homogeneousSubmodule B.RLoc (Fin 2 → B.RLoc)) (projectiveLine.coord B.RLoc (pairProjIdx q))
    let hU_proj : U_q ≤ νColim B ⁻¹ᵁ U_proj := fun _ ⟨y, hy⟩ ↦
      hy ▸ (preimage_colimit_ι_pair_νColim B (pe := pe) q ▸ trivial : y ∈ (ι_q ≫ νColim B) ⁻¹ᵁ U_proj)
    let s_q := Proj.twistingSheaf.chartGenerator (n : ℤ) (projectiveLine.coord B.RLoc (pairProjIdx q))
      (projectiveLine.coord_mem B.RLoc (pairProjIdx q)) U_proj le_rfl
    let gen_Uq : Γ(L, U_q) := (νColim B).pullbackSectionsLE (𝒪_proj1 B.RLoc (n : ℤ)).obj U_proj U_q hU_proj s_q
    let gen_Vq_L : Γ(L, V_q) := L.presheaf.map (eqToHom hUq).op gen_Uq
    let gen_Vq : Γ(E_colim.obj, V_q) := eL.hom.app V_q gen_Vq_L
    obtain ⟨c₀, hc₀⟩ := surjective_gen_opensRange B (n := n) q (L.presheaf.map (eqToHom hUq.symm).op (eL.inv.app V_q e_V))
    have hc_V : e_V = ((colimit (colimF B pe)).presheaf.map (eqToHom hUq).op c₀) • gen_Vq := by
      have hm := congrArg (L.presheaf.map (eqToHom hUq).op) hc₀
      rw [L.map_smul] at hm
      change L.presheaf.map (eqToHom hUq).op (L.presheaf.map (eqToHom hUq.symm).op (eL.inv.app V_q e_V)) = _ at hm
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        L.presheaf.map_id, ConcreteCategory.id_apply] at hm
      have h2 := congrArg (eL.hom.app V_q) hm
      rwa [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, eL.inv_hom_id,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply, Scheme.Modules.Hom.app_smul] at h2
    obtain ⟨r, hr⟩ := surjective_app_of_isIso σ U_q ((colimit (colimF B pe)).presheaf.map (eqToHom hUq).op c₀)
    let rhs_sm : Γ((Scheme.Modules.pushforward σ).obj (E_colim.obj ⊗ D.glued), U_q) := μEquiv (gen_Vq ⊗ₜ d_V)
    have hsm : μEquiv (e_V ⊗ₜ d_V) = r • rhs_sm :=
      pushforward_μ_smul σ E_colim.obj D.glued U_q r _ hr e_V gen_Vq d_V hc_V
    change (D'.π (.some q)).app U_q (D'_act.app U_q (((Scheme.Modules.pushforward σ).map φ_colim.hom).app U_q
        (μEquiv (e_V ⊗ₜ d_V)))) =
      (D'.π (.some q)).app U_q (φ_colim.hom.app U_q (L_twist.app U_q (μEquiv (e_V ⊗ₜ d_V))))
    rw [hsm, Scheme.Modules.Hom.app_smul ((Scheme.Modules.pushforward σ).map φ_colim.hom) r rhs_sm]
    erw [Scheme.Modules.Hom.app_smul D'_act r]
    rw [Scheme.Modules.Hom.app_smul (D'.π (.some q)) r, Scheme.Modules.Hom.app_smul L_twist r rhs_sm,
      Scheme.Modules.Hom.app_smul φ_colim.hom r, Scheme.Modules.Hom.app_smul (D'.π (.some q)) r]; congr 1
    have h_pre_Uq : ι_q ⁻¹ᵁ U_q = ⊤ := by ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩
    have h_pre_Vq : ι_q ⁻¹ᵁ V_q = ⊤ := by rw [hUq]; exact h_pre_Uq
    refine (ConcreteCategory.bijective_of_isIso ((D'.obj (.some q)).presheaf.mapIso (eqToIso h_pre_Uq.symm).op).hom).1 ?_
    change (D'.obj (.some q)).presheaf.map (eqToHom h_pre_Uq.symm).op ((D'.π (.some q)).app U_q
        (D'_act.app U_q (((Scheme.Modules.pushforward σ).map φ_colim.hom).app U_q (μ_V.hom (gen_Vq ⊗ₜ d_V))))) =
      (D'.obj (.some q)).presheaf.map (eqToHom h_pre_Uq.symm).op ((D'.π (.some q)).app U_q
        (φ_colim.hom.app U_q (L_twist.app U_q (μ_V.hom (gen_Vq ⊗ₜ d_V)))))
    let e₁ : Γ(E_colim.obj, U_q) := eL.hom.app U_q gen_Uq; let d₁ : Γ((Scheme.Modules.pushforward σ).obj D.glued, U_q) := d_V
    have hκ_step : ((Scheme.Modules.pushforward σ).map (κ_colim ▷ D.glued)).app U_q (μ_V.hom (gen_Vq ⊗ₜ d_V)) =
        ((pfTensorLeftIso σ E_colim).hom.app D.glued).app U_q ((Functor.LaxMonoidal.μ
          (Scheme.Modules.sectionsFunctor U_q) E_colim.obj ((Scheme.Modules.pushforward σ).obj D.glued)).hom
          (e₁ ⊗ₜ d₁)) := by
      rw [Scheme.Modules.pushforward_map_app]; change ((κ_colim ▷ D.glued).app V_q) (μ_V.hom (gen_Vq ⊗ₜ d_V)) = _
      rw [whiskerRight_app_μ, pfTensorLeftIso_hom_app_μ_tmul σ E_colim D.glued U_q e₁ d₁]
      refine congrArg (fun x ↦ (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V_q)
        ((FiniteLocallyFreeSheaf.pullback σ).obj E_colim).obj D.glued).hom (x ⊗ₜ d_V)) ?_
      have hnat_eL : σ.pullbackSections E_colim.obj U_q (eL.hom.app U_q gen_Uq) =
          ((Scheme.Modules.pullback σ).map eL.hom).app V_q (σ.pullbackSections L U_q gen_Uq) :=
        (Scheme.Hom.pullbackSections_naturality σ L U_q eL.hom gen_Uq).symm
      have hinv := pullbackInvTri_inv_pullbackSectionsLE σ (νColim B) (hσ_ν_aux B a)
        (𝒪_proj1 B.RLoc (n : ℤ)).obj U_proj U_q hU_proj s_q
      have htri : σ.pullbackSections L U_q gen_Uq =
          (pullbackInvTri σ (νColim B) (hσ_ν_aux B a) (𝒪_proj1 B.RLoc (n : ℤ)).obj).hom.app V_q gen_Vq_L := by
        have h0 := congrArg ((pullbackInvTri σ (νColim B) (hσ_ν_aux B a) _).hom.app V_q) hinv
        rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id,
          Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at h0
        rw [h0]; congr 1
        exact (Scheme.Hom.presheaf_map_pullbackSectionsLE (νColim B) _ U_proj U_q hU_proj (eqToHom hUq) s_q).symm
      have hκ_v : κ_colim.app V_q gen_Vq =
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ E_colim).symm).app (σ ⁻¹ᵁ U_q)
            (((Scheme.Modules.pullback σ).map eL.hom).app V_q
              ((pullbackInvTri σ (νColim B) (hσ_ν_aux B a) _).hom.app V_q gen_Vq_L)) := by
        dsimp only [κ_colim]
        rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
          ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
        have hid_eL : eL.inv.app V_q gen_Vq = gen_Vq_L := by
          change eL.inv.app V_q (eL.hom.app V_q gen_Vq_L) = gen_Vq_L
          rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, eL.hom_inv_id,
            Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
        rw [hid_eL]; rfl
      erw [hκ_v, ← htri, ← hnat_eL]; rfl
    have hL_tw : L_twist.app U_q (μ_V.hom (gen_Vq ⊗ₜ d_V)) =
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U_q)
          E_colim.obj D.glued).hom (e₁ ⊗ₜ D_act.app U_q d₁) := by
      let m_u : Γ((Scheme.Modules.pushforward σ).obj (E_colim.obj ⊗ D.glued), U_q) := μ_V.hom (gen_Vq ⊗ₜ d_V)
      let e₁_s : (Scheme.Modules.sectionsFunctor U_q).obj E_colim.obj := e₁
      let d₁_s : (Scheme.Modules.sectionsFunctor U_q).obj ((Scheme.Modules.pushforward σ).obj D.glued) := d₁
      change L_twist.app U_q m_u = _
      dsimp only [L_twist]; rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
        ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      have hid_pf : ((pfTensorLeftIso σ E_colim).inv.app D.glued).app U_q (((pfTensorLeftIso σ E_colim).hom.app D.glued).app U_q
          ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U_q) E_colim.obj
            ((Scheme.Modules.pushforward σ).obj D.glued)).hom (e₁_s ⊗ₜ d₁_s))) =
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U_q) E_colim.obj
            ((Scheme.Modules.pushforward σ).obj D.glued)).hom (e₁_s ⊗ₜ d₁_s) := by
        change (((pfTensorLeftIso σ E_colim).hom.app D.glued ≫ (pfTensorLeftIso σ E_colim).inv.app D.glued).app U_q _) = _
        rw [(pfTensorLeftIso σ E_colim).hom_inv_id_app, Scheme.Modules.Hom.id_app]; rfl
      rw [hκ_step, hid_pf]
      change (E_colim.obj ◁ D_act).app U_q ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U_q)
          E_colim.obj ((Scheme.Modules.pushforward σ).obj D.glued)).hom (e₁ ⊗ₜ d₁)) = _
      rw [whiskerLeft_app_μ]
    let φ_tw : L ⊗ D.glued ≅ D'.glued := colimTwistIso B W W' haFin haInf
    have hid_eL : ∀ (V : (colimit (colimF B pe)).Opens) (z : Γ(L, V)), eL.symm.hom.app V (eL.hom.app V z) = z := fun V z ↦ by
      change eL.inv.app V (eL.hom.app V z) = z
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, eL.hom_inv_id,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    have hφ_rhs : φ_colim.hom.app U_q (L_twist.app U_q (μ_V.hom (gen_Vq ⊗ₜ d_V))) =
        φ_tw.hom.app U_q ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U_q) L D.glued).hom
          (gen_Uq ⊗ₜ D_act.app U_q d₁)) := by
      rw [hL_tw]
      have hid : (eL.inv.app U_q e₁ : (Scheme.Modules.sectionsFunctor U_q).obj L) = gen_Uq := hid_eL U_q gen_Uq
      let d_u : (Scheme.Modules.sectionsFunctor U_q).obj D.glued := D_act.app U_q d₁
      exact (colimTwist_eqToIso_comp eL φ_tw U_q e₁ (D_act.app U_q d₁)).trans
        (congrArg (fun g : (Scheme.Modules.sectionsFunctor U_q).obj L ↦
          φ_tw.hom.app U_q ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U_q) L D.glued).hom (g ⊗ₜ d_u))) hid)
    have hφ_lhs : ((Scheme.Modules.pushforward σ).map φ_colim.hom).app U_q (μ_V.hom (gen_Vq ⊗ₜ d_V)) =
        φ_tw.hom.app V_q ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V_q) L D.glued).hom
          (gen_Vq_L ⊗ₜ d_V)) := by
      let x_V : Γ(E_colim.obj ⊗ D.glued, V_q) := μ_V.hom (gen_Vq ⊗ₜ d_V)
      change ((Scheme.Modules.pushforward σ).map φ_colim.hom).app U_q x_V = _
      rw [Scheme.Modules.pushforward_map_app]
      have hid : (eL.inv.app V_q gen_Vq : (Scheme.Modules.sectionsFunctor V_q).obj L) = gen_Vq_L := hid_eL V_q gen_Vq_L
      let d_s : (Scheme.Modules.sectionsFunctor V_q).obj D.glued := d_V
      exact (colimTwist_eqToIso_comp eL φ_tw V_q gen_Vq d_V).trans
        (congrArg (fun g : (Scheme.Modules.sectionsFunctor V_q).obj L ↦
          φ_tw.hom.app V_q ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V_q) L D.glued).hom (g ⊗ₜ d_s))) hid)
    rw [hφ_rhs, hφ_lhs]
    let α'_act := S'.α_j C.hFin C.hInf (C.rFin C.uFin) (C.rInf C.uInf) (w + 12 * n) (hj_mul_aux B (pe := pe))
      (hrel_aux B W') (.some q)
    let α_act := S.α_j C.hFin C.hInf (C.rFin C.uFin) (C.rInf C.uInf) w (hj_mul_aux B (pe := pe)) (hrel_aux B W) (.some q)
    let lhs_in := φ_tw.hom.app V_q ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V_q) L D.glued).hom
      (gen_Vq_L ⊗ₜ d_V))
    have hLHS : (D'.obj (.some q)).presheaf.map (eqToHom h_pre_Uq.symm).op ((D'.π (.some q)).app U_q (D'_act.app U_q lhs_in)) =
        α'_act.app ⊤ ((D'.obj (.some q)).presheaf.map (eqToHom h_pre_Vq.symm).op ((D'.π (.some q)).app V_q lhs_in)) :=
      chartGlueData_lift_end_π_app (chartGlueDataW B W') S'.σ S'.σ_j S'.hw
        (S'.α_j C.hFin C.hInf (C.rFin C.uFin) (C.rInf C.uInf) (w + 12 * n) (hj_mul_aux B (pe := pe)) (hrel_aux B W'))
        (chartGlueDataOfRel_lift_compat C.rFin C.rInf C.hFin C.hInf W'.aFin W'.aInf
          (C.rFin C.uFin) (C.rInf C.uInf) (w + 12 * n) (hj_mul_aux B (pe := pe)) (hrel_aux B W') S')
        (.some q) U_q h_pre_Uq h_pre_Vq lhs_in
    have hRHS_d : (D.obj (.some q)).presheaf.map (eqToHom h_pre_Uq.symm).op ((D.π (.some q)).app U_q (D_act.app U_q d₁)) =
        α_act.app ⊤ ((D.obj (.some q)).presheaf.map (eqToHom h_pre_Vq.symm).op ((D.π (.some q)).app V_q d_V)) :=
      chartGlueData_lift_end_π_app (chartGlueDataW B W) S.σ S.σ_j S.hw
        (S.α_j C.hFin C.hInf (C.rFin C.uFin) (C.rInf C.uInf) w (hj_mul_aux B (pe := pe)) (hrel_aux B W))
        (chartGlueDataOfRel_lift_compat C.rFin C.rInf C.hFin C.hInf W.aFin W.aInf
          (C.rFin C.uFin) (C.rInf C.uInf) w (hj_mul_aux B (pe := pe)) (hrel_aux B W) S)
        (.some q) U_q h_pre_Uq h_pre_Vq d₁
    let hpre := preimage_colimit_ι_comp_νColim B (pe := pe)
    let φ_chart := absChartTwistIso C.rFin C.rInf C.hFin C.hInf (νColim B) hpre.1 hpre.2.1 hpre.2.2.1
      W.aFin W'.aFin W.aInf W'.aInf (C.rFin C.uFin) (C.rInf C.uInf) w n (hj_mul_aux B (pe := pe))
      (hrel_aux B W) (hrel_aux B W') haFin (haInf_colim_aux B W W' haInf)
    let L_q := (Scheme.Modules.pullback (ι_q ≫ νColim B (pe := pe))).obj (𝒪_proj1 B.RLoc (n : ℤ)).obj
    have hRHS_chart := colimTwistIso_app_chart B W W' haFin haInf q U_q h_pre_Uq gen_Uq (D_act.app U_q d₁)
    have hLHS_chart := colimTwistIso_app_chart B W W' haFin haInf q V_q h_pre_Vq gen_Vq_L d_V
    have hgen_Uq_top := chart_gen_of_pullbackSectionsLE B (n := n) q U_q h_pre_Uq hU_proj
    have hgen_Vq_top := chart_gen_of_pullbackSectionsLE B (n := n) q V_q h_pre_Vq (hUq ▸ hU_proj)
    dsimp only at hgen_Uq_top hgen_Vq_top
    have hgen_Vq_eq : (νColim B).pullbackSectionsLE (𝒪_proj1 B.RLoc (n : ℤ)).obj U_proj V_q (hUq ▸ hU_proj) s_q = gen_Vq_L :=
      (Scheme.Hom.presheaf_map_pullbackSectionsLE (νColim B) _ U_proj U_q hU_proj (eqToHom hUq) s_q).symm
    rw [hgen_Vq_eq] at hgen_Vq_top
    let b_q := absChartGen C.rFin C.rInf (νColim B) hpre.1 hpre.2.1 hpre.2.2.1 n (.some q)
    have hb_q : (ι_q ≫ νColim B).pullbackSectionsLE (𝒪_proj1 B.RLoc (n : ℤ)).obj U_proj ⊤
        (preimage_colimit_ι_pair_νColim B q).ge s_q = b_q := by cases q <;> rfl
    rw [hb_q] at hgen_Uq_top hgen_Vq_top
    let d_top : Γ((chartGlueDataW B W).obj (.some q), ⊤) :=
      (D.obj (.some q)).presheaf.map (eqToHom h_pre_Vq.symm).op ((D.π (.some q)).app V_q d_V)
    have h1 := hLHS.trans (congrArg (α'_act.app ⊤) hLHS_chart); erw [hgen_Vq_top] at h1
    have h2 := hRHS_chart; erw [hgen_Uq_top] at h2
    have h2' := h2.trans (congrArg (fun d₀ ↦ (φ_chart (.some q)).hom.app ⊤ ((Functor.LaxMonoidal.μ
      (Scheme.Modules.sectionsFunctor ⊤) L_q (D.obj (.some q))).hom (b_q ⊗ₜ d₀))) hRHS_d)
    exact (h1.trans (colimTwistIso_chart_pair B W W' haFin haInf hF' a q d_top)).trans h2'.symm

end ColimTwistEquivariance

end Lib.HilbertModularForms.Silliman.DegreeOne
