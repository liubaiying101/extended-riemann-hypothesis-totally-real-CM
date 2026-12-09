module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherTensorHelpers
import Mathlib.Tactic.HaveI

/-!
# Tensor-Product Evaluation & Integral Polynomial on `unramifiedCurve U c`

Constructs `exists_tensorProd_monic_and_bir_of_unramified`: for any affine open
`W ≤ (U.G.X c).U_ab.toScheme` and any section `u_unr ∈ Γ(unramifiedCurve U c, p_unr ⁻¹ᵁ W)`,
produces a monic polynomial `P_pol` over `Γ(W, ⊤) ⊗_{U.G.OGlob} U.S.OUnr` satisfied by
`ofSection u_unr (.of ℂ) q_unr` at every `ℂ`-point `q_unr` above `(X.ηU τ, Spec.map φO)`, and
(when `W ≤ B.W_ab`) an element `c_u` of `Γ(W, ⊤) ⊗_{U.G.OGlob} U.S.OUnr` matching `ofSection u_unr`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter IsLocalRing
  Limits NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  New New.PointFn
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section TensorProdFinite

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private def unrUB (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens) (hW : IsAffineOpen W)
    (u_unr : Γ(unramifiedCurve U c, unramifiedToUab U c ⁻¹ᵁ W))
    [Algebra U.G.OGlob Γ(unrAW U c W, ⊤)]
    (halg_B : algebraMap U.G.OGlob Γ(unrAW U c W, ⊤) =
      (unrιAW U c W ≫ unrSAug U c).appTop.hom.comp (Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom) :
    Γ(unrAW U c W, ⊤) ⊗[U.G.OGlob] OUnrAlg U :=
  (Scheme.ΓSpecIso (.of (Γ(unrAW U c W, ⊤) ⊗[U.G.OGlob] OUnrAlg U))).hom.hom
    ((unrIsoAug U c W hW halg_B).inv.appTop.hom
      ((unrEW U c W).hom.appTop.hom ((unramifiedToUab U c ⁻¹ᵁ W).topIso.inv.hom u_unr)))

private def unrQUnrW (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens) (τ : HilbertHalfSpace F)
    (q_W_pt : Spec (.of ℂ) ⟶ W.toScheme) (hqW : q_W_pt ≫ W.ι = (U.G.X c).ηU τ)
    (q_unr : Spec (.of ℂ) ⟶ unramifiedCurve U c) (hq_ab : q_unr ≫ unramifiedToUab U c = (U.G.X c).ηU τ) :
    Spec (.of ℂ) ⟶ (unramifiedToUab U c ⁻¹ᵁ W).toScheme :=
  IsOpenImmersion.lift (unramifiedToUab U c ⁻¹ᵁ W).ι q_unr (fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨⟨q_unr x, by
    change (unramifiedToUab U c) (q_unr x) ∈ W
    rw [← Scheme.Hom.comp_apply, hq_ab, ← hqW, Scheme.Hom.comp_apply]; exact (q_W_pt x).2⟩, rfl⟩)

private def unrEvalBS (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens) (hW : IsAffineOpen W)
    [Algebra U.G.OGlob Γ(unrAW U c W, ⊤)]
    (halg_B : algebraMap U.G.OGlob Γ(unrAW U c W, ⊤) =
      (unrιAW U c W ≫ unrSAug U c).appTop.hom.comp (Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom)
    (τ : HilbertHalfSpace F) (q_W_pt : Spec (.of ℂ) ⟶ W.toScheme) (hqW : q_W_pt ≫ W.ι = (U.G.X c).ηU τ)
    (q_unr : Spec (.of ℂ) ⟶ unramifiedCurve U c) (hq_ab : q_unr ≫ unramifiedToUab U c = (U.G.X c).ηU τ) :
    Γ(unrAW U c W, ⊤) ⊗[U.G.OGlob] OUnrAlg U →+* ℂ :=
  (Scheme.ΓSpecIso (.of ℂ)).hom.hom.comp
    ((((unrQUnrW U c W τ q_W_pt hqW q_unr hq_ab ≫ (unrEW U c W).inv ≫
        (unrIsoAug U c W hW halg_B).hom).appTop).hom).comp
      (Scheme.ΓSpecIso (.of (Γ(unrAW U c W, ⊤) ⊗[U.G.OGlob] OUnrAlg U))).inv.hom)

private def unrPsiW (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens)
    [Algebra U.G.OGlob Γ(W.toScheme, ⊤)]
    (halg_W : algebraMap U.G.OGlob Γ(W.toScheme, ⊤) =
      (unrWBaseHom U c W).appTop.hom.comp (Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom)
    (τ : HilbertHalfSpace F) (q_W_pt : Spec (.of ℂ) ⟶ W.toScheme)
    (hqW : q_W_pt ≫ W.ι = (U.G.X c).ηU τ) :
    letI : Algebra U.G.OGlob ℂ := U.G.ιO.toAlgebra
    Γ(W.toScheme, ⊤) →ₐ[U.G.OGlob] ℂ :=
  letI : Algebra U.G.OGlob ℂ := U.G.ιO.toAlgebra
  { toRingHom := (Scheme.ΓSpecIso (.of ℂ)).hom.hom.comp q_W_pt.appTop.hom
    commutes' := fun r ↦ by
      have hcomp : q_W_pt ≫ unrWBaseHom U c W = Spec.map (CommRingCat.ofHom U.G.ιO) := by
        change (q_W_pt ≫ W.ι) ≫ (U.G.X c).U_ab.ι ≫ (U.G.C c).scheme.hom = _
        rw [hqW, ← Category.assoc, (U.G.X c).ηU_eq, ((U.G.C c).point τ).w]; rfl
      have halg_r : algebraMap U.G.OGlob Γ(W.toScheme, ⊤) r =
          (unrWBaseHom U c W).appTop.hom ((Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom r) := by
        rw [halg_W]; rfl
      have hcomp_app : q_W_pt.appTop.hom ((unrWBaseHom U c W).appTop.hom
          ((Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom r)) =
          (q_W_pt ≫ unrWBaseHom U c W).appTop.hom ((Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom r) := rfl
      change (Scheme.ΓSpecIso (.of ℂ)).hom.hom
        (q_W_pt.appTop.hom (algebraMap U.G.OGlob Γ(W.toScheme, ⊤) r)) = U.G.ιO r
      rw [halg_r, hcomp_app, hcomp]
      have hnat := ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom U.G.ιO)).symm r
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at hnat
      rw [hnat]
      exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℂ)).inv_hom_id (U.G.ιO r) }

private lemma unr_evalStep (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens) (hW : IsAffineOpen W) (φO : U.S.OUnr →+* ℂ)
    (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (u_unr : Γ(unramifiedCurve U c, unramifiedToUab U c ⁻¹ᵁ W))
    [Algebra U.G.OGlob Γ(W.toScheme, ⊤)]
    (halg_W : algebraMap U.G.OGlob Γ(W.toScheme, ⊤) =
      (unrWBaseHom U c W).appTop.hom.comp (Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom)
    [Algebra Γ(W.toScheme, ⊤) Γ(unrAW U c W, ⊤)]
    (halg_AB : algebraMap Γ(W.toScheme, ⊤) Γ(unrAW U c W, ⊤) = (unrQW U c W).appTop.hom)
    [Algebra U.G.OGlob Γ(unrAW U c W, ⊤)] [IsScalarTower U.G.OGlob Γ(W.toScheme, ⊤) Γ(unrAW U c W, ⊤)]
    (halg_B : algebraMap U.G.OGlob Γ(unrAW U c W, ⊤) =
      (unrιAW U c W ≫ unrSAug U c).appTop.hom.comp (Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom)
    (τ : HilbertHalfSpace F) (q_W_pt : Spec (.of ℂ) ⟶ W.toScheme)
    (hqW : q_W_pt ≫ W.ι = (U.G.X c).ηU τ)
    (q_unr : Spec (.of ℂ) ⟶ unramifiedCurve U c)
    (hq_ab : q_unr ≫ unramifiedToUab U c = (U.G.X c).ηU τ)
    (hq_base : q_unr ≫ unramifiedToBase U c = Spec.map (CommRingCat.ofHom φO)) :
    letI : Algebra U.G.OGlob ℂ := U.G.ιO.toAlgebra
    let incl_AB : Γ(W.toScheme, ⊤) ⊗[U.G.OGlob] OUnrAlg U →ₐ[U.G.OGlob]
        Γ(unrAW U c W, ⊤) ⊗[U.G.OGlob] OUnrAlg U :=
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom U.G.OGlob _ _) (AlgHom.id U.G.OGlob _)
    ofSection u_unr (.of ℂ) q_unr =
        unrEvalBS U c W hW halg_B τ q_W_pt hqW q_unr hq_ab (unrUB U c W hW u_unr halg_B) ∧
      (unrEvalBS U c W hW halg_B τ q_W_pt hqW q_unr hq_ab).comp incl_AB.toRingHom =
        (Algebra.TensorProduct.lift (unrPsiW U c W halg_W τ q_W_pt hqW)
          (unrEvalPtAlg U φO hφO) (fun _ _ ↦ mul_comm _ _)).toRingHom := by
  let _ : Algebra U.G.OGlob ℂ := U.G.ιO.toAlgebra
  let _ : IsAffine W.toScheme := hW
  let incl_AB : Γ(W.toScheme, ⊤) ⊗[U.G.OGlob] OUnrAlg U →ₐ[U.G.OGlob]
      Γ(unrAW U c W, ⊤) ⊗[U.G.OGlob] OUnrAlg U :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom U.G.OGlob _ _) (AlgHom.id U.G.OGlob _)
  let W_unr := unramifiedToUab U c ⁻¹ᵁ W
  let q_unr_W := unrQUnrW U c W τ q_W_pt hqW q_unr hq_ab
  let q_aug_unr := q_unr_W ≫ (unrEW U c W).inv
  let q_specB := q_aug_unr ≫ (unrIsoAug U c W hW halg_B).hom
  let eval_BS := unrEvalBS U c W hW halg_B τ q_W_pt hqW q_unr hq_ab
  let u_B := unrUB U c W hW u_unr halg_B
  have hq_unr_W : q_unr_W ≫ W_unr.ι = q_unr := IsOpenImmersion.lift_fac _ _ _
  have hu_eq : ofSection u_unr (.of ℂ) q_unr = eval_BS u_B := by
    let u_top := (unrEW U c W).hom.appTop.hom (W_unr.topIso.inv.hom u_unr)
    have hu0 : W_unr.topIso.hom.hom (W_unr.topIso.inv.hom u_unr) = u_unr :=
      ConcreteCategory.congr_hom W_unr.topIso.inv_hom_id u_unr
    have h1 : ofSection u_unr (.of ℂ) (q_unr_W ≫ W_unr.ι) =
        ofSection (W_unr.topIso.inv.hom u_unr) (.of ℂ) q_unr_W := by
      conv_lhs => rw [← hu0]; exact New.PointFn.ofSection_topIso_hom (W_unr.topIso.inv.hom u_unr) q_unr_W
    have h2 : ofSection (W_unr.topIso.inv.hom u_unr) (.of ℂ) q_unr_W =
        ofSection u_top (.of ℂ) q_aug_unr := by
      have hcomp : q_unr_W = q_aug_unr ≫ (unrEW U c W).hom := by
        dsimp only [q_aug_unr]; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      conv_lhs => rw [hcomp]
      exact (New.PointFn.ofSection_appTop (p := (unrEW U c W).hom)
        (W_unr.topIso.inv.hom u_unr) (.of ℂ) q_aug_unr).symm
    have h3 : ofSection u_top (.of ℂ) q_aug_unr =
        ofSection ((Scheme.ΓSpecIso (.of (Γ(unrAW U c W, ⊤) ⊗[U.G.OGlob] OUnrAlg U))).inv.hom u_B)
          (.of ℂ) q_specB := by
      have hcomp : q_aug_unr = q_specB ≫ (unrIsoAug U c W hW halg_B).inv := by
        dsimp only [q_specB]; rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have huB : (unrIsoAug U c W hW halg_B).inv.appTop.hom u_top =
          (Scheme.ΓSpecIso (.of (Γ(unrAW U c W, ⊤) ⊗[U.G.OGlob] OUnrAlg U))).inv.hom u_B :=
        (ConcreteCategory.congr_hom
          (Scheme.ΓSpecIso (.of (Γ(unrAW U c W, ⊤) ⊗[U.G.OGlob] OUnrAlg U))).hom_inv_id
          ((unrIsoAug U c W hW halg_B).inv.appTop.hom u_top)).symm
      rw [← huB]; conv_lhs => rw [hcomp]
      exact (New.PointFn.ofSection_appTop (p := (unrIsoAug U c W hW halg_B).inv) u_top (.of ℂ) q_specB).symm
    rw [← hq_unr_W, h1, h2, h3, New.PointFn.ofSection_eq New.landsIn_top _]
    change (Scheme.ΓSpecIso (.of ℂ)).hom.hom ((q_specB.appLE ⊤ ⊤ _).hom _) = _
    congr 1
  refine ⟨hu_eq, RingHom.ext fun x ↦ ?_⟩
  have hcomp_ab : q_specB ≫ Spec.map (CommRingCat.ofHom incl_AB.toRingHom) =
      (q_aug_unr ≫ unrQWUnr U c W) ≫ (unrIsoAb U c W hW halg_W).hom := by
    dsimp only [q_specB]; rw [Category.assoc, ← unr_hq_spec U c W hW halg_W halg_AB, ← Category.assoc]
  have hfst_pt : (q_aug_unr ≫ unrQWUnr U c W) ≫
      pullback.fst (unrWBaseHom U c W) (unramifiedBaseMap U) = q_W_pt := by
    apply (cancel_mono W.ι).mp
    calc ((q_aug_unr ≫ unrQWUnr U c W) ≫ pullback.fst (unrWBaseHom U c W) (unramifiedBaseMap U)) ≫ W.ι
        = q_aug_unr ≫ (pullback.fst (unrιAW U c W ≫ unrSAug U c) (unramifiedBaseMap U) ≫
            unrQW U c W) ≫ W.ι := by
            simp only [unrQWUnr, Category.assoc, pullback.lift_fst]
      _ = q_aug_unr ≫ pullback.fst (unrιAW U c W ≫ unrSAug U c) (unramifiedBaseMap U) ≫
            unrιAW U c W ≫ unrPAug U c := by
            rw [Category.assoc (pullback.fst _ _)]; dsimp only [unrQW, unrιAW]
            rw [Scheme.Hom.resLE_comp_ι]
      _ = q_aug_unr ≫ (unrEW U c W).hom ≫ W_unr.ι ≫ unramifiedToOpen U c ≫ unrPAug U c := by
            rw [← Category.assoc (pullback.fst _ _)]
            have h1 : pullback.fst (unrιAW U c W ≫ unrSAug U c) (unramifiedBaseMap U) ≫ unrιAW U c W =
                ((unrEW U c W).hom ≫ W_unr.ι) ≫ unramifiedToOpen U c := by
              rw [unrEW_hom_ι]; dsimp only [unramifiedToOpen]; exact (pullback.lift_fst _ _ _).symm
            rw [h1]; simp only [Category.assoc]
      _ = q_unr ≫ unramifiedToUab U c := by
            dsimp only [q_aug_unr]; rw [Category.assoc q_unr_W, Iso.inv_hom_id_assoc,
              ← Category.assoc q_unr_W, hq_unr_W]
            dsimp only [unrPAug]; rfl
      _ = q_W_pt ≫ W.ι := hq_ab.trans hqW.symm
  have hsnd_pt : (q_aug_unr ≫ unrQWUnr U c W) ≫
      pullback.snd (unrWBaseHom U c W) (unramifiedBaseMap U) = Spec.map (CommRingCat.ofHom φO) := by
    calc (q_aug_unr ≫ unrQWUnr U c W) ≫ pullback.snd (unrWBaseHom U c W) (unramifiedBaseMap U)
        = q_aug_unr ≫ pullback.snd (unrιAW U c W ≫ unrSAug U c) (unramifiedBaseMap U) := by
            simp only [unrQWUnr, Category.assoc, pullback.lift_snd, Category.comp_id]
      _ = q_unr_W ≫ W_unr.ι ≫ unramifiedToBase U c := by
            dsimp only [q_aug_unr]; rw [Category.assoc, unrEW_inv_snd]
      _ = Spec.map (CommRingCat.ofHom φO) := by rw [← Category.assoc, hq_unr_W, hq_base]
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a s =>
    have h_mul : eval_BS (incl_AB (a ⊗ₜ[U.G.OGlob] s)) =
        eval_BS (incl_AB (a ⊗ₜ[U.G.OGlob] 1)) * eval_BS (incl_AB (1 ⊗ₜ[U.G.OGlob] s)) := by
      rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one a, one_mul s]
    change eval_BS (incl_AB (a ⊗ₜ[U.G.OGlob] s)) =
      unrPsiW U c W halg_W τ q_W_pt hqW a * unrEvalPtAlg U φO hφO s
    rw [h_mul]; congr 1
    · let incL_A : Γ(W.toScheme, ⊤) →+* Γ(W.toScheme, ⊤) ⊗[U.G.OGlob] OUnrAlg U :=
        (Algebra.TensorProduct.includeLeft :
          Γ(W.toScheme, ⊤) →ₐ[U.G.OGlob] Γ(W.toScheme, ⊤) ⊗[U.G.OGlob] OUnrAlg U).toRingHom
      change (Scheme.ΓSpecIso (.of ℂ)).hom.hom ((q_specB.appTop.hom
          ((Scheme.ΓSpecIso _).inv.hom (incl_AB.toRingHom (incL_A a))))) = _
      rw [specPtEval_comp_map q_specB incl_AB.toRingHom (incL_A a),
        specPtEval_comp_map (q_specB ≫ Spec.map (CommRingCat.ofHom incl_AB.toRingHom)) incL_A a]
      have hL_inv : (unrIsoAb U c W hW halg_W).inv ≫
          pullback.fst (unrWBaseHom U c W) (unramifiedBaseMap U) =
          Spec.map (CommRingCat.ofHom incL_A) ≫ W.toScheme.isoSpec.inv := by
        dsimp only [unrIsoAb, Iso.trans_inv, pullbackIsoLeft', pullbackIsoRight']
        rw [Category.assoc, Category.assoc, pullback.lift_fst, Category.comp_id,
          pullback.lift_fst, ← Category.assoc, pullbackSpecIso_inv_fst]; rfl
      have hL_ab : (unrIsoAb U c W hW halg_W).hom ≫ Spec.map (CommRingCat.ofHom incL_A) =
          pullback.fst (unrWBaseHom U c W) (unramifiedBaseMap U) ≫ W.toScheme.isoSpec.hom := by
        calc (unrIsoAb U c W hW halg_W).hom ≫ Spec.map (CommRingCat.ofHom incL_A)
            = (unrIsoAb U c W hW halg_W).hom ≫
                (Spec.map (CommRingCat.ofHom incL_A) ≫ W.toScheme.isoSpec.inv) ≫ W.toScheme.isoSpec.hom := by
                rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          _ = (unrIsoAb U c W hW halg_W).hom ≫
                ((unrIsoAb U c W hW halg_W).inv ≫
                  pullback.fst (unrWBaseHom U c W) (unramifiedBaseMap U)) ≫ W.toScheme.isoSpec.hom := by
                rw [← hL_inv]
          _ = pullback.fst (unrWBaseHom U c W) (unramifiedBaseMap U) ≫ W.toScheme.isoSpec.hom := by
                rw [← Category.assoc, Iso.hom_inv_id_assoc]
      have hpath : (q_specB ≫ Spec.map (CommRingCat.ofHom incl_AB.toRingHom)) ≫
          Spec.map (CommRingCat.ofHom incL_A) = q_W_pt ≫ W.toScheme.isoSpec.hom := by
        rw [hcomp_ab, Category.assoc, hL_ab, ← Category.assoc, hfst_pt]
      rw [hpath, specPtEval_isoSpec_hom q_W_pt a]; rfl
    · let incR_A : OUnrAlg U →+* Γ(W.toScheme, ⊤) ⊗[U.G.OGlob] OUnrAlg U :=
        (Algebra.TensorProduct.includeRight :
          OUnrAlg U →ₐ[U.G.OGlob] Γ(W.toScheme, ⊤) ⊗[U.G.OGlob] OUnrAlg U).toRingHom
      change (Scheme.ΓSpecIso (.of ℂ)).hom.hom ((q_specB.appTop.hom
          ((Scheme.ΓSpecIso _).inv.hom (incl_AB.toRingHom (incR_A s))))) = _
      rw [specPtEval_comp_map q_specB incl_AB.toRingHom (incR_A s),
        specPtEval_comp_map (q_specB ≫ Spec.map (CommRingCat.ofHom incl_AB.toRingHom)) incR_A s]
      have hR_inv : (unrIsoAb U c W hW halg_W).inv ≫
          pullback.snd (unrWBaseHom U c W) (unramifiedBaseMap U) =
          Spec.map (CommRingCat.ofHom incR_A) ≫ (specOUnrIsoAlg U).inv := by
        dsimp only [unrIsoAb, Iso.trans_inv, pullbackIsoLeft', pullbackIsoRight']
        rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
          Category.comp_id, ← Category.assoc, pullbackSpecIso_inv_snd]; rfl
      have hR_ab : (unrIsoAb U c W hW halg_W).hom ≫ Spec.map (CommRingCat.ofHom incR_A) =
          pullback.snd (unrWBaseHom U c W) (unramifiedBaseMap U) ≫ (specOUnrIsoAlg U).hom := by
        calc (unrIsoAb U c W hW halg_W).hom ≫ Spec.map (CommRingCat.ofHom incR_A)
            = (unrIsoAb U c W hW halg_W).hom ≫
                (Spec.map (CommRingCat.ofHom incR_A) ≫ (specOUnrIsoAlg U).inv) ≫ (specOUnrIsoAlg U).hom := by
                rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          _ = (unrIsoAb U c W hW halg_W).hom ≫
                ((unrIsoAb U c W hW halg_W).inv ≫
                  pullback.snd (unrWBaseHom U c W) (unramifiedBaseMap U)) ≫ (specOUnrIsoAlg U).hom := by
                rw [← hR_inv]
          _ = pullback.snd (unrWBaseHom U c W) (unramifiedBaseMap U) ≫ (specOUnrIsoAlg U).hom := by
                rw [← Category.assoc, Iso.hom_inv_id_assoc]
      have hpath : (q_specB ≫ Spec.map (CommRingCat.ofHom incl_AB.toRingHom)) ≫
          Spec.map (CommRingCat.ofHom incR_A) =
          Spec.map (CommRingCat.ofHom (φO.comp (oUnrAlgEquiv U).toRingHom)) := by
        rw [hcomp_ab, Category.assoc, hR_ab, ← Category.assoc, hsnd_pt, specOUnrIsoAlg]
        change Spec.map (CommRingCat.ofHom φO) ≫
            Spec.map (CommRingCat.ofHom (oUnrAlgEquiv U).toRingHom) = _
        rw [← Spec.map_comp]; rfl
      rw [hpath, specPtEval_specMap (φO.comp (oUnrAlgEquiv U).toRingHom) s]; rfl

theorem exists_tensorProd_monic_and_bir_of_unramified (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (B : BirationalFiniteToAbelianData U c)
    (W : (U.G.X c).U_ab.toScheme.Opens) (hW : IsAffineOpen W) (φO : U.S.OUnr →+* ℂ)
    (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (u_unr : Γ(unramifiedCurve U c, unramifiedToUab U c ⁻¹ᵁ W)) :
    let X := U.G.X c
    let s_W := unrWBaseHom U c W
    letI : Algebra U.G.OGlob Γ(W.toScheme, ⊤) :=
      (s_W.appTop.hom.comp (Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom).toAlgebra
    letI : Algebra U.G.OGlob ℂ := U.G.ιO.toAlgebra
    ∃ (P_pol : Polynomial (Γ(W.toScheme, ⊤) ⊗[U.G.OGlob] OUnrAlg U)), P_pol.Monic ∧
      (∀ (_hW_bir : W ≤ B.W_ab), ∃ c_u : Γ(W.toScheme, ⊤) ⊗[U.G.OGlob] OUnrAlg U,
        ∀ (τ : HilbertHalfSpace F) (q_W : Spec (.of ℂ) ⟶ W.toScheme)
          (hqW : q_W ≫ W.ι = X.ηU τ)
          (q_unr : Spec (.of ℂ) ⟶ unramifiedCurve U c)
          (_hq_ab : q_unr ≫ unramifiedToUab U c = X.ηU τ)
          (_hq_base : q_unr ≫ unramifiedToBase U c = Spec.map (CommRingCat.ofHom φO)),
          ofSection u_unr (.of ℂ) q_unr =
            Algebra.TensorProduct.lift (unrEvalPtW U c W q_W hqW) (unrEvalPtAlg U φO hφO)
              (fun _ _ ↦ mul_comm _ _) c_u) ∧
      ∀ (τ : HilbertHalfSpace F) (q_W : Spec (.of ℂ) ⟶ W.toScheme)
        (hqW : q_W ≫ W.ι = X.ηU τ)
        (q_unr : Spec (.of ℂ) ⟶ unramifiedCurve U c)
        (_hq_ab : q_unr ≫ unramifiedToUab U c = X.ηU τ)
        (_hq_base : q_unr ≫ unramifiedToBase U c = Spec.map (CommRingCat.ofHom φO)),
        (P_pol.map (Algebra.TensorProduct.lift (unrEvalPtW U c W q_W hqW) (unrEvalPtAlg U φO hφO)
          (fun _ _ ↦ mul_comm _ _)).toRingHom).eval (ofSection u_unr (.of ℂ) q_unr) = 0 := by
  let _ : IsFinite (unrPAug U c) := isFinite_unrPAug U c
  let _ : IsAffine W.toScheme := hW
  let _ : IsAffine (unrAW U c W) := hW.preimage (unrPAug U c)
  let _ : IsFinite (unrQW U c W) := isFinite_resLE_of_open (unrPAug U c) W
  let _ : Algebra U.G.OGlob Γ(W.toScheme, ⊤) :=
    ((unrWBaseHom U c W).appTop.hom.comp (Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom).toAlgebra
  have halg_W : algebraMap U.G.OGlob Γ(W.toScheme, ⊤) =
      (unrWBaseHom U c W).appTop.hom.comp (Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom := rfl
  let _ : Algebra Γ(W.toScheme, ⊤) Γ(unrAW U c W, ⊤) := (unrQW U c W).appTop.hom.toAlgebra
  have halg_AB : algebraMap Γ(W.toScheme, ⊤) Γ(unrAW U c W, ⊤) = (unrQW U c W).appTop.hom := rfl
  let _ : Algebra U.G.OGlob Γ(unrAW U c W, ⊤) :=
    ((algebraMap Γ(W.toScheme, ⊤) Γ(unrAW U c W, ⊤)).comp
      (algebraMap U.G.OGlob Γ(W.toScheme, ⊤))).toAlgebra
  let _ : IsScalarTower U.G.OGlob Γ(W.toScheme, ⊤) Γ(unrAW U c W, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have halg_B : algebraMap U.G.OGlob Γ(unrAW U c W, ⊤) =
      (unrιAW U c W ≫ unrSAug U c).appTop.hom.comp (Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom := by
    rw [IsScalarTower.algebraMap_eq U.G.OGlob Γ(W.toScheme, ⊤) Γ(unrAW U c W, ⊤),
      halg_AB, halg_W]; exact halg_B_eq U c W
  let _ : Module.Finite Γ(W.toScheme, ⊤) Γ(unrAW U c W, ⊤) := (unrQW U c W).finite_appTop
  let incl_AB : Γ(W.toScheme, ⊤) ⊗[U.G.OGlob] OUnrAlg U →ₐ[U.G.OGlob]
      Γ(unrAW U c W, ⊤) ⊗[U.G.OGlob] OUnrAlg U :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom U.G.OGlob _ _) (AlgHom.id U.G.OGlob _)
  let _ : Algebra (Γ(W.toScheme, ⊤) ⊗[U.G.OGlob] OUnrAlg U)
      (Γ(unrAW U c W, ⊤) ⊗[U.G.OGlob] OUnrAlg U) := incl_AB.toRingHom.toAlgebra
  let u_B := unrUB U c W hW u_unr halg_B
  have h_int : IsIntegral (Γ(W.toScheme, ⊤) ⊗[U.G.OGlob] OUnrAlg U) u_B := by
    have hfin := module_finite_tensorProduct_baseChange
      (R := U.G.OGlob) (S := OUnrAlg U) (A := Γ(W.toScheme, ⊤)) (B := Γ(unrAW U c W, ⊤))
    have : Algebra.IsIntegral (Γ(W.toScheme, ⊤) ⊗[U.G.OGlob] OUnrAlg U)
        (Γ(unrAW U c W, ⊤) ⊗[U.G.OGlob] OUnrAlg U) :=
      @Algebra.IsIntegral.of_finite _ _ _ _ _ hfin
    exact Algebra.IsIntegral.isIntegral u_B
  obtain ⟨P_pol, hP_monic, hP_eval⟩ := h_int
  have hP_eval' : Polynomial.eval₂ incl_AB.toRingHom
      (unrUB U c W hW u_unr halg_B) P_pol = 0 := hP_eval
  refine ⟨P_pol, hP_monic, fun hW_bir ↦ ?_, fun τ q_W_pt hqW q_unr hq_ab hq_base ↦ ?_⟩
  · have : IsIso (unrQW U c W) := isIso_resLE_of_le_bir U c B hW_bir
    let : IsIso (unrQWUnr U c W) :=
      { out := ⟨pullback.map (unrWBaseHom U c W) (unramifiedBaseMap U) (unrιAW U c W ≫ unrSAug U c)
          (unramifiedBaseMap U) (inv (unrQW U c W)) (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, IsIso.eq_inv_comp, unrQW_comp_base])
          (Category.comp_id _),
          by apply pullback.hom_ext <;> simp [unrQWUnr], by apply pullback.hom_ext <;> simp [unrQWUnr]⟩ }
    have h_eq_map : Spec.map (CommRingCat.ofHom incl_AB.toRingHom) =
        (unrIsoAug U c W hW halg_B).inv ≫ unrQWUnr U c W ≫ (unrIsoAb U c W hW halg_W).hom := by
      rw [unr_hq_spec U c W hW halg_W halg_AB, Iso.inv_hom_id_assoc]
    have : IsIso (Scheme.Spec.map (CommRingCat.ofHom incl_AB.toRingHom).op) := by
      change IsIso (Spec.map (CommRingCat.ofHom incl_AB.toRingHom)); rw [h_eq_map]; infer_instance
    have : IsIso (CommRingCat.ofHom incl_AB.toRingHom).op := isIso_of_reflects_iso _ Scheme.Spec
    have : IsIso (CommRingCat.ofHom incl_AB.toRingHom) := isIso_of_op _
    obtain ⟨c_u, hc_u⟩ := (ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom incl_AB.toRingHom)).2 u_B
    exact ⟨c_u, fun τ q_W_pt hqW q_unr hq_ab hq_base ↦ by
      obtain ⟨h1, h2⟩ := unr_evalStep U c W hW φO hφO u_unr halg_W halg_AB halg_B
        τ q_W_pt hqW q_unr hq_ab hq_base
      have hpsi : unrPsiW U c W halg_W τ q_W_pt hqW = unrEvalPtW U c W q_W_pt hqW := rfl
      rw [hpsi] at h2
      have hc : incl_AB.toRingHom c_u = unrUB U c W hW u_unr halg_B := hc_u
      change ofSection u_unr (.of ℂ) q_unr = _
      rw [h1, ← hc]
      exact RingHom.congr_fun h2 c_u⟩
  · obtain ⟨h1, h2⟩ := unr_evalStep U c W hW φO hφO u_unr halg_W halg_AB halg_B
      τ q_W_pt hqW q_unr hq_ab hq_base
    have hpsi : unrPsiW U c W halg_W τ q_W_pt hqW = unrEvalPtW U c W q_W_pt hqW := rfl
    rw [hpsi] at h2
    rw [h1, Polynomial.eval_map, ← h2, ← Polynomial.hom_eval₂]
    exact (congrArg (unrEvalBS U c W hW halg_B τ q_W_pt hqW q_unr hq_ab) hP_eval').trans
      (map_zero _)

end TensorProdFinite

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
