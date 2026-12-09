module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.RescaledComplexEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.FiberTrivAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.SpecHodgeBridge
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeFrame
import Mathlib.Tactic.HaveI

/-!
# Polymorphic `fiberTriv₁` Lifting & Algebraic Helpers (`GlobalEval/FiberTrivLift`)

Polymorphic lemmas relating `fiberTriv₁` of a `HodgePullbackFamily` lifted along
`G.X c₁` / `G.X c₂` to `rmPullbackTriv`, together with algebraic chain-collapse and
congruence helpers used by `FiberTrivReduce.lean`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section FiberTrivLiftHelpers

private lemma eqToHom_pullbackComp_fst {W Y_mod : Scheme.{0}} (s_inc : W ⟶ Y_mod)
    (ω : InvertibleSheaf Y_mod) {y₁ y₂ : Spec (.of ℂ) ⟶ W} (hy : y₁ = y₂) :
    (InvertibleSheaf.pullbackComp y₁ s_inc).inv.app ω ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj
          ((InvertibleSheaf.pullback s_inc).obj ω)) hy) =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω)
          (congrArg (· ≫ s_inc) hy)) ≫
        (InvertibleSheaf.pullbackComp y₂ s_inc).inv.app ω := by
  subst hy; simp

variable {F : Type} [Field F] [NumberField F]

private lemma fiberTriv₁_eq_abstract {Y_mod W : Scheme.{0}} (ω : InvertibleSheaf Y_mod)
    (fam : HodgePullbackFamily F) (q : fam.Y ⟶ Y_mod)
    (f_top : fam.U.toScheme ⟶ W) (s_inc : W ⟶ Y_mod) (hq : fam.U.ι ≫ q = f_top ≫ s_inc)
    {L_mid : InvertibleSheaf W}
    (e_orb : (InvertibleSheaf.pullback s_inc).obj ω ≅ L_mid)
    (e_tail : (InvertibleSheaf.pullback f_top).obj L_mid ≅
      (InvertibleSheaf.pullback fam.p_U).obj (globalHodgeLine fam.S fam.A fam.g))
    (eω : (InvertibleSheaf.pullback (fam.U.ι ≫ q)).obj ω ≅
      (InvertibleSheaf.pullback fam.p_U).obj (globalHodgeLine fam.S fam.A fam.g))
    (heω : eω.hom = eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) hq) ≫
      (InvertibleSheaf.pullbackComp f_top s_inc).inv.app ω ≫
      (InvertibleSheaf.pullback f_top).map e_orb.hom ≫ e_tail.hom)
    (τ : HilbertHalfSpace F) (x₀ : Spec (.of ℂ) ⟶ W) (hx₀ : fam.D.η τ ≫ f_top = x₀)
    (f_tail : (InvertibleSheaf.pullback x₀).obj L_mid ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (htail_eq :
      haveI := smooth_baseChange fam.A fam.g (fam.D.η τ ≫ fam.p_U)
      letI := fam.h_add τ
      (InvertibleSheaf.pullbackComp (fam.D.η τ) f_top).inv.app L_mid ≫
        (InvertibleSheaf.pullback (fam.D.η τ)).map e_tail.hom ≫
        (InvertibleSheaf.pullbackComp (fam.D.η τ) fam.p_U).hom.app
          (globalHodgeLine fam.S fam.A fam.g) ≫
        (globalHodgeLinePullbackIso fam.S fam.A fam.g ℂ (fam.D.η τ ≫ fam.p_U)).hom ≫
        (hodgeLineComplexIso (fam.u τ) (fam.h0 τ) fam.g fam.hg).inv =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L_mid) hx₀) ≫ f_tail)
    (hpt : fam.D.η τ ≫ fam.U.ι ≫ q = x₀ ≫ s_inc) :
    (fiberTriv₁ ω fam q eω τ).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) hpt) ≫
        (InvertibleSheaf.pullbackComp x₀ s_inc).inv.app ω ≫
        (InvertibleSheaf.pullback x₀).map e_orb.hom ≫ f_tail := by
  let := fam.h_add τ
  have hnat : (InvertibleSheaf.pullbackComp (fam.D.η τ) f_top).inv.app
        ((InvertibleSheaf.pullback s_inc).obj ω) ≫
      (InvertibleSheaf.pullback (fam.D.η τ)).map ((InvertibleSheaf.pullback f_top).map e_orb.hom) =
    (InvertibleSheaf.pullback (fam.D.η τ ≫ f_top)).map e_orb.hom ≫
      (InvertibleSheaf.pullbackComp (fam.D.η τ) f_top).inv.app L_mid :=
    (((InvertibleSheaf.pullbackComp (fam.D.η τ) f_top).inv).naturality e_orb.hom).symm
  dsimp only [fiberTriv₁]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom]
  rw [heω]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (eqToHom_pullbackComp_inv_fr hq (fam.D.η τ) ω),
    reassoc_of% (invertiblePullback_assoc_inv (fam.D.η τ) f_top s_inc ω),
    reassoc_of% hnat, htail_eq,
    reassoc_of% (eqToHom_pullback_map_fr hx₀ e_orb.hom).symm,
    reassoc_of% (eqToHom_pullbackComp_fst s_inc ω hx₀),
    eqToHom_trans_assoc, eqToHom_trans_assoc]

lemma fiberTriv₁_congr_res {Y_mod W : Scheme.{0}} (ω : InvertibleSheaf Y_mod)
    {fam₁ fam₂ : HodgePullbackFamily F} (hfam : fam₁ = fam₂)
    {q₁ : fam₁.Y ⟶ Y_mod} {q₂ : fam₂.Y ⟶ Y_mod} (hq : HEq q₁ q₂)
    {eω₁ : (InvertibleSheaf.pullback (fam₁.U.ι ≫ q₁)).obj ω ≅
      (InvertibleSheaf.pullback fam₁.p_U).obj (globalHodgeLine fam₁.S fam₁.A fam₁.g)}
    {eω₂ : (InvertibleSheaf.pullback (fam₂.U.ι ≫ q₂)).obj ω ≅
      (InvertibleSheaf.pullback fam₂.p_U).obj (globalHodgeLine fam₂.S fam₂.A fam₂.g)}
    (heω : HEq eω₁ eω₂) (τ : HilbertHalfSpace F) (x₀ : Spec (.of ℂ) ⟶ W)
    {s₁ s₂ : W ⟶ Y_mod} (hs : s₁ = s₂)
    (hpt₁ : fam₁.D.η τ ≫ fam₁.U.ι ≫ q₁ = x₀ ≫ s₁)
    (hpt₂ : fam₂.D.η τ ≫ fam₂.U.ι ≫ q₂ = x₀ ≫ s₂)
    {B : InvertibleSheaf W}
    {g₁ : (InvertibleSheaf.pullback s₁).obj ω ≅ B}
    {g₂ : (InvertibleSheaf.pullback s₂).obj ω ≅ B} (hg : HEq g₁ g₂)
    (t₀ : (InvertibleSheaf.pullback x₀).obj B ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (m : 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (h : (fiberTriv₁ ω fam₁ q₁ eω₁ τ).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) hpt₁) ≫
        (InvertibleSheaf.pullbackComp x₀ s₁).inv.app ω ≫
        (InvertibleSheaf.pullback x₀).map g₁.hom ≫ t₀ ≫ m) :
    (fiberTriv₁ ω fam₂ q₂ eω₂ τ).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) hpt₂) ≫
        (InvertibleSheaf.pullbackComp x₀ s₂).inv.app ω ≫
        (InvertibleSheaf.pullback x₀).map g₂.hom ≫ t₀ ≫ m := by
  subst hfam hs
  have hq' : q₁ = q₂ := eq_of_heq hq; subst hq'
  have heω' : eω₁ = eω₂ := eq_of_heq heω; subst heω'
  have hg' : g₁ = g₂ := eq_of_heq hg; subst hg'
  exact h

lemma orbit_chain_collapse {W : Scheme.{0}} (x₀ : Spec (.of ℂ) ⟶ W)
    {A B C D : InvertibleSheaf W} (e_glue : A ≅ B) (e_scale : B ≅ B)
    (e_cross : C ≅ B) (e_bc : C ≅ D)
    (t₀ : (InvertibleSheaf.pullback x₀).obj B ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (t_j : (InvertibleSheaf.pullback x₀).obj C ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (m1 m2 m12 : 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (hscale : (InvertibleSheaf.pullback x₀).map e_scale.hom ≫ t₀ = t₀ ≫ m1)
    (hcross : (InvertibleSheaf.pullback x₀).map e_cross.inv ≫ t_j = t₀ ≫ m2)
    (hmul : m1 ≫ m2 = m12) :
    (InvertibleSheaf.pullback x₀).map (e_glue ≪≫ e_scale ≪≫ e_cross.symm ≪≫ e_bc).hom ≫
        (InvertibleSheaf.pullback x₀).map e_bc.inv ≫ t_j =
      (InvertibleSheaf.pullback x₀).map e_glue.hom ≫ t₀ ≫ m12 := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Category.assoc]
  rw [← (InvertibleSheaf.pullback x₀).map_comp_assoc e_bc.hom e_bc.inv, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp, hcross, reassoc_of% hscale, hmul]

lemma reassoc_four_mul {A B C D E F' : InvertibleSheaf (Spec (.of ℂ))}
    (f1 : A ⟶ B) (f2 : B ⟶ C) (f3 : C ⟶ D) (f4 : D ⟶ E)
    (m1 : E ⟶ E) (m2 m3 : E ⟶ F') (hm : m1 ≫ m2 = m3) :
    (f1 ≫ f2 ≫ f3 ≫ f4 ≫ m1) ≫ m2 = f1 ≫ f2 ≫ f3 ≫ f4 ≫ m3 := by
  simp only [Category.assoc, hm]

variable [NumberField.IsTotallyReal F]

private lemma pullbackIso_comp_transport_g {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P₀ p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C)
    {q₁ q₂ : Spec (.of ℂ) ⟶ X.U_ab.toScheme} (hq : q₁ = q₂)
    (u : Uniformisation ((Over.pullback q₂).obj X.A_U) (RMComplexSpace F))
    (h0₁ : ((rmAbelianScheme X).baseChange q₁).zeroSection =
      ((transportUniformisation (A := X.A_U) hq.symm u).expMap 0).left)
    (h0₂ : ((rmAbelianScheme X).baseChange q₂).zeroSection = (u.expMap 0).left)
    (hg : Fintype.card (InfinitePlace F) = Module.finrank ℚ F) :
    let g := Module.finrank ℚ F; haveI : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
    haveI := smooth_baseChange (rmAbelianScheme X) g q₁; haveI := smooth_baseChange (rmAbelianScheme X) g q₂
    letI := liftAddObjRM X q₁; letI := liftAddObjRM X q₂
    (globalHodgeLinePullbackIso X.U_ab.toScheme (rmAbelianScheme X) g ℂ q₁).hom ≫
        (hodgeLineComplexIso (transportUniformisation (A := X.A_U) hq.symm u) h0₁ g hg).inv =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) g)) hq) ≫
        (globalHodgeLinePullbackIso X.U_ab.toScheme (rmAbelianScheme X) g ℂ q₂).hom ≫
        (hodgeLineComplexIso u h0₂ g card_infinitePlace_eq_finrank).symm.hom := by
  subst hq; simp [transportUniformisation]

private theorem fiberTriv₁_lift_eq_rmPullbackTriv (P : PolarizationData F) (c : NarrowClassGroup F)
    {p0 : ℕ} {e : F}
    {he : IsOddPolChoice (P.t c) p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex (P.t c) e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure (P.t c) he hn hr hr1 i ιO}
    (X : RMConcreteFamily (P.t c) he hn hr hr1 i ιO C)
    (Y : Scheme.{0}) [AlgebraicGeometry.IsIntegral Y] (U_op : Y.Opens) [Nonempty U_op]
    (sY : Y ⟶ Spec (.of ℂ)) (D : ComplexUniformisationData F Y U_op sY)
    {Y_mod W : Scheme.{0}} (ω : InvertibleSheaf Y_mod)
    (f_top : U_op.toScheme ⟶ W) (s_inc : W ⟶ Y_mod)
    (u_j : W ⟶ X.U_ab.toScheme) (q : Y ⟶ Y_mod)
    (hq : U_op.ι ≫ q = f_top ≫ s_inc)
    (hp_η : ∀ τ : HilbertHalfSpace F, D.η τ ≫ (f_top ≫ u_j) = X.ηU τ)
    (e_orb :
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
      (InvertibleSheaf.pullback s_inc).obj ω ≅
        (InvertibleSheaf.pullback u_j).obj (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) (Module.finrank ℚ F)))
    (eω :
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
      (InvertibleSheaf.pullback (U_op.ι ≫ q)).obj ω ≅
        (InvertibleSheaf.pullback (f_top ≫ u_j)).obj (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) (Module.finrank ℚ F)))
    (heω :
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
      eω.hom = eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) hq) ≫
        (InvertibleSheaf.pullbackComp f_top s_inc).inv.app ω ≫
        (InvertibleSheaf.pullback f_top).map e_orb.hom ≫
        (InvertibleSheaf.pullbackComp f_top u_j).hom.app
          (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) (Module.finrank ℚ F)))
    (τ : HilbertHalfSpace F) (x₀ : Spec (.of ℂ) ⟶ W) (hx₀ : D.η τ ≫ f_top = x₀)
    (hx_j : x₀ ≫ u_j = X.ηU τ) (hpt : D.η τ ≫ U_op.ι ≫ q = x₀ ≫ s_inc) :
    let fam := hodgePullbackFamily_of_lift P c X Y U_op sY D (f_top ≫ u_j) hp_η
    let g := Module.finrank ℚ F
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
    (fiberTriv₁ ω fam q eω τ).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) hpt) ≫
        (InvertibleSheaf.pullbackComp x₀ s_inc).inv.app ω ≫
        (InvertibleSheaf.pullback x₀).map e_orb.hom ≫
        (InvertibleSheaf.pullback x₀).map (globalHodgeLineBaseChangeIso u_j (rmAbelianScheme X) g).hom ≫
        (rmPullbackTriv X u_j x₀ τ hx_j).hom := by
  intro fam g
  have : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
  have := smooth_baseChange (rmAbelianScheme X) g u_j
  let L := globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) g
  have htail :
      haveI := smooth_baseChange (rmAbelianScheme X) g (D.η τ ≫ (f_top ≫ u_j))
      letI := liftAddObjRM X (D.η τ ≫ (f_top ≫ u_j))
      (InvertibleSheaf.pullbackComp (D.η τ) f_top).inv.app ((InvertibleSheaf.pullback u_j).obj L) ≫
        (InvertibleSheaf.pullback (D.η τ)).map ((InvertibleSheaf.pullbackComp f_top u_j).hom.app L) ≫
        (InvertibleSheaf.pullbackComp (D.η τ) (f_top ≫ u_j)).hom.app L ≫
        (globalHodgeLinePullbackIso X.U_ab.toScheme (rmAbelianScheme X) g ℂ (D.η τ ≫ (f_top ≫ u_j))).hom ≫
        (hodgeLineComplexIso (transportUniformisation (A := X.A_U) (hp_η τ).symm (X.u τ))
          (fam.h0 τ) g fam.hg).inv =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ((InvertibleSheaf.pullback u_j).obj L)) hx₀) ≫
        (InvertibleSheaf.pullback x₀).map (globalHodgeLineBaseChangeIso u_j (rmAbelianScheme X) g).hom ≫
        (rmPullbackTriv X u_j x₀ τ hx_j).hom := by
    subst hx₀
    have := smooth_baseChange (rmAbelianScheme X) g (D.η τ ≫ (f_top ≫ u_j))
    let _ := liftAddObjRM X (D.η τ ≫ (f_top ≫ u_j))
    have htr := pullbackIso_comp_transport_g X (hp_η τ) (X.u τ) (fam.h0 τ)
      (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X τ) fam.hg
    simp only [eqToHom_refl]
    rw [reassoc_of% (invertiblePullback_assoc (D.η τ) f_top u_j L),
      Iso.inv_hom_id_app_assoc, htr, eqToHom_trans_assoc,
      ← rmPullbackTriv_comp_baseChange X u_j (D.η τ ≫ f_top) τ hx_j,
      Category.id_comp, Iso.hom_inv_id_app_assoc]
  exact fiberTriv₁_eq_abstract ω fam q f_top s_inc hq e_orb
    ((InvertibleSheaf.pullbackComp f_top u_j).app L) eω heω τ x₀ hx₀
    ((InvertibleSheaf.pullback x₀).map (globalHodgeLineBaseChangeIso u_j (rmAbelianScheme X) g).hom ≫
      (rmPullbackTriv X u_j x₀ τ hx_j).hom)
    htail hpt

private lemma heq_eqToHom_comp_id {C : Type*} [Category C] {X Y Z : C}
    {f : X ⟶ Y} {hZ : X = Z} {hYZ : Y = X} (hXY : Y = Z)
    (hf : HEq f (eqToHom hZ)) :
    f ≫ eqToHom hYZ = 𝟙 X := by
  subst hXY
  rw [eq_of_heq hf, eqToHom_trans, eqToHom_refl]

theorem fiberTriv₁_lift_eq_rmPullbackTriv_G {P : PolarizationData F} {p m_aux : ℕ}
    [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux} (G : S7CommonGlobalModels P p m_aux hpm)
    {c₁ c₂ : NarrowClassGroup F} (hc : c₁ = c₂)
    (Y : Scheme.{0}) [AlgebraicGeometry.IsIntegral Y] (U_op : Y.Opens) [Nonempty U_op]
    (sY : Y ⟶ Spec (.of ℂ)) (D : ComplexUniformisationData F Y U_op sY)
    {Y_mod W : Scheme.{0}} (ω : InvertibleSheaf Y_mod)
    (f_top : U_op.toScheme ⟶ W) (s_inc : W ⟶ Y_mod)
    (u_j : W ⟶ (G.X c₁).U_ab.toScheme) (p_U : U_op.toScheme ⟶ (G.X c₂).U_ab.toScheme)
    (hp_eq : (f_top ≫ u_j) ≫ eqToHom (congrArg (fun c' ↦ (G.X c').U_ab.toScheme) hc) = p_U)
    (q : Y ⟶ Y_mod) (hq : U_op.ι ≫ q = f_top ≫ s_inc)
    (hp_η : ∀ τ : HilbertHalfSpace F, D.η τ ≫ p_U = (G.X c₂).ηU τ)
    (e_orb :
      have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (G.X c₁)).toOver.hom := (G.X c₁).relDim
      (InvertibleSheaf.pullback s_inc).obj ω ≅
        (InvertibleSheaf.pullback u_j).obj (globalHodgeLine (G.X c₁).U_ab.toScheme (rmAbelianScheme (G.X c₁)) (Module.finrank ℚ F)))
    (e_hc :
      have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (G.X c₁)).toOver.hom := (G.X c₁).relDim
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (G.X c₂)).toOver.hom := (G.X c₂).relDim
      (InvertibleSheaf.pullback (f_top ≫ u_j)).obj
          (globalHodgeLine (G.X c₁).U_ab.toScheme (rmAbelianScheme (G.X c₁)) (Module.finrank ℚ F)) ≅
        (InvertibleSheaf.pullback ((f_top ≫ u_j) ≫
            eqToHom (congrArg (fun c' ↦ (G.X c').U_ab.toScheme) hc))).obj
          (globalHodgeLine (G.X c₂).U_ab.toScheme (rmAbelianScheme (G.X c₂)) (Module.finrank ℚ F)))
    (he_hc :
      have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (G.X c₁)).toOver.hom := (G.X c₁).relDim
      HEq e_hc.hom (eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj
        (globalHodgeLine (G.X c₁).U_ab.toScheme (rmAbelianScheme (G.X c₁)) (Module.finrank ℚ F)))
        (Category.comp_id (f_top ≫ u_j)).symm)))
    (eω :
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (G.X c₂)).toOver.hom := (G.X c₂).relDim
      (InvertibleSheaf.pullback (U_op.ι ≫ q)).obj ω ≅
        (InvertibleSheaf.pullback p_U).obj (globalHodgeLine (G.X c₂).U_ab.toScheme (rmAbelianScheme (G.X c₂)) (Module.finrank ℚ F)))
    (heω :
      have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (G.X c₁)).toOver.hom := (G.X c₁).relDim
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (G.X c₂)).toOver.hom := (G.X c₂).relDim
      let L₁ := globalHodgeLine (G.X c₁).U_ab.toScheme (rmAbelianScheme (G.X c₁)) (Module.finrank ℚ F)
      let L₂ := globalHodgeLine (G.X c₂).U_ab.toScheme (rmAbelianScheme (G.X c₂)) (Module.finrank ℚ F)
      let e_tail : (InvertibleSheaf.pullback f_top).obj ((InvertibleSheaf.pullback u_j).obj L₁) ≅
          (InvertibleSheaf.pullback p_U).obj L₂ :=
        (InvertibleSheaf.pullbackComp f_top u_j).app L₁ ≪≫ e_hc ≪≫
          eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₂) hp_eq)
      eω.hom = eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) hq) ≫
        (InvertibleSheaf.pullbackComp f_top s_inc).inv.app ω ≫
        (InvertibleSheaf.pullback f_top).map e_orb.hom ≫ e_tail.hom)
    (τ : HilbertHalfSpace F) (x₀ : Spec (.of ℂ) ⟶ W) (hx₀ : D.η τ ≫ f_top = x₀)
    (hx_j : x₀ ≫ u_j = (G.X c₁).ηU τ) (hpt : D.η τ ≫ U_op.ι ≫ q = x₀ ≫ s_inc) :
    let fam := hodgePullbackFamily_of_lift P c₂ (G.X c₂) Y U_op sY D p_U hp_η
    have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (G.X c₁)).toOver.hom := (G.X c₁).relDim
    (fiberTriv₁ ω fam q eω τ).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) hpt) ≫
        (InvertibleSheaf.pullbackComp x₀ s_inc).inv.app ω ≫
        (InvertibleSheaf.pullback x₀).map e_orb.hom ≫
        (InvertibleSheaf.pullback x₀).map (globalHodgeLineBaseChangeIso u_j (rmAbelianScheme (G.X c₁)) (Module.finrank ℚ F)).hom ≫
        (rmPullbackTriv (G.X c₁) u_j x₀ τ hx_j).hom := by
  subst hc
  have hp_eq' : f_top ≫ u_j = p_U := by simpa only [eqToHom_refl, Category.comp_id] using hp_eq
  subst hp_eq'
  intro fam
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme (G.X c₁)).toOver.hom := (G.X c₁).relDim
  let L₁ := globalHodgeLine (G.X c₁).U_ab.toScheme (rmAbelianScheme (G.X c₁)) (Module.finrank ℚ F)
  have hmid : e_hc.hom ≫ eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₁) hp_eq) = 𝟙 _ :=
    heq_eqToHom_comp_id
      (congrArg (fun k ↦ (InvertibleSheaf.pullback ((f_top ≫ u_j) ≫ k)).obj L₁)
        (eqToHom_refl ((G.X c₁).U_ab.toScheme) rfl))
      he_hc
  have heω' : eω.hom = eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) hq) ≫
      (InvertibleSheaf.pullbackComp f_top s_inc).inv.app ω ≫
      (InvertibleSheaf.pullback f_top).map e_orb.hom ≫
      (InvertibleSheaf.pullbackComp f_top u_j).hom.app L₁ := by
    refine heω.trans ?_
    dsimp only [Iso.trans_hom, Iso.app_hom, eqToIso.hom]
    rw [hmid, Category.comp_id]
  exact fiberTriv₁_lift_eq_rmPullbackTriv P c₁ (G.X c₁) Y U_op sY D ω f_top s_inc u_j q hq hp_η
    e_orb eω heω' τ x₀ hx₀ hx_j hpt

lemma rescale_lift_eta_eq (P : PolarizationData F) (c : NarrowClassGroup F)
    {p0 : ℕ} {e : F} {he : IsOddPolChoice (P.t c) p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ} [Finite (RMLevelIndex (P.t c) e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure (P.t c) he hn hr hr1 i ιO}
    (X : RMConcreteFamily (P.t c) he hn hr hr1 i ιO C)
    (Y : Scheme.{0}) [AlgebraicGeometry.IsIntegral Y] (U_op : Y.Opens) [Nonempty U_op]
    (sY : Y ⟶ Spec (.of ℂ)) (D : ComplexUniformisationData F Y U_op sY)
    (p_U : U_op.toScheme ⟶ X.U_ab.toScheme)
    (hp_η : ∀ τ : HilbertHalfSpace F, D.η τ ≫ p_U = X.ηU τ)
    (α : ℂ) (hα : α ≠ 0) {Y_mod : Scheme.{0}} (q : Y ⟶ Y_mod)
    (τ : HilbertHalfSpace F) {rhs : Spec (.of ℂ) ⟶ Y_mod}
    (h : D.η τ ≫ U_op.ι ≫ q = rhs) :
    let fam := rescaleHodgePullbackFamily
      (hodgePullbackFamily_of_lift P c X Y U_op sY D p_U hp_η) α hα
    fam.D.η τ ≫ fam.U.ι ≫ q = rhs := h

end FiberTrivLiftHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
