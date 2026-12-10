module

public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamondDetAux
import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamondComplex
import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamondHodge
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma

/-!
# RM Endomorphism Determinant on `U_ab` and Arbitrary Base Changes (`RMEtaleDiamondDet`)

Proves that for any nonzero `α : 𝓞 F` whose ideal norm is a unit on `S'`, the finite étale
endomorphism `rm.act α` on `(rmAbelianScheme X).baseChange q` acts on the Hodge line
`globalHodgeLine S' A' g` by `Algebra.norm ℤ α : ℤ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped NumberField MonObj

namespace Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover

section RMDet

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private def rmIntEquiv (α : 𝓞 F) (hα : α ≠ 0) :
    RMComplexSpace F ≃L[ℂ] RMComplexSpace F :=
  have hne : ∀ w : InfinitePlace F, (realEmb w (α : F) : ℂ) ≠ 0 := fun w ↦ by
    have ha : (α : F) ≠ 0 := fun h ↦ hα (Subtype.ext h)
    exact Complex.ofReal_ne_zero.mpr ((map_ne_zero_iff (realEmb w) (RingHom.injective _)).mpr ha)
  { toFun := rmIntAction α
    map_add' := map_add (rmIntAction α)
    map_smul' := map_smul (rmIntAction α)
    continuous_toFun := (rmIntAction α).continuous
    invFun := fun z w ↦ (realEmb w (α : F) : ℂ)⁻¹ * z w
    left_inv := fun z ↦ by ext w; simp [rmIntAction, hne w]
    right_inv := fun z ↦ by ext w; simp [rmIntAction, hne w]
    continuous_invFun := continuous_pi fun w ↦ continuous_const.mul (continuous_apply w) }

private lemma rmAbelianScheme_zeroSection_eq_expMap_zero
    {P : (FractionalIdeal (nonZeroDivisors (𝓞 F)) F)ˣ} {p0 : ℕ}
    {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ} [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (τ : HilbertHalfSpace F) :
    ((rmAbelianScheme X).baseChange (X.ηU τ)).zeroSection = ((X.u τ).expMap 0).left := by
  let f := X.ηU τ
  let _ : GrpObj X.A_U := rmAbelianGrpObj X
  have h0_hom : (0 : 𝓞 F) • (𝟙 X.A_U) = toUnit X.A_U ≫ η[X.A_U] := by
    rw [zero_smul]
    change (0 : X.A_U ⟶ X.A_U) =
      toUnit X.A_U ≫ (0 : 𝟙_ (Over X.U_ab.toScheme) ⟶ X.A_U)
    rw [← zero_smul (𝓞 F) (0 : 𝟙_ (Over X.U_ab.toScheme) ⟶ X.A_U),
      New.ModuleObj.comp_smul, zero_smul]
  have hexp : (X.u τ).expMap 0 =
      (X.u τ).expMap 0 ≫ (Over.pullback f).map (toUnit X.A_U ≫ η[X.A_U]) := by
    have h1 := expMap_rmAct_eq X τ 0 0
    have hrm0 : rmIntAction (0 : 𝓞 F) 0 = 0 := map_zero _
    rw [hrm0, h0_hom] at h1
    exact h1
  have hexpL := congrArg Over.Hom.left hexp
  rw [Over.comp_left] at hexpL
  have hpbL := Over.pullback_map_left f (k := toUnit X.A_U ≫ η[X.A_U])
  have hpb_fst : ((Over.pullback f).map (toUnit X.A_U ≫ η[X.A_U])).left ≫ pullback.fst X.A_U.hom f =
      pullback.fst X.A_U.hom f ≫ (toUnit X.A_U ≫ η[X.A_U]).left :=
    (congrArg (· ≫ pullback.fst X.A_U.hom f) hpbL).trans (pullback.lift_fst _ _ _)
  change (((rmAbelianScheme X).baseChange f).zeroSection :
      Spec (.of ℂ) ⟶ pullback X.A_U.hom f) = ((X.u τ).expMap 0).left
  refine pullback.hom_ext ?_ ?_
  · rw [AbelianScheme.zeroSection_baseChange, pullback.lift_fst]
    have h1 := congrArg (· ≫ pullback.fst X.A_U.hom f) hexpL
    change _ = ((X.u τ).expMap 0).left ≫
      (((Over.pullback f).map (toUnit X.A_U ≫ η[X.A_U])).left ≫ pullback.fst X.A_U.hom f) at h1
    rw [hpb_fst, Over.comp_left, show (toUnit X.A_U).left = X.A_U.hom from rfl] at h1
    rw [pullback.condition_assoc, ← Category.assoc _ (pullback.snd X.A_U.hom f)] at h1
    have hw : ((X.u τ).expMap 0).left ≫ pullback.snd X.A_U.hom f = 𝟙 (Spec (.of ℂ)) :=
      Over.w ((X.u τ).expMap 0)
    rw [hw] at h1
    erw [Category.id_comp] at h1
    change f ≫ (rmAbelianScheme X).zeroSection =
      ((X.u τ).expMap 0).left ≫ pullback.fst X.A_U.hom f
    exact h1.symm
  · rw [AbelianScheme.zeroSection_baseChange, pullback.lift_snd]
    exact (Over.w ((X.u τ).expMap 0)).symm

lemma isUnit_natCast_basicOpen (Y : Scheme.{0}) (N : ℕ) :
    let V₀ := Y.basicOpen (N : Γ(Y, ⊤))
    IsUnit (N : Γ(V₀.toScheme, ⊤)) := by
  intro V₀
  rw [← map_natCast V₀.ι.appTop.hom N]
  change IsUnit ((ConcreteCategory.hom V₀.ι.appTop) (N : Γ(Y, ⊤)))
  rw [Scheme.Opens.ι_appTop]
  have h := Y.toRingedSpace.isUnit_res_basicOpen (N : Γ(Y, ⊤))
  have him : V₀.ι ''ᵁ ⊤ = Y.toRingedSpace.basicOpen (N : Γ(Y, ⊤)) := by
    ext x
    exact ⟨fun ⟨y, _, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, trivial, rfl⟩⟩
  have hmap : Y.presheaf.map (homOfLE (by simp : V₀.ι ''ᵁ ⊤ ≤ ⊤)).op =
      Y.toRingedSpace.presheaf.map (homOfLE (Y.toRingedSpace.basicOpen_le (N : Γ(Y, ⊤)))).op ≫
        Y.presheaf.map (eqToHom him).op := by
    rw [← Functor.map_comp, ← op_comp]
    rfl
  change IsUnit ((Y.presheaf.map (homOfLE _).op).hom (N : Γ(Y, ⊤)))
  rw [hmap, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  exact h.map (Y.presheaf.map (eqToHom him).op).hom

/-- On `V₀ := basicOpen (absNorm (span {α}))` inside `X.U_ab`, `rm.act α` acts on the Hodge
line of `(rmAbelianScheme X).baseChange V₀.ι` by the global scalar `Algebra.norm ℤ α : ℤ`. -/
theorem rmAbelianScheme_det_over_basicOpen
    {P : (FractionalIdeal (nonZeroDivisors (𝓞 F)) F)ˣ} {p0 : ℕ}
    {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ} [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (α : 𝓞 F) (hα : α ≠ 0) :
    let g := Module.finrank ℚ F
    let N := Ideal.absNorm (Ideal.span {α})
    let V₀ := X.U_ab.toScheme.basicOpen (N : Γ(X.U_ab.toScheme, ⊤))
    let A₀ := (rmAbelianScheme X).baseChange V₀.ι
    let rm₀ := rmActionBaseChange (rmActionOfConcreteFamily X) V₀.ι
    have : SmoothOfRelativeDimension g A₀.toOver.hom :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback X.A_U.hom V₀.ι) X.relDim
    have hN : IsUnit (N : Γ(V₀.toScheme, ⊤)) := isUnit_natCast_basicOpen X.U_ab.toScheme N
    have : Etale (AbelianScheme.toOverHom (rm₀.act α)).left :=
      (etale_rmAct_of_isUnit_absNorm A₀ rm₀ hN).1
    (hodgeIso_of_etaleIsog V₀.toScheme g (rm₀.act α)).hom.hom =
      (globalHodgeLine V₀.toScheme A₀ g).obj.globalSectionsSmul
        ((Algebra.norm ℤ α : ℤ) : Γ(V₀.toScheme, ⊤)) := by
  dsimp only
  set g := Module.finrank ℚ F
  set N := Ideal.absNorm (Ideal.span {α})
  set V₀ := X.U_ab.toScheme.basicOpen (N : Γ(X.U_ab.toScheme, ⊤))
  set A₀ := (rmAbelianScheme X).baseChange V₀.ι
  set rm₀ := rmActionBaseChange (rmActionOfConcreteFamily X) V₀.ι
  have instSm : SmoothOfRelativeDimension g A₀.toOver.hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback X.A_U.hom V₀.ι) X.relDim
  have hN : IsUnit (N : Γ(V₀.toScheme, ⊤)) := isUnit_natCast_basicOpen X.U_ab.toScheme N
  have instEt : Etale (AbelianScheme.toOverHom (rm₀.act α)).left :=
    (etale_rmAct_of_isUnit_absNorm A₀ rm₀ hN).1
  obtain ⟨r₀, hr₀⟩ := (Scheme.Modules.globalSectionsAction_bijective
    (globalHodgeLine V₀.toScheme A₀ g).obj).2
    { asHom := (hodgeIso_of_etaleIsog V₀.toScheme g (rm₀.act α)).hom.hom }
  rw [Scheme.Modules.globalSectionsAction_apply] at hr₀
  have hr₀' : (globalHodgeLine V₀.toScheme A₀ g).obj.globalSectionsSmul r₀ =
      (hodgeIso_of_etaleIsog V₀.toScheme g (rm₀.act α)).hom.hom :=
    congrArg (·.asHom) hr₀
  let r₁ : Γ(V₀.toScheme, ⊤) := (Algebra.norm ℤ α : ℤ)
  have hdr : r₀ - r₁ = 0 := by
    apply scheme_eq_zero_of_basicOpen_eq_bot (r₀ - r₁)
    by_contra hne
    have hne' : (V₀.toScheme.basicOpen (r₀ - r₁) : Set V₀.toScheme).Nonempty :=
      Set.ne_empty_iff_nonempty.mp fun hempty ↦ hne (SetLike.coe_injective hempty)
    obtain ⟨y, hy⟩ := hne'
    let W : Set X.U_ab.toScheme := V₀.ι.base '' (V₀.toScheme.basicOpen (r₀ - r₁) : Set V₀.toScheme)
    have hW_open : IsOpen W := V₀.ι.isOpenMap _ (TopologicalSpace.Opens.isOpen _)
    have hW_ne : W.Nonempty := ⟨V₀.ι.base y, y, hy, rfl⟩
    obtain ⟨_, hmemW⟩ := X.τ₀_dense.exists_mem_open hW_open hW_ne
    obtain ⟨y₀, hy₀, hy₀_eq⟩ := hmemW
    have hrange : Set.range (X.ηU X.τ₀).base ⊆ Set.range V₀.ι.base := by
      rintro _ ⟨t, rfl⟩
      rw [Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
      exact ⟨y₀, hy₀_eq⟩
    let η₀ : Spec (.of ℂ) ⟶ V₀.toScheme := IsOpenImmersion.lift V₀.ι (X.ηU X.τ₀) hrange
    have hη₀ : η₀ ≫ V₀.ι = X.ηU X.τ₀ := IsOpenImmersion.lift_fac V₀.ι (X.ηU X.τ₀) hrange
    have hy₀' : η₀.base (IsLocalRing.closedPoint ℂ) = y₀ := Subtype.ext <| by
      have := congrArg (fun φ : Spec (.of ℂ) ⟶ X.U_ab.toScheme ↦
        φ.base (IsLocalRing.closedPoint ℂ)) hη₀
      exact this.trans hy₀_eq.symm
    have hlands : New.LandsIn η₀ (V₀.toScheme.basicOpen (r₀ - r₁)) :=
      New.landsIn_iff_mem.mpr (hy₀'.symm ▸ hy₀)
    have hunit : IsUnit (New.PointFn.ofSection (r₀ - r₁) (.of ℂ) η₀) :=
      (New.PointFn.landsIn_basicOpen (New.landsIn_iff_mem.mpr trivial) (r₀ - r₁)).mp hlands
    rw [New.PointFn.ofSection_eq (New.landsIn_iff_mem.mpr trivial) (r₀ - r₁)] at hunit
    dsimp only [New.PointFn.evalSection] at hunit
    have happ : η₀.appLE ⊤ ⊤ (New.landsIn_iff_mem.mpr trivial) = η₀.appTop := rfl
    rw [happ] at hunit
    change IsUnit ((Scheme.ΓSpecIso (.of ℂ)).hom.hom (η₀.appTop (r₀ - r₁))) at hunit
    have hdiff_ne : η₀.appTop r₀ ≠ η₀.appTop r₁ := by
      intro heq
      have h0 : ((Scheme.ΓSpecIso (.of ℂ)).hom.hom (η₀.appTop (r₀ - r₁))) = 0 := by
        rw [map_sub, heq, sub_self, map_zero]
      rw [h0] at hunit
      exact not_isUnit_zero hunit
    let B_η := A₀.baseChange η₀
    let φ_η := (AbelianScheme.baseChangeFunctor η₀).map (rm₀.act α)
    let B_τ := (rmAbelianScheme X).baseChange (X.ηU X.τ₀)
    let φ_τ := (AbelianScheme.baseChangeFunctor (X.ηU X.τ₀)).map
      ((rmActionOfConcreteFamily X).act α)
    have hSm_η : SmoothOfRelativeDimension g B_η.toOver.hom :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback A₀.toOver.hom η₀) instSm
    have : SmoothOfRelativeDimension g B_η.toOver.hom := hSm_η
    have hSm_τ : SmoothOfRelativeDimension g B_τ.toOver.hom :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback X.A_U.hom (X.ηU X.τ₀)) X.relDim
    have : SmoothOfRelativeDimension g B_τ.toOver.hom := hSm_τ
    have : SmoothOfRelativeDimension g
        ((AbelianScheme.baseChangeFunctor (X.ηU X.τ₀)).obj (rmAbelianScheme X)).toOver.hom :=
      hSm_τ
    have hN_C : IsUnit (N : Γ(Spec (.of ℂ), ⊤)) := by
      simpa [map_natCast] using hN.map η₀.appTop.hom
    have hEt_η : Etale (AbelianScheme.toOverHom φ_η).left :=
      (etale_rmAct_of_isUnit_absNorm B_η (rmActionBaseChange rm₀ η₀) hN_C).1
    have : Etale (AbelianScheme.toOverHom φ_η).left := hEt_η
    have hEt_τ : Etale (AbelianScheme.toOverHom φ_τ).left :=
      (etale_rmAct_of_isUnit_absNorm B_τ
        (rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU X.τ₀)) hN_C).1
    have : Etale (AbelianScheme.toOverHom φ_τ).left := hEt_τ
    let e_ητ : B_η ≅ B_τ := abelianBaseChangeCompIso (rmAbelianScheme X) V₀.ι η₀ ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange hη₀)
    have hcomm : φ_η ≫ e_ητ.hom = e_ητ.hom ≫ φ_τ :=
      abelianBaseChangeCompIso_eq_naturality (rmAbelianScheme X) V₀.ι η₀ hη₀
        ((rmActionOfConcreteFamily X).act α)
    have hEt_e : Etale (AbelianScheme.toOverHom e_ητ.hom).left := by
      have : IsIso (AbelianScheme.toOverHom e_ητ.hom).left :=
        (Over.forget _).map_isIso (AbelianScheme.toOverFunctor.map e_ητ.hom)
      infer_instance
    have : Etale (AbelianScheme.toOverHom e_ητ.hom).left := hEt_e
    have hη_act := @hodgeIso_of_etaleIsog_baseChange_globalSectionsSmul _ _ A₀ g instSm
      (rm₀.act α) instEt η₀ r₀ hr₀'.symm hSm_η hEt_η
    have hη_act' : (@hodgeIso_of_etaleIsog (Spec (.of ℂ)) B_η B_η g hSm_η hSm_η φ_η hEt_η).hom.hom =
        (globalHodgeLine (Spec (.of ℂ)) B_η g).obj.globalSectionsSmul (η₀.appTop r₀) :=
      hη_act
    have hconj := @hodgeIso_of_etaleIsog_conj (Spec (.of ℂ)) B_η B_τ g hSm_η hSm_τ
      e_ητ hEt_e φ_η φ_τ hEt_η hEt_τ hcomm
    have hτ_act : (@hodgeIso_of_etaleIsog (Spec (.of ℂ)) B_τ B_τ g hSm_τ hSm_τ φ_τ hEt_τ).hom.hom =
        (globalHodgeLine (Spec (.of ℂ)) B_τ g).obj.globalSectionsSmul (η₀.appTop r₀) := by
      have h_hom := congrArg (·.hom.hom) hconj
      dsimp only [Iso.trans_hom, Iso.symm_hom, ObjectProperty.FullSubcategory.comp_hom] at h_hom
      rw [h_hom, hη_act', Scheme.Modules.globalSectionsSmul_naturality, ← Category.assoc]
      have h_hom_inv : (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g e_ητ.hom).hom.hom ≫
          (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g e_ητ.hom).inv.hom = 𝟙 _ := by
        rw [← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id,
          ObjectProperty.FullSubcategory.id_hom]
      rw [h_hom_inv, Category.id_comp]
    have h0 : B_τ.zeroSection = ((X.u X.τ₀).expMap 0).left :=
      rmAbelianScheme_zeroSection_eq_expMap_zero X X.τ₀
    have hΦ : ∀ z : RMComplexSpace F, (X.u X.τ₀).expMap z ≫ AbelianScheme.toOverHom φ_τ =
        (X.u X.τ₀).expMap (rmIntEquiv α hα z) := fun z ↦ by
      have hact : AbelianScheme.toOverHom ((rmActionOfConcreteFamily X).act α) = α • 𝟙 X.A_U := by
        dsimp only [rmActionOfConcreteFamily, rmActHom]; exact AbelianScheme.toOverHom_homMk _ _ _
      have hpb : AbelianScheme.toOverHom φ_τ = (Over.pullback (X.ηU X.τ₀)).map (α • 𝟙 X.A_U) := by
        change (Over.pullback (X.ηU X.τ₀)).map (AbelianScheme.toOverHom
          ((rmActionOfConcreteFamily X).act α)) = _
        rw [hact]
        rfl
      rw [hpb]
      exact (expMap_rmAct_eq X X.τ₀ α z).symm
    let addτ : New.AddObj ((Over.pullback (X.ηU X.τ₀)).obj X.A_U) := New.pullbackAddObj (X.ηU X.τ₀)
    let _ : New.AddObj B_τ.toOver := addτ
    let u₀ : New.Uniformisation B_τ.toOver (RMComplexSpace F) := X.u X.τ₀
    have hcpx := @hodgeLineEtaleIso_complex_of_unif F _ _ B_τ addτ g
      hSm_τ card_infinitePlace_eq_finrank u₀ h0 φ_τ hEt_τ (rmIntEquiv α hα) hΦ
    have hτ_act_aff := @hodgeLineEtaleIso_eq_globalSectionsSmul_of_spec ℂ _ B_τ g hSm_τ φ_τ hEt_τ
      (η₀.appTop r₀) hτ_act
    have heq_smul : (hodgeLine ℂ B_τ g).obj.globalSectionsSmul (η₀.appTop r₀) =
        (hodgeLine ℂ B_τ g).obj.globalSectionsSmul
          (toSpecℂ ⊤ (rmIntEquiv α hα).toLinearMap.det) :=
      hτ_act_aff.symm.trans hcpx
    have heq_act : (hodgeLine ℂ B_τ g).obj.globalSectionsAction (η₀.appTop r₀) =
        (hodgeLine ℂ B_τ g).obj.globalSectionsAction
          (toSpecℂ ⊤ (rmIntEquiv α hα).toLinearMap.det) := by
      rw [Scheme.Modules.globalSectionsAction_apply, Scheme.Modules.globalSectionsAction_apply,
        heq_smul]
    have heq_r : η₀.appTop r₀ = toSpecℂ ⊤ (rmIntEquiv α hα).toLinearMap.det :=
      (Scheme.Modules.globalSectionsAction_bijective (hodgeLine ℂ B_τ g).obj).1 heq_act
    have hr₁_eq : η₀.appTop r₁ = toSpecℂ ⊤ (rmIntEquiv α hα).toLinearMap.det := by
      change η₀.appTop ((Algebra.norm ℤ α : ℤ) : Γ(V₀.toScheme, ⊤)) =
        toSpecℂ ⊤ (rmIntAction α).toLinearMap.det
      rw [rmIntAction_det_eq_norm, map_intCast]
      have hspec : ∀ k : ℤ, (k : Γ(Spec (.of ℂ), ⊤)) = toSpecℂ ⊤ (k : ℂ) := fun k ↦ by
        dsimp only [toSpecℂ]
        exact (map_intCast _ k).symm
      exact (hspec (Algebra.norm ℤ α)).trans rfl
    exact hdiff_ne (heq_r.trans hr₁_eq.symm)
  rw [sub_eq_zero.mp hdr] at hr₀'
  exact hr₀'.symm

/-- On any base change `q : S' ⟶ X.U_ab.toScheme` where `Ideal.absNorm (Ideal.span {α})` is a
unit on `S'`, `rm.act α` acts on `globalHodgeLine S' A' g` by `Algebra.norm ℤ α : ℤ`. -/
theorem rmAbelianScheme_det_over_baseChange
    {P : (FractionalIdeal (nonZeroDivisors (𝓞 F)) F)ˣ} {p0 : ℕ}
    {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ} [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {S' : Scheme.{0}}
    (q : S' ⟶ X.U_ab.toScheme) (α : 𝓞 F) (hα : α ≠ 0)
    (hN : IsUnit ((Ideal.absNorm (Ideal.span {α}) : ℕ) : Γ(S', ⊤))) :
    let g := Module.finrank ℚ F
    let A' := (rmAbelianScheme X).baseChange q
    let rm' := rmActionBaseChange (rmActionOfConcreteFamily X) q
    have : SmoothOfRelativeDimension g A'.toOver.hom :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback X.A_U.hom q) X.relDim
    have : Etale (AbelianScheme.toOverHom (rm'.act α)).left :=
      (etale_rmAct_of_isUnit_absNorm A' rm' hN).1
    (hodgeIso_of_etaleIsog S' g (rm'.act α)).hom.hom =
      (globalHodgeLine S' A' g).obj.globalSectionsSmul
        ((Algebra.norm ℤ α : ℤ) : Γ(S', ⊤)) := by
  dsimp only
  set g := Module.finrank ℚ F
  set A' := (rmAbelianScheme X).baseChange q
  set rm' := rmActionBaseChange (rmActionOfConcreteFamily X) q
  have instSm : SmoothOfRelativeDimension g A'.toOver.hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback X.A_U.hom q) X.relDim
  have instEt : Etale (AbelianScheme.toOverHom (rm'.act α)).left :=
    (etale_rmAct_of_isUnit_absNorm A' rm' hN).1
  let N := Ideal.absNorm (Ideal.span {α})
  let V₀ := X.U_ab.toScheme.basicOpen (N : Γ(X.U_ab.toScheme, ⊤))
  have hrange : Set.range q.base ⊆ Set.range V₀.ι.base := by
    rintro _ ⟨s, rfl⟩
    let t := S'.fromSpecStalk s ≫ q
    have hunit_t : IsUnit (New.PointFn.ofSection (N : Γ(X.U_ab.toScheme, ⊤))
        (.of (S'.presheaf.stalk s)) t) := by
      rw [New.PointFn.ofSection_eq (New.landsIn_iff_mem.mpr trivial) _]
      dsimp only [New.PointFn.evalSection]
      have happ : t.appLE ⊤ ⊤ (New.landsIn_iff_mem.mpr trivial) = t.appTop := rfl
      rw [happ, show (N : Γ(X.U_ab.toScheme, ⊤)) = ((N : ℕ) : Γ(X.U_ab.toScheme, ⊤)) from rfl]
      simpa only [map_natCast] using
        (hN.map (S'.fromSpecStalk s).appTop.hom).map (Scheme.ΓSpecIso _).hom.hom
    have hlands := (New.PointFn.landsIn_basicOpen (New.landsIn_iff_mem.mpr trivial) _).mpr hunit_t
    have hmem : q.base s ∈ V₀ := by
      have hmem' := New.landsIn_iff_mem.mp hlands
      change (q.base ((S'.fromSpecStalk s).base (IsLocalRing.closedPoint _))) ∈ V₀ at hmem'
      rwa [Scheme.fromSpecStalk_closedPoint] at hmem'
    exact ⟨⟨q.base s, hmem⟩, rfl⟩
  set q₀ : S' ⟶ V₀.toScheme := IsOpenImmersion.lift V₀.ι q hrange
  have hq₀ : q₀ ≫ V₀.ι = q := IsOpenImmersion.lift_fac V₀.ι q hrange
  set A₀ := (rmAbelianScheme X).baseChange V₀.ι
  set rm₀ := rmActionBaseChange (rmActionOfConcreteFamily X) V₀.ι
  have hSm₀ : SmoothOfRelativeDimension g A₀.toOver.hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback X.A_U.hom V₀.ι) X.relDim
  have : SmoothOfRelativeDimension g A₀.toOver.hom := hSm₀
  have hN₀ : IsUnit (N : Γ(V₀.toScheme, ⊤)) := isUnit_natCast_basicOpen X.U_ab.toScheme N
  have hEt₀ : Etale (AbelianScheme.toOverHom (rm₀.act α)).left :=
    (etale_rmAct_of_isUnit_absNorm A₀ rm₀ hN₀).1
  have : Etale (AbelianScheme.toOverHom (rm₀.act α)).left := hEt₀
  set B_q := A₀.baseChange q₀
  set φ_q := (AbelianScheme.baseChangeFunctor q₀).map (rm₀.act α)
  have hSm_q : SmoothOfRelativeDimension g B_q.toOver.hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback A₀.toOver.hom q₀) hSm₀
  have : SmoothOfRelativeDimension g B_q.toOver.hom := hSm_q
  have : SmoothOfRelativeDimension g ((AbelianScheme.baseChangeFunctor q₀).obj A₀).toOver.hom :=
    hSm_q
  have hEt_q : Etale (AbelianScheme.toOverHom φ_q).left :=
    (etale_rmAct_of_isUnit_absNorm B_q (rmActionBaseChange rm₀ q₀) hN).1
  have : Etale (AbelianScheme.toOverHom φ_q).left := hEt_q
  have h0 := rmAbelianScheme_det_over_basicOpen X α hα
  have h_pull := @hodgeIso_of_etaleIsog_baseChange_globalSectionsSmul _ _ A₀ g hSm₀
    (rm₀.act α) hEt₀ q₀ ((Algebra.norm ℤ α : ℤ) : Γ(V₀.toScheme, ⊤)) h0 hSm_q hEt_q
  let e_q : B_q ≅ A' := abelianBaseChangeCompIso (rmAbelianScheme X) V₀.ι q₀ ≪≫
    eqToIso (congrArg (rmAbelianScheme X).baseChange hq₀)
  have hcomm : φ_q ≫ e_q.hom = e_q.hom ≫ rm'.act α :=
    abelianBaseChangeCompIso_eq_naturality (rmAbelianScheme X) V₀.ι q₀ hq₀
      ((rmActionOfConcreteFamily X).act α)
  have hEt_eq : Etale (AbelianScheme.toOverHom e_q.hom).left := by
    have : IsIso (AbelianScheme.toOverHom e_q.hom).left :=
      (Over.forget _).map_isIso (AbelianScheme.toOverFunctor.map e_q.hom)
    infer_instance
  have : Etale (AbelianScheme.toOverHom e_q.hom).left := hEt_eq
  have hconj := @hodgeIso_of_etaleIsog_conj S' B_q A' g hSm_q ‹_› e_q hEt_eq φ_q (rm'.act α)
    hEt_q ‹_› hcomm
  have h_hom := congrArg (·.hom.hom) hconj
  dsimp only [Iso.trans_hom, Iso.symm_hom, ObjectProperty.FullSubcategory.comp_hom] at h_hom
  have h_pull' : (@hodgeIso_of_etaleIsog S' B_q B_q g hSm_q hSm_q φ_q hEt_q).hom.hom =
      (globalHodgeLine S' B_q g).obj.globalSectionsSmul
        (q₀.appTop ((Algebra.norm ℤ α : ℤ) : Γ(V₀.toScheme, ⊤))) :=
    h_pull
  rw [h_hom, h_pull', Scheme.Modules.globalSectionsSmul_naturality, ← Category.assoc]
  have h_hom_inv : (hodgeIso_of_etaleIsog S' g e_q.hom).hom.hom ≫
      (hodgeIso_of_etaleIsog S' g e_q.hom).inv.hom = 𝟙 _ := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id,
      ObjectProperty.FullSubcategory.id_hom]
  rw [h_hom_inv, Category.id_comp, map_intCast]

end RMDet

end Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
