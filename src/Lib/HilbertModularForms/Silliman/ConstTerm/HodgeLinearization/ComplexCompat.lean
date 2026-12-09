module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.DiamondHodgeLinComplex
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AutomorphyCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitHodgeLin
import Mathlib.Tactic.Lemma

/-!
# Complex Fiber Evaluation and Automorphy Factor Compatibility

Connects `mkOrbitHodgeLinearization D` to `DiamondHodgeLinComplex` and `automorphyFactor 1 (D.γ h) D.τ₁`:
1. `mkOrbitHodgeLinearization_complex_eval`: explicit complex evaluation at any generic complex
   point `η' = η₂ ≫ D.pK`, matching `(Ideal.absNorm (D.𝔞 h))⁻¹ • hodgeIso_of_etaleIsog ψ_ℂ`.
2. `mkOrbitHodgeLinearization_complex_fixedPoint_automorphyFactor`: at any `h : G` fixing `D.τ₁`,
   the normalized Hodge action on `globalHodgeLine (Spec (.of ℂ)) A(τ₁) g` equals
   `globalSectionsSmul (toSpecℂ ⊤ (automorphyFactor 1 (D.γ h) D.τ₁))`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory CartesianMonoidalCategory
  Complex Limits MonoidalCategory NumberField NumberField.InfinitePlace Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.Variety
open scoped Matrix MonObj nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly

section ComplexFiberEvaluation

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Zero section of `((rmAbelianScheme X).baseChange (X.ηU τ))` equals `((X.u τ).expMap 0).left`. -/
lemma rmAbelianScheme_zeroSection_eq_expMap_zero_stage4
    {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P₀ p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C) (τ : HilbertHalfSpace F) :
    ((rmAbelianScheme X).baseChange (X.ηU τ)).zeroSection = ((X.u τ).expMap 0).left := by
  let f := X.ηU τ
  let _ : GrpObj X.A_U := rmAbelianGrpObj X
  have h0_hom : (0 : 𝓞 F) • (𝟙 X.A_U) = toUnit X.A_U ≫ η[X.A_U] := by
    rw [zero_smul]
    change (0 : X.A_U ⟶ X.A_U) = toUnit X.A_U ≫ (0 : 𝟙_ (Over X.U_ab.toScheme) ⟶ X.A_U)
    rw [← zero_smul (𝓞 F) (0 : 𝟙_ (Over X.U_ab.toScheme) ⟶ X.A_U),
      New.ModuleObj.comp_smul, zero_smul]
  have hexp : (X.u τ).expMap 0 =
      (X.u τ).expMap 0 ≫ (Over.pullback f).map (toUnit X.A_U ≫ η[X.A_U]) := by
    have h1 := expMap_rmAct_eq X τ 0 0
    have hrm0 : rmIntAction (0 : 𝓞 F) 0 = 0 := map_zero _
    rw [hrm0, h0_hom] at h1; exact h1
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
    exact h1.symm
  · rw [AbelianScheme.zeroSection_baseChange, pullback.lift_snd]
    exact (Over.w ((X.u τ).expMap 0)).symm

variable {P : PolarizationData F} {p0 : ℕ} {e : F} {c : NarrowClassGroup F}
  {he : IsOddPolChoice (P.t c) p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r}
  {hpad : RMHasPadding F r 1} {i : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
  [Fintype (RMLevelIndex (P.t c) e (r * r * n))]
  [Finite (RMLevelIndex (P.t c) e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
  {hT : IsUnit (Nat.card (RMLevelIndex (P.t c) e (r * r * n)) : O)}
  {C : RMLevelClosure (P.t c) he hn hr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_succ_le hr3)) i ιO}
  {X : RMConcreteFamily (P.t c) he hn hr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_succ_le hr3)) i ιO C}
  {W : Scheme.{0}} [IsIntegral W] [IsNormalScheme W] [IsLocallyNoetherian W]
  {u₀ : W ⟶ X.U_ab.toScheme} {G : Type} [Group G] {σW : G →* Aut W}
  {K : Type} [Field K] [Algebra K ℂ] {eSpec : Spec W.functionField ≅ Spec (.of K)}

/-- Complex evaluation of `(mkOrbitHodgeLinearization D).β h` at ANY generic complex point
`η' = η₂ ≫ D.pK`: matches `hodgeIso_of_etaleIsog` of `ψ_ℂ` scaled by `(Ideal.absNorm (D.𝔞 h))⁻¹`. -/
theorem mkOrbitHodgeLinearization_complex_eval
    (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) (h : G)
    (η₂ : Spec (.of ℂ) ⟶ Spec (.of K)) :
    let η' := η₂ ≫ D.pK
    let f_h := (σW h⁻¹).asIso.hom
    let e_η : (D.Q h).quotient.baseChange η' ≅ (D.A_h h).baseChange η' :=
      (abelianBaseChangeCompIso (D.Q h).quotient D.pK η₂).symm ≪≫
        (AbelianScheme.baseChangeFunctor η₂).mapIso (orbitElemK D h) ≪≫
        abelianBaseChangeCompIso (D.A_h h) D.pK η₂
    let ψ_ℂ : D.A₀.baseChange η' ⟶ D.A₀.baseChange (η' ≫ f_h) :=
      BoundaryFrame.baseChangeMap η' (D.Q h).π ≫ e_η.hom ≫
        (abelianBaseChangeCompIso D.A₀ f_h η').hom
    have := smooth_baseChange D.A₀ D.g η'
    have := smooth_baseChange D.A₀ D.g (η' ≫ f_h)
    have : Etale (AbelianScheme.toOverHom ψ_ℂ).left :=
      @etale_toOverHom_comp _ _ _ _ _ _ (etale_baseChangeMap η' (D.Q h).π)
        (@etale_toOverHom_comp _ _ _ _ _ _ (isIso_toOverHom_of_isIso e_η.hom)
          (isIso_toOverHom_of_isIso (abelianBaseChangeCompIso D.A₀ f_h η').hom))
    let u_ℂ := (isUnit_natCast_specComplex (Ideal.absNorm_eq_zero_iff.not.mpr (D.h𝔞_ne h))).unit⁻¹
    (Scheme.Modules.pullbackComp η' f_h).inv.app D.ω₀.obj ≫
        (Scheme.Modules.pullback η').map ((mkOrbitHodgeLinearization D).β h) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj η' D.ω₀).symm ≫
        (globalHodgeLineBaseChangeIso η' D.A₀ D.g).hom.hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj (η' ≫ f_h) D.ω₀).symm ≫
        (globalHodgeLineBaseChangeIso (η' ≫ f_h) D.A₀ D.g).hom.hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g ψ_ℂ).hom.hom ≫
        (globalHodgeLine (Spec (.of ℂ)) (D.A₀.baseChange η') D.g).obj.globalSectionsSmul
          (u_ℂ : Γ(Spec (.of ℂ), ⊤)) := by
  intro η' f_h e_η ψ_ℂ _ _ _ u_ℂ
  have hev := congrArg (·.hom) (orbitBetaIso_pullback_eval D h η₂)
  simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_inv_app_hom,
    InvertibleSheaf.pullback_map, globalSectionsSmulIso, ObjectProperty.homMk_hom] at hev
  dsimp only [mkOrbitHodgeLinearization]
  rw [Functor.map_comp]
  simp only [Category.assoc, eqToHom_map]
  have h1 := congrArg (eqToHom (InvertibleSheaf.pullback_obj_obj (η' ≫ f_h) D.ω₀).symm ≫ ·) hev
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h1
  exact h1

/-- At any element `h : G` fixing the complex base point `D.γ h • D.τ₁ = D.τ₁` (so the Möbius
isogeny descends to an étale self-isogeny `φ_self` of `A(τ₁)`), the normalized algebraic Hodge
action of `mkOrbitHodgeLinearization D` on `globalHodgeLine (Spec (.of ℂ)) A(τ₁) D.g` equals
`globalSectionsSmul (toSpecℂ ⊤ (automorphyFactor 1 (D.γ h) D.τ₁))`. -/
theorem mkOrbitHodgeLinearization_complex_fixedPoint_automorphyFactor
    (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) (h : G)
    (hfix : D.γ h • D.τ₁ = D.τ₁) :
    let e_η :=
      (abelianBaseChangeCompIso (D.Q h).quotient D.pK (specAlgMap K ℂ)).symm ≪≫
        (AbelianScheme.baseChangeFunctor (specAlgMap K ℂ)).mapIso (orbitElemK D h) ≪≫
        abelianBaseChangeCompIso (D.A_h h) D.pK (specAlgMap K ℂ)
    let eA₀ := abelianBaseChangeCompIso (rmAbelianScheme X) u₀ D.η_W ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange D.hη₀)
    let eA₁ := abelianBaseChangeCompIso D.A₀ (σW h⁻¹).asIso.hom D.η_W ≪≫
      abelianBaseChangeCompIso (rmAbelianScheme X) u₀ (D.η_W ≫ (σW h⁻¹).asIso.hom) ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange (by rw [D.hη_act h, hfix]))
    let φ_self : (rmAbelianScheme X).baseChange (X.ηU D.τ₁) ⟶
        (rmAbelianScheme X).baseChange (X.ηU D.τ₁) :=
      eA₀.inv ≫ BoundaryFrame.baseChangeMap D.η_W (D.Q h).π ≫ e_η.hom ≫ eA₁.hom
    have : SmoothOfRelativeDimension D.g ((rmAbelianScheme X).baseChange (X.ηU D.τ₁)).toOver.hom := by
      have : SmoothOfRelativeDimension D.g (rmAbelianScheme X).toOver.hom := X.relDim
      exact smooth_baseChange (rmAbelianScheme X) D.g (X.ηU D.τ₁)
    have : Etale (AbelianScheme.toOverHom φ_self).left :=
      @etale_toOverHom_comp _ _ _ _ _ _ (isIso_toOverHom_of_isIso eA₀.inv)
        (@etale_toOverHom_comp _ _ _ _ _ _ (etale_baseChangeMap D.η_W (D.Q h).π)
          (@etale_toOverHom_comp _ _ _ _ _ _ (isIso_toOverHom_of_isIso e_η.hom)
            (isIso_toOverHom_of_isIso eA₁.hom)))
    let u_ℂ := (isUnit_natCast_specComplex (Ideal.absNorm_eq_zero_iff.not.mpr (D.h𝔞_ne h))).unit⁻¹
    (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g φ_self).hom.hom ≫
        (globalHodgeLine (Spec (.of ℂ)) ((rmAbelianScheme X).baseChange (X.ηU D.τ₁)) D.g).obj.globalSectionsSmul
          (u_ℂ : Γ(Spec (.of ℂ), ⊤)) =
      (globalHodgeLine (Spec (.of ℂ)) ((rmAbelianScheme X).baseChange (X.ηU D.τ₁)) D.g).obj.globalSectionsSmul
        (toSpecℂ ⊤ (automorphyFactor 1 (D.γ h) D.τ₁)) := by
  intro e_η eA₀ eA₁ φ_self hSm hEt u_ℂ
  have hcard : Fintype.card (InfinitePlace F) = D.g := card_infinitePlace_eq_finrank
  have h0 : ((rmAbelianScheme X).baseChange (X.ηU D.τ₁)).zeroSection = ((X.u D.τ₁).expMap 0).left :=
    rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X D.τ₁
  have hexp : ∀ z : RMComplexSpace F,
      (X.u D.τ₁).expMap z ≫ AbelianScheme.toOverHom φ_self =
        (X.u D.τ₁).expMap (rmMoebiusEquiv (D.γ h) D.τ₁ z) := fun z ↦ by
    have h1 := (D.exists_orbitElementHodgeExtension h).choose_spec.choose_spec.1 z
    have htr : ∀ {τ' : HilbertHalfSpace F} (ht : τ' = D.τ₁)
        (h' : (D.η_W ≫ (σW h⁻¹).asIso.hom) ≫ u₀ = X.ηU τ')
        (h'' : (D.η_W ≫ (σW h⁻¹).asIso.hom) ≫ u₀ = X.ηU D.τ₁)
        (v : RMComplexSpace F),
        (X.u D.τ₁).expMap z ≫ AbelianScheme.toOverHom
          (eA₀.inv ≫ BoundaryFrame.baseChangeMap D.η_W (D.Q h).π ≫ e_η.hom ≫
            (abelianBaseChangeCompIso D.A₀ (σW h⁻¹).asIso.hom D.η_W ≪≫
              abelianBaseChangeCompIso (rmAbelianScheme X) u₀ (D.η_W ≫ (σW h⁻¹).asIso.hom) ≪≫
              eqToIso (congrArg (rmAbelianScheme X).baseChange h')).hom) = (X.u τ').expMap v →
        (X.u D.τ₁).expMap z ≫ AbelianScheme.toOverHom
          (eA₀.inv ≫ BoundaryFrame.baseChangeMap D.η_W (D.Q h).π ≫ e_η.hom ≫
            (abelianBaseChangeCompIso D.A₀ (σW h⁻¹).asIso.hom D.η_W ≪≫
              abelianBaseChangeCompIso (rmAbelianScheme X) u₀ (D.η_W ≫ (σW h⁻¹).asIso.hom) ≪≫
              eqToIso (congrArg (rmAbelianScheme X).baseChange h'')).hom) = (X.u D.τ₁).expMap v := by
      intro _ ht _ _ _ hprev; subst ht; exact hprev
    exact htr hfix (D.hη_act h) (by rw [D.hη_act h, hfix]) (rmMoebiusMap 1 (D.γ h) D.τ₁ z) h1
  let addτ : New.AddObj ((Over.pullback (X.ηU D.τ₁)).obj X.A_U) := New.pullbackAddObj (X.ηU D.τ₁)
  let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU D.τ₁)).toOver := addτ
  let uτ : New.Uniformisation ((rmAbelianScheme X).baseChange (X.ηU D.τ₁)).toOver (RMComplexSpace F) :=
    X.u D.τ₁
  have hdet := @hodgeIso_of_etaleIsog_complex_of_unif F _ _
    ((rmAbelianScheme X).baseChange (X.ηU D.τ₁)) addτ D.g hSm hcard uτ h0 φ_self hEt
    (rmMoebiusEquiv (D.γ h) D.τ₁) hexp
  rw [hdet, ← Scheme.Modules.globalSectionsSmul_mul]
  congr 1
  have hu_spec : (u_ℂ : Γ(Spec (.of ℂ), ⊤)) = toSpecℂ ⊤ ((Ideal.absNorm (D.𝔞 h) : ℂ)⁻¹) := by
    have hN0 : (Ideal.absNorm (D.𝔞 h) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (D.h𝔞_ne h))
    have hmul : (u_ℂ : Γ(Spec (.of ℂ), ⊤)) * toSpecℂ ⊤ (Ideal.absNorm (D.𝔞 h) : ℂ) = 1 := by
      rw [map_natCast]
      have := (isUnit_natCast_specComplex (Ideal.absNorm_eq_zero_iff.not.mpr (D.h𝔞_ne h))).unit.inv_mul
      simpa only [u_ℂ, IsUnit.unit_spec] using this
    have hmul2 : toSpecℂ ⊤ ((Ideal.absNorm (D.𝔞 h) : ℂ)⁻¹) *
        toSpecℂ ⊤ (Ideal.absNorm (D.𝔞 h) : ℂ) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hN0, map_one]
    have hunit : IsUnit (toSpecℂ ⊤ (Ideal.absNorm (D.𝔞 h) : ℂ)) :=
      (isUnit_iff_ne_zero.mpr hN0).map (toSpecℂ ⊤)
    exact hunit.mul_right_cancel (hmul.trans hmul2.symm)
  rw [hu_spec, ← map_mul]
  exact congrArg (toSpecℂ ⊤)
    (absNorm_inv_mul_det_rmMoebiusMap_eq_automorphyFactor (D.hγ_plus h) (D.hlat h) D.τ₁)

end ComplexFiberEvaluation

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
