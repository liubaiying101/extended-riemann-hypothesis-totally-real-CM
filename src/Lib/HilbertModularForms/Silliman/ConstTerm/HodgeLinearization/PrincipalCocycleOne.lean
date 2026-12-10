module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.DiamondIdealReps
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamondDet
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamondDetAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.PrincipalTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.QuotientComplex
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.QuotientComplexBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalSubgroup
import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitGroupInvariance
import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalInvariance
import Lib.Shimura.ArcExtension
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.GroupScheme.Separated

/-!
# Complex Hodge Unit Identity for Normalized RM Möbius Isogenies

Proves `hodgeIso_rmAct_complex`, `scalar_gl2_smul`, and `moebius_hodge_one_spec`: over
`Spec (.of ℂ)`, the `(Ideal.absNorm 𝔞₁)⁻¹`-normalized Hodge isomorphism of a principal congruence
rescaling equals `𝟙`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain Limits MonoidalCategory
  CartesianMonoidalCategory NumberField NumberField.InfinitePlace Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.Variety
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly

section MoebiusCocycleOne

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Action of `rm.act α` on `globalHodgeLine (Spec ℂ) A_τ g` for any nonzero `α : 𝓞 F`. -/
lemma hodgeIso_rmAct_complex {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P₀ p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C) (τ : HilbertHalfSpace F)
    (α : 𝓞 F) (hα : α ≠ 0) :
    let g := Module.finrank ℚ F
    let A_τ := (rmAbelianScheme X).baseChange (X.ηU τ)
    let rm_τ := rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ)
    have : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
    have : SmoothOfRelativeDimension g A_τ.toOver.hom := smooth_baseChange (rmAbelianScheme X) g (X.ηU τ)
    have hN : IsUnit ((Ideal.absNorm (Ideal.span {α}) : ℕ) : Γ(Spec (.of ℂ), ⊤)) :=
      isUnit_natCast_specComplex
        (Ideal.absNorm_eq_zero_iff.not.mpr (mt Ideal.span_singleton_eq_bot.mp hα))
    have : Etale (AbelianScheme.toOverHom (rm_τ.act α)).left :=
      (etale_rmAct_of_isUnit_absNorm A_τ rm_τ hN).1
    (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g (rm_τ.act α)).hom.hom =
      (globalHodgeLine (Spec (.of ℂ)) A_τ g).obj.globalSectionsSmul
        ((Algebra.norm ℤ α : ℤ) : Γ(Spec (.of ℂ), ⊤)) := by
  intro g A_τ rm_τ _ _ hN _
  simpa [g, A_τ, rm_τ] using rmAbelianScheme_det_over_baseChange X (X.ηU τ) α hα hN

lemma scalar_gl2_smul (c : Fˣ) (τ : HilbertHalfSpace F) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) c • τ = τ := by
  ext w
  rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos]
  · have hc0 : (realEmb w (c : F) : ℂ) ≠ 0 := by
      exact_mod_cast (map_ne_zero (realEmb w)).mpr c.ne_zero
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal, Matrix.GeneralLinearGroup.scalar, hc0]
  · have hsc : ((toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) c)).det : ℝ) =
        (realEmb w (c : F)) ^ 2 := by
      change ((realEmb w).mapMatrix _).det = _
      rw [← RingHom.map_det]
      simp [Fintype.card_fin]
    rw [hsc]; exact sq_pos_of_ne_zero ((map_ne_zero (realEmb w)).mpr c.ne_zero)

lemma rm_ne_zero_of_totPos {α : 𝓞 F} (hα : NumberField.IsTotallyPositive (α : F)) :
    α ≠ 0 := fun h ↦ by
  simpa [h] using NumberField.isTotallyPositive_iff.mp hα
    (Classical.arbitrary (InfinitePlace F)) (IsTotallyReal.isReal _)

/-- **Complex unit identity for `Norm(𝔞₁)⁻¹`-normalized RM Möbius isogenies:** if
`𝔞₁ * (β₁) = (α₁)` with totally positive `α₁, β₁ : 𝓞 F` and `γ₁ = scalar (β₁ / α₁) * γ_c`
(`γ_c ∈ rmPrincipalUnitCong`), then `(Ideal.absNorm 𝔞₁)⁻¹ • hodgeIso_of_etaleIsog (φ₁ ≫ e₁) = 𝟙`. -/
theorem moebius_hodge_one_spec
    (P : PolarizationData F) {p0 : ℕ} {e : F} {c : NarrowClassGroup F}
    (he : IsOddPolChoice (P.t c) p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr3 : 3 ≤ r)
    (hpad : RMHasPadding F r 1) (i : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    [Fintype (RMLevelIndex (P.t c) e (r * r * n))]
    [Finite (RMLevelIndex (P.t c) e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    (hT : IsUnit (Nat.card (RMLevelIndex (P.t c) e (r * r * n)) : O))
    {C : RMLevelClosure (P.t c) he hn hr (by omega) i ιO}
    (X : RMConcreteFamily (P.t c) he hn hr (by omega) i ιO C)
    {τ₁ : HilbertHalfSpace F} {γ₁ : GL (Fin 2) F} {𝔞₁ : Ideal (𝓞 F)} (h𝔞₁ : 𝔞₁ ≠ ⊥)
    {α₁ β₁ : 𝓞 F} (hα₁ : NumberField.IsTotallyPositive (α₁ : F))
    (hβ₁ : NumberField.IsTotallyPositive (β₁ : F))
    (hideal : 𝔞₁ * Ideal.span {β₁} = Ideal.span {α₁})
    {γ_c : GL (Fin 2) F} (hγc : γ_c ∈ rmPrincipalUnitCong P he hn hr i 𝔫)
    (hγ₁_eq : γ₁ = Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.mk0 ((β₁ : F) / (α₁ : F))
        (div_ne_zero (by exact_mod_cast rm_ne_zero_of_totPos hβ₁)
          (by exact_mod_cast rm_ne_zero_of_totPos hα₁))) * γ_c)
    (hη₁ : X.ηU (γ₁ • τ₁) = X.ηU τ₁)
    (φ₁ : (rmAbelianScheme X).baseChange (X.ηU τ₁) ⟶ (rmAbelianScheme X).baseChange (X.ηU (γ₁ • τ₁)))
    [Etale (AbelianScheme.toOverHom φ₁).left]
    (hφ₁_exp : ∀ z : RMComplexSpace F,
      (X.u τ₁).expMap z ≫ AbelianScheme.toOverHom φ₁ =
        (X.u (γ₁ • τ₁)).expMap (rmMoebiusMap 1 γ₁ τ₁ z)) :
    let g := Module.finrank ℚ F
    let A₁ := (rmAbelianScheme X).baseChange (X.ηU τ₁)
    let e₁ : (rmAbelianScheme X).baseChange (X.ηU (γ₁ • τ₁)) ≅ A₁ :=
      eqToIso (congrArg (rmAbelianScheme X).baseChange hη₁)
    have : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
    have : SmoothOfRelativeDimension g A₁.toOver.hom := smooth_baseChange (rmAbelianScheme X) g (X.ηU τ₁)
    have : Etale (AbelianScheme.toOverHom (φ₁ ≫ e₁.hom)).left := by
      have := isIso_toOverHom_of_isIso e₁.hom
      rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
    let u₁ := (isUnit_natCast_specComplex (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞₁)).unit⁻¹
    (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g (φ₁ ≫ e₁.hom)).hom.hom ≫
      (globalHodgeLine (Spec (.of ℂ)) A₁ g).obj.globalSectionsSmul (u₁ : Γ(Spec (.of ℂ), ⊤)) = 𝟙 _ := by
  intro g A₁ e₁ _ _ _ u₁
  have hα₁0 : α₁ ≠ 0 := rm_ne_zero_of_totPos hα₁
  have hβ₁0 : β₁ ≠ 0 := rm_ne_zero_of_totPos hβ₁
  have ⟨_, v, hv_det, hv_sub⟩ := hγc
  have hv_norm : Algebra.norm ℤ (v : 𝓞 F) = 1 := by
    have hrM : r ∣ rmPrincipalMod P e n r i 𝔫 c :=
      ⟨2 * r ^ i * (r * n) * polDegree (P.t c) e * Ideal.absNorm 𝔫.1, by
        dsimp only [rmPrincipalMod]; ring⟩
    exact rmPrincipalUnitCong_unit_norm_eq_one hr3 hrM v (by simpa [natIdeal] using hv_sub)
  have hηc : X.ηU (γ_c • τ₁) = X.ηU τ₁ :=
    (rm_moebius_invariance_of_mem_rmPrincipalUnitCong P he hn hr hr3 hpad i 𝔫 hT X hγc τ₁).1
  have hγ₁_smul : γ₁ • τ₁ = γ_c • τ₁ := by rw [hγ₁_eq, gl2_mul_smul, scalar_gl2_smul]
  let rm₁ := rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ₁)
  have hcomm : rm₁.act (β₁ * (v : 𝓞 F)) ≫ φ₁ ≫ e₁.hom = rm₁.act α₁ := by
    apply AbelianScheme.toOverHom_injective
    have hunit {Y : Over (Spec (.of ℂ))} (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y) :
        toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x := by
      apply Over.OverMorphism.ext; simp [ValuativeArc.genericPt]
    refine (isSeparatingFamily_atGeneric_of_surjective (X.u τ₁).surjective).hom_ext fun z ↦ ?_
    simp_rw [hunit]
    have hR : (X.u τ₁).expMap z ≫ AbelianScheme.toOverHom (rm₁.act α₁) =
        (X.u τ₁).expMap (rmIntAction α₁ z) := by
      rw [rmConcreteFamily_fiber_rmAct_eq_smul, ← X.u_smul]
    have hL : (X.u τ₁).expMap z ≫ AbelianScheme.toOverHom (rm₁.act (β₁ * (v : 𝓞 F)) ≫ φ₁ ≫ e₁.hom) =
        (X.u τ₁).expMap (rmIntAction α₁ z) := by
      have hstep1 : (X.u τ₁).expMap z ≫ AbelianScheme.toOverHom (rm₁.act (β₁ * (v : 𝓞 F))) =
          (X.u τ₁).expMap (rmIntAction (β₁ * (v : 𝓞 F)) z) := by
        rw [rmConcreteFamily_fiber_rmAct_eq_smul, ← X.u_smul]
      have hstep : (X.u τ₁).expMap z ≫ AbelianScheme.toOverHom (rm₁.act (β₁ * (v : 𝓞 F)) ≫ φ₁ ≫ e₁.hom) =
          (X.u (γ₁ • τ₁)).expMap (rmMoebiusMap 1 γ₁ τ₁ (rmIntAction (β₁ * (v : 𝓞 F)) z)) ≫
            AbelianScheme.toOverHom e₁.hom := by
        apply Over.OverMorphism.ext
        let p0 : (𝟙_ (Over (Spec (.of ℂ)))).left ⟶ (X.fiber (X.ηU τ₁)).left := ((X.u τ₁).expMap z).left
        let m1 : (X.fiber (X.ηU τ₁)).left ⟶ (X.fiber (X.ηU τ₁)).left :=
          (AbelianScheme.toOverHom (rm₁.act (β₁ * (v : 𝓞 F)))).left
        let f1 : (X.fiber (X.ηU τ₁)).left ⟶ (X.fiber (X.ηU (γ₁ • τ₁))).left :=
          (AbelianScheme.toOverHom φ₁).left
        let ee1 : (X.fiber (X.ηU (γ₁ • τ₁))).left ⟶ (X.fiber (X.ηU τ₁)).left :=
          (AbelianScheme.toOverHom e₁.hom).left
        have hl1 : p0 ≫ m1 = ((X.u τ₁).expMap (rmIntAction (β₁ * (v : 𝓞 F)) z)).left :=
          congrArg Over.Hom.left hstep1
        have hl2 : ((X.u τ₁).expMap (rmIntAction (β₁ * (v : 𝓞 F)) z)).left ≫ f1 =
            ((X.u (γ₁ • τ₁)).expMap (rmMoebiusMap 1 γ₁ τ₁ (rmIntAction (β₁ * (v : 𝓞 F)) z))).left :=
          congrArg Over.Hom.left (hφ₁_exp (rmIntAction (β₁ * (v : 𝓞 F)) z))
        change p0 ≫ m1 ≫ f1 ≫ ee1 =
          ((X.u (γ₁ • τ₁)).expMap (rmMoebiusMap 1 γ₁ τ₁ (rmIntAction (β₁ * (v : 𝓞 F)) z))).left ≫ ee1
        rw [← Category.assoc, hl1, ← Category.assoc, hl2]
      rw [hstep]
      have hsc_z : rmMoebiusMap 1 γ₁ τ₁ (rmIntAction (β₁ * (v : 𝓞 F)) z) =
          rmMoebiusMap ((v : (𝓞 F)ˣ) : F) γ_c τ₁ (rmIntAction α₁ z) := by
        rw [hγ₁_eq, rmMoebiusMap_scalar_mul]
        ext w
        simp only [rmMoebiusMap, rmIntAction, ContinuousLinearMap.pi_apply, FunLike.coe_smul,
          Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, one_mul, Units.val_mk0,
          map_inv₀, map_div₀, map_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div]
        have hαw : (realEmb w (α₁ : F) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb w)).mpr (by exact_mod_cast hα₁0))
        have hβw : (realEmb w (β₁ : F) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb w)).mpr (by exact_mod_cast hβ₁0))
        have hd0 : UpperHalfPlane.denom (toGLReal w γ_c) (τ₁ w) ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
        field_simp [hαw, hβw, hd0]
      rw [hsc_z]
      have htr_gen : ∀ {τ' τ'' : HilbertHalfSpace F} (h : τ' = τ'')
          (hη' : X.ηU τ' = X.ηU τ₁) (hη'' : X.ηU τ'' = X.ηU τ₁) (w : RMComplexSpace F),
          (X.u τ').expMap w ≫
              AbelianScheme.toOverHom (eqToIso (congrArg (rmAbelianScheme X).baseChange hη')).hom =
            (X.u τ'').expMap w ≫ eqToHom (congrArg X.fiber hη'') := by
        intro τ' τ'' h hη' hη'' w; subst h
        have heq_f : ∀ {y₁ y₂ : Spec (.of ℂ) ⟶ X.U_ab.toScheme} (hy : y₁ = y₂),
            AbelianScheme.toOverHom (eqToIso (congrArg (rmAbelianScheme X).baseChange hy)).hom =
              eqToHom (congrArg X.fiber hy) := by intro y₁ y₂ hy; subst hy; rfl
        exact congrArg (_ ≫ ·) (heq_f hη')
      rw [htr_gen hγ₁_smul hη₁ hηc,
        ← rmPrincipalUnitCong_eqToHom_expMap P he hn hr hr3 hpad i 𝔫 hT X hγc hv_det hv_sub τ₁ hηc,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [hL, hR]
  have hβv0 : β₁ * (v : 𝓞 F) ≠ 0 := mul_ne_zero hβ₁0 (Units.ne_zero v)
  have hNβv : IsUnit ((Ideal.absNorm (Ideal.span {β₁ * (v : 𝓞 F)}) : ℕ) : Γ(Spec (.of ℂ), ⊤)) :=
    isUnit_natCast_specComplex
      (Ideal.absNorm_eq_zero_iff.not.mpr (mt Ideal.span_singleton_eq_bot.mp hβv0))
  have hNα : IsUnit ((Ideal.absNorm (Ideal.span {α₁}) : ℕ) : Γ(Spec (.of ℂ), ⊤)) :=
    isUnit_natCast_specComplex
      (Ideal.absNorm_eq_zero_iff.not.mpr (mt Ideal.span_singleton_eq_bot.mp hα₁0))
  have : Etale (AbelianScheme.toOverHom (rm₁.act (β₁ * (v : 𝓞 F)))).left :=
    (etale_rmAct_of_isUnit_absNorm A₁ rm₁ hNβv).1
  have : Etale (AbelianScheme.toOverHom (rm₁.act α₁)).left :=
    (etale_rmAct_of_isUnit_absNorm A₁ rm₁ hNα).1
  have hEtL : Etale (AbelianScheme.toOverHom (rm₁.act (β₁ * (v : 𝓞 F)) ≫ φ₁ ≫ e₁.hom)).left := by
    rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
  have h0 := congrArg (fun k ↦ k.hom.hom)
    ((hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g (rm₁.act (β₁ * (v : 𝓞 F))) (φ₁ ≫ e₁.hom)).symm.trans
      (hodgeIso_of_etaleIsog_congr (Spec (.of ℂ)) g hcomm))
  dsimp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom] at h0
  rw [hodgeIso_rmAct_complex X τ₁ (β₁ * (v : 𝓞 F)) hβv0, hodgeIso_rmAct_complex X τ₁ α₁ hα₁0,
    show Algebra.norm ℤ (β₁ * (v : 𝓞 F)) = Ideal.absNorm (Ideal.span {β₁}) by
      rw [map_mul, hv_norm, mul_one, ← absNorm_span_singleton_eq_algebraNorm_of_isTotallyPositive hβ₁],
    (absNorm_span_singleton_eq_algebraNorm_of_isTotallyPositive hα₁).symm,
    Int.cast_natCast, Int.cast_natCast] at h0
  have hnorm : ((Ideal.absNorm 𝔞₁ : ℕ) : Γ(Spec (.of ℂ), ⊤)) *
      ((Ideal.absNorm (Ideal.span {β₁}) : ℕ) : Γ(Spec (.of ℂ), ⊤)) =
      ((Ideal.absNorm (Ideal.span {α₁}) : ℕ) : Γ(Spec (.of ℂ), ⊤)) := by
    simpa [map_mul] using congrArg (fun I : Ideal (𝓞 F) ↦ ((Ideal.absNorm I : ℕ) : Γ(Spec (.of ℂ), ⊤))) hideal
  have hNβ : IsUnit ((Ideal.absNorm (Ideal.span {β₁}) : ℕ) : Γ(Spec (.of ℂ), ⊤)) :=
    isUnit_natCast_specComplex
      (Ideal.absNorm_eq_zero_iff.not.mpr (mt Ideal.span_singleton_eq_bot.mp hβ₁0))
  have hunit1 : (isUnit_natCast_specComplex (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞₁)).unit * hNβ.unit =
      hNα.unit := by ext; simpa [IsUnit.unit_spec] using hnorm
  have hsc : (u₁ : Γ(Spec (.of ℂ), ⊤)) =
      ((hNα.unit⁻¹ : Γ(Spec (.of ℂ), ⊤)ˣ) : Γ(Spec (.of ℂ), ⊤)) *
        ((Ideal.absNorm (Ideal.span {β₁}) : ℕ) : Γ(Spec (.of ℂ), ⊤)) := by
    have : u₁ = hNα.unit⁻¹ * hNβ.unit := by
      dsimp only [u₁]; rw [← hunit1, mul_inv_rev, mul_comm hNβ.unit⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    simpa [IsUnit.unit_spec] using congrArg Units.val this
  rw [hsc, Scheme.Modules.globalSectionsSmul_mul, ← Category.assoc, h0,
    ← Scheme.Modules.globalSectionsSmul_mul,
    show ((hNα.unit⁻¹ : Γ(Spec (.of ℂ), ⊤)ˣ) : Γ(Spec (.of ℂ), ⊤)) *
      ((Ideal.absNorm (Ideal.span {α₁}) : ℕ) : Γ(Spec (.of ℂ), ⊤)) = 1 by simp,
    Scheme.Modules.globalSectionsSmul_one]

end MoebiusCocycleOne

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
