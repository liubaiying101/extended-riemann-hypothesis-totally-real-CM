module

public import Lib.HilbertModularForms.Geometry.Engine.RMTorsionTwoFlat
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.PrincipalCocycleOne
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.QuotientComplexBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalSubgroup
import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.DiamondIdealReps
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.PrincipalTransport
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.QuotientComplex
import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitGroupInvariance
import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalInvariance
import Lib.Shimura.ArcExtension
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import TauCeti.AlgebraicGeometry.GroupScheme.Separated

/-!
# Complex Hodge 1-Cocycle Identity for Normalized RM Möbius Isogenies

Proves `moebius_hodge_mul_spec`: over `Spec (.of ℂ)`, the `(Ideal.absNorm 𝔞)⁻¹`-normalized Hodge
isomorphisms `hodgeIso_of_etaleIsog (Spec ℂ) g φ` satisfy exact 1-cocycle coherence under
principal congruence decompositions.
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

section MoebiusCocycleMul

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Complex 1-cocycle identity for `Norm(𝔞)⁻¹`-normalized RM Möbius isogenies:** if
`𝔞₁₂ * (β) = 𝔞₁ * 𝔞₂ * (α)` with totally positive `α, β : 𝓞 F` and
`γ₁₂ = scalar (β / α) * γ_c * (γ₂ * γ₁)` (`γ_c ∈ rmPrincipalUnitCong`), then
`(N 𝔞₁₂)⁻¹ • hodgeIso(φ₁₂ ≫ e₁₂) = (N 𝔞₁ * N 𝔞₂)⁻¹ • hodgeIso(φ₁ ≫ φ₂)`. -/
theorem moebius_hodge_mul_spec
    (P : PolarizationData F) {p0 : ℕ} {e : F} {c : NarrowClassGroup F}
    (he : IsOddPolChoice (P.t c) p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr3 : 3 ≤ r)
    (hpad : RMHasPadding F r 1) (i : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    [Fintype (RMLevelIndex (P.t c) e (r * r * n))]
    [Finite (RMLevelIndex (P.t c) e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    (hT : IsUnit (Nat.card (RMLevelIndex (P.t c) e (r * r * n)) : O))
    {C : RMLevelClosure (P.t c) he hn hr (by omega) i ιO}
    (X : RMConcreteFamily (P.t c) he hn hr (by omega) i ιO C)
    {τ₁ : HilbertHalfSpace F} {γ₁ γ₂ γ₁₂ : GL (Fin 2) F}
    (hγ₁ : γ₁ ∈ GL2Plus F) (hγ₂ : γ₂ ∈ GL2Plus F)
    {𝔞₁ 𝔞₂ 𝔞₁₂ : Ideal (𝓞 F)} (h𝔞₁ : 𝔞₁ ≠ ⊥) (h𝔞₂ : 𝔞₂ ≠ ⊥) (h𝔞₁₂ : 𝔞₁₂ ≠ ⊥)
    {α β : 𝓞 F} (hα : NumberField.IsTotallyPositive (α : F))
    (hβ : NumberField.IsTotallyPositive (β : F))
    (hideal : 𝔞₁₂ * Ideal.span {β} = 𝔞₁ * 𝔞₂ * Ideal.span {α})
    {γ_c : GL (Fin 2) F} (hγc : γ_c ∈ rmPrincipalUnitCong P he hn hr i 𝔫)
    (hγ₁₂_eq : γ₁₂ = Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.mk0 ((β : F) / (α : F))
        (div_ne_zero (by exact_mod_cast rm_ne_zero_of_totPos hβ)
          (by exact_mod_cast rm_ne_zero_of_totPos hα))) * γ_c * (γ₂ * γ₁))
    (hη₁₂ : X.ηU (γ₁₂ • τ₁) = X.ηU (γ₂ • (γ₁ • τ₁)))
    (φ₁ : (rmAbelianScheme X).baseChange (X.ηU τ₁) ⟶ (rmAbelianScheme X).baseChange (X.ηU (γ₁ • τ₁)))
    (φ₂ : (rmAbelianScheme X).baseChange (X.ηU (γ₁ • τ₁)) ⟶
      (rmAbelianScheme X).baseChange (X.ηU (γ₂ • (γ₁ • τ₁))))
    (φ₁₂ : (rmAbelianScheme X).baseChange (X.ηU τ₁) ⟶ (rmAbelianScheme X).baseChange (X.ηU (γ₁₂ • τ₁)))
    [Etale (AbelianScheme.toOverHom φ₁).left] [Etale (AbelianScheme.toOverHom φ₂).left]
    [Etale (AbelianScheme.toOverHom φ₁₂).left]
    (hφ₁_exp : ∀ z, (X.u τ₁).expMap z ≫ AbelianScheme.toOverHom φ₁ =
      (X.u (γ₁ • τ₁)).expMap (rmMoebiusMap 1 γ₁ τ₁ z))
    (hφ₂_exp : ∀ z, (X.u (γ₁ • τ₁)).expMap z ≫ AbelianScheme.toOverHom φ₂ =
      (X.u (γ₂ • (γ₁ • τ₁))).expMap (rmMoebiusMap 1 γ₂ (γ₁ • τ₁) z))
    (hφ₁₂_exp : ∀ z, (X.u τ₁).expMap z ≫ AbelianScheme.toOverHom φ₁₂ =
      (X.u (γ₁₂ • τ₁)).expMap (rmMoebiusMap 1 γ₁₂ τ₁ z)) :
    let g := Module.finrank ℚ F
    let A₁ := (rmAbelianScheme X).baseChange (X.ηU τ₁)
    let A₂ := (rmAbelianScheme X).baseChange (X.ηU (γ₂ • (γ₁ • τ₁)))
    let e₁₂ : (rmAbelianScheme X).baseChange (X.ηU (γ₁₂ • τ₁)) ≅ A₂ :=
      eqToIso (congrArg (rmAbelianScheme X).baseChange hη₁₂)
    have : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
    have : SmoothOfRelativeDimension g A₁.toOver.hom := smooth_baseChange (rmAbelianScheme X) g (X.ηU τ₁)
    have : SmoothOfRelativeDimension g A₂.toOver.hom :=
      smooth_baseChange (rmAbelianScheme X) g (X.ηU (γ₂ • (γ₁ • τ₁)))
    have : Etale (AbelianScheme.toOverHom (φ₁₂ ≫ e₁₂.hom)).left := by
      have := isIso_toOverHom_of_isIso e₁₂.hom
      rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
    have : Etale (AbelianScheme.toOverHom (φ₁ ≫ φ₂)).left := by
      rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
    let u₁ := (isUnit_natCast_specComplex (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞₁)).unit⁻¹
    let u₂ := (isUnit_natCast_specComplex (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞₂)).unit⁻¹
    let u₁₂ := (isUnit_natCast_specComplex (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞₁₂)).unit⁻¹
    (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g (φ₁₂ ≫ e₁₂.hom)).hom.hom ≫
        (globalHodgeLine (Spec (.of ℂ)) A₁ g).obj.globalSectionsSmul (u₁₂ : Γ(Spec (.of ℂ), ⊤)) =
      (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g (φ₁ ≫ φ₂)).hom.hom ≫
        (globalHodgeLine (Spec (.of ℂ)) A₁ g).obj.globalSectionsSmul
          (((u₁ * u₂ : Γ(Spec (.of ℂ), ⊤)ˣ) : Γ(Spec (.of ℂ), ⊤))) := by
  intro g A₁ A₂ e₁₂ _ _ _ _ _ u₁ u₂ u₁₂
  have hα0 : α ≠ 0 := rm_ne_zero_of_totPos hα
  have hβ0 : β ≠ 0 := rm_ne_zero_of_totPos hβ
  have ⟨_, v, hv_det, hv_sub⟩ := hγc
  have hv_norm : Algebra.norm ℤ (v : 𝓞 F) = 1 := by
    have hrM : r ∣ rmPrincipalMod P e n r i 𝔫 c :=
      ⟨2 * r ^ i * (r * n) * polDegree (P.t c) e * Ideal.absNorm 𝔫.1, by
        dsimp only [rmPrincipalMod]; ring⟩
    exact rmPrincipalUnitCong_unit_norm_eq_one hr3 hrM v (by simpa [natIdeal] using hv_sub)
  let τ₂ := γ₂ • (γ₁ • τ₁)
  have hηc : X.ηU (γ_c • τ₂) = X.ηU τ₂ :=
    (rm_moebius_invariance_of_mem_rmPrincipalUnitCong P he hn hr hr3 hpad i 𝔫 hT X hγc τ₂).1
  have hγ₁₂_smul : γ₁₂ • τ₁ = γ_c • τ₂ := by
    rw [hγ₁₂_eq, mul_assoc, gl2_mul_smul, gl2_mul_smul, scalar_gl2_smul, gl2_mul_smul]
  let rm₁ := rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ₁)
  have hcomm : rm₁.act (β * (v : 𝓞 F)) ≫ φ₁₂ ≫ e₁₂.hom = rm₁.act α ≫ φ₁ ≫ φ₂ := by
    apply AbelianScheme.toOverHom_injective
    have hunit {Y : Over (Spec (.of ℂ))} (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y) :
        toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x := by
      apply Over.OverMorphism.ext; simp [ValuativeArc.genericPt]
    refine (isSeparatingFamily_atGeneric_of_surjective (X.u τ₁).surjective).hom_ext fun z ↦ ?_
    simp_rw [hunit]
    have hR : (X.u τ₁).expMap z ≫ AbelianScheme.toOverHom (rm₁.act α ≫ φ₁ ≫ φ₂) =
        (X.u τ₂).expMap (rmMoebiusMap 1 (γ₂ * γ₁) τ₁ (rmIntAction α z)) := by
      have hstep1 : (X.u τ₁).expMap z ≫ AbelianScheme.toOverHom (rm₁.act α) =
          (X.u τ₁).expMap (rmIntAction α z) := by
        rw [rmConcreteFamily_fiber_rmAct_eq_smul, ← X.u_smul]
      have hstep : (X.u τ₁).expMap z ≫ AbelianScheme.toOverHom (rm₁.act α ≫ φ₁ ≫ φ₂) =
          (X.u τ₂).expMap (rmMoebiusMap 1 γ₂ (γ₁ • τ₁) (rmMoebiusMap 1 γ₁ τ₁ (rmIntAction α z))) := by
        apply Over.OverMorphism.ext
        let p0 : (𝟙_ (Over (Spec (.of ℂ)))).left ⟶ (X.fiber (X.ηU τ₁)).left := ((X.u τ₁).expMap z).left
        let mα : (X.fiber (X.ηU τ₁)).left ⟶ (X.fiber (X.ηU τ₁)).left :=
          (AbelianScheme.toOverHom (rm₁.act α)).left
        let f1 : (X.fiber (X.ηU τ₁)).left ⟶ (X.fiber (X.ηU (γ₁ • τ₁))).left :=
          (AbelianScheme.toOverHom φ₁).left
        let f2 : (X.fiber (X.ηU (γ₁ • τ₁))).left ⟶ (X.fiber (X.ηU τ₂)).left :=
          (AbelianScheme.toOverHom φ₂).left
        have hl1 : p0 ≫ mα = ((X.u τ₁).expMap (rmIntAction α z)).left :=
          congrArg Over.Hom.left hstep1
        have hl2 : ((X.u τ₁).expMap (rmIntAction α z)).left ≫ f1 =
            ((X.u (γ₁ • τ₁)).expMap (rmMoebiusMap 1 γ₁ τ₁ (rmIntAction α z))).left :=
          congrArg Over.Hom.left (hφ₁_exp (rmIntAction α z))
        have hl3 : ((X.u (γ₁ • τ₁)).expMap (rmMoebiusMap 1 γ₁ τ₁ (rmIntAction α z))).left ≫ f2 =
            ((X.u τ₂).expMap (rmMoebiusMap 1 γ₂ (γ₁ • τ₁) (rmMoebiusMap 1 γ₁ τ₁ (rmIntAction α z)))).left :=
          congrArg Over.Hom.left (hφ₂_exp (rmMoebiusMap 1 γ₁ τ₁ (rmIntAction α z)))
        change p0 ≫ mα ≫ f1 ≫ f2 = _
        rw [← Category.assoc, hl1, ← Category.assoc, hl2, hl3]
      rw [hstep, rmMoebiusMap_comp 1 1 hγ₁ τ₁, one_mul]
    have hL : (X.u τ₁).expMap z ≫ AbelianScheme.toOverHom (rm₁.act (β * (v : 𝓞 F)) ≫ φ₁₂ ≫ e₁₂.hom) =
        (X.u τ₂).expMap (rmMoebiusMap 1 (γ₂ * γ₁) τ₁ (rmIntAction α z)) := by
      have hstep1 : (X.u τ₁).expMap z ≫ AbelianScheme.toOverHom (rm₁.act (β * (v : 𝓞 F))) =
          (X.u τ₁).expMap (rmIntAction (β * (v : 𝓞 F)) z) := by
        rw [rmConcreteFamily_fiber_rmAct_eq_smul, ← X.u_smul]
      have hstep : (X.u τ₁).expMap z ≫ AbelianScheme.toOverHom (rm₁.act (β * (v : 𝓞 F)) ≫ φ₁₂ ≫ e₁₂.hom) =
          (X.u (γ₁₂ • τ₁)).expMap (rmMoebiusMap 1 γ₁₂ τ₁ (rmIntAction (β * (v : 𝓞 F)) z)) ≫
            AbelianScheme.toOverHom e₁₂.hom := by
        apply Over.OverMorphism.ext
        let p0 : (𝟙_ (Over (Spec (.of ℂ)))).left ⟶ (X.fiber (X.ηU τ₁)).left := ((X.u τ₁).expMap z).left
        let mβ : (X.fiber (X.ηU τ₁)).left ⟶ (X.fiber (X.ηU τ₁)).left :=
          (AbelianScheme.toOverHom (rm₁.act (β * (v : 𝓞 F)))).left
        let f12 : (X.fiber (X.ηU τ₁)).left ⟶ (X.fiber (X.ηU (γ₁₂ • τ₁))).left :=
          (AbelianScheme.toOverHom φ₁₂).left
        let ee12 : (X.fiber (X.ηU (γ₁₂ • τ₁))).left ⟶ (X.fiber (X.ηU τ₂)).left :=
          (AbelianScheme.toOverHom e₁₂.hom).left
        have hl1 : p0 ≫ mβ = ((X.u τ₁).expMap (rmIntAction (β * (v : 𝓞 F)) z)).left :=
          congrArg Over.Hom.left hstep1
        have hl2 : ((X.u τ₁).expMap (rmIntAction (β * (v : 𝓞 F)) z)).left ≫ f12 =
            ((X.u (γ₁₂ • τ₁)).expMap (rmMoebiusMap 1 γ₁₂ τ₁ (rmIntAction (β * (v : 𝓞 F)) z))).left :=
          congrArg Over.Hom.left (hφ₁₂_exp (rmIntAction (β * (v : 𝓞 F)) z))
        change p0 ≫ mβ ≫ f12 ≫ ee12 =
          ((X.u (γ₁₂ • τ₁)).expMap (rmMoebiusMap 1 γ₁₂ τ₁ (rmIntAction (β * (v : 𝓞 F)) z))).left ≫ ee12
        rw [← Category.assoc, hl1, ← Category.assoc, hl2]
      rw [hstep]
      have hsc_z : rmMoebiusMap 1 γ₁₂ τ₁ (rmIntAction (β * (v : 𝓞 F)) z) =
          rmMoebiusMap ((v : (𝓞 F)ˣ) : F) γ_c τ₂ (rmMoebiusMap 1 (γ₂ * γ₁) τ₁ (rmIntAction α z)) := by
        rw [hγ₁₂_eq, mul_assoc, rmMoebiusMap_scalar_mul,
          show τ₂ = (γ₂ * γ₁) • τ₁ from (gl2_mul_smul γ₂ γ₁ τ₁).symm,
          rmMoebiusMap_comp 1 ((v : (𝓞 F)ˣ) : F) (mul_mem hγ₂ hγ₁) τ₁, mul_one]
        ext w
        simp only [rmMoebiusMap, rmIntAction, ContinuousLinearMap.pi_apply, FunLike.coe_smul,
          Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, one_mul, Units.val_mk0,
          map_inv₀, map_div₀, map_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div]
        have hαw : (realEmb w (α : F) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb w)).mpr (by exact_mod_cast hα0))
        have hβw : (realEmb w (β : F) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb w)).mpr (by exact_mod_cast hβ0))
        have hd0 : UpperHalfPlane.denom (toGLReal w (γ_c * (γ₂ * γ₁))) (τ₁ w) ≠ 0 :=
          UpperHalfPlane.denom_ne_zero _ _
        field_simp [hαw, hβw, hd0]
      rw [hsc_z]
      have htr_gen : ∀ {τ' τ'' : HilbertHalfSpace F} (h : τ' = τ'')
          (hη' : X.ηU τ' = X.ηU τ₂) (hη'' : X.ηU τ'' = X.ηU τ₂) (w : RMComplexSpace F),
          (X.u τ').expMap w ≫
              AbelianScheme.toOverHom (eqToIso (congrArg (rmAbelianScheme X).baseChange hη')).hom =
            (X.u τ'').expMap w ≫ eqToHom (congrArg X.fiber hη'') := by
        intro τ' τ'' h hη' hη'' w; subst h
        have heq_f : ∀ {y₁ y₂ : Spec (.of ℂ) ⟶ X.U_ab.toScheme} (hy : y₁ = y₂),
            AbelianScheme.toOverHom (eqToIso (congrArg (rmAbelianScheme X).baseChange hy)).hom =
              eqToHom (congrArg X.fiber hy) := by intro y₁ y₂ hy; subst hy; rfl
        exact congrArg (_ ≫ ·) (heq_f hη')
      rw [htr_gen hγ₁₂_smul hη₁₂ hηc,
        ← rmPrincipalUnitCong_eqToHom_expMap P he hn hr hr3 hpad i 𝔫 hT X hγc hv_det hv_sub τ₂ hηc,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [hL, hR]
  have hβv0 : β * (v : 𝓞 F) ≠ 0 := mul_ne_zero hβ0 (Units.ne_zero v)
  have hNβv : IsUnit ((Ideal.absNorm (Ideal.span {β * (v : 𝓞 F)}) : ℕ) : Γ(Spec (.of ℂ), ⊤)) :=
    isUnit_natCast_specComplex
      (Ideal.absNorm_eq_zero_iff.not.mpr (mt Ideal.span_singleton_eq_bot.mp hβv0))
  have hNα : IsUnit ((Ideal.absNorm (Ideal.span {α}) : ℕ) : Γ(Spec (.of ℂ), ⊤)) :=
    isUnit_natCast_specComplex
      (Ideal.absNorm_eq_zero_iff.not.mpr (mt Ideal.span_singleton_eq_bot.mp hα0))
  have hNβ : IsUnit ((Ideal.absNorm (Ideal.span {β}) : ℕ) : Γ(Spec (.of ℂ), ⊤)) :=
    isUnit_natCast_specComplex
      (Ideal.absNorm_eq_zero_iff.not.mpr (mt Ideal.span_singleton_eq_bot.mp hβ0))
  have : Etale (AbelianScheme.toOverHom (rm₁.act (β * (v : 𝓞 F)))).left :=
    (etale_rmAct_of_isUnit_absNorm A₁ rm₁ hNβv).1
  have : Etale (AbelianScheme.toOverHom (rm₁.act α)).left :=
    (etale_rmAct_of_isUnit_absNorm A₁ rm₁ hNα).1
  have hEtL : Etale (AbelianScheme.toOverHom (rm₁.act (β * (v : 𝓞 F)) ≫ φ₁₂ ≫ e₁₂.hom)).left := by
    rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
  have hEtR : Etale (AbelianScheme.toOverHom (rm₁.act α ≫ φ₁ ≫ φ₂)).left := by
    rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
  have h0 := congrArg (fun k ↦ k.hom.hom)
    ((hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g (rm₁.act (β * (v : 𝓞 F))) (φ₁₂ ≫ e₁₂.hom)).symm.trans
      ((hodgeIso_of_etaleIsog_congr (Spec (.of ℂ)) g hcomm).trans
        (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g (rm₁.act α) (φ₁ ≫ φ₂))))
  dsimp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom] at h0
  rw [hodgeIso_rmAct_complex X τ₁ (β * (v : 𝓞 F)) hβv0, hodgeIso_rmAct_complex X τ₁ α hα0,
    show Algebra.norm ℤ (β * (v : 𝓞 F)) = Ideal.absNorm (Ideal.span {β}) by
      rw [map_mul, hv_norm, mul_one, ← absNorm_span_singleton_eq_algebraNorm_of_isTotallyPositive hβ],
    (absNorm_span_singleton_eq_algebraNorm_of_isTotallyPositive hα).symm,
    Int.cast_natCast, Int.cast_natCast] at h0
  have hnorm : ((Ideal.absNorm 𝔞₁₂ : ℕ) : Γ(Spec (.of ℂ), ⊤)) *
      ((Ideal.absNorm (Ideal.span {β}) : ℕ) : Γ(Spec (.of ℂ), ⊤)) =
      ((Ideal.absNorm 𝔞₁ : ℕ) : Γ(Spec (.of ℂ), ⊤)) *
        ((Ideal.absNorm 𝔞₂ : ℕ) : Γ(Spec (.of ℂ), ⊤)) *
        ((Ideal.absNorm (Ideal.span {α}) : ℕ) : Γ(Spec (.of ℂ), ⊤)) := by
    simpa [map_mul, mul_assoc] using
      congrArg (fun I : Ideal (𝓞 F) ↦ ((Ideal.absNorm I : ℕ) : Γ(Spec (.of ℂ), ⊤))) hideal
  let u₁0 := (isUnit_natCast_specComplex (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞₁)).unit
  let u₂0 := (isUnit_natCast_specComplex (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞₂)).unit
  let u₁₂0 := (isUnit_natCast_specComplex (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞₁₂)).unit
  have h12 : u₁₂0 * hNβ.unit = u₁0 * u₂0 * hNα.unit := by
    ext; simpa [u₁0, u₂0, u₁₂0, IsUnit.unit_spec] using hnorm
  let vu : Γ(Spec (.of ℂ), ⊤)ˣ := u₁₂ * hNβ.unit⁻¹
  have hvL : (vu : Γ(Spec (.of ℂ), ⊤)) * ((Ideal.absNorm (Ideal.span {β}) : ℕ) : Γ(Spec (.of ℂ), ⊤)) =
      (u₁₂ : Γ(Spec (.of ℂ), ⊤)) := by
    have : vu * hNβ.unit = u₁₂ := by dsimp only [vu]; rw [mul_assoc, inv_mul_cancel, mul_one]
    simpa [IsUnit.unit_spec] using congrArg Units.val this
  have hvR : (vu : Γ(Spec (.of ℂ), ⊤)) * ((Ideal.absNorm (Ideal.span {α}) : ℕ) : Γ(Spec (.of ℂ), ⊤)) =
      ((u₁ * u₂ : Γ(Spec (.of ℂ), ⊤)ˣ) : Γ(Spec (.of ℂ), ⊤)) := by
    have : vu * hNα.unit = u₁ * u₂ := by
      have hvu : vu = (u₁₂0 * hNβ.unit)⁻¹ := by dsimp only [vu, u₁₂, u₁₂0]; rw [mul_inv_rev, mul_comm]
      rw [hvu, h12, mul_inv_rev, mul_inv_rev, mul_comm hNα.unit⁻¹, mul_assoc, inv_mul_cancel,
        mul_one, mul_comm]
    simpa [IsUnit.unit_spec] using congrArg Units.val this
  have h0v := congrArg (· ≫ (globalHodgeLine (Spec (.of ℂ)) A₁ g).obj.globalSectionsSmul
    (vu : Γ(Spec (.of ℂ), ⊤))) h0
  rw [Category.assoc, Category.assoc, ← Scheme.Modules.globalSectionsSmul_mul,
    ← Scheme.Modules.globalSectionsSmul_mul, hvL, hvR] at h0v
  exact h0v

end MoebiusCocycleMul

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
