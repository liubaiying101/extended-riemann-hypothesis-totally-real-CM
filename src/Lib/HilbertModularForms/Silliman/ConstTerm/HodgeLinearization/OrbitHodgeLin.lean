module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitHodgeLinOne
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.AuxSetup
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitHodgeLinTwisted
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.PrincipalCocycle
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma

/-!
# Unconditional `SheafLinearization` Assembly and Cocycle Verification

Proves `orbitBetaIso_mul` on all of `W` via `invertibleHom_ext_of_genericComplexPt`,
`orbitElement_twisted_exp_spec`, and `moebius_hodge_mul_spec`, and constructs
`mkOrbitHodgeLinearization D : SheafLinearization σW D.ω₀.obj`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField Over TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.Variety
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly

section OrbitHodgeLinearization

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p0 : ℕ} {e : F} {c : NarrowClassGroup F}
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

/-- Transported version of `orbitBetaIso_pullback_eval` along `hη' : η' = η₂ ≫ D.pK`. -/
lemma orbitBetaIso_pullback_eval_of_eq
    (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) (h : G)
    (η₂ : Spec (.of ℂ) ⟶ Spec (.of K)) {η' : Spec (.of ℂ) ⟶ W}
    (hη' : η' = η₂ ≫ D.pK) :
    let f_h := (σW h⁻¹).asIso.hom
    let e_η' : (D.Q h).quotient.baseChange η' ≅ (D.A_h h).baseChange η' :=
      eqToIso (congrArg (D.Q h).quotient.baseChange hη') ≪≫
        (abelianBaseChangeCompIso (D.Q h).quotient D.pK η₂).symm ≪≫
        (AbelianScheme.baseChangeFunctor η₂).mapIso (orbitElemK D h) ≪≫
        abelianBaseChangeCompIso (D.A_h h) D.pK η₂ ≪≫
        (eqToIso (congrArg (D.A_h h).baseChange hη')).symm
    let ψ_ℂ : D.A₀.baseChange η' ⟶ D.A₀.baseChange (η' ≫ f_h) :=
      BoundaryFrame.baseChangeMap η' (D.Q h).π ≫ e_η'.hom ≫
        (abelianBaseChangeCompIso D.A₀ f_h η').hom
    have := smooth_baseChange D.A₀ D.g η'
    have := smooth_baseChange D.A₀ D.g (η' ≫ f_h)
    have : Etale (AbelianScheme.toOverHom ψ_ℂ).left :=
      @etale_toOverHom_comp _ _ _ _ _ _ (etale_baseChangeMap η' (D.Q h).π)
        (@etale_toOverHom_comp _ _ _ _ _ _ (isIso_toOverHom_of_isIso e_η'.hom)
          (isIso_toOverHom_of_isIso (abelianBaseChangeCompIso D.A₀ f_h η').hom))
    let u_ℂ := (isUnit_natCast_specComplex (Ideal.absNorm_eq_zero_iff.not.mpr (D.h𝔞_ne h))).unit⁻¹
    (InvertibleSheaf.pullbackComp η' f_h).inv.app D.ω₀ ≫
        (InvertibleSheaf.pullback η').map (orbitBetaIso D h).hom ≫
        (globalHodgeLineBaseChangeIso η' D.A₀ D.g).hom =
      (globalHodgeLineBaseChangeIso (η' ≫ f_h) D.A₀ D.g).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g ψ_ℂ).hom ≫
        (globalSectionsSmulIso (globalHodgeLine (Spec (.of ℂ)) (D.A₀.baseChange η') D.g) u_ℂ).hom := by
  subst hη'; intro f_h e_η' ψ_ℂ _ _ _ u_ℂ
  let e0 := (abelianBaseChangeCompIso (D.Q h).quotient D.pK η₂).symm ≪≫
    (AbelianScheme.baseChangeFunctor η₂).mapIso (orbitElemK D h) ≪≫
    abelianBaseChangeCompIso (D.A_h h) D.pK η₂
  have he : e_η'.hom = e0.hom :=
    (Category.id_comp _).trans
      (congrArg ((abelianBaseChangeCompIso (D.Q h).quotient D.pK η₂).symm.hom ≫ ·)
        (congrArg (BoundaryFrame.baseChangeMap η₂ (orbitElemK D h).hom ≫ ·) (Category.comp_id _)))
  have hψ : ψ_ℂ = BoundaryFrame.baseChangeMap (η₂ ≫ D.pK) (D.Q h).π ≫ e0.hom ≫
      (abelianBaseChangeCompIso D.A₀ f_h (η₂ ≫ D.pK)).hom :=
    congrArg (BoundaryFrame.baseChangeMap _ _ ≫ ·) (congrArg (· ≫ _) he)
  have : Etale (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap (η₂ ≫ D.pK) (D.Q h).π ≫ e0.hom ≫
      (abelianBaseChangeCompIso D.A₀ f_h (η₂ ≫ D.pK)).hom)).left :=
    @etale_toOverHom_comp _ _ _ _ _ _ (etale_baseChangeMap (η₂ ≫ D.pK) (D.Q h).π)
      (@etale_toOverHom_comp _ _ _ _ _ _ (isIso_toOverHom_of_isIso e0.hom)
        (isIso_toOverHom_of_isIso (abelianBaseChangeCompIso D.A₀ f_h (η₂ ≫ D.pK)).hom))
  rw [hodgeIso_of_etaleIsog_congr _ D.g hψ]
  exact orbitBetaIso_pullback_eval D h η₂

/-- Transported version of `orbitElement_twisted_exp_spec` along `hη' : η' = η₂ ≫ D.pK`. -/
lemma orbitElement_twisted_exp_spec_of_eq
    (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) (h : G)
    (η₂ : Spec (.of ℂ) ⟶ Spec (.of K)) {η' : Spec (.of ℂ) ⟶ W}
    (hη' : η' = η₂ ≫ D.pK)
    {τ₂ : HilbertHalfSpace F} (h21 : η' ≫ u₀ = X.ηU τ₂)
    (h22 : (η' ≫ (σW h⁻¹).asIso.hom) ≫ u₀ = X.ηU (D.γ h • τ₂)) :
    let f_h := (σW h⁻¹).asIso.hom
    let e_η' : (D.Q h).quotient.baseChange η' ≅ (D.A_h h).baseChange η' :=
      eqToIso (congrArg (D.Q h).quotient.baseChange hη') ≪≫
        (abelianBaseChangeCompIso (D.Q h).quotient D.pK η₂).symm ≪≫
        (AbelianScheme.baseChangeFunctor η₂).mapIso (orbitElemK D h) ≪≫
        abelianBaseChangeCompIso (D.A_h h) D.pK η₂ ≪≫
        (eqToIso (congrArg (D.A_h h).baseChange hη')).symm
    let ψ_ℂ : D.A₀.baseChange η' ⟶ D.A₀.baseChange (η' ≫ f_h) :=
      BoundaryFrame.baseChangeMap η' (D.Q h).π ≫ e_η'.hom ≫
        (abelianBaseChangeCompIso D.A₀ f_h η').hom
    let eA₀' := abelianBaseChangeCompIso (rmAbelianScheme X) u₀ η' ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange h21)
    let eA_h' := abelianBaseChangeCompIso (rmAbelianScheme X) u₀ (η' ≫ f_h) ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange h22)
    ∀ z : RMComplexSpace F,
      (X.u τ₂).expMap z ≫ AbelianScheme.toOverHom (eA₀'.inv ≫ ψ_ℂ ≫ eA_h'.hom) =
        (X.u (D.γ h • τ₂)).expMap (rmMoebiusMap 1 (D.γ h) τ₂ z) := by
  subst hη'; intro f_h e_η' ψ_ℂ eA₀' eA_h' z
  let e0 := (abelianBaseChangeCompIso (D.Q h).quotient D.pK η₂).symm ≪≫
    (AbelianScheme.baseChangeFunctor η₂).mapIso (orbitElemK D h) ≪≫
    abelianBaseChangeCompIso (D.A_h h) D.pK η₂
  have he : e_η'.hom = e0.hom :=
    (Category.id_comp _).trans
      (congrArg ((abelianBaseChangeCompIso (D.Q h).quotient D.pK η₂).symm.hom ≫ ·)
        (congrArg (BoundaryFrame.baseChangeMap η₂ (orbitElemK D h).hom ≫ ·) (Category.comp_id _)))
  have hψ : eA₀'.inv ≫ ψ_ℂ ≫ eA_h'.hom =
      eA₀'.inv ≫ BoundaryFrame.baseChangeMap (η₂ ≫ D.pK) (D.Q h).π ≫ e0.hom ≫
        (abelianBaseChangeCompIso D.A₀ f_h (η₂ ≫ D.pK) ≪≫ eA_h').hom := by
    dsimp only [ψ_ℂ, Iso.trans_hom]
    rw [he]
    exact congrArg (eA₀'.inv ≫ ·) ((Category.assoc ..).trans
      (congrArg (BoundaryFrame.baseChangeMap (η₂ ≫ D.pK) (D.Q h).π ≫ ·) (Category.assoc ..)))
  rw [hψ]
  exact D.orbitElement_twisted_exp_spec h (orbitElemK D h)
    (D.exists_orbitElementHodgeExtension h).choose_spec.choose_spec.1 η₂ h21 h22 z

/-- Multiplication coherence for `orbitBetaIso D` on all of `W`, reduced to `Spec (.of ℂ)` via
`invertibleHom_ext_of_genericComplexPt`, `orbitElement_twisted_exp_spec`, and
`moebius_hodge_mul_spec`. -/
theorem orbitBetaIso_mul (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec)
    (h₁ h₂ : G) :
    (orbitBetaIso D (h₁ * h₂)).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj D.ω₀) (aut_inv_mul_hom σW h₁ h₂)) ≫
        (InvertibleSheaf.pullbackComp (σW h₁⁻¹).asIso.hom (σW h₂⁻¹).asIso.hom).inv.app D.ω₀ ≫
        (InvertibleSheaf.pullback (σW h₁⁻¹).asIso.hom).map (orbitBetaIso D h₂).hom ≫
        (orbitBetaIso D h₁).hom := by
  let f₁ : W ⟶ W := (σW h₁⁻¹).asIso.hom
  let f₂ : W ⟶ W := (σW h₂⁻¹).asIso.hom
  let f₁₂ : W ⟶ W := (σW (h₁ * h₂)⁻¹).asIso.hom
  have hf : f₁₂ = f₁ ≫ f₂ := aut_inv_mul_hom σW h₁ h₂
  have hηf : D.η_W ≫ f₁₂ = (D.η_W ≫ f₁) ≫ f₂ := by rw [hf, Category.assoc]
  obtain ⟨η₂, hη₂⟩ := exists_twistedGenericPt_of_aut eSpec (σW h₁⁻¹).asIso
  have hη₁_eq : D.η_W ≫ f₁ = η₂ ≫ D.pK := hη₂.symm
  refine invertibleHom_ext_of_genericComplexPt eSpec ?_
  refine (cancel_epi ((InvertibleSheaf.pullbackComp D.η_W f₁₂).inv.app D.ω₀)).mp ?_
  refine (cancel_mono ((globalHodgeLineBaseChangeIso D.η_W D.A₀ D.g).hom)).mp ?_
  simp only [Category.assoc]
  have hL12 := orbitBetaIso_pullback_eval D (h₁ * h₂) (specAlgMap K ℂ)
  rw [show (InvertibleSheaf.pullbackComp D.η_W f₁₂).inv.app D.ω₀ ≫
      (InvertibleSheaf.pullback (genericComplexPt eSpec)).map (orbitBetaIso D (h₁ * h₂)).hom ≫
      (globalHodgeLineBaseChangeIso D.η_W D.A₀ D.g).hom = _ from hL12]
  have := smooth_baseChange D.A₀ D.g D.η_W
  have := smooth_baseChange D.A₀ D.g (D.η_W ≫ f₁)
  have := smooth_baseChange D.A₀ D.g ((D.η_W ≫ f₁) ≫ f₂)
  have := smooth_baseChange D.A₀ D.g (D.η_W ≫ f₁₂)
  let e_η₁ := (abelianBaseChangeCompIso (D.Q h₁).quotient D.pK (specAlgMap K ℂ)).symm ≪≫
    (AbelianScheme.baseChangeFunctor (specAlgMap K ℂ)).mapIso (orbitElemK D h₁) ≪≫
    abelianBaseChangeCompIso (D.A_h h₁) D.pK (specAlgMap K ℂ)
  let ψ₁ : D.A₀.baseChange D.η_W ⟶ D.A₀.baseChange (D.η_W ≫ f₁) :=
    BoundaryFrame.baseChangeMap D.η_W (D.Q h₁).π ≫ e_η₁.hom ≫ (abelianBaseChangeCompIso D.A₀ f₁ D.η_W).hom
  have : Etale (AbelianScheme.toOverHom ψ₁).left :=
    @etale_toOverHom_comp _ _ _ _ _ _ (etale_baseChangeMap D.η_W (D.Q h₁).π)
      (@etale_toOverHom_comp _ _ _ _ _ _ (isIso_toOverHom_of_isIso e_η₁.hom)
        (isIso_toOverHom_of_isIso (abelianBaseChangeCompIso D.A₀ f₁ D.η_W).hom))
  have hR_pre : ∀ {f₁₂' : W ⟶ W} (hf' : f₁₂' = f₁ ≫ f₂) (hηf' : D.η_W ≫ f₁₂' = (D.η_W ≫ f₁) ≫ f₂),
      (InvertibleSheaf.pullbackComp D.η_W f₁₂').inv.app D.ω₀ ≫
        (InvertibleSheaf.pullback D.η_W).map
          (eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj D.ω₀) hf') ≫
            (InvertibleSheaf.pullbackComp f₁ f₂).inv.app D.ω₀) =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj D.ω₀) hηf') ≫
        (InvertibleSheaf.pullbackComp (D.η_W ≫ f₁) f₂).inv.app D.ω₀ ≫
        (InvertibleSheaf.pullbackComp D.η_W f₁).inv.app ((InvertibleSheaf.pullback f₂).obj D.ω₀) := by
    intro _ hf' _; subst hf'; rw [eqToHom_refl, Category.id_comp, invertiblePullback_assoc_inv]
  have hnat₂ := ((InvertibleSheaf.pullbackComp D.η_W f₁).inv).naturality (orbitBetaIso D h₂).hom
  dsimp only [Functor.comp_map] at hnat₂
  let u₁ := (isUnit_natCast_specComplex (Ideal.absNorm_eq_zero_iff.not.mpr (D.h𝔞_ne h₁))).unit⁻¹
  have hR1 : (InvertibleSheaf.pullbackComp D.η_W f₁₂).inv.app D.ω₀ ≫
        (InvertibleSheaf.pullback D.η_W).map
          (eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj D.ω₀) hf) ≫
            (InvertibleSheaf.pullbackComp f₁ f₂).inv.app D.ω₀ ≫
            (InvertibleSheaf.pullback f₁).map (orbitBetaIso D h₂).hom ≫
            (orbitBetaIso D h₁).hom) ≫
        (globalHodgeLineBaseChangeIso D.η_W D.A₀ D.g).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj D.ω₀) hηf) ≫
        ((InvertibleSheaf.pullbackComp (D.η_W ≫ f₁) f₂).inv.app D.ω₀ ≫
          (InvertibleSheaf.pullback (D.η_W ≫ f₁)).map (orbitBetaIso D h₂).hom ≫
          (globalHodgeLineBaseChangeIso (D.η_W ≫ f₁) D.A₀ D.g).hom) ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g ψ₁).hom ≫
        (globalSectionsSmulIso (globalHodgeLine (Spec (.of ℂ)) (D.A₀.baseChange D.η_W) D.g) u₁).hom := by
    rw [← Category.assoc (eqToHom _), Functor.map_comp, Category.assoc, reassoc_of% (hR_pre hf hηf)]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% hnat₂.symm]
    have hL1 : (InvertibleSheaf.pullbackComp D.η_W f₁).inv.app D.ω₀ ≫
        (InvertibleSheaf.pullback D.η_W).map (orbitBetaIso D h₁).hom ≫
        (globalHodgeLineBaseChangeIso D.η_W D.A₀ D.g).hom =
      (globalHodgeLineBaseChangeIso (D.η_W ≫ f₁) D.A₀ D.g).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g ψ₁).hom ≫
        (globalSectionsSmulIso (globalHodgeLine (Spec (.of ℂ)) (D.A₀.baseChange D.η_W) D.g) u₁).hom :=
      orbitBetaIso_pullback_eval D h₁ (specAlgMap K ℂ)
    rw [hL1]
  rw [hR1, orbitBetaIso_pullback_eval_of_eq D h₂ η₂ hη₁_eq]
  simp only [Category.assoc]
  rw [reassoc_of% (globalHodgeLineBaseChangeIso_eqToHom hηf D.A₀ D.g)]
  refine congrArg ((globalHodgeLineBaseChangeIso (D.η_W ≫ f₁₂) D.A₀ D.g).hom ≫ ·) ?_
  let e_mul : D.A₀.baseChange (D.η_W ≫ f₁₂) ≅ D.A₀.baseChange ((D.η_W ≫ f₁) ≫ f₂) :=
    eqToIso (congrArg D.A₀.baseChange hηf)
  let e_η₂ := eqToIso (congrArg (D.Q h₂).quotient.baseChange hη₁_eq) ≪≫
    (abelianBaseChangeCompIso (D.Q h₂).quotient D.pK η₂).symm ≪≫
    (AbelianScheme.baseChangeFunctor η₂).mapIso (orbitElemK D h₂) ≪≫
    abelianBaseChangeCompIso (D.A_h h₂) D.pK η₂ ≪≫
    (eqToIso (congrArg (D.A_h h₂).baseChange hη₁_eq)).symm
  let e_η₁₂ := (abelianBaseChangeCompIso (D.Q (h₁ * h₂)).quotient D.pK (specAlgMap K ℂ)).symm ≪≫
    (AbelianScheme.baseChangeFunctor (specAlgMap K ℂ)).mapIso (orbitElemK D (h₁ * h₂)) ≪≫
    abelianBaseChangeCompIso (D.A_h (h₁ * h₂)) D.pK (specAlgMap K ℂ)
  let ψ₂ : D.A₀.baseChange (D.η_W ≫ f₁) ⟶ D.A₀.baseChange ((D.η_W ≫ f₁) ≫ f₂) :=
    BoundaryFrame.baseChangeMap (D.η_W ≫ f₁) (D.Q h₂).π ≫ e_η₂.hom ≫
      (abelianBaseChangeCompIso D.A₀ f₂ (D.η_W ≫ f₁)).hom
  let ψ₁₂ : D.A₀.baseChange D.η_W ⟶ D.A₀.baseChange (D.η_W ≫ f₁₂) :=
    BoundaryFrame.baseChangeMap D.η_W (D.Q (h₁ * h₂)).π ≫ e_η₁₂.hom ≫
      (abelianBaseChangeCompIso D.A₀ f₁₂ D.η_W).hom
  have : Etale (AbelianScheme.toOverHom ψ₂).left :=
    @etale_toOverHom_comp _ _ _ _ _ _ (etale_baseChangeMap (D.η_W ≫ f₁) (D.Q h₂).π)
      (@etale_toOverHom_comp _ _ _ _ _ _ (isIso_toOverHom_of_isIso e_η₂.hom)
        (isIso_toOverHom_of_isIso (abelianBaseChangeCompIso D.A₀ f₂ (D.η_W ≫ f₁)).hom))
  have : Etale (AbelianScheme.toOverHom ψ₁₂).left :=
    @etale_toOverHom_comp _ _ _ _ _ _ (etale_baseChangeMap D.η_W (D.Q (h₁ * h₂)).π)
      (@etale_toOverHom_comp _ _ _ _ _ _ (isIso_toOverHom_of_isIso e_η₁₂.hom)
        (isIso_toOverHom_of_isIso (abelianBaseChangeCompIso D.A₀ f₁₂ D.η_W).hom))
  have : Etale (AbelianScheme.toOverHom e_mul.inv).left := isIso_toOverHom_of_isIso e_mul.inv
  let eA₀ := abelianBaseChangeCompIso (rmAbelianScheme X) u₀ D.η_W ≪≫
    eqToIso (congrArg (rmAbelianScheme X).baseChange D.hη₀)
  let eA₁ := abelianBaseChangeCompIso (rmAbelianScheme X) u₀ (D.η_W ≫ f₁) ≪≫
    eqToIso (congrArg (rmAbelianScheme X).baseChange (D.hη_act h₁))
  let eA₂ := abelianBaseChangeCompIso (rmAbelianScheme X) u₀ ((D.η_W ≫ f₁) ≫ f₂) ≪≫
    eqToIso (congrArg (rmAbelianScheme X).baseChange (D.hη_act_mul h₁ h₂))
  let eA₁₂ := abelianBaseChangeCompIso (rmAbelianScheme X) u₀ (D.η_W ≫ f₁₂) ≪≫
    eqToIso (congrArg (rmAbelianScheme X).baseChange (D.hη_act (h₁ * h₂)))
  let e₁₂_rm := eqToIso (congrArg (rmAbelianScheme X).baseChange (D.hη_mul h₁ h₂))
  have he_sq : e_mul.hom ≫ eA₂.hom = eA₁₂.hom ≫ e₁₂_rm.hom :=
    baseChangeComp_eqToIso_sq (rmAbelianScheme X) u₀ hηf (D.hη_mul h₁ h₂)
      (D.hη_act (h₁ * h₂)) (D.hη_act_mul h₁ h₂)
  let φ₁ := eA₀.inv ≫ ψ₁ ≫ eA₁.hom
  let φ₂ := eA₁.inv ≫ ψ₂ ≫ eA₂.hom
  let φ₁₂ := eA₀.inv ≫ ψ₁₂ ≫ eA₁₂.hom
  have : SmoothOfRelativeDimension D.g (rmAbelianScheme X).toOver.hom := X.relDim
  have := smooth_baseChange (rmAbelianScheme X) D.g (X.ηU D.τ₁)
  have := smooth_baseChange (rmAbelianScheme X) D.g (X.ηU (D.γ h₁ • D.τ₁))
  have := smooth_baseChange (rmAbelianScheme X) D.g (X.ηU (D.γ h₂ • (D.γ h₁ • D.τ₁)))
  have := smooth_baseChange (rmAbelianScheme X) D.g (X.ηU (D.γ (h₁ * h₂) • D.τ₁))
  have : Etale (AbelianScheme.toOverHom eA₀.inv).left := isIso_toOverHom_of_isIso eA₀.inv
  have : Etale (AbelianScheme.toOverHom eA₁.hom).left := isIso_toOverHom_of_isIso eA₁.hom
  have : Etale (AbelianScheme.toOverHom eA₁.inv).left := isIso_toOverHom_of_isIso eA₁.inv
  have : Etale (AbelianScheme.toOverHom eA₂.hom).left := isIso_toOverHom_of_isIso eA₂.hom
  have : Etale (AbelianScheme.toOverHom eA₁₂.hom).left := isIso_toOverHom_of_isIso eA₁₂.hom
  have : Etale (AbelianScheme.toOverHom e₁₂_rm.hom).left := isIso_toOverHom_of_isIso e₁₂_rm.hom
  have : Etale (AbelianScheme.toOverHom φ₁).left :=
    @etale_toOverHom_comp _ _ _ _ _ _ (isIso_toOverHom_of_isIso eA₀.inv)
      (@etale_toOverHom_comp _ _ _ _ _ _ ‹Etale (AbelianScheme.toOverHom ψ₁).left› (isIso_toOverHom_of_isIso eA₁.hom))
  have : Etale (AbelianScheme.toOverHom φ₂).left :=
    @etale_toOverHom_comp _ _ _ _ _ _ (isIso_toOverHom_of_isIso eA₁.inv)
      (@etale_toOverHom_comp _ _ _ _ _ _ ‹Etale (AbelianScheme.toOverHom ψ₂).left› (isIso_toOverHom_of_isIso eA₂.hom))
  have : Etale (AbelianScheme.toOverHom φ₁₂).left :=
    @etale_toOverHom_comp _ _ _ _ _ _ (isIso_toOverHom_of_isIso eA₀.inv)
      (@etale_toOverHom_comp _ _ _ _ _ _ ‹Etale (AbelianScheme.toOverHom ψ₁₂).left› (isIso_toOverHom_of_isIso eA₁₂.hom))
  have hφ₁_exp : ∀ z, (X.u D.τ₁).expMap z ≫ AbelianScheme.toOverHom φ₁ =
      (X.u (D.γ h₁ • D.τ₁)).expMap (rmMoebiusMap 1 (D.γ h₁) D.τ₁ z) := fun z ↦ by
    have hψ : φ₁ = eA₀.inv ≫ BoundaryFrame.baseChangeMap D.η_W (D.Q h₁).π ≫ e_η₁.hom ≫
        (abelianBaseChangeCompIso D.A₀ f₁ D.η_W ≪≫ eA₁).hom :=
      congrArg (eA₀.inv ≫ ·) ((Category.assoc ..).trans
        (congrArg (BoundaryFrame.baseChangeMap D.η_W (D.Q h₁).π ≫ ·) (Category.assoc ..)))
    rw [hψ]; exact (D.exists_orbitElementHodgeExtension h₁).choose_spec.choose_spec.1 z
  have hφ₂_exp : ∀ z, (X.u (D.γ h₁ • D.τ₁)).expMap z ≫ AbelianScheme.toOverHom φ₂ =
      (X.u (D.γ h₂ • (D.γ h₁ • D.τ₁))).expMap (rmMoebiusMap 1 (D.γ h₂) (D.γ h₁ • D.τ₁) z) :=
    orbitElement_twisted_exp_spec_of_eq D h₂ η₂ hη₁_eq (D.hη_act h₁) (D.hη_act_mul h₁ h₂)
  have hφ₁₂_exp : ∀ z, (X.u D.τ₁).expMap z ≫ AbelianScheme.toOverHom φ₁₂ =
      (X.u (D.γ (h₁ * h₂) • D.τ₁)).expMap (rmMoebiusMap 1 (D.γ (h₁ * h₂)) D.τ₁ z) := fun z ↦ by
    have hψ : φ₁₂ = eA₀.inv ≫ BoundaryFrame.baseChangeMap D.η_W (D.Q (h₁ * h₂)).π ≫ e_η₁₂.hom ≫
        (abelianBaseChangeCompIso D.A₀ f₁₂ D.η_W ≪≫ eA₁₂).hom :=
      congrArg (eA₀.inv ≫ ·) ((Category.assoc ..).trans
        (congrArg (BoundaryFrame.baseChangeMap D.η_W (D.Q (h₁ * h₂)).π ≫ ·) (Category.assoc ..)))
    rw [hψ]; exact (D.exists_orbitElementHodgeExtension (h₁ * h₂)).choose_spec.choose_spec.1 z
  obtain ⟨α, β, hα, hβ, hideal, γ_c, hγc, hγ₁₂_eq⟩ := D.h_mul_decomp h₁ h₂
  have hmul_rm := moebius_hodge_mul_spec P he hn hr hr3 hpad i 𝔫 hT X
    (D.hγ_plus h₁) (D.hγ_plus h₂) (D.h𝔞_ne h₁) (D.h𝔞_ne h₂) (D.h𝔞_ne (h₁ * h₂))
    hα hβ hideal hγc hγ₁₂_eq (D.hη_mul h₁ h₂) φ₁ φ₂ φ₁₂ hφ₁_exp hφ₂_exp hφ₁₂_exp
  let u₂ := (isUnit_natCast_specComplex (Ideal.absNorm_eq_zero_iff.not.mpr (D.h𝔞_ne h₂))).unit⁻¹
  let u₁₂ := (isUnit_natCast_specComplex (Ideal.absNorm_eq_zero_iff.not.mpr (D.h𝔞_ne (h₁ * h₂)))).unit⁻¹
  have : Etale (AbelianScheme.toOverHom (φ₁₂ ≫ e₁₂_rm.hom)).left := etale_toOverHom_comp φ₁₂ e₁₂_rm.hom
  have : Etale (AbelianScheme.toOverHom (φ₁ ≫ φ₂)).left := etale_toOverHom_comp φ₁ φ₂
  have hmul_iso : (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g (φ₁₂ ≫ e₁₂_rm.hom)).hom ≫
        (globalSectionsSmulIso _ u₁₂).hom =
      (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g (φ₁ ≫ φ₂)).hom ≫
        (globalSectionsSmulIso _ (u₁ * u₂)).hom := by
    apply ObjectProperty.hom_ext; exact hmul_rm
  -- Compare `φ₁ ≫ φ₂` with `eA₀.inv ≫ (ψ₁ ≫ ψ₂ ≫ e_mul.inv) ≫ (eA₁₂ ≪≫ e₁₂_rm).hom`
  let ψ_rhs : D.A₀.baseChange D.η_W ⟶ D.A₀.baseChange (D.η_W ≫ f₁₂) := ψ₁ ≫ ψ₂ ≫ e_mul.inv
  have : Etale (AbelianScheme.toOverHom (ψ₂ ≫ e_mul.inv)).left := etale_toOverHom_comp ψ₂ e_mul.inv
  have : Etale (AbelianScheme.toOverHom ψ_rhs).left := etale_toOverHom_comp ψ₁ (ψ₂ ≫ e_mul.inv)
  have hcomp_rhs : (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g e_mul.inv).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g ψ₂).hom ≫ (globalSectionsSmulIso _ u₂).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g ψ₁).hom ≫ (globalSectionsSmulIso _ u₁).hom =
      (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g ψ_rhs).hom ≫ (globalSectionsSmulIso _ (u₁ * u₂)).hom := by
    rw [reassoc_of% (globalSectionsSmulIso_natural (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g ψ₁).hom u₂),
      globalSectionsSmulIso_mul, mul_comm u₂ u₁]
    have hc1 := congrArg Iso.hom (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) D.g ψ₁ (ψ₂ ≫ e_mul.inv))
    have hc2 := congrArg Iso.hom (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) D.g ψ₂ e_mul.inv)
    dsimp only [Iso.trans_hom] at hc1 hc2
    dsimp only [ψ_rhs]; rw [hc1, hc2]; simp only [Category.assoc]
  change (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g ψ₁₂).hom ≫ (globalSectionsSmulIso _ u₁₂).hom =
    (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g e_mul.inv).hom ≫
      (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g ψ₂).hom ≫ (globalSectionsSmulIso _ u₂).hom ≫
      (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g ψ₁).hom ≫ (globalSectionsSmulIso _ u₁).hom
  rw [hcomp_rhs]
  let eTop := eA₁₂ ≪≫ e₁₂_rm
  have hφ₁₂_top : φ₁₂ ≫ e₁₂_rm.hom = eA₀.inv ≫ ψ₁₂ ≫ eTop.hom := by simp [φ₁₂, eTop, Category.assoc]
  have hφ_rhs_top : φ₁ ≫ φ₂ = eA₀.inv ≫ ψ_rhs ≫ eTop.hom := by
    have hinv_sq : e_mul.inv ≫ eTop.hom = eA₂.hom := by rw [Iso.inv_comp_eq]; exact he_sq.symm
    simp only [φ₁, φ₂, ψ_rhs, Category.assoc, Iso.hom_inv_id_assoc, hinv_sq]
  have hconjL := hodgeIso_conj_eq D.g eA₀ eTop ψ₁₂
  have hconjR := hodgeIso_conj_eq D.g eA₀ eTop ψ_rhs
  have : Etale (AbelianScheme.toOverHom eTop.hom).left := isIso_toOverHom_of_isIso eTop.hom
  have : Etale (AbelianScheme.toOverHom (eA₀.inv ≫ ψ₁₂ ≫ eTop.hom)).left :=
    @etale_toOverHom_comp _ _ _ _ _ _ (isIso_toOverHom_of_isIso eA₀.inv)
      (@etale_toOverHom_comp _ _ _ _ _ _ ‹Etale (AbelianScheme.toOverHom ψ₁₂).left› (isIso_toOverHom_of_isIso eTop.hom))
  have : Etale (AbelianScheme.toOverHom (eA₀.inv ≫ ψ_rhs ≫ eTop.hom)).left :=
    @etale_toOverHom_comp _ _ _ _ _ _ (isIso_toOverHom_of_isIso eA₀.inv)
      (@etale_toOverHom_comp _ _ _ _ _ _ ‹Etale (AbelianScheme.toOverHom ψ_rhs).left› (isIso_toOverHom_of_isIso eTop.hom))
  rw [hconjL, hconjR]; simp only [Category.assoc]
  rw [← globalSectionsSmulIso_natural (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g eA₀.inv).inv u₁₂,
    ← globalSectionsSmulIso_natural (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g eA₀.inv).inv (u₁ * u₂),
    ← Category.assoc _ (globalSectionsSmulIso _ u₁₂).hom,
    ← Category.assoc _ (globalSectionsSmulIso _ (u₁ * u₂)).hom,
    ← hodgeIso_of_etaleIsog_congr _ D.g hφ₁₂_top, ← hodgeIso_of_etaleIsog_congr _ D.g hφ_rhs_top,
    hmul_iso]

/-- **Unconditional `SheafLinearization σW D.ω₀.obj`** on `globalHodgeLine W A₀ g` for ANY
`OrbitHodgeLinInput` (all primes `p` including `p = 2`, all totally real `F` with `2 ≤ [F : ℚ]`). -/
def mkOrbitHodgeLinearization (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) :
    SheafLinearization σW D.ω₀.obj where
  β h := eqToHom (InvertibleSheaf.pullback_obj_obj (σW h⁻¹).asIso.hom D.ω₀).symm ≫ (orbitBetaIso D h).hom.hom
  hβ_one := by
    have heq_obj : ∀ {L₁ L₂ : InvertibleSheaf W} (p : L₁ = L₂), (eqToHom p).hom = eqToHom (congrArg (·.obj) p) := by rintro _ _ rfl; rfl
    have hcongr : ∀ {f g : W ⟶ W} (p : f = g), (Scheme.Modules.pullbackCongr p).hom.app D.ω₀.obj =
        eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj D.ω₀.obj) p) := by rintro _ _ rfl; rfl
    have h1 := congrArg (·.hom) (orbitBetaIso_one D)
    simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackId_hom_app_hom, heq_obj] at h1
    rw [h1, hcongr, eqToHom_trans_assoc, eqToHom_trans_assoc]
  hβ_mul h₁ h₂ := by
    have heq_obj : ∀ {L₁ L₂ : InvertibleSheaf W} (p : L₁ = L₂), (eqToHom p).hom = eqToHom (congrArg (·.obj) p) := by rintro _ _ rfl; rfl
    have hcongr : ∀ {f g : W ⟶ W} (p : f = g), (Scheme.Modules.pullbackCongr p).hom.app D.ω₀.obj =
        eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj D.ω₀.obj) p) := by rintro _ _ rfl; rfl
    have hm := congrArg (·.hom) (orbitBetaIso_mul D h₁ h₂)
    simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_inv_app_hom,
      InvertibleSheaf.pullback_map, heq_obj, Category.assoc] at hm
    rw [hm, hcongr, Functor.map_comp]; simp only [Category.assoc, eqToHom_map, eqToHom_trans_assoc]

/-- Every structure morphism `(mkOrbitHodgeLinearization D).β h` is an isomorphism. -/
instance isIso_mkOrbitHodgeLinearization_β
    (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) (h : G) :
    IsIso ((mkOrbitHodgeLinearization D).β h) := by
  dsimp only [mkOrbitHodgeLinearization]
  have : IsIso (orbitBetaIso D h).hom.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).mapIso (orbitBetaIso D h)).hom)
  infer_instance

/-- `LineBundleClass.mk D.ω₀` is strictly `G`-invariant under `σW`. -/
theorem lineBundleClass_invariant_mkOrbitHodgeLinearization
    (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) (h : G) :
    LineBundleClass.pullback (σW h⁻¹).asIso.hom (LineBundleClass.mk D.ω₀) = LineBundleClass.mk D.ω₀ := by
  rw [LineBundleClass.pullback_mk]
  exact LineBundleClass.mk_eq_mk_iff.mpr ⟨(ObjectProperty.ι _).mapIso (orbitBetaIso D h)⟩

/-- Any scheme `W` over `Spec (.of U.G.OGlob)` automatically has every `Ideal.absNorm (diaRep p 𝔫 d)` invertible. -/
theorem isUnit_absNorm_diaRep_over_OGlob {p : ℕ} [Fact p.Prime] (U : TrueSetup P p 𝔫)
    {W' : Scheme.{0}} (sW : W' ⟶ Spec (.of U.G.OGlob)) (d : NarrowRayClassGroup 𝔫) :
    IsUnit ((Ideal.absNorm (diaRep p 𝔫 d) : ℕ) : Γ(W', ⊤)) := by
  simpa only [map_natCast] using (isUnit_absNorm_diaRep_OGlob U d).map (((Scheme.ΓSpecIso (.of U.G.OGlob)).inv ≫ sW.appTop).hom)

end OrbitHodgeLinearization

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
