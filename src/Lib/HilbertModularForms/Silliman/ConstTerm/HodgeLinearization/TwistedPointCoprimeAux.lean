module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.MoebiusKernelLevel
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.QuotientComplexBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.SemilinearConj
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.TwistedPointBase
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AffineDescent
import Mathlib.Tactic.Lemma

/-!
# Auxiliary Helpers for Coprime Twisted-Point Uniqueness

Factors out three reusable pieces for `TwistedPointCoprime`:
1. `parallelogram_pull_fiberBundle`: parallelogram law on the pullback of `X.fiberBundle` along an
   additive complex fiber morphism.
2. `pull_picK_sides`: complex base change of both sides of the descended `K_pic` Picard identity.
3. `descend_level_section_of_moebius`: descends RM level-section compatibility from `Spec (.of ℂ)`
   to `Spec (.of K)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
  New New.LineBundle New.Variety
open scoped Matrix nonZeroDivisors NumberField

attribute [local instance] CategoryTheory.Hom.monoid

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly

section TwistedPointCoprimeAux

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P₀ p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {i : ℕ}
  [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}

/-- Pullback of `(X.fiberBundle (X.ηU τ)).picClass` along any additive complex fiber morphism
satisfies the parallelogram law. -/
lemma parallelogram_pull_fiberBundle {hr1 : 1 < r} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C) (τ : HilbertHalfSpace F)
    {Q_ℂ : AbelianScheme (Spec (.of ℂ))} [AddGrpObj Q_ℂ.toOver] [IsCommAddMonObj Q_ℂ.toOver]
    (f : Q_ℂ.toOver ⟶ X.fiber (X.ηU τ)) [New.IsAdditive f] :
    ((X.fiberBundle (X.ηU τ)).picClass.pull f.left).ParallelogramLaw := by
  have hpar : (X.fiberBundle (X.ηU τ)).picClass.ParallelogramLaw := fun _ x y ↦ by
    let hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)
    simpa [hbc.atPoint_picClass_pull, map_add, map_sub, map_zero] using
      X.parallelogram (hbc.pointEquiv x) (hbc.pointEquiv y)
  intro T x y
  have hat (z : T ⟶ Q_ℂ.toOver) :
      ((X.fiberBundle (X.ηU τ)).picClass.pull f.left).atPoint z =
        (X.fiberBundle (X.ηU τ)).picClass.atPoint (z ≫ f) := by
    simp only [Pic.atPoint, ← Pic.pull_comp, Over.comp_left]
  rw [hat (x + y), hat (x - y), hat 0, hat x, hat y, add_comp, AddGrpObj.sub_comp, AddMonObj.zero_comp]
  exact hpar (x ≫ f) (y ≫ f)

/-- Pullback of both sides of the descended `K_pic` Picard identity on `Q_𝔟.quotient` to any
complex point `η : Spec (.of ℂ) ⟶ Spec (.of K)` mapping `(p₁, p₂)` to `(τ₁, τ₂)`. -/
lemma pull_picK_sides {hr1 : 1 < r} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C)
    {K : Type} [Field K] (p₁ p₂ : Spec (.of K) ⟶ X.U_ab.toScheme)
    (η : Spec (.of ℂ) ⟶ Spec (.of K)) {τ₁ τ₂ : HilbertHalfSpace F}
    (h1 : η ≫ p₁ = X.ηU τ₁) (h2 : η ≫ p₂ = X.ηU τ₂)
    {g : ℕ} {𝔟 : Ideal (𝓞 F)} {h𝔟 : 𝔟 ≠ ⊥}
    {hN_K : IsUnit ((Ideal.absNorm 𝔟 : ℕ) : Γ(Spec (.of K), ⊤))}
    (Q_𝔟 : QuotientAbelianData g
      (idealTorsion ((rmAbelianScheme X).baseChange p₁)
        (rmActionBaseChange (rmActionOfConcreteFamily X) p₁) 𝔟 h𝔟 hN_K)
      ((rmAbelianScheme X).baseChange p₁)
      (idealTorsionι ((rmAbelianScheme X).baseChange p₁)
        (rmActionBaseChange (rmActionOfConcreteFamily X) p₁) 𝔟 h𝔟 hN_K))
    (eK : Q_𝔟.quotient ≅ (rmAbelianScheme X).baseChange p₂) (K_pic : ℕ) (a : 𝓞 F) :
    let A₁_K := (rmAbelianScheme X).baseChange p₁
    let A₂_K := (rmAbelianScheme X).baseChange p₂
    let rm₁_K := rmActionBaseChange (rmActionOfConcreteFamily X) p₁
    let f₁_K : A₁_K.toScheme ⟶ X.A_U.left := (X.toFamily p₁).left
    let f₂_K : A₂_K.toScheme ⟶ X.A_U.left := (X.toFamily p₂).left
    let N₁_K : Pic A₁_K.toScheme := (X.N_U.pull f₁_K).picClass
    let N₂_K : Pic A₂_K.toScheme := (X.N_U.pull f₂_K).picClass
    let eA₁ := abelianBaseChangeCompIso (rmAbelianScheme X) p₁ η ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange h1)
    let eA₂ := abelianBaseChangeCompIso (rmAbelianScheme X) p₂ η ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange h2)
    let e_desc : Q_𝔟.quotient.baseChange η ≅ (rmAbelianScheme X).baseChange (X.ηU τ₂) :=
      (AbelianScheme.baseChangeFunctor η).mapIso eK ≪≫ eA₂
    let m : (Q_𝔟.quotient.baseChange η).toScheme ⟶ (X.fiber (X.ηU τ₁)).left :=
      (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η (quotientDual Q_𝔟))).left ≫
        (AbelianScheme.toOverHom eA₁.hom).left
    (K_pic • N₂_K.pull (AbelianScheme.toOverHom eK.hom).left).pull
        (BoundaryFrame.bcFst Q_𝔟.quotient η) =
      K_pic • (X.fiberBundle (X.ηU τ₂)).picClass.pull (AbelianScheme.toOverHom e_desc.hom).left ∧
    ((2 • N₁_K.pull (AbelianScheme.toOverHom (rm₁_K.act (a + 1))).left -
        2 • N₁_K.pull (AbelianScheme.toOverHom (rm₁_K.act a)).left - 2 • N₁_K).pull
          (AbelianScheme.toOverHom (quotientDual Q_𝔟)).left).pull
        (BoundaryFrame.bcFst Q_𝔟.quotient η) =
      (2 • (X.fiberBundle (X.ηU τ₁)).picClass.pull ((a + 1) • 𝟙 (X.fiber (X.ηU τ₁))).left -
        2 • (X.fiberBundle (X.ηU τ₁)).picClass.pull (a • 𝟙 (X.fiber (X.ηU τ₁))).left -
        2 • (X.fiberBundle (X.ηU τ₁)).picClass).pull m := by
  intro A₁_K A₂_K rm₁_K f₁_K f₂_K N₁_K N₂_K eA₁ eA₂ e_desc m
  let eA₁L : (A₁_K.baseChange η).toScheme ⟶ (X.fiber (X.ηU τ₁)).left :=
    (AbelianScheme.toOverHom eA₁.hom).left
  let eA₂L : (A₂_K.baseChange η).toScheme ⟶ (X.fiber (X.ηU τ₂)).left :=
    (AbelianScheme.toOverHom eA₂.hom).left
  refine ⟨?_, ?_⟩
  · have hbc2 : N₂_K.pull (BoundaryFrame.bcFst A₂_K η) =
        (X.fiberBundle (X.ηU τ₂)).picClass.pull eA₂L :=
      rmConcreteFamily_fiberBundle_baseChange_picClass X p₂ η h2
    rw [map_nsmul, ← Pic.pull_comp, ← baseChangeMap_left_comp_bcFst η eK.hom, Pic.pull_comp,
      hbc2, ← Pic.pull_comp]
    congr 2
  · have hbc1 : N₁_K.pull (BoundaryFrame.bcFst A₁_K η) =
        (X.fiberBundle (X.ηU τ₁)).picClass.pull eA₁L :=
      rmConcreteFamily_fiberBundle_baseChange_picClass X p₁ η h1
    have h1_pull : (N₁_K.pull (AbelianScheme.toOverHom (quotientDual Q_𝔟)).left).pull
        (BoundaryFrame.bcFst Q_𝔟.quotient η) = (X.fiberBundle (X.ηU τ₁)).picClass.pull m := by
      rw [← Pic.pull_comp, ← baseChangeMap_left_comp_bcFst η (quotientDual Q_𝔟), Pic.pull_comp,
        hbc1, ← Pic.pull_comp]
    have hrm (d : 𝓞 F) :
        ((N₁_K.pull (AbelianScheme.toOverHom (rm₁_K.act d)).left).pull
          (AbelianScheme.toOverHom (quotientDual Q_𝔟)).left).pull (BoundaryFrame.bcFst Q_𝔟.quotient η) =
        ((X.fiberBundle (X.ηU τ₁)).picClass.pull (d • 𝟙 (X.fiber (X.ηU τ₁))).left).pull m :=
      pull_rmAct_quotientDual_picClass X p₁ η h1 Q_𝔟 d
    simp only [map_sub, map_nsmul, h1_pull, hrm]

/-- Descends level-section compatibility of a `Spec (.of K)`-isogeny `ψ : A₁_K ⟶ A₂_K` matching
`rmMoebiusMap 1 γ' τ₁` at `alg₁ : Algebra K ℂ` down to `Spec (.of K)`. -/
lemma descend_level_section_of_moebius {hr1 : 1 < r} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C)
    {K : Type} [Field K] [Algebra K ℂ]
    (p₁ p₂ : Spec (.of K) ⟶ X.U_ab.toScheme)
    {γ' : GL (Fin 2) F} (hγ' : γ' ∈ GL2Plus F)
    (hM : ∀ v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F),
      v ᵥ* (γ'⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F))
    {τ₁ : HilbertHalfSpace F}
    (h11 : specAlgMap K ℂ ≫ p₁ = X.ηU τ₁) (h12 : specAlgMap K ℂ ≫ p₂ = X.ηU (γ' • τ₁))
    (ψ : (rmAbelianScheme X).baseChange p₁ ⟶ (rmAbelianScheme X).baseChange p₂)
    (hψ_exp :
      let eA₁₁ := abelianBaseChangeCompIso (rmAbelianScheme X) p₁ (specAlgMap K ℂ) ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange h11)
      let eA₂₁ := abelianBaseChangeCompIso (rmAbelianScheme X) p₂ (specAlgMap K ℂ) ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange h12)
      ∀ z : RMComplexSpace F,
        (X.u τ₁).expMap z ≫
            AbelianScheme.toOverHom
              (eA₁₁.inv ≫ BoundaryFrame.baseChangeMap (specAlgMap K ℂ) ψ ≫ eA₂₁.hom) =
          (X.u (γ' • τ₁)).expMap (rmMoebiusMap 1 γ' τ₁ z))
    (ω : RMLevelIndex P₀ e (r ^ i * (r * r * n))) :
    rmConcreteFamilyFieldLevelSection X p₁ ω ≫ (AbelianScheme.toOverHom ψ).left =
      rmConcreteFamilyFieldLevelSection X p₂
        (rmLevelIndexMapOfMatrix P₀ e (r ^ i * (r * r * n)) (γ'⁻¹ : Matrix (Fin 2) (Fin 2) F) hM ω) := by
  let η₁ := specAlgMap K ℂ
  let A₁_K := (rmAbelianScheme X).baseChange p₁
  let A₂_K := (rmAbelianScheme X).baseChange p₂
  let eA₁₁ := abelianBaseChangeCompIso (rmAbelianScheme X) p₁ η₁ ≪≫
    eqToIso (congrArg (rmAbelianScheme X).baseChange h11)
  let eA₂₁ := abelianBaseChangeCompIso (rmAbelianScheme X) p₂ η₁ ≪≫
    eqToIso (congrArg (rmAbelianScheme X).baseChange h12)
  refine schemeHom_ext_of_baseChange (L := ℂ)
    (by rw [Category.assoc, Over.w (AbelianScheme.toOverHom ψ),
      rmConcreteFamilyFieldLevelSection_comp X p₁ ω])
    (rmConcreteFamilyFieldLevelSection_comp X p₂ _) ?_
  have hbc_sec (p : Spec (.of K) ⟶ X.U_ab.toScheme)
      (s : Spec (.of K) ⟶ ((rmAbelianScheme X).baseChange p).toScheme)
      (hs : s ≫ ((rmAbelianScheme X).baseChange p).toOver.hom = 𝟙 (Spec (.of K))) :
      Descent.baseChangeMap (K := K) (L := ℂ) s hs =
        pullback.snd (𝟙 (Spec (.of K))) η₁ ≫
          (baseChangeSection ((rmAbelianScheme X).baseChange p) η₁ s hs).left := by
    refine bc_hom_ext ?_ ?_
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
      rw [pullback.lift_fst, Category.assoc, baseChangeSection_fst, ← Category.assoc,
        ← pullback.condition, Category.comp_id]
    · change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
      rw [pullback.lift_snd, Category.assoc, baseChangeSection_snd, Category.comp_id]
  have hsecL : Descent.baseChangeMap (K := K) (L := ℂ)
      (rmConcreteFamilyFieldLevelSection X p₁ ω ≫ (AbelianScheme.toOverHom ψ).left)
      (by rw [Category.assoc, Over.w (AbelianScheme.toOverHom ψ),
        rmConcreteFamilyFieldLevelSection_comp X p₁ ω]) =
      pullback.snd (𝟙 (Spec (.of K))) η₁ ≫
        (baseChangeSection A₁_K η₁ (rmConcreteFamilyFieldLevelSection X p₁ ω)
          (rmConcreteFamilyFieldLevelSection_comp X p₁ ω) ≫
          AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η₁ ψ)).left := by
    refine bc_hom_ext ?_ ?_
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
      have hpb : pullback.snd (𝟙 (Spec (.of K))) η₁ ≫ η₁ = pullback.fst (𝟙 (Spec (.of K))) η₁ := by
        rw [← pullback.condition, Category.comp_id]
      rw [pullback.lift_fst, Category.assoc, Over.comp_left, Category.assoc,
        baseChangeMap_left_comp_bcFst, ← Category.assoc (baseChangeSection ..).left,
        baseChangeSection_fst]
      simp only [← Category.assoc, hpb]; rfl
    · change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
      rw [pullback.lift_snd, Category.assoc, Over.comp_left, Category.assoc,
        baseChangeMap_left_comp_bcSnd, baseChangeSection_snd, Category.comp_id]
  rw [hsecL, hbc_sec p₂ _ (rmConcreteFamilyFieldLevelSection_comp X p₂ _)]
  apply congrArg (pullback.snd (𝟙 (Spec (.of K))) η₁ ≫ ·)
  have : IsIso (AbelianScheme.toOverHom eA₂₁.hom).left :=
    (Over.forget _).map_isIso (AbelianScheme.toOverFunctor.map eA₂₁.hom)
  refine (cancel_mono (AbelianScheme.toOverHom eA₂₁.hom).left).mp ?_
  rw [← Over.comp_left, ← Over.comp_left]
  apply congrArg Over.Hom.left
  rw [baseChangeSection_rmConcreteFamilyFieldLevelSection X p₂ η₁ h12]
  have hφ₁ : baseChangeSection A₁_K η₁ (rmConcreteFamilyFieldLevelSection X p₁ ω)
        (rmConcreteFamilyFieldLevelSection_comp X p₁ ω) ≫
        AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η₁ ψ) ≫
        AbelianScheme.toOverHom eA₂₁.hom =
      X.fiberSections (X.ηU τ₁) ω ≫
        AbelianScheme.toOverHom (eA₁₁.inv ≫ BoundaryFrame.baseChangeMap η₁ ψ ≫ eA₂₁.hom) := by
    apply Over.OverMorphism.ext
    let sec₁ : (𝟙_ (Over (Spec (.of ℂ)))).left ⟶
        ((rmAbelianScheme X).baseChange (X.ηU τ₁)).toOver.left := (X.fiberSections (X.ηU τ₁) ω).left
    have h1 : (baseChangeSection A₁_K η₁ (rmConcreteFamilyFieldLevelSection X p₁ ω)
          (rmConcreteFamilyFieldLevelSection_comp X p₁ ω)).left ≫
          (AbelianScheme.toOverHom eA₁₁.hom).left = sec₁ :=
      congrArg Over.Hom.left (baseChangeSection_rmConcreteFamilyFieldLevelSection X p₁ η₁ h11 ω)
    have he11 : (AbelianScheme.toOverHom eA₁₁.hom).left ≫
        (AbelianScheme.toOverHom (eA₁₁.inv ≫ BoundaryFrame.baseChangeMap η₁ ψ ≫ eA₂₁.hom)).left =
        (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η₁ ψ)).left ≫
          (AbelianScheme.toOverHom eA₂₁.hom).left := by
      have h0 : eA₁₁.hom ≫ (eA₁₁.inv ≫ BoundaryFrame.baseChangeMap η₁ ψ ≫ eA₂₁.hom) =
          BoundaryFrame.baseChangeMap η₁ ψ ≫ eA₂₁.hom := by
        rw [← Category.assoc, eA₁₁.hom_inv_id, Category.id_comp]
      simpa only [AbelianScheme.toOverHom_comp, Over.comp_left] using
        congrArg (fun k ↦ (AbelianScheme.toOverHom k).left) h0
    change (baseChangeSection A₁_K η₁ _ _).left ≫
        (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η₁ ψ)).left ≫
          (AbelianScheme.toOverHom eA₂₁.hom).left =
      sec₁ ≫ (AbelianScheme.toOverHom (eA₁₁.inv ≫ BoundaryFrame.baseChangeMap η₁ ψ ≫ eA₂₁.hom)).left
    rw [← h1, Category.assoc, he11]
  rw [Category.assoc, hφ₁]
  exact fiberSections_comp_rm_moebius_isogeny X hγ' hM τ₁ _ hψ_exp ω

end TwistedPointCoprimeAux

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
