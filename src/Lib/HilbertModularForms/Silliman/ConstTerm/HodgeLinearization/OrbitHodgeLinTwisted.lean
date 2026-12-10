module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitHodgeLinElem
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitHodgeLinInput
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AutInvarianceCoprime
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.MoebiusKernel
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.SemilinearConj
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.TwistedPointBase
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.TwistedPointUnique
import Lib.Shimura.ArcExtension
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.GroupScheme.Separated

/-!
# Twisted-Point Uniformization Specification for Descended Orbit Isomorphisms

Proves `orbitElement_twisted_exp_spec`: the descended `Spec (.of K)`-isomorphism `eK_ab` realizing
`rmMoebiusMap 1 (D.γ h) D.τ₁` at `alg₁` automatically realizes `rmMoebiusMap 1 (D.γ h) τ₂` at any
second complex point `η₂ : Spec (.of ℂ) ⟶ Spec (.of K)` over `τ₂` and `D.γ h • τ₂`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory Complex Limits MonoidalCategory
  NumberField Over TauCeti TauCeti.AlgebraicGeometry TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
  New New.Variety
open scoped Matrix nonZeroDivisors NumberField

attribute [local instance] CategoryTheory.Hom.monoid

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly

namespace OrbitHodgeLinInput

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

/-- Triple base-change compatibility for `eA₀`, `eA_h`, `Q_K.π ≫ ψ_K = eA₁_K.inv ≫ baseChangeMap D.pK (D.Q h).π`. -/
private lemma baseChange_pi_transport
    (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) (h : G)
    (η₂ : Spec (.of ℂ) ⟶ Spec (.of K)) {τ : HilbertHalfSpace F}
    (h1 : (η₂ ≫ D.pK) ≫ u₀ = X.ηU τ)
    (h2 : ((η₂ ≫ D.pK) ≫ (σW h⁻¹).asIso.hom) ≫ u₀ = X.ηU (D.γ h • τ))
    (eK_ab : (D.Q h).quotient.baseChange D.pK ≅ (D.A_h h).baseChange D.pK)
    {hN_K : IsUnit ((Ideal.absNorm (D.𝔞 h) : ℕ) : Γ(Spec (.of K), ⊤))}
    (Q_K : QuotientAbelianData D.g
      (idealTorsion ((rmAbelianScheme X).baseChange (D.pK ≫ u₀))
        (rmActionBaseChange (rmActionOfConcreteFamily X) (D.pK ≫ u₀)) (D.𝔞 h) (D.h𝔞_ne h) hN_K)
      ((rmAbelianScheme X).baseChange (D.pK ≫ u₀))
      (idealTorsionι ((rmAbelianScheme X).baseChange (D.pK ≫ u₀))
        (rmActionBaseChange (rmActionOfConcreteFamily X) (D.pK ≫ u₀)) (D.𝔞 h) (D.h𝔞_ne h) hN_K))
    (ψ_K : Q_K.quotient ⟶ (D.Q h).quotient.baseChange D.pK)
    (hψ_fac : Q_K.π ≫ ψ_K =
      (abelianBaseChangeCompIso (rmAbelianScheme X) u₀ D.pK).inv ≫
        BoundaryFrame.baseChangeMap D.pK (D.Q h).π) :
    let η' := η₂ ≫ D.pK
    let p₁ := D.pK ≫ u₀
    let p₂ := (D.pK ≫ (σW h⁻¹).asIso.hom) ≫ u₀
    have hp1 : η₂ ≫ p₁ = X.ηU τ := by dsimp only [p₁]; rw [← Category.assoc]; exact h1
    have hp2 : η₂ ≫ p₂ = X.ηU (D.γ h • τ) := by
      dsimp only [p₂]; rw [← Category.assoc, ← Category.assoc]; exact h2
    let eA₁ := abelianBaseChangeCompIso (rmAbelianScheme X) p₁ η₂ ≪≫ eqToIso (congrArg (rmAbelianScheme X).baseChange hp1)
    let eA₂ := abelianBaseChangeCompIso (rmAbelianScheme X) p₂ η₂ ≪≫ eqToIso (congrArg (rmAbelianScheme X).baseChange hp2)
    let eA₂_K := abelianBaseChangeCompIso D.A₀ (σW h⁻¹).asIso.hom D.pK ≪≫
      abelianBaseChangeCompIso (rmAbelianScheme X) u₀ (D.pK ≫ (σW h⁻¹).asIso.hom)
    let eA₀' := abelianBaseChangeCompIso (rmAbelianScheme X) u₀ η' ≪≫ eqToIso (congrArg (rmAbelianScheme X).baseChange h1)
    let eA_h' := abelianBaseChangeCompIso D.A₀ (σW h⁻¹).asIso.hom η' ≪≫
      abelianBaseChangeCompIso (rmAbelianScheme X) u₀ (η' ≫ (σW h⁻¹).asIso.hom) ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange h2)
    let e_η' : (D.Q h).quotient.baseChange η' ≅ (D.A_h h).baseChange η' :=
      (abelianBaseChangeCompIso (D.Q h).quotient D.pK η₂).symm ≪≫
        (AbelianScheme.baseChangeFunctor η₂).mapIso eK_ab ≪≫
        abelianBaseChangeCompIso (D.A_h h) D.pK η₂
    eA₁.inv ≫ BoundaryFrame.baseChangeMap η₂ (Q_K.π ≫ ψ_K ≫ eK_ab.hom ≫ eA₂_K.hom) ≫ eA₂.hom =
      eA₀'.inv ≫ BoundaryFrame.baseChangeMap η' (D.Q h).π ≫ e_η'.hom ≫ eA_h'.hom := by
  intro η' p₁ p₂ hp1 hp2 eA₁ eA₂ eA₂_K eA₀' eA_h' e_η'
  let eA₁_K := abelianBaseChangeCompIso (rmAbelianScheme X) u₀ D.pK
  have heq_bcFst : ∀ {q₁ q₂ : Spec (.of ℂ) ⟶ X.U_ab.toScheme} (hq : q₁ = q₂),
      (AbelianScheme.toOverHom (eqToIso (congrArg (rmAbelianScheme X).baseChange hq)).hom).left ≫
        BoundaryFrame.bcFst (rmAbelianScheme X) q₂ = BoundaryFrame.bcFst (rmAbelianScheme X) q₁ := by
    intro q₁ q₂ hq; subst hq; exact Category.id_comp _
  have hL_assoc : BoundaryFrame.baseChangeMap η₂ (Q_K.π ≫ ψ_K ≫ eK_ab.hom ≫ eA₂_K.hom) =
      BoundaryFrame.baseChangeMap η₂ eA₁_K.inv ≫
        BoundaryFrame.baseChangeMap η₂ (BoundaryFrame.baseChangeMap D.pK (D.Q h).π) ≫
        BoundaryFrame.baseChangeMap η₂ eK_ab.hom ≫ BoundaryFrame.baseChangeMap η₂ eA₂_K.hom := by
    have h0 : Q_K.π ≫ ψ_K ≫ eK_ab.hom ≫ eA₂_K.hom =
        eA₁_K.inv ≫ BoundaryFrame.baseChangeMap D.pK (D.Q h).π ≫ eK_ab.hom ≫ eA₂_K.hom :=
      (Category.assoc Q_K.π ψ_K _).symm.trans
        ((congrArg (· ≫ eK_ab.hom ≫ eA₂_K.hom) hψ_fac).trans (by simp only [Category.assoc]; rfl))
    rw [h0]
    change (AbelianScheme.baseChangeFunctor η₂).map _ = _
    simp only [Functor.map_comp]; rfl
  have h1_tri : eA₁.inv ≫ BoundaryFrame.baseChangeMap η₂ eA₁_K.inv =
      eA₀'.inv ≫ (abelianBaseChangeCompIso D.A₀ D.pK η₂).inv := by
    have hfwd : (abelianBaseChangeCompIso D.A₀ D.pK η₂).hom ≫ eA₀'.hom =
        BoundaryFrame.baseChangeMap η₂ eA₁_K.hom ≫ eA₁.hom := by
      apply AbelianScheme.toOverHom_injective; apply Over.OverMorphism.ext; refine bc_hom_ext ?_ ?_
      · simp only [eA₀', eA₁, eA₁_K, p₁, η', Iso.trans_hom, AbelianScheme.toOverHom_comp,
          Over.comp_left, Category.assoc]
        rw [heq_bcFst h1, heq_bcFst hp1, abelianBaseChangeCompIso_hom_left_comp_bcFst,
          ← Category.assoc, abelianBaseChangeCompIso_hom_left_comp_bcFst,
          abelianBaseChangeCompIso_hom_left_comp_bcFst, ← Category.assoc,
          baseChangeMap_left_comp_bcFst, Category.assoc, Category.assoc,
          abelianBaseChangeCompIso_hom_left_comp_bcFst]
      · exact (Over.w (AbelianScheme.toOverHom _)).trans (Over.w (AbelianScheme.toOverHom _)).symm
    have : IsIso ((abelianBaseChangeCompIso D.A₀ D.pK η₂).hom ≫ eA₀'.hom) := inferInstance
    refine (cancel_mono ((abelianBaseChangeCompIso D.A₀ D.pK η₂).hom ≫ eA₀'.hom)).mp ?_
    have hR : (eA₀'.inv ≫ (abelianBaseChangeCompIso D.A₀ D.pK η₂).inv) ≫
          ((abelianBaseChangeCompIso D.A₀ D.pK η₂).hom ≫ eA₀'.hom) = 𝟙 _ := by
      rw [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    have hinv : BoundaryFrame.baseChangeMap η₂ eA₁_K.inv ≫ BoundaryFrame.baseChangeMap η₂ eA₁_K.hom = 𝟙 _ := by
      change (AbelianScheme.baseChangeFunctor η₂).map eA₁_K.inv ≫
          (AbelianScheme.baseChangeFunctor η₂).map eA₁_K.hom = 𝟙 _
      rw [← Functor.map_comp, eA₁_K.inv_hom_id, CategoryTheory.Functor.map_id]
    rw [hR, hfwd, Category.assoc, ← Category.assoc (BoundaryFrame.baseChangeMap η₂ eA₁_K.inv),
      hinv, Category.id_comp, eA₁.inv_hom_id]
  have h2_tri : BoundaryFrame.baseChangeMap η₂ eA₂_K.hom ≫ eA₂.hom =
      (abelianBaseChangeCompIso (D.A_h h) D.pK η₂).hom ≫ eA_h'.hom := by
    apply AbelianScheme.toOverHom_injective; apply Over.OverMorphism.ext; refine bc_hom_ext ?_ ?_
    · simp only [eA₂, eA_h', eA₂_K, p₂, η', OrbitHodgeLinInput.A₀, OrbitHodgeLinInput.A_h,
        Iso.trans_hom, AbelianScheme.toOverHom_comp, Over.comp_left, Category.assoc]
      rw [heq_bcFst hp2, heq_bcFst h2, abelianBaseChangeCompIso_hom_left_comp_bcFst,
        ← Category.assoc, baseChangeMap_left_comp_bcFst, Category.assoc,
        AbelianScheme.toOverHom_comp, Over.comp_left, Category.assoc,
        abelianBaseChangeCompIso_hom_left_comp_bcFst,
        ← Category.assoc _ (BoundaryFrame.bcFst ((rmAbelianScheme X).baseChange u₀) _),
        abelianBaseChangeCompIso_hom_left_comp_bcFst,
        abelianBaseChangeCompIso_hom_left_comp_bcFst,
        ← Category.assoc _ (BoundaryFrame.bcFst ((rmAbelianScheme X).baseChange u₀) ((η₂ ≫ D.pK) ≫ _)),
        abelianBaseChangeCompIso_hom_left_comp_bcFst]
      simp only [Category.assoc]
      rw [← Category.assoc _ (BoundaryFrame.bcFst (((rmAbelianScheme X).baseChange u₀).baseChange _) (η₂ ≫ D.pK)),
        abelianBaseChangeCompIso_hom_left_comp_bcFst, Category.assoc]
    · exact (Over.w (AbelianScheme.toOverHom _)).trans (Over.w (AbelianScheme.toOverHom _)).symm
  have hpi_nat : (abelianBaseChangeCompIso D.A₀ D.pK η₂).inv ≫
        BoundaryFrame.baseChangeMap η₂ (BoundaryFrame.baseChangeMap D.pK (D.Q h).π) =
      BoundaryFrame.baseChangeMap η' (D.Q h).π ≫
        (abelianBaseChangeCompIso (D.Q h).quotient D.pK η₂).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    apply AbelianScheme.toOverHom_injective; apply Over.OverMorphism.ext; refine bc_hom_ext ?_ ?_
    · simp only [η', AbelianScheme.toOverHom_comp, Over.comp_left, Category.assoc]
      rw [abelianBaseChangeCompIso_hom_left_comp_bcFst, ← Category.assoc,
        baseChangeMap_left_comp_bcFst, Category.assoc, baseChangeMap_left_comp_bcFst,
        baseChangeMap_left_comp_bcFst, ← Category.assoc _ (BoundaryFrame.bcFst D.A₀ (η₂ ≫ D.pK)),
        abelianBaseChangeCompIso_hom_left_comp_bcFst]
      simp only [Category.assoc]
    · exact (Over.w (AbelianScheme.toOverHom _)).trans (Over.w (AbelianScheme.toOverHom _)).symm
  calc eA₁.inv ≫ BoundaryFrame.baseChangeMap η₂ (Q_K.π ≫ ψ_K ≫ eK_ab.hom ≫ eA₂_K.hom) ≫ eA₂.hom
      = (eA₁.inv ≫ BoundaryFrame.baseChangeMap η₂ eA₁_K.inv) ≫
          BoundaryFrame.baseChangeMap η₂ (BoundaryFrame.baseChangeMap D.pK (D.Q h).π) ≫
          BoundaryFrame.baseChangeMap η₂ eK_ab.hom ≫ (BoundaryFrame.baseChangeMap η₂ eA₂_K.hom ≫ eA₂.hom) := by
        rw [hL_assoc]; simp only [Category.assoc]
    _ = eA₀'.inv ≫ ((abelianBaseChangeCompIso D.A₀ D.pK η₂).inv ≫
          BoundaryFrame.baseChangeMap η₂ (BoundaryFrame.baseChangeMap D.pK (D.Q h).π)) ≫
          BoundaryFrame.baseChangeMap η₂ eK_ab.hom ≫ (abelianBaseChangeCompIso (D.A_h h) D.pK η₂).hom ≫
          eA_h'.hom := by
        rw [h1_tri, h2_tri]; simp only [Category.assoc]
    _ = eA₀'.inv ≫ BoundaryFrame.baseChangeMap η' (D.Q h).π ≫ e_η'.hom ≫ eA_h'.hom := by
        rw [hpi_nat]
        change _ = eA₀'.inv ≫ BoundaryFrame.baseChangeMap η' (D.Q h).π ≫
          (abelianBaseChangeCompIso (D.Q h).quotient D.pK η₂).inv ≫
          BoundaryFrame.baseChangeMap η₂ eK_ab.hom ≫ (abelianBaseChangeCompIso (D.A_h h) D.pK η₂).hom ≫
          eA_h'.hom
        simp only [Category.assoc]

/-- **Twisted-point evaluation of `eK_ab`:** if `eK_ab` from `exists_orbitElementHodgeExtension`
realizes `rmMoebiusMap 1 (D.γ h) D.τ₁` at `alg₁`, then at ANY second embedding `alg₂ : Algebra K ℂ`
sending `u₀` to `X.ηU τ₂` and `(σW h⁻¹).asIso.hom ≫ u₀` to `X.ηU (D.γ h • τ₂)`, its base change
`e_η'` realizes `rmMoebiusMap 1 (D.γ h) τ₂`. -/
theorem orbitElement_twisted_exp_spec
    (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) (h : G)
    (eK_ab : (D.Q h).quotient.baseChange D.pK ≅ (D.A_h h).baseChange D.pK)
    (heK₁ :
      let eA₀ := abelianBaseChangeCompIso (rmAbelianScheme X) u₀ D.η_W ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange D.hη₀)
      let eA_h := abelianBaseChangeCompIso D.A₀ (σW h⁻¹).asIso.hom D.η_W ≪≫
        abelianBaseChangeCompIso (rmAbelianScheme X) u₀ (D.η_W ≫ (σW h⁻¹).asIso.hom) ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange (D.hη_act h))
      let eℂ := (abelianBaseChangeCompIso (D.Q h).quotient D.pK (specAlgMap K ℂ)).symm ≪≫
        (AbelianScheme.baseChangeFunctor (specAlgMap K ℂ)).mapIso eK_ab ≪≫
        abelianBaseChangeCompIso (D.A_h h) D.pK (specAlgMap K ℂ)
      ∀ z : RMComplexSpace F,
        (X.u D.τ₁).expMap z ≫
            AbelianScheme.toOverHom
              (eA₀.inv ≫ BoundaryFrame.baseChangeMap D.η_W (D.Q h).π ≫ eℂ.hom ≫ eA_h.hom) =
          (X.u (D.γ h • D.τ₁)).expMap (rmMoebiusMap 1 (D.γ h) D.τ₁ z))
    (η₂ : Spec (.of ℂ) ⟶ Spec (.of K)) {τ₂ : HilbertHalfSpace F}
    (h21 : (η₂ ≫ D.pK) ≫ u₀ = X.ηU τ₂)
    (h22 : ((η₂ ≫ D.pK) ≫ (σW h⁻¹).asIso.hom) ≫ u₀ = X.ηU (D.γ h • τ₂)) :
    let η' := η₂ ≫ D.pK
    let eA₀' := abelianBaseChangeCompIso (rmAbelianScheme X) u₀ η' ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange h21)
    let eA_h' := abelianBaseChangeCompIso D.A₀ (σW h⁻¹).asIso.hom η' ≪≫
      abelianBaseChangeCompIso (rmAbelianScheme X) u₀ (η' ≫ (σW h⁻¹).asIso.hom) ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange h22)
    let e_η' : (D.Q h).quotient.baseChange η' ≅ (D.A_h h).baseChange η' :=
      (abelianBaseChangeCompIso (D.Q h).quotient D.pK η₂).symm ≪≫
        (AbelianScheme.baseChangeFunctor η₂).mapIso eK_ab ≪≫
        abelianBaseChangeCompIso (D.A_h h) D.pK η₂
    ∀ z : RMComplexSpace F,
      (X.u τ₂).expMap z ≫
          AbelianScheme.toOverHom
            (eA₀'.inv ≫ BoundaryFrame.baseChangeMap η' (D.Q h).π ≫ e_η'.hom ≫ eA_h'.hom) =
        (X.u (D.γ h • τ₂)).expMap (rmMoebiusMap 1 (D.γ h) τ₂ z) := by
  intro η' eA₀' eA_h' e_η'
  let φ₂ : CommRingCat.of K ⟶ CommRingCat.of ℂ :=
    (Scheme.ΓSpecIso (.of K)).inv ≫ η₂.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom
  have hη₂_eq : @specAlgMap K ℂ _ _ φ₂.hom.toAlgebra = η₂ := by
    apply AlgebraicGeometry.ext_to_Spec
    change (Scheme.ΓSpecIso (.of K)).inv ≫ (Spec.map φ₂).appTop =
      (Scheme.ΓSpecIso (.of K)).inv ≫ η₂.appTop
    rw [← Scheme.ΓSpecIso_inv_naturality]
    simp [φ₂, Category.assoc]
  have : CharZero K := RingHom.charZero (algebraMap K ℂ)
  let p₁ : Spec (.of K) ⟶ X.U_ab.toScheme := D.pK ≫ u₀
  let p₂ : Spec (.of K) ⟶ X.U_ab.toScheme := (D.pK ≫ (σW h⁻¹).asIso.hom) ≫ u₀
  have h11 : specAlgMap K ℂ ≫ p₁ = X.ηU D.τ₁ := by
    dsimp only [p₁]; rw [← Category.assoc]; exact D.hη₀
  have h12 : specAlgMap K ℂ ≫ p₂ = X.ηU (D.γ h • D.τ₁) := by
    dsimp only [p₂]; rw [← Category.assoc, ← Category.assoc]; exact D.hη_act h
  have hp21 : η₂ ≫ p₁ = X.ηU τ₂ := by dsimp only [p₁]; rw [← Category.assoc]; exact h21
  have hp22 : η₂ ≫ p₂ = X.ηU (D.γ h • τ₂) := by
    dsimp only [p₂]; rw [← Category.assoc, ← Category.assoc]; exact h22
  have hN_K : IsUnit ((Ideal.absNorm (D.𝔞 h) : ℕ) : Γ(Spec (.of K), ⊤)) :=
    isUnit_natCast_specField K (Ideal.absNorm_eq_zero_iff.not.mpr (D.h𝔞_ne h))
  have : SmoothOfRelativeDimension D.g (rmAbelianScheme X).toOver.hom := X.relDim
  have : SmoothOfRelativeDimension D.g ((rmAbelianScheme X).baseChange p₁).toOver.hom :=
    smooth_baseChange (rmAbelianScheme X) D.g p₁
  let Q_K := idealQuotient D.g ((rmAbelianScheme X).baseChange p₁)
    (rmActionBaseChange (rmActionOfConcreteFamily X) p₁)
    (rmConcreteFamilyFiberClosedInProjSpace X p₁) (D.𝔞 h) (D.h𝔞_ne h) hN_K
  let eA₁_K := abelianBaseChangeCompIso (rmAbelianScheme X) u₀ D.pK
  let eA₂_K := abelianBaseChangeCompIso D.A₀ (σW h⁻¹).asIso.hom D.pK ≪≫
    abelianBaseChangeCompIso (rmAbelianScheme X) u₀ (D.pK ≫ (σW h⁻¹).asIso.hom)
  have hker_π : idealTorsionι ((rmAbelianScheme X).baseChange p₁)
        (rmActionBaseChange (rmActionOfConcreteFamily X) p₁) (D.𝔞 h) (D.h𝔞_ne h) hN_K ≫
      AbelianScheme.toOverHom (eA₁_K.inv ≫ BoundaryFrame.baseChangeMap D.pK (D.Q h).π) =
      toUnit _ ≫ MonObj.one := by
    rw [← Hom.one_def, AbelianScheme.toOverHom_comp, ← Category.assoc,
      baseChangeMap_quotient_kernel_point_iff D.pK (D.Q h)]
    intro a ha
    have hrm : eA₁_K.inv ≫ (rmActionBaseChange D.rm₀ D.pK).act a =
        (rmActionBaseChange (rmActionOfConcreteFamily X) p₁).act a ≫ eA₁_K.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact abelianBaseChangeCompIso_rmAct (rmAbelianScheme X) (rmActionOfConcreteFamily X) u₀ D.pK a
    rw [Category.assoc, ← AbelianScheme.toOverHom_comp, hrm, AbelianScheme.toOverHom_comp,
      ← Category.assoc, idealTorsionι_comp_rmAct _ _ _ _ _ ha, MonObj.one_comp]
  obtain ⟨ψ_K, hψ_fac, -⟩ := Q_K.desc ((D.Q h).quotient.baseChange D.pK)
    (eA₁_K.inv ≫ BoundaryFrame.baseChangeMap D.pK (D.Q h).π) hker_π
  let f_K : Q_K.quotient ⟶ (rmAbelianScheme X).baseChange p₂ := ψ_K ≫ eK_ab.hom ≫ eA₂_K.hom
  have hf_exp₁ :
      let eA₁₁ := abelianBaseChangeCompIso (rmAbelianScheme X) p₁ (specAlgMap K ℂ) ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange h11)
      let eA₂₁ := abelianBaseChangeCompIso (rmAbelianScheme X) p₂ (specAlgMap K ℂ) ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange h12)
      ∀ z : RMComplexSpace F,
        (X.u D.τ₁).expMap z ≫
            AbelianScheme.toOverHom
              (eA₁₁.inv ≫ BoundaryFrame.baseChangeMap (specAlgMap K ℂ) (Q_K.π ≫ f_K) ≫ eA₂₁.hom) =
          (X.u (D.γ h • D.τ₁)).expMap (rmMoebiusMap 1 (D.γ h) D.τ₁ z) := by
    intro eA₁₁ eA₂₁ z
    rw [baseChange_pi_transport D h (specAlgMap K ℂ) D.hη₀ (D.hη_act h) eK_ab Q_K ψ_K hψ_fac]
    exact heK₁ z
  -- Upgrade `f_K` to an isomorphism over `Spec (.of K)` by showing its complex base change is an iso
  obtain ⟨φ₁, φ₁_d, hM₁, hφ₁_add, -, -, -, hφ₁_exp, -, hl₁, hr₁, hker₁⟩ :=
    exists_rm_moebius_ideal_isogeny (hr3 := hr3) hpad hT X (D.hγ_plus h) (D.h𝔞_ne h) (D.hlat h) D.τ₁
  let _ : New.IsAdditive φ₁ := hφ₁_add
  obtain ⟨e_std₁, he_std₁⟩ := exists_abelianIso_idealQuotient_fieldBaseChange_complex X p₁
    (specAlgMap K ℂ) h11 Q_K φ₁ φ₁_d hM₁ hl₁ hr₁ hker₁
  let eA₁₁ := abelianBaseChangeCompIso (rmAbelianScheme X) p₁ (specAlgMap K ℂ) ≪≫
    eqToIso (congrArg (rmAbelianScheme X).baseChange h11)
  let eA₂₁ := abelianBaseChangeCompIso (rmAbelianScheme X) p₂ (specAlgMap K ℂ) ≪≫
    eqToIso (congrArg (rmAbelianScheme X).baseChange h12)
  have hf_ℂ_eq : BoundaryFrame.baseChangeMap (specAlgMap K ℂ) f_K = e_std₁.hom ≫ eA₂₁.inv := by
    have hunit {Y : Over (Spec (.of ℂ))} (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y) :
        toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x := by
      apply Over.OverMorphism.ext; simp [ValuativeArc.genericPt]
    have hφ_eq : AbelianScheme.toOverHom
          (eA₁₁.inv ≫ BoundaryFrame.baseChangeMap (specAlgMap K ℂ) (Q_K.π ≫ f_K) ≫ eA₂₁.hom) = φ₁ :=
      (isSeparatingFamily_atGeneric_of_surjective (X.u D.τ₁).surjective).hom_ext fun z ↦ by
        simp_rw [hunit]; exact (hf_exp₁ z).trans (hφ₁_exp z).symm
    have hcomp : AbelianScheme.toOverHom
          (BoundaryFrame.baseChangeMap (specAlgMap K ℂ) Q_K.π ≫
            BoundaryFrame.baseChangeMap (specAlgMap K ℂ) f_K ≫ eA₂₁.hom) =
        AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap (specAlgMap K ℂ) Q_K.π ≫ e_std₁.hom) := by
      have h1 : BoundaryFrame.baseChangeMap (specAlgMap K ℂ) Q_K.π ≫
            BoundaryFrame.baseChangeMap (specAlgMap K ℂ) f_K =
          BoundaryFrame.baseChangeMap (specAlgMap K ℂ) (Q_K.π ≫ f_K) :=
        ((AbelianScheme.baseChangeFunctor (specAlgMap K ℂ)).map_comp Q_K.π f_K).symm
      have hmid : BoundaryFrame.baseChangeMap (specAlgMap K ℂ) Q_K.π ≫
            BoundaryFrame.baseChangeMap (specAlgMap K ℂ) f_K ≫ eA₂₁.hom =
          eA₁₁.hom ≫ (eA₁₁.inv ≫ BoundaryFrame.baseChangeMap (specAlgMap K ℂ) (Q_K.π ≫ f_K) ≫ eA₂₁.hom) := by
        rw [← Category.assoc, h1, ← Category.assoc eA₁₁.hom, eA₁₁.hom_inv_id, Category.id_comp]
      have h2 := (congrArg AbelianScheme.toOverHom hmid).trans
        (AbelianScheme.toOverHom_comp eA₁₁.hom
          (eA₁₁.inv ≫ BoundaryFrame.baseChangeMap (specAlgMap K ℂ) (Q_K.π ≫ f_K) ≫ eA₂₁.hom))
      exact h2.trans ((congrArg (AbelianScheme.toOverHom eA₁₁.hom ≫ ·) hφ_eq).trans he_std₁.symm)
    have hπ_epi : Epi (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap (specAlgMap K ℂ) Q_K.π)).left := by
      have : Flat (AbelianScheme.toOverHom Q_K.π).left := Q_K.flat
      have : Surjective (AbelianScheme.toOverHom Q_K.π).left := Q_K.surj
      have hpb := IsPullback.of_bot
        (by
          show IsPullback (BoundaryFrame.bcFst ((rmAbelianScheme X).baseChange p₁) (specAlgMap K ℂ))
            ((AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap (specAlgMap K ℂ) Q_K.π)).left ≫
              BoundaryFrame.bcSnd Q_K.quotient (specAlgMap K ℂ))
            ((AbelianScheme.toOverHom Q_K.π).left ≫ Q_K.quotient.toOver.hom) (specAlgMap K ℂ)
          rw [baseChangeMap_left_comp_bcSnd, Over.w (AbelianScheme.toOverHom Q_K.π)]
          exact IsPullback.of_hasPullback _ _)
        (pullback.lift_fst ..).symm (IsPullback.of_hasPullback Q_K.quotient.toOver.hom (specAlgMap K ℂ))
      have : Flat (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap (specAlgMap K ℂ) Q_K.π)).left :=
        MorphismProperty.of_isPullback hpb Q_K.flat
      have : Surjective (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap (specAlgMap K ℂ) Q_K.π)).left :=
        MorphismProperty.of_isPullback hpb Q_K.surj
      exact Flat.epi_of_flat_of_surjective _
    rw [Iso.eq_comp_inv]
    apply AbelianScheme.toOverHom_injective; apply Over.OverMorphism.ext
    refine (cancel_epi (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap (specAlgMap K ℂ) Q_K.π)).left).mp ?_
    simpa only [AbelianScheme.toOverHom_comp, Over.comp_left] using congrArg Over.Hom.left hcomp
  have hf_iso_left : IsIso (AbelianScheme.toOverHom f_K).left := by
    let eℂ_iso := e_std₁ ≪≫ eA₂₁.symm
    let eℂ_f : pullback Q_K.quotient.toOver.hom (specAlgMap K ℂ) ≅
        pullback ((rmAbelianScheme X).baseChange p₂).toOver.hom (specAlgMap K ℂ) :=
      { hom := (AbelianScheme.toOverHom eℂ_iso.hom).left
        inv := (AbelianScheme.toOverHom eℂ_iso.inv).left
        hom_inv_id := (show _ = (AbelianScheme.toOverHom eℂ_iso.hom ≫
              AbelianScheme.toOverHom eℂ_iso.inv).left from rfl).trans <|
          congrArg Over.Hom.left ((AbelianScheme.toOverHom_comp eℂ_iso.hom eℂ_iso.inv).symm.trans
            (by rw [eℂ_iso.hom_inv_id, AbelianScheme.toOverHom_id]))
        inv_hom_id := (show _ = (AbelianScheme.toOverHom eℂ_iso.inv ≫
              AbelianScheme.toOverHom eℂ_iso.hom).left from rfl).trans <|
          congrArg Over.Hom.left ((AbelianScheme.toOverHom_comp eℂ_iso.inv eℂ_iso.hom).symm.trans
            (by rw [eℂ_iso.inv_hom_id, AbelianScheme.toOverHom_id])) }
    refine isIso_of_baseChange_complex_iso (AbelianScheme.toOverHom f_K).left
      (Over.w (AbelianScheme.toOverHom f_K)) eℂ_f ?_
    have hl : Descent.baseChangeMap (K := K) (L := ℂ) (AbelianScheme.toOverHom f_K).left
          (Over.w (AbelianScheme.toOverHom f_K)) =
        (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap (specAlgMap K ℂ) f_K)).left := by
      apply pullback.hom_ext
      · exact (pullback.lift_fst ..).trans (pullback.lift_fst ..).symm
      · exact (pullback.lift_snd ..).trans (pullback.lift_snd ..).symm
    rw [hl, hf_ℂ_eq]; rfl
  have : IsIso (AbelianScheme.toOverHom f_K) := Over.isIso_of_isIso_left _
  let eK_full : Q_K.quotient ≅ (rmAbelianScheme X).baseChange p₂ :=
    AbelianScheme.isoMk (asIso (AbelianScheme.toOverHom f_K))
  have heK_full_hom : eK_full.hom = f_K := by
    apply AbelianScheme.toOverHom_injective
    dsimp only [eK_full]; erw [AbelianScheme.toOverHom_isoMk_hom]; rfl
  have hp21' : @specAlgMap K ℂ _ _ φ₂.hom.toAlgebra ≫ p₁ = X.ηU τ₂ := by rw [hη₂_eq]; exact hp21
  have hp22' : @specAlgMap K ℂ _ _ φ₂.hom.toAlgebra ≫ p₂ = X.ηU (D.γ h • τ₂) := by rw [hη₂_eq]; exact hp22
  have hres := descend_moebius_iso_unique_at_point (hr3 := hr3) hpad hT X inferInstance
    φ₂.hom.toAlgebra p₁ p₂ (D.hγ_plus h) (D.h𝔞_ne h) (D.hlat h) h11 h12 hp21' hp22' Q_K eK_full
    (by simpa only [heK_full_hom] using hf_exp₁)
  have hres' :
      let eA₁₂ := abelianBaseChangeCompIso (rmAbelianScheme X) p₁ η₂ ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange hp21)
      let eA₂₂ := abelianBaseChangeCompIso (rmAbelianScheme X) p₂ η₂ ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange hp22)
      ∀ z : RMComplexSpace F,
        (X.u τ₂).expMap z ≫
            AbelianScheme.toOverHom
              (eA₁₂.inv ≫ BoundaryFrame.baseChangeMap η₂ (Q_K.π ≫ f_K) ≫ eA₂₂.hom) =
          (X.u (D.γ h • τ₂)).expMap (rmMoebiusMap 1 (D.γ h) τ₂ z) := by
    have htr : ∀ {ηa ηb : Spec (.of ℂ) ⟶ Spec (.of K)} (_ : ηa = ηb)
        (ha1 : ηa ≫ p₁ = X.ηU τ₂) (ha2 : ηa ≫ p₂ = X.ηU (D.γ h • τ₂))
        (hb1 : ηb ≫ p₁ = X.ηU τ₂) (hb2 : ηb ≫ p₂ = X.ηU (D.γ h • τ₂)),
        (∀ z, (X.u τ₂).expMap z ≫ AbelianScheme.toOverHom
          ((abelianBaseChangeCompIso (rmAbelianScheme X) p₁ ηa ≪≫ eqToIso (congrArg (rmAbelianScheme X).baseChange ha1)).inv ≫
            BoundaryFrame.baseChangeMap ηa (Q_K.π ≫ f_K) ≫
            (abelianBaseChangeCompIso (rmAbelianScheme X) p₂ ηa ≪≫ eqToIso (congrArg (rmAbelianScheme X).baseChange ha2)).hom) =
          (X.u (D.γ h • τ₂)).expMap (rmMoebiusMap 1 (D.γ h) τ₂ z)) →
        (∀ z, (X.u τ₂).expMap z ≫ AbelianScheme.toOverHom
          ((abelianBaseChangeCompIso (rmAbelianScheme X) p₁ ηb ≪≫ eqToIso (congrArg (rmAbelianScheme X).baseChange hb1)).inv ≫
            BoundaryFrame.baseChangeMap ηb (Q_K.π ≫ f_K) ≫
            (abelianBaseChangeCompIso (rmAbelianScheme X) p₂ ηb ≪≫ eqToIso (congrArg (rmAbelianScheme X).baseChange hb2)).hom) =
          (X.u (D.γ h • τ₂)).expMap (rmMoebiusMap 1 (D.γ h) τ₂ z)) := by
      intro _ _ hη _ _ _ _ hprev; subst hη; exact hprev
    exact htr hη₂_eq hp21' hp22' hp21 hp22 (by simpa only [heK_full_hom] using hres)
  intro z
  rw [← baseChange_pi_transport D h η₂ h21 h22 eK_ab Q_K ψ_K hψ_fac]
  exact hres' z

end OrbitHodgeLinInput

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
