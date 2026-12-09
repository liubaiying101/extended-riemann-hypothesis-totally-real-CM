module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitHodgeLinInput
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AutInvariance
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AutInvarianceCoprime
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.HodgeExtensionSpec
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.MoebiusKernel
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.TwistedPointBase
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma

/-!
# Per-Element Global Hodge Isomorphism Extension

Combines complex ideal isogenies (`ComplexIdealIsog`), `Aut(ℂ/K)`-invariance (`AutInvariance`),
and global Hodge extension (`exists_hodgeIso_extension_of_autInvariant_spec`) into
`exists_orbitElementHodgeExtension`: for each `h : G`, produces the descended
`Spec (.of K)`-isomorphism `eK_ab : Q_h|_{pK} ≅ A_h|_{pK}` and global Hodge isomorphism
`e_h : globalHodgeLine W A_h g ≅ globalHodgeLine W Q_h g` on all of `W`, matching
`rmMoebiusMap 1 (γ h) τ₁` at `η_W` and evaluating canonically at every generic complex point
`η' = specAlgMap alg' ≫ pK`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField Over TauCeti TauCeti.AlgebraicGeometry TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.Variety
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly

section FastBaseChangeHelpers

lemma abelianBaseChangeCompIso_hom_left_comp_bcFst {S₁ S₂ S₃ : Scheme.{0}}
    (A : AbelianScheme S₃) (f : S₂ ⟶ S₃) (g : S₁ ⟶ S₂) :
    (AbelianScheme.toOverHom (abelianBaseChangeCompIso A f g).hom).left ≫
        BoundaryFrame.bcFst A (g ≫ f) =
      BoundaryFrame.bcFst (A.baseChange f) g ≫ BoundaryFrame.bcFst A f := by
  dsimp only [abelianBaseChangeCompIso, Iso.symm_hom]
  erw [AbelianScheme.toOverHom_isoMk_inv]
  exact overPullbackComp_inv_left_comp_bcFst f g A

lemma abelianBaseChangeCompIso_inv_left_comp_bcFst {S₁ S₂ S₃ : Scheme.{0}}
    (A : AbelianScheme S₃) (f : S₂ ⟶ S₃) (g : S₁ ⟶ S₂) :
    (AbelianScheme.toOverHom (abelianBaseChangeCompIso A f g).inv).left ≫
        BoundaryFrame.bcFst (A.baseChange f) g ≫ BoundaryFrame.bcFst A f =
      BoundaryFrame.bcFst A (g ≫ f) := by
  have : IsIso (AbelianScheme.toOverHom (abelianBaseChangeCompIso A f g).hom).left :=
    (Over.forget _).map_isIso (AbelianScheme.toOverFunctor.map _)
  refine (cancel_epi (AbelianScheme.toOverHom (abelianBaseChangeCompIso A f g).hom).left).mp ?_
  rw [← Category.assoc, ← Over.comp_left, ← AbelianScheme.toOverHom_comp, Iso.hom_inv_id,
    AbelianScheme.toOverHom_id, Over.id_left, Category.id_comp]
  exact (abelianBaseChangeCompIso_hom_left_comp_bcFst A f g).symm

lemma abelianBaseChangeCompIso_eq_genericBaseChangeIso {W : Scheme.{0}} [IsIntegral W]
    {K : Type} [Field K] [Algebra K ℂ] (eSpec : Spec W.functionField ≅ Spec (.of K))
    (C : AbelianScheme W) :
    let pK := eSpec.inv ≫ genericPt W
    (AbelianScheme.toOverHom (abelianBaseChangeCompIso C pK (specAlgMap K ℂ)).hom).left =
      Descent.baseChangeMap (K := K) (L := ℂ) (genericFiberSpecKIso eSpec C).inv
        (by rw [genericFiberOver, genericFiberSpecKIso_inv_snd_assoc, Iso.inv_hom_id,
          Category.comp_id]; rfl) ≫
      (genericBaseChangeIso eSpec C).hom := by
  intro pK
  refine bc_hom_ext ?_ ?_
  · rw [abelianBaseChangeCompIso_hom_left_comp_bcFst]
    change _ = (Descent.baseChangeMap (K := K) (L := ℂ) (genericFiberSpecKIso eSpec C).inv _ ≫
        (genericBaseChangeIso eSpec C).hom) ≫ BoundaryFrame.bcFst C (genericComplexPt eSpec)
    rw [Category.assoc, genericBaseChangeIso_hom_fst, Descent.baseChangeMap_fst_assoc,
      genericFiberSpecKIso_inv_fst]; rfl
  · change (AbelianScheme.toOverHom (abelianBaseChangeCompIso C pK (specAlgMap K ℂ)).hom).left ≫
        BoundaryFrame.bcSnd C (genericComplexPt eSpec) =
      (Descent.baseChangeMap (K := K) (L := ℂ) (genericFiberSpecKIso eSpec C).inv _ ≫
        (genericBaseChangeIso eSpec C).hom) ≫ BoundaryFrame.bcSnd C (genericComplexPt eSpec)
    rw [show (AbelianScheme.toOverHom (abelianBaseChangeCompIso C pK (specAlgMap K ℂ)).hom).left ≫
        BoundaryFrame.bcSnd C (genericComplexPt eSpec) =
        BoundaryFrame.bcSnd (C.baseChange pK) (specAlgMap K ℂ) from Over.w _,
      Category.assoc, genericBaseChangeIso_hom_snd, Descent.baseChangeMap_snd]

lemma abelianBaseChangeCompIso_double_eq {S₁ S₂ S₃ S₄ : Scheme.{0}} (A : AbelianScheme S₄)
    (u₀ : S₃ ⟶ S₄) (f : S₂ ⟶ S₃) (η : S₁ ⟶ S₂) {q : S₁ ⟶ S₄}
    (hq : (η ≫ f) ≫ u₀ = q) (hq' : η ≫ (f ≫ u₀) = q) :
    BoundaryFrame.baseChangeMap η (abelianBaseChangeCompIso A u₀ f).inv ≫
        (abelianBaseChangeCompIso (A.baseChange u₀) f η ≪≫
          abelianBaseChangeCompIso A u₀ (η ≫ f) ≪≫
          eqToIso (congrArg A.baseChange hq)).hom =
      (abelianBaseChangeCompIso A (f ≫ u₀) η ≪≫
        eqToIso (congrArg A.baseChange hq')).hom := by
  have heq_bcFst : ∀ {q₁ q₂ : S₁ ⟶ S₄} (h : q₁ = q₂),
      (AbelianScheme.toOverHom (eqToIso (congrArg A.baseChange h)).hom).left ≫
        BoundaryFrame.bcFst A q₂ = BoundaryFrame.bcFst A q₁ := by
    intro q₁ q₂ h; subst h; exact Category.id_comp _
  apply AbelianScheme.toOverHom_injective; apply Over.OverMorphism.ext
  refine bc_hom_ext ?_ ?_
  · simp only [Iso.trans_hom, AbelianScheme.toOverHom_comp, Over.comp_left, Category.assoc]
    rw [heq_bcFst hq, heq_bcFst hq', abelianBaseChangeCompIso_hom_left_comp_bcFst A u₀ (η ≫ f),
      ← Category.assoc _ (BoundaryFrame.bcFst (A.baseChange u₀) (η ≫ f)),
      abelianBaseChangeCompIso_hom_left_comp_bcFst (A.baseChange u₀) f η, Category.assoc,
      ← Category.assoc _ (BoundaryFrame.bcFst ((A.baseChange u₀).baseChange f) η),
      baseChangeMap_left_comp_bcFst, Category.assoc,
      abelianBaseChangeCompIso_inv_left_comp_bcFst A u₀ f,
      abelianBaseChangeCompIso_hom_left_comp_bcFst A (f ≫ u₀) η]
  · exact (Over.w (AbelianScheme.toOverHom _)).trans (Over.w (AbelianScheme.toOverHom _)).symm

lemma abelianBaseChangeCompIso_inv_comp_genericFiberSpecKIso {W : Scheme.{0}} [IsIntegral W]
    {K : Type} [Field K] (eSpec : Spec W.functionField ≅ Spec (.of K))
    (C : AbelianScheme W) (η₂ : Spec (.of ℂ) ⟶ Spec (.of K)) :
    let pK := eSpec.inv ≫ genericPt W
    let η' := η₂ ≫ pK
    let q' := η₂ ≫ eSpec.inv
    have hq' : q' ≫ genericPt W = η' := by dsimp only [q', η', pK]; rw [Category.assoc]
    (AbelianScheme.toOverHom (abelianBaseChangeCompIso C pK η₂).inv).left ≫
        BoundaryFrame.bcFst (C.baseChange pK) η₂ ≫ (genericFiberSpecKIso eSpec C).inv =
      pullback.lift (BoundaryFrame.bcFst C η') (BoundaryFrame.bcSnd C η' ≫ q')
        (by rw [Category.assoc, hq']; exact pullback.condition) := by
  intro pK η' q' hq'
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, Category.assoc, genericFiberSpecKIso_inv_fst,
      abelianBaseChangeCompIso_inv_left_comp_bcFst]
  · rw [pullback.lift_snd, Category.assoc, Category.assoc, genericFiberSpecKIso_inv_snd,
      ← Category.assoc (BoundaryFrame.bcFst ..),
      show BoundaryFrame.bcFst (C.baseChange pK) η₂ ≫ BoundaryFrame.bcSnd C pK =
          BoundaryFrame.bcSnd (C.baseChange pK) η₂ ≫ η₂ from pullback.condition,
      Category.assoc, ← Category.assoc _ (BoundaryFrame.bcSnd ..),
      show (AbelianScheme.toOverHom (abelianBaseChangeCompIso C pK η₂).inv).left ≫
          BoundaryFrame.bcSnd (C.baseChange pK) η₂ = BoundaryFrame.bcSnd C η' from Over.w _]

end FastBaseChangeHelpers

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

/-- **Per-element global Hodge extension:** for each `h : G`, combines Stage 1 (`ComplexIdealIsog`),
Stage 2a (`AutInvariance`), and Stages 2b+3 (`exists_hodgeIso_extension_of_autInvariant_spec`) to
produce a descended `Spec (.of K)`-isomorphism `eK_ab : Q_h|_{pK} ≅ A_h|_{pK}` and a global Hodge
isomorphism `e_h : globalHodgeLine W A_h g ≅ globalHodgeLine W Q_h g` on ALL of `W`, matching
`rmMoebiusMap 1 (γ h) τ₁` at `η_W` and evaluating canonically at every generic complex point
`η' = specAlgMap alg' ≫ pK`. -/
theorem exists_orbitElementHodgeExtension
    (D : OrbitHodgeLinInput P he hn hr hr3 hpad i 𝔫 hT X u₀ σW eSpec) (h : G) :
    ∃ (eK_ab : (D.Q h).quotient.baseChange D.pK ≅ (D.A_h h).baseChange D.pK)
      (e_h : globalHodgeLine W (D.A_h h) D.g ≅ globalHodgeLine W (D.Q h).quotient D.g),
      (let eA₀ := abelianBaseChangeCompIso (rmAbelianScheme X) u₀ D.η_W ≪≫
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
            (X.u (D.γ h • D.τ₁)).expMap (rmMoebiusMap 1 (D.γ h) D.τ₁ z)) ∧
      (∀ (η₂ : Spec (.of ℂ) ⟶ Spec (.of K)),
        let η' := η₂ ≫ D.pK
        let e_η' : (D.Q h).quotient.baseChange η' ≅ (D.A_h h).baseChange η' :=
          (abelianBaseChangeCompIso (D.Q h).quotient D.pK η₂).symm ≪≫
            (AbelianScheme.baseChangeFunctor η₂).mapIso eK_ab ≪≫
            abelianBaseChangeCompIso (D.A_h h) D.pK η₂
        have := smooth_baseChange (D.A_h h) D.g η'
        have := smooth_baseChange (D.Q h).quotient D.g η'
        have : Etale (AbelianScheme.toOverHom e_η'.hom).left := isIso_toOverHom_of_isIso e_η'.hom
        (globalHodgeLineBaseChangeIso η' (D.A_h h) D.g).hom ≫
            (hodgeIso_of_etaleIsog (Spec (.of ℂ)) D.g e_η'.hom).hom =
          (InvertibleSheaf.pullback η').map e_h.hom ≫
            (globalHodgeLineBaseChangeIso η' (D.Q h).quotient D.g).hom) := by
  let f_h : W ⟶ W := (σW h⁻¹).asIso.hom
  let u_h : W ⟶ X.U_ab.toScheme := f_h ≫ u₀
  have hη_uh : D.η_W ≫ u_h = X.ηU (D.γ h • D.τ₁) := by
    dsimp only [u_h]; rw [← Category.assoc]; exact D.hη_act h
  obtain ⟨φ, φ_d, hM, hφ_add, -, -, -, hφ_exp, -, hl, hr_d, hker⟩ :=
    exists_rm_moebius_ideal_isogeny (hr3 := hr3) hpad hT X (D.hγ_plus h) (D.h𝔞_ne h) (D.hlat h) D.τ₁
  let _ : New.IsAdditive φ := hφ_add
  obtain ⟨e_Q, he_Q⟩ := exists_abelianIso_idealQuotient_fieldBaseChange_complex X u₀ D.η_W
    D.hη₀ (D.Q h) φ φ_d hM hl hr_d hker
  let e_uh : D.A_h h ≅ (rmAbelianScheme X).baseChange u_h :=
    abelianBaseChangeCompIso (rmAbelianScheme X) u₀ f_h
  let eA₂_uh : ((rmAbelianScheme X).baseChange u_h).baseChange D.η_W ≅
      (rmAbelianScheme X).baseChange (X.ηU (D.γ h • D.τ₁)) :=
    abelianBaseChangeCompIso (rmAbelianScheme X) u_h D.η_W ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange hη_uh)
  let eℂ_uh : (D.Q h).quotient.baseChange D.η_W ≅ ((rmAbelianScheme X).baseChange u_h).baseChange D.η_W :=
    e_Q ≪≫ eA₂_uh.symm
  let eℂ : (D.Q h).quotient.baseChange D.η_W ≅ (D.A_h h).baseChange D.η_W :=
    eℂ_uh ≪≫ (AbelianScheme.baseChangeFunctor D.η_W).mapIso e_uh.symm
  have heℂ_aut (σ : ℂ ≃ₐ[K] ℂ) :
      semilinearFiberAut (D.Q h).quotient (autSpec_comp_genericComplexPt eSpec σ) ≫
          (AbelianScheme.toOverHom eℂ.hom).left =
        (AbelianScheme.toOverHom eℂ.hom).left ≫
          semilinearFiberAut (D.A_h h) (autSpec_comp_genericComplexPt eSpec σ) := by
    let p₁_K : Spec (.of K) ⟶ X.U_ab.toScheme := D.pK ≫ u₀
    have hp₁ : specAlgMap K ℂ ≫ p₁_K = X.ηU D.τ₁ := by
      dsimp only [p₁_K]; rw [← Category.assoc]; exact D.hη₀
    have hσ₂ : New.specMap σ.toRingHom ≫ X.ηU (D.γ h • D.τ₁) = X.ηU (D.γ h • D.τ₁) := by
      rw [← hη_uh, ← Category.assoc, autSpec_comp_genericComplexPt eSpec σ]
    have hφ_comm := fiberMap_comm_rm_moebius_isogeny (hr3 := hr3) hpad hT X p₁_K (D.hγ_plus h)
      (D.h𝔞_ne h) (D.hlat h) hp₁ σ hσ₂ φ hφ_exp
    have hfac_uh : BoundaryFrame.baseChangeMap D.η_W (D.Q h).π ≫ eℂ_uh.hom ≫ eA₂_uh.hom =
        BoundaryFrame.baseChangeMap D.η_W (D.Q h).π ≫ e_Q.hom := by
      simp only [eℂ_uh, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have haut_uh := autInvariant_idealQuotient_iso X u₀ u_h D.η_W D.hη₀ hη_uh (D.Q h) eℂ_uh φ
      (by dsimp only; rw [hfac_uh]; exact he_Q)
      (autSpec_comp_genericComplexPt eSpec σ) hφ_comm
    have hinv_comm := semilinearFiberAut_comp_baseChangeMap e_uh.inv (autSpec_comp_genericComplexPt eSpec σ)
    have hcomp_eℂ : (AbelianScheme.toOverHom eℂ.hom).left =
        (AbelianScheme.toOverHom eℂ_uh.hom).left ≫
          (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap D.η_W e_uh.inv)).left := by
      change (AbelianScheme.toOverHom (eℂ_uh.hom ≫ BoundaryFrame.baseChangeMap D.η_W e_uh.inv)).left = _
      rw [AbelianScheme.toOverHom_comp, Over.comp_left]
    rw [hcomp_eℂ, ← Category.assoc, haut_uh, Category.assoc, hinv_comm, ← Category.assoc]
  obtain ⟨eK, heK_snd, e_h, heK_bc, he_eval⟩ := exists_hodgeIso_extension_of_autInvariant_spec
    eSpec (D.A_h h) (D.Q h).quotient D.g eℂ heℂ_aut
  let eK_pK_sch : ((D.Q h).quotient.baseChange D.pK).toScheme ≅ ((D.A_h h).baseChange D.pK).toScheme :=
    (genericFiberSpecKIso eSpec (D.Q h).quotient).symm ≪≫ eK ≪≫ genericFiberSpecKIso eSpec (D.A_h h)
  have heK_pK_snd : eK_pK_sch.hom ≫ ((D.A_h h).baseChange D.pK).toOver.hom =
      ((D.Q h).quotient.baseChange D.pK).toOver.hom := by
    change ((genericFiberSpecKIso eSpec (D.Q h).quotient).inv ≫ eK.hom ≫
        (genericFiberSpecKIso eSpec (D.A_h h)).hom) ≫ BoundaryFrame.bcSnd (D.A_h h) D.pK =
      BoundaryFrame.bcSnd (D.Q h).quotient D.pK
    rw [Category.assoc, Category.assoc, genericFiberSpecKIso_hom_bcSnd]
    dsimp only [genericFiberOver]
    rw [← Category.assoc eK.hom, heK_snd, genericFiberSpecKIso_inv_snd_assoc,
      Iso.inv_hom_id, Category.comp_id]
  let eℂ_pK : ((D.Q h).quotient.baseChange D.pK).baseChange (specAlgMap K ℂ) ≅
      ((D.A_h h).baseChange D.pK).baseChange (specAlgMap K ℂ) :=
    abelianBaseChangeCompIso (D.Q h).quotient D.pK (specAlgMap K ℂ) ≪≫ eℂ ≪≫
      (abelianBaseChangeCompIso (D.A_h h) D.pK (specAlgMap K ℂ)).symm
  have heK_pK_bc : Descent.baseChangeMap (K := K) (L := ℂ) eK_pK_sch.hom heK_pK_snd =
      (AbelianScheme.toOverHom eℂ_pK.hom).left := by
    have hinvQ_over : (genericFiberSpecKIso eSpec (D.Q h).quotient).inv ≫
        genericFiberOver eSpec (D.Q h).quotient = ((D.Q h).quotient.baseChange D.pK).toOver.hom := by
      dsimp only [genericFiberOver]
      rw [genericFiberSpecKIso_inv_snd_assoc, Iso.inv_hom_id, Category.comp_id]; rfl
    have heK_over : eK.hom ≫ genericFiberOver eSpec (D.A_h h) =
        genericFiberOver eSpec (D.Q h).quotient :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ eSpec.hom) heK_snd)
    have hcomp_over : (eK.hom ≫ (genericFiberSpecKIso eSpec (D.A_h h)).hom) ≫
        ((D.A_h h).baseChange D.pK).toOver.hom = genericFiberOver eSpec (D.Q h).quotient := by
      change (eK.hom ≫ (genericFiberSpecKIso eSpec (D.A_h h)).hom) ≫ BoundaryFrame.bcSnd (D.A_h h) D.pK = _
      rw [Category.assoc, genericFiberSpecKIso_hom_bcSnd, heK_over]
    have hstep1 := Descent.baseChangeMap_comp (K := K) (L := ℂ)
      (genericFiberSpecKIso eSpec (D.Q h).quotient).inv hinvQ_over
      (eK.hom ≫ (genericFiberSpecKIso eSpec (D.A_h h)).hom) hcomp_over
    have hstep2 := Descent.baseChangeMap_comp (K := K) (L := ℂ)
      eK.hom heK_over
      (genericFiberSpecKIso eSpec (D.A_h h)).hom (genericFiberSpecKIso_hom_bcSnd eSpec (D.A_h h))
    have hinv_A : (genericBaseChangeIso eSpec (D.A_h h)).inv ≫
        Descent.baseChangeMap (K := K) (L := ℂ) (genericFiberSpecKIso eSpec (D.A_h h)).hom
          (genericFiberSpecKIso_hom_bcSnd eSpec (D.A_h h)) =
        (AbelianScheme.toOverHom (abelianBaseChangeCompIso (D.A_h h) D.pK (specAlgMap K ℂ)).inv).left := by
      have : IsIso (AbelianScheme.toOverHom (abelianBaseChangeCompIso (D.A_h h) D.pK (specAlgMap K ℂ)).hom).left :=
        (Over.forget _).map_isIso (AbelianScheme.toOverFunctor.map _)
      refine (cancel_epi (AbelianScheme.toOverHom (abelianBaseChangeCompIso (D.A_h h) D.pK (specAlgMap K ℂ)).hom).left).mp ?_
      have hL : (AbelianScheme.toOverHom (abelianBaseChangeCompIso (D.A_h h) D.pK (specAlgMap K ℂ)).hom).left ≫
            (genericBaseChangeIso eSpec (D.A_h h)).inv ≫
            Descent.baseChangeMap (K := K) (L := ℂ) (genericFiberSpecKIso eSpec (D.A_h h)).hom
              (genericFiberSpecKIso_hom_bcSnd eSpec (D.A_h h)) = 𝟙 _ := by
        rw [abelianBaseChangeCompIso_eq_genericBaseChangeIso eSpec (D.A_h h)]
        change (Descent.baseChangeMap (K := K) (L := ℂ) (genericFiberSpecKIso eSpec (D.A_h h)).inv _ ≫
            (genericBaseChangeIso eSpec (D.A_h h)).hom) ≫
            (genericBaseChangeIso eSpec (D.A_h h)).inv ≫
            Descent.baseChangeMap (K := K) (L := ℂ) (genericFiberSpecKIso eSpec (D.A_h h)).hom _ = 𝟙 _
        rw [Category.assoc, Iso.hom_inv_id_assoc]
        apply pullback.hom_ext
        · simp [Descent.baseChangeMap, Category.assoc]
        · simp [Descent.baseChangeMap, Category.assoc]
      have hR : (AbelianScheme.toOverHom (abelianBaseChangeCompIso (D.A_h h) D.pK (specAlgMap K ℂ)).hom).left ≫
            (AbelianScheme.toOverHom (abelianBaseChangeCompIso (D.A_h h) D.pK (specAlgMap K ℂ)).inv).left = 𝟙 _ :=
        (show _ = (AbelianScheme.toOverHom _ ≫ AbelianScheme.toOverHom _).left from rfl).trans
          (by rw [← AbelianScheme.toOverHom_comp, Iso.hom_inv_id, AbelianScheme.toOverHom_id]; rfl)
      exact hL.trans hR.symm
    have hsplit : Descent.baseChangeMap (K := K) (L := ℂ) eK_pK_sch.hom heK_pK_snd =
        Descent.baseChangeMap (K := K) (L := ℂ) (genericFiberSpecKIso eSpec (D.Q h).quotient).inv hinvQ_over ≫
          Descent.baseChangeMap (K := K) (L := ℂ) eK.hom heK_over ≫
          Descent.baseChangeMap (K := K) (L := ℂ) (genericFiberSpecKIso eSpec (D.A_h h)).hom
            (genericFiberSpecKIso_hom_bcSnd eSpec (D.A_h h)) := by
      have h0 : Descent.baseChangeMap (K := K) (L := ℂ) eK_pK_sch.hom heK_pK_snd =
          Descent.baseChangeMap (K := K) (L := ℂ)
            ((genericFiberSpecKIso eSpec (D.Q h).quotient).inv ≫
              eK.hom ≫ (genericFiberSpecKIso eSpec (D.A_h h)).hom)
            (by rw [Category.assoc, hcomp_over]; exact hinvQ_over) := by
        congr 1
      exact h0.trans (hstep1.symm.trans (congrArg (_ ≫ ·) hstep2.symm))
    have hQ : Descent.baseChangeMap (K := K) (L := ℂ) (genericFiberSpecKIso eSpec (D.Q h).quotient).inv hinvQ_over ≫
        (genericBaseChangeIso eSpec (D.Q h).quotient).hom =
        (AbelianScheme.toOverHom (abelianBaseChangeCompIso (D.Q h).quotient D.pK (specAlgMap K ℂ)).hom).left :=
      (abelianBaseChangeCompIso_eq_genericBaseChangeIso eSpec (D.Q h).quotient).symm
    rw [hsplit, heK_bc]
    simp only [Category.assoc]
    rw [← Category.assoc _ (genericBaseChangeIso eSpec (D.Q h).quotient).hom, hQ, hinv_A]
    rfl
  let eK_ab : (D.Q h).quotient.baseChange D.pK ≅ (D.A_h h).baseChange D.pK :=
    abelianIso_of_schemeIso_baseChange eK_pK_sch heK_pK_snd eℂ_pK heK_pK_bc
  have heK_ab_bc : (AbelianScheme.baseChangeFunctor (specAlgMap K ℂ)).mapIso eK_ab = eℂ_pK := by
    apply Iso.ext; apply AbelianScheme.toOverHom_injective; apply Over.OverMorphism.ext
    have hleft : (AbelianScheme.toOverHom eK_ab.hom).left = eK_pK_sch.hom :=
      abelianIso_of_schemeIso_baseChange_hom_left ..
    have hl : (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap (specAlgMap K ℂ) eK_ab.hom)).left =
        Descent.baseChangeMap (K := K) (L := ℂ) eK_pK_sch.hom heK_pK_snd := by
      apply pullback.hom_ext
      · exact (pullback.lift_fst ..).trans
          ((congrArg (_ ≫ ·) hleft).trans (pullback.lift_fst ..).symm)
      · exact (pullback.lift_snd ..).trans (pullback.lift_snd ..).symm
    exact hl.trans heK_pK_bc
  refine ⟨eK_ab, e_h, ?_, ?_⟩
  · intro eA₀ eA_h eℂ' z
    have heℂ'_eq : eℂ'.hom = eℂ.hom := by
      let cQ := abelianBaseChangeCompIso (D.Q h).quotient D.pK (specAlgMap K ℂ)
      let cA := abelianBaseChangeCompIso (D.A_h h) D.pK (specAlgMap K ℂ)
      change cQ.inv ≫ ((AbelianScheme.baseChangeFunctor (specAlgMap K ℂ)).mapIso eK_ab).hom ≫
        cA.hom = eℂ.hom
      rw [heK_ab_bc]
      let eℂ0 : (D.Q h).quotient.baseChange (specAlgMap K ℂ ≫ D.pK) ⟶
          (D.A_h h).baseChange (specAlgMap K ℂ ≫ D.pK) := eℂ.hom
      change cQ.inv ≫ ((cQ.hom ≫ eℂ0 ≫ cA.inv) ≫ cA.hom) = eℂ0
      rw [Category.assoc cQ.hom, Category.assoc eℂ0, cA.inv_hom_id, Category.comp_id]
      exact cQ.inv_hom_id_assoc eℂ0
    have hcomp_uh : eℂ.hom ≫ eA_h.hom = e_Q.hom := by
      have h1 : eℂ.hom ≫ eA_h.hom =
          eℂ_uh.hom ≫ BoundaryFrame.baseChangeMap D.η_W e_uh.inv ≫ eA_h.hom := Category.assoc ..
      rw [h1, abelianBaseChangeCompIso_double_eq (rmAbelianScheme X) u₀ f_h D.η_W (D.hη_act h) hη_uh]
      change (e_Q.hom ≫ eA₂_uh.inv) ≫ eA₂_uh.hom = e_Q.hom
      rw [Category.assoc, eA₂_uh.inv_hom_id, Category.comp_id]
    have hmap : AbelianScheme.toOverHom
          (eA₀.inv ≫ BoundaryFrame.baseChangeMap D.η_W (D.Q h).π ≫ eℂ'.hom ≫ eA_h.hom) = φ := by
      have hinner : BoundaryFrame.baseChangeMap D.η_W (D.Q h).π ≫ eℂ'.hom ≫ eA_h.hom =
          BoundaryFrame.baseChangeMap D.η_W (D.Q h).π ≫ e_Q.hom :=
        congrArg (BoundaryFrame.baseChangeMap D.η_W (D.Q h).π ≫ ·)
          ((congrArg (· ≫ eA_h.hom) heℂ'_eq).trans hcomp_uh)
      rw [hinner, AbelianScheme.toOverHom_comp, he_Q]
      let g₁ : X.fiber (X.ηU D.τ₁) ⟶ (D.A₀.baseChange D.η_W).toOver := AbelianScheme.toOverHom eA₀.inv
      let g₂ : (D.A₀.baseChange D.η_W).toOver ⟶ X.fiber (X.ηU D.τ₁) := AbelianScheme.toOverHom eA₀.hom
      have h12 : g₁ ≫ g₂ = 𝟙 (X.fiber (X.ηU D.τ₁)) := by
        change AbelianScheme.toOverHom eA₀.inv ≫ AbelianScheme.toOverHom eA₀.hom = _
        rw [← AbelianScheme.toOverHom_comp, eA₀.inv_hom_id, AbelianScheme.toOverHom_id]; rfl
      change g₁ ≫ (g₂ ≫ φ) = φ
      rw [← Category.assoc, h12, Category.id_comp]
    rw [hmap]; exact hφ_exp z
  · intro η₂ η' e_η' _ _ _
    let q' : Spec (.of ℂ) ⟶ Spec W.functionField := η₂ ≫ eSpec.inv
    have hq' : q' ≫ genericPt W = η' := by dsimp only [q', η', pK]; rw [Category.assoc]
    refine he_eval q' hq' e_η' ?_
    have he_η'_hom : e_η'.hom =
        (abelianBaseChangeCompIso (D.Q h).quotient D.pK η₂).inv ≫
          BoundaryFrame.baseChangeMap η₂ eK_ab.hom ≫
          (abelianBaseChangeCompIso (D.A_h h) D.pK η₂).hom := rfl
    rw [he_η'_hom, AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_comp,
      Over.comp_left, Over.comp_left, Category.assoc, Category.assoc,
      abelianBaseChangeCompIso_hom_left_comp_bcFst (D.A_h h) D.pK η₂,
      ← Category.assoc _ (BoundaryFrame.bcFst ((D.A_h h).baseChange D.pK) η₂),
      baseChangeMap_left_comp_bcFst, Category.assoc, abelianIso_of_schemeIso_baseChange_hom_left]
    dsimp only [eK_pK_sch, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, Category.assoc, genericFiberSpecKIso_hom_bcFst]
    have hmid := abelianBaseChangeCompIso_inv_comp_genericFiberSpecKIso eSpec (D.Q h).quotient η₂
    exact (by simp only [Category.assoc] : _ =
      ((AbelianScheme.toOverHom (abelianBaseChangeCompIso (D.Q h).quotient D.pK η₂).inv).left ≫
        BoundaryFrame.bcFst ((D.Q h).quotient.baseChange D.pK) η₂ ≫
        (genericFiberSpecKIso eSpec (D.Q h).quotient).inv) ≫
        eK.hom ≫ pullback.fst (D.A_h h).toOver.hom (genericPt W)).trans
      (congrArg (· ≫ eK.hom ≫ pullback.fst (D.A_h h).toOver.hom (genericPt W)) hmid)

end OrbitHodgeLinInput

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
