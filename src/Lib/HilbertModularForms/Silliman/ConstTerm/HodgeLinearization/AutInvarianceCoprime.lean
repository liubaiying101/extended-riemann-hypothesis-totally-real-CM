module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeBaseChangeIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.BaseChangeSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.SemilinearConj
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaSectGrp
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.CoprimeRep
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.MoebiusKernel
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.QuotientComplex
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.QuotientComplexBase
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.RMConjugateRigidity
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.RMPolarizedRigidity
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.UniformisationLift
import Lib.Shimura.ArcExtension
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity

/-!
# Coprime `Aut(ℂ/K)`-Invariance of Complex RM Möbius Isogenies

1. `exists_abelianIso_idealQuotient_fieldBaseChange_complex`: lifts any complex Möbius fiber
   isogeny `φ` with kernel `A[𝔞]` to `Q.quotient.baseChange η ≅ (rmAbelianScheme X).baseChange (X.ηU τ')`.
2. `fiberMap_comm_rmSmul` & `fiberBundle_picClass_pull_fiberMap`: `X.fiberMap` commutes with
   `𝓞 F`-multiplication and fixes `(X.fiberBundle (X.ηU τ)).picClass`.
3. `fiberMap_comm_rm_moebius_isogeny_of_coprime`: when `(Ideal.absNorm 𝔟).Coprime (Nat.card (RMLevelIndex ...))`,
   proves `(X.fiberMap hσ_τ₁).left ≫ φ.left = φ.left ≫ (X.fiberMap hσ_τ₂).left` via
   `rm_iso_eq_sigma_conj_of_picPow_and_level`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti TauCeti.AlgebraicGeometry TauCeti.HilbertModular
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

section CoprimeAutInvariance

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P₀ p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {i : ℕ}
  [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}

/-- Lifts a complex fiber isogeny `φ : X.fiber (X.ηU τ) ⟶ X.fiber (X.ηU τ')` with exact kernel
`A[𝔞]` to `Q.quotient.baseChange η ≅ (rmAbelianScheme X).baseChange (X.ηU τ')`. -/
theorem exists_abelianIso_idealQuotient_fieldBaseChange_complex {hr1 : 1 < r}
    {C : RMLevelClosure P₀ he hn hr hr1 i ιO} (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C)
    {S : Scheme.{0}} (p : S ⟶ X.U_ab.toScheme) (η : Spec (.of ℂ) ⟶ S)
    {τ τ' : HilbertHalfSpace F} (hηp : η ≫ p = X.ηU τ)
    {g : ℕ} {𝔞 : Ideal (𝓞 F)} {h𝔞 : 𝔞 ≠ ⊥}
    {hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))}
    (Q : QuotientAbelianData g
      (idealTorsion ((rmAbelianScheme X).baseChange p)
        (rmActionBaseChange (rmActionOfConcreteFamily X) p) 𝔞 h𝔞 hN)
      ((rmAbelianScheme X).baseChange p)
      (idealTorsionι ((rmAbelianScheme X).baseChange p)
        (rmActionBaseChange (rmActionOfConcreteFamily X) p) 𝔞 h𝔞 hN))
    (φ : X.fiber (X.ηU τ) ⟶ X.fiber (X.ηU τ'))
    (φ_d : X.fiber (X.ηU τ') ⟶ X.fiber (X.ηU τ))
    [New.IsAdditive φ] {M : ℕ} (hM : M ≠ 0)
    (hφ_l : φ ≫ φ_d = M • 𝟙 (X.fiber (X.ηU τ)))
    (hφ_r : φ_d ≫ φ = M • 𝟙 (X.fiber (X.ηU τ')))
    (h_ker : ∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X.fiber (X.ηU τ),
      x ≫ φ = 0 ↔ ∀ a ∈ 𝔞, a • x = 0) :
    let eA : ((rmAbelianScheme X).baseChange p).baseChange η ≅
        (rmAbelianScheme X).baseChange (X.ηU τ) :=
      abelianBaseChangeCompIso (rmAbelianScheme X) p η ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange hηp)
    ∃ e : Q.quotient.baseChange η ≅ (rmAbelianScheme X).baseChange (X.ηU τ'),
      AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π ≫ e.hom) =
        AbelianScheme.toOverHom eA.hom ≫ φ := by
  intro eA
  let A_ℂ := ((rmAbelianScheme X).baseChange p).baseChange η
  let _ : AddGrpObj A_ℂ.toOver := abelianSchemeAddGrpObj A_ℂ
  let _ : IsCommAddMonObj A_ℂ.toOver := abelianSchemeIsCommAddMonObj A_ℂ
  let _ : AddGrpObj (Q.quotient.baseChange η).toOver := abelianSchemeAddGrpObj _
  let _ : IsCommAddMonObj (Q.quotient.baseChange η).toOver := abelianSchemeIsCommAddMonObj _
  let _ : AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := inferInstanceAs (AddObj (X.fiber _))
  let _ : AddObj ((rmAbelianScheme X).baseChange (X.ηU τ')).toOver := inferInstanceAs (AddObj (X.fiber _))
  let eA_over : A_ℂ.toOver ≅ X.fiber (X.ηU τ) := AbelianScheme.toOverFunctor.mapIso eA
  have : New.IsAdditive eA_over.hom :=
    isAdditive_toOverHom_of_mul_eq_add (A := A_ℂ) (Q := (rmAbelianScheme X).baseChange (X.ηU τ))
      rfl (rmAbelianScheme_baseChange_mul_eq_add X (X.ηU τ)) eA.hom
  have : New.IsAdditive eA_over.inv :=
    isAdditive_toOverHom_of_mul_eq_add (A := (rmAbelianScheme X).baseChange (X.ηU τ)) (Q := A_ℂ)
      (rmAbelianScheme_baseChange_mul_eq_add X (X.ηU τ)) rfl eA.inv
  let φA : A_ℂ.toOver ⟶ X.fiber (X.ηU τ') := eA_over.hom ≫ φ
  let φdA : X.fiber (X.ηU τ') ⟶ A_ℂ.toOver := φ_d ≫ eA_over.inv
  have : New.IsAdditive φA := isAdditive_comp eA_over.hom φ
  have heA_rm (a : 𝓞 F) :
      (rmActionBaseChange (rmActionBaseChange (rmActionOfConcreteFamily X) p) η).act a ≫ eA.hom =
        eA.hom ≫ (rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ)).act a := by
    have hcomp : ∀ {q : Spec (.of ℂ) ⟶ X.U_ab.toScheme} (hq : η ≫ p = q),
        let eq_iso := abelianBaseChangeCompIso (rmAbelianScheme X) p η ≪≫
          eqToIso (congrArg (rmAbelianScheme X).baseChange hq)
        (rmActionBaseChange (rmActionBaseChange (rmActionOfConcreteFamily X) p) η).act a ≫
            eq_iso.hom =
          eq_iso.hom ≫ (rmActionBaseChange (rmActionOfConcreteFamily X) q).act a := by
      intro q hq; subst hq
      simpa only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id] using
        abelianBaseChangeCompIso_rmAct (rmAbelianScheme X) (rmActionOfConcreteFamily X) p η a
    exact hcomp hηp
  obtain ⟨ψ, hψ_add, hψ_fac⟩ := exists_iso_of_complex_isogeny_same_kernel (A' := A_ℂ)
    (Q := Q.quotient.baseChange η) rfl
    (BoundaryFrame.baseChangeMap η Q.π) (BoundaryFrame.baseChangeMap η (quotientDual Q))
    (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞)
    (toOverHom_baseChangeMap_pi_comp_quotientDual η Q)
    (toOverHom_baseChangeMap_quotientDual_comp_pi η Q)
    φA φdA hM
    (by
      dsimp only [φA, φdA]
      rw [Category.assoc, ← Category.assoc φ, hφ_l, ← Category.assoc eA_over.hom,
        AddMonObj.comp_nsmul, AddMonObj.nsmul_comp, Category.comp_id, eA_over.hom_inv_id])
    (by
      dsimp only [φA, φdA]
      rw [Category.assoc, ← Category.assoc eA_over.inv, eA_over.inv_hom_id, Category.id_comp, hφ_r])
    (fun x ↦ by
      rw [baseChangeMap_quotient_kernel_point_iff η Q x, show x ≫ φA =
        (x ≫ eA_over.hom) ≫ φ from (Category.assoc ..).symm, h_ker]
      refine forall₂_congr fun a _ ↦ ?_
      have heA_inj : ∀ y : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A_ℂ.toOver,
          y = 1 ↔ y ≫ eA_over.hom = 0 := fun y ↦ by
        rw [point_one_eq_zero_of_mul_eq_add (A := A_ℂ) rfl]
        refine ⟨fun h ↦ by rw [h]; exact AddMonObj.zero_comp eA_over.hom, fun h ↦ ?_⟩
        have h' := congrArg (· ≫ eA_over.inv) h
        rw [Category.assoc, eA_over.hom_inv_id, Category.comp_id, AddMonObj.zero_comp] at h'
        exact h'
      rw [heA_inj]
      have hrm : (x ≫ AbelianScheme.toOverHom
            ((rmActionBaseChange (rmActionBaseChange (rmActionOfConcreteFamily X) p) η).act a)) ≫
            eA_over.hom = a • (x ≫ eA_over.hom) := by
        have h1 := congrArg AbelianScheme.toOverHom (heA_rm a)
        rw [AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_comp] at h1
        rw [Category.assoc]
        change x ≫ (AbelianScheme.toOverHom
            ((rmActionBaseChange (rmActionBaseChange (rmActionOfConcreteFamily X) p) η).act a) ≫
            AbelianScheme.toOverHom eA.hom) = _
        rw [h1, ← Category.assoc]
        exact rmConcreteFamily_fiber_rmAct_eq_smul X (X.ηU τ) a (x ≫ eA_over.hom)
      rw [hrm])
  let ψ' : (Q.quotient.baseChange η).toOver ≅ ((rmAbelianScheme X).baseChange (X.ηU τ')).toOver := ψ
  let _ : New.IsAdditive ψ'.hom := hψ_add
  refine ⟨abelianSchemeIsoOfAdditiveIso rfl (rmAbelianScheme_baseChange_mul_eq_add X (X.ηU τ')) ψ', ?_⟩
  rw [AbelianScheme.toOverHom_comp]; erw [toOverHom_abelianSchemeIsoOfAdditiveIso_hom]; exact hψ_fac

lemma fiberMap_comm_rmSmul {hr1 : 1 < r} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C) (τ : HilbertHalfSpace F) {σ : ℂ ≃+* ℂ}
    (hσ : New.specMap σ.toRingHom ≫ X.ηU τ = X.ηU τ) (d : 𝓞 F) :
    ((X.fiberMap hσ).left : ((rmAbelianScheme X).baseChange (X.ηU τ)).toScheme ⟶
        ((rmAbelianScheme X).baseChange (X.ηU τ)).toScheme) ≫
      (d • 𝟙 (X.fiber (X.ηU τ))).left =
      (d • 𝟙 (X.fiber (X.ηU τ))).left ≫ (X.fiberMap hσ).left := by
  have hd : (d • 𝟙 (X.fiber (X.ηU τ))).left =
      (AbelianScheme.toOverHom ((rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ)).act d)).left :=
    (congrArg Over.Hom.left (rmConcreteFamily_fiber_rmAct_eq_smul X (X.ηU τ) d (𝟙 _))).symm.trans
      (Category.id_comp _)
  rw [hd, fiberMap_left_eq_semilinearFiberAut X τ hσ]
  exact semilinearFiberAut_comp_baseChangeMap ((rmActionOfConcreteFamily X).act d) hσ

lemma fiberBundle_picClass_pull_fiberMap {hr1 : 1 < r}
    {C : RMLevelClosure P₀ he hn hr hr1 i ιO} (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) {σ : ℂ ≃+* ℂ} (hσ : New.specMap σ.toRingHom ≫ X.ηU τ = X.ηU τ) :
    (X.fiberBundle (X.ηU τ)).picClass.pull (X.fiberMap hσ).left =
      (X.fiberBundle (X.ηU τ)).picClass :=
  (Pic.pull_picClass ..).symm.trans <| congrArg LineBundle.picClass <| by
    change (X.N_U.pull (X.toFamily (X.ηU τ)).left).pull (X.fiberMap hσ).left =
      X.N_U.pull (X.toFamily (X.ηU τ)).left
    rw [← LineBundle.pull_comp]
    exact congrArg X.N_U.pull
      ((isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).isPullback.lift_fst ..)

/-- **Coprime `Aut(ℂ/K)`-invariance of complex RM Möbius isogenies:** if `σ : ℂ ≃ₐ[K] ℂ` fixes
`X.ηU τ₁` and `X.ηU (γ' • τ₁)` and `(Ideal.absNorm 𝔟).Coprime (Nat.card (RMLevelIndex ...))`,
then the Möbius isogeny `φ` commutes with `X.fiberMap`. -/
theorem fiberMap_comm_rm_moebius_isogeny_of_coprime
    {hr3 : 3 ≤ r} (hpad : RMHasPadding F r 1) [Fintype (RMLevelIndex P₀ e (r * r * n))]
    [IsNoetherianRing O] (hT : IsUnit (Nat.card (RMLevelIndex P₀ e (r * r * n)) : O))
    {C : RMLevelClosure P₀ he hn hr (by omega) i ιO}
    (X : RMConcreteFamily P₀ he hn hr (by omega) i ιO C)
    {K : Type} [Field K] [Algebra K ℂ]
    (p₁ : Spec (.of K) ⟶ X.U_ab.toScheme)
    {γ' : GL (Fin 2) F} (hγ' : γ' ∈ GL2Plus F) {𝔟 : Ideal (𝓞 F)} (h𝔟 : 𝔟 ≠ ⊥)
    (hlat' : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ'⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔟 • polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F))
    (hcop : (Ideal.absNorm 𝔟).Coprime (Nat.card (RMLevelIndex P₀ e (r ^ i * (r * r * n)))))
    {τ₁ : HilbertHalfSpace F} (hp₁ : specAlgMap K ℂ ≫ p₁ = X.ηU τ₁)
    (σ : ℂ ≃ₐ[K] ℂ)
    (hσ₂ : New.specMap σ.toRingHom ≫ X.ηU (γ' • τ₁) = X.ηU (γ' • τ₁))
    (φ : X.fiber (X.ηU τ₁) ⟶ X.fiber (X.ηU (γ' • τ₁)))
    (hφ_exp : ∀ z : RMComplexSpace F,
      (X.u τ₁).expMap z ≫ φ = (X.u (γ' • τ₁)).expMap (rmMoebiusMap 1 γ' τ₁ z)) :
    have hσ₁ : New.specMap σ.toRingHom ≫ X.ηU τ₁ = X.ηU τ₁ := by
      rw [← hp₁, ← Category.assoc]; exact congrArg (· ≫ p₁) (autSpec_hom_specAlgMap σ)
    (X.fiberMap hσ₁).left ≫ φ.left = φ.left ≫ (X.fiberMap hσ₂).left := by
  intro hσ₁
  have : CharZero K := RingHom.charZero (algebraMap K ℂ)
  have hN_K : IsUnit ((Ideal.absNorm 𝔟 : ℕ) : Γ(Spec (.of K), ⊤)) :=
    isUnit_natCast_specField K (Ideal.absNorm_eq_zero_iff.not.mpr h𝔟)
  let g := Module.finrank ℚ F
  have : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
  let A₁_K := (rmAbelianScheme X).baseChange p₁
  have : SmoothOfRelativeDimension g A₁_K.toOver.hom := smooth_baseChange (rmAbelianScheme X) g p₁
  let Q_𝔟 := idealQuotient g A₁_K (rmActionBaseChange (rmActionOfConcreteFamily X) p₁)
    (rmConcreteFamilyFiberClosedInProjSpace X p₁) 𝔟 h𝔟 hN_K
  obtain ⟨φ₀, φ₀_d, hM0, hφ₀_add, -, -, -, hφ₀_exp, -, hl₀, hr₀, hker₀⟩ :=
    exists_rm_moebius_ideal_isogeny (hr3 := hr3) hpad hT X hγ' h𝔟 hlat' τ₁
  have hφ_eq : φ = φ₀ := by
    have hunit {Y : Over (Spec (.of ℂ))} (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y) :
        toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x := by
      apply Over.OverMorphism.ext; simp [ValuativeArc.genericPt]
    refine (isSeparatingFamily_atGeneric_of_surjective (X.u τ₁).surjective).hom_ext fun z ↦ ?_
    simp_rw [hunit]; rw [hφ_exp z, hφ₀_exp z]
  subst hφ_eq; let _ : New.IsAdditive φ := hφ₀_add
  let eA₁ : A₁_K.baseChange (specAlgMap K ℂ) ≅ (rmAbelianScheme X).baseChange (X.ηU τ₁) :=
    abelianBaseChangeCompIso (rmAbelianScheme X) p₁ (specAlgMap K ℂ) ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange hp₁)
  obtain ⟨e_𝔟, he_𝔟⟩ := exists_abelianIso_idealQuotient_fieldBaseChange_complex X p₁ (specAlgMap K ℂ)
    hp₁ Q_𝔟 φ φ₀_d hM0 hl₀ hr₀ hker₀
  let Q_ℂ := Q_𝔟.quotient.baseChange (specAlgMap K ℂ)
  let _ : AddGrpObj Q_ℂ.toOver := abelianSchemeAddGrpObj Q_ℂ
  let _ : IsCommAddMonObj Q_ℂ.toOver := abelianSchemeIsCommAddMonObj Q_ℂ
  have hσ_alg : New.specMap σ.toRingHom ≫ specAlgMap K ℂ = specAlgMap K ℂ :=
    autSpec_hom_specAlgMap σ
  let f₁ : Q_ℂ.toOver ≅ X.fiber (X.ηU (γ' • τ₁)) := AbelianScheme.toOverFunctor.mapIso e_𝔟
  let e_conj : Q_ℂ ≅ (rmAbelianScheme X).baseChange (X.ηU (γ' • τ₁)) :=
    semilinearConjIso Q_𝔟.quotient (rmAbelianScheme X) hσ_alg hσ₂ e_𝔟
  let f₂ : Q_ℂ.toOver ≅ X.fiber (X.ηU (γ' • τ₁)) := AbelianScheme.toOverFunctor.mapIso e_conj
  let _ : AddObj ((rmAbelianScheme X).baseChange (X.ηU (γ' • τ₁))).toOver :=
    (inferInstance : AddObj (X.fiber (X.ηU (γ' • τ₁))))
  have : New.IsAdditive f₁.hom :=
    isAdditive_toOverHom_of_mul_eq_add (A := Q_ℂ) rfl (rmAbelianScheme_baseChange_mul_eq_add X _) e_𝔟.hom
  have : New.IsAdditive f₂.hom :=
    isAdditive_toOverHom_of_mul_eq_add (A := Q_ℂ) rfl (rmAbelianScheme_baseChange_mul_eq_add X _) e_conj.hom
  let pB : (Over.map (New.specMap σ.toRingHom)).obj Q_ℂ.toOver ⟶ Q_ℂ.toOver :=
    Over.homMk (semilinearFiberAut Q_𝔟.quotient hσ_alg) <| by
      change semilinearFiberAut Q_𝔟.quotient hσ_alg ≫ BoundaryFrame.bcSnd Q_𝔟.quotient (specAlgMap K ℂ) = _
      exact semilinearFiberAut_snd Q_𝔟.quotient hσ_alg
  have hconj : f₂.hom.left ≫ (X.fiberMap hσ₂).left = pB.left ≫ f₁.hom.left := by
    have h1 : (AbelianScheme.toOverHom e_conj.hom).left ≫
        semilinearFiberAut (rmAbelianScheme X) hσ₂ =
        semilinearFiberAut Q_𝔟.quotient hσ_alg ≫ (AbelianScheme.toOverHom e_𝔟.hom).left := by
      rw [semilinearConjIso_hom_left, Category.assoc, Category.assoc,
        semilinearFiberAut_symm_comp (rmAbelianScheme X) hσ₂, Category.comp_id]
    have h2 : (X.fiberMap hσ₂).left = semilinearFiberAut (rmAbelianScheme X) hσ₂ :=
      fiberMap_left_eq_semilinearFiberAut X (γ' • τ₁) hσ₂
    exact (congrArg ((AbelianScheme.toOverHom e_conj.hom).left ≫ ·) h2).trans h1
  have hM : ∀ v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F),
      v ᵥ* (γ'⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) :=
    fun v hv ↦ Submodule.smul_le_right ((hlat' v).mp hv)
  obtain ⟨q, a, hq0, -, hpic_φ⟩ := exists_pic_relation_of_rm_moebius_isogeny (hr3 := hr3)
    hpad hT X hγ' hM τ₁ φ hφ₀_exp
  let K_pic : ℕ := (4 * q) * (Ideal.absNorm 𝔟) ^ 2
  have hK_pic : 0 < K_pic := by positivity
  let π_ℂ := BoundaryFrame.baseChangeMap (specAlgMap K ℂ) Q_𝔟.π
  let eA₁O : (A₁_K.baseChange (specAlgMap K ℂ)).toOver ⟶ X.fiber (X.ηU τ₁) :=
    AbelianScheme.toOverHom eA₁.hom
  have hfacO : AbelianScheme.toOverHom π_ℂ ≫ f₁.hom = eA₁O ≫ φ := by
    change AbelianScheme.toOverHom π_ℂ ≫ AbelianScheme.toOverHom e_𝔟.hom = _
    rw [← AbelianScheme.toOverHom_comp]; exact he_𝔟
  have hfacL : (AbelianScheme.toOverHom π_ℂ).left ≫ f₁.hom.left = eA₁O.left ≫ φ.left := by
    simpa only [Over.comp_left] using congrArg Over.Hom.left hfacO
  have h_pic_inv :
      (K_pic • (X.fiberBundle (X.ηU (γ' • τ₁))).picClass.pull f₁.hom.left).pull pB.left =
        K_pic • (X.fiberBundle (X.ηU (γ' • τ₁))).picClass.pull f₁.hom.left := by
    let π_dℂ := BoundaryFrame.baseChangeMap (specAlgMap K ℂ) (quotientDual Q_𝔟)
    let N₁ := (X.fiberBundle (X.ηU τ₁)).picClass
    let N₂ := (X.fiberBundle (X.ηU (γ' • τ₁))).picClass
    have hpar₂ : N₂.ParallelogramLaw := by
      let hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU (γ' • τ₁))
      intro _ x y
      simpa [N₂, hbc.atPoint_picClass_pull, map_add, map_sub, map_zero] using
        X.parallelogram (hbc.pointEquiv x) (hbc.pointEquiv y)
    have hpar_f₁ : (N₂.pull f₁.hom.left).ParallelogramLaw := fun T x y ↦ by
      have hat (z : T ⟶ Q_ℂ.toOver) : (N₂.pull f₁.hom.left).atPoint z = N₂.atPoint (z ≫ f₁.hom) := by
        simp only [Pic.atPoint, ← Pic.pull_comp, Over.comp_left]
      rw [hat (x + y), hat (x - y), hat 0, hat x, hat y, add_comp, AddGrpObj.sub_comp, AddMonObj.zero_comp]
      exact hpar₂ (x ≫ f₁.hom) (y ≫ f₁.hom)
    let m : Q_ℂ.toScheme ⟶ (X.fiber (X.ηU τ₁)).left := (AbelianScheme.toOverHom π_dℂ).left ≫ eA₁O.left
    have hm_eq : m ≫ φ.left = (Ideal.absNorm 𝔟 • 𝟙 Q_ℂ.toOver).left ≫ f₁.hom.left := by
      calc m ≫ φ.left
          = (AbelianScheme.toOverHom π_dℂ).left ≫ (eA₁O.left ≫ φ.left) := Category.assoc ..
        _ = (AbelianScheme.toOverHom π_dℂ).left ≫ ((AbelianScheme.toOverHom π_ℂ).left ≫ f₁.hom.left) := by
              rw [hfacL]
        _ = (AbelianScheme.toOverHom (π_dℂ ≫ π_ℂ)).left ≫ f₁.hom.left := by
              rw [AbelianScheme.toOverHom_comp, Over.comp_left, Category.assoc]
        _ = (Ideal.absNorm 𝔟 • 𝟙 Q_ℂ.toOver).left ≫ f₁.hom.left := by
              rw [toOverHom_baseChangeMap_quotientDual_comp_pi,
                point_zpow_nat_eq_nsmul_of_mul_eq_add (A := Q_ℂ) rfl]
    have hK_eq : K_pic • N₂.pull f₁.hom.left =
        (2 • N₁.pull ((a + 1) • 𝟙 (X.fiber (X.ηU τ₁))).left -
          2 • N₁.pull (a • 𝟙 (X.fiber (X.ηU τ₁))).left - 2 • N₁).pull m := by
      have hsub : (4 * q) • N₂.pull φ.left =
          2 • N₁.pull ((a + 1) • 𝟙 (X.fiber (X.ηU τ₁))).left -
            2 • N₁.pull (a • 𝟙 (X.fiber (X.ηU τ₁))).left - 2 • N₁ := by
        rw [sub_sub, eq_sub_iff_add_eq]
        simpa only [N₁, N₂, add_assoc] using hpic_φ
      have hpull := congrArg (Pic.pull m) hsub
      rw [map_nsmul, ← Pic.pull_comp, hm_eq, Pic.pull_comp,
        pull_nsmul_eq_sq_smul hpar_f₁ (Ideal.absNorm 𝔟), ← mul_smul] at hpull
      exact hpull
    have hpm : pB.left ≫ m = m ≫ (X.fiberMap hσ₁).left := by
      change semilinearFiberAut Q_𝔟.quotient hσ_alg ≫
          ((AbelianScheme.toOverHom π_dℂ).left ≫ (AbelianScheme.toOverHom eA₁.hom).left) =
        ((AbelianScheme.toOverHom π_dℂ).left ≫ (AbelianScheme.toOverHom eA₁.hom).left) ≫
          (X.fiberMap hσ₁).left
      rw [← Category.assoc, semilinearFiberAut_comp_baseChangeMap (quotientDual Q_𝔟) hσ_alg,
        Category.assoc, semilinearFiberAut_rmConcreteFamily_comp X p₁ (specAlgMap K ℂ) hp₁ hσ_alg]
      exact (Category.assoc ..).symm
    have hfix (d : 𝓞 F) :
        ((N₁.pull (d • 𝟙 (X.fiber (X.ηU τ₁))).left).pull m).pull pB.left =
          (N₁.pull (d • 𝟙 (X.fiber (X.ηU τ₁))).left).pull m :=
      calc ((N₁.pull (d • 𝟙 (X.fiber (X.ηU τ₁))).left).pull m).pull pB.left
          = (N₁.pull (d • 𝟙 (X.fiber (X.ηU τ₁))).left).pull (pB.left ≫ m) := (Pic.pull_comp ..).symm
        _ = (N₁.pull (d • 𝟙 (X.fiber (X.ηU τ₁))).left).pull (m ≫ (X.fiberMap hσ₁).left) := by
              rw [hpm]
        _ = ((N₁.pull (d • 𝟙 (X.fiber (X.ηU τ₁))).left).pull (X.fiberMap hσ₁).left).pull m :=
              Pic.pull_comp ..
        _ = (N₁.pull ((X.fiberMap hσ₁).left ≫ (d • 𝟙 (X.fiber (X.ηU τ₁))).left)).pull m :=
              congrArg (Pic.pull m) (Pic.pull_comp ..).symm
        _ = (N₁.pull ((d • 𝟙 (X.fiber (X.ηU τ₁))).left ≫ (X.fiberMap hσ₁).left)).pull m :=
              congrArg (fun k ↦ (N₁.pull k).pull m) (fiberMap_comm_rmSmul X τ₁ hσ₁ d)
        _ = ((N₁.pull (X.fiberMap hσ₁).left).pull (d • 𝟙 (X.fiber (X.ηU τ₁))).left).pull m :=
              congrArg (Pic.pull m) (Pic.pull_comp ..)
        _ = (N₁.pull (d • 𝟙 (X.fiber (X.ηU τ₁))).left).pull m :=
              congrArg (fun k ↦ (k.pull (d • 𝟙 (X.fiber (X.ηU τ₁))).left).pull m)
                (fiberBundle_picClass_pull_fiberMap X τ₁ hσ₁)
    have hfix1 : (N₁.pull m).pull pB.left = N₁.pull m := by
      rw [← Pic.pull_comp, hpm, Pic.pull_comp, fiberBundle_picClass_pull_fiberMap X τ₁ hσ₁]
    rw [hK_eq, map_sub, map_sub, map_sub, map_sub, map_nsmul, map_nsmul, map_nsmul, map_nsmul,
      map_nsmul, map_nsmul, hfix (a + 1), hfix a, hfix1]
  let pts : RMLevelIndex P₀ e (r ^ i * (r * r * n)) → (𝟙_ (Over (Spec (.of ℂ))) ⟶ Q_ℂ.toOver) :=
    fun ω ↦ baseChangeSection Q_𝔟.quotient (specAlgMap K ℂ)
      (rmConcreteFamilyFieldLevelSection X p₁ ω ≫ (AbelianScheme.toOverHom Q_𝔟.π).left)
      (by rw [Category.assoc, Over.w (AbelianScheme.toOverHom Q_𝔟.π),
        rmConcreteFamilyFieldLevelSection_comp X p₁ ω])
  have h_pts_inv : ∀ ω, (pts ω).left ≫ pB.left = New.specMap σ.toRingHom ≫ (pts ω).left :=
    fun ω ↦ semilinearFiberAut_section Q_𝔟.quotient hσ_alg _ _
  have hpts_eval (ω : RMLevelIndex P₀ e (r ^ i * (r * r * n))) :
      pts ω ≫ f₁.hom = X.fiberSections (X.ηU (γ' • τ₁))
        (rmLevelIndexMapOfMatrix P₀ e (r ^ i * (r * r * n)) (γ'⁻¹ : Matrix (Fin 2) (Fin 2) F) hM ω) := by
    have hpts_fac : pts ω = baseChangeSection A₁_K (specAlgMap K ℂ)
        (rmConcreteFamilyFieldLevelSection X p₁ ω) (rmConcreteFamilyFieldLevelSection_comp X p₁ ω) ≫
        AbelianScheme.toOverHom π_ℂ := by
      apply Over.OverMorphism.ext
      refine bc_hom_ext ?_ ?_
      · rw [baseChangeSection_fst, Over.comp_left, Category.assoc,
          show (AbelianScheme.toOverHom π_ℂ).left ≫
            BoundaryFrame.bcFst Q_𝔟.quotient (specAlgMap K ℂ) =
            BoundaryFrame.bcFst A₁_K (specAlgMap K ℂ) ≫ (AbelianScheme.toOverHom Q_𝔟.π).left from
            pullback.lift_fst ..,
          ← Category.assoc (baseChangeSection A₁_K ..).left, baseChangeSection_fst, Category.assoc]
      · rw [baseChangeSection_snd, Over.comp_left, Category.assoc,
          show (AbelianScheme.toOverHom π_ℂ).left ≫
            BoundaryFrame.bcSnd Q_𝔟.quotient (specAlgMap K ℂ) =
            BoundaryFrame.bcSnd A₁_K (specAlgMap K ℂ) from pullback.lift_snd ..,
          baseChangeSection_snd]
    have hsec : baseChangeSection A₁_K (specAlgMap K ℂ)
        (rmConcreteFamilyFieldLevelSection X p₁ ω) (rmConcreteFamilyFieldLevelSection_comp X p₁ ω) ≫
        eA₁O = X.fiberSections (X.ηU τ₁) ω :=
      baseChangeSection_rmConcreteFamilyFieldLevelSection X p₁ (specAlgMap K ℂ) hp₁ ω
    rw [hpts_fac, Category.assoc, hfacO, ← Category.assoc, hsec]
    exact fiberSections_comp_rm_moebius_isogeny X hγ' hM τ₁ φ hφ₀_exp ω
  have h_cover : ∀ ω : RMLevelIndex P₀ e (r * r * n),
      ∃ a : RMLevelIndex P₀ e (r ^ i * (r * r * n)),
        pts a ≫ f₁.hom = (X.u (γ' • τ₁)).expMap (rmLevelLift P₀ e (r * r * n) (γ' • τ₁) ω) := by
    intro ω
    obtain ⟨ω', hω'⟩ := rm_expMap_rmLevelLift_base_eq_fiberSection X (γ' • τ₁) ω
    obtain ⟨a, ha⟩ := rmLevelIndexMapOfMatrix_surjective_of_coprime P₀ e (r ^ i * (r * r * n))
      hlat' hM hcop ω'
    exact ⟨a, by rw [hpts_eval a, ha, hω']⟩
  have hf_eq : f₂ = f₁ :=
    rm_iso_eq_sigma_conj_of_picPow_and_level X (γ' • τ₁) σ.toRingEquiv hσ₂ pB f₁ f₂ hconj
      hK_pic h_pic_inv pts h_pts_inv h_cover
  have he_inv : pB.left ≫ f₁.hom.left = f₁.hom.left ≫ (X.fiberMap hσ₂).left := by
    rw [← hconj, hf_eq]
  have hπ_comm : semilinearFiberAut A₁_K hσ_alg ≫ ((AbelianScheme.toOverHom π_ℂ).left ≫ f₁.hom.left) =
      ((AbelianScheme.toOverHom π_ℂ).left ≫ f₁.hom.left) ≫ (X.fiberMap hσ₂).left := by
    rw [← Category.assoc, semilinearFiberAut_comp_baseChangeMap Q_𝔟.π hσ_alg, Category.assoc,
      Category.assoc]
    exact congrArg (_ ≫ ·) he_inv
  have heA₁_comm : semilinearFiberAut A₁_K hσ_alg ≫ eA₁O.left = eA₁O.left ≫ (X.fiberMap hσ₁).left :=
    semilinearFiberAut_rmConcreteFamily_comp X p₁ (specAlgMap K ℂ) hp₁ hσ_alg
  rw [hfacL, ← Category.assoc, heA₁_comm, Category.assoc, Category.assoc] at hπ_comm
  have : Epi eA₁O.left := by
    have : IsIso eA₁O.left := (Over.forget _).map_isIso (AbelianScheme.toOverFunctor.map eA₁.hom)
    infer_instance
  exact (cancel_epi eA₁O.left).mp hπ_comm

end CoprimeAutInvariance

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
