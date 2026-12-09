module

public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleAbelianQuotientPrincipal
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AutInvarianceCoprime
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GenericField
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.CoprimeRep
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.MoebiusKernel
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.QuotientComplex
import Lib.Shimura.ArcExtension
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale

/-!
# Unconditional `Aut(ℂ/K)`-Invariance of RM Ideal-Quotient Isomorphisms

Removes the coprimality assumption from `AutInvarianceCoprime`:
1. `fiberMap_comm_rm_moebius_isogeny`: for any nonzero integral ideal `𝔞` and `γ ∈ GL₂⁺(F)` with
   `v ∈ L ↔ v ᵥ* γ⁻¹ ∈ 𝔞 • L`, the complex Möbius isogeny `φ` commutes with `X.fiberMap` for every
   `σ : ℂ ≃ₐ[K] ℂ`.
2. `autInvariant_idealQuotient_iso`: deduces `Aut(ℂ/K)`-equivariance of
   `eQ : Q.quotient.baseChange η ≅ A₂.baseChange η` over any base scheme `S` by canceling `Q.π`.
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
  New New.Variety
open scoped Matrix nonZeroDivisors NumberField

attribute [local instance] CategoryTheory.Hom.monoid

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly

section UnconditionalAutInvariance

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P₀ p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {i : ℕ}
  [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}

/-- **Unconditional `Aut(ℂ/K)`-invariance of complex RM Möbius isogenies** (all nonzero integral
ideals `𝔞`, no coprimality assumption). -/
theorem fiberMap_comm_rm_moebius_isogeny
    {hr3 : 3 ≤ r} (hpad : RMHasPadding F r 1) [Fintype (RMLevelIndex P₀ e (r * r * n))]
    [IsNoetherianRing O] (hT : IsUnit (Nat.card (RMLevelIndex P₀ e (r * r * n)) : O))
    {C : RMLevelClosure P₀ he hn hr (by omega) i ιO}
    (X : RMConcreteFamily P₀ he hn hr (by omega) i ιO C)
    {K : Type} [Field K] [Algebra K ℂ]
    (p₁ : Spec (.of K) ⟶ X.U_ab.toScheme)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥)
    (hlat : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔞 • polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F))
    {τ₁ : HilbertHalfSpace F} (hp₁ : specAlgMap K ℂ ≫ p₁ = X.ηU τ₁)
    (σ : ℂ ≃ₐ[K] ℂ)
    (hσ₂ : New.specMap σ.toRingHom ≫ X.ηU (γ • τ₁) = X.ηU (γ • τ₁))
    (φ : X.fiber (X.ηU τ₁) ⟶ X.fiber (X.ηU (γ • τ₁)))
    (hφ_exp : ∀ z : RMComplexSpace F,
      (X.u τ₁).expMap z ≫ φ = (X.u (γ • τ₁)).expMap (rmMoebiusMap 1 γ τ₁ z)) :
    have hσ₁ : New.specMap σ.toRingHom ≫ X.ηU τ₁ = X.ηU τ₁ := by
      rw [← hp₁, ← Category.assoc]; exact congrArg (· ≫ p₁) (autSpec_hom_specAlgMap σ)
    (X.fiberMap hσ₁).left ≫ φ.left = φ.left ≫ (X.fiberMap hσ₂).left := by
  intro hσ₁
  have hcard0 : Nat.card (RMLevelIndex P₀ e (r ^ i * (r * r * n))) ≠ 0 :=
    (@Nat.card_pos (RMLevelIndex P₀ e (r ^ i * (r * r * n))) ⟨0⟩ _).ne'
  obtain ⟨𝔟, b, α, γ', h𝔟, hcop, hb0, -, -, hγ', hsmul, hlat', hmoeb⟩ :=
    exists_rescaled_coprime_moebius hγ h𝔞 hlat hcard0
  obtain ⟨φ', -, -, -, -, hφ'_lin, -, hφ'_exp, -, -, -, -⟩ :=
    exists_rm_moebius_ideal_isogeny (hr3 := hr3) hpad hT X hγ' h𝔟 hlat' τ₁
  have hσ₂' : New.specMap σ.toRingHom ≫ X.ηU (γ' • τ₁) = X.ηU (γ' • τ₁) := by
    rwa [hsmul τ₁]
  have hφ'_comm := fiberMap_comm_rm_moebius_isogeny_of_coprime (hr3 := hr3) hpad hT X p₁ hγ' h𝔟
    hlat' hcop hp₁ σ hσ₂' φ' hφ'_exp
  have hscale_eq : ((b : 𝓞 F) • 𝟙 (X.fiber (X.ηU τ₁))) ≫ φ =
      (α • 𝟙 (X.fiber (X.ηU τ₁))) ≫ φ' ≫ eqToHom (congrArg (fun τ ↦ X.fiber (X.ηU τ)) (hsmul τ₁)) := by
    have hunit {Y : Over (Spec (.of ℂ))} (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y) :
        toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x := by
      apply Over.OverMorphism.ext; simp [ValuativeArc.genericPt]
    have hφ_lin : ((b : 𝓞 F) • 𝟙 (X.fiber (X.ηU τ₁))) ≫ φ =
        φ ≫ ((b : 𝓞 F) • 𝟙 (X.fiber (X.ηU (γ • τ₁)))) := by
      obtain ⟨φ₀, -, -, -, -, hlin₀, -, hexp₀, -, -, -, -⟩ :=
        exists_rm_moebius_ideal_isogeny (hr3 := hr3) hpad hT X hγ h𝔞 hlat τ₁
      have heq : φ = φ₀ := by
        refine (isSeparatingFamily_atGeneric_of_surjective (X.u τ₁).surjective).hom_ext fun z ↦ ?_
        simp_rw [hunit]; rw [hφ_exp z, hexp₀ z]
      rw [heq]; exact hlin₀ (b : 𝓞 F)
    refine (isSeparatingFamily_atGeneric_of_surjective (X.u τ₁).surjective).hom_ext fun z ↦ ?_
    simp_rw [hunit]
    have hL : (X.u τ₁).expMap z ≫ ((b : 𝓞 F) • 𝟙 (X.fiber (X.ηU τ₁))) ≫ φ =
        (X.u (γ • τ₁)).expMap (rmIntAction (b : 𝓞 F) (rmMoebiusMap 1 γ τ₁ z)) := by
      rw [hφ_lin, ← Category.assoc, hφ_exp, ModuleObj.comp_smul, Category.comp_id, X.u_smul]
    have hR : (X.u τ₁).expMap z ≫ (α • 𝟙 (X.fiber (X.ηU τ₁))) ≫ φ' ≫
          eqToHom (congrArg (fun τ ↦ X.fiber (X.ηU τ)) (hsmul τ₁)) =
        (X.u (γ • τ₁)).expMap (rmIntAction α (rmMoebiusMap 1 γ' τ₁ z)) := by
      rw [← Category.assoc (α • 𝟙 _) φ', hφ'_lin α, Category.assoc,
        ← Category.assoc ((X.u τ₁).expMap z) φ', hφ'_exp, ← Category.assoc,
        ModuleObj.comp_smul, Category.comp_id, ← X.u_smul]
      have htr : ∀ {τ₂ τ₃ : HilbertHalfSpace F} (h : τ₂ = τ₃) (v : RMComplexSpace F),
          (X.u τ₂).expMap v ≫ eqToHom (congrArg (fun τ ↦ X.fiber (X.ηU τ)) h) =
            (X.u τ₃).expMap v := by intro τ₂ τ₃ h v; subst h; exact Category.comp_id _
      exact htr (hsmul τ₁) _
    rw [hL, hR, hmoeb τ₁ z]
  have hφ'_comm' : (X.fiberMap hσ₁).left ≫
      (φ' ≫ eqToHom (congrArg (fun τ ↦ X.fiber (X.ηU τ)) (hsmul τ₁))).left =
      (φ' ≫ eqToHom (congrArg (fun τ ↦ X.fiber (X.ηU τ)) (hsmul τ₁))).left ≫
        (X.fiberMap hσ₂).left := by
    have htr : ∀ {τ₂ τ₃ : HilbertHalfSpace F} (h : τ₂ = τ₃)
        (h₂ : New.specMap σ.toRingHom ≫ X.ηU τ₂ = X.ηU τ₂)
        (h₃ : New.specMap σ.toRingHom ≫ X.ηU τ₃ = X.ηU τ₃)
        (ψ : X.fiber (X.ηU τ₁) ⟶ X.fiber (X.ηU τ₂)),
        (X.fiberMap hσ₁).left ≫ ψ.left = ψ.left ≫ (X.fiberMap h₂).left →
        (X.fiberMap hσ₁).left ≫ (ψ ≫ eqToHom (congrArg (fun τ ↦ X.fiber (X.ηU τ)) h)).left =
          (ψ ≫ eqToHom (congrArg (fun τ ↦ X.fiber (X.ηU τ)) h)).left ≫ (X.fiberMap h₃).left := by
      intro τ₂ τ₃ h h₂ h₃ ψ hψ; subst h; simpa using hψ
    exact htr (hsmul τ₁) hσ₂' hσ₂ φ' hφ'_comm
  have hb_comm : ((b : 𝓞 F) • 𝟙 (X.fiber (X.ηU τ₁))).left ≫ (X.fiberMap hσ₁).left ≫ φ.left =
      ((b : 𝓞 F) • 𝟙 (X.fiber (X.ηU τ₁))).left ≫ φ.left ≫ (X.fiberMap hσ₂).left := by
    rw [← Category.assoc, ← fiberMap_comm_rmSmul X τ₁ hσ₁ (b : 𝓞 F), Category.assoc,
      ← Over.comp_left, hscale_eq, Over.comp_left, ← Category.assoc,
      fiberMap_comm_rmSmul X τ₁ hσ₁ α, Category.assoc, hφ'_comm', ← Category.assoc,
      ← Over.comp_left, ← hscale_eq, Over.comp_left, Category.assoc]
  have hb_epi : Epi ((b : 𝓞 F) • 𝟙 (X.fiber (X.ηU τ₁))).left := by
    have hd : ((b : 𝓞 F) • 𝟙 (X.fiber (X.ηU τ₁))).left =
        (AbelianScheme.toOverHom
          ((rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ₁)).act (b : 𝓞 F))).left :=
      (congrArg Over.Hom.left
        (rmConcreteFamily_fiber_rmAct_eq_smul X (X.ηU τ₁) (b : 𝓞 F) (𝟙 _))).symm.trans
        (Category.id_comp _)
    rw [hd]
    let A_τ := (rmAbelianScheme X).baseChange (X.ηU τ₁)
    let rm_τ := rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ₁)
    have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
    have : SmoothOfRelativeDimension (Module.finrank ℚ F) A_τ.toOver.hom :=
      smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU τ₁)
    have hb_ne : (b : 𝓞 F) ≠ 0 := by exact_mod_cast hb0
    have hNb : IsUnit ((Ideal.absNorm (Ideal.span {(b : 𝓞 F)}) : ℕ) : Γ(Spec (.of ℂ), ⊤)) :=
      isUnit_natCast_specComplex
        (Ideal.absNorm_eq_zero_iff.not.mpr (mt Ideal.span_singleton_eq_bot.mp hb_ne))
    change Epi (AbelianScheme.toOverHom (rm_τ.act (b : 𝓞 F))).left
    obtain ⟨_, _⟩ := etale_rmAct_of_isUnit_absNorm A_τ rm_τ hNb
    exact Flat.epi_of_flat_of_surjective _
  exact (cancel_epi _).mp hb_comm

/-- **Galois equivariance of `eQ : Q.quotient.baseChange η ≅ A₂.baseChange η`** over any base
scheme `S`, deduced by canceling the flat surjective quotient map `Q.π`. -/
theorem autInvariant_idealQuotient_iso {hr1 : 1 < r} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C)
    {S : Scheme.{0}} (p₁ p₂ : S ⟶ X.U_ab.toScheme) (η : Spec (.of ℂ) ⟶ S)
    {τ₁ τ₂ : HilbertHalfSpace F} (hη₁ : η ≫ p₁ = X.ηU τ₁) (hη₂ : η ≫ p₂ = X.ηU τ₂)
    {g : ℕ} {𝔞 : Ideal (𝓞 F)} {h𝔞 : 𝔞 ≠ ⊥}
    {hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))}
    (Q : QuotientAbelianData g
      (idealTorsion ((rmAbelianScheme X).baseChange p₁)
        (rmActionBaseChange (rmActionOfConcreteFamily X) p₁) 𝔞 h𝔞 hN)
      ((rmAbelianScheme X).baseChange p₁)
      (idealTorsionι ((rmAbelianScheme X).baseChange p₁)
        (rmActionBaseChange (rmActionOfConcreteFamily X) p₁) 𝔞 h𝔞 hN))
    (eQ : Q.quotient.baseChange η ≅ ((rmAbelianScheme X).baseChange p₂).baseChange η)
    (φ : X.fiber (X.ηU τ₁) ⟶ X.fiber (X.ηU τ₂))
    (heQ_fac :
      let eA₁ := abelianBaseChangeCompIso (rmAbelianScheme X) p₁ η ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange hη₁)
      let eA₂ := abelianBaseChangeCompIso (rmAbelianScheme X) p₂ η ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange hη₂)
      AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π ≫ eQ.hom ≫ eA₂.hom) =
        AbelianScheme.toOverHom eA₁.hom ≫ φ)
    {σ : ℂ ≃+* ℂ} (hσ : New.specMap σ.toRingHom ≫ η = η)
    (hφ_comm :
      have hσ₁ : New.specMap σ.toRingHom ≫ X.ηU τ₁ = X.ηU τ₁ := by
        rw [← hη₁, ← Category.assoc, hσ]
      have hσ₂ : New.specMap σ.toRingHom ≫ X.ηU τ₂ = X.ηU τ₂ := by
        rw [← hη₂, ← Category.assoc, hσ]
      (X.fiberMap hσ₁).left ≫ φ.left = φ.left ≫ (X.fiberMap hσ₂).left) :
    semilinearFiberAut Q.quotient hσ ≫ (AbelianScheme.toOverHom eQ.hom).left =
      (AbelianScheme.toOverHom eQ.hom).left ≫
        semilinearFiberAut ((rmAbelianScheme X).baseChange p₂) hσ := by
  let A₁ := (rmAbelianScheme X).baseChange p₁
  let A₂ := (rmAbelianScheme X).baseChange p₂
  let eA₁ := abelianBaseChangeCompIso (rmAbelianScheme X) p₁ η ≪≫
    eqToIso (congrArg (rmAbelianScheme X).baseChange hη₁)
  let eA₂ := abelianBaseChangeCompIso (rmAbelianScheme X) p₂ η ≪≫
    eqToIso (congrArg (rmAbelianScheme X).baseChange hη₂)
  have hσ₁ : New.specMap σ.toRingHom ≫ X.ηU τ₁ = X.ηU τ₁ := by rw [← hη₁, ← Category.assoc, hσ]
  have hσ₂ : New.specMap σ.toRingHom ≫ X.ηU τ₂ = X.ηU τ₂ := by rw [← hη₂, ← Category.assoc, hσ]
  have hπ_epi : Epi (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π)).left := by
    have : Flat (AbelianScheme.toOverHom Q.π).left := Q.flat
    have : Surjective (AbelianScheme.toOverHom Q.π).left := Q.surj
    have hpb : IsPullback (BoundaryFrame.bcFst A₁ η)
        (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π)).left
        (AbelianScheme.toOverHom Q.π).left (BoundaryFrame.bcFst Q.quotient η) := by
      have houter : IsPullback (BoundaryFrame.bcFst A₁ η)
          ((AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π)).left ≫
            BoundaryFrame.bcSnd Q.quotient η)
          ((AbelianScheme.toOverHom Q.π).left ≫ Q.quotient.toOver.hom) η := by
        have hw1 : (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π)).left ≫
            BoundaryFrame.bcSnd Q.quotient η = BoundaryFrame.bcSnd A₁ η :=
          pullback.lift_snd ..
        have hw2 : (AbelianScheme.toOverHom Q.π).left ≫ Q.quotient.toOver.hom = A₁.toOver.hom :=
          Over.w (AbelianScheme.toOverHom Q.π)
        rw [hw1, hw2]
        exact IsPullback.of_hasPullback A₁.toOver.hom η
      exact IsPullback.of_bot houter (pullback.lift_fst ..).symm
        (IsPullback.of_hasPullback Q.quotient.toOver.hom η)
    have : Flat (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π)).left :=
      MorphismProperty.of_isPullback hpb inferInstance
    have : Surjective (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π)).left :=
      MorphismProperty.of_isPullback hpb inferInstance
    exact Flat.epi_of_flat_of_surjective _
  let eA₁O : (A₁.baseChange η).toOver ⟶ X.fiber (X.ηU τ₁) := AbelianScheme.toOverHom eA₁.hom
  let eA₂O : (A₂.baseChange η).toOver ⟶ X.fiber (X.ηU τ₂) := AbelianScheme.toOverHom eA₂.hom
  have : IsIso eA₂O.left :=
    (Over.forget _).map_isIso (AbelianScheme.toOverFunctor.map eA₂.hom)
  have hfacL :
      (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π)).left ≫
        (AbelianScheme.toOverHom eQ.hom).left ≫ eA₂O.left = eA₁O.left ≫ φ.left := by
    have h1 := congrArg Over.Hom.left heQ_fac
    rw [AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_comp, Over.comp_left,
      Over.comp_left] at h1
    exact h1
  refine (cancel_epi (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π)).left).mp ?_
  refine (cancel_mono eA₂O.left).mp ?_
  have hL : ((AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π)).left ≫
        semilinearFiberAut Q.quotient hσ ≫ (AbelianScheme.toOverHom eQ.hom).left) ≫ eA₂O.left =
      semilinearFiberAut A₁ hσ ≫ eA₁O.left ≫ φ.left := by
    rw [← Category.assoc, ← semilinearFiberAut_comp_baseChangeMap Q.π hσ, Category.assoc,
      Category.assoc, hfacL]
  have heA₂_comm : semilinearFiberAut A₂ hσ ≫ eA₂O.left = eA₂O.left ≫ (X.fiberMap hσ₂).left :=
    semilinearFiberAut_rmConcreteFamily_comp X p₂ η hη₂ hσ
  have heA₁_comm : semilinearFiberAut A₁ hσ ≫ eA₁O.left = eA₁O.left ≫ (X.fiberMap hσ₁).left :=
    semilinearFiberAut_rmConcreteFamily_comp X p₁ η hη₁ hσ
  have hR : ((AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π)).left ≫
        (AbelianScheme.toOverHom eQ.hom).left ≫ semilinearFiberAut A₂ hσ) ≫ eA₂O.left =
      eA₁O.left ≫ φ.left ≫ (X.fiberMap hσ₂).left := by
    rw [Category.assoc, Category.assoc, heA₂_comm, ← Category.assoc eA₁O.left, ← hfacL,
      Category.assoc, Category.assoc]
  rw [hL, hR, ← Category.assoc, heA₁_comm, Category.assoc, hφ_comm]

end UnconditionalAutInvariance

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
