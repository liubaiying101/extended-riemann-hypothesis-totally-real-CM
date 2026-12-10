module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.CrossRigidityCoprime
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GenericField
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AutInvarianceCoprime
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.CrossAdelicCoprime
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.CrossComponentIsogBase
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.QuotientComplex
import Lib.Shimura.ArcExtension
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale

/-!
# Unconditional Cross-Component `Aut(ℂ/K)`-Invariance

Removes coprimality from `CrossRigidityCoprime`:
1. `fiberMap_comm_rm_moebius_isogeny_cross`: for any nonzero integral ideal `𝔞`,
   `φ : X₁.fiber (X₁.ηU τ₁) ⟶ X₂.fiber (X₂.ηU (γ • τ₁))` commutes with `fiberMap`.
2. `autInvariant_idealQuotient_iso_cross`: deduces `Aut(ℂ/K)`-invariance of
   `eQ : Q.quotient.baseChange η ≅ ((rmAbelianScheme X₂).baseChange p₂).baseChange η`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti TauCeti.AlgebraicGeometry TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  New New.Variety
open scoped Matrix nonZeroDivisors NumberField

attribute [local instance] CategoryTheory.Hom.monoid

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst

section UnconditionalCrossRigidity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Unconditional cross-component `Aut(ℂ/K)`-invariance** of `φ : X₁.fiber (X₁.ηU τ₁) ⟶ X₂.fiber (X₂.ηU (γ • τ₁))`. -/
theorem fiberMap_comm_rm_moebius_isogeny_cross
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0₁ p0₂ : ℕ} {e₁ e₂ : F}
    {he₁ : IsOddPolChoice P₁ p0₁ e₁} {he₂ : IsOddPolChoice P₂ p0₂ e₂}
    {n₁ n₂ r : ℕ} {hn₁ : Odd n₁} {hn₂ : Odd n₂} {hr : Odd r} {hr3 : 3 ≤ r}
    (hpad : RMHasPadding F r 1) {i₁ i₂ : ℕ}
    [Fintype (RMLevelIndex P₁ e₁ (r * r * n₁))] [Finite (RMLevelIndex P₁ e₁ (r ^ i₁ * (r * r * n₁)))]
    [Fintype (RMLevelIndex P₂ e₂ (r * r * n₂))] [Finite (RMLevelIndex P₂ e₂ (r ^ i₂ * (r * r * n₂)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    (hT₁ : IsUnit (Nat.card (RMLevelIndex P₁ e₁ (r * r * n₁)) : O))
    (hT₂ : IsUnit (Nat.card (RMLevelIndex P₂ e₂ (r * r * n₂)) : O))
    {C₁ : RMLevelClosure P₁ he₁ hn₁ hr (by omega) i₁ ιO}
    {C₂ : RMLevelClosure P₂ he₂ hn₂ hr (by omega) i₂ ιO}
    (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr (by omega) i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr (by omega) i₂ ιO C₂)
    {K : Type} [Field K] [Algebra K ℂ] (p₁ : Spec (.of K) ⟶ X₁.U_ab.toScheme)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥)
    (hlat : ∀ v : Fin 2 → F, v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) ↔
      v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ 𝔞 • polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F))
    {τ₁ : HilbertHalfSpace F} (hp₁ : specAlgMap K ℂ ≫ p₁ = X₁.ηU τ₁) (σ : ℂ ≃ₐ[K] ℂ)
    (hσ₂ : New.specMap σ.toRingHom ≫ X₂.ηU (γ • τ₁) = X₂.ηU (γ • τ₁))
    (φ : X₁.fiber (X₁.ηU τ₁) ⟶ X₂.fiber (X₂.ηU (γ • τ₁)))
    (hφ_exp : ∀ z : RMComplexSpace F,
      (X₁.u τ₁).expMap z ≫ φ = (X₂.u (γ • τ₁)).expMap (rmMoebiusMap 1 γ τ₁ z)) :
    have hσ₁ : New.specMap σ.toRingHom ≫ X₁.ηU τ₁ = X₁.ηU τ₁ := by
      rw [← hp₁, ← Category.assoc]; exact congrArg (· ≫ p₁) (autSpec_hom_specAlgMap σ)
    (X₁.fiberMap hσ₁).left ≫ φ.left = φ.left ≫ (X₂.fiberMap hσ₂).left := by
  intro hσ₁
  obtain ⟨𝔟, b, α, γ', h𝔟, hcop, hb0, -, -, hγ', hsmul, hlat', hmoeb⟩ :=
    exists_coprime_ideal_rep_cross hγ h𝔞 hlat hr.pos.ne'
  obtain ⟨φ', -, -, -, -, hφ'_lin, -, hφ'_exp, -, -, -, -⟩ :=
    exists_rm_moebius_ideal_isogeny_cross (hr3₁ := hr3) (hr3₂ := hr3) hpad hpad hT₁ hT₂ X₁ X₂ hγ' h𝔟 hlat' τ₁
  have hσ₂' : New.specMap σ.toRingHom ≫ X₂.ηU (γ' • τ₁) = X₂.ηU (γ' • τ₁) := by rwa [hsmul τ₁]
  have hφ'_comm := fiberMap_comm_rm_moebius_isogeny_of_coprime_cross (hr3 := hr3) hpad hT₁ hT₂ X₁ X₂ p₁ hγ' h𝔟
    hlat' hcop hp₁ σ hσ₂' φ' hφ'_exp
  have hscale_eq : ((b : 𝓞 F) • 𝟙 (X₁.fiber (X₁.ηU τ₁))) ≫ φ =
      (α • 𝟙 (X₁.fiber (X₁.ηU τ₁))) ≫ φ' ≫ eqToHom (congrArg (fun τ ↦ X₂.fiber (X₂.ηU τ)) (hsmul τ₁)) := by
    have hunit {Y : Over (Spec (.of ℂ))} (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y) :
        toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x := by apply OverMorphism.ext; simp [ValuativeArc.genericPt]
    have hφ_lin : ((b : 𝓞 F) • 𝟙 (X₁.fiber (X₁.ηU τ₁))) ≫ φ =
        φ ≫ ((b : 𝓞 F) • 𝟙 (X₂.fiber (X₂.ηU (γ • τ₁)))) := by
      obtain ⟨φ₀, -, -, -, -, hlin₀, -, hexp₀, -, -, -, -⟩ :=
        exists_rm_moebius_ideal_isogeny_cross (hr3₁ := hr3) (hr3₂ := hr3) hpad hpad hT₁ hT₂ X₁ X₂ hγ h𝔞 hlat τ₁
      have heq : φ = φ₀ := by
        refine (isSeparatingFamily_atGeneric_of_surjective (X₁.u τ₁).surjective).hom_ext fun z ↦ ?_
        simp_rw [hunit]; rw [hφ_exp z, hexp₀ z]
      rw [heq]; exact hlin₀ (b : 𝓞 F)
    refine (isSeparatingFamily_atGeneric_of_surjective (X₁.u τ₁).surjective).hom_ext fun z ↦ ?_
    simp_rw [hunit]
    have hL : (X₁.u τ₁).expMap z ≫ ((b : 𝓞 F) • 𝟙 (X₁.fiber (X₁.ηU τ₁))) ≫ φ =
        (X₂.u (γ • τ₁)).expMap (rmIntAction (b : 𝓞 F) (rmMoebiusMap 1 γ τ₁ z)) := by
      rw [hφ_lin, ← Category.assoc, hφ_exp, ModuleObj.comp_smul, Category.comp_id, X₂.u_smul]
    have hR : (X₁.u τ₁).expMap z ≫ (α • 𝟙 (X₁.fiber (X₁.ηU τ₁))) ≫ φ' ≫
          eqToHom (congrArg (fun τ ↦ X₂.fiber (X₂.ηU τ)) (hsmul τ₁)) =
        (X₂.u (γ • τ₁)).expMap (rmIntAction α (rmMoebiusMap 1 γ' τ₁ z)) := by
      rw [← Category.assoc (α • 𝟙 _) φ', hφ'_lin α, Category.assoc,
        ← Category.assoc ((X₁.u τ₁).expMap z) φ', hφ'_exp, ← Category.assoc,
        ModuleObj.comp_smul, Category.comp_id, ← X₂.u_smul]
      have htr : ∀ {τ₂ τ₃ : HilbertHalfSpace F} (h : τ₂ = τ₃) (v : RMComplexSpace F),
          (X₂.u τ₂).expMap v ≫ eqToHom (congrArg (fun τ ↦ X₂.fiber (X₂.ηU τ)) h) = (X₂.u τ₃).expMap v := by
        intro τ₂ τ₃ h v; subst h; exact Category.comp_id _
      exact htr (hsmul τ₁) _
    rw [hL, hR, hmoeb τ₁ z]
  have hφ'_comm' : (X₁.fiberMap hσ₁).left ≫
      (φ' ≫ eqToHom (congrArg (fun τ ↦ X₂.fiber (X₂.ηU τ)) (hsmul τ₁))).left =
      (φ' ≫ eqToHom (congrArg (fun τ ↦ X₂.fiber (X₂.ηU τ)) (hsmul τ₁))).left ≫ (X₂.fiberMap hσ₂).left := by
    have htr : ∀ {τ₂ τ₃ : HilbertHalfSpace F} (h : τ₂ = τ₃)
        (h₂ : New.specMap σ.toRingHom ≫ X₂.ηU τ₂ = X₂.ηU τ₂)
        (h₃ : New.specMap σ.toRingHom ≫ X₂.ηU τ₃ = X₂.ηU τ₃)
        (ψ : X₁.fiber (X₁.ηU τ₁) ⟶ X₂.fiber (X₂.ηU τ₂)),
        (X₁.fiberMap hσ₁).left ≫ ψ.left = ψ.left ≫ (X₂.fiberMap h₂).left →
        (X₁.fiberMap hσ₁).left ≫ (ψ ≫ eqToHom (congrArg (fun τ ↦ X₂.fiber (X₂.ηU τ)) h)).left =
          (ψ ≫ eqToHom (congrArg (fun τ ↦ X₂.fiber (X₂.ηU τ)) h)).left ≫ (X₂.fiberMap h₃).left := by
      intro τ₂ τ₃ h h₂ h₃ ψ hψ; subst h; simpa using hψ
    exact htr (hsmul τ₁) hσ₂' hσ₂ φ' hφ'_comm
  have hb_comm : ((b : 𝓞 F) • 𝟙 (X₁.fiber (X₁.ηU τ₁))).left ≫ (X₁.fiberMap hσ₁).left ≫ φ.left =
      ((b : 𝓞 F) • 𝟙 (X₁.fiber (X₁.ηU τ₁))).left ≫ φ.left ≫ (X₂.fiberMap hσ₂).left := by
    rw [← Category.assoc, ← fiberMap_comm_rmSmul X₁ τ₁ hσ₁ (b : 𝓞 F), Category.assoc,
      ← Over.comp_left, hscale_eq, Over.comp_left, ← Category.assoc,
      fiberMap_comm_rmSmul X₁ τ₁ hσ₁ α, Category.assoc, hφ'_comm', ← Category.assoc,
      ← Over.comp_left, ← hscale_eq, Over.comp_left, Category.assoc]
  have hb_epi : Epi ((b : 𝓞 F) • 𝟙 (X₁.fiber (X₁.ηU τ₁))).left := by
    have hd : ((b : 𝓞 F) • 𝟙 (X₁.fiber (X₁.ηU τ₁))).left =
        (AbelianScheme.toOverHom
          ((rmActionBaseChange (rmActionOfConcreteFamily X₁) (X₁.ηU τ₁)).act (b : 𝓞 F))).left :=
      (congrArg Over.Hom.left (rmConcreteFamily_fiber_rmAct_eq_smul X₁ (X₁.ηU τ₁) (b : 𝓞 F) (𝟙 _))).symm.trans
        (Category.id_comp _)
    rw [hd]
    let A_τ := (rmAbelianScheme X₁).baseChange (X₁.ηU τ₁)
    let rm_τ := rmActionBaseChange (rmActionOfConcreteFamily X₁) (X₁.ηU τ₁)
    have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X₁).toOver.hom := X₁.relDim
    have : SmoothOfRelativeDimension (Module.finrank ℚ F) A_τ.toOver.hom :=
      smooth_baseChange (rmAbelianScheme X₁) (Module.finrank ℚ F) (X₁.ηU τ₁)
    have hb_ne : (b : 𝓞 F) ≠ 0 := by exact_mod_cast hb0
    have hNb : IsUnit ((Ideal.absNorm (Ideal.span {(b : 𝓞 F)}) : ℕ) : Γ(Spec (.of ℂ), ⊤)) :=
      isUnit_natCast_specComplex (Ideal.absNorm_eq_zero_iff.not.mpr (mt Ideal.span_singleton_eq_bot.mp hb_ne))
    change Epi (AbelianScheme.toOverHom (rm_τ.act (b : 𝓞 F))).left
    obtain ⟨_, _⟩ := etale_rmAct_of_isUnit_absNorm A_τ rm_τ hNb
    exact Flat.epi_of_flat_of_surjective _
  exact (cancel_epi _).mp hb_comm

/-- Cross-component Galois equivariance of `eQ : Q.quotient.baseChange η ≅ ((rmAbelianScheme X₂).baseChange p₂).baseChange η`. -/
theorem autInvariant_idealQuotient_iso_cross
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0₁ p0₂ : ℕ} {e₁ e₂ : F}
    {he₁ : IsOddPolChoice P₁ p0₁ e₁} {he₂ : IsOddPolChoice P₂ p0₂ e₂}
    {n₁ r₁ n₂ r₂ : ℕ} {hn₁ : Odd n₁} {hr₁ : Odd r₁} {hr1₁ : 1 < r₁}
    {hn₂ : Odd n₂} {hr₂ : Odd r₂} {hr1₂ : 1 < r₂} {i₁ i₂ : ℕ}
    [Finite (RMLevelIndex P₁ e₁ (r₁ ^ i₁ * (r₁ * r₁ * n₁)))]
    [Finite (RMLevelIndex P₂ e₂ (r₂ ^ i₂ * (r₂ * r₂ * n₂)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C₁ : RMLevelClosure P₁ he₁ hn₁ hr₁ hr1₁ i₁ ιO}
    {C₂ : RMLevelClosure P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO}
    (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr₁ hr1₁ i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO C₂)
    {S : Scheme.{0}} (p₁ : S ⟶ X₁.U_ab.toScheme) (p₂ : S ⟶ X₂.U_ab.toScheme) (η : Spec (.of ℂ) ⟶ S)
    {τ₁ τ₂ : HilbertHalfSpace F} (hη₁ : η ≫ p₁ = X₁.ηU τ₁) (hη₂ : η ≫ p₂ = X₂.ηU τ₂)
    {g : ℕ} {𝔞 : Ideal (𝓞 F)} {h𝔞 : 𝔞 ≠ ⊥}
    {hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))}
    (Q : QuotientAbelianData g
      (idealTorsion ((rmAbelianScheme X₁).baseChange p₁)
        (rmActionBaseChange (rmActionOfConcreteFamily X₁) p₁) 𝔞 h𝔞 hN)
      ((rmAbelianScheme X₁).baseChange p₁)
      (idealTorsionι ((rmAbelianScheme X₁).baseChange p₁)
        (rmActionBaseChange (rmActionOfConcreteFamily X₁) p₁) 𝔞 h𝔞 hN))
    (eQ : Q.quotient.baseChange η ≅ ((rmAbelianScheme X₂).baseChange p₂).baseChange η)
    (φ : X₁.fiber (X₁.ηU τ₁) ⟶ X₂.fiber (X₂.ηU τ₂))
    (heQ_fac :
      let eA₁ := abelianBaseChangeCompIso (rmAbelianScheme X₁) p₁ η ≪≫ eqToIso (congrArg (rmAbelianScheme X₁).baseChange hη₁)
      let eA₂ := abelianBaseChangeCompIso (rmAbelianScheme X₂) p₂ η ≪≫ eqToIso (congrArg (rmAbelianScheme X₂).baseChange hη₂)
      AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π ≫ eQ.hom ≫ eA₂.hom) = AbelianScheme.toOverHom eA₁.hom ≫ φ)
    {σ : ℂ ≃+* ℂ} (hσ : New.specMap σ.toRingHom ≫ η = η)
    (hφ_comm :
      have hσ₁ : New.specMap σ.toRingHom ≫ X₁.ηU τ₁ = X₁.ηU τ₁ := by rw [← hη₁, ← Category.assoc, hσ]
      have hσ₂ : New.specMap σ.toRingHom ≫ X₂.ηU τ₂ = X₂.ηU τ₂ := by rw [← hη₂, ← Category.assoc, hσ]
      (X₁.fiberMap hσ₁).left ≫ φ.left = φ.left ≫ (X₂.fiberMap hσ₂).left) :
    semilinearFiberAut Q.quotient hσ ≫ (AbelianScheme.toOverHom eQ.hom).left =
      (AbelianScheme.toOverHom eQ.hom).left ≫ semilinearFiberAut ((rmAbelianScheme X₂).baseChange p₂) hσ := by
  let A₁ := (rmAbelianScheme X₁).baseChange p₁; let A₂ := (rmAbelianScheme X₂).baseChange p₂
  let eA₁ := abelianBaseChangeCompIso (rmAbelianScheme X₁) p₁ η ≪≫ eqToIso (congrArg (rmAbelianScheme X₁).baseChange hη₁)
  let eA₂ := abelianBaseChangeCompIso (rmAbelianScheme X₂) p₂ η ≪≫ eqToIso (congrArg (rmAbelianScheme X₂).baseChange hη₂)
  have hσ₁ : New.specMap σ.toRingHom ≫ X₁.ηU τ₁ = X₁.ηU τ₁ := by rw [← hη₁, ← Category.assoc, hσ]
  have hσ₂ : New.specMap σ.toRingHom ≫ X₂.ηU τ₂ = X₂.ηU τ₂ := by rw [← hη₂, ← Category.assoc, hσ]
  have hπ_epi : Epi (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π)).left := by
    have : Flat (AbelianScheme.toOverHom Q.π).left := Q.flat
    have : Surjective (AbelianScheme.toOverHom Q.π).left := Q.surj
    have hpb : IsPullback (BoundaryFrame.bcFst A₁ η) (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π)).left
        (AbelianScheme.toOverHom Q.π).left (BoundaryFrame.bcFst Q.quotient η) := by
      have houter : IsPullback (BoundaryFrame.bcFst A₁ η)
          ((AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π)).left ≫ BoundaryFrame.bcSnd Q.quotient η)
          ((AbelianScheme.toOverHom Q.π).left ≫ Q.quotient.toOver.hom) η := by
        rw [show (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π)).left ≫ BoundaryFrame.bcSnd Q.quotient η =
            BoundaryFrame.bcSnd A₁ η from pullback.lift_snd ..,
          Over.w (AbelianScheme.toOverHom Q.π)]; exact IsPullback.of_hasPullback A₁.toOver.hom η
      exact IsPullback.of_bot houter (pullback.lift_fst ..).symm (IsPullback.of_hasPullback Q.quotient.toOver.hom η)
    have : Flat (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π)).left := MorphismProperty.of_isPullback hpb inferInstance
    have : Surjective (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π)).left := MorphismProperty.of_isPullback hpb inferInstance
    exact Flat.epi_of_flat_of_surjective _
  let eA₁O : (A₁.baseChange η).toOver ⟶ X₁.fiber (X₁.ηU τ₁) := AbelianScheme.toOverHom eA₁.hom
  let eA₂O : (A₂.baseChange η).toOver ⟶ X₂.fiber (X₂.ηU τ₂) := AbelianScheme.toOverHom eA₂.hom
  have : IsIso eA₂O.left := (Over.forget _).map_isIso (AbelianScheme.toOverFunctor.map eA₂.hom)
  have hfacL : (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π)).left ≫
        (AbelianScheme.toOverHom eQ.hom).left ≫ eA₂O.left = eA₁O.left ≫ φ.left := by
    have h1 := congrArg Over.Hom.left heQ_fac
    rw [AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_comp, Over.comp_left, Over.comp_left] at h1; exact h1
  refine (cancel_epi (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π)).left).mp ?_
  refine (cancel_mono eA₂O.left).mp ?_
  have hL : ((AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π)).left ≫
        semilinearFiberAut Q.quotient hσ ≫ (AbelianScheme.toOverHom eQ.hom).left) ≫ eA₂O.left =
      semilinearFiberAut A₁ hσ ≫ eA₁O.left ≫ φ.left := by
    rw [← Category.assoc, ← semilinearFiberAut_comp_baseChangeMap Q.π hσ, Category.assoc, Category.assoc, hfacL]
  have heA₂_comm : semilinearFiberAut A₂ hσ ≫ eA₂O.left = eA₂O.left ≫ (X₂.fiberMap hσ₂).left :=
    semilinearFiberAut_rmConcreteFamily_comp X₂ p₂ η hη₂ hσ
  have heA₁_comm : semilinearFiberAut A₁ hσ ≫ eA₁O.left = eA₁O.left ≫ (X₁.fiberMap hσ₁).left :=
    semilinearFiberAut_rmConcreteFamily_comp X₁ p₁ η hη₁ hσ
  have hR : ((AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η Q.π)).left ≫
        (AbelianScheme.toOverHom eQ.hom).left ≫ semilinearFiberAut A₂ hσ) ≫ eA₂O.left =
      eA₁O.left ≫ φ.left ≫ (X₂.fiberMap hσ₂).left := by
    rw [← Category.assoc eA₁O.left, ← hfacL]; simp only [Category.assoc, heA₂_comm]
  rw [hL, hR, ← Category.assoc, heA₁_comm, Category.assoc, hφ_comm]

end UnconditionalCrossRigidity

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
