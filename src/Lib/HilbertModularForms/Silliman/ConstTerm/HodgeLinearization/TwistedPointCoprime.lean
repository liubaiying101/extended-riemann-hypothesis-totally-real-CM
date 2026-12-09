module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeBaseChangeIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.BaseChangeSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.TwistedPointCoprimeAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaSectGrp
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AutInvarianceCoprime
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.CoprimeRep
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.MoebiusKernel
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.QuotientComplexBridge
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.RMPolarizedRigidity
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.TwistedPointBase
import Mathlib.Tactic.Positivity

/-!
# Evaluation of Descended Coprime RM Möbius Isomorphisms at Twisted Complex Points

Proves `descend_moebius_iso_unique_at_point_of_coprime`: if a `Spec (.of K)`-isomorphism
`eK : Q_𝔟.quotient ≅ A₂_K` (with `Norm(𝔟)` coprime to the level cardinality) matches
`rmMoebiusMap 1 γ' τ₁` at `alg₁ : Algebra K ℂ`, then it automatically matches
`rmMoebiusMap 1 γ' τ₂` at any second `alg₂ : Algebra K ℂ` mapping to `(τ₂, γ' • τ₂)`.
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

section TwistedPointCoprime

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P₀ p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {i : ℕ}
  [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}

/-- **Coprime twisted-point uniqueness:** if `eK : Q_𝔟.quotient ≅ A₂_K` over `Spec (.of K)`
matches `rmMoebiusMap 1 γ' τ₁` at `alg₁` and `(Ideal.absNorm 𝔟).Coprime (Nat.card (RMLevelIndex ...))`,
then `eK` matches `rmMoebiusMap 1 γ' τ₂` at `alg₂`. -/
theorem descend_moebius_iso_unique_at_point_of_coprime
    {hr3 : 3 ≤ r} (hpad : RMHasPadding F r 1) [Fintype (RMLevelIndex P₀ e (r * r * n))]
    [IsNoetherianRing O] (hT : IsUnit (Nat.card (RMLevelIndex P₀ e (r * r * n)) : O))
    {C : RMLevelClosure P₀ he hn hr (by omega) i ιO}
    (X : RMConcreteFamily P₀ he hn hr (by omega) i ιO C)
    {K : Type} [Field K] (alg₁ alg₂ : Algebra K ℂ)
    (p₁ p₂ : Spec (.of K) ⟶ X.U_ab.toScheme)
    {γ' : GL (Fin 2) F} (hγ' : γ' ∈ GL2Plus F) {𝔟 : Ideal (𝓞 F)} (h𝔟 : 𝔟 ≠ ⊥)
    (hlat' : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ'⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔟 • polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F))
    (hcop : (Ideal.absNorm 𝔟).Coprime (Nat.card (RMLevelIndex P₀ e (r ^ i * (r * r * n)))))
    {τ₁ τ₂ : HilbertHalfSpace F}
    (h11 : @specAlgMap K ℂ _ _ alg₁ ≫ p₁ = X.ηU τ₁)
    (h12 : @specAlgMap K ℂ _ _ alg₁ ≫ p₂ = X.ηU (γ' • τ₁))
    (h21 : @specAlgMap K ℂ _ _ alg₂ ≫ p₁ = X.ηU τ₂)
    (h22 : @specAlgMap K ℂ _ _ alg₂ ≫ p₂ = X.ηU (γ' • τ₂))
    {g : ℕ} {hN_K : IsUnit ((Ideal.absNorm 𝔟 : ℕ) : Γ(Spec (.of K), ⊤))}
    (Q_𝔟 : QuotientAbelianData g
      (idealTorsion ((rmAbelianScheme X).baseChange p₁)
        (rmActionBaseChange (rmActionOfConcreteFamily X) p₁) 𝔟 h𝔟 hN_K)
      ((rmAbelianScheme X).baseChange p₁)
      (idealTorsionι ((rmAbelianScheme X).baseChange p₁)
        (rmActionBaseChange (rmActionOfConcreteFamily X) p₁) 𝔟 h𝔟 hN_K))
    (eK : Q_𝔟.quotient ≅ (rmAbelianScheme X).baseChange p₂)
    (heK₁ :
      let η₁ := @specAlgMap K ℂ _ _ alg₁
      let eA₁₁ := abelianBaseChangeCompIso (rmAbelianScheme X) p₁ η₁ ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange h11)
      let eA₂₁ := abelianBaseChangeCompIso (rmAbelianScheme X) p₂ η₁ ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange h12)
      ∀ z : RMComplexSpace F,
        (X.u τ₁).expMap z ≫
            AbelianScheme.toOverHom
              (eA₁₁.inv ≫ BoundaryFrame.baseChangeMap η₁ (Q_𝔟.π ≫ eK.hom) ≫ eA₂₁.hom) =
          (X.u (γ' • τ₁)).expMap (rmMoebiusMap 1 γ' τ₁ z)) :
    let η₂ := @specAlgMap K ℂ _ _ alg₂
    let eA₁₂ := abelianBaseChangeCompIso (rmAbelianScheme X) p₁ η₂ ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange h21)
    let eA₂₂ := abelianBaseChangeCompIso (rmAbelianScheme X) p₂ η₂ ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange h22)
    ∀ z : RMComplexSpace F,
      (X.u τ₂).expMap z ≫
          AbelianScheme.toOverHom
            (eA₁₂.inv ≫ BoundaryFrame.baseChangeMap η₂ (Q_𝔟.π ≫ eK.hom) ≫ eA₂₂.hom) =
        (X.u (γ' • τ₂)).expMap (rmMoebiusMap 1 γ' τ₂ z) := by
  intro η₂ eA₁₂ eA₂₂
  let η₁ := @specAlgMap K ℂ _ _ alg₁
  let eA₁₁ := abelianBaseChangeCompIso (rmAbelianScheme X) p₁ η₁ ≪≫
    eqToIso (congrArg (rmAbelianScheme X).baseChange h11)
  let eA₂₁ := abelianBaseChangeCompIso (rmAbelianScheme X) p₂ η₁ ≪≫
    eqToIso (congrArg (rmAbelianScheme X).baseChange h12)
  let A₁_K := (rmAbelianScheme X).baseChange p₁
  let A₂_K := (rmAbelianScheme X).baseChange p₂
  let rm₁_K := rmActionBaseChange (rmActionOfConcreteFamily X) p₁
  have hM : ∀ v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F),
      v ᵥ* (γ'⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) :=
    fun v hv ↦ Submodule.smul_le_right ((hlat' v).mp hv)
  obtain ⟨q, a, hq0, -, hpic_unif⟩ := exists_uniform_pic_relation_of_rm_moebius (hr3 := hr3)
    hpad hT X hγ' hM
  let K_pic : ℕ := (4 * q) * (Ideal.absNorm 𝔟) ^ 2
  have hK_pic : 0 < K_pic := by
    have : Ideal.absNorm 𝔟 ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr h𝔟; positivity
  -- Step 1: Descend level-section compatibility to `Spec (.of K)` using `alg₁`
  have hsec_K (ω : RMLevelIndex P₀ e (r ^ i * (r * r * n))) :
      rmConcreteFamilyFieldLevelSection X p₁ ω ≫ (AbelianScheme.toOverHom (Q_𝔟.π ≫ eK.hom)).left =
        rmConcreteFamilyFieldLevelSection X p₂
          (rmLevelIndexMapOfMatrix P₀ e (r ^ i * (r * r * n)) (γ'⁻¹ : Matrix (Fin 2) (Fin 2) F) hM ω) :=
    @descend_level_section_of_moebius F _ _ _ P₀ p0 e he n r hn hr i _ O _ ιO (by omega) C X K _ alg₁
      p₁ p₂ γ' hγ' hM τ₁ h11 h12 (Q_𝔟.π ≫ eK.hom) heK₁ ω
  -- Step 2: Descend `K_pic` Picard identity to `Spec (.of K)` using `alg₁`
  let f₁_K : A₁_K.toScheme ⟶ X.A_U.left := (X.toFamily p₁).left
  let f₂_K : A₂_K.toScheme ⟶ X.A_U.left := (X.toFamily p₂).left
  let N₁_K : Pic A₁_K.toScheme := (X.N_U.pull f₁_K).picClass
  let N₂_K : Pic A₂_K.toScheme := (X.N_U.pull f₂_K).picClass
  have hpic_K : K_pic • N₂_K.pull (AbelianScheme.toOverHom eK.hom).left =
      (2 • N₁_K.pull (AbelianScheme.toOverHom (rm₁_K.act (a + 1))).left -
        2 • N₁_K.pull (AbelianScheme.toOverHom (rm₁_K.act a)).left - 2 • N₁_K).pull
          (AbelianScheme.toOverHom (quotientDual Q_𝔟)).left := by
    let : Algebra K ℂ := alg₁
    have : CharZero K := RingHom.charZero (algebraMap K ℂ)
    have : IsIntegral Q_𝔟.quotient.toScheme := isIntegral_abelianScheme_over_field Q_𝔟.quotient
    let _ : AddGrpObj Q_𝔟.quotient.toOver := abelianSchemeAddGrpObj Q_𝔟.quotient
    let _ : IsCommAddMonObj Q_𝔟.quotient.toOver := abelianSchemeIsCommAddMonObj Q_𝔟.quotient
    let _ : New.IsAbelianScheme Q_𝔟.quotient.toOver :=
      { toSmooth := Q_𝔟.quotient.smooth, toIsProper := Q_𝔟.quotient.isProper
        nsmul_surjective := fun m hm ↦ by
          rw [← mulByNatOver_eq_nsmul_id (A := Q_𝔟.quotient) rfl m]
          exact surjective_mulByNat_of_isUnit Q_𝔟.quotient (isUnit_natCast_specField K hm) }
    refine picClass_eq_of_baseChange_complex Q_𝔟.quotient.toOver ?_
    change (K_pic • N₂_K.pull (AbelianScheme.toOverHom eK.hom).left).pull (BoundaryFrame.bcFst Q_𝔟.quotient η₁) =
      ((2 • N₁_K.pull (AbelianScheme.toOverHom (rm₁_K.act (a + 1))).left -
        2 • N₁_K.pull (AbelianScheme.toOverHom (rm₁_K.act a)).left - 2 • N₁_K).pull
          (AbelianScheme.toOverHom (quotientDual Q_𝔟)).left).pull (BoundaryFrame.bcFst Q_𝔟.quotient η₁)
    obtain ⟨hL, hR⟩ := pull_picK_sides X p₁ p₂ η₁ h11 h12 Q_𝔟 eK K_pic a
    rw [hL, hR]
    let Q_ℂ₁ := Q_𝔟.quotient.baseChange η₁
    let _ : AddGrpObj Q_ℂ₁.toOver := abelianSchemeAddGrpObj Q_ℂ₁
    let _ : IsCommAddMonObj Q_ℂ₁.toOver := abelianSchemeIsCommAddMonObj Q_ℂ₁
    let _ : AddObj ((rmAbelianScheme X).baseChange (X.ηU (γ' • τ₁))).toOver :=
      (inferInstance : AddObj (X.fiber (X.ηU (γ' • τ₁))))
    let e₁ : Q_ℂ₁ ≅ (rmAbelianScheme X).baseChange (X.ηU (γ' • τ₁)) :=
      (AbelianScheme.baseChangeFunctor η₁).mapIso eK ≪≫ eA₂₁
    let f₁ : Q_ℂ₁.toOver ≅ X.fiber (X.ηU (γ' • τ₁)) := AbelianScheme.toOverFunctor.mapIso e₁
    have : New.IsAdditive f₁.hom :=
      isAdditive_toOverHom_of_mul_eq_add (A := Q_ℂ₁) (Q := (rmAbelianScheme X).baseChange (X.ηU (γ' • τ₁)))
        rfl (rmAbelianScheme_baseChange_mul_eq_add X _) e₁.hom
    let φ₁ : X.fiber (X.ηU τ₁) ⟶ X.fiber (X.ηU (γ' • τ₁)) :=
      AbelianScheme.toOverHom (eA₁₁.inv ≫ BoundaryFrame.baseChangeMap η₁ (Q_𝔟.π ≫ eK.hom) ≫ eA₂₁.hom)
    let π_d₁ := BoundaryFrame.baseChangeMap η₁ (quotientDual Q_𝔟)
    let m₁ : Q_ℂ₁.toScheme ⟶ (X.fiber (X.ηU τ₁)).left :=
      (AbelianScheme.toOverHom π_d₁).left ≫ (AbelianScheme.toOverHom eA₁₁.hom).left
    have hpar_f₁ := parallelogram_pull_fiberBundle X (γ' • τ₁) f₁.hom
    have hm₁_eq : m₁ ≫ φ₁.left = (Ideal.absNorm 𝔟 • 𝟙 Q_ℂ₁.toOver).left ≫ f₁.hom.left := by
      have h1 : (π_d₁ ≫ eA₁₁.hom) ≫ (eA₁₁.inv ≫ BoundaryFrame.baseChangeMap η₁ (Q_𝔟.π ≫ eK.hom) ≫ eA₂₁.hom) =
          (π_d₁ ≫ BoundaryFrame.baseChangeMap η₁ Q_𝔟.π) ≫ e₁.hom := by
        rw [Category.assoc π_d₁, ← Category.assoc eA₁₁.hom, eA₁₁.hom_inv_id, Category.id_comp]
        have hmap : BoundaryFrame.baseChangeMap η₁ (Q_𝔟.π ≫ eK.hom) =
            BoundaryFrame.baseChangeMap η₁ Q_𝔟.π ≫ BoundaryFrame.baseChangeMap η₁ eK.hom :=
          (AbelianScheme.baseChangeFunctor η₁).map_comp Q_𝔟.π eK.hom
        rw [hmap, Category.assoc, Category.assoc]
        rfl
      have h2 : m₁ ≫ φ₁.left = (AbelianScheme.toOverHom ((π_d₁ ≫ eA₁₁.hom) ≫
          (eA₁₁.inv ≫ BoundaryFrame.baseChangeMap η₁ (Q_𝔟.π ≫ eK.hom) ≫ eA₂₁.hom))).left := by
        rw [AbelianScheme.toOverHom_comp, Over.comp_left, AbelianScheme.toOverHom_comp,
          Over.comp_left]; rfl
      rw [h2, h1, AbelianScheme.toOverHom_comp, Over.comp_left,
        toOverHom_baseChangeMap_quotientDual_comp_pi,
        point_zpow_nat_eq_nsmul_of_mul_eq_add (A := Q_ℂ₁) rfl]
      rfl
    have hsub : (4 * q) • (X.fiberBundle (X.ηU (γ' • τ₁))).picClass.pull φ₁.left =
        2 • (X.fiberBundle (X.ηU τ₁)).picClass.pull ((a + 1) • 𝟙 (X.fiber (X.ηU τ₁))).left -
          2 • (X.fiberBundle (X.ηU τ₁)).picClass.pull (a • 𝟙 (X.fiber (X.ηU τ₁))).left -
          2 • (X.fiberBundle (X.ηU τ₁)).picClass := by
      rw [sub_sub, eq_sub_iff_add_eq]; simpa only [add_assoc] using hpic_unif τ₁ φ₁ heK₁
    have hpull := congrArg (Pic.pull m₁) hsub
    rw [map_nsmul, ← Pic.pull_comp, hm₁_eq, Pic.pull_comp,
      pull_nsmul_eq_sq_smul hpar_f₁ (Ideal.absNorm 𝔟), ← mul_smul] at hpull
    exact hpull
  -- Step 3: Compare `eK` at `alg₂` with Stage 1's standard iso at `τ₂`
  obtain ⟨φ₂, φ₂_d, hM₂, hφ₂_add, -, -, -, hφ₂_exp, -, hl₂, hr₂, hker₂⟩ :=
    exists_rm_moebius_ideal_isogeny (hr3 := hr3) hpad hT X hγ' h𝔟 hlat' τ₂
  let _ : New.IsAdditive φ₂ := hφ₂_add
  obtain ⟨e_std, he_std⟩ := exists_abelianIso_idealQuotient_fieldBaseChange_complex X p₁ η₂
    h21 Q_𝔟 φ₂ φ₂_d hM₂ hl₂ hr₂ hker₂
  let Q_ℂ₂ := Q_𝔟.quotient.baseChange η₂
  let _ : AddGrpObj Q_ℂ₂.toOver := abelianSchemeAddGrpObj Q_ℂ₂
  let _ : IsCommAddMonObj Q_ℂ₂.toOver := abelianSchemeIsCommAddMonObj Q_ℂ₂
  let _ : AddObj ((rmAbelianScheme X).baseChange (X.ηU (γ' • τ₂))).toOver :=
    (inferInstance : AddObj (X.fiber (X.ηU (γ' • τ₂))))
  let e_desc : Q_ℂ₂ ≅ (rmAbelianScheme X).baseChange (X.ηU (γ' • τ₂)) :=
    (AbelianScheme.baseChangeFunctor η₂).mapIso eK ≪≫ eA₂₂
  let f_desc : Q_ℂ₂.toOver ≅ X.fiber (X.ηU (γ' • τ₂)) := AbelianScheme.toOverFunctor.mapIso e_desc
  let f_std : Q_ℂ₂.toOver ≅ X.fiber (X.ηU (γ' • τ₂)) := AbelianScheme.toOverFunctor.mapIso e_std
  have : New.IsAdditive f_desc.hom :=
    isAdditive_toOverHom_of_mul_eq_add (A := Q_ℂ₂) (Q := (rmAbelianScheme X).baseChange (X.ηU (γ' • τ₂)))
      rfl (rmAbelianScheme_baseChange_mul_eq_add X _) e_desc.hom
  have : New.IsAdditive f_std.hom :=
    isAdditive_toOverHom_of_mul_eq_add (A := Q_ℂ₂) (Q := (rmAbelianScheme X).baseChange (X.ηU (γ' • τ₂)))
      rfl (rmAbelianScheme_baseChange_mul_eq_add X _) e_std.hom
  let π_d₂ := BoundaryFrame.baseChangeMap η₂ (quotientDual Q_𝔟)
  let eA₁₂L : (A₁_K.baseChange η₂).toOver.left ⟶ (X.fiber (X.ηU τ₂)).left :=
    (AbelianScheme.toOverHom eA₁₂.hom).left
  let m₂ : Q_ℂ₂.toOver.left ⟶ (X.fiber (X.ηU τ₂)).left := (AbelianScheme.toOverHom π_d₂).left ≫ eA₁₂L
  have hfacL : (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η₂ Q_𝔟.π)).left ≫
        f_std.hom.left = eA₁₂L ≫ φ₂.left := by
    have h1 := congrArg Over.Hom.left he_std
    rw [AbelianScheme.toOverHom_comp, Over.comp_left] at h1
    exact h1
  have hpic_rhs_eq : K_pic • (X.fiberBundle (X.ηU (γ' • τ₂))).picClass.pull f_desc.hom.left =
      K_pic • (X.fiberBundle (X.ηU (γ' • τ₂))).picClass.pull f_std.hom.left := by
    obtain ⟨hL2, hR2⟩ := pull_picK_sides X p₁ p₂ η₂ h21 h22 Q_𝔟 eK K_pic a
    have hdesc_eq := hL2.symm.trans ((congrArg (Pic.pull (BoundaryFrame.bcFst Q_𝔟.quotient η₂)) hpic_K).trans hR2)
    have hpar_std := parallelogram_pull_fiberBundle X (γ' • τ₂) f_std.hom
    have hm₂_eq : m₂ ≫ φ₂.left = (Ideal.absNorm 𝔟 • 𝟙 Q_ℂ₂.toOver).left ≫ f_std.hom.left := by
      calc m₂ ≫ φ₂.left
          = (AbelianScheme.toOverHom π_d₂).left ≫ (eA₁₂L ≫ φ₂.left) := Category.assoc ..
        _ = (AbelianScheme.toOverHom π_d₂).left ≫
              ((AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η₂ Q_𝔟.π)).left ≫ f_std.hom.left) := by
              rw [← hfacL]
        _ = (AbelianScheme.toOverHom (π_d₂ ≫ BoundaryFrame.baseChangeMap η₂ Q_𝔟.π)).left ≫ f_std.hom.left := by
              rw [AbelianScheme.toOverHom_comp, Over.comp_left, Category.assoc]
        _ = (Ideal.absNorm 𝔟 • 𝟙 Q_ℂ₂.toOver).left ≫ f_std.hom.left := by
              rw [toOverHom_baseChangeMap_quotientDual_comp_pi,
                point_zpow_nat_eq_nsmul_of_mul_eq_add (A := Q_ℂ₂) rfl]
    have hstd_eq : K_pic • (X.fiberBundle (X.ηU (γ' • τ₂))).picClass.pull f_std.hom.left =
        (2 • (X.fiberBundle (X.ηU τ₂)).picClass.pull ((a + 1) • 𝟙 (X.fiber (X.ηU τ₂))).left -
          2 • (X.fiberBundle (X.ηU τ₂)).picClass.pull (a • 𝟙 (X.fiber (X.ηU τ₂))).left -
          2 • (X.fiberBundle (X.ηU τ₂)).picClass).pull m₂ := by
      have hsub : (4 * q) • (X.fiberBundle (X.ηU (γ' • τ₂))).picClass.pull φ₂.left =
          2 • (X.fiberBundle (X.ηU τ₂)).picClass.pull ((a + 1) • 𝟙 (X.fiber (X.ηU τ₂))).left -
            2 • (X.fiberBundle (X.ηU τ₂)).picClass.pull (a • 𝟙 (X.fiber (X.ηU τ₂))).left -
            2 • (X.fiberBundle (X.ηU τ₂)).picClass := by
        rw [sub_sub, eq_sub_iff_add_eq]; simpa only [add_assoc] using hpic_unif τ₂ φ₂ hφ₂_exp
      have hpull := congrArg (Pic.pull m₂) hsub
      rw [map_nsmul, ← Pic.pull_comp, hm₂_eq, Pic.pull_comp,
        pull_nsmul_eq_sq_smul hpar_std (Ideal.absNorm 𝔟), ← mul_smul] at hpull
      exact hpull
    exact hdesc_eq.trans hstd_eq.symm
  let pts₂ : RMLevelIndex P₀ e (r ^ i * (r * r * n)) → (𝟙_ (Over (Spec (.of ℂ))) ⟶ Q_ℂ₂.toOver) :=
    fun ω ↦ baseChangeSection Q_𝔟.quotient η₂
      (rmConcreteFamilyFieldLevelSection X p₁ ω ≫ (AbelianScheme.toOverHom Q_𝔟.π).left)
      (by rw [Category.assoc, Over.w (AbelianScheme.toOverHom Q_𝔟.π),
        rmConcreteFamilyFieldLevelSection_comp X p₁ ω])
  have hpts₂_fac (ω : RMLevelIndex P₀ e (r ^ i * (r * r * n))) :
      pts₂ ω = baseChangeSection A₁_K η₂ (rmConcreteFamilyFieldLevelSection X p₁ ω)
        (rmConcreteFamilyFieldLevelSection_comp X p₁ ω) ≫
        AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η₂ Q_𝔟.π) := by
    apply Over.OverMorphism.ext; refine bc_hom_ext ?_ ?_
    · rw [baseChangeSection_fst, Over.comp_left, Category.assoc, baseChangeMap_left_comp_bcFst,
        ← Category.assoc (baseChangeSection A₁_K ..).left, baseChangeSection_fst, Category.assoc]
    · rw [baseChangeSection_snd, Over.comp_left, Category.assoc, baseChangeMap_left_comp_bcSnd,
        baseChangeSection_snd]
  have hpts₂_std (ω : RMLevelIndex P₀ e (r ^ i * (r * r * n))) :
      pts₂ ω ≫ f_std.hom = X.fiberSections (X.ηU (γ' • τ₂))
        (rmLevelIndexMapOfMatrix P₀ e (r ^ i * (r * r * n)) (γ'⁻¹ : Matrix (Fin 2) (Fin 2) F) hM ω) := by
    have hstep : pts₂ ω ≫ f_std.hom = X.fiberSections (X.ηU τ₂) ω ≫ φ₂ := by
      apply Over.OverMorphism.ext
      have h1 : (pts₂ ω).left =
          (baseChangeSection A₁_K η₂ (rmConcreteFamilyFieldLevelSection X p₁ ω)
            (rmConcreteFamilyFieldLevelSection_comp X p₁ ω)).left ≫
          (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η₂ Q_𝔟.π)).left :=
        congrArg Over.Hom.left (hpts₂_fac ω)
      have h3 : (baseChangeSection A₁_K η₂ (rmConcreteFamilyFieldLevelSection X p₁ ω)
            (rmConcreteFamilyFieldLevelSection_comp X p₁ ω)).left ≫ eA₁₂L =
          (X.fiberSections (X.ηU τ₂) ω).left :=
        congrArg Over.Hom.left (baseChangeSection_rmConcreteFamilyFieldLevelSection X p₁ η₂ h21 ω)
      change (pts₂ ω).left ≫ f_std.hom.left =
        (X.fiberSections (X.ηU τ₂) ω).left ≫ φ₂.left
      rw [h1, Category.assoc, hfacL, ← Category.assoc, h3]
    rw [hstep]
    exact fiberSections_comp_rm_moebius_isogeny X hγ' hM τ₂ φ₂ hφ₂_exp ω
  have hpts₂_desc (ω : RMLevelIndex P₀ e (r ^ i * (r * r * n))) :
      pts₂ ω ≫ f_desc.hom = X.fiberSections (X.ηU (γ' • τ₂))
        (rmLevelIndexMapOfMatrix P₀ e (r ^ i * (r * r * n)) (γ'⁻¹ : Matrix (Fin 2) (Fin 2) F) hM ω) := by
    have h1 : pts₂ ω ≫ AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η₂ eK.hom) =
        baseChangeSection A₂_K η₂
          (rmConcreteFamilyFieldLevelSection X p₂
            (rmLevelIndexMapOfMatrix P₀ e (r ^ i * (r * r * n)) (γ'⁻¹ : Matrix (Fin 2) (Fin 2) F) hM ω))
          (rmConcreteFamilyFieldLevelSection_comp X p₂ _) := by
      apply Over.OverMorphism.ext; refine bc_hom_ext ?_ ?_
      · rw [Over.comp_left, Category.assoc, baseChangeMap_left_comp_bcFst,
          ← Category.assoc (pts₂ ω).left, baseChangeSection_fst, Category.assoc, Category.assoc,
          ← Over.comp_left, ← AbelianScheme.toOverHom_comp, hsec_K ω, baseChangeSection_fst]
      · rw [Over.comp_left, Category.assoc, baseChangeMap_left_comp_bcSnd, baseChangeSection_snd,
          baseChangeSection_snd]
    change pts₂ ω ≫ AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η₂ eK.hom ≫ eA₂₂.hom) = _
    rw [AbelianScheme.toOverHom_comp, ← Category.assoc, h1]
    exact baseChangeSection_rmConcreteFamilyFieldLevelSection X p₂ η₂ h22 _
  have hfeq : f_desc = f_std :=
    rm_iso_unique_of_picPow_and_level X (γ' • τ₂) f_desc f_std hK_pic hpic_rhs_eq pts₂
      (fun ω ↦ (hpts₂_desc ω).trans (hpts₂_std ω).symm)
      (fun ω ↦ by
        obtain ⟨ω', hω'⟩ := rm_expMap_rmLevelLift_base_eq_fiberSection X (γ' • τ₂) ω
        obtain ⟨a', ha'⟩ := rmLevelIndexMapOfMatrix_surjective_of_coprime P₀ e (r ^ i * (r * r * n))
          hlat' hM hcop ω'
        exact ⟨a', by rw [hpts₂_desc a', ha', hω']⟩)
  intro z
  have hmap_eq : AbelianScheme.toOverHom
        (eA₁₂.inv ≫ BoundaryFrame.baseChangeMap η₂ (Q_𝔟.π ≫ eK.hom) ≫ eA₂₂.hom) = φ₂ := by
    have hcomp : BoundaryFrame.baseChangeMap η₂ (Q_𝔟.π ≫ eK.hom) ≫ eA₂₂.hom =
        BoundaryFrame.baseChangeMap η₂ Q_𝔟.π ≫ e_desc.hom := by
      have hmap : BoundaryFrame.baseChangeMap η₂ (Q_𝔟.π ≫ eK.hom) =
          BoundaryFrame.baseChangeMap η₂ Q_𝔟.π ≫ BoundaryFrame.baseChangeMap η₂ eK.hom :=
        (AbelianScheme.baseChangeFunctor η₂).map_comp Q_𝔟.π eK.hom
      rw [hmap, Category.assoc]; rfl
    have heq_std : f_desc.hom.left = f_std.hom.left := congrArg (fun k ↦ k.hom.left) hfeq
    apply Over.OverMorphism.ext
    let eA₁₂InvL : (X.fiber (X.ηU τ₂)).left ⟶ (A₁_K.baseChange η₂).toOver.left :=
      (AbelianScheme.toOverHom eA₁₂.inv).left
    have hinv : eA₁₂InvL ≫ eA₁₂L = 𝟙 (X.fiber (X.ηU τ₂)).left := by
      change (AbelianScheme.toOverHom eA₁₂.inv).left ≫ (AbelianScheme.toOverHom eA₁₂.hom).left = _
      rw [← Over.comp_left, ← AbelianScheme.toOverHom_comp, eA₁₂.inv_hom_id,
        AbelianScheme.toOverHom_id]; rfl
    have hmid : (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η₂ (Q_𝔟.π ≫ eK.hom) ≫ eA₂₂.hom)).left =
        (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η₂ Q_𝔟.π)).left ≫ f_desc.hom.left := by
      rw [hcomp, AbelianScheme.toOverHom_comp, Over.comp_left]; rfl
    change eA₁₂InvL ≫ (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η₂ (Q_𝔟.π ≫ eK.hom) ≫ eA₂₂.hom)).left = _
    rw [hmid, heq_std, hfacL]
    change eA₁₂InvL ≫ (eA₁₂L ≫ φ₂.left) = φ₂.left
    rw [← Category.assoc, hinv, Category.id_comp]
  rw [hmap_eq]
  exact hφ₂_exp z

end TwistedPointCoprime

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
