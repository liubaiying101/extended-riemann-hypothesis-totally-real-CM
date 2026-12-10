module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeBaseChangeIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.BaseChangeSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.TwistedPointCoprime
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AutInvariance
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AutInvarianceCoprime
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.CoprimeRep
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.MoebiusKernel
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.QuotientComplex
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.SchemeDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.SemilinearConj
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.TwistedPointBase
import Lib.Shimura.ArcExtension
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.GroupScheme.Separated

/-!
# Unconditional Evaluation of Descended RM Möbius Isomorphisms at Twisted Complex Points

Proves `descend_moebius_iso_unique_at_point` for any nonzero integral ideal `𝔞` (without coprimality
assumptions): if `eK : Q.quotient ≅ A₂_K` over `Spec (.of K)` matches `rmMoebiusMap 1 γ τ₁` at
`alg₁ : Algebra K ℂ`, then it matches `rmMoebiusMap 1 γ τ₂` at any second `alg₂ : Algebra K ℂ`
mapping to `(τ₂, γ • τ₂)`.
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

section TwistedPointUniqueness

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P₀ p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {i : ℕ}
  [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}

private lemma baseChangeComp_rmAct_inv {hr1 : 1 < r} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C) {S : Scheme.{0}}
    (p : S ⟶ X.U_ab.toScheme) (η : Spec (.of ℂ) ⟶ S) {q' : Spec (.of ℂ) ⟶ X.U_ab.toScheme}
    (hq' : η ≫ p = q') (d : 𝓞 F) :
    (abelianBaseChangeCompIso (rmAbelianScheme X) p η ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange hq')).inv ≫
      (rmActionBaseChange (rmActionBaseChange (rmActionOfConcreteFamily X) p) η).act d =
    (rmActionBaseChange (rmActionOfConcreteFamily X) q').act d ≫
      (abelianBaseChangeCompIso (rmAbelianScheme X) p η ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange hq')).inv := by
  subst hq'
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  simpa only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id] using
    abelianBaseChangeCompIso_rmAct (rmAbelianScheme X) (rmActionOfConcreteFamily X) p η d

private lemma baseChangeComp_eqToHom_tau {hr1 : 1 < r} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C) {S : Scheme.{0}}
    (p : S ⟶ X.U_ab.toScheme) (η : Spec (.of ℂ) ⟶ S) {τ' τ'' : HilbertHalfSpace F}
    (h : τ' = τ'') (h' : η ≫ p = X.ηU τ') (h'' : η ≫ p = X.ηU τ'') :
    (abelianBaseChangeCompIso (rmAbelianScheme X) p η ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange h'')).hom =
    (abelianBaseChangeCompIso (rmAbelianScheme X) p η ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange h')).hom ≫
      eqToHom (congrArg (fun τ ↦ (rmAbelianScheme X).baseChange (X.ηU τ)) h) := by
  subst h; simp

private lemma expMap_comp_rmAct_comp {hr1 : 1 < r} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C) (τ τ' : HilbertHalfSpace F) (d : 𝓞 F)
    (g : (rmAbelianScheme X).baseChange (X.ηU τ) ⟶ (rmAbelianScheme X).baseChange (X.ηU τ'))
    (z : RMComplexSpace F) :
    (X.u τ).expMap z ≫
        AbelianScheme.toOverHom
          ((rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ)).act d ≫ g) =
      (X.u τ).expMap (rmIntAction d z) ≫ AbelianScheme.toOverHom g := by
  have h1 : (X.u τ).expMap z ≫
        AbelianScheme.toOverHom ((rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ)).act d) =
      (X.u τ).expMap (rmIntAction d z) := by
    rw [rmConcreteFamily_fiber_rmAct_eq_smul, ← X.u_smul]
  apply Over.OverMorphism.ext
  have hL : ((X.u τ).expMap z).left ≫
        (AbelianScheme.toOverHom ((rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ)).act d)).left =
      ((X.u τ).expMap (rmIntAction d z)).left := congrArg Over.Hom.left h1
  have hsplit : (AbelianScheme.toOverHom
        ((rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ)).act d ≫ g)).left =
      (AbelianScheme.toOverHom ((rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ)).act d)).left ≫
        (AbelianScheme.toOverHom g).left := by
    rw [AbelianScheme.toOverHom_comp, Over.comp_left]
  exact (congrArg (((X.u τ).expMap z).left ≫ ·) hsplit).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (AbelianScheme.toOverHom g).left) hL))

private lemma expMap_comp_comp_eqToHom_tau {hr1 : 1 < r} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C) {τ τ' τ'' : HilbertHalfSpace F}
    (h : τ' = τ'')
    (g : (rmAbelianScheme X).baseChange (X.ηU τ) ⟶ (rmAbelianScheme X).baseChange (X.ηU τ'))
    (z : RMComplexSpace F) (v : RMComplexSpace F)
    (hg : (X.u τ).expMap z ≫ AbelianScheme.toOverHom g = (X.u τ').expMap v) :
    (X.u τ).expMap z ≫
        AbelianScheme.toOverHom
          (g ≫ eqToHom (congrArg (fun t ↦ (rmAbelianScheme X).baseChange (X.ηU t)) h)) =
      (X.u τ'').expMap v := by
  subst h; simpa using hg

/-- **Unconditional twisted-point uniqueness** (all nonzero integral ideals `𝔞`, no coprimality
assumption): if `eK : Q.quotient ≅ A₂_K` over `Spec (.of K)` matches `rmMoebiusMap 1 γ τ₁` at
`alg₁`, then `eK` matches `rmMoebiusMap 1 γ τ₂` at `alg₂`. -/
theorem descend_moebius_iso_unique_at_point
    {hr3 : 3 ≤ r} (hpad : RMHasPadding F r 1) [Fintype (RMLevelIndex P₀ e (r * r * n))]
    [IsNoetherianRing O] (hT : IsUnit (Nat.card (RMLevelIndex P₀ e (r * r * n)) : O))
    {C : RMLevelClosure P₀ he hn hr (by omega) i ιO}
    (X : RMConcreteFamily P₀ he hn hr (by omega) i ιO C)
    {K : Type} [Field K] (alg₁ alg₂ : Algebra K ℂ)
    (p₁ p₂ : Spec (.of K) ⟶ X.U_ab.toScheme)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥)
    (hlat : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔞 • polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F))
    {τ₁ τ₂ : HilbertHalfSpace F}
    (h11 : @specAlgMap K ℂ _ _ alg₁ ≫ p₁ = X.ηU τ₁)
    (h12 : @specAlgMap K ℂ _ _ alg₁ ≫ p₂ = X.ηU (γ • τ₁))
    (h21 : @specAlgMap K ℂ _ _ alg₂ ≫ p₁ = X.ηU τ₂)
    (h22 : @specAlgMap K ℂ _ _ alg₂ ≫ p₂ = X.ηU (γ • τ₂))
    {g : ℕ} {hN_K : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(Spec (.of K), ⊤))}
    (Q : QuotientAbelianData g
      (idealTorsion ((rmAbelianScheme X).baseChange p₁)
        (rmActionBaseChange (rmActionOfConcreteFamily X) p₁) 𝔞 h𝔞 hN_K)
      ((rmAbelianScheme X).baseChange p₁)
      (idealTorsionι ((rmAbelianScheme X).baseChange p₁)
        (rmActionBaseChange (rmActionOfConcreteFamily X) p₁) 𝔞 h𝔞 hN_K))
    (eK : Q.quotient ≅ (rmAbelianScheme X).baseChange p₂)
    (heK₁ :
      let η₁ := @specAlgMap K ℂ _ _ alg₁
      let eA₁₁ := abelianBaseChangeCompIso (rmAbelianScheme X) p₁ η₁ ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange h11)
      let eA₂₁ := abelianBaseChangeCompIso (rmAbelianScheme X) p₂ η₁ ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange h12)
      ∀ z : RMComplexSpace F,
        (X.u τ₁).expMap z ≫
            AbelianScheme.toOverHom
              (eA₁₁.inv ≫ BoundaryFrame.baseChangeMap η₁ (Q.π ≫ eK.hom) ≫ eA₂₁.hom) =
          (X.u (γ • τ₁)).expMap (rmMoebiusMap 1 γ τ₁ z)) :
    let η₂ := @specAlgMap K ℂ _ _ alg₂
    let eA₁₂ := abelianBaseChangeCompIso (rmAbelianScheme X) p₁ η₂ ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange h21)
    let eA₂₂ := abelianBaseChangeCompIso (rmAbelianScheme X) p₂ η₂ ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange h22)
    ∀ z : RMComplexSpace F,
      (X.u τ₂).expMap z ≫
          AbelianScheme.toOverHom
            (eA₁₂.inv ≫ BoundaryFrame.baseChangeMap η₂ (Q.π ≫ eK.hom) ≫ eA₂₂.hom) =
        (X.u (γ • τ₂)).expMap (rmMoebiusMap 1 γ τ₂ z) := by
  intro η₂ eA₁₂ eA₂₂
  let η₁ := @specAlgMap K ℂ _ _ alg₁
  let : Algebra K ℂ := alg₁
  have : CharZero K := RingHom.charZero (algebraMap K ℂ)
  have hcard0 : Nat.card (RMLevelIndex P₀ e (r ^ i * (r * r * n))) ≠ 0 :=
    (@Nat.card_pos (RMLevelIndex P₀ e (r ^ i * (r * r * n))) ⟨0⟩ _).ne'
  obtain ⟨𝔟, b, α, γ', h𝔟, hcop, hb0, -, -, hγ', hsmul, hlat', hmoeb⟩ :=
    exists_rescaled_coprime_moebius hγ h𝔞 hlat hcard0
  have hN_𝔟_K : IsUnit ((Ideal.absNorm 𝔟 : ℕ) : Γ(Spec (.of K), ⊤)) :=
    isUnit_natCast_specField K (Ideal.absNorm_eq_zero_iff.not.mpr h𝔟)
  let g' := Module.finrank ℚ F
  have : SmoothOfRelativeDimension g' (rmAbelianScheme X).toOver.hom := X.relDim
  let A₁_K := (rmAbelianScheme X).baseChange p₁
  let A₂_K := (rmAbelianScheme X).baseChange p₂
  let rm₁_K := rmActionBaseChange (rmActionOfConcreteFamily X) p₁
  have : SmoothOfRelativeDimension g' A₁_K.toOver.hom := smooth_baseChange (rmAbelianScheme X) g' p₁
  let Q_𝔟 := idealQuotient g' A₁_K rm₁_K (rmConcreteFamilyFiberClosedInProjSpace X p₁) 𝔟 h𝔟 hN_𝔟_K
  have h12' : η₁ ≫ p₂ = X.ηU (γ' • τ₁) := by rw [hsmul τ₁]; exact h12
  have h22' : η₂ ≫ p₂ = X.ηU (γ' • τ₂) := by rw [hsmul τ₂]; exact h22
  obtain ⟨φ', φ'_d, hM', hφ'_add, -, -, -, hφ'_exp, -, hl', hr', hker'⟩ :=
    exists_rm_moebius_ideal_isogeny (hr3 := hr3) hpad hT X hγ' h𝔟 hlat' τ₁
  let : New.IsAdditive φ' := hφ'_add
  obtain ⟨e_𝔟, he_𝔟⟩ := exists_abelianIso_idealQuotient_fieldBaseChange_complex X p₁ η₁
    h11 Q_𝔟 φ' φ'_d hM' hl' hr' hker'
  let eA₂₁' := abelianBaseChangeCompIso (rmAbelianScheme X) p₂ η₁ ≪≫
    eqToIso (congrArg (rmAbelianScheme X).baseChange h12')
  let eℂ' : Q_𝔟.quotient.baseChange η₁ ≅ A₂_K.baseChange η₁ := e_𝔟 ≪≫ eA₂₁'.symm
  have heℂ'_aut (σ : ℂ ≃ₐ[K] ℂ) :
      (autAction Q_𝔟.quotient.toOver.hom σ).hom ≫ (AbelianScheme.toOverHom eℂ'.hom).left =
        (AbelianScheme.toOverHom eℂ'.hom).left ≫ (autAction A₂_K.toOver.hom σ).hom := by
    have hσ₂' : New.specMap σ.toRingHom ≫ X.ηU (γ' • τ₁) = X.ηU (γ' • τ₁) := by
      rw [← h12', ← Category.assoc]; exact congrArg (· ≫ p₂) (autSpec_hom_specAlgMap σ)
    have hφ'_comm := fiberMap_comm_rm_moebius_isogeny (hr3 := hr3) hpad hT X p₁ hγ' h𝔟 hlat'
      h11 σ hσ₂' φ' hφ'_exp
    have hfac : BoundaryFrame.baseChangeMap η₁ Q_𝔟.π ≫ eℂ'.hom ≫ eA₂₁'.hom =
        BoundaryFrame.baseChangeMap η₁ Q_𝔟.π ≫ e_𝔟.hom := by simp [eℂ', Category.assoc]
    exact autInvariant_idealQuotient_iso X p₁ p₂ η₁ h11 h12' Q_𝔟 eℂ' φ'
      (by dsimp only; rw [hfac]; exact he_𝔟)
      (autSpec_hom_specAlgMap σ) hφ'_comm
  obtain ⟨eK'_sch, heK'_over, heK'_bc, -⟩ := complex_descend_schemeIso_of_autInvariant
    (K := K) Q_𝔟.quotient.toOver.hom A₂_K.toOver.hom
    { hom := (AbelianScheme.toOverHom eℂ'.hom).left
      inv := (AbelianScheme.toOverHom eℂ'.inv).left
      hom_inv_id := (show (AbelianScheme.toOverHom eℂ'.hom).left ≫
            (AbelianScheme.toOverHom eℂ'.inv).left =
          (AbelianScheme.toOverHom eℂ'.hom ≫ AbelianScheme.toOverHom eℂ'.inv).left from rfl).trans <|
        congrArg Over.Hom.left ((AbelianScheme.toOverHom_comp eℂ'.hom eℂ'.inv).symm.trans
          (by rw [eℂ'.hom_inv_id, AbelianScheme.toOverHom_id]))
      inv_hom_id := (show (AbelianScheme.toOverHom eℂ'.inv).left ≫
            (AbelianScheme.toOverHom eℂ'.hom).left =
          (AbelianScheme.toOverHom eℂ'.inv ≫ AbelianScheme.toOverHom eℂ'.hom).left from rfl).trans <|
        congrArg Over.Hom.left ((AbelianScheme.toOverHom_comp eℂ'.inv eℂ'.hom).symm.trans
          (by rw [eℂ'.inv_hom_id, AbelianScheme.toOverHom_id])) }
    (Over.w (AbelianScheme.toOverHom eℂ'.hom)) heℂ'_aut
  let eK' : Q_𝔟.quotient ≅ A₂_K :=
    abelianIso_of_schemeIso_baseChange eK'_sch heK'_over eℂ' heK'_bc
  have heK'_base : BoundaryFrame.baseChangeMap η₁ eK'.hom = eℂ'.hom := by
    apply AbelianScheme.toOverHom_injective; apply Over.OverMorphism.ext
    have hleft : (AbelianScheme.toOverHom eK'.hom).left = eK'_sch.hom :=
      abelianIso_of_schemeIso_baseChange_hom_left ..
    have hl : (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η₁ eK'.hom)).left =
        Descent.baseChangeMap (K := K) (L := ℂ) eK'_sch.hom heK'_over := by
      apply pullback.hom_ext
      · exact (pullback.lift_fst ..).trans
          ((congrArg (_ ≫ ·) hleft).trans (pullback.lift_fst ..).symm)
      · exact (pullback.lift_snd ..).trans (pullback.lift_snd ..).symm
    exact hl.trans heK'_bc
  have heK'₁ :
      let eA₁₁ := abelianBaseChangeCompIso (rmAbelianScheme X) p₁ η₁ ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange h11)
      ∀ z : RMComplexSpace F,
        (X.u τ₁).expMap z ≫
            AbelianScheme.toOverHom
              (eA₁₁.inv ≫ BoundaryFrame.baseChangeMap η₁ (Q_𝔟.π ≫ eK'.hom) ≫ eA₂₁'.hom) =
          (X.u (γ' • τ₁)).expMap (rmMoebiusMap 1 γ' τ₁ z) := by
    intro eA₁₁ z
    have hcomp : BoundaryFrame.baseChangeMap η₁ (Q_𝔟.π ≫ eK'.hom) ≫ eA₂₁'.hom =
        BoundaryFrame.baseChangeMap η₁ Q_𝔟.π ≫ e_𝔟.hom := by
      have hmap : BoundaryFrame.baseChangeMap η₁ (Q_𝔟.π ≫ eK'.hom) =
          BoundaryFrame.baseChangeMap η₁ Q_𝔟.π ≫ BoundaryFrame.baseChangeMap η₁ eK'.hom :=
        (AbelianScheme.baseChangeFunctor η₁).map_comp Q_𝔟.π eK'.hom
      rw [hmap, Category.assoc, heK'_base]; simp [eℂ', Category.assoc]
    have hmap_eq : AbelianScheme.toOverHom
          (eA₁₁.inv ≫ BoundaryFrame.baseChangeMap η₁ (Q_𝔟.π ≫ eK'.hom) ≫ eA₂₁'.hom) = φ' := by
      rw [hcomp, AbelianScheme.toOverHom_comp, he_𝔟]
      let g₁ : X.fiber (X.ηU τ₁) ⟶ (A₁_K.baseChange η₁).toOver := AbelianScheme.toOverHom eA₁₁.inv
      let g₂ : (A₁_K.baseChange η₁).toOver ⟶ X.fiber (X.ηU τ₁) := AbelianScheme.toOverHom eA₁₁.hom
      have h12_id : g₁ ≫ g₂ = 𝟙 (X.fiber (X.ηU τ₁)) := by
        change AbelianScheme.toOverHom eA₁₁.inv ≫ AbelianScheme.toOverHom eA₁₁.hom = _
        rw [← AbelianScheme.toOverHom_comp, eA₁₁.inv_hom_id, AbelianScheme.toOverHom_id]; rfl
      change g₁ ≫ (g₂ ≫ φ') = φ'
      rw [← Category.assoc, h12_id, Category.id_comp]
    rw [hmap_eq]
    exact hφ'_exp z
  have heK'₂ := descend_moebius_iso_unique_at_point_of_coprime (hr3 := hr3) hpad hT X alg₁ alg₂
    p₁ p₂ hγ' h𝔟 hlat' hcop h11 h12' h21 h22' Q_𝔟 eK' heK'₁
  -- Step 2: Prove `rm₁_K.act b ≫ Q.π ≫ eK.hom = rm₁_K.act α ≫ Q_𝔟.π ≫ eK'.hom` over `Spec (.of K)`
  have hrel_K : rm₁_K.act (b : 𝓞 F) ≫ Q.π ≫ eK.hom = rm₁_K.act α ≫ Q_𝔟.π ≫ eK'.hom := by
    apply AbelianScheme.toOverHom_injective
    refine overHom_ext_of_baseChange ?_
    let eA₁₁ := abelianBaseChangeCompIso (rmAbelianScheme X) p₁ η₁ ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange h11)
    let eA₂₁ := abelianBaseChangeCompIso (rmAbelianScheme X) p₂ η₁ ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange h12)
    have h_eq_bc : (Over.pullback η₁).map (AbelianScheme.toOverHom (rm₁_K.act (b : 𝓞 F) ≫ Q.π ≫ eK.hom)) =
        (Over.pullback η₁).map (AbelianScheme.toOverHom (rm₁_K.act α ≫ Q_𝔟.π ≫ eK'.hom)) := by
      change AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η₁ (rm₁_K.act (b : 𝓞 F) ≫ Q.π ≫ eK.hom)) =
        AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η₁ (rm₁_K.act α ≫ Q_𝔟.π ≫ eK'.hom))
      have : IsIso (AbelianScheme.toOverHom eA₁₁.inv) :=
        inferInstanceAs (IsIso (AbelianScheme.toOverFunctor.mapIso eA₁₁).inv)
      have : IsIso (AbelianScheme.toOverHom eA₂₁.hom) :=
        inferInstanceAs (IsIso (AbelianScheme.toOverFunctor.mapIso eA₂₁).hom)
      refine (cancel_epi (AbelianScheme.toOverHom eA₁₁.inv)).mp ?_
      refine (cancel_mono (AbelianScheme.toOverHom eA₂₁.hom)).mp ?_
      have hunit {Y : Over (Spec (.of ℂ))} (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y) :
          toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x := by
        apply Over.OverMorphism.ext; simp [ValuativeArc.genericPt]
      refine (isSeparatingFamily_atGeneric_of_surjective (X.u τ₁).surjective).hom_ext fun z ↦ ?_
      simp_rw [hunit]
      have hrm_comm (d : 𝓞 F) := baseChangeComp_rmAct_inv X p₁ η₁ h11 d
      have hL : (X.u τ₁).expMap z ≫
            (AbelianScheme.toOverHom eA₁₁.inv ≫
              AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η₁ (rm₁_K.act (b : 𝓞 F) ≫ Q.π ≫ eK.hom))) ≫
            AbelianScheme.toOverHom eA₂₁.hom =
          (X.u (γ • τ₁)).expMap (rmIntAction (b : 𝓞 F) (rmMoebiusMap 1 γ τ₁ z)) := by
        have hbc1 : eA₁₁.inv ≫ BoundaryFrame.baseChangeMap η₁ (rm₁_K.act (b : 𝓞 F) ≫ Q.π ≫ eK.hom) ≫ eA₂₁.hom =
            (rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ₁)).act (b : 𝓞 F) ≫
              (eA₁₁.inv ≫ BoundaryFrame.baseChangeMap η₁ (Q.π ≫ eK.hom) ≫ eA₂₁.hom) := by
          have hmap : BoundaryFrame.baseChangeMap η₁ (rm₁_K.act (b : 𝓞 F) ≫ Q.π ≫ eK.hom) =
              (rmActionBaseChange rm₁_K η₁).act (b : 𝓞 F) ≫ BoundaryFrame.baseChangeMap η₁ (Q.π ≫ eK.hom) :=
            (AbelianScheme.baseChangeFunctor η₁).map_comp (rm₁_K.act (b : 𝓞 F)) (Q.π ≫ eK.hom)
          rw [hmap, ← Category.assoc eA₁₁.inv, ← Category.assoc eA₁₁.inv, hrm_comm (b : 𝓞 F)]
          simp only [Category.assoc]; rfl
        have heq_f : (AbelianScheme.toOverHom eA₁₁.inv ≫
              AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η₁ (rm₁_K.act (b : 𝓞 F) ≫ Q.π ≫ eK.hom))) ≫
            AbelianScheme.toOverHom eA₂₁.hom =
            AbelianScheme.toOverHom ((rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ₁)).act (b : 𝓞 F) ≫
              (eA₁₁.inv ≫ BoundaryFrame.baseChangeMap η₁ (Q.π ≫ eK.hom) ≫ eA₂₁.hom)) := by
          simp only [← AbelianScheme.toOverHom_comp, Category.assoc, hbc1]
        exact (congrArg ((X.u τ₁).expMap z ≫ ·) heq_f).trans
          ((expMap_comp_rmAct_comp X τ₁ (γ • τ₁) (b : 𝓞 F) _ z).trans
            (by rw [heK₁, rmMoebiusMap_smul]))
      have hR : (X.u τ₁).expMap z ≫
            (AbelianScheme.toOverHom eA₁₁.inv ≫
              AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η₁ (rm₁_K.act α ≫ Q_𝔟.π ≫ eK'.hom))) ≫
            AbelianScheme.toOverHom eA₂₁.hom =
          (X.u (γ • τ₁)).expMap (rmIntAction α (rmMoebiusMap 1 γ' τ₁ z)) := by
        have hbc2 : eA₁₁.inv ≫ BoundaryFrame.baseChangeMap η₁ (rm₁_K.act α ≫ Q_𝔟.π ≫ eK'.hom) ≫ eA₂₁.hom =
            (rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ₁)).act α ≫
              (eA₁₁.inv ≫ BoundaryFrame.baseChangeMap η₁ (Q_𝔟.π ≫ eK'.hom) ≫ eA₂₁'.hom) ≫
              eqToHom (congrArg (fun τ ↦ (rmAbelianScheme X).baseChange (X.ηU τ)) (hsmul τ₁)) := by
          have hmap : BoundaryFrame.baseChangeMap η₁ (rm₁_K.act α ≫ Q_𝔟.π ≫ eK'.hom) =
              (rmActionBaseChange rm₁_K η₁).act α ≫ BoundaryFrame.baseChangeMap η₁ (Q_𝔟.π ≫ eK'.hom) :=
            (AbelianScheme.baseChangeFunctor η₁).map_comp (rm₁_K.act α) (Q_𝔟.π ≫ eK'.hom)
          rw [hmap, ← Category.assoc eA₁₁.inv, ← Category.assoc eA₁₁.inv, hrm_comm α]
          rw [baseChangeComp_eqToHom_tau X p₂ η₁ (hsmul τ₁) h12' h12]
          simp only [Category.assoc]; rfl
        have heq_f : (AbelianScheme.toOverHom eA₁₁.inv ≫
              AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η₁ (rm₁_K.act α ≫ Q_𝔟.π ≫ eK'.hom))) ≫
            AbelianScheme.toOverHom eA₂₁.hom =
            AbelianScheme.toOverHom ((rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ₁)).act α ≫
              ((eA₁₁.inv ≫ BoundaryFrame.baseChangeMap η₁ (Q_𝔟.π ≫ eK'.hom) ≫ eA₂₁'.hom) ≫
              eqToHom (congrArg (fun τ ↦ (rmAbelianScheme X).baseChange (X.ηU τ)) (hsmul τ₁)))) := by
          simp only [← AbelianScheme.toOverHom_comp, Category.assoc, hbc2]
        exact (congrArg ((X.u τ₁).expMap z ≫ ·) heq_f).trans
          ((expMap_comp_rmAct_comp X τ₁ (γ • τ₁) α _ z).trans
            (expMap_comp_comp_eqToHom_tau X (hsmul τ₁) _ (rmIntAction α z)
              (rmIntAction α (rmMoebiusMap 1 γ' τ₁ z)) (by rw [heK'₁, rmMoebiusMap_smul])))
      exact hL.trans ((congrArg (X.u (γ • τ₁)).expMap (hmoeb τ₁ z)).trans hR.symm)
    exact h_eq_bc
  -- Step 3: Pull back `hrel_K` along `η₂` and evaluate at `(b : ℂ)⁻¹ • z`
  intro z
  have hrel₂ := congrArg (BoundaryFrame.baseChangeMap η₂) hrel_K
  have hrm_comm2 (d : 𝓞 F) := baseChangeComp_rmAct_inv X p₁ η₂ h21 d
  let eA₂₂' := abelianBaseChangeCompIso (rmAbelianScheme X) p₂ η₂ ≪≫
    eqToIso (congrArg (rmAbelianScheme X).baseChange h22')
  let w : RMComplexSpace F := ((b : ℂ)⁻¹) • z
  have hbw : rmIntAction (b : 𝓞 F) w = z := by
    ext pl
    have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
    simp [w, rmIntAction, hbC]
  have heval := congrArg (fun k ↦ (X.u τ₂).expMap w ≫
    AbelianScheme.toOverHom (eA₁₂.inv ≫ k ≫ eA₂₂.hom)) hrel₂
  have hL : (X.u τ₂).expMap w ≫
        AbelianScheme.toOverHom (eA₁₂.inv ≫ BoundaryFrame.baseChangeMap η₂ (rm₁_K.act (b : 𝓞 F) ≫ Q.π ≫ eK.hom) ≫ eA₂₂.hom) =
      (X.u τ₂).expMap z ≫ AbelianScheme.toOverHom (eA₁₂.inv ≫ BoundaryFrame.baseChangeMap η₂ (Q.π ≫ eK.hom) ≫ eA₂₂.hom) := by
    have hbc1 : eA₁₂.inv ≫ BoundaryFrame.baseChangeMap η₂ (rm₁_K.act (b : 𝓞 F) ≫ Q.π ≫ eK.hom) ≫ eA₂₂.hom =
        (rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ₂)).act (b : 𝓞 F) ≫
          (eA₁₂.inv ≫ BoundaryFrame.baseChangeMap η₂ (Q.π ≫ eK.hom) ≫ eA₂₂.hom) := by
      have hmap : BoundaryFrame.baseChangeMap η₂ (rm₁_K.act (b : 𝓞 F) ≫ Q.π ≫ eK.hom) =
          (rmActionBaseChange rm₁_K η₂).act (b : 𝓞 F) ≫ BoundaryFrame.baseChangeMap η₂ (Q.π ≫ eK.hom) :=
        (AbelianScheme.baseChangeFunctor η₂).map_comp (rm₁_K.act (b : 𝓞 F)) (Q.π ≫ eK.hom)
      rw [hmap, ← Category.assoc eA₁₂.inv, ← Category.assoc eA₁₂.inv, hrm_comm2 (b : 𝓞 F)]
      simp only [Category.assoc]; rfl
    rw [hbc1, expMap_comp_rmAct_comp, hbw]
  have hR : (X.u τ₂).expMap w ≫
        AbelianScheme.toOverHom (eA₁₂.inv ≫ BoundaryFrame.baseChangeMap η₂ (rm₁_K.act α ≫ Q_𝔟.π ≫ eK'.hom) ≫ eA₂₂.hom) =
      (X.u (γ • τ₂)).expMap (rmMoebiusMap 1 γ τ₂ z) := by
    have hbc2 : eA₁₂.inv ≫ BoundaryFrame.baseChangeMap η₂ (rm₁_K.act α ≫ Q_𝔟.π ≫ eK'.hom) ≫ eA₂₂.hom =
        (rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ₂)).act α ≫
          ((eA₁₂.inv ≫ BoundaryFrame.baseChangeMap η₂ (Q_𝔟.π ≫ eK'.hom) ≫ eA₂₂'.hom) ≫
          eqToHom (congrArg (fun τ ↦ (rmAbelianScheme X).baseChange (X.ηU τ)) (hsmul τ₂))) := by
      have hmap : BoundaryFrame.baseChangeMap η₂ (rm₁_K.act α ≫ Q_𝔟.π ≫ eK'.hom) =
          (rmActionBaseChange rm₁_K η₂).act α ≫ BoundaryFrame.baseChangeMap η₂ (Q_𝔟.π ≫ eK'.hom) :=
        (AbelianScheme.baseChangeFunctor η₂).map_comp (rm₁_K.act α) (Q_𝔟.π ≫ eK'.hom)
      rw [hmap, ← Category.assoc eA₁₂.inv, ← Category.assoc eA₁₂.inv, hrm_comm2 α]
      rw [baseChangeComp_eqToHom_tau X p₂ η₂ (hsmul τ₂) h22' h22]
      simp only [Category.assoc]; rfl
    rw [hbc2, expMap_comp_rmAct_comp]
    exact expMap_comp_comp_eqToHom_tau X (hsmul τ₂) _ (rmIntAction α w) (rmMoebiusMap 1 γ τ₂ z)
      (by rw [heK'₂, rmMoebiusMap_smul, ← hmoeb τ₂ w, ← rmMoebiusMap_smul, hbw])
  exact hL.symm.trans (heval.trans hR)

end TwistedPointUniqueness

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
