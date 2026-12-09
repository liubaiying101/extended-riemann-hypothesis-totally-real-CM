module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AutInvariance
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.BaseChangeSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.CrossComponentIsogBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaSectGrp
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AutInvarianceCoprime
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.QuotientComplex
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.QuotientComplexBase
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.RMPolarizedRigidity
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.SemilinearConj
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.UniformisationLift
import Lib.HilbertModularForms.Silliman.ConstTerm.RMFiberIsogeny
import Lib.Shimura.ArcExtension
import Mathlib.Algebra.Order.Star.Int
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coprime Cross-Component `Aut(ℂ/K)`-Invariance via `r`-Torsion Rigidity

Proves `exists_pic_relation_of_rm_moebius_isogeny_cross` and
`fiberMap_comm_rm_moebius_isogeny_of_coprime_cross` (requiring only `(Ideal.absNorm 𝔟).Coprime r`
and shared `r` across `X₁, X₂`, using single-family `r`-torsion rigidity on `X₂`).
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

section CrossCoprimeRigidity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Two-family `Pic` relation for any complex Möbius isogeny `φ : X₁.fiber (X₁.ηU τ) ⟶ X₂.fiber (X₂.ηU (γ • τ))`. -/
theorem exists_pic_relation_of_rm_moebius_isogeny_cross
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0₁ p0₂ : ℕ} {e₁ e₂ : F}
    {he₁ : IsOddPolChoice P₁ p0₁ e₁} {he₂ : IsOddPolChoice P₂ p0₂ e₂}
    {n₁ r₁ n₂ r₂ : ℕ} {hn₁ : Odd n₁} {hr₁ : Odd r₁} {hr3₁ : 3 ≤ r₁} (hpad₁ : RMHasPadding F r₁ 1)
    {hn₂ : Odd n₂} {hr₂ : Odd r₂} {hr1₂ : 1 < r₂} {i₁ i₂ : ℕ}
    [Fintype (RMLevelIndex P₁ e₁ (r₁ * r₁ * n₁))]
    [Finite (RMLevelIndex P₁ e₁ (r₁ ^ i₁ * (r₁ * r₁ * n₁)))]
    [Finite (RMLevelIndex P₂ e₂ (r₂ * r₂ * n₂))]
    [Finite (RMLevelIndex P₂ e₂ (r₂ ^ i₂ * (r₂ * r₂ * n₂)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    (hT₁ : IsUnit (Nat.card (RMLevelIndex P₁ e₁ (r₁ * r₁ * n₁)) : O))
    {C₁ : RMLevelClosure P₁ he₁ hn₁ hr₁ (by omega) i₁ ιO}
    {C₂ : RMLevelClosure P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO}
    (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr₁ (by omega) i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO C₂)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hM : ∀ v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F),
      v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F))
    (τ : HilbertHalfSpace F)
    (φ : X₁.fiber (X₁.ηU τ) ⟶ X₂.fiber (X₂.ηU (γ • τ)))
    (hφ_exp : ∀ z : RMComplexSpace F,
      (X₁.u τ).expMap z ≫ φ = (X₂.u (γ • τ)).expMap (rmMoebiusMap 1 γ τ z)) :
    ∃ (q : ℕ) (a : 𝓞 F), q ≠ 0 ∧ NumberField.IsTotallyPositive (a : F) ∧
      (4 * q) • ((X₂.fiberBundle (X₂.ηU (γ • τ))).picClass.pull φ.left) +
        2 • ((X₁.fiberBundle (X₁.ηU τ)).picClass.pull (a • 𝟙 (X₁.fiber (X₁.ηU τ))).left) +
        2 • (X₁.fiberBundle (X₁.ηU τ)).picClass =
        2 • ((X₁.fiberBundle (X₁.ηU τ)).picClass.pull ((a + 1) • 𝟙 (X₁.fiber (X₁.ηU τ))).left) := by
  have hN1_0 : r₁ * r₁ * n₁ ≠ 0 := mul_ne_zero (mul_ne_zero hr₁.pos.ne' hr₁.pos.ne') hn₁.pos.ne'
  have hN2_0 : r₂ * r₂ * n₂ ≠ 0 := mul_ne_zero (mul_ne_zero hr₂.pos.ne' hr₂.pos.ne') hn₂.pos.ne'
  have hF_lat : ∀ l ∈ rmLattice P₁ τ, rmMoebiusMap 1 γ τ l ∈ rmLattice P₂ (γ • τ) := by
    rintro _ ⟨v, hv, rfl⟩; rw [rmMoebiusMap_rmPeriodMap 1 hγ, one_smul]; exact ⟨_, hM v hv, rfl⟩
  obtain ⟨q, a, hq0, ha_pos, hriem⟩ :=
    exists_nat_rmAutomorphyForm_moebius_cross he₁.2.1 he₂.2.1 hN1_0 hN2_0 one_ne_zero hγ τ
  obtain ⟨φ₀, -, -, hφ₀_exp, hpic⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := hr3₁) hpad₁ hT₁ X₁ X₂ τ (γ • τ)
      (rmMoebiusMap 1 γ τ) hF_lat (rmMoebiusMap_smul _ _ _) hq0 ha_pos (by simpa using hriem)
  have hunit {Y : Over (Spec (.of ℂ))} (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y) :
      toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x := by apply OverMorphism.ext; simp [ValuativeArc.genericPt]
  have hφ_eq : φ = φ₀ := by
    refine (isSeparatingFamily_atGeneric_of_surjective (X₁.u τ).surjective).hom_ext fun z ↦ ?_
    simp_rw [hunit]; rw [hφ_exp z, hφ₀_exp z]
  exact ⟨q, a, hq0, ha_pos, hφ_eq ▸ hpic⟩

lemma fiberSections_comp_fiberMap_left
    {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P₀ p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C) {τ : HilbertHalfSpace F}
    {σ : ℂ ≃+* ℂ} (hσ : New.specMap σ.toRingHom ≫ X.ηU τ = X.ηU τ)
    (ω : RMLevelIndex P₀ e (r ^ i * (r * r * n))) :
    (X.fiberSections (X.ηU τ) ω).left ≫ (X.fiberMap hσ).left =
      New.specMap σ.toRingHom ≫ (X.fiberSections (X.ηU τ) ω).left := by
  let ht := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)
  have hfib : (X.fiberMap hσ).left ≫ ((mapPullbackAdj (X.ηU τ)).counit.app X.A_U).left =
      ((mapPullbackAdj (X.ηU τ)).counit.app X.A_U).left :=
    ht.isPullback.lift_fst _ _ _
  refine ht.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, hfib, RMConcreteFamily.fiberSections,
      ht.pullSection_comp, Category.assoc, ht.pullSection_comp, ← Category.assoc, hσ]
  · rw [Category.assoc, (X.fiberMap hσ).w]
    dsimp only [Over.map_obj_hom]
    rw [← Category.assoc, (X.fiberSections (X.ηU τ) ω).w, Category.assoc,
      (X.fiberSections (X.ηU τ) ω).w]
    simp

/-- **Cross-component coprime `Aut(ℂ/K)`-invariance:** requires ONLY `(Ideal.absNorm 𝔟).Coprime r`
and shared `r` across `X₁, X₂`, using single-family `r`-torsion rigidity on `X₂`. -/
theorem fiberMap_comm_rm_moebius_isogeny_of_coprime_cross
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
    {γ' : GL (Fin 2) F} (hγ' : γ' ∈ GL2Plus F) {𝔟 : Ideal (𝓞 F)} (h𝔟 : 𝔟 ≠ ⊥)
    (hlat' : ∀ v : Fin 2 → F, v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) ↔
      v ᵥ* (γ'⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ 𝔟 • polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F))
    (hcop : (Ideal.absNorm 𝔟).Coprime r)
    {τ₁ : HilbertHalfSpace F} (hp₁ : specAlgMap K ℂ ≫ p₁ = X₁.ηU τ₁) (σ : ℂ ≃ₐ[K] ℂ)
    (hσ₂ : New.specMap σ.toRingHom ≫ X₂.ηU (γ' • τ₁) = X₂.ηU (γ' • τ₁))
    (φ : X₁.fiber (X₁.ηU τ₁) ⟶ X₂.fiber (X₂.ηU (γ' • τ₁)))
    (hφ_exp : ∀ z : RMComplexSpace F,
      (X₁.u τ₁).expMap z ≫ φ = (X₂.u (γ' • τ₁)).expMap (rmMoebiusMap 1 γ' τ₁ z)) :
    have hσ₁ : New.specMap σ.toRingHom ≫ X₁.ηU τ₁ = X₁.ηU τ₁ := by
      rw [← hp₁, ← Category.assoc]; exact congrArg (· ≫ p₁) (autSpec_hom_specAlgMap σ)
    (X₁.fiberMap hσ₁).left ≫ φ.left = φ.left ≫ (X₂.fiberMap hσ₂).left := by
  intro hσ₁
  have : CharZero K := RingHom.charZero (algebraMap K ℂ)
  have hN_K : IsUnit ((Ideal.absNorm 𝔟 : ℕ) : Γ(Spec (.of K), ⊤)) :=
    isUnit_natCast_specField K (Ideal.absNorm_eq_zero_iff.not.mpr h𝔟)
  let g := Module.finrank ℚ F
  have : SmoothOfRelativeDimension g (rmAbelianScheme X₁).toOver.hom := X₁.relDim
  have : SmoothOfRelativeDimension g (rmAbelianScheme X₂).toOver.hom := X₂.relDim
  let A₁_K := (rmAbelianScheme X₁).baseChange p₁
  have : SmoothOfRelativeDimension g A₁_K.toOver.hom := smooth_baseChange (rmAbelianScheme X₁) g p₁
  let Q_𝔟 := idealQuotient g A₁_K (rmActionBaseChange (rmActionOfConcreteFamily X₁) p₁)
    (rmConcreteFamilyFiberClosedInProjSpace X₁ p₁) 𝔟 h𝔟 hN_K
  obtain ⟨φ₀, φ₀_d, hM0, hφ₀_add, -, -, -, hφ₀_exp, -, hl₀, hr₀, hker₀⟩ :=
    exists_rm_moebius_ideal_isogeny_cross (hr3₁ := hr3) (hr3₂ := hr3) hpad hpad hT₁ hT₂ X₁ X₂ hγ' h𝔟 hlat' τ₁
  have hφ_eq : φ = φ₀ := by
    have hunit {Y : Over (Spec (.of ℂ))} (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y) :
        toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x := by apply OverMorphism.ext; simp [ValuativeArc.genericPt]
    refine (isSeparatingFamily_atGeneric_of_surjective (X₁.u τ₁).surjective).hom_ext fun z ↦ ?_
    simp_rw [hunit]; rw [hφ_exp z, hφ₀_exp z]
  subst hφ_eq; let _ : New.IsAdditive φ := hφ₀_add
  let eA₁ := abelianBaseChangeCompIso (rmAbelianScheme X₁) p₁ (specAlgMap K ℂ) ≪≫
    eqToIso (congrArg (rmAbelianScheme X₁).baseChange hp₁)
  have : SmoothOfRelativeDimension g (X₁.fiber (X₁.ηU τ₁)).hom := smooth_baseChange (rmAbelianScheme X₁) g _
  have : SmoothOfRelativeDimension g ((rmAbelianScheme X₂).baseChange (X₂.ηU (γ' • τ₁))).toOver.hom :=
    smooth_baseChange (rmAbelianScheme X₂) g _
  obtain ⟨e_𝔟, he_𝔟⟩ := exists_abelianIso_idealQuotient_fieldBaseChange_complex_cross X₁ X₂ p₁
    (specAlgMap K ℂ) hp₁ Q_𝔟 φ φ₀_d hM0 hl₀ hr₀ hker₀
  let Q_ℂ := Q_𝔟.quotient.baseChange (specAlgMap K ℂ)
  let _ : AddGrpObj Q_ℂ.toOver := abelianSchemeAddGrpObj Q_ℂ
  let _ : IsCommAddMonObj Q_ℂ.toOver := abelianSchemeIsCommAddMonObj Q_ℂ
  have hσ_alg : New.specMap σ.toRingHom ≫ specAlgMap K ℂ = specAlgMap K ℂ := autSpec_hom_specAlgMap σ
  let f₁ : Q_ℂ.toOver ≅ X₂.fiber (X₂.ηU (γ' • τ₁)) := AbelianScheme.toOverFunctor.mapIso e_𝔟
  let e_conj : Q_ℂ ≅ (rmAbelianScheme X₂).baseChange (X₂.ηU (γ' • τ₁)) :=
    semilinearConjIso Q_𝔟.quotient (rmAbelianScheme X₂) hσ_alg hσ₂ e_𝔟
  let f₂ : Q_ℂ.toOver ≅ X₂.fiber (X₂.ηU (γ' • τ₁)) := AbelianScheme.toOverFunctor.mapIso e_conj
  let _ : AddObj ((rmAbelianScheme X₂).baseChange (X₂.ηU (γ' • τ₁))).toOver :=
    (inferInstance : AddObj (X₂.fiber (X₂.ηU (γ' • τ₁))))
  have : New.IsAdditive f₁.hom :=
    isAdditive_toOverHom_of_mul_eq_add (A := Q_ℂ) rfl (rmAbelianScheme_baseChange_mul_eq_add X₂ _) e_𝔟.hom
  have : New.IsAdditive f₂.hom :=
    isAdditive_toOverHom_of_mul_eq_add (A := Q_ℂ) rfl (rmAbelianScheme_baseChange_mul_eq_add X₂ _) e_conj.hom
  let pB : (Over.map (New.specMap σ.toRingHom)).obj Q_ℂ.toOver ⟶ Q_ℂ.toOver :=
    Over.homMk (semilinearFiberAut Q_𝔟.quotient hσ_alg) <| by
      change semilinearFiberAut Q_𝔟.quotient hσ_alg ≫ BoundaryFrame.bcSnd Q_𝔟.quotient (specAlgMap K ℂ) = _
      exact semilinearFiberAut_snd Q_𝔟.quotient hσ_alg
  have hconj : f₂.hom.left ≫ (X₂.fiberMap hσ₂).left = pB.left ≫ f₁.hom.left := by
    have h1 : (AbelianScheme.toOverHom e_conj.hom).left ≫ semilinearFiberAut (rmAbelianScheme X₂) hσ₂ =
        semilinearFiberAut Q_𝔟.quotient hσ_alg ≫ (AbelianScheme.toOverHom e_𝔟.hom).left := by
      rw [semilinearConjIso_hom_left, Category.assoc, Category.assoc,
        semilinearFiberAut_symm_comp (rmAbelianScheme X₂) hσ₂, Category.comp_id]
    exact (congrArg ((AbelianScheme.toOverHom e_conj.hom).left ≫ ·)
      (fiberMap_left_eq_semilinearFiberAut X₂ (γ' • τ₁) hσ₂)).trans h1
  have hM : ∀ v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F),
      v ᵥ* (γ'⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F) :=
    fun v hv ↦ Submodule.smul_le_right ((hlat' v).mp hv)
  obtain ⟨q, a, hq0, -, hpic_φ⟩ :=
    exists_pic_relation_of_rm_moebius_isogeny_cross (hr3₁ := hr3) hpad hT₁ X₁ X₂ hγ' hM τ₁ φ hφ₀_exp
  let K_pic : ℕ := (4 * q) * (Ideal.absNorm 𝔟) ^ 2; have hK_pic : 0 < K_pic := by positivity
  let π_ℂ := BoundaryFrame.baseChangeMap (specAlgMap K ℂ) Q_𝔟.π
  let eA₁O : (A₁_K.baseChange (specAlgMap K ℂ)).toOver ⟶ X₁.fiber (X₁.ηU τ₁) := AbelianScheme.toOverHom eA₁.hom
  have hfacO : AbelianScheme.toOverHom π_ℂ ≫ f₁.hom = eA₁O ≫ φ := by
    change AbelianScheme.toOverHom π_ℂ ≫ AbelianScheme.toOverHom e_𝔟.hom = _
    rw [← AbelianScheme.toOverHom_comp]; exact he_𝔟
  have hfacL : (AbelianScheme.toOverHom π_ℂ).left ≫ f₁.hom.left = eA₁O.left ≫ φ.left := by
    simpa only [Over.comp_left] using congrArg Over.Hom.left hfacO
  have h_pic_inv :
      (K_pic • (X₂.fiberBundle (X₂.ηU (γ' • τ₁))).picClass.pull f₁.hom.left).pull pB.left =
        K_pic • (X₂.fiberBundle (X₂.ηU (γ' • τ₁))).picClass.pull f₁.hom.left := by
    let π_dℂ := BoundaryFrame.baseChangeMap (specAlgMap K ℂ) (quotientDual Q_𝔟)
    let N₁ := (X₁.fiberBundle (X₁.ηU τ₁)).picClass; let N₂ := (X₂.fiberBundle (X₂.ηU (γ' • τ₁))).picClass
    have hpar₂ : N₂.ParallelogramLaw := by
      let hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X₂.A_U) (X₂.ηU (γ' • τ₁))
      intro _ x y; simpa [N₂, hbc.atPoint_picClass_pull, map_add, map_sub, map_zero] using
        X₂.parallelogram (hbc.pointEquiv x) (hbc.pointEquiv y)
    have hpar_f₁ : (N₂.pull f₁.hom.left).ParallelogramLaw := fun T x y ↦ by
      have hat (z : T ⟶ Q_ℂ.toOver) : (N₂.pull f₁.hom.left).atPoint z = N₂.atPoint (z ≫ f₁.hom) := by
        simp only [Pic.atPoint, ← Pic.pull_comp, Over.comp_left]
      rw [hat (x + y), hat (x - y), hat 0, hat x, hat y, add_comp, AddGrpObj.sub_comp, AddMonObj.zero_comp]
      exact hpar₂ (x ≫ f₁.hom) (y ≫ f₁.hom)
    let m : Q_ℂ.toScheme ⟶ (X₁.fiber (X₁.ηU τ₁)).left := (AbelianScheme.toOverHom π_dℂ).left ≫ eA₁O.left
    have hm_eq : m ≫ φ.left = (Ideal.absNorm 𝔟 • 𝟙 Q_ℂ.toOver).left ≫ f₁.hom.left := by
      calc m ≫ φ.left = (AbelianScheme.toOverHom π_dℂ).left ≫ (eA₁O.left ≫ φ.left) := Category.assoc ..
        _ = (AbelianScheme.toOverHom π_dℂ).left ≫ ((AbelianScheme.toOverHom π_ℂ).left ≫ f₁.hom.left) := by rw [hfacL]
        _ = (AbelianScheme.toOverHom (π_dℂ ≫ π_ℂ)).left ≫ f₁.hom.left := by
              rw [AbelianScheme.toOverHom_comp, Over.comp_left, Category.assoc]
        _ = (Ideal.absNorm 𝔟 • 𝟙 Q_ℂ.toOver).left ≫ f₁.hom.left := by
              rw [toOverHom_baseChangeMap_quotientDual_comp_pi, point_zpow_nat_eq_nsmul_of_mul_eq_add (A := Q_ℂ) rfl]
    have hK_eq : K_pic • N₂.pull f₁.hom.left =
        (2 • N₁.pull ((a + 1) • 𝟙 (X₁.fiber (X₁.ηU τ₁))).left -
          2 • N₁.pull (a • 𝟙 (X₁.fiber (X₁.ηU τ₁))).left - 2 • N₁).pull m := by
      have hsub : (4 * q) • N₂.pull φ.left =
          2 • N₁.pull ((a + 1) • 𝟙 (X₁.fiber (X₁.ηU τ₁))).left -
            2 • N₁.pull (a • 𝟙 (X₁.fiber (X₁.ηU τ₁))).left - 2 • N₁ := by
        rw [sub_sub, eq_sub_iff_add_eq]; simpa only [N₁, N₂, add_assoc] using hpic_φ
      have hpull := congrArg (Pic.pull m) hsub
      rw [map_nsmul, ← Pic.pull_comp, hm_eq, Pic.pull_comp, pull_nsmul_eq_sq_smul hpar_f₁ (Ideal.absNorm 𝔟),
        ← mul_smul] at hpull; exact hpull
    have hpm : pB.left ≫ m = m ≫ (X₁.fiberMap hσ₁).left := by
      have heA₁_comm : semilinearFiberAut A₁_K hσ_alg ≫ eA₁O.left = eA₁O.left ≫ (X₁.fiberMap hσ₁).left := by
        dsimp only [eA₁O, eA₁, A₁_K]
        exact semilinearFiberAut_rmConcreteFamily_comp X₁ p₁ (specAlgMap K ℂ) hp₁ hσ_alg
      change semilinearFiberAut Q_𝔟.quotient hσ_alg ≫ ((AbelianScheme.toOverHom π_dℂ).left ≫ eA₁O.left) =
        ((AbelianScheme.toOverHom π_dℂ).left ≫ eA₁O.left) ≫ (X₁.fiberMap hσ₁).left
      rw [← Category.assoc, semilinearFiberAut_comp_baseChangeMap (quotientDual Q_𝔟) hσ_alg,
        Category.assoc, heA₁_comm, ← Category.assoc]
    have hfix (d : 𝓞 F) :
        let id₁ := 𝟙 (X₁.fiber (X₁.ηU τ₁))
        ((N₁.pull (d • id₁).left).pull m).pull pB.left = (N₁.pull (d • id₁).left).pull m := by
      intro id₁; calc ((N₁.pull (d • id₁).left).pull m).pull pB.left
          = (N₁.pull (d • id₁).left).pull (pB.left ≫ m) := (Pic.pull_comp ..).symm
        _ = (N₁.pull (d • id₁).left).pull (m ≫ (X₁.fiberMap hσ₁).left) := by rw [hpm]
        _ = ((N₁.pull (d • id₁).left).pull (X₁.fiberMap hσ₁).left).pull m := Pic.pull_comp ..
        _ = (N₁.pull ((X₁.fiberMap hσ₁).left ≫ (d • id₁).left)).pull m := congrArg (Pic.pull m) (Pic.pull_comp ..).symm
        _ = (N₁.pull ((d • id₁).left ≫ (X₁.fiberMap hσ₁).left)).pull m :=
              congrArg (fun k ↦ (N₁.pull k).pull m) (fiberMap_comm_rmSmul X₁ τ₁ hσ₁ d)
        _ = ((N₁.pull (X₁.fiberMap hσ₁).left).pull (d • id₁).left).pull m := congrArg (Pic.pull m) (Pic.pull_comp ..)
        _ = (N₁.pull (d • id₁).left).pull m :=
              congrArg (fun k ↦ (k.pull (d • id₁).left).pull m) (fiberBundle_picClass_pull_fiberMap X₁ τ₁ hσ₁)
    have hfix1 : (N₁.pull m).pull pB.left = N₁.pull m := by
      rw [← Pic.pull_comp, hpm, Pic.pull_comp, fiberBundle_picClass_pull_fiberMap X₁ τ₁ hσ₁]
    rw [hK_eq, map_sub, map_sub, map_sub, map_sub, map_nsmul, map_nsmul, map_nsmul, map_nsmul,
      map_nsmul, map_nsmul, hfix (a + 1), hfix a, hfix1]
  let pts : RMLevelIndex P₁ e₁ (r ^ i₁ * (r * r * n₁)) → (𝟙_ (Over (Spec (.of ℂ))) ⟶ Q_ℂ.toOver) :=
    fun ω ↦ baseChangeSection Q_𝔟.quotient (specAlgMap K ℂ)
      (rmConcreteFamilyFieldLevelSection X₁ p₁ ω ≫ (AbelianScheme.toOverHom Q_𝔟.π).left)
      (by rw [Category.assoc, Over.w (AbelianScheme.toOverHom Q_𝔟.π), rmConcreteFamilyFieldLevelSection_comp X₁ p₁ ω])
  have h_pts_inv : ∀ ω, (pts ω).left ≫ pB.left = New.specMap σ.toRingHom ≫ (pts ω).left :=
    fun ω ↦ semilinearFiberAut_section Q_𝔟.quotient hσ_alg _ _
  have hpts_eval (ω : RMLevelIndex P₁ e₁ (r ^ i₁ * (r * r * n₁))) :
      pts ω ≫ f₁.hom = X₁.fiberSections (X₁.ηU τ₁) ω ≫ φ := by
    have hpts_fac : pts ω = baseChangeSection A₁_K (specAlgMap K ℂ)
        (rmConcreteFamilyFieldLevelSection X₁ p₁ ω) (rmConcreteFamilyFieldLevelSection_comp X₁ p₁ ω) ≫
        AbelianScheme.toOverHom π_ℂ := by
      apply Over.OverMorphism.ext; refine bc_hom_ext ?_ ?_
      · rw [GlobalAssembly.baseChangeSection_fst, Over.comp_left, Category.assoc,
          show (AbelianScheme.toOverHom π_ℂ).left ≫ BoundaryFrame.bcFst Q_𝔟.quotient (specAlgMap K ℂ) =
            BoundaryFrame.bcFst A₁_K (specAlgMap K ℂ) ≫ (AbelianScheme.toOverHom Q_𝔟.π).left from pullback.lift_fst ..,
          ← Category.assoc (GlobalAssembly.baseChangeSection A₁_K ..).left, GlobalAssembly.baseChangeSection_fst, Category.assoc]
      · rw [GlobalAssembly.baseChangeSection_snd, Over.comp_left, Category.assoc,
          show (AbelianScheme.toOverHom π_ℂ).left ≫ BoundaryFrame.bcSnd Q_𝔟.quotient (specAlgMap K ℂ) =
            BoundaryFrame.bcSnd A₁_K (specAlgMap K ℂ) from pullback.lift_snd .., GlobalAssembly.baseChangeSection_snd]
    have hsec : GlobalAssembly.baseChangeSection A₁_K (specAlgMap K ℂ)
        (rmConcreteFamilyFieldLevelSection X₁ p₁ ω) (rmConcreteFamilyFieldLevelSection_comp X₁ p₁ ω) ≫
        eA₁O = X₁.fiberSections (X₁.ηU τ₁) ω :=
      baseChangeSection_rmConcreteFamilyFieldLevelSection X₁ p₁ (specAlgMap K ℂ) hp₁ ω
    rw [hpts_fac, Category.assoc, hfacO, ← Category.assoc, hsec]
  let j_end : X₂.fiber (X₂.ηU (γ' • τ₁)) ⟶ X₂.fiber (X₂.ηU (γ' • τ₁)) := f₁.inv ≫ f₂.hom
  have : New.IsAdditive f₁.inv := isAdditive_iso_inv f₁
  have : New.IsAdditive j_end := isAdditive_comp f₁.inv f₂.hom
  have hj_pic : K_pic • (X₂.fiberBundle (X₂.ηU (γ' • τ₁))).picClass.pull j_end.left =
      K_pic • (X₂.fiberBundle (X₂.ηU (γ' • τ₁))).picClass := by
    have h_eq : K_pic • (X₂.fiberBundle (X₂.ηU (γ' • τ₁))).picClass.pull f₁.hom.left =
        K_pic • (X₂.fiberBundle (X₂.ηU (γ' • τ₁))).picClass.pull f₂.hom.left := by
      calc K_pic • (X₂.fiberBundle _).picClass.pull f₁.hom.left
          = (K_pic • (X₂.fiberBundle _).picClass.pull f₁.hom.left).pull pB.left := h_pic_inv.symm
        _ = K_pic • (X₂.fiberBundle _).picClass.pull (pB.left ≫ f₁.hom.left) := by rw [map_nsmul, ← Pic.pull_comp]
        _ = K_pic • (X₂.fiberBundle _).picClass.pull (f₂.hom.left ≫ (X₂.fiberMap hσ₂).left) := by rw [← hconj]
        _ = K_pic • ((X₂.fiberBundle _).picClass.pull (X₂.fiberMap hσ₂).left).pull f₂.hom.left := by rw [Pic.pull_comp]
        _ = K_pic • (X₂.fiberBundle _).picClass.pull f₂.hom.left := by rw [fiberBundle_picClass_pull_fiberMap X₂ _ hσ₂]
    have hpull := congrArg (Pic.pull f₁.inv.left) h_eq
    simp only [map_nsmul, ← Pic.pull_comp] at hpull
    have h1 : f₁.inv.left ≫ f₁.hom.left = 𝟙 (X₂.fiber (X₂.ηU (γ' • τ₁))).left := by
      rw [← Over.comp_left, f₁.inv_hom_id]; rfl
    rw [h1, Pic.pull_id] at hpull; exact hpull.symm
  have hj_tors : ∀ l ∈ (X₂.u (γ' • τ₁)).lattice,
      (X₂.u (γ' • τ₁)).expMap ((r : ℝ)⁻¹ • l) ≫ j_end = (X₂.u (γ' • τ₁)).expMap ((r : ℝ)⁻¹ • l) := by
    intro l hl; obtain ⟨w, hw, rfl⟩ := show l ∈ rmLattice P₂ (γ' • τ₁) from (X₂.u_lattice (γ' • τ₁)) ▸ hl
    let d : ℕ := Ideal.absNorm 𝔟; let aB : ℤ := Nat.gcdA d r; let bB : ℤ := Nat.gcdB d r
    have hbez : (d : ℤ) * aB + (r : ℤ) * bB = 1 := by
      have := Nat.gcd_eq_gcd_ab d r; rw [hcop.gcd_eq_one] at this; exact this.symm
    let w₀ : Fin 2 → F := (d : F) • (w ᵥ* (γ' : Matrix (Fin 2) (Fin 2) F))
    have hw₀ : w₀ ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) :=
      absNorm_smul_vecMul_mem_polarizationLattice_cross hlat' hw
    let w₁ : Fin 2 → F := (aB : 𝓞 F) • w₀
    have hw₁ : w₁ ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) :=
      (polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F)).smul_mem (aB : 𝓞 F) hw₀
    let l₁ := rmPeriodMap τ₁ w₁
    have hl₁ : l₁ ∈ (X₁.u τ₁).lattice := by rw [X₁.u_lattice τ₁]; exact ⟨w₁, hw₁, rfl⟩
    obtain ⟨ω₀, hω₀⟩ := rm_expMap_inv_smul_eq_rmLevelLift_base X₁ τ₁ hr.pos.ne' ⟨r * n₁, by ring⟩ hl₁
    obtain ⟨ω₁, hω₁⟩ := rm_expMap_rmLevelLift_base_eq_fiberSection X₁ τ₁ ω₀
    have hpt1 : pts ω₁ ≫ f₁.hom = (X₂.u (γ' • τ₁)).expMap ((r : ℝ)⁻¹ • rmPeriodMap (γ' • τ₁) w) := by
      rw [hpts_eval ω₁, hω₁, hω₀, hφ₀_exp]
      refine sub_eq_zero.mp ?_; rw [← map_sub, ← (X₂.u (γ' • τ₁)).eq_zero_iff, X₂.u_lattice (γ' • τ₁)]
      have hmoeb_l₁ : rmMoebiusMap 1 γ' τ₁ ((r : ℝ)⁻¹ • l₁) - (r : ℝ)⁻¹ • rmPeriodMap (γ' • τ₁) w =
          (-bB) • rmPeriodMap (γ' • τ₁) w := by
        have hm1 : rmMoebiusMap 1 γ' τ₁ l₁ = ((d : ℤ) * aB) • rmPeriodMap (γ' • τ₁) w := by
          have hw1' : w₁ = (aB * (d : ℤ)) • (w ᵥ* (γ' : Matrix (Fin 2) (Fin 2) F)) := by
            ext i; simp [w₁, w₀, Algebra.smul_def]; ring
          change rmMoebiusMap 1 γ' τ₁ (rmPeriodMap τ₁ w₁) = _
          rw [hw1', map_zsmul, map_zsmul, rmMoebiusMap_rmPeriodMap 1 hγ', one_smul,
            Matrix.vecMul_vecMul, show (γ' : Matrix (Fin 2) (Fin 2) F) *
              (γ'⁻¹ : Matrix (Fin 2) (Fin 2) F) = 1 by rw [← Matrix.coe_units_inv]; simp,
            Matrix.vecMul_one, mul_comm aB (d : ℤ)]
        rw [show (rmMoebiusMap 1 γ' τ₁) ((r : ℝ)⁻¹ • l₁) = (r : ℝ)⁻¹ • rmMoebiusMap 1 γ' τ₁ l₁ from
          ((rmMoebiusMap 1 γ' τ₁).toLinearMap.restrictScalars ℝ).map_smul _ _, hm1]
        have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.pos.ne'
        rw [show ((d : ℤ) * aB) • rmPeriodMap (γ' • τ₁) w = ((1 - (r : ℤ) * bB : ℤ)) • rmPeriodMap (γ' • τ₁) w by
          congr 1; linarith, sub_zsmul, one_zsmul, smul_add, add_sub_cancel_left]
        ext k; simp only [Pi.neg_apply, Pi.smul_apply]
        simp only [Complex.real_smul, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_neg,
          Complex.ofReal_inv, Complex.ofReal_natCast]; field_simp [hrC]
      rw [hmoeb_l₁]; exact (rmLattice P₂ (γ' • τ₁)).smul_mem (-bB) ⟨w, hw, rfl⟩
    obtain ⟨ω₂b, hω₂b⟩ := rm_expMap_inv_smul_eq_rmLevelLift_base X₂ (γ' • τ₁) hr.pos.ne' ⟨r * n₂, by ring⟩ hl
    obtain ⟨ω₂, hω₂⟩ := rm_expMap_rmLevelLift_base_eq_fiberSection X₂ (γ' • τ₁) ω₂b
    have hpt1_sec : pts ω₁ ≫ f₁.hom = X₂.fiberSections (X₂.ηU (γ' • τ₁)) ω₂ := hpt1.trans (hω₂b.symm.trans hω₂.symm)
    have h_agree : pts ω₁ ≫ f₁.hom = pts ω₁ ≫ f₂.hom := by
      have hq_mono : Mono (X₂.fiberMap hσ₂).left := by
        rw [fiberMap_left_eq_semilinearFiberAut X₂ (γ' • τ₁) hσ₂]
        exact ⟨fun _ _ hg ↦ by
          have h := congrArg (· ≫ semilinearFiberAut (rmAbelianScheme X₂) (specMap_symm_comp_of_fixed hσ₂)) hg
          have hinv := semilinearFiberAut_comp_symm (rmAbelianScheme X₂) hσ₂
          erw [Category.assoc, Category.assoc, hinv, Category.comp_id, Category.comp_id] at h; exact h⟩
      apply OverMorphism.ext; refine (cancel_mono (X₂.fiberMap hσ₂).left).1 ?_
      calc (pts ω₁ ≫ f₁.hom).left ≫ (X₂.fiberMap hσ₂).left
          = (X₂.fiberSections (X₂.ηU (γ' • τ₁)) ω₂).left ≫ (X₂.fiberMap hσ₂).left := by rw [hpt1_sec]
        _ = New.specMap σ.toRingHom ≫ (X₂.fiberSections (X₂.ηU (γ' • τ₁)) ω₂).left :=
              fiberSections_comp_fiberMap_left X₂ hσ₂ ω₂
        _ = New.specMap σ.toRingHom ≫ (pts ω₁ ≫ f₁.hom).left := by rw [← hpt1_sec]
        _ = (New.specMap σ.toRingHom ≫ (pts ω₁).left) ≫ f₁.hom.left := (Category.assoc ..).symm
        _ = ((pts ω₁).left ≫ pB.left) ≫ f₁.hom.left := by rw [← h_pts_inv ω₁]
        _ = (pts ω₁).left ≫ (f₂.hom.left ≫ (X₂.fiberMap hσ₂).left) := by rw [Category.assoc, ← hconj]
        _ = (pts ω₁ ≫ f₂.hom).left ≫ (X₂.fiberMap hσ₂).left := (Category.assoc ..).symm
    rw [← hpt1, Category.assoc, show f₁.hom ≫ j_end = f₂.hom by
      dsimp only [j_end]; rw [← Category.assoc, f₁.hom_inv_id, Category.id_comp], ← h_agree]
  have hf_eq : f₂ = f₁ := Iso.ext <| by
    calc f₂.hom
        = f₁.hom ≫ (f₁.inv ≫ f₂.hom) := by rw [← Category.assoc, f₁.hom_inv_id, Category.id_comp]
      _ = f₁.hom := by
          change f₁.hom ≫ j_end = _
          rw [rm_aut_eq_id_of_picPow_and_rTorsion X₂ (γ' • τ₁) hK_pic hj_pic hj_tors, Category.comp_id]
  have hπ_comm : semilinearFiberAut A₁_K hσ_alg ≫ ((AbelianScheme.toOverHom π_ℂ).left ≫ f₁.hom.left) =
      ((AbelianScheme.toOverHom π_ℂ).left ≫ f₁.hom.left) ≫ (X₂.fiberMap hσ₂).left := by
    rw [← Category.assoc, semilinearFiberAut_comp_baseChangeMap Q_𝔟.π hσ_alg, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·)
      (by rw [show semilinearFiberAut Q_𝔟.quotient hσ_alg = pB.left from rfl, ← hconj, hf_eq])
  have h_unfold : semilinearFiberAut A₁_K hσ_alg ≫ eA₁O.left = eA₁O.left ≫ (X₁.fiberMap hσ₁).left := by
    dsimp only [eA₁O, eA₁, A₁_K]
    exact semilinearFiberAut_rmConcreteFamily_comp X₁ p₁ (specAlgMap K ℂ) hp₁ hσ_alg
  rw [hfacL, ← Category.assoc, h_unfold, Category.assoc, Category.assoc] at hπ_comm
  have : Epi eA₁O.left := by
    have : IsIso eA₁O.left := (Over.forget _).map_isIso (AbelianScheme.toOverFunctor.map eA₁.hom); infer_instance
  exact (cancel_epi eA₁O.left).mp hπ_comm

end CrossCoprimeRigidity

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
