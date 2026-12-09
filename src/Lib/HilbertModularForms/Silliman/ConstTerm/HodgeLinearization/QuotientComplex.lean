module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaSectGrp
public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeBaseChangeIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.QuotientComplexBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.QuotientComplexBridge
import Lib.Shimura.AbelianScheme.Pairings
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Complex Fiber Identification of RM Ideal Quotients

Connects ideal quotients `π : A ⟶ A / A[𝔞]` (and their base changes to `Spec ℂ`) to
`exists_iso_of_same_kernel_points`:
1. `exists_iso_idealQuotient_complex` and `exists_iso_idealQuotient_baseChange_complex`: any
   complex additive isogeny `φ : A'.toOver ⟶ B` (with a dual `φ_d` and degree `M ≠ 0`) whose
   `ℂ`-point kernel is `A'[𝔞](ℂ)` factors through an additive isomorphism `ψ : Q.toOver ≅ B`.
2. `exists_abelianIso_idealQuotient_complex` and `exists_abelianIso_idealQuotient_baseChange_complex`:
   lifts `ψ` to a TauCeti `AbelianScheme (Spec ℂ)` isomorphism when `B = B_ab.toOver`.
3. `rmConcreteFamily_fiber_rmAct_eq_smul` and `exists_iso_rmConcreteFamily_idealQuotient_complex` /
   `exists_abelianIso_rmConcreteFamily_idealQuotient_complex`: direct specializations to
   `A' = (rmAbelianScheme X).baseChange (X.ηU τ)` (`toOver = X.fiber (X.ηU τ)`) and
   `B = X.fiber (X.ηU τ')`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open New New.Variety
open scoped nonZeroDivisors NumberField MonObj

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

section IdealQuotientComplexBridge

variable {F : Type} [Field F] [NumberField F]

/-- Over `Spec ℂ`, `Ideal.absNorm 𝔞` is automatically a unit for any nonzero ideal `𝔞`. -/
lemma isUnit_absNorm_specComplex {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) :
    IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(Spec (.of ℂ), ⊤)) :=
  isUnit_natCast_specComplex (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞)

/-- Comparison over `Spec ℂ` for a base-changed ideal quotient `Q.quotient.baseChange p` along any
complex point `p : Spec ℂ ⟶ S`. -/
theorem exists_iso_idealQuotient_baseChange_complex
    {S : Scheme.{0}} {g : ℕ} {A : AbelianScheme S} [IsCommMonObj A.toOver]
    {rm : RMAction F A} {𝔞 : Ideal (𝓞 F)} {h𝔞 : 𝔞 ≠ ⊥}
    {hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))}
    (Q : QuotientAbelianData g (idealTorsion A rm 𝔞 h𝔞 hN) A (idealTorsionι A rm 𝔞 h𝔞 hN))
    (p : Spec (.of ℂ) ⟶ S)
    [New.AddObj (A.baseChange p).toOver]
    (hmul : μ[(A.baseChange p).toOver] = AddMonObj.add (X := (A.baseChange p).toOver))
    [New.ModuleObj (𝓞 F) (A.baseChange p).toOver]
    (hact : ∀ (a : 𝓞 F) (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (A.baseChange p).toOver),
      x ≫ AbelianScheme.toOverHom ((rmActionBaseChange rm p).act a) = a • x)
    {B : Over (Spec (.of ℂ))} [New.IsAbelianScheme B]
    (φ : (A.baseChange p).toOver ⟶ B) (φ_d : B ⟶ (A.baseChange p).toOver)
    [New.IsAdditive φ] {M : ℕ} (hM : M ≠ 0)
    (hφ_l : φ ≫ φ_d = M • 𝟙 (A.baseChange p).toOver) (hφ_r : φ_d ≫ φ = M • 𝟙 B)
    (h_ker : ∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (A.baseChange p).toOver,
      x ≫ φ = 0 ↔ ∀ a ∈ 𝔞, a • x = 0) :
    letI : AddGrpObj (Q.quotient.baseChange p).toOver :=
      abelianSchemeAddGrpObj (Q.quotient.baseChange p)
    letI : IsCommAddMonObj (Q.quotient.baseChange p).toOver :=
      abelianSchemeIsCommAddMonObj (Q.quotient.baseChange p)
    ∃ ψ : (Q.quotient.baseChange p).toOver ≅ B,
      New.IsAdditive ψ.hom ∧ AbelianScheme.toOverHom (baseChangeMap p Q.π) ≫ ψ.hom = φ := by
  have hN0 : Ideal.absNorm 𝔞 ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr h𝔞
  refine exists_iso_of_complex_isogeny_same_kernel hmul
    (baseChangeMap p Q.π) (baseChangeMap p (quotientDual Q)) hN0
    (toOverHom_baseChangeMap_pi_comp_quotientDual p Q)
    (toOverHom_baseChangeMap_quotientDual_comp_pi p Q)
    φ φ_d hM hφ_l hφ_r ?_
  intro x
  rw [baseChangeMap_quotient_kernel_point_iff p Q x, h_ker x]
  refine forall₂_congr fun a _ ↦ ?_
  rw [hact a x, point_one_eq_zero_of_mul_eq_add hmul]

/-- Comparison directly over `Spec ℂ` for an ideal quotient `Q` of `A' : AbelianScheme (Spec ℂ)`. -/
theorem exists_iso_idealQuotient_complex
    {g : ℕ} {A' : AbelianScheme (Spec (.of ℂ))} [IsCommMonObj A'.toOver]
    {rm : RMAction F A'} {𝔞 : Ideal (𝓞 F)} {h𝔞 : 𝔞 ≠ ⊥}
    {hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(Spec (.of ℂ), ⊤))}
    (Q : QuotientAbelianData g (idealTorsion A' rm 𝔞 h𝔞 hN) A' (idealTorsionι A' rm 𝔞 h𝔞 hN))
    [New.AddObj A'.toOver] (hmul : μ[A'.toOver] = AddMonObj.add (X := A'.toOver))
    [New.ModuleObj (𝓞 F) A'.toOver]
    (hact : ∀ (a : 𝓞 F) (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A'.toOver),
      x ≫ AbelianScheme.toOverHom (rm.act a) = a • x)
    {B : Over (Spec (.of ℂ))} [New.IsAbelianScheme B]
    (φ : A'.toOver ⟶ B) (φ_d : B ⟶ A'.toOver) [New.IsAdditive φ] {M : ℕ} (hM : M ≠ 0)
    (hφ_l : φ ≫ φ_d = M • 𝟙 A'.toOver) (hφ_r : φ_d ≫ φ = M • 𝟙 B)
    (h_ker : ∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A'.toOver,
      x ≫ φ = 0 ↔ ∀ a ∈ 𝔞, a • x = 0) :
    letI : AddGrpObj Q.quotient.toOver := abelianSchemeAddGrpObj Q.quotient
    letI : IsCommAddMonObj Q.quotient.toOver := abelianSchemeIsCommAddMonObj Q.quotient
    ∃ ψ : Q.quotient.toOver ≅ B,
      New.IsAdditive ψ.hom ∧ AbelianScheme.toOverHom Q.π ≫ ψ.hom = φ := by
  have hN0 : Ideal.absNorm 𝔞 ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr h𝔞
  refine exists_iso_of_complex_isogeny_same_kernel hmul
    Q.π (quotientDual Q) hN0
    (toOverHom_pi_comp_quotientDual Q) (toOverHom_quotientDual_comp_pi Q)
    φ φ_d hM hφ_l hφ_r ?_
  intro x
  rw [quotient_kernel_point_iff Q x, h_ker x]
  refine forall₂_congr fun a _ ↦ ?_
  rw [hact a x, point_one_eq_zero_of_mul_eq_add hmul]

/-- TauCeti `AbelianScheme (Spec ℂ)` isomorphism version of
`exists_iso_idealQuotient_baseChange_complex` when the target is `B_ab.toOver`. -/
theorem exists_abelianIso_idealQuotient_baseChange_complex
    {S : Scheme.{0}} {g : ℕ} {A : AbelianScheme S} [IsCommMonObj A.toOver]
    {rm : RMAction F A} {𝔞 : Ideal (𝓞 F)} {h𝔞 : 𝔞 ≠ ⊥}
    {hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))}
    (Q : QuotientAbelianData g (idealTorsion A rm 𝔞 h𝔞 hN) A (idealTorsionι A rm 𝔞 h𝔞 hN))
    (p : Spec (.of ℂ) ⟶ S)
    [New.AddObj (A.baseChange p).toOver]
    (hmul : μ[(A.baseChange p).toOver] = AddMonObj.add (X := (A.baseChange p).toOver))
    [New.ModuleObj (𝓞 F) (A.baseChange p).toOver]
    (hact : ∀ (a : 𝓞 F) (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (A.baseChange p).toOver),
      x ≫ AbelianScheme.toOverHom ((rmActionBaseChange rm p).act a) = a • x)
    {B_ab : AbelianScheme (Spec (.of ℂ))} [New.IsAbelianScheme B_ab.toOver]
    (hmulB : μ[B_ab.toOver] = AddMonObj.add (X := B_ab.toOver))
    (φ : (A.baseChange p).toOver ⟶ B_ab.toOver) (φ_d : B_ab.toOver ⟶ (A.baseChange p).toOver)
    [New.IsAdditive φ] {M : ℕ} (hM : M ≠ 0)
    (hφ_l : φ ≫ φ_d = M • 𝟙 (A.baseChange p).toOver) (hφ_r : φ_d ≫ φ = M • 𝟙 B_ab.toOver)
    (h_ker : ∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (A.baseChange p).toOver,
      x ≫ φ = 0 ↔ ∀ a ∈ 𝔞, a • x = 0) :
    ∃ e : Q.quotient.baseChange p ≅ B_ab,
      AbelianScheme.toOverHom (baseChangeMap p Q.π ≫ e.hom) = φ := by
  let _ : AddGrpObj (Q.quotient.baseChange p).toOver :=
    abelianSchemeAddGrpObj (Q.quotient.baseChange p)
  let _ : IsCommAddMonObj (Q.quotient.baseChange p).toOver :=
    abelianSchemeIsCommAddMonObj (Q.quotient.baseChange p)
  obtain ⟨ψ, hψ_add, hψ_fac⟩ :=
    exists_iso_idealQuotient_baseChange_complex Q p hmul hact φ φ_d hM hφ_l hφ_r h_ker
  let _ : New.IsAdditive ψ.hom := hψ_add
  refine ⟨abelianSchemeIsoOfAdditiveIso rfl hmulB ψ, ?_⟩
  rw [AbelianScheme.toOverHom_comp, toOverHom_abelianSchemeIsoOfAdditiveIso_hom, hψ_fac]

/-- TauCeti `AbelianScheme (Spec ℂ)` isomorphism version of `exists_iso_idealQuotient_complex`
when the target is `B_ab.toOver`. -/
theorem exists_abelianIso_idealQuotient_complex
    {g : ℕ} {A' : AbelianScheme (Spec (.of ℂ))} [IsCommMonObj A'.toOver]
    {rm : RMAction F A'} {𝔞 : Ideal (𝓞 F)} {h𝔞 : 𝔞 ≠ ⊥}
    {hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(Spec (.of ℂ), ⊤))}
    (Q : QuotientAbelianData g (idealTorsion A' rm 𝔞 h𝔞 hN) A' (idealTorsionι A' rm 𝔞 h𝔞 hN))
    [New.AddObj A'.toOver] (hmul : μ[A'.toOver] = AddMonObj.add (X := A'.toOver))
    [New.ModuleObj (𝓞 F) A'.toOver]
    (hact : ∀ (a : 𝓞 F) (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A'.toOver),
      x ≫ AbelianScheme.toOverHom (rm.act a) = a • x)
    {B_ab : AbelianScheme (Spec (.of ℂ))} [New.IsAbelianScheme B_ab.toOver]
    (hmulB : μ[B_ab.toOver] = AddMonObj.add (X := B_ab.toOver))
    (φ : A'.toOver ⟶ B_ab.toOver) (φ_d : B_ab.toOver ⟶ A'.toOver)
    [New.IsAdditive φ] {M : ℕ} (hM : M ≠ 0)
    (hφ_l : φ ≫ φ_d = M • 𝟙 A'.toOver) (hφ_r : φ_d ≫ φ = M • 𝟙 B_ab.toOver)
    (h_ker : ∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A'.toOver,
      x ≫ φ = 0 ↔ ∀ a ∈ 𝔞, a • x = 0) :
    ∃ e : Q.quotient ≅ B_ab, AbelianScheme.toOverHom (Q.π ≫ e.hom) = φ := by
  let _ : AddGrpObj Q.quotient.toOver := abelianSchemeAddGrpObj Q.quotient
  let _ : IsCommAddMonObj Q.quotient.toOver := abelianSchemeIsCommAddMonObj Q.quotient
  obtain ⟨ψ, hψ_add, hψ_fac⟩ :=
    exists_iso_idealQuotient_complex Q hmul hact φ φ_d hM hφ_l hφ_r h_ker
  let _ : New.IsAdditive ψ.hom := hψ_add
  refine ⟨abelianSchemeIsoOfAdditiveIso rfl hmulB ψ, ?_⟩
  rw [AbelianScheme.toOverHom_comp, toOverHom_abelianSchemeIsoOfAdditiveIso_hom, hψ_fac]

end IdealQuotientComplexBridge

section RMConcreteFamilyBridge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

/-- Projective embedding witness `ClosedInProjSpace` on `rmAbelianScheme X`. -/
def rmConcreteFamilyClosedInProjSpace [Finite (RMLevelIndex P e (r * r * n))]
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    ClosedInProjSpace (rmAbelianScheme X).toScheme (rmAbelianScheme X).toOver.hom :=
  let hex := X.embeds.exists_isClosedImmersion
  @ClosedInProjSpace.mk _ _ _ _ _ hex.choose hex.choose_spec.1 hex.choose_spec.2.1

/-- Projective embedding witness `ClosedInProjSpace` on any base change of `rmAbelianScheme X`. -/
def rmConcreteFamilyFiberClosedInProjSpace [Finite (RMLevelIndex P e (r * r * n))]
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' : Scheme.{0}} (t : S' ⟶ X.U_ab.toScheme) :
    ClosedInProjSpace ((rmAbelianScheme X).baseChange t).toScheme
      ((rmAbelianScheme X).baseChange t).toOver.hom :=
  ClosedInProjSpace.baseChange (rmConcreteFamilyClosedInProjSpace X) t

/-- On any base change `(rmAbelianScheme X).baseChange t` (whose `toOver` is `X.fiber t`),
the base-changed `RMAction` agrees with the `New.ModuleObj (𝓞 F)` scalar multiplication on points. -/
theorem rmConcreteFamily_fiber_rmAct_eq_smul (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' : Scheme.{0}} (t : S' ⟶ X.U_ab.toScheme) (a : 𝓞 F) {Z : Over S'}
    (x : Z ⟶ X.fiber t) :
    x ≫ AbelianScheme.toOverHom
        ((rmActionBaseChange (rmActionOfConcreteFamily X) t).act a) = a • x := by
  have hact_U : (AbelianScheme.toOverHom ((rmActionOfConcreteFamily X).act a) : X.A_U ⟶ X.A_U) =
      a • 𝟙 X.A_U := by
    dsimp only [rmActionOfConcreteFamily, rmActHom]
    exact AbelianScheme.toOverHom_homMk _ _ _
  have hact_t : (AbelianScheme.toOverHom
      ((rmActionBaseChange (rmActionOfConcreteFamily X) t).act a) : X.fiber t ⟶ X.fiber t) =
      (Over.pullback t).map (a • 𝟙 X.A_U) :=
    congrArg (Over.pullback t).map hact_U
  let hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t
  apply hbc.pointEquiv.injective
  have h1 : hbc.pointEquiv (a • x) = a • hbc.pointEquiv x := hbc.pointEquiv.map_smul a x
  rw [h1]
  have h2 : hbc.pointEquiv (x ≫ (Over.pullback t).map (a • 𝟙 X.A_U)) =
      hbc.pointEquiv x ≫ (a • 𝟙 X.A_U) := by
    apply Over.OverMorphism.ext
    rw [IsGroupBaseChange.pointEquiv_apply, IsGroupBaseChange.pointEquiv_apply,
      Functor.map_comp, Category.assoc]
    have hnat := (Over.mapPullbackAdj t).counit.naturality (a • 𝟙 X.A_U)
    change ((Over.map t).map x ≫ ((Over.pullback t ⋙ Over.map t).map (a • 𝟙 X.A_U) ≫
      (Over.mapPullbackAdj t).counit.app X.A_U)).left = _
    rw [hnat, ← Category.assoc]; rfl
  exact (congrArg (fun k : X.fiber t ⟶ X.fiber t ↦ hbc.pointEquiv (x ≫ k)) hact_t).trans
    (h2.trans (by rw [ModuleObj.comp_smul, Category.comp_id]))

/-- Turnkey complex comparison for the ideal quotient `Q` of `A' = (rmAbelianScheme X).baseChange (X.ηU τ)`
against any `New.IsAbelianScheme` `B` over `Spec ℂ` (e.g. `B = X.fiber (X.ηU (γ • τ))`). -/
theorem exists_iso_rmConcreteFamily_idealQuotient_complex
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (τ : HilbertHalfSpace F)
    {g : ℕ} {𝔞 : Ideal (𝓞 F)} {h𝔞 : 𝔞 ≠ ⊥}
    {hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(Spec (.of ℂ), ⊤))}
    (Q : QuotientAbelianData g
      (idealTorsion ((rmAbelianScheme X).baseChange (X.ηU τ))
        (rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ)) 𝔞 h𝔞 hN)
      ((rmAbelianScheme X).baseChange (X.ηU τ))
      (idealTorsionι ((rmAbelianScheme X).baseChange (X.ηU τ))
        (rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ)) 𝔞 h𝔞 hN))
    {B : Over (Spec (.of ℂ))} [New.IsAbelianScheme B]
    (φ : X.fiber (X.ηU τ) ⟶ B) (φ_d : B ⟶ X.fiber (X.ηU τ))
    [hφ : New.IsAdditive φ] {M : ℕ} (hM : M ≠ 0)
    (hφ_l : φ ≫ φ_d = M • 𝟙 (X.fiber (X.ηU τ))) (hφ_r : φ_d ≫ φ = M • 𝟙 B)
    (h_ker : ∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X.fiber (X.ηU τ),
      x ≫ φ = 0 ↔ ∀ a ∈ 𝔞, a • x = 0) :
    letI : AddGrpObj Q.quotient.toOver := abelianSchemeAddGrpObj Q.quotient
    letI : IsCommAddMonObj Q.quotient.toOver := abelianSchemeIsCommAddMonObj Q.quotient
    ∃ ψ : Q.quotient.toOver ≅ B,
      New.IsAdditive ψ.hom ∧ AbelianScheme.toOverHom Q.π ≫ ψ.hom = φ :=
  @exists_iso_idealQuotient_complex F _ _ g
    ((rmAbelianScheme X).baseChange (X.ηU τ)) inferInstance
    (rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ)) 𝔞 h𝔞 hN Q
    (inferInstance : AddObj (X.fiber (X.ηU τ)))
    (rmAbelianScheme_baseChange_mul_eq_add X (X.ηU τ))
    (inferInstance : ModuleObj (𝓞 F) (X.fiber (X.ηU τ)))
    (fun a x ↦ rmConcreteFamily_fiber_rmAct_eq_smul X (X.ηU τ) a x)
    B inferInstance φ φ_d hφ M hM hφ_l hφ_r h_ker

/-- Turnkey TauCeti `AbelianScheme (Spec ℂ)` isomorphism between the ideal quotient `Q` of
`(rmAbelianScheme X).baseChange (X.ηU τ)` and `(rmAbelianScheme X).baseChange (X.ηU τ')`. -/
theorem exists_abelianIso_rmConcreteFamily_idealQuotient_complex
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (τ τ' : HilbertHalfSpace F)
    {g : ℕ} {𝔞 : Ideal (𝓞 F)} {h𝔞 : 𝔞 ≠ ⊥}
    {hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(Spec (.of ℂ), ⊤))}
    (Q : QuotientAbelianData g
      (idealTorsion ((rmAbelianScheme X).baseChange (X.ηU τ))
        (rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ)) 𝔞 h𝔞 hN)
      ((rmAbelianScheme X).baseChange (X.ηU τ))
      (idealTorsionι ((rmAbelianScheme X).baseChange (X.ηU τ))
        (rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ)) 𝔞 h𝔞 hN))
    (φ : X.fiber (X.ηU τ) ⟶ X.fiber (X.ηU τ'))
    (φ_d : X.fiber (X.ηU τ') ⟶ X.fiber (X.ηU τ))
    [hφ : New.IsAdditive φ] {M : ℕ} (hM : M ≠ 0)
    (hφ_l : φ ≫ φ_d = M • 𝟙 (X.fiber (X.ηU τ)))
    (hφ_r : φ_d ≫ φ = M • 𝟙 (X.fiber (X.ηU τ')))
    (h_ker : ∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X.fiber (X.ηU τ),
      x ≫ φ = 0 ↔ ∀ a ∈ 𝔞, a • x = 0) :
    ∃ e : Q.quotient ≅ (rmAbelianScheme X).baseChange (X.ηU τ'),
      AbelianScheme.toOverHom (Q.π ≫ e.hom) = φ :=
  @exists_abelianIso_idealQuotient_complex F _ _ g
    ((rmAbelianScheme X).baseChange (X.ηU τ)) inferInstance
    (rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ)) 𝔞 h𝔞 hN Q
    (inferInstance : AddObj (X.fiber (X.ηU τ)))
    (rmAbelianScheme_baseChange_mul_eq_add X (X.ηU τ))
    (inferInstance : ModuleObj (𝓞 F) (X.fiber (X.ηU τ)))
    (fun a x ↦ rmConcreteFamily_fiber_rmAct_eq_smul X (X.ηU τ) a x)
    ((rmAbelianScheme X).baseChange (X.ηU τ'))
    (inferInstance : New.IsAbelianScheme (X.fiber (X.ηU τ')))
    (rmAbelianScheme_baseChange_mul_eq_add X (X.ηU τ'))
    φ φ_d hφ M hM hφ_l hφ_r h_ker

/-- Base-changed `RMConcreteFamily` variant: for an ideal quotient `Q₀` over `X.U_ab.toScheme`,
its base change along `X.ηU τ` is isomorphic as an additive group scheme to `B`. -/
theorem exists_iso_rmConcreteFamily_baseChange_idealQuotient_complex
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (τ : HilbertHalfSpace F)
    {g : ℕ} {𝔞 : Ideal (𝓞 F)} {h𝔞 : 𝔞 ≠ ⊥}
    {hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(X.U_ab.toScheme, ⊤))}
    (Q₀ : QuotientAbelianData g
      (idealTorsion (rmAbelianScheme X) (rmActionOfConcreteFamily X) 𝔞 h𝔞 hN)
      (rmAbelianScheme X)
      (idealTorsionι (rmAbelianScheme X) (rmActionOfConcreteFamily X) 𝔞 h𝔞 hN))
    {B : Over (Spec (.of ℂ))} [New.IsAbelianScheme B]
    (φ : X.fiber (X.ηU τ) ⟶ B) (φ_d : B ⟶ X.fiber (X.ηU τ))
    [hφ : New.IsAdditive φ] {M : ℕ} (hM : M ≠ 0)
    (hφ_l : φ ≫ φ_d = M • 𝟙 (X.fiber (X.ηU τ))) (hφ_r : φ_d ≫ φ = M • 𝟙 B)
    (h_ker : ∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X.fiber (X.ηU τ),
      x ≫ φ = 0 ↔ ∀ a ∈ 𝔞, a • x = 0) :
    letI : AddGrpObj (Q₀.quotient.baseChange (X.ηU τ)).toOver :=
      abelianSchemeAddGrpObj (Q₀.quotient.baseChange (X.ηU τ))
    letI : IsCommAddMonObj (Q₀.quotient.baseChange (X.ηU τ)).toOver :=
      abelianSchemeIsCommAddMonObj (Q₀.quotient.baseChange (X.ηU τ))
    ∃ ψ : (Q₀.quotient.baseChange (X.ηU τ)).toOver ≅ B,
      New.IsAdditive ψ.hom ∧ AbelianScheme.toOverHom (baseChangeMap (X.ηU τ) Q₀.π) ≫ ψ.hom = φ :=
  @exists_iso_idealQuotient_baseChange_complex F _ _ X.U_ab.toScheme g
    (rmAbelianScheme X) inferInstance (rmActionOfConcreteFamily X) 𝔞 h𝔞 hN Q₀ (X.ηU τ)
    (inferInstance : AddObj (X.fiber (X.ηU τ)))
    (rmAbelianScheme_baseChange_mul_eq_add X (X.ηU τ))
    (inferInstance : ModuleObj (𝓞 F) (X.fiber (X.ηU τ)))
    (fun a x ↦ rmConcreteFamily_fiber_rmAct_eq_smul X (X.ηU τ) a x)
    B inferInstance φ φ_d hφ M hM hφ_l hφ_r h_ker

/-- Base-changed `RMConcreteFamily` TauCeti `AbelianScheme (Spec ℂ)` isomorphism variant. -/
theorem exists_abelianIso_rmConcreteFamily_baseChange_idealQuotient_complex
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (τ τ' : HilbertHalfSpace F)
    {g : ℕ} {𝔞 : Ideal (𝓞 F)} {h𝔞 : 𝔞 ≠ ⊥}
    {hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(X.U_ab.toScheme, ⊤))}
    (Q₀ : QuotientAbelianData g
      (idealTorsion (rmAbelianScheme X) (rmActionOfConcreteFamily X) 𝔞 h𝔞 hN)
      (rmAbelianScheme X)
      (idealTorsionι (rmAbelianScheme X) (rmActionOfConcreteFamily X) 𝔞 h𝔞 hN))
    (φ : X.fiber (X.ηU τ) ⟶ X.fiber (X.ηU τ'))
    (φ_d : X.fiber (X.ηU τ') ⟶ X.fiber (X.ηU τ))
    [hφ : New.IsAdditive φ] {M : ℕ} (hM : M ≠ 0)
    (hφ_l : φ ≫ φ_d = M • 𝟙 (X.fiber (X.ηU τ)))
    (hφ_r : φ_d ≫ φ = M • 𝟙 (X.fiber (X.ηU τ')))
    (h_ker : ∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X.fiber (X.ηU τ),
      x ≫ φ = 0 ↔ ∀ a ∈ 𝔞, a • x = 0) :
    ∃ e : Q₀.quotient.baseChange (X.ηU τ) ≅ (rmAbelianScheme X).baseChange (X.ηU τ'),
      AbelianScheme.toOverHom (baseChangeMap (X.ηU τ) Q₀.π ≫ e.hom) = φ :=
  @exists_abelianIso_idealQuotient_baseChange_complex F _ _ X.U_ab.toScheme g
    (rmAbelianScheme X) inferInstance (rmActionOfConcreteFamily X) 𝔞 h𝔞 hN Q₀ (X.ηU τ)
    (inferInstance : AddObj (X.fiber (X.ηU τ)))
    (rmAbelianScheme_baseChange_mul_eq_add X (X.ηU τ))
    (inferInstance : ModuleObj (𝓞 F) (X.fiber (X.ηU τ)))
    (fun a x ↦ rmConcreteFamily_fiber_rmAct_eq_smul X (X.ηU τ) a x)
    ((rmAbelianScheme X).baseChange (X.ηU τ'))
    (inferInstance : New.IsAbelianScheme (X.fiber (X.ηU τ')))
    (rmAbelianScheme_baseChange_mul_eq_add X (X.ηU τ'))
    φ φ_d hφ M hM hφ_l hφ_r h_ker

end RMConcreteFamilyBridge

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
