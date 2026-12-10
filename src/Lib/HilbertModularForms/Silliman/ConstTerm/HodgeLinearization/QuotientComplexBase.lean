module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeBaseChangeIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleAbelianQuotient
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Ideal Quotient Duals, Kernel Points, and Base-Change Stability

General-base `S` infrastructure for ideal quotients `π : A ⟶ A / A[𝔞]`:
1. Dual isogeny `quotientDual` (`π_d : Q ⟶ A`) satisfying `π ≫ π_d = rm.act N` and
   `π_d ≫ π = [N]` on `Q`, where `N = Ideal.absNorm 𝔞`.
2. Functor-of-points kernel characterization `quotient_kernel_point_iff`: for every `Z : Over S`
   and `x : Z ⟶ A.toOver`, `x ≫ π = 1 ↔ ∀ a ∈ 𝔞, x ≫ rm.act a = 1`.
3. Stability of both (1) and (2) under base change along any `p : S' ⟶ S` via `baseChangeMap p`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.GroupScheme
open Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open scoped NumberField MonObj

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

section IdealQuotientDual

variable {F : Type*} [Field F] [NumberField F]
variable {S : Scheme.{0}} {g : ℕ} {A : AbelianScheme S} [IsCommMonObj A.toOver]
  {rm : RMAction F A} {𝔞 : Ideal (𝓞 F)} {h𝔞 : 𝔞 ≠ ⊥}
  {hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))}

/-- Multiplication by `N = Ideal.absNorm 𝔞` vanishes on `A[𝔞]` since `N ∈ 𝔞`. -/
lemma idealTorsionι_comp_rmAct_absNorm :
    idealTorsionι A rm 𝔞 h𝔞 hN ≫
        AbelianScheme.toOverHom (rm.act ((Ideal.absNorm 𝔞 : ℕ) : 𝓞 F)) =
      toUnit (idealTorsion A rm 𝔞 h𝔞 hN).toOver ≫ η[A.toOver] := by
  have hmem : ((Ideal.absNorm 𝔞 : ℕ) : 𝓞 F) ∈ 𝔞 := by
    simpa using Ideal.absNorm_mem 𝔞
  rw [idealTorsionι_comp_rmAct A rm 𝔞 h𝔞 hN hmem, Hom.one_def]

/-- Dual isogeny `π_d : Q.quotient ⟶ A` of an ideal quotient `Q` by `A[𝔞]`, characterized by
`Q.π ≫ π_d = rm.act (Ideal.absNorm 𝔞)`. -/
def quotientDual
    (Q : QuotientAbelianData g (idealTorsion A rm 𝔞 h𝔞 hN) A (idealTorsionι A rm 𝔞 h𝔞 hN)) :
    Q.quotient ⟶ A :=
  (Q.desc A (rm.act ((Ideal.absNorm 𝔞 : ℕ) : 𝓞 F)) idealTorsionι_comp_rmAct_absNorm).choose

@[simp, reassoc]
theorem pi_comp_quotientDual
    (Q : QuotientAbelianData g (idealTorsion A rm 𝔞 h𝔞 hN) A (idealTorsionι A rm 𝔞 h𝔞 hN)) :
    Q.π ≫ quotientDual Q = rm.act ((Ideal.absNorm 𝔞 : ℕ) : 𝓞 F) :=
  (Q.desc A (rm.act ((Ideal.absNorm 𝔞 : ℕ) : 𝓞 F)) idealTorsionι_comp_rmAct_absNorm).choose_spec.1

theorem epi_quotientPi_toOverHom
    (Q : QuotientAbelianData g (idealTorsion A rm 𝔞 h𝔞 hN) A (idealTorsionι A rm 𝔞 h𝔞 hN)) :
    Epi (AbelianScheme.toOverHom Q.π) := by
  have : Epi (AbelianScheme.toOverHom Q.π).left := Flat.epi_of_flat_of_surjective _
  exact Over.epi_of_epi_left _

theorem epi_quotientPi
    (Q : QuotientAbelianData g (idealTorsion A rm 𝔞 h𝔞 hN) A (idealTorsionι A rm 𝔞 h𝔞 hN)) :
    Epi Q.π := by
  have : Epi (AbelianScheme.toOverHom Q.π) := epi_quotientPi_toOverHom Q
  exact ⟨fun {B} f₁ f₂ h ↦ AbelianScheme.toOverHom_injective
    ((cancel_epi (AbelianScheme.toOverHom Q.π)).1 (by
      rw [← AbelianScheme.toOverHom_comp, ← AbelianScheme.toOverHom_comp, h]))⟩

theorem toOverHom_pi_comp_quotientDual
    (Q : QuotientAbelianData g (idealTorsion A rm 𝔞 h𝔞 hN) A (idealTorsionι A rm 𝔞 h𝔞 hN)) :
    AbelianScheme.toOverHom (Q.π ≫ quotientDual Q) =
      (𝟙 A.toOver) ^ (Ideal.absNorm 𝔞 : ℤ) := by
  rw [pi_comp_quotientDual, toOverHom_rmAct_natCast]

theorem toOverHom_quotientDual_comp_pi
    (Q : QuotientAbelianData g (idealTorsion A rm 𝔞 h𝔞 hN) A (idealTorsionι A rm 𝔞 h𝔞 hN)) :
    AbelianScheme.toOverHom (quotientDual Q ≫ Q.π) =
      (𝟙 Q.quotient.toOver) ^ (Ideal.absNorm 𝔞 : ℤ) := by
  have : Epi (AbelianScheme.toOverHom Q.π) := epi_quotientPi_toOverHom Q
  apply (cancel_epi (AbelianScheme.toOverHom Q.π)).1
  rw [← AbelianScheme.toOverHom_comp, ← Category.assoc, AbelianScheme.toOverHom_comp,
    toOverHom_pi_comp_quotientDual, GrpObj.zpow_comp, Category.id_comp, GrpObj.comp_zpow,
    Category.comp_id]

/-- Specialization of `quotientDual` to `idealQuotient`. -/
abbrev idealQuotientDual [SmoothOfRelativeDimension g A.toOver.hom]
    (C : ClosedInProjSpace A.toScheme A.toOver.hom) :
    (idealQuotient g A rm C 𝔞 h𝔞 hN).quotient ⟶ A :=
  quotientDual (idealQuotient g A rm C 𝔞 h𝔞 hN)

@[simp, reassoc]
theorem idealQuotient_pi_comp_dual [SmoothOfRelativeDimension g A.toOver.hom]
    (C : ClosedInProjSpace A.toScheme A.toOver.hom) :
    (idealQuotient g A rm C 𝔞 h𝔞 hN).π ≫ idealQuotientDual C =
      rm.act ((Ideal.absNorm 𝔞 : ℕ) : 𝓞 F) :=
  pi_comp_quotientDual (idealQuotient g A rm C 𝔞 h𝔞 hN)

@[simp, reassoc]
theorem idealQuotient_dual_comp_pi [SmoothOfRelativeDimension g A.toOver.hom]
    (C : ClosedInProjSpace A.toScheme A.toOver.hom) :
    idealQuotientDual C ≫ (idealQuotient g A rm C 𝔞 h𝔞 hN).π =
      (idealQuotientRMAction g A rm C 𝔞 h𝔞 hN).act ((Ideal.absNorm 𝔞 : ℕ) : 𝓞 F) := by
  let Q := idealQuotient g A rm C 𝔞 h𝔞 hN
  have : Epi Q.π := epi_quotientPi Q
  apply (cancel_epi Q.π).1
  rw [← Category.assoc, pi_comp_quotientDual Q, idealQuotientπ_rmEquiv]

theorem idealQuotientDual_rmEquiv [SmoothOfRelativeDimension g A.toOver.hom]
    (C : ClosedInProjSpace A.toScheme A.toOver.hom) (b : 𝓞 F) :
    (idealQuotientRMAction g A rm C 𝔞 h𝔞 hN).act b ≫ idealQuotientDual C =
      idealQuotientDual C ≫ rm.act b := by
  let Q := idealQuotient g A rm C 𝔞 h𝔞 hN
  have : Epi Q.π := epi_quotientPi Q
  apply (cancel_epi Q.π).1
  rw [← Category.assoc, ← idealQuotientπ_rmEquiv, Category.assoc, pi_comp_quotientDual Q,
    ← Category.assoc, pi_comp_quotientDual Q, ← rm.act_mul, ← rm.act_mul, mul_comm]

end IdealQuotientDual

section IdealQuotientKernel

variable {F : Type*} [Field F] [NumberField F]
variable {S : Scheme.{0}} {g : ℕ} {A : AbelianScheme S} [IsCommMonObj A.toOver]
  {rm : RMAction F A} {𝔞 : Ideal (𝓞 F)} {h𝔞 : 𝔞 ≠ ⊥}
  {hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))}

/-- Functor-of-points kernel of an ideal quotient `Q`: a `Z`-point `x` of `A` is killed by `Q.π`
iff it is killed by `rm.act a` for every `a ∈ 𝔞`. -/
theorem quotient_kernel_point_iff
    (Q : QuotientAbelianData g (idealTorsion A rm 𝔞 h𝔞 hN) A (idealTorsionι A rm 𝔞 h𝔞 hN))
    {Z : Over S} (x : Z ⟶ A.toOver) :
    x ≫ AbelianScheme.toOverHom Q.π = 1 ↔
      ∀ a ∈ 𝔞, x ≫ AbelianScheme.toOverHom (rm.act a) = 1 := by
  rw [← idealTorsion_point_iff A rm 𝔞 h𝔞 hN x]
  constructor
  · intro hx
    rw [Hom.one_def] at hx
    exact ker_lift_of_hkp Q.hkp x hx
  · rintro ⟨y, rfl⟩
    rw [Category.assoc, Q.kernel_incl, ← Category.assoc,
      toUnit_unique (y ≫ toUnit _) (toUnit _), ← Hom.one_def]

/-- Specialization of `quotient_kernel_point_iff` to `idealQuotient`. -/
theorem idealQuotient_kernel_point_iff [SmoothOfRelativeDimension g A.toOver.hom]
    (C : ClosedInProjSpace A.toScheme A.toOver.hom) {Z : Over S} (x : Z ⟶ A.toOver) :
    x ≫ AbelianScheme.toOverHom (idealQuotient g A rm C 𝔞 h𝔞 hN).π = 1 ↔
      ∀ a ∈ 𝔞, x ≫ AbelianScheme.toOverHom (rm.act a) = 1 :=
  quotient_kernel_point_iff (idealQuotient g A rm C 𝔞 h𝔞 hN) x

end IdealQuotientKernel

section IdealQuotientBaseChange

variable {F : Type} [Field F] [NumberField F]
variable {S S' : Scheme.{0}} (p : S' ⟶ S)

/-- Point-group equivalence for the base change of an abelian scheme along `p : S' ⟶ S`. -/
def abelianBaseChangePointEquiv (A : AbelianScheme S) (Z : Over S') :
    (Z ⟶ (A.baseChange p).toOver) ≃* ((Over.map p).obj Z ⟶ A.toOver) :=
  baseChangePointMulEquiv p (Grp.mk A.toOver) Z

lemma abelianBaseChangePointEquiv_apply (A : AbelianScheme S) (Z : Over S')
    (x : Z ⟶ (A.baseChange p).toOver) :
    abelianBaseChangePointEquiv p A Z x = ((Over.mapPullbackAdj p).homEquiv Z A.toOver).symm x :=
  baseChangePointMulEquiv_apply p (Grp.mk A.toOver) Z x

/-- Naturality of `abelianBaseChangePointEquiv` under postcomposition with `baseChangeMap p φ`. -/
lemma abelianBaseChangePointEquiv_comp_baseChangeMap {A B : AbelianScheme S} (φ : A ⟶ B)
    {Z : Over S'} (x : Z ⟶ (A.baseChange p).toOver) :
    abelianBaseChangePointEquiv p B Z (x ≫ AbelianScheme.toOverHom (baseChangeMap p φ)) =
      abelianBaseChangePointEquiv p A Z x ≫ AbelianScheme.toOverHom φ := by
  rw [abelianBaseChangePointEquiv_apply, abelianBaseChangePointEquiv_apply]
  exact (Over.mapPullbackAdj p).homEquiv_naturality_right_symm x (AbelianScheme.toOverHom φ)

variable {g : ℕ} {A : AbelianScheme S} [IsCommMonObj A.toOver]
  {rm : RMAction F A} {𝔞 : Ideal (𝓞 F)} {h𝔞 : 𝔞 ≠ ⊥}
  {hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))}

@[simp, reassoc]
theorem baseChangeMap_pi_comp_quotientDual
    (Q : QuotientAbelianData g (idealTorsion A rm 𝔞 h𝔞 hN) A (idealTorsionι A rm 𝔞 h𝔞 hN)) :
    baseChangeMap p Q.π ≫ baseChangeMap p (quotientDual Q) =
      (rmActionBaseChange rm p).act ((Ideal.absNorm 𝔞 : ℕ) : 𝓞 F) := by
  change (AbelianScheme.baseChangeFunctor p).map Q.π ≫
      (AbelianScheme.baseChangeFunctor p).map (quotientDual Q) = _
  rw [← Functor.map_comp, pi_comp_quotientDual]
  rfl

theorem toOverHom_baseChangeMap_pi_comp_quotientDual
    (Q : QuotientAbelianData g (idealTorsion A rm 𝔞 h𝔞 hN) A (idealTorsionι A rm 𝔞 h𝔞 hN)) :
    AbelianScheme.toOverHom (baseChangeMap p Q.π ≫ baseChangeMap p (quotientDual Q)) =
      (𝟙 (A.baseChange p).toOver) ^ (Ideal.absNorm 𝔞 : ℤ) := by
  rw [baseChangeMap_pi_comp_quotientDual, toOverHom_rmAct_natCast]

theorem toOverHom_baseChangeMap_quotientDual_comp_pi
    (Q : QuotientAbelianData g (idealTorsion A rm 𝔞 h𝔞 hN) A (idealTorsionι A rm 𝔞 h𝔞 hN)) :
    AbelianScheme.toOverHom (baseChangeMap p (quotientDual Q) ≫ baseChangeMap p Q.π) =
      (𝟙 (Q.quotient.baseChange p).toOver) ^ (Ideal.absNorm 𝔞 : ℤ) := by
  have hbc : baseChangeMap p (quotientDual Q) ≫ baseChangeMap p Q.π =
      baseChangeMap p (quotientDual Q ≫ Q.π) :=
    ((AbelianScheme.baseChangeFunctor p).map_comp _ _).symm
  rw [hbc]
  have h1 := congrArg (fun k ↦ (Over.pullback p).map k) (toOverHom_quotientDual_comp_pi Q)
  change AbelianScheme.toOverHom (baseChangeMap p (quotientDual Q ≫ Q.π)) = _
  have hmap : AbelianScheme.toOverHom (baseChangeMap p (quotientDual Q ≫ Q.π)) =
      (Over.pullback p).map (AbelianScheme.toOverHom (quotientDual Q ≫ Q.π)) := rfl
  rw [hmap, h1]
  have hmul := (Q.quotient.endBaseChange_apply_asHom_hom_hom_hom p
    ((Ideal.absNorm 𝔞 : ℤ) : End (CommGrp.mk Q.quotient.toOver))).symm
  rw [map_intCast (Q.quotient.endBaseChange p) (Ideal.absNorm 𝔞 : ℤ)] at hmul
  have hL : (((Ideal.absNorm 𝔞 : ℤ) : End (CommGrp.mk Q.quotient.toOver)).asHom.hom.hom.hom) =
      (𝟙 Q.quotient.toOver) ^ (Ideal.absNorm 𝔞 : ℤ) :=
    CommGrp.intCast_hom_hom_hom (CommGrp.mk Q.quotient.toOver) (Ideal.absNorm 𝔞 : ℤ)
  have hR : (((Ideal.absNorm 𝔞 : ℤ) : End (CommGrp.mk (Q.quotient.baseChange p).toOver)).asHom.hom.hom.hom) =
      (𝟙 (Q.quotient.baseChange p).toOver) ^ (Ideal.absNorm 𝔞 : ℤ) :=
    CommGrp.intCast_hom_hom_hom (CommGrp.mk (Q.quotient.baseChange p).toOver) (Ideal.absNorm 𝔞 : ℤ)
  rw [← hL, hmul, hR]

@[simp, reassoc]
theorem baseChangeMap_idealQuotient_dual_comp_pi [SmoothOfRelativeDimension g A.toOver.hom]
    (C : ClosedInProjSpace A.toScheme A.toOver.hom) :
    baseChangeMap p (idealQuotientDual C) ≫
        baseChangeMap p (idealQuotient g A rm C 𝔞 h𝔞 hN).π =
      (rmActionBaseChange (idealQuotientRMAction g A rm C 𝔞 h𝔞 hN) p).act
        ((Ideal.absNorm 𝔞 : ℕ) : 𝓞 F) := by
  change (AbelianScheme.baseChangeFunctor p).map _ ≫
      (AbelianScheme.baseChangeFunctor p).map _ = _
  rw [← Functor.map_comp, idealQuotient_dual_comp_pi]
  rfl

/-- Base-change stability of kernel points: along any `p : S' ⟶ S`, a `Z`-point `x` of
`A.baseChange p` is killed by `baseChangeMap p Q.π` iff it is killed by `(rmActionBaseChange rm p).act a`
for every `a ∈ 𝔞`. -/
theorem baseChangeMap_quotient_kernel_point_iff
    (Q : QuotientAbelianData g (idealTorsion A rm 𝔞 h𝔞 hN) A (idealTorsionι A rm 𝔞 h𝔞 hN))
    {Z : Over S'} (x : Z ⟶ (A.baseChange p).toOver) :
    x ≫ AbelianScheme.toOverHom (baseChangeMap p Q.π) = 1 ↔
      ∀ a ∈ 𝔞, x ≫ AbelianScheme.toOverHom ((rmActionBaseChange rm p).act a) = 1 := by
  rw [← (abelianBaseChangePointEquiv p Q.quotient Z).map_eq_one_iff,
    abelianBaseChangePointEquiv_comp_baseChangeMap p Q.π x,
    quotient_kernel_point_iff Q]
  refine forall₂_congr fun a _ ↦ ?_
  rw [← (abelianBaseChangePointEquiv p A Z).map_eq_one_iff]
  exact iff_of_eq (congrArg (· = 1) (abelianBaseChangePointEquiv_comp_baseChangeMap p (rm.act a) x).symm)

end IdealQuotientBaseChange

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
