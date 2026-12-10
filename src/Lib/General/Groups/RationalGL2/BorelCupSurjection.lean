module

public import Lib.General.Groups.RationalGL2.BorelFiniteGenBase
public import Lib.General.Groups.RationalGL2.ClebschGordan
public import Lib.General.Groups.RationalGL2.CohomologyBaseChange
public import Lib.General.Groups.RationalGL2.GL2Monoidal
public import Lib.General.Groups.RationalGL2.LerayDegeneration
public import Lib.General.Groups.RationalGL2.TiltingBase
public import Mathlib.Data.ZMod.Basic
import Lib.General.Groups.RationalGL2.BorelCupSurjectionHelper2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# BS2 Corollary 7.9(1): Surjectivity of Borel cohomology cup-product / base-change maps

Using `TiltingBase` (BS2 Lemma 7.8(1)–(4)), proves:
* `borelTwistEval_surjective_of_isGoodFiniteIntModule`: for every finite-rank good `ℤ`-module `W`
  and every `i : ℕ`, `Hⁱ(B, ℤ(i)) ⊗_ℤ H⁰(GL₂, W) → Hⁱ(B, W(i))` is surjective.
* `borelTwistEval_surjective_of_isGoodIntModule`: the same for every `IsGoodIntModule V`.
* `borelCup_surjective` (**BS2 Corollary 7.9(1)**): for `ι : S₁ ⟶ S₂` into a good `ℤ`-module
  `S₂` with `unit₁ : ℤ ⟶ S₁` and `mulL : H⁰(GL₂, S₂) →+ (S₂ ⟶ S₂)` satisfying
  `unit₁ ≫ ι ≫ mulL a = gl2H0ToHom S₂ a`, `borelCupMap ι mulL i` is surjective for all `i ≥ 0`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

section EvaluationAndCupMaps

lemma twistBModuleMap_add {R : Type u} [CommRing R] {V W : GL2Mod R} (f g : V ⟶ W) (j : ℤ) :
    twistBModuleMap R (f + g) j = twistBModuleMap R f j + twistBModuleMap R g j := by
  refine TauCeti.Comodule.Hom.ext fun x ↦ ?_
  change (TensorProduct.map ((resB R).map (f + g)).toLinearMap LinearMap.id) x =
    (TensorProduct.map ((resB R).map f).toLinearMap LinearMap.id) x +
    (TensorProduct.map ((resB R).map g).toLinearMap LinearMap.id) x
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]; abel
  | tmul v r => simp only [TensorProduct.map_tmul, LinearMap.id_apply]; exact TensorProduct.add_tmul _ _ _

/-- Polymorphic bilinear tensor lift avoiding `Module ℤ` instance diamonds. -/
noncomputable def bilinearTensorLift {R : Type*} [CommRing R]
    {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (f : A → B → C)
    (haddL : ∀ a₁ a₂ b, f (a₁ + a₂) b = f a₁ b + f a₂ b)
    (hsmulL : ∀ (r : R) a b, f (r • a) b = r • f a b)
    (haddR : ∀ a b₁ b₂, f a (b₁ + b₂) = f a b₁ + f a b₂)
    (hsmulR : ∀ (r : R) a b, f a (r • b) = r • f a b) :
    (A ⊗[R] B) →ₗ[R] C :=
  TensorProduct.lift (LinearMap.mk₂ R f haddL hsmulL haddR hsmulR)

/-- Lift a bi-additive map on `ℤ`-modules to their tensor product over `ℤ`. -/
noncomputable def intTensorLift {A B C : Type*} [AddCommGroup A] [mA : Module ℤ A]
    [AddCommGroup B] [mB : Module ℤ B] [AddCommGroup C] [mC : Module ℤ C]
    (f : A → B → C)
    (haddL : ∀ a₁ a₂ b, f (a₁ + a₂) b = f a₁ b + f a₂ b)
    (haddR : ∀ a b₁ b₂, f a (b₁ + b₂) = f a b₁ + f a b₂) :
    (A ⊗[ℤ] B) →ₗ[ℤ] C := by
  have hA : mA = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  have hB : mB = AddCommGroup.toIntModule B := Subsingleton.elim _ _
  have hC : mC = AddCommGroup.toIntModule C := Subsingleton.elim _ _
  subst hA; subst hB; subst hC
  exact bilinearTensorLift (R := ℤ) f haddL
    (fun n a b ↦ map_zsmul (AddMonoidHom.mk' (fun x ↦ f x b) fun x y ↦ haddL x y b) n a)
    haddR
    (fun n a b ↦ map_zsmul (AddMonoidHom.mk' (fun y ↦ f a y) fun x y ↦ haddR a x y) n b)

/-- The `GL₂`-module morphism `trivialGL2 ℤ ⟶ V` sending `1` to the invariant corresponding to
`a ∈ H⁰(GL₂, V)`. -/
noncomputable def gl2H0ToHom (V : GL2Mod ℤ) (a : gl2Cohomology ℤ V 0) : trivialGL2 ℤ ⟶ V :=
  (trivialHomEquivFixed ℤ V).symm
    ((TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (OGL2 ℤ) V).hom a)

/-- Canonical evaluation map `Hⁱ(B, ℤ(i)) ⊗_ℤ H⁰(GL₂, V) →ₗ[ℤ] Hⁱ(B, V(i))` sending
`c ⊗ a ↦ Hⁱ(B, (gl2H0ToHom V a)(i))(c)`. -/
noncomputable def borelTwistEval (V : GL2Mod ℤ) (i : ℕ) :
    (borelCohomology ℤ (twistBModule ℤ (trivialGL2 ℤ) (i : ℤ)) i ⊗[ℤ] gl2Cohomology ℤ V 0) →ₗ[ℤ]
      borelCohomology ℤ (twistBModule ℤ V (i : ℤ)) i :=
  intTensorLift
    (fun (c : borelCohomology ℤ (twistBModule ℤ (trivialGL2 ℤ) (i : ℤ)) i)
         (a : gl2Cohomology ℤ V 0) ↦
      ((borelCohomologyFunctor ℤ i).map (twistBModuleMap ℤ (gl2H0ToHom V a) (i : ℤ))).hom c)
    (fun c₁ c₂ a ↦ map_add _ c₁ c₂)
    (fun c a₁ a₂ ↦ by
      have hadd : gl2H0ToHom V (a₁ + a₂) = gl2H0ToHom V a₁ + gl2H0ToHom V a₂ := by simp [gl2H0ToHom]
      rw [hadd, twistBModuleMap_add, Functor.map_add]; rfl)

/-- Cup-product / scalar-multiplication map
`Hⁱ(B, S₁(i)) ⊗_ℤ H⁰(GL₂, S₂) →ₗ[ℤ] Hⁱ(B, S₂(i))` induced by `ι : S₁ ⟶ S₂` and an additive
multiplication action `mulL : H⁰(GL₂, S₂) →+ (S₂ ⟶ S₂)`. -/
noncomputable def borelCupMap {S₁ S₂ : GL2Mod ℤ} (ι : S₁ ⟶ S₂)
    (mulL : gl2Cohomology ℤ S₂ 0 →+ (S₂ ⟶ S₂)) (i : ℕ) :
    (borelCohomology ℤ (twistBModule ℤ S₁ (i : ℤ)) i ⊗[ℤ] gl2Cohomology ℤ S₂ 0) →ₗ[ℤ]
      borelCohomology ℤ (twistBModule ℤ S₂ (i : ℤ)) i :=
  intTensorLift
    (fun (c : borelCohomology ℤ (twistBModule ℤ S₁ (i : ℤ)) i)
         (a : gl2Cohomology ℤ S₂ 0) ↦
      ((borelCohomologyFunctor ℤ i).map (twistBModuleMap ℤ (ι ≫ mulL a) (i : ℤ))).hom c)
    (fun c₁ c₂ a ↦ map_add _ c₁ c₂)
    (fun c a₁ a₂ ↦ by
      rw [map_add, Preadditive.comp_add, twistBModuleMap_add, Functor.map_add]; rfl)

end EvaluationAndCupMaps

section Corollary79Part1

/-- For every finite-rank good `ℤ`-module `W` and every `i : ℕ`, the canonical evaluation map
`Hⁱ(B, ℤ(i)) ⊗_ℤ H⁰(GL₂, W) → Hⁱ(B, W(i))` is surjective (from `TiltingBase` Lemma 7.8(2)–(4)). -/
theorem borelTwistEval_surjective_of_isGoodFiniteIntModule {W : GL2Mod ℤ}
    (hW : IsGoodFiniteIntModule W) (i : ℕ) :
    Function.Surjective (borelTwistEval W i) := by
  exact BorelCupSurjectionHelper.borelTwistEval_surjective_of_isGoodFiniteIntModule hW i

/-- For every good `ℤ`-module `V` (`IsGoodIntModule V`) and every `i : ℕ`, the canonical evaluation
map `Hⁱ(B, ℤ(i)) ⊗_ℤ H⁰(GL₂, V) → Hⁱ(B, V(i))` is surjective. -/
theorem borelTwistEval_surjective_of_isGoodIntModule {V : GL2Mod ℤ}
    (hV : IsGoodIntModule V) (i : ℕ) :
    Function.Surjective (borelTwistEval V i) := by
  exact BorelCupSurjectionHelper.borelTwistEval_surjective_of_isGoodIntModule hV i

/-- **BS2 Corollary 7.9(1)**: for any `GL₂`-module morphism `ι : S₁ ⟶ S₂` into a good `ℤ`-module
`S₂` with a unit `unit₁ : ℤ ⟶ S₁` and invariant multiplication `mulL : H⁰(GL₂, S₂) →+ (S₂ ⟶ S₂)`
satisfying `unit₁ ≫ ι ≫ mulL a = gl2H0ToHom S₂ a`, the cup-product map
`Hⁱ(B, S₁(i)) ⊗_ℤ H⁰(GL₂, S₂) → Hⁱ(B, S₂(i))` is surjective for all `i ≥ 0`. -/
theorem borelCup_surjective {S₁ S₂ : GL2Mod ℤ} (hS₂ : IsGoodIntModule S₂)
    (ι : S₁ ⟶ S₂) (unit₁ : trivialGL2 ℤ ⟶ S₁)
    (mulL : gl2Cohomology ℤ S₂ 0 →+ (S₂ ⟶ S₂))
    (hunit : ∀ a : gl2Cohomology ℤ S₂ 0, unit₁ ≫ ι ≫ mulL a = gl2H0ToHom S₂ a)
    (i : ℕ) :
    Function.Surjective (borelCupMap ι mulL i) := by
  exact BorelCupSurjectionHelper.borelCup_surjective hS₂ ι unit₁ mulL hunit i

end Corollary79Part1

end RationalGL2
