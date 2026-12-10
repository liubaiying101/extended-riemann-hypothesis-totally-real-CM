module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeSheafO
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.AdicStalkTensor
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.EvalBuilder
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.AdicCompletion.Flat.Basic

/-!
# Tensor Distributivity and `H₁`-Invariants Stalk Descent

1. `piTensorProductLeftEquiv`: `(∀ i, B i) ⊗[S] M ≃ₗ[R₀] ∀ i, B i ⊗[S] M` for finite `ι`.
2. `hodgeℰStalkInvariantsEquiv`: identifies `AdicCompletion 𝔪_y ((H.ℰ_O r).presheaf.stalk y)`
   `Rhat_y`-linearly and `L.G`-equivariantly with the `L.H₁`-invariants of
   `AdicCompletion 𝔪_y ((H.ℳ_O (2*r+1)).presheaf.stalk y)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Limits
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open scoped nonZeroDivisors NumberField TensorProduct Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section PiTensor

/-- `R₀`-linear distributivity `(∀ i, B i) ⊗[S] M ≃ₗ[R₀] ∀ i, B i ⊗[S] M` for finite `ι`. -/
def piTensorProductLeftEquiv (R₀ : Type*) {S ι : Type*} [CommRing R₀] [CommRing S] [Finite ι]
    (B : ι → Type*) [∀ i, AddCommGroup (B i)] [∀ i, Module R₀ (B i)] [∀ i, Module S (B i)]
    [∀ i, SMulCommClass R₀ S (B i)] (M : Type*) [AddCommGroup M] [Module S M] :
    letI : Module R₀ (∀ i, B i) := Pi.module _ _ R₀
    letI : SMulCommClass R₀ S (∀ i, B i) := ⟨fun r₀ s f ↦ funext fun i ↦ smul_comm r₀ s (f i)⟩
    letI : SMulCommClass S R₀ (∀ i, B i) := SMulCommClass.symm _ _ _
    letI : Module R₀ ((∀ i, B i) ⊗[S] M) := TensorProduct.leftModule
    letI : ∀ _i : ι, SMulCommClass S R₀ (B _i) := fun _ ↦ SMulCommClass.symm _ _ _
    letI : ∀ _i : ι, Module R₀ (B _i ⊗[S] M) := fun _ ↦ TensorProduct.leftModule
    (∀ i, B i) ⊗[S] M ≃ₗ[R₀] ∀ i, B i ⊗[S] M := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  letI : Module R₀ (∀ i, B i) := Pi.module _ _ R₀
  letI : SMulCommClass R₀ S (∀ i, B i) := ⟨fun r₀ s f ↦ funext fun i ↦ smul_comm r₀ s (f i)⟩
  letI : SMulCommClass S R₀ (∀ i, B i) := SMulCommClass.symm _ _ _
  letI : Module R₀ ((∀ i, B i) ⊗[S] M) := TensorProduct.leftModule
  letI : ∀ _i : ι, SMulCommClass S R₀ (B _i) := fun _ ↦ SMulCommClass.symm _ _ _
  letI : ∀ _i : ι, Module R₀ (B _i ⊗[S] M) := fun _ ↦ TensorProduct.leftModule
  let fwdS : (∀ i, B i) ⊗[S] M →ₗ[S] ∀ i, B i ⊗[S] M :=
    TensorProduct.lift
      { toFun := fun b ↦
          { toFun := fun m i ↦ b i ⊗ₜ[S] m
            map_add' := fun m₁ m₂ ↦ funext fun i ↦ TensorProduct.tmul_add _ _ _
            map_smul' := fun s m ↦ funext fun i ↦ by
              change b i ⊗ₜ[S] (s • m) = s • (b i ⊗ₜ[S] m); simp [TensorProduct.tmul_smul] }
        map_add' := fun b₁ b₂ ↦ by ext m i; exact TensorProduct.add_tmul _ _ _
        map_smul' := fun s b ↦ by
          ext m i; change (s • b i) ⊗ₜ[S] m = s • (b i ⊗ₜ[S] m); simp [TensorProduct.smul_tmul'] }
  let bwdS : (∀ i, B i ⊗[S] M) →ₗ[S] (∀ i, B i) ⊗[S] M :=
    ∑ i : ι, ((LinearMap.single S B i).rTensor M).comp (LinearMap.proj i)
  have hleft : ∀ x, bwdS (fwdS x) = x := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul b m =>
      have hsum : bwdS (fwdS (b ⊗ₜ[S] m)) =
          ∑ i : ι, ((LinearMap.single S B i).rTensor M) (b i ⊗ₜ[S] m) := by
        simp only [bwdS, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
        rfl
      rw [hsum]
      change ∑ i : ι, (Pi.single i (b i)) ⊗ₜ[S] m = b ⊗ₜ[S] m
      rw [← TensorProduct.sum_tmul, Finset.univ_sum_single]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hright : ∀ y, fwdS (bwdS y) = y := fun y ↦ by
    ext j
    have hsum : bwdS y = ∑ i : ι, ((LinearMap.single S B i).rTensor M) (y i) := by
      simp only [bwdS, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [hsum, map_sum, Finset.sum_apply]
    have hterm : ∀ (i : ι) (z : B i ⊗[S] M),
        fwdS (((LinearMap.single S B i).rTensor M) z) j = if h : i = j then h ▸ z else 0 :=
      fun i z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul bi m =>
          change (Pi.single i bi j) ⊗ₜ[S] m = _
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        | add a b ha hb =>
          simp only [map_add, Pi.add_apply, ha, hb]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
    have hterm' : ∀ i : ι, fwdS (((LinearMap.single S B i).rTensor M) (y i)) j =
        if h : i = j then h ▸ y i else 0 := fun i ↦ hterm i (y i)
    simp_rw [hterm']
    simp
  refine
    { toFun := fwdS
      invFun := bwdS
      left_inv := hleft
      right_inv := hright
      map_add' := fwdS.map_add
      map_smul' := fun r x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul b m =>
          ext i
          change (r • b i) ⊗ₜ[S] m = r • (b i ⊗ₜ[S] m)
          rfl
        | add x y hx hy => simp only [smul_add, map_add, hx, hy] }

lemma piTensorProductLeftEquiv_tmul (R₀ : Type*) {S ι : Type*} [CommRing R₀] [CommRing S] [Finite ι]
    (B : ι → Type*) [∀ i, AddCommGroup (B i)] [∀ i, Module R₀ (B i)] [∀ i, Module S (B i)]
    [∀ i, SMulCommClass R₀ S (B i)] (M : Type*) [AddCommGroup M] [Module S M]
    (b : ∀ i, B i) (m : M) (i : ι) :
    letI : Module R₀ (∀ i, B i) := Pi.module _ _ R₀
    letI : SMulCommClass R₀ S (∀ i, B i) := ⟨fun r₀ s f ↦ funext fun i ↦ smul_comm r₀ s (f i)⟩
    letI : SMulCommClass S R₀ (∀ i, B i) := SMulCommClass.symm _ _ _
    letI : Module R₀ ((∀ i, B i) ⊗[S] M) := TensorProduct.leftModule
    letI : ∀ _i : ι, SMulCommClass S R₀ (B _i) := fun _ ↦ SMulCommClass.symm _ _ _
    letI : ∀ _i : ι, Module R₀ (B _i ⊗[S] M) := fun _ ↦ TensorProduct.leftModule
    piTensorProductLeftEquiv R₀ B M (b ⊗ₜ[S] m) i = b i ⊗ₜ[S] m :=
  rfl

end PiTensor

section InvariantsDescent

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

private lemma restrictChar_one {Y : Scheme.{0}} {G : Type*} [Monoid G] (U : Y.Opens) :
    restrictChar (1 : G →* Γ(Y, ⊤)ˣ) U = (1 : G →* Γ(Y, U)ˣ) := by
  ext g; simp [restrictChar]

private lemma unitsMap_one {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {G : Type*} [Monoid G] :
    (Units.map (algebraMap A B : A →* B)).comp (1 : G →* Aˣ) = (1 : G →* Bˣ) := by
  ext g; simp

def baseChangeLinearEquiv' {R S M N : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    S ⊗[R] M ≃ₗ[S] S ⊗[R] N :=
  LinearEquiv.ofLinearMap (e.toLinearMap.baseChange S) (e.symm.toLinearMap.baseChange S)
    (TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ by simp)
    (TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ by simp)

/-- `Rhat_y`-linear and `L.G`-equivariant identification of
`AdicCompletion 𝔪_y ((H.ℰ_O r).presheaf.stalk y)` with the `L.H₁`-invariants of
`AdicCompletion 𝔪_y ((H.ℳ_O (2 * r + 1)).presheaf.stalk y)`. -/
def hodgeℰStalkInvariantsEquiv {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (H : S7HodgeSheafOData L Q) (r : Fin H.m)
    {V : (quotient L.σY').Opens} (hV : IsAffineOpen V)
    {y : quotient L.σY'} (hyV : y ∈ V) :
    let R_y := (quotient L.σY').presheaf.stalk y
    let Rhat_y := AdicCompletion (maximalIdeal R_y) R_y
    { e : AdicCompletion (maximalIdeal R_y) ((H.ℰ_O r).presheaf.stalk y) ≃ₗ[Rhat_y]
        isotypicSubmodule L.H₁ (1 : L.H₁ →* Rhat_yˣ)
          (adicCompletionAction (maximalIdeal R_y)
            (stalkAction y ((H.ρℳ_O (2 * r.1 + 1)).comp L.H₁.subtype))) //
      (∀ x, (e x : AdicCompletion (maximalIdeal R_y) ((H.ℳ_O (2 * r.1 + 1)).presheaf.stalk y)) =
        AdicCompletion.map (maximalIdeal R_y) ((H.ℰ_O_incl r).stalkₗ y) x) ∧
      (∀ (g₀ : L.G) x,
        (e (adicCompletionAction (maximalIdeal R_y)
            (stalkAction y (H.ρℰ_O r)) (L.eDia (QuotientGroup.mk g₀)) x) :
          AdicCompletion (maximalIdeal R_y) ((H.ℳ_O (2 * r.1 + 1)).presheaf.stalk y)) =
        adicCompletionAction (maximalIdeal R_y)
          (stalkAction y (H.ρℳ_O (2 * r.1 + 1))) g₀
          (e x : AdicCompletion (maximalIdeal R_y) ((H.ℳ_O (2 * r.1 + 1)).presheaf.stalk y))) } := by
  let A := Γ(quotient L.σY', V)
  let R_y := (quotient L.σY').presheaf.stalk y
  letI : Algebra A R_y := (quotient L.σY').presheaf.algebra_section_stalk ⟨y, hyV⟩
  let 𝔭 := (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
  letI : IsLocalization.AtPrime R_y 𝔭 := hV.isLocalization_stalk ⟨y, hyV⟩
  let Rhat_y := AdicCompletion (maximalIdeal R_y) R_y
  have : IsLocallyNoetherian (quotient L.σY') := isLocallyNoetherian_quotient Q
  have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : IsNoetherianRing R_y := IsLocalization.isNoetherianRing 𝔭.primeCompl R_y inferInstance
  have : Module.Flat A R_y := IsLocalization.flat R_y 𝔭.primeCompl
  have : Module.Flat R_y Rhat_y := AdicCompletion.flat_of_isNoetherian (maximalIdeal R_y)
  have : Module.Flat A Rhat_y := Module.Flat.trans A R_y Rhat_y
  have hqc_ℳ := H.isQuasicoherent_and_isFiniteType_ℳ_O (2 * r.1 + 1)
  have : (H.ℳ_O (2 * r.1 + 1)).IsQuasicoherent := hqc_ℳ.1
  have : (H.ℳ_O (2 * r.1 + 1)).IsFiniteType := hqc_ℳ.2
  have : (H.ℰ_O r).IsQuasicoherent := inferInstance
  have : (H.ℰ_O r).IsFiniteType := inferInstance
  have : Finite L.H₁ := inferInstance
  let ρM_V := sectionsAction V ((H.ρℳ_O (2 * r.1 + 1)).comp L.H₁.subtype)
  let e1 : AdicCompletion (maximalIdeal R_y) ((H.ℰ_O r).presheaf.stalk y) ≃ₗ[Rhat_y]
      Rhat_y ⊗[A] Γ(H.ℰ_O r, V) :=
    adicStalkEquivTensor (H.ℰ_O r) hV ⟨y, hyV⟩
  let e2 : Rhat_y ⊗[A] Γ(H.ℰ_O r, V) ≃ₗ[Rhat_y]
      Rhat_y ⊗[A] isotypicSubmodule L.H₁ (1 : L.H₁ →* Aˣ) ρM_V :=
    baseChangeLinearEquiv' ((isotypicSheafSectionsEquiv (1 : L.H₁ →* Γ(quotient L.σY', ⊤)ˣ)
      (H.ℳ_O (2 * r.1 + 1)) ((H.ρℳ_O (2 * r.1 + 1)).comp L.H₁.subtype) V).trans
        (LinearEquiv.ofEq _ _ (by rw [restrictChar_one])))
  let e3 : Rhat_y ⊗[A] isotypicSubmodule L.H₁ (1 : L.H₁ →* Aˣ) ρM_V ≃ₗ[Rhat_y]
      isotypicSubmodule L.H₁ (1 : L.H₁ →* Rhat_yˣ) (baseChangeAction Rhat_y ρM_V) :=
    (isotypicBaseChangeEquiv Rhat_y (1 : L.H₁ →* Aˣ) ρM_V).trans
      (LinearEquiv.ofEq _ _ (by rw [unitsMap_one]))
  let eM := (adicStalkEquivTensor (H.ℳ_O (2 * r.1 + 1)) hV ⟨y, hyV⟩).symm
  have heM_eq : IsEquivariant (baseChangeAction Rhat_y ρM_V)
      (adicCompletionAction (maximalIdeal R_y)
        (stalkAction y ((H.ρℳ_O (2 * r.1 + 1)).comp L.H₁.subtype)))
      eM.toLinearMap := fun h ↦ by
    refine LinearMap.ext fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | tmul r₀ s =>
      change eM (r₀ ⊗ₜ[A] ((H.ρℳ_O (2 * r.1 + 1) h.1).asHom.app V s)) =
        AdicCompletion.map (maximalIdeal R_y) ((H.ρℳ_O (2 * r.1 + 1) h.1).asHom.stalkₗ y)
          (eM (r₀ ⊗ₜ[A] s))
      rw [adicStalkEquivTensor_symm_tmul, adicStalkEquivTensor_symm_tmul, LinearMap.map_smul,
        AdicCompletion.map_of]
      congr 2
      rw [Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
      exact (Scheme.Modules.Hom.stalkₗ_germ ((H.ρℳ_O (2 * r.1 + 1) h.1).asHom) V y hyV s).symm
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [LinearMap.comp_apply, map_add] at hx₁ hx₂ ⊢
      rw [hx₁, hx₂]
  let e4 : isotypicSubmodule L.H₁ (1 : L.H₁ →* Rhat_yˣ) (baseChangeAction Rhat_y ρM_V) ≃ₗ[Rhat_y]
      isotypicSubmodule L.H₁ (1 : L.H₁ →* Rhat_yˣ)
        (adicCompletionAction (maximalIdeal R_y)
          (stalkAction y ((H.ρℳ_O (2 * r.1 + 1)).comp L.H₁.subtype))) :=
    isotypicEquiv (1 : L.H₁ →* Rhat_yˣ) eM heM_eq
  let e := e1.trans (e2.trans (e3.trans e4))
  have hval : ∀ x, (e x : AdicCompletion (maximalIdeal R_y) ((H.ℳ_O (2 * r.1 + 1)).presheaf.stalk y)) =
      AdicCompletion.map (maximalIdeal R_y) ((H.ℰ_O_incl r).stalkₗ y) x := by
    let φ₁ : AdicCompletion (maximalIdeal R_y) ((H.ℰ_O r).presheaf.stalk y) →ₗ[Rhat_y]
        AdicCompletion (maximalIdeal R_y) ((H.ℳ_O (2 * r.1 + 1)).presheaf.stalk y) :=
      (isotypicSubmodule L.H₁ (1 : L.H₁ →* Rhat_yˣ) _).subtype.comp e.toLinearMap
    let φ₂ : AdicCompletion (maximalIdeal R_y) ((H.ℰ_O r).presheaf.stalk y) →ₗ[Rhat_y]
        AdicCompletion (maximalIdeal R_y) ((H.ℳ_O (2 * r.1 + 1)).presheaf.stalk y) :=
      AdicCompletion.map (maximalIdeal R_y) ((H.ℰ_O_incl r).stalkₗ y)
    have hlin : φ₁ ∘ₗ e1.symm.toLinearMap = φ₂ ∘ₗ e1.symm.toLinearMap := by
      refine LinearMap.ext fun z ↦ ?_
      induction z using TensorProduct.inductionOn with
      | tmul r₀ s =>
        change (e (e1.symm (r₀ ⊗ₜ[A] s)) : _) =
          AdicCompletion.map (maximalIdeal R_y) ((H.ℰ_O_incl r).stalkₗ y) (e1.symm (r₀ ⊗ₜ[A] s))
        have he1s : e1 (e1.symm (r₀ ⊗ₜ[A] s)) = r₀ ⊗ₜ[A] s := e1.apply_symm_apply _
        have he1s' : e1.symm (r₀ ⊗ₜ[A] s) = r₀ • AdicCompletion.of (maximalIdeal R_y)
            ((H.ℰ_O r).presheaf.stalk y) ((H.ℰ_O r).germₗ ⟨y, hyV⟩ s) :=
          adicStalkEquivTensor_symm_tmul (H.ℰ_O r) hV ⟨y, hyV⟩ r₀ s
        have hcomm : (H.ℰ_O_incl r).stalkₗ y ((H.ℰ_O r).germₗ ⟨y, hyV⟩ s) =
            (H.ℳ_O (2 * r.1 + 1)).germₗ ⟨y, hyV⟩ ((H.ℰ_O_incl r).app V s) := by
          rw [Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
          exact Scheme.Modules.Hom.stalkₗ_germ (H.ℰ_O_incl r) V y hyV s
        have hRHS : AdicCompletion.map (maximalIdeal R_y) ((H.ℰ_O_incl r).stalkₗ y)
              (e1.symm (r₀ ⊗ₜ[A] s)) =
            eM (r₀ ⊗ₜ[A] ((H.ℰ_O_incl r).app V s)) := by
          rw [he1s', LinearMap.map_smul, AdicCompletion.map_of, hcomm,
            ← adicStalkEquivTensor_symm_tmul (H.ℳ_O (2 * r.1 + 1)) hV ⟨y, hyV⟩ r₀
              ((H.ℰ_O_incl r).app V s)]
        have he2_tmul : ((e3 (e2 (r₀ ⊗ₜ[A] s)) : _) : Rhat_y ⊗[A] Γ(H.ℳ_O (2 * r.1 + 1), V)) =
            r₀ ⊗ₜ[A] ((H.ℰ_O_incl r).app V s) := by
          let m₀ : isotypicSubmodule L.H₁ (1 : L.H₁ →* Aˣ) ρM_V :=
            (LinearEquiv.ofEq _ _ (by rw [restrictChar_one]))
              (isotypicSheafSectionsEquiv (1 : L.H₁ →* Γ(quotient L.σY', ⊤)ˣ)
                (H.ℳ_O (2 * r.1 + 1)) ((H.ρℳ_O (2 * r.1 + 1)).comp L.H₁.subtype) V s)
          have h2 : e2 (r₀ ⊗ₜ[A] s) = r₀ ⊗ₜ[A] m₀ := rfl
          have h3 : ((e3 (r₀ ⊗ₜ[A] m₀) : _) : Rhat_y ⊗[A] Γ(H.ℳ_O (2 * r.1 + 1), V)) =
              r₀ ⊗ₜ[A] (m₀ : Γ(H.ℳ_O (2 * r.1 + 1), V)) := rfl
          have hm₀ : (m₀ : Γ(H.ℳ_O (2 * r.1 + 1), V)) = (H.ℰ_O_incl r).app V s := rfl
          rw [h2, h3, hm₀]
        have he1_eq : (e (e1.symm (r₀ ⊗ₜ[A] s)) :
            AdicCompletion (maximalIdeal R_y) ((H.ℳ_O (2 * r.1 + 1)).presheaf.stalk y)) =
            eM ((e3 (e2 (r₀ ⊗ₜ[A] s)) : _) : Rhat_y ⊗[A] Γ(H.ℳ_O (2 * r.1 + 1), V)) := by
          change (e4 (e3 (e2 (e1 (e1.symm (r₀ ⊗ₜ[A] s))))) :
              AdicCompletion (maximalIdeal R_y) ((H.ℳ_O (2 * r.1 + 1)).presheaf.stalk y)) = _
          rw [he1s]; rfl
        rw [he1_eq, he2_tmul, ← hRHS]
      | add z₁ z₂ hz₁ hz₂ =>
        simp only [LinearMap.comp_apply, map_add] at hz₁ hz₂ ⊢
        rw [hz₁, hz₂]
    intro x
    have hx := LinearMap.congr_fun hlin (e1 x)
    change (e (e1.symm (e1 x)) : _) =
      AdicCompletion.map (maximalIdeal R_y) ((H.ℰ_O_incl r).stalkₗ y) (e1.symm (e1 x)) at hx
    rwa [e1.symm_apply_apply] at hx
  refine ⟨e, hval, fun g₀ x ↦ ?_⟩
  rw [hval, hval]
  have hsh : (H.ρℰ_O r (L.eDia (QuotientGroup.mk g₀))).asHom ≫ H.ℰ_O_incl r =
      H.ℰ_O_incl r ≫ (H.ρℳ_O (2 * r.1 + 1) g₀).asHom := by
    change (residualQuotientSheafAction L.H₁ (H.ℳ_O (2 * r.1 + 1)) (H.ρℳ_O (2 * r.1 + 1))
        (L.eDia.symm (L.eDia (QuotientGroup.mk g₀)))).asHom ≫ H.ℰ_O_incl r = _
    rw [L.eDia.symm_apply_apply]
    exact residualQuotientSheafAction_comp_incl L.H₁ _ _ g₀
  change AdicCompletion.map (maximalIdeal R_y) ((H.ℰ_O_incl r).stalkₗ y)
      (AdicCompletion.map (maximalIdeal R_y)
        ((H.ρℰ_O r (L.eDia (QuotientGroup.mk g₀))).asHom.stalkₗ y) x) =
    AdicCompletion.map (maximalIdeal R_y) ((H.ρℳ_O (2 * r.1 + 1) g₀).asHom.stalkₗ y)
      (AdicCompletion.map (maximalIdeal R_y) ((H.ℰ_O_incl r).stalkₗ y) x)
  rw [AdicCompletion.map_comp_apply, AdicCompletion.map_comp_apply,
    ← Scheme.Modules.Hom.stalkₗ_comp, ← Scheme.Modules.Hom.stalkₗ_comp, hsh]

end InvariantsDescent

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
