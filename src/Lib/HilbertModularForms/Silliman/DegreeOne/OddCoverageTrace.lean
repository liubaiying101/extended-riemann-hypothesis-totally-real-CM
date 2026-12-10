module

public import Lib.HilbertModularForms.Interface.GeometricHMFEngine
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.TraceDescentBase
public import Lib.HilbertModularForms.Silliman.PIDRetraction
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Lib.HilbertModularForms.Hecke.CuspConstantTerms
import Lib.HilbertModularForms.Silliman.AbstractEquivSurj
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.TraceDescent
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Odd-Weight `AbstractEquivSurj` Coverage and `R'` Trace Descent

Provides odd-weight surjectivity reduction, norm positivity, and finite flat trace descent:
1. `odd_weight_coverage_of_restriction_twist`: reduces odd-weight surjectivity for all
   `k ≥ K₀` to `exists_surjective_isotypic_restriction_twist`.
2. `norm_pos_of_isAdmissibleWeight_odd`: proves odd `k` + nontrivial `ℤ_[p]`-torsion-free `R`
   + `IsAdmissibleWeight p k 𝔫 R` forces `0 < Algebra.norm ℚ u` on units `≡ 1 mod pPartIdeal p 𝔫`.
3. `UnrExtData`, `extRing := R ⊗[ℤ_[p]] O'`, `extRingTrace`, `Module.Free O' (extRing E R)`,
   `IsNoetherianRing (extRing E R)`, and `trace_descent_formsOverChar_and_constTerm`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing MonoidalCategory NumberField
  TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
  TauCeti.GlobalNumberFields
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Silliman
  Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section OddCoverageAndAdmissible

theorem odd_weight_coverage_of_restriction_twist
    {R M : Type} [CommRing R] [IsNoetherianRing R] [AddCommMonoid M] [Module R M]
    [Module.Finite R M] {Y : Scheme.{0}}
    (j : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)) [IsClosedImmersion j]
    (ℒ : InvertibleSheaf Y) {d : ℕ} (hd : 0 < d)
    (hℒ : Nonempty ((TauCeti.tensorPow ℒ d).obj ≅
      (Scheme.Modules.pullback j).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) 1)))
    {G : Type*} [Monoid G] [Finite G] (ψ : G →* Γ(Y, ⊤)ˣ)
    {m : ℕ} (hm : 0 < m)
    {A B : ℕ → Type*} [∀ k, AddCommGroup (A k)] [∀ k, Module Γ(Y, ⊤) (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, Module Γ(Y, ⊤) (B k)]
    {ρA : ∀ k, G →* Module.End Γ(Y, ⊤) (A k)} {ρB : ∀ k, G →* Module.End Γ(Y, ⊤) (B k)}
    {res : ∀ k, A k →ₗ[Γ(Y, ⊤)] B k} (hres : ∀ k, IsEquivariant (ρA k) (ρB k) (res k))
    (ℰ 𝒬 : Fin m → Y.Modules) [∀ r, (ℰ r).IsQuasicoherent] [∀ r, (ℰ r).IsFiniteType]
    [∀ r, (𝒬 r).IsQuasicoherent] [∀ r, (𝒬 r).IsFiniteType]
    (ρℰ : ∀ r, G →* CategoryTheory.End (ℰ r)) (ρ𝒬 : ∀ r, G →* CategoryTheory.End (𝒬 r))
    (φ : ∀ r, ℰ r ⟶ 𝒬 r) (hφ : ∀ r, SheafEquivariant (ρℰ r) (ρ𝒬 r) (φ r))
    (hsplit : ∀ (r : Fin m) (y : Y), ∃ s :
      AdicCompletion (maximalIdeal (Y.presheaf.stalk y)) ((𝒬 r).presheaf.stalk y) →+
      AdicCompletion (maximalIdeal (Y.presheaf.stalk y)) ((ℰ r).presheaf.stalk y),
      (∀ (a : Γ(Y, ⊤)) x, s (globalToCompletedStalk Y y a • x) =
        globalToCompletedStalk Y y a • s x) ∧
      (∀ g x, s (adicCompletionAction _ (stalkAction y (ρ𝒬 r)) g x) =
        adicCompletionAction _ (stalkAction y (ρℰ r)) g (s x)) ∧
      ∀ x, AdicCompletion.map _ ((φ r).stalkₗ y) (s x) = x)
    (eA : ∀ (q : ℕ) (r : Fin m),
      A (2 * (m * q + r.1) + 1) ≃ₗ[Γ(Y, ⊤)] Γ((TauCeti.tensorPow ℒ q).obj ⊗ ℰ r, ⊤))
    (eB : ∀ (q : ℕ) (r : Fin m),
      B (2 * (m * q + r.1) + 1) ≃ₗ[Γ(Y, ⊤)] Γ((TauCeti.tensorPow ℒ q).obj ⊗ 𝒬 r, ⊤))
    (heA : ∀ (q : ℕ) (r : Fin m),
      IsEquivariant (ρA (2 * (m * q + r.1) + 1)) (sectionsAction ⊤ (tensorLeftAction _ (ρℰ r)))
        (eA q r).toLinearMap)
    (heB : ∀ (q : ℕ) (r : Fin m),
      IsEquivariant (ρB (2 * (m * q + r.1) + 1)) (sectionsAction ⊤ (tensorLeftAction _ (ρ𝒬 r)))
        (eB q r).toLinearMap)
    (hcomm : ∀ (q : ℕ) (r : Fin m),
      (eB q r).toLinearMap ∘ₗ res (2 * (m * q + r.1) + 1) =
        ((sectionsFunctor ⊤).map ((tensorLeft (TauCeti.tensorPow ℒ q).obj).map (φ r))).hom ∘ₗ
          (eA q r).toLinearMap) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, k % 2 = 1 → Function.Surjective (isotypicMap ψ (hres k)) := by
  obtain ⟨k₀, hk₀⟩ := exists_surjective_isotypic_restriction_twist j ℒ hd hℒ ψ hm
    (A := fun n ↦ A (2 * n + 1)) (B := fun n ↦ B (2 * n + 1))
    (ρA := fun n ↦ ρA (2 * n + 1)) (ρB := fun n ↦ ρB (2 * n + 1))
    (res := fun n ↦ res (2 * n + 1)) (fun n ↦ hres (2 * n + 1))
    ℰ 𝒬 ρℰ ρ𝒬 φ hφ hsplit eA eB heA heB hcomm
  refine ⟨2 * k₀ + 1, fun k hk hkodd ↦ ?_⟩
  have hkeq : 2 * (k / 2) + 1 = k := by omega
  have hge : k₀ ≤ k / 2 := by omega
  exact hkeq ▸ hk₀ (k / 2) hge

theorem norm_pos_of_isAdmissibleWeight_odd {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [NumberField F] {k : ℕ} (hk : k % 2 = 1) (𝔫 : (Ideal (𝓞 F))⁰)
    {R : Type} [CommRing R] [Nontrivial R] [Algebra ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hadm : IsAdmissibleWeight p k 𝔫 R) :
    ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F) := by
  rcases hadm with heven | htwo | hpos
  · obtain ⟨t, ht⟩ := heven; omega
  · exfalso
    have h2 : (2 : ℤ_[p]) ≠ 0 := by norm_num
    have h2R : (2 : ℤ_[p]) • (1 : R) = 0 := by
      have h := htwo (1 : R)
      simpa [two_zsmul, two_smul] using h
    exact one_ne_zero ((smul_eq_zero.mp h2R).resolve_left h2)
  · exact hpos

end OddCoverageAndAdmissible

section TraceDescent

variable {p : ℕ} [Fact p.Prime]

/-- Galois trace retraction data for an unramified `ℤ_[p]`-DVR `O'`. -/
structure UnrExtData (p : ℕ) [Fact p.Prime] where
  O' : Type
  [commRing : CommRing O']
  [isDomain : IsDomain O']
  [isDVR : IsDiscreteValuationRing O']
  [algPadic : Algebra ℤ_[p] O']
  [finPadic : Module.Finite ℤ_[p] O']
  Gal : Type
  [fintypeGal : Fintype Gal]
  [groupGal : Group Gal]
  act : Gal → (O' ≃ₐ[ℤ_[p]] O')
  t : O'
  ht_trace : ∑ σ : Gal, act σ t = 1
  πO : O' →ₗ[ℤ_[p]] ℤ_[p]
  hπO_trace : ∀ a : O', algebraMap ℤ_[p] O' (πO a) = ∑ σ : Gal, act σ (t * a)
  hπO_one : πO 1 = 1

attribute [instance] UnrExtData.commRing UnrExtData.isDomain UnrExtData.isDVR
  UnrExtData.algPadic UnrExtData.finPadic UnrExtData.fintypeGal UnrExtData.groupGal

/-- Forgot primitive-root view of `UnramifiedCyclotomicExt p ℤ_[p] m` as `UnrExtData p`. -/
def unrExtDataOfCyclotomic {m : ℕ} (E : UnramifiedCyclotomicExt p ℤ_[p] m) : UnrExtData p :=
  { O' := E.O'
    commRing := E.commRing
    isDomain := E.isDomain
    isDVR := E.isDVR
    algPadic := E.algO
    finPadic := E.finO
    Gal := E.Gal
    fintypeGal := E.fintypeGal
    groupGal := E.groupGal
    act := E.act
    t := E.t
    ht_trace := E.ht_trace
    πO := E.πO
    hπO_trace := E.hπO_trace
    hπO_one := E.hπO_one }

section RingBaseChange

variable (E : UnrExtData p)
variable (R : Type) [CommRing R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
  [Module.IsTorsionFree ℤ_[p] R]

abbrev extRing : Type := R ⊗[ℤ_[p]] E.O'

def extRingAct (σ : E.Gal) : extRing E R ≃+* extRing E R :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[ℤ_[p]] R) (E.act σ)).toRingEquiv

omit [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] in
theorem extRingAct_commutes (σ : E.Gal) (r : R) :
    extRingAct E R σ (algebraMap R (extRing E R) r) = algebraMap R (extRing E R) r := by
  change (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[ℤ_[p]] R) (E.act σ))
    (r ⊗ₜ[ℤ_[p]] (1 : E.O')) = r ⊗ₜ[ℤ_[p]] (1 : E.O')
  simp

def extRingTrace : extRing E R →ₗ[R] R where
  toFun := (TensorProduct.rid ℤ_[p] R).toLinearMap.comp (LinearMap.lTensor R E.πO)
  map_add' := map_add _
  map_smul' r x := by
    induction x using TensorProduct.inductionOn with
    | tmul r' a =>
      simp only [RingHom.id_apply, Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, LinearMap.comp_apply,
        LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
        one_mul, Algebra.algebraMap_self]
      ring
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

omit [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] in
@[simp]
theorem extRingTrace_tmul (r : R) (a : E.O') :
    extRingTrace E R (r ⊗ₜ[ℤ_[p]] a) = E.πO a • r := rfl

omit [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] in
theorem extRingTrace_algebraMap (r : R) :
    extRingTrace E R (algebraMap R (extRing E R) r) = r := by
  change extRingTrace E R (r ⊗ₜ[ℤ_[p]] (1 : E.O')) = r
  rw [extRingTrace_tmul, E.hπO_one, one_smul]

omit [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] in
theorem algebraMap_extRing_injective : Function.Injective (algebraMap R (extRing E R)) :=
  Function.LeftInverse.injective (extRingTrace_algebraMap E R)

omit [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] in
theorem extRingTrace_eq_sum (x : extRing E R) :
    algebraMap R (extRing E R) (extRingTrace E R x) =
      ∑ σ : E.Gal, extRingAct E R σ (((1 : R) ⊗ₜ[ℤ_[p]] E.t) * x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy]
  | tmul r a =>
    rw [extRingTrace_tmul, Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.algebraMap_self, RingHom.id_apply,
      TensorProduct.smul_tmul, Algebra.smul_def, mul_one, E.hπO_trace a, TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ rfl

omit [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] in
instance instModuleFinite_extRing : Module.Finite R (extRing E R) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' ℤ_[p] E.O'
  let gen : Fin n → extRing E R := fun i ↦ (1 : R) ⊗ₜ[ℤ_[p]] f (Pi.single i 1)
  refine Module.Finite.of_surjective
    (LinearMap.lsum R (fun _ : Fin n ↦ R) (extRing E R) fun i ↦
      (LinearMap.lsmul R (extRing E R)).flip (gen i)) ?_
  intro x
  induction x using TensorProduct.inductionOn with
  | add a b ha hb =>
    obtain ⟨ca, hca⟩ := ha; obtain ⟨cb, hcb⟩ := hb
    exact ⟨ca + cb, by rw [map_add, hca, hcb]⟩
  | tmul r a =>
    obtain ⟨u, hu⟩ := hf a
    have ha_eq : a = ∑ i : Fin n, u i • f (Pi.single i (1 : ℤ_[p])) := by
      rw [← hu]
      conv_lhs => rw [show u = ∑ i : Fin n, u i • Pi.single i (1 : ℤ_[p]) from by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [_root_.map_smul]
    refine ⟨fun i ↦ u i • r, ?_⟩
    rw [ha_eq, TensorProduct.tmul_sum, LinearMap.lsum_apply]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.flip_apply, LinearMap.lsmul_apply, gen]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← TensorProduct.smul_tmul,
      one_mul]

/-- Canonical `E.O'`-algebra structure on `extRing E R = R ⊗[ℤ_[p]] E.O'`. -/
@[instance_reducible]
def instAlgebra_O'_extRing : Algebra E.O' (extRing E R) :=
  (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := R) (B := E.O')).toRingHom.toAlgebra

attribute [local instance] instAlgebra_O'_extRing

private def extRingCommEquiv : (E.O' ⊗[ℤ_[p]] R) ≃ₗ[E.O'] extRing E R where
  toFun := TensorProduct.comm ℤ_[p] E.O' R
  invFun := (TensorProduct.comm ℤ_[p] E.O' R).symm
  left_inv := (TensorProduct.comm ℤ_[p] E.O' R).left_inv
  right_inv := (TensorProduct.comm ℤ_[p] E.O' R).right_inv
  map_add' := map_add _
  map_smul' c x := by
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => simp [smul_add, map_add, ha, hb]
    | tmul a r =>
      simp only [RingHom.id_apply, TensorProduct.smul_tmul', TensorProduct.comm_tmul]
      change r ⊗ₜ[ℤ_[p]] (c * a) = Algebra.TensorProduct.includeRight c * (r ⊗ₜ[ℤ_[p]] a)
      simp [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul]

instance instModuleFree_O'_extRing : Module.Free E.O' (extRing E R) := by
  have : Module.Free ℤ_[p] R := Module.free_of_finite_type_torsion_free'
  exact Module.Free.of_basis (((Module.Free.chooseBasis ℤ_[p] R).baseChange E.O').map
    (extRingCommEquiv E R))

instance instIsNoetherianRing_extRing : IsNoetherianRing (extRing E R) := by
  have : Module.Free ℤ_[p] R := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ_[p] R
  have : Finite (Module.Free.ChooseBasisIndex ℤ_[p] R) := Module.Finite.finite_basis b
  have : Module.Finite E.O' (extRing E R) :=
    Module.Finite.of_basis ((b.baseChange E.O').map (extRingCommEquiv E R))
  exact Algebra.FiniteType.isNoetherianRing E.O' (extRing E R)

end RingBaseChange

private lemma constTermMap_sum_smul {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) (p : ℕ) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (f : ι → AdelicFn F)
    (hf : ∀ i ∈ s, f i ∈ ModularForms k (K1 𝔫)) :
    constTermMap P p k 𝔫 (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • constTermMap P p k 𝔫 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext g
    simp only [Finset.sum_empty, constTermMap, normConstTermAdelic, normConstTerm, Pi.zero_apply]
    split_ifs <;> [skip; rfl]
    have h0 : rawConstTerm 𝔫 (0 : AdelicFn F) (cuspRepToGL P (cuspRepOfGL P 𝔫 g)) = 0 :=
      rawConstTerm_eq_of_tendsto (ModularForms k (K1 𝔫)).zero_mem tendsto_const_nhds
    change rawConstTerm 𝔫 (0 : AdelicFn F) (cuspRepToGL P (cuspRepOfGL P 𝔫 g)) * _ * _ * _ = 0
    rw [h0, zero_mul, zero_mul, zero_mul]
  | @insert a s ha ih =>
    have hf_a := hf a (Finset.mem_insert_self a s)
    have hf_s : ∑ i ∈ s, c i • f i ∈ ModularForms k (K1 𝔫) :=
      Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
    ext g; simp only [constTermMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> [skip; simp]
    simp only [normConstTermAdelic, normConstTerm]
    change rawConstTerm 𝔫 (c a • f a + ∑ i ∈ s, c i • f i) _ * _ * _ * _ = _
    rw [rawConstTerm_add (Submodule.smul_mem _ _ hf_a) hf_s, rawConstTerm_smul (c a) hf_a]
    change (c a * rawConstTerm 𝔫 (f a) _ + rawConstTerm 𝔫 (∑ i ∈ s, c i • f i) _) * _ * _ * _ =
      c a * (rawConstTerm 𝔫 (f a) _ * _ * _ * _) + rawConstTerm 𝔫 (∑ i ∈ s, c i • f i) _ * _ * _ * _
    ring

/-- Full FT4 trace descent for `formsOverChar` and `constTermMap` from `extRing E R` to `R`. -/
theorem trace_descent_formsOverChar_and_constTerm {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (E : UnrExtData p) (P : PolarizationData F) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) (R : Type) [CommRing R] [Algebra ℤ_[p] R]
    (ψ : NarrowRayClassGroup 𝔫 →* Rˣ) (v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R)
    (G_k' : QExpansion F (extRing E R))
    (hGk' : G_k' ∈ formsOverChar P k 𝔫 (extRing E R)
      ((Units.map (algebraMap R (extRing E R)).toMonoidHom).comp ψ))
    (hconst' : ∀ (φ' : extRing E R →+* ℂ) (f' : AdelicFn F),
      f' ∈ ModularFormsChar k 𝔫
        ((Units.map φ'.toMonoidHom).comp ((Units.map (algebraMap R (extRing E R)).toMonoidHom).comp ψ)) →
      qExp P k f' = QExpansion.map φ' G_k' →
      constTermMap P p k 𝔫 f' = φ' ∘ (algebraMap R (extRing E R) ∘ v)) :
    let G_k := QExpansion.mapLinear (extRingTrace E R) G_k'
    G_k ∈ formsOverChar P k 𝔫 R ψ ∧
      ∀ (φ : R →+* ℂ) (f : AdelicFn F),
        f ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ) →
        qExp P k f = QExpansion.map φ G_k →
        constTermMap P p k 𝔫 f = φ ∘ v := by
  classical
  intro G_k
  let R' := extRing E R; let tR : R' := (1 : R) ⊗ₜ[ℤ_[p]] E.t
  have hforms := QExpansion_mapLinear_mem_formsOverChar_of_trace_general P k 𝔫
    (algebraMap_extRing_injective E R) (instModuleFinite_extRing E R) (extRingAct E R)
    (extRingAct_commutes E R) (extRingTrace E R) tR (extRingTrace_eq_sum E R) hGk'
  refine ⟨hforms, fun φ f hf hq ↦ ?_⟩
  obtain ⟨φtilde, hφtilde⟩ := exists_complex_extension_of_finite_injective
    (algebraMap_extRing_injective E R) (instModuleFinite_extRing E R) φ
  have hchar_eq (σ : E.Gal) :
      (Units.map (φtilde.comp (extRingAct E R σ).toRingHom).toMonoidHom).comp
        ((Units.map (algebraMap R R').toMonoidHom).comp ψ) =
        (Units.map φ.toMonoidHom).comp ψ := by
    refine MonoidHom.ext fun a ↦ Units.ext ?_
    change φtilde (extRingAct E R σ (algebraMap R R' (ψ a : R))) = φ (ψ a : R)
    rw [extRingAct_commutes E R σ (ψ a : R), ← RingHom.comp_apply φtilde (algebraMap R R'), hφtilde]
  have hex_σ (σ : E.Gal) : ∃ fσ : AdelicFn F,
      fσ ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ) ∧
      qExp P k fσ = QExpansion.map (φtilde.comp (extRingAct E R σ).toRingHom) G_k' ∧
      constTermMap P p k 𝔫 fσ = φ ∘ v := by
    let φσ : R' →+* ℂ := φtilde.comp (extRingAct E R σ).toRingHom
    have hinf : G_k' ∈ ⨅ φ : R' →+* ℂ, Submodule.comap (QExpansion.mapSemilinear φ)
        (qExpImage P k (ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp
          ((Units.map (algebraMap R R').toMonoidHom).comp ψ)))) := hGk'.2
    rw [Submodule.mem_iInf] at hinf
    obtain ⟨⟨fσ, _⟩, hfσ, hqfσ⟩ := Submodule.mem_comap.mp (hinf φσ)
    refine ⟨fσ, (hchar_eq σ) ▸ hfσ, hqfσ, ?_⟩
    rw [hconst' φσ fσ hfσ hqfσ]
    ext g
    change φtilde (extRingAct E R σ (algebraMap R R' (v g))) = φ (v g)
    rw [extRingAct_commutes E R σ (v g), ← RingHom.comp_apply φtilde (algebraMap R R'), hφtilde]
  choose fσ hfσ hqfσ hcfσ using hex_σ
  let fsum : AdelicFn F := ∑ σ : E.Gal, (φtilde (extRingAct E R σ tR)) • fσ σ
  have hfsum_mem : fsum ∈ ModularForms k (K1 𝔫) :=
    Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ (hfσ σ).1
  have hmap_sum (φ : R →+* ℂ) (φtilde : R' →+* ℂ) (hφtilde : φtilde.comp (algebraMap R R') = φ) :
      QExpansion.map φ G_k =
        ∑ σ : E.Gal, (φtilde (extRingAct E R σ tR)) •
          QExpansion.map (φtilde.comp (extRingAct E R σ).toRingHom) G_k' := by
    have hcoeff (x : R') : φ (extRingTrace E R x) =
        ∑ σ : E.Gal, φtilde (extRingAct E R σ tR) * (φtilde.comp (extRingAct E R σ).toRingHom) x := by
      rw [← hφtilde, RingHom.comp_apply, extRingTrace_eq_sum E R x]
      change φtilde.toAddMonoidHom (∑ σ : E.Gal, extRingAct E R σ (tR * x)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      change φtilde (extRingAct E R σ (tR * x)) = _
      rw [map_mul, map_mul]; rfl
    ext 𝔪
    · change φ (extRingTrace E R (G_k'.1 𝔪)) = _
      rw [Prod.fst_sum, Finset.sum_apply, hcoeff]; rfl
    · change φ (extRingTrace E R (G_k'.2 𝔪)) = _
      rw [Prod.snd_sum, Finset.sum_apply, hcoeff]; rfl
  have hqfsum : qExp P k fsum = QExpansion.map φ G_k := by
    let gsum : holomorphicSubmodule (F := F) :=
      ∑ σ : E.Gal, (φtilde (extRingAct E R σ tR)) •
        ⟨fσ σ, ModularForms_le_holomorphic k (K1 𝔫) (hfσ σ).1⟩
    have hgsum_val : (gsum : AdelicFn F) = fsum := by simp [gsum, fsum]
    rw [← hgsum_val]
    change qExpLinear P k gsum = QExpansion.map φ G_k
    rw [map_sum, hmap_sum φ φtilde hφtilde]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [_root_.map_smul]; exact congrArg (_ • ·) (hqfσ σ)
  have hfeq : f = fsum := qExp_injOn P k 𝔫 hf.1 hfsum_mem (hq.trans hqfsum.symm)
  have hsum_t : ∑ σ : E.Gal, φtilde (extRingAct E R σ tR) = 1 := by
    have h1 : ∑ σ : E.Gal, extRingAct E R σ tR = (1 : R) ⊗ₜ[ℤ_[p]] (∑ σ : E.Gal, E.act σ E.t) := by
      rw [TensorProduct.tmul_sum]; rfl
    rw [← map_sum, h1, E.ht_trace]; exact map_one φtilde
  rw [hfeq, constTermMap_sum_smul P p Finset.univ _ _ fun σ _ ↦ (hfσ σ).1]
  ext g; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcfσ]
  rw [← Finset.sum_mul, hsum_t, one_mul]

end TraceDescent

end Lib.HilbertModularForms.Silliman.DegreeOne
