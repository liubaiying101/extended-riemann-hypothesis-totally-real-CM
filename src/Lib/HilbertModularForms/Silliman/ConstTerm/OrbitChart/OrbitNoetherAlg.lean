module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitFieldFracEmb
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitFracAct
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitSegreForms
public import Lib.HilbertModularForms.Silliman.Rationality.NoetherNormCover
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lift
import Mathlib.Tactic.Ring

/-!
# Homogenization & Algebraic Dependence over Segre Noether Ratios (`OrbitNoetherAlg`)

1. `homogEval` and `homogEval_eq_pow_mul_eval₂`: explicit degree-`D` homogenization of a polynomial
   `P ∈ ℂ[X_1, ..., X_d]` evaluated in any `ℂ`-algebra (used here, in `OrbitSheetPackage`, and in
   `OrbitFormAlgebraicity`).
2. `exists_algDep_over_segre_noether`: every element of `ℂ[K(U')]` is algebraic over the Noether
   ratios `x_k = f_k / f₀` of `segreThetaForm M 𝔫 c₀`.
3. `OrbitSegreNoether` and `exists_orbitSegreNoether`: a dimension-`g` sheared Noether
   normalization of `segreThetaForm M 𝔫 c₀` with `hno_common`, `hL_f0`, `hcusp`, and `himm`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry Complex Filter IsLocalRing NumberField NumberField.InfinitePlace
  TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular Topology UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.Rationality
open scoped Classical Matrix nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

section HomogEval

/-- Degree-`D` homogenization of `P : MvPolynomial (Fin d) ℂ` evaluated at `(y₀, y)`. -/
def homogEval {R : Type*} [CommRing R] [Algebra ℂ R] {d : ℕ} (D : ℕ)
    (Q : MvPolynomial (Fin d) ℂ) (y₀ : R) (y : Fin d → R) : R :=
  ∑ m ∈ Q.support, algebraMap ℂ R (Q.coeff m) *
    y₀ ^ (D - ∑ j : Fin d, m j) * ∏ j : Fin d, y j ^ m j

lemma map_homogEval {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) {d : ℕ} (D : ℕ) (Q : MvPolynomial (Fin d) ℂ) (y₀ : R) (y : Fin d → R) :
    φ (homogEval D Q y₀ y) = homogEval D Q (φ y₀) (fun j ↦ φ (y j)) := by
  simp only [homogEval, map_sum, map_mul, map_pow, map_prod, φ.commutes]

lemma homogEval_eq_pow_mul_eval₂ {K : Type*} [Field K] [Algebra ℂ K] {d : ℕ} {D : ℕ}
    {Q : MvPolynomial (Fin d) ℂ} (hD : Q.totalDegree ≤ D) {y₀ : K} (hy₀ : y₀ ≠ 0)
    (y : Fin d → K) :
    homogEval D Q y₀ y =
      y₀ ^ D * MvPolynomial.eval₂ (algebraMap ℂ K) (fun j ↦ y j / y₀) Q := by
  unfold homogEval
  conv_rhs => rw [Q.as_sum, MvPolynomial.eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : ∑ j : Fin d, m j ≤ D := by
    have h1 : m.sum (fun _ n ↦ n) ≤ D :=
      (Finset.le_sup (f := fun t : Fin d →₀ ℕ ↦ t.sum fun _ n ↦ n) hm).trans hD
    rwa [← Finsupp.sum_fintype m (fun _ n ↦ n) (fun _ ↦ rfl)]
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  have hpow : y₀ ^ (D - ∑ j : Fin d, m j) * y₀ ^ (∑ j : Fin d, m j) = y₀ ^ D := by
    rw [← pow_add, Nat.sub_add_cancel hm_le]
  have hne : y₀ ^ (∑ j : Fin d, m j) ≠ 0 := pow_ne_zero _ hy₀
  field_simp [hne]; rw [← hpow]; ring

lemma homogEval_mem_subalgebra {K : Type*} [Field K] [Algebra ℂ K] (A : Subalgebra ℂ K)
    {d : ℕ} (D : ℕ) (Q : MvPolynomial (Fin d) ℂ) {y₀ : K} {y : Fin d → K}
    (hy₀ : y₀ ∈ A) (hy : ∀ j, y j ∈ A) :
    homogEval D Q y₀ y ∈ A :=
  A.sum_mem fun _ _ ↦ A.mul_mem
    (A.mul_mem (A.algebraMap_mem _) (A.pow_mem hy₀ _))
    (A.prod_mem fun j _ ↦ A.pow_mem (hy j) _)

omit [NumberField.IsTotallyReal F] in
lemma homogEval_hol_apply {d : ℕ} (D : ℕ) (Q : MvPolynomial (Fin d) ℂ)
    (f₀ : HolomorphicHalfSpaceRing F) (fb : Fin d → HolomorphicHalfSpaceRing F)
    (τ : HilbertHalfSpace F) :
    (homogEval D Q f₀ fb).1 τ = homogEval D Q (f₀.1 τ) (fun j ↦ (fb j).1 τ) := by
  let ev : HolomorphicHalfSpaceRing F →ₐ[ℂ] ℂ :=
    { toFun := fun f ↦ f.1 τ, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  exact map_homogEval ev D Q f₀ fb

end HomogEval

section AlgDepAndCountableFibers

private lemma isIntegral_of_isAlgebraic_field {E L : Type*} [Field E] [Field L] [Algebra E L]
    {x : L} (hx : IsAlgebraic E x) : IsIntegral E x :=
  (isAlgebraic_iff_isIntegral).mp hx

/-- Every element of `ℂ[range (orbitK1ToFracℂ)]` is algebraic over `ℂ[x_1, ..., x_d]` for any cone
Noether normalization `Λ` of `segreThetaForm M 𝔫 c₀`. -/
theorem exists_algDep_over_segre_noether (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) [Fintype (OrbitBaseSegreCoord M 𝔫 c₀)] {d : ℕ}
    (Λ : Fin (d + 1) → OrbitBaseSegreCoord M 𝔫 c₀ → ℂ)
    (hNN : TauCeti.IsNoetherNormalization.{0} ℂ Λ
      (fun s ↦ algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
        (segreThetaForm M 𝔫 c₀ s)))
    (hΛ0 : (∑ s, Λ 0 s • segreThetaForm M 𝔫 c₀ s) ≠ 0)
    {u : FractionRing (HolomorphicHalfSpaceRing F)}
    (hu : u ∈ Algebra.adjoin ℂ (Set.range (orbitK1ToFracℂ M 𝔫 c₀))) :
    let ιH := algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
    let x : Fin d → FractionRing (HolomorphicHalfSpaceRing F) := fun k ↦
      ιH (∑ s, Λ k.succ s • segreThetaForm M 𝔫 c₀ s) / ιH (∑ s, Λ 0 s • segreThetaForm M 𝔫 c₀ s)
    ∃ Q : (MvPolynomial (Fin d) ℂ)[X], Q ≠ 0 ∧
      Q.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℂ _) x) u = 0 := by
  let L := FractionRing (HolomorphicHalfSpaceRing F)
  let emb : HolomorphicHalfSpaceRing F →ₐ[ℂ] L := IsScalarTower.toAlgHom ℂ _ L
  let θ := segreThetaForm M 𝔫 c₀
  let g : OrbitBaseSegreCoord M 𝔫 c₀ → L := fun s ↦ emb (θ s)
  have hlin (j : Fin (d + 1)) : ∑ s, Λ j s • g s = emb (∑ s, Λ j s • θ s) := by
    simp [g, map_sum, map_smul]
  have hy0 : ∑ s, Λ 0 s • g s ≠ 0 := by
    rw [hlin 0]; exact (map_ne_zero_iff emb (IsFractionRing.injective _ L)).mpr hΛ0
  let x : Fin d → L := fun k ↦ emb (∑ s, Λ k.succ s • θ s) / emb (∑ s, Λ 0 s • θ s)
  have hx_eq : x = fun k ↦ (∑ s, Λ k.succ s • g s) / (∑ s, Λ 0 s • g s) := by
    funext k; simp [x, hlin]
  let φ : MvPolynomial (Fin d) ℂ →+* L := MvPolynomial.eval₂Hom (algebraMap ℂ L) x
  have hφ_inj : Function.Injective φ := by
    have h1 := algIndep_ratios_of_isNoetherNormalization hNN hy0
    change Function.Injective (MvPolynomial.aeval (R := ℂ) x)
    rw [hx_eq]; exact h1
  let Kx := FractionRing (MvPolynomial (Fin d) ℂ)
  let φK : Kx →+* L := IsFractionRing.lift hφ_inj
  let : Algebra (MvPolynomial (Fin d) ℂ) L := φ.toAlgebra
  let : Algebra Kx L := φK.toAlgebra
  have htower (q : MvPolynomial (Fin d) ℂ) :
      φK (algebraMap (MvPolynomial (Fin d) ℂ) Kx q) = φ q :=
    IsFractionRing.lift_algebraMap hφ_inj q
  have hℂ_alg (c : ℂ) : IsAlgebraic Kx (algebraMap ℂ L c) := by
    have : algebraMap ℂ L c = algebraMap Kx L (algebraMap (MvPolynomial (Fin d) ℂ) Kx (MvPolynomial.C c)) := by
      change algebraMap ℂ L c = φK (algebraMap _ Kx (MvPolynomial.C c))
      rw [htower]; simp [φ]
    rw [this]; exact isAlgebraic_algebraMap _
  have h_seg_f0 (s : OrbitBaseSegreCoord M 𝔫 c₀) :
      IsAlgebraic Kx (g s / (∑ t, Λ 0 t • g t)) := by
    have hint : _root_.IsIntegral (Algebra.adjoin ℂ (Set.range fun k : Fin d ↦
        (∑ t, Λ k.succ t • g t) / (∑ t, Λ 0 t • g t))) (g s / (∑ t, Λ 0 t • g t)) :=
      isIntegral_ratio_of_isNoetherNormalization hNN hy0 s
    rw [← hx_eq] at hint
    obtain ⟨q, hq_m, hq_ev⟩ := hint
    have hsurj : ∀ a : Algebra.adjoin ℂ (Set.range x), ∃ q₀ : MvPolynomial (Fin d) ℂ, φ q₀ = a.1 := by
      intro ⟨a, ha⟩
      refine Algebra.adjoin_induction (fun _ ⟨k, hk⟩ ↦ ⟨MvPolynomial.X k, by simp [φ, hk]⟩)
        (fun c ↦ ⟨MvPolynomial.C c, by simp [φ]⟩)
        (fun _ _ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ ↦ ⟨p₁ + p₂, by simp [map_add, hp₁, hp₂]⟩)
        (fun _ _ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ ↦ ⟨p₁ * p₂, by simp [map_mul, hp₁, hp₂]⟩) ha
    choose lift hlift using hsurj
    let f_lift : Algebra.adjoin ℂ (Set.range x) →+* Kx :=
      { toFun := fun a ↦ algebraMap (MvPolynomial (Fin d) ℂ) Kx (lift a)
        map_one' := by
          rw [← map_one (algebraMap (MvPolynomial (Fin d) ℂ) Kx)]
          exact congrArg _ (hφ_inj (by rw [hlift, map_one]; rfl))
        map_zero' := by
          rw [← map_zero (algebraMap (MvPolynomial (Fin d) ℂ) Kx)]
          exact congrArg _ (hφ_inj (by rw [hlift, map_zero]; rfl))
        map_mul' := fun a b ↦ by
          rw [← map_mul]; congr 1; exact hφ_inj (by rw [map_mul, hlift, hlift, hlift]; rfl)
        map_add' := fun a b ↦ by
          rw [← map_add]; congr 1; exact hφ_inj (by rw [map_add, hlift, hlift, hlift]; rfl) }
    refine ⟨q.map f_lift, (hq_m.map f_lift).ne_zero, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap Kx L).comp f_lift = algebraMap (Algebra.adjoin ℂ (Set.range x)) L := by
      ext a; exact (htower (lift a)).trans (hlift a)
    rwa [hcomp]
  have h_alg_adjoin {S : Set L} {w : L} (hw : w ∈ Algebra.adjoin ℂ S)
      (hS : ∀ z ∈ S, IsAlgebraic Kx z) : IsAlgebraic Kx w :=
    Algebra.adjoin_induction hS hℂ_alg
      (fun _ _ _ _ ha hb ↦ ha.add hb) (fun _ _ _ _ ha hb ↦ ha.mul hb) hw
  have h_div_alg {a b : L} (ha : IsAlgebraic Kx a) (hb : IsAlgebraic Kx b) :
      IsAlgebraic Kx (a / b) := by
    rw [div_eq_mul_inv]; exact ha.mul hb.inv
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : OrbitBaseSegreCoord M 𝔫 c₀, θ s₀ ≠ 0 := by
    obtain ⟨s₀, hs₀⟩ := segreThetaForm_nocommon M 𝔫 c₀ (fun _ ↦ UpperHalfPlane.I)
    exact ⟨s₀, fun h0 ↦ hs₀ (by change (θ s₀).1 _ = 0; rw [h0]; rfl)⟩
  have h_seg_s0 (s : OrbitBaseSegreCoord M 𝔫 c₀) : IsAlgebraic Kx (g s / g s₀) := by
    have : g s / g s₀ = (g s / (∑ t, Λ 0 t • g t)) / (g s₀ / (∑ t, Λ 0 t • g t)) := by
      rw [div_div_div_cancel_right₀ hy0]
    rw [this]; exact h_div_alg (h_seg_f0 s) (h_seg_f0 s₀)
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let Z := orbitBaseScheme M 𝔫 c₀
  let U := orbitBaseBasicOpen M 𝔫 c₀ s₀
  obtain ⟨hneU, hU_mem⟩ := orbitBaseBasicOpen_section_mem_adjoin_segre M 𝔫 c₀ s₀ hs₀
  have h_base (z : Z.functionField) : IsAlgebraic Kx (orbitBaseToFracℂ M 𝔫 c₀ z) := by
    let : IsDomain Γ(Z, U) :=
      Function.Injective.isDomain (Z.germToFunctionField U).hom (Z.germToFunctionField_injective U)
    let : Algebra Γ(Z, U) Z.functionField := (Z.germToFunctionField U).hom.toAlgebra
    have : IsFractionRing Γ(Z, U) Z.functionField :=
      functionField_isFractionRing_of_isAffineOpen Z U (isAffineOpen_orbitBaseBasicOpen M 𝔫 c₀ s₀)
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective (Γ(Z, U))⁰ z
    have hz : z = (Z.germToFunctionField U).hom a / (Z.germToFunctionField U).hom b.1 := by
      rw [← hab]; exact IsFractionRing.mk'_eq_div b
    rw [hz, map_div₀]
    exact h_div_alg
      (h_alg_adjoin (hU_mem a) fun _ ⟨s, hs⟩ ↦ hs ▸ h_seg_s0 s)
      (h_alg_adjoin (hU_mem b.1) fun _ ⟨s, hs⟩ ↦ hs ▸ h_seg_s0 s)
  have h_tw (t : OrbitTwistedField M 𝔫 c₀) : IsAlgebraic Kx (orbitTwistedToFracℂ M 𝔫 c₀ t) := by
    let : Algebra Z.functionField (OrbitTwistedField M 𝔫 c₀) := (kZToTwistedField M 𝔫 c₀).toAlgebra
    have : FiniteDimensional Z.functionField (OrbitTwistedField M 𝔫 c₀) :=
      finiteDimensional_orbitTwistedField M 𝔫 c₀
    obtain ⟨q, hq_m, hq_ev⟩ := Algebra.IsIntegral.isIntegral (R := Z.functionField) t
    let A := integralClosure Kx L
    let fA : Z.functionField →+* A :=
      { toFun := fun z ↦ ⟨orbitBaseToFracℂ M 𝔫 c₀ z, isIntegral_of_isAlgebraic_field (h_base z)⟩
        map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    have hintA : _root_.IsIntegral A (orbitTwistedToFracℂ M 𝔫 c₀ t) := by
      refine ⟨q.map fA, hq_m.map fA, ?_⟩
      change Polynomial.eval₂ (algebraMap A L) (orbitTwistedToFracℂ M 𝔫 c₀ t) (q.map fA) = 0
      rw [Polynomial.eval₂_map]
      have hmap := congrArg (orbitTwistedToFracℂ M 𝔫 c₀) hq_ev
      rw [map_zero, Polynomial.hom_eval₂] at hmap
      convert hmap using 2
      ext z; exact (orbitTwistedToFracℂ_comp_kZ M 𝔫 c₀ z).symm
    exact (isIntegral_trans (R := Kx) (A := A) (B := L) _ hintA).isAlgebraic
  have h_k1 (a : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField) :
      IsAlgebraic Kx (orbitK1ToFracℂ M 𝔫 c₀ a) :=
    h_alg_adjoin (orbitK1ToFracℂ_mem_adjoin_twisted M 𝔫 c₀ a) fun _ ⟨t, ht⟩ ↦ ht ▸ h_tw t
  have hu_alg : IsAlgebraic Kx u := h_alg_adjoin hu fun _ ⟨a, ha⟩ ↦ ha ▸ h_k1 a
  have hclr : ∀ {R₀ L₀ : Type} [CommRing R₀] [IsDomain R₀] [Field L₀]
      (f : R₀ →+* L₀) (hf : Function.Injective f) (w : L₀),
      letI : Algebra (FractionRing R₀) L₀ := (IsFractionRing.lift hf).toAlgebra
      IsAlgebraic (FractionRing R₀) w → ∃ Q : R₀[X], Q ≠ 0 ∧ Q.eval₂ f w = 0 := by
    intro R₀ L₀ _ _ _ f hf w hw
    let : Algebra R₀ L₀ := f.toAlgebra
    let : Algebra (FractionRing R₀) L₀ := (IsFractionRing.lift hf).toAlgebra
    let : IsScalarTower R₀ (FractionRing R₀) L₀ :=
      IsScalarTower.of_algebraMap_eq fun q ↦ (IsFractionRing.lift_algebraMap hf q).symm
    have : FaithfulSMul R₀ L₀ := (faithfulSMul_iff_algebraMap_injective _ _).mpr hf
    exact (IsFractionRing.isAlgebraic_iff (A := R₀) (K := FractionRing R₀) (C := L₀)).mpr hw
  exact hclr φ hφ_inj u hu_alg

omit [NumberField.IsTotallyReal F] in
lemma eval_algDep_div_at_halfSpace {d : ℕ}
    {f₀ a b : HolomorphicHalfSpaceRing F} (hf₀ : f₀ ≠ 0) (hb : b ≠ 0)
    (fb : Fin d → HolomorphicHalfSpaceRing F)
    {Q : (MvPolynomial (Fin d) ℂ)[X]}
    (hQ : Q.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℂ _)
      (fun k ↦ algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) (fb k) /
        algebraMap _ _ f₀)) (algebraMap _ _ a / algebraMap _ _ b) = 0)
    {τ : HilbertHalfSpace F} (hτ0 : f₀.1 τ ≠ 0) (hτb : b.1 τ ≠ 0) :
    (Q.map (MvPolynomial.eval (fun k ↦ (fb k).1 τ / f₀.1 τ))).eval (a.1 τ / b.1 τ) = 0 := by
  let D : ℕ := Q.support.sup fun n ↦ (Q.coeff n).totalDegree
  let N : ℕ := Q.natDegree
  let H : HolomorphicHalfSpaceRing F :=
    ∑ n ∈ Q.support, homogEval D (Q.coeff n) f₀ fb * a ^ n * b ^ (N - n)
  have hH_zero : H = 0 := by
    let emb : HolomorphicHalfSpaceRing F →ₐ[ℂ] FractionRing (HolomorphicHalfSpaceRing F) :=
      IsScalarTower.toAlgHom ℂ _ _
    apply IsFractionRing.injective (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
    rw [map_zero]; change emb H = 0
    have hf0' : emb f₀ ≠ 0 := (map_ne_zero_iff emb (IsFractionRing.injective _ _)).mpr hf₀
    have hb' : emb b ≠ 0 := (map_ne_zero_iff emb (IsFractionRing.injective _ _)).mpr hb
    have hfac : emb H = emb f₀ ^ D * emb b ^ N *
        Q.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℂ _) (fun k ↦ emb (fb k) / emb f₀))
          (emb a / emb b) := by
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
      simp only [H, map_sum, map_mul, map_pow, map_homogEval]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hD : (Q.coeff n).totalDegree ≤ D :=
        Finset.le_sup (f := fun m ↦ (Q.coeff m).totalDegree) hn
      have hnN : n ≤ N := Polynomial.le_natDegree_of_mem_supp n hn
      rw [homogEval_eq_pow_mul_eval₂ hD hf0', div_pow, MvPolynomial.coe_eval₂Hom]
      have hbn : emb b ^ n * emb b ^ (N - n) = emb b ^ N := by
        rw [← pow_add, Nat.add_sub_cancel' hnN]
      have hne : emb b ^ n ≠ 0 := pow_ne_zero _ hb'
      field_simp [hne]; rw [← hbn]; ring
    rw [hfac, show Q.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℂ _) (fun k ↦ emb (fb k) / emb f₀))
      (emb a / emb b) = 0 from hQ, mul_zero]
  have hHτ : H.1 τ = 0 := by rw [hH_zero]; rfl
  have hfacτ : H.1 τ = f₀.1 τ ^ D * b.1 τ ^ N *
      (Q.map (MvPolynomial.eval (fun k ↦ (fb k).1 τ / f₀.1 τ))).eval (a.1 τ / b.1 τ) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    let ev : HolomorphicHalfSpaceRing F →ₐ[ℂ] ℂ :=
      { toFun := fun f ↦ f.1 τ, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have hev (z : HolomorphicHalfSpaceRing F) : ev z = z.1 τ := rfl
    change ev H = _
    simp only [H, map_sum, map_mul, map_pow, map_homogEval]
    simp only [hev]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hD : (Q.coeff n).totalDegree ≤ D :=
      Finset.le_sup (f := fun m ↦ (Q.coeff m).totalDegree) hn
    have hnN : n ≤ N := Polynomial.le_natDegree_of_mem_supp n hn
    rw [homogEval_eq_pow_mul_eval₂ hD hτ0, div_pow]
    have hbn : b.1 τ ^ n * b.1 τ ^ (N - n) = b.1 τ ^ N := by
      rw [← pow_add, Nat.add_sub_cancel' hnN]
    have hne : b.1 τ ^ n ≠ 0 := pow_ne_zero _ hτb
    change f₀.1 τ ^ D * MvPolynomial.eval (fun k ↦ (fb k).1 τ / f₀.1 τ) (Q.coeff n) *
        a.1 τ ^ n * b.1 τ ^ (N - n) =
      f₀.1 τ ^ D * b.1 τ ^ N *
        (MvPolynomial.eval (fun k ↦ (fb k).1 τ / f₀.1 τ) (Q.coeff n) * (a.1 τ ^ n / b.1 τ ^ n))
    field_simp [hne]; rw [← hbn]; ring
  rw [hHτ] at hfacτ
  exact (mul_eq_zero.mp hfacτ.symm).resolve_left
    (mul_ne_zero (pow_ne_zero D hτ0) (pow_ne_zero N hτb))


end AlgDepAndCountableFibers

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
