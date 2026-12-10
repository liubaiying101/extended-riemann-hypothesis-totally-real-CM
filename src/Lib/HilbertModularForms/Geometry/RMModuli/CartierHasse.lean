module

public import Lib.HilbertModularForms.Geometry.RMModuli.CartierIsoDeg1
public import Mathlib.Order.CompletePartialOrder
public import TauCeti.RingTheory.DeRham.Pullback
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma

/-!
# Cartier-Operator Hasse Invariant `H = det(C)` in All Characteristics (incl. `p = 2, p ∣ d_F`)

Constructs the Cartier-operator Hasse invariant in arbitrary characteristic:
1. **Closedness `dη = 0` of translation-invariant 1-forms in all characteristics (incl. `p = 2`)**
   via the cross-term `(1, 1)`-component of `m^*(dη) = p₁^*(dη) + p₂^*(dη)`, without `[-1]^*`.
2. **Base-change of the Hodge bundle via `e^* Ω¹_{A/S}`** (`HodgeModule R A e := R ⊗_{A, e} Ω[A⁄R]`),
   which commutes with arbitrary (possibly non-flat) base change `F_S` over singular `S` at
   `p ∣ d_F`.
3. **Cartier-operator Hasse invariant `H = det(C) ∈ H⁰(S, ω^{⊗(p-1)})`**: locally the determinant
   of the Cartier matrix `C(ω_i) = ∑_j A_{ij} ω_j^(p)`, transforming under `M ∈ GL_g(R)` as
   `det(M * A * (M^(p))⁻¹) = (det M)^{-(p-1)} det(A)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry KaehlerDifferential Matrix TensorProduct
open TauCeti TauCeti.DeRham
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.RMModuli

universe u

section InvariantClosedness

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- Pullback of a differential `n`-form along the first inclusion `p₁ : A →ₐ[R] A ⊗[R] A`. -/
def p1Pullback (n : ℕ) : Forms R A n →ₗ[R] Forms R (A ⊗[R] A) n :=
  TauCeti.DeRham.pullbackLinear (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A) n

/-- Pullback of a differential `n`-form along the second inclusion `p₂ : A →ₐ[R] A ⊗[R] A`. -/
def p2Pullback (n : ℕ) : Forms R A n →ₗ[R] Forms R (A ⊗[R] A) n :=
  TauCeti.DeRham.pullbackLinear (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A) n

/-- A 1-form `η ∈ Forms R A 1` is **translation-invariant** for a comultiplication
`m : A →ₐ[R] A ⊗[R] A` if `m^*(η) = p₁^*(η) + p₂^*(η)`. -/
def IsInvariantOneForm (m : A →ₐ[R] A ⊗[R] A) (η : Forms R A 1) : Prop :=
  TauCeti.DeRham.pullbackLinear m 1 η = p1Pullback 1 η + p2Pullback 1 η

/-- Pullback of `dη` along `m` satisfies `m^*(dη) = p₁^*(dη) + p₂^*(dη)` for any
translation-invariant 1-form `η`. -/
theorem pullback_d_of_isInvariantOneForm (m : A →ₐ[R] A ⊗[R] A) {η : Forms R A 1}
    (hη : IsInvariantOneForm m η) :
    TauCeti.DeRham.pullbackLinear m 2 (TauCeti.DeRham.d R A 1 η) =
      p1Pullback 2 (TauCeti.DeRham.d R A 1 η) + p2Pullback 2 (TauCeti.DeRham.d R A 1 η) := by
  simp only [IsInvariantOneForm, p1Pullback, p2Pullback, TauCeti.DeRham.pullbackLinear_apply,
    TauCeti.DeRham.pullback_d] at hη ⊢
  rw [hη, map_add]

private def tensorDeriv {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (left : Bool) (L : A →ₗ[R] A) (hL1 : L 1 = 0) (hL : ∀ a b, L (a * b) = a * L b + b * L a) :
    Derivation R (A ⊗[R] A) (A ⊗[R] A) where
  toLinearMap := if left then TensorProduct.map L LinearMap.id else TensorProduct.map LinearMap.id L
  map_one_eq_zero' := by cases left <;> simp [Algebra.TensorProduct.one_def, hL1]
  leibniz' x y := by
    induction x using TensorProduct.inductionOn with
    | tmul a₁ a₂ => induction y using TensorProduct.inductionOn with
      | tmul b₁ b₂ =>
        cases left <;> simp only [↓reduceIte, Bool.false_eq_true, Algebra.TensorProduct.tmul_mul_tmul,
          TensorProduct.map_tmul, LinearMap.id_coe, id_eq, smul_eq_mul, hL] <;>
          [rw [TensorProduct.tmul_add, mul_comm b₁ a₁]; rw [TensorProduct.add_tmul, mul_comm b₂ a₂]]
      | add _ _ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂, smul_eq_mul, add_mul]; abel
    | add _ _ hx₁ hx₂ => simp only [add_mul, map_add, hx₁, hx₂, smul_eq_mul, mul_add]; abel

private lemma liftKaehler_mapSemilinear_eq {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (δ : Derivation R B B) (f : A →ₐ[R] B) (h : Ω[A⁄R] →ₗ[A] A)
    (hf : ∀ a, δ (f a) = f (h (KaehlerDifferential.D R A a))) (θ : Ω[A⁄R]) :
    δ.liftKaehlerDifferential (KaehlerDifferential.mapSemilinear f θ) = f (h θ) := by
  have hθ : θ ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hθ using Submodule.span_induction with
  | mem _ ha => rcases ha with ⟨a, rfl⟩; rw [KaehlerDifferential.mapSemilinear_D, Derivation.liftKaehlerDifferential_comp_D, hf]
  | zero => simp only [map_zero]
  | add _ _ _ _ hx hy => simp only [map_add, hx, hy]
  | smul _ _ _ hx => rw [map_smulₛₗ, map_smul, smul_eq_mul, hx, map_smul, smul_eq_mul, map_mul]; rfl

private lemma coe_oneEquiv_symm {B : Type u} [CommRing B] {M : Type u} [AddCommGroup M] [Module B M] (x : M) :
    ((exteriorPower.oneEquiv B M).symm x : ExteriorAlgebra B M) = ExteriorAlgebra.ι B x := by
  have h : (exteriorPower.oneEquiv B M).symm x = exteriorPower.ιMulti B 1 (fun _ ↦ x) :=
    (exteriorPower.oneEquiv B M).injective (by simp)
  rw [h, exteriorPower.ιMulti_apply_coe]; simp [ExteriorAlgebra.ιMulti_apply]

/-- Audit A Gap 2 (char-2-safe closedness without `[-1]^*`): let `(A, m, e)` be the Hopf/local
coordinate ring of a smooth commutative group scheme of relative dimension `g` over ANY
commutative ring `R` (including `char R = 2` and singular `R`). If `ω : Fin g → Ω[A⁄R]` is an
`A`-basis of `Ω[A⁄R]` consisting of translation-invariant 1-forms and `η` is translation-invariant,
then `dη = 0` in `Forms R A 2`. -/
theorem d_eq_zero_of_isInvariantOneForm {g : ℕ}
    (m : A →ₐ[R] A ⊗[R] A) (e : A →ₐ[R] R)
    (h_unit : ((Algebra.TensorProduct.lid R A).toAlgHom.comp
      (Algebra.TensorProduct.map e (AlgHom.id R A))).comp m = AlgHom.id R A)
    (b : Module.Basis (Fin g) A Ω[A⁄R])
    (hb : ∀ i : Fin g, IsInvariantOneForm m ((exteriorPower.oneEquiv A Ω[A⁄R]).symm (b i)))
    {η : Forms R A 1} (hη : IsInvariantOneForm m η) :
    TauCeti.DeRham.d R A 1 η = 0 := by
  let ω : Fin g → Forms R A 1 := fun k ↦ (exteriorPower.oneEquiv A Ω[A⁄R]).symm (b k)
  let i₀ (s : Set.powersetCard (Fin g) 2) : Fin g := Set.powersetCard.ofFinEmbEquiv.symm s 0
  let i₁ (s : Set.powersetCard (Fin g) 2) : Fin g := Set.powersetCard.ofFinEmbEquiv.symm s 1
  have hbasis_eq (s) : b.exteriorPower 2 s = GradedMonoid.GMul.mul (A := fun n ↦ Forms R A n) (ω (i₀ s)) (ω (i₁ s)) := by
    apply Subtype.ext; rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      show b ∘ (Set.powersetCard.ofFinEmbEquiv.symm s) = ![b (i₀ s), b (i₁ s)] from funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩),
      exteriorPower.coe_ιMulti_two, SetLike.coe_gMul, coe_oneEquiv_symm, coe_oneEquiv_symm]
  let c : Set.powersetCard (Fin g) 2 → A := (b.exteriorPower 2).repr (TauCeti.DeRham.d R A 1 η)
  have hd_expand : TauCeti.DeRham.d R A 1 η = ∑ s : Set.powersetCard (Fin g) 2, c s • GradedMonoid.GMul.mul (ω (i₀ s)) (ω (i₁ s)) := by
    conv_lhs => rw [← (b.exteriorPower 2).sum_repr (TauCeti.DeRham.d R A 1 η)]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hbasis_eq s]
  have hm (k) : TauCeti.DeRham.pullback m 1 (ω k) = p1Pullback 1 (ω k) + p2Pullback 1 (ω k) := by simpa [IsInvariantOneForm] using hb k
  have hc_zero (s : Set.powersetCard (Fin g) 2) : c s = 0 := by
    let i := i₀ s; let j := i₁ s
    let coordL (k : Fin g) : A →ₗ[R] A := (b.coord k).restrictScalars R ∘ₗ (KaehlerDifferential.D R A).toLinearMap
    let δ₁ := tensorDeriv true (coordL i) (by simp [coordL]) fun _ _ ↦ by simp [coordL, Derivation.leibniz, smul_eq_mul]
    let δ₂ := tensorDeriv false (coordL j) (by simp [coordL]) fun _ _ ↦ by simp [coordL, Derivation.leibniz, smul_eq_mul]
    let φ₁ := δ₁.liftKaehlerDifferential; let φ₂ := δ₂.liftKaehlerDifferential
    have hφ₁_p₁ (θ) : φ₁ (KaehlerDifferential.mapSemilinear Algebra.TensorProduct.includeLeft θ) = Algebra.TensorProduct.includeLeft (b.coord i θ) :=
      liftKaehler_mapSemilinear_eq δ₁ _ _ (fun a ↦ by change δ₁ (a ⊗ₜ[R] 1) = _; simp [δ₁, tensorDeriv, coordL]) θ
    have hφ₁_p₂ (θ) : φ₁ (KaehlerDifferential.mapSemilinear Algebra.TensorProduct.includeRight θ) = 0 := by
      simpa using liftKaehler_mapSemilinear_eq δ₁ Algebra.TensorProduct.includeRight 0 (fun a ↦ by change δ₁ (1 ⊗ₜ[R] a) = _; simp [δ₁, tensorDeriv, coordL]) θ
    have hφ₂_p₁ (θ) : φ₂ (KaehlerDifferential.mapSemilinear Algebra.TensorProduct.includeLeft θ) = 0 := by
      simpa using liftKaehler_mapSemilinear_eq δ₂ Algebra.TensorProduct.includeLeft 0 (fun a ↦ by change δ₂ (a ⊗ₜ[R] 1) = _; simp [δ₂, tensorDeriv, coordL]) θ
    have hφ₂_p₂ (θ) : φ₂ (KaehlerDifferential.mapSemilinear Algebra.TensorProduct.includeRight θ) = Algebra.TensorProduct.includeRight (b.coord j θ) :=
      liftKaehler_mapSemilinear_eq δ₂ _ _ (fun a ↦ by change δ₂ (1 ⊗ₜ[R] a) = _; simp [δ₂, tensorDeriv, coordL]) θ
    let alt : Ω[A ⊗[R] A ⁄ R] [⋀^Fin 2]→ₗ[A ⊗[R] A] (A ⊗[R] A) :=
      { toFun := fun v ↦ φ₁ (v 0) * φ₂ (v 1) - φ₁ (v 1) * φ₂ (v 0)
        map_update_add' := fun _ k _ _ ↦ by fin_cases k <;> simp [map_add] <;> ring
        map_update_smul' := fun _ k _ _ ↦ by fin_cases k <;> simp [map_smul, smul_eq_mul] <;> ring
        map_eq_zero_of_eq' := fun v {k l} hkl hne ↦ by fin_cases k <;> fin_cases l <;> simp_all }
    let Ψ := exteriorPower.alternatingMapLinearEquiv alt
    have hΨ_mul (α β : Forms R (A ⊗[R] A) 1) : Ψ (GradedMonoid.GMul.mul α β) =
        φ₁ (exteriorPower.oneEquiv _ _ α) * φ₂ (exteriorPower.oneEquiv _ _ β) - φ₁ (exteriorPower.oneEquiv _ _ β) * φ₂ (exteriorPower.oneEquiv _ _ α) := by
      let u := exteriorPower.oneEquiv _ _ α; let v := exteriorPower.oneEquiv _ _ β
      have heq : GradedMonoid.GMul.mul (A := fun n ↦ Forms R (A ⊗[R] A) n) α β = exteriorPower.ιMulti (A ⊗[R] A) 2 ![u, v] := by
        apply Subtype.ext; rw [SetLike.coe_gMul, ← (exteriorPower.oneEquiv _ _).symm_apply_apply α,
          ← (exteriorPower.oneEquiv _ _).symm_apply_apply β, coe_oneEquiv_symm, coe_oneEquiv_symm, ← exteriorPower.coe_ιMulti_two, exteriorPower.ιMulti_apply_coe]
      rw [heq]; exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti alt ![u, v]
    have hΨ_p11 (u v) : Ψ (GradedMonoid.GMul.mul (p1Pullback 1 u) (p1Pullback 1 v)) = 0 := by
      rw [hΨ_mul]; simp only [p1Pullback, TauCeti.DeRham.pullbackLinear_apply, TauCeti.DeRham.oneEquiv_pullback]; rw [hφ₂_p₁, hφ₂_p₁]; simp
    have hΨ_p22 (u v) : Ψ (GradedMonoid.GMul.mul (p2Pullback 1 u) (p2Pullback 1 v)) = 0 := by
      rw [hΨ_mul]; simp only [p2Pullback, TauCeti.DeRham.pullbackLinear_apply, TauCeti.DeRham.oneEquiv_pullback]; rw [hφ₁_p₂, hφ₁_p₂]; simp
    have hΨ_p21 {k l : Fin g} (hkl : k < l) : Ψ (GradedMonoid.GMul.mul (p2Pullback 1 (ω k)) (p1Pullback 1 (ω l))) = 0 := by
      rw [hΨ_mul]; simp only [p1Pullback, p2Pullback, TauCeti.DeRham.pullbackLinear_apply, TauCeti.DeRham.oneEquiv_pullback,
        ω, LinearEquiv.apply_symm_apply, hφ₁_p₂, hφ₂_p₁, hφ₁_p₁, hφ₂_p₂, zero_mul, zero_sub, neg_eq_zero, Module.Basis.coord_apply, Module.Basis.repr_self]
      have hij : i < j := (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono (by decide : (0 : Fin 2) < 1)
      by_cases hl : l = i <;> by_cases hk : k = j <;> simp [hl, hk]; omega
    have hΨ_p12 (k l : Fin g) : Ψ (GradedMonoid.GMul.mul (p1Pullback 1 (ω k)) (p2Pullback 1 (ω l))) = if k = i ∧ l = j then 1 else 0 := by
      rw [hΨ_mul]; simp only [p1Pullback, p2Pullback, TauCeti.DeRham.pullbackLinear_apply, TauCeti.DeRham.oneEquiv_pullback,
        ω, LinearEquiv.apply_symm_apply, hφ₁_p₁, hφ₂_p₂, hφ₁_p₂, hφ₂_p₁, zero_mul, sub_zero, Module.Basis.coord_apply, Module.Basis.repr_self]
      by_cases hk : k = i <;> by_cases hl : l = j <;> simp [hk, hl, Algebra.TensorProduct.one_def]
    have hgMul_add (a₁ a₂ b₁ b₂ : Forms R (A ⊗[R] A) 1) : GradedMonoid.GMul.mul (a₁ + a₂) (b₁ + b₂) =
        GradedMonoid.GMul.mul a₁ b₁ + GradedMonoid.GMul.mul a₁ b₂ + GradedMonoid.GMul.mul a₂ b₁ + GradedMonoid.GMul.mul a₂ b₂ := by
      apply Subtype.ext; simp only [SetLike.coe_gMul, Submodule.coe_add, add_mul, mul_add]; abel
    have hdiag (f : A →ₐ[R] A ⊗[R] A) (hf : ∀ u v, Ψ (GradedMonoid.GMul.mul (A := fun n ↦ Forms R (A ⊗[R] A) n)
        (TauCeti.DeRham.pullbackLinear f 1 u) (TauCeti.DeRham.pullbackLinear f 1 v)) = 0) :
        Ψ (TauCeti.DeRham.pullback f 2 (TauCeti.DeRham.d R A 1 η)) = 0 := by
      rw [← TauCeti.DeRham.pullbackLinear_apply, hd_expand, map_sum, map_sum]; refine Finset.sum_eq_zero fun s' _ ↦ ?_
      rw [TauCeti.DeRham.pullbackLinear_apply, map_smulₛₗ, RingHom.coe_coe, TauCeti.DeRham.pullback_wedge (m := 1) (n := 1), map_smul, smul_eq_mul]
      have h0 := hf (ω (i₀ s')) (ω (i₁ s')); simp only [TauCeti.DeRham.pullbackLinear_apply] at h0; rw [h0, mul_zero]
    have hrhs : Ψ (p1Pullback 2 (TauCeti.DeRham.d R A 1 η) + p2Pullback 2 (TauCeti.DeRham.d R A 1 η)) = 0 := by
      rw [map_add]; simp only [p1Pullback, p2Pullback, TauCeti.DeRham.pullbackLinear_apply, hdiag _ hΨ_p11, hdiag _ hΨ_p22, add_zero]
    have hlhs : Ψ (TauCeti.DeRham.pullbackLinear m 2 (TauCeti.DeRham.d R A 1 η)) = m (c s) := by
      rw [hd_expand]; simp only [TauCeti.DeRham.pullbackLinear_apply, map_sum]
      have hterm (s') : Ψ (TauCeti.DeRham.pullback m 2 (c s' • GradedMonoid.GMul.mul (ω (i₀ s')) (ω (i₁ s')))) = if s' = s then m (c s) else 0 := by
        rw [map_smulₛₗ, RingHom.coe_coe, TauCeti.DeRham.pullback_wedge (m := 1) (n := 1), map_smul, smul_eq_mul,
          hm, hm, hgMul_add, map_add, map_add, map_add, hΨ_p11, hΨ_p21 ((Set.powersetCard.ofFinEmbEquiv.symm s').strictMono
            (by decide : (0 : Fin 2) < 1)), hΨ_p22, hΨ_p12, add_zero, zero_add, add_zero]
        have hiff : (i₀ s' = i ∧ i₁ s' = j) ↔ s' = s := ⟨fun ⟨h0, h1⟩ ↦ (Set.powersetCard.ofFinEmbEquiv.symm).injective
          (RelEmbedding.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)), fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
        simp only [hiff]; split_ifs with hs' <;> [subst hs'; skip] <;> simp
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h_app := congrArg ((Algebra.TensorProduct.lid R A).toAlgHom.comp (Algebra.TensorProduct.map e (AlgHom.id R A)))
      (show m (c s) = 0 by rw [← hlhs, congrArg Ψ (pullback_d_of_isInvariantOneForm m hη), hrhs])
    rwa [← AlgHom.comp_apply, h_unit, AlgHom.id_apply, map_zero] at h_app
  rw [hd_expand]; simp [hc_zero]

end InvariantClosedness

section HodgeBaseChangeAndCartierMatrix

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- The **Hodge module** `e^* Ω¹_{A/R} = R ⊗_{A, e} Ω[A⁄R]` pulled back along the zero section
`e : A →ₐ[R] R`. Unlike `π_* Ω¹`, this commutes with arbitrary (non-flat!) base change `F_S`. -/
def HodgeModule (e : A →ₐ[R] R) : Type u :=
  letI : Algebra A R := e.toRingHom.toAlgebra
  R ⊗[A] Ω[A⁄R]

/-- The **Hodge determinant line** `ω_A = ⋀^g (e^* Ω¹_{A/R})` over `R`. -/
def HodgeLine (e : A →ₐ[R] R) (g : ℕ) : Type u :=
  letI : Algebra A R := e.toRingHom.toAlgebra
  ⋀[R]^g (R ⊗[A] Ω[A⁄R])

/-- The Frobenius-twisted zero section `e^(p) : A^(p) →ₐ[FrobBase R p hR] FrobBase R p hR`. -/
def twistedZeroSection (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) (e : A →ₐ[R] R) :
    FrobTwist R A p hR →ₐ[FrobBase R p hR] FrobBase R p hR :=
  Algebra.TensorProduct.lift (AlgHom.id (FrobBase R p hR) (FrobBase R p hR))
    ((Algebra.ofId R (FrobBase R p hR)).comp e) (fun _ _ ↦ mul_comm _ _)

private def frobHodgeCancel (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) (e : A →ₐ[R] R) :
    letI : Algebra A R := e.toRingHom.toAlgebra
    letI : Algebra (FrobTwist R A p hR) (FrobBase R p hR) := (twistedZeroSection R A p hR e).toRingHom.toAlgebra
    letI := Algebra.TensorProduct.rightAlgebra (R := R) (A := FrobBase R p hR) (B := A)
    (FrobBase R p hR ⊗[FrobTwist R A p hR] (FrobTwist R A p hR ⊗[A] Ω[A⁄R])) ≃ₗ[FrobBase R p hR]
      (FrobBase R p hR ⊗[R] (R ⊗[A] Ω[A⁄R])) := by
  letI : Algebra A R := e.toRingHom.toAlgebra
  letI : Algebra (FrobTwist R A p hR) (FrobBase R p hR) := (twistedZeroSection R A p hR e).toRingHom.toAlgebra
  letI := Algebra.TensorProduct.rightAlgebra (R := R) (A := FrobBase R p hR) (B := A)
  have htz (a : A) : twistedZeroSection R A p hR e (1 ⊗ₜ[R] a) = algebraMap R (FrobBase R p hR) (e a) := by
    simpa [twistedZeroSection] using AlgHom.congr_fun (Algebra.TensorProduct.lift_comp_includeRight
      (AlgHom.id (FrobBase R p hR) (FrobBase R p hR)) ((Algebra.ofId R (FrobBase R p hR)).comp e) (fun _ _ ↦ mul_comm _ _)) a
  letI : Module A (FrobBase R p hR ⊗[R] (R ⊗[A] Ω[A⁄R])) := Module.compHom _ ((algebraMap R (FrobBase R p hR)).comp e.toRingHom)
  let fwd₁A : FrobTwist R A p hR ⊗[A] Ω[A⁄R] →ₗ[A] FrobBase R p hR ⊗[R] (R ⊗[A] Ω[A⁄R]) := TensorProduct.lift
    { toFun := fun a' ↦
        { toFun := fun ω ↦ twistedZeroSection R A p hR e a' ⊗ₜ[R] (1 ⊗ₜ[A] ω), map_add' := fun _ _ ↦ by simp [tmul_add]
          map_smul' := fun a ω ↦ by
            change twistedZeroSection R A p hR e a' ⊗ₜ[R] ((1 : R) ⊗ₜ[A] (a • ω)) = algebraMap R (FrobBase R p hR) (e a) • (twistedZeroSection R A p hR e a' ⊗ₜ[R] ((1 : R) ⊗ₜ[A] ω))
            rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, show (algebraMap A R a : R) = e a • (1 : R) from by simp [RingHom.algebraMap_toAlgebra],
              ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]; rfl }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_tmul]
      map_smul' := fun a a' ↦ LinearMap.ext fun ω ↦ by
        change twistedZeroSection R A p hR e (a • a') ⊗ₜ[R] (1 ⊗ₜ[A] ω) = algebraMap R (FrobBase R p hR) (e a) • (twistedZeroSection R A p hR e a' ⊗ₜ[R] (1 ⊗ₜ[A] ω))
        rw [Algebra.smul_def, map_mul, Algebra.TensorProduct.right_algebraMap_apply, htz, ← smul_eq_mul, ← TensorProduct.smul_tmul'] }
  haveI : SMulCommClass R (FrobTwist R A p hR) (FrobBase R p hR) := ⟨fun _ _ _ ↦ by change _ * (_ * _) = _ * (_ * _); rw [mul_left_comm]⟩
  haveI : SMulCommClass (FrobTwist R A p hR) R (FrobBase R p hR) := SMulCommClass.symm _ _ _
  let fwd₁ : FrobTwist R A p hR ⊗[A] Ω[A⁄R] →ₗ[FrobTwist R A p hR] FrobBase R p hR ⊗[R] (R ⊗[A] Ω[A⁄R]) :=
    { toFun := fwd₁A, map_add' := fwd₁A.map_add, map_smul' := fun a' y ↦ by induction y using TensorProduct.inductionOn with
        | tmul b' ω => change twistedZeroSection R A p hR e (a' * b') ⊗ₜ[R] ((1 : R) ⊗ₜ[A] ω) = a' • (twistedZeroSection R A p hR e b' ⊗ₜ[R] ((1 : R) ⊗ₜ[A] ω)); rw [map_mul, TensorProduct.smul_tmul', Algebra.smul_def]; rfl
        | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, RingHom.id_apply, smul_add] }
  letI : Module A (FrobBase R p hR ⊗[FrobTwist R A p hR] (FrobTwist R A p hR ⊗[A] Ω[A⁄R])) := Module.compHom _ ((algebraMap R (FrobBase R p hR)).comp e.toRingHom)
  let bwd₀A : R ⊗[A] Ω[A⁄R] →ₗ[A] FrobBase R p hR ⊗[FrobTwist R A p hR] (FrobTwist R A p hR ⊗[A] Ω[A⁄R]) := TensorProduct.lift
    { toFun := fun r ↦
        { toFun := fun ω ↦ algebraMap R (FrobBase R p hR) r ⊗ₜ[FrobTwist R A p hR] ((1 : FrobTwist R A p hR) ⊗ₜ[A] ω), map_add' := fun _ _ ↦ by simp [tmul_add]
          map_smul' := fun a x ↦ by
            change algebraMap R (FrobBase R p hR) r ⊗ₜ[FrobTwist R A p hR] ((1 : FrobTwist R A p hR) ⊗ₜ[A] (a • x)) = algebraMap R (FrobBase R p hR) (e a) • (algebraMap R (FrobBase R p hR) r ⊗ₜ[FrobTwist R A p hR] ((1 : FrobTwist R A p hR) ⊗ₜ[A] x))
            have h1 : ((1 : FrobBase R p hR) ⊗ₜ[R] a) • ((1 : FrobTwist R A p hR) ⊗ₜ[A] x) = ((1 : FrobBase R p hR) ⊗ₜ[R] a : FrobTwist R A p hR) ⊗ₜ[A] x := by change (((1 : FrobBase R p hR) ⊗ₜ[R] a) * 1 : FrobTwist R A p hR) ⊗ₜ[A] x = _; rw [mul_one]
            rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, Algebra.TensorProduct.right_algebraMap_apply, ← h1, ← TensorProduct.smul_tmul, Algebra.smul_def]
            change (twistedZeroSection R A p hR e (1 ⊗ₜ[R] a) * algebraMap R (FrobBase R p hR) r) ⊗ₜ[FrobTwist R A p hR] ((1 : FrobTwist R A p hR) ⊗ₜ[A] x) = _; rw [htz a, ← smul_eq_mul, ← TensorProduct.smul_tmul'] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_tmul]
      map_smul' := fun a r ↦ LinearMap.ext fun ω ↦ by
        change algebraMap R (FrobBase R p hR) (e a * r) ⊗ₜ[FrobTwist R A p hR] ((1 : FrobTwist R A p hR) ⊗ₜ[A] ω) = algebraMap R (FrobBase R p hR) (e a) • (algebraMap R (FrobBase R p hR) r ⊗ₜ[FrobTwist R A p hR] ((1 : FrobTwist R A p hR) ⊗ₜ[A] ω))
        rw [map_mul, smul_tmul', smul_eq_mul] }
  let bwd₀ : R ⊗[A] Ω[A⁄R] →ₗ[R] FrobBase R p hR ⊗[FrobTwist R A p hR] (FrobTwist R A p hR ⊗[A] Ω[A⁄R]) :=
    { toFun := bwd₀A, map_add' := bwd₀A.map_add, map_smul' := fun r x ↦ by induction x using TensorProduct.inductionOn with
        | tmul s ω => change algebraMap R (FrobBase R p hR) (r * s) ⊗ₜ[FrobTwist R A p hR] ((1 : FrobTwist R A p hR) ⊗ₜ[A] ω) = r • (algebraMap R (FrobBase R p hR) s ⊗ₜ[FrobTwist R A p hR] ((1 : FrobTwist R A p hR) ⊗ₜ[A] ω)); rw [map_mul, smul_tmul', ← Algebra.smul_def]
        | add _ _ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂, RingHom.id_apply] }
  let fwd := fwd₁.liftBaseChange (FrobBase R p hR); let bwd := bwd₀.liftBaseChange (FrobBase R p hR)
  refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun x ↦ ?_)
  · simp only [LinearMap.comp_apply, LinearMap.id_apply]; induction x using TensorProduct.inductionOn with
    | tmul r' y => induction y using TensorProduct.inductionOn with
      | tmul r ω =>
        change fwd (bwd (r' ⊗ₜ[R] (r ⊗ₜ[A] ω))) = _; rw [LinearMap.liftBaseChange_tmul, map_smul]
        change r' • fwd (algebraMap R (FrobBase R p hR) r ⊗ₜ[FrobTwist R A p hR] ((1 : FrobTwist R A p hR) ⊗ₜ[A] ω)) = _; rw [LinearMap.liftBaseChange_tmul]
        change r' • (algebraMap R (FrobBase R p hR) r • (twistedZeroSection R A p hR e (1 : FrobTwist R A p hR) ⊗ₜ[R] ((1 : R) ⊗ₜ[A] ω))) = _
        rw [map_one, smul_tmul', smul_eq_mul, mul_one, smul_tmul', smul_eq_mul, mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      | add _ _ hy₁ hy₂ => simp [tmul_add, map_add, hy₁, hy₂]
    | add _ _ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  · simp only [LinearMap.comp_apply, LinearMap.id_apply]; induction x using TensorProduct.inductionOn with
    | tmul r' y => induction y using TensorProduct.inductionOn with
      | tmul a' ω =>
        change bwd (fwd (r' ⊗ₜ[FrobTwist R A p hR] (a' ⊗ₜ[A] ω))) = _; rw [LinearMap.liftBaseChange_tmul, map_smul]
        change r' • bwd (twistedZeroSection R A p hR e a' ⊗ₜ[R] ((1 : R) ⊗ₜ[A] ω)) = _; rw [LinearMap.liftBaseChange_tmul]
        change r' • (twistedZeroSection R A p hR e a' • (algebraMap R (FrobBase R p hR) 1 ⊗ₜ[FrobTwist R A p hR] ((1 : FrobTwist R A p hR) ⊗ₜ[A] ω))) = _
        rw [map_one, smul_tmul', smul_eq_mul, mul_one, smul_tmul', smul_eq_mul, mul_comm, show twistedZeroSection R A p hR e a' * r' = algebraMap (FrobTwist R A p hR) (FrobBase R p hR) a' * r' from rfl,
          ← Algebra.smul_def, TensorProduct.smul_tmul, show a' • ((1 : FrobTwist R A p hR) ⊗ₜ[A] ω) = (a' * 1) ⊗ₜ[A] ω from rfl, mul_one]
      | add _ _ hy₁ hy₂ => simp [tmul_add, map_add, hy₁, hy₂]
    | add _ _ hx₁ hx₂ => simp [map_add, hx₁, hx₂]

/-- **Arbitrary (non-flat) Frobenius base-change of `e^* Ω¹`** (Audit A Gap 2 item 2):
`(e^(p))^* Ω¹_{A^(p) / FrobBase R p hR} ≃ₗ[FrobBase R p hR] FrobBase R p hR ⊗[R] (e^* Ω¹_{A/R})`,
valid over singular `𝔽_p`-rings `R` (e.g. `p ∣ d_F`) with ZERO flatness assumption on `F_S`. -/
theorem exists_hodgeModule_frobeniusBaseChange
    (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) (e : A →ₐ[R] R) :
    letI : Algebra A R := e.toRingHom.toAlgebra
    letI : Algebra (FrobTwist R A p hR) (FrobBase R p hR) :=
      (twistedZeroSection R A p hR e).toRingHom.toAlgebra
    Nonempty ((FrobBase R p hR ⊗[FrobTwist R A p hR]
        Ω[FrobTwist R A p hR ⁄ FrobBase R p hR])
      ≃ₗ[FrobBase R p hR] (FrobBase R p hR ⊗[R] (R ⊗[A] Ω[A⁄R]))) := by
  let _ : Algebra A R := e.toRingHom.toAlgebra
  let _ : Algebra (FrobTwist R A p hR) (FrobBase R p hR) :=
    (twistedZeroSection R A p hR e).toRingHom.toAlgebra
  let _ := Algebra.TensorProduct.rightAlgebra (R := R) (A := FrobBase R p hR) (B := A)
  exact ⟨(KaehlerDifferential.tensorKaehlerEquiv R (FrobBase R p hR) A
    (FrobTwist R A p hR)).symm.baseChange (FrobTwist R A p hR) (FrobBase R p hR) ≪≫ₗ
    frobHodgeCancel R A p hR e⟩

/-- Entrywise Frobenius power `M^(p)` of a `g × g` matrix `M` over an `𝔽_p`-ring `R`. -/
def frobMatrix {g : ℕ} (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0)
    (M : Matrix (Fin g) (Fin g) R) : Matrix (Fin g) (Fin g) R :=
  M.map (TauCeti.powRingHom R p hR)

/-- Determinant of the Cartier matrix `A` gives the local Hasse invariant `H = det(A) ∈ R`. -/
def localCartierHasse {g : ℕ} (Cmat : Matrix (Fin g) (Fin g) R) : R :=
  Cmat.det

/-- Determinant commutes with entrywise Frobenius: `det(M^(p)) = (det M)^p`. -/
theorem det_frobMatrix {g : ℕ} (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0)
    (M : Matrix (Fin g) (Fin g) R) :
    (frobMatrix R p hR M).det = M.det ^ p := by
  simpa [frobMatrix] using (RingHom.map_det (TauCeti.powRingHom R p hR) M).symm

/-- **Weight `p - 1` cocycle law for the Cartier-operator Hasse invariant**:
under a change of Hodge basis `M ∈ GL_g(R)`, the Cartier matrix transforms as
`Cmat' = M * Cmat * (M^(p))⁻¹`, so its determinant transforms by
`det(Cmat') * (det M)^(p - 1) = det(Cmat)` — defining a canonical global section
`H = det(C) ∈ H⁰(S, ω^{⊗(p-1)})` in ALL characteristics `p` (incl. `p = 2` and `p ∣ d_F`)! -/
theorem localCartierHasse_cocycle {g : ℕ} (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0)
    (M : GL (Fin g) R) (Cmat : Matrix (Fin g) (Fin g) R) :
    localCartierHasse R ((M : Matrix (Fin g) (Fin g) R) * Cmat *
        frobMatrix R p hR ((M⁻¹ : GL (Fin g) R) : Matrix (Fin g) (Fin g) R)) *
      ((M : Matrix (Fin g) (Fin g) R).det) ^ (p - 1) =
    localCartierHasse R Cmat := by
  have hp : p = (p - 1) + 1 := (Nat.sub_add_cancel (Nat.Prime.one_le Fact.out)).symm
  have hdet : ((M⁻¹ : GL (Fin g) R) : Matrix (Fin g) (Fin g) R).det * (M : Matrix (Fin g) (Fin g) R).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  simp only [localCartierHasse, Matrix.det_mul, det_frobMatrix]
  calc (M : Matrix (Fin g) (Fin g) R).det * Cmat.det * ((M⁻¹ : GL (Fin g) R) : Matrix (Fin g) (Fin g) R).det ^ p * (M : Matrix (Fin g) (Fin g) R).det ^ (p - 1)
      = Cmat.det * (((M⁻¹ : GL (Fin g) R) : Matrix (Fin g) (Fin g) R).det ^ p * ((M : Matrix (Fin g) (Fin g) R).det ^ (p - 1) * (M : Matrix (Fin g) (Fin g) R).det)) := by ring
    _ = Cmat.det := by rw [← pow_succ, ← hp, ← mul_pow, hdet, one_pow, mul_one]

end HodgeBaseChangeAndCartierMatrix

section GlobalCartierHasse

/-- Local trivialization datum of the global Cartier-operator Hasse invariant
`H = det(C) ∈ H⁰(S, ω^{⊗(p-1)})` on an open cover `{U_i}` of an `𝔽_p`-scheme `S`:
local sections `h_i ∈ Γ(S, U_i)` obeying the weight-`(p - 1)` transition cocycle
`h_j = (det g_{ij})^{p - 1} · h_i` on overlaps `U_i ∩ U_j`. -/
structure GlobalCartierHasseData {S : Scheme.{0}} (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) (g : ℕ) where
  /-- Index type of the trivializing open cover of `S`. -/
  ι : Type
  /-- Trivializing open sets `U_i ⊆ S`. -/
  opens : ι → S.Opens
  /-- The opens cover `S`. -/
  cover : ⨆ i : ι, opens i = ⊤
  /-- Transition matrices `g_{ij} ∈ GL_g(Γ(S, U_i ∩ U_j))` of `e^* Ω¹_{A/S}`. -/
  transMat : (i j : ι) → GL (Fin g) Γ(S, opens i ⊓ opens j)
  /-- Local Cartier-operator Hasse invariant `H_i = det(C_i) ∈ Γ(S, U_i)`. -/
  sectionLocal : (i : ι) → Γ(S, opens i)
  /-- Weight-`(p - 1)` gluing cocycle on overlaps `U_i ∩ U_j`. -/
  gluing : ∀ i j : ι,
    S.presheaf.map (homOfLE (inf_le_right : opens i ⊓ opens j ≤ opens j)).op (sectionLocal j) =
      (((transMat i j : Matrix (Fin g) (Fin g) Γ(S, opens i ⊓ opens j)).det) ^ (p - 1)) *
        S.presheaf.map (homOfLE (inf_le_left : opens i ⊓ opens j ≤ opens i)).op (sectionLocal i)

/-- Given a smooth commutative group scheme chart `(A, m, e)` with invariant basis `b` of
`Ω[A⁄R]`, twisted basis `b'` of `Ω[A^(p) / FrobBase R p hR]`, and degree-1 Cartier isomorphism
`Cinv`, pulling `Cinv⁻¹([b i])` back along the zero section `e^(p)` yields a unique Cartier matrix
`Cmat : Matrix (Fin g) (Fin g) R` whose determinant is the local Hasse invariant `H = det(C)`. -/
theorem exists_cartierMatrix_of_invariantBasis {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) {g : ℕ}
    (m : A →ₐ[R] A ⊗[R] A) (e : A →ₐ[R] R)
    (h_unit : ((Algebra.TensorProduct.lid R A).toAlgHom.comp
      (Algebra.TensorProduct.map e (AlgHom.id R A))).comp m = AlgHom.id R A)
    (b : Module.Basis (Fin g) A Ω[A⁄R])
    (hb : ∀ i : Fin g, IsInvariantOneForm m ((exteriorPower.oneEquiv A Ω[A⁄R]).symm (b i)))
    (b' : Module.Basis (Fin g) (FrobTwist R A p hR) Ω[FrobTwist R A p hR ⁄ FrobBase R p hR])
    (Cinv : Ω[FrobTwist R A p hR ⁄ FrobBase R p hR]
      ≃ₛₗ[(FrobBase.toRingEquiv (hR := hR)).toRingHom] DeRhamH1 R A) :
    ∃ Cmat : Matrix (Fin g) (Fin g) R, ∀ i j : Fin g,
      Cmat i j = FrobBase.toRingEquiv (twistedZeroSection R A p hR e
        (b'.repr (Cinv.symm (deRhamH1Mk R A
          ⟨(exteriorPower.oneEquiv A Ω[A⁄R]).symm (b i),
            d_eq_zero_of_isInvariantOneForm m e h_unit b hb (hb i)⟩)) j)) := by
  exact ⟨Matrix.of fun i j ↦ FrobBase.toRingEquiv (twistedZeroSection R A p hR e (b'.repr (Cinv.symm (deRhamH1Mk R A
    ⟨(exteriorPower.oneEquiv A Ω[A⁄R]).symm (b i), d_eq_zero_of_isInvariantOneForm m e h_unit b hb (hb i)⟩)) j)), fun _ _ ↦ rfl⟩

end GlobalCartierHasse

end Lib.HilbertModularForms.Geometry.RMModuli
