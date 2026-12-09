module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ForgetLeftRing
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
import TauCeti.RingTheory.Etale.IndEtale

/-!
# Étale Locus of `Y₁(M')_O` over the `j`-Cusp Chart `O[t_j, t_j⁻¹, (1 + 1728 t_j)⁻¹]`

Proves:
1. `algebra_etale_of_comp_etale_faithfullyFlat`: faithfully flat étale descent for `Etale`.
2. `etale_yOneFiveLoc_over_cuspBaseJLoc`: `yOneFiveRing O` localized at `j(j - 1728)` is
   étale over `cuspBaseJLoc O = O[t_j, t_j⁻¹, (1 + 1728 t_j)⁻¹]`.
3. `etale_yOneBaseLoc_over_cuspBaseJLoc`: `yOneBaseRing O M'` localized at `j(j - 1728)` is
   étale over `cuspBaseJLoc O`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Polynomial WeierstrassCurve
  TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section EtaleDescent

@[ext]
private structure SqZero (B M : Type) where
  fst : B
  snd : M

private instance sqZeroZero {B M : Type} [Zero B] [Zero M] : Zero (SqZero B M) := ⟨⟨0, 0⟩⟩
private instance sqZeroOne {B M : Type} [One B] [Zero M] : One (SqZero B M) := ⟨⟨1, 0⟩⟩
private instance sqZeroAdd {B M : Type} [Add B] [Add M] : Add (SqZero B M) :=
  ⟨fun x y ↦ ⟨x.1 + y.1, x.2 + y.2⟩⟩
private instance sqZeroNeg {B M : Type} [Neg B] [Neg M] : Neg (SqZero B M) :=
  ⟨fun x ↦ ⟨-x.1, -x.2⟩⟩
private instance sqZeroSub {B M : Type} [Sub B] [Sub M] : Sub (SqZero B M) :=
  ⟨fun x y ↦ ⟨x.1 - y.1, x.2 - y.2⟩⟩
private instance sqZeroMul {B M : Type} [Mul B] [Add M] [SMul B M] : Mul (SqZero B M) :=
  ⟨fun x y ↦ ⟨x.1 * y.1, x.1 • y.2 + y.1 • x.2⟩⟩
private instance sqZeroNSMul {B M : Type} [SMul ℕ B] [SMul ℕ M] : SMul ℕ (SqZero B M) :=
  ⟨fun n x ↦ ⟨n • x.1, n • x.2⟩⟩
private instance sqZeroZSMul {B M : Type} [SMul ℤ B] [SMul ℤ M] : SMul ℤ (SqZero B M) :=
  ⟨fun z x ↦ ⟨z • x.1, z • x.2⟩⟩

@[instance_reducible]
private def sqZeroRing {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] :
    CommRing (SqZero B M) where
  add_assoc x y z := SqZero.ext (add_assoc x.1 y.1 z.1) (add_assoc x.2 y.2 z.2)
  zero_add x := SqZero.ext (zero_add x.1) (zero_add x.2)
  add_zero x := SqZero.ext (add_zero x.1) (add_zero x.2)
  add_comm x y := SqZero.ext (add_comm x.1 y.1) (add_comm x.2 y.2)
  left_distrib x y z := SqZero.ext (left_distrib x.1 y.1 z.1) (by
    change x.1 • (y.2 + z.2) + (y.1 + z.1) • x.2 =
      (x.1 • y.2 + y.1 • x.2) + (x.1 • z.2 + z.1 • x.2)
    rw [smul_add, add_smul]; abel)
  right_distrib x y z := SqZero.ext (right_distrib x.1 y.1 z.1) (by
    change (x.1 + y.1) • z.2 + z.1 • (x.2 + y.2) =
      (x.1 • z.2 + z.1 • x.2) + (y.1 • z.2 + z.1 • y.2)
    rw [add_smul, smul_add]; abel)
  zero_mul x := SqZero.ext (zero_mul x.1) (by
    change (0 : B) • x.2 + x.1 • (0 : M) = 0; simp)
  mul_zero x := SqZero.ext (mul_zero x.1) (by
    change x.1 • (0 : M) + (0 : B) • x.2 = 0; simp)
  mul_assoc x y z := SqZero.ext (mul_assoc x.1 y.1 z.1) (by
    change (x.1 * y.1) • z.2 + z.1 • (x.1 • y.2 + y.1 • x.2) =
      x.1 • (y.1 • z.2 + z.1 • y.2) + (y.1 * z.1) • x.2
    simp only [smul_add, mul_smul]
    rw [← mul_smul z.1 x.1 y.2, mul_comm z.1 x.1, mul_smul x.1 z.1 y.2,
      ← mul_smul z.1 y.1 x.2, mul_comm z.1 y.1, mul_smul y.1 z.1 x.2]
    abel)
  one_mul x := SqZero.ext (one_mul x.1) (by
    change (1 : B) • x.2 + x.1 • (0 : M) = x.2; simp)
  mul_one x := SqZero.ext (mul_one x.1) (by
    change x.1 • (0 : M) + (1 : B) • x.2 = x.2; simp)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := SqZero.ext (neg_add_cancel x.1) (neg_add_cancel x.2)
  sub_eq_add_neg x y := SqZero.ext (sub_eq_add_neg x.1 y.1) (sub_eq_add_neg x.2 y.2)
  mul_comm x y := SqZero.ext (mul_comm x.1 y.1) (add_comm _ _)

private lemma formallyUnramified_of_comp_etale_faithfullyFlat {R A B : Type}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] [Algebra.Etale R B] [Algebra.Etale A B]
    [Module.FaithfullyFlat A B] :
    Algebra.FormallyUnramified R A := by
  let M := B ⊗[A] KaehlerDifferential R A
  let _ : CommRing (SqZero B M) := sqZeroRing
  let f₀ : A →+* SqZero B M :=
    { toFun := fun a ↦ ⟨algebraMap A B a, 1 ⊗ₜ[A] KaehlerDifferential.D R A a⟩
      map_one' := SqZero.ext (map_one _) (by
        change (1 : B) ⊗ₜ[A] KaehlerDifferential.D R A 1 = 0
        rw [Derivation.map_one_eq_zero, TensorProduct.tmul_zero])
      map_mul' := fun a₁ a₂ ↦ by
        ext
        · exact map_mul _ a₁ a₂
        · change 1 ⊗ₜ[A] KaehlerDifferential.D R A (a₁ * a₂) =
            algebraMap A B a₁ • (1 ⊗ₜ[A] KaehlerDifferential.D R A a₂) +
              algebraMap A B a₂ • (1 ⊗ₜ[A] KaehlerDifferential.D R A a₁)
          rw [Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul,
            TensorProduct.tmul_smul, algebraMap_smul B a₁, algebraMap_smul B a₂]
      map_zero' := SqZero.ext (map_zero _) (by
        change (1 : B) ⊗ₜ[A] KaehlerDifferential.D R A 0 = 0
        rw [Derivation.map_zero, TensorProduct.tmul_zero])
      map_add' := fun a₁ a₂ ↦ by
        ext
        · exact map_add _ a₁ a₂
        · change (1 : B) ⊗ₜ[A] KaehlerDifferential.D R A (a₁ + a₂) =
            (1 : B) ⊗ₜ[A] KaehlerDifferential.D R A a₁ +
              (1 : B) ⊗ₜ[A] KaehlerDifferential.D R A a₂
          rw [Derivation.map_add, TensorProduct.tmul_add] }
  let _ : Algebra A (SqZero B M) := f₀.toAlgebra
  let _ : Algebra R (SqZero B M) := (f₀.comp (algebraMap R A)).toAlgebra
  have _ : IsScalarTower R A (SqZero B M) := .of_algebraMap_eq fun _ ↦ rfl
  let fstRing : SqZero B M →+* B :=
    { toFun := SqZero.fst
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let I : Ideal (SqZero B M) := RingHom.ker fstRing
  have hI : I ^ 2 = ⊥ := by
    rw [eq_bot_iff, pow_two, Ideal.mul_le]
    intro x hx y hy
    rw [Ideal.mem_bot]
    ext
    · change x.1 * y.1 = 0
      rw [show x.1 = 0 from RingHom.mem_ker.mp hx, zero_mul]
    · change x.1 • y.2 + y.1 • x.2 = 0
      rw [show x.1 = 0 from RingHom.mem_ker.mp hx, show y.1 = 0 from RingHom.mem_ker.mp hy,
        zero_smul, zero_smul, add_zero]
  let inlRing : B →+* SqZero B M :=
    { toFun := fun b ↦ ⟨b, 0⟩
      map_one' := rfl
      map_mul' := fun x y ↦ SqZero.ext rfl (by change x • (0 : M) + y • (0 : M) = 0; simp)
      map_zero' := rfl
      map_add' := fun x y ↦ SqZero.ext rfl (add_zero _).symm }
  let g : B →ₐ[A] SqZero B M ⧸ I :=
    { toRingHom := (Ideal.Quotient.mk I).comp inlRing
      commutes' := fun a ↦ by
        change Ideal.Quotient.mk I ⟨algebraMap A B a, 0⟩ = Ideal.Quotient.mk I (f₀ a)
        rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub]
        change (⟨algebraMap A B a, 0⟩ - f₀ a : SqZero B M).1 = 0
        change algebraMap A B a - algebraMap A B a = 0; ring }
  obtain ⟨g', hg'⟩ := Algebra.FormallySmooth.comp_surjective A B I hI g
  have hfst : ∀ b : B, (g' b).1 = b := fun b ↦ by
    have hq := congrArg (fun φ : B →ₐ[A] SqZero B M ⧸ I ↦ φ b) hg'
    change Ideal.Quotient.mk I (g' b) = Ideal.Quotient.mk I ⟨b, 0⟩ at hq
    have hk : g' b - ⟨b, 0⟩ ∈ I := Ideal.Quotient.eq.mp hq
    rw [RingHom.mem_ker] at hk
    exact sub_eq_zero.mp hk
  let δ : Derivation R B M :=
    { toFun := fun b ↦ (g' b).2
      map_add' := fun b₁ b₂ ↦ congrArg SqZero.snd (g'.map_add b₁ b₂)
      map_smul' := fun r b ↦ by
        have hcomp_eq : g' (algebraMap R B r) = ⟨algebraMap R B r, 0⟩ := by
          rw [IsScalarTower.algebraMap_apply R A B r, g'.commutes]
          apply SqZero.ext
          · rfl
          · change (1 : B) ⊗ₜ[A] KaehlerDifferential.D R A (algebraMap R A r) = 0
            rw [Derivation.map_algebraMap, TensorProduct.tmul_zero]
        have hm := congrArg SqZero.snd (g'.map_mul (algebraMap R B r) b)
        change (g' (algebraMap R B r * b)).2 =
          (g' (algebraMap R B r)).1 • (g' b).2 + (g' b).1 • (g' (algebraMap R B r)).2 at hm
        rw [hcomp_eq] at hm
        simpa [Algebra.smul_def] using hm
      map_one_eq_zero' := congrArg SqZero.snd g'.map_one
      leibniz' := fun b₁ b₂ ↦ by
        have hm := congrArg SqZero.snd (g'.map_mul b₁ b₂)
        change (g' (b₁ * b₂)).2 = (g' b₁).1 • (g' b₂).2 + (g' b₂).1 • (g' b₁).2 at hm
        rwa [hfst, hfst] at hm }
  have hδ0 : δ = 0 := by
    let _ : Algebra.FormallyUnramified R B := inferInstance
    have : Subsingleton (Derivation R B M) :=
      (KaehlerDifferential.linearMapEquivDerivation R B).toEquiv.symm.injective.subsingleton
    exact Subsingleton.elim δ 0
  have htm_zero : ∀ a : A, (1 : B) ⊗ₜ[A] KaehlerDifferential.D R A a = 0 := fun a ↦ by
    have ha := congrArg SqZero.snd (g'.commutes a)
    change (g' (algebraMap A B a)).2 = 1 ⊗ₜ[A] KaehlerDifferential.D R A a at ha
    have hδa : δ (algebraMap A B a) = 0 := by rw [hδ0]; rfl
    exact ha.symm.trans hδa
  have hM_sub : Subsingleton M := by
    refine ⟨fun x y ↦ ?_⟩
    suffices ∀ z : M, z = 0 from (this x).trans (this y).symm
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul b ω =>
      have hω : ω ∈ (⊤ : Submodule A (KaehlerDifferential R A)) := trivial
      rw [← KaehlerDifferential.span_range_derivation] at hω
      suffices h1 : (1 : B) ⊗ₜ[A] ω = 0 by
        rw [show b ⊗ₜ[A] ω = b • ((1 : B) ⊗ₜ[A] ω) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
          h1, smul_zero]
      refine Submodule.span_induction (mem := ?_) (zero := by simp)
        (add := fun u v _ _ hu hv ↦ by rw [TensorProduct.tmul_add, hu, hv, add_zero])
        (smul := fun a u _ hu ↦ by rw [TensorProduct.tmul_smul, hu, smul_zero]) hω
      rintro _ ⟨a, rfl⟩
      exact htm_zero a
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨Module.FaithfullyFlat.lTensor_reflects_triviality A B (KaehlerDifferential R A)⟩

lemma algebra_etale_of_comp_etale_faithfullyFlat {R A B : Type}
    [CommRing R] [IsNoetherianRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.FiniteType R A] [Algebra.Etale R B] [Algebra.Etale A B]
    [Module.FaithfullyFlat A B]
    (hsurj : Surjective (Spec.map (CommRingCat.ofHom (algebraMap A B)))) :
    Algebra.Etale R A := by
  have hunram : Algebra.FormallyUnramified R A :=
    formallyUnramified_of_comp_etale_faithfullyFlat (R := R) (A := A) (B := B)
  have _ : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hsm_spec : Smooth (Spec.algebraMap R A) := by
    let u : Spec (.of B) ⟶ Spec (.of A) := Spec.algebraMap A B
    let f : Spec (.of A) ⟶ Spec (.of R) := Spec.algebraMap R A
    have _ : Surjective u := hsurj
    have _ : Etale u := HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
    have _ : Flat u := inferInstance
    have _ : LocallyOfFinitePresentation f :=
      HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr inferInstance)
    have hcomp_eq : u ≫ f = Spec.algebraMap R B := by
      change Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R A)) =
        Spec.map (CommRingCat.ofHom (algebraMap R B))
      rw [← Spec.map_comp]
      congr 2; apply CommRingCat.hom_ext; ext r
      exact (IsScalarTower.algebraMap_apply R A B r).symm
    have _ : Smooth (u ≫ f) := by
      rw [hcomp_eq]
      exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)
    exact Smooth.of_comp_surjective u f
  have hsm : Algebra.Smooth R A :=
    RingHom.smooth_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hsm_spec)
  exact Algebra.Etale.iff_formallyUnramified_and_smooth.mpr ⟨hunram, hsm⟩

end EtaleDescent

section CuspBaseJ

/-- Base `j`-cusp ring `O[t_j, (1 + 1728 * t_j)⁻¹]` where `t_j = (j - 1728)⁻¹`. -/
abbrev cuspBaseJ (O : Type) [CommRing O] : Type :=
  Localization.Away (1 + 1728 * X : Polynomial O)

def cuspParamJ (O : Type) [CommRing O] : cuspBaseJ O :=
  algebraMap (Polynomial O) (cuspBaseJ O) X

/-- Overlap localization `O[t_j, t_j⁻¹, (1 + 1728 * t_j)⁻¹]`. -/
abbrev cuspBaseJLoc (O : Type) [CommRing O] : Type :=
  Localization.Away (cuspParamJ O)

/-- Monic degree-12 polynomial on `Y₁(5)` over `cuspBaseJLoc O`:
`c₆(s)² + t_j⁻¹ * yOneFivePoly(s)`. -/
def fiveJEtalePoly (R : Type) [CommRing R] (tj_inv : R) : Polynomial R :=
  c6FivePoly R ^ 2 + C tj_inv * yOneFivePoly R

lemma c6FivePoly_mul_deriv_sub (R : Type) [CommRing R] (tj_inv : R) :
    c6FivePoly R * Polynomial.derivative (fiveJEtalePoly R tj_inv) -
      2 * Polynomial.derivative (c6FivePoly R) * (fiveJEtalePoly R tj_inv) =
      C (5 * tj_inv) * X ^ 4 * c4FivePoly R ^ 2 := by
  have hc4_d : c6FivePoly R * Polynomial.derivative (yOneFivePoly R) -
      2 * Polynomial.derivative (c6FivePoly R) * yOneFivePoly R =
      5 * X ^ 4 * c4FivePoly R ^ 2 := by
    simp only [c6FivePoly, yOneFivePoly, c4FivePoly,
      Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_neg,
      Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_ofNat, Polynomial.derivative_one, Nat.cast_ofNat, map_ofNat]
    ring
  dsimp only [fiveJEtalePoly]
  rw [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_C_mul]
  simp only [Nat.cast_ofNat, map_ofNat, Nat.add_one_sub_one, pow_one]
  have h1 : c6FivePoly R * (2 * c6FivePoly R * Polynomial.derivative (c6FivePoly R) +
        C tj_inv * Polynomial.derivative (yOneFivePoly R)) -
      2 * Polynomial.derivative (c6FivePoly R) * (c6FivePoly R ^ 2 + C tj_inv * yOneFivePoly R) =
      C tj_inv * (c6FivePoly R * Polynomial.derivative (yOneFivePoly R) -
        2 * Polynomial.derivative (c6FivePoly R) * yOneFivePoly R) := by ring
  rw [h1, hc4_d, map_mul, map_ofNat]
  ring

end CuspBaseJ

end Lib.HilbertModularForms.Geometry.Classical.X1
