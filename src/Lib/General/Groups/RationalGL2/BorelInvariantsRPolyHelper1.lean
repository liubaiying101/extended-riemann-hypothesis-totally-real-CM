module

public import Lib.General.Groups.RationalGL2.BorelCupSurjection
public import Lib.General.Groups.RationalGL2.DonkinFFT
public import Lib.General.Groups.RationalGL2.KoszulBorelAcyclicity
public import Lib.General.Groups.RationalGL2.MatrixDetQuotient
public import Lib.General.Groups.RationalGL2.RPolyDef
public import Mathlib.RingTheory.Adjoin.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
import Lib.General.Groups.RationalGL2.BorelFiniteGenBase
import Lib.General.Groups.RationalGL2.MatrixCoordProps
import Mathlib.Tactic.Lemma

/-!
# Helper part 1 for `BorelInvariantsRPoly`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace BorelInvariantsRPolyHelper

universe u

section

variable (R₀ : Type u) [CommRing R₀]

/-- `A₀ ⊆ R_poly`: the image of `H⁰(GL₂, R₁) = traceDetSubalgebra R₀ r` in `R_poly` (`BS2` L705). -/
noncomputable def rPolySubalgebraA0 {r : ℕ} (B₀ : Finset (Fin r)) :
    Subalgebra R₀ (rPolyRing R₀ r B₀) :=
  (traceDetSubalgebra R₀ r).map (rPolyMk R₀ B₀)

/-- `A := A₀[d_τ : τ ∈ B₀] ⊆ R_poly` (`BS2` L705). -/
noncomputable def rPolySubalgebraA {r : ℕ} (B₀ : Finset (Fin r)) :
    Subalgebra R₀ (rPolyRing R₀ r B₀) :=
  Algebra.adjoin R₀
    ((rPolySubalgebraA0 R₀ B₀ : Set (rPolyRing R₀ r B₀)) ∪
      ((B₀ : Set (Fin r)).image fun τ ↦ rPolyMk R₀ B₀ (matD R₀ τ)))

/-- `R₀`-algebra embedding `R₀[M₂^{r₁}] → R₀[M₂^{r₂}]` induced by an injection `e : Fin r₁ ↪ Fin r₂`. -/
noncomputable def matrixCoordEmbAlgHom {r₁ r₂ : ℕ} (e : Fin r₁ ↪ Fin r₂) :
    matrixCoordRing R₀ r₁ →ₐ[R₀] matrixCoordRing R₀ r₂ :=
  MvPolynomial.aeval fun ⟨i, a, b⟩ ↦ MvPolynomial.X (e i, a, b)

/-- `GL₂`-module morphism `R₀[M₂^{r₁}] ⟶ R₀[M₂^{r₂}]` induced by `e : Fin r₁ ↪ Fin r₂`. -/
noncomputable def matrixCoordEmbHom (R : Type u) [CommRing R] [Algebra R R₀]
    {r₁ r₂ : ℕ} (e : Fin r₁ ↪ Fin r₂) :
    matrixCoordExtObj R R₀ r₁ ⟶ matrixCoordExtObj R R₀ r₂ :=
  let φ : matrixCoordRing R₀ r₁ →ₐ[R] matrixCoordRing R₀ r₂ :=
    (matrixCoordEmbAlgHom R₀ e).restrictScalars R
  { toLinearMap := φ.toLinearMap
    map_coact := by
      let L : matrixCoordRing R₀ r₁ →+* matrixCoordRing R₀ r₂ ⊗[R] OGL2 R :=
        (Algebra.TensorProduct.map φ (AlgHom.id R (OGL2 R))).toRingHom.comp
          (matrixCoordCoactAlgHom R R₀ r₁).toRingHom
      let N : matrixCoordRing R₀ r₁ →+* matrixCoordRing R₀ r₂ ⊗[R] OGL2 R :=
        (matrixCoordCoactAlgHom R R₀ r₂).toRingHom.comp φ.toRingHom
      suffices hLN : L = N from
        LinearMap.ext fun x ↦ congrArg (fun ψ : matrixCoordRing R₀ r₁ →+* _ ↦ ψ x) hLN
      refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun ⟨i, a, b⟩ ↦ ?_)
      · simp [L, N, φ, matrixCoordEmbAlgHom]
      · simp [L, N, φ, matrixCoordEmbAlgHom] }

/-- `B`-module morphism `R_poly(r₁, S₁) ⟶ R_poly(r₂, S₁.map e)` induced by `e : Fin r₁ ↪ Fin r₂`. -/
noncomputable def rPolyEmb (R : Type u) [CommRing R] [Algebra R R₀]
    {r₁ r₂ : ℕ} (e : Fin r₁ ↪ Fin r₂) (S₁ : Finset (Fin r₁)) :
    rPolyBMod R R₀ r₁ S₁ ⟶ rPolyBMod R R₀ r₂ (S₁.map e) :=
  let φAlg : rPolyRing R₀ r₁ S₁ →ₐ[R₀] rPolyRing R₀ r₂ (S₁.map e) :=
    Ideal.Quotient.liftₐ (bIdeal R₀ S₁) ((rPolyMk R₀ (S₁.map e)).comp (matrixCoordEmbAlgHom R₀ e))
      (fun x hx ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr (by
        refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
          (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
          (fun g y _ hy ↦ by
            change matrixCoordEmbAlgHom R₀ e (g * y) ∈ _
            rw [map_mul]; exact Ideal.mul_mem_left _ _ hy) hx
        rcases hy with ⟨τ, hτ, rfl⟩
        exact Ideal.subset_span ⟨e τ, Finset.mem_map_of_mem e hτ,
          by show MvPolynomial.X (e τ, 0, 1) = matrixCoordEmbAlgHom R₀ e (MvPolynomial.X (τ, 0, 1)); simp [matrixCoordEmbAlgHom]⟩))
  { toLinearMap := (φAlg.restrictScalars R).toLinearMap
    map_coact := LinearMap.ext fun x ↦ by
      induction x using Submodule.Quotient.induction_on with
      | _ p =>
        change (TensorProduct.map (φAlg.restrictScalars R).toLinearMap LinearMap.id)
            (TauCeti.Comodule.coact (R := R) (C := OB R) (M := rPolyBMod R R₀ r₁ S₁)
              (rPolyMk R₀ S₁ p)) =
          TauCeti.Comodule.coact (R := R) (C := OB R) (M := rPolyBMod R R₀ r₂ (S₁.map e))
            (rPolyMk R₀ (S₁.map e) (matrixCoordEmbAlgHom R₀ e p))
        rw [rPolyBMod_coact_mk, rPolyBMod_coact_mk, ← LinearMap.comp_apply,
          ← TensorProduct.map_comp, LinearMap.comp_id]
        have hemb : matrixCoordBorelCoact R R₀ r₂ (matrixCoordEmbAlgHom R₀ e p) =
            (TensorProduct.map ((matrixCoordEmbAlgHom R₀ e).restrictScalars R).toLinearMap
              LinearMap.id) (matrixCoordBorelCoact R R₀ r₁ p) :=
          ((resB R).map (matrixCoordEmbHom R₀ R e)).map_coact_apply p |>.symm
        rw [hemb, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
        rfl }

/-- Multiplication by a `GL₂`-invariant `a ∈ H⁰(GL₂, R₁)` as a `B`-module endomorphism of
`rPolyBMod R R₀ r B₀`. -/
noncomputable def rPolyMulInv (R : Type u) [CommRing R] [Algebra R R₀]
    {r : ℕ} (B₀ : Finset (Fin r)) (a : gl2Fixed R (matrixCoordExtObj R R₀ r)) :
    rPolyBMod R R₀ r B₀ ⟶ rPolyBMod R R₀ r B₀ :=
  let a' : matrixCoordRing R₀ r := a.1
  let mulLin : rPolyRing R₀ r B₀ →ₗ[R] rPolyRing R₀ r B₀ :=
    LinearMap.mulLeft R (rPolyMk R₀ B₀ a')
  { toLinearMap := mulLin
    map_coact := LinearMap.ext fun x ↦ by
      induction x using Submodule.Quotient.induction_on with
      | _ p =>
        have ha : matrixCoordCoactAlgHom R R₀ r a' = a' ⊗ₜ[R] (1 : OGL2 R) :=
          (TauCeti.Comodule.mem_fixedSubcomodule (M := matrixCoordExtObj R R₀ r)).mp a.2
        have haB : matrixCoordBorelCoact R R₀ r a' = a' ⊗ₜ[R] (1 : OB R) := by
          change (Algebra.TensorProduct.map (AlgHom.id R _) (gl2ToB R).hom.toAlgHom)
            (matrixCoordCoactAlgHom R R₀ r a') = _
          rw [ha]; simp
        change (TensorProduct.map mulLin LinearMap.id)
            (TauCeti.Comodule.coact (R := R) (C := OB R) (M := rPolyBMod R R₀ r B₀)
              (rPolyMk R₀ B₀ p)) =
          TauCeti.Comodule.coact (R := R) (C := OB R) (M := rPolyBMod R R₀ r B₀)
            (rPolyMk R₀ B₀ (a' * p))
        rw [rPolyBMod_coact_mk, rPolyBMod_coact_mk, map_mul, haB]
        generalize matrixCoordBorelCoact R R₀ r p = z
        induction z using TensorProduct.inductionOn with
        | add u v hu hv => rw [map_add, map_add, mul_add, map_add, hu, hv]
        | tmul q b =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          change (rPolyMk R₀ B₀ a' * rPolyMk R₀ B₀ q) ⊗ₜ[R] b =
            rPolyMk R₀ B₀ (a' * q) ⊗ₜ[R] b
          rw [map_mul] }

end

noncomputable def rPolyMkBHom (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r : ℕ} (B₀ : Finset (Fin r)) :
    (resB R).obj (matrixCoordExtObj R R₀ r) ⟶ rPolyBMod R R₀ r B₀ :=
  let φ : matrixCoordRing R₀ r →ₐ[R] rPolyRing R₀ r B₀ := (rPolyMk R₀ B₀).restrictScalars R
  { toLinearMap := φ.toLinearMap
    map_coact := LinearMap.ext fun p ↦ by
      change (TensorProduct.map φ.toLinearMap LinearMap.id)
          (matrixCoordBorelCoact R R₀ r p) =
        TauCeti.Comodule.coact (R := R) (C := OB R) (M := rPolyBMod R R₀ r B₀)
          (rPolyMk R₀ B₀ p)
      exact (rPolyBMod_coact_mk R R₀ B₀ p).symm }

lemma rPolyMk_mul_mem_borelFixed (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r : ℕ} (B₀ : Finset (Fin r)) {x y : rPolyRing R₀ r B₀}
    (hx : (x : rPolyBMod R R₀ r B₀) ∈ borelFixed R (rPolyBMod R R₀ r B₀))
    (hy : (y : rPolyBMod R R₀ r B₀) ∈ borelFixed R (rPolyBMod R R₀ r B₀)) :
    ((x * y : rPolyRing R₀ r B₀) : rPolyBMod R R₀ r B₀) ∈ borelFixed R (rPolyBMod R R₀ r B₀) := by
  have hx' := (TauCeti.Comodule.mem_fixedSubcomodule (M := rPolyBMod R R₀ r B₀)).mp hx
  have hy' := (TauCeti.Comodule.mem_fixedSubcomodule (M := rPolyBMod R R₀ r B₀)).mp hy
  refine (TauCeti.Comodule.mem_fixedSubcomodule (M := rPolyBMod R R₀ r B₀)).mpr ?_
  induction x using Submodule.Quotient.induction_on with | _ p =>
  induction y using Submodule.Quotient.induction_on with | _ q =>
  let ψ := Algebra.TensorProduct.map ((rPolyMk R₀ B₀).restrictScalars R) (AlgHom.id R (OB R))
  have h1 : ψ (matrixCoordBorelCoact R R₀ r p) = rPolyMk R₀ B₀ p ⊗ₜ[R] (1 : OB R) := by
    change TensorProduct.map ((rPolyMk R₀ B₀).restrictScalars R).toLinearMap LinearMap.id
        (matrixCoordBorelCoact R R₀ r p) = _
    rw [← rPolyBMod_coact_mk]; exact hx'
  have h2 : ψ (matrixCoordBorelCoact R R₀ r q) = rPolyMk R₀ B₀ q ⊗ₜ[R] (1 : OB R) := by
    change TensorProduct.map ((rPolyMk R₀ B₀).restrictScalars R).toLinearMap LinearMap.id
        (matrixCoordBorelCoact R R₀ r q) = _
    rw [← rPolyBMod_coact_mk]; exact hy'
  change TauCeti.Comodule.coact (R := R) (C := OB R) (M := rPolyBMod R R₀ r B₀)
      (rPolyMk R₀ B₀ (p * q)) = rPolyMk R₀ B₀ (p * q) ⊗ₜ[R] (1 : OB R)
  rw [rPolyBMod_coact_mk]
  change ψ (matrixCoordBorelCoact R R₀ r (p * q)) = _
  rw [map_mul, map_mul, h1, h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← map_mul]

lemma rPolyBMod_coact_algebraMap (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r : ℕ} (B₀ : Finset (Fin r)) (c : R₀) :
    ((algebraMap R₀ (rPolyRing R₀ r B₀) c : rPolyRing R₀ r B₀) : rPolyBMod R R₀ r B₀) ∈
      borelFixed R (rPolyBMod R R₀ r B₀) := by
  refine (TauCeti.Comodule.mem_fixedSubcomodule (M := rPolyBMod R R₀ r B₀)).mpr ?_
  change TauCeti.Comodule.coact (R := R) (C := OB R) (M := rPolyBMod R R₀ r B₀)
      (rPolyMk R₀ B₀ (MvPolynomial.C c)) = _
  rw [rPolyBMod_coact_mk]
  have hc : matrixCoordBorelCoact R R₀ r (MvPolynomial.C c) =
      MvPolynomial.C c ⊗ₜ[R] (1 : OB R) := by
    change (Algebra.TensorProduct.map (AlgHom.id R _) (gl2ToB R).hom.toAlgHom)
      (matrixCoordCoactAlgHom R R₀ r (MvPolynomial.C c)) = _
    simp
  rw [hc, TensorProduct.map_tmul, LinearMap.id_apply]; rfl

lemma mem_borelFixed_rPoly_adjoin (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r : ℕ} (B₀ : Finset (Fin r)) {S : Set (rPolyRing R₀ r B₀)}
    (hS : ∀ x ∈ S, (x : rPolyBMod R R₀ r B₀) ∈ borelFixed R (rPolyBMod R R₀ r B₀))
    {f : rPolyRing R₀ r B₀} (hf : f ∈ Algebra.adjoin R₀ S) :
    (f : rPolyBMod R R₀ r B₀) ∈ borelFixed R (rPolyBMod R R₀ r B₀) := by
  refine Algebra.adjoin_induction (fun x hx ↦ hS x hx)
    (fun c ↦ rPolyBMod_coact_algebraMap R R₀ B₀ c)
    (fun x y _ _ hx hy ↦ Submodule.add_mem _ hx hy)
    (fun x y _ _ hx hy ↦ rPolyMk_mul_mem_borelFixed R R₀ B₀ hx hy) hf

lemma rPolyMk_mem_borelFixed_of_gl2Fixed (R : Type u) [CommRing R] (R₀ : Type u)
    [CommRing R₀] [Algebra R R₀] {r : ℕ} (B₀ : Finset (Fin r)) {p : matrixCoordRing R₀ r}
    (hp : (p : matrixCoordExtObj R R₀ r) ∈ gl2Fixed R (matrixCoordExtObj R R₀ r)) :
    (rPolyMk R₀ B₀ p : rPolyBMod R R₀ r B₀) ∈ borelFixed R (rPolyBMod R R₀ r B₀) := by
  have hp' : matrixCoordCoactAlgHom R R₀ r p = p ⊗ₜ[R] (1 : OGL2 R) :=
    (TauCeti.Comodule.mem_fixedSubcomodule (M := matrixCoordExtObj R R₀ r)).mp hp
  refine (TauCeti.Comodule.mem_fixedSubcomodule (M := rPolyBMod R R₀ r B₀)).mpr ?_
  rw [rPolyBMod_coact_mk]
  have hB : matrixCoordBorelCoact R R₀ r p = p ⊗ₜ[R] (1 : OB R) := by
    change (Algebra.TensorProduct.map (AlgHom.id R _) (gl2ToB R).hom.toAlgHom)
      (matrixCoordCoactAlgHom R R₀ r p) = _
    rw [hp']; simp
  rw [hB, TensorProduct.map_tmul, LinearMap.id_apply]; rfl

lemma rPolyMk_matAD_mem_borelFixed (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r : ℕ} {B₀ : Finset (Fin r)} {τ : Fin r} (hτ : τ ∈ B₀) :
    (rPolyMk R₀ B₀ (matA R₀ τ) : rPolyBMod R R₀ r B₀) ∈ borelFixed R (rPolyBMod R R₀ r B₀) ∧
      (rPolyMk R₀ B₀ (matD R₀ τ) : rPolyBMod R R₀ r B₀) ∈ borelFixed R (rPolyBMod R R₀ r B₀) := by
  have h0 : rPolyMk R₀ B₀ (matB R₀ τ) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨τ, hτ, rfl⟩)
  have hmk : ∀ (x : matrixCoordRing R₀ r) (u : OB R),
      TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (matrixCoordExtObj R R₀ r)) x =
        (x : (resB R).obj (matrixCoordExtObj R R₀ r)) ⊗ₜ[R] (1 : OB R) +
          (matB R₀ τ : (resB R).obj (matrixCoordExtObj R R₀ r)) ⊗ₜ[R] u →
      (rPolyMk R₀ B₀ x : rPolyBMod R R₀ r B₀) ∈ borelFixed R (rPolyBMod R R₀ r B₀) := by
    intro x u hu
    refine (TauCeti.Comodule.mem_fixedSubcomodule (M := rPolyBMod R R₀ r B₀)).mpr ?_
    have hm : TensorProduct.map ((rPolyMk R₀ B₀).restrictScalars R).toLinearMap LinearMap.id
          (TauCeti.Comodule.coact (R := R) (C := OB R)
            (M := (resB R).obj (matrixCoordExtObj R R₀ r)) x) =
        TauCeti.Comodule.coact (R := R) (C := OB R) (M := rPolyBMod R R₀ r B₀)
          (rPolyMk R₀ B₀ x) :=
      (rPolyMkBHom R R₀ B₀).map_coact_apply x
    rw [hu, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply] at hm
    change rPolyMk R₀ B₀ x ⊗ₜ[R] (1 : OB R) + rPolyMk R₀ B₀ (matB R₀ τ) ⊗ₜ[R] u = _ at hm
    rw [h0, TensorProduct.zero_tmul, add_zero] at hm
    exact hm.symm
  obtain ⟨uA, huA⟩ := borelCoact_matA R R₀ τ
  obtain ⟨uD, huD⟩ := borelCoact_matD R R₀ τ
  exact ⟨hmk (matA R₀ τ) uA huA, hmk (matD R₀ τ) uD huD⟩

lemma rPolyBMod_coactT_mul (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r : ℕ} (B₀ : Finset (Fin r)) {a₁ b₁ a₂ b₂ : ℤ} {x y : rPolyRing R₀ r B₀}
    (hx : (x : rPolyBMod R R₀ r B₀) ∈ borelWeightSpace R (rPolyBMod R R₀ r B₀) a₁ b₁)
    (hy : (y : rPolyBMod R R₀ r B₀) ∈ borelWeightSpace R (rPolyBMod R R₀ r B₀) a₂ b₂) :
    ((x * y : rPolyRing R₀ r B₀) : rPolyBMod R R₀ r B₀) ∈
      borelWeightSpace R (rPolyBMod R R₀ r B₀) (a₁ + a₂) (b₁ + b₂) := by
  have hx' := (mem_tWeightSpace R (bResT R (rPolyBMod R R₀ r B₀))).mp
    ((mem_borelWeightSpace R (rPolyBMod R R₀ r B₀)).mp hx)
  have hy' := (mem_tWeightSpace R (bResT R (rPolyBMod R R₀ r B₀))).mp
    ((mem_borelWeightSpace R (rPolyBMod R R₀ r B₀)).mp hy)
  refine (mem_borelWeightSpace R (rPolyBMod R R₀ r B₀)).mpr
    ((mem_tWeightSpace R (bResT R (rPolyBMod R R₀ r B₀))).mpr ?_)
  induction x using Submodule.Quotient.induction_on with | _ p =>
  induction y using Submodule.Quotient.induction_on with | _ q =>
  let ψ : matrixCoordRing R₀ r ⊗[R] OB R →ₐ[R] rPolyRing R₀ r B₀ ⊗[R] OT R :=
    Algebra.TensorProduct.map ((rPolyMk R₀ B₀).restrictScalars R) (bToT R).hom.toAlgHom
  have hψ : ∀ z : matrixCoordRing R₀ r,
      ψ (matrixCoordBorelCoact R R₀ r z) =
        TauCeti.Comodule.coact (R := R) (C := OT R) (M := (resT R).obj (rPolyBMod R R₀ r B₀))
          (rPolyMk R₀ B₀ z) := fun z ↦ by
    change (Algebra.TensorProduct.map ((rPolyMk R₀ B₀).restrictScalars R)
        (bToT R).hom.toAlgHom) (matrixCoordBorelCoact R R₀ r z) =
      (bToT R).hom.toLinearMap.lTensor (rPolyBMod R R₀ r B₀)
        (TauCeti.Comodule.coact (R := R) (C := OB R) (M := rPolyBMod R R₀ r B₀)
          (rPolyMk R₀ B₀ z))
    rw [rPolyBMod_coact_mk]
    generalize matrixCoordBorelCoact R R₀ r z = w
    induction w using TensorProduct.inductionOn with
    | add _ _ ha hb => erw [map_add, map_add, map_add, ha, hb]; rfl
    | tmul u v => rfl
  have hp1 : ψ (matrixCoordBorelCoact R R₀ r p) =
      rPolyMk R₀ B₀ p ⊗ₜ[R] MonoidAlgebra.single (torusWeight a₁ b₁) (1 : R) :=
    (hψ p).trans hx'
  have hq1 : ψ (matrixCoordBorelCoact R R₀ r q) =
      rPolyMk R₀ B₀ q ⊗ₜ[R] MonoidAlgebra.single (torusWeight a₂ b₂) (1 : R) :=
    (hψ q).trans hy'
  change TauCeti.Comodule.coact (R := R) (C := OT R) (M := (resT R).obj (rPolyBMod R R₀ r B₀))
      (rPolyMk R₀ B₀ (p * q)) = _
  rw [← hψ (p * q)]
  change ψ (matrixCoordBorelCoact R R₀ r (p * q)) = _
  rw [map_mul, map_mul, hp1, hq1, Algebra.TensorProduct.tmul_mul_tmul,
    MonoidAlgebra.single_mul_single, one_mul, ← torusWeight_add]
  rfl

lemma rPolyBMod_mem_weight0_of_fixed (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r : ℕ} (B₀ : Finset (Fin r)) {x : rPolyRing R₀ r B₀}
    (hx : (x : rPolyBMod R R₀ r B₀) ∈ borelFixed R (rPolyBMod R R₀ r B₀)) :
    (x : rPolyBMod R R₀ r B₀) ∈ borelWeightSpace R (rPolyBMod R R₀ r B₀) 0 0 := by
  have hx' := (TauCeti.Comodule.mem_fixedSubcomodule (M := rPolyBMod R R₀ r B₀)).mp hx
  refine (mem_borelWeightSpace R (rPolyBMod R R₀ r B₀)).mpr
    ((mem_tWeightSpace R (bResT R (rPolyBMod R R₀ r B₀))).mpr ?_)
  erw [TauCeti.Comodule.corestrictCoact_apply]
  change (bToT R).hom.toLinearMap.lTensor (rPolyBMod R R₀ r B₀)
      (TauCeti.Comodule.coact (R := R) (C := OB R) (M := rPolyBMod R R₀ r B₀) x) = _
  erw [hx', LinearMap.lTensor_tmul]
  rw [torusWeight_zero, ← MonoidAlgebra.one_def]
  change x ⊗ₜ[R] ((bToT R).hom (1 : OB R)) = x ⊗ₜ[R] (1 : OT R)
  rw [map_one]

lemma rPolyMk_matC_mem_weight (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r : ℕ} (B₀ : Finset (Fin r)) (τ : Fin r) :
    (rPolyMk R₀ B₀ (matC R₀ τ) : rPolyBMod R R₀ r B₀) ∈
      borelWeightSpace R (rPolyBMod R R₀ r B₀) (-1) 1 := by
  have hc := (mem_tWeightSpace R (bResT R ((resB R).obj (matrixCoordExtObj R R₀ r)))).mp
    ((mem_borelWeightSpace R ((resB R).obj (matrixCoordExtObj R R₀ r))).mp
      (matC_mem_borelWeightSpace R R₀ τ))
  refine (mem_borelWeightSpace R (rPolyBMod R R₀ r B₀)).mpr
    ((mem_tWeightSpace R (bResT R (rPolyBMod R R₀ r B₀))).mpr ?_)
  have hm := ((resT R).map (rPolyMkBHom R R₀ B₀)).map_coact_apply (matC R₀ τ)
  exact hm.symm.trans ((congrArg (TensorProduct.map ((resT R).map (rPolyMkBHom R R₀ B₀)).toLinearMap
    LinearMap.id) hc).trans (TensorProduct.map_tmul _ _ _ _))

end BorelInvariantsRPolyHelper

end RationalGL2
