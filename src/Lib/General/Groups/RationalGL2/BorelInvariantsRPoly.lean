module

public import Lib.General.Groups.RationalGL2.BorelCupSurjection
public import Lib.General.Groups.RationalGL2.DonkinFFT
public import Lib.General.Groups.RationalGL2.KoszulBorelAcyclicity
public import Lib.General.Groups.RationalGL2.MatrixDetQuotient
public import Lib.General.Groups.RationalGL2.RPolyDef
public import Mathlib.RingTheory.Adjoin.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
import Lib.General.Groups.RationalGL2.BorelInvariantsRPolyHelper2
import Lib.General.Groups.RationalGL2.BorelInvariantsRPolyHelper5
import Lib.General.Groups.RationalGL2.BorelInvariantsRPolyHelper6

/-!
# BS2 Proposition 7.10: `H⁰(B, R_poly) = A`

Defines `A₀ := rPolyMk(traceDetSubalgebra R₀ r)` and `A := A₀[d_τ : τ ∈ B₀] ⊆ R_poly`, and proves
**BS2 Proposition 7.10** (`borelInvariants_rPoly_eq`) via one-variable-at-a-time induction on `B₀`
using `BorelCupSurjection` (BS2 Corollary 7.9(1)), `KoszulBorelAcyclicity` (BS2 Corollary 7.9(2)),
and `DonkinFFT` (Donkin 1992 matrix invariant theory over `ℤ`).
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

section SubalgebrasAndMaps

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
          by simp [matrixCoordEmbAlgHom, matB]⟩))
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
          simp [matrixCoordBorelCoact, ha]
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

end SubalgebrasAndMaps

section Proposition710

variable (R₀ : Type) [CommRing R₀] [Module.Free ℤ R₀]

/-- When all `b_τ` are killed (`B₀ = Finset.univ`), `H⁰(B, R'_1 / 𝔟') = R₀[a_τ, d_τ]` (`BS2` L711). -/
theorem borelInvariants_rPoly_univ_eq (m₀ : ℕ) (f : rPolyRing R₀ m₀ Finset.univ) :
    (f : rPolyBMod ℤ R₀ m₀ Finset.univ) ∈ borelFixed ℤ (rPolyBMod ℤ R₀ m₀ Finset.univ) ↔
      f ∈ Algebra.adjoin R₀
        (Set.range (fun τ : Fin m₀ ↦ rPolyMk R₀ Finset.univ (matA R₀ τ)) ∪
          Set.range (fun τ : Fin m₀ ↦ rPolyMk R₀ Finset.univ (matD R₀ τ))) := by
  let _ := ‹Module.Free ℤ R₀›
  exact BorelInvariantsRPolyHelper.borelInvariants_rPoly_univ_eq R₀ m₀ f

/-- Inductive cup-product surjectivity along `e : Fin r₁ ↪ Fin r₂` and any `S₁ : Finset (Fin r₁)`:
`Hʲ(B, R_poly(r₂, S₁.map e)(j))` is generated as an additive group by images of
`Hʲ(B, R_poly(r₁, S₁)(j))` under `rPolyEmb R₀ ℤ e S₁ ≫ rPolyMulInv R₀ ℤ (S₁.map e) a`. -/
theorem borelCup_rPoly_surjective {r₁ r₂ : ℕ} (e : Fin r₁ ↪ Fin r₂) (S₁ : Finset (Fin r₁))
    (j : ℕ) (y : borelCohomology ℤ (bTwist ℤ (rPolyBMod ℤ R₀ r₂ (S₁.map e)) (j : ℤ)) j) :
    y ∈ AddSubgroup.closure
      { z | ∃ (c : borelCohomology ℤ (bTwist ℤ (rPolyBMod ℤ R₀ r₁ S₁) (j : ℤ)) j)
              (a : gl2Fixed ℤ (matrixCoordExtObj ℤ R₀ r₂)),
          z = ((borelCohomologyFunctor ℤ j).map
            (bTwistMap ℤ (rPolyEmb R₀ ℤ e S₁ ≫ rPolyMulInv R₀ ℤ (S₁.map e) a) (j : ℤ))).hom c } := by
  exact BorelInvariantsRPolyHelper.borelCup_rPoly_surjective R₀ e S₁ j y

/-- **BS2 Proposition 7.10** (`BS2` L707–713): `H⁰(B, R_poly) = A = A₀[d_τ : τ ∈ B₀]`. -/
theorem borelInvariants_rPoly_eq (r : ℕ) (B₀ : Finset (Fin r)) (f : rPolyRing R₀ r B₀) :
    (f : rPolyBMod ℤ R₀ r B₀) ∈ borelFixed ℤ (rPolyBMod ℤ R₀ r B₀) ↔
      f ∈ rPolySubalgebraA R₀ B₀ := by
  exact BorelInvariantsRPolyHelper.borelInvariants_rPoly_eq R₀ r B₀ f

end Proposition710

end RationalGL2
