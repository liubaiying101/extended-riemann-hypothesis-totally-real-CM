module

public import Lib.General.Groups.RationalGL2.MatrixCoordRing
public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive
public import TauCeti.Algebra.Coalgebra.Subcomodule.Quotient
import Lib.General.Groups.RationalGL2.MatrixCoordProps
import Mathlib.Tactic.Lemma

/-!
# Formal quotient ring `R_poly := R₀[M₂ʳ] / (b_τ : τ ∈ B₀)` and one-variable complexes

Defines `bTwist`, `bIdeal`, `rPolyRing`, `rPolyBMod`, the quotient and projection morphisms
`rPolyMk` / `rPolyProjInsert`, multiplication by `b_τ` (`rPolyMulB`), and the one-variable
short complex `rPolyInsertShortComplex : R_S(1) --(· b_τ)--> R_S → R_{insert τ S}`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

section BorelTwistAndRPoly

variable (R : Type u) [CommRing R]

/-- The `B`-module twist `M(j) := M ⊗ R_{χ(j, -j)}` for an arbitrary `B`-module `M`. -/
noncomputable def bTwist (M : BMod R) (j : ℤ) : BMod R :=
  tensorB R M (charModule R j (-j))

/-- Functoriality of `M ↦ M(j)` on `B`-module morphisms. -/
noncomputable def bTwistMap {M N : BMod R} (f : M ⟶ N) (j : ℤ) :
    bTwist R M j ⟶ bTwist R N j :=
  letI := (bTwist R M j).instComodule
  letI := (bTwist R N j).instComodule
  TauCeti.Comodule.Hom.tensorMap f (𝟙 (charModule R j (-j)))

variable (R₀ : Type u) [CommRing R₀]

/-- The ideal `𝔟 := (b_τ : τ ∈ B₀) ⊆ R₀[M₂ʳ]`. -/
noncomputable def bIdeal {r : ℕ} (B₀ : Finset (Fin r)) : Ideal (matrixCoordRing R₀ r) :=
  Ideal.span ((B₀ : Set (Fin r)).image (matB R₀))

/-- The formal quotient polynomial ring `R_poly := R₀[M₂ʳ] / (b_τ : τ ∈ B₀)` (`BS2` L586). -/
abbrev rPolyRing (r : ℕ) (B₀ : Finset (Fin r)) : Type u :=
  matrixCoordRing R₀ r ⧸ bIdeal R₀ B₀

/-- The quotient `R₀`-algebra map `R₀[M₂ʳ] →ₐ[R₀] R_poly`. -/
noncomputable def rPolyMk {r : ℕ} (B₀ : Finset (Fin r)) :
    matrixCoordRing R₀ r →ₐ[R₀] rPolyRing R₀ r B₀ :=
  Ideal.Quotient.mkₐ R₀ (bIdeal R₀ B₀)

variable [Algebra R R₀]

/-- Algebraic `B`-coaction `R₀[M₂ʳ] →ₐ[R] R₀[M₂ʳ] ⊗[R] O(B)`. -/
noncomputable def matrixCoordBorelCoact (r : ℕ) :
    matrixCoordRing R₀ r →ₐ[R] matrixCoordRing R₀ r ⊗[R] OB R :=
  (Algebra.TensorProduct.map (AlgHom.id R _) (gl2ToB R).hom.toAlgHom).comp
    (matrixCoordCoactAlgHom R R₀ r)

/-- `𝔟 = (b_τ : τ ∈ B₀)` is a `B`-subcomodule of `R₀[M₂ʳ]|_B`. -/
noncomputable def bIdealSubcomodule {r : ℕ} (B₀ : Finset (Fin r)) :
    TauCeti.Subcomodule R (OB R) ((resB R).obj (matrixCoordExtObj R R₀ r)) where
  carrier := (bIdeal R₀ B₀).restrictScalars R
  coact_mem' := by
    intro f hf
    let f' : matrixCoordRing R₀ r := f
    change matrixCoordBorelCoact R R₀ r f' ∈ LinearMap.range
      (((bIdeal R₀ B₀).restrictScalars R).subtype.rTensor (OB R))
    have hf' : f' ∈ bIdeal R₀ B₀ := hf
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun g x _ hx ↦ ?_) hf'
    · rcases hx with ⟨τ, hτ, rfl⟩
      have hB : matrixCoordBorelCoact R R₀ r (matB R₀ τ) =
          matB R₀ τ ⊗ₜ[R] (twistChar R 1 : OB R) := borelCoact_matB R R₀ τ
      rw [hB]
      exact ⟨⟨matB R₀ τ, Ideal.subset_span ⟨τ, hτ, rfl⟩⟩ ⊗ₜ[R] (twistChar R 1 : OB R), rfl⟩
    · obtain ⟨t, ht⟩ := hx
      change matrixCoordBorelCoact R R₀ r (g * x) ∈ _
      rw [map_mul, ← ht]; clear ht
      generalize matrixCoordBorelCoact R R₀ r g = z
      induction z using TensorProduct.inductionOn with
      | add _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
      | tmul g₁ b₁ =>
        induction t using TensorProduct.inductionOn with
        | add _ _ ha hb => rw [map_add, mul_add]; exact Submodule.add_mem _ ha hb
        | tmul x₁ b₂ =>
          exact ⟨⟨g₁ * x₁.1, Ideal.mul_mem_left _ g₁ x₁.2⟩ ⊗ₜ[R] (b₁ * b₂),
            by simp [Algebra.TensorProduct.tmul_mul_tmul]⟩

/-- Canonical `R`-linear equivalence between the `R`-module quotient and ring quotient `rPolyRing`. -/
noncomputable def rPolyQuotEquiv {r : ℕ} (B₀ : Finset (Fin r)) :
    (((resB R).obj (matrixCoordExtObj R R₀ r) : Type u) ⧸
        (bIdealSubcomodule R R₀ B₀).toSubmodule) ≃ₗ[R]
      rPolyRing R₀ r B₀ :=
  let fwd := (bIdealSubcomodule R R₀ B₀).toSubmodule.liftQ
    ((rPolyMk R₀ B₀).restrictScalars R).toLinearMap (fun _ hx ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr hx)
  { toFun := fwd
    map_add' := fwd.map_add
    map_smul' := fwd.map_smul
    invFun := Quotient.lift (fun p : matrixCoordRing R₀ r ↦ (Submodule.Quotient.mk p : _))
      (fun _ _ hab ↦ (Submodule.Quotient.eq _).mpr ((Submodule.quotientRel_def _).mp hab))
    left_inv := fun y ↦ by induction y using Submodule.Quotient.induction_on with | _ p => rfl
    right_inv := fun y ↦ by induction y using Submodule.Quotient.induction_on with | _ p => rfl }

/-- Rational `B`-comodule structure on `rPolyRing R₀ r B₀`. -/
@[instance_reducible]
noncomputable def rPolyComodule (r : ℕ) (B₀ : Finset (Fin r)) :
    TauCeti.Comodule R (OB R) (rPolyRing R₀ r B₀) :=
  letI := (bIdealSubcomodule R R₀ B₀).instComoduleQuotient
  TauCeti.Comodule.Transport (R := R) (C := OB R) (rPolyQuotEquiv R R₀ B₀)

/-- `R_poly = R₀[M₂ʳ] / (b_τ : τ ∈ B₀)` as a rational `B`-module over `R`. -/
noncomputable def rPolyBMod (r : ℕ) (B₀ : Finset (Fin r)) : BMod R :=
  letI := rPolyComodule R R₀ r B₀
  TauCeti.ComoduleCat.of R (OB R) (rPolyRing R₀ r B₀)

lemma rPolyBMod_coact_mk {r : ℕ} (B₀ : Finset (Fin r)) (p : matrixCoordRing R₀ r) :
    TauCeti.Comodule.coact (R := R) (C := OB R) (M := rPolyBMod R R₀ r B₀) (rPolyMk R₀ B₀ p) =
      TensorProduct.map ((rPolyMk R₀ B₀).restrictScalars R).toLinearMap LinearMap.id
        (matrixCoordBorelCoact R R₀ r p) := by
  let _ := (bIdealSubcomodule R R₀ B₀).instComoduleQuotient
  erw [TauCeti.Comodule.transport_coact_apply (R := R) (C := OB R) (rPolyQuotEquiv R R₀ B₀)
    (rPolyMk R₀ B₀ p)]
  have hsymm : (rPolyQuotEquiv R R₀ B₀).symm (rPolyMk R₀ B₀ p) = Submodule.Quotient.mk p := rfl
  rw [hsymm]
  erw [(bIdealSubcomodule R R₀ B₀).quotientCoact_mk p]
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]; rfl

/-- Projection `R_S ⟶ R_{insert τ S}` as a `B`-module morphism. -/
noncomputable def rPolyProjInsert {r : ℕ} (B₀ : Finset (Fin r)) (τ : Fin r) :
    rPolyBMod R R₀ r B₀ ⟶ rPolyBMod R R₀ r (insert τ B₀) :=
  let hle : bIdeal R₀ B₀ ≤ bIdeal R₀ (insert τ B₀) :=
    Ideal.span_mono (Set.image_mono (Finset.subset_insert τ B₀))
  let φ : rPolyRing R₀ r B₀ →ₐ[R] rPolyRing R₀ r (insert τ B₀) :=
    (Ideal.Quotient.liftₐ (bIdeal R₀ B₀) (rPolyMk R₀ (insert τ B₀))
      (fun _ hx ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr (hle hx))).restrictScalars R
  { toLinearMap := φ.toLinearMap
    map_coact := LinearMap.ext fun x ↦ by
      induction x using Submodule.Quotient.induction_on with | _ p =>
        change (TensorProduct.map φ.toLinearMap LinearMap.id)
            (TauCeti.Comodule.coact (R := R) (C := OB R) (M := rPolyBMod R R₀ r B₀)
              (rPolyMk R₀ B₀ p)) =
          TauCeti.Comodule.coact (R := R) (C := OB R) (M := rPolyBMod R R₀ r (insert τ B₀))
            (rPolyMk R₀ (insert τ B₀) p)
        rw [rPolyBMod_coact_mk, rPolyBMod_coact_mk, ← LinearMap.comp_apply,
          ← TensorProduct.map_comp, LinearMap.comp_id]; rfl }

/-- Multiplication by `b_τ` as a `B`-module morphism `R_S(1) ⟶ R_S`. -/
noncomputable def rPolyMulB {r : ℕ} (B₀ : Finset (Fin r)) (τ : Fin r) :
    bTwist R (rPolyBMod R R₀ r B₀) 1 ⟶ rPolyBMod R R₀ r B₀ :=
  let fLin : bTwist R (rPolyBMod R R₀ r B₀) 1 →ₗ[R] rPolyBMod R R₀ r B₀ :=
    (LinearMap.mulLeft R (rPolyMk R₀ B₀ (matB R₀ τ))).comp
      (TensorProduct.rid R (rPolyRing R₀ r B₀)).toLinearMap
  { toLinearMap := fLin
    map_coact := TensorProduct.ext' fun x c ↦ by
      induction x using Submodule.Quotient.induction_on with | _ p =>
        have hB : matrixCoordBorelCoact R R₀ r (matB R₀ τ) = matB R₀ τ ⊗ₜ[R] (twistChar R 1 : OB R) := borelCoact_matB R R₀ τ
        let c₀ : R := c
        have hL : TauCeti.Comodule.coact (R := R) (C := OB R) (M := bTwist R (rPolyBMod R R₀ r B₀) 1) (rPolyMk R₀ B₀ p ⊗ₜ[R] c) =
          TauCeti.Comodule.tensorCombine (R := R) (C := OB R)
            ((TensorProduct.map ((rPolyMk R₀ B₀).restrictScalars R).toLinearMap LinearMap.id (matrixCoordBorelCoact R R₀ r p)) ⊗ₜ[R] (c ⊗ₜ[R] (weightChar R 1 (-1) : OB R))) := by
          have htc := TauCeti.Comodule.tensorCoact_tmul (R := R) (C := OB R) (M := rPolyBMod R R₀ r B₀) (N := charModule R 1 (-1)) (rPolyMk R₀ B₀ p) c
          rw [rPolyBMod_coact_mk] at htc; exact htc.trans (by erw [TauCeti.Comodule.groupLike_coact_apply]; rfl)
        have hR : fLin (rPolyMk R₀ B₀ p ⊗ₜ[R] c) = rPolyMk R₀ B₀ (c₀ • (matB R₀ τ * p)) := by
          change rPolyMk R₀ B₀ (matB R₀ τ) * (c₀ • rPolyMk R₀ B₀ p) = _
          rw [Algebra.mul_smul_comm, ← map_mul]; exact (map_smul ((rPolyMk R₀ B₀).restrictScalars R) c₀ _).symm
        change (TensorProduct.map fLin LinearMap.id) (TauCeti.Comodule.coact (R := R) (C := OB R) (M := bTwist R (rPolyBMod R R₀ r B₀) 1) (rPolyMk R₀ B₀ p ⊗ₜ[R] c)) =
          TauCeti.Comodule.coact (R := R) (C := OB R) (M := rPolyBMod R R₀ r B₀) (fLin (rPolyMk R₀ B₀ p ⊗ₜ[R] c))
        rw [hL, hR, rPolyBMod_coact_mk, map_smul, map_mul, hB, map_smul]
        generalize matrixCoordBorelCoact R R₀ r p = z
        induction z using TensorProduct.inductionOn with
        | add _ _ ha hb => rw [map_add, TensorProduct.add_tmul, map_add]; erw [map_add, ha, hb]; rw [mul_add, map_add, smul_add]; rfl
        | tmul p₁ g₁ =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, TauCeti.Comodule.tensorCombine_tmul_tmul, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul']
          change (rPolyMk R₀ B₀ (matB R₀ τ) * (c₀ • rPolyMk R₀ B₀ p₁)) ⊗ₜ[R] (g₁ * (twistChar R 1 : OB R)) = (c₀ • (rPolyMk R₀ B₀ (matB R₀ τ) * rPolyMk R₀ B₀ p₁)) ⊗ₜ[R] ((twistChar R 1 : OB R) * g₁)
          rw [Algebra.mul_smul_comm, mul_comm g₁] }

lemma rPolyMulB_comp_projInsert {r : ℕ} (B₀ : Finset (Fin r)) (τ : Fin r) :
    rPolyMulB R R₀ B₀ τ ≫ rPolyProjInsert R R₀ B₀ τ = 0 := by
  refine TauCeti.Comodule.Hom.ext fun x ↦ ?_
  change (rPolyMulB R R₀ B₀ τ ≫ rPolyProjInsert R R₀ B₀ τ) x = 0
  induction x using TensorProduct.inductionOn with
  | add _ _ ha hb => erw [map_add, ha, hb, add_zero]
  | tmul u c =>
    induction u using Submodule.Quotient.induction_on with | _ p =>
      let c₀ : R := c
      have h1 : rPolyMulB R R₀ B₀ τ (rPolyMk R₀ B₀ p ⊗ₜ[R] c) = rPolyMk R₀ B₀ (c₀ • (matB R₀ τ * p)) := by
        change rPolyMk R₀ B₀ (matB R₀ τ) * (c₀ • rPolyMk R₀ B₀ p) = _
        rw [Algebra.mul_smul_comm, ← map_mul]; exact (map_smul ((rPolyMk R₀ B₀).restrictScalars R) c₀ _).symm
      change rPolyProjInsert R R₀ B₀ τ (rPolyMulB R R₀ B₀ τ (rPolyMk R₀ B₀ p ⊗ₜ[R] c)) = 0
      rw [h1]
      change ((rPolyMk R₀ (insert τ B₀)).restrictScalars R) (c₀ • (matB R₀ τ * p)) = 0
      rw [map_smul, map_mul]
      have h0 : rPolyMk R₀ (insert τ B₀) (matB R₀ τ) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨τ, Finset.mem_insert_self τ B₀, rfl⟩)
      change c₀ • (rPolyMk R₀ (insert τ B₀) (matB R₀ τ) * rPolyMk R₀ (insert τ B₀) p) = 0
      rw [h0, zero_mul, smul_zero]

/-- The one-variable short complex `R_S(1) --(· b_τ)--> R_S → R_{insert τ S}` in `BMod R`. -/
noncomputable def rPolyInsertShortComplex {r : ℕ} (B₀ : Finset (Fin r)) (τ : Fin r) :
    ShortComplex (BMod R) :=
  ShortComplex.mk (rPolyMulB R R₀ B₀ τ) (rPolyProjInsert R R₀ B₀ τ)
    (rPolyMulB_comp_projInsert R R₀ B₀ τ)

end BorelTwistAndRPoly

end RationalGL2
