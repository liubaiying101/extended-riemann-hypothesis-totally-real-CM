module

public import Lib.General.Groups.RationalGL2.MatrixCoordRing
public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Quotient
import Lib.General.Groups.RationalGL2.MatrixCoordProps
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.TensorProduct.MapLinear

/-!
# Formal quotient ring `R_poly := R₀[M₂ʳ] / (b_τ : τ ∈ B₀)` and one-variable complexes

Defines `bTwist`, `bIdeal`, `rPolyRing`, `rPolyBMod`, the quotient and projection morphisms
`rPolyMk` / `rPolyProjInsert`, multiplication by `b_τ` (`rPolyMulB`), and the one-variable
short complex `rPolyInsertShortComplex : R_S(1) --(· b_τ)--> R_S → R_{insert τ S}`.

The `B`-coaction on `R_poly` is the quotient comodule-algebra structure
(`TauCeti.ComoduleAlgebra.quotient`) carried by the ring quotient itself: `𝔟` is stable under the
coaction of `R₀[M₂ʳ]|_B` because each generator `b_τ` is a semi-invariant of weight `χ(1, -1)` and
the coaction is an algebra map. The same two facts make multiplication by `b_τ` a `B`-module map
out of the twist `R_S(1)`.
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

/-- The coaction on a twist `M(j)` sends `x ⊗ c` to `ρ(x) · (c ⊗ χ(j, -j))`. -/
lemma coact_bTwist_tmul (M : BMod R) (j : ℤ) (x : M) (c : charModule R j (-j)) :
    TauCeti.Comodule.coact (R := R) (C := OB R) (M := bTwist R M j) (x ⊗ₜ[R] c) =
      TauCeti.Comodule.tensorCombine (R := R) (C := OB R)
        (TauCeti.Comodule.coact (R := R) (C := OB R) x ⊗ₜ[R]
          (c ⊗ₜ[R] (twistChar R j : OB R))) :=
  TauCeti.Comodule.tensorCoact_tmul (R := R) (C := OB R) (M := M) (N := charModule R j (-j)) x c

/-- **Multiplication by a semi-invariant.** If `b` is a semi-invariant of weight `χ` in a
comodule algebra `A` over a commutative bialgebra, then `a ⊗ c ↦ b * (c • a)` intertwines the
coaction of the twist `A ⊗ R_χ` with the coaction of `A`: both sides equal
`(b ⊗ χ) * ρ(c • a)`, because the coaction is multiplicative. -/
lemma mulLeft_rid_map_tensorCombine {H A : Type*} [CommRing H] [Bialgebra R H] [CommRing A]
    [Algebra R A] [TauCeti.ComoduleAlgebra R H A] (b : A) (χ : H)
    (hb : TauCeti.Comodule.coact (R := R) (C := H) b = b ⊗ₜ[R] χ) (a : A) (c : R) :
    TensorProduct.map ((LinearMap.mulLeft R b).comp (TensorProduct.rid R A).toLinearMap)
        LinearMap.id (TauCeti.Comodule.tensorCombine (R := R) (C := H)
          (TauCeti.Comodule.coact (R := R) (C := H) a ⊗ₜ[R] (c ⊗ₜ[R] χ))) =
      TauCeti.Comodule.coact (R := R) (C := H)
        ((LinearMap.mulLeft R b).comp (TensorProduct.rid R A).toLinearMap (a ⊗ₜ[R] c)) := by
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul, LinearMap.mulLeft_apply,
    TauCeti.ComoduleAlgebra.coact_mul, map_smul, hb]
  induction TauCeti.Comodule.coact (R := R) (C := H) a using TensorProduct.inductionOn with
  | tmul a₁ h₁ =>
    simp [TauCeti.Comodule.tensorCombine_tmul_tmul, TensorProduct.smul_tmul', mul_comm χ h₁]
  | add z₁ z₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, smul_add, mul_add, h₁, h₂]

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

/-- `b_τ` is a semi-invariant of weight `χ(1, -1)` for the `B`-coaction. -/
lemma matrixCoordBorelCoact_matB {r : ℕ} (τ : Fin r) :
    matrixCoordBorelCoact R R₀ r (matB R₀ τ) = matB R₀ τ ⊗ₜ[R] (twistChar R 1 : OB R) :=
  borelCoact_matB R R₀ τ

/-- `R₀[M₂ʳ]|_B` as a `B`-comodule algebra: its coaction `matrixCoordBorelCoact` is an algebra
map. -/
@[instance_reducible]
noncomputable def matrixCoordBorelComoduleAlgebra (r : ℕ) :
    TauCeti.ComoduleAlgebra R (OB R) (matrixCoordRing R₀ r) where
  toComodule := ((resB R).obj (matrixCoordExtObj R R₀ r)).instComodule
  coact_one := map_one (matrixCoordBorelCoact R R₀ r)
  coact_mul := map_mul (matrixCoordBorelCoact R R₀ r)

/-- `𝔟 = (b_τ : τ ∈ B₀)` is stable under the `B`-coaction: each generator `b_τ` is a
semi-invariant of weight `χ(1, -1)`, and the coaction is an algebra map. -/
lemma matrixCoordBorelCoact_mem_map_bIdeal {r : ℕ} (B₀ : Finset (Fin r))
    {p : matrixCoordRing R₀ r} (hp : p ∈ bIdeal R₀ B₀) :
    matrixCoordBorelCoact R R₀ r p ∈ (bIdeal R₀ B₀).map
      (Algebra.TensorProduct.includeLeft :
        matrixCoordRing R₀ r →ₐ[R] matrixCoordRing R₀ r ⊗[R] OB R) := by
  refine Ideal.mem_comap.mp (Ideal.span_le.mpr ?_ hp)
  rintro _ ⟨τ, hτ, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, matrixCoordBorelCoact_matB, ← mul_one (matB R₀ τ),
    ← one_mul (twistChar R 1 : OB R), ← Algebra.TensorProduct.tmul_mul_tmul]
  exact Ideal.mul_mem_right _ _
    (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨τ, hτ, rfl⟩))

/-- `R_poly` as a `B`-comodule algebra: the coaction of `R₀[M₂ʳ]|_B` descends to the quotient by
the `B`-stable ideal `𝔟`. -/
@[instance_reducible]
noncomputable def rPolyComoduleAlgebra (r : ℕ) (B₀ : Finset (Fin r)) :
    TauCeti.ComoduleAlgebra R (OB R) (rPolyRing R₀ r B₀) :=
  letI := matrixCoordBorelComoduleAlgebra R R₀ r
  TauCeti.ComoduleAlgebra.quotient (bIdeal R₀ B₀)
    fun _ hp ↦ matrixCoordBorelCoact_mem_map_bIdeal R R₀ B₀ hp

/-- Rational `B`-comodule structure on `rPolyRing R₀ r B₀`. -/
@[instance_reducible]
noncomputable def rPolyComodule (r : ℕ) (B₀ : Finset (Fin r)) :
    TauCeti.Comodule R (OB R) (rPolyRing R₀ r B₀) :=
  (rPolyComoduleAlgebra R R₀ r B₀).toComodule

/-- `R_poly = R₀[M₂ʳ] / (b_τ : τ ∈ B₀)` as a rational `B`-module over `R`. -/
noncomputable def rPolyBMod (r : ℕ) (B₀ : Finset (Fin r)) : BMod R :=
  letI := rPolyComodule R R₀ r B₀
  TauCeti.ComoduleCat.of R (OB R) (rPolyRing R₀ r B₀)

lemma rPolyBMod_coact_mk {r : ℕ} (B₀ : Finset (Fin r)) (p : matrixCoordRing R₀ r) :
    TauCeti.Comodule.coact (R := R) (C := OB R) (M := rPolyBMod R R₀ r B₀) (rPolyMk R₀ B₀ p) =
      TensorProduct.map ((rPolyMk R₀ B₀).restrictScalars R).toLinearMap LinearMap.id
        (matrixCoordBorelCoact R R₀ r p) := by
  let := matrixCoordBorelComoduleAlgebra R R₀ r
  have h := TauCeti.ComoduleAlgebra.quotient_coact_mk (R := R) (H := OB R) (bIdeal R₀ B₀)
    (fun _ hp ↦ matrixCoordBorelCoact_mem_map_bIdeal R R₀ B₀ hp) p
  rw [Algebra.TensorProduct.map_apply_eq_map] at h
  exact h

lemma rPolyMk_surjective {r : ℕ} (B₀ : Finset (Fin r)) : Function.Surjective (rPolyMk R₀ B₀) :=
  Ideal.Quotient.mkₐ_surjective R₀ _

lemma bIdeal_le_insert {r : ℕ} (B₀ : Finset (Fin r)) (τ : Fin r) :
    bIdeal R₀ B₀ ≤ bIdeal R₀ (insert τ B₀) :=
  Ideal.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert τ B₀)))

/-- `b_τ` vanishes in `R_{insert τ S}`. -/
@[simp]
lemma rPolyMk_insert_matB {r : ℕ} (B₀ : Finset (Fin r)) (τ : Fin r) :
    rPolyMk R₀ (insert τ B₀) (matB R₀ τ) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span ⟨τ, Finset.mem_coe.mpr (Finset.mem_insert_self τ B₀), rfl⟩)

/-- The image of `b_τ` in `R_poly` is a semi-invariant of weight `χ(1, -1)`. -/
lemma rPolyBMod_coact_mk_matB {r : ℕ} (B₀ : Finset (Fin r)) (τ : Fin r) :
    TauCeti.Comodule.coact (R := R) (C := OB R) (M := rPolyBMod R R₀ r B₀)
        (rPolyMk R₀ B₀ (matB R₀ τ)) =
      rPolyMk R₀ B₀ (matB R₀ τ) ⊗ₜ[R] (twistChar R 1 : OB R) := by
  rw [rPolyBMod_coact_mk, matrixCoordBorelCoact_matB, TensorProduct.map_tmul, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, AlgHom.restrictScalars_apply]

/-- The quotient map `R_S → R_{insert τ S}` of `R₀`-algebras. -/
noncomputable def rPolyProjInsertAlgHom {r : ℕ} (B₀ : Finset (Fin r)) (τ : Fin r) :
    rPolyRing R₀ r B₀ →ₐ[R₀] rPolyRing R₀ r (insert τ B₀) :=
  Ideal.Quotient.factorₐ R₀ (bIdeal_le_insert R₀ B₀ τ)

@[simp]
lemma rPolyProjInsertAlgHom_mk {r : ℕ} (B₀ : Finset (Fin r)) (τ : Fin r)
    (p : matrixCoordRing R₀ r) :
    rPolyProjInsertAlgHom R₀ B₀ τ (rPolyMk R₀ B₀ p) = rPolyMk R₀ (insert τ B₀) p :=
  Ideal.Quotient.factorₐ_apply_mk R₀ (bIdeal_le_insert R₀ B₀ τ) p

lemma rPolyProjInsertAlgHom_comp_mk {r : ℕ} (B₀ : Finset (Fin r)) (τ : Fin r) :
    ((rPolyProjInsertAlgHom R₀ B₀ τ).restrictScalars R).toLinearMap ∘ₗ
        ((rPolyMk R₀ B₀).restrictScalars R).toLinearMap =
      ((rPolyMk R₀ (insert τ B₀)).restrictScalars R).toLinearMap :=
  LinearMap.ext (rPolyProjInsertAlgHom_mk R₀ B₀ τ)

/-- The quotient map `R_S → R_{insert τ S}` commutes with the `B`-coactions, since both are
induced by the coaction of `R₀[M₂ʳ]`. -/
lemma rPolyProjInsertAlgHom_map_coact {r : ℕ} (B₀ : Finset (Fin r)) (τ : Fin r)
    (x : rPolyRing R₀ r B₀) :
    TensorProduct.map ((rPolyProjInsertAlgHom R₀ B₀ τ).restrictScalars R).toLinearMap LinearMap.id
        (TauCeti.Comodule.coact (R := R) (C := OB R) (M := rPolyBMod R R₀ r B₀) x) =
      TauCeti.Comodule.coact (R := R) (C := OB R) (M := rPolyBMod R R₀ r (insert τ B₀))
        (rPolyProjInsertAlgHom R₀ B₀ τ x) := by
  obtain ⟨p, rfl⟩ := rPolyMk_surjective R₀ B₀ x
  rw [rPolyBMod_coact_mk, rPolyProjInsertAlgHom_mk, rPolyBMod_coact_mk, ← LinearMap.comp_apply,
    ← TensorProduct.map_comp, LinearMap.comp_id, rPolyProjInsertAlgHom_comp_mk]

/-- Projection `R_S ⟶ R_{insert τ S}` as a `B`-module morphism. -/
noncomputable def rPolyProjInsert {r : ℕ} (B₀ : Finset (Fin r)) (τ : Fin r) :
    rPolyBMod R R₀ r B₀ ⟶ rPolyBMod R R₀ r (insert τ B₀) where
  toLinearMap := ((rPolyProjInsertAlgHom R₀ B₀ τ).restrictScalars R).toLinearMap
  map_coact := LinearMap.ext (rPolyProjInsertAlgHom_map_coact R R₀ B₀ τ)

@[simp]
lemma rPolyProjInsert_mk {r : ℕ} (B₀ : Finset (Fin r)) (τ : Fin r) (p : matrixCoordRing R₀ r) :
    rPolyProjInsert R R₀ B₀ τ (rPolyMk R₀ B₀ p) = rPolyMk R₀ (insert τ B₀) p :=
  rPolyProjInsertAlgHom_mk R₀ B₀ τ p

/-- Multiplication by `b_τ` as an `R`-linear map `R_S(1) → R_S`, `x ⊗ c ↦ b_τ * (c • x)`. -/
noncomputable def rPolyMulBLinear {r : ℕ} (B₀ : Finset (Fin r)) (τ : Fin r) :
    bTwist R (rPolyBMod R R₀ r B₀) 1 →ₗ[R] rPolyBMod R R₀ r B₀ :=
  (LinearMap.mulLeft R (rPolyMk R₀ B₀ (matB R₀ τ))).comp
    (TensorProduct.rid R (rPolyRing R₀ r B₀)).toLinearMap

/-- Multiplication by `b_τ` commutes with the `B`-coactions: `b_τ` is a semi-invariant of weight
`χ(1, -1)`, which is exactly the twist on the source. -/
lemma rPolyMulBLinear_map_coact {r : ℕ} (B₀ : Finset (Fin r)) (τ : Fin r)
    (x : rPolyBMod R R₀ r B₀) (c : charModule R 1 (-1)) :
    TensorProduct.map (rPolyMulBLinear R R₀ B₀ τ) LinearMap.id
        (TauCeti.Comodule.coact (R := R) (C := OB R) (M := bTwist R (rPolyBMod R R₀ r B₀) 1)
          (x ⊗ₜ[R] c)) =
      TauCeti.Comodule.coact (R := R) (C := OB R) (M := rPolyBMod R R₀ r B₀)
        (rPolyMulBLinear R R₀ B₀ τ (x ⊗ₜ[R] c)) := by
  let := rPolyComoduleAlgebra R R₀ r B₀
  rw [coact_bTwist_tmul]
  exact mulLeft_rid_map_tensorCombine R (rPolyMk R₀ B₀ (matB R₀ τ)) (twistChar R 1 : OB R)
    (rPolyBMod_coact_mk_matB R R₀ B₀ τ) x c

/-- Multiplication by `b_τ` as a `B`-module morphism `R_S(1) ⟶ R_S`. -/
noncomputable def rPolyMulB {r : ℕ} (B₀ : Finset (Fin r)) (τ : Fin r) :
    bTwist R (rPolyBMod R R₀ r B₀) 1 ⟶ rPolyBMod R R₀ r B₀ where
  toLinearMap := rPolyMulBLinear R R₀ B₀ τ
  map_coact := TensorProduct.ext' (rPolyMulBLinear_map_coact R R₀ B₀ τ)

lemma rPolyMulB_tmul {r : ℕ} (B₀ : Finset (Fin r)) (τ : Fin r) (x : rPolyRing R₀ r B₀) (c : R) :
    rPolyMulB R R₀ B₀ τ (x ⊗ₜ[R] c) = rPolyMk R₀ B₀ (matB R₀ τ) * c • x :=
  rfl

@[simp]
lemma rPolyMulB_mk_tmul {r : ℕ} (B₀ : Finset (Fin r)) (τ : Fin r) (p : matrixCoordRing R₀ r)
    (c : R) :
    rPolyMulB R R₀ B₀ τ (rPolyMk R₀ B₀ p ⊗ₜ[R] c) = rPolyMk R₀ B₀ (c • (matB R₀ τ * p)) := by
  rw [rPolyMulB_tmul, AlgHom.map_smul_of_tower, map_mul, Algebra.mul_smul_comm]

/-- `b_τ * x` dies in `R_{insert τ S}`, where `b_τ = 0`. -/
lemma rPolyProjInsert_rPolyMulB_mk_tmul {r : ℕ} (B₀ : Finset (Fin r)) (τ : Fin r)
    (p : matrixCoordRing R₀ r) (c : R) :
    rPolyProjInsert R R₀ B₀ τ (rPolyMulB R R₀ B₀ τ (rPolyMk R₀ B₀ p ⊗ₜ[R] c)) =
      (0 : rPolyRing R₀ r (insert τ B₀)) := by
  rw [rPolyMulB_mk_tmul, rPolyProjInsert_mk, AlgHom.map_smul_of_tower, map_mul,
    rPolyMk_insert_matB, zero_mul, smul_zero]

lemma rPolyMulB_comp_projInsert {r : ℕ} (B₀ : Finset (Fin r)) (τ : Fin r) :
    rPolyMulB R R₀ B₀ τ ≫ rPolyProjInsert R R₀ B₀ τ = 0 := by
  refine TauCeti.Comodule.Hom.toLinearMap_injective (TensorProduct.ext' fun u c ↦ ?_)
  obtain ⟨p, rfl⟩ := rPolyMk_surjective R₀ B₀ u
  exact rPolyProjInsert_rPolyMulB_mk_tmul R R₀ B₀ τ p c

/-- The one-variable short complex `R_S(1) --(· b_τ)--> R_S → R_{insert τ S}` in `BMod R`. -/
noncomputable def rPolyInsertShortComplex {r : ℕ} (B₀ : Finset (Fin r)) (τ : Fin r) :
    ShortComplex (BMod R) :=
  ShortComplex.mk (rPolyMulB R R₀ B₀ τ) (rPolyProjInsert R R₀ B₀ τ)
    (rPolyMulB_comp_projInsert R R₀ B₀ τ)

end BorelTwistAndRPoly

end RationalGL2
