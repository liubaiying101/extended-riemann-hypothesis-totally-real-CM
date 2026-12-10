module

public import Lib.General.Groups.RationalGL2.BorelSchemeBridge
import Mathlib.Tactic.Lemma

/-!
# Matrix coordinate ring `R₀[M₂ʳ]` as a rational `GL₂`-module

Defines `matrixCoordRing R₀ r := MvPolynomial (Fin r × Fin 2 × Fin 2) R₀`, equips it with the
algebraic conjugation `GL₂`-coaction `ρᵢ ↦ Xᵀ ρᵢ (Xᵀ)⁻¹` (trivial on `R₀`), packages the
homogeneous degree-`d` subcomodule `matrixCoordDegSubcomodule` / `matrixCoordDegObj`, and
provides diamond-free invariants abbreviations `gl2Fixed` and `borelFixed`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

section Definitions

/-- `GL₂`-invariant submodule `V^{GL₂} ⊆ V` (polymorphic in `R` to avoid `ℤ`-module diamonds). -/
noncomputable abbrev gl2Fixed (R : Type u) [CommRing R] (V : GL2Mod R) : TauCeti.Subcomodule R (OGL2 R) V :=
  TauCeti.Comodule.fixedSubcomodule R (OGL2 R) V

/-- `B`-invariant submodule `M^B ⊆ M` (polymorphic in `R` to avoid `ℤ`-module diamonds). -/
noncomputable abbrev borelFixed (R : Type u) [CommRing R] (M : BMod R) : TauCeti.Subcomodule R (OB R) M :=
  TauCeti.Comodule.fixedSubcomodule R (OB R) M

/-- The polynomial coordinate ring `R₀[M₂ʳ] = R₀[aᵢ, bᵢ, cᵢ, dᵢ]_{i < r}`. -/
abbrev matrixCoordRing (R₀ : Type u) [CommRing R₀] (r : ℕ) : Type u :=
  MvPolynomial (Fin r × Fin 2 × Fin 2) R₀

variable (R₀ : Type u) [CommRing R₀]

/-- The `i`-th generic `2 × 2` matrix `ρᵢ = [[aᵢ, bᵢ], [cᵢ, dᵢ]]` over `matrixCoordRing R₀ r`. -/
noncomputable def coordMat {r : ℕ} (i : Fin r) : Matrix (Fin 2) (Fin 2) (matrixCoordRing R₀ r) :=
  Matrix.of fun a b ↦ MvPolynomial.X (i, a, b)

/-- Matrix entry variables `aᵢ, bᵢ, cᵢ, dᵢ`, determinant `det(ρᵢ)`, and word trace `tr(ρ_{i₁}⋯ρ_{iₘ})`. -/
noncomputable def matA {r : ℕ} (i : Fin r) : matrixCoordRing R₀ r := MvPolynomial.X (i, 0, 0)
noncomputable def matB {r : ℕ} (i : Fin r) : matrixCoordRing R₀ r := MvPolynomial.X (i, 0, 1)
noncomputable def matC {r : ℕ} (i : Fin r) : matrixCoordRing R₀ r := MvPolynomial.X (i, 1, 0)
noncomputable def matD {r : ℕ} (i : Fin r) : matrixCoordRing R₀ r := MvPolynomial.X (i, 1, 1)
noncomputable def matDet {r : ℕ} (i : Fin r) : matrixCoordRing R₀ r := (coordMat R₀ i).det
noncomputable def matTrWord {r : ℕ} (w : List (Fin r)) : matrixCoordRing R₀ r :=
  (w.map (coordMat R₀)).prod.trace

end Definitions

section ComoduleStructure

variable (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀] [Algebra R R₀] (r : ℕ)

/-- Algebraic conjugation coaction `ρᵢ ↦ Xᵀ ρᵢ (Xᵀ)⁻¹` on `R₀[M₂ʳ]`, trivial on `R₀`. -/
noncomputable def matrixCoordCoactAlgHom :
    matrixCoordRing R₀ r →ₐ[R] matrixCoordRing R₀ r ⊗[R] OGL2 R :=
  let f₀ : R₀ →+* matrixCoordRing R₀ r ⊗[R] OGL2 R :=
    Algebra.TensorProduct.includeLeftRingHom.comp MvPolynomial.C
  let fX : Fin r × Fin 2 × Fin 2 → matrixCoordRing R₀ r ⊗[R] OGL2 R := fun ⟨i, a, b⟩ ↦
    ∑ p : Fin 2, ∑ q : Fin 2,
      MvPolynomial.X (i, p, q) ⊗ₜ[R] (matEntry R p a * HopfAlgebra.antipode R (matEntry R b q))
  { toRingHom := MvPolynomial.eval₂Hom f₀ fX
    commutes' := fun c ↦ by
      change MvPolynomial.eval₂Hom f₀ fX (MvPolynomial.C (algebraMap R R₀ c)) = _
      rw [MvPolynomial.eval₂Hom_C]; rfl }

@[simp]
lemma matrixCoordCoactAlgHom_C (c : R₀) :
    matrixCoordCoactAlgHom R R₀ r (MvPolynomial.C c) = MvPolynomial.C c ⊗ₜ[R] (1 : OGL2 R) := by
  simp [matrixCoordCoactAlgHom]

@[simp]
lemma matrixCoordCoactAlgHom_X (i : Fin r) (a b : Fin 2) :
    matrixCoordCoactAlgHom R R₀ r (MvPolynomial.X (i, a, b)) =
      ∑ p : Fin 2, ∑ q : Fin 2,
        MvPolynomial.X (i, p, q) ⊗ₜ[R]
          (matEntry R p a * HopfAlgebra.antipode R (matEntry R b q)) := by
  simp [matrixCoordCoactAlgHom]

lemma counit_matEntry (a b : Fin 2) :
    Coalgebra.counit (R := R) (matEntry R a b) = if a = b then 1 else 0 := by
  have h := congrFun (congrFun (TauCeti.GeneralLinear.map_counit_genericMatrix R 2) a) b
  simp only [Matrix.map_apply, Bialgebra.counitAlgHom_apply, Matrix.one_apply] at h; exact h

lemma comul_matEntry (a b : Fin 2) :
    Coalgebra.comul (R := R) (matEntry R a b) =
      ∑ k : Fin 2, matEntry R a k ⊗ₜ[R] matEntry R k b := by
  have h := congrFun (congrFun (TauCeti.GeneralLinear.map_comul_genericMatrix R 2) a) b
  simp only [Matrix.map_apply, Bialgebra.comulAlgHom_apply, Matrix.mul_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at h; exact h

theorem matrixCoordCoact_coassoc :
    TensorProduct.assoc R (matrixCoordRing R₀ r) (OGL2 R) (OGL2 R) ∘ₗ
        (matrixCoordCoactAlgHom R R₀ r).toLinearMap.rTensor (OGL2 R) ∘ₗ
          (matrixCoordCoactAlgHom R R₀ r).toLinearMap =
      Coalgebra.comul.lTensor (matrixCoordRing R₀ r) ∘ₗ
        (matrixCoordCoactAlgHom R R₀ r).toLinearMap := by
  let L : matrixCoordRing R₀ r →+* (matrixCoordRing R₀ r ⊗[R] OGL2 R) ⊗[R] OGL2 R :=
    (Algebra.TensorProduct.map (matrixCoordCoactAlgHom R R₀ r) (AlgHom.id R (OGL2 R))).toRingHom.comp
      (matrixCoordCoactAlgHom R R₀ r).toRingHom
  let M : matrixCoordRing R₀ r →+* matrixCoordRing R₀ r ⊗[R] (OGL2 R ⊗[R] OGL2 R) :=
    (Algebra.TensorProduct.assoc R R R (matrixCoordRing R₀ r) (OGL2 R) (OGL2 R)).toRingEquiv.toRingHom.comp L
  let N : matrixCoordRing R₀ r →+* matrixCoordRing R₀ r ⊗[R] (OGL2 R ⊗[R] OGL2 R) :=
    (Algebra.TensorProduct.map (AlgHom.id R (matrixCoordRing R₀ r))
      (Bialgebra.comulAlgHom R (OGL2 R))).toRingHom.comp (matrixCoordCoactAlgHom R R₀ r).toRingHom
  suffices hMN : M = N from LinearMap.ext fun x ↦ congrArg (fun φ : _ →+* _ ↦ φ x) hMN
  refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun ⟨i, a, b⟩ ↦ ?_)
  · simp [M, N, L, Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.one_def]
  · change (Algebra.TensorProduct.assoc R R R _ _ _)
        (Algebra.TensorProduct.map (matrixCoordCoactAlgHom R R₀ r) (AlgHom.id R (OGL2 R))
          (matrixCoordCoactAlgHom R R₀ r (MvPolynomial.X (i, a, b)))) =
      Algebra.TensorProduct.map (AlgHom.id R _) (Bialgebra.comulAlgHom R (OGL2 R))
        (matrixCoordCoactAlgHom R R₀ r (MvPolynomial.X (i, a, b)))
    simp only [matrixCoordCoactAlgHom_X, Fin.sum_univ_two, map_add, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, Bialgebra.comulAlgHom_apply, map_mul, comul_matEntry,
      TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, TensorProduct.add_tmul,
      TensorProduct.tmul_add, Algebra.TensorProduct.assoc_tmul, TensorProduct.comm_tmul,
      TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, add_mul, mul_add]
    abel

theorem matrixCoordCoact_counit :
    Coalgebra.counit.lTensor (matrixCoordRing R₀ r) ∘ₗ
        (matrixCoordCoactAlgHom R R₀ r).toLinearMap =
      (TensorProduct.mk R (matrixCoordRing R₀ r) R).flip 1 := by
  let L : matrixCoordRing R₀ r →+* matrixCoordRing R₀ r ⊗[R] R :=
    (Algebra.TensorProduct.map (AlgHom.id R (matrixCoordRing R₀ r))
      (Bialgebra.counitAlgHom R (OGL2 R))).toRingHom.comp (matrixCoordCoactAlgHom R R₀ r).toRingHom
  suffices hLN : L = Algebra.TensorProduct.includeLeftRingHom from
    LinearMap.ext fun x ↦ congrArg (fun φ : _ →+* _ ↦ φ x) hLN
  refine MvPolynomial.ringHom_ext (fun c ↦ by simp [L]) (fun ⟨i, a, b⟩ ↦ ?_)
  change Algebra.TensorProduct.map (AlgHom.id R _) (Bialgebra.counitAlgHom R (OGL2 R))
      (matrixCoordCoactAlgHom R R₀ r (MvPolynomial.X (i, a, b))) = MvPolynomial.X (i, a, b) ⊗ₜ[R] 1
  simp only [matrixCoordCoactAlgHom_X, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Bialgebra.counitAlgHom_apply, map_mul, HopfAlgebra.counit_antipode, counit_matEntry]
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]

/-- Right `O(GL₂, R)`-comodule structure on `R₀[M₂ʳ]` (trivial on `R₀`, conjugation on matrices). -/
@[instance_reducible]
noncomputable def matrixCoordComodule : TauCeti.Comodule R (OGL2 R) (matrixCoordRing R₀ r) where
  coact := (matrixCoordCoactAlgHom R R₀ r).toLinearMap
  coassoc := matrixCoordCoact_coassoc R R₀ r
  lTensor_counit_comp_coact := matrixCoordCoact_counit R R₀ r

/-- `R₀[M₂ʳ]` as an object of `GL2Mod R` (trivial on `R₀`). -/
noncomputable def matrixCoordExtObj : GL2Mod R :=
  letI := matrixCoordComodule R R₀ r
  TauCeti.ComoduleCat.of R (OGL2 R) (matrixCoordRing R₀ r)

/-- `R[M₂ʳ]` as an object of `GL2Mod R`. -/
noncomputable abbrev matrixCoordObj : GL2Mod R := matrixCoordExtObj R R r

theorem matrixCoordCoact_mem_deg (d : ℕ) (f : matrixCoordRing R₀ r)
    (hf : f ∈ (MvPolynomial.homogeneousSubmodule (Fin r × Fin 2 × Fin 2) R₀ d).restrictScalars R) :
    matrixCoordCoactAlgHom R R₀ r f ∈
      LinearMap.range (((MvPolynomial.homogeneousSubmodule (Fin r × Fin 2 × Fin 2) R₀ d).restrictScalars R).subtype.rTensor (OGL2 R)) := by
  let H := fun n ↦ (MvPolynomial.homogeneousSubmodule (Fin r × Fin 2 × Fin 2) R₀ n).restrictScalars R
  have hmul : ∀ {n₁ n₂ : ℕ} {x y : matrixCoordRing R₀ r ⊗[R] OGL2 R},
      x ∈ LinearMap.range ((H n₁).subtype.rTensor (OGL2 R)) →
      y ∈ LinearMap.range ((H n₂).subtype.rTensor (OGL2 R)) →
      x * y ∈ LinearMap.range ((H (n₁ + n₂)).subtype.rTensor (OGL2 R)) := by
    rintro n₁ n₂ _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
    induction u₁ using TensorProduct.inductionOn with
    | add _ _ ha hb => simp only [map_add, add_mul]; exact Submodule.add_mem _ ha hb
    | tmul p₁ g₁ =>
      induction u₂ using TensorProduct.inductionOn with
      | add _ _ ha hb => simp only [map_add, mul_add]; exact Submodule.add_mem _ ha hb
      | tmul p₂ g₂ => exact ⟨⟨p₁.1 * p₂.1, p₁.2.mul p₂.2⟩ ⊗ₜ[R] (g₁ * g₂), by simp [Algebra.TensorProduct.tmul_mul_tmul]⟩
  have hmon : ∀ (s : (Fin r × Fin 2 × Fin 2) →₀ ℕ) (c : R₀),
      matrixCoordCoactAlgHom R R₀ r (MvPolynomial.monomial s c) ∈
        LinearMap.range ((H (Finsupp.weight (fun _ ↦ (1 : ℕ)) s)).subtype.rTensor (OGL2 R)) := by
    intro s c; rw [MvPolynomial.monomial_eq]
    induction s using Finsupp.induction with
    | zero => simp only [Finsupp.prod_zero_index, mul_one, matrixCoordCoactAlgHom_C]; exact ⟨⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩ ⊗ₜ[R] 1, rfl⟩
    | single_add v k s _ _ ih =>
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      have hsingle : (Finsupp.single v k).prod (fun x e ↦ (MvPolynomial.X x : matrixCoordRing R₀ r) ^ e) = MvPolynomial.X v ^ k :=
        Finsupp.prod_single_index (pow_zero _)
      rw [hsingle, ← mul_assoc, mul_comm (MvPolynomial.C c), mul_assoc, map_mul, map_pow, map_add,
        Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul, mul_one]
      have hX : matrixCoordCoactAlgHom R R₀ r (MvPolynomial.X v) ∈ LinearMap.range ((H 1).subtype.rTensor (OGL2 R)) := by
        rcases v with ⟨i, a, b⟩; rw [matrixCoordCoactAlgHom_X]
        exact Submodule.sum_mem _ fun p _ ↦ Submodule.sum_mem _ fun q _ ↦ ⟨⟨MvPolynomial.X (i, p, q), MvPolynomial.isHomogeneous_X R₀ _⟩ ⊗ₜ[R] _, rfl⟩
      have hpow : ∀ n : ℕ, (matrixCoordCoactAlgHom R R₀ r (MvPolynomial.X v)) ^ n ∈ LinearMap.range ((H n).subtype.rTensor (OGL2 R)) := fun n ↦ by
        induction n with | zero => rw [pow_zero]; exact ⟨⟨1, MvPolynomial.isHomogeneous_one _ _⟩ ⊗ₜ[R] 1, rfl⟩ | succ n ihn => rw [pow_succ]; exact hmul ihn hX
      exact hmul (hpow k) ih
  rw [f.as_sum, map_sum]
  exact Submodule.sum_mem _ fun s hs ↦ by
    rw [← ((MvPolynomial.mem_homogeneousSubmodule d f).mp hf) (MvPolynomial.mem_support_iff.mp hs)]
    exact hmon s (f.coeff s)

/-- The homogeneous degree-`d` subcomodule of `R₀[M₂ʳ]`. -/
noncomputable def matrixCoordDegSubcomodule (d : ℕ) :
    TauCeti.Subcomodule R (OGL2 R) (matrixCoordExtObj R R₀ r) where
  carrier := (MvPolynomial.homogeneousSubmodule (Fin r × Fin 2 × Fin 2) R₀ d).restrictScalars R
  coact_mem' := fun {f} hf ↦ matrixCoordCoact_mem_deg R R₀ r d f hf

/-- Homogeneous degree-`d` piece of `R[M₂ʳ]` as a `GL₂`-module over `R`. -/
noncomputable def matrixCoordDegObj (d : ℕ) : GL2Mod R :=
  TauCeti.ComoduleCat.of R (OGL2 R) (matrixCoordDegSubcomodule R R r d)

end ComoduleStructure

end RationalGL2
