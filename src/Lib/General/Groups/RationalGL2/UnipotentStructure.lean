module

public import Lib.General.Groups.RationalGL2.RationalModules
public import Mathlib.Algebra.Polynomial.Basis
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Unipotent.Geometry
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Adjunction
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel

/-!
# Structure of `O(U)`, `B = T ⋊ U`, and the `T`-conjugation action on `O(U)`

Establishes the concrete algebraic structure of the unipotent radical `U ⊂ B ⊂ GL₂` over any
commutative ring `R`:

* Polynomial presentation `ouAlgEquivPoly R : OU R ≃ₐ[R] Polynomial R` sending the upper-right
  coordinate `uGen R := bToU(x₀₁)` to `Polynomial.X`, with `Δ(uGen) = uGen ⊗ 1 + 1 ⊗ uGen` and
  `ε(uGen) = 0`.
* Flatness `instFlat_OU : Module.Flat R (OU R)`.
* Cofreeness of `O(B)` as a right `O(U)`-comodule (`obResUIsoCofree`), so restricting any cofree
  `B`-comodule to `U` yields a cofree `U`-comodule (`resU_cofree_iso_cofree`).
* The conjugation `O(T)`-comodule structure `ouConjComodule R` on `OU R` where `(uGen R)^k` has
  weight `(-k, k)`, compatibility with `Δ_U` and `ρ_U`, and the augmentation ideal `ouAugIdeal R`
  spanned freely by `{(uGen R)^(k + 1) | k : ℕ}`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

/-- The unique pair `(0, 1)` indexing the free upper-right coordinate of `U ⊂ B ⊂ GL₂`. -/
def unipotentIndexEquivPUnit :
    TauCeti.GeneralLinear.WeightUnipotentIndex TauCeti.GeneralLinear.Borel.weights ≃ PUnit.{u + 1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨((0 : Fin 2), (1 : Fin 2)), by
    simp [TauCeti.GeneralLinear.Borel.weights]⟩
  left_inv ij := by
    rcases ij with ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> simp [TauCeti.GeneralLinear.Borel.weights] at hij ⊢
  right_inv _ := rfl

/-- Explicit polynomial presentation `O(U) ≃ₐ[R] R[X]` over any commutative ring `R`. -/
noncomputable def ouAlgEquivPoly : OU R ≃ₐ[R] Polynomial R :=
  let iso := (TauCeti.GeneralLinear.Dynamic.weightUnipotentInParabolicCoordinateIso R
      TauCeti.GeneralLinear.Borel.weights).symm
  let e₀ : OU R ≃ₐ[R]
      TauCeti.GeneralLinear.weightUnipotentCoordinateHopfAlgebra R
        TauCeti.GeneralLinear.Borel.weights :=
    AlgEquiv.ofAlgHom iso.hom.hom.toAlgHom iso.inv.hom.toAlgHom
      (by
        ext x
        have h := congrArg (fun f ↦ f.hom x) iso.inv_hom_id
        exact h)
      (by
        ext x
        have h := congrArg (fun f ↦ f.hom x) iso.hom_inv_id
        exact h)
  e₀.trans
    ((TauCeti.GeneralLinear.weightUnipotentCoordinateAlgEquiv R
      TauCeti.GeneralLinear.Borel.weights).trans
      ((MvPolynomial.renameEquiv R (unipotentIndexEquivPUnit.{u})).trans
        (MvPolynomial.uniqueAlgEquiv R PUnit.{u + 1})))

/-- `O(U)` is flat over `R` (in fact free, isomorphic to `R[X]`). -/
instance instFlat_OU : Module.Flat R (OU R) :=
  Module.Flat.of_linearEquiv (ouAlgEquivPoly R).toLinearEquiv

/-- The canonical coordinate generator `y = x₀₁|_U ∈ O(U)`. -/
noncomputable def uGen : OU R :=
  (bToU R).hom (borelEntry R 0 1)

private lemma ouAlgEquivPoly_bToU_borelEntry (i j : Fin 2) :
    ouAlgEquivPoly R ((bToU R).hom (borelEntry R i j)) =
      (MvPolynomial.uniqueAlgEquiv R PUnit.{u + 1}) ((MvPolynomial.renameEquiv R (unipotentIndexEquivPUnit.{u}))
        (TauCeti.GeneralLinear.weightUnipotentPolynomialGenericMatrix R TauCeti.GeneralLinear.Borel.weights i j)) := by
  have h0 := congrArg (fun f ↦ f.hom (matEntry R i j)) ((Iso.comp_inv_eq _).mpr (TauCeti.GeneralLinear.Dynamic.mkQuotient_weightUnipotent_comp_weightUnipotentInParabolicCoordinateIso_hom R TauCeti.GeneralLinear.Borel.weights).symm : (gl2ToB R ≫ bToU R) ≫ _ = _)
  simp only [matEntry, CommHopfAlgCat.hom_comp, BialgHom.comp_apply, TauCeti.GeneralLinear.genericMatrix_apply] at h0; dsimp only [ouAlgEquivPoly, AlgEquiv.trans_apply]
  change (MvPolynomial.uniqueAlgEquiv R PUnit.{u + 1}) ((MvPolynomial.renameEquiv R (unipotentIndexEquivPUnit.{u})) (TauCeti.GeneralLinear.weightUnipotentCoordinateAlgEquiv R TauCeti.GeneralLinear.Borel.weights ((TauCeti.GeneralLinear.Dynamic.weightUnipotentInParabolicCoordinateIso R TauCeti.GeneralLinear.Borel.weights).inv.hom ((bToU R).hom (borelEntry R i j))))) = _
  rw [borelEntry, matEntry, TauCeti.GeneralLinear.genericMatrix_apply, h0, ← TauCeti.GeneralLinear.genericMatrix_apply]; congr 2; exact TauCeti.GeneralLinear.weightUnipotentCoordinateAlgEquiv_mk_genericMatrix_apply R _ i j
private lemma bToU_borelEntry_diag (i : Fin 2) : (bToU R).hom (borelEntry R i i) = 1 := by
  apply (ouAlgEquivPoly R).injective; rw [ouAlgEquivPoly_bToU_borelEntry, TauCeti.GeneralLinear.weightUnipotentPolynomialGenericMatrix_apply_of_le R _ le_rfl]; simp

/-- `ouAlgEquivPoly R` sends `uGen R` to `Polynomial.X`. -/
theorem ouAlgEquivPoly_uGen : ouAlgEquivPoly R (uGen R) = Polynomial.X := by
  rw [uGen, ouAlgEquivPoly_bToU_borelEntry, TauCeti.GeneralLinear.weightUnipotentPolynomialGenericMatrix_apply_of_lt R _ (by simp [TauCeti.GeneralLinear.Borel.weights])]; simp

/-- The generator `uGen R` is primitive: `Δ(y) = y ⊗ 1 + 1 ⊗ y`. -/
theorem comul_uGen :
    Coalgebra.comul (R := R) (uGen R) = uGen R ⊗ₜ[R] (1 : OU R) + (1 : OU R) ⊗ₜ[R] uGen R := by
  have hc := (LinearMap.congr_fun (gl2ToB R ≫ bToU R).hom.toCoalgHom.map_comp_comul (matEntry R 0 1)).symm; change Coalgebra.comul (R := R) (uGen R) = _ at hc
  rw [hc, LinearMap.comp_apply, matEntry, TauCeti.GeneralLinear.genericMatrix_apply, TauCeti.GeneralLinear.coordinateHopfAlgebra_comul_X, Fin.sum_univ_two, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]; simp only [← TauCeti.GeneralLinear.genericMatrix_apply]
  change (bToU R).hom (borelEntry R 0 0) ⊗ₜ[R] (bToU R).hom (borelEntry R 0 1) + (bToU R).hom (borelEntry R 0 1) ⊗ₜ[R] (bToU R).hom (borelEntry R 1 1) = _; rw [bToU_borelEntry_diag R 0, bToU_borelEntry_diag R 1, ← uGen, add_comm]

/-- The counit kills `uGen R`: `ε(y) = 0`. -/
theorem counit_uGen : Coalgebra.counit (R := R) (uGen R) = 0 := by
  rw [show Coalgebra.counit (R := R) (uGen R) = Coalgebra.counit (R := R) (matEntry R 0 1) from by simp [uGen, borelEntry], matEntry, TauCeti.GeneralLinear.genericMatrix_apply, TauCeti.GeneralLinear.coordinateHopfAlgebra_counit_X]; simp

/-- The `R`-basis `{1, y, y², …}` of `OU R` transported from `Polynomial.basisMonomials`. -/
noncomputable def ouBasis : Module.Basis ℕ R (OU R) :=
  (Polynomial.basisMonomials R).map (ouAlgEquivPoly R).symm.toLinearEquiv

/-- The `k`-th basis vector of `OU R` is `(uGen R) ^ k`. -/
theorem ouBasis_apply (k : ℕ) : ouBasis R k = (uGen R) ^ k := by
  change (ouAlgEquivPoly R).symm (Polynomial.monomial k 1) = uGen R ^ k
  rw [← Polynomial.X_pow_eq_monomial, map_pow, (ouAlgEquivPoly R).symm_apply_eq.mpr (ouAlgEquivPoly_uGen R).symm]

/-- The augmentation ideal `I_U = ker(ε : O(U) → R)`. -/
noncomputable def ouAugIdeal : Submodule R (OU R) :=
  LinearMap.ker (Coalgebra.counit (R := R) (A := OU R))

/-- `ouAugIdeal R` consists of polynomials with zero constant term. -/
theorem mem_ouAugIdeal_iff (f : OU R) :
    f ∈ ouAugIdeal R ↔ (ouAlgEquivPoly R f).coeff 0 = 0 := by
  have hh : (Bialgebra.counitAlgHom R (OU R)).comp (ouAlgEquivPoly R).symm.toAlgHom = Polynomial.aeval (0 : R) := by
    apply Polynomial.algHom_ext; simp [Bialgebra.counitAlgHom_apply, (ouAlgEquivPoly R).symm_apply_eq.mpr (ouAlgEquivPoly_uGen R).symm, counit_uGen R]
  rw [ouAugIdeal, LinearMap.mem_ker, show Coalgebra.counit (R := R) f = (ouAlgEquivPoly R f).coeff 0 from by
    simpa [Polynomial.coeff_zero_eq_eval_zero] using AlgHom.congr_fun hh (ouAlgEquivPoly R f)]

/-- Explicit `R`-linear projection `O(U) →ₗ[R] I_U`, `f ↦ f - ε(f) • 1`, splitting `I_U ↪ O(U)`. -/
noncomputable def ouAugProj : OU R →ₗ[R] ouAugIdeal R :=
  LinearMap.codRestrict (ouAugIdeal R)
    (LinearMap.id - (Algebra.linearMap R (OU R)).comp (Coalgebra.counit (R := R) (A := OU R)))
    fun f ↦ by
      simp only [ouAugIdeal, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.comp_apply, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, map_sub,
        map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one, sub_self]

/-- `ouAugProj R` is a left inverse to `Submodule.subtype (ouAugIdeal R)`. -/
theorem ouAugProj_comp_subtype :
    ouAugProj R ∘ₗ (ouAugIdeal R).subtype = LinearMap.id := by
  ext ⟨f, hf⟩; simp [ouAugProj, LinearMap.mem_ker.mp hf]

/-- `I_U` is flat (in fact free) over `R`. -/
instance instFlat_ouAugIdeal : Module.Flat R (ouAugIdeal R) :=
  Module.Flat.of_retract (ouAugIdeal R).subtype (ouAugProj R) (ouAugProj_comp_subtype R)

/-- The conjugation `O(T)`-coaction on `O(U)`: sends `(uGen R)^k` to `(uGen R)^k ⊗ χ_T(-k, k)`. -/
noncomputable def ouConjCoact : OU R →ₗ[R] OU R ⊗[R] OT R :=
  (ouBasis R).constr R fun k ↦
    ouBasis R k ⊗ₜ[R] MonoidAlgebra.single (torusWeight (-(k : ℤ)) (k : ℤ)) (1 : R)

/-- Conjugation `O(T)`-comodule structure on `O(U)`. -/
@[instance_reducible]
noncomputable def ouConjComodule : TauCeti.Comodule R (OT R) (OU R) where
  coact := ouConjCoact R
  coassoc := by refine (ouBasis R).ext fun k ↦ ?_; simp [ouConjCoact]
  lTensor_counit_comp_coact := by refine (ouBasis R).ext fun k ↦ ?_; simp [ouConjCoact]

private lemma torusWeight_add (a₁ b₁ a₂ b₂ : ℤ) : torusWeight (a₁ + a₂) (b₁ + b₂) = torusWeight a₁ b₁ * torusWeight a₂ b₂ := by
  simp only [torusWeight, ← ofAdd_add, Finsupp.single_add]; congr 1; abel
private lemma torusWeight_zero : torusWeight 0 0 = 1 := by simp [torusWeight]

/-- `ouConjCoact R` is multiplicative (equivalently, `O(U)` multiplication is `T`-equivariant). -/
theorem ouConjCoact_mul (f g : OU R) :
    ouConjCoact R (f * g) =
      TensorProduct.map (LinearMap.mul' R (OU R)) LinearMap.id
        (TauCeti.Comodule.tensorCombine (R := R) (C := OT R)
          (ouConjCoact R f ⊗ₜ[R] ouConjCoact R g)) := by
  have heq : ouConjCoact R ∘ₗ LinearMap.mul' R (OU R) = TensorProduct.map (LinearMap.mul' R (OU R)) LinearMap.id ∘ₗ TauCeti.Comodule.tensorCombine (R := R) (C := OT R) ∘ₗ TensorProduct.map (ouConjCoact R) (ouConjCoact R) := by
    refine ((ouBasis R).tensorProduct (ouBasis R)).ext fun ⟨m, n⟩ ↦ ?_
    simp only [LinearMap.comp_apply, Module.Basis.tensorProduct_apply, LinearMap.mul'_apply, TensorProduct.map_tmul, show ouBasis R m * ouBasis R n = ouBasis R (m + n) from by rw [ouBasis_apply, ouBasis_apply, ouBasis_apply, pow_add], ouConjCoact, Module.Basis.constr_basis, TauCeti.Comodule.tensorCombine_tmul_tmul, LinearMap.id_apply, MonoidAlgebra.single_mul_single, one_mul, ← torusWeight_add]; congr 3; omega
  simpa using LinearMap.congr_fun heq (f ⊗ₜ[R] g)
private lemma ouConjCoact_one : ouConjCoact R 1 = (1 : OU R) ⊗ₜ[R] (1 : OT R) := by
  have h0 : ouBasis R 0 = 1 := by rw [ouBasis_apply, pow_zero]
  rw [← h0, ouConjCoact, Module.Basis.constr_basis, h0]; simp [torusWeight_zero, ← MonoidAlgebra.one_def]
private lemma ouConjCoact_uGen : ouConjCoact R (uGen R) = uGen R ⊗ₜ[R] MonoidAlgebra.single (torusWeight (-1) 1) (1 : R) := by
  have hu : uGen R = ouBasis R 1 := by rw [ouBasis_apply, pow_one]
  conv_lhs => rw [hu, ouConjCoact, Module.Basis.constr_basis, ← hu]; simp
private noncomputable def ouConjAlgHom : OU R →ₐ[R] OU R ⊗[R] OT R where
  toFun := ouConjCoact R; map_one' := by rw [ouConjCoact_one, Algebra.TensorProduct.one_def]
  map_mul' f g := by rw [ouConjCoact_mul]; exact LinearMap.congr_fun (TensorProduct.ext_fourfold' fun _ _ _ _ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul] : TensorProduct.map (LinearMap.mul' R (OU R)) LinearMap.id ∘ₗ TauCeti.Comodule.tensorCombine (R := R) (C := OT R) = LinearMap.mul' R (OU R ⊗[R] OT R)) _
  map_zero' := map_zero _; map_add' := map_add _; commutes' r := by rw [Algebra.algebraMap_eq_smul_one, map_smul, Algebra.algebraMap_eq_smul_one, ouConjCoact_one, Algebra.TensorProduct.one_def]
private lemma tensorCombine_mul (u₁ u₂ v₁ v₂ : OU R ⊗[R] OT R) :
    TauCeti.Comodule.tensorCombine (R := R) (C := OT R) ((u₁ * u₂) ⊗ₜ[R] (v₁ * v₂)) = TauCeti.Comodule.tensorCombine (R := R) (C := OT R) (u₁ ⊗ₜ[R] v₁) * TauCeti.Comodule.tensorCombine (R := R) (C := OT R) (u₂ ⊗ₜ[R] v₂) := by
  induction u₁ using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [add_mul, TensorProduct.add_tmul, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | tmul _ _ => induction u₂ using TensorProduct.inductionOn with | add _ _ h₁ h₂ => simp only [mul_add, TensorProduct.add_tmul, map_add] at h₁ h₂ ⊢; rw [h₁, h₂] | tmul _ _ =>
    induction v₁ using TensorProduct.inductionOn with | add _ _ h₁ h₂ => simp only [Algebra.TensorProduct.tmul_mul_tmul, add_mul, TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂] | tmul _ _ =>
      induction v₂ using TensorProduct.inductionOn with | add _ _ h₁ h₂ => simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_add, TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂] | tmul _ _ => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_mul_mul_comm]

/-- The comultiplication `Δ : O(U) → O(U) ⊗ O(U)` is `T`-equivariant for `ouConjComodule`. -/
theorem ouConjCoact_comul :
    letI := ouConjComodule R
    letI := TauCeti.Comodule.tensor R (OT R) (OU R) (OU R)
    TensorProduct.map (Coalgebra.comul (R := R) (A := OU R)) LinearMap.id ∘ₗ ouConjCoact R =
      TauCeti.Comodule.coact (R := R) (C := OT R) (M := OU R ⊗[R] OU R) ∘ₗ
        Coalgebra.comul (R := R) (A := OU R) := by
  let _ := ouConjComodule R; let _ := TauCeti.Comodule.tensor R (OT R) (OU R) (OU R)
  have h1 : TensorProduct.map (Coalgebra.comul (R := R) (A := OU R)) LinearMap.id (ouConjCoact R (uGen R)) = TauCeti.Comodule.coact (R := R) (C := OT R) (M := OU R ⊗[R] OU R) (Coalgebra.comul (R := R) (uGen R)) := by
    rw [ouConjCoact_uGen, TensorProduct.map_tmul, LinearMap.id_apply, comul_uGen, map_add, TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul, TauCeti.Comodule.tensorCoact_tmul]
    change _ = TauCeti.Comodule.tensorCombine (R := R) (C := OT R) (ouConjCoact R (uGen R) ⊗ₜ[R] ouConjCoact R 1) + TauCeti.Comodule.tensorCombine (R := R) (C := OT R) (ouConjCoact R 1 ⊗ₜ[R] ouConjCoact R (uGen R))
    rw [ouConjCoact_uGen, ouConjCoact_one]; simp [TensorProduct.add_tmul]
  have hcm := LinearMap.congr_fun (TensorProduct.ext_fourfold' fun a₁ b₁ a₂ b₂ ↦ by
    simp only [LinearMap.comp_apply, LinearMap.mul'_apply, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul]
    change TauCeti.Comodule.tensorCombine (R := R) (C := OT R) (ouConjAlgHom R (a₁ * a₂) ⊗ₜ[R] ouConjAlgHom R (b₁ * b₂)) = _; rw [map_mul, map_mul, tensorCombine_mul]; rfl :
    TauCeti.Comodule.coact (R := R) (C := OT R) (M := OU R ⊗[R] OU R) ∘ₗ LinearMap.mul' R (OU R ⊗[R] OU R) = LinearMap.mul' R ((OU R ⊗[R] OU R) ⊗[R] OT R) ∘ₗ TensorProduct.map (TauCeti.Comodule.coact (R := R) (C := OT R) (M := OU R ⊗[R] OU R)) (TauCeti.Comodule.coact (R := R) (C := OT R) (M := OU R ⊗[R] OU R)))
  refine (ouBasis R).ext fun k ↦ ?_; rw [ouBasis_apply]; induction k with
  | zero =>
    simp only [pow_zero, LinearMap.comp_apply, Bialgebra.comul_one, TauCeti.Comodule.tensor_coact, Algebra.TensorProduct.one_def, TauCeti.Comodule.tensorCoact_tmul]
    change _ = TauCeti.Comodule.tensorCombine (R := R) (C := OT R) (ouConjCoact R 1 ⊗ₜ[R] ouConjCoact R 1); rw [ouConjCoact_one, TensorProduct.map_tmul, LinearMap.id_apply, Bialgebra.comul_one, TauCeti.Comodule.tensorCombine_tmul_tmul, mul_one]; rfl
  | succ k ih =>
    simp only [LinearMap.comp_apply] at ih ⊢; have hm2 := (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R (OU R)) (AlgHom.id R (OT R))).map_mul (ouConjCoact R ((uGen R) ^ k)) (ouConjCoact R (uGen R))
    change TensorProduct.map (Coalgebra.comul (R := R) (A := OU R)) LinearMap.id (ouConjCoact R ((uGen R) ^ k) * ouConjCoact R (uGen R)) = TensorProduct.map (Coalgebra.comul (R := R) (A := OU R)) LinearMap.id (ouConjCoact R ((uGen R) ^ k)) * TensorProduct.map (Coalgebra.comul (R := R) (A := OU R)) LinearMap.id (ouConjCoact R (uGen R)) at hm2
    rw [pow_succ, show ouConjCoact R ((uGen R) ^ k * uGen R) = ouConjCoact R ((uGen R) ^ k) * ouConjCoact R (uGen R) from (ouConjAlgHom R).map_mul _ _, hm2, ih, h1, Bialgebra.comul_mul]; exact (hcm (Coalgebra.comul (R := R) ((uGen R) ^ k) ⊗ₜ[R] _)).symm
private lemma bToT_borelEntry (i j : Fin 2) : (bToT R).hom (borelEntry R i j) = if i = j then MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1)) 1 else 0 := by
  have h := congrArg (fun f ↦ f.hom (matEntry R i j)) (TauCeti.GeneralLinear.UpperTriangular.coordinateMap_comp_diagonalTorusCoordinateMap R 2)
  have hX := TauCeti.GeneralLinear.diagonalTorusCoordinateMap_X (R := R) (N := 2) i j; rw [← TauCeti.GeneralLinear.genericMatrix_apply] at hX
  exact (by simpa only [borelEntry, matEntry, bToT, gl2ToB, CommHopfAlgCat.hom_comp, BialgHom.comp_apply] using h.trans hX)
private lemma comul_borelEntry01 : Coalgebra.comul (R := R) (borelEntry R 0 1) = borelEntry R 0 0 ⊗ₜ[R] borelEntry R 0 1 + borelEntry R 0 1 ⊗ₜ[R] borelEntry R 1 1 := by
  have hm := (LinearMap.congr_fun (gl2ToB R).hom.toCoalgHom.map_comp_comul (matEntry R 0 1)).symm; change Coalgebra.comul (R := R) (borelEntry R 0 1) = _ at hm
  rw [hm, LinearMap.comp_apply, matEntry, TauCeti.GeneralLinear.genericMatrix_apply, TauCeti.GeneralLinear.coordinateHopfAlgebra_comul_X, Fin.sum_univ_two, map_add]; simp only [TensorProduct.map_tmul, ← TauCeti.GeneralLinear.genericMatrix_apply]; rfl
private lemma gl2ToB_surjective : Function.Surjective (gl2ToB R).hom := by
  rw [show gl2ToB R = _root_.CommHopfAlgCat.mkQuotient (OGL2 R) (TauCeti.GeneralLinear.Borel.definingHopfIdeal R) from by simp [gl2ToB, TauCeti.GeneralLinear.UpperTriangular.coordinateMap_def]]; exact _root_.CommHopfAlgCat.mkQuotient_surjective (OGL2 R) _

/-- For every `B`-module `M`, the restricted `U`-coaction `M → M ⊗ O(U)` is `T`-equivariant
(with `resT M` on `M` and `ouConjComodule` on `O(U)`). -/
theorem resU_coact_isTEquivariant (M : BMod R) :
    letI := ouConjComodule R
    letI := TauCeti.Comodule.tensor R (OT R) ((resT R).obj M) (OU R)
    TensorProduct.map
        (TauCeti.Comodule.coact (R := R) (C := OU R) (M := (resU R).obj M)) LinearMap.id ∘ₗ
      TauCeti.Comodule.coact (R := R) (C := OT R) (M := (resT R).obj M) =
      TauCeti.Comodule.coact (R := R) (C := OT R) (M := ((resT R).obj M) ⊗[R] OU R) ∘ₗ
        TauCeti.Comodule.coact (R := R) (C := OU R) (M := (resU R).obj M) := by
  let _ := ouConjComodule R; let _ := TauCeti.Comodule.tensor R (OT R) ((resT R).obj M) (OU R)
  let swapMul : OT R ⊗[R] (OU R ⊗[R] OT R) →ₐ[R] OU R ⊗[R] OT R := Algebra.TensorProduct.productMap Algebra.TensorProduct.includeRight (AlgHom.id R _)
  let f₁ : OB R →ₐ[R] OU R ⊗[R] OT R := (Algebra.TensorProduct.map (bToU R).hom.toAlgHom (bToT R).hom.toAlgHom).comp (Bialgebra.comulAlgHom R (OB R))
  let f₂ : OB R →ₐ[R] OU R ⊗[R] OT R := swapMul.comp ((Algebra.TensorProduct.map (bToT R).hom.toAlgHom ((ouConjAlgHom R).comp (bToU R).hom.toAlgHom)).comp (Bialgebra.comulAlgHom R (OB R)))
  have hob : f₁ = f₂ := by
    suffices h : f₁.comp (gl2ToB R).hom.toAlgHom = f₂.comp (gl2ToB R).hom.toAlgHom from AlgHom.ext fun x ↦ by obtain ⟨y, rfl⟩ := gl2ToB_surjective R x; exact AlgHom.congr_fun h y
    apply TauCeti.GeneralLinear.coordinateHopfAlgebra_algHom_ext R 2; intro i j; simp only [AlgHom.comp_apply, ← TauCeti.GeneralLinear.genericMatrix_apply]; change f₁ (borelEntry R i j) = f₂ (borelEntry R i j)
    have hdiag (k : Fin 2) : f₁ (borelEntry R k k) = f₂ (borelEntry R k k) := by
      dsimp only [f₁, f₂, AlgHom.comp_apply]; rw [Bialgebra.comulAlgHom_apply, (isGroupLike_borelEntry_diag R k).2, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
      simp only [BialgHom.coe_toAlgHom, AlgHom.comp_apply]; rw [bToU_borelEntry_diag R k, map_one (ouConjAlgHom R)]
      simp only [swapMul, Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply, Algebra.TensorProduct.one_def, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hdiag 0
    · dsimp only [f₁, f₂, AlgHom.comp_apply]; rw [Bialgebra.comulAlgHom_apply, comul_borelEntry01, map_add, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
      simp only [BialgHom.coe_toAlgHom, AlgHom.comp_apply]; rw [bToU_borelEntry_diag R 0, bToU_borelEntry_diag R 1, show (bToU R).hom (borelEntry R 0 1) = uGen R from rfl, bToT_borelEntry R 0 0, bToT_borelEntry R 0 1, bToT_borelEntry R 1 1, ite_eq_right_iff.mpr (fun h ↦ absurd h Fin.zero_ne_one), map_one (ouConjAlgHom R), show ouConjAlgHom R (uGen R) = uGen R ⊗ₜ[R] MonoidAlgebra.single (torusWeight (-1) 1) (1 : R) from ouConjCoact_uGen R]
      simp only [↓reduceIte, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add, swapMul, Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, MonoidAlgebra.single_mul_single]
      congr 2; apply Multiplicative.toAdd.injective; ext ⟨k⟩; fin_cases k <;> simp [torusWeight]
    · rw [borelEntry_one_zero R, map_zero, map_zero]
    · exact hdiag 1
  let bU := (bToU R).hom.toLinearMap; let bT := (bToT R).hom.toLinearMap; let coB := TauCeti.Comodule.coact (R := R) (C := OB R) (M := M)
  have hf₁ : f₁.toLinearMap = TensorProduct.map bU bT ∘ₗ Coalgebra.comul (R := R) (A := OB R) := rfl
  have hf₂ : f₂.toLinearMap = (swapMul.toLinearMap ∘ₗ TensorProduct.map bT (ouConjCoact R ∘ₗ bU)) ∘ₗ Coalgebra.comul (R := R) (A := OB R) := rfl
  have lhs_eq : TensorProduct.map (TauCeti.Comodule.coact (R := R) (C := OU R) (M := (resU R).obj M)) LinearMap.id ∘ₗ bT.lTensor M = TensorProduct.map (TensorProduct.map LinearMap.id bU) bT ∘ₗ coB.rTensor (OB R) := TensorProduct.ext' fun _ _ ↦ rfl
  have rhs_eq : TauCeti.Comodule.coact (R := R) (C := OT R) (M := ((resT R).obj M) ⊗[R] OU R) ∘ₗ bU.lTensor M = TauCeti.Comodule.tensorCombine (R := R) (C := OT R) ∘ₗ TensorProduct.map (TensorProduct.map LinearMap.id bT) (ouConjCoact R ∘ₗ bU) ∘ₗ coB.rTensor (OB R) := by
    refine TensorProduct.ext' fun m₀ b ↦ ?_; erw [LinearMap.comp_apply, LinearMap.lTensor_tmul, TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul]
    change TauCeti.Comodule.tensorCombine (R := R) (C := OT R) ((TensorProduct.map LinearMap.id bT (coB m₀)) ⊗ₜ[R] ouConjCoact R (bU b)) = TauCeti.Comodule.tensorCombine (R := R) (C := OT R) ((TensorProduct.map (TensorProduct.map LinearMap.id bT) (ouConjCoact R ∘ₗ bU)) (coB.rTensor (OB R) (m₀ ⊗ₜ[R] b)))
    rw [LinearMap.rTensor_tmul]; generalize coB m₀ = w; induction w using TensorProduct.inductionOn with | add _ _ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul] at h₁ h₂ ⊢; rw [h₁, h₂] | tmul _ _ => rfl
  have hlhs : TensorProduct.map (TensorProduct.map LinearMap.id bU) bT ∘ₗ (TensorProduct.assoc R M (OB R) (OB R)).symm.toLinearMap =
      (TensorProduct.assoc R M (OU R) (OT R)).symm.toLinearMap ∘ₗ TensorProduct.map LinearMap.id (TensorProduct.map bU bT) :=
    TensorProduct.ext' fun _ w ↦ by induction w using TensorProduct.inductionOn with | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂] | tmul _ _ => rfl
  have hrhs : TauCeti.Comodule.tensorCombine (R := R) (C := OT R) ∘ₗ TensorProduct.map (TensorProduct.map LinearMap.id bT) (ouConjCoact R ∘ₗ bU) ∘ₗ (TensorProduct.assoc R M (OB R) (OB R)).symm.toLinearMap =
      (TensorProduct.assoc R M (OU R) (OT R)).symm.toLinearMap ∘ₗ TensorProduct.map LinearMap.id (swapMul.toLinearMap ∘ₗ TensorProduct.map bT (ouConjCoact R ∘ₗ bU)) :=
    TensorProduct.ext' fun _ w ↦ by
      induction w using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | tmul b₁ b₂ =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
        generalize ouConjCoact R (bU b₂) = c; induction c using TensorProduct.inductionOn with | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂] | tmul u s => simp [swapMul, Algebra.TensorProduct.tmul_mul_tmul]
  refine LinearMap.ext fun m ↦ ?_; have hassoc := TauCeti.Comodule.coassoc_symm_apply (R := R) (C := OB R) (M := M) m
  have hL : (TensorProduct.map (TauCeti.Comodule.coact (R := R) (C := OU R) (M := (resU R).obj M)) LinearMap.id ∘ₗ TauCeti.Comodule.coact (R := R) (C := OT R) (M := (resT R).obj M)) m =
      (TensorProduct.assoc R M (OU R) (OT R)).symm (f₁.toLinearMap.lTensor M (coB m)) := by
    have h1 : TensorProduct.map (TauCeti.Comodule.coact (R := R) (C := OU R) (M := (resU R).obj M)) LinearMap.id (TauCeti.Comodule.coact (R := R) (C := OT R) (M := (resT R).obj M) m) = TensorProduct.map (TensorProduct.map LinearMap.id bU) bT (coB.rTensor (OB R) (coB m)) := LinearMap.congr_fun lhs_eq (coB m)
    rw [← hassoc] at h1; have h2 := h1.trans (LinearMap.congr_fun hlhs _)
    dsimp only [LinearMap.comp_apply] at h2 ⊢; rw [hf₁, LinearMap.lTensor_comp, LinearMap.comp_apply, LinearMap.lTensor_def]; exact h2
  have hR : (TauCeti.Comodule.coact (R := R) (C := OT R) (M := ((resT R).obj M) ⊗[R] OU R) ∘ₗ TauCeti.Comodule.coact (R := R) (C := OU R) (M := (resU R).obj M)) m =
      (TensorProduct.assoc R M (OU R) (OT R)).symm (f₂.toLinearMap.lTensor M (coB m)) := by
    have h1 : TauCeti.Comodule.coact (R := R) (C := OT R) (M := ((resT R).obj M) ⊗[R] OU R) (TauCeti.Comodule.coact (R := R) (C := OU R) (M := (resU R).obj M) m) = TauCeti.Comodule.tensorCombine (R := R) (C := OT R) (TensorProduct.map (TensorProduct.map LinearMap.id bT) (ouConjCoact R ∘ₗ bU) (coB.rTensor (OB R) (coB m))) := LinearMap.congr_fun rhs_eq (coB m)
    rw [← hassoc] at h1; have h2 := h1.trans (LinearMap.congr_fun hrhs _)
    dsimp only [LinearMap.comp_apply] at h2 ⊢; rw [hf₂, LinearMap.lTensor_comp, LinearMap.comp_apply, LinearMap.lTensor_def]; exact h2
  exact hL.trans ((congrArg (fun φ : OB R →ₗ[R] OU R ⊗[R] OT R ↦ (TensorProduct.assoc R M (OU R) (OT R)).symm (φ.lTensor M (coB m))) (congrArg AlgHom.toLinearMap hob)).trans hR.symm)

private lemma bToT_borelDiag_zpow (i : Fin 2) (n : ℤ) : (bToT R).hom (((borelDiagGroupLike R i ^ n : GroupLike R (OB R)) : OB R)) = MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (ULift.up i) n)) 1 := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, show (1 : GroupLike R (OB R)).val = 1 from rfl, map_one, MonoidAlgebra.one_def]; simp
  | succ k ih => rw [zpow_add, zpow_one, GroupLike.val_mul, map_mul, ih, show (borelDiagGroupLike R i : OB R) = borelEntry R i i from rfl, bToT_borelEntry, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; simp only [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, ← Finsupp.single_add]
  | pred k ih =>
    have hinv := congrArg (fun g : GroupLike R (OB R) ↦ (bToT R).hom g.val * MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (ULift.up i) (-1))) (1 : R)) (inv_mul_cancel (borelDiagGroupLike R i))
    rw [GroupLike.val_mul, show (1 : GroupLike R (OB R)).val = 1 from rfl, map_mul, map_one, show (borelDiagGroupLike R i).val = borelEntry R i i from rfl, bToT_borelEntry, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_assoc, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, ← Finsupp.single_add, add_neg_cancel, Finsupp.single_zero, ofAdd_zero, ← MonoidAlgebra.one_def, mul_one, one_mul] at hinv
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, GroupLike.val_mul, map_mul, ih, hinv]; simp only [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, ← Finsupp.single_add]
private lemma bToU_borelDiag_mapGroupLike (i : Fin 2) : (bToU R).hom.mapGroupLike (borelDiagGroupLike R i) = 1 := GroupLike.val_injective (by rw [BialgHom.val_mapGroupLike]; exact bToU_borelEntry_diag R i)
private noncomputable def obAlgEquivTU : OB R ≃ₐ[R] OT R ⊗[R] OU R :=
  let obToTU : OB R →ₐ[R] OT R ⊗[R] OU R := (Algebra.TensorProduct.map (bToT R).hom.toAlgHom (bToU R).hom.toAlgHom).comp (Bialgebra.comulAlgHom R (OB R))
  let tToOB : OT R →ₐ[R] OB R := MonoidAlgebra.lift R (OB R) (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)) { toFun := fun g ↦ (weightChar R (Multiplicative.toAdd g (ULift.up 0)) (Multiplicative.toAdd g (ULift.up 1)) : OB R), map_one' := by simp [weightChar_zero], map_mul' := fun g h ↦ by simp [weightChar_add, toAdd_mul] }
  let uToOB : OU R →ₐ[R] OB R := (Polynomial.aeval (((borelDiagGroupLike R 0)⁻¹ : GroupLike R (OB R)) * borelEntry R 0 1)).comp (ouAlgEquivPoly R).toAlgHom
  let tuToOB : OT R ⊗[R] OU R →ₐ[R] OB R := Algebra.TensorProduct.productMap tToOB uToOB
  have h01 : obToTU (borelEntry R 0 1) = MonoidAlgebra.single (torusWeight 1 0) 1 ⊗ₜ[R] uGen R := by
    dsimp only [obToTU, AlgHom.comp_apply]; rw [Bialgebra.comulAlgHom_apply, comul_borelEntry01, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    simp only [BialgHom.coe_toAlgHom]; rw [bToT_borelEntry R 0 0, bToT_borelEntry R 0 1, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_right_iff.mpr (fun h ↦ absurd h Fin.zero_ne_one), bToU_borelEntry_diag R 1, show (bToU R).hom (borelEntry R 0 1) = uGen R from rfl]
    simp only [TensorProduct.zero_tmul, add_zero]; congr 2; apply Multiplicative.toAdd.injective; ext ⟨k⟩; fin_cases k <;> simp [torusWeight]
  have hleft : obToTU.comp tuToOB = AlgHom.id R (OT R ⊗[R] OU R) := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun t ↦ ?_) (AlgHom.ext fun u ↦ ?_)
    · induction t using MonoidAlgebra.induction_on with
      | of g =>
        let χ := weightChar R (Multiplicative.toAdd g (ULift.up 0)) (Multiplicative.toAdd g (ULift.up 1))
        have hU : (bToU R).hom (χ : OB R) = 1 := by
          have hm : (bToU R).hom.mapGroupLike χ = 1 := by dsimp only [χ]; rw [weightChar, map_mul, map_zpow, map_zpow, bToU_borelDiag_mapGroupLike, bToU_borelDiag_mapGroupLike, one_zpow, one_zpow, mul_one]
          rw [← BialgHom.val_mapGroupLike, hm]; rfl
        have hT : (bToT R).hom (χ : OB R) = MonoidAlgebra.single g 1 := by
          have hg : Multiplicative.ofAdd (Finsupp.single (ULift.up (0 : Fin 2)) (Multiplicative.toAdd g (ULift.up 0)) + Finsupp.single (ULift.up (1 : Fin 2)) (Multiplicative.toAdd g (ULift.up 1))) = g := by apply Multiplicative.toAdd.injective; ext ⟨i⟩; fin_cases i <;> simp
          dsimp only [χ]; rw [weightChar, GroupLike.val_mul, map_mul, bToT_borelDiag_zpow R 0 _, bToT_borelDiag_zpow R 1 _, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, hg]
        simp only [AlgHom.comp_apply, AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply, tuToOB, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, MonoidAlgebra.of_apply]
        rw [show tToOB (MonoidAlgebra.single g 1) = (χ : OB R) from by simp [tToOB, χ], show obToTU (χ : OB R) = (bToT R).hom (χ : OB R) ⊗ₜ[R] (bToU R).hom (χ : OB R) from by simp [obToTU, χ.2.2], hT, hU]
      | add _ _ h₁ h₂ => simp only [AlgHom.comp_apply, AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | smul r x hx => simp only [AlgHom.comp_apply, AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply, map_smul] at hx ⊢; rw [hx, TensorProduct.smul_tmul']
    · have hX : obToTU (uToOB (uGen R)) = (1 : OT R) ⊗ₜ[R] uGen R := by
        have hU0 : (bToU R).hom (((borelDiagGroupLike R 0)⁻¹ : GroupLike R (OB R)) : OB R) = 1 := by rw [← BialgHom.val_mapGroupLike, map_inv, bToU_borelDiag_mapGroupLike, inv_one]; rfl
        have h0inv : obToTU (((borelDiagGroupLike R 0)⁻¹ : GroupLike R (OB R)) : OB R) = MonoidAlgebra.single (torusWeight (-1) 0) 1 ⊗ₜ[R] 1 := by
          have hT0 := bToT_borelDiag_zpow R 0 (-1); rw [zpow_neg_one (borelDiagGroupLike R 0)] at hT0; have hw0 : Multiplicative.ofAdd (Finsupp.single (ULift.up (0 : Fin 2)) (-1 : ℤ)) = torusWeight (-1) 0 := by apply Multiplicative.toAdd.injective; ext ⟨k⟩; fin_cases k <;> simp [torusWeight]
          dsimp only [obToTU, AlgHom.comp_apply]; rw [Bialgebra.comulAlgHom_apply, ((borelDiagGroupLike R 0)⁻¹ : GroupLike R (OB R)).2.2, Algebra.TensorProduct.map_tmul]; simp only [BialgHom.coe_toAlgHom]; rw [hT0, hU0, hw0]
        dsimp only [uToOB, AlgHom.comp_apply]; rw [AlgEquiv.coe_toAlgHom, ouAlgEquivPoly_uGen, Polynomial.aeval_X, map_mul, h0inv, h01, Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single, one_mul, ← torusWeight_add]; simp [torusWeight_zero, ← MonoidAlgebra.one_def]
      have hu' : ((obToTU.comp tuToOB).comp Algebra.TensorProduct.includeRight).comp (ouAlgEquivPoly R).symm.toAlgHom = Algebra.TensorProduct.includeRight.comp (ouAlgEquivPoly R).symm.toAlgHom := by
        apply Polynomial.algHom_ext; have hx : (ouAlgEquivPoly R).symm Polynomial.X = uGen R := (ouAlgEquivPoly R).symm_apply_eq.mpr (ouAlgEquivPoly_uGen R).symm
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hx, Algebra.TensorProduct.includeRight_apply, tuToOB, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul, hX]
      simpa only [AlgHom.coe_restrictScalars', AlgHom.comp_apply, AlgHom.id_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using AlgHom.congr_fun hu' (ouAlgEquivPoly R u)
  have hright : tuToOB.comp obToTU = AlgHom.id R (OB R) := by
    suffices h : (tuToOB.comp obToTU).comp (gl2ToB R).hom.toAlgHom = (AlgHom.id R (OB R)).comp (gl2ToB R).hom.toAlgHom from AlgHom.ext fun x ↦ by obtain ⟨y, rfl⟩ := gl2ToB_surjective R x; exact AlgHom.congr_fun h y
    apply TauCeti.GeneralLinear.coordinateHopfAlgebra_algHom_ext R 2; intro i j; simp only [AlgHom.comp_apply, AlgHom.id_apply, ← TauCeti.GeneralLinear.genericMatrix_apply]; change tuToOB (obToTU (borelEntry R i j)) = borelEntry R i j
    have hdiag (k : Fin 2) : tuToOB (obToTU (borelEntry R k k)) = borelEntry R k k := by
      dsimp only [obToTU, AlgHom.comp_apply]; rw [Bialgebra.comulAlgHom_apply, (isGroupLike_borelEntry_diag R k).2, Algebra.TensorProduct.map_tmul]
      simp only [BialgHom.coe_toAlgHom]; rw [bToT_borelEntry, bToU_borelEntry_diag, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; simp only [tuToOB, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]; fin_cases k <;> simp [tToOB, weightChar, borelDiagGroupLike]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hdiag 0
    · rw [h01]; have ht0 : tToOB (MonoidAlgebra.single (torusWeight 1 0) 1) = borelEntry R 0 0 := by simp [tToOB, torusWeight, weightChar, borelDiagGroupLike]
      dsimp only [tuToOB, uToOB]; rw [Algebra.TensorProduct.productMap_apply_tmul, ht0, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ouAlgEquivPoly_uGen, Polynomial.aeval_X, show borelEntry R 0 0 = (borelDiagGroupLike R 0).val from rfl, ← mul_assoc, ← GroupLike.val_mul, mul_inv_cancel, show (1 : GroupLike R (OB R)).val = 1 from rfl, one_mul]
    · simp [borelEntry_one_zero R]
    · exact hdiag 1
  AlgEquiv.ofAlgHom obToTU tuToOB hleft hright
private noncomputable def obResUCofreeIso :
    (resU R).obj (TauCeti.ComoduleCat.of R (OB R) (OB R)) ≅
      (TauCeti.ComoduleCat.cofreeFunctor R (OU R)).obj (ModuleCat.of R (OT R)) := by
  refine TauCeti.ComoduleCat.isoOfLinearEquiv R (OU R) (obAlgEquivTU R).toLinearEquiv (LinearMap.ext fun (b : OB R) ↦ ?_)
  have hassoc := LinearMap.congr_fun (Coalgebra.coassoc (R := R) (A := OB R)) b; have hassoc' : (Coalgebra.comul.rTensor (OB R)) (Coalgebra.comul (R := R) b) = (TensorProduct.assoc R (OB R) (OB R) (OB R)).symm ((Coalgebra.comul.lTensor (OB R)) (Coalgebra.comul (R := R) b)) := by dsimp only [LinearMap.comp_apply] at hassoc; rw [← hassoc]; simp
  let bT := (bToT R).hom.toLinearMap; let bU := (bToU R).hom.toLinearMap
  refine Eq.trans (b := TensorProduct.map (TensorProduct.map bT bU) bU ((Coalgebra.comul.rTensor (OB R)) (Coalgebra.comul (R := R) b))) ?_ ?_
  · dsimp only [LinearMap.comp_apply]; change TensorProduct.map (obAlgEquivTU R).toLinearMap LinearMap.id (TensorProduct.map LinearMap.id bU (Coalgebra.comul (R := R) b)) = _
    generalize Coalgebra.comul (R := R) b = w; induction w using TensorProduct.inductionOn with | add _ _ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂] | tmul _ _ => rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.rTensor_tmul, TensorProduct.map_tmul]; rfl
  refine Eq.trans (b := (TensorProduct.assoc R (OT R) (OU R) (OU R)).symm (TensorProduct.map bT (TensorProduct.map bU bU ∘ₗ Coalgebra.comul (R := R) (A := OB R)) (Coalgebra.comul (R := R) b))) ?_ ?_
  · rw [hassoc', show TensorProduct.map bT (TensorProduct.map bU bU ∘ₗ Coalgebra.comul (R := R) (A := OB R)) = TensorProduct.map bT (TensorProduct.map bU bU) ∘ₗ Coalgebra.comul.lTensor (OB R) from TensorProduct.ext' fun _ _ ↦ rfl, LinearMap.comp_apply]
    generalize Coalgebra.comul.lTensor (OB R) (Coalgebra.comul (R := R) b) = w; induction w using TensorProduct.inductionOn with | add _ _ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂] | tmul _ v => induction v using TensorProduct.inductionOn with | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂] | tmul _ _ => rfl
  · symm; change TauCeti.Comodule.cofreeCoact R (OU R) (OT R) ((obAlgEquivTU R).toLinearMap b) = _; rw [show (obAlgEquivTU R).toLinearMap b = TensorProduct.map bT bU (Coalgebra.comul (R := R) b) from rfl]
    generalize Coalgebra.comul (R := R) b = w; induction w using TensorProduct.inductionOn with | add _ _ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂] | tmul b₁ b₂ => rw [TensorProduct.map_tmul, TauCeti.Comodule.cofreeCoact_tmul, TensorProduct.map_tmul]; exact congrArg (fun t ↦ (TensorProduct.assoc R (OT R) (OU R) (OU R)).symm (bT b₁ ⊗ₜ[R] t)) (LinearMap.congr_fun (bToU R).hom.toCoalgHom.map_comp_comul b₂).symm

/-- As a right `O(U)`-comodule, `O(B)` is cofree on `O(T)`: `O(B)|_U ≅ O(T) ⊗[R] O(U)`. -/
theorem obResUIsoCofree :
    Nonempty ((resU R).obj (TauCeti.ComoduleCat.of R (OB R) (OB R)) ≅
      (TauCeti.ComoduleCat.cofreeFunctor R (OU R)).obj (ModuleCat.of R (OT R))) :=
  ⟨obResUCofreeIso R⟩

/-- Restricting any cofree `B`-comodule `N ⊗[R] O(B)` to `U` gives a cofree `U`-comodule. -/
theorem resU_cofree_iso_cofree (N : ModuleCat.{u} R) :
    Nonempty ((resU R).obj ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N) ≅
      (TauCeti.ComoduleCat.cofreeFunctor R (OU R)).obj (ModuleCat.of R (N ⊗[R] OT R))) := by
  let e : OB R ≃ₗ[R] OT R ⊗[R] OU R := TauCeti.ComoduleCat.isoToLinearEquiv R (OU R) (obResUCofreeIso R)
  let φ : N ⊗[R] OB R ≃ₗ[R] (N ⊗[R] OT R) ⊗[R] OU R := (LinearEquiv.lTensor N e).trans (TensorProduct.assoc R N (OT R) (OU R)).symm
  refine ⟨TauCeti.ComoduleCat.isoOfLinearEquiv R (OU R) φ (TensorProduct.ext' fun n b ↦ ?_)⟩
  have he := LinearMap.congr_fun (obResUCofreeIso R).hom.map_coact b; dsimp only [LinearMap.comp_apply] at he ⊢
  let wrap : (OT R ⊗[R] OU R) ⊗[R] OU R →ₗ[R] (N ⊗[R] OT R) ⊗[R] OU R ⊗[R] OU R := TensorProduct.map (TensorProduct.assoc R N (OT R) (OU R)).symm.toLinearMap LinearMap.id ∘ₗ (TensorProduct.assoc R N (OT R ⊗[R] OU R) (OU R)).symm.toLinearMap ∘ₗ TensorProduct.mk R N ((OT R ⊗[R] OU R) ⊗[R] OU R) n
  refine Eq.trans (b := wrap (TensorProduct.map e.toLinearMap LinearMap.id (TauCeti.Comodule.coact (R := R) (C := OU R) (M := (resU R).obj (TauCeti.ComoduleCat.of R (OB R) (OB R))) b))) ?_ ?_
  · change TensorProduct.map φ.toLinearMap LinearMap.id (TensorProduct.map LinearMap.id (bToU R).hom.toLinearMap ((TensorProduct.assoc R N (OB R) (OB R)).symm (n ⊗ₜ[R] Coalgebra.comul (R := R) b))) = wrap (TensorProduct.map e.toLinearMap LinearMap.id (TensorProduct.map LinearMap.id (bToU R).hom.toLinearMap (Coalgebra.comul (R := R) b)))
    generalize Coalgebra.comul (R := R) b = w; induction w using TensorProduct.inductionOn with | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂] | tmul _ _ => simp [φ, wrap]
  refine Eq.trans (congrArg wrap he) ?_; symm; change TauCeti.Comodule.cofreeCoact R (OU R) (N ⊗[R] OT R) ((TensorProduct.assoc R N (OT R) (OU R)).symm (n ⊗ₜ[R] e.toLinearMap b)) = wrap (TauCeti.Comodule.cofreeCoact R (OU R) (OT R) (e.toLinearMap b))
  generalize e.toLinearMap b = v; induction v using TensorProduct.inductionOn with | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂] | tmul t u =>
    simp only [TensorProduct.assoc_symm_tmul, TauCeti.Comodule.cofreeCoact_tmul]; generalize Coalgebra.comul (R := R) u = z; induction z using TensorProduct.inductionOn with | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢; rw [h₁, h₂] | tmul _ _ => simp [wrap]

/-- Compatibility of `uGen` with coefficient base change `R → S`. -/
theorem obBaseChangeIso_bToU {S : Type u} [CommRing S] [Algebra R S] :
    (bToU S).hom ((obBaseChangeIso (R := R) S).hom.hom ((1 : S) ⊗ₜ[R] borelEntry R 0 1)) =
      uGen S := by
  have h := congrArg (fun f ↦ f.hom ((1 : S) ⊗ₜ[R] matEntry R 0 1)) (TauCeti.CommHopfAlgCat.baseChangeMap_comp_baseChangeIsoOfEqQuotient_hom (TauCeti.GeneralLinear.Borel.definingHopfIdeal R) (TauCeti.GeneralLinear.Borel.definingHopfIdeal S) rfl rfl (ogl2BaseChangeIso S) (TauCeti.GeneralLinear.UpperTriangular.map_baseChangeHopfIdeal_definingHopfIdeal R S) (gl2ToB R) (gl2ToB S) (by simp [gl2ToB, TauCeti.GeneralLinear.UpperTriangular.coordinateMap_def]) (by simp [gl2ToB, TauCeti.GeneralLinear.UpperTriangular.coordinateMap_def]))
  change (obBaseChangeIso (R := R) S).hom.hom ((TauCeti.CommHopfAlgCat.baseChangeMap (gl2ToB R)).hom ((1 : S) ⊗ₜ[R] matEntry R 0 1)) = (gl2ToB S).hom ((ogl2BaseChangeIso S).hom.hom ((1 : S) ⊗ₜ[R] matEntry R 0 1)) at h
  rw [TauCeti.CommHopfAlgCat.baseChangeMap_apply_tmul, matEntry, TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_genericMatrix] at h
  change (obBaseChangeIso (R := R) S).hom.hom ((1 : S) ⊗ₜ[R] borelEntry R 0 1) = borelEntry S 0 1 at h; rw [h]; rfl
