module

public import Lib.General.Groups.RationalGL2.MatrixDetQuotientHelper3
public import Lib.General.Groups.RationalGL2.MatrixGoodFiltration
import Lib.General.Groups.RationalGL2.GL2DualityIsos
import Lib.General.Groups.RationalGL2.GoodFiltrationAny
import Lib.General.Groups.RationalGL2.NablaSymPow
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Helper part 4 for `MatrixDetQuotient`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace MatrixDetQuotientHelper

universe u

section

variable (k : Type u) [Field k]

lemma hasGoodFiltration_detPowModule (m : ℤ) : HasGoodFiltration k (detPowModule k m) := by
  obtain ⟨e1⟩ := nablaWeight_iso_symPow_det k 0 m
  let e : detPowModule k m ≅ nablaWeight k m (m + (0 : ℤ)) :=
    (tensorLidIso k (detPowModule k m)).symm ≪≫
      tensorMapIso k (symPowStdZeroIso k).symm (Iso.refl _) ≪≫ e1.symm
  exact HasGoodFiltration.nabla m (m + (0 : ℤ)) (by omega) e

lemma hasGoodFiltration_symPowStdDual (d : ℕ) : HasGoodFiltration k (symPowStdDual k d) := by
  obtain ⟨e1⟩ := symPowStdDual_iso_symPowStd_detPow k d
  exact hasGoodFiltration_of_iso e1
    (hasGoodFiltration_tensor_any k (hasGoodFiltration_symPowStd k d) (hasGoodFiltration_detPowModule k (-(d : ℤ))))

noncomputable def projSymAlg {M : Type u} [AddCommGroup M] [Module k M]
    (b : Module.Basis (Fin 2) k M) (d : ℕ) :
    SymmetricAlgebra k M →ₗ[k] TauCeti.SymmetricAlgebra.homogeneousSubmodule k M d :=
  let e := SymmetricAlgebra.equivMvPolynomial b
  { toFun := fun x ↦ ⟨e.symm (MvPolynomial.homogeneousComponent d (e x)), by
      have hq : MvPolynomial.homogeneousComponent d (e x) ∈
          Submodule.map e.toLinearMap (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M d) := by
        rw [TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial k M b d,
          MvPolynomial.mem_homogeneousSubmodule]
        exact MvPolynomial.homogeneousComponent_isHomogeneous d (e x)
      obtain ⟨y, hy, hyq⟩ := hq
      rw [← e.injective (hyq.trans (e.apply_symm_apply _).symm)]; exact hy⟩
    map_add' := fun x y ↦ Subtype.ext (by simp)
    map_smul' := fun r x ↦ Subtype.ext (by simp) }

lemma projSymAlg_mem {M : Type u} [AddCommGroup M] [Module k M]
    (b : Module.Basis (Fin 2) k M) (d : ℕ) (x : TauCeti.SymmetricAlgebra.homogeneousSubmodule k M d) :
    projSymAlg k b d x.1 = x := by
  apply Subtype.ext
  have hx : SymmetricAlgebra.equivMvPolynomial b x.1 ∈ MvPolynomial.homogeneousSubmodule (Fin 2) k d := by
    rw [← TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial k M b d]
    exact ⟨x.1, x.2, rfl⟩
  change (SymmetricAlgebra.equivMvPolynomial b).symm (MvPolynomial.homogeneousComponent d _) = x.1
  rw [MvPolynomial.homogeneousComponent_eq_self ((MvPolynomial.mem_homogeneousSubmodule d _).mp hx),
    AlgEquiv.symm_apply_apply]

noncomputable def segreAlgOne :
    matrixCoordRing k 1 →ₐ[k] (SymmetricAlgebra k (Std k) ⊗[k] SymmetricAlgebra k (StdDual k)) :=
  MvPolynomial.aeval fun ⟨_, a, b⟩ ↦
    SymmetricAlgebra.ι k (Std k) (Pi.basisFun k (Fin 2) a) ⊗ₜ[k]
      SymmetricAlgebra.ι k (StdDual k) ((Pi.basisFun k (Fin 2)).dualBasis b)

lemma tensorCombine_mul {A B C : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [CommRing C] [Algebra k C] (x₁ x₂ : A ⊗[k] C) (y₁ y₂ : B ⊗[k] C) :
    TauCeti.Comodule.tensorCombine (R := k) (C := C) ((x₁ * x₂) ⊗ₜ[k] (y₁ * y₂)) =
      TauCeti.Comodule.tensorCombine (R := k) (C := C) (x₁ ⊗ₜ[k] y₁) *
        TauCeti.Comodule.tensorCombine (R := k) (C := C) (x₂ ⊗ₜ[k] y₂) := by
  induction x₁ using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [add_mul, TensorProduct.add_tmul, map_add, ha, hb]
  | tmul a₁ c₁ => induction x₂ using TensorProduct.inductionOn with
    | add _ _ ha hb => simp only [mul_add, TensorProduct.add_tmul, map_add, ha, hb]
    | tmul a₂ c₂ => induction y₁ using TensorProduct.inductionOn with
      | add _ _ ha hb => simp only [add_mul, TensorProduct.tmul_add, map_add, ha, hb]
      | tmul b₁ d₁ => induction y₂ using TensorProduct.inductionOn with
        | add _ _ ha hb => simp only [mul_add, TensorProduct.tmul_add, map_add, ha, hb]
        | tmul b₂ d₂ =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, TauCeti.Comodule.tensorCombine_tmul_tmul]
          congr 1; ring

lemma segreDegOne_val (d : ℕ) (p : matrixCoordDegObj k 1 d) :
    TensorProduct.map
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Std k) d).subtype
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (StdDual k) d).subtype
        (TensorProduct.map (projSymAlg k (Pi.basisFun k (Fin 2)) d)
          (projSymAlg k (Pi.basisFun k (Fin 2)).dualBasis d) (segreAlgOne k p.1)) =
      segreAlgOne k p.1 := by
  let bS := Pi.basisFun k (Fin 2); let bD := bS.dualBasis
  let pS := projSymAlg k bS d
  let pD := projSymAlg k bD d
  let iS := (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Std k) d).subtype
  let iD := (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (StdDual k) d).subtype
  have hpi : (TensorProduct.map pS pD).comp (TensorProduct.map iS iD) = LinearMap.id :=
    TensorProduct.ext' fun x y ↦ by
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
      congr 1
      · exact projSymAlg_mem k bS d x
      · exact projSymAlg_mem k bD d y
  have hmon (s : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ) (c : k) :
      segreAlgOne k (MvPolynomial.monomial s c) ∈
        LinearMap.range (TensorProduct.map
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Std k) s.degree).subtype
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (StdDual k) s.degree).subtype) := by
    induction s using Finsupp.induction with
    | zero =>
      refine ⟨⟨algebraMap k _ c, by
          simp only [Finsupp.degree_apply, Finsupp.support_zero, Finset.sum_empty, Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ c (SetLike.one_mem_graded _)⟩ ⊗ₜ[k]
        ⟨1, by
          simp only [Finsupp.degree_apply, Finsupp.support_zero, Finset.sum_empty]
          exact SetLike.one_mem_graded _⟩, ?_⟩
      simp [Algebra.TensorProduct.algebraMap_apply]
    | single_add v m s hvs hm ih =>
      obtain ⟨u, hu⟩ := ih
      have hd_add : (Finsupp.single v m + s).degree = m + s.degree := by
        rw [Finsupp.degree_eq_weight_one, map_add, ← Finsupp.degree_eq_weight_one, Finsupp.degree_single]
      have hstep (n : ℕ) (z : SymmetricAlgebra k (Std k) ⊗[k] SymmetricAlgebra k (StdDual k))
          (hz : z ∈ LinearMap.range (TensorProduct.map
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Std k) n).subtype
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (StdDual k) n).subtype)) :
          (segreAlgOne k (MvPolynomial.X v) ^ m) * z ∈ LinearMap.range (TensorProduct.map
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Std k) (m + n)).subtype
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (StdDual k) (m + n)).subtype) := by
        obtain ⟨w, rfl⟩ := hz
        induction w using TensorProduct.inductionOn with
        | add _ _ ha hb => rw [map_add, mul_add]; exact Submodule.add_mem _ ha hb
        | tmul a b =>
          rcases v with ⟨_, a₀, b₀⟩
          simp only [segreAlgOne, MvPolynomial.aeval_X, Algebra.TensorProduct.tmul_pow,
            TensorProduct.map_tmul, Submodule.subtype_apply, Algebra.TensorProduct.tmul_mul_tmul]
          have hpowS : SymmetricAlgebra.ι k (Std k) (bS a₀) ^ m ∈
              TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Std k) m := by
            simpa [smul_eq_mul] using
              SetLike.pow_mem_graded m (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Std k) (bS a₀))
          have hpowD : SymmetricAlgebra.ι k (StdDual k) (bD b₀) ^ m ∈
              TauCeti.SymmetricAlgebra.homogeneousSubmodule k (StdDual k) m := by
            simpa [smul_eq_mul] using
              SetLike.pow_mem_graded m (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k (StdDual k) (bD b₀))
          exact ⟨⟨_, SetLike.mul_mem_graded hpowS a.2⟩ ⊗ₜ[k] ⟨_, SetLike.mul_mem_graded hpowD b.2⟩, rfl⟩
      rw [hd_add, MvPolynomial.monomial_eq,
        Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      simp only [Finsupp.prod_single_index, pow_zero]
      rw [mul_left_comm, map_mul, map_pow, ← MvPolynomial.monomial_eq]
      exact hstep s.degree _ ⟨u, hu⟩
  have hp_sum : segreAlgOne k p.1 = ∑ s ∈ p.1.support, segreAlgOne k (MvPolynomial.monomial s (p.1.coeff s)) := by
    conv_lhs => rw [(p.1 : matrixCoordRing k 1).as_sum]; rw [map_sum]
  have hmem : segreAlgOne k p.1 ∈ LinearMap.range (TensorProduct.map iS iD) := by
    rw [hp_sum]; refine Submodule.sum_mem _ fun s hs ↦ ?_
    have hsdeg : s.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact (MvPolynomial.mem_homogeneousSubmodule d p.1).mp p.2 (MvPolynomial.mem_support_iff.mp hs)
    have hmon' := hmon s (p.1.coeff s)
    rw [hsdeg] at hmon'
    exact hmon'
  obtain ⟨u, hu⟩ := hmem
  change (TensorProduct.map iS iD).comp (TensorProduct.map pS pD) (segreAlgOne k p.1) = segreAlgOne k p.1
  rw [← hu, ← LinearMap.comp_apply, LinearMap.comp_assoc, hpi, LinearMap.comp_id]

noncomputable def projSymPow {M : Type u} [AddCommGroup M] [Module k M]
    (hM : TauCeti.Comodule k (OGL2 k) M) (b : Module.Basis (Fin 2) k M) (d : ℕ) :
    letI := hM; letI := TauCeti.Comodule.symmetricAlgebra k (OGL2 k) M
    SymmetricAlgebra k M →ₗ[k] TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) M d :=
  letI := hM; letI := TauCeti.Comodule.symmetricAlgebra k (OGL2 k) M
  { toFun := fun x ↦ ⟨(projSymAlg k b d x).1,
      TauCeti.Comodule.mem_symmetricPowerSubcomodule.mpr (projSymAlg k b d x).2⟩
    map_add' := fun x y ↦ Subtype.ext (by simp)
    map_smul' := fun r x ↦ Subtype.ext (by simp) }

lemma projSymPow_mem {M : Type u} [AddCommGroup M] [Module k M]
    (hM : TauCeti.Comodule k (OGL2 k) M) (b : Module.Basis (Fin 2) k M) (d : ℕ)
    (x : TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) M d) :
    projSymPow k hM b d x.1 = x := by
  let _ := hM; let _ := TauCeti.Comodule.symmetricAlgebra k (OGL2 k) M
  apply Subtype.ext
  change (projSymAlg k b d x.1).1 = x.1
  exact congrArg Subtype.val (projSymAlg_mem k b d ⟨x.1, TauCeti.Comodule.mem_symmetricPowerSubcomodule.mp x.2⟩)

lemma comp_projSymPow {M : Type u} [AddCommGroup M] [Module k M]
    (hM : TauCeti.Comodule k (OGL2 k) M) (b : Module.Basis (Fin 2) k M) (d : ℕ) :
    letI := hM; letI := TauCeti.Comodule.symmetricAlgebra k (OGL2 k) M
    (SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) M d)).comp
        (projSymPow k hM b d) =
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule k M d).subtype.comp (projSymAlg k b d) := by
  ext x; rfl

lemma segreAlgOne_coact (q : matrixCoordRing k 1) :
    let _ := stdComodule k
    let _ := stdDualComodule k
    let _ := TauCeti.Comodule.symmetricAlgebra k (OGL2 k) (Std k)
    let _ := TauCeti.Comodule.symmetricAlgebra k (OGL2 k) (StdDual k)
    let _ := TauCeti.Comodule.tensor k (OGL2 k) (SymmetricAlgebra k (Std k)) (SymmetricAlgebra k (StdDual k))
    TensorProduct.map (segreAlgOne k).toLinearMap (LinearMap.id : OGL2 k →ₗ[k] OGL2 k)
        (matrixCoordCoactAlgHom k k 1 q) =
      TauCeti.Comodule.coact (R := k) (C := OGL2 k)
        (M := SymmetricAlgebra k (Std k) ⊗[k] SymmetricAlgebra k (StdDual k)) (segreAlgOne k q) := by
  let _ := stdComodule k; let _ := stdDualComodule k
  let _ := TauCeti.Comodule.symmetricAlgebra k (OGL2 k) (Std k)
  let _ := TauCeti.Comodule.symmetricAlgebra k (OGL2 k) (StdDual k)
  let _ := TauCeti.Comodule.tensor k (OGL2 k) (SymmetricAlgebra k (Std k)) (SymmetricAlgebra k (StdDual k))
  let bS := Pi.basisFun k (Fin 2); let bD := bS.dualBasis
  induction q using MvPolynomial.induction_on with
  | C r =>
    rw [matrixCoordCoactAlgHom_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    simp_rw [Algebra.algebraMap_eq_smul_one]
    rw [← TensorProduct.smul_tmul', map_smul, map_smul, TensorProduct.map_tmul,
      AlgHom.toLinearMap_apply, map_one, LinearMap.id_apply, Algebra.TensorProduct.one_def]
    erw [TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul]
    congr 1
    erw [TauCeti.Comodule.symmetricAlgebra_coact, TauCeti.Comodule.symmetricAlgebra_coact]
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_one, map_one,
      Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def,
      TauCeti.Comodule.tensorCombine_tmul_tmul, mul_one, ← Algebra.TensorProduct.one_def]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X q₀ v hq =>
    have hmul_co (u w : SymmetricAlgebra k (Std k) ⊗[k] SymmetricAlgebra k (StdDual k)) :
        TauCeti.Comodule.coact (R := k) (C := OGL2 k) (u * w) =
          TauCeti.Comodule.coact (R := k) (C := OGL2 k) u *
            TauCeti.Comodule.coact (R := k) (C := OGL2 k) w := by
      induction u using TensorProduct.inductionOn with
      | add _ _ ha hb => simp only [add_mul, map_add, ha, hb]
      | tmul u₁ u₂ => induction w using TensorProduct.inductionOn with
        | add _ _ ha hb => simp only [mul_add, map_add, ha, hb]
        | tmul w₁ w₂ =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, TauCeti.Comodule.tensor_coact,
            TauCeti.Comodule.tensorCoact_tmul, TauCeti.Comodule.symmetricAlgebra_coact,
            AlgHom.toLinearMap_apply, map_mul]
          exact tensorCombine_mul k _ _ _ _
    let φS := Algebra.TensorProduct.map (segreAlgOne k) (AlgHom.id k (OGL2 k))
    have hAlg : TensorProduct.map (segreAlgOne k).toLinearMap (LinearMap.id : OGL2 k →ₗ[k] OGL2 k) =
        φS.toLinearMap :=
      (Algebra.TensorProduct.toLinearMap_map (segreAlgOne k) (AlgHom.id k (OGL2 k))).symm
    rw [map_mul, hAlg]
    change φS (matrixCoordCoactAlgHom k k 1 q₀ * matrixCoordCoactAlgHom k k 1 (MvPolynomial.X v)) = _
    rw [map_mul, ← AlgHom.toLinearMap_apply, ← hAlg, hq]
    conv_rhs => rw [map_mul, hmul_co]
    congr 1; rcases v with ⟨i, a, b⟩; fin_cases i
    rw [matrixCoordCoactAlgHom_X, map_sum]
    simp only [segreAlgOne, MvPolynomial.aeval_X, TauCeti.Comodule.tensor_coact,
      TauCeti.Comodule.tensorCoact_tmul, TauCeti.Comodule.symmetricAlgebra_coact,
      AlgHom.toLinearMap_apply, TauCeti.Comodule.symmetricAlgebraCoact_ι]
    have hcoS (idx : Fin 2) : TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := Std k) (bS idx) =
        ∑ p : Fin 2, bS p ⊗ₜ[k] matEntry k p idx := by
      rw [TauCeti.GeneralLinear.standardComodule_coact]
      simp [bS, matEntry, TauCeti.GeneralLinear.genericMatrix_apply]
    have hcoD : TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := StdDual k) (bD b) =
        ∑ q : Fin 2, bD q ⊗ₜ[k] HopfAlgebra.antipode k (matEntry k b q) := by
      rw [TauCeti.Comodule.dual_coact, TauCeti.Comodule.dualCoact_eq_sum bS (bD b)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hmc : TauCeti.Comodule.matrixCoefficient (R := k) (C := OGL2 k) (M := Std k) (bD b) (bS q) =
          matEntry k b q := by
        rw [TauCeti.Comodule.matrixCoefficient_def, hcoS q, map_sum]
        fin_cases b <;> simp [bD]
      rw [hmc]
    rw [hcoS a, hcoD, map_sum, map_sum, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [TensorProduct.tmul_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by
      simp [φS, segreAlgOne, bS, bD, TauCeti.Comodule.tensorCombine_tmul_tmul]

noncomputable def segreDegOneHom (d : ℕ) :
    matrixCoordDegObj k 1 d ⟶ tensorGL2 k (symPowStd k d) (symPowStdDual k d) :=
  let _ := stdComodule k; let _ := stdDualComodule k
  let _ := TauCeti.Comodule.symmetricAlgebra k (OGL2 k) (Std k)
  let _ := TauCeti.Comodule.symmetricAlgebra k (OGL2 k) (StdDual k)
  let _ := TauCeti.Comodule.tensor k (OGL2 k) (SymmetricAlgebra k (Std k)) (SymmetricAlgebra k (StdDual k))
  let _ := (symPowStd k d).instComodule; let _ := (symPowStdDual k d).instComodule
  let _ := TauCeti.Comodule.tensor k (OGL2 k) (symPowStd k d) (symPowStdDual k d)
  let bS := Pi.basisFun k (Fin 2); let bD := bS.dualBasis
  let pS : SymmetricAlgebra k (Std k) →ₗ[k] symPowStd k d := projSymPow k (stdComodule k) bS d
  let pD : SymmetricAlgebra k (StdDual k) →ₗ[k] symPowStdDual k d := projSymPow k (stdDualComodule k) bD d
  let iS : symPowStd k d →ₗ[k] SymmetricAlgebra k (Std k) :=
    SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) (Std k) d)
  let iD : symPowStdDual k d →ₗ[k] SymmetricAlgebra k (StdDual k) :=
    SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) (StdDual k) d)
  let fLin : matrixCoordDegObj k 1 d →ₗ[k] tensorGL2 k (symPowStd k d) (symPowStdDual k d) :=
    (TensorProduct.map pS pD).comp
      ((segreAlgOne k).toLinearMap.comp (SMulMemClass.subtype (matrixCoordDegSubcomodule k k 1 d)))
  have hpi : (TensorProduct.map pS pD).comp (TensorProduct.map iS iD) = LinearMap.id :=
    TensorProduct.ext' fun x y ↦ by
      rw [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
      congr 1
      · exact projSymPow_mem k (stdComodule k) bS d x
      · exact projSymPow_mem k (stdDualComodule k) bD d y
  have hval (p : matrixCoordDegObj k 1 d) : TensorProduct.map iS iD (fLin p) = segreAlgOne k p.1 := by
    change (TensorProduct.map iS iD).comp (TensorProduct.map pS pD) (segreAlgOne k p.1) = segreAlgOne k p.1
    rw [← TensorProduct.map_comp]
    have hcompS : iS.comp pS = (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Std k) d).subtype.comp
        (projSymAlg k bS d) := comp_projSymPow k (stdComodule k) bS d
    have hcompD : iD.comp pD = (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (StdDual k) d).subtype.comp
        (projSymAlg k bD d) := comp_projSymPow k (stdDualComodule k) bD d
    rw [hcompS, hcompD, TensorProduct.map_comp, LinearMap.comp_apply]
    exact segreDegOne_val k d p
  { toLinearMap := fLin
    map_coact := LinearMap.ext fun p ↦ by
      apply Module.Flat.rTensor_preserves_injective_linearMap (TensorProduct.map iS iD)
        (Function.LeftInverse.injective (LinearMap.congr_fun hpi))
      let iSHom : TauCeti.Comodule.Hom k (OGL2 k) (symPowStd k d) (SymmetricAlgebra k (Std k)) :=
        { toLinearMap := iS
          map_coact := by ext y; erw [← LinearMap.comp_apply, TauCeti.Subcomodule.subtype_rTensor_coact]; rfl }
      let iDHom : TauCeti.Comodule.Hom k (OGL2 k) (symPowStdDual k d) (SymmetricAlgebra k (StdDual k)) :=
        { toLinearMap := iD
          map_coact := by ext y; erw [← LinearMap.comp_apply, TauCeti.Subcomodule.subtype_rTensor_coact]; rfl }
      have hsub (z : tensorGL2 k (symPowStd k d) (symPowStdDual k d)) :
          (TensorProduct.map iS iD).rTensor (OGL2 k)
            (TauCeti.Comodule.coact (R := k) (C := OGL2 k)
              (M := tensorGL2 k (symPowStd k d) (symPowStdDual k d)) z) =
          TauCeti.Comodule.coact (R := k) (C := OGL2 k)
            (M := SymmetricAlgebra k (Std k) ⊗[k] SymmetricAlgebra k (StdDual k))
            (TensorProduct.map iS iD z) :=
        (TauCeti.Comodule.Hom.tensorMap iSHom iDHom).map_coact_apply z
      let sub := SMulMemClass.subtype (matrixCoordDegSubcomodule k k 1 d)
      have hco_p : sub.rTensor (OGL2 k)
          (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := matrixCoordDegObj k 1 d) p) =
          matrixCoordCoactAlgHom k k 1 p.1 := by erw [TauCeti.Subcomodule.subtype_rTensor_coact]; rfl
      have hcomp_f : (TensorProduct.map iS iD).comp fLin =
          ((segreAlgOne k).toLinearMap : matrixCoordExtObj k k 1 →ₗ[k] _).comp sub :=
        LinearMap.ext fun q ↦ hval q
      have hL : (TensorProduct.map iS iD).rTensor (OGL2 k)
          ((TensorProduct.map fLin (LinearMap.id : OGL2 k →ₗ[k] OGL2 k))
            (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := matrixCoordDegObj k 1 d) p)) =
          TensorProduct.map (segreAlgOne k).toLinearMap (LinearMap.id : OGL2 k →ₗ[k] OGL2 k)
            (matrixCoordCoactAlgHom k k 1 p.1) := by
        erw [LinearMap.rTensor_def, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
          hcomp_f, TensorProduct.map_comp, LinearMap.comp_apply, ← LinearMap.rTensor_def, hco_p]
      change (TensorProduct.map iS iD).rTensor (OGL2 k)
          ((TensorProduct.map fLin (LinearMap.id : OGL2 k →ₗ[k] OGL2 k))
            (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := matrixCoordDegObj k 1 d) p)) =
        (TensorProduct.map iS iD).rTensor (OGL2 k)
          (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := tensorGL2 k (symPowStd k d) (symPowStdDual k d)) (fLin p))
      rw [hL, hsub, hval]
      exact segreAlgOne_coact k p.1 }

end

end MatrixDetQuotientHelper

end RationalGL2
