module

public import Lib.General.Groups.RationalGL2.MatrixGoodFiltrationHelper1
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Helper part 2 for `MatrixGoodFiltration`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace MatrixGoodFiltrationHelper

universe u

section

variable (R : Type u) [CommRing R]

lemma segreAlg_coact (p : matrixCoordRing R 1) :
    let _ := stdComodule R; let _ := stdDualComodule R
    let _ := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
    let _ := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (StdDual R)
    let _ := TauCeti.Comodule.tensor R (OGL2 R) (SymmetricAlgebra R (Std R)) (SymmetricAlgebra R (StdDual R))
    TensorProduct.map (segreAlg R).toLinearMap (LinearMap.id : OGL2 R →ₗ[R] OGL2 R)
      (matrixCoordCoactAlgHom R R 1 p) =
    TauCeti.Comodule.coact (R := R) (C := OGL2 R)
      (M := SymmetricAlgebra R (Std R) ⊗[R] SymmetricAlgebra R (StdDual R)) (segreAlg R p) := by
  let _ := stdComodule R; let _ := stdDualComodule R
  let _ := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
  let _ := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (StdDual R)
  let _ := TauCeti.Comodule.tensor R (OGL2 R) (SymmetricAlgebra R (Std R)) (SymmetricAlgebra R (StdDual R))
  let bS := Pi.basisFun R (Fin 2); let bD := bS.dualBasis
  dsimp only
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hCr : MvPolynomial.C r = r • (1 : matrixCoordRing R 1) := by rw [Algebra.smul_def, mul_one]; rfl
    rw [matrixCoordCoactAlgHom_C, hCr, TensorProduct.smul_tmul, map_smul, TensorProduct.map_tmul,
      LinearMap.id_apply, map_smul, TensorProduct.tmul_smul]
    congr 1
    change (segreAlg R 1) ⊗ₜ[R] (1 : OGL2 R) = TauCeti.Comodule.coact (segreAlg R 1)
    rw [map_one, TauCeti.Comodule.tensor_coact, Algebra.TensorProduct.one_def, TauCeti.Comodule.tensorCoact_tmul,
      TauCeti.Comodule.symmetricAlgebra_coact, TauCeti.Comodule.symmetricAlgebra_coact,
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_one, map_one,
      Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def, TauCeti.Comodule.tensorCombine_tmul_tmul, mul_one]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X q v hq =>
    have hmul_co (u w : SymmetricAlgebra R (Std R) ⊗[R] SymmetricAlgebra R (StdDual R)) :
        TauCeti.Comodule.coact (R := R) (C := OGL2 R) (u * w) =
          TauCeti.Comodule.coact (R := R) (C := OGL2 R) u * TauCeti.Comodule.coact (R := R) (C := OGL2 R) w := by
      induction u using TensorProduct.inductionOn with
      | add _ _ ha hb => simp only [add_mul, map_add, ha, hb]
      | tmul u₁ u₂ => induction w using TensorProduct.inductionOn with
        | add _ _ ha hb => simp only [mul_add, map_add, ha, hb]
        | tmul w₁ w₂ =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, TauCeti.Comodule.tensor_coact,
            TauCeti.Comodule.tensorCoact_tmul, TauCeti.Comodule.symmetricAlgebra_coact,
            AlgHom.toLinearMap_apply, map_mul]
          exact tensorCombine_mul R _ _ _ _
    let φS := Algebra.TensorProduct.map (segreAlg R) (AlgHom.id R (OGL2 R))
    have hAlg : TensorProduct.map (segreAlg R).toLinearMap (LinearMap.id : OGL2 R →ₗ[R] OGL2 R) = φS.toLinearMap :=
      (Algebra.TensorProduct.toLinearMap_map (segreAlg R) (AlgHom.id R (OGL2 R))).symm
    rw [map_mul, map_mul (segreAlg R), hAlg]
    change φS (matrixCoordCoactAlgHom R R 1 q * matrixCoordCoactAlgHom R R 1 (MvPolynomial.X v)) = _
    rw [map_mul, ← AlgHom.toLinearMap_apply, ← hAlg, hq, hmul_co]
    congr 1; rcases v with ⟨i, a, b⟩; fin_cases i
    rw [matrixCoordCoactAlgHom_X, map_sum]
    simp only [segreAlg, MvPolynomial.aeval_X, TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul,
      TauCeti.Comodule.symmetricAlgebra_coact, AlgHom.toLinearMap_apply, TauCeti.Comodule.symmetricAlgebraCoact_ι]
    have hcoS (k : Fin 2) : TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := Std R) (bS k) =
        ∑ p : Fin 2, bS p ⊗ₜ[R] matEntry R p k := by
      rw [TauCeti.GeneralLinear.standardComodule_coact]
      simp [bS, matEntry, TauCeti.GeneralLinear.genericMatrix_apply]
    have hcoD : TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := StdDual R) (bD b) =
        ∑ q : Fin 2, bD q ⊗ₜ[R] HopfAlgebra.antipode R (matEntry R b q) := by
      rw [TauCeti.Comodule.dual_coact, TauCeti.Comodule.dualCoact_eq_sum bS (bD b)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hmc : TauCeti.Comodule.matrixCoefficient (R := R) (C := OGL2 R) (M := Std R) (bD b) (bS q) = matEntry R b q := by
        rw [TauCeti.Comodule.matrixCoefficient_def, hcoS q, map_sum]; fin_cases b <;> simp [bD]
      rw [hmc]
    rw [hcoS a, hcoD, map_sum, map_sum, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [TensorProduct.tmul_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by
      simp only [φS, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, segreAlg, MvPolynomial.aeval_X,
        LinearMap.rTensor_tmul, TauCeti.Comodule.tensorCombine_tmul_tmul]; rfl

noncomputable def segreDegHom (d : ℕ) :
    matrixCoordDegObj R 1 d ⟶ tensorGL2 R (symPowStd R d) (symPowStdDual R d) :=
  let _ := stdComodule R; let _ := stdDualComodule R
  let _ := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
  let _ := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (StdDual R)
  let _ := TauCeti.Comodule.tensor R (OGL2 R) (SymmetricAlgebra R (Std R)) (SymmetricAlgebra R (StdDual R))
  let bS := Pi.basisFun R (Fin 2); let bD := bS.dualBasis
  let pS : SymmetricAlgebra R (Std R) →ₗ[R] symPowStd R d := projSym R (stdComodule R) bS d
  let pD : SymmetricAlgebra R (StdDual R) →ₗ[R] symPowStdDual R d := projSym R (stdDualComodule R) bD d
  let iS : symPowStd R d →ₗ[R] SymmetricAlgebra R (Std R) :=
    SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) d)
  let iD : symPowStdDual R d →ₗ[R] SymmetricAlgebra R (StdDual R) :=
    SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (StdDual R) d)
  let fLin : matrixCoordDegObj R 1 d →ₗ[R] tensorGL2 R (symPowStd R d) (symPowStdDual R d) :=
    (TensorProduct.map pS pD).comp ((segreAlg R).toLinearMap.comp (SMulMemClass.subtype (matrixCoordDegSubcomodule R R 1 d)))
  have hpi : (TensorProduct.map pS pD).comp (TensorProduct.map iS iD) = LinearMap.id :=
    TensorProduct.ext' fun x y ↦ by
      rw [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
      congr 1
      · exact projSym_mem R (stdComodule R) bS d x
      · exact projSym_mem R (stdDualComodule R) bD d y
  have hf_val (p : matrixCoordDegObj R 1 d) : TensorProduct.map iS iD (fLin p) = segreAlg R p.1 := by
    have hmon (s : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ) (c : R) :
        segreAlg R (MvPolynomial.monomial s c) ∈
          LinearMap.range (TensorProduct.map (SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) s.degree))
            (SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (StdDual R) s.degree))) := by
      induction s using Finsupp.induction with
      | zero =>
        refine ⟨⟨algebraMap R _ c, TauCeti.Comodule.mem_symmetricPowerSubcomodule.mpr (by
            simp only [Finsupp.degree_apply, Finsupp.support_zero, Finset.sum_empty, Algebra.algebraMap_eq_smul_one]
            exact Submodule.smul_mem _ c (SetLike.one_mem_graded _ :
              (1 : SymmetricAlgebra R (Std R)) ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Std R) 0))⟩ ⊗ₜ[R]
          ⟨1, TauCeti.Comodule.mem_symmetricPowerSubcomodule.mpr (by
            simp only [Finsupp.degree_apply, Finsupp.support_zero, Finset.sum_empty]
            exact (SetLike.one_mem_graded _ :
              (1 : SymmetricAlgebra R (StdDual R)) ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R (StdDual R) 0))⟩, ?_⟩
        simp [Algebra.TensorProduct.algebraMap_apply]
      | single_add v k s hvs hk ih =>
        obtain ⟨u, hu⟩ := ih
        have hd_add : (Finsupp.single v k + s).degree = k + s.degree := by
          rw [Finsupp.degree_eq_weight_one, map_add, ← Finsupp.degree_eq_weight_one, Finsupp.degree_single]
        have hstep (n : ℕ) (z : SymmetricAlgebra R (Std R) ⊗[R] SymmetricAlgebra R (StdDual R))
            (hz : z ∈ LinearMap.range (TensorProduct.map
              (SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) n))
              (SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (StdDual R) n)))) :
            (segreAlg R (MvPolynomial.X v) ^ k) * z ∈ LinearMap.range (TensorProduct.map
              (SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) (k + n)))
              (SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (StdDual R) (k + n)))) := by
          obtain ⟨w, rfl⟩ := hz
          induction w using TensorProduct.inductionOn with
          | add _ _ ha hb => rw [map_add, mul_add]; exact Submodule.add_mem _ ha hb
          | tmul a b =>
            rcases v with ⟨_, a₀, b₀⟩
            simp only [segreAlg, MvPolynomial.aeval_X, Algebra.TensorProduct.tmul_pow,
              TensorProduct.map_tmul, SMulMemClass.subtype_apply, Algebra.TensorProduct.tmul_mul_tmul]
            have hpowS : SymmetricAlgebra.ι R (Std R) (bS a₀) ^ k ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Std R) k := by
              simpa [smul_eq_mul] using SetLike.pow_mem_graded k (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (Std R) (bS a₀))
            have hpowD : SymmetricAlgebra.ι R (StdDual R) (bD b₀) ^ k ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R (StdDual R) k := by
              simpa [smul_eq_mul] using SetLike.pow_mem_graded k (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (StdDual R) (bD b₀))
            exact ⟨⟨_, TauCeti.Comodule.mem_symmetricPowerSubcomodule.mpr
                (SetLike.mul_mem_graded hpowS (TauCeti.Comodule.mem_symmetricPowerSubcomodule.mp a.2))⟩ ⊗ₜ[R]
              ⟨_, TauCeti.Comodule.mem_symmetricPowerSubcomodule.mpr
                (SetLike.mul_mem_graded hpowD (TauCeti.Comodule.mem_symmetricPowerSubcomodule.mp b.2))⟩, rfl⟩
        have hsingle : (Finsupp.single v k).prod (fun x e ↦ (MvPolynomial.X x : matrixCoordRing R 1) ^ e) =
            MvPolynomial.X v ^ k := Finsupp.prod_single_index (pow_zero _)
        rw [hd_add, MvPolynomial.monomial_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          hsingle, mul_left_comm, map_mul, map_pow, ← MvPolynomial.monomial_eq]
        exact hstep s.degree _ ⟨u, hu⟩
    have hp_sum : segreAlg R p.1 = ∑ s ∈ p.1.support, segreAlg R (MvPolynomial.monomial s (p.1.coeff s)) := by
      conv_lhs => rw [(p.1 : matrixCoordRing R 1).as_sum]; rw [map_sum]
    have hmem : segreAlg R p.1 ∈ LinearMap.range (TensorProduct.map iS iD) := by
      rw [hp_sum]; refine Submodule.sum_mem _ fun s hs ↦ ?_
      have hsdeg : s.degree = d := by
        rw [Finsupp.degree_eq_weight_one]
        exact (MvPolynomial.mem_homogeneousSubmodule d p.1).mp p.2 (MvPolynomial.mem_support_iff.mp hs)
      have hmon' := hmon s (p.1.coeff s)
      rw [hsdeg] at hmon'
      exact hmon'
    obtain ⟨u, hu⟩ := hmem
    change (TensorProduct.map iS iD).comp (TensorProduct.map pS pD) (segreAlg R p.1) = segreAlg R p.1
    rw [← hu, ← LinearMap.comp_apply, LinearMap.comp_assoc, hpi, LinearMap.comp_id]
  { toLinearMap := fLin
    map_coact := LinearMap.ext fun p ↦ by
      let iSD : tensorGL2 R (symPowStd R d) (symPowStdDual R d) →ₗ[R]
          SymmetricAlgebra R (Std R) ⊗[R] SymmetricAlgebra R (StdDual R) :=
        { toFun := fun z ↦ TensorProduct.map iS iD z
          map_add' := fun a b ↦ map_add (TensorProduct.map iS iD) a b
          map_smul' := fun r a ↦ map_smul (TensorProduct.map iS iD) r a }
      apply Module.Flat.rTensor_preserves_injective_linearMap iSD
        (Function.LeftInverse.injective (LinearMap.congr_fun hpi))
      let subS := TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) d
      let subD := TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (StdDual R) d
      let iSHom : TauCeti.Comodule.Hom R (OGL2 R) subS (SymmetricAlgebra R (Std R)) :=
        { toLinearMap := SMulMemClass.subtype subS
          map_coact := by ext y; erw [← LinearMap.comp_apply, TauCeti.Subcomodule.subtype_rTensor_coact]; rfl }
      let iDHom : TauCeti.Comodule.Hom R (OGL2 R) subD (SymmetricAlgebra R (StdDual R)) :=
        { toLinearMap := SMulMemClass.subtype subD
          map_coact := by ext y; erw [← LinearMap.comp_apply, TauCeti.Subcomodule.subtype_rTensor_coact]; rfl }
      have hsub (z : tensorGL2 R (symPowStd R d) (symPowStdDual R d)) :
          iSD.rTensor (OGL2 R)
            (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := tensorGL2 R (symPowStd R d) (symPowStdDual R d)) z) =
          TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := SymmetricAlgebra R (Std R) ⊗[R] SymmetricAlgebra R (StdDual R))
            (iSD z) := by
        let _ := TauCeti.Comodule.tensor R (OGL2 R) subS subD
        exact (TauCeti.Comodule.Hom.tensorMap iSHom iDHom).map_coact_apply z
      let iM : matrixCoordDegObj R 1 d →ₗ[R] matrixCoordRing R 1 :=
        { toFun := fun z ↦ z.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hco_p : iM.rTensor (OGL2 R)
          (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := matrixCoordDegObj R 1 d) p) =
          matrixCoordCoactAlgHom R R 1 p.1 := by erw [← LinearMap.comp_apply, TauCeti.Subcomodule.subtype_rTensor_coact]; rfl
      have hcomp : iSD.comp fLin = (segreAlg R).toLinearMap.comp iM := LinearMap.ext hf_val
      have hL : iSD.rTensor (OGL2 R)
          ((TensorProduct.map fLin (LinearMap.id : OGL2 R →ₗ[R] OGL2 R))
            (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := matrixCoordDegObj R 1 d) p)) =
          TensorProduct.map (segreAlg R).toLinearMap (LinearMap.id : OGL2 R →ₗ[R] OGL2 R)
            (matrixCoordCoactAlgHom R R 1 p.1) := by
        rw [← hco_p, LinearMap.rTensor_def, LinearMap.rTensor_def, ← LinearMap.comp_apply,
          ← TensorProduct.map_comp, LinearMap.comp_id, hcomp]
        conv_lhs => rw [← LinearMap.comp_id (LinearMap.id : OGL2 R →ₗ[R] OGL2 R), TensorProduct.map_comp]
        rfl
      change iSD.rTensor (OGL2 R)
          ((TensorProduct.map fLin (LinearMap.id : OGL2 R →ₗ[R] OGL2 R))
            (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := matrixCoordDegObj R 1 d) p)) =
        iSD.rTensor (OGL2 R)
          (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := tensorGL2 R (symPowStd R d) (symPowStdDual R d)) (fLin p))
      rw [hL, hsub]
      change _ = TauCeti.Comodule.coact (R := R) (C := OGL2 R) (TensorProduct.map iS iD (fLin p))
      rw [hf_val]
      exact segreAlg_coact R p.1 }

noncomputable def segreEquiv :
    SymmetricAlgebra R (Std R) ⊗[R] SymmetricAlgebra R (StdDual R) ≃ₐ[R] MvPolynomial (Fin 2 ⊕ Fin 2) R :=
  (Algebra.TensorProduct.congr (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin 2)))
    (SymmetricAlgebra.equivMvPolynomial ((Pi.basisFun R (Fin 2)).dualBasis))).trans (mvTensorEquivSum R)

lemma segreEquiv_segreAlg (p : matrixCoordRing R 1) :
    segreEquiv R (segreAlg R p) = segreMv R p := by
  change ((segreEquiv R).toAlgHom.comp (segreAlg R)) p = segreMv R p
  congr 1
  refine MvPolynomial.algHom_ext fun ⟨i, a, b⟩ ↦ ?_
  fin_cases i; fin_cases a <;> fin_cases b <;>
    simp [segreEquiv, segreAlg, segreMv, mvTensorEquivSum]

lemma segreAlg_matDet : segreAlg R (matDet R 0) = 0 := by
  apply (segreEquiv R).injective
  rw [map_zero, segreEquiv_segreAlg, matDet, Matrix.det_fin_two]
  simp only [map_sub, map_mul, segreMv, coordMat, Matrix.of_apply, MvPolynomial.aeval_X]
  ring

noncomputable def segreExp (m : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ) : (Fin 2 ⊕ Fin 2) →₀ ℕ :=
  m.sum fun ⟨_, a, b⟩ k ↦ Finsupp.single (Sum.inl a) k + Finsupp.single (Sum.inr b) k

lemma segreExp_add (m₁ m₂ : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ) :
    segreExp (m₁ + m₂) = segreExp m₁ + segreExp m₂ :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ext x; rcases x with _ | _ <;> simp)

lemma segreMv_monomial (m : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ) (c : R) :
    segreMv R (MvPolynomial.monomial m c) = MvPolynomial.monomial (segreExp m) c := by
  induction m using Finsupp.induction with
  | zero => simp [segreMv, segreExp]
  | single_add v k s _ _ ih =>
    rcases v with ⟨i, a, b⟩
    have hsingle : segreExp (Finsupp.single (i, a, b) k) =
        Finsupp.single (Sum.inl a) k + Finsupp.single (Sum.inr b) k := by
      simp [segreExp, Finsupp.sum_single_index]
    have hX : segreMv R (MvPolynomial.X (i, a, b) ^ k) =
        MvPolynomial.monomial (segreExp (Finsupp.single (i, a, b) k)) (1 : R) := by
      rw [map_pow, segreMv, MvPolynomial.aeval_X, mul_pow, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, hsingle]
    rw [_root_.add_comm (Finsupp.single (i, a, b) k) s, MvPolynomial.monomial_add_single,
      map_mul, ih, hX, MvPolynomial.monomial_mul_monomial, mul_one, segreExp_add, _root_.add_comm]

def isReducedMon (m : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ) : Prop :=
  m (0, 0, 1) = 0 ∨ m (0, 1, 0) = 0

lemma isReducedMon_of_degree_lt_two {m : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ} (hm : m.degree < 2) :
    isReducedMon m := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype] at hm
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, smul_eq_mul, mul_one] at hm
    by_contra h; simp only [isReducedMon, not_or] at h; omega
  · intro _; simp

lemma segreExp_apply_inl0 (m : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ) :
    segreExp m (Sum.inl 0) = m (0, 0, 0) + m (0, 0, 1) := by
  simp [segreExp, Finsupp.sum_fintype, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma segreExp_apply_inl1 (m : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ) :
    segreExp m (Sum.inl 1) = m (0, 1, 0) + m (0, 1, 1) := by
  simp [segreExp, Finsupp.sum_fintype, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma segreExp_apply_inr0 (m : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ) :
    segreExp m (Sum.inr 0) = m (0, 0, 0) + m (0, 1, 0) := by
  simp [segreExp, Finsupp.sum_fintype, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma segreExp_apply_inr1 (m : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ) :
    segreExp m (Sum.inr 1) = m (0, 0, 1) + m (0, 1, 1) := by
  simp [segreExp, Finsupp.sum_fintype, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma segreExp_inj_of_reduced {m₁ m₂ : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ}
    (h₁ : isReducedMon m₁) (h₂ : isReducedMon m₂) (heq : segreExp m₁ = segreExp m₂) :
    m₁ = m₂ := by
  have hi0 := congrArg (fun f ↦ f (Sum.inl 0)) heq
  have hi1 := congrArg (fun f ↦ f (Sum.inl 1)) heq
  have hj0 := congrArg (fun f ↦ f (Sum.inr 0)) heq
  have hj1 := congrArg (fun f ↦ f (Sum.inr 1)) heq
  rw [segreExp_apply_inl0, segreExp_apply_inl0] at hi0
  rw [segreExp_apply_inl1, segreExp_apply_inl1] at hi1
  rw [segreExp_apply_inr0, segreExp_apply_inr0] at hj0
  rw [segreExp_apply_inr1, segreExp_apply_inr1] at hj1
  rcases h₁ with h1a | h1b <;> rcases h₂ with h2a | h2b <;>
    (ext ⟨i, a, b⟩; fin_cases i; fin_cases a <;> fin_cases b <;> dsimp at * <;> omega)

lemma segreExp_single (a b : Fin 2) (k : ℕ) :
    segreExp (Finsupp.single ((0 : Fin 1), a, b) k) =
      Finsupp.single (Sum.inl a) k + Finsupp.single (Sum.inr b) k := by
  simp [segreExp, Finsupp.sum_single_index]

lemma monomial_mem_deg {n : ℕ} (m : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ) (hm : m.degree = n) (c : R) :
    MvPolynomial.monomial m c ∈ matrixCoordDegSubcomodule R R 1 n :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr fun t ht ↦ by
    rw [MvPolynomial.coeff_monomial] at ht
    split_ifs at ht with h
    · rw [← h]; rw [Finsupp.degree_eq_weight_one] at hm; exact hm
    · contradiction

lemma segreExp_surj (s : (Fin 2 ⊕ Fin 2) →₀ ℕ) (d : ℕ)
    (hL : s (Sum.inl 0) + s (Sum.inl 1) = d) (hD : s (Sum.inr 0) + s (Sum.inr 1) = d) :
    ∃ m : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ, m.degree = d ∧ segreExp m = s := by
  let a00 := min (s (Sum.inl 0)) (s (Sum.inr 0))
  let m : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ :=
    Finsupp.single (0, 0, 0) a00 +
    Finsupp.single (0, 0, 1) (s (Sum.inl 0) - a00) +
    Finsupp.single (0, 1, 0) (s (Sum.inr 0) - a00) +
    Finsupp.single (0, 1, 1) (s (Sum.inl 1) - (s (Sum.inr 0) - a00))
  refine ⟨m, ?_, ?_⟩
  · simp only [m, Finsupp.degree_eq_weight_one, map_add, Finsupp.weight_apply, Finsupp.sum_single_index,
      smul_eq_mul, mul_one]
    dsimp only [a00]; omega
  · have hm_exp : segreExp m =
        (Finsupp.single (Sum.inl 0) a00 + Finsupp.single (Sum.inr 0) a00) +
        (Finsupp.single (Sum.inl 0) (s (Sum.inl 0) - a00) + Finsupp.single (Sum.inr 1) (s (Sum.inl 0) - a00)) +
        (Finsupp.single (Sum.inl 1) (s (Sum.inr 0) - a00) + Finsupp.single (Sum.inr 0) (s (Sum.inr 0) - a00)) +
        (Finsupp.single (Sum.inl 1) (s (Sum.inl 1) - (s (Sum.inr 0) - a00)) +
          Finsupp.single (Sum.inr 1) (s (Sum.inl 1) - (s (Sum.inr 0) - a00))) := by
      simp only [m, segreExp_add, segreExp_single]
    rw [hm_exp]
    ext x; rcases x with a | b <;> [fin_cases a; fin_cases b] <;> simp [a00] <;> omega

end

end MatrixGoodFiltrationHelper

end RationalGL2
