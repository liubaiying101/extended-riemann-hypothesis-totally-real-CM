module

public import Lib.General.Groups.RationalGL2.DonkinFFTHelper5
public import Lib.General.Groups.RationalGL2.MatrixDetQuotient
import Mathlib.Tactic.Ext
import Mathlib.Tactic.SplitIfs

/-!
# Helper part 6 for `DonkinFFT`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace DonkinFFTHelper

universe u

/-- **Donkin 1992 Matrix Invariant Theory over any `ℤ`-free base ring `R₀`** (`BS2` L643):
`H⁰(GL₂, R₀[M₂ʳ]) = traceDetSubalgebra R₀ r`. -/
theorem gl2Invariants_matrixCoordExtRing_eq_traceDet (R₀ : Type) [CommRing R₀] [Module.Free ℤ R₀]
    (r : ℕ) (f : matrixCoordRing R₀ r) :
    (f : matrixCoordExtObj ℤ R₀ r) ∈ gl2Fixed ℤ (matrixCoordExtObj ℤ R₀ r) ↔
      f ∈ traceDetSubalgebra R₀ r := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ traceDetSubalgebra_le_fixed ℤ R₀ r hf⟩
  let B := Module.Free.chooseBasis ℤ R₀
  let projFun : Module.Free.ChooseBasisIndex ℤ R₀ → matrixCoordRing R₀ r → matrixCoordRing ℤ r :=
    fun i g ↦ ∑ m ∈ g.support, MvPolynomial.monomial m (B.coord i (g.coeff m))
  have hproj_coeff : ∀ i g m, (projFun i g).coeff m = B.coord i (g.coeff m) := fun i g m ↦ by
    simp only [projFun, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
      MvPolynomial.mem_support_iff, ne_eq]
    split_ifs with h
    · rfl
    · simp [MvPolynomial.notMem_support_iff.mp h]
  let proj : Module.Free.ChooseBasisIndex ℤ R₀ → matrixCoordRing R₀ r →+ matrixCoordRing ℤ r :=
    fun i ↦
      { toFun := projFun i
        map_zero' := by
          ext m
          change (projFun i 0).coeff m = (0 : matrixCoordRing ℤ r).coeff m
          rw [hproj_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_zero]
          rfl
        map_add' := fun a b ↦ by
          ext m; simp [hproj_coeff, AddMonoidAlgebra.coeff_add, Pi.add_apply, map_add] }
  let s : Finset (Module.Free.ChooseBasisIndex ℤ R₀) :=
    f.support.biUnion fun m ↦ (B.repr (f.coeff m)).support
  have hf_sum : f = ∑ i ∈ s, MvPolynomial.C (B i) * MvPolynomial.map (Int.castRingHom R₀) (proj i f) := by
    ext m
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, proj, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, hproj_coeff]
    by_cases hm : m ∈ f.support
    · have hsub : (B.repr (f.coeff m)).support ⊆ s :=
        Finset.subset_biUnion_of_mem (fun m ↦ (B.repr (f.coeff m)).support) hm
      have hsum : ∑ i ∈ (B.repr (f.coeff m)).support, B.repr (f.coeff m) i • B i = f.coeff m := by
        have h1 := (B.repr (f.coeff m)).sum_single
        change ∑ i ∈ (B.repr (f.coeff m)).support, Finsupp.single i (B.repr (f.coeff m) i) =
          B.repr (f.coeff m) at h1
        have h2 := congrArg B.repr.symm h1
        rw [B.repr.symm_apply_apply, map_sum] at h2
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans h2
        rw [← Finsupp.smul_single_one, ← B.repr_self i, ← map_smul, B.repr.symm_apply_apply]
      rw [Finset.sum_subset hsub (fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, zero_smul])] at hsum
      conv_lhs => rw [← hsum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change B.repr (f.coeff m) i • B i = B i * (Int.castRingHom R₀) (B.repr (f.coeff m) i)
      rw [zsmul_eq_mul, mul_comm]; rfl
    · have h0 : f.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
      simp [h0]
  rw [hf_sum]
  refine (traceDetSubalgebra R₀ r).sum_mem fun i _ ↦
    (traceDetSubalgebra R₀ r).mul_mem ((traceDetSubalgebra R₀ r).algebraMap_mem (B i)) ?_
  have hfix_i : (proj i f : matrixCoordObj ℤ r) ∈ gl2Fixed ℤ (matrixCoordObj ℤ r) := by
    rw [mem_gl2Fixed_matrixCoordExtObj_iff] at hf ⊢
    let _ : CommSemiring ℤ := Int.instCommRing.toCommSemiring
    let _ : Module ℤ (matrixCoordRing R₀ r) := AddMonoidAlgebra.instModule
    let _ : Module ℤ (matrixCoordRing ℤ r) := AddMonoidAlgebra.instModule
    let _ : Module ℤ (OGL2 ℤ) := Algebra.toModule
    let projLin : matrixCoordRing R₀ r →ₗ[ℤ] matrixCoordRing ℤ r :=
      { toFun := proj i
        map_add' := (proj i).map_add
        map_smul' := fun n g ↦ by
          ext m
          change (projFun i (n • g)).coeff m = (n • projFun i g).coeff m
          rw [hproj_coeff, AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply,
            AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, hproj_coeff]
          exact map_zsmul (B.coord i) n (g.coeff m) }
    let liftProj : (matrixCoordRing R₀ r ⊗[ℤ] OGL2 ℤ) →+ (matrixCoordRing ℤ r ⊗[ℤ] OGL2 ℤ) :=
      (projLin.rTensor (OGL2 ℤ)).toAddMonoidHom
    have hcomm : ∀ g : matrixCoordRing R₀ r,
        liftProj (matrixCoordCoactAlgHom ℤ R₀ r g) = matrixCoordCoactAlgHom ℤ ℤ r (proj i g) := fun g ↦ by
      rw [g.as_sum, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hg_mon : MvPolynomial.monomial m (g.coeff m) =
          MvPolynomial.C (g.coeff m) * MvPolynomial.map (Int.castRingHom R₀) (MvPolynomial.monomial m 1) := by
        rw [MvPolynomial.map_monomial, map_one, MvPolynomial.C_mul_monomial, mul_one]
      rw [hg_mon, map_mul, matrixCoordCoactAlgHom_C]
      have hmap : matrixCoordCoactAlgHom ℤ R₀ r (MvPolynomial.map (Int.castRingHom R₀)
            (MvPolynomial.monomial m 1)) =
          (Algebra.TensorProduct.map (MvPolynomial.mapAlgHom (Algebra.ofId ℤ R₀))
            (AlgHom.id ℤ (OGL2 ℤ))) (matrixCoordCoactAlgHom ℤ ℤ r (MvPolynomial.monomial m 1)) := by
        let φ₁ : matrixCoordRing ℤ r →+* matrixCoordRing R₀ r ⊗[ℤ] OGL2 ℤ :=
          (matrixCoordCoactAlgHom ℤ R₀ r).toRingHom.comp (MvPolynomial.map (Int.castRingHom R₀))
        let φ₂ : matrixCoordRing ℤ r →+* matrixCoordRing R₀ r ⊗[ℤ] OGL2 ℤ :=
          (Algebra.TensorProduct.map (MvPolynomial.mapAlgHom (Algebra.ofId ℤ R₀))
            (AlgHom.id ℤ (OGL2 ℤ))).toRingHom.comp (matrixCoordCoactAlgHom ℤ ℤ r).toRingHom
        have h12 : φ₁ = φ₂ := MvPolynomial.ringHom_ext (fun z ↦ by simp [φ₁, φ₂])
          (fun ⟨j, a, b⟩ ↦ by simp [φ₁, φ₂, matrixCoordCoactAlgHom_X])
        exact congrArg (fun f : _ →+* _ ↦ f (MvPolynomial.monomial m 1)) h12
      rw [hmap]
      have hproj_mon : proj i (MvPolynomial.C (g.coeff m) * MvPolynomial.map (Int.castRingHom R₀)
            (MvPolynomial.monomial m 1)) =
          B.coord i (g.coeff m) • MvPolynomial.monomial m (1 : ℤ) := by
        ext n
        change (projFun i _).coeff n = _
        rw [hproj_coeff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
          AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply,
          MvPolynomial.coeff_monomial, smul_eq_mul]
        split_ifs <;> simp
      rw [hproj_mon, map_zsmul]
      generalize matrixCoordCoactAlgHom ℤ ℤ r (MvPolynomial.monomial m 1) = z
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => simp only [mul_add, map_add, smul_add, ha, hb]
      | tmul q h =>
        simp only [liftProj, LinearMap.toAddMonoidHom_coe, LinearMap.rTensor_tmul, projLin,
          Algebra.TensorProduct.map_tmul, MvPolynomial.mapAlgHom_apply, AlgHom.id_apply,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        change (proj i (MvPolynomial.C (g.coeff m) *
            MvPolynomial.map (Int.castRingHom R₀) q)) ⊗ₜ[ℤ] h = B.coord i (g.coeff m) • (q ⊗ₜ[ℤ] h)
        rw [TensorProduct.smul_tmul']
        congr 1
        ext n
        change (projFun i _).coeff n = _
        rw [hproj_coeff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
          AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        change B.coord i (g.coeff m * ((q.coeff n : ℤ) : R₀)) = B.coord i (g.coeff m) * q.coeff n
        rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
        simp only [Int.cast_id]
    have h0 := congrArg liftProj hf
    rw [hcomm f] at h0
    refine h0.trans ?_
    simp only [liftProj, LinearMap.toAddMonoidHom_coe, LinearMap.rTensor_tmul, projLin]
    rfl
  have hmem := (gl2Invariants_matrixCoordRing_eq_traceDet r (proj i f)).mp hfix_i
  have hmap_sub : (traceDetSubalgebra ℤ r).map (MvPolynomial.mapAlgHom (Algebra.ofId ℤ R₀)) ≤
      (traceDetSubalgebra R₀ r).restrictScalars ℤ := by
    refine Subalgebra.map_le.mpr (Algebra.adjoin_le ?_)
    rintro x (⟨j, rfl⟩ | ⟨w, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ⟨j, by simp [matDet, coordMat, Matrix.det_fin_two]⟩)
    · refine Algebra.subset_adjoin (Or.inr ⟨w, ?_⟩)
      simp only [matTrWord, Matrix.trace_fin_two]
      have hprod : ∀ l : List (Fin r), ∀ a b,
          MvPolynomial.map (Int.castRingHom R₀) ((l.map (coordMat ℤ)).prod a b) =
            (l.map (coordMat R₀)).prod a b := fun l ↦ by
        induction l with
        | nil => intro a b; simp [Matrix.one_apply]
        | cons j t ih => intro a b; simp [Matrix.mul_apply, Fin.sum_univ_two, coordMat, ih]
      simp [hprod w 0 0, hprod w 1 1]
  exact hmap_sub ⟨proj i f, hmem, rfl⟩

end DonkinFFTHelper

end RationalGL2
