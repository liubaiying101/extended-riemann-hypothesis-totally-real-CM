module

public import Lib.BrumerStark.DyadicRibet.ComplexConstruction
public import Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper2
public import Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper7
import Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper6
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Helper part 8 for `ComplexExactness`
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper

lemma idealL_activeBlocks (sh : MatrixShape) :
    idealL sh (activeBlocks sh) = ⨆ v : Fin sh.s, idealJ'v sh v := by
  refine le_antisymm ?_ ?_
  · rw [idealL]; refine iSup_le fun v ↦ iSup_le fun _ ↦ le_iSup (idealJ'v sh) v
  · refine iSup_le fun v ↦ ?_
    by_cases hv : 2 ≤ sh.m v
    · have hmem : v ∈ activeBlocks sh := by
        simp [activeBlocks, List.mem_filter, List.mem_finRange, hv]
      exact le_iSup₂ (f := fun w (_ : w ∈ activeBlocks sh) ↦ idealJ'v sh w) v hmem
    · have hbot : idealJ'v sh v = ⊥ := by
        rw [idealJ'v, eq_bot_iff, Ideal.span_le]
        rintro _ ⟨σ, τ, hst, rfl⟩
        exfalso; exact hst (Fin.ext (by omega))
      rw [hbot]; exact bot_le

lemma map_idealL_activeBlocks (sh : MatrixShape) :
    Ideal.map (rPolyMultiBlockEquiv sh).toRingHom (idealL sh (activeBlocks sh)) =
      Lib.General.Algebra.Determinantal.multiBlockDetIdeal ℤ
        (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m := by
  have hall : idealL sh (activeBlocks sh) = idealL sh (List.finRange sh.s) := by
    rw [idealL_activeBlocks]
    refine le_antisymm ?_ ?_
    · exact iSup_le fun v ↦ le_iSup₂ (f := fun w (_ : w ∈ List.finRange sh.s) ↦ idealJ'v sh w)
        v (List.mem_finRange v)
    · rw [idealL]; exact iSup_le fun v ↦ iSup_le fun _ ↦ le_iSup (idealJ'v sh) v
  rw [hall, map_idealL, detIdealL, detIdealLR, Lib.General.Algebra.Determinantal.multiBlockDetIdeal]
  congr 1; ext p
  simp only [Set.mem_ofPred_eq, List.mem_finRange, true_and]

/-- **BS2 Prop. 7.13 (`L790–811`)**: `C• = complexC sh` is exact in all positive degrees over `ℤ`
(combining Step 1 with `Determinantal.koszulComplex_genericLinearForms_exactAt_int`). -/
theorem complexC_exactAt (sh : MatrixShape) (q : ℕ) :
    (complexC sh).ExactAt (q + 1) := by
  let R := RPoly sh
  let M := Lib.General.Algebra.Determinantal.MultiBlockSegreRing ℤ
    (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m
  let I_det := Lib.General.Algebra.Determinantal.multiBlockDetIdeal ℤ
    (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m
  let φ : R →+* M := (Ideal.Quotient.mk I_det).comp (rPolyMultiBlockEquiv sh).toRingHom
  let _ : Algebra R M := φ.toAlgebra
  have hφ_surj : Function.Surjective φ :=
    (Ideal.Quotient.mk_surjective).comp (rPolyMultiBlockEquiv sh).surjective
  have hφ_ker : RingHom.ker φ = idealL sh (activeBlocks sh) := by
    ext x
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    dsimp only [I_det]
    rw [← map_idealL_activeBlocks sh]
    exact (Ideal.mem_map_iff_of_surjective _ (rPolyMultiBlockEquiv sh).surjective).trans
      ⟨fun ⟨y, hy, hyx⟩ ↦ (rPolyMultiBlockEquiv sh).injective hyx ▸ hy,
        fun hx ↦ ⟨x, hx, rfl⟩⟩
  obtain ⟨hQex, _, eQ0, hQ0⟩ :=
    brTensorListC_spec sh (activeBlocks sh) (List.nodup_finRange sh.s |>.filter _)
  let π : (brTensorComplexC sh).X 0 →ₗ[R] M :=
    (Algebra.linearMap R M).comp eQ0.toLinearMap
  have hπ_surj : Function.Surjective π := hφ_surj.comp eQ0.surjective
  have hπ_exact : Function.Exact ((brTensorComplexC sh).d 1 0).hom π := by
    rw [LinearMap.exact_iff]
    have hker : LinearMap.ker π = Submodule.comap eQ0.toLinearMap (idealL sh (activeBlocks sh)) := by
      ext y
      simp only [π, LinearMap.mem_ker, LinearMap.comp_apply, Algebra.linearMap_apply,
        Submodule.mem_comap, LinearEquiv.coe_coe]
      change φ (eQ0 y) = 0 ↔ eQ0 y ∈ idealL sh (activeBlocks sh)
      rw [← hφ_ker, RingHom.mem_ker]
    rw [hker, ← hQ0, Submodule.comap_map_eq_of_injective eQ0.injective]
  have hPflat : ∀ k, Module.Flat R ((koszulFactorC sh).X k) := fun k ↦
    exteriorPower_fin_flat R (sh.k + sh.s) k
  let K_M := Lib.General.Algebra.Determinantal.koszulComplexSeq
    (Lib.General.Algebra.Determinantal.genericLinearForm ℤ (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m)
  let extBC : ∀ k, (M ⊗[R] ⋀[R]^k (Fin (sh.k + sh.s) → R)) ≃ₗ[M]
      ⋀[M]^k (Fin (sh.k + sh.s) → M) := fun k ↦
    (TauCeti.exteriorPower.equivBaseChange M k).symm.trans
      ((TensorProduct.piScalarRight R M M (Fin (sh.k + sh.s))).exteriorPower k)
  let eK0 : ∀ k, (⋀[R]^k (Fin (sh.k + sh.s) → R) ⊗[R] M) ≃+ ⋀[M]^k (Fin (sh.k + sh.s) → M) := fun k ↦
    (TensorProduct.comm R (⋀[R]^k (Fin (sh.k + sh.s) → R)) M).toAddEquiv.trans
      (extBC k).toAddEquiv
  have heK0_tmul : ∀ k (v : Fin k → (Fin (sh.k + sh.s) → R)) (m : M),
      eK0 k (exteriorPower.ιMulti R k v ⊗ₜ[R] m) =
        m • exteriorPower.ιMulti M k (fun i j ↦ φ (v i j)) := fun k v m ↦ by
    have hcomm : eK0 k (exteriorPower.ιMulti R k v ⊗ₜ[R] m) =
        extBC k (m ⊗ₜ[R] exteriorPower.ιMulti R k v) := rfl
    rw [hcomm, show m ⊗ₜ[R] exteriorPower.ιMulti R k v =
        m • ((1 : M) ⊗ₜ[R] exteriorPower.ιMulti R k v) from by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      LinearEquiv.map_smul]
    dsimp only [extBC, LinearEquiv.trans_apply]
    rw [TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, one_smul,
      LinearEquiv.exteriorPower_apply_ιMulti]
    congr 2; funext i j; simp [Algebra.smul_def]; rfl
  have hφ_add : ∀ a b : R, φ (a + b) = φ a + φ b := φ.map_add'
  have hφ_zero : φ 0 = 0 := φ.map_zero'
  have hφ_mul : ∀ a b : R, φ (a * b) = φ a * φ b := φ.map_mul'
  have hφ_one : φ 1 = 1 := φ.map_one'
  have hφ_neg : ∀ a : R, φ (-a) = -φ a := RingHom.map_neg φ
  have hφ_pow : ∀ (a : R) (n : ℕ), φ (a ^ n) = φ a ^ n := RingHom.map_pow φ
  have hφ_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → R),
      φ (∑ j ∈ s, f j) = ∑ j ∈ s, φ (f j) := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, hφ_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hφ_add, ih]
  have heK0_add : ∀ k x y, eK0 k (x + y) = eK0 k x + eK0 k y := fun k ↦ (eK0 k).map_add'
  have heK0_zero : ∀ k, eK0 k 0 = 0 := fun k ↦ by
    have h : eK0 k (0 + 0) = eK0 k 0 + eK0 k 0 := heK0_add k 0 0
    rw [zero_add] at h
    exact add_eq_left.mp h.symm
  have heK0_sum : ∀ k {ι : Type} (s : Finset ι) (f : ι → _),
      eK0 k (∑ i ∈ s, f i) = ∑ i ∈ s, eK0 k (f i) := fun k {ι} s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using heK0_zero k
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, heK0_add, ih]
  have hL_compat : ∀ u, φ (LForm sh u) =
      Lib.General.Algebra.Determinantal.genericLinearForm ℤ
        (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m u :=
    rPolyMultiBlockEquiv_LForm sh
  let φR : (Fin (sh.k + sh.s) → R) →ₗ[R] R := Fintype.linearCombination R (LForm sh)
  let φM : (Fin (sh.k + sh.s) → M) →ₗ[M] M := Fintype.linearCombination M
    (Lib.General.Algebra.Determinantal.genericLinearForm ℤ (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m)
  let dR : ∀ k, (⋀[R]^(k + 1) (Fin (sh.k + sh.s) → R)) →ₗ[R]
      ⋀[R]^k (Fin (sh.k + sh.s) → R) :=
    fun k ↦ ((TauCeti.koszulComplex φR).d (k + 1) k).hom
  let dM : ∀ k, (⋀[M]^(k + 1) (Fin (sh.k + sh.s) → M)) →ₗ[M]
      ⋀[M]^k (Fin (sh.k + sh.s) → M) :=
    fun k ↦ ((TauCeti.koszulComplex φM).d (k + 1) k).hom
  have hdR : ∀ k (v : Fin (k + 1) → (Fin (sh.k + sh.s) → R)),
      dR k (exteriorPower.ιMulti R (k + 1) v) =
        ((TauCeti.koszulComplex φR).d (k + 1) k).hom (exteriorPower.ιMulti R (k + 1) v) :=
    fun _ _ ↦ rfl
  have hdM : ∀ k (w : Fin (k + 1) → (Fin (sh.k + sh.s) → M)),
      dM k (exteriorPower.ιMulti M (k + 1) w) =
        ((TauCeti.koszulComplex φM).d (k + 1) k).hom (exteriorPower.ιMulti M (k + 1) w) :=
    fun _ _ ↦ rfl
  have heK0_comm : ∀ k (z : ⋀[R]^(k + 1) (Fin (sh.k + sh.s) → R) ⊗[R] M),
      eK0 k ((dR k).rTensor M z) = dM k (eK0 (k + 1) z) := fun k z ↦ by
    induction z using TensorProduct.inductionOn with
    | add x y h1 h2 =>
      rw [LinearMap.map_add, heK0_add, heK0_add, LinearMap.map_add, h1, h2]
    | tmul x m =>
      have hx : x ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R (k + 1))) := by
        rw [exteriorPower.ιMulti_span]; trivial
      induction hx using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨v, rfl⟩ := hy
        rw [LinearMap.rTensor_tmul, hdR, TauCeti.koszulComplex_d_apply,
          TauCeti.koszulDifferential_ιMulti, TensorProduct.sum_tmul, heK0_sum, heK0_tmul,
          LinearMap.map_smul, hdM, TauCeti.koszulComplex_d_apply,
          TauCeti.koszulDifferential_ιMulti, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have htmul_smul : ∀ (c : R) (w : ⋀[R]^k (Fin (sh.k + sh.s) → R)),
            (c • w) ⊗ₜ[R] m = w ⊗ₜ[R] (φ c * m) := fun c w ↦ by
          rw [TensorProduct.smul_tmul, Algebra.smul_def]; rfl
        have heK_smul_tmul : ∀ (w : ⋀[R]^k (Fin (sh.k + sh.s) → R)) (r : M),
            eK0 k (w ⊗ₜ[R] (r * m)) = r • eK0 k (w ⊗ₜ[R] m) := fun w r ↦ by
          change extBC k ((r * m) ⊗ₜ[R] w) = r • extBC k (m ⊗ₜ[R] w)
          rw [show (r * m) ⊗ₜ[R] w = r • (m ⊗ₜ[R] w) from by rw [TensorProduct.smul_tmul', smul_eq_mul],
            LinearEquiv.map_smul]
        rw [htmul_smul, heK_smul_tmul, heK0_tmul, smul_smul, smul_smul]
        congr 1
        · dsimp only [φR, φM]
          rw [hφ_mul, hφ_pow, hφ_neg, hφ_one,
            Fintype.linearCombination_apply, Fintype.linearCombination_apply, hφ_sum]
          have hsum_eq : (∑ u, φ (v i u • LForm sh u)) =
              ∑ u, φ (v i u) * Lib.General.Algebra.Determinantal.genericLinearForm ℤ
                (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m u :=
            Finset.sum_congr rfl fun u _ ↦ by rw [smul_eq_mul, hφ_mul, hL_compat]
          rw [hsum_eq]
          simp only [smul_eq_mul]
          ring
      | zero =>
        rw [TensorProduct.zero_tmul, LinearMap.map_zero, heK0_zero, heK0_zero, LinearMap.map_zero]
      | add a b _ _ ha hb =>
        have hadd :
            eK0 (k + 1) ((a + b) ⊗ₜ[R] m) =
              eK0 (k + 1) (a ⊗ₜ[R] m) + eK0 (k + 1) (b ⊗ₜ[R] m) := by
          rw [TensorProduct.add_tmul, heK0_add]
        have hadd2 :
            eK0 k ((dR k a + dR k b) ⊗ₜ[R] m) =
            eK0 k (dR k a ⊗ₜ[R] m) + eK0 k (dR k b ⊗ₜ[R] m) := by
          rw [TensorProduct.add_tmul, heK0_add]
        simp only [LinearMap.rTensor_tmul] at ha hb ⊢
        rw [LinearMap.map_add, hadd2, ha, hb, hadd, LinearMap.map_add]
      | smul r a _ ha =>
        have hsm1 : (r • a) ⊗ₜ[R] m = a ⊗ₜ[R] (φ r * m) := by
          rw [TensorProduct.smul_tmul, Algebra.smul_def]; rfl
        have hsm2 : ∀ (w : ⋀[R]^k (Fin (sh.k + sh.s) → R)),
            eK0 k ((r • w) ⊗ₜ[R] m) = φ r • eK0 k (w ⊗ₜ[R] m) := fun w ↦ by
          rw [TensorProduct.smul_tmul, Algebra.smul_def]
          change extBC k ((φ r * m) ⊗ₜ[R] w) = φ r • extBC k (m ⊗ₜ[R] w)
          rw [show (φ r * m) ⊗ₜ[R] w = φ r • (m ⊗ₜ[R] w) from by rw [TensorProduct.smul_tmul', smul_eq_mul],
            LinearEquiv.map_smul]
        have hsm3 : eK0 (k + 1) ((r • a) ⊗ₜ[R] m) = φ r • eK0 (k + 1) (a ⊗ₜ[R] m) := by
          rw [hsm1]
          change extBC (k + 1) ((φ r * m) ⊗ₜ[R] a) = φ r • extBC (k + 1) (m ⊗ₜ[R] a)
          rw [show (φ r * m) ⊗ₜ[R] a = φ r • (m ⊗ₜ[R] a) from by rw [TensorProduct.smul_tmul', smul_eq_mul],
            LinearEquiv.map_smul]
        simp only [LinearMap.rTensor_tmul] at ha ⊢
        rw [LinearMap.map_smul, hsm2, ha, hsm3, LinearMap.map_smul]
  let eK : ∀ k, ((koszulFactorC sh).X k ⊗[R] M) ≃+ K_M.X k := eK0
  have heK_comm : ∀ k (z : (koszulFactorC sh).X (k + 1) ⊗[R] M),
      eK k ((((koszulFactorC sh).d (k + 1) k).hom.rTensor M) z) =
        (K_M.d (k + 1) k).hom (eK (k + 1) z) := heK0_comm
  have hK_exact : Function.Exact (K_M.d (q + 2) (q + 1)).hom (K_M.d (q + 1) q).hom :=
    (chainComplex_exactAt_iff_exact K_M q).1
      (Lib.General.Algebra.Determinantal.koszulComplex_genericLinearForms_exactAt_int
        (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m sh.hm le_rfl q)
  have hPM : Function.Exact (((koszulFactorC sh).d (q + 2) (q + 1)).hom.rTensor M)
      (((koszulFactorC sh).d (q + 1) q).hom.rTensor M) := by
    intro y
    refine ⟨fun hy ↦ ?_, ?_⟩
    · have hy' : (K_M.d (q + 1) q).hom (eK (q + 1) y) = 0 := by
        rw [← heK_comm q y, hy, map_zero]
      obtain ⟨w, hw⟩ := (hK_exact _).1 hy'
      refine ⟨(eK (q + 2)).symm w, (eK (q + 1)).injective ?_⟩
      rw [heK_comm (q + 1), AddEquiv.apply_symm_apply, hw]
    · rintro ⟨w, rfl⟩
      apply (eK q).injective
      rw [heK_comm q, heK_comm (q + 1), map_zero]
      exact (hK_exact _).2 ⟨eK (q + 2) w, rfl⟩
  exact tensorChainComplex_exactAt_of_right_exact (koszulFactorC sh) (brTensorComplexC sh)
    π hπ_surj hπ_exact hPflat hQex hPM

end Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper
