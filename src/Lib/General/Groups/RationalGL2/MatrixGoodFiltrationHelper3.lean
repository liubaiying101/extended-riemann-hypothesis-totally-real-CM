module

public import Lib.General.Groups.RationalGL2.MatrixGoodFiltrationHelper2
import Lib.General.Groups.RationalGL2.GL2Monoidal
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Helper part 3 for `MatrixGoodFiltration`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace MatrixGoodFiltrationHelper

universe u

section

variable (R : Type u) [CommRing R]

lemma segre_reduce_monomial (d : ℕ) (m : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ)
    (hm : m.degree = d + 2) (c : R) :
    ∃ (q : matrixCoordDegObj R 1 (d + 2)) (r : matrixCoordDegObj R 1 d),
      (∀ s ∈ q.1.support, isReducedMon s) ∧
        (⟨MvPolynomial.monomial m c, monomial_mem_deg R m hm c⟩ : matrixCoordDegObj R 1 (d + 2)) =
          q + mulMatDetDegOneHom R d r := by
  induction hn : m (0, 0, 1) using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    by_cases hred : isReducedMon m
    · refine ⟨⟨MvPolynomial.monomial m c, monomial_mem_deg R m hm c⟩, 0,
        fun s hs ↦ (MvPolynomial.support_monomial_subset hs |> Finset.mem_singleton.mp) ▸ hred, ?_⟩
      rw [map_zero]; exact (add_zero _).symm
    · simp only [isReducedMon, not_or] at hred
      have hm1 : 1 ≤ m (0, 0, 1) := Nat.pos_of_ne_zero hred.1
      have hm2 : 1 ≤ m (0, 1, 0) := Nat.pos_of_ne_zero hred.2
      let m₀ : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ := m - Finsupp.single (0, 0, 1) 1 - Finsupp.single (0, 1, 0) 1
      let m' : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ := m₀ + Finsupp.single (0, 0, 0) 1 + Finsupp.single (0, 1, 1) 1
      have hm_eq : m = m₀ + (Finsupp.single (0, 0, 1) 1 + Finsupp.single (0, 1, 0) 1) := by
        ext ⟨i, a, b⟩; fin_cases i; fin_cases a <;> fin_cases b <;>
          simp [m₀] <;> omega
      have hm₀_deg : m₀.degree = d := by
        have hsum := congrArg Finsupp.degree hm_eq
        simp only [Finsupp.degree_eq_weight_one, map_add, Finsupp.weight_apply, Finsupp.sum_single_index,
          zero_smul, one_smul] at hsum hm ⊢
        omega
      have hm'_deg : m'.degree = d + 2 := by
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply] at hm₀_deg
        simp only [m', Finsupp.degree_eq_weight_one, map_add, Finsupp.weight_apply, Finsupp.sum_single_index,
          zero_smul, one_smul]
        rw [hm₀_deg]; omega
      have hm'_lt : m' (0, 0, 1) < k := by
        subst hn; simp [m', m₀]; omega
      obtain ⟨q, r', hq_red, hdecomp⟩ := ih (m' (0, 0, 1)) hm'_lt m' hm'_deg rfl
      refine ⟨q, r' - ⟨MvPolynomial.monomial m₀ c, monomial_mem_deg R m₀ hm₀_deg c⟩, hq_red, ?_⟩
      apply Subtype.ext
      have hdet : matDet R (r := 1) 0 =
          MvPolynomial.monomial (Finsupp.single (0, 0, 0) 1 + Finsupp.single (0, 1, 1) 1) 1 -
          MvPolynomial.monomial (Finsupp.single (0, 0, 1) 1 + Finsupp.single (0, 1, 0) 1) 1 := by
        rw [matDet, Matrix.det_fin_two]
        simp only [coordMat, Matrix.of_apply]
        change MvPolynomial.monomial (Finsupp.single (0, 0, 0) 1) 1 *
              MvPolynomial.monomial (Finsupp.single (0, 1, 1) 1) 1 -
            MvPolynomial.monomial (Finsupp.single (0, 0, 1) 1) 1 *
              MvPolynomial.monomial (Finsupp.single (0, 1, 0) 1) 1 = _
        simp only [MvPolynomial.monomial_mul_monomial, mul_one]
      have hpoly : MvPolynomial.monomial m c =
          MvPolynomial.monomial m' c - MvPolynomial.monomial m₀ c * matDet R 0 := by
        simp only [hdet, mul_sub, MvPolynomial.monomial_mul_monomial, mul_one, ← hm_eq]
        rw [show m₀ + (Finsupp.single (0, 0, 0) 1 + Finsupp.single (0, 1, 1) 1) = m' by
          simp [m', add_assoc]]
        ring
      let val {n : ℕ} (z : matrixCoordDegObj R 1 n) : matrixCoordRing R 1 := z.1
      have hsub := congrArg val hdecomp
      have hadd_val : val (q + mulMatDetDegOneHom R d r') = val q + val r' * matDet R 0 := rfl
      have hsub_val : val (q + mulMatDetDegOneHom R d (r' - ⟨MvPolynomial.monomial m₀ c, monomial_mem_deg R m₀ hm₀_deg c⟩)) =
          val q + (val r' - MvPolynomial.monomial m₀ c) * matDet R 0 := by
        change val q + val (r' - ⟨MvPolynomial.monomial m₀ c, monomial_mem_deg R m₀ hm₀_deg c⟩) * matDet R 0 = _
        have hcoe : val (r' - ⟨MvPolynomial.monomial m₀ c, monomial_mem_deg R m₀ hm₀_deg c⟩) =
            val r' - MvPolynomial.monomial m₀ c := by
          let sub : matrixCoordDegSubcomodule R R 1 d →+ matrixCoordRing R 1 :=
            (SMulMemClass.subtype (matrixCoordDegSubcomodule R R 1 d)).toAddMonoidHom
          exact map_sub sub r' ⟨MvPolynomial.monomial m₀ c, monomial_mem_deg R m₀ hm₀_deg c⟩
        rw [hcoe]
      change MvPolynomial.monomial m' c = val (q + mulMatDetDegOneHom R d r') at hsub
      rw [hadd_val] at hsub
      change MvPolynomial.monomial m c =
        val (q + mulMatDetDegOneHom R d (r' - ⟨MvPolynomial.monomial m₀ c, monomial_mem_deg R m₀ hm₀_deg c⟩))
      rw [hsub_val, hpoly, hsub]; ring

lemma segreDegHom_surjective (d : ℕ) : Function.Surjective (segreDegHom R d) := by
  intro z
  suffices hz : z ∈ LinearMap.range (segreDegHom R d).toLinearMap from hz
  let _ := stdComodule R; let _ := stdDualComodule R
  let _ := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
  let _ := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (StdDual R)
  let bS := Pi.basisFun R (Fin 2); let bD := bS.dualBasis
  let eS := SymmetricAlgebra.equivMvPolynomial bS
  let eD := SymmetricAlgebra.equivMvPolynomial bD
  let pS : SymmetricAlgebra R (Std R) →ₗ[R] symPowStd R d := projSym R (stdComodule R) bS d
  let pD : SymmetricAlgebra R (StdDual R) →ₗ[R] symPowStdDual R d := projSym R (stdDualComodule R) bD d
  have hmem_mon (sL sD : Fin 2 →₀ ℕ) (hsL : sL.degree = d) (hsD : sD.degree = d) (c : R) :
      pS (eS.symm (MvPolynomial.monomial sL c)) ⊗ₜ[R] pD (eD.symm (MvPolynomial.monomial sD 1)) ∈
        LinearMap.range (segreDegHom R d).toLinearMap := by
    let s : (Fin 2 ⊕ Fin 2) →₀ ℕ := sL.mapDomain Sum.inl + sD.mapDomain Sum.inr
    have hL : s (Sum.inl 0) + s (Sum.inl 1) = d := by
      have hsL' : sL 0 + sL 1 = d := by
        rw [← hsL, Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype]
        · simp [Fin.sum_univ_two]
        · intro _; simp
      have hinl : Function.Injective (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2) := Sum.inl_injective
      simpa [s, hinl, Finsupp.mapDomain_of_notMem_range] using hsL'
    have hD : s (Sum.inr 0) + s (Sum.inr 1) = d := by
      have hsD' : sD 0 + sD 1 = d := by
        rw [← hsD, Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype]
        · simp [Fin.sum_univ_two]
        · intro _; simp
      have hinr : Function.Injective (Sum.inr : Fin 2 → Fin 2 ⊕ Fin 2) := Sum.inr_injective
      simpa [s, hinr, Finsupp.mapDomain_of_notMem_range] using hsD'
    obtain ⟨m, hm_deg, hm_eq⟩ := segreExp_surj s d hL hD
    let p : matrixCoordDegObj R 1 d := ⟨MvPolynomial.monomial m c, monomial_mem_deg R m hm_deg c⟩
    refine ⟨p, ?_⟩
    have hse : segreAlg R p.1 = eS.symm (MvPolynomial.monomial sL c) ⊗ₜ[R] eD.symm (MvPolynomial.monomial sD 1) := by
      apply (segreEquiv R).injective
      rw [segreEquiv_segreAlg]
      have hR : segreEquiv R (eS.symm (MvPolynomial.monomial sL c) ⊗ₜ[R] eD.symm (MvPolynomial.monomial sD 1)) =
          mvTensorEquivSum R (MvPolynomial.monomial sL c ⊗ₜ[R] MvPolynomial.monomial sD 1) := by
        simp [segreEquiv, eS, eD, bS, bD]
      rw [hR]
      change segreMv R (MvPolynomial.monomial m c) = _
      rw [segreMv_monomial, hm_eq]
      simp [mvTensorEquivSum, MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial, s]
    change (TensorProduct.map pS pD) (segreAlg R p.1) = _
    rw [hse, TensorProduct.map_tmul]
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul u v =>
    have hu_hom : eS u.1 ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R d := by
      rw [← TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial R (Std R) bS d]
      exact ⟨u.1, TauCeti.Comodule.mem_symmetricPowerSubcomodule.mp u.2, rfl⟩
    have hv_hom : eD v.1 ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R d := by
      rw [← TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial R (StdDual R) bD d]
      exact ⟨v.1, TauCeti.Comodule.mem_symmetricPowerSubcomodule.mp v.2, rfl⟩
    have hu_eq : u = pS (eS.symm (eS u.1)) := by
      rw [AlgEquiv.symm_apply_apply]; exact (projSym_mem R (stdComodule R) bS d u).symm
    have hv_eq : v = pD (eD.symm (eD v.1)) := by
      rw [AlgEquiv.symm_apply_apply]; exact (projSym_mem R (stdDualComodule R) bD d v).symm
    rw [hu_eq, hv_eq, (eS u.1).as_sum, (eD v.1).as_sum, map_sum, map_sum, map_sum, map_sum,
      TensorProduct.sum_tmul]
    refine Submodule.sum_mem _ fun sL hsL ↦ ?_
    rw [TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun sD hsD ↦ ?_
    have hsL_deg : sL.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact (MvPolynomial.mem_homogeneousSubmodule d _).mp hu_hom (MvPolynomial.mem_support_iff.mp hsL)
    have hsD_deg : sD.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact (MvPolynomial.mem_homogeneousSubmodule d _).mp hv_hom (MvPolynomial.mem_support_iff.mp hsD)
    have hsmul : MvPolynomial.monomial sD ((eD v.1).coeff sD) =
        ((eD v.1).coeff sD) • MvPolynomial.monomial sD (1 : R) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul, TensorProduct.tmul_smul]
    exact Submodule.smul_mem _ _ (hmem_mon sL sD hsL_deg hsD_deg _)

lemma segreDegHom_eq_zero_iff (d : ℕ) (p : matrixCoordDegObj R 1 d) :
    segreDegHom R d p = 0 ↔ segreMv R p.1 = 0 := by
  let _ := stdComodule R; let _ := stdDualComodule R
  let _ := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
  let _ := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (StdDual R)
  let bS := Pi.basisFun R (Fin 2); let bD := bS.dualBasis
  let iS : symPowStd R d →ₗ[R] SymmetricAlgebra R (Std R) :=
    SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) d)
  let iD : symPowStdDual R d →ₗ[R] SymmetricAlgebra R (StdDual R) :=
    SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (StdDual R) d)
  let pS : SymmetricAlgebra R (Std R) →ₗ[R] symPowStd R d := projSym R (stdComodule R) bS d
  let pD : SymmetricAlgebra R (StdDual R) →ₗ[R] symPowStdDual R d := projSym R (stdDualComodule R) bD d
  let iSD : tensorGL2 R (symPowStd R d) (symPowStdDual R d) →ₗ[R]
      SymmetricAlgebra R (Std R) ⊗[R] SymmetricAlgebra R (StdDual R) :=
    { toFun := fun z ↦ TensorProduct.map iS iD z
      map_add' := fun a b ↦ map_add (TensorProduct.map iS iD) a b
      map_smul' := fun r a ↦ map_smul (TensorProduct.map iS iD) r a }
  let pSD : SymmetricAlgebra R (Std R) ⊗[R] SymmetricAlgebra R (StdDual R) →ₗ[R]
      tensorGL2 R (symPowStd R d) (symPowStdDual R d) :=
    { toFun := fun z ↦ TensorProduct.map pS pD z
      map_add' := fun a b ↦ map_add (TensorProduct.map pS pD) a b
      map_smul' := fun r a ↦ map_smul (TensorProduct.map pS pD) r a }
  let valp : matrixCoordRing R 1 := p.1
  have hpi₀ : (TensorProduct.map pS pD).comp (TensorProduct.map iS iD) = LinearMap.id :=
    TensorProduct.ext' fun x y ↦ by
      rw [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
      congr 1
      · exact projSym_mem R (stdComodule R) bS d x
      · exact projSym_mem R (stdDualComodule R) bD d y
  have hpi : pSD.comp iSD = LinearMap.id :=
    LinearMap.ext fun z ↦ by
      let z' : symPowStd R d ⊗[R] symPowStdDual R d := z
      change (TensorProduct.map pS pD).comp (TensorProduct.map iS iD) z' = z'
      rw [hpi₀, LinearMap.id_apply]
  have hval : iSD (segreDegHom R d p) = segreAlg R valp := by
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
    let u' : tensorGL2 R (symPowStd R d) (symPowStdDual R d) := u
    have hpi' : pSD (iSD u') = u' := LinearMap.congr_fun hpi u'
    change iSD (pSD (segreAlg R valp)) = segreAlg R valp
    change iSD u' = segreAlg R valp at hu
    rw [← hu, hpi']
  constructor
  · intro hp
    rw [show (p.1 : matrixCoordRing R 1) = valp from rfl, ← segreEquiv_segreAlg R valp, ← hval, hp, map_zero, map_zero]
  · intro hp
    have halg : segreAlg R valp = 0 := (segreEquiv R).injective (by rw [segreEquiv_segreAlg]; exact hp.trans (map_zero _).symm)
    calc segreDegHom R d p
        = pSD (iSD (segreDegHom R d p)) := (LinearMap.congr_fun hpi _).symm
      _ = pSD (segreAlg R valp) := by rw [hval]
      _ = 0 := by rw [halg, map_zero]

/-- In degrees `d < 2`, the Segre map identifies `R[M₂]_d ≅ Symᵈ(std) ⊗ Symᵈ(std∨)`. -/
theorem matrixCoordDegObj_one_iso_segre_of_lt_two {d : ℕ} (hd : d < 2) :
    Nonempty (matrixCoordDegObj R 1 d ≅ tensorGL2 R (symPowStd R d) (symPowStdDual R d)) := by
  refine ⟨isoOfBijectiveHom R (segreDegHom R d) ⟨?_, segreDegHom_surjective R d⟩⟩
  rw [injective_iff_map_eq_zero]
  intro p hp
  rw [segreDegHom_eq_zero_iff] at hp
  apply Subtype.ext
  let pv : matrixCoordRing R 1 := p.1
  change pv = 0
  ext m
  have hsum : segreMv R p.1 = ∑ s ∈ p.1.support, MvPolynomial.monomial (segreExp s) (p.1.coeff s) := by
    conv_lhs => rw [(p.1 : matrixCoordRing R 1).as_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ segreMv_monomial R s (p.1.coeff s)
  by_cases hm : m ∈ p.1.support
  · have hm_deg : m.degree < 2 := by
      have hd_eq : m.degree = d := by
        rw [Finsupp.degree_eq_weight_one]
        exact (MvPolynomial.mem_homogeneousSubmodule d p.1).mp p.2 (MvPolynomial.mem_support_iff.mp hm)
      omega
    have hcoeff := congrArg (fun f : MvPolynomial (Fin 2 ⊕ Fin 2) R ↦ f.coeff (segreExp m)) hp
    rw [hsum, MvPolynomial.coeff_sum, Finset.sum_eq_single m] at hcoeff
    · simpa using hcoeff
    · intro s hs hsm
      have hs_deg : s.degree < 2 := by
        have hd_eq : s.degree = d := by
          rw [Finsupp.degree_eq_weight_one]
          exact (MvPolynomial.mem_homogeneousSubmodule d p.1).mp p.2 (MvPolynomial.mem_support_iff.mp hs)
        omega
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro heq
      exact False.elim (hsm (segreExp_inj_of_reduced (isReducedMon_of_degree_lt_two hs_deg)
        (isReducedMon_of_degree_lt_two hm_deg) heq))
    · intro h; exact absurd hm h
  · exact MvPolynomial.notMem_support_iff.mp hm

end

end MatrixGoodFiltrationHelper

end RationalGL2
