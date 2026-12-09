module

public import Lib.General.Groups.RationalGL2.MatrixDetQuotientHelper1
public import Lib.General.Groups.RationalGL2.MatrixDetQuotientHelper4
import Lib.General.Groups.RationalGL2.GL2DualityIsos
import Lib.General.Groups.RationalGL2.GoodFiltrationAny
import Lib.General.Groups.RationalGL2.MatrixDetQuotientHelper3
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Helper part 5 for `MatrixDetQuotient`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace MatrixDetQuotientHelper

universe u

section

variable (k : Type u) [Field k]

lemma liftMon_segreAlgOne (n : ℕ) (m₁ m₂ : Fin 2 →₀ ℕ)
    (hm₁ : m₁.degree = n) (hm₂ : m₂.degree = n) :
    ∃ p : matrixCoordDegObj k 1 n,
      segreAlgOne k p.1 =
        (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin 2))).symm (MvPolynomial.monomial m₁ 1) ⊗ₜ[k]
          (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin 2)).dualBasis).symm (MvPolynomial.monomial m₂ 1) := by
  let bS := Pi.basisFun k (Fin 2); let bD := bS.dualBasis
  let eS := SymmetricAlgebra.equivMvPolynomial bS
  let eD := SymmetricAlgebra.equivMvPolynomial bD
  induction n generalizing m₁ m₂ with
  | zero =>
    have hm10 : m₁ = 0 := by
      ext a
      have hd : ∑ j : Fin 2, m₁ j = 0 := by
        simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype] using hm₁
      have hle : m₁ a ≤ ∑ j : Fin 2, m₁ j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
      simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
    have hm20 : m₂ = 0 := by
      ext a
      have hd : ∑ j : Fin 2, m₂ j = 0 := by
        simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype] using hm₂
      have hle : m₂ a ≤ ∑ j : Fin 2, m₂ j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
      simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
    subst hm10; subst hm20
    refine ⟨⟨((1 : matrixCoordRing k 1) : matrixCoordExtObj k k 1),
      (MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (MvPolynomial.isHomogeneous_one _ _)⟩, ?_⟩
    change segreAlgOne k (1 : matrixCoordRing k 1) =
      eS.symm (MvPolynomial.monomial 0 1) ⊗ₜ[k] eD.symm (MvPolynomial.monomial 0 1)
    simp only [map_one, MvPolynomial.monomial_zero', ← MvPolynomial.algebraMap_eq]
    exact Algebra.TensorProduct.one_def
  | succ n ih =>
    have hex₁ : ∃ a : Fin 2, 0 < m₁ a := by
      by_contra h
      push Not at h
      have hm0 : m₁.degree = 0 := by
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        exact Finset.sum_eq_zero fun a _ ↦ by simp [Nat.eq_zero_of_le_zero (h a)]
      omega
    have hex₂ : ∃ b : Fin 2, 0 < m₂ b := by
      by_contra h
      push Not at h
      have hm0 : m₂.degree = 0 := by
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        exact Finset.sum_eq_zero fun b _ ↦ by simp [Nat.eq_zero_of_le_zero (h b)]
      omega
    obtain ⟨a, ha⟩ := hex₁
    obtain ⟨b, hb⟩ := hex₂
    let m₁' := m₁ - Finsupp.single a 1
    let m₂' := m₂ - Finsupp.single b 1
    have hm1'_add : m₁' + Finsupp.single a 1 = m₁ := by
      ext x; rcases eq_or_ne x a with rfl | hne
      · simp [m₁']; omega
      · simp [m₁', hne]
    have hm2'_add : m₂' + Finsupp.single b 1 = m₂ := by
      ext x; rcases eq_or_ne x b with rfl | hne
      · simp [m₂']; omega
      · simp [m₂', hne]
    have hm₁' : m₁'.degree = n := by
      have hdeg := congrArg Finsupp.degree hm1'_add
      simp only [Finsupp.degree_eq_weight_one, map_add] at hdeg
      simp only [← Finsupp.degree_eq_weight_one, Finsupp.degree_single] at hdeg
      omega
    have hm₂' : m₂'.degree = n := by
      have hdeg := congrArg Finsupp.degree hm2'_add
      simp only [Finsupp.degree_eq_weight_one, map_add] at hdeg
      simp only [← Finsupp.degree_eq_weight_one, Finsupp.degree_single] at hdeg
      omega
    obtain ⟨p', hp'⟩ := ih m₁' m₂' hm₁' hm₂'
    let p1 : matrixCoordRing k 1 := p'.1
    let q1 : matrixCoordRing k 1 := p1 * MvPolynomial.X ((0 : Fin 1), a, b)
    refine ⟨⟨(q1 : matrixCoordExtObj k k 1),
      ((MvPolynomial.mem_homogeneousSubmodule n p1).mp p'.2).mul
        (MvPolynomial.isHomogeneous_X k ((0 : Fin 1), a, b))⟩, ?_⟩
    change segreAlgOne k (p1 * MvPolynomial.X ((0 : Fin 1), a, b)) = _
    rw [map_mul, (hp' : segreAlgOne k p1 = _), segreAlgOne, MvPolynomial.aeval_X,
      Algebra.TensorProduct.tmul_mul_tmul]
    congr 1
    · apply eS.injective
      dsimp [eS]
      rw [map_mul, AlgEquiv.apply_symm_apply, SymmetricAlgebra.equivMvPolynomial_ι, ← hm1'_add]
      fin_cases a <;> simp [bS, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
    · apply eD.injective
      dsimp [eD, bD, bS]
      rw [map_mul, AlgEquiv.apply_symm_apply, SymmetricAlgebra.equivMvPolynomial_ι, ← hm2'_add]
      change (MvPolynomial.monomial m₂' 1 * bD.constr k MvPolynomial.X (bD b)) = _
      rw [bD.constr_basis]
      simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]

lemma hasGoodFiltration_matrixCoordQuotDet_one_one (d : ℕ) :
    HasGoodFiltration k (matrixCoordQuotDetDegObj k 1 1 d) := by
  let _ := stdComodule k; let _ := stdDualComodule k
  let _ := TauCeti.Comodule.symmetricAlgebra k (OGL2 k) (Std k)
  let _ := TauCeti.Comodule.symmetricAlgebra k (OGL2 k) (StdDual k)
  let _ := (detPrefixDegSubcomodule k 1 1 d).instComoduleQuotient
  let bS := Pi.basisFun k (Fin 2); let bD := bS.dualBasis
  let pS : SymmetricAlgebra k (Std k) →ₗ[k] symPowStd k d := projSymPow k (stdComodule k) bS d
  let pD : SymmetricAlgebra k (StdDual k) →ₗ[k] symPowStdDual k d := projSymPow k (stdDualComodule k) bD d
  let iS : symPowStd k d →ₗ[k] SymmetricAlgebra k (Std k) :=
    SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) (Std k) d)
  let iD : symPowStdDual k d →ₗ[k] SymmetricAlgebra k (StdDual k) :=
    SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) (StdDual k) d)
  have hpi : (TensorProduct.map pS pD).comp (TensorProduct.map iS iD) = LinearMap.id :=
    TensorProduct.ext' fun x y ↦ by
      rw [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
      congr 1
      · exact projSymPow_mem k (stdComodule k) bS d x
      · exact projSymPow_mem k (stdDualComodule k) bD d y
  have hval (q : matrixCoordDegObj k 1 d) :
      TensorProduct.map iS iD (TensorProduct.map pS pD (segreAlgOne k q.1)) = segreAlgOne k q.1 := by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    have hcompS : iS.comp pS = (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Std k) d).subtype.comp
        (projSymAlg k bS d) := comp_projSymPow k (stdComodule k) bS d
    have hcompD : iD.comp pD = (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (StdDual k) d).subtype.comp
        (projSymAlg k bD d) := comp_projSymPow k (stdDualComodule k) bD d
    rw [hcompS, hcompD, TensorProduct.map_comp, LinearMap.comp_apply]
    exact segreDegOne_val k d q
  let eS := SymmetricAlgebra.equivMvPolynomial bS
  let eD := SymmetricAlgebra.equivMvPolynomial bD
  let mvSum : MvPolynomial (Fin 2) k ⊗[k] MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2 ⊕ Fin 2) k :=
    AlgEquiv.ofAlgHom
      (Algebra.TensorProduct.lift (MvPolynomial.rename Sum.inl) (MvPolynomial.rename Sum.inr)
        (fun _ _ ↦ Commute.all _ _))
      (MvPolynomial.aeval (Sum.elim (fun a ↦ MvPolynomial.X a ⊗ₜ[k] 1) (fun b ↦ 1 ⊗ₜ[k] MvPolynomial.X b)))
      (MvPolynomial.algHom_ext fun i ↦ by cases i <;> simp)
      (Algebra.TensorProduct.ext (MvPolynomial.algHom_ext fun a ↦ by simp)
        (MvPolynomial.algHom_ext fun b ↦ by simp))
  let eIdx : Fin 2 ⊕ Fin 2 ≃ (Fin 1 × Fin 2) ⊕ (Fin 1 × Fin 2) :=
    { toFun := Sum.elim (fun a ↦ Sum.inl (0, a)) (fun b ↦ Sum.inr (0, b))
      invFun := Sum.elim (fun x : Fin 1 × Fin 2 ↦ Sum.inl x.2) (fun y : Fin 1 × Fin 2 ↦ Sum.inr y.2)
      left_inv := fun i ↦ by cases i <;> rfl
      right_inv := fun i ↦ by
        rcases i with ⟨i, a⟩ | ⟨i, b⟩ <;> [have hi : i = 0 := Subsingleton.elim i 0;
          have hi : i = 0 := Subsingleton.elim i 0] <;> subst hi <;> rfl }
  let Ψ : SymmetricAlgebra k (Std k) ⊗[k] SymmetricAlgebra k (StdDual k) ≃ₐ[k] vecCovecRing k 1 :=
    (Algebra.TensorProduct.congr eS eD).trans (mvSum.trans (MvPolynomial.renameEquiv k eIdx))
  have hΨ_comp : Ψ.toAlgHom.comp (segreAlgOne k) = segreMultiAlgHom k 1 := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, a, b⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      segreAlgOne, segreMultiAlgHom, MvPolynomial.aeval_X]
    change MvPolynomial.renameEquiv k eIdx (mvSum ((Algebra.TensorProduct.congr eS eD)
      (SymmetricAlgebra.ι k (Std k) (bS a) ⊗ₜ[k] SymmetricAlgebra.ι k (StdDual k) (bD b)))) = _
    simp [eS, eD, mvSum, eIdx]
  let segreHom := segreDegOneHom k d
  have hker : ∀ p ∈ detPrefixDegSubcomodule k 1 1 d, segreHom p = 0 := fun p hp ↦ by
    have h0 : TensorProduct.map iS iD (segreHom p) = 0 := by
      change TensorProduct.map iS iD (TensorProduct.map pS pD (segreAlgOne k p.1)) = 0
      rw [hval]
      apply Ψ.injective
      rw [map_zero]
      change (Ψ.toAlgHom.comp (segreAlgOne k)) p.1 = 0
      rw [hΨ_comp]
      have hp_id : (p.1 : matrixCoordRing k 1) ∈ detPrefixIdeal k 1 1 :=
        (mem_detPrefixDegSubcomodule_iff k 1 1 d p).mp hp
      rw [← ker_segreMultiAlgHom_eq_detIdeal_aux k 1] at hp_id
      exact hp_id
    have h1 := congrArg (TensorProduct.map pS pD) h0
    erw [← LinearMap.comp_apply, hpi, LinearMap.id_apply, map_zero] at h1
    exact h1
  let _ := (symPowStd k d).instComodule
  let _ := (symPowStdDual k d).instComodule
  let _ := TauCeti.Comodule.tensor k (OGL2 k) (symPowStd k d) (symPowStdDual k d)
  let qHom : matrixCoordQuotDetDegObj k 1 1 d ⟶ tensorGL2 k (symPowStd k d) (symPowStdDual k d) :=
    TauCeti.ComoduleCat.ofHom k (OGL2 k) ((detPrefixDegSubcomodule k 1 1 d).liftQ segreHom hker)
  have hlift (p : matrixCoordDegObj k 1 d) : qHom (Submodule.Quotient.mk p) = segreHom p := by
    erw [TauCeti.Subcomodule.liftQ_apply]
    rfl
  have hbij : Function.Bijective qHom := by
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨p₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x₁
      obtain ⟨p₂, rfl⟩ := Submodule.Quotient.mk_surjective _ x₂
      rw [hlift, hlift] at hx
      change TensorProduct.map pS pD (segreAlgOne k p₁.1) =
        TensorProduct.map pS pD (segreAlgOne k p₂.1) at hx
      let sub1 : matrixCoordDegObj k 1 d →ₗ[k] matrixCoordRing k 1 :=
        SMulMemClass.subtype (matrixCoordDegSubcomodule k k 1 d)
      have hx' : (TensorProduct.map pS pD ∘ₗ (segreAlgOne k).toLinearMap ∘ₗ sub1) (p₁ - p₂) = 0 := by
        rw [map_sub]
        change TensorProduct.map pS pD (segreAlgOne k p₁.1) -
          TensorProduct.map pS pD (segreAlgOne k p₂.1) = 0
        rw [hx, sub_self]
      have hval' : segreAlgOne k (p₁ - p₂).1 = 0 := by
        rw [← hval (p₁ - p₂)]
        exact congrArg (TensorProduct.map iS iD) hx' |>.trans (map_zero _)
      have hseg : segreMultiAlgHom k 1 (p₁ - p₂).1 = 0 := by
        have hcomp : segreMultiAlgHom k 1 (p₁ - p₂).1 = Ψ (segreAlgOne k (p₁ - p₂).1) := by
          rw [← hΨ_comp]; rfl
        rw [hcomp, hval', map_zero]
      have hmem : p₁ - p₂ ∈ detPrefixDegSubcomodule k 1 1 d := by
        rw [mem_detPrefixDegSubcomodule_iff, ← ker_segreMultiAlgHom_eq_detIdeal_aux k 1]
        exact hseg
      change (Submodule.Quotient.mk p₁ :
        _ ⧸ (detPrefixDegSubcomodule k 1 1 d).toSubmodule) = Submodule.Quotient.mk p₂
      rw [Submodule.Quotient.eq]
      exact hmem
    · let sub1 : matrixCoordDegObj k 1 d →ₗ[k] matrixCoordRing k 1 :=
        SMulMemClass.subtype (matrixCoordDegSubcomodule k k 1 d)
      have hsurj_tensor : TensorProduct.map iS iD z ∈
          LinearMap.range ((segreAlgOne k).toLinearMap.comp sub1) := by
        induction z using TensorProduct.inductionOn with
        | add z₁ z₂ hz₁ hz₂ => rw [map_add]; exact Submodule.add_mem _ hz₁ hz₂
        | tmul x y =>
          let x0 : SymmetricAlgebra k (Std k) := iS x
          let y0 : SymmetricAlgebra k (StdDual k) := iD y
          have hx0_mem : x0 ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Std k) d := by
            rw [← TauCeti.Comodule.mem_symmetricPowerSubcomodule (H := OGL2 k)]
            exact Subtype.prop x
          have hy0_mem : y0 ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k (StdDual k) d := by
            rw [← TauCeti.Comodule.mem_symmetricPowerSubcomodule (H := OGL2 k)]
            exact Subtype.prop y
          have hx : eS x0 ∈ MvPolynomial.homogeneousSubmodule (Fin 2) k d := by
            rw [← TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial k (Std k) bS d]
            exact ⟨x0, hx0_mem, rfl⟩
          have hy : eD y0 ∈ MvPolynomial.homogeneousSubmodule (Fin 2) k d := by
            rw [← TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial k (StdDual k) bD d]
            exact ⟨y0, hy0_mem, rfl⟩
          have hx_sum : x0 = ∑ m₁ ∈ (eS x0).support,
              (eS x0).coeff m₁ • eS.symm (MvPolynomial.monomial m₁ 1) := by
            apply eS.injective
            rw [map_sum]
            conv_lhs => rw [(eS x0).as_sum]
            refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
            rw [map_smul, AlgEquiv.apply_symm_apply, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          have hy_sum : y0 = ∑ m₂ ∈ (eD y0).support,
              (eD y0).coeff m₂ • eD.symm (MvPolynomial.monomial m₂ 1) := by
            apply eD.injective
            rw [map_sum]
            conv_lhs => rw [(eD y0).as_sum]
            refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
            rw [map_smul, AlgEquiv.apply_symm_apply, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          change x0 ⊗ₜ[k] y0 ∈ _
          rw [hx_sum, hy_sum, TensorProduct.sum_tmul]
          refine Submodule.sum_mem _ fun m₁ hm₁ ↦ ?_
          rw [TensorProduct.tmul_sum]
          refine Submodule.sum_mem _ fun m₂ hm₂ ↦ ?_
          rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← smul_assoc]
          refine Submodule.smul_mem _ _ ?_
          have hdm1 : m₁.degree = d := by
            rw [Finsupp.degree_eq_weight_one]
            exact (MvPolynomial.mem_homogeneousSubmodule d _).mp hx (MvPolynomial.mem_support_iff.mp hm₁)
          have hdm2 : m₂.degree = d := by
            rw [Finsupp.degree_eq_weight_one]
            exact (MvPolynomial.mem_homogeneousSubmodule d _).mp hy (MvPolynomial.mem_support_iff.mp hm₂)
          obtain ⟨p, hp⟩ := liftMon_segreAlgOne k d m₁ m₂ hdm1 hdm2
          exact ⟨p, hp⟩
      obtain ⟨(p : matrixCoordDegObj k 1 d), hp⟩ := hsurj_tensor
      refine ⟨Submodule.Quotient.mk p, ?_⟩
      rw [hlift]
      change TensorProduct.map pS pD (segreAlgOne k p.1) = z
      have h1 : TensorProduct.map pS pD ((segreAlgOne k).toLinearMap (sub1 p)) =
          TensorProduct.map pS pD (TensorProduct.map iS iD (z : symPowStd k d ⊗[k] symPowStdDual k d)) :=
        congrArg (TensorProduct.map pS pD) hp
      have h2 : TensorProduct.map pS pD (TensorProduct.map iS iD (z : symPowStd k d ⊗[k] symPowStdDual k d)) = z := by
        erw [← LinearMap.comp_apply, hpi, LinearMap.id_apply]
      exact h1.trans h2
  exact hasGoodFiltration_of_iso (isoOfBijectiveHom k qHom hbij)
    (hasGoodFiltration_tensor_any k (hasGoodFiltration_symPowStd k d) (hasGoodFiltration_symPowStdDual k d))

lemma hasGoodFiltration_matrixCoordQuotDet_one (m d : ℕ) :
    HasGoodFiltration k (matrixCoordQuotDetDegObj k 1 m d) := by
  cases m with
  | zero =>
    let _ := (detPrefixDegSubcomodule k 1 0 d).instComoduleQuotient
    have hbot : ∀ p : matrixCoordDegObj k 1 d, p ∈ detPrefixDegSubcomodule k 1 0 d → p = 0 := fun p hp ↦ by
      let p0 : matrixCoordRing k 1 := p.1
      have hp0 : p0 ∈ detPrefixIdeal k 1 0 :=
        (mem_detPrefixDegSubcomodule_iff k 1 0 d p).mp hp
      have h0 : {p | ∃ i : Fin 1, i.1 < 0 ∧ p = matDet k i} = (∅ : Set (matrixCoordRing k 1)) := by
        ext q; simp
      rw [detPrefixIdeal, h0, Ideal.span_empty, Ideal.mem_bot] at hp0
      exact Subtype.ext (by change (p.1 : matrixCoordRing k 1) = 0; exact hp0)
    let q : matrixCoordDegObj k 1 d ⟶ matrixCoordQuotDetDegObj k 1 0 d :=
      TauCeti.ComoduleCat.ofHom k (OGL2 k) (detPrefixDegSubcomodule k 1 0 d).mkQ
    have hbij : Function.Bijective q :=
      ⟨fun a b hab ↦ by
        have h' : (Submodule.Quotient.mk a :
            _ ⧸ (detPrefixDegSubcomodule k 1 0 d).toSubmodule) = Submodule.Quotient.mk b := hab
        rw [Submodule.Quotient.eq] at h'
        exact sub_eq_zero.mp (hbot _ h'),
       fun z ↦ Submodule.Quotient.mk_surjective _ z⟩
    exact hasGoodFiltration_of_iso (isoOfBijectiveHom k q hbij).symm (hasGoodFiltration_matrixCoordDegObj_one k d)
  | succ m' =>
    let _ := (detPrefixDegSubcomodule k 1 (m' + 1) d).instComoduleQuotient
    let _ := (detPrefixDegSubcomodule k 1 1 d).instComoduleQuotient
    have heq_sub : ∀ p : matrixCoordDegObj k 1 d,
        p ∈ detPrefixDegSubcomodule k 1 (m' + 1) d ↔ p ∈ detPrefixDegSubcomodule k 1 1 d := by
      intro p
      simp only [mem_detPrefixDegSubcomodule_iff]
      have hid : detPrefixIdeal k 1 (m' + 1) = detPrefixIdeal k 1 1 := by
        simp only [detPrefixIdeal]
        congr 1; ext q
        refine ⟨fun ⟨i, _, hq⟩ ↦ ⟨i, Subsingleton.elim i 0 ▸ Nat.zero_lt_one, hq⟩,
          fun ⟨i, _, hq⟩ ↦ ⟨i, Subsingleton.elim i 0 ▸ Nat.zero_lt_succ m', hq⟩⟩
      rw [hid]
    let φ : matrixCoordQuotDetDegObj k 1 (m' + 1) d ⟶ matrixCoordQuotDetDegObj k 1 1 d :=
      TauCeti.ComoduleCat.ofHom k (OGL2 k)
        ((detPrefixDegSubcomodule k 1 (m' + 1) d).liftQ (detPrefixDegSubcomodule k 1 1 d).mkQ
          (fun p hp ↦ (Submodule.Quotient.mk_eq_zero _).mpr ((heq_sub p).mp hp)))
    have hbij : Function.Bijective φ :=
      ⟨fun x₁ x₂ hx ↦ by
        obtain ⟨p₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x₁
        obtain ⟨p₂, rfl⟩ := Submodule.Quotient.mk_surjective _ x₂
        have hx' : (Submodule.Quotient.mk p₁ :
            _ ⧸ (detPrefixDegSubcomodule k 1 1 d).toSubmodule) = Submodule.Quotient.mk p₂ := by
          erw [TauCeti.Subcomodule.liftQ_apply, TauCeti.Subcomodule.liftQ_apply] at hx
          exact hx
        rw [Submodule.Quotient.eq] at hx'
        change (Submodule.Quotient.mk p₁ :
          _ ⧸ (detPrefixDegSubcomodule k 1 (m' + 1) d).toSubmodule) = Submodule.Quotient.mk p₂
        rw [Submodule.Quotient.eq]
        exact (heq_sub _).mpr hx',
       fun z ↦ by
        obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        refine ⟨(Submodule.Quotient.mk p :
          (matrixCoordDegObj k 1 d : Type u) ⧸ (detPrefixDegSubcomodule k 1 (m' + 1) d).toSubmodule), ?_⟩
        erw [TauCeti.Subcomodule.liftQ_apply]
        rfl⟩
    exact hasGoodFiltration_of_iso (isoOfBijectiveHom k φ hbij)
      (hasGoodFiltration_matrixCoordQuotDet_one_one k d)

noncomputable def splitVarEquiv (r : ℕ) :
    Fin (r + 1) × Fin 2 × Fin 2 ≃ (Fin r × Fin 2 × Fin 2) ⊕ (Fin 1 × Fin 2 × Fin 2) where
  toFun := fun ⟨i, a, b⟩ ↦ Fin.lastCases (Sum.inr (0, a, b)) (fun j ↦ Sum.inl (j, a, b)) i
  invFun := Sum.elim (fun ⟨j, a, b⟩ ↦ (j.castSucc, a, b)) (fun ⟨_, a, b⟩ ↦ (Fin.last r, a, b))
  left_inv := fun ⟨i, a, b⟩ ↦ by
    refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv := fun x ↦ by
    rcases x with ⟨j, a, b⟩ | ⟨i, a, b⟩
    · simp
    · have hi : i = 0 := Subsingleton.elim i 0
      subst hi; simp

end

end MatrixDetQuotientHelper

end RationalGL2
