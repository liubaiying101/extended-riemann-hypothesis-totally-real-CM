module

public import Lib.General.Groups.RationalGL2.ClebschGordan
public import Lib.General.Groups.RationalGL2.MatrixDetQuotientHelper1
public import Lib.General.Groups.RationalGL2.MatrixDetQuotientHelper8
import Lib.General.Groups.RationalGL2.GoodFiltrationAny
import Lib.General.Groups.RationalGL2.MatrixDetQuotientHelper3
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs

/-!
# Helper part 9 for `MatrixDetQuotient`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace MatrixDetQuotientHelper

universe u

section

variable (k : Type u) [Field k]

lemma hasGoodFiltration_matrixCoordQuotDet_succ (r m d : ℕ)
    (ih : ∀ m' d', HasGoodFiltration k (matrixCoordQuotDetDegObj k r m' d')) :
    HasGoodFiltration k (matrixCoordQuotDetDegObj k (r + 1) m d) := by
  let m₁ := min m r
  let m₂ := if m ≤ r then 0 else 1
  let _ := (detPrefixDegSubcomodule k (r + 1) m d).instComoduleQuotient
  let eR := splitRingEquiv k r
  let A (n : ℕ) := matrixCoordDegObj k r n
  let B (n : ℕ) := matrixCoordDegObj k 1 n
  let QA (n : ℕ) := matrixCoordQuotDetDegObj k r m₁ n
  let QB (n : ℕ) := matrixCoordQuotDetDegObj k 1 m₂ n
  let qA (a : Fin (d + 1)) : A a.1 ⟶ QA a.1 :=
    TauCeti.ComoduleCat.ofHom k (OGL2 k) (detPrefixDegSubcomodule k r m₁ a.1).mkQ
  let qB (a : Fin (d + 1)) : B (d - a.1) ⟶ QB (d - a.1) :=
    TauCeti.ComoduleCat.ofHom k (OGL2 k) (detPrefixDegSubcomodule k 1 m₂ (d - a.1)).mkQ
  let qR : matrixCoordDegObj k (r + 1) d ⟶ matrixCoordQuotDetDegObj k (r + 1) m d :=
    TauCeti.ComoduleCat.ofHom k (OGL2 k) (detPrefixDegSubcomodule k (r + 1) m d).mkQ
  have heq_det_inl (i : Fin r) : eR (matDet k i ⊗ₜ[k] (1 : matrixCoordRing k 1)) = matDet k i.castSucc := by
    simp [eR, splitRingEquiv, matDet, coordMat, Matrix.det_fin_two, splitVarEquiv]
  have heq_det_inr : eR ((1 : matrixCoordRing k r) ⊗ₜ[k] matDet k 0) = matDet k (Fin.last r) := by
    simp [eR, splitRingEquiv, matDet, coordMat, Matrix.det_fin_two, splitVarEquiv]
  have hkerA_p (a : Fin (d + 1)) (u : A a.1) (v : B (d - a.1)) (hu : qA a u = 0) :
      (splitDegIncl k r d a ≫ qR) (u ⊗ₜ[k] v) = 0 := by
    change (Submodule.Quotient.mk (splitDegIncl k r d a (u ⊗ₜ[k] v)) :
      _ ⧸ (detPrefixDegSubcomodule k (r + 1) m d).toSubmodule) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine (mem_detPrefixDegSubcomodule_iff k (r + 1) m d _).mpr ?_
    let u0 : matrixCoordRing k r := u.1
    let v0 : matrixCoordRing k 1 := v.1
    have hu' : u0 ∈ detPrefixIdeal k r m₁ :=
      (mem_detPrefixDegSubcomodule_iff k r m₁ a.1 _).mp ((Submodule.Quotient.mk_eq_zero _).mp hu)
    have hincl : ((splitDegIncl k r d a (u ⊗ₜ[k] v)).1 : matrixCoordRing k (r + 1)) =
        eR (u0 ⊗ₜ[k] v0) :=
      splitDegIncl_apply_val k r d a (u ⊗ₜ[k] v)
    have hmul_uv : (u0 ⊗ₜ[k] v0 : matrixCoordRing k r ⊗[k] matrixCoordRing k 1) =
        (u0 ⊗ₜ[k] (1 : matrixCoordRing k 1)) * ((1 : matrixCoordRing k r) ⊗ₜ[k] v0) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hmem : eR (u0 ⊗ₜ[k] (1 : matrixCoordRing k 1)) * eR ((1 : matrixCoordRing k r) ⊗ₜ[k] v0) ∈
        detPrefixIdeal k (r + 1) m := by
      refine Ideal.mul_mem_right _ _ ?_
      rw [detPrefixIdeal, Submodule.mem_span_set] at hu'
      obtain ⟨c, hc_supp, hc_sum⟩ := hu'
      rw [← hc_sum, Finsupp.sum, TensorProduct.sum_tmul, map_sum]
      refine Ideal.sum_mem _ fun q hq ↦ ?_
      obtain ⟨i, hi, rfl⟩ := hc_supp hq
      rw [smul_eq_mul, ← mul_one (1 : matrixCoordRing k 1), ← Algebra.TensorProduct.tmul_mul_tmul,
        map_mul, heq_det_inl]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i.castSucc, lt_of_lt_of_le hi (min_le_left m r), rfl⟩)
    rw [← map_mul, ← hmul_uv, ← hincl] at hmem
    exact hmem
  have hkerB_p (a : Fin (d + 1)) (u : A a.1) (v : B (d - a.1)) (hv : qB a v = 0) :
      (splitDegIncl k r d a ≫ qR) (u ⊗ₜ[k] v) = 0 := by
    change (Submodule.Quotient.mk (splitDegIncl k r d a (u ⊗ₜ[k] v)) :
      _ ⧸ (detPrefixDegSubcomodule k (r + 1) m d).toSubmodule) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine (mem_detPrefixDegSubcomodule_iff k (r + 1) m d _).mpr ?_
    let u0 : matrixCoordRing k r := u.1
    let v0 : matrixCoordRing k 1 := v.1
    have hv' : v0 ∈ detPrefixIdeal k 1 m₂ :=
      (mem_detPrefixDegSubcomodule_iff k 1 m₂ (d - a.1) _).mp ((Submodule.Quotient.mk_eq_zero _).mp hv)
    have hincl : ((splitDegIncl k r d a (u ⊗ₜ[k] v)).1 : matrixCoordRing k (r + 1)) =
        eR (u0 ⊗ₜ[k] v0) :=
      splitDegIncl_apply_val k r d a (u ⊗ₜ[k] v)
    have hmul_uv : (u0 ⊗ₜ[k] v0 : matrixCoordRing k r ⊗[k] matrixCoordRing k 1) =
        (u0 ⊗ₜ[k] (1 : matrixCoordRing k 1)) * ((1 : matrixCoordRing k r) ⊗ₜ[k] v0) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hmem : eR (u0 ⊗ₜ[k] (1 : matrixCoordRing k 1)) * eR ((1 : matrixCoordRing k r) ⊗ₜ[k] v0) ∈
        detPrefixIdeal k (r + 1) m := by
      refine Ideal.mul_mem_left _ _ ?_
      rw [detPrefixIdeal, Submodule.mem_span_set] at hv'
      obtain ⟨c, hc_supp, hc_sum⟩ := hv'
      rw [← hc_sum, Finsupp.sum, TensorProduct.tmul_sum, map_sum]
      refine Ideal.sum_mem _ fun q hq ↦ ?_
      obtain ⟨j, hj, rfl⟩ := hc_supp hq
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0
      have hm_gt : r < m := by
        dsimp [m₂] at hj; split_ifs at hj with hle
        · omega
        · exact lt_of_not_ge hle
      rw [smul_eq_mul, ← mul_one (1 : matrixCoordRing k r), ← Algebra.TensorProduct.tmul_mul_tmul,
        map_mul, heq_det_inr]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨Fin.last r, hm_gt, rfl⟩)
    rw [← map_mul, ← hmul_uv, ← hincl] at hmem
    exact hmem
  let ι_Q (a : Fin (d + 1)) : tensorGL2 k (QA a.1) (QB (d - a.1)) ⟶ matrixCoordQuotDetDegObj k (r + 1) m d :=
    (tensor_map_quot_lift k (qA a) (Submodule.Quotient.mk_surjective _)
      (qB a) (Submodule.Quotient.mk_surjective _) (splitDegIncl k r d a ≫ qR)
      (hkerA_p a) (hkerB_p a)).choose
  have hι_Q (a : Fin (d + 1)) : tensorMapGL2 k (qA a) (qB a) ≫ ι_Q a = splitDegIncl k r d a ≫ qR :=
    (tensor_map_quot_lift k (qA a) (Submodule.Quotient.mk_surjective _)
      (qB a) (Submodule.Quotient.mk_surjective _) (splitDegIncl k r d a ≫ qR)
      (hkerA_p a) (hkerB_p a)).choose_spec
  let π_Q (a : Fin (d + 1)) : matrixCoordQuotDetDegObj k (r + 1) m d ⟶ tensorGL2 k (QA a.1) (QB (d - a.1)) :=
    let _ := (QA a.1).instComodule
    let _ := (QB (d - a.1)).instComodule
    let _ := TauCeti.Comodule.tensor k (OGL2 k) (QA a.1) (QB (d - a.1))
    (detPrefixDegSubcomodule k (r + 1) m d).liftQ
      (splitDegProj k r d a ≫ tensorMapGL2 k (qA a) (qB a)) fun p hp ↦ by
        let p0 : matrixCoordRing k (r + 1) := p.1
        have hp_id : p0 ∈ detPrefixIdeal k (r + 1) m :=
          (mem_detPrefixDegSubcomodule_iff k (r + 1) m d p).mp hp
        rw [detPrefixIdeal, Submodule.mem_span_set] at hp_id
        obtain ⟨c, hc_supp, hc_sum⟩ := hp_id
        let prA : matrixCoordRing k r →ₗ[k] A a.1 := (projDegHom k r a.1).toLinearMap
        let prB : matrixCoordRing k 1 →ₗ[k] B (d - a.1) := (projDegHom k 1 (d - a.1)).toLinearMap
        let pr : matrixCoordRing k r ⊗[k] matrixCoordRing k 1 →ₗ[k] tensorGL2 k (A a.1) (B (d - a.1)) :=
          TensorProduct.map prA prB
        have hpr (x : matrixCoordRing k r) (y : matrixCoordRing k 1) :
            pr (x ⊗ₜ[k] y) = (prA x ⊗ₜ[k] prB y : ↑(tensorGL2 k (A a.1) (B (d - a.1))).toSemimoduleCat) :=
          TensorProduct.map_tmul prA prB x y
        have hterm (q : matrixCoordRing k (r + 1)) (hq : q ∈ (c.support : Set (matrixCoordRing k (r + 1)))) :
            tensorMapGL2 k (qA a) (qB a) (pr (eR.symm (c q • q))) = 0 := by
          obtain ⟨j, hj, rfl⟩ := hc_supp hq
          rw [smul_eq_mul, map_mul]
          refine Fin.lastCases (fun hlast ↦ ?_) (fun i hi ↦ ?_) j hj
          · have hm_gt : r < m := lt_of_le_of_lt (by simp) hlast
            have hm₂ : 0 < m₂ := by dsimp [m₂]; split_ifs <;> omega
            have hdet : eR.symm (matDet k (Fin.last r)) = (1 : matrixCoordRing k r) ⊗ₜ[k] matDet k 0 := by
              rw [← heq_det_inr, eR.symm_apply_apply]
            rw [hdet]
            generalize eR.symm (c (matDet k (Fin.last r))) = z
            induction z using TensorProduct.inductionOn with
            | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, add_zero]
            | tmul u v =>
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
              rw [hpr]
              change qA a (projDegHom k r a.1 u) ⊗ₜ[k] qB a (projDegHom k 1 (d - a.1) (v * matDet k 0)) = 0
              have hv0 : qB a (projDegHom k 1 (d - a.1) (v * matDet k 0)) = 0 := by
                change (Submodule.Quotient.mk (projDegHom k 1 (d - a.1) (v * matDet k 0)) :
                  _ ⧸ (detPrefixDegSubcomodule k 1 m₂ (d - a.1)).toSubmodule) = 0
                rw [Submodule.Quotient.mk_eq_zero]
                refine (mem_detPrefixDegSubcomodule_iff k 1 m₂ (d - a.1) _).mpr ?_
                change MvPolynomial.homogeneousComponent (d - a.1) (v * matDet k 0) ∈ detPrefixIdeal k 1 m₂
                rcases Nat.lt_or_ge (d - a.1) 2 with hlt | hge
                · have hc0 : MvPolynomial.homogeneousComponent (d - a.1) (v * matDet k 0) = 0 := by
                    rcases (by omega : d - a.1 = 0 ∨ d - a.1 = 1) with h | h <;> rw [h]
                    · exact homogeneousComponent_mul_degTwo v (matDet k 0) (matDet_isHomogeneous k 0) 0
                    · exact homogeneousComponent_mul_degTwo v (matDet k 0) (matDet_isHomogeneous k 0) 1
                  rw [hc0]; exact Ideal.zero_mem _
                · obtain ⟨d', hd'⟩ : ∃ d', d - a.1 = d' + 2 := ⟨d - a.1 - 2, (Nat.sub_add_cancel hge).symm⟩
                  have hk : MvPolynomial.homogeneousComponent (d - a.1) (v * matDet k 0) =
                      MvPolynomial.homogeneousComponent d' v * matDet k 0 := by
                    rw [hd']
                    exact homogeneousComponent_mul_degTwo v (matDet k 0) (matDet_isHomogeneous k 0) (d' + 2)
                  rw [hk]
                  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, hm₂, rfl⟩)
              rw [hv0, TensorProduct.tmul_zero]
          · have hi' : i.1 < m₁ := lt_min hi i.2
            have hdet : eR.symm (matDet k i.castSucc) = matDet k i ⊗ₜ[k] (1 : matrixCoordRing k 1) := by
              rw [← heq_det_inl, eR.symm_apply_apply]
            rw [hdet]
            generalize eR.symm (c (matDet k i.castSucc)) = z
            induction z using TensorProduct.inductionOn with
            | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, add_zero]
            | tmul u v =>
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
              rw [hpr]
              change qA a (projDegHom k r a.1 (u * matDet k i)) ⊗ₜ[k] qB a (projDegHom k 1 (d - a.1) v) = 0
              have hu0 : qA a (projDegHom k r a.1 (u * matDet k i)) = 0 := by
                change (Submodule.Quotient.mk (projDegHom k r a.1 (u * matDet k i)) :
                  _ ⧸ (detPrefixDegSubcomodule k r m₁ a.1).toSubmodule) = 0
                rw [Submodule.Quotient.mk_eq_zero]
                refine (mem_detPrefixDegSubcomodule_iff k r m₁ a.1 _).mpr ?_
                change MvPolynomial.homogeneousComponent a.1 (u * matDet k i) ∈ detPrefixIdeal k r m₁
                rcases Nat.lt_or_ge a.1 2 with hlt | hge
                · have hc0 : MvPolynomial.homogeneousComponent a.1 (u * matDet k i) = 0 := by
                    rcases (by omega : a.1 = 0 ∨ a.1 = 1) with h | h <;> rw [h]
                    · exact homogeneousComponent_mul_degTwo u (matDet k i) (matDet_isHomogeneous k i) 0
                    · exact homogeneousComponent_mul_degTwo u (matDet k i) (matDet_isHomogeneous k i) 1
                  rw [hc0]; exact Ideal.zero_mem _
                · obtain ⟨d', hd'⟩ : ∃ d', a.1 = d' + 2 := ⟨a.1 - 2, (Nat.sub_add_cancel hge).symm⟩
                  have hk : MvPolynomial.homogeneousComponent a.1 (u * matDet k i) =
                      MvPolynomial.homogeneousComponent d' u * matDet k i := by
                    rw [hd']
                    exact homogeneousComponent_mul_degTwo u (matDet k i) (matDet_isHomogeneous k i) (d' + 2)
                  rw [hk]
                  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi', rfl⟩)
              rw [hu0, TensorProduct.zero_tmul]
        change tensorMapGL2 k (qA a) (qB a) (pr (eR.symm p0)) = 0
        rw [← hc_sum, Finsupp.sum, map_sum, map_sum, map_sum]
        exact Finset.sum_eq_zero fun q hq ↦ hterm q (Finset.mem_coe.mpr hq)
  have hπ_Q (a : Fin (d + 1)) (p : matrixCoordDegObj k (r + 1) d) :
      π_Q a (qR p) = tensorMapGL2 k (qA a) (qB a) (splitDegProj k r d a p) := by
    erw [TauCeti.Subcomodule.liftQ_apply]; rfl
  have hqA_surj (a : Fin (d + 1)) : Function.Surjective (qA a).toLinearMap := fun x ↦ by
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨u, by erw [← hu]; rfl⟩
  have hqB_surj (a : Fin (d + 1)) : Function.Surjective (qB a).toLinearMap := fun y ↦ by
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨v, by erw [← hv]; rfl⟩
  refine hasGoodFiltration_of_biproduct k (d + 1)
    (fun a ↦ tensorGL2 k (QA a.1) (QB (d - a.1)))
    (fun a ↦ hasGoodFiltration_tensor_any k (ih m₁ a.1) (hasGoodFiltration_matrixCoordQuotDet_one k m₂ (d - a.1)))
    ι_Q π_Q ?_ ?_ ?_
  · intro a
    ext z
    obtain ⟨w, rfl⟩ := TensorProduct.map_surjective (hqA_surj a) (hqB_surj a) z
    change π_Q a (ι_Q a (tensorMapGL2 k (qA a) (qB a) w)) = tensorMapGL2 k (qA a) (qB a) w
    have h1 : ι_Q a (tensorMapGL2 k (qA a) (qB a) w) = qR (splitDegIncl k r d a w) :=
      congrArg (fun φ ↦ φ w) (hι_Q a)
    rw [h1, hπ_Q]
    have h2 : splitDegProj k r d a (splitDegIncl k r d a w) = w :=
      congrArg (fun φ ↦ φ w) (splitDegProj_incl_self k r d a)
    rw [h2]
  · intro a b hab
    ext z
    obtain ⟨w, rfl⟩ := TensorProduct.map_surjective (hqA_surj a) (hqB_surj a) z
    change π_Q b (ι_Q a (tensorMapGL2 k (qA a) (qB a) w)) = 0
    have h1 : ι_Q a (tensorMapGL2 k (qA a) (qB a) w) = qR (splitDegIncl k r d a w) :=
      congrArg (fun φ ↦ φ w) (hι_Q a)
    rw [h1, hπ_Q]
    have h2 : splitDegProj k r d b (splitDegIncl k r d a w) = 0 :=
      congrArg (fun φ ↦ φ w) (splitDegProj_incl_ne k r d a b hab)
    rw [h2, map_zero]
  · ext z
    obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective _ z
    have hz : z = qR p := hp.symm
    rw [hz, hom_sum_apply]
    have hterm (a : Fin (d + 1)) : (π_Q a ≫ ι_Q a) (qR p) =
        qR (splitDegIncl k r d a (splitDegProj k r d a p)) := by
      change ι_Q a (π_Q a (qR p)) = _
      rw [hπ_Q]
      exact congrArg (fun φ ↦ φ (splitDegProj k r d a p)) (hι_Q a)
    change (∑ a : Fin (d + 1), (π_Q a ≫ ι_Q a) (qR p)) = qR p
    simp_rw [hterm]
    rw [← map_sum]
    congr 1
    have := congrArg (fun φ ↦ φ p) (splitDeg_sum_id k r d)
    rwa [hom_sum_apply] at this

end

end MatrixDetQuotientHelper

end RationalGL2
