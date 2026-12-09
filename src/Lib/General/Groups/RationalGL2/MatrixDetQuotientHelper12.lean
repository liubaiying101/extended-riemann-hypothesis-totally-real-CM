module

public import Lib.General.Groups.RationalGL2.MatrixDetQuotientHelper1
public import Lib.General.Groups.RationalGL2.MatrixDetQuotientHelper11
import Lib.General.Groups.RationalGL2.MatrixDetQuotientHelper2
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.SplitIfs

/-!
# Helper part 12 for `MatrixDetQuotient`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace MatrixDetQuotientHelper

universe u

section

variable (k : Type u) [Field k]

/-- **Eulerian cycle lift**: if `f ∈ k[M₂ʳ]` is homogeneous of degree `d` and
`segreMultiAlgHom k r f ∈ pairingSubalgebra k r`, then there exists a homogeneous degree-`d`
element `g ∈ traceDetSubalgebra k r` with `segreMultiAlgHom k r g = segreMultiAlgHom k r f`. -/
theorem segreMultiAlgHom_mem_pairing_lift (r d : ℕ) {f : matrixCoordRing k r}
    (hdeg : f.IsHomogeneous d) (hmem : segreMultiAlgHom k r f ∈ pairingSubalgebra k r) :
    ∃ g : matrixCoordRing k r,
      g.IsHomogeneous d ∧ g ∈ traceDetSubalgebra k r ∧
        segreMultiAlgHom k r g = segreMultiAlgHom k r f := by
  let keepPred (s : ((Fin r × Fin 2) ⊕ (Fin r × Fin 2)) →₀ ℕ) : Prop :=
    (∀ i : Fin r, vecCovecXDeg s i = vecCovecYDeg s i) ∧
      (∑ i : Fin r, vecCovecXDeg s i) = d
  let _ : DecidablePred keepPred := Classical.decPred _
  let proj : vecCovecRing k r →ₗ[k] vecCovecRing k r :=
    { toFun := fun p ↦ ∑ s ∈ p.support with keepPred s, MvPolynomial.monomial s (p.coeff s)
      map_add' := fun p q ↦ by
        ext s
        simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
          Finset.mem_filter, MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        split_ifs <;> simp_all
      map_smul' := fun c p ↦ by
        ext s
        simp only [RingHom.id_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
          Finset.sum_ite_eq', Finset.mem_filter, MvPolynomial.mem_support_iff,
          AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp_all }
  have hproj_f : proj (segreMultiAlgHom k r f) = segreMultiAlgHom k r f := by
    have hsupp : ∀ s ∈ (segreMultiAlgHom k r f).support, keepPred s := fun s hs ↦ by
      rw [f.as_sum, map_sum] at hs
      obtain ⟨m, hm, hm_supp⟩ := Finset.mem_biUnion.mp (Finset.mem_of_subset MvPolynomial.support_sum hs)
      rw [segreMultiAlgHom_monomial] at hm_supp
      have hsm : s = segreExp m :=
        Finset.mem_singleton.mp (Finset.mem_of_subset MvPolynomial.support_monomial_subset hm_supp)
      subst hsm
      have hm_deg : (∑ v, m v) = d := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using
          (MvPolynomial.mem_homogeneousSubmodule d f).mp hdeg (MvPolynomial.mem_support_iff.mp hm)
      refine ⟨fun i ↦ ?_, ?_⟩
      · simp only [vecCovecXDeg, vecCovecYDeg, segreExp_apply_inl, segreExp_apply_inr]; omega
      · simp only [vecCovecXDeg, segreExp_apply_inl]
        simpa [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using hm_deg
    ext s
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter,
      MvPolynomial.mem_support_iff]
    split_ifs with h
    · rfl
    · rw [Finset.mem_filter, MvPolynomial.mem_support_iff] at h
      by_contra hs0
      exact h ⟨Ne.symm hs0, hsupp s (MvPolynomial.mem_support_iff.mpr (Ne.symm hs0))⟩
  change segreMultiAlgHom k r f ∈ (pairingSubalgebra k r).toSubmodule at hmem
  rw [pairingSubalgebra, Algebra.adjoin_eq_span, Submodule.mem_span_set] at hmem
  obtain ⟨c, hc_supp, hc_sum⟩ := hmem
  have hmem_E : ∀ p ∈ Submonoid.closure (Set.range fun p : Fin r × Fin r ↦ vecCovecPairing k p.1 p.2),
      ∃ E : Multiset (Fin r × Fin r), p = (E.map fun e ↦ vecCovecPairing k e.1 e.2).prod := by
    intro p hp
    induction hp using Submonoid.closure_induction with
    | mem _ hx => obtain ⟨e, rfl⟩ := hx; exact ⟨{e}, by simp⟩
    | one => exact ⟨0, by simp⟩
    | mul _ _ _ _ ha hb =>
      obtain ⟨Ea, rfl⟩ := ha
      obtain ⟨Eb, rfl⟩ := hb
      exact ⟨Ea + Eb, by simp⟩
  have hproj_E (E : Multiset (Fin r × Fin r)) :
      proj ((E.map fun e ↦ vecCovecPairing k e.1 e.2).prod) =
        if (∀ v : Fin r, E.countP (fun e ↦ e.1 = v) = E.countP (fun e ↦ e.2 = v)) ∧ E.card = d then
          (E.map fun e ↦ vecCovecPairing k e.1 e.2).prod
        else 0 := by
    have hcard_eq : (∑ i : Fin r, E.countP (fun e ↦ e.1 = i)) = E.card := by
      clear hc_sum hproj_f
      induction E using Multiset.induction with
      | empty => simp
      | @cons e E ih =>
        simp only [Multiset.countP_cons, Finset.sum_add_distrib, Multiset.card_cons, ih,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    split_ifs with hE
    · ext s
      simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter,
        MvPolynomial.mem_support_iff]
      split_ifs with hs
      · rfl
      · rw [Finset.mem_filter, MvPolynomial.mem_support_iff] at hs
        by_contra hs0
        obtain ⟨hx, hy⟩ := vecCovecDeg_pairing_prod k E (MvPolynomial.mem_support_iff.mpr (Ne.symm hs0))
        refine hs ⟨Ne.symm hs0, fun i ↦ ?_, ?_⟩
        · rw [hx i, hy i]; exact hE.1 i
        · simp_rw [hx]; rw [hcard_eq, hE.2]
    · ext s
      simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter,
        MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with hs
      · exfalso
        rw [Finset.mem_filter, MvPolynomial.mem_support_iff] at hs
        obtain ⟨hx, hy⟩ := vecCovecDeg_pairing_prod k E (MvPolynomial.mem_support_iff.mpr hs.1)
        refine hE ⟨fun v ↦ ?_, ?_⟩
        · rw [← hx v, ← hy v]; exact hs.2.1 v
        · rw [← hcard_eq]; simpa [hx] using hs.2.2
      · rfl
  have hlift_term (q : vecCovecRing k r) (hq : q ∈ (c.support : Set (vecCovecRing k r))) :
      ∃ g_q : matrixCoordRing k r,
        g_q.IsHomogeneous d ∧ g_q ∈ traceDetSubalgebra k r ∧
          segreMultiAlgHom k r g_q = proj (c q • q) := by
    obtain ⟨E, rfl⟩ := hmem_E q (hc_supp hq)
    rw [map_smul, hproj_E E]
    split_ifs with hE
    · obtain ⟨g_E, hg_deg, hg_mem, hg_seg⟩ := eulerian_multiset_lift k E hE.1
      rw [hE.2] at hg_deg
      have hsmul_deg : (c ((E.map fun e ↦ vecCovecPairing k e.1 e.2).prod) • g_E).IsHomogeneous d := by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        simpa using (MvPolynomial.isHomogeneous_C (σ := Fin r × Fin 2 × Fin 2) _).mul hg_deg
      exact ⟨c _ • g_E, hsmul_deg, Subalgebra.smul_mem _ hg_mem _, by rw [map_smul, hg_seg]⟩
    · exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, Subalgebra.zero_mem _, by simp⟩
  choose g_fn hg_deg hg_mem hg_seg using fun q : c.support ↦ hlift_term q.1 (Finset.mem_coe.mpr q.2)
  refine ⟨∑ q ∈ c.support.attach, g_fn q,
    MvPolynomial.IsWeightedHomogeneous.sum _ _ _ (fun q _ ↦ hg_deg q),
    Subalgebra.sum_mem _ (fun q _ ↦ hg_mem q), ?_⟩
  rw [map_sum]
  calc
    ∑ q ∈ c.support.attach, segreMultiAlgHom k r (g_fn q)
        = ∑ q ∈ c.support.attach, proj (c q.1 • q.1) :=
      Finset.sum_congr rfl fun q _ ↦ hg_seg q
    _ = ∑ q ∈ c.support, proj (c q • q) := Finset.sum_attach c.support (fun q ↦ proj (c q • q))
    _ = proj (∑ q ∈ c.support, c q • q) := (map_sum proj _ _).symm
    _ = proj (segreMultiAlgHom k r f) := by rw [← hc_sum, Finsupp.sum]
    _ = segreMultiAlgHom k r f := hproj_f

end

end MatrixDetQuotientHelper

end RationalGL2
