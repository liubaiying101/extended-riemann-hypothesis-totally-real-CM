module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DvrComplexDetStep
import Mathlib.Tactic.Lemma
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-!
# DVR Cohomology Localization Bases and Finite Torsion Length (Link 6)

Over a discrete valuation ring `V` with fraction field `K`, proves for any bounded complex
`C : BoundedComplex V N` of finite free `V`-modules:
1. `exists_hFree_basis_and_length_ne_top`: `C.HFree k` has a finite `V`-basis and
   `Submodule.torsion V (C.H k)` has finite length.
2. `hFreeLocBasis` / `hFreeLocBasis_apply`: any `V`-basis of `C.HFree k` localizes via
   `C.hFreeLoc` to a `K`-basis of `(C.baseChange K).H k`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

variable {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field K] [Algebra V K] [IsFractionRing V K] {N : ℕ} (C : BoundedComplex V N)

/-- Over a DVR `V`, `C.HFree k` admits a finite `V`-basis and `torsion (C.H k)` has finite length. -/
lemma exists_hFree_basis_and_length_ne_top {r : ℕ → ℕ}
    (bC : ∀ k, Module.Basis (Fin (r k)) V (C.obj k)) (k : ℕ) :
    (∃ h : ℕ, Nonempty (Module.Basis (Fin h) V (C.HFree (V := V) k))) ∧
      Module.length V (Submodule.torsion V (C.H k)) ≠ ⊤ := by
  have : ∀ j, Module.Finite V (C.obj j) := fun j ↦ Module.Finite.of_basis (bC j)
  have : ∀ j, Module.Free V (C.obj j) := fun j ↦ Module.Free.of_basis (bC j)
  let D := DvrSnfData.ofBasis C bC
  have htors := snf_torsion_length C (D.hno k) (D.bZ k) (D.bB k) (D.a k) (D.hsnf k)
  refine ⟨⟨D.o k - D.n k, ⟨htors.2.2.choose⟩⟩, ?_⟩
  rw [htors.2.1]
  exact Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ htors.1 i))

/-- SNF-induced `K`-basis of `(C.baseChange K).H k` coming from `D := DvrSnfData.ofBasis C bC`. -/
def hFreeLocSnfBasis {r : ℕ → ℕ} (bC : ∀ k, Module.Basis (Fin (r k)) V (C.obj k))
    (k : ℕ) :
    letI : ∀ j, Module.Finite V (C.obj j) := fun j ↦ Module.Finite.of_basis (bC j)
    letI : ∀ j, Module.Free V (C.obj j) := fun j ↦ Module.Free.of_basis (bC j)
    let D := DvrSnfData.ofBasis C bC
    Module.Basis (Fin (D.o k - D.n k)) K ((C.baseChange K).H k) := by
  have : ∀ j, Module.Finite V (C.obj j) := fun j ↦ Module.Finite.of_basis (bC j)
  have : ∀ j, Module.Free V (C.obj j) := fun j ↦ Module.Free.of_basis (bC j)
  let CK := C.baseChange K
  let D := DvrSnfData.ofBasis C bC
  have htors := snf_torsion_length C (D.hno k) (D.bZ k) (D.bB k) (D.a k) (D.hsnf k)
  let bZK := D.bZK (K := K) bC k
  let bBK := D.bBK (K := K) bC k
  have hBmem (i : Fin (D.n k)) : bZK (Fin.castLE (D.hno k) i) ∈ CK.BInZ k := by
    have ha_ne : algebraMap V K (D.a k i) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr (htors.1 i)
    have h1 : (bBK i).1 = algebraMap V K (D.a k i) • (bZK (Fin.castLE (D.hno k) i)).1 := by
      rw [D.bBK_apply, D.bZK_apply]
      change (1 : K) ⊗ₜ[V] (D.bB k i).1 =
        algebraMap V K (D.a k i) • ((1 : K) ⊗ₜ[V] (D.bZ k (Fin.castLE (D.hno k) i)).1)
      rw [D.hsnf k i, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.smul_def, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hmem : (bZK (Fin.castLE (D.hno k) i)).1 = (algebraMap V K (D.a k i))⁻¹ • (bBK i).1 := by
      rw [h1, inv_smul_smul₀ ha_ne]
    change (bZK (Fin.castLE (D.hno k) i)).1 ∈ CK.B k
    rw [hmem]
    exact Submodule.smul_mem _ _ (bBK i).2
  let vSnf : Fin (D.o k - D.n k) → CK.H k := fun j ↦
    (CK.BInZ k).mkQ (bZK (finCongr (Nat.add_sub_cancel' (D.hno k)) (Fin.natAdd (D.n k) j)))
  have hvSnf_li : LinearIndependent K vSnf := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_mem : ∑ j : Fin (D.o k - D.n k),
        c j • bZK (finCongr (Nat.add_sub_cancel' (D.hno k)) (Fin.natAdd (D.n k) j)) ∈ CK.BInZ k := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      simpa only [_root_.map_smul] using hc
    have hmemB : (∑ j : Fin (D.o k - D.n k),
        c j • bZK (finCongr (Nat.add_sub_cancel' (D.hno k)) (Fin.natAdd (D.n k) j))).1 ∈ CK.B k :=
      hsum_mem
    let xB : CK.B k := ⟨_, hmemB⟩
    have hrep := bBK.sum_repr xB
    have heqZ : ∑ j : Fin (D.o k - D.n k),
        c j • bZK (finCongr (Nat.add_sub_cancel' (D.hno k)) (Fin.natAdd (D.n k) j)) =
        ∑ i : Fin (D.n k), ((bBK.repr xB i) * algebraMap V K (D.a k i)) •
          bZK (Fin.castLE (D.hno k) i) := by
      apply Subtype.ext
      have h1 : (∑ j : Fin (D.o k - D.n k),
          c j • bZK (finCongr (Nat.add_sub_cancel' (D.hno k)) (Fin.natAdd (D.n k) j))).1 = xB.1 := rfl
      conv_lhs => rw [h1, ← hrep]
      rw [Submodule.coe_sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [SetLike.val_smul, SetLike.val_smul, D.bBK_apply, D.bZK_apply]
      change (bBK.repr xB i) • ((1 : K) ⊗ₜ[V] (D.bB k i).1) =
        ((bBK.repr xB i) * algebraMap V K (D.a k i)) •
          ((1 : K) ⊗ₜ[V] (D.bZ k (Fin.castLE (D.hno k) i)).1)
      rw [D.hsnf k i, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.smul_def, mul_one, TensorProduct.smul_tmul', smul_eq_mul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    intro j₀
    let idx : Fin (D.o k) := finCongr (Nat.add_sub_cancel' (D.hno k)) (Fin.natAdd (D.n k) j₀)
    have hfsum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → (Fin (D.o k) →₀ K)),
        (∑ a ∈ s, f a) idx = ∑ a ∈ s, f a idx := fun s f ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
    have hL := congrArg (fun z ↦ bZK.repr z idx) heqZ
    rw [map_sum, map_sum, hfsum, hfsum] at hL
    have hleft : ∑ j : Fin (D.o k - D.n k),
        bZK.repr (c j • bZK (finCongr (Nat.add_sub_cancel' (D.hno k)) (Fin.natAdd (D.n k) j))) idx =
        c j₀ := by
      rw [Finset.sum_eq_single j₀]
      · simp [idx]
      · intro j _ hj
        have hne : finCongr (Nat.add_sub_cancel' (D.hno k)) (Fin.natAdd (D.n k) j) ≠ idx := by
          intro h; apply hj; apply Fin.ext
          have := congrArg Fin.val h; simp [idx] at this; omega
        rw [_root_.map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne), smul_zero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    have hright : ∑ i : Fin (D.n k),
        bZK.repr (((bBK.repr xB i) * algebraMap V K (D.a k i)) •
          bZK (Fin.castLE (D.hno k) i)) idx = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : Fin.castLE (D.hno k) i ≠ idx := by
        intro h; have := congrArg Fin.val h; simp [idx] at this; omega
      rw [_root_.map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne), smul_zero]
    rw [hleft, hright] at hL
    exact hL
  have hvSnf_span : Submodule.span K (Set.range vSnf) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective (CK.BInZ k) q
    rw [← bZK.sum_repr z, map_sum]
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    rw [_root_.map_smul]
    by_cases ht : t.1 < D.n k
    · have ht_eq : t = Fin.castLE (D.hno k) ⟨t.1, ht⟩ := Fin.ext rfl
      rw [ht_eq, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr (hBmem _), smul_zero]
      exact Submodule.zero_mem _
    · have hj : t.1 - D.n k < D.o k - D.n k := by omega
      have ht_eq : t = finCongr (Nat.add_sub_cancel' (D.hno k)) (Fin.natAdd (D.n k) ⟨t.1 - D.n k, hj⟩) := by
        ext; simp; omega
      rw [ht_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨t.1 - D.n k, hj⟩, rfl⟩)
  exact Module.Basis.mk hvSnf_li hvSnf_span.ge

/-- Any `V`-basis of `C.HFree k` localizes via `C.hFreeLoc` to a `K`-basis of
`(C.baseChange K).H k`. -/
def hFreeLocBasis {r : ℕ → ℕ} (bC : ∀ k, Module.Basis (Fin (r k)) V (C.obj k))
    (k : ℕ) {h : ℕ} (bH : Module.Basis (Fin h) V (C.HFree (V := V) k)) :
    Module.Basis (Fin h) K ((C.baseChange K).H k) := by
  have : ∀ j, Module.Finite V (C.obj j) := fun j ↦ Module.Finite.of_basis (bC j)
  have : ∀ j, Module.Free V (C.obj j) := fun j ↦ Module.Free.of_basis (bC j)
  let D := DvrSnfData.ofBasis C bC
  have htors := snf_torsion_length C (D.hno k) (D.bZ k) (D.bB k) (D.a k) (D.hsnf k)
  let bH_snf : Module.Basis (Fin (D.o k - D.n k)) V (C.HFree (V := V) k) := htors.2.2.choose
  have hdim : D.o k - D.n k = h := by
    have := Module.finrank_eq_card_basis bH_snf
    rw [Module.finrank_eq_card_basis bH, Fintype.card_fin, Fintype.card_fin] at this
    exact this.symm
  let bH_snf' : Module.Basis (Fin h) V (C.HFree (V := V) k) := bH_snf.reindex (finCongr hdim)
  let bHK_snf' : Module.Basis (Fin h) K ((C.baseChange K).H k) :=
    (hFreeLocSnfBasis C bC k).reindex (finCongr hdim)
  let Mv := bH_snf'.toMatrix bH
  have hMv_u : IsUnit Mv.det := by
    refine isUnit_iff_exists_inv.mpr ⟨(bH.toMatrix bH_snf').det, ?_⟩
    rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
  let Mk := (algebraMap V K).mapMatrix Mv
  have hMk_u : IsUnit Mk.det := by
    rw [← RingHom.map_det]; exact hMv_u.map (algebraMap V K)
  let eMat : (Fin h → K) ≃ₗ[K] (Fin h → K) :=
    LinearEquiv.ofBijective (Matrix.toLin' Mk)
      ⟨fun x y hxy ↦ by
          have := congrArg (Mk⁻¹.mulVec) hxy
          simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMk_u] using this,
        fun y ↦ ⟨Mk⁻¹.mulVec y, by
          simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMk_u]⟩⟩
  exact bHK_snf'.map (bHK_snf'.equivFun.trans (eMat.trans bHK_snf'.equivFun.symm))

lemma hFreeLocBasis_apply {r : ℕ → ℕ} (bC : ∀ k, Module.Basis (Fin (r k)) V (C.obj k))
    (k : ℕ) {h : ℕ} (bH : Module.Basis (Fin h) V (C.HFree (V := V) k)) (j : Fin h) :
    hFreeLocBasis C bC k bH j = C.hFreeLoc (K := K) k (bH j) := by
  have : ∀ l, Module.Finite V (C.obj l) := fun l ↦ Module.Finite.of_basis (bC l)
  have : ∀ l, Module.Free V (C.obj l) := fun l ↦ Module.Free.of_basis (bC l)
  let D := DvrSnfData.ofBasis C bC
  have htors := snf_torsion_length C (D.hno k) (D.bZ k) (D.bB k) (D.a k) (D.hsnf k)
  let bH_snf : Module.Basis (Fin (D.o k - D.n k)) V (C.HFree (V := V) k) := htors.2.2.choose
  have hdim : D.o k - D.n k = h := by
    have := Module.finrank_eq_card_basis bH_snf
    rw [Module.finrank_eq_card_basis bH, Fintype.card_fin, Fintype.card_fin] at this
    exact this.symm
  let bH_snf' : Module.Basis (Fin h) V (C.HFree (V := V) k) := bH_snf.reindex (finCongr hdim)
  let bHK_snf' : Module.Basis (Fin h) K ((C.baseChange K).H k) :=
    (hFreeLocSnfBasis C bC k).reindex (finCongr hdim)
  have hrep := bH_snf'.sum_repr (bH j)
  have hloc := congrArg (C.hFreeLoc (K := K) k) hrep
  rw [map_sum] at hloc
  rw [← hloc]
  dsimp only [hFreeLocBasis]
  simp only [Module.Basis.map_apply, LinearEquiv.trans_apply, Module.Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : bHK_snf'.equivFun (bHK_snf' j) = Pi.single j (1 : K) := by
    ext l; simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  change (Matrix.toLin' ((algebraMap V K).mapMatrix (bH_snf'.toMatrix bH)))
      (bHK_snf'.equivFun (bHK_snf' j)) i • bHK_snf' i =
    C.hFreeLoc (K := K) k (bH_snf'.repr (bH j) i • bH_snf' i)
  rw [Matrix.toLin'_apply, heq, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    Matrix.col_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Module.Basis.toMatrix_apply,
    map_smulₛₗ]
  congr 1
  dsimp only [bHK_snf', bH_snf']
  rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
  dsimp only [hFreeLocSnfBasis]
  rw [Module.Basis.coe_mk]
  change ((C.baseChange K).BInZ k).mkQ
      (D.bZK (K := K) bC k (finCongr (Nat.add_sub_cancel' (D.hno k))
        (Fin.natAdd (D.n k) ((finCongr hdim).symm i)))) =
    C.hFreeLoc (K := K) k (bH_snf ((finCongr hdim).symm i))
  rw [D.bZK_apply, htors.2.2.choose_spec, C.hFreeLoc_mkQ_mkQ]
  rfl

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
