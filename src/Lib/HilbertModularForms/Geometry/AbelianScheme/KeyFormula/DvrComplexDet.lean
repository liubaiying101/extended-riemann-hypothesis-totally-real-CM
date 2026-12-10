module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DvrComplexDetStep
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.OrderOfVanishing

/-!
# DVR Valuation Formula for the Complex Determinant Isomorphism (Link 6)

Proves `dvr_complexDetIso_ordFrac`: over a discrete valuation ring `V` with fraction field `K`,
for any bounded cochain complex `C : BoundedComplex V N` of finite free `V`-modules with `V`-bases
`bC k` of `C^k` and `bH k` of `H^k(C) / torsion`, the scalar `c ∈ K` representing
`complexDetIso (C.baseChange K)` on the induced `K`-basis vectors is nonzero and satisfies
`Ring.ordFrac V c = Multiplicative.ofAdd (∑ k ∈ range N, (-1)^(k+1) * length_V(torsion H^k))`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

variable {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field K] [Algebra V K] [IsFractionRing V K] {N : ℕ} (C : BoundedComplex V N)

/-- **DVR valuation of the complex determinant isomorphism:**
for any bounded complex `C` of finite free `V`-modules with `V`-bases `bC k` of `C^k` and `bH k`
of `H^k(C) / torsion`, let `vC k` and `vH k` be the induced `K`-basis vectors of `det C^k_K` and
`det H^k_K`. Then `complexDetIso (C.baseChange K)` maps `evenTensorVec vC N ⊗ₜ oddTensorVec vH N`
to `c • (oddTensorVec vC N ⊗ₜ evenTensorVec vH N)` for a nonzero `c ∈ K` with
`Ring.ordFrac V c = Multiplicative.ofAdd (∑ k ∈ range N, (-1)^(k+1) * length_V(torsion H^k))`. -/
theorem dvr_complexDetIso_ordFrac
    [∀ k, Module.Finite V (C.obj k)] [∀ k, Module.Free V (C.obj k)]
    {r h : ℕ → ℕ} (bC : ∀ k, Module.Basis (Fin (r k)) V (C.obj k))
    (bH : ∀ k, Module.Basis (Fin (h k)) V (C.HFree (V := V) k))
    (bHK : ∀ k, Module.Basis (Fin (h k)) K ((C.baseChange K).H k))
    (hbHK : ∀ k j, bHK k j = C.hFreeLoc (K := K) k (bH k j)) :
    let CK := C.baseChange K
    have : ∀ k, Module.Finite K (CK.obj k) := fun k ↦ Module.Finite.base_change V K (C.obj k)
    let vC : ∀ k, detC CK k := fun k ↦ detBasisVec ((bC k).baseChange K)
    let vH : ∀ k, detH CK k := fun k ↦ detBasisVec (bHK k)
    ∃ c : K, c ≠ 0 ∧
      complexDetIso CK (evenTensorVec K vC N ⊗ₜ[K] oddTensorVec K vH N) =
        c • (oddTensorVec K vC N ⊗ₜ[K] evenTensorVec K vH N) ∧
      Ring.ordFrac V c = Multiplicative.ofAdd
        (∑ k ∈ Finset.range N, (-1 : ℤ) ^ (k + 1) *
          ((Module.length V (Submodule.torsion V (C.H k))).toNat : ℤ)) := by
  intro CK _ vC vH
  let D := DvrSnfData.ofBasis C bC
  have htors (k : ℕ) := snf_torsion_length C (D.hno k) (D.bZ k) (D.bB k) (D.a k) (D.hsnf k)
  let bBK (k : ℕ) := D.bBK (K := K) bC k
  let bZK (k : ℕ) := D.bZK (K := K) bC k
  let bH_snf (k : ℕ) : Module.Basis (Fin (D.o k - D.n k)) V (C.HFree (V := V) k) :=
    (htors k).2.2.choose
  have hbH_snf (k : ℕ) (j : Fin (D.o k - D.n k)) :
      bH_snf k j = (Submodule.torsion V (C.H k)).mkQ
        ((C.BInZ k).mkQ (D.bZ k (finCongr (Nat.add_sub_cancel' (D.hno k)) (Fin.natAdd (D.n k) j)))) :=
    (htors k).2.2.choose_spec j
  have hdimH (k : ℕ) : D.o k - D.n k = h k := by
    have := Module.finrank_eq_card_basis (bH_snf k)
    rw [Module.finrank_eq_card_basis (bH k), Fintype.card_fin, Fintype.card_fin] at this
    exact this.symm
  let bH_snf' (k : ℕ) : Module.Basis (Fin (h k)) V (C.HFree (V := V) k) :=
    (bH_snf k).reindex (finCongr (hdimH k))
  let bHK_snf (k : ℕ) : Module.Basis (Fin (h k)) K (CK.H k) := by
    let b0 := bHK k
    let Mv := (bH k).toMatrix (bH_snf' k)
    have hMv_u : IsUnit Mv.det := by
      refine isUnit_iff_exists_inv.mpr ⟨((bH_snf' k).toMatrix (bH k)).det, ?_⟩
      rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
    let Mk := (algebraMap V K).mapMatrix Mv
    have hMk_u : IsUnit Mk.det := by
      rw [← RingHom.map_det]
      exact hMv_u.map (algebraMap V K)
    let eMat : (Fin (h k) → K) ≃ₗ[K] (Fin (h k) → K) :=
      LinearEquiv.ofBijective (Matrix.toLin' Mk) ⟨fun x y hxy ↦ by
          have := congrArg (Mk⁻¹.mulVec) hxy
          simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMk_u] using this,
        fun y ↦ ⟨Mk⁻¹.mulVec y, by
          simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMk_u]⟩⟩
    exact b0.map (b0.equivFun.trans (eMat.trans b0.equivFun.symm))
  have hbHK_snf_eq (k : ℕ) (j : Fin (h k)) :
      bHK_snf k j = C.hFreeLoc (K := K) k (bH_snf' k j) := by
    have hrep := (bH k).sum_repr (bH_snf' k j)
    have hloc := congrArg (C.hFreeLoc (K := K) k) hrep
    rw [map_sum] at hloc
    rw [← hloc]
    dsimp only [bHK_snf]
    simp only [Module.Basis.map_apply, LinearEquiv.trans_apply, Module.Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (Matrix.toLin' ((algebraMap V K).mapMatrix ((bH k).toMatrix (bH_snf' k))))
        ((bHK k).equivFun ((bHK k) j)) i • (bHK k) i =
      C.hFreeLoc (K := K) k (((bH k).repr (bH_snf' k j) i) • (bH k i))
    have heq : (bHK k).equivFun ((bHK k) j) = Pi.single j (1 : K) := by
      ext l; simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
    rw [Matrix.toLin'_apply, heq, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Module.Basis.toMatrix_apply,
      map_smulₛₗ, ← hbHK k i]
  have hbH_unit (k : ℕ) : ∃ uH : Vˣ,
      detBasisVec (bHK k) = algebraMap V K (uH : V) • detBasisVec (bHK_snf k) := by
    let Mv := (bH_snf' k).toMatrix (bH k)
    have hu : IsUnit Mv.det := by
      refine isUnit_iff_exists_inv.mpr ⟨((bH k).toMatrix (bH_snf' k)).det, ?_⟩
      rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
    refine ⟨hu.unit, ?_⟩
    rw [detBasisVec_change_of_basis (bHK_snf k) (bHK k)]
    congr 1
    rw [Module.Basis.det_apply]
    change ((bHK_snf k).toMatrix (bHK k)).det = algebraMap V K Mv.det
    rw [RingHom.map_det]
    congr 1; ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Module.Basis.toMatrix_apply]
    dsimp only [Mv]; rw [Module.Basis.toMatrix_apply]
    have hrep := (bH_snf' k).sum_repr (bH k j)
    have hloc := congrArg (C.hFreeLoc (K := K) k) hrep
    rw [map_sum] at hloc
    rw [hbHK k j, ← hloc, map_sum]
    simp only [map_smulₛₗ, ← hbHK_snf_eq, Module.Basis.repr_self]
    simp [Finsupp.single_apply, Algebra.smul_def]
  let vB (k : ℕ) : detB CK k := detBasisVec (bBK k)
  let vZ (k : ℕ) : detLine K (CK.Z k) := detBasisVec (bZK k)
  let vH_snf (k : ℕ) : detH CK k := detBasisVec (bHK_snf k)
  have hDeg_snf (k : ℕ) : ∃ uC : Vˣ,
      degreeDetIso CK k ((vB k ⊗ₜ[K] vH_snf k) ⊗ₜ[K] vB (k + 1)) =
        algebraMap V K ((uC : V) * ∏ i : Fin (D.n k), D.a k i) • vC k := by
    have hfinB : Module.finrank K (CK.B k) = D.n k := by
      rw [Module.finrank_eq_card_basis (bBK k), Fintype.card_fin]
    have hfinH : Module.finrank K (CK.H k) = h k := by
      rw [Module.finrank_eq_card_basis (bHK_snf k), Fintype.card_fin]
    have hfinZ : Module.finrank K (CK.Z k) = D.o k := by
      rw [Module.finrank_eq_card_basis (bZK k), Fintype.card_fin]
    have hfinB1 : Module.finrank K (CK.B (k + 1)) = D.n (k + 1) := by
      rw [Module.finrank_eq_card_basis (bBK (k + 1)), Fintype.card_fin]
    have hfinC : Module.finrank K (CK.obj k) = r k := by
      change Module.finrank K (K ⊗[V] C.obj k) = r k
      rw [Module.finrank_eq_card_basis ((bC k).baseChange K), Fintype.card_fin]
    let zH : Fin (Module.finrank K (CK.H k)) → CK.Z k := fun j ↦
      bZK k (finCongr (Nat.add_sub_cancel' (D.hno k)) (Fin.natAdd (D.n k) (finCongr (hfinH.trans (hdimH k).symm) j)))
    have hzH_q : (CK.BInZ k).mkQ ∘ zH = bHK_snf k ∘ finCongr hfinH := by
      funext j
      simp only [Function.comp_apply, zH, hbHK_snf_eq, bH_snf', Module.Basis.reindex_apply, hbH_snf,
        bZK, D.bZK_apply, C.hFreeLoc_mkQ_mkQ]
      congr 2
    have hdimBZ : Module.finrank K (CK.B k) + Module.finrank K (CK.H k) =
        Module.finrank K (CK.Z k) := by
      have := D.hno k; have := hdimH k; omega
    have hStep1 : fieldShortExactDetIso (CK.BToZ_injective k) (CK.exact_BToZ_mkQ k)
        (Submodule.mkQ_surjective _) (vB k ⊗ₜ[K] vH_snf k) =
        (∏ i : Fin (D.n k), algebraMap V K (D.a k i)) • vZ k := by
      have hvB : vB k = exteriorPower.ιMulti K _ (bBK k ∘ finCongr hfinB) := by
        dsimp only [vB, detBasisVec]; rw [exteriorPowerCongr_ιMulti]
      have hvH : vH_snf k = exteriorPower.ιMulti K _ ((CK.BInZ k).mkQ ∘ zH) := by
        dsimp only [vH_snf, detBasisVec]; rw [exteriorPowerCongr_ιMulti, hzH_q]
      rw [hvB, hvH, fieldShortExactDetIso_tmul_ιMulti _ _ _ _ _ hdimBZ]
      have hvec : Fin.append (CK.BToZ k ∘ (bBK k ∘ finCongr hfinB)) zH ∘ finCongr hdimBZ.symm =
          fun t : Fin (Module.finrank K (CK.Z k)) ↦
            (if ht : t.1 < D.n k then algebraMap V K (D.a k ⟨t.1, ht⟩) else 1) •
              bZK k (finCongr hfinZ t) := by
        funext t
        by_cases ht : t.1 < D.n k
        · have ht' : t.1 < Module.finrank K (CK.B k) := by simpa [hfinB] using ht
          have hcast : finCongr hdimBZ.symm t =
              Fin.castAdd (Module.finrank K (CK.H k)) ⟨t.1, ht'⟩ := by ext; simp
          simp only [Function.comp_apply, ht, ↓reduceDIte]
          rw [hcast, Fin.append_left]
          apply Subtype.ext
          simp only [Function.comp_apply, bBK, bZK, D.bBK_apply, D.bZK_apply, Submodule.coe_smul]
          change (1 : K) ⊗ₜ[V] (D.bB k ⟨t.1, ht⟩ : C.obj k) =
            algebraMap V K (D.a k ⟨t.1, ht⟩) • ((1 : K) ⊗ₜ[V] (D.bZ k (finCongr hfinZ t) : C.obj k))
          rw [D.hsnf k ⟨t.1, ht⟩, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            Algebra.smul_def, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          congr 2
        · simp only [Function.comp_apply, ht, ↓reduceDIte, one_smul]
          let j : Fin (Module.finrank K (CK.H k)) := ⟨t.1 - Module.finrank K (CK.B k), by
            have := t.2; omega⟩
          have hadd : Fin.natAdd (Module.finrank K (CK.B k)) j = finCongr hdimBZ.symm t := by
            ext; simp [j]; omega
          rw [← hadd, Fin.append_right]
          dsimp only [zH]; congr 1; ext; simp [j, hfinB]; omega
      rw [hvec, (exteriorPower.ιMulti K (Module.finrank K (CK.Z k))).map_smul_univ]
      have hprod : ∏ t : Fin (Module.finrank K (CK.Z k)),
            (if ht : t.1 < D.n k then algebraMap V K (D.a k ⟨t.1, ht⟩) else 1) =
          ∏ i : Fin (D.n k), algebraMap V K (D.a k i) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun t : Fin (Module.finrank K (CK.Z k)) ↦ t.1 < D.n k)]
        have h1 : ∏ t ∈ Finset.univ.filter (fun t : Fin (Module.finrank K (CK.Z k)) ↦ ¬ t.1 < D.n k),
            (if ht : t.1 < D.n k then algebraMap V K (D.a k ⟨t.1, ht⟩) else 1) = 1 :=
          Finset.prod_eq_one fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
        rw [h1, mul_one]
        refine Finset.prod_bij (fun t ht ↦ ⟨t.1, (Finset.mem_filter.mp ht).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun t₁ _ t₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (D.n k) → ℕ) h))
          (fun i _ ↦ ⟨⟨i.1, by have := D.hno k; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
          (fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2])
      rw [hprod]; dsimp only [vZ, detBasisVec]; rw [exteriorPowerCongr_ιMulti]; rfl
    let bAllV' : Module.Basis (Fin (r k)) V (C.obj k) :=
      (D.bAllV k).reindex (finCongr (D.hcard_exact bC k))
    obtain ⟨uC, huC⟩ := detBasisVec_baseChange_unit (K := K) (bC k) bAllV'
    refine ⟨uC, ?_⟩
    dsimp only [degreeDetIso]
    refine (LinearEquiv.trans_apply _).trans ?_
    have hpre : TensorProduct.congr
          (fieldShortExactDetIso (CK.BToZ_injective k) (CK.exact_BToZ_mkQ k)
            (Submodule.mkQ_surjective _))
          (LinearEquiv.refl K (detB CK (k + 1))) ((vB k ⊗ₜ[K] vH_snf k) ⊗ₜ[K] vB (k + 1)) =
        (∏ i : Fin (D.n k), algebraMap V K (D.a k i)) • (vZ k ⊗ₜ[K] vB (k + 1)) := by
      rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, hStep1, TensorProduct.smul_tmul']
    refine (congrArg _ hpre).trans ((LinearEquiv.map_smul _ _ _).trans ?_)
    let zC : Fin (Module.finrank K (CK.B (k + 1))) → CK.obj k := fun j ↦
      1 ⊗ₜ[V] D.lifts k (finCongr hfinB1 j)
    have hzC_q : CK.dToB k ∘ zC = bBK (k + 1) ∘ finCongr hfinB1 := by
      funext j; apply Subtype.ext
      simp only [Function.comp_apply, zC, bBK, D.bBK_apply]
      change ((C.d k).baseChange K) (1 ⊗ₜ[V] D.lifts k (finCongr hfinB1 j)) =
        1 ⊗ₜ[V] (D.bB (k + 1) (finCongr hfinB1 j) : C.obj (k + 1))
      rw [LinearMap.baseChange_tmul]
      exact congrArg (fun x ↦ (1 : K) ⊗ₜ[V] x) (congrArg Subtype.val (D.hlifts k (finCongr hfinB1 j)))
    have hdimZC : Module.finrank K (CK.Z k) + Module.finrank K (CK.B (k + 1)) =
        Module.finrank K (CK.obj k) := by
      have := D.hcard_exact bC k; omega
    have hStep2 : fieldShortExactDetIso Subtype.val_injective (CK.exact_Z_dToB k)
        (CK.dToB_surjective k) (vZ k ⊗ₜ[K] vB (k + 1)) = detBasisVec (bAllV'.baseChange K) := by
      have hvZ : vZ k = exteriorPower.ιMulti K _ (bZK k ∘ finCongr hfinZ) := by
        dsimp only [vZ, detBasisVec]; rw [exteriorPowerCongr_ιMulti]
      have hvB1 : vB (k + 1) = exteriorPower.ιMulti K _ (CK.dToB k ∘ zC) := by
        dsimp only [vB, detBasisVec]; rw [exteriorPowerCongr_ιMulti, hzC_q]
      rw [hvZ, hvB1]
      refine (fieldShortExactDetIso_tmul_ιMulti Subtype.val_injective (CK.exact_Z_dToB k)
        (CK.dToB_surjective k) (bZK k ∘ finCongr hfinZ) zC hdimZC).trans ?_
      dsimp only [detBasisVec]; rw [exteriorPowerCongr_ιMulti]
      congr 1; funext t
      by_cases ht : t.1 < D.o k
      · have ht' : t.1 < Module.finrank K (CK.Z k) := by simpa [hfinZ] using ht
        have hcast : finCongr hdimZC.symm t =
            Fin.castAdd (Module.finrank K (CK.B (k + 1))) ⟨t.1, ht'⟩ := by ext; simp
        rw [Function.comp_apply, hcast, Fin.append_left]
        have hsum : (finCongr (D.hcard_exact bC k)).symm (finCongr hfinC t) =
            finSumFinEquiv (Sum.inl ⟨t.1, ht⟩) := by ext; simp
        simp only [Function.comp_apply, bZK, D.bZK_apply]
        change (1 : K) ⊗ₜ[V] (D.bZ k (finCongr hfinZ ⟨t.1, ht'⟩) : C.obj k) =
          (bAllV'.baseChange K) (finCongr hfinC t)
        rw [Module.Basis.baseChange_apply]
        dsimp only [bAllV']; rw [Module.Basis.reindex_apply, hsum]
        dsimp only [DvrSnfData.bAllV]
        rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
        have hinl := Module.Basis.ofExactLift_inl Subtype.val_injective (C.exact_Z_dToB k)
          (D.bZ k) (D.bB (k + 1)) (D.lifts k) (D.hlifts k) ⟨t.1, ht⟩
        rw [hinl]; rfl
      · let j : Fin (Module.finrank K (CK.B (k + 1))) := ⟨t.1 - Module.finrank K (CK.Z k), by
          have := t.2; omega⟩
        have hadd : Fin.natAdd (Module.finrank K (CK.Z k)) j = finCongr hdimZC.symm t := by
          ext; simp [j]; omega
        rw [Function.comp_apply, ← hadd, Fin.append_right]
        have hsum : (finCongr (D.hcard_exact bC k)).symm (finCongr hfinC t) =
            finSumFinEquiv (Sum.inr ⟨t.1 - D.o k, by have := t.2; have := D.hcard_exact bC k; omega⟩) := by
          ext; simp; omega
        change (1 : K) ⊗ₜ[V] D.lifts k (finCongr hfinB1 j) =
          (bAllV'.baseChange K) (finCongr hfinC t)
        rw [Module.Basis.baseChange_apply]
        dsimp only [bAllV']; rw [Module.Basis.reindex_apply, hsum]
        dsimp only [DvrSnfData.bAllV]
        rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
        have hinr := Module.Basis.ofExactLift_inr Subtype.val_injective (C.exact_Z_dToB k)
          (D.bZ k) (D.bB (k + 1)) (D.lifts k) (D.hlifts k)
          ⟨t.1 - D.o k, by have := t.2; have := D.hcard_exact bC k; omega⟩
        rw [hinr]
        congr 2; ext; simp [j, hfinZ]
    refine (congrArg ((∏ i : Fin (D.n k), algebraMap V K (D.a k i)) • ·)
      (hStep2.trans huC)).trans ?_
    change (∏ i : Fin (D.n k), algebraMap V K (D.a k i)) • (algebraMap V K (uC : V) • vC k) = _
    rw [smul_smul, map_mul, map_prod, mul_comm]
  choose uC huC using hDeg_snf
  choose uH huH using hbH_unit
  let cDeg (k : ℕ) : K := algebraMap V K ((uC k : V) * ∏ i : Fin (D.n k), D.a k i)
  have hcDeg_ne (k : ℕ) : cDeg k ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr
      (mul_ne_zero (uC k).ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (htors k).1 i))
  have hvB0 : letI : Subsingleton (CK.B 0) := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
      detLineSubsingletonEquiv (K := K) (vB 0) = 1 := by
    let : Subsingleton (CK.B 0) := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
    dsimp only [vB, detBasisVec]; rw [exteriorPowerCongr_ιMulti, detLineSubsingletonEquiv_ιMulti]
  have hstepN := stepVecL_stepDetIso CK vC vH_snf vB hvB0 cDeg hcDeg_ne huC N
  have : Subsingleton (CK.obj N) := CK.subsingleton_ge N le_rfl
  have : Subsingleton (CK.B N) := Subtype.val_injective.subsingleton
  have hvBN : detLineSubsingletonEquiv (K := K) (vB N) = 1 := by
    dsimp only [vB, detBasisVec]; rw [exteriorPowerCongr_ιMulti, detLineSubsingletonEquiv_ιMulti]
  let scN : K := ∏ k ∈ Finset.range N, (cDeg k) ^ ((-1 : ℤ) ^ (k + 1))
  have hsnf_eq : complexDetIso CK (evenTensorVec K vC N ⊗ₜ[K] oddTensorVec K vH_snf N) =
      scN • (oddTensorVec K vC N ⊗ₜ[K] evenTensorVec K vH_snf N) := by
    by_cases hN : Even N
    · rw [dite_eq_left_of_eq_true (eq_true hN)] at hstepN
      have hvBN_symm : (detLineSubsingletonEquiv (K := K)).symm 1 = vB N := by
        apply (detLineSubsingletonEquiv (K := K)).injective
        rw [LinearEquiv.apply_symm_apply, hvBN]
      rw [complexDetIso_even CK hN, hvBN_symm]
      exact hstepN
    · rw [dite_eq_right_of_eq_false (eq_false hN)] at hstepN
      rw [complexDetIso_odd CK hN, hstepN, LinearEquiv.map_smul, LinearEquiv.map_smul,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply, hvBN, TensorProduct.rid_tmul, one_smul]
  have hEv_scale : ∀ m : ℕ, ∃ u : Vˣ,
      evenTensorVec K vH m = algebraMap V K (u : V) • evenTensorVec K vH_snf m := by
    intro m; induction m with
    | zero => exact ⟨1, by change (1 : K) = algebraMap V K (1 : V) • (1 : K); simp⟩
    | succ m ih =>
      obtain ⟨u, hu⟩ := ih
      by_cases hm : Even m
      · exact ⟨u * uH m, by
          rw [evenTensorVec_succ_even vH hm, evenTensorVec_succ_even vH_snf hm, hu,
            show vH m = algebraMap V K (uH m : V) • vH_snf m from huH m,
            TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
            smul_smul, LinearEquiv.map_smul, Units.val_mul, map_mul, mul_comm]⟩
      · exact ⟨u, by
          rw [evenTensorVec_succ_not_even vH hm, evenTensorVec_succ_not_even vH_snf hm, hu,
            LinearEquiv.map_smul]⟩
  have hOdd_scale : ∀ m : ℕ, ∃ u : Vˣ,
      oddTensorVec K vH m = algebraMap V K (u : V) • oddTensorVec K vH_snf m := by
    intro m; induction m with
    | zero => exact ⟨1, by change (1 : K) = algebraMap V K (1 : V) • (1 : K); simp⟩
    | succ m ih =>
      obtain ⟨u, hu⟩ := ih
      by_cases hm : Odd m
      · exact ⟨u * uH m, by
          rw [oddTensorVec_succ_odd vH hm, oddTensorVec_succ_odd vH_snf hm, hu,
            show vH m = algebraMap V K (uH m : V) • vH_snf m from huH m,
            TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
            smul_smul, LinearEquiv.map_smul, Units.val_mul, map_mul, mul_comm]⟩
      · exact ⟨u, by
          rw [oddTensorVec_succ_not_odd vH hm, oddTensorVec_succ_not_odd vH_snf hm, hu,
            LinearEquiv.map_smul]⟩
  obtain ⟨uEv, huEv⟩ := hEv_scale N
  obtain ⟨uOdd, huOdd⟩ := hOdd_scale N
  let c : K := algebraMap V K (uOdd : V) * (algebraMap V K (uEv : V))⁻¹ * scN
  have huEv_ne : algebraMap V K (uEv : V) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr uEv.ne_zero
  have huOdd_ne : algebraMap V K (uOdd : V) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr uOdd.ne_zero
  have hscN_ne : scN ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ zpow_ne_zero _ (hcDeg_ne k)
  refine ⟨c, mul_ne_zero (mul_ne_zero huOdd_ne (inv_ne_zero huEv_ne)) hscN_ne, ?_, ?_⟩
  · rw [huOdd, TensorProduct.tmul_smul, LinearEquiv.map_smul, hsnf_eq, smul_smul, huEv,
      TensorProduct.tmul_smul, smul_smul]
    congr 1
    dsimp only [c]
    rw [mul_assoc, mul_comm scN, ← mul_assoc, mul_assoc (algebraMap V K (uOdd : V)),
      inv_mul_cancel₀ huEv_ne, mul_one]
  · have hu_ord (u : Vˣ) : Ring.ordFrac V (algebraMap V K (u : V)) = 1 :=
      TauCeti.Ring.isUnit_iff_ordFrac_one.mp u.isUnit
    rw [show c = algebraMap V K (uOdd : V) * (algebraMap V K (uEv : V))⁻¹ * scN from rfl,
      map_mul, map_mul, map_inv₀, hu_ord uOdd, hu_ord uEv, inv_one, mul_one, one_mul, map_prod]
    have hterm (k : ℕ) : Ring.ordFrac V ((cDeg k) ^ ((-1 : ℤ) ^ (k + 1))) =
        WithZero.coe (Multiplicative.ofAdd ((-1 : ℤ) ^ (k + 1) *
          ((Module.length V (Submodule.torsion V (C.H k))).toNat : ℤ))) := by
      rw [map_zpow₀]
      have hord_c : Ring.ordFrac V (cDeg k) =
          WithZero.coe (Multiplicative.ofAdd
            ((Module.length V (Submodule.torsion V (C.H k))).toNat : ℤ)) := by
        dsimp only [cDeg]
        rw [map_mul, map_mul, hu_ord (uC k), one_mul]
        have hprod_nz : (∏ i : Fin (D.n k), D.a k i) ∈ nonZeroDivisors V :=
          mem_nonZeroDivisors_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (htors k).1 i)
        obtain ⟨L, hL⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top hprod_nz)
        rw [Ring.ordFrac_eq_ord V, Ring.ordMonoidWithZeroHom_eq_coe V hprod_nz hL.symm,
          (htors k).2.1, ← hL, ENat.toNat_natCast]
      rw [hord_c, ← WithZero.coe_zpow, ← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id]
    have hprod_coe : ∀ (s : Finset ℕ) (f : ℕ → Multiplicative ℤ),
        ∏ k ∈ s, WithZero.coe (f k) = WithZero.coe (∏ k ∈ s, f k) := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, WithZero.coe_mul]
    rw [Finset.prod_congr rfl fun k _ ↦ hterm k, hprod_coe, ← ofAdd_sum]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
