module

public import Lib.General.Groups.RationalGL2.MatrixDetQuotientHelper1
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs
import TauCeti.Algebra.Coalgebra.Comodule.Abelian

/-!
# Helper part 2 for `MatrixDetQuotient`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace MatrixDetQuotientHelper

universe u

section

variable (k : Type u) [Field k]

lemma mul_matDet_mem_detPrefixIdeal_iff {r m : ℕ} (hm : m < r) (p : matrixCoordRing k r) :
    p * matDet k ⟨m, hm⟩ ∈ detPrefixIdeal k r m ↔ p ∈ detPrefixIdeal k r m := by
  refine ⟨fun hpm ↦ ?_, fun hp ↦ Ideal.mul_mem_right _ (detPrefixIdeal k r m) hp⟩
  let σ₁ := { v : Fin r × Fin 2 × Fin 2 // v.1.1 ≠ m }
  let σ₂ := Fin 2 × Fin 2
  let eVar : (Fin r × Fin 2 × Fin 2) ≃ σ₂ ⊕ σ₁ :=
    { toFun := fun v ↦ if h : v.1.1 = m then Sum.inl v.2 else Sum.inr ⟨v, h⟩
      invFun := Sum.elim (fun ab ↦ (⟨m, hm⟩, ab)) Subtype.val
      left_inv := fun ⟨⟨i, hi⟩, ab⟩ ↦ by
        by_cases h : i = m
        · subst h; simp
        · simp [h]
      right_inv := fun x ↦ by
        rcases x with ab | ⟨v, hv⟩
        · simp
        · dsimp only
          split_ifs with h
          · exact absurd h hv
          · rfl }
  let eAlg : matrixCoordRing k r ≃ₐ[k] MvPolynomial σ₂ (MvPolynomial σ₁ k) :=
    (MvPolynomial.renameEquiv k eVar).trans (MvPolynomial.sumAlgEquiv k σ₂ σ₁)
  let det₁ (i : Fin r) (hi : i.1 ≠ m) : MvPolynomial σ₁ k :=
    MvPolynomial.X ⟨(i, 0, 0), hi⟩ * MvPolynomial.X ⟨(i, 1, 1), hi⟩ -
      MvPolynomial.X ⟨(i, 0, 1), hi⟩ * MvPolynomial.X ⟨(i, 1, 0), hi⟩
  let I₀ : Ideal (MvPolynomial σ₁ k) :=
    Ideal.span { q | ∃ (i : Fin r) (hi : i.1 < m), q = det₁ i (Nat.ne_of_lt hi) }
  let ψ : matrixCoordRing k r →+* MvPolynomial σ₂ (MvPolynomial σ₁ k ⧸ I₀) :=
    (MvPolynomial.map (Ideal.Quotient.mk I₀)).comp eAlg.toRingHom
  have heAlg_det_lt : ∀ (i : Fin r) (hi : i.1 < m),
      eAlg (matDet k i) = MvPolynomial.C (det₁ i (Nat.ne_of_lt hi)) := fun i hi ↦ by
    have hne : i.1 ≠ m := Nat.ne_of_lt hi
    simp [eAlg, matDet, coordMat, Matrix.det_fin_two, eVar, hne, det₁]
  have heAlg_det_m : eAlg (matDet k ⟨m, hm⟩) =
      MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
        MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) := by
    simp [eAlg, matDet, coordMat, Matrix.det_fin_two, eVar]
  have hker : ∀ q : matrixCoordRing k r, ψ q = 0 ↔ q ∈ detPrefixIdeal k r m := fun q ↦ by
    constructor
    · intro hq
      have hcoeff : ∀ s : σ₂ →₀ ℕ, (eAlg q).coeff s ∈ I₀ := fun s ↦ by
        have hs := congrArg (fun f : MvPolynomial σ₂ (MvPolynomial σ₁ k ⧸ I₀) ↦ f.coeff s) hq
        simpa [ψ, MvPolynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] using hs
      have hsum : eAlg q = ∑ s ∈ (eAlg q).support,
          MvPolynomial.C ((eAlg q).coeff s) * MvPolynomial.monomial s 1 := by
        conv_lhs => rw [(eAlg q).as_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by simp [MvPolynomial.C_mul_monomial]
      rw [← eAlg.symm_apply_apply q, hsum, map_sum]
      refine Ideal.sum_mem _ fun s _ ↦ ?_
      rw [map_mul]
      refine Ideal.mul_mem_right _ (detPrefixIdeal k r m) ?_
      have hsI := hcoeff s
      rw [Submodule.mem_span_set] at hsI
      obtain ⟨c, hc_supp, hc_sum⟩ := hsI
      rw [← hc_sum, Finsupp.sum, map_sum, map_sum]
      refine Ideal.sum_mem _ fun d hd ↦ ?_
      obtain ⟨i, hi, hdi⟩ := hc_supp hd
      rw [smul_eq_mul, hdi, map_mul, map_mul]
      refine Ideal.mul_mem_left _ _ ?_
      have hC : eAlg.symm (MvPolynomial.C (det₁ i (Nat.ne_of_lt hi))) = matDet k i := by
        rw [← heAlg_det_lt i hi, eAlg.symm_apply_apply]
      change eAlg.symm (MvPolynomial.C (det₁ i (Nat.ne_of_lt hi))) ∈ detPrefixIdeal k r m
      rw [hC]
      exact Ideal.subset_span ⟨i, hi, rfl⟩
    · intro hq
      rw [detPrefixIdeal, Submodule.mem_span_set] at hq
      obtain ⟨c, hc_supp, hc_sum⟩ := hq
      rw [← hc_sum, Finsupp.sum, map_sum]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      obtain ⟨i, hi, hdi⟩ := hc_supp hd
      rw [smul_eq_mul, hdi, map_mul]
      have hd0 : ψ (matDet k i) = 0 := by
        have hmem : det₁ i (Nat.ne_of_lt hi) ∈ I₀ := Ideal.subset_span ⟨i, hi, rfl⟩
        simp [ψ, heAlg_det_lt i hi, Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
      rw [hd0, mul_zero]
  rw [← hker]
  have hmul : ψ p * (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)) = 0 := by
    have h0 := (hker _).mpr hpm
    simpa [ψ, map_mul, heAlg_det_m] using h0
  by_contra hp0
  have hne : (ψ p).support.Nonempty := MvPolynomial.support_nonempty.mpr hp0
  let M : ℕ := (ψ p).support.sup (fun s ↦ s (0, 0))
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ : ∃ s₀ ∈ (ψ p).support, s₀ (0, 0) = M := by
    obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_mem_eq_sup _ hne (fun s : σ₂ →₀ ℕ ↦ s (0, 0))
    exact ⟨s₀, hs₀, hmax.symm⟩
  let t : σ₂ →₀ ℕ := s₀ + (Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1)
  have hcoeff := congrArg (fun f : MvPolynomial σ₂ (MvPolynomial σ₁ k ⧸ I₀) ↦ f.coeff t) hmul
  rw [AddMonoidAlgebra.coeff_zero, mul_sub, AddMonoidAlgebra.coeff_sub, Finsupp.coe_zero,
    Pi.zero_apply, Finsupp.sub_apply] at hcoeff
  have h1 : (ψ p * (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1))).coeff t = (ψ p).coeff s₀ := by
    simp [t, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  have h2 : (ψ p * (MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0))).coeff t = 0 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.coeff_mul, Finset.sum_eq_zero]
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    rw [MvPolynomial.coeff_monomial]
    split_ifs with hb
    · have h01 : ((0 : Fin 2), (1 : Fin 2)) ≠ (0, 0) := by decide
      have h10 : ((1 : Fin 2), (0 : Fin 2)) ≠ (0, 0) := by decide
      have h11 : ((1 : Fin 2), (1 : Fin 2)) ≠ (0, 0) := by decide
      have hb0 : b (0, 0) = 0 := by
        dsimp at hb
        rw [← hb]; simp [h01.symm, h10.symm]
      have ht0 : t (0, 0) = M + 1 := by
        simp [t, hs₀_max, h11.symm]
      have ha0 : a (0, 0) = M + 1 := by
        have h := congrArg (fun f : σ₂ →₀ ℕ ↦ f (0, 0)) hab
        rw [Finsupp.add_apply, hb0, add_zero, ht0] at h
        exact h
      have ha_nmem : a ∉ (ψ p).support := fun ha_mem ↦ by
        have := Finset.le_sup (f := fun s : σ₂ →₀ ℕ ↦ s (0, 0)) ha_mem
        omega
      rw [Finsupp.notMem_support_iff.mp ha_nmem, zero_mul]
    · simp
  rw [h1, h2, sub_zero] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hs₀_mem) hcoeff

/-- For `m < r`, multiplication by `det(ρ_m)` and projection form a short exact sequence
`0 → Q_{m, d} → Q_{m, d+2} → Q_{m+1, d+2} → 0` of `GL₂`-modules. -/
theorem exists_shortExact_matrixCoordQuotDet (r m d : ℕ) (hm : m < r) :
    ∃ (f : matrixCoordQuotDetDegObj k r m d ⟶ matrixCoordQuotDetDegObj k r m (d + 2))
      (h : f ≫ matrixCoordQuotDetStepProj k r m (d + 2) = 0),
      (ShortComplex.mk f (matrixCoordQuotDetStepProj k r m (d + 2)) h).ShortExact ∧
        ∀ p : matrixCoordDegObj k r d,
          f (Submodule.Quotient.mk p) =
            Submodule.Quotient.mk (mulMatDetDegHom k ⟨m, hm⟩ d p) := by
  let _ := (detPrefixDegSubcomodule k r m d).instComoduleQuotient
  let _ := (detPrefixDegSubcomodule k r m (d + 2)).instComoduleQuotient
  let _ := (detPrefixDegSubcomodule k r (m + 1) (d + 2)).instComoduleQuotient
  let gHom : matrixCoordDegObj k r d ⟶ matrixCoordQuotDetDegObj k r m (d + 2) :=
    TauCeti.Comodule.Hom.comp (detPrefixDegSubcomodule k r m (d + 2)).mkQ
      (mulMatDetDegHom k ⟨m, hm⟩ d)
  have hker : ∀ p ∈ detPrefixDegSubcomodule k r m d, gHom p = 0 := fun p hp ↦ by
    change Submodule.Quotient.mk (mulMatDetDegHom k ⟨m, hm⟩ d p) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change mulMatDetDegHom k ⟨m, hm⟩ d p ∈ detPrefixDegSubcomodule k r m (d + 2)
    have hp1 : (p.1 : matrixCoordRing k r) ∈ detPrefixIdeal k r m :=
      (mem_detPrefixDegSubcomodule_iff k r m d p).mp hp
    rw [mem_detPrefixDegSubcomodule_iff]
    exact Ideal.mul_mem_right _ (detPrefixIdeal k r m) hp1
  let f : matrixCoordQuotDetDegObj k r m d ⟶ matrixCoordQuotDetDegObj k r m (d + 2) :=
    TauCeti.ComoduleCat.ofHom k (OGL2 k) ((detPrefixDegSubcomodule k r m d).liftQ gHom hker)
  have hf_mk : ∀ p : matrixCoordDegObj k r d,
      f (Submodule.Quotient.mk p) = Submodule.Quotient.mk (mulMatDetDegHom k ⟨m, hm⟩ d p) :=
    fun p ↦ TauCeti.Subcomodule.liftQ_apply (detPrefixDegSubcomodule k r m d) gHom hker p
  have hproj_mk : ∀ q : matrixCoordDegObj k r (d + 2),
      matrixCoordQuotDetStepProj k r m (d + 2) (Submodule.Quotient.mk q) =
        Submodule.Quotient.mk q := fun q ↦
    TauCeti.Subcomodule.liftQ_apply (detPrefixDegSubcomodule k r m (d + 2))
      (detPrefixDegSubcomodule k r (m + 1) (d + 2)).mkQ _ q
  have hfg : f ≫ matrixCoordQuotDetStepProj k r m (d + 2) = 0 := by
    ext x
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change matrixCoordQuotDetStepProj k r m (d + 2) (f (Submodule.Quotient.mk p)) = 0
    rw [hf_mk, hproj_mk]
    change (Submodule.Quotient.mk (mulMatDetDegHom k ⟨m, hm⟩ d p) :
      _ ⧸ (detPrefixDegSubcomodule k r (m + 1) (d + 2)).toSubmodule) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change mulMatDetDegHom k ⟨m, hm⟩ d p ∈ detPrefixDegSubcomodule k r (m + 1) (d + 2)
    rw [mem_detPrefixDegSubcomodule_iff]
    exact Ideal.mul_mem_left (detPrefixIdeal k r (m + 1)) (p.1 : matrixCoordRing k r)
      (Ideal.subset_span ⟨⟨m, hm⟩, Nat.lt_succ_self m, rfl⟩)
  refine ⟨f, hfg, TauCeti.ComoduleCat.shortComplex_shortExact _ ?_ ?_ ?_, hf_mk⟩
  · intro y
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨fun hqy ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · change matrixCoordQuotDetStepProj k r m (d + 2) (Submodule.Quotient.mk q) = 0 at hqy
      rw [hproj_mk] at hqy
      change (Submodule.Quotient.mk q :
        _ ⧸ (detPrefixDegSubcomodule k r (m + 1) (d + 2)).toSubmodule) = 0 at hqy
      rw [Submodule.Quotient.mk_eq_zero] at hqy
      have hsplit : detPrefixDegSubcomodule k r (m + 1) (d + 2) =
          detPrefixDegSubcomodule k r m (d + 2) ⊔
            TauCeti.Comodule.Hom.range (mulMatDetDegHom k ⟨m, hm⟩ d) := by
        ext x
        simp only [← TauCeti.Subcomodule.mem_toSubmodule, detPrefixDegSubcomodule,
          TauCeti.Subcomodule.sup_toSubmodule, TauCeti.Subcomodule.iSup_toSubmodule,
          TauCeti.Comodule.Hom.range_toSubmodule]
        have hsub : (⨆ (i : Fin r) (_ : i.1 < m + 1),
              LinearMap.range (mulMatDetDegHom k i d).toLinearMap) =
            (⨆ (i : Fin r) (_ : i.1 < m),
              LinearMap.range (mulMatDetDegHom k i d).toLinearMap) ⊔
              LinearMap.range (mulMatDetDegHom k ⟨m, hm⟩ d).toLinearMap := by
          refine le_antisymm (iSup₂_le fun i hi ↦ ?_) (sup_le (iSup₂_le fun i hi ↦
            le_iSup₂_of_le i (Nat.lt_succ_of_lt hi) le_rfl) (le_iSup₂_of_le ⟨m, hm⟩ (Nat.lt_succ_self m) le_rfl))
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
          · exact ((le_iSup_of_le hlt le_rfl).trans (le_iSup (fun i : Fin r ↦
              ⨆ (_ : i.1 < m), LinearMap.range (mulMatDetDegHom k i d).toLinearMap) i)).trans
              le_sup_left
          · have hieq : i = ⟨m, hm⟩ := Fin.ext heq
            subst hieq; exact le_sup_right
        rw [hsub]
      change q ∈ detPrefixDegSubcomodule k r (m + 1) (d + 2) at hqy
      rw [hsplit, TauCeti.Subcomodule.mem_sup] at hqy
      obtain ⟨a, ha, b, hb, rfl⟩ := hqy
      rw [← TauCeti.Subcomodule.mem_toSubmodule, TauCeti.Comodule.Hom.range_toSubmodule] at hb
      obtain ⟨p, rfl⟩ := hb
      refine ⟨Submodule.Quotient.mk p, ?_⟩
      change f (Submodule.Quotient.mk p) = Submodule.Quotient.mk (a + mulMatDetDegHom k ⟨m, hm⟩ d p)
      rw [hf_mk]
      symm
      change (Submodule.Quotient.mk (a + mulMatDetDegHom k ⟨m, hm⟩ d p) :
        (matrixCoordDegObj k r (d + 2) : Type _) ⧸
          (detPrefixDegSubcomodule k r m (d + 2)).toSubmodule) = Submodule.Quotient.mk _
      rw [Submodule.Quotient.eq]
      simpa [sub_eq_add_neg] using ha
    · rw [← hx]
      exact congrArg (fun (φ : matrixCoordQuotDetDegObj k r m d ⟶
        matrixCoordQuotDetDegObj k r (m + 1) (d + 2)) ↦ φ x) hfg
  · intro x₁ x₂ hx
    obtain ⟨p₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x₁
    obtain ⟨p₂, rfl⟩ := Submodule.Quotient.mk_surjective _ x₂
    change f (Submodule.Quotient.mk p₁) = f (Submodule.Quotient.mk p₂) at hx
    rw [hf_mk, hf_mk] at hx
    have hx' : (Submodule.Quotient.mk (mulMatDetDegHom k ⟨m, hm⟩ d p₁) :
        _ ⧸ (detPrefixDegSubcomodule k r m (d + 2)).toSubmodule) =
        Submodule.Quotient.mk (mulMatDetDegHom k ⟨m, hm⟩ d p₂) := hx
    rw [Submodule.Quotient.eq] at hx'
    change mulMatDetDegHom k ⟨m, hm⟩ d p₁ - mulMatDetDegHom k ⟨m, hm⟩ d p₂ ∈
      detPrefixDegSubcomodule k r m (d + 2) at hx'
    change (Submodule.Quotient.mk p₁ :
      _ ⧸ (detPrefixDegSubcomodule k r m d).toSubmodule) = Submodule.Quotient.mk p₂
    rw [Submodule.Quotient.eq]
    change p₁ - p₂ ∈ detPrefixDegSubcomodule k r m d
    rw [← map_sub, mem_detPrefixDegSubcomodule_iff] at hx'
    rw [mem_detPrefixDegSubcomodule_iff]
    dsimp only [mulMatDetDegHom] at hx'
    exact (mul_matDet_mem_detPrefixIdeal_iff k hm _).mp hx'
  · intro z
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨Submodule.Quotient.mk q, hproj_mk q⟩

noncomputable def segreExp {r : ℕ} (s : (Fin r × Fin 2 × Fin 2) →₀ ℕ) :
    ((Fin r × Fin 2) ⊕ (Fin r × Fin 2)) →₀ ℕ :=
  s.sum fun v e ↦ e • (Finsupp.single (Sum.inl (v.1, v.2.1)) 1 +
    Finsupp.single (Sum.inr (v.1, v.2.2)) 1)

lemma segreMultiAlgHom_monomial {r : ℕ} (s : (Fin r × Fin 2 × Fin 2) →₀ ℕ) (c : k) :
    segreMultiAlgHom k r (MvPolynomial.monomial s c) = MvPolynomial.monomial (segreExp s) c := by
  rw [MvPolynomial.monomial_eq, map_mul, segreMultiAlgHom, MvPolynomial.aeval_C]
  change MvPolynomial.C c * segreMultiAlgHom k r (s.prod fun n e ↦ MvPolynomial.X n ^ e) = _
  induction s using Finsupp.induction with
  | zero => simp [segreExp]
  | single_add v e s hv he ih =>
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
    simp only [Finsupp.prod_single_index, pow_zero, map_mul, map_pow]
    rw [mul_left_comm, ih]
    have hX : segreMultiAlgHom k r (MvPolynomial.X v) =
        MvPolynomial.monomial (Finsupp.single (Sum.inl (v.1, v.2.1)) 1 +
          Finsupp.single (Sum.inr (v.1, v.2.2)) 1) 1 := by
      rcases v with ⟨i, a, b⟩
      rw [segreMultiAlgHom, MvPolynomial.aeval_X]
      simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
    rw [hX, MvPolynomial.monomial_pow, one_pow, MvPolynomial.monomial_mul_monomial, one_mul]
    congr 1
    congr 1
    rw [segreExp]
    have hadd : (Finsupp.single v e + s).sum
          (fun (v : Fin r × Fin 2 × Fin 2) (c : ℕ) ↦
            c • (Finsupp.single (Sum.inl (v.1, v.2.1)) 1 + Finsupp.single (Sum.inr (v.1, v.2.2)) 1)) =
        e • (Finsupp.single (Sum.inl (v.1, v.2.1)) 1 + Finsupp.single (Sum.inr (v.1, v.2.2)) 1) +
          s.sum (fun (v : Fin r × Fin 2 × Fin 2) (c : ℕ) ↦
            c • (Finsupp.single (Sum.inl (v.1, v.2.1)) 1 + Finsupp.single (Sum.inr (v.1, v.2.2)) 1)) := by
      rw [Finsupp.sum_add_index'
          (fun v ↦ zero_smul ℕ (Finsupp.single (Sum.inl (v.1, v.2.1)) 1 +
            Finsupp.single (Sum.inr (v.1, v.2.2)) 1))
          (fun v c₁ c₂ ↦ add_smul c₁ c₂ (Finsupp.single (Sum.inl (v.1, v.2.1)) 1 +
            Finsupp.single (Sum.inr (v.1, v.2.2)) 1)),
        Finsupp.sum_single_index (zero_smul ℕ (Finsupp.single (Sum.inl (v.1, v.2.1)) 1 +
          Finsupp.single (Sum.inr (v.1, v.2.2)) 1))]
    dsimp only [segreExp]
    rw [hadd]

lemma segreExp_apply_inl {r : ℕ} (s : (Fin r × Fin 2 × Fin 2) →₀ ℕ) (i : Fin r) (a : Fin 2) :
    segreExp s (Sum.inl (i, a)) = s (i, a, 0) + s (i, a, 1) := by
  simp only [segreExp, Finsupp.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.add_apply, Finsupp.single_apply]
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
  rw [Fintype.sum_prod_type]
  fin_cases a <;> simp [Fin.sum_univ_two]

lemma segreExp_apply_inr {r : ℕ} (s : (Fin r × Fin 2 × Fin 2) →₀ ℕ) (i : Fin r) (b : Fin 2) :
    segreExp s (Sum.inr (i, b)) = s (i, 0, b) + s (i, 1, b) := by
  simp only [segreExp, Finsupp.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.add_apply, Finsupp.single_apply]
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
  rw [Fintype.sum_prod_type]
  fin_cases b <;> simp [Fin.sum_univ_two]

end

end MatrixDetQuotientHelper

end RationalGL2
