module

public import Lib.General.Groups.RationalGL2.SL2FirstFundamentalHelper1
public import Lib.General.Groups.RationalGL2.SL2FirstFundamentalHelper2
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Helper part 3 for `SL2FirstFundamental`
-/

@[expose] public section

namespace RationalGL2

namespace SL2FirstFundamentalHelper

universe u

section

variable (k : Type u) [Field k] [Infinite k]

/-- **Characteristic-free `GL₂` First Fundamental Theorem on `Vʳ × (V∨)ʳ`**: over any infinite
field `k` (including `char k = 2`), every `GL₂(k)`-invariant polynomial in `r` vectors and `r`
covectors lies in `pairingSubalgebra k r`. -/
theorem gl2_fft_vecCovec (r : ℕ) {f : vecCovecRing k r}
    (hf : ∀ g : Matrix.GeneralLinearGroup (Fin 2) k, gl2ActVecCovec k g f = f) :
    f ∈ pairingSubalgebra k r := by
  classical
  let xDeg : ((Fin r × Fin 2) ⊕ (Fin r × Fin 2) →₀ ℕ) → ℕ :=
    fun μ ↦ ∑ i : Fin r, ∑ a : Fin 2, μ (Sum.inl (i, a))
  let yDeg : ((Fin r × Fin 2) ⊕ (Fin r × Fin 2) →₀ ℕ) → ℕ :=
    fun μ ↦ ∑ j : Fin r, ∑ b : Fin 2, μ (Sum.inr (j, b))
  have hxDeg_add : ∀ μ ν, xDeg (μ + ν) = xDeg μ + xDeg ν := fun μ ν ↦ by
    simp only [xDeg, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
  have hyDeg_add : ∀ μ ν, yDeg (μ + ν) = yDeg μ + yDeg ν := fun μ ν ↦ by
    simp only [yDeg, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
  have hf_deg : ∀ μ ∈ f.support, xDeg μ = yDeg μ := by
    intro μ hμ
    have hc : ∀ c : k, c ≠ 0 → c ^ xDeg μ = c ^ yDeg μ := by
      intro c hc0
      let g : Matrix.GeneralLinearGroup (Fin 2) k :=
        ⟨c • (1 : Matrix (Fin 2) (Fin 2) k), c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) k),
          by ext i j; simp [hc0], by ext i j; simp [hc0]⟩
      have hfg := congr_arg (fun q : vecCovecRing k r ↦ q.coeff μ) (hf g)
      have hact : (gl2ActVecCovec k g f).coeff μ =
          f.coeff μ * c ^ xDeg μ * c⁻¹ ^ yDeg μ := by
        conv_lhs => rw [f.as_sum, map_sum, MvPolynomial.coeff_sum]
        have hmon : ∀ ν : (Fin r × Fin 2) ⊕ (Fin r × Fin 2) →₀ ℕ,
            gl2ActVecCovec k g (MvPolynomial.monomial ν (f.coeff ν)) =
              MvPolynomial.monomial ν (f.coeff ν * c ^ xDeg ν * c⁻¹ ^ yDeg ν) := by
          intro ν
          rw [← mul_one (f.coeff ν), ← MvPolynomial.C_mul_monomial, ← prod_X_pow_eq_monomial,
            map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
            map_prod]
          have hterm : ∀ v : (Fin r × Fin 2) ⊕ (Fin r × Fin 2),
              gl2ActVecCovec k g (MvPolynomial.X v) =
                MvPolynomial.C (Sum.elim (fun _ ↦ c) (fun _ ↦ c⁻¹) v) * MvPolynomial.X v := by
            rintro (⟨i, a⟩ | ⟨j, b⟩)
            · fin_cases a <;> simp [gl2ActVecCovec, g, Fin.sum_univ_two]
            · fin_cases b <;> simp [gl2ActVecCovec, g, Fin.sum_univ_two]
          simp_rw [map_pow, hterm, mul_pow]
          rw [Finset.prod_mul_distrib]
          have hcw : (∏ v, (MvPolynomial.C (Sum.elim (fun _ ↦ c) (fun _ ↦ c⁻¹) v) : vecCovecRing k r) ^ ν v) =
              MvPolynomial.C (c ^ xDeg ν * c⁻¹ ^ yDeg ν) := by
            have h1 : (∏ v, (MvPolynomial.C (Sum.elim (fun _ ↦ c) (fun _ ↦ c⁻¹) v) : vecCovecRing k r) ^ ν v) =
                MvPolynomial.C (∏ v, Sum.elim (fun _ ↦ c) (fun _ ↦ c⁻¹) v ^ ν v) := by
              rw [map_prod]; exact Finset.prod_congr rfl fun v _ ↦ (map_pow (MvPolynomial.C : k →+* vecCovecRing k r) _ _).symm
            rw [h1, Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
            simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_pow_eq_pow_sum]
            rfl
          rw [hcw, prod_X_pow_eq_monomial, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one]
          congr 1; ring
        simp only [hmon, MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single μ (fun ν _ hν ↦ by simp [hν]) (fun h' ↦ absurd hμ h')]
        simp
      rw [hact] at hfg
      have hmul := congr_arg (· * c ^ yDeg μ) hfg
      have hcancel : f.coeff μ * c ^ xDeg μ * c⁻¹ ^ yDeg μ * c ^ yDeg μ = f.coeff μ * c ^ xDeg μ := by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hc0, one_pow, mul_one]
      rw [hcancel] at hmul
      exact mul_left_cancel₀ (MvPolynomial.mem_support_iff.mp hμ) hmul
    have hpoly : (Polynomial.X ^ xDeg μ - Polynomial.X ^ yDeg μ : Polynomial k) = 0 := by
      by_contra hne
      have hS : (Set.univ \ {(0 : k)}).Infinite := Set.infinite_univ.sdiff (Set.finite_singleton 0)
      obtain ⟨c, hcS, hcR⟩ :=
        hS.exists_notMem_finset (Polynomial.X ^ xDeg μ - Polynomial.X ^ yDeg μ : Polynomial k).roots.toFinset
      apply hcR
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      have hc0 : c ≠ 0 := by simpa using hcS
      simp [hc c hc0]
    have hcoeff := congr_arg (fun p : Polynomial k ↦ p.coeff (xDeg μ)) hpoly
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_true, Polynomial.coeff_zero] at hcoeff
    by_contra hne; simp [hne] at hcoeff
  let φ : vecCovecRing k r →ₐ[k] vecCoordRing k (r + r) :=
    MvPolynomial.aeval fun v ↦ match v with
      | Sum.inl (i, a) => MvPolynomial.X (finSumFinEquiv (Sum.inl i), a)
      | Sum.inr (j, 0) => -MvPolynomial.X (finSumFinEquiv (Sum.inr j), 1)
      | Sum.inr (j, 1) => MvPolynomial.X (finSumFinEquiv (Sum.inr j), 0)
  let ψ : vecCoordRing k (r + r) →ₐ[k] vecCovecRing k r :=
    MvPolynomial.aeval fun ⟨u, a⟩ ↦ match finSumFinEquiv.symm u with
      | Sum.inl i => MvPolynomial.X (Sum.inl (i, a))
      | Sum.inr j => if a = 0 then MvPolynomial.X (Sum.inr (j, 1)) else -MvPolynomial.X (Sum.inr (j, 0))
  have hψφ : ∀ h : vecCovecRing k r, ψ (φ h) = h := by
    intro h
    suffices h' : ψ.comp φ = AlgHom.id k (vecCovecRing k r) from AlgHom.congr_fun h' h
    apply MvPolynomial.algHom_ext
    rintro (⟨i, a⟩ | ⟨j, b⟩)
    · simp [φ, ψ]
    · fin_cases b <;>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, ψ, MvPolynomial.aeval_X, map_neg,
          finSumFinEquiv.symm_apply_apply] <;> simp
  have hφ_inv : ∀ g : Matrix.SpecialLinearGroup (Fin 2) k, sl2Act k g (φ f) = φ f := by
    intro g
    have hcomm : ∀ h : vecCovecRing k r, φ (gl2ActVecCovec k g.toGL h) = sl2Act k g (φ h) := by
      intro h
      suffices h' : φ.comp (gl2ActVecCovec k g.toGL) = (sl2Act k g).comp φ from AlgHom.congr_fun h' h
      apply MvPolynomial.algHom_ext
      rintro (⟨i, a⟩ | ⟨j, b⟩)
      · fin_cases a <;> simp [φ, gl2ActVecCovec, sl2Act, Fin.sum_univ_two]
      · have hinv : ((g.toGL⁻¹).1) = !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0] := by
          have : g.toGL⁻¹ = g⁻¹.toGL := (map_inv Matrix.SpecialLinearGroup.toGL g).symm
          rw [this]
          exact (Matrix.SpecialLinearGroup.coe_inv g).trans (Matrix.adjugate_fin_two g.1)
        fin_cases b <;> simp [φ, gl2ActVecCovec, sl2Act, Fin.sum_univ_two, hinv]; ring
    rw [← hcomm f, hf g.toGL]
  have hφf_mem : φ f ∈ bracketSubalgebra k (r + r) := sl2_fft_vectors k (r + r) hφ_inv
  let genD : Fin r → Fin r → vecCovecRing k r := fun i j ↦
    MvPolynomial.X (Sum.inl (i, 0)) * MvPolynomial.X (Sum.inl (j, 1)) -
      MvPolynomial.X (Sum.inl (j, 0)) * MvPolynomial.X (Sum.inl (i, 1))
  let genE : Fin r → Fin r → vecCovecRing k r := fun k1 k2 ↦
    MvPolynomial.X (Sum.inr (k1, 0)) * MvPolynomial.X (Sum.inr (k2, 1)) -
      MvPolynomial.X (Sum.inr (k2, 0)) * MvPolynomial.X (Sum.inr (k1, 1))
  let prodD : List (Fin r × Fin r) → vecCovecRing k r := fun L ↦ (L.map fun q ↦ genD q.1 q.2).prod
  let prodE : List (Fin r × Fin r) → vecCovecRing k r := fun L ↦ (L.map fun q ↦ genE q.1 q.2).prod
  let Mgen : Set (vecCovecRing k r) :=
    { g | ∃ p ∈ pairingSubalgebra k r, ∃ L, g = p * prodD L ∨ g = p * prodE L }
  let M : Submodule k (vecCovecRing k r) := Submodule.span k Mgen
  have hp_mem_M : ∀ p ∈ pairingSubalgebra k r, p ∈ M := fun p hp ↦
    Submodule.subset_span ⟨p, hp, [], Or.inl (by simp [prodD])⟩
  have hmul_DE : ∀ (L1 L2 : List (Fin r × Fin r)) (p q : vecCovecRing k r),
      p ∈ pairingSubalgebra k r → q ∈ pairingSubalgebra k r →
      (p * prodD L1) * (q * prodE L2) ∈ M := by
    intro L1
    induction L1 with
    | nil =>
      intro L2 p q hp hq
      exact Submodule.subset_span ⟨p * q, Subalgebra.mul_mem _ hp hq, L2,
        Or.inr (by simp [prodD, mul_assoc])⟩
    | cons a L1' ih =>
      intro L2 p q hp hq
      cases L2 with
      | nil =>
        exact Submodule.subset_span ⟨p * q, Subalgebra.mul_mem _ hp hq, a :: L1',
          Or.inl (by simp [prodE]; ring)⟩
      | cons b L2' =>
        have hcb : genD a.1 a.2 * genE b.1 b.2 ∈ pairingSubalgebra k r := by
          rw [show genD a.1 a.2 * genE b.1 b.2 =
              vecCovecPairing k a.1 b.1 * vecCovecPairing k a.2 b.2 -
                vecCovecPairing k a.1 b.2 * vecCovecPairing k a.2 b.1 from
            cauchy_binet_two k a.1 a.2 b.1 b.2]
          exact Subalgebra.sub_mem _
            (Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨(a.1, b.1), rfl⟩)
              (Algebra.subset_adjoin ⟨(a.2, b.2), rfl⟩))
            (Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨(a.1, b.2), rfl⟩)
              (Algebra.subset_adjoin ⟨(a.2, b.1), rfl⟩))
        have heq : (p * prodD (a :: L1')) * (q * prodE (b :: L2')) =
            (p * q * (genD a.1 a.2 * genE b.1 b.2) * prodD L1') * (1 * prodE L2') := by
          simp only [prodD, prodE, List.map_cons, List.prod_cons]; ring
        rw [heq]
        exact ih L2' _ 1 (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hp hq) hcb) (Subalgebra.one_mem _)
  have hM_mul : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M := by
    intro a ha b hb
    induction ha using Submodule.span_induction with
    | mem x hx =>
      induction hb using Submodule.span_induction with
      | mem y hy =>
        rcases hx with ⟨p, hp, L1, rfl | rfl⟩ <;> rcases hy with ⟨q, hq, L2, rfl | rfl⟩
        · exact Submodule.subset_span ⟨p * q, Subalgebra.mul_mem _ hp hq, L1 ++ L2,
            Or.inl (by simp [prodD]; ring)⟩
        · exact hmul_DE L1 L2 p q hp hq
        · rw [mul_comm]; exact hmul_DE L2 L1 q p hq hp
        · exact Submodule.subset_span ⟨p * q, Subalgebra.mul_mem _ hp hq, L1 ++ L2,
            Or.inr (by simp [prodE]; ring)⟩
      | zero => simp
      | add y1 y2 _ _ ih1 ih2 => rw [mul_add]; exact M.add_mem ih1 ih2
      | smul c y _ ih => rw [mul_smul_comm]; exact M.smul_mem c ih
    | zero => simp
    | add x1 x2 _ _ ih1 ih2 => rw [add_mul]; exact M.add_mem ih1 ih2
    | smul c x _ ih => rw [smul_mul_assoc]; exact M.smul_mem c ih
  have hψ_mem : ∀ h ∈ bracketSubalgebra k (r + r), ψ h ∈ M := by
    intro h hh
    induction hh using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨⟨u, v⟩, rfl⟩
      simp only [pluckerBracket, map_sub, map_mul, ψ, MvPolynomial.aeval_X]
      rcases hu : finSumFinEquiv.symm u with i | j <;>
        rcases hv : finSumFinEquiv.symm v with i' | j'
      · exact Submodule.subset_span ⟨1, Subalgebra.one_mem _, [(i, i')],
          Or.inl (by simp [prodD, genD])⟩
      · convert M.neg_mem (hp_mem_M (vecCovecPairing k i j') (Algebra.subset_adjoin ⟨(i, j'), rfl⟩)) using 1
        simp [vecCovecPairing]; ring
      · convert hp_mem_M (vecCovecPairing k i' j) (Algebra.subset_adjoin ⟨(i', j), rfl⟩) using 1
        simp [vecCovecPairing]; ring
      · exact Submodule.subset_span ⟨1, Subalgebra.one_mem _, [(j, j')],
          Or.inr (by simp [prodE, genE]; ring)⟩
    | algebraMap c =>
      simpa [AlgHom.commutes] using hp_mem_M (MvPolynomial.C c) (Subalgebra.algebraMap_mem _ c)
    | add x y _ _ ihx ihy => rw [map_add]; exact M.add_mem ihx ihy
    | mul x y _ _ ihx ihy => rw [map_mul]; exact hM_mul _ ihx _ ihy
  have hf_mem_M : f ∈ M := by rw [← hψφ f]; exact hψ_mem _ hφf_mem
  have hpair_bal : ∀ p ∈ pairingSubalgebra k r, ∀ μ ∈ p.support, xDeg μ = yDeg μ := by
    intro p hp
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨⟨i, j⟩, rfl⟩
      intro μ hμ
      rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h0 | h1 <;>
        · obtain ⟨μ1, hμ1, μ2, hμ2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ ‹_›)
          simp only [MvPolynomial.support_X, Finset.mem_singleton] at hμ1 hμ2
          subst hμ1; subst hμ2; simp [xDeg, yDeg, Finsupp.single_apply]
    | algebraMap c =>
      intro μ hμ
      rw [MvPolynomial.mem_support_iff, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C] at hμ
      split_ifs at hμ with h0
      · subst h0; simp [xDeg, yDeg]
      · exact absurd rfl hμ
    | add x y _ _ ihx ihy =>
      intro μ hμ
      rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h | h
      · exact ihx μ h
      · exact ihy μ h
    | mul x y _ _ ihx ihy =>
      intro μ hμ
      obtain ⟨μ1, hμ1, μ2, hμ2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ)
      rw [hxDeg_add, hyDeg_add, ihx μ1 hμ1, ihy μ2 hμ2]
  have hprod_deg : ∀ (isD : Bool) (L : List (Fin r × Fin r)),
      ∀ μ ∈ (L.map fun q ↦ if isD then genD q.1 q.2 else genE q.1 q.2).prod.support,
        (if isD then xDeg μ = 2 * L.length ∧ yDeg μ = 0 else xDeg μ = 0 ∧ yDeg μ = 2 * L.length) := by
    intro isD L
    induction L with
    | nil =>
      intro μ hμ
      have h0 : μ = 0 := by
        simpa [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] using hμ
      subst h0; cases isD <;> simp [xDeg, yDeg]
    | cons q L' ih =>
      intro μ hμ
      simp only [List.map_cons, List.prod_cons] at hμ
      obtain ⟨μ1, hμ1, μ2, hμ2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ)
      have hq : if isD then xDeg μ1 = 2 ∧ yDeg μ1 = 0 else xDeg μ1 = 0 ∧ yDeg μ1 = 2 := by
        cases isD <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hμ1 ⊢
        · rw [show genE q.1 q.2 = _ + -_ from sub_eq_add_neg _ _] at hμ1
          rcases Finset.mem_union.mp (MvPolynomial.support_add hμ1) with h0 | h1
          · obtain ⟨a1, ha1, a2, ha2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h0)
            simp only [MvPolynomial.support_X, Finset.mem_singleton] at ha1 ha2
            subst ha1; subst ha2; simp [xDeg, yDeg, Finsupp.single_apply, Finset.sum_add_distrib]
          · rw [MvPolynomial.support_neg] at h1
            obtain ⟨a1, ha1, a2, ha2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h1)
            simp only [MvPolynomial.support_X, Finset.mem_singleton] at ha1 ha2
            subst ha1; subst ha2; simp [xDeg, yDeg, Finsupp.single_apply, Finset.sum_add_distrib]
        · rw [show genD q.1 q.2 = _ + -_ from sub_eq_add_neg _ _] at hμ1
          rcases Finset.mem_union.mp (MvPolynomial.support_add hμ1) with h0 | h1
          · obtain ⟨a1, ha1, a2, ha2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h0)
            simp only [MvPolynomial.support_X, Finset.mem_singleton] at ha1 ha2
            subst ha1; subst ha2; simp [xDeg, yDeg, Finsupp.single_apply, Finset.sum_add_distrib]
          · rw [MvPolynomial.support_neg] at h1
            obtain ⟨a1, ha1, a2, ha2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h1)
            simp only [MvPolynomial.support_X, Finset.mem_singleton] at ha1 ha2
            subst ha1; subst ha2; simp [xDeg, yDeg, Finsupp.single_apply, Finset.sum_add_distrib]
      have hL := ih μ2 hμ2
      cases isD <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hq hL ⊢ <;>
        · rw [hxDeg_add, hyDeg_add, hq.1, hq.2, hL.1, hL.2]; simp [Nat.mul_succ, Nat.add_comm]
  let Wne : Submodule k (vecCovecRing k r) :=
    { carrier := { g | ∀ μ ∈ g.support, xDeg μ ≠ yDeg μ }
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb μ hμ ↦ by
        rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h | h
        · exact ha μ h
        · exact hb μ h
      smul_mem' := fun c a ha μ hμ ↦
        ha μ (MvPolynomial.mem_support_iff.mpr fun h0 ↦
          MvPolynomial.mem_support_iff.mp hμ (by simp [h0])) }
  have hM_split : M ≤ (pairingSubalgebra k r).toSubmodule ⊔ Wne := by
    rw [Submodule.span_le]
    rintro g ⟨p, hp, L, rfl | rfl⟩
    · cases L with
      | nil => exact Submodule.mem_sup_left (by simpa [prodD] using hp)
      | cons a L' =>
        refine Submodule.mem_sup_right fun μ hμ ↦ ?_
        obtain ⟨μ1, hμ1, μ2, hμ2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ)
        obtain ⟨hx2, hy2⟩ := hprod_deg true (a :: L') μ2 (by simpa [prodD] using hμ2)
        rw [hxDeg_add, hyDeg_add, hpair_bal p hp μ1 hμ1, hx2, hy2]; simp
    · cases L with
      | nil => exact Submodule.mem_sup_left (by simpa [prodE] using hp)
      | cons a L' =>
        refine Submodule.mem_sup_right fun μ hμ ↦ ?_
        obtain ⟨μ1, hμ1, μ2, hμ2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ)
        obtain ⟨hx2, hy2⟩ := hprod_deg false (a :: L') μ2 (by simpa [prodE] using hμ2)
        rw [hxDeg_add, hyDeg_add, hpair_bal p hp μ1 hμ1, hx2, hy2]; simp
  obtain ⟨g0, hg0, g1, hg1, hfg⟩ := Submodule.mem_sup.mp (hM_split hf_mem_M)
  have heq : f = g0 := by
    rw [← sub_eq_zero]
    have hdiff : f - g0 = g1 := by rw [← hfg]; ring
    rw [← MvPolynomial.support_eq_empty]
    by_contra hne
    obtain ⟨μ, hμ⟩ := Finset.ne_empty_iff_nonempty.mp hne
    have hbal : xDeg μ = yDeg μ := by
      have hμ' := hμ
      rw [sub_eq_add_neg] at hμ'
      rcases Finset.mem_union.mp (MvPolynomial.support_add hμ') with h | h
      · exact hf_deg μ h
      · rw [MvPolynomial.support_neg] at h; exact hpair_bal g0 hg0 μ h
    exact hg1 μ (hdiff ▸ hμ) hbal
  rwa [heq]

end

end SL2FirstFundamentalHelper

end RationalGL2
