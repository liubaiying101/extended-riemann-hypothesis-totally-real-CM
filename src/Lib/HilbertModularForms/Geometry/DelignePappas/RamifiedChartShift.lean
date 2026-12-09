module

public import Lib.HilbertModularForms.Geometry.DelignePappas.RamifiedDualizing

/-!
# Shift Operator and Forward Chart Construction `exists_chartPointOfPoly`

Defines the `(r, s)`-chart basis `dpChartVec`, the companion-block shift operator `shiftOp`,
generators `chartGen₁`/`chartGen₂`, `chartLinearMapAux`, `prodFinEquiv`,
`baseChangeAdjoinRootEquiv`, and `adjoinRootAction`, and proves `dualizingForm_baseChange_eq`
and `exists_chartPointOfPoly`.
-/

@[expose] public section

noncomputable section

open TensorProduct Polynomial

namespace Lib.HilbertModularForms.Geometry.DelignePappas

universe u

/-- The `e = r + s` vectors in `AdjoinRoot E × Dual R (AdjoinRoot E)` defining the `(r, s)`-chart:
`(π^i, 0)` for `0 ≤ i < r` and `(0, dualizingFormB (π^j))` for `0 ≤ j < s`. -/
def dpChartVec {R : Type u} [CommRing R] {E : Polynomial R} {e : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = e) (r s : ℕ) (_hrs : r + s = e) :
    Fin e → AdjoinRoot E × Module.Dual R (AdjoinRoot E) :=
  fun k ↦
    if k.val < r then (AdjoinRoot.root E ^ k.val, 0)
    else (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ (k.val - r)))

/-- Companion-block endomorphism on `(Fin r → B) × (Fin s → B)` representing multiplication by `π`
with parameters `(a, c, b, d)`. -/
def shiftOp {B : Type u} [CommRing B] {r s : ℕ}
    (a : Fin r → B) (c : Fin s → B) (b : Fin s → B) (d : Fin r → B) :
    ((Fin r → B) × (Fin s → B)) →ₗ[B] ((Fin r → B) × (Fin s → B)) where
  toFun p :=
    (fun i ↦ (if h : 0 < i.val then p.1 ⟨i.val - 1, by omega⟩ else 0) +
        (if hr : 0 < r then a i * p.1 ⟨r - 1, by omega⟩ else 0) +
        (if hs : 0 < s then d i * p.2 ⟨s - 1, by omega⟩ else 0),
     fun j ↦ (if h : 0 < j.val then p.2 ⟨j.val - 1, by omega⟩ else 0) +
        (if hr : 0 < r then b j * p.1 ⟨r - 1, by omega⟩ else 0) +
        (if hs : 0 < s then c j * p.2 ⟨s - 1, by omega⟩ else 0))
  map_add' p q := by
    ext i <;> dsimp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> ring
  map_smul' t p := by
    ext i <;> dsimp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply] <;> split_ifs <;> ring

/-- First cyclic generator of `(Fin r → B) × (Fin s → B)` under `shiftOp a c b d`. -/
def chartGen₁ {B : Type u} [CommRing B] {r s : ℕ} (b : Fin s → B) :
    (Fin r → B) × (Fin s → B) :=
  if hr : 0 < r then (Pi.single ⟨0, hr⟩ 1, 0) else (0, b)

/-- Second cyclic generator of `(Fin r → B) × (Fin s → B)` under `shiftOp a c b d`. -/
def chartGen₂ {B : Type u} [CommRing B] {r s : ℕ} (d : Fin r → B) :
    (Fin r → B) × (Fin s → B) :=
  if hs : 0 < s then (0, Pi.single ⟨0, hs⟩ 1) else (d, 0)

/-- The `B`-linear map `B[T] × B[T] →ₗ[B] (Fin r → B) × (Fin s → B)` sending
`(p, q) ↦ p(shiftOp) (chartGen₁ b) + q(shiftOp) (chartGen₂ d)`. -/
def chartLinearMapAux {B : Type u} [CommRing B] {r s : ℕ}
    (a : Fin r → B) (c : Fin s → B) (b : Fin s → B) (d : Fin r → B) :
    (Polynomial B × Polynomial B) →ₗ[B] ((Fin r → B) × (Fin s → B)) where
  toFun pq :=
    Polynomial.aeval (shiftOp a c b d) pq.1 (chartGen₁ b) +
      Polynomial.aeval (shiftOp a c b d) pq.2 (chartGen₂ d)
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel
  map_smul' t x := by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
    smul_add, RingHom.id_apply]

/-- Canonical `B`-linear equivalence `(Fin r → B) × (Fin s → B) ≃ₗ[B] (Fin (r + s) → B)`. -/
def prodFinEquiv (B : Type u) [CommRing B] (r s : ℕ) :
    ((Fin r → B) × (Fin s → B)) ≃ₗ[B] (Fin (r + s) → B) where
  toFun p k := if h : k.val < r then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - r, by omega⟩
  invFun w := (fun i ↦ w ⟨i.val, by omega⟩, fun j ↦ w ⟨r + j.val, by omega⟩)
  left_inv p := by
    ext i
    · simp only [Fin.is_lt, ↓reduceDIte]
    · have hlt : ¬ (r + i.val < r) := by omega
      simp only [hlt, ↓reduceDIte, Nat.add_sub_cancel_left]
  right_inv w := by
    ext k
    by_cases h : k.val < r
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  map_add' p q := by ext k; dsimp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> rfl
  map_smul' t p := by
    ext k; dsimp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> rfl

/-- Canonical `B`-algebra isomorphism `B ⊗[R] AdjoinRoot E ≃ₐ[B] AdjoinRoot (E.map (algebraMap R B))`. -/
def baseChangeAdjoinRootEquiv {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (E : Polynomial R) :
    (B ⊗[R] AdjoinRoot E) ≃ₐ[B] AdjoinRoot (E.map (algebraMap R B)) :=
  (AdjoinRoot.tensorAlgEquiv E _ rfl).trans
    (AdjoinRoot.mapAlgEquiv (Algebra.TensorProduct.rid R B B) _ _ (by
      rw [Polynomial.map_map]
      convert Associated.refl (E.map (algebraMap R B))
      ext r; simp [Algebra.smul_def]))

/-- The base-changed `π`-action endomorphism on `B ⊗[R] (AdjoinRoot E × Dual R (AdjoinRoot E))`. -/
def adjoinRootAction {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] (E : Polynomial R) :
    Module.End B (B ⊗[R] (AdjoinRoot E × Module.Dual R (AdjoinRoot E))) :=
  (algActionEnd R (AdjoinRoot E) (AdjoinRoot.root E)).baseChange B

private theorem baseChangeAdjoinRootEquiv_tmul_root_pow {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] (E : Polynomial R) (k : ℕ) :
    baseChangeAdjoinRootEquiv E ((1 : B) ⊗ₜ[R] (AdjoinRoot.root E ^ k)) = AdjoinRoot.root (E.map (algebraMap R B)) ^ k := by
  have h1 : baseChangeAdjoinRootEquiv E ((1 : B) ⊗ₜ[R] AdjoinRoot.root E) = AdjoinRoot.root (E.map (algebraMap R B)) := by
    rw [baseChangeAdjoinRootEquiv, AlgEquiv.trans_apply, AdjoinRoot.tensorAlgEquiv_root, AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]
  rw [← one_pow k, ← Algebra.TensorProduct.tmul_pow, map_pow, h1]

/-- Under `baseChangeAdjoinRootEquiv`, the base-changed dualizing functional extracts the
`(e - 1)`-th coefficient of `p %ₘ E.map (algebraMap R B)`. -/
theorem dualizingForm_baseChange_eq {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {E : Polynomial R} {e : ℕ} (hE : E.Monic) (hdeg : E.natDegree = e) (p : Polynomial B) :
    (dualizingForm hE hdeg).baseChange B
        ((baseChangeAdjoinRootEquiv E).symm (AdjoinRoot.mk (E.map (algebraMap R B)) p)) =
      if 0 < e then (p %ₘ E.map (algebraMap R B)).coeff (e - 1) else 0 := by
  by_cases he : 0 < e
  · rcases subsingleton_or_nontrivial B with _ | _; · exact Subsingleton.elim _ _
    let E_B := E.map (algebraMap R B); have hE_B : E_B.Monic := hE.map (algebraMap R B)
    have hmod : AdjoinRoot.mk E_B p = AdjoinRoot.mk E_B (p %ₘ E_B) := by
      conv_lhs => rw [← Polynomial.modByMonic_add_div p E_B]
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
    have hdeg_lt : (p %ₘ E_B).natDegree < e := by
      by_cases hpz : p %ₘ E_B = 0; · simp [hpz, he]
      · have hd := Polynomial.degree_modByMonic_lt p hE_B
        rw [Polynomial.degree_eq_natDegree hpz, Polynomial.degree_eq_natDegree hE_B.ne_zero, hE.natDegree_map, hdeg, Nat.cast_lt] at hd; exact hd
    have hmk_sum : AdjoinRoot.mk E_B (p %ₘ E_B) = ∑ k ∈ Finset.range e, (p %ₘ E_B).coeff k • (AdjoinRoot.root E_B ^ k) := by
      conv_lhs => rw [Polynomial.as_sum_range' (p %ₘ E_B) e hdeg_lt]
      rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]; rfl
    have hterm : ∀ k ∈ Finset.range e, (dualizingForm hE hdeg).baseChange B ((baseChangeAdjoinRootEquiv E).symm ((p %ₘ E_B).coeff k • AdjoinRoot.root E_B ^ k)) =
        if k = e - 1 then (p %ₘ E_B).coeff k else 0 := fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      have hsymm : (baseChangeAdjoinRootEquiv E).symm (AdjoinRoot.root E_B ^ k) = (1 : B) ⊗ₜ[R] (AdjoinRoot.root E ^ k) :=
        (AlgEquiv.symm_apply_eq _).mpr (baseChangeAdjoinRootEquiv_tmul_root_pow E k).symm
      have hb : adjoinRootBasis hE hdeg ⟨k, hk'⟩ = AdjoinRoot.root E ^ k := by
        rw [adjoinRootBasis, Module.Basis.coe_reindex, Function.comp_apply, (AdjoinRoot.powerBasis' hE).basis_eq_pow, AdjoinRoot.powerBasis'_gen]; rfl
      rw [map_smul, hsymm, map_smul, smul_eq_mul, Module.Dual.baseChange_apply_tmul, ← hb, dualizingForm]
      simp only [he, ↓reduceDIte, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hke : k = e - 1 <;> [simp [hke]; simp [hke, show (⟨k, hk'⟩ : Fin e) ≠ ⟨e - 1, by omega⟩ from fun hc ↦ hke (congrArg Fin.val hc)]]
    change (dualizingForm hE hdeg).baseChange B ((baseChangeAdjoinRootEquiv E).symm (AdjoinRoot.mk E_B p)) = _
    rw [hmod, hmk_sum, map_sum, map_sum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [he, Finset.mem_range.mpr (by omega : e - 1 < e), E_B]
  · simp [dualizingForm, he]

private theorem shiftOp_pow_chartGen₁_of_lt {B : Type u} [CommRing B] {r s : ℕ}
    (a : Fin r → B) (c : Fin s → B) (b : Fin s → B) (d : Fin r → B) {k : ℕ} (hk : k < r) :
    ((shiftOp a c b d) ^ k) (chartGen₁ b) = ((Pi.single ⟨k, hk⟩ 1 : Fin r → B), 0) := by
  induction k with
  | zero => simp [chartGen₁, hk]
  | succ k ih =>
    have hk' := Nat.lt_of_succ_lt hk
    have hne : (Pi.single ⟨k, hk'⟩ (1 : B) : Fin r → B) ⟨r - 1, by omega⟩ = 0 := by simp [Pi.single_apply, Fin.ext_iff]; omega
    rw [pow_succ', mul_apply_eq_comp, ih hk']; ext i
    · have := i.isLt; simp only [shiftOp, LinearMap.coe_mk, AddHom.coe_mk, Nat.zero_lt_of_lt hk, ↓reduceDIte, hne, mul_zero, Pi.zero_apply, add_zero]
      by_cases hi : 0 < i.val <;> [simp [hi, Pi.single_apply, Fin.ext_iff]; simp [hi, Pi.single_apply, Fin.ext_iff]] <;> first | omega | (split_ifs <;> first | rfl | omega)
    · simp [shiftOp, Nat.zero_lt_of_lt hk, hne]

private theorem shiftOp_pow_r_chartGen₁ {B : Type u} [CommRing B] {r s : ℕ}
    (a : Fin r → B) (c : Fin s → B) (b : Fin s → B) (d : Fin r → B) :
    ((shiftOp a c b d) ^ r) (chartGen₁ b) = (a, b) := by
  by_cases hr : 0 < r
  · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [pow_succ', mul_apply_eq_comp, shiftOp_pow_chartGen₁_of_lt a c b d (Nat.lt_succ_self r')]; ext i
    · have hi := i.isLt; simp only [shiftOp, LinearMap.coe_mk, AddHom.coe_mk, Nat.zero_lt_succ, ↓reduceDIte, Nat.succ_sub_one, Pi.single_eq_same, mul_one, Pi.zero_apply, mul_zero]
      by_cases h0 : 0 < i.val
      · have hne : (Pi.single ⟨r', Nat.lt_succ_self r'⟩ (1 : B) : Fin (r' + 1) → B) ⟨i.val - 1, by omega⟩ = 0 := by simp [Pi.single_apply, Fin.ext_iff]; omega
        simp [h0, hne]
      · simp [h0]
    · simp [shiftOp]
  · obtain rfl : r = 0 := by omega
    ext i <;> [exact Fin.elim0 i; simp [chartGen₁]]

private theorem shiftOp_pow_chartGen₂_of_lt {B : Type u} [CommRing B] {r s : ℕ}
    (a : Fin r → B) (c : Fin s → B) (b : Fin s → B) (d : Fin r → B) {k : ℕ} (hk : k < s) :
    ((shiftOp a c b d) ^ k) (chartGen₂ d) = (0, (Pi.single ⟨k, hk⟩ 1 : Fin s → B)) := by
  induction k with
  | zero => simp [chartGen₂, hk]
  | succ k ih =>
    have hk' := Nat.lt_of_succ_lt hk
    have hne : (Pi.single ⟨k, hk'⟩ (1 : B) : Fin s → B) ⟨s - 1, by omega⟩ = 0 := by simp [Pi.single_apply, Fin.ext_iff]; omega
    rw [pow_succ', mul_apply_eq_comp, ih hk']; ext j
    · simp [shiftOp, Nat.zero_lt_of_lt hk, hne]
    · have := j.isLt; simp only [shiftOp, LinearMap.coe_mk, AddHom.coe_mk, Nat.zero_lt_of_lt hk, ↓reduceDIte, hne, mul_zero, Pi.zero_apply, add_zero]
      by_cases hj : 0 < j.val <;> [simp [hj, Pi.single_apply, Fin.ext_iff]; simp [hj, Pi.single_apply, Fin.ext_iff]] <;> first | omega | (split_ifs <;> first | rfl | omega)

private theorem shiftOp_pow_s_chartGen₂ {B : Type u} [CommRing B] {r s : ℕ}
    (a : Fin r → B) (c : Fin s → B) (b : Fin s → B) (d : Fin r → B) :
    ((shiftOp a c b d) ^ s) (chartGen₂ d) = (d, c) := by
  by_cases hs : 0 < s
  · obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    rw [pow_succ', mul_apply_eq_comp, shiftOp_pow_chartGen₂_of_lt a c b d (Nat.lt_succ_self s')]; ext j
    · simp [shiftOp]
    · have hj := j.isLt; simp only [shiftOp, LinearMap.coe_mk, AddHom.coe_mk, Nat.zero_lt_succ, ↓reduceDIte, Nat.succ_sub_one, Pi.single_eq_same, mul_one, Pi.zero_apply, mul_zero]
      by_cases h0 : 0 < j.val
      · have hne : (Pi.single ⟨s', Nat.lt_succ_self s'⟩ (1 : B) : Fin (s' + 1) → B) ⟨j.val - 1, by omega⟩ = 0 := by simp [Pi.single_apply, Fin.ext_iff]; omega
        simp [h0, hne]
      · simp [h0]
  · obtain rfl : s = 0 := by omega
    ext j <;> [simp [chartGen₂]; exact Fin.elim0 j]

private theorem aeval_sum_chartGen₁ {B : Type u} [CommRing B] {r s : ℕ} (a : Fin r → B) (c : Fin s → B) (b : Fin s → B) (d : Fin r → B) (v : Fin r → B) :
    Polynomial.aeval (shiftOp a c b d) (∑ i : Fin r, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)) (chartGen₁ b) = (v, 0) := by
  simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, LinearMap.sum_apply, mul_apply_eq_comp, Module.algebraMap_end_apply]
  ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, shiftOp_pow_chartGen₁_of_lt a c b d, Pi.single_apply]

private theorem aeval_sum_chartGen₂ {B : Type u} [CommRing B] {r s : ℕ} (a : Fin r → B) (c : Fin s → B) (b : Fin s → B) (d : Fin r → B) (w : Fin s → B) :
    Polynomial.aeval (shiftOp a c b d) (∑ j : Fin s, Polynomial.C (w j) * Polynomial.X ^ (j : ℕ)) (chartGen₂ d) = (0, w) := by
  simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, LinearMap.sum_apply, mul_apply_eq_comp, Module.algebraMap_end_apply]
  ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, shiftOp_pow_chartGen₂_of_lt a c b d, Pi.single_apply]

private theorem poly_reduce_step {B : Type u} [CommRing B] [Nontrivial B]
    {P Q : Polynomial B} {r s m : ℕ} (hP : P.Monic) (hPd : P.natDegree = r) (hQ : Q.degree < s)
    (hrs : r + s ≤ m) (f g : Polynomial B) (hf : f.degree + (s : WithBot ℕ) ≤ m) (hg : g.degree + (r : WithBot ℕ) ≤ m) :
    ∃ c : Polynomial B, (f - c * P).degree + (s : WithBot ℕ) < m ∧
      (g + c * Q).degree + (r : WithBot ℕ) ≤ m ∧ (g.degree + (r : WithBot ℕ) < m → (g + c * Q).degree + (r : WithBot ℕ) < m) := by
  by_cases hrf : f.degree < r
  · exact ⟨0, by rw [zero_mul, sub_zero]; exact lt_of_lt_of_le (WithBot.add_lt_add_right WithBot.coe_ne_bot hrf) (by exact_mod_cast hrs), by simpa using hg, fun h ↦ by simpa using h⟩
  · have hf0 : f ≠ 0 := fun h ↦ hrf (by simp [h])
    have hrd : r ≤ f.natDegree := by rw [Polynomial.degree_eq_natDegree hf0] at hrf; exact Nat.le_of_not_lt (mt Nat.cast_lt.mpr hrf)
    have hdsm : f.natDegree + s ≤ m := by rw [Polynomial.degree_eq_natDegree hf0] at hf; exact_mod_cast hf
    let c := Polynomial.C f.leadingCoeff * Polynomial.X ^ (f.natDegree - r)
    have hc_deg : c.degree = (f.natDegree - r : ℕ) := Polynomial.degree_C_mul_X_pow (f.natDegree - r) (Polynomial.leadingCoeff_ne_zero.mpr hf0)
    have hlc_nz : c.leadingCoeff * P.leadingCoeff ≠ 0 := by rw [Polynomial.leadingCoeff_C_mul_X_pow, hP.leadingCoeff, mul_one]; exact Polynomial.leadingCoeff_ne_zero.mpr hf0
    have hcp_deg : (c * P).degree = f.degree := by rw [Polynomial.degree_mul' hlc_nz, hc_deg, Polynomial.degree_eq_natDegree hP.ne_zero, hPd, Polynomial.degree_eq_natDegree hf0]; exact_mod_cast Nat.sub_add_cancel hrd
    have hf₁ : (f - c * P).degree + (s : WithBot ℕ) < m := lt_of_lt_of_le (WithBot.add_lt_add_right WithBot.coe_ne_bot (by simpa [Polynomial.degree_eq_natDegree hf0] using Polynomial.degree_sub_lt_left hcp_deg.symm hf0 (by rw [Polynomial.leadingCoeff_mul_monic hP, Polynomial.leadingCoeff_C_mul_X_pow]))) (by exact_mod_cast hdsm)
    have hcq_lt : (c * Q).degree + (r : WithBot ℕ) < m := by
      by_cases hQ0 : Q = 0; · rw [hQ0, mul_zero, Polynomial.degree_zero, WithBot.bot_add]; exact WithBot.bot_lt_coe m
      · have h1 : (c * Q).degree < ((f.natDegree - r : ℕ) : WithBot ℕ) + s := (Polynomial.degree_mul_le c Q).trans_lt (by rw [hc_deg]; exact WithBot.add_lt_add_left WithBot.coe_ne_bot hQ)
        exact (WithBot.add_lt_add_right WithBot.coe_ne_bot h1).trans_le (show ((f.natDegree - r : ℕ) : WithBot ℕ) + s + r ≤ m from by exact_mod_cast (by omega : f.natDegree - r + s + r ≤ m))
    refine ⟨c, hf₁, ?_, fun hglt ↦ ?_⟩ <;> rcases le_total g.degree (c * Q).degree with h | h
    · exact (add_le_add ((Polynomial.degree_add_le _ _).trans (max_eq_right h).le) le_rfl).trans hcq_lt.le
    · exact (add_le_add ((Polynomial.degree_add_le _ _).trans (max_eq_left h).le) le_rfl).trans hg
    · exact (add_le_add ((Polynomial.degree_add_le _ _).trans (max_eq_right h).le) le_rfl).trans_lt hcq_lt
    · exact (add_le_add ((Polynomial.degree_add_le _ _).trans (max_eq_left h).le) le_rfl).trans_lt hglt

private theorem adjoinRoot_pair_decomp {B : Type u} [CommRing B] [Nontrivial B]
    (E_B P₁ P₂ Q₁ Q₂ : Polynomial B) (r s : ℕ) (hP₁ : P₁.Monic) (hP₁d : P₁.natDegree = r)
    (hP₂ : P₂.Monic) (hP₂d : P₂.natDegree = s) (hQ₁ : Q₁.degree < s) (hQ₂ : Q₂.degree < r) :
    ∀ (n : ℕ) (f g : Polynomial B), f.degree + (s : WithBot ℕ) < n → g.degree + (r : WithBot ℕ) < n →
      ∃ (p q : AdjoinRoot E_B) (f₀ g₀ : Polynomial B), f₀.degree < r ∧ g₀.degree < s ∧
        (AdjoinRoot.mk E_B f, AdjoinRoot.mk E_B g) = p • (AdjoinRoot.mk E_B P₁, -AdjoinRoot.mk E_B Q₁) +
          q • (-AdjoinRoot.mk E_B Q₂, AdjoinRoot.mk E_B P₂) + (AdjoinRoot.mk E_B f₀, AdjoinRoot.mk E_B g₀) := by
  intro n; induction n with
  | zero =>
    intro f g hf hg
    have hz : ∀ {a : Polynomial B} {v : ℕ}, a.degree + (v : WithBot ℕ) < (0 : ℕ) → a = 0 := fun ha ↦ by_contra fun h ↦ absurd (Polynomial.degree_eq_natDegree h ▸ ha) (not_lt.mpr (by exact_mod_cast Nat.zero_le _))
    exact ⟨0, 0, 0, 0, by simp, by simp, by simp [hz hf, hz hg]⟩
  | succ m ih =>
    intro f g hf hg
    have hlt : ∀ {a : Polynomial B} {u v k : ℕ}, k ≤ u + v → a.degree + (v : WithBot ℕ) < (k : ℕ) → a.degree < u := fun {a u v k} hk ha ↦ by
      by_cases ha0 : a = 0; · simp [ha0]
      · rw [Polynomial.degree_eq_natDegree ha0] at ha ⊢; norm_cast at ha ⊢; omega
    by_cases hm : m + 1 ≤ r + s
    · exact ⟨0, 0, f, g, hlt hm hf, hlt (by omega) hg, by simp⟩
    · have hle : ∀ {a : Polynomial B} {v : ℕ}, a.degree + (v : WithBot ℕ) < ((m + 1 : ℕ) : WithBot ℕ) → a.degree + (v : WithBot ℕ) ≤ m := fun {a v} ha ↦ by
        by_cases ha0 : a = 0; · simp [ha0]
        · rw [Polynomial.degree_eq_natDegree ha0] at ha ⊢; norm_cast at ha ⊢; omega
      obtain ⟨c₁, hf₁, hg₁, _⟩ := poly_reduce_step hP₁ hP₁d hQ₁ (by omega) f g (hle hf) (hle hg)
      obtain ⟨c₂, hg₂, _, hf₂⟩ := poly_reduce_step hP₂ hP₂d hQ₂ (by omega) (g + c₁ * Q₁) (f - c₁ * P₁) hg₁ hf₁.le
      obtain ⟨p', q', f₀, g₀, hf₀, hg₀, heq⟩ := ih _ _ (hf₂ hf₁) hg₂
      refine ⟨AdjoinRoot.mk E_B c₁ + p', AdjoinRoot.mk E_B c₂ + q', f₀, g₀, hf₀, hg₀, ?_⟩
      rw [Prod.ext_iff] at heq ⊢; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, add_smul] at heq ⊢
      constructor
      · have h1 := congrArg (fun z ↦ AdjoinRoot.mk E_B (c₁ * P₁ - c₂ * Q₂) + z) heq.1; rw [← map_add, show c₁ * P₁ - c₂ * Q₂ + (f - c₁ * P₁ + c₂ * Q₂) = f by ring] at h1; rw [h1]; simp only [map_sub, map_mul]; ring
      · have h2 := congrArg (fun z ↦ AdjoinRoot.mk E_B (c₂ * P₂ - c₁ * Q₁) + z) heq.2; rw [← map_add, show c₂ * P₂ - c₁ * Q₁ + (g + c₁ * Q₁ - c₂ * P₂) = g by ring] at h2; rw [h2]; simp only [map_sub, map_mul]; ring

private theorem poly_eq_sum_of_degree_lt {B : Type u} [CommRing B] {p : Polynomial B} {m : ℕ} (hp : p.degree < m) :
    p = ∑ i : Fin m, Polynomial.C (p.coeff i.val) * Polynomial.X ^ i.val := by
  by_cases hm : m = 0; · subst hm; simp_all
  · have hnd : p.natDegree < m := by by_cases hp0 : p = 0 <;> [simp [hp0, Nat.pos_of_ne_zero hm]; exact Nat.cast_lt.mp (Polynomial.degree_eq_natDegree hp0 ▸ hp)]
    conv_lhs => rw [Polynomial.as_sum_range' p m hnd]
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ ↦ (Polynomial.C_mul_X_pow_eq_monomial).symm

private theorem poly_monic_natDegree {B : Type u} [CommRing B] [Nontrivial B] {n : ℕ} (v : Fin n → B) :
    (Polynomial.X ^ n - ∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)).Monic ∧
    (Polynomial.X ^ n - ∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)).natDegree = n := by
  have hlt := Polynomial.degree_sum_fin_lt v; have hm := Polynomial.monic_X_pow_sub hlt
  have hd : (Polynomial.X ^ n - ∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)).degree = (n : WithBot ℕ) := by rw [Polynomial.degree_sub_eq_left_of_degree_lt (by simpa using hlt), Polynomial.degree_X_pow]
  rw [Polynomial.degree_eq_natDegree hm.ne_zero] at hd; exact ⟨hm, by exact_mod_cast hd⟩

/-- Every `(a, c, b, d)` over `B` satisfying `P₁ P₂ - Q₁ Q₂ = E.map (algebraMap R B)` produces a
`DPPoint` in the `(r, s)`-chart whose `chartEquiv` linear map recovers `(a, c, b, d)`. -/
theorem exists_chartPointOfPoly {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {E : Polynomial R} {r s : ℕ} (hE : E.Monic) (hdeg : E.natDegree = r + s)
    (a : Fin r → B) (c : Fin s → B) (b : Fin s → B) (d : Fin r → B)
    (hpoly :
      (Polynomial.X ^ r - ∑ i : Fin r, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)) *
        (Polynomial.X ^ s - ∑ j : Fin s, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) -
      (∑ j : Fin s, Polynomial.C (b j) * Polynomial.X ^ (j : ℕ)) *
        (∑ i : Fin r, Polynomial.C (d i) * Polynomial.X ^ (i : ℕ)) =
      E.map (algebraMap R B)) :
    ∃ N : Module.Grassmannian.chart B
        (fun i ↦ (1 : B) ⊗ₜ[R] dpChartVec hE hdeg r s rfl i),
      dpPointIdeal N.val = ⊥ ∧
      (∀ i : Fin r,
        (Module.Grassmannian.chartEquiv B _ N).val
          ((1 : B) ⊗ₜ[R] (AdjoinRoot.root E ^ r, 0)) ⟨i.val, by omega⟩ = a i) ∧
      (∀ j : Fin s,
        (Module.Grassmannian.chartEquiv B _ N).val
          ((1 : B) ⊗ₜ[R] (AdjoinRoot.root E ^ r, 0)) ⟨r + j.val, by omega⟩ = b j) ∧
      (∀ i : Fin r,
        (Module.Grassmannian.chartEquiv B _ N).val
          ((1 : B) ⊗ₜ[R] (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ s)))
          ⟨i.val, by omega⟩ = d i) ∧
      (∀ j : Fin s,
        (Module.Grassmannian.chartEquiv B _ N).val
          ((1 : B) ⊗ₜ[R] (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ s)))
          ⟨r + j.val, by omega⟩ = c j) := by
  let T := shiftOp a c b d; let E_B := E.map (algebraMap R B)
  let P₁ := Polynomial.X ^ r - ∑ i : Fin r, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ); let P₂ := Polynomial.X ^ s - ∑ j : Fin s, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
  let Q₁ := ∑ j : Fin s, Polynomial.C (b j) * Polynomial.X ^ (j : ℕ); let Q₂ := ∑ i : Fin r, Polynomial.C (d i) * Polynomial.X ^ (i : ℕ)
  have hP₁_gen : Polynomial.aeval T P₁ (chartGen₁ b) = (0, b) := by dsimp [P₁, T]; rw [map_sub, map_pow, Polynomial.aeval_X, LinearMap.sub_apply, shiftOp_pow_r_chartGen₁, aeval_sum_chartGen₁]; ext <;> simp
  have hQ₁_gen : Polynomial.aeval T Q₁ (chartGen₂ d) = (0, b) := aeval_sum_chartGen₂ a c b d b
  have hP₂_gen : Polynomial.aeval T P₂ (chartGen₂ d) = (d, 0) := by dsimp [P₂, T]; rw [map_sub, map_pow, Polynomial.aeval_X, LinearMap.sub_apply, shiftOp_pow_s_chartGen₂, aeval_sum_chartGen₂]; ext <;> simp
  have hQ₂_gen : Polynomial.aeval T Q₂ (chartGen₁ b) = (d, 0) := aeval_sum_chartGen₁ a c b d d
  have hcomm (p q : Polynomial B) (v) : Polynomial.aeval T p (Polynomial.aeval T q v) = Polynomial.aeval T q (Polynomial.aeval T p v) := by rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm]
  have hE_gen₁ : Polynomial.aeval T E_B (chartGen₁ b) = 0 := by rw [show E_B = P₁ * P₂ - Q₁ * Q₂ from hpoly.symm, map_sub, map_mul, map_mul, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hcomm P₁ P₂, hP₁_gen, ← hQ₁_gen, hQ₂_gen, ← hP₂_gen, hcomm P₂ Q₁, sub_self]
  have hE_gen₂ : Polynomial.aeval T E_B (chartGen₂ d) = 0 := by rw [show E_B = P₁ * P₂ - Q₁ * Q₂ from hpoly.symm, map_sub, map_mul, map_mul, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hP₂_gen, ← hQ₂_gen, hcomm Q₁ Q₂, hQ₁_gen, ← hP₁_gen, hcomm P₁ Q₂, sub_self]
  let mkL (v : (Fin r → B) × (Fin s → B)) (hv : Polynomial.aeval T E_B v = 0) :=
    (Submodule.liftQ ((Ideal.span {E_B}).restrictScalars B) ({ toFun p := Polynomial.aeval T p v, map_add' := by simp, map_smul' := by simp } : Polynomial B →ₗ[B] ((Fin r → B) × (Fin s → B)))
      fun p hp ↦ by obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp; change Polynomial.aeval T (E_B * q) v = 0; rw [mul_comm, map_mul, mul_apply_eq_comp, hv, map_zero]).comp
      (Submodule.Quotient.restrictScalarsEquiv B (Ideal.span {E_B})).symm.toLinearMap
  let L : (AdjoinRoot E_B × AdjoinRoot E_B) →ₗ[B] ((Fin r → B) × (Fin s → B)) := (mkL (chartGen₁ b) hE_gen₁).coprod (mkL (chartGen₂ d) hE_gen₂)
  have hL_mk (p q : Polynomial B) : L (AdjoinRoot.mk E_B p, AdjoinRoot.mk E_B q) = Polynomial.aeval T p (chartGen₁ b) + Polynomial.aeval T q (chartGen₂ d) := rfl
  let e_adj := (baseChangeAdjoinRootEquiv (B := B) E).toLinearEquiv; let e_prod := prodDualBaseChangeEquiv (B := B) hE hdeg; let e₂ := e_adj.prodCongr e_adj
  let ψ : (B ⊗[R] (AdjoinRoot E × Module.Dual R (AdjoinRoot E))) →ₗ[B] (Fin (r + s) → B) := (prodFinEquiv B r s).toLinearMap ∘ₗ L ∘ₗ (e_prod.trans e₂).toLinearMap
  have hψ_fst (k : ℕ) : ψ ((1 : B) ⊗ₜ[R] (AdjoinRoot.root E ^ k, 0)) = prodFinEquiv B r s ((T ^ k) (chartGen₁ b)) := by
    have h : e₂ (e_prod ((1 : B) ⊗ₜ[R] (AdjoinRoot.root E ^ k, 0))) = (AdjoinRoot.root E_B ^ k, 0) := by simp [e₂, e_prod, e_adj, prodDualBaseChangeEquiv, baseChangeAdjoinRootEquiv_tmul_root_pow, E_B]
    dsimp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]; rw [h, ← AdjoinRoot.mk_X, ← map_pow, ← map_zero (AdjoinRoot.mk E_B), hL_mk, map_pow, Polynomial.aeval_X, map_zero, LinearMap.zero_apply, add_zero]
  have hψ_snd (k : ℕ) : ψ ((1 : B) ⊗ₜ[R] (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ k))) = prodFinEquiv B r s ((T ^ k) (chartGen₂ d)) := by
    have hdual : (dualEquiv hE hdeg).symm (dualizingFormB hE hdeg (AdjoinRoot.root E ^ k)) = AdjoinRoot.root E ^ k := (dualEquiv hE hdeg).symm_apply_apply _
    have h : e₂ (e_prod ((1 : B) ⊗ₜ[R] (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ k)))) = (0, AdjoinRoot.root E_B ^ k) := by simp [e₂, e_prod, e_adj, prodDualBaseChangeEquiv, hdual, baseChangeAdjoinRootEquiv_tmul_root_pow, E_B]
    dsimp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]; rw [h, ← AdjoinRoot.mk_X, ← map_pow, ← map_zero (AdjoinRoot.mk E_B), hL_mk, map_zero, LinearMap.zero_apply, zero_add, map_pow, Polynomial.aeval_X]
  have hψ_chart (k : Fin (r + s)) : ψ ((1 : B) ⊗ₜ[R] dpChartVec hE hdeg r s rfl k) = Pi.single k 1 := by
    dsimp only [dpChartVec]; split_ifs with hk
    · rw [hψ_fst, shiftOp_pow_chartGen₁_of_lt a c b d hk]; ext m; simp only [prodFinEquiv, LinearEquiv.coe_mk, Pi.single_apply]; split_ifs <;> simp_all [Fin.ext_iff]
    · rw [hψ_snd, shiftOp_pow_chartGen₂_of_lt a c b d (by omega)]; ext m; simp only [prodFinEquiv, LinearEquiv.coe_mk, Pi.single_apply]; split_ifs <;> simp_all [Fin.ext_iff]; omega
  let N := (Module.Grassmannian.chartEquiv B (fun i ↦ (1 : B) ⊗ₜ[R] dpChartVec hE hdeg r s rfl i)).symm ⟨ψ, hψ_chart⟩
  have hN_val : (Module.Grassmannian.chartEquiv B _ N).val = ψ := by simp [N]
  refine ⟨N, ?_, fun i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rcases subsingleton_or_nontrivial B with _ | _; · exact Subsingleton.elim _ _
    rw [dpPointIdeal_eq_bot_iff_prod hE hdeg N.val]
    have hN_ker : N.val.toSubmodule = LinearMap.ker ψ := Module.Grassmannian.toSubmodule_chartEquiv_symm_apply _ ⟨ψ, hψ_chart⟩
    have hN'_mem : ∀ {u}, u ∈ N.val.toSubmodule.map e_prod.toLinearMap ↔ L (e₂ u) = 0 := fun {u} ↦ by
      simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, hN_ker, LinearMap.mem_ker]
      exact ⟨fun ⟨w, hw, hwu⟩ ↦ (prodFinEquiv B r s).injective (by dsimp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply] at hw; rw [map_zero, ← hwu]; exact hw),
        fun hu ↦ ⟨e_prod.symm u, by dsimp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]; simp [hu], e_prod.apply_symm_apply u⟩⟩
    have hL_mul : ∀ (p : Polynomial B) (w : AdjoinRoot E_B × AdjoinRoot E_B), L (AdjoinRoot.mk E_B p • w) = Polynomial.aeval T p (L w) := fun p ⟨w₁, w₂⟩ ↦ by
      induction w₁ using AdjoinRoot.induction_on with | ih p₁ => induction w₂ using AdjoinRoot.induction_on with | ih p₂ =>
      change L (AdjoinRoot.mk E_B (p * p₁), AdjoinRoot.mk E_B (p * p₂)) = Polynomial.aeval T p (L (AdjoinRoot.mk E_B p₁, AdjoinRoot.mk E_B p₂)); rw [hL_mk, hL_mk, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, map_add]
    let g₁ : AdjoinRoot E_B × AdjoinRoot E_B := (AdjoinRoot.mk E_B P₁, -AdjoinRoot.mk E_B Q₁); let g₂ : AdjoinRoot E_B × AdjoinRoot E_B := (-AdjoinRoot.mk E_B Q₂, AdjoinRoot.mk E_B P₂)
    have hg₁_ker : L g₁ = 0 := by dsimp only [g₁]; rw [← map_neg, hL_mk, map_neg, LinearMap.neg_apply, hP₁_gen, hQ₁_gen, add_neg_cancel]
    have hg₂_ker : L g₂ = 0 := by dsimp only [g₂]; rw [← map_neg, hL_mk, map_neg, LinearMap.neg_apply, hP₂_gen, hQ₂_gen, neg_add_cancel]
    have hker_span : ∀ {w : AdjoinRoot E_B × AdjoinRoot E_B}, L w = 0 → ∃ p q : AdjoinRoot E_B, w = p • g₁ + q • g₂ := by
      intro ⟨x, y⟩ hw; induction x using AdjoinRoot.induction_on with | ih f => induction y using AdjoinRoot.induction_on with | ih g =>
      have hlt_m (u : Polynomial B) (v : ℕ) (hu : u.natDegree + v ≤ max (f.natDegree + s) (g.natDegree + r)) : u.degree + (v : WithBot ℕ) < (max (f.natDegree + s) (g.natDegree + r) + 1 : ℕ) := by
        by_cases hu0 : u = 0; · simp [hu0]
        · rw [Polynomial.degree_eq_natDegree hu0]; norm_cast; omega
      obtain ⟨p, q, f₀, g₀, hf₀, hg₀, heq⟩ := adjoinRoot_pair_decomp E_B P₁ P₂ Q₁ Q₂ r s (poly_monic_natDegree a).1 (poly_monic_natDegree a).2 (poly_monic_natDegree c).1 (poly_monic_natDegree c).2 (Polynomial.degree_sum_fin_lt b) (Polynomial.degree_sum_fin_lt d) _ f g (hlt_m f s (le_max_left _ _)) (hlt_m g r (le_max_right _ _))
      have hfg₀_ker : L (AdjoinRoot.mk E_B f₀, AdjoinRoot.mk E_B g₀) = 0 := by
        have hp : L (p • g₁) = 0 := by induction p using AdjoinRoot.induction_on; rw [hL_mul, hg₁_ker, map_zero]
        have hq : L (q • g₂) = 0 := by induction q using AdjoinRoot.induction_on; rw [hL_mul, hg₂_ker, map_zero]
        have := congrArg L heq; rw [hw, map_add, map_add, hp, hq, zero_add, zero_add] at this; exact this.symm
      rw [hL_mk, poly_eq_sum_of_degree_lt hf₀, poly_eq_sum_of_degree_lt hg₀, aeval_sum_chartGen₁, aeval_sum_chartGen₂, Prod.mk_add_mk, add_zero, zero_add] at hfg₀_ker
      have hf₀z : f₀ = 0 := by rw [poly_eq_sum_of_degree_lt hf₀]; exact Finset.sum_eq_zero fun i _ ↦ by have := congrFun (congrArg Prod.fst hfg₀_ker) i; dsimp at this; simp [this]
      have hg₀z : g₀ = 0 := by rw [poly_eq_sum_of_degree_lt hg₀]; exact Finset.sum_eq_zero fun j _ ↦ by have := congrFun (congrArg Prod.snd hfg₀_ker) j; dsimp at this; simp [this]
      exact ⟨p, q, by simpa [g₁, g₂, hf₀z, hg₀z] using heq⟩
    refine ⟨fun u hu v hv ↦ ?_, fun u hu ↦ ?_⟩
    · obtain ⟨p₁, q₁, hwu⟩ := hker_span (hN'_mem.mp hu); obtain ⟨p₂, q₂, hwv⟩ := hker_span (hN'_mem.mp hv)
      have hpair : g₁.1 * g₂.2 - g₂.1 * g₁.2 = 0 := by simp only [g₁, g₂, neg_mul, mul_neg, ← map_mul, ← map_neg]; rw [neg_neg, mul_comm Q₂ Q₁, ← map_sub, hpoly, AdjoinRoot.mk_self]
      have he₂_zero : (e₂ u).1 * (e₂ v).2 - (e₂ v).1 * (e₂ u).2 = 0 := by rw [hwu, hwv]; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linear_combination (p₁ * q₂ - p₂ * q₁) * hpair
      have huv : u.1 * v.2 - v.1 * u.2 = 0 := (baseChangeAdjoinRootEquiv (B := B) E).injective (by simpa [e₂, e_adj] using he₂_zero); rw [huv, map_zero]
    · rw [hN'_mem]
      have hroot : baseChangeAdjoinRootEquiv E ((1 : B) ⊗ₜ[R] AdjoinRoot.root E) = AdjoinRoot.root E_B := by simpa using baseChangeAdjoinRootEquiv_tmul_root_pow E 1
      have he₂_mul : e₂ ((1 : B) ⊗ₜ[R] AdjoinRoot.root E * u.1, (1 : B) ⊗ₜ[R] AdjoinRoot.root E * u.2) = AdjoinRoot.root E_B • e₂ u := by simp only [e₂, LinearEquiv.prodCongr_apply, e_adj, AlgEquiv.toLinearEquiv_apply, map_mul, hroot, Prod.smul_mk, smul_eq_mul]
      rw [he₂_mul, ← AdjoinRoot.mk_X, hL_mul, hN'_mem.mp hu, map_zero]
  · rw [hN_val, hψ_fst, shiftOp_pow_r_chartGen₁]; simp [prodFinEquiv]
  · rw [hN_val, hψ_fst, shiftOp_pow_r_chartGen₁]; simp [prodFinEquiv, show ¬ (r + j.val < r) by omega]
  · rw [hN_val, hψ_snd, shiftOp_pow_s_chartGen₂]; simp [prodFinEquiv]
  · rw [hN_val, hψ_snd, shiftOp_pow_s_chartGen₂]; simp [prodFinEquiv, show ¬ (r + j.val < r) by omega]

end Lib.HilbertModularForms.Geometry.DelignePappas