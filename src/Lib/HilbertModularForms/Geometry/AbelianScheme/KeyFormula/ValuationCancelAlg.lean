module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.AltTensorSplit
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ValuationCancelAux
import Mathlib.Tactic.Lemma

/-!
# Algebraic Cancellation and Degree-Splitting Lemmas for Valuation Cancellation (Link 6)

1. `detLineOneEquiv`: canonical isomorphism `detLine K M ≃ₗ[K] M` when `finrank K M = 1`,
   sending `detBasisVec b` to `b 0`.
2. `evenTensorSplitAtEven` / `oddTensorSplitAtEven` / `evenTensorSplitAtOdd` /
   `oddTensorSplitAtOdd`: splits `evenTensor`/`oddTensor` at degree `g < N` when degrees `> g`
   are trivial (`≃ₗ[K] K`).
3. `combineDetIsosEven` / `combineDetIsosOdd`: combines the determinant isomorphisms of two
   complexes (after taking `d`-th tensor powers) and cancels the shared 1-dimensional cohomology
   factor `OdH ⊗ EvH`, tracking the scalar ratio `c₁ * c₂⁻¹`.
4. `basis_fin1_unit_ratio`: any two `Fin 1`-bases over a commutative ring differ by a unit.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-! ### 1. Rank-1 Determinant Line Identification and Nonvanishing of Tensor Vectors -/

section RankOne

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]

/-- Canonical `K`-linear equivalence `⋀[K]^1 M ≃ₗ[K] M`. -/
def exteriorPowerOneEquiv : (⋀[K]^1 M) ≃ₗ[K] M := by
  let alt : AlternatingMap K M M (Fin 1) :=
    { toFun := fun v ↦ v 0
      map_update_add' := fun _ i x y ↦ by fin_cases i; simp
      map_update_smul' := fun _ i c x ↦ by fin_cases i; simp
      map_eq_zero_of_eq' := fun _ {i j} _ hij ↦ absurd (Subsingleton.elim i j) hij }
  let toF : (⋀[K]^1 M) →ₗ[K] M := exteriorPower.alternatingMapLinearEquiv alt
  let invF : M →ₗ[K] (⋀[K]^1 M) :=
    { toFun := fun m ↦ exteriorPower.ιMulti K 1 (fun _ ↦ m)
      map_add' := fun x y ↦ by
        have h : (fun _ : Fin 1 ↦ x + y) = Function.update (fun _ : Fin 1 ↦ x) 0 (x + y) := by
          ext i; fin_cases i; simp
        have hx : Function.update (fun _ : Fin 1 ↦ x) 0 x = fun _ : Fin 1 ↦ x := by
          ext i; fin_cases i; simp
        have hy : Function.update (fun _ : Fin 1 ↦ x) 0 y = fun _ : Fin 1 ↦ y := by
          ext i; fin_cases i; simp
        rw [h, (exteriorPower.ιMulti K 1).map_update_add, hx, hy]
      map_smul' := fun c x ↦ by
        have h : (fun _ : Fin 1 ↦ c • x) = Function.update (fun _ : Fin 1 ↦ x) 0 (c • x) := by
          ext i; fin_cases i; simp
        rw [h, (exteriorPower.ιMulti K 1).map_update_smul, RingHom.id_apply]
        congr 2; ext i; fin_cases i; simp }
  refine LinearEquiv.ofLinearMap toF invF ?_ ?_
  · ext m
    change exteriorPower.alternatingMapLinearEquiv alt (exteriorPower.ιMulti K 1 (fun _ ↦ m)) = m
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]; rfl
  · apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext; intro v
    change exteriorPower.ιMulti K 1 (fun _ ↦ exteriorPower.alternatingMapLinearEquiv alt
      (exteriorPower.ιMulti K 1 v)) = exteriorPower.ιMulti K 1 v
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    congr 1; ext i; fin_cases i; rfl

@[simp]
lemma exteriorPowerOneEquiv_ιMulti (v : Fin 1 → M) :
    exteriorPowerOneEquiv (K := K) (exteriorPower.ιMulti K 1 v) = v 0 :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v

/-- Canonical `K`-linear equivalence `detLine K M ≃ₗ[K] M` when `Module.finrank K M = 1`. -/
def detLineOneEquiv (h1 : Module.finrank K M = 1) : detLine K M ≃ₗ[K] M :=
  (exteriorPowerCongr K M h1).trans exteriorPowerOneEquiv

lemma detLineOneEquiv_detBasisVec (b : Module.Basis (Fin 1) K M)
    (h1 : Module.finrank K M = 1) :
    detLineOneEquiv h1 (detBasisVec b) = b 0 := by
  dsimp only [detLineOneEquiv, detBasisVec, LinearEquiv.trans_apply]
  have hcancel : exteriorPowerCongr K M h1
      (exteriorPowerCongr K M (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin])
        (exteriorPower.ιMulti K 1 b)) = exteriorPower.ιMulti K 1 b := by
    rw [exteriorPowerCongr_ιMulti, exteriorPowerCongr_ιMulti]; rfl
  rw [hcancel, exteriorPowerOneEquiv_ιMulti]

lemma basis_fin1_unit_ratio {V N : Type} [CommRing V] [AddCommGroup N] [Module V N]
    (b₁ b₂ : Module.Basis (Fin 1) V N) :
    ∃ u : Vˣ, b₁ 0 = (u : V) • b₂ 0 := by
  have h1 : b₁ 0 = b₂.repr (b₁ 0) 0 • b₂ 0 := by
    simpa [Fintype.sum_unique] using (b₂.sum_repr (b₁ 0)).symm
  have h2 : b₂ 0 = b₁.repr (b₂ 0) 0 • b₁ 0 := by
    simpa [Fintype.sum_unique] using (b₁.sum_repr (b₂ 0)).symm
  have hmul : b₂.repr (b₁ 0) 0 * b₁.repr (b₂ 0) 0 = 1 := by
    have hb : b₁ 0 = (b₂.repr (b₁ 0) 0 * b₁.repr (b₂ 0) 0) • b₁ 0 := by
      conv_lhs => rw [h1, h2, smul_smul]
    have hcoeff := congrArg (fun x ↦ b₁.repr x 0) hb
    simpa only [Module.Basis.repr_self, map_smul, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] using hcoeff.symm
  have hu : IsUnit (b₂.repr (b₁ 0) 0) :=
    isUnit_iff_exists_inv.mpr ⟨b₁.repr (b₂ 0) 0, hmul⟩
  exact ⟨hu.unit, h1⟩

private lemma exists_linear_eval_eq_one {X : Type} [AddCommGroup X] [Module K X]
    {x : X} (hx : x ≠ 0) : ∃ f : X →ₗ[K] K, f x = 1 := by
  let b := Module.Basis.ofVectorSpace K X
  have hne : b.repr x ≠ 0 := fun h0 ↦ hx (b.repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ : ∃ i, b.repr x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
  refine ⟨(b.repr x i)⁻¹ • b.coord i, ?_⟩
  simp [Module.Basis.coord_apply, inv_mul_cancel₀ hi]

lemma tmul_ne_zero_of_ne_zero {X Y : Type} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] {x : X} {y : Y} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ⊗ₜ[K] y ≠ 0 := by
  intro h
  obtain ⟨f, hf⟩ := exists_linear_eval_eq_one (K := K) hx
  obtain ⟨g, hg⟩ := exists_linear_eval_eq_one (K := K) hy
  let φ : X ⊗[K] Y →ₗ[K] K := (TensorProduct.rid K K).toLinearMap.comp (TensorProduct.map f g)
  have h0 := congrArg φ h
  simp only [φ, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.rid_tmul, smul_eq_mul, hf, hg, mul_one, map_zero] at h0
  exact one_ne_zero h0

lemma modTensorPowDiag_ne_zero {X : Type} [AddCommGroup X] [Module K X]
    {v : X} (hv : v ≠ 0) (d : ℕ) :
    modTensorPowDiag (K := K) d v ≠ 0 := by
  induction d with
  | zero => exact one_ne_zero (α := K)
  | succ n ih => exact tmul_ne_zero_of_ne_zero hv ih

lemma evenTensorVec_ne_zero {F : ℕ → Type} [∀ k, AddCommGroup (F k)] [∀ k, Module K (F k)]
    {v : ∀ k, F k} (hv : ∀ k, v k ≠ 0) (n : ℕ) :
    evenTensorVec K v n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero (α := K)
  | succ k ih =>
    by_cases hk : Even k
    · rw [evenTensorVec_succ_even v hk]
      intro h
      exact tmul_ne_zero_of_ne_zero ih (hv k)
        ((castFromOfR _).injective (h.trans (map_zero _).symm))
    · rw [evenTensorVec_succ_not_even v hk]
      intro h
      exact ih ((castModR _).injective (h.trans (map_zero _).symm))

lemma oddTensorVec_ne_zero {F : ℕ → Type} [∀ k, AddCommGroup (F k)] [∀ k, Module K (F k)]
    {v : ∀ k, F k} (hv : ∀ k, v k ≠ 0) (n : ℕ) :
    oddTensorVec K v n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero (α := K)
  | succ k ih =>
    by_cases hk : Odd k
    · rw [oddTensorVec_succ_odd v hk]
      intro h
      exact tmul_ne_zero_of_ne_zero ih (hv k)
        ((castFromOfR _).injective (h.trans (map_zero _).symm))
    · rw [oddTensorVec_succ_not_odd v hk]
      intro h
      exact ih ((castModR _).injective (h.trans (map_zero _).symm))

end RankOne

/-! ### 2. Splitting `evenTensor` / `oddTensor` at Degree `g < N` -/

section SplitAt

variable {K : Type} [Field K] {F : ℕ → Type} [∀ k, AddCommGroup (F k)] [∀ k, Module K (F k)]

/-- When `g < N`, `Even g`, and `F k ≃ₗ[K] K` for `g < k < N`, splits
`evenTensor K F N ≃ₗ[K] evenTensor K F g ⊗[K] F g`. -/
def evenTensorSplitAtEven {g N : ℕ} (hg : g < N) (hEg : Even g)
    (htriv : ∀ k, g < k → k < N → F k ≃ₗ[K] K) :
    evenTensor K F N ≃ₗ[K] (evenTensor K F g ⊗[K] F g) :=
  (evenTensorTruncEquiv (m := g + 1) hg (fun k hk1 hk2 ↦ htriv k (by omega) hk2)).trans
    (castFromOfR (by dsimp only [evenTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hEg h).symm)).symm

lemma evenTensorSplitAtEven_vec {g N : ℕ} (hg : g < N) (hEg : Even g)
    (htriv : ∀ k, g < k → k < N → F k ≃ₗ[K] K)
    (v : ∀ k, F k) (hv : ∀ k (h1 : g < k) (h2 : k < N), htriv k h1 h2 (v k) = 1) :
    evenTensorSplitAtEven hg hEg htriv (evenTensorVec K v N) =
      evenTensorVec K v g ⊗ₜ[K] v g := by
  dsimp only [evenTensorSplitAtEven, LinearEquiv.trans_apply]
  rw [evenTensorTruncEquiv_vec hg _ v (fun k h1 h2 ↦ hv k (by omega) h2),
    evenTensorVec_succ_even v hEg, LinearEquiv.symm_apply_apply]

/-- When `g < N`, `Even g`, and `F k ≃ₗ[K] K` for `g < k < N`, collapses
`oddTensor K F N ≃ₗ[K] oddTensor K F g`. -/
def oddTensorSplitAtEven {g N : ℕ} (hg : g < N) (hEg : Even g)
    (htriv : ∀ k, g < k → k < N → F k ≃ₗ[K] K) :
    oddTensor K F N ≃ₗ[K] oddTensor K F g :=
  have hNO : ¬ Odd g := Nat.not_odd_iff_even.mpr hEg
  (oddTensorTruncEquiv (m := g + 1) hg (fun k hk1 hk2 ↦ htriv k (by omega) hk2)).trans
    (castModR (by dsimp only [oddTensor]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hNO))

lemma oddTensorSplitAtEven_vec {g N : ℕ} (hg : g < N) (hEg : Even g)
    (htriv : ∀ k, g < k → k < N → F k ≃ₗ[K] K)
    (v : ∀ k, F k) (hv : ∀ k (h1 : g < k) (h2 : k < N), htriv k h1 h2 (v k) = 1) :
    oddTensorSplitAtEven hg hEg htriv (oddTensorVec K v N) = oddTensorVec K v g := by
  have hNO : ¬ Odd g := Nat.not_odd_iff_even.mpr hEg
  dsimp only [oddTensorSplitAtEven, LinearEquiv.trans_apply]
  rw [oddTensorTruncEquiv_vec hg _ v (fun k h1 h2 ↦ hv k (by omega) h2),
    oddTensorVec_succ_not_odd v hNO, castModR_trans_cancel]

/-- When `g < N`, `Odd g`, and `F k ≃ₗ[K] K` for `g < k < N`, collapses
`evenTensor K F N ≃ₗ[K] evenTensor K F g`. -/
def evenTensorSplitAtOdd {g N : ℕ} (hg : g < N) (hOg : Odd g)
    (htriv : ∀ k, g < k → k < N → F k ≃ₗ[K] K) :
    evenTensor K F N ≃ₗ[K] evenTensor K F g :=
  have hNE : ¬ Even g := Nat.not_even_iff_odd.mpr hOg
  (evenTensorTruncEquiv (m := g + 1) hg (fun k hk1 hk2 ↦ htriv k (by omega) hk2)).trans
    (castModR (by dsimp only [evenTensor]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hNE))

lemma evenTensorSplitAtOdd_vec {g N : ℕ} (hg : g < N) (hOg : Odd g)
    (htriv : ∀ k, g < k → k < N → F k ≃ₗ[K] K)
    (v : ∀ k, F k) (hv : ∀ k (h1 : g < k) (h2 : k < N), htriv k h1 h2 (v k) = 1) :
    evenTensorSplitAtOdd hg hOg htriv (evenTensorVec K v N) = evenTensorVec K v g := by
  have hNE : ¬ Even g := Nat.not_even_iff_odd.mpr hOg
  dsimp only [evenTensorSplitAtOdd, LinearEquiv.trans_apply]
  rw [evenTensorTruncEquiv_vec hg _ v (fun k h1 h2 ↦ hv k (by omega) h2),
    evenTensorVec_succ_not_even v hNE, castModR_trans_cancel]

/-- When `g < N`, `Odd g`, and `F k ≃ₗ[K] K` for `g < k < N`, splits
`oddTensor K F N ≃ₗ[K] oddTensor K F g ⊗[K] F g`. -/
def oddTensorSplitAtOdd {g N : ℕ} (hg : g < N) (hOg : Odd g)
    (htriv : ∀ k, g < k → k < N → F k ≃ₗ[K] K) :
    oddTensor K F N ≃ₗ[K] (oddTensor K F g ⊗[K] F g) :=
  (oddTensorTruncEquiv (m := g + 1) hg (fun k hk1 hk2 ↦ htriv k (by omega) hk2)).trans
    (castFromOfR (by dsimp only [oddTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hOg h).symm)).symm

lemma oddTensorSplitAtOdd_vec {g N : ℕ} (hg : g < N) (hOg : Odd g)
    (htriv : ∀ k, g < k → k < N → F k ≃ₗ[K] K)
    (v : ∀ k, F k) (hv : ∀ k (h1 : g < k) (h2 : k < N), htriv k h1 h2 (v k) = 1) :
    oddTensorSplitAtOdd hg hOg htriv (oddTensorVec K v N) =
      oddTensorVec K v g ⊗ₜ[K] v g := by
  dsimp only [oddTensorSplitAtOdd, LinearEquiv.trans_apply]
  rw [oddTensorTruncEquiv_vec hg _ v (fun k h1 h2 ↦ hv k (by omega) h2),
    oddTensorVec_succ_odd v hOg, LinearEquiv.symm_apply_apply]

end SplitAt

/-! ### 3. Combining Determinant Isomorphisms and Cancelling Common Cohomology -/

section CombineDet

variable {K : Type} [Field K]
  {Ev₁ Od₁ Ev₂ Od₂ L EvH OdH : Type}
  [AddCommGroup Ev₁] [Module K Ev₁] [AddCommGroup Od₁] [Module K Od₁]
  [AddCommGroup Ev₂] [Module K Ev₂] [AddCommGroup Od₂] [Module K Od₂]
  [AddCommGroup L] [Module K L] [AddCommGroup EvH] [Module K EvH]
  [AddCommGroup OdH] [Module K OdH]

private lemma eq_of_tmul_eq_of_finrank_one {X T : Type} [AddCommGroup X] [Module K X]
    [AddCommGroup T] [Module K T] (hT : Module.finrank K T = 1) {x y : X} {t : T}
    (ht : t ≠ 0) (h : x ⊗ₜ[K] t = y ⊗ₜ[K] t) : x = y := by
  have : Module.Finite K T := Module.finite_of_finrank_pos (by omega)
  let eT : T ≃ₗ[K] K := (Module.finBasisOfFinrankEq K T hT).equivFun.trans
    (LinearEquiv.funUnique (Fin 1) K K)
  have het : eT t ≠ 0 := fun h0 ↦ ht (eT.injective (h0.trans (map_zero eT).symm))
  have h1 := congrArg ((TensorProduct.congr (LinearEquiv.refl K X) eT).trans (TensorProduct.rid K X)) h
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.rid_tmul] at h1
  exact smul_right_injective X het h1

/-- Middle-two swap `((A ⊗ B) ⊗ (C ⊗ D)) ≃ ((A ⊗ C) ⊗ (B ⊗ D))`. -/
def fourSwap {A B C D : Type} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D] :
    ((A ⊗[K] B) ⊗[K] (C ⊗[K] D)) ≃ₗ[K] ((A ⊗[K] C) ⊗[K] (B ⊗[K] D)) :=
  (TensorProduct.assoc K A B (C ⊗[K] D)).trans <|
    (TensorProduct.congr (LinearEquiv.refl K A)
      ((TensorProduct.assoc K B C D).symm.trans <|
        (TensorProduct.congr (TensorProduct.comm K B C) (LinearEquiv.refl K D)).trans
          (TensorProduct.assoc K C B D))).trans
      (TensorProduct.assoc K A C (B ⊗[K] D)).symm

@[simp]
lemma fourSwap_tmul {A B C D : Type} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    (a : A) (b : B) (c : C) (d : D) :
    fourSwap (K := K) ((a ⊗ₜ[K] b) ⊗ₜ[K] (c ⊗ₜ[K] d)) = (a ⊗ₜ[K] c) ⊗ₜ[K] (b ⊗ₜ[K] d) := by
  simp [fourSwap]

/-- **Even-`g` cancellation:** combines `φ₁ : Ev₁ ⊗ OdH ≃ Od₁ ⊗ EvH` and
`φ₂ : Ev₂ ⊗ OdH ≃ (Od₂ ⊗ EvH) ⊗ L` into `(Ev₁ ⊗ Od₂) ⊗ L ≃ Od₁ ⊗ Ev₂`. -/
def combineDetIsosEven (hEvH : Module.finrank K EvH = 1) (hOdH : Module.finrank K OdH = 1)
    (φ₁ : Ev₁ ⊗[K] OdH ≃ₗ[K] Od₁ ⊗[K] EvH)
    (φ₂ : Ev₂ ⊗[K] OdH ≃ₗ[K] (Od₂ ⊗[K] EvH) ⊗[K] L) :
    ((Ev₁ ⊗[K] Od₂) ⊗[K] L) ≃ₗ[K] (Od₁ ⊗[K] Ev₂) :=
  have hT : Module.finrank K (OdH ⊗[K] EvH) = 1 := by
    rw [Module.finrank_tensorProduct, hOdH, hEvH, mul_one]
  let lhsRearr : (((Ev₁ ⊗[K] Od₂) ⊗[K] L) ⊗[K] (OdH ⊗[K] EvH)) ≃ₗ[K]
      ((Ev₁ ⊗[K] OdH) ⊗[K] ((Od₂ ⊗[K] EvH) ⊗[K] L)) :=
    (TensorProduct.assoc K (Ev₁ ⊗[K] Od₂) L (OdH ⊗[K] EvH)).trans <|
      (TensorProduct.congr (LinearEquiv.refl K _) (TensorProduct.comm K L (OdH ⊗[K] EvH))).trans <|
        (TensorProduct.assoc K (Ev₁ ⊗[K] Od₂) (OdH ⊗[K] EvH) L).symm.trans <|
          (TensorProduct.congr (fourSwap (K := K)) (LinearEquiv.refl K L)).trans
            (TensorProduct.assoc K (Ev₁ ⊗[K] OdH) (Od₂ ⊗[K] EvH) L)
  let rhsRearr : ((Od₁ ⊗[K] EvH) ⊗[K] (Ev₂ ⊗[K] OdH)) ≃ₗ[K]
      ((Od₁ ⊗[K] Ev₂) ⊗[K] (OdH ⊗[K] EvH)) :=
    (fourSwap (K := K)).trans
      (TensorProduct.congr (LinearEquiv.refl K _) (TensorProduct.comm K EvH OdH))
  cancelRightTensorEquiv hT (lhsRearr.trans <| (TensorProduct.congr φ₁ φ₂.symm).trans rhsRearr)

lemma combineDetIsosEven_apply (hEvH : Module.finrank K EvH = 1) (hOdH : Module.finrank K OdH = 1)
    (φ₁ : Ev₁ ⊗[K] OdH ≃ₗ[K] Od₁ ⊗[K] EvH)
    (φ₂ : Ev₂ ⊗[K] OdH ≃ₗ[K] (Od₂ ⊗[K] EvH) ⊗[K] L)
    {e₁ : Ev₁} {o₁ : Od₁} {e₂ : Ev₂} {o₂ : Od₂} {l : L} {eh : EvH} {oh : OdH}
    {c₁ c₂ : K} (heh : eh ≠ 0) (hoh : oh ≠ 0) (hc₂ : c₂ ≠ 0)
    (hφ₁ : φ₁ (e₁ ⊗ₜ[K] oh) = c₁ • (o₁ ⊗ₜ[K] eh))
    (hφ₂ : φ₂ (e₂ ⊗ₜ[K] oh) = c₂ • ((o₂ ⊗ₜ[K] eh) ⊗ₜ[K] l)) :
    combineDetIsosEven hEvH hOdH φ₁ φ₂ ((e₁ ⊗ₜ[K] o₂) ⊗ₜ[K] l) =
      (c₁ * c₂⁻¹) • (o₁ ⊗ₜ[K] e₂) := by
  have hT : Module.finrank K (OdH ⊗[K] EvH) = 1 := by
    rw [Module.finrank_tensorProduct, hOdH, hEvH, mul_one]
  have hφ₂_symm : φ₂.symm ((o₂ ⊗ₜ[K] eh) ⊗ₜ[K] l) = c₂⁻¹ • (e₂ ⊗ₜ[K] oh) := by
    apply φ₂.injective
    rw [LinearEquiv.apply_symm_apply, map_smul, hφ₂, smul_smul, inv_mul_cancel₀ hc₂, one_smul]
  apply eq_of_tmul_eq_of_finrank_one hT (tmul_ne_zero_of_ne_zero hoh heh)
  dsimp only [combineDetIsosEven]
  rw [← cancelRightTensorEquiv_tmul hT]
  simp only [LinearEquiv.trans_apply, TensorProduct.assoc_tmul, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, fourSwap_tmul,
    hφ₁, hφ₂_symm, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  rw [mul_comm c₂⁻¹ c₁]

/-- **Odd-`g` cancellation:** combines `φ₁ : Ev₁ ⊗ OdH ≃ Od₁ ⊗ EvH` and
`φ₂ : (Ev₂ ⊗ OdH) ⊗ L ≃ Od₂ ⊗ EvH` into `Ev₁ ⊗ Od₂ ≃ (Od₁ ⊗ Ev₂) ⊗ L`. -/
def combineDetIsosOdd (hEvH : Module.finrank K EvH = 1) (hOdH : Module.finrank K OdH = 1)
    (φ₁ : Ev₁ ⊗[K] OdH ≃ₗ[K] Od₁ ⊗[K] EvH)
    (φ₂ : (Ev₂ ⊗[K] OdH) ⊗[K] L ≃ₗ[K] Od₂ ⊗[K] EvH) :
    (Ev₁ ⊗[K] Od₂) ≃ₗ[K] ((Od₁ ⊗[K] Ev₂) ⊗[K] L) :=
  have hT : Module.finrank K (OdH ⊗[K] EvH) = 1 := by
    rw [Module.finrank_tensorProduct, hOdH, hEvH, mul_one]
  let rhsRearr : ((Od₁ ⊗[K] EvH) ⊗[K] ((Ev₂ ⊗[K] OdH) ⊗[K] L)) ≃ₗ[K]
      (((Od₁ ⊗[K] Ev₂) ⊗[K] L) ⊗[K] (OdH ⊗[K] EvH)) :=
    (TensorProduct.assoc K (Od₁ ⊗[K] EvH) (Ev₂ ⊗[K] OdH) L).symm.trans <|
      (TensorProduct.congr
        ((fourSwap (K := K)).trans
          (TensorProduct.congr (LinearEquiv.refl K _) (TensorProduct.comm K EvH OdH)))
        (LinearEquiv.refl K L)).trans <|
        (TensorProduct.assoc K (Od₁ ⊗[K] Ev₂) (OdH ⊗[K] EvH) L).trans <|
          (TensorProduct.congr (LinearEquiv.refl K _) (TensorProduct.comm K (OdH ⊗[K] EvH) L)).trans
            (TensorProduct.assoc K (Od₁ ⊗[K] Ev₂) L (OdH ⊗[K] EvH)).symm
  cancelRightTensorEquiv hT
    ((fourSwap (K := K)).trans <| (TensorProduct.congr φ₁ φ₂.symm).trans rhsRearr)

lemma combineDetIsosOdd_apply (hEvH : Module.finrank K EvH = 1) (hOdH : Module.finrank K OdH = 1)
    (φ₁ : Ev₁ ⊗[K] OdH ≃ₗ[K] Od₁ ⊗[K] EvH)
    (φ₂ : (Ev₂ ⊗[K] OdH) ⊗[K] L ≃ₗ[K] Od₂ ⊗[K] EvH)
    {e₁ : Ev₁} {o₁ : Od₁} {e₂ : Ev₂} {o₂ : Od₂} {l : L} {eh : EvH} {oh : OdH}
    {c₁ c₂ : K} (heh : eh ≠ 0) (hoh : oh ≠ 0) (hc₂ : c₂ ≠ 0)
    (hφ₁ : φ₁ (e₁ ⊗ₜ[K] oh) = c₁ • (o₁ ⊗ₜ[K] eh))
    (hφ₂ : φ₂ ((e₂ ⊗ₜ[K] oh) ⊗ₜ[K] l) = c₂ • (o₂ ⊗ₜ[K] eh)) :
    combineDetIsosOdd hEvH hOdH φ₁ φ₂ (e₁ ⊗ₜ[K] o₂) =
      (c₁ * c₂⁻¹) • ((o₁ ⊗ₜ[K] e₂) ⊗ₜ[K] l) := by
  have hT : Module.finrank K (OdH ⊗[K] EvH) = 1 := by
    rw [Module.finrank_tensorProduct, hOdH, hEvH, mul_one]
  have hφ₂_symm : φ₂.symm (o₂ ⊗ₜ[K] eh) = c₂⁻¹ • ((e₂ ⊗ₜ[K] oh) ⊗ₜ[K] l) := by
    apply φ₂.injective
    rw [LinearEquiv.apply_symm_apply, map_smul, hφ₂, smul_smul, inv_mul_cancel₀ hc₂, one_smul]
  apply eq_of_tmul_eq_of_finrank_one hT (tmul_ne_zero_of_ne_zero hoh heh)
  dsimp only [combineDetIsosOdd]
  rw [← cancelRightTensorEquiv_tmul hT]
  simp only [LinearEquiv.trans_apply, TensorProduct.assoc_tmul, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, fourSwap_tmul,
    hφ₁, hφ₂_symm, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  rw [mul_comm c₂⁻¹ c₁]

end CombineDet

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
