module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ComplexDetNaturality
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DetTensorAlg
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DvrComplexDetAux
import Mathlib.Tactic.Lemma

/-!
# Direct-Sum Determinants, Tensor-Power Reassociation, and Torsion Length Scaling (Link 6)

1. `modTensorPowCongr` and `modTensorPowTensorEquiv`: functoriality and multiplicativity of
   `modTensorPow K X d` on pure tensors `modTensorPowMk (fun _ ↦ v)`.
2. `detLinePiEquiv`: canonical isomorphism `detLine K (Fin d → M) ≃ₗ[K] modTensorPow K (detLine K M) d`
   sending the product basis determinant to the `d`-fold tensor power of the basis determinant.
3. `evenTensorModPowEquiv` / `oddTensorModPowEquiv`: distributes `modTensorPow _ d` across
   `evenTensor` / `oddTensor`.
4. `length_torsion_pi`: `Module.length V (Submodule.torsion V (Fin d → M)) =
   d * Module.length V (Submodule.torsion V M)` over any integral domain `V`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-! ### 1. Functoriality and Multiplicativity of `modTensorPow` -/

section ModTensorPow

variable {K : Type} [CommRing K]

/-- Constant `d`-fold pure tensor `v ⊗ ... ⊗ v ∈ modTensorPow K X d`. -/
abbrev modTensorPowDiag {X : Type} [AddCommGroup X] [Module K X] (d : ℕ) (v : X) :
    modTensorPow K X d :=
  modTensorPowMk (A := K) (r := d) (fun _ : Fin d ↦ v)

lemma modTensorPowDiag_smul {X : Type} [AddCommGroup X] [Module K X] (d : ℕ) (c : K) (v : X) :
    modTensorPowDiag (K := K) d (c • v) = c ^ d • modTensorPowDiag (K := K) d v := by
  induction d with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ n ih =>
    change (c • v) ⊗ₜ[K] modTensorPowDiag (K := K) n (c • v) =
      c ^ (n + 1) • (v ⊗ₜ[K] modTensorPowDiag (K := K) n v)
    rw [ih, TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      smul_smul, pow_succ]

/-- Linear equivalence `modTensorPow K X d ≃ₗ[K] modTensorPow K Y d` induced by `e : X ≃ₗ[K] Y`. -/
def modTensorPowCongr {X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (e : X ≃ₗ[K] Y) : ∀ d : ℕ, modTensorPow K X d ≃ₗ[K] modTensorPow K Y d
  | 0 => LinearEquiv.refl K K
  | n + 1 => TensorProduct.congr e (modTensorPowCongr e n)

@[simp]
lemma modTensorPowCongr_diag {X Y : Type} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (e : X ≃ₗ[K] Y) (d : ℕ) (v : X) :
    modTensorPowCongr e d (modTensorPowDiag (K := K) d v) =
      modTensorPowDiag (K := K) d (e v) := by
  induction d with
  | zero => rfl
  | succ n ih =>
    change TensorProduct.congr e (modTensorPowCongr e n)
        (v ⊗ₜ[K] modTensorPowDiag (K := K) n v) =
      e v ⊗ₜ[K] modTensorPowDiag (K := K) n (e v)
    rw [TensorProduct.congr_tmul, ih]

/-- Distributivity `modTensorPow K (X ⊗[K] Y) d ≃ₗ[K] modTensorPow K X d ⊗[K] modTensorPow K Y d`. -/
def modTensorPowTensorEquiv {X Y : Type} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] :
    ∀ d : ℕ, modTensorPow K (X ⊗[K] Y) d ≃ₗ[K] modTensorPow K X d ⊗[K] modTensorPow K Y d
  | 0 => (TensorProduct.rid K K).symm
  | n + 1 =>
    (TensorProduct.congr (LinearEquiv.refl K (X ⊗[K] Y)) (modTensorPowTensorEquiv n)).trans <|
      (TensorProduct.assoc K X Y _).trans <|
        (TensorProduct.congr (LinearEquiv.refl K X)
          ((TensorProduct.assoc K Y _ _).symm.trans <|
            (TensorProduct.congr (TensorProduct.comm K Y _) (LinearEquiv.refl K _)).trans
              (TensorProduct.assoc K _ Y _))).trans
          (TensorProduct.assoc K X _ _).symm

@[simp]
lemma modTensorPowTensorEquiv_diag {X Y : Type} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (d : ℕ) (x : X) (y : Y) :
    modTensorPowTensorEquiv d (modTensorPowDiag (K := K) d (x ⊗ₜ[K] y)) =
      modTensorPowDiag (K := K) d x ⊗ₜ[K] modTensorPowDiag (K := K) d y := by
  induction d with
  | zero =>
    exact (TensorProduct.rid K K).injective (by
      change (TensorProduct.rid K K) ((TensorProduct.rid K K).symm (1 : K)) =
        (TensorProduct.rid K K) ((1 : K) ⊗ₜ[K] (1 : K))
      rw [LinearEquiv.apply_symm_apply, TensorProduct.rid_tmul, one_smul])
  | succ n ih =>
    change (TensorProduct.assoc K X (modTensorPow K X n) (Y ⊗[K] modTensorPow K Y n)).symm
        ((TensorProduct.congr (LinearEquiv.refl K X)
          ((TensorProduct.assoc K Y (modTensorPow K X n) (modTensorPow K Y n)).symm.trans <|
            (TensorProduct.congr (TensorProduct.comm K Y (modTensorPow K X n)) (LinearEquiv.refl K _)).trans
              (TensorProduct.assoc K (modTensorPow K X n) Y (modTensorPow K Y n))))
          ((TensorProduct.assoc K X Y (modTensorPow K X n ⊗[K] modTensorPow K Y n))
            ((TensorProduct.congr (LinearEquiv.refl K (X ⊗[K] Y)) (modTensorPowTensorEquiv n))
              ((x ⊗ₜ[K] y) ⊗ₜ[K] modTensorPowDiag (K := K) n (x ⊗ₜ[K] y))))) =
      (x ⊗ₜ[K] modTensorPowDiag (K := K) n x) ⊗ₜ[K] (y ⊗ₜ[K] modTensorPowDiag (K := K) n y)
    rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, ih, TensorProduct.assoc_tmul,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.trans_apply,
      LinearEquiv.trans_apply, TensorProduct.assoc_symm_tmul, TensorProduct.congr_tmul,
      TensorProduct.comm_tmul, LinearEquiv.refl_apply, TensorProduct.assoc_tmul,
      TensorProduct.assoc_symm_tmul]

/-- `modTensorPow K K d ≃ₗ[K] K` sending `modTensorPowDiag d 1` to `1`. -/
def modTensorPowRingEquiv : ∀ d : ℕ, modTensorPow K K d ≃ₗ[K] K
  | 0 => LinearEquiv.refl K K
  | n + 1 => (TensorProduct.congr (LinearEquiv.refl K K) (modTensorPowRingEquiv n)).trans
      (TensorProduct.rid K K)

@[simp]
lemma modTensorPowRingEquiv_diag (d : ℕ) :
    modTensorPowRingEquiv (K := K) d (modTensorPowDiag (K := K) d (1 : K)) = 1 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    change TensorProduct.rid K K ((1 : K) ⊗ₜ[K] modTensorPowRingEquiv (K := K) n
      (modTensorPowDiag (K := K) n 1)) = 1
    rw [ih, TensorProduct.rid_tmul, one_smul]

/-- Distributes `modTensorPow` over `evenTensor`. -/
def evenTensorModPowEquiv {F : ℕ → Type} [∀ k, AddCommGroup (F k)] [∀ k, Module K (F k)]
    (d : ℕ) : ∀ n, evenTensor K (fun k ↦ modTensorPow K (F k) d) n ≃ₗ[K]
      modTensorPow K (evenTensor K F n) d
  | 0 => (modTensorPowRingEquiv d).symm
  | k + 1 =>
    if hk : Even k then
      have hL : ModuleCat.of K (evenTensor K (fun j ↦ modTensorPow K (F j) d) k ⊗[K]
            modTensorPow K (F k) d) = evenTensor K (fun j ↦ modTensorPow K (F j) d) (k + 1) := by
        dsimp only [evenTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm
      have hR : ModuleCat.of K (evenTensor K F k ⊗[K] F k) = evenTensor K F (k + 1) := by
        dsimp only [evenTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm
      (castFromOfR hL).symm.trans <|
        (TensorProduct.congr (evenTensorModPowEquiv d k) (LinearEquiv.refl K _)).trans <|
          (modTensorPowTensorEquiv d).symm.trans (modTensorPowCongr (castFromOfR hR) d)
    else
      have hL : evenTensor K (fun j ↦ modTensorPow K (F j) d) (k + 1) =
          evenTensor K (fun j ↦ modTensorPow K (F j) d) k := by
        dsimp only [evenTensor]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hk
      have hR : evenTensor K F k = evenTensor K F (k + 1) := by
        dsimp only [evenTensor]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hk).symm
      (castModR hL).trans <| (evenTensorModPowEquiv d k).trans (modTensorPowCongr (castModR hR) d)

/-- Distributes `modTensorPow` over `oddTensor`. -/
def oddTensorModPowEquiv {F : ℕ → Type} [∀ k, AddCommGroup (F k)] [∀ k, Module K (F k)]
    (d : ℕ) : ∀ n, oddTensor K (fun k ↦ modTensorPow K (F k) d) n ≃ₗ[K]
      modTensorPow K (oddTensor K F n) d
  | 0 => (modTensorPowRingEquiv d).symm
  | k + 1 =>
    if hk : Odd k then
      have hL : ModuleCat.of K (oddTensor K (fun j ↦ modTensorPow K (F j) d) k ⊗[K]
            modTensorPow K (F k) d) = oddTensor K (fun j ↦ modTensorPow K (F j) d) (k + 1) := by
        dsimp only [oddTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm
      have hR : ModuleCat.of K (oddTensor K F k ⊗[K] F k) = oddTensor K F (k + 1) := by
        dsimp only [oddTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm
      (castFromOfR hL).symm.trans <|
        (TensorProduct.congr (oddTensorModPowEquiv d k) (LinearEquiv.refl K _)).trans <|
          (modTensorPowTensorEquiv d).symm.trans (modTensorPowCongr (castFromOfR hR) d)
    else
      have hL : oddTensor K (fun j ↦ modTensorPow K (F j) d) (k + 1) =
          oddTensor K (fun j ↦ modTensorPow K (F j) d) k := by
        dsimp only [oddTensor]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hk
      have hR : oddTensor K F k = oddTensor K F (k + 1) := by
        dsimp only [oddTensor]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hk).symm
      (castModR hL).trans <| (oddTensorModPowEquiv d k).trans (modTensorPowCongr (castModR hR) d)

lemma evenTensorModPowEquiv_vec {F : ℕ → Type} [∀ k, AddCommGroup (F k)] [∀ k, Module K (F k)]
    (d : ℕ) (v : ∀ k, F k) (n : ℕ) :
    evenTensorModPowEquiv d n (evenTensorVec K (fun k ↦ modTensorPowDiag (K := K) d (v k)) n) =
      modTensorPowDiag (K := K) d (evenTensorVec K v n) := by
  induction n with
  | zero =>
    apply (modTensorPowRingEquiv (K := K) d).injective
    change modTensorPowRingEquiv (K := K) d ((modTensorPowRingEquiv (K := K) d).symm 1) =
      modTensorPowRingEquiv (K := K) d (modTensorPowDiag (K := K) d 1)
    rw [LinearEquiv.apply_symm_apply, modTensorPowRingEquiv_diag]
  | succ k ih =>
    dsimp only [evenTensorModPowEquiv]
    by_cases hk : Even k
    · rw [dite_eq_left_of_eq_true (eq_true hk), evenTensorVec_succ_even _ hk,
        evenTensorVec_succ_even v hk]
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul,
        LinearEquiv.refl_apply, ih]
      have hinv : (modTensorPowTensorEquiv (K := K) d).symm
          (modTensorPowDiag (K := K) d (evenTensorVec K v k) ⊗ₜ[K] modTensorPowDiag (K := K) d (v k)) =
          modTensorPowDiag (K := K) d (evenTensorVec K v k ⊗ₜ[K] v k) :=
        (modTensorPowTensorEquiv (K := K) d).injective (by simp)
      rw [hinv, modTensorPowCongr_diag]
    · rw [dite_eq_right_of_eq_false (eq_false hk), evenTensorVec_succ_not_even _ hk,
        evenTensorVec_succ_not_even v hk]
      simp only [LinearEquiv.trans_apply]
      rw [castModR_trans_cancel, ih, modTensorPowCongr_diag]

lemma oddTensorModPowEquiv_vec {F : ℕ → Type} [∀ k, AddCommGroup (F k)] [∀ k, Module K (F k)]
    (d : ℕ) (v : ∀ k, F k) (n : ℕ) :
    oddTensorModPowEquiv d n (oddTensorVec K (fun k ↦ modTensorPowDiag (K := K) d (v k)) n) =
      modTensorPowDiag (K := K) d (oddTensorVec K v n) := by
  induction n with
  | zero =>
    apply (modTensorPowRingEquiv (K := K) d).injective
    change modTensorPowRingEquiv (K := K) d ((modTensorPowRingEquiv (K := K) d).symm 1) =
      modTensorPowRingEquiv (K := K) d (modTensorPowDiag (K := K) d 1)
    rw [LinearEquiv.apply_symm_apply, modTensorPowRingEquiv_diag]
  | succ k ih =>
    dsimp only [oddTensorModPowEquiv]
    by_cases hk : Odd k
    · rw [dite_eq_left_of_eq_true (eq_true hk), oddTensorVec_succ_odd _ hk,
        oddTensorVec_succ_odd v hk]
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul,
        LinearEquiv.refl_apply, ih]
      have hinv : (modTensorPowTensorEquiv (K := K) d).symm
          (modTensorPowDiag (K := K) d (oddTensorVec K v k) ⊗ₜ[K] modTensorPowDiag (K := K) d (v k)) =
          modTensorPowDiag (K := K) d (oddTensorVec K v k ⊗ₜ[K] v k) :=
        (modTensorPowTensorEquiv (K := K) d).injective (by simp)
      rw [hinv, modTensorPowCongr_diag]
    · rw [dite_eq_right_of_eq_false (eq_false hk), oddTensorVec_succ_not_odd _ hk,
        oddTensorVec_succ_not_odd v hk]
      simp only [LinearEquiv.trans_apply]
      rw [castModR_trans_cancel, ih, modTensorPowCongr_diag]

end ModTensorPow

/-! ### 2. Determinant of a Direct Sum `Fin d → M` -/

section DirectSumDet

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]

def piHeadIncl (n : ℕ) : M →ₗ[K] (Fin (n + 1) → M) where
  toFun m := Fin.cons m 0
  map_add' m₁ m₂ := by ext i; cases i using Fin.cases <;> simp
  map_smul' c m := by ext i; cases i using Fin.cases <;> simp

def piTailProj (n : ℕ) : (Fin (n + 1) → M) →ₗ[K] (Fin n → M) where
  toFun f := f ∘ Fin.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma piHeadIncl_injective (n : ℕ) : Function.Injective (piHeadIncl (K := K) (M := M) n) := by
  intro a b h
  simpa [piHeadIncl] using congrFun h 0

lemma piTailProj_surjective (n : ℕ) : Function.Surjective (piTailProj (K := K) (M := M) n) :=
  fun f ↦ ⟨Fin.cons 0 f, by ext i; simp [piTailProj]⟩

lemma exact_piHeadIncl_piTailProj (n : ℕ) :
    Function.Exact (piHeadIncl (K := K) (M := M) n) (piTailProj (K := K) (M := M) n) := by
  intro f
  constructor
  · intro hf
    refine ⟨f 0, ?_⟩
    ext i
    cases i using Fin.cases with
    | zero => simp [piHeadIncl]
    | succ j => simpa [piHeadIncl, piTailProj] using (congrFun hf j).symm
  · rintro ⟨m, rfl⟩
    ext j; simp [piHeadIncl, piTailProj]

variable [Module.Finite K M]

/-- Canonical isomorphism `detLine K (Fin d → M) ≃ₗ[K] modTensorPow K (detLine K M) d`. -/
def detLinePiEquiv : ∀ d : ℕ, detLine K (Fin d → M) ≃ₗ[K] modTensorPow K (detLine K M) d
  | 0 => detLineSubsingletonEquiv (K := K)
  | n + 1 =>
    (fieldShortExactDetIso (piHeadIncl_injective n) (exact_piHeadIncl_piTailProj n)
        (piTailProj_surjective n)).symm.trans
      (TensorProduct.congr (LinearEquiv.refl K (detLine K M)) (detLinePiEquiv n))

/-- Recursive `Fin (d * h)`-indexed basis of `Fin d → M` matching `detLinePiEquiv`. -/
def piBasis {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {h : ℕ}
    (b : Module.Basis (Fin h) R M) : ∀ d : ℕ, Module.Basis (Fin (d * h)) R (Fin d → M)
  | 0 => (Module.Basis.empty (Fin 0 → M)).reindex (finCongr (Nat.zero_mul h).symm)
  | n + 1 =>
    let e : (Fin (n + 1) → M) ≃ₗ[R] (M × (Fin n → M)) :=
      { toFun := fun f ↦ (f 0, f ∘ Fin.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun p ↦ by ext <;> rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    ((b.prod (piBasis b n)).map e.symm).reindex
      (finSumFinEquiv.trans (finCongr (by rw [Nat.succ_mul, add_comm])))

lemma detLinePiEquiv_detBasisVec {h : ℕ} (b : Module.Basis (Fin h) K M) (d : ℕ) :
    detLinePiEquiv d (detBasisVec (piBasis b d)) =
      modTensorPowDiag (K := K) d (detBasisVec b) := by
  induction d with
  | zero =>
    change detLineSubsingletonEquiv (K := K) (detBasisVec (piBasis b 0)) = 1
    dsimp only [detBasisVec]
    rw [exteriorPowerCongr_ιMulti, detLineSubsingletonEquiv_ιMulti]
  | succ n ih =>
    change TensorProduct.congr (LinearEquiv.refl K (detLine K M)) (detLinePiEquiv n)
        ((fieldShortExactDetIso (piHeadIncl_injective n) (exact_piHeadIncl_piTailProj n)
          (piTailProj_surjective n)).symm (detBasisVec (piBasis b (n + 1)))) =
      detBasisVec b ⊗ₜ[K] modTensorPowDiag (K := K) n (detBasisVec b)
    have hdim : Module.finrank K M + Module.finrank K (Fin n → M) = Module.finrank K (Fin (n + 1) → M) := by
      simp [Module.finrank_pi_fintype, Nat.succ_mul, add_comm]
    have hfinM : Module.finrank K M = h := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    have hfinN : Module.finrank K (Fin n → M) = n * h := by
      rw [Module.finrank_eq_card_basis (piBasis b n), Fintype.card_fin]
    have hfinS : Module.finrank K (Fin (n + 1) → M) = (n + 1) * h := by
      rw [Module.finrank_eq_card_basis (piBasis b (n + 1)), Fintype.card_fin]
    let z : Fin (Module.finrank K (Fin n → M)) → (Fin (n + 1) → M) := fun j ↦
      Fin.cons 0 (piBasis b n (finCongr hfinN j))
    have hz : piTailProj (K := K) n ∘ z = piBasis b n ∘ finCongr hfinN := by
      funext j; ext i; simp [piTailProj, z]
    have hinv : fieldShortExactDetIso (piHeadIncl_injective n) (exact_piHeadIncl_piTailProj n)
        (piTailProj_surjective n) (detBasisVec b ⊗ₜ[K] detBasisVec (piBasis b n)) =
        detBasisVec (piBasis b (n + 1)) := by
      have hv1 : detBasisVec b = exteriorPower.ιMulti K _ (b ∘ finCongr hfinM) := by
        dsimp only [detBasisVec]; rw [exteriorPowerCongr_ιMulti]
      have hv2 : detBasisVec (piBasis b n) = exteriorPower.ιMulti K _ (piTailProj (K := K) n ∘ z) := by
        dsimp only [detBasisVec]; rw [exteriorPowerCongr_ιMulti, hz]
      rw [hv1, hv2, fieldShortExactDetIso_tmul_ιMulti _ _ _ _ _ hdim]
      dsimp only [detBasisVec]; rw [exteriorPowerCongr_ιMulti]
      congr 1; funext t
      by_cases ht : t.1 < h
      · have ht' : t.1 < Module.finrank K M := by simpa [hfinM] using ht
        have hcast : finCongr hdim.symm t =
            Fin.castAdd (Module.finrank K (Fin n → M)) ⟨t.1, ht'⟩ := by ext; simp
        rw [Function.comp_apply, hcast, Fin.append_left]
        have hsum : (finSumFinEquiv.trans (finCongr (by rw [Nat.succ_mul, add_comm]))).symm
            (finCongr hfinS t) = Sum.inl ⟨t.1, ht⟩ := by
          apply finSumFinEquiv.injective; ext; simp
        simp only [Function.comp_apply, piBasis, Module.Basis.reindex_apply, hsum,
          Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inl, piHeadIncl]
        ext i; cases i using Fin.cases with
        | zero =>
          change b (finCongr hfinM ⟨t.1, ht'⟩) = b ⟨t.1, ht⟩
          congr 1
        | succ _ => rfl
      · have hmul : h + n * h = (n + 1) * h := by rw [Nat.succ_mul, add_comm]
        have ht2 : t.1 < (n + 1) * h := hfinS ▸ t.2
        have hlt : t.1 - h < n * h := by omega
        let j : Fin (Module.finrank K (Fin n → M)) := ⟨t.1 - Module.finrank K M, by
          have := t.2; omega⟩
        have hadd : Fin.natAdd (Module.finrank K M) j = finCongr hdim.symm t := by
          ext; simp [j]; omega
        rw [Function.comp_apply, ← hadd, Fin.append_right]
        have hsum : (finSumFinEquiv.trans (finCongr hmul)).symm
            (finCongr hfinS t) = Sum.inr ⟨t.1 - h, hlt⟩ := by
          apply (finSumFinEquiv.trans (finCongr hmul)).injective
          rw [Equiv.apply_symm_apply]; ext
          simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right,
            Fin.val_natAdd]; omega
        simp only [z, Function.comp_apply, piBasis, Module.Basis.reindex_apply, hsum,
          Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inr]
        ext i; cases i using Fin.cases with
        | zero => rfl
        | succ l => exact congrFun (congrArg (piBasis b n) (Fin.ext (by simp [j, hfinM]))) l
    rw [← hinv, LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply, ih]

end DirectSumDet

/-! ### 3. Torsion Length of a Direct Sum `Fin d → M` -/

lemma length_torsion_pi {V M : Type} [CommRing V] [IsDomain V] [AddCommGroup M] [Module V M]
    (d : ℕ) :
    Module.length V (Submodule.torsion V (Fin d → M)) =
      d * Module.length V (Submodule.torsion V M) := by
  induction d with
  | zero =>
    have : Subsingleton (Submodule.torsion V (Fin 0 → M)) := Subtype.val_injective.subsingleton
    rw [Nat.cast_zero, zero_mul, Module.length_eq_zero_iff]
    exact this
  | succ n ih =>
    let e : Submodule.torsion V (Fin (n + 1) → M) ≃ₗ[V]
        (Submodule.torsion V M × Submodule.torsion V (Fin n → M)) :=
      { toFun := fun f ↦ (⟨f.1 0, let ⟨r, hr⟩ := f.2; ⟨r, congrFun hr 0⟩⟩,
          ⟨f.1 ∘ Fin.succ, let ⟨r, hr⟩ := f.2; ⟨r, funext fun j ↦ congrFun hr j.succ⟩⟩)
        invFun := fun p ↦ ⟨Fin.cons p.1.1 p.2.1, by
          obtain ⟨r₁, hr₁⟩ := p.1.2
          obtain ⟨r₂, hr₂⟩ := p.2.2
          refine ⟨r₁ * r₂, funext fun i ↦ ?_⟩
          cases i using Fin.cases with
          | zero =>
            rw [Pi.smul_apply, Fin.cons_zero, mul_comm r₁ r₂, mul_smul, hr₁, smul_zero]; rfl
          | succ j =>
            rw [Pi.smul_apply, Fin.cons_succ, mul_smul, show r₂ • p.2.1 j = 0 from congrFun hr₂ j,
              smul_zero]; rfl⟩
        left_inv := fun f ↦ Subtype.ext (funext fun i ↦ by cases i using Fin.cases <;> rfl)
        right_inv := fun p ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.length_eq, Module.length_prod, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
