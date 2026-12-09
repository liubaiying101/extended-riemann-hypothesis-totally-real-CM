module

public import Lib.HilbertModularForms.Geometry.DelignePappas.RamifiedChartShift
import Lib.HilbertModularForms.Geometry.DelignePappas.LocalModelPoints

/-!
# Converse Chart Characterization and Uniqueness on `(r, s)`-Charts

Proves that for any `DPPoint` `N` in the `(r, s)`-chart:
* `chartEquiv_pi_mul_eq_shiftOp`: `chartEquiv` intertwines `π`-multiplication with `shiftOp a c b d`;
* `polyEq_of_dpPointIdeal_eq_bot`: the extracted `(a, c, b, d)` satisfy `P₁ P₂ - Q₁ Q₂ = E`;
* `chartPoint_eq_of_dpPointIdeal_eq_bot`: `N` is uniquely determined by `(a, c, b, d)`.
-/

@[expose] public section

noncomputable section

open TensorProduct Polynomial

namespace Lib.HilbertModularForms.Geometry.DelignePappas

universe u

private theorem dualizingFormB_comp_lmul {R : Type u} [CommRing R] {E : Polynomial R} {e : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = e) (a : AdjoinRoot E) :
    (dualizingFormB hE hdeg a).comp (Algebra.lmul R (AdjoinRoot E) (AdjoinRoot.root E)) =
      dualizingFormB hE hdeg (AdjoinRoot.root E * a) := by
  ext z; simp [dualizingFormB, mul_left_comm, mul_assoc]

private theorem adjoinRootAction_pow_e₀ {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (E : Polynomial R) (n : ℕ) :
    (adjoinRootAction E ^ n) ((1 : B) ⊗ₜ[R] (1, 0)) = (1 : B) ⊗ₜ[R] (AdjoinRoot.root E ^ n, 0) := by
  induction n with | zero => simp | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih]; simp [adjoinRootAction, algActionEnd, pow_succ']

private theorem adjoinRootAction_pow_f₀ {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {E : Polynomial R} {e : ℕ} (hE : E.Monic) (hdeg : E.natDegree = e) (n : ℕ) :
    (adjoinRootAction E ^ n) ((1 : B) ⊗ₜ[R] (0, dualizingFormB hE hdeg 1)) =
      (1 : B) ⊗ₜ[R] (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ n)) := by
  induction n with | zero => simp | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]; change (1 : B) ⊗ₜ[R] (AdjoinRoot.root E * 0, _) = _; rw [mul_zero, dualizingFormB_comp_lmul, ← pow_succ']

private theorem prodFinEquiv_symm_single_lt (B : Type u) [CommRing B] {r s : ℕ} {k : Fin (r + s)}
    (hk : k.val < r) : (prodFinEquiv B r s).symm (Pi.single k 1) = (Pi.single ⟨k.val, hk⟩ 1, 0) := by
  ext i <;> [simp [prodFinEquiv, Pi.single_apply, Fin.ext_iff]; (simp [prodFinEquiv, Pi.single_apply, Fin.ext_iff]; omega)]

private theorem prodFinEquiv_symm_single_ge (B : Type u) [CommRing B] {r s : ℕ} {k : Fin (r + s)}
    (hk : ¬ k.val < r) : (prodFinEquiv B r s).symm (Pi.single k 1) = (0, Pi.single ⟨k.val - r, by omega⟩ 1) := by
  ext i <;> [ (simp [prodFinEquiv, Pi.single_apply, Fin.ext_iff]; omega);
    (simp only [prodFinEquiv, LinearEquiv.coe_symm_mk, Pi.single_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega) ]

private theorem shiftOp_single_fst {B : Type u} [CommRing B] {r s : ℕ}
    (a : Fin r → B) (c : Fin s → B) (b : Fin s → B) (d : Fin r → B) (k : Fin r) :
    shiftOp a c b d ((Pi.single k 1 : Fin r → B), 0) =
      if hk : k.val + 1 < r then (Pi.single ⟨k.val + 1, hk⟩ 1, 0) else (a, b) := by
  have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  split_ifs with hk
  · have hl : (Pi.single k (1 : B) : Fin r → B) ⟨r - 1, by omega⟩ = 0 := by simp [Pi.single_apply, Fin.ext_iff]; omega
    ext i
    · simp only [shiftOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, mul_zero, hr, ↓reduceDIte, hl, add_zero, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> simp <;> omega
    · simp [shiftOp, hl]
  · have hl : (Pi.single k (1 : B) : Fin r → B) ⟨r - 1, by omega⟩ = 1 := by simp [Pi.single_apply, Fin.ext_iff]; omega
    ext i
    · simp only [shiftOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, mul_zero, hr, ↓reduceDIte, hl, mul_one]
      have hp : (if h : 0 < i.val then (Pi.single k (1 : B) : Fin r → B) ⟨i.val - 1, by omega⟩ else 0) = 0 := by
        split_ifs <;> [simp [Pi.single_apply, Fin.ext_iff]; rfl]; omega
      rw [hp, zero_add]; split_ifs <;> simp
    · simp [shiftOp, hr, hl]

private theorem shiftOp_single_snd {B : Type u} [CommRing B] {r s : ℕ}
    (a : Fin r → B) (c : Fin s → B) (b : Fin s → B) (d : Fin r → B) (k : Fin s) :
    shiftOp a c b d (0, (Pi.single k 1 : Fin s → B)) =
      if hk : k.val + 1 < s then (0, Pi.single ⟨k.val + 1, hk⟩ 1) else (d, c) := by
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  split_ifs with hk
  · have hl : (Pi.single k (1 : B) : Fin s → B) ⟨s - 1, by omega⟩ = 0 := by simp [Pi.single_apply, Fin.ext_iff]; omega
    ext i
    · simp [shiftOp, hl]
    · simp only [shiftOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, mul_zero, hs, ↓reduceDIte, hl, add_zero, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> simp <;> omega
  · have hl : (Pi.single k (1 : B) : Fin s → B) ⟨s - 1, by omega⟩ = 1 := by simp [Pi.single_apply, Fin.ext_iff]; omega
    ext i
    · simp [shiftOp, hs, hl]
    · simp only [shiftOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, mul_zero, hs, ↓reduceDIte, hl, mul_one]
      have hp : (if h : 0 < i.val then (Pi.single k (1 : B) : Fin s → B) ⟨i.val - 1, by omega⟩ else 0) = 0 := by
        split_ifs <;> [simp [Pi.single_apply, Fin.ext_iff]; rfl]; omega
      rw [hp, zero_add]; split_ifs <;> simp

/-- For any `DPPoint` `N` in the `(r, s)`-chart, the chart coordinate map `chartEquiv` intertwines
`π`-multiplication (`adjoinRootAction E`) with `shiftOp a c b d`. -/
theorem chartEquiv_pi_mul_eq_shiftOp {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {E : Polynomial R} {r s : ℕ} (hE : E.Monic) (hdeg : E.natDegree = r + s)
    (N : Module.Grassmannian.chart B (fun i ↦ (1 : B) ⊗ₜ[R] dpChartVec hE hdeg r s rfl i))
    (hdp : dpPointIdeal N.val = ⊥) (v : B ⊗[R] (AdjoinRoot E × Module.Dual R (AdjoinRoot E))) :
    let φ := (Module.Grassmannian.chartEquiv B _ N).val
    let a : Fin r → B := fun i ↦ φ ((1 : B) ⊗ₜ[R] (AdjoinRoot.root E ^ r, 0)) ⟨i.val, by omega⟩
    let b : Fin s → B := fun j ↦ φ ((1 : B) ⊗ₜ[R] (AdjoinRoot.root E ^ r, 0)) ⟨r + j.val, by omega⟩
    let d : Fin r → B := fun i ↦
      φ ((1 : B) ⊗ₜ[R] (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ s))) ⟨i.val, by omega⟩
    let c : Fin s → B := fun j ↦
      φ ((1 : B) ⊗ₜ[R] (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ s))) ⟨r + j.val, by omega⟩
    (prodFinEquiv B r s).symm (φ (adjoinRootAction E v)) =
      shiftOp a c b d ((prodFinEquiv B r s).symm (φ v)) := by
  intro φ a b d c
  let x : Fin (r + s) → B ⊗[R] (AdjoinRoot E × Module.Dual R (AdjoinRoot E)) := fun i ↦ (1 : B) ⊗ₜ[R] dpChartVec hE hdeg r s rfl i
  let L := (prodFinEquiv B r s).symm.toLinearMap ∘ₗ φ ∘ₗ adjoinRootAction E
  let Rmap := shiftOp a c b d ∘ₗ (prodFinEquiv B r s).symm.toLinearMap ∘ₗ φ
  have hstab := ((dpPointIdeal_eq_bot_iff N.val).mp hdp).2 (AdjoinRoot.root E); rw [Module.End.mem_invtSubmodule] at hstab
  have hx (k : Fin (r + s)) : φ (x k) = Pi.single k 1 := Module.Grassmannian.chartEquiv_apply_apply_self _ N k
  let v₀ := ∑ k : Fin (r + s), φ v k • x k
  have hv_ker : φ (v - v₀) = 0 := by rw [map_sub, sub_eq_zero]; ext i; simp [v₀, hx, Pi.single_apply]
  suffices hbasis : ∀ k : Fin (r + s), L (x k) = Rmap (x k) by
    have hv₀ : L v₀ = Rmap v₀ := by simp only [v₀, map_sum, map_smul]; exact Finset.sum_congr rfl fun k _ ↦ congrArg (φ v k • ·) (hbasis k)
    have hdiff : L (v - v₀) = Rmap (v - v₀) := by
      have hwN : v - v₀ ∈ N.val.toSubmodule := by rw [← Module.Grassmannian.ker_chartEquiv_apply _ N, LinearMap.mem_ker]; exact hv_ker
      have hact_ker : φ (adjoinRootAction E (v - v₀)) = 0 := by rw [← LinearMap.mem_ker, Module.Grassmannian.ker_chartEquiv_apply]; exact hstab hwN
      simp only [L, Rmap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hact_ker, hv_ker, map_zero]
    rw [map_sub, map_sub, hv₀, sub_left_inj] at hdiff; exact hdiff
  intro k; dsimp only [L, Rmap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]; rw [hx k]
  by_cases hk : k.val < r
  · rw [prodFinEquiv_symm_single_lt B hk, shiftOp_single_fst, show x k = (1 : B) ⊗ₜ[R] (AdjoinRoot.root E ^ k.val, 0) by simp [x, dpChartVec, hk]]
    simp only [adjoinRootAction, LinearMap.baseChange_tmul, algActionEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_comp, ← pow_succ']
    by_cases hk1 : k.val + 1 < r
    · let k' : Fin (r + s) := ⟨k.val + 1, by omega⟩
      rw [show (1 : B) ⊗ₜ[R] (AdjoinRoot.root E ^ (k.val + 1), (0 : Module.Dual R (AdjoinRoot E))) = x k' by simp [x, dpChartVec, k', hk1],
        hx k', prodFinEquiv_symm_single_lt B hk1]; simp [hk1]; rfl
    · rw [show k.val + 1 = r by omega]; simp; rfl
  · rw [prodFinEquiv_symm_single_ge B hk, shiftOp_single_snd,
      show x k = (1 : B) ⊗ₜ[R] (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ (k.val - r))) by simp [x, dpChartVec, hk]]
    simp only [adjoinRootAction, LinearMap.baseChange_tmul, algActionEnd, LinearMap.coe_mk, AddHom.coe_mk, mul_zero, dualizingFormB_comp_lmul, ← pow_succ']
    by_cases hk1 : k.val + 1 < r + s
    · let k' : Fin (r + s) := ⟨k.val + 1, hk1⟩; have hk1_ge : ¬ k'.val < r := by dsimp [k']; omega
      rw [show (1 : B) ⊗ₜ[R] ((0 : AdjoinRoot E), dualizingFormB hE hdeg (AdjoinRoot.root E ^ (k.val - r + 1))) = x k' by
          simp [x, dpChartVec, hk1_ge, show k'.val - r = k.val - r + 1 by dsimp [k']; omega],
        hx k', prodFinEquiv_symm_single_ge B hk1_ge]; simp [show k.val - r + 1 < s by omega]
      congr 1; exact Fin.ext (by dsimp [k']; omega)
    · rw [show k.val - r + 1 = s by omega]; simp; rfl

private theorem aeval_intertwine {B V W : Type u} [CommRing B] [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]
    (ψ : V →ₗ[B] W) (T₁ : Module.End B V) (T₂ : Module.End B W) (h : ∀ v, ψ (T₁ v) = T₂ (ψ v)) (p : Polynomial B) (v : V) :
    ψ (Polynomial.aeval T₁ p v) = Polynomial.aeval T₂ p (ψ v) := by
  have hpow : ∀ n w, ψ ((T₁ ^ n) w) = (T₂ ^ n) (ψ w) := fun n ↦ by
    induction n with | zero => intro w; simp | succ n ih => intro w; rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, h, ih]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n t =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_C, Polynomial.aeval_C,
      Polynomial.aeval_X, Polynomial.aeval_X, mul_apply_eq_comp, mul_apply_eq_comp, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul, hpow n v]

private theorem aeval_mem_of_invt {B V : Type u} [CommRing B] [AddCommGroup V] [Module B V]
    (S : Submodule B V) (T : Module.End B V) (hT : ∀ v ∈ S, T v ∈ S) (p : Polynomial B) {v : V} (hv : v ∈ S) : Polynomial.aeval T p v ∈ S := by
  have hpow : ∀ n : ℕ, (T ^ n) v ∈ S := fun n ↦ by induction n with | zero => simpa using hv | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hT _ ih
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add, LinearMap.add_apply] using S.add_mem hp hq
  | monomial n t =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, mul_apply_eq_comp, Module.algebraMap_end_apply]
    exact S.smul_mem t (hpow n)

private theorem chartEquiv_e₀ {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {E : Polynomial R} {r s : ℕ} (hE : E.Monic) (hdeg : E.natDegree = r + s)
    (N : Module.Grassmannian.chart B (fun i ↦ (1 : B) ⊗ₜ[R] dpChartVec hE hdeg r s rfl i)) :
    (prodFinEquiv B r s).symm ((Module.Grassmannian.chartEquiv B _ N).val ((1 : B) ⊗ₜ[R] (1, 0))) =
      chartGen₁ (fun j : Fin s ↦ (Module.Grassmannian.chartEquiv B _ N).val ((1 : B) ⊗ₜ[R] (AdjoinRoot.root E ^ r, 0)) ⟨r + j.val, by omega⟩) := by
  by_cases hr : 0 < r
  · rw [show (1 : B) ⊗ₜ[R] ((1 : AdjoinRoot E), (0 : Module.Dual R (AdjoinRoot E))) = (1 : B) ⊗ₜ[R] dpChartVec hE hdeg r s rfl ⟨0, by omega⟩ by simp [dpChartVec, hr],
      Module.Grassmannian.chartEquiv_apply_apply_self, prodFinEquiv_symm_single_lt B (by dsimp; omega)]; simp [chartGen₁, hr]
  · obtain rfl : r = 0 := by omega
    ext i <;> [exact Fin.elim0 i; simp [chartGen₁, prodFinEquiv]]

private theorem chartEquiv_f₀ {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {E : Polynomial R} {r s : ℕ} (hE : E.Monic) (hdeg : E.natDegree = r + s)
    (N : Module.Grassmannian.chart B (fun i ↦ (1 : B) ⊗ₜ[R] dpChartVec hE hdeg r s rfl i)) :
    (prodFinEquiv B r s).symm ((Module.Grassmannian.chartEquiv B _ N).val ((1 : B) ⊗ₜ[R] (0, dualizingFormB hE hdeg 1))) =
      chartGen₂ (fun i : Fin r ↦ (Module.Grassmannian.chartEquiv B _ N).val ((1 : B) ⊗ₜ[R] (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ s))) ⟨i.val, by omega⟩) := by
  by_cases hs : 0 < s
  · rw [show (1 : B) ⊗ₜ[R] ((0 : AdjoinRoot E), dualizingFormB hE hdeg 1) = (1 : B) ⊗ₜ[R] dpChartVec hE hdeg r s rfl ⟨r, by omega⟩ by simp [dpChartVec],
      Module.Grassmannian.chartEquiv_apply_apply_self, prodFinEquiv_symm_single_ge B (by dsimp; omega)]; simp [chartGen₂, hs]
  · obtain rfl : s = 0 := by omega
    ext i <;> [simp [chartGen₂, prodFinEquiv]; exact Fin.elim0 i]

private theorem shiftOp_pow_chartGen₁ {B : Type u} [CommRing B] {r s : ℕ} (a : Fin r → B) (c : Fin s → B) (b : Fin s → B) (d : Fin r → B) :
    (∀ (k : ℕ) (hk : k < r), (shiftOp a c b d ^ k) (chartGen₁ b) = (Pi.single ⟨k, hk⟩ 1, 0)) ∧ (shiftOp a c b d ^ r) (chartGen₁ b) = (a, b) := by
  have hlt : ∀ (k : ℕ) (hk : k < r), (shiftOp a c b d ^ k) (chartGen₁ b) = (Pi.single ⟨k, hk⟩ 1, 0) := fun k ↦ by
    induction k with | zero => intro hk; simp [chartGen₁, hk] | succ k ih => intro hk; rw [pow_succ', mul_apply_eq_comp, ih (by omega), shiftOp_single_fst]; simp [hk]
  refine ⟨hlt, ?_⟩
  by_cases hr : 0 < r
  · rw [show shiftOp a c b d ^ r = shiftOp a c b d * shiftOp a c b d ^ (r - 1) from by rw [← pow_succ', Nat.sub_add_cancel hr],
      mul_apply_eq_comp, hlt (r - 1) (by omega), shiftOp_single_fst]; simp [show ¬ (r - 1 + 1 < r) by omega]
  · obtain rfl : r = 0 := by omega
    ext i <;> [exact Fin.elim0 i; simp [chartGen₁]]

private theorem shiftOp_pow_chartGen₂ {B : Type u} [CommRing B] {r s : ℕ} (a : Fin r → B) (c : Fin s → B) (b : Fin s → B) (d : Fin r → B) :
    (∀ (k : ℕ) (hk : k < s), (shiftOp a c b d ^ k) (chartGen₂ d) = (0, Pi.single ⟨k, hk⟩ 1)) ∧ (shiftOp a c b d ^ s) (chartGen₂ d) = (d, c) := by
  have hlt : ∀ (k : ℕ) (hk : k < s), (shiftOp a c b d ^ k) (chartGen₂ d) = (0, Pi.single ⟨k, hk⟩ 1) := fun k ↦ by
    induction k with | zero => intro hk; simp [chartGen₂, hk] | succ k ih => intro hk; rw [pow_succ', mul_apply_eq_comp, ih (by omega), shiftOp_single_snd]; simp [hk]
  refine ⟨hlt, ?_⟩
  by_cases hs : 0 < s
  · rw [show shiftOp a c b d ^ s = shiftOp a c b d * shiftOp a c b d ^ (s - 1) from by rw [← pow_succ', Nat.sub_add_cancel hs],
      mul_apply_eq_comp, hlt (s - 1) (by omega), shiftOp_single_snd]; simp [show ¬ (s - 1 + 1 < s) by omega]
  · obtain rfl : s = 0 := by omega
    ext i <;> [simp [chartGen₂]; exact Fin.elim0 i]

private theorem prodDualBaseChangeEquiv_aeval {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {E : Polynomial R} {e : ℕ} (hE : E.Monic) (hdeg : E.natDegree = e) (p : Polynomial B) (v : B ⊗[R] (AdjoinRoot E × Module.Dual R (AdjoinRoot E))) :
    prodDualBaseChangeEquiv (B := B) hE hdeg (Polynomial.aeval (adjoinRootAction E) p v) =
      (Polynomial.aeval ((1 : B) ⊗ₜ[R] AdjoinRoot.root E) p * (prodDualBaseChangeEquiv (B := B) hE hdeg v).1,
        Polynomial.aeval ((1 : B) ⊗ₜ[R] AdjoinRoot.root E) p * (prodDualBaseChangeEquiv (B := B) hE hdeg v).2) := by
  have hdual (f : Module.Dual R (AdjoinRoot E)) : (dualEquiv hE hdeg).symm (f.comp (Algebra.lmul R (AdjoinRoot E) (AdjoinRoot.root E))) = AdjoinRoot.root E * (dualEquiv hE hdeg).symm f := by
    apply (dualEquiv hE hdeg).injective; rw [(dualEquiv hE hdeg).apply_symm_apply]; ext z
    have h := LinearMap.congr_fun ((dualEquiv hE hdeg).apply_symm_apply f) (AdjoinRoot.root E * z)
    change dualizingForm hE hdeg ((dualEquiv hE hdeg).symm f * (AdjoinRoot.root E * z)) = f (AdjoinRoot.root E * z) at h
    change f (AdjoinRoot.root E * z) = dualizingForm hE hdeg ((AdjoinRoot.root E * (dualEquiv hE hdeg).symm f) * z)
    rw [mul_comm (AdjoinRoot.root E) ((dualEquiv hE hdeg).symm f), mul_assoc, h]
  let π_B : B ⊗[R] AdjoinRoot E := (1 : B) ⊗ₜ[R] AdjoinRoot.root E
  have hact (w) : prodDualBaseChangeEquiv (B := B) hE hdeg (adjoinRootAction E w) = (π_B * (prodDualBaseChangeEquiv (B := B) hE hdeg w).1, π_B * (prodDualBaseChangeEquiv (B := B) hE hdeg w).2) := by
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ ih₁ ih₂ => simp only [map_add, Prod.fst_add, Prod.snd_add, mul_add, Prod.mk_add_mk, ih₁, ih₂]
    | tmul b xf =>
      rcases xf with ⟨x, f⟩
      simp only [adjoinRootAction, LinearMap.baseChange_tmul, algActionEnd, LinearMap.coe_mk, AddHom.coe_mk, prodDualBaseChangeEquiv,
        LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, TensorProduct.prodRight_tmul,
        hdual, π_B, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hpow (n : ℕ) (w) : prodDualBaseChangeEquiv (B := B) hE hdeg ((adjoinRootAction E ^ n) w) = (π_B ^ n * (prodDualBaseChangeEquiv (B := B) hE hdeg w).1, π_B ^ n * (prodDualBaseChangeEquiv (B := B) hE hdeg w).2) := by
    induction n with | zero => simp | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, hact, ih, mul_assoc, mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, add_mul, Prod.mk_add_mk, hp, hq]
  | monomial n t =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_X,
      mul_apply_eq_comp, Module.algebraMap_end_apply, map_smul, hpow n v, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Prod.smul_mk, smul_mul_assoc, smul_mul_assoc]

private theorem baseChangeAdjoinRootEquiv_symm_mk {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] (E : Polynomial R) (p : Polynomial B) :
    (baseChangeAdjoinRootEquiv E).symm (AdjoinRoot.mk (E.map (algebraMap R B)) p) = Polynomial.aeval ((1 : B) ⊗ₜ[R] AdjoinRoot.root E) p := by
  rw [AlgEquiv.symm_apply_eq]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n t =>
    have hroot : baseChangeAdjoinRootEquiv E ((1 : B) ⊗ₜ[R] AdjoinRoot.root E) = AdjoinRoot.root (E.map (algebraMap R B)) := by
      rw [baseChangeAdjoinRootEquiv, AlgEquiv.trans_apply, AdjoinRoot.tensorAlgEquiv_root, AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      Polynomial.aeval_C, Polynomial.aeval_X, hroot, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, Algebra.smul_def]; simp

private theorem degree_sum_C_mul_X_pow_lt {B : Type u} [CommRing B] {n : ℕ} (v : Fin n → B) :
    (∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)).degree < (n : WithBot ℕ) :=
  (Polynomial.degree_sum_le _ _).trans_lt <| (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ ↦
    (Polynomial.degree_C_mul_X_pow_le i.val (v i)).trans_lt (Nat.cast_lt.mpr i.isLt)

/-- Conversely, for any `DPPoint` in the `(r, s)`-chart, the coordinates `(a, c, b, d)` extracted
from `chartEquiv` satisfy `P₁ P₂ - Q₁ Q₂ = E.map (algebraMap R B)`. -/
theorem polyEq_of_dpPointIdeal_eq_bot {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {E : Polynomial R} {r s : ℕ} (hE : E.Monic) (hdeg : E.natDegree = r + s)
    (N : Module.Grassmannian.chart B (fun i ↦ (1 : B) ⊗ₜ[R] dpChartVec hE hdeg r s rfl i))
    (hdp : dpPointIdeal N.val = ⊥) :
    let φ := (Module.Grassmannian.chartEquiv B _ N).val
    let a : Fin r → B := fun i ↦ φ ((1 : B) ⊗ₜ[R] (AdjoinRoot.root E ^ r, 0)) ⟨i.val, by omega⟩
    let b : Fin s → B := fun j ↦ φ ((1 : B) ⊗ₜ[R] (AdjoinRoot.root E ^ r, 0)) ⟨r + j.val, by omega⟩
    let d : Fin r → B := fun i ↦
      φ ((1 : B) ⊗ₜ[R] (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ s))) ⟨i.val, by omega⟩
    let c : Fin s → B := fun j ↦
      φ ((1 : B) ⊗ₜ[R] (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ s))) ⟨r + j.val, by omega⟩
    (Polynomial.X ^ r - ∑ i : Fin r, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)) *
      (Polynomial.X ^ s - ∑ j : Fin s, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) -
    (∑ j : Fin s, Polynomial.C (b j) * Polynomial.X ^ (j : ℕ)) *
      (∑ i : Fin r, Polynomial.C (d i) * Polynomial.X ^ (i : ℕ)) =
    E.map (algebraMap R B) := by
  intro φ a b d c
  rcases subsingleton_or_nontrivial B with hB | hB; · exact Subsingleton.elim _ _
  by_cases hrs : r + s = 0
  · obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := ⟨by omega, by omega⟩; simp [Polynomial.eq_one_of_monic_natDegree_zero hE hdeg]
  have hrs_pos : 0 < r + s := Nat.pos_of_ne_zero hrs
  let P₁ := Polynomial.X ^ r - ∑ i : Fin r, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)
  let P₂ := Polynomial.X ^ s - ∑ j : Fin s, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
  let Q₁ := ∑ j : Fin s, Polynomial.C (b j) * Polynomial.X ^ (j : ℕ)
  let Q₂ := ∑ i : Fin r, Polynomial.C (d i) * Polynomial.X ^ (i : ℕ)
  let E_B := E.map (algebraMap R B)
  let e₀ : B ⊗[R] (AdjoinRoot E × Module.Dual R (AdjoinRoot E)) := (1 : B) ⊗ₜ[R] (1, 0)
  let f₀ : B ⊗[R] (AdjoinRoot E × Module.Dual R (AdjoinRoot E)) := (1 : B) ⊗ₜ[R] (0, dualizingFormB hE hdeg 1)
  have hinter (p : Polynomial B) (v) : (prodFinEquiv B r s).symm (φ (Polynomial.aeval (adjoinRootAction E) p v)) =
      Polynomial.aeval (shiftOp a c b d) p ((prodFinEquiv B r s).symm (φ v)) :=
    aeval_intertwine ((prodFinEquiv B r s).symm.toLinearMap ∘ₗ φ) _ _ (chartEquiv_pi_mul_eq_shiftOp hE hdeg N hdp) p v
  have h1 := shiftOp_pow_chartGen₁ a c b d; have h2 := shiftOp_pow_chartGen₂ a c b d
  have hsum_fst (v : Fin r → B) : ∑ i : Fin r, v i • (shiftOp a c b d ^ (i : ℕ)) (chartGen₁ b) = (v, 0) := by
    simp_rw [fun i : Fin r ↦ show v i • (shiftOp a c b d ^ (i : ℕ)) (chartGen₁ b) = (v i • Pi.single i (1 : B), (0 : Fin s → B)) by rw [h1.1 i.val i.isLt, Prod.smul_mk, smul_zero]]
    ext k <;> [simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]; simp [Prod.snd_sum]]
  have hsum_snd (v : Fin s → B) : ∑ j : Fin s, v j • (shiftOp a c b d ^ (j : ℕ)) (chartGen₂ d) = (0, v) := by
    simp_rw [fun j : Fin s ↦ show v j • (shiftOp a c b d ^ (j : ℕ)) (chartGen₂ d) = ((0 : Fin r → B), v j • Pi.single j (1 : B)) by rw [h2.1 j.val j.isLt, Prod.smul_mk, smul_zero]]
    ext k <;> [simp [Prod.fst_sum]; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]]
  have haeval_C_pow (t : B) (k : ℕ) (w) : Polynomial.aeval (shiftOp a c b d) (Polynomial.C t * Polynomial.X ^ k) w = t • (shiftOp a c b d ^ k) w := by
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, mul_apply_eq_comp, Module.algebraMap_end_apply]
  let u₁ := Polynomial.aeval (adjoinRootAction E) P₁ e₀ - Polynomial.aeval (adjoinRootAction E) Q₁ f₀
  let u₂ := -Polynomial.aeval (adjoinRootAction E) Q₂ e₀ + Polynomial.aeval (adjoinRootAction E) P₂ f₀
  have hu₁ : u₁ ∈ N.val.toSubmodule := by
    rw [← Module.Grassmannian.ker_chartEquiv_apply _ N, LinearMap.mem_ker]; apply (prodFinEquiv B r s).symm.injective
    dsimp only [u₁]; rw [map_zero, map_sub, map_sub, hinter, hinter, chartEquiv_e₀, chartEquiv_f₀]
    change Polynomial.aeval (shiftOp a c b d) P₁ (chartGen₁ b) - Polynomial.aeval (shiftOp a c b d) Q₁ (chartGen₂ d) = 0
    simp only [P₁, Q₁, map_sub, map_pow, Polynomial.aeval_X, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, haeval_C_pow, h1.2, hsum_fst, hsum_snd]; simp
  have hu₂ : u₂ ∈ N.val.toSubmodule := by
    rw [← Module.Grassmannian.ker_chartEquiv_apply _ N, LinearMap.mem_ker]; apply (prodFinEquiv B r s).symm.injective
    dsimp only [u₂]; rw [map_zero, map_add, map_neg, map_add, map_neg, hinter, hinter, chartEquiv_e₀, chartEquiv_f₀]
    change -Polynomial.aeval (shiftOp a c b d) Q₂ (chartGen₁ b) + Polynomial.aeval (shiftOp a c b d) P₂ (chartGen₂ d) = 0
    simp only [P₂, Q₂, map_sub, map_pow, Polynomial.aeval_X, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, haeval_C_pow, h2.2, hsum_fst, hsum_snd]; simp
  have hstab_N := ((dpPointIdeal_eq_bot_iff N.val).mp hdp).2 (AdjoinRoot.root E); rw [Module.End.mem_invtSubmodule] at hstab_N
  obtain ⟨hiso, _⟩ := (dpPointIdeal_eq_bot_iff_prod hE hdeg N.val).mp hdp
  let e' := prodDualBaseChangeEquiv (B := B) hE hdeg; let π_B : B ⊗[R] AdjoinRoot E := (1 : B) ⊗ₜ[R] AdjoinRoot.root E
  have he₀' : e' e₀ = (1, 0) := by simp [e', e₀, prodDualBaseChangeEquiv, Algebra.TensorProduct.one_def]
  have hf₀' : e' f₀ = (0, 1) := by
    simp only [e', f₀, prodDualBaseChangeEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, TensorProduct.prodRight_tmul, TensorProduct.tmul_zero, Algebra.TensorProduct.one_def]
    erw [(dualEquiv hE hdeg).symm_apply_apply 1]
  have hu₁' : (Polynomial.aeval π_B P₁, -Polynomial.aeval π_B Q₁) ∈ N.val.toSubmodule.map e'.toLinearMap :=
    ⟨u₁, hu₁, by simp [u₁, e', π_B, prodDualBaseChangeEquiv_aeval, he₀', hf₀']⟩
  have hu₂'_eq : e' u₂ = (-Polynomial.aeval π_B Q₂, Polynomial.aeval π_B P₂) := by simp [u₂, e', π_B, prodDualBaseChangeEquiv_aeval, he₀', hf₀']
  have hpoly_zero : ∀ q : Polynomial B, ((P₁ * P₂ - Q₁ * Q₂) * q %ₘ E_B).coeff (r + s - 1) = 0 := fun q ↦ by
    have hq_eq : e' (Polynomial.aeval (adjoinRootAction E) q u₂) = (Polynomial.aeval π_B q * (-Polynomial.aeval π_B Q₂), Polynomial.aeval π_B q * Polynomial.aeval π_B P₂) := by
      have h := prodDualBaseChangeEquiv_aeval hE hdeg q u₂; change e' _ = _ at h; rw [h, hu₂'_eq]
    have hzero := hiso _ hu₁' _ ⟨_, aeval_mem_of_invt N.val.toSubmodule (adjoinRootAction E) hstab_N q hu₂, hq_eq⟩
    have hcalc : Polynomial.aeval π_B P₁ * (Polynomial.aeval π_B q * Polynomial.aeval π_B P₂) - Polynomial.aeval π_B q * (-Polynomial.aeval π_B Q₂) * -Polynomial.aeval π_B Q₁ =
        Polynomial.aeval π_B ((P₁ * P₂ - Q₁ * Q₂) * q) := by simp only [map_sub, map_mul]; ring
    rw [hcalc, ← baseChangeAdjoinRootEquiv_symm_mk, dualizingForm_baseChange_eq hE hdeg] at hzero; simpa [hrs_pos] using hzero
  have hE_B : E_B.Monic := hE.map (algebraMap R B); have hP₁ : P₁.Monic := Polynomial.monic_X_pow_sub (degree_sum_C_mul_X_pow_lt a); have hP₂ : P₂.Monic := Polynomial.monic_X_pow_sub (degree_sum_C_mul_X_pow_lt c)
  have hP_deg : (P₁ * P₂).degree = ((r + s : ℕ) : WithBot ℕ) := by
    have h1 : P₁.degree = r := by rw [Polynomial.degree_sub_eq_left_of_degree_lt (by simpa using degree_sum_C_mul_X_pow_lt a), Polynomial.degree_X_pow]
    have h2 : P₂.degree = s := by rw [Polynomial.degree_sub_eq_left_of_degree_lt (by simpa using degree_sum_C_mul_X_pow_lt c), Polynomial.degree_X_pow]
    rw [Polynomial.degree_mul' (by rw [hP₁.leadingCoeff, hP₂.leadingCoeff, one_mul]; exact one_ne_zero), h1, h2, Nat.cast_add]
  have hQ_deg : (Q₁ * Q₂).degree < ((r + s : ℕ) : WithBot ℕ) := by
    by_cases hQ₁0 : Q₁ = 0; · simp [hQ₁0]
    by_cases hQ₂0 : Q₂ = 0; · simp [hQ₂0]
    refine (Polynomial.degree_mul_le Q₁ Q₂).trans_lt ?_
    have h1 : Q₁.natDegree < s := by have h : Q₁.degree < s := degree_sum_C_mul_X_pow_lt b; rwa [Polynomial.degree_eq_natDegree hQ₁0, Nat.cast_lt] at h
    have h2 : Q₂.natDegree < r := by have h : Q₂.degree < r := degree_sum_C_mul_X_pow_lt d; rwa [Polynomial.degree_eq_natDegree hQ₂0, Nat.cast_lt] at h
    rw [Polynomial.degree_eq_natDegree hQ₁0, Polynomial.degree_eq_natDegree hQ₂0]; norm_cast; omega
  have hF_monic : (P₁ * P₂ - Q₁ * Q₂).Monic := (hP₁.mul hP₂).sub_of_left (hP_deg ▸ hQ_deg)
  have hF_deg : (P₁ * P₂ - Q₁ * Q₂).degree = ((r + s : ℕ) : WithBot ℕ) := by rw [Polynomial.degree_sub_eq_left_of_degree_lt (hP_deg ▸ hQ_deg), hP_deg]
  have hE_B_deg : E_B.degree = ((r + s : ℕ) : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree hE_B.ne_zero, (hE.natDegree_map (algebraMap R B)).trans hdeg]
  let Δ := P₁ * P₂ - Q₁ * Q₂ - E_B
  have hΔ_deg : Δ.degree < ((r + s : ℕ) : WithBot ℕ) := by rw [← hF_deg]; exact Polynomial.degree_sub_lt_left (hF_deg.trans hE_B_deg.symm) hF_monic.ne_zero (by rw [hF_monic.leadingCoeff, hE_B.leadingCoeff])
  by_contra hne; have hΔ_ne : Δ ≠ 0 := sub_ne_zero.mpr hne
  have hΔ_nat : Δ.natDegree < r + s := by rwa [Polynomial.degree_eq_natDegree hΔ_ne, Nat.cast_lt] at hΔ_deg
  let q : Polynomial B := Polynomial.X ^ (r + s - 1 - Δ.natDegree)
  have hq_deg : (Δ * q).degree < E_B.degree := by refine (Polynomial.degree_mul_le Δ q).trans_lt ?_; rw [Polynomial.degree_eq_natDegree hΔ_ne, Polynomial.degree_X_pow, hE_B_deg]; norm_cast; omega
  have hmod : (P₁ * P₂ - Q₁ * Q₂) * q %ₘ E_B = Δ * q := by
    rw [show (P₁ * P₂ - Q₁ * Q₂) * q = Δ * q + E_B * q by dsimp [Δ]; ring, Polynomial.add_modByMonic,
      (Polynomial.modByMonic_eq_zero_iff_dvd hE_B).mpr (dvd_mul_right E_B q), add_zero]
    exact (Polynomial.modByMonic_eq_self_iff hE_B).mpr hq_deg
  have hcoeff : ((P₁ * P₂ - Q₁ * Q₂) * q %ₘ E_B).coeff (r + s - 1) = Δ.leadingCoeff := by
    rw [hmod, show r + s - 1 = Δ.natDegree + (r + s - 1 - Δ.natDegree) by omega, Polynomial.coeff_mul_X_pow, Polynomial.leadingCoeff]
  rw [hpoly_zero q] at hcoeff; exact Polynomial.leadingCoeff_ne_zero.mpr hΔ_ne hcoeff.symm

/-- Uniqueness: two `DPPoint`s in the `(r, s)`-chart with the same extracted coordinates
`(a, b, d, c)` are equal. -/
theorem chartPoint_eq_of_dpPointIdeal_eq_bot {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {E : Polynomial R} {r s : ℕ} (hE : E.Monic) (hdeg : E.natDegree = r + s)
    (N₁ N₂ : Module.Grassmannian.chart B (fun i ↦ (1 : B) ⊗ₜ[R] dpChartVec hE hdeg r s rfl i))
    (hdp₁ : dpPointIdeal N₁.val = ⊥) (hdp₂ : dpPointIdeal N₂.val = ⊥)
    (h₁ : (Module.Grassmannian.chartEquiv B _ N₁).val ((1 : B) ⊗ₜ[R] (AdjoinRoot.root E ^ r, 0)) =
      (Module.Grassmannian.chartEquiv B _ N₂).val ((1 : B) ⊗ₜ[R] (AdjoinRoot.root E ^ r, 0)))
    (h₂ : (Module.Grassmannian.chartEquiv B _ N₁).val ((1 : B) ⊗ₜ[R] (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ s))) =
      (Module.Grassmannian.chartEquiv B _ N₂).val ((1 : B) ⊗ₜ[R] (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ s)))) :
    N₁ = N₂ := by
  let φ₁ := (Module.Grassmannian.chartEquiv B _ N₁).val; let φ₂ := (Module.Grassmannian.chartEquiv B _ N₂).val
  have heq_e₀ : φ₁ ((1 : B) ⊗ₜ[R] (1, 0)) = φ₂ ((1 : B) ⊗ₜ[R] (1, 0)) := by apply (prodFinEquiv B r s).symm.injective; rw [chartEquiv_e₀ hE hdeg N₁, chartEquiv_e₀ hE hdeg N₂]; simp_rw [congrFun h₁]
  have heq_f₀ : φ₁ ((1 : B) ⊗ₜ[R] (0, dualizingFormB hE hdeg 1)) = φ₂ ((1 : B) ⊗ₜ[R] (0, dualizingFormB hE hdeg 1)) := by apply (prodFinEquiv B r s).symm.injective; rw [chartEquiv_f₀ hE hdeg N₁, chartEquiv_f₀ hE hdeg N₂]; simp_rw [congrFun h₂]
  have hpow : ∀ (n : ℕ) v, φ₁ v = φ₂ v → φ₁ ((adjoinRootAction E ^ n) v) = φ₂ ((adjoinRootAction E ^ n) v) := fun n ↦ by
    induction n with | zero => intro v hv; simpa using hv | succ n ih =>
      intro v hv; rw [pow_succ', mul_apply_eq_comp]; apply (prodFinEquiv B r s).symm.injective
      rw [chartEquiv_pi_mul_eq_shiftOp hE hdeg N₁ hdp₁, chartEquiv_pi_mul_eq_shiftOp hE hdeg N₂ hdp₂, ih v hv]; simp_rw [congrFun h₁, congrFun h₂]; rfl
  have hspan (w₀ : AdjoinRoot E × Module.Dual R (AdjoinRoot E)) (hw₀ : φ₁ ((1 : B) ⊗ₜ[R] w₀) = φ₂ ((1 : B) ⊗ₜ[R] w₀))
      (f : AdjoinRoot E →ₗ[R] AdjoinRoot E × Module.Dual R (AdjoinRoot E)) (hf : ∀ n : ℕ, (adjoinRootAction E ^ n) ((1 : B) ⊗ₜ[R] w₀) = (1 : B) ⊗ₜ[R] f (AdjoinRoot.root E ^ n)) :
      ∀ x : AdjoinRoot E, φ₁ ((1 : B) ⊗ₜ[R] f x) = φ₂ ((1 : B) ⊗ₜ[R] f x) := fun x ↦ by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, TensorProduct.tmul_add, hp, hq]
    | monomial n r =>
      have hmk : AdjoinRoot.mk E (Polynomial.monomial n r) = r • AdjoinRoot.root E ^ n := by rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]; rfl
      have hsmul : (1 : B) ⊗ₜ[R] f (r • AdjoinRoot.root E ^ n) = algebraMap R B r • ((adjoinRootAction E ^ n) ((1 : B) ⊗ₜ[R] w₀)) := by
        rw [hf n, map_smul, TensorProduct.smul_tmul', show (algebraMap R B r • (1 : B)) = r • (1 : B) by rw [smul_eq_mul, Algebra.smul_def], TensorProduct.smul_tmul]
      rw [hmk, hsmul, map_smul, map_smul, hpow n _ hw₀]
  have heq_left := hspan (1, 0) heq_e₀ (LinearMap.inl R _ _) (adjoinRootAction_pow_e₀ E)
  have heq_right := hspan (0, dualizingFormB hE hdeg 1) heq_f₀ ((LinearMap.inr R _ _).comp (dualizingFormB hE hdeg)) (adjoinRootAction_pow_f₀ hE hdeg)
  have hφ : φ₁ = φ₂ := LinearMap.ext fun v ↦ by
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | tmul b xf =>
      rcases xf with ⟨x, f⟩; obtain ⟨y, rfl⟩ := (bijective_dualizingFormB hE hdeg).2 f
      have hd : b ⊗ₜ[R] (x, dualizingFormB hE hdeg y) = b • ((1 : B) ⊗ₜ[R] (x, 0) + (1 : B) ⊗ₜ[R] (0, dualizingFormB hE hdeg y)) := by
        rw [← TensorProduct.tmul_add, Prod.mk_add_mk, add_zero, zero_add, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hd, map_smul, map_smul, map_add, map_add]
      change b • (φ₁ ((1 : B) ⊗ₜ[R] LinearMap.inl R _ _ x) + φ₁ ((1 : B) ⊗ₜ[R] ((LinearMap.inr R _ _).comp (dualizingFormB hE hdeg)) y)) =
        b • (φ₂ ((1 : B) ⊗ₜ[R] LinearMap.inl R _ _ x) + φ₂ ((1 : B) ⊗ₜ[R] ((LinearMap.inr R _ _).comp (dualizingFormB hE hdeg)) y))
      rw [heq_left x, heq_right y]
  exact (Module.Grassmannian.chartEquiv B _).injective (Subtype.ext hφ)

end Lib.HilbertModularForms.Geometry.DelignePappas
