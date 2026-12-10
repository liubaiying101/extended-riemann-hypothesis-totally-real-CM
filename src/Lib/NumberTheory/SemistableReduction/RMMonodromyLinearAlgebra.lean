module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Etale.Field
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Linear Algebra for Real Multiplication Monodromy Operators

* `exists_pi_fields_equiv`: `ℚ_[ℓ] ⊗[ℚ] F` splits as a finite product of finite extensions of `ℚ_[ℓ]`.
* `nilpotent_sq_eq_zero_of_finrank_eq_two`, `exists_ker_frob_sq_eigenvalue_of_dim_two`: 2-dim block
  analysis for nilpotent `N` and Frobenius `Φ` with `Φ ∘ₗ N = q • (N ∘ₗ Φ)` and `det Φ = q`.
* `exists_trace_form_of_alternating_balanced`, `det_eq_of_alternating_balanced`: trace-form lift
  of an alternating nondegenerate balanced `ℚ_[ℓ]`-pairing and determinant recovery `det Φ = q`.
* `rm_monodromy_nilpotent_sq_and_frob_sq_eigenvalue`: global theorem over `ℚ_[ℓ] ⊗[ℚ] F`.
* `exists_lattice_mem_ker_frob_sq_eq`: clearing `ℤ_[ℓ]`-denominators into an integral lattice `T`.
-/

@[expose] public section

open scoped TensorProduct

namespace Lib.NumberTheory.SemistableReduction

universe u

/-- `ℚ_[ℓ] ⊗[ℚ] F` splits as a `ℚ_[ℓ]`-algebra into a finite product of finite extensions of `ℚ_[ℓ]`. -/
theorem exists_pi_fields_equiv (F : Type u) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (m : ℕ) (K : Fin m → Type u) (_ : ∀ i, Field (K i))
      (_ : ∀ i, Algebra ℚ_[ℓ] (K i)) (_ : ∀ i, FiniteDimensional ℚ_[ℓ] (K i)),
      Nonempty ((ℚ_[ℓ] ⊗[ℚ] F) ≃ₐ[ℚ_[ℓ]] ∀ i, K i) := by
  have : Algebra.Etale ℚ F :=
    ⟨Algebra.FormallyEtale.of_isSeparable ℚ F, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  obtain ⟨I, hI, Ai, hF, hA, e, hfin⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℚ] F)).mp inferInstance
  obtain ⟨m, ⟨eI⟩⟩ := Finite.exists_equiv_fin I
  exact ⟨m, fun j ↦ Ai (eI.symm j), fun j ↦ hF (eI.symm j), fun j ↦ hA (eI.symm j),
    fun j ↦ (hfin (eI.symm j)).1, ⟨e.trans (AlgEquiv.piCongrLeft' ℚ_[ℓ] Ai eI)⟩⟩

/-- Every nilpotent endomorphism of a 2-dimensional vector space satisfies `N ∘ₗ N = 0`. -/
theorem nilpotent_sq_eq_zero_of_finrank_eq_two {L W : Type*} [Field L] [AddCommGroup W]
    [Module L W] (hdim : Module.finrank L W = 2) {N : Module.End L W} (hN : IsNilpotent N) :
    N ∘ₗ N = 0 := by
  classical
  have : FiniteDimensional L W := Module.finite_of_finrank_pos (by omega)
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v : W, N (N v) ≠ 0 := not_forall.mp fun h ↦ hne (LinearMap.ext h)
  obtain ⟨k, hk⟩ := hN
  have hex : ∃ n : ℕ, (N ^ n) v = 0 := ⟨k, by rw [hk]; rfl⟩
  let n := Nat.find hex
  have hn0 : (N ^ n) v = 0 := Nat.find_spec hex
  have hadd (r s : ℕ) : (N ^ r) ((N ^ s) v) = (N ^ (r + s)) v := by
    rw [← mul_apply_eq_comp, ← pow_add]
  have hpow0 (j : ℕ) (hj : n ≤ j) : (N ^ j) v = 0 := by
    rw [← Nat.sub_add_cancel hj, ← hadd, hn0, map_zero]
  have hge3 : 3 ≤ n := by by_contra hlt; exact hv (by simpa [pow_two] using hpow0 2 (by omega))
  have hn1 : (N ^ (n - 1)) v ≠ 0 := Nat.find_min hex (by omega)
  have hli : LinearIndependent L ![v, N v, (N ^ 2) v] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum : c 0 • v + c 1 • N v + c 2 • (N ^ 2) v = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    have h1 (r : ℕ) : (N ^ r) (N v) = (N ^ (r + 1)) v := by simpa [pow_one] using hadd r 1
    have hc0 : c 0 = 0 := by
      have h := congrArg (N ^ (n - 1)) hsum
      simp only [map_add, map_smul, map_zero, h1, hadd, hpow0 _ (by omega : n ≤ n - 1 + 1),
        hpow0 _ (by omega : n ≤ n - 1 + 2), smul_zero, add_zero] at h
      exact (smul_eq_zero.mp h).resolve_right hn1
    have hc1 : c 1 = 0 := by
      have h := congrArg (N ^ (n - 2)) hsum
      simp only [hc0, zero_smul, zero_add, map_add, map_smul, map_zero, h1, hadd,
        show n - 2 + 1 = n - 1 by omega, hpow0 _ (by omega : n ≤ n - 2 + 2), smul_zero, add_zero] at h
      exact (smul_eq_zero.mp h).resolve_right hn1
    have hc2 : c 2 = 0 := by
      have h := congrArg (N ^ (n - 3)) hsum
      simp only [hc0, hc1, zero_smul, zero_add, map_smul, map_zero, hadd,
        show n - 3 + 2 = n - 1 by omega] at h
      exact (smul_eq_zero.mp h).resolve_right hn1
    intro i; fin_cases i <;> assumption
  have := hli.fintype_card_le_finrank; simp [hdim] at this

/-- On a 2-dim vector space over a char-0 field, if `N ≠ 0` is nilpotent, `Φ ∘ₗ N = q • (N ∘ₗ Φ)`
(`q > 0`), and `det Φ = q`, then `∃ w ≠ 0` with `N w = 0` and `Φ (Φ w) = q² • w`. -/
theorem exists_ker_frob_sq_eigenvalue_of_dim_two {L W : Type*} [Field L] [CharZero L]
    [AddCommGroup W] [Module L W] (hdim : Module.finrank L W = 2)
    {N Φ : Module.End L W} {q : ℕ} (hq : 0 < q)
    (hN : IsNilpotent N) (hN0 : N ≠ 0)
    (hrel : Φ ∘ₗ N = (q : L) • (N ∘ₗ Φ)) (hdet : LinearMap.det Φ = (q : L)) :
    ∃ w : W, w ≠ 0 ∧ N w = 0 ∧ Φ (Φ w) = ((q : L) ^ 2) • w := by
  have : FiniteDimensional L W := Module.finite_of_finrank_pos (by omega)
  have hN2 : N ∘ₗ N = 0 := nilpotent_sq_eq_zero_of_finrank_eq_two hdim hN
  obtain ⟨v, hv⟩ : ∃ v : W, N v ≠ 0 := not_forall.mp fun h ↦ hN0 (LinearMap.ext h)
  let w : W := N v
  have hNw : N w = 0 := LinearMap.congr_fun hN2 v
  have hli : LinearIndependent L ![w, v] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum : c 0 • w + c 1 • v = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc1 : c 1 = 0 := by
      have h := congrArg N hsum
      simp only [map_add, map_smul, map_zero, hNw, smul_zero, zero_add] at h
      exact (smul_eq_zero.mp h).resolve_right hv
    have hc0 : c 0 = 0 := (smul_eq_zero.mp (by simpa [hc1] using hsum)).resolve_right hv
    intro i; fin_cases i <;> assumption
  let b : Module.Basis (Fin 2) L W :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdim])
  have hb0 : b 0 = w := by simp [b]
  have hb1 : b 1 = v := by simp [b]
  have hNΦw : N (Φ w) = 0 := by
    have h := LinearMap.congr_fun hrel w
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, hNw, map_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr hq.ne')
  let α : L := b.repr (Φ w) 0
  let β : L := b.repr (Φ v) 0
  let α' : L := b.repr (Φ v) 1
  have hΦw_eq : Φ w = α • w + b.repr (Φ w) 1 • v := by
    conv_lhs => rw [← b.sum_repr (Φ w), Fin.sum_univ_two, hb0, hb1]
  have hγ : b.repr (Φ w) 1 = 0 := by
    have h := congrArg N hΦw_eq
    simp only [hNΦw, map_add, map_smul, hNw, smul_zero, zero_add] at h
    exact (smul_eq_zero.mp h.symm).resolve_right hv
  have hΦw : Φ w = α • w := by rw [hΦw_eq, hγ, zero_smul, add_zero]
  have hΦv : Φ v = β • w + α' • v := by
    conv_lhs => rw [← b.sum_repr (Φ v), Fin.sum_univ_two, hb0, hb1]
  have hα : α = (q : L) * α' := by
    have h := LinearMap.congr_fun hrel v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, hΦv, map_add, map_smul, hNw,
      smul_zero, zero_add] at h
    change Φ w = (q : L) • (α' • w) at h
    rw [hΦw, smul_smul] at h
    exact smul_left_injective L hv h
  have hdet_eq : α * α' = (q : L) := by
    rw [← hdet, ← LinearMap.det_toMatrix b Φ, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hb0, hb1, α, α', hγ]
  have hα_sq : α ^ 2 = (q : L) ^ 2 := by
    calc α ^ 2 = α * ((q : L) * α') := by rw [sq, ← hα]
      _ = (q : L) * (α * α') := by ring
      _ = (q : L) ^ 2 := by rw [hdet_eq, sq]
  exact ⟨w, hv, hNw, by rw [hΦw, map_smul, hΦw, smul_smul, ← sq, hα_sq]⟩

/-- Lifting an alternating, nondegenerate, `L`-balanced, `c`-scaled `K`-bilinear form along a
finite char-0 extension `L / K` yields an alternating, nondegenerate `L`-bilinear form `ψ` whose
trace recovers `e` and which is scaled by `algebraMap K L c`. -/
theorem exists_trace_form_of_alternating_balanced {K L W : Type*} [Field K] [CharZero K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [AddCommGroup W] [Module K W] [Module L W]
    [IsScalarTower K L W] {Φ : Module.End L W} {c : K}
    (e : W →ₗ[K] W →ₗ[K] K)
    (halt : ∀ x, e x x = 0)
    (hnondeg : ∀ x, (∀ y, e x y = 0) → x = 0)
    (hbal : ∀ (a : L) x y, e (a • x) y = e x (a • y))
    (hΦ : ∀ x y, e (Φ x) (Φ y) = c • e x y) :
    ∃ ψ : W →ₗ[L] W →ₗ[L] L, ψ.IsAlt ∧ ψ.SeparatingLeft ∧
      (∀ x y, e x y = Algebra.trace K L (ψ x y)) ∧
      (∀ x y, ψ (Φ x) (Φ y) = algebraMap K L c • ψ x y) := by
  have : Algebra.IsSeparable K L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have htr : (Algebra.traceForm K L).Nondegenerate := traceForm_nondegenerate K L
  let D : L ≃ₗ[K] Module.Dual K L := (Algebra.traceForm K L).toDual htr
  let f (x y : W) : Module.Dual K L :=
    { toFun := fun a ↦ e (a • x) y
      map_add' := fun a b ↦ by rw [add_smul, map_add, LinearMap.add_apply]
      map_smul' := fun r a ↦ by rw [smul_assoc, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  let g (x y : W) : L := D.symm (f x y)
  have hg_spec (x y : W) (a : L) : Algebra.trace K L (g x y * a) = e (a • x) y := by
    simpa only [g, D, f, Algebra.traceForm_apply, LinearMap.coe_mk, AddHom.coe_mk] using
      LinearMap.BilinForm.apply_toDual_symm_apply (hB := htr) (f x y) a
  have htr_inj {u v : L} (h : ∀ a : L, Algebra.trace K L (u * a) = Algebra.trace K L (v * a)) :
      u = v :=
    D.injective (LinearMap.ext fun a ↦ by
      simpa only [D, LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply] using h a)
  let ψ : W →ₗ[L] W →ₗ[L] L :=
    { toFun := fun x ↦
        { toFun := fun y ↦ g x y
          map_add' := fun y₁ y₂ ↦ htr_inj fun a ↦ by
            rw [add_mul, map_add, hg_spec, hg_spec, hg_spec, map_add]
          map_smul' := fun r y ↦ htr_inj fun a ↦ by
            rw [RingHom.id_apply, smul_eq_mul, hg_spec, ← hbal r, ← mul_smul, ← hg_spec,
              mul_left_comm, mul_assoc] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ htr_inj fun a ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_mul, map_add,
          hg_spec, smul_add]
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ htr_inj fun a ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          smul_eq_mul]
        rw [mul_comm r (g x y), mul_assoc, hg_spec, hg_spec, mul_smul, smul_comm] }
  have hψ_trace (x y : W) : e x y = Algebra.trace K L (ψ x y) := by
    simpa [ψ] using (hg_spec x y 1).symm
  refine ⟨ψ, fun x ↦ htr_inj fun a ↦ ?_,
    fun x hx ↦ hnondeg x fun y ↦ by rw [hψ_trace, hx y, map_zero], hψ_trace,
    fun x y ↦ htr_inj fun a ↦ ?_⟩
  · rw [zero_mul, map_zero]; change Algebra.trace K L (g x x * a) = 0; rw [hg_spec]
    have h := halt (a • x + x)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero, ← hbal a x x] at h
    exact (mul_eq_zero.mp (by rw [two_mul]; exact h : (2 : K) * e (a • x) x = 0)).resolve_left
      two_ne_zero
  · change Algebra.trace K L (g (Φ x) (Φ y) * a) = Algebra.trace K L (algebraMap K L c * g x y * a)
    rw [hg_spec, ← map_smul Φ a x, hΦ, ← hg_spec x y a, mul_assoc, ← Algebra.smul_def, map_smul]

/-- An alternating, nondegenerate, `L`-balanced `ℚ_[ℓ]`-bilinear form on a 2-dim `L`-space scaled
by `q` under `Φ : Module.End L W` forces `LinearMap.det Φ = (q : L)`. -/
theorem det_eq_of_alternating_balanced {ℓ : ℕ} [Fact ℓ.Prime] {L W : Type*}
    [Field L] [Algebra ℚ_[ℓ] L] [FiniteDimensional ℚ_[ℓ] L]
    [AddCommGroup W] [Module ℚ_[ℓ] W] [Module L W] [IsScalarTower ℚ_[ℓ] L W]
    (hdim : Module.finrank L W = 2) {Φ : Module.End L W} {q : ℕ}
    (e : W →ₗ[ℚ_[ℓ]] W →ₗ[ℚ_[ℓ]] ℚ_[ℓ])
    (halt : ∀ x, e x x = 0)
    (hnondeg : ∀ x, (∀ y, e x y = 0) → x = 0)
    (hbal : ∀ (a : L) x y, e (a • x) y = e x (a • y))
    (hΦ : ∀ x y, e (Φ x) (Φ y) = (q : ℚ_[ℓ]) • e x y) :
    LinearMap.det Φ = (q : L) := by
  have : FiniteDimensional L W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨ψ, hψ_alt, hψ_sep, _, hψ_Φ⟩ :=
    exists_trace_form_of_alternating_balanced e halt hnondeg hbal hΦ
  let b : Module.Basis (Fin 2) L W := Module.finBasisOfFinrankEq L W hdim
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ b.ne_zero 0 (hψ_sep (b 0) fun y ↦ by simp [h0])
  have hcomp : ψ.compl₁₂ Φ Φ = (q : L) • ψ := LinearMap.ext₂ fun x y ↦ by
    simpa [map_natCast] using hψ_Φ x y
  exact LinearMap.det_eq_of_compl₁₂_self_eq_smul b hψ_alt hψ_ne hcomp

/-- Global real-multiplication monodromy theorem on a free rank-2 `(ℚ_[ℓ] ⊗[ℚ] F)`-module `V`:
nilpotent `N` and Frobenius `Φ` with `Φ (N v) = q • N (Φ v)` (`q > 0`) preserving an alternating
nondegenerate balanced `ℚ_[ℓ]`-pairing up to `q` satisfy `N ∘ₗ N = 0`, and if `N ≠ 0` then `Φ²`
has eigenvalue `q²` on `ker N`. -/
theorem rm_monodromy_nilpotent_sq_and_frob_sq_eigenvalue {F : Type u} [Field F] [NumberField F]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V]
    [Module (ℚ_[ℓ] ⊗[ℚ] F) V] [IsScalarTower ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℚ] F) V]
    (b : V ≃ₗ[ℚ_[ℓ] ⊗[ℚ] F] (Fin 2 → (ℚ_[ℓ] ⊗[ℚ] F)))
    {N Φ : Module.End (ℚ_[ℓ] ⊗[ℚ] F) V} {q : ℕ} (hq : 0 < q)
    (hN : IsNilpotent N)
    (hrel : ∀ v, Φ (N v) = (q : ℚ_[ℓ]) • N (Φ v))
    (e : V →ₗ[ℚ_[ℓ]] V →ₗ[ℚ_[ℓ]] ℚ_[ℓ])
    (halt : ∀ x, e x x = 0)
    (hnondeg : ∀ x, (∀ y, e x y = 0) → x = 0)
    (hbal : ∀ (a : ℚ_[ℓ] ⊗[ℚ] F) x y, e (a • x) y = e x (a • y))
    (hΦ : ∀ x y, e (Φ x) (Φ y) = (q : ℚ_[ℓ]) • e x y) :
    N ∘ₗ N = 0 ∧
      (N ≠ 0 → ∃ w : V, w ≠ 0 ∧ N w = 0 ∧ Φ (Φ w) = ((q : ℚ_[ℓ]) ^ 2) • w) := by
  classical
  obtain ⟨m, K, hField, hAlg, hFin, ⟨eqv⟩⟩ := exists_pi_fields_equiv F ℓ
  let := hField; let := hAlg; let := hFin
  let T : V ≃ₗ[ℚ_[ℓ]] (∀ i : Fin m, Fin 2 → K i) :=
    { toFun := fun v i j ↦ eqv (b v j) i
      invFun := fun x ↦ b.symm (fun j ↦ eqv.symm (fun i ↦ x i j))
      left_inv := fun v ↦ b.injective (by ext j; simp)
      right_inv := fun x ↦ by ext i j; simp
      map_add' := fun v₁ v₂ ↦ by ext i j; simp
      map_smul' := fun r v ↦ by
        have hb : b (r • v) = r • b v := by
          rw [← algebraMap_smul (ℚ_[ℓ] ⊗[ℚ] F) r v, map_smul, algebraMap_smul]
        ext i j; simp [hb] }
  have hT_smul (a : ℚ_[ℓ] ⊗[ℚ] F) (v : V) (i : Fin m) : T (a • v) i = eqv a i • T v i := by
    ext j; simp [T, map_smul, Pi.smul_apply, smul_eq_mul]
  let ι (i : Fin m) : (Fin 2 → K i) →ₗ[ℚ_[ℓ]] V :=
    T.symm.toLinearMap.comp (LinearMap.single ℚ_[ℓ] (fun i ↦ Fin 2 → K i) i)
  let π (i : Fin m) : V →ₗ[ℚ_[ℓ]] (Fin 2 → K i) := (LinearMap.proj i).comp T.toLinearMap
  have hπ_ι (i : Fin m) (w : Fin 2 → K i) : π i (ι i w) = w := by simp [π, ι]
  have hsmul_ι (i : Fin m) (a : ℚ_[ℓ] ⊗[ℚ] F) (w : Fin 2 → K i) :
      a • ι i w = ι i (eqv a i • w) := by
    apply T.injective; ext k j; rw [congrFun (hT_smul a (ι i w) k) j]
    simp only [ι, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.single_apply,
      LinearEquiv.apply_symm_apply]
    rcases eq_or_ne k i with rfl | hk <;> simp [*]
  let p (i : Fin m) : ℚ_[ℓ] ⊗[ℚ] F := eqv.symm (Pi.single i 1)
  have hp_smul (i : Fin m) (v : V) : p i • v = ι i (π i v) := by
    apply T.injective; ext k j; rw [congrFun (hT_smul (p i) v k) j]
    simp only [p, eqv.apply_symm_apply, ι, π, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.single_apply, LinearMap.proj_apply, LinearEquiv.apply_symm_apply]
    rcases eq_or_ne k i with rfl | hk <;> simp [*]
  have hp_ι (i : Fin m) (w : Fin 2 → K i) : p i • ι i w = ι i w := by rw [hsmul_ι]; simp [p]
  let block (M : Module.End (ℚ_[ℓ] ⊗[ℚ] F) V) (i : Fin m) : Module.End (K i) (Fin 2 → K i) :=
    { toFun := fun w ↦ π i (M (ι i w))
      map_add' := fun w₁ w₂ ↦ by simp
      map_smul' := fun c w ↦ by
        let a : ℚ_[ℓ] ⊗[ℚ] F := eqv.symm (Pi.single i c)
        rw [show ι i (c • w) = a • ι i w by rw [hsmul_ι]; simp [a], map_smul, RingHom.id_apply]
        simpa [π, a] using hT_smul a (M (ι i w)) i }
  have hM_ι (M : Module.End (ℚ_[ℓ] ⊗[ℚ] F) V) (i : Fin m) (w : Fin 2 → K i) :
      M (ι i w) = ι i (block M i w) := by rw [← hp_ι i w, map_smul, hp_smul]; rfl
  have hπ_M (M : Module.End (ℚ_[ℓ] ⊗[ℚ] F) V) (i : Fin m) (v : V) :
      π i (M v) = block M i (π i v) := by
    rw [show π i (M v) = π i (p i • M v) by simpa [π, p] using (hT_smul (p i) (M v) i).symm,
      ← map_smul, hp_smul]; rfl
  have hblock_comp (M₁ M₂ : Module.End (ℚ_[ℓ] ⊗[ℚ] F) V) (i : Fin m) :
      block (M₁ ∘ₗ M₂) i = block M₁ i ∘ₗ block M₂ i := LinearMap.ext fun w ↦ by
    change π i (M₁ (M₂ (ι i w))) = π i (M₁ (ι i (block M₂ i w))); rw [← hM_ι]
  have hblock_pow (M : Module.End (ℚ_[ℓ] ⊗[ℚ] F) V) (i : Fin m) (k : ℕ) :
      block (M ^ k) i = (block M i) ^ k := by
    induction k with
    | zero => exact LinearMap.ext fun w ↦ by simpa [block] using hπ_ι i w
    | succ k ih => rw [pow_succ, pow_succ, ← ih]; exact hblock_comp (M ^ k) M i
  have hNi_nilp (i : Fin m) : IsNilpotent (block N i) := by
    obtain ⟨k, hk⟩ := hN
    exact ⟨k, by rw [← hblock_pow N i k, hk]; ext w; simp [block]⟩
  have hN_sq : N ∘ₗ N = 0 := LinearMap.ext fun v ↦ T.injective (funext fun i ↦ by
    simp only [LinearMap.zero_apply, map_zero]; change π i ((N ∘ₗ N) v) = 0
    rw [hπ_M (N ∘ₗ N) i v, hblock_comp,
      nilpotent_sq_eq_zero_of_finrank_eq_two (Module.finrank_fin_fun (K i)) (hNi_nilp i),
      LinearMap.zero_apply])
  refine ⟨hN_sq, fun hN0 ↦ ?_⟩
  obtain ⟨i, hNi0⟩ : ∃ i : Fin m, block N i ≠ 0 := not_forall.mp fun hall ↦ hN0 (LinearMap.ext fun v ↦
    T.injective (funext fun i ↦ by
      simp only [LinearMap.zero_apply, map_zero]; change π i (N v) = 0
      rw [hπ_M N i v, hall i, LinearMap.zero_apply]))
  have : CharZero (K i) :=
    charZero_of_injective_algebraMap (RingHom.injective (algebraMap ℚ_[ℓ] (K i)))
  have hdet_i : LinearMap.det (block Φ i) = (q : K i) := by
    let ei : (Fin 2 → K i) →ₗ[ℚ_[ℓ]] (Fin 2 → K i) →ₗ[ℚ_[ℓ]] ℚ_[ℓ] := e.compl₁₂ (ι i) (ι i)
    refine det_eq_of_alternating_balanced (Module.finrank_fin_fun (K i)) ei
      (fun x ↦ halt (ι i x)) ?_ ?_ (fun x y ↦ by simp only [ei, LinearMap.compl₁₂_apply, ← hM_ι Φ i, hΦ])
    · intro x hx
      have hι0 : ι i x = 0 := hnondeg (ι i x) fun v ↦ by
        rw [← hp_ι i x, hbal (p i), hp_smul i v]; exact hx (π i v)
      rw [← hπ_ι i x, hι0, map_zero]
    · intro c x y
      let a : ℚ_[ℓ] ⊗[ℚ] F := eqv.symm (Pi.single i c)
      simp only [ei, LinearMap.compl₁₂_apply,
        show ι i (c • x) = a • ι i x by rw [hsmul_ι]; simp [a],
        show ι i (c • y) = a • ι i y by rw [hsmul_ι]; simp [a], hbal]
  have hrel_i : block Φ i ∘ₗ block N i = (q : K i) • (block N i ∘ₗ block Φ i) := by
    rw [← hblock_comp, ← hblock_comp]
    exact LinearMap.ext fun w ↦ by
      simp only [block, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearMap.smul_apply,
        hrel, map_smul, ← map_natCast (algebraMap ℚ_[ℓ] (K i)), algebraMap_smul]
  obtain ⟨wi, hwi0, hNwi, hΦwi⟩ := exists_ker_frob_sq_eigenvalue_of_dim_two
    (Module.finrank_fin_fun (K i)) hq (hNi_nilp i) hNi0 hrel_i hdet_i
  exact ⟨ι i wi, fun h ↦ hwi0 (by rw [← hπ_ι i wi, h, map_zero]),
    by rw [hM_ι N i wi, hNwi, map_zero],
    by rw [hM_ι Φ i wi, hM_ι Φ i (block Φ i wi), hΦwi, ← map_natCast (algebraMap ℚ_[ℓ] (K i)),
      ← map_pow, algebraMap_smul, map_smul]⟩

/-- Clearing `ℤ_[ℓ]`-denominators on `ℚ_[ℓ] ⊗[ℤ_[ℓ]] T` scales a nonzero `w ∈ ker N` with
`Φ (Φ w) = q² • w` into the image of the integral lattice `T`. -/
theorem exists_lattice_mem_ker_frob_sq_eq {ℓ : ℕ} [Fact ℓ.Prime] {T : Type*}
    [AddCommGroup T] [Module ℤ_[ℓ] T]
    {N Φ : Module.End ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] T)} {q : ℕ}
    {w : ℚ_[ℓ] ⊗[ℤ_[ℓ]] T} (hw : w ≠ 0) (hNw : N w = 0)
    (hΦw : Φ (Φ w) = ((q : ℚ_[ℓ]) ^ 2) • w) :
    ∃ t : T, t ≠ 0 ∧ N (1 ⊗ₜ[ℤ_[ℓ]] t) = 0 ∧
      Φ (Φ (1 ⊗ₜ[ℤ_[ℓ]] t)) = ((q : ℚ_[ℓ]) ^ 2) • (1 ⊗ₜ[ℤ_[ℓ]] t) := by
  have hsmul (a : ℤ_[ℓ]) (t : T) :
      algebraMap ℤ_[ℓ] ℚ_[ℓ] a • ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] t) = 1 ⊗ₜ[ℤ_[ℓ]] (a • t) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, ← Algebra.smul_def, TensorProduct.smul_tmul]
  have hclear : ∀ u : ℚ_[ℓ] ⊗[ℤ_[ℓ]] T,
      ∃ (c : ℤ_[ℓ]) (t : T), c ≠ 0 ∧ (algebraMap ℤ_[ℓ] ℚ_[ℓ] c) • u = 1 ⊗ₜ[ℤ_[ℓ]] t := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul x t =>
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[ℓ]) x
      refine ⟨(b : ℤ_[ℓ]), a • t, nonZeroDivisors.ne_zero b.2, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, hab, ← mul_one (algebraMap ℤ_[ℓ] ℚ_[ℓ] a),
        ← Algebra.smul_def, TensorProduct.smul_tmul]
    | add u₁ u₂ ih₁ ih₂ =>
      obtain ⟨c₁, t₁, hc₁, h₁⟩ := ih₁; obtain ⟨c₂, t₂, hc₂, h₂⟩ := ih₂
      refine ⟨c₁ * c₂, c₂ • t₁ + c₁ • t₂, mul_ne_zero hc₁ hc₂, ?_⟩
      rw [map_mul, smul_add, mul_smul, smul_comm (algebraMap ℤ_[ℓ] ℚ_[ℓ] c₁), h₁,
        mul_smul, h₂, hsmul, hsmul, TensorProduct.tmul_add]
  obtain ⟨c, t, hc0, hct⟩ := hclear w
  have hc_ne : algebraMap ℤ_[ℓ] ℚ_[ℓ] c ≠ 0 := fun h0 ↦
    hc0 (IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ] (by simpa using h0))
  have ht0 : t ≠ 0 := fun h0 ↦ by
    rw [h0, TensorProduct.tmul_zero] at hct
    exact hw ((smul_eq_zero.mp hct).resolve_left hc_ne)
  exact ⟨t, ht0, by rw [← hct, map_smul, hNw, smul_zero],
    by rw [← hct, map_smul, map_smul, hΦw, smul_comm]⟩

end Lib.NumberTheory.SemistableReduction
