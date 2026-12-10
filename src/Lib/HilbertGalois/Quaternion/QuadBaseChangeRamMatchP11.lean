module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
public import Lib.Weil.Unramified.HeckeGL
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section UniformRecurrence
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

noncomputable def matBallFn {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) (k : ℕ) (g : GL (Fin 2) (New.LocField u)) : ℂ :=
  if (∀ i j : Fin 2, Valued.v (g.1 i j) ≤ 1) ∧
      Valued.v (g.det : New.LocField u) = WithZero.exp (-(k : ℤ))
  then 1 else 0

noncomputable def shiftOp {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) (c : ℂ) (φ : GL (Fin 2) (New.LocField u) → ℂ)
    (g : GL (Fin 2) (New.LocField u)) : ℂ :=
  c * φ ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer u))⁻¹ * g)

lemma gl_fin_two_inv_entries {R : Type*} [Field R] (g : GL (Fin 2) R) :
    g⁻¹.1 = ![![g.1 1 1 / (g.det : R), -g.1 0 1 / (g.det : R)],
              ![-g.1 1 0 / (g.det : R), g.1 0 0 / (g.det : R)]] := by
  let M : Matrix (Fin 2) (Fin 2) R :=
    ![![g.1 1 1 / (g.det : R), -g.1 0 1 / (g.det : R)],
      ![-g.1 1 0 / (g.det : R), g.1 0 0 / (g.det : R)]]
  have hmul : g.1 * M = 1 := by
    ext i j
    have hdet : (g.det : R) = g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 :=
      Matrix.det_fin_two g.1
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · change g.1 0 0 * M 0 0 + g.1 0 1 * M 1 0 = 1
      dsimp [M]
      calc g.1 0 0 * (g.1 1 1 / (g.det : R)) + g.1 0 1 * (-g.1 1 0 / (g.det : R))
          = (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) / (g.det : R) := by ring
        _ = (g.det : R) / (g.det : R) := by rw [← hdet]
        _ = 1 := div_self g.det.ne_zero
    · change g.1 0 0 * M 0 1 + g.1 0 1 * M 1 1 = 0
      dsimp [M]; ring
    · change g.1 1 0 * M 0 0 + g.1 1 1 * M 1 0 = 0
      dsimp [M]; ring
    · change g.1 1 0 * M 0 1 + g.1 1 1 * M 1 1 = 1
      dsimp [M]
      calc g.1 1 0 * (-g.1 0 1 / (g.det : R)) + g.1 1 1 * (g.1 0 0 / (g.det : R))
          = (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) / (g.det : R) := by ring
        _ = (g.det : R) / (g.det : R) := by rw [← hdet]
        _ = 1 := div_self g.det.ne_zero
  calc g⁻¹.1 = g⁻¹.1 * 1 := (Matrix.mul_one _).symm
    _ = g⁻¹.1 * (g.1 * M) := by rw [hmul]
    _ = (g⁻¹.1 * g.1) * M := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * M := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    _ = M := Matrix.one_mul M

lemma v_mat_mul_le {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    {A B : Matrix (Fin 2) (Fin 2) (New.LocField u)}
    (hA : ∀ i j : Fin 2, Valued.v (A i j) ≤ 1)
    (hB : ∀ i j : Fin 2, Valued.v (B i j) ≤ 1) (i j : Fin 2) :
    Valued.v ((A * B) i j) ≤ 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact (Valuation.map_add _ _ _).trans (max_le
    (by rw [map_mul]; exact mul_le_one' (hA i 0) (hB 0 j))
    (by rw [map_mul]; exact mul_le_one' (hA i 1) (hB 1 j)))

lemma mem_localIntGL_iff_det {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) (g : GL (Fin 2) (New.LocField u)) :
    g ∈ New.localIntGL (Fin 2) u ↔
      (∀ i j : Fin 2, Valued.v (g.1 i j) ≤ 1) ∧ Valued.v (g.det : New.LocField u) = 1 := by
  constructor
  · rintro ⟨g₀, rfl⟩
    let M := Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt u) (New.LocField u)) g₀
    let Minv := Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt u) (New.LocField u)) g₀⁻¹
    have hg : ∀ i j : Fin 2, Valued.v (M.1 i j) ≤ 1 := fun i j ↦ (g₀.1 i j).2
    have hginv : ∀ i j : Fin 2, Valued.v (Minv.1 i j) ≤ 1 := fun i j ↦ (g₀⁻¹.1 i j).2
    refine ⟨hg, ?_⟩
    have hdet1 : Valued.v (M.det : New.LocField u) ≤ 1 := by
      rw [show (M.det : New.LocField u) = M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 from
          Matrix.det_fin_two M.1, sub_eq_add_neg]
      exact (Valuation.map_add _ _ _).trans (max_le
        (by rw [map_mul]; exact mul_le_one' (hg 0 0) (hg 1 1))
        (by rw [Valuation.map_neg, map_mul]; exact mul_le_one' (hg 0 1) (hg 1 0)))
    have hdet2 : Valued.v (Minv.det : New.LocField u) ≤ 1 := by
      rw [show (Minv.det : New.LocField u) = Minv.1 0 0 * Minv.1 1 1 - Minv.1 0 1 * Minv.1 1 0 from
          Matrix.det_fin_two Minv.1, sub_eq_add_neg]
      exact (Valuation.map_add _ _ _).trans (max_le
        (by rw [map_mul]; exact mul_le_one' (hginv 0 0) (hginv 1 1))
        (by rw [Valuation.map_neg, map_mul]; exact mul_le_one' (hginv 0 1) (hginv 1 0)))
    have hinv_le : (Valued.v (M.det : New.LocField u))⁻¹ ≤ 1 := by
      have hMinv_eq : Minv = M⁻¹ :=
        (map_inv (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt u) (New.LocField u))) g₀).symm
      rw [hMinv_eq, map_inv, Units.val_inv_eq_inv_val, map_inv₀] at hdet2
      exact hdet2
    have h0 : Valued.v (M.det : New.LocField u) ≠ 0 :=
      Valued.v.zero_iff.not.mpr M.det.ne_zero
    exact le_antisymm hdet1 (by
      calc (1 : WithZero (Multiplicative ℤ))
          = Valued.v (M.det : New.LocField u) * (Valued.v (M.det : New.LocField u))⁻¹ :=
              (mul_inv_cancel₀ h0).symm
        _ ≤ Valued.v (M.det : New.LocField u) * 1 := mul_le_mul_of_nonneg_left hinv_le zero_le
        _ = Valued.v (M.det : New.LocField u) := mul_one _)
  · rintro ⟨hg, hdet⟩
    have hginv : ∀ i j : Fin 2, Valued.v (g⁻¹.1 i j) ≤ 1 := fun i j ↦ by
      rw [gl_fin_two_inv_entries]
      have hval_div (x : New.LocField u) (hx : Valued.v x ≤ 1) :
          Valued.v (x / (g.det : New.LocField u)) ≤ 1 := by
        rw [map_div₀, hdet, div_one]; exact hx
      match i, j with
      | 0, 0 => exact hval_div (g.1 1 1) (hg 1 1)
      | 0, 1 =>
        show Valued.v (-g.1 0 1 / (g.det : New.LocField u)) ≤ 1
        rw [neg_div, Valuation.map_neg]; exact hval_div (g.1 0 1) (hg 0 1)
      | 1, 0 =>
        show Valued.v (-g.1 1 0 / (g.det : New.LocField u)) ≤ 1
        rw [neg_div, Valuation.map_neg]; exact hval_div (g.1 1 0) (hg 1 0)
      | 1, 1 => exact hval_div (g.1 0 0) (hg 0 0)
    let g₀ : GL (Fin 2) (New.LocInt u) :=
      { val := Matrix.of fun i j ↦ ⟨g.1 i j, hg i j⟩
        inv := Matrix.of fun i j ↦ ⟨g⁻¹.1 i j, hginv i j⟩
        val_inv := Matrix.ext fun i j ↦ Subtype.ext (by
          have h := congrFun (congrFun (Units.mul_inv g) i) j
          simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, apply_ite] using h)
        inv_val := Matrix.ext fun i j ↦ Subtype.ext (by
          have h := congrFun (congrFun (Units.inv_mul g) i) j
          simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, apply_ite] using h) }
    exact ⟨g₀, Units.ext rfl⟩

lemma mem_basicDoubleCoset_one_of_val {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) {g : GL (Fin 2) (New.LocField u)}
    (hint : ∀ i j : Fin 2, Valued.v (g.1 i j) ≤ 1)
    (hdet : Valued.v (g.det : New.LocField u) = WithZero.exp (-1)) :
    g ∈ New.basicDoubleCoset (Fin 2) u 1 := by
  refine ⟨hint, fun i j ↦ ?_, hdet⟩
  rw [gl_fin_two_inv_entries]
  have hdiv (x : New.LocField u) (hx : Valued.v x ≤ 1) :
      Valued.v (x / (g.det : New.LocField u)) ≤ WithZero.exp 1 := by
    rw [map_div₀, hdet, div_eq_mul_inv, WithZero.exp_neg, inv_inv]
    calc Valued.v x * WithZero.exp 1 ≤ 1 * WithZero.exp 1 := mul_le_mul_of_nonneg_right hx zero_le
      _ = WithZero.exp 1 := one_mul _
  match i, j with
  | 0, 0 => exact hdiv (g.1 1 1) (hint 1 1)
  | 0, 1 =>
    show Valued.v (-g.1 0 1 / (g.det : New.LocField u)) ≤ WithZero.exp 1
    rw [neg_div, Valuation.map_neg]; exact hdiv (g.1 0 1) (hint 0 1)
  | 1, 0 =>
    show Valued.v (-g.1 1 0 / (g.det : New.LocField u)) ≤ WithZero.exp 1
    rw [neg_div, Valuation.map_neg]; exact hdiv (g.1 1 0) (hint 1 0)
  | 1, 1 => exact hdiv (g.1 0 0) (hint 0 0)

lemma matBallFn_zero {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) (g : GL (Fin 2) (New.LocField u)) :
    matBallFn u 0 g = if g ∈ New.localIntGL (Fin 2) u then 1 else 0 := by
  simp only [matBallFn, Nat.cast_zero, neg_zero, WithZero.exp_zero, mem_localIntGL_iff_det]

lemma matBallFn_one {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) (g : GL (Fin 2) (New.LocField u)) :
    matBallFn u 1 g = localSphericalHeckeT u g := by
  let ϖ : (New.LocField u)ˣ := New.uniformizer u
  let d_u : GL (Fin 2) (New.LocField u) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(ϖ : New.LocField u), 1])
      (by simp [Matrix.det_diagonal])
  have hd_eq : New.diagGL (fun i : Fin 2 ↦ if i ∈ ({0} : Finset (Fin 2)) then ϖ else 1) = d_u := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [d_u, New.diagGL]
  have hd_mem : d_u ∈ New.basicDoubleCoset (Fin 2) u 1 := by
    rw [← hd_eq]
    exact New.diagGL_ite_mem_basicDoubleCoset (New.v_uniformizer u) {0}
  have hdc : DoubleCoset.doubleCoset d_u (New.localIntGL (Fin 2) u) (New.localIntGL (Fin 2) u) =
      New.basicDoubleCoset (Fin 2) u 1 := (New.basicDoubleCoset_eq hd_mem).symm
  simp only [matBallFn, localSphericalHeckeT, Nat.cast_one]
  change (if (∀ i j, Valued.v (g.1 i j) ≤ 1) ∧ Valued.v (g.det : New.LocField u) = WithZero.exp (-1)
      then 1 else 0) =
    if g ∈ DoubleCoset.doubleCoset d_u (New.localIntGL (Fin 2) u) (New.localIntGL (Fin 2) u) then 1 else 0
  rw [hdc]
  have hiff : ((∀ i j : Fin 2, Valued.v (g.1 i j) ≤ 1) ∧
        Valued.v (g.det : New.LocField u) = WithZero.exp (-1)) ↔
      g ∈ New.basicDoubleCoset (Fin 2) u 1 :=
    ⟨fun ⟨hint, hdet⟩ ↦ mem_basicDoubleCoset_one_of_val u hint hdet, fun hg ↦ ⟨hg.1, hg.2.2⟩⟩
  exact if_congr hiff rfl rfl

lemma matBallFn_biinv {K : Type} [Field K] [NumberField K] (u : New.FinPlace K) (k : ℕ)
    (g k₁ k₂ : GL (Fin 2) (New.LocField u))
    (hk₁ : k₁ ∈ New.localIntGL (Fin 2) u) (hk₂ : k₂ ∈ New.localIntGL (Fin 2) u) :
    matBallFn u k (k₁ * g * k₂) = matBallFn u k g := by
  have hiff : ((∀ i j : Fin 2, Valued.v ((k₁ * g * k₂).1 i j) ≤ 1) ∧
        Valued.v ((k₁ * g * k₂).det : New.LocField u) = WithZero.exp (-(k : ℤ))) ↔
      ((∀ i j : Fin 2, Valued.v (g.1 i j) ≤ 1) ∧
        Valued.v (g.det : New.LocField u) = WithZero.exp (-(k : ℤ))) := by
    have hk₁_det := ((mem_localIntGL_iff_det u k₁).mp hk₁).2
    have hk₂_det := ((mem_localIntGL_iff_det u k₂).mp hk₂).2
    have hk₁_inv_det := ((mem_localIntGL_iff_det u k₁⁻¹).mp ((New.localIntGL (Fin 2) u).inv_mem hk₁)).1
    have hk₂_inv_det := ((mem_localIntGL_iff_det u k₂⁻¹).mp ((New.localIntGL (Fin 2) u).inv_mem hk₂)).1
    have hk₁_int := ((mem_localIntGL_iff_det u k₁).mp hk₁).1
    have hk₂_int := ((mem_localIntGL_iff_det u k₂).mp hk₂).1
    have hdet : Valued.v ((k₁ * g * k₂).det : New.LocField u) = Valued.v (g.det : New.LocField u) := by
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul, map_mul, map_mul,
        hk₁_det, hk₂_det, one_mul, mul_one]
    rw [hdet]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h i j
      have hg_eq : g = k₁⁻¹ * (k₁ * g * k₂) * k₂⁻¹ := by group
      rw [hg_eq]
      exact v_mat_mul_le u (v_mat_mul_le u hk₁_inv_det h) hk₂_inv_det i j
    · intro h i j
      exact v_mat_mul_le u (v_mat_mul_le u hk₁_int h) hk₂_int i j
  exact if_congr hiff rfl rfl

lemma card_finrank_one_submodules {K : Type} [Field K] [NumberField K] (u : New.FinPlace K) :
    Finset.card (Finset.univ.filter fun U : Submodule (New.ResField u) (Fin 2 → New.ResField u) ↦
        Module.finrank (New.ResField u) U = 1) = u.q + 1 := by
  let k := New.ResField u
  let S : Type _ := {U : Submodule k (Fin 2 → k) // Module.finrank k U = 1}
  let v0 : Fin 2 → k := ![0, 1]
  have hv0 : v0 ≠ 0 := fun h ↦ by simpa [v0] using congrFun h 1
  let v1 (c : k) : Fin 2 → k := ![1, c]
  have hv1 (c : k) : v1 c ≠ 0 := fun h ↦ by simpa [v1] using congrFun h 0
  have hne_bot (U : S) : U.1 ≠ ⊥ := fun h ↦ by
    have hfr := U.2; rw [h, finrank_bot] at hfr; exact one_ne_zero hfr.symm
  have hex (U : S) : ∃ v ∈ U.1, v ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot (hne_bot U)
  let e : Option k ≃ S :=
    { toFun := fun
        | none => ⟨Submodule.span k {v0}, finrank_span_singleton hv0⟩
        | some c => ⟨Submodule.span k {v1 c}, finrank_span_singleton (hv1 c)⟩
      invFun := fun U ↦
        let v := (hex U).choose
        if v 0 = 0 then none else some (v 1 / v 0)
      left_inv := fun
        | none => by
          dsimp only
          have hmem : (hex ⟨Submodule.span k {v0}, finrank_span_singleton hv0⟩).choose ∈
              Submodule.span k {v0} :=
            (hex ⟨Submodule.span k {v0}, finrank_span_singleton hv0⟩).choose_spec.1
          obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
          have h0 : (hex ⟨Submodule.span k {v0}, finrank_span_singleton hv0⟩).choose 0 = 0 := by
            rw [← hr]; simp [v0]
          simp [h0]
        | some c => by
          dsimp only
          have hspec := (hex ⟨Submodule.span k {v1 c}, finrank_span_singleton (hv1 c)⟩).choose_spec
          obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hspec.1
          have hr0 : r ≠ 0 := fun h0 ↦ hspec.2 (by rw [← hr, h0, zero_smul])
          have hv_0 : (hex ⟨Submodule.span k {v1 c}, finrank_span_singleton (hv1 c)⟩).choose 0 = r := by
            rw [← hr]; simp [v1]
          have hv_1 : (hex ⟨Submodule.span k {v1 c}, finrank_span_singleton (hv1 c)⟩).choose 1 = r * c := by
            rw [← hr]; simp [v1]
          simp only [hv_0, hr0, ↓reduceIte, hv_1, mul_div_cancel_left₀ _ hr0]
      right_inv := fun U ↦ Subtype.ext (by
        dsimp only
        have hspec := (hex U).choose_spec
        by_cases hv0_eq : (hex U).choose 0 = 0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv0_eq h]
          have hv1_ne : (hex U).choose 1 ≠ 0 := fun h1 ↦
            hspec.2 (funext fun i ↦ by fin_cases i <;> assumption)
          have hv_eq : v0 = ((hex U).choose 1)⁻¹ • (hex U).choose := funext fun i ↦ by
            fin_cases i <;> simp [v0, hv0_eq, inv_mul_cancel₀ hv1_ne]
          have hle : Submodule.span k {v0} ≤ U.1 :=
            Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hv_eq ▸ U.1.smul_mem _ hspec.1))
          exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hv0, U.2])
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv0_eq]
          have hv_eq : v1 ((hex U).choose 1 / (hex U).choose 0) = ((hex U).choose 0)⁻¹ • (hex U).choose :=
            funext fun i ↦ by
              fin_cases i <;> simp [v1, inv_mul_cancel₀ hv0_eq, div_eq_inv_mul]
          have hle : Submodule.span k {v1 ((hex U).choose 1 / (hex U).choose 0)} ≤ U.1 :=
            Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hv_eq ▸ U.1.smul_mem _ hspec.1))
          exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton (hv1 _), U.2]) ) }
  let _ : Fintype k := Fintype.ofFinite k
  have hcard : Nat.card S = u.q + 1 := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
      New.card_ResField]
  have hcard_f : Fintype.card S = (Finset.univ.filter fun U : Submodule k (Fin 2 → k) ↦
      Module.finrank k U = 1).card := by
    rw [Fintype.card_subtype]
  rw [← hcard_f, Fintype.card_eq_nat_card, hcard]

end UniformRecurrence

end Lib.HilbertGalois.QBCR
