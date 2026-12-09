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

namespace Lib.HilbertGalois.QBCI

section HeckeAlgebraReduction

lemma v_exp_inv_mul_le_one_iff {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) (x : New.LocField v) :
    Valued.v ((New.uniformizer v : New.LocField v)⁻¹ * x) ≤ 1 ↔
      Valued.v x ≤ WithZero.exp (-1) := by
  rw [map_mul, map_inv₀, New.v_uniformizer, ← WithZero.exp_neg, neg_neg]
  constructor
  · intro h
    calc Valued.v x = WithZero.exp (-1) * (WithZero.exp 1 * Valued.v x) := by
          rw [← mul_assoc, ← WithZero.exp_add]; simp
      _ ≤ WithZero.exp (-1) * 1 := mul_le_mul_of_nonneg_left h zero_le
      _ = WithZero.exp (-1) := mul_one _
  · intro h
    calc WithZero.exp 1 * Valued.v x ≤ WithZero.exp 1 * WithZero.exp (-1) :=
          mul_le_mul_of_nonneg_left h zero_le
      _ = 1 := by rw [← WithZero.exp_add]; simp

lemma residueOrZero_add_of_le {K : Type} [Field K] [NumberField K]
    {v : New.FinPlace K} {x y : New.LocField v} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) :
    New.residueOrZero (x + y) = New.residueOrZero x + New.residueOrZero y := by
  have hxy : Valued.v (x + y) ≤ 1 := Valued.v.map_add_le hx hy
  change New.residueOrZero (⟨x + y, hxy⟩ : New.LocInt v).1 =
    New.residueOrZero (⟨x, hx⟩ : New.LocInt v).1 + New.residueOrZero (⟨y, hy⟩ : New.LocInt v).1
  rw [New.residueOrZero_coe, New.residueOrZero_coe, New.residueOrZero_coe, ← map_add]
  rfl

lemma residueOrZero_sub_of_le {K : Type} [Field K] [NumberField K]
    {v : New.FinPlace K} {x y : New.LocField v} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) :
    New.residueOrZero (x - y) = New.residueOrZero x - New.residueOrZero y := by
  have hxy : Valued.v (x - y) ≤ 1 := Valued.v.map_sub_le hx hy
  change New.residueOrZero (⟨x - y, hxy⟩ : New.LocInt v).1 =
    New.residueOrZero (⟨x, hx⟩ : New.LocInt v).1 - New.residueOrZero (⟨y, hy⟩ : New.LocInt v).1
  rw [New.residueOrZero_coe, New.residueOrZero_coe, New.residueOrZero_coe, ← map_sub]
  rfl

lemma residueOrZero_mul_of_le {K : Type} [Field K] [NumberField K]
    {v : New.FinPlace K} {x y : New.LocField v} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) :
    New.residueOrZero (x * y) = New.residueOrZero x * New.residueOrZero y := by
  have hxy : Valued.v (x * y) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' hx hy
  change New.residueOrZero (⟨x * y, hxy⟩ : New.LocInt v).1 =
    New.residueOrZero (⟨x, hx⟩ : New.LocInt v).1 * New.residueOrZero (⟨y, hy⟩ : New.LocInt v).1
  rw [New.residueOrZero_coe, New.residueOrZero_coe, New.residueOrZero_coe, ← map_mul]
  rfl

lemma scalar_GL2_mul_comm {E : Type*} [Field E] (u : Eˣ) (g : GL (Fin 2) E) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) u * g =
      g * Matrix.GeneralLinearGroup.scalar (Fin 2) u := by
  apply Units.ext
  exact Matrix.ext fun i j ↦ by
    change (Matrix.scalar (Fin 2) (u : E) * g.1) i j = (g.1 * Matrix.scalar (Fin 2) (u : E)) i j
    simp [Matrix.scalar, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

lemma scalar_GL2_mul_apply {E : Type*} [Field E] (u : Eˣ) (g : GL (Fin 2) E)
    (i j : Fin 2) :
    ((Matrix.GeneralLinearGroup.scalar (Fin 2) u * g : GL (Fin 2) E) i j) =
      (u : E) * g i j := by
  change ((Matrix.scalar (Fin 2) (u : E)) * g.1) i j = (u : E) * g i j
  simp [Matrix.scalar, Matrix.diagonal_mul]

lemma scalar_GL2_det {E : Type*} [Field E] (u : Eˣ) :
    ((Matrix.GeneralLinearGroup.scalar (Fin 2) u : GL (Fin 2) E).1.det) = (u : E) ^ 2 := by
  change (Matrix.scalar (Fin 2) (u : E)).det = (u : E) ^ 2
  simp [Matrix.scalar, sq]

lemma det_val_inv_GL {E : Type*} [Field E] (g : GL (Fin 2) E) :
    ((g⁻¹ : GL (Fin 2) E).1).det = (g.1.det)⁻¹ := by
  have hmul : ((g⁻¹ : GL (Fin 2) E).1).det * g.1.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  exact eq_inv_of_mul_eq_one_left hmul

lemma v_matrix_mul_le {K : Type} [Field K] [NumberField K] {v : New.FinPlace K}
    {A B : Matrix (Fin 2) (Fin 2) (New.LocField v)}
    (hA : ∀ i j, Valued.v (A i j) ≤ 1) (hB : ∀ i j, Valued.v (B i j) ≤ 1) :
    ∀ i j, Valued.v ((A * B) i j) ≤ 1 := by
  intro i j
  rw [Matrix.mul_apply]
  refine Valued.v.map_sum_le fun k _ ↦ ?_
  rw [map_mul]
  exact mul_le_one' (hA i k) (hB k j)

lemma mem_intGL_iff_det_fin2 {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (g : GL (Fin 2) (New.LocField v)) :
    g ∈ New.localIntGL (Fin 2) v ↔
      (∀ i j : Fin 2, Valued.v (g i j) ≤ 1) ∧ Valued.v g.1.det = 1 := by
  rw [New.mem_intGL]
  constructor
  · rintro ⟨hg, hg_inv⟩
    refine ⟨hg, ?_⟩
    have h1 : Valued.v g.1.det ≤ 1 := by
      rw [Matrix.det_fin_two]
      exact Valued.v.map_sub_le (by rw [map_mul]; exact mul_le_one' (hg 0 0) (hg 1 1))
        (by rw [map_mul]; exact mul_le_one' (hg 0 1) (hg 1 0))
    have h2 : Valued.v (g⁻¹).1.det ≤ 1 := by
      rw [Matrix.det_fin_two]
      exact Valued.v.map_sub_le (by rw [map_mul]; exact mul_le_one' (hg_inv 0 0) (hg_inv 1 1))
        (by rw [map_mul]; exact mul_le_one' (hg_inv 0 1) (hg_inv 1 0))
    have hprod : Valued.v g.1.det * Valued.v (g⁻¹).1.det = 1 := by
      rw [← map_mul, ← Matrix.det_mul]
      simp
    have h1_ge : 1 ≤ Valued.v g.1.det := by
      calc 1 = Valued.v g.1.det * Valued.v (g⁻¹).1.det := hprod.symm
        _ ≤ Valued.v g.1.det * 1 := mul_le_mul_of_nonneg_left h2 zero_le
        _ = Valued.v g.1.det := mul_one _
    exact le_antisymm h1 h1_ge
  · rintro ⟨hg, hdet⟩
    refine ⟨hg, fun i j ↦ ?_⟩
    let B : Matrix (Fin 2) (Fin 2) (New.LocField v) :=
      (g.1.det)⁻¹ • !![g 1 1, -g 0 1; -g 1 0, g 0 0]
    have hdet_ne : g.1.det ≠ 0 := g.det.ne_zero
    have hdet_eq : g 0 0 * g 1 1 - g 0 1 * g 1 0 = g.1.det := by simp [Matrix.det_fin_two]
    have hmul : g.1 * B = 1 := by
      refine Matrix.ext fun a b ↦ ?_
      fin_cases a <;> fin_cases b <;>
        simp only [B, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.smul_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
          Matrix.one_apply, ↓reduceIte]
      · calc g 0 0 * (g.1.det⁻¹ * g 1 1) + g 0 1 * (g.1.det⁻¹ * -g 1 0)
            = g.1.det⁻¹ * (g 0 0 * g 1 1 - g 0 1 * g 1 0) := by ring
          _ = g.1.det⁻¹ * g.1.det := by rw [hdet_eq]
          _ = 1 := inv_mul_cancel₀ hdet_ne
      · simp; ring
      · simp; ring
      · calc g 1 0 * (g.1.det⁻¹ * -g 0 1) + g 1 1 * (g.1.det⁻¹ * g 0 0)
            = g.1.det⁻¹ * (g 0 0 * g 1 1 - g 0 1 * g 1 0) := by ring
          _ = g.1.det⁻¹ * g.1.det := by rw [hdet_eq]
          _ = 1 := inv_mul_cancel₀ hdet_ne
    have h_inv_eq : (g⁻¹).1 = B := by
      calc (g⁻¹).1 = (g⁻¹).1 * 1 := (Matrix.mul_one _).symm
        _ = (g⁻¹).1 * (g.1 * B) := by rw [hmul]
        _ = ((g⁻¹).1 * g.1) * B := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * B := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        _ = B := Matrix.one_mul B
    have hv_inv_det : Valued.v (g.1.det)⁻¹ = 1 := by rw [map_inv₀, hdet, inv_one]
    change Valued.v ((g⁻¹).1 i j) ≤ 1
    rw [h_inv_eq]
    fin_cases i <;> fin_cases j <;> simp [B, map_mul, hv_inv_det, hg]

noncomputable def I_fn {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (m : ℕ) (g : GL (Fin 2) (New.LocField v)) : ℂ :=
  if (∀ i j : Fin 2, Valued.v (g i j) ≤ 1) ∧ Valued.v g.1.det = WithZero.exp (- (m : ℤ))
  then 1 else 0

noncomputable def S_fn {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (g : GL (Fin 2) (New.LocField v)) : ℂ :=
  let s_v := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)
  if g ∈ DoubleCoset.doubleCoset s_v (New.localIntGL (Fin 2) v) (New.localIntGL (Fin 2) v)
  then 1 else 0

noncomputable def J_fn {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (m : ℕ) (g : GL (Fin 2) (New.LocField v)) : ℂ :=
  ∑ j ∈ Finset.range (m + 1), (-(v.q : ℂ)) ^ j *
    I_fn v (2 * (m - j)) ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ j * g)

lemma I_fn_zero_eq {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (g : GL (Fin 2) (New.LocField v)) :
    I_fn v 0 g = if g ∈ New.localIntGL (Fin 2) v then 1 else 0 := by
  simp [I_fn, mem_intGL_iff_det_fin2]

lemma I_fn_biInv {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) (m : ℕ)
    {u k : GL (Fin 2) (New.LocField v)} (hu : u ∈ New.localIntGL (Fin 2) v)
    (hk : k ∈ New.localIntGL (Fin 2) v) (g : GL (Fin 2) (New.LocField v)) :
    I_fn v m (u * g * k) = I_fn v m g := by
  have hu_det := (mem_intGL_iff_det_fin2 v u).mp hu |>.2
  have hk_det := (mem_intGL_iff_det_fin2 v k).mp hk |>.2
  have hu_inv := (mem_intGL_iff_det_fin2 v u⁻¹).mp ((New.localIntGL (Fin 2) v).inv_mem hu)
  have hk_inv := (mem_intGL_iff_det_fin2 v k⁻¹).mp ((New.localIntGL (Fin 2) v).inv_mem hk)
  have h_int : (∀ i j, Valued.v ((u * g * k) i j) ≤ 1) ↔ (∀ i j, Valued.v (g i j) ≤ 1) := by
    constructor
    · intro h i j
      have h_eq : g = u⁻¹ * (u * g * k) * k⁻¹ := by group
      rw [h_eq]
      exact v_matrix_mul_le (v_matrix_mul_le hu_inv.1 h) hk_inv.1 i j
    · intro h i j
      exact v_matrix_mul_le
        (v_matrix_mul_le ((mem_intGL_iff_det_fin2 v u).mp hu).1 h)
        ((mem_intGL_iff_det_fin2 v k).mp hk).1 i j
  have h_det : Valued.v (u * g * k).1.det = Valued.v g.1.det := by
    simp only [Units.val_mul, Matrix.det_mul, map_mul, hu_det, hk_det, one_mul, mul_one]
  simp only [I_fn, h_int, h_det]

lemma I_fn_mul_left {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) (m : ℕ)
    {u : GL (Fin 2) (New.LocField v)} (hu : u ∈ New.localIntGL (Fin 2) v)
    (g : GL (Fin 2) (New.LocField v)) :
    I_fn v m (u * g) = I_fn v m g := by
  simpa using I_fn_biInv v m hu (New.localIntGL (Fin 2) v).one_mem g

lemma I_fn_mul_right {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) (m : ℕ)
    {k : GL (Fin 2) (New.LocField v)} (hk : k ∈ New.localIntGL (Fin 2) v)
    (g : GL (Fin 2) (New.LocField v)) :
    I_fn v m (g * k) = I_fn v m g := by
  simpa using I_fn_biInv v m (New.localIntGL (Fin 2) v).one_mem hk g

lemma S_fn_eq_mem_left {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (g : GL (Fin 2) (New.LocField v)) :
    S_fn v g = if (Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ * g ∈
      New.localIntGL (Fin 2) v then 1 else 0 := by
  let s_v := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)
  let K_v := New.localIntGL (Fin 2) v
  have h_iff : g ∈ DoubleCoset.doubleCoset s_v K_v K_v ↔ s_v⁻¹ * g ∈ K_v := by
    rw [DoubleCoset.mem_doubleCoset]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      have h1 : s_v⁻¹ * (a * s_v * b) = a * b := by
        calc s_v⁻¹ * (a * s_v * b) = s_v⁻¹ * (s_v * a * b) := by rw [scalar_GL2_mul_comm]
          _ = a * b := by group
      rw [h1]
      exact K_v.mul_mem ha hb
    · intro hg
      refine ⟨s_v⁻¹ * g, hg, 1, K_v.one_mem, ?_⟩
      calc g = s_v⁻¹ * (s_v * g) := by group
        _ = s_v⁻¹ * (g * s_v) := by rw [scalar_GL2_mul_comm]
        _ = (s_v⁻¹ * g) * s_v * 1 := by group
  dsimp only [S_fn]
  rw [h_iff]

lemma S_fn_biInv {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {u k : GL (Fin 2) (New.LocField v)} (hu : u ∈ New.localIntGL (Fin 2) v)
    (hk : k ∈ New.localIntGL (Fin 2) v) (g : GL (Fin 2) (New.LocField v)) :
    S_fn v (u * g * k) = S_fn v g := by
  let s_v := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)
  let K_v := New.localIntGL (Fin 2) v
  rw [S_fn_eq_mem_left, S_fn_eq_mem_left]
  have hs_comm : s_v⁻¹ * u = u * s_v⁻¹ := by
    have hs_inv : s_v⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)⁻¹ :=
      (map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2)) _).symm
    rw [hs_inv, scalar_GL2_mul_comm]
  have h_eq : s_v⁻¹ * (u * g * k) = u * (s_v⁻¹ * g) * k := by
    calc s_v⁻¹ * (u * g * k) = (s_v⁻¹ * u) * g * k := by group
      _ = (u * s_v⁻¹) * g * k := by rw [hs_comm]
      _ = u * (s_v⁻¹ * g) * k := by group
  rw [h_eq]
  exact if_congr
    ⟨fun h ↦ by
        have h1 : s_v⁻¹ * g = u⁻¹ * (u * (s_v⁻¹ * g) * k) * k⁻¹ := by group
        rw [h1]; exact K_v.mul_mem (K_v.mul_mem (K_v.inv_mem hu) h) (K_v.inv_mem hk),
      fun h ↦ K_v.mul_mem (K_v.mul_mem hu h) hk⟩
    rfl rfl

lemma J_fn_biInv {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) (m : ℕ)
    {u k : GL (Fin 2) (New.LocField v)} (hu : u ∈ New.localIntGL (Fin 2) v)
    (hk : k ∈ New.localIntGL (Fin 2) v) (g : GL (Fin 2) (New.LocField v)) :
    J_fn v m (u * g * k) = J_fn v m g := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h_comm : ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ j) *
      (u * g * k) =
      u * (((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ j) * g) * k := by
    have hs : (Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ ^ j =
        Matrix.GeneralLinearGroup.scalar (Fin 2) ((New.uniformizer v)⁻¹ ^ j) := by
      rw [← map_inv, ← map_pow]
    rw [hs]
    calc Matrix.GeneralLinearGroup.scalar (Fin 2) ((New.uniformizer v)⁻¹ ^ j) * (u * g * k)
        = (Matrix.GeneralLinearGroup.scalar (Fin 2) ((New.uniformizer v)⁻¹ ^ j) * u) * g * k := by
            group
      _ = (u * Matrix.GeneralLinearGroup.scalar (Fin 2) ((New.uniformizer v)⁻¹ ^ j)) * g * k := by
            rw [scalar_GL2_mul_comm]
      _ = u * (Matrix.GeneralLinearGroup.scalar (Fin 2) ((New.uniformizer v)⁻¹ ^ j) * g) * k := by
            group
  rw [h_comm, I_fn_biInv v (2 * (m - j)) hu hk]

lemma localConv_eq_sum_coset {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ)
    (hφ₁_right : ∀ g, ∀ k ∈ New.localIntGL (Fin 2) v, φ₁ (g * k) = φ₁ g)
    (hφ₂_left : ∀ k ∈ New.localIntGL (Fin 2) v, ∀ g, φ₂ (k * g) = φ₂ g)
    {ι : Type*} [Fintype ι] (reps : ι → GL (Fin 2) (New.LocField v))
    (h_inj : Function.Injective fun i ↦ (reps i : GL (Fin 2) (New.LocField v) ⧸ New.localIntGL (Fin 2) v))
    (h_cover : ∀ g : GL (Fin 2) (New.LocField v), φ₁ g ≠ 0 →
      ∃ i : ι, (reps i : GL (Fin 2) (New.LocField v) ⧸ New.localIntGL (Fin 2) v) = g)
    (g : GL (Fin 2) (New.LocField v)) :
    localConv v (New.localIntGL (Fin 2) v) φ₁ φ₂ g = ∑ i : ι, φ₁ (reps i) * φ₂ ((reps i)⁻¹ * g) := by
  classical
  let K_v := New.localIntGL (Fin 2) v
  let term : (GL (Fin 2) (New.LocField v) ⧸ K_v) → ℂ := fun r ↦ φ₁ r.out * φ₂ (r.out⁻¹ * g)
  have h_well (a b : GL (Fin 2) (New.LocField v))
      (hab : (a : GL (Fin 2) (New.LocField v) ⧸ K_v) = b) :
      φ₁ a * φ₂ (a⁻¹ * g) = φ₁ b * φ₂ (b⁻¹ * g) := by
    have hk : a⁻¹ * b ∈ K_v := QuotientGroup.eq.mp hab
    have h1 : b = a * (a⁻¹ * b) := by group
    rw [h1, hφ₁_right a (a⁻¹ * b) hk]
    congr 1
    rw [show (a * (a⁻¹ * b))⁻¹ * g = (a⁻¹ * b)⁻¹ * (a⁻¹ * g) from by group,
      hφ₂_left (a⁻¹ * b)⁻¹ (K_v.inv_mem hk) (a⁻¹ * g)]
  have h_rep (i : ι) : term (reps i : GL (Fin 2) (New.LocField v) ⧸ K_v) =
      φ₁ (reps i) * φ₂ ((reps i)⁻¹ * g) :=
    h_well _ (reps i) (Quotient.out_eq _)
  have h_supp : ∀ r : GL (Fin 2) (New.LocField v) ⧸ K_v,
      r ∉ Finset.image (fun i : ι ↦ (reps i : GL (Fin 2) (New.LocField v) ⧸ K_v)) Finset.univ →
      term r = 0 := by
    intro r hr
    by_contra hne
    have hφ₁_ne : φ₁ r.out ≠ 0 := left_ne_zero_of_mul hne
    obtain ⟨i, hi⟩ := h_cover r.out hφ₁_ne
    apply hr
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
    exact hi.trans (Quotient.out_eq r)
  change ∑' r : GL (Fin 2) (New.LocField v) ⧸ K_v, term r = _
  rw [tsum_eq_sum h_supp, Finset.sum_image (fun a _ b _ hab ↦ h_inj hab)]
  exact Finset.sum_congr rfl fun i _ ↦ h_rep i

lemma localConv_S_fn {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (φ : GL (Fin 2) (New.LocField v) → ℂ)
    (hφ : ∀ k ∈ New.localIntGL (Fin 2) v, ∀ g, φ (k * g) = φ g)
    (g : GL (Fin 2) (New.LocField v)) :
    localConv v (New.localIntGL (Fin 2) v) (S_fn v) φ g =
      φ ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ * g) := by
  let s_v := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)
  let K_v := New.localIntGL (Fin 2) v
  have h_right : ∀ x, ∀ k ∈ K_v, S_fn v (x * k) = S_fn v x := fun x k hk ↦ by
    simpa using S_fn_biInv v K_v.one_mem hk x
  have h := localConv_eq_sum_coset v (S_fn v) φ h_right hφ (fun _ : Unit ↦ s_v)
    (fun _ _ _ ↦ rfl)
    (fun x hx ↦ ⟨(), by
      rw [S_fn_eq_mem_left] at hx
      change (if s_v⁻¹ * x ∈ K_v then (1 : ℂ) else 0) ≠ 0 at hx
      have hmem : s_v⁻¹ * x ∈ K_v := by
        split_ifs at hx with h'
        · exact h'
        · exact absurd rfl hx
      exact QuotientGroup.eq.mpr hmem⟩) g
  rw [h, Fintype.sum_unique]
  have hS1 : S_fn v s_v = 1 := by
    rw [S_fn_eq_mem_left]
    split_ifs with h'
    · rfl
    · exact absurd (by change s_v⁻¹ * s_v ∈ K_v; simp [K_v.one_mem]) h'
  rw [hS1, one_mul]

noncomputable def rInf {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) :
    GL (Fin 2) (New.LocField v) :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)])
    (by simp [Matrix.det_diagonal])

noncomputable def rLift {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (u : New.ResField v) : GL (Fin 2) (New.LocField v) :=
  let u_int : New.LocInt v := (IsLocalRing.residue_surjective u).choose
  Matrix.GeneralLinearGroup.mk''
    !![(New.uniformizer v : New.LocField v), (u_int : New.LocField v); 0, 1]
    (by simp [Matrix.det_fin_two])

lemma rInf_entries {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) :
    (rInf v).1 = Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)] := rfl

lemma rInf_inv_mul_entries {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (g : GL (Fin 2) (New.LocField v)) :
    ((rInf v)⁻¹ * g) 0 0 = g 0 0 ∧ ((rInf v)⁻¹ * g) 0 1 = g 0 1 ∧
      ((rInf v)⁻¹ * g) 1 0 = (New.uniformizer v : New.LocField v)⁻¹ * g 1 0 ∧
      ((rInf v)⁻¹ * g) 1 1 = (New.uniformizer v : New.LocField v)⁻¹ * g 1 1 := by
  have hinv_gl : (rInf v)⁻¹ =
      Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)⁻¹])
        (by simp [Matrix.det_diagonal]) := by
    let invM := Matrix.GeneralLinearGroup.mk''
      (Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)⁻¹]) (by simp [Matrix.det_diagonal])
    have hmul : rInf v * invM = 1 := by
      apply Units.ext; exact Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;>
          simp [rInf_entries, invM, Matrix.mul_apply, Fin.sum_univ_two]
    calc (rInf v)⁻¹ = (rInf v)⁻¹ * 1 := (mul_one _).symm
      _ = (rInf v)⁻¹ * (rInf v * invM) := by rw [hmul]
      _ = ((rInf v)⁻¹ * rInf v) * invM := (mul_assoc _ _ _).symm
      _ = invM := by simp
  have hinv : ((rInf v)⁻¹).1 =
      Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)⁻¹] := congrArg Units.val hinv_gl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Units.val_mul, hinv, Matrix.mul_apply, Fin.sum_univ_two]

end HeckeAlgebraReduction

end Lib.HilbertGalois.QBCI
