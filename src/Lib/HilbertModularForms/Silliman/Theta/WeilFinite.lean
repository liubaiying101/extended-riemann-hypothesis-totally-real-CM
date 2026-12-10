module

public import Lib.HilbertModularForms.Silliman.Theta.PartialFourier4
import Mathlib.Tactic.TypeStar

/-!
# Finite Adelic Weil Representation of `SL₂(𝔸ᶠ)` on `TestFn F 8`

Constructs the right action `weilFinite` of `SL (Fin 2) 𝔸ᶠ[𝓞 F, F]` on `TestFn F 8` via the
`E_8 ⊗ Ô ≅ H^4` polarization and `partialFourier4` / `partialFourier4Inv`. Proves the group
action laws, the explicit formulas on upper-triangular, diagonal, and Weyl-swap generators, and
stabilization of `1_{L_{t,f}}` by `diag(1, s_ϖ⁻¹) * SL₂(Ô) * diag(1, s_ϖ)`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Measure NumberField Set
open TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.Theta

section WeilAction

variable {F : Type} [Field F] [NumberField F]

/-- `8 × 8` matrix realizing the linear action `(u₁, z) ↦ [u₁, z] * M` in `H^4`-coordinates. -/
def sl2BlockMat (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    Matrix (Fin 8) (Fin 8) 𝔸ᶠ[𝓞 F, F] :=
  Matrix.of fun i j ↦
    if i.1 < 4 then
      if j.1 < 4 then (if i.1 = j.1 then M 0 0 else 0)
      else (if i.1 + 4 = j.1 then M 1 0 else 0)
    else
      if j.1 < 4 then (if i.1 = j.1 + 4 then M 0 1 else 0)
      else (if i.1 = j.1 then M 1 1 else 0)

private theorem sum_fin4_ite_eq {A : Type*} [NonUnitalNonAssocSemiring A]
    (c : ℕ) (hc : c < 4) (a : A) (f : Fin 4 → A) :
    (∑ k : Fin 4, (if c = k.1 then a else 0) * f k) = a * f ⟨c, hc⟩ := by
  have h : ∀ k : Fin 4, (if c = k.1 then a else 0) * f k =
      if k = ⟨c, hc⟩ then a * f ⟨c, hc⟩ else 0 := fun k ↦ by
    by_cases hk : k = ⟨c, hc⟩
    · subst hk; simp
    · have hne : c ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
      simp [hk, hne]
  simp_rw [h]
  simp

theorem sl2BlockMat_mulVec (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (u₁ u₂ : Fin 4 → 𝔸ᶠ[𝓞 F, F]) :
    (sl2BlockMat M).mulVec (join8 u₁ u₂) =
      join8 (M 0 0 • u₁ + M 1 0 • u₂) (M 0 1 • u₁ + M 1 1 • u₂) := by
  refine funext fun i ↦ ?_
  change (∑ j : Fin (4 + 4), sl2BlockMat M i j * join8 u₁ u₂ j) = _
  rw [Fin.sum_univ_add]
  rcases lt_or_ge i.1 4 with hi | hi
  · have h1 : (∑ k : Fin 4, sl2BlockMat M i (Fin.castAdd 4 k) * join8 u₁ u₂ (Fin.castAdd 4 k)) =
        M 0 0 * u₁ ⟨i.1, hi⟩ := by
      have ht : ∀ k : Fin 4, sl2BlockMat M i (Fin.castAdd 4 k) * join8 u₁ u₂ (Fin.castAdd 4 k) =
          (if i.1 = k.1 then M 0 0 else 0) * u₁ k := fun k ↦ by
        simp [sl2BlockMat, join8, hi]
      simp_rw [ht]
      exact sum_fin4_ite_eq i.1 hi (M 0 0) u₁
    have h2 : (∑ k : Fin 4, sl2BlockMat M i (Fin.natAdd 4 k) * join8 u₁ u₂ (Fin.natAdd 4 k)) =
        M 1 0 * u₂ ⟨i.1, hi⟩ := by
      have ht : ∀ k : Fin 4, sl2BlockMat M i (Fin.natAdd 4 k) * join8 u₁ u₂ (Fin.natAdd 4 k) =
          (if i.1 = k.1 then M 1 0 else 0) * u₂ k := fun k ↦ by
        simp [sl2BlockMat, join8, hi]
      simp_rw [ht]
      exact sum_fin4_ite_eq i.1 hi (M 1 0) u₂
    rw [h1, h2]
    simp [join8, hi]
  · have hi_not : ¬ i.1 < 4 := not_lt.mpr hi
    have hsub : i.1 - 4 < 4 := by omega
    have h1 : (∑ k : Fin 4, sl2BlockMat M i (Fin.castAdd 4 k) * join8 u₁ u₂ (Fin.castAdd 4 k)) =
        M 0 1 * u₁ ⟨i.1 - 4, hsub⟩ := by
      have ht : ∀ k : Fin 4, sl2BlockMat M i (Fin.castAdd 4 k) * join8 u₁ u₂ (Fin.castAdd 4 k) =
          (if i.1 - 4 = k.1 then M 0 1 else 0) * u₁ k := fun k ↦ by
        simp [sl2BlockMat, join8, hi_not]
        have hif : (i.1 = k.1 + 4) ↔ (i.1 - 4 = k.1) := by omega
        simp [hif]
      simp_rw [ht]
      exact sum_fin4_ite_eq (i.1 - 4) hsub (M 0 1) u₁
    have h2 : (∑ k : Fin 4, sl2BlockMat M i (Fin.natAdd 4 k) * join8 u₁ u₂ (Fin.natAdd 4 k)) =
        M 1 1 * u₂ ⟨i.1 - 4, hsub⟩ := by
      have ht : ∀ k : Fin 4, sl2BlockMat M i (Fin.natAdd 4 k) * join8 u₁ u₂ (Fin.natAdd 4 k) =
          (if i.1 - 4 = k.1 then M 1 1 else 0) * u₂ k := fun k ↦ by
        simp [sl2BlockMat, join8, hi_not]
        have hif : (i.1 = k.1 + 4) ↔ (i.1 - 4 = k.1) := by omega
        simp [hif]
      simp_rw [ht]
      exact sum_fin4_ite_eq (i.1 - 4) hsub (M 1 1) u₂
    rw [h1, h2]
    simp [join8, hi_not]

theorem sl2BlockMat_one : sl2BlockMat (F := F) 1 = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [sl2BlockMat, Matrix.of_apply, Matrix.one_apply]
  rcases lt_or_ge i.1 4 with hi | hi <;> rcases lt_or_ge j.1 4 with hj | hj
  · simp [hi, hj, Fin.ext_iff]
  · simp [hi, not_lt.mpr hj]; intro h; exact absurd h (Fin.ext_iff.ne.mpr (by omega))
  · simp [not_lt.mpr hi, hj]; intro h; exact absurd h (Fin.ext_iff.ne.mpr (by omega))
  · simp [not_lt.mpr hi, not_lt.mpr hj, Fin.ext_iff]

theorem sl2BlockMat_mul (M N : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    sl2BlockMat (N * M) = sl2BlockMat M * sl2BlockMat N := by
  refine Matrix.ext fun i j ↦ ?_
  have hinj : Matrix.mulVec (sl2BlockMat (N * M)) (Pi.single j 1) i =
      Matrix.mulVec (sl2BlockMat M * sl2BlockMat N) (Pi.single j 1) i := by
    rw [← Matrix.mulVec_mulVec]
    have hsingle : Pi.single j (1 : 𝔸ᶠ[𝓞 F, F]) =
        join8 (split8 (Pi.single j 1)).1 (split8 (Pi.single j 1)).2 := (join8_split8 _).symm
    rw [hsingle, sl2BlockMat_mulVec, sl2BlockMat_mulVec, sl2BlockMat_mulVec]
    congr 1
    · refine funext fun k ↦ ?_
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · refine funext fun k ↦ ?_
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  simpa [Matrix.mulVec_single] using hinj

/-- `GL_8(𝔸ᶠ)` automorphism corresponding to `g ∈ SL₂(𝔸ᶠ)` in the Weil polarization. -/
def sl2PolarGL (g : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F]) : GL (Fin 8) 𝔸ᶠ[𝓞 F, F] where
  val := sl2BlockMat (g⁻¹).1
  inv := sl2BlockMat g.1
  val_inv := by
    change sl2BlockMat (g⁻¹).1 * sl2BlockMat g.1 = 1
    rw [← sl2BlockMat_mul]
    have h : g.1 * (g⁻¹).1 = 1 := by
      have hm := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ M.1)
        (mul_inv_cancel g)
      simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using hm
    rw [h, sl2BlockMat_one]
  inv_val := by
    change sl2BlockMat g.1 * sl2BlockMat (g⁻¹).1 = 1
    rw [← sl2BlockMat_mul]
    have h : (g⁻¹).1 * g.1 = 1 := by
      have hm := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ M.1)
        (inv_mul_cancel g)
      simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using hm
    rw [h, sl2BlockMat_one]

/-- Linear `SL₂(𝔸ᶠ)` polarization action on `H^4`-coordinates: `(u₁, z) ↦ [u₁, z] * g⁻¹`. -/
def sl2PolarAct (g : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (Ψ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ) : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ :=
  fun x ↦ Ψ ((sl2PolarGL g).val.mulVec x)

theorem sl2PolarAct_apply (g : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (Ψ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ) (u₁ z : Fin 4 → 𝔸ᶠ[𝓞 F, F]) :
    sl2PolarAct g Ψ (join8 u₁ z) =
      Ψ (join8 ((g⁻¹).1 0 0 • u₁ + (g⁻¹).1 1 0 • z)
        ((g⁻¹).1 0 1 • u₁ + (g⁻¹).1 1 1 • z)) := by
  dsimp only [sl2PolarAct, sl2PolarGL]
  rw [sl2BlockMat_mulVec]

theorem sl2PolarAct_mem_TestFn (g : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
    {Ψ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΨ : Ψ ∈ TestFn F 8) :
    sl2PolarAct g Ψ ∈ TestFn F 8 :=
  TestFn_precomp_GL (sl2PolarGL g) hΨ

theorem sl2PolarAct_one (Ψ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ) : sl2PolarAct 1 Ψ = Ψ := by
  refine funext fun x ↦ ?_
  dsimp only [sl2PolarAct, sl2PolarGL]
  have h1 : ((1 : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])⁻¹).1 = 1 := by
    rw [inv_one]; rfl
  rw [h1, sl2BlockMat_one, Matrix.one_mulVec]

theorem sl2PolarAct_mul (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (Ψ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ) :
    sl2PolarAct (g₁ * g₂) Ψ = sl2PolarAct g₂ (sl2PolarAct g₁ Ψ) := by
  refine funext fun x ↦ ?_
  dsimp only [sl2PolarAct, sl2PolarGL]
  have hmul : ((g₁ * g₂)⁻¹).1 = (g₂⁻¹).1 * (g₁⁻¹).1 := by
    rw [mul_inv_rev]; rfl
  rw [Matrix.mulVec_mulVec, ← sl2BlockMat_mul, hmul]

/-- Finite adelic Weil representation of `SL₂(𝔸ᶠ)` on `(Fin 8 → 𝔸ᶠ) → ℂ`. -/
def weilFinite (g : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (Φ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ) : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ :=
  fromU (partialFourier4Inv (sl2PolarAct g (partialFourier4 (toU Φ))))

theorem weilFinite_mem_TestFn (g : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
    {Φ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F 8) :
    weilFinite g Φ ∈ TestFn F 8 :=
  fromU_mem_TestFn (partialFourier4Inv_mem_TestFn
    (sl2PolarAct_mem_TestFn g (partialFourier4_mem_TestFn (toU_mem_TestFn hΦ))))

theorem weilFinite_one {Φ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F 8) :
    weilFinite 1 Φ = Φ := by
  simp only [weilFinite, sl2PolarAct_one, partialFourier4Inv_partialFourier4 (toU_mem_TestFn hΦ),
    fromU_toU]

theorem weilFinite_mul (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
    {Φ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F 8) :
    weilFinite (g₁ * g₂) Φ = weilFinite g₂ (weilFinite g₁ Φ) := by
  have hpf1 : sl2PolarAct g₁ (partialFourier4 (toU Φ)) ∈ TestFn F 8 :=
    sl2PolarAct_mem_TestFn g₁ (partialFourier4_mem_TestFn (toU_mem_TestFn hΦ))
  simp only [weilFinite, toU_fromU, partialFourier4_partialFourier4Inv hpf1, sl2PolarAct_mul]

end WeilAction

section Generators

variable {F : Type} [Field F] [NumberField F]

/-- Upper-triangular unipotent element `[[1, β], [0, 1]] ∈ SL₂(𝔸ᶠ)`. -/
def slUpperRight (β : 𝔸ᶠ[𝓞 F, F]) : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
  ⟨!![1, β; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- Diagonal element `[[a, 0], [0, a⁻¹]] ∈ SL₂(𝔸ᶠ)`. -/
def slDiag (a : 𝔸ᶠ[𝓞 F, F]ˣ) : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
  ⟨!![(a : 𝔸ᶠ[𝓞 F, F]), 0; 0, (↑a⁻¹ : 𝔸ᶠ[𝓞 F, F])], by simp [Matrix.det_fin_two]⟩

/-- Weyl swap element `[[0, -1], [1, 0]] ∈ SL₂(𝔸ᶠ)`. -/
def slSwap : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

private theorem sl2_inv_eq_of_mul_eq_one {F : Type} [Field F] [NumberField F]
    (g : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (N : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) (h : g.1 * N = 1) :
    (g⁻¹).1 = N := by
  have hmul : (g⁻¹).1 * g.1 = 1 := by
    have hm := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ M.1)
      (inv_mul_cancel g)
    simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using hm
  have h1 := congrArg ((g⁻¹).1 * ·) h
  rw [← Matrix.mul_assoc, hmul, Matrix.one_mul, Matrix.mul_one] at h1
  exact h1.symm

theorem weilFinite_slUpperRight (β : 𝔸ᶠ[𝓞 F, F])
    {Φ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F 8) :
    weilFinite (slUpperRight β) Φ =
      fun x ↦ (finiteAdeleAddChar F (β * Q_E8 x) : ℂ) * Φ x := by
  refine funext fun x ↦ ?_
  have hinv_mat : ((slUpperRight (F := F) β)⁻¹).1 = !![1, -β; 0, 1] :=
    sl2_inv_eq_of_mul_eq_one (slUpperRight β) !![1, -β; 0, 1] (by
      refine Matrix.ext fun a b ↦ ?_; fin_cases a <;> fin_cases b <;> simp [slUpperRight])
  let y := (U_adelic_GL_A (F := F))⁻¹.val.mulVec x
  have hyx : (U_adelic_GL_A (F := F)).val.mulVec y = x := by
    dsimp [y]; rw [Matrix.mulVec_mulVec, (U_adelic_GL_A (F := F)).mul_inv, Matrix.one_mulVec]
  rw [weilFinite, fromU]
  change partialFourier4Inv (sl2PolarAct (slUpperRight β) (partialFourier4 (toU Φ))) y = _
  rw [← join8_split8 y, partialFourier4Inv_apply]
  have hact : ∀ z : Fin 4 → 𝔸ᶠ[𝓞 F, F],
      sl2PolarAct (slUpperRight β) (partialFourier4 (toU Φ)) (join8 (split8 y).1 z) =
        partialFourier4 (toU Φ) (join8 (split8 y).1 (z - β • (split8 y).1)) := fun z ↦ by
    rw [sl2PolarAct_apply, hinv_mat]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, zero_smul,
      add_zero, neg_smul]
    rw [add_comm (-(β • (split8 y).1)) z, ← sub_eq_add_neg]
  simp_rw [hact]
  let g_int : (Fin 4 → 𝔸ᶠ[𝓞 F, F]) → ℂ := fun w ↦
    (finiteAdeleAddChar F (dot4 (split8 y).2 (w + β • (split8 y).1)) : ℂ) *
      partialFourier4 (toU Φ) (join8 (split8 y).1 w)
  have hshift : (∫ z : Fin 4 → 𝔸ᶠ[𝓞 F, F],
        (finiteAdeleAddChar F (dot4 (split8 y).2 z) : ℂ) *
          partialFourier4 (toU Φ) (join8 (split8 y).1 (z - β • (split8 y).1)) ∂(muVec F 4)) =
      ∫ w : Fin 4 → 𝔸ᶠ[𝓞 F, F], g_int w ∂(muVec F 4) := by
    rw [← integral_add_right_eq_self g_int (-(β • (split8 y).1))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp [g_int]
    rw [sub_eq_add_neg, neg_add_cancel_right]
  have hchar : ∀ w : Fin 4 → 𝔸ᶠ[𝓞 F, F],
      g_int w = (finiteAdeleAddChar F (β * dot4 (split8 y).1 (split8 y).2) : ℂ) *
        ((finiteAdeleAddChar F (dot4 (split8 y).2 w) : ℂ) *
          partialFourier4 (toU Φ) (join8 (split8 y).1 w)) := fun w ↦ by
    dsimp [g_int]
    rw [dot4_add_right, dot4_smul_right, dot4_comm (split8 y).2 (split8 y).1,
      AddChar.map_add_eq_mul, Circle.coe_mul]
    ring
  simp_rw [hshift, hchar, integral_const_mul]
  rw [← mul_assoc, mul_comm _ (finiteAdeleAddChar F _ : ℂ), mul_assoc,
    ← partialFourier4Inv_apply (partialFourier4 (toU Φ)) (split8 y).1 (split8 y).2,
    partialFourier4Inv_partialFourier4 (toU_mem_TestFn hΦ), join8_split8]
  have hQ : dot4 (split8 y).1 (split8 y).2 = Q_E8 x := by
    rw [← hyx, ← join8_split8 y, Q_E8_mulVec_U_join8]; simp [join8_split8]
  rw [hQ, toU, hyx]

theorem weilFinite_slDiag (a : 𝔸ᶠ[𝓞 F, F]ˣ)
    {Φ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F 8) :
    weilFinite (slDiag a) Φ =
      fun x ↦ (((distribHaarChar 𝔸ᶠ[𝓞 F, F] a : ℝ)⁻¹ ^ 4 : ℝ) : ℂ) *
        Φ (((a⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • x) := by
  refine funext fun x ↦ ?_
  have hinv_mat : ((slDiag (F := F) a)⁻¹).1 =
      !![(↑a⁻¹ : 𝔸ᶠ[𝓞 F, F]), 0; 0, (a : 𝔸ᶠ[𝓞 F, F])] :=
    sl2_inv_eq_of_mul_eq_one (slDiag a) !![(↑a⁻¹ : 𝔸ᶠ[𝓞 F, F]), 0; 0, (a : 𝔸ᶠ[𝓞 F, F])] (by
      refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [slDiag])
  let y := (U_adelic_GL_A (F := F))⁻¹.val.mulVec x
  have hyx : (U_adelic_GL_A (F := F)).val.mulVec y = x := by
    dsimp [y]; rw [Matrix.mulVec_mulVec, (U_adelic_GL_A (F := F)).mul_inv, Matrix.one_mulVec]
  let Ψ := toU Φ
  have hΨ : Ψ ∈ TestFn F 8 := toU_mem_TestFn hΦ
  let Ψ_dil : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ :=
    fun w ↦ Ψ (((a⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • w)
  have hΨ_dil : Ψ_dil ∈ TestFn F 8 := by
    let Da : GL (Fin 8) 𝔸ᶠ[𝓞 F, F] :=
      ⟨Matrix.diagonal (fun _ ↦ ((a⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])),
       Matrix.diagonal (fun _ ↦ (a : 𝔸ᶠ[𝓞 F, F])),
       by refine Matrix.ext fun i j ↦ ?_; rw [Matrix.diagonal_mul_diagonal]; simp [Matrix.diagonal_apply, Matrix.one_apply],
       by refine Matrix.ext fun i j ↦ ?_; rw [Matrix.diagonal_mul_diagonal]; simp [Matrix.diagonal_apply, Matrix.one_apply]⟩
    have hDa : ∀ w, Da.val.mulVec w = ((a⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • w := fun w ↦ by
      refine funext fun i ↦ ?_; simp [Da, Matrix.mulVec_diagonal]
    have hpre := TestFn_precomp_GL Da hΨ
    simp_rw [hDa] at hpre
    exact hpre
  have hpf : ∀ u₁ z : Fin 4 → 𝔸ᶠ[𝓞 F, F],
      partialFourier4 Ψ (join8 (((a⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • u₁)
          ((a : 𝔸ᶠ[𝓞 F, F]) • z)) =
        (((distribHaarChar 𝔸ᶠ[𝓞 F, F] a : ℝ)⁻¹ ^ 4 : ℝ) : ℂ) *
          partialFourier4 Ψ_dil (join8 u₁ z) := fun u₁ z ↦ by
    dsimp [partialFourier4]
    rw [split8_join8, split8_join8]
    have hsm : ∀ v₂ : Fin 4 → 𝔸ᶠ[𝓞 F, F],
        (finiteAdeleAddChar F (-(dot4 v₂ ((a : 𝔸ᶠ[𝓞 F, F]) • z))) : ℂ) *
          Ψ (join8 (((a⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • u₁) v₂) =
          (finiteAdeleAddChar F (-(dot4 ((a : 𝔸ᶠ[𝓞 F, F]) • v₂) z)) : ℂ) *
            Ψ_dil (join8 u₁ ((a : 𝔸ᶠ[𝓞 F, F]) • v₂)) := fun v₂ ↦ by
      rw [dot4_smul_right, dot4_smul_left]
      congr 2
      simp [smul_smul]
    simp_rw [hsm, integral_muVec_comp_smul a 4
      (fun w ↦ (finiteAdeleAddChar F (-(dot4 w z)) : ℂ) * Ψ_dil (join8 u₁ w)),
      Complex.real_smul]
  rw [weilFinite, fromU]
  change partialFourier4Inv (sl2PolarAct (slDiag a) (partialFourier4 Ψ)) y = _
  rw [← join8_split8 y, partialFourier4Inv_apply]
  have hact : ∀ z : Fin 4 → 𝔸ᶠ[𝓞 F, F],
      sl2PolarAct (slDiag a) (partialFourier4 Ψ) (join8 (split8 y).1 z) =
        (((distribHaarChar 𝔸ᶠ[𝓞 F, F] a : ℝ)⁻¹ ^ 4 : ℝ) : ℂ) *
          partialFourier4 Ψ_dil (join8 (split8 y).1 z) := fun z ↦ by
    rw [sl2PolarAct_apply, hinv_mat]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero,
      zero_add]
    exact hpf (split8 y).1 z
  simp_rw [hact, ← mul_assoc, mul_comm ((finiteAdeleAddChar F _ : ℂ)) _, mul_assoc,
    integral_const_mul]
  rw [← mul_assoc, mul_comm _ ((((distribHaarChar 𝔸ᶠ[𝓞 F, F] a : ℝ)⁻¹ ^ 4 : ℝ) : ℂ)), mul_assoc,
    ← partialFourier4Inv_apply (partialFourier4 Ψ_dil) (split8 y).1 (split8 y).2,
    partialFourier4Inv_partialFourier4 hΨ_dil, join8_split8]
  congr 1
  dsimp [Ψ_dil, Ψ, toU]
  rw [Matrix.mulVec_smul, hyx]

end Generators

end Lib.HilbertModularForms.Silliman.Theta
