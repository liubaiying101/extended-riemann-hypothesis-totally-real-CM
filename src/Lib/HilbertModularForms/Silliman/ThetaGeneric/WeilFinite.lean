module

public import Lib.HilbertModularForms.Silliman.Theta.WeilFinite
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.PartialFourier

/-!
# Finite Adelic Weil Representation of `SL₂(𝔸ᶠ)` on `TestFn F (m + m)`

Constructs the right action `weilFinite D` of `SL (Fin 2) 𝔸ᶠ[𝓞 F, F]` on `TestFn F (m + m)` via
the `D.U_adelic_GL_A` polarization and `partialFourier m` / `partialFourierInv m`, and proves the
group action laws plus explicit formulas on `slUpperRight β` and `slDiag a`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Measure NumberField Set
open TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

open Lib.HilbertModularForms.Silliman.Theta (TestFn TestFn_precomp_GL muVec
  integral_muVec_comp_smul slUpperRight slDiag slSwap)

section WeilAction

variable {F : Type} [Field F] [NumberField F]

/-- `GL_{m+m}(𝔸ᶠ)` automorphism corresponding to `g ∈ SL₂(𝔸ᶠ)` in the Weil polarization. -/
def sl2PolarGL (m : ℕ) (g : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    GL (Fin (m + m)) 𝔸ᶠ[𝓞 F, F] where
  val := sl2BlockMat m (g⁻¹).1
  inv := sl2BlockMat m g.1
  val_inv := by
    change sl2BlockMat m (g⁻¹).1 * sl2BlockMat m g.1 = 1
    rw [← sl2BlockMat_mul]
    have h : g.1 * (g⁻¹).1 = 1 := by
      have hm := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ M.1)
        (mul_inv_cancel g)
      simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using hm
    rw [h, sl2BlockMat_one]
  inv_val := by
    change sl2BlockMat m g.1 * sl2BlockMat m (g⁻¹).1 = 1
    rw [← sl2BlockMat_mul]
    have h : (g⁻¹).1 * g.1 = 1 := by
      have hm := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ M.1)
        (inv_mul_cancel g)
      simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using hm
    rw [h, sl2BlockMat_one]

/-- Linear `SL₂(𝔸ᶠ)` polarization action on `H^m`-coordinates: `(u₁, z) ↦ [u₁, z] * g⁻¹`. -/
def sl2PolarAct (m : ℕ) (g : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (Ψ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ) : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ :=
  fun x ↦ Ψ ((sl2PolarGL m g).val.mulVec x)

theorem sl2PolarAct_apply {m : ℕ} (g : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (Ψ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ) (u₁ z : Fin m → 𝔸ᶠ[𝓞 F, F]) :
    sl2PolarAct m g Ψ (Fin.append u₁ z) =
      Ψ (Fin.append ((g⁻¹).1 0 0 • u₁ + (g⁻¹).1 1 0 • z)
        ((g⁻¹).1 0 1 • u₁ + (g⁻¹).1 1 1 • z)) := by
  dsimp only [sl2PolarAct, sl2PolarGL]
  rw [sl2BlockMat_mulVec]

theorem sl2PolarAct_mem_TestFn {m : ℕ} (g : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
    {Ψ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΨ : Ψ ∈ TestFn F (m + m)) :
    sl2PolarAct m g Ψ ∈ TestFn F (m + m) :=
  TestFn_precomp_GL (sl2PolarGL m g) hΨ

theorem sl2PolarAct_one {m : ℕ} (Ψ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ) :
    sl2PolarAct m 1 Ψ = Ψ := by
  refine funext fun x ↦ ?_
  dsimp only [sl2PolarAct, sl2PolarGL]
  have h1 : ((1 : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])⁻¹).1 = 1 := by
    rw [inv_one]; rfl
  rw [h1, sl2BlockMat_one, Matrix.one_mulVec]

theorem sl2PolarAct_mul {m : ℕ} (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (Ψ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ) :
    sl2PolarAct m (g₁ * g₂) Ψ = sl2PolarAct m g₂ (sl2PolarAct m g₁ Ψ) := by
  refine funext fun x ↦ ?_
  dsimp only [sl2PolarAct, sl2PolarGL]
  have hmul : ((g₁ * g₂)⁻¹).1 = (g₂⁻¹).1 * (g₁⁻¹).1 := by
    rw [mul_inv_rev]; rfl
  rw [Matrix.mulVec_mulVec, ← sl2BlockMat_mul, hmul]

/-- Finite adelic Weil representation of `SL₂(𝔸ᶠ)` on `(Fin (m + m) → 𝔸ᶠ) → ℂ`. -/
def weilFinite {m p : ℕ} (D : ThetaLatticeData m p F)
    (g : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (Φ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ) : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ :=
  fromU D (partialFourierInv m (sl2PolarAct m g (partialFourier m (toU D Φ))))

theorem weilFinite_mem_TestFn {m p : ℕ} (D : ThetaLatticeData m p F)
    (g : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
    {Φ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F (m + m)) :
    weilFinite D g Φ ∈ TestFn F (m + m) :=
  fromU_mem_TestFn D (partialFourierInv_mem_TestFn
    (sl2PolarAct_mem_TestFn g (partialFourier_mem_TestFn (toU_mem_TestFn D hΦ))))

theorem weilFinite_one {m p : ℕ} (D : ThetaLatticeData m p F)
    {Φ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F (m + m)) :
    weilFinite D 1 Φ = Φ := by
  simp only [weilFinite, sl2PolarAct_one, partialFourierInv_partialFourier (toU_mem_TestFn D hΦ),
    fromU_toU]

theorem weilFinite_mul {m p : ℕ} (D : ThetaLatticeData m p F)
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
    {Φ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F (m + m)) :
    weilFinite D (g₁ * g₂) Φ = weilFinite D g₂ (weilFinite D g₁ Φ) := by
  have hpf1 : sl2PolarAct m g₁ (partialFourier m (toU D Φ)) ∈ TestFn F (m + m) :=
    sl2PolarAct_mem_TestFn g₁ (partialFourier_mem_TestFn (toU_mem_TestFn D hΦ))
  simp only [weilFinite, toU_fromU, partialFourier_partialFourierInv hpf1, sl2PolarAct_mul]

end WeilAction

section Generators

variable {F : Type} [Field F] [NumberField F] {m p : ℕ}

private theorem sl2_inv_eq_of_mul_eq_one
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

theorem weilFinite_slUpperRight (D : ThetaLatticeData m p F) (β : 𝔸ᶠ[𝓞 F, F])
    {Φ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F (m + m)) :
    weilFinite D (slUpperRight β) Φ =
      fun x ↦ (finiteAdeleAddChar F (β * Q_mat D.G x) : ℂ) * Φ x := by
  refine funext fun x ↦ ?_
  have hinv_mat : ((slUpperRight (F := F) β)⁻¹).1 = !![1, -β; 0, 1] :=
    sl2_inv_eq_of_mul_eq_one (slUpperRight β) !![1, -β; 0, 1] (by
      refine Matrix.ext fun a b ↦ ?_; fin_cases a <;> fin_cases b <;> simp [slUpperRight])
  let y := D.U_adelic_GL_A⁻¹.val.mulVec x
  have hyx : D.U_adelic_GL_A.val.mulVec y = x := by
    dsimp [y]; rw [Matrix.mulVec_mulVec, D.U_adelic_GL_A.mul_inv, Matrix.one_mulVec]
  rw [weilFinite, fromU]
  change partialFourierInv m (sl2PolarAct m (slUpperRight β) (partialFourier m (toU D Φ))) y = _
  rw [← append_splitVec y, partialFourierInv_apply]
  have hact : ∀ z : Fin m → 𝔸ᶠ[𝓞 F, F],
      sl2PolarAct m (slUpperRight β) (partialFourier m (toU D Φ)) (Fin.append (splitVec y).1 z) =
        partialFourier m (toU D Φ) (Fin.append (splitVec y).1 (z - β • (splitVec y).1)) :=
    fun z ↦ by
      rw [sl2PolarAct_apply, hinv_mat]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, zero_smul,
        add_zero, neg_smul]
      rw [add_comm (-(β • (splitVec y).1)) z, ← sub_eq_add_neg]
  simp_rw [hact]
  let g_int : (Fin m → 𝔸ᶠ[𝓞 F, F]) → ℂ := fun w ↦
    (finiteAdeleAddChar F (dotVec (splitVec y).2 (w + β • (splitVec y).1)) : ℂ) *
      partialFourier m (toU D Φ) (Fin.append (splitVec y).1 w)
  have hshift : (∫ z : Fin m → 𝔸ᶠ[𝓞 F, F],
        (finiteAdeleAddChar F (dotVec (splitVec y).2 z) : ℂ) *
          partialFourier m (toU D Φ) (Fin.append (splitVec y).1 (z - β • (splitVec y).1))
            ∂(muVec F m)) =
      ∫ w : Fin m → 𝔸ᶠ[𝓞 F, F], g_int w ∂(muVec F m) := by
    rw [← integral_add_right_eq_self g_int (-(β • (splitVec y).1))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp [g_int]
    rw [sub_eq_add_neg, neg_add_cancel_right]
  have hchar : ∀ w : Fin m → 𝔸ᶠ[𝓞 F, F],
      g_int w = (finiteAdeleAddChar F (β * dotVec (splitVec y).1 (splitVec y).2) : ℂ) *
        ((finiteAdeleAddChar F (dotVec (splitVec y).2 w) : ℂ) *
          partialFourier m (toU D Φ) (Fin.append (splitVec y).1 w)) := fun w ↦ by
    dsimp [g_int]
    rw [dotVec_add_right, dotVec_smul_right, dotVec_comm (splitVec y).2 (splitVec y).1,
      AddChar.map_add_eq_mul, Circle.coe_mul]
    ring
  simp_rw [hshift, hchar, integral_const_mul]
  rw [← mul_assoc, mul_comm _ (finiteAdeleAddChar F _ : ℂ), mul_assoc,
    ← partialFourierInv_apply (partialFourier m (toU D Φ)) (splitVec y).1 (splitVec y).2,
    partialFourierInv_partialFourier (toU_mem_TestFn D hΦ), append_splitVec]
  have hQ : dotVec (splitVec y).1 (splitVec y).2 = Q_mat D.G x := by
    rw [← hyx, ← append_splitVec y, Q_mulVec_U_append]; simp [append_splitVec]
  rw [hQ, toU, hyx]

theorem weilFinite_slDiag (D : ThetaLatticeData m p F) (a : 𝔸ᶠ[𝓞 F, F]ˣ)
    {Φ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F (m + m)) :
    weilFinite D (slDiag a) Φ =
      fun x ↦ (((distribHaarChar 𝔸ᶠ[𝓞 F, F] a : ℝ)⁻¹ ^ m : ℝ) : ℂ) *
        Φ (((a⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • x) := by
  refine funext fun x ↦ ?_
  have hinv_mat : ((slDiag (F := F) a)⁻¹).1 =
      !![(↑a⁻¹ : 𝔸ᶠ[𝓞 F, F]), 0; 0, (a : 𝔸ᶠ[𝓞 F, F])] :=
    sl2_inv_eq_of_mul_eq_one (slDiag a) !![(↑a⁻¹ : 𝔸ᶠ[𝓞 F, F]), 0; 0, (a : 𝔸ᶠ[𝓞 F, F])] (by
      refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [slDiag])
  let y := D.U_adelic_GL_A⁻¹.val.mulVec x
  have hyx : D.U_adelic_GL_A.val.mulVec y = x := by
    dsimp [y]; rw [Matrix.mulVec_mulVec, D.U_adelic_GL_A.mul_inv, Matrix.one_mulVec]
  let Ψ := toU D Φ
  have hΨ : Ψ ∈ TestFn F (m + m) := toU_mem_TestFn D hΦ
  let Ψ_dil : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ :=
    fun w ↦ Ψ (((a⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • w)
  have hΨ_dil : Ψ_dil ∈ TestFn F (m + m) := by
    let Da : GL (Fin (m + m)) 𝔸ᶠ[𝓞 F, F] :=
      ⟨Matrix.diagonal (fun _ ↦ ((a⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])),
       Matrix.diagonal (fun _ ↦ (a : 𝔸ᶠ[𝓞 F, F])),
       Matrix.ext fun i j ↦ by
         rw [Matrix.diagonal_mul_diagonal]; simp [Matrix.diagonal_apply, Matrix.one_apply],
       Matrix.ext fun i j ↦ by
         rw [Matrix.diagonal_mul_diagonal]; simp [Matrix.diagonal_apply, Matrix.one_apply]⟩
    have hDa : ∀ w, Da.val.mulVec w = ((a⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • w := fun w ↦
      funext fun i ↦ by simp [Da, Matrix.mulVec_diagonal]
    have hpre := TestFn_precomp_GL Da hΨ
    simp_rw [hDa] at hpre
    exact hpre
  have hpf : ∀ u₁ z : Fin m → 𝔸ᶠ[𝓞 F, F],
      partialFourier m Ψ (Fin.append (((a⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • u₁)
          ((a : 𝔸ᶠ[𝓞 F, F]) • z)) =
        (((distribHaarChar 𝔸ᶠ[𝓞 F, F] a : ℝ)⁻¹ ^ m : ℝ) : ℂ) *
          partialFourier m Ψ_dil (Fin.append u₁ z) := fun u₁ z ↦ by
    dsimp [partialFourier]
    rw [splitVec_append, splitVec_append]
    have hsm : ∀ v₂ : Fin m → 𝔸ᶠ[𝓞 F, F],
        (finiteAdeleAddChar F (-(dotVec v₂ ((a : 𝔸ᶠ[𝓞 F, F]) • z))) : ℂ) *
          Ψ (Fin.append (((a⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • u₁) v₂) =
          (finiteAdeleAddChar F (-(dotVec ((a : 𝔸ᶠ[𝓞 F, F]) • v₂) z)) : ℂ) *
            Ψ_dil (Fin.append u₁ ((a : 𝔸ᶠ[𝓞 F, F]) • v₂)) := fun v₂ ↦ by
      rw [dotVec_smul_right, dotVec_smul_left]
      congr 2
      simp [smul_smul]
    simp_rw [hsm, integral_muVec_comp_smul a m
      (fun w ↦ (finiteAdeleAddChar F (-(dotVec w z)) : ℂ) * Ψ_dil (Fin.append u₁ w)),
      Complex.real_smul]
  rw [weilFinite, fromU]
  change partialFourierInv m (sl2PolarAct m (slDiag a) (partialFourier m Ψ)) y = _
  rw [← append_splitVec y, partialFourierInv_apply]
  have hact : ∀ z : Fin m → 𝔸ᶠ[𝓞 F, F],
      sl2PolarAct m (slDiag a) (partialFourier m Ψ) (Fin.append (splitVec y).1 z) =
        (((distribHaarChar 𝔸ᶠ[𝓞 F, F] a : ℝ)⁻¹ ^ m : ℝ) : ℂ) *
          partialFourier m Ψ_dil (Fin.append (splitVec y).1 z) := fun z ↦ by
    rw [sl2PolarAct_apply, hinv_mat]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero,
      zero_add]
    exact hpf (splitVec y).1 z
  simp_rw [hact, ← mul_assoc, mul_comm ((finiteAdeleAddChar F _ : ℂ)) _, mul_assoc,
    integral_const_mul]
  rw [← mul_assoc, mul_comm _ ((((distribHaarChar 𝔸ᶠ[𝓞 F, F] a : ℝ)⁻¹ ^ m : ℝ) : ℂ)), mul_assoc,
    ← partialFourierInv_apply (partialFourier m Ψ_dil) (splitVec y).1 (splitVec y).2,
    partialFourierInv_partialFourier hΨ_dil, append_splitVec]
  congr 1
  dsimp [Ψ_dil, Ψ, toU]
  rw [Matrix.mulVec_smul, hyx]

end Generators

end Lib.HilbertModularForms.Silliman.ThetaGeneric
