module

public import Lib.HilbertGalois.Quaternion.GL2CuspHoroballSetup
import Lib.HilbertGalois.Quaternion.BergmanPoincareKernel
import Lib.HilbertGalois.Quaternion.GL2CuspShimizuDiag
import Lib.Speed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

def cuspStabSubgroup (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    (σ : GL (Fin 2) F) (N₁ N₂ : ℕ) : Subgroup (projGamma P 𝔫 c) where
  carrier := {q | ∃ (u : (𝓞 F)ˣ) (x : 𝓞 F) (g : GL (Fin 2) F),
    (g : Matrix (Fin 2) (Fin 2) F) = !![(((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F), (N₁ : F) * (x : F); 0, 1] ∧
    ∃ hg : σ⁻¹ * g * σ ∈ Gamma P 𝔫 c, q = QuotientGroup.mk ⟨σ⁻¹ * g * σ, hg⟩}
  one_mem' := ⟨1, 0, 1, by ext i j; fin_cases i <;> fin_cases j <;> simp, by simp,
    by rw [← QuotientGroup.mk_one]; congr 1; apply Subtype.ext; simp⟩
  mul_mem' := by
    rintro _ _ ⟨u₁, x₁, g₁, hg₁, hγ₁, rfl⟩ ⟨u₂, x₂, g₂, hg₂, hγ₂, rfl⟩
    refine ⟨u₁ * u₂, u₁ ^ (2 * N₂) * x₂ + x₁, g₁ * g₂, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hg₁, hg₂, mul_pow]; ring
    · have hmul : σ⁻¹ * (g₁ * g₂) * σ = (σ⁻¹ * g₁ * σ) * (σ⁻¹ * g₂ * σ) := by group
      exact hmul ▸ (Gamma P 𝔫 c).mul_mem hγ₁ hγ₂
    · rw [← QuotientGroup.mk_mul]; congr 1; apply Subtype.ext; simp only [Subgroup.coe_mul]; group
  inv_mem' := by
    rintro _ ⟨u, x, g, hg, hγ, rfl⟩
    refine ⟨u⁻¹, -(u⁻¹ ^ (2 * N₂)) * x, g⁻¹, ?_, ?_, ?_⟩
    · let M' : Matrix (Fin 2) (Fin 2) F := !![(((u⁻¹ ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F), (N₁ : F) * ((-(u⁻¹ ^ (2 * N₂)) * x : 𝓞 F) : F); 0, 1]
      have hu_mul : (((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F) * (((u⁻¹ ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F) = 1 := by
        calc (((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F) * (((u⁻¹ ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F)
            = (((((u ^ (2 * N₂)) * (u⁻¹ ^ (2 * N₂)) : (𝓞 F)ˣ) : 𝓞 F) : F)) := by push_cast; rfl
          _ = 1 := by rw [← mul_pow, mul_inv_cancel, one_pow]; simp
      have hcancel : (u ^ (2 * N₂) : (𝓞 F)ˣ).1 * (-(u⁻¹ ^ (2 * N₂) : (𝓞 F)ˣ).1 * x) = -x := by
        rw [neg_mul, mul_neg, ← mul_assoc, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one, one_mul]
      have hprod : g.1 * M' = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M', hg]
        have huF : ((u : 𝓞 F) : F) ≠ 0 := by exact_mod_cast u.ne_zero
        field_simp; ring
      calc (g⁻¹ : GL (Fin 2) F).1 = (g⁻¹ : GL (Fin 2) F).1 * (g.1 * M') := by rw [hprod, mul_one]
        _ = ((g⁻¹ : GL (Fin 2) F).1 * g.1) * M' := (Matrix.mul_assoc _ _ _).symm
        _ = M' := by rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel]; simp
    · have hinv : σ⁻¹ * g⁻¹ * σ = (σ⁻¹ * g * σ)⁻¹ := by group
      exact hinv ▸ (Gamma P 𝔫 c).inv_mem hγ
    · rw [← QuotientGroup.mk_inv]; congr 1; apply Subtype.ext; simp only [InvMemClass.coe_inv]; group


lemma exists_orbit_shimizu_rep (P : PolarizationData F) {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c : NarrowClassGroup F) {σ : GL (Fin 2) F} (hσ : σ ∈ GL2Plus F)
    {T Cσ Mφ c_bal : ℝ} (hCσ : 0 < Cσ) (hc_bal : 0 < c_bal)
    {N₀ N₁ N₂ : ℕ} (hN₀ : N₀ ≠ 0) (hN₁ : 0 < N₁)
    (F_D : Finset {D : F // NumberField.IsTotallyPositive D})
    (hstab : ∀ (u : (𝓞 F)ˣ) (x : 𝓞 F),
      let M : Matrix (Fin 2) (Fin 2) F := !![(((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F), (N₁ : F) * (x : F); 0, 1]
      ∃ (g : GL (Fin 2) F), (g : Matrix (Fin 2) (Fin 2) F) = M ∧
        σ⁻¹ * g * σ ∈ Gamma P 𝔫 c ∧ (σ⁻¹ * g * σ) • cuspOfBottomRow σ = cuspOfBottomRow σ)
    (hfin : ∀ y : GL2PlusQuot 𝔫,
      φ ((componentRep P c)⁻¹ * diagEmb y.out.1 * componentRep P c) ≠ 0 →
      ∃ γ : GL2Plus F, QuotientGroup.mk γ = y ∧
        ⟨(γ.1.det : F), mem_GL2Plus_iff.mp γ.2⟩ ∈ F_D ∧
        ∀ i j : Fin 2, IsIntegral ℤ ((N₀ : F) * (σ * γ.1 * σ⁻¹).1 i j))
    (hbal : ∀ x : F, x ≠ 0 → ∃ u : (𝓞 F)ˣ, ∀ τ : InfinitePlace F,
      |realEmb τ ((((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F)⁻¹ * x)| ≤
        c_bal * |(Algebra.norm ℚ x : ℝ)| ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)))
    (hMφ_le : ∀ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], ‖φ g‖ₑ ≤ ENNReal.ofReal Mφ)
    (hH_conj : ∀ w : HilbertHalfSpace F, σ⁻¹ • w ∈ cuspHoroball P c (cuspOfBottomRow σ) T ↔ T * Cσ < prodIm w) :
    let S₀ := cuspStabSubgroup P 𝔫 c σ N₁ N₂
    let Y := {y : GL2PlusQuot 𝔫 // (σ * y.out.1 * σ⁻¹).1 1 0 ≠ 0}
    letI : MulAction S₀ Y :=
      { smul := fun s y ↦ ⟨s.1 • y.1, pGamma_smul_offDiag P 𝔫 c (by rcases s.2 with ⟨u, x, g, hg, hγ, hq⟩; rw [hq]; obtain ⟨g', hg', _, hfix⟩ := hstab u x; obtain rfl : g = g' := Units.ext (hg.trans hg'.symm); exact hfix) y.2⟩
        one_smul := fun y ↦ Subtype.ext (one_smul _ y.1)
        mul_smul := fun s₁ s₂ y ↦ Subtype.ext (mul_smul s₁.1 s₂.1 y.1) }
    let H := cuspHoroball P c (cuspOfBottomRow σ) T
    let f : Y → HilbertHalfSpace F → ℝ≥0∞ := fun y z ↦ H.indicator (fun z ↦ ‖bergmanDiag P k φ c y.1.out.1 z‖ₑ) z
    let O_nz := {o : MulAction.orbitRel.Quotient S₀ Y // φ ((componentRep P c)⁻¹ * diagEmb o.out.1.out.1 * componentRep P c) ≠ 0}
    let F_D_int := {D : {D : F // NumberField.IsTotallyPositive D} // D ∈ F_D ∧ IsIntegral ℤ ((N₀ : F) ^ 2 * D.1)}
    let BalancedC := {x : F // x ≠ 0 ∧ IsIntegral ℤ ((N₀ : F) * x) ∧
      ∀ τ : InfinitePlace F, |realEmb τ x| ≤ c_bal * |(Algebra.norm ℚ x : ℝ)| ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))}
    let N₁' : 𝓞 F := (N₁ : 𝓞 F)
    let PairSet (D : F_D_int) (cv : BalancedC) :=
      let c' : 𝓞 F := ⟨(N₀ : F) * cv.1, cv.2.2.1⟩; let D' : 𝓞 F := ⟨(N₀ : F) ^ 2 * D.1.1, D.2.2⟩
      let I := Ideal.span ({c' * N₁'} : Set (𝓞 F)); let J := Ideal.span ({c'} : Set (𝓞 F))
      let π : (𝓞 F ⧸ I) →+* (𝓞 F ⧸ J) := Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right c' N₁'))
      {p : (𝓞 F ⧸ I) × (𝓞 F ⧸ I) // π p.1 * π p.2 = Ideal.Quotient.mk J D'}
    let Idx := Σ (D : F_D_int) (cv : BalancedC) (_p : PairSet D cv), 𝓞 F
    let matOf (idx : Idx) : Matrix (Fin 2) (Fin 2) F :=
      let a := ((idx.2.2.1.1.1.out : 𝓞 F) : F) / (N₀ : F); let cv := idx.2.1.1
      let d := ((idx.2.2.1.1.2.out : 𝓞 F) : F) / (N₀ : F) + cv * ((N₁ : F) * (idx.2.2.2 : F))
      !![a, (a * d - idx.1.1.1) / cv; cv, d]
    let M₂Of (idx : Idx) : GL (Fin 2) F :=
      Matrix.GeneralLinearGroup.mk'' (matOf idx) (IsUnit.mk0 _ (by
        have hdet : (matOf idx).det = idx.1.1.1 := by
          simp only [matOf, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [idx.2.1.2.1]; ring
        rw [hdet]; intro h0
        have := NumberField.isTotallyPositive_iff.mp idx.1.1.2 (Classical.arbitrary _) (NumberField.IsTotallyReal.isReal _)
        rw [h0, map_zero] at this; exact lt_irrefl 0 this))
    ∀ o : O_nz, ∃ (idx : Idx) (γ₂ : GL2Plus F) (h10 : (σ * γ₂.1 * σ⁻¹).1 1 0 ≠ 0),
      (σ * γ₂.1 * σ⁻¹ : Matrix (Fin 2) (Fin 2) F) = matOf idx ∧
      o.1 = Quotient.mk'' ⟨QuotientGroup.mk γ₂, by
        obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F)) γ₂
        obtain ⟨⟨α, hα⟩, _⟩ := a.2
        have hα' : a.1.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) α := hα.symm
        have hsc : σ * a.1.1 * σ⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
          have : σ * a.1.1 = a.1.1 * σ := Units.ext (Matrix.ext fun i j ↦ by
            rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, hα']
            fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
          rw [this, mul_inv_cancel_right, hα']
        have heq : (σ * (QuotientGroup.mk γ₂ : GL2PlusQuot 𝔫).out.1 * σ⁻¹).1 1 0 = (σ * γ₂.1 * σ⁻¹).1 1 0 * α := by
          have ha' : (QuotientGroup.mk γ₂ : GL2PlusQuot 𝔫).out.1 = γ₂.1 * a.1.1 := congrArg Subtype.val ha
          rw [ha', show σ * (γ₂.1 * a.1.1) * σ⁻¹ = (σ * γ₂.1 * σ⁻¹) * (σ * a.1.1 * σ⁻¹) by group,
            Matrix.GeneralLinearGroup.coe_mul, hsc, Matrix.mul_apply, Fin.sum_univ_two]; simp [Matrix.GeneralLinearGroup.coe_scalar]
        rw [heq]; exact mul_ne_zero h10 α.ne_zero⟩ ∧
      ∫⁻ z, f o.1.out z ∂volume ≤ ENNReal.ofReal Mφ *
        ∫⁻ w : HilbertHalfSpace F, {w : HilbertHalfSpace F | T * Cσ < prodIm w}.indicator (fun w ↦ ‖bergmanDiagArch k (M₂Of idx) w‖ₑ) w ∂volume := by
  intro S₀ Y H f O_nz F_D_int BalancedC N₁' PairSet Idx matOf M₂Of o
  let S := MulAction.stabilizer (projGamma P 𝔫 c) (cuspOfBottomRow σ)
  have hS₀ : S₀ ≤ S := fun q hq ↦ by
    rcases hq with ⟨u, x, g, hg, hγ, rfl⟩
    obtain ⟨g', hg', _, hfix⟩ := hstab u x; have : g' = g := Units.ext (hg'.trans hg.symm); subst this; exact hfix
  let _ : MulAction S₀ Y :=
    { smul := fun s y ↦ ⟨s.1 • y.1, pGamma_smul_offDiag P 𝔫 c (hS₀ s.2) y.2⟩
      one_smul := fun y ↦ Subtype.ext (one_smul (projGamma P 𝔫 c) y.1)
      mul_smul := fun s₁ s₂ y ↦ Subtype.ext (mul_smul s₁.1 s₂.1 y.1) }
  have hH_meas : MeasurableSet H := measurableSet_cuspHoroball P c (cuspOfBottomRow σ) T
  have hH_smul (q : projGamma P 𝔫 c) (hq : q ∈ S) (z : HilbertHalfSpace F) : q • z ∈ H ↔ z ∈ H := by
    obtain ⟨δ, hδ⟩ := QuotientGroup.mk_surjective q
    have hδ_fix : (δ.1 : GL (Fin 2) F) • cuspOfBottomRow σ = cuspOfBottomRow σ := by
      have hq' : q • cuspOfBottomRow σ = cuspOfBottomRow σ := hq; rw [← hδ] at hq'; exact hq'
    change T < siegelHeightCusp P c (q • z) (cuspOfBottomRow σ) ↔ T < siegelHeightCusp P c z (cuspOfBottomRow σ)
    rw [← hδ]; change T < siegelHeightCusp P c (δ.1 • z) (cuspOfBottomRow σ) ↔ _
    have h_eq : siegelHeightCusp P c (δ.1 • z) (cuspOfBottomRow σ) = siegelHeightCusp P c z (cuspOfBottomRow σ) := by
      conv_lhs => rhs; rw [← hδ_fix]
      exact siegelHeightCusp_smul P 𝔫 c δ.2 z (cuspOfBottomRow σ)
    rw [h_eq]
  have hf_inv (s : S₀) (y : Y) (z : HilbertHalfSpace F) : f (s • y) (s • z) = f y z := by
    change H.indicator (fun z ↦ ‖bergmanDiag P k φ c (s.1 • y.1).out.1 z‖ₑ) (s.1 • z) =
      H.indicator (fun z ↦ ‖bergmanDiag P k φ c y.1.out.1 z‖ₑ) z
    by_cases hz : z ∈ H
    · rw [Set.indicator_of_mem ((hH_smul s.1 (hS₀ s.2) z).mpr hz), Set.indicator_of_mem hz]
      exact pGamma_smul_bergmanDiag_eNorm P k 𝔫 hφ c s.1 y.1 z
    · rw [Set.indicator_of_notMem (mt (hH_smul s.1 (hS₀ s.2) z).mp hz), Set.indicator_of_notMem hz]
  have _ : 0 < Cσ ∧ 0 < c_bal ∧ 0 < N₁ := ⟨hCσ, hc_bal, hN₁⟩
  obtain ⟨γ₀, hγ₀_eq, hγ₀_det, hγ₀_int⟩ := hfin o.1.out.1 o.2
  let M₀ := σ * γ₀.1 * σ⁻¹
  have hM₀_10 : M₀.1 1 0 ≠ 0 := by
    intro h0; apply o.1.out.2
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F)) γ₀
    obtain ⟨⟨α, hα⟩, _⟩ := a.2
    have hα' : a.1.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) α := hα.symm
    have hsc : σ * a.1.1 * σ⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
      have : σ * a.1.1 = a.1.1 * σ := Units.ext (Matrix.ext fun i j ↦ by
        rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, hα']
        fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
      rw [this, mul_inv_cancel_right, hα']
    have ha' : o.1.out.1.out.1 = γ₀.1 * a.1.1 := by rw [← hγ₀_eq]; exact congrArg Subtype.val ha
    rw [ha', show σ * (γ₀.1 * a.1.1) * σ⁻¹ = M₀ * (σ * a.1.1 * σ⁻¹) by dsimp [M₀]; group,
      Matrix.GeneralLinearGroup.coe_mul, hsc, Matrix.mul_apply, Fin.sum_univ_two]
    simp [Matrix.GeneralLinearGroup.coe_scalar, h0]
  obtain ⟨u, hu⟩ := hbal (M₀.1 1 0) hM₀_10
  obtain ⟨g_V, hg_V_mat, hg_V_γ, hg_V_fix⟩ := hstab u 0
  have hs_V_mem : QuotientGroup.mk ⟨σ⁻¹ * g_V * σ, hg_V_γ⟩ ∈ S₀ := ⟨u, 0, g_V, by simpa using hg_V_mat, hg_V_γ, rfl⟩
  let s_V : S₀ := ⟨QuotientGroup.mk ⟨σ⁻¹ * g_V * σ, hg_V_γ⟩, hs_V_mem⟩
  have hg_V_inv : (g_V⁻¹ : GL (Fin 2) F).1 = !![((((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F))⁻¹, 0; 0, 1] := by
    have hprod : g_V.1 * !![((((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F))⁻¹, 0; 0, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hg_V_mat]
    calc (g_V⁻¹ : GL (Fin 2) F).1 = (g_V⁻¹ : GL (Fin 2) F).1 * (g_V.1 * !![_⁻¹, 0; 0, 1]) := by rw [hprod, mul_one]
      _ = ((g_V⁻¹ : GL (Fin 2) F).1 * g_V.1) * !![_⁻¹, 0; 0, 1] := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel]; simp
  let γ₁ : GL2Plus F := ⟨(σ⁻¹ * g_V * σ) * γ₀.1 * (σ⁻¹ * g_V * σ)⁻¹, by
    rw [mem_GL2Plus_iff]; simp only [map_mul, map_inv, mul_inv_cancel_comm]; exact mem_GL2Plus_iff.mp γ₀.2⟩
  let M₁ := σ * γ₁.1 * σ⁻¹
  have hM₁_eq : M₁ = g_V * M₀ * g_V⁻¹ := by simp [M₁, γ₁, M₀]; group
  have hM₁_10 : M₁.1 1 0 = (((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F)⁻¹ * M₀.1 1 0 := by
    rw [hM₁_eq]; simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hg_V_mat, hg_V_inv,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have hu_inv_eq : ((((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F))⁻¹ = (((u⁻¹ ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F) := by
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    calc (((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F) * (((u⁻¹ ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F)
        = ((((u ^ (2 * N₂) * (u⁻¹ ^ (2 * N₂)) : (𝓞 F)ˣ) : 𝓞 F) : F)) := by push_cast; rfl
      _ = 1 := by rw [← mul_pow, mul_inv_cancel, one_pow]; simp
  have hM₁_int : ∀ i j : Fin 2, IsIntegral ℤ ((N₀ : F) * M₁.1 i j) := by
    have hu_int : IsIntegral ℤ (((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F) := RingOfIntegers.isIntegral_coe _
    have hu_inv_int : IsIntegral ℤ ((((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F))⁻¹ := by
      rw [hu_inv_eq]; exact RingOfIntegers.isIntegral_coe _
    have hu0' : (((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F) ≠ 0 := by exact_mod_cast (u ^ (2 * N₂)).ne_zero
    have hM₁_mat : M₁.1 = !![(((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F) * M₀.1 0 0 * (((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F)⁻¹,
        (((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F) * M₀.1 0 1;
        M₀.1 1 0 * (((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F)⁻¹, M₀.1 1 1] := by
      rw [hM₁_eq, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, hg_V_mat, hg_V_inv]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    intro i j; fin_cases i <;> fin_cases j <;> simp only [hM₁_mat, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · rw [show (N₀ : F) * ((((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F) * M₀.1 0 0 *
          (((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F)⁻¹) = (N₀ : F) * (σ * γ₀.1 * σ⁻¹).1 0 0 by
        dsimp [M₀]; field_simp [hu0']]
      exact hγ₀_int 0 0
    · rw [show (N₀ : F) * ((((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F) * M₀.1 0 1) =
          (((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F) * ((N₀ : F) * (σ * γ₀.1 * σ⁻¹).1 0 1) by dsimp [M₀]; ring]
      exact hu_int.mul (hγ₀_int 0 1)
    · rw [show (N₀ : F) * (M₀.1 1 0 * (((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F)⁻¹) =
          ((((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F))⁻¹ * ((N₀ : F) * (σ * γ₀.1 * σ⁻¹).1 1 0) by dsimp [M₀]; ring]
      exact hu_inv_int.mul (hγ₀_int 1 0)
    · dsimp [M₀]; exact hγ₀_int 1 1
  have hcv_ne : M₁.1 1 0 ≠ 0 := by rw [hM₁_10]; exact mul_ne_zero (inv_ne_zero (by exact_mod_cast (u ^ (2 * N₂)).ne_zero)) hM₀_10
  have hcv_norm : |(Algebra.norm ℚ (M₁.1 1 0) : ℝ)| = |(Algebra.norm ℚ (M₀.1 1 0) : ℝ)| := by
    rw [hM₁_10, map_mul, Rat.cast_mul, abs_mul]
    have huN : |(Algebra.norm ℚ ((((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F)⁻¹) : ℝ)| = 1 := by
      have h1 : |Algebra.norm ℤ ((u⁻¹ ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F)| = 1 := by
        rcases Int.isUnit_iff.mp ((u⁻¹ ^ (2 * N₂)).isUnit.map (Algebra.norm ℤ)) with h | h
        · rw [h]; norm_num
        · rw [h]; norm_num
      rw [hu_inv_eq, ← Algebra.coe_norm_int, Rat.cast_intCast, ← Int.cast_abs, h1, Int.cast_one]
    rw [huN, one_mul]
  let cv : BalancedC := ⟨M₁.1 1 0, hcv_ne, hM₁_int 1 0, fun τ ↦ by rw [hcv_norm, hM₁_10]; exact hu τ⟩
  have hD_int : IsIntegral ℤ ((N₀ : F) ^ 2 * (γ₀.1.det : F)) := by
    have hdet : (γ₀.1.det : F) = M₀.1 0 0 * M₀.1 1 1 - M₀.1 0 1 * M₀.1 1 0 := by
      have : (γ₀.1.det : F) = (M₀.1).det := by
        rw [← Matrix.GeneralLinearGroup.val_det_apply M₀]; dsimp [M₀]
        simp only [map_mul, map_inv, mul_inv_cancel_comm]
      rw [this, Matrix.det_fin_two]
    rw [hdet, show (N₀ : F) ^ 2 * (M₀.1 0 0 * M₀.1 1 1 - M₀.1 0 1 * M₀.1 1 0) =
      ((N₀ : F) * M₀.1 0 0) * ((N₀ : F) * M₀.1 1 1) - ((N₀ : F) * M₀.1 0 1) * ((N₀ : F) * M₀.1 1 0) by ring]
    exact ((hγ₀_int 0 0).mul (hγ₀_int 1 1)).sub ((hγ₀_int 0 1).mul (hγ₀_int 1 0))
  let D_o : F_D_int := ⟨⟨(γ₀.1.det : F), mem_GL2Plus_iff.mp γ₀.2⟩, hγ₀_det, hD_int⟩
  let c' : 𝓞 F := ⟨(N₀ : F) * cv.1, cv.2.2.1⟩; let D' : 𝓞 F := ⟨(N₀ : F) ^ 2 * D_o.1.1, D_o.2.2⟩
  let I := Ideal.span ({c' * N₁'} : Set (𝓞 F)); let J := Ideal.span ({c'} : Set (𝓞 F))
  let π : (𝓞 F ⧸ I) →+* (𝓞 F ⧸ J) := Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right c' N₁'))
  let a₁' : 𝓞 F := ⟨(N₀ : F) * M₁.1 0 0, hM₁_int 0 0⟩
  let q_a : 𝓞 F ⧸ I := Ideal.Quotient.mk I a₁'; let a₀' : 𝓞 F := q_a.out
  have hdiff_a : a₀' - a₁' ∈ I := Ideal.Quotient.eq.mp (by simp [a₀', q_a])
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hdiff_a
  obtain ⟨g_T, hg_T_mat, hg_T_γ, hg_T_fix⟩ := hstab 1 x
  have hs_T_mem : QuotientGroup.mk ⟨σ⁻¹ * g_T * σ, hg_T_γ⟩ ∈ S₀ := ⟨1, x, g_T, by simpa using hg_T_mat, hg_T_γ, rfl⟩
  let s_T : S₀ := ⟨QuotientGroup.mk ⟨σ⁻¹ * g_T * σ, hg_T_γ⟩, hs_T_mem⟩
  have hg_T_inv : (g_T⁻¹ : GL (Fin 2) F).1 = !![1, -((N₁ : F) * (x : F)); 0, 1] := by
    have hprod : g_T.1 * !![1, -((N₁ : F) * (x : F)); 0, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hg_T_mat]
    calc (g_T⁻¹ : GL (Fin 2) F).1 = (g_T⁻¹ : GL (Fin 2) F).1 * (g_T.1 * !![1, -((N₁ : F) * (x : F)); 0, 1]) := by rw [hprod, mul_one]
      _ = ((g_T⁻¹ : GL (Fin 2) F).1 * g_T.1) * !![1, -((N₁ : F) * (x : F)); 0, 1] := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel]; simp
  let γ₂ : GL2Plus F := ⟨(σ⁻¹ * g_T * σ) * γ₁.1 * (σ⁻¹ * g_T * σ)⁻¹, by
    rw [mem_GL2Plus_iff]; simp only [map_mul, map_inv, mul_inv_cancel_comm]; exact mem_GL2Plus_iff.mp γ₁.2⟩
  let M₂ := σ * γ₂.1 * σ⁻¹
  have hM₂_eq : M₂ = g_T * M₁ * g_T⁻¹ := by simp [M₂, γ₂, M₁]; group
  have hM₂_10 : M₂.1 1 0 = cv.1 := by
    rw [hM₂_eq]; simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hg_T_mat, hg_T_inv,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, cv]; ring
  have hM₂_00 : M₂.1 0 0 = (a₀' : F) / (N₀ : F) := by
    have ha₀_eq : (a₀' : F) = (N₀ : F) * M₁.1 0 0 + (N₀ : F) * cv.1 * ((N₁ : F) * (x : F)) := by
      have hx' : (a₀' : F) - (N₀ : F) * M₁.1 0 0 = ((N₀ : F) * cv.1 * (N₁ : F)) * (x : F) := by
        have h := congrArg (fun z : 𝓞 F ↦ (z : F)) hx
        simp only [map_sub, map_mul] at h; exact h
      linear_combination hx'
    have hN₀F : (N₀ : F) ≠ 0 := Nat.cast_ne_zero.mpr hN₀
    rw [hM₂_eq]; simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hg_T_mat, hg_T_inv]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_pow, Units.val_one, map_one, one_mul, mul_one]
    rw [ha₀_eq]; field_simp [hN₀F]; ring
  have hM₂_int : ∀ i j : Fin 2, IsIntegral ℤ ((N₀ : F) * M₂.1 i j) := by
    have hx_int : IsIntegral ℤ ((N₁ : F) * (x : F)) := by
      rw [show (N₁ : F) * (x : F) = ((N₁' * x : 𝓞 F) : F) by simp [N₁']]
      exact RingOfIntegers.isIntegral_coe (N₁' * x)
    intro i j; fin_cases i <;> fin_cases j <;> simp only [hM₂_eq, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two, hg_T_mat, hg_T_inv]
    · rw [show (N₀ : F) * _ = (N₀ : F) * M₁.1 0 0 + ((N₁ : F) * (x : F)) * ((N₀ : F) * M₁.1 1 0) by simp; ring]
      exact (hM₁_int 0 0).add (hx_int.mul (hM₁_int 1 0))
    · rw [show (N₀ : F) * _ = -((N₁ : F) * (x : F)) * ((N₀ : F) * M₁.1 0 0) - ((N₁ : F) * (x : F)) ^ 2 * ((N₀ : F) * M₁.1 1 0) +
        (N₀ : F) * M₁.1 0 1 + ((N₁ : F) * (x : F)) * ((N₀ : F) * M₁.1 1 1) by simp; ring]
      exact (((hx_int.neg.mul (hM₁_int 0 0)).sub ((hx_int.pow 2).mul (hM₁_int 1 0))).add (hM₁_int 0 1)).add (hx_int.mul (hM₁_int 1 1))
    · simpa using hM₁_int 1 0
    · rw [show (N₀ : F) * _ = -((N₁ : F) * (x : F)) * ((N₀ : F) * M₁.1 1 0) + (N₀ : F) * M₁.1 1 1 by simp; ring]
      exact (hx_int.neg.mul (hM₁_int 1 0)).add (hM₁_int 1 1)
  let d₂' : 𝓞 F := ⟨(N₀ : F) * M₂.1 1 1, hM₂_int 1 1⟩
  let b₂' : 𝓞 F := ⟨(N₀ : F) * M₂.1 0 1, hM₂_int 0 1⟩
  let q_d : 𝓞 F ⧸ I := Ideal.Quotient.mk I d₂'; let d₀' : 𝓞 F := q_d.out
  have hdiff_d : d₂' - d₀' ∈ I := Ideal.Quotient.eq.mp (by simp [d₀', q_d])
  obtain ⟨m, hm⟩ := Ideal.mem_span_singleton.mp hdiff_d
  have hM₂_11 : M₂.1 1 1 = (d₀' : F) / (N₀ : F) + cv.1 * ((N₁ : F) * (m : F)) := by
    have hm' : (N₀ : F) * M₂.1 1 1 - (d₀' : F) = ((N₀ : F) * cv.1 * (N₁ : F)) * (m : F) := by
      have h := congrArg (fun z : 𝓞 F ↦ (z : F)) hm
      simp only [map_sub, map_mul] at h; exact h
    have hN₀F : (N₀ : F) ≠ 0 := Nat.cast_ne_zero.mpr hN₀
    field_simp [hN₀F]; linear_combination hm'
  have hM₂_det : (M₂.1).det = D_o.1.1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply M₂]; dsimp [M₂, γ₂, γ₁, D_o]
    simp only [map_mul, map_inv, mul_inv_cancel_comm]
  have hM₂_01 : M₂.1 0 1 = (M₂.1 0 0 * M₂.1 1 1 - D_o.1.1) / cv.1 := by
    have hd : M₂.1 0 0 * M₂.1 1 1 - M₂.1 0 1 * cv.1 = D_o.1.1 := by rw [← hM₂_det, Matrix.det_fin_two, hM₂_10]
    rw [eq_div_iff hcv_ne]; linear_combination -hd
  have hp_eq : π q_a * π q_d = Ideal.Quotient.mk J D' := by
    have hπ_a : π q_a = Ideal.Quotient.mk J a₀' := by
      have ha₀_q : Ideal.Quotient.mk I a₀' = q_a := Quotient.out_eq q_a; rw [← ha₀_q]; rfl
    have hπ_d : π q_d = Ideal.Quotient.mk J d₂' := by simp [q_d, π, Ideal.Quotient.factor_mk]
    rw [hπ_a, hπ_d, ← map_mul, Ideal.Quotient.eq]
    refine Ideal.mem_span_singleton.mpr ⟨b₂', ?_⟩
    apply Subtype.ext; change (a₀' : F) * (d₂' : F) - (D' : F) = ((c' : F) * (b₂' : F))
    have hdet_int : M₂.1 0 0 * M₂.1 1 1 - M₂.1 0 1 * cv.1 = D_o.1.1 := by rw [← hM₂_det, Matrix.det_fin_two, hM₂_10]
    calc (a₀' : F) * (d₂' : F) - (D' : F) = ((N₀ : F) * M₂.1 0 0) * ((N₀ : F) * M₂.1 1 1) - (N₀ : F) ^ 2 * D_o.1.1 := by
          change (a₀' : F) * ((N₀ : F) * M₂.1 1 1) - (N₀ : F) ^ 2 * D_o.1.1 = _
          rw [hM₂_00, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN₀)]
      _ = (N₀ : F) ^ 2 * (M₂.1 0 0 * M₂.1 1 1 - D_o.1.1) := by ring
      _ = (N₀ : F) ^ 2 * (M₂.1 0 1 * cv.1) := by rw [← hdet_int]; ring
      _ = ((N₀ : F) * cv.1) * ((N₀ : F) * M₂.1 0 1) := by ring
  let idx : Idx := ⟨D_o, cv, ⟨(q_a, q_d), hp_eq⟩, m⟩
  have hmat : (σ * γ₂.1 * σ⁻¹ : Matrix (Fin 2) (Fin 2) F) = matOf idx := by
    change M₂.1 = matOf idx; ext i j; fin_cases i <;> fin_cases j <;> simp [matOf, idx, hM₂_00, hM₂_01, hM₂_10, hM₂_11, a₀', d₀']
  have ho_eq_mk : (s_T * s_V) • o.1.out = ⟨QuotientGroup.mk γ₂, by
      obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F)) γ₂
      obtain ⟨⟨α, hα⟩, _⟩ := a.2
      have hα' : a.1.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) α := hα.symm
      have hsc : σ * a.1.1 * σ⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
        have : σ * a.1.1 = a.1.1 * σ := Units.ext (Matrix.ext fun i j ↦ by
          rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, hα']
          fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
        rw [this, mul_inv_cancel_right, hα']
      have heq : (σ * (QuotientGroup.mk γ₂ : GL2PlusQuot 𝔫).out.1 * σ⁻¹).1 1 0 = M₂.1 1 0 * α := by
        have ha' : (QuotientGroup.mk γ₂ : GL2PlusQuot 𝔫).out.1 = γ₂.1 * a.1.1 := congrArg Subtype.val ha
        rw [ha', show σ * (γ₂.1 * a.1.1) * σ⁻¹ = M₂ * (σ * a.1.1 * σ⁻¹) by dsimp [M₂]; group,
          Matrix.GeneralLinearGroup.coe_mul, hsc, Matrix.mul_apply, Fin.sum_univ_two]
        simp [Matrix.GeneralLinearGroup.coe_scalar]
      rw [heq, hM₂_10]; exact mul_ne_zero hcv_ne α.ne_zero⟩ := by
    apply Subtype.ext; rw [mul_smul]; change s_T.1 • (s_V.1 • o.1.out.1) = QuotientGroup.mk γ₂
    rw [← hγ₀_eq]; rfl
  have ho_eq : o.1 = Quotient.mk'' ((s_T * s_V) • o.1.out) :=
    (Quotient.out_eq o.1).symm.trans (Quotient.sound ⟨(s_T * s_V)⁻¹, by
      change (s_T * s_V)⁻¹ • (s_T * s_V) • o.1.out = o.1.out; rw [← mul_smul, inv_mul_cancel, one_smul]⟩)
  refine ⟨idx, γ₂, by change M₂.1 1 0 ≠ 0; rw [hM₂_10]; exact hcv_ne, hmat, by rw [ho_eq, ho_eq_mk], ?_⟩
  have hint_eq : ∫⁻ z, f o.1.out z ∂volume = ∫⁻ z in H, ‖bergmanDiag P k φ c γ₂.1 z‖ₑ ∂volume := by
    obtain ⟨δ, hδ⟩ := QuotientGroup.mk_surjective (s_T * s_V).1
    have hsmul_eq : (fun z : HilbertHalfSpace F ↦ ((s_T * s_V).1 : projGamma P 𝔫 c) • z) = fun z ↦ δ.1 • z :=
      funext fun z ↦ by rw [← hδ]; rfl
    have hs_meas : Measurable (fun z : HilbertHalfSpace F ↦ ((s_T * s_V).1 : projGamma P 𝔫 c) • z) := by
      rw [hsmul_eq]; exact (continuous_pi fun τ ↦ (continuous_const_smul (toGLReal τ δ.1)).comp (continuous_apply τ)).measurable
    have hmp_s : MeasurePreserving (fun z : HilbertHalfSpace F ↦ (s_T * s_V).1 • z) volume volume := by
      rw [hsmul_eq]; exact measurePreserving_gl2_hilbertHalfSpace δ.1
    calc ∫⁻ z, f o.1.out z ∂volume = ∫⁻ z, f ((s_T * s_V) • o.1.out) ((s_T * s_V).1 • z) ∂volume := by
          refine lintegral_congr fun z ↦ (hf_inv (s_T * s_V) o.1.out z).symm
      _ = ∫⁻ z, f ((s_T * s_V) • o.1.out) z ∂volume := hmp_s.lintegral_comp_emb ⟨fun z₁ z₂ h ↦ by
          exact (inv_smul_smul (s_T * s_V).1 z₁).symm.trans ((congrArg ((s_T * s_V).1⁻¹ • ·) h).trans (inv_smul_smul _ _)),
          hs_meas, fun s hs ↦ by
          have heq : (fun z ↦ (s_T * s_V).1 • z) '' s = (fun z ↦ (s_T * s_V).1⁻¹ • z) ⁻¹' s := by
            ext z; exact ⟨fun ⟨w, hw, hzw⟩ ↦ by dsimp only at hzw ⊢; simp only [Set.mem_preimage]; rw [← hzw, inv_smul_smul]; exact hw,
              fun hz ↦ ⟨_, hz, smul_inv_smul _ _⟩⟩
          rw [heq]; obtain ⟨δ', hδ'⟩ := QuotientGroup.mk_surjective (s_T * s_V).1⁻¹
          rw [show (fun z : HilbertHalfSpace F ↦ (s_T * s_V).1⁻¹ • z) = fun z ↦ δ'.1 • z from funext fun z ↦ by rw [← hδ']; rfl]
          exact (continuous_pi (fun τ ↦ (continuous_const_smul (toGLReal τ δ'.1)).comp (continuous_apply τ))).measurable hs⟩ _
      _ = ∫⁻ z in H, ‖bergmanDiag P k φ c γ₂.1 z‖ₑ ∂volume := by
          rw [lintegral_indicator hH_meas]; refine setLIntegral_congr_fun hH_meas fun z _ ↦ ?_
          rw [ho_eq_mk]; obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F)) γ₂
          rw [show (QuotientGroup.mk γ₂).out.1 = γ₂.1 * a.1.1 from congrArg Subtype.val ha]
          exact bergmanDiag_mul_center_norm P k 𝔫 hφ c γ₂.2 a.2 z
  rw [hint_eq]
  have hmp_σ : MeasurePreserving (fun w : HilbertHalfSpace F ↦ σ⁻¹ • w) volume volume := measurePreserving_gl2_hilbertHalfSpace σ⁻¹
  rw [← lintegral_indicator hH_meas]
  calc ∫⁻ z, H.indicator (fun z ↦ ‖bergmanDiag P k φ c γ₂.1 z‖ₑ) z ∂volume
      = ∫⁻ w, H.indicator (fun z ↦ ‖bergmanDiag P k φ c γ₂.1 z‖ₑ) (σ⁻¹ • w) ∂volume := by
        rw [← hmp_σ.lintegral_comp_emb ⟨fun w₁ w₂ h ↦ by have := congrArg (σ • ·) h; simpa using this,
          (continuous_pi fun τ ↦ (continuous_const_smul (toGLReal τ σ⁻¹)).comp (continuous_apply τ)).measurable,
          fun s hs ↦ by
            have heq : (fun w ↦ σ⁻¹ • w) '' s = (fun w ↦ σ • w) ⁻¹' s := by
              ext w; exact ⟨fun ⟨u, hu, huw⟩ ↦ by simpa [← huw] using hu, fun hw ↦ ⟨_, hw, inv_smul_smul _ _⟩⟩
            rw [heq]; exact (continuous_pi fun τ ↦ (continuous_const_smul (toGLReal τ σ)).comp (continuous_apply τ)).measurable hs⟩ _]
    _ ≤ ∫⁻ w, {w : HilbertHalfSpace F | T * Cσ < prodIm w}.indicator (fun w ↦ ENNReal.ofReal Mφ * ‖bergmanDiagArch k (σ * γ₂.1 * σ⁻¹) w‖ₑ) w ∂volume := by
        refine lintegral_mono fun w ↦ ?_
        by_cases hw : T * Cσ < prodIm w
        · have hwH : σ⁻¹ • w ∈ H := (hH_conj w).mpr hw
          rw [Set.indicator_of_mem hwH, Set.indicator_of_mem hw, bergmanDiag, eNorm_mul,
            ← bergmanDiagArch_conj_smul k hσ γ₂.2 (σ⁻¹ • w), smul_inv_smul]
          exact mul_le_mul_of_nonneg_right (hMφ_le _) bot_le
        · rw [Set.indicator_of_notMem (mt (hH_conj w).mp hw), Set.indicator_of_notMem hw]
    _ = ENNReal.ofReal Mφ * ∫⁻ w, {w : HilbertHalfSpace F | T * Cσ < prodIm w}.indicator
          (fun w ↦ ‖bergmanDiagArch k (σ * γ₂.1 * σ⁻¹) w‖ₑ) w ∂volume := by
        have hHw : MeasurableSet {w : HilbertHalfSpace F | T * Cσ < prodIm w} :=
          measurableSet_lt measurable_const (by unfold prodIm; fun_prop)
        rw [show (fun w : HilbertHalfSpace F ↦ {w : HilbertHalfSpace F | T * Cσ < prodIm w}.indicator
            (fun w ↦ ENNReal.ofReal Mφ * ‖bergmanDiagArch k (σ * γ₂.1 * σ⁻¹) w‖ₑ) w) =
            fun w ↦ ENNReal.ofReal Mφ * ({w : HilbertHalfSpace F | T * Cσ < prodIm w}.indicator
              (fun w ↦ ‖bergmanDiagArch k (σ * γ₂.1 * σ⁻¹) w‖ₑ) w) from
          funext fun w ↦ by by_cases hw : T * Cσ < prodIm w <;> simp [hw],
          lintegral_const_mul _ ((continuous_bergmanDiagArch_cusp k (σ * γ₂.1 * σ⁻¹)).measurable.eNorm.indicator hHw)]
    _ = ENNReal.ofReal Mφ * ∫⁻ w, {w : HilbertHalfSpace F | T * Cσ < prodIm w}.indicator
          (fun w ↦ ‖bergmanDiagArch k (M₂Of idx) w‖ₑ) w ∂volume := by
        rw [show σ * γ₂.1 * σ⁻¹ = M₂Of idx from Units.ext hmat]

end Lib.HilbertGalois
