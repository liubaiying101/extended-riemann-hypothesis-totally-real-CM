module

public import Lib.HilbertGalois.Quaternion.IndefQuotMeasure
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

abbrev IndefWeightIdx (τ₀ : InfinitePlace F) (w : QuatWeight F) : Type _ :=
  ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)

def indefWeightBasis (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (α : IndefWeightIdx τ₀ w) : IndefWeightSpace F τ₀ w :=
  fun idx ↦ if idx = α then (((indefWeightDiag D τ₀ w α) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) else 0

lemma indefWeightBasis_diag_mul (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (α : IndefWeightIdx τ₀ w) :
    (indefWeightDiag D τ₀ w α : ℂ) *
        (((indefWeightDiag D τ₀ w α) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (((indefWeightDiag D τ₀ w α) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = 1 := by
  have hpos : 0 < indefWeightDiag D τ₀ w α := indefWeightDiag_pos D τ₀ w α
  rw [mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hpos]
  norm_num [Real.rpow_neg_one]
  exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')

lemma indefWeightInner_basis_apply (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (α : IndefWeightIdx τ₀ w) (u : IndefWeightSpace F τ₀ w) :
    indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) u =
      (indefWeightDiag D τ₀ w α : ℂ) *
        (((indefWeightDiag D τ₀ w α) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * u α := by
  simp only [indefWeightInner, indefWeightBasis]
  rw [Finset.sum_eq_single α (fun idx _ hne ↦ by simp [hne]) (fun h ↦ absurd (Finset.mem_univ α) h)]
  simp [Complex.conj_ofReal]

lemma indefWeightInner_basis_self (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (α : IndefWeightIdx τ₀ w) :
    indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) (indefWeightBasis D τ₀ w α) = 1 := by
  rw [indefWeightInner_basis_apply]
  simpa [indefWeightBasis] using indefWeightBasis_diag_mul D τ₀ w α

lemma indefWeightInner_sum_basis (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (u v : IndefWeightSpace F τ₀ w) :
    ∑ α : IndefWeightIdx τ₀ w,
        conj (indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) u) *
          indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) v =
      indefWeightInner D τ₀ w u v := by
  simp_rw [indefWeightInner_basis_apply, indefWeightInner]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [map_mul, Complex.conj_ofReal]
  calc (indefWeightDiag D τ₀ w α : ℂ) *
          (((indefWeightDiag D τ₀ w α) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * conj (u α) *
          ((indefWeightDiag D τ₀ w α : ℂ) *
            (((indefWeightDiag D τ₀ w α) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * v α)
      = ((indefWeightDiag D τ₀ w α : ℂ) *
            (((indefWeightDiag D τ₀ w α) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (((indefWeightDiag D τ₀ w α) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
          ((indefWeightDiag D τ₀ w α : ℂ) * conj (u α) * v α) := by ring
    _ = _ := by rw [indefWeightBasis_diag_mul, one_mul]

lemma trace_indefWeight_eq (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (L : Module.End ℂ (IndefWeightSpace F τ₀ w)) :
    ∑ α : IndefWeightIdx τ₀ w,
        indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) (L (indefWeightBasis D τ₀ w α)) =
      LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) L := by
  let e_std := Pi.basisFun ℂ (IndefWeightIdx τ₀ w)
  have he (α : IndefWeightIdx τ₀ w) :
      indefWeightBasis D τ₀ w α =
        (((indefWeightDiag D τ₀ w α) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • e_std α := by
    ext idx
    simp only [indefWeightBasis, Pi.smul_apply, smul_eq_mul, e_std, Pi.basisFun_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, eq_comm]
  rw [LinearMap.trace_eq_matrix_trace ℂ e_std L, Matrix.trace]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [indefWeightInner_basis_apply, he α, map_smul, Pi.smul_apply, smul_eq_mul]
  calc (indefWeightDiag D τ₀ w α : ℂ) *
          (((indefWeightDiag D τ₀ w α) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((((indefWeightDiag D τ₀ w α) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * L (e_std α) α)
      = ((indefWeightDiag D τ₀ w α : ℂ) *
            (((indefWeightDiag D τ₀ w α) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (((indefWeightDiag D τ₀ w α) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * L (e_std α) α := by ring
    _ = LinearMap.toMatrix e_std e_std L α α := by
        rw [indefWeightBasis_diag_mul, one_mul, LinearMap.toMatrix_apply, Pi.basisFun_repr]

lemma indefWeightInner_conj_symm (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (u v : IndefWeightSpace F τ₀ w) :
    conj (indefWeightInner D τ₀ w u v) = indefWeightInner D τ₀ w v u := by
  simp only [indefWeightInner, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma norm_indefWeight_le (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (u : IndefWeightSpace F τ₀ w) :
    ‖u‖ ≤ Real.sqrt ((∑ idx : IndefWeightIdx τ₀ w, (indefWeightDiag D τ₀ w idx)⁻¹) + 1) *
      Real.sqrt (indefWeightInner D τ₀ w u u).re := by
  let C_d : ℝ := (∑ idx : IndefWeightIdx τ₀ w, (indefWeightDiag D τ₀ w idx)⁻¹) + 1
  have hC_pos : 0 < C_d :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (indefWeightDiag_pos D τ₀ w i).le) zero_lt_one
  have hre : 0 ≤ (indefWeightInner D τ₀ w u u).re := by
    rw [indefWeightInner_self_eq, Complex.ofReal_re]
    exact Finset.sum_nonneg fun idx _ ↦ mul_nonneg (indefWeightDiag_pos D τ₀ w idx).le (Complex.normSq_nonneg _)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr fun idx ↦ ?_
  have hdiag_pos := indefWeightDiag_pos D τ₀ w idx
  have hle_sum : indefWeightDiag D τ₀ w idx * Complex.normSq (u idx) ≤
      (indefWeightInner D τ₀ w u u).re := by
    rw [indefWeightInner_self_eq, Complex.ofReal_re]
    exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (indefWeightDiag_pos D τ₀ w i).le (Complex.normSq_nonneg _))
      (Finset.mem_univ idx)
  have hinv_le : (indefWeightDiag D τ₀ w idx)⁻¹ ≤ C_d := by
    have h1 := Finset.single_le_sum (fun i _ ↦ inv_nonneg.mpr (indefWeightDiag_pos D τ₀ w i).le)
      (Finset.mem_univ idx)
    dsimp only [C_d]; linarith
  have hsq : ‖u idx‖ ^ 2 ≤ (Real.sqrt C_d * Real.sqrt (indefWeightInner D τ₀ w u u).re) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC_pos.le, Real.sq_sqrt hre, Complex.sq_norm]
    calc Complex.normSq (u idx)
        = (indefWeightDiag D τ₀ w idx)⁻¹ * (indefWeightDiag D τ₀ w idx * Complex.normSq (u idx)) := by
          field_simp [hdiag_pos.ne']
      _ ≤ C_d * (indefWeightInner D τ₀ w u u).re :=
          mul_le_mul hinv_le hle_sum (mul_nonneg hdiag_pos.le (Complex.normSq_nonneg _)) hC_pos.le
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hsq

lemma indefWeightScale_mul (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (γ₁ γ₂ : D.Carrierˣ) :
    indefWeightScale D τ₀ w (γ₁ * γ₂) = indefWeightScale D τ₀ w γ₁ * indefWeightScale D τ₀ w γ₂ := by
  simp only [indefWeightScale, Units.val_mul, map_mul, abs_mul, mul_zpow, Finset.prod_mul_distrib]

lemma indefWeightScale_one (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F) :
    indefWeightScale D τ₀ w 1 = 1 := by
  simp [indefWeightScale]

lemma indefWeightScale_pos (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) (w : QuatWeight F) (γ : D.Carrierˣ) :
    0 < indefWeightScale D τ₀ w γ :=
  Finset.prod_pos fun τ _ ↦ zpow_pos (abs_pos.mpr
    (nrd_pos_of_ramInfPlace D τ.1 (hcurve.2 τ.1 τ.2) γ.ne_zero).ne') _

lemma indefWeightScale_inv_mul (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (w : QuatWeight F) (γ : D.Carrierˣ) :
    indefWeightScale D τ₀ w γ⁻¹ * indefWeightScale D τ₀ w γ = 1 := by
  rw [← indefWeightScale_mul, inv_mul_cancel, indefWeightScale_one]

lemma indefCenterUnitsIn_props (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) {a₀ : D.plusGroup τ₀} (ha₀ : a₀ ∈ D.indefCenterUnitsIn τ₀ K)
    (g : D.QuatAdelic) :
    ∃ a : Fˣ, a₀.1 = D.centerUnitsHom a ∧ D.diagEmb a₀.1 ∈ K ∧
      D.diagEmb a₀.1 * g = g * D.diagEmb a₀.1 := by
  obtain ⟨⟨a, ha⟩, haK⟩ := ha₀
  have ha' : (a₀ : D.Carrierˣ) = D.centerUnitsHom a := ha.symm
  refine ⟨a, ha', haK, Units.ext <| QuaternionAlgebra.ext ?_ ?_ ?_ ?_⟩
  all_goals rw [ha']; simp [QuatAlg.diagEmb, QuatAlg.centerUnitsHom, quatMap]; ring

lemma indefCenterUnitsIn_le_indefCosetStab (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) (q : D.QuatAdelic) :
    D.indefCenterUnitsIn τ₀ K ≤ D.indefCosetStab τ₀ K q := by
  intro a₀ ha₀
  obtain ⟨_, _, haK, hcomm⟩ := indefCenterUnitsIn_props D τ₀ K ha₀ q
  refine ⟨D.diagEmb a₀.1, haK, Units.ext ?_⟩
  change (q * D.diagEmb a₀.1 * q⁻¹).val = (D.diagEmb a₀.1).val
  rw [← hcomm, mul_assoc, mul_inv_cancel, mul_one]

def plusGroupQuotEquiv (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) (q : D.QuatAdelic) :
    (D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q) × indefProjGamma D τ₀ K q ≃
      (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) :=
  Equiv.ofBijective (fun p ↦ QuotientGroup.mk (p.1.out * p.2.out.1))
    ⟨fun ⟨q₁, δ₁⟩ ⟨q₂, δ₂⟩ h ↦ by
      have hz := QuotientGroup.eq.mp h
      have hH : q₁.out⁻¹ * q₂.out ∈ D.indefCosetStab τ₀ K q := by
        rw [show q₁.out⁻¹ * q₂.out = δ₁.out.1 * ((q₁.out * δ₁.out.1)⁻¹ * (q₂.out * δ₂.out.1)) *
            δ₂.out.1⁻¹ by group]
        exact (D.indefCosetStab τ₀ K q).mul_mem
          ((D.indefCosetStab τ₀ K q).mul_mem δ₁.out.2
            (indefCenterUnitsIn_le_indefCosetStab D τ₀ K q hz))
          ((D.indefCosetStab τ₀ K q).inv_mem δ₂.out.2)
      have hq : q₁ = q₂ :=
        (QuotientGroup.out_eq' q₁).symm.trans ((QuotientGroup.eq.mpr hH).trans (QuotientGroup.out_eq' q₂))
      subst hq
      refine Prod.ext rfl
        ((QuotientGroup.out_eq' δ₁).symm.trans ((QuotientGroup.eq.mpr ?_).trans (QuotientGroup.out_eq' δ₂)))
      simpa [Subgroup.mem_subgroupOf] using hz,
    fun γ ↦ by
      let q₀ : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q := QuotientGroup.mk γ.out
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (D.indefCosetStab τ₀ K q) γ.out
      have hδ_mem : q₀.out⁻¹ * γ.out ∈ D.indefCosetStab τ₀ K q := by
        rw [show q₀.out⁻¹ * γ.out = u.1⁻¹ from by
          have hu' : q₀.out = γ.out * u.1 := hu
          rw [hu']; group]
        exact (D.indefCosetStab τ₀ K q).inv_mem u.2
      let δ : indefProjGamma D τ₀ K q := QuotientGroup.mk ⟨q₀.out⁻¹ * γ.out, hδ_mem⟩
      obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul
        ((D.indefCenterUnitsIn τ₀ K).subgroupOf (D.indefCosetStab τ₀ K q))
        ⟨q₀.out⁻¹ * γ.out, hδ_mem⟩
      refine ⟨(q₀, δ), ?_⟩
      rw [← QuotientGroup.out_eq' γ]; apply QuotientGroup.eq.mpr
      change (q₀.out * δ.out.1)⁻¹ * γ.out ∈ D.indefCenterUnitsIn τ₀ K
      rw [show (q₀.out * δ.out.1)⁻¹ * γ.out = a.1⁻¹ from by
        have h1 : δ.out.1 = (q₀.out⁻¹ * γ.out) * a.1 := congrArg Subtype.val ha
        rw [h1, Subgroup.coe_inv]; group]
      exact (D.indefCenterUnitsIn τ₀ K).inv_mem a.2⟩

end Lib.HilbertGalois
