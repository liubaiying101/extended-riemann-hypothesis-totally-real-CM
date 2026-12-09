module

public import Lib.HilbertGalois.Quaternion.GL2HyperbolicDiag
public import Lib.HilbertGalois.Quaternion.GL2OrbitUnfold
public import Lib.HilbertGalois.Quaternion.GL2TruncCover
import Lib.HilbertGalois.Quaternion.BergmanPoincareKernel
import Lib.HilbertGalois.Quaternion.GL2RealHypCoords
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.Speed
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Single-orbit Shimizu Theorem 1 vanishing on two-cusp truncation domains
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField ENNReal

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] in
private lemma tp_pos (ε : NumberField.totallyPositiveIntegerUnits (K := F)) (τ : InfinitePlace F) : 0 < realEmb τ ((ε.1 : 𝓞 F) : F) :=
  NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp ε.2) τ (IsTotallyReal.isReal τ)
private lemma sum_log_tpUnit (ε : NumberField.totallyPositiveIntegerUnits (K := F)) :
    ∑ τ : InfinitePlace F, Real.log (realEmb τ ((ε.1 : 𝓞 F) : F)) = 0 := by
  have h1 : |(∏ τ : InfinitePlace F, realEmb τ ((ε.1 : 𝓞 F) : F))| = 1 := by
    rw [Lib.HilbertModularForms.prod_realEmb_eq_norm, show (Algebra.norm ℚ ((ε.1 : 𝓞 F) : F) : ℚ) = (Algebra.norm ℤ (ε.1 : 𝓞 F) : ℚ) by simpa using (Algebra.coe_norm_int (ε.1 : 𝓞 F)).symm]
    rcases Int.isUnit_iff.mp (ε.1.isUnit.map (Algebra.norm ℤ)) with h | h <;> simp [h]
  rw [abs_of_pos (Finset.prod_pos fun τ _ ↦ tp_pos ε τ)] at h1; rw [← Real.log_prod fun τ _ ↦ (tp_pos ε τ).ne', h1, Real.log_one]
private lemma diag_at_place {y : GL (Fin 2) F} (hy : y ∈ GL2Plus F) {σ : GL (Fin 2) F} {μ₁ μ₂ : Fˣ}
    (hdiag : σ * y * σ⁻¹ = TauCeti.diagGL ![μ₁, μ₂]) (τ : InfinitePlace F) :
    0 < realEmb τ (μ₁ : F) * realEmb τ (μ₂ : F) ∧ toGLReal τ σ * toGLReal τ y * (toGLReal τ σ)⁻¹ =
      TauCeti.diagGL ![Units.mk0 (realEmb τ (μ₁ : F)) ((map_ne_zero _).mpr μ₁.ne_zero), Units.mk0 (realEmb τ (μ₂ : F)) ((map_ne_zero _).mpr μ₂.ne_zero)] := by
  have hdet : (y.det : F) = (μ₁ : F) * (μ₂ : F) := by simpa [TauCeti.det_diagGL, Fin.prod_univ_two, mul_inv_cancel_comm] using congrArg (fun g : GL (Fin 2) F ↦ (g.det : F)) hdiag
  exact ⟨by rw [← map_mul, ← hdet]; exact NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hy) τ (IsTotallyReal.isReal τ),
    by rw [← map_inv, ← map_mul, ← map_mul, hdiag]; ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal]⟩
omit [NumberField F] [IsTotallyReal F] in
private lemma scalar_inv_comm (σ : GL (Fin 2) F) (α : Fˣ) : σ⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) α = Matrix.GeneralLinearGroup.scalar (Fin 2) α * σ⁻¹ := by
  apply Units.ext; ext i j; simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
private lemma projGamma_smul_out (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) (q : projGamma P 𝔫 c) (z : HilbertHalfSpace F) : q • z = q.out.1 • z := by
  funext w; rw [HilbertModularForms.smul_apply]
  conv_lhs => rw [← QuotientGroup.out_eq' q]
  rfl

private lemma stab_diag_spec (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    {y : GL2PlusQuot 𝔫} (hy : IsHyperbolicGL2 y.out.1) {σ : GL (Fin 2) F} {μ₁ μ₂ : Fˣ} (hne : μ₁ ≠ μ₂)
    (hdiag : σ * y.out.1 * σ⁻¹ = TauCeti.diagGL ![μ₁, μ₂]) (s : MulAction.stabilizer (projGamma P 𝔫 c) y) :
    let d := σ * s.1.out.1 * σ⁻¹
    s.1.out.1 * y.out.1 * s.1.out.1⁻¹ = y.out.1 ∧ d.1 0 1 = 0 ∧ d.1 1 0 = 0 ∧
      ∃ u : NumberField.totallyPositiveIntegerUnits (K := F), ((u.1 : 𝓞 F) : F) = d.1 0 0 / d.1 1 1 := by
  obtain ⟨τ₀⟩ := (inferInstance : Nonempty (InfinitePlace F)); obtain ⟨hab_pos, hconj⟩ := diag_at_place hy.1 hdiag τ₀
  obtain ⟨_, hd01_r, hd10_r, _⟩ := stab_diag_at_place P 𝔫 c τ₀ hab_pos (fun h ↦ hne (Units.ext ((realEmb τ₀).injective h))) hconj s
  let d := σ * s.1.out.1 * σ⁻¹; have hto : toGLReal τ₀ d = toGLReal τ₀ σ * toGLReal τ₀ s.1.out.1 * (toGLReal τ₀ σ)⁻¹ := (by simp [d, map_mul, map_inv])
  have hd01 : d.1 0 1 = 0 := (realEmb τ₀).injective (by change (toGLReal τ₀ d).1 0 1 = realEmb τ₀ 0; rw [hto, hd01_r, map_zero]); have hd10 : d.1 1 0 = 0 := (realEmb τ₀).injective (by change (toGLReal τ₀ d).1 1 0 = realEmb τ₀ 0; rw [hto, hd10_r, map_zero])
  have hs_comm : s.1.out.1 * y.out.1 * s.1.out.1⁻¹ = y.out.1 := (by
    have hcomm : d * TauCeti.diagGL ![μ₁, μ₂] = TauCeti.diagGL ![μ₁, μ₂] * d := by ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.diagGL_coe, hd01, hd10, mul_comm]
    have h1 : σ * (s.1.out.1 * y.out.1 * s.1.out.1⁻¹) * σ⁻¹ = σ * y.out.1 * σ⁻¹ := by rw [show σ * (s.1.out.1 * y.out.1 * s.1.out.1⁻¹) * σ⁻¹ = d * (σ * y.out.1 * σ⁻¹) * d⁻¹ by simp only [d]; group, hdiag, hcomm, mul_inv_cancel_right]
    rw [show s.1.out.1 * y.out.1 * s.1.out.1⁻¹ = σ⁻¹ * (σ * (s.1.out.1 * y.out.1 * s.1.out.1⁻¹) * σ⁻¹) * σ by group, h1]; group)
  refine ⟨hs_comm, hd01, hd10, ?_⟩; obtain ⟨hs_plus, h00, _, _, h11, _, ⟨du, hdu⟩⟩ := (mem_Gamma_iff P 𝔫 c).mp s.1.out.2
  have htr_mem : d.1 0 0 + d.1 1 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := (by
    have h1 : Matrix.trace (σ.1 * s.1.out.1.1 * σ.inv) = Matrix.trace s.1.out.1.1 := by rw [Matrix.trace_mul_comm, ← mul_assoc, σ.inv_val, one_mul]
    rw [show d.1 0 0 + d.1 1 1 = s.1.out.1.1 0 0 + s.1.out.1.1 1 1 by simpa [d, Matrix.trace_fin_two] using h1]; exact Submodule.add_mem _ h00 h11)
  obtain ⟨t_int, ht_int⟩ := (FractionalIdeal.mem_one_iff (S := (𝓞 F)⁰)).mp htr_mem
  have hdet_eq : d.1 0 0 * d.1 1 1 = ((du : 𝓞 F) : F) := (by
    have hd_det : (d.det : F) = (s.1.out.1.det : F) := by simp [d, mul_inv_cancel_comm]
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hd01, hd10, mul_zero, sub_zero] at hd_det; exact hd_det.trans (congrArg Units.val hdu).symm)
  have hint : ∀ x : F, x ^ 2 - (t_int : F) * x + ((du : 𝓞 F) : F) = 0 → ∃ a : 𝓞 F, (a : F) = x := fun x hx ↦ (by
    have hdeg1 : (Polynomial.C t_int * Polynomial.X).degree < (Polynomial.X ^ 2 : Polynomial (𝓞 F)).degree := by rw [Polynomial.degree_X_pow]; exact (Polynomial.degree_C_mul_X_le t_int).trans_lt (WithBot.coe_lt_coe.mpr (by norm_num))
    have hdeg2 : (Polynomial.C (du : 𝓞 F)).degree < (Polynomial.X ^ 2 - Polynomial.C t_int * Polynomial.X).degree := by rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg1, Polynomial.degree_X_pow]; exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by norm_num))
    exact (IsIntegrallyClosed.isIntegral_iff).mp ⟨Polynomial.X ^ 2 - Polynomial.C t_int * Polynomial.X + Polynomial.C (du : 𝓞 F), ((Polynomial.monic_X_pow 2).sub_of_left hdeg1).add_of_left hdeg2, by simpa using hx⟩)
  obtain ⟨a₁, ha₁⟩ := hint (d.1 0 0) (by rw [show (t_int : F) = d.1 0 0 + d.1 1 1 from ht_int, ← hdet_eq]; ring); obtain ⟨a₂, ha₂⟩ := hint (d.1 1 1) (by rw [show (t_int : F) = d.1 0 0 + d.1 1 1 from ht_int, ← hdet_eq]; ring); have hprod : a₁ * a₂ = du := IsFractionRing.injective (𝓞 F) F (by simp [ha₁, ha₂, hdet_eq])
  let u₁ : (𝓞 F)ˣ := ⟨a₁, a₂ * ((du⁻¹ : (𝓞 F)ˣ) : 𝓞 F), by rw [← mul_assoc, hprod]; simp, by rw [mul_comm _ a₁, ← mul_assoc, hprod]; simp⟩; let u₂ : (𝓞 F)ˣ := ⟨a₂, a₁ * ((du⁻¹ : (𝓞 F)ˣ) : 𝓞 F), by rw [← mul_assoc, mul_comm a₂ a₁, hprod]; simp, by rw [mul_comm _ a₂, ← mul_assoc, mul_comm a₂ a₁, hprod]; simp⟩
  have hd11_ne : d.1 1 1 ≠ 0 := fun h ↦ du.ne_zero (IsFractionRing.injective (𝓞 F) F (by simpa [h] using hdet_eq.symm))
  have hu_div : (((u₁ / u₂ : (𝓞 F)ˣ) : 𝓞 F) : F) = d.1 0 0 / d.1 1 1 := (eq_div_iff hd11_ne).mpr (by rw [← ha₁, ← ha₂, ← map_mul]; change (algebraMap (𝓞 F) F) (((u₁ / u₂ : (𝓞 F)ˣ) : 𝓞 F) * (u₂ : 𝓞 F)) = (a₁ : F); rw [← Units.val_mul, div_mul_cancel])
  refine ⟨⟨u₁ / u₂, NumberField.mem_totallyPositiveIntegerUnits.mpr ?_⟩, hu_div⟩; rw [NumberField.isTotallyPositive_iff]; intro τ _; change 0 < realEmb τ (((u₁ / u₂ : (𝓞 F)ˣ) : 𝓞 F) : F)
  have hd_pos : 0 < realEmb τ (d.1 0 0 * d.1 1 1) := (by rw [hdet_eq, show ((du : 𝓞 F) : F) = (s.1.out.1.det : F) from congrArg Units.val hdu]; exact NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hs_plus) τ (IsTotallyReal.isReal τ))
  have hu2_ne : realEmb τ (d.1 1 1) ≠ 0 := (map_ne_zero (realEmb τ)).mpr hd11_ne; rw [hu_div, map_div₀, show realEmb τ (d.1 0 0) / realEmb τ (d.1 1 1) = realEmb τ (d.1 0 0 * d.1 1 1) / (realEmb τ (d.1 1 1)) ^ 2 by rw [map_mul]; field_simp [hu2_ne]]; exact div_pos hd_pos (sq_pos_of_ne_zero hu2_ne)

private lemma stab_log_inj (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    {y : GL2PlusQuot 𝔫} (hy : IsHyperbolicGL2 y.out.1) {σ : GL (Fin 2) F} {μ₁ μ₂ : Fˣ} (hne : μ₁ ≠ μ₂)
    (hdiag : σ * y.out.1 * σ⁻¹ = TauCeti.diagGL ![μ₁, μ₂]) (τ₀ : InfinitePlace F) :
    Function.Injective (fun s : MulAction.stabilizer (projGamma P 𝔫 c) y ↦
      fun τ' : {τ : InfinitePlace F // τ ≠ τ₀} ↦ Real.log (realEmb τ'.1 ((σ * s.1.out.1 * σ⁻¹).1 0 0 / (σ * s.1.out.1 * σ⁻¹).1 1 1))) := by
  let hom := fun s ↦ (stab_diag_spec P 𝔫 c hy hne hdiag s).2.2.2.choose; have hspec (s) : ((hom s).1 : F) = (σ * s.1.out.1 * σ⁻¹).1 0 0 / (σ * s.1.out.1 * σ⁻¹).1 1 1 := (stab_diag_spec P 𝔫 c hy hne hdiag s).2.2.2.choose_spec
  intro s₁ s₂ h
  have hs12 : hom s₁ = hom s₂ := (by
    have hprod_eq (s) : Real.log (realEmb τ₀ (((hom s).1 : 𝓞 F) : F)) = -∑ τ' : {τ // τ ≠ τ₀}, Real.log (realEmb τ'.1 ((σ * s.1.out.1 * σ⁻¹).1 0 0 / (σ * s.1.out.1 * σ⁻¹).1 1 1)) := by
      have hs0 := sum_log_tpUnit (hom s); rw [Fintype.sum_eq_add_sum_subtype_ne _ τ₀] at hs0; simp only [hspec] at hs0 ⊢; linarith
    ext1; apply Units.ext; apply IsFractionRing.injective (𝓞 F) F; apply (realEmb τ₀).injective; rw [← Real.exp_log (tp_pos (hom s₁) τ₀), ← Real.exp_log (tp_pos (hom s₂) τ₀), hprod_eq s₁, hprod_eq s₂, congrArg (fun f ↦ -∑ τ', f τ') h])
  have hratio : (σ * s₁.1.out.1 * σ⁻¹).1 0 0 / (σ * s₁.1.out.1 * σ⁻¹).1 1 1 = (σ * s₂.1.out.1 * σ⁻¹).1 0 0 / (σ * s₂.1.out.1 * σ⁻¹).1 1 1 := (by rw [← hspec s₁, ← hspec s₂, hs12])
  have hd1 := stab_diag_spec P 𝔫 c hy hne hdiag s₁; have hd2 := stab_diag_spec P 𝔫 c hy hne hdiag s₂
  have h11_ne (s : MulAction.stabilizer (projGamma P 𝔫 c) y) : (σ * s.1.out.1 * σ⁻¹).1 1 1 ≠ 0 := fun h0 ↦ by have := hspec s; rw [h0, div_zero] at this; exact (hom s).1.ne_zero (IsFractionRing.injective (𝓞 F) F (by simp at this))
  let α : Fˣ := Units.mk0 ((σ * s₁.1.out.1 * σ⁻¹).1 1 1 / (σ * s₂.1.out.1 * σ⁻¹).1 1 1) (div_ne_zero (h11_ne s₁) (h11_ne s₂))
  have hds : σ * s₁.1.out.1 * σ⁻¹ = (σ * s₂.1.out.1 * σ⁻¹) * Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
    let d₁ := σ * s₁.1.out.1 * σ⁻¹; let d₂ := σ * s₂.1.out.1 * σ⁻¹
    have hmul (i j : Fin 2) : (d₂ * Matrix.GeneralLinearGroup.scalar (Fin 2) α).1 i j = d₂.1 i j * (α : F) := by
      rw [Units.val_mul, Matrix.mul_apply, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ j) h), Matrix.diagonal_apply_eq]
    apply Units.ext; ext i j; change d₁.1 i j = _; rw [hmul i j]; revert i j; refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · dsimp only [d₁, d₂, α, Units.val_mk0]; rw [mul_div_assoc', eq_div_iff (h11_ne s₂)]; exact (div_eq_div_iff (h11_ne s₁) (h11_ne s₂)).mp hratio
    · rw [show d₁.1 0 1 = 0 from hd1.2.1, show d₂.1 0 1 = 0 from hd2.2.1, zero_mul]
    · rw [show d₁.1 1 0 = 0 from hd1.2.2.1, show d₂.1 1 0 = 0 from hd2.2.2.1, zero_mul]
    · dsimp only [d₁, d₂, α, Units.val_mk0]; rw [mul_div_cancel₀ _ (h11_ne s₂)]
  have hs_sc : s₂.1.out.1⁻¹ * s₁.1.out.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) α := (by
    rw [show s₂.1.out.1⁻¹ * s₁.1.out.1 = σ⁻¹ * ((σ * s₂.1.out.1 * σ⁻¹)⁻¹ * (σ * s₁.1.out.1 * σ⁻¹)) * σ by group, hds,
      show σ⁻¹ * ((σ * s₂.1.out.1 * σ⁻¹)⁻¹ * ((σ * s₂.1.out.1 * σ⁻¹) * Matrix.GeneralLinearGroup.scalar (Fin 2) α)) * σ = σ⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) α * σ by group, scalar_inv_comm σ α, mul_assoc, inv_mul_cancel, mul_one])
  have hmem : s₂.1.out.1⁻¹ * s₁.1.out.1 ∈ gl2CenterUnitsIn 𝔫 := (by
    refine ⟨⟨α, hs_sc.symm⟩, ?_⟩; obtain ⟨_, u₁, hu₁, hu₁_eq⟩ := s₁.1.out.2; obtain ⟨_, u₂, hu₂, hu₂_eq⟩ := s₂.1.out.2
    have hcomm : componentRep P c * diagEmb (s₂.1.out.1⁻¹ * s₁.1.out.1) = diagEmb (s₂.1.out.1⁻¹ * s₁.1.out.1) * componentRep P c := by rw [hs_sc]; apply Units.ext; ext i j; simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
    have hconj : componentRep P c * (u₂⁻¹ * u₁) * (componentRep P c)⁻¹ = diagEmb (s₂.1.out.1⁻¹ * s₁.1.out.1) := by simp only [map_mul, map_inv, ← hu₁_eq, ← hu₂_eq, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply]; group
    have hdu := mul_left_cancel (a := componentRep P c) (hcomm.trans (by rw [← hconj, show componentRep P c * (u₂⁻¹ * u₁) * (componentRep P c)⁻¹ * componentRep P c = componentRep P c * (u₂⁻¹ * u₁) by group]))
    show diagEmb (s₂.1.out.1⁻¹ * s₁.1.out.1) ∈ K1 𝔫; rw [hdu]; exact (K1 𝔫).mul_mem ((K1 𝔫).inv_mem hu₂) hu₁)
  apply Subtype.ext; rw [← QuotientGroup.out_eq' s₁.1, ← QuotientGroup.out_eq' s₂.1]; exact (QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr hmem)).symm

omit [IsTotallyReal F] in
private lemma exists_nz_mul_mem_ideal (J : FractionalIdeal (𝓞 F)⁰ F) (hJ : J ≠ 0) (q : F) : ∃ d : 𝓞 F, d ≠ 0 ∧ (d : F) * q ∈ J := by
  obtain ⟨y, hyJ, hy0⟩ := (J : Submodule (𝓞 F) F).ne_bot_iff.mp (FractionalIdeal.coeToSubmodule_eq_bot.not.mpr hJ)
  obtain ⟨ny, dy, hdy, hyd⟩ := IsFractionRing.div_surjective (A := 𝓞 F) y; obtain ⟨nq, dq, hdq, hqd⟩ := IsFractionRing.div_surjective (A := 𝓞 F) q
  have hny_mem : (ny : F) ∈ J := (by have h := (J : Submodule (𝓞 F) F).smul_mem dy hyJ; rwa [Algebra.smul_def, ← hyd, mul_div_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr (nonZeroDivisors.ne_zero hdy))] at h)
  refine ⟨dq * ny, mul_ne_zero (nonZeroDivisors.ne_zero hdq) fun h0 ↦ hy0 (by rw [← hyd, h0, map_zero, zero_div]), ?_⟩
  rw [show (algebraMap (𝓞 F) F) (dq * ny) * q = (algebraMap (𝓞 F) F) nq * (algebraMap (𝓞 F) F) ny by rw [map_mul, ← hqd]; field_simp [(map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr (nonZeroDivisors.ne_zero hdq)]]
  exact (J : Submodule (𝓞 F) F).smul_mem nq hny_mem

omit [IsTotallyReal F] in
private lemma exists_ideal_subset_range_stab (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    {y : GL2PlusQuot 𝔫} {σ : GL (Fin 2) F} {μ₁ μ₂ : Fˣ} (hdiag : σ * y.out.1 * σ⁻¹ = TauCeti.diagGL ![μ₁, μ₂]) :
    ∃ M : Ideal (𝓞 F), M ≠ ⊥ ∧ ∀ ε : NumberField.totallyPositiveIntegerUnits (K := F), (ε.1 : 𝓞 F) - 1 ∈ M →
      ∃ s : MulAction.stabilizer (projGamma P 𝔫 c) y, (σ * s.1.out.1 * σ⁻¹).1 0 0 / (σ * s.1.out.1 * σ⁻¹).1 1 1 = (ε.1 : F) := by
  have h𝔫_ne : (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := (by rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]; simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)
  obtain ⟨d₀₀, hd₀₀, h00⟩ := exists_nz_mul_mem_ideal 1 one_ne_zero (σ⁻¹.1 0 0 * σ.1 0 0); obtain ⟨d₀₁, hd₀₁, h01⟩ := exists_nz_mul_mem_ideal (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) (periodIdeal P c).ne_zero (σ⁻¹.1 0 0 * σ.1 0 1)
  obtain ⟨d₁₀, hd₁₀, h10⟩ := exists_nz_mul_mem_ideal _ (mul_ne_zero (inv_ne_zero (periodIdeal P c).ne_zero) h𝔫_ne) (σ⁻¹.1 1 0 * σ.1 0 0); obtain ⟨d₁₁, hd₁₁, h11⟩ := exists_nz_mul_mem_ideal (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) h𝔫_ne (σ⁻¹.1 1 0 * σ.1 0 1)
  let d : 𝓞 F := d₀₀ * d₀₁ * d₁₀ * d₁₁
  refine ⟨Ideal.span {d}, mt Ideal.span_singleton_eq_bot.mp (mul_ne_zero (mul_ne_zero (mul_ne_zero hd₀₀ hd₀₁) hd₁₀) hd₁₁), fun ε hsub ↦ ?_⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hsub; let εF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom ε.1; let g : GL (Fin 2) F := σ⁻¹ * TauCeti.diagGL ![εF, 1] * σ
  have hg_entry (i j : Fin 2) : g.1 i j = (if i = j then (1 : F) else 0) + ((εF : F) - 1) * (σ⁻¹.1 i 0 * σ.1 0 j) := (by
    have hid := congrFun (congrFun σ⁻¹.mul_inv i) j; rw [inv_inv] at hid; simp only [Matrix.one_apply] at hid
    simp only [g, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, TauCeti.diagGL_coe, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add, Units.val_one] at hid ⊢; rw [← hid]; ring)
  have hmul_mem (J : FractionalIdeal (𝓞 F)⁰ F) (a b : 𝓞 F) (q : F) (hq : (a : F) * q ∈ J) (hd_eq : d = a * b) : ((εF : F) - 1) * q ∈ J := (by
    have hε_sub : (εF : F) - 1 = (r : F) * (d : F) := by have h1 := congrArg (algebraMap (𝓞 F) F) hr; simp only [map_sub, map_one, map_mul] at h1; rw [mul_comm] at h1; exact h1
    rw [hε_sub, hd_eq, show (r : F) * ((a * b : 𝓞 F) : F) * q = (r * b : 𝓞 F) • ((a : F) * q) by simp [Algebra.smul_def]; ring]; exact Submodule.smul_mem _ _ hq)
  have h1m : (1 : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := FractionalIdeal.one_mem_one _; have hdet_g : g.det = εF := (by simp only [g, map_mul, map_inv, TauCeti.det_diagGL, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, inv_mul_cancel_comm])
  have hg_mem : g ∈ Gamma P 𝔫 c := (by
    rw [mem_Gamma_iff]; have h11' : g.1 1 1 - 1 ∈ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by rw [hg_entry 1 1, ite_eq_left rfl, add_sub_cancel_left]; exact hmul_mem _ d₁₁ (d₀₀ * d₀₁ * d₁₀) _ h11 (by simp [d]; ring)
    refine ⟨by rw [mem_GL2Plus_iff, hdet_g]; exact NumberField.mem_totallyPositiveIntegerUnits.mp ε.2,
      by rw [hg_entry 0 0, ite_eq_left rfl]; exact Submodule.add_mem _ h1m (hmul_mem _ d₀₀ (d₀₁ * d₁₀ * d₁₁) _ h00 (by simp [d]; ring)),
      by rw [hg_entry 0 1, ite_eq_right zero_ne_one, zero_add]; exact hmul_mem _ d₀₁ (d₀₀ * d₁₀ * d₁₁) _ h01 (by simp [d]; ring),
      by rw [hg_entry 1 0, ite_eq_right one_ne_zero, zero_add]; exact hmul_mem _ d₁₀ (d₀₀ * d₀₁ * d₁₁) _ h10 (by simp [d]; ring),
      by rw [show g.1 1 1 = 1 + (g.1 1 1 - 1) by ring]; exact Submodule.add_mem _ h1m (FractionalIdeal.coeIdeal_le_one h11'), h11', ⟨ε.1, hdet_g.symm⟩⟩)
  have hgy : g * y.out.1 * g⁻¹ = y.out.1 := (by
    have hcomm : TauCeti.diagGL ![εF, 1] * TauCeti.diagGL ![μ₁, μ₂] = TauCeti.diagGL ![μ₁, μ₂] * TauCeti.diagGL ![εF, 1] := by ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.diagGL_coe, mul_comm]
    rw [show g * y.out.1 * g⁻¹ = σ⁻¹ * (TauCeti.diagGL ![εF, 1] * TauCeti.diagGL ![μ₁, μ₂] * (TauCeti.diagGL ![εF, 1])⁻¹) * σ by simp [g, ← hdiag]; group, hcomm, mul_inv_cancel_right, ← hdiag]; group)
  let q : projGamma P 𝔫 c := QuotientGroup.mk ⟨g, hg_mem⟩
  have hqs : q ∈ MulAction.stabilizer (projGamma P 𝔫 c) y := (by show q • y = y; rw [← QuotientGroup.out_eq' y]; change QuotientGroup.mk (s := (gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F)) ⟨g * y.out.1 * g⁻¹, _⟩ = QuotientGroup.mk y.out; congr 1; exact Subtype.ext hgy)
  refine ⟨⟨q, hqs⟩, ?_⟩; obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫).subgroupOf (Gamma P 𝔫 c)) ⟨g, hg_mem⟩; obtain ⟨⟨α, hα⟩, _⟩ := Subgroup.mem_subgroupOf.mp a.2
  have hd_eq : σ * (⟨q, hqs⟩ : MulAction.stabilizer (projGamma P 𝔫 c) y).1.out.1 * σ⁻¹ = TauCeti.diagGL ![εF, 1] * Matrix.GeneralLinearGroup.scalar (Fin 2) α := (by
    rw [show (⟨q, hqs⟩ : MulAction.stabilizer (projGamma P 𝔫 c) y).1.out.1 = g * Matrix.GeneralLinearGroup.scalar (Fin 2) α from by simpa [← hα] using congrArg (fun x : Gamma P 𝔫 c ↦ x.1) ha,
      show σ * (g * Matrix.GeneralLinearGroup.scalar (Fin 2) α) * σ⁻¹ = σ * g * (Matrix.GeneralLinearGroup.scalar (Fin 2) α * σ⁻¹) by simp only [mul_assoc], ← scalar_inv_comm σ α]; simp [g]; group)
  rw [hd_eq]; simp [εF]

private def posLex {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) (v : ι → ℝ) : Prop := ∃ i : Fin n, (∀ j < i, v (e.symm j) = 0) ∧ 0 < v (e.symm i)

private lemma posLex_trichotomy {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) (v : ι → ℝ) :
    (v = 0 ∧ ¬ posLex e v ∧ ¬ posLex e (-v)) ∨ (posLex e v ∧ ¬ posLex e (-v) ∧ v ≠ 0) ∨ (posLex e (-v) ∧ ¬ posLex e v ∧ v ≠ 0) := by
  by_cases h0 : v = 0; · exact Or.inl ⟨h0, fun ⟨i, _, hi⟩ ↦ by simp [h0] at hi, fun ⟨i, _, hi⟩ ↦ by simp [h0] at hi⟩
  have hex : ∃ k : ℕ, ∃ hk : k < n, v (e.symm ⟨k, hk⟩) ≠ 0 := (by by_contra ha; push Not at ha; exact h0 (funext fun x ↦ by simpa using ha (e x).1 (e x).2))
  let idx : Fin n := ⟨Nat.find hex, (Nat.find_spec hex).1⟩; have hzero : ∀ j < idx, v (e.symm j) = 0 := fun j hj ↦ by by_contra hne; exact Nat.find_min hex hj ⟨j.2, hne⟩
  have hdisj (w : ι → ℝ) : posLex e w → posLex e (-w) → False := fun ⟨i₁, h₁, hp₁⟩ ⟨i₂, h₂, hp₂⟩ ↦ by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have := h₂ i₁ hlt; simp at this; linarith
    · simp at hp₂; linarith
    · have := h₁ i₂ hgt; simp at hp₂; linarith
  rcases lt_or_gt_of_ne (Nat.find_spec hex).2 with hneg | hpos
  · exact Or.inr (Or.inr ⟨⟨idx, fun j hj ↦ by simp [hzero j hj], by simp; linarith⟩, fun h ↦ hdisj v h ⟨idx, fun j hj ↦ by simp [hzero j hj], by simp; linarith⟩, h0⟩)
  · exact Or.inr (Or.inl ⟨⟨idx, hzero, hpos⟩, fun h ↦ hdisj v ⟨idx, hzero, hpos⟩ h, h0⟩)

private lemma posLex_add {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) {v w : ι → ℝ} (hv : posLex e v) (hw : posLex e w) : posLex e (v + w) := by
  obtain ⟨i₁, h₁, hp₁⟩ := hv; obtain ⟨i₂, h₂, hp₂⟩ := hw; rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact ⟨i₁, fun j hj ↦ by simp [h₁ j hj, h₂ j (hj.trans hlt)], by simp [h₂ i₁ hlt, hp₁]⟩
  · exact ⟨i₁, fun j hj ↦ by simp [h₁ j hj, h₂ j hj], by simp; linarith⟩
  · exact ⟨i₂, fun j hj ↦ by simp [h₁ j (hj.trans hgt), h₂ j hj], by simp [h₁ i₂ hgt, hp₂]⟩

private lemma exists_stab_fundDomain (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    {y : GL2PlusQuot 𝔫} (hy : IsHyperbolicGL2 y.out.1) {σ : GL (Fin 2) F} {μ₁ μ₂ : Fˣ} (hne : μ₁ ≠ μ₂)
    (hdiag : σ * y.out.1 * σ⁻¹ = TauCeti.diagGL ![μ₁, μ₂]) (τ₀ : InfinitePlace F) :
    let S := MulAction.stabilizer (projGamma P 𝔫 c) y; let V' := {τ : InfinitePlace F // τ ≠ τ₀} → ℝ
    let l : S → V' := fun s τ' ↦ Real.log (realEmb τ'.1 ((σ * s.1.out.1 * σ⁻¹).1 0 0 / (σ * s.1.out.1 * σ⁻¹).1 1 1))
    ∃ D' : Set V', MeasurableSet D' ∧ volume D' < ⊤ ∧ ∀ x : V', ∑' s : S, D'.indicator (1 : V' → ℝ≥0∞) (x + l s) = 1 := by
  classical
  intro S V' l; let hom := fun s ↦ (stab_diag_spec P 𝔫 c hy hne hdiag s).2.2.2.choose
  have hspec (s) : ((hom s).1 : F) = (σ * s.1.out.1 * σ⁻¹).1 0 0 / (σ * s.1.out.1 * σ⁻¹).1 1 1 := (stab_diag_spec P 𝔫 c hy hne hdiag s).2.2.2.choose_spec
  have hl_eq (s) (τ') : l s τ' = Real.log (realEmb τ'.1 ((hom s).1 : F)) := (by simp [l, hspec])
  have hl_add (s₁ s₂ : S) : l (s₁ * s₂) = l s₁ + l s₂ := (by
    have hq : QuotientGroup.mk (s := (gl2CenterUnitsIn 𝔫).subgroupOf (Gamma P 𝔫 c)) (s₁.1.out * s₂.1.out) = (s₁ * s₂).1 := by change QuotientGroup.mk (s := _) s₁.1.out * QuotientGroup.mk (s := _) s₂.1.out = s₁.1 * s₂.1; rw [QuotientGroup.out_eq', QuotientGroup.out_eq']
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫).subgroupOf (Gamma P 𝔫 c)) (s₁.1.out * s₂.1.out); rw [hq] at ha; obtain ⟨⟨α, hα⟩, _⟩ := Subgroup.mem_subgroupOf.mp a.2
    let d₁ := σ * s₁.1.out.1 * σ⁻¹; let d₂ := σ * s₂.1.out.1 * σ⁻¹
    have hd_mul : σ * (s₁ * s₂).1.out.1 * σ⁻¹ = d₁ * d₂ * Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
      rw [show (s₁ * s₂).1.out.1 = s₁.1.out.1 * s₂.1.out.1 * Matrix.GeneralLinearGroup.scalar (Fin 2) α by simpa [← hα] using congrArg (fun x : Gamma P 𝔫 c ↦ x.1) ha,
        show σ * (s₁.1.out.1 * s₂.1.out.1 * Matrix.GeneralLinearGroup.scalar (Fin 2) α) * σ⁻¹ = σ * s₁.1.out.1 * s₂.1.out.1 * (Matrix.GeneralLinearGroup.scalar (Fin 2) α * σ⁻¹) by simp only [mul_assoc], ← scalar_inv_comm σ α]; dsimp [d₁, d₂]; group
    have h1 := stab_diag_spec P 𝔫 c hy hne hdiag s₁
    have h11_ne (s : S) : (σ * s.1.out.1 * σ⁻¹).1 1 1 ≠ 0 := fun h0 ↦ by have := hspec s; rw [h0, div_zero] at this; exact (hom s).1.ne_zero (IsFractionRing.injective (𝓞 F) F (by simp at this))
    have h00 : (d₁ * d₂ * Matrix.GeneralLinearGroup.scalar (Fin 2) α).1 0 0 = d₁.1 0 0 * d₂.1 0 0 * α := by simp [Matrix.mul_apply, Fin.sum_univ_two, show d₁.1 0 1 = 0 from h1.2.1, Matrix.GeneralLinearGroup.coe_scalar]
    have h11 : (d₁ * d₂ * Matrix.GeneralLinearGroup.scalar (Fin 2) α).1 1 1 = d₁.1 1 1 * d₂.1 1 1 * α := by simp [Matrix.mul_apply, Fin.sum_univ_two, show d₁.1 1 0 = 0 from h1.2.2.1, Matrix.GeneralLinearGroup.coe_scalar]
    ext τ'; rw [Pi.add_apply, hl_eq, hl_eq, hl_eq, hspec, hspec, hspec, hd_mul, h00, h11, show (d₁.1 0 0 * d₂.1 0 0 * (α : F)) / (d₁.1 1 1 * d₂.1 1 1 * (α : F)) = (d₁.1 0 0 / d₁.1 1 1) * (d₂.1 0 0 / d₂.1 1 1) by field_simp [α.ne_zero, h11_ne s₁, h11_ne s₂],
      map_mul, Real.log_mul (by rw [← hspec]; exact (tp_pos _ _).ne') (by rw [← hspec]; exact (tp_pos _ _).ne')])
  obtain ⟨M, hM_ne, hM_sub⟩ := exists_ideal_subset_range_stab P 𝔫 c hdiag; have : Finite (𝓞 F ⧸ M) := Ideal.finiteQuotientOfFreeOfNeBot M hM_ne
  let qMap : NumberField.totallyPositiveIntegerUnits (K := F) → 𝓞 F ⧸ M := fun ε ↦ Ideal.Quotient.mk M (ε.1 : 𝓞 F); have : Fintype (Set.range qMap) := Fintype.ofFinite _; choose rep hrep using fun q : Set.range qMap ↦ q.2
  obtain ⟨c_box, hc_pos, hc_le, hfund⟩ := exists_totallyPositiveUnit_compact_fundDomain (F := F); let g := Fintype.card (InfinitePlace F)
  let R_box : ℝ := -((g - 1 : ℕ) : ℝ) * Real.log c_box + |Real.log c_box| + Finset.univ.sup' Finset.univ_nonempty (fun q : Set.range qMap ↦ ∑ τ : InfinitePlace F, |Real.log (realEmb τ ((rep q).1 : F))|)
  have hg_nonneg : 0 ≤ -((g - 1 : ℕ) : ℝ) * Real.log c_box := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg _)) (Real.log_nonpos hc_pos.le hc_le)
  have hR0 : 0 ≤ R_box := (by have h2 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun q : Set.range qMap ↦ ∑ τ : InfinitePlace F, |Real.log (realEmb τ ((rep q).1 : F))|) := (Finset.le_sup' _ (Finset.mem_univ ⟨qMap 1, Set.mem_range_self 1⟩)).trans' (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _); linarith [abs_nonneg (Real.log c_box)])
  let K_V : Set V' := Set.univ.pi fun _ ↦ Set.Icc (-R_box) R_box; have hK_closed : IsClosed K_V := isClosed_set_pi fun _ _ ↦ isClosed_Icc; have hK_vol : volume K_V < ⊤ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
  have hcover : ∀ x : V', ∃ s : S, x + l s ∈ K_V := fun x ↦ (by
    let yv : InfinitePlace F → ℝ := fun τ ↦ Real.exp (if h : τ = τ₀ then -∑ τ' : {τ // τ ≠ τ₀}, x τ' else x ⟨τ, h⟩)
    obtain ⟨ε, hε, hε_box⟩ := hfund yv (fun _ ↦ Real.exp_pos _) (by rw [← Real.exp_sum, Real.exp_eq_one_iff, Fintype.sum_eq_add_sum_subtype_ne _ τ₀, dite_eq_left rfl, Finset.sum_congr rfl fun (τ' : {τ // τ ≠ τ₀}) _ ↦ dite_eq_right τ'.2]; ring)
    let q : Set.range qMap := ⟨qMap ⟨ε, hε⟩, Set.mem_range_self _⟩; let η := rep q; let δ : NumberField.totallyPositiveIntegerUnits (K := F) := ⟨ε, hε⟩ * η⁻¹
    have hsub : (δ.1 : 𝓞 F) - 1 ∈ M := (by simp only [δ, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, sub_mul]; rw [← Units.val_mul, Units.mul_inv] : (δ.1 : 𝓞 F) - 1 = ((ε : 𝓞 F) - (η.1 : 𝓞 F)) * ((η.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F)) ▸ M.mul_mem_right _ (Ideal.Quotient.eq.mp (hrep q).symm)
    obtain ⟨s, hs⟩ := hM_sub δ hsub; refine ⟨s, fun τ' _ ↦ ?_⟩; have hpos_η := tp_pos η τ'.1; have hpos_ε := tp_pos ⟨ε, hε⟩ τ'.1
    have hlog_eq : x τ' + l s τ' = Real.log (realEmb τ'.1 (ε : F) * yv τ'.1) - Real.log (realEmb τ'.1 ((η.1 : 𝓞 F) : F)) := by
      dsimp only [l]; rw [congrArg (fun z ↦ Real.log (realEmb τ'.1 z)) hs, show (algebraMap (𝓞 F) F) (δ.1 : 𝓞 F) = (ε : F) * ((η.1 : 𝓞 F) : F)⁻¹ by simp [δ], map_mul, map_inv₀, Real.log_mul hpos_ε.ne' (inv_ne_zero hpos_η.ne'), Real.log_inv, Real.log_mul hpos_ε.ne' (Real.exp_pos _).ne']; simp [τ'.2]; ring
    have hlog_hi : Real.log (realEmb τ'.1 (ε : F) * yv τ'.1) ≤ -((g - 1 : ℕ) : ℝ) * Real.log c_box := (Real.log_le_log (mul_pos hpos_ε (Real.exp_pos _)) (hε_box τ'.1).2).trans_eq (by rw [Real.log_zpow, Int.cast_neg, Int.cast_sub, Int.cast_natCast, Int.cast_one, Nat.cast_sub Fintype.card_pos, Nat.cast_one])
    have hη_le : |Real.log (realEmb τ'.1 ((η.1 : 𝓞 F) : F))| ≤ Finset.univ.sup' Finset.univ_nonempty (fun q' : Set.range qMap ↦ ∑ τ : InfinitePlace F, |Real.log (realEmb τ ((rep q').1 : F))|) := (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ τ'.1)).trans (Finset.le_sup' (fun q' : Set.range qMap ↦ ∑ τ : InfinitePlace F, |Real.log (realEmb τ ((rep q').1 : F))|) (Finset.mem_univ q))
    change (x τ' + l s τ') ∈ Set.Icc (-R_box) R_box; rw [hlog_eq, Set.mem_Icc]; dsimp only [R_box]; constructor <;> linarith [hg_nonneg, Real.log_le_log hc_pos (hε_box τ'.1).1, neg_le_abs (Real.log c_box), le_abs_self (Real.log c_box), abs_le.mp hη_le, Real.log_nonpos hc_pos.le hc_le])
  have hfin : ∀ x : V', {s : S | x + l s ∈ K_V}.Finite := fun x ↦ (by
    let B : ℝ := (Fintype.card {τ // τ ≠ τ₀} : ℝ) * R_box + R_box + ∑ τ', |x τ'|; have hinj : Function.Injective (fun s : S ↦ ((hom s).1 : F)) := fun s₁ s₂ h ↦ stab_log_inj P 𝔫 c hy hne hdiag τ₀ (funext fun τ' ↦ by simp only [← hspec, h])
    refine ((NumberField.Embeddings.finite_of_norm_le F ℂ (Real.exp B)).preimage hinj.injOn).subset fun s hs ↦ ⟨NumberField.RingOfIntegers.isIntegral_coe _, fun φ ↦ ?_⟩; let τ := InfinitePlace.mk φ
    have hφ_eq : φ ((hom s).1 : F) = (realEmb τ ((hom s).1 : F) : ℂ) := by simpa [realEmb, InfinitePlace.embedding_of_isReal_apply] using (congrFun (congrArg DFunLike.coe (InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ))) ((hom s).1 : F)).symm
    have hpos := tp_pos (hom s) τ; rw [hφ_eq, Complex.norm_real, Real.norm_of_nonneg hpos.le]; refine (Real.exp_le_exp.mpr ?_).trans_eq' (Real.exp_log hpos)
    have hsub (τ' : {τ // τ ≠ τ₀}) : |l s τ'| ≤ R_box + |x τ'| := by rw [show l s τ' = (x + l s) τ' - x τ' from (add_sub_cancel_left (x τ') (l s τ')).symm]; exact (abs_sub _ _).trans (add_le_add (abs_le.mpr (hs τ' trivial)) le_rfl)
    by_cases hτ : τ = τ₀
    · have hsum_log := sum_log_tpUnit (hom s); rw [Fintype.sum_eq_add_sum_subtype_ne _ τ₀] at hsum_log; rw [show Real.log (realEmb τ ((hom s).1 : F)) = -∑ τ' : {τ // τ ≠ τ₀}, l s τ' by rw [hτ]; simp_rw [hl_eq]; linarith]
      refine le_trans ((neg_le_abs _).trans (Finset.abs_sum_le_sum_abs _ _)) ((Finset.sum_le_sum fun τ' _ ↦ hsub τ').trans ?_); rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [B]; linarith
    · rw [← hl_eq s ⟨τ, hτ⟩]; exact (le_abs_self _).trans ((hsub ⟨τ, hτ⟩).trans (by linarith [mul_nonneg (Nat.cast_nonneg (Fintype.card {τ // τ ≠ τ₀})) hR0, Finset.single_le_sum (fun τ' _ ↦ abs_nonneg (x τ')) (Finset.mem_univ ⟨τ, hτ⟩)])))
  let e' := Fintype.equivFin {τ : InfinitePlace F // τ ≠ τ₀}; let D' : Set V' := K_V ∩ ⋂ s : {s : S // posLex e' (-l s)}, {v : V' | v + l s.1 ∉ K_V}
  have hl_inj : Function.Injective l := stab_log_inj P 𝔫 c hy hne hdiag τ₀; have hS_cnt : Countable S := have : Countable (PGammaAt (K1 𝔫) (componentRep P c)) := countable_PGammaAt (K1 𝔫) (componentRep P c); Function.Injective.countable ((projGammaEquivPGammaAt P 𝔫 c).injective.comp Subtype.coe_injective)
  refine ⟨D', hK_closed.measurableSet.inter (MeasurableSet.iInter fun s ↦ (hK_closed.preimage (continuous_id.add continuous_const)).isOpen_compl.measurableSet), (measure_mono Set.inter_subset_left).trans_lt hK_vol, fun x ↦ ?_⟩
  have hmin : ∀ (T : Finset V'), T.Nonempty → ∃ v₀ ∈ T, ∀ v ∈ T, v ≠ v₀ → posLex e' (v - v₀) := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => rintro ⟨_, h⟩; simp at h
    | @insert a T ha ih =>
      intro _; rcases T.eq_empty_or_nonempty with rfl | hT; · exact ⟨a, Finset.mem_singleton_self a, fun v hv hne ↦ absurd (Finset.mem_singleton.mp hv) hne⟩
      obtain ⟨b, hbT, hb_min⟩ := ih hT; rcases posLex_trichotomy e' (a - b) with ⟨h0, _⟩ | ⟨hab, _⟩ | ⟨hba, _, _⟩
      · exact absurd (sub_eq_zero.mp h0) (fun h ↦ ha (h ▸ hbT))
      · exact ⟨b, Finset.mem_insert_of_mem hbT, fun v hv hvb ↦ (Finset.mem_insert.mp hv).elim (· ▸ hab) (hb_min v · hvb)⟩
      · refine ⟨a, Finset.mem_insert_self a T, fun v hv hva ↦ ?_⟩; rcases Finset.mem_insert.mp hv with rfl | hvT; · exact absurd rfl hva
        rcases eq_or_ne v b with rfl | hvb; · simpa [neg_sub] using hba
        · exact (sub_add_sub_cancel v b a) ▸ posLex_add e' (hb_min v hvT hvb) (by simpa [neg_sub] using hba)
  obtain ⟨v₀, hv₀, hv₀_min⟩ := hmin ((hfin x).toFinset.image fun s ↦ x + l s) (let ⟨s, hs⟩ := hcover x; ⟨x + l s, Finset.mem_image_of_mem _ ((hfin x).mem_toFinset.mpr hs)⟩)
  obtain ⟨s₀, hs₀_mem, rfl⟩ := Finset.mem_image.mp hv₀; have hs₀K : x + l s₀ ∈ K_V := (hfin x).mem_toFinset.mp hs₀_mem
  have hs_diff (s₁ s₂ : S) : l s₁ - l s₂ = l (s₂⁻¹ * s₁) := (by symm; rw [eq_sub_iff_add_eq', ← hl_add, mul_inv_cancel_left])
  have hl1 : l 1 = 0 := (by ext τ'; have h1 := congrFun (hl_add 1 1) τ'; rw [mul_one] at h1; change l 1 τ' = l 1 τ' + l 1 τ' at h1; change l 1 τ' = (0 : ℝ); linarith)
  have hs₀D : x + l s₀ ∈ D' := ⟨hs₀K, Set.mem_iInter.mpr fun ⟨s, hs⟩ hK ↦ by
    have hmem : x + l (s₀ * s) ∈ K_V := by simpa [hl_add, add_assoc] using hK
    have hne1 : s ≠ 1 := fun h1 ↦ by rw [h1, hl1, neg_zero] at hs; obtain ⟨i, _, hi⟩ := hs; exact lt_irrefl (0 : ℝ) hi
    have hpos := hv₀_min _ (Finset.mem_image_of_mem _ ((hfin x).mem_toFinset.mpr hmem)) fun heq ↦ hne1 (mul_left_cancel (a := s₀) (by rw [mul_one]; exact hl_inj (add_left_cancel heq)))
    rw [show (x + l (s₀ * s)) - (x + l s₀) = l s by rw [hl_add]; abel] at hpos; exact (posLex_trichotomy e' (l s)).elim (fun h ↦ hne1 (hl_inj (h.1.trans hl1.symm))) (·.elim (·.2.1 hs) (·.2.1 hpos))⟩
  rw [tsum_eq_single s₀]; · simp [hs₀D]
  · intro s₁ hs₁; rw [Set.indicator_of_notMem]; intro hs₁D
    have hpos := hv₀_min (x + l s₁) (Finset.mem_image_of_mem _ ((hfin x).mem_toFinset.mpr hs₁D.1)) fun h ↦ hs₁ (hl_inj (add_left_cancel h))
    rw [show (x + l s₁) - (x + l s₀) = -l (s₁⁻¹ * s₀) by rw [← hs_diff s₀ s₁]; abel] at hpos; exact (Set.mem_iInter.mp hs₁D.2 ⟨s₁⁻¹ * s₀, hpos⟩) (by simpa [← hl_add, mul_inv_cancel_left, add_assoc] using hs₀K)

private lemma measurePreserving_eShear {W : Type*} [MeasurableSpace W] {ν : Measure W} [SigmaFinite ν] (sumFn : W → ℝ) (hsum : Measurable sumFn) :
    let e : ℝ × W ≃ᵐ ℝ × W := { toFun := fun p ↦ (p.1 + sumFn p.2, p.2), invFun := fun p ↦ (p.1 - sumFn p.2, p.2), left_inv := fun p ↦ Prod.ext (by simp) rfl, right_inv := fun p ↦ Prod.ext (by simp) rfl, measurable_toFun := (measurable_fst.add (hsum.comp measurable_snd)).prodMk measurable_snd, measurable_invFun := (measurable_fst.sub (hsum.comp measurable_snd)).prodMk measurable_snd }
    MeasurePreserving e (volume.prod ν) (volume.prod ν) := by
  intro e; refine ⟨e.measurable, ?_⟩; ext A hA; rw [Measure.map_apply e.measurable hA, ← lintegral_indicator_one (e.measurable hA), lintegral_prod_symm _ (measurable_one.indicator (e.measurable hA)).aemeasurable]
  symm; rw [← lintegral_indicator_one hA, lintegral_prod_symm _ (measurable_one.indicator hA).aemeasurable]; exact lintegral_congr fun w ↦ by simpa [e, Set.indicator_apply] using (lintegral_add_right_eq_self (fun t : ℝ ↦ A.indicator (1 : ℝ × W → ℝ≥0∞) (t, w)) (sumFn w)).symm

private lemma measurable_hypKernel1D (k : ℕ) {r : ℝ} (hr : 0 < r) : Measurable (hypKernel1D k r) :=
  (((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).div_const 2).zpow₀ _ fun u ↦ Or.inl (hypKernel1D_denom_ne_zero hr u)).measurable

/-- **Single-orbit Shimizu Theorem 1 vanishing**: for `[F : ℚ] ≥ 2`, `k ≥ 3`, any `F`-split
hyperbolic `y ∈ GL2PlusQuot 𝔫`, and EVERY `T > N(periodIdeal P c)`, the orbital integral of
`bergmanDiag` over `hypTruncDomain P c y.out.1 T` modulo `stabilizer (projGamma P 𝔫 c) y` is
identically `0`. -/
theorem integral_hypTruncDomain_eq_zero (P : PolarizationData F) (hg : 2 ≤ Module.finrank ℚ F)
    {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c : NarrowClassGroup F) (y : GL2PlusQuot 𝔫) (hy : IsHyperbolicGL2 y.out.1)
    {T : ℝ} (hT : (FractionalIdeal.absNorm (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) : ℝ) < T) :
    ∫ z in hypTruncDomain P c y.out.1 T, bergmanDiag P k φ c y.out.1 z
      ∂(quotMeasureSubgroup P 𝔫 c (MulAction.stabilizer (projGamma P 𝔫 c) y)) = 0 := by
  classical
  let _ := hZ; obtain ⟨σ, μ₁, μ₂, hσ_det, hμ_ne, hdiag⟩ := exists_sl2_diag_of_isHyperbolicGL2 hy; obtain ⟨τ₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  let S := MulAction.stabilizer (projGamma P 𝔫 c) y; let V' := {τ : InfinitePlace F // τ ≠ τ₀} → ℝ; obtain ⟨D', hD'_meas, hD'_vol, hD'_cov⟩ := exists_stab_fundDomain P 𝔫 c hy hμ_ne hdiag τ₀
  let eUT : (InfinitePlace F → ℝ) × (InfinitePlace F → ℝ) ≃ᵐ HilbertHalfSpace F := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (InfinitePlace F)).symm.trans (MeasurableEquiv.piCongrRight fun _ ↦ uhpUTEquiv); have hmp_eUT : MeasurePreserving eUT (volume.prod volume) volume := (volume_preserving_pi fun _ ↦ measurePreserving_uhpUTEquiv).comp (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (InfinitePlace F)).symm
  let eSplit : (InfinitePlace F → ℝ) ≃ᵐ ℝ × V' := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace F ↦ ℝ) (fun τ ↦ τ = τ₀)).trans ((MeasurableEquiv.funUnique _ ℝ).prodCongr (MeasurableEquiv.refl V')); have hmp_eSplit : MeasurePreserving eSplit volume (volume.prod volume) := ((volume_preserving_funUnique {τ : InfinitePlace F // τ = τ₀} ℝ).prod (MeasurePreserving.id volume)).comp (by rw [← Measure.volume_eq_prod]; convert volume_preserving_piEquivPiSubtypeProd (fun _ : InfinitePlace F ↦ ℝ) (fun τ ↦ τ = τ₀))
  let sumFn : V' → ℝ := fun t' ↦ ∑ τ' : {τ // τ ≠ τ₀}, t' τ'
  let eShear : ℝ × V' ≃ᵐ ℝ × V' := { toFun := fun p ↦ (p.1 + sumFn p.2, p.2), invFun := fun p ↦ (p.1 - sumFn p.2, p.2), left_inv := fun p ↦ Prod.ext (by simp) rfl, right_inv := fun p ↦ Prod.ext (by simp) rfl, measurable_toFun := (measurable_fst.add ((Finset.measurable_sum _ fun τ' _ ↦ measurable_pi_apply τ').comp measurable_snd)).prodMk measurable_snd, measurable_invFun := (measurable_fst.sub ((Finset.measurable_sum _ fun τ' _ ↦ measurable_pi_apply τ').comp measurable_snd)).prodMk measurable_snd }
  let eSmul : HilbertHalfSpace F ≃ᵐ HilbertHalfSpace F := { toEquiv := MulAction.toPerm (σ⁻¹ : GL (Fin 2) F), measurable_toFun := measurable_pi_iff.mpr fun τ ↦ (continuous_const_smul (toGLReal τ σ⁻¹)).measurable.comp (measurable_pi_apply τ), measurable_invFun := measurable_pi_iff.mpr fun τ ↦ (continuous_const_smul (toGLReal τ σ)).measurable.comp (measurable_pi_apply τ) }
  let eCoord := (((MeasurableEquiv.refl (InfinitePlace F → ℝ)).prodCongr (eShear.symm.trans eSplit.symm)).trans eUT).trans eSmul
  have hmp_eCoord : MeasurePreserving eCoord (volume.prod (volume.prod volume)) volume := (measurePreserving_gl2_hilbertHalfSpace σ⁻¹).comp (hmp_eUT.comp ((MeasurePreserving.id volume).prod (hmp_eSplit.symm.comp (measurePreserving_eShear (ν := (volume : Measure V')) sumFn (Finset.measurable_sum _ fun τ' _ ↦ measurable_pi_apply τ')).symm)))
  have hesp0 (s : ℝ) (v : V') : eSplit.symm (eShear.symm (s, v)) τ₀ = s - sumFn v := (by simp [eSplit, eShear, MeasurableEquiv.prodCongr]); have hesp1 (s : ℝ) (v : V') (τ : InfinitePlace F) (hτ : τ ≠ τ₀) : eSplit.symm (eShear.symm (s, v)) τ = v ⟨τ, hτ⟩ := (by simp [eSplit, eShear, MeasurableEquiv.prodCongr, hτ]; rfl); have hsum_t (s : ℝ) (t' : V') : ∑ τ : InfinitePlace F, eSplit.symm (eShear.symm (s, t')) τ = s := (by rw [Fintype.sum_eq_add_sum_subtype_ne _ τ₀, hesp0, Finset.sum_congr rfl fun τ' _ ↦ hesp1 s t' τ'.1 τ'.2]; ring)
  let D_H : Set (HilbertHalfSpace F) := {z | (eCoord.symm z).2.2 ∈ D'}; have hD_H_meas : MeasurableSet D_H := (measurable_snd.comp (measurable_snd.comp eCoord.symm.measurable)) hD'_meas
  have hcov_H : ∀ z : HilbertHalfSpace F, ∑' s : S, D_H.indicator (1 : HilbertHalfSpace F → ℝ≥0∞) (s • z) = ((1 : ℕ) : ℝ≥0∞) := fun z ↦ (by
    obtain ⟨⟨u, s_sum, t'⟩, hz⟩ : ∃ p, eCoord p = z := ⟨eCoord.symm z, eCoord.apply_symm_apply z⟩; subst hz
    have hact (s : S) : eCoord.symm (s • eCoord (u, (s_sum, t'))) = (u, (s_sum, t' + fun τ' ↦ Real.log (realEmb τ'.1 ((σ * s.1.out.1 * σ⁻¹).1 0 0 / (σ * s.1.out.1 * σ⁻¹).1 1 1)))) := by
      rw [eCoord.symm_apply_eq]; apply eSmul.symm.injective; rw [show eSmul.symm (eCoord (u, (s_sum, t' + _))) = eUT (u, eSplit.symm (eShear.symm (s_sum, t' + _))) from eSmul.left_inv _]; funext τ
      let hom_s := (stab_diag_spec P 𝔫 c hy hμ_ne hdiag s).2.2.2.choose; have hspec_s : ((hom_s.1 : 𝓞 F) : F) = (σ * s.1.out.1 * σ⁻¹).1 0 0 / (σ * s.1.out.1 * σ⁻¹).1 1 1 := (stab_diag_spec P 𝔫 c hy hμ_ne hdiag s).2.2.2.choose_spec
      obtain ⟨hab_pos, hconj_τ⟩ := diag_at_place hy.1 hdiag τ; have hstab_τ := (stab_diag_at_place P 𝔫 c τ hab_pos (fun h ↦ hμ_ne (Units.ext ((realEmb τ).injective h))) hconj_τ s).2.2.2
      rw [show (eSmul.symm (s • eCoord (u, (s_sum, t')))) τ = toGLReal τ σ • (toGLReal τ s.1.out.1 • ((toGLReal τ σ)⁻¹ • uhpUTEquiv (u τ, eSplit.symm (eShear.symm (s_sum, t')) τ))) by change (eSmul.symm ((s.1 : projGamma P 𝔫 c) • eCoord (u, (s_sum, t')))) τ = _; rw [projGamma_smul_out]; simp only [eSmul, eCoord, eUT]; rfl]
      apply uhpUTEquiv.symm.injective; rw [hstab_τ, show (eUT (u, eSplit.symm (eShear.symm (s_sum, t' + _)))) τ = uhpUTEquiv (u τ, eSplit.symm (eShear.symm (s_sum, t' + _)) τ) from rfl, uhpUTEquiv.symm_apply_apply]
      ext; · rfl
      · have hto : (toGLReal τ σ * toGLReal τ s.1.out.1 * (toGLReal τ σ)⁻¹).1 0 0 / (toGLReal τ σ * toGLReal τ s.1.out.1 * (toGLReal τ σ)⁻¹).1 1 1 = realEmb τ ((hom_s.1 : 𝓞 F) : F) := (by rw [← map_inv, ← map_mul, ← map_mul]; change realEmb τ ((σ * s.1.out.1 * σ⁻¹).1 0 0) / realEmb τ ((σ * s.1.out.1 * σ⁻¹).1 1 1) = _; rw [← map_div₀, ← hspec_s])
        rw [hto, add_comm]; by_cases hτ : τ = τ₀
        · rw [hτ, hesp0, hesp0]; have hs0 := sum_log_tpUnit hom_s; rw [Fintype.sum_eq_add_sum_subtype_ne _ τ₀] at hs0
          rw [show sumFn (t' + fun τ' ↦ Real.log (realEmb τ'.1 ((σ * s.1.out.1 * σ⁻¹).1 0 0 / (σ * s.1.out.1 * σ⁻¹).1 1 1))) = sumFn t' + ∑ τ' : {τ' // τ' ≠ τ₀}, Real.log (realEmb τ'.1 ((σ * s.1.out.1 * σ⁻¹).1 0 0 / (σ * s.1.out.1 * σ⁻¹).1 1 1)) from Finset.sum_add_distrib]
          simp only [← hspec_s] at hs0 ⊢; linarith
        · rw [hesp1 _ _ _ hτ, hesp1 _ _ _ hτ, hspec_s]; rfl
    have hind (s : S) : D_H.indicator (1 : HilbertHalfSpace F → ℝ≥0∞) (s • eCoord (u, (s_sum, t'))) = D'.indicator (1 : V' → ℝ≥0∞) (t' + fun τ' ↦ Real.log (realEmb τ'.1 ((σ * s.1.out.1 * σ⁻¹).1 0 0 / (σ * s.1.out.1 * σ⁻¹).1 1 1))) := by simp only [Set.indicator, Pi.one_apply, D_H, Set.mem_ofPred_eq, hact]
    simp_rw [hind]; exact (hD'_cov t').trans Nat.cast_one.symm)
  let r : InfinitePlace F → ℝ := fun τ ↦ realEmb τ (μ₁ : F) / realEmb τ (μ₂ : F)
  have hr_pos (τ) : 0 < r τ := (by have h2 : realEmb τ (μ₂ : F) ≠ 0 := (map_ne_zero (realEmb τ)).mpr μ₂.ne_zero; rw [show r τ = (realEmb τ (μ₁ : F) * realEmb τ (μ₂ : F)) / (realEmb τ (μ₂ : F)) ^ 2 by dsimp [r]; field_simp [h2]]; exact div_pos (diag_at_place hy.1 hdiag τ).1 (sq_pos_of_ne_zero h2))
  have hr_ne (τ) : r τ ≠ 1 := fun h ↦ hμ_ne (Units.ext ((realEmb τ).injective ((div_eq_one_iff_eq ((map_ne_zero (realEmb τ)).mpr μ₂.ne_zero)).mp h)))
  obtain ⟨hcusps, hbot, htop, hC_prod⟩ := hypTruncDomain_eq_two_cusps P c hσ_det hμ_ne hdiag; let C₁ : ℝ := FractionalIdeal.absNorm (rowIdeal P c (σ.1 1 0) (σ.1 1 1)); let C₀ : ℝ := FractionalIdeal.absNorm (rowIdeal P c (σ.1 0 0) (σ.1 0 1))
  have hrow_pos (i : Fin 2) : (0 : ℝ) < FractionalIdeal.absNorm (rowIdeal P c (σ.1 i 0) (σ.1 i 1)) := (by
    have hne : σ.1 i 0 ≠ 0 ∨ σ.1 i 1 ≠ 0 := by by_contra h0; push Not at h0; apply σ.det.ne_zero; rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; fin_cases i <;> simp_all
    have hrid : rowIdeal P c (σ.1 i 0) (σ.1 i 1) ≠ 0 := fun h0 ↦ by
      dsimp [rowIdeal] at h0; rcases hne with hx | hy'
      · exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx) (periodIdeal P c).ne_zero (le_antisymm (h0 ▸ show _ ≤ _ + _ from le_sup_left) bot_le)
      · exact (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy') (le_antisymm (h0 ▸ show _ ≤ _ + _ from le_sup_right) bot_le)
    exact Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr hrid))))
  have hC₁_pos : 0 < C₁ := hrow_pos 1; have hC₀_pos : 0 < C₀ := hrow_pos 0; have hT_gt : C₁ * C₀ < T := hC_prod.trans_lt hT; have hT_pos : 0 < T := lt_trans (mul_pos hC₁_pos hC₀_pos) hT_gt
  let a (u : InfinitePlace F → ℝ) : ℝ := Real.log (C₀ ^ 2 / T) - ∑ τ : InfinitePlace F, Real.log (1 + (u τ) ^ 2); let b : ℝ := Real.log (T / C₁ ^ 2)
  have hba (u : InfinitePlace F → ℝ) : b - a u = 2 * Real.log (T / (C₁ * C₀)) + ∑ τ : InfinitePlace F, Real.log (1 + (u τ) ^ 2) := (by dsimp [a, b]; rw [sub_sub_eq_add_sub, add_sub_right_comm, ← Real.log_div (by positivity) (by positivity), show (T / C₁ ^ 2) / (C₀ ^ 2 / T) = (T / (C₁ * C₀)) ^ 2 by field_simp, Real.log_pow]; push_cast; rfl)
  have hab_lt (u : InfinitePlace F → ℝ) : a u < b := (by have h2 : 0 ≤ ∑ τ : InfinitePlace F, Real.log (1 + (u τ) ^ 2) := Finset.sum_nonneg fun τ _ ↦ Real.log_nonneg (by linarith [sq_nonneg (u τ)]); rw [← sub_pos, hba]; linarith [Real.log_pos ((one_lt_div (mul_pos hC₁_pos hC₀_pos)).mpr hT_gt), h2])
  have hdom_iff (u : InfinitePlace F → ℝ) (s_sum : ℝ) (t' : V') : eCoord (u, (s_sum, t')) ∈ hypTruncDomain P c y.out.1 T ↔ a u ≤ s_sum ∧ s_sum ≤ b := (by
    let w := eUT (u, eSplit.symm (eShear.symm (s_sum, t')))
    have hw_coord (τ : InfinitePlace F) : (w τ).re / (w τ).im = u τ := by rw [show w τ = uhpUTEquiv (u τ, eSplit.symm (eShear.symm (s_sum, t')) τ) from rfl]; simp [uhpUTEquiv]
    have hprod_im : prodIm w = Real.exp s_sum := by have : ∀ τ, (w τ).im = Real.exp (eSplit.symm (eShear.symm (s_sum, t')) τ) := fun _ ↦ rfl; simp [prodIm, this, ← Real.exp_sum, hsum_t]
    change σ⁻¹ • w ∈ hypTruncDomain P c y.out.1 T ↔ _; simp only [hypTruncDomain, Set.mem_ofPred_eq, hcusps, or_imp, forall_and, forall_eq, hbot, htop, hw_coord, hprod_im, and_comm]
    have h_low : C₀ ^ 2 / (Real.exp s_sum * ∏ τ, (1 + (u τ) ^ 2)) ≤ T ↔ a u ≤ s_sum := by
      have hpos_p : 0 < ∏ τ : InfinitePlace F, (1 + (u τ) ^ 2) := Finset.prod_pos fun _ _ ↦ by positivity
      rw [div_le_iff₀ (mul_pos (Real.exp_pos _) hpos_p), mul_left_comm T (Real.exp s_sum) _, ← div_le_iff₀ (mul_pos hT_pos hpos_p), ← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp, Real.log_div (by positivity) (mul_pos hT_pos hpos_p).ne', Real.log_mul hT_pos.ne' hpos_p.ne', Real.log_prod fun _ _ ↦ by positivity]; dsimp [a]; rw [Real.log_div (by positivity) hT_pos.ne']; constructor <;> intro h <;> linarith
    exact and_congr h_low (by rw [← le_div_iff₀ (sq_pos_of_pos hC₁_pos), ← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp]))
  let K_const : ℂ := φ ((componentRep P c)⁻¹ * diagEmb y.out.1 * componentRep P c) * ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ) ^ Fintype.card (InfinitePlace F)) * ∏ τ : InfinitePlace F, ((if 0 < realEmb τ (μ₂ : F) then (1 : ℂ) else (-1 : ℂ) ^ k) * (((r τ) ^ ((k : ℝ) / 2) : ℝ) : ℂ))
  have hdiag_val (u : InfinitePlace F → ℝ) (s_sum : ℝ) (t' : V') : bergmanDiag P k φ c y.out.1 (eCoord (u, (s_sum, t'))) = K_const * ∏ τ : InfinitePlace F, hypKernel1D k (r τ) (u τ) := (by
    let w := eUT (u, eSplit.symm (eShear.symm (s_sum, t'))); change bergmanDiag P k φ c y.out.1 (σ⁻¹ • w) = _; rw [bergmanDiag_eq_prod_1D P k φ c y.out.2 (σ⁻¹ • w)]
    have hterm (τ : InfinitePlace F) : bergmanDiag1D k (toGLReal τ y.out.1) ((σ⁻¹ • w) τ) = ((if 0 < realEmb τ (μ₂ : F) then (1 : ℂ) else (-1 : ℂ) ^ k) * (((r τ) ^ ((k : ℝ) / 2) : ℝ) : ℂ)) * hypKernel1D k (r τ) (u τ) := by
      obtain ⟨hab_τ, hconj_τ⟩ := diag_at_place y.out.2 hdiag τ
      have hdet_y : 0 < ((toGLReal τ y.out.1).det : ℝ) := by rw [show ((toGLReal τ y.out.1).det : ℝ) = realEmb τ (y.out.1.det : F) by simp [toGLReal, RingHom.map_det]]; exact NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp y.out.2) τ (IsTotallyReal.isReal τ)
      have hdet_σ : 0 < ((toGLReal τ σ).det : ℝ) := by rw [show ((toGLReal τ σ).det : ℝ) = realEmb τ (σ.det : F) by simp [toGLReal, RingHom.map_det], hσ_det, map_one]; exact zero_lt_one
      rw [show (σ⁻¹ • w) τ = (toGLReal τ σ)⁻¹ • w τ by rw [HilbertModularForms.smul_apply, map_inv], bergmanDiag1D_conj_smul k hdet_y hdet_σ hconj_τ (w τ)]; exact bergmanDiag1D_diag_eq_hypKernel1D hab_τ (u τ) (eSplit.symm (eShear.symm (s_sum, t')) τ)
    rw [Finset.prod_congr rfl fun τ _ ↦ hterm τ, Finset.prod_mul_distrib]; dsimp [K_const]; ring)
  have hm_a : Measurable a := measurable_const.sub (Finset.measurable_sum _ fun τ _ ↦ Real.measurable_log.comp (measurable_const.add ((measurable_pi_apply τ).pow_const 2))); have hm_ker : Measurable fun u : InfinitePlace F → ℝ ↦ ∏ τ, hypKernel1D k (r τ) (u τ) := Finset.measurable_prod _ fun τ _ ↦ (measurable_hypKernel1D k (hr_pos τ)).comp (measurable_pi_apply τ); let f : HilbertHalfSpace F → ℂ := (hypTruncDomain P c y.out.1 T).indicator (bergmanDiag P k φ c y.out.1)
  have hf_eq : ∀ p, f (eCoord p) = (if a p.1 ≤ p.2.1 ∧ p.2.1 ≤ b then (1 : ℂ) else 0) * (K_const * ∏ τ, hypKernel1D k (r τ) (p.1 τ)) := fun ⟨u, s_sum, t'⟩ ↦ by dsimp [f]; rw [Set.indicator_apply, hdom_iff, hdiag_val]; split_ifs <;> simp
  have hf_meas : Measurable f := (by
    have hm : Measurable fun p : (InfinitePlace F → ℝ) × (ℝ × V') ↦ (if a p.1 ≤ p.2.1 ∧ p.2.1 ≤ b then (1 : ℂ) else 0) * (K_const * ∏ τ, hypKernel1D k (r τ) (p.1 τ)) :=
      (Measurable.ite ((measurableSet_le (hm_a.comp measurable_fst) (measurable_fst.comp measurable_snd)).inter (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const)) measurable_const measurable_const).mul (measurable_const.mul (hm_ker.comp measurable_fst))
    exact (show f = (fun p ↦ (if a p.1 ≤ p.2.1 ∧ p.2.1 ≤ b then (1 : ℂ) else 0) * (K_const * ∏ τ, hypKernel1D k (r τ) (p.1 τ))) ∘ eCoord.symm from funext fun z ↦ by obtain ⟨p, rfl⟩ := eCoord.surjective z; simp [eCoord.symm_apply_apply, hf_eq]) ▸ hm.comp eCoord.symm.measurable)
  have hf_inv (s : S) (z : HilbertHalfSpace F) : f (s • z) = f z := (by
    have hsz : s • z = s.1.out.1 • z := projGamma_smul_out P 𝔫 c s.1 z; have hs_comm := (stab_diag_spec P 𝔫 c hy hμ_ne hdiag s).1
    have hdiag_inv : bergmanDiag P k φ c y.out.1 (s • z) = bergmanDiag P k φ c y.out.1 z := by rw [hsz]; conv_rhs => rw [← bergmanDiag_conj_smul P k 𝔫 hφ c s.1.out.2 y.out.2 z, hs_comm]
    have hdom_inv : s • z ∈ hypTruncDomain P c y.out.1 T ↔ z ∈ hypTruncDomain P c y.out.1 T := by
      have hfix (κ : P1Cusp F) : y.out.1 • κ = κ ↔ y.out.1 • (s.1.out.1⁻¹ • κ) = s.1.out.1⁻¹ • κ := (by
        conv_lhs => rw [← hs_comm]
        rw [mul_smul, mul_smul]; exact ⟨fun h ↦ by simpa [inv_smul_smul] using congrArg (s.1.out.1⁻¹ • ·) h, fun h ↦ by rw [h, smul_inv_smul]⟩)
      have hht (κ : P1Cusp F) : siegelHeightCusp P c (s.1.out.1 • z) κ = siegelHeightCusp P c z (s.1.out.1⁻¹ • κ) := by simpa [smul_inv_smul] using siegelHeightCusp_smul P 𝔫 c s.1.out.2 z (s.1.out.1⁻¹ • κ)
      rw [hsz]; exact ⟨fun hz κ hk ↦ by simpa [hht (s.1.out.1 • κ), inv_smul_smul] using hz (s.1.out.1 • κ) ((hfix _).mpr (by simpa using hk)), fun hz κ hk ↦ by rw [hht κ]; exact hz _ ((hfix κ).mp hk)⟩
    dsimp [f]; by_cases hz : z ∈ hypTruncDomain P c y.out.1 T
    · rw [Set.indicator_of_mem (hdom_inv.mpr hz), Set.indicator_of_mem hz, hdiag_inv]
    · rw [Set.indicator_of_notMem (mt hdom_inv.mp hz), Set.indicator_of_notMem hz])
  have hdom_meas : MeasurableSet (hypTruncDomain P c y.out.1 T) := (by rw [show hypTruncDomain P c y.out.1 T = eCoord.symm ⁻¹' {p | a p.1 ≤ p.2.1 ∧ p.2.1 ≤ b} from by ext z; obtain ⟨p, rfl⟩ := eCoord.surjective z; simp [eCoord.symm_apply_apply, hdom_iff]]; exact eCoord.symm.measurable ((measurableSet_le (hm_a.comp measurable_fst) (measurable_fst.comp measurable_snd)).inter (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const)))
  rw [← integral_indicator hdom_meas]; change ∫ z, f z ∂quotMeasureSubgroup P 𝔫 c S = 0; rw [(integral_quotMeasureSubgroup_eq_setIntegral P 𝔫 c S hD_H_meas one_ne_zero hcov_H hf_meas hf_inv).2, Nat.cast_one, inv_one, one_mul, ← integral_indicator hD_H_meas, ← hmp_eCoord.integral_comp']
  let g₁ (u : InfinitePlace F → ℝ) (s_sum : ℝ) : ℂ := (Set.Icc (a u) b).indicator (fun _ ↦ K_const * ∏ τ, hypKernel1D k (r τ) (u τ)) s_sum; let g₂ (t' : V') : ℂ := D'.indicator (fun _ ↦ (1 : ℂ)) t'; let F_int : (InfinitePlace F → ℝ) × (ℝ × V') → ℂ := fun p ↦ g₁ p.1 p.2.1 * g₂ p.2.2
  have hF_eq : (fun p ↦ D_H.indicator f (eCoord p)) = F_int := (by ext ⟨u, s_sum, t'⟩; dsimp [D_H, F_int, g₁, g₂]; rw [Set.indicator_apply]; simp only [Set.mem_ofPred_eq, eCoord.symm_apply_apply]; by_cases ht : t' ∈ D' <;> by_cases hs : a u ≤ s_sum ∧ s_sum ≤ b <;> simp [ht, hs, hf_eq]); have hF_meas : Measurable F_int := (by rw [← hF_eq]; exact (hf_meas.indicator hD_H_meas).comp eCoord.measurable)
  have hF_int : Integrable F_int (volume.prod (volume.prod volume)) := (by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩; rw [HasFiniteIntegral, lintegral_prod _ hF_meas.eNorm.aemeasurable]
    have hinner (u : InfinitePlace F → ℝ) : ∫⁻ p₂ : ℝ × V', ‖F_int (u, p₂)‖ₑ ∂(volume.prod volume) = volume D' * (ENNReal.ofReal (b - a u) * (‖K_const‖ₑ * ‖∏ τ, hypKernel1D k (r τ) (u τ)‖ₑ)) := by
      rw [lintegral_prod (fun p₂ : ℝ × V' ↦ ‖F_int (u, p₂)‖ₑ) (hF_meas.comp (measurable_const.prodMk measurable_id)).eNorm.aemeasurable]
      have h_in (s_sum : ℝ) : ∫⁻ t' : V', ‖F_int (u, (s_sum, t'))‖ₑ ∂volume = volume D' * (Set.Icc (a u) b).indicator (fun _ ↦ ‖K_const‖ₑ * ‖∏ τ, hypKernel1D k (r τ) (u τ)‖ₑ) s_sum := by
        have h_pt (t' : V') : ‖F_int (u, (s_sum, t'))‖ₑ = D'.indicator (fun _ ↦ (Set.Icc (a u) b).indicator (fun _ ↦ ‖K_const‖ₑ * ‖∏ τ, hypKernel1D k (r τ) (u τ)‖ₑ) s_sum) t' := by by_cases ht : t' ∈ D' <;> by_cases hs : s_sum ∈ Set.Icc (a u) b <;> simp [F_int, g₁, g₂, ht, hs, eNorm_mul]
        simp_rw [h_pt]; rw [lintegral_indicator hD'_meas, setLIntegral_const, mul_comm _ (volume D')]
      simp_rw [h_in]; rw [lintegral_const_mul _ (measurable_const.indicator measurableSet_Icc), lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, mul_comm (ENNReal.ofReal (b - a u))]
    simp_rw [hinner]; rw [lintegral_const_mul _ (show Measurable fun u ↦ ENNReal.ofReal (b - a u) * (‖K_const‖ₑ * ‖∏ τ, hypKernel1D k (r τ) (u τ)‖ₑ) from (measurable_const.sub hm_a).ennreal_ofReal.mul (measurable_const.mul hm_ker.eNorm))]
    have h_hyp_int := (integrable_hypTruncatedIntegrand (k := k) (by omega) r hr_pos hr_ne (T / (C₁ * C₀))).hasFiniteIntegral
    have h_eq_norm : (∫⁻ u, ENNReal.ofReal (b - a u) * (‖K_const‖ₑ * ‖∏ τ, hypKernel1D k (r τ) (u τ)‖ₑ)) = ‖K_const‖ₑ * ∫⁻ (u : InfinitePlace F → ℝ), ‖((2 * Real.log (T / (C₁ * C₀)) + ∑ τ, Real.log (1 + (u τ) ^ 2) : ℝ) : ℂ) * ∏ τ, hypKernel1D k (r τ) (u τ)‖ₑ := by
      have hm_lin : Measurable fun u : InfinitePlace F → ℝ ↦ 2 * Real.log (T / (C₁ * C₀)) + ∑ τ, Real.log (1 + (u τ) ^ 2) := measurable_const.add (Finset.measurable_sum _ fun τ _ ↦ Real.measurable_log.comp (measurable_const.add ((measurable_pi_apply τ).pow_const 2)))
      rw [← lintegral_const_mul _ (show Measurable fun u : InfinitePlace F → ℝ ↦ ‖((2 * Real.log (T / (C₁ * C₀)) + ∑ τ, Real.log (1 + (u τ) ^ 2) : ℝ) : ℂ) * ∏ τ, hypKernel1D k (r τ) (u τ)‖ₑ from ((Complex.continuous_ofReal.measurable.comp hm_lin).mul hm_ker).eNorm)]; refine lintegral_congr fun u ↦ ?_
      rw [← hba u, show ‖((b - a u : ℝ) : ℂ) * ∏ τ, hypKernel1D k (r τ) (u τ)‖ₑ = ENNReal.ofReal (b - a u) * ‖∏ τ, hypKernel1D k (r τ) (u τ)‖ₑ by rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr (hab_lt u)).le]]; ring
    rw [h_eq_norm]; exact ENNReal.mul_lt_top hD'_vol (ENNReal.mul_lt_top ENNReal.coe_lt_top h_hyp_int))
  rw [hF_eq, integral_prod _ hF_int]
  have hinner_val (u : InfinitePlace F → ℝ) : ∫ p₂ : ℝ × V', F_int (u, p₂) ∂(volume.prod volume) = (volume.real D' : ℂ) * K_const * (((2 * Real.log (T / (C₁ * C₀)) + ∑ τ, Real.log (1 + (u τ) ^ 2) : ℝ) : ℂ) * ∏ τ, hypKernel1D k (r τ) (u τ)) := (by
    change ∫ p₂ : ℝ × V', g₁ u p₂.1 * g₂ p₂.2 ∂(volume.prod volume) = _; rw [integral_prod_mul (g₁ u) g₂]
    have hg1 : ∫ s_sum : ℝ, g₁ u s_sum = ((b - a u : ℝ) : ℂ) * (K_const * ∏ τ, hypKernel1D k (r τ) (u τ)) := by dsimp [g₁]; rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc, Complex.real_smul, max_eq_left (sub_nonneg.mpr (hab_lt u).le)]
    have hg2 : ∫ t' : V', g₂ t' = (volume.real D' : ℂ) := by dsimp [g₂]; rw [integral_indicator hD'_meas, setIntegral_const, Complex.real_smul, mul_one]
    rw [hg1, hg2, hba u]; ring)
  simp_rw [hinner_val, integral_const_mul]; change (volume.real D' : ℂ) * K_const * hypTruncatedOrbitalIntegral k r (T / (C₁ * C₀)) = 0
  rw [hypTruncatedOrbitalIntegral_eq_zero hg hk r hr_pos hr_ne (T / (C₁ * C₀)), mul_zero]

end Lib.HilbertGalois
