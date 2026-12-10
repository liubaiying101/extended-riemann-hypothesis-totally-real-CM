module

public import Lib.HilbertModularForms.Interface.CuspLabels
import Lib.HilbertModularForms.Analytic.FourierShift
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Unimodular cusp representative (`DK21` eq. (e:cuspcondition))

Proves translation and period-ideal invariance of the zeroth Fourier coefficient
(`fourierCoeff_zero_addReal`, `fourierCoeff_zero_eq_of_le`) and constructs a unimodular cusp
representative `𝒜'` with `det 𝒜'.mat = 1` preserving `normConstTerm` (`exists_cuspRep_det_one`).
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem fourierCoeff_zero_addReal {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ) (x : F) :
    fourierCoeff I (fun z ↦ φ (addReal x z)) 0 = fourierCoeff I φ 0 := by
  let bI := basisOfFractionalIdeal F I
  have hrl : ∀ t, addReal x (realLinComb I t) = realLinComb I (t + fun j ↦ (bI.repr x j : ℝ)) := fun t ↦ by
    ext w; simp only [realLinComb, addReal, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_I, Pi.add_apply]
    conv_lhs => rw [← bI.sum_repr x]
    simp [Algebra.smul_def, eq_ratCast, add_mul, Finset.sum_add_distrib, bI]; ring
  have hper_t : ∀ (n : Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℤ) t,
      φ (realLinComb I (t + fun j ↦ (n j : ℝ))) = φ (realLinComb I t) := fun n t ↦ by
    have hβ : ∑ j, n j • bI j ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := by
      change _ ∈ (I : Set F); rw [← mem_span_basisOfFractionalIdeal]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (n j) (Submodule.subset_span ⟨j, rfl⟩)
    rw [show realLinComb I (t + fun j ↦ (n j : ℝ)) = addReal (∑ j, n j • bI j) (realLinComb I t) from by
      ext w; simp [realLinComb, addReal, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_I, zsmul_eq_mul, add_mul, Finset.sum_add_distrib, bI]; ring, hper _ hβ]
  simp only [fourierCoeff_of_mem_dual _ (FractionalIdeal.zero_mem _), eF, map_zero, Complex.ofReal_zero,
    zero_mul, Finset.sum_const_zero, mul_zero, Complex.exp_zero, inv_one, mul_one, hrl]
  exact integral_piIcc_add_right (continuous_comp_realLinComb hhol) hper_t _

theorem fourierCoeff_zero_eq_of_le {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hIJ : (I : FractionalIdeal (𝓞 F)⁰ F) ≤ (J : FractionalIdeal (𝓞 F)⁰ F))
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic J φ) :
    fourierCoeff I φ 0 = fourierCoeff J φ 0 := by
  let bI := basisOfFractionalIdeal F I; let bJ := basisOfFractionalIdeal F J
  have hA_int : ∀ j i, ∃ z : ℤ, bJ.repr (bI j) i = (z : ℚ) := fun j i ↦ by
    have hj : bI j ∈ (J : Set F) := by
      change bI j ∈ (J : FractionalIdeal (𝓞 F)⁰ F)
      exact hIJ ((mem_span_basisOfFractionalIdeal (I := I)).mp (Submodule.subset_span ⟨j, rfl⟩))
    rw [← mem_span_basisOfFractionalIdeal (I := J)] at hj
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hj
    exact ⟨c i, by rw [← hc, Finsupp.sum, map_sum]; simp [← Int.cast_smul_eq_zsmul ℚ, map_smul,
      show basisOfFractionalIdeal F J = bJ from rfl, bJ.repr_self, Finsupp.single_apply]; intro h; simp [h]⟩
  choose A hA using hA_int
  have hsurj : Function.Surjective
      (fun (t : Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) i ↦ ∑ j, (A j i : ℝ) * t j) :=
    fun s ↦ ⟨fun j ↦ ∑ i, (bI.repr (bJ i) j : ℝ) * s i, funext fun i ↦ by
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      have hcoord : ∀ i', ∑ j, (A j i : ℝ) * (bI.repr (bJ i') j : ℝ) = if i' = i then 1 else 0 := fun i' ↦ by
        have h := congrArg (fun x : F ↦ Finsupp.lapply (R := ℚ) i (bJ.repr x)) (bI.sum_repr (bJ i'))
        simp only [map_sum, map_smul, Finsupp.lapply_apply, smul_eq_mul, bJ.repr_self, Finsupp.single_apply] at h
        rw [show (∑ j, (A j i : ℝ) * (bI.repr (bJ i') j : ℝ)) = ((∑ j, bJ.repr (bI j) i * bI.repr (bJ i') j : ℚ) : ℝ) from by
          rw [Rat.cast_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [hA j i],
          show ∑ j, bJ.repr (bI j) i * bI.repr (bJ i') j = if i' = i then (1 : ℚ) else 0 from by simpa [mul_comm] using h]
        split_ifs <;> simp
      simp_rw [← mul_assoc, ← Finset.sum_mul, hcoord]; simp⟩
  have hrl : ∀ t, realLinComb J (fun i ↦ ∑ j, (A j i : ℝ) * t j) = realLinComb I t := fun t ↦ by
    ext w; simp only [realLinComb, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_I, Complex.ofReal_sum, Complex.ofReal_mul]
    have h1 : ∀ j, ((t j : ℝ) : ℂ) * (realEmb w (bI j) : ℂ) =
        ∑ i, ((A j i : ℝ) : ℂ) * ((t j : ℝ) : ℂ) * (realEmb w (bJ i) : ℂ) := fun j ↦ by
      have hrep : bI j = ∑ i, (A j i : ℚ) • bJ i := by
        conv_lhs => rw [← bJ.sum_repr (bI j)]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hA j i]
      simpa [map_sum, Algebra.smul_def, Finset.mul_sum, mul_left_comm, mul_assoc] using
        congrArg (fun x : F ↦ ((t j : ℝ) : ℂ) * (realEmb w x : ℂ)) hrep
    exact congrArg (· + Complex.I) <| by simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (h1 j).symm
  have hperJ : ∀ (n : Module.Free.ChooseBasisIndex ℤ (J : FractionalIdeal (𝓞 F)⁰ F) → ℤ) s,
      φ (realLinComb J (s + fun i ↦ (n i : ℝ))) = φ (realLinComb J s) := fun n s ↦ by
    have hβ : ∑ i, n i • bJ i ∈ (J : FractionalIdeal (𝓞 F)⁰ F) := by
      change _ ∈ (J : Set F); rw [← mem_span_basisOfFractionalIdeal]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (n i) (Submodule.subset_span ⟨i, rfl⟩)
    rw [show realLinComb J (s + fun i ↦ (n i : ℝ)) = addReal (∑ i, n i • bJ i) (realLinComb J s) from by
      ext w; simp [realLinComb, addReal, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_I, zsmul_eq_mul, add_mul, Finset.sum_add_distrib, bJ]; ring, hper _ hβ]
  simp only [fourierCoeff_of_mem_dual _ (FractionalIdeal.zero_mem _), eF, map_zero, Complex.ofReal_zero,
    zero_mul, Finset.sum_const_zero, mul_zero, Complex.exp_zero, inv_one, mul_one]
  unfold unitCube; simp_rw [← hrl]
  exact integral_piIcc_linearEquiv_int (fun i j ↦ A j i) hsurj (continuous_comp_realLinComb hhol) hperJ

/-- Existence of a unimodular cusp representative `A' = [[α, β], [γ, δ]]` with `det A' = 1`,
`β ∈ (t_λ 𝔡 𝔟_𝒜 𝔤)⁻¹`, `δ ∈ 𝔟 (𝔟_𝒜 𝔤)⁻¹`, and the same normalized constant terms as `𝒜`
(`DK21` eq. (e:cuspcondition)). -/
theorem exists_cuspRep_det_one (P : PolarizationData F) (k : ℤ) (𝔫 𝔟 : (Ideal (𝓞 F))⁰)
    (𝒜 : CuspRep F) :
    let 𝔤 : (Ideal (𝓞 F))⁰ :=
      ⟨𝔟.1 ⊔ cuspC P 𝒜, mem_nonZeroDivisors_of_ne_zero fun h ↦ by
        have hbot : 𝔟.1 ⊔ cuspC P 𝒜 = ⊥ := by simpa [Ideal.zero_eq_bot] using h
        exact nonZeroDivisors.ne_zero 𝔟.2
          (by rw [Ideal.zero_eq_bot]; exact le_antisymm (le_sup_left.trans hbot.le) bot_le)⟩
    ∃ 𝒜' : CuspRep F,
      𝒜'.cl = 𝒜.cl ∧ 𝒜'.a = 𝒜.a ∧ 𝒜'.c = 𝒜.c ∧ 𝒜'.mat.det = 1 ∧
        ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1) ∈
          (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹ :
            FractionalIdeal (𝓞 F)⁰ F) ∧
        ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1) ∈
          (FractionalIdeal.mk0 F 𝔟 * (cuspB P 𝒜)⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹ :
            FractionalIdeal (𝓞 F)⁰ F) ∧
        ∀ f ∈ ModularForms k (K1 𝔫), normConstTerm P k 𝔫 f 𝒜' = normConstTerm P k 𝔫 f 𝒜 := by
  intro 𝔤
  let Binv : FractionalIdeal (𝓞 F)⁰ F := ↑(cuspB P 𝒜)⁻¹
  let G : FractionalIdeal (𝓞 F)⁰ F := ↑(FractionalIdeal.mk0 F 𝔤)
  let Ginv : FractionalIdeal (𝓞 F)⁰ F := ↑(FractionalIdeal.mk0 F 𝔤)⁻¹
  let J₁ : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a * Binv
  let J₂ : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c * ↑(periodIdeal P 𝒜.cl) * Binv
  have hBBinv : (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) * Binv = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hGGinv : G * Ginv = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hJ12 : J₁ ⊔ J₂ = 1 := by change (FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a * Binv + _ * Binv) = 1; rw [← add_mul]; exact hBBinv
  have hJ1_le : J₁ ≤ 1 := hJ12 ▸ le_sup_left; have hJ2_le : J₂ ≤ 1 := hJ12 ▸ le_sup_right
  have hC_eq : (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) = J₂ := FractionalIdeal.ext fun x ↦ by
    rw [FractionalIdeal.mem_coeIdeal]; refine ⟨fun ⟨r, hr, hrx⟩ ↦ hrx ▸ hr, fun hx ↦ ?_⟩
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hJ2_le hx)
    exact ⟨r, show algebraMap (𝓞 F) F r ∈ (J₂ : Submodule (𝓞 F) F) from by rwa [hr], hr⟩
  have hG_eq : G = (𝔟.1 : FractionalIdeal (𝓞 F)⁰ F) ⊔ J₂ := by simp only [G, FractionalIdeal.coe_mk0, 𝔤, FractionalIdeal.coeIdeal_sup, hC_eq]; rfl
  let K₁ : FractionalIdeal (𝓞 F)⁰ F := (𝔟.1 : FractionalIdeal (𝓞 F)⁰ F) * Ginv
  let K₂ : FractionalIdeal (𝓞 F)⁰ F := J₂ * Ginv
  have hK12 : K₁ ⊔ K₂ = 1 := by change ((𝔟.1 : FractionalIdeal (𝓞 F)⁰ F) * Ginv + J₂ * Ginv) = 1; rw [← add_mul]; change ((𝔟.1 : FractionalIdeal (𝓞 F)⁰ F) ⊔ J₂) * Ginv = 1; rw [← hG_eq, hGGinv]
  have hK1_le : K₁ ≤ 1 := hK12 ▸ le_sup_left; have hK2_le : K₂ ≤ 1 := hK12 ▸ le_sup_right
  have h1_le_Ginv : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ Ginv :=
    hGGinv.symm.le.trans ((mul_le_mul_of_nonneg_right FractionalIdeal.coeIdeal_le_one zero_le).trans_eq (one_mul _))
  have hJK : J₁ * K₁ ⊔ K₂ = 1 :=
    le_antisymm (sup_le ((mul_le_mul hJ1_le hK1_le zero_le zero_le).trans_eq (one_mul 1)) hK2_le) <| by
      have hJ1K2 : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ J₁ ⊔ K₂ :=
        hJ12 ▸ sup_le_sup_left (by simpa using mul_le_mul_of_nonneg_left h1_le_Ginv zero_le) J₁
      calc (1 : FractionalIdeal (𝓞 F)⁰ F) = 1 * 1 := (one_mul 1).symm
        _ ≤ (J₁ ⊔ K₂) * (K₁ ⊔ K₂) := mul_le_mul hJ1K2 hK12.ge zero_le zero_le
        _ = (J₁ * K₁ + K₂ * K₁) + (J₁ * K₂ + K₂ * K₂) := by change (J₁ + K₂) * (K₁ + K₂) = _; rw [mul_add, add_mul, add_mul]
        _ ≤ (J₁ * K₁) ⊔ K₂ := sup_le (sup_le le_sup_left (le_sup_of_le_right ((mul_le_mul_of_nonneg_left hK1_le zero_le).trans_eq (mul_one _))))
          (sup_le (le_sup_of_le_right ((mul_le_mul_of_nonneg_right hJ1_le zero_le).trans_eq (one_mul _)))
            (le_sup_of_le_right ((mul_le_mul_of_nonneg_right hK2_le zero_le).trans_eq (one_mul _))))
  have h1mem : (1 : F) ∈ ((J₁ * K₁ ⊔ K₂ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) := by
    rw [hJK]; exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨1, map_one _⟩
  rw [FractionalIdeal.coeToSubmodule_sup, Submodule.mem_sup] at h1mem
  obtain ⟨x, hx, y, hy, hxy⟩ := h1mem
  have hfactor : ∀ (c : F) (M : FractionalIdeal (𝓞 F)⁰ F) (z : F),
      z ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ c * M → ∃ m ∈ M, c * m = z := fun c M z hz ↦ by
    by_cases hc : c = 0
    · subst hc; simp only [map_zero, zero_mul, FractionalIdeal.mem_zero_iff] at hz; exact ⟨0, M.zero_mem, by simp [hz]⟩
    · refine ⟨c⁻¹ * z, ?_, mul_inv_cancel_left₀ hc z⟩
      have hz' := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ c⁻¹) hz
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at hz'
  obtain ⟨δ, hδ_mem, hδ_eq⟩ := hfactor 𝒜.a (FractionalIdeal.mk0 F 𝔟 * Binv * Ginv) x <| by
    rwa [show FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a * (FractionalIdeal.mk0 F 𝔟 * Binv * Ginv) = J₁ * K₁ by dsimp only [J₁, K₁]; rw [FractionalIdeal.coe_mk0]; ring]
  obtain ⟨β', hβ'_mem, hβ'_eq⟩ := hfactor 𝒜.c ((periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) * Binv * Ginv) y <| by
    rwa [show FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c * ((periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) * Binv * Ginv) = K₂ by dsimp only [J₂, K₂]; ring]
  let β : F := -β'
  have hβ_mem : β ∈ (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := Submodule.neg_mem _ hβ'_mem
  have hdet1 : 𝒜.a * δ - β * 𝒜.c = 1 := by dsimp [β]; linear_combination hδ_eq + hβ'_eq + hxy
  let A' : GL (Fin 2) F := ⟨!![𝒜.a, β; 𝒜.c, δ], !![δ, -β; -𝒜.c, 𝒜.a],
    by ext i j; fin_cases i <;> fin_cases j <;> simp; all_goals (try rw [mul_comm δ 𝒜.a]); (try rw [mul_comm 𝒜.c β]); (try rw [eq_add_of_sub_eq hdet1]); ring,
    by ext i j; fin_cases i <;> fin_cases j <;> simp; all_goals (try rw [mul_comm δ 𝒜.a]); (try rw [mul_comm 𝒜.c β]); (try rw [eq_add_of_sub_eq hdet1]); ring⟩
  have hA'_det : A'.det = 1 := Units.ext <| by simp [A', Matrix.det_fin_two, hdet1]
  let 𝒜' : CuspRep F := ⟨A', by rw [mem_GL2Plus_iff, hA'_det]; exact NumberField.isTotallyPositive_one, 𝒜.cl⟩
  refine ⟨𝒜', rfl, rfl, rfl, hA'_det, hβ_mem, hδ_mem, fun f hf ↦ ?_⟩
  have hdn' : detNormFactor k A' = 1 := by simp [detNormFactor, hA'_det]
  rw [normConstTerm, normConstTerm, show cuspB P 𝒜' = cuspB P 𝒜 from rfl, show 𝒜'.cl = 𝒜.cl from rfl,
    show 𝒜'.mat = A' from rfl, hdn', mul_one]
  suffices hfc : fourierCoeff (cuspPeriodIdeal 𝔫 (cuspRepToGL P 𝒜')) (fun z ↦ f z (cuspRepToGL P 𝒜')) 0 =
      detNormFactor k 𝒜.mat * fourierCoeff (cuspPeriodIdeal 𝔫 (cuspRepToGL P 𝒜)) (fun z ↦ f z (cuspRepToGL P 𝒜)) 0 by rw [hfc]; ring
  let b : GL (Fin 2) F := 𝒜'.mat⁻¹ * 𝒜.mat; let d : Fˣ := 𝒜.mat.det; let y₀ : F := (b : Matrix (Fin 2) (Fin 2) F) 0 1
  have hb00 : (b : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 := by
    change ((↑𝒜'.mat⁻¹ : Matrix (Fin 2) (Fin 2) F) * (𝒜.mat : Matrix (Fin 2) (Fin 2) F)) 0 0 = 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; change δ * 𝒜.a + (-β) * 𝒜.c = 1
    rw [mul_comm δ 𝒜.a, eq_add_of_sub_eq hdet1]; ring
  have hb10 : (b : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
    change ((↑𝒜'.mat⁻¹ : Matrix (Fin 2) (Fin 2) F) * (𝒜.mat : Matrix (Fin 2) (Fin 2) F)) 1 0 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; change (-𝒜.c) * 𝒜.a + 𝒜.a * 𝒜.c = 0; ring
  have hd_pos : NumberField.IsTotallyPositive (d : F) := mem_GL2Plus_iff.mp 𝒜.det_pos
  have hb_det : b.det = d := by simp [b, d, show 𝒜'.mat = A' from rfl, hA'_det]
  have hb11 : (b : Matrix (Fin 2) (Fin 2) F) 1 1 = (d : F) := by
    have hd := congrArg Units.val hb_det
    rwa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hb00, hb10, one_mul, mul_zero, sub_zero] at hd
  have hb_pos : b ∈ GL2Plus F := by rw [mem_GL2Plus_iff, hb_det]; exact hd_pos
  have hb_inv : b⁻¹ = diagGLF 1 d⁻¹ * Matrix.GeneralLinearGroup.upperRightHom (-y₀ / (d : F)) := by
    apply inv_eq_of_mul_eq_one_right; apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [diagGLF, Matrix.mul_apply, Fin.sum_univ_two, hb00, hb10, hb11, y₀];
      (field_simp [d.ne_zero]; ring)
  let h := cuspRepToGL P 𝒜; let h' := cuspRepToGL P 𝒜'
  have hh' : h' = diagEmb b * h := by
    change diagEmb 𝒜'.mat⁻¹ * componentRep P 𝒜.cl = diagEmb (𝒜'.mat⁻¹ * 𝒜.mat) * (diagEmb 𝒜.mat⁻¹ * componentRep P 𝒜.cl)
    simp [map_mul, mul_assoc]
  let φ : HilbertHalfSpace F → ℂ := fun z ↦ f z h; let φ' : HilbertHalfSpace F → ℂ := fun z ↦ f z h'
  have hhol_φ : IsHolomorphic φ := hf.1.2 h; have hhol_φ' : IsHolomorphic φ' := hf.1.2 h'
  have hper_φ : IsPeriodic (cuspPeriodIdeal 𝔫 h) φ := isPeriodic_at_cusp hf h; have hper_φ' : IsPeriodic (cuspPeriodIdeal 𝔫 h') φ' := isPeriodic_at_cusp hf h'
  have hdiag_smul : ∀ z : HilbertHalfSpace F, diagGLF (1 : Fˣ) d⁻¹ • z = diagGLF d 1 • z := fun z ↦ by
    ext w
    have h1 : 0 < ((toGLReal w (diagGLF (1 : Fˣ) d⁻¹)).det : ℝ) := by
      simpa [toGLReal, diagGLF, Matrix.det_fin_two, realEmb] using NumberField.isTotallyPositive_iff.mp hd_pos.inv w (IsTotallyReal.isReal w)
    have h2 : 0 < ((toGLReal w (diagGLF d 1)).det : ℝ) := toGLReal_det_pos (by rw [mem_GL2Plus_iff]; simpa [diagGLF] using hd_pos) w
    rw [smul_apply, smul_apply, UpperHalfPlane.coe_smul_of_det_pos h1, UpperHalfPlane.coe_smul_of_det_pos h2]
    simp [toGLReal, diagGLF, UpperHalfPlane.num, UpperHalfPlane.denom, div_eq_mul_inv]; ring
  have hd_norm_pos : (0 : ℝ) < Algebra.norm ℚ (d : F) := by exact_mod_cast NumberField.norm_pos_of_isTotallyPositive d.ne_zero hd_pos
  have hsl_diag : ∀ z : HilbertHalfSpace F, slash k (diagGLF (1 : Fˣ) d⁻¹) φ z = detNormFactor k 𝒜.mat * φ (diagGLF d 1 • z) := fun z ↦ by
    rw [slash, hdiag_smul, automorphyFactor]; congr 1
    have hnorm_inv : Algebra.norm ℚ ((d⁻¹ : Fˣ) : F) = (Algebra.norm ℚ (d : F))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
    have hdn1 : detNormFactor k (diagGLF (1 : Fˣ) d⁻¹) = (((Algebra.norm ℚ (d : F) : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) := by
      rw [detNormFactor, show (diagGLF (1 : Fˣ) d⁻¹).det = d⁻¹ from Units.ext (by simp [diagGLF]),
        hnorm_inv, Rat.cast_inv, abs_inv, abs_of_pos hd_norm_pos, Real.inv_rpow hd_norm_pos.le,
        ← Real.rpow_neg hd_norm_pos.le, neg_div]
    have hprod_emb : ∏ w : InfinitePlace F, ((realEmb w (d : F) : ℝ) : ℂ) = ((Algebra.norm ℚ (d : F) : ℝ) : ℂ) := by
      rw [Complex.ofReal_ratCast, ← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ (d : F)), Algebra.norm_eq_prod_embeddings ℚ ℂ (d : F)]
      exact Fintype.prod_equiv (infinitePlaceAlgEquiv (F := F)) (fun w ↦ ((realEmb w (d : F) : ℝ) : ℂ))
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ (d : F)) fun w ↦ by simp [infinitePlaceAlgEquiv, realEmb, InfinitePlace.embedding_of_isReal_apply]
    have hprod1 : ∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w (diagGLF (1 : Fˣ) d⁻¹)) (z w)) ^ (-k) = ((Algebra.norm ℚ (d : F) : ℝ) : ℂ) ^ k := by
      simp_rw [show ∀ w, UpperHalfPlane.denom (toGLReal w (diagGLF (1 : Fˣ) d⁻¹)) (z w) =
        ((realEmb w (d : F) : ℝ) : ℂ)⁻¹ from fun w ↦ by simp [UpperHalfPlane.denom, toGLReal, diagGLF], zpow_neg, inv_zpow, inv_inv]
      rw [Finset.prod_zpow, hprod_emb]
    rw [hdn1, hprod1, ← Complex.ofReal_zpow, ← Complex.ofReal_mul, ← Real.rpow_intCast _ k, ← Real.rpow_add hd_norm_pos]
    change (((Algebra.norm ℚ (d : F) : ℝ) ^ (-(k : ℝ) / 2 + k) : ℝ) : ℂ) = ((|(Algebra.norm ℚ (d : F) : ℝ)| ^ ((k : ℝ) / 2) : ℝ) : ℂ)
    rw [abs_of_pos hd_norm_pos]; congr 2; ring
  let ψ₁ : HilbertHalfSpace F → ℂ := fun z ↦ φ (diagGLF d 1 • z); let ψ₂ : HilbertHalfSpace F → ℂ := fun z ↦ ψ₁ (addReal (-y₀ / (d : F)) z)
  have hφ'_eq : φ' = detNormFactor k 𝒜.mat • ψ₂ := funext fun z ↦ by
    have haut := congrFun (mem_automorphicSubmodule_iff.mp hf.1.1.1 b⁻¹ (inv_mem hb_pos) h') z
    have hbh : (fun w ↦ f w (diagEmb b⁻¹ * h')) = φ := funext fun w ↦ by rw [hh', ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    rw [hbh, hb_inv, slash_mul k (by rw [mem_GL2Plus_iff]; simpa [diagGLF] using hd_pos.inv)
      (by rw [mem_GL2Plus_iff]; simp [Matrix.det_fin_two]), slash_upperRightHom] at haut
    change f z h' = detNormFactor k 𝒜.mat * φ (diagGLF d 1 • addReal (-y₀ / (d : F)) z); rw [← haut, hsl_diag]
  let J : (FractionalIdeal (𝓞 F)⁰ F)ˣ := (toPrincipalIdeal (𝓞 F) F d)⁻¹ * cuspPeriodIdeal 𝔫 h
  have hIJ : (cuspPeriodIdeal 𝔫 h : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (d : F) * (J : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show cuspPeriodIdeal 𝔫 h = toPrincipalIdeal (𝓞 F) F d * J from by simp [J], Units.val_mul, coe_toPrincipalIdeal]
  have hper_ψ₁ : IsPeriodic J ψ₁ := fun β hβ z ↦ by
    have hβ' : (d : F) * β ∈ (cuspPeriodIdeal 𝔫 h : FractionalIdeal (𝓞 F)⁰ F) := by rw [hIJ]; exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hβ
    have hsm : diagGLF d 1 • addReal β z = addReal ((d : F) * β) (diagGLF d 1 • z) := by
      ext w; simp only [smul_apply, addReal, UpperHalfPlane.coe_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.num,
        UpperHalfPlane.denom, toGLReal, diagGLF, Matrix.GeneralLinearGroup.map_apply, TauCeti.diagGL_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
      rw [UpperHalfPlane.σ]; split_ifs <;> simp [mul_add]
    change φ (diagGLF d 1 • addReal β z) = φ (diagGLF d 1 • z); rw [hsm, hper_φ _ hβ']
  have hdn_ne : detNormFactor k 𝒜.mat ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hd_norm_pos.ne') _).ne'
  have hhol_ψ₁ : IsHolomorphic ψ₁ := by
    rw [show ψ₁ = (detNormFactor k 𝒜.mat)⁻¹ • slash k (diagGLF (1 : Fˣ) d⁻¹) φ from funext fun z ↦ by simp [ψ₁, hsl_diag z, ← mul_assoc, inv_mul_cancel₀ hdn_ne]]
    exact (hhol_φ.slash k (by rw [mem_GL2Plus_iff]; simpa [diagGLF] using hd_pos.inv)).smul _
  have hhol_ψ₂ : IsHolomorphic ψ₂ := by
    rw [show ψ₂ = (detNormFactor k 𝒜.mat)⁻¹ • φ' from funext fun z ↦ by simp [hφ'_eq, ← mul_assoc, inv_mul_cancel₀ hdn_ne]]
    exact hhol_φ'.smul _
  have hper_ψ₂_J : IsPeriodic J ψ₂ := fun β hβ z ↦ by
    have hadd : addReal (-y₀ / (d : F)) (addReal β z) = addReal β (addReal (-y₀ / (d : F)) z) := by ext w; simp [addReal]; ring
    change ψ₁ (addReal (-y₀ / (d : F)) (addReal β z)) = ψ₁ (addReal (-y₀ / (d : F)) z); rw [hadd, hper_ψ₁ β hβ]
  have hper_ψ₂_I' : IsPeriodic (cuspPeriodIdeal 𝔫 h') ψ₂ := fun β hβ z ↦ by have h1 := hper_φ' β hβ z; rw [hφ'_eq] at h1; exact mul_left_cancel₀ hdn_ne h1
  obtain ⟨m₀, hm₀, hm₀_mem⟩ := ((cuspPeriodIdeal 𝔫 h' : FractionalIdeal (𝓞 F)⁰ F) * ((J⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)).2
  let m₀u : Fˣ := Units.mk0 (m₀ : F) (by exact_mod_cast nonZeroDivisors.ne_zero hm₀)
  let K : (FractionalIdeal (𝓞 F)⁰ F)ˣ := toPrincipalIdeal (𝓞 F) F m₀u * cuspPeriodIdeal 𝔫 h'
  have hKeq : (K : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (m₀u : F) * (cuspPeriodIdeal 𝔫 h' : FractionalIdeal (𝓞 F)⁰ F) := by simp [K, coe_toPrincipalIdeal]
  have hKI' : (K : FractionalIdeal (𝓞 F)⁰ F) ≤ (cuspPeriodIdeal 𝔫 h' : FractionalIdeal (𝓞 F)⁰ F) := by
    have hm_le : FractionalIdeal.spanSingleton (𝓞 F)⁰ (m₀u : F) ≤ 1 := FractionalIdeal.spanSingleton_le_iff_mem.mpr ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨m₀, rfl⟩)
    rw [hKeq]; simpa using mul_le_mul hm_le (le_refl _) bot_le bot_le
  have hKJ : (K : FractionalIdeal (𝓞 F)⁰ F) ≤ (J : FractionalIdeal (𝓞 F)⁰ F) := by
    have hle1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (m₀u : F) * ((cuspPeriodIdeal 𝔫 h' : FractionalIdeal (𝓞 F)⁰ F) * ((J⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)) ≤ 1 := by
      rw [FractionalIdeal.mul_le]; intro a ha b hb; obtain ⟨r, hr, rfl⟩ := hfactor (m₀u : F) 1 a (by simpa using ha)
      have hmb : (m₀u : F) * b ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr (hm₀_mem b hb)
      simpa [mul_assoc, mul_left_comm] using FractionalIdeal.mul_mem_mul hr hmb
    rw [hKeq]; simpa only [mul_assoc, ← Units.val_inv_eq_inv_val, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, one_mul] using mul_le_mul hle1 (le_refl (J : FractionalIdeal (𝓞 F)⁰ F)) bot_le bot_le
  change fourierCoeff (cuspPeriodIdeal 𝔫 h') φ' 0 = detNormFactor k 𝒜.mat * fourierCoeff (cuspPeriodIdeal 𝔫 h) φ 0
  rw [hφ'_eq, fourierCoeff_smul, ← fourierCoeff_zero_eq_of_le hKI' hhol_ψ₂ hper_ψ₂_I',
    fourierCoeff_zero_eq_of_le hKJ hhol_ψ₂ hper_ψ₂_J, fourierCoeff_zero_addReal hhol_ψ₁ hper_ψ₁,
    fourierCoeff_scale_pos hd_pos hIJ hhol_φ hper_φ 0, mul_zero]

end Lib.HilbertModularForms
