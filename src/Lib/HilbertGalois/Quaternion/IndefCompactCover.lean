module

public import Lib.HilbertGalois.Quaternion.IndefQuatDefs
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar

/-!
# Compact fundamental cover for indefinite Shimura-curve quotients `Γ_g \ ℍ`
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
  UpperHalfPlane
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Compact fundamental cover for the arithmetic Fuchsian quotient `Γ_g \ ℍ` attached to a division
Shimura-curve quaternion algebra `D` (`[F : ℚ] ≥ 2`). -/
theorem exists_compact_indefQuot_cover (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (g : D.QuatAdelic) :
    ∃ C : Set UpperHalfPlane, IsCompact C ∧
      ∀ z : UpperHalfPlane, ∃ γ ∈ D.indefCosetStab τ₀ K g,
        (D.toGL2Real τ₀ hsplit γ.1) • z ∈ C := by
  classical
  let _ := hcpt; let _ := isTopologicalRing_adelicRing D
  obtain ⟨τ₁, _, hram⟩ := exists_ramInfPlace_ne D τ₀ hcurve hg
  obtain ⟨d, da', db', hd, hda', hdb'⟩ := exists_quatBox_denom D
  let φ₀ := Classical.choice hsplit
  have hdF : realEmb τ₀ (d : F) ≠ 0 := (map_ne_zero _).mpr (by exact_mod_cast hd)
  let matToVec : Matrix (Fin 2) (Fin 2) ℝ ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun M := ![M 0 0, M 0 1, M 1 0, M 1 1], invFun v := !![v 0, v 1; v 2, v 3]
      left_inv M := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      right_inv v := by ext i; fin_cases i <;> rfl
      map_add' _ _ := by ext i; fin_cases i <;> rfl, map_smul' _ _ := by ext i; fin_cases i <;> rfl }
  let scaleAt0 : (Fin 4 → ℝ) ≃ₗ[ℝ] D.atInfPlace τ₀ :=
    { toFun v := ⟨v 0, realEmb τ₀ (d : F) * v 1, realEmb τ₀ (d : F) * v 2, realEmb τ₀ (d : F) ^ 2 * v 3⟩
      invFun q := ![q.re, (realEmb τ₀ (d : F))⁻¹ * q.imI, (realEmb τ₀ (d : F))⁻¹ * q.imJ,
        (realEmb τ₀ (d : F) ^ 2)⁻¹ * q.imK]
      left_inv v := by ext i; fin_cases i <;> simp [hdF]
      right_inv q := by ext <;> simp [hdF]
      map_add' _ _ := by ext <;> simp <;> ring, map_smul' _ _ := by ext <;> simp <;> ring }
  let L₀ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) := (scaleAt0.trans φ₀.toLinearEquiv).trans matToVec
  let E4 := Fin 4 → InfinitePlace F → ℝ
  let b4 := quatRealBasis F
  have : MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure E4) := inferInstance
  have hfund := ZSpan.isAddFundamentalDomain' b4 MeasureTheory.volume
  have hfin_vol := (ZSpan.fundamentalDomain_isBounded b4).measure_lt_top (μ := (MeasureTheory.volume : MeasureTheory.Measure E4))
  let mkAt0 (f : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) : E4 ≃ₗ[ℝ] E4 :=
    { toFun u i τ := if τ = τ₀ then f (fun j ↦ u j τ₀) i else u i τ
      invFun u i τ := if τ = τ₀ then f.symm (fun j ↦ u j τ₀) i else u i τ
      left_inv u := by ext i τ; by_cases h : τ = τ₀ <;> simp [h]
      right_inv u := by ext i τ; by_cases h : τ = τ₀ <;> simp [h]
      map_add' u v := by
        ext i τ; by_cases h : τ = τ₀ <;> simp [E4, h]
        exact congrFun (f.map_add (fun j ↦ u j τ₀) (fun j ↦ v j τ₀)) i
      map_smul' c u := by
        ext i τ; by_cases h : τ = τ₀ <;> simp [E4, h]
        exact congrFun (f.map_smul c (fun j ↦ u j τ₀)) i }
  let T₀ : E4 ≃ₗ[ℝ] E4 := mkAt0 L₀
  have hidT₀ : (T₀ : E4 →ₗ[ℝ] E4).comp (T₀.symm : E4 →ₗ[ℝ] E4) = LinearMap.id := by ext x; simp
  have hdetT₀_ne : LinearMap.det (T₀ : E4 →ₗ[ℝ] E4) ≠ 0 := left_ne_zero_of_mul_eq_one
    (b := LinearMap.det (T₀.symm : E4 →ₗ[ℝ] E4))
    (by rw [← LinearMap.det_comp, hidT₀, LinearMap.det_id])
  let R : ℝ := ((MeasureTheory.volume (ZSpan.fundamentalDomain b4) * 2 ^ Module.finrank ℝ E4).toReal *
    |LinearMap.det (T₀ : E4 →ₗ[ℝ] E4)| + 1) + 1
  have hRpos : 0 < R := by positivity
  let n : ℕ := Fintype.card (InfinitePlace F)
  let Kτ (τ : InfinitePlace F) : ℝ := 1 + |realEmb τ D.a| * (realEmb τ (d : F)) ^ 2 +
    |realEmb τ D.b| * (realEmb τ (d : F)) ^ 2 + |realEmb τ D.a * realEmb τ D.b| * (realEmb τ (d : F)) ^ 4
  have hKτ_pos (τ : InfinitePlace F) : 0 < Kτ τ := by dsimp [Kτ]; positivity
  let M_other : ℝ := ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Kτ τ.1 * R ^ 2
  have hM_other_pos : 0 < M_other := Finset.prod_pos fun τ _ ↦ mul_pos (hKτ_pos τ.1) (sq_pos_of_pos hRpos)
  let C₂ : ℝ := (2 * R ^ 2) * M_other
  have hC₂_pos : 0 < C₂ := mul_pos (by positivity) hM_other_pos
  obtain ⟨C_comp, hC_cpt, hC_mem⟩ := exists_compact_quatBox_subset D d da' db' hd hda' hdb' C₂ hC₂_pos
  let ε₀ : ℝ := M_other⁻¹; have hε₀_pos : 0 < ε₀ := inv_pos.mpr hM_other_pos
  let B_im : ℝ := ε₀ / (2 * R ^ 2); let C_im : ℝ := (2 * R ^ 2) / (ε₀ / (2 * R)) ^ 2
  let A_re : ℝ := (2 * R) / (ε₀ / (2 * R)); have hB_pos : 0 < B_im := div_pos hε₀_pos (by positivity)
  let C₀ : Set UpperHalfPlane := {w : UpperHalfPlane | |w.re| ≤ A_re ∧ B_im ≤ w.im ∧ w.im ≤ C_im}
  have hC₀_cpt : IsCompact C₀ := by
    rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff]
    have himg : ((↑) : UpperHalfPlane → ℂ) '' C₀ = {w : ℂ | |w.re| ≤ A_re ∧ B_im ≤ w.im ∧ w.im ≤ C_im} := by
      ext w; refine ⟨?_, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨w, hB_pos.trans_le h2⟩, ⟨h1, h2, h3⟩, rfl⟩⟩
      rintro ⟨z, hz, rfl⟩; exact hz
    rw [himg]
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le Complex.continuous_im continuous_const))) ?_
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨|A_re| + |B_im| + |C_im|, fun w ⟨h1, h2, h3⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ ≤ |A_re| + |C_im| := add_le_add (h1.trans (le_abs_self _)) ((abs_of_pos (hB_pos.trans_le h2)).symm ▸ h3.trans (le_abs_self _))
      _ ≤ |A_re| + |B_im| + |C_im| := by linarith [abs_nonneg B_im]
  have hstep : ∀ z : UpperHalfPlane, ∃ γ : D.Carrierˣ, D.diagEmb γ ∈ C_comp ∧ (D.toGL2Real τ₀ hsplit γ) • z ∈ C₀ := fun z ↦ by
    let Mz : Matrix (Fin 2) (Fin 2) ℝ := (z.toSL2R : Matrix (Fin 2) (Fin 2) ℝ)
    let rightMul_z : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
      { toFun v := matToVec (matToVec.symm v * Mz)
        invFun v := matToVec (matToVec.symm v * ((z.toSL2R⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))
        left_inv v := by
          have h1 : Mz * ((z.toSL2R⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
            have h := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ))
              (mul_inv_cancel z.toSL2R)
            simpa only [Mz, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using h
          dsimp only; rw [matToVec.symm_apply_apply, Matrix.mul_assoc, h1, Matrix.mul_one, matToVec.apply_symm_apply]
        right_inv v := by
          have h1 : ((z.toSL2R⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * Mz = 1 := by
            have h := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ))
              (inv_mul_cancel z.toSL2R)
            simpa only [Mz, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using h
          dsimp only; rw [matToVec.symm_apply_apply, Matrix.mul_assoc, h1, Matrix.mul_one, matToVec.apply_symm_apply]
        map_add' u v := by simp [Matrix.add_mul], map_smul' c v := by simp }
    let R_z : E4 ≃ₗ[ℝ] E4 := mkAt0 rightMul_z; let T_z : E4 ≃ₗ[ℝ] E4 := T₀.trans R_z
    have hdetRz : LinearMap.det (R_z : E4 →ₗ[ℝ] E4) = 1 := by
      have hrm : LinearMap.det (rightMul_z : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) = 1 := by
        let b := Pi.basisFun ℝ (Fin 4); rw [← LinearMap.det_toMatrix b]
        have hlt : (LinearMap.toMatrix b b (rightMul_z : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))).IsLowerTriangular := by
          intro i j hij; fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
          all_goals simp [b, rightMul_z, matToVec, Mz]
        rw [Matrix.det_of_isLowerTriangular _ hlt]
        have hsq : √z.im * (√z.im)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr z.im_pos)
        simp [Fin.prod_univ_four, b, rightMul_z, matToVec, Mz, hsq]
      let splitE4 : E4 ≃ₗ[ℝ] ((Fin 4 → ℝ) × (Fin 4 × {τ : InfinitePlace F // τ ≠ τ₀} → ℝ)) :=
        { toFun u := (fun i ↦ u i τ₀, fun p ↦ u p.1 p.2.1)
          invFun p i τ := if h : τ = τ₀ then p.1 i else p.2 (i, ⟨τ, h⟩)
          left_inv u := by ext i τ; by_cases h : τ = τ₀ <;> simp [h]
          right_inv p := Prod.ext (by ext i; simp) (by ext ⟨i, τ⟩; simp [τ.2])
          map_add' _ _ := rfl, map_smul' _ _ := rfl }
      let bP := (Pi.basisFun ℝ (Fin 4)).prod (Pi.basisFun ℝ (Fin 4 × {τ : InfinitePlace F // τ ≠ τ₀}))
      have hconj : (R_z : E4 →ₗ[ℝ] E4) = splitE4.symm.toLinearMap.comp
          ((LinearMap.prodMap (rightMul_z : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) LinearMap.id).comp splitE4.toLinearMap) := by
        apply LinearMap.ext; intro u; funext i τ
        by_cases h : τ = τ₀ <;> simp [R_z, mkAt0, splitE4, h]
      have hblk : LinearMap.toMatrix bP bP (LinearMap.prodMap (rightMul_z : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) LinearMap.id) =
          Matrix.fromBlocks (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4)) rightMul_z) 0 0 1 := by
        ext i j; rcases i with i | i <;> rcases j with j | j <;>
          simp [LinearMap.toMatrix_apply, bP, Pi.single_apply, Matrix.one_apply]
      have hconjd := LinearMap.det_conj ((rightMul_z : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)).prodMap LinearMap.id) splitE4.symm
      rw [LinearEquiv.symm_symm] at hconjd
      rw [hconj, hconjd, ← LinearMap.det_toMatrix bP, hblk, Matrix.det_fromBlocks_zero₁₂,
        LinearMap.det_toMatrix, hrm, Matrix.det_one, mul_one]
    have hdetTz : |LinearMap.det (T_z.symm : E4 →ₗ[ℝ] E4)| = |LinearMap.det (T₀ : E4 →ₗ[ℝ] E4)|⁻¹ := by
      rw [LinearEquiv.det_coe_symm, show (T_z : E4 →ₗ[ℝ] E4) = (R_z : E4 →ₗ[ℝ] E4).comp (T₀ : E4 →ₗ[ℝ] E4) from rfl,
        LinearMap.det_comp, hdetRz, one_mul, abs_inv]
    let box : Set E4 := Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Ioo (-R) R
    have hsymm : ∀ u ∈ T_z ⁻¹' box, -u ∈ T_z ⁻¹' box := fun u hu i _ τ _ ↦ by
      have hmem : T_z u i τ ∈ Set.Ioo (-R) R := hu i (Set.mem_univ i) τ (Set.mem_univ τ)
      change (T_z (-u)) i τ ∈ Set.Ioo (-R) R
      rw [map_neg, Pi.neg_apply, Pi.neg_apply]
      exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    have hconv : Convex ℝ (T_z ⁻¹' box) :=
      (convex_pi fun _ _ ↦ convex_pi fun _ _ ↦ convex_Ioo (-R) R).linear_preimage (T_z : E4 →ₗ[ℝ] E4)
    have hvol : MeasureTheory.volume (ZSpan.fundamentalDomain b4) * 2 ^ Module.finrank ℝ E4 <
        MeasureTheory.volume (T_z ⁻¹' box) := by
      have hdim : Module.finrank ℝ E4 = 4 * n := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Module.finrank_self, smul_eq_mul, mul_one]
      have hvol_box : MeasureTheory.volume box = ENNReal.ofReal ((2 * R) ^ (4 * n)) := by
        rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
        simp_rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi, Real.volume_Ioo, sub_neg_eq_add,
          ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm _ 4]
      rw [MeasureTheory.Measure.addHaar_preimage_linearEquiv, hdetTz, hvol_box,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _))]
      have hfin2 := ENNReal.mul_lt_top hfin_vol (ENNReal.pow_lt_top (by simp) : (2 : ENNReal) ^ Module.finrank ℝ E4 < ⊤)
      rw [← ENNReal.ofReal_toReal hfin2.ne, ENNReal.ofReal_lt_ofReal_iff (mul_pos (inv_pos.mpr (abs_pos.mpr hdetT₀_ne)) (by positivity))]
      have h1 : (MeasureTheory.volume (ZSpan.fundamentalDomain b4) * 2 ^ Module.finrank ℝ E4).toReal *
          |LinearMap.det (T₀ : E4 →ₗ[ℝ] E4)| < 2 * R := by dsimp [R]; linarith
      have h1R : 1 ≤ 2 * R := by
        have hnn : 0 ≤ (MeasureTheory.volume (ZSpan.fundamentalDomain b4) * 2 ^ Module.finrank ℝ E4).toReal *
            |LinearMap.det (T₀ : E4 →ₗ[ℝ] E4)| := by positivity
        dsimp [R]; linarith
      have h2 : 2 * R ≤ (2 * R) ^ (4 * n) := le_self_pow₀ h1R (Nat.mul_pos (by norm_num) Fintype.card_pos).ne'
      exact (lt_inv_mul_iff₀ (abs_pos.mpr hdetT₀_ne)).mpr (by rw [mul_comm]; exact h1.trans_le h2)
    have hmink : ∃ p : (Submodule.span ℤ (Set.range b4)).toAddSubgroup, p ≠ 0 ∧ (p : E4) ∈ T_z ⁻¹' box := by
      let s : Set E4 := (2⁻¹ : ℝ) • (T_z ⁻¹' box)
      have h_vol : MeasureTheory.volume (ZSpan.fundamentalDomain b4) < MeasureTheory.volume s := by
        rw [MeasureTheory.Measure.addHaar_smul_of_nonneg MeasureTheory.volume (by positivity : (0 : ℝ) ≤ 2⁻¹) (T_z ⁻¹' box),
          ← ENNReal.mul_lt_mul_iff_left (pow_ne_zero (Module.finrank ℝ E4) two_ne_zero)
            (by finiteness),
          mul_right_comm, ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2⁻¹), ENNReal.ofReal_inv_of_pos zero_lt_two]
        simpa [← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] using hvol
      have hp : ∃ x y : (Submodule.span ℤ (Set.range b4)).toAddSubgroup,
          x ≠ y ∧ ¬Disjoint (x +ᵥ s) (y +ᵥ s) := by
        by_contra! hdisj
        have hs_eq : s = (fun y : E4 ↦ (2 : ℝ) • y) ⁻¹' (T_z ⁻¹' box) := by
          ext y; simp [s, Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (2⁻¹ : ℝ) ≠ 0)]
        have hs_meas : MeasurableSet s := hs_eq ▸
          ((MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).preimage
            ((T_z : E4 →ₗ[ℝ] E4).continuous_of_finiteDimensional.measurable.comp
              (continuous_const_smul (2 : ℝ)).measurable))
        have hs_null : MeasureTheory.NullMeasurableSet s MeasureTheory.volume := hs_meas.nullMeasurableSet
        have htsum : MeasureTheory.volume s =
            ∑' x : (Submodule.span ℤ (Set.range b4)).toAddSubgroup,
              MeasureTheory.volume ((x +ᵥ s) ∩ ZSpan.fundamentalDomain b4) :=
          hfund.measure_eq_tsum s
        have h_le : ∑' x : (Submodule.span ℤ (Set.range b4)).toAddSubgroup,
              MeasureTheory.volume ((x +ᵥ s) ∩ ZSpan.fundamentalDomain b4) ≤
            MeasureTheory.volume (ZSpan.fundamentalDomain b4) := by
          rw [← MeasureTheory.measure_iUnion₀
            (Pairwise.mono hdisj fun i j hij ↦ (hij.mono inf_le_left inf_le_left).aedisjoint)
            fun x ↦ (hs_null.vadd x).inter hfund.nullMeasurableSet]
          exact MeasureTheory.measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)
        exact absurd (lt_of_le_of_lt (htsum.symm ▸ h_le) h_vol) (lt_irrefl _)
      obtain ⟨x, y, hxy, hnd⟩ := hp
      obtain ⟨_, ⟨v, hv, rfl⟩, w, hw, hvw⟩ := Set.not_disjoint_iff.mp hnd
      refine ⟨x - y, sub_ne_zero.mpr hxy, ?_⟩
      rw [Set.mem_inv_smul_set_iff₀ (two_ne_zero' ℝ)] at hv hw
      simp_rw [AddSubgroup.vadd_def, vadd_eq_add, add_comm _ w, ← sub_eq_sub_iff_add_eq_add,
        ← AddSubgroup.coe_sub] at hvw
      rw [← hvw, ← inv_smul_smul₀ (two_ne_zero' ℝ) (_ - _), smul_sub, sub_eq_add_neg, smul_add]
      exact hconv hw (hsymm _ hv) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨⟨x, hxL⟩, hx0, hxb⟩ := hmink
    obtain ⟨v, hv⟩ := quatSpan_int_coord x hxL
    have hv0 : (fun i ↦ (v i : F)) ≠ 0 := fun h ↦ by
      have hx_zero : x = 0 := funext fun i ↦ by rw [← hv i]; ext τ; have hi := congrFun h i; simp [hi]
      exact hx0 (Subtype.ext hx_zero)
    let γ_val : D.Carrier := ⟨(v 0 : F), (d : F) * v 1, (d : F) * v 2, (d : F) ^ 2 * v 3⟩
    have hγ0 : γ_val ≠ 0 := fun h ↦ hv0 (funext fun i ↦ by
      have hre := congrArg QuaternionAlgebra.re h; have hi := congrArg QuaternionAlgebra.imI h
      have hj := congrArg QuaternionAlgebra.imJ h; have hk := congrArg QuaternionAlgebra.imK h
      fin_cases i <;> simp_all [γ_val, (by exact_mod_cast hd : (d : F) ≠ 0)])
    let γ := unitOfRamInfPlace D τ₁ hram hγ0
    have hnrd0 : D.nrd γ.val ≠ 0 := fun h ↦ by
      have := nrd_pos_of_ramInfPlace D τ₁ hram hγ0; change D.nrd γ_val = 0 at h; rw [h, map_zero] at this; exact lt_irrefl 0 this
    let A_gl : GL (Fin 2) ℝ := D.toGL2Real τ₀ hsplit γ * (z.toSL2R : GL (Fin 2) ℝ)
    have hA_eq : A_gl.val = φ₀ (quatMap (realEmb τ₀) γ.val) * Mz := rfl
    have hA_bd (i j : Fin 2) : |A_gl.val i j| < R := by
      have hT0 (k : Fin 4) : |T_z x k τ₀| < R := abs_lt.mpr (hxb k trivial τ₀ trivial)
      have hTx : matToVec.symm (fun k ↦ T_z x k τ₀) = A_gl.val := by
        have h1 : (fun k ↦ T_z x k τ₀) = rightMul_z (L₀ (fun k ↦ x k τ₀)) := by
          ext k; simp [T_z, T₀, R_z, mkAt0]
        have hL : L₀ (fun k ↦ x k τ₀) = matToVec (φ₀ (quatMap (realEmb τ₀) γ.val)) := by
          dsimp [L₀, scaleAt0, γ, unitOfRamInfPlace, γ_val]; congr 2; ext <;> simp [← hv, quatMap]
        rw [h1, hL, hA_eq]; dsimp [rightMul_z]
        rw [matToVec.symm_apply_apply, matToVec.symm_apply_apply]
      rw [← hTx]; fin_cases i <;> fin_cases j <;> simpa [matToVec] using hT0 _
    have hdet_eq : A_gl.det.val = realEmb τ₀ (D.nrd γ.val) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, hA_eq, Matrix.det_mul, (z.toSL2R).prop, mul_one,
        algEquiv_det_eq_quatNrd']
      simp [quatNrd, quatMap]
    have hdet_ub : |realEmb τ₀ (D.nrd γ.val)| ≤ 2 * R ^ 2 := by
      rw [← hdet_eq, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      have h1 := abs_sub (A_gl.val 0 0 * A_gl.val 1 1) (A_gl.val 0 1 * A_gl.val 1 0)
      rw [abs_mul, abs_mul] at h1
      nlinarith [(hA_bd 0 0).le, (hA_bd 1 1).le, (hA_bd 0 1).le, (hA_bd 1 0).le,
        abs_nonneg (A_gl.val 0 0), abs_nonneg (A_gl.val 1 1), abs_nonneg (A_gl.val 0 1), abs_nonneg (A_gl.val 1 0)]
    have hτ_bd (τ : InfinitePlace F) (hτ : τ ≠ τ₀) : |realEmb τ (D.nrd γ.val)| ≤ Kτ τ * R ^ 2 := by
      refine abs_realEmb_nrd_le D d τ hRpos (v := fun i ↦ (v i : F)) fun i ↦ ?_
      have h1 : T_z x i τ = x i τ := by simp [T_z, T₀, R_z, mkAt0, hτ]
      have hv' : realEmb τ (v i : F) = x i τ := congrFun (hv i) τ
      rw [hv', ← h1]; exact (abs_lt.mpr (hxb i trivial τ trivial)).le
    have h_M₀ : (D.diagEmb γ : D.AdelicRing) ∈ quatBoxSet D d hd := by
      refine ⟨fun i ↦ algebraMap F (New.𝔸f F) (v i : F), fun i ↦ ?_, by
        ext <;> simp [quatScaleEquiv, γ, unitOfRamInfPlace, γ_val, QuatAlg.diagEmb, quatMap]⟩
      change algebraMap F (New.𝔸f F) (v i : F) ∈ New.Ô F; exact New.coe_mem_Ô (v i)
    have hnrd_int : IsIntegral ℤ (D.nrd γ.val) := New.algebraMap_mem_Ô.mp (by
      simpa [QuatAlg.diagEmb, quatMap, QuatAlg.nrd, quatNrd] using nrd_mem_Ô_of_mem_quatBoxSet D d da' db' hd hda' hdb' h_M₀)
    let nrdO : 𝓞 F := ⟨D.nrd γ.val, hnrd_int⟩
    have hnorm_ge1 : 1 ≤ |(Algebra.norm ℚ (D.nrd γ.val) : ℝ)| := by
      have hne0 : Algebra.norm ℤ nrdO ≠ 0 := fun h0 ↦ hnrd0 (by
        have h1 : Algebra.norm ℚ (nrdO : F) = 0 := by rw [← Algebra.coe_norm_int (K := F) nrdO, h0]; simp
        exact Algebra.norm_eq_zero_iff.mp h1)
      have h1 : (1 : ℤ) ≤ |Algebra.norm ℤ nrdO| := Int.one_le_abs hne0
      have h2 : ((Algebra.norm ℤ nrdO : ℤ) : ℝ) = (Algebra.norm ℚ (D.nrd γ.val) : ℝ) := by
        exact_mod_cast Algebra.coe_norm_int (K := F) nrdO
      rw [← h2]; exact_mod_cast h1
    have hprod_split : |(Algebra.norm ℚ (D.nrd γ.val) : ℝ)| =
        |realEmb τ₀ (D.nrd γ.val)| * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, |realEmb τ.1 (D.nrd γ.val)| := by
      rw [← prod_realEmb_eq_norm', Finset.abs_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)]
      congr 1; exact Finset.prod_subtype (Finset.univ.erase τ₀) (p := fun τ ↦ τ ≠ τ₀)
        (fun τ ↦ by simp) fun τ ↦ |realEmb τ (D.nrd γ.val)|
    have hprod_other_le : ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, |realEmb τ.1 (D.nrd γ.val)| ≤ M_other :=
      Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun τ _ ↦ hτ_bd τ.1 τ.2
    have hnorm_le : |(Algebra.norm ℚ (D.nrd γ.val) : ℝ)| ≤ C₂ := by
      rw [hprod_split]; exact mul_le_mul hdet_ub hprod_other_le (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
    have hfin_lb : C₂⁻¹ ≤ finIdeleNorm (D.adelicNrd (D.diagEmb γ)) := by
      have hnrd_eq : D.adelicNrd (D.diagEmb γ) = New.principalIdele (Units.mk0 (D.nrd γ.val) hnrd0) :=
        Units.ext (by change quatNrd (quatMap (algebraMap F (New.𝔸f F)) γ.val) = _; simp [QuatAlg.nrd, quatNrd, quatMap])
      have hnorm_pos : 0 < |(Algebra.norm ℚ (D.nrd γ.val) : ℝ)| := by linarith
      rw [hnrd_eq, show finIdeleNorm (New.principalIdele (Units.mk0 (D.nrd γ.val) hnrd0)) =
          |(Algebra.norm ℚ (D.nrd γ.val) : ℝ)|⁻¹ from eq_inv_of_mul_eq_one_left (finIdeleNorm_principal_mul_norm _)]
      exact inv_anti₀ hnorm_pos hnorm_le
    have hdet_lb : ε₀ ≤ |A_gl.det.val| := by
      rw [hdet_eq, show |realEmb τ₀ (D.nrd γ.val)| = |(Algebra.norm ℚ (D.nrd γ.val) : ℝ)| /
          ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, |realEmb τ.1 (D.nrd γ.val)| by
        rw [hprod_split, mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.mpr fun τ _ ↦ abs_ne_zero.mpr
          ((map_ne_zero _).mpr hnrd0))]]
      exact le_div_iff₀ (Finset.prod_pos fun τ _ ↦ abs_pos.mpr ((map_ne_zero _).mpr hnrd0)) |>.mpr
        ((mul_le_mul_of_nonneg_left hprod_other_le hε₀_pos.le).trans
          (by rw [show ε₀ * M_other = 1 from inv_mul_cancel₀ hM_other_pos.ne']; exact hnorm_ge1))
    have hden_eq : Complex.normSq (UpperHalfPlane.denom A_gl I) = A_gl.val 1 1 ^ 2 + A_gl.val 1 0 ^ 2 := by
      simp [UpperHalfPlane.denom, Complex.normSq_apply]; ring
    have hden_ub : Complex.normSq (UpperHalfPlane.denom A_gl I) ≤ 2 * R ^ 2 := by
      rw [hden_eq]
      have h11 : A_gl.val 1 1 ^ 2 ≤ R ^ 2 :=
        sq_le_sq' (by linarith [(abs_lt.mp (hA_bd 1 1)).1]) (by linarith [(abs_lt.mp (hA_bd 1 1)).2])
      have h10 : A_gl.val 1 0 ^ 2 ≤ R ^ 2 :=
        sq_le_sq' (by linarith [(abs_lt.mp (hA_bd 1 0)).1]) (by linarith [(abs_lt.mp (hA_bd 1 0)).2])
      linarith
    have hden_lb : (ε₀ / (2 * R)) ^ 2 ≤ Complex.normSq (UpperHalfPlane.denom A_gl I) := by
      have hdet_le : ε₀ ≤ R * (|A_gl.val 1 1| + |A_gl.val 1 0|) := hdet_lb.trans (by
        rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
        have h1 := abs_sub (A_gl.val 0 0 * A_gl.val 1 1) (A_gl.val 0 1 * A_gl.val 1 0)
        rw [abs_mul, abs_mul] at h1
        nlinarith [(hA_bd 0 0).le, (hA_bd 0 1).le, abs_nonneg (A_gl.val 1 1), abs_nonneg (A_gl.val 1 0)])
      let m1 := max |A_gl.val 1 1| |A_gl.val 1 0|
      have hle_max : ε₀ / (2 * R) ≤ m1 :=
        (div_le_iff₀ (by positivity)).mpr (hdet_le.trans
          ((mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) (le_max_right _ _)) hRpos.le).trans_eq (by ring)))
      rw [hden_eq]
      rcases le_max_iff.mp hle_max with h | h
      · have h1 : (ε₀ / (2 * R)) ^ 2 ≤ A_gl.val 1 1 ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos (div_pos hε₀_pos (by positivity))]; exact h)
        linarith [sq_nonneg (A_gl.val 1 0)]
      · have h1 : (ε₀ / (2 * R)) ^ 2 ≤ A_gl.val 1 0 ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos (div_pos hε₀_pos (by positivity))]; exact h)
        linarith [sq_nonneg (A_gl.val 1 1)]
    have hden_pos : 0 < Complex.normSq (UpperHalfPlane.denom A_gl I) := lt_of_lt_of_le (sq_pos_of_pos (div_pos hε₀_pos (by positivity))) hden_lb
    refine ⟨γ, hC_mem _ h_M₀ hfin_lb, ?_⟩
    rw [show (D.toGL2Real τ₀ hsplit γ) • z = A_gl • I by
      rw [show z = (z.toSL2R : GL (Fin 2) ℝ) • I from (UpperHalfPlane.toSL2R_smul_I z).symm, ← mul_smul]]
    refine ⟨?_, ?_, ?_⟩
    · have hnorm_im : |(A_gl • I).re| ≤ ‖((A_gl • I : UpperHalfPlane) : ℂ)‖ := (Complex.abs_re_le_norm _).trans_eq rfl
      have hnum : ‖UpperHalfPlane.num A_gl I‖ ≤ 2 * R := by
        calc ‖(A_gl.val 0 0 : ℂ) * I + A_gl.val 0 1‖ ≤ ‖(A_gl.val 0 0 : ℂ) * I‖ + ‖(A_gl.val 0 1 : ℂ)‖ := norm_add_le _ _
          _ = |A_gl.val 0 0| + |A_gl.val 0 1| := by simp
          _ ≤ 2 * R := by linarith [hA_bd 0 0, hA_bd 0 1]
      have hden_n : ε₀ / (2 * R) ≤ ‖UpperHalfPlane.denom A_gl I‖ := by
        rw [← Real.sqrt_sq (div_pos hε₀_pos (by positivity)).le, Complex.norm_def]; exact Real.sqrt_le_sqrt hden_lb
      have hσ_norm (x : ℂ) : ‖UpperHalfPlane.σ A_gl x‖ = ‖x‖ := by
        dsimp [UpperHalfPlane.σ]; split_ifs <;> simp
      have hcoe_n : ‖((A_gl • I : UpperHalfPlane) : ℂ)‖ = ‖UpperHalfPlane.num A_gl I‖ / ‖UpperHalfPlane.denom A_gl I‖ := by
        rw [UpperHalfPlane.coe_smul, hσ_norm, norm_div]
      exact hnorm_im.trans (hcoe_n ▸ div_le_div₀ (by positivity) hnum (div_pos hε₀_pos (by positivity)) hden_n)
    · rw [UpperHalfPlane.im_smul_eq_div_normSq, UpperHalfPlane.I_im, mul_one]
      exact div_le_div₀ (by positivity) hdet_lb hden_pos hden_ub
    · rw [UpperHalfPlane.im_smul_eq_div_normSq, UpperHalfPlane.I_im, mul_one]
      exact div_le_div₀ (by positivity) (hdet_eq ▸ hdet_ub) (sq_pos_of_pos (div_pos hε₀_pos (by positivity))) hden_lb
  let K_g : Subgroup D.QuatAdelic := K.map (MulAut.conj g).toMonoidHom
  have hK_g_open : IsOpen (K_g : Set D.QuatAdelic) := by
    have hinv_cont : Continuous (fun x : D.QuatAdelic ↦ g⁻¹ * x * g) := by fun_prop
    have : (K_g : Set D.QuatAdelic) = (fun x ↦ g⁻¹ * x * g) ⁻¹' (K : Set D.QuatAdelic) := by
      ext x; simp only [SetLike.mem_coe, Set.mem_preimage]
      constructor
      · rintro ⟨k, hk, rfl⟩; simpa [mul_assoc] using hk
      · intro hx; exact ⟨g⁻¹ * x * g, hx, by simp [MulAut.conj_apply, mul_assoc]⟩
    rw [this]; exact hopen.preimage hinv_cont
  obtain ⟨R_fin, hR_cov⟩ := hC_cpt.elim_finite_subcover (fun r : C_comp ↦ (r.1 * ·) '' (K_g : Set D.QuatAdelic))
    (fun r ↦ isOpenMap_mul_left r.1 _ hK_g_open) fun r hr ↦ Set.mem_iUnion.mpr ⟨⟨r, hr⟩, 1, K_g.one_mem, mul_one r⟩
  let P (p : C_comp × Bool) : Prop := ∃ δ : D.Carrierˣ, D.diagEmb δ ∈ C_comp ∧
    D.diagEmb δ ∈ (p.1.1 * ·) '' (K_g : Set D.QuatAdelic) ∧ decide (0 < realEmb τ₀ (D.nrd δ.val)) = p.2
  let idx := { p : R_fin × Bool // P ⟨p.1.1, p.2⟩ }
  have : Finite idx := Subtype.finite
  refine ⟨⋃ p : idx, ((D.toGL2Real τ₀ hsplit (Classical.choose p.2))⁻¹ • ·) '' C₀,
    isCompact_iUnion fun p ↦ hC₀_cpt.image (continuous_const_smul _), fun z ↦ ?_⟩
  obtain ⟨γ, hγ_C, hz_C₀⟩ := hstep z
  obtain ⟨r, hr, k, hk, hrk⟩ := Set.mem_iUnion₂.mp (hR_cov hγ_C)
  let p : idx := ⟨(⟨r, hr⟩, decide (0 < realEmb τ₀ (D.nrd γ.val))), γ, hγ_C, ⟨k, hk, hrk⟩, rfl⟩
  let δ := Classical.choose p.2
  obtain ⟨_, ⟨k₀, hk₀, hrk₀⟩, hsign⟩ := Classical.choose_spec p.2
  have hpos : 0 < realEmb τ₀ (D.nrd (δ⁻¹ * γ).val) := by
    have hnδ : realEmb τ₀ (D.nrd δ.val) ≠ 0 := (map_ne_zero _).mpr fun h0 ↦ by
      have := congrArg D.nrd (Units.mul_inv δ); rw [map_mul, h0, zero_mul, map_one] at this; exact zero_ne_one this
    have hnγ : realEmb τ₀ (D.nrd γ.val) ≠ 0 := (map_ne_zero _).mpr fun h0 ↦ by
      have := congrArg D.nrd (Units.mul_inv γ); rw [map_mul, h0, zero_mul, map_one] at this; exact zero_ne_one this
    have hinv : D.nrd δ⁻¹.val = (D.nrd δ.val)⁻¹ := eq_inv_of_mul_eq_one_right
      (show D.nrd δ.val * D.nrd δ⁻¹.val = 1 from by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one])
    have hiff : 0 < realEmb τ₀ (D.nrd δ.val) ↔ 0 < realEmb τ₀ (D.nrd γ.val) :=
      decide_eq_decide.mp hsign
    rw [Units.val_mul, map_mul, hinv, map_mul, map_inv₀]
    rcases lt_or_gt_of_ne hnδ with h1 | h1 <;> rcases lt_or_gt_of_ne hnγ with h2 | h2
    · exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr h1) h2
    · exact absurd (hiff.mpr h2) h1.not_gt
    · exact absurd (hiff.mp h1) h2.not_gt
    · exact mul_pos (inv_pos.mpr h1) h2
  have hmem_Kg : D.diagEmb (δ⁻¹ * γ) ∈ K_g := by
    dsimp only [p] at hrk₀
    rw [map_mul, map_inv, ← hrk₀, ← hrk]
    simpa [mul_assoc] using K_g.mul_mem (K_g.inv_mem hk₀) hk
  refine ⟨⟨δ⁻¹ * γ, hpos⟩, hmem_Kg, Set.mem_iUnion.mpr ⟨p, (D.toGL2Real τ₀ hsplit γ) • z, hz_C₀, by
    simp [δ, map_mul, map_inv, mul_smul]⟩⟩


end Lib.HilbertGalois
