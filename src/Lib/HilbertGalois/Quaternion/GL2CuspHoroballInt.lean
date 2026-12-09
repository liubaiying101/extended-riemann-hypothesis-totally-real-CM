module

public import Lib.HilbertGalois.Quaternion.GL2Cusps
public import Lib.HilbertGalois.Quaternion.GL2OrbitUnfold
public import Lib.HilbertGalois.Quaternion.GL2TruncCover
import Lib.HilbertGalois.Quaternion.GL2CuspAnalytic
import Lib.HilbertGalois.Quaternion.GL2CuspShimizuDiag
import Lib.HilbertGalois.Quaternion.GL2CuspShimizuSum2
import Lib.HilbertGalois.Quaternion.GL2CuspStabOrbits
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar
import TauCeti.Data.Matrix.Countable

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Shimizu (1963) Lemma 5**: for `k ≥ 3`, `σ ∈ GL₂⁺(F)`, and `T > N(periodIdeal P c)`, the
off-diagonal (`(σ γ σ⁻¹) 1 0 ≠ 0`) diagonal Bergman norm sum is integrable over the cusp horoball
`cuspHoroball P c (cuspOfBottomRow σ) T` modulo the cusp stabilizer. -/
theorem lintegral_cuspHoroball_offDiag_lt_top (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c : NarrowClassGroup F) {σ : GL (Fin 2) F} (hσ : σ ∈ GL2Plus F) {T : ℝ}
    (hT : (FractionalIdeal.absNorm (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) : ℝ) < T) :
    ∫⁻ z in cuspHoroball P c (cuspOfBottomRow σ) T,
      (∑' y : {y : GL2PlusQuot 𝔫 // (σ * y.out.1 * σ⁻¹).1 1 0 ≠ 0},
        ‖bergmanDiag P k φ c y.1.out.1 z‖ₑ)
      ∂(quotMeasureSubgroup P 𝔫 c (MulAction.stabilizer (projGamma P 𝔫 c) (cuspOfBottomRow σ))) < ⊤ := by
  let _ := ‹NumberField.IsTotallyReal F›
  have hT_pos : 0 < T := lt_of_le_of_lt (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)) hT
  have hCountF : Countable F := Function.Injective.countable (Module.Free.chooseBasis ℚ F).equivFun.injective
  have : Countable (GL (Fin 2) F) := Function.Injective.countable Units.val_injective
  have : Countable (GL2PlusQuot 𝔫) := Function.Surjective.countable QuotientGroup.mk_surjective
  have : Countable (𝓞 F) := Function.Injective.countable Subtype.coe_injective
  let S := MulAction.stabilizer (projGamma P 𝔫 c) (cuspOfBottomRow σ)
  obtain ⟨N₁, N₂, hN₁, hN₂, hstab⟩ := exists_cusp_stab_subgroup P 𝔫 c hσ
  let S₀ := cuspStabSubgroup P 𝔫 c σ N₁ N₂
  have hS₀ : S₀ ≤ S := by
    rintro q ⟨u, x, g, hg, hγ, rfl⟩; obtain ⟨g', hg', -, hfix⟩ := hstab u x
    obtain rfl : g = g' := Units.ext (hg.trans hg'.symm); exact hfix
  let Y := {y : GL2PlusQuot 𝔫 // (σ * y.out.1 * σ⁻¹).1 1 0 ≠ 0}
  let _ : MulAction S₀ Y :=
    { smul := fun s y ↦ ⟨s.1 • y.1, pGamma_smul_offDiag P 𝔫 c (hS₀ s.2) y.2⟩
      one_smul := fun y ↦ Subtype.ext (one_smul (projGamma P 𝔫 c) y.1)
      mul_smul := fun s₁ s₂ y ↦ Subtype.ext (mul_smul s₁.1 s₂.1 y.1) }
  let H := cuspHoroball P c (cuspOfBottomRow σ) T
  have hH_meas : MeasurableSet H := measurableSet_cuspHoroball P c (cuspOfBottomRow σ) T
  have hH_smul (q : projGamma P 𝔫 c) (hq : q ∈ S) (z : HilbertHalfSpace F) : q • z ∈ H ↔ z ∈ H := by
    obtain ⟨δ, hδ⟩ := QuotientGroup.mk_surjective q
    have hδ_fix : (δ.1 : GL (Fin 2) F) • cuspOfBottomRow σ = cuspOfBottomRow σ := by
      have hq' : q • cuspOfBottomRow σ = cuspOfBottomRow σ := hq
      rw [← hδ] at hq'; exact hq'
    change T < siegelHeightCusp P c (q • z) (cuspOfBottomRow σ) ↔ T < siegelHeightCusp P c z (cuspOfBottomRow σ)
    rw [← hδ]; change T < siegelHeightCusp P c (δ.1 • z) (cuspOfBottomRow σ) ↔ _
    have h_eq : siegelHeightCusp P c (δ.1 • z) (cuspOfBottomRow σ) = siegelHeightCusp P c z (cuspOfBottomRow σ) := by
      conv_lhs => rhs; rw [← hδ_fix]
      exact siegelHeightCusp_smul P 𝔫 c δ.2 z (cuspOfBottomRow σ)
    rw [h_eq]
  let f : Y → HilbertHalfSpace F → ℝ≥0∞ := fun y z ↦ H.indicator (fun z ↦ ‖bergmanDiag P k φ c y.1.out.1 z‖ₑ) z
  have hf_meas (y : Y) : Measurable (f y) := (continuous_const.mul (continuous_bergmanDiagArch_cusp k y.1.out.1)).measurable.eNorm.indicator hH_meas
  have hf_inv (s : S₀) (y : Y) (z : HilbertHalfSpace F) : f (s • y) (s • z) = f y z := by
    change H.indicator (fun z ↦ ‖bergmanDiag P k φ c (s • y).1.out.1 z‖ₑ) (s.1 • z) =
      H.indicator (fun z ↦ ‖bergmanDiag P k φ c y.1.out.1 z‖ₑ) z
    by_cases hz : z ∈ H
    · rw [Set.indicator_of_mem ((hH_smul s.1 (hS₀ s.2) z).mpr hz), Set.indicator_of_mem hz]
      exact pGamma_smul_bergmanDiag_eNorm P k 𝔫 hφ c s.1 y.1 z
    · rw [Set.indicator_of_notMem (mt (hH_smul s.1 (hS₀ s.2) z).mp hz), Set.indicator_of_notMem hz]
  have hsum_inv (s : S) (z : HilbertHalfSpace F) : (∑' y : Y, f y (s • z)) = ∑' y : Y, f y z := by
    let eY : Y ≃ Y := ⟨fun y ↦ ⟨s.1 • y.1, pGamma_smul_offDiag P 𝔫 c s.2 y.2⟩,
      fun y ↦ ⟨s.1⁻¹ • y.1, pGamma_smul_offDiag P 𝔫 c (S.inv_mem s.2) y.2⟩,
      fun y ↦ Subtype.ext (inv_smul_smul s.1 y.1), fun y ↦ Subtype.ext (smul_inv_smul s.1 y.1)⟩
    rw [← eY.tsum_eq]; refine tsum_congr fun y ↦ ?_; dsimp [f, eY]
    change H.indicator _ (s.1 • z) = _
    by_cases hz : z ∈ H
    · rw [Set.indicator_of_mem ((hH_smul s.1 s.2 z).mpr hz), Set.indicator_of_mem hz]
      exact pGamma_smul_bergmanDiag_eNorm P k 𝔫 hφ c s.1 y.1 z
    · rw [Set.indicator_of_notMem (mt (hH_smul s.1 s.2 z).mp hz), Set.indicator_of_notMem hz]
  have hunfold := lintegral_quotMeasureSubgroup_tsum_le P 𝔫 c hS₀ hf_meas hf_inv hsum_inv
  rw [show ∫⁻ z in H, (∑' y : Y, ‖bergmanDiag P k φ c y.1.out.1 z‖ₑ) ∂(quotMeasureSubgroup P 𝔫 c S) =
      ∫⁻ z, (∑' y : Y, f y z) ∂(quotMeasureSubgroup P 𝔫 c S) by
    rw [← lintegral_indicator hH_meas]; refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ H <;> simp [f, hz]]
  refine lt_of_le_of_lt hunfold ?_
  obtain ⟨F_D, N₀, c_bal, hN₀, hc_bal, hfin, hbal⟩ := exists_finite_det_denom P 𝔫 hφ c hσ hN₂
  let Sφ := hφ.2.2.toFinset; let Mφ : ℝ := 1 + ∑ q ∈ Sφ, ‖φ q.out‖
  have hMφ_pos : 0 < Mφ := by positivity
  have hMφ_le (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : ‖φ g‖ₑ ≤ ENNReal.ofReal Mφ := by
    let q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫 := QuotientGroup.mk g
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) g
    have hφ_eq : φ g = φ q.out := by dsimp only [q]; rw [hk₀, hφ.2.1 k₀.1 k₀.2]
    rw [hφ_eq, ← ofReal_norm]; apply ENNReal.ofReal_le_ofReal
    by_cases hq : q ∈ Sφ
    · calc ‖φ q.out‖ ≤ ∑ r ∈ Sφ, ‖φ r.out‖ := Finset.single_le_sum (fun r _ ↦ norm_nonneg (φ r.out)) hq
        _ ≤ Mφ := by dsimp [Mφ]; linarith
    · have : φ q.out = 0 := not_not.mp fun hne ↦ hq (hφ.2.2.mem_toFinset.mpr hne); simp [this, hMφ_pos.le]
  let O_nz := {o : MulAction.orbitRel.Quotient S₀ Y // φ ((componentRep P c)⁻¹ * diagEmb o.out.1.out.1 * componentRep P c) ≠ 0}
  have hO_le : (∑' o : MulAction.orbitRel.Quotient S₀ Y, ∫⁻ z, f o.out z ∂volume) ≤ ∑' o : O_nz, ∫⁻ z, f o.1.out z ∂volume := by
    have hsub := tsum_subtype {o : MulAction.orbitRel.Quotient S₀ Y | φ ((componentRep P c)⁻¹ * diagEmb o.out.1.out.1 * componentRep P c) ≠ 0}
      (fun o ↦ ∫⁻ z, f o.out z ∂volume)
    rw [show (∑' o : O_nz, ∫⁻ z, f o.1.out z ∂volume) =
        ∑' o : {o : MulAction.orbitRel.Quotient S₀ Y | φ ((componentRep P c)⁻¹ * diagEmb o.out.1.out.1 * componentRep P c) ≠ 0},
          (fun o ↦ ∫⁻ z, f o.out z ∂volume) o.1 from rfl, hsub]
    refine tsum_le_tsum fun o ↦ ?_
    by_cases ho : φ ((componentRep P c)⁻¹ * diagEmb o.out.1.out.1 * componentRep P c) ≠ 0
    · simp [ho, Set.indicator]
    · simp only [Set.indicator, Set.mem_ofPred_eq, ho, ↓reduceIte]
      have h0 : φ ((componentRep P c)⁻¹ * diagEmb o.out.1.out.1 * componentRep P c) = 0 := not_not.mp ho
      simp [f, bergmanDiag, h0]
  refine lt_of_le_of_lt hO_le ?_
  let Cσ : ℝ := (Algebra.norm ℚ (σ.det : F) : ℝ) /
    ((FractionalIdeal.absNorm (rowIdeal P c (σ.1 1 0) (σ.1 1 1)) : ℝ) ^ 2)
  obtain ⟨hCσ, hH_conj⟩ := cuspHoroball_conj_eq P c hσ T
  let F_D_int := {D : {D : F // NumberField.IsTotallyPositive D} // D ∈ F_D ∧ IsIntegral ℤ ((N₀ : F) ^ 2 * D.1)}
  let BalancedC := {x : F // x ≠ 0 ∧ IsIntegral ℤ ((N₀ : F) * x) ∧
    ∀ τ : InfinitePlace F, |realEmb τ x| ≤ c_bal * |(Algebra.norm ℚ x : ℝ)| ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))}
  let N₁' : 𝓞 F := (N₁ : 𝓞 F); have hN₁' : N₁' ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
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
  have hmatOf_det (idx : Idx) : (matOf idx).det = idx.1.1.1 := by
    simp only [matOf, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [idx.2.1.2.1]; ring
  have hD_ne0 (D : F_D_int) : D.1.1 ≠ 0 := fun h0 ↦ by
    have := NumberField.isTotallyPositive_iff.mp D.1.2 (Classical.arbitrary _) (NumberField.IsTotallyReal.isReal _)
    rw [h0, map_zero] at this; exact lt_irrefl 0 this
  let M₂Of (idx : Idx) : GL (Fin 2) F :=
    Matrix.GeneralLinearGroup.mk'' (matOf idx) (IsUnit.mk0 _ (by rw [hmatOf_det]; exact hD_ne0 idx.1))
  have hM₂Of_pos (idx : Idx) : M₂Of idx ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff]; change NumberField.IsTotallyPositive (matOf idx).det
    rw [hmatOf_det]; exact idx.1.1.2
  have h_orbit_data := exists_orbit_shimizu_rep P (k := k) 𝔫 hφ c hσ hCσ hc_bal hN₀ hN₁ F_D hstab hfin hbal hMφ_le hH_conj
  choose idxOf γ₂Of h10Of hmatOf hoOf hintOf using h_orbit_data
  have h_inj : Function.Injective idxOf := fun o₁ o₂ h ↦ by
    have hM_eq : (σ * (γ₂Of o₁).1 * σ⁻¹ : Matrix (Fin 2) (Fin 2) F) = (σ * (γ₂Of o₂).1 * σ⁻¹ : Matrix (Fin 2) (Fin 2) F) := by
      rw [hmatOf o₁, hmatOf o₂, h]
    have hγ_eq : γ₂Of o₁ = γ₂Of o₂ := Subtype.ext (Units.ext (by
      have := congrArg (fun M ↦ σ⁻¹.1 * M * σ.1) hM_eq
      simpa only [Matrix.GeneralLinearGroup.coe_mul, mul_assoc, ← Matrix.mul_assoc σ⁻¹.1 σ.1,
        show σ⁻¹.1 * σ.1 = 1 from by rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel]; rfl,
        show σ⁻¹.1 * σ.1 = 1 from by rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel]; rfl,
        Matrix.one_mul, Matrix.mul_one] using this))
    have ho1_eq : o₁.1 = o₂.1 := by
      rw [hoOf o₁, hoOf o₂]; exact congrArg Quotient.mk'' (Subtype.ext (congrArg QuotientGroup.mk hγ_eq))
    exact Subtype.ext ho1_eq
  let Φ (idx : Idx) : ℝ≥0∞ :=
    ENNReal.ofReal Mφ * ∫⁻ w, {w : HilbertHalfSpace F | T * Cσ < prodIm w}.indicator
      (fun w ↦ ‖bergmanDiagArch k (M₂Of idx) w‖ₑ) w ∂volume
  have h_le_Φ (o : O_nz) : ∫⁻ z, f o.1.out z ∂volume ≤ Φ (idxOf o) := hintOf o
  calc ∑' o : O_nz, ∫⁻ z, f o.1.out z ∂volume
      ≤ ∑' o : O_nz, Φ (idxOf o) := tsum_le_tsum h_le_Φ
    _ ≤ ∑' idx : Idx, Φ idx := tsum_comp_le_tsum_of_injective h_inj Φ
    _ = ∑' D : F_D_int, ∑' cv : BalancedC, ∑' p : PairSet D cv, ∑' m : 𝓞 F, Φ ⟨D, cv, p, m⟩ := by
        rw [tsum_sigma']; refine tsum_congr fun D ↦ ?_; rw [tsum_sigma']; refine tsum_congr fun cv ↦ ?_; rw [tsum_sigma']
    _ < ⊤ := by
        have : Finite F_D_int :=
          Finite.of_injective (fun D : F_D_int ↦ (⟨D.1, D.2.1⟩ : F_D))
            (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : F_D → _) h))
        let _ : Fintype F_D_int := Fintype.ofFinite _
        rw [tsum_fintype]; refine ENNReal.sum_lt_top.mpr fun D _ ↦ ?_
        obtain ⟨C_D, hC_D0, hC_D⟩ := lintegral_shimizu_arch_sum_le k N₀ N₁ hk hN₀ hN₁ hc_bal hT_pos hCσ D.1.2
        let c' (cv : BalancedC) : 𝓞 F := ⟨(N₀ : F) * cv.1, cv.2.2.1⟩
        let D' : 𝓞 F := ⟨(N₀ : F) ^ 2 * D.1.1, D.2.2⟩
        have hD'_ne : D' ≠ 0 := fun h0 ↦ mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN₀)) (hD_ne0 D) (congrArg Subtype.val h0)
        have hfinrank : Module.finrank ℚ F = Fintype.card (InfinitePlace F) := by
          rw [NumberField.IsTotallyReal.finrank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
            NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
        have hc'_ne (cv : BalancedC) : c' cv ≠ 0 :=
          fun h0 ↦ mul_ne_zero (Nat.cast_ne_zero.mpr hN₀) cv.2.1 (congrArg Subtype.val h0)
        have hnorm_c' (cv : BalancedC) : (Ideal.absNorm (Ideal.span ({c' cv} : Set (𝓞 F))) : ℝ) =
            (N₀ : ℝ) ^ Fintype.card (InfinitePlace F) * |(Algebra.norm ℚ cv.1 : ℝ)| := by
          rw [Ideal.absNorm_span_singleton, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, ← Rat.cast_intCast, Algebra.coe_norm_int]
          change |(Algebra.norm ℚ ((N₀ : F) * cv.1) : ℝ)| = _
          rw [show (N₀ : F) * cv.1 = algebraMap ℚ F (N₀ : ℚ) * cv.1 by norm_cast, map_mul, Algebra.norm_algebraMap, hfinrank]
          push_cast; rw [abs_mul, abs_of_pos (by positivity)]
        have hNcv_pos (cv : BalancedC) : 0 < |(Algebra.norm ℚ cv.1 : ℝ)| := by
          have h1 : Ideal.absNorm (Ideal.span ({c' cv} : Set (𝓞 F))) ≠ 0 :=
            mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp (hc'_ne cv))
          have h2 : (0 : ℝ) < (Ideal.absNorm (Ideal.span ({c' cv} : Set (𝓞 F))) : ℝ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero h1)
          rw [hnorm_c' cv] at h2
          nlinarith [pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN₀) : (0 : ℝ) < N₀) (Fintype.card (InfinitePlace F))]
        have hpair_card (cv : BalancedC) : (Nat.card (PairSet D cv) : ℝ) ≤
            (Ideal.absNorm (Ideal.span ({N₁'} : Set (𝓞 F))) : ℝ) ^ 2 * (N₀ : ℝ) ^ Fintype.card (InfinitePlace F) *
              (Ideal.absNorm (Ideal.span ({D'} : Set (𝓞 F))) : ℝ) * |(Algebra.norm ℚ cv.1 : ℝ)| := by
          have hcardR : (Nat.card (PairSet D cv) : ℝ) ≤
              (Ideal.absNorm (Ideal.span ({N₁'} : Set (𝓞 F))) : ℝ) ^ 2 *
                (Ideal.absNorm (Ideal.span ({c' cv} : Set (𝓞 F))) : ℝ) *
                (Ideal.absNorm (Ideal.span ({D'} : Set (𝓞 F))) : ℝ) := by
            exact_mod_cast card_mod_mul_le hD'_ne (hc'_ne cv) hN₁'
          rw [hnorm_c' cv] at hcardR; exact hcardR.trans_eq (by ring)
        let C_pair : ℝ := (Ideal.absNorm (Ideal.span ({N₁'} : Set (𝓞 F))) : ℝ) ^ 2 * (N₀ : ℝ) ^ Fintype.card (InfinitePlace F) *
          (Ideal.absNorm (Ideal.span ({D'} : Set (𝓞 F))) : ℝ)
        have hC_pair0 : 0 ≤ C_pair := by dsimp [C_pair]; positivity
        have hcv_le (cv : BalancedC) : ∑' p : PairSet D cv, ∑' m : 𝓞 F, Φ ⟨D, cv, p, m⟩ ≤
            ENNReal.ofReal (Mφ * C_pair * C_D) * (ENNReal.ofReal (|(Algebra.norm ℚ cv.1 : ℝ)| ^ (-((k : ℝ) - 3 / 2))) +
              ENNReal.ofReal (|(Algebra.norm ℚ cv.1 : ℝ)| ^ (-((k : ℝ) - 2 + 2 / (3 * Fintype.card (InfinitePlace F)))))) := by
          have hp_le (p : PairSet D cv) : ∑' m : 𝓞 F, Φ ⟨D, cv, p, m⟩ ≤
              ENNReal.ofReal (Mφ * C_D * |(Algebra.norm ℚ cv.1 : ℝ)| ^ (-1 : ℝ) *
                (|(Algebra.norm ℚ cv.1 : ℝ)| ^ (-((k : ℝ) - 3 / 2)) +
                  |(Algebra.norm ℚ cv.1 : ℝ)| ^ (-((k : ℝ) - 2 + 2 / (3 * Fintype.card (InfinitePlace F)))))) := by
            let a₀_v : F := ((p.1.1.out : 𝓞 F) : F) / (N₀ : F)
            let d₀_v : F := ((p.1.2.out : 𝓞 F) : F) / (N₀ : F)
            let M₂ (m : 𝓞 F) : GL (Fin 2) F := M₂Of ⟨D, cv, p, m⟩
            have hsh := hC_D cv.1 cv.2.1 cv.2.2.1 cv.2.2.2 a₀_v d₀_v M₂
              (fun m ↦ hM₂Of_pos ⟨D, cv, p, m⟩) (fun m ↦ hmatOf_det ⟨D, cv, p, m⟩)
              (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
            dsimp only [Φ]; rw [ENNReal.tsum_mul_left]
            calc ENNReal.ofReal Mφ * ∑' m : 𝓞 F, ∫⁻ w : HilbertHalfSpace F,
                  {w : HilbertHalfSpace F | T * Cσ < prodIm w}.indicator
                    (fun w ↦ ‖bergmanDiagArch k (M₂ m) w‖ₑ) w ∂volume
                ≤ ENNReal.ofReal Mφ * ENNReal.ofReal (C_D * |(Algebra.norm ℚ cv.1 : ℝ)| ^ (-1 : ℝ) *
                    (|(Algebra.norm ℚ cv.1 : ℝ)| ^ (-((k : ℝ) - 3 / 2)) +
                      |(Algebra.norm ℚ cv.1 : ℝ)| ^ (-((k : ℝ) - 2 + 2 / (3 * Fintype.card (InfinitePlace F)))))) :=
                  mul_le_mul_of_nonneg_left hsh bot_le
              _ = _ := by rw [← ENNReal.ofReal_mul hMφ_pos.le]; congr 1; ring
          let I := Ideal.span ({c' cv * N₁'} : Set (𝓞 F))
          have hI_ne : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (mul_ne_zero (hc'_ne cv) hN₁')
          have hI_norm_ne : Ideal.absNorm I ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hI_ne
          rw [Ideal.absNorm_eq_natCard] at hI_norm_ne
          have : Finite (𝓞 F ⧸ I) := Nat.finite_of_card_ne_zero hI_norm_ne
          let _ : Fintype (PairSet D cv) := Fintype.ofFinite _
          rw [tsum_fintype]
          let Ncv : ℝ := |(Algebra.norm ℚ cv.1 : ℝ)|
          have hNcv : 0 < Ncv := hNcv_pos cv
          let s1 : ℝ := Ncv ^ (-((k : ℝ) - 3 / 2))
          let s2 : ℝ := Ncv ^ (-((k : ℝ) - 2 + 2 / (3 * Fintype.card (InfinitePlace F))))
          have hs1 : 0 ≤ s1 := Real.rpow_nonneg hNcv.le _
          have hs2 : 0 ≤ s2 := Real.rpow_nonneg hNcv.le _
          calc ∑ p : PairSet D cv, ∑' m : 𝓞 F, Φ ⟨D, cv, p, m⟩
              ≤ Fintype.card (PairSet D cv) • ENNReal.ofReal (Mφ * C_D * Ncv ^ (-1 : ℝ) * (s1 + s2)) :=
                Finset.sum_le_card_nsmul Finset.univ _ _ fun p _ ↦ hp_le p
            _ = ENNReal.ofReal (Nat.card (PairSet D cv) : ℝ) * ENNReal.ofReal (Mφ * C_D * Ncv ^ (-1 : ℝ) * (s1 + s2)) := by
                rw [nsmul_eq_mul, ← Nat.card_eq_fintype_card, ENNReal.ofReal_natCast]
            _ ≤ ENNReal.ofReal (C_pair * Ncv) * ENNReal.ofReal (Mφ * C_D * Ncv ^ (-1 : ℝ) * (s1 + s2)) :=
                mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hpair_card cv)) bot_le
            _ = ENNReal.ofReal (Mφ * C_pair * C_D) * (ENNReal.ofReal s1 + ENNReal.ofReal s2) := by
                rw [← ENNReal.ofReal_mul (mul_nonneg hC_pair0 hNcv.le), ← ENNReal.ofReal_add hs1 hs2,
                  ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hMφ_pos.le hC_pair0) hC_D0.le)]; congr 1
                calc C_pair * Ncv * (Mφ * C_D * Ncv ^ (-1 : ℝ) * (s1 + s2))
                    = (Mφ * C_pair * C_D) * (Ncv * Ncv ^ (-1 : ℝ)) * (s1 + s2) := by ring
                  _ = Mφ * C_pair * C_D * (s1 + s2) := by
                      rw [Real.rpow_neg_one, mul_inv_cancel₀ hNcv.ne', mul_one]
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
        have hg_pos : (0 : ℝ) < Fintype.card (InfinitePlace F) := Nat.cast_pos.mpr Fintype.card_pos
        have ht1 : (∑' x : BalancedC, ENNReal.ofReal (|(Algebra.norm ℚ x.1 : ℝ)| ^ (-((k : ℝ) - 3 / 2)))) < ⊤ :=
          tsum_balanced_norm_rpow_lt_top N₀ hN₀ hc_bal (by linarith : (1 : ℝ) < (k : ℝ) - 3 / 2)
        have ht2 : (∑' x : BalancedC, ENNReal.ofReal (|(Algebra.norm ℚ x.1 : ℝ)| ^ (-((k : ℝ) - 2 + 2 / (3 * Fintype.card (InfinitePlace F)))))) < ⊤ :=
          tsum_balanced_norm_rpow_lt_top N₀ hN₀ hc_bal
            (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) (mul_pos (by norm_num : (0 : ℝ) < 3) hg_pos)] :
              (1 : ℝ) < (k : ℝ) - 2 + 2 / (3 * Fintype.card (InfinitePlace F)))
        exact calc ∑' cv : BalancedC, ∑' p : PairSet D cv, ∑' m : 𝓞 F, Φ ⟨D, cv, p, m⟩
            ≤ ∑' cv : BalancedC, ENNReal.ofReal (Mφ * C_pair * C_D) *
                (ENNReal.ofReal (|(Algebra.norm ℚ cv.1 : ℝ)| ^ (-((k : ℝ) - 3 / 2))) +
                  ENNReal.ofReal (|(Algebra.norm ℚ cv.1 : ℝ)| ^ (-((k : ℝ) - 2 + 2 / (3 * Fintype.card (InfinitePlace F)))))) :=
              tsum_le_tsum hcv_le
          _ = ENNReal.ofReal (Mφ * C_pair * C_D) *
                ((∑' cv : BalancedC, ENNReal.ofReal (|(Algebra.norm ℚ cv.1 : ℝ)| ^ (-((k : ℝ) - 3 / 2)))) +
                  ∑' cv : BalancedC, ENNReal.ofReal (|(Algebra.norm ℚ cv.1 : ℝ)| ^ (-((k : ℝ) - 2 + 2 / (3 * Fintype.card (InfinitePlace F)))))) := by
              rw [ENNReal.tsum_mul_left, tsum_add]
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨ht1, ht2⟩)

/-- Cusp horoball off-diagonal `L¹` tail vanishes as `T → ∞` by DCT from
`lintegral_cuspHoroball_offDiag_lt_top`. -/
theorem tendsto_lintegral_cuspHoroball_offDiag_zero (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c : NarrowClassGroup F) {σ : GL (Fin 2) F} (hσ : σ ∈ GL2Plus F) :
    Tendsto
      (fun T : ℝ ↦ ∫⁻ z in cuspHoroball P c (cuspOfBottomRow σ) T,
        (∑' y : {y : GL2PlusQuot 𝔫 // (σ * y.out.1 * σ⁻¹).1 1 0 ≠ 0},
          ‖bergmanDiag P k φ c y.1.out.1 z‖ₑ)
        ∂(quotMeasureSubgroup P 𝔫 c (MulAction.stabilizer (projGamma P 𝔫 c) (cuspOfBottomRow σ))))
      atTop (𝓝 0) := by
  let S := MulAction.stabilizer (projGamma P 𝔫 c) (cuspOfBottomRow σ); let μ := quotMeasureSubgroup P 𝔫 c S
  let f : HilbertHalfSpace F → ℝ≥0∞ := fun z ↦
    ∑' y : {y : GL2PlusQuot 𝔫 // (σ * y.out.1 * σ⁻¹).1 1 0 ≠ 0}, ‖bergmanDiag P k φ c y.1.out.1 z‖ₑ
  have hf_meas : Measurable f := by
    have : Countable F := Function.Injective.countable (Module.Free.chooseBasis ℚ F).equivFun.injective
    have : Countable (GL (Fin 2) F) := Function.Injective.countable Units.val_injective
    have : Countable (GL2PlusQuot 𝔫) := Function.Surjective.countable QuotientGroup.mk_surjective
    have _ (y : {y : GL2PlusQuot 𝔫 // (σ * y.out.1 * σ⁻¹).1 1 0 ≠ 0}) : Measurable fun z ↦ ‖bergmanDiag P k φ c y.1.out.1 z‖ₑ :=
      (continuous_const.mul (continuous_bergmanDiagArch_cusp k y.1.out.1)).measurable.eNorm
    fun_prop
  let T₀ : ℝ := (FractionalIdeal.absNorm (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) : ℝ) + 1
  let bound : HilbertHalfSpace F → ℝ≥0∞ := (cuspHoroball P c (cuspOfBottomRow σ) T₀).indicator f
  have h_fin : ∫⁻ z, bound z ∂μ < ⊤ := by
    rw [lintegral_indicator (measurableSet_cuspHoroball P c (cuspOfBottomRow σ) T₀)]
    exact lintegral_cuspHoroball_offDiag_lt_top P hk 𝔫 hφ c hσ (lt_add_one _)
  change Tendsto (fun T : ℝ ↦ ∫⁻ z in cuspHoroball P c (cuspOfBottomRow σ) T, f z ∂μ) atTop (𝓝 0)
  simp_rw [show ∀ T : ℝ, ∫⁻ z in cuspHoroball P c (cuspOfBottomRow σ) T, f z ∂μ =
      ∫⁻ z, (cuspHoroball P c (cuspOfBottomRow σ) T).indicator f z ∂μ from
    fun T ↦ (lintegral_indicator (measurableSet_cuspHoroball P c (cuspOfBottomRow σ) T) f).symm]
  rw [show (0 : ℝ≥0∞) = ∫⁻ _ : HilbertHalfSpace F, (0 : ℝ≥0∞) ∂μ by simp]
  refine tendsto_lintegral_filter_of_dominated_convergence bound
    (.of_forall fun T ↦ hf_meas.indicator (measurableSet_cuspHoroball P c (cuspOfBottomRow σ) T))
    (eventually_ge_atTop T₀ |>.mono fun T hT ↦ .of_forall fun z ↦ ?_) h_fin.ne (.of_forall fun z ↦ ?_)
  · by_cases hz : z ∈ cuspHoroball P c (cuspOfBottomRow σ) T
    · have hz₀ : z ∈ cuspHoroball P c (cuspOfBottomRow σ) T₀ := hT.trans_lt hz
      dsimp only [bound]; rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz₀]
    · rw [Set.indicator_of_notMem hz]; exact bot_le
  · refine tendsto_const_nhds.congr' ((eventually_gt_atTop (siegelHeightCusp P c z (cuspOfBottomRow σ))).mono fun T hT ↦ ?_)
    dsimp only; rw [Set.indicator_of_notMem (not_lt_of_ge hT.le)]

end Lib.HilbertGalois
