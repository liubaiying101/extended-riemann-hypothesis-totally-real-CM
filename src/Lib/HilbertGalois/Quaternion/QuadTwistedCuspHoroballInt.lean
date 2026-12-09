module

public import Lib.HilbertGalois.Quaternion.QuadTwistedCuspUnfold
import Lib.HilbertGalois.Quaternion.GL2CuspHoroballSetup
import Lib.HilbertGalois.Quaternion.QuadTwistedCuspDiag
import Lib.HilbertGalois.Quaternion.QuadTwistedCuspStabOrbits
import Lib.HilbertGalois.Quaternion.QuadTwistedCuspSum2
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Twisted Shimizu Lemma 5: cusp horoball off-diagonal `L¹` bound and vanishing

* `lintegral_quadTwisted_cuspHoroball_offDiag_lt_top`: finiteness of the off-diagonal twisted
  Bergman sum integral over `cuspHoroball P₀ c (cuspOfBottomRow σ_κ) T` modulo the cusp
  stabilizer for `k ≥ 3`.
* `tendsto_lintegral_quadTwisted_cuspHoroball_offDiag_zero`: vanishing as `T → ∞` by dominated
  convergence.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ} [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)]

/-- **Twisted Shimizu (1963) Lemma 5**: for `k ≥ 3`, `σ_κ ∈ GL₂⁺(F₀)`, and
`T > N(periodIdeal P₀ c)`, the off-diagonal (`(σ(σ_κ) γ σ_κ⁻¹) 1 0 ≠ 0`) twisted Bergman norm
sum is integrable over the cusp horoball `cuspHoroball P₀ c (cuspOfBottomRow σ_κ) T` modulo the
cusp stabilizer. -/
theorem lintegral_quadTwisted_cuspHoroball_offDiag_lt_top
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ)
    (c : NarrowClassGroup (quadExtField F d)) {σ_κ : GL (Fin 2) (quadExtField F d)}
    (hσ_κ : σ_κ ∈ GL2Plus (quadExtField F d)) {T : ℝ}
    (hT : (FractionalIdeal.absNorm
      (periodIdeal P₀ c : FractionalIdeal (𝓞 (quadExtField F d))⁰ (quadExtField F d)) : ℝ) < T) :
    ∫⁻ z in cuspHoroball P₀ c (cuspOfBottomRow σ_κ) T,
      (∑' y : QuadTwistedOffDiag F d 𝔫 σ_κ,
        ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 z‖ₑ)
      ∂(quotMeasureSubgroup P₀ (quadExtLevel F d 𝔫) c
          (MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) (cuspOfBottomRow σ_κ))) < ⊤ := by
  let F₀ := quadExtField F d; let 𝔫₀ := quadExtLevel F d 𝔫
  have hT_pos : 0 < T := lt_of_le_of_lt (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)) hT
  obtain ⟨N₁, N₂, hN₁, hN₂, hstab⟩ := exists_quadTwisted_cusp_stab_subgroup F P₀ 𝔫 c hσ_κ
  obtain ⟨Mρ, hMρ, hfund⟩ := exists_relNormOne_compact_fundDomain F hN₂ h2 hσ
  let S₂ := quadCuspStabF F P₀ 𝔫 c σ_κ N₁ N₂; let Y := QuadTwistedOffDiag F d 𝔫 σ_κ
  let _ : MulAction S₂ Y :=
    { smul := fun s y ↦ ⟨s.1 • y.1, pGamma_quadTwisted_smul_offDiag F P₀ 𝔫 c
        (quadCuspStabF_le_stabilizer F P₀ 𝔫 c σ_κ N₁ N₂ s.2) y.2⟩
      one_smul := fun y ↦ Subtype.ext (one_smul _ y.1)
      mul_smul := fun s₁ s₂ y ↦ Subtype.ext (mul_smul s₁.1 s₂.1 y.1) }
  let Cσ : ℝ := (Algebra.norm ℚ (σ_κ.det : F₀) : ℝ) /
    ((FractionalIdeal.absNorm (rowIdeal P₀ c (σ_κ.1 1 0) (σ_κ.1 1 1)) : ℝ) ^ 2)
  obtain ⟨hCσ, _⟩ := cuspHoroball_conj_eq P₀ c hσ_κ T
  let H_box := quadHoroballBox F d Cσ T Mρ
  let E := (fun w : HilbertHalfSpace F₀ ↦ σ_κ⁻¹ • w) '' H_box
  have hunfold := lintegral_quadTwisted_horoball_unfold_le F hσ P₀ k 𝔫 hφ c hσ_κ T Mρ hstab hfund
  refine lt_of_le_of_lt hunfold ?_
  obtain ⟨F_D, N₀, c_bal_F, hN₀, hc_bal, hfin, hbal⟩ :=
    exists_quadTwisted_finite_det_denom F h2 hσ P₀ 𝔫 hφ c hσ_κ hN₂
  let Sφ := hφ.2.2.toFinset; let Mφ : ℝ := 1 + ∑ q ∈ Sφ, ‖φ q.out‖
  have hMφ_pos : 0 < Mφ := by positivity
  have hMφ_le (g : GL (Fin 2) (New.𝔸f F₀)) : ‖φ g‖ₑ ≤ ENNReal.ofReal Mφ := by
    let q : GL (Fin 2) (New.𝔸f F₀) ⧸ K1 𝔫₀ := QuotientGroup.mk g
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫₀) g
    have hφ_eq : φ g = φ q.out := by dsimp only [q]; rw [hk₀, hφ.2.1 k₀.1 k₀.2]
    rw [hφ_eq, ← ofReal_norm]; apply ENNReal.ofReal_le_ofReal
    by_cases hq : q ∈ Sφ
    · calc ‖φ q.out‖ ≤ ∑ r ∈ Sφ, ‖φ r.out‖ := Finset.single_le_sum (fun r _ ↦ norm_nonneg (φ r.out)) hq
        _ ≤ Mφ := by dsimp [Mφ]; linarith
    · have : φ q.out = 0 := not_not.mp fun hne ↦ hq (hφ.2.2.mem_toFinset.mpr hne)
      simp [this, hMφ_pos.le]
  let O_nz := {o : MulAction.orbitRel.Quotient S₂ Y //
    φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ * diagEmb o.out.1.out.1 * componentRep P₀ c) ≠ 0}
  have hO_le : (∑' o : MulAction.orbitRel.Quotient S₂ Y,
      ∫⁻ z, E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F o.out.1).1 z‖ₑ) z ∂volume) ≤
      ∑' o : O_nz, ∫⁻ z, E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F o.1.out.1).1 z‖ₑ) z ∂volume := by
    have hsub := tsum_subtype {o : MulAction.orbitRel.Quotient S₂ Y |
        φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ * diagEmb o.out.1.out.1 * componentRep P₀ c) ≠ 0}
      (fun o ↦ ∫⁻ z, E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F o.out.1).1 z‖ₑ) z ∂volume)
    rw [show (∑' o : O_nz, ∫⁻ z, E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F o.1.out.1).1 z‖ₑ) z ∂volume) =
        ∑' o : {o : MulAction.orbitRel.Quotient S₂ Y |
            φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ * diagEmb o.out.1.out.1 * componentRep P₀ c) ≠ 0},
          (fun o ↦ ∫⁻ z, E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F o.out.1).1 z‖ₑ) z ∂volume) o.1 from rfl, hsub]
    refine tsum_le_tsum fun o ↦ ?_
    by_cases ho : φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ * diagEmb o.out.1.out.1 * componentRep P₀ c) ≠ 0
    · simp [ho, Set.indicator]
    · simp only [Set.indicator, Set.mem_ofPred_eq, ho, ↓reduceIte]
      have h0 : φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ * diagEmb (QuadTwistedQuot.out F o.out.1).1 * componentRep P₀ c) = 0 :=
        not_not.mp ho
      simp [quadTwistedTerm, bergmanTranslateTerm, h0]
  refine lt_of_le_of_lt hO_le ?_
  let F_D_int := {D : {D : F₀ // NumberField.IsTotallyPositive D} // D ∈ F_D ∧ IsIntegral ℤ ((N₀ : F₀) ^ 2 * D.1)}
  let BalancedCF := {x : F₀ // x ≠ 0 ∧ IsIntegral ℤ ((N₀ : F₀) * x) ∧ ∀ τ : InfinitePlace F,
    |realEmb (quadPlaceSection F d τ) x * realEmb (quadSigmaInfPlace F d (quadPlaceSection F d τ)) x| ≤
      c_bal_F * |(Algebra.norm ℚ x : ℝ)| ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))}
  let N₁' : 𝓞 F₀ := (N₁ : 𝓞 F₀); have hN₁' : N₁' ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
  let PairSet (D : F_D_int) (cv : BalancedCF) :=
    let c' : 𝓞 F₀ := ⟨(N₀ : F₀) * cv.1, cv.2.2.1⟩; let D' : 𝓞 F₀ := ⟨(N₀ : F₀) ^ 2 * D.1.1, D.2.2⟩
    let I := Ideal.span ({c' * N₁'} : Set (𝓞 F₀)); let J := Ideal.span ({c'} : Set (𝓞 F₀))
    let π : (𝓞 F₀ ⧸ I) →+* (𝓞 F₀ ⧸ J) := Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right c' N₁'))
    {p : (𝓞 F₀ ⧸ I) × (𝓞 F₀ ⧸ I) // π p.1 * π p.2 = Ideal.Quotient.mk J D'}
  let Idx := Σ (D : F_D_int) (cv : BalancedCF) (_p : PairSet D cv), 𝓞 F₀
  let matOf (idx : Idx) : Matrix (Fin 2) (Fin 2) F₀ :=
    let a := ((idx.2.2.1.1.1.out : 𝓞 F₀) : F₀) / (N₀ : F₀) + idx.2.1.1 * ((N₁ : F₀) * (idx.2.2.2 : F₀))
    let cv := idx.2.1.1; let dd := ((idx.2.2.1.1.2.out : 𝓞 F₀) : F₀) / (N₀ : F₀)
    !![a, (a * dd - idx.1.1.1) / cv; cv, dd]
  have hmatOf_det (idx : Idx) : (matOf idx).det = idx.1.1.1 := by
    simp only [matOf, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [idx.2.1.2.1]; ring
  have hD_ne0 (D : F_D_int) : D.1.1 ≠ 0 := fun h0 ↦ by
    have := NumberField.isTotallyPositive_iff.mp D.1.2 (Classical.arbitrary _) (NumberField.IsTotallyReal.isReal _)
    rw [h0, map_zero] at this; exact lt_irrefl 0 this
  let M₂Of (idx : Idx) : GL (Fin 2) F₀ :=
    Matrix.GeneralLinearGroup.mk'' (matOf idx) (IsUnit.mk0 _ (by rw [hmatOf_det]; exact hD_ne0 idx.1))
  have hM₂Of_pos (idx : Idx) : M₂Of idx ∈ GL2Plus F₀ := by
    rw [mem_GL2Plus_iff]; change NumberField.IsTotallyPositive (matOf idx).det
    rw [hmatOf_det]; exact idx.1.1.2
  have h_orbit_data := exists_quadTwisted_orbit_shimizu_rep F hσ P₀ k 𝔫 hφ c hσ_κ
    (T := T) (Cσ := Cσ) (Mφ := Mφ) (c_bal_F := c_bal_F) (Mρ := Mρ) hN₀ F_D hstab hfin hbal hMφ_le
  choose idxOf γ₂Of h10Of hmatOf hoOf hintOf using h_orbit_data
  have h_inj : Function.Injective idxOf := fun o₁ o₂ h ↦ by
    have hM_eq : (quadSigmaGL2 F d σ_κ * (γ₂Of o₁).1 * σ_κ⁻¹ : Matrix (Fin 2) (Fin 2) F₀) =
        (quadSigmaGL2 F d σ_κ * (γ₂Of o₂).1 * σ_κ⁻¹ : Matrix (Fin 2) (Fin 2) F₀) := by
      rw [hmatOf o₁, hmatOf o₂, h]
    have hγ_eq : γ₂Of o₁ = γ₂Of o₂ := Subtype.ext (Units.ext (by
      have := congrArg (fun M ↦ (quadSigmaGL2 F d σ_κ)⁻¹.1 * M * σ_κ.1) hM_eq
      simpa only [Matrix.GeneralLinearGroup.coe_mul, mul_assoc, ← Matrix.mul_assoc (quadSigmaGL2 F d σ_κ)⁻¹.1 (quadSigmaGL2 F d σ_κ).1,
        show (quadSigmaGL2 F d σ_κ)⁻¹.1 * (quadSigmaGL2 F d σ_κ).1 = 1 from by rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel]; rfl,
        show σ_κ⁻¹.1 * σ_κ.1 = 1 from by rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel]; rfl,
        Matrix.one_mul, Matrix.mul_one] using this))
    have ho1_eq : o₁.1 = o₂.1 := by
      rw [hoOf o₁, hoOf o₂]; exact congrArg Quotient.mk'' (Subtype.ext (congrArg (QuadTwistedQuot.mk F 𝔫) hγ_eq))
    exact Subtype.ext ho1_eq
  let Φ (idx : Idx) : ℝ≥0∞ :=
    ENNReal.ofReal Mφ * ∫⁻ w : HilbertHalfSpace F₀, H_box.indicator (fun w ↦ ‖quadTwistedArch F k (M₂Of idx) w‖ₑ) w ∂volume
  have h_le_Φ (o : O_nz) :
      ∫⁻ z, E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F o.1.out.1).1 z‖ₑ) z ∂volume ≤ Φ (idxOf o) :=
    hintOf o
  calc ∑' o : O_nz, ∫⁻ z, E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F o.1.out.1).1 z‖ₑ) z ∂volume
      ≤ ∑' o : O_nz, Φ (idxOf o) := tsum_le_tsum h_le_Φ
    _ ≤ ∑' idx : Idx, Φ idx := tsum_comp_le_tsum_of_injective h_inj Φ
    _ = ∑' D : F_D_int, ∑' cv : BalancedCF, ∑' p : PairSet D cv, ∑' m : 𝓞 F₀, Φ ⟨D, cv, p, m⟩ := by
        rw [tsum_sigma']; refine tsum_congr fun D ↦ ?_; rw [tsum_sigma']; refine tsum_congr fun cv ↦ ?_; rw [tsum_sigma']
    _ < ⊤ := by
        have : Finite F_D_int :=
          Finite.of_injective (fun D : F_D_int ↦ (⟨D.1, D.2.1⟩ : F_D))
            (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : F_D → _) h))
        let _ : Fintype F_D_int := Fintype.ofFinite _
        rw [tsum_fintype]; refine ENNReal.sum_lt_top.mpr fun D _ ↦ ?_
        obtain ⟨C_D, δ, θ, hC_D0, hδ, hθ, hC_D⟩ :=
          lintegral_quadTwisted_shimizu_arch_sum_le F h2 hσ k N₀ N₁ hk hN₀ hN₁ hc_bal hT_pos hCσ hMρ D.1.2
        let c' (cv : BalancedCF) : 𝓞 F₀ := ⟨(N₀ : F₀) * cv.1, cv.2.2.1⟩
        let D' : 𝓞 F₀ := ⟨(N₀ : F₀) ^ 2 * D.1.1, D.2.2⟩
        have hD'_ne : D' ≠ 0 := fun h0 ↦ mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN₀)) (hD_ne0 D) (congrArg Subtype.val h0)
        have hfinrank : Module.finrank ℚ F₀ = Fintype.card (InfinitePlace F₀) := by
          rw [NumberField.IsTotallyReal.finrank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
            NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
        have hc'_ne (cv : BalancedCF) : c' cv ≠ 0 :=
          fun h0 ↦ mul_ne_zero (Nat.cast_ne_zero.mpr hN₀) cv.2.1 (congrArg Subtype.val h0)
        have hnorm_c' (cv : BalancedCF) : (Ideal.absNorm (Ideal.span ({c' cv} : Set (𝓞 F₀))) : ℝ) =
            (N₀ : ℝ) ^ Fintype.card (InfinitePlace F₀) * |(Algebra.norm ℚ cv.1 : ℝ)| := by
          rw [Ideal.absNorm_span_singleton, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, ← Rat.cast_intCast, Algebra.coe_norm_int]
          change |(Algebra.norm ℚ ((N₀ : F₀) * cv.1) : ℝ)| = _
          rw [show (N₀ : F₀) * cv.1 = algebraMap ℚ F₀ (N₀ : ℚ) * cv.1 by norm_cast, map_mul, Algebra.norm_algebraMap, hfinrank]
          push_cast; rw [abs_mul, abs_of_pos (by positivity)]
        have hNcv_pos (cv : BalancedCF) : 0 < |(Algebra.norm ℚ cv.1 : ℝ)| := by
          have h1 : Ideal.absNorm (Ideal.span ({c' cv} : Set (𝓞 F₀))) ≠ 0 :=
            mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp (hc'_ne cv))
          have h2' : (0 : ℝ) < (Ideal.absNorm (Ideal.span ({c' cv} : Set (𝓞 F₀))) : ℝ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero h1)
          rw [hnorm_c' cv] at h2'
          nlinarith [pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN₀) : (0 : ℝ) < N₀) (Fintype.card (InfinitePlace F₀))]
        have hpair_card (cv : BalancedCF) : (Nat.card (PairSet D cv) : ℝ) ≤
            (Ideal.absNorm (Ideal.span ({N₁'} : Set (𝓞 F₀))) : ℝ) ^ 2 * (N₀ : ℝ) ^ Fintype.card (InfinitePlace F₀) *
              (Ideal.absNorm (Ideal.span ({D'} : Set (𝓞 F₀))) : ℝ) * |(Algebra.norm ℚ cv.1 : ℝ)| := by
          have hcardR : (Nat.card (PairSet D cv) : ℝ) ≤
              (Ideal.absNorm (Ideal.span ({N₁'} : Set (𝓞 F₀))) : ℝ) ^ 2 *
                (Ideal.absNorm (Ideal.span ({c' cv} : Set (𝓞 F₀))) : ℝ) *
                (Ideal.absNorm (Ideal.span ({D'} : Set (𝓞 F₀))) : ℝ) := by
            exact_mod_cast card_mod_mul_le hD'_ne (hc'_ne cv) hN₁'
          rw [hnorm_c' cv] at hcardR; exact hcardR.trans_eq (by ring)
        let C_pair : ℝ := (Ideal.absNorm (Ideal.span ({N₁'} : Set (𝓞 F₀))) : ℝ) ^ 2 *
          (N₀ : ℝ) ^ Fintype.card (InfinitePlace F₀) * (Ideal.absNorm (Ideal.span ({D'} : Set (𝓞 F₀))) : ℝ)
        have hC_pair0 : 0 ≤ C_pair := by dsimp [C_pair]; positivity
        have hcv_le (cv : BalancedCF) : ∑' p : PairSet D cv, ∑' m : 𝓞 F₀, Φ ⟨D, cv, p, m⟩ ≤
            ENNReal.ofReal (Mφ * C_pair * C_D) * ENNReal.ofReal (|(Algebra.norm ℚ cv.1 : ℝ)| ^ (-(1 + δ)) *
              ∏ τ : InfinitePlace F, Real.exp (-θ * |Real.log (|realEmb (quadPlaceSection F d τ) cv.1| /
                |realEmb (quadSigmaInfPlace F d (quadPlaceSection F d τ)) cv.1|)|)) := by
          let lamProd : ℝ := ∏ τ : InfinitePlace F, Real.exp (-θ * |Real.log (|realEmb (quadPlaceSection F d τ) cv.1| /
            |realEmb (quadSigmaInfPlace F d (quadPlaceSection F d τ)) cv.1|)|)
          have hlamProd : 0 ≤ lamProd := Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
          have hp_le (p : PairSet D cv) : ∑' m : 𝓞 F₀, Φ ⟨D, cv, p, m⟩ ≤
              ENNReal.ofReal (Mφ * C_D * |(Algebra.norm ℚ cv.1 : ℝ)| ^ (-(2 + δ)) * lamProd) := by
            let a₀_v : F₀ := ((p.1.1.out : 𝓞 F₀) : F₀) / (N₀ : F₀)
            let d₀_v : F₀ := ((p.1.2.out : 𝓞 F₀) : F₀) / (N₀ : F₀)
            let M₂ (m : 𝓞 F₀) : GL (Fin 2) F₀ := M₂Of ⟨D, cv, p, m⟩
            have hsh := hC_D cv.1 cv.2.1 cv.2.2.1 cv.2.2.2 a₀_v d₀_v M₂
              (fun m ↦ hM₂Of_pos ⟨D, cv, p, m⟩) (fun m ↦ hmatOf_det ⟨D, cv, p, m⟩)
              (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
            dsimp only [Φ]; rw [ENNReal.tsum_mul_left]
            calc ENNReal.ofReal Mφ * ∑' m : 𝓞 F₀, ∫⁻ w : HilbertHalfSpace F₀,
                  H_box.indicator (fun w ↦ ‖quadTwistedArch F k (M₂ m) w‖ₑ) w ∂volume
                ≤ ENNReal.ofReal Mφ * ENNReal.ofReal (C_D * |(Algebra.norm ℚ cv.1 : ℝ)| ^ (-(2 + δ)) * lamProd) :=
                  mul_le_mul_of_nonneg_left hsh bot_le
              _ = _ := by rw [← ENNReal.ofReal_mul hMφ_pos.le]; congr 1; ring
          let I := Ideal.span ({c' cv * N₁'} : Set (𝓞 F₀))
          have hI_ne : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (mul_ne_zero (hc'_ne cv) hN₁')
          have hI_norm_ne : Ideal.absNorm I ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hI_ne
          rw [Ideal.absNorm_eq_natCard] at hI_norm_ne
          have : Finite (𝓞 F₀ ⧸ I) := Nat.finite_of_card_ne_zero hI_norm_ne
          let _ : Fintype (PairSet D cv) := Fintype.ofFinite _
          rw [tsum_fintype]
          let Ncv : ℝ := |(Algebra.norm ℚ cv.1 : ℝ)|
          have hNcv : 0 < Ncv := hNcv_pos cv
          calc ∑ _p : PairSet D cv, ∑' m : 𝓞 F₀, Φ ⟨D, cv, _p, m⟩
              ≤ Fintype.card (PairSet D cv) • ENNReal.ofReal (Mφ * C_D * Ncv ^ (-(2 + δ)) * lamProd) :=
                Finset.sum_le_card_nsmul Finset.univ _ _ fun p _ ↦ hp_le p
            _ = ENNReal.ofReal (Nat.card (PairSet D cv) : ℝ) * ENNReal.ofReal (Mφ * C_D * Ncv ^ (-(2 + δ)) * lamProd) := by
                rw [nsmul_eq_mul, ← Nat.card_eq_fintype_card, ENNReal.ofReal_natCast]
            _ ≤ ENNReal.ofReal (C_pair * Ncv) * ENNReal.ofReal (Mφ * C_D * Ncv ^ (-(2 + δ)) * lamProd) :=
                mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hpair_card cv)) bot_le
            _ = ENNReal.ofReal (Mφ * C_pair * C_D) * ENNReal.ofReal (Ncv ^ (-(1 + δ)) * lamProd) := by
                rw [← ENNReal.ofReal_mul (mul_nonneg hC_pair0 hNcv.le),
                  ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hMφ_pos.le hC_pair0) hC_D0.le)]
                congr 1
                have hpow : Ncv * Ncv ^ (-(2 + δ)) = Ncv ^ (-(1 + δ)) := by
                  calc Ncv * Ncv ^ (-(2 + δ)) = Ncv ^ (1 : ℝ) * Ncv ^ (-(2 + δ)) := by rw [Real.rpow_one]
                    _ = Ncv ^ (1 + -(2 + δ)) := (Real.rpow_add hNcv 1 _).symm
                    _ = Ncv ^ (-(1 + δ)) := by congr 1; ring
                calc C_pair * Ncv * (Mφ * C_D * Ncv ^ (-(2 + δ)) * lamProd)
                    = (Mφ * C_pair * C_D) * (Ncv * Ncv ^ (-(2 + δ)) * lamProd) := by ring
                  _ = Mφ * C_pair * C_D * (Ncv ^ (-(1 + δ)) * lamProd) := by rw [hpow]
        have htsum_cv := tsum_quadTwisted_c_lt_top F h2 hσ hN₀ hc_bal hδ hθ
        exact calc ∑' cv : BalancedCF, ∑' p : PairSet D cv, ∑' m : 𝓞 F₀, Φ ⟨D, cv, p, m⟩
            ≤ ∑' cv : BalancedCF, ENNReal.ofReal (Mφ * C_pair * C_D) *
                ENNReal.ofReal (|(Algebra.norm ℚ cv.1 : ℝ)| ^ (-(1 + δ)) *
                  ∏ τ : InfinitePlace F, Real.exp (-θ * |Real.log (|realEmb (quadPlaceSection F d τ) cv.1| /
                    |realEmb (quadSigmaInfPlace F d (quadPlaceSection F d τ)) cv.1|)|)) :=
              tsum_le_tsum hcv_le
          _ = ENNReal.ofReal (Mφ * C_pair * C_D) *
                ∑' cv : BalancedCF, ENNReal.ofReal (|(Algebra.norm ℚ cv.1 : ℝ)| ^ (-(1 + δ)) *
                  ∏ τ : InfinitePlace F, Real.exp (-θ * |Real.log (|realEmb (quadPlaceSection F d τ) cv.1| /
                    |realEmb (quadSigmaInfPlace F d (quadPlaceSection F d τ)) cv.1|)|)) :=
              ENNReal.tsum_mul_left
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top htsum_cv

/-- Twisted cusp horoball off-diagonal `L¹` tail vanishes as `T → ∞` by DCT from
`lintegral_quadTwisted_cuspHoroball_offDiag_lt_top`. -/
theorem tendsto_lintegral_quadTwisted_cuspHoroball_offDiag_zero
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ)
    (c : NarrowClassGroup (quadExtField F d)) {σ_κ : GL (Fin 2) (quadExtField F d)}
    (hσ_κ : σ_κ ∈ GL2Plus (quadExtField F d)) :
    Tendsto
      (fun T : ℝ ↦ ∫⁻ z in cuspHoroball P₀ c (cuspOfBottomRow σ_κ) T,
        (∑' y : QuadTwistedOffDiag F d 𝔫 σ_κ,
          ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 z‖ₑ)
        ∂(quotMeasureSubgroup P₀ (quadExtLevel F d 𝔫) c
            (MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) (cuspOfBottomRow σ_κ))))
      atTop (𝓝 0) := by
  let S := MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) (cuspOfBottomRow σ_κ)
  let μ := quotMeasureSubgroup P₀ (quadExtLevel F d 𝔫) c S
  let f : HilbertHalfSpace (quadExtField F d) → ℝ≥0∞ := fun z ↦
    ∑' y : QuadTwistedOffDiag F d 𝔫 σ_κ,
      ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 z‖ₑ
  have hf_meas : Measurable f :=
    Measurable.tsum fun y ↦ quadTwistedTerm_measurable_QTCU F P₀ k φ c (QuadTwistedQuot.out F y.1).1
  let T₀ : ℝ := (FractionalIdeal.absNorm
    (periodIdeal P₀ c : FractionalIdeal (𝓞 (quadExtField F d))⁰ (quadExtField F d)) : ℝ) + 1
  let bound : HilbertHalfSpace (quadExtField F d) → ℝ≥0∞ :=
    (cuspHoroball P₀ c (cuspOfBottomRow σ_κ) T₀).indicator f
  have h_fin : ∫⁻ z, bound z ∂μ < ⊤ := by
    rw [lintegral_indicator (measurableSet_cuspHoroball P₀ c (cuspOfBottomRow σ_κ) T₀)]
    exact lintegral_quadTwisted_cuspHoroball_offDiag_lt_top F h2 hσ P₀ hk 𝔫 hφ c hσ_κ (lt_add_one _)
  change Tendsto (fun T : ℝ ↦ ∫⁻ z in cuspHoroball P₀ c (cuspOfBottomRow σ_κ) T, f z ∂μ) atTop (𝓝 0)
  simp_rw [show ∀ T : ℝ, ∫⁻ z in cuspHoroball P₀ c (cuspOfBottomRow σ_κ) T, f z ∂μ =
      ∫⁻ z, (cuspHoroball P₀ c (cuspOfBottomRow σ_κ) T).indicator f z ∂μ from
    fun T ↦ (lintegral_indicator (measurableSet_cuspHoroball P₀ c (cuspOfBottomRow σ_κ) T) f).symm]
  rw [show (0 : ℝ≥0∞) = ∫⁻ _ : HilbertHalfSpace (quadExtField F d), (0 : ℝ≥0∞) ∂μ by simp]
  refine tendsto_lintegral_filter_of_dominated_convergence bound
    (.of_forall fun T ↦ hf_meas.indicator (measurableSet_cuspHoroball P₀ c (cuspOfBottomRow σ_κ) T))
    (eventually_ge_atTop T₀ |>.mono fun T hT ↦ .of_forall fun z ↦ ?_) h_fin.ne (.of_forall fun z ↦ ?_)
  · by_cases hz : z ∈ cuspHoroball P₀ c (cuspOfBottomRow σ_κ) T
    · have hz₀ : z ∈ cuspHoroball P₀ c (cuspOfBottomRow σ_κ) T₀ := hT.trans_lt hz
      dsimp only [bound]; rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz₀]
    · rw [Set.indicator_of_notMem hz]; exact bot_le
  · refine tendsto_const_nhds.congr'
      ((eventually_gt_atTop (siegelHeightCusp P₀ c z (cuspOfBottomRow σ_κ))).mono fun T hT ↦ ?_)
    dsimp only; rw [Set.indicator_of_notMem (not_lt_of_ge hT.le)]

end Lib.HilbertGalois
