module

public import Lib.HilbertGalois.Quaternion.GL2CuspCoords
public import Lib.HilbertGalois.Quaternion.GL2Cusps
public import Lib.HilbertGalois.Quaternion.GL2TruncCover
import Lib.HilbertGalois.Quaternion.GL2CuspAnalytic
import Lib.HilbertGalois.Quaternion.GL2CuspShimizuDiag
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.Speed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Shimizu (1963) Lemma 5: Cusp horoball off-diagonal `L¹` integrability and tail vanishing

Round-8 final assembly ticket 3/3 (wired to `GL2CuspCoords`, `GL2CuspShimizuDiag`, `GL2CuspLattice`,
and `GL2CuspAnalytic`):
* `lintegral_cuspHoroball_offDiag_lt_top`: unfolds `S₀ = U_σ ⋊ V_σ ≤ stabilizer` via
  `lintegral_quotMeasureSubgroup_tsum_le`, balances `c` via `V_σ` and reduces `a mod c N₁ 𝓞_F` via
  `U_σ`, applies `bergmanDiagArch_shimizu_le` + `lintegral_hilbertHalfSpace_xt` +
  `lintegral_rpow_denom_x_le` + `tsum_lattice_rpow_le` + `card_mul_eq_mod_ideal_le` +
  `lintegral_hyperplaneParam` + `lintegral_cosh_hyperplane_le` + `lintegral_exp_neg_Ioi_lt_top` +
  `tsum_balanced_norm_rpow_lt_top`.
* `tendsto_lintegral_cuspHoroball_offDiag_zero`: DCT limit `→ 0` as `T → ∞`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma continuous_bergmanDiagArch_cusp (k : ℕ) (γ : GL (Fin 2) F) :
    Continuous fun z ↦ bergmanDiagArch k γ z := by
  simp only [bergmanDiagArch, bergmanKernel, automorphyFactor, bergmanFactor1D, prodIm]
  have _ (τ : InfinitePlace F) : Continuous fun z : HilbertHalfSpace F ↦
      (((z τ : ℂ) - conj ((toGLReal τ γ • z τ : UpperHalfPlane) : ℂ)) / (2 * Complex.I)) ^ (-(k : ℤ)) :=
    Continuous.zpow₀ (((UpperHalfPlane.continuous_coe.comp (continuous_apply τ)).sub
      (Complex.continuous_conj.comp (UpperHalfPlane.continuous_coe.comp
        ((continuous_const_smul (toGLReal τ γ)).comp (continuous_apply τ))))).div_const _) _
      fun z ↦ Or.inl (div_ne_zero (sub_conj_ne_zero _ _) (mul_ne_zero two_ne_zero Complex.I_ne_zero))
  have _ (τ : InfinitePlace F) : Continuous fun z : HilbertHalfSpace F ↦
      (UpperHalfPlane.denom (toGLReal τ γ) (z τ)) ^ (-(k : ℤ)) :=
    Continuous.zpow₀ ((continuous_const.mul (UpperHalfPlane.continuous_coe.comp
      (continuous_apply τ))).add continuous_const) _ fun z ↦ Or.inl (UpperHalfPlane.denom_ne_zero _ _)
  have _ : Continuous fun z : HilbertHalfSpace F ↦ ((∏ τ, (z τ).im : ℝ) : ℂ) ^ k := by
    simp_rw [Complex.ofReal_prod]
    have _ (τ : InfinitePlace F) : Continuous fun z : HilbertHalfSpace F ↦ ((z τ).im : ℂ) :=
      Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.comp (continuous_apply τ))
    fun_prop
  fun_prop

lemma measurableSet_cuspHoroball (P : PolarizationData F) (c : NarrowClassGroup F)
    (κ : P1Cusp F) (T : ℝ) : MeasurableSet (cuspHoroball P c κ T) := by
  refine measurableSet_lt measurable_const ?_
  change Measurable fun z : HilbertHalfSpace F ↦ siegelHeightAt P c z κ.out.1.1 κ.out.1.2
  have : Measurable (prodIm (F := F)) := by unfold prodIm; fun_prop
  unfold siegelHeightAt; fun_prop

lemma cuspHoroball_conj_eq (P : PolarizationData F) (c : NarrowClassGroup F)
    {σ : GL (Fin 2) F} (hσ : σ ∈ GL2Plus F) (T : ℝ) :
    let Cσ : ℝ := (Algebra.norm ℚ (σ.det : F) : ℝ) /
      ((FractionalIdeal.absNorm (rowIdeal P c (σ.1 1 0) (σ.1 1 1)) : ℝ) ^ 2)
    0 < Cσ ∧ ∀ w : HilbertHalfSpace F,
      σ⁻¹ • w ∈ cuspHoroball P c (cuspOfBottomRow σ) T ↔ T * Cσ < prodIm w := by
  have hrow_ne : σ.1 1 0 ≠ 0 ∨ σ.1 1 1 ≠ 0 := by
    by_contra h0; push Not at h0
    exact σ.det.ne_zero (by rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h0.1, h0.2]; ring)
  have hrow_id_ne : rowIdeal P c (σ.1 1 0) (σ.1 1 1) ≠ 0 := by
    rcases hrow_ne with hx | hy
    · have hsub : FractionalIdeal.spanSingleton (𝓞 F)⁰ (σ.1 1 0) *
          (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) ≤ rowIdeal P c (σ.1 1 0) (σ.1 1 1) := le_sup_left
      exact fun h0 ↦ mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx)
        (periodIdeal P c).ne_zero (by rw [h0] at hsub; exact le_antisymm hsub bot_le)
    · have hsub : FractionalIdeal.spanSingleton (𝓞 F)⁰ (σ.1 1 1) ≤ rowIdeal P c (σ.1 1 0) (σ.1 1 1) := le_sup_right
      exact fun h0 ↦ FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy (by rw [h0] at hsub; exact le_antisymm hsub bot_le)
  have hnorm_pos : 0 < (FractionalIdeal.absNorm (rowIdeal P c (σ.1 1 0) (σ.1 1 1)) : ℝ) :=
    Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr hrow_id_ne)))
  have hdet_pos (τ : InfinitePlace F) : 0 < realEmb τ (σ.det : F) :=
    NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hσ) τ (IsTotallyReal.isReal τ)
  have hnorm_det_pos : 0 < (Algebra.norm ℚ (σ.det : F) : ℝ) := by
    rw [← prod_realEmb_eq_norm]; exact Finset.prod_pos fun τ _ ↦ hdet_pos τ
  set Cσ : ℝ := (Algebra.norm ℚ (σ.det : F) : ℝ) /
    ((FractionalIdeal.absNorm (rowIdeal P c (σ.1 1 0) (σ.1 1 1)) : ℝ) ^ 2)
  have hCσ : 0 < Cσ := div_pos hnorm_det_pos (sq_pos_of_pos hnorm_pos)
  refine ⟨hCσ, fun w ↦ ?_⟩
  have hterm (τ : InfinitePlace F) : (w τ).im = realEmb τ (σ.det : F) * ((σ⁻¹ • w) τ).im /
      Complex.normSq ((realEmb τ (σ.1 1 0) : ℂ) * ((σ⁻¹ • w) τ : ℂ) + (realEmb τ (σ.1 1 1) : ℂ)) := by
    conv_lhs => rw [show w = σ • (σ⁻¹ • w) from (smul_inv_smul σ w).symm]
    rw [HilbertModularForms.smul_apply, UpperHalfPlane.im_smul_eq_div_normSq,
      show ((toGLReal τ σ).det : ℝ) = realEmb τ (σ.det : F) from by simp [toGLReal, RingHom.map_det],
      abs_of_pos (hdet_pos τ)]; rfl
  have him_eq : prodIm w = (Algebra.norm ℚ (σ.det : F) : ℝ) * prodIm (σ⁻¹ • w) /
      ∏ τ : InfinitePlace F, Complex.normSq ((realEmb τ (σ.1 1 0) : ℂ) * ((σ⁻¹ • w) τ : ℂ) + (realEmb τ (σ.1 1 1) : ℂ)) := by
    simp only [prodIm, hterm, Finset.prod_div_distrib, Finset.prod_mul_distrib, prod_realEmb_eq_norm]
  have hheight : siegelHeightCusp P c (σ⁻¹ • w) (cuspOfBottomRow σ) = prodIm w / Cσ := by
    rw [cuspOfBottomRow, cuspOfRow, siegelHeightCusp_mk, siegelHeightAt, him_eq]
    dsimp only [Cσ]; field_simp [hnorm_pos.ne', hnorm_det_pos.ne']
  change T < siegelHeightCusp P c (σ⁻¹ • w) (cuspOfBottomRow σ) ↔ T * Cσ < prodIm w
  rw [hheight, lt_div_iff₀ hCσ]

omit [IsTotallyReal F] in
lemma pGamma_smul_out (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    (δ : Gamma P 𝔫 c) (y : GL2PlusQuot 𝔫) :
    ∃ a ∈ gl2CenterUnitsIn 𝔫, ((QuotientGroup.mk δ : projGamma P 𝔫 c) • y).out.1 = δ.1 * y.out.1 * δ.1⁻¹ * a := by
  have hconj_pos : δ.1 * y.out.1 * δ.1⁻¹ ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff]; simp only [map_mul, map_inv, mul_inv_cancel_comm]; exact mem_GL2Plus_iff.mp y.out.2
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F)) ⟨δ.1 * y.out.1 * δ.1⁻¹, hconj_pos⟩
  refine ⟨a.1.1, a.2, ?_⟩
  have h1 : (QuotientGroup.mk δ : projGamma P 𝔫 c) • y = QuotientGroup.mk ⟨δ.1 * y.out.1 * δ.1⁻¹, hconj_pos⟩ := by
    conv_lhs => rw [← QuotientGroup.out_eq' y]; exact Quotient.liftOn₂'_mk'' _ _ δ y.out
  rw [h1]; exact congrArg Subtype.val ha

lemma pGamma_smul_offDiag (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    {σ : GL (Fin 2) F} {q : projGamma P 𝔫 c} (hq : q ∈ MulAction.stabilizer (projGamma P 𝔫 c) (cuspOfBottomRow σ))
    {y : GL2PlusQuot 𝔫} (hy : (σ * y.out.1 * σ⁻¹).1 1 0 ≠ 0) : (σ * (q • y).out.1 * σ⁻¹).1 1 0 ≠ 0 := by
  intro h0; apply hy; obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨a, ha, hqy⟩ := pGamma_smul_out P 𝔫 c δ y; obtain ⟨⟨α, hα⟩, _⟩ := ha
  have hsc : σ * a * σ⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
    have : σ * a = a * σ := Units.ext (Matrix.ext fun i j ↦ by simp [← hα, Matrix.GeneralLinearGroup.coe_scalar, mul_comm])
    rw [this, mul_inv_cancel_right, ← hα]
  have ha_fix : a • cuspOfBottomRow σ = cuspOfBottomRow σ := by rw [cuspOfBottomRow_fixed_iff, hsc]; simp [Matrix.GeneralLinearGroup.coe_scalar]
  have hfix1 : ((QuotientGroup.mk δ : projGamma P 𝔫 c) • y).out.1 • cuspOfBottomRow σ = cuspOfBottomRow σ :=
    (cuspOfBottomRow_fixed_iff σ _).mpr h0
  have hδ_inv : δ.1⁻¹ • cuspOfBottomRow σ = cuspOfBottomRow σ := inv_smul_eq_iff.mpr hq.symm
  rw [hqy, mul_smul, ha_fix, mul_smul, mul_smul, hδ_inv] at hfix1
  exact (cuspOfBottomRow_fixed_iff σ y.out.1).mp (by
    calc y.out.1 • cuspOfBottomRow σ = δ.1⁻¹ • (δ.1 • (y.out.1 • cuspOfBottomRow σ)) := (inv_smul_smul _ _).symm
      _ = cuspOfBottomRow σ := by rw [hfix1, hδ_inv])

lemma pGamma_smul_bergmanDiag_eNorm (P : PolarizationData F) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) (c : NarrowClassGroup F)
    (q : projGamma P 𝔫 c) (y : GL2PlusQuot 𝔫) (z : HilbertHalfSpace F) :
    ‖bergmanDiag P k φ c (q • y).out.1 (q • z)‖ₑ = ‖bergmanDiag P k φ c y.out.1 z‖ₑ := by
  obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective q; obtain ⟨a, ha, hqy⟩ := pGamma_smul_out P 𝔫 c δ y
  have hconj_pos : δ.1 * y.out.1 * δ.1⁻¹ ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff]; simp only [map_mul, map_inv, mul_inv_cancel_comm]; exact mem_GL2Plus_iff.mp y.out.2
  rw [show (QuotientGroup.mk δ : projGamma P 𝔫 c) • z = δ.1 • z from rfl, hqy,
    bergmanDiag_mul_center_norm P k 𝔫 hφ c hconj_pos ha (δ.1 • z), bergmanDiag_conj_smul P k 𝔫 hφ c δ.2 y.out.2 z]

omit [IsTotallyReal F] in
lemma card_mod_mul_le {D' c' N₁' : 𝓞 F} (hD' : D' ≠ 0) (hc' : c' ≠ 0) (_hN₁' : N₁' ≠ 0) :
    let I := Ideal.span ({c' * N₁'} : Set (𝓞 F)); let J := Ideal.span ({c'} : Set (𝓞 F))
    let π : (𝓞 F ⧸ I) →+* (𝓞 F ⧸ J) := Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right c' N₁'))
    Nat.card {p : (𝓞 F ⧸ I) × (𝓞 F ⧸ I) // π p.1 * π p.2 = Ideal.Quotient.mk J D'} ≤
      (Ideal.absNorm (Ideal.span ({N₁'} : Set (𝓞 F)))) ^ 2 * Ideal.absNorm J * Ideal.absNorm (Ideal.span ({D'} : Set (𝓞 F))) := by
  intro I J π
  have hsurj : Function.Surjective π := Ideal.Quotient.factor_surjective (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right c' N₁'))
  let r : (𝓞 F ⧸ J) → (𝓞 F ⧸ I) := Function.surjInv hsurj; have hr : ∀ q, π (r q) = q := Function.surjInv_eq hsurj
  let e1 : (𝓞 F ⧸ I) ≃ (RingHom.ker π) × (𝓞 F ⧸ J) :=
    { toFun := fun x ↦ (⟨x - r (π x), by simp [RingHom.mem_ker, hr]⟩, π x)
      invFun := fun p ↦ p.1.1 + r p.2, left_inv := fun x ↦ sub_add_cancel _ _
      right_inv := fun ⟨⟨k, hk⟩, q⟩ ↦ by
        have hπ : π (k + r q) = q := by simp [show π k = 0 from hk, hr]
        exact Prod.ext (Subtype.ext (by simp [hπ])) hπ }
  have hNJ_ne : Ideal.absNorm J ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp hc')
  have hI_norm : Ideal.absNorm I = Ideal.absNorm J * Ideal.absNorm (Ideal.span ({N₁'} : Set (𝓞 F))) := by
    rw [show I = J * Ideal.span ({N₁'} : Set (𝓞 F)) from (Ideal.span_singleton_mul_span_singleton c' N₁').symm, map_mul]
  have hcard_e1 : Ideal.absNorm I = Nat.card (RingHom.ker π) * Ideal.absNorm J := by
    rw [Ideal.absNorm_eq_natCard I, Ideal.absNorm_eq_natCard J, Nat.card_congr e1, Nat.card_prod]
  have hker_card : Nat.card (RingHom.ker π) = Ideal.absNorm (Ideal.span ({N₁'} : Set (𝓞 F))) := by
    rw [hI_norm, mul_comm (Ideal.absNorm J)] at hcard_e1
    exact Nat.mul_right_cancel (Nat.pos_of_ne_zero hNJ_ne) hcard_e1.symm
  let e2 : {p : (𝓞 F ⧸ I) × (𝓞 F ⧸ I) // π p.1 * π p.2 = Ideal.Quotient.mk J D'} ≃
      (RingHom.ker π × RingHom.ker π) × {q : (𝓞 F ⧸ J) × (𝓞 F ⧸ J) // q.1 * q.2 = Ideal.Quotient.mk J D'} :=
    { toFun := fun p ↦ (((e1 p.1.1).1, (e1 p.1.2).1), ⟨(π p.1.1, π p.1.2), p.2⟩)
      invFun := fun p ↦ ⟨(e1.symm (p.1.1, p.2.1.1), e1.symm (p.1.2, p.2.1.2)), by
        have h1 : π (e1.symm (p.1.1, p.2.1.1)) = p.2.1.1 := by simp [e1, hr, show π p.1.1.1 = 0 from p.1.1.2]
        have h2 : π (e1.symm (p.1.2, p.2.1.2)) = p.2.1.2 := by simp [e1, hr, show π p.1.2.1 = 0 from p.1.2.2]
        rw [h1, h2]; exact p.2.2⟩
      left_inv := fun ⟨⟨x, y⟩, _⟩ ↦ Subtype.ext (Prod.ext (e1.left_inv x) (e1.left_inv y))
      right_inv := fun ⟨⟨k₁, k₂⟩, ⟨⟨q₁, q₂⟩, _⟩⟩ ↦ by ext <;> simp [e1, hr, show π k₁.1 = 0 from k₁.2, show π k₂.1 = 0 from k₂.2] }
  rw [Nat.card_congr e2, Nat.card_prod, Nat.card_prod, hker_card, ← sq, mul_assoc]
  exact Nat.mul_le_mul_left _ (card_mul_eq_mod_ideal_le hD' hc')

lemma exists_intBasisReal (N₁ : ℕ) (hN₁ : 0 < N₁) :
    ∃ (b : Module.Basis (InfinitePlace F) ℝ (InfinitePlace F → ℝ)) (toZ : 𝓞 F → (InfinitePlace F → ℤ)),
      Function.Injective toZ ∧
      ∀ m : 𝓞 F, (fun τ ↦ realEmb τ ((N₁ : F) * (m : F))) = ∑ i : InfinitePlace F, (toZ m i : ℝ) • b i := by
  let _ := ‹NumberField.IsTotallyReal F›
  have hempty : ∀ w : {w : InfinitePlace F // w.IsComplex}, False :=
    fun w ↦ (InfinitePlace.not_isReal_iff_isComplex.mpr w.2) (NumberField.IsTotallyReal.isReal w.1)
  let eR : (InfinitePlace F → ℝ) ≃L[ℝ] NumberField.mixedEmbedding.mixedSpace F :=
    { toFun := fun f ↦ (fun w ↦ f w.1, 0), invFun := fun x w ↦ x.1 ⟨w, NumberField.IsTotallyReal.isReal w⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Prod.ext rfl (funext fun w ↦ (hempty w).elim)
      map_add' := fun _ _ ↦ Prod.ext rfl (funext fun w ↦ (hempty w).elim)
      map_smul' := fun _ _ ↦ Prod.ext rfl (funext fun w ↦ (hempty w).elim)
      continuous_toFun := (continuous_pi fun w ↦ continuous_apply w.1).prodMk continuous_const
      continuous_invFun := continuous_pi fun w ↦ (continuous_apply _).comp continuous_fst }
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
  let bF : Module.Basis ι ℝ (InfinitePlace F → ℝ) := (NumberField.mixedEmbedding.latticeBasis F).map eR.symm.toLinearEquiv
  have hcard_ι : Fintype.card ι = Fintype.card (InfinitePlace F) := by rw [← Module.finrank_eq_card_basis bF, Module.finrank_fintype_fun_eq_card]
  let e : InfinitePlace F ≃ ι := Fintype.equivOfCardEq hcard_ι.symm
  let b₀ : Module.Basis (InfinitePlace F) ℝ (InfinitePlace F → ℝ) := bF.reindex e.symm
  let b : Module.Basis (InfinitePlace F) ℝ (InfinitePlace F → ℝ) :=
    b₀.map (DistribMulAction.toLinearEquiv ℝ (InfinitePlace F → ℝ) (Units.mk0 (N₁ : ℝ) (Nat.cast_ne_zero.mpr hN₁.ne')))
  let toZ (m : 𝓞 F) (i : InfinitePlace F) : ℤ := ⌊b₀.repr (fun τ ↦ realEmb τ (m : F)) i⌋
  have hspan (m : 𝓞 F) (i : InfinitePlace F) : b₀.repr (fun τ ↦ realEmb τ (m : F)) i = (toZ m i : ℝ) := by
    have hz_eq : (fun τ ↦ realEmb τ (m : F)) = eR.symm (NumberField.mixedEmbedding F (m : F)) := by
      ext τ; change realEmb τ (m : F) = (NumberField.mixedEmbedding F (m : F)).1 ⟨τ, NumberField.IsTotallyReal.isReal τ⟩
      rw [NumberField.mixedEmbedding.mixedEmbedding_apply_isReal]; rfl
    have hmem : NumberField.mixedEmbedding F (m : F) ∈ Submodule.span ℤ (Set.range (NumberField.mixedEmbedding.latticeBasis F)) := by
      rw [NumberField.mixedEmbedding.mem_span_latticeBasis]; exact ⟨m, rfl⟩
    obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
    have hv' : (fun τ ↦ realEmb τ (m : F)) = ∑ k, (v k : ℝ) • bF k := by
      rw [hz_eq, ← hv, map_sum]; simp_rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]; rfl
    have hcoord : b₀.repr (fun τ ↦ realEmb τ (m : F)) i = (v (e i) : ℝ) := by
      rw [hv', ← e.sum_comp (fun k ↦ (v k : ℝ) • bF k), map_sum]; simp [b₀, Finsupp.single_apply]
    dsimp only [toZ]; rw [hcoord, Int.floor_intCast]
  refine ⟨b, toZ, fun m₁ m₂ h ↦ ?_, fun m ↦ ?_⟩
  · have h_eq : b₀.repr (fun τ ↦ realEmb τ (m₁ : F)) = b₀.repr (fun τ ↦ realEmb τ (m₂ : F)) :=
      Finsupp.ext fun i ↦ by rw [hspan m₁ i, hspan m₂ i, congrArg (Int.cast : ℤ → ℝ) (congrFun h i)]
    exact Subtype.ext ((realEmb (Classical.arbitrary (InfinitePlace F))).injective (congrFun (b₀.repr.injective h_eq) _))
  · have hm : (fun τ ↦ realEmb τ (m : F)) = ∑ i, (toZ m i : ℝ) • b₀ i := by
      conv_lhs => rw [← b₀.sum_repr (fun τ ↦ realEmb τ (m : F))]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hspan m i]
    ext τ; change realEmb τ ((N₁ : F) * (m : F)) = (∑ i, (toZ m i : ℝ) • b i) τ
    rw [map_mul, map_natCast, congrFun hm τ, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [b, Module.Basis.map_apply, DistribMulAction.toLinearEquiv_apply]; ring

lemma lintegral_cosh_tail_le (τ₀ : InfinitePlace F) {p ε cW : ℝ}
    (hp : (1 : ℝ) / 2 ≤ p) (hε0 : 0 < ε) (hεp : ε < p) (hcW0 : 0 < cW) (hcW1 : cW ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, cW ≤ Real.exp a →
      ∫⁻ t in {t : InfinitePlace F → ℝ | a < ∑ τ, t τ},
        ENNReal.ofReal (Real.exp (-∑ τ, t τ) * ∏ τ : InfinitePlace F, ((Real.exp (t τ)) ^ 2 + 1) ^ (-p)) ∂volume ≤
        ENNReal.ofReal (C * (Real.exp a) ^ (-(2 * p + 1 - ε))) := by
  let g := Fintype.card (InfinitePlace F); have hg_pos : 0 < (g : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hα : 0 < 2 * p + 1 - ε := by linarith
  let I₀ := ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(2 * p + 1 - ε) * u)) ∂volume
  have hI₀_lt : I₀ < ⊤ := lintegral_exp_neg_Ioi_lt_top hα 0
  obtain ⟨C_hyp, hC_hyp0, hC_hyp⟩ := lintegral_cosh_hyperplane_le τ₀ hp hε0 hεp
  refine ⟨cW ^ (-ε) * C_hyp * (I₀.toReal + 1), by positivity, fun {a} ha ↦ ?_⟩
  let S_a : Set (InfinitePlace F → ℝ) := {t | a < ∑ τ, t τ}
  have hS_a : MeasurableSet S_a := measurableSet_lt measurable_const (Finset.measurable_sum _ fun τ _ ↦ measurable_pi_apply τ)
  let f : (InfinitePlace F → ℝ) → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (-∑ τ, t τ) * ∏ τ, ((Real.exp (t τ)) ^ 2 + 1) ^ (-p))
  have hf_meas : Measurable f := by
    have _ (τ : InfinitePlace F) : Measurable fun t : InfinitePlace F → ℝ ↦ ((Real.exp (t τ)) ^ 2 + 1) ^ (-p) := by fun_prop
    exact Measurable.ennreal_ofReal ((Real.measurable_exp.comp (Finset.measurable_sum _ fun τ _ ↦ measurable_pi_apply τ).neg).mul (by fun_prop))
  rw [← lintegral_indicator hS_a f, lintegral_hyperplaneParam τ₀ (hf_meas.indicator hS_a)]
  have hsum_hp (w : ℝ) (s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ) : ∑ τ : InfinitePlace F, hyperplaneParam τ₀ (w, s) τ = w := by
    simp only [hyperplaneParam, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h0 : ∑ τ : InfinitePlace F, extZeroSum τ₀ s τ = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ τ₀)]
      have heq : ∑ τ ∈ Finset.univ.erase τ₀, extZeroSum τ₀ s τ = ∑ σ : {τ : InfinitePlace F // τ ≠ τ₀}, s σ :=
        Finset.sum_bij (fun τ hτ ↦ ⟨τ, (Finset.mem_erase.mp hτ).1⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun σ _ ↦ ⟨σ.1, Finset.mem_erase.mpr ⟨σ.2, Finset.mem_univ _⟩, rfl⟩)
          (fun τ hτ ↦ by simp [extZeroSum, (Finset.mem_erase.mp hτ).1])
      rw [heq]; simp [extZeroSum]
    rw [h0, add_zero]; change (g : ℝ) * (w / (g : ℝ)) = w; field_simp [hg_pos.ne']
  have hexp_hp (w : ℝ) (s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ) (τ : InfinitePlace F) :
      Real.exp (hyperplaneParam τ₀ (w, s) τ) = (Real.exp w) ^ (1 / (g : ℝ)) * Real.exp (extZeroSum τ₀ s τ) := by
    dsimp only [hyperplaneParam]; rw [Real.exp_add, show w / (g : ℝ) = w * (1 / (g : ℝ)) by ring,
      Real.exp_mul, Real.rpow_def_of_pos (Real.exp_pos w), Real.log_exp, mul_comm w]
  have hw_eq : (∫⁻ w : ℝ, ∫⁻ s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ, S_a.indicator f (hyperplaneParam τ₀ (w, s)) ∂volume ∂volume) =
      ∫⁻ w in Set.Ioi a, ∫⁻ s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ, ENNReal.ofReal (Real.exp (-w)) * ENNReal.ofReal (∏ τ,
        (((Real.exp w) ^ (1 / (g : ℝ)) * Real.exp (extZeroSum τ₀ s τ)) ^ 2 + 1) ^ (-p)) ∂volume ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioi]; refine lintegral_congr fun w ↦ ?_
    by_cases hw : a < w
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hw)]; refine lintegral_congr fun s ↦ ?_
      rw [Set.indicator_of_mem (by simpa [S_a, hsum_hp] using hw)]; dsimp only [f]
      rw [hsum_hp, ENNReal.ofReal_mul (Real.exp_pos _).le]; simp_rw [hexp_hp]
    · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hw)]
      simp [Set.indicator_of_notMem (by simpa [S_a, hsum_hp] using hw : hyperplaneParam τ₀ (w, _) ∉ S_a)]
  rw [hw_eq]
  have h_ez_cont : Continuous fun s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ ↦ extZeroSum τ₀ s :=
    continuous_pi fun τ ↦ by dsimp [extZeroSum]; split_ifs <;> fun_prop
  have hm_prod (W : ℝ) : Measurable fun s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ ↦
      ENNReal.ofReal (∏ τ, ((W ^ (1 / (g : ℝ)) * Real.exp (extZeroSum τ₀ s τ)) ^ 2 + 1) ^ (-p)) := by
    have _ (τ : InfinitePlace F) : Continuous fun s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ ↦
        ((W ^ (1 / (g : ℝ)) * Real.exp ((extZeroSum τ₀ s) τ)) ^ 2 + 1) ^ (-p) :=
      ((continuous_const.mul (Real.continuous_exp.comp ((continuous_apply τ).comp h_ez_cont))).pow 2 |>.add
        continuous_const).rpow_const (fun _ ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) one_pos).ne')
    exact (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun s ↦
      ∏ τ, ((W ^ (1 / (g : ℝ)) * Real.exp (extZeroSum τ₀ s τ)) ^ 2 + 1) ^ (-p))).measurable
  have hs_le (w : ℝ) (hw : w ∈ Set.Ioi a) :
      (∫⁻ s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ, ENNReal.ofReal (Real.exp (-w)) * ENNReal.ofReal (∏ τ,
        (((Real.exp w) ^ (1 / (g : ℝ)) * Real.exp (extZeroSum τ₀ s τ)) ^ 2 + 1) ^ (-p)) ∂volume) ≤
      ENNReal.ofReal (cW ^ (-ε) * C_hyp * Real.exp (-(2 * p + 1 - ε) * w)) := by
    let W := Real.exp w; let W' := W / cW
    have hW' : 1 ≤ W' := (one_le_div hcW0).mpr (ha.trans (Real.exp_le_exp.mpr hw.le))
    have hcW_pow : (cW ^ (1 / (g : ℝ))) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (Real.rpow_le_one hcW0.le hcW1 (by positivity))
    have hpt (s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ) :
        ∏ τ, ((W ^ (1 / (g : ℝ)) * Real.exp (extZeroSum τ₀ s τ)) ^ 2 + 1) ^ (-p) ≤
          cW ^ (-2 * p) * ∏ τ, ((W' ^ (1 / (g : ℝ)) * Real.exp (extZeroSum τ₀ s τ)) ^ 2 + 1) ^ (-p) := by
      have hfac (τ : InfinitePlace F) : ((W ^ (1 / (g : ℝ)) * Real.exp (extZeroSum τ₀ s τ)) ^ 2 + 1) ^ (-p) ≤
          (cW ^ (1 / (g : ℝ))) ^ (-2 * p) * ((W' ^ (1 / (g : ℝ)) * Real.exp (extZeroSum τ₀ s τ)) ^ 2 + 1) ^ (-p) := by
        let u := W' ^ (1 / (g : ℝ)) * Real.exp (extZeroSum τ₀ s τ)
        have hW_eq : W ^ (1 / (g : ℝ)) * Real.exp (extZeroSum τ₀ s τ) = cW ^ (1 / (g : ℝ)) * u := by
          rw [show W = cW * W' by simp [W', mul_div_cancel₀ _ hcW0.ne'], Real.mul_rpow hcW0.le (by positivity), mul_assoc]
        have hlow : (cW ^ (1 / (g : ℝ))) ^ 2 * (u ^ 2 + 1) ≤ (cW ^ (1 / (g : ℝ)) * u) ^ 2 + 1 := by rw [mul_add, mul_one, mul_pow]; nlinarith [sq_nonneg u]
        calc ((W ^ (1 / (g : ℝ)) * Real.exp (extZeroSum τ₀ s τ)) ^ 2 + 1) ^ (-p)
            ≤ ((cW ^ (1 / (g : ℝ))) ^ 2 * (u ^ 2 + 1)) ^ (-p) := by rw [hW_eq]; exact Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)
          _ = (cW ^ (1 / (g : ℝ))) ^ (-2 * p) * (u ^ 2 + 1) ^ (-p) := by
              rw [Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat]; ring_nf
      calc ∏ τ, ((W ^ (1 / (g : ℝ)) * Real.exp (extZeroSum τ₀ s τ)) ^ 2 + 1) ^ (-p)
          ≤ ∏ τ, (cW ^ (1 / (g : ℝ))) ^ (-2 * p) * ((W' ^ (1 / (g : ℝ)) * Real.exp (extZeroSum τ₀ s τ)) ^ 2 + 1) ^ (-p) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun τ _ ↦ hfac τ
        _ = cW ^ (-2 * p) * ∏ τ, ((W' ^ (1 / (g : ℝ)) * Real.exp (extZeroSum τ₀ s τ)) ^ 2 + 1) ^ (-p) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast,
              ← Real.rpow_mul (by positivity), ← Real.rpow_mul hcW0.le]; congr 2; dsimp only [g]; field_simp [hg_pos.ne']
    calc (∫⁻ s, ENNReal.ofReal (Real.exp (-w)) * ENNReal.ofReal (∏ τ, ((W ^ (1 / (g : ℝ)) * Real.exp (extZeroSum τ₀ s τ)) ^ 2 + 1) ^ (-p)) ∂volume)
        = ENNReal.ofReal (Real.exp (-w)) * ∫⁻ s, ENNReal.ofReal (∏ τ, ((W ^ (1 / (g : ℝ)) * Real.exp (extZeroSum τ₀ s τ)) ^ 2 + 1) ^ (-p)) ∂volume :=
          lintegral_const_mul _ (hm_prod W)
      _ ≤ ENNReal.ofReal (Real.exp (-w)) * (ENNReal.ofReal (cW ^ (-2 * p)) *
            ∫⁻ s, ENNReal.ofReal (∏ τ, ((W' ^ (1 / (g : ℝ)) * Real.exp (extZeroSum τ₀ s τ)) ^ 2 + 1) ^ (-p)) ∂volume) := by
          gcongr; rw [← lintegral_const_mul _ (hm_prod W')]
          exact lintegral_mono fun s ↦ by rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (hpt s)
      _ ≤ ENNReal.ofReal (Real.exp (-w)) * (ENNReal.ofReal (cW ^ (-2 * p)) * ENNReal.ofReal (C_hyp * W' ^ (-(2 * p - ε)))) := by
          gcongr; exact hC_hyp W' hW'
      _ = ENNReal.ofReal (cW ^ (-ε) * C_hyp * Real.exp (-(2 * p + 1 - ε) * w)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1
          have hW'pow : W' ^ (-(2 * p - ε)) = cW ^ (2 * p - ε) * W ^ (-(2 * p - ε)) := by
            rw [show W' = W * cW⁻¹ from rfl, Real.mul_rpow (Real.exp_pos w).le (by positivity),
              Real.inv_rpow hcW0.le, ← Real.rpow_neg hcW0.le, neg_neg, mul_comm]
          have hWpow : W ^ (-(2 * p - ε)) * Real.exp (-w) = Real.exp (-(2 * p + 1 - ε) * w) := by
            rw [show W = Real.exp w from rfl, Real.rpow_def_of_pos (Real.exp_pos w), Real.log_exp, ← Real.exp_add]; congr 1; ring
          calc Real.exp (-w) * (cW ^ (-2 * p) * (C_hyp * W' ^ (-(2 * p - ε))))
              = (cW ^ (-2 * p) * cW ^ (2 * p - ε)) * C_hyp * (W ^ (-(2 * p - ε)) * Real.exp (-w)) := by rw [hW'pow]; ring
            _ = cW ^ (-ε) * C_hyp * Real.exp (-(2 * p + 1 - ε) * w) := by rw [← Real.rpow_add hcW0, hWpow]; congr 3; ring
  calc ∫⁻ w in Set.Ioi a, ∫⁻ s, ENNReal.ofReal (Real.exp (-w)) * ENNReal.ofReal (∏ τ,
        (((Real.exp w) ^ (1 / (g : ℝ)) * Real.exp (extZeroSum τ₀ s τ)) ^ 2 + 1) ^ (-p)) ∂volume ∂volume
      ≤ ∫⁻ w in Set.Ioi a, ENNReal.ofReal (cW ^ (-ε) * C_hyp * Real.exp (-(2 * p + 1 - ε) * w)) ∂volume :=
        setLIntegral_mono' measurableSet_Ioi hs_le
    _ = ENNReal.ofReal (cW ^ (-ε) * C_hyp) * ∫⁻ w in Set.Ioi a, ENNReal.ofReal (Real.exp (-(2 * p + 1 - ε) * w)) ∂volume := by
        simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ cW ^ (-ε) * C_hyp)]
        exact lintegral_const_mul _ (Measurable.ennreal_ofReal (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
    _ = ENNReal.ofReal (cW ^ (-ε) * C_hyp) * (ENNReal.ofReal (Real.exp (-(2 * p + 1 - ε) * a)) * ENNReal.ofReal I₀.toReal) := by
        rw [ENNReal.ofReal_toReal hI₀_lt.ne]; congr 1
        have hmp := (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) a).setLIntegral_comp_preimage_emb
          (MeasurableEquiv.addLeft a).measurableEmbedding (fun w : ℝ ↦ ENNReal.ofReal (Real.exp (-(2 * p + 1 - ε) * w))) (Set.Ioi a)
        rw [show (fun x ↦ a + x) ⁻¹' Set.Ioi a = Set.Ioi (0 : ℝ) by ext u; simp] at hmp
        rw [← hmp]; change ∫⁻ u in Set.Ioi 0, ENNReal.ofReal (Real.exp (-(2 * p + 1 - ε) * (a + u))) ∂volume = _
        simp_rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact lintegral_const_mul _ (Measurable.ennreal_ofReal (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
    _ ≤ ENNReal.ofReal (cW ^ (-ε) * C_hyp * (I₀.toReal + 1) * (Real.exp a) ^ (-(2 * p + 1 - ε))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_def_of_pos (Real.exp_pos a), Real.log_exp, mul_comm a]
        calc cW ^ (-ε) * C_hyp * (Real.exp (-(2 * p + 1 - ε) * a) * I₀.toReal)
            ≤ cW ^ (-ε) * C_hyp * (Real.exp (-(2 * p + 1 - ε) * a) * (I₀.toReal + 1)) := by gcongr; linarith
          _ = cW ^ (-ε) * C_hyp * (I₀.toReal + 1) * Real.exp (-(2 * p + 1 - ε) * a) := by ring


end Lib.HilbertGalois
