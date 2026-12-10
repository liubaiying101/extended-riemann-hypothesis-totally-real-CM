module

public import Lib.HilbertGalois.Quaternion.QuadTwistedHypDiagAux
import Lib.HilbertGalois.Quaternion.GL2CuspHoroballSetup
import Lib.HilbertGalois.Quaternion.GL2HyperbolicSetup
import Lib.HilbertGalois.Quaternion.QuadTwistedCuspHoroballInt
import Lib.HilbertGalois.Quaternion.QuadTwistedKernelSplit
import Lib.HilbertGalois.Quaternion.QuadTwistedTruncBounds
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.HilbertModularForms.Petersson.FiniteVolume
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField

/-!
# Global `L¹` integrability of twisted mixed hyperbolic orbits on `hilbertQuotMeasure`

* `lintegral_quadTwisted_mixed_quotMeasure_lt_top`: combines the compact `siegelTruncSet` bound
  (`quadTwistedTerm_norm_bound_siegelTruncSet`), finite cusp orbits (`finite_cuspOrbits`), and
  `lintegral_quadTwisted_cuspHoroball_offDiag_lt_top` to prove global `L¹` integrability of the
  `IsQuadTwistedMixed` twisted Bergman sum on `hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ} [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)]

/-- Global `L¹` integrability of the `IsQuadTwistedMixed` twisted Bergman norm sum over
`hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c`. -/
theorem lintegral_quadTwisted_mixed_quotMeasure_lt_top
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) {k : ℕ} (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ)
    (c : NarrowClassGroup (quadExtField F d)) :
    ∫⁻ z, (∑' y : {y : QuadTwistedQuot F d 𝔫 // IsQuadTwistedMixed F d (QuadTwistedQuot.out F y).1},
      ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 z‖ₑ)
      ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) < ⊤ := by
  let F₀ := quadExtField F d
  let 𝔫₀ := quadExtLevel F d 𝔫
  have : Countable F₀ := Function.Injective.countable (Module.Free.chooseBasis ℚ F₀).equivFun.injective
  have : Countable (P1Cusp F₀) := Function.Surjective.countable Quotient.mk''_surjective
  let T₀ : ℝ := (FractionalIdeal.absNorm (periodIdeal P₀ c : FractionalIdeal (𝓞 F₀)⁰ F₀) : ℝ) + 1
  have hT₀ : (FractionalIdeal.absNorm (periodIdeal P₀ c : FractionalIdeal (𝓞 F₀)⁰ F₀) : ℝ) < T₀ :=
    lt_add_one _
  let F_sum : HilbertHalfSpace F₀ → ℝ≥0∞ := fun z ↦
    ∑' y : {y : QuadTwistedQuot F d 𝔫 // IsQuadTwistedMixed F d (QuadTwistedQuot.out F y).1},
      ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 z‖ₑ
  have hF_meas : Measurable F_sum :=
    Measurable.tsum fun y ↦ quadTwistedTerm_measurable_QTCU F P₀ k φ c (QuadTwistedQuot.out F y.1).1
  have hF_inv (δ : projGamma P₀ 𝔫₀ c) (z : HilbertHalfSpace F₀) : F_sum (δ • z) = F_sum z := by
    let e : {y : QuadTwistedQuot F d 𝔫 // IsQuadTwistedMixed F d (QuadTwistedQuot.out F y).1} ≃
        {y : QuadTwistedQuot F d 𝔫 // IsQuadTwistedMixed F d (QuadTwistedQuot.out F y).1} :=
      { toFun := fun y ↦ ⟨δ • y.1, (isQuadTwistedMixed_out_smul_iff F h2 hσ P₀ 𝔫 c δ y.1).mpr y.2⟩
        invFun := fun y ↦ ⟨δ⁻¹ • y.1, by
          have h := (isQuadTwistedMixed_out_smul_iff F h2 hσ P₀ 𝔫 c δ (δ⁻¹ • y.1))
          rw [smul_inv_smul] at h; exact h.mp y.2⟩
        left_inv := fun y ↦ Subtype.ext (inv_smul_smul δ y.1)
        right_inv := fun y ↦ Subtype.ext (smul_inv_smul δ y.1) }
    dsimp only [F_sum]
    rw [← e.tsum_eq]
    refine tsum_congr fun y ↦ ?_
    change ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F (δ • y.1)).1 (δ • z)‖ₑ =
      ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 z‖ₑ
    rw [quadTwistedTerm_out_smul F hσ P₀ 𝔫 hZ₀ hφ c δ y.1 z]
  have hcusp_meas (κ : P1Cusp F₀) : MeasurableSet (cuspHoroball P₀ c κ T₀) :=
    measurableSet_cuspHoroball P₀ c κ T₀
  let g : P1Cusp F₀ → HilbertHalfSpace F₀ → ℝ≥0∞ :=
    fun κ z ↦ (cuspHoroball P₀ c κ T₀).indicator F_sum z
  have hg_meas (κ : P1Cusp F₀) : Measurable (g κ) := hF_meas.indicator (hcusp_meas κ)
  have hg_inv (δ : projGamma P₀ 𝔫₀ c) (κ : P1Cusp F₀) (z : HilbertHalfSpace F₀) :
      g (δ • κ) (δ • z) = g κ z := by
    have hmem : δ • z ∈ cuspHoroball P₀ c (δ • κ) T₀ ↔ z ∈ cuspHoroball P₀ c κ T₀ := by
      induction δ using QuotientGroup.induction_on with
      | H δ₀ =>
        change T₀ < siegelHeightCusp P₀ c (δ₀.1 • z) (δ₀.1 • κ) ↔ T₀ < siegelHeightCusp P₀ c z κ
        rw [siegelHeightCusp_smul P₀ 𝔫₀ c δ₀.2 z κ]
    dsimp only [g]
    by_cases hz : z ∈ cuspHoroball P₀ c κ T₀
    · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz, hF_inv]
    · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz]
  have hcov (z : HilbertHalfSpace F₀) :
      F_sum z ≤ (siegelTruncSet P₀ c T₀).indicator F_sum z + ∑' κ : P1Cusp F₀, g κ z := by
    by_cases hz : z ∈ siegelTruncSet P₀ c T₀
    · rw [Set.indicator_of_mem hz]; exact le_self_add
    · change ¬ ∀ x y : F₀, x ≠ 0 ∨ y ≠ 0 → siegelHeightAt P₀ c z x y ≤ T₀ at hz
      push Not at hz
      obtain ⟨x, y, hxy, hlt⟩ := hz
      let κ : P1Cusp F₀ := Quotient.mk (p1CuspSetoid F₀) ⟨(x, y), hxy⟩
      have hzκ : z ∈ cuspHoroball P₀ c κ T₀ := by
        change T₀ < siegelHeightCusp P₀ c z κ; rwa [siegelHeightCusp_mk]
      exact (le_trans (le_of_eq (Set.indicator_of_mem hzκ F_sum).symm)
        (le_tsum (f := fun κ' : P1Cusp F₀ ↦ g κ' z) κ)).trans le_add_self
  have h_trunc :
      ∫⁻ z, (siegelTruncSet P₀ c T₀).indicator F_sum z ∂(hilbertQuotMeasure P₀ 𝔫₀ c) < ⊤ := by
    have : IsFiniteMeasure (hilbertQuotMeasure P₀ 𝔫₀ c) :=
      isFiniteMeasure_quotMeasureAt
        (isOpen_level1 F₀ (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫₀.2))
        (isCompact_level1 F₀ 𝔫₀.1) (componentRep P₀ c)
    obtain ⟨M, _, hM⟩ := quadTwistedTerm_norm_bound_siegelTruncSet F hσ P₀ hk 𝔫 hZ₀ hφ c T₀
    have hpt : ∀ z, (siegelTruncSet P₀ c T₀).indicator F_sum z ≤ ENNReal.ofReal M := fun z ↦ by
      by_cases hz : z ∈ siegelTruncSet P₀ c T₀
      · rw [Set.indicator_of_mem hz]
        have h1 : F_sum z ≤ ∑' y : QuadTwistedQuot F d 𝔫,
            ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z‖ₑ := by
          dsimp only [F_sum]
          exact tsum_comp_le_tsum_of_injective Subtype.coe_injective
            (fun y : QuadTwistedQuot F d 𝔫 ↦
              ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z‖ₑ)
        obtain ⟨hγ₀, _, hu, hh⟩ :=
          twistGamma_spec P₀ 𝔫₀ (quadSigmaGL2Adele F d (componentRep P₀ c))
        have hsumm : Summable fun y : QuadTwistedQuot F d 𝔫 ↦
            ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z‖ := by
          refine ((summable_bergmanTranslateTerm_norm P₀ hk 𝔫₀ hZ₀ hφ c _ hγ₀ hu hh
            (quadSigmaHalfSpace F d z) z).mul_right ((prodIm z) ^ k)).congr fun y ↦ ?_
          change ‖bergmanTranslateTerm _ _ _ _ _ _ _ (QuadTwistedQuot.out F y).1‖ * _ =
            ‖bergmanTranslateTerm _ _ _ _ _ _ _ (QuadTwistedQuot.out F y).1 *
              ((prodIm z : ℝ) : ℂ) ^ k‖
          have hpos : 0 < prodIm z := prod_im_pos z
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        have h2 : (∑' y : QuadTwistedQuot F d 𝔫,
            ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z‖ₑ) ≤ ENNReal.ofReal M := by
          simp_rw [← ofReal_norm]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsumm]
          exact ENNReal.ofReal_le_ofReal (hM z hz)
        exact h1.trans h2
      · rw [Set.indicator_of_notMem hz]; exact zero_le
    calc ∫⁻ z, (siegelTruncSet P₀ c T₀).indicator F_sum z ∂(hilbertQuotMeasure P₀ 𝔫₀ c)
        ≤ ∫⁻ _z, ENNReal.ofReal M ∂(hilbertQuotMeasure P₀ 𝔫₀ c) := lintegral_mono hpt
      _ = ENNReal.ofReal M * hilbertQuotMeasure P₀ 𝔫₀ c Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  let Ω := MulAction.orbitRel.Quotient (projGamma P₀ 𝔫₀ c) (P1Cusp F₀)
  have hfinΩ : Finite Ω := finite_cuspOrbits P₀ 𝔫₀ c
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let eOrb : (Σ o : Ω, MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out) ≃ P1Cusp F₀ :=
    orbitSigmaEquiv (projGamma P₀ 𝔫₀ c) (P1Cusp F₀)
  have h_cusps : ∫⁻ z, (∑' κ : P1Cusp F₀, g κ z) ∂(hilbertQuotMeasure P₀ 𝔫₀ c) < ⊤ := by
    have hsplit : (fun z ↦ ∑' κ : P1Cusp F₀, g κ z) =
        fun z ↦ ∑ o : Ω, ∑' w : MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out, g w.1 z :=
      funext fun z ↦ by rw [← eOrb.tsum_eq, tsum_sigma', tsum_fintype]; rfl
    have h_orbit_lt (o : Ω) :
        ∫⁻ z, (∑' w : MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out, g w.1 z)
          ∂(hilbertQuotMeasure P₀ 𝔫₀ c) < ⊤ := by
      rw [lintegral_projGamma_orbit_eq_stabilizer P₀ 𝔫₀ c hg_meas hg_inv o.out]
      let v := o.out.out
      have hσ_ex : ∃ σ_κ : GL (Fin 2) F₀, σ_κ ∈ GL2Plus F₀ ∧ cuspOfBottomRow σ_κ = o.out := by
        obtain ⟨σ_κ, hdet, h10, h11⟩ :
            ∃ σ_κ : GL (Fin 2) F₀, σ_κ.det = 1 ∧ σ_κ.1 1 0 = v.1.1 ∧ σ_κ.1 1 1 = v.1.2 := by
          rcases v.2 with hx | hy
          · exact ⟨Matrix.GeneralLinearGroup.mk'' !![0, -v.1.1⁻¹; v.1.1, v.1.2]
              (by simp [Matrix.det_fin_two, hx]), Units.ext (by simp [Matrix.det_fin_two, hx]),
              by simp, by simp⟩
          · exact ⟨Matrix.GeneralLinearGroup.mk'' !![v.1.2⁻¹, 0; v.1.1, v.1.2]
              (by simp [Matrix.det_fin_two, hy]), Units.ext (by simp [Matrix.det_fin_two, hy]),
              by simp, by simp⟩
        refine ⟨σ_κ, by rw [mem_GL2Plus_iff, hdet, Units.val_one]; exact NumberField.isTotallyPositive_one, ?_⟩
        change Quotient.mk (p1CuspSetoid F₀) ⟨(σ_κ.1 1 0, σ_κ.1 1 1), _⟩ = o.out
        rw [← Quotient.out_eq o.out]
        exact Quotient.sound (by change σ_κ.1 1 0 * v.1.2 = v.1.1 * σ_κ.1 1 1; rw [h10, h11])
      obtain ⟨σ_κ, hσ_κ, hκ⟩ := hσ_ex
      rw [← hκ]
      have hbound :
          ∫⁻ z, g (cuspOfBottomRow σ_κ) z
            ∂(quotMeasureSubgroup P₀ 𝔫₀ c
                (MulAction.stabilizer (projGamma P₀ 𝔫₀ c) (cuspOfBottomRow σ_κ))) ≤
          ∫⁻ z in cuspHoroball P₀ c (cuspOfBottomRow σ_κ) T₀,
            (∑' y : QuadTwistedOffDiag F d 𝔫 σ_κ,
              ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 z‖ₑ)
            ∂(quotMeasureSubgroup P₀ 𝔫₀ c
                (MulAction.stabilizer (projGamma P₀ 𝔫₀ c) (cuspOfBottomRow σ_κ))) := by
        rw [← lintegral_indicator (hcusp_meas (cuspOfBottomRow σ_κ))]
        refine lintegral_mono fun z ↦ ?_
        dsimp only [g, F_sum]
        by_cases hz : z ∈ cuspHoroball P₀ c (cuspOfBottomRow σ_κ) T₀
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
          exact tsum_comp_le_tsum_of_injective
            (f := fun y : {y : QuadTwistedQuot F d 𝔫 // IsQuadTwistedMixed F d (QuadTwistedQuot.out F y).1} ↦
              (⟨y.1, offDiag_of_isQuadTwistedMixed F y.2 σ_κ⟩ : QuadTwistedOffDiag F d 𝔫 σ_κ))
            (fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
            (fun y : QuadTwistedOffDiag F d 𝔫 σ_κ ↦
              ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y.1).1 z‖ₑ)
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
      exact hbound.trans_lt (lintegral_quadTwisted_cuspHoroball_offDiag_lt_top F h2 hσ P₀ hk 𝔫 hφ c hσ_κ hT₀)
    have h_finset_lt (s : Finset Ω) :
        ∫⁻ z, (∑ o ∈ s, ∑' w : MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out, g w.1 z)
          ∂(hilbertQuotMeasure P₀ 𝔫₀ c) < ⊤ := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert o s ho ih =>
        have h_orb_meas :
            Measurable fun z ↦ ∑' w : MulAction.orbit (projGamma P₀ 𝔫₀ c) o.out, g w.1 z :=
          Measurable.tsum fun w ↦ hg_meas w.1
        simp_rw [Finset.sum_insert ho]
        rw [lintegral_add_left h_orb_meas]
        exact ENNReal.add_lt_top.mpr ⟨h_orbit_lt o, ih⟩
    rw [hsplit]
    exact h_finset_lt Finset.univ
  exact (lintegral_mono hcov).trans_lt
    ((lintegral_add_left (hF_meas.indicator (measurableSet_siegelTruncSet P₀ c T₀)) _).symm ▸
      ENNReal.add_lt_top.mpr ⟨h_trunc, h_cusps⟩)

end Lib.HilbertGalois
