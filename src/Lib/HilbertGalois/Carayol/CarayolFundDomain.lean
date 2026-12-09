module

public import Lib.HilbertGalois.Carayol.CarayolGammaBar
public import Lib.HilbertGalois.Carayol.CarayolQuatGammaCompact
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Measurable Fundamental Domain for `Γ_g \ ℍ`

Constructs a measurable, compactly contained fundamental domain `quatFundDomain` for
`GammaBar D τ₀ K g := gammaStab D τ₀ K g ⧸ gammaCenterStab D τ₀ K g` acting on `UpperHalfPlane`:
* `measure_quatEllipticFixedSet`: non-identity elliptic fixed points have measure zero.
* `exists_mem_quatFundDomain`, `unique_mem_quatFundDomain_of_not_fixed`: orbit coverage and
  uniqueness off the elliptic fixed-point set.
* `lintegral_uhp_eq_tsum_fundDomain`, `integral_uhp_eq_tsum_fundDomain`: unfolding integrals
  over `ℍ` into `∑' q : GammaBar, ∫ z in quatFundDomain, ...`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped UpperHalfPlane ENNReal MatrixGroups

namespace Lib.HilbertGalois.Carayol

section FundDomain

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma measure_uhp_singleton (z₀ : UpperHalfPlane) :
    (volume : Measure UpperHalfPlane) {z₀} = 0 := by
  rw [UpperHalfPlane.volume_eq_lintegral, Set.image_singleton,
    Measure.restrict_eq_zero.mpr (measure_singleton (z₀ : ℂ)), lintegral_zero_measure]

/-- Union of fixed points of non-identity elements of `GammaBar D τ₀ K g`. -/
def quatEllipticFixedSet (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic) :
    Set UpperHalfPlane :=
  ⋃ (q : GammaBar D τ₀ K g) (_ : q ≠ 1), {z : UpperHalfPlane | barSmul D τ₀ hsplit K g q z = z}

lemma measurableSet_quatEllipticFixedSet (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic) :
    MeasurableSet (quatEllipticFixedSet D τ₀ hsplit K g) := by
  have := countable_gammaBar D τ₀ hindef hsplit 𝒪 hKo hK g
  refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ ?_
  exact (isClosed_eq (barSmulHomeo D τ₀ hsplit K g q).continuous continuous_id).measurableSet

lemma measure_quatEllipticFixedSet (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic) :
    (volume : Measure UpperHalfPlane) (quatEllipticFixedSet D τ₀ hsplit K g) = 0 := by
  have := countable_gammaBar D τ₀ hindef hsplit 𝒪 hKo hK g
  refine measure_iUnion_null fun q ↦ measure_iUnion_null fun hq ↦ ?_
  by_cases hne : (∃ z : UpperHalfPlane, barSmul D τ₀ hsplit K g q z = z)
  · have hnotc : q.out ∉ gammaCenterStab D τ₀ K g := fun hc ↦ hq <| by
      rw [← QuotientGroup.out_eq' q, QuotientGroup.eq_one_iff]; exact hc
    have hM_nc := (toGL2Real_mem_center_iff D τ₀ hsplit K g q.out).not.mpr hnotc
    have hdet := toGL2Real_det_pos_of_plus D τ₀ hsplit q.out.1.2
    have hbar (z : UpperHalfPlane) : barSmul D τ₀ hsplit K g q z =
        D.toGL2Real τ₀ hsplit q.out.1.1 • z := by
      conv_lhs => rw [← QuotientGroup.out_eq' q, barSmul_mk]
    have hfix : ∃ z : UpperHalfPlane, D.toGL2Real τ₀ hsplit q.out.1.1 • z = z :=
      let ⟨z, hz⟩ := hne; ⟨z, hbar z ▸ hz⟩
    have hell := UpperHalfPlane.isElliptic_of_exists_smul_eq_self hdet hM_nc hfix
    have hset : {z : UpperHalfPlane | barSmul D τ₀ hsplit K g q z = z} =
        {UpperHalfPlane.fixedPt (D.toGL2Real τ₀ hsplit q.out.1.1) hell} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hbar]
      exact UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hdet hell
    rw [hset]; exact measure_uhp_singleton _
  · push Not at hne
    rw [show {z : UpperHalfPlane | barSmul D τ₀ hsplit K g q z = z} = ∅ from
      Set.eq_empty_of_forall_notMem hne, measure_empty]

lemma barSmul_mem_quatEllipticFixedSet_iff (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic)
    (q : GammaBar D τ₀ K g) (z : UpperHalfPlane) :
    barSmul D τ₀ hsplit K g q z ∈ quatEllipticFixedSet D τ₀ hsplit K g ↔
      z ∈ quatEllipticFixedSet D τ₀ hsplit K g := by
  simp only [quatEllipticFixedSet, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr, hfix⟩
    refine ⟨q⁻¹ * r * q, fun h1 ↦ hr ?_, ?_⟩
    · simpa [mul_assoc] using congrArg (fun x ↦ q * x * q⁻¹) h1
    · rw [barSmul_mul, barSmul_mul, hfix, barSmul_inv_smul]
  · rintro ⟨r, hr, hfix⟩
    refine ⟨q * r * q⁻¹, fun h1 ↦ hr ?_, ?_⟩
    · simpa [mul_assoc] using congrArg (fun x ↦ q⁻¹ * x * q) h1
    · rw [barSmul_mul, barSmul_mul, barSmul_inv_smul, hfix]

def uhpLexKey (z : UpperHalfPlane) : ℝ ×ₗ ℝ := toLex (z.im, z.re)

lemma uhpLexKey_injective : Function.Injective uhpLexKey := fun z w h ↦ by
  have h' : (z.im, z.re) = (w.im, w.re) := ofLex.injective h
  exact UpperHalfPlane.ext (Complex.ext (congrArg Prod.snd h') (congrArg Prod.fst h'))

/-- Measurable, compactly contained fundamental domain for `GammaBar D τ₀ K g` acting on `ℍ`. -/
def quatFundDomain (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic) :
    Set UpperHalfPlane :=
  let Kc := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK g).choose
  {z ∈ Kc | ∀ q : GammaBar D τ₀ K g, barSmul D τ₀ hsplit K g q z ∈ Kc →
    barSmul D τ₀ hsplit K g q z ≠ z → uhpLexKey z < uhpLexKey (barSmul D τ₀ hsplit K g q z)}

lemma mem_quatFundDomain_iff (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic)
    {z : UpperHalfPlane} :
    z ∈ quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g ↔
      z ∈ (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK g).choose ∧
      ∀ q : GammaBar D τ₀ K g,
        barSmul D τ₀ hsplit K g q z ∈ (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK g).choose →
        barSmul D τ₀ hsplit K g q z ≠ z → uhpLexKey z < uhpLexKey (barSmul D τ₀ hsplit K g q z) :=
  Iff.rfl

lemma quatFundDomain_subset_compact (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic) :
    quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g ⊆
      (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK g).choose := fun _ h ↦ h.1

lemma measure_quatFundDomain_lt_top (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic) :
    (volume : Measure UpperHalfPlane) (quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g) < ⊤ :=
  (measure_mono (quatFundDomain_subset_compact D τ₀ hF hindef hsplit 𝒪 hKo hK g)).trans_lt
    (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK g).choose_spec.1.measure_lt_top

lemma measurableSet_quatFundDomain (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic) :
    MeasurableSet (quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g) := by
  have := countable_gammaBar D τ₀ hindef hsplit 𝒪 hKo hK g
  let Kc := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK g).choose
  have hKc : IsCompact Kc := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK g).choose_spec.1
  rw [show quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g = Kc ∩ ⋂ q : GammaBar D τ₀ K g,
      {z | barSmul D τ₀ hsplit K g q z ∈ Kc → barSmul D τ₀ hsplit K g q z ≠ z →
        uhpLexKey z < uhpLexKey (barSmul D τ₀ hsplit K g q z)} by
    ext z; simp [quatFundDomain, Kc]]
  refine hKc.measurableSet.inter (MeasurableSet.iInter fun q ↦ ?_)
  have hcont : Continuous (barSmul D τ₀ hsplit K g q) := (barSmulHomeo D τ₀ hsplit K g q).continuous
  have hlex : MeasurableSet {z : UpperHalfPlane | uhpLexKey z < uhpLexKey (barSmul D τ₀ hsplit K g q z)} := by
    rw [show {z : UpperHalfPlane | uhpLexKey z < uhpLexKey (barSmul D τ₀ hsplit K g q z)} =
        {z | z.im < (barSmul D τ₀ hsplit K g q z).im} ∪
        ({z | z.im = (barSmul D τ₀ hsplit K g q z).im} ∩ {z | z.re < (barSmul D τ₀ hsplit K g q z).re}) by
      ext z; simp [uhpLexKey, Prod.Lex.lt_iff]]
    exact (isOpen_lt UpperHalfPlane.continuous_im (UpperHalfPlane.continuous_im.comp hcont)).measurableSet.union
      ((isClosed_eq UpperHalfPlane.continuous_im (UpperHalfPlane.continuous_im.comp hcont)).measurableSet.inter
        (isOpen_lt UpperHalfPlane.continuous_re (UpperHalfPlane.continuous_re.comp hcont)).measurableSet)
  rw [show {z : UpperHalfPlane | barSmul D τ₀ hsplit K g q z ∈ Kc →
        barSmul D τ₀ hsplit K g q z ≠ z → uhpLexKey z < uhpLexKey (barSmul D τ₀ hsplit K g q z)} =
      ((barSmul D τ₀ hsplit K g q ⁻¹' Kc)ᶜ ∪ {z | barSmul D τ₀ hsplit K g q z = z}) ∪
        {z | uhpLexKey z < uhpLexKey (barSmul D τ₀ hsplit K g q z)} by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage]; tauto]
  exact ((hKc.measurableSet.preimage hcont.measurable).compl.union
    (isClosed_eq hcont continuous_id).measurableSet).union hlex

theorem exists_mem_quatFundDomain (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic)
    (z : UpperHalfPlane) :
    ∃ q : GammaBar D τ₀ K g, barSmul D τ₀ hsplit K g q z ∈
      quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g := by
  let Kc := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK g).choose
  have hKc := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK g).choose_spec.1
  obtain ⟨γ₀, hw₀⟩ := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK g).choose_spec.2 z
  let q₀ : GammaBar D τ₀ K g := QuotientGroup.mk γ₀
  let w₀ := barSmul D τ₀ hsplit K g q₀ z
  have hfin_r : {r : GammaBar D τ₀ K g | barSmul D τ₀ hsplit K g r w₀ ∈ Kc}.Finite :=
    (finite_gammaBar_inter_compact D τ₀ hindef hsplit 𝒪 hKo hK g isCompact_singleton hKc).subset
      fun r hr ↦ ⟨w₀, rfl, hr⟩
  have hfin_orb : ({w ∈ Kc | ∃ q : GammaBar D τ₀ K g, barSmul D τ₀ hsplit K g q z = w}).Finite := by
    refine (hfin_r.image (fun r ↦ barSmul D τ₀ hsplit K g r w₀)).subset ?_
    rintro w ⟨hwKc, q, rfl⟩
    exact ⟨q * q₀⁻¹, by simpa [w₀, ← barSmul_mul, mul_assoc] using hwKc,
      by simp [w₀, ← barSmul_mul, mul_assoc]⟩
  have hne : hfin_orb.toFinset.Nonempty :=
    ⟨w₀, hfin_orb.mem_toFinset.mpr ⟨by simpa [w₀, q₀, Kc] using hw₀, q₀, rfl⟩⟩
  obtain ⟨z_min, hz_min_mem, hz_min_le⟩ := hfin_orb.toFinset.exists_min_image uhpLexKey hne
  obtain ⟨hz_min_Kc, q_min, hq_min⟩ := hfin_orb.mem_toFinset.mp hz_min_mem
  refine ⟨q_min, (mem_quatFundDomain_iff D τ₀ hF hindef hsplit 𝒪 hKo hK g).mpr ?_⟩
  rw [hq_min]
  refine ⟨hz_min_Kc, fun q hqKc hqne ↦ ?_⟩
  have hqw_mem : barSmul D τ₀ hsplit K g q z_min ∈ hfin_orb.toFinset :=
    hfin_orb.mem_toFinset.mpr ⟨hqKc, q * q_min, by rw [barSmul_mul, hq_min]⟩
  exact lt_of_le_of_ne (hz_min_le _ hqw_mem) fun heq ↦ hqne (uhpLexKey_injective heq).symm

theorem unique_mem_quatFundDomain_of_not_fixed (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic)
    {z : UpperHalfPlane} (hz : z ∉ quatEllipticFixedSet D τ₀ hsplit K g)
    {q₁ q₂ : GammaBar D τ₀ K g}
    (h₁ : barSmul D τ₀ hsplit K g q₁ z ∈ quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g)
    (h₂ : barSmul D τ₀ hsplit K g q₂ z ∈ quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g) :
    q₁ = q₂ := by
  rw [mem_quatFundDomain_iff] at h₁ h₂
  let w := barSmul D τ₀ hsplit K g q₁ z
  let r := q₂ * q₁⁻¹
  have hw_nfix : w ∉ quatEllipticFixedSet D τ₀ hsplit K g :=
    (barSmul_mem_quatEllipticFixedSet_iff D τ₀ hsplit K g q₁ z).not.mpr hz
  have hrw : barSmul D τ₀ hsplit K g r w = barSmul D τ₀ hsplit K g q₂ z := by
    simp [r, w, ← barSmul_mul, mul_assoc]
  have hrw_eq : barSmul D τ₀ hsplit K g r w = w := by
    by_contra hne
    have hlt1 : uhpLexKey w < uhpLexKey (barSmul D τ₀ hsplit K g r w) := h₁.2 r (hrw ▸ h₂.1) hne
    have hw_back : barSmul D τ₀ hsplit K g r⁻¹ (barSmul D τ₀ hsplit K g r w) = w :=
      barSmul_inv_smul _ _ _ _ _ r w
    have hlt2 : uhpLexKey (barSmul D τ₀ hsplit K g r w) < uhpLexKey w := by
      have h₂' := hrw ▸ h₂
      have := h₂'.2 r⁻¹ (by simpa only [hw_back] using h₁.1) (by simpa only [hw_back] using Ne.symm hne)
      simpa only [hw_back] using this
    exact lt_asymm hlt1 hlt2
  by_contra hq12
  exact hw_nfix (Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨fun h ↦ hq12 (eq_of_mul_inv_eq_one h).symm, hrw_eq⟩⟩)

private lemma fundDomain_tiling_spec (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic) :
    let F_dom := quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g
    let F₀ := F_dom \ quatEllipticFixedSet D τ₀ hsplit K g
    let S : GammaBar D τ₀ K g → Set UpperHalfPlane := fun q ↦ barSmul D τ₀ hsplit K g q '' F₀
    F₀ =ᵐ[volume] F_dom ∧ (∀ q, MeasurableSet (S q)) ∧
      Pairwise (Function.onFun Disjoint S) ∧ (volume : Measure UpperHalfPlane) (⋃ q, S q)ᶜ = 0 := by
  have := countable_gammaBar D τ₀ hindef hsplit 𝒪 hKo hK g
  let F_dom := quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g
  let F₀ := F_dom \ quatEllipticFixedSet D τ₀ hsplit K g
  let S : GammaBar D τ₀ K g → Set UpperHalfPlane := fun q ↦ barSmul D τ₀ hsplit K g q '' F₀
  have hU_null := measure_quatEllipticFixedSet D τ₀ hindef hsplit 𝒪 hKo hK g
  have hF₀_meas := (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g).diff
    (measurableSet_quatEllipticFixedSet D τ₀ hindef hsplit 𝒪 hKo hK g)
  have hF₀_ae : F₀ =ᵐ[volume] F_dom := MeasureTheory.ae_eq_set.mpr
    ⟨measure_mono_null (fun _ ⟨h, hn⟩ ↦ False.elim (hn h.1)) measure_empty,
     measure_mono_null (fun _ ⟨h1, h2⟩ ↦ by_contra fun hn ↦ h2 ⟨h1, hn⟩) hU_null⟩
  have hS_meas (q : GammaBar D τ₀ K g) : MeasurableSet (S q) :=
    (barSmulHomeo D τ₀ hsplit K g q).toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hF₀_meas
  have hS_disj : Pairwise (Function.onFun Disjoint S) := fun q₁ q₂ hne ↦ by
    dsimp only [Function.onFun]; rw [Set.disjoint_left]
    rintro w ⟨z₁, ⟨hz₁F, hz₁U⟩, rfl⟩ ⟨z₂, ⟨hz₂F, _⟩, hw₂⟩
    have hq := unique_mem_quatFundDomain_of_not_fixed D τ₀ hF hindef hsplit 𝒪 hKo hK g hz₁U
      (q₁ := 1) (q₂ := q₂⁻¹ * q₁) (by simpa using hz₁F)
      (by rw [barSmul_mul, ← hw₂, barSmul_inv_smul]; exact hz₂F)
    exact hne (inv_mul_eq_one.mp hq.symm).symm
  have hS_union : (⋃ q : GammaBar D τ₀ K g, S q) = (quatEllipticFixedSet D τ₀ hsplit K g)ᶜ := by
    ext w; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_compl_iff, S, F₀, Set.mem_sdiff]
    constructor
    · rintro ⟨q, z, ⟨_, hzU⟩, rfl⟩; rwa [barSmul_mem_quatEllipticFixedSet_iff]
    · intro hwU
      obtain ⟨q, hqF⟩ := exists_mem_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g w
      refine ⟨q⁻¹, barSmul D τ₀ hsplit K g q w, ⟨hqF, ?_⟩, barSmul_inv_smul _ _ _ _ _ q w⟩
      rwa [barSmul_mem_quatEllipticFixedSet_iff]
  exact ⟨hF₀_ae, hS_meas, hS_disj, by rw [hS_union, compl_compl]; exact hU_null⟩

theorem lintegral_uhp_eq_tsum_fundDomain (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic)
    (f : UpperHalfPlane → ℝ≥0∞) :
    ∫⁻ z : UpperHalfPlane, f z =
      ∑' q : GammaBar D τ₀ K g,
        ∫⁻ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
          f (barSmul D τ₀ hsplit K g q z) := by
  have := countable_gammaBar D τ₀ hindef hsplit 𝒪 hKo hK g
  obtain ⟨hF₀_ae, hS_meas, hS_disj, hcompl_null⟩ :=
    fundDomain_tiling_spec D τ₀ hF hindef hsplit 𝒪 hKo hK g
  let F₀ := quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g \ quatEllipticFixedSet D τ₀ hsplit K g
  let S : GammaBar D τ₀ K g → Set UpperHalfPlane := fun q ↦ barSmul D τ₀ hsplit K g q '' F₀
  calc ∫⁻ z : UpperHalfPlane, f z
      = ∫⁻ z in ⋃ q : GammaBar D τ₀ K g, S q, f z := by
          rw [← setLIntegral_univ]; exact setLIntegral_congr (ae_eq_univ.mpr hcompl_null).symm
    _ = ∑' q : GammaBar D τ₀ K g, ∫⁻ z in S q, f z := lintegral_iUnion hS_meas hS_disj f
    _ = ∑' q : GammaBar D τ₀ K g, ∫⁻ z in F₀, f (barSmul D τ₀ hsplit K g q z) := tsum_congr fun q ↦ by
          have he := (barSmulHomeo D τ₀ hsplit K g q).toMeasurableEquiv.measurableEmbedding
          have hpre : barSmul D τ₀ hsplit K g q ⁻¹' S q = F₀ :=
            (barSmulHomeo D τ₀ hsplit K g q).injective.preimage_image F₀
          simpa [hpre] using ((measurePreserving_barSmul D τ₀ hsplit K g q).setLIntegral_comp_preimage_emb he f (S q)).symm
    _ = ∑' q : GammaBar D τ₀ K g, ∫⁻ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
          f (barSmul D τ₀ hsplit K g q z) := tsum_congr fun _ ↦ setLIntegral_congr hF₀_ae

private lemma fundDomain_tile_integral (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic)
    (q : GammaBar D τ₀ K g) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (gfun : UpperHalfPlane → G) :
    ∫ z in barSmul D τ₀ hsplit K g q ''
        (quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g \ quatEllipticFixedSet D τ₀ hsplit K g),
      gfun z =
      ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g, gfun (barSmul D τ₀ hsplit K g q z) := by
  let F_dom := quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g
  let F₀ := F_dom \ quatEllipticFixedSet D τ₀ hsplit K g
  have hU_null := measure_quatEllipticFixedSet D τ₀ hindef hsplit 𝒪 hKo hK g
  have hF₀_ae : F₀ =ᵐ[volume] F_dom := MeasureTheory.ae_eq_set.mpr
    ⟨measure_mono_null (fun _ ⟨h, hn⟩ ↦ False.elim (hn h.1)) measure_empty,
     measure_mono_null (fun _ ⟨h1, h2⟩ ↦ by_contra fun hn ↦ h2 ⟨h1, hn⟩) hU_null⟩
  have he := (barSmulHomeo D τ₀ hsplit K g q).toMeasurableEquiv.measurableEmbedding
  have hpre : barSmul D τ₀ hsplit K g q ⁻¹' (barSmul D τ₀ hsplit K g q '' F₀) = F₀ :=
    (barSmulHomeo D τ₀ hsplit K g q).injective.preimage_image F₀
  calc ∫ z in barSmul D τ₀ hsplit K g q '' F₀, gfun z
      = ∫ z in F₀, gfun (barSmul D τ₀ hsplit K g q z) := by
          simpa [hpre] using ((measurePreserving_barSmul D τ₀ hsplit K g q).setIntegral_preimage_emb
            he gfun (barSmul D τ₀ hsplit K g q '' F₀)).symm
    _ = ∫ z in F_dom, gfun (barSmul D τ₀ hsplit K g q z) := setIntegral_congr_set hF₀_ae

theorem integral_uhp_eq_tsum_fundDomain (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : UpperHalfPlane → E}
    (hf : Integrable f) :
    Summable (fun q : GammaBar D τ₀ K g ↦
        ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
          ‖f (barSmul D τ₀ hsplit K g q z)‖) ∧
      ∫ z : UpperHalfPlane, f z =
        ∑' q : GammaBar D τ₀ K g,
          ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
            f (barSmul D τ₀ hsplit K g q z) := by
  have := countable_gammaBar D τ₀ hindef hsplit 𝒪 hKo hK g
  obtain ⟨_, hS_meas, hS_disj, hcompl_null⟩ :=
    fundDomain_tiling_spec D τ₀ hF hindef hsplit 𝒪 hKo hK g
  let F_dom := quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g
  let F₀ := F_dom \ quatEllipticFixedSet D τ₀ hsplit K g
  let S : GammaBar D τ₀ K g → Set UpperHalfPlane := fun q ↦ barSmul D τ₀ hsplit K g q '' F₀
  refine ⟨(hasSum_integral_iUnion hS_meas hS_disj hf.norm.integrableOn).summable.congr
      fun q ↦ fundDomain_tile_integral D τ₀ hF hindef hsplit 𝒪 hKo hK g q (fun z ↦ ‖f z‖), ?_⟩
  calc ∫ z : UpperHalfPlane, f z
      = ∫ z in ⋃ q : GammaBar D τ₀ K g, S q, f z := by
          rw [← setIntegral_univ]; exact setIntegral_congr_set (ae_eq_univ.mpr hcompl_null).symm
    _ = ∑' q : GammaBar D τ₀ K g, ∫ z in S q, f z := integral_iUnion hS_meas hS_disj hf.integrableOn
    _ = ∑' q : GammaBar D τ₀ K g, ∫ z in F_dom, f (barSmul D τ₀ hsplit K g q z) :=
          tsum_congr fun q ↦ fundDomain_tile_integral D τ₀ hF hindef hsplit 𝒪 hKo hK g q f

end FundDomain

end Lib.HilbertGalois.Carayol
