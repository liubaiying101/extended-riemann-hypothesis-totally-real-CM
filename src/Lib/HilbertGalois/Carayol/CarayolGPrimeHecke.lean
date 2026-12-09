module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeForms
public import Lib.HilbertGalois.Carayol.CarayolGPrimeFund
import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit

/-!
# Hecke Operators, Compact Covers, and Fundamental Domain L-Integration on `G'`

Defines:
1. `gPrimeRightTranslate`, `gPrimeHeckeSum`, `gPrimeHeckeWeight`, and `gPrimeHeckeOpWeight_right_mul`.
2. `indefGPrimeForms_eq_zero_iff_components`.
3. `gPrimeFundCompactCover`, `gPrimeFundDomain_subset_compact`, and `lintegral_gPrimeFundDomain`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Quaternion NumberField NNReal ENNReal Pointwise

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section GPrimeHecke

/-- Right-translation operator `f z g ↦ f z (g * h)` on `IndefGPrimeFn D τ₀ d w`. -/
def gPrimeRightTranslate (D : QuatAlg F) (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : QuatWeight F) (h : carayolSimilAdelic D d) :
    IndefGPrimeFn D τ₀ d w →ₗ[ℂ] IndefGPrimeFn D τ₀ d w where
  toFun f z g := f z (g * h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite `ℂ`-linear combination of right-translation operators `∑ i ∈ I, a i • R_{h i}` on `G'`. -/
def gPrimeHeckeSum (D : QuatAlg F) (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : QuatWeight F) {ι : Type*} (I : Finset ι)
    (a : ι → ℂ) (h : ι → carayolSimilAdelic D d) :
    IndefGPrimeFn D τ₀ d w →ₗ[ℂ] IndefGPrimeFn D τ₀ d w :=
  ∑ i ∈ I, a i • gPrimeRightTranslate D τ₀ d w (h i)

lemma gPrimeHeckeSum_apply (D : QuatAlg F) (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : QuatWeight F) {ι : Type*} (I : Finset ι)
    (a : ι → ℂ) (h : ι → carayolSimilAdelic D d)
    (f : IndefGPrimeFn D τ₀ d w) (z : UpperHalfPlane) (g : carayolSimilAdelic D d) :
    gPrimeHeckeSum D τ₀ d w I a h f z g = ∑ i ∈ I, a i • f z (g * h i) := by
  simp [gPrimeHeckeSum, gPrimeRightTranslate, Finset.sum_apply]

open Classical in
/-- Adelic Hecke weight function attached to `gPrimeHeckeSum D τ₀ d w I a h`. -/
def gPrimeHeckeWeight (D : QuatAlg F) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d)
    (x : carayolSimilAdelic D d) : ℂ :=
  ∑ i ∈ I, if x * h i ∈ K then a i else 0

lemma gPrimeHeckeWeight_left_mul (D : QuatAlg F) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d)
    {u : carayolSimilAdelic D d} (hu : u ∈ K) (x : carayolSimilAdelic D d) :
    gPrimeHeckeWeight D K I a h (u * x) = gPrimeHeckeWeight D K I a h x := by
  classical
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff : u * x * h i ∈ K ↔ x * h i ∈ K := by
    rw [mul_assoc]; exact K.mul_mem_cancel_left hu
  simp only [hiff]

open Classical in
/-- Right-`K`-invariance of the Hecke weight of a single `G'`-double coset `K g K`. -/
lemma gPrimeHeckeOpWeight_right_mul (D : QuatAlg F) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    (g : carayolSimilAdelic D d) [Fintype (DoubleCoset.DecompQuotient K K g)]
    {u : carayolSimilAdelic D d} (hu : u ∈ K) (x : carayolSimilAdelic D d) :
    gPrimeHeckeWeight D K Finset.univ (fun _ ↦ 1)
        (fun v : DoubleCoset.DecompQuotient K K g ↦ (v.out : carayolSimilAdelic D d) * g) (x * u) =
      gPrimeHeckeWeight D K Finset.univ (fun _ ↦ 1)
        (fun v : DoubleCoset.DecompQuotient K K g ↦ (v.out : carayolSimilAdelic D d) * g) x := by
  let S := (ConjAct.toConjAct g • K).subgroupOf K
  let uk : K := ⟨u, hu⟩
  let act (v : K ⧸ S) : K ⧸ S := QuotientGroup.mk (uk * v.out)
  have hbij : Function.Bijective act := by
    let invAct (v : K ⧸ S) : K ⧸ S := QuotientGroup.mk (uk⁻¹ * v.out)
    have hact_mk (a b : K) :
        QuotientGroup.mk (a * (QuotientGroup.mk b : K ⧸ S).out) =
          (QuotientGroup.mk (a * b) : K ⧸ S) := by
      refine QuotientGroup.eq.mpr ?_
      have hrel : (QuotientGroup.mk b : K ⧸ S).out⁻¹ * b ∈ S :=
        QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk b : K ⧸ S))
      have heq : (a * (QuotientGroup.mk b : K ⧸ S).out)⁻¹ * (a * b) =
          (QuotientGroup.mk b : K ⧸ S).out⁻¹ * b := by group
      exact heq ▸ hrel
    refine Function.bijective_iff_has_inverse.mpr ⟨invAct, fun v ↦ ?_, fun v ↦ ?_⟩ <;>
    · conv_rhs => rw [← QuotientGroup.out_eq' v]
      dsimp only [act, invAct]; rw [hact_mk, ← mul_assoc]; simp
  refine Fintype.sum_bijective act hbij _ _ fun v ↦ ?_
  have hrel : (act v).out⁻¹ * (uk * v.out) ∈ S := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  have hK : g⁻¹ * (((act v).out : carayolSimilAdelic D d)⁻¹ * u *
      (v.out : carayolSimilAdelic D d)) * g ∈ K := by
    have hs := hrel
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ← ConjAct.toConjAct_inv, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv] at hs
    simpa [uk, mul_assoc] using hs
  have heq : (x * u) * ((v.out : carayolSimilAdelic D d) * g) =
      (x * ((act v).out * g)) *
        (g⁻¹ * (((act v).out : carayolSimilAdelic D d)⁻¹ * u *
          (v.out : carayolSimilAdelic D d)) * g) := by
    group
  have hiff : (x * u) * ((v.out : carayolSimilAdelic D d) * g) ∈ K ↔
      x * ((act v).out * g) ∈ K := by
    rw [heq]; exact K.mul_mem_cancel_right hK
  simp only [hiff]

end GPrimeHecke

section ComponentAndCompact

lemma indefGPrimeForms_eq_zero_iff_components (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w : QuatWeight F) (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (K : Subgroup (carayolSimilAdelic D d))
    {f : IndefGPrimeFn D τ₀ d w} (hf : f ∈ IndefGPrimeForms D τ₀ hsplit d w χ K) :
    f = 0 ↔ ∀ (c : G'CurveComponents D d K) (z : UpperHalfPlane), f z c.out = 0 := by
  refine ⟨fun h c z ↦ by simp [h], fun h ↦ ?_⟩
  funext z g
  change f z g = 0
  let c : G'CurveComponents D d K := Quotient.mk (gPrimeCurveSetoid D d K) g
  obtain ⟨γ, k, hck⟩ := Quotient.eq.mp (Quotient.out_eq' c)
  rw [← hck, hf.2.1 k.1 k.2]
  obtain ⟨d₀, e, hd₀_pos, hγ_eq⟩ := carayolSimilRatPos_hilbert90 (D := D) (τ₀ := τ₀) γ.2
  let d₀' : D.plusGroup τ₀ := ⟨d₀, hd₀_pos⟩
  let M := D.toGL2Real τ₀ hsplit d₀'.1
  let z' : UpperHalfPlane := M⁻¹ • z
  have hz' : D.toGL2Real τ₀ hsplit d₀'.1 • z' = z := by simp [M, z', ← mul_smul]
  have hauto := hf.1 γ d₀' e hγ_eq c.out z'
  rw [h c z', map_zero, smul_zero] at hauto
  simp only [indefSlash] at hauto
  rw [hz'] at hauto
  have hc_ne : (realEmb τ₀ (D.nrd d₀'.1.val) : ℂ) ^ (1 - w.detPow τ₀) *
      UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit d₀'.1) z' ^ (-(w.k τ₀ : ℤ)) ≠ 0 := by
    refine mul_ne_zero (zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr hd₀_pos.ne'))
      (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ z'))
  exact (smul_eq_zero.mp hauto).resolve_left hc_ne

/-- Compact cover of `gPrimeFundDomain` built from `Kc` and finite quotient `GammaBar ⧸ H_c`. -/
def gPrimeFundCompactCover {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K) (c : G'CurveComponents D d K) : Set UpperHalfPlane :=
  let K_D := D.adelicOrderUnits 𝒪
  let q_c := gPrimeQuatFactor c
  let Kc := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪
    (isOpen_adelicOrderUnits D 𝒪) le_rfl q_c).choose
  ⋃ r : GammaBar D τ₀ K_D q_c ⧸ gPrimeSubgroupH τ₀ 𝒪 hNeat c,
    barSmul D τ₀ hsplit K_D q_c r.out⁻¹ '' Kc

lemma isCompact_gPrimeFundCompactCover {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    (hKo : IsOpen (K : Set (carayolSimilAdelic D d)))
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K) (c : G'CurveComponents D d K) :
    IsCompact (gPrimeFundCompactCover τ₀ hF hindef hsplit 𝒪 hNeat c) := by
  classical
  have := finite_quot_gPrimeSubgroupH τ₀ 𝒪 hKo hNeat c
  let _ := Fintype.ofFinite
    (GammaBar D τ₀ (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) ⧸ gPrimeSubgroupH τ₀ 𝒪 hNeat c)
  have hKc := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪
    (isOpen_adelicOrderUnits D 𝒪) le_rfl (gPrimeQuatFactor c)).choose_spec.1
  exact isCompact_iUnion fun r ↦
    hKc.image (barSmulHomeo D τ₀ hsplit (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) r.out⁻¹).continuous

lemma nonempty_gPrimeFundCompactCover {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K) (c : G'CurveComponents D d K) :
    (gPrimeFundCompactCover τ₀ hF hindef hsplit 𝒪 hNeat c).Nonempty := by
  obtain ⟨γ, hγ⟩ := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪
    (isOpen_adelicOrderUnits D 𝒪) le_rfl (gPrimeQuatFactor c)).choose_spec.2 UpperHalfPlane.I
  exact ⟨_, Set.mem_iUnion.mpr ⟨QuotientGroup.mk γ, _, hγ, rfl⟩⟩

lemma gPrimeFundDomain_subset_compact {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K) (c : G'CurveComponents D d K) :
    gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c ⊆
      gPrimeFundCompactCover τ₀ hF hindef hsplit 𝒪 hNeat c := by
  rintro z hz
  rcases Set.mem_iUnion.mp hz with ⟨r, w, hw, rfl⟩
  refine Set.mem_iUnion.mpr ⟨r, w, quatFundDomain_subset_compact D τ₀ hF hindef hsplit 𝒪
    (isOpen_adelicOrderUnits D 𝒪) le_rfl (gPrimeQuatFactor c) hw.1, rfl⟩

lemma lintegral_gPrimeFundDomain {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K) (c : G'CurveComponents D d K)
    (G : UpperHalfPlane → ℝ≥0∞) :
    ∫⁻ u in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c, G u =
      ∑' r : GammaBar D τ₀ (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) ⧸ gPrimeSubgroupH τ₀ 𝒪 hNeat c,
        ∫⁻ u in quatFundDomain D τ₀ hF hindef hsplit 𝒪 (isOpen_adelicOrderUnits D 𝒪)
          le_rfl (gPrimeQuatFactor c),
          G (barSmul D τ₀ hsplit (D.adelicOrderUnits 𝒪) (gPrimeQuatFactor c) r.out⁻¹ u) := by
  let K_D := D.adelicOrderUnits 𝒪
  let q_c := gPrimeQuatFactor c
  let H := gPrimeSubgroupH τ₀ 𝒪 hNeat c
  let F_dom := quatFundDomain D τ₀ hF hindef hsplit 𝒪 (isOpen_adelicOrderUnits D 𝒪) le_rfl q_c
  let F₀ := F_dom \ quatEllipticFixedSet D τ₀ hsplit K_D q_c
  let T := fun r : GammaBar D τ₀ K_D q_c ⧸ H ↦ barSmul D τ₀ hsplit K_D q_c r.out⁻¹ '' F₀
  have := countable_gammaBar D τ₀ hindef hsplit 𝒪 (isOpen_adelicOrderUnits D 𝒪) le_rfl q_c
  have : Countable (GammaBar D τ₀ K_D q_c ⧸ H) := Quotient.countable
  obtain ⟨hT_meas, hT_disj, _⟩ := conjOrbitFundDomain_spec D τ₀ hF hindef hsplit 𝒪
    (isOpen_adelicOrderUnits D 𝒪) le_rfl q_c H
  change ∫⁻ u in ⋃ r, T r, G u = _
  rw [lintegral_iUnion hT_meas hT_disj]
  refine tsum_congr fun r ↦ ?_
  have he := (barSmulHomeo D τ₀ hsplit K_D q_c r.out⁻¹).toMeasurableEquiv.measurableEmbedding
  have hpre : barSmul D τ₀ hsplit K_D q_c r.out⁻¹ ⁻¹' T r = F₀ :=
    (barSmulHomeo D τ₀ hsplit K_D q_c r.out⁻¹).injective.preimage_image F₀
  have hF₀_ae : F₀ =ᵐ[volume] F_dom := MeasureTheory.ae_eq_set.mpr
    ⟨measure_mono_null (fun _ ⟨h, hn⟩ ↦ False.elim (hn h.1)) measure_empty,
     measure_mono_null (fun _ ⟨h1, h2⟩ ↦ by_contra fun hn ↦ h2 ⟨h1, hn⟩)
       (measure_quatEllipticFixedSet D τ₀ hindef hsplit 𝒪 (isOpen_adelicOrderUnits D 𝒪) le_rfl q_c)⟩
  calc ∫⁻ u in T r, G u
      = ∫⁻ u in F₀, G (barSmul D τ₀ hsplit K_D q_c r.out⁻¹ u) := by
          simpa [hpre] using ((measurePreserving_barSmul D τ₀ hsplit K_D q_c
            r.out⁻¹).setLIntegral_comp_preimage_emb he G (T r)).symm
    _ = ∫⁻ u in F_dom, G (barSmul D τ₀ hsplit K_D q_c r.out⁻¹ u) := setLIntegral_congr hF₀_ae

end ComponentAndCompact

end Lib.HilbertGalois.Carayol
