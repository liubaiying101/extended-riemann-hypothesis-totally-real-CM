module

public import Lib.HilbertGalois.Carayol.CarayolFiberCoincidence
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoCanonIso
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoChartCoord
import Lib.HilbertGalois.Carayol.CarayolKugaSatoChartMatch
import Lib.HilbertGalois.Carayol.CarayolSimilEllipticScale
import Lib.HilbertGalois.Carayol.CarayolTangentCMAction

/-!
# Linearized Coincidence Gauge Identity (`CarayolKugaSatoChartLinearize`)

Steps (b)–(d) of the `h_chart` field of `CarayolFiberCoincidencePkgE`: for an orbit
representative `o ∈ G'(ℚ)⁺` with `a • ι(γ) = b • o⁻¹`, `splitQuatToMat ι(γ) = gℝ` and
`gℝ • z₀ = z₀`, the gauge `carayolChartG` conjugates the coincidence map
`(z, m) ↦ (o • z, carayolCanonRightMul o z (CM(c) m))` modulo the canonical period lattice to
`carayolRightCoincidenceDiff`.

* `carayolCMActionLin_gauge`, `carayolCanonRightMul_gauge`, `carayolCanonRightMul_eq_gauge`:
  the CM action and right multiplication commute with the `τ₀`-block gauge, and the dependence
  of `carayolCanonRightMul o z` on `z` is the gauge by a ratio of automorphy factors.
* `carayol_span_fwd_transport`: lattice transport `T_z Y ∈ span (T_z '' S) → T_{z'} Y ∈ …`.
* `carayol_chart_fiber_gauge`, `carayol_chart_fiber_affine`: the two fiber components.
* `carayol_chart_hgauge`: the hypothesis `hgauge` of `carayol_exists_chart_of_gauge`.
-/

@[expose] public section

noncomputable section

open Complex UpperHalfPlane Matrix NumberField Filter
open scoped Classical Topology

namespace Lib.HilbertGalois.Carayol

section Linearize

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
  {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ} [Fact (d % 4 = 3)]

/-- The CM action commutes with the `τ₀`-block gauge. -/
lemma carayolCMActionLin_gauge (z : UpperHalfPlane) (c : 𝓞 (cmCompositum F d)) (c₁ : ℂ)
    (v : carayolTangentSpace F) :
    carayolCMActionLin τ₀ d z c (carayolChartGauge τ₀ c₁ v) =
      carayolChartGauge τ₀ c₁ (carayolCMActionLin τ₀ d z c v) := by
  have hP (w : carayolTangentSpace F) : carayolCMActionLin τ₀ d z c (carayolSplitProj τ₀ w) =
      carayolSplitProj τ₀ (carayolCMActionLin τ₀ d z c w) := by
    ext τ i j
    change carayolCMActionFun τ₀ (fun _ ↦ -1) d z c (carayolSplitProj τ₀ w) τ i j =
      carayolSplitProj τ₀ (carayolCMActionFun τ₀ (fun _ ↦ -1) d z c w) τ i j
    rw [carayolCMActionFun_apply_eq, carayolSplitProj_apply, carayolSplitProj_apply]
    by_cases hτ : τ = τ₀
    · subst hτ
      simp only [↓reduceIte]
      rw [carayolCMActionFun_apply_eq]
      simp only [↓reduceIte]
    · simp only [hτ, ↓reduceIte, Pi.zero_apply, mul_zero]
  simp only [carayolChartGauge, map_add, map_smul, hP]

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
/-- **Lattice transport**: if `T_z Y` lies in the `ℤ`-span of `T_z '' S`, then `T_{z'} Y` lies in
the `ℤ`-span of `T_{z'} '' S`. -/
lemma carayol_span_fwd_transport (z z' : UpperHalfPlane) (S : Set (carayolComplexMatrix F))
    (Y : carayolComplexMatrix F)
    (hY : carayolTanFwd τ₀ z Y ∈ Submodule.span ℤ (carayolTanFwd τ₀ z '' S)) :
    carayolTanFwd τ₀ z' Y ∈ Submodule.span ℤ (carayolTanFwd τ₀ z' '' S) := by
  let Φ : carayolTangentSpace F →+ carayolTangentSpace F :=
    AddMonoidHom.mk' (fun v ↦ carayolTanFwd τ₀ z' (carayolTanInv τ₀ z v))
      (fun u v ↦ by rw [carayolTanInv_add, carayolTanFwd_add])
  have hΦ (X : carayolComplexMatrix F) : Φ (carayolTanFwd τ₀ z X) = carayolTanFwd τ₀ z' X :=
    congrArg (carayolTanFwd τ₀ z') (carayolTanInv_fwd τ₀ z X)
  have hmap : (Submodule.span ℤ (carayolTanFwd τ₀ z '' S)).map Φ.toIntLinearMap =
      Submodule.span ℤ (carayolTanFwd τ₀ z' '' S) := by
    rw [Submodule.map_span, ← Set.image_comp]
    exact congrArg (Submodule.span ℤ) (Set.image_congr fun X _ ↦ hΦ X)
  have h := Submodule.mem_map_of_mem (f := Φ.toIntLinearMap) hY
  rw [hmap] at h
  rw [← hΦ Y]
  exact h

variable [IsCMField (cmCompositum F d)]

/-- `carayolCanonRightMul o z` commutes with the `τ₀`-block gauge. -/
lemma carayolCanonRightMul_gauge (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (o : carayolSimilRatPos D d) {lam : ℂ}
    {gℝ : GL (Fin 2) ℝ} (hdet : 0 < gℝ.det.val)
    (hΓ₀ : carayolRealEmb F d (Classical.choice hsplit)
      (o.1⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val τ₀ = lam • gℝ.val.map (algebraMap ℝ ℂ))
    (z : UpperHalfPlane) (hgz : gℝ • carayolSimilActUHP τ₀ hsplit o z = z) (c₁ : ℂ)
    (v : carayolTangentSpace F) :
    carayolCanonRightMul hindef hsplit d o z (carayolChartGauge τ₀ c₁ v) =
      carayolChartGauge τ₀ c₁ (carayolCanonRightMul hindef hsplit d o z v) := by
  have hP (w : carayolTangentSpace F) :
      carayolCanonRightMul hindef hsplit d o z (carayolSplitProj τ₀ w) =
        carayolSplitProj τ₀ (carayolCanonRightMul hindef hsplit d o z w) := by
    ext τ i j
    rw [carayolSplitProj_apply]
    by_cases hτ : τ = τ₀
    · subst hτ
      rw [ite_eq_left rfl]
      have h1 := carayolCanonRightMul_apply_split hindef hsplit o hdet hΓ₀ z hgz
        (carayolSplitProj τ w) i
      have h2 := carayolCanonRightMul_apply_split hindef hsplit o hdet hΓ₀ z hgz w i
      have hw : carayolSplitProj τ w τ = w τ := by rw [carayolSplitProj_apply, ite_eq_left rfl]
      rw [hw] at h1
      fin_cases j
      · exact h1.1.trans h2.1.symm
      · exact h1.2.trans h2.2.symm
    · have hw : carayolSplitProj τ₀ w τ = 0 := by rw [carayolSplitProj_apply, ite_eq_right hτ]
      rw [ite_eq_right hτ,
        carayolCanonRightMul_apply_ram hindef hsplit o z ⟨lam, gℝ, hdet, hΓ₀, hgz⟩ hτ, hw]
      simp [Matrix.mul_apply]
  simp only [carayolChartGauge, map_add, map_smul, hP]

/-- The dependence of `carayolCanonRightMul o z` on `z` is the `τ₀`-block gauge by the ratio of
automorphy factors. -/
lemma carayolCanonRightMul_eq_gauge (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (o : carayolSimilRatPos D d) {lam : ℂ}
    {gℝ : GL (Fin 2) ℝ} (hdet : 0 < gℝ.det.val)
    (hΓ₀ : carayolRealEmb F d (Classical.choice hsplit)
      (o.1⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val τ₀ = lam • gℝ.val.map (algebraMap ℝ ℂ))
    (z z' : UpperHalfPlane) (hgz : gℝ • carayolSimilActUHP τ₀ hsplit o z = z)
    (hgz' : gℝ • carayolSimilActUHP τ₀ hsplit o z' = z') (v : carayolTangentSpace F) :
    carayolCanonRightMul hindef hsplit d o z v =
      carayolChartGauge τ₀ (denom gℝ (carayolSimilActUHP τ₀ hsplit o z) /
        denom gℝ (carayolSimilActUHP τ₀ hsplit o z'))
        (carayolCanonRightMul hindef hsplit d o z' v) := by
  have hd' : denom gℝ (carayolSimilActUHP τ₀ hsplit o z') ≠ 0 := denom_ne_zero gℝ _
  ext τ i j
  rw [carayolChartGauge_apply]
  by_cases hτ : τ = τ₀
  · subst hτ
    rw [ite_eq_left rfl, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := carayolCanonRightMul_apply_split hindef hsplit o hdet hΓ₀ z hgz v i
    have h2 := carayolCanonRightMul_apply_split hindef hsplit o hdet hΓ₀ z' hgz' v i
    fin_cases j
    · refine h1.1.trans (Eq.trans ?_ (congrArg (fun t ↦ _ * t) h2.1.symm))
      field_simp
    · refine h1.2.trans (Eq.trans ?_ (congrArg (fun t ↦ _ * t) h2.2.symm))
      field_simp
  · rw [ite_eq_right hτ,
      carayolCanonRightMul_apply_ram hindef hsplit o z ⟨lam, gℝ, hdet, hΓ₀, hgz⟩ hτ,
      carayolCanonRightMul_apply_ram hindef hsplit o z' ⟨lam, gℝ, hdet, hΓ₀, hgz'⟩ hτ]

variable (hindef : D.IsIndefiniteCurveQuat τ₀) (o : carayolSimilRatPos D d) {γ : D.Carrierˣ}
  {a b : cmCompositum F d} (hb : b ≠ 0)
  (hrel : a • quatMap (algebraMap F (cmCompositum F d)) γ.val =
    b • (o.1⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val)

include hb hrel in
/-- `o` acts on `ℍ` as `gℝ⁻¹` when `splitQuatToMat ι(γ) = gℝ`. -/
lemma carayolSimilActUHP_eq_inv_smul_of_split {gℝ : GL (Fin 2) ℝ}
    (hq₀ : splitQuatToMat F d (Classical.choice hindef.1)
      (quatMap (algebraMap F (cmCompositum F d)) γ.val) = gℝ.val.map (algebraMap ℝ ℂ))
    (z : UpperHalfPlane) : carayolSimilActUHP τ₀ hindef.1 o z = gℝ⁻¹ • z := by
  rw [carayolSimilActUHP_eq_inv_smul hindef.1 o hb hrel,
    carayol_toGL2Real_eq_of_splitQuatToMat hindef.1 γ gℝ hq₀]

include hb hrel in
/-- **Gauge component of the fiber**: `carayolCanonRightMul o z ∘ CM(c)` on a gauged vector is the
gauged `CM(c') ∘ carayolRightMulLin ι(γ)` at the fixed point `z₀`. -/
theorem carayol_chart_fiber_gauge {gℝ : GL (Fin 2) ℝ} (hg : 0 < gℝ.det.val)
    (z₀ : UpperHalfPlane) (hfix : gℝ • z₀ = z₀)
    (hq₀ : splitQuatToMat F d (Classical.choice hindef.1)
      (quatMap (algebraMap F (cmCompositum F d)) γ.val) = gℝ.val.map (algebraMap ℝ ℂ))
    {c c' : 𝓞 (cmCompositum F d)}
    (hcc : (c : cmCompositum F d) * a = (c' : cmCompositum F d) * b)
    (z : UpperHalfPlane) (c₁ : ℂ) (v : carayolTangentSpace F) :
    carayolCanonRightMul hindef hindef.1 d o z
        (carayolCMActionLin τ₀ d z c (carayolChartGauge τ₀ c₁ v)) =
      carayolChartGauge τ₀ (c₁ * (denom gℝ (carayolSimilActUHP τ₀ hindef.1 o z) / denom gℝ z₀))
        (carayolCMActionLin τ₀ d z₀ c' (carayolRightMulLin d (Classical.choice hindef.1) z₀
          (quatMap (algebraMap F (cmCompositum F d)) γ.val) gℝ hg hfix hq₀ v)) := by
  have hact := carayolSimilActUHP_eq_inv_smul_of_split hindef o hb hrel hq₀
  have hgz (w : UpperHalfPlane) : gℝ • carayolSimilActUHP τ₀ hindef.1 o w = w := by
    rw [hact, smul_inv_smul]
  have hz₀ : carayolSimilActUHP τ₀ hindef.1 o z₀ = z₀ := by
    rw [hact, inv_smul_eq_iff, hfix]
  obtain ⟨-, hinv, -⟩ := carayol_orbit_decomp hb hrel
  have hΓ₀ : carayolRealEmb F d (Classical.choice hindef.1)
      (o.1⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val τ₀ =
      cmEmbAt F d τ₀ (a / b) • gℝ.val.map (algebraMap ℝ ℂ) := by
    rw [hinv, carayolRealEmb_cm_mul_quat, ← hq₀]
    simp [carayolRealEmb]
  rw [carayolCMActionLin_gauge, carayolCanonRightMul_gauge hindef hindef.1 o hg hΓ₀ z (hgz z),
    carayolCanonRightMul_eq_gauge hindef hindef.1 o hg hΓ₀ z z₀ (hgz z) (hgz z₀),
    carayolChartGauge_gauge, hz₀, carayolCMActionLin_indep z z₀,
    carayolCanonRightMul_cm_fixed hindef hindef.1 o hb hrel hcc z₀ hz₀ gℝ hg hfix hq₀]

include hb hrel in
/-- **Affine component of the fiber** (CM compatibility and lattice transport): if `m` is fixed by
`carayolCanonRightMul o z₀ ∘ CM(c)` modulo the canonical lattice at a fixed point `z₀`, then the
transported vector `T_z (T_{z₀}⁻¹ m)` satisfies the same relation between `z` and `o • z`. -/
theorem carayol_chart_fiber_affine {c c' : 𝓞 (cmCompositum F d)}
    (hcc : (c : cmCompositum F d) * a = (c' : cmCompositum F d) * b)
    (Lat : Set (carayolAlg D (cmCompositum F d))) (z₀ : UpperHalfPlane)
    (hz₀ : carayolSimilActUHP τ₀ hindef.1 o z₀ = z₀) (m : carayolTangentSpace F)
    (hm : m - carayolCanonRightMul hindef hindef.1 d o z₀ (carayolCMActionLin τ₀ d z₀ c m) ∈
      Submodule.span ℤ (carayolCanonPeriodMap d (Classical.choice hindef.1) z₀ '' Lat))
    (z : UpperHalfPlane) :
    carayolTanFwd τ₀ (carayolSimilActUHP τ₀ hindef.1 o z) (carayolTanInv τ₀ z₀ m) -
        carayolCanonRightMul hindef hindef.1 d o z
          (carayolCMActionLin τ₀ d z c (carayolTanFwd τ₀ z (carayolTanInv τ₀ z₀ m))) ∈
      Submodule.span ℤ (carayolCanonPeriodMap d (Classical.choice hindef.1)
        (carayolSimilActUHP τ₀ hindef.1 o z) '' Lat) := by
  let A : carayolComplexMatrix F := fun τ ↦ cmEmbAt F d τ (c' : cmCompositum F d) •
    (carayolTanInv τ₀ z₀ m τ * carayolRealEmb F d (Classical.choice hindef.1)
      (quatMap (algebraMap F (cmCompositum F d)) γ.val) τ)
  have hsub (w : UpperHalfPlane) : carayolTanFwd τ₀ w (carayolTanInv τ₀ z₀ m) -
      carayolTanFwd τ₀ w A = carayolTanFwd τ₀ w (carayolTanInv τ₀ z₀ m - A) := by
    have h := carayolTanFwd_add τ₀ w (carayolTanInv τ₀ z₀ m - A) A
    rw [sub_add_cancel] at h
    rw [h, add_sub_cancel_right]
  have himg (w : UpperHalfPlane) :
      carayolCanonPeriodMap d (Classical.choice hindef.1) w '' Lat =
        carayolTanFwd τ₀ w '' (carayolRealEmb F d (Classical.choice hindef.1) '' Lat) := by
    rw [Set.image_image]
    rfl
  have h1 : carayolCanonRightMul hindef hindef.1 d o z₀ (carayolCMActionLin τ₀ d z₀ c m) =
      carayolTanFwd τ₀ z₀ A := by
    rw [carayolCanonRightMul_cm_eq hindef hindef.1 o hb hrel hcc, hz₀]
  have h2 : carayolCanonRightMul hindef hindef.1 d o z
      (carayolCMActionLin τ₀ d z c (carayolTanFwd τ₀ z (carayolTanInv τ₀ z₀ m))) =
      carayolTanFwd τ₀ (carayolSimilActUHP τ₀ hindef.1 o z) A := by
    rw [carayolCanonRightMul_cm_eq hindef hindef.1 o hb hrel hcc, carayolTanInv_fwd]
  rw [h1, himg] at hm
  nth_rw 1 [← carayolTanFwd_inv τ₀ z₀ m] at hm
  rw [hsub] at hm
  rw [h2, hsub, himg]
  exact carayol_span_fwd_transport z₀ _ _ _ hm

include hb hrel in
/-- **Gauge identity** (hypothesis `hgauge` of `carayol_exists_chart_of_gauge`): the gauge
`carayolChartG` conjugates `(z, m) ↦ (o • z, carayolCanonRightMul o z (CM(cM) m))` modulo the
canonical period lattice to `carayolRightCoincidenceDiff … cD`, provided
`cM i * a = (2 * cD i) * b`. -/
theorem carayol_chart_hgauge {gℝ : GL (Fin 2) ℝ} (hg : 0 < gℝ.det.val)
    (z₀ : UpperHalfPlane) (hfix : gℝ • z₀ = z₀)
    (hq₀ : splitQuatToMat F d (Classical.choice hindef.1)
      (quatMap (algebraMap F (cmCompositum F d)) γ.val) = gℝ.val.map (algebraMap ℝ ℂ))
    {ν : ℕ} (cM cD : Fin ν → 𝓞 (cmCompositum F d))
    (hcc : ∀ i, (cM i : cmCompositum F d) * a =
      ((2 * cD i : 𝓞 (cmCompositum F d)) : cmCompositum F d) * b)
    (Lat : Set (carayolAlg D (cmCompositum F d))) (m₀ : Fin ν → carayolTangentSpace F)
    (hm₀ : ∀ i, m₀ i - carayolCanonRightMul hindef hindef.1 d o z₀
        (carayolCMActionLin τ₀ d z₀ (cM i) (m₀ i)) ∈
      Submodule.span ℤ (carayolCanonPeriodMap d (Classical.choice hindef.1) z₀ '' Lat)) :
    ∀ᶠ x in 𝓝 (0 : ℂ × (Fin ν → carayolTangentSpace F)),
      ∃ (h₁ : 0 < (carayolChartG τ₀ z₀ (fun i ↦ carayolTanInv τ₀ z₀ (m₀ i)) x).1.im)
        (h₂ : 0 < (carayolChartG τ₀ z₀ (fun i ↦ carayolTanInv τ₀ z₀ (m₀ i))
          (carayolRightCoincidenceDiff d (Classical.choice hindef.1) z₀
            (ellipticMultiplier gℝ z₀) (quatMap (algebraMap F (cmCompositum F d)) γ.val) gℝ hg
            hfix hq₀ cD x)).1.im),
        carayolSimilActUHP τ₀ hindef.1 o
            ⟨(carayolChartG τ₀ z₀ (fun i ↦ carayolTanInv τ₀ z₀ (m₀ i)) x).1, h₁⟩ =
          ⟨(carayolChartG τ₀ z₀ (fun i ↦ carayolTanInv τ₀ z₀ (m₀ i))
            (carayolRightCoincidenceDiff d (Classical.choice hindef.1) z₀
              (ellipticMultiplier gℝ z₀) (quatMap (algebraMap F (cmCompositum F d)) γ.val) gℝ hg
              hfix hq₀ cD x)).1, h₂⟩ ∧
        ∀ i, (carayolChartG τ₀ z₀ (fun i ↦ carayolTanInv τ₀ z₀ (m₀ i))
            (carayolRightCoincidenceDiff d (Classical.choice hindef.1) z₀
              (ellipticMultiplier gℝ z₀) (quatMap (algebraMap F (cmCompositum F d)) γ.val) gℝ hg
              hfix hq₀ cD x)).2 i -
          carayolCanonRightMul hindef hindef.1 d o
            ⟨(carayolChartG τ₀ z₀ (fun i ↦ carayolTanInv τ₀ z₀ (m₀ i)) x).1, h₁⟩
            (carayolCMActionLin τ₀ d
              ⟨(carayolChartG τ₀ z₀ (fun i ↦ carayolTanInv τ₀ z₀ (m₀ i)) x).1, h₁⟩ (cM i)
              ((carayolChartG τ₀ z₀ (fun i ↦ carayolTanInv τ₀ z₀ (m₀ i)) x).2 i)) ∈
          Submodule.span ℤ (carayolCanonPeriodMap d (Classical.choice hindef.1)
            ⟨(carayolChartG τ₀ z₀ (fun i ↦ carayolTanInv τ₀ z₀ (m₀ i))
              (carayolRightCoincidenceDiff d (Classical.choice hindef.1) z₀
                (ellipticMultiplier gℝ z₀) (quatMap (algebraMap F (cmCompositum F d)) γ.val) gℝ
                hg hfix hq₀ cD x)).1, h₂⟩ '' Lat) := by
  have hact := carayolSimilActUHP_eq_inv_smul_of_split hindef o hb hrel hq₀
  have hz₀ : carayolSimilActUHP τ₀ hindef.1 o z₀ = z₀ := by
    rw [hact, inv_smul_eq_iff, hfix]
  have hDlin (x : ℂ × (Fin ν → carayolTangentSpace F)) :
      carayolRightCoincidenceDiff d (Classical.choice hindef.1) z₀ (ellipticMultiplier gℝ z₀)
        (quatMap (algebraMap F (cmCompositum F d)) γ.val) gℝ hg hfix hq₀ cD x =
      (ellipticMultiplier gℝ z₀ * x.1, fun i ↦ carayolCMActionLin τ₀ d z₀ (2 * cD i)
        (carayolRightMulLin d (Classical.choice hindef.1) z₀
          (quatMap (algebraMap F (cmCompositum F d)) γ.val) gℝ hg hfix hq₀ (x.2 i))) := rfl
  have hfst : Tendsto (fun x : ℂ × (Fin ν → carayolTangentSpace F) ↦ x.1) (𝓝 0) (𝓝 0) :=
    continuous_fst.tendsto 0
  have hmul : Tendsto (fun x : ℂ × (Fin ν → carayolTangentSpace F) ↦
      ellipticMultiplier gℝ z₀ * x.1) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun x : ℂ × (Fin ν → carayolTangentSpace F) ↦
        ellipticMultiplier gℝ z₀ * x.1 := continuous_const.mul continuous_fst
    have h := hcont.tendsto 0
    simpa using h
  have hne : ∀ᶠ ζ in 𝓝 (0 : ℂ), 1 - ζ ≠ 0 :=
    (continuous_const.sub continuous_id).continuousAt.eventually_ne (by simp)
  filter_upwards [hfst.eventually hne, hmul.eventually hne,
    hfst.eventually (eventually_carayolCayley_im_pos z₀),
    hmul.eventually (eventually_carayolCayley_im_pos z₀)] with x h1 h1' hζ hζ'
  rw [hDlin x]
  have hsm : gℝ • (⟨carayolCayley z₀ (ellipticMultiplier gℝ z₀ * x.1), hζ'⟩ : UpperHalfPlane) =
      ⟨carayolCayley z₀ x.1, hζ⟩ :=
    UpperHalfPlane.ext (carayolCayley_smul_ellipticMultiplier z₀ hg hfix h1 h1' hζ')
  have hoz : carayolSimilActUHP τ₀ hindef.1 o ⟨carayolCayley z₀ x.1, hζ⟩ =
      ⟨carayolCayley z₀ (ellipticMultiplier gℝ z₀ * x.1), hζ'⟩ := by
    rw [hact, inv_smul_eq_iff, hsm]
  refine ⟨hζ, hζ', hoz, fun i ↦ ?_⟩
  have hGx := carayolChartG_snd τ₀ z₀ (fun i ↦ carayolTanInv τ₀ z₀ (m₀ i)) x hζ i
  have hGy := carayolChartG_snd τ₀ z₀ (fun i ↦ carayolTanInv τ₀ z₀ (m₀ i))
    (ellipticMultiplier gℝ z₀ * x.1, fun i ↦ carayolCMActionLin τ₀ d z₀ (2 * cD i)
      (carayolRightMulLin d (Classical.choice hindef.1) z₀
        (quatMap (algebraMap F (cmCompositum F d)) γ.val) gℝ hg hfix hq₀ (x.2 i))) hζ' i
  have haff := carayol_chart_fiber_affine hindef o hb hrel (hcc i) Lat z₀ hz₀ (m₀ i) (hm₀ i)
    ⟨carayolCayley z₀ x.1, hζ⟩
  have hgau := carayol_chart_fiber_gauge hindef o hb hrel hg z₀ hfix hq₀ (hcc i)
    ⟨carayolCayley z₀ x.1, hζ⟩ (1 - x.1)⁻¹ (x.2 i)
  rw [hoz] at haff hgau
  have hsc : (1 - x.1)⁻¹ * (denom gℝ ((⟨carayolCayley z₀ (ellipticMultiplier gℝ z₀ * x.1),
      hζ'⟩ : UpperHalfPlane) : ℂ) / denom gℝ z₀) = (1 - ellipticMultiplier gℝ z₀ * x.1)⁻¹ := by
    have hξ : denom gℝ z₀ ≠ 0 := denom_ne_zero gℝ z₀
    have hA : denom gℝ (carayolCayley z₀ (ellipticMultiplier gℝ z₀ * x.1)) =
        denom gℝ z₀ * (1 - x.1) / (1 - ellipticMultiplier gℝ z₀ * x.1) := by
      rw [eq_div_iff h1']
      exact carayolCayley_denom_ellipticMultiplier z₀ gℝ h1'
    change (1 - x.1)⁻¹ * (denom gℝ (carayolCayley z₀ (ellipticMultiplier gℝ z₀ * x.1)) /
      denom gℝ z₀) = _
    rw [hA]
    field_simp
  refine (congrArg (· ∈ _) ?_).mp haff
  rw [hGy, hGx]
  change _ = carayolTanFwd τ₀ ⟨carayolCayley z₀ (ellipticMultiplier gℝ z₀ * x.1), hζ'⟩ _ +
      carayolChartGauge τ₀ (1 - ellipticMultiplier gℝ z₀ * x.1)⁻¹ _ -
    carayolCanonRightMul hindef hindef.1 d o ⟨carayolCayley z₀ x.1, hζ⟩
      (carayolCMActionLin τ₀ d ⟨carayolCayley z₀ x.1, hζ⟩ (cM i)
        (carayolTanFwd τ₀ ⟨carayolCayley z₀ x.1, hζ⟩ _ +
          carayolChartGauge τ₀ (1 - x.1)⁻¹ (x.2 i)))
  rw [map_add, map_add, hgau, hsc, add_sub_add_right_eq_sub]

end Linearize

end Lib.HilbertGalois.Carayol
