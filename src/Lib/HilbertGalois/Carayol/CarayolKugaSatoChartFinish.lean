module

public import Lib.HilbertGalois.Carayol.CarayolFiberCoincidence
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoCanonIso
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoChart
import Lib.HilbertGalois.Carayol.CarayolKugaSatoChartLinearize
import Lib.HilbertGalois.Carayol.CarayolKugaSatoChartMatch

/-!
# Linearized Coincidence Charts on a Canonical Orbit Cover (`CarayolKugaSatoChartFinish`)

Discharges the `hchart` hypothesis of `carayol_woodsHoleRealizationE_of_orbitCover` for an orbit
cover `C` of the `G'` Shimura curve whose action, fiber maps and period lattices are the canonical
ones (`carayolSimilActUHP`, `carayolCanonRightMul`, `ℤ`-spans of `carayolCanonPeriodMap`):

* `carayol_exists_chart_of_canon`: the chart `φ = carayolModuliChart ∘ carayolChartG` at a
  coincidence point `pt (z₀, g, m₀)` of a Hecke leg with fiber map `CM(cM)`, with
  `φ x ≫ u = φ (carayolRightCoincidenceDiff … cD x) ≫ c_leg` near `0`, from the contract relation
  `a • ι(γ) = b • o⁻¹`, `cM i * a = (2 * cD i) * b`, the identification
  `e₀ = Classical.choice hindef.1`, and holomorphy / immersivity of the moduli chart.
* `carayol_exists_chart_of_orbitClass`: the same on every point of `carayolOrbitClassSet`.
-/

@[expose] public section

noncomputable section

open Complex UpperHalfPlane Matrix NumberField Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology

namespace Lib.HilbertGalois.Carayol

section ChartFinish

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
  {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ} [Fact (d % 4 = 3)]
  [IsCMField (cmCompositum F d)]
  {R : Type} [CommRing R] [Algebra R ℂ] {W' Y : Over (Spec (CommRingCat.of R))} {ν : ℕ}

/-- **Linearized coincidence chart on a canonical orbit cover.** At a coincidence point
`pt (z₀, g, m₀)` of the Hecke leg `u` (translation by `hq`, fiber map `CM(cM)`) realized by
`o ∈ G'(ℚ)⁺` with `a • ι(γ) = b • o⁻¹`, `splitQuatToMat e₀ ι(γ) = gℝ`, `gℝ • z₀ = z₀` and
`cM i * a = (2 * cD i) * b`, there is a holomorphic chart `φ` with
`φ x ≫ u = φ (carayolRightCoincidenceDiff d e₀ z₀ (ellipticMultiplier gℝ z₀) ι(γ) gℝ … cD x) ≫
c_leg` near `0`. -/
theorem carayol_exists_chart_of_canon (hindef : D.IsIndefiniteCurveQuat τ₀)
    (C : CarayolOrbitCover (carayolSimilRatPos D d) (carayolSimilAdelic D d) UpperHalfPlane
      (carayolTangentSpace F) (New.Variety.PointsIn W' (CommAlgCat.of ℂ ℂ))
      (New.specOver R ℂ ⟶ Y) ν)
    (hCact : ∀ γ z, C.act γ z = carayolSimilActUHP τ₀ hindef.1 γ z)
    (hCρ : ∀ γ z v, C.ρ γ z v = carayolCanonRightMul hindef hindef.1 d γ z v)
    (Lat : carayolSimilAdelic D d → Set (carayolAlg D (cmCompositum F d)))
    (hCΛ : ∀ g z, C.Λ g z = (Submodule.span ℤ
      (carayolCanonPeriodMap d (Classical.choice hindef.1) z '' Lat g)).toAddSubgroup)
    (c_leg u : W' ⟶ Y) (hq : carayolSimilAdelic D d) (cM : Fin ν → 𝓞 (cmCompositum F d))
    (hc : ∀ a, (C.pt a).down ≫ c_leg = C.dat a)
    (hu : ∀ a, (C.pt a).down ≫ u =
      C.dat (a.1, a.2.1 * hq, fun i ↦ carayolCMActionLin τ₀ d a.1 (cM i) (a.2.2 i)))
    (g : carayolSimilAdelic D d) (o : carayolSimilRatPos D d) (k : carayolSimilAdelic D d)
    (hk : k ∈ C.K') (hg : C.ι o * (g * hq) * k = g)
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (he₀ : e₀ = Classical.choice hindef.1)
    {γ : D.Carrierˣ} {a b : cmCompositum F d} (hb : b ≠ 0)
    (hrel : a • quatMap (algebraMap F (cmCompositum F d)) γ.val =
      b • (o.1⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val)
    {gℝ : GL (Fin 2) ℝ} (hgdet : 0 < gℝ.det.val) (z₀ : UpperHalfPlane) (hfix : gℝ • z₀ = z₀)
    (hq₀ : splitQuatToMat F d e₀ (quatMap (algebraMap F (cmCompositum F d)) γ.val) =
      gℝ.val.map (algebraMap ℝ ℂ))
    (cD : Fin ν → 𝓞 (cmCompositum F d))
    (hcc : ∀ i, (cM i : cmCompositum F d) * a =
      ((2 * cD i : 𝓞 (cmCompositum F d)) : cmCompositum F d) * b)
    (m₀ : Fin ν → carayolTangentSpace F)
    (hm₀ : ∀ i, m₀ i - C.ρ o z₀ (carayolCMActionLin τ₀ d z₀ (cM i) (m₀ i)) ∈ C.Λ g z₀)
    (hΨ_hol : New.HolomorphicAt (fun p ↦ (carayolModuliChart C g z₀ p).left) ((z₀ : ℂ), m₀))
    (hΨ_imm : New.IsHolomorphicImmersionAt
      (fun p ↦ (carayolModuliChart C g z₀ p ≫ c_leg).left) ((z₀ : ℂ), m₀)) :
    ∃ φ : ℂ × (Fin ν → carayolTangentSpace F) → (New.specOver R ℂ ⟶ W'),
      φ 0 = (C.pt (z₀, g, m₀)).down ∧ New.HolomorphicAt (fun x ↦ (φ x).left) 0 ∧
      New.IsHolomorphicImmersionAt (fun x ↦ (φ x ≫ c_leg).left) 0 ∧
      ∀ᶠ x in 𝓝 (0 : ℂ × (Fin ν → carayolTangentSpace F)),
        φ x ≫ u = φ (carayolRightCoincidenceDiff d e₀ z₀ (ellipticMultiplier gℝ z₀)
          (quatMap (algebraMap F (cmCompositum F d)) γ.val) gℝ hgdet hfix hq₀ cD x) ≫ c_leg := by
  subst he₀
  have hG0 : carayolChartG τ₀ z₀ (fun i ↦ carayolTanInv τ₀ z₀ (m₀ i)) 0 = ((z₀ : ℂ), m₀) := by
    rw [carayolChartG_zero]
    exact Prod.ext rfl (funext fun i ↦ carayolTanFwd_inv τ₀ z₀ (m₀ i))
  have hm₀' (i : Fin ν) : m₀ i - carayolCanonRightMul hindef hindef.1 d o z₀
      (carayolCMActionLin τ₀ d z₀ (cM i) (m₀ i)) ∈
      Submodule.span ℤ (carayolCanonPeriodMap d (Classical.choice hindef.1) z₀ '' Lat g) := by
    have h := hm₀ i
    rw [hCρ, hCΛ] at h
    exact h
  refine carayol_exists_chart_of_gauge C c_leg u hq
    (fun i ↦ (carayolCMActionLin τ₀ d z₀ (cM i)).toAddMonoidHom) hc (fun a ↦ ?_) g o k hk hg
    z₀ m₀ (carayolChartG τ₀ z₀ (fun i ↦ carayolTanInv τ₀ z₀ (m₀ i)))
    (carayolChartH τ₀ z₀ (fun i ↦ carayolTanInv τ₀ z₀ (m₀ i)))
    (fun x ↦ carayolRightCoincidenceDiff d (Classical.choice hindef.1) z₀
      (ellipticMultiplier gℝ z₀) (quatMap (algebraMap F (cmCompositum F d)) γ.val) gℝ hgdet hfix
      hq₀ cD x)
    hG0 (analyticAt_carayolChartG τ₀ z₀ _) (differentiableAt_carayolChartH τ₀ z₀ _)
    (eventually_carayolChartH_G τ₀ z₀ _) ?_ (by rw [hG0]; exact hΨ_hol)
    (by rw [hG0]; exact hΨ_imm)
  · rw [hu a]
    refine congrArg C.dat (Prod.ext rfl (Prod.ext rfl (funext fun i ↦ ?_)))
    change carayolCMActionLin τ₀ d a.1 (cM i) (a.2.2 i) =
      carayolCMActionLin τ₀ d z₀ (cM i) (a.2.2 i)
    rw [carayolCMActionLin_indep a.1 z₀]
  · filter_upwards [carayol_chart_hgauge hindef o hb hrel hgdet z₀ hfix hq₀ cM cD hcc (Lat g) m₀
      hm₀'] with x hx
    obtain ⟨h₁, h₂, hact, hlat⟩ := hx
    refine ⟨h₁, h₂, (hCact _ _).trans hact, fun i ↦ ?_⟩
    have h := hlat i
    rw [carayolCMActionLin_indep _ z₀] at h
    rw [hCρ, hCΛ]
    exact h

/-- **Charts on an orbit class.** Every point `y` of the orbit class `carayolOrbitClassSet` of
`(c₀, o, z₀)` (fiber maps `carayolCanonRightMul o z₀ ∘ CM(cM)`) carries the linearized
coincidence chart of `carayol_exists_chart_of_canon`. -/
theorem carayol_exists_chart_of_orbitClass (hindef : D.IsIndefiniteCurveQuat τ₀)
    (C : CarayolOrbitCover (carayolSimilRatPos D d) (carayolSimilAdelic D d) UpperHalfPlane
      (carayolTangentSpace F) (New.Variety.PointsIn W' (CommAlgCat.of ℂ ℂ))
      (New.specOver R ℂ ⟶ Y) ν)
    (hCact : ∀ γ z, C.act γ z = carayolSimilActUHP τ₀ hindef.1 γ z)
    (hCρ : ∀ γ z v, C.ρ γ z v = carayolCanonRightMul hindef hindef.1 d γ z v)
    (Lat : carayolSimilAdelic D d → Set (carayolAlg D (cmCompositum F d)))
    (hCΛ : ∀ g z, C.Λ g z = (Submodule.span ℤ
      (carayolCanonPeriodMap d (Classical.choice hindef.1) z '' Lat g)).toAddSubgroup)
    {Q : Type} (c_leg : W' ⟶ Y) (u : Q → (W' ⟶ Y)) (h : Q → carayolSimilAdelic D d)
    (β : Q →₀ ℂ) (cM : Fin ν → 𝓞 (cmCompositum F d))
    (hc : ∀ a, (C.pt a).down ≫ c_leg = C.dat a)
    (hu : ∀ q a, (C.pt a).down ≫ u q =
      C.dat (a.1, a.2.1 * h q, fun i ↦ carayolCMActionLin τ₀ d a.1 (cM i) (a.2.2 i)))
    (c₀ : carayolSimilAdelic D d) (o : carayolSimilRatPos D d)
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (he₀ : e₀ = Classical.choice hindef.1)
    {γ : D.Carrierˣ} {a b : cmCompositum F d} (hb : b ≠ 0)
    (hrel : a • quatMap (algebraMap F (cmCompositum F d)) γ.val =
      b • (o.1⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val)
    {gℝ : GL (Fin 2) ℝ} (hgdet : 0 < gℝ.det.val) (z₀ : UpperHalfPlane) (hfix : gℝ • z₀ = z₀)
    (hq₀ : splitQuatToMat F d e₀ (quatMap (algebraMap F (cmCompositum F d)) γ.val) =
      gℝ.val.map (algebraMap ℝ ℂ))
    (cD : Fin ν → 𝓞 (cmCompositum F d))
    (hcc : ∀ i, (cM i : cmCompositum F d) * a =
      ((2 * cD i : 𝓞 (cmCompositum F d)) : cmCompositum F d) * b)
    (zref : UpperHalfPlane)
    (hΨ_hol : ∀ g m₀, New.HolomorphicAt (fun p ↦ (carayolModuliChart C g z₀ p).left)
      ((z₀ : ℂ), m₀))
    (hΨ_imm : ∀ g m₀, New.IsHolomorphicImmersionAt
      (fun p ↦ (carayolModuliChart C g z₀ p ≫ c_leg).left) ((z₀ : ℂ), m₀))
    (y : Σ _ : β.support, New.Variety.PointsIn W' (CommAlgCat.of ℂ ℂ))
    (hy : y ∈ carayolOrbitClassSet C.ι C.K' C.Λ C.pt h β c₀ o z₀
      (fun i ↦ (C.ρ o z₀).comp (carayolCMActionLin τ₀ d zref (cM i)).toAddMonoidHom)) :
    ∃ φ : ℂ × (Fin ν → carayolTangentSpace F) → (New.specOver R ℂ ⟶ W'),
      φ 0 = y.snd.down ∧ New.HolomorphicAt (fun x ↦ (φ x).left) 0 ∧
      New.IsHolomorphicImmersionAt (fun x ↦ (φ x ≫ c_leg).left) 0 ∧
      ∀ᶠ x in 𝓝 (0 : ℂ × (Fin ν → carayolTangentSpace F)),
        φ x ≫ u y.fst = φ (carayolRightCoincidenceDiff d e₀ z₀ (ellipticMultiplier gℝ z₀)
          (quatMap (algebraMap F (cmCompositum F d)) γ.val) gℝ hgdet hfix hq₀ cD x) ≫ c_leg := by
  obtain ⟨κ, hκ, m, hy, hmem, hm⟩ := hy
  have hk : (c₀⁻¹ * C.ι o * c₀ * κ * h y.1)⁻¹ * κ ∈ C.K' :=
    C.K'.mul_mem (C.K'.inv_mem hmem) hκ
  have hg : C.ι o * (c₀ * κ * h y.1) * ((c₀⁻¹ * C.ι o * c₀ * κ * h y.1)⁻¹ * κ) = c₀ * κ := by
    group
  obtain ⟨φ, hφ0, hhol, himm, hK⟩ := carayol_exists_chart_of_canon hindef C hCact hCρ Lat hCΛ
    c_leg (u y.1) (h y.1) cM hc (hu y.1) (c₀ * κ) o _ hk hg e₀ he₀ hb hrel hgdet z₀ hfix hq₀ cD
    hcc m (fun i ↦ by
      have hi := hm i
      rw [C.Λ_K c₀ z₀ κ hκ, carayolCMActionLin_indep z₀ zref]
      exact hi) (hΨ_hol _ m) (hΨ_imm _ m)
  exact ⟨φ, by rw [hφ0, hy], hhol, himm, hK⟩

end ChartFinish

end Lib.HilbertGalois.Carayol
