module

public import Lib.Cohomology.Etale.Basic
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoFiberSum
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Tactic.Lemma

/-!
# Linearized Coincidence Charts from a Holomorphic Gauge (`CarayolKugaSatoChart`)

Analytic core of the `h_chart` field of `CarayolFiberCoincidencePkgE` on an orbit-parametrized
cover `W'`:

* `carayol_isHolomorphicImmersionAt_comp`: a holomorphic immersion precomposed with an analytic map
  with injective derivative is a holomorphic immersion.
* `carayol_fderiv_injective_of_leftInverse`: an analytic map with a differentiable local left
  inverse has injective derivative.
* `carayolModuliChart`: the moduli chart `(z, m) ↦ pt (z, g, m)` of a `CarayolOrbitCover` over `ℍ`.
* `carayol_exists_chart_of_gauge`: if a gauge `G` (analytic, locally invertible, `G 0 = (z₀, m₀)`)
  conjugates the Hecke coincidence `(z, m) ↦ (o • z, ρ o z (Mcm m))` modulo the period lattice to
  the map `Dlin`, then `φ = carayolModuliChart ∘ G` is a chart with
  `φ x ≫ u = φ (Dlin x) ≫ c_leg` near `0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Lib.HilbertGalois.Carayol

section Chart

/-- A holomorphic immersion precomposed with an analytic map with injective derivative is a
holomorphic immersion. -/
theorem carayol_isHolomorphicImmersionAt_comp {X : Scheme} {P Q : Type} [New.FinComplexSpace P]
    [New.FinComplexSpace Q] {φ : Q → (Spec (CommRingCat.of ℂ) ⟶ X)} {g : P → Q} {v₀ : P}
    (hφ : New.IsHolomorphicImmersionAt φ (g v₀)) (hg : AnalyticAt ℂ g v₀)
    (hinj : ∀ v, fderiv ℂ g v₀ v = 0 → v = 0) :
    New.IsHolomorphicImmersionAt (fun v ↦ φ (g v)) v₀ := by
  refine ⟨hφ.1.comp hg, fun v hv ↦ hinj v (hφ.2 _ ?_)⟩
  rw [New.isFirstOrderConst_iff] at hv ⊢
  intro U s hU
  have hdiff : DifferentiableAt ℂ
      (fun w : Q ↦ New.PointFn.ofSection s (CommRingCat.of ℂ) (φ w)) (g v₀) :=
    (hφ.1 (New.PointFn.isRegularOn_ofSection s) hU).2.differentiableAt
  have h0 := hv U s hU
  change fderiv ℂ ((fun w : Q ↦ New.PointFn.ofSection s (CommRingCat.of ℂ) (φ w)) ∘ g) v₀ v = 0
    at h0
  rw [fderiv_comp v₀ hdiff hg.differentiableAt] at h0
  exact h0

/-- A map with a differentiable local left inverse has injective derivative. -/
theorem carayol_fderiv_injective_of_leftInverse {P Q : Type} [NormedAddCommGroup P]
    [NormedSpace ℂ P] [NormedAddCommGroup Q] [NormedSpace ℂ Q] {G : P → Q} {H : Q → P} {v₀ : P}
    (hG : DifferentiableAt ℂ G v₀) (hH : DifferentiableAt ℂ H (G v₀))
    (hHG : ∀ᶠ x in nhds v₀, H (G x) = x) (v : P) (hv : fderiv ℂ G v₀ v = 0) : v = 0 := by
  have hcomp : fderiv ℂ (H ∘ G) v₀ = (fderiv ℂ H (G v₀)).comp (fderiv ℂ G v₀) :=
    fderiv_comp v₀ hH hG
  have hid : fderiv ℂ (H ∘ G) v₀ = ContinuousLinearMap.id ℂ P := by
    have hEq : (H ∘ G) =ᶠ[nhds v₀] id := hHG
    rw [hEq.fderiv_eq]; exact fderiv_id
  have h1 := congrArg (fun L : P →L[ℂ] P ↦ L v) (hcomp.symm.trans hid)
  simp only [ContinuousLinearMap.comp_apply, hv, map_zero, ContinuousLinearMap.id_apply] at h1
  exact h1.symm

variable {R : Type} [CommRing R] [Algebra R ℂ] {W' Y : Over (Spec (CommRingCat.of R))}
  {V : Type} [New.FinComplexSpace V] {ν : ℕ} {Γ Gad : Type} [Group Γ] [Group Gad]

/-- Moduli chart `(z, m) ↦ pt (z, g, m)` of an orbit cover over `ℍ`, extended by the value at
`z₀` outside the upper half-plane. -/
def carayolModuliChart
    (C : CarayolOrbitCover Γ Gad UpperHalfPlane V (New.Variety.PointsIn W' (CommAlgCat.of ℂ ℂ))
      (New.specOver R ℂ ⟶ Y) ν)
    (g : Gad) (z₀ : UpperHalfPlane) (p : ℂ × (Fin ν → V)) : New.specOver R ℂ ⟶ W' :=
  if hw : 0 < p.1.im then (C.pt (⟨p.1, hw⟩, g, p.2)).down else (C.pt (z₀, g, p.2)).down

lemma carayolModuliChart_of_pos
    (C : CarayolOrbitCover Γ Gad UpperHalfPlane V (New.Variety.PointsIn W' (CommAlgCat.of ℂ ℂ))
      (New.specOver R ℂ ⟶ Y) ν)
    (g : Gad) (z₀ : UpperHalfPlane) (p : ℂ × (Fin ν → V)) (hw : 0 < p.1.im) :
    carayolModuliChart C g z₀ p = (C.pt (⟨p.1, hw⟩, g, p.2)).down := by
  have key : ∀ (c : Prop) [inst : Decidable c] (t : c → (New.specOver R ℂ ⟶ W'))
      (e : ¬c → (New.specOver R ℂ ⟶ W')) (hc : c), dite c t e = t hc := fun c inst t e hc ↦ by
    cases inst with
    | isTrue h => rfl
    | isFalse h => exact absurd hc h
  exact key _ _ _ hw

/-- **Chart from a holomorphic gauge.** Let `y₀ = pt (z₀, g, m₀)` be a coincidence point of the
Hecke leg `u` (translation by `hq`, fiber map `Mcm`) realized by `o` (`ι o * (g * hq) * k = g`).
If the gauge `G` is analytic with a differentiable local left inverse `H`, `G 0 = (z₀, m₀)`, and
`G` conjugates the coincidence map to `Dlin` modulo the period lattice (`hgauge`), then
`φ = carayolModuliChart C g z₀ ∘ G` satisfies the chart identity `φ x ≫ u = φ (Dlin x) ≫ c_leg`
near `0`, is holomorphic, and `φ ≫ c_leg` is an immersion whenever the moduli chart is. -/
theorem carayol_exists_chart_of_gauge
    (C : CarayolOrbitCover Γ Gad UpperHalfPlane V (New.Variety.PointsIn W' (CommAlgCat.of ℂ ℂ))
      (New.specOver R ℂ ⟶ Y) ν)
    (c_leg u : W' ⟶ Y) (hq : Gad) (Mcm : Fin ν → V →+ V)
    (hc : ∀ a, (C.pt a).down ≫ c_leg = C.dat a)
    (hu : ∀ a, (C.pt a).down ≫ u = C.dat (a.1, a.2.1 * hq, fun i ↦ Mcm i (a.2.2 i)))
    (g : Gad) (o : Γ) (k : Gad) (hk : k ∈ C.K') (hg : C.ι o * (g * hq) * k = g)
    (z₀ : UpperHalfPlane) (m₀ : Fin ν → V)
    (G H Dlin : ℂ × (Fin ν → V) → ℂ × (Fin ν → V))
    (hG0 : G 0 = ((z₀ : ℂ), m₀)) (hG : AnalyticAt ℂ G 0) (hH : DifferentiableAt ℂ H (G 0))
    (hHG : ∀ᶠ x in nhds (0 : ℂ × (Fin ν → V)), H (G x) = x)
    (hgauge : ∀ᶠ x in nhds (0 : ℂ × (Fin ν → V)),
      ∃ (h₁ : 0 < (G x).1.im) (h₂ : 0 < (G (Dlin x)).1.im),
        C.act o ⟨(G x).1, h₁⟩ = ⟨(G (Dlin x)).1, h₂⟩ ∧
        ∀ i, (G (Dlin x)).2 i - C.ρ o ⟨(G x).1, h₁⟩ (Mcm i ((G x).2 i)) ∈
          C.Λ g ⟨(G (Dlin x)).1, h₂⟩)
    (hΨ_hol : New.HolomorphicAt (fun p ↦ (carayolModuliChart C g z₀ p).left) (G 0))
    (hΨ_imm : New.IsHolomorphicImmersionAt
      (fun p ↦ (carayolModuliChart C g z₀ p ≫ c_leg).left) (G 0)) :
    ∃ φ : ℂ × (Fin ν → V) → (New.specOver R ℂ ⟶ W'),
      φ 0 = (C.pt (z₀, g, m₀)).down ∧ New.HolomorphicAt (fun x ↦ (φ x).left) 0 ∧
      New.IsHolomorphicImmersionAt (fun x ↦ (φ x ≫ c_leg).left) 0 ∧
      ∀ᶠ x in nhds (0 : ℂ × (Fin ν → V)), φ x ≫ u = φ (Dlin x) ≫ c_leg := by
  refine ⟨fun x ↦ carayolModuliChart C g z₀ (G x), ?_, hΨ_hol.comp hG,
    carayol_isHolomorphicImmersionAt_comp
      (φ := fun p ↦ (carayolModuliChart C g z₀ p ≫ c_leg).left) (g := G) hΨ_imm hG
      (carayol_fderiv_injective_of_leftInverse (G := G) (H := H) hG.differentiableAt hH hHG),
    ?_⟩
  · have him : 0 < (G 0).1.im := by rw [hG0]; exact z₀.im_pos
    have hpt : ((⟨(G 0).1, him⟩ : UpperHalfPlane), g, (G 0).2) = (z₀, g, m₀) := by
      refine Prod.ext (UpperHalfPlane.ext ?_) (Prod.ext rfl ?_)
      · change (G 0).1 = (z₀ : ℂ); rw [hG0]
      · change (G 0).2 = m₀; rw [hG0]
    change carayolModuliChart C g z₀ (G 0) = _
    rw [carayolModuliChart_of_pos C g z₀ (G 0) him, hpt]
  · filter_upwards [hgauge] with x hx
    obtain ⟨h₁, h₂, hact, hlat⟩ := hx
    rw [carayolModuliChart_of_pos C g z₀ (G x) h₁, carayolModuliChart_of_pos C g z₀ (G (Dlin x)) h₂]
    exact ((hu _).trans ((C.dat_eq_iff _ _).mpr ⟨o, k, hk, hact, hg, hlat⟩)).trans (hc _).symm

end Chart

end Lib.HilbertGalois.Carayol
