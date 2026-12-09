module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.C0CanonChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.CanonTameCuspLocus
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinFibreUnr
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinNorm
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinNormIntegral
import Mathlib.Tactic.HaveI

/-!
# Dominance, Surjectivity, and Transparent Cusp Properties for `Z0JNormUnr` (`Z0JoinSurj`)

1. Dominance and surjectivity of the global self-normalized join projections
   `z0NormToC0Norm` and `z0NormToBaseNorm`, and their `O_unr` base changes
   `z0NormUnrToC0NormUnr` and `z0NormUnrToBaseNormUnr`.
2. Cusp-locus membership (`c0CanonChart_c_mem_cuspLocus`), stalk Krull-dimension bound
   (`ringKrullDim_stalk_le_c0CanonChart`), and cusp-fibre finiteness
   (`finite_preimage_z0NormUnrToC0NormUnr_c0CanonChart`) for the transparent chart
   `c0CanonChart U hg c`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsLocalRing Limits NumberField Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section Z0JoinSurj

private lemma isDominant_selfNormMap {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y] (f : X ⟶ Y) [IsDominant f] :
    IsDominant (selfNormMap f) := by
  have h1 : selfNormGen X ≫ selfNormMap f = Spec.map f.functionFieldMap ≫ selfNormGen Y :=
    selfNormGen_selfNormMap f
  have h2 : IsDominant (selfNormGen Y) := by dsimp only [selfNormGen]; infer_instance
  have : IsDominant (selfNormGen X ≫ selfNormMap f) := by
    rw [h1]
    exact ⟨h2.denseRange.comp (Function.Surjective.denseRange fun x ↦
      ⟨IsLocalRing.closedPoint _, Subsingleton.elim _ _⟩) (selfNormGen Y).continuous⟩
  exact IsDominant.of_comp (selfNormGen X) (selfNormMap f)

private lemma surjective_of_isProper_of_isDominant {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsProper f] [hf : IsDominant f] : Function.Surjective f := by
  have hcl : IsClosed (Set.range f) := f.isClosedMap.isClosed_range
  rw [← Set.range_eq_univ, ← hcl.closure_eq]
  exact hf.denseRange.closure_range

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

theorem isDominant_z0NormToC0Norm (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) : IsDominant (z0NormToC0Norm U 𝔫 ch) := by
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have := isIntegral_C0aug U.G ch.c_q
  have := isDominant_joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  exact isDominant_selfNormMap (joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left

theorem isDominant_z0NormToBaseNorm (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) : IsDominant (z0NormToBaseNorm U 𝔫 ch) := by
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have := isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
  have := isDominant_joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  exact isDominant_selfNormMap (joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left

theorem surjective_z0NormToC0Norm (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) : Function.Surjective (z0NormToC0Norm U 𝔫 ch) := by
  have := isProper_z0NormToC0Norm U 𝔫 ch
  have := isDominant_z0NormToC0Norm U 𝔫 ch
  exact surjective_of_isProper_of_isDominant _

theorem surjective_z0NormToBaseNorm (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) : Function.Surjective (z0NormToBaseNorm U 𝔫 ch) := by
  have := isProper_z0NormToBaseNorm U 𝔫 ch
  have := isDominant_z0NormToBaseNorm U 𝔫 ch
  exact surjective_of_isProper_of_isDominant _

theorem surjective_z0NormUnrToC0NormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) :
    Function.Surjective (z0NormUnrToC0NormUnr U 𝔫 ch) := by
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have := isIntegral_C0aug U.G ch.c_q
  have : Surjective (z0NormToC0Norm U 𝔫 ch) := ⟨surjective_z0NormToC0Norm U 𝔫 ch⟩
  exact (MorphismProperty.of_isPullback (P := @Surjective)
    (isPullback_z0NormUnrToC0NormUnr U 𝔫 ch) inferInstance).surj

theorem surjective_z0NormUnrToBaseNormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) :
    Function.Surjective (z0NormUnrToBaseNormUnr U 𝔫 ch) := by
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have := isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
  have : Surjective (z0NormToBaseNorm U 𝔫 ch) := ⟨surjective_z0NormToBaseNorm U 𝔫 ch⟩
  exact (MorphismProperty.of_isPullback (P := @Surjective)
    (isPullback_z0NormUnrToBaseNormUnr U 𝔫 ch) inferInstance).surj

theorem isDominant_z0NormUnrToC0NormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) : IsDominant (z0NormUnrToC0NormUnr U 𝔫 ch) :=
  ⟨(surjective_z0NormUnrToC0NormUnr U 𝔫 ch).denseRange⟩

theorem isDominant_z0NormUnrToBaseNormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) : IsDominant (z0NormUnrToBaseNormUnr U 𝔫 ch) :=
  ⟨(surjective_z0NormUnrToBaseNormUnr U 𝔫 ch).denseRange⟩

/-- The cusp point of `c0CanonChart U hg c` maps into `rmAugCuspLocus (U.G.C0_aug c)`. -/
theorem c0CanonChart_c_mem_cuspLocus (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI := isIntegral_C0aug U.G c
    selfNormTo (U.G.C0_aug c).scheme.left
        (normUnrToNorm U (U.G.C0_aug c).scheme.hom (c0CanonChart U hg c).c) ∈
      rmAugCuspLocus (U.G.C0_aug c) := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  have := isIntegral_C0aug U.G c
  rw [c0CanonChart, c0ChartOf_c]
  have hcomm :
      tameUnrToC0NormUnr U c ≫ normUnrToNorm U (U.G.C0_aug c).scheme.hom =
        prY_tame_unr U c ≫ tameToC0Norm U.G c :=
    (isPullback_tameUnrToC0NormUnr U c).w.symm
  rw [← Scheme.Hom.comp_apply (f := tameUnrToC0NormUnr U c), hcomm, Scheme.Hom.comp_apply,
    ← Scheme.Hom.comp_apply (f := tameToC0Norm U.G c), tameToC0Norm_selfNormTo U.G c]
  exact canonYTameUnrChart_c_mem_cuspLocus U hg c

/-- Fibre finiteness of `z0NormUnrToC0NormUnr` over the cusp point `(c0CanonChart U hg ch.c_q).c`. -/
theorem finite_preimage_z0NormUnrToC0NormUnr_c0CanonChart
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    (z0NormUnrToC0NormUnr U 𝔫 ch ⁻¹' {(c0CanonChart U hg ch.c_q).c}).Finite := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  exact finite_preimage_z0NormUnrToC0NormUnr U 𝔫 ch (c0CanonChart_c_mem_cuspLocus U hg ch.c_q)

/-- Stalk Krull-dimension bound at the cusp point of `c0CanonChart U hg c`. -/
theorem ringKrullDim_stalk_le_c0CanonChart (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    ringKrullDim ((C0NormUnr U c).presheaf.stalk (c0CanonChart U hg c).c) ≤
      ringKrullDim (c0CanonChart U hg c).T := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  exact ringKrullDim_stalk_le_c0ChartOf U c (canonYTameUnrChart U hg c)
    (ringKrullDim_stalk_le_canonYTameUnrChart U hg c)

end Z0JoinSurj

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
