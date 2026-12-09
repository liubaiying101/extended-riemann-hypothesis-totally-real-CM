module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.C0CanonChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinNorm
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinSurj
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinFibreUnr
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.HaveI

/-!
# Base-Side Cusp Fibre Finiteness over `c0CanonChart`

Proves `finite_preimage_z0NormUnrToBaseNormUnr_of_c0`: any point `y : Z0JNormUnr U 𝔫 ch` mapping
to the transparent `C0`-cusp `(c0CanonChart U hg ch.c_q).c` has a finite fibre under
`z0NormUnrToBaseNormUnr U 𝔫 ch` containing `y`, via the `GoodReductionCover` cusp dichotomy on
`Z0JoinGlob`.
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

section Z0BaseFibre

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Any point `y : Z0JNormUnr U 𝔫 ch` mapping to `(c0CanonChart U hg ch.c_q).c` has a finite
fibre under `z0NormUnrToBaseNormUnr U 𝔫 ch` at `z0NormUnrToBaseNormUnr U 𝔫 ch y`. -/
theorem finite_preimage_z0NormUnrToBaseNormUnr_of_c0
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) (y : Z0JNormUnr U 𝔫 ch)
    (hy :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      z0NormUnrToC0NormUnr U 𝔫 ch y = (c0CanonChart U hg ch.c_q).c) :
    (z0NormUnrToBaseNormUnr U 𝔫 ch ⁻¹' {z0NormUnrToBaseNormUnr U 𝔫 ch y}).Finite := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let Z0 := (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have := isIntegral_C0aug U.G ch.c_q
  have := isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
  have := isDominant_joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  have := isDominant_joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  let z : Z0 := selfNormTo Z0
    (normUnrToNorm U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom y)
  have hz_C0 : (joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left z =
      selfNormTo (U.G.C0_aug ch.c_q).scheme.left
        (normUnrToNorm U (U.G.C0_aug ch.c_q).scheme.hom (z0NormUnrToC0NormUnr U 𝔫 ch y)) := by
    dsimp only [z]
    rw [← Scheme.Hom.comp_apply,
      ← selfNormMap_selfNormTo (joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left,
      ← z0NormToC0Norm, Scheme.Hom.comp_apply,
      ← Scheme.Hom.comp_apply (f := normUnrToNorm U _),
      (isPullback_z0NormUnrToC0NormUnr U 𝔫 ch).w,
      Scheme.Hom.comp_apply]
  have hz_C0_mem : ((Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).proj (.inr ())).left z ∈
      rmAugCuspLocus (U.G.C0_aug ch.c_q) := by
    change (joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left z ∈ rmAugCuspLocus (U.G.C0_aug ch.c_q)
    rw [hz_C0, hy]
    exact c0CanonChart_c_mem_cuspLocus U hg ch.c_q
  let j₀ : OrbitG0 U.G 𝔫 ch.c₀ × OrbitQ 𝔫 := (1, 1)
  have hz_inl : ((Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).proj (.inl j₀)).left z ∈
      rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 ch.c₀ j₀.2)) := by
    by_contra hnot
    exact forall_not_mem_cuspLocus_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2 z
      (.inl j₀) hnot (.inr ()) hz_C0_mem
  have hz_base_eq : (joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left z =
      selfNormTo (orbitBaseScheme U.G 𝔫 ch.c₀)
        (normUnrToNorm U (orbitBaseBase U.G 𝔫 ch.c₀) (z0NormUnrToBaseNormUnr U 𝔫 ch y)) := by
    dsimp only [z]
    rw [← Scheme.Hom.comp_apply,
      ← selfNormMap_selfNormTo (joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left,
      ← z0NormToBaseNorm, Scheme.Hom.comp_apply,
      ← Scheme.Hom.comp_apply (f := normUnrToNorm U _),
      (isPullback_z0NormUnrToBaseNormUnr U 𝔫 ch).w,
      Scheme.Hom.comp_apply]
  have hz_base_mem : ((orbitBaseClosure U.G 𝔫 ch.c₀).proj j₀).left
        (selfNormTo (orbitBaseScheme U.G 𝔫 ch.c₀)
          (normUnrToNorm U (orbitBaseBase U.G 𝔫 ch.c₀) (z0NormUnrToBaseNormUnr U 𝔫 ch y))) ∈
      rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 ch.c₀ j₀.2)) := by
    rw [← hz_base_eq, ← Scheme.Hom.comp_apply, ← Over.comp_left,
      joinToBase_proj U.G 𝔫 ch.c₀ ch.c_q ch.g_q j₀]
    exact hz_inl
  exact finite_preimage_z0NormUnrToBaseNormUnr U 𝔫 ch ⟨j₀, hz_base_mem⟩

end Z0BaseFibre

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
