module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.C0NormChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspChoice
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspZ0QExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspZ0QExpBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitBaseNorm
import Mathlib.Tactic.HaveI

/-!
# Normalized General-Cusp Join `Z0JNormUnr` and Its Projections (`Z0JoinNorm`)

For a general-cusp choice `ch`:
1. `Z0JNormUnr U 𝔫 ch := normUnr U (Z0JoinGlob ...).scheme.hom` (normal, locally Noetherian,
   proper over `Spec O_unr`).
2. `z0NormUnrToC0NormUnr : Z0JNormUnr ⟶ C0NormUnr U ch.c_q` and
   `z0NormUnrToBaseNormUnr : Z0JNormUnr ⟶ normUnr U (orbitBaseBase U.G 𝔫 ch.c₀)`, both proper and
   over `Spec O_unr`, induced by `selfNormMap` of `joinToC0` / `joinToBase`.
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

section Z0JoinNorm

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `O_unr`-base change of the normalized join. -/
abbrev Z0JNormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) : Scheme.{0} :=
  letI := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  normUnr U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom

/-- Structure morphism `Z0JNormUnr ⟶ Spec O_unr`. -/
abbrev Z0JNormUnrBase (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    Z0JNormUnr U 𝔫 ch ⟶ Spec (.of U.S.OUnr) :=
  letI := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  normUnrBase U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom

/-- `selfNorm Z0JoinGlob ⟶ selfNorm (C0_aug c_q)`. -/
def z0NormToC0Norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
    letI := isIntegral_C0aug U.G ch.c_q
    selfNorm (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left ⟶
      selfNorm (U.G.C0_aug ch.c_q).scheme.left :=
  letI := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  letI := isIntegral_C0aug U.G ch.c_q
  letI := isDominant_joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  selfNormMap (joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left

/-- `selfNorm Z0JoinGlob ⟶ selfNorm (orbitBaseScheme c₀)`. -/
def z0NormToBaseNorm (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
    letI := isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
    selfNorm (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left ⟶
      selfNorm (orbitBaseScheme U.G 𝔫 ch.c₀) :=
  letI := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  letI := isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
  letI := isDominant_joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  selfNormMap (joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left

theorem z0NormToC0Norm_base (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
    letI := isIntegral_C0aug U.G ch.c_q
    (selfNormTo (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left ≫
        (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom) ≫ 𝟙 _ =
      z0NormToC0Norm U 𝔫 ch ≫
        (selfNormTo (U.G.C0_aug ch.c_q).scheme.left ≫ (U.G.C0_aug ch.c_q).scheme.hom) := by
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have := isIntegral_C0aug U.G ch.c_q
  have := isDominant_joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  rw [Category.comp_id, ← Category.assoc, z0NormToC0Norm, selfNormMap_selfNormTo, Category.assoc,
    Over.w (joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q)]

theorem z0NormToBaseNorm_base (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
    letI := isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
    (selfNormTo (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left ≫
        (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom) ≫ 𝟙 _ =
      z0NormToBaseNorm U 𝔫 ch ≫
        (selfNormTo (orbitBaseScheme U.G 𝔫 ch.c₀) ≫ orbitBaseBase U.G 𝔫 ch.c₀) := by
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have := isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
  have := isDominant_joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  rw [Category.comp_id, ← Category.assoc, z0NormToBaseNorm, selfNormMap_selfNormTo, Category.assoc,
    Over.w (joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q)]

/-- `Z0JNormUnr ⟶ C0NormUnr U c_q`. -/
def z0NormUnrToC0NormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    Z0JNormUnr U 𝔫 ch ⟶ C0NormUnr U ch.c_q :=
  pullback.map _ _ _ _ (z0NormToC0Norm U 𝔫 ch) (𝟙 _) (𝟙 _) (z0NormToC0Norm_base U 𝔫 ch)
    (by rw [Category.comp_id, Category.id_comp])

/-- `Z0JNormUnr ⟶ normUnr U (orbitBaseBase c₀)`. -/
def z0NormUnrToBaseNormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI := isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
    Z0JNormUnr U 𝔫 ch ⟶ normUnr U (orbitBaseBase U.G 𝔫 ch.c₀) :=
  pullback.map _ _ _ _ (z0NormToBaseNorm U 𝔫 ch) (𝟙 _) (𝟙 _) (z0NormToBaseNorm_base U 𝔫 ch)
    (by rw [Category.comp_id, Category.id_comp])

theorem z0NormUnrToC0NormUnr_base (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    z0NormUnrToC0NormUnr U 𝔫 ch ≫ C0NormUnrBase U ch.c_q = Z0JNormUnrBase U 𝔫 ch := by
  dsimp only [z0NormUnrToC0NormUnr, C0NormUnrBase, normUnrBase]
  rw [pullback.lift_snd, Category.comp_id]

theorem z0NormUnrToBaseNormUnr_base (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI := isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
    z0NormUnrToBaseNormUnr U 𝔫 ch ≫ normUnrBase U (orbitBaseBase U.G 𝔫 ch.c₀) =
      Z0JNormUnrBase U 𝔫 ch := by
  dsimp only [z0NormUnrToBaseNormUnr, normUnrBase]
  rw [pullback.lift_snd, Category.comp_id]

theorem isProper_Z0JNormUnrBase (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    IsProper (Z0JNormUnrBase U 𝔫 ch) := by
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have := isProper_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  exact isProper_normUnrBase U _

theorem isProper_z0NormUnrToC0NormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    IsProper (z0NormUnrToC0NormUnr U 𝔫 ch) := by
  have := isProper_Z0JNormUnrBase U 𝔫 ch
  have := isIntegral_C0aug U.G ch.c_q
  have : IsProper (U.G.C0_aug ch.c_q).scheme.hom := isProper_rmAugNullClosure _
  have : IsProper (C0NormUnrBase U ch.c_q) := isProper_normUnrBase U _
  have : IsProper (z0NormUnrToC0NormUnr U 𝔫 ch ≫ C0NormUnrBase U ch.c_q) := by
    rw [z0NormUnrToC0NormUnr_base]; infer_instance
  exact IsProper.of_comp _ (C0NormUnrBase U ch.c_q)

theorem isProper_z0NormUnrToBaseNormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    IsProper (z0NormUnrToBaseNormUnr U 𝔫 ch) := by
  have := isProper_Z0JNormUnrBase U 𝔫 ch
  have := isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
  have : IsProper (orbitBaseBase U.G 𝔫 ch.c₀) := isProper_orbitBaseBase U.G 𝔫 ch.c₀
  have : IsProper (normUnrBase U (orbitBaseBase U.G 𝔫 ch.c₀)) := isProper_normUnrBase U _
  have : IsProper (z0NormUnrToBaseNormUnr U 𝔫 ch ≫ normUnrBase U (orbitBaseBase U.G 𝔫 ch.c₀)) := by
    rw [z0NormUnrToBaseNormUnr_base]; infer_instance
  exact IsProper.of_comp _ (normUnrBase U (orbitBaseBase U.G 𝔫 ch.c₀))

end Z0JoinNorm

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
