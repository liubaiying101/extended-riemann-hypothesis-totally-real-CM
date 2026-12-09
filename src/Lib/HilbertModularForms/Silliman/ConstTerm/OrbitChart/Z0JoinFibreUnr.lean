module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinFibre
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinNorm
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# `O_unr`-Level Cusp-Fibre Finiteness for `Z0JNormUnr` (`Z0JoinFibreUnr`)

Properness of the self-normalized join projections, the base-change pullback squares, and transfer
of cusp-fibre finiteness to `z0NormUnrToC0NormUnr` / `z0NormUnrToBaseNormUnr` via Zariski's Main
Theorem; plus `c0NormChart_c_mem_cuspLocus`.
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

section Z0JoinFibreUnr

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

theorem isProper_z0NormToC0Norm (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) : IsProper (z0NormToC0Norm U 𝔫 ch) := by
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have := isIntegral_C0aug U.G ch.c_q
  have := isDominant_joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  have : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  have : IsProper (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom :=
    isProper_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  have : IsProper (U.G.C0_aug ch.c_q).scheme.hom := isProper_rmAugNullClosure _
  have := isFinite_selfNormTo (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left
    (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom
  have := isFinite_selfNormTo (U.G.C0_aug ch.c_q).scheme.left (U.G.C0_aug ch.c_q).scheme.hom
  have : IsProper (joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left :=
    isProper_joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  have : IsProper (z0NormToC0Norm U 𝔫 ch ≫ selfNormTo (U.G.C0_aug ch.c_q).scheme.left) := by
    rw [z0NormToC0Norm, selfNormMap_selfNormTo]
    exact MorphismProperty.comp_mem @IsProper _ _ inferInstance inferInstance
  exact IsProper.of_comp _ (selfNormTo (U.G.C0_aug ch.c_q).scheme.left)

theorem isProper_z0NormToBaseNorm (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) : IsProper (z0NormToBaseNorm U 𝔫 ch) := by
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have := isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
  have := isDominant_joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  have : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  have : IsProper (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom :=
    isProper_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  have : IsProper (orbitBaseBase U.G 𝔫 ch.c₀) := isProper_orbitBaseBase U.G 𝔫 ch.c₀
  have := isFinite_selfNormTo (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left
    (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom
  have := isFinite_selfNormTo (orbitBaseScheme U.G 𝔫 ch.c₀) (orbitBaseBase U.G 𝔫 ch.c₀)
  have : IsProper (joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left :=
    isProper_joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  have : IsProper (z0NormToBaseNorm U 𝔫 ch ≫ selfNormTo (orbitBaseScheme U.G 𝔫 ch.c₀)) := by
    rw [z0NormToBaseNorm, selfNormMap_selfNormTo]
    exact MorphismProperty.comp_mem @IsProper _ _ inferInstance inferInstance
  exact IsProper.of_comp _ (selfNormTo (orbitBaseScheme U.G 𝔫 ch.c₀))

theorem isPullback_z0NormUnrToC0NormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
    letI := isIntegral_C0aug U.G ch.c_q
    IsPullback (normUnrToNorm U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom)
      (z0NormUnrToC0NormUnr U 𝔫 ch) (z0NormToC0Norm U 𝔫 ch)
      (normUnrToNorm U (U.G.C0_aug ch.c_q).scheme.hom) := by
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have := isIntegral_C0aug U.G ch.c_q
  let g₁ := selfNormTo (U.G.C0_aug ch.c_q).scheme.left ≫ (U.G.C0_aug ch.c_q).scheme.hom
  let g₀ := selfNormTo (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left ≫
    (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom
  have hbig : IsPullback (Z0JNormUnrBase U 𝔫 ch)
      (normUnrToNorm U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom) (gUnr U)
      (z0NormToC0Norm U 𝔫 ch ≫ g₁) := by
    have h := (IsPullback.of_hasPullback g₀ (gUnr U)).flip
    convert h using 1
    simpa only [Category.comp_id] using (z0NormToC0Norm_base U 𝔫 ch).symm
  have hright : IsPullback (C0NormUnrBase U ch.c_q)
      (normUnrToNorm U (U.G.C0_aug ch.c_q).scheme.hom) (gUnr U) g₁ :=
    (IsPullback.of_hasPullback g₁ (gUnr U)).flip
  have hcomm : z0NormUnrToC0NormUnr U 𝔫 ch ≫ normUnrToNorm U (U.G.C0_aug ch.c_q).scheme.hom =
      normUnrToNorm U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom ≫
        z0NormToC0Norm U 𝔫 ch := by
    dsimp only [z0NormUnrToC0NormUnr, normUnrToNorm]; rw [pullback.lift_fst]
  exact (IsPullback.of_right ((z0NormUnrToC0NormUnr_base U 𝔫 ch) ▸ hbig) hcomm hright).flip

theorem isPullback_z0NormUnrToBaseNormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
    letI := isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
    IsPullback (normUnrToNorm U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom)
      (z0NormUnrToBaseNormUnr U 𝔫 ch) (z0NormToBaseNorm U 𝔫 ch)
      (normUnrToNorm U (orbitBaseBase U.G 𝔫 ch.c₀)) := by
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have := isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
  let g₁ := selfNormTo (orbitBaseScheme U.G 𝔫 ch.c₀) ≫ orbitBaseBase U.G 𝔫 ch.c₀
  let g₀ := selfNormTo (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left ≫
    (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom
  have hbig : IsPullback (Z0JNormUnrBase U 𝔫 ch)
      (normUnrToNorm U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom) (gUnr U)
      (z0NormToBaseNorm U 𝔫 ch ≫ g₁) := by
    have h := (IsPullback.of_hasPullback g₀ (gUnr U)).flip
    convert h using 1
    simpa only [Category.comp_id] using (z0NormToBaseNorm_base U 𝔫 ch).symm
  have hright : IsPullback (normUnrBase U (orbitBaseBase U.G 𝔫 ch.c₀))
      (normUnrToNorm U (orbitBaseBase U.G 𝔫 ch.c₀)) (gUnr U) g₁ :=
    (IsPullback.of_hasPullback g₁ (gUnr U)).flip
  have hcomm : z0NormUnrToBaseNormUnr U 𝔫 ch ≫ normUnrToNorm U (orbitBaseBase U.G 𝔫 ch.c₀) =
      normUnrToNorm U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom ≫
        z0NormToBaseNorm U 𝔫 ch := by
    dsimp only [z0NormUnrToBaseNormUnr, normUnrToNorm]; rw [pullback.lift_fst]
  exact (IsPullback.of_right ((z0NormUnrToBaseNormUnr_base U 𝔫 ch) ▸ hbig) hcomm hright).flip

private lemma finite_preimage_of_isPullback_of_isProper
    {X' Y' X Y : Scheme.{0}} {pX : X' ⟶ X} {g : X' ⟶ Y'} {f : X ⟶ Y} {pY : Y' ⟶ Y}
    (hpb : IsPullback pX g f pY) [IsProper f] {y' : Y'}
    (hfib : (f ⁻¹' {pY y'}).Finite) : (g ⁻¹' {y'}).Finite := by
  obtain ⟨V, hz₀V, hfin_V⟩ :=
    exists_isFinite_morphismRestrict_of_finite_preimage_singleton f (pY y') hfib
  let fV : (f ⁻¹ᵁ V).toScheme ⟶ V.toScheme := f ∣_ V
  let W : Y'.Opens := pY ⁻¹ᵁ V
  let gW : (g ⁻¹ᵁ W).toScheme ⟶ W.toScheme := g ∣_ W
  have hpb_le : g ⁻¹ᵁ W ≤ pX ⁻¹ᵁ (f ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, ← hpb.w]
  have hpb_W_top : IsPullback gW (pX.resLE _ _ hpb_le) (pY.resLE V W le_rfl) fV := by
    have hs : IsPullback gW (pX.resLE _ _ hpb_le ≫ (f ⁻¹ᵁ V).ι)
        (pY.resLE V W le_rfl ≫ V.ι) f := by
      rw [Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι]
      exact (isPullback_morphismRestrict g W).paste_vert hpb.flip
    refine hs.of_bot ?_ (isPullback_morphismRestrict f V)
    dsimp only [fV]
    rw [← cancel_mono V.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      morphismRestrict_ι, Category.assoc, Category.assoc, morphismRestrict_ι, ← hpb.w,
      ← Category.assoc (pX.resLE _ _ hpb_le), Scheme.Hom.resLE_comp_ι]
    rfl
  have hfin_W : IsFinite gW := MorphismProperty.of_isPullback hpb_W_top.flip hfin_V
  have hy'W : y' ∈ W := hz₀V
  have hfib_W : (gW ⁻¹' {⟨y', hy'W⟩}).Finite := gW.finite_preimage_singleton ⟨y', hy'W⟩
  have hval (x : (g ⁻¹ᵁ W).toScheme) : (gW x).1 = g x.1 := by
    change W.ι (gW x) = _
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]
    rfl
  have him : g ⁻¹' {y'} = Subtype.val '' (gW ⁻¹' {⟨y', hy'W⟩}) := by
    ext x
    constructor
    · intro hx
      have hxW : x ∈ g ⁻¹ᵁ W := by
        change g x ∈ W; rw [Set.mem_singleton_iff.mp hx]; exact hy'W
      refine ⟨⟨x, hxW⟩, Subtype.ext ((hval ⟨x, hxW⟩).trans hx), rfl⟩
    · rintro ⟨⟨x, hxW⟩, hx', rfl⟩
      exact (hval ⟨x, hxW⟩).symm.trans (congrArg Subtype.val hx')
  rw [him]
  exact hfib_W.image Subtype.val

/-- Fibre finiteness of `z0NormUnrToC0NormUnr` at any point mapping into `rmAugCuspLocus`. -/
theorem finite_preimage_z0NormUnrToC0NormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q)
    {y : C0NormUnr U ch.c_q}
    (hy :
      letI := isIntegral_C0aug U.G ch.c_q
      selfNormTo (U.G.C0_aug ch.c_q).scheme.left
          (normUnrToNorm U (U.G.C0_aug ch.c_q).scheme.hom y) ∈
        rmAugCuspLocus (U.G.C0_aug ch.c_q)) :
    (z0NormUnrToC0NormUnr U 𝔫 ch ⁻¹' {y}).Finite := by
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have := isIntegral_C0aug U.G ch.c_q
  have := isProper_z0NormToC0Norm U 𝔫 ch
  exact finite_preimage_of_isPullback_of_isProper (isPullback_z0NormUnrToC0NormUnr U 𝔫 ch)
    (finite_preimage_z0NormToC0Norm U 𝔫 ch hy)

/-- Fibre finiteness of `z0NormUnrToBaseNormUnr` at any point projecting into `rmAugCuspLocus`. -/
theorem finite_preimage_z0NormUnrToBaseNormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI := isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
    ∀ {y : normUnr U (orbitBaseBase U.G 𝔫 ch.c₀)},
      (∃ j : OrbitG0 U.G 𝔫 ch.c₀ × OrbitQ 𝔫,
        ((orbitBaseClosure U.G 𝔫 ch.c₀).proj j).left
            (selfNormTo (orbitBaseScheme U.G 𝔫 ch.c₀)
              (normUnrToNorm U (orbitBaseBase U.G 𝔫 ch.c₀) y)) ∈
          rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 ch.c₀ j.2))) →
      (z0NormUnrToBaseNormUnr U 𝔫 ch ⁻¹' {y}).Finite := by
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have := isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
  have := isProper_z0NormToBaseNorm U 𝔫 ch
  intro y hy
  exact finite_preimage_of_isPullback_of_isProper (isPullback_z0NormUnrToBaseNormUnr U 𝔫 ch)
    (finite_preimage_z0NormToBaseNorm U 𝔫 ch hy)

/-- The cusp point of `c0NormChart U hg c` maps into `rmAugCuspLocus (U.G.C0_aug c)`. -/
theorem c0NormChart_c_mem_cuspLocus (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI := isIntegral_C0aug U.G c
    selfNormTo (U.G.C0_aug c).scheme.left
        (normUnrToNorm U (U.G.C0_aug c).scheme.hom (c0NormChart U hg c).c) ∈
      rmAugCuspLocus (U.G.C0_aug c) := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  have := isIntegral_C0aug U.G c
  rw [c0NormChart_c U hg c]
  have hcomm :
      tameUnrToC0NormUnr U c ≫ normUnrToNorm U (U.G.C0_aug c).scheme.hom =
        prY_tame_unr U c ≫ tameToC0Norm U.G c :=
    (isPullback_tameUnrToC0NormUnr U c).w.symm
  rw [← Scheme.Hom.comp_apply (f := tameUnrToC0NormUnr U c), hcomm, Scheme.Hom.comp_apply,
    ← Scheme.Hom.comp_apply (f := tameToC0Norm U.G c), tameToC0Norm_selfNormTo U.G c]
  exact standardCuspChart_Y_tame_unr_cusp_c_mem_cuspLocus U hg c

end Z0JoinFibreUnr

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
