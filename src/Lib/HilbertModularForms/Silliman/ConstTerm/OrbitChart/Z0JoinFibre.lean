module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.LocalFiniteness
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinNorm
import Lib.HilbertModularForms.Silliman.ConstTerm.CodimFrame.CuspLocus
import Lib.HilbertModularForms.Silliman.ConstTerm.CodimFrame.Product
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic

/-!
# Cusp-Fibre Finiteness for the General-Cusp Join `Z0JoinGlob` and `Z0JNormUnr`

For any general-cusp lift choice `ch : GeneralCuspLiftChoice U 𝔫 q`:
1. `finite_preimage_joinToC0_of_mem_cuspLocus` and `finite_preimage_joinToBase_of_mem_cuspLocus`:
   global fibre finiteness of `joinToC0` and `joinToBase` over cusp-locus points, via the
   `GoodReductionCover` dichotomy on `Z0JoinGlob` and finite closed coverings of `rmAugCuspLocus`.
2. `finite_preimage_z0NormToC0Norm` and `finite_preimage_z0NormToBaseNorm`:
   lifting fibre finiteness to the self-normalizations via `isFinite_selfNormTo`.
3. `finite_preimage_z0NormUnrToC0NormUnr` and `finite_preimage_z0NormUnrToBaseNormUnr`:
   transferring fibre finiteness to the `O_unr`-base changes via Zariski's Main Theorem
   (`exists_isFinite_morphismRestrict_of_finite_preimage_singleton`) and base-change squares.
4. `c0NormChart_c_mem_cuspLocus`: the cusp point of `c0NormChart U hg c` maps into
   `rmAugCuspLocus (U.G.C0_aug c)`.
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

section Z0JoinFibre

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma finite_preimage_Z0JoinGlob_proj_of_mem_cuspLocus
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q)
    (i : JoinIdx U.G 𝔫 ch.c₀)
    {w : (U.G.C0_aug (joinClass ch.c₀ ch.c_q i)).scheme.left}
    (hw : w ∈ rmAugCuspLocus (U.G.C0_aug (joinClass ch.c₀ ch.c_q i))) :
    (((Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).proj i).left ⁻¹' {w}).Finite := by
  classical
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let J := JoinIdx U.G 𝔫 ch.c₀
  let _ : Finite J := inferInstance
  let T := joinZ0Target U.G 𝔫 ch.c₀ ch.c_q
  let R := Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  let s : Spec (.of U.G.OGlob) := (T i).hom w
  let S (j' : J) : Set (T j').left :=
    rmAugCuspLocus (U.G.C0_aug (joinClass ch.c₀ ch.c_q j')) ∩ (T j').hom ⁻¹' {s}
  have hS_fin (j' : J) : (S j').Finite :=
    finite_fiber_rmAugCuspLocus (U.G.C0_aug (joinClass ch.c₀ ch.c_q j')) s
  have _ (j' : J) : Finite (S j') := (hS_fin j').to_subtype
  let Φ := ∀ j' : J, S j'
  have _ : Finite Φ := inferInstance
  choose W_cov ι_cov hι_cl hι_int hι_mem using
    fun (j' : J) (z : S j') ↦
      finiteClosedCovered_rmAugCuspLocus (U.G.C0_aug (joinClass ch.c₀ ch.c_q j')) z.1 z.2.1
  have hι_fin (j' : J) (z : S j') : IsFinite (ι_cov j' z ≫ (T j').hom) := by
    have : IsClosedImmersion (ι_cov j' z) := hι_cl j' z
    have : IsProper (T j').hom := isProper_rmAugNullClosure _
    have : LocallyOfFiniteType (T j').hom := inferInstance
    exact (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr
      ⟨hι_int j' z, inferInstance⟩
  let Z_fib (φ : Φ) : Set (∏ᶜ T).left :=
    (piFactorMap T (fun j' ↦ ι_cov j' (φ j'))).left ''
      ((∏ᶜ piFactor T (fun j' ↦ ι_cov j' (φ j'))).hom ⁻¹' {s})
  have hZ_fin (φ : Φ) : (Z_fib φ).Finite := by
    have hfin_hom : IsFinite (∏ᶜ piFactor T (fun j' ↦ ι_cov j' (φ j'))).hom :=
      have : MorphismProperty.ContainsIdentities @IsFinite.{0} := ⟨fun _ ↦ inferInstance⟩
      prop_pi_hom @IsFinite (piFactor T (fun j' ↦ ι_cov j' (φ j'))) fun j' ↦ hι_fin j' (φ j')
    exact ((∏ᶜ piFactor T (fun j' ↦ ι_cov j' (φ j'))).hom.finite_preimage_singleton s).image _
  let Z_all : Set (∏ᶜ T).left := ⋃ φ : Φ, Z_fib φ
  have hZ_all_fin : Z_all.Finite := Set.finite_iUnion hZ_fin
  have h_pre_prod : (R.incl.left ⁻¹' Z_all).Finite := by
    have hunion : R.incl.left ⁻¹' Z_all = ⋃ z ∈ Z_all, R.incl.left ⁻¹' {z} := by ext x; simp
    rw [hunion]
    exact hZ_all_fin.biUnion fun z _ ↦ R.incl.left.finite_preimage_singleton z
  refine h_pre_prod.subset fun x hx ↦ ?_
  rw [Set.mem_preimage] at hx ⊢
  rw [Set.mem_singleton_iff] at hx
  have hx_cusp : (R.proj i).left x ∈ rmAugCuspLocus (U.G.C0_aug (joinClass ch.c₀ ch.c_q i)) := by
    rw [hx]; exact hw
  have hx_all (j' : J) :
      (R.proj j').left x ∈ rmAugCuspLocus (U.G.C0_aug (joinClass ch.c₀ ch.c_q j')) := by
    by_contra hnot
    exact forall_not_mem_cuspLocus_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2 x j' hnot i hx_cusp
  have hx_hom (j' : J) : (T j').hom ((R.proj j').left x) = s := by
    have hcomp (k : J) : (T k).hom ((R.proj k).left x) = R.scheme.hom x := by
      rw [← Scheme.Hom.comp_apply, Over.w (R.proj k)]
    rw [hcomp j', ← hcomp i, hx]
  let φ_x : Φ := fun j' ↦ ⟨(R.proj j').left x, hx_all j', hx_hom j'⟩
  refine Set.mem_iUnion.mpr ⟨φ_x, ?_⟩
  let t : (∏ᶜ T).left := R.incl.left x
  have hpi (j' : J) : (Pi.π T j').left t = (R.proj j').left x := by
    dsimp only [t]
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left]
    rfl
  have ht_rng : t ∈ Set.range (piFactorMap T (fun j' ↦ ι_cov j' (φ_x j'))).left :=
    mem_range_piMap T (fun j' ↦ ι_cov j' (φ_x j')) fun j' ↦ by
      rw [hpi j']
      exact hι_mem j' (φ_x j')
  obtain ⟨u, hu⟩ := ht_rng
  refine ⟨u, ?_, hu⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff]
  have hu_hom : (∏ᶜ piFactor T (fun j' ↦ ι_cov j' (φ_x j'))).hom u = (∏ᶜ T).hom t := by
    rw [← Over.w (piFactorMap T (fun j' ↦ ι_cov j' (φ_x j'))), Scheme.Hom.comp_apply, hu]
  rw [hu_hom]
  have ht_hom : (∏ᶜ T).hom t = (T i).hom ((R.proj i).left x) := by
    rw [← Over.w (Pi.π T i), Scheme.Hom.comp_apply, hpi i]
  rw [ht_hom, hx]

/-- Every point `w ∈ rmAugCuspLocus (U.G.C0_aug ch.c_q)` has a finite fibre under `joinToC0`. -/
theorem finite_preimage_joinToC0_of_mem_cuspLocus (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q)
    {w : (U.G.C0_aug ch.c_q).scheme.left}
    (hw : w ∈ rmAugCuspLocus (U.G.C0_aug ch.c_q)) :
    ((joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left ⁻¹' {w}).Finite :=
  finite_preimage_Z0JoinGlob_proj_of_mem_cuspLocus U 𝔫 ch (.inr ()) hw

/-- Every point of `orbitBaseScheme` projecting into `rmAugCuspLocus` on some factor has a finite
fibre under `joinToBase`. -/
theorem finite_preimage_joinToBase_of_mem_cuspLocus (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q)
    {x : orbitBaseScheme U.G 𝔫 ch.c₀}
    (hx : ∃ j : OrbitG0 U.G 𝔫 ch.c₀ × OrbitQ 𝔫,
      ((orbitBaseClosure U.G 𝔫 ch.c₀).proj j).left x ∈
        rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 ch.c₀ j.2))) :
    ((joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left ⁻¹' {x}).Finite := by
  obtain ⟨j, hj⟩ := hx
  refine (finite_preimage_Z0JoinGlob_proj_of_mem_cuspLocus U 𝔫 ch (.inl j) hj).subset fun z hz ↦ ?_
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
  change ((Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).proj (.inl j)).left z =
    ((orbitBaseClosure U.G 𝔫 ch.c₀).proj j).left x
  have hp := congrArg (fun φ ↦ φ.left z) (joinToBase_proj U.G 𝔫 ch.c₀ ch.c_q ch.g_q j)
  simp only [Over.comp_left, Scheme.Hom.comp_apply, hz] at hp
  exact hp.symm

private lemma finite_preimage_selfNormMap {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] [IsFinite (selfNormTo X)]
    {w' : selfNorm Y} (hfin : (f ⁻¹' {selfNormTo Y w'}).Finite) :
    (selfNormMap f ⁻¹' {w'}).Finite := by
  have hpre : (selfNormTo X ⁻¹' (f ⁻¹' {selfNormTo Y w'})).Finite := by
    have hunion : selfNormTo X ⁻¹' (f ⁻¹' {selfNormTo Y w'}) =
        ⋃ z ∈ f ⁻¹' {selfNormTo Y w'}, selfNormTo X ⁻¹' {z} := by ext x; simp
    rw [hunion]
    exact hfin.biUnion fun z _ ↦ (selfNormTo X).finite_preimage_singleton z
  refine hpre.subset fun x hx ↦ ?_
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
  change f (selfNormTo X x) = selfNormTo Y w'
  rw [← Scheme.Hom.comp_apply, ← selfNormMap_selfNormTo, Scheme.Hom.comp_apply, hx]

/-- Fibre finiteness of `z0NormToC0Norm` over points mapping into `rmAugCuspLocus`. -/
theorem finite_preimage_z0NormToC0Norm (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI := isIntegral_C0aug U.G ch.c_q
    ∀ {w' : selfNorm (U.G.C0_aug ch.c_q).scheme.left},
      selfNormTo (U.G.C0_aug ch.c_q).scheme.left w' ∈ rmAugCuspLocus (U.G.C0_aug ch.c_q) →
      (z0NormToC0Norm U 𝔫 ch ⁻¹' {w'}).Finite := by
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have := isIntegral_C0aug U.G ch.c_q
  have := isDominant_joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  have : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  have : IsProper (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom :=
    isProper_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  have := isFinite_selfNormTo (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left
    (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom
  intro w' hw'
  exact finite_preimage_selfNormMap (joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left
    (finite_preimage_joinToC0_of_mem_cuspLocus U 𝔫 ch hw')

/-- Fibre finiteness of `z0NormToBaseNorm` over points projecting into `rmAugCuspLocus`. -/
theorem finite_preimage_z0NormToBaseNorm (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI := isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
    ∀ {x' : selfNorm (orbitBaseScheme U.G 𝔫 ch.c₀)},
      (∃ j : OrbitG0 U.G 𝔫 ch.c₀ × OrbitQ 𝔫,
        ((orbitBaseClosure U.G 𝔫 ch.c₀).proj j).left
            (selfNormTo (orbitBaseScheme U.G 𝔫 ch.c₀) x') ∈
          rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 ch.c₀ j.2))) →
      (z0NormToBaseNorm U 𝔫 ch ⁻¹' {x'}).Finite := by
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have := isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
  have := isDominant_joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  have : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  have : IsProper (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom :=
    isProper_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  have := isFinite_selfNormTo (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left
    (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom
  intro x' hx'
  exact finite_preimage_selfNormMap (joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left
    (finite_preimage_joinToBase_of_mem_cuspLocus U 𝔫 ch hx')

end Z0JoinFibre

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
