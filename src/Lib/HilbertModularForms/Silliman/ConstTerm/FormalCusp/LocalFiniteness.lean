module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TameOrbitMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCodim.CuspDichotomy
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCodim.YOrbOpen
import Lib.HilbertModularForms.Silliman.ConstTerm.CodimFrame.CuspLocus
import Lib.HilbertModularForms.Silliman.ConstTerm.CodimFrame.Product
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Local Finiteness & Surjectivity of `yOrbUnrToTame` Near Cusps

1. `finite_preimage_yOrbFactorμ_of_mem_cuspLocus`: every point of `rmAugCuspLocus` has finite
   fibre under `yOrbFactorμ M 𝔫 c₀ j`.
2. `finite_preimage_yOrbUnrToTame_of_cusp`: for `y' : Y_tame_unr U c_q` whose global projection
   `prY_tame_unr U c_q y'` maps via `rmMinCompactAugToNull` into `rmAugCuspLocus`, the fibre
   `(yOrbUnrToTame U 𝔫 o j) ⁻¹' {y'}` is finite.
3. `surjective_yOrbUnrToTame`: `yOrbUnrToTame U 𝔫 o j` is surjective (`Surjective`), obtained from
   dominance + properness of `yOrbμToMinCompact` and stability of surjectivity under base change.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel New Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge

section LocalFiniteness

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Every point `w ∈ rmAugCuspLocus (M.C0_aug c_q)` has a finite preimage under
`yOrbFactorμ M 𝔫 c₀ j`. -/
theorem finite_preimage_yOrbFactorμ_of_mem_cuspLocus (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
    {w : (M.C0_aug (orbitClass 𝔫 c₀ j.2)).scheme.left}
    (hw : w ∈ rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j.2))) :
    ((yOrbFactorμ M 𝔫 c₀ j) ⁻¹' {w}).Finite := by
  let _ : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let J := OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫
  let T := orbitBaseTarget M 𝔫 c₀
  let s : Spec (.of M.OGlob) := (M.C0_aug (orbitClass 𝔫 c₀ j.2)).scheme.hom w
  let S (j' : J) : Set (T j').left :=
    rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j'.2)) ∩
      (T j').hom ⁻¹' {s}
  have hS_fin (j' : J) : (S j').Finite :=
    finite_fiber_rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j'.2)) s
  have _ (j' : J) : Finite (S j') := (hS_fin j').to_subtype
  let Φ := ∀ j' : J, S j'
  have _ : Finite Φ := inferInstance
  choose W_cov ι_cov hι_cl hι_int hι_mem using
    fun (j' : J) (z : S j') ↦
      finiteClosedCovered_rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j'.2)) z.1 z.2.1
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
  have hfin_toProd : IsFinite (yOrbToProdμ M 𝔫 c₀) := isFinite_yOrbToProdμ M 𝔫 c₀
  have h_pre_prod : ((yOrbToProdμ M 𝔫 c₀) ⁻¹' Z_all).Finite := by
    have hunion : (yOrbToProdμ M 𝔫 c₀) ⁻¹' Z_all =
        ⋃ z ∈ Z_all, (yOrbToProdμ M 𝔫 c₀) ⁻¹' {z} := by ext x; simp
    rw [hunion]
    exact hZ_all_fin.biUnion fun z _ ↦ (yOrbToProdμ M 𝔫 c₀).finite_preimage_singleton z
  refine h_pre_prod.subset fun x hx ↦ ?_
  rw [Set.mem_preimage] at hx ⊢
  rw [Set.mem_singleton_iff] at hx
  have hx_cusp : yOrbFactorμ M 𝔫 c₀ j x ∈ rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j.2)) := by
    rw [hx]; exact hw
  have hx_all : ∀ j' : J,
      yOrbFactorμ M 𝔫 c₀ j' x ∈ rmAugCuspLocus (M.C0_aug (orbitClass 𝔫 c₀ j'.2)) :=
    fun j' ↦ (yOrbμ_cusp_dichotomy M 𝔫 c₀ x).resolve_right
      (fun hnot ↦ hnot j hx_cusp) j'
  have hx_hom (j' : J) : (T j').hom (yOrbFactorμ M 𝔫 c₀ j' x) = s := by
    have hcomp (k : J) : (T k).hom (yOrbFactorμ M 𝔫 c₀ k x) = yOrbBaseμ M 𝔫 c₀ x := by
      change ((yOrbFactorμ M 𝔫 c₀ k ≫ (T k).hom) x) = _
      have hw1 : yOrbFactorμ M 𝔫 c₀ k ≫ (T k).hom = yOrbBaseμ M 𝔫 c₀ := by
        dsimp only [yOrbFactorμ, yOrbFactorOfField, T]
        rw [Category.assoc, Over.w]
        rfl
      rw [hw1]
    rw [hcomp j', ← hcomp j, hx]
  let φ_x : Φ := fun j' ↦ ⟨yOrbFactorμ M 𝔫 c₀ j' x, hx_all j', hx_hom j'⟩
  refine Set.mem_iUnion.mpr ⟨φ_x, ?_⟩
  let t : (∏ᶜ T).left := yOrbToProdμ M 𝔫 c₀ x
  have ht_rng : t ∈ Set.range (piFactorMap T (fun j' ↦ ι_cov j' (φ_x j'))).left :=
    mem_range_piMap T (fun j' ↦ ι_cov j' (φ_x j')) fun j' ↦ by
      have hpi : (Pi.π T j').left t = yOrbFactorμ M 𝔫 c₀ j' x := by
        dsimp only [t]; rw [← Scheme.Hom.comp_apply, yOrbToProdμ_π]
      rw [hpi]
      exact hι_mem j' (φ_x j')
  obtain ⟨u, hu⟩ := ht_rng
  refine ⟨u, ?_, hu⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff]
  have hu_hom : (∏ᶜ piFactor T (fun j' ↦ ι_cov j' (φ_x j'))).hom u =
      (∏ᶜ T).hom t := by
    rw [← (Over.w (piFactorMap T (fun j' ↦ ι_cov j' (φ_x j')))), Scheme.Hom.comp_apply, hu]
  rw [hu_hom]
  have ht_hom : (∏ᶜ T).hom t = (T j).hom (yOrbFactorμ M 𝔫 c₀ j x) := by
    have hw1 : (∏ᶜ T).hom = (Pi.π T j).left ≫ (T j).hom := (Over.w (Pi.π T j)).symm
    rw [hw1, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply (yOrbToProdμ M 𝔫 c₀), yOrbToProdμ_π]
  rw [ht_hom, hx]

/-- Fibre finiteness of `yOrbUnrToTame U 𝔫 o j` at any point `y' : Y_tame_unr U c_q` mapping into
`rmAugCuspLocus`. -/
theorem finite_preimage_yOrbUnrToTame_of_cusp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    {y' : Y_tame_unr U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)}
    (hy' : rmMinCompactAugToNull (U.G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
        (U.G.C_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
        (prY_tame_unr U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) y') ∈
      rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))) :
    ((yOrbUnrToTame U 𝔫 o j) ⁻¹' {y'}).Finite := by
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let c₀ := orbitBaseClass 𝔫 o
  let c_q := orbitClass 𝔫 c₀ j.2
  let ν := rmMinCompactAugToNull (U.G.X c_q) (U.G.C_aug c_q)
  let z₀ : U.G.Y c_q := prY_tame_unr U c_q y'
  have hfib_global : ((yOrbμToMinCompact U.G 𝔫 c₀ j) ⁻¹' {z₀}).Finite := by
    have hsub : (yOrbμToMinCompact U.G 𝔫 c₀ j) ⁻¹' {z₀} ⊆
        (yOrbFactorμ U.G 𝔫 c₀ j) ⁻¹' {ν z₀} := by
      intro x hx
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
      rw [← yOrbμToMinCompact_toNull U.G 𝔫 c₀ j, Scheme.Hom.comp_apply, hx]
    exact (finite_preimage_yOrbFactorμ_of_mem_cuspLocus U.G 𝔫 c₀ j hy').subset hsub
  have _ : IsProper (yOrbμToMinCompact U.G 𝔫 c₀ j) := isProper_yOrbμToMinCompact U.G 𝔫 c₀ j
  obtain ⟨V, hz₀V, hfin_V⟩ :=
    exists_isFinite_morphismRestrict_of_finite_preimage_singleton
      (yOrbμToMinCompact U.G 𝔫 c₀ j) z₀ hfib_global
  let fV : (yOrbμToMinCompact U.G 𝔫 c₀ j ⁻¹ᵁ V).toScheme ⟶ V.toScheme :=
    yOrbμToMinCompact U.G 𝔫 c₀ j ∣_ V
  let g_unr := yOrbUnrToTame U 𝔫 o j
  let W : (Y_tame_unr U c_q).Opens := prY_tame_unr U c_q ⁻¹ᵁ V
  let gW : (g_unr ⁻¹ᵁ W).toScheme ⟶ W.toScheme := g_unr ∣_ W
  have hpb_le : g_unr ⁻¹ᵁ W ≤ yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ (yOrbμToMinCompact U.G 𝔫 c₀ j ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, yOrbUnrToTame_toGlobal]
  have hpb_W_top : IsPullback gW ((yOrbUnrToGlobal U 𝔫 o).resLE _ _ hpb_le)
      ((prY_tame_unr U c_q).resLE V W le_rfl) fV := by
    have hs : IsPullback gW
        ((yOrbUnrToGlobal U 𝔫 o).resLE _ _ hpb_le ≫ (yOrbμToMinCompact U.G 𝔫 c₀ j ⁻¹ᵁ V).ι)
        ((prY_tame_unr U c_q).resLE V W le_rfl ≫ V.ι)
        (yOrbμToMinCompact U.G 𝔫 c₀ j) := by
      rw [Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι]
      exact (isPullback_morphismRestrict g_unr W).paste_vert
        (isPullback_yOrbUnrToTame U 𝔫 o j).flip
    refine hs.of_bot ?_ (isPullback_morphismRestrict (yOrbμToMinCompact U.G 𝔫 c₀ j) V)
    dsimp only [fV]
    rw [← cancel_mono V.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      morphismRestrict_ι, Category.assoc, Category.assoc, morphismRestrict_ι,
      yOrbUnrToTame_toGlobal]
    rw [← Category.assoc (Scheme.Hom.resLE (yOrbUnrToGlobal U 𝔫 o) _ _ hpb_le),
      Scheme.Hom.resLE_comp_ι]
    rfl
  have hpb_W : IsPullback ((yOrbUnrToGlobal U 𝔫 o).resLE _ _ hpb_le)
      gW fV ((prY_tame_unr U c_q).resLE V W le_rfl) := hpb_W_top.flip
  have hfin_W : IsFinite gW := MorphismProperty.of_isPullback hpb_W hfin_V
  have hfin_fib {A B : Scheme} (q : A ⟶ B) (hq : IsFinite q) (b : B) : (q ⁻¹' {b}).Finite :=
    q.finite_preimage_singleton b
  have hy'W : y' ∈ W := hz₀V
  have hfib_W : (gW ⁻¹' {⟨y', hy'W⟩}).Finite := hfin_fib gW hfin_W ⟨y', hy'W⟩
  have hval (x : (g_unr ⁻¹ᵁ W).toScheme) : (gW x).1 = g_unr x.1 := by
    change W.ι (gW x) = _
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]
    rfl
  have him : g_unr ⁻¹' {y'} = Subtype.val '' (gW ⁻¹' {⟨y', hy'W⟩}) := by
    ext x
    constructor
    · intro hx
      have hxW : x ∈ g_unr ⁻¹ᵁ W := by change g_unr x ∈ W; rw [Set.mem_singleton_iff.mp hx]; exact hy'W
      refine ⟨⟨x, hxW⟩, Subtype.ext ((hval ⟨x, hxW⟩).trans hx), rfl⟩
    · rintro ⟨⟨x, hxW⟩, hx', rfl⟩
      exact (hval ⟨x, hxW⟩).symm.trans (congrArg Subtype.val hx')
  rw [him]
  exact hfib_W.image Subtype.val

/-- `yOrbUnrToTame U 𝔫 o j` is surjective onto `Y_tame_unr U c_q`. -/
theorem surjective_yOrbUnrToTame (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    Function.Surjective (yOrbUnrToTame U 𝔫 o j) := by
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let _ : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let c₀ := orbitBaseClass 𝔫 o
  let c_q := orbitClass 𝔫 c₀ j.2
  have _ : AlgebraicGeometry.IsIntegral (U.G.C_aug c_q).scheme.left :=
    (rmAugMinCompactData (U.G.X c_q) (U.G.C_aug c_q)).integral_up
  have _ : IsProper (U.G.C_aug c_q).scheme.hom :=
    (rmAugMinCompactData (U.G.X c_q) (U.G.C_aug c_q)).proper_up
  let _ : IsLocallyNoetherian (U.G.C_aug c_q).scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian (U.G.C_aug c_q).scheme.hom
  have hdom_gen : IsDominant (rmAugGenToMinCompact U.G c_q) :=
    inferInstanceAs (IsDominant (rmAugMinCompactData (U.G.X c_q) (U.G.C_aug c_q)).genMap.toNormalization)
  have hSpec_surj : Surjective (Spec.map (CommRingCat.ofHom (kAugToTwistedField U.G 𝔫 c₀ j))) :=
    ⟨fun z ↦ ⟨IsLocalRing.closedPoint (OrbitTwistedField U.G 𝔫 c₀), Subsingleton.elim _ _⟩⟩
  have hSpec_dom : IsDominant (Spec.map (CommRingCat.ofHom (kAugToTwistedField U.G 𝔫 c₀ j))) :=
    ⟨hSpec_surj.1.denseRange⟩
  have hcomp_dom : IsDominant (yOrbμSpecToMinCompact U.G 𝔫 c₀ j) :=
    ⟨hdom_gen.denseRange.comp hSpec_dom.denseRange (rmAugGenToMinCompact U.G c_q).continuous⟩
  have _ : IsAffineHom (yOrbSrcμ U.G 𝔫 c₀) :=
    isAffineHom_yOrbSrcOfField U.G 𝔫 c₀ (orbitFieldDataμ U.G 𝔫 c₀)
  have hfactor : (yOrbSrcμ U.G 𝔫 c₀).toNormalization ≫ yOrbμToMinCompact U.G 𝔫 c₀ j =
      yOrbμSpecToMinCompact U.G 𝔫 c₀ j := by
    dsimp only [yOrbμToMinCompact, yOrbμ, yOrbOfField, yOrbSrcμ]
    erw [← Category.assoc, Scheme.Hom.toNormalization_normalizationDesc, pullback.lift_snd]
  have hdom_global : IsDominant (yOrbμToMinCompact U.G 𝔫 c₀ j) := by
    have : IsDominant ((yOrbSrcμ U.G 𝔫 c₀).toNormalization ≫ yOrbμToMinCompact U.G 𝔫 c₀ j) := by
      rw [hfactor]
      exact hcomp_dom
    exact IsDominant.of_comp (yOrbSrcμ U.G 𝔫 c₀).toNormalization (yOrbμToMinCompact U.G 𝔫 c₀ j)
  have hprop_global : IsProper (yOrbμToMinCompact U.G 𝔫 c₀ j) :=
    isProper_yOrbμToMinCompact U.G 𝔫 c₀ j
  have hsurj_global : Surjective (yOrbμToMinCompact U.G 𝔫 c₀ j) :=
    surjective_of_isDominant_of_isClosed_range _
      (Scheme.Hom.isClosedMap (yOrbμToMinCompact U.G 𝔫 c₀ j)).isClosed_range
  have hsurj_unr : Surjective (yOrbUnrToTame U 𝔫 o j) :=
    MorphismProperty.of_isPullback (isPullback_yOrbUnrToTame U 𝔫 o j) hsurj_global
  exact hsurj_unr.1

end LocalFiniteness

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
