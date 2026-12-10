module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.FieldFiberDualityInput
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GrauertConstantDim
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.KoszulAcyclic
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PushforwardExact
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TopDirectImageAux
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxVanishing
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GrauertAmple
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.Topology.Sheaves.Cohomology.Instances

/-!
# Top Direct Image Invertibility and `R^g π_* δ_d^∨` Isomorphism (Link 6)

Under `[IsLocallyNoetherian S] [IsReduced S]` and `FieldFiberDualityInput A g M s`:
1. `isZero_higherDirectImage_unit_of_gt`: `R^q π_* 𝒪_A = 0` for `q > g`.
2. `topDirectImageUnit`: `R^g π_* 𝒪_A` packaged as an `InvertibleSheaf S`.
3. `isZero_higherDirectImage_dual_ne`: `R^q π_* M⁻¹ = 0` for `q ≠ g`.
4. `isZero_higherDirectImage_cokernel_ge`: `R^q π_* 𝒬 = 0` for `q ≥ g`, where
   `𝒬 := cokernel (koszulDualEvalMap M s)`.
5. `isIso_higherDirectImage_dualEval_top`: `R^g π_* δ_d^∨ : R^g π_* M⁻¹ ≃ R^g π_* (𝒪_A^{⊕ d})`.
6. `isIso_higherDirectImage_cokernel_lt`: `R^q π_* (𝒪_A^{⊕ d}) ≃ R^q π_* 𝒬` for all `q < g`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

private lemma smoothOfRelativeDimension_baseChange_field {S : Scheme.{0}}
    (A : AbelianScheme S) {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    {K : Type} [Field K] (f : Spec (.of K) ⟶ S) :
    SmoothOfRelativeDimension g (A.baseChange f).toOver.hom := by
  rw [AbelianScheme.smoothOfRelativeDimension_iff]
  intro t
  rw [AbelianScheme.relativeDimension_baseChange]
  exact ((A.smoothOfRelativeDimension_iff g).mp inferInstance) (f t)

private lemma isQuasicoherent_biproduct_unit (X : Scheme.{0}) (d : ℕ) :
    (⨁ (fun _ : Fin d ↦ 𝟙_ X.Modules)).IsQuasicoherent := by
  let fam : Fin d → FiniteLocallyFreeSheaf X := fun _ ↦
    (InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.trivial X)
  let F : FiniteLocallyFreeSheaf X := ⨁ fam
  let eTriv : 𝟙_ X.Modules ≅ (InvertibleSheaf.trivial X).obj :=
    (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm ≪≫ eqToIso (InvertibleSheaf.trivial_obj _).symm
  let e : (⨁ (fun _ : Fin d ↦ 𝟙_ X.Modules)) ≅ F.obj :=
    biproduct.mapIso (fun _ ↦ eTriv) ≪≫ ((Scheme.Modules.isFiniteLocallyFree X).ι.mapBiproduct fam).symm
  exact (SheafOfModules.isQuasicoherent _).prop_of_iso e.symm
    ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj F).property

/-- `R^q π_* 𝒪_A = 0` for all `q > g`. -/
theorem isZero_higherDirectImage_unit_of_gt {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (A : AbelianScheme S) {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom] {q : ℕ} (hq : g < q) :
    IsZero ((A.toOver.hom.higherDirectImage q).obj (𝟙_ A.toScheme.Modules)) := by
  let UFLF : FiniteLocallyFreeSheaf A.toScheme :=
    (InvertibleSheaf.toFiniteLocallyFree A.toScheme).obj (InvertibleSheaf.trivial A.toScheme)
  let eTriv : 𝟙_ A.toScheme.Modules ≅ UFLF.obj :=
    (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm ≪≫ eqToIso (InvertibleSheaf.trivial_obj _).symm
  have hfib : ∀ (K : Type) [Field K] (f : Spec (.of K) ⟶ S),
      letI : (A.baseChange f).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange f).toOver.hom⟩
      letI : Module K (Cohomology ((Scheme.Modules.pullback (pullback.fst A.toOver.hom f)).obj UFLF.obj) q) :=
        cohomologyBaseModule K (A.baseChange f).toScheme _ q
      Module.finrank K (Cohomology ((Scheme.Modules.pullback (pullback.fst A.toOver.hom f)).obj UFLF.obj) q) = 0 := by
    intro K _ f
    let p₁ := pullback.fst A.toOver.hom f
    let : (Limits.pullback A.toOver.hom f).Over (Spec (.of K)) := ⟨pullback.snd A.toOver.hom f⟩
    have := smoothOfRelativeDimension_baseChange_field A (g := g) f
    have hsub := subsingleton_cohomology_unit_abelian_of_gt_dim_field K (A.baseChange f) g q hq
    have : Subsingleton (Cohomology (𝟙_ (Limits.pullback A.toOver.hom f).Modules) q) := hsub
    let eMod := (Scheme.Modules.pullback p₁).mapIso eTriv.symm ≪≫ Scheme.Modules.pullbackObjUnitIso p₁
    have : Subsingleton (Cohomology ((Scheme.Modules.pullback p₁).obj UFLF.obj) q) :=
      (cohomologyBaseLinearEquivOfIso K eMod q).injective.subsingleton
    exact Module.finrank_zero_of_subsingleton
  have h0 := (higherDirectImage_of_constant_fiber_dim A UFLF q 0 hfib).choose_spec.2 rfl
  exact IsZero.of_iso h0 ((A.toOver.hom.higherDirectImage q).mapIso eTriv)

/-- `R^g π_* 𝒪_A` is an invertible sheaf on `S`. -/
def topDirectImageUnit {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (A : AbelianScheme S) {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    {M : InvertibleSheaf A.toScheme} {d : ℕ} {s : Fin d → Γ(M.obj, ⊤)}
    (hF : FieldFiberDualityInput A g M s) : InvertibleSheaf S := by
  let UFLF : FiniteLocallyFreeSheaf A.toScheme :=
    (InvertibleSheaf.toFiniteLocallyFree A.toScheme).obj (InvertibleSheaf.trivial A.toScheme)
  let eTriv : 𝟙_ A.toScheme.Modules ≅ UFLF.obj :=
    (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm ≪≫ eqToIso (InvertibleSheaf.trivial_obj _).symm
  have hfib : ∀ (K : Type) [Field K] (f : Spec (.of K) ⟶ S),
      letI : (A.baseChange f).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange f).toOver.hom⟩
      letI : Module K (Cohomology ((Scheme.Modules.pullback (pullback.fst A.toOver.hom f)).obj UFLF.obj) g) :=
        cohomologyBaseModule K (A.baseChange f).toScheme _ g
      Module.finrank K (Cohomology ((Scheme.Modules.pullback (pullback.fst A.toOver.hom f)).obj UFLF.obj) g) = 1 := by
    intro K _ f
    let p₁ := pullback.fst A.toOver.hom f
    let : (Limits.pullback A.toOver.hom f).Over (Spec (.of K)) := ⟨pullback.snd A.toOver.hom f⟩
    let eMod := (Scheme.Modules.pullback p₁).mapIso eTriv.symm ≪≫ Scheme.Modules.pullbackObjUnitIso p₁
    exact (cohomologyBaseLinearEquivOfIso K eMod g).finrank_eq.trans (hF.finrank_unit_top K f)
  have hres := higherDirectImage_of_constant_fiber_dim A UFLF g 1 hfib
  have hinvU : (SheafOfModules.isInvertible S) ((A.toOver.hom.higherDirectImage g).obj UFLF.obj) :=
    (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one ⟨_, hres.choose⟩).mpr hres.choose_spec.1
  exact ⟨(A.toOver.hom.higherDirectImage g).obj (𝟙_ A.toScheme.Modules),
    (SheafOfModules.isInvertible S).prop_of_iso ((A.toOver.hom.higherDirectImage g).mapIso eTriv).symm hinvU⟩

/-- `R^q π_* M⁻¹ = 0` for all `q ≠ g`. -/
theorem isZero_higherDirectImage_dual_ne {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (A : AbelianScheme S) {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme) {d : ℕ} {s : Fin d → Γ(M.obj, ⊤)}
    (hF : FieldFiberDualityInput A g M s) {q : ℕ} (hq : q ≠ g) :
    IsZero ((A.toOver.hom.higherDirectImage q).obj M.dual.obj) := by
  let DFLF : FiniteLocallyFreeSheaf A.toScheme :=
    (InvertibleSheaf.toFiniteLocallyFree A.toScheme).obj M.dual
  have hfib : ∀ (K : Type) [Field K] (f : Spec (.of K) ⟶ S),
      letI : (A.baseChange f).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange f).toOver.hom⟩
      letI : Module K (Cohomology ((Scheme.Modules.pullback (pullback.fst A.toOver.hom f)).obj DFLF.obj) q) :=
        cohomologyBaseModule K (A.baseChange f).toScheme _ q
      Module.finrank K (Cohomology ((Scheme.Modules.pullback (pullback.fst A.toOver.hom f)).obj DFLF.obj) q) = 0 := by
    intro K _ f
    let p₁ := pullback.fst A.toOver.hom f
    let : (Limits.pullback A.toOver.hom f).Over (Spec (.of K)) := ⟨pullback.snd A.toOver.hom f⟩
    have hsub := hF.subsingleton_dual_ne K f q hq
    obtain ⟨eSrc, -, -⟩ := pullback_koszulDualEvalMap_comm p₁ M s
    have : Subsingleton (Cohomology ((Scheme.Modules.pullback p₁).obj DFLF.obj) q) :=
      (cohomologyBaseLinearEquivOfIso K eSrc q).injective.subsingleton
    exact Module.finrank_zero_of_subsingleton
  exact (higherDirectImage_of_constant_fiber_dim A DFLF q 0 hfib).choose_spec.2 rfl

/-- `R^g π_* M⁻¹` is finite locally free of constant rank `d`. -/
theorem isFiniteLocallyFree_higherDirectImage_dual_top {S : Scheme.{0}} [IsLocallyNoetherian S]
    [IsReduced S] (A : AbelianScheme S) {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme) {d : ℕ} {s : Fin d → Γ(M.obj, ⊤)}
    (hF : FieldFiberDualityInput A g M s) :
    ∃ (hflf : Scheme.Modules.isFiniteLocallyFree S ((A.toOver.hom.higherDirectImage g).obj M.dual.obj)),
      ∀ x : S, FiniteLocallyFreeSheaf.rank ⟨_, hflf⟩ x = d := by
  let DFLF : FiniteLocallyFreeSheaf A.toScheme :=
    (InvertibleSheaf.toFiniteLocallyFree A.toScheme).obj M.dual
  have hfib : ∀ (K : Type) [Field K] (f : Spec (.of K) ⟶ S),
      letI : (A.baseChange f).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange f).toOver.hom⟩
      letI : Module K (Cohomology ((Scheme.Modules.pullback (pullback.fst A.toOver.hom f)).obj DFLF.obj) g) :=
        cohomologyBaseModule K (A.baseChange f).toScheme _ g
      Module.finrank K (Cohomology ((Scheme.Modules.pullback (pullback.fst A.toOver.hom f)).obj DFLF.obj) g) = d := by
    intro K _ f
    let p₁ := pullback.fst A.toOver.hom f
    let : (Limits.pullback A.toOver.hom f).Over (Spec (.of K)) := ⟨pullback.snd A.toOver.hom f⟩
    let MK := (InvertibleSheaf.pullback p₁).obj M
    let sK := pullbackSectionTuple p₁ M s
    obtain ⟨eSrc, -, -⟩ := pullback_koszulDualEvalMap_comm p₁ M s
    let e1 := cohomologyBaseLinearEquivOfIso K eSrc g
    have hbi := hF.bijective_dualEval_top K f
    have hmap (u : Cohomology MK.dual.obj g) :
        cohomologyMapBaseLinear K (Limits.pullback A.toOver.hom f) (koszulDualEvalMap MK sK) g u =
          cohomologyMap (koszulDualEvalMap MK sK) g u := by
      rw [cohomologyMapBaseLinear_apply, Scheme.Modules.cohomologyFunctor_map]
      exact AddCommGrpCat.ofHom_apply (cohomologyMap (koszulDualEvalMap MK sK) g) u
    let e2 : Cohomology MK.dual.obj g ≃ₗ[K] Cohomology (⨁ (fun _ : Fin d ↦ 𝟙_ (Limits.pullback A.toOver.hom f).Modules)) g :=
      LinearEquiv.ofBijective (cohomologyMapBaseLinear K (Limits.pullback A.toOver.hom f) (koszulDualEvalMap MK sK) g)
        ⟨fun a b hab ↦ hbi.1 (by rwa [hmap, hmap] at hab),
          fun y ↦ by obtain ⟨x, hx⟩ := hbi.2 y; exact ⟨x, (hmap x).trans hx⟩⟩
    let e3 := Scheme.Modules.cohomologyBiproductLinearEquiv K
      (fun _ : Fin d ↦ 𝟙_ (A.baseChange f).toScheme.Modules) g
    have : Module.Finite K (Cohomology (𝟙_ (A.baseChange f).toScheme.Modules) g) :=
      Module.finite_of_finrank_pos (by rw [hF.finrank_unit_top K f]; exact Nat.zero_lt_one)
    have hdim : Module.finrank K (Fin d → Cohomology (𝟙_ (A.baseChange f).toScheme.Modules) g) = d := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, hF.finrank_unit_top K f, mul_one]
    exact ((e1.trans e2).trans e3).finrank_eq.trans hdim
  obtain ⟨hflf, hrk, -⟩ := higherDirectImage_of_constant_fiber_dim A DFLF g d hfib
  exact ⟨hflf, hrk⟩

/-- `R^q π_* (cokernel (koszulDualEvalMap M s)) = 0` for all `q ≥ g`. -/
theorem isZero_higherDirectImage_cokernel_ge {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (A : AbelianScheme S) {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme) {d : ℕ} (hd : 1 ≤ d) (s : Fin d → Γ(M.obj, ⊤))
    (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤)
    (hF : FieldFiberDualityInput A g M s) {q : ℕ} (hq : g ≤ q) :
    IsZero ((A.toOver.hom.higherDirectImage q).obj (cokernel (koszulDualEvalMap M s))) := by
  let QFLF : FiniteLocallyFreeSheaf A.toScheme :=
    ⟨cokernel (koszulDualEvalMap M s), isFiniteLocallyFree_cokernel_koszulDualEval M s hcov⟩
  have hfib : ∀ (K : Type) [Field K] (f : Spec (.of K) ⟶ S),
      letI : (A.baseChange f).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange f).toOver.hom⟩
      letI : Module K (Cohomology ((Scheme.Modules.pullback (pullback.fst A.toOver.hom f)).obj QFLF.obj) q) :=
        cohomologyBaseModule K (A.baseChange f).toScheme _ q
      Module.finrank K (Cohomology ((Scheme.Modules.pullback (pullback.fst A.toOver.hom f)).obj QFLF.obj) q) = 0 := by
    intro K _ f
    let p₁ := pullback.fst A.toOver.hom f
    let : (Limits.pullback A.toOver.hom f).Over (Spec (.of K)) := ⟨pullback.snd A.toOver.hom f⟩
    let MK := (InvertibleSheaf.pullback p₁).obj M
    let sK := pullbackSectionTuple p₁ M s
    have hcovK : ⨆ i : Fin d, MK.obj.nonvanishingLocus (sK i) = ⊤ := by
      rw [eq_top_iff]; intro y _
      have hp1 : p₁ y ∈ ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) := by rw [hcov]; trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hp1
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ?_⟩
      have h1 : y ∈ ((Scheme.Modules.pullback p₁).obj M.obj).nonvanishingLocus
          (p₁.pullbackSections M.obj ⊤ (s i)) := by
        rw [Scheme.Hom.nonvanishingLocus_pullbackSections]; exact hi
      have hmem : ∀ {N₁ N₂ : (Limits.pullback A.toOver.hom f).Modules}
          [N₁.IsInvertible] [N₂.IsInvertible] (heq : N₁ = N₂)
          (t : Γ(N₁, ⊤)), y ∈ N₁.nonvanishingLocus t →
            y ∈ N₂.nonvanishingLocus ((eqToHom heq).app ⊤ t) := by
        rintro N _ _ _ rfl t ht; simpa using ht
      have : ((Scheme.Modules.pullback p₁).obj M.obj).IsInvertible := by
        rw [← InvertibleSheaf.pullback_obj_obj p₁ M]; exact MK.property
      have : MK.obj.IsInvertible := MK.property
      exact hmem (InvertibleSheaf.pullback_obj_obj p₁ M).symm _ h1
    let SCK := ShortComplex.mk (koszulDualEvalMap MK sK) (cokernel.π (koszulDualEvalMap MK sK))
      (cokernel.condition _)
    have hSCK : SCK.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
        mono_f := mono_koszulDualEvalMap hd MK sK hcovK
        epi_g := inferInstance }
    have hsub1 : Subsingleton (Cohomology MK.dual.obj (q + 1)) :=
      hF.subsingleton_dual_ne K f (q + 1) (by omega)
    have hsubQ : Subsingleton (Cohomology (cokernel (koszulDualEvalMap MK sK)) q) := by
      rcases eq_or_lt_of_le hq with rfl | hgt
      · refine ⟨fun a b ↦ ?_⟩
        obtain ⟨a', rfl⟩ := cohomologyMap_surjective hSCK g (g + 1) rfl hsub1 a
        obtain ⟨b', rfl⟩ := cohomologyMap_surjective hSCK g (g + 1) rfl hsub1 b
        obtain ⟨x, hx⟩ := (hF.bijective_dualEval_top K f).2 a'
        obtain ⟨y, hy⟩ := (hF.bijective_dualEval_top K f).2 b'
        have h0 (u : Cohomology MK.dual.obj g) :
            cohomologyMap (cokernel.π (koszulDualEvalMap MK sK)) g
              (cohomologyMap (koszulDualEvalMap MK sK) g u) = 0 :=
          (exact_cohomologyMap_cohomologyMap hSCK g _).mpr ⟨u, rfl⟩
        rw [← hx, ← hy]
        exact (h0 x).trans (h0 y).symm
      · have := smoothOfRelativeDimension_baseChange_field A (g := g) f
        have hsubU := subsingleton_cohomology_unit_abelian_of_gt_dim_field K (A.baseChange f) g q hgt
        have hsubBip : Subsingleton (Cohomology (⨁ (fun _ : Fin d ↦ 𝟙_ (A.baseChange f).toScheme.Modules)) q) :=
          (Scheme.Modules.cohomologyBiproductLinearEquiv K
            (fun _ : Fin d ↦ 𝟙_ (A.baseChange f).toScheme.Modules) q).injective.subsingleton
        exact subsingleton_cohomology_X₃ hSCK q (q + 1) rfl hsubBip hsub1
    obtain ⟨eSrc, eTgt, hcomm⟩ := pullback_koszulDualEvalMap_comm p₁ M s
    let eCok : (Scheme.Modules.pullback p₁).obj QFLF.obj ≅ cokernel (koszulDualEvalMap MK sK) :=
      PreservesCokernel.iso (Scheme.Modules.pullback p₁) (koszulDualEvalMap M s) ≪≫
        cokernel.mapIso _ _ eSrc eTgt hcomm
    have : Subsingleton (Cohomology ((Scheme.Modules.pullback p₁).obj QFLF.obj) q) :=
      (cohomologyBaseLinearEquivOfIso K eCok q).injective.subsingleton
    exact Module.finrank_zero_of_subsingleton
  exact (higherDirectImage_of_constant_fiber_dim A QFLF q 0 hfib).choose_spec.2 rfl

private lemma shortExact_koszulDualEval {X : Scheme.{0}} {M : InvertibleSheaf X} {d : ℕ}
    (hd : 1 ≤ d) (s : Fin d → Γ(M.obj, ⊤))
    (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤) :
    (ShortComplex.mk (koszulDualEvalMap M s) (cokernel.π (koszulDualEvalMap M s))
      (cokernel.condition _)).ShortExact :=
  { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
    mono_f := mono_koszulDualEvalMap hd M s hcov
    epi_g := inferInstance }

/-- **`R^g π_* δ_d^∨` is a global isomorphism** `R^g π_* M⁻¹ ≃ R^g π_* (𝒪_A^{⊕ d})`. -/
theorem isIso_higherDirectImage_dualEval_top {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (A : AbelianScheme S) {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme) {d : ℕ} (hd : 1 ≤ d) (s : Fin d → Γ(M.obj, ⊤))
    (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤)
    (hF : FieldFiberDualityInput A g M s) :
    IsIso ((A.toOver.hom.higherDirectImage g).map (koszulDualEvalMap M s)) := by
  have hSC := shortExact_koszulDualEval hd s hcov
  have hQ0 := isZero_higherDirectImage_cokernel_ge A M hd s hcov hF le_rfl
  obtain ⟨hD_flf, hD_rk⟩ := isFiniteLocallyFree_higherDirectImage_dual_top A M hF
  let D_sh : FiniteLocallyFreeSheaf S := ⟨_, hD_flf⟩
  let RgO : FiniteLocallyFreeSheaf S :=
    (InvertibleSheaf.toFiniteLocallyFree S).obj (topDirectImageUnit A hF)
  let RgOd : FiniteLocallyFreeSheaf S := ⨁ (fun _ : Fin d ↦ RgO)
  let eBip : (A.toOver.hom.higherDirectImage g).obj (⨁ (fun _ : Fin d ↦ 𝟙_ A.toScheme.Modules)) ≅
      RgOd.obj :=
    (A.toOver.hom.higherDirectImage g).mapBiproduct _ ≪≫
      ((Scheme.Modules.isFiniteLocallyFree S).ι.mapBiproduct (fun _ : Fin d ↦ RgO)).symm
  let T_sh : FiniteLocallyFreeSheaf S :=
    ⟨_, (Scheme.Modules.isFiniteLocallyFree S).prop_of_iso eBip.symm RgOd.property⟩
  have hT_rk : ∀ x : S, T_sh.rank x = d := fun x ↦ by
    have h1 := DFunLike.congr_fun (FiniteLocallyFreeSheaf.rank_eq_of_iso (E := T_sh) (F := RgOd) eBip) x
    have hr1 : ∀ y : S, RgO.rank y = 1 :=
      fun y ↦ InvertibleSheaf.rank_toFiniteLocallyFree_apply (topDirectImageUnit A hF) y
    exact h1.trans (by simpa [RgOd, Fintype.card_fin] using rank_biproduct_const (ι := Fin d) RgO 1 hr1 x)
  have hD_qc : M.dual.obj.IsQuasicoherent := isQuasicoherent_invertibleSheaf M.dual
  have hB_qc := isQuasicoherent_biproduct_unit A.toScheme d
  have hQ_qc : (cokernel (koszulDualEvalMap M s)).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_cokernel _
  apply isIso_of_bijective_on_affineOpens
  intro U hU
  have hsurj : Function.Surjective (((A.toOver.hom.higherDirectImage g).map (koszulDualEvalMap M s)).app U) := by
    let j := (A.toOver.hom ⁻¹ᵁ U).ι
    have hSCj := shortExact_map_restrictFunctor j hSC
    have hsubQ := subsingleton_cohomology_restrict_of_isZero_higherDirectImage A.toOver.hom _ g hQ0 hU
    intro y
    obtain ⟨x, hx⟩ := (exact_cohomologyMap_cohomologyMap hSCj g
      ((higherDirectImageRestrictEquiv A.toOver.hom _ g hU).symm y)).mp
      (@Subsingleton.elim _ hsubQ _ _)
    refine ⟨higherDirectImageRestrictEquiv A.toOver.hom M.dual.obj g hU x, ?_⟩
    exact (higherDirectImageRestrictEquiv_naturality A.toOver.hom (koszulDualEvalMap M s) g hU x).trans
      (by rw [show cohomologyMap ((Scheme.Modules.restrictFunctor j).map (koszulDualEvalMap M s)) g x =
        (higherDirectImageRestrictEquiv A.toOver.hom _ g hU).symm y from hx, AddEquiv.apply_symm_apply])
  let R := Γ(S, U)
  have hD_fp := (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen D_sh.obj).mp D_sh.property U hU
  have hT_fp := (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen T_sh.obj).mp T_sh.property U hU
  have : Module.Finite R Γ(D_sh.obj, U) := hD_fp.1
  have : Module.Projective R Γ(D_sh.obj, U) := hD_fp.2
  have : Module.Finite R Γ(T_sh.obj, U) := hT_fp.1
  have : Module.Projective R Γ(T_sh.obj, U) := hT_fp.2
  have hrk_eq (p : PrimeSpectrum R) :
      Module.rankAtStalk (R := R) Γ(D_sh.obj, U) p = Module.rankAtStalk (R := R) Γ(T_sh.obj, U) p := by
    have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
    have hflf_rk (F : FiniteLocallyFreeSheaf S) (r : ℕ) (hr : ∀ x : S, F.rank x = r) :
        Module.rankAtStalk (R := R) Γ(F.obj, U) p = r := by
      let FU := (FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj F
      have h1 : FU.rank p = r := (FiniteLocallyFreeSheaf.rank_pullback_apply hU.fromSpec F p).trans (hr _)
      rw [FiniteLocallyFreeSheaf.rank_apply_eq_rankAtStalk FU p] at h1
      let e1 : Γ(F.obj, U) ≃ₗ[R] moduleSpecΓFunctor.obj (F.obj.restrict hU.fromSpec) :=
        F.obj.fromSpecSectionsEquiv hU
      let e2 : moduleSpecΓFunctor.obj (F.obj.restrict hU.fromSpec) ≃ₗ[R] moduleSpecΓFunctor.obj FU.obj :=
        ((moduleSpecΓFunctor (R := R)).mapIso
          ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app F.obj ≪≫
            eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec F).symm)).toLinearEquiv
      exact (congrFun (Module.rankAtStalk_eq_of_equiv (e1.trans e2)) p).trans h1
    rw [hflf_rk D_sh d hD_rk, hflf_rk T_sh d hT_rk]
  let φU : Γ(D_sh.obj, U) →ₗ[R] Γ(T_sh.obj, U) :=
    { toFun := ((A.toOver.hom.higherDirectImage g).map (koszulDualEvalMap M s)).app U
      map_add' := map_add _
      map_smul' := fun r x ↦
        (((A.toOver.hom.higherDirectImage g).map (koszulDualEvalMap M s)).val.app (Opposite.op U)).hom.map_smul r x }
  exact bijective_of_surjective_same_rank φU hsurj hrk_eq

/-- For every `q < g`, `R^q π_* (cokernel.π δ_d^∨) : R^q π_* (𝒪_A^{⊕ d}) ≃ R^q π_* 𝒬` is an iso. -/
theorem isIso_higherDirectImage_cokernel_lt {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (A : AbelianScheme S) {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme) {d : ℕ} (hd : 1 ≤ d) (s : Fin d → Γ(M.obj, ⊤))
    (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤)
    (hF : FieldFiberDualityInput A g M s) {q : ℕ} (hq : q < g) :
    IsIso ((A.toOver.hom.higherDirectImage q).map (cokernel.π (koszulDualEvalMap M s))) := by
  have hSC := shortExact_koszulDualEval hd s hcov
  have hDq0 := isZero_higherDirectImage_dual_ne A M hF (by omega : q ≠ g)
  have hD_qc : M.dual.obj.IsQuasicoherent := isQuasicoherent_invertibleSheaf M.dual
  have hB_qc := isQuasicoherent_biproduct_unit A.toScheme d
  have hQ_qc : (cokernel (koszulDualEvalMap M s)).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_cokernel _
  have hIsoTop := isIso_higherDirectImage_dualEval_top A M hd s hcov hF
  apply isIso_of_bijective_on_affineOpens
  intro U hU
  let j := (A.toOver.hom ⁻¹ᵁ U).ι
  have hSCj := shortExact_map_restrictFunctor j hSC
  have hsubDq := subsingleton_cohomology_restrict_of_isZero_higherDirectImage A.toOver.hom M.dual.obj q hDq0 hU
  have hinj_coh : Function.Injective
      (cohomologyMap ((Scheme.Modules.restrictFunctor j).map (cokernel.π (koszulDualEvalMap M s))) q) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨u, hu⟩ := (exact_cohomologyMap_cohomologyMap hSCj q a).mp ha
    rw [← hu, @Subsingleton.elim _ hsubDq u 0, map_zero]
  have hsurj_coh : Function.Surjective
      (cohomologyMap ((Scheme.Modules.restrictFunctor j).map (cokernel.π (koszulDualEvalMap M s))) q) := by
    intro y
    refine (exact_cohomologyMap_cohomologyδ hSCj q (q + 1) rfl y).mp ?_
    by_cases hq1 : q + 1 = g
    · subst hq1
      have hinj_top : Function.Injective
          (cohomologyMap ((Scheme.Modules.restrictFunctor j).map (koszulDualEvalMap M s)) (q + 1)) := by
        intro a b hab
        apply (higherDirectImageRestrictEquiv A.toOver.hom M.dual.obj (q + 1) hU).injective
        apply (ConcreteCategory.bijective_of_isIso
          (((A.toOver.hom.higherDirectImage (q + 1)).map (koszulDualEvalMap M s)).app U)).1
        rw [higherDirectImageRestrictEquiv_naturality, higherDirectImageRestrictEquiv_naturality, hab]
      apply hinj_top
      rw [map_zero]
      exact (exact_cohomologyδ_cohomologyMap hSCj q (q + 1) rfl _).mpr ⟨y, rfl⟩
    · have hsub1 := subsingleton_cohomology_restrict_of_isZero_higherDirectImage A.toOver.hom M.dual.obj (q + 1)
        (isZero_higherDirectImage_dual_ne A M hF hq1) hU
      exact @Subsingleton.elim _ hsub1 _ _
  have hfun : ((((A.toOver.hom.higherDirectImage q).map (cokernel.π (koszulDualEvalMap M s))).app U) : _ → _) =
      fun z ↦ higherDirectImageRestrictEquiv A.toOver.hom _ q hU
        (cohomologyMap ((Scheme.Modules.restrictFunctor j).map (cokernel.π (koszulDualEvalMap M s))) q
          ((higherDirectImageRestrictEquiv A.toOver.hom _ q hU).symm z)) := by
    funext z
    have h := higherDirectImageRestrictEquiv_naturality A.toOver.hom (cokernel.π (koszulDualEvalMap M s)) q hU
      ((higherDirectImageRestrictEquiv A.toOver.hom _ q hU).symm z)
    rwa [AddEquiv.apply_symm_apply] at h
  rw [hfun]
  exact ((higherDirectImageRestrictEquiv A.toOver.hom _ q hU).bijective.comp
    ⟨hinj_coh, hsurj_coh⟩).comp (higherDirectImageRestrictEquiv A.toOver.hom _ q hU).symm.bijective

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
