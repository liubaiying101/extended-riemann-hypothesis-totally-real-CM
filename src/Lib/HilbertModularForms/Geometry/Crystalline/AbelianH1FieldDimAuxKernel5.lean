module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxSeesaw6
import Lib.HilbertModularForms.Geometry.Crystalline.ProperCohomologyFinite
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity

/-!
# Specialization and Square-Zero Thickening Rigidity for Line Bundles

Provides two standalone ingredients for `exists_ideal_of_symAlg_triv` on affine charts of an
abelian variety:
- `invertible_iso_unit_of_ne_zero_sections` and `fiber_trivial_of_specialization`: if `M` is an
  invertible sheaf on a proper flat family `X_V / Spec R` with integral fibers, and `M` is trivial
  on the fiber at `p₀ ≤ p`, then both `M` and `M.dual` are trivial on the fiber at `p`.
- `sqZero_triv_of_forall_eval_zero_eq_zero`: if evaluation at `qbar` detects vanishing of all
  `κ(p)`-valued functionals `M_P →ₗ[R] κ(p)`, then `κ(p) ⊗[R] (M_P ⧸ span {qbar}) = 0` and
  the square-zero thickening rigidity hypothesis holds.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

/-- If an invertible sheaf `M` and its dual `M.dual` on a proper integral scheme over a field
`κ` both have nonzero global sections, then both `M.obj` and `M.dual.obj` are trivial. -/
lemma invertible_iso_unit_of_ne_zero_sections {κ : Type u} [Field κ] {Y : Scheme.{u}}
    [Y.Over (Spec (.of κ))] [IsIntegral Y] [IsProper (Y ↘ Spec (.of κ))]
    (M : InvertibleSheaf Y) (hs : ∃ s : Γ(M.obj, ⊤), s ≠ 0)
    (ht : ∃ t : Γ(M.dual.obj, ⊤), t ≠ 0) :
    Nonempty (M.obj ≅ 𝟙_ Y.Modules) ∧ Nonempty (M.dual.obj ≅ 𝟙_ Y.Modules) := by
  obtain ⟨s, hs0⟩ := hs
  obtain ⟨t, ht0⟩ := ht
  have hs_ne : M.obj.nonvanishingLocus s ≠ ⊥ := fun h ↦ hs0 (eq_zero_of_nonvanishingLocus_eq_bot M s h)
  have ht_ne : M.dual.obj.nonvanishingLocus t ≠ ⊥ :=
    fun h ↦ ht0 (eq_zero_of_nonvanishingLocus_eq_bot M.dual t h)
  have hinter_ne : M.obj.nonvanishingLocus s ⊓ M.dual.obj.nonvanishingLocus t ≠ ⊥ := by
    intro h
    have hset : ((M.obj.nonvanishingLocus s : Set Y) ∩ (M.dual.obj.nonvanishingLocus t : Set Y)) = ∅ := by
      simp [← TopologicalSpace.Opens.coe_inf, h]
    have hs_set : (M.obj.nonvanishingLocus s : Set Y).Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]; intro he; apply hs_ne; ext x; simp [he]
    have ht_set : (M.dual.obj.nonvanishingLocus t : Set Y).Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]; intro he; apply ht_ne; ext x; simp [he]
    have hne := nonempty_preirreducible_inter (M.obj.nonvanishingLocus s).isOpen
      (M.dual.obj.nonvanishingLocus t).isOpen hs_set ht_set
    rw [hset] at hne
    exact hne.ne_empty rfl
  let st : Γ(M.obj ⊗ M.dual.obj, ⊤) := tmulRight M.obj t s
  have hst_nv : (M.obj ⊗ M.dual.obj).nonvanishingLocus st =
      M.obj.nonvanishingLocus s ⊓ M.dual.obj.nonvanishingLocus t :=
    Scheme.Modules.nonvanishingLocus_tmulRight s t
  let u : Γ(𝟙_ Y.Modules, ⊤) := ((InvertibleSheaf.evaluationDualIso M).hom.app ⊤).hom st
  have hu_ne : (𝟙_ Y.Modules).nonvanishingLocus u ≠ ⊥ := by
    have hhom := Scheme.Modules.nonvanishingLocus_hom_app (InvertibleSheaf.evaluationDualIso M) st
    dsimp [u] at hhom ⊢
    rw [hhom, hst_nv]
    exact hinter_ne
  have hfield : IsField Γ(Y, ⊤) := isField_of_universallyClosed κ (Y ↘ Spec (.of κ))
  let etriv : 𝟙_ Y.Modules ≅ (InvertibleSheaf.trivial Y).obj :=
    ((eqToIso (InvertibleSheaf.trivial_obj Y)).trans
      (TauCeti.SheafOfModules.freePUnitIsoUnit Y.ringCatSheaf)).symm
  let u' : Γ((InvertibleSheaf.trivial Y).obj, ⊤) := (etriv.hom.app ⊤).hom u
  have hu'_ne : (InvertibleSheaf.trivial Y).obj.nonvanishingLocus u' ≠ ⊥ := by
    dsimp [u']
    rwa [Scheme.Modules.nonvanishingLocus_hom_app etriv u]
  have htriv_u := InvertibleSheaf.nonvanishingLocus_eq_bot_or_eq_top_of_isField_of_mk_eq_one
    hfield (L := InvertibleSheaf.trivial Y) (LineBundleClass.mk_trivial (X := Y)) u'
  have hu'_top : (InvertibleSheaf.trivial Y).obj.nonvanishingLocus u' = ⊤ := by
    rcases htriv_u with hbot | htop
    · exact absurd hbot hu'_ne
    · exact htop
  have hu_top : (𝟙_ Y.Modules).nonvanishingLocus u = ⊤ := by
    dsimp [u'] at hu'_top
    rwa [Scheme.Modules.nonvanishingLocus_hom_app etriv u] at hu'_top
  have hinf_top : M.obj.nonvanishingLocus s ⊓ M.dual.obj.nonvanishingLocus t = ⊤ := by
    rw [← hst_nv, ← Scheme.Modules.nonvanishingLocus_hom_app (InvertibleSheaf.evaluationDualIso M) st]
    exact hu_top
  exact ⟨trivialObj_of_nonvanishingLocus_eq_top M s (inf_eq_top_iff.mp hinf_top).1,
    trivialObj_of_nonvanishingLocus_eq_top M.dual t (inf_eq_top_iff.mp hinf_top).2⟩

/-- Specialization criterion: if `p₀ ≤ p` in `PrimeSpectrum R`, `M_V` is trivial on the
`p₀`-fiber, and every residue-field fiber of `X_V` is integral, then both `M_V` and `M_V.dual`
are trivial on the `p`-fiber. -/
lemma fiber_trivial_of_specialization {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X_V : Scheme.{u}} [X_V.Over (Spec (.of R))] [IsProper (X_V ↘ Spec (.of R))]
    [Flat (X_V ↘ Spec (.of R))] (M_V : InvertibleSheaf X_V)
    (hfin_M : ∀ n, Module.Finite R (Cohomology M_V.obj n))
    (hfin_Md : ∀ n, Module.Finite R (Cohomology M_V.dual.obj n))
    (hint_fib : ∀ q : PrimeSpectrum R,
      IsIntegral (pullback (X_V ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField)))))
    {p₀ p : PrimeSpectrum R} (hle : p₀ ≤ p)
    (hp₀ : Nonempty ((Scheme.Modules.pullback (pullback.fst (X_V ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p₀.asIdeal.ResidueField))))).obj M_V.obj ≅ 𝟙_ _)) :
    Nonempty ((Scheme.Modules.pullback (pullback.fst (X_V ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M_V.obj ≅ 𝟙_ _) ∧
      Nonempty ((Scheme.Modules.pullback (pullback.fst (X_V ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M_V.dual.obj ≅
          𝟙_ _) := by
  have _ : CompactSpace X_V := QuasiCompact.compactSpace_of_compactSpace (X_V ↘ Spec (.of R))
  have _ : IsSeparated (terminal.from X_V) := by
    rw [← terminal.comp_from (X_V ↘ Spec (.of R))]; infer_instance
  let fib (q : PrimeSpectrum R) := pullback (X_V ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField)))
  have husc_le (N : InvertibleSheaf X_V) (hfin : ∀ n, Module.Finite R (Cohomology N.obj n))
      (h1 : 1 ≤ Module.finrank p₀.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback
        (pullback.fst (X_V ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p₀.asIdeal.ResidueField))))).obj N.obj) 0)) :
      1 ≤ Module.finrank p.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback
        (pullback.fst (X_V ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj N.obj) 0) := by
    have husc := upperSemicontinuous_finrank_cohomology_fiber (R := R) N.obj
      (flat_stalk_of_isInvertible N) hfin 0
    obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp
      (UpperSemicontinuous.isClosed_preimage husc (1 : ℕ))
    have hp₀I : (I : Set R) ⊆ p₀.asIdeal :=
      (PrimeSpectrum.mem_zeroLocus p₀ (I : Set R)).mp ((Set.ext_iff.mp hI p₀).mp h1)
    exact (Set.ext_iff.mp hI p).mpr ((PrimeSpectrum.mem_zeroLocus p (I : Set R)).mpr
      (hp₀I.trans hle))
  obtain ⟨e₀⟩ := hp₀
  let π0 := pullback.fst (X_V ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R p₀.asIdeal.ResidueField)))
  let πp := pullback.fst (X_V ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))
  have _ : IsIntegral (pullback (X_V ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p₀.asIdeal.ResidueField)))) := hint_fib p₀
  have _ : IsProper ((pullback (X_V ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p₀.asIdeal.ResidueField)))) ↘
        Spec (.of p₀.asIdeal.ResidueField)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (X_V ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p₀.asIdeal.ResidueField)))) inferInstance
  have _ : IsIntegral (pullback (X_V ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) := hint_fib p
  have _ : IsProper ((pullback (X_V ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) ↘
        Spec (.of p.asIdeal.ResidueField)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (X_V ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) inferInstance
  let Y₀ := pullback (X_V ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R p₀.asIdeal.ResidueField)))
  have hntY : Nontrivial Γ(Y₀, ⊤) :=
    (isField_of_universallyClosed p₀.asIdeal.ResidueField
      (Y₀ ↘ Spec (.of p₀.asIdeal.ResidueField))).toField.toNontrivial
  have hfin0_one (N : InvertibleSheaf X_V)
      (hN : Nonempty ((Scheme.Modules.pullback π0).obj N.obj ≅ 𝟙_ Y₀.Modules)) :
      1 ≤ Module.finrank p₀.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback π0).obj N.obj) 0) := by
    obtain ⟨eN⟩ := hN
    have heq := (cohomologyBaseLinearEquivOfIso p₀.asIdeal.ResidueField eN 0).finrank_eq
    rw [heq]
    let e0 := (cohomologyZeroBaseLinearEquiv p₀.asIdeal.ResidueField Y₀ (𝟙_ Y₀.Modules)).trans
      (structureSheafSectionsBaseLinearEquiv p₀.asIdeal.ResidueField Y₀)
    have hnt : Nontrivial (Cohomology (𝟙_ Y₀.Modules) 0) := @Equiv.nontrivial _ _ e0.toEquiv hntY
    have hfin : Module.Finite p₀.asIdeal.ResidueField (Cohomology (𝟙_ Y₀.Modules) 0) :=
      finite_cohomology_of_isProper p₀.asIdeal.ResidueField (𝟙_ Y₀.Modules) 0
    exact Nat.succ_le_of_lt ((Module.finrank_pos_iff (R := p₀.asIdeal.ResidueField)
      (M := Cohomology (𝟙_ Y₀.Modules) 0)).mpr hnt)
  have hdual₀ : Nonempty ((Scheme.Modules.pullback π0).obj M_V.dual.obj ≅ 𝟙_ Y₀.Modules) := by
    let M₀ := (InvertibleSheaf.pullback π0).obj M_V.dual
    change Nonempty (M₀.obj ≅ 𝟙_ Y₀.Modules)
    rw [← LineBundleClass.mk_eq_one_iff]
    change LineBundleClass.mk ((InvertibleSheaf.pullback π0).obj M_V.dual) = 1
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk,
      LineBundleClass.pullback_inv, inv_eq_one, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff]
    exact ⟨e₀⟩
  have h1_M : 1 ≤ Module.finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback πp).obj M_V.obj) 0) :=
    husc_le M_V hfin_M (hfin0_one M_V ⟨e₀⟩)
  have h1_Md : 1 ≤ Module.finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback πp).obj M_V.dual.obj) 0) :=
    husc_le M_V.dual hfin_Md (hfin0_one M_V.dual hdual₀)
  let Mp := (InvertibleSheaf.pullback πp).obj M_V
  have hs_p : ∃ s : Γ(Mp.obj, ⊤), s ≠ 0 := by
    have hnt : Nontrivial (Cohomology Mp.obj 0) := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have h0 : Module.finrank p.asIdeal.ResidueField (Cohomology Mp.obj 0) = 0 :=
        Module.finrank_zero_of_subsingleton
      change 1 ≤ Module.finrank p.asIdeal.ResidueField (Cohomology Mp.obj 0) at h1_M
      omega
    obtain ⟨c, hc⟩ := exists_ne (0 : Cohomology Mp.obj 0)
    let e0 := Scheme.Modules.cohomologyZeroEquiv Mp.obj
    exact ⟨e0 c, fun h0 ↦ hc (e0.injective (by simpa using h0))⟩
  have hdp_iso : (Scheme.Modules.pullback πp).obj M_V.dual.obj ≅ Mp.dual.obj := by
    refine Nonempty.some ((LineBundleClass.mk_eq_mk_iff
      (L := (InvertibleSheaf.pullback πp).obj M_V.dual) (K := Mp.dual)).mp ?_)
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv]
    exact (congrArg Inv.inv (LineBundleClass.pullback_mk πp M_V)).trans (LineBundleClass.inv_mk Mp)
  have ht_p : ∃ t : Γ(Mp.dual.obj, ⊤), t ≠ 0 := by
    have hnt2 : Nontrivial (Cohomology Mp.dual.obj 0) := by
      have heq := (cohomologyBaseLinearEquivOfIso p.asIdeal.ResidueField hdp_iso 0).finrank_eq
      rw [heq] at h1_Md
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have h0 : Module.finrank p.asIdeal.ResidueField (Cohomology Mp.dual.obj 0) = 0 :=
        Module.finrank_zero_of_subsingleton
      omega
    obtain ⟨c, hc⟩ := exists_ne (0 : Cohomology Mp.dual.obj 0)
    let e0 := Scheme.Modules.cohomologyZeroEquiv Mp.dual.obj
    exact ⟨e0 c, fun h0 ↦ hc (e0.injective (by simpa using h0))⟩
  obtain ⟨⟨eM⟩, ⟨eMd⟩⟩ := invertible_iso_unit_of_ne_zero_sections
    (κ := p.asIdeal.ResidueField) Mp hs_p ht_p
  exact ⟨⟨eM⟩, ⟨hdp_iso ≪≫ eMd⟩⟩

/-- Square-zero thickening rigidity over `κ(p)`: if every `R`-linear functional `M_P →ₗ[R] κ(p)`
vanishing on `qbar` is identically zero, then `κ(p) ⊗[R] (M_P ⧸ span {qbar})` vanishes and every
`M_P →ₗ[R] TrivSqZeroExt κ(p) (κ(p) ⊗[R] (M_P ⧸ span {qbar}))` vanishing on `qbar` is zero. -/
lemma sqZero_triv_of_forall_eval_zero_eq_zero {R : Type u} [CommRing R] (p : PrimeSpectrum R)
    {M_P : Type u} [AddCommGroup M_P] [Module R M_P] (qbar : M_P)
    (heval : ∀ φ : M_P →ₗ[R] p.asIdeal.ResidueField, φ qbar = 0 → φ = 0) :
    ∀ α : M_P →ₗ[R] TrivSqZeroExt p.asIdeal.ResidueField
      (p.asIdeal.ResidueField ⊗[R] (M_P ⧸ Submodule.span R {qbar})), α qbar = 0 → α = 0 := by
  let κ := p.asIdeal.ResidueField
  let C := M_P ⧸ Submodule.span R {qbar}
  let V_P := κ ⊗[R] C
  have hV_dual_zero : ∀ ψ : V_P →ₗ[κ] κ, ψ = 0 := by
    intro ψ
    let φ : M_P →ₗ[R] κ :=
      { toFun m := ψ ((1 : κ) ⊗ₜ[R] (Submodule.span R {qbar}).mkQ m)
        map_add' m₁ m₂ := by simp [TensorProduct.tmul_add]
        map_smul' r m := by
          simp only [RingHom.id_apply, _root_.map_smul, TensorProduct.tmul_smul]
          exact (ψ.restrictScalars R).map_smul r ((1 : κ) ⊗ₜ[R] (Submodule.span R {qbar}).mkQ m) }
    have hφ0 : φ qbar = 0 := by
      simp [φ, (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Set.mem_singleton _))]
    have hφ := heval φ hφ0
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp [hx, hy]
    | tmul c x =>
      obtain ⟨m, rfl⟩ := (Submodule.span R {qbar}).mkQ_surjective x
      rw [← _root_.mul_one c, ← smul_eq_mul, ← TensorProduct.smul_tmul', ψ.map_smul]
      have hm : ψ ((1 : κ) ⊗ₜ[R] (Submodule.span R {qbar}).mkQ m) = 0 :=
        LinearMap.congr_fun hφ m
      rw [hm, smul_zero, LinearMap.zero_apply]
  have hV_sub : Subsingleton V_P := by
    refine ⟨fun a b ↦ ?_⟩
    suffices h0 : ∀ v : V_P, v = 0 from (h0 a).trans (h0 b).symm
    intro v
    let bV := Module.Free.chooseBasis κ V_P
    apply bV.ext_elem
    intro i
    rw [map_zero]
    exact LinearMap.congr_fun (hV_dual_zero (bV.coord i)) v
  intro α hα
  let α₁ : M_P →ₗ[R] κ :=
    { toFun m := (α m).fst
      map_add' m₁ m₂ := by simp
      map_smul' r m := by
        simp only [RingHom.id_apply, LinearMap.map_smul, Algebra.smul_def, TrivSqZeroExt.fst_mul]
        rw [IsScalarTower.algebraMap_apply R κ (TrivSqZeroExt κ V_P) r,
          TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl] }
  have hα₁0 : α₁ qbar = 0 := by simp [α₁, hα]
  have hα₁ := heval α₁ hα₁0
  apply LinearMap.ext
  intro m
  apply TrivSqZeroExt.ext
  · exact LinearMap.congr_fun hα₁ m
  · exact @Subsingleton.elim V_P hV_sub _ _

end Lib.HilbertModularForms.Geometry.Crystalline
