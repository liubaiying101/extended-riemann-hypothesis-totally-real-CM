module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
import Lib.General.Geometry.DenseComplexPoints
import Lib.RingTheory.GenericArc.Completion
import Lib.RingTheory.GenericArc.DVR
import Lib.RingTheory.Jacobson.Int
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.LinearAlgebra.TensorAlgebra.Basis
import Mathlib.Tactic.Lemma
import TauCeti.FieldTheory.IsAlgClosed.Embedding

/-!
# Existence of Complete-DVR Augmented Generic Arcs (`I_GA_aug`)

Proves `I_GA_aug` unconditionally for any concrete RM family `X` and augmented level closure `C_aug`
over a finite-type `ℤ`-algebra `O`:

1. `exists_rmGenericArcAug_of_isClosed`: for every closed point `z₀ : C_aug.scheme.left`, the
   stalk `A := C_aug.scheme.left.presheaf.stalk z₀` is a countable Noetherian local domain of
   characteristic zero with finite residue field, embedding into `ℂ` via the dense generic complex
   point `(C_aug.point X.τ₀).left`. Embedding `A` locally into a complete DVR `V` of cardinality
   `≤ 𝔠` (`Lib.RingTheory.GenericArc.exists_complete_dvr_embedding`), extending `A ↪ ℂ` to
   `E := FractionRing V` (`TauCeti.IsAlgClosed.exists_ringHom_extend_of_cardinal_le`), and choosing
   a rank-1 complex valuation dominating `V` (`New.exists_nnreal_valuation_le_comap_maximalIdeal`)
   yields `RMGenericArcAug X C_aug z₀`.
2. `i_ga_aug_of_finiteType_int`: specialization to closed points outside
   `rmAugOpenAbelianLocus X C_aug`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex NumberField Over Scheme
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New
open scoped Cardinal nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

private lemma countable_of_finiteType_aug {O R : Type} [CommRing O] [Countable O] [CommRing R]
    [Algebra O R] [hft : Algebra.FiniteType O R] : Countable R := by
  obtain ⟨s, hs⟩ := hft.out
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := O) ((↑) : s → R)) := by
    intro x
    have hx : x ∈ (MvPolynomial.aeval (R := O) ((↑) : s → R)).range := by
      rw [MvPolynomial.aeval_range, Subtype.range_coe_subtype, Finset.setOfPred_mem, hs]
      exact Algebra.mem_top
    exact hx
  exact Cardinal.mk_le_aleph0_iff.mp
    ((Cardinal.mk_le_of_surjective hsurj).trans Cardinal.mk_le_aleph0)

/-- Every closed point `z₀ : C_aug.scheme.left` has a complete-DVR augmented generic arc
`RMGenericArcAug X C_aug z₀` whose generic point lifts compatibly to `(C_aug.point X.τ₀).left`. -/
theorem exists_rmGenericArcAug_of_isClosed
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] [Countable O]
    [Algebra.FiniteType ℤ O]
    {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0)
    {z₀ : C_aug.scheme.left} (hz₀ : IsClosed ({z₀} : Set C_aug.scheme.left)) :
    Nonempty (RMGenericArcAug X C_aug z₀) := by
  let S : Scheme.{0} := C_aug.scheme.left
  let η₀ : Spec (CommRingCat.of ℂ) ⟶ S := (C_aug.point X.τ₀).left
  -- Step 1: `η₀` is a dense separating generic point of `S`, specializing to `z₀`.
  have h_dense : IsDenseFamily (fun _ : Unit ↦ η₀) :=
    isDenseFamily_rmAugLevelClosure_point_τ₀ X C_aug
  have h_sep : IsSeparatingFamily (fun _ : Unit ↦ η₀) := ⟨C_aug.isSeparatingFamily.1, h_dense⟩
  have h_spec : η₀ (IsLocalRing.closedPoint ℂ) ⤳ z₀ := by
    simpa [Set.range_const, ← specializes_iff_mem_closure] using h_dense z₀
  -- Step 2: Stalk `A` at `z₀` is a countable Noetherian local domain of char 0 with finite
  -- residue field, embedding into `ℂ` via `θ`.
  have : IsProper C_aug.scheme.hom := isProper_rmAugLevelClosure C_aug
  have : IsLocallyNoetherian S := isLocallyNoetherian_rmAugLevelClosure C_aug
  let A : CommRingCat.{0} := S.presheaf.stalk z₀
  have : IsNoetherianRing A := inferInstance
  have : Finite (IsLocalRing.ResidueField A) :=
    Lib.RingTheory.Jacobson.finite_stalk_residueField_of_isClosed_singleton C_aug.scheme.hom hz₀
  let θ_cat : A ⟶ CommRingCat.of ℂ := S.presheaf.stalkSpecializes h_spec ≫ stalkClosedPointTo η₀
  let θ : A →+* ℂ := θ_cat.hom
  obtain ⟨U, hU, hz₀U, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : S.Opens)) (Set.mem_univ z₀)
  have hΓ_count : Countable Γ(S, U) := by
    let g : Spec Γ(S, U) ⟶ Spec (CommRingCat.of O) := hU.fromSpec ≫ C_aug.scheme.hom
    have hg : LocallyOfFiniteType g := inferInstance
    obtain ⟨φ, hφ⟩ := Spec.map_surjective g
    have hft : φ.hom.FiniteType :=
      HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType).mp (hφ ▸ hg)
    let : Algebra O Γ(S, U) := φ.hom.toAlgebra
    have : Algebra.FiniteType O Γ(S, U) := RingHom.finiteType_algebraMap.mp hft
    exact countable_of_finiteType_aug (O := O) (R := Γ(S, U))
  have hη₀_mem : η₀ (IsLocalRing.closedPoint ℂ) ∈ U := h_spec.mem_open U.isOpen hz₀U
  have hηU : LandsIn η₀ U := landsIn_iff_mem.mpr hη₀_mem
  let ψ_sec : Γ(S, U) ⟶ CommRingCat.of ℂ := New.PointFn.evalSection η₀ hηU
  have hψ_sec_inj : Function.Injective ψ_sec.hom := (injective_iff_map_eq_zero _).mpr fun a ha ↦ by
    have h_ext := h_sep.pointFn_ext (New.PointFn.isRegularOn_ofSection a)
      (New.PointFn.isRegularOn_ofSection (0 : Γ(S, U)))
      (fun _ _ ↦ by
        rw [New.PointFn.ofSection_eq hηU, New.PointFn.ofSection_eq hηU, map_zero]
        exact ha)
      Γ(S, U) hU.fromSpec (New.landsIn_fromSpec hU (𝟙 _))
    rwa [← Category.id_comp hU.fromSpec, ← Spec.map_id, New.PointFn.ofSection_map_fromSpec,
      New.PointFn.ofSection_map_fromSpec] at h_ext
  have h_germ_θ : S.presheaf.germ U z₀ hz₀U ≫ θ_cat = ψ_sec := by
    apply Spec.map_injective
    apply (cancel_mono hU.fromSpec).1
    rw [Spec.map_comp, Category.assoc, ← IsAffineOpen.fromSpecStalk,
      hU.fromSpecStalk_eq_fromSpecStalk hz₀U, New.comp_fromSpecStalk_of_specializes η₀ h_spec,
      New.PointFn.map_evalSection_fromSpec hU hηU]
  let : Algebra Γ(S, U) A := S.presheaf.algebra_section_stalk ⟨z₀, hz₀U⟩
  have hloc := hU.isLocalization_stalk ⟨z₀, hz₀U⟩
  have hA_count : Countable A := by
    let M : Submonoid Γ(S, U) := (hU.primeIdealOf ⟨z₀, hz₀U⟩).asIdeal.primeCompl
    have hsurj : Function.Surjective (fun p : Γ(S, U) × M ↦ IsLocalization.mk' A p.1 p.2) := by
      intro x
      obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.mk'_surjective M x
      exact ⟨(a, s), hxs⟩
    exact Cardinal.mk_le_aleph0_iff.mp
      ((Cardinal.mk_le_of_surjective hsurj).trans Cardinal.mk_le_aleph0)
  have hθ_inj : Function.Injective θ := by
    apply hloc.injective_of_map_algebraMap_zero
    intro a ha
    have hψa : ψ_sec.hom a = 0 := by
      rw [← h_germ_θ, CommRingCat.hom_comp, RingHom.comp_apply,
        ← TopCat.Presheaf.stalk_open_algebraMap S.presheaf ⟨z₀, hz₀U⟩]
      exact ha
    have ha0 : a = 0 := hψ_sec_inj (hψa.trans (map_zero ψ_sec.hom).symm)
    rw [ha0, map_zero]
  have : IsDomain A := Function.Injective.isDomain θ hθ_inj
  have : CharZero A := ⟨fun m n h ↦
    Nat.cast_injective (R := ℂ) (by simpa only [map_natCast] using congrArg θ h)⟩
  -- Step 3: Embed `A` locally into a complete DVR `V` with finite residue field and `#V ≤ 𝔠`.
  obtain ⟨V, _, _, _, _, _, f, hf_inj, hf_loc, hV_card⟩ :=
    Lib.RingTheory.GenericArc.exists_complete_dvr_embedding A
  let E : Type := FractionRing V
  have hfE_inj : Function.Injective ((algebraMap V E).comp f) :=
    (IsFractionRing.injective V E).comp hf_inj
  have : CharZero E := ⟨fun m n h ↦
    Nat.cast_injective (R := A) (hfE_inj (by simpa only [map_natCast] using h))⟩
  have hE_card : #E ≤ Cardinal.continuum :=
    Lib.RingTheory.GenericArc.cardinal_fractionRing_le_continuum V hV_card
  -- Step 4: Extend `θ : A ↪ ℂ` along `A ↪ E` to `ι : E ↪ ℂ`.
  have hC_uncount : ℵ₀ < #ℂ := by
    rw [Cardinal.mk_complex]
    exact Cardinal.aleph0_lt_continuum
  obtain ⟨ι, hι_inj, hι_comp⟩ :=
    TauCeti.IsAlgClosed.exists_ringHom_extend_of_cardinal_le hC_uncount hfE_inj hθ_inj
      (by simpa [Cardinal.mk_complex] using hE_card)
  -- Step 5: Pick a rank-1 valuation `v : Valuation ℂ NNReal` dominating `V`.
  let : Algebra V ℂ := (ι.comp (algebraMap V E)).toAlgebra
  have : FaithfulSMul V ℂ :=
    (faithfulSMul_iff_algebraMap_injective V ℂ).mpr
      (hι_inj.comp (IsFractionRing.injective V E))
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hmax_eq : IsLocalRing.maximalIdeal V = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  have hp : IsLocalRing.maximalIdeal V ∈ (Ideal.span {ϖ}).minimalPrimes :=
    ⟨⟨inferInstance, hmax_eq.ge⟩, fun _ ⟨_, hle⟩ _ ↦ hmax_eq.le.trans hle⟩
  obtain ⟨v, ψ_val, hψ_eq, hψ_max⟩ :=
    New.exists_nnreal_valuation_le_comap_maximalIdeal ℂ (A := V) hp
  have hψ_loc : IsLocalHom ψ_val := ((IsLocalRing.local_hom_tfae ψ_val).out 4 1).1 hψ_max
  -- Step 6: Assemble `RMGenericArcAug X C_aug z₀`.
  refine ⟨{
    V := V
    E := E
    arc := Spec.map (CommRingCat.ofHom f) ≫ S.fromSpecStalk z₀
    arc_closed := by
      have : IsLocalHom f := hf_loc
      exact (congrArg (S.fromSpecStalk z₀) Spec_closedPoint).trans fromSpecStalk_closedPoint
    ι := ι
    v := v
    ψ := ψ_val
    ψ_eq := fun a ↦ hψ_eq a
    ψ_local := hψ_loc
    compat := by
      have hcomp_cat :
          CommRingCat.ofHom f ≫ CommRingCat.ofHom (algebraMap V E) ≫ CommRingCat.ofHom ι = θ_cat :=
        CommRingCat.hom_ext hι_comp
      rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp, hcomp_cat]
      exact New.comp_fromSpecStalk_of_specializes η₀ h_spec
  }⟩

/-- Unconditional discharge of the Fix-B1 augmented generic-arc pillar interface `I_GA_aug X C_aug`
for any concrete RM family `X` and augmented level closure `C_aug` over a finite-type `ℤ`-algebra
`O`. -/
theorem i_ga_aug_of_finiteType_int
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] [Countable O]
    [Algebra.FiniteType ℤ O]
    {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) :
    I_GA_aug X C_aug :=
  fun _ hz₀ _ ↦ exists_rmGenericArcAug_of_isClosed X C_aug hz₀

end Lib.HilbertModularForms.Geometry.Engine
