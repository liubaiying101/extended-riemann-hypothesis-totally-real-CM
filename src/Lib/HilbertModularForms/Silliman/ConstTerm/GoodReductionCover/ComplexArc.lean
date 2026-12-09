module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
import Lib.General.Geometry.DenseComplexPoints
import Lib.RingTheory.GenericArc.Completion
import Lib.RingTheory.GenericArc.DVR
import Lib.RingTheory.Jacobson.Int
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import TauCeti.FieldTheory.IsAlgClosed.Embedding

/-!
# Complete-DVR Arcs Through Closed Points of an Arbitrary Scheme

Generalises `exists_rmGenericArcAug_of_isClosed` (`Geometry/Engine/Compactification/GenericArcAug.lean`)
from the augmented level closure to an arbitrary reduced scheme `Y`, locally of finite type over a
countable Noetherian finite-type `ℤ`-algebra `O`, with a dense complex point `η : Spec ℂ ⟶ Y`:

1. `SchemeComplexArc η y₀`: a complete DVR `V` with finite residue field, `E = Frac V`, an
   embedding `ι : E → ℂ`, a rank-one valuation `v` on `ℂ` dominating `V` (`ψ : V → 𝒪_v` local), and
   an arc `Spec V ⟶ Y` centred at `y₀` whose `ι`-generic point is `η`;
2. `exists_schemeComplexArc_of_isClosed`: such an arc exists through every closed point `y₀`;
3. `SchemeComplexArc.toRMGenericArc`: pushing the arc forward along `g : Y ⟶ C.scheme.left` with
   `η ≫ g = (C.point X.τ₀).left` gives an `RMGenericArc X (g y₀)` with the same valuation.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex NumberField Over Scheme
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New
open scoped Cardinal nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

/-- A complete-DVR arc through `y₀ : Y` whose generic point lifts to the complex point `η`
compatibly with a complex valuation `v`. -/
structure SchemeComplexArc {Y : Scheme.{0}} (η : Spec (CommRingCat.of ℂ) ⟶ Y) (y₀ : Y) :
    Type 1 where
  V : Type
  [cr : CommRing V]
  [dom : IsDomain V]
  [dvr : IsDiscreteValuationRing V]
  [fin : Finite (IsLocalRing.ResidueField V)]
  [complete : IsAdicComplete (IsLocalRing.maximalIdeal V) V]
  E : Type
  [fld : Field E]
  [alg : Algebra V E]
  [frac : IsFractionRing V E]
  [char0 : CharZero E]
  arc : Spec (CommRingCat.of V) ⟶ Y
  arc_closed : arc (IsLocalRing.closedPoint V) = y₀
  ι : E →+* ℂ
  v : Valuation ℂ NNReal
  ψ : V →+* v.valuationSubring
  ψ_eq : ∀ a, (ψ a : ℂ) = ι (algebraMap V E a)
  ψ_local : IsLocalHom ψ
  compat :
    Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (algebraMap V E)) ≫ arc = η

attribute [instance] SchemeComplexArc.cr SchemeComplexArc.dom SchemeComplexArc.dvr
  SchemeComplexArc.fin SchemeComplexArc.complete SchemeComplexArc.fld SchemeComplexArc.alg
  SchemeComplexArc.frac SchemeComplexArc.char0

namespace SchemeComplexArc

variable {Y : Scheme.{0}} {η : Spec (CommRingCat.of ℂ) ⟶ Y} {y₀ : Y}

/-- The valuation-ring arc `Spec 𝒪_v ⟶ Y` induced along `ψ`. -/
def valArc (a : SchemeComplexArc η y₀) : Spec (CommRingCat.of a.v.valuationSubring) ⟶ Y :=
  Spec.map (CommRingCat.ofHom a.ψ) ≫ a.arc

lemma valArc_closed (a : SchemeComplexArc η y₀) :
    a.valArc (IsLocalRing.closedPoint a.v.valuationSubring) = y₀ := by
  have : IsLocalHom a.ψ := a.ψ_local
  have hcp : Spec.map (CommRingCat.ofHom a.ψ) (IsLocalRing.closedPoint a.v.valuationSubring) =
      IsLocalRing.closedPoint a.V :=
    PrimeSpectrum.ext (IsLocalRing.maximalIdeal_comap a.ψ)
  change a.arc (Spec.map (CommRingCat.ofHom a.ψ) (IsLocalRing.closedPoint a.v.valuationSubring)) =
    y₀
  rw [hcp, a.arc_closed]

lemma specMap_comp_valArc (a : SchemeComplexArc η y₀) :
    specMap a.v.valuationSubring.subtype ≫ a.valArc = η := by
  have hcomp : a.v.valuationSubring.subtype.comp a.ψ = a.ι.comp (algebraMap a.V a.E) := by
    ext x
    exact a.ψ_eq x
  rw [valArc, specMap, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  exact a.compat

/-- The ring map `O → 𝒪_v` induced by the valuation arc and a structure morphism `Y ⟶ Spec O`. -/
def baseHom (a : SchemeComplexArc η y₀) {O : Type} [CommRing O] (sY : Y ⟶ Spec (CommRingCat.of O)) :
    CommRingCat.of O ⟶ CommRingCat.of a.v.valuationSubring :=
  Spec.preimage (a.valArc ≫ sY)

/-- Push-forward of the arc along `g : Y ⟶ C.scheme.left` with `η ≫ g = (C.point X.τ₀).left`. -/
def toRMGenericArc (a : SchemeComplexArc η y₀)
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (g : Y ⟶ C.scheme.left)
    (hg : η ≫ g = (C.point X.τ₀).left) : RMGenericArc X (g y₀) where
  V := a.V
  E := a.E
  arc := a.arc ≫ g
  arc_closed := by
    change g (a.arc (IsLocalRing.closedPoint a.V)) = g y₀
    rw [a.arc_closed]
  ι := a.ι
  v := a.v
  ψ := a.ψ
  ψ_eq := a.ψ_eq
  ψ_local := a.ψ_local
  compat := by
    have h := congrArg (· ≫ g) a.compat
    simp only [Category.assoc] at h
    exact h.trans hg

@[simp] lemma toRMGenericArc_v (a : SchemeComplexArc η y₀)
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (g : Y ⟶ C.scheme.left)
    (hg : η ≫ g = (C.point X.τ₀).left) : (a.toRMGenericArc X g hg).v = a.v := by
  rfl

end SchemeComplexArc

private lemma countable_of_finiteType' {O R : Type} [CommRing O] [Countable O] [CommRing R]
    [Algebra O R] [hft : Algebra.FiniteType O R] : Countable R := by
  obtain ⟨s, hs⟩ := hft.out
  have : Countable (MvPolynomial s O) :=
    inferInstanceAs (Countable (AddMonoidAlgebra O (s →₀ ℕ)))
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := O) ((↑) : s → R)) := by
    intro x
    have hx : x ∈ (MvPolynomial.aeval (R := O) ((↑) : s → R)).range := by
      rw [MvPolynomial.aeval_range, Subtype.range_coe_subtype, Finset.setOfPred_mem, hs]
      exact Algebra.mem_top
    exact hx
  exact Cardinal.mk_le_aleph0_iff.mp
    ((Cardinal.mk_le_of_surjective hsurj).trans Cardinal.mk_le_aleph0)

/-- Every closed point `y₀` of a reduced scheme `Y`, locally of finite type over a countable
Noetherian finite-type `ℤ`-algebra, with a dense complex point `η`, carries a complete-DVR arc
`SchemeComplexArc η y₀`. -/
theorem exists_schemeComplexArc_of_isClosed {O : Type} [CommRing O] [IsNoetherianRing O]
    [Countable O] [Algebra.FiniteType ℤ O] {Y : Scheme.{0}} (sY : Y ⟶ Spec (CommRingCat.of O))
    [LocallyOfFiniteType sY] {η : Spec (CommRingCat.of ℂ) ⟶ Y}
    (h_sep : IsSeparatingFamily (fun _ : Unit ↦ η)) {y₀ : Y}
    (hy₀ : IsClosed ({y₀} : Set Y)) : Nonempty (SchemeComplexArc η y₀) := by
  have h_dense : IsDenseFamily (fun _ : Unit ↦ η) := h_sep.2
  have h_spec : η (IsLocalRing.closedPoint ℂ) ⤳ y₀ := by
    simpa [Set.range_const, ← specializes_iff_mem_closure] using h_dense y₀
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  let A : CommRingCat.{0} := Y.presheaf.stalk y₀
  have : IsNoetherianRing A := inferInstance
  have : Finite (IsLocalRing.ResidueField A) :=
    Lib.RingTheory.Jacobson.finite_stalk_residueField_of_isClosed_singleton sY hy₀
  let θ_cat : A ⟶ CommRingCat.of ℂ := Y.presheaf.stalkSpecializes h_spec ≫ stalkClosedPointTo η
  let θ : A →+* ℂ := θ_cat.hom
  obtain ⟨U, hU, hy₀U, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : Y.Opens))
    (Set.mem_univ y₀)
  have hΓ_count : Countable Γ(Y, U) := by
    let g : Spec Γ(Y, U) ⟶ Spec (CommRingCat.of O) := hU.fromSpec ≫ sY
    have hg : LocallyOfFiniteType g := inferInstance
    obtain ⟨φ, hφ⟩ := Spec.map_surjective g
    have hft : φ.hom.FiniteType :=
      HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType).mp (hφ ▸ hg)
    let : Algebra O Γ(Y, U) := φ.hom.toAlgebra
    have : Algebra.FiniteType O Γ(Y, U) := RingHom.finiteType_algebraMap.mp hft
    exact countable_of_finiteType' (O := O) (R := Γ(Y, U))
  have hη_mem : η (IsLocalRing.closedPoint ℂ) ∈ U := h_spec.mem_open U.isOpen hy₀U
  have hηU : LandsIn η U := landsIn_iff_mem.mpr hη_mem
  let ψ_sec : Γ(Y, U) ⟶ CommRingCat.of ℂ := New.PointFn.evalSection η hηU
  have hψ_sec_inj : Function.Injective ψ_sec.hom := (injective_iff_map_eq_zero _).mpr fun a ha ↦ by
    have h_ext := h_sep.pointFn_ext (New.PointFn.isRegularOn_ofSection a)
      (New.PointFn.isRegularOn_ofSection (0 : Γ(Y, U)))
      (fun _ _ ↦ by
        rw [New.PointFn.ofSection_eq hηU, New.PointFn.ofSection_eq hηU, map_zero]
        exact ha)
      Γ(Y, U) hU.fromSpec (New.landsIn_fromSpec hU (𝟙 _))
    rwa [← Category.id_comp hU.fromSpec, ← Spec.map_id, New.PointFn.ofSection_map_fromSpec,
      New.PointFn.ofSection_map_fromSpec] at h_ext
  have h_germ_θ : Y.presheaf.germ U y₀ hy₀U ≫ θ_cat = ψ_sec := by
    apply Spec.map_injective
    apply (cancel_mono hU.fromSpec).1
    rw [Spec.map_comp, Category.assoc, ← IsAffineOpen.fromSpecStalk,
      hU.fromSpecStalk_eq_fromSpecStalk hy₀U, New.comp_fromSpecStalk_of_specializes η h_spec,
      New.PointFn.map_evalSection_fromSpec hU hηU]
  let : Algebra Γ(Y, U) A := Y.presheaf.algebra_section_stalk ⟨y₀, hy₀U⟩
  have hloc := hU.isLocalization_stalk ⟨y₀, hy₀U⟩
  have hA_count : Countable A := by
    let M : Submonoid Γ(Y, U) := (hU.primeIdealOf ⟨y₀, hy₀U⟩).asIdeal.primeCompl
    have hsurj : Function.Surjective (fun p : Γ(Y, U) × M ↦ IsLocalization.mk' A p.1 p.2) := by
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
        ← TopCat.Presheaf.stalk_open_algebraMap Y.presheaf ⟨y₀, hy₀U⟩]
      exact ha
    have ha0 : a = 0 := hψ_sec_inj (hψa.trans (map_zero ψ_sec.hom).symm)
    rw [ha0, map_zero]
  have : IsDomain A := Function.Injective.isDomain θ hθ_inj
  have : CharZero A := ⟨fun m n h ↦
    Nat.cast_injective (R := ℂ) (by simpa only [map_natCast] using congrArg θ h)⟩
  obtain ⟨V, _, _, _, _, _, f, hf_inj, hf_loc, hV_card⟩ :=
    Lib.RingTheory.GenericArc.exists_complete_dvr_embedding A
  let E : Type := FractionRing V
  have hfE_inj : Function.Injective ((algebraMap V E).comp f) :=
    (IsFractionRing.injective V E).comp hf_inj
  have : CharZero E := ⟨fun m n h ↦
    Nat.cast_injective (R := A) (hfE_inj (by simpa only [map_natCast] using h))⟩
  have hE_card : #E ≤ Cardinal.continuum :=
    Lib.RingTheory.GenericArc.cardinal_fractionRing_le_continuum V hV_card
  have hC_uncount : ℵ₀ < #ℂ := by
    rw [Cardinal.mk_complex]
    exact Cardinal.aleph0_lt_continuum
  obtain ⟨ι, hι_inj, hι_comp⟩ :=
    TauCeti.IsAlgClosed.exists_ringHom_extend_of_cardinal_le hC_uncount hfE_inj hθ_inj
      (by simpa [Cardinal.mk_complex] using hE_card)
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
  refine ⟨{
    V := V
    E := E
    arc := Spec.map (CommRingCat.ofHom f) ≫ Y.fromSpecStalk y₀
    arc_closed := by
      have : IsLocalHom f := hf_loc
      exact (congrArg (Y.fromSpecStalk y₀) Spec_closedPoint).trans fromSpecStalk_closedPoint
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
      exact New.comp_fromSpecStalk_of_specializes η h_spec }⟩

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
