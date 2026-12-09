module

public import Lib.HilbertModularForms.Geometry.Engine.EquivRelStableOpen
public import TauCeti.AlgebraicGeometry.Quotient.EquivalenceRelation
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma

/-!
# Affine Invariants and Localization of Finite Locally Free Equivalence Relations

Defines the invariant subring `relInvariants p₁ p₂ U` on each `U : RelStableAffineOpens p₁ p₂`,
identifies `Spec (relInvariants p₁ p₂ U)` with TauCeti's `affineCoequalizer`, characterizes point
fibres as `R`-orbits, proves invariant basic opens form a basis of stable opens inside `U`, and
shows that invariants commute with localization at invariant sections.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace Lib.HilbertModularForms.Geometry.Engine

universe u

variable {R X : Scheme.{u}} (p₁ p₂ : R ⟶ X)

/-- Ring of `R`-invariant sections over a stable affine open `U`. -/
def relInvariants (U : RelStableAffineOpens p₁ p₂) : Subring Γ(X, U.val) :=
  (p₁.appLE U.val (p₁ ⁻¹ᵁ U.val) le_rfl).hom.eqLocus
    (p₂.appLE U.val (p₁ ⁻¹ᵁ U.val) U.property.2.le).hom

variable {p₁ p₂}

private lemma appLE_res {U V : RelStableAffineOpens p₁ p₂} (h : V ≤ U) (q : R ⟶ X)
    (eU : p₁ ⁻¹ᵁ U.val ≤ q ⁻¹ᵁ U.val) (eV : p₁ ⁻¹ᵁ V.val ≤ q ⁻¹ᵁ V.val) :
    X.presheaf.map (@homOfLE X.Opens _ V.val U.val h).op ≫ q.appLE V.val (p₁ ⁻¹ᵁ V.val) eV =
      q.appLE U.val (p₁ ⁻¹ᵁ U.val) eU ≫
        R.presheaf.map (homOfLE ((Opens.map p₁.base).map (@homOfLE X.Opens _ V.val U.val h)).le).op := by
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

theorem mem_relInvariants_res {U V : RelStableAffineOpens p₁ p₂} (h : V ≤ U)
    (a : relInvariants p₁ p₂ U) :
    (X.presheaf.map (homOfLE h).op).hom a.val ∈ relInvariants p₁ p₂ V := by
  rw [relInvariants, RingHom.mem_eqLocus, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply]
  change (X.presheaf.map (@homOfLE X.Opens _ V.val U.val h).op ≫
      p₁.appLE V.val (p₁ ⁻¹ᵁ V.val) le_rfl).hom a.val =
    (X.presheaf.map (@homOfLE X.Opens _ V.val U.val h).op ≫
      p₂.appLE V.val (p₁ ⁻¹ᵁ V.val) V.property.2.le).hom a.val
  rw [appLE_res h p₁ le_rfl le_rfl, appLE_res h p₂ U.property.2.le V.property.2.le,
    CommRingCat.comp_apply, CommRingCat.comp_apply, a.property]

/-- Restriction homomorphism of invariant rings along `V ≤ U`. -/
def relInvariantsRes {U V : RelStableAffineOpens p₁ p₂} (h : V ≤ U) :
    relInvariants p₁ p₂ U →+* relInvariants p₁ p₂ V :=
  ((X.presheaf.map (homOfLE h).op).hom.comp (relInvariants p₁ p₂ U).subtype).codRestrict _
    (mem_relInvariants_res h)

@[simp]
theorem coe_relInvariantsRes {U V : RelStableAffineOpens p₁ p₂} (h : V ≤ U)
    (a : relInvariants p₁ p₂ U) :
    (relInvariantsRes h a : Γ(X, V.val)) = (X.presheaf.map (homOfLE h).op).hom a.val := rfl

theorem isRelStable_basicOpen_of_mem_relInvariants (U : RelStableAffineOpens p₁ p₂)
    (r : relInvariants p₁ p₂ U) : IsRelStable p₁ p₂ (X.basicOpen r.val) := by
  rw [IsRelStable, p₁.preimage_basicOpen, ← Scheme.Hom.appLE_eq_app]
  have hle : p₂ ⁻¹ᵁ X.basicOpen r.val ≤ p₁ ⁻¹ᵁ U.val :=
    (p₂.preimage_mono (X.basicOpen_le r.val)).trans U.property.2.symm.le
  rw [← inf_eq_right.mpr hle, ← Scheme.basicOpen_appLE p₂ (p₁ ⁻¹ᵁ U.val) U.val U.property.2.le]
  exact congrArg R.basicOpen r.property

/-- Basic open of an invariant section over a stable affine open, as a stable affine open. -/
def RelStableAffineOpens.basicOpen (U : RelStableAffineOpens p₁ p₂) (r : relInvariants p₁ p₂ U) :
    RelStableAffineOpens p₁ p₂ :=
  ⟨X.basicOpen r.val, U.property.1.basicOpen r.val,
    isRelStable_basicOpen_of_mem_relInvariants U r⟩

/-- Affine quotient projection `Spec Γ(X, U) ⟶ Spec (relInvariants U)`. -/
def relAffineπ (U : RelStableAffineOpens p₁ p₂) :
    Spec Γ(X, U.val) ⟶ Spec (.of (relInvariants p₁ p₂ U)) :=
  Spec.map (CommRingCat.ofHom (relInvariants p₁ p₂ U).subtype)

private lemma Opens_ι_appLE_top {Y : Scheme.{u}} (W : Y.Opens) :
    W.ι.appLE W ⊤ (by simp) = W.topIso.inv := by
  rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
  rfl

private lemma appTop_relRestrict {U : RelStableAffineOpens p₁ p₂}
    (k : (p₁ ⁻¹ᵁ U.val).toScheme ⟶ U.val.toScheme) (q : R ⟶ X)
    (hk : k ≫ U.val.ι = (p₁ ⁻¹ᵁ U.val).ι ≫ q) (e : p₁ ⁻¹ᵁ U.val ≤ q ⁻¹ᵁ U.val) :
    U.val.topIso.inv ≫ k.appTop = q.appLE U.val (p₁ ⁻¹ᵁ U.val) e ≫ (p₁ ⁻¹ᵁ U.val).topIso.inv := by
  have hL : U.val.topIso.inv ≫ k.appTop = (k ≫ U.val.ι).appLE U.val ⊤
      (by rw [hk, Scheme.Hom.comp_preimage]; exact fun z _ ↦ e z.property) := by
    rw [← Opens_ι_appLE_top U.val, Scheme.Hom.appTop, ← Scheme.Hom.appLE_eq_app]
    exact Scheme.Hom.appLE_comp_appLE k U.val.ι U.val ⊤ (k ⁻¹ᵁ ⊤) (by simp) le_rfl
  have hR : q.appLE U.val (p₁ ⁻¹ᵁ U.val) e ≫ (p₁ ⁻¹ᵁ U.val).topIso.inv =
      ((p₁ ⁻¹ᵁ U.val).ι ≫ q).appLE U.val ⊤
        (by rw [Scheme.Hom.comp_preimage]; exact fun z _ ↦ e z.property) := by
    rw [← Opens_ι_appLE_top (p₁ ⁻¹ᵁ U.val), Scheme.Hom.appLE_comp_appLE]
  rw [hL, hR]; generalize_proofs pf₁ pf₂; revert pf₁; rw [hk]; intro pf₁; rfl

theorem exists_relAffineπ_iso_affineCoequalizer (U : RelStableAffineOpens p₁ p₂) :
    ∃ e : Spec (.of (relInvariants p₁ p₂ U)) ≅
        (relRestrict₁ U.property.2).affineCoequalizer (relRestrict₂ U.property.2),
      U.property.1.isoSpec.hom ≫ relAffineπ U ≫ e.hom =
        (relRestrict₁ U.property.2).affineCoequalizerπ (relRestrict₂ U.property.2) := by
  have h1 := appTop_relRestrict (relRestrict₁ U.property.2) p₁ (relRestrict₁_ι U.property.2) le_rfl
  have h2 := appTop_relRestrict (relRestrict₂ U.property.2) p₂ (relRestrict₂_ι U.property.2)
    U.property.2.le
  have hmem (a : Γ(X, U.val)) : a ∈ relInvariants p₁ p₂ U ↔
      U.val.topIso.inv a ∈
        (relRestrict₁ U.property.2).appTop.hom.eqLocus (relRestrict₂ U.property.2).appTop.hom := by
    rw [relInvariants, RingHom.mem_eqLocus, RingHom.mem_eqLocus,
      show (relRestrict₁ U.property.2).appTop.hom (U.val.topIso.inv a) =
        (p₁ ⁻¹ᵁ U.val).topIso.inv ((p₁.appLE U.val (p₁ ⁻¹ᵁ U.val) le_rfl).hom a) from by
        rw [← CommRingCat.comp_apply, h1, CommRingCat.comp_apply],
      show (relRestrict₂ U.property.2).appTop.hom (U.val.topIso.inv a) =
        (p₁ ⁻¹ᵁ U.val).topIso.inv ((p₂.appLE U.val (p₁ ⁻¹ᵁ U.val) U.property.2.le).hom a) from by
        rw [← CommRingCat.comp_apply, h2, CommRingCat.comp_apply]]
    exact (ConcreteCategory.bijective_of_isIso (p₁ ⁻¹ᵁ U.val).topIso.inv).1.eq_iff.symm
  have hhi (a : Γ(X, U.val)) : U.val.topIso.hom (U.val.topIso.inv a) = a := by
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
  have hih (b : Γ(U.val.toScheme, ⊤)) : U.val.topIso.inv (U.val.topIso.hom b) = b := by
    rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
  let φ : relInvariants p₁ p₂ U ≃+*
      (relRestrict₁ U.property.2).appTop.hom.eqLocus (relRestrict₂ U.property.2).appTop.hom :=
    { toFun a := ⟨U.val.topIso.inv a.val, (hmem a.val).mp a.property⟩
      invFun b := ⟨U.val.topIso.hom b.val, (hmem _).mpr (by rw [hih]; exact b.property)⟩
      left_inv a := Subtype.ext (hhi a.val)
      right_inv b := Subtype.ext (hih b.val)
      map_add' _ _ := Subtype.ext (map_add _ _ _)
      map_mul' _ _ := Subtype.ext (map_mul _ _ _) }
  refine ⟨(Scheme.Spec.mapIso φ.toCommRingCatIso.op).symm, ?_⟩
  rw [IsAffineOpen.isoSpec_hom, Scheme.Opens.toSpecΓ, relAffineπ, Scheme.Hom.affineCoequalizerπ_def]
  simp only [Iso.symm_hom, Functor.mapIso_inv, Iso.op_inv, Scheme.Spec_map, Quiver.Hom.unop_op,
    Category.assoc, ← Spec.map_comp]
  congr 2; ext x; exact hih x.val

private lemma relAffineπ_eq_comp_affineCoequalizerπ (U : RelStableAffineOpens p₁ p₂) :
    ∃ e : Spec (.of (relInvariants p₁ p₂ U)) ≅
        (relRestrict₁ U.property.2).affineCoequalizer (relRestrict₂ U.property.2),
      relAffineπ U = U.property.1.isoSpec.inv ≫
        (relRestrict₁ U.property.2).affineCoequalizerπ (relRestrict₂ U.property.2) ≫ e.inv := by
  obtain ⟨e, he⟩ := exists_relAffineπ_iso_affineCoequalizer U
  exact ⟨e, by simp [← he]⟩

section FLF

variable [IsEquivalenceRelation p₁ p₂] [IsFinite p₁] [Flat p₁] [LocallyOfFinitePresentation p₁]

private lemma relAffineπ_properties (U : RelStableAffineOpens p₁ p₂) :
    IsFinite (relAffineπ U) ∧ Flat (relAffineπ U) ∧ Surjective (relAffineπ U) ∧
      LocallyOfFinitePresentation (relAffineπ U) := by
  have : IsAffine U.val.toScheme := U.property.1
  have := isEquivalenceRelation_relRestrict U.property.2
  have := isFinite_relRestrict₁ U.property.2
  have := flat_relRestrict₁ U.property.2
  have := locallyOfFinitePresentation_relRestrict₁ U.property.2
  obtain ⟨e, he⟩ := relAffineπ_eq_comp_affineCoequalizerπ U
  rw [he]
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

theorem isFinite_relAffineπ (U : RelStableAffineOpens p₁ p₂) : IsFinite (relAffineπ U) :=
  (relAffineπ_properties U).1

theorem flat_relAffineπ (U : RelStableAffineOpens p₁ p₂) : Flat (relAffineπ U) :=
  (relAffineπ_properties U).2.1

theorem surjective_relAffineπ (U : RelStableAffineOpens p₁ p₂) : Surjective (relAffineπ U) :=
  (relAffineπ_properties U).2.2.1

theorem locallyOfFinitePresentation_relAffineπ (U : RelStableAffineOpens p₁ p₂) :
    LocallyOfFinitePresentation (relAffineπ U) :=
  (relAffineπ_properties U).2.2.2

theorem relAffineπ_eq_iff_exists (U : RelStableAffineOpens p₁ p₂) (p q : Spec Γ(X, U.val)) :
    relAffineπ U p = relAffineπ U q ↔
      ∃ z : R, p₁ z = U.property.1.fromSpec p ∧ p₂ z = U.property.1.fromSpec q := by
  have hU := U.property.2
  have : IsAffine U.val.toScheme := U.property.1
  have := isEquivalenceRelation_relRestrict hU
  have := isFinite_relRestrict₁ hU
  have := flat_relRestrict₁ hU
  have := locallyOfFinitePresentation_relRestrict₁ hU
  obtain ⟨e, he⟩ := exists_relAffineπ_iso_affineCoequalizer U
  constructor
  · intro hpq
    have : IsAffine (p₁ ⁻¹ᵁ U.val).toScheme := isAffine_of_isAffineHom (relRestrict₁ hU)
    let := (relRestrict₁ hU).appTop.hom.toAlgebra
    have hrel : (algebraMap Γ(U.val.toScheme, ⊤) Γ((p₁ ⁻¹ᵁ U.val).toScheme, ⊤)).IsSpecEquivRel
        (relRestrict₂ hU).appTop.hom :=
      (relRestrict₁ hU).isSpecEquivRel_appTop (relRestrict₂ hU)
    have : Module.Finite Γ(U.val.toScheme, ⊤) Γ((p₁ ⁻¹ᵁ U.val).toScheme, ⊤) :=
      (relRestrict₁ hU).finite_appTop
    have : Module.Flat Γ(U.val.toScheme, ⊤) Γ((p₁ ⁻¹ᵁ U.val).toScheme, ⊤) :=
      HasRingHomProperty.appTop @Flat (relRestrict₁ hU) ‹_›
    have : Algebra.FinitePresentation Γ(U.val.toScheme, ⊤) Γ((p₁ ⁻¹ᵁ U.val).toScheme, ⊤) :=
      HasRingHomProperty.appTop @LocallyOfFinitePresentation (relRestrict₁ hU) ‹_›
    have := Module.FinitePresentation.of_finite_of_finitePresentation
      Γ(U.val.toScheme, ⊤) Γ((p₁ ⁻¹ᵁ U.val).toScheme, ⊤)
    have := Module.Flat.projective_of_finitePresentation
      (R := Γ(U.val.toScheme, ⊤)) (M := Γ((p₁ ⁻¹ᵁ U.val).toScheme, ⊤))
    let x := U.property.1.isoSpec.inv p
    let y := U.property.1.isoSpec.inv q
    have hxy : (relRestrict₁ hU).affineCoequalizerπ (relRestrict₂ hU) x =
        (relRestrict₁ hU).affineCoequalizerπ (relRestrict₂ hU) y := by
      have hx : U.property.1.isoSpec.hom x = p := by simp [x, ← Scheme.Hom.comp_apply]
      have hy : U.property.1.isoSpec.hom y = q := by simp [y, ← Scheme.Hom.comp_apply]
      rw [← he, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hx,
        Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hy, hpq]
    have hcomap :
        (U.val.toScheme.toSpecΓ x).comap
            ((algebraMap Γ(U.val.toScheme, ⊤) Γ((p₁ ⁻¹ᵁ U.val).toScheme, ⊤)).eqLocus
              (relRestrict₂ hU).appTop.hom).subtype =
          (U.val.toScheme.toSpecΓ y).comap
            ((algebraMap Γ(U.val.toScheme, ⊤) Γ((p₁ ⁻¹ᵁ U.val).toScheme, ⊤)).eqLocus
              (relRestrict₂ hU).appTop.hom).subtype := by
      rw [Scheme.Hom.affineCoequalizerπ_def, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
        Spec.map_apply, Spec.map_apply, CommRingCat.hom_ofHom] at hxy
      exact hxy
    obtain ⟨r, hr₁, hr₂⟩ := hrel.comap_subtype_eqLocus_eq_iff.mp hcomap
    let z' : (p₁ ⁻¹ᵁ U.val).toScheme := (p₁ ⁻¹ᵁ U.val).toScheme.isoSpec.inv r
    have hz' : (p₁ ⁻¹ᵁ U.val).toScheme.toSpecΓ z' = r := by
      change ((p₁ ⁻¹ᵁ U.val).toScheme.isoSpec.inv ≫ (p₁ ⁻¹ᵁ U.val).toScheme.toSpecΓ) r = r
      rw [Scheme.isoSpec_inv_toSpecΓ]; rfl
    have lift_eq (k : (p₁ ⁻¹ᵁ U.val).toScheme ⟶ U.val.toScheme) {w : U.val.toScheme}
        (hw : U.val.toScheme.toSpecΓ (k z') = U.val.toScheme.toSpecΓ w) : k z' = w := by
      have h := congrArg U.val.toScheme.isoSpec.inv hw
      change (U.val.toScheme.toSpecΓ ≫ U.val.toScheme.isoSpec.inv) (k z') =
        (U.val.toScheme.toSpecΓ ≫ U.val.toScheme.isoSpec.inv) w at h
      simpa using h
    have hux : relRestrict₁ hU z' = x := lift_eq _ (by
      rw [← Scheme.Hom.comp_apply, Scheme.toSpecΓ_naturality, Scheme.Hom.comp_apply, hz']; exact hr₁)
    have huy : relRestrict₂ hU z' = y := lift_eq _ (by
      rw [← Scheme.Hom.comp_apply, Scheme.toSpecΓ_naturality, Scheme.Hom.comp_apply, hz']; exact hr₂)
    refine ⟨(p₁ ⁻¹ᵁ U.val).ι z', ?_, ?_⟩
    · rw [← Scheme.Hom.comp_apply, ← relRestrict₁_ι hU, Scheme.Hom.comp_apply, hux]; rfl
    · rw [← Scheme.Hom.comp_apply, ← relRestrict₂_ι hU, Scheme.Hom.comp_apply, huy]; rfl
  · rintro ⟨z, hz₁, hz₂⟩
    let z' : (p₁ ⁻¹ᵁ U.val).toScheme := ⟨z, by
      rw [Scheme.Hom.mem_preimage, hz₁]; exact U.property.1.range_fromSpec.subset ⟨p, rfl⟩⟩
    have hpt (k : (p₁ ⁻¹ᵁ U.val).toScheme ⟶ U.val.toScheme) (q' : R ⟶ X)
        (hk : k ≫ U.val.ι = (p₁ ⁻¹ᵁ U.val).ι ≫ q') {w : Spec Γ(X, U.val)}
        (hw : q' ((p₁ ⁻¹ᵁ U.val).ι z') = U.property.1.fromSpec w) :
        U.property.1.isoSpec.hom (k z') = w := by
      have hk' : k z' = U.property.1.isoSpec.inv w := Subtype.ext (by
        change U.val.ι (k z') = U.property.1.fromSpec w
        rw [← Scheme.Hom.comp_apply, hk]; exact hw)
      rw [hk']; simp [← Scheme.Hom.comp_apply]
    have hp := hpt (relRestrict₁ hU) p₁ (relRestrict₁_ι hU) hz₁
    have hq := hpt (relRestrict₂ hU) p₂ (relRestrict₂_ι hU) hz₂
    refine e.hom.homeomorph.injective ?_
    calc e.hom (relAffineπ U p)
        _ = (U.property.1.isoSpec.hom ≫ relAffineπ U ≫ e.hom) (relRestrict₁ hU z') := by simp [hp]
        _ = ((relRestrict₁ hU) ≫ (relRestrict₁ hU).affineCoequalizerπ (relRestrict₂ hU)) z' := by
            rw [he]; rfl
        _ = ((relRestrict₂ hU) ≫ (relRestrict₁ hU).affineCoequalizerπ (relRestrict₂ hU)) z' := by
            rw [Scheme.Hom.affineCoequalizer_condition]
        _ = e.hom (relAffineπ U q) := by rw [← he]; simp [hq]

theorem relAffineπ_mem_basicOpen_iff (U : RelStableAffineOpens p₁ p₂)
    (r : relInvariants p₁ p₂ U) (p : Spec Γ(X, U.val)) :
    relAffineπ U p ∈ PrimeSpectrum.basicOpen r ↔
      U.property.1.fromSpec p ∈ X.basicOpen r.val := by
  have := ‹IsEquivalenceRelation p₁ p₂›
  have := ‹IsFinite p₁›
  have := ‹Flat p₁›
  have := ‹LocallyOfFinitePresentation p₁›
  rw [← Scheme.Hom.mem_preimage, U.property.1.fromSpec_preimage_basicOpen]
  rfl

theorem exists_relInvariant_basicOpen_le (U : RelStableAffineOpens p₁ p₂) {W : X.Opens}
    (hW : IsRelStable p₁ p₂ W) {x : X} (hxU : x ∈ U.val) (hxW : x ∈ W) :
    ∃ r : relInvariants p₁ p₂ U, x ∈ X.basicOpen r.val ∧ X.basicOpen r.val ≤ W := by
  have := isFinite_relAffineπ U
  have hfrom {z : X} (hz : z ∈ U.val) :
      U.property.1.fromSpec (U.property.1.isoSpec.hom ⟨z, hz⟩) = z := by
    change (U.property.1.isoSpec.hom ≫ U.property.1.fromSpec) ⟨z, hz⟩ = z
    rw [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc]; rfl
  let y := U.property.1.isoSpec.hom ⟨x, hxU⟩
  let Z : Set (Spec Γ(X, U.val)) := U.property.1.fromSpec ⁻¹' (W : Set X)ᶜ
  have hImg_closed : IsClosed (relAffineπ U '' Z) :=
    (relAffineπ U).isClosedMap Z (W.isOpen.isClosed_compl.preimage U.property.1.fromSpec.continuous)
  have hy_not : relAffineπ U y ∉ relAffineπ U '' Z := by
    rintro ⟨q, hqZ, hqy⟩
    obtain ⟨z, hz₁, hz₂⟩ := (relAffineπ_eq_iff_exists U q y).mp hqy
    have hp₁ : p₁ z ∈ W ↔ p₂ z ∈ W := isRelStable_iff_mem.mp hW z
    rw [hz₁, hz₂, hfrom hxU] at hp₁
    exact hqZ (hp₁.mpr hxW)
  obtain ⟨_, ⟨r, rfl⟩, hr_mem, hr_sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hy_not
      hImg_closed.isOpen_compl
  refine ⟨r, by simpa only [y, hfrom hxU] using (relAffineπ_mem_basicOpen_iff U r y).mp hr_mem,
    fun x' hx' ↦ ?_⟩
  let q := U.property.1.isoSpec.hom ⟨x', X.basicOpen_le r.val hx'⟩
  by_contra hW'
  exact hr_sub ((relAffineπ_mem_basicOpen_iff U r q).mpr (by simpa only [q, hfrom] using hx'))
    ⟨q, show U.property.1.fromSpec q ∉ (W : Set X) by rw [hfrom]; exact hW', rfl⟩

theorem isLocalization_relInvariants_basicOpen {U V : RelStableAffineOpens p₁ p₂} (h : V ≤ U)
    (r : relInvariants p₁ p₂ U) (hV : V.val = X.basicOpen r.val) :
    letI := (relInvariantsRes h).toAlgebra
    IsLocalization.Away r (relInvariants p₁ p₂ V) := by
  have := ‹IsEquivalenceRelation p₁ p₂›; have := ‹Flat p₁›; have := ‹LocallyOfFinitePresentation p₁›
  let C := relInvariants p₁ p₂ U; let A := Γ(X, U.val); let B := Γ(R, p₁ ⁻¹ᵁ U.val)
  let C' := Localization.Away r; let A' := Γ(X, V.val); let B' := Γ(R, p₁ ⁻¹ᵁ V.val)
  let hi : V.val ⟶ U.val := @homOfLE X.Opens _ V.val U.val h
  let hle : p₁ ⁻¹ᵁ V.val ≤ p₁ ⁻¹ᵁ U.val := (Opens.map p₁.base).map hi |>.le
  let := (p₁.appLE U.val (p₁ ⁻¹ᵁ U.val) le_rfl).hom.toAlgebra
  let := (X.presheaf.map hi.op).hom.toAlgebra
  let := ((X.presheaf.map hi.op).hom.comp C.subtype).toAlgebra
  have : IsScalarTower C A A' := .of_algebraMap_eq fun _ ↦ rfl
  have hlocA' : IsLocalization.Away r.val A' :=
    U.property.1.isLocalization_of_eq_basicOpen r.val hi hV
  have huA' : IsUnit (algebraMap C A' r) :=
    IsLocalization.map_units A' (⟨r.val, 1, pow_one _⟩ : Submonoid.powers r.val)
  let φ : C' →+* A' := IsLocalization.Away.lift r huA'
  let := φ.toAlgebra
  have : IsScalarTower C C' A' := .of_algebraMap_eq fun c ↦
    (IsLocalization.Away.lift_eq r huA' c).symm
  have : IsLocalization (Algebra.algebraMapSubmonoid A (Submonoid.powers r)) A' := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    exact hlocA'
  have : Algebra.IsPushout C C' A A' :=
    (Algebra.isPushout_of_isLocalization (Submonoid.powers r) C' A A').symm
  let := (R.presheaf.map (homOfLE hle).op).hom.toAlgebra
  let := (p₁.appLE V.val (p₁ ⁻¹ᵁ V.val) le_rfl).hom.toAlgebra
  let := ((p₁.appLE V.val (p₁ ⁻¹ᵁ V.val) le_rfl).hom.comp (X.presheaf.map hi.op).hom).toAlgebra
  have : IsScalarTower A A' B' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A B B' := .of_algebraMap_eq fun a ↦
    congrArg (·.hom a) (appLE_res h p₁ le_rfl le_rfl)
  have hlocB' : IsLocalization.Away (algebraMap A B r.val) B' :=
    (U.property.1.preimage p₁).isLocalization_of_eq_basicOpen _ (homOfLE hle)
      (by rw [hV, p₁.preimage_basicOpen, ← Scheme.Hom.appLE_eq_app]; rfl)
  have : IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers r.val)) B' := by
    simpa [Algebra.algebraMapSubmonoid, Submonoid.map_powers] using hlocB'
  have : Algebra.IsPushout A A' B B' :=
    (Algebra.isPushout_of_isLocalization (Submonoid.powers r.val) A' B B').symm
  have : Module.Flat C C' := IsLocalization.flat C' (Submonoid.powers r)
  let t : A →+* B := (p₂.appLE U.val (p₁ ⁻¹ᵁ U.val) U.property.2.le).hom
  let t' : A' →+* B' := (p₂.appLE V.val (p₁ ⁻¹ᵁ V.val) V.property.2.le).hom
  have ht₁ : t'.comp (algebraMap A A') = (algebraMap B B').comp t :=
    RingHom.ext fun a ↦ congrArg (·.hom a) (appLE_res h p₂ U.property.2.le V.property.2.le)
  have ht₂ : t'.comp (algebraMap C' A') = (algebraMap A' B').comp (algebraMap C' A') := by
    refine IsLocalization.ringHom_ext (Submonoid.powers r) (RingHom.ext fun c ↦ ?_)
    have hc : t (algebraMap C A c) = algebraMap A B (algebraMap C A c) := c.property.symm
    change t' (algebraMap C' A' (algebraMap C C' c)) =
      algebraMap A' B' (algebraMap C' A' (algebraMap C C' c))
    rw [← IsScalarTower.algebraMap_apply C C' A', IsScalarTower.algebraMap_apply C A A',
      ← RingHom.comp_apply t' (algebraMap A A'), ht₁, RingHom.comp_apply, hc,
      ← IsScalarTower.algebraMap_apply A B B', IsScalarTower.algebraMap_apply A A' B']
  have hrange : relInvariants p₁ p₂ V = (algebraMap C' A').range :=
    RingHom.eqLocus_eq_range_of_isPushout C.range_subtype.symm ht₁ ht₂
  have hinj : Function.Injective (algebraMap C' A') := by
    intro x y hxy
    obtain ⟨⟨ax, sx⟩, hx⟩ := IsLocalization.surj (Submonoid.powers r) x
    obtain ⟨⟨ay, sy⟩, hy⟩ := IsLocalization.surj (Submonoid.powers r) y
    have hx0 : x * algebraMap C C' sx.1 = algebraMap C C' ax := hx
    have hy0 : y * algebraMap C C' sy.1 = algebraMap C C' ay := hy
    have hx' := congrArg (algebraMap C' A') hx0; have hy' := congrArg (algebraMap C' A') hy0
    simp_rw [map_mul, ← IsScalarTower.algebraMap_apply C C' A',
      IsScalarTower.algebraMap_apply C A A'] at hx' hy'
    have hmul : algebraMap A A' (algebraMap C A (ax * sy.1)) =
        algebraMap A A' (algebraMap C A (ay * sx.1)) := by
      rw [map_mul, map_mul, map_mul, map_mul, ← hx', ← hy', hxy]; ring
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers r.val) A').mp hmul
    have hmC' := congrArg (algebraMap C C') (Subtype.ext hm : r ^ m * (ax * sy.1) = r ^ m * (ay * sx.1))
    have h1 : x * algebraMap C C' (r ^ m * sx.1 * sy.1) =
        y * algebraMap C C' (r ^ m * sx.1 * sy.1) := by
      simp only [map_mul] at hmC' ⊢
      calc _ = algebraMap C C' (r ^ m) * (x * algebraMap C C' sx.1 * algebraMap C C' sy.1) := by ring
        _ = algebraMap C C' (r ^ m) * (algebraMap C C' ax * algebraMap C C' sy.1) := by rw [hx0]
        _ = algebraMap C C' (r ^ m) * (algebraMap C C' ay * algebraMap C C' sx.1) := hmC'
        _ = _ := by rw [← hy0]; ring
    exact (IsLocalization.map_units C' (⟨r ^ m, m, rfl⟩ * sx * sy)).mul_right_cancel h1
  let := (relInvariantsRes h).toAlgebra
  let e : C' ≃ₐ[C] relInvariants p₁ p₂ V :=
    { (RingEquiv.ofBijective (algebraMap C' A').rangeRestrict
        ⟨fun _ _ hxy ↦ hinj (congrArg Subtype.val hxy),
         (algebraMap C' A').rangeRestrict_surjective⟩).trans (RingEquiv.subringCongr hrange.symm) with
      commutes' c := Subtype.ext (by
        change algebraMap C' A' (algebraMap C C' c) = (X.presheaf.map hi.op).hom c.val
        rw [← IsScalarTower.algebraMap_apply C C' A']; rfl) }
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers r) e

end FLF

end Lib.HilbertModularForms.Geometry.Engine
