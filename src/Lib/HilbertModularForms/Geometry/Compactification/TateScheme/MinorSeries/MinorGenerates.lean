module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.TypeStar

/-!
# Extracting a basis and a generating top minor over a local ring

Over a commutative local ring `R`, if `E` is a free `R`-module of finite rank `g` and `v : ι → E`
spans `E`, then reducing modulo the maximal ideal yields a spanning family in the `g`-dimensional
residue vector space `κ^g`, from which a `g`-element basis subfamily `v ∘ s` can be selected. Its
change-of-basis matrix has nonzero determinant in `κ`, hence unit determinant in `R`, so `v ∘ s`
is a basis of `E` and its top exterior product generates `⋀[R]^g E`.

## Main results

- `exists_isUnit_det_subfamily_of_span_eq_top`: given a basis `b : Module.Basis (Fin g) R E` and a
  spanning family `v : ι → E`, produces an injective `s : Fin g → ι` with
  `IsUnit (b.toMatrix (v ∘ s)).det`.
- `exists_basis_subfamily_of_basis` and `exists_basis_subfamily_of_span_eq_top`: produces an
  injective `s : Fin g → ι` such that `v ∘ s` is a basis of `E` (both for an explicit basis and
  for `[Module.Free R E] [Module.Finite R E]` with `Module.finrank R E = g`).
- `span_singleton_ιMulti_of_basis`: for any basis `b : Module.Basis (Fin g) R E`,
  `exteriorPower.ιMulti R g b` generates `⋀[R]^g E`.
- `exists_minor_generates` and `exists_minor_generates_of_basis`: produces an injective
  `s : Fin g → ι` such that `Submodule.span R {exteriorPower.ιMulti R g (v ∘ s)} = ⊤` (and
  `IsUnit (b.toMatrix (v ∘ s)).det`).
-/

@[expose] public section

noncomputable section

open ExteriorAlgebra

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

/-- Over a local ring `R`, given a basis `b : Module.Basis (Fin g) R E` and a spanning family
`v : ι → E`, there exists an injective selection `s : Fin g → ι` such that the change-of-basis
minor `(b.toMatrix (v ∘ s)).det` is a unit in `R`. -/
theorem exists_isUnit_det_subfamily_of_span_eq_top
    {R E ι : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup E] [Module R E]
    {g : ℕ} (b : Module.Basis (Fin g) R E) (v : ι → E)
    (hv : Submodule.span R (Set.range v) = ⊤) :
    ∃ s : Fin g → ι, Function.Injective s ∧ IsUnit (b.toMatrix (v ∘ s)).det := by
  let κ := IsLocalRing.ResidueField R
  let ρ : R →+* κ := IsLocalRing.residue R
  let vBar : ι → (Fin g → κ) := fun i j ↦ ρ (b.repr (v i) j)
  -- The reductions `vBar i` span the residue vector space `Fin g → κ`.
  have hspan_bar : Submodule.span κ (Set.range vBar) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    choose w' hw' using fun j : Fin g ↦ IsLocalRing.residue_surjective (w j)
    let e : E := ∑ j : Fin g, w' j • b j
    have he : e ∈ Submodule.span R (Set.range v) := hv.symm ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp he
    have hw_eq : w = ∑ i ∈ c.support, ρ (c i) • vBar i := by
      ext j
      rw [Finset.sum_apply]
      have hcoord : b.repr (∑ i ∈ c.support, c i • v i) j = w' j := by
        have hc' : ∑ i ∈ c.support, c i • v i = e := hc
        rw [hc']
        simp [e, map_sum, map_smul, b.repr_self, Finsupp.single_apply]
      calc
        w j = ρ (w' j) := (hw' j).symm
        _ = ρ (b.repr (∑ i ∈ c.support, c i • v i) j) := by rw [hcoord]
        _ = ρ (∑ i ∈ c.support, c i * b.repr (v i) j) := by
          simp [map_sum, map_smul, smul_eq_mul]
        _ = ∑ i ∈ c.support, ρ (c i) * ρ (b.repr (v i) j) := by
          simp only [map_sum, map_mul]
        _ = ∑ i ∈ c.support, (ρ (c i) • vBar i) j := rfl
    rw [hw_eq]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- Pick a `κ`-basis of `Fin g → κ` contained in `Set.range vBar`, and reindex by `Fin g`.
  let B0 := Module.Basis.ofSpan (K := κ) (V := Fin g → κ) (s := Set.range vBar) hspan_bar.ge
  have hB' : ∃ B' : Module.Basis (Fin g) κ (Fin g → κ), ∀ k, B' k ∈ Set.range vBar := by
    obtain ⟨ιB, B, hB⟩ : ∃ (ιB : Type _) (B : Module.Basis ιB κ (Fin g → κ)),
        Set.range B ⊆ Set.range vBar := ⟨_, B0, Module.Basis.ofSpan_subset hspan_bar.ge⟩
    have : Finite ιB := Module.Finite.finite_basis B
    let : Fintype ιB := Fintype.ofFinite ιB
    have hcard : Fintype.card ιB = g := by
      rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]
    let eI := Fintype.equivFinOfCardEq hcard
    exact ⟨B.reindex eI, fun k ↦ hB ⟨eI.symm k, (Module.Basis.reindex_apply B eI k).symm⟩⟩
  obtain ⟨B', hB'⟩ := hB'
  choose s hs using hB'
  refine ⟨s, fun k₁ k₂ hk ↦ B'.linearIndependent.injective (by rw [← hs k₁, ← hs k₂, hk]), ?_⟩
  -- The determinant maps under `ρ` to the nonzero determinant of `B'` in `κ`.
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
  change ρ (b.toMatrix (v ∘ s)).det ≠ 0
  rw [RingHom.map_det]
  have hmat : (b.toMatrix (v ∘ s)).map ρ = (Pi.basisFun κ (Fin g)).toMatrix B' := by
    ext j k
    simp only [Matrix.map_apply, Module.Basis.toMatrix_apply, Function.comp_apply,
      Pi.basisFun_repr]
    exact congrFun (hs k) j
  change ((b.toMatrix (v ∘ s)).map ρ).det ≠ 0
  rw [hmat]
  exact ((Pi.basisFun κ (Fin g)).isUnit_det B').ne_zero

/-- Over a local ring `R`, given a basis `b : Module.Basis (Fin g) R E` and a spanning family
`v : ι → E`, there exists an injective `s : Fin g → ι` such that `v ∘ s` is a basis of `E`. -/
theorem exists_basis_subfamily_of_basis
    {R E ι : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup E] [Module R E]
    {g : ℕ} (b : Module.Basis (Fin g) R E) (v : ι → E)
    (hv : Submodule.span R (Set.range v) = ⊤) :
    ∃ s : Fin g → ι, Function.Injective s ∧
      LinearIndependent R (v ∘ s) ∧ Submodule.span R (Set.range (v ∘ s)) = ⊤ := by
  obtain ⟨s, hs_inj, hdet⟩ := exists_isUnit_det_subfamily_of_span_eq_top b v hv
  exact ⟨s, hs_inj, (b.is_basis_iff_det).mpr hdet⟩

/-- Over a local ring `R`, if `E` is a finite free `R`-module of rank `g` and `v : ι → E` spans
`E`, then there exists an injective `s : Fin g → ι` such that `v ∘ s` is a basis of `E`. -/
theorem exists_basis_subfamily_of_span_eq_top
    {R E ι : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup E] [Module R E]
    [Module.Free R E] [Module.Finite R E] {g : ℕ} (hg : Module.finrank R E = g)
    (v : ι → E) (hv : Submodule.span R (Set.range v) = ⊤) :
    ∃ s : Fin g → ι, Function.Injective s ∧
      LinearIndependent R (v ∘ s) ∧ Submodule.span R (Set.range (v ∘ s)) = ⊤ :=
  exists_basis_subfamily_of_basis (Module.finBasisOfFinrankEq R E hg) v hv

/-- Any `Fin g`-indexed basis of `E` has unit determinant with respect to any other basis `b`. -/
theorem isUnit_det_toMatrix_of_isBasis
    {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    {g : ℕ} (b : Module.Basis (Fin g) R E) {w : Fin g → E}
    (hli : LinearIndependent R w) (hspan : Submodule.span R (Set.range w) = ⊤) :
    IsUnit (b.toMatrix w).det :=
  (b.is_basis_iff_det).mp ⟨hli, hspan⟩

/-- For any basis `b : Module.Basis (Fin g) R E`, the top wedge product `exteriorPower.ιMulti R g b`
generates the top exterior power `⋀[R]^g E`. -/
theorem span_singleton_ιMulti_of_basis
    {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    {g : ℕ} (b : Module.Basis (Fin g) R E) :
    Submodule.span R {exteriorPower.ιMulti R g b} = ⊤ := by
  let u : Set.powersetCard (Fin g) g := ⟨Finset.univ, Finset.card_fin g⟩
  have hu_uniq : ∀ t : Set.powersetCard (Fin g) g, t = u := fun t ↦
    Subtype.ext (Finset.eq_univ_of_card t.val (by simp))
  have hu_emb : Set.powersetCard.ofFinEmbEquiv.symm u = RelEmbedding.refl (· ≤ ·) := by
    rw [Equiv.symm_apply_eq]
    ext i
    simp [u, Set.powersetCard.ofFinEmbEquiv_apply]
  have hrange : Set.range (b.exteriorPower g) = {exteriorPower.ιMulti R g b} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, rfl⟩
      rw [hu_uniq t, exteriorPower.basis_apply, exteriorPower.ιMulti_family, hu_emb]
      rfl
    · rintro rfl
      refine ⟨u, ?_⟩
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, hu_emb]
      rfl
  rw [← hrange]
  exact (b.exteriorPower g).span_eq

/-- If `w : Fin g → E` is a basis of `E`, then `exteriorPower.ιMulti R g w` generates `⋀[R]^g E`. -/
theorem span_singleton_ιMulti_of_isBasis
    {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    {g : ℕ} {w : Fin g → E}
    (hli : LinearIndependent R w) (hspan : Submodule.span R (Set.range w) = ⊤) :
    Submodule.span R {exteriorPower.ιMulti R g w} = ⊤ := by
  let b' : Module.Basis (Fin g) R E := Module.Basis.mk hli hspan.ge
  have hb' : (b' : Fin g → E) = w := Module.Basis.coe_mk hli hspan.ge
  simpa only [hb'] using span_singleton_ιMulti_of_basis b'

/-- **Minor-generates criterion (explicit basis form).** Over a local ring `R`, given a basis
`b : Module.Basis (Fin g) R E` and a spanning family `v : ι → E`, there exists an injective
`s : Fin g → ι` such that `(b.toMatrix (v ∘ s)).det` is a unit and
`exteriorPower.ιMulti R g (v ∘ s)` generates `⋀[R]^g E`. -/
theorem exists_minor_generates_of_basis
    {R E ι : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup E] [Module R E]
    {g : ℕ} (b : Module.Basis (Fin g) R E) (v : ι → E)
    (hv : Submodule.span R (Set.range v) = ⊤) :
    ∃ s : Fin g → ι, Function.Injective s ∧
      IsUnit (b.toMatrix (v ∘ s)).det ∧
      Submodule.span R {exteriorPower.ιMulti R g (v ∘ s)} = ⊤ := by
  obtain ⟨s, hs_inj, hdet⟩ := exists_isUnit_det_subfamily_of_span_eq_top b v hv
  obtain ⟨hli, hspan⟩ := (b.is_basis_iff_det).mpr hdet
  exact ⟨s, hs_inj, hdet, span_singleton_ιMulti_of_isBasis hli hspan⟩

/-- **Minor-generates criterion (rank-`g` free module form).** Over a local ring `R`, if `E` is a
finite free `R`-module of rank `g` and `v : ι → E` spans `E`, then there exists an injective
`s : Fin g → ι` such that `Submodule.span R {exteriorPower.ιMulti R g (v ∘ s)} = ⊤` in
`⋀[R]^g E`. -/
theorem exists_minor_generates
    {R E ι : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup E] [Module R E]
    [Module.Free R E] [Module.Finite R E] {g : ℕ} (hg : Module.finrank R E = g)
    (v : ι → E) (hv : Submodule.span R (Set.range v) = ⊤) :
    ∃ s : Fin g → ι, Function.Injective s ∧
      Submodule.span R {exteriorPower.ιMulti R g (v ∘ s)} = ⊤ := by
  obtain ⟨s, hs_inj, _, hgen⟩ :=
    exists_minor_generates_of_basis (Module.finBasisOfFinrankEq R E hg) v hv
  exact ⟨s, hs_inj, hgen⟩

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
