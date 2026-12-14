module

public import Lib.ClassField.Places.ProfiniteGalois
import Mathlib.Topology.Connected.Separation

/-!
# Fixing subgroup of a subextension `L / F` inside `Gal(New.Ω/F)`

For a tower `F ⊆ L ⊆ New.Ω` of fields:
* `galoisFixingSubgroup F L`: the subgroup of `Gal(New.Ω/F)` fixing `L` pointwise, defined via
  Mathlib's `IntermediateField.fixingSubgroup`.
* `galoisFixingEquiv F L`: the canonical isomorphism `Gal(New.Ω/L) ≃* galoisFixingSubgroup F L`.
* `galoisFixingSubgroup_isOpen`: when `L / F` is finite in characteristic `0`, this subgroup is
  open.
* `galoisFixingSubgroup_normal`: when `L / F` is Galois, this subgroup is normal.
* `isProGalois_galoisFixingSubgroup`: `galoisFixingSubgroup F L` carries a `New.IsProGalois`
  structure for `New.Ω / L` whenever it is open.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertGalois.Glue

/-- The subgroup of `Gal(New.Ω/F)` fixing `L` pointwise, for a tower `F ⊆ L ⊆ New.Ω`. -/
def galoisFixingSubgroup (F L : Type) [Field F] [Field L] [Algebra F L]
    [Algebra F New.Ω] [Algebra L New.Ω] [IsScalarTower F L New.Ω] :
    Subgroup Gal(New.Ω/F) :=
  (IsScalarTower.toAlgHom F L New.Ω).fieldRange.fixingSubgroup

@[simp]
theorem mem_galoisFixingSubgroup_iff {F L : Type} [Field F] [Field L] [Algebra F L]
    [Algebra F New.Ω] [Algebra L New.Ω] [IsScalarTower F L New.Ω] (g : Gal(New.Ω/F)) :
    g ∈ galoisFixingSubgroup F L ↔ ∀ x : L, g (algebraMap L New.Ω x) = algebraMap L New.Ω x := by
  simp only [galoisFixingSubgroup, IntermediateField.mem_fixingSubgroup_iff,
    AlgHom.mem_fieldRange, IsScalarTower.coe_toAlgHom', forall_exists_index,
    forall_apply_eq_imp_iff]

/-- Canonical isomorphism `Gal(New.Ω/L) ≃* galoisFixingSubgroup F L`. -/
def galoisFixingEquiv (F L : Type) [Field F] [Field L] [Algebra F L]
    [Algebra F New.Ω] [Algebra L New.Ω] [IsScalarTower F L New.Ω] :
    Gal(New.Ω/L) ≃* galoisFixingSubgroup F L where
  toFun g := ⟨g.restrictScalars F, (mem_galoisFixingSubgroup_iff _).mpr g.commutes⟩
  invFun g :=
    { toRingEquiv := g.1.toRingEquiv
      commutes' := (mem_galoisFixingSubgroup_iff _).mp g.2 }
  left_inv g := by ext x; rfl
  right_inv g := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

@[simp]
theorem coe_galoisFixingEquiv_apply {F L : Type} [Field F] [Field L] [Algebra F L]
    [Algebra F New.Ω] [Algebra L New.Ω] [IsScalarTower F L New.Ω]
    (g : Gal(New.Ω/L)) (x : New.Ω) :
    ((galoisFixingEquiv F L g : galoisFixingSubgroup F L) : Gal(New.Ω/F)) x = g x :=
  rfl

/-- For a finite extension `L / F` of characteristic-zero fields inside `New.Ω`,
`galoisFixingSubgroup F L` is open in `Gal(New.Ω/F)`. -/
theorem galoisFixingSubgroup_isOpen {F L : Type} [Field F] [CharZero F] [Field L] [CharZero L]
    [Algebra F L] [Module.Finite F L] [Algebra F New.Ω] [Algebra L New.Ω]
    [IsScalarTower F L New.Ω] :
    IsOpen (galoisFixingSubgroup F L : Set Gal(New.Ω/F)) := by
  let φ : Gal(New.Ω/L) →* Gal(New.Ω/F) :=
    (galoisFixingSubgroup F L).subtype.comp (galoisFixingEquiv F L).toMonoidHom
  have hrange : φ.range = galoisFixingSubgroup F L := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr (galoisFixingEquiv F L).surjective,
      ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  exact hrange ▸ (New.isOpenEmbedding_galois_restrict φ fun _ _ ↦ rfl).isOpen_range

/-- For Galois `L / F` inside `New.Ω`, `galoisFixingSubgroup F L` is normal in `Gal(New.Ω/F)`. -/
theorem galoisFixingSubgroup_normal {F L : Type} [Field F] [Field L]
    [Algebra F L] [Algebra F New.Ω] [Algebra L New.Ω] [IsScalarTower F L New.Ω]
    [IsGalois F L] :
    (galoisFixingSubgroup F L).Normal := by
  refine ⟨fun n hn g ↦ (mem_galoisFixingSubgroup_iff _).mpr fun x ↦ ?_⟩
  have hg : g⁻¹ (algebraMap L New.Ω x) = algebraMap L New.Ω ((g⁻¹.restrictNormal L) x) :=
    (AlgEquiv.restrictNormal_commutes g⁻¹ L x).symm
  have hn' := (mem_galoisFixingSubgroup_iff n).mp hn ((g⁻¹.restrictNormal L) x)
  change g (n (g⁻¹ (algebraMap L New.Ω x))) = algebraMap L New.Ω x
  rw [hg, hn', ← hg]
  exact g.apply_symm_apply _

/-- `galoisFixingSubgroup F L` is a profinite Galois group for `New.Ω / L` whenever it is open. -/
theorem isProGalois_galoisFixingSubgroup (F L : Type) [Field F] [CharZero F] [Field L] [CharZero L]
    [Algebra F L] [Algebra F New.Ω] [Algebra L New.Ω] [IsScalarTower F L New.Ω]
    (hopen : IsOpen (galoisFixingSubgroup F L : Set Gal(New.Ω/F))) :
    New.IsProGalois (galoisFixingSubgroup F L) L New.Ω where
  toIsGaloisGroup := IsGaloisGroup.of_mulEquiv (galoisFixingEquiv F L).symm fun _ _ ↦ rfl
  toCompactSpace :=
    isCompact_iff_compactSpace.mp ((galoisFixingSubgroup F L).isClosed_of_isOpen hopen).isCompact
  isOpen_stabilizer x :=
    (New.IsProGalois.isOpen_stabilizer (Γ := Gal(New.Ω/F)) x).preimage continuous_subtypeVal

end Lib.HilbertGalois.Glue
