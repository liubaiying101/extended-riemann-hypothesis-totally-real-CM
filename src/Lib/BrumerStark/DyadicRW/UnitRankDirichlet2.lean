module

public import Lib.Adelic.Adeles.Basic
public import Lib.BrumerStark.RitterWeiss.LocalGlobalCompat
public import TauCeti.NumberTheory.ClassFieldTheory.Global.OrdinaryUnits
public import TauCeti.NumberTheory.NumberField.Units.Log.Embedding
import Lib.BrumerStark.DyadicRW.UnitRankLog
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import TauCeti.Algebra.Module.ZLattice.BaseChange

/-!
# The equivariant Dirichlet unit theorem over `ℝ[G]`, and the `S`-unit valuation sequence

For an abelian extension `H/F` of number fields with group `G`, the units `U_{H,∅}` (as
`sUnitsRep H ∅`) and the sum-zero lattice `ℤ[S_∞(H)]⁰` on the infinite places of `H` become
isomorphic after `ℝ[G] ⊗_{ℤ[G]} -` (`nonempty_baseChange_unitsEmpty_equiv_infAug`): both are
equivariant lattices in the real representation `logSpaceRep F H` (Dirichlet's unit theorem read
equivariantly, as in `TauCeti.ClassFieldTheory.herbrandQuotient_units_eq_div_card`), the units up
to the finite kernel (roots of unity) of the logarithmic embedding.

It also gives the valuation sequence `0 → U_{H,∅} → U_{H,S} → ℤ[S_H]` with cokernel killed by an
integer (`unitsEmptyToSUnits`, `sUnitsVal`, copied from
`TauCeti.NumberTheory.ClassFieldTheory.Global.SUnitsCohomology`, where it is private), and, for `T`
disjoint from `S`, that `U_{H,S} / U_{H,S,T}` is killed by an integer (`smoothToSUnits_coker`).
-/

@[expose] public section

noncomputable section

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  TauCeti.NumberField.Units IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative Pointwise

namespace Lib.BrumerStark.DyadicRW

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsAbelianGalois F H]

/-! ### The sum-zero lattice on the infinite places in `logSpace H` -/

/-- The integral sum-zero permutation lattice on the infinite places of `H`. -/
abbrev infAugSubrep : Subrepresentation (Representation.ofMulAction ℤ (GalG F H) (InfinitePlace H)) :=
  augmentationSubrepresentation ℤ (GalG F H) (InfinitePlace H)

omit [NumberField F] [IsAbelianGalois F H] in
variable {F H} in
/-- The coefficients of a vector of the sum-zero lattice sum to zero. -/
theorem sum_coeff_infAug (v : (infAugSubrep F H).toSubmodule) :
    ∑ w, (v : MonoidAlgebra ℤ (InfinitePlace H)).coeff w = 0 := by
  simpa [Finsupp.sum_fintype] using
    (mem_augmentationSubrepresentation_iff (G := GalG F H)).1 v.property

open Classical in
/-- A sum-zero vector of `ℤ[S_∞(H)]` is determined by its coordinates away from `w₀`. -/
def infAugCoordEquiv :
    (infAugSubrep F H).toSubmodule ≃ₗ[ℤ] ({w : InfinitePlace H // w ≠ w₀} → ℤ) :=
  LinearEquiv.ofBijective
    (LinearMap.funLeft ℤ ℤ Subtype.val ∘ₗ Finsupp.lcoeFun ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap ∘ₗ
      (infAugSubrep F H).toSubmodule.subtype) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ ?_, fun y ↦ ?_⟩
    · have hv' (w : InfinitePlace H) (hw : w ≠ w₀) :
          (v : MonoidAlgebra ℤ (InfinitePlace H)).coeff w = 0 := by
        simpa using congrFun hv ⟨w, hw⟩
      have h₀ := sum_coeff_infAug v
      rw [Fintype.sum_eq_single w₀ hv'] at h₀
      refine Subtype.ext (MonoidAlgebra.coeff_injective (Finsupp.ext fun w ↦ ?_))
      by_cases hw : w = w₀
      · simpa [hw] using h₀
      · simpa using hv' w hw
    · let f : InfinitePlace H → ℤ := fun w ↦ if h : w = w₀ then -∑ i, y i else y ⟨w, h⟩
      have hf : ∑ w, f w = 0 := by
        rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀,
          Fintype.sum_congr _ _ fun w : {w // w ≠ w₀} ↦ (by simp [f, w.property] : f w = y w)]
        simp [f]
      refine ⟨⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f), ?_⟩, funext fun w ↦ ?_⟩
      · simpa [Finsupp.sum_fintype] using hf
      · simp [f, w.property]

omit [NumberField F] [IsAbelianGalois F H] in
variable {F H} in
theorem infAugCoordEquiv_apply (v : (infAugSubrep F H).toSubmodule)
    (w : {w : InfinitePlace H // w ≠ w₀}) :
    infAugCoordEquiv F H v w = (v : MonoidAlgebra ℤ (InfinitePlace H)).coeff w.val := by
  simp only [infAugCoordEquiv]
  rfl

open Classical in
/-- The sum-zero lattice of `ℤ[S_∞(H)]` in `logSpace H`, by its coordinates away from `w₀`. -/
def infAugToLogSpace : (infAugSubrep F H).toSubmodule →ₗ[ℤ] logSpace H :=
  Fintype.linearCombination ℤ (Pi.basisFun ℝ {w : InfinitePlace H // w ≠ w₀}) ∘ₗ
    (infAugCoordEquiv F H).toLinearMap

omit [NumberField F] [IsAbelianGalois F H] in
variable {F H} in
theorem infAugToLogSpace_apply (v : (infAugSubrep F H).toSubmodule)
    (w : {w : InfinitePlace H // w ≠ w₀}) :
    infAugToLogSpace F H v w = (v : MonoidAlgebra ℤ (InfinitePlace H)).coeff w.val := by
  classical
  simp only [infAugToLogSpace, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Fintype.linearCombination_apply, Finset.sum_apply]
  simpa [Pi.single_apply] using infAugCoordEquiv_apply v w

omit [NumberField F] [IsAbelianGalois F H] in
/-- The sum-zero lattice of `ℤ[S_∞(H)]` spans `logSpace H` over `ℝ` as a lattice. -/
theorem isBaseChange_infAugToLogSpace : IsBaseChange ℝ (infAugToLogSpace F H) := by
  classical
  exact (IsBaseChange.of_fintype_basis ℤ (Pi.basisFun ℝ _)).comp_equiv (infAugCoordEquiv F H)

omit [NumberField F] [IsAbelianGalois F H] in
variable {F H} in
/-- The embedding of the sum-zero lattice in `logSpace H` is Galois-equivariant. -/
theorem infAugToLogSpace_rho (σ : GalG F H) (v : (infAugSubrep F H).toSubmodule) :
    infAugToLogSpace F H ((infAugSubrep F H).toRepresentation σ v) =
      logSpaceRep F H σ (infAugToLogSpace F H v) := by
  have hext : logSpaceExtend H (infAugToLogSpace F H v) =
      fun t ↦ ((v : MonoidAlgebra ℤ (InfinitePlace H)).coeff t : ℝ) := by
    have hv : infAugToLogSpace F H v = fun w : {w : InfinitePlace H // w ≠ w₀} ↦
        ((v : MonoidAlgebra ℤ (InfinitePlace H)).coeff w.val : ℝ) :=
      funext (infAugToLogSpace_apply v)
    rw [hv]
    exact logSpaceExtend_eq_self
      (f := fun t ↦ ((v : MonoidAlgebra ℤ (InfinitePlace H)).coeff t : ℝ))
      (by exact_mod_cast sum_coeff_infAug v)
  funext w
  rw [logSpaceRep_apply, hext, infAugToLogSpace_apply]
  simp [Subrepresentation.toRepresentation_apply]

/-! ### The units in `logSpace H` -/

/-- The logarithmic embedding of `U_{H,∅}` onto the unit lattice. -/
def unitsEmptyToLattice :
    (sUnitsRep (K := F) H (∅ : Set (HeightOneSpectrum (𝓞 F)))).V →ₗ[ℤ]
      (unitLatticeSubrep F H).toSubmodule :=
  ((logEmbedding H).toIntLinearMap.codRestrict (unitLatticeSubrep F H).toSubmodule
      (fun x ↦ by rw [toSubmodule_unitLatticeSubrep]; exact ⟨x, trivial, rfl⟩)) ∘ₗ
    (sUnitsEmptyIsoUnits (K := F) (L := H)).hom.hom.toLinearMap

omit [NumberField F] [IsAbelianGalois F H] in
variable {F H} in
theorem coe_unitsEmptyToLattice (x : (sUnitsRep (K := F) H (∅ : Set (HeightOneSpectrum (𝓞 F)))).V) :
    (unitsEmptyToLattice F H x : logSpace H) =
      logEmbedding H ((sUnitsEmptyIsoUnits (K := F) (L := H)).hom.hom x) :=
  (rfl)

omit [NumberField F] [IsAbelianGalois F H] in
variable {F H} in
theorem unitsEmptyToLattice_rho (σ : GalG F H)
    (x : (sUnitsRep (K := F) H (∅ : Set (HeightOneSpectrum (𝓞 F)))).V) :
    unitsEmptyToLattice F H ((sUnitsRep (K := F) H (∅ : Set (HeightOneSpectrum (𝓞 F)))).ρ σ x) =
      (unitLatticeSubrep F H).toRepresentation σ (unitsEmptyToLattice F H x) := by
  refine Subtype.ext ?_
  rw [coe_unitsEmptyToLattice, Rep.hom_comm_apply]
  exact (logEmbedding_smul σ _).trans (Representation.restrictScalars_apply ℤ _ _ _).symm

omit [NumberField F] [IsAbelianGalois F H] in
variable {F H} in
/-- The kernel of the logarithmic embedding (the roots of unity) is killed by `|μ_H|`. -/
theorem unitsEmptyToLattice_ker
    (x : (sUnitsRep (K := F) H (∅ : Set (HeightOneSpectrum (𝓞 F)))).V)
    (hx : unitsEmptyToLattice F H x = 0) : (Nat.card (torsion H) : ℤ) • x = 0 := by
  set E := sUnitsEmptyIsoUnits (K := F) (L := H)
  have h0 : logEmbedding H (E.hom.hom x) = 0 := by
    rw [← coe_unitsEmptyToLattice, hx]
    rfl
  have ht : Additive.toMul (E.hom.hom x) ∈ torsion H :=
    (logEmbedding_eq_zero_iff (x := Additive.toMul (E.hom.hom x))).1 h0
  have key (y : Additive (𝓞 H)ˣ) (hy : Additive.toMul y ∈ torsion H) :
      (Nat.card (torsion H) : ℤ) • y = 0 := by
    have hpow : (⟨_, hy⟩ : torsion H) ^ Nat.card (torsion H) = 1 := pow_card_eq_one'
    rw [natCast_zsmul]
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero]
    exact congrArg Subtype.val hpow
  have hy := key _ ht
  calc (Nat.card (torsion H) : ℤ) • x
      = (Nat.card (torsion H) : ℤ) • E.inv.hom (E.hom.hom x) := by
        rw [Rep.inv_hom_apply (e := E)]
    _ = E.inv.hom.toLinearMap ((Nat.card (torsion H) : ℤ) • E.hom.hom x) :=
        (map_zsmul E.inv.hom.toLinearMap _ _).symm
    _ = 0 := by
        rw [show (Nat.card (torsion H) : ℤ) • E.hom.hom x = 0 from hy]
        exact map_zero E.inv.hom.toLinearMap

omit [NumberField F] [IsAbelianGalois F H] in
variable {F H} in
/-- The logarithmic embedding maps `U_{H,∅}` onto the unit lattice. -/
theorem unitsEmptyToLattice_surj (y : (unitLatticeSubrep F H).toSubmodule) :
    ∃ x, unitsEmptyToLattice F H x = (1 : ℤ) • y := by
  have hy : (y : logSpace H) ∈ unitLattice H := by
    rw [← toSubmodule_unitLatticeSubrep (K := F)]
    exact y.property
  obtain ⟨x, -, hx⟩ := hy
  refine ⟨(sUnitsEmptyIsoUnits (K := F) (L := H)).inv.hom x, Subtype.ext ?_⟩
  rw [one_smul, coe_unitsEmptyToLattice]
  exact (congrArg (logEmbedding H)
    (Rep.hom_inv_apply (e := sUnitsEmptyIsoUnits (K := F) (L := H)) (x := x))).trans hx

omit [NumberField F] in
/-- **Equivariant Dirichlet unit theorem over `ℝ[G]`**: `ℝ[G] ⊗ U_{H,∅} ≃ ℝ[G] ⊗ ℤ[S_∞(H)]⁰`. -/
theorem nonempty_baseChange_unitsEmpty_equiv_infAug :
    Nonempty ((MonoidAlgebra ℝ (GalG F H) ⊗[MonoidAlgebra ℤ (GalG F H)]
        (sUnitsRep (K := F) H (∅ : Set (HeightOneSpectrum (𝓞 F)))).ρ.asModule) ≃ₗ[MonoidAlgebra ℝ (GalG F H)]
      (MonoidAlgebra ℝ (GalG F H) ⊗[MonoidAlgebra ℤ (GalG F H)]
        (infAugSubrep F H).toRepresentation.asModule)) := by
  have hn : (Nat.card (torsion H) : ℤ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := torsion H)).ne'
  let e₁ := LinearEquiv.ofBijective _ (equivariant_baseChange_bijective (unitsEmptyToLattice F H)
    unitsEmptyToLattice_rho hn one_ne_zero unitsEmptyToLattice_ker unitsEmptyToLattice_surj)
  have hi : IsBaseChange ℝ (unitLatticeSubrep F H).toSubmodule.subtype := by
    rw [toSubmodule_unitLatticeSubrep]
    exact ZLattice.isBaseChange_subtype ℝ (unitLattice H)
  obtain ⟨e₂⟩ := nonempty_realGroupRing_tensor_equiv_of_isBaseChange
    (unitLatticeSubrep F H).toRepresentation (logSpaceRep F H) _ hi
    (fun σ x ↦ by simp [Subrepresentation.toRepresentation_apply])
  obtain ⟨e₃⟩ := nonempty_realGroupRing_tensor_equiv_of_isBaseChange
    (infAugSubrep F H).toRepresentation (logSpaceRep F H) _ (isBaseChange_infAugToLogSpace F H)
    infAugToLogSpace_rho
  exact ⟨e₁ ≪≫ₗ e₂ ≪≫ₗ e₃.symm⟩

section SUnits

variable (S : Finset (HeightOneSpectrum (𝓞 F)))

/-- The primes above a finite set of primes form a finite type. -/
abbrev fintypePrimesAbove :
    Fintype (primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))) :=
  (primesAbove_finite (𝓞 F) (𝓞 H) (Set.toFinite _)).fintype

attribute [local instance] fintypePrimesAbove

/-- The permutation lattice `ℤ[S_H]`. -/
abbrev primesRep : Representation ℤ (GalG F H)
    (MonoidAlgebra ℤ (primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F))))) :=
  Representation.ofMulAction ℤ (GalG F H) _

/-! ### The valuation sequence of the `S`-units -/

omit [NumberField F] [IsAbelianGalois F H] in
theorem unit_empty_le_primesAbove :
    (primesAbove (𝓞 F) (𝓞 H) (∅ : Set (HeightOneSpectrum (𝓞 F)))).unit H ≤
      (primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))).unit H :=
  Set.unit_mono H (primesAbove_mono (𝓞 F) (𝓞 H) (Set.empty_subset _))

/-- The inclusion `U_{H,∅} → U_{H,S}`. -/
def unitsEmptyToSUnits : (sUnitsRep (K := F) H (∅ : Set (HeightOneSpectrum (𝓞 F)))).V →ₗ[ℤ]
    (sUnitsRep (K := F) H (S : Set (HeightOneSpectrum (𝓞 F)))).V :=
  (Subgroup.inclusion (unit_empty_le_primesAbove F H S)).toAdditive.toIntLinearMap

/-- The valuation map `U_{H,S} → ℤ[S_H]`. -/
def sUnitsValHom : Additive ((primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))).unit H)
    →+ MonoidAlgebra ℤ (primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))) where
  toFun x := MonoidAlgebra.ofCoeff <| Finsupp.equivFunOnFinite.symm fun w ↦
    Multiplicative.toAdd (Set.unitValuation _ H x.toMul w)
  map_zero' := by
    ext w
    simp
  map_add' x y := by
    ext w
    simp

/-- The valuation map `U_{H,S} → ℤ[S_H]`, `ℤ`-linearly. -/
abbrev sUnitsVal : (sUnitsRep (K := F) H (S : Set (HeightOneSpectrum (𝓞 F)))).V →ₗ[ℤ]
    MonoidAlgebra ℤ (primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))) :=
  (sUnitsValHom F H S).toIntLinearMap

variable {F H S}

omit [NumberField F] [IsAbelianGalois F H] in
theorem coeff_sUnitsValHom
    (x : Additive ((primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))).unit H))
    (w : primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))) :
    (sUnitsValHom F H S x).coeff w = Multiplicative.toAdd (Set.unitValuation _ H x.toMul w) := by
  simp [sUnitsValHom]

theorem valuation_apply_smul_primesAbove (σ : GalG F H)
    (w : primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))) (x : H) :
    w.val.valuation H (σ x) = (σ⁻¹ • w).val.valuation H x :=
  valuation_apply_eq_of_asIdeal_eq_smul σ (by
    rw [asIdeal_smul_primesAbove_ringOfIntegers, smul_inv_smul]) x

theorem sUnitsVal_rho (σ : GalG F H)
    (x : Additive ((primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))).unit H)) :
    sUnitsVal F H S ((sUnitsRep (K := F) H (S : Set (HeightOneSpectrum (𝓞 F)))).ρ σ x) =
      primesRep F H S σ (sUnitsVal F H S x) := by
  ext w
  change (sUnitsValHom F H S (Additive.ofMul (σ • Additive.toMul x))).coeff w =
    (primesRep F H S σ (sUnitsValHom F H S x)).coeff w
  simp [coeff_sUnitsValHom, Representation.coeff_ofMulAction, Set.unitValuation_apply,
    valuation_apply_smul_primesAbove]

omit [NumberField F] [IsAbelianGalois F H] in
theorem sUnitsValHom_eq_zero_iff
    (x : Additive ((primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))).unit H)) :
    sUnitsValHom F H S x = 0 ↔ (x.toMul : Hˣ) ∈ (primesAbove (𝓞 F) (𝓞 H) ∅).unit H := by
  rw [primesAbove_empty, ← Subgroup.mem_subgroupOf, ← Set.unitValuation_ker, MonoidHom.mem_ker,
    ← MonoidAlgebra.coeff_inj, funext_iff, Finsupp.ext_iff]
  simp [coeff_sUnitsValHom]

omit [NumberField F] [IsAbelianGalois F H] in
theorem exact_unitsEmptyToSUnits_sUnitsVal :
    Function.Exact (unitsEmptyToSUnits F H S) (sUnitsVal F H S) := by
  intro x
  refine ⟨fun hx ↦ ⟨Additive.ofMul ⟨_, (sUnitsValHom_eq_zero_iff x).1 hx⟩, rfl⟩, ?_⟩
  rintro ⟨y, rfl⟩
  exact (sUnitsValHom_eq_zero_iff _).2 y.toMul.property

omit [NumberField F] [IsAbelianGalois F H] in
theorem unitsEmptyToSUnits_rho (σ : GalG F H)
    (x : (sUnitsRep (K := F) H (∅ : Set (HeightOneSpectrum (𝓞 F)))).V) :
    unitsEmptyToSUnits F H S ((sUnitsRep (K := F) H (∅ : Set (HeightOneSpectrum (𝓞 F)))).ρ σ x) =
      (sUnitsRep (K := F) H (S : Set (HeightOneSpectrum (𝓞 F)))).ρ σ (unitsEmptyToSUnits F H S x) :=
  rfl

omit [NumberField F] [IsAbelianGalois F H] in
theorem unitsEmptyToSUnits_injective : Function.Injective (unitsEmptyToSUnits F H S) :=
  fun (_ _ : Additive ((primesAbove (𝓞 F) (𝓞 H) (∅ : Set (HeightOneSpectrum (𝓞 F)))).unit H)) h ↦
    Additive.toMul.injective <| Subgroup.inclusion_injective (unit_empty_le_primesAbove F H S)
      (congrArg (Additive.toMul (α := (primesAbove (𝓞 F) (𝓞 H)
        (S : Set (HeightOneSpectrum (𝓞 F)))).unit H)) h)

omit [NumberField F] [IsAbelianGalois F H] in
theorem sUnitsVal_coker : ∃ m : ℤ, m ≠ 0 ∧ ∀ y, ∃ x, sUnitsVal F H S x = m • y := by
  have hfi := finiteIndex_range_unitValuation (𝓞 H) H
    (primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F))))
  refine ⟨(Set.unitValuation (primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))) H).range.index,
    by exact_mod_cast Subgroup.FiniteIndex.index_ne_zero, fun y ↦ ?_⟩
  obtain ⟨u, hu⟩ := Subgroup.pow_index_mem
    (Set.unitValuation (primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))) H).range
    (fun w ↦ Multiplicative.ofAdd (y.coeff w))
  refine ⟨Additive.ofMul u, MonoidAlgebra.coeff_injective (Finsupp.ext fun w ↦ ?_)⟩
  have hw := congrFun hu w
  change (sUnitsValHom F H S (Additive.ofMul u)).coeff w = _
  rw [coeff_sUnitsValHom, toMul_ofMul, hw]
  simp [mul_comm]

end SUnits

end Lib.BrumerStark.DyadicRW
