module

public import Lib.BrumerStark.DyadicRW.UnitRankDirichlet2
public import Lib.BrumerStark.RitterWeiss.Module
import Lib.BrumerStark.DyadicRW.UnitRankLog
import Mathlib.RepresentationTheory.Maschke

/-!
# The equivariant Dirichlet `S`-unit theorem over `ℝ[G]`

For an abelian extension `H/F` with group `G`, finite sets `S, T` of finite primes of `F` with
`S ∩ T = ∅`, `baseChange_real_smoothSUnits_equiv_degreeZero_aux` gives
`ℝ[G] ⊗_{ℤ[G]} U_{H,S,T} ≃ ℝ[G] ⊗_{ℤ[G]} X_{H, S_∞ ∪ S}`. Proof: `U_{H,S,T} ⊆ U_{H,S}` has
torsion cokernel; `ℝ[G]` is flat over `ℤ[G]` and semisimple, so it suffices to compare the
sequences `0 → U_{H,∅} → U_{H,S} → ℤ[S_H]` (torsion cokernel) and the place sequence
`0 → ℤ[S_∞(H)]⁰ → X_{H, S_∞ ∪ S} → ℤ[S_H] → 0` (`infAugToX`, `xToPrimes`), whose kernels agree
over `ℝ[G]` by the equivariant Dirichlet unit theorem
(`nonempty_baseChange_unitsEmpty_equiv_infAug`).
-/

@[expose] public section

noncomputable section

open NumberField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
  IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative Pointwise

namespace Lib.BrumerStark.DyadicRW

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsAbelianGalois F H] (S : Finset (HeightOneSpectrum (𝓞 F)))

/-- The infinite places above `S_inf` form a finite type. -/
abbrev fintypeInfPlacesAbove (S_inf : Finset (InfinitePlace F)) :
    Fintype (infPlacesAbove F H S_inf) :=
  Fintype.ofFinite _

attribute [local instance] fintypeInfPlacesAbove fintypePrimesAbove

/-! ### The place sequence -/

/-- The sum-zero lattice on `S_∞(H) ∪ S_H`. -/
abbrev xSubrep : Subrepresentation
    (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H Finset.univ S)) :=
  augmentationSubrepresentation ℤ (GalG F H) (PlacesAbove F H Finset.univ S)

variable {F H S}

/-- A sum-zero vector of `ℤ[S_∞(H) ∪ S_H]` from its coefficient function. -/
def mkX (f : PlacesAbove F H Finset.univ S → ℤ) (hf : ∑ x, f x = 0) : (xSubrep F H S).toSubmodule :=
  ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f), by simpa [Finsupp.sum_fintype] using hf⟩

omit [IsAbelianGalois F H] in
@[simp]
theorem coeff_mkX (f : PlacesAbove F H Finset.univ S → ℤ) (hf : ∑ x, f x = 0)
    (x : PlacesAbove F H Finset.univ S) :
    (mkX f hf).1.coeff x = f x := by
  simp [mkX]

omit [IsAbelianGalois F H] in
theorem sum_coeff_x (v : (xSubrep F H S).toSubmodule) :
    ∑ x, v.1.coeff x = 0 := by
  simpa [Finsupp.sum_fintype] using
    (mem_augmentationSubrepresentation_iff (G := GalG F H)).1 v.property

/-- An infinite place of `H`, as a place above `S_∞(F)`. -/
def infPlace (w : InfinitePlace H) : infPlacesAbove F H Finset.univ := ⟨w, Finset.mem_univ _⟩

omit [NumberField H] [IsAbelianGalois F H] in
@[simp]
theorem coe_infPlace (w : InfinitePlace H) : (infPlace (F := F) w : InfinitePlace H) = w := rfl

omit [IsAbelianGalois F H] in
theorem sum_infPlacesAbove_univ (f : InfinitePlace H → ℤ) :
    ∑ w : infPlacesAbove F H Finset.univ, f w.1 = ∑ w, f w :=
  Finset.sum_nbij' Subtype.val infPlace (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

omit [NumberField H] [IsAbelianGalois F H] in
@[simp]
theorem coe_smul_infPlacesAbove (σ : GalG F H) (w : infPlacesAbove F H Finset.univ) :
    ((σ • w : infPlacesAbove F H Finset.univ) : InfinitePlace H) = σ • (w : InfinitePlace H) :=
  rfl

variable (F H S)

/-- `ℤ[S_∞(H)]⁰ → X_{H, S_∞ ∪ S}` on elements, extension by zero. -/
def infAugToXFun (v : (infAugSubrep F H).toSubmodule) : (xSubrep F H S).toSubmodule :=
  mkX (Sum.elim (fun w ↦ (v : MonoidAlgebra ℤ (InfinitePlace H)).coeff w.1) 0) (by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Finset.sum_const_zero, add_zero]
    exact (sum_infPlacesAbove_univ (F := F) _).trans (sum_coeff_infAug v))

omit [IsAbelianGalois F H] in
@[simp]
theorem coeff_infAugToXFun (v : (infAugSubrep F H).toSubmodule)
    (x : PlacesAbove F H Finset.univ S) :
    (infAugToXFun F H S v).1.coeff x =
      Sum.elim (fun w ↦ (v : MonoidAlgebra ℤ (InfinitePlace H)).coeff w.1) 0 x :=
  coeff_mkX _ _ x

/-- `ℤ[S_∞(H)]⁰ → X_{H, S_∞ ∪ S}`, extension by zero. -/
def infAugToX : (infAugSubrep F H).toSubmodule →ₗ[ℤ] (xSubrep F H S).toSubmodule where
  toFun := infAugToXFun F H S
  map_add' v w := Subtype.ext (MonoidAlgebra.coeff_injective (Finsupp.ext fun x ↦ by
    cases x <;> simp))
  map_smul' c v := Subtype.ext (MonoidAlgebra.coeff_injective (Finsupp.ext fun x ↦ by
    cases x <;> simp))

/-- `X_{H, S_∞ ∪ S} → ℤ[S_H]`, restriction to the finite places. -/
def xToPrimes : (xSubrep F H S).toSubmodule →ₗ[ℤ]
    MonoidAlgebra ℤ (primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))) where
  toFun v := MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun w ↦
    v.1.coeff (Sum.inr w))
  map_add' v w := MonoidAlgebra.coeff_injective (Finsupp.ext fun x ↦ by simp)
  map_smul' c v := MonoidAlgebra.coeff_injective (Finsupp.ext fun x ↦ by simp)

variable {F H S}

omit [IsAbelianGalois F H] in
@[simp]
theorem coeff_infAugToX (v : (infAugSubrep F H).toSubmodule) (x : PlacesAbove F H Finset.univ S) :
    (infAugToX F H S v).1.coeff x =
      Sum.elim (fun w ↦ (v : MonoidAlgebra ℤ (InfinitePlace H)).coeff w.1) 0 x :=
  coeff_infAugToXFun F H S v x

omit [IsAbelianGalois F H] in
@[simp]
theorem coeff_xToPrimes (v : (xSubrep F H S).toSubmodule)
    (w : primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))) :
    (xToPrimes F H S v).coeff w = v.1.coeff (Sum.inr w) := by
  simp [xToPrimes]

omit [IsAbelianGalois F H] in
theorem infAugToX_rho (g : GalG F H) (v : (infAugSubrep F H).toSubmodule) :
    infAugToX F H S ((infAugSubrep F H).toRepresentation g v) =
      (xSubrep F H S).toRepresentation g (infAugToX F H S v) := by
  refine Subtype.ext (MonoidAlgebra.coeff_injective (Finsupp.ext fun x ↦ ?_))
  cases x <;> simp [Representation.coeff_ofMulAction]

omit [IsAbelianGalois F H] in
theorem xToPrimes_rho (g : GalG F H) (v : (xSubrep F H S).toSubmodule) :
    xToPrimes F H S ((xSubrep F H S).toRepresentation g v) =
      primesRep F H S g (xToPrimes F H S v) := by
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun w ↦ ?_)
  simp [Representation.coeff_ofMulAction]

omit [IsAbelianGalois F H] in
theorem infAugToX_injective : Function.Injective (infAugToX F H S) := fun v w h ↦
  Subtype.ext (MonoidAlgebra.coeff_injective (Finsupp.ext fun u ↦ by
    simpa using congrArg (fun z : (xSubrep F H S).toSubmodule ↦
      z.1.coeff (Sum.inl (infPlace u))) h))

omit [IsAbelianGalois F H] in
theorem exact_infAugToX_xToPrimes : Function.Exact (infAugToX F H S) (xToPrimes F H S) := by
  intro y
  constructor
  · intro hy
    have hinr (w : primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))) :
        y.1.coeff (Sum.inr w) = 0 := by
      simpa using congrArg (fun z ↦ MonoidAlgebra.coeff z w) hy
    have hsum := sum_coeff_x y
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun w _ ↦ hinr w), add_zero] at hsum
    have hsum' : ∑ w, y.1.coeff (Sum.inl (infPlace (F := F) w)) = 0 :=
      (sum_infPlacesAbove_univ (F := F) (fun w ↦ y.1.coeff (Sum.inl (infPlace w)))).symm.trans hsum
    refine ⟨⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun w ↦
      y.1.coeff (Sum.inl (infPlace w))), by
        simpa [Finsupp.sum_fintype] using hsum'⟩, ?_⟩
    refine Subtype.ext (MonoidAlgebra.coeff_injective (Finsupp.ext fun x ↦ ?_))
    rcases x with w | w
    · simp
      rfl
    · simp [hinr w]
  · rintro ⟨v, rfl⟩
    exact MonoidAlgebra.coeff_injective (Finsupp.ext fun w ↦ by simp)

omit [IsAbelianGalois F H] in
theorem xToPrimes_coker
    (y : MonoidAlgebra ℤ (primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F))))) :
    ∃ x, xToPrimes F H S x = (1 : ℤ) • y := by
  classical
  let c : ℤ := -∑ u, y.coeff u
  let f : PlacesAbove F H Finset.univ S → ℤ :=
    Sum.elim (fun w ↦ if w.1 = w₀ then c else 0) (fun w ↦ y.coeff w)
  have hf : ∑ x, f x = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [f, Sum.elim_inl, Sum.elim_inr]
    rw [sum_infPlacesAbove_univ (fun w ↦ if w = w₀ then c else 0),
      Fintype.sum_ite_eq', neg_add_cancel]
  refine ⟨mkX f hf, MonoidAlgebra.coeff_injective (Finsupp.ext fun w ↦ ?_)⟩
  simp
  rfl

/-! ### The `(S, T)`-units inside the `S`-units -/

omit [IsAbelianGalois F H] in
theorem primesAbove_unit_le_primeToSubgroup (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hST : Disjoint S T) :
    (primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))).unit H ≤
      primeToSubgroup (smoothingModulusT F H T) := by
  intro y hy
  rw [mem_primeToSubgroup]
  intro v hv
  refine (Set.mem_unit_iff ..).1 hy v fun hvS ↦ ?_
  change v.asIdeal ∣ ∏ t ∈ T, rayIdeal F H t at hv
  obtain ⟨t, htT, hdvd⟩ :=
    (Prime.dvd_finsetProd_iff (Ideal.prime_of_isPrime v.ne_bot v.isPrime) _).1 hv
  have hle : t.asIdeal ≤ v.asIdeal.comap (algebraMap (𝓞 F) (𝓞 H)) :=
    Ideal.map_le_iff_le_comap.1 (Ideal.le_of_dvd hdvd)
  have heq : t.asIdeal = v.asIdeal.comap (algebraMap (𝓞 F) (𝓞 H)) :=
    t.isMaximal.eq_of_le (Ideal.comap_ne_top _ v.isPrime.ne_top) hle
  have hut : under (𝓞 F) v = t := under_eq_iff_liesOver.2 ⟨heq⟩
  have hmem : under (𝓞 F) v ∈ (S : Set (HeightOneSpectrum (𝓞 F))) :=
    (mem_primesAbove_iff ..).1 hvS
  rw [hut] at hmem
  exact Finset.disjoint_left.1 hST hmem htT

variable (F H S) in
/-- The inclusion `U_{H,S,T} → U_{H,S}`. -/
def smoothToSUnits (T : Finset (HeightOneSpectrum (𝓞 F))) :
    (smoothSUnitsRep F H S T).V →ₗ[ℤ]
      (sUnitsRep (K := F) H (S : Set (HeightOneSpectrum (𝓞 F)))).V :=
  (Subgroup.inclusion (fun _ hx ↦ hx.1 : smoothSUnits F H S T ≤
    (primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))).unit H)).toAdditive.toIntLinearMap

omit [IsAbelianGalois F H] in
theorem smoothToSUnits_rho (T : Finset (HeightOneSpectrum (𝓞 F))) (σ : GalG F H)
    (x : (smoothSUnitsRep F H S T).V) :
    smoothToSUnits F H S T ((smoothSUnitsRep F H S T).ρ σ x) =
      (sUnitsRep (K := F) H (S : Set (HeightOneSpectrum (𝓞 F)))).ρ σ (smoothToSUnits F H S T x) :=
  rfl

omit [IsAbelianGalois F H] in
theorem smoothToSUnits_ker (T : Finset (HeightOneSpectrum (𝓞 F))) (x : (smoothSUnitsRep F H S T).V)
    (hx : smoothToSUnits F H S T x = 0) : (1 : ℤ) • x = 0 := by
  rw [one_smul]
  exact Additive.toMul.injective <| Subgroup.inclusion_injective
    (fun _ hx ↦ hx.1 : smoothSUnits F H S T ≤
      (primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))).unit H)
    (congrArg (Additive.toMul (α := (primesAbove (𝓞 F) (𝓞 H)
      (S : Set (HeightOneSpectrum (𝓞 F)))).unit H)) hx)

omit [IsAbelianGalois F H] in
theorem smoothToSUnits_coker (T : Finset (HeightOneSpectrum (𝓞 F))) (hST : Disjoint S T) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ y, ∃ x, smoothToSUnits F H S T x = m • y := by
  let K := (congruenceSubgroup (smoothingModulusT F H T)).subgroupOf
    (primeToSubgroup (smoothingModulusT F H T))
  refine ⟨K.index, by exact_mod_cast Subgroup.FiniteIndex.index_ne_zero,
    fun (y : Additive ((primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))).unit H)) ↦ ?_⟩
  have hy : ((Additive.toMul y : _) : Hˣ) ∈ primeToSubgroup (smoothingModulusT F H T) :=
    primesAbove_unit_le_primeToSubgroup T hST (Additive.toMul y).2
  have hpow := Subgroup.pow_index_mem K ⟨_, hy⟩
  rw [Subgroup.mem_subgroupOf] at hpow
  have hmem : ((Additive.toMul y : _) : Hˣ) ^ K.index ∈ smoothSUnits F H S T := by
    rw [smoothSUnits, Subgroup.mem_inf]
    exact ⟨pow_mem (Additive.toMul y).2 _, by simpa using hpow⟩
  refine ⟨Additive.ofMul ⟨_, hmem⟩, ?_⟩
  apply Additive.toMul.injective
  apply Subtype.ext
  change ((Additive.toMul y : _) : Hˣ) ^ K.index =
    ((Additive.toMul ((K.index : ℤ) • y) : _) : Hˣ)
  rw [toMul_zsmul, Subgroup.coe_zpow, zpow_natCast]

/-! ### The equivariant Dirichlet `S`-unit theorem -/

variable (F H) in
/-- **Equivariant Dirichlet `S`-unit theorem**: for `T` disjoint from `S`,
`ℝ[G] ⊗_{ℤ[G]} U_{H,S,T} ≃ ℝ[G] ⊗_{ℤ[G]} X_{H, S_∞ ∪ S}` as `ℝ[G]`-modules. -/
theorem baseChange_real_smoothSUnits_equiv_degreeZero_aux (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hST : Disjoint S T) :
    Nonempty
      ((MonoidAlgebra ℝ (GalG F H) ⊗[MonoidAlgebra ℤ (GalG F H)]
          (smoothSUnitsRep F H S T).ρ.asModule) ≃ₗ[MonoidAlgebra ℝ (GalG F H)]
        (MonoidAlgebra ℝ (GalG F H) ⊗[MonoidAlgebra ℤ (GalG F H)]
          degreeZeroPlacesModule F H Finset.univ S)) := by
  obtain ⟨N, hN, hcok⟩ := smoothToSUnits_coker (F := F) (H := H) T hST
  let e₁ := LinearEquiv.ofBijective _ (equivariant_baseChange_bijective (smoothToSUnits F H S T)
    (smoothToSUnits_rho T) one_ne_zero hN (smoothToSUnits_ker T) hcok)
  obtain ⟨m, hm, hval⟩ := sUnitsVal_coker (F := F) (H := H) (S := S)
  obtain ⟨hi₁, hp₁, hex₁⟩ := equivariant_baseChange_exact (unitsEmptyToSUnits F H S)
    unitsEmptyToSUnits_rho (sUnitsVal F H S) (fun g x ↦ sUnitsVal_rho g x)
    unitsEmptyToSUnits_injective exact_unitsEmptyToSUnits_sUnitsVal hm hval
  obtain ⟨hi₂, hp₂, hex₂⟩ := equivariant_baseChange_exact (infAugToX F H S) infAugToX_rho
    (xToPrimes F H S) xToPrimes_rho infAugToX_injective exact_infAugToX_xToPrimes one_ne_zero
    xToPrimes_coker
  obtain ⟨eA⟩ := nonempty_baseChange_unitsEmpty_equiv_infAug F H
  obtain ⟨e₂⟩ := nonempty_linearEquiv_of_exact _ _ hi₁ hp₁ hex₁ _ _ hi₂ hp₂ hex₂ eA
    (LinearEquiv.refl _ _)
  exact ⟨e₁ ≪≫ₗ e₂⟩

end Lib.BrumerStark.DyadicRW
