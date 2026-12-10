module

public import Lib.AlgebraicGeometry.Degeneration.DVRNormedField
public import Lib.AlgebraicGeometry.Degeneration.FormalTorusLiftOpen
public import Lib.AlgebraicGeometry.Degeneration.Polyannulus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Integral Unit Torus and Inverse-Limit Universal Property

For a complete DVR `V` with fraction field `E`, uniformizer `ϖ`, and `K := DVRFrac V E`:
* `UnitTorusInt V E g`: the `V`-subalgebra `{f | ‖f‖ ≤ 1}` of `Polyannulus K g (unit g)`.
* `unitTorusIntToTrunc`: compatible `V`-algebra reductions to `TruncRing ϖ n [X₁^{±1}, …, X_g^{±1}]`.
* `existsUnique_toUnitTorusInt_of_compat`: inverse-limit universal property of `UnitTorusInt`.
* `unitTorusInt_invert_uniformizer`: `Polyannulus K g (unit g)` is `UnitTorusInt[ϖ⁻¹]`.
* `isLocalizationAway_dvrFrac`: `DVRFrac V E` is `V[ϖ⁻¹]`.
-/

@[expose] public section
noncomputable section

open Filter TauCeti
open scoped Topology

namespace Lib.AlgebraicGeometry.Degeneration

section UnitTorusInt

variable {V E : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Field E] [Algebra V E] [IsFractionRing V E]

@[instance_reducible]
instance instAlgebraDVRPolyannulus {g : ℕ} {r : PolyannulusRadii g} :
    Algebra V (Polyannulus (DVRFrac V E) g r) :=
  Algebra.compHom (Polyannulus (DVRFrac V E) g r) (algebraMap V (DVRFrac V E))

instance instIsScalarTowerDVRPolyannulus {g : ℕ} {r : PolyannulusRadii g} :
    IsScalarTower V (DVRFrac V E) (Polyannulus (DVRFrac V E) g r) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private lemma unit_polyWeight {g : ℕ} (m : Fin g → ℤ) :
    polyannulusWeight (PolyannulusRadii.unit g).ρ (PolyannulusRadii.unit g).R m = 1 :=
  polyannulusWeight_one m

private lemma polyannulus_sum_coeff {R : Type*} [NormedField R] {g : ℕ} {r : PolyannulusRadii g}
    {ι : Type*} (s : Finset ι) (F : ι → Polyannulus R g r) (k : Fin g → ℤ) :
    (∑ i ∈ s, F i).coeff k = ∑ i ∈ s, (F i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The integral unit-torus algebra `{f : Polyannulus (DVRFrac V E) g (unit g) | ‖f‖ ≤ 1}` over `V`. -/
def UnitTorusInt (V E : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Field E] [Algebra V E] [IsFractionRing V E]
    (g : ℕ) : Subalgebra V (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) where
  carrier := {f | ‖f‖ ≤ 1}
  mul_mem' {a b} ha hb :=
    (norm_mul_le a b).trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg a)).trans (by simpa using ha))
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  algebraMap_mem' v := by
    change ‖Polyannulus.monomial (PolyannulusRadii.unit g) 0 (algebraMap V (DVRFrac V E) v)‖ ≤ 1
    rw [Polyannulus.norm_monomial, unit_polyWeight, mul_one]; exact norm_algebraMap_le_one v

lemma mem_unitTorusInt_iff_norm_le_one {g : ℕ}
    (f : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) :
    f ∈ UnitTorusInt V E g ↔ ‖f‖ ≤ 1 := Iff.rfl

lemma mem_unitTorusInt_iff_forall_coeff_mem_range {g : ℕ}
    (f : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) :
    f ∈ UnitTorusInt V E g ↔ ∀ m, f.coeff m ∈ Set.range (algebraMap V (DVRFrac V E)) := by
  rw [mem_unitTorusInt_iff_norm_le_one, Polyannulus.norm_le_iff]
  exact forall_congr' fun m ↦ by rw [unit_polyWeight, mul_one, norm_le_one_iff_mem_range]; rfl

/-- Unique `V`-valued coefficient of an element of `UnitTorusInt V E g`. -/
def UnitTorusInt.intCoeff {g : ℕ} (f : UnitTorusInt V E g) (m : Fin g → ℤ) : V :=
  Classical.choose ((mem_unitTorusInt_iff_forall_coeff_mem_range f.1).mp f.2 m)

@[simp] lemma UnitTorusInt.algebraMap_intCoeff {g : ℕ} (f : UnitTorusInt V E g) (m : Fin g → ℤ) :
    algebraMap V (DVRFrac V E) (UnitTorusInt.intCoeff f m) = f.1.coeff m :=
  Classical.choose_spec ((mem_unitTorusInt_iff_forall_coeff_mem_range f.1).mp f.2 m)

omit [IsAdicComplete (IsLocalRing.maximalIdeal V) V] in
lemma algebraMap_dvrFrac_injective : Function.Injective (algebraMap V (DVRFrac V E)) :=
  (WithVal.equiv (dvrValuation V E)).symm.injective.comp (IsFractionRing.injective V E)

@[simp] lemma UnitTorusInt.intCoeff_eq_iff {g : ℕ} (f : UnitTorusInt V E g) (m : Fin g → ℤ) (v : V) :
    UnitTorusInt.intCoeff f m = v ↔ f.1.coeff m = algebraMap V (DVRFrac V E) v := by
  rw [← UnitTorusInt.algebraMap_intCoeff f m, algebraMap_dvrFrac_injective.eq_iff]

/-- Equivalence between `Multiplicative (Fin g →₀ ℤ)` and `Fin g → ℤ`. -/
def torusIndexEquiv (g : ℕ) : Multiplicative (Fin g →₀ ℤ) ≃ (Fin g → ℤ) :=
  Multiplicative.toAdd.trans Finsupp.equivFunOnFinite

private lemma torusIndexEquiv_mul {g : ℕ} (a b : Multiplicative (Fin g →₀ ℤ)) :
    torusIndexEquiv g (a * b) = torusIndexEquiv g a + torusIndexEquiv g b := by ext i; simp [torusIndexEquiv]

private lemma torusIndexEquiv_one {g : ℕ} : torusIndexEquiv g 1 = 0 := by ext i; simp [torusIndexEquiv]

private lemma norm_coeff_le_pow_iff_dvd {g : ℕ} {ϖ : V} (hϖ : Irreducible ϖ)
    (f : UnitTorusInt V E g) (m : Fin g → ℤ) (n : ℕ) :
    ‖f.1.coeff m‖ ≤ (1 / 2 : ℝ) ^ (n + 1) ↔
      Ideal.Quotient.mk (Ideal.span ({ϖ ^ (n + 1)} : Set V)) (UnitTorusInt.intCoeff f m) = 0 := by
  rw [← UnitTorusInt.algebraMap_intCoeff f m, norm_le_pow_iff hϖ (n + 1),
    ← Ideal.mem_span_singleton, Ideal.Quotient.eq_zero_iff_mem]

/-- Reduction homomorphism `UnitTorusInt V E g →ₐ[V] (V ⧸ (ϖ^{n+1}))[Multiplicative (Fin g →₀ ℤ)]`. -/
def unitTorusIntToTrunc {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ) :
    UnitTorusInt V E g →ₐ[V] MonoidAlgebra (TruncRing ϖ n) (Multiplicative (Fin g →₀ ℤ)) :=
  let mkR := Ideal.Quotient.mk (Ideal.span ({ϖ ^ (n + 1)} : Set V))
  let finSupp (f : UnitTorusInt V E g) : Finset (Multiplicative (Fin g →₀ ℤ)) :=
    ((Polyannulus.finite_norm_coeff_mul_weight_ge f.1 (ε := (1 / 2 : ℝ) ^ (n + 1))
      (by positivity)).preimage (torusIndexEquiv g).injective.injOn).toFinset
  let toFun (f : UnitTorusInt V E g) :
      MonoidAlgebra (TruncRing ϖ n) (Multiplicative (Fin g →₀ ℤ)) :=
    (MonoidAlgebra.coeffLinearEquiv (TruncRing ϖ n)).symm <|
      Finsupp.onFinset (finSupp f) (fun m ↦ mkR (UnitTorusInt.intCoeff f (torusIndexEquiv g m)))
        fun m hm ↦ by
          rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq, unit_polyWeight, mul_one]
          by_contra! hle; exact hm ((norm_coeff_le_pow_iff_dvd hϖ f (torusIndexEquiv g m) n).mp hle.le)
  have hcoeff f m : (toFun f).coeff m = mkR (UnitTorusInt.intCoeff f (torusIndexEquiv g m)) := by
    simp [toFun, Finsupp.onFinset_apply]
  have hcomm (v : V) : toFun (algebraMap V _ v) = MonoidAlgebra.single 1 (algebraMap V (TruncRing ϖ n) v) := by
    ext m; rw [hcoeff, MonoidAlgebra.coeff_single, Finsupp.single_apply]; by_cases hm : 1 = m
    · rw [ite_eq_left hm, ← hm, torusIndexEquiv_one, show UnitTorusInt.intCoeff (algebraMap V (UnitTorusInt V E g) v) 0 = v from
        (UnitTorusInt.intCoeff_eq_iff _ _ _).mpr (by
          change (Polyannulus.monomial (PolyannulusRadii.unit g) 0 _).coeff 0 = _; simp)]; rfl
    · rw [ite_eq_right hm]
      have hm' : torusIndexEquiv g m ≠ 0 := fun h ↦
        hm ((torusIndexEquiv g).injective (h.trans torusIndexEquiv_one.symm)).symm
      rw [show UnitTorusInt.intCoeff (algebraMap V (UnitTorusInt V E g) v) (torusIndexEquiv g m) = 0 from
        (UnitTorusInt.intCoeff_eq_iff _ _ _).mpr (by
          change (Polyannulus.monomial (PolyannulusRadii.unit g) 0 _).coeff _ = _; simp [hm']), map_zero]
  { toFun := toFun
    map_one' := by rw [← map_one (algebraMap V (UnitTorusInt V E g)), hcomm 1, map_one, MonoidAlgebra.one_def]
    map_mul' := fun f h ↦ by
      classical
      ext m; let k := torusIndexEquiv g m; let S : Finset (Fin g → ℤ) := (finSupp f).image (torusIndexEquiv g)
      have h_le : ∀ a ∉ S, ‖f.1.coeff a * h.1.coeff (k - a)‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := fun a ha ↦ by
        have hfa : ‖f.1.coeff a‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
          by_contra! hgt; apply ha
          refine Finset.mem_image.mpr ⟨(torusIndexEquiv g).symm a, ?_, Equiv.apply_symm_apply _ _⟩
          rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq,
            Equiv.apply_symm_apply, unit_polyWeight, mul_one]; exact hgt.le
        have hha : ‖h.1.coeff (k - a)‖ ≤ 1 := by
          simpa [unit_polyWeight] using (Polyannulus.norm_coeff_mul_weight_le h.1 (k - a)).trans h.2
        exact (norm_mul_le _ _).trans (((mul_le_mul_of_nonneg_left hha (norm_nonneg _)).trans_eq (mul_one _)).trans hfa)
      have hsum_eq : (f * h).1.coeff k - ∑ a ∈ S, f.1.coeff a * h.1.coeff (k - a) =
          ∑' a : Fin g → ℤ, if a ∈ S then 0 else f.1.coeff a * h.1.coeff (k - a) := by
        let sFun : (Fin g → ℤ) → DVRFrac V E := fun a ↦ if a ∈ S then f.1.coeff a * h.1.coeff (k - a) else 0
        have hs1 : Summable sFun := summable_of_ne_finset_zero (s := S) fun a ha ↦ by simp [sFun, ha]
        have hs2 : Summable ((fun a ↦ f.1.coeff a * h.1.coeff (k - a)) - sFun) :=
          (Polyannulus.summable_mul_coeff f.1 h.1 k).sub hs1
        have hsplit : (f * h).1.coeff k = ∑' a, sFun a + ∑' a, ((fun a ↦ f.1.coeff a * h.1.coeff (k - a)) - sFun) a := by
          change ∑' a, f.1.coeff a * h.1.coeff (k - a) = _; rw [← hs1.tsum_add hs2]; simp
        rw [hsplit, show ∑' a, sFun a = ∑ a ∈ S, f.1.coeff a * h.1.coeff (k - a) from
          (tsum_eq_sum (s := S) fun _ ha ↦ by simp [sFun, ha]).trans (Finset.sum_congr rfl fun _ ha ↦ by simp [sFun, ha]),
          add_sub_cancel_left]
        exact tsum_congr fun a ↦ by dsimp [sFun]; split_ifs <;> simp
      have hnorm_diff : ‖algebraMap V (DVRFrac V E) (UnitTorusInt.intCoeff (f * h) k -
            ∑ a ∈ S, UnitTorusInt.intCoeff f a * UnitTorusInt.intCoeff h (k - a))‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
        rw [map_sub, map_sum, UnitTorusInt.algebraMap_intCoeff]
        simp_rw [map_mul, UnitTorusInt.algebraMap_intCoeff]; rw [hsum_eq]
        exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun a ↦ by
          split_ifs with ha
          · simp
          · exact h_le _ ha
      rw [norm_le_pow_iff hϖ (n + 1), ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at hnorm_diff
      rw [hcoeff, hnorm_diff, map_sum]; simp_rw [map_mul]; rw [MonoidAlgebra.coeff_mul_apply_left]
      have hsupp : (toFun f).coeff.support ⊆ finSupp f := fun a ha ↦ by
        rw [Finsupp.mem_support_iff, hcoeff] at ha
        rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq, unit_polyWeight, mul_one]
        by_contra! hle; exact ha ((norm_coeff_le_pow_iff_dvd hϖ f (torusIndexEquiv g a) n).mp hle.le)
      calc ∑ a ∈ S, mkR (UnitTorusInt.intCoeff f a) * mkR (UnitTorusInt.intCoeff h (k - a))
          = ∑ x ∈ finSupp f, mkR (UnitTorusInt.intCoeff f (torusIndexEquiv g x)) *
              mkR (UnitTorusInt.intCoeff h (k - torusIndexEquiv g x)) :=
            Finset.sum_image fun _ _ _ _ hxy ↦ (torusIndexEquiv g).injective hxy
        _ = ∑ x ∈ finSupp f, (toFun f).coeff x * (toFun h).coeff (x⁻¹ * m) :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [hcoeff, hcoeff]; congr 3; exact (eq_sub_of_add_eq' (by rw [← torusIndexEquiv_mul, mul_inv_cancel_left])).symm
        _ = (toFun f).coeff.sum fun h₁ r ↦ r * (toFun h).coeff (h₁⁻¹ * m) :=
            (Finsupp.sum_of_support_subset _ hsupp
              (fun h₁ r ↦ r * (toFun h).coeff (h₁⁻¹ * m)) (fun _ _ ↦ by simp)).symm
    map_zero' := by ext m; rw [hcoeff, (UnitTorusInt.intCoeff_eq_iff 0 _ 0).mpr (by simp), map_zero]; rfl
    map_add' := fun f h ↦ by
      ext m; change mkR (UnitTorusInt.intCoeff (f + h) (torusIndexEquiv g m)) = (toFun f).coeff m + (toFun h).coeff m
      rw [hcoeff, hcoeff, ← map_add]; congr 1
      rw [UnitTorusInt.intCoeff_eq_iff, map_add, UnitTorusInt.algebraMap_intCoeff, UnitTorusInt.algebraMap_intCoeff]; rfl
    commutes' := hcomm }

@[simp] lemma unitTorusIntToTrunc_coeff {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ)
    (f : UnitTorusInt V E g) (m : Multiplicative (Fin g →₀ ℤ)) :
    (unitTorusIntToTrunc hϖ n f).coeff m =
      Ideal.Quotient.mk (Ideal.span ({ϖ ^ (n + 1)} : Set V)) (UnitTorusInt.intCoeff f (torusIndexEquiv g m)) := by
  change ((MonoidAlgebra.coeffLinearEquiv (TruncRing ϖ n)).symm (Finsupp.onFinset _ _ _)).coeff m = _
  simp [Finsupp.onFinset_apply]

lemma truncFactor_comp_unitTorusIntToTrunc {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ)
    (f : UnitTorusInt V E g) :
    MonoidAlgebra.mapRingHom (Multiplicative (Fin g →₀ ℤ)) (truncFactor ϖ n)
        (unitTorusIntToTrunc hϖ (n + 1) f) = unitTorusIntToTrunc hϖ n f := by
  ext m; rw [MonoidAlgebra.coeff_mapRingHom, unitTorusIntToTrunc_coeff, unitTorusIntToTrunc_coeff]
  exact congrArg (· (UnitTorusInt.intCoeff f (torusIndexEquiv g m))) (truncFactor_comp_mk ϖ n)

lemma unitTorusIntToTrunc_eq_zero_iff {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ)
    (f : UnitTorusInt V E g) : unitTorusIntToTrunc hϖ n f = 0 ↔ ‖f.1‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  rw [Polyannulus.norm_le_iff]; constructor
  · intro h m
    have hm := congrArg (fun p : MonoidAlgebra (TruncRing ϖ n) (Multiplicative (Fin g →₀ ℤ)) ↦
      p.coeff ((torusIndexEquiv g).symm m)) h
    simp only [unitTorusIntToTrunc_coeff, Equiv.apply_symm_apply, MonoidAlgebra.coeff_zero] at hm
    rw [unit_polyWeight, mul_one]; exact (norm_coeff_le_pow_iff_dvd hϖ f m n).mpr hm
  · intro h; ext m; simp only [unitTorusIntToTrunc_coeff, MonoidAlgebra.coeff_zero]
    exact (norm_coeff_le_pow_iff_dvd hϖ f (torusIndexEquiv g m) n).mp
      (by simpa [unit_polyWeight] using h (torusIndexEquiv g m))

lemma eq_of_forall_unitTorusIntToTrunc_eq {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} {f₁ f₂ : UnitTorusInt V E g}
    (h : ∀ n : ℕ, unitTorusIntToTrunc hϖ n f₁ = unitTorusIntToTrunc hϖ n f₂) : f₁ = f₂ := by
  rw [← sub_eq_zero]; ext m
  have hnorm (n : ℕ) : ‖(f₁ - f₂).1.coeff m‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    have := (unitTorusIntToTrunc_eq_zero_iff hϖ n (f₁ - f₂)).mp (by rw [map_sub, h n, sub_self])
    simpa [unit_polyWeight] using (Polyannulus.norm_coeff_mul_weight_le (f₁ - f₂).1 m).trans this
  refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  exact (hnorm n).trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)).trans (by linarith))

lemma unitTorusIntToTrunc_surjective {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ} (n : ℕ) :
    Function.Surjective (unitTorusIntToTrunc (V := V) (E := E) hϖ (g := g) n) := by
  classical
  intro p
  let f : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g) :=
    ∑ m ∈ p.coeff.support, Polyannulus.monomial (PolyannulusRadii.unit g) (torusIndexEquiv g m)
      (algebraMap V (DVRFrac V E) (Quotient.out (p.coeff m)))
  have hf : f ∈ UnitTorusInt V E g :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun m _ ↦ by
      rw [Polyannulus.norm_monomial, unit_polyWeight, mul_one]; exact norm_algebraMap_le_one _
  refine ⟨⟨f, hf⟩, ?_⟩; ext m; rw [unitTorusIntToTrunc_coeff]
  have hc : UnitTorusInt.intCoeff ⟨f, hf⟩ (torusIndexEquiv g m) =
      if m ∈ p.coeff.support then Quotient.out (p.coeff m) else 0 := by
    rw [UnitTorusInt.intCoeff_eq_iff]; simp only [f, polyannulus_sum_coeff]
    by_cases hm : m ∈ p.coeff.support
    · rw [Finset.sum_eq_single_of_mem m hm (fun b _ hbm ↦ by
        rw [Polyannulus.monomial_coeff, ite_eq_right]; exact fun h ↦ hbm ((torusIndexEquiv g).injective h).symm),
        Polyannulus.monomial_coeff, ite_eq_left rfl, ite_eq_left hm]
    · rw [ite_eq_right hm, map_zero]
      exact Finset.sum_eq_zero fun b hb ↦ by
        rw [Polyannulus.monomial_coeff, ite_eq_right]; exact fun h ↦ hm (by rwa [(torusIndexEquiv g).injective h])
  rw [hc]; split_ifs with hm
  · exact Quotient.out_eq _
  · rw [map_zero, Finsupp.notMem_support_iff.mp hm]

/-- Inverse-limit universal property of `UnitTorusInt V E g`. -/
theorem existsUnique_toUnitTorusInt_of_compat {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ}
    {B : Type*} [CommRing B] [Algebra V B]
    (φ : ∀ n : ℕ, B →ₐ[V] MonoidAlgebra (TruncRing ϖ n) (Multiplicative (Fin g →₀ ℤ)))
    (hcompat : ∀ n b, MonoidAlgebra.mapRingHom (Multiplicative (Fin g →₀ ℤ)) (truncFactor ϖ n)
      (φ (n + 1) b) = φ n b) :
    ∃! Φ : B →ₐ[V] UnitTorusInt V E g, ∀ n, (unitTorusIntToTrunc hϖ n).comp Φ = φ n := by
  classical
  have hmk (b : B) (m : Fin g → ℤ) : ∃ c : V, ∀ n : ℕ,
      Ideal.Quotient.mk (Ideal.span ({ϖ ^ (n + 1)} : Set V)) c =
        (φ n b).coeff ((torusIndexEquiv g).symm m) := by
    let seq : ℕ → V | 0 => 0 | n + 1 => Quotient.out ((φ n b).coeff ((torusIndexEquiv g).symm m))
    have hseq_mk n : Ideal.Quotient.mk (Ideal.span ({ϖ ^ (n + 1)} : Set V)) (seq (n + 1)) =
        (φ n b).coeff ((torusIndexEquiv g).symm m) := Quotient.out_eq _
    have hstep n k : Ideal.Quotient.mk (Ideal.span ({ϖ ^ (n + 1)} : Set V)) (seq (n + k + 1)) =
        (φ n b).coeff ((torusIndexEquiv g).symm m) := by
      induction k generalizing n with
      | zero => exact hseq_mk n
      | succ k ih =>
        have h1 := congrArg (fun p ↦ p.coeff ((torusIndexEquiv g).symm m)) (hcompat n b)
        rw [MonoidAlgebra.coeff_mapRingHom] at h1
        rw [show Ideal.Quotient.mk (Ideal.span ({ϖ ^ (n + 1)} : Set V)) (seq (n + (k + 1) + 1)) =
            truncFactor ϖ n (Ideal.Quotient.mk (Ideal.span ({ϖ ^ (n + 2)} : Set V))
              (seq ((n + 1) + k + 1))) by
          rw [show n + (k + 1) + 1 = (n + 1) + k + 1 by omega, ← RingHom.comp_apply, truncFactor_comp_mk],
          ih (n + 1), h1]
    obtain ⟨c, hc⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (IsLocalRing.maximalIdeal V) V)
      fun {m₁ m₂} hm ↦ by
        simp only [smul_eq_mul, Ideal.mul_top]
        rcases m₁ with _ | n
        · rw [pow_zero, SModEq, Submodule.Quotient.eq, Ideal.one_eq_top]; exact Submodule.mem_top
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
          rw [hϖ.smodEq_maximalIdeal_pow_iff_dvd, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq,
            hseq_mk n, show n + 1 + k = n + k + 1 by omega, hstep n k]
    exact ⟨c, fun n ↦ by
      have hc' := hc (n + 1); simp only [smul_eq_mul, Ideal.mul_top] at hc'
      rw [hϖ.smodEq_maximalIdeal_pow_iff_dvd, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at hc'
      exact hc'.symm.trans (hseq_mk n)⟩
  choose coeffV hcoeffV using hmk
  have hpoly (b : B) : Tendsto (fun m : Fin g → ℤ ↦
      ‖algebraMap V (DVRFrac V E) (coeffV b m)‖ *
        polyannulusWeight (PolyannulusRadii.unit g).ρ (PolyannulusRadii.unit g).R m) cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    rw [eventually_cofinite]
    refine (((φ n b).coeff.support).image (torusIndexEquiv g)).finite_toSet.subset fun m hm ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at hm
    rw [unit_polyWeight, mul_one, abs_of_nonneg (norm_nonneg _)] at hm
    by_contra hnot
    have h0 : (φ n b).coeff ((torusIndexEquiv g).symm m) = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦
      hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hmem, Equiv.apply_symm_apply _ _⟩))
    have hdvd : ϖ ^ (n + 1) ∣ coeffV b m := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, hcoeffV b m n, h0]
    exact (((norm_le_pow_iff (E := E) hϖ (n + 1) (coeffV b m)).mpr hdvd).trans_lt
      (hn.trans_le' (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)))).not_ge hm
  let toFun (b : B) : UnitTorusInt V E g :=
    ⟨⟨fun m ↦ algebraMap V (DVRFrac V E) (coeffV b m), hpoly b⟩,
      Polyannulus.norm_le_iff.mpr fun m ↦ by rw [unit_polyWeight, mul_one]; exact norm_algebraMap_le_one _⟩
  have htoFun (n : ℕ) (b : B) : unitTorusIntToTrunc hϖ n (toFun b) = φ n b := by
    ext m; rw [unitTorusIntToTrunc_coeff, show UnitTorusInt.intCoeff (toFun b) (torusIndexEquiv g m) =
      coeffV b (torusIndexEquiv g m) from (UnitTorusInt.intCoeff_eq_iff _ _ _).mpr rfl,
      hcoeffV, Equiv.symm_apply_apply]
  refine ⟨{ toFun := toFun
            map_one' := eq_of_forall_unitTorusIntToTrunc_eq hϖ fun n ↦ by rw [htoFun, map_one, map_one]
            map_mul' := fun a b ↦ eq_of_forall_unitTorusIntToTrunc_eq hϖ fun n ↦ by simp [htoFun]
            map_zero' := eq_of_forall_unitTorusIntToTrunc_eq hϖ fun n ↦ by rw [htoFun, map_zero, map_zero]
            map_add' := fun a b ↦ eq_of_forall_unitTorusIntToTrunc_eq hϖ fun n ↦ by simp [htoFun]
            commutes' := fun v ↦ eq_of_forall_unitTorusIntToTrunc_eq hϖ fun n ↦ by simp [htoFun] },
    fun n ↦ AlgHom.ext (htoFun n),
    fun Φ' hΦ' ↦ AlgHom.ext fun b ↦ eq_of_forall_unitTorusIntToTrunc_eq hϖ fun n ↦ by
      change unitTorusIntToTrunc hϖ n (Φ' b) = unitTorusIntToTrunc hϖ n (toFun b)
      rw [htoFun, ← hΦ' n, AlgHom.comp_apply]⟩

/-- Every element of `Polyannulus (DVRFrac V E) g (unit g)` becomes integral after scaling by a
power of the uniformizer `ϖ`. -/
theorem unitTorusInt_invert_uniformizer {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ}
    (f : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) :
    ∃ (k : ℕ) (h : UnitTorusInt V E g),
      (algebraMap V (DVRFrac V E) ϖ) ^ (-(k : ℤ)) • (h : Polyannulus (DVRFrac V E) g _) = f := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖f‖ * (1 / 2 : ℝ) ^ k ≤ 1 := by
    by_cases hf : ‖f‖ ≤ 0; · exact ⟨0, by simp; linarith⟩
    · have hfpos : 0 < ‖f‖ := lt_of_not_ge hf
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hfpos) (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨k, by simpa [← le_div_iff₀' hfpos, one_div] using hk.le⟩
  refine ⟨k, ⟨(algebraMap V (DVRFrac V E) ϖ) ^ k • f, (norm_smul_le _ _).trans
    (by rw [norm_pow, norm_uniformizer_eq hϖ]; linarith [mul_comm ‖f‖ ((1 / 2 : ℝ) ^ k)])⟩, ?_⟩
  have hπ_ne : algebraMap V (DVRFrac V E) ϖ ≠ 0 := by rw [← norm_ne_zero_iff, norm_uniformizer_eq hϖ]; norm_num
  rw [smul_smul, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero k hπ_ne), one_smul]

omit [IsAdicComplete (IsLocalRing.maximalIdeal V) V] in
/-- `DVRFrac V E` is the localization of `V` away from any uniformizer `ϖ`. -/
lemma isLocalizationAway_dvrFrac {ϖ : V} (hϖ : Irreducible ϖ) : IsLocalization.Away ϖ (DVRFrac V E) := by
  have hE : IsLocalization.Away ϖ E := hϖ.isLocalizationAway_fractionRing
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers ϖ)
    { (WithVal.equiv (dvrValuation V E)).symm with commutes' _ := rfl : E ≃ₐ[V] DVRFrac V E }

end UnitTorusInt

end Lib.AlgebraicGeometry.Degeneration
