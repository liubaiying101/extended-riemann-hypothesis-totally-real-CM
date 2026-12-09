module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Jacobson.Ring

/-!
# Jacobson Property for `ℤ` and Schemes Locally of Finite Type over `ℤ`

Establishes that `ℤ` is a Jacobson ring, that finite-type `ℤ`-algebras are Jacobson rings,
that any field which is finitely generated as a `ℤ`-module is finite, and that closed points of
schemes locally of finite type over a finite-type `ℤ`-algebra have finite residue fields and
exist in every nonempty locally closed subset.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace Lib.RingTheory.Jacobson

/-- The ring of integers `ℤ` is a Jacobson ring. -/
instance isJacobsonRing_int : IsJacobsonRing ℤ := by
  refine TauCeti.isJacobsonRing_of_quotient_span_singleton ?_ fun x hx ↦ ?_
  · refine eq_bot_iff.mpr fun x hx ↦ by_contra fun hx0 ↦ ?_
    obtain ⟨p, hp_gt, hp⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have : Fact p.Prime := ⟨hp⟩
    have hmem : x ∈ Ideal.span {(p : ℤ)} :=
      Ring.jacobson_le_of_isMaximal (Ideal.span {(p : ℤ)}) hx
    have hdvd : p ∣ x.natAbs := Int.natCast_dvd.mp (Ideal.mem_span_singleton.mp hmem)
    have hle : p ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) hdvd
    omega
  · have : NeZero x.natAbs := ⟨Int.natAbs_ne_zero.mpr hx⟩
    exact (isJacobsonRing_iso (Int.quotientSpanEquivZMod x)).mpr inferInstance

/-- Every finite-type `ℤ`-algebra is a Jacobson ring. -/
theorem isJacobsonRing_of_finiteType_int (O : Type*) [CommRing O] [Algebra.FiniteType ℤ O] :
    IsJacobsonRing O :=
  isJacobsonRing_of_finiteType (A := ℤ) (B := O)

/-- Any field that is finitely generated as a `ℤ`-module is finite. -/
theorem finite_of_moduleFinite_int (K : Type*) [Field K] [Module.Finite ℤ K] : Finite K := by
  rcases CharP.exists' K with hcz | ⟨p, hp, hchar⟩
  · exfalso
    let f : ℚ →ₗ[ℤ] K := (Rat.castHom K).toAddMonoidHom.toIntLinearMap
    have hf : Function.Injective f := (Rat.castHom K).injective
    have : Module.Finite ℤ (LinearMap.range f) := inferInstance
    have : Module.Finite ℤ ℚ :=
      Module.Finite.equiv (LinearEquiv.ofInjective f hf).symm
    obtain ⟨s, hs⟩ := ‹Module.Finite ℤ ℚ›.fg_top
    set D : ℕ := ∏ q ∈ s, q.den
    have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ ↦ q.den_nz
    have hspan : ∀ q ∈ Submodule.span ℤ (s : Set ℚ), ∃ n : ℤ, (D : ℚ) * q = n := by
      intro q hq
      induction hq using Submodule.span_induction with
      | mem q hq =>
        obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun r : ℚ ↦ r.den) hq
        refine ⟨(m : ℤ) * q.num, ?_⟩
        have hD' : (D : ℚ) = (m : ℚ) * (q.den : ℚ) := by
          norm_cast; exact hm.trans (mul_comm _ _)
        rw [hD', mul_assoc, Rat.den_mul_eq_num]
        push_cast; ring
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ ha hb =>
        obtain ⟨a, ha⟩ := ha; obtain ⟨b, hb⟩ := hb
        exact ⟨a + b, by rw [mul_add, ha, hb, Int.cast_add]⟩
      | smul z _ _ ha =>
        obtain ⟨a, ha⟩ := ha
        refine ⟨z * a, ?_⟩
        rw [zsmul_eq_mul, mul_left_comm, ha, Int.cast_mul]
    obtain ⟨n, hn⟩ := hspan (2 * (D : ℚ))⁻¹ (hs ▸ Submodule.mem_top)
    have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
    have h2n : ((2 * n : ℤ) : ℚ) = 1 := by
      push_cast
      calc 2 * (n : ℚ) = 2 * ((D : ℚ) * (2 * (D : ℚ))⁻¹) := by rw [hn]
        _ = (2 * (D : ℚ)) * (2 * (D : ℚ))⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero hD0)
    have : 2 * n = 1 := Int.cast_injective h2n
    omega
  · have : NeZero p := ⟨hp.out.ne_zero⟩
    let : Algebra (ZMod p) K := ZMod.algebra K p
    obtain ⟨s, hs⟩ := ‹Module.Finite ℤ K›.fg_top
    have : Module.Finite (ZMod p) K := by
      refine Module.Finite.of_fg_top ⟨s, eq_top_iff.mpr fun x _ ↦ ?_⟩
      have hmem : ∀ y ∈ Submodule.span ℤ (s : Set K), y ∈ Submodule.span (ZMod p) (s : Set K) := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy => exact Submodule.subset_span hy
        | zero => exact zero_mem _
        | add _ _ _ _ ha hb => exact add_mem ha hb
        | smul z y _ hy =>
          have hsmul : z • y = (z : ZMod p) • y := by
            rw [Algebra.smul_def, Algebra.smul_def]
            change (z : K) * y = ZMod.castHom dvd_rfl K (z : ZMod p) * y
            rw [map_intCast]
          rw [hsmul]
          exact Submodule.smul_mem _ _ hy
      exact hmem x (hs ▸ Submodule.mem_top)
    exact Module.finite_of_finite (ZMod p)

/-- A scheme locally of finite type over a finite-type `ℤ`-algebra is a Jacobson space. -/
theorem jacobsonSpace_of_locallyOfFiniteType_int {X : Scheme.{0}} {O : Type}
    [CommRing O] [Algebra.FiniteType ℤ O] (f : X ⟶ Spec (CommRingCat.of O))
    [LocallyOfFiniteType f] : JacobsonSpace X :=
  have := isJacobsonRing_of_finiteType_int O
  LocallyOfFiniteType.jacobsonSpace f

/-- The residue field at any closed point of a scheme locally of finite type over a finite-type
`ℤ`-algebra is finite. -/
theorem finite_residueField_of_isClosed_singleton {X : Scheme.{0}} {O : Type}
    [CommRing O] [Algebra.FiniteType ℤ O] (f : X ⟶ Spec (CommRingCat.of O))
    [LocallyOfFiniteType f] {x : X} (hx : IsClosed {x}) :
    Finite (X.residueField x) := by
  have : JacobsonSpace X := jacobsonSpace_of_locallyOfFiniteType_int f
  have : LocallyOfFiniteType (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_locallyOfFiniteType.mp hx
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℤ O))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  let g : Spec (X.residueField x) ⟶ Spec (CommRingCat.of ℤ) :=
    X.fromSpecResidueField x ≫ f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℤ O))
  have hg : LocallyOfFiniteType g := inferInstance
  obtain ⟨φ, hφ⟩ := Spec.map_surjective g
  have hft : φ.hom.FiniteType :=
    HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType).mp (hφ ▸ hg)
  have hft' : Algebra.FiniteType ℤ (X.residueField x) := by
    rw [← RingHom.finiteType_algebraMap, Subsingleton.elim (algebraMap ℤ _) φ.hom]
    exact hft
  have : Module.Finite ℤ (X.residueField x) :=
    finite_of_finite_type_of_isJacobsonRing ℤ (X.residueField x)
  exact finite_of_moduleFinite_int (X.residueField x)

/-- Stalk residue field variant of `finite_residueField_of_isClosed_singleton`. -/
theorem finite_stalk_residueField_of_isClosed_singleton {X : Scheme.{0}} {O : Type}
    [CommRing O] [Algebra.FiniteType ℤ O] (f : X ⟶ Spec (CommRingCat.of O))
    [LocallyOfFiniteType f] {x : X} (hx : IsClosed {x}) :
    Finite (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
  finite_residueField_of_isClosed_singleton f hx

/-- Every nonempty locally closed subset of a scheme locally of finite type over a finite-type
`ℤ`-algebra contains a closed point. -/
theorem exists_isClosed_singleton_mem_of_locallyClosed {X : Scheme.{0}} {O : Type}
    [CommRing O] [Algebra.FiniteType ℤ O] (f : X ⟶ Spec (CommRingCat.of O))
    [LocallyOfFiniteType f] {Z : Set X} (hZ_lc : IsLocallyClosed Z) (hZ_ne : Z.Nonempty) :
    ∃ z₀ ∈ Z, IsClosed ({z₀} : Set X) :=
  have := jacobsonSpace_of_locallyOfFiniteType_int f
  nonempty_inter_closedPoints hZ_ne hZ_lc

end Lib.RingTheory.Jacobson
