module

public import Lib.HilbertGalois.BaseChange.BaseChangeDefs
import Lib.HilbertGalois.BaseChange.QuatAdelicTopology
import Lib.HilbertGalois.BaseChange.QuatMinkowskiCover
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Finite class set and finite-dimensionality of definite quaternionic forms

Proves `definite_quat_finiteDimensional`: for a totally definite quaternion algebra `D` over a
totally real field `F`, open compact `K ≤ D.adelicOrderUnits 𝒪`, and central character `ω`, the
double-coset class set `Dˣ \ Dˣ(𝔸_F^f) / (Z · K)` is finite and `DefiniteQuatFormsChar D k K ω`
is finite-dimensional over `ℂ`.

The class set is finite by the compact fundamental set `quat_exists_compact_cover`
(`QuatMinkowskiCover`) and `quat_finite_doubleCoset_of_compact_cover` (`QuatAdelicTopology`); a form
is determined by its values on class representatives
(`definiteQuatFormsChar_finite_of_finite_classSet`).
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section FiniteDim

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- If the class set `Dˣ \ Dˣ(𝔸_F^f) / (Z · K)` is finite, then `DefiniteQuatFormsChar D k K ω`
is finite-dimensional: evaluation at class representatives is an injective linear map into
finitely many copies of the finite-dimensional weight space. -/
theorem definiteQuatFormsChar_finite_of_finite_classSet (D : QuatAlg F)
    (K : Subgroup D.QuatAdelic) (k : ℕ) (ω : (New.𝔸f F)ˣ →* ℂˣ)
    (hfin : Finite (DoubleCoset.Quotient (D.diagEmb.range : Set D.QuatAdelic)
      ((D.scalarAdelic.range ⊔ K : Subgroup D.QuatAdelic) : Set D.QuatAdelic))) :
    Module.Finite ℂ (DefiniteQuatFormsChar D k K ω) := by
  let ZK : Subgroup D.QuatAdelic := D.scalarAdelic.range ⊔ K
  let Q := DoubleCoset.Quotient (D.diagEmb.range : Set D.QuatAdelic) (ZK : Set D.QuatAdelic)
  let eval : DefiniteQuatFormsChar D k K ω →ₗ[ℂ] (Q → QuatWeightSpace F (QuatWeight.parallel k)) :=
    { toFun := fun f q ↦ f.1 q.out
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective eval := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    ext g i
    have hq_out : f.1 (DoubleCoset.mk D.diagEmb.range ZK g).out = 0 := congrFun hf _
    obtain ⟨h, ⟨γ, rfl⟩, zk, hzk, hg⟩ :=
      DoubleCoset.eq.mp (DoubleCoset.out_eq' (DoubleCoset.mk D.diagEmb.range ZK g))
    let S : Subgroup D.QuatAdelic :=
      { carrier := {u | ∀ x : D.QuatAdelic, f.1 (x * u) = 0 ↔ f.1 x = 0}
        one_mem' := fun x ↦ by simp
        mul_mem' := fun {a b} ha hb x ↦ by rw [← mul_assoc, hb, ha]
        inv_mem' := fun {a} ha x ↦ by rw [← ha (x * a⁻¹), mul_assoc, inv_mul_cancel, mul_one] }
    have hZK_le : ZK ≤ S := sup_le
      (by rintro _ ⟨z, rfl⟩ x; simp [f.2.2 z x, (ω z).ne_zero])
      (fun u hu x ↦ by simp [f.2.1.2.2 u hu x])
    have hzk0 : f.1 ((DoubleCoset.mk D.diagEmb.range ZK g).out * zk) = 0 :=
      (hZK_le hzk _).mpr hq_out
    have hg0 : f.1 g = 0 := by
      rw [hg, mul_assoc, f.2.1.2.1 γ _, hzk0, map_zero]
    simp [hg0]
  have : Finite Q := hfin
  have : Module.Finite ℂ (QuatWeightSpace F (QuatWeight.parallel k)) := Module.Finite.pi
  have : Module.Finite ℂ (Q → QuatWeightSpace F (QuatWeight.parallel k)) := Module.Finite.pi
  exact Module.Finite.of_injective eval hinj

/-- **Finite-dimensionality & finite class set**: for totally definite `D`, open compact
`K ≤ D.adelicOrderUnits 𝒪`, and central character `ω`, the double-coset class set
`Dˣ \ Dˣ(𝔸_F^f) / (Z · K)` is finite and `DefiniteQuatFormsChar D k K ω` is finite-dimensional
over `ℂ`. -/
theorem definite_quat_finiteDimensional (D : QuatAlg F) (hD : D.IsDefiniteQuat)
    (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic) (hK_open : IsOpen (K : Set D.QuatAdelic))
    (hK_le : K ≤ D.adelicOrderUnits 𝒪) (k : ℕ) (ω : (New.𝔸f F)ˣ →* ℂˣ) :
    let ZK : Subgroup D.QuatAdelic := D.scalarAdelic.range ⊔ K
    Finite (DoubleCoset.Quotient (D.diagEmb.range : Set D.QuatAdelic) (ZK : Set D.QuatAdelic)) ∧
    Module.Finite ℂ (DefiniteQuatFormsChar D k K ω) := by
  intro ZK
  have _ := hK_le
  obtain ⟨C, hC, hcov⟩ := quat_exists_compact_cover D hD
  have hfin : Finite (DoubleCoset.Quotient (D.diagEmb.range : Set D.QuatAdelic)
      (ZK : Set D.QuatAdelic)) :=
    quat_finite_doubleCoset_of_compact_cover D hC hcov hK_open le_sup_right
  exact ⟨hfin, definiteQuatFormsChar_finite_of_finite_classSet D K k ω hfin⟩

end FiniteDim

end Lib.HilbertGalois.BaseChange
