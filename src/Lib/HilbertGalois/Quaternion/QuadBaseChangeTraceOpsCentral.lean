module

public import Lib.HilbertGalois.Quaternion.OddDetVanishing
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact

/-!
# Central coset test functions and narrow ray class finiteness

Provides `finite_narrowRayClassGroup_ops`, `scalarGL_mul_comm_ops`, `centralCosetTestFn`,
`isGL2TestFn_centralCosetTestFn`, `gl2ConvOp_centralCosetTestFn`,
`gl2Conv_centralCosetTestFn_left`, and `gl2Conv_centralCosetTestFn_right`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F]

lemma finite_narrowRayClassGroup_ops {K : Type} [Field K] [NumberField K]
    (𝔪 : (Ideal (𝓞 K))⁰) : Finite (NarrowRayClassGroup 𝔪) := by
  let L := (rayClassToClassGroup (narrowRayModulus 𝔪)).ker
  have : Finite L := Finite.of_surjective
    (fun x ↦ (⟨residueSignRayClass (narrowRayModulus 𝔪) x,
      (range_residueSignRayClass (narrowRayModulus 𝔪)).le ⟨x, rfl⟩⟩ : L))
    fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := (range_residueSignRayClass (narrowRayModulus 𝔪)).symm.le hy
      ⟨x, Subtype.ext hx⟩
  have : Finite (NarrowRayClassGroup 𝔪 ⧸ L) := Finite.of_injective _
    (QuotientGroup.quotientKerEquivRange (rayClassToClassGroup (narrowRayModulus 𝔪))).injective
  refine Finite.of_injective (fun c : NarrowRayClassGroup 𝔪 ↦
    ((QuotientGroup.mk c : NarrowRayClassGroup 𝔪 ⧸ L),
      (⟨(QuotientGroup.mk (s := L) c).out⁻¹ * c,
        QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk (s := L) c))⟩ : L))) fun c₁ c₂ h ↦ ?_
  have hq := congrArg Prod.fst h; dsimp only at hq
  have hv := congrArg (fun p ↦ (p.2 : NarrowRayClassGroup 𝔪)) h; dsimp only at hv
  rw [hq] at hv; exact mul_left_cancel hv

lemma scalarGL_mul_comm_ops (z : (New.𝔸f F)ˣ) (g : GL (Fin 2) (New.𝔸f F)) :
    scalarGL z * g = g * scalarGL z := by
  ext i j; simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]

/-- Indicator test function `1_{scalarGL z * K}` for a central element `scalarGL z`. -/
def centralCosetTestFn (K : Subgroup (GL (Fin 2) (New.𝔸f F))) (z : (New.𝔸f F)ˣ)
    (g : GL (Fin 2) (New.𝔸f F)) : ℂ :=
  if g ∈ (fun u ↦ scalarGL z * u) '' (K : Set _) then 1 else 0

lemma isGL2TestFn_centralCosetTestFn (K : Subgroup (GL (Fin 2) (New.𝔸f F))) (z : (New.𝔸f F)ˣ) :
    IsGL2TestFn K (centralCosetTestFn F K z) := by
  have hL {u} (hu : u ∈ K) (g : GL (Fin 2) (New.𝔸f F)) :
      u * g ∈ (fun v ↦ scalarGL z * v) '' (K : Set _) ↔
        g ∈ (fun v ↦ scalarGL z * v) '' (K : Set _) :=
    ⟨fun ⟨v, hv, h⟩ ↦ ⟨u⁻¹ * v, K.mul_mem (K.inv_mem hu) hv, by
        dsimp only at h ⊢; rw [← mul_assoc, scalarGL_mul_comm_ops, mul_assoc, h, inv_mul_cancel_left]⟩,
     fun ⟨v, hv, h⟩ ↦ ⟨u * v, K.mul_mem hu hv, by
        dsimp only at h ⊢; rw [← mul_assoc, scalarGL_mul_comm_ops, mul_assoc, h]⟩⟩
  have hR {u} (hu : u ∈ K) (g : GL (Fin 2) (New.𝔸f F)) :
      g * u ∈ (fun v ↦ scalarGL z * v) '' (K : Set _) ↔
        g ∈ (fun v ↦ scalarGL z * v) '' (K : Set _) :=
    ⟨fun ⟨v, hv, h⟩ ↦ ⟨v * u⁻¹, K.mul_mem hv (K.inv_mem hu), by
        dsimp only at h ⊢; rw [← mul_assoc, h, mul_inv_cancel_right]⟩,
     fun ⟨v, hv, h⟩ ↦ ⟨v * u, K.mul_mem hv hu, by dsimp only at h ⊢; rw [← mul_assoc, h]⟩⟩
  refine ⟨fun u hu g ↦ by simp only [centralCosetTestFn, hL hu],
    fun u hu g ↦ by simp only [centralCosetTestFn, hR hu],
    (Set.finite_singleton (QuotientGroup.mk (s := K) (scalarGL z))).subset fun q hq ↦ ?_⟩
  have hmem : q.out ∈ (fun v ↦ scalarGL z * v) '' (K : Set _) := by
    by_contra hnot; exact hq (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
  obtain ⟨v, hv, hvq⟩ := hmem
  rw [Set.mem_singleton_iff, ← QuotientGroup.out_eq' q, ← hvq]
  exact QuotientGroup.eq.mpr (by simpa using hv)

lemma gl2ConvOp_centralCosetTestFn [NumberField.IsTotallyReal F]
    {K : Subgroup (GL (Fin 2) (New.𝔸f F))} (z : (New.𝔸f F)ˣ)
    {f : AdelicFn F} (hf : f ∈ invariantSubmodule K) :
    gl2ConvOp K (centralCosetTestFn F K z) f = rightTranslate (scalarGL z) f := by
  let q₀ : GL (Fin 2) (New.𝔸f F) ⧸ K := QuotientGroup.mk (scalarGL z)
  obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul K (scalarGL z)
  ext w g
  rw [gl2ConvOp, tsum_eq_single q₀ fun q hq ↦ ?_]
  · have hmem : q₀.out ∈ (fun v ↦ scalarGL z * v) '' (K : Set _) := ⟨k₀.1, k₀.2, hk₀.symm⟩
    rw [centralCosetTestFn, ite_eq_left_iff.mpr fun h ↦ absurd hmem h, one_mul]
    change f w (g * q₀.out) = f w (g * scalarGL z)
    rw [hk₀, ← mul_assoc, mem_invariantSubmodule_iff.mp hf k₀.1 k₀.2]
  · have hnot : q.out ∉ (fun v ↦ scalarGL z * v) '' (K : Set _) := fun ⟨v, hv, hvq⟩ ↦ hq (by
      rw [← QuotientGroup.out_eq' q, ← hvq]; exact QuotientGroup.eq.mpr (by simpa using hv))
    rw [centralCosetTestFn, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]

lemma gl2Conv_centralCosetTestFn_left {K : Subgroup (GL (Fin 2) (New.𝔸f F))} (z : (New.𝔸f F)ˣ)
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn K φ) (g : GL (Fin 2) (New.𝔸f F)) :
    gl2Conv K (centralCosetTestFn F K z) φ g = φ (scalarGL z⁻¹ * g) := by
  let q₀ : GL (Fin 2) (New.𝔸f F) ⧸ K := QuotientGroup.mk (scalarGL z)
  obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul K (scalarGL z)
  rw [gl2Conv, tsum_eq_single q₀ fun q hq ↦ ?_]
  · have hmem : q₀.out ∈ (fun v ↦ scalarGL z * v) '' (K : Set _) := ⟨k₀.1, k₀.2, hk₀.symm⟩
    rw [centralCosetTestFn, ite_eq_left_iff.mpr fun h ↦ absurd hmem h, one_mul,
      show q₀.out = scalarGL z * k₀.1 from hk₀, mul_inv_rev, mul_assoc,
      hφ.1 k₀.1⁻¹ (K.inv_mem k₀.2), ← map_inv (scalarGL (F := F))]
  · have hnot : q.out ∉ (fun v ↦ scalarGL z * v) '' (K : Set _) := fun ⟨v, hv, hvq⟩ ↦ hq (by
      rw [← QuotientGroup.out_eq' q, ← hvq]; exact QuotientGroup.eq.mpr (by simpa using hv))
    rw [centralCosetTestFn, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]

lemma gl2Conv_centralCosetTestFn_right {K : Subgroup (GL (Fin 2) (New.𝔸f F))} (z : (New.𝔸f F)ˣ)
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn K φ) (g : GL (Fin 2) (New.𝔸f F)) :
    gl2Conv K φ (centralCosetTestFn F K z) g = φ (scalarGL z⁻¹ * g) := by
  let q₀ : GL (Fin 2) (New.𝔸f F) ⧸ K := QuotientGroup.mk (scalarGL z⁻¹ * g)
  obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul K (scalarGL z⁻¹ * g)
  rw [gl2Conv, tsum_eq_single q₀ fun q hq ↦ ?_]
  · have hmem : q₀.out⁻¹ * g ∈ (fun v ↦ scalarGL z * v) '' (K : Set _) := by
      refine ⟨k₀.1⁻¹, K.inv_mem k₀.2, ?_⟩
      change scalarGL z * k₀.1⁻¹ = q₀.out⁻¹ * g
      rw [show q₀.out = scalarGL z⁻¹ * g * k₀.1 from hk₀, map_inv, mul_inv_rev, mul_inv_rev,
        inv_inv, mul_assoc, mul_assoc, scalarGL_mul_comm_ops F z g, inv_mul_cancel_left,
        scalarGL_mul_comm_ops F z k₀.1⁻¹]
    rw [centralCosetTestFn, ite_eq_left_iff.mpr fun h ↦ absurd hmem h, mul_one,
      show q₀.out = scalarGL z⁻¹ * g * k₀.1 from hk₀, hφ.2.1 k₀.1 k₀.2]
  · have hnot : q.out⁻¹ * g ∉ (fun v ↦ scalarGL z * v) '' (K : Set _) := fun ⟨v, hv, hvq⟩ ↦ hq (by
      rw [← QuotientGroup.out_eq' q]
      refine QuotientGroup.eq.mpr ?_
      have h1 : q.out = g * v⁻¹ * scalarGL z⁻¹ := by
        have h2 : scalarGL z * v = q.out⁻¹ * g := hvq
        calc q.out = g * (q.out⁻¹ * g)⁻¹ := by group
          _ = g * (scalarGL z * v)⁻¹ := by rw [← h2]
          _ = g * (v⁻¹ * (scalarGL z)⁻¹) := by rw [mul_inv_rev]
          _ = g * v⁻¹ * scalarGL z⁻¹ := by rw [map_inv, mul_assoc]
      rw [h1, show (g * v⁻¹ * scalarGL z⁻¹)⁻¹ * (scalarGL z⁻¹ * g) = v by
        rw [scalarGL_mul_comm_ops F z⁻¹ g, mul_inv_rev, mul_inv_rev, inv_inv,
          show (scalarGL z⁻¹)⁻¹ * (v * g⁻¹) * (g * scalarGL z⁻¹) =
            (scalarGL z⁻¹)⁻¹ * (v * scalarGL z⁻¹) by group,
          ← scalarGL_mul_comm_ops F z⁻¹ v]; group]
      exact hv)
    rw [centralCosetTestFn, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]

end Lib.HilbertGalois
