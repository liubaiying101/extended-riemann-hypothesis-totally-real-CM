module

public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitTorsionPoints
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Single-Component `μ_𝔫`-Torsion Lattice Index (`MuTorsionIndex`)

Defines `MuTorsIdx P 𝔫 c` indexing `u = ![0, u₁]` with `𝔫.1 • u₁ ∈ (P.t c)⁻¹ 𝔇⁻¹` modulo
`(P.t c)⁻¹ 𝔇⁻¹`, its injection `muTorsToTorsIdx` into `TorsIdx P 𝔫 c` (hence `Finite`/`Fintype`),
chosen representatives `muTorsRep`, and the `𝓞 F`-action `muTorsAct`.
-/

@[expose] public section

noncomputable section

open NumberField Submodule TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section MuTorsIndex

variable {F : Type} [Field F] [NumberField F]

/-- Second-component period fractional ideal `(P.t c)⁻¹ * 𝔇⁻¹`. -/
def muTorsFracIdeal (P : PolarizationData F) (c : NarrowClassGroup F) :
    FractionalIdeal (𝓞 F)⁰ F :=
  (P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
    FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)

/-- Second-component period lattice `(P.t c)⁻¹ * 𝔇⁻¹` as a `ℤ`-submodule of `F`. -/
def muTorsDualIdeal (P : PolarizationData F) (c : NarrowClassGroup F) : Submodule ℤ F :=
  (muTorsFracIdeal P c : Submodule (𝓞 F) F).restrictScalars ℤ

private lemma of_smul_mem_muTorsDualIdeal {P : PolarizationData F} {c : NarrowClassGroup F}
    (r : 𝓞 F) {u : F} (hu : u ∈ muTorsDualIdeal P c) :
    (r : F) * u ∈ muTorsDualIdeal P c := by
  change (r : F) * u ∈ (muTorsFracIdeal P c : Submodule (𝓞 F) F)
  simpa [Algebra.smul_def] using (muTorsFracIdeal P c : Submodule (𝓞 F) F).smul_mem r hu

/-- `ℤ`-submodule `{u₁ : F | ∀ a ∈ 𝔫.1, (a : F) * u₁ ∈ (P.t c)⁻¹ * 𝔇⁻¹}` for `μ_𝔫`-torsion. -/
def muTorsSubmod (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    Submodule ℤ F where
  carrier := {u₁ : F | ∀ a ∈ 𝔫.1, (a : F) * u₁ ∈ muTorsDualIdeal P c}
  add_mem' ha hb a hmem := by
    rw [mul_add]; exact (muTorsDualIdeal P c).add_mem (ha a hmem) (hb a hmem)
  zero_mem' a _ := by rw [mul_zero]; exact (muTorsDualIdeal P c).zero_mem
  smul_mem' k u₁ hu₁ a hmem := by
    rw [zsmul_eq_mul, show (a : F) * ((k : F) * u₁) = (k : ℤ) • ((a : F) * u₁) by
      rw [zsmul_eq_mul]; ring]
    exact (muTorsDualIdeal P c).smul_mem k (hu₁ a hmem)

theorem muTorsDualIdeal_le_muTorsSubmod (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : muTorsDualIdeal P c ≤ muTorsSubmod P 𝔫 c :=
  fun _ hu₁ a _ ↦ of_smul_mem_muTorsDualIdeal a hu₁

/-- Finite index `(1/𝔫 · (P.t c)⁻¹ 𝔇⁻¹) / ((P.t c)⁻¹ 𝔇⁻¹)` for the `μ_𝔫`-torsion cover. -/
abbrev MuTorsIdx (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) : Type :=
  muTorsSubmod P 𝔫 c ⧸ (muTorsDualIdeal P c).submoduleOf (muTorsSubmod P 𝔫 c)

/-- Chosen representative `u₁ : F` for `t : MuTorsIdx P 𝔫 c`. -/
def muTorsRep {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F}
    (t : MuTorsIdx P 𝔫 c) : F :=
  (Submodule.Quotient.mk_surjective _ t).choose.1

theorem muTorsRep_mem (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    (t : MuTorsIdx P 𝔫 c) (a : 𝓞 F) (ha : a ∈ 𝔫.1) :
    (a : F) * muTorsRep t ∈ muTorsDualIdeal P c :=
  (Submodule.Quotient.mk_surjective _ t).choose.2 a ha

theorem muTorsRep_torsNorm_mem (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (t : MuTorsIdx P 𝔫 c) :
    (torsNorm 𝔫 : F) * muTorsRep t ∈ muTorsDualIdeal P c := by
  simpa using muTorsRep_mem P 𝔫 c t (torsNorm 𝔫 : 𝓞 F) (Ideal.absNorm_mem 𝔫.1)

abbrev torsSubmodQuotKer (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : Submodule ℤ (torsSubmod P 𝔫 c) :=
  ((polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F)).restrictScalars ℤ).submoduleOf
    (torsSubmod P 𝔫 c)

abbrev muTorsSubmodQuotKer (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : Submodule ℤ (muTorsSubmod P 𝔫 c) :=
  (muTorsDualIdeal P c).submoduleOf (muTorsSubmod P 𝔫 c)

def muTorsToTorsIdxPre (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : muTorsSubmod P 𝔫 c →ₗ[ℤ] TorsIdx P 𝔫 c where
  toFun u := Submodule.Quotient.mk ⟨![0, u.1], by
    rw [torsSubmod, mem_comap, LinearMap.smul_apply, LinearMap.id_apply,
      restrictScalars_mem, mem_polarizationLattice]
    refine ⟨by simp, ?_⟩
    rw [Pi.smul_apply, Matrix.cons_val_one, zsmul_eq_mul, Int.cast_natCast]
    have hmem : (torsNorm 𝔫 : F) * u.1 ∈ muTorsDualIdeal P c := by
      simpa using u.2 (torsNorm 𝔫 : 𝓞 F) (Ideal.absNorm_mem 𝔫.1)
    exact hmem⟩
  map_add' a b := (Submodule.Quotient.eq (torsSubmodQuotKer P 𝔫 c)).mpr <| by
    change ![(0 : F), a.1 + b.1] - (![(0 : F), a.1] + ![(0 : F), b.1]) ∈
      (polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F)).restrictScalars ℤ
    rw [show ![(0 : F), a.1 + b.1] - (![(0 : F), a.1] + ![(0 : F), b.1]) = 0 by
      ext i; fin_cases i <;> simp]
    exact zero_mem _
  map_smul' k a := (Submodule.Quotient.eq (torsSubmodQuotKer P 𝔫 c)).mpr <| by
    change ![(0 : F), (k • a).1] - k • ![(0 : F), a.1] ∈
      (polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F)).restrictScalars ℤ
    rw [Submodule.coe_smul, zsmul_eq_mul,
      show ![(0 : F), (k : F) * a.1] - k • ![(0 : F), a.1] = 0 by
      ext i; fin_cases i <;> simp [zsmul_eq_mul]]
    exact zero_mem _

/-- Embedding `MuTorsIdx P 𝔫 c →+ TorsIdx P 𝔫 c` via `u₁ ↦ ![0, u₁]`. -/
def muTorsToTorsIdx (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    MuTorsIdx P 𝔫 c →+ TorsIdx P 𝔫 c :=
  (Submodule.liftQ (muTorsSubmodQuotKer P 𝔫 c) (muTorsToTorsIdxPre P 𝔫 c)
    (fun u hu ↦ by
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (⟨![0, u.1], _⟩ : torsSubmod P 𝔫 c) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      change ![(0 : F), u.1] ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F)
      exact mem_polarizationLattice.mpr ⟨FractionalIdeal.zero_mem _, hu⟩)).toAddMonoidHom

theorem muTorsToTorsIdx_injective (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : Function.Injective (muTorsToTorsIdx P 𝔫 c) :=
  (injective_iff_map_eq_zero _).mpr fun t ht ↦ by
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ t
    rw [muTorsToTorsIdx, LinearMap.toAddMonoidHom_coe, Submodule.liftQ_apply] at ht
    change Submodule.Quotient.mk (⟨![0, u.1], _⟩ : torsSubmod P 𝔫 c) = 0 at ht
    rw [Submodule.Quotient.mk_eq_zero] at ht
    change ![(0 : F), u.1] ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) at ht
    rw [Submodule.Quotient.mk_eq_zero]
    exact (mem_polarizationLattice.mp ht).2

instance finite_muTorsIdx (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : Finite (MuTorsIdx P 𝔫 c) :=
  Finite.of_injective _ (muTorsToTorsIdx_injective P 𝔫 c)

instance fintype_muTorsIdx (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : Fintype (MuTorsIdx P 𝔫 c) :=
  Fintype.ofFinite _

theorem muTorsRep_mk_sub_mem (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (t : MuTorsIdx P 𝔫 c) :
    Submodule.Quotient.mk ⟨muTorsRep t, fun a ha ↦ muTorsRep_mem P 𝔫 c t a ha⟩ = t :=
  (Submodule.Quotient.mk_surjective _ t).choose_spec

def muTorsActPre {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F}
    (r : 𝓞 F) : muTorsSubmod P 𝔫 c →ₗ[ℤ] MuTorsIdx P 𝔫 c where
  toFun u := Submodule.Quotient.mk ⟨(r : F) * u.1, fun a ha ↦ by
    rw [show (a : F) * ((r : F) * u.1) = (r : F) * ((a : F) * u.1) by ring]
    exact of_smul_mem_muTorsDualIdeal r (u.2 a ha)⟩
  map_add' a b := (Submodule.Quotient.eq (muTorsSubmodQuotKer P 𝔫 c)).mpr <| by
    change (r : F) * (a.1 + b.1) - ((r : F) * a.1 + (r : F) * b.1) ∈ muTorsDualIdeal P c
    rw [mul_add, sub_self]; exact zero_mem _
  map_smul' k a := (Submodule.Quotient.eq (muTorsSubmodQuotKer P 𝔫 c)).mpr <| by
    change (r : F) * (k • a).1 - (k • ((r : F) * a.1)) ∈ muTorsDualIdeal P c
    rw [Submodule.coe_smul, zsmul_eq_mul, zsmul_eq_mul,
      show (r : F) * ((k : F) * a.1) - (k : F) * ((r : F) * a.1) = 0 by ring]
    exact zero_mem _

/-- Canonical `𝓞 F`-action on `MuTorsIdx P 𝔫 c` (`u₁ ↦ (r : F) * u₁`). -/
def muTorsAct {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F}
    (r : 𝓞 F) : MuTorsIdx P 𝔫 c →+ MuTorsIdx P 𝔫 c :=
  (Submodule.liftQ (muTorsSubmodQuotKer P 𝔫 c) (muTorsActPre r)
    (fun u hu ↦ by
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (⟨(r : F) * u.1, _⟩ : muTorsSubmod P 𝔫 c) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact of_smul_mem_muTorsDualIdeal r hu)).toAddMonoidHom

theorem muTorsAct_natCast {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F}
    (k : ℕ) (t : MuTorsIdx P 𝔫 c) : muTorsAct (k : 𝓞 F) t = k • t := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  refine (Submodule.Quotient.eq (muTorsSubmodQuotKer P 𝔫 c)).mpr ?_
  change (k : F) * u.1 - ((k : ℕ) • u).1 ∈ muTorsDualIdeal P c
  simp [nsmul_eq_mul]

theorem muTorsAct_eq_of_sub_mem {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {c : NarrowClassGroup F} {r₁ r₂ : 𝓞 F} (h : r₁ - r₂ ∈ 𝔫.1) (t : MuTorsIdx P 𝔫 c) :
    muTorsAct r₁ t = muTorsAct r₂ t := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  refine (Submodule.Quotient.eq (muTorsSubmodQuotKer P 𝔫 c)).mpr ?_
  change (r₁ : F) * u.1 - (r₂ : F) * u.1 ∈ muTorsDualIdeal P c
  rw [← sub_mul, ← map_sub]
  exact u.2 (r₁ - r₂) h

theorem muTorsAct_one {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F}
    (t : MuTorsIdx P 𝔫 c) : muTorsAct 1 t = t := by
  simpa using muTorsAct_natCast 1 t

theorem muTorsAct_mul {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F}
    (r₁ r₂ : 𝓞 F) (t : MuTorsIdx P 𝔫 c) :
    muTorsAct (r₁ * r₂) t = muTorsAct r₁ (muTorsAct r₂ t) := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  refine (Submodule.Quotient.eq (muTorsSubmodQuotKer P 𝔫 c)).mpr ?_
  change ((r₁ * r₂ : 𝓞 F) : F) * u.1 - (r₁ : F) * ((r₂ : F) * u.1) ∈ muTorsDualIdeal P c
  push_cast
  rw [mul_assoc, sub_self]; exact zero_mem _

theorem muTorsRep_smul_sub_mem {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {c : NarrowClassGroup F} (r : 𝓞 F) (t : MuTorsIdx P 𝔫 c) :
    muTorsRep (muTorsAct r t) - (r : F) * muTorsRep t ∈ muTorsDualIdeal P c := by
  let u : muTorsSubmod P 𝔫 c := ⟨muTorsRep t, fun a ha ↦ muTorsRep_mem P 𝔫 c t a ha⟩
  have hu : Submodule.Quotient.mk u = t := muTorsRep_mk_sub_mem P 𝔫 c t
  have hmk : (Submodule.Quotient.mk
      (⟨muTorsRep (muTorsAct r t), fun a ha ↦ muTorsRep_mem P 𝔫 c _ a ha⟩ :
        muTorsSubmod P 𝔫 c) : MuTorsIdx P 𝔫 c) =
      (Submodule.Quotient.mk (⟨(r : F) * u.1, fun a ha ↦ by
        rw [show (a : F) * ((r : F) * u.1) = (r : F) * ((a : F) * u.1) by ring]
        exact of_smul_mem_muTorsDualIdeal r (u.2 a ha)⟩ : muTorsSubmod P 𝔫 c) :
        MuTorsIdx P 𝔫 c) := by
    rw [muTorsRep_mk_sub_mem, ← hu]
    dsimp only [muTorsAct]
    rw [LinearMap.toAddMonoidHom_coe, Submodule.liftQ_apply]
    rfl
  exact (Submodule.Quotient.eq (muTorsSubmodQuotKer P 𝔫 c)).mp hmk

end MuTorsIndex

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
