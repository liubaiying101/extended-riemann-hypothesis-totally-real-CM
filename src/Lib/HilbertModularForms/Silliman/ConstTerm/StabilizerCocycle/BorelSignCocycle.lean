module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AutCTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.CpkBaseChange
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspStabilizerInvariants
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.OrbitIndexDia
import Lib.HilbertModularForms.Geometry.Engine.RMCuspAdmissibilityBridge
import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.CuspMapO
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Borel Sign 1-Cocycle Law on `p`-Unramified Cusps

Under `HPosProp F p 𝔫`, establishes:
1. Uniqueness of `borelSign k O b` in double-coset factorizations at `p`-unramified cusps.
2. `cuspDiaBorelSign_eq_of_eq` and `cuspDiaBorelSign_stab_eq` (independence of cusp representative
   for stabilizing diamond actions).
3. Ray-class descent `cuspDiaRaySign`, its 1-cocycle law (`_one`, `_mul`, `_inv`, `_sq`),
   weight-power compatibility (`_pow_eq`, `_odd_eq`), functoriality (`map_cuspDiaRaySign`),
   and the orbit-step conjugation formula `cuspDiaBorelSign_eq_step_mul_stab`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle

section GeneralSign

variable {F : Type} [Field F] [NumberField F]

private lemma scalarGL_comm_gl (z : 𝔸ᶠ[𝓞 F, F]ˣ) (a : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    a * scalarGL z = scalarGL z * a := by
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [scalarGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

lemma borelSign_pow_eq {O : Type*} [Ring O] (n : ℕ) (b : GL (Fin 2) F) :
    (borelSign 1 O b) ^ n = borelSign (n : ℤ) O b := by
  induction n with
  | zero => simp [borelSign]
  | succ m ih => rw [pow_succ, ih, Nat.cast_succ, borelSign_add]

lemma borelSign_eq_one_of_stabilizes_hpos {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (hpos : HPosProp F p 𝔫) (k : ℤ) (O : Type*) [Ring O]
    {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
    {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫)
    (hstab : diagEmb b * g * u = g) :
    borelSign k O b = 1 := by
  obtain ⟨u₁₁, hu₁₁, hu₁₁_mem⟩ :=
    borel_diag_11_sub_one_mem_pPartIdeal_of_stabilizes_cuspPUnram p hg hb hu hstab
  have hnorm : 0 < Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 1 1) := by
    rw [← hu₁₁]; exact hpos u₁₁ hu₁₁_mem
  simp [borelSign, hnorm]

lemma borelSign_eq_of_double_coset {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (hpos : HPosProp F p 𝔫) (k : ℤ) (O : Type*) [CommRing O]
    {g₁ g₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hg₂ : mkAdelicCusp 𝔫 g₂ ∈ CuspPUnram p 𝔫)
    {b₁ b₂ : GL (Fin 2) F} (hb₁ : b₁ ∈ BorelPlus F) (hb₂ : b₂ ∈ BorelPlus F)
    {u₁ u₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu₁ : u₁ ∈ K1 𝔫) (hu₂ : u₂ ∈ K1 𝔫)
    (h₁ : g₁ = diagEmb b₁ * g₂ * u₁) (h₂ : g₁ = diagEmb b₂ * g₂ * u₂) :
    borelSign k O b₁ = borelSign k O b₂ := by
  have hstab : diagEmb (b₂⁻¹ * b₁) * g₂ * (u₁ * u₂⁻¹) = g₂ := by
    rw [map_mul, map_inv]
    calc (diagEmb b₂)⁻¹ * diagEmb b₁ * g₂ * (u₁ * u₂⁻¹)
        = (diagEmb b₂)⁻¹ * (diagEmb b₁ * g₂ * u₁) * u₂⁻¹ := by simp only [mul_assoc]
      _ = (diagEmb b₂)⁻¹ * (diagEmb b₂ * g₂ * u₂) * u₂⁻¹ := by rw [← h₁, h₂]
      _ = ((diagEmb b₂)⁻¹ * diagEmb b₂) * g₂ * (u₂ * u₂⁻¹) := by simp only [mul_assoc]
      _ = g₂ := by rw [inv_mul_cancel, one_mul, mul_inv_cancel, mul_one]
  have hs := borelSign_eq_one_of_stabilizes_hpos hpos k O hg₂
    (mul_mem (inv_mem hb₂) hb₁) (mul_mem hu₁ (inv_mem hu₂)) hstab
  rw [borelSign_mul k O (inv_mem hb₂) hb₁, borelSign_inv_eq b₂ hb₂] at hs
  calc borelSign k O b₁
      = (borelSign k O b₂ ^ 2) * borelSign k O b₁ := by rw [borelSign_sq, one_mul]
    _ = borelSign k O b₂ * (borelSign k O b₂ * borelSign k O b₁) := by rw [sq, mul_assoc]
    _ = borelSign k O b₂ := by rw [hs, mul_one]

theorem cuspDiaBorelSign_sq {O : Type} [CommRing O] (p : ℕ) (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫) :
    (cuspDiaBorelSign (O := O) p k 𝔞 c) ^ 2 = 1 :=
  borelSign_sq k O _

theorem cuspDiaBorelSign_pow_eq {O : Type} [CommRing O] (p : ℕ) (n : ℕ) {𝔫 : (Ideal (𝓞 F))⁰}
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫) :
    (cuspDiaBorelSign (O := O) p 1 𝔞 c) ^ n = cuspDiaBorelSign (O := O) p (n : ℤ) 𝔞 c :=
  borelSign_pow_eq n _

theorem cuspDiaBorelSign_odd_eq {O : Type} [CommRing O] (p : ℕ) {k₁ k₂ : ℤ}
    (h₁ : ¬ Even k₁) (h₂ : ¬ Even k₂) {𝔫 : (Ideal (𝓞 F))⁰}
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫) :
    cuspDiaBorelSign (O := O) p k₁ 𝔞 c = cuspDiaBorelSign (O := O) p k₂ 𝔞 c :=
  borelSign_odd_eq h₁ h₂ O _

theorem map_cuspDiaBorelSign {O R' : Type} [CommRing O] [CommRing R'] (f : O →+* R')
    (p : ℕ) (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫) :
    f (cuspDiaBorelSign (O := O) p k 𝔞 c) = cuspDiaBorelSign (O := R') p k 𝔞 c :=
  map_borelSign f _

theorem cuspDiaBorelSign_eq_of_eq {O : Type} [CommRing O] {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    (hpos : HPosProp F p 𝔫) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫)
    {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫)
    (heq : c.1.out * scalarGL (primeToIdele 𝔫 𝔞) = diagEmb b * (cuspDiaAct p 𝔞 c).1.out * u) :
    cuspDiaBorelSign (O := O) p k 𝔞 c = borelSign k O b := by
  have hspec := (Quotient.exact (Quotient.out_eq (cuspDiaAct p 𝔞 c).1)).choose_spec
  obtain ⟨hb₀, u₀, hu₀, hgu₀⟩ := hspec
  have hmem : mkAdelicCusp 𝔫 (cuspDiaAct p 𝔞 c).1.out ∈ CuspPUnram p 𝔫 := by
    rw [mkAdelicCusp_out_eq]; exact (cuspDiaAct p 𝔞 c).2
  exact borelSign_eq_of_double_coset hpos k O hmem hb₀ hb hu₀ hu hgu₀ heq

theorem cuspDiaBorelSign_stab_eq {O : Type} [CommRing O] {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    (hpos : HPosProp F p 𝔫) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫)
    {g₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hg₀ : mkAdelicCusp 𝔫 g₀ = c.1)
    {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫)
    (hstab : g₀ * scalarGL (primeToIdele 𝔫 𝔞) = diagEmb b * g₀ * u) :
    cuspDiaAct p 𝔞 c = c ∧ cuspDiaBorelSign (O := O) p k 𝔞 c = borelSign k O b := by
  obtain ⟨b₀, hb₀, u₀, hu₀, hout⟩ :=
    Quotient.exact (hg₀.trans (mkAdelicCusp_out_eq c).symm)
  let b' : GL (Fin 2) F := b₀ * b * b₀⁻¹
  let u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := u₀⁻¹ * u * u₀
  have hb' : b' ∈ BorelPlus F := mul_mem (mul_mem hb₀ hb) (inv_mem hb₀)
  have hu' : u' ∈ K1 𝔫 := mul_mem (mul_mem (inv_mem hu₀) hu) hu₀
  have heq_out : c.1.out * scalarGL (primeToIdele 𝔫 𝔞) = diagEmb b' * c.1.out * u' := by
    calc c.1.out * scalarGL (primeToIdele 𝔫 𝔞)
        = diagEmb b₀ * g₀ * u₀ * scalarGL (primeToIdele 𝔫 𝔞) := by rw [hout]
      _ = diagEmb b₀ * g₀ * (u₀ * scalarGL (primeToIdele 𝔫 𝔞)) := by simp only [mul_assoc]
      _ = diagEmb b₀ * g₀ * (scalarGL (primeToIdele 𝔫 𝔞) * u₀) := by rw [scalarGL_comm_gl]
      _ = diagEmb b₀ * (g₀ * scalarGL (primeToIdele 𝔫 𝔞)) * u₀ := by simp only [mul_assoc]
      _ = diagEmb b₀ * (diagEmb b * g₀ * u) * u₀ := by rw [hstab]
      _ = diagEmb b' * (diagEmb b₀ * g₀ * u₀) * u' := by
            dsimp only [b', u']
            simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
      _ = diagEmb b' * c.1.out * u' := by rw [← hout]
  have hact : cuspDiaAct p 𝔞 c = c := by
    apply Subtype.ext
    change mkAdelicCusp 𝔫 (c.1.out * scalarGL (primeToIdele 𝔫 𝔞)) = c.1
    exact (Quotient.sound (s := adelicCuspSetoid F 𝔫) ⟨b', hb', u', hu', heq_out⟩).symm.trans
      (mkAdelicCusp_out_eq c)
  refine ⟨hact, ?_⟩
  have heq' : c.1.out * scalarGL (primeToIdele 𝔫 𝔞) =
      diagEmb b' * (cuspDiaAct p 𝔞 c).1.out * u' := by
    rw [hact]; exact heq_out
  rw [cuspDiaBorelSign_eq_of_eq k hpos 𝔞 c hb' hu' heq']
  dsimp only [b']
  rw [borelSign_mul k O (mul_mem hb₀ hb) (inv_mem hb₀),
    borelSign_mul k O hb₀ hb, borelSign_inv_eq b₀ hb₀,
    mul_right_comm, ← sq, borelSign_sq, one_mul]

/-- Chosen ray-class Borel sign `cuspDiaRaySign p k d c : O` (independent of choice under
`HPosProp F p 𝔫`). -/
def cuspDiaRaySign {O : Type} [CommRing O] (p : ℕ) (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    (d : NarrowRayClassGroup 𝔫) (c : CuspPUnramFin p 𝔫) : O :=
  cuspDiaBorelSign (O := O) p k (rayClassMk_surjective (narrowRayModulus 𝔫) d).choose c

theorem cuspDiaRaySign_sq {O : Type} [CommRing O] (p : ℕ) (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    (d : NarrowRayClassGroup 𝔫) (c : CuspPUnramFin p 𝔫) :
    (cuspDiaRaySign (O := O) p k d c) ^ 2 = 1 :=
  cuspDiaBorelSign_sq p k _ c

theorem cuspDiaRaySign_pow_eq {O : Type} [CommRing O] (p : ℕ) (n : ℕ) {𝔫 : (Ideal (𝓞 F))⁰}
    (d : NarrowRayClassGroup 𝔫) (c : CuspPUnramFin p 𝔫) :
    (cuspDiaRaySign (O := O) p 1 d c) ^ n = cuspDiaRaySign (O := O) p (n : ℤ) d c :=
  cuspDiaBorelSign_pow_eq p n _ c

theorem cuspDiaRaySign_odd_eq {O : Type} [CommRing O] (p : ℕ) {k₁ k₂ : ℤ}
    (h₁ : ¬ Even k₁) (h₂ : ¬ Even k₂) {𝔫 : (Ideal (𝓞 F))⁰}
    (d : NarrowRayClassGroup 𝔫) (c : CuspPUnramFin p 𝔫) :
    cuspDiaRaySign (O := O) p k₁ d c = cuspDiaRaySign (O := O) p k₂ d c :=
  cuspDiaBorelSign_odd_eq p h₁ h₂ _ c

theorem map_cuspDiaRaySign {O R' : Type} [CommRing O] [CommRing R'] (f : O →+* R')
    (p : ℕ) (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    (d : NarrowRayClassGroup 𝔫) (c : CuspPUnramFin p 𝔫) :
    f (cuspDiaRaySign (O := O) p k d c) = cuspDiaRaySign (O := R') p k d c :=
  map_cuspDiaBorelSign f p k _ c

/-- `cuspDiaRaySign` viewed as a unit of `O` (its own inverse). -/
def cuspDiaRaySignUnit {O : Type} [CommRing O] (p : ℕ) (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    (d : NarrowRayClassGroup 𝔫) (c : CuspPUnramFin p 𝔫) : Oˣ where
  val := cuspDiaRaySign (O := O) p k d c
  inv := cuspDiaRaySign (O := O) p k d c
  val_inv := by rw [← sq]; exact cuspDiaRaySign_sq p k d c
  inv_val := by rw [← sq]; exact cuspDiaRaySign_sq p k d c

end GeneralSign

section TotallyRealCocycle

variable {F : Type} [Field F] [NumberField F]

private def cuspOneFn (O : Type) [CommRing O] {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    (hpos : HPosProp F p 𝔫) : C_pkSpace p k 𝔫 O :=
  (C_pkSpace_equiv_cuspPUnram_pi (p := p) (k₀ := k.natAbs) (𝔫 := 𝔫) (R := O)
    (Or.inr (Or.inr hpos))
    (show Even (k - (k.natAbs : ℤ)) by
      rcases Int.natAbs_eq k with h | h
      · exact ⟨0, by omega⟩
      · exact ⟨k, by omega⟩)).symm (fun _ ↦ (1 : O))

private lemma cuspOneFn_out (O : Type) [CommRing O] {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    (hpos : HPosProp F p 𝔫) (c : CuspPUnramFin p 𝔫) :
    (cuspOneFn O k hpos).1 c.1.out = 1 := by
  let e := C_pkSpace_equiv_cuspPUnram_pi (p := p) (k₀ := k.natAbs) (𝔫 := 𝔫) (R := O)
    (Or.inr (Or.inr hpos))
    (show Even (k - (k.natAbs : ℤ)) by
      rcases Int.natAbs_eq k with h | h
      · exact ⟨0, by omega⟩
      · exact ⟨k, by omega⟩)
  exact congrFun (e.apply_symm_apply (fun _ ↦ (1 : O))) c

private lemma cuspDiaBorelSign_eq_diamondCuspAction {O : Type} [CommRing O] {p : ℕ} (k : ℤ)
    {𝔫 : (Ideal (𝓞 F))⁰} (hpos : HPosProp F p 𝔫)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫) :
    cuspDiaBorelSign (O := O) p k 𝔞 c =
      (diamondCuspAction p k 𝔫 O (rayClassMk (narrowRayModulus 𝔫) 𝔞) (cuspOneFn O k hpos)).1
        c.1.out := by
  rw [cuspDia_eval_out k 𝔞 c (cuspOneFn O k hpos), cuspOneFn_out, mul_one]

theorem cuspDiaBorelSign_eq_of_rayClassMk_eq {O : Type} [CommRing O] {p : ℕ} (k : ℤ)
    {𝔫 : (Ideal (𝓞 F))⁰} (hpos : HPosProp F p 𝔫)
    {𝔞₁ 𝔞₂ : idealsPrimeTo (narrowRayModulus 𝔫)}
    (heq : rayClassMk (narrowRayModulus 𝔫) 𝔞₁ = rayClassMk (narrowRayModulus 𝔫) 𝔞₂)
    (c : CuspPUnramFin p 𝔫) :
    cuspDiaBorelSign (O := O) p k 𝔞₁ c = cuspDiaBorelSign (O := O) p k 𝔞₂ c := by
  rw [cuspDiaBorelSign_eq_diamondCuspAction k hpos 𝔞₁ c,
    cuspDiaBorelSign_eq_diamondCuspAction k hpos 𝔞₂ c, heq]

theorem cuspDiaRaySign_rayClassMk {O : Type} [CommRing O] {p : ℕ} (k : ℤ)
    {𝔫 : (Ideal (𝓞 F))⁰} (hpos : HPosProp F p 𝔫)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫) :
    cuspDiaRaySign (O := O) p k (rayClassMk (narrowRayModulus 𝔫) 𝔞) c =
      cuspDiaBorelSign (O := O) p k 𝔞 c :=
  cuspDiaBorelSign_eq_of_rayClassMk_eq k hpos
    (rayClassMk_surjective (narrowRayModulus 𝔫) (rayClassMk (narrowRayModulus 𝔫) 𝔞)).choose_spec c

theorem cuspDiaRaySign_one {O : Type} [CommRing O] {p : ℕ} (k : ℤ)
    {𝔫 : (Ideal (𝓞 F))⁰} (hpos : HPosProp F p 𝔫) (c : CuspPUnramFin p 𝔫) :
    cuspDiaRaySign (O := O) p k 1 c = 1 := by
  dsimp only [cuspDiaRaySign]
  rw [cuspDiaBorelSign_eq_diamondCuspAction k hpos _ c,
    (rayClassMk_surjective (narrowRayModulus 𝔫) 1).choose_spec, map_one]
  exact cuspOneFn_out O k hpos c

theorem cuspDiaBorelSign_one {O : Type} [CommRing O] {p : ℕ} (k : ℤ)
    {𝔫 : (Ideal (𝓞 F))⁰} (hpos : HPosProp F p 𝔫) (c : CuspPUnramFin p 𝔫) :
    cuspDiaBorelSign (O := O) p k 1 c = 1 := by
  rw [← cuspDiaRaySign_rayClassMk k hpos 1 c, map_one, cuspDiaRaySign_one k hpos c]

theorem cuspDiaRaySign_mul {O : Type} [CommRing O] {p : ℕ} (k : ℤ)
    {𝔫 : (Ideal (𝓞 F))⁰} (hpos : HPosProp F p 𝔫)
    (d₁ d₂ : NarrowRayClassGroup 𝔫) (c : CuspPUnramFin p 𝔫) :
    cuspDiaRaySign (O := O) p k (d₁ * d₂) c =
      cuspDiaRaySign (O := O) p k d₂ c *
        cuspDiaRaySign (O := O) p k d₁ (cuspDiaRayAct p d₂ c) := by
  obtain ⟨𝔞₁, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) d₁
  obtain ⟨𝔞₂, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) d₂
  rw [← map_mul, cuspDiaRaySign_rayClassMk k hpos, cuspDiaRaySign_rayClassMk k hpos,
    cuspDiaRaySign_rayClassMk k hpos, cuspDiaRayAct_rayClassMk,
    cuspDiaBorelSign_eq_diamondCuspAction k hpos (𝔞₁ * 𝔞₂) c,
    map_mul, mul_comm (rayClassMk (narrowRayModulus 𝔫) 𝔞₁), map_mul]
  change (diamondCuspAction p k 𝔫 O (rayClassMk (narrowRayModulus 𝔫) 𝔞₂)
      (diamondCuspAction p k 𝔫 O (rayClassMk (narrowRayModulus 𝔫) 𝔞₁) (cuspOneFn O k hpos))).1
      c.1.out = _
  rw [cuspDia_eval_out k 𝔞₂ c, cuspDia_eval_out k 𝔞₁ (cuspDiaAct p 𝔞₂ c), cuspOneFn_out, mul_one]

theorem cuspDiaBorelSign_mul {O : Type} [CommRing O] {p : ℕ} (k : ℤ)
    {𝔫 : (Ideal (𝓞 F))⁰} (hpos : HPosProp F p 𝔫)
    (𝔞₁ 𝔞₂ : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫) :
    cuspDiaBorelSign (O := O) p k (𝔞₁ * 𝔞₂) c =
      cuspDiaBorelSign (O := O) p k 𝔞₂ c *
        cuspDiaBorelSign (O := O) p k 𝔞₁ (cuspDiaAct p 𝔞₂ c) := by
  rw [← cuspDiaRaySign_rayClassMk k hpos (𝔞₁ * 𝔞₂) c, map_mul,
    cuspDiaRaySign_mul k hpos, cuspDiaRaySign_rayClassMk k hpos,
    cuspDiaRaySign_rayClassMk k hpos, cuspDiaRayAct_rayClassMk]

theorem cuspDiaRaySign_inv {O : Type} [CommRing O] {p : ℕ} (k : ℤ)
    {𝔫 : (Ideal (𝓞 F))⁰} (hpos : HPosProp F p 𝔫)
    (d : NarrowRayClassGroup 𝔫) (c : CuspPUnramFin p 𝔫) :
    cuspDiaRaySign (O := O) p k d⁻¹ (cuspDiaRayAct p d c) =
      cuspDiaRaySign (O := O) p k d c := by
  have hm := cuspDiaRaySign_mul (O := O) k hpos d⁻¹ d c
  rw [inv_mul_cancel, cuspDiaRaySign_one k hpos] at hm
  calc cuspDiaRaySign (O := O) p k d⁻¹ (cuspDiaRayAct p d c)
      = (cuspDiaRaySign (O := O) p k d c ^ 2) *
          cuspDiaRaySign (O := O) p k d⁻¹ (cuspDiaRayAct p d c) := by
            rw [cuspDiaRaySign_sq, one_mul]
    _ = cuspDiaRaySign (O := O) p k d c *
          (cuspDiaRaySign (O := O) p k d c *
            cuspDiaRaySign (O := O) p k d⁻¹ (cuspDiaRayAct p d c)) := by
            rw [sq, mul_assoc]
    _ = cuspDiaRaySign (O := O) p k d c := by rw [← hm, mul_one]

/-- Orbit-step conjugation law matching `StabImage.trueCuspStepDiaProp_of_stabImage`:
for `c' = cuspDiaAct p 𝔞 c`, `q = ⟦c⟧`, and
`s = (cuspStepRay p c')⁻¹ * rayClassMk (narrowRayModulus 𝔫) 𝔞 * cuspStepRay p c`,
the diamond Borel sign factors into the two step signs times the stabilizer sign `s` at `q.out`. -/
theorem cuspDiaBorelSign_eq_step_mul_stab {O : Type} [CommRing O] {p : ℕ} (k : ℤ)
    {𝔫 : (Ideal (𝓞 F))⁰} (hpos : HPosProp F p 𝔫)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫) :
    let c' := cuspDiaAct p 𝔞 c
    let c₀ := Quotient.out (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫))
    let s := (cuspStepRay p c')⁻¹ * rayClassMk (narrowRayModulus 𝔫) 𝔞 * cuspStepRay p c
    cuspDiaBorelSign (O := O) p k 𝔞 c =
      cuspDiaRaySign (O := O) p k (cuspStepRay p c) c₀ *
        cuspDiaRaySign (O := O) p k s c₀ *
        cuspDiaRaySign (O := O) p k (cuspStepRay p c') c₀ := by
  intro c' c₀ s
  have hq : (⟦c'⟧ : Quotient (cuspDiaSetoid p 𝔫)) = ⟦c⟧ := cuspDiaAct_mk p 𝔞 c
  have hspec : cuspDiaRayAct p (cuspStepRay p c) c₀ = c := cuspStepRay_spec p c
  have hspec' : cuspDiaRayAct p (cuspStepRay p c') c₀ = c' := by
    have h1 := cuspStepRay_spec p c'
    rwa [hq] at h1
  have hs_fix : cuspDiaRayAct p s c₀ = c₀ := by
    dsimp only [s]
    rw [cuspDiaRayAct_mul, cuspDiaRayAct_mul, hspec, cuspDiaRayAct_rayClassMk]
    change cuspDiaRayAct p (cuspStepRay p c')⁻¹ c' = c₀
    conv_lhs => rhs; rw [← hspec']
    rw [cuspDiaRayAct_inv_cancel]
  have hmul_d : cuspStepRay p c' * s = rayClassMk (narrowRayModulus 𝔫) 𝔞 * cuspStepRay p c := by
    dsimp only [s]; group
  have hsign := congrArg (fun d ↦ cuspDiaRaySign (O := O) p k d c₀) hmul_d
  rw [cuspDiaRaySign_mul k hpos (cuspStepRay p c') s c₀, hs_fix,
    cuspDiaRaySign_mul k hpos (rayClassMk (narrowRayModulus 𝔫) 𝔞) (cuspStepRay p c) c₀, hspec,
    cuspDiaRaySign_rayClassMk k hpos] at hsign
  calc cuspDiaBorelSign (O := O) p k 𝔞 c
      = (cuspDiaRaySign (O := O) p k (cuspStepRay p c) c₀ ^ 2) *
          cuspDiaBorelSign (O := O) p k 𝔞 c := by rw [cuspDiaRaySign_sq, one_mul]
    _ = cuspDiaRaySign (O := O) p k (cuspStepRay p c) c₀ *
          (cuspDiaRaySign (O := O) p k (cuspStepRay p c) c₀ *
            cuspDiaBorelSign (O := O) p k 𝔞 c) := by rw [sq, mul_assoc]
    _ = cuspDiaRaySign (O := O) p k (cuspStepRay p c) c₀ *
          (cuspDiaRaySign (O := O) p k s c₀ *
            cuspDiaRaySign (O := O) p k (cuspStepRay p c') c₀) := by rw [← hsign]
    _ = _ := by rw [mul_assoc]

end TotallyRealCocycle

end Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
