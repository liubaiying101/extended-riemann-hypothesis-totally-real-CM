module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionApprox
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionApproxSL2
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.Setup
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1Act
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.MuLine
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitGroupInvariance
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# `p`-Part Rational Unit Idele and Orbit Adelic Decomposition (`K1ScaleIdele`)

Supporting arithmetic for the `(ZMod (pPartNorm p 𝔫))ˣ`-scaling action on `U'_{c₀, muLine}`:
1. `zmodUnitToQuot p 𝔫 : (ZMod (pPartNorm p 𝔫))ˣ →* (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ` and `zmodRep`;
2. `pPartZModIdele p 𝔫 a : 𝔸ᶠ[𝓞 F, F]ˣ` lifted from the integer `zmodRep p 𝔫 a`, ensuring
   `u - u⁻¹ ∈ completedIdeal F (2)` for ALL primes `p` (including ramified `p = 2`);
3. `orbitElem_adelic_decomp`: `diagEmb (orbitElem g q) * componentRep c₀ = componentRep c_q * u_j * (scalarGL s_j)⁻¹`
   with `u_j ∈ K1 𝔫`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section ScaleIdele

variable {F : Type} [Field F] [NumberField F]

/-- `Ideal.absNorm (pPartIdeal p 𝔫).1 = pPartNorm p 𝔫`. -/
theorem absNorm_pPartIdeal_eq_pPartNorm (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    Ideal.absNorm (pPartIdeal p 𝔫).1 = pPartNorm p 𝔫 := by
  have hfac := congrArg (fun x : (Ideal (𝓞 F))⁰ ↦ Ideal.absNorm x.1)
    (ideal_eq_primeToP_mul_pPart p 𝔫).1
  rw [Submonoid.coe_mul, map_mul] at hfac
  have hpr : Ideal.absNorm (primeToPPartIdeal p 𝔫).1 = primeToPNorm p 𝔫 :=
    (ideal_eq_primeToP_mul_pPart p 𝔫).2.2.symm
  have hmul : primeToPNorm p 𝔫 * Ideal.absNorm (pPartIdeal p 𝔫).1 =
      primeToPNorm p 𝔫 * pPartNorm p 𝔫 := by
    rw [← hpr, ← hfac, mul_comm, hpr, pPartNorm_mul_primeToPNorm]
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (primeToPNorm_ne_zero p 𝔫)) hmul

/-- Ring homomorphism `ZMod (pPartNorm p 𝔫) →+* 𝓞 F ⧸ (pPartIdeal p 𝔫).1`. -/
def zmodToQuot (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    ZMod (pPartNorm p 𝔫) →+* 𝓞 F ⧸ (pPartIdeal p 𝔫).1 :=
  let g : ℤ →+ 𝓞 F ⧸ (pPartIdeal p 𝔫).1 :=
    (Ideal.Quotient.mk (pPartIdeal p 𝔫).1).toAddMonoidHom.comp (Int.castAddHom (𝓞 F))
  let hg : g (pPartNorm p 𝔫) = 0 := by
    change Ideal.Quotient.mk (pPartIdeal p 𝔫).1 ((pPartNorm p 𝔫 : ℤ) : 𝓞 F) = 0
    rw [Int.cast_natCast, Ideal.Quotient.eq_zero_iff_mem, ← absNorm_pPartIdeal_eq_pPartNorm p 𝔫]
    exact Ideal.absNorm_mem _
  let f : ZMod (pPartNorm p 𝔫) →+ 𝓞 F ⧸ (pPartIdeal p 𝔫).1 := ZMod.lift (pPartNorm p 𝔫) ⟨g, hg⟩
  { toAddMonoidHom := f
    map_one' := by
      change f 1 = 1
      rw [← Int.cast_one (R := ZMod (pPartNorm p 𝔫))]
      dsimp only [f]; rw [ZMod.lift_coe]
      change Ideal.Quotient.mk (pPartIdeal p 𝔫).1 ((1 : ℤ) : 𝓞 F) = 1
      simp
    map_mul' := fun x y ↦ by
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
      obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
      change f ((a : ZMod (pPartNorm p 𝔫)) * b) = f a * f b
      rw [← Int.cast_mul]
      dsimp only [f]; rw [ZMod.lift_coe, ZMod.lift_coe, ZMod.lift_coe]
      change Ideal.Quotient.mk (pPartIdeal p 𝔫).1 ((a * b : ℤ) : 𝓞 F) =
        Ideal.Quotient.mk (pPartIdeal p 𝔫).1 (a : 𝓞 F) *
          Ideal.Quotient.mk (pPartIdeal p 𝔫).1 (b : 𝓞 F)
      simp [map_mul] }

@[simp]
lemma zmodToQuot_natCast (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) (n : ℕ) :
    zmodToQuot p 𝔫 (n : ZMod (pPartNorm p 𝔫)) = Ideal.Quotient.mk (pPartIdeal p 𝔫).1 (n : 𝓞 F) := by
  rw [map_natCast]; simp

/-- Group homomorphism `(ZMod (pPartNorm p 𝔫))ˣ →* (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ`. -/
def zmodUnitToQuot (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    (ZMod (pPartNorm p 𝔫))ˣ →* (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ :=
  Units.map (zmodToQuot p 𝔫).toMonoidHom

/-- Natural-number representative of `a : (ZMod (pPartNorm p 𝔫))ˣ`, always coprime to `p`. -/
def zmodRep (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (a : (ZMod (pPartNorm p 𝔫))ˣ) : ℕ :=
  if pPartNorm p 𝔫 = 1 then 1 else (a : ZMod (pPartNorm p 𝔫)).val

lemma zmodRep_cast (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (a : (ZMod (pPartNorm p 𝔫))ˣ) :
    (zmodRep p 𝔫 a : ZMod (pPartNorm p 𝔫)) = (a : ZMod (pPartNorm p 𝔫)) := by
  unfold zmodRep
  split_ifs with h1
  · have : Subsingleton (ZMod (pPartNorm p 𝔫)) := by rw [h1]; infer_instance
    exact Subsingleton.elim _ _
  · exact ZMod.natCast_zmod_val _

lemma zmodRep_coprime_p (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (a : (ZMod (pPartNorm p 𝔫))ˣ) : Nat.Coprime (zmodRep p 𝔫 a) p := by
  unfold zmodRep
  split_ifs with h1
  · exact Nat.coprime_one_left p
  · have hcop : Nat.Coprime (a : ZMod (pPartNorm p 𝔫)).val (pPartNorm p 𝔫) :=
      (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact a.isUnit)
    have hpdvd : p ∣ pPartNorm p 𝔫 := by
      dsimp only [pPartNorm] at h1 ⊢
      exact dvd_pow_self p fun h0 ↦ h1 (by rw [h0, pow_zero])
    exact hcop.coprime_dvd_right hpdvd

lemma zmodRep_sub_crtRep_mem_pPart (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (a : (ZMod (pPartNorm p 𝔫))ˣ) :
    (zmodRep p 𝔫 a : 𝓞 F) - crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a) ∈ (pPartIdeal p 𝔫).1 := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, crtRep_mk, sub_eq_zero]
  change Ideal.Quotient.mk (pPartIdeal p 𝔫).1 (zmodRep p 𝔫 a : 𝓞 F) =
    zmodToQuot p 𝔫 (a : ZMod (pPartNorm p 𝔫))
  rw [← zmodRep_cast p 𝔫 a, zmodToQuot_natCast]

lemma zmodIdele_local_val (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (a : (ZMod (pPartNorm p 𝔫))ˣ) (v : HeightOneSpectrum (𝓞 F)) :
    Valued.v (if v ∈ (narrowRayModulus (pPartIdeal p 𝔫)).support then
      algebraMap (𝓞 F) (v.adicCompletion F) (zmodRep p 𝔫 a : 𝓞 F) else 1) = 1 := by
  by_cases hv : v ∈ (narrowRayModulus (pPartIdeal p 𝔫)).support
  · simp only [hv, ↓reduceIte]
    have hnot : (zmodRep p 𝔫 a : 𝓞 F) ∉ v.asIdeal := fun hmem ↦
      nat_not_mem_prime_of_coprime p (zmodRep p 𝔫 a) (zmodRep_coprime_p p 𝔫 a)
        (mem_primeIdeal_of_mem_support_pPart p 𝔫 hv)
        (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)))
    have hunit : IsUnit (algebraMap (𝓞 F) (v.adicCompletionIntegers F) (zmodRep p 𝔫 a : 𝓞 F)) :=
      (v.isUnit_algebraMap_adicCompletionIntegers_iff (K := F) _).mpr hnot
    let u_inv : v.adicCompletionIntegers F :=
      ((hunit.unit⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F)
    have hle : Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) (zmodRep p 𝔫 a : 𝓞 F)) ≤ 1 :=
      (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp hunit.unit.1.2
    have hle_inv : Valued.v (u_inv : v.adicCompletion F) ≤ 1 :=
      (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp u_inv.2
    have hprod : Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) (zmodRep p 𝔫 a : 𝓞 F)) *
        Valued.v (u_inv : v.adicCompletion F) = 1 := by
      rw [← map_mul]
      have heq : algebraMap (𝓞 F) (v.adicCompletion F) (zmodRep p 𝔫 a : 𝓞 F) *
          (u_inv : v.adicCompletion F) = 1 := by
        change (((hunit.unit : v.adicCompletionIntegers F) * u_inv :
          v.adicCompletionIntegers F) : v.adicCompletion F) = 1
        simp [u_inv]
      rw [heq, map_one]
    by_contra hne
    exact ((mul_le_of_le_one_right zero_le hle_inv).trans_lt (lt_of_le_of_ne hle hne)).ne hprod
  · simp [hv]

/-- Finite idele equal to `(zmodRep p 𝔫 a : 𝓞 F)` at primes dividing `(pPartIdeal p 𝔫).1` and `1`
elsewhere. Using a rational integer guarantees `u - u⁻¹ ∈ 2 · 𝓞_v` even for ramified `p = 2`. -/
def pPartZModIdele (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (a : (ZMod (pPartNorm p 𝔫))ˣ) : 𝔸ᶠ[𝓞 F, F]ˣ :=
  let S := (narrowRayModulus (pPartIdeal p 𝔫)).support
  let f : (v : HeightOneSpectrum (𝓞 F)) → v.adicCompletion F :=
    fun v ↦ if v ∈ S then algebraMap (𝓞 F) (v.adicCompletion F) (zmodRep p 𝔫 a : 𝓞 F) else 1
  have hint : ∀ᶠ v in Filter.cofinite, f v ∈ v.adicCompletionIntegers F :=
    Filter.Eventually.of_forall fun v ↦ by
      by_cases hv : v ∈ S
      · simp only [f, hv, ↓reduceIte]
        exact mem_integralAdeles.mp ((integralAdeles (𝓞 F) F).algebraMap_mem (zmodRep p 𝔫 a : 𝓞 F)) v
      · simp [f, hv, one_mem]
  let x : 𝔸ᶠ[𝓞 F, F] := ⟨f, hint⟩
  have hx_val (v : HeightOneSpectrum (𝓞 F)) : Valued.v (f v) = 1 := zmodIdele_local_val p 𝔫 a v
  have hunit : IsUnit x := FiniteAdeleRing.isUnit_iff.mpr
    ⟨fun v h0 ↦ by have := hx_val v; change Valued.v (x v) = 1 at this; rw [h0, map_zero] at this; exact zero_ne_one this,
     Filter.Eventually.of_forall hx_val⟩
  hunit.unit

lemma pPartZModIdele_mem_integralUnits (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (a : (ZMod (pPartNorm p 𝔫))ˣ) : pPartZModIdele p 𝔫 a ∈ integralUnits (𝓞 F) F := by
  rw [mem_integralUnits_iff_val_mem_and_inv_mem, mem_integralAdeles, mem_integralAdeles]
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
  · change (if v ∈ (narrowRayModulus (pPartIdeal p 𝔫)).support then
      algebraMap (𝓞 F) (v.adicCompletion F) (zmodRep p 𝔫 a : 𝓞 F) else 1) ∈ v.adicCompletionIntegers F
    by_cases hv : v ∈ (narrowRayModulus (pPartIdeal p 𝔫)).support
    · simp only [hv, ↓reduceIte]
      exact mem_integralAdeles.mp ((integralAdeles (𝓞 F) F).algebraMap_mem (zmodRep p 𝔫 a : 𝓞 F)) v
    · simp [hv, one_mem]
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers, valued_coe_units_inv_apply]
    have hx : Valued.v ((pPartZModIdele p 𝔫 a : 𝔸ᶠ[𝓞 F, F]) v) = 1 := zmodIdele_local_val p 𝔫 a v
    rw [hx, inv_one]

lemma pPartZModIdele_sub_rep_mem_completed (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (a : (ZMod (pPartNorm p 𝔫))ˣ) :
    (⟨(pPartZModIdele p 𝔫 a : 𝔸ᶠ[𝓞 F, F]),
        (mem_integralUnits_iff_val_mem_and_inv_mem.mp (pPartZModIdele_mem_integralUnits p 𝔫 a)).1⟩ -
      algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (zmodRep p 𝔫 a : 𝓞 F) :
      integralAdeles (𝓞 F) F) ∈ completedIdeal F (pPartIdeal p 𝔫).1 := by
  have hP0 : (pPartIdeal p 𝔫).1 ≠ ⊥ := by
    simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (pPartIdeal p 𝔫).2
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hP0]
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F (pPartIdeal p 𝔫))
  rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]
  intro v; rw [FiniteAdeleRing.mul_apply]
  by_cases hv : v ∈ (narrowRayModulus (pPartIdeal p 𝔫)).support
  · have hzero : ((pPartZModIdele p 𝔫 a : 𝔸ᶠ[𝓞 F, F]) -
        algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (zmodRep p 𝔫 a : 𝓞 F)) v = 0 := by
      change (if v ∈ _ then algebraMap (𝓞 F) (v.adicCompletion F) (zmodRep p 𝔫 a : 𝓞 F) else 1) -
          algebraMap (𝓞 F) (v.adicCompletion F) (zmodRep p 𝔫 a : 𝓞 F) = 0
      simp [hv]
    change (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) *
        (((pPartZModIdele p 𝔫 a : 𝔸ᶠ[𝓞 F, F]) -
          algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (zmodRep p 𝔫 a : 𝓞 F)) v) ∈ v.adicCompletionIntegers F
    rw [hzero, mul_zero]; exact zero_mem _
  · have hdvd : ¬ v.asIdeal ∣ (pPartIdeal p 𝔫).1 := fun h ↦
      hv ((Modulus.mem_support_iff (narrowRayModulus (pPartIdeal p 𝔫)) v).mpr h)
    have hord : adicOrd t v = 0 := by
      rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0]
      exact (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero (pPartIdeal p 𝔫).2)).mpr hdvd
    have htv : Valued.v (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) ≤ 1 := by
      rw [valued_coe_units_inv_apply, adicOrd_eq_zero_iff.mp hord, inv_one]
    exact mul_mem ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr htv)
      (mem_integralAdeles.mp (sub_mem
        (mem_integralUnits_iff_val_mem_and_inv_mem.mp (pPartZModIdele_mem_integralUnits p 𝔫 a)).1
        ((integralAdeles (𝓞 F) F).algebraMap_mem _)) v)

lemma pPartZModIdele_sub_one_mem_completed_of_disjoint (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (a : (ZMod (pPartNorm p 𝔫))ˣ) {I : (Ideal (𝓞 F))⁰}
    (hdisj : ∀ v ∈ (narrowRayModulus (pPartIdeal p 𝔫)).support, ¬ v.asIdeal ∣ I.1) :
    (⟨(pPartZModIdele p 𝔫 a : 𝔸ᶠ[𝓞 F, F]),
        (mem_integralUnits_iff_val_mem_and_inv_mem.mp (pPartZModIdele_mem_integralUnits p 𝔫 a)).1⟩ -
      1 : integralAdeles (𝓞 F) F) ∈ completedIdeal F I.1 := by
  have hI0 : I.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero I.2
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hI0]
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F I)
  rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]
  intro v; rw [FiniteAdeleRing.mul_apply]
  by_cases hv : v.asIdeal ∣ I.1
  · have hv_not : v ∉ (narrowRayModulus (pPartIdeal p 𝔫)).support := fun hmem ↦ hdisj v hmem hv
    have h1 : (pPartZModIdele p 𝔫 a : 𝔸ᶠ[𝓞 F, F]) v = 1 := by
      change (if v ∈ _ then algebraMap (𝓞 F) (v.adicCompletion F) (zmodRep p 𝔫 a : 𝓞 F) else 1) = 1
      simp [hv_not]
    change (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) *
        (((pPartZModIdele p 𝔫 a : 𝔸ᶠ[𝓞 F, F]) - 1) v) ∈ v.adicCompletionIntegers F
    rw [FiniteAdeleRing.sub_apply, h1, FiniteAdeleRing.one_apply, sub_self, mul_zero]
    exact zero_mem _
  · have hord : adicOrd t v = 0 := by
      rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0]
      exact (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero I.2)).mpr hv
    have htv : Valued.v (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) ≤ 1 := by
      rw [valued_coe_units_inv_apply, adicOrd_eq_zero_iff.mp hord, inv_one]
    exact mul_mem ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr htv)
      (mem_integralAdeles.mp (sub_mem
        (mem_integralUnits_iff_val_mem_and_inv_mem.mp (pPartZModIdele_mem_integralUnits p 𝔫 a)).1
        (one_mem _)) v)

/-- For ALL primes `p` (including ramified `p = 2`), `u - u⁻¹ ∈ completedIdeal F (2)`. -/
lemma pPartZModIdele_sub_inv_mem_completed_two (p : ℕ) [hp : Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (a : (ZMod (pPartNorm p 𝔫))ˣ) :
    let u := pPartZModIdele p 𝔫 a
    let hu := (mem_integralUnits_iff_val_mem_and_inv_mem.mp (pPartZModIdele_mem_integralUnits p 𝔫 a)).1
    let hu' := (mem_integralUnits_iff_val_mem_and_inv_mem.mp (pPartZModIdele_mem_integralUnits p 𝔫 a)).2
    (⟨(u : 𝔸ᶠ[𝓞 F, F]), hu⟩ - ⟨((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]), hu'⟩ :
      integralAdeles (𝓞 F) F) ∈ completedIdeal F (natIdeal F two_ne_zero).1 := by
  intro u hu hu'
  by_cases hp2 : p = 2
  · have hodd : Odd (zmodRep p 𝔫 a) := by
      set n := zmodRep p 𝔫 a
      have hcop : Nat.Coprime n 2 := hp2 ▸ zmodRep_coprime_p p 𝔫 a
      have hndvd : ¬ 2 ∣ n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop.symm
      exact Nat.odd_iff.mpr (by omega)
    obtain ⟨k, hk⟩ := hodd
    have h2 : (zmodRep p 𝔫 a : 𝓞 F) ^ 2 - 1 ∈ (natIdeal F two_ne_zero).1 := by
      have heq : (zmodRep p 𝔫 a : 𝓞 F) ^ 2 - 1 = (2 : 𝓞 F) * (2 * (k : 𝓞 F) ^ 2 + 2 * (k : 𝓞 F)) := by
        rw [hk]; push_cast; ring
      rw [heq]; dsimp [natIdeal]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    have h20 : (natIdeal F two_ne_zero).1 ≠ ⊥ := by
      simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (natIdeal F two_ne_zero).2
    rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h20]
    obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F (natIdeal F two_ne_zero))
    rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]
    intro v; rw [FiniteAdeleRing.mul_apply]
    by_cases hv : v ∈ (narrowRayModulus (pPartIdeal p 𝔫)).support
    · have huv : (u : 𝔸ᶠ[𝓞 F, F]) v = algebraMap (𝓞 F) (v.adicCompletion F) (zmodRep p 𝔫 a : 𝓞 F) := by
        change (if v ∈ _ then algebraMap (𝓞 F) (v.adicCompletion F) (zmodRep p 𝔫 a : 𝓞 F) else 1) = _
        simp [hv]
      have hprod : ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v * (u : 𝔸ᶠ[𝓞 F, F]) v = 1 := by
        rw [← FiniteAdeleRing.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          FiniteAdeleRing.one_apply]
      have hfac : ((u : 𝔸ᶠ[𝓞 F, F]) - ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) v =
          ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v *
            algebraMap (𝓞 F) (v.adicCompletion F) ((zmodRep p 𝔫 a : 𝓞 F) ^ 2 - 1) := by
        rw [FiniteAdeleRing.sub_apply, map_sub, map_pow, map_one, ← huv, mul_sub, mul_one,
          sq, ← mul_assoc, hprod, one_mul]
      change (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) *
          (((u : 𝔸ᶠ[𝓞 F, F]) - ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) v) ∈ v.adicCompletionIntegers F
      rw [hfac, mul_left_comm]
      have hmem2 := mem_integralAdeles.mp ((mem_finiteAdelicIdeal_iff t ht).mp
        ((coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h20
          (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) _)).mpr
          ((algebraMap_mem_completedIdeal_iff (K := F) h20).mpr h2))) v
      exact mul_mem (mem_integralAdeles.mp hu' v) (by simpa [FiniteAdeleRing.mul_apply] using hmem2)
    · have huv : (u : 𝔸ᶠ[𝓞 F, F]) v = 1 := by
        change (if v ∈ _ then algebraMap (𝓞 F) (v.adicCompletion F) (zmodRep p 𝔫 a : 𝓞 F) else 1) = 1
        simp [hv]
      have huv' : ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = 1 := by
        have h1 : ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v * (u : 𝔸ᶠ[𝓞 F, F]) v = 1 := by
          rw [← FiniteAdeleRing.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            FiniteAdeleRing.one_apply]
        rwa [huv, mul_one] at h1
      change (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) *
          (((u : 𝔸ᶠ[𝓞 F, F]) - ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) v) ∈ v.adicCompletionIntegers F
      rw [FiniteAdeleRing.sub_apply, huv, huv', sub_self, mul_zero]; exact zero_mem _
  · have hcop2 : Nat.Coprime 2 p := (hp.out.coprime_iff_not_dvd.mpr fun h ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)).symm
    have hdisj : ∀ v ∈ (narrowRayModulus (pPartIdeal p 𝔫)).support,
        ¬ v.asIdeal ∣ (natIdeal F two_ne_zero).1 := fun v hv hdvd ↦
      nat_not_mem_prime_of_coprime p 2 hcop2 (mem_primeIdeal_of_mem_support_pPart p 𝔫 hv) hdvd
    have hu1 := pPartZModIdele_sub_one_mem_completed_of_disjoint p 𝔫 a hdisj
    have hfac : (⟨(u : 𝔸ᶠ[𝓞 F, F]), hu⟩ - ⟨((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]), hu'⟩ :
        integralAdeles (𝓞 F) F) =
        (⟨(u : 𝔸ᶠ[𝓞 F, F]), hu⟩ - 1) +
          ⟨((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]), hu'⟩ * (⟨(u : 𝔸ᶠ[𝓞 F, F]), hu⟩ - 1) := by
      refine Subtype.ext ?_
      change (u : 𝔸ᶠ[𝓞 F, F]) - ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) =
        ((u : 𝔸ᶠ[𝓞 F, F]) - 1) + ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * ((u : 𝔸ᶠ[𝓞 F, F]) - 1)
      rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; ring
    rw [hfac]
    exact Ideal.add_mem _ hu1 (Ideal.mul_mem_left _ _ hu1)

/-- Adelic decomposition of `orbitElem M 𝔫 c₀ g q`:
`diagEmb (orbitElem g q) * componentRep c₀ = componentRep c_q * u_j * (scalarGL s_j)⁻¹` with `u_j ∈ K1 𝔫`. -/
theorem orbitElem_adelic_decomp [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (g : OrbitG0 M 𝔫 c₀) (q : OrbitQ 𝔫) :
    ∃ (u_j : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (s_j : 𝔸ᶠ[𝓞 F, F]ˣ),
      u_j ∈ K1 𝔫 ∧
      diagEmb (orbitElem M 𝔫 c₀ g q) * componentRep P c₀ =
        componentRep P (orbitClass 𝔫 c₀ q) * u_j * (scalarGL s_j)⁻¹ := by
  obtain ⟨-, 𝔞_q, u_q, hu_q, -, heq_q⟩ := orbitRep_spec P 𝔫 c₀ q
  obtain ⟨-, 𝔞_g, u_g, hu_g, heq_g⟩ := (orbitG0Rep M 𝔫 c₀ g).2
  let ρ := orbitRep P 𝔫 c₀ q
  let γ_g : GL (Fin 2) F := orbitG0Rep M 𝔫 c₀ g
  let s_q := primeToIdele 𝔫 𝔞_q
  let s_g := primeToIdele 𝔫 𝔞_g
  refine ⟨u_q * u_g, s_g * s_q, (K1 𝔫).mul_mem hu_q hu_g, ?_⟩
  have h1 : componentRep P c₀ * scalarGL (s_g * s_q) =
      diagEmb (orbitElem M 𝔫 c₀ g q)⁻¹ * componentRep P (orbitClass 𝔫 c₀ q) * (u_q * u_g) := by
    calc componentRep P c₀ * scalarGL (s_g * s_q)
        = (componentRep P c₀ * scalarGL s_g) * scalarGL s_q := by rw [map_mul, mul_assoc]
      _ = (diagEmb γ_g⁻¹ * componentRep P c₀ * u_g) * scalarGL s_q := by rw [heq_g]
      _ = diagEmb γ_g⁻¹ * ((componentRep P c₀ * scalarGL s_q) * u_g) := by
          simp only [mul_assoc]; rw [scalarGL_comm s_q u_g]
      _ = diagEmb γ_g⁻¹ * (diagEmb ρ⁻¹ * componentRep P (orbitClass 𝔫 c₀ q) * u_q * u_g) := by
          rw [heq_q]
      _ = diagEmb (orbitElem M 𝔫 c₀ g q)⁻¹ * componentRep P (orbitClass 𝔫 c₀ q) * (u_q * u_g) := by
          simp only [orbitElem, mul_inv_rev, map_mul, mul_assoc, ρ, γ_g]
  have h2 := congrArg (fun z ↦ diagEmb (orbitElem M 𝔫 c₀ g q) * z * (scalarGL (s_g * s_q))⁻¹) h1
  have hL : diagEmb (orbitElem M 𝔫 c₀ g q) * (componentRep P c₀ * scalarGL (s_g * s_q)) *
      (scalarGL (s_g * s_q))⁻¹ = diagEmb (orbitElem M 𝔫 c₀ g q) * componentRep P c₀ := by
    simp [mul_assoc]
  have hR : diagEmb (orbitElem M 𝔫 c₀ g q) * (diagEmb (orbitElem M 𝔫 c₀ g q)⁻¹ *
      componentRep P (orbitClass 𝔫 c₀ q) * (u_q * u_g)) * (scalarGL (s_g * s_q))⁻¹ =
      componentRep P (orbitClass 𝔫 c₀ q) * (u_q * u_g) * (scalarGL (s_g * s_q))⁻¹ := by
    simp only [← mul_assoc]; rw [← map_mul diagEmb, mul_inv_cancel, map_one, one_mul]
  rw [← hL, h2, hR]

/-- Per-class odd level modulus `M_odd c` for `M.X c`. -/
def orbitMOdd [NumberField.IsTotallyReal F] {P : PolarizationData F} {p m_aux : ℕ}
    [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) : ℕ :=
  (M.r c ^ M.i c * (M.r c * M.r c * 1)) * polDegree (P.t c) (M.e c)

lemma orbitMOdd_ne_zero [NumberField.IsTotallyReal F] {P : PolarizationData F} {p m_aux : ℕ}
    [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    orbitMOdd M c ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (M.hr c).pos.ne') (by simp [(M.hr c).pos.ne']))
    (odd_polDegree_of_isOddPolChoice (M.he c)).pos.ne'

lemma orbitMOdd_coprime_p [NumberField.IsTotallyReal F] {P : PolarizationData F} {p m_aux : ℕ}
    [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    Nat.Coprime (orbitMOdd M c) p := by
  let L_lev := M.r c ^ M.i c * (M.r c * M.r c * 1)
  have hL0 : L_lev ≠ 0 := mul_ne_zero (pow_ne_zero _ (M.hr c).pos.ne') (by simp [(M.hr c).pos.ne'])
  have hM_dvd : orbitMOdd M c ∣ M.M_glob := by
    have hcard := M.hM_dvd_lev c
    have hsq := card_rmLevelIndex (P.t c) (M.he c) hL0
    have h1 : orbitMOdd M c ∣ L_lev ^ Module.finrank ℚ F * polDegree (P.t c) (M.e c) :=
      mul_dvd_mul_right (dvd_pow_self _ Module.finrank_pos.ne') _
    exact (h1.trans (dvd_pow_self _ two_ne_zero)).trans (hsq ▸ hcard)
  exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun h ↦ M.hpM (h.trans hM_dvd)).symm

end ScaleIdele

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
