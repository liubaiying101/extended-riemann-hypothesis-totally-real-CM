module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.LocalCompletionComparison
public import Lib.HilbertModularForms.Silliman.ConstTerm.FlatBaseChangeRPrime
public import Lib.HilbertModularForms.Silliman.ConstTerm.LocalUnramifiedPrimRoot
import Lib.HilbertModularForms.Silliman.ConstTerm.ExtRingReduced
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Coherent.Basic

/-!
# Unramified `O_unr` Trace Structure

Equips `S.OUnr` (from `LocalCompletionSetup N D p hpD` with `Nat.Coprime N p`,
`[NeZero N]`) with a canonical `UnramifiedPadicExt p` whose `.O'` is definitionally `S.OUnr`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing NumberField Polynomial
open TauCeti.GlobalNumberFields
open Lib.BrumerStark Lib.HilbertModularForms.Geometry.DelignePappas
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section LocalUnramifiedCompletion

private lemma ringHom_eq_of_isHausdorff_padicInt {p : ℕ} [Fact p.Prime] {A : Type*}
    [CommRing A] (I : Ideal A) (hp : (p : A) ∈ I) [IsHausdorff I A] (f g : ℤ_[p] →+* A) :
    f = g := by
  ext z
  refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ ?_
  rw [SModEq.sub_mem]
  let r : ℤ := (PadicInt.toZModPow n z).cast
  have hmem : z - (r : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_intCast, ZMod.intCast_cast,
      ZMod.cast_id, sub_self]
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hmem
  have hsub : f z - g z = (p : A) ^ n * (f w - g w) := by
    have hz : z = (r : ℤ_[p]) + (p : ℤ_[p]) ^ n * w := eq_add_of_sub_eq' hw
    rw [hz, map_add, map_add, map_intCast, map_intCast, map_mul, map_mul, map_pow, map_pow,
      map_natCast, map_natCast]
    ring
  rw [hsub]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hp n) trivial

private lemma exists_primitiveRoot_cyclotomicIntegers (N : ℕ) [NeZero N] :
    ∃ ζO : (𝓞 (CyclotomicField N ℚ))ˣ,
      IsPrimitiveRoot ((ζO : 𝓞 (CyclotomicField N ℚ)) : CyclotomicField N ℚ) N := by
  let K := CyclotomicField N ℚ
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have : NeZero (N : ℚ) := ⟨Nat.cast_ne_zero.mpr hNpos.ne'⟩
  have : IsCyclotomicExtension {N} ℚ K := CyclotomicField.isCyclotomicExtension N ℚ
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ K (Set.mem_singleton N) hNpos.ne'
  let ζint : 𝓞 K := ⟨ζ, ⟨X ^ N - 1, Polynomial.monic_X_pow_sub_C 1 hNpos.ne', by simp [hζ.pow_eq_one]⟩⟩
  have hpow : ζint ^ N = 1 :=
    Subtype.ext ((map_pow (algebraMap (𝓞 K) K) ζint N).trans hζ.pow_eq_one)
  exact ⟨⟨ζint, ζint ^ (N - 1),
    by rw [← pow_succ', Nat.sub_add_cancel hNpos, hpow],
    by rw [← pow_succ, Nat.sub_add_cancel hNpos, hpow]⟩, hζ⟩

theorem nonempty_localUnramifiedData {N D p : ℕ} [NeZero N] [NeZero D] [Fact p.Prime]
    {hpD : ¬ p ∣ D} (hcop : Nat.Coprime N p) (S : LocalCompletionSetup N D p hpD) :
    letI : Algebra ℤ_[p] S.OUnr := S.algebraPadicInt
    Nonempty (LocalUnramifiedData (p := p) S.OUnr) := by
  classical
  let K := CyclotomicField N ℚ
  let pZ := intPrimeSpectrum p
  have hlie : S.v.1.asIdeal.LiesOver pZ.asIdeal := liesOver_intPrimeSpectrum S.v.2
  let O_v := S.v.1.adicCompletionIntegers K
  let K_v := S.v.1.adicCompletion K
  let : Algebra ℤ_[p] S.OUnr := S.algebraPadicInt
  have : Module.Finite ℤ_[p] S.OUnr := S.moduleFinite_padicInt
  let : Algebra ℤ_[p] O_v :=
    ((IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersExtension ℚ K pZ S.v.1).comp
      (padicIntEquivCompletion p).toRingHom).toAlgebra
  let e_unr : O_v ≃ₐ[ℤ_[p]] S.OUnr :=
    AlgEquiv.ofRingEquiv (f := S.oUnrEquivIntegers.symm) fun _ ↦ rfl
  have : Module.Finite ℤ_[p] O_v := Module.Finite.equiv e_unr.symm.toLinearEquiv
  let Kp := FractionRing ℤ_[p]
  let L := FractionRing O_v
  have hinj_Ov : Function.Injective (algebraMap ℤ_[p] O_v) :=
    Ribet.algebraMap_padicInt_injective_of_dvr
  let fKL : Kp →+* L := IsFractionRing.map (A := ℤ_[p]) (B := O_v) hinj_Ov
  let : Algebra Kp L := fKL.toAlgebra
  have htower : IsScalarTower ℤ_[p] Kp L := IsScalarTower.of_algebraMap_eq fun z ↦ by
    change algebraMap O_v L (algebraMap ℤ_[p] O_v z) = fKL (algebraMap ℤ_[p] Kp z)
    exact (IsLocalization.map_eq (M := ℤ_[p]⁰) (T := O_v⁰)
      (fun a ha ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦
        nonZeroDivisors.ne_zero ha (hinj_Ov (h0.trans (map_zero _).symm))) z).symm
  have hinj_OK_Ov : Function.Injective (algebraMap (𝓞 K) O_v) := fun a b hab ↦ Subtype.ext <| by
    have h2 := congrArg (algebraMap O_v K_v) hab
    have hcomm (x : 𝓞 K) : algebraMap O_v K_v (algebraMap (𝓞 K) O_v x) =
        algebraMap K K_v (x : K) := rfl
    rw [hcomm, hcomm] at h2
    exact (algebraMap K K_v).injective h2
  let fOK_L : 𝓞 K →+* L := (algebraMap O_v L).comp (algebraMap (𝓞 K) O_v)
  have hfOK_L_inj : Function.Injective fOK_L := (IsFractionRing.injective O_v L).comp hinj_OK_Ov
  let fK_L : K →+* L := IsFractionRing.lift hfOK_L_inj
  obtain ⟨ζK, hζK⟩ := exists_primitiveRoot_cyclotomicIntegers N
  let ζ_Ov : O_v := algebraMap (𝓞 K) O_v ζK
  let ζL : L := algebraMap O_v L ζ_Ov
  have hζ_Ov_prim : IsPrimitiveRoot ζ_Ov N :=
    (hζK.of_map_of_injective Subtype.coe_injective).map_of_injective hinj_OK_Ov
  have hζL_eq : fK_L ((ζK : 𝓞 K) : K) = ζL := IsFractionRing.lift_algebraMap hfOK_L_inj (ζK : 𝓞 K)
  have hadj_K : ∀ a : 𝓞 K, algebraMap O_v L (algebraMap (𝓞 K) O_v a) ∈
      Algebra.adjoin Kp ({ζL} : Set L) := fun a ↦ by
    have : IsCyclotomicExtension {N} ℚ K := CyclotomicField.isCyclotomicExtension N ℚ
    have ha_mem : (a : K) ∈ Algebra.adjoin ℚ ({((ζK : 𝓞 K) : K)} : Set K) := by
      rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ) (B := K) hζK]
      exact Algebra.mem_top
    change fOK_L a ∈ Algebra.adjoin Kp ({ζL} : Set L)
    rw [← IsFractionRing.lift_algebraMap (K := K) hfOK_L_inj a]
    change fK_L (a : K) ∈ Algebra.adjoin Kp ({ζL} : Set L)
    refine Algebra.adjoin_induction (p := fun y _ ↦ fK_L y ∈ Algebra.adjoin Kp ({ζL} : Set L))
      (fun x hx ↦ ?_) (fun q ↦ ?_)
      (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Subalgebra.add_mem _ h1 h2)
      (fun _ _ _ _ h1 h2 ↦ by rw [map_mul]; exact Subalgebra.mul_mem _ h1 h2) ha_mem
    · rcases hx with rfl; rw [hζL_eq]; exact Algebra.subset_adjoin rfl
    · have hq : fK_L (algebraMap ℚ K q) = algebraMap Kp L (algebraMap ℚ Kp q) := by
        have := Subsingleton.elim (fK_L.comp (algebraMap ℚ K))
          ((algebraMap Kp L).comp (algebraMap ℚ Kp))
        exact RingHom.congr_fun this q
      rw [hq]; exact Subalgebra.algebraMap_mem _ _
  have hadj_Ov : ∀ x : O_v, algebraMap O_v L x ∈ Algebra.adjoin Kp ({ζL} : Set L) := by
    have : Finite (PrimesAbove K p) := finite_primesAbove K p
    let : Fintype (PrimesAbove K p) := Fintype.ofFinite _
    obtain ⟨e_loc, he_loc⟩ := exists_localDecompEquiv K p
    have hproj_surj : Function.Surjective (fun t : ℤ_[p] ⊗[ℤ] 𝓞 K ↦ e_loc t S.v) :=
      (Function.surjective_eval S.v).comp e_loc.surjective
    have hproj_left : ∀ z : ℤ_[p], e_loc (z ⊗ₜ[ℤ] 1) S.v = algebraMap ℤ_[p] O_v z := fun z ↦ by
      have hp : (p : O_v) ∈ maximalIdeal O_v := by
        have h1 : (p : 𝓞 K) ∈ S.v.1.asIdeal := S.v.2
        rw [← S.v.1.under_maximalIdeal_adicCompletionIntegers (K := K), Ideal.under_def,
          Ideal.mem_comap] at h1
        simpa using h1
      let f₁ : ℤ_[p] →+* O_v :=
        (Pi.evalRingHom _ S.v).comp (e_loc.toRingHom.comp
          (Algebra.TensorProduct.includeLeftRingHom : ℤ_[p] →+* ℤ_[p] ⊗[ℤ] 𝓞 K))
      exact congrArg (fun φ : ℤ_[p] →+* O_v ↦ φ z)
        (ringHom_eq_of_isHausdorff_padicInt _ hp f₁ (algebraMap ℤ_[p] O_v))
    intro x
    obtain ⟨t, rfl⟩ := hproj_surj x
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h1 h2 =>
      change algebraMap O_v L (e_loc (t₁ + t₂) S.v) ∈ _
      rw [map_add, Pi.add_apply, map_add]; exact Subalgebra.add_mem _ h1 h2
    | tmul z a =>
      change algebraMap O_v L (e_loc (z ⊗ₜ[ℤ] a) S.v) ∈ _
      have hmul : e_loc (z ⊗ₜ[ℤ] a) S.v = algebraMap ℤ_[p] O_v z * algebraMap (𝓞 K) O_v a := by
        have htm : z ⊗ₜ[ℤ] a = (z ⊗ₜ[ℤ] (1 : 𝓞 K)) * ((1 : ℤ_[p]) ⊗ₜ[ℤ] a) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [htm, map_mul, Pi.mul_apply, hproj_left z, he_loc a]
      rw [hmul, map_mul, ← IsScalarTower.algebraMap_apply ℤ_[p] O_v L,
        IsScalarTower.algebraMap_apply ℤ_[p] Kp L]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hadj_K a)
  have hadj_top : Algebra.adjoin Kp ({ζL} : Set L) = ⊤ := by
    refine top_unique fun y _ ↦ ?_
    obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := O_v) y
    obtain ⟨c, e, hc0, hde⟩ := exists_denom_mul_eq_algebraMap_padicInt (p := p)
      (nonZeroDivisors.ne_zero hd)
    have hcK : algebraMap ℤ_[p] Kp c ≠ 0 := fun h ↦
      hc0 (IsFractionRing.injective ℤ_[p] Kp (h.trans (map_zero _).symm))
    have hdL : algebraMap O_v L d ≠ 0 := fun h ↦
      nonZeroDivisors.ne_zero hd (IsFractionRing.injective O_v L (h.trans (map_zero _).symm))
    have hae : algebraMap O_v L a / algebraMap O_v L d =
        algebraMap Kp L (algebraMap ℤ_[p] Kp c)⁻¹ * algebraMap O_v L (a * e) := by
      rw [map_inv₀, inv_mul_eq_div, div_eq_div_iff hdL
          (map_ne_zero_of_mem_nonZeroDivisors (algebraMap Kp L)
            (algebraMap Kp L).injective (mem_nonZeroDivisors_of_ne_zero hcK)),
        ← IsScalarTower.algebraMap_apply ℤ_[p] Kp L, IsScalarTower.algebraMap_apply ℤ_[p] O_v L,
        ← map_mul, ← map_mul]
      congr 1; rw [← hde]; ring
    rw [hae]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hadj_Ov (a * e))
  obtain ⟨D⟩ := nonempty_localUnramifiedData_of_primRoot hcop O_v ζ_Ov hζ_Ov_prim hadj_top
  let : Group D.Gal := D.instGroup
  let : Fintype D.Gal := D.instFintype
  refine ⟨⟨D.Gal, fun σ ↦ (e_unr.symm.trans (D.act σ)).trans e_unr, e_unr D.t, ?_,
    D.πO.comp e_unr.symm.toLinearMap, ?_, ?_⟩⟩
  · have h : ∑ σ : D.Gal, e_unr (D.act σ D.t) = e_unr (∑ σ : D.Gal, D.act σ D.t) :=
      (map_sum e_unr _ _).symm
    change ∑ σ : D.Gal, e_unr (D.act σ (e_unr.symm (e_unr D.t))) = 1
    simp [h, D.ht_trace]
  · intro a
    change algebraMap ℤ_[p] S.OUnr (D.πO (e_unr.symm a)) =
      ∑ σ : D.Gal, e_unr (D.act σ (e_unr.symm (e_unr D.t * a)))
    rw [← e_unr.commutes (D.πO (e_unr.symm a)), D.hπO_trace (e_unr.symm a), map_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [map_mul]
  · change D.πO (e_unr.symm 1) = 1
    rw [map_one, D.hπO_one]

/-- Equip `S.OUnr` (from `rc-s2`'s `LocalCompletionSetup N D p hpD` with `Nat.Coprime N p`,
`[NeZero N]`) with a canonical `UnramifiedPadicExt p` whose `.O'` is definitionally `S.OUnr`. -/
def unramifiedPadicExtOfLocalCompletion {N D p : ℕ} [NeZero N] [NeZero D] [Fact p.Prime]
    {hpD : ¬ p ∣ D} (hcop : Nat.Coprime N p) (S : LocalCompletionSetup N D p hpD) :
    UnramifiedPadicExt p :=
  letI : Algebra ℤ_[p] S.OUnr := S.algebraPadicInt
  have : Module.Finite ℤ_[p] S.OUnr := S.moduleFinite_padicInt
  let D := (nonempty_localUnramifiedData hcop S).some
  letI : Group D.Gal := D.instGroup
  letI : Fintype D.Gal := D.instFintype
  { O' := S.OUnr
    Gal := D.Gal
    act := D.act
    t := D.t
    ht_trace := D.ht_trace
    πO := D.πO
    hπO_trace := D.hπO_trace
    hπO_one := D.hπO_one }

end LocalUnramifiedCompletion

end Lib.HilbertModularForms.Silliman.ConstTerm
