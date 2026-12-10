module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
import Lib.BrumerStark.GroupRingForms.Conductor
import Lib.BrumerStark.GroupRingForms.OrdProjWkHelper
import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
import Lib.HilbertModularForms.Eisenstein.WkHecke

/-!
# Weight-`k` Stabilization of `heckeQProd` on `wkCoeffGen`

Supporting lemmas for `OrdProjWk`: `heckeQProd_pow_wkCoeffGen_modEq` is the inductive core of
`heckeQProd_pow_wkCoeff_k_modEq` (Dasgupta–Kakde (2023), Cor 8.19).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms
open scoped NumberField nonZeroDivisors

namespace Lib.BrumerStark

section OrdProjWkGenHelper

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private theorem isUnit_sub_of_mem_span_prime {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]
    [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A] {u : Aˣ} {y : A} (hy : y ∈ Ideal.span {(p : A)}) :
    IsUnit ((u : A) - y) := by
  have : IsAdicComplete (Ideal.span {(p : A)}) A := isAdicComplete_span_prime_of_finite (p := p) A
  have hjac : -((u⁻¹ : Aˣ) : A) * y ∈ Ring.jacobson A :=
    Ideal.mul_mem_left _ _ (IsAdicComplete.le_jacobson (Ideal.span {(p : A)}) hy)
  have h1 := (Ring.mem_jacobson_iff.mp hjac) 1
  have hprod : (u : A) * (-((u⁻¹ : Aˣ) : A) * y * 1 + 1) = (u : A) - y := by
    calc (u : A) * (-((u⁻¹ : Aˣ) : A) * y * 1 + 1) = -((u : A) * ((u⁻¹ : Aˣ) : A)) * y + (u : A) := by ring
      _ = (u : A) - y := by rw [Units.mul_inv]; ring
  rw [← hprod]
  exact (Units.isUnit u).mul h1

omit [NumberField.IsTotallyReal F] in
/-- Inductive core of `heckeQProd_pow_wkCoeff_k_modEq`: for `k ≥ 2` and a finite set `S` of
primes above `p` dividing `𝔫` and disjoint from `𝔠` and `T`, there is a unit `z` with
`z · ∏_{𝔭 ∈ S} (ψ(𝔭) - (N𝔭)^{k-1}) = ∏_{𝔭 ∈ S} ψ(𝔭)` such that `heckeQProd k 𝔫 ψ' S ^ N!` sends
`wkCoeffGen k 𝔠 T ∅ ∅ ψ` to `z • wkCoeffGen k 𝔠 T ∅ S ψ` modulo `p ^ r` for all large `N`. -/
theorem heckeQProd_pow_wkCoeffGen_modEq {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]
    [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A] {k : ℤ} (hk : 2 ≤ k) (𝔠 𝔫 : (Ideal (𝓞 F))⁰)
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫 →* Aˣ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (∀ 𝔭 ∈ S, (p : 𝓞 F) ∈ 𝔭.asIdeal) → (∀ 𝔭 ∈ S, ¬ 𝔭.asIdeal ∣ 𝔠.1) →
    (∀ 𝔭 ∈ S, 𝔭.asIdeal ∣ 𝔫.1) → (∀ 𝔭 ∈ S, 𝔭 ∉ T) →
    ∃ z : Aˣ,
      (z : A) * (∏ 𝔭 ∈ S, (charOnIdeal ψ 𝔭.asIdeal - (Ideal.absNorm 𝔭.asIdeal : A) ^ (k - 1).toNat)) =
        ∏ 𝔭 ∈ S, charOnIdeal ψ 𝔭.asIdeal ∧
      ∀ r : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        QExpansion.CoeffModEq (Ideal.span {(p : A) ^ r})
          ((heckeQProd k 𝔫 ψ' S ^ N.factorial) (coeffQExp (wkCoeffGen k 𝔠 T ∅ ∅ ψ)))
          ((z : A) • coeffQExp (wkCoeffGen k 𝔠 T ∅ S ψ)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ _ _
    refine ⟨1, by simp, fun r ↦ ⟨0, fun N _ ↦ ?_⟩⟩
    rw [heckeQProd_empty, one_pow, one_apply_eq_self, Units.val_one, one_smul]
    exact coeffModEq_refl _ _
  | @insert 𝔭 S h𝔭 ih =>
    intro hSp hS𝔠 hSdvd hST
    obtain ⟨zS, hzS_eq, hzS_lim⟩ := ih
      (fun 𝔮 h𝔮 ↦ hSp 𝔮 (Finset.mem_insert_of_mem h𝔮))
      (fun 𝔮 h𝔮 ↦ hS𝔠 𝔮 (Finset.mem_insert_of_mem h𝔮))
      (fun 𝔮 h𝔮 ↦ hSdvd 𝔮 (Finset.mem_insert_of_mem h𝔮))
      (fun 𝔮 h𝔮 ↦ hST 𝔮 (Finset.mem_insert_of_mem h𝔮))
    let u := (isUnit_charOnIdeal ψ (hS𝔠 𝔭 (Finset.mem_insert_self 𝔭 S))).unit
    let y : A := (Ideal.absNorm 𝔭.asIdeal : A) ^ (k - 1).toNat
    have hy_mem : y ∈ Ideal.span {(p : A)} := by
      obtain ⟨m, hm⟩ := dvd_absNorm_of_mem_prime (p := p) (hSp 𝔭 (Finset.mem_insert_self 𝔭 S))
      have h1 : (Ideal.absNorm 𝔭.asIdeal : A) ∈ Ideal.span {(p : A)} := by
        rw [hm, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
      exact Ideal.pow_mem_of_mem _ h1 _ (by omega)
    let d := (isUnit_sub_of_mem_span_prime (p := p) (u := u) hy_mem).unit
    have hd_val : (d : A) = charOnIdeal ψ 𝔭.asIdeal - y := rfl
    refine ⟨zS * (u * d⁻¹), ?_, fun r ↦ ?_⟩
    · rw [Finset.prod_insert h𝔭, Finset.prod_insert h𝔭, Units.val_mul, Units.val_mul]
      calc (zS : A) * ((u : A) * ((d⁻¹ : Aˣ) : A)) *
            ((charOnIdeal ψ 𝔭.asIdeal - y) * ∏ 𝔮 ∈ S, (charOnIdeal ψ 𝔮.asIdeal - _))
          = (u : A) * ((((d⁻¹ : Aˣ) : A) * (d : A)) *
              ((zS : A) * ∏ 𝔮 ∈ S, (charOnIdeal ψ 𝔮.asIdeal - _))) := by rw [hd_val]; ring
        _ = charOnIdeal ψ 𝔭.asIdeal * ∏ 𝔮 ∈ S, charOnIdeal ψ 𝔮.asIdeal := by
            rw [Units.inv_mul, one_mul, hzS_eq]; rfl
    · obtain ⟨N₁, hN₁⟩ := hzS_lim r
      have : Finite (A ⧸ Ideal.span {(p : A) ^ r}) := finite_quot_span_prime_pow A r
      let uQ : (A ⧸ Ideal.span {(p : A) ^ r})ˣ :=
        Units.map (Ideal.Quotient.mk (Ideal.span {(p : A) ^ r})).toMonoidHom u
      have : Finite (A ⧸ Ideal.span {(p : A) ^ r})ˣ :=
        Finite.of_injective Units.val Units.val_injective
      refine ⟨max N₁ (max r (orderOf uQ)), fun N hN ↦ ?_⟩
      have hN_N1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
      have hN_r : r ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
      have hN_ord : orderOf uQ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
      have hu_pow : (u : A) ^ N.factorial - 1 ∈ Ideal.span {(p : A) ^ r} := by
        have huQ1 : uQ ^ N.factorial = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_factorial (orderOf_pos uQ) hN_ord)
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one,
          show Ideal.Quotient.mk (Ideal.span {(p : A) ^ r}) ((u : A) ^ N.factorial) = 1 by
            simpa [uQ, map_pow] using congrArg Units.val huQ1, sub_self]
      have hy_pow : y ^ (N.factorial + 1) ∈ Ideal.span {(p : A) ^ r} := by
        rw [← Ideal.span_singleton_pow]
        exact Ideal.pow_le_pow_right (Nat.le_trans hN_r (Nat.le_trans (Nat.self_le_factorial N)
          (Nat.le_succ _))) (Ideal.pow_mem_pow hy_mem (N.factorial + 1))
      have hstep : QExpansion.CoeffModEq (Ideal.span {(p : A) ^ r})
          ((heckeQ k 𝔫 ψ' (primeIdeal0 𝔭) ^ N.factorial) (coeffQExp (wkCoeffGen k 𝔠 T ∅ S ψ)))
          (((u * d⁻¹ : Aˣ) : A) • coeffQExp (wkCoeffGen k 𝔠 T ∅ (insert 𝔭 S) ψ)) := fun 𝔪 ↦ by
        have hsp := heckeQ_pow_wkCoeffGen_split k 𝔠 𝔫 T ∅ S ψ ψ'
          (hST 𝔭 (Finset.mem_insert_self 𝔭 S)) (by simp) h𝔭
          (hSdvd 𝔭 (Finset.mem_insert_self 𝔭 S)) (c := coeffQExp (wkCoeffGen k 𝔠 T ∅ S ψ))
          rfl N.factorial 𝔪
        have hdiff_eq : ((heckeQ k 𝔫 ψ' (primeIdeal0 𝔭) ^ N.factorial)
              (coeffQExp (wkCoeffGen k 𝔠 T ∅ S ψ))).coeff 𝔪 -
            (((u * d⁻¹ : Aˣ) : A) • coeffQExp (wkCoeffGen k 𝔠 T ∅ (insert 𝔭 S) ψ)).coeff 𝔪 =
            ((d⁻¹ : Aˣ) : A) * (((u : A) * ((u : A) ^ N.factorial - 1)) *
              wkCoeffGen k 𝔠 T ∅ (insert 𝔭 S) ψ 𝔪 -
              y ^ (N.factorial + 1) * wkCoeffGen k 𝔠 T {𝔭} S ψ 𝔪) := by
          have hinv : ((d⁻¹ : Aˣ) : A) * (charOnIdeal ψ 𝔭.asIdeal - y) = 1 := by
            rw [← hd_val, Units.inv_mul]
          have hsp' := congrArg (((d⁻¹ : Aˣ) : A) * ·) hsp
          dsimp only [y] at hinv hsp' ⊢
          change ((d⁻¹ : Aˣ) : A) * ((charOnIdeal ψ 𝔭.asIdeal - y) * _) = _ at hsp'
          rw [← mul_assoc, hinv, one_mul] at hsp'
          change ((heckeQ k 𝔫 ψ' (primeIdeal0 𝔭) ^ N.factorial)
                (coeffQExp (wkCoeffGen k 𝔠 T ∅ S ψ))).coeff 𝔪 -
              ((u * d⁻¹ : Aˣ) : A) * (coeffQExp (wkCoeffGen k 𝔠 T ∅ (insert 𝔭 S) ψ)).coeff 𝔪 = _
          rw [hsp']
          change ((d⁻¹ : Aˣ) : A) * ((u : A) ^ (N.factorial + 1) * wkCoeffGen k 𝔠 T ∅ (insert 𝔭 S) ψ 𝔪 -
            y ^ (N.factorial + 1) * wkCoeffGen k 𝔠 T {𝔭} S ψ 𝔪) -
            ((u * d⁻¹ : Aˣ) : A) * wkCoeffGen k 𝔠 T ∅ (insert 𝔭 S) ψ 𝔪 = _
          rw [Units.val_mul]; ring
        rw [hdiff_eq]
        exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _
          (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hu_pow))
          (Ideal.mul_mem_right _ _ hy_pow))
      rw [heckeQProd_insert k 𝔫 ψ' h𝔭,
        show (⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ : (Ideal (𝓞 F))⁰) =
          primeIdeal0 𝔭 from rfl,
        (heckeQ_comm_heckeQProd k 𝔫 ψ' 𝔭 S).mul_pow, mul_apply_eq_comp]
      have h1 : QExpansion.CoeffModEq (Ideal.span {(p : A) ^ r})
          ((heckeQ k 𝔫 ψ' (primeIdeal0 𝔭) ^ N.factorial)
            ((heckeQProd k 𝔫 ψ' S ^ N.factorial) (coeffQExp (wkCoeffGen k 𝔠 T ∅ ∅ ψ))))
          ((heckeQ k 𝔫 ψ' (primeIdeal0 𝔭) ^ N.factorial)
            ((zS : A) • coeffQExp (wkCoeffGen k 𝔠 T ∅ S ψ))) := by
        simpa [heckeQProd_singleton,
          show (⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ : (Ideal (𝓞 F))⁰) =
            primeIdeal0 𝔭 from rfl] using heckeQProd_pow_coeffModEq k 𝔫 ψ' {𝔭}
          (fun 𝔮 h𝔮 ↦ (Finset.mem_singleton.mp h𝔮) ▸ hSdvd 𝔭 (Finset.mem_insert_self 𝔭 S))
          N.factorial (hN₁ N hN_N1)
      refine coeffModEq_trans h1 fun 𝔪 ↦ ?_
      rw [map_smul]
      have hsmul : ((zS : A) • ((heckeQ k 𝔫 ψ' (primeIdeal0 𝔭) ^ N.factorial)
            (coeffQExp (wkCoeffGen k 𝔠 T ∅ S ψ)))).coeff 𝔪 -
          (((zS * (u * d⁻¹) : Aˣ) : A) • coeffQExp (wkCoeffGen k 𝔠 T ∅ (insert 𝔭 S) ψ)).coeff 𝔪 =
          (zS : A) * (((heckeQ k 𝔫 ψ' (primeIdeal0 𝔭) ^ N.factorial)
            (coeffQExp (wkCoeffGen k 𝔠 T ∅ S ψ))).coeff 𝔪 -
            (((u * d⁻¹ : Aˣ) : A) • coeffQExp (wkCoeffGen k 𝔠 T ∅ (insert 𝔭 S) ψ)).coeff 𝔪) := by
        simp only [QExpansion.coeff, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Units.val_mul]
        ring
      rw [hsmul]
      exact Ideal.mul_mem_left _ _ (hstep 𝔪)

end OrdProjWkGenHelper

end Lib.BrumerStark
