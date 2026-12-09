module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0Lat
public import Mathlib.AlgebraicGeometry.Scheme
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.FormalRingQ0LatFullRank
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.KrullDimension.Secant
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Formal Punctured Cusp Spectrum & Hilbert-Samuel Bound at `augIdeal`

1. `formalPuncturedCusp T I_aug : (Spec (.of T)).Opens`: complement of `PrimeSpectrum.zeroLocus I_aug`.
2. `isPrime_augIdeal_of_isDomain`: `FormalRingQ0Lat.augIdeal A` is prime for any domain `A`.
3. `exists_finrank_quot_maximalIdeal_pow_le`: Hilbert-Samuel polynomial degree bound
   `finrank K (R ⧸ (maximalIdeal R ^ m)) ≤ b₀ * m ^ d` for the localization `R` at `augIdeal A`,
   with `d ≤ ringKrullDim R` and `K = FractionRing A`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry IsLocalRing NumberField Order TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp

section PuncturedCusp

/-- Punctured formal cusp spectrum `Spec(T) \ V(I_aug)` (open subscheme of `Spec T`). -/
def formalPuncturedCusp (T : Type) [CommRing T] (I_aug : Ideal T) : (Spec (.of T)).Opens :=
  ⟨(PrimeSpectrum.zeroLocus (I_aug : Set T))ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus (I_aug : Set T)).isOpen_compl⟩

theorem mem_formalPuncturedCusp_iff {T : Type} [CommRing T] {I_aug : Ideal T}
    {x : Spec (.of T)} : x ∈ formalPuncturedCusp T I_aug ↔ ¬ (I_aug ≤ x.asIdeal) :=
  Iff.trans (show (x ∈ formalPuncturedCusp T I_aug) ↔
      ((x : PrimeSpectrum T) ∉ PrimeSpectrum.zeroLocus (I_aug : Set T)) from Iff.rfl)
    (PrimeSpectrum.mem_zeroLocus (x := (x : PrimeSpectrum T)) (s := (I_aug : Set T))).not

end PuncturedCusp

section HilbertBound

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma finrank_quot_ideal_pow_le' {R k : Type*} [CommRing R] [Field k] [Algebra k R]
    {J : Ideal R} {b₀ d : ℕ} (B₀ : Fin b₀ → R)
    (hB₀ : Submodule.span k (Set.range fun j ↦ (J.restrictScalars k).mkQ (B₀ j)) = ⊤)
    (qs : Fin d → R) (hJ : J = Ideal.span (Set.range qs)) (m : ℕ) :
    Module.Finite k (R ⧸ (J ^ m).restrictScalars k) ∧
      Module.finrank k (R ⧸ (J ^ m).restrictScalars k) ≤ b₀ * m ^ d := by
  let mon (e : Fin d → ℕ) : R := ∏ j : Fin d, qs j ^ e j
  have hmon_mem (e : Fin d → ℕ) : mon e ∈ J ^ ∑ j, e j := by
    change (∏ j ∈ Finset.univ, qs j ^ e j) ∈ J ^ ∑ j ∈ Finset.univ, e j
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hJ ▸ Ideal.subset_span ⟨j, rfl⟩) _) ih
  have hI_pow (n : ℕ) : J ^ n ≤ Ideal.span {x : R | ∃ e : Fin d → ℕ, ∑ j, e j = n ∧ x = mon e} := by
    induction n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      exact Ideal.subset_span ⟨fun _ ↦ 0, by simp, by simp [mon]⟩
    | succ n ihn =>
      rw [pow_succ, Ideal.mul_le]
      suffices h_all : ∀ b ∈ Ideal.span (Set.range qs), ∀ a ∈ J ^ n,
          a * b ∈ Ideal.span {x : R | ∃ e, ∑ j, e j = n + 1 ∧ x = mon e} from
        fun a ha b hb ↦ h_all b (hJ ▸ hb) a ha
      refine fun b hb ↦ Submodule.span_induction (fun b ⟨j, hj⟩ a ha ↦ ?_)
        (fun _ _ ↦ by rw [mul_zero]; exact Ideal.zero_mem _)
        (fun x y _ _ h1 h2 a ha ↦ by rw [mul_add]; exact Ideal.add_mem _ (h1 a ha) (h2 a ha))
        (fun r x _ h a ha ↦ by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r (h a ha)) hb
      subst hj
      refine Submodule.span_induction (fun a ⟨e, he_sum, he_eq⟩ ↦ ?_)
        (by rw [zero_mul]; exact Ideal.zero_mem _)
        (fun _ _ _ _ h1 h2 ↦ by rw [add_mul]; exact Ideal.add_mem _ h1 h2)
        (fun r _ _ h ↦ by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r h) (ihn ha)
      subst he_eq
      refine Ideal.subset_span ⟨Function.update e j (e j + 1), ?_, ?_⟩
      · have hs := Finset.add_sum_erase Finset.univ e (Finset.mem_univ j)
        have hs' := Finset.add_sum_erase Finset.univ (Function.update e j (e j + 1)) (Finset.mem_univ j)
        rw [← hs] at he_sum
        rw [← hs', Function.update_self,
          Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _]
        omega
      · simp only [mon]
        rw [← Finset.mul_prod_erase Finset.univ (fun x ↦ qs x ^ e x) (Finset.mem_univ j)]; symm
        rw [← Finset.mul_prod_erase Finset.univ (fun t ↦ qs t ^ Function.update e j (e j + 1) t)
          (Finset.mem_univ j), Function.update_self,
          Finset.prod_congr rfl fun x hx ↦ congrArg (qs x ^ ·)
            (Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _), pow_succ']
        ring
  let πJ := (J.restrictScalars k).mkQ; let πm := ((J ^ m).restrictScalars k).mkQ
  let gen (p : Fin b₀ × (Fin d → Fin m)) : R ⧸ (J ^ m).restrictScalars k :=
    πm (B₀ p.1 * ∏ j, qs j ^ (p.2 j).1)
  have hspan_n (n : ℕ) (hnm : n ≤ m) (x : R) :
      ∃ comb : R, πm comb ∈ Submodule.span k (Set.range gen) ∧ x - comb ∈ J ^ n := by
    induction n with
    | zero => exact ⟨0, Submodule.zero_mem _, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
    | succ n ihn =>
      obtain ⟨comb, hcomb, hz⟩ := ihn (Nat.le_of_succ_le hnm)
      obtain ⟨c_m, hcm_sup, hcm_eq⟩ := Submodule.mem_span_set.mp (hI_pow n hz)
      have hterm (u : c_m.support) :
          ∃ c_u : R, πm c_u ∈ Submodule.span k (Set.range gen) ∧ c_m u.1 • u.1 - c_u ∈ J ^ (n + 1) := by
        obtain ⟨e, he_sum, he_eq⟩ := hcm_sup u.2
        have he_lt (j : Fin d) : e j < m :=
          lt_of_le_of_lt ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
            he_sum.le) hnm
        have hmem_I : πJ (c_m u.1) ∈ Submodule.span k (Set.range fun j ↦ πJ (B₀ j)) := hB₀ ▸ trivial
        rw [Submodule.mem_span_range_iff_exists_fun k] at hmem_I
        obtain ⟨α, hα⟩ := hmem_I
        have hdiff : c_m u.1 - ∑ j, algebraMap k R (α j) * B₀ j ∈ J := (Submodule.Quotient.mk_eq_zero _).mp <| by
          change πJ (c_m u.1 - ∑ j, algebraMap k R (α j) * B₀ j) = 0
          rw [map_sub, map_sum]; simp_rw [← Algebra.smul_def, map_smul, hα, sub_self]
        refine ⟨∑ j, α j • (B₀ j * mon e), ?_, ?_⟩
        · rw [map_sum]; refine Submodule.sum_mem _ fun j _ ↦ ?_
          rw [map_smul]; exact Submodule.smul_mem _ _ (show πm (B₀ j * mon e) ∈ Submodule.span k (Set.range gen)
            from Submodule.subset_span ⟨(j, fun t ↦ ⟨e t, he_lt t⟩), rfl⟩)
        · rw [show c_m u.1 • u.1 - ∑ j, α j • (B₀ j * mon e) =
              (c_m u.1 - ∑ j, algebraMap k R (α j) * B₀ j) * mon e by
            rw [he_eq]; simp_rw [Algebra.smul_def, ← mul_assoc, ← Finset.sum_mul, sub_mul]; rfl]
          rw [pow_succ']; exact Ideal.mul_mem_mul hdiff (he_sum ▸ hmon_mem e)
      choose cu hcu_span hcu_mem using hterm
      refine ⟨comb + ∑ u : c_m.support, cu u, ?_, ?_⟩
      · rw [map_add, map_sum]; exact Submodule.add_mem _ hcomb (Submodule.sum_mem _ fun u _ ↦ hcu_span u)
      · rw [Finsupp.sum] at hcm_eq
        rw [show x - (comb + ∑ u : c_m.support, cu u) = ∑ u : c_m.support, (c_m u.1 • u.1 - cu u) by
          rw [Finset.sum_sub_distrib, Finset.sum_coe_sort (s := c_m.support) (fun a ↦ c_m a • a), hcm_eq]
          ring]
        exact Ideal.sum_mem _ fun u _ ↦ hcu_mem u
  have hsp_top : Submodule.span k (Set.range gen) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨comb, hcomb, hdiff⟩ := hspan_n m le_rfl x
    exact ((Submodule.Quotient.mk_eq_zero _).mpr hdiff |> sub_eq_zero.mp :
      Submodule.Quotient.mk x = πm comb) ▸ hcomb
  let φ_gen : (Fin b₀ × (Fin d → Fin m) → k) →ₗ[k] (R ⧸ (J ^ m).restrictScalars k) :=
    (Finsupp.linearCombination k gen).comp (Finsupp.linearEquivFunOnFinite k k _).symm.toLinearMap
  have hsurj : Function.Surjective φ_gen := fun y ↦ by
    obtain ⟨c, hc⟩ := (LinearMap.mem_range (f := Finsupp.linearCombination k gen)).mp
      (by rw [Finsupp.range_linearCombination]; exact (eq_top_iff.mp hsp_top (Submodule.mem_top : y ∈ ⊤)))
    exact ⟨Finsupp.linearEquivFunOnFinite k k _ c, by simpa [φ_gen] using hc⟩
  exact ⟨Module.Finite.of_surjective φ_gen hsurj,
    (LinearMap.finrank_le_finrank_of_surjective hsurj).trans_eq
      (by rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin])⟩

end HilbertBound

section AugPrime

/-- For any domain `A`, `FormalRingQ0Lat.augIdeal A` is a prime ideal. -/
instance isPrime_augIdeal_of_isDomain {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F]
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (A : Type*) [CommRing A] [IsDomain A] :
    (FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU)
      (hUL := hUL) A).IsPrime :=
  RingHom.ker_isPrime _

end AugPrime

section HilbertBound2

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Hilbert-Samuel polynomial degree bound for `R = Localization.AtPrime (augIdeal A)` over
the fraction field `K` of `A`. -/
theorem exists_finrank_quot_maximalIdeal_pow_le (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    (hL_ne : L ≠ ⊥)
    {A K : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [(FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL)
      (U := U) (hU := hU) (hUL := hUL) A).IsPrime]
    [Algebra K (Localization.AtPrime (FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi)
      (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL) A))]
    (hιK_const : ∀ a : A,
      algebraMap K (Localization.AtPrime (FormalRingQ0Lat.augIdeal (L := L)
        (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL) A))
        (algebraMap A K a) =
      (algebraMap (FormalRingQ0Lat L M_hi hL U hU hUL A)
        (Localization.AtPrime (FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL)
          (U := U) (hU := hU) (hUL := hUL) A)))
        (FormalRingQ0Lat.constHom A a)) :
    let P_aug := FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL)
      (U := U) (hU := hU) (hUL := hUL) A
    let R := Localization.AtPrime P_aug
    ∃ (b₀ d : ℕ), (d : WithBot ℕ∞) ≤ ringKrullDim R ∧
      ∀ m : ℕ, Module.Finite K (R ⧸ (maximalIdeal R ^ m).restrictScalars K) ∧
        Module.finrank K (R ⧸ (maximalIdeal R ^ m).restrictScalars K) ≤
          b₀ * m ^ d := by
  classical
  intro P_aug R
  let T := FormalRingQ0Lat L M_hi hL U hU hUL A
  have _ : IsDomain T := isDomain_formalRingQ0Lat
  have _ : IsNoetherianRing T := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne A
  have hmax_top :
      Submodule.span K (Set.range fun (_ : Fin 1) ↦ ((maximalIdeal R).restrictScalars K).mkQ (1 : R)) =
        ⊤ := eq_top_iff.mpr fun r _ ↦ by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ r
    obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq P_aug.primeCompl r
    let x₀ : A := FormalRingQ0Lat.constCoeffHom A x
    let s₀ : A := FormalRingQ0Lat.constCoeffHom A s.1
    have hs0_ne : s₀ ≠ 0 := s.2
    have hxdiff : x - FormalRingQ0Lat.constHom A x₀ ∈ P_aug := by
      change FormalRingQ0Lat.constCoeffHom A (x - FormalRingQ0Lat.constHom A x₀) = 0
      rw [map_sub]; change x₀ - (if PosSupport.zero M_hi = PosSupport.zero M_hi then x₀ else 0) = 0
      simp
    have hsdiff : s.1 - FormalRingQ0Lat.constHom A s₀ ∈ P_aug := by
      change FormalRingQ0Lat.constCoeffHom A (s.1 - FormalRingQ0Lat.constHom A s₀) = 0
      rw [map_sub]; change s₀ - (if PosSupport.zero M_hi = PosSupport.zero M_hi then s₀ else 0) = 0
      simp
    have hs0_u : IsUnit (algebraMap A K s₀) :=
      IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hs0_ne))
    let q : K := algebraMap A K x₀ / algebraMap A K s₀
    have hs_u : IsUnit (algebraMap T R s.1) := IsLocalization.map_units R s
    have hmk_diff : IsLocalization.mk' R x s - algebraMap K R q ∈ maximalIdeal R := by
      have hmul_eq : algebraMap T R s.1 * (IsLocalization.mk' R x s - algebraMap K R q) =
          algebraMap T R (x - FormalRingQ0Lat.constHom A x₀) -
            algebraMap K R q * algebraMap T R (s.1 - FormalRingQ0Lat.constHom A s₀) := by
        rw [mul_sub, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left,
          map_sub, map_sub, ← hιK_const x₀, ← hιK_const s₀]
        have hqs : algebraMap K R q * algebraMap K R (algebraMap A K s₀) =
            algebraMap K R (algebraMap A K x₀) := by
          rw [← map_mul, div_mul_cancel₀ _ hs0_u.ne_zero]
        rw [mul_sub, mul_comm (algebraMap K R q) (algebraMap T R s.1), hqs]
        ring
      have hmem : algebraMap T R s.1 * (IsLocalization.mk' R x s - algebraMap K R q) ∈ maximalIdeal R := by
        rw [hmul_eq, ← IsLocalization.AtPrime.map_eq_maximalIdeal P_aug R]
        exact Ideal.sub_mem _ (Ideal.mem_map_of_mem _ hxdiff)
          (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hsdiff))
      exact ((maximalIdeal.isMaximal R).isPrime.mem_or_mem hmem).resolve_left
        (fun h ↦ (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr
          (by simpa using (maximalIdeal R).mul_mem_left ↑hs_u.unit⁻¹ h)))
    have hq_eq : ((maximalIdeal R).restrictScalars K).mkQ (IsLocalization.mk' R x s) =
        q • ((maximalIdeal R).restrictScalars K).mkQ (1 : R) := by
      symm
      rw [← sub_eq_zero, ← map_smul, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change q • (1 : R) - IsLocalization.mk' R x s ∈ maximalIdeal R
      rw [Algebra.smul_def, mul_one, ← neg_mem_iff, neg_sub]
      exact hmk_diff
    change ((maximalIdeal R).restrictScalars K).mkQ (IsLocalization.mk' R x s) ∈ _
    rw [hq_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  obtain ⟨qs, hqs, hdim0⟩ := TauCeti.exists_isSecant_supportDim_eq_zero (R := R) (M := R)
  let d := qs.length; let I : Ideal R := Ideal.ofList qs
  have hI_le : I ≤ maximalIdeal R :=
    Ideal.span_le.mpr fun x hx ↦ hqs.mem_maximalIdeal x (by simpa [Ideal.ofList] using hx)
  have hd_le : (d : WithBot ℕ∞) ≤ ringKrullDim R := by
    have h1 := hqs.supportDim_add_length_eq; rw [hdim0, zero_add] at h1
    exact h1 ▸ Module.supportDim_le_ringKrullDim R R
  have hrad : I.radical = maximalIdeal R :=
    le_antisymm ((maximalIdeal.isMaximal R).isPrime.radical_le_iff.mpr hI_le) <|
      Ideal.radical_eq_sInf I ▸ le_sInf fun P ⟨hIP, hP⟩ ↦ by
        have hsup (Q : Ideal R) [hQ : Q.IsPrime] (hIQ : I ≤ Q) :
            (⟨Q, hQ⟩ : PrimeSpectrum R) ∈ Module.support R (TauCeti.prefixQuotient R qs) :=
          (Module.mem_support_iff_of_finite).2 fun r hr ↦ by
            rw [Module.mem_annihilator] at hr
            have hmk1 : r • (Submodule.Quotient.mk (1 : R) : TauCeti.prefixQuotient R qs) = 0 := hr _
            rw [← Submodule.Quotient.mk_smul] at hmk1; simp only [smul_eq_mul, mul_one] at hmk1
            exact hIQ (Submodule.smul_le.mpr (fun _ ha _ _ ↦ I.mul_mem_right _ ha)
              ((Submodule.Quotient.mk_eq_zero (I • ⊤ : Submodule R R)).mp hmk1))
        rcases lt_or_eq_of_le (IsLocalRing.le_maximalIdeal hP.ne_top) with hlt | heq
        · exfalso
          have h1 : (1 : WithBot ℕ∞) ≤ Module.supportDim R (TauCeti.prefixQuotient R qs) :=
            Order.one_le_krullDim_iff.mpr ⟨⟨⟨P, hP⟩, hsup P hIP⟩,
              ⟨⟨maximalIdeal R, (maximalIdeal.isMaximal R).isPrime⟩, hsup (maximalIdeal R) hI_le⟩, hlt⟩
          rw [hdim0] at h1; norm_num at h1
        · exact heq.symm.le
  obtain ⟨r₀, hr₀⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (by rw [hrad] : maximalIdeal R ≤ I.radical)
    (IsNoetherian.noetherian _)
  obtain ⟨S_m, hS_m⟩ := IsNoetherian.noetherian (maximalIdeal R)
  let e_m := (Fintype.equivFinOfCardEq (Fintype.card_coe S_m)).symm
  have hgm : Submodule.span R (Set.range fun j : Fin S_m.card ↦ (e_m j).1) = maximalIdeal R := by
    rw [← hS_m]; congr 1; ext x
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e_m j).2, fun hx ↦ ⟨e_m.symm ⟨x, hx⟩, by simp⟩⟩
  have _ := (finrank_quot_ideal_pow_le' (fun _ ↦ 1) hmax_top (fun j ↦ (e_m j).1) hgm.symm (max r₀ 1)).1
  have _ : Module.Finite K (R ⧸ I.restrictScalars K) := Module.Finite.of_surjective
    (Submodule.liftQ ((maximalIdeal R ^ max r₀ 1).restrictScalars K) (I.restrictScalars K).mkQ fun a ha ↦
      (Submodule.Quotient.mk_eq_zero _).mpr (hr₀ (Ideal.pow_le_pow_right (le_max_left _ _) ha)))
    fun x ↦ by obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x; exact ⟨Submodule.Quotient.mk a, rfl⟩
  obtain ⟨S_B, hS_B⟩ := Module.Finite.fg_top (R := K) (M := R ⧸ I.restrictScalars K)
  let e_B := (Fintype.equivFinOfCardEq (Fintype.card_coe S_B)).symm
  let b₀ := S_B.card; let B₀ (j : Fin b₀) : R := (e_B j).1.out
  have hB₀ : Submodule.span K (Set.range fun j ↦ (I.restrictScalars K).mkQ (B₀ j)) = ⊤ :=
    eq_top_iff.mpr (hS_B ▸ Submodule.span_le.mpr fun x hx ↦ Submodule.subset_span ⟨e_B.symm ⟨x, hx⟩, by
      change Submodule.Quotient.mk ((e_B (e_B.symm ⟨x, hx⟩)).1.out) = x
      rw [Equiv.apply_symm_apply]; exact Quotient.out_eq x⟩)
  refine ⟨b₀, d, hd_le, fun m ↦ ?_⟩
  have h1 := finrank_quot_ideal_pow_le' B₀ hB₀ (fun j : Fin d ↦ qs[j]) (by
    simp only [I, Ideal.ofList]; congr 1; ext x
    exact ⟨fun h ↦ let ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h; ⟨⟨i, hi⟩, he⟩,
      fun ⟨y, he⟩ ↦ List.mem_iff_getElem.mpr ⟨y.1, y.2, he⟩⟩) m
  have _ := h1.1
  let mkQm := Submodule.liftQ ((I ^ m).restrictScalars K) ((maximalIdeal R ^ m).restrictScalars K).mkQ
    fun a ha ↦ (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.pow_right_mono hI_le m ha)
  have hsurj : Function.Surjective mkQm := fun x ↦ by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x; exact ⟨Submodule.Quotient.mk a, rfl⟩
  exact ⟨Module.Finite.of_surjective mkQm hsurj,
    (LinearMap.finrank_le_finrank_of_surjective hsurj).trans h1.2⟩

end HilbertBound2

end Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
