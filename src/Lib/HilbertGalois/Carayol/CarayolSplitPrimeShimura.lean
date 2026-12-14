module

public import Lib.BrumerStark.Statement.GoodBase
public import Lib.HilbertGalois.Carayol.ExistsCarayolHodgeTate
public import Lib.HilbertGalois.Interface.QuaternionJL
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

/-!
# Split-prime Carayol Shimura realization contract (`CarayolSplitPrimeShimuraProp`)

Defines `CarayolSplitPrimeShimuraProp` over totally real good base fields `Lib.BrumerStark.GoodBase F`
and quaternion algebras ramified at a single place `v₀ ∣ ℓ`, together with the internal
`HasSiblingPlace` helper API (used by `CarayolExpandingNorm` / `hasMultiplicativeNorm_of_expanding`
and discharged unconditionally for every place of a `GoodBase` field via `hasSiblingPlace_of_goodBase`).
-/

@[expose] public section

noncomputable section

open NumberField Matrix Polynomial
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

/-- A finite place `v` of `F` has a distinct sibling place `v' ≠ v` over the same rational prime
`p = v.q.minFac` (ensuring a second prime of `E_d` over `p` for `hasMultiplicativeNorm_of_expanding`). -/
def HasSiblingPlace {F : Type} [Field F] [NumberField F] (v : New.FinPlace F) : Prop :=
  ∃ v' : New.FinPlace F, v' ≠ v ∧ (v.q.minFac : 𝓞 F) ∈ v'.asIdeal

/-- **Split-prime Carayol Shimura contract**: attaches a continuous trace-nondegenerate 2D `ℓ`-adic
Galois representation over a totally real good base field `F` (`Lib.BrumerStark.GoodBase F`) to any
nonzero indefinite Shimura-curve eigenform on a quaternion algebra ramified at a single finite place
`v₀ ∣ ℓ`, with unramified Frobenius traces/determinants away from `S ∪ {v ∣ ℓ}` and crystallinity,
`HasJumpsAtEmb`, and `PolyKillsAt` at the spherical place `u ∣ ℓ` induced by `τ₀`. -/
def CarayolSplitPrimeShimuraProp : Prop :=
  ∀ (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω],
    Lib.BrumerStark.GoodBase F →
    ∀ (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀),
    D.IsIndefiniteCurveQuat τ₀ →
    (∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀}) →
    ∀ (φ : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (k : ℕ), 2 ≤ k →
    ∀ (w : QuatWeight F),
    (∀ τ : InfinitePlace F, 2 ≤ w.k τ) →
    3 ≤ w.k τ₀ →
    (∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ)) →
    ∀ (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic),
    IsOpen (K : Set D.QuatAdelic) →
    K ≤ D.adelicOrderUnits 𝒪 →
    ∀ (S : Finset (New.FinPlace F)),
    (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S →
      IsMaximalCompactAt D K v (φ v hv)) →
    ∀ (f_D : IndefQuatFn D τ₀ w),
    f_D ∈ IndefQuatForms D τ₀ hsplit w K →
    f_D ≠ 0 →
    ∀ (a_T a_S : New.FinPlace F → ℂ),
    (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S →
      indefQuatHeckeT D v (φ v hv) K f_D = a_T v • f_D) →
    (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S → ∀ z : UpperHalfPlane,
      quatRightTranslate (D.diagAtPlace v (φ v hv) (New.uniformizer v) (New.uniformizer v))
        (f_D z) = a_S v • f_D z) →
    (New.inducedPrime (p := ℓ) τ₀.embedding ∉ S) →
    D.IsSplitAtFinPlace (New.inducedPrime (p := ℓ) τ₀.embedding) →
    w.k τ₀ = k →
    ∃ ρ : New.GalRep ℓ F (Fin 2),
      Continuous ρ ∧
      New.IsTraceNondeg ρ ∧
      (∀ v : New.FinPlace F, D.IsSplitAtFinPlace v → v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
          (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, ρ g = 1) ∧
          (∀ s : Gal(New.Ω/F), New.IsFrob A v.q s⁻¹ →
            Matrix.trace (ρ s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = New.ιℓ (a_T v) ∧
            (ρ s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det =
              New.ιℓ ((v.q : ℂ) * a_S v))) ∧
      (∀ u : New.FinPlace F, (ℓ : 𝓞 F) ∈ u.asIdeal →
        New.inducedPrime (p := ℓ) τ₀.embedding = u →
        D.IsSplitAtFinPlace u → u ∉ S →
        (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u →
          w.k τ = k ∧ w.detPow τ = 0) →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A u →
          New.GaloisRep.IsGoodAt ρ A ∧
          HasJumpsAtEmb ρ A τ₀.embedding ({0, (k : ℤ) - 1} : Multiset ℤ) ∧
          ∀ s : Gal(New.Ω/F), New.IsFrob A u.q s⁻¹ →
            New.GaloisRep.PolyKillsAt ρ A s
              (Polynomial.X ^ 2 - Polynomial.C (New.ιℓ (a_T u)) * Polynomial.X +
                Polynomial.C (New.ιℓ ((u.q : ℂ) * a_S u))))

section SiblingPlaceHelpers

variable {F : Type} [Field F] [NumberField F]

/-- If `v ≠ v'` both lie over the same rational prime `p`, then `HasSiblingPlace v` holds. -/
theorem hasSiblingPlace_of_ne_prime {p : ℕ} (hp : p.Prime) {v v' : New.FinPlace F}
    (hne : v' ≠ v) (hv : (p : 𝓞 F) ∈ v.asIdeal) (hv' : (p : 𝓞 F) ∈ v'.asIdeal) :
    HasSiblingPlace v := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  let : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  have hp0 : ((p : ℕ) : 𝓞 F ⧸ v.asIdeal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
    exact hv
  have hrc_dvd : ringChar (𝓞 F ⧸ v.asIdeal) ∣ p := (ringChar.spec _ p).mp hp0
  have hrc_ne_one : ringChar (𝓞 F ⧸ v.asIdeal) ≠ 1 := by
    intro h1
    have h := (ringChar.spec (𝓞 F ⧸ v.asIdeal) 1).mpr (by rw [h1])
    simp at h
  have hrc : ringChar (𝓞 F ⧸ v.asIdeal) = p :=
    (hp.eq_one_or_self_of_dvd _ hrc_dvd).resolve_left hrc_ne_one
  have : CharP (𝓞 F ⧸ v.asIdeal) p := hrc ▸ ringChar.charP _
  obtain ⟨n, -, hcard⟩ := FiniteField.card (𝓞 F ⧸ v.asIdeal) p
  have hq : v.q = p ^ (n : ℕ) := by
    change v.asIdeal.absNorm = p ^ (n : ℕ)
    rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card, hcard]
  have hmin_prime : v.q.minFac.Prime := Nat.minFac_prime v.one_lt_q.ne'
  have hmin_dvd : v.q.minFac ∣ p :=
    hmin_prime.dvd_of_dvd_pow (by rw [← hq]; exact Nat.minFac_dvd v.q)
  have hmin : v.q.minFac = p :=
    (hp.eq_one_or_self_of_dvd _ hmin_dvd).resolve_left hmin_prime.ne_one
  exact ⟨v', hne, by rwa [hmin]⟩

theorem carayol_prime_le_q_of_mem {F : Type} [Field F] [NumberField F] {v : New.FinPlace F}
    {p : ℕ} [Fact p.Prime] (hpv : (p : 𝓞 F) ∈ v.asIdeal) : p ≤ v.q := by
  rw [v.q_eq_pow_inertiaDeg hpv]
  exact Nat.le_self_pow (fun h0 ↦ v.one_lt_q.ne' (by rw [v.q_eq_pow_inertiaDeg hpv, h0, pow_zero])) p

/-- Any unramified degree-1 finite place (`v.q` prime, `(v.q : 𝓞 F) ∉ v.asIdeal ^ 2`) in a
number field `F` with `[F : ℚ] ≥ 2` admits a distinct sibling place `v' ≠ v` over `v.q`. -/
theorem hasSiblingPlace_of_prime_q_unramified {F : Type} [Field F] [NumberField F]
    (hdeg : 2 ≤ Module.finrank ℚ F) {v : New.FinPlace F}
    (hq : v.q.Prime) (hunram : (v.q : 𝓞 F) ∉ v.asIdeal ^ 2) : HasSiblingPlace v := by
  classical
  let p := v.q; let I : Ideal (𝓞 F) := Ideal.span {(p : 𝓞 F)}
  have hI_ne : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hq.ne_zero)
  have hnorm_I : Ideal.absNorm I = p ^ Module.finrank ℚ F := by
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, NumberField.RingOfIntegers.rank F, Int.natAbs_pow, Int.natAbs_natCast]
  let P := (Ideal.finite_factors hI_ne).toFinset
  let e (w : New.FinPlace F) := (Associates.mk w.asIdeal).count (Associates.mk I).factors
  have hprod : ∏ w ∈ P, w.asIdeal ^ e w = I := (Finset.prod_coe_sort P _).symm.trans
    (Ideal.prod_asIdeal_pow_count_eq hI_ne P fun _ hw ↦ Ideal.count_eq_zero_of_notMem_finite_factors hI_ne hw)
  have h_not_pow : ∀ n : ℕ, I ≠ v.asIdeal ^ n := fun n hn ↦ by
    rcases n with _ | _ | n
    · have := congrArg Ideal.absNorm hn; rw [hnorm_I, pow_zero, map_one] at this
      exact absurd this (one_lt_pow₀ hq.one_lt (by omega : Module.finrank ℚ F ≠ 0)).ne'
    · have := congrArg Ideal.absNorm hn; rw [hnorm_I, pow_one] at this
      have hlt : p < p ^ Module.finrank ℚ F := lt_self_pow₀ hq.one_lt (by omega)
      change p ^ Module.finrank ℚ F = p at this; omega
    · apply hunram; rw [← Ideal.dvd_span_singleton, show Ideal.span {(p : 𝓞 F)} = I from rfl, hn]
      exact pow_dvd_pow v.asIdeal (by omega)
  have h_ex : ∃ v' ∈ P, v' ≠ v := by
    by_contra h_all; push Not at h_all
    by_cases hvP : v ∈ P
    · rw [Finset.prod_eq_single v (fun w hw hne ↦ absurd (h_all w hw) hne) (fun h ↦ absurd hvP h)] at hprod
      exact h_not_pow (e v) hprod.symm
    · have : P = ∅ := Finset.eq_empty_of_forall_notMem fun w hw ↦ hvP (h_all w hw ▸ hw)
      rw [this, Finset.prod_empty] at hprod; exact h_not_pow 0 hprod.symm
  obtain ⟨v', hv'P, hv'_ne⟩ := h_ex
  exact hasSiblingPlace_of_ne_prime hq hv'_ne (Ideal.absNorm_mem v.asIdeal)
    ((Ideal.dvd_iff_le.mp ((Ideal.finite_factors hI_ne).mem_toFinset.mp hv'P)) (Ideal.subset_span rfl))

lemma carayol_minFac_eq_of_mem {F : Type} [Field F] [NumberField F] {v : New.FinPlace F} {p : ℕ}
    (hp : p.Prime) (hpv : (p : 𝓞 F) ∈ v.asIdeal) : v.q.minFac = p := by
  have : Fact p.Prime := ⟨hp⟩
  exact (hp.eq_one_or_self_of_dvd _ ((Nat.minFac_prime v.one_lt_q.ne').dvd_of_dvd_pow
    (by rw [← v.q_eq_pow_inertiaDeg hpv]; exact Nat.minFac_dvd v.q))).resolve_left (Nat.minFac_prime v.one_lt_q.ne').ne_one

/-- Over a good base field every finite place has a sibling: `v` lies over some rational prime `p`,
and `GoodBase F` provides a second place `v' ≠ v` above `p`. -/
theorem hasSiblingPlace_of_goodBase {F : Type} [Field F] [NumberField F]
    (hGood : Lib.BrumerStark.GoodBase F) (v : New.FinPlace F) : HasSiblingPlace v := by
  obtain ⟨p, -, -, hpv, hp_prime, -⟩ := v.asIdeal.exists_prime_and_absNorm_eq_pow
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨v', hv'_ne, hpv'⟩ := hGood.2 p v hpv
  exact hasSiblingPlace_of_ne_prime hp_prime hv'_ne hpv hpv'

end SiblingPlaceHelpers

end Lib.HilbertGalois.Carayol
