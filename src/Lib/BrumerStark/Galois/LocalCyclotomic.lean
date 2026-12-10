module

public import Lib.BrumerStark.Galois.ArtinRecipChar
public import Lib.ClassField.Places.ValuationSubrings
import Lib.ClassField.Global.ArtinMap
import Lib.ClassField.Global.ArtinReciprocity
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic

/-!
# Local Cyclotomic Reciprocity on `localArtin`

Computes the `ℓ`-adic cyclotomic character on local Artin symbols at places `v ∣ ℓ`:
* `isAdicContinuousChar_cyclotomicChar`: `New.cyclotomicChar New.Ω ℓ` is `𝔪`-adically continuous.
* `rat_finPlace_eq_span_of_prime` / `below_rat_eq_placeOfEmb_rat`: uniqueness of the finite place
  of `ℚ` above a rational prime `p`.
* `cyclotomicChar_artinAt_rat`: on `(LocInt v_ℓ)ˣ` over `ℚ`, `charLift ε_ℓ (artinAt v_ℓ u) = φ_ℚ u`.
* `cyclotomicChar_artinAt`: on `(LocInt v)ˣ` over any number field `K` (`v ∣ ℓ`),
  `charLift ε_ℓ (artinAt v u) = φ_ℚ (localNorm ℚ v u)` (via `New.artinMap_map_adeleNorm`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped NumberField

namespace Lib.BrumerStark.Galois

instance (ℓ : ℕ) [Fact ℓ.Prime] : New.PadicField ℚ_[ℓ] ℓ where

/-- The `ℓ`-adic cyclotomic character on `Gal(New.Ω/K)` is `(ℓ)`-adically continuous. -/
lemma isAdicContinuousChar_cyclotomicChar (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K]
    [NumberField K] [Algebra K New.Ω] :
    IsAdicContinuousChar (New.cyclotomicChar (Γ := Gal(New.Ω/K)) New.Ω ℓ) := by
  intro n
  have hset : {g : Gal(New.Ω/K) |
      (New.cyclotomicChar New.Ω ℓ g : ℤ_[ℓ]) - 1 ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] ^ n} =
      (fun g : Gal(New.Ω/K) ↦ (New.cyclotomicChar New.Ω ℓ g : ℤ_[ℓ]) - 1) ⁻¹'
        Metric.closedBall (0 : ℤ_[ℓ]) ((ℓ : ℝ) ^ (-(n : ℤ))) := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
      PadicInt.norm_le_pow_iff_mem_span_pow]
  rw [hset]
  have hr : ((ℓ : ℝ) ^ (-(n : ℤ))) ≠ 0 :=
    (zpow_pos (Nat.cast_pos.mpr (Fact.out : ℓ.Prime).pos) _).ne'
  exact (IsUltrametricDist.isOpen_closedBall (0 : ℤ_[ℓ]) hr).preimage
    ((Units.continuous_val.comp (New.continuous_cyclotomicChar ℓ)).sub continuous_const)

private lemma rat_span_prime_isMaximal {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : 𝓞 ℚ)}).IsMaximal := by
  have hmax_int : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have hmap : Ideal.map Rat.ringOfIntegersEquiv.toRingHom (Ideal.span {(p : 𝓞 ℚ)}) =
      Ideal.span {(p : ℤ)} := by rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hpre : Ideal.comap Rat.ringOfIntegersEquiv.toRingHom (Ideal.span {(p : ℤ)}) =
      Ideal.span {(p : 𝓞 ℚ)} := by
    rw [← hmap, Ideal.comap_map_of_bijective Rat.ringOfIntegersEquiv.toRingHom Rat.ringOfIntegersEquiv.bijective]
  exact hpre ▸ Ideal.comap_isMaximal_of_surjective Rat.ringOfIntegersEquiv.toRingHom
    Rat.ringOfIntegersEquiv.surjective (K := Ideal.span {(p : ℤ)})

/-- In `𝓞 ℚ`, any height-1 prime ideal containing a rational prime `p` equals `Ideal.span {p}`. -/
lemma rat_finPlace_eq_span_of_prime {p : ℕ} (hp : p.Prime) {w : New.FinPlace ℚ}
    (hw : (p : 𝓞 ℚ) ∈ w.asIdeal) : w.asIdeal = Ideal.span {(p : 𝓞 ℚ)} :=
  ((rat_span_prime_isMaximal hp).eq_of_le w.isPrime.ne_top
    ((Ideal.span_singleton_le_iff_mem w.asIdeal).mpr hw)).symm

/-- For any number field `K` and finite place `v ∣ ℓ`, `v.below ℚ = placeOfEmb (algebraMap ℚ ℚ_[ℓ])`. -/
lemma below_rat_eq_placeOfEmb_rat {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K]
    {v : New.FinPlace K} (hv : (ℓ : 𝓞 K) ∈ v.asIdeal) :
    v.below ℚ = New.placeOfEmb (algebraMap ℚ ℚ_[ℓ]) := by
  apply HeightOneSpectrum.ext
  have h1 : (ℓ : 𝓞 ℚ) ∈ (v.below ℚ).asIdeal := by
    change algebraMap (𝓞 ℚ) (𝓞 K) (ℓ : 𝓞 ℚ) ∈ v.asIdeal; simpa using hv
  exact (rat_finPlace_eq_span_of_prime Fact.out h1).trans
    (rat_finPlace_eq_span_of_prime Fact.out (New.natCast_mem_placeOfEmb (algebraMap ℚ ℚ_[ℓ]))).symm

/-- For a prime `p : ℕ`, the unique height-1 prime of `𝓞 ℚ` above `p`. -/
private def ratPlaceOfPrime {p : ℕ} (hp : p.Prime) : New.FinPlace ℚ where
  asIdeal := Ideal.span {(p : 𝓞 ℚ)}
  isPrime := (rat_span_prime_isMaximal hp).isPrime
  ne_bot := by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hp.ne_zero

private lemma ratPlaceOfPrime_q {p : ℕ} (hp : p.Prime) : (ratPlaceOfPrime hp).q = p := by
  change Ideal.absNorm (Ideal.span {(p : 𝓞 ℚ)}) = p
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  let e : (𝓞 ℚ ⧸ Ideal.span {(p : 𝓞 ℚ)}) ≃+* (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
    Ideal.quotientEquiv (Ideal.span {(p : 𝓞 ℚ)}) (Ideal.span {(p : ℤ)})
      Rat.ringOfIntegersEquiv (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
  rw [Nat.card_congr e.toEquiv, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv,
    Nat.card_zmod]

private lemma ratPlaceOfPrime_v_prime {p : ℕ} (hp : p.Prime) :
    Valued.v (algebraMap ℚ (New.LocField (ratPlaceOfPrime hp)) (p : ℚ)) = WithZero.exp (-1) := by
  have h1 := New.v_algebraMap_eq_intValuation (w := ratPlaceOfPrime hp) (p : 𝓞 ℚ)
  simpa using h1.trans (HeightOneSpectrum.intValuation_singleton (ratPlaceOfPrime hp)
    (Nat.cast_ne_zero.mpr hp.ne_zero) rfl)

/-- Over `ℚ`, the `ℓ`-adic cyclotomic character on `artinAt v_ℓ u` for local units `u` equals the
canonical embedding `φ_ℚ : LocField v_ℓ →+* ℚ_[ℓ]` applied to `u`. -/
theorem cyclotomicChar_artinAt_rat {ℓ : ℕ} [Fact ℓ.Prime]
    (u : (New.LocField (New.placeOfEmb (algebraMap ℚ ℚ_[ℓ])))ˣ) (hu : Valued.v u.1 = 1) :
    ((charLift (isAdicContinuousChar_cyclotomicChar ℓ ℚ)
      (New.artinAt Gal(New.Ω/ℚ) (New.placeOfEmb (algebraMap ℚ ℚ_[ℓ])) u) : ℤ_[ℓ]) : ℚ_[ℓ]) =
      New.placeOfEmbExtension (algebraMap ℚ ℚ_[ℓ]) u.1 := by
  classical
  let vℓ : New.FinPlace ℚ := New.placeOfEmb (algebraMap ℚ ℚ_[ℓ])
  let φℚ : New.LocField vℓ →+* ℚ_[ℓ] := New.placeOfEmbExtension (algebraMap ℚ ℚ_[ℓ])
  let hε := isAdicContinuousChar_cyclotomicChar ℓ ℚ
  -- Step 1: formula holds for every prime `p ≠ ℓ`
  have hprime : ∀ (p : ℕ) (hp : p.Prime), p ≠ ℓ →
      ((charLift hε (New.artinAt Gal(New.Ω/ℚ) vℓ
        (Units.map (algebraMap ℚ (New.LocField vℓ)).toMonoidHom
          (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)))) : ℤ_[ℓ]) : ℚ_[ℓ]) = (p : ℚ_[ℓ]) := by
    intro p hp hpℓ
    let vp : New.FinPlace ℚ := ratPlaceOfPrime hp
    let x : ℚˣ := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hpos : New.IsTotallyPositive (x.1 : ℚ) := fun σ ↦ by
      change 0 < σ (p : ℚ); rw [map_natCast]; exact Nat.cast_pos.mpr hp.pos
    have hglob : New.artinMap Gal(New.Ω/ℚ) (New.principalIdele x) = 1 :=
      New.artinMap_principalIdele_eq_one_of_isTotallyPositive hpos
    have hvp_ne : vp ≠ vℓ := by
      intro hEq
      have hℓ_in : (ℓ : 𝓞 ℚ) ∈ vp.asIdeal := hEq ▸ New.natCast_mem_placeOfEmb (algebraMap ℚ ℚ_[ℓ])
      have hdvd_int : (p : ℤ) ∣ (ℓ : ℤ) := by
        have hmem := Ideal.mem_map_of_mem Rat.ringOfIntegersEquiv.toRingHom hℓ_in
        rw [show Ideal.map Rat.ringOfIntegersEquiv.toRingHom vp.asIdeal = Ideal.span {(p : ℤ)} by
          simp [vp, ratPlaceOfPrime, Ideal.map_span], Ideal.mem_span_singleton] at hmem
        simpa using hmem
      have hdvd : p ∣ ℓ := Int.ofNat_dvd.mp hdvd_int
      exact hpℓ ((Nat.dvd_prime Fact.out).mp hdvd |>.resolve_left hp.ne_one)
    have hout_val : ∀ w ∉ ({vℓ, vp} : Finset (New.FinPlace ℚ)),
        Valued.v ((New.principalIdele x).1 w) = 1 := fun w hw ↦ by
      have hw_ne : w ≠ vp := fun h ↦ hw (by simp [h])
      have hp_not : (p : 𝓞 ℚ) ∉ w.asIdeal := fun hmem ↦
        hw_ne (HeightOneSpectrum.ext (rat_finPlace_eq_span_of_prime hp hmem))
      exact New.v_algebraMap_eq_one hp_not
    have hout_unr : ∀ w ∉ ({vℓ, vp} : Finset (New.FinPlace ℚ)),
        ∀ A : New.ClosurePlace, New.IsPlaceOver A w →
          ∀ g ∈ New.inertiaGroup Gal(New.Ω/ℚ) A, New.cyclotomicChar New.Ω ℓ g = 1 := fun w hw A hA g hg ↦ by
      have hw_ne : w ≠ vℓ := fun h ↦ hw (by simp [h])
      have hℓ_not : (ℓ : 𝓞 ℚ) ∉ w.asIdeal := fun hmem ↦
        hw_ne (HeightOneSpectrum.ext ((rat_finPlace_eq_span_of_prime Fact.out hmem).trans
          (rat_finPlace_eq_span_of_prime Fact.out (New.natCast_mem_placeOfEmb (algebraMap ℚ ℚ_[ℓ]))).symm))
      have hAℓ : A.valuation (ℓ : New.Ω) = 1 := by
        have hle : A.valuation (ℓ : New.Ω) ≤ 1 := by
          rw [A.valuation_le_one_iff]
          exact New.Cohomology.algebraMap_ringOfIntegers_mem A (ℓ : 𝓞 ℚ)
        refine le_antisymm hle (le_of_not_gt fun hlt ↦ hℓ_not ?_)
        exact (hA (ℓ : 𝓞 ℚ)).mp (by simpa using hlt)
      exact New.cyclotomicChar_eq_one_of_mem_inertiaGroup ℓ hg hAℓ
    have hprod := charLift_artinMap_eq_prod hε ({vℓ, vp} : Finset (New.FinPlace ℚ))
      (New.principalIdele x) hout_val hout_unr
    rw [hglob, map_one, Finset.prod_pair hvp_ne.symm] at hprod
    have hvp_unif : Valued.v (New.ideleAt vp (New.principalIdele x)).1 = WithZero.exp (-1) := by
      have hid : (New.ideleAt vp (New.principalIdele x)).1 = algebraMap ℚ (New.LocField vp) (p : ℚ) := by
        simp [New.ideleAt, New.principalIdele, x]
      rw [hid]; exact ratPlaceOfPrime_v_prime hp
    obtain ⟨frob, hfrob, hlocal⟩ :=
      vp.isPlaceOver_placeOver.exists_isFrob_localArtin_eq_inv (Γ := Gal(New.Ω/ℚ)) hvp_unif
    have hart_vp : New.artinAt Gal(New.Ω/ℚ) vp (New.ideleAt vp (New.principalIdele x)) = ↑(frob : Gal(New.Ω/ℚ))⁻¹ :=
      vp.isPlaceOver_placeOver.artinAt_eq_of_localArtin_eq hlocal
    have hAℓ_vp : (New.placeOver vp).valuation (ℓ : New.Ω) = 1 := by
      have hℓ_not : (ℓ : 𝓞 ℚ) ∉ vp.asIdeal := fun hmem ↦
        hvp_ne (HeightOneSpectrum.ext ((rat_finPlace_eq_span_of_prime Fact.out hmem).trans
          (rat_finPlace_eq_span_of_prime Fact.out (New.natCast_mem_placeOfEmb (algebraMap ℚ ℚ_[ℓ]))).symm))
      have hle : (New.placeOver vp).valuation (ℓ : New.Ω) ≤ 1 := by
        rw [(New.placeOver vp).valuation_le_one_iff]
        exact New.Cohomology.algebraMap_ringOfIntegers_mem (New.placeOver vp) (ℓ : 𝓞 ℚ)
      refine le_antisymm hle (le_of_not_gt fun hlt ↦ hℓ_not ?_)
      exact (vp.isPlaceOver_placeOver (ℓ : 𝓞 ℚ)).mp (by simpa using hlt)
    have hfrob_val : (New.cyclotomicChar New.Ω ℓ (frob : Gal(New.Ω/ℚ)) : ℤ_[ℓ]) = p := by
      rw [hfrob.cyclotomicChar_eq ℓ hAℓ_vp, ratPlaceOfPrime_q hp]
    rw [hart_vp, charLift_mk, map_inv] at hprod
    have hEq_u : charLift hε (New.artinAt Gal(New.Ω/ℚ) vℓ (New.ideleAt vℓ (New.principalIdele x))) =
        New.cyclotomicChar New.Ω ℓ (frob : Gal(New.Ω/ℚ)) := eq_of_mul_inv_eq_one hprod.symm
    have hEq_val := congrArg (fun z : ℤ_[ℓ]ˣ ↦ ((z : ℤ_[ℓ]) : ℚ_[ℓ])) hEq_u
    have hidele : New.ideleAt vℓ (New.principalIdele x) =
        Units.map (algebraMap ℚ (New.LocField vℓ)).toMonoidHom x :=
      Units.ext (by simp [New.ideleAt, New.principalIdele])
    rw [hidele] at hEq_val
    simpa [hfrob_val, x] using hEq_val
  -- Step 2: extend multiplicatively to all positive integers coprime to `ℓ`
  have hnat : ∀ (n : ℕ) (hn : 0 < n), ℓ.Coprime n →
      ((charLift hε (New.artinAt Gal(New.Ω/ℚ) vℓ
        (Units.map (algebraMap ℚ (New.LocField vℓ)).toMonoidHom
          (Units.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr hn.ne')))) : ℤ_[ℓ]) : ℚ_[ℓ]) = (n : ℚ_[ℓ]) := by
    intro n
    induction n using Nat.recOnPosPrimePosCoprime with
    | prime_pow p k hp hk =>
      intro hpos hcop
      have hpℓ : p ≠ ℓ := fun hEq ↦ by
        rw [hEq] at hcop
        exact (Fact.out : ℓ.Prime).ne_one (by simpa [Nat.Coprime] using hcop.coprime_dvd_right (dvd_pow_self _ hk.ne'))
      have hpow_u : Units.map (algebraMap ℚ (New.LocField vℓ)).toMonoidHom
          (Units.mk0 ((p ^ k : ℕ) : ℚ) (Nat.cast_ne_zero.mpr hpos.ne')) =
          (Units.map (algebraMap ℚ (New.LocField vℓ)).toMonoidHom
            (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero))) ^ k := by
        apply Units.ext; simp
      rw [hpow_u, map_pow, map_pow, Units.val_pow_eq_pow_val, PadicInt.coe_pow, hprime p hp hpℓ]
      simp
    | zero => intro h; omega
    | one => intro _ _; simp
    | coprime a b ha hb _ iha ihb =>
      intro hpos hcop
      have ha0 : 0 < a := by omega
      have hb0 : 0 < b := by omega
      have hmul_u : Units.map (algebraMap ℚ (New.LocField vℓ)).toMonoidHom
          (Units.mk0 (((a * b : ℕ) : ℚ)) (Nat.cast_ne_zero.mpr hpos.ne')) =
          Units.map (algebraMap ℚ (New.LocField vℓ)).toMonoidHom (Units.mk0 (a : ℚ) (Nat.cast_ne_zero.mpr ha0.ne')) *
          Units.map (algebraMap ℚ (New.LocField vℓ)).toMonoidHom (Units.mk0 (b : ℚ) (Nat.cast_ne_zero.mpr hb0.ne')) := by
        apply Units.ext; simp
      rw [hmul_u, map_mul, map_mul, Units.val_mul, PadicInt.coe_mul,
        iha ha0 (hcop.coprime_dvd_right (dvd_mul_right a b)),
        ihb hb0 (hcop.coprime_dvd_right (dvd_mul_left b a))]
      simp
  -- Step 3: approximate `u` mod `ℓ ^ r` by positive integers coprime to `ℓ`
  have hnorm_u : ‖φℚ u.1‖ = 1 := by
    have heq := (New.valuation_comap_placeOfEmbExtension_isEquiv (algebraMap ℚ ℚ_[ℓ])).eq_iff (r := u.1) (s := 1)
    simpa [hu, map_one] using congrArg NNReal.toReal (heq.mpr (by simpa using hu))
  let zu : ℤ_[ℓ] := ⟨φℚ u.1, le_of_eq hnorm_u⟩
  have hzu_coe : (zu : ℚ_[ℓ]) = φℚ u.1 := rfl
  rw [← hzu_coe]
  refine congrArg (fun z : ℤ_[ℓ] ↦ (z : ℚ_[ℓ])) ?_
  rw [← sub_eq_zero]
  refine (inferInstance : IsHausdorff (IsLocalRing.maximalIdeal ℤ_[ℓ]) ℤ_[ℓ]).haus _ fun r ↦ ?_
  rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]
  let _ : TopologicalSpace (ℤ_[ℓ] ⧸ IsLocalRing.maximalIdeal ℤ_[ℓ] ^ r)ˣ := ⊥
  let ψ := (charModLift hε r).comp (New.artinAt Gal(New.Ω/ℚ) vℓ)
  have hψ_cont : Continuous ψ :=
    (continuous_charModLift_discrete hε r).comp
      (New.continuous_hom_locField_units (New.artinAt Gal(New.Ω/ℚ) vℓ))
  have hval_nhds : (Units.val : (New.LocField vℓ)ˣ → New.LocField vℓ) '' (ψ.ker : Set _) ∈
      nhds (1 : New.LocField vℓ) :=
    (Units.isOpenEmbedding_val.isOpenMap _ (hψ_cont.isOpen_preimage {1} trivial)).mem_nhds
      ⟨1, by simp, rfl⟩
  have hzero_nhds : {z : New.LocField vℓ | z + 1 ∈ (Units.val : (New.LocField vℓ)ˣ → New.LocField vℓ) '' (ψ.ker : Set _)} ∈
      nhds (0 : New.LocField vℓ) :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using hval_nhds)
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hzero_nhds
  have hγ_emb_ne : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 :=
    (map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective).mpr γ.ne_zero
  rcases WithZero.ne_zero_iff_exists.mp hγ_emb_ne with ⟨g₀, hg₀⟩
  let R : ℕ := max r (Int.toNat (-g₀.toAdd) + 1)
  have hℓ_vlt : Valued.v ((ℓ : ℚ) : New.LocField vℓ) < 1 := by
    have h1 := New.v_algebraMap_eq_intValuation (w := vℓ) (ℓ : 𝓞 ℚ)
    have h2 : vℓ.intValuation (ℓ : 𝓞 ℚ) < 1 :=
      (HeightOneSpectrum.intValuation_lt_one_iff_mem _ _).mpr
        (New.natCast_mem_placeOfEmb (algebraMap ℚ ℚ_[ℓ]))
    simpa using h1.trans_lt h2
  have hℓ_vle : Valued.v ((ℓ : ℚ) : New.LocField vℓ) ≤ WithZero.exp (-1 : ℤ) := by
    by_cases h0 : Valued.v ((ℓ : ℚ) : New.LocField vℓ) = 0
    · rw [h0]; exact zero_le
    · rcases WithZero.ne_zero_iff_exists.mp h0 with ⟨k, hk⟩
      have hk' : WithZero.exp k.toAdd = Valued.v ((ℓ : ℚ) : New.LocField vℓ) := hk
      rw [← hk'] at hℓ_vlt ⊢; rw [WithZero.exp_le_exp]
      have : k.toAdd < 0 := by simpa [← WithZero.exp_zero, WithZero.exp_lt_exp] using hℓ_vlt
      omega
  have hR_lt : Valued.v (((ℓ : ℚ) : New.LocField vℓ) ^ (R + 1)) <
      MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
    calc Valued.v (((ℓ : ℚ) : New.LocField vℓ) ^ (R + 1))
        = Valued.v ((ℓ : ℚ) : New.LocField vℓ) ^ (R + 1) := map_pow _ _ _
      _ ≤ WithZero.exp (-1 : ℤ) ^ (R + 1) := pow_le_pow_left' hℓ_vle _
      _ = WithZero.exp (-(R + 1 : ℤ)) := by rw [← WithZero.exp_nsmul]; congr 1; simp
      _ < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
          rw [← hg₀]; change WithZero.exp _ < WithZero.exp g₀.toAdd
          rw [WithZero.exp_lt_exp]; omega
  let n : ℕ := (PadicInt.toZModPow (R + 1) zu).val + ℓ ^ (R + 1)
  have hn_pos : 0 < n := by
    have : 0 < ℓ ^ (R + 1) := pow_pos (Fact.out : ℓ.Prime).pos _
    omega
  have hzu_sub_n : (ℓ : ℤ_[ℓ]) ^ (R + 1) ∣ zu - (n : ℤ_[ℓ]) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow (R + 1), RingHom.mem_ker,
      map_sub, map_natCast, show (n : ZMod (ℓ ^ (R + 1))) = PadicInt.toZModPow (R + 1) zu by
        simp only [n, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero], sub_self]
  have hn_cop : ℓ.Coprime n := by
    refine ((Fact.out : ℓ.Prime).coprime_iff_not_dvd).mpr fun hdvd ↦ ?_
    obtain ⟨c, hc⟩ := hdvd
    have hℓ_dvd_zu : (ℓ : ℤ_[ℓ]) ∣ zu := by
      have h1 : (ℓ : ℤ_[ℓ]) ∣ zu - (n : ℤ_[ℓ]) :=
        dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero R)) hzu_sub_n
      have h2 : (ℓ : ℤ_[ℓ]) ∣ (n : ℤ_[ℓ]) := ⟨c, by simp [hc]⟩
      simpa using dvd_add h1 h2
    have hlt : ‖(zu : ℚ_[ℓ])‖ < 1 := (PadicInt.norm_lt_one_iff_dvd zu).mpr hℓ_dvd_zu
    exact hlt.ne hnorm_u
  let nu : (New.LocField vℓ)ˣ :=
    Units.map (algebraMap ℚ (New.LocField vℓ)).toMonoidHom
      (Units.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr hn_pos.ne'))
  have hnu_val : Valued.v nu.1 = 1 := by
    have hnot : (n : 𝓞 ℚ) ∉ vℓ.asIdeal := by
      intro hmem
      have hmem' := Ideal.mem_map_of_mem Rat.ringOfIntegersEquiv.toRingHom hmem
      rw [rat_finPlace_eq_span_of_prime Fact.out (New.natCast_mem_placeOfEmb (algebraMap ℚ ℚ_[ℓ])),
        Ideal.map_span, Set.image_singleton, map_natCast, Ideal.mem_span_singleton] at hmem'
      have hdvd : ℓ ∣ n := Int.ofNat_dvd.mp (by simpa using hmem')
      exact (Fact.out : ℓ.Prime).ne_one (by simpa [Nat.Coprime] using hn_cop.coprime_dvd_right hdvd)
    simpa [nu] using New.v_algebraMap_eq_one hnot
  have hφ_sub : ‖φℚ ((u * nu⁻¹).1 - 1)‖ ≤ ‖φℚ (((ℓ : ℚ) : New.LocField vℓ) ^ (R + 1))‖ := by
    have hφ_nu : φℚ nu.1 = (n : ℚ_[ℓ]) := by simp [nu, φℚ]
    have hnorm_nu : ‖(n : ℚ_[ℓ])‖ = 1 := by
      rw [← hφ_nu]
      have heq := (New.valuation_comap_placeOfEmbExtension_isEquiv (algebraMap ℚ ℚ_[ℓ])).eq_iff (r := nu.1) (s := 1)
      have h1 := congrArg NNReal.toReal (heq.mpr (by simpa using hnu_val))
      simpa only [Valuation.comap_apply, NormedField.valuation_apply, coe_nnNorm,
        NNReal.coe_one, map_one] using h1
    have hsub_eq : φℚ ((u * nu⁻¹).1 - 1) = (φℚ u.1 - (n : ℚ_[ℓ])) * (n : ℚ_[ℓ])⁻¹ := by
      rw [map_sub, map_one, Units.val_mul, map_mul, show φℚ (nu⁻¹).1 = (n : ℚ_[ℓ])⁻¹ by
        have := congrArg φℚ (Units.mul_inv nu)
        rw [map_mul, map_one, hφ_nu] at this
        exact eq_inv_of_mul_eq_one_right this, sub_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne')]
    rw [hsub_eq, norm_mul, norm_inv, hnorm_nu, inv_one, mul_one]
    obtain ⟨q, hq⟩ := hzu_sub_n
    have hcast : φℚ u.1 - (n : ℚ_[ℓ]) = ((ℓ : ℚ_[ℓ]) ^ (R + 1)) * (q : ℚ_[ℓ]) := by
      have := congrArg ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) hq; simpa [hzu_coe] using this
    rw [hcast, norm_mul, map_pow, show φℚ ((ℓ : ℚ) : New.LocField vℓ) = (ℓ : ℚ_[ℓ]) by simp [φℚ]]
    exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one q)
  have hv_le : Valued.v ((u * nu⁻¹).1 - 1) ≤ Valued.v (((ℓ : ℚ) : New.LocField vℓ) ^ (R + 1)) :=
    (New.valuation_comap_placeOfEmbExtension_isEquiv (algebraMap ℚ ℚ_[ℓ]) _ _).mp
      (NNReal.coe_le_coe.mp hφ_sub)
  have hker_un : u * nu⁻¹ ∈ ψ.ker := by
    have hlt : Valued.v.restrict ((u * nu⁻¹).1 - 1) < γ.1 := by
      rw [Valuation.restrict_lt_iff_lt_embedding]
      exact hv_le.trans_lt hR_lt
    obtain ⟨w, hw_ker, hw_val⟩ := hγ hlt
    exact (Units.ext (by simpa [sub_add_cancel] using hw_val) : w = u * nu⁻¹) ▸ hw_ker
  have hmod_eq : (charLift hε (New.artinAt Gal(New.Ω/ℚ) vℓ u) : ℤ_[ℓ]) -
      (charLift hε (New.artinAt Gal(New.Ω/ℚ) vℓ nu) : ℤ_[ℓ]) ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] ^ r := by
    have h1 : ψ u = ψ nu := eq_of_mul_inv_eq_one (by simpa [map_mul, map_inv] using MonoidHom.mem_ker.mp hker_un)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, charModLift_eq_map_charLift,
      charModLift_eq_map_charLift] at h1
    exact Ideal.Quotient.eq.mp (congrArg Units.val h1)
  have hnu_eq : (charLift hε (New.artinAt Gal(New.Ω/ℚ) vℓ nu) : ℤ_[ℓ]) = (n : ℤ_[ℓ]) :=
    PadicInt.coe_inj.mp (by simpa [nu] using hnat n hn_pos hn_cop)
  have hsub_r : (n : ℤ_[ℓ]) - zu ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] ^ r := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have hdvd : (ℓ : ℤ_[ℓ]) ^ r ∣ (ℓ : ℤ_[ℓ]) ^ (R + 1) := pow_dvd_pow _ (by omega)
    exact dvd_neg.mp (by simpa [neg_sub] using dvd_trans hdvd hzu_sub_n)
  rw [hnu_eq] at hmod_eq
  simpa [sub_add_sub_cancel] using Ideal.add_mem _ hmod_eq hsub_r

/-- Over any number field `K` and finite place `v ∣ ℓ`, `charLift ε_ℓ (artinAt v u)` equals
`φ_ℚ (localNorm ℚ v u)` on local units `u ∈ (LocInt v)ˣ`. -/
theorem cyclotomicChar_artinAt {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K]
    [Algebra K New.Ω] {v : New.FinPlace K} (hv : (ℓ : 𝓞 K) ∈ v.asIdeal)
    (u : (New.LocField v)ˣ) (hu : Valued.v u.1 = 1) :
    ((charLift (isAdicContinuousChar_cyclotomicChar ℓ K) (New.artinAt Gal(New.Ω/K) v u) : ℤ_[ℓ]) : ℚ_[ℓ]) =
      New.placeOfEmbExtension (algebraMap ℚ ℚ_[ℓ])
        (cast (congrArg New.LocField (below_rat_eq_placeOfEmb_rat hv)) (New.localNorm ℚ v u).1) := by
  obtain ⟨g', hg'⟩ := QuotientGroup.mk_surjective (New.artinAt Gal(New.Ω/K) v u)
  let g : Gal(New.Ω/ℚ) := g'.restrictScalars ℚ
  have hnorm_art : New.artinMap Gal(New.Ω/ℚ) ((New.locIdele v u).map (New.adeleNorm ℚ K)) = g :=
    New.artinMap_map_adeleNorm (K := ℚ) (L := K) (Γ := Gal(New.Ω/ℚ)) (Γ' := Gal(New.Ω/K))
      (by rw [New.artinMap_locIdele, ← hg']) (RingHom.id New.Ω)
      (fun x ↦ by simp [IsScalarTower.algebraMap_apply ℚ K New.Ω]) (fun _ ↦ rfl)
  rw [New.adeleNorm_locIdele, New.artinMap_locIdele] at hnorm_art
  have hcyc_eq : New.cyclotomicChar New.Ω ℓ g' = New.cyclotomicChar New.Ω ℓ g :=
    New.cyclotomicChar_eq_of_equivariant ℓ (j := RingHom.id New.Ω) (fun _ ↦ rfl)
  have hval_norm : Valued.v (New.localNorm ℚ v u).1 = 1 := by
    have hle : ∀ y : (New.LocField v)ˣ, Valued.v y.1 = 1 → Valued.v (New.localNorm ℚ v y).1 ≤ 1 := by
      intro y hy
      have hmem : (New.locIdele v y).1 ∈ New.Ô K := New.mem_Ô.mpr fun w ↦ by
        by_cases hw : w = v
        · subst hw; simpa [New.locIdele_apply_self] using hy.le
        · simp [New.locIdele_apply_of_ne hw]
      have h2 := congrArg (fun a : (New.𝔸f ℚ)ˣ ↦ a.1 (v.below ℚ)) (New.adeleNorm_locIdele (K := ℚ) v y)
      rw [New.locIdele_apply_self] at h2
      exact h2 ▸ New.mem_Ô.mp (New.adeleNorm_mem_Ô hmem) (v.below ℚ)
    have hle1 := hle u hu
    have hle2 := hle u⁻¹ (by simp [hu])
    have hpos : (0 : WithZero (Multiplicative ℤ)) < Valued.v (New.localNorm ℚ v u).1 :=
      pos_iff_ne_zero.mpr (Valued.v.ne_zero_iff.mpr (New.localNorm ℚ v u).ne_zero)
    rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀, inv_le_one₀ hpos] at hle2
    exact le_antisymm hle1 hle2
  have hbel := below_rat_eq_placeOfEmb_rat hv
  have haux : ∀ (vq : New.FinPlace ℚ) (h : vq = New.placeOfEmb (algebraMap ℚ ℚ_[ℓ]))
      (y : (New.LocField vq)ˣ),
      New.artinAt Gal(New.Ω/ℚ) vq y = g → Valued.v y.1 = 1 →
      ((charLift (isAdicContinuousChar_cyclotomicChar ℓ ℚ) g : ℤ_[ℓ]) : ℚ_[ℓ]) =
        New.placeOfEmbExtension (algebraMap ℚ ℚ_[ℓ]) (cast (congrArg New.LocField h) y.1) := by
    rintro _ rfl y hy hvy
    simpa [hy] using cyclotomicChar_artinAt_rat y hvy
  rw [← hg', charLift_mk, hcyc_eq]
  exact haux (v.below ℚ) hbel (New.localNorm ℚ v u) hnorm_art hval_norm

end Lib.BrumerStark.Galois
