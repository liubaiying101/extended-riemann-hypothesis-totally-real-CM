module

public import Lib.BrumerStark.Assembly.Pillars
public import Lib.BrumerStark.Galois.Irreducibility
public import Lib.BrumerStark.Galois.MinimalPrimes
public import Lib.BrumerStark.Galois.RibetWrench
public import Lib.HilbertGalois.Interface.CarayolShimura
public import Lib.HilbertGalois.Interface.RationalBaseChange
public import Lib.HilbertGalois.Interface.WildOrdinarity
public import Lib.HilbertModularForms.Interface.HilbertNewforms
import Lib.BrumerStark.Galois.DVRClosure
import Lib.BrumerStark.Galois.DetCyclotomic
import Lib.BrumerStark.GroupRingForms.Conductor
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.HilbertModularForms.FiniteDim.IntegralLatticeFG
import Mathlib.Algebra.Order.Star.Int

/-!
# Odd-`ℓ` Galois Pillar Assembly

Proves `oddGaloisPillar_of_seams` from `HilbertNewformProp`, `HilbertGalRepExistenceProp`,
`WildOrdinarityProp`, and `RationalOrdinaryGaloisRepProp`, combining:
* `exists_uniform_dvr_eigensystems` (`MinimalPrimes`) for the uniform finite `S.O`-DVR `O'` and
  injective eigensystem family `eig : Mbar → (E.Ttilde →ₐ[S.O] O')`;
* `isUnit_heckeAlgGen_of_bijOn` (`DVRClosure`) for `ℓ`-ordinarity (`IsUnit (eig f (E.U v))`);
* `hNewf.exists_eigenform_of_heckeAlgHom` to lift each eigensystem to a nonzero cuspidal eigenform;
* `hRat` when `[F : ℚ] = 1`, and `hExist + hWild` when `2 ≤ [F : ℚ]`;
* `irreducible_of_ordinary_eigenform` and `ribet_wrench_of_ordinary_eigenform`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertModularForms
  Lib.HilbertGalois Lib.Iwasawa
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra Matrix nonZeroDivisors IsMulCommutative

namespace Lib.BrumerStark.Galois

/-- Extracts the canonical quotient algebra homomorphism from the global odd-`ℓ` Hecke algebra
`heckeAlgebraOn ... I.M I.hM` to `I.toDatum.Ttilde`, matching the generators `E.T`, `E.U`, and weight `E.k`. -/
private lemma odd_quotHom {ℓ : ℕ} [Fact ℓ.Prime] {F H : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    (S : OddHMFSetup ℓ F H) {m : ℕ} (I : ConcreteOddHeckeInput S m) :
    letI : CommRing (heckeAlgebraOn (I.k : ℤ) (oddFullLevel S) (oddFullChar S)
        (oddHeckePrimes S) I.M I.hM) :=
      commRing_heckeAlgebraOn (I.k : ℤ) (oddFullLevel S) (oddFullChar S) (oddHeckePrimes S) I.M I.hM
    ∃ π : heckeAlgebraOn (I.k : ℤ) (oddFullLevel S) (oddFullChar S) (oddHeckePrimes S) I.M I.hM →ₐ[S.R]
        I.toDatum.Ttilde,
      (∀ v (hv : v ∈ oddHeckePrimes S),
        π (heckeAlgGen (I.k : ℤ) (oddFullLevel S) (oddFullChar S) (oddHeckePrimes S) I.M I.hM ⟨v, hv⟩) =
          I.toDatum.T v) ∧
      (∀ v, I.toDatum.U v = I.toDatum.T v) ∧
      I.toDatum.k = I.k := by
  classical
  unfold ConcreteOddHeckeInput.toDatum assembleDatumFromHecke
  refine ⟨Ideal.Quotient.mkₐ S.R _, fun v hv ↦ ?_, fun _ ↦ rfl, rfl⟩
  simp only [heckeAlgGen, hv, ↓reduceDIte]
  rfl

/-- Prime divisibility characterization of `oddFullLevel S`: `v ∣ oddFullLevel S ↔ v ∈ S.D.T ∨ v ∣ ℓ`. -/
private lemma dvd_oddFullLevel_iff {ℓ : ℕ} [Fact ℓ.Prime] {F H : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    (S : OddHMFSetup ℓ F H) (h𝔠 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ S.𝔠.1 ↔ v ∈ S.Sram)
    (v : HeightOneSpectrum (𝓞 F)) :
    v.asIdeal ∣ (oddFullLevel S).1 ↔ v ∈ S.D.T ∨ (ℓ : 𝓞 F) ∈ v.asIdeal := by
  have hSram_ℓ : ∀ w ∈ S.Sram, (ℓ : 𝓞 F) ∈ w.asIdeal := fun w hw ↦
    by_contra fun h ↦ (S.hSram w).mp hw (S.D.hram w h)
  change v.asIdeal ∣ S.𝔠.1 * (prodIdeal S.D.T).1 * (prodIdeal (oddPprime S)).1 ↔ _
  rw [Ideal.dvd_iff_le, v.isPrime.mul_le, v.isPrime.mul_le, ← Ideal.dvd_iff_le,
    ← Ideal.dvd_iff_le, ← Ideal.dvd_iff_le, h𝔠 v, prime_dvd_prodIdeal_iff,
    prime_dvd_prodIdeal_iff, mem_oddPprime S v]
  constructor
  · rintro ((hram | hT) | ⟨hℓ, -⟩)
    · exact Or.inr (hSram_ℓ v hram)
    · exact Or.inl hT
    · exact Or.inr hℓ
  · rintro (hT | hℓ)
    · exact Or.inl (Or.inr hT)
    · by_cases hram : v ∈ S.Sram
      · exact Or.inl (Or.inl hram)
      · exact Or.inr ⟨hℓ, hram⟩

/-- **Odd-`ℓ` Galois Pillar** assembled from the four frozen seams. -/
theorem oddGaloisPillar_of_seams
    (hNewf : HilbertNewformProp)
    (hExist : HilbertGalRepExistenceProp)
    (hWild : WildOrdinarityProp)
    (hRat : RationalOrdinaryGaloisRepProp) :
    OddGaloisPillar := by
  classical
  intro ℓ _ F H _ _ _ _ _ _ _ _ S m I _
  set E := I.toDatum
  rcases I.hvalid with ⟨h𝔠, hΘ_nu, hk1, hk_cong, _, hM_le, hU_bij, _, _, _, _, _, _⟩
  have : Module.Finite ℤ_[ℓ] S.O := S.finiteO
  have : Module.Finite ℤ_[ℓ] S.R := moduleFinite_oddR_padicInt S
  have : IsNoetherianRing S.R := isNoetherianRing_of_finite_padicInt (p := ℓ) S.R
  have : Module.Finite S.O S.R := moduleFinite_oddR_O S
  have : Module.IsTorsionFree S.O S.R := isTorsionFree_oddR_O S
  have : IsReduced S.R := isReduced_oddR S
  have : CharZero S.O := charZero_of_injective_algebraMap
    (Ribet.algebraMap_padicInt_injective_of_dvr (ℓ := ℓ) (O := S.O))
  have : Module.Finite S.R I.M :=
    Module.Finite.of_injective (Submodule.inclusion hM_le) (Submodule.inclusion_injective hM_le)
  have : IsReduced E.Ttilde := E.isReduced
  have : Module.Finite S.O E.Ttilde := E.finite
  have : Module.IsTorsionFree S.O E.Ttilde := E.torsionFree
  -- Oddness of `ℓ` and `I.k ≥ 3`
  have hℓ_odd : Odd ℓ := (Fact.out : ℓ.Prime).odd_of_ne_two S.D.hℓ_odd
  have hk_odd : Odd I.k := by
    obtain ⟨t, ht⟩ := hℓ_odd
    have h2 : 2 ∣ ℓ - 1 := ⟨t, by omega⟩
    have hd : 2 ∣ I.k - 1 := h2.trans ((dvd_mul_right _ _).trans hk_cong)
    obtain ⟨s, hs⟩ := hd
    exact ⟨s, by omega⟩
  have hk3 : 3 ≤ I.k := by
    have hpos : 0 < I.k - 1 := by omega
    have hle : (ℓ - 1) * ℓ ^ m ≤ I.k - 1 := Nat.le_of_dvd hpos hk_cong
    have hℓ2 : 2 ≤ ℓ - 1 := by obtain ⟨t, ht⟩ := hℓ_odd; have := (Fact.out : ℓ.Prime).two_le; omega
    have hpow : 1 ≤ ℓ ^ m := Nat.one_le_pow m ℓ (Fact.out : ℓ.Prime).pos
    have : 2 ≤ (ℓ - 1) * ℓ ^ m := by nlinarith
    omega
  -- Uniform finite `S.O`-DVR `O'` and injective eigensystems `eig : Mbar → (E.Ttilde →ₐ[S.O] O')`
  obtain ⟨O', _, _, _, _, hfin_O_O', hinj_O_O', Mbar, _, eig, heig_inj⟩ :=
    exists_uniform_dvr_eigensystems ℓ S.O E.Ttilde
  let _ : Algebra ℤ_[ℓ] O' := Algebra.compHom O' (algebraMap ℤ_[ℓ] S.O)
  have : IsScalarTower ℤ_[ℓ] S.O O' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite ℤ_[ℓ] O' := Module.Finite.trans S.O O'
  obtain ⟨ιp⟩ := nonempty_complex_ringEquiv_padicAlgCl ℓ
  obtain ⟨jO', hjO'_inj, _⟩ := exists_padicAlgCl_hom_of_finite_padicInt ℓ O'
  let ι : O' →+* ℂ := ιp.symm.toRingHom.comp jO'
  have hι_inj : Function.Injective ι := ιp.symm.injective.comp hjO'_inj
  -- Quotient map from `heckeAlgebraOn` to `E.Ttilde`
  let _ : CommRing (heckeAlgebraOn (I.k : ℤ) (oddFullLevel S) (oddFullChar S)
      (oddHeckePrimes S) I.M I.hM) :=
    commRing_heckeAlgebraOn (I.k : ℤ) (oddFullLevel S) (oddFullChar S) (oddHeckePrimes S) I.M I.hM
  obtain ⟨π, hπ_gen, hU_eq_T, hEk⟩ := odd_quotHom S I
  have hℓ_dvd : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
      v.asIdeal ∣ (oddFullLevel S).1 := fun v hv ↦
    primesDividing_dvd_oddFullLevel S h𝔠 v (mem_primesDividing.mpr hv)
  -- For each `f : Mbar`, lift to a nonzero eigenform and construct `ρ_f`
  have hrep : ∀ f : Mbar, ∃ ρ : Gal(New.Ω/F) →* GL (Fin 2) O',
      IsAdicContinuousRep ρ ∧
      (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S.D.T → (ℓ : 𝓞 F) ∉ v.asIdeal →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, ρ g = 1) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S.D.T → (ℓ : 𝓞 F) ∉ v.asIdeal →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
            Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) O') = eig f (E.T v)) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S.D.T → (ℓ : 𝓞 F) ∉ v.asIdeal →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
            (ρ σ : Matrix (Fin 2) (Fin 2) O').det =
              eig f (algebraMap S.R E.Ttilde (diamondChar F H S.R v)) *
                (Ideal.absNorm v.asIdeal : O') ^ (E.k - 1)) ∧
      (∀ c : Gal(New.Ω/F), New.IsComplexConj c → (ρ c : Matrix (Fin 2) (Fin 2) O').det = -1) ∧
      (∀ w : Fin 2 → FractionRing O', w ≠ 0 →
        ∃ g : Gal(New.Ω/F), ∀ c : FractionRing O', repMatrixK ρ g *ᵥ w ≠ c • w) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∃ M : GL (Fin 2) (FractionRing O'),
            IsOrdinaryBasisAt ρ A (Ideal.absNorm v.asIdeal) (eig f (E.U v)) M) ∧
      (IsIrreducibleOnOpenSubgroups ρ ∨ IsCMWrenchCompatible ℓ ρ fun v ↦ eig f (E.U v)) := by
    intro f
    let lamGlob : heckeAlgebraOn (I.k : ℤ) (oddFullLevel S) (oddFullChar S)
        (oddHeckePrimes S) I.M I.hM →+* O' := (eig f).toRingHom.comp π.toRingHom
    let lamR : S.R →+* O' := lamGlob.comp (algebraMap S.R _)
    have hlamR_eq : ∀ r : S.R, lamR r = eig f (algebraMap S.R E.Ttilde r) := fun r ↦ by
      change eig f (π (algebraMap S.R _ r)) = _; rw [π.commutes]
    let φC : heckeAlgebraOn (I.k : ℤ) (oddFullLevel S) (oddFullChar S)
        (oddHeckePrimes S) I.M I.hM →+* ℂ := ι.comp lamGlob
    let ψO' : NarrowRayClassGroup (oddFullLevel S) →* O'ˣ :=
      (Units.map lamR.toMonoidHom).comp (oddFullChar S)
    obtain ⟨g_f, hg_f, hg_f0, hhecke⟩ := hNewf.exists_eigenform_of_heckeAlgHom F S.P (I.k : ℤ)
      (by omega) (oddFullLevel S) S.O S.R (oddFullChar S) (oddHeckePrimes S) I.M hM_le I.hM φC
    have hψC_eq : (Units.map ι.toMonoidHom).comp ψO' =
        (Units.map (φC.comp (algebraMap S.R _)).toMonoidHom).comp (oddFullChar S) := by
      ext c; rfl
    have hg_f' : g_f ∈ CuspFormsChar (I.k : ℤ) (oddFullLevel S) ((Units.map ι.toMonoidHom).comp ψO') :=
      hψC_eq.symm ▸ hg_f
    let a_f : HeightOneSpectrum (𝓞 F) → O' := fun v ↦ eig f (E.T v)
    let α_f : HeightOneSpectrum (𝓞 F) → O' := fun v ↦ eig f (E.U v)
    have ha_f : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ (oddFullLevel S).1 →
        heckeT (I.k : ℤ) (oddFullLevel S) (primeIdeal0 v) g_f = ι (a_f v) • g_f := fun v hv ↦ by
      have hv_good : v ∉ S.D.T ∧ (ℓ : 𝓞 F) ∉ v.asIdeal := by
        simpa [dvd_oddFullLevel_iff S h𝔠 v, not_or] using hv
      have hvS : v ∈ oddHeckePrimes S := Or.inl hv_good
      simpa [φC, lamGlob, a_f, E, hπ_gen v hvS] using hhecke ⟨v, hvS⟩
    have hα_f : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
        heckeU (I.k : ℤ) (oddFullLevel S) (primeIdeal0 v) g_f = ι (α_f v) • g_f := fun v hv ↦ by
      have hvS : v ∈ oddHeckePrimes S := Or.inr (mem_primesDividing.mpr hv)
      simpa [heckeU, φC, lamGlob, α_f, E, hU_eq_T v, hπ_gen v hvS] using hhecke ⟨v, hvS⟩
    have hα_unit : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → IsUnit (α_f v) := fun v hv ↦ by
      have hu := isUnit_heckeAlgGen_of_bijOn (I.k : ℤ) (oddFullLevel S) (oddFullChar S)
        (oddHeckePrimes S) (primesDividing F ℓ) (fun _ h ↦ Or.inr h) I.M I.hM hU_bij v
        (mem_primesDividing.mpr hv)
      have hu' := hu.map lamGlob
      simpa [lamGlob, α_f, E, hU_eq_T v, hπ_gen v (Or.inr (mem_primesDividing.mpr hv))] using hu'
    have hgal_raw : ∃ ρ : Gal(New.Ω/F) →* GL (Fin 2) O',
        IsAdicContinuousRep ρ ∧
        (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ (oddFullLevel S).1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
          ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
            ∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, ρ g = 1) ∧
        (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ (oddFullLevel S).1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
          ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
            ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
              Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) O') = a_f v) ∧
        (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ (oddFullLevel S).1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
          ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
            ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
              (ρ σ : Matrix (Fin 2) (Fin 2) O').det =
                charOnIdeal ψO' v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (I.k - 1)) ∧
        (∀ c : Gal(New.Ω/F), New.IsComplexConj c → (ρ c : Matrix (Fin 2) (Fin 2) O').det = -1) ∧
        (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
          ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
            ∃ M : GL (Fin 2) (FractionRing O'),
              IsOrdinaryBasisAt ρ A (Ideal.absNorm v.asIdeal) (α_f v) M) := by
      by_cases hF1 : Module.finrank ℚ F = 1
      · exact hRat ℓ hℓ_odd F hF1 I.k hk_odd hk3 (oddFullLevel S) hℓ_dvd O' ι hι_inj ψO' g_f hg_f'
          hg_f0 a_f α_f ha_f hα_f hα_unit
      · have hF2 : 2 ≤ Module.finrank ℚ F := by have : 0 < Module.finrank ℚ F := Module.finrank_pos; omega
        obtain ⟨ρ, hcont, hss, hunr, htr, hdt, hodd⟩ := hExist ℓ F hF2 I.k hk_odd hk3 (oddFullLevel S)
          hℓ_dvd O' ι hι_inj ψO' g_f hg_f' hg_f0 a_f α_f ha_f hα_f hα_unit
        have hord := hWild ℓ F hF2 I.k hk_odd hk3 (oddFullLevel S) hℓ_dvd O' ι hι_inj ψO' g_f hg_f'
          hg_f0 a_f α_f ha_f hα_f hα_unit ρ hcont hss hunr htr hdt
        exact ⟨ρ, hcont, hunr, htr, hdt, hodd, hord⟩
    obtain ⟨ρ, hcont, hunr, htr, hdt, hodd, hord⟩ := hgal_raw
    have hirr := irreducible_of_ordinary_eigenform hk3 ι hg_f' hg_f0 a_f ha_f ρ hcont hunr htr hdt
      (fun v hv A hA ↦ let ⟨M, hM⟩ := hord v hv A hA; ⟨α_f v, M, hM⟩)
      (fun P ↦ hNewf.siegel_coeff_bound F P (I.k : ℤ) (by omega) (oddFullLevel S) _ g_f hg_f')
    have hwrench := ribet_wrench_of_ordinary_eigenform hk3 hcont hunr hdt hirr α_f hord
    have hψ_diam : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S.D.T → (ℓ : 𝓞 F) ∉ v.asIdeal →
        charOnIdeal ψO' v.asIdeal = eig f (algebraMap S.R E.Ttilde (diamondChar F H S.R v)) := by
      intro v hvT hvℓ
      have hvc : ¬ v.asIdeal ∣ S.𝔠.1 := fun hd ↦ hvℓ (by_contra fun h ↦ (S.hSram v).mp ((h𝔠 v).mp hd) (S.D.hram v h))
      have hvP' : v ∉ oddPprime S := fun hp ↦ hvℓ ((mem_oddPprime S v).mp hp).1
      rw [← charOnIdeal_map lamR, charOnIdeal_wkChar_eq_diamondChar S.hadm S.R S.D.T (oddPprime S) .oneP hvc hvT hvP',
        hlamR_eq]
    refine ⟨ρ, hcont,
      fun v hvT hvℓ ↦ hunr v (by simp [dvd_oddFullLevel_iff S h𝔠 v, hvT, hvℓ]) hvℓ,
      fun v hvT hvℓ ↦ htr v (by simp [dvd_oddFullLevel_iff S h𝔠 v, hvT, hvℓ]) hvℓ,
      fun v hvT hvℓ A hA σ hσ ↦ by
        rw [hdt v (by simp [dvd_oddFullLevel_iff S h𝔠 v, hvT, hvℓ]) hvℓ A hA σ hσ,
          hψ_diam v hvT hvℓ, hEk],
      hodd, hirr, hord, hwrench⟩
  choose ρ hcont hunr htr hdt hodd hirr hord hwrench using hrep
  exact ⟨{
    O' := O'
    finite := hfin_O_O'
    algebraMap_injective := hinj_O_O'
    Mbar := Mbar
    eig := eig
    eig_injective := heig_inj
    ρ := ρ
    continuous := hcont
    unramified := hunr
    frob_trace := htr
    frob_det := hdt
    odd := hodd
    irreducible := hirr
    ordinary := hord
    wrench := hwrench }⟩

end Lib.BrumerStark.Galois
