module

public import Lib.BrumerStark.GroupRingForms.DyadicCongruence
public import Lib.BrumerStark.GroupRingForms.DyadicRingProps
public import Lib.BrumerStark.GroupRingForms.OddHeckeHom
public import Lib.BrumerStark.GroupRingForms.OddHeckeHomHelper
public import Lib.BrumerStark.GroupRingForms.OddRingProps
import Lib.BrumerStark.GroupRingForms.Conductor
import Lib.BrumerStark.GroupRingForms.QExpPrinciple
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Concrete Ordinary Cusp-Form Hecke Data

Packages the concrete ordinary Hilbert modular cusp-form Hecke algebras of `OddHeckeHom`
(Dasgupta–Kakde (2023), §8.5, Thm 8.23) and `DyadicCongruence` (Dasgupta–Kakde–Silliman–Wang):
* `ConcreteOddHeckeInput S m`, `ConcreteOddHeckeInput.toDatum`, and
  `exists_concreteOddHeckeInput_of_silliman`.
* `assembleDyadicDatumFromHecke`, `ConcreteDyadicHeckeInput D Θ_sharp`,
  `ConcreteDyadicHeckeInput.toDatum`, and `exists_concreteDyadicHeckeInput_of_silliman`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Lib.Iwasawa
  TauCeti.ClassFieldTheory Lib.HilbertModularForms
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors IsMulCommutative

namespace Lib.BrumerStark

section ConcreteOdd

variable {ℓ : ℕ} [Fact ℓ.Prime] {F H : Type} [Field F] [NumberField F]
  [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- The primes `Sgood ∪ Sord` generating the odd-`ℓ` ordinary Hecke algebra `𝕋̃_glob` (DK `L3404–3406`). -/
def oddHeckePrimes (S : OddHMFSetup ℓ F H) : Set (HeightOneSpectrum (𝓞 F)) :=
  {w | w ∉ S.D.T ∧ (ℓ : 𝓞 F) ∉ w.asIdeal} ∪ (primesDividing F ℓ : Set (HeightOneSpectrum (𝓞 F)))

/-- Validity predicate for a concrete odd-`ℓ` ordinary cusp-form Hecke input (DK §8.5 / Thm 8.23). -/
def IsConcreteOddHeckeInput (S : OddHMFSetup ℓ F H) (m k : ℕ) (x : S.R)
    (M : Submodule S.R (QExpansion F S.R)) (Fk : QExpansion F S.R)
    (hM : ∀ v ∈ oddHeckePrimes S, ∀ c ∈ M,
      heckeQ (k : ℤ) (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) c ∈ M) : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ S.𝔠.1 ↔ v ∈ S.Sram) ∧
  ¬ IsUnit S.Θ ∧ 1 < k ∧ (ℓ - 1) * ℓ ^ m ∣ k - 1 ∧ x ∈ S.R⁰ ∧
  M ≤ cuspFormsOverChar S.P (k : ℤ) (oddFullLevel S) S.R (oddFullChar S) ∧
  Set.BijOn (heckeQProd (k : ℤ) (oddFullLevel S) (oddFullChar S) (primesDividing F ℓ))
    (M : Set (QExpansion F S.R)) (M : Set (QExpansion F S.R)) ∧
  IsReduced (heckeAlgebraOn (k : ℤ) (oddFullLevel S) (oddFullChar S) (oddHeckePrimes S) M hM) ∧
  Fk ∈ M ∧
  (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S.D.T → (ℓ : 𝓞 F) ∉ v.asIdeal →
    QExpansion.CoeffModEq (Ideal.span {x * S.Θ})
      (heckeQ k (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) Fk)
      (((Ideal.absNorm v.asIdeal : S.R) ^ (k - 1) + diamondChar F H S.R v) • Fk)) ∧
  (∀ v ∈ S.Sram, QExpansion.CoeffModEq (Ideal.span {x * S.Θ})
    (heckeQ k (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) Fk) Fk) ∧
  (∀ α : S.R, QExpansion.CoeffModEq (Ideal.span {x * S.Θ}) (α • Fk) 0 → α ∈ Ideal.span {x * S.Θ}) ∧
  (∀ y : S.R, QExpansion.CoeffModEq (Ideal.span {x * S.Θ})
    (y • heckeQSubPsiProd k S.𝔠 (oddFullLevel S) S.ψ (oddFullChar S) (oddPprime S) Fk) 0 →
    y ∈ Ideal.span {S.Θ})

/-- Concrete ordinary cusp-form Hecke input for DK §8.5 / Thm 8.23. -/
structure ConcreteOddHeckeInput (S : OddHMFSetup ℓ F H) (m : ℕ) where
  k : ℕ
  x : S.R
  M : Submodule S.R (QExpansion F S.R)
  Fk : QExpansion F S.R
  hM : ∀ v ∈ oddHeckePrimes S, ∀ c ∈ M,
    heckeQ (k : ℤ) (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) c ∈ M
  hvalid : IsConcreteOddHeckeInput S m k x M Fk hM

/-- The concrete `EisensteinCongruenceDatum` assembled via `assembleDatumFromHecke` from
`Ttilde_glob = heckeAlgebraOn ... I.M I.hM` and `I_ann = heckeCoeffAnnIdeal ... I.Fk`. -/
def ConcreteOddHeckeInput.toDatum {S : OddHMFSetup ℓ F H} {m : ℕ} (I : ConcreteOddHeckeInput S m) :
    EisensteinCongruenceDatum ℓ F H S.D S.Sram S.O S.G' S.χ
      (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (chiComponent S.O (H ≃ₐ[F] H) S.G' S.χ) S.Θ_sharp) m := by
  classical
  rcases I.hvalid with ⟨h𝔠, hΘ_nu, hk, hk_cong, hx_nzd, hM_le, _, hRed, hFk, hT_cong, hU_cong, hscal, hU_det⟩
  have : Nontrivial S.R := by by_contra h; rw [not_nontrivial_iff_subsingleton] at h; exact hΘ_nu (isUnit_of_subsingleton S.Θ)
  have : Module.Finite ℤ_[ℓ] S.R := moduleFinite_oddR_padicInt S; have : IsNoetherianRing S.R := isNoetherianRing_of_finite_padicInt (p := ℓ) S.R
  have : IsLocalRing S.R := isLocalRing_oddR S; have : Module.IsTorsionFree S.O S.R := isTorsionFree_oddR_O S
  have : Module.Finite S.O S.R := moduleFinite_oddR_O S; have : Module.Finite S.R I.M := Module.Finite.of_injective (Submodule.inclusion hM_le) (Submodule.inclusion_injective hM_le)
  let 𝔫 := oddFullLevel S; let ψ := oddFullChar S; let Sp := oddHeckePrimes S
  let Ttilde_glob := heckeAlgebraOn (I.k : ℤ) 𝔫 ψ Sp I.M I.hM
  letI : CommRing Ttilde_glob := commRing_heckeAlgebraOn (I.k : ℤ) 𝔫 ψ Sp I.M I.hM
  letI : Algebra S.O Ttilde_glob := Algebra.compHom Ttilde_glob (algebraMap S.O S.R)
  have : IsScalarTower S.O S.R Ttilde_glob := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite S.R Ttilde_glob := moduleFinite_heckeAlgebraOn (I.k : ℤ) 𝔫 ψ Sp I.M I.hM
  have : Module.Finite S.O Ttilde_glob := Module.Finite.trans S.R Ttilde_glob
  have hTF_glob : Module.IsTorsionFree S.O Ttilde_glob :=
    isTorsionFree_heckeAlgebraOn (O := S.O) (R := S.R) (I.k : ℤ) 𝔫 ψ Sp I.M I.hM
  have hSram_Sord : ∀ v ∈ S.Sram, v ∈ primesDividing F ℓ := fun v hv ↦
    mem_primesDividing.mpr (by_contra fun h ↦ (S.hSram v).mp hv (S.D.hram v h))
  have hPp_Sord : ∀ v ∈ oddPprime S, v ∈ primesDividing F ℓ := fun v hv ↦ mem_primesDividing.mpr ((mem_oddPprime S v).mp hv).1
  let H_glob : HeightOneSpectrum (𝓞 F) → Ttilde_glob := fun v ↦
    if hv : v ∈ Sp then ⟨(heckeQ (I.k : ℤ) 𝔫 ψ (primeIdeal0 v)).restrict (I.hM v hv), Algebra.subset_adjoin ⟨⟨v, hv⟩, rfl⟩⟩ else 0
  have hH_val : ∀ v (hv : v ∈ Sp) (d : I.M), ((H_glob v).1 d).1 = heckeQ (I.k : ℤ) 𝔫 ψ (primeIdeal0 v) d.1 :=
    fun v hv _ ↦ by dsimp only [H_glob]; simp only [hv, ↓reduceDIte]; rfl
  let J : Ideal S.R := Ideal.span {I.x * S.Θ}
  have hJ_ne_top : J ≠ ⊤ := fun htop ↦ by
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop; obtain ⟨r, hr⟩ := htop
    exact hΘ_nu (isUnit_iff_exists_inv.mpr ⟨I.x * r, by linear_combination -hr⟩)
  let I_ann : Ideal Ttilde_glob := heckeCoeffAnnIdeal (I.k : ℤ) 𝔫 ψ Sp I.M I.hM J ⟨I.Fk, hFk⟩
  refine assembleDatumFromHecke S hk hk_cong hx_nzd hJ_ne_top hRed hTF_glob H_glob I_ann ?_ ?_ ?_ ?_
  · ext r; change Ideal.Quotient.mk I_ann (algebraMap S.R Ttilde_glob r) = 0 ↔ r ∈ J; rw [Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun hr ↦ hscal r fun 𝔪 ↦ ?_, fun hr 𝔪 ↦ ?_⟩
    · have h1 := hr 𝔪; simp only [QExpansion.coeff, Prod.fst_zero, Pi.zero_apply, sub_zero] at h1 ⊢; exact h1
    · simp only [QExpansion.coeff, Prod.fst_zero, Pi.zero_apply, sub_zero]; exact J.mul_mem_right _ hr
  · intro v hvT hvℓ; rw [← AlgHom.commutes (Ideal.Quotient.mkₐ S.R I_ann), ← sub_eq_zero, ← map_sub]
    change Ideal.Quotient.mk I_ann _ = 0; rw [Ideal.Quotient.eq_zero_iff_mem]; intro 𝔪
    simp only [QExpansion.coeff, Prod.fst_zero, Pi.zero_apply, sub_zero]
    change ((H_glob v).1 ⟨I.Fk, hFk⟩).1.1 𝔪 - (((Ideal.absNorm v.asIdeal : S.R) ^ (I.k - 1) + diamondChar F H S.R v) • I.Fk).1 𝔪 ∈ J
    rw [hH_val v (Or.inl ⟨hvT, hvℓ⟩)]; exact hT_cong v hvT hvℓ 𝔪
  · intro v hv_ram; rw [← map_one (Ideal.Quotient.mkₐ S.R I_ann), ← sub_eq_zero, ← map_sub]
    change Ideal.Quotient.mk I_ann _ = 0; rw [Ideal.Quotient.eq_zero_iff_mem]; intro 𝔪
    simp only [QExpansion.coeff, Prod.fst_zero, Pi.zero_apply, sub_zero]
    change ((H_glob v).1 ⟨I.Fk, hFk⟩).1.1 𝔪 - I.Fk.1 𝔪 ∈ J; rw [hH_val v (Or.inr (hSram_Sord v hv_ram))]; exact hU_cong v hv_ram 𝔪
  · intro y hy_mem
    have hprod_eq : ∀ (A : Finset (HeightOneSpectrum (𝓞 F))), (∀ v ∈ A, v ∈ oddPprime S) →
        ((∏ v ∈ A, (H_glob v - algebraMap S.R Ttilde_glob (diamondChar F H S.R v))).1 ⟨I.Fk, hFk⟩).1 =
          heckeQSubPsiProd I.k S.𝔠 𝔫 S.ψ ψ A I.Fk := by
      intro A hA; induction A using Finset.induction_on with
      | empty => rw [Finset.prod_empty, show heckeQSubPsiProd (F := F) I.k S.𝔠 𝔫 S.ψ ψ ∅ = 1 from Finset.noncommProd_empty _ _]; rfl
      | @insert v A hv ih =>
        have hv_pp : v ∈ oddPprime S := hA v (Finset.mem_insert_self v A)
        have hchar : charOnIdeal S.ψ v.asIdeal = diamondChar F H S.R v :=
          charOnIdeal_canonicalHMFChar S.hadm S.R fun hd ↦ ((mem_oddPprime S v).mp hv_pp).2 ((h𝔠 v).mp hd)
        rw [Finset.prod_insert hv, show heckeQSubPsiProd (F := F) I.k S.𝔠 𝔫 S.ψ ψ (insert v A) =
          (heckeQ (I.k : ℤ) 𝔫 ψ (primeIdeal0 v) - charOnIdeal S.ψ v.asIdeal • LinearMap.id) *
            heckeQSubPsiProd I.k S.𝔠 𝔫 S.ψ ψ A from Finset.noncommProd_insert_of_notMem A v _ _ hv]
        have hstep : ∀ d : I.M, ((H_glob v - algebraMap S.R Ttilde_glob (diamondChar F H S.R v)).1 d).1 =
            (heckeQ (I.k : ℤ) 𝔫 ψ (primeIdeal0 v) - charOnIdeal S.ψ v.asIdeal • (LinearMap.id : Module.End S.R (QExpansion F S.R))) d.1 :=
          fun d ↦ by change ((H_glob v).1 d).1 - (diamondChar F H S.R v • d.1) = _; rw [hH_val v (Or.inr (hPp_Sord v hv_pp)), ← hchar]; rfl
        have hrest := ih fun w hw ↦ hA w (Finset.mem_insert_of_mem hw)
        change ((H_glob v - algebraMap S.R Ttilde_glob (diamondChar F H S.R v)).1
          ((∏ w ∈ A, (H_glob w - algebraMap S.R Ttilde_glob (diamondChar F H S.R w))).1 ⟨I.Fk, hFk⟩)).1 = _
        rw [hstep, mul_apply_eq_comp]; congr 1
    refine hU_det y fun 𝔪 ↦ ?_
    have h1 := hy_mem 𝔪; rw [mul_comm] at h1
    have h2 : ((algebraMap S.R Ttilde_glob y *
        ∏ v ∈ oddPprime S, (H_glob v - algebraMap S.R Ttilde_glob (diamondChar F H S.R v))).1 ⟨I.Fk, hFk⟩).1 =
        y • heckeQSubPsiProd I.k S.𝔠 𝔫 S.ψ ψ (oddPprime S) I.Fk := by
      change y • ((∏ v ∈ oddPprime S, (H_glob v - algebraMap S.R Ttilde_glob (diamondChar F H S.R v))).1 ⟨I.Fk, hFk⟩).1 = _
      rw [hprod_eq (oddPprime S) (fun _ h ↦ h)]
    simp only [QExpansion.coeff, Prod.fst_zero, Pi.zero_apply, sub_zero] at h1 ⊢
    change (y • heckeQSubPsiProd (↑I.k) S.𝔠 𝔫 S.ψ ψ (oddPprime S) I.Fk).1 𝔪 ∈ J; rw [← h2]; exact h1

/-- `SillimanHMFFor C` produces a `ConcreteOddHeckeInput S m` on `oddOrdCuspForms` for `F` in `C`. -/
theorem exists_concreteOddHeckeInput_of_sillimanFor (C : BaseFieldClass) (hC : C.pred F)
    (S : OddHMFSetup ℓ F H)
    (h𝔠 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ S.𝔠.1 ↔ v ∈ S.Sram)
    (hΘ_not_unit : ¬ IsUnit S.Θ) (hSill : SillimanHMFFor C) (m : ℕ) :
    Nonempty (ConcreteOddHeckeInput S m) := by
  classical
  have : Module.Finite ℤ_[ℓ] S.R := moduleFinite_oddR_padicInt S; have : IsNoetherianRing S.R := isNoetherianRing_of_finite_padicInt (p := ℓ) S.R
  have : IsAdicComplete (Ideal.span {(ℓ : S.R)}) S.R := isAdicComplete_span_prime_of_finite (p := ℓ) S.R; have : Finite (S.R ⧸ Ideal.span {(ℓ : S.R)}) := finite_quot_span_prime_of_finite (p := ℓ) S.R
  rcases hSill with ⟨hFull, h1, h2, _, _, hRedOdd, _⟩
  obtain ⟨k, hk, hk_cong, x, hx_nzd, Fk, hFk, hT_cong, hU_cong, hscal, hU_det⟩ := exists_odd_ordinary_cuspForm S h𝔠 hC h1 h2 m
  let M : Submodule S.R (QExpansion F S.R) := oddOrdCuspForms S h𝔠 (k := (k : ℤ)) (by omega)
  have hM_le : M ≤ cuspFormsOverChar S.P (k : ℤ) (oddFullLevel S) S.R (oddFullChar S) := fun _ ⟨y, _, h⟩ ↦ h ▸ y.2
  have hM : ∀ v ∈ oddHeckePrimes S, ∀ c ∈ M, heckeQ (k : ℤ) (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) c ∈ M :=
    fun v _ _ hc ↦ heckeQ_mem_ordCuspFormsOverChar S.P (Ideal.span {(ℓ : S.R)}) (by omega) (oddFullLevel S) (oddFullChar S)
      (primesDividing F ℓ) (primesDividing_dvd_oddFullLevel S h𝔠) (hFull F hC S.P (k : ℤ) (by omega) (oddFullLevel S)).2
      (complex_separates_oddR S) v hc
  have hU_bij := heckeQProd_bijOn_ordCuspFormsOverChar S.P (Ideal.span {(ℓ : S.R)}) (k := (k : ℤ)) (by omega)
    (oddFullLevel S) (oddFullChar S) (primesDividing F ℓ) (primesDividing_dvd_oddFullLevel S h𝔠)
  have hRed := hRedOdd ℓ F H hC S (oddPprime S) (fun v hv ↦ ((mem_oddPprime S v).mp hv).1) .oneP
    (k : ℤ) (by omega) (primesDividing F ℓ) (fun _ ↦ mem_primesDividing) M hM_le hM hU_bij
  exact ⟨⟨k, x, M, Fk, hM, ⟨h𝔠, hΘ_not_unit, hk, hk_cong, hx_nzd, hM_le, hU_bij, hRed, hFk, hT_cong, hU_cong, hscal, hU_det⟩⟩⟩

/-- Contract `#7` (`SillimanHMFProp`) produces a `ConcreteOddHeckeInput S m` on `oddOrdCuspForms`. -/
theorem exists_concreteOddHeckeInput_of_silliman (S : OddHMFSetup ℓ F H)
    (h𝔠 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ S.𝔠.1 ↔ v ∈ S.Sram)
    (hΘ_not_unit : ¬ IsUnit S.Θ) (hSill : SillimanHMFProp) (m : ℕ) :
    Nonempty (ConcreteOddHeckeInput S m) :=
  exists_concreteOddHeckeInput_of_sillimanFor .all trivial S h𝔠 hΘ_not_unit
    (sillimanHMFFor_all_iff.mpr hSill) m

end ConcreteOdd

section ConcreteDyadic

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- The primes `Sgood ∪ D.S` generating the dyadic `2`-ordinary Hecke algebra `𝐓_glob` (BS2 `L440`). -/
def dyadicHeckePrimes (D : DyadicData F H) : Set (HeightOneSpectrum (𝓞 F)) :=
  {w | w ∉ D.S ∧ w ∉ D.T} ∪ (D.S : Set (HeightOneSpectrum (𝓞 F)))

/-- Full level `𝔫 = wkLevel 𝔠 D.T ∅ .one` and character `ψ` for BS2 Thm 5.3. -/
abbrev dyadicFullLevel (D : DyadicData F H) (𝔠 : (Ideal (𝓞 F))⁰) : (Ideal (𝓞 F))⁰ := wkLevel 𝔠 D.T ∅ .one

abbrev dyadicFullChar (D : DyadicData F H) (O₀ : Type) [CommRing O₀] [Algebra ℤ_[2] O₀]
    (𝔠 : (Ideal (𝓞 F))⁰) (hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠)) :
    NarrowRayClassGroup (dyadicFullLevel D 𝔠) →* (dyadicHiRingOver F H O₀ D.τ)ˣ :=
  wkChar 𝔠 D.T ∅ .one (canonicalHMFChar hadm (dyadicHiRingOver F H O₀ D.τ))

/-- Data-returning assembly of `DyadicCongruenceDatum` from an abstract global Hecke algebra `Tglob`
via idempotent localization at the Eisenstein maximal ideal (BS2 Thm 5.3). -/
def assembleDyadicDatumFromHecke (D : DyadicData F H) (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (O₀ : Type) [CommRing O₀] [IsDomain O₀] [IsDiscreteValuationRing O₀] [Algebra ℤ_[2] O₀]
    (hfinO : Module.Finite ℤ_[2] O₀) {x : dyadicHiRingOver F H O₀ D.τ}
    (hx_eq : (2 : dyadicHiRingOver F H O₀ D.τ) ^ Module.finrank ℚ F * x =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRingOver F H O₀ D.τ) Θ_sharp)
    (hx_nzd : x ∈ (dyadicHiRingOver F H O₀ D.τ)⁰) (hx_nu : ¬ IsUnit x) {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (hk_cong : ∀ u : ℤ_[2]ˣ, algebraMap ℤ_[2] (dyadicHiRingOver F H O₀ D.τ) ((u : ℤ_[2]) ^ (k - 1) - 1) ∈ Ideal.span {x})
    {Tglob : Type} [CommRing Tglob] [Algebra O₀ Tglob] [Algebra (dyadicHiRingOver F H O₀ D.τ) Tglob]
    [IsScalarTower O₀ (dyadicHiRingOver F H O₀ D.τ) Tglob] [Algebra ℤ_[2] Tglob]
    (hfin2 : Module.Finite ℤ_[2] Tglob) (hfinR : Module.Finite (dyadicHiRingOver F H O₀ D.τ) Tglob)
    (hRed : IsReduced Tglob) (hTF : Module.IsTorsionFree O₀ Tglob) (genOp : HeightOneSpectrum (𝓞 F) → Tglob)
    (hadjoin_glob : Algebra.adjoin (dyadicHiRingOver F H O₀ D.τ) (genOp '' dyadicHeckePrimes D) = ⊤)
    (φ_glob : Tglob →ₐ[dyadicHiRingOver F H O₀ D.τ] dyadicHiRingOver F H O₀ D.τ ⧸ Ideal.span {x})
    (hφ_surj : Function.Surjective φ_glob)
    (hφ_T : ∀ v ∉ D.S, v ∉ D.T → φ_glob (genOp v) =
      Ideal.Quotient.mk (Ideal.span {x}) (1 + diamondChar F H (dyadicHiRingOver F H O₀ D.τ) v))
    (hφ_U : ∀ v ∈ D.S, φ_glob (genOp v) = 1) : DyadicCongruenceDatum F H D Θ_sharp := by
  let R := dyadicHiRingOver F H O₀ D.τ; let J : Ideal R := Ideal.span {x}
  have : Nontrivial R := ⟨⟨x, 1, fun h ↦ hx_nu (h ▸ isUnit_one)⟩⟩; have : IsLocalRing R := isLocalRing_dyadicHiRingOver D O₀
  have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr fun h ↦ hx_nu (Ideal.span_singleton_eq_top.mp h)
  have : IsLocalRing (R ⧸ J) := isLocalRing_quotient_of_isLocalRing J
  let 𝔐 : Ideal Tglob := Ideal.comap φ_glob.toRingHom (IsLocalRing.maximalIdeal (R ⧸ J))
  have h𝔐 : 𝔐.IsMaximal := Ideal.comap_isMaximal_of_surjective φ_glob.toRingHom hφ_surj
  let e : Tglob := idempotentAtMaximal 2 𝔐 h𝔐
  obtain ⟨he_idem, he_not_mem, _⟩ := idempotentAtMaximal_spec (p := 2) 𝔐 h𝔐
  let Hecke := idempotentFactor e; let π : Tglob →ₐ[R] Hecke := Ideal.Quotient.mkₐ R (Ideal.span {1 - e})
  have hφ_e : φ_glob e = 1 := map_idempotent_eq_one_of_isLocalRing φ_glob.toRingHom he_idem
    fun h0 ↦ he_not_mem (show φ_glob.toRingHom e ∈ IsLocalRing.maximalIdeal (R ⧸ J) by rw [h0]; exact Ideal.zero_mem _)
  let φ : Hecke →ₐ[R] R ⧸ J := Ideal.Quotient.liftₐ (Ideal.span {1 - e}) φ_glob fun a ha ↦ by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha; change φ_glob.toRingHom ((1 - e) * b) = 0
    rw [φ_glob.toRingHom.map_mul, φ_glob.toRingHom.map_sub, φ_glob.toRingHom.map_one, show φ_glob.toRingHom e = 1 from hφ_e, sub_self, zero_mul]
  have hadjoin : Algebra.adjoin R ((fun v ↦ π (genOp v)) '' {v | v ∉ D.S ∧ v ∉ D.T} ∪ (fun v ↦ π (genOp v)) '' (D.S : Set _)) = ⊤ := by
    rw [← Set.image_union, show ({v | v ∉ D.S ∧ v ∉ D.T} ∪ (D.S : Set _)) = dyadicHeckePrimes D from rfl,
      show (fun v ↦ π (genOp v)) '' dyadicHeckePrimes D = π '' (genOp '' dyadicHeckePrimes D) from by ext y; simp [Set.mem_image],
      ← AlgHom.map_adjoin, hadjoin_glob]
    exact eq_top_iff.mpr fun h _ ↦ let ⟨t, ht⟩ := Ideal.Quotient.mk_surjective h; ⟨t, trivial, ht⟩
  exact {
    O₀ := O₀, finiteO := hfinO, x := x, two_pow_mul_x := hx_eq, x_mem_nonZeroDivisors := hx_nzd,
    x_not_isUnit := hx_nu, k := k, k_odd := hk_odd, three_le_k := hk3, k_cong := hk_cong, Hecke := Hecke,
    instIsScalarTower := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a ↦ by
      change Ideal.Quotient.mk _ (algebraMap O₀ Tglob a) = Ideal.Quotient.mk _ (algebraMap R Tglob (algebraMap O₀ R a))
      rw [IsScalarTower.algebraMap_apply O₀ R Tglob]),
    isLocalRing := (isLocalRing_and_complete_idempotentFactor (p := 2) 𝔐 h𝔐).choose,
    isReduced := (isReduced_and_torsionFree_idempotentFactor (O := O₀) he_idem).1 hRed,
    finite := Module.Finite.of_surjective π.toLinearMap Ideal.Quotient.mk_surjective,
    torsionFree := (isReduced_and_torsionFree_idempotentFactor (O := O₀) he_idem).2 hTF,
    T := fun v ↦ π (genOp v), U := fun v ↦ π (genOp v), adjoin_eq_top := hadjoin, φ := φ,
    φ_surjective := fun y ↦ let ⟨t, ht⟩ := hφ_surj y; ⟨π t, ht⟩, φ_T := hφ_T, φ_U := hφ_U }

/-- Validity predicate for a concrete dyadic `2`-ordinary cusp-form Hecke input (BS2 Thm 5.3). -/
def IsConcreteDyadicHeckeInput (D : DyadicData F H) (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (O₀ : Type) [CommRing O₀] [IsDomain O₀] [IsDiscreteValuationRing O₀] [Algebra ℤ_[2] O₀]
    (P : PolarizationData F) (𝔠 : (Ideal (𝓞 F))⁰) (hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠))
    (x : dyadicHiRingOver F H O₀ D.τ) (k : ℕ)
    (M : Submodule (dyadicHiRingOver F H O₀ D.τ) (QExpansion F (dyadicHiRingOver F H O₀ D.τ)))
    (Fk : QExpansion F (dyadicHiRingOver F H O₀ D.τ))
    (hM : ∀ v ∈ dyadicHeckePrimes D, ∀ c ∈ M,
      heckeQ (k : ℤ) (dyadicFullLevel D 𝔠) (dyadicFullChar D O₀ 𝔠 hadm) (primeIdeal0 v) c ∈ M) : Prop :=
  Module.Finite ℤ_[2] O₀ ∧ (∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔠.1 ↔ v ∈ D.S) ∧
  (2 : dyadicHiRingOver F H O₀ D.τ) ^ Module.finrank ℚ F * x =
    algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRingOver F H O₀ D.τ) Θ_sharp ∧
  x ∈ (dyadicHiRingOver F H O₀ D.τ)⁰ ∧ ¬ IsUnit x ∧ Odd k ∧ 3 ≤ k ∧
  (∀ u : ℤ_[2]ˣ, algebraMap ℤ_[2] (dyadicHiRingOver F H O₀ D.τ) ((u : ℤ_[2]) ^ (k - 1) - 1) ∈ Ideal.span {x}) ∧
  M ≤ cuspFormsOverChar P (k : ℤ) (dyadicFullLevel D 𝔠) (dyadicHiRingOver F H O₀ D.τ) (dyadicFullChar D O₀ 𝔠 hadm) ∧
  Set.BijOn (heckeQProd (k : ℤ) (dyadicFullLevel D 𝔠) (dyadicFullChar D O₀ 𝔠 hadm) D.S)
    (M : Set (QExpansion F (dyadicHiRingOver F H O₀ D.τ))) (M : Set (QExpansion F (dyadicHiRingOver F H O₀ D.τ))) ∧
  IsReduced (heckeAlgebraOn (k : ℤ) (dyadicFullLevel D 𝔠) (dyadicFullChar D O₀ 𝔠 hadm) (dyadicHeckePrimes D) M hM) ∧
  Fk ∈ M ∧
  (∀ v : HeightOneSpectrum (𝓞 F), v ∉ D.S → v ∉ D.T → QExpansion.CoeffModEq (Ideal.span {x})
    (heckeQ k (dyadicFullLevel D 𝔠) (dyadicFullChar D O₀ 𝔠 hadm) (primeIdeal0 v) Fk)
    ((1 + diamondChar F H (dyadicHiRingOver F H O₀ D.τ) v) • Fk)) ∧
  (∀ v ∈ D.S, QExpansion.CoeffModEq (Ideal.span {x})
    (heckeQ k (dyadicFullLevel D 𝔠) (dyadicFullChar D O₀ 𝔠 hadm) (primeIdeal0 v) Fk) Fk) ∧
  Fk.coeff 1 - 1 ∈ Ideal.span {x}

/-- Concrete `2`-ordinary cusp-form Hecke input for BS2 Thm 5.3. -/
structure ConcreteDyadicHeckeInput (D : DyadicData F H) (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)) where
  O₀ : Type
  [instCommRingO : CommRing O₀]
  [instIsDomainO : IsDomain O₀]
  [instIsDVRO : IsDiscreteValuationRing O₀]
  [instAlgebraO : Algebra ℤ_[2] O₀]
  P : PolarizationData F
  𝔠 : (Ideal (𝓞 F))⁰
  hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠)
  x : dyadicHiRingOver F H O₀ D.τ
  k : ℕ
  M : Submodule (dyadicHiRingOver F H O₀ D.τ) (QExpansion F (dyadicHiRingOver F H O₀ D.τ))
  Fk : QExpansion F (dyadicHiRingOver F H O₀ D.τ)
  hM : ∀ v ∈ dyadicHeckePrimes D, ∀ c ∈ M,
    heckeQ (k : ℤ) (dyadicFullLevel D 𝔠) (dyadicFullChar D O₀ 𝔠 hadm) (primeIdeal0 v) c ∈ M
  hvalid : IsConcreteDyadicHeckeInput D Θ_sharp O₀ P 𝔠 hadm x k M Fk hM

attribute [instance] ConcreteDyadicHeckeInput.instCommRingO ConcreteDyadicHeckeInput.instIsDomainO
  ConcreteDyadicHeckeInput.instIsDVRO ConcreteDyadicHeckeInput.instAlgebraO

/-- The concrete `DyadicCongruenceDatum` assembled via `assembleDyadicDatumFromHecke`. -/
def ConcreteDyadicHeckeInput.toDatum {D : DyadicData F H} {Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)}
    (I : ConcreteDyadicHeckeInput D Θ_sharp) : DyadicCongruenceDatum F H D Θ_sharp := by
  classical
  rcases I.hvalid with ⟨hfinO, _, hx_eq, hx_nzd, hx_nu, hk_odd, hk3, hk_cong, hM_le, _, hRed, hFk, hT_cong, hU_cong, hFk_one⟩
  have : Module.Finite ℤ_[2] I.O₀ := hfinO
  let R := dyadicHiRingOver F H I.O₀ D.τ; let J : Ideal R := Ideal.span {I.x}
  let 𝔫 := dyadicFullLevel D I.𝔠; let ψ := dyadicFullChar D I.O₀ I.𝔠 I.hadm
  have : Module.Finite ℤ_[2] R := moduleFinite_dyadicHiRingOver_padicInt (F := F) (H := H) I.O₀ D.τ; have : IsNoetherianRing R := isNoetherianRing_of_finite_padicInt (p := 2) R
  have : Module.Finite R I.M := Module.Finite.of_injective (Submodule.inclusion hM_le) (Submodule.inclusion_injective _)
  let Tglob := heckeAlgebraOn (I.k : ℤ) 𝔫 ψ (dyadicHeckePrimes D) I.M I.hM
  letI : CommRing Tglob := commRing_heckeAlgebraOn (I.k : ℤ) 𝔫 ψ (dyadicHeckePrimes D) I.M I.hM
  have hFin_R : Module.Finite R Tglob := moduleFinite_heckeAlgebraOn (I.k : ℤ) 𝔫 ψ (dyadicHeckePrimes D) I.M I.hM
  letI : Algebra I.O₀ Tglob := Algebra.compHom Tglob (algebraMap I.O₀ R)
  have : IsScalarTower I.O₀ R Tglob := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.IsTorsionFree I.O₀ R := isTorsionFree_dyadicHiRingOver_O D I.O₀
  have hTF_glob : Module.IsTorsionFree I.O₀ Tglob :=
    isTorsionFree_heckeAlgebraOn (O := I.O₀) (R := R) (I.k : ℤ) 𝔫 ψ (dyadicHeckePrimes D) I.M I.hM
  letI : Algebra ℤ_[2] Tglob := Algebra.compHom Tglob (algebraMap ℤ_[2] R)
  have hFin_2 : Module.Finite ℤ_[2] Tglob :=
    have : IsScalarTower ℤ_[2] R Tglob := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl; Module.Finite.trans R Tglob
  let genOp (v : HeightOneSpectrum (𝓞 F)) : Tglob :=
    if hv : v ∈ dyadicHeckePrimes D then ⟨(heckeQ (I.k : ℤ) 𝔫 ψ (primeIdeal0 v)).restrict (I.hM v hv), Algebra.subset_adjoin ⟨⟨v, hv⟩, rfl⟩⟩ else 0
  have hgenOp : ∀ v (hv : v ∈ dyadicHeckePrimes D), ((genOp v).1 ⟨I.Fk, hFk⟩).1 = heckeQ (I.k : ℤ) 𝔫 ψ (primeIdeal0 v) I.Fk :=
    fun v hv ↦ by dsimp only [genOp]; simp only [hv, ↓reduceDIte]; rfl
  let I_ann : Ideal Tglob := heckeCoeffAnnIdeal (I.k : ℤ) 𝔫 ψ (dyadicHeckePrimes D) I.M I.hM J ⟨I.Fk, hFk⟩
  let W := Tglob ⧸ I_ann; let mk_ann : Tglob →ₐ[R] W := Ideal.Quotient.mkₐ R I_ann
  have hmk_T : ∀ v, v ∉ D.S → v ∉ D.T → mk_ann (genOp v) = algebraMap R W (1 + diamondChar F H R v) := fun v hvS hvT ↦ by
    rw [← sub_eq_zero, ← AlgHom.commutes mk_ann, ← map_sub]
    change Ideal.Quotient.mk I_ann (genOp v - algebraMap R Tglob (1 + diamondChar F H R v)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]; intro 𝔪
    change (((genOp v).1 ⟨I.Fk, hFk⟩).1.coeff 𝔪 - ((1 + diamondChar F H R v) • I.Fk).coeff 𝔪) - 0 ∈ J
    rw [sub_zero, hgenOp v (Or.inl ⟨hvS, hvT⟩)]; exact hT_cong v hvS hvT 𝔪
  have hmk_U : ∀ v ∈ D.S, mk_ann (genOp v) = 1 := fun v hvS ↦ by
    rw [← sub_eq_zero, ← map_one mk_ann, ← map_sub]
    change Ideal.Quotient.mk I_ann (genOp v - 1) = 0; rw [Ideal.Quotient.eq_zero_iff_mem]; intro 𝔪
    change (((genOp v).1 ⟨I.Fk, hFk⟩).1.coeff 𝔪 - I.Fk.coeff 𝔪) - 0 ∈ J; rw [sub_zero, hgenOp v (Or.inr hvS)]; exact hU_cong v hvS 𝔪
  have hsurj_RW : Function.Surjective (Algebra.ofId R W) := fun w ↦ by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective w
    suffices h : ∀ (f : Module.End R I.M) (hf : f ∈ Tglob), ∃ r : R, algebraMap R W r = mk_ann ⟨f, hf⟩ from h t.1 t.2
    intro f hf; induction hf using Algebra.adjoin_induction with
    | mem _ hy =>
      rcases hy with ⟨⟨v, hv⟩, rfl⟩
      rw [show (⟨(heckeQ (I.k : ℤ) 𝔫 ψ (primeIdeal0 v)).restrict (I.hM v hv), Algebra.subset_adjoin ⟨⟨v, hv⟩, rfl⟩⟩ : Tglob) = genOp v from by dsimp only [genOp]; simp only [hv, ↓reduceDIte]]
      rcases hv with ⟨hvS, hvT⟩ | hvS
      · exact ⟨1 + diamondChar F H R v, (hmk_T v hvS hvT).symm⟩
      · exact ⟨1, (map_one (algebraMap R W)).trans (hmk_U v hvS).symm⟩
    | algebraMap r => exact ⟨r, (AlgHom.commutes mk_ann r).symm⟩
    | add x₁ y₁ hx₁ hy₁ ih₁ ih₂ => obtain ⟨r₁, hr₁⟩ := ih₁; obtain ⟨r₂, hr₂⟩ := ih₂; exact ⟨r₁ + r₂, by rw [(algebraMap R W).map_add, hr₁, hr₂]; exact (mk_ann.map_add ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩).symm⟩
    | mul x₁ y₁ hx₁ hy₁ ih₁ ih₂ => obtain ⟨r₁, hr₁⟩ := ih₁; obtain ⟨r₂, hr₂⟩ := ih₂; exact ⟨r₁ * r₂, by rw [(algebraMap R W).map_mul, hr₁, hr₂]; exact (mk_ann.map_mul ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩).symm⟩
  have hker_RW : RingHom.ker (Algebra.ofId R W).toRingHom = J := by
    ext r; change Ideal.Quotient.mk I_ann (algebraMap R Tglob r) = 0 ↔ r ∈ J; rw [Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun hr ↦ ?_, fun hr 𝔪 ↦ by simpa [QExpansion.coeff] using J.mul_mem_right (I.Fk.coeff 𝔪) hr⟩
    have hr1 : r * I.Fk.coeff 1 - 0 ∈ J := hr 1; rw [sub_zero] at hr1; simpa [mul_sub, mul_one] using J.sub_mem hr1 (J.mul_mem_left r hFk_one)
  let eW : (R ⧸ J) ≃ₐ[R] W := (Ideal.quotientEquivAlgOfEq R hker_RW.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj_RW)
  have hadjoin_glob : Algebra.adjoin R (genOp '' dyadicHeckePrimes D) = (⊤ : Subalgebra R Tglob) := by
    rw [eq_top_iff]; intro t _
    suffices h : ∀ (f : Module.End R I.M) (hf : f ∈ Tglob), (⟨f, hf⟩ : Tglob) ∈ Algebra.adjoin R (genOp '' dyadicHeckePrimes D) from h t.1 t.2
    intro f hf; induction hf using Algebra.adjoin_induction with
    | mem _ hy => rcases hy with ⟨⟨v, hv⟩, rfl⟩; exact Algebra.subset_adjoin ⟨v, hv, by dsimp only [genOp]; simp only [hv, ↓reduceDIte]⟩
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | add _ _ _ _ ih₁ ih₂ => exact Subalgebra.add_mem _ ih₁ ih₂
    | mul _ _ _ _ ih₁ ih₂ => exact Subalgebra.mul_mem _ ih₁ ih₂
  exact assembleDyadicDatumFromHecke D Θ_sharp I.O₀ hfinO hx_eq hx_nzd hx_nu hk_odd hk3 hk_cong
    hFin_2 hFin_R hRed hTF_glob genOp hadjoin_glob (eW.symm.toAlgHom.comp mk_ann)
    (eW.symm.surjective.comp Ideal.Quotient.mk_surjective)
    (fun v hvS hvT ↦ by change eW.symm (mk_ann (genOp v)) = _; rw [hmk_T v hvS hvT, AlgEquiv.commutes eW.symm]; rfl)
    (fun v hvS ↦ by change eW.symm (mk_ann (genOp v)) = 1; rw [hmk_U v hvS, map_one])

/-- `SillimanHMFFor C` produces a `ConcreteDyadicHeckeInput D Θ_sharp` on `dyadicOrdCuspForms` for `F` in `C`. -/
theorem exists_concreteDyadicHeckeInput_of_sillimanFor (C : BaseFieldClass) (hC : C.pred F)
    (D : DyadicData F H) (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (hΘ : IsStickelbergerSharpT F H D.S D.T Θ_sharp) {x₀ : dyadicHiRing F H D.τ}
    (hx₀_eq : (2 : dyadicHiRing F H D.τ) ^ Module.finrank ℚ F * x₀ = algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ) Θ_sharp)
    (hx₀_nzd : x₀ ∈ (dyadicHiRing F H D.τ)⁰) (hx₀_nu : ¬ IsUnit x₀) (hSill : SillimanHMFFor C) :
    Nonempty (ConcreteDyadicHeckeInput D Θ_sharp) := by
  classical
  obtain ⟨P⟩ := (inferInstance : Nonempty (PolarizationData F))
  obtain ⟨𝔠, hadm, h𝔠⟩ := exists_admissible_modulus_exact (F := F) (H := H) D.S D.hS_ram
  have hS_dvd : ∀ 𝔭 ∈ D.S, 𝔭.asIdeal ∣ (dyadicFullLevel D 𝔠).1 := fun 𝔭 h𝔭 ↦ dvd_mul_of_dvd_left ((h𝔠 𝔭).mpr h𝔭) _
  obtain ⟨O₀, _, _, _, _, hfinO, hb2⟩ := hSill.2.2.2.1 F H hC D Θ_sharp hΘ P 𝔠 hadm (fun v hv ↦ (h𝔠 v).mp hv)
  let R := dyadicHiRingOver F H O₀ D.τ; let x : R := dyadicHiRingBaseChange (F := F) (H := H) O₀ D.τ x₀
  have hx_eq : (2 : R) ^ Module.finrank ℚ F * x = algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R Θ_sharp := by
    rw [← dyadicHiRingBaseChange_algebraMap (F := F) (H := H) O₀ D.τ Θ_sharp, ← hx₀_eq, map_mul, map_pow, map_ofNat]
  obtain ⟨hx_nzd, hx_nu⟩ := dyadicHiRingBaseChange_nzd_and_not_isUnit D O₀ hx₀_nzd hx₀_nu
  obtain ⟨k, hk_odd, hk3, hk_cong, Ftilde, hFtilde_mem, hFtilde_cong⟩ := hb2 x hx_eq
  obtain ⟨Fk, hFk, hT_cong, hU_cong, hFk_one⟩ := exists_dyadic_ordinary_cuspForm D O₀ P 𝔠 hadm h𝔠 hS_dvd hk3 hk_cong hFtilde_mem hFtilde_cong
  let 𝔫 := dyadicFullLevel D 𝔠; let ψ := dyadicFullChar D O₀ 𝔠 hadm
  have : Module.Finite ℤ_[2] R := moduleFinite_dyadicHiRingOver_padicInt (F := F) (H := H) O₀ D.τ; have : IsNoetherianRing R := isNoetherianRing_of_finite_padicInt (p := 2) R
  have : IsAdicComplete (Ideal.span {(2 : R)}) R := isAdicComplete_span_prime_of_finite (p := 2) R; have : Finite (R ⧸ Ideal.span {(2 : R)}) := finite_quot_span_prime_of_finite (p := 2) R
  let M := dyadicOrdCuspForms D O₀ P 𝔠 hadm hS_dvd (k := (k : ℤ)) (by omega)
  have hM_le : M ≤ cuspFormsOverChar P (k : ℤ) 𝔫 R ψ := Submodule.map_subtype_le _ _
  have hM : ∀ v ∈ dyadicHeckePrimes D, ∀ c ∈ M, heckeQ (k : ℤ) 𝔫 ψ (primeIdeal0 v) c ∈ M := fun v _ _ hc ↦
    heckeQ_mem_ordCuspFormsOverChar P (Ideal.span {(2 : R)}) (by omega) 𝔫 ψ D.S hS_dvd
      (hSill.1 F hC P (k : ℤ) (by omega) 𝔫).2 (complex_separates_dyadicHiRingOver D O₀) v hc
  have hU_bij := heckeQProd_bijOn_ordCuspFormsOverChar P (Ideal.span {(2 : R)}) (k := (k : ℤ)) (by omega) 𝔫 ψ D.S hS_dvd
  have hRed := hSill.2.2.2.2.2.2 F H hC D O₀ P 𝔠 hadm (fun v hv ↦ (h𝔠 v).mp hv)
    ∅ (Finset.empty_subset _) .one (k : ℤ) (by omega : (2 : ℤ) ≤ k) M hM_le hM hU_bij
  exact ⟨⟨O₀, P, 𝔠, hadm, x, k, M, Fk, hM, ⟨hfinO, h𝔠, hx_eq, hx_nzd, hx_nu, hk_odd, hk3, hk_cong,
    hM_le, hU_bij, hRed, hFk, hT_cong, hU_cong, hFk_one⟩⟩⟩

/-- Contract `#7` (`SillimanHMFProp`) produces a `ConcreteDyadicHeckeInput D Θ_sharp` on `dyadicOrdCuspForms`. -/
theorem exists_concreteDyadicHeckeInput_of_silliman (D : DyadicData F H) (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (hΘ : IsStickelbergerSharpT F H D.S D.T Θ_sharp) {x₀ : dyadicHiRing F H D.τ}
    (hx₀_eq : (2 : dyadicHiRing F H D.τ) ^ Module.finrank ℚ F * x₀ = algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ) Θ_sharp)
    (hx₀_nzd : x₀ ∈ (dyadicHiRing F H D.τ)⁰) (hx₀_nu : ¬ IsUnit x₀) (hSill : SillimanHMFProp) :
    Nonempty (ConcreteDyadicHeckeInput D Θ_sharp) :=
  exists_concreteDyadicHeckeInput_of_sillimanFor .all trivial D Θ_sharp hΘ hx₀_eq hx₀_nzd hx₀_nu
    (sillimanHMFFor_all_iff.mpr hSill)

end ConcreteDyadic

end Lib.BrumerStark
