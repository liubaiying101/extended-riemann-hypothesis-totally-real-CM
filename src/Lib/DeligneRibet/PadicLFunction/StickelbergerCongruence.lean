module

public import Lib.BrumerStark.Core.Defs
public import Lib.BrumerStark.IwasawaStickelberger
import Lib.BrumerStark.DeligneRibetPrime
import Lib.DeligneRibet.Bridge
import Lib.DeligneRibet.NotDvdAbsNorm
import Lib.DeligneRibet.RayClassPrime
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Lattice
import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Local
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Deligne–Ribet Stickelberger Congruences and Dasgupta–Kakde Lemma 8.16

Provides the `ℓ`-adic congruence between higher Stickelberger elements `Θ_{S,T}^#(1 - k)` and
`Θ_{S,T}^#(0)` for `k ≡ 1 (mod (ℓ - 1) ℓ^N)` and its Case-1 consequence (Dasgupta–Kakde,
*Ann. of Math.* **197** (2023), Lemma 8.16):

* `smoothedLValueAtOneSubT` and `IsStickelbergerSharpAtOneSubT`: `(S, T)`-smoothed Hecke
  `L`-values at `s = 1 - k` (`k ≥ 1`) and the corresponding rational Stickelberger element
  `Θ_{S,T}^#(1 - k) ∈ ℚ[Gal(H/F)]`.
* `exists_stickelbergerSharpAtOneSubT`, `isStickelbergerSharpAtOneSubT_unique`,
  `stickelberger_euler_depletion_oneSub`: existence, uniqueness, and Euler-factor depletion.
* `stickelberger_padic_cong` and `stickelberger_smoothed_padic_integral`: Deligne–Ribet `ℓ`-adic
  congruence `Θ_{S,T}^#(1 - k) ≡ Θ_{S,T}^#(0) (mod ℓ^m)` and integrality, built on
  `Lib.DeligneRibet.PadicLFunction.{abelValue_cong_zero, rayZetaValMod}` and
  `Lib.BrumerStark.DeligneRibetPrime`.
* `exists_case1_stickelberger_ratio`: DK Lemma 8.16 producing the non-zerodivisor
  `x = Θ_{S₀}^#(1 - k) / Θ_{S₀}^#(0) ∈ R_Ψ` congruent to `∏_{v ∣ ℓ} (1 - σ_v)` modulo `𝔪_{R_Ψ}`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark Lib.Iwasawa Lib.DeligneRibet Lib.DeligneRibet.PadicLFunction
open scoped NumberField MonoidAlgebra BigOperators nonZeroDivisors IsMulCommutative Classical

namespace Lib.DeligneRibet.PadicLFunction

section HigherStickelberger

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- The `(S, T)`-smoothed Hecke `L`-value `L_{S,T}(χ, 1 - k)` at `s = 1 - k` (`k ≥ 1`). -/
def smoothedLValueAtOneSubT [IsAbelianGalois F H]
    (S T : Finset (HeightOneSpectrum (𝓞 F))) (k : ℕ) (χ : (H ≃ₐ[F] H) →* ℂˣ) : ℂ :=
  let hχ := galCharToHecke F H χ
  let hfin := galCharToHecke_isFiniteOrder F H χ
  sDepletedHeckeL S hχ hfin (1 - (k : ℤ) : ℂ) *
    ∏ v ∈ T, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) ^ k * localEulerCoeff hχ v)

@[simp]
theorem smoothedLValueAtOneSubT_one [IsAbelianGalois F H]
    (S T : Finset (HeightOneSpectrum (𝓞 F))) (χ : (H ≃ₐ[F] H) →* ℂˣ) :
    smoothedLValueAtOneSubT F H S T 1 χ = smoothedLValueT F H S T χ := by
  classical
  simp only [smoothedLValueAtOneSubT, smoothedLValueT, sDepletedHeckeL, localEulerCoeff,
    Nat.cast_one, Int.cast_one, sub_self, neg_zero, Complex.cpow_zero, mul_one, pow_one]

/-- Interpolation characterization of the higher Stickelberger element
`Θ_{S,T}^#(1 - k) ∈ ℚ[Gal(H/F)]`: `∑_σ Θ(σ) χ(σ) = L_{S,T}(χ, 1 - k)` for every
`χ : Gal(H/F) →* ℂˣ`. -/
def IsStickelbergerSharpAtOneSubT [IsAbelianGalois F H]
    (S T : Finset (HeightOneSpectrum (𝓞 F))) (k : ℕ)
    (Θ : MonoidAlgebra ℚ (H ≃ₐ[F] H)) : Prop :=
  ∀ χ : (H ≃ₐ[F] H) →* ℂˣ,
    (∑ σ : H ≃ₐ[F] H, (Θ.coeff σ : ℂ) * (χ σ : ℂ)) = smoothedLValueAtOneSubT F H S T k χ

/-- Evaluation of a rational group-ring element `Θ ∈ ℚ[G]` at a character `ψ : G →* Oˣ`, valued in
`FractionRing O`. -/
def charEvalRat {G O : Type*} [CommGroup G] [CommRing O] [IsDomain O] [CharZero O]
    (ψ : G →* Oˣ) (Θ : MonoidAlgebra ℚ G) : FractionRing O :=
  ((Units.map (algebraMap O (FractionRing O)).toMonoidHom).comp ψ).charEval
    (MonoidAlgebra.mapRingHom G (Rat.castHom (FractionRing O)) Θ)

private lemma charEval_mapRingHom_ratCast {G K : Type*} [CommGroup G] [Fintype G] [Field K] [CharZero K] (Θ : MonoidAlgebra ℚ G) (χ : G →* Kˣ) :
    χ.charEval (MonoidAlgebra.mapRingHom G (Rat.castHom K) Θ) = ∑ σ : G, (Θ.coeff σ : K) * (χ σ : K) := by
  classical
  have hsum : Θ = ∑ σ : G, MonoidAlgebra.single σ (Θ.coeff σ) := by ext τ; simp [MonoidAlgebra.coeff_sum]
  nth_rw 1 [hsum]; simp only [map_sum, MonoidAlgebra.mapRingHom_single]; exact Finset.sum_congr rfl fun σ _ ↦ by simp [MonoidHom.charEval]

/-- Uniqueness of a rational Stickelberger element `Θ_{S,T}^#(1 - k) ∈ ℚ[Gal(H/F)]`. -/
theorem isStickelbergerSharpAtOneSubT_unique [IsAbelianGalois F H] (S T : Finset (HeightOneSpectrum (𝓞 F))) (k : ℕ)
    {Θ₁ Θ₂ : MonoidAlgebra ℚ (H ≃ₐ[F] H)} (h₁ : IsStickelbergerSharpAtOneSubT F H S T k Θ₁) (h₂ : IsStickelbergerSharpAtOneSubT F H S T k Θ₂) : Θ₁ = Θ₂ := by
  let : NeZero (Monoid.exponent (H ≃ₐ[F] H)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have heq := TauCeti.eq_of_forall_charEval_eq (O := ℂ) (G := H ≃ₐ[F] H) (x := MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Rat.castHom ℂ) Θ₁)
    (y := MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Rat.castHom ℂ) Θ₂) fun χ ↦ by rw [charEval_mapRingHom_ratCast, charEval_mapRingHom_ratCast, h₁ χ, h₂ χ]
  ext σ; exact Rat.cast_injective (α := ℂ) (by simpa using congrArg (fun x : MonoidAlgebra ℂ (H ≃ₐ[F] H) ↦ x.coeff σ) heq)

private lemma exists_admissible_fullRealModulus [IsTotallyReal F] [IsAbelianGalois F H] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS_ram : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) (P : Ideal (𝓞 F)) (hP_ne : P ≠ ⊥) (hP_supp : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ P → v ∈ S) :
    ∃ (𝔣 : Ideal (𝓞 F)) (hbot : 𝔣 ≠ ⊥), let 𝔪 := fullRealModulus 𝔣 hbot; IsFullRealModulus 𝔪 ∧ 𝔪.support = S ∧ IsAdmissibleModulus F H 𝔪 ∧ 𝔪.finitePart ≤ P := by
  classical
  let cond := abelianConductor F H; let 𝔣 : Ideal (𝓞 F) := P * ∏ v ∈ S, v.asIdeal ^ max 1 (cond.exponent v)
  refine ⟨𝔣, mul_ne_zero hP_ne (Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero _ v.ne_bot), isFullRealModulus_fullRealModulus 𝔣 _, ?_, ?_, Ideal.mul_le_left⟩
  · ext v; rw [Modulus.mem_support_iff]; change v.asIdeal ∣ 𝔣 ↔ v ∈ S
    refine ⟨fun hv ↦ ?_, fun hv ↦ dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self _ (by positivity)) (Finset.dvd_prod_of_mem (fun u : HeightOneSpectrum (𝓞 F) ↦ u.asIdeal ^ max 1 (cond.exponent u)) hv)) _⟩
    rcases (HeightOneSpectrum.prime v).dvd_or_dvd hv with hP | hprod
    · exact hP_supp v hP
    · obtain ⟨u, huS, hvu⟩ := ((HeightOneSpectrum.prime v).dvd_finsetProd_iff (fun u : HeightOneSpectrum (𝓞 F) ↦ u.asIdeal ^ max 1 (cond.exponent u))).mp hprod
      exact (HeightOneSpectrum.ext (u.isMaximal.eq_of_le v.isPrime.ne_top fun x hx ↦ v.isPrime.mem_of_pow_mem _ (Ideal.le_of_dvd hvu (Ideal.pow_mem_pow hx _)))) ▸ huS
  · rw [isAdmissibleModulus_iff_abelianConductor_dvd, Modulus.dvd_iff]; refine ⟨?_, fun w _ ↦ (Set.Finite.mem_toFinset _).mpr (Set.mem_univ w)⟩
    rw [Ideal.dvd_iff_le]; change 𝔣 ≤ cond.finitePart; rw [← Ideal.iInf_maxPowDividing_eq cond.finitePart_ne_bot, le_iInf_iff]; intro v; rw [HeightOneSpectrum.maxPowDividing, ← Modulus.exponent_def]
    by_cases hv : v ∈ cond.support
    · have hvS : v ∈ S := (by
        by_contra hv_notS; obtain ⟨⟨Q₀, hQ₀p, hQ₀lo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 H))); let w : HeightOneSpectrum (𝓞 H) := ⟨Q₀, hQ₀p, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q₀⟩; have : w.asIdeal.LiesOver v.asIdeal := hQ₀lo; have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot; have : Finite (𝓞 H ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot; have := HeightOneSpectrum.isAbelianGalois_adicCompletion v w
        open scoped AdicCompletionExtension in
        have hexp0 : cond.exponent v = 0 := (by rw [exponent_abelianConductor v w, TauCeti.ClassFieldTheory.conductorExponent_eq_zero_iff, TauCeti.isUnramified_iff_ramificationIndex_eq_one, HeightOneSpectrum.ramificationIndex_adicCompletion, Ideal.ramificationIdx_eq_one_iff]; exact hS_ram v hv_notS Q₀ hQ₀p hQ₀lo)
        exact (Modulus.exponent_pos_of_mem_support hv).ne' hexp0)
      exact Ideal.le_of_dvd (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (le_max_right 1 _)) (Finset.dvd_prod_of_mem (fun u : HeightOneSpectrum (𝓞 F) ↦ u.asIdeal ^ max 1 (cond.exponent u)) hvS)) _)
    · rw [not_not.mp fun hne ↦ hv ((Modulus.mem_support_iff_exponent_ne_zero cond v).mpr hne), pow_zero, Ideal.one_eq_top]; exact le_top

private lemma localEulerCoeff_galCharToHecke [IsAbelianGalois F H] (χ : (H ≃ₐ[F] H) →* ℂˣ) {v : HeightOneSpectrum (𝓞 F)} (hv : Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    localEulerCoeff (galCharToHecke F H χ) v = (χ (ideleClassArtinMap F H (primeIdeleClass F v)) : ℂ) := by
  unfold localEulerCoeff; convert (New.Tower.alpogeCoeff_asIdeal_eq _ (galCharToHecke_isFiniteOrder F H χ) v).symm.trans (coeff_galCharToHecke_of_isUnramifiedIn χ v hv)

private lemma raySum_mul_euler_isStickelbergerSharp [IsTotallyReal F] [IsAbelianGalois F H] (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hS_ram : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) (hST : Disjoint S T) (𝔪 : Modulus F) (hreal : IsFullRealModulus 𝔪) (hsupp : 𝔪.support = S) (hadm : IsAdmissibleModulus F H 𝔪) {k : ℕ} (hk : 1 ≤ k) :
    letI := Fintype.ofFinite (RayClassGroup 𝔪); IsStickelbergerSharpAtOneSubT F H S T k ((∏ v ∈ T, (1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F v)) ((Ideal.absNorm v.asIdeal : ℚ) ^ k))) * ∑ b : RayClassGroup 𝔪, MonoidAlgebra.single (rayClassArtinMap 𝔪 hadm b) (rayZetaValMod 𝔪 b k hk)) := by
  classical
  let := Fintype.ofFinite (RayClassGroup 𝔪); intro χ; rw [← charEval_mapRingHom_ratCast, map_mul, map_mul]
  have hΘ : χ.charEval (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Rat.castHom ℂ) (∑ b : RayClassGroup 𝔪, MonoidAlgebra.single (rayClassArtinMap 𝔪 hadm b) (rayZetaValMod 𝔪 b k hk))) = sDepletedHeckeL S (galCharToHecke F H χ) (galCharToHecke_isFiniteOrder F H χ) (1 - (k : ℤ) : ℂ) := (by rw [charEval_mapRingHom_ratCast]; have hc : ∀ σ, ((∑ b : RayClassGroup 𝔪, MonoidAlgebra.single (rayClassArtinMap 𝔪 hadm b) (rayZetaValMod 𝔪 b k hk)).coeff σ : ℂ) = ∑ b : RayClassGroup 𝔪, if rayClassArtinMap 𝔪 hadm b = σ then (rayZetaValMod 𝔪 b k hk : ℂ) else 0 := (fun σ ↦ by simp [MonoidAlgebra.coeff_sum, Finsupp.single_apply, Rat.cast_sum, apply_ite (Rat.cast : ℚ → ℂ)]); simp_rw [hc, Finset.sum_mul]; rw [Finset.sum_comm, sDepletedHeckeL_galCharToHecke_eq_rayZetaSum S χ 𝔪 hreal hsupp hadm hk]; exact Finset.sum_congr rfl fun b _ ↦ by rw [Finset.sum_eq_single (rayClassArtinMap 𝔪 hadm b)] <;> simp (config := {contextual := true}) [mul_comm, eq_comm])
  have hδ : χ.charEval (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Rat.castHom ℂ) (∏ v ∈ T, (1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F v)) ((Ideal.absNorm v.asIdeal : ℚ) ^ k)))) = ∏ v ∈ T, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) ^ k * localEulerCoeff (galCharToHecke F H χ) v) := (by rw [map_prod, map_prod]; refine Finset.prod_congr rfl fun v hvT ↦ ?_; rw [map_sub, map_one, map_sub, map_one, MonoidAlgebra.mapRingHom_single, localEulerCoeff_galCharToHecke F H χ (hS_ram v (Finset.disjoint_right.mp hST hvT))]; simp [MonoidHom.charEval])
  rw [hΘ, hδ, mul_comm]; rfl

/-- Existence of the rational Stickelberger element `Θ_{S,T}^#(1 - k) ∈ ℚ[Gal(H/F)]` for `k ≥ 1`, `F` totally real, `S` containing all primes ramified in `H / F`, and `Disjoint S T`. -/
theorem exists_stickelbergerSharpAtOneSubT [IsTotallyReal F] [IsAbelianGalois F H] (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) (hST : Disjoint S T) {k : ℕ} (hk : 1 ≤ k) :
    ∃ Θ : MonoidAlgebra ℚ (H ≃ₐ[F] H), IsStickelbergerSharpAtOneSubT F H S T k Θ := by
  obtain ⟨𝔣, hbot, hreal, hsupp, hadm, -⟩ := exists_admissible_fullRealModulus F H S hS_ram ⊤ top_ne_bot fun v hv ↦ False.elim (v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd hv)))
  exact ⟨_, raySum_mul_euler_isStickelbergerSharp F H S T hS_ram hST (fullRealModulus 𝔣 hbot) hreal hsupp hadm hk⟩

/-- Euler-factor depletion identity for higher Stickelberger elements at `s = 1 - k` (`k ≥ 1`): enlarging `S₀ ⊆ S` multiplies `Θ_{S₀,T}^#(1 - k)` by `∏_{v ∈ S \ S₀} (1 - N(v)^{k-1} σ_v)`. -/
theorem stickelberger_euler_depletion_oneSub [IsTotallyReal F] [IsAbelianGalois F H] {S₀ S T : Finset (HeightOneSpectrum (𝓞 F))} (hS : S₀ ⊆ S) (hST : Disjoint S T)
    (hS₀_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S₀ → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) {k : ℕ} (hk : 1 ≤ k) {Θ₀ Θ : MonoidAlgebra ℚ (H ≃ₐ[F] H)}
    (hΘ₀ : IsStickelbergerSharpAtOneSubT F H S₀ T k Θ₀) (hΘ : IsStickelbergerSharpAtOneSubT F H S T k Θ) :
    Θ = Θ₀ * ∏ v ∈ S \ S₀, (1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F v)) ((Ideal.absNorm v.asIdeal : ℚ) ^ (k - 1))) := by
  classical
  have _ := hST; refine isStickelbergerSharpAtOneSubT_unique F H S T k hΘ fun χ ↦ ?_; rw [← charEval_mapRingHom_ratCast, map_mul, map_mul, charEval_mapRingHom_ratCast, hΘ₀ χ, map_prod, map_prod]
  have hprod : ∏ x ∈ S \ S₀, χ.charEval ((MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Rat.castHom ℂ)) (1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F x)) ((Ideal.absNorm x.asIdeal : ℚ) ^ (k - 1)))) = ∏ v ∈ S \ S₀, ((1 : ℂ) - localEulerCoeff (galCharToHecke F H χ) v * (Ideal.absNorm v.asIdeal : ℂ) ^ (k - 1)) :=
    Finset.prod_congr rfl fun v hv ↦ by rw [map_sub, map_one, map_sub, map_one, MonoidAlgebra.mapRingHom_single, localEulerCoeff_galCharToHecke F H χ (hS₀_ram v (Finset.mem_sdiff.mp hv).2)]; simp [MonoidHom.charEval, mul_comm]
  rw [hprod]; simp only [smoothedLValueAtOneSubT, sDepletedHeckeL_at_one_sub _ _ _ hk, ← Finset.prod_sdiff hS]; ring

end HigherStickelberger

section PadicCongruence
open Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.DegOneRay
variable (F H : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H]

private lemma norm_sum_le_padic {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ_[ℓ]) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with | empty => simpa using hC | insert a t hat ih => rw [Finset.sum_insert hat]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a (Finset.mem_insert_self a t)) (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private lemma norm_mul_monoidAlgebra_le {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [CommGroup G] [Fintype G] {A B : MonoidAlgebra ℚ G} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hA : ∀ g, ‖(A.coeff g : ℚ_[ℓ])‖ ≤ C₁) (hB : ∀ g, ‖(B.coeff g : ℚ_[ℓ])‖ ≤ C₂) : ∀ g, ‖((A * B).coeff g : ℚ_[ℓ])‖ ≤ C₁ * C₂ := fun g ↦ by
  classical
  have hcs : ∀ (σ : G) (r : ℚ) (x : MonoidAlgebra ℚ G) (y : G), (MonoidAlgebra.single σ r * x).coeff y = r * x.coeff (σ⁻¹ * y) := fun σ r x y ↦ MonoidAlgebra.coeff_single_mul_eq_mul_coeff (σ⁻¹ * y) fun _ _ ↦ ⟨fun h ↦ by rw [← h, inv_mul_cancel_left], fun h ↦ by rw [h, mul_inv_cancel_left]⟩
  have hc : (A * B).coeff g = ∑ τ : G, A.coeff τ * B.coeff (τ⁻¹ * g) := by conv_lhs => rw [show A = ∑ τ : G, MonoidAlgebra.single τ (A.coeff τ) by ext x; simp [MonoidAlgebra.coeff_sum], Finset.sum_mul]; simp [MonoidAlgebra.coeff_sum, hcs]
  rw [hc, Rat.cast_sum]; exact norm_sum_le_padic Finset.univ _ (mul_nonneg hC₁ hC₂) fun τ _ ↦ by rw [Rat.cast_mul, norm_mul]; exact mul_le_mul (hA τ) (hB _) (norm_nonneg _) hC₁

private lemma padic_prod_sub_bound {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [CommGroup G] [Fintype G] {fk f1 Θk Θ1 : MonoidAlgebra ℚ G} {C : ℝ} (hC : 0 ≤ C)
    (hfk : ∀ g, ‖(fk.coeff g : ℚ_[ℓ])‖ ≤ 1) (hfd : ∀ g, ‖((fk - f1).coeff g : ℚ_[ℓ])‖ ≤ C) (hΘd : ∀ g, ‖((Θk - Θ1).coeff g : ℚ_[ℓ])‖ ≤ C) (hΘ1 : ∀ g, ‖(Θ1.coeff g : ℚ_[ℓ])‖ ≤ 1) (σ : G) :
    ‖(((fk * Θk).coeff σ - (f1 * Θ1).coeff σ : ℚ) : ℚ_[ℓ])‖ ≤ C := by
  have hA := norm_mul_monoidAlgebra_le zero_le_one hC hfk hΘd σ; rw [one_mul] at hA; have hB := norm_mul_monoidAlgebra_le hC zero_le_one hfd hΘ1 σ; rw [mul_one] at hB
  rw [show (fk * Θk).coeff σ - (f1 * Θ1).coeff σ = (fk * Θk - f1 * Θ1).coeff σ by simp, show fk * Θk - f1 * Θ1 = fk * (Θk - Θ1) + (fk - f1) * Θ1 by ring]
  simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, Rat.cast_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hA hB)

private lemma unit_nat_padic_norm_one {ℓ u : ℕ} [Fact ℓ.Prime] (hu : ¬ ℓ ∣ u) : ‖(u : ℚ_[ℓ])‖ = 1 := by
  obtain ⟨w, hw⟩ := (PadicInt.isUnit_natCast_iff.mpr hu).exists_right_inv; have hw1 : (u : ℚ_[ℓ]) * (w : ℚ_[ℓ]) = 1 := by simpa using congrArg (fun z : ℤ_[ℓ] ↦ (z : ℚ_[ℓ])) hw
  exact le_antisymm (by simpa using Padic.norm_int_le_one (p := ℓ) u) (by have h := mul_le_mul_of_nonneg_left (show ‖(w : ℚ_[ℓ])‖ ≤ 1 from PadicInt.norm_le_one w) (norm_nonneg (u : ℚ_[ℓ])); rwa [← norm_mul, hw1, norm_one, mul_one] at h)

private lemma pow_sub_one_padic_norm_le (ℓ : ℕ) [Fact ℓ.Prime] {a M e : ℕ} (hdiv : M = 0 ∨ (¬ ℓ ∣ a ∧ (ℓ - 1) * ℓ ^ (M - 1) ∣ e)) : ‖(((a : ℚ) ^ e - 1 : ℚ) : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(M : ℤ)) := by
  have hℓ : ℓ.Prime := Fact.out; rcases eq_or_ne M 0 with rfl | hM0
  · rw [Nat.cast_zero, neg_zero, zpow_zero, Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast, Rat.cast_one, sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simpa using Padic.norm_int_le_one (p := ℓ) ((a : ℤ) ^ e)) (by simp))
  · obtain ⟨ha, qe, hqe⟩ := hdiv.resolve_left hM0; have htot : a ^ ((ℓ - 1) * ℓ ^ (M - 1)) ≡ 1 [MOD ℓ ^ M] := by rw [mul_comm, ← Nat.totient_prime_pow hℓ (Nat.pos_of_ne_zero hM0)]; exact Nat.ModEq.pow_totient (Nat.Coprime.pow_right M (hℓ.coprime_iff_not_dvd.mpr ha).symm)
    obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp (by simpa [hqe, pow_mul] using htot.pow qe : a ^ e ≡ 1 [MOD ℓ ^ M]).symm
    rw [show (a : ℚ) ^ e - 1 = (ℓ : ℚ) ^ M * (t : ℚ) by have hc := congrArg (Int.cast : ℤ → ℚ) ht; push_cast at hc; exact hc, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast, norm_mul, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast (ℓ : ℝ) M, ← zpow_neg]; exact mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one t)

private lemma padic_norm_pow_mul_le (ℓ m M : ℕ) [Fact ℓ.Prime] {t : ℤ} {val : ℚ} (hle : (padicValRat ℓ val).natAbs ≤ m - M) (hMm : M ≤ m) :
    ‖(((ℓ : ℚ) ^ m * (t : ℚ) * val : ℚ) : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(M : ℤ)) := by
  have hℓ : ℓ.Prime := Fact.out; if ht0 : t = 0 then simp [ht0] else if hv0 : val = 0 then simp [hv0] else
    rw [Padic.norm_ratCast_le_zpow_neg_iff]; right; have hℓm : padicValRat ℓ ((ℓ : ℚ) ^ m) = m := by rw [show ((ℓ : ℚ) ^ m) = ((ℓ ^ m : ℕ) : ℚ) by push_cast; rfl, padicValRat.of_nat, Nat.multiplicity_prime_pow]
    rw [padicValRat.mul (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne_zero)) (Int.cast_ne_zero.mpr ht0)) hv0, padicValRat.mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne_zero)) (Int.cast_ne_zero.mpr ht0), hℓm]
    have hvt : 0 ≤ padicValRat ℓ (t : ℚ) := by rw [padicValRat.of_int]; exact Nat.cast_nonneg _
    have key : -(padicValRat ℓ val) ≤ ((m - M : ℕ) : ℤ) := Int.le_trans (by rw [← Int.natAbs_neg]; exact Int.le_natAbs) (Int.ofNat_le.mpr hle); omega

private lemma monoidAlgebra_euler_prod_cong {ℓ : ℕ} [Fact ℓ.Prime] {G α : Type*} [CommGroup G] [Fintype G] (s : Finset α) (σ_v : α → G) (c_k c_1 : α → ℚ) {C : ℝ} (hC : 0 ≤ C)
    (hc_k : ∀ v ∈ s, ‖(c_k v : ℚ_[ℓ])‖ ≤ 1) (hc_1 : ∀ v ∈ s, ‖(c_1 v : ℚ_[ℓ])‖ ≤ 1) (hc_d : ∀ v ∈ s, ‖((c_k v - c_1 v : ℚ) : ℚ_[ℓ])‖ ≤ C) :
    (∀ g, ‖((∏ v ∈ s, (1 - MonoidAlgebra.single (σ_v v) (c_k v))).coeff g : ℚ_[ℓ])‖ ≤ 1) ∧ (∀ g, ‖((∏ v ∈ s, (1 - MonoidAlgebra.single (σ_v v) (c_1 v))).coeff g : ℚ_[ℓ])‖ ≤ 1) ∧
    (∀ g, ‖(((∏ v ∈ s, (1 - MonoidAlgebra.single (σ_v v) (c_k v)) - ∏ v ∈ s, (1 - MonoidAlgebra.single (σ_v v) (c_1 v))).coeff g : ℚ) : ℚ_[ℓ])‖ ≤ C) := by
  classical
  have hone : ∀ g : G, ‖(((1 : MonoidAlgebra ℚ G).coeff g : ℚ) : ℚ_[ℓ])‖ ≤ 1 := fun g ↦ by by_cases hg : (1 : G) = g <;> simp [MonoidAlgebra.one_def, hg]
  have hfac : ∀ (f : α → ℚ) (v : α), ‖(f v : ℚ_[ℓ])‖ ≤ 1 → ∀ g, ‖((1 - MonoidAlgebra.single (σ_v v) (f v)).coeff g : ℚ_[ℓ])‖ ≤ 1 := fun f v hf g ↦ by rw [MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, Rat.cast_sub, sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hone g) (by rw [norm_neg]; exact dite (σ_v v = g) (fun hg ↦ by subst hg; simpa using hf) (fun hg ↦ by simp [hg])))
  induction s using Finset.induction_on with
  | empty => exact ⟨hone, hone, fun g ↦ by simp [hC]⟩
  | insert v t hvt ih =>
    obtain ⟨ihk, ih1, ihd⟩ := ih (fun u hu ↦ hc_k u (Finset.mem_insert_of_mem hu)) (fun u hu ↦ hc_1 u (Finset.mem_insert_of_mem hu)) (fun u hu ↦ hc_d u (Finset.mem_insert_of_mem hu))
    rw [Finset.prod_insert hvt, Finset.prod_insert hvt]; have hak := hfac c_k v (hc_k v (Finset.mem_insert_self v t))
    refine ⟨by have h := norm_mul_monoidAlgebra_le zero_le_one zero_le_one hak ihk; simpa only [one_mul] using h, by have h := norm_mul_monoidAlgebra_le zero_le_one zero_le_one (hfac c_1 v (hc_1 v (Finset.mem_insert_self v t))) ih1; simpa only [one_mul] using h, fun g ↦ ?_⟩
    have hd : ∀ x, ‖(((1 - MonoidAlgebra.single (σ_v v) (c_k v)) - (1 - MonoidAlgebra.single (σ_v v) (c_1 v))).coeff x : ℚ_[ℓ])‖ ≤ C := fun x ↦ by rw [show (1 - MonoidAlgebra.single (σ_v v) (c_k v)) - (1 - MonoidAlgebra.single (σ_v v) (c_1 v)) = MonoidAlgebra.single (σ_v v) (c_1 v - c_k v) by simp [MonoidAlgebra.single_sub]]; exact dite (σ_v v = x) (fun hx ↦ by subst hx; simpa [norm_sub_rev] using hc_d v (Finset.mem_insert_self v t)) (fun hx ↦ by simp [hx, hC])
    simpa only [MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, Rat.cast_sub] using padic_prod_sub_bound hC hak hd ihd ih1 g

private lemma smoothed_singleton_cong_and_integral (ℓ : ℕ) [Fact ℓ.Prime] (S : Finset (HeightOneSpectrum (𝓞 F))) (hS_ℓ : primesDividing F ℓ ⊆ S)
    (hS_ram : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) (q : HeightOneSpectrum (𝓞 F)) (hqS : q ∉ S) (M : ℕ) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (Θ_qk Θ_q1 : MonoidAlgebra ℚ (H ≃ₐ[F] H)), IsStickelbergerSharpAtOneSubT F H S {q} k Θ_qk → IsStickelbergerSharpAtOneSubT F H S {q} 1 Θ_q1 →
      (∀ σ, ‖(Θ_qk.coeff σ : ℚ_[ℓ])‖ ≤ 1) ∧ (∀ σ, ‖(Θ_q1.coeff σ : ℚ_[ℓ])‖ ≤ 1) ∧ (M = 0 ∨ (ℓ - 1) * ℓ ^ (M - 1) ∣ (k - 1) → ∀ σ, ‖((Θ_qk.coeff σ - Θ_q1.coeff σ : ℚ) : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(M : ℤ))) := by
  classical
  have hℓ : ℓ.Prime := Fact.out; obtain ⟨𝔣, hbot, hreal, hsupp, hadm, h𝔪_le⟩ := exists_admissible_fullRealModulus F H S hS_ram (powMod F ℓ M) (powMod_ne_bot hℓ.ne_zero M) fun v hv ↦ hS_ℓ (mem_primesDividing.mpr (v.isPrime.mem_of_pow_mem M ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.le_of_dvd hv))))
  let 𝔪 := fullRealModulus 𝔣 hbot; let := Fintype.ofFinite (RayClassGroup 𝔪); let rep : RayClassGroup 𝔪 → integralIdealsPrimeTo 𝔪 := fun c ↦ (idealClass_surjective 𝔪 c).choose
  have hrep : ∀ c, idealClass 𝔪 (rep c) = c := fun c ↦ (idealClass_surjective 𝔪 c).choose_spec; let S_rep : Finset (Ideal (𝓞 F)) := Finset.univ.image fun c : RayClassGroup 𝔪 ↦ (rep c).1
  have hSc : ∀ x ∈ S_rep, CoprimeTo F 𝔣 x := fun x hx ↦ let ⟨c, _, hc⟩ := Finset.mem_image.mp hx; hc ▸ (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪).mpr (rep c).2
  have hSinj : ∀ x ∈ S_rep, ∀ y ∈ S_rep, RayRel F 𝔣 x y → x = y := fun x hx y hy hrel ↦ by obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.mp hy; have heq := (idealClass_eq_iff_rayRel 𝔪 hreal).mpr hrel; rw [hrep c₁, hrep c₂] at heq; rw [heq]
  have hScov : ∀ I, CoprimeTo F 𝔣 I → ∃ x ∈ S_rep, RayRel F 𝔣 I x := fun I hI ↦ let c := idealClass 𝔪 ⟨I, (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪).mp hI⟩; ⟨(rep c).1, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩, (idealClass_eq_iff_rayRel 𝔪 hreal).mp (hrep c).symm⟩
  let e_rep : RayClassGroup 𝔪 ≃ S_rep := Equiv.ofBijective (fun c ↦ ⟨(rep c).1, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩) ⟨fun c₁ c₂ h ↦ by have hcl := (idealClass_eq_iff_rayRel 𝔪 hreal).mpr (show RayRel F 𝔣 (rep c₁ : Ideal (𝓞 F)) (rep c₂ : Ideal (𝓞 F)) by rw [congrArg (Subtype.val : S_rep → Ideal (𝓞 F)) h]; exact rayRel_refl _); rwa [hrep c₁, hrep c₂] at hcl, fun ⟨x, hx⟩ ↦ let ⟨c, _, hc⟩ := Finset.mem_image.mp hx; ⟨c, Subtype.ext hc⟩⟩
  intro k hk Θ_qk Θ_q1 hΘ_qk hΘ_q1; let z₁ : S_rep → ℚ := fun c ↦ rayZetaVal F 𝔣 c.1 hbot (hSc c.1 c.2) 1 le_rfl; let zk : S_rep → ℚ := fun c ↦ rayZetaVal F 𝔣 c.1 hbot (hSc c.1 c.2) k hk
  have hz₁_mod : ∀ c, rayZetaValMod 𝔪 c 1 le_rfl = z₁ (e_rep c) := fun c ↦ by (conv_lhs => rw [← hrep c, rayZetaValMod_idealClass 𝔪 hreal (rep c) 1 le_rfl]); rfl
  have hzk_mod : ∀ c, rayZetaValMod 𝔪 c k hk = zk (e_rep c) := fun c ↦ by (conv_lhs => rw [← hrep c, rayZetaValMod_idealClass 𝔪 hreal (rep c) k hk]); rfl
  let m : ℕ := M + S_rep.attach.sup fun c ↦ max (padicValRat ℓ (z₁ c)).natAbs (padicValRat ℓ (zk c)).natAbs
  have hq_cop : CoprimeTo F 𝔣 q.asIdeal := ⟨q.ne_bot, by_contra fun hne ↦ (hsupp ▸ hqS) ((Modulus.mem_support_iff 𝔪 q).mpr (Ideal.dvd_iff_le.mpr ((q.isMaximal.eq_of_le hne le_sup_left) ▸ le_sup_right)))⟩
  have hq_m : CoprimeTo F (powMod F ℓ m * 𝔣) q.asIdeal := ⟨q.ne_bot, Ideal.isCoprime_iff_sup_eq.mp ((Ideal.isCoprime_iff_sup_eq.mpr (by rw [powMod, ← Ideal.span_singleton_pow, ← Ideal.isCoprime_iff_sup_eq]; exact (Ideal.isCoprime_iff_sup_eq.mpr (by_contra fun hne ↦ hqS (hS_ℓ (mem_primesDividing.mpr ((q.isMaximal.eq_of_le hne le_sup_left) ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))).pow_right)).mul_right (Ideal.isCoprime_iff_sup_eq.mpr hq_cop.2))⟩
  obtain ⟨W, hW0, hW⟩ := exists_avoid_cong_prime_k_prime ℓ 𝔣 hbot M h𝔪_le S_rep hSc hSinj hScov
  obtain ⟨𝔠', h𝔠'p, h𝔠'Np, h𝔠'lt, h𝔠'm, hrel_m, hav⟩ := exists_degOne_prime_in_rayClass F (powMod F ℓ m * 𝔣) q.asIdeal (mul_ne_zero (powMod_ne_bot hℓ.ne_zero m) hbot) hq_m W ℓ hW0
  obtain ⟨τ, hτ, hq_cong⟩ := hW 𝔠' h𝔠'p h𝔠'Np (Nat.ne_of_lt h𝔠'lt) ⟨h𝔠'm.1, top_le_iff.mp (h𝔠'm.2.ge.trans (sup_le_sup_left Ideal.mul_le_right _))⟩ hav
  let τ' : Equiv.Perm (RayClassGroup 𝔪) := (e_rep.trans τ).trans e_rep.symm; let Iq : integralIdealsPrimeTo 𝔪 := ⟨q.asIdeal, (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪).mp hq_cop⟩; let σ_q : H ≃ₐ[F] H := ideleClassArtinMap F H (primeIdeleClass F q)
  have hart_τ' : ∀ c, σ_q * rayClassArtinMap 𝔪 hadm (τ' c) = rayClassArtinMap 𝔪 hadm c := fun c ↦ by
    have hσq : rayClassArtinMap 𝔪 hadm (idealClass 𝔪 Iq) = σ_q := by rw [idealClass_apply, ← rayClassQuotient_primeIdeleClass (TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F 𝔪.support Iq) (TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪.support Iq), rayClassArtinMap_rayClassQuotient hadm]
    have hrel' : RayRel F 𝔪.finitePart (↑(Iq * rep (τ' c))) (↑(rep c)) := (by change RayRel F 𝔣 (q.asIdeal * (rep (τ' c) : Ideal (𝓞 F))) (e_rep c).1; dsimp only [τ', Equiv.trans_apply]; change RayRel F 𝔣 (q.asIdeal * (e_rep (e_rep.symm (τ (e_rep c)))).1) (e_rep c).1; rw [e_rep.apply_symm_apply]; exact rayRel_trans (by simpa only [mul_comm] using rayRel_mul_left (τ (e_rep c)).1 (rayRel_symm (PositivityTheory.PfDRL.rayRel_mono Ideal.mul_le_right hrel_m))) (hτ (e_rep c)))
    have heq := rayRel_idealClass_eq 𝔪 hrel'; rw [map_mul, hrep (τ' c), hrep c] at heq; rw [← hσq, ← map_mul, heq]
  have hshift_norm : ∀ (r : ℕ) (val : ℚ), (padicValRat ℓ val).natAbs ≤ m - M → ‖((((Ideal.absNorm 𝔠' : ℚ) ^ r - (Ideal.absNorm q.asIdeal : ℚ) ^ r) * val : ℚ) : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(M : ℤ)) := fun r val hle ↦ by obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp ((PositivityTheory.PfDRL.absNorm_modEq F ℓ m (PositivityTheory.PfDRL.rayRel_mono Ideal.mul_le_left hrel_m)).pow r).symm; rw [show ((Ideal.absNorm 𝔠' : ℚ) ^ r - (Ideal.absNorm q.asIdeal : ℚ) ^ r) * val = (ℓ : ℚ) ^ m * (t : ℚ) * val by have h := congrArg (Int.cast : ℤ → ℚ) ht; push_cast at h; rw [h]]; exact padic_norm_pow_mul_le ℓ m M hle (Nat.le_add_right _ _)
  let u₁ : RayClassGroup 𝔪 → ℚ := fun c ↦ z₁ (e_rep c) - (Ideal.absNorm q.asIdeal : ℚ) * z₁ (τ (e_rep c)); let uk : RayClassGroup 𝔪 → ℚ := fun c ↦ zk (e_rep c) - (Ideal.absNorm q.asIdeal : ℚ) ^ k * zk (τ (e_rep c))
  have hu_props : ∀ c : RayClassGroup 𝔪, ‖(u₁ c : ℚ_[ℓ])‖ ≤ 1 ∧ ‖(uk c : ℚ_[ℓ])‖ ≤ 1 ∧ ‖(uk c : ℚ_[ℓ]) - (Ideal.absNorm (rep c).1 : ℚ_[ℓ]) ^ (k - 1) * (u₁ c : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(M : ℤ)) := fun c ↦ by
    have hcg := hq_cong k hk (e_rep c); dsimp only at hcg
    have hsh₁ := hshift_norm 1 (z₁ (τ (e_rep c))) (by have := (le_max_left _ _).trans (Finset.le_sup (Finset.mem_attach S_rep (τ (e_rep c))) (f := fun d ↦ max (padicValRat ℓ (z₁ d)).natAbs (padicValRat ℓ (zk d)).natAbs)); omega)
    have hshk := hshift_norm k (zk (τ (e_rep c))) (by have := (le_max_right _ _).trans (Finset.le_sup (Finset.mem_attach S_rep (τ (e_rep c))) (f := fun d ↦ max (padicValRat ℓ (z₁ d)).natAbs (padicValRat ℓ (zk d)).natAbs)); omega)
    have hℓM1 : (ℓ : ℝ) ^ (-(M : ℤ)) ≤ 1 := by rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le))
    have hu₁_sp : (u₁ c : ℚ_[ℓ]) = -((((Ideal.absNorm 𝔠' : ℚ) * z₁ (τ (e_rep c)) - z₁ (e_rep c) : ℚ) : ℚ_[ℓ])) + ((((Ideal.absNorm 𝔠' : ℚ) ^ 1 - (Ideal.absNorm q.asIdeal : ℚ) ^ 1) * z₁ (τ (e_rep c)) : ℚ) : ℚ_[ℓ]) := by dsimp only [u₁]; push_cast; ring
    have huk_sp : (uk c : ℚ_[ℓ]) = -((((Ideal.absNorm 𝔠' : ℚ) ^ k * zk (τ (e_rep c)) - zk (e_rep c) : ℚ) : ℚ_[ℓ])) + ((((Ideal.absNorm 𝔠' : ℚ) ^ k - (Ideal.absNorm q.asIdeal : ℚ) ^ k) * zk (τ (e_rep c)) : ℚ) : ℚ_[ℓ]) := by dsimp only [uk]; push_cast; ring
    refine ⟨by rw [hu₁_sp]; refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hsh₁.trans hℓM1)); dsimp only [z₁, e_rep]; rw [norm_neg]; push_cast; exact hcg.1, by rw [huk_sp]; refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hshk.trans hℓM1)); dsimp only [zk, e_rep]; rw [norm_neg]; push_cast; exact hcg.2.1, ?_⟩
    rw [show (uk c : ℚ_[ℓ]) - (Ideal.absNorm (rep c).1 : ℚ_[ℓ]) ^ (k - 1) * (u₁ c : ℚ_[ℓ]) = -((((Ideal.absNorm 𝔠' : ℚ) ^ k * zk (τ (e_rep c)) - zk (e_rep c) : ℚ) : ℚ_[ℓ]) - (Ideal.absNorm (e_rep c).1 : ℚ_[ℓ]) ^ (k - 1) * (((Ideal.absNorm 𝔠' : ℚ) * z₁ (τ (e_rep c)) - z₁ (e_rep c) : ℚ) : ℚ_[ℓ])) + (((((Ideal.absNorm 𝔠' : ℚ) ^ k - (Ideal.absNorm q.asIdeal : ℚ) ^ k) * zk (τ (e_rep c)) : ℚ) : ℚ_[ℓ]) - (Ideal.absNorm (rep c).1 : ℚ_[ℓ]) ^ (k - 1) * ((((Ideal.absNorm 𝔠' : ℚ) ^ 1 - (Ideal.absNorm q.asIdeal : ℚ) ^ 1) * z₁ (τ (e_rep c)) : ℚ) : ℚ_[ℓ])) by have hrep_eq : (e_rep c).1 = (rep c).1 := rfl; rw [hu₁_sp, huk_sp, hrep_eq]; ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by dsimp only [z₁, zk, e_rep]; rw [norm_neg]; push_cast; exact hcg.2.2) ?_); rw [sub_eq_add_neg]; refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hshk ?_); rw [norm_neg, norm_mul, norm_pow]; exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (by simpa using Padic.norm_int_le_one (p := ℓ) (Ideal.absNorm (rep c).1 : ℤ)))).trans hsh₁
  have hcoeff_eq : ∀ (r : ℕ) (hr : 1 ≤ r) (Θ : MonoidAlgebra ℚ (H ≃ₐ[F] H)) (hΘ : IsStickelbergerSharpAtOneSubT F H S {q} r Θ) (σ : H ≃ₐ[F] H), Θ.coeff σ = ∑ c : RayClassGroup 𝔪, if rayClassArtinMap 𝔪 hadm c = σ then rayZetaValMod 𝔪 c r hr - (Ideal.absNorm q.asIdeal : ℚ) ^ r * rayZetaValMod 𝔪 (τ' c) r hr else 0 := fun r hr Θ hΘ σ ↦ by
    rw [isStickelbergerSharpAtOneSubT_unique F H S {q} r hΘ (raySum_mul_euler_isStickelbergerSharp F H S {q} hS_ram (Finset.disjoint_singleton_right.mpr hqS) 𝔪 hreal hsupp hadm hr), Finset.prod_singleton, sub_mul, one_mul, MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply]
    have hcs : (MonoidAlgebra.single σ_q ((Ideal.absNorm q.asIdeal : ℚ) ^ r) * ∑ c : RayClassGroup 𝔪, MonoidAlgebra.single (rayClassArtinMap 𝔪 hadm c) (rayZetaValMod 𝔪 c r hr)).coeff σ = ((Ideal.absNorm q.asIdeal : ℚ) ^ r) * (∑ c : RayClassGroup 𝔪, MonoidAlgebra.single (rayClassArtinMap 𝔪 hadm c) (rayZetaValMod 𝔪 c r hr)).coeff (σ_q⁻¹ * σ) := MonoidAlgebra.coeff_single_mul_eq_mul_coeff (σ_q⁻¹ * σ) fun _ _ ↦ ⟨fun h ↦ by rw [← h, inv_mul_cancel_left], fun h ↦ by rw [h, mul_inv_cancel_left]⟩
    have hΘS : ∀ g, (∑ c : RayClassGroup 𝔪, MonoidAlgebra.single (rayClassArtinMap 𝔪 hadm c) (rayZetaValMod 𝔪 c r hr)).coeff g = ∑ c : RayClassGroup 𝔪, if rayClassArtinMap 𝔪 hadm c = g then rayZetaValMod 𝔪 c r hr else 0 := fun g ↦ by simp [MonoidAlgebra.coeff_sum, Finsupp.single_apply]
    rw [hcs, hΘS σ, hΘS (σ_q⁻¹ * σ), show (∑ c : RayClassGroup 𝔪, if rayClassArtinMap 𝔪 hadm c = σ_q⁻¹ * σ then rayZetaValMod 𝔪 c r hr else 0) = ∑ c : RayClassGroup 𝔪, if rayClassArtinMap 𝔪 hadm c = σ then rayZetaValMod 𝔪 (τ' c) r hr else 0 from (Fintype.sum_equiv τ' _ _ fun c ↦ by rw [show (rayClassArtinMap 𝔪 hadm (τ' c) = σ_q⁻¹ * σ) ↔ (rayClassArtinMap 𝔪 hadm c = σ) by rw [← hart_τ' c]; exact ⟨fun h ↦ by rw [h, mul_inv_cancel_left], fun h ↦ by rw [← h, inv_mul_cancel_left]⟩]).symm, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> ring
  have hΘk_c : ∀ σ, Θ_qk.coeff σ = ∑ c : RayClassGroup 𝔪, if rayClassArtinMap 𝔪 hadm c = σ then uk c else 0 := fun σ ↦ by rw [hcoeff_eq k hk Θ_qk hΘ_qk σ]; exact Finset.sum_congr rfl fun c _ ↦ by have he := e_rep.apply_symm_apply (τ (e_rep c)); simp [uk, hzk_mod, τ', he]
  have hΘ1_c : ∀ σ, Θ_q1.coeff σ = ∑ c : RayClassGroup 𝔪, if rayClassArtinMap 𝔪 hadm c = σ then u₁ c else 0 := fun σ ↦ by rw [hcoeff_eq 1 le_rfl Θ_q1 hΘ_q1 σ]; exact Finset.sum_congr rfl fun c _ ↦ by have he := e_rep.apply_symm_apply (τ (e_rep c)); simp [u₁, hz₁_mod, τ', he]
  refine ⟨fun σ ↦ by rw [hΘk_c σ, Rat.cast_sum]; exact norm_sum_le_padic Finset.univ _ zero_le_one fun c _ ↦ by split_ifs; exacts [(hu_props c).2.1, by simp], fun σ ↦ by rw [hΘ1_c σ, Rat.cast_sum]; exact norm_sum_le_padic Finset.univ _ zero_le_one fun c _ ↦ by split_ifs; exacts [(hu_props c).1, by simp], fun hdiv σ ↦ ?_⟩
  rw [hΘk_c σ, hΘ1_c σ, ← Finset.sum_sub_distrib, Rat.cast_sum]; refine norm_sum_le_padic Finset.univ _ (by positivity) fun c _ ↦ ?_; split_ifs
  · have hcop : ∀ (hne : M ≠ 0), ¬ ℓ ∣ Ideal.absNorm (rep c).1 := fun hne ↦ PositivityTheory.PfDRL.not_dvd_absNorm hℓ (top_le_iff.mp ((Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp (rep c).2)).2.ge.trans (sup_le_sup_left (h𝔪_le.trans (by rw [powMod, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]; exact dvd_pow (dvd_refl _) hne)) _)))
    have hnorm_p : ‖((Ideal.absNorm (rep c).1 : ℚ_[ℓ]) ^ (k - 1) - 1) * (u₁ c : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(M : ℤ)) := by rw [norm_mul, show ((Ideal.absNorm (rep c).1 : ℚ_[ℓ]) ^ (k - 1) - 1) = (((Ideal.absNorm (rep c).1 : ℚ) ^ (k - 1) - 1 : ℚ) : ℚ_[ℓ]) by push_cast; rfl]; exact (mul_le_of_le_one_right (norm_nonneg _) (hu_props c).1).trans (pow_sub_one_padic_norm_le ℓ (if hM0 : M = 0 then Or.inl hM0 else Or.inr ⟨hcop hM0, hdiv.resolve_left hM0⟩))
    rw [show ((uk c - u₁ c : ℚ) : ℚ_[ℓ]) = ((uk c : ℚ_[ℓ]) - (Ideal.absNorm (rep c).1 : ℚ_[ℓ]) ^ (k - 1) * (u₁ c : ℚ_[ℓ])) + ((Ideal.absNorm (rep c).1 : ℚ_[ℓ]) ^ (k - 1) - 1) * (u₁ c : ℚ_[ℓ]) by push_cast; ring]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hu_props c).2.2 hnorm_p)
  · simp

omit [IsTotallyReal F] in
private lemma stickelberger_eq_prod_erase_mul (S T : Finset (HeightOneSpectrum (𝓞 F))) (hS_ram : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) (hST : Disjoint S T) {q : HeightOneSpectrum (𝓞 F)} (hqT : q ∈ T) {k : ℕ} {Θ_k Θ_qk : MonoidAlgebra ℚ (H ≃ₐ[F] H)} (hΘ_k : IsStickelbergerSharpAtOneSubT F H S T k Θ_k) (hΘ_qk : IsStickelbergerSharpAtOneSubT F H S {q} k Θ_qk) :
    Θ_k = (∏ v ∈ T.erase q, (1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F v)) ((Ideal.absNorm v.asIdeal : ℚ) ^ k))) * Θ_qk := by
  classical
  refine isStickelbergerSharpAtOneSubT_unique F H S T k hΘ_k fun χ ↦ ?_; have h1 : χ.charEval (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Rat.castHom ℂ) Θ_qk) = smoothedLValueAtOneSubT F H S {q} k χ := by rw [charEval_mapRingHom_ratCast, hΘ_qk χ]
  rw [← charEval_mapRingHom_ratCast, map_mul, map_mul, h1, map_prod, map_prod, show ∏ v ∈ T.erase q, χ.charEval ((MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Rat.castHom ℂ)) (1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F v)) ((Ideal.absNorm v.asIdeal : ℚ) ^ k))) = ∏ v ∈ T.erase q, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) ^ k * localEulerCoeff (galCharToHecke F H χ) v) from Finset.prod_congr rfl fun v hv ↦ by rw [map_sub, map_one, map_sub, map_one, MonoidAlgebra.mapRingHom_single, localEulerCoeff_galCharToHecke F H χ (hS_ram v (Finset.disjoint_right.mp hST (Finset.mem_of_mem_erase hv)))]; simp [MonoidHom.charEval]]
  simp only [smoothedLValueAtOneSubT, Finset.prod_singleton, mul_comm (∏ v ∈ T.erase q, _)]; rw [← Finset.prod_erase_mul T _ hqT]; ring

private lemma stickelberger_padic_cong_empty (ℓ : ℕ) [Fact ℓ.Prime] (S : Finset (HeightOneSpectrum (𝓞 F))) (hS_ℓ : primesDividing F ℓ ⊆ S) (hS_ram : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) (hnotℓ : ∀ v ∉ S, ¬ ℓ ∣ Ideal.absNorm v.asIdeal) (m : ℕ) :
    ∃ N : ℕ, ∀ k : ℕ, 1 ≤ k → (ℓ - 1) * ℓ ^ N ∣ (k - 1) → ∀ Θ_k Θ_0, IsStickelbergerSharpAtOneSubT F H S ∅ k Θ_k → IsStickelbergerSharpAtOneSubT F H S ∅ 1 Θ_0 → ∀ σ, ‖((Θ_k.coeff σ - Θ_0.coeff σ : ℚ) : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(m : ℤ)) := by
  classical
  have hℓ : ℓ.Prime := Fact.out; obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (1 + ℓ * ∏ v ∈ S, Ideal.absNorm v.asIdeal)
  obtain ⟨P, hPm, hPle⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 F)}) fun htop ↦ by have hN := congrArg Ideal.absNorm htop; rw [Ideal.absNorm_span_natCast, Ideal.absNorm_top, NumberField.RingOfIntegers.rank] at hN; exact (one_lt_pow₀ hp.one_lt (Module.finrank_pos (R := ℚ) (M := F)).ne').ne' hN
  let q₀ : HeightOneSpectrum (𝓞 F) := ⟨P, hPm.isPrime, fun hbot ↦ hp.ne_zero (Nat.cast_injective (R := 𝓞 F) (by have h0 := hPle (Ideal.mem_span_singleton_self (p : 𝓞 F)); rw [hbot, Submodule.mem_bot, ← Nat.cast_zero] at h0; exact h0))⟩
  have hq₀S : q₀ ∉ S := fun hqS ↦ by have hdiv : p ∣ Ideal.absNorm q₀.asIdeal := (by obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd (Ideal.absNorm_eq_one_iff.not.mpr hPm.ne_top); have hdv := Ideal.absNorm_dvd_absNorm_of_le hPle; rw [Ideal.absNorm_span_natCast] at hdv; rwa [← (Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow (hld.trans hdv))]); linarith [hp_ge, Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr q₀.ne_bot)) hdiv, Finset.single_le_prod (fun v _ ↦ Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)) hqS, Nat.le_mul_of_pos_left (∏ v ∈ S, Ideal.absNorm v.asIdeal) hℓ.pos]
  let a := Ideal.absNorm q₀.asIdeal; have ha0 : a ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr q₀.ne_bot; have ha1 : a ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr hPm.ne_top; have ha_gt1 : 1 < a := by omega
  let g := Fintype.card (H ≃ₐ[F] H); obtain ⟨C₀, u₀, hu₀_ndvd, hC₀_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.sub_ne_zero_of_lt (one_lt_pow₀ ha_gt1 (Fintype.card_pos (α := H ≃ₐ[F] H)).ne')) ℓ hℓ.ne_one
  have hC₀_ndvd : ¬ ℓ ^ (C₀ + 1) ∣ (a ^ g - 1) := fun hdvd ↦ by rw [hC₀_eq, pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hℓ.pos C₀)] at hdvd; exact hu₀_ndvd hdvd
  refine ⟨m + 2 * C₀, fun k hk hdvd Θ_k Θ_0 hΘ_k hΘ_0 σ ↦ ?_⟩; let σ₀ := ideleClassArtinMap F H (primeIdeleClass F q₀)
  let δ₁ : MonoidAlgebra ℚ (H ≃ₐ[F] H) := 1 - MonoidAlgebra.single σ₀ (a : ℚ); let δk : MonoidAlgebra ℚ (H ≃ₐ[F] H) := 1 - MonoidAlgebra.single σ₀ ((a : ℚ) ^ k)
  have hδ_mul : ∀ (r : ℕ) (Θ : MonoidAlgebra ℚ (H ≃ₐ[F] H)), IsStickelbergerSharpAtOneSubT F H S ∅ r Θ → IsStickelbergerSharpAtOneSubT F H S {q₀} r ((1 - MonoidAlgebra.single σ₀ ((a : ℚ) ^ r)) * Θ) := fun r Θ hΘ χ ↦ by have hΘ' : χ.charEval (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Rat.castHom ℂ) Θ) = smoothedLValueAtOneSubT F H S ∅ r χ := (by rw [charEval_mapRingHom_ratCast, hΘ χ]); rw [← charEval_mapRingHom_ratCast, map_mul, map_mul, hΘ', map_sub, map_one, MonoidAlgebra.mapRingHom_single]; simp [MonoidHom.charEval, smoothedLValueAtOneSubT, localEulerCoeff_galCharToHecke F H χ (hS_ram q₀ hq₀S)]; ring
  have hsing := smoothed_singleton_cong_and_integral F H ℓ S hS_ℓ hS_ram q₀ hq₀S (m + C₀) k hk (δk * Θ_k) (δ₁ * Θ_0) (hδ_mul k Θ_k hΘ_k) (by simpa only [pow_one] using hδ_mul 1 Θ_0 hΘ_0)
  have hdiv_mC : m + C₀ = 0 ∨ (ℓ - 1) * ℓ ^ (m + C₀ - 1) ∣ (k - 1) := if h0 : m + C₀ = 0 then Or.inl h0 else Or.inr (dvd_trans (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow ℓ (by omega))) hdvd)
  let inv_el : ℕ → MonoidAlgebra ℚ (H ≃ₐ[F] H) := fun r ↦ (1 - (a : ℚ) ^ (r * g))⁻¹ • ∑ i ∈ Finset.range g, (MonoidAlgebra.single σ₀ ((a : ℚ) ^ r)) ^ i
  have hinv_mul : ∀ r : ℕ, 1 ≤ r → inv_el r * (1 - MonoidAlgebra.single σ₀ ((a : ℚ) ^ r)) = 1 := fun r hr ↦ by dsimp only [inv_el]; rw [smul_mul_assoc, show (1 : MonoidAlgebra ℚ (H ≃ₐ[F] H)) - MonoidAlgebra.single σ₀ ((a : ℚ) ^ r) = -(MonoidAlgebra.single σ₀ ((a : ℚ) ^ r) - 1) from (neg_sub _ _).symm, mul_neg, geom_sum_mul, neg_sub, show 1 - (MonoidAlgebra.single σ₀ ((a : ℚ) ^ r)) ^ g = (1 - (a : ℚ) ^ (r * g)) • (1 : MonoidAlgebra ℚ (H ≃ₐ[F] H)) from (by rw [MonoidAlgebra.single_pow, pow_card_eq_one, ← pow_mul]; ext τ; by_cases hτ : (1 : H ≃ₐ[F] H) = τ <;> simp [MonoidAlgebra.one_def, hτ]), smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (ne_of_lt (by exact_mod_cast one_lt_pow₀ ha_gt1 (Nat.mul_pos hr (Fintype.card_pos (α := H ≃ₐ[F] H))).ne'))), one_smul]
  have hinv_le : ∀ r : ℕ, 1 ≤ r → ¬ ℓ ^ (C₀ + 1) ∣ (a ^ (r * g) - 1) → ∀ τ, ‖((inv_el r).coeff τ : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (C₀ : ℤ) := fun r hr hndvd τ ↦ by
    set d := a ^ (r * g) - 1; obtain ⟨v, u, hu_ndvd, hd_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.sub_ne_zero_of_lt (one_lt_pow₀ ha_gt1 (Nat.mul_pos hr (Fintype.card_pos (α := H ≃ₐ[F] H))).ne')) ℓ hℓ.ne_one; change d = ℓ ^ v * u at hd_eq; have hv_le : v ≤ C₀ := by_contra fun hgt ↦ hndvd (dvd_trans (pow_dvd_pow ℓ (by omega)) (hd_eq ▸ dvd_mul_right _ u))
    have hc_norm : ‖(((1 - (a : ℚ) ^ (r * g))⁻¹ : ℚ) : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (C₀ : ℤ) := (by rw [show (1 - (a : ℚ) ^ (r * g)) = -(d : ℚ) by dsimp [d]; rw [Nat.cast_sub (one_le_pow₀ ha_gt1.le), Nat.cast_pow]; ring, Rat.cast_inv, Rat.cast_neg, inv_neg, norm_neg, norm_inv, hd_eq, Nat.cast_mul, Nat.cast_pow, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_natCast, norm_mul, norm_pow, Padic.norm_p, unit_nat_padic_norm_one hu_ndvd, mul_one, inv_pow, inv_inv, ← zpow_natCast]; exact zpow_le_zpow_right₀ (by exact_mod_cast hℓ.one_lt.le) (Int.ofNat_le.mpr hv_le))
    have hsum_le : ∀ τ', ‖(((∑ i ∈ Finset.range g, (MonoidAlgebra.single σ₀ ((a : ℚ) ^ r)) ^ i) : MonoidAlgebra ℚ (H ≃ₐ[F] H)).coeff τ' : ℚ_[ℓ])‖ ≤ 1 := fun τ' ↦ by rw [show (∑ i ∈ Finset.range g, (MonoidAlgebra.single σ₀ ((a : ℚ) ^ r)) ^ i).coeff τ' = ∑ i ∈ Finset.range g, ((MonoidAlgebra.single σ₀ ((a : ℚ) ^ r)) ^ i).coeff τ' by simp [MonoidAlgebra.coeff_sum], Rat.cast_sum]; exact norm_sum_le_padic _ _ zero_le_one fun i _ ↦ by rw [MonoidAlgebra.single_pow, ← pow_mul]; by_cases hσ : σ₀ ^ i = τ' <;> [subst hσ; simp [hσ]]; simpa using Padic.norm_int_le_one (p := ℓ) ((a : ℤ) ^ (r * i))
    rw [show (inv_el r).coeff τ = (1 - (a : ℚ) ^ (r * g))⁻¹ * _ from by rw [MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul], Rat.cast_mul, norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hsum_le τ)).trans hc_norm
  have hndvd_k : ¬ ℓ ^ (C₀ + 1) ∣ (a ^ (k * g) - 1) := fun hdvd_k ↦ hC₀_ndvd <| by
    have htot : a ^ ((ℓ - 1) * ℓ ^ C₀) ≡ 1 [MOD ℓ ^ (C₀ + 1)] := by rw [show (ℓ - 1) * ℓ ^ C₀ = Nat.totient (ℓ ^ (C₀ + 1)) by rw [Nat.totient_prime_pow hℓ (Nat.succ_pos C₀), Nat.succ_sub_one, mul_comm]]; exact Nat.ModEq.pow_totient (Nat.Coprime.pow_right _ (hℓ.coprime_iff_not_dvd.mpr (hnotℓ q₀ hq₀S)).symm)
    obtain ⟨qk, hqk⟩ := dvd_trans (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow ℓ (show C₀ ≤ m + 2 * C₀ by omega))) hdvd
    have hak : a ^ k ≡ a [MOD ℓ ^ (C₀ + 1)] := by simpa [← pow_succ', Nat.sub_add_cancel hk] using Nat.ModEq.mul_left a (by simpa [hqk, pow_mul] using htot.pow qk : a ^ (k - 1) ≡ 1 [MOD ℓ ^ (C₀ + 1)])
    have hkg_mod : a ^ (k * g) ≡ 1 [MOD ℓ ^ (C₀ + 1)] := (Nat.modEq_iff_dvd.mpr (by obtain ⟨t, ht⟩ := hdvd_k; refine ⟨(t : ℤ), ?_⟩; rw [← Int.ofNat_sub (one_le_pow₀ ha_gt1.le), ht]; push_cast; ring)).symm
    exact Int.natCast_dvd_natCast.mp (by rw [Int.ofNat_sub (one_le_pow₀ ha_gt1.le)]; exact Nat.modEq_iff_dvd.mp (hkg_mod.symm.trans (by rw [pow_mul]; exact hak.pow g)))
  have hΘk_le : ∀ τ, ‖(Θ_k.coeff τ : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (C₀ : ℤ) := by rw [show Θ_k = inv_el k * (δk * Θ_k) by rw [← mul_assoc, hinv_mul k hk, one_mul]]; have h := norm_mul_monoidAlgebra_le (by positivity) zero_le_one (hinv_le k hk hndvd_k) hsing.1; simpa only [mul_one] using h
  have hδd_le : ∀ τ, ‖((δk - δ₁).coeff τ : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-((m + 2 * C₀ : ℕ) : ℤ)) := fun τ ↦ by rw [show δk - δ₁ = - MonoidAlgebra.single σ₀ ((a : ℚ) * ((a : ℚ) ^ (k - 1) - 1)) by dsimp [δk, δ₁]; rw [sub_sub_sub_cancel_left, ← neg_sub, ← MonoidAlgebra.single_sub, mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hk]]; exact dite (σ₀ = τ) (fun hτ ↦ by subst hτ; rw [show (-MonoidAlgebra.single σ₀ ((a : ℚ) * ((a : ℚ) ^ (k - 1) - 1))).coeff σ₀ = -((a : ℚ) * ((a : ℚ) ^ (k - 1) - 1)) by simp, Rat.cast_neg, norm_neg, Rat.cast_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa using Padic.norm_int_le_one (p := ℓ) (a : ℤ))).trans (pow_sub_one_padic_norm_le ℓ (a := a) (Or.inr ⟨hnotℓ q₀ hq₀S, dvd_trans (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow ℓ (Nat.sub_le _ 1))) hdvd⟩))) (fun hτ ↦ by simp [hτ]; positivity)
  have hdiff_eq : Θ_k - Θ_0 = inv_el 1 * ((δk * Θ_k - δ₁ * Θ_0) - (δk - δ₁) * Θ_k) := by have h1 : inv_el 1 * δ₁ = 1 := (by simpa only [pow_one] using hinv_mul 1 le_rfl); rw [show inv_el 1 * ((δk * Θ_k - δ₁ * Θ_0) - (δk - δ₁) * Θ_k) = (inv_el 1 * δ₁) * (Θ_k - Θ_0) by ring, h1, one_mul]
  rw [show Θ_k.coeff σ - Θ_0.coeff σ = (Θ_k - Θ_0).coeff σ by simp, hdiff_eq]
  have hC_prod : (ℓ : ℝ) ^ (-((m + 2 * C₀ : ℕ) : ℤ)) * (ℓ : ℝ) ^ (C₀ : ℤ) = (ℓ : ℝ) ^ (-((m + C₀ : ℕ) : ℤ)) := by rw [← zpow_add₀ (Nat.cast_ne_zero.mpr hℓ.ne_zero)]; congr 1; omega
  have h3 : ∀ τ, ‖(((δk * Θ_k - δ₁ * Θ_0) - (δk - δ₁) * Θ_k).coeff τ : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-((m + C₀ : ℕ) : ℤ)) := fun τ ↦ by rw [MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, Rat.cast_sub, sub_eq_add_neg]; refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hsing.2.2 hdiv_mC τ) ?_); rw [norm_neg]; exact (norm_mul_monoidAlgebra_le (by positivity) (by positivity) hδd_le hΘk_le τ).trans hC_prod.le
  refine (norm_mul_monoidAlgebra_le (by positivity) (by positivity) (hinv_le 1 le_rfl (by simpa using hC₀_ndvd)) h3 σ).trans (le_of_eq ?_); rw [← zpow_add₀ (Nat.cast_ne_zero.mpr hℓ.ne_zero)]; congr 1; omega

/-- **Deligne–Ribet `ℓ`-adic Stickelberger congruence:** for an odd prime `ℓ`, `S` containing `primesDividing F ℓ` and all ramified primes, `Disjoint S T`, and precision `m`, there exists `N` such that `(ℓ - 1) * ℓ ^ N ∣ (k - 1)` implies `Θ_{S,T}^#(1 - k) ≡ Θ_{S,T}^#(0) (mod ℓ^m)`. -/
theorem stickelberger_padic_cong (ℓ : ℕ) [Fact ℓ.Prime] (hℓ_odd : ℓ ≠ 2) (S T : Finset (HeightOneSpectrum (𝓞 F))) (hS_ℓ : primesDividing F ℓ ⊆ S)
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) (hST : Disjoint S T) (m : ℕ) :
    ∃ N : ℕ, ∀ (k : ℕ), 1 ≤ k → (ℓ - 1) * ℓ ^ N ∣ (k - 1) → ∀ (Θ_k Θ_0 : MonoidAlgebra ℚ (H ≃ₐ[F] H)),
      IsStickelbergerSharpAtOneSubT F H S T k Θ_k → IsStickelbergerSharpAtOneSubT F H S T 1 Θ_0 → ∀ σ : H ≃ₐ[F] H, ‖((Θ_k.coeff σ - Θ_0.coeff σ : ℚ) : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(m : ℤ)) := by
  classical
  have _ := hℓ_odd; have hℓ : ℓ.Prime := Fact.out; have hnotℓ : ∀ v, v ∉ S → ¬ ℓ ∣ Ideal.absNorm v.asIdeal := fun v hv ↦ PositivityTheory.PfDRL.not_dvd_absNorm hℓ (by_contra fun hne ↦ hv (hS_ℓ (mem_primesDividing.mpr ((v.isMaximal.eq_of_le hne le_sup_left) ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))
  by_cases hT : T.Nonempty
  · obtain ⟨q, hqT⟩ := hT; have hqS : q ∉ S := Finset.disjoint_right.mp hST hqT; refine ⟨m, fun k hk hdvd Θ_k Θ_0 hΘ_k hΘ_0 σ ↦ ?_⟩
    obtain ⟨Θ_qk, hΘ_qk⟩ := exists_stickelbergerSharpAtOneSubT F H S {q} hS_ram (Finset.disjoint_singleton_right.mpr hqS) hk; obtain ⟨Θ_q1, hΘ_q1⟩ := exists_stickelbergerSharpAtOneSubT F H S {q} hS_ram (Finset.disjoint_singleton_right.mpr hqS) le_rfl
    have hsing := smoothed_singleton_cong_and_integral F H ℓ S hS_ℓ hS_ram q hqS m k hk Θ_qk Θ_q1 hΘ_qk hΘ_q1; have hdiv_m : m = 0 ∨ (ℓ - 1) * ℓ ^ (m - 1) ∣ (k - 1) := if hm0 : m = 0 then Or.inl hm0 else Or.inr (dvd_trans (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow ℓ (Nat.sub_le m 1))) hdvd)
    rw [stickelberger_eq_prod_erase_mul F H S T hS_ram hST hqT hΘ_k hΘ_qk, stickelberger_eq_prod_erase_mul F H S T hS_ram hST hqT hΘ_0 hΘ_q1]
    have hdiff : ∀ v ∈ T.erase q, ‖(((Ideal.absNorm v.asIdeal : ℚ) ^ k - (Ideal.absNorm v.asIdeal : ℚ) ^ 1 : ℚ) : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(m : ℤ)) := fun v hv ↦ by rw [pow_one, show ((Ideal.absNorm v.asIdeal : ℚ) ^ k - (Ideal.absNorm v.asIdeal : ℚ)) = (Ideal.absNorm v.asIdeal : ℚ) * ((Ideal.absNorm v.asIdeal : ℚ) ^ (k - 1) - 1) by rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hk], Rat.cast_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa using Padic.norm_int_le_one (p := ℓ) (Ideal.absNorm v.asIdeal : ℤ))).trans (pow_sub_one_padic_norm_le ℓ (if hm0 : m = 0 then Or.inl hm0 else Or.inr ⟨hnotℓ v (Finset.disjoint_right.mp hST (Finset.mem_of_mem_erase hv)), hdiv_m.resolve_left hm0⟩))
    have heul := monoidAlgebra_euler_prod_cong (ℓ := ℓ) (T.erase q) (fun v ↦ ideleClassArtinMap F H (primeIdeleClass F v)) (fun v ↦ (Ideal.absNorm v.asIdeal : ℚ) ^ k) (fun v ↦ (Ideal.absNorm v.asIdeal : ℚ) ^ 1) (by positivity) (fun v _ ↦ by simpa using Padic.norm_int_le_one (p := ℓ) ((Ideal.absNorm v.asIdeal : ℤ) ^ k)) (fun v _ ↦ by simpa using Padic.norm_int_le_one (p := ℓ) (Ideal.absNorm v.asIdeal : ℤ)) hdiff
    exact padic_prod_sub_bound (by positivity) heul.1 heul.2.2 (hsing.2.2 hdiv_m) hsing.2.1 σ
  · rw [Finset.not_nonempty_iff_eq_empty] at hT; subst hT; exact stickelberger_padic_cong_empty F H ℓ S hS_ℓ hS_ram hnotℓ m

/-- **Deligne–Ribet `ℓ`-adic integrality for `(S, T)`-smoothed Stickelberger elements:** when `T` satisfies Condition (1) (`NoRootsOfUnityCongOne F H T`) and is disjoint from `S`, `Θ_{S,T}^#(1 - k)` is `ℓ`-adically integral for every `k ≥ 1`. -/
theorem stickelberger_smoothed_padic_integral (ℓ : ℕ) [Fact ℓ.Prime] (hℓ_odd : ℓ ≠ 2) (S T : Finset (HeightOneSpectrum (𝓞 F))) (hS_ℓ : primesDividing F ℓ ⊆ S)
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) (hST : Disjoint S T) (hT_cond1 : NoRootsOfUnityCongOne F H T)
    {k : ℕ} (hk : 1 ≤ k) {Θ_k : MonoidAlgebra ℚ (H ≃ₐ[F] H)} (hΘ_k : IsStickelbergerSharpAtOneSubT F H S T k Θ_k) : ∀ σ : H ≃ₐ[F] H, ‖((Θ_k.coeff σ : ℚ) : ℚ_[ℓ])‖ ≤ 1 := by
  classical
  have _ := hℓ_odd; have hT_ne : T.Nonempty := (by by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; have h2 : ((-1 : H)) = 1 := congrArg (fun u : (𝓞 H)ˣ ↦ ((u : 𝓞 H) : H)) (hT_cond1 (-1) (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp⟩) fun v hv ↦ False.elim (Finset.notMem_empty v (h ▸ hv))); norm_num at h2)
  obtain ⟨q, hqT⟩ := hT_ne; have hqS : q ∉ S := Finset.disjoint_right.mp hST hqT; obtain ⟨Θ_qk, hΘ_qk⟩ := exists_stickelbergerSharpAtOneSubT F H S {q} hS_ram (Finset.disjoint_singleton_right.mpr hqS) hk; obtain ⟨Θ_q1, hΘ_q1⟩ := exists_stickelbergerSharpAtOneSubT F H S {q} hS_ram (Finset.disjoint_singleton_right.mpr hqS) le_rfl
  have hqk_int := (smoothed_singleton_cong_and_integral F H ℓ S hS_ℓ hS_ram q hqS 0 k hk Θ_qk Θ_q1 hΘ_qk hΘ_q1).1; rw [stickelberger_eq_prod_erase_mul F H S T hS_ram hST hqT hΘ_k hΘ_qk]
  have heul := (monoidAlgebra_euler_prod_cong (ℓ := ℓ) (T.erase q) (fun v ↦ ideleClassArtinMap F H (primeIdeleClass F v)) (fun v ↦ (Ideal.absNorm v.asIdeal : ℚ) ^ k) (fun v ↦ (Ideal.absNorm v.asIdeal : ℚ) ^ k) zero_le_one (fun v _ ↦ by simpa using Padic.norm_int_le_one (p := ℓ) ((Ideal.absNorm v.asIdeal : ℤ) ^ k)) (fun v _ ↦ by simpa using Padic.norm_int_le_one (p := ℓ) ((Ideal.absNorm v.asIdeal : ℤ) ^ k)) (fun v _ ↦ by simp)).1
  intro σ; have h := norm_mul_monoidAlgebra_le zero_le_one zero_le_one heul hqk_int σ; rwa [one_mul] at h

private lemma rat_lift_of_padic_le_one (ℓ : ℕ) [Fact ℓ.Prime] {O : Type*} [CommRing O] [IsDomain O] [CharZero O] [Algebra ℤ_[ℓ] O] (q : ℚ) (hq : ‖(q : ℚ_[ℓ])‖ ≤ 1) : ∃ c : O, algebraMap O (FractionRing O) c = (q : FractionRing O) := by
  have hℓ : ℓ.Prime := Fact.out; have hndvd : ¬ ℓ ∣ q.den := fun ⟨d, hd⟩ ↦ by
    have hden_le : ‖(q.den : ℚ_[ℓ])‖ ≤ (ℓ : ℝ)⁻¹ := by rw [hd, Nat.cast_mul, norm_mul, Padic.norm_p]; exact mul_le_of_le_one_right (by positivity) (by simpa using Padic.norm_int_le_one (p := ℓ) d)
    have hnum_le : ‖(q.num : ℚ_[ℓ])‖ ≤ (ℓ : ℝ)⁻¹ := by have heq : (q.num : ℚ_[ℓ]) = (q : ℚ_[ℓ]) * (q.den : ℚ_[ℓ]) := (by exact_mod_cast (Rat.mul_den_eq_num (q := q)).symm); rw [heq, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hq).trans hden_le
    have habs : ‖(q.num.natAbs : ℚ_[ℓ])‖ = ‖(q.num : ℚ_[ℓ])‖ := by rcases Int.natAbs_eq q.num with h | h <;> (nth_rw 2 [h]; simp)
    exact absurd ((habs ▸ unit_nat_padic_norm_one fun hdv ↦ hℓ.not_dvd_one (q.reduced ▸ Nat.dvd_gcd hdv ⟨d, hd⟩)).symm.trans_le hnum_le) (not_le_of_gt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hℓ.one_lt)))
  have hu_den : IsUnit (q.den : O) := by simpa using (PadicInt.isUnit_natCast_iff.mpr hndvd).map (algebraMap ℤ_[ℓ] O)
  refine ⟨(q.num : O) * (↑hu_den.unit⁻¹ : O), mul_right_cancel₀ (b := (q.den : FractionRing O)) (Nat.cast_ne_zero.mpr q.den_nz) ?_⟩
  rw [← map_natCast (algebraMap O (FractionRing O)), ← map_mul, mul_assoc, mul_comm (↑hu_den.unit⁻¹ : O), hu_den.mul_val_inv, mul_one, map_intCast]; have h := congrArg (Rat.cast : ℚ → FractionRing O) (Rat.mul_den_eq_num (q := q)).symm; rwa [Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast, ← map_natCast (algebraMap O (FractionRing O))] at h

private lemma charEval_single_eq {G R' : Type*} [CommGroup G] [CommRing R'] (χ : G →* R'ˣ) (g : G) (a : R') : χ.charEval (MonoidAlgebra.single g a) = a * (χ g : R') := by simp [MonoidHom.charEval]
private lemma charEval_one_sub_single {G R' : Type*} [CommGroup G] [CommRing R'] (χ : G →* R'ˣ) (g : G) (a : R') : χ.charEval (1 - MonoidAlgebra.single g a) = 1 - a * (χ g : R') := by simp [MonoidHom.charEval]

/-- **Dasgupta–Kakde Lemma 8.16 (`bs-refs/dk.txt` L3209–3243):** in Case 1 (`S₀` containing all ramified primes and disjoint from `primesDividing F ℓ`), over `R = Ψ.charGroupRing`, for `N` sufficiently large and `k ≥ 2` with `(ℓ - 1) * ℓ ^ N ∣ (k - 1)`, `x = Θ_{S₀}^#(1 - k) / Θ_{S₀}^#(0)` lies in `R`, is a non-zerodivisor, and satisfies `x ≡ ∏_{v ∣ ℓ} (1 - σ_v) (mod 𝔪_R)`. -/
theorem exists_case1_stickelberger_ratio (ℓ : ℕ) [Fact ℓ.Prime] (hℓ_odd : ℓ ≠ 2) (S₀ : Finset (HeightOneSpectrum (𝓞 F)))
    (hS₀_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S₀ → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) (hS₀_ℓ : Disjoint S₀ (primesDividing F ℓ))
    (O : Type*) [CommRing O] [IsDomain O] [CharZero O] [IsLocalRing O] [Algebra ℤ_[ℓ] O] (hℓ_mem : (ℓ : O) ∈ IsLocalRing.maximalIdeal O) [IsLocalization.Away (ℓ : O) (FractionRing O)]
    (Ψ : Set ((H ≃ₐ[F] H) →* Oˣ)) [Finite Ψ] [Nonempty Ψ] [IsLocalRing Ψ.charGroupRing] {Θ_0 : MonoidAlgebra ℚ (H ≃ₐ[F] H)}
    (hΘ_0 : IsStickelbergerSharpAtOneSubT F H S₀ ∅ 1 Θ_0) (hΘ0_ne : ∀ ψ : Ψ, charEvalRat ψ.1 Θ_0 ≠ 0) :
    ∃ N : ℕ, ∀ (k : ℕ), 2 ≤ k → (ℓ - 1) * ℓ ^ N ∣ (k - 1) → ∀ (Θ_k : MonoidAlgebra ℚ (H ≃ₐ[F] H)), IsStickelbergerSharpAtOneSubT F H S₀ ∅ k Θ_k → (∀ ψ : Ψ, charEvalRat ψ.1 Θ_k ≠ 0) →
      ∃ x : Ψ.charGroupRing, x ∈ nonZeroDivisors Ψ.charGroupRing ∧ (∀ ψ : Ψ, algebraMap O (FractionRing O) ((x : Ψ → O) ψ) * charEvalRat ψ.1 Θ_0 = charEvalRat ψ.1 Θ_k) ∧
        x - Set.charGroupRing.proj Ψ (∏ v ∈ primesDividing F ℓ, (1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F v)) (1 : O))) ∈ IsLocalRing.maximalIdeal Ψ.charGroupRing := by
  classical
  have hℓ : ℓ.Prime := Fact.out; let := Fintype.ofFinite Ψ; let ι := algebraMap O (FractionRing O); let G := (H ≃ₐ[F] H); obtain ⟨r, u, hu_ndvd, hG_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := G)).ne' ℓ hℓ.ne_one
  have hu_O : IsUnit (u : O) := by simpa using (PadicInt.isUnit_natCast_iff.mpr hu_ndvd).map (algebraMap ℤ_[ℓ] O)
  have hpow_mem : ∀ f : Ψ → O, (ℓ : O) ^ r • f ∈ Ψ.charGroupRing := fun f ↦ by have h1 : (u : O) * (ℓ : O) ^ r = (Nat.card G : O) := (by exact_mod_cast (mul_comm u (ℓ ^ r) ▸ hG_eq).symm); rw [show (ℓ : O) ^ r • f = (↑hu_O.unit⁻¹ : O) • ((Nat.card G : O) • f) by rw [smul_smul, ← h1, ← mul_assoc, IsUnit.val_inv_mul, one_mul]]; exact Subalgebra.smul_mem _ (Set.charGroupRing.card_smul_mem Ψ f) _
  let sec : Ψ → O × ℕ := fun ψ ↦ ⟨(IsLocalization.Away.sec (ℓ : O) (charEvalRat ψ.1 Θ_0)⁻¹).1, (IsLocalization.Away.sec (ℓ : O) (charEvalRat ψ.1 Θ_0)⁻¹).2⟩
  let s : ℕ := Finset.univ.sup fun ψ : Ψ ↦ (sec ψ).2; let z₀ : Ψ.charGroupRing := ⟨(ℓ : O) ^ r • (fun ψ ↦ (ℓ : O) ^ (s - (sec ψ).2) * (sec ψ).1), hpow_mem _⟩; let m₀ : ℕ := s + r
  have hz₀_eval : ∀ ψ : Ψ, ι ((z₀ : Ψ → O) ψ) * charEvalRat ψ.1 Θ_0 = (ℓ : FractionRing O) ^ m₀ := fun ψ ↦ by have hsec := IsLocalization.Away.sec_spec (ℓ : O) (charEvalRat ψ.1 Θ_0)⁻¹; have hle := Finset.le_sup (Finset.mem_univ ψ) (f := fun ψ : Ψ ↦ (sec ψ).2); have hι : ι ((z₀ : Ψ → O) ψ) = (charEvalRat ψ.1 Θ_0)⁻¹ * (ℓ : FractionRing O) ^ m₀ := (by change ι ((ℓ : O) ^ r * ((ℓ : O) ^ (s - (sec ψ).2) * (sec ψ).1)) = _; rw [map_mul, map_mul, ← hsec]; simp only [map_pow, map_natCast]; rw [show m₀ = r + (s - (sec ψ).2 + (sec ψ).2) by omega, pow_add, pow_add]; ring); rw [hι, mul_assoc, mul_comm ((ℓ : FractionRing O) ^ m₀), ← mul_assoc, inv_mul_cancel₀ (hΘ0_ne ψ), one_mul]
  let S := S₀ ∪ primesDividing F ℓ; have hS_ram : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal := fun v hv ↦ hS₀_ram v fun hv₀ ↦ hv (Finset.mem_union_left _ hv₀)
  obtain ⟨N, hcong⟩ := stickelberger_padic_cong F H ℓ hℓ_odd S ∅ Finset.subset_union_right hS_ram (Finset.disjoint_empty_right S) (m₀ + 1); refine ⟨N, fun k hk2 hdvd Θ_k hΘ_k hΘk_ne ↦ ?_⟩; have hk1 : 1 ≤ k := by omega
  obtain ⟨Θ'_0, hΘ'_0⟩ := exists_stickelbergerSharpAtOneSubT F H S ∅ hS_ram (Finset.disjoint_empty_right S) le_rfl; obtain ⟨Θ'_k, hΘ'_k⟩ := exists_stickelbergerSharpAtOneSubT F H S ∅ hS_ram (Finset.disjoint_empty_right S) hk1
  have hS_sdiff : S \ S₀ = primesDividing F ℓ := Finset.union_sdiff_cancel_left hS₀_ℓ; have hdep0 := stickelberger_euler_depletion_oneSub F H Finset.subset_union_left (Finset.disjoint_empty_right S) hS₀_ram le_rfl hΘ_0 hΘ'_0; have hdepk := stickelberger_euler_depletion_oneSub F H Finset.subset_union_left (Finset.disjoint_empty_right S) hS₀_ram hk1 hΘ_k hΘ'_k
  have hdiv_norm : ∀ σ : G, ‖(((Θ'_k.coeff σ - Θ'_0.coeff σ) / (ℓ : ℚ) ^ (m₀ + 1) : ℚ) : ℚ_[ℓ])‖ ≤ 1 := fun σ ↦ by rw [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]; exact (mul_le_mul_of_nonneg_right (hcong k hk1 hdvd Θ'_k Θ'_0 hΘ'_k hΘ'_0 σ) (by positivity)).trans (le_of_eq (by rw [← zpow_natCast (ℓ : ℝ) (m₀ + 1), ← zpow_add₀ (Nat.cast_ne_zero.mpr hℓ.ne_zero)]; simp))
  let c : G → O := fun σ ↦ (rat_lift_of_padic_le_one ℓ _ (hdiv_norm σ)).choose; have hc_spec : ∀ σ : G, ι ((ℓ : O) ^ (m₀ + 1) * c σ) = ((Θ'_k.coeff σ - Θ'_0.coeff σ : ℚ) : FractionRing O) := fun σ ↦ by rw [map_mul, (rat_lift_of_padic_le_one ℓ _ (hdiv_norm σ)).choose_spec, map_pow, map_natCast, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]; exact mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne_zero))
  let y_R : Ψ.charGroupRing := Set.charGroupRing.proj Ψ (∑ σ : G, MonoidAlgebra.single σ (c σ)); let w : Ψ.charGroupRing := (ℓ : Ψ.charGroupRing) * z₀ * y_R; have hw_mem : w ∈ IsLocalRing.maximalIdeal Ψ.charGroupRing := Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ ((Set.charGroupRing.mem_maximalIdeal_iff_forall).mpr fun ψ ↦ by simpa using hℓ_mem))
  let E_O : ℕ → MonoidAlgebra O G := fun k' ↦ ∏ v ∈ primesDividing F ℓ, (1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F v)) ((Ideal.absNorm v.asIdeal : O) ^ k'))
  let e_k := Set.charGroupRing.proj Ψ (E_O (k - 1)); let e_1 := Set.charGroupRing.proj Ψ (∏ v ∈ primesDividing F ℓ, (1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F v)) (1 : O)))
  have he_O_eval : ∀ (k' : ℕ) (ψ : Ψ), ι ((Set.charGroupRing.proj Ψ (E_O k') : Ψ → O) ψ) = charEvalRat ψ.1 (∏ v ∈ primesDividing F ℓ, (1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F v)) ((Ideal.absNorm v.asIdeal : ℚ) ^ k'))) := fun k' ψ ↦ by rw [Set.charGroupRing.coe_proj_apply]; dsimp only [charEvalRat, E_O]; rw [map_prod, map_prod, map_prod, map_prod]; exact Finset.prod_congr rfl fun v _ ↦ by simp only [map_sub, map_one, MonoidAlgebra.mapRingHom_single]; rw [charEval_single_eq, charEval_single_eq]; simp [ι]
  have hw_id : ∀ ψ : Ψ, ι ((w : Ψ → O) ψ) * charEvalRat ψ.1 Θ_0 = charEvalRat ψ.1 Θ_k * ι ((e_k : Ψ → O) ψ) - charEvalRat ψ.1 Θ_0 * ι ((e_1 : Ψ → O) ψ) := fun ψ ↦ by
    have hy : ι ((ℓ : O) ^ (m₀ + 1) * (y_R : Ψ → O) ψ) = charEvalRat ψ.1 (Θ'_k - Θ'_0) := (by dsimp only [y_R]; rw [map_mul, map_pow, map_natCast, Set.charGroupRing.coe_proj_apply, map_sum, map_sum, Finset.mul_sum, show (∑ σ : G, (ℓ : FractionRing O) ^ (m₀ + 1) * ι (ψ.1.charEval (MonoidAlgebra.single σ (c σ)))) = ∑ σ : G, ((Θ'_k.coeff σ - Θ'_0.coeff σ : ℚ) : FractionRing O) * ι (ψ.1 σ : O) from Finset.sum_congr rfl fun σ _ ↦ by rw [charEval_single_eq, map_mul, ← mul_assoc, ← map_natCast ι, ← map_pow, ← map_mul, hc_spec σ]]; dsimp only [charEvalRat]; rw [charEval_mapRingHom_ratCast]; exact Finset.sum_congr rfl fun σ _ ↦ by dsimp only [ι]; simp [MonoidAlgebra.coeff_sub, Rat.cast_sub])
    have hlhs : ι ((w : Ψ → O) ψ) * charEvalRat ψ.1 Θ_0 = ι ((ℓ : O) ^ (m₀ + 1) * (y_R : Ψ → O) ψ) := (by change ι ((ℓ : O) * (z₀ : Ψ → O) ψ * (y_R : Ψ → O) ψ) * charEvalRat ψ.1 Θ_0 = _; rw [map_mul, map_mul, map_natCast, show (ℓ : FractionRing O) * ι ((z₀ : Ψ → O) ψ) * ι ((y_R : Ψ → O) ψ) * charEvalRat ψ.1 Θ_0 = (ℓ : FractionRing O) * ι ((y_R : Ψ → O) ψ) * (ι ((z₀ : Ψ → O) ψ) * charEvalRat ψ.1 Θ_0) by ring, hz₀_eval ψ, map_mul, map_pow, map_natCast]; ring)
    have hev0 : charEvalRat ψ.1 Θ'_0 = charEvalRat ψ.1 Θ_0 * ι ((e_1 : Ψ → O) ψ) := by rw [hdep0, hS_sdiff, show e_1 = Set.charGroupRing.proj Ψ (E_O 0) by simp [e_1, E_O], he_O_eval 0 ψ]; dsimp only [charEvalRat]; rw [map_mul, map_mul]
    have hevk : charEvalRat ψ.1 Θ'_k = charEvalRat ψ.1 Θ_k * ι ((e_k : Ψ → O) ψ) := by rw [hdepk, hS_sdiff, he_O_eval (k - 1) ψ]; dsimp only [charEvalRat]; rw [map_mul, map_mul]
    rw [hlhs, hy]; dsimp only [charEvalRat] at hevk hev0 ⊢; rw [map_sub, map_sub, hevk, hev0]
  have hmem_O : ∀ v ∈ primesDividing F ℓ, ∀ ψ : Ψ, (Ideal.absNorm v.asIdeal : O) ^ (k - 1) * (ψ.1 (ideleClassArtinMap F H (primeIdeleClass F v)) : O) ∈ IsLocalRing.maximalIdeal O := fun v hv ψ ↦ by have hv_dvd : ℓ ∣ Ideal.absNorm v.asIdeal := (by obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd (Ideal.absNorm_eq_one_iff.not.mpr v.isMaximal.ne_top); have hdv := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_singleton_le_iff_mem _ |>.mpr (mem_primesDividing.mp hv)); rw [Ideal.absNorm_span_natCast] at hdv; rwa [← (Nat.prime_dvd_prime_iff_eq hl hℓ).mp (hl.dvd_of_dvd_pow (hld.trans hdv))]); obtain ⟨d, hd⟩ := dvd_pow hv_dvd (by omega : k - 1 ≠ 0); rw [show (Ideal.absNorm v.asIdeal : O) ^ (k - 1) = (ℓ : O) * (d : O) by exact_mod_cast hd, mul_assoc]; exact Ideal.mul_mem_right _ _ hℓ_mem
  have hu_ek : IsUnit e_k := by rw [Set.charGroupRing.isUnit_iff]; intro ψ; rw [Set.charGroupRing.coe_proj_apply]; dsimp only [E_O]; rw [map_prod]; refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun v hv ↦ ?_; rw [charEval_one_sub_single]; by_contra hnu; exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using Ideal.add_mem _ ((IsLocalRing.mem_maximalIdeal _).mpr hnu) (hmem_O v hv ψ)))
  have hek_sub_mem : e_k - 1 ∈ IsLocalRing.maximalIdeal Ψ.charGroupRing := by
    rw [Set.charGroupRing.mem_maximalIdeal_iff_forall]; intro ψ; change ((e_k : Ψ → O) ψ) - 1 ∈ IsLocalRing.maximalIdeal O; rw [Set.charGroupRing.coe_proj_apply]; dsimp only [E_O]; rw [map_prod]
    have hprod_sub : ∀ (t : Finset (HeightOneSpectrum (𝓞 F))), (∀ v ∈ t, v ∈ primesDividing F ℓ) → (∏ v ∈ t, (1 - (Ideal.absNorm v.asIdeal : O) ^ (k - 1) * (ψ.1 (ideleClassArtinMap F H (primeIdeleClass F v)) : O))) - 1 ∈ IsLocalRing.maximalIdeal O := fun t ht ↦ by induction t using Finset.induction_on with | empty => simp | insert v s hvs ih => rw [Finset.prod_insert hvs]; set z := (Ideal.absNorm v.asIdeal : O) ^ (k - 1) * (ψ.1 (ideleClassArtinMap F H (primeIdeleClass F v)) : O); set P := ∏ u ∈ s, (1 - (Ideal.absNorm u.asIdeal : O) ^ (k - 1) * (ψ.1 (ideleClassArtinMap F H (primeIdeleClass F u)) : O)); rw [show (1 - z) * P - 1 = (P - 1) - z * P by ring]; exact Ideal.sub_mem _ (ih fun u hu ↦ ht u (Finset.mem_insert_of_mem hu)) (Ideal.mul_mem_right _ _ (hmem_O v (ht v (Finset.mem_insert_self v s)) ψ))
    simpa [charEval_one_sub_single] using hprod_sub _ fun v hv ↦ hv
  let x : Ψ.charGroupRing := (↑hu_ek.unit⁻¹ : Ψ.charGroupRing) * (w + e_1)
  have hx_eval : ∀ ψ : Ψ, ι ((x : Ψ → O) ψ) * charEvalRat ψ.1 Θ_0 = charEvalRat ψ.1 Θ_k := fun ψ ↦ by
    have hek_inv : ι (((↑hu_ek.unit⁻¹ : Ψ.charGroupRing) : Ψ → O) ψ) * ι ((e_k : Ψ → O) ψ) = 1 := by rw [← map_mul]; change ι ((((↑hu_ek.unit⁻¹ : Ψ.charGroupRing) * e_k : Ψ.charGroupRing) : Ψ → O) ψ) = 1; rw [hu_ek.val_inv_mul]; simp
    have hw_add : ι (((w + e_1 : Ψ.charGroupRing) : Ψ → O) ψ) * charEvalRat ψ.1 Θ_0 = ι ((e_k : Ψ → O) ψ) * charEvalRat ψ.1 Θ_k := by change ι ((w : Ψ → O) ψ + (e_1 : Ψ → O) ψ) * charEvalRat ψ.1 Θ_0 = _; rw [map_add, add_mul, hw_id ψ]; ring
    change ι (((↑hu_ek.unit⁻¹ : Ψ.charGroupRing) : Ψ → O) ψ * ((w + e_1 : Ψ.charGroupRing) : Ψ → O) ψ) * charEvalRat ψ.1 Θ_0 = _; rw [map_mul, mul_assoc, hw_add, ← mul_assoc, hek_inv, one_mul]
  refine ⟨x, ?_, hx_eval, ?_⟩
  · rw [Set.charGroupRing.mem_nonZeroDivisors_iff (Ψ := Ψ) (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')]; intro ψ h0; have hmul := congrArg (fun a ↦ ι a * charEvalRat ψ.1 Θ_0) h0; simp only [map_zero, zero_mul] at hmul; exact hΘk_ne ψ ((hx_eval ψ).symm.trans hmul)
  · change x - e_1 ∈ IsLocalRing.maximalIdeal Ψ.charGroupRing; rw [show x - e_1 = (↑hu_ek.unit⁻¹ : Ψ.charGroupRing) * (w - (e_k - 1) * e_1) by dsimp only [x]; rw [show (↑hu_ek.unit⁻¹ : Ψ.charGroupRing) * (w - (e_k - 1) * e_1) = (↑hu_ek.unit⁻¹ : Ψ.charGroupRing) * (w + e_1) - ((↑hu_ek.unit⁻¹ : Ψ.charGroupRing) * e_k) * e_1 by ring, hu_ek.val_inv_mul, one_mul]]; exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ hw_mem (Ideal.mul_mem_right _ _ hek_sub_mem))

end PadicCongruence
end Lib.DeligneRibet.PadicLFunction
