module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
public import Lib.DeligneRibet.PadicLFunction.StickelbergerCongruence
public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.SylowAndCPk
public import Lib.HilbertModularForms.Silliman.OddCase1WHelper
public import Lib.HilbertModularForms.Silliman.W1PUnramHelper
import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
import Lib.HilbertModularForms.Silliman.CuspHelper
import Lib.HilbertModularForms.Silliman.DVRRoots
import Lib.HilbertModularForms.Silliman.OddCase1RatioHelper
import Lib.HilbertModularForms.Silliman.OddCase2W1Helper
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.Padics.PadicIntegers
import Lib.BrumerStark.ClassNumber.PadicDVR

/-!
# Case-1 (`Sram = ∅`) Ratio, Hasse-Product, and Constant-Term Helpers

Private-`ω` ratio extraction (`exists_case1_inv_ratio_in_oddR`), `φ`-uniform Hasse multiplication
(`qExp_mul_hasseLift_complex_spec`), and analytic constant-term formulas for `W₁` and `W_k` in
Case 1 (`S.Sram = ∅`).
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.IntegralConstTerm

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark Lib.BrumerStark.ClassNumber Lib.DeligneRibet.PadicLFunction
  Lib.HilbertModularForms Lib.HilbertModularForms.Silliman
open scoped Matrix MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors NumberField IsMulCommutative

section Case1Helpers

/-- Clear denominators of a `MonoidAlgebra ℚ G` element using a positive natural `d`. -/
theorem case1_denomClear {G : Type*} [Monoid G] [Finite G] (z : MonoidAlgebra ℚ G) :
    ∃ (d : ℕ) (z_int : MonoidAlgebra ℤ G), 0 < d ∧
      MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ) z_int = (d : ℚ) • z := by
  classical
  let _ := Fintype.ofFinite G
  let d : ℕ := ∏ σ : G, (z.coeff σ).den
  have hd_pos : 0 < d := Finset.prod_pos fun σ _ ↦ (z.coeff σ).pos
  let q (σ : G) : ℕ := d / (z.coeff σ).den
  have hq (σ : G) : (q σ : ℤ) * (z.coeff σ).num = (d : ℚ) * z.coeff σ := by
    have hdvd : (z.coeff σ).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ σ)
    have hden_ne : ((z.coeff σ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (z.coeff σ).den_nz
    have hm : (q σ * (z.coeff σ).den : ℕ) = d := Nat.div_mul_cancel hdvd
    calc ((q σ : ℤ) * (z.coeff σ).num : ℚ)
        = (q σ : ℚ) * (z.coeff σ).num := by push_cast; rfl
      _ = ((q σ : ℚ) * ((z.coeff σ).den : ℚ)) * ((z.coeff σ).num / ((z.coeff σ).den : ℚ)) := by
          field_simp [hden_ne]
      _ = (d : ℚ) * z.coeff σ := by
          rw [← Nat.cast_mul, hm, Rat.num_div_den]
  let z_int : MonoidAlgebra ℤ G := ∑ σ : G, MonoidAlgebra.single σ ((q σ : ℤ) * (z.coeff σ).num)
  have hsum_q : MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ) z_int = (d : ℚ) • z := by
    dsimp only [z_int]
    rw [map_sum]
    ext τ
    change (∑ i : G, (MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ))
      (MonoidAlgebra.single i (↑(q i) * (z.coeff i).num))).coeff τ = ((d : ℚ) • z).coeff τ
    simp only [MonoidAlgebra.mapRingHom_single, eq_intCast, MonoidAlgebra.coeff_sum,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    simp [Finsupp.single_apply]
    exact hq τ
  exact ⟨d, z_int, hd_pos, hsum_q⟩

/-- Extract `x ∈ S.R⁰` directly inside `S.R` (keeping `ω` and `O'` completely private) satisfying
`φ x * rayCharLValue ψφ⁻¹ 0 = rayCharLValue ψφ⁻¹ (1 - (k : ℂ))` for every `φ : S.R →+* ℂ`. -/
theorem exists_case1_inv_ratio_in_oddR
    {ℓ : ℕ} [Fact ℓ.Prime] {F H : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    (S : OddHMFSetup ℓ F H) [Nontrivial S.R] (hSram : S.Sram = ∅)
    {Θ_0 : MonoidAlgebra ℚ (H ≃ₐ[F] H)} (hΘ_0 : IsStickelbergerSharpAtOneSubT F H ∅ ∅ 1 Θ_0) :
    ∃ N_ratio : ℕ, ∀ (k : ℕ), 2 ≤ k → Odd k → (ℓ - 1) * ℓ ^ N_ratio ∣ k - 1 →
      ∀ (Θ_k : MonoidAlgebra ℚ (H ≃ₐ[F] H)), IsStickelbergerSharpAtOneSubT F H ∅ ∅ k Θ_k →
        ∃ x ∈ S.R⁰, ∀ φ : S.R →+* ℂ,
          let ψφ : NarrowRayClassGroup S.𝔠 →* ℂˣ := (Units.map φ.toMonoidHom).comp S.ψ
          φ x * rayCharLValue ψφ⁻¹ 0 = rayCharLValue ψφ⁻¹ (1 - (k : ℂ)) := by
  classical
  have _ : Module.Finite ℤ_[ℓ] S.O := S.finiteO
  obtain ⟨O', _, _, _, _, _, _, _, _, ω, hω⟩ :=
    exists_finite_dvr_adjoin_roots (p := ℓ) S.O (Nat.card_pos (α := H ≃ₐ[F] H))
  have _ : CharZero O' := charZero_of_padicInt_dvr (ℓ := ℓ) O'
  let S' := S.extendO O'
  have _ : Nontrivial S'.R := (oddRBaseChange_injective S O').nontrivial
  obtain ⟨eℂ⟩ := nonempty_algClosure_fractionRing_ringEquiv_complex (p := ℓ) O'
  let ιK : FractionRing O' →+* ℂ := eℂ.toRingHom.comp (algebraMap (FractionRing O') _)
  have hΘ0_ne : ∀ χ : oddChars S', charEvalRat χ.1⁻¹ Θ_0 ≠ 0 := fun χ h0 ↦ by
    let χC : (H ≃ₐ[F] H) →* ℂˣ :=
      (Units.map (ιK.comp (algebraMap O' (FractionRing O'))).toMonoidHom).comp χ.1⁻¹
    have hodd : χC (cmConjAut F H) = -1 := Units.ext <| by
      have h1 : χ.1 (cmConjAut F H) = -1 := oddChars_odd S' χ.2
      simp [χC, h1]
    have hval : ιK (charEvalRat χ.1⁻¹ Θ_0) = smoothedLValueAtOneSubT F H ∅ ∅ 1 χC := by
      rw [← hΘ_0 χC]
      have hsum : Θ_0 = ∑ σ : H ≃ₐ[F] H, MonoidAlgebra.single σ (Θ_0.coeff σ) := by
        ext σ; simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
      conv_lhs => dsimp only [charEvalRat]; rw [hsum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp [MonoidAlgebra.mapRingHom_single, MonoidHom.charEval, χC]
    rw [h0, map_zero] at hval
    exact heckeLContinued_one_sub_ne_zero_of_odd hodd odd_one
      (by simpa [smoothedLValueAtOneSubT, Iwasawa.sDepletedHeckeL] using hval.symm)
  obtain ⟨N_ratio, hN_ratio⟩ := exists_case1_inv_ratio_extended S' hSram hω hΘ_0
  refine ⟨N_ratio, fun k hk2 hk_odd hdvd Θ_k hΘ_k ↦ ?_⟩
  obtain ⟨x', hx'_nzd, hx'_eval⟩ := hN_ratio k hk2 hk_odd hdvd Θ_k hΘ_k
  obtain ⟨x, hx_nzd, hx_lift⟩ := exists_case1_inv_ratio_descend S O' hω hΘ0_ne hx'_nzd hx'_eval
  let G := H ≃ₐ[F] H
  obtain ⟨d₀, z₀, hd₀_pos, hz₀⟩ := case1_denomClear Θ_0
  obtain ⟨d_k, z_k, hdk_pos, hzk⟩ := case1_denomClear Θ_k
  let invZ : MonoidAlgebra ℤ G →+* MonoidAlgebra ℤ G :=
    (MonoidAlgebra.domCongr ℤ ℤ (MulEquiv.inv G)).toRingHom
  let a₀ : S.R := algebraMap (MonoidAlgebra ℤ G) S.R (invZ z₀)
  let a_k : S.R := algebraMap (MonoidAlgebra ℤ G) S.R (invZ z_k)
  have heval_chi : ∀ (z : MonoidAlgebra ℤ G) (χ : oddChars S'),
      oddJointEvalK S' (oddRBaseChange S O' (algebraMap (MonoidAlgebra ℤ G) S.R (invZ z))) χ =
        charEvalRat χ.1⁻¹ (MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ) z) := fun z χ ↦ by
    rw [oddRBaseChange_algebraMap]
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp [invZ, charEvalRat]
    | add u v hu hv =>
      have ha1 : invZ (u + v) = invZ u + invZ v := invZ.map_add u v
      have ha2 : (algebraMap (MonoidAlgebra ℤ G) S'.R) (invZ u + invZ v) =
          (algebraMap (MonoidAlgebra ℤ G) S'.R) (invZ u) +
            (algebraMap (MonoidAlgebra ℤ G) S'.R) (invZ v) :=
        (algebraMap (MonoidAlgebra ℤ G) S'.R).map_add _ _
      have ha3 : (MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ)) (u + v) =
          (MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ)) u +
            (MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ)) v :=
        (MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ)).map_add u v
      have hL : oddJointEvalK S' (algebraMap (MonoidAlgebra ℤ G) S'.R (invZ (u + v))) χ =
          oddJointEvalK S' (algebraMap (MonoidAlgebra ℤ G) S'.R (invZ u)) χ +
            oddJointEvalK S' (algebraMap (MonoidAlgebra ℤ G) S'.R (invZ v)) χ := by
        rw [ha1, ha2]; exact congrFun ((oddJointEvalK S').map_add _ _) χ
      have hR : charEvalRat χ.1⁻¹ (MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ) (u + v)) =
          charEvalRat χ.1⁻¹ (MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ) u) +
            charEvalRat χ.1⁻¹ (MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ) v) := by
        rw [ha3]; dsimp only [charEvalRat]; rw [map_add, map_add]
      rw [hL, hR, hu, hv]
    | single g m =>
      have h1 : invZ (MonoidAlgebra.single g m) = MonoidAlgebra.single g⁻¹ m := by
        simp [invZ, MonoidAlgebra.domCongr_single]
      rw [h1, oddJointEvalK_algebraMap, MonoidAlgebra.mapRingHom_single,
        MonoidAlgebra.mapRingHom_single]
      simp [MonoidHom.charEval, charEvalRat]
  have heq_S' : oddRBaseChange S O' ((d_k : S.R) * (x * a₀)) =
      oddRBaseChange S O' ((d₀ : S.R) * a_k) := by
    apply oddJointEvalK_injective S' hω; funext χ
    have hlhs : oddJointEvalK S' (oddRBaseChange S O' ((d_k : S.R) * (x * a₀))) χ =
        ((d_k : ℕ) : FractionRing O') *
          (oddJointEvalK S' x' χ * oddJointEvalK S' (oddRBaseChange S O' a₀) χ) := by
      simp only [map_mul, map_natCast, Pi.mul_apply, hx_lift]; rfl
    have hrhs : oddJointEvalK S' (oddRBaseChange S O' ((d₀ : S.R) * a_k)) χ =
        ((d₀ : ℕ) : FractionRing O') * oddJointEvalK S' (oddRBaseChange S O' a_k) χ := by
      simp only [map_mul, map_natCast, Pi.mul_apply]; rfl
    have hchar_smul (q : ℚ) (Θ : MonoidAlgebra ℚ G) :
        charEvalRat χ.1⁻¹ (q • Θ) = algebraMap ℚ (FractionRing O') q * charEvalRat χ.1⁻¹ Θ := by
      simp [charEvalRat, Algebra.smul_def, map_mul]
    rw [hlhs, hrhs, heval_chi z₀ χ, heval_chi z_k χ, hz₀, hzk, hchar_smul, hchar_smul]
    have hxχ := congrArg (fun q : FractionRing O' ↦ ((d₀ : ℕ) : FractionRing O') *
      ((d_k : ℕ) : FractionRing O') * q) (hx'_eval χ)
    simp only [map_natCast]
    calc ((d_k : ℕ) : FractionRing O') *
          (oddJointEvalK S' x' χ * (((d₀ : ℕ) : FractionRing O') * charEvalRat χ.1⁻¹ Θ_0))
        = ((d₀ : ℕ) : FractionRing O') * ((d_k : ℕ) : FractionRing O') *
            (oddJointEvalK S' x' χ * charEvalRat χ.1⁻¹ Θ_0) := by ring
      _ = ((d₀ : ℕ) : FractionRing O') * ((d_k : ℕ) : FractionRing O') *
            charEvalRat χ.1⁻¹ Θ_k := hxχ
      _ = ((d₀ : ℕ) : FractionRing O') *
            (((d_k : ℕ) : FractionRing O') * charEvalRat χ.1⁻¹ Θ_k) := by ring
  have heq_S : (d_k : S.R) * (x * a₀) = (d₀ : S.R) * a_k :=
    oddRBaseChange_injective S O' heq_S'
  refine ⟨x, hx_nzd, fun φ ↦ ?_⟩
  intro ψφ
  let χC : G →* ℂˣ :=
    (Units.map (φ.comp (algebraMap (MonoidAlgebra ℤ G) S.R)).toMonoidHom).comp
      (MonoidAlgebra.of ℤ G).toHomUnits
  have hψφ_eq : ψφ = χC.comp (rayClassArtinMap (narrowRayModulus S.𝔠) S.hadm) := by
    ext a; rfl
  have hφ_eval : ∀ (d : ℕ) (z : MonoidAlgebra ℤ G) (Θ : MonoidAlgebra ℚ G) (j : ℕ),
      MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ) z = (d : ℚ) • Θ →
      IsStickelbergerSharpAtOneSubT F H ∅ ∅ j Θ →
      φ (algebraMap (MonoidAlgebra ℤ G) S.R (invZ z)) =
        (d : ℂ) * rayCharLValue ψφ⁻¹ (1 - (j : ℂ)) := fun d z Θ j hz hj ↦ by
    have hsum : z = ∑ σ : G, MonoidAlgebra.single σ (z.coeff σ) := by
      ext σ; simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
    have hL : smoothedLValueAtOneSubT F H ∅ ∅ j χC⁻¹ = rayCharLValue ψφ⁻¹ (1 - (j : ℂ)) := by
      have hψinv : ψφ⁻¹ = χC⁻¹.comp (rayClassArtinMap (narrowRayModulus S.𝔠) S.hadm) := by
        rw [hψφ_eq]; ext a; simp
      rw [hψinv, rayCharLValue_comp_artin S.hadm χC⁻¹]
      simp [smoothedLValueAtOneSubT, Iwasawa.sDepletedHeckeL]
    rw [← hL, ← hj χC⁻¹]
    have hcoeff (σ : G) : (z.coeff σ : ℂ) = (d : ℂ) * (Θ.coeff σ : ℂ) := by
      have hq := congrArg (fun w : MonoidAlgebra ℚ G ↦ Rat.castHom ℂ (w.coeff σ)) hz
      rw [MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_smul, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, map_mul, map_natCast, eq_intCast, map_intCast] at hq
      exact hq
    have hsum_inv : invZ z = ∑ σ : G, invZ (MonoidAlgebra.single σ (z.coeff σ)) := by
      conv_lhs => rw [hsum]
      exact map_sum invZ _ _
    have hsum_alg : algebraMap (MonoidAlgebra ℤ G) S.R (invZ z) =
        ∑ σ : G, algebraMap (MonoidAlgebra ℤ G) S.R (invZ (MonoidAlgebra.single σ (z.coeff σ))) := by
      rw [hsum_inv]; exact map_sum (algebraMap (MonoidAlgebra ℤ G) S.R) _ _
    have hsum_map : φ (algebraMap (MonoidAlgebra ℤ G) S.R (invZ z)) =
        ∑ σ : G, φ (algebraMap (MonoidAlgebra ℤ G) S.R (invZ (MonoidAlgebra.single σ (z.coeff σ)))) := by
      rw [hsum_alg]; exact map_sum φ _ _
    rw [hsum_map]
    have hterm : ∀ σ : G, φ (algebraMap (MonoidAlgebra ℤ G) S.R (invZ (MonoidAlgebra.single σ (z.coeff σ)))) =
        (d : ℂ) * ((Θ.coeff σ : ℂ) * (χC⁻¹ σ : ℂ)) := fun σ ↦ by
      have h1 : invZ (MonoidAlgebra.single σ (z.coeff σ)) =
          MonoidAlgebra.single σ⁻¹ (z.coeff σ) := by simp [invZ, MonoidAlgebra.domCongr_single]
      have hsing : MonoidAlgebra.single σ⁻¹ (z.coeff σ) =
          ((z.coeff σ : ℤ) : MonoidAlgebra ℤ G) * MonoidAlgebra.of ℤ G σ⁻¹ := by
        ext τ; simp [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, MonoidAlgebra.intCast_def,
          MonoidAlgebra.single_mul_single]
      rw [h1, hsing, map_mul (algebraMap (MonoidAlgebra ℤ G) S.R),
        map_mul φ, map_intCast (algebraMap (MonoidAlgebra ℤ G) S.R), map_intCast φ]
      have hc : φ (algebraMap (MonoidAlgebra ℤ G) S.R (MonoidAlgebra.of ℤ G σ⁻¹)) = (χC⁻¹ σ : ℂ) := rfl
      rw [hc, hcoeff σ]; ring
    rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, ← Finset.mul_sum]
  have ha0 : φ a₀ = (d₀ : ℂ) * rayCharLValue ψφ⁻¹ 0 := by
    simpa only [Nat.cast_one, sub_self] using hφ_eval d₀ z₀ Θ_0 1 hz₀ hΘ_0
  have hak : φ a_k = (d_k : ℂ) * rayCharLValue ψφ⁻¹ (1 - (k : ℂ)) :=
    hφ_eval d_k z_k Θ_k k hzk hΘ_k
  have hφ_eq := congrArg φ heq_S
  rw [map_mul, map_mul, map_mul, map_natCast, map_natCast, ha0, hak] at hφ_eq
  have hd0_ne : (d₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd₀_pos.ne'
  have hdk_ne : (d_k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdk_pos.ne'
  apply mul_left_cancel₀ (mul_ne_zero hd0_ne hdk_ne)
  linear_combination hφ_eq

/-- `φ`-uniform Hasse product coefficient approximation in `R`. -/
theorem qExp_mul_hasseLift_complex_spec
    {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) {R : Type} [CommRing R] [Algebra ℤ_[p] R]
    {m d : ℕ} (wR : (Ideal (𝓞 F))⁰ → R) (w0R : NarrowClassGroup F → R)
    {V : QExpansion F ℤ_[p]} (hVc : ∀ 𝔪, (p : ℤ_[p]) ^ (m + d) ∣ V.coeff 𝔪)
    (hV0 : ∀ c, (p : ℤ_[p]) ^ (m + d) ∣ V.const c - 1) :
    ∃ qR : (Ideal (𝓞 F))⁰ → R,
      (∀ 𝔪, qR 𝔪 - wR 𝔪 ∈ Ideal.span {(p : R) ^ m}) ∧
      ∀ (φ : R →+* ℂ) (W : QExpansion F ℂ),
        (∀ 𝔪, φ (wR 𝔪) = W.coeff 𝔪) →
        (∀ c, φ (w0R c) = (p : ℂ) ^ d * W.const c) →
        ∀ 𝔪, φ (qR 𝔪) = (QExpansion.mul P W (QExpansion.map (φ.comp (algebraMap ℤ_[p] R)) V)).coeff 𝔪 := by
  choose vc hvc using hVc
  choose v0 hv0 using hV0
  let qR : (Ideal (𝓞 F))⁰ → R := fun 𝔪 ↦ let c := posGeneratorClass 𝔪; let b := posGenerator P 𝔪
    w0R c * algebraMap ℤ_[p] R ((p : ℤ_[p]) ^ m * vc 𝔪) +
      wR 𝔪 * (1 + algebraMap ℤ_[p] R ((p : ℤ_[p]) ^ (m + d) * v0 c)) +
      ∑ b₁ ∈ posSplits P 𝔪, wR (idealOfPosElem P c b₁) *
        algebraMap ℤ_[p] R ((p : ℤ_[p]) ^ (m + d) * vc (idealOfPosElem P c (b - b₁)))
  refine ⟨qR, fun 𝔪 ↦ ?_, fun φ W hwR hw0R 𝔪 ↦ ?_⟩
  · rw [Ideal.mem_span_singleton]
    have h1 (x : ℤ_[p]) : (p : R) ^ m ∣ algebraMap ℤ_[p] R ((p : ℤ_[p]) ^ m * x) := by
      rw [map_mul, map_pow, map_natCast]; exact dvd_mul_right _ _
    have h2 (x : ℤ_[p]) : (p : R) ^ m ∣ algebraMap ℤ_[p] R ((p : ℤ_[p]) ^ (m + d) * x) := by
      rw [map_mul, map_pow, map_natCast, pow_add, mul_assoc]; exact dvd_mul_right _ _
    rw [show qR 𝔪 - wR 𝔪 = w0R (posGeneratorClass 𝔪) * algebraMap ℤ_[p] R ((p : ℤ_[p]) ^ m * vc 𝔪) +
        wR 𝔪 * algebraMap ℤ_[p] R ((p : ℤ_[p]) ^ (m + d) * v0 (posGeneratorClass 𝔪)) +
        ∑ b₁ ∈ posSplits P 𝔪, wR (idealOfPosElem P (posGeneratorClass 𝔪) b₁) *
          algebraMap ℤ_[p] R ((p : ℤ_[p]) ^ (m + d) *
            vc (idealOfPosElem P (posGeneratorClass 𝔪) (posGenerator P 𝔪 - b₁))) by dsimp only [qR]; ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (h1 _) _) (dvd_mul_of_dvd_right (h2 _) _))
      (Finset.dvd_sum fun _ _ ↦ dvd_mul_of_dvd_right (h2 _) _)
  · let ι : ℤ_[p] →+* ℂ := φ.comp (algebraMap ℤ_[p] R)
    have hV1 (𝔪' : (Ideal (𝓞 F))⁰) :
        (QExpansion.map ι V).coeff 𝔪' = (p : ℂ) ^ (m + d) * ι (vc 𝔪') := by
      change ι (V.coeff 𝔪') = _; rw [hvc 𝔪', map_mul, map_pow, map_natCast]
    have hV2 (c : NarrowClassGroup F) :
        (QExpansion.map ι V).const c = 1 + (p : ℂ) ^ (m + d) * ι (v0 c) := by
      change ι (V.const c) = _
      rw [show V.const c = 1 + (p : ℤ_[p]) ^ (m + d) * v0 c by linear_combination hv0 c,
        map_add, map_one, map_mul, map_pow, map_natCast]
    change φ (qR 𝔪) = W.const (posGeneratorClass 𝔪) * (QExpansion.map ι V).coeff 𝔪 +
      W.coeff 𝔪 * (QExpansion.map ι V).const (posGeneratorClass 𝔪) +
      ∑ b₁ ∈ posSplits P 𝔪, W.coeff (idealOfPosElem P (posGeneratorClass 𝔪) b₁) *
        (QExpansion.map ι V).coeff
          (idealOfPosElem P (posGeneratorClass 𝔪) (posGenerator P 𝔪 - b₁))
    simp only [qR, map_add, map_mul, map_one, map_sum, hwR, hw0R, hV1, hV2, map_pow, map_natCast]
    change _ + _ + ∑ b₁ ∈ posSplits P 𝔪, _ = _
    rw [mul_assoc ((p : ℂ) ^ d), mul_left_comm ((p : ℂ) ^ d), ← mul_assoc ((p : ℂ) ^ d),
      ← pow_add, add_comm d m]
    rfl

end Case1Helpers

end Lib.HilbertModularForms.Silliman.IntegralConstTerm
