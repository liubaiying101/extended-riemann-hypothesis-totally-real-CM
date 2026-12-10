module

public import Lib.HilbertModularForms.Hecke.OrdinaryCuspidality
public import Lib.HilbertModularForms.Interface.GeometricHMFEngine
public import Lib.HilbertModularForms.Silliman.HasseLiftBS2
public import Lib.HilbertModularForms.Silliman.OddAlgHelper
public import Lib.HilbertModularForms.Silliman.OddCase1WHelper
import Lib.BrumerStark.GroupRingForms.OddRingProps
import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.HilbertModularForms.FiniteDim.IntegralLatticeFG
import Lib.HilbertModularForms.Silliman.CPkWitnessHelper
import Lib.HilbertModularForms.Silliman.DyadicDegenerate
import Lib.HilbertModularForms.Silliman.OddCase1RatioHelper
import Lib.HilbertModularForms.Silliman.Sil24Lifting
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
import TauCeti.NumberTheory.Padics.PadicIntegers
import Lib.BrumerStark.ClassNumber.PadicDVR

/-!
# Auxiliary Congruence and Descent Lemmas for Odd-`ℓ` Case 1 (`DK Thm 8.17`)

1. `euler_prod_cong_padicInt`: `p`-adic congruence for the `T`-Euler product at weights `1` and `1 + k'`.
2. `qexp_const_zero_of_constAlg_zero`: vanishing of `constAlg` over `E = oddChars S → FractionRing S.O`
   forces vanishing of all `q`-expansion constant terms.
3. `case1_descend_to_cuspForm`: descends `F_E` with `constAlg F_E = 0` and integral coefficients `f_R`
   to `cuspFormsOverChar S.P k 𝔫 S.R ψₙ'` via `ordinaryCuspidality` and `ordProjForms_empty_eq_self`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark Lib.BrumerStark.ClassNumber
open scoped Matrix MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors NumberField IsMulCommutative

section Case1Aux

variable {ℓ : ℕ} [Fact ℓ.Prime] {F H : Type} [Field F] [NumberField F]
  [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

omit [NumberField.IsTotallyReal F] in
/-- `p`-adic congruence between weight-`1` and weight-`(1 + k')` Euler products over primes not
dividing `ℓ`, multiplied by a `ℤ_[ℓ]`-constant term `c ≡ 1 (mod ℓ^M)`. -/
theorem euler_prod_cong_padicInt {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hS : ∀ v ∈ S, (ℓ : 𝓞 F) ∉ v.asIdeal) {M N k' : ℕ} (hMN : M ≤ N)
    (hdvd : (ℓ - 1) * ℓ ^ N ∣ k') {c : ℤ_[ℓ]} (hc : (ℓ : ℤ_[ℓ]) ^ M ∣ c - 1) :
    (ℓ : ℤ_[ℓ]) ^ M ∣
      (∏ v ∈ S, ((1 : ℤ_[ℓ]) - (Ideal.absNorm v.asIdeal : ℤ_[ℓ]))) * c -
        ∏ v ∈ S, ((1 : ℤ_[ℓ]) - (Ideal.absNorm v.asIdeal : ℤ_[ℓ]) ^ (1 + k')) := by
  have hℓ : ℓ.Prime := Fact.out
  have hndvd (v : HeightOneSpectrum (𝓞 F)) (hv : (ℓ : 𝓞 F) ∉ v.asIdeal) :
      ¬ ℓ ∣ Ideal.absNorm v.asIdeal := fun hd ↦ by
    have _ : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
    let _ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
    have hd' : ℓ ∣ Fintype.card (𝓞 F ⧸ v.asIdeal) := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot] at hd
      change ℓ ∣ Nat.card (𝓞 F ⧸ v.asIdeal) at hd
      rwa [Nat.card_eq_fintype_card] at hd
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card ℓ hd'
    have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, addOrderOf_zero] at hx; exact hℓ.ne_one hx.symm
    have hmul : ((Ideal.Quotient.mk v.asIdeal) (ℓ : 𝓞 F)) * x = 0 := by
      rw [map_natCast, ← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
    exact hv (Ideal.Quotient.eq_zero_iff_mem.mp ((mul_eq_zero.mp hmul).resolve_right hx0))
  have hfac (v : HeightOneSpectrum (𝓞 F)) (hv : v ∈ S) :
      (ℓ : ℤ_[ℓ]) ^ M ∣ ((1 : ℤ_[ℓ]) - (Ideal.absNorm v.asIdeal : ℤ_[ℓ])) -
        ((1 : ℤ_[ℓ]) - (Ideal.absNorm v.asIdeal : ℤ_[ℓ]) ^ (1 + k')) := by
    have hu : IsUnit (Ideal.absNorm v.asIdeal : ℤ_[ℓ]) :=
      PadicInt.isUnit_natCast_iff.mpr (hndvd v (hS v hv))
    obtain ⟨q, rfl⟩ := hdvd
    have hbase : (ℓ : ℤ_[ℓ]) ^ (N + 1) ∣ (hu.unit : ℤ_[ℓ]) ^ ((ℓ - 1) * ℓ ^ N) - 1 :=
      Ideal.mem_span_singleton.mp (padicInt_unit_pow_sub_one_mem_span N hu.unit)
    have hpow : (hu.unit : ℤ_[ℓ]) ^ ((ℓ - 1) * ℓ ^ N) - 1 ∣
        ((hu.unit : ℤ_[ℓ]) ^ ((ℓ - 1) * ℓ ^ N)) ^ q - 1 := by
      simpa using sub_dvd_pow_sub_pow ((hu.unit : ℤ_[ℓ]) ^ ((ℓ - 1) * ℓ ^ N)) 1 q
    have h1 : (ℓ : ℤ_[ℓ]) ^ M ∣ (Ideal.absNorm v.asIdeal : ℤ_[ℓ]) ^ ((ℓ - 1) * ℓ ^ N * q) - 1 := by
      rw [pow_mul]
      exact dvd_trans (pow_dvd_pow _ (by omega)) (dvd_trans hbase hpow)
    rw [show (1 - (Ideal.absNorm v.asIdeal : ℤ_[ℓ])) -
        (1 - (Ideal.absNorm v.asIdeal : ℤ_[ℓ]) ^ (1 + (ℓ - 1) * ℓ ^ N * q)) =
        (Ideal.absNorm v.asIdeal : ℤ_[ℓ]) *
          ((Ideal.absNorm v.asIdeal : ℤ_[ℓ]) ^ ((ℓ - 1) * ℓ ^ N * q) - 1) by
      rw [pow_add, pow_one]; ring]
    exact dvd_mul_of_dvd_right h1 _
  have hprod : ∀ T : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∈ T, v ∈ S) →
      (ℓ : ℤ_[ℓ]) ^ M ∣ (∏ v ∈ T, ((1 : ℤ_[ℓ]) - (Ideal.absNorm v.asIdeal : ℤ_[ℓ]))) -
        ∏ v ∈ T, ((1 : ℤ_[ℓ]) - (Ideal.absNorm v.asIdeal : ℤ_[ℓ]) ^ (1 + k')) := fun T hT ↦ by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert v s hvs ih =>
      rw [Finset.prod_insert hvs, Finset.prod_insert hvs]
      set a := (1 : ℤ_[ℓ]) - (Ideal.absNorm v.asIdeal : ℤ_[ℓ])
      set b := (1 : ℤ_[ℓ]) - (Ideal.absNorm v.asIdeal : ℤ_[ℓ]) ^ (1 + k')
      set P := ∏ u ∈ s, ((1 : ℤ_[ℓ]) - (Ideal.absNorm u.asIdeal : ℤ_[ℓ]))
      set Q := ∏ u ∈ s, ((1 : ℤ_[ℓ]) - (Ideal.absNorm u.asIdeal : ℤ_[ℓ]) ^ (1 + k'))
      rw [show a * P - b * Q = (a - b) * P + b * (P - Q) by ring]
      exact dvd_add (dvd_mul_of_dvd_left (hfac v (hT v (Finset.mem_insert_self v s))) P)
        (dvd_mul_of_dvd_right (ih fun u hu ↦ hT u (Finset.mem_insert_of_mem hu)) b)
  set A := ∏ v ∈ S, ((1 : ℤ_[ℓ]) - (Ideal.absNorm v.asIdeal : ℤ_[ℓ]))
  set B := ∏ v ∈ S, ((1 : ℤ_[ℓ]) - (Ideal.absNorm v.asIdeal : ℤ_[ℓ]) ^ (1 + k'))
  rw [show A * c - B = A * (c - 1) + (A - B) by ring]
  exact dvd_add (dvd_mul_of_dvd_right hc A) (hprod S fun _ h ↦ h)

/-- Vanishing of `constAlg` over `E = oddChars S → FractionRing S.O` forces vanishing of all
`q`-expansion constant terms when `S.Sram = ∅` and non-constant coefficients lie in `range Φ`. -/
theorem qexp_const_zero_of_constAlg_zero
    (S : OddHMFSetup ℓ F H) [Module.Finite ℤ_[ℓ] S.O] [CharZero S.O] [Nontrivial S.R]
    (D_alg : AlgHMFData ℓ F S.P) (hSram : S.Sram = ∅)
    {ω : S.O} (hω : IsPrimitiveRoot ω (Nat.card (H ≃ₐ[F] H)))
    {ζ : S.O} (hζ : IsPrimitiveRoot ζ (cuspRootOrder ℓ (wkLevel S.𝔠 S.D.T ∅ .one)))
    {k : ℕ} (hk2 : 2 ≤ k)
    (F_E : D_alg.AlgHMF k (wkLevel S.𝔠 S.D.T ∅ .one) (oddChars S → FractionRing S.O))
    (hF_dia : ∀ a, D_alg.diamondAlg k (wkLevel S.𝔠 S.D.T ∅ .one) _ a F_E =
      D_alg.mapAlg (Algebra.lmul ℤ_[ℓ] _ (oddJointEvalK S (wkChar S.𝔠 S.D.T ∅ .one S.ψ a : S.R))) F_E)
    (hF_const : D_alg.constAlg k (wkLevel S.𝔠 S.D.T ∅ .one) S.O ζ hζ _ F_E = 0)
    (f_R : (Ideal (𝓞 F))⁰ → S.R)
    (hF_c : ∀ 𝔪, (D_alg.qexpAlg k (wkLevel S.𝔠 S.D.T ∅ .one) _ F_E).coeff 𝔪 = oddJointEvalK S (f_R 𝔪)) :
    ∀ c : NarrowClassGroup F, (D_alg.qexpAlg k (wkLevel S.𝔠 S.D.T ∅ .one) _ F_E).const c = 0 := by
  classical
  intro c
  have h𝔠1 : S.𝔠 = 1 := oddHMFSetup_conductor_eq_one_of_Sram_eq_empty S hSram
  let 𝔫 := wkLevel S.𝔠 S.D.T ∅ .one
  let R' := S.R; let K := FractionRing S.O; let E := oddChars S → K
  let Φ : R' →ₐ[S.O] E := oddJointEvalK S
  let Φₗ : R' →ₗ[ℤ_[ℓ]] E := Φ.toLinearMap.restrictScalars ℤ_[ℓ]
  let ψₙ' := wkChar S.𝔠 S.D.T ∅ .one S.ψ
  have hΦ_inj : Function.Injective Φ := oddJointEvalK_injective S hω
  have _ : Module.Finite ℤ_[ℓ] R' := moduleFinite_oddR_padicInt S
  have _ : Module.IsTorsionFree ℤ_[ℓ] R' :=
    Module.isTorsionFree_iff_smul_eq_zero.mpr fun r x hrx ↦ by
      rcases eq_or_ne r 0 with rfl | hr0
      · exact Or.inl rfl
      · right; refine (isTorsionFree_oddR_O S).isSMulRegular
          (IsRegular.of_ne_zero fun h0 ↦ hr0 (Ribet.algebraMap_padicInt_injective_of_dvr
            (h0.trans (map_zero _).symm))) ?_
        dsimp only; rw [smul_zero, algebraMap_smul]; exact hrx
  have hadmR' : IsAdmissibleWeight ℓ k 𝔫 R' :=
    isAdmissibleWeight_of_isAdmissibleModulus ℓ k S.hadm (by rw [h𝔠1, Submonoid.coe_one]; exact one_dvd _) R'
  have hadmE : IsAdmissibleWeight ℓ k 𝔫 E :=
    isAdmissibleWeight_of_isAdmissibleModulus ℓ k S.hadm (by rw [h𝔠1, Submonoid.coe_one]; exact one_dvd _) E
  choose dc ac hdc using fun c' : NarrowClassGroup F ↦
    exists_pow_p_mul_mem_range_oddJointEvalK S ((D_alg.qexpAlg k 𝔫 E F_E).const c')
  let _ := Fintype.ofFinite (NarrowClassGroup F)
  let d : ℕ := Finset.univ.sup dc
  let q_y : QExpansion F R' :=
    (fun 𝔪 ↦ (ℓ : R') ^ d * f_R 𝔪, fun c' ↦ (ℓ : R') ^ (d - dc c') * ac c')
  have hq_y : D_alg.qexpAlg k 𝔫 E (D_alg.mapAlg (Algebra.lmul ℤ_[ℓ] E ((ℓ : E) ^ d)) F_E) =
      qExpPush Φₗ q_y := by
    rw [D_alg.qexpAlg_mapAlg]
    refine Prod.ext (funext fun 𝔪 ↦ funext fun χ ↦ ?_) (funext fun c' ↦ funext fun χ ↦ ?_)
    · change ((ℓ : ℕ) : K) ^ d * (D_alg.qexpAlg k 𝔫 E F_E).coeff 𝔪 χ = Φ ((ℓ : R') ^ d * f_R 𝔪) χ
      rw [hF_c 𝔪, map_mul, map_pow, map_natCast]; rfl
    · change ((ℓ : ℕ) : K) ^ d * (D_alg.qexpAlg k 𝔫 E F_E).const c' χ =
        Φ ((ℓ : R') ^ (d - dc c') * ac c') χ
      have hle : dc c' ≤ d := Finset.le_sup (Finset.mem_univ c')
      conv_lhs => rw [show d = (d - dc c') + dc c' by omega, pow_add, mul_assoc, hdc c' χ]
      rw [map_mul, map_pow, map_natCast]; rfl
  obtain ⟨y₀, hy₀_map⟩ := D_alg.qexpAlg_descent k (by omega) 𝔫 hadmR' hadmE Φₗ hΦ_inj _ q_y hq_y
  have hy₀_dia (a : NarrowRayClassGroup 𝔫) :
      D_alg.diamondAlg k 𝔫 R' a y₀ = D_alg.mapAlg (Algebra.lmul ℤ_[ℓ] R' (ψₙ' a : R')) y₀ := by
    apply D_alg.qexpAlg_injective k (by omega) 𝔫 R' hadmR'
    have hpush : qExpPush Φₗ (D_alg.qexpAlg k 𝔫 R' (D_alg.diamondAlg k 𝔫 R' a y₀)) =
        qExpPush Φₗ (D_alg.qexpAlg k 𝔫 R' (D_alg.mapAlg (Algebra.lmul ℤ_[ℓ] R' (ψₙ' a : R')) y₀)) := by
      rw [← D_alg.qexpAlg_mapAlg, ← D_alg.qexpAlg_mapAlg, D_alg.mapAlg_diamondAlg, hy₀_map,
        ← D_alg.mapAlg_diamondAlg, hF_dia a]
      have h1 := LinearMap.congr_fun (D_alg.mapAlg_comp (k := k) (𝔫 := 𝔫)
        (Algebra.lmul ℤ_[ℓ] E ((ℓ : E) ^ d)) (Algebra.lmul ℤ_[ℓ] E (Φ (ψₙ' a : R')))) F_E
      have h2 := LinearMap.congr_fun (D_alg.mapAlg_comp (k := k) (𝔫 := 𝔫)
        (Algebra.lmul ℤ_[ℓ] E (Φ (ψₙ' a : R'))) (Algebra.lmul ℤ_[ℓ] E ((ℓ : E) ^ d))) F_E
      have hcE : (Algebra.lmul ℤ_[ℓ] E ((ℓ : E) ^ d)).comp (Algebra.lmul ℤ_[ℓ] E (Φ (ψₙ' a : R'))) =
          (Algebra.lmul ℤ_[ℓ] E (Φ (ψₙ' a : R'))).comp (Algebra.lmul ℤ_[ℓ] E ((ℓ : E) ^ d)) :=
        LinearMap.ext fun z ↦ by
          change (ℓ : E) ^ d * (Φ (ψₙ' a : R') * z) = Φ (ψₙ' a : R') * ((ℓ : E) ^ d * z); ring
      have h3 := LinearMap.congr_fun (D_alg.mapAlg_comp (k := k) (𝔫 := 𝔫)
        (Algebra.lmul ℤ_[ℓ] E (Φ (ψₙ' a : R'))) Φₗ) y₀
      have h4 := LinearMap.congr_fun (D_alg.mapAlg_comp (k := k) (𝔫 := 𝔫)
        Φₗ (Algebra.lmul ℤ_[ℓ] R' (ψₙ' a : R'))) y₀
      have hcΦ : (Algebra.lmul ℤ_[ℓ] E (Φ (ψₙ' a : R'))).comp Φₗ =
          Φₗ.comp (Algebra.lmul ℤ_[ℓ] R' (ψₙ' a : R')) :=
        LinearMap.ext fun r ↦ (map_mul Φ (ψₙ' a : R') r).symm
      exact congrArg (D_alg.qexpAlg k 𝔫 E) (h1.symm.trans ((congrArg (fun f ↦ D_alg.mapAlg f F_E) hcE).trans
        (h2.trans ((congrArg _ hy₀_map.symm).trans
          (h3.symm.trans ((congrArg (fun f ↦ D_alg.mapAlg f y₀) hcΦ).trans h4))))))
    exact Prod.ext (funext fun 𝔪 ↦ hΦ_inj (congrFun (congrArg Prod.fst hpush) 𝔪))
      (funext fun c' ↦ hΦ_inj (congrFun (congrArg Prod.snd hpush) c'))
  have hy₀_const : D_alg.constAlg k 𝔫 S.O ζ hζ R' y₀ = 0 := funext fun g ↦ hΦ_inj <| by
    rw [Pi.zero_apply, map_zero]
    have h1 := D_alg.constAlg_mapAlg hζ (f := Φ.toLinearMap) y₀ g
    have h2 := D_alg.constAlg_mapAlg hζ (f := Algebra.lmul S.O E ((ℓ : E) ^ d)) F_E g
    change Φ.toLinearMap (D_alg.constAlg k (wkLevel S.𝔠 S.D.T ∅ .one) S.O ζ hζ R' y₀ g) = 0
    rw [← h1, show D_alg.mapAlg (Φ.toLinearMap.restrictScalars ℤ_[ℓ]) y₀ =
        D_alg.mapAlg ((Algebra.lmul S.O E ((ℓ : E) ^ d)).restrictScalars ℤ_[ℓ]) F_E from hy₀_map,
      h2, hF_const]; simp
  obtain ⟨hy₀_forms, hy₀_van⟩ :=
    D_alg.flatBridge_to_formsOverChar k hk2 𝔫 S.O ζ hζ R' hadmR' ψₙ' y₀ hy₀_dia
  have hy₀_c0 : (D_alg.qexpAlg k 𝔫 R' y₀).const c = 0 :=
    complex_separates_oddR S _ fun φ ↦ by
      obtain ⟨f, hf_char, hf_q⟩ := (mem_qExpImage_iff S.P k
        ((ModularFormsChar_le k 𝔫 _).trans (ModularForms_le_holomorphic k (K1 𝔫)))).mp
        (((mem_formsOverChar_iff S.P k 𝔫).mp hy₀_forms).2 φ)
      have hvan := hy₀_van hy₀_const φ f hf_char hf_q (stdInftyCuspRep c)
        (mem_CuspPUnram_of_conductor_one hSram _)
      rw [normConstTerm_stdInftyCuspRep S.P (ModularFormsChar_le k 𝔫 _ hf_char) c, hf_q] at hvan
      exact hvan
  have hℓK : ((ℓ : ℕ) : K) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
  funext χ
  have hqpush := congrFun (congrFun (congrArg Prod.snd (D_alg.qexpAlg_mapAlg Φₗ y₀)) c) χ
  rw [hy₀_map, D_alg.qexpAlg_mapAlg] at hqpush
  have h0 : ((ℓ : ℕ) : K) ^ d * (D_alg.qexpAlg k 𝔫 E F_E).const c χ = 0 := by
    refine hqpush.trans ?_
    change Φ ((D_alg.qexpAlg k 𝔫 R' y₀).const c) χ = 0
    rw [hy₀_c0, map_zero]; rfl
  exact (mul_eq_zero.mp h0).resolve_left hℓK

/-- Descends `F_E` with `constAlg F_E = 0` and integral coefficients `f_R` to a cusp form in
`cuspFormsOverChar S.P k 𝔫 S.R ψₙ'` with `q`-expansion `(f_R, 0)` when `S.Sram = ∅`. -/
theorem case1_descend_to_cuspForm
    (S : OddHMFSetup ℓ F H) [Module.Finite ℤ_[ℓ] S.O] [CharZero S.O] [Nontrivial S.R]
    (D_alg : AlgHMFData ℓ F S.P) (hSram : S.Sram = ∅)
    {ω : S.O} (hω : IsPrimitiveRoot ω (Nat.card (H ≃ₐ[F] H)))
    {ζ : S.O} (hζ : IsPrimitiveRoot ζ (cuspRootOrder ℓ (wkLevel S.𝔠 S.D.T ∅ .one)))
    {k : ℕ} (hk2 : 2 ≤ k)
    (F_E : D_alg.AlgHMF k (wkLevel S.𝔠 S.D.T ∅ .one) (oddChars S → FractionRing S.O))
    (hFE_dia : ∀ a, D_alg.diamondAlg k (wkLevel S.𝔠 S.D.T ∅ .one) _ a F_E =
      D_alg.mapAlg (Algebra.lmul ℤ_[ℓ] _ (oddJointEvalK S (wkChar S.𝔠 S.D.T ∅ .one S.ψ a : S.R))) F_E)
    (hFE_const : D_alg.constAlg k (wkLevel S.𝔠 S.D.T ∅ .one) S.O ζ hζ _ F_E = 0)
    (f_R : (Ideal (𝓞 F))⁰ → S.R)
    (hFE_c : ∀ 𝔪, (D_alg.qexpAlg k (wkLevel S.𝔠 S.D.T ∅ .one) _ F_E).coeff 𝔪 = oddJointEvalK S (f_R 𝔪)) :
    ((f_R, 0) : QExpansion F S.R) ∈
      cuspFormsOverChar S.P k (wkLevel S.𝔠 S.D.T ∅ .one) S.R (wkChar S.𝔠 S.D.T ∅ .one S.ψ) := by
  classical
  have h𝔠1 : S.𝔠 = 1 := oddHMFSetup_conductor_eq_one_of_Sram_eq_empty S hSram
  let 𝔫 := wkLevel S.𝔠 S.D.T ∅ .one
  let R' := S.R; let K := FractionRing S.O; let E := oddChars S → K
  let Φ : R' →ₐ[S.O] E := oddJointEvalK S
  let Φₗ : R' →ₗ[ℤ_[ℓ]] E := Φ.toLinearMap.restrictScalars ℤ_[ℓ]
  let ψₙ' := wkChar S.𝔠 S.D.T ∅ .one S.ψ
  have hΦ_inj : Function.Injective Φ := oddJointEvalK_injective S hω
  have _ : Module.Finite ℤ_[ℓ] R' := moduleFinite_oddR_padicInt S
  have _ : IsNoetherianRing R' := isNoetherianRing_of_finite_padicInt (p := ℓ) R'
  have _ : Module.IsTorsionFree ℤ_[ℓ] R' :=
    Module.isTorsionFree_iff_smul_eq_zero.mpr fun r x hrx ↦ by
      rcases eq_or_ne r 0 with rfl | hr0
      · exact Or.inl rfl
      · right; refine (isTorsionFree_oddR_O S).isSMulRegular
          (IsRegular.of_ne_zero fun h0 ↦ hr0 (Ribet.algebraMap_padicInt_injective_of_dvr
            (h0.trans (map_zero _).symm))) ?_
        dsimp only; rw [smul_zero, algebraMap_smul]; exact hrx
  have hadmR' : IsAdmissibleWeight ℓ k 𝔫 R' :=
    isAdmissibleWeight_of_isAdmissibleModulus ℓ k S.hadm (by rw [h𝔠1, Submonoid.coe_one]; exact one_dvd _) R'
  have hadmE : IsAdmissibleWeight ℓ k 𝔫 E :=
    isAdmissibleWeight_of_isAdmissibleModulus ℓ k S.hadm (by rw [h𝔠1, Submonoid.coe_one]; exact one_dvd _) E
  have hFE_0 : ∀ c : NarrowClassGroup F, (D_alg.qexpAlg k 𝔫 E F_E).const c = 0 :=
    qexp_const_zero_of_constAlg_zero S D_alg hSram hω hζ hk2 F_E hFE_dia hFE_const f_R hFE_c
  obtain ⟨F_alg, hF_map⟩ := D_alg.qexpAlg_descent k (by omega) 𝔫 hadmR' hadmE
    Φₗ hΦ_inj F_E (f_R, 0) (Prod.ext (funext hFE_c) (funext fun c ↦ (hFE_0 c).trans (map_zero Φ).symm))
  have hqF : D_alg.qexpAlg k 𝔫 R' F_alg = (f_R, 0) := by
    have h1 := D_alg.qexpAlg_mapAlg Φₗ F_alg; rw [hF_map] at h1
    exact Prod.ext (funext fun 𝔪 ↦ hΦ_inj ((congrFun (congrArg Prod.fst h1) 𝔪).symm.trans (hFE_c 𝔪)))
      (funext fun c ↦ hΦ_inj ((congrFun (congrArg Prod.snd h1) c).symm.trans ((hFE_0 c).trans (map_zero Φ).symm)))
  have hF_dia (a : NarrowRayClassGroup 𝔫) :
      D_alg.diamondAlg k 𝔫 R' a F_alg = D_alg.mapAlg (Algebra.lmul ℤ_[ℓ] R' (ψₙ' a : R')) F_alg := by
    apply D_alg.qexpAlg_injective k (by omega) 𝔫 R' hadmR'
    have hpush : qExpPush Φₗ (D_alg.qexpAlg k 𝔫 R' (D_alg.diamondAlg k 𝔫 R' a F_alg)) =
        qExpPush Φₗ (D_alg.qexpAlg k 𝔫 R' (D_alg.mapAlg (Algebra.lmul ℤ_[ℓ] R' (ψₙ' a : R')) F_alg)) := by
      rw [← D_alg.qexpAlg_mapAlg, ← D_alg.qexpAlg_mapAlg, D_alg.mapAlg_diamondAlg, hF_map, hFE_dia a, ← hF_map]
      have h1 := LinearMap.congr_fun (D_alg.mapAlg_comp (k := k) (𝔫 := 𝔫)
        (Algebra.lmul ℤ_[ℓ] E (Φ (ψₙ' a : R'))) Φₗ) F_alg
      have h2 := LinearMap.congr_fun (D_alg.mapAlg_comp (k := k) (𝔫 := 𝔫)
        Φₗ (Algebra.lmul ℤ_[ℓ] R' (ψₙ' a : R'))) F_alg
      have hc : (Algebra.lmul ℤ_[ℓ] E (Φ (ψₙ' a : R'))).comp Φₗ =
          Φₗ.comp (Algebra.lmul ℤ_[ℓ] R' (ψₙ' a : R')) :=
        LinearMap.ext fun r ↦ (map_mul Φ (ψₙ' a : R') r).symm
      exact congrArg (D_alg.qexpAlg k 𝔫 E) (h1.symm.trans ((congrArg (fun f ↦ D_alg.mapAlg f F_alg) hc).trans h2))
    exact Prod.ext (funext fun 𝔪 ↦ hΦ_inj (congrFun (congrArg Prod.fst hpush) 𝔪))
      (funext fun c ↦ hΦ_inj (congrFun (congrArg Prod.snd hpush) c))
  have hF_const : D_alg.constAlg k 𝔫 S.O ζ hζ R' F_alg = 0 := funext fun g ↦ hΦ_inj <| by
    rw [Pi.zero_apply, map_zero]
    have h1 := D_alg.constAlg_mapAlg hζ (f := Φ.toLinearMap) F_alg g
    change Φ.toLinearMap (D_alg.constAlg k (wkLevel S.𝔠 S.D.T ∅ .one) S.O ζ hζ R' F_alg g) = 0
    rw [← h1, show D_alg.mapAlg (Φ.toLinearMap.restrictScalars ℤ_[ℓ]) F_alg = F_E from hF_map, hFE_const]; rfl
  obtain ⟨hF_forms, hF_van⟩ :=
    D_alg.flatBridge_to_formsOverChar k hk2 𝔫 S.O ζ hζ R' hadmR' ψₙ' F_alg hF_dia
  let I : Ideal R' := Ideal.span {(ℓ : R')}
  have _ : IsAdicComplete I R' := isAdicComplete_span_prime_of_finite (p := ℓ) R'
  have _ : Finite (R' ⧸ I) := finite_quot_span_prime_of_finite (p := ℓ) R'
  have hF_cusp := ordinaryCuspidality.cuspidal_of_ordProjFormsOverChar ℓ F S.P k (by omega) 𝔫 R' I
    (Ideal.subset_span rfl) (complex_separates_oddR S) ψₙ' ⟨D_alg.qexpAlg k 𝔫 R' F_alg, hF_forms⟩
    (hF_van hF_const)
  have hp_empty : pPrimesOfLevel ℓ 𝔫 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun 𝔭 h𝔭 ↦ by
    have hdv := pPrimesOfLevel_dvd ℓ 𝔫 𝔭 h𝔭
    rw [show 𝔫.1 = S.𝔠.1 * (prodIdeal S.D.T).1 from rfl, h𝔠1, Submonoid.coe_one, one_mul] at hdv
    exact S.D.hT_ℓ 𝔭 (prime_dvd_prodIdeal_iff.mp hdv) (Finset.mem_filter.mp h𝔭).2
  have hord_eq : (ordProjForms S.P I (by omega : 1 ≤ (k : ℤ)) 𝔫 ψₙ' (pPrimesOfLevel ℓ 𝔫)
      (pPrimesOfLevel_dvd ℓ 𝔫) ⟨D_alg.qexpAlg k 𝔫 R' F_alg, hF_forms⟩).1 =
      D_alg.qexpAlg k 𝔫 R' F_alg :=
    (show ∀ (T' : Finset (HeightOneSpectrum (𝓞 F))) (hT' : ∀ 𝔭 ∈ T', 𝔭.asIdeal ∣ 𝔫.1),
        T' = ∅ → (ordProjForms S.P I (by omega : 1 ≤ (k : ℤ)) 𝔫 ψₙ' T' hT'
          ⟨D_alg.qexpAlg k 𝔫 R' F_alg, hF_forms⟩).1 = D_alg.qexpAlg k 𝔫 R' F_alg from by
      rintro T' hT' rfl; exact ordProjForms_empty_eq_self S.P I (by omega) 𝔫 ψₙ' _) _ _ hp_empty
  rwa [hord_eq, hqF] at hF_cusp

theorem isTorsionFree_oddR_padicInt (S : OddHMFSetup ℓ F H) : Module.IsTorsionFree ℤ_[ℓ] S.R :=
  Module.isTorsionFree_iff_smul_eq_zero.mpr fun r x hrx ↦ by
    have _ : Module.Finite ℤ_[ℓ] S.O := S.finiteO
    rcases eq_or_ne r 0 with rfl | hr0
    · exact Or.inl rfl
    · right; refine (isTorsionFree_oddR_O S).isSMulRegular
        (IsRegular.of_ne_zero fun h0 ↦ hr0 (Ribet.algebraMap_padicInt_injective_of_dvr
          (h0.trans (map_zero _).symm))) ?_
      dsimp only; rw [smul_zero, algebraMap_smul]; exact hrx

end Case1Aux

end Lib.HilbertModularForms.Silliman
