module

public import Lib.HilbertModularForms.Geometry.Engine.RatHMFUncondConjBase
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramSubfield
public import Lib.HilbertModularForms.Silliman.DegreeOne.RatCuspLabelBridge
public import Lib.HilbertModularForms.Silliman.DegreeOne.RatPrimeToIdele
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
import Lib.HilbertModularForms.Geometry.Engine.RatModularCurveEngine
import Lib.HilbertModularForms.Silliman.DegreeOne.RatCuspLabelHelpers
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# CRT and Squarefree-Level Cusp Twist Helpers for `Aut(ℂ)` (`g = 1`)

Arithmetic/matrix helpers feeding `RatAutCHelpersGOne` and `RatAutCBridgeGOne`:
1. `exists_sl2z_crt`: lifts `(A mod N, 1 mod C₀)` to `SL(2, ℤ)` for coprime `N, C₀`.
2. `twist_mod_dvd` / `twist_mem_Gamma1_of_map_eq_one`: reduction of `diag(1, d)`-twist modulo divisors.
3. `rat_squarefree_of_primeToPSquarefree`: `PrimeToPSquarefreeProp ℚ p 𝔫` implies `Squarefree m`.
4. `exists_gamma0_twist_eq_of_squarefree`: for squarefree `m` coprime to `pe` and `pe ∣ A 1 0`,
   any `diag(1, d)`-twist `A'` lies in `Γ₁(pe * m) · diag(u⁻¹, u) · A · ⟨T⟩` with `u ≡ 1 (mod pe)`.
5. `rat_classMap_pPart_eq_one_of_mod_pe`: lifts `u ≡ 1 (mod pe)` to an ideal prime to `𝔫` lying in
   `ker (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))`.
6. `rat_coprime_absNorm_of_isCoprime`: coprime ideals in `𝓞 ℚ` have coprime absolute norms.
-/

@[expose] public section

noncomputable section

open CongruenceSubgroup IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Matrix.SpecialLinearGroup NumberField TauCeti TauCeti.GlobalNumberFields
open Lib.HilbertGalois.Rational Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Matrix MatrixGroups nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section AutCCrt

lemma exists_sl2z_crt {N C₀ : ℕ} [NeZero N] [NeZero C₀] (hcop : Nat.Coprime N C₀) (A : SL(2, ℤ)) :
    ∃ A₁ : SL(2, ℤ),
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A₁ =
        Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A ∧
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod C₀)) A₁ = 1 := by
  let e : ZMod (N * C₀) ≃+* ZMod N × ZMod C₀ := ZMod.chineseRemainder hcop
  let M : Matrix (Fin 2) (Fin 2) (ZMod (N * C₀)) :=
    Matrix.of fun i j ↦ e.symm (((A i j : ℤ) : ZMod N), (1 : Matrix (Fin 2) (Fin 2) (ZMod C₀)) i j)
  have hMdet : M.det = 1 := e.injective <| by
    rw [map_one, Matrix.det_fin_two, map_sub, map_mul, map_mul]
    simp only [M, Matrix.of_apply, RingEquiv.apply_symm_apply]
    refine Prod.ext ?_ (by simp)
    have hd := congrArg (Int.castRingHom (ZMod N)) A.det_coe
    rw [Matrix.det_fin_two] at hd
    simpa using hd
  have : NeZero (N * C₀) := ⟨mul_ne_zero (NeZero.ne N) (NeZero.ne C₀)⟩
  obtain ⟨A₁, hA₁⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := N * C₀) ⟨M, hMdet⟩
  have hcast_eq : ∀ i j, e ((A₁ i j : ℤ) : ZMod (N * C₀)) =
      (((A i j : ℤ) : ZMod N), (1 : Matrix (Fin 2) (Fin 2) (ZMod C₀)) i j) := fun i j ↦ by
    have hij := congrArg (fun X : SL(2, ZMod (N * C₀)) ↦ X i j) hA₁
    change ((A₁ i j : ℤ) : ZMod (N * C₀)) = M i j at hij
    rw [hij]; exact e.apply_symm_apply _
  refine ⟨A₁, ?_, ?_⟩
  · ext i j
    have h1 := congrArg Prod.fst (hcast_eq i j)
    simpa [map_intCast] using h1
  · ext i j
    have h2 := congrArg Prod.snd (hcast_eq i j)
    simpa [map_intCast] using h2

lemma mem_Gamma1_of_map_eq_one {D : ℕ} [NeZero D] {γ : SL(2, ℤ)}
    (h : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod D)) γ = 1) :
    γ ∈ Gamma1 D :=
  (Gamma1_mem D γ).mpr
    ⟨by simpa using congrArg (fun X : SL(2, ZMod D) ↦ X 0 0) h,
     by simpa using congrArg (fun X : SL(2, ZMod D) ↦ X 1 1) h,
     by simpa using congrArg (fun X : SL(2, ZMod D) ↦ X 1 0) h⟩

lemma mul_inv_mem_Gamma1_of_map_eq {N : ℕ} [NeZero N] {A₁ A : SL(2, ℤ)}
    (h : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A₁ =
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A) :
    A₁ * A⁻¹ ∈ Gamma1 N :=
  mem_Gamma1_of_map_eq_one (by rw [map_mul, map_inv, h, mul_inv_cancel])

lemma twist_mod_dvd {M D : ℕ} (hD : D ∣ M) {d : (ZMod M)ˣ} {γ γ' : SL(2, ℤ)}
    (htw : ((γ' : SL(2, ZMod M)) : Matrix (Fin 2) (Fin 2) (ZMod M)) *
        Matrix.diagonal ![1, (d : ZMod M)] =
      Matrix.diagonal ![1, (d : ZMod M)] * (γ : SL(2, ZMod M))) :
    ((γ' 1 0 : ℤ) : ZMod D) = ZMod.castHom hD (ZMod D) (d : ZMod M) * ((γ 1 0 : ℤ) : ZMod D) ∧
    ((γ' 1 1 : ℤ) : ZMod D) = ((γ 1 1 : ℤ) : ZMod D) := by
  have h10M : ((γ' 1 0 : ℤ) : ZMod M) = (d : ZMod M) * ((γ 1 0 : ℤ) : ZMod M) := by
    have h := congrFun (congrFun htw 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h11M : ((γ' 1 1 : ℤ) : ZMod M) * (d : ZMod M) = (d : ZMod M) * ((γ 1 1 : ℤ) : ZMod M) := by
    have h := congrFun (congrFun htw 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h11M' : ((γ' 1 1 : ℤ) : ZMod M) = ((γ 1 1 : ℤ) : ZMod M) :=
    d.isUnit.mul_right_cancel (h11M.trans (mul_comm _ _))
  constructor
  · have h := congrArg (ZMod.castHom hD (ZMod D)) h10M
    simpa [map_mul, map_intCast] using h
  · have h := congrArg (ZMod.castHom hD (ZMod D)) h11M'
    simpa [map_intCast] using h

lemma twist_mem_Gamma1_of_map_eq_one {M D : ℕ} [NeZero D] (hD : D ∣ M) {d : (ZMod M)ˣ}
    {γ γ' : SL(2, ℤ)}
    (htw : ((γ' : SL(2, ZMod M)) : Matrix (Fin 2) (Fin 2) (ZMod M)) *
        Matrix.diagonal ![1, (d : ZMod M)] =
      Matrix.diagonal ![1, (d : ZMod M)] * (γ : SL(2, ZMod M)))
    (hγ : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod D)) γ = 1) :
    γ' ∈ Gamma1 D := by
  obtain ⟨_, hγ11, hγ10⟩ := (Gamma1_mem D γ).mp (mem_Gamma1_of_map_eq_one hγ)
  obtain ⟨h10, h11⟩ := twist_mod_dvd hD htw
  rw [hγ10, mul_zero] at h10
  rw [hγ11] at h11
  have h00 : ((γ' 0 0 : ℤ) : ZMod D) = 1 := by
    have hd := congrArg (Int.castRingHom (ZMod D)) γ'.det_coe
    rw [Matrix.det_fin_two] at hd
    simpa [h10, h11] using hd
  exact (Gamma1_mem D γ').mpr ⟨h00, h11, h10⟩

lemma rat_squarefree_of_primeToPSquarefree {p pe m : ℕ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (hsqf : ConstTerm.PrimeToPSquarefreeProp ℚ p 𝔫) (hcop : Nat.Coprime m p)
    (hN : Ideal.absNorm 𝔫.1 = pe * m) : Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hqq
  have hq_prime_O : Prime (q : 𝓞 ℚ) := by
    have hqZ : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
    refine ⟨Nat.cast_ne_zero.mpr hq.ne_zero,
      fun hu ↦ hqZ.not_isUnit (by simpa using hu.map Rat.ringOfIntegersEquiv.toMonoidHom),
      fun a b hab ↦ (hqZ.dvd_or_dvd (by simpa using map_dvd Rat.ringOfIntegersEquiv hab)).imp
        (fun h ↦ by
          have h' := map_dvd Rat.ringOfIntegersEquiv.symm h
          rwa [map_natCast, RingEquiv.symm_apply_apply] at h')
        (fun h ↦ by
          have h' := map_dvd Rat.ringOfIntegersEquiv.symm h
          rwa [map_natCast, RingEquiv.symm_apply_apply] at h')⟩
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    { asIdeal := Ideal.span {(q : 𝓞 ℚ)}
      isPrime := (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hq.ne_zero)).mpr hq_prime_O
      ne_bot := by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hq.ne_zero }
  have hvp : (p : 𝓞 ℚ) ∉ v.asIdeal := fun hmem ↦ by
    have hqp : (q : ℤ) ∣ (p : ℤ) :=
      rat_int_dvd_iff_span_dvd.mpr (by simpa [v] using Ideal.dvd_span_singleton.mpr hmem)
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd
      ((dvd_mul_left q q).trans hqq) (Int.natCast_dvd_natCast.mp hqp))
  have hle1 : (narrowRayModulus 𝔫).exponent v ≤ 1 := hsqf v hvp
  have hv2_dvd : v.asIdeal ^ 2 ∣ 𝔫.1 := by
    have hqN : ((q ^ 2 : ℕ) : ℤ) ∣ ((Ideal.absNorm 𝔫.1 : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr ((by rwa [sq] : q ^ 2 ∣ m).trans ⟨pe, by rw [hN, mul_comm]⟩)
    have hsp := rat_int_dvd_iff_span_dvd.mp hqN
    rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_pow, ← Ideal.span_singleton_pow] at hsp
    rwa [(rat_ideal_eq_span_absNorm 𝔫).1]
  have hge2 : 2 ≤ (narrowRayModulus 𝔫).exponent v := by
    rw [Modulus.exponent_def, narrowRayModulus_finitePart]
    exact (Associates.prime_pow_dvd_iff_le
      (Associates.mk_ne_zero.mpr (nonZeroDivisors.ne_zero 𝔫.2)) v.associates_irreducible).mp
      (by rw [← Associates.mk_pow, Associates.mk_le_mk_iff_dvd]; exact hv2_dvd)
  omega

lemma exists_gamma0_twist_eq_of_squarefree {pe m : ℕ} [NeZero pe] [NeZero m]
    (hcop : Nat.Coprime m pe) (hsqf : Squarefree m)
    (d : (ZMod (pe * m))ˣ) (A A' : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0)
    (hc' : ((A' 1 0 : ℤ) : ZMod (pe * m)) = (d : ZMod (pe * m)) * (A 1 0 : ℤ))
    (hd' : ((A' 1 1 : ℤ) : ZMod (pe * m)) = (A 1 1 : ℤ)) :
    ∃ (u : (ZMod (pe * m))ˣ) (γu h : SL(2, ℤ)) (j : ℤ),
      ZMod.castHom (dvd_mul_right pe m) (ZMod pe) (u : ZMod (pe * m)) = 1 ∧
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) γu = diagSL (pe * m) u ∧
      h ∈ Gamma1 (pe * m) ∧
      A' = h * γu * A * ModularGroup.T ^ j := by
  let m₁ : ℕ := Nat.gcd m (A 1 0).natAbs
  let m₂ : ℕ := m / m₁
  have hm₁_dvd : m₁ ∣ m := Nat.gcd_dvd_left _ _
  have hm_eq : m₁ * m₂ = m := Nat.mul_div_cancel' hm₁_dvd
  have hm₂_dvd : m₂ ∣ m := ⟨m₁, by rw [mul_comm, hm_eq]⟩
  have hN_eq : pe * m = (pe * m₁) * m₂ := by rw [mul_assoc, hm_eq]
  have hm₂_pos : 0 < m₂ := Nat.pos_of_dvd_of_pos hm₂_dvd (NeZero.pos m)
  have : NeZero m₂ := ⟨hm₂_pos.ne'⟩
  have hcop_12 : Nat.Coprime m₁ m₂ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let q := (Nat.gcd m₁ m₂).minFac
    have hq : q.Prime := Nat.minFac_prime hne
    have hq1 : q ∣ m₁ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hq2 : q ∣ m₂ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    exact hq.not_isUnit (hsqf q (hm_eq ▸ mul_dvd_mul hq1 hq2))
  have hcop_pe_m₁ : Nat.Coprime pe m₁ := (hcop.symm).coprime_dvd_right hm₁_dvd
  have hcop_pe_m₂ : Nat.Coprime pe m₂ := (hcop.symm).coprime_dvd_right hm₂_dvd
  have hcop_prod : Nat.Coprime (pe * m₁) m₂ := hcop_pe_m₂.mul_left hcop_12
  have hc_dvd : ((pe * m₁ : ℕ) : ℤ) ∣ A 1 0 := by
    rw [Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.mpr hcop_pe_m₁).mul_dvd hA10
      (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
  have hc_unit : IsUnit ((A 1 0 : ℤ) : ZMod m₂) := by
    have hcop_c : Nat.Coprime (A 1 0).natAbs m₂ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      let q := (Nat.gcd (A 1 0).natAbs m₂).minFac
      have hq : q.Prime := Nat.minFac_prime hne
      have hqc : q ∣ (A 1 0).natAbs := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hq2 : q ∣ m₂ := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      have hq1 : q ∣ m₁ := Nat.dvd_gcd (hq2.trans hm₂_dvd) hqc
      exact hq.not_dvd_one (hcop_12.gcd_eq_one ▸ Nat.dvd_gcd hq1 hq2)
    rcases Int.natAbs_eq (A 1 0) with h | h
    · rw [h, Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime _ _).mpr hcop_c
    · rw [h, Int.cast_neg, Int.cast_natCast]; exact ((ZMod.isUnit_iff_coprime _ _).mpr hcop_c).neg
  let e : ZMod (pe * m) ≃+* ZMod (pe * m₁) × ZMod m₂ :=
    (ZMod.ringEquivCongr hN_eq).trans (ZMod.chineseRemainder hcop_prod)
  let d₂ : (ZMod m₂)ˣ :=
    Units.map (ZMod.castHom ⟨pe * m₁, by rw [hN_eq, mul_comm]⟩ (ZMod m₂)).toMonoidHom d
  have hd₂_eq : (e (d : ZMod (pe * m))).2 = (d₂ : ZMod m₂) := by
    have hcomp : (RingHom.snd (ZMod (pe * m₁)) (ZMod m₂)).comp e.toRingHom =
        ZMod.castHom ⟨pe * m₁, by rw [hN_eq, mul_comm]⟩ (ZMod m₂) :=
      Subsingleton.elim _ _
    exact congrArg (fun f : ZMod (pe * m) →+* ZMod m₂ ↦ f d) hcomp
  let u_pair : (ZMod (pe * m₁) × ZMod m₂)ˣ := MulEquiv.prodUnits.symm (1, d₂)
  let u : (ZMod (pe * m))ˣ := Units.mapEquiv e.symm.toMulEquiv u_pair
  have hu_e : e (u : ZMod (pe * m)) = (1, (d₂ : ZMod m₂)) := e.apply_symm_apply _
  have hu_pe : ZMod.castHom (dvd_mul_right pe m) (ZMod pe) (u : ZMod (pe * m)) = 1 := by
    have hcomp : ZMod.castHom (dvd_mul_right pe m) (ZMod pe) =
        (ZMod.castHom (dvd_mul_right pe m₁) (ZMod pe)).comp
          ((RingHom.fst (ZMod (pe * m₁)) (ZMod m₂)).comp e.toRingHom) :=
      Subsingleton.elim _ _
    rw [hcomp, RingHom.comp_apply, RingHom.comp_apply, RingHom.coe_fst, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, hu_e, map_one]
  let j₀ : ZMod m₂ :=
    ((d₂⁻¹ : (ZMod m₂)ˣ) - 1) * ((A 1 1 : ℤ) : ZMod m₂) * (hc_unit.unit⁻¹ : (ZMod m₂)ˣ)
  let j : ℤ := (j₀.val : ℤ)
  have hj_mod : (j : ZMod m₂) = j₀ := by simp [j]
  have hc_fst : ((A 1 0 : ℤ) : ZMod (pe * m₁)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (A 1 0) (pe * m₁)).mpr hc_dvd
  have hrow0 : (u : ZMod (pe * m)) * ((A 1 0 : ℤ) : ZMod (pe * m)) =
      (d : ZMod (pe * m)) * ((A 1 0 : ℤ) : ZMod (pe * m)) := e.injective <| by
    rw [map_mul, map_mul, hu_e]
    exact Prod.ext (by simp [hc_fst]) (by simp [hd₂_eq])
  have hrow1 : (u : ZMod (pe * m)) * (((A 1 1 : ℤ) : ZMod (pe * m)) +
      (j : ZMod (pe * m)) * ((A 1 0 : ℤ) : ZMod (pe * m))) =
      ((A 1 1 : ℤ) : ZMod (pe * m)) := e.injective <| by
    rw [map_mul, map_add, map_mul, hu_e]
    refine Prod.ext (by simp [hc_fst]) ?_
    simp only [Prod.snd_mul, Prod.snd_add, map_intCast, Prod.snd_intCast, hj_mod, j₀]
    have hcu : ((hc_unit.unit⁻¹ : (ZMod m₂)ˣ) : ZMod m₂) * ((A 1 0 : ℤ) : ZMod m₂) = 1 :=
      hc_unit.val_inv_mul
    have hdu : (d₂ : ZMod m₂) * ((d₂⁻¹ : (ZMod m₂)ˣ) : ZMod m₂) = 1 := d₂.mul_inv
    calc (d₂ : ZMod m₂) * (((A 1 1 : ℤ) : ZMod m₂) +
            (((d₂⁻¹ : (ZMod m₂)ˣ) : ZMod m₂) - 1) * ((A 1 1 : ℤ) : ZMod m₂) *
              ((hc_unit.unit⁻¹ : (ZMod m₂)ˣ) : ZMod m₂) * ((A 1 0 : ℤ) : ZMod m₂))
        = (d₂ : ZMod m₂) * (((A 1 1 : ℤ) : ZMod m₂) +
            (((d₂⁻¹ : (ZMod m₂)ˣ) : ZMod m₂) - 1) * ((A 1 1 : ℤ) : ZMod m₂) *
              (((hc_unit.unit⁻¹ : (ZMod m₂)ˣ) : ZMod m₂) * ((A 1 0 : ℤ) : ZMod m₂))) := by ring
      _ = (d₂ : ZMod m₂) * ((d₂⁻¹ : (ZMod m₂)ˣ) : ZMod m₂) * ((A 1 1 : ℤ) : ZMod m₂) := by
            rw [hcu]; ring
      _ = ((A 1 1 : ℤ) : ZMod m₂) := by rw [hdu, one_mul]
  obtain ⟨γu, hγu⟩ := exists_sl2z_lift_diagSL (pe * m) u
  let B : SL(2, ℤ) := γu * (A * ModularGroup.T ^ j)
  obtain ⟨hB0, hB1⟩ := mul_diagSL_row1_mod γu (A * ModularGroup.T ^ j) u hγu
  have hAT0 : (A * ModularGroup.T ^ j) 1 0 = A 1 0 := by
    rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, _root_.ModularGroup.coe_T_zpow]; simp
  have hAT1 : (A * ModularGroup.T ^ j) 1 1 = A 1 1 + j * A 1 0 := by
    rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, _root_.ModularGroup.coe_T_zpow]
    simp [add_comm, mul_comm]
  have hh : A' * B⁻¹ ∈ Gamma1 (pe * m) := mul_inv_mem_Gamma1_iff_dvd_sub.mpr
    ⟨by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        exact sub_eq_zero.mpr (by rw [hc', hB0, hAT0, hrow0]),
     by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        exact sub_eq_zero.mpr (by rw [hd', hB1, hAT1]; push_cast; exact hrow1.symm)⟩
  refine ⟨u, γu, A' * B⁻¹, j, hu_pe, hγu, hh, ?_⟩
  dsimp only [B]; group

lemma rat_classMap_pPart_eq_one_of_mod_pe {p pe m : ℕ} [NeZero pe] [NeZero m]
    {𝔫 : (Ideal (𝓞 ℚ))⁰} (hpe_pow : ∃ e : ℕ, pe = p ^ e) (hcop : Nat.Coprime m p)
    (hN : Ideal.absNorm 𝔫.1 = pe * m) (u : (ZMod (pe * m))ˣ)
    (hu : ZMod.castHom (dvd_mul_right pe m) (ZMod pe) (u : ZMod (pe * m)) = 1) :
    ∃ 𝔞 : idealsPrimeTo (narrowRayModulus 𝔫),
      ratNarrowRayEquivZModOfEq 𝔫 hN (rayClassMk (narrowRayModulus 𝔫) 𝔞) = u ∧
      classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫) (rayClassMk (narrowRayModulus 𝔫) 𝔞) = 1 := by
  let N := pe * m
  have hN_pos : 0 < N := mul_pos (NeZero.pos pe) (NeZero.pos m)
  let n : ℕ := if N = 1 then 1 else (u : ZMod N).val
  have hn_cast : (n : ZMod N) = (u : ZMod N) := by
    dsimp only [n]; split_ifs with h1
    · have : Subsingleton (ZMod N) := h1 ▸ inferInstance
      exact Subsingleton.elim _ _
    · exact ZMod.natCast_zmod_val _
  have hn_pos : 0 < n := by
    dsimp only [n]; split_ifs with h1
    · exact one_pos
    · refine Nat.pos_of_ne_zero fun h0 ↦ ?_
      have : Fact (1 < N) := ⟨by omega⟩
      exact u.ne_zero (by rw [← ZMod.natCast_zmod_val (u : ZMod N), h0, Nat.cast_zero])
  have hn_cop : Nat.Coprime n N :=
    (ZMod.isUnit_iff_coprime n N).mp (hn_cast.symm ▸ u.isUnit)
  have hJ_mem : Ideal.span {(n : 𝓞 ℚ)} ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) :=
    TauCeti.NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
      ⟨by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hn_pos.ne',
       fun v hv hdvd ↦ by
        have hnv : (n : 𝓞 ℚ) ∈ v.asIdeal := Ideal.dvd_span_singleton.mp hdvd
        have hNv : (N : 𝓞 ℚ) ∈ v.asIdeal := by
          have h := (Modulus.mem_support_iff _ v).mp hv
          rw [narrowRayModulus_finitePart, (rat_ideal_eq_span_absNorm 𝔫).1, hN] at h
          exact Ideal.dvd_span_singleton.mp h
        obtain ⟨s, t, hst⟩ := Nat.isCoprime_iff_coprime.mpr hn_cop
        have h1 : (1 : 𝓞 ℚ) ∈ v.asIdeal := by
          have heq : (s : 𝓞 ℚ) * (n : 𝓞 ℚ) + (t : 𝓞 ℚ) * (N : 𝓞 ℚ) = 1 := by
            simpa [map_add, map_mul, map_intCast, map_natCast] using
              congrArg (Int.castRingHom (𝓞 ℚ)) hst
          exact heq ▸ v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hnv) (v.asIdeal.mul_mem_left _ hNv)
        exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)⟩
  let J : integralIdealsPrimeTo (narrowRayModulus 𝔫) := ⟨Ideal.span {(n : 𝓞 ℚ)}, hJ_mem⟩
  let 𝔞 : idealsPrimeTo (narrowRayModulus 𝔫) :=
    TauCeti.NumberFieldArithmetic.integralIdealsAwayHom ℚ (narrowRayModulus 𝔫).support J
  have hray : rayClassMk (narrowRayModulus 𝔫) 𝔞 = idealClass (narrowRayModulus 𝔫) J :=
    (idealClass_apply (narrowRayModulus 𝔫) J).symm
  refine ⟨𝔞, ?_, ?_⟩
  · rw [hray]; apply Units.ext
    change ZMod.ringEquivCongr hN (ratNarrowRayEquivZMod 𝔫 (idealClass (narrowRayModulus 𝔫) J)) = _
    rw [coe_ratNarrowRayEquivZMod_idealClass 𝔫 J, rat_absNorm_span_nat, map_natCast, hn_cast]
  · rw [hray, classMap_idealClass]
    have hpNorm : Ideal.absNorm (pPartIdeal p 𝔫).1 = pe := by
      rw [rat_pPartIdeal_eq_span_pe hpe_pow hcop hN, rat_absNorm_span_nat]
    apply (ratNarrowRayEquivZModOfEq (pPartIdeal p 𝔫) hpNorm).injective
    rw [map_one]; apply Units.ext
    change ZMod.ringEquivCongr hpNorm
      (ratNarrowRayEquivZMod (pPartIdeal p 𝔫) (idealClass _ _)) = 1
    rw [coe_ratNarrowRayEquivZMod_idealClass (pPartIdeal p 𝔫),
      coe_integralIdealsPrimeToInclusion, rat_absNorm_span_nat, map_natCast]
    rw [← hn_cast, map_natCast] at hu; exact hu

lemma rat_coprime_absNorm_of_isCoprime {I J : (Ideal (𝓞 ℚ))⁰} (h : IsCoprime I.1 J.1) :
    Nat.Coprime (Ideal.absNorm J.1) (Ideal.absNorm I.1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd (Ideal.absNorm J.1) (Ideal.absNorm I.1)
  have hgI : I.1 ≤ Ideal.span {(g : 𝓞 ℚ)} := by
    rw [(rat_ideal_eq_span_absNorm I).1]
    exact Ideal.le_of_dvd (by
      simpa using rat_int_dvd_iff_span_dvd.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)))
  have hgJ : J.1 ≤ Ideal.span {(g : 𝓞 ℚ)} := by
    rw [(rat_ideal_eq_span_absNorm J).1]
    exact Ideal.le_of_dvd (by
      simpa using rat_int_dvd_iff_span_dvd.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)))
  have htop : (⊤ : Ideal (𝓞 ℚ)) ≤ Ideal.span {(g : 𝓞 ℚ)} :=
    (Ideal.isCoprime_iff_sup_eq.mp h) ▸ sup_le hgI hgJ
  have h1 : (1 : 𝓞 ℚ) ∈ Ideal.span {(g : 𝓞 ℚ)} := htop Submodule.mem_top
  have hdvd1 : (g : ℤ) ∣ (1 : ℤ) :=
    rat_int_dvd_iff_span_dvd.mpr (by simpa using Ideal.dvd_span_singleton.mpr h1)
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hdvd1)

end AutCCrt

end Lib.HilbertModularForms.Silliman.DegreeOne
