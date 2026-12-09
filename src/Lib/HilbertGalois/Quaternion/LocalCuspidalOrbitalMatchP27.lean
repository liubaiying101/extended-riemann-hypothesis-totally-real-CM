module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP19
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP26
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP18
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section EllMatch

omit [NumberField.IsTotallyReal F] in
lemma localDivTreeOrbitalFn_eval (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (hmax : D.IsMaximalOrder 𝒪) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    {K₂ : Type} [Field K₂] [Algebra (New.ResField v₀) K₂]
    (_hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    (e_res : let _ := (instDivResField_nontrivial_domain D v₀ hram).1
      let _ := (instDivResField_nontrivial_domain D v₀ hram).2
      have _ := (exists_div_uniformizer_and_res_field D v₀ hram).choose_spec.2.1
      let _ := Fintype.ofFinite (DivResField D v₀ hram)
      let _ : DivisionRing (DivResField D v₀ hram) := Fintype.divisionRingOfIsDomain _
      let _ : Field (DivResField D v₀ hram) := Finite.divisionRing_to_field _
      let _ : Algebra (New.ResField v₀) (DivResField D v₀ hram) :=
        RingHom.toAlgebra (resToDivResRingHom D v₀ hram)
      DivResField D v₀ hram ≃ₐ[New.ResField v₀] K₂)
    (θ : K₂ˣ →* ℂˣ) (δ : (D.atFinPlace v₀)ˣ) :
    localDivTreeOrbitalFn D 𝒪 v₀ (localDivDepth0TestFn D 𝒪 hmax v₀ hram e_res θ) δ =
      if hδ : δ ∈ divOrderUnits D 𝒪 v₀ then
        let _ := (instDivResField_nontrivial_domain D v₀ hram).1
        let _ := (instDivResField_nontrivial_domain D v₀ hram).2
        have _ := (exists_div_uniformizer_and_res_field D v₀ hram).choose_spec.2.1
        let _ := Fintype.ofFinite (DivResField D v₀ hram)
        let _ : DivisionRing (DivResField D v₀ hram) := Fintype.divisionRingOfIsDomain _
        let _ : Field (DivResField D v₀ hram) := Finite.divisionRing_to_field _
        let _ : Algebra (New.ResField v₀) (DivResField D v₀ hram) :=
          RingHom.toAlgebra (resToDivResRingHom D v₀ hram)
        have hS : D.localOrder 𝒪 v₀ = divMaxOrderSubring D v₀ hram :=
          localOrder_maximal_eq_valLeOne D 𝒪 hmax v₀ hram
        let xS : divMaxOrderSubring D v₀ hram := ⟨δ.1, hS ▸ hδ.1⟩
        let xinvS : divMaxOrderSubring D v₀ hram := ⟨δ.inv, hS ▸ hδ.2⟩
        let xu : (DivResField D v₀ hram)ˣ := ⟨divResQuotRingHom D v₀ hram xS,
          divResQuotRingHom D v₀ hram xinvS,
          by rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext δ.val_inv),
          by rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext δ.inv_val)⟩
        let x : K₂ˣ := Units.map e_res.toMonoidHom xu
        ((θ x)⁻¹ : ℂ) + ((θ (x ^ v₀.q))⁻¹ : ℂ)
      else 0 := by
  classical
  let K := New.LocField v₀
  let _ := (instDivResField_nontrivial_domain D v₀ hram).1
  let _ := (instDivResField_nontrivial_domain D v₀ hram).2
  obtain ⟨varpiD, hPi_val, hfin_kD, _⟩ := exists_div_uniformizer_and_res_field D v₀ hram
  let _ := hfin_kD
  let _ := Fintype.ofFinite (DivResField D v₀ hram)
  let _ : DivisionRing (DivResField D v₀ hram) := Fintype.divisionRingOfIsDomain _
  let _ : Field (DivResField D v₀ hram) := Finite.divisionRing_to_field _
  let _ : Algebra (New.ResField v₀) (DivResField D v₀ hram) :=
    RingHom.toAlgebra (resToDivResRingHom D v₀ hram)
  have hS : D.localOrder 𝒪 v₀ = divMaxOrderSubring D v₀ hram :=
    localOrder_maximal_eq_valLeOne D 𝒪 hmax v₀ hram
  let Z_D := Subgroup.center (D.atFinPlace v₀)ˣ
  let O_D := divOrderUnits D 𝒪 v₀
  let K_div := Z_D ⊔ O_D
  let f_Div := localDivDepth0TestFn D 𝒪 hmax v₀ hram e_res θ
  have hZ_iff (z : (D.atFinPlace v₀)ˣ) :
      z ∈ Z_D ↔ ∃ c : Kˣ, z = Units.map (algebraMap K (D.atFinPlace v₀)).toMonoidHom c := by
    constructor
    · intro hz
      have ha_ne : algebraMap F K D.a ≠ 0 := (map_ne_zero _).mpr D.ha
      have hb_ne : algebraMap F K D.b ≠ 0 := (map_ne_zero _).mpr D.hb
      let i_q : D.atFinPlace v₀ := ⟨0, 1, 0, 0⟩
      let j_q : D.atFinPlace v₀ := ⟨0, 0, 1, 0⟩
      have hi_nrd : quatNrd i_q ≠ 0 := by
        simpa [i_q, quatNrd] using neg_ne_zero.mpr ha_ne
      have hj_nrd : quatNrd j_q ≠ 0 := by
        simpa [j_q, quatNrd] using neg_ne_zero.mpr hb_ne
      let iU : (D.atFinPlace v₀)ˣ := ⟨i_q, (quatNrd i_q)⁻¹ • star i_q,
        (quat_mul_inv_of_nrd_ne_zero D v₀ hi_nrd).1, (quat_mul_inv_of_nrd_ne_zero D v₀ hi_nrd).2⟩
      let jU : (D.atFinPlace v₀)ˣ := ⟨j_q, (quatNrd j_q)⁻¹ • star j_q,
        (quat_mul_inv_of_nrd_ne_zero D v₀ hj_nrd).1, (quat_mul_inv_of_nrd_ne_zero D v₀ hj_nrd).2⟩
      have hzi : z.1 * i_q = i_q * z.1 := congrArg Units.val (Subgroup.mem_center_iff.mp hz iU).symm
      have hzj : z.1 * j_q = j_q * z.1 := congrArg Units.val (Subgroup.mem_center_iff.mp hz jU).symm
      have hz_mk : z.1 = ⟨z.1.re, z.1.imI, z.1.imJ, z.1.imK⟩ := rfl
      have h_imJ : z.1.imJ = 0 := by
        have h1 := congrArg QuaternionAlgebra.imK hzi
        conv at h1 => lhs; rw [hz_mk, QuaternionAlgebra.mk_mul_mk]
        conv at h1 => rhs; rw [hz_mk, QuaternionAlgebra.mk_mul_mk]
        dsimp only [i_q] at h1
        apply mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
        linear_combination -h1
      have h_imK : z.1.imK = 0 := by
        have h1 := congrArg QuaternionAlgebra.imJ hzi
        conv at h1 => lhs; rw [hz_mk, QuaternionAlgebra.mk_mul_mk]
        conv at h1 => rhs; rw [hz_mk, QuaternionAlgebra.mk_mul_mk]
        dsimp only [i_q] at h1
        apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : K) ≠ 0) ha_ne)
        linear_combination -h1
      have h_imI : z.1.imI = 0 := by
        have h1 := congrArg QuaternionAlgebra.imK hzj
        conv at h1 => lhs; rw [hz_mk, QuaternionAlgebra.mk_mul_mk]
        conv at h1 => rhs; rw [hz_mk, QuaternionAlgebra.mk_mul_mk]
        dsimp only [j_q] at h1
        apply mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
        linear_combination h1
      have hz_re : z.1.re ≠ 0 := fun h0 => z.ne_zero (QuaternionAlgebra.ext h0 h_imI h_imJ h_imK)
      refine ⟨Units.mk0 z.1.re hz_re, Units.ext ?_⟩
      exact QuaternionAlgebra.ext rfl h_imI h_imJ h_imK
    · rintro ⟨c, rfl⟩
      rw [Subgroup.mem_center_iff]
      intro g
      exact Units.ext (Algebra.commutes c.1 g.1).symm
  have hq_nrd_ne (q : (D.atFinPlace v₀)ˣ) : quatNrd q.1 ≠ 0 := fun h0 =>
    q.ne_zero (quatNrd_eq_zero_of_ram D v₀ hram q.1 h0)
  let nrdLog (q : (D.atFinPlace v₀)ˣ) : ℤ :=
    Multiplicative.toAdd (WithZero.unzero (Valued.v.ne_zero_iff.mpr (hq_nrd_ne q)))
  have hnrdLog_val (q : (D.atFinPlace v₀)ˣ) : Valued.v (quatNrd q.1) = WithZero.exp (nrdLog q) :=
    (WithZero.coe_unzero (Valued.v.ne_zero_iff.mpr (hq_nrd_ne q))).symm
  have hnrdLog_mul (a b : (D.atFinPlace v₀)ˣ) : nrdLog (a * b) = nrdLog a + nrdLog b := by
    rw [← WithZero.exp_inj, WithZero.exp_add, ← hnrdLog_val, ← hnrdLog_val, ← hnrdLog_val]
    rw [Units.val_mul, map_mul, map_mul]
  have hnrdLog_inv (a : (D.atFinPlace v₀)ˣ) : nrdLog a⁻¹ = -nrdLog a := by
    have h1 : nrdLog (a * a⁻¹) = nrdLog a + nrdLog a⁻¹ := hnrdLog_mul a a⁻¹
    have h0 : nrdLog 1 = 0 := by
      rw [← WithZero.exp_inj, ← hnrdLog_val, Units.val_one, map_one, map_one]; rfl
    rw [mul_inv_cancel, h0] at h1
    omega
  have hO_iff (q : (D.atFinPlace v₀)ˣ) : q ∈ O_D ↔ nrdLog q = 0 := by
    change q.1 ∈ D.localOrder 𝒪 v₀ ∧ q.inv ∈ D.localOrder 𝒪 v₀ ↔ nrdLog q = 0
    rw [hS]
    change Valued.v (quatNrd q.1) ≤ 1 ∧ Valued.v (quatNrd (q⁻¹).1) ≤ 1 ↔ nrdLog q = 0
    rw [hnrdLog_val, hnrdLog_val, hnrdLog_inv, ← WithZero.exp_zero,
      WithZero.exp_le_exp, WithZero.exp_le_exp]
    omega
  let ϖ : K := New.uniformizer v₀
  have hϖ_val : Valued.v ϖ = WithZero.exp (-1) := New.v_uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := fun h0 => by rw [h0, map_zero] at hϖ_val; exact absurd hϖ_val WithZero.exp_ne_zero.symm
  have hK_iff (q : (D.atFinPlace v₀)ˣ) : q ∈ K_div ↔ Even (nrdLog q) := by
    constructor
    · intro hq
      obtain ⟨z, hz, k, hk, rfl⟩ := (mem_K_div_iff D 𝒪 v₀ q).mp hq
      rw [hnrdLog_mul, (hO_iff k).mp hk, add_zero]
      obtain ⟨c, rfl⟩ := (hZ_iff z).mp hz
      obtain ⟨t, ht⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr c.ne_zero)
      have hv : Valued.v (quatNrd (Units.map (algebraMap K (D.atFinPlace v₀)).toMonoidHom c).1) =
          WithZero.exp (2 * Multiplicative.toAdd t) := by
        rw [show quatNrd (Units.map (algebraMap K (D.atFinPlace v₀)).toMonoidHom c).1 = c.1 ^ 2 by
          rw [show (Units.map (algebraMap K (D.atFinPlace v₀)).toMonoidHom c).1 = ⟨c.1, 0, 0, 0⟩ from rfl]
          simp [quatNrd, sq]]
        rw [map_pow, ← ht,
          show (t : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd t) from rfl,
          sq, ← WithZero.exp_add, two_mul]
      rw [hnrdLog_val, WithZero.exp_inj] at hv
      exact ⟨Multiplicative.toAdd t, by omega⟩
    · rintro ⟨m, hm⟩
      let c : Kˣ := Units.mk0 (ϖ ^ (-m)) (zpow_ne_zero (-m) hϖ_ne)
      let z : (D.atFinPlace v₀)ˣ := Units.map (algebraMap K (D.atFinPlace v₀)).toMonoidHom c
      have hz_log : nrdLog z = 2 * m := by
        have hv : Valued.v (quatNrd z.1) = WithZero.exp (2 * m) := by
          rw [show quatNrd z.1 = c.1 ^ 2 by
            rw [show z.1 = ⟨c.1, 0, 0, 0⟩ from rfl]
            simp [quatNrd, sq], map_pow, sq]
          change Valued.v (ϖ ^ (-m)) * Valued.v (ϖ ^ (-m)) = WithZero.exp (2 * m)
          rw [map_zpow₀, hϖ_val, withZero_exp_zpow, show (-m) * -1 = m from by ring,
            ← WithZero.exp_add, two_mul]
        rw [hnrdLog_val, WithZero.exp_inj] at hv
        exact hv
      have hk_mem : z⁻¹ * q ∈ O_D := by
        rw [hO_iff, hnrdLog_mul, hnrdLog_inv, hz_log]; omega
      rw [show q = z * (z⁻¹ * q) by group]
      exact K_div.mul_mem ((le_sup_left : Z_D ≤ K_div) ((hZ_iff z).mpr ⟨c, rfl⟩))
        ((le_sup_right : O_D ≤ K_div) hk_mem)
  have hPi_nrd_ne : quatNrd varpiD ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hPi_val; exact absurd hPi_val WithZero.exp_ne_zero.symm
  let piU : (D.atFinPlace v₀)ˣ := ⟨varpiD, (quatNrd varpiD)⁻¹ • star varpiD,
    (quat_mul_inv_of_nrd_ne_zero D v₀ hPi_nrd_ne).1,
    (quat_mul_inv_of_nrd_ne_zero D v₀ hPi_nrd_ne).2⟩
  have hpiU_log : nrdLog piU = -1 := by
    rw [← WithZero.exp_inj, ← hnrdLog_val]; exact hPi_val
  let toBool : (D.atFinPlace v₀)ˣ ⧸ K_div → Bool := fun q =>
    Quotient.liftOn' q (fun a => decide (¬ Even (nrdLog a))) fun a b hab => by
      have hrel : a⁻¹ * b ∈ K_div := (QuotientGroup.leftRel_apply).mp hab
      rw [hK_iff, hnrdLog_mul, hnrdLog_inv] at hrel
      simp only [decide_eq_decide]
      constructor <;> intro h h2 <;> apply h <;>
        [obtain ⟨m, hm⟩ := h2; obtain ⟨m, hm⟩ := h2] <;>
        obtain ⟨n, hn⟩ := hrel <;>
        [exact ⟨m - n, by omega⟩; exact ⟨m + n, by omega⟩]
  have htoBool_bij : Function.Bijective toBool := by
    constructor
    · intro q₁ q₂ h
      induction q₁ using Quotient.inductionOn' with | h a =>
      induction q₂ using Quotient.inductionOn' with | h b =>
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply, hK_iff, hnrdLog_mul, hnrdLog_inv]
      have h' : ¬ Even (nrdLog a) ↔ ¬ Even (nrdLog b) := by
        simpa [toBool] using h
      rcases Int.even_or_odd (nrdLog a) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hb : Even (nrdLog b) := not_not.mp fun hnb => h'.mpr hnb ⟨m, hm⟩
        obtain ⟨n, hn⟩ := hb
        exact ⟨n - m, by omega⟩
      · have hna : ¬ Even (nrdLog a) := by rintro ⟨k, hk⟩; omega
        have hnb : ¬ Even (nrdLog b) := h'.mp hna
        have hbo : Odd (nrdLog b) := Int.not_even_iff_odd.mp hnb
        obtain ⟨n, hn⟩ := hbo
        exact ⟨n - m, by omega⟩
    · rintro (_ | _)
      · refine ⟨QuotientGroup.mk 1, ?_⟩
        simp [toBool, show nrdLog 1 = 0 from by rw [← WithZero.exp_inj, ← hnrdLog_val]; simp]
      · refine ⟨QuotientGroup.mk piU, ?_⟩
        simp [toBool, hpiU_log]
  let e : (D.atFinPlace v₀)ˣ ⧸ K_div ≃ Bool := Equiv.ofBijective toBool htoBool_bij
  have hcoset (q : (D.atFinPlace v₀)ˣ ⧸ K_div) (rep : (D.atFinPlace v₀)ˣ)
      (hrep : (QuotientGroup.mk rep : (D.atFinPlace v₀)ˣ ⧸ K_div) = q) :
      f_Div (q.out⁻¹ * δ * q.out) = f_Div (rep⁻¹ * δ * rep) := by
    have hk_eq : (rep⁻¹ * q.out) ∈ K_div := by
      apply QuotientGroup.eq.mp
      rw [QuotientGroup.out_eq' q, hrep]
    have hconj : q.out⁻¹ * δ * q.out = (rep⁻¹ * q.out)⁻¹ * (rep⁻¹ * δ * rep) * (rep⁻¹ * q.out) := by group
    rw [hconj]
    exact localDivDepth0TestFn_conj_K_div D 𝒪 hmax v₀ hram e_res θ hk_eq _
  have h_e1 : e (QuotientGroup.mk 1) = false := by
    simp [e, toBool, show nrdLog 1 = 0 from by rw [← WithZero.exp_inj, ← hnrdLog_val]; simp]
  have h_epi : e (QuotientGroup.mk piU) = true := by
    simp [e, toBool, hpiU_log]
  have he_symm_false : (QuotientGroup.mk 1 : (D.atFinPlace v₀)ˣ ⧸ K_div) = e.symm false :=
    e.injective (by rw [e.apply_symm_apply, h_e1])
  have he_symm_true : (QuotientGroup.mk piU : (D.atFinPlace v₀)ˣ ⧸ K_div) = e.symm true :=
    e.injective (by rw [e.apply_symm_apply, h_epi])
  change (∑' q : (D.atFinPlace v₀)ˣ ⧸ K_div, f_Div (q.out⁻¹ * δ * q.out)) = _
  rw [← Equiv.tsum_eq e.symm, tsum_bool, hcoset (e.symm false) 1 he_symm_false,
    hcoset (e.symm true) piU he_symm_true, inv_one, one_mul, mul_one]
  by_cases hδ : δ ∈ O_D
  · rw [dite_eq_left_of_eq_true (eq_true hδ)]
    have hpi_δ : piU⁻¹ * δ * piU ∈ O_D := by
      rw [hO_iff, hnrdLog_mul, hnrdLog_mul, hnrdLog_inv, (hO_iff δ).mp hδ]; omega
    let xS : divMaxOrderSubring D v₀ hram := ⟨δ.1, hS ▸ hδ.1⟩
    let xinvS : divMaxOrderSubring D v₀ hram := ⟨δ.inv, hS ▸ hδ.2⟩
    let pxS : divMaxOrderSubring D v₀ hram := ⟨(piU⁻¹ * δ * piU).1, hS ▸ hpi_δ.1⟩
    let pxinvS : divMaxOrderSubring D v₀ hram := ⟨(piU⁻¹ * δ * piU).inv, hS ▸ hpi_δ.2⟩
    have hf_δ : f_Div δ = ((θ (Units.map e_res.toMonoidHom ⟨divResQuotRingHom D v₀ hram xS,
        divResQuotRingHom D v₀ hram xinvS,
        by rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext δ.val_inv),
        by rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext δ.inv_val)⟩))⁻¹ : ℂ) := by
      simp only [f_Div, localDivDepth0TestFn, show δ ∈ divOrderUnits D 𝒪 v₀ from hδ, ↓reduceDIte]; rfl
    have hf_piδ : f_Div (piU⁻¹ * δ * piU) =
        ((θ (Units.map e_res.toMonoidHom ⟨divResQuotRingHom D v₀ hram pxS,
          divResQuotRingHom D v₀ hram pxinvS,
          by rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext (piU⁻¹ * δ * piU).val_inv),
          by rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext (piU⁻¹ * δ * piU).inv_val)⟩))⁻¹ : ℂ) := by
      simp only [f_Div, localDivDepth0TestFn, show piU⁻¹ * δ * piU ∈ divOrderUnits D 𝒪 v₀ from hpi_δ, ↓reduceDIte]; rfl
    have hconj_res : divResQuotRingHom D v₀ hram pxS = (divResQuotRingHom D v₀ hram xS) ^ v₀.q :=
      div_conj_pi_residue D v₀ hram hPi_val xS
    have hpu : (Units.map e_res.toMonoidHom ⟨divResQuotRingHom D v₀ hram pxS,
        divResQuotRingHom D v₀ hram pxinvS,
        by rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext (piU⁻¹ * δ * piU).val_inv),
        by rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext (piU⁻¹ * δ * piU).inv_val)⟩ : K₂ˣ) =
        (Units.map e_res.toMonoidHom ⟨divResQuotRingHom D v₀ hram xS,
          divResQuotRingHom D v₀ hram xinvS,
          by rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext δ.val_inv),
          by rw [← map_mul]; exact congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext δ.inv_val)⟩) ^ v₀.q := by
      apply Units.ext
      change e_res (divResQuotRingHom D v₀ hram pxS) =
        (e_res (divResQuotRingHom D v₀ hram xS)) ^ v₀.q
      rw [hconj_res, map_pow]
    rw [hf_δ, hf_piδ]
    congr 1
    exact congrArg (fun u : K₂ˣ => ((θ u)⁻¹ : ℂ)) hpu
  · rw [dite_eq_right_of_eq_false (eq_false hδ)]
    have hpi_not : piU⁻¹ * δ * piU ∉ O_D := by
      rw [hO_iff, hnrdLog_mul, hnrdLog_mul, hnrdLog_inv]
      intro h0
      apply hδ
      rw [hO_iff]; omega
    have h0_1 : f_Div δ = 0 := by
      simp only [f_Div, localDivDepth0TestFn]
      split_ifs with h
      · exact absurd h hδ
      · rfl
    have h0_2 : f_Div (piU⁻¹ * δ * piU) = 0 := by
      simp only [f_Div, localDivDepth0TestFn]
      split_ifs with h
      · exact absurd h hpi_not
      · rfl
    rw [h0_1, h0_2, add_zero]

omit [NumberField.IsTotallyReal F] in
lemma elliptic_quad_lower_bound (v₀ : New.FinPlace F) {t d : New.LocField v₀}
    (hell : ∀ r₁ r₂ : New.LocField v₀, ¬ (t = r₁ + r₂ ∧ d = r₁ * r₂)) :
    4 * d - t ^ 2 ≠ 0 ∧ ∀ r : New.LocField v₀, Valued.v (4 * d - t ^ 2) ≤ Valued.v (r ^ 2 + t * r + d) := by
  let K := New.LocField v₀
  have hdisc_ne : 4 * d - t ^ 2 ≠ 0 := by
    intro h0
    apply hell (t / 2) (t / 2)
    constructor
    · field_simp [two_ne_zero]; ring
    · have hd4 : 4 * d = t ^ 2 := sub_eq_zero.mp h0
      field_simp [two_ne_zero]; linear_combination hd4
  refine ⟨hdisc_ne, fun r => ?_⟩
  by_contra! hlt
  let s : K := 2 * r + t
  have h4q : 4 * (r ^ 2 + t * r + d) = s ^ 2 + (4 * d - t ^ 2) := by dsimp [s]; ring
  have hv4 : Valued.v (4 : K) ≤ 1 := by
    rw [show (4 : K) = 1 + 1 + 1 + 1 by norm_num]
    exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans
      (max_le ((Valuation.map_add _ _ _).trans (max_le (by simp) (by simp))) (by simp))) (by simp))
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, zero_pow two_ne_zero, zero_add] at h4q
    have hle : Valued.v (4 * d - t ^ 2) ≤ Valued.v (r ^ 2 + t * r + d) := by
      rw [← h4q, map_mul]
      exact mul_le_of_le_one_left zero_le hv4
    exact (not_le_of_gt hlt) hle
  have hv4q_lt : Valued.v (4 * (r ^ 2 + t * r + d)) < Valued.v (4 * d - t ^ 2) := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hv4) hlt
  have hvs2 : Valued.v (s ^ 2) = Valued.v (4 * d - t ^ 2) := by
    have hs2_eq : s ^ 2 = 4 * (r ^ 2 + t * r + d) - (4 * d - t ^ 2) := by linear_combination h4q
    rw [hs2_eq]
    have h1 : Valued.v (4 * (r ^ 2 + t * r + d) - (4 * d - t ^ 2)) ≤ Valued.v (4 * d - t ^ 2) :=
      (Valuation.map_sub _ _ _).trans (max_le hv4q_lt.le le_rfl)
    refine le_antisymm h1 ?_
    by_contra! hlt2
    have heq : 4 * d - t ^ 2 = 4 * (r ^ 2 + t * r + d) - (4 * (r ^ 2 + t * r + d) - (4 * d - t ^ 2)) := by ring
    have hcontra : Valued.v (4 * d - t ^ 2) < Valued.v (4 * d - t ^ 2) := by
      nth_rw 1 [heq]
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt hv4q_lt hlt2)
    exact lt_irrefl _ hcontra
  let c : K := (r ^ 2 + t * r + d) / s ^ 2
  have hc_lt : Valued.v c < 1 := by
    rw [map_div₀, hvs2, div_lt_one₀ (pos_iff_ne_zero.mpr (mt Valued.v.zero_iff.mp hdisc_ne))]
    exact hlt
  obtain ⟨x, _, hx_eq⟩ := hensel_quad_unit v₀ c hc_lt
  have h14c : (2 * x - 1) ^ 2 = -(4 * d - t ^ 2) / s ^ 2 := by
    have hx4 : (2 * x - 1) ^ 2 = 1 - 4 * c := by linear_combination 4 * hx_eq
    rw [hx4]
    dsimp [c]
    field_simp [hs_ne]
    linear_combination h4q
  have hsq_eq : ((2 * x - 1) * s) ^ 2 = t ^ 2 - 4 * d := by
    calc ((2 * x - 1) * s) ^ 2 = (2 * x - 1) ^ 2 * s ^ 2 := by ring
      _ = (-(4 * d - t ^ 2) / s ^ 2) * s ^ 2 := by rw [h14c]
      _ = -(4 * d - t ^ 2) := div_mul_cancel₀ _ (pow_ne_zero 2 hs_ne)
      _ = t ^ 2 - 4 * d := by ring
  let r₁ : K := (t + (2 * x - 1) * s) / 2
  let r₂ : K := (t - (2 * x - 1) * s) / 2
  apply hell r₁ r₂
  refine ⟨by dsimp [r₁, r₂]; field_simp [two_ne_zero]; ring, ?_⟩
  dsimp [r₁, r₂]
  field_simp [two_ne_zero]
  linear_combination hsq_eq

omit [NumberField.IsTotallyReal F] in
def locFieldPowSubgroup (v₀ : New.FinPlace F) (m : ℤ) : AddSubgroup (New.LocField v₀) where
  carrier := {z | Valued.v z ≤ WithZero.exp (-m)}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change Valued.v (a + b) ≤ WithZero.exp (-m)
    exact (Valuation.map_add _ _ _).trans (max_le ha hb)
  neg_mem' {a} ha := by
    change Valued.v (-a) ≤ WithZero.exp (-m)
    rwa [Valuation.map_neg]

end EllMatch

end Lib.HilbertGalois.LCO
