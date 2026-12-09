module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP16
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP13
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section DivAlgLocalOrder

omit [IsTotallyReal F] in
lemma fDiv_cent (D : QuatAlg F) (𝒪 : D.QuatOrder) (hmax : D.IsMaximalOrder 𝒪)
    (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    (m : ℕ) (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (b_D : maxLocalOrder D v₀ hram) (hb_trd : quatTrd b_D.1 = 1)
    (z : (New.LocInt v₀)ˣ) (x : (D.atFinPlace v₀)ˣ) :
    fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd (scalarDivMap D v₀ z * x) =
      ((ω z)⁻¹ : ℂ) * fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd x := by
  have hz_mem : scalarDivMap D v₀ z ∈ H_Div D 𝒪 v₀ m := Subgroup.mem_sup_left ⟨z, rfl⟩
  have hψ_z : psiDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd ⟨scalarDivMap D v₀ z, hz_mem⟩ = ω z := by
    have h1 : (⟨scalarDivMap D v₀ z, hz_mem⟩ : H_Div D 𝒪 v₀ m) =
        ⟨scalarDivMap D v₀ z * (1 : divCongruence D 𝒪 v₀ (m - 1)).1,
          (H_Div D 𝒪 v₀ m).mul_mem hz_mem (Subgroup.mem_sup_right (divCongruence D 𝒪 v₀ (m - 1)).one_mem)⟩ :=
      Subtype.ext (mul_one (scalarDivMap D v₀ z)).symm
    rw [h1, psiDiv_apply]
    have hy1 : (congDivVal D 𝒪 hmax v₀ hram m hm 1).1 = 0 := by simp [congDivVal]
    have hres0 : (⟨quatTrd (b_D.1 * (congDivVal D 𝒪 hmax v₀ hram m hm 1).1),
        New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
          ((maxLocalOrder D v₀ hram).mul_mem b_D.2 (congDivVal D 𝒪 hmax v₀ hram m hm 1).2))⟩ : New.LocInt v₀) = 0 :=
      Subtype.ext (show quatTrd (b_D.1 * (congDivVal D 𝒪 hmax v₀ hram m hm 1).1) = 0 by
        rw [hy1, mul_zero, map_zero])
    rw [hres0, map_zero, map_zero, toMul_zero, mul_one]
  by_cases hx : x ∈ H_Div D 𝒪 v₀ m
  · have hzx : scalarDivMap D v₀ z * x ∈ H_Div D 𝒪 v₀ m := (H_Div D 𝒪 v₀ m).mul_mem hz_mem hx
    simp only [fDiv, hzx, hx, ↓reduceDIte]
    have hm_eq : (⟨scalarDivMap D v₀ z * x, hzx⟩ : H_Div D 𝒪 v₀ m) = ⟨scalarDivMap D v₀ z, hz_mem⟩ * ⟨x, hx⟩ := rfl
    rw [hm_eq, map_mul, hψ_z, mul_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    push_cast; ring
  · have hzx : scalarDivMap D v₀ z * x ∉ H_Div D 𝒪 v₀ m := fun h ↦ hx <| by
      simpa using (H_Div D 𝒪 v₀ m).mul_mem ((H_Div D 𝒪 v₀ m).inv_mem hz_mem) h
    simp only [fDiv, hzx, hx, ↓reduceDIte, mul_zero]

omit [IsTotallyReal F] in
lemma localDivTreeOrbitalFn_eq (D : QuatAlg F) (𝒪 : D.QuatOrder) (hmax : D.IsMaximalOrder 𝒪)
    (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    (m : ℕ) (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (b_D : maxLocalOrder D v₀ hram) (hb_trd : quatTrd b_D.1 = 1)
    (πD : maxLocalOrder D v₀ hram) (hπD : Valued.v (quatNrd πD.1) = WithZero.exp (-1 : ℤ))
    (δ : (D.atFinPlace v₀)ˣ) :
    let πD_u : (D.atFinPlace v₀)ˣ :=
      ⟨πD.1, quatInv πD.1, quat_mul_inv D v₀ hram (fun h0 ↦ WithZero.exp_ne_zero (hπD.symm.trans (by simp [h0]))),
        quat_inv_mul D v₀ hram (fun h0 ↦ WithZero.exp_ne_zero (hπD.symm.trans (by simp [h0])))⟩
    localDivTreeOrbitalFn D 𝒪 v₀ (fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd) δ =
      fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd δ +
        fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd (πD_u⁻¹ * δ * πD_u) := by
  intro πD_u
  let K := New.LocField v₀
  let ϖ : K := New.uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  let K_div : Subgroup (D.atFinPlace v₀)ˣ := Subgroup.center (D.atFinPlace v₀)ˣ ⊔ divOrderUnits D 𝒪 v₀
  let f := fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd
  have hf_conj_K : ∀ k ∈ K_div, ∀ x, f (k⁻¹ * x * k) = f x := by
    intro k hk x
    have hnorm : (Subgroup.center (D.atFinPlace v₀)ˣ).Normal := Subgroup.normal_of_characteristic _
    rw [subgroup_mem_sup_of_normal _ _ hnorm] at hk
    obtain ⟨z, hz, d, hd, rfl⟩ := hk
    have hcomm : z * x = x * z := (Subgroup.mem_center_iff.mp hz x).symm
    have hconj : (z * d)⁻¹ * x * (z * d) = d⁻¹ * x * d := by
      calc (z * d)⁻¹ * x * (z * d)
          = d⁻¹ * (z⁻¹ * (x * z)) * d := by group
        _ = d⁻¹ * (z⁻¹ * (z * x)) * d := by rw [hcomm]
        _ = d⁻¹ * x * d := by group
    rw [hconj]
    exact fDiv_conj D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd hd x
  have hcenter_scalar : ∀ z ∈ Subgroup.center (D.atFinPlace v₀)ˣ, ∃ r : Kˣ,
      z.1 = algebraMap K (D.atFinPlace v₀) r.1 := by
    intro z hz
    have hcom (w : D.atFinPlace v₀) : z.1 * w = w * z.1 := by
      by_cases hw : w = 0
      · subst hw; simp
      · have hw_inv := quat_mul_inv D v₀ hram hw
        have hw_inv' := quat_inv_mul D v₀ hram hw
        let wu : (D.atFinPlace v₀)ˣ := ⟨w, quatInv w, hw_inv, hw_inv'⟩
        exact congrArg Units.val (Subgroup.mem_center_iff.mp hz wu).symm
    have hi := sub_eq_zero.mpr (hcom ⟨0, 1, 0, 0⟩)
    have hj := sub_eq_zero.mpr (hcom ⟨0, 0, 1, 0⟩)
    have himJ : z.1.imJ = 0 := by
      have h := congrArg QuaternionAlgebra.imK hi; simp at h
      have hmul : (2 : K) * z.1.imJ = 0 := by linear_combination -h
      exact (mul_eq_zero.mp hmul).resolve_left two_ne_zero
    have himK : z.1.imK = 0 := by
      have h := congrArg QuaternionAlgebra.imJ hi; simp at h
      have ha : algebraMap F K D.a ≠ 0 := (map_ne_zero _).mpr D.ha
      exact (mul_eq_zero.mp (show 2 * algebraMap F K D.a * z.1.imK = 0 by linear_combination -h)).resolve_left
        (mul_ne_zero two_ne_zero ha)
    have himI : z.1.imI = 0 := by
      have h := congrArg QuaternionAlgebra.imK hj; simp at h; exact h
    have hr_eq : algebraMap K (D.atFinPlace v₀) z.1.re = ⟨z.1.re, 0, 0, 0⟩ := rfl
    have hz_ne : z.1.re ≠ 0 := fun h0 ↦ z.ne_zero (QuaternionAlgebra.ext h0 himI himJ himK)
    refine ⟨Units.mk0 z.1.re hz_ne, ?_⟩
    change z.1 = algebraMap K (D.atFinPlace v₀) z.1.re
    rw [hr_eq]
    exact QuaternionAlgebra.ext rfl himI himJ himK
  have hπ_notin : πD_u ∉ K_div := by
    intro hmem
    have hnorm : (Subgroup.center (D.atFinPlace v₀)ˣ).Normal := Subgroup.normal_of_characteristic _
    rw [subgroup_mem_sup_of_normal _ _ hnorm] at hmem
    obtain ⟨z, hz, d, hd, hzd⟩ := hmem
    obtain ⟨r, hr⟩ := hcenter_scalar z hz
    have hd1 : Valued.v (quatNrd d.1) = 1 :=
      (divOrderUnits_mem_iff_maxLocalOrder D 𝒪 hmax v₀ hram d).mp hd
    have hval := congrArg (fun u : (D.atFinPlace v₀)ˣ ↦ Valued.v (quatNrd u.1)) hzd
    change Valued.v (quatNrd πD_u.1) = Valued.v (quatNrd (z.1 * d.1)) at hval
    rw [map_mul, map_mul, hr, quatNrd_algebraMap, map_pow, hd1, mul_one] at hval
    have hne0 : Valued.v r.1 ≠ 0 := Valued.v.zero_iff.not.mpr r.ne_zero
    obtain ⟨kr, hkr⟩ := WithZero.ne_zero_iff_exists.mp hne0
    rw [show Valued.v (quatNrd πD_u.1) = WithZero.exp (-1 : ℤ) from hπD, ← hkr,
      ← WithZero.coe_pow, WithZero.exp, WithZero.coe_inj] at hval
    have h2 : 2 * Multiplicative.toAdd kr = (-1 : ℤ) := by
      have := congrArg Multiplicative.toAdd hval
      simpa [toAdd_pow, nsmul_eq_mul] using this.symm
    omega
  have hcoset (g : (D.atFinPlace v₀)ˣ) : (⟦g⟧ : (D.atFinPlace v₀)ˣ ⧸ K_div) = ⟦1⟧ ∨
      (⟦g⟧ : (D.atFinPlace v₀)ˣ ⧸ K_div) = ⟦πD_u⟧ := by
    have hne0 : Valued.v (quatNrd g.1) ≠ 0 :=
      Valued.v.zero_iff.not.mpr (quatNrd_ne_zero_of_ne_zero D v₀ hram g.ne_zero)
    obtain ⟨kg, hkg⟩ := WithZero.ne_zero_iff_exists.mp hne0
    let k : ℤ := Multiplicative.toAdd kg
    have hk_exp : Valued.v (quatNrd g.1) = WithZero.exp k := hkg.symm
    let q : ℤ := if k % 2 = 0 then -(k / 2) else -((k + 1) / 2)
    let z : (D.atFinPlace v₀)ˣ :=
      ⟨algebraMap K (D.atFinPlace v₀) (ϖ ^ q), algebraMap K (D.atFinPlace v₀) (ϖ ^ (-q)),
        by rw [← map_mul, ← zpow_add₀ hϖ_ne, add_neg_cancel, zpow_zero, map_one],
        by rw [← map_mul, ← zpow_add₀ hϖ_ne, neg_add_cancel, zpow_zero, map_one]⟩
    have hz_cent : z ∈ K_div := Subgroup.mem_sup_left (Subgroup.mem_center_iff.mpr fun w ↦ by
      apply Units.ext; change w.1 * algebraMap K (D.atFinPlace v₀) (ϖ ^ q) =
        algebraMap K (D.atFinPlace v₀) (ϖ ^ q) * w.1; exact (Algebra.commutes _ _).symm)
    have hzi : (z⁻¹ : (D.atFinPlace v₀)ˣ).1 = z.inv := rfl
    have hpi : (πD_u⁻¹ : (D.atFinPlace v₀)ˣ).1 = πD_u.inv := rfl
    by_cases heven : k % 2 = 0
    · left
      have hq : q = -(k / 2) := by simp [q, heven]
      have hd : z⁻¹ * g ∈ divOrderUnits D 𝒪 v₀ := by
        rw [divOrderUnits_mem_iff_maxLocalOrder D 𝒪 hmax v₀ hram]
        rw [Units.val_mul, hzi, map_mul, map_mul]
        have hz_nrd : Valued.v (quatNrd z.inv) = WithZero.exp (2 * q) := by
          change Valued.v (quatNrd (algebraMap K (D.atFinPlace v₀) (ϖ ^ (-q)))) = _
          rw [quatNrd_algebraMap, map_pow, v_varpi_zpow, ← WithZero.exp_nsmul, nsmul_eq_mul]
          congr 1; omega
        rw [hz_nrd, hk_exp, ← WithZero.exp_add]; simp [show 2 * q + k = 0 by omega]
      have hg_in : g ∈ K_div := by
        have := K_div.mul_mem hz_cent (Subgroup.mem_sup_right hd)
        simpa [mul_assoc] using this
      exact QuotientGroup.eq.mpr (by simpa using K_div.inv_mem hg_in)
    · right
      have hq : q = -((k + 1) / 2) := by simp [q, heven]
      have hd : z⁻¹ * g * πD_u⁻¹ ∈ divOrderUnits D 𝒪 v₀ := by
        rw [divOrderUnits_mem_iff_maxLocalOrder D 𝒪 hmax v₀ hram]
        rw [Units.val_mul, Units.val_mul, hzi, hpi, map_mul, map_mul, map_mul, map_mul]
        have hz_nrd : Valued.v (quatNrd z.inv) = WithZero.exp (2 * q) := by
          change Valued.v (quatNrd (algebraMap K (D.atFinPlace v₀) (ϖ ^ (-q)))) = _
          rw [quatNrd_algebraMap, map_pow, v_varpi_zpow, ← WithZero.exp_nsmul, nsmul_eq_mul]
          congr 1; omega
        have hπ_inv : Valued.v (quatNrd πD_u.inv) = WithZero.exp (1 : ℤ) := by
          have hm : Valued.v (quatNrd πD_u.1) * Valued.v (quatNrd πD_u.inv) = 1 := by
            rw [← map_mul, ← map_mul, πD_u.val_inv, map_one, map_one]
          rw [show Valued.v (quatNrd πD_u.1) = WithZero.exp (-1 : ℤ) from hπD] at hm
          have heq := eq_inv_of_mul_eq_one_right hm
          rwa [← WithZero.exp_neg, neg_neg] at heq
        rw [hz_nrd, hk_exp, hπ_inv, ← WithZero.exp_add, ← WithZero.exp_add]
        simp [show 2 * q + k + 1 = 0 by omega]
      have hconj_d : πD_u⁻¹ * (z⁻¹ * g * πD_u⁻¹) * πD_u ∈ divOrderUnits D 𝒪 v₀ := by
        rw [divOrderUnits_mem_iff_maxLocalOrder D 𝒪 hmax v₀ hram]
        have hπ_inv : Valued.v (quatNrd πD_u.inv) = WithZero.exp (1 : ℤ) := by
          have hm : Valued.v (quatNrd πD_u.1) * Valued.v (quatNrd πD_u.inv) = 1 := by
            rw [← map_mul, ← map_mul, πD_u.val_inv, map_one, map_one]
          rw [show Valued.v (quatNrd πD_u.1) = WithZero.exp (-1 : ℤ) from hπD] at hm
          have heq := eq_inv_of_mul_eq_one_right hm
          rwa [← WithZero.exp_neg, neg_neg] at heq
        have hd1 : Valued.v (quatNrd (z⁻¹ * g * πD_u⁻¹).1) = 1 :=
          (divOrderUnits_mem_iff_maxLocalOrder D 𝒪 hmax v₀ hram _).mp hd
        rw [Units.val_mul, Units.val_mul, hpi, map_mul, map_mul,
          map_mul, map_mul, hπ_inv, hd1, show Valued.v (quatNrd πD_u.1) = WithZero.exp (-1 : ℤ) from hπD,
          mul_one, ← WithZero.exp_add]
        simp
      have hz_inv_eq : πD_u⁻¹ * z⁻¹ = z⁻¹ * πD_u⁻¹ := by
        have hc : z * πD_u = πD_u * z := by
          apply Units.ext
          change algebraMap K (D.atFinPlace v₀) (ϖ ^ q) * πD_u.1 =
            πD_u.1 * algebraMap K (D.atFinPlace v₀) (ϖ ^ q)
          exact Algebra.commutes _ _
        calc πD_u⁻¹ * z⁻¹ = (z * πD_u)⁻¹ := (_root_.mul_inv_rev z πD_u).symm
          _ = (πD_u * z)⁻¹ := by rw [hc]
          _ = z⁻¹ * πD_u⁻¹ := _root_.mul_inv_rev πD_u z
      have h_pg : πD_u⁻¹ * g ∈ K_div := by
        have h_in : z * (πD_u⁻¹ * (z⁻¹ * g * πD_u⁻¹) * πD_u) ∈ K_div :=
          K_div.mul_mem hz_cent (Subgroup.mem_sup_right hconj_d)
        have h_eq : z * (πD_u⁻¹ * (z⁻¹ * g * πD_u⁻¹) * πD_u) = πD_u⁻¹ * g := by
          calc z * (πD_u⁻¹ * (z⁻¹ * g * πD_u⁻¹) * πD_u)
              = z * ((πD_u⁻¹ * z⁻¹) * g * (πD_u⁻¹ * πD_u)) := by group
            _ = z * ((z⁻¹ * πD_u⁻¹) * g * 1) := by rw [hz_inv_eq, inv_mul_cancel]
            _ = πD_u⁻¹ * g := by group
        exact h_eq ▸ h_in
      exact QuotientGroup.eq.mpr (by simpa [_root_.mul_inv_rev] using K_div.inv_mem h_pg)
  let b : Bool → ((D.atFinPlace v₀)ˣ ⧸ K_div) := fun x ↦ bif x then ⟦πD_u⟧ else ⟦1⟧
  have hb_bij : Function.Bijective b := by
    refine ⟨fun x y h ↦ ?_, fun q ↦ ?_⟩
    · cases x <;> cases y <;> dsimp [b] at h ⊢
      · exact absurd (QuotientGroup.eq.mp h.symm |> fun hm ↦ by simpa using hm) hπ_notin
      · exact absurd (QuotientGroup.eq.mp h |> fun hm ↦ by simpa using hm) hπ_notin
    · induction q using Quotient.inductionOn' with | _ g =>
      rcases hcoset g with h1 | h2
      · exact ⟨false, h1.symm⟩
      · exact ⟨true, h2.symm⟩
  let _ : Fintype ((D.atFinPlace v₀)ˣ ⧸ K_div) := Fintype.ofEquiv Bool (Equiv.ofBijective b hb_bij)
  let e := (Equiv.ofBijective b hb_bij).symm
  rw [localDivTreeOrbitalFn, tsum_fintype]
  change (∑ q : (D.atFinPlace v₀)ˣ ⧸ K_div, f (q.out⁻¹ * δ * q.out)) = f δ + f (πD_u⁻¹ * δ * πD_u)
  rw [Fintype.sum_equiv e (fun q ↦ f (q.out⁻¹ * δ * q.out))
    (fun x : Bool ↦ f (((e.symm x).out)⁻¹ * δ * (e.symm x).out))
    (fun q ↦ by simp [Equiv.symm_apply_apply]), Fintype.sum_bool]
  have hf_triv : f (((e.symm false).out)⁻¹ * δ * (e.symm false).out) = f δ := by
    have hq : (e.symm false : (D.atFinPlace v₀)ˣ ⧸ K_div) = ⟦1⟧ := rfl
    have hmem : ((e.symm false).out)⁻¹ ∈ K_div := by
      have : (⟦(e.symm false).out⟧ : (D.atFinPlace v₀)ˣ ⧸ K_div) = ⟦1⟧ :=
        (Quotient.out_eq _).trans hq
      simpa using QuotientGroup.eq.mp this.symm
    have hmem' : (e.symm false).out ∈ K_div := by simpa using K_div.inv_mem hmem
    exact hf_conj_K _ hmem' δ
  have hf_pi : f (((e.symm true).out)⁻¹ * δ * (e.symm true).out) = f (πD_u⁻¹ * δ * πD_u) := by
    have hq : (e.symm true : (D.atFinPlace v₀)ˣ ⧸ K_div) = ⟦πD_u⟧ := rfl
    have hk : ((e.symm true).out)⁻¹ * πD_u ∈ K_div := by
      have : (⟦(e.symm true).out⟧ : (D.atFinPlace v₀)ˣ ⧸ K_div) = ⟦πD_u⟧ :=
        (Quotient.out_eq _).trans hq
      exact QuotientGroup.eq.mp this
    let k := ((e.symm true).out)⁻¹ * πD_u
    have hk_eq : (e.symm true).out = πD_u * k⁻¹ := by dsimp [k]; group
    rw [hk_eq]
    have hconj_eq : (πD_u * k⁻¹)⁻¹ * δ * (πD_u * k⁻¹) = k * (πD_u⁻¹ * δ * πD_u) * k⁻¹ := by group
    rw [hconj_eq]
    simpa using hf_conj_K k⁻¹ (K_div.inv_mem hk) (πD_u⁻¹ * δ * πD_u)
  rw [hf_triv, hf_pi, add_comm]

end DivAlgLocalOrder

section OrbitalMatching

abbrev K_tree (v₀ : New.FinPlace F) : Subgroup (GL (Fin 2) (New.LocField v₀)) :=
  Subgroup.center (GL (Fin 2) (New.LocField v₀)) ⊔ New.localIntGL (Fin 2) v₀

omit [IsTotallyReal F] in
lemma gl_mk''_val {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K)
    (h : IsUnit M.det) : (Matrix.GeneralLinearGroup.mk'' M h).1 = M := rfl

omit [IsTotallyReal F] in
lemma mat_fin2_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> assumption

omit [IsTotallyReal F] in
lemma gl2_center_iff {K : Type*} [Field K] (z : GL (Fin 2) K) :
    z ∈ Subgroup.center (GL (Fin 2) K) ↔
      ∃ c : Kˣ, z = Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
  constructor
  · intro hz
    let e01 : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![(1 : K), 1; 0, 1]
      (by simp [Matrix.det_fin_two])
    let e10 : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![(1 : K), 0; 1, 1]
      (by simp [Matrix.det_fin_two])
    have hc1 := congrArg Units.val (Subgroup.mem_center_iff.mp hz e01)
    have hc2 := congrArg Units.val (Subgroup.mem_center_iff.mp hz e10)
    rw [Units.val_mul, Units.val_mul] at hc1 hc2
    have h01 : z.1 0 1 = 0 := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 0) hc2
      simp only [e10, gl_mk''_val, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul, zero_mul, mul_one, add_zero] at h
      linear_combination -h
    have h10 : z.1 1 0 = 0 := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 1) hc1
      simp only [e01, gl_mk''_val, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul, zero_mul, mul_one, zero_add] at h
      linear_combination -h
    have hdiag : z.1 0 0 = z.1 1 1 := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 1) hc1
      simp only [e01, gl_mk''_val, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul, mul_one] at h
      linear_combination -h
    have hdet : (z.det : K) = z.1 0 0 * z.1 1 1 - z.1 0 1 * z.1 1 0 :=
      Matrix.det_fin_two z.1
    have hc0 : z.1 0 0 ≠ 0 := fun h0 ↦ z.det.ne_zero (by
      rw [hdet, h0, zero_mul, h01, zero_mul, sub_zero])
    refine ⟨Units.mk0 (z.1 0 0) hc0, Units.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.scalar, h01, h10, hdiag]
  · rintro ⟨c, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro g
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.GeneralLinearGroup.scalar] <;> ring

omit [IsTotallyReal F] in
lemma scalar_gl_mul_eq {K : Type*} [CommRing K] (c : Kˣ) (g : GL (Fin 2) K) :
    (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g).1 = c.1 • g.1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.scalar]

omit [IsTotallyReal F] in
lemma K_tree_mem_iff (v₀ : New.FinPlace F) (g : GL (Fin 2) (New.LocField v₀)) :
    g ∈ K_tree v₀ ↔
      ∃ c : (New.LocField v₀)ˣ, Matrix.GeneralLinearGroup.scalar (Fin 2) c * g ∈
        New.localIntGL (Fin 2) v₀ := by
  have hnorm : (Subgroup.center (GL (Fin 2) (New.LocField v₀))).Normal :=
    Subgroup.normal_of_characteristic _
  rw [subgroup_mem_sup_of_normal _ _ hnorm]
  constructor
  · rintro ⟨z, hz, k, hk, rfl⟩
    obtain ⟨c, rfl⟩ := (gl2_center_iff z).mp hz
    refine ⟨c⁻¹, ?_⟩
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  · rintro ⟨c, hc⟩
    refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹,
      (gl2_center_iff _).mpr ⟨c⁻¹, rfl⟩,
      Matrix.GeneralLinearGroup.scalar (Fin 2) c * g, hc, ?_⟩
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

omit [IsTotallyReal F] in
lemma fGL2_conj_K_tree (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)] (m : ℕ)
    (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (c₀ : New.ResField v₀) {k : GL (Fin 2) (New.LocField v₀)} (hk : k ∈ K_tree v₀)
    (g : GL (Fin 2) (New.LocField v₀)) :
    fGL2 v₀ m hm ω u hu c₀ (k⁻¹ * g * k) = fGL2 v₀ m hm ω u hu c₀ g := by
  have hnorm : (Subgroup.center (GL (Fin 2) (New.LocField v₀))).Normal :=
    Subgroup.normal_of_characteristic _
  rw [subgroup_mem_sup_of_normal _ _ hnorm] at hk
  obtain ⟨z, hz, h, hh, rfl⟩ := hk
  have hcomm : z * g = g * z := (Subgroup.mem_center_iff.mp hz g).symm
  have hconj : (z * h)⁻¹ * g * (z * h) = h⁻¹ * g * h := by
    calc (z * h)⁻¹ * g * (z * h)
        = h⁻¹ * (z⁻¹ * (g * z)) * h := by group
      _ = h⁻¹ * (z⁻¹ * (z * g)) * h := by rw [hcomm]
      _ = h⁻¹ * g * h := by group
  rw [hconj]
  exact fGL2_conj v₀ m hm ω u hu c₀ hh g

end OrbitalMatching

end Lib.HilbertGalois.LDM
