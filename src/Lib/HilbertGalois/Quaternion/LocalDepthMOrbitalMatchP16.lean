module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP15
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP12
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP13
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section DivAlgLocalOrder

def psiDiv (D : QuatAlg F) (𝒪 : D.QuatOrder) (hmax : D.IsMaximalOrder 𝒪)
    (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀) (m : ℕ) (hm : 1 ≤ m)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (b_D : maxLocalOrder D v₀ hram) (hb_trd : quatTrd b_D.1 = 1) :
    H_Div D 𝒪 v₀ m →* ℂˣ where
  toFun x :=
    let h := (H_Div_mem_iff D 𝒪 v₀ m).mp x.2
    let z := h.choose
    let k := h.choose_spec.choose
    let y := congDivVal D 𝒪 hmax v₀ hram m hm k
    ω z * (u (IsLocalRing.residue (New.LocInt v₀) ⟨quatTrd (b_D.1 * y.1),
      New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
        ((maxLocalOrder D v₀ hram).mul_mem b_D.2 y.2))⟩)).toMul
  map_one' := by
    let h := (H_Div_mem_iff D 𝒪 v₀ m).mp (H_Div D 𝒪 v₀ m).one_mem
    have h1 : scalarDivMap D v₀ h.choose * h.choose_spec.choose.1 =
        scalarDivMap D v₀ 1 * (1 : divCongruence D 𝒪 v₀ (m - 1)).1 :=
      h.choose_spec.choose_spec.symm.trans (by rw [map_one, Subgroup.coe_one, mul_one])
    have heq := psiDiv_wellDef D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd h1
    change _ = 1
    rw [heq]
    have hy1 : (congDivVal D 𝒪 hmax v₀ hram m hm 1).1 = 0 := by simp [congDivVal]
    have hres0 : (⟨quatTrd (b_D.1 * (congDivVal D 𝒪 hmax v₀ hram m hm 1).1),
        New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
          ((maxLocalOrder D v₀ hram).mul_mem b_D.2 (congDivVal D 𝒪 hmax v₀ hram m hm 1).2))⟩ : New.LocInt v₀) = 0 :=
      Subtype.ext (show quatTrd (b_D.1 * (congDivVal D 𝒪 hmax v₀ hram m hm 1).1) = 0 by
        rw [hy1, mul_zero, map_zero])
    rw [hres0, map_zero, map_zero, map_one, toMul_zero, mul_one]
  map_mul' a b := by
    let ha := (H_Div_mem_iff D 𝒪 v₀ m).mp a.2
    let hb := (H_Div_mem_iff D 𝒪 v₀ m).mp b.2
    let hab := (H_Div_mem_iff D 𝒪 v₀ m).mp ((H_Div D 𝒪 v₀ m).mul_mem a.2 b.2)
    let z₁ := ha.choose; let k₁ := ha.choose_spec.choose
    let z₂ := hb.choose; let k₂ := hb.choose_spec.choose
    have heq_ab : scalarDivMap D v₀ hab.choose * hab.choose_spec.choose.1 =
        scalarDivMap D v₀ (z₁ * z₂) * (k₁ * k₂).1 := by
      rw [← hab.choose_spec.choose_spec, map_mul, Subgroup.coe_mul]
      have hae := ha.choose_spec.choose_spec
      have hbe := hb.choose_spec.choose_spec
      have hcomm : k₁.1 * scalarDivMap D v₀ z₂ = scalarDivMap D v₀ z₂ * k₁.1 := by
        apply Units.ext
        change k₁.1.1 * algebraMap (New.LocField v₀) (D.atFinPlace v₀) (z₂ : New.LocField v₀) =
          algebraMap (New.LocField v₀) (D.atFinPlace v₀) (z₂ : New.LocField v₀) * k₁.1.1
        exact (Algebra.commutes _ _).symm
      change a.1 * b.1 = (scalarDivMap D v₀ z₁ * scalarDivMap D v₀ z₂) * (k₁.1 * k₂.1)
      rw [hae, hbe]
      calc (scalarDivMap D v₀ z₁ * k₁.1) * (scalarDivMap D v₀ z₂ * k₂.1)
          = scalarDivMap D v₀ z₁ * (k₁.1 * scalarDivMap D v₀ z₂) * k₂.1 := by simp only [mul_assoc]
        _ = scalarDivMap D v₀ z₁ * (scalarDivMap D v₀ z₂ * k₁.1) * k₂.1 := by rw [hcomm]
        _ = (scalarDivMap D v₀ z₁ * scalarDivMap D v₀ z₂) * (k₁.1 * k₂.1) := by simp only [mul_assoc]
    have hw := psiDiv_wellDef D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd heq_ab
    change _ = _ * _
    rw [hw, ω.map_mul, psiDiv_congDivVal_mul_res D 𝒪 hmax v₀ hram m hm b_D k₁ k₂, map_add, toMul_add]
    dsimp only
    ac_rfl

omit [IsTotallyReal F] in
lemma psiDiv_apply (D : QuatAlg F) (𝒪 : D.QuatOrder) (hmax : D.IsMaximalOrder 𝒪)
    (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀) (m : ℕ) (hm : 1 ≤ m)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (b_D : maxLocalOrder D v₀ hram) (hb_trd : quatTrd b_D.1 = 1)
    (z : (New.LocInt v₀)ˣ) (k : divCongruence D 𝒪 v₀ (m - 1)) :
    psiDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd
        ⟨scalarDivMap D v₀ z * k.1, (H_Div D 𝒪 v₀ m).mul_mem (Subgroup.mem_sup_left ⟨z, rfl⟩)
          (Subgroup.mem_sup_right k.2)⟩ =
      ω z * (u (IsLocalRing.residue (New.LocInt v₀)
        ⟨quatTrd (b_D.1 * (congDivVal D 𝒪 hmax v₀ hram m hm k).1),
          New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
            ((maxLocalOrder D v₀ hram).mul_mem b_D.2 (congDivVal D 𝒪 hmax v₀ hram m hm k).2))⟩)).toMul := by
  let h := (H_Div_mem_iff D 𝒪 v₀ m).mp
    ((H_Div D 𝒪 v₀ m).mul_mem (Subgroup.mem_sup_left ⟨z, rfl⟩) (Subgroup.mem_sup_right k.2))
  exact psiDiv_wellDef D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd h.choose_spec.choose_spec.symm

omit [IsTotallyReal F] in
lemma psiDiv_triv_succ (D : QuatAlg F) (𝒪 : D.QuatOrder) (hmax : D.IsMaximalOrder 𝒪)
    (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀) (m : ℕ) (hm : 1 ≤ m)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (b_D : maxLocalOrder D v₀ hram) (hb_trd : quatTrd b_D.1 = 1)
    {k : (D.atFinPlace v₀)ˣ} (hk : k ∈ divCongruence D 𝒪 v₀ m) :
    ∃ hk' : k ∈ H_Div D 𝒪 v₀ m,
      psiDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd ⟨k, hk'⟩ = 1 := by
  let ϖ : New.LocField v₀ := New.uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  obtain ⟨y, hy, hyk⟩ := hk.2
  have hy_max : y ∈ maxLocalOrder D v₀ hram := (localOrder_eq_maxLocalOrder D 𝒪 hmax v₀ hram) ▸ hy
  have hk_m1 : k ∈ divCongruence D 𝒪 v₀ (m - 1) := by
    refine ⟨hk.1, algebraMap (New.LocField v₀) (D.atFinPlace v₀) ϖ * y, ?_, ?_⟩
    · rw [localOrder_eq_maxLocalOrder D 𝒪 hmax v₀ hram]
      have hϖ_mem : algebraMap (New.LocField v₀) (D.atFinPlace v₀) ϖ ∈ maxLocalOrder D v₀ hram := by
        change Valued.v (quatNrd (algebraMap (New.LocField v₀) (D.atFinPlace v₀) ϖ)) ≤ 1
        rw [quatNrd_algebraMap, map_pow, New.v_uniformizer]
        exact pow_le_one₀ zero_le (WithZero.exp_le_exp.mpr (by omega))
      exact (maxLocalOrder D v₀ hram).mul_mem hϖ_mem hy_max
    · rw [hyk, ← mul_assoc, ← (algebraMap (New.LocField v₀) (D.atFinPlace v₀)).map_mul,
        show (m - 1) + 1 = m by omega, ← pow_succ]
  refine ⟨Subgroup.mem_sup_right hk_m1, ?_⟩
  have h1 : (⟨k, Subgroup.mem_sup_right hk_m1⟩ : H_Div D 𝒪 v₀ m) =
      ⟨scalarDivMap D v₀ 1 * k, (H_Div D 𝒪 v₀ m).mul_mem (Subgroup.mem_sup_left ⟨1, rfl⟩)
        (Subgroup.mem_sup_right hk_m1)⟩ := Subtype.ext (by simp)
  rw [h1, psiDiv_apply D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd 1 ⟨k, hk_m1⟩, map_one, one_mul]
  let yc := congDivVal D 𝒪 hmax v₀ hram m hm ⟨k, hk_m1⟩
  have hyc_eq : yc.1 = algebraMap (New.LocField v₀) (D.atFinPlace v₀) ϖ * y := by
    dsimp [yc, congDivVal]
    rw [hyk]
    change algebraMap (New.LocField v₀) (D.atFinPlace v₀) (ϖ⁻¹ ^ m) *
        (algebraMap (New.LocField v₀) (D.atFinPlace v₀) (ϖ ^ (m + 1)) * y) =
      algebraMap (New.LocField v₀) (D.atFinPlace v₀) ϖ * y
    rw [← mul_assoc, ← (algebraMap (New.LocField v₀) (D.atFinPlace v₀)).map_mul,
      show ϖ⁻¹ ^ m * ϖ ^ (m + 1) = ϖ from by
        rw [pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hϖ_ne, one_pow, one_mul]]
  have hres0 : IsLocalRing.residue (New.LocInt v₀) ⟨quatTrd (b_D.1 * yc.1),
      New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram
        ((maxLocalOrder D v₀ hram).mul_mem b_D.2 yc.2))⟩ = 0 := by
    rw [residue_eq_zero_iff_v_lt_one]
    change Valued.v (quatTrd (b_D.1 * yc.1)) < 1
    rw [hyc_eq, ← mul_assoc, ← Algebra.commutes, mul_assoc, quatNrd_sub_algebraMap_mul,
      map_mul, New.v_uniformizer]
    have hle : Valued.v (quatTrd (b_D.1 * y)) ≤ 1 :=
      v_quatTrd_le_of_v_quatNrd_le D v₀ hram ((maxLocalOrder D v₀ hram).mul_mem b_D.2 hy_max)
    exact (mul_le_of_le_one_right zero_le hle).trans_lt (by simp)
  rw [hres0, map_zero]; simp

omit [IsTotallyReal F] in
lemma psiDiv_conj_unit (D : QuatAlg F) (𝒪 : D.QuatOrder) (hmax : D.IsMaximalOrder 𝒪)
    (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀) (m : ℕ) (hm : 1 ≤ m)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (b_D : maxLocalOrder D v₀ hram) (hb_trd : quatTrd b_D.1 = 1)
    {d : (D.atFinPlace v₀)ˣ} (hd : d ∈ divOrderUnits D 𝒪 v₀)
    {x : (D.atFinPlace v₀)ˣ} (hx : x ∈ H_Div D 𝒪 v₀ m) :
    ∃ hx' : d⁻¹ * x * d ∈ H_Div D 𝒪 v₀ m,
      psiDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd ⟨d⁻¹ * x * d, hx'⟩ =
        psiDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd ⟨x, hx⟩ := by
  let _ : Fintype (New.ResField v₀) := Fintype.ofFinite _
  let _ : Field (ResDiv D v₀ hram) := littleWedderburn (ResDiv D v₀ hram)
  have hd_loc := localOrder_eq_maxLocalOrder D 𝒪 hmax v₀ hram
  have hd_val : d.1 ∈ maxLocalOrder D v₀ hram := hd_loc ▸ hd.1
  have hd_inv : d.inv ∈ maxLocalOrder D v₀ hram := hd_loc ▸ hd.2
  obtain ⟨z, k, hxk⟩ := (H_Div_mem_iff D 𝒪 v₀ m).mp hx
  let y := congDivVal D 𝒪 hmax v₀ hram m hm k
  have hk_conj_mem : d⁻¹ * k.1 * d ∈ divCongruence D 𝒪 v₀ (m - 1) := by
    refine ⟨(divOrderUnits D 𝒪 v₀).mul_mem ((divOrderUnits D 𝒪 v₀).mul_mem
        ((divOrderUnits D 𝒪 v₀).inv_mem hd) k.2.1) hd,
      d.inv * y.1 * d.1, ?_, ?_⟩
    · rw [hd_loc]
      exact (maxLocalOrder D v₀ hram).mul_mem
        ((maxLocalOrder D v₀ hram).mul_mem hd_inv y.2) hd_val
    · change d.inv * k.1.1 * d.1 - 1 =
        algebraMap (New.LocField v₀) (D.atFinPlace v₀) ((New.uniformizer v₀ : New.LocField v₀) ^ ((m - 1) + 1)) *
          (d.inv * y.1 * d.1)
      rw [show (m - 1) + 1 = m by omega, congDivVal_eq D 𝒪 hmax v₀ hram m hm k]
      have hcomm1 : d.inv * algebraMap (New.LocField v₀) (D.atFinPlace v₀)
          ((New.uniformizer v₀ : New.LocField v₀) ^ m) =
          algebraMap (New.LocField v₀) (D.atFinPlace v₀) ((New.uniformizer v₀ : New.LocField v₀) ^ m) * d.inv :=
        (Algebra.commutes _ _).symm
      calc d.inv * (1 + algebraMap (New.LocField v₀) (D.atFinPlace v₀)
            ((New.uniformizer v₀ : New.LocField v₀) ^ m) * y.1) * d.1 - 1
          = (d.inv * d.1 - 1) + d.inv * algebraMap (New.LocField v₀) (D.atFinPlace v₀)
              ((New.uniformizer v₀ : New.LocField v₀) ^ m) * y.1 * d.1 := by noncomm_ring
        _ = (1 - 1) + algebraMap (New.LocField v₀) (D.atFinPlace v₀)
              ((New.uniformizer v₀ : New.LocField v₀) ^ m) * (d.inv * y.1 * d.1) := by
            rw [d.inv_val, hcomm1]; noncomm_ring
        _ = algebraMap (New.LocField v₀) (D.atFinPlace v₀)
              ((New.uniformizer v₀ : New.LocField v₀) ^ m) * (d.inv * y.1 * d.1) := by simp
  have hconj_eq : d⁻¹ * x * d = scalarDivMap D v₀ z * (d⁻¹ * k.1 * d) := by
    rw [hxk]
    have hcommz : d⁻¹ * scalarDivMap D v₀ z = scalarDivMap D v₀ z * d⁻¹ := by
      apply Units.ext
      change d.inv * algebraMap (New.LocField v₀) (D.atFinPlace v₀) (z : New.LocField v₀) =
        algebraMap (New.LocField v₀) (D.atFinPlace v₀) (z : New.LocField v₀) * d.inv
      exact (Algebra.commutes _ _).symm
    calc d⁻¹ * (scalarDivMap D v₀ z * k.1) * d
        = (d⁻¹ * scalarDivMap D v₀ z) * k.1 * d := by group
      _ = (scalarDivMap D v₀ z * d⁻¹) * k.1 * d := by rw [hcommz]
      _ = scalarDivMap D v₀ z * (d⁻¹ * k.1 * d) := by group
  have hx' : d⁻¹ * x * d ∈ H_Div D 𝒪 v₀ m :=
    hconj_eq ▸ (H_Div D 𝒪 v₀ m).mul_mem (Subgroup.mem_sup_left ⟨z, rfl⟩) (Subgroup.mem_sup_right hk_conj_mem)
  refine ⟨hx', ?_⟩
  have h_eq1 : (⟨d⁻¹ * x * d, hx'⟩ : H_Div D 𝒪 v₀ m) =
      ⟨scalarDivMap D v₀ z * (⟨d⁻¹ * k.1 * d, hk_conj_mem⟩ : divCongruence D 𝒪 v₀ (m - 1)).1,
        (H_Div D 𝒪 v₀ m).mul_mem (Subgroup.mem_sup_left ⟨z, rfl⟩) (Subgroup.mem_sup_right hk_conj_mem)⟩ :=
    Subtype.ext hconj_eq
  have h_eq2 : (⟨x, hx⟩ : H_Div D 𝒪 v₀ m) =
      ⟨scalarDivMap D v₀ z * k.1, (H_Div D 𝒪 v₀ m).mul_mem (Subgroup.mem_sup_left ⟨z, rfl⟩)
        (Subgroup.mem_sup_right k.2)⟩ := Subtype.ext hxk
  rw [h_eq1, h_eq2, psiDiv_apply, psiDiv_apply]
  congr 1; congr 1
  have hy'_eq : (congDivVal D 𝒪 hmax v₀ hram m hm ⟨d⁻¹ * k.1 * d, hk_conj_mem⟩).1 = d.inv * y.1 * d.1 := by
    have hϖ_m_ne : (New.uniformizer v₀ : New.LocField v₀) ^ m ≠ 0 :=
      pow_ne_zero m (Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp))
    have h1 := congDivVal_eq D 𝒪 hmax v₀ hram m hm ⟨d⁻¹ * k.1 * d, hk_conj_mem⟩
    have h2 : (⟨d⁻¹ * k.1 * d, hk_conj_mem⟩ : divCongruence D 𝒪 v₀ (m - 1)).1.1 =
        1 + algebraMap (New.LocField v₀) (D.atFinPlace v₀)
          ((New.uniformizer v₀ : New.LocField v₀) ^ m) * (d.inv * y.1 * d.1) := by
      change d.inv * k.1.1 * d.1 = _
      rw [congDivVal_eq D 𝒪 hmax v₀ hram m hm k]
      have hc : d.inv * algebraMap (New.LocField v₀) (D.atFinPlace v₀)
          ((New.uniformizer v₀ : New.LocField v₀) ^ m) =
          algebraMap (New.LocField v₀) (D.atFinPlace v₀)
            ((New.uniformizer v₀ : New.LocField v₀) ^ m) * d.inv := (Algebra.commutes _ _).symm
      calc d.inv * (1 + algebraMap (New.LocField v₀) (D.atFinPlace v₀)
            ((New.uniformizer v₀ : New.LocField v₀) ^ m) * y.1) * d.1
          = d.inv * d.1 + d.inv * algebraMap (New.LocField v₀) (D.atFinPlace v₀)
              ((New.uniformizer v₀ : New.LocField v₀) ^ m) * y.1 * d.1 := by noncomm_ring
        _ = 1 + algebraMap (New.LocField v₀) (D.atFinPlace v₀)
              ((New.uniformizer v₀ : New.LocField v₀) ^ m) * (d.inv * y.1 * d.1) := by
            rw [d.inv_val, hc]; noncomm_ring
    have h3 : algebraMap (New.LocField v₀) (D.atFinPlace v₀) ((New.uniformizer v₀ : New.LocField v₀) ^ m) *
          (congDivVal D 𝒪 hmax v₀ hram m hm ⟨d⁻¹ * k.1 * d, hk_conj_mem⟩).1 =
        algebraMap (New.LocField v₀) (D.atFinPlace v₀) ((New.uniformizer v₀ : New.LocField v₀) ^ m) *
          (d.inv * y.1 * d.1) := by
      rw [h1] at h2
      exact add_left_cancel h2
    have := congrArg (algebraMap (New.LocField v₀) (D.atFinPlace v₀)
      ((New.uniformizer v₀ : New.LocField v₀) ^ m)⁻¹ * ·) h3
    simpa only [← mul_assoc, ← (algebraMap (New.LocField v₀) (D.atFinPlace v₀)).map_mul,
      inv_mul_cancel₀ hϖ_m_ne, map_one, one_mul] using this
  have htr_comm : quatTrd (b_D.1 * (d.inv * y.1 * d.1)) =
      quatTrd ((d.1 * b_D.1 * d.inv) * y.1) := by
    rw [show b_D.1 * (d.inv * y.1 * d.1) = (b_D.1 * d.inv * y.1) * d.1 by simp only [mul_assoc],
      quatTrd_mul_comm]
    congr 1; simp only [mul_assoc]
  have hmem_dbd : d.1 * b_D.1 * d.inv ∈ maxLocalOrder D v₀ hram :=
    (maxLocalOrder D v₀ hram).mul_mem ((maxLocalOrder D v₀ hram).mul_mem hd_val b_D.2) hd_inv
  have hsub_mem : d.1 * b_D.1 * d.inv - b_D.1 ∈ maxLocalOrder D v₀ hram :=
    (maxLocalOrder D v₀ hram).sub_mem hmem_dbd b_D.2
  have hdiff_mDiv : (⟨d.1 * b_D.1 * d.inv - b_D.1, hsub_mem⟩ : maxLocalOrder D v₀ hram) ∈ mDivAdd D v₀ hram := by
    rw [← qag_eq_zero_iff (mDivAdd D v₀ hram)]
    have heq0 : (QuotientAddGroup.mk ⟨d.1 * b_D.1 * d.inv, hmem_dbd⟩ : ResDiv D v₀ hram) =
        QuotientAddGroup.mk b_D := by
      have h1 : (QuotientAddGroup.mk ⟨d.1, hd_val⟩ : ResDiv D v₀ hram) *
          QuotientAddGroup.mk b_D * QuotientAddGroup.mk ⟨d.inv, hd_inv⟩ =
          QuotientAddGroup.mk b_D * (QuotientAddGroup.mk ⟨d.1, hd_val⟩ *
            QuotientAddGroup.mk ⟨d.inv, hd_inv⟩) := by
        rw [mul_comm (QuotientAddGroup.mk ⟨d.1, hd_val⟩ : ResDiv D v₀ hram), mul_assoc]
      have h2 : (QuotientAddGroup.mk ⟨d.1, hd_val⟩ : ResDiv D v₀ hram) *
          QuotientAddGroup.mk ⟨d.inv, hd_inv⟩ = 1 := by
        change (QuotientAddGroup.mk ⟨d.1 * d.inv,
          (maxLocalOrder D v₀ hram).mul_mem hd_val hd_inv⟩ : ResDiv D v₀ hram) = 1
        exact congrArg QuotientAddGroup.mk (Subtype.ext d.val_inv)
      calc (QuotientAddGroup.mk ⟨d.1 * b_D.1 * d.inv, hmem_dbd⟩ : ResDiv D v₀ hram)
          = QuotientAddGroup.mk ⟨d.1, hd_val⟩ * QuotientAddGroup.mk b_D *
              QuotientAddGroup.mk ⟨d.inv, hd_inv⟩ := rfl
        _ = QuotientAddGroup.mk b_D * 1 := by rw [h1, h2]
        _ = QuotientAddGroup.mk b_D := mul_one _
    change (QuotientAddGroup.mk (⟨d.1 * b_D.1 * d.inv, hmem_dbd⟩ - b_D) : ResDiv D v₀ hram) = 0
    rw [QuotientAddGroup.mk_sub, heq0, sub_self]
  have herr_lt : Valued.v (quatTrd ((d.1 * b_D.1 * d.inv - b_D.1) * y.1)) < 1 := by
    refine v_quatTrd_lt_of_v_quatNrd_lt D v₀ hram ?_
    rw [map_mul, map_mul]
    exact (withZero_mul_lt_one_of_le_of_lt y.2 hdiff_mDiv).trans_eq' (mul_comm _ _)
  have htrd_diff : quatTrd ((d.1 * b_D.1 * d.inv) * y.1) - quatTrd (b_D.1 * y.1) =
      quatTrd ((d.1 * b_D.1 * d.inv - b_D.1) * y.1) := by
    rw [sub_mul, map_sub]
  congr 1
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff_v_lt_one]
  change Valued.v (quatTrd (b_D.1 * (congDivVal D 𝒪 hmax v₀ hram m hm ⟨d⁻¹ * k.1 * d, hk_conj_mem⟩).1) -
    quatTrd (b_D.1 * y.1)) < 1
  rw [hy'_eq, htr_comm, htrd_diff]
  exact herr_lt

def fDiv (D : QuatAlg F) (𝒪 : D.QuatOrder) (hmax : D.IsMaximalOrder 𝒪)
    (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    (m : ℕ) (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (b_D : maxLocalOrder D v₀ hram) (hb_trd : quatTrd b_D.1 = 1)
    (x : (D.atFinPlace v₀)ˣ) : ℂ :=
  if hx : x ∈ H_Div D 𝒪 v₀ m then
    ((v₀.q : ℂ) - 1)⁻¹ *
      (((psiDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd ⟨x, hx⟩)⁻¹ : ℂˣ) : ℂ)
  else 0

omit [IsTotallyReal F] in
lemma fDiv_supp (D : QuatAlg F) (𝒪 : D.QuatOrder) (hmax : D.IsMaximalOrder 𝒪)
    (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    (m : ℕ) (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (b_D : maxLocalOrder D v₀ hram) (hb_trd : quatTrd b_D.1 = 1)
    (x : (D.atFinPlace v₀)ˣ) (hx : fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd x ≠ 0) :
    x ∈ divOrderUnits D 𝒪 v₀ := by
  by_contra hnot
  apply hx
  dsimp only [fDiv]
  split_ifs with hm'
  · exact absurd (H_Div_le_divOrderUnits D 𝒪 v₀ m hm') hnot
  · rfl

omit [IsTotallyReal F] in
lemma fDiv_biinv (D : QuatAlg F) (𝒪 : D.QuatOrder) (hmax : D.IsMaximalOrder 𝒪)
    (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    (m : ℕ) (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (b_D : maxLocalOrder D v₀ hram) (hb_trd : quatTrd b_D.1 = 1)
    {k : (D.atFinPlace v₀)ˣ} (hk : k ∈ divCongruence D 𝒪 v₀ m) (x : (D.atFinPlace v₀)ˣ) :
    fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd (k * x) =
      fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd x ∧
    fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd (x * k) =
      fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd x := by
  obtain ⟨hk_mem, hk_triv⟩ := psiDiv_triv_succ D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd hk
  constructor
  · by_cases hx : x ∈ H_Div D 𝒪 v₀ m
    · have hkx : k * x ∈ H_Div D 𝒪 v₀ m := (H_Div D 𝒪 v₀ m).mul_mem hk_mem hx
      simp only [fDiv, hkx, hx, ↓reduceDIte]
      have hm_eq : (⟨k * x, hkx⟩ : H_Div D 𝒪 v₀ m) = ⟨k, hk_mem⟩ * ⟨x, hx⟩ := rfl
      rw [hm_eq, map_mul, hk_triv, one_mul]
    · have hkx : k * x ∉ H_Div D 𝒪 v₀ m := fun h ↦ hx <| by
        simpa using (H_Div D 𝒪 v₀ m).mul_mem ((H_Div D 𝒪 v₀ m).inv_mem hk_mem) h
      simp only [fDiv, hkx, hx, ↓reduceDIte]
  · by_cases hx : x ∈ H_Div D 𝒪 v₀ m
    · have hxk : x * k ∈ H_Div D 𝒪 v₀ m := (H_Div D 𝒪 v₀ m).mul_mem hx hk_mem
      simp only [fDiv, hxk, hx, ↓reduceDIte]
      have hm_eq : (⟨x * k, hxk⟩ : H_Div D 𝒪 v₀ m) = ⟨x, hx⟩ * ⟨k, hk_mem⟩ := rfl
      rw [hm_eq, map_mul, hk_triv, mul_one]
    · have hxk : x * k ∉ H_Div D 𝒪 v₀ m := fun h ↦ hx <| by
        simpa using (H_Div D 𝒪 v₀ m).mul_mem h ((H_Div D 𝒪 v₀ m).inv_mem hk_mem)
      simp only [fDiv, hxk, hx, ↓reduceDIte]

omit [IsTotallyReal F] in
lemma fDiv_conj (D : QuatAlg F) (𝒪 : D.QuatOrder) (hmax : D.IsMaximalOrder 𝒪)
    (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    (m : ℕ) (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (b_D : maxLocalOrder D v₀ hram) (hb_trd : quatTrd b_D.1 = 1)
    {d : (D.atFinPlace v₀)ˣ} (hd : d ∈ divOrderUnits D 𝒪 v₀) (x : (D.atFinPlace v₀)ˣ) :
    fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd (d⁻¹ * x * d) =
      fDiv D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd x := by
  by_cases hx : x ∈ H_Div D 𝒪 v₀ m
  · obtain ⟨hx', hpsi⟩ := psiDiv_conj_unit D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd hd hx
    simp only [fDiv, hx', hx, ↓reduceDIte, hpsi]
  · have hx' : d⁻¹ * x * d ∉ H_Div D 𝒪 v₀ m := fun h ↦ hx <| by
      obtain ⟨hx0, _⟩ := psiDiv_conj_unit D 𝒪 hmax v₀ hram m hm ω u hu b_D hb_trd
        ((divOrderUnits D 𝒪 v₀).inv_mem hd) h
      simpa [mul_assoc] using hx0
    simp only [fDiv, hx', hx, ↓reduceDIte]

end DivAlgLocalOrder

end Lib.HilbertGalois.LDM
