module

public import Lib.HilbertGalois.Quaternion.IndefQuatDefs
public import Lib.HilbertGalois.Quaternion.QuatToroidalCentralizer
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferAway
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferCenter
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeat
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeatOrd
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeatStab
import Lib.Speed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Neat stabilizer cardinality `quatEllStabCard = 1` for `K_indef`

Provides `quatEllStabCard_indefLevel_eq_one` for every `IsIndefElliptic D_v₀ τ₀ δ'`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem quatEllStabCard_indefLevel_eq_one
    (hF : 2 ≤ Module.finrank ℚ F) (τ₀ : InfinitePlace F) (v₀ : New.FinPlace F)
    (D_inf D_v₀ : QuatAlg F) (hcurve : D_v₀.IsIndefiniteCurveQuat τ₀)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (S : Finset (New.FinPlace F)) (K₀ : Subgroup D_inf.QuatAdelic)
    (hmax : ∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → IsMaximalCompactAt D_inf K₀ w (φ_inf w))
    (𝒪₀ : D_v₀.QuatOrder)
    (halign : ∀ (w : New.FinPlace F) (hw : w ≠ v₀) (x : D_v₀.atFinPlace w),
      x ∈ D_v₀.localOrder 𝒪₀ w ↔
        ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt w),
          M.map (algebraMap (New.LocInt w) (New.LocField w)) = φ_indef w hw x)
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀)
    {m : ℕ} (hm : quatNeatDepth v₀ ≤ m)
    {δ' : D_v₀.Carrierˣ} (hδ' : IsIndefElliptic D_v₀ τ₀ δ') (q : D_v₀.QuatAdelic) :
    quatEllStabCard D_v₀ (indefLevelSubgroup iso 𝒪₀ m) δ' q = 1 := by
  let K := indefLevelSubgroup iso 𝒪₀ m
  let S_grp := quatProjCentralizer D_v₀ K δ' ⊓ (K.map (MulAut.conj q).toMonoidHom).comap D_v₀.diagEmb
  suffices hsub : S_grp ≤ D_v₀.centerUnitsIn K by
    exact @Nat.card_unique _ ⟨1⟩ ⟨fun a b ↦ by
      induction a using Quotient.inductionOn' with | h s₁ =>
      induction b using Quotient.inductionOn' with | h s₂ =>
      exact QuotientGroup.eq.mpr (hsub (S_grp.mul_mem (S_grp.inv_mem s₁.2) s₂.2))⟩
  intro t ht
  have htc : t ∈ elemCentralizer δ' :=
    quatProjCentralizer_indefLevel_eq_elemCentralizer iso 𝒪₀ hm δ' ▸ ht.1
  obtain ⟨k, hkK, hkq⟩ := ht.2
  have hk_ord : k ∈ D_v₀.adelicOrderUnits 𝒪₀ := indefLevel_le_adelicOrderUnits iso 𝒪₀ m halign hmax hkK
  have htv₀ : D_v₀.evalAt v₀ k ∈ divCongruence D_v₀ 𝒪₀ v₀ m := hkK.2
  have hkq_eq : D_v₀.diagEmb t = q * k * q⁻¹ := hkq.symm
  have hk_eq : k = q⁻¹ * D_v₀.diagEmb t * q := by rw [hkq_eq]; group
  have hnrd_mem_LocInt (w : New.FinPlace F) :
      algebraMap F (New.LocField w) (D_v₀.nrd t.1) ∈ New.LocInt w ∧
      algebraMap F (New.LocField w) (D_v₀.nrd t.1)⁻¹ ∈ New.LocInt w := by
    have hw_k := hk_ord w
    have htrd_nrd := (localOrder_trd_nrd_mem_LocInt D_v₀ 𝒪₀ w hw_k.1).2
    have htrd_inv := (localOrder_trd_nrd_mem_LocInt D_v₀ 𝒪₀ w hw_k.2).2
    have hkw_eq : quatNrd (D_v₀.evalAt w k).1 = algebraMap F (New.LocField w) (D_v₀.nrd t.1) := by
      rw [hk_eq, map_mul, map_mul, map_inv]
      exact (quatNrd_conj_sjl D_v₀ w _ _).trans (quatNrd_evalAt_diagEmb_sjl D_v₀ w t)
    have hkw_inv : quatNrd (D_v₀.evalAt w k).inv = algebraMap F (New.LocField w) (D_v₀.nrd t.1)⁻¹ := by
      have h1 : (D_v₀.evalAt w k).1 * (D_v₀.evalAt w k).inv = 1 := (D_v₀.evalAt w k).val_inv
      have h2 : quatNrd (D_v₀.evalAt w k).1 * quatNrd (D_v₀.evalAt w k).inv = 1 := by
        rw [← quatNrd_mul_sjl, h1]; simp [quatNrd]
      rw [hkw_eq] at h2
      rw [map_inv₀]
      exact eq_inv_of_mul_eq_one_right h2
    exact ⟨hkw_eq ▸ htrd_nrd, hkw_inv ▸ htrd_inv⟩
  have hnrd_ne : D_v₀.nrd t.1 ≠ 0 := div_ring_nrd_ne_zero D_v₀ τ₀ hcurve hF t.ne_zero
  let c₀ : Fˣ := Units.mk0 (D_v₀.nrd t.1)⁻¹ (inv_ne_zero hnrd_ne)
  let u : D_v₀.Carrierˣ := t ^ 2 * D_v₀.centerUnitsHom c₀
  have hu_nrd : D_v₀.nrd u.1 = 1 := by
    change D_v₀.nrd (t ^ 2 * D_v₀.centerUnitsHom c₀).1 = 1
    rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow,
      show D_v₀.nrd (D_v₀.centerUnitsHom c₀).1 = ((D_v₀.nrd t.1)⁻¹) ^ 2 by
        dsimp [c₀]; simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq]]
    rw [← mul_pow, mul_inv_cancel₀ hnrd_ne, one_pow]
  have hu_conj_ord (j : ℕ) (w : New.FinPlace F) :
      (D_v₀.evalAt w (q⁻¹ * D_v₀.diagEmb (u ^ j) * q)).1 ∈ D_v₀.localOrder 𝒪₀ w := by
    have hc_ord : (D_v₀.evalAt w (D_v₀.diagEmb (D_v₀.centerUnitsHom c₀))).1 ∈ D_v₀.localOrder 𝒪₀ w := by
      rw [center_evalAt_scalar]
      exact Subring.subset_closure (Or.inl ⟨⟨_, (hnrd_mem_LocInt w).2⟩, rfl⟩)
    have hconj_t : (D_v₀.evalAt w (q⁻¹ * D_v₀.diagEmb t * q)).1 ∈ D_v₀.localOrder 𝒪₀ w := by
      rw [← hk_eq]; exact (hk_ord w).1
    have hcomm : q⁻¹ * D_v₀.diagEmb u * q =
        (q⁻¹ * D_v₀.diagEmb t * q) ^ 2 * D_v₀.diagEmb (D_v₀.centerUnitsHom c₀) := by
      dsimp [u]; rw [map_mul, map_pow]
      calc q⁻¹ * (D_v₀.diagEmb t ^ 2 * D_v₀.diagEmb (D_v₀.centerUnitsHom c₀)) * q
          = q⁻¹ * D_v₀.diagEmb t ^ 2 * (D_v₀.diagEmb (D_v₀.centerUnitsHom c₀) * q) := by group
        _ = q⁻¹ * D_v₀.diagEmb t ^ 2 * (q * D_v₀.diagEmb (D_v₀.centerUnitsHom c₀)) := by
            rw [diagEmb_center_comm_adelic D_v₀ c₀ q]
        _ = (q⁻¹ * D_v₀.diagEmb t * q) ^ 2 * D_v₀.diagEmb (D_v₀.centerUnitsHom c₀) := by
            rw [sq, sq]; group
    have hpow_eq : q⁻¹ * D_v₀.diagEmb (u ^ j) * q = (q⁻¹ * D_v₀.diagEmb u * q) ^ j := by
      rw [map_pow]; simpa [MulAut.conj_apply] using map_pow (MulAut.conj q⁻¹) (D_v₀.diagEmb u) j
    rw [hpow_eq, map_pow, hcomm, map_mul, map_pow]
    exact Subring.pow_mem _ (Subring.mul_mem _ (Subring.pow_mem _ hconj_t 2) hc_ord) j
  have hu_conj_div : D_v₀.evalAt v₀ (q⁻¹ * D_v₀.diagEmb u * q) ∈ divCongruence D_v₀ 𝒪₀ v₀ m := by
    have hc_div : D_v₀.evalAt v₀ (D_v₀.diagEmb (D_v₀.centerUnitsHom c₀)) ∈ divCongruence D_v₀ 𝒪₀ v₀ m := by
      obtain ⟨y, hy, hxy⟩ := htv₀.2
      have hkn : quatNrd (D_v₀.evalAt v₀ k).1 =
          1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m + 1) * quatTrd y +
            ((New.uniformizer v₀ : New.LocField v₀) ^ (m + 1)) ^ 2 * quatNrd y := by
        have h1 : (D_v₀.evalAt v₀ k).1 = 1 +
            (New.uniformizer v₀ : New.LocField v₀) ^ (m + 1) • y := by
          rw [Algebra.smul_def, ← hxy]; abel
        rw [h1]; simp [quatNrd, quatTrd]; ring
      have hkn_eq : quatNrd (D_v₀.evalAt v₀ k).1 = algebraMap F (New.LocField v₀) (D_v₀.nrd t.1) := by
        rw [hk_eq, map_mul, map_mul, map_inv]
        exact (quatNrd_conj_sjl D_v₀ v₀ _ _).trans (quatNrd_evalAt_diagEmb_sjl D_v₀ v₀ t)
      let ϖm : New.LocField v₀ := (New.uniformizer v₀ : New.LocField v₀) ^ (m + 1)
      have hϖm_v : Valued.v ϖm = WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
        simp [ϖm, map_pow, New.v_uniformizer, ← WithZero.exp_nsmul]
      have hϖm_ne : ϖm ≠ 0 := pow_ne_zero _ (New.uniformizer v₀).ne_zero
      have hv_sub : Valued.v (algebraMap F (New.LocField v₀) (D_v₀.nrd t.1) - 1) ≤
          WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
        rw [← hkn_eq, hkn]
        have ht1 := New.mem_LocInt.mp (localOrder_trd_nrd_mem_LocInt D_v₀ 𝒪₀ v₀ hy).1
        have ht2 := New.mem_LocInt.mp (localOrder_trd_nrd_mem_LocInt D_v₀ 𝒪₀ v₀ hy).2
        rw [show 1 + ϖm * quatTrd y + ϖm ^ 2 * quatNrd y - 1 = ϖm * (quatTrd y + ϖm * quatNrd y) by ring,
          Valuation.map_mul, hϖm_v]
        refine mul_le_of_le_one_right' ((Valuation.map_add_le_max' _ _ _).trans (max_le ht1 ?_))
        change Valued.v (ϖm * quatNrd y) ≤ 1
        rw [Valuation.map_mul, hϖm_v]
        exact mul_le_one' (WithZero.exp_le_exp.mpr (by omega)) ht2
      have hvc_v : Valued.v (algebraMap F (New.LocField v₀) (D_v₀.nrd t.1)) = 1 :=
        le_antisymm (New.mem_LocInt.mp (hnrd_mem_LocInt v₀).1) (by
          by_contra! hlt
          have hv1 : Valued.v (algebraMap F (New.LocField v₀) c₀.1) =
              (Valued.v (algebraMap F (New.LocField v₀) (D_v₀.nrd t.1)))⁻¹ := by
            simp [c₀, map_inv₀]
          have hgt : 1 < Valued.v (algebraMap F (New.LocField v₀) c₀.1) := by
            rw [hv1]; exact one_lt_inv₀ (Valued.v.pos_iff.mpr ((map_ne_zero _).mpr hnrd_ne)) |>.mpr hlt
          exact (New.mem_LocInt.mp (hnrd_mem_LocInt v₀).2).not_gt hgt)
      have hvc_sub : Valued.v (algebraMap F (New.LocField v₀) c₀.1 - 1) ≤
          WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
        have heq : algebraMap F (New.LocField v₀) c₀.1 - 1 =
            (1 - algebraMap F (New.LocField v₀) (D_v₀.nrd t.1)) /
              algebraMap F (New.LocField v₀) (D_v₀.nrd t.1) := by
          dsimp [c₀]; simp only [map_inv₀]
          field_simp [(map_ne_zero (algebraMap F (New.LocField v₀))).mpr hnrd_ne]
        rw [heq, map_div₀, hvc_v, div_one, Valuation.map_sub_swap]
        exact hv_sub
      have h_val_eq : algebraMap (New.LocField v₀) (D_v₀.atFinPlace v₀)
            ((algebraMap (New.LocInt v₀) (New.LocField v₀))
              ⟨algebraMap F (New.LocField v₀) (D_v₀.nrd t.1)⁻¹, (hnrd_mem_LocInt v₀).2⟩) =
          (D_v₀.evalAt v₀ (D_v₀.diagEmb (D_v₀.centerUnitsHom c₀))).val := by
        rw [center_evalAt_scalar]
        exact QuaternionAlgebra.ext rfl rfl rfl rfl
      have h_inv_eq : algebraMap (New.LocField v₀) (D_v₀.atFinPlace v₀)
            ((algebraMap (New.LocInt v₀) (New.LocField v₀))
              ⟨algebraMap F (New.LocField v₀) (D_v₀.nrd t.1), (hnrd_mem_LocInt v₀).1⟩) =
          (D_v₀.evalAt v₀ (D_v₀.diagEmb (D_v₀.centerUnitsHom c₀))).inv := by
        change algebraMap (New.LocField v₀) (D_v₀.atFinPlace v₀)
            (algebraMap F (New.LocField v₀) (D_v₀.nrd t.1)) =
          ((D_v₀.evalAt v₀ (D_v₀.diagEmb (D_v₀.centerUnitsHom c₀)))⁻¹).1
        rw [show (D_v₀.evalAt v₀ (D_v₀.diagEmb (D_v₀.centerUnitsHom c₀)))⁻¹ =
            D_v₀.evalAt v₀ (D_v₀.diagEmb (D_v₀.centerUnitsHom c₀⁻¹)) by simp only [map_inv],
          center_evalAt_scalar]
        refine QuaternionAlgebra.ext ?_ rfl rfl rfl
        change algebraMap F (New.LocField v₀) (D_v₀.nrd t.1) =
          algebraMap F (New.LocField v₀) (c₀⁻¹ : Fˣ).1
        simp [c₀]
      refine ⟨⟨Subring.subset_closure (Or.inl ⟨_, h_val_eq⟩),
          Subring.subset_closure (Or.inl ⟨_, h_inv_eq⟩)⟩, ?_⟩
      · have hyc : (algebraMap F (New.LocField v₀) c₀.1 - 1) / ϖm ∈ New.LocInt v₀ := by
          rw [New.mem_LocInt, map_div₀, hϖm_v]; exact div_le_one_of_le₀ hvc_sub bot_le
        refine ⟨algebraMap (New.LocInt v₀) (D_v₀.atFinPlace v₀) ⟨_, hyc⟩,
          Subring.subset_closure (Or.inl ⟨⟨_, hyc⟩,
            (IsScalarTower.algebraMap_apply (New.LocInt v₀) (New.LocField v₀) (D_v₀.atFinPlace v₀) _).symm⟩), ?_⟩
        rw [center_evalAt_scalar,
          IsScalarTower.algebraMap_apply (New.LocInt v₀) (New.LocField v₀) (D_v₀.atFinPlace v₀)]
        change algebraMap (New.LocField v₀) (D_v₀.atFinPlace v₀)
            (algebraMap F (New.LocField v₀) c₀.1) - 1 =
          algebraMap (New.LocField v₀) (D_v₀.atFinPlace v₀) ϖm *
            algebraMap (New.LocField v₀) (D_v₀.atFinPlace v₀)
              ((algebraMap F (New.LocField v₀) c₀.1 - 1) / ϖm)
        rw [← map_one (algebraMap (New.LocField v₀) (D_v₀.atFinPlace v₀)), ← map_sub, ← map_mul,
          mul_div_cancel₀ _ hϖm_ne]
    have hcomm : D_v₀.evalAt v₀ (q⁻¹ * D_v₀.diagEmb u * q) =
        (D_v₀.evalAt v₀ k) ^ 2 * D_v₀.evalAt v₀ (D_v₀.diagEmb (D_v₀.centerUnitsHom c₀)) := by
      have h1 : q⁻¹ * D_v₀.diagEmb u * q = k ^ 2 * D_v₀.diagEmb (D_v₀.centerUnitsHom c₀) := by
        dsimp [u]; rw [map_mul, map_pow, hk_eq]
        calc q⁻¹ * (D_v₀.diagEmb t ^ 2 * D_v₀.diagEmb (D_v₀.centerUnitsHom c₀)) * q
            = q⁻¹ * D_v₀.diagEmb t ^ 2 * (D_v₀.diagEmb (D_v₀.centerUnitsHom c₀) * q) := by group
          _ = q⁻¹ * D_v₀.diagEmb t ^ 2 * (q * D_v₀.diagEmb (D_v₀.centerUnitsHom c₀)) := by
              rw [diagEmb_center_comm_adelic D_v₀ c₀ q]
          _ = (q⁻¹ * D_v₀.diagEmb t * q) ^ 2 * D_v₀.diagEmb (D_v₀.centerUnitsHom c₀) := by
              rw [sq, sq]; group
      rw [h1, map_mul, map_pow]
    rw [hcomm]; exact (divCongruence D_v₀ 𝒪₀ v₀ m).mul_mem ((divCongruence D_v₀ 𝒪₀ v₀ m).pow_mem htv₀ 2) hc_div
  have hbd : ∀ j : ℕ, IsIntegral ℤ (D_v₀.trd (u.1 ^ j)) ∧
      ∀ τ : InfinitePlace F, |realEmb τ (D_v₀.trd (u.1 ^ j))| ≤ 2 := by
    intro j
    have hint_j : IsIntegral ℤ (D_v₀.trd (u.1 ^ j)) := New.algebraMap_mem_Ô.mp (New.mem_Ô.mpr fun w ↦ by
      have htr := (localOrder_trd_nrd_mem_LocInt D_v₀ 𝒪₀ w (hu_conj_ord j w)).1
      have htr_eq : quatTrd (D_v₀.evalAt w (q⁻¹ * D_v₀.diagEmb (u ^ j) * q)).1 =
          algebraMap F (New.LocField w) (D_v₀.trd (u.1 ^ j)) := by
        rw [map_mul, map_mul, map_inv]
        change quatTrd ((D_v₀.evalAt w q).inv * (D_v₀.evalAt w (D_v₀.diagEmb (u ^ j))).1 *
          (D_v₀.evalAt w q).val) = _
        rw [quatTrd_conj_sjl, evalAt_diagEmb_sjl]
        change 2 * algebraMap F (New.LocField w) (u ^ j).1.re = algebraMap F (New.LocField w) (2 * (u ^ j).1.re)
        rw [map_mul, map_ofNat]
      rw [htr_eq] at htr; exact New.mem_LocInt.mp htr)
    have hle_j : ∀ τ : InfinitePlace F, |realEmb τ (D_v₀.trd (u.1 ^ j))| ≤ 2 := by
      have hu_comm : u * δ' = δ' * u := by
        dsimp [u]; rw [mul_assoc, show D_v₀.centerUnitsHom c₀ * δ' = δ' * D_v₀.centerUnitsHom c₀ from
          Units.ext (Algebra.commutes c₀.1 δ'.1), ← mul_assoc, sq, mul_assoc t t, htc,
          ← mul_assoc t δ' t, htc]; simp only [mul_assoc]
      exact trd_abs_le_two_of_comm_elliptic D_v₀ τ₀ hcurve hδ' (by rw [map_pow, hu_nrd, one_pow])
        (congrArg Units.val (Commute.pow_left hu_comm j))
    exact ⟨hint_j, hle_j⟩
  obtain ⟨N, hN_pos, huN⟩ := quat_pow_eq_one_of_norm_one_trd_le_two D_v₀ τ₀ hcurve hF u hu_nrd hbd
  have hu1 : u = 1 := by
    by_contra hu_ne
    have hord_pos : 0 < orderOf u := (isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN_pos, huN⟩).orderOf_pos
    have hord_gt : 1 < orderOf u := by
      have hne1 : orderOf u ≠ 1 := fun h1 ↦ hu_ne (by simpa [h1] using pow_orderOf_eq_one u)
      omega
    let p : ℕ := (orderOf u).minFac
    have hp_prime : Nat.Prime p := Nat.minFac_prime hord_gt.ne'
    have hp_dvd : p ∣ orderOf u := Nat.minFac_dvd _
    let m_ord : ℕ := orderOf u / p
    have hm_pos : 0 < m_ord := Nat.div_pos (Nat.le_of_dvd hord_pos hp_dvd) hp_prime.pos
    have hm_lt : m_ord < orderOf u := Nat.div_lt_self hord_pos hp_prime.one_lt
    let v : D_v₀.Carrierˣ := u ^ m_ord
    have hv_pow : v ^ p = 1 := by rw [← pow_mul, Nat.div_mul_cancel hp_dvd, pow_orderOf_eq_one]
    have hv_ne : v ≠ 1 := pow_ne_one_of_lt_orderOf hm_pos.ne' hm_lt
    have hv_div : D_v₀.evalAt v₀ (q⁻¹ * D_v₀.diagEmb v * q) ∈ divCongruence D_v₀ 𝒪₀ v₀ m := by
      have hvp : q⁻¹ * D_v₀.diagEmb v * q = (q⁻¹ * D_v₀.diagEmb u * q) ^ m_ord := by
        dsimp [v]; rw [map_pow]
        simpa [MulAut.conj_apply] using map_pow (MulAut.conj q⁻¹) (D_v₀.diagEmb u) m_ord
      rw [hvp, map_pow]
      exact (divCongruence D_v₀ 𝒪₀ v₀ m).pow_mem hu_conj_div m_ord
    have hsum0 : ∑ k ∈ Finset.range p, v.1 ^ k = 0 := by
      have hmul : (v.1 - 1) * ∑ k ∈ Finset.range p, v.1 ^ k = 0 := by
        have hgeom : (v.1 - 1) * ∑ k ∈ Finset.range p, v.1 ^ k = v.1 ^ p - 1 := by
          induction p with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; noncomm_ring
        rw [hgeom, ← Units.val_pow_eq_pow_val, hv_pow, Units.val_one, sub_self]
      have hne0 : v.1 - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hv_ne (Units.ext h))
      have hnrd0 := div_ring_nrd_ne_zero D_v₀ τ₀ hcurve hF hne0
      have hinv : ((D_v₀.nrd (v.1 - 1))⁻¹ • star (v.1 - 1)) * (v.1 - 1) = 1 := by
        have hs : star (v.1 - 1) * (v.1 - 1) = D_v₀.nrd (v.1 - 1) • 1 := by
          ext <;> simp [QuatAlg.nrd, quatNrd] <;> ring
        rw [Algebra.smul_mul_assoc, hs, smul_smul, inv_mul_cancel₀ hnrd0, one_smul]
      calc ∑ k ∈ Finset.range p, v.1 ^ k = 1 * ∑ k ∈ Finset.range p, v.1 ^ k := (one_mul _).symm
        _ = ((D_v₀.nrd (v.1 - 1))⁻¹ • star (v.1 - 1)) * ((v.1 - 1) * ∑ k ∈ Finset.range p, v.1 ^ k) := by
            rw [← mul_assoc, hinv]
        _ = 0 := by rw [hmul, mul_zero]
    let S_sum : D_v₀.Carrier := ∑ k ∈ Finset.range p, (p - 1 - k : ℕ) • v.1 ^ k
    have hp_eq : (p : D_v₀.Carrier) = (1 - v.1) * S_sum := by
      have h1 := one_sub_mul_sum_desc D_v₀.Carrier v.1 p
      rw [hsum0, sub_zero] at h1; exact h1.symm
    have hnrd_p : (p : F) ^ 2 = D_v₀.nrd (1 - v.1) * D_v₀.nrd S_sum := by
      have h1 := congrArg D_v₀.nrd hp_eq
      rw [map_mul, show D_v₀.nrd (p : D_v₀.Carrier) = (p : F) ^ 2 by
        simp [QuatAlg.nrd, quatNrd, sq]] at h1
      exact h1
    obtain ⟨y, hy, hxy⟩ := hv_div.2
    have hv1_val : Valued.v (algebraMap F (New.LocField v₀) (D_v₀.nrd (1 - v.1))) ≤
        WithZero.exp (-2 * ((m + 1 : ℕ) : ℤ)) := by
      have heq : algebraMap F (New.LocField v₀) (D_v₀.nrd (1 - v.1)) =
          ((New.uniformizer v₀ : New.LocField v₀) ^ (m + 1)) ^ 2 * quatNrd y := by
        have hcnj : quatNrd (-(D_v₀.evalAt v₀ (q⁻¹ * D_v₀.diagEmb v * q)).1 + 1) =
            algebraMap F (New.LocField v₀) (D_v₀.nrd (1 - v.1)) := by
          have hre1 : ((D_v₀.evalAt v₀ q).inv * (1 - (D_v₀.evalAt v₀ (D_v₀.diagEmb v)).1) *
              (D_v₀.evalAt v₀ q).val) = 1 - (D_v₀.evalAt v₀ (q⁻¹ * D_v₀.diagEmb v * q)).1 := by
            rw [map_mul, map_mul, map_inv]
            change (D_v₀.evalAt v₀ q).inv * (1 - _) * (D_v₀.evalAt v₀ q).val =
              1 - (D_v₀.evalAt v₀ q).inv * _ * (D_v₀.evalAt v₀ q).val
            rw [mul_sub, sub_mul, mul_one, (D_v₀.evalAt v₀ q).inv_val]
          have h1v : 1 - (D_v₀.evalAt v₀ (D_v₀.diagEmb v)).1 =
              quatMap (algebraMap F (New.LocField v₀)) (1 - v.1) := by
            rw [evalAt_diagEmb_sjl]
            exact QuaternionAlgebra.ext (by simp [quatMap]) (by simp [quatMap])
              (by simp [quatMap]) (by simp [quatMap])
          rw [show -(D_v₀.evalAt v₀ (q⁻¹ * D_v₀.diagEmb v * q)).1 + 1 =
              1 - (D_v₀.evalAt v₀ (q⁻¹ * D_v₀.diagEmb v * q)).1 by abel,
            ← hre1, quatNrd_conj_sjl, h1v]
          simp [quatNrd, quatMap, QuatAlg.nrd]
        rw [← hcnj, show -(D_v₀.evalAt v₀ (q⁻¹ * D_v₀.diagEmb v * q)).1 + 1 =
          -((D_v₀.evalAt v₀ (q⁻¹ * D_v₀.diagEmb v * q)).1 - 1) by abel, hxy]
        have hneg (z : D_v₀.atFinPlace v₀) : quatNrd (-z) = quatNrd z := by simp [quatNrd]
        rw [hneg, quatNrd_mul_sjl]
        simp [quatNrd, Algebra.algebraMap_eq_smul_one, sq]
      rw [heq, map_mul, map_pow, map_pow, New.v_uniformizer, ← WithZero.exp_nsmul,
        ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, nsmul_eq_mul, mul_one]
      have hyn := New.mem_LocInt.mp (localOrder_trd_nrd_mem_LocInt D_v₀ 𝒪₀ v₀ hy).2
      exact (mul_le_of_le_one_right' hyn).trans_eq (congrArg WithZero.exp (by omega))
    let x_v : (D_v₀.atFinPlace v₀)ˣ := D_v₀.evalAt v₀ (q⁻¹ * D_v₀.diagEmb v * q)
    let S_loc : D_v₀.atFinPlace v₀ := ∑ k ∈ Finset.range p, (p - 1 - k : ℕ) • x_v.1 ^ k
    have hS_loc_mem : S_loc ∈ D_v₀.localOrder 𝒪₀ v₀ :=
      Subring.sum_mem _ fun k _ ↦ nsmul_mem (Subring.pow_mem _ hv_div.1.1 k) _
    have hS_loc_nrd : quatNrd S_loc = algebraMap F (New.LocField v₀) (D_v₀.nrd S_sum) := by
      have hxk (k : ℕ) : x_v.1 ^ k = (D_v₀.evalAt v₀ q).inv *
          quatMap (algebraMap F (New.LocField v₀)) (v.1 ^ k) * (D_v₀.evalAt v₀ q).val := by
        have hp1 : x_v ^ k = D_v₀.evalAt v₀ (q⁻¹ * D_v₀.diagEmb (v ^ k) * q) := by
          dsimp [x_v]; rw [← map_pow (D_v₀.evalAt v₀)]; congr 1
          induction k with
          | zero => simp
          | succ n ih => rw [pow_succ, pow_succ, ih, map_mul]; group
        rw [← Units.val_pow_eq_pow_val, hp1, map_mul, map_mul, map_inv]
        simp only [Units.val_mul, evalAt_diagEmb_sjl]; rfl
      have hS_conj : S_loc = (D_v₀.evalAt v₀ q).inv *
          quatMap (algebraMap F (New.LocField v₀)) S_sum * (D_v₀.evalAt v₀ q).val := by
        dsimp [S_loc, S_sum]; rw [map_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hxk k, map_nsmul]; simp only [smul_mul_assoc, mul_smul_comm]; rfl
      rw [hS_conj, quatNrd_conj_sjl]; simp [quatNrd, quatMap, QuatAlg.nrd]
    have hS_val : Valued.v (algebraMap F (New.LocField v₀) (D_v₀.nrd S_sum)) ≤ 1 := by
      rw [← hS_loc_nrd]; exact New.mem_LocInt.mp (localOrder_trd_nrd_mem_LocInt D_v₀ 𝒪₀ v₀ hS_loc_mem).2
    have hp2_val : Valued.v (p : New.LocField v₀) ^ 2 ≤ WithZero.exp (-2 * ((m + 1 : ℕ) : ℤ)) := by
      rw [← map_pow, ← map_natCast (algebraMap F (New.LocField v₀)) p, ← map_pow, hnrd_p, map_mul, map_mul]
      exact (mul_le_of_le_one_right' hS_val).trans hv1_val
    have hp_val : Valued.v (p : New.LocField v₀) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
      by_contra! hgt
      have hlt2 : WithZero.exp (-2 * ((m + 1 : ℕ) : ℤ)) < Valued.v (p : New.LocField v₀) ^ 2 := by
        rw [sq, show (-2 * ((m + 1 : ℕ) : ℤ)) = -((m + 1 : ℕ) : ℤ) + -((m + 1 : ℕ) : ℤ) by ring,
          WithZero.exp_add]
        exact (mul_lt_mul_of_pos_right hgt WithZero.exp_pos).trans
          (mul_lt_mul_of_pos_left hgt (WithZero.exp_pos.trans hgt))
      exact hp2_val.not_gt hlt2
    exact (v_prime_gt_exp_neatDepth v₀ hm hp_prime).not_ge hp_val
  have ht2_eq : t.1 ^ 2 = algebraMap F D_v₀.Carrier (D_v₀.nrd t.1) := by
    have h1 := congrArg Units.val hu1
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one] at h1
    calc t.1 ^ 2 = (t.1 ^ 2 * (D_v₀.centerUnitsHom c₀).1) * algebraMap F D_v₀.Carrier (D_v₀.nrd t.1) := by
          dsimp [c₀]
          rw [mul_assoc, show (D_v₀.centerUnitsHom (Units.mk0 (D_v₀.nrd t.1)⁻¹ (inv_ne_zero hnrd_ne))).1 *
              (D_v₀.nrd t.1 : D_v₀.Carrier) = 1 from QuaternionAlgebra.ext
                (by simp [QuatAlg.centerUnitsHom, hnrd_ne]) (by simp [QuatAlg.centerUnitsHom])
                (by simp [QuatAlg.centerUnitsHom]) (by simp [QuatAlg.centerUnitsHom]), mul_one]
      _ = algebraMap F D_v₀.Carrier (D_v₀.nrd t.1) := by rw [h1, one_mul]
  have htrd_t_ne : D_v₀.trd t.1 ≠ 0 := by
    intro h0
    obtain ⟨y, hy, hxy⟩ := htv₀.2
    have htr_loc : quatTrd (D_v₀.evalAt v₀ k).1 = 0 := by
      rw [hk_eq, map_mul, map_mul, map_inv]
      change quatTrd ((D_v₀.evalAt v₀ q).inv * (D_v₀.evalAt v₀ (D_v₀.diagEmb t)).1 *
        (D_v₀.evalAt v₀ q).val) = 0
      rw [quatTrd_conj_sjl, evalAt_diagEmb_sjl]
      have ht_re : t.1.re = 0 := (mul_eq_zero.mp h0).resolve_left two_ne_zero
      change 2 * algebraMap F (New.LocField v₀) t.1.re = 0; simp [ht_re]
    have h2eq : (-2 : New.LocField v₀) = (New.uniformizer v₀ : New.LocField v₀) ^ (m + 1) * quatTrd y := by
      have h1 := congrArg quatTrd hxy
      rw [show quatTrd ((D_v₀.evalAt v₀ k).1 - 1) = quatTrd (D_v₀.evalAt v₀ k).1 - 2 by
          simp [quatTrd]; ring, htr_loc, zero_sub] at h1
      rw [h1]; simp [quatTrd, Algebra.algebraMap_eq_smul_one]
    have hv_le : Valued.v (2 : New.LocField v₀) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
      rw [← Valuation.map_neg, h2eq, map_mul, map_pow, New.v_uniformizer, ← WithZero.exp_nsmul,
        smul_neg, nsmul_eq_mul, mul_one]
      exact (mul_le_of_le_one_right' (New.mem_LocInt.mp (localOrder_trd_nrd_mem_LocInt D_v₀ 𝒪₀ v₀ hy).1)).trans_eq
        (by simp)
    exact (v_prime_gt_exp_neatDepth v₀ hm Nat.prime_two).not_ge hv_le
  have ht_cent : t ∈ D_v₀.centerUnits := by
    have hch_t : t.1 ^ 2 - algebraMap F D_v₀.Carrier (D_v₀.trd t.1) * t.1 +
        algebraMap F D_v₀.Carrier (D_v₀.nrd t.1) = 0 := by
      rw [sq, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      ext <;> simp [QuatAlg.trd, quatTrd, QuatAlg.nrd, quatNrd] <;> ring
    rw [ht2_eq] at hch_t
    have hmul : algebraMap F D_v₀.Carrier (D_v₀.trd t.1) * t.1 =
        algebraMap F D_v₀.Carrier (2 * D_v₀.nrd t.1) := by
      rw [two_mul, map_add]
      rw [show algebraMap F D_v₀.Carrier (D_v₀.trd t.1) * t.1 =
          (algebraMap F D_v₀.Carrier (D_v₀.nrd t.1) + algebraMap F D_v₀.Carrier (D_v₀.nrd t.1)) -
          (algebraMap F D_v₀.Carrier (D_v₀.nrd t.1) - algebraMap F D_v₀.Carrier (D_v₀.trd t.1) * t.1 +
            algebraMap F D_v₀.Carrier (D_v₀.nrd t.1)) by abel, hch_t, sub_zero]
    let a₀ : F := (2 * D_v₀.nrd t.1) / D_v₀.trd t.1
    have ha₀_ne : a₀ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hnrd_ne) htrd_t_ne
    refine ⟨Units.mk0 a₀ ha₀_ne, Units.ext ?_⟩
    change algebraMap F D_v₀.Carrier a₀ = t.1
    calc algebraMap F D_v₀.Carrier a₀ =
          algebraMap F D_v₀.Carrier (D_v₀.trd t.1)⁻¹ * algebraMap F D_v₀.Carrier (2 * D_v₀.nrd t.1) := by
            dsimp [a₀]; rw [div_eq_inv_mul]
            exact QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
      _ = algebraMap F D_v₀.Carrier (D_v₀.trd t.1)⁻¹ * (algebraMap F D_v₀.Carrier (D_v₀.trd t.1) * t.1) := by
            rw [hmul]
      _ = t.1 := by
            rw [← mul_assoc,
              show algebraMap F D_v₀.Carrier (D_v₀.trd t.1)⁻¹ * algebraMap F D_v₀.Carrier (D_v₀.trd t.1) = 1 from
                QuaternionAlgebra.ext (by simp [htrd_t_ne]) (by simp) (by simp) (by simp), one_mul]
  refine ⟨ht_cent, ?_⟩
  obtain ⟨a, rfl⟩ := ht_cent
  change D_v₀.diagEmb (D_v₀.centerUnitsHom a) ∈ K
  rw [show D_v₀.diagEmb (D_v₀.centerUnitsHom a) = k by
    rw [hk_eq, mul_assoc, diagEmb_center_comm_adelic D_v₀ a q, ← mul_assoc, inv_mul_cancel, one_mul]]
  exact hkK

end Lib.HilbertGalois.SJL
