module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP23Aux1
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP07
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP18
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP21
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section OrbitalMatching

omit [IsTotallyReal F] in
lemma split_vanish_parab (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)] (m : ℕ)
    (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (hu_ne : ∃ a₀ : New.ResField v₀, u a₀ ≠ 0)
    (c₀ : New.ResField v₀) (hc₀ : ∀ x : New.ResField v₀, x ^ 2 - x + c₀ ≠ 0)
    {r : New.LocField v₀} (hr0 : r ≠ 0) (hr1 : Valued.v r = 1) :
    let γ₂ : GL (Fin 2) (New.LocField v₀) := Matrix.GeneralLinearGroup.mk'' !![r, r; 0, r]
      (by simp [Matrix.det_fin_two, hr0])
    localGL2SplitOrbitalFn v₀ (fGL2 v₀ m hm ω u hu c₀) γ₂ = 0 ∧
    Summable fun q : DoubleCoset.Quotient (Subgroup.centralizer {γ₂} : Set _) (K_tree v₀ : Set _) ↦
      ((Nat.card (((Subgroup.centralizer {γ₂} ⊓ K_tree v₀ : Subgroup _) ⧸
          ((Subgroup.centralizer {γ₂} ⊓ K_tree v₀) ⊓
            (Subgroup.centralizer {γ₂} ⊓
              (K_tree v₀).map (MulAut.conj q.out).toMonoidHom)).subgroupOf
            (Subgroup.centralizer {γ₂} ⊓ K_tree v₀))) : ℂ) /
        (Nat.card (((Subgroup.centralizer {γ₂} ⊓
            (K_tree v₀).map (MulAut.conj q.out).toMonoidHom : Subgroup _) ⧸
          ((Subgroup.centralizer {γ₂} ⊓ K_tree v₀) ⊓
            (Subgroup.centralizer {γ₂} ⊓
              (K_tree v₀).map (MulAut.conj q.out).toMonoidHom)).subgroupOf
            (Subgroup.centralizer {γ₂} ⊓
              (K_tree v₀).map (MulAut.conj q.out).toMonoidHom))) : ℂ)) *
        fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * γ₂ * q.out) := by
  intro γ₂
  let K := New.LocField v₀
  let R := New.LocInt v₀
  let ϖ : K := New.uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  have hH_GL2_iff (s : ℤ) :
      (parabDs v₀ s)⁻¹ * parabγ₂ v₀ hr0 * parabDs v₀ s ∈ H_GL2 v₀ m ↔ s ≤ -(m : ℤ) := by
    constructor
    · intro hmem
      obtain ⟨z, k, hzk⟩ := (mem_H_GL2_iff v₀ m _).mp hmem
      have hk01 : Valued.v (k.1.1 0 1) ≤ WithZero.exp (-(m : ℤ)) := by
        have h : Valued.v (k.1.1 0 1) ≤ WithZero.exp (-((m - 1).succ : ℤ)) := by
          simpa [Matrix.sub_apply, Matrix.one_apply] using k.2.2 0 1
        rwa [Nat.succ_eq_add_one, Nat.sub_add_cancel hm] at h
      have h01 : r * ϖ ^ (-s) = (z.1 : K) * k.1.1 0 1 := by
        have hmat := congrArg Units.val hzk
        rw [parab_conj_val v₀ hr0 s,
          show (scalarIntGL v₀ z * k.1).1 = (z.1 : K) • k.1.1 from scalar_gl_mul_eq _ _] at hmat
        simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 1) hmat
      have hv_eq := congrArg Valued.v h01
      rw [map_mul, hr1, one_mul, v_varpi_zpow, neg_neg, map_mul, v_unit_eq_one v₀ z, one_mul] at hv_eq
      have hle : WithZero.exp s ≤ WithZero.exp (-(m : ℤ)) := hv_eq.symm ▸ hk01
      rw [WithZero.exp_le_exp] at hle; exact hle
    · intro hs
      let ru : Rˣ :=
        ⟨⟨r, New.mem_LocInt.mpr hr1.le⟩, ⟨r⁻¹, New.mem_LocInt.mpr (by rw [map_inv₀, hr1, inv_one])⟩,
         Subtype.ext (mul_inv_cancel₀ hr0), Subtype.ext (inv_mul_cancel₀ hr0)⟩
      let km : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![1, ϖ ^ (-s); 0, 1]
        (by simp [Matrix.det_fin_two])
      have hkm_mem : km ∈ New.localCongruence (Fin 2) v₀ (m - 1) := by
        have hvs : Valued.v (ϖ ^ (-s)) ≤ WithZero.exp (-(m : ℤ)) := by
          rw [v_varpi_zpow, neg_neg, WithZero.exp_le_exp]; exact hs
        have hkm01 : Valued.v (km.1 0 1) ≤ WithZero.exp (-(m : ℤ)) := by
          rw [show km.1 0 1 = ϖ ^ (-s) from rfl]; exact hvs
        refine ⟨mem_localIntGL_of_entries v₀ (by simp [km])
          (hkm01.trans (WithZero.exp_le_exp.mpr (by omega)))
          (by simp [km]) (by simp [km]) (by simp [km]),
          fun i j ↦ ?_⟩
        change Valued.v ((km.1 - 1) i j) ≤ WithZero.exp (-((m - 1).succ : ℤ))
        rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
        fin_cases i <;> fin_cases j
        · simp [km]
        · simpa [km, gl_mk''_val] using hkm01
        · simp [km]
        · simp [km]
      have heq_ds : (parabDs v₀ s)⁻¹ * parabγ₂ v₀ hr0 * parabDs v₀ s = scalarIntGL v₀ ru * km := by
        apply Units.ext
        rw [parab_conj_val v₀ hr0 s,
          show (New.uniformizer v₀ : K) = ϖ from rfl,
          show (scalarIntGL v₀ ru * km).1 = (ru.1 : K) • km.1 from scalar_gl_mul_eq _ _]
        refine mat_fin2_ext ?_ ?_ ?_ ?_ <;>
          simp only [km, gl_mk''_val, Matrix.smul_apply, smul_eq_mul, ru,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, mul_zero, mul_one]
      rw [heq_ds]
      exact (H_GL2 v₀ m).mul_mem (Subgroup.mem_sup_left ⟨ru, rfl⟩) (Subgroup.mem_sup_right hkm_mem)
  let term (q : DoubleCoset.Quotient (parabZ v₀ hr0 : Set (GL (Fin 2) K))
      (K_tree v₀ : Set (GL (Fin 2) K))) : ℂ :=
    ((Nat.card (parabH0 v₀ hr0 ⧸
        (parabH0 v₀ hr0 ⊓ parabHConj v₀ hr0 q.out).subgroupOf (parabH0 v₀ hr0)) : ℂ) /
      (Nat.card (parabHConj v₀ hr0 q.out ⧸
        (parabH0 v₀ hr0 ⊓ parabHConj v₀ hr0 q.out).subgroupOf (parabHConj v₀ hr0 q.out)) : ℂ)) *
      fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * parabγ₂ v₀ hr0 * q.out)
  let ru : Rˣ :=
    ⟨⟨r, New.mem_LocInt.mpr hr1.le⟩, ⟨r⁻¹, New.mem_LocInt.mpr (by rw [map_inv₀, hr1, inv_one])⟩,
     Subtype.ext (mul_inv_cancel₀ hr0), Subtype.ext (inv_mul_cancel₀ hr0)⟩
  have hweight_neg (k : ℕ) :
      ((Nat.card (parabH0 v₀ hr0 ⧸
          (parabH0 v₀ hr0 ⊓ parabHConj v₀ hr0 (parabDs v₀ (-((m + k : ℕ) : ℤ)))).subgroupOf
            (parabH0 v₀ hr0)) : ℂ) /
        (Nat.card (parabHConj v₀ hr0 (parabDs v₀ (-((m + k : ℕ) : ℤ))) ⧸
          (parabH0 v₀ hr0 ⊓ parabHConj v₀ hr0 (parabDs v₀ (-((m + k : ℕ) : ℤ)))).subgroupOf
            (parabHConj v₀ hr0 (parabDs v₀ (-((m + k : ℕ) : ℤ))))) : ℂ)) =
      ((v₀.q : ℂ)⁻¹) ^ (m + k) := by
    let s : ℤ := -((m + k : ℕ) : ℤ)
    have hH_ds0 : parabH0 v₀ hr0 = parabHConj v₀ hr0 (parabDs v₀ 0) := by
      have hd0 : parabDs v₀ 0 = 1 := Units.ext (mat_fin2_ext (by simp [parabDs]) rfl rfl rfl)
      have h1_map : (K_tree v₀).map (MulAut.conj (1 : GL (Fin 2) K)).toMonoidHom = K_tree v₀ := by
        ext t; simp [Subgroup.mem_map]
      simp only [parabH0, parabHConj, hd0, h1_map]
    have hle : parabH0 v₀ hr0 ≤ parabHConj v₀ hr0 (parabDs v₀ s) := fun z hz ↦ by
      rw [hH_ds0, parabHConj_mem_iff v₀ hr0 0 z] at hz
      rw [parabHConj_mem_iff v₀ hr0 s z]
      refine ⟨hz.1, hz.2.trans ?_⟩
      rw [neg_zero, WithZero.exp_le_exp]; dsimp [s]; omega
    have hinf_eq : parabH0 v₀ hr0 ⊓ parabHConj v₀ hr0 (parabDs v₀ s) = parabH0 v₀ hr0 :=
      inf_of_le_left hle
    rw [hinf_eq, Subgroup.subgroupOf_self]
    have hcard_top : Nat.card (parabH0 v₀ hr0 ⧸ (⊤ : Subgroup (parabH0 v₀ hr0))) = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦ QuotientGroup.eq.mpr trivial⟩,
        ⟨QuotientGroup.mk 1⟩⟩
    rw [hcard_top, Nat.cast_one]
    let φ : parabHConj v₀ hr0 (parabDs v₀ s) →* Multiplicative (R ⧸ locIntPowAdd v₀ (m + k)) :=
      { toFun := fun z ↦ Multiplicative.ofAdd <| QuotientAddGroup.mk ⟨ϖ ^ (m + k) * (z.1.1 0 1 / z.1.1 0 0), by
          rw [New.mem_LocInt, map_mul, map_pow, New.v_uniformizer]
          have hzv := ((parabHConj_mem_iff v₀ hr0 s z.1).mp z.2).2
          calc (WithZero.exp (-1 : ℤ)) ^ (m + k) * Valued.v (z.1.1 0 1 / z.1.1 0 0)
              ≤ WithZero.exp (-((m + k : ℕ) : ℤ)) * WithZero.exp ((m + k : ℕ) : ℤ) := by
                rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
                exact mul_le_mul_of_nonneg_left (hzv.trans_eq (by simp [s])) zero_le
            _ = 1 := by rw [← WithZero.exp_add]; simp⟩
        map_one' := by
          change Multiplicative.ofAdd (QuotientAddGroup.mk _) = Multiplicative.ofAdd 0
          congr 1; rw [qag_eq_zero_iff]
          change Valued.v (ϖ ^ (m + k) * ((1 : GL (Fin 2) K).1 0 1 / (1 : GL (Fin 2) K).1 0 0)) ≤
            WithZero.exp (-((m + k : ℕ) : ℤ))
          simp
        map_mul' := fun a b ↦ by
          change Multiplicative.ofAdd (QuotientAddGroup.mk _) =
            Multiplicative.ofAdd (QuotientAddGroup.mk _) * Multiplicative.ofAdd (QuotientAddGroup.mk _)
          rw [← ofAdd_add, ← QuotientAddGroup.mk_add]
          congr 2; apply Subtype.ext
          have ham := (parabZ_mem_iff v₀ hr0 a.1).mp a.2.1
          have hbm := (parabZ_mem_iff v₀ hr0 b.1).mp b.2.1
          have ha00 : a.1.1 0 0 ≠ 0 := left_ne_zero_of_mul (by
            simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, ham.1] using a.1.det.ne_zero)
          have hb00 : b.1.1 0 0 ≠ 0 := left_ne_zero_of_mul (by
            simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hbm.1] using b.1.det.ne_zero)
          have h00 : (a.1.1 * b.1.1) 0 0 = a.1.1 0 0 * b.1.1 0 0 := by
            rw [Matrix.mul_apply, Fin.sum_univ_two, hbm.1, mul_zero, add_zero]
          have h01 : (a.1.1 * b.1.1) 0 1 = a.1.1 0 0 * b.1.1 0 1 + a.1.1 0 1 * b.1.1 1 1 := by
            rw [Matrix.mul_apply, Fin.sum_univ_two]
          have hab00 : (a.1 * b.1).1 0 0 ≠ 0 := by
            rw [Units.val_mul]; change (a.1.1 * b.1.1) 0 0 ≠ 0
            rw [h00]; exact mul_ne_zero ha00 hb00
          change ϖ ^ (m + k) * ((a.1 * b.1).1 0 1 / (a.1 * b.1).1 0 0) =
            ϖ ^ (m + k) * (a.1.1 0 1 / a.1.1 0 0) + ϖ ^ (m + k) * (b.1.1 0 1 / b.1.1 0 0)
          rw [Units.val_mul]
          change ϖ ^ (m + k) * ((a.1.1 * b.1.1) 0 1 / (a.1.1 * b.1.1) 0 0) = _
          rw [Units.val_mul, h00] at hab00
          rw [h00, h01, ← hbm.2]
          field_simp [ha00, hb00, hab00]; ring }
    have hφ_surj : Function.Surjective φ := fun q ↦ by
      obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd q)
      let z : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![1, ϖ⁻¹ ^ (m + k) * (x : K); 0, 1]
        (by simp [Matrix.det_fin_two])
      have hzZ : z ∈ parabZ v₀ hr0 := (parabZ_mem_iff v₀ hr0 z).mpr ⟨rfl, rfl⟩
      have hz_mem : z ∈ parabHConj v₀ hr0 (parabDs v₀ s) := (parabHConj_mem_iff v₀ hr0 s z).mpr ⟨hzZ, by
        change Valued.v ((ϖ⁻¹ ^ (m + k) * (x : K)) / 1) ≤ WithZero.exp (-s)
        rw [div_one, map_mul, map_pow, map_inv₀, New.v_uniformizer,
          show (WithZero.exp (-1 : ℤ))⁻¹ ^ (m + k) = WithZero.exp ((m + k : ℕ) : ℤ) from by
            rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]]
        exact (mul_le_of_le_one_right zero_le (New.mem_LocInt.mp x.2)).trans_eq (by simp [s])⟩
      refine ⟨⟨z, hz_mem⟩, ?_⟩
      apply Multiplicative.toAdd.injective
      rw [← hx]
      change QuotientAddGroup.mk _ = QuotientAddGroup.mk x
      congr 1; apply Subtype.ext
      change ϖ ^ (m + k) * (ϖ⁻¹ ^ (m + k) * (x : K) / 1) = (x : K)
      rw [div_one, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hϖ_ne, one_pow, one_mul]
    have hφ_ker : φ.ker = (parabH0 v₀ hr0).subgroupOf (parabHConj v₀ hr0 (parabDs v₀ s)) := by
      ext z
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
      change Multiplicative.ofAdd (QuotientAddGroup.mk _) = 1 ↔ z.1 ∈ parabH0 v₀ hr0
      rw [show (1 : Multiplicative (R ⧸ locIntPowAdd v₀ (m + k))) = Multiplicative.ofAdd 0 from rfl,
        Multiplicative.ofAdd.injective.eq_iff, qag_eq_zero_iff]
      rw [hH_ds0, parabHConj_mem_iff v₀ hr0 0 z.1, neg_zero, WithZero.exp_zero]
      change Valued.v (ϖ ^ (m + k) * (z.1.1 0 1 / z.1.1 0 0)) ≤ WithZero.exp (-((m + k : ℕ) : ℤ)) ↔
        z.1 ∈ parabZ v₀ hr0 ∧ Valued.v (z.1.1 0 1 / z.1.1 0 0) ≤ 1
      rw [map_mul, map_pow, New.v_uniformizer, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
      constructor
      · intro hv
        refine ⟨z.2.1, ?_⟩
        have h1 : WithZero.exp ((m + k : ℕ) : ℤ) * WithZero.exp (-((m + k : ℕ) : ℤ)) = 1 := by
          rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
        calc Valued.v (z.1.1 0 1 / z.1.1 0 0)
            = 1 * Valued.v (z.1.1 0 1 / z.1.1 0 0) := (one_mul _).symm
          _ = WithZero.exp ((m + k : ℕ) : ℤ) *
              (WithZero.exp (-((m + k : ℕ) : ℤ)) * Valued.v (z.1.1 0 1 / z.1.1 0 0)) := by
                rw [← mul_assoc, h1]
          _ ≤ WithZero.exp ((m + k : ℕ) : ℤ) * WithZero.exp (-((m + k : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_left hv zero_le
          _ = 1 := h1
      · rintro ⟨_, hv⟩
        exact mul_le_of_le_one_right zero_le hv
    have heq_card : Nat.card (parabHConj v₀ hr0 (parabDs v₀ s) ⧸
          (parabH0 v₀ hr0).subgroupOf (parabHConj v₀ hr0 (parabDs v₀ s))) = v₀.q ^ (m + k) := by
      rw [← hφ_ker]
      have he := (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv.trans
        Multiplicative.toAdd
      rw [Nat.card_congr he, card_locInt_quot_pow v₀ (m + k)]
    rw [heq_card, Nat.cast_pow, one_div, inv_pow]
  have hf_eval (k : ℕ) :
      fGL2 v₀ m hm ω u hu c₀
          ((parabDs v₀ (-((m + k : ℕ) : ℤ)))⁻¹ * parabγ₂ v₀ hr0 * parabDs v₀ (-((m + k : ℕ) : ℤ))) =
        if k = 0 then -((v₀.q : ℂ) - 1)⁻¹ * ((ω ru)⁻¹ : ℂ) else ((ω ru)⁻¹ : ℂ) := by
    let s : ℤ := -((m + k : ℕ) : ℤ)
    let km : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![1, ϖ ^ (-s); 0, 1]
      (by simp [Matrix.det_fin_two])
    have hvs : Valued.v (ϖ ^ (-s)) ≤ WithZero.exp (-(m : ℤ)) := by
      rw [v_varpi_zpow, neg_neg, WithZero.exp_le_exp]; dsimp [s]; omega
    have hkm_mem : km ∈ New.localCongruence (Fin 2) v₀ (m - 1) := by
      have hkm01 : Valued.v (km.1 0 1) ≤ WithZero.exp (-(m : ℤ)) := by
        rw [show km.1 0 1 = ϖ ^ (-s) from rfl]; exact hvs
      refine ⟨mem_localIntGL_of_entries v₀ (by simp [km])
        (hkm01.trans (WithZero.exp_le_exp.mpr (by omega)))
        (by simp [km]) (by simp [km]) (by simp [km]),
        fun i j ↦ ?_⟩
      change Valued.v ((km.1 - 1) i j) ≤ WithZero.exp (-((m - 1).succ : ℤ))
      rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
      fin_cases i <;> fin_cases j
      · simp [km]
      · simpa [km, gl_mk''_val] using hkm01
      · simp [km]
      · simp [km]
    have heq_ds : (parabDs v₀ s)⁻¹ * parabγ₂ v₀ hr0 * parabDs v₀ s = scalarIntGL v₀ ru * km := by
      apply Units.ext
      rw [parab_conj_val v₀ hr0 s,
        show (New.uniformizer v₀ : K) = ϖ from rfl,
        show (scalarIntGL v₀ ru * km).1 = (ru.1 : K) • km.1 from scalar_gl_mul_eq _ _]
      refine mat_fin2_ext ?_ ?_ ?_ ?_ <;>
        simp only [km, gl_mk''_val, Matrix.smul_apply, smul_eq_mul, ru,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_zero, mul_one]
    rw [heq_ds, fGL2_eq_obSum v₀ m hm ω u hu c₀ ru ⟨km, hkm_mem⟩]
    let a₀₁ := IsLocalRing.residue R (congrShiftMat v₀ m hm ⟨km, hkm_mem⟩ 0 1)
    have hres_mat : resMatOfCongr v₀ m hm ⟨km, hkm_mem⟩ = !![0, a₀₁; 0, 0] := by
      refine mat_fin2_ext ?_ rfl ?_ ?_
      · change IsLocalRing.residue R (congrShiftMat v₀ m hm ⟨km, hkm_mem⟩ 0 0) = 0
        have h0 : congrShiftMat v₀ m hm ⟨km, hkm_mem⟩ 0 0 = 0 := Subtype.ext (by
          change ((km.1 - 1) 0 0) / ϖ ^ (m : ℤ) = 0; simp [km])
        rw [h0, map_zero]
      · change IsLocalRing.residue R (congrShiftMat v₀ m hm ⟨km, hkm_mem⟩ 1 0) = 0
        have h0 : congrShiftMat v₀ m hm ⟨km, hkm_mem⟩ 1 0 = 0 := Subtype.ext (by
          change ((km.1 - 1) 1 0) / ϖ ^ (m : ℤ) = 0; simp [km])
        rw [h0, map_zero]
      · change IsLocalRing.residue R (congrShiftMat v₀ m hm ⟨km, hkm_mem⟩ 1 1) = 0
        have h0 : congrShiftMat v₀ m hm ⟨km, hkm_mem⟩ 1 1 = 0 := Subtype.ext (by
          change ((km.1 - 1) 1 1) / ϖ ^ (m : ℤ) = 0; simp [km])
        rw [h0, map_zero]
    have h01_v : Valued.v ((congrShiftMat v₀ m hm ⟨km, hkm_mem⟩ 0 1 : R) : K) =
        WithZero.exp (-(k : ℤ)) := by
      change Valued.v (((km.1 - 1) 0 1) / ϖ ^ (m : ℤ)) = _
      rw [show ((km.1 - 1) 0 1) / ϖ ^ (m : ℤ) = ϖ ^ (-s) / ϖ ^ (m : ℤ) by
        simp [km]]
      rw [map_div₀, v_varpi_zpow, v_varpi_zpow, neg_neg, ← WithZero.exp_sub]
      congr 1; dsimp [s]; omega
    have ha01_iff : a₀₁ = 0 ↔ k ≠ 0 := by
      dsimp [a₀₁]; rw [residue_eq_zero_iff_v_lt_one, h01_v, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have hqm1 : (v₀.q : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast v₀.one_lt_q.ne')
    have hq0 : (v₀.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr v₀.q_ne_zero
    have hq1 : 1 ≤ v₀.q := le_of_lt v₀.one_lt_q
    rw [hres_mat, ObGL2_card v₀ c₀ hc₀]
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte]
      have ha01_ne : a₀₁ ≠ 0 := fun h ↦ absurd (ha01_iff.mp h) (by omega)
      have hmat : !![(0 : New.ResField v₀), a₀₁; 0, 0] =
          (0 : New.ResField v₀) • (1 : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) + !![0, a₀₁; 0, 0] := by
        refine mat_fin2_ext ?_ ?_ ?_ ?_ <;> simp
      rw [hmat, obSum_nilp v₀ u hu_ne c₀ hc₀ 0 ha01_ne, map_zero, toMul_zero, Units.val_one, inv_one, mul_one]
      push_cast [hq1]; field_simp [hq0, hqm1]
    · simp only [hk0, ↓reduceIte, ha01_iff.mpr hk0]
      have hmat : !![(0 : New.ResField v₀), 0; 0, 0] =
          (0 : New.ResField v₀) • (1 : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) := by
        refine mat_fin2_ext ?_ ?_ ?_ ?_ <;> simp
      rw [hmat, obSum_scalar v₀ u c₀ hc₀ 0, map_zero, toMul_zero, Units.val_one, inv_one, mul_one]
      push_cast [hq1]; field_simp [hq0, hqm1]
  let φ : ℕ → DoubleCoset.Quotient (parabZ v₀ hr0 : Set (GL (Fin 2) K)) (K_tree v₀ : Set (GL (Fin 2) K)) :=
    fun k ↦ parabEInt v₀ hr0 (-((m + k : ℕ) : ℤ))
  have hφ_inj : Function.Injective φ := fun k₁ k₂ h ↦ by
    have he := (parabEInt v₀ hr0).injective h; omega
  have hsupp : Function.support term ⊆ Set.range φ := by
    intro q hq
    obtain ⟨s, rfl⟩ := (parabEInt v₀ hr0).surjective q
    by_cases hs : s ≤ -(m : ℤ)
    · refine ⟨(-(s) - (m : ℤ)).toNat, ?_⟩
      dsimp [φ]; congr 1; omega
    · exfalso; apply hq
      dsimp [term]
      obtain ⟨_, hf⟩ := parabH_dc v₀ m hm ω u hu c₀ hr0 (parabEInt v₀ hr0 s) s rfl
      have hnotin : (parabDs v₀ s)⁻¹ * parabγ₂ v₀ hr0 * parabDs v₀ s ∉ H_GL2 v₀ m :=
        fun hmem ↦ hs ((hH_GL2_iff s).mp hmem)
      rw [hf, show fGL2 v₀ m hm ω u hu c₀ ((parabDs v₀ s)⁻¹ * parabγ₂ v₀ hr0 * parabDs v₀ s) = 0 from by
        rw [fGL2, dite_eq_right hnotin], mul_zero]
  have hterm_phi (k : ℕ) : term (φ k) =
      (((v₀.q : ℂ)⁻¹) ^ m * ((ω ru)⁻¹ : ℂ)) *
        (if k = 0 then -((v₀.q : ℂ) - 1)⁻¹ else ((v₀.q : ℂ)⁻¹) ^ k) := by
    dsimp only [term]
    obtain ⟨hH, hf⟩ := parabH_dc v₀ m hm ω u hu c₀ hr0 (φ k) (-((m + k : ℕ) : ℤ)) rfl
    rw [hH, hf, hweight_neg k, hf_eval k]
    by_cases hk0 : k = 0
    · subst hk0; simp; ring
    · simp [hk0, pow_add]; ring
  let g_nat : ℕ → ℂ := fun k ↦
    (((v₀.q : ℂ)⁻¹) ^ m * ((ω ru)⁻¹ : ℂ)) *
      (if k = 0 then -((v₀.q : ℂ) - 1)⁻¹ else ((v₀.q : ℂ)⁻¹) ^ k)
  have hhas_shift : HasSum (fun k : ℕ ↦ g_nat (k + 1)) (0 - g_nat 0) := by
    have h1 := (hasSum_inv_nat_pow_complex v₀.q v₀.one_lt_q).mul_left (((v₀.q : ℂ)⁻¹) ^ m * ((ω ru)⁻¹ : ℂ))
    have heq : 0 - g_nat 0 = (((v₀.q : ℂ)⁻¹) ^ m * ((ω ru)⁻¹ : ℂ)) * ((v₀.q : ℂ) - 1)⁻¹ := by
      dsimp [g_nat]; simp
    rw [← heq] at h1
    exact h1.congr_fun fun k ↦ by simp [g_nat]
  have hhas_nat : HasSum (fun k : ℕ ↦ term (φ k)) 0 := by
    have h1 : HasSum (fun k : ℕ ↦ g_nat (k + 1)) (0 - ∑ i ∈ Finset.range 1, g_nat i) := by
      simpa [Finset.sum_range_one] using hhas_shift
    exact ((hasSum_nat_add_iff' 1).mp h1).congr_fun fun k ↦ hterm_phi k
  have hhas_term : HasSum term 0 := (hφ_inj.hasSum_iff (Function.support_subset_iff'.mp hsupp)).mp hhas_nat
  exact ⟨hhas_term.tsum_eq, hhas_term.summable⟩

end OrbitalMatching

end Lib.HilbertGalois.LDM
