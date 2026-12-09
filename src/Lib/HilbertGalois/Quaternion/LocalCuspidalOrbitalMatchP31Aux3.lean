module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP20
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP31Aux2
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP13
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP29
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP31Aux1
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
lemma ell_match_case_k_shift_val (v₀ : New.FinPlace F)
    {t d : New.LocField v₀} (N : ℕ) (c₀ : New.LocInt v₀)
    (hc₀_val : Valued.v (c₀.1 ^ 2 + t * c₀.1 + d) = WithZero.exp (-(N : ℤ)))
    (hderiv_le : Valued.v (2 * c₀.1 + t) ≤ WithZero.exp (-(((N + 1) / 2 : ℕ) : ℤ)))
    (m : ℕ) (_hm1 : 1 ≤ m) (hmN : m ≤ N) (z : New.LocInt v₀) :
    Valued.v ((c₀.1 + z.1) ^ 2 + t * (c₀.1 + z.1) + d) ≤ WithZero.exp (-(m : ℤ)) ↔
      Valued.v (z : New.LocField v₀) ≤ WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ)) := by
  let K := New.LocField v₀
  let Q (r : K) : K := r ^ 2 + t * r + d
  have hQ_exp : Q (c₀.1 + z.1) = z.1 ^ 2 + (2 * c₀.1 + t) * z.1 + Q c₀.1 := by
    dsimp [Q]; ring
  change Valued.v (Q (c₀.1 + z.1)) ≤ WithZero.exp (-(m : ℤ)) ↔ _
  rw [hQ_exp]
  have h_lin_le (hz : Valued.v (z : K) ≤ WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ))) :
      Valued.v ((2 * c₀.1 + t) * z.1) ≤ WithZero.exp (-(m : ℤ)) := by
    rw [map_mul]
    calc Valued.v (2 * c₀.1 + t) * Valued.v (z : K)
        ≤ WithZero.exp (-(((N + 1) / 2 : ℕ) : ℤ)) * WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ)) :=
          mul_le_mul' hderiv_le hz
      _ = WithZero.exp (-(((N + 1) / 2 : ℕ) : ℤ) + -(((m + 1) / 2 : ℕ) : ℤ)) :=
          (WithZero.exp_add _ _).symm
      _ ≤ WithZero.exp (-(m : ℤ)) := WithZero.exp_le_exp.mpr (by omega)
  constructor
  · intro hle
    by_contra! hgt
    have hz0 : (z : K) ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hgt; exact absurd hgt (not_lt_of_ge zero_le)
    obtain ⟨wz, hwz⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hz0)
    rw [← hwz] at hgt
    have hwz_gt : -(((m + 1) / 2 : ℕ) : ℤ) < Multiplicative.toAdd wz := by
      change WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ)) < WithZero.exp (Multiplicative.toAdd wz) at hgt
      exact WithZero.exp_lt_exp.mp hgt
    have hv_z2 : Valued.v (z.1 ^ 2) = WithZero.exp (2 * Multiplicative.toAdd wz) := by
      rw [map_pow, ← hwz,
        show (wz : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd wz) from rfl,
        sq, ← WithZero.exp_add, two_mul]
    have hgt_m : WithZero.exp (-(m : ℤ)) < Valued.v (z.1 ^ 2) := by
      rw [hv_z2, WithZero.exp_lt_exp]; omega
    have hlin_lt : Valued.v ((2 * c₀.1 + t) * z.1) < Valued.v (z.1 ^ 2) := by
      rw [map_mul, hv_z2]
      calc Valued.v (2 * c₀.1 + t) * Valued.v (z : K)
          ≤ WithZero.exp (-(((N + 1) / 2 : ℕ) : ℤ)) * Valued.v (z : K) :=
            mul_le_mul_of_nonneg_right hderiv_le zero_le
        _ = WithZero.exp (-(((N + 1) / 2 : ℕ) : ℤ)) * WithZero.exp (Multiplicative.toAdd wz) := by
            rw [← hwz]; rfl
        _ = WithZero.exp (-(((N + 1) / 2 : ℕ) : ℤ) + Multiplicative.toAdd wz) :=
            (WithZero.exp_add _ _).symm
        _ < WithZero.exp (2 * Multiplicative.toAdd wz) := WithZero.exp_lt_exp.mpr (by omega)
    have hQc0_lt : Valued.v (Q c₀.1) < Valued.v (z.1 ^ 2) := by
      rw [hc₀_val, hv_z2, WithZero.exp_lt_exp]; omega
    have h_z2_eq : z.1 ^ 2 = (z.1 ^ 2 + (2 * c₀.1 + t) * z.1 + Q c₀.1) - ((2 * c₀.1 + t) * z.1 + Q c₀.1) := by ring
    have hlt_z2 : Valued.v (z.1 ^ 2) < Valued.v (z.1 ^ 2) := by
      nth_rw 1 [h_z2_eq]
      refine (Valuation.map_sub _ _ _).trans_lt (max_lt (hle.trans_lt hgt_m) ?_)
      exact (Valuation.map_add _ _ _).trans_lt (max_lt hlin_lt hQc0_lt)
    exact lt_irrefl _ hlt_z2
  · intro hz
    refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ (h_lin_le hz))) ?_)
    · rw [map_pow]
      calc Valued.v (z : K) ^ 2 ≤ WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ)) ^ 2 :=
            pow_le_pow_left₀ zero_le hz 2
        _ = WithZero.exp (2 * -(((m + 1) / 2 : ℕ) : ℤ)) := by
            rw [sq, ← WithZero.exp_add]; congr 1; omega
        _ ≤ WithZero.exp (-(m : ℤ)) := WithZero.exp_le_exp.mpr (by omega)
    · rw [hc₀_val]; exact WithZero.exp_le_exp.mpr (by omega)

omit [NumberField.IsTotallyReal F] in
lemma ell_match_case_k_sum_split (v₀ : New.FinPlace F) {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    (θ : K₂ˣ →* ℂˣ) {t d : New.LocField v₀}
    (ht_le : Valued.v t ≤ 1) (hd_val : Valued.v d = 1) (hd_ne : d ≠ 0)
    (N : ℕ) (c₀ : New.LocInt v₀)
    (hc₀_val : Valued.v (c₀.1 ^ 2 + t * c₀.1 + d) = WithZero.exp (-(N : ℤ)))
    (hderiv_le : Valued.v (2 * c₀.1 + t) ≤ WithZero.exp (-(((N + 1) / 2 : ℕ) : ℤ)))
    (m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N)
    [Fintype (New.LocInt v₀ ⧸ locIntPowIdeal v₀ m)]
    [Fintype (New.LocInt v₀ ⧸ locIntPowIdeal v₀ ((m + 1) / 2))]
    [Fintype (locIntPowIdeal v₀ ((m + 1) / 2) ⧸
      (locIntPowIdeal v₀ m).addSubgroupOf (locIntPowIdeal v₀ ((m + 1) / 2)))] :
    let K := New.LocField v₀
    let R := New.LocInt v₀
    let C : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, t] (by
      rw [Matrix.det_fin_two]; simpa using hd_ne)
    let j : ℕ := (m + 1) / 2
    let I_m := locIntPowIdeal v₀ m
    let I_j := locIntPowIdeal v₀ j
    (∑ q : R ⧸ I_m,
        localGL2Depth0TestFn v₀ K₂ θ
          ((aMat v₀ (m : ℤ) (q.out : K))⁻¹ * C * aMat v₀ (m : ℤ) (q.out : K))) =
      ∑ x : I_j ⧸ I_m.addSubgroupOf I_j,
        localGL2Depth0TestFn v₀ K₂ θ
          ((aMat v₀ (m : ℤ) ((c₀ + x.out.1 : R) : K))⁻¹ * C *
            aMat v₀ (m : ℤ) ((c₀ + x.out.1 : R) : K)) := by
  intro K R C j I_m I_j
  let f_GL2 := localGL2Depth0TestFn v₀ K₂ θ
  have hIm_Ij : I_m ≤ I_j := fun r (hr : Valued.v (r : K) ≤ _) =>
    hr.trans (WithZero.exp_le_exp.mpr (by omega))
  have heqv_sum :
      (∑ q : R ⧸ I_m,
          f_GL2 ((aMat v₀ (m : ℤ) (q.out : K))⁻¹ * C * aMat v₀ (m : ℤ) (q.out : K))) =
        ∑ q : R ⧸ I_m,
          f_GL2 ((aMat v₀ (m : ℤ) ((c₀ + q.out : R) : K))⁻¹ * C *
            aMat v₀ (m : ℤ) ((c₀ + q.out : R) : K)) := by
    rw [← Equiv.sum_comp (Equiv.addLeft (QuotientAddGroup.mk c₀))]
    refine Finset.sum_congr rfl fun q _ => ?_
    apply ell_match_rep_indep v₀ hdeg θ hd_ne m
    rw [Equiv.coe_addLeft]
    dsimp only
    rw [QuotientAddGroup.out_eq', QuotientAddGroup.mk_add, QuotientAddGroup.out_eq']
  rw [heqv_sum]
  let π_j : (R ⧸ I_m) → (R ⧸ I_j) := fun q =>
    Quotient.liftOn' q (fun r => QuotientAddGroup.mk r) fun r₁ r₂ hr =>
      QuotientAddGroup.eq.mpr (hIm_Ij (QuotientAddGroup.leftRel_apply.mp hr))
  have hπ_j_zero (q : R ⧸ I_m) : π_j q = 0 ↔ q.out ∈ I_j := by
    have hq : π_j q = QuotientAddGroup.mk q.out := by
      conv_lhs => rw [← QuotientAddGroup.out_eq' q]
      rfl
    rw [hq, QuotientAddGroup.eq_zero_iff]
  have hzero : ∀ q ∈ (Finset.univ : Finset (R ⧸ I_m)),
      q ∉ Finset.univ.filter (fun q => π_j q = 0) →
      f_GL2 ((aMat v₀ (m : ℤ) ((c₀ + q.out : R) : K))⁻¹ * C *
        aMat v₀ (m : ℤ) ((c₀ + q.out : R) : K)) = 0 := by
    intro q _ hnot
    have hq_ne : π_j q ≠ 0 := by simpa using hnot
    by_contra hnz
    have hle := (ell_match_mem_iff v₀ ht_le hd_val hd_ne m (c₀ + q.out)).mp
      (localGL2Depth0TestFn_supp v₀ θ _ hnz)
    exact hq_ne ((hπ_j_zero q).mpr ((ell_match_case_k_shift_val v₀ N c₀ hc₀_val hderiv_le m hm1 hmN q.out).mp hle))
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
  refine (Finset.sum_bij (fun (a : I_j ⧸ I_m.addSubgroupOf I_j) _ =>
      QuotientAddGroup.mk a.out.1) ?_ ?_ ?_ ?_).symm
  · intro a _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (QuotientAddGroup.mk a.out.1 : R ⧸ I_j) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact a.out.2
  · intro a₁ _ a₂ _ heq
    have hdiff : (-a₁.out + a₂.out : I_j).1 ∈ I_m := QuotientAddGroup.eq.mp heq
    rw [← QuotientAddGroup.out_eq' a₁, ← QuotientAddGroup.out_eq' a₂]
    exact QuotientAddGroup.eq.mpr hdiff
  · intro q hq
    have hmem : q.out ∈ I_j := (hπ_j_zero q).mp (Finset.mem_filter.mp hq).2
    let a : I_j ⧸ I_m.addSubgroupOf I_j := QuotientAddGroup.mk ⟨q.out, hmem⟩
    refine ⟨a, Finset.mem_univ _, ?_⟩
    have ha_out : -a.out + ⟨q.out, hmem⟩ ∈ I_m.addSubgroupOf I_j :=
      QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' a)
    conv_rhs => rw [← QuotientAddGroup.out_eq' q]
    exact QuotientAddGroup.eq.mpr (show (-a.out.1 + q.out : R) ∈ I_m from ha_out)
  · intro a _
    apply ell_match_rep_indep v₀ hdeg θ hd_ne m
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, QuotientAddGroup.out_eq']

omit [NumberField.IsTotallyReal F] in
lemma ell_match_case_k_m_mid (v₀ : New.FinPlace F) {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    (θ : K₂ˣ →* ℂˣ) {t d : New.LocField v₀}
    (ht_le : Valued.v t ≤ 1) (hd_val : Valued.v d = 1) (hd_ne : d ≠ 0)
    (r_kU : (New.ResField v₀)ˣ) (N : ℕ) (c₀ : New.LocInt v₀)
    (hc₀_val : Valued.v (c₀.1 ^ 2 + t * c₀.1 + d) = WithZero.exp (-(N : ℤ)))
    (hc₀_res : IsLocalRing.residue (New.LocInt v₀) c₀ = -r_kU.1)
    (hderiv_le : Valued.v (2 * c₀.1 + t) ≤ WithZero.exp (-(((N + 1) / 2 : ℕ) : ℤ)))
    (tR : New.LocInt v₀) (htR : tR.1 = t)
    (ht_rk : IsLocalRing.residue (New.LocInt v₀) tR = 2 * r_kU.1)
    [∀ m : ℕ, Fintype (New.LocInt v₀ ⧸ locIntPowIdeal v₀ m)]
    (m : ℕ) (hm1 : 1 ≤ m) (hm_lt : m < N) :
    let K := New.LocField v₀
    let R := New.LocInt v₀
    let k := New.ResField v₀
    let C : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, t] (by
      rw [Matrix.det_fin_two]; simpa using hd_ne)
    let α : ℂ := ((θ (Units.map (algebraMap k K₂).toMonoidHom r_kU))⁻¹ : ℂ)
    (∑ q : R ⧸ locIntPowIdeal v₀ m,
        localGL2Depth0TestFn v₀ K₂ θ
          ((aMat v₀ (m : ℤ) (q.out : K))⁻¹ * C * aMat v₀ (m : ℤ) (q.out : K))) =
      if Odd m then ((v₀.q : ℂ) ^ (m / 2)) * (((v₀.q : ℂ) - 1) * α) else 0 := by
  intro K R k C α
  have _ : Finite k := New.instFiniteResField v₀
  have _ : Module.Finite k K₂ := Module.finite_of_finrank_pos (by rw [hdeg]; norm_num)
  have _ : Finite K₂ := Module.finite_of_finite k
  let f_GL2 := localGL2Depth0TestFn v₀ K₂ θ
  let Q (r : K) : K := r ^ 2 + t * r + d
  let I_m := locIntPowIdeal v₀ m
  let j : ℕ := (m + 1) / 2
  let I_j := locIntPowIdeal v₀ j
  have hm_leN : m ≤ N := hm_lt.le
  have hIm_Ij : I_m ≤ I_j := fun r (hr : Valued.v (r : K) ≤ _) =>
    hr.trans (WithZero.exp_le_exp.mpr (by omega))
  have e_top : (R ⧸ I_m) ≃ ((⊤ : AddSubgroup R) ⧸ I_m.addSubgroupOf ⊤) :=
    (QuotientAddGroup.congr (I_m.addSubgroupOf ⊤) I_m (AddSubgroup.topEquiv (G := R))
      (by ext r; simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf]
          exact ⟨fun ⟨a, ha, hae⟩ => hae ▸ ha, fun hr => ⟨⟨r, trivial⟩, hr, rfl⟩⟩)).symm.toEquiv
  have e_prod : (R ⧸ I_m) ≃ (I_j ⧸ I_m.addSubgroupOf I_j) × (R ⧸ I_j) :=
    e_top.trans ((addSubgroup_quotient_equiv_prod I_m I_j ⊤ hIm_Ij le_top).trans
      (Equiv.prodCongr (Equiv.refl _)
        ((QuotientAddGroup.congr (I_j.addSubgroupOf ⊤) I_j (AddSubgroup.topEquiv (G := R))
          (by ext r; simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf]
              exact ⟨fun ⟨a, ha, hae⟩ => hae ▸ ha, fun hr => ⟨⟨r, trivial⟩, hr, rfl⟩⟩)).toEquiv)))
  let f_inj : (I_j ⧸ I_m.addSubgroupOf I_j) → R ⧸ I_m := fun x => e_prod.symm (x, 0)
  have : Finite (I_j ⧸ I_m.addSubgroupOf I_j) :=
    Finite.of_injective f_inj fun a b h => (Prod.ext_iff.mp (e_prod.symm.injective h)).1
  let : Fintype (I_j ⧸ I_m.addSubgroupOf I_j) := Fintype.ofFinite _
  rw [ell_match_case_k_sum_split v₀ hdeg θ ht_le hd_val hd_ne N c₀ hc₀_val hderiv_le m hm1 hm_leN]
  change (∑ x : I_j ⧸ I_m.addSubgroupOf I_j,
      f_GL2 ((aMat v₀ (m : ℤ) ((c₀ + x.out.1 : R) : K))⁻¹ * C *
        aMat v₀ (m : ℤ) ((c₀ + x.out.1 : R) : K))) = _
  have h_m_eval (z : R) (hz : Valued.v (z : K) ≤ WithZero.exp (-(j : ℤ))) :
      f_GL2 ((aMat v₀ (m : ℤ) ((c₀ + z : R) : K))⁻¹ * C * aMat v₀ (m : ℤ) ((c₀ + z : R) : K)) =
        if Valued.v (Q (c₀.1 + z.1)) < WithZero.exp (-(m : ℤ)) then ((v₀.q : ℂ) - 1) * α else -α := by
    have ht_rk' : IsLocalRing.residue R ⟨t, New.mem_LocInt.mpr ht_le⟩ = 2 * r_kU.1 := by
      have heq : (⟨t, New.mem_LocInt.mpr ht_le⟩ : R) = tR := Subtype.ext htR.symm
      rw [heq, ht_rk]
    exact ell_match_case_k_m_eval v₀ θ ht_le hd_val hd_ne r_kU c₀ hc₀_res ht_rk' m hm1 z
      (hz.trans_lt (WithZero.exp_lt_exp.mpr (by omega)))
      ((ell_match_case_k_shift_val v₀ N c₀ hc₀_val hderiv_le m hm1 hm_leN z).mpr hz)
  by_cases hodd : Odd m
  · simp only [hodd, ↓reduceIte]
    have heval_all (x : I_j ⧸ I_m.addSubgroupOf I_j) :
        f_GL2 ((aMat v₀ (m : ℤ) ((c₀ + x.out.1 : R) : K))⁻¹ * C *
          aMat v₀ (m : ℤ) ((c₀ + x.out.1 : R) : K)) = ((v₀.q : ℂ) - 1) * α := by
      rw [h_m_eval x.out.1 x.out.2]
      have hlt_m : Valued.v (Q (c₀.1 + x.out.1.1)) < WithZero.exp (-(m : ℤ)) := by
        have hj_eq : j = m / 2 + 1 := by
          obtain ⟨k_o, rfl⟩ := hodd; dsimp [j]; omega
        have hQ_exp : Q (c₀.1 + x.out.1.1) =
            x.out.1.1 ^ 2 + (2 * c₀.1 + t) * x.out.1.1 + Q c₀.1 := by dsimp [Q]; ring
        rw [hQ_exp]
        refine (Valuation.map_add _ _ _).trans_lt (max_lt ((Valuation.map_add _ _ _).trans_lt
          (max_lt ?_ ?_)) ?_)
        · rw [map_pow]
          calc Valued.v (x.out.1.1 : K) ^ 2
              ≤ WithZero.exp (-(j : ℤ)) ^ 2 := pow_le_pow_left₀ zero_le x.out.2 2
            _ = WithZero.exp (2 * -(j : ℤ)) := by rw [sq, ← WithZero.exp_add]; congr 1; omega
            _ < WithZero.exp (-(m : ℤ)) := WithZero.exp_lt_exp.mpr (by omega)
        · rw [map_mul]
          calc Valued.v (2 * c₀.1 + t) * Valued.v (x.out.1.1 : K)
              ≤ WithZero.exp (-(((N + 1) / 2 : ℕ) : ℤ)) * WithZero.exp (-(j : ℤ)) :=
                mul_le_mul' hderiv_le x.out.2
            _ = WithZero.exp (-(((N + 1) / 2 : ℕ) : ℤ) + -(j : ℤ)) :=
                (WithZero.exp_add _ _).symm
            _ < WithZero.exp (-(m : ℤ)) := WithZero.exp_lt_exp.mpr (by omega)
        · rw [hc₀_val]; exact WithZero.exp_lt_exp.mpr (by omega)
      exact ite_eq_left_iff.mpr fun h => absurd hlt_m h
    simp_rw [heval_all, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    have hcard_mul : Nat.card (I_j ⧸ I_m.addSubgroupOf I_j) * Nat.card (R ⧸ I_j) =
        Nat.card (R ⧸ I_m) := by
      rw [← Nat.card_prod, ← Nat.card_congr e_prod]
    rw [(card_fin_locInt_mod_pi_pow v₀ j).2, (card_fin_locInt_mod_pi_pow v₀ m).2] at hcard_mul
    have hj_sub : m - j = m / 2 := by
      obtain ⟨k_o, rfl⟩ := hodd; dsimp [j]; omega
    have hcard_ij : Nat.card (I_j ⧸ I_m.addSubgroupOf I_j) = v₀.q ^ (m / 2) := by
      have hpow_eq : v₀.q ^ (m / 2) * v₀.q ^ j = v₀.q ^ m := by
        rw [← pow_add, show m / 2 + j = m by omega]
      exact Nat.eq_of_mul_eq_mul_right (pow_pos (by have := v₀.one_lt_q; omega) j)
        (hcard_mul.trans hpow_eq.symm)
    rw [hcard_ij, Nat.cast_pow]
  · simp only [hodd, ↓reduceIte]
    have heven : Even m := Nat.not_odd_iff_even.mp hodd
    obtain ⟨i, hi_eq⟩ := heven
    have hj_eq : j = i := by dsimp [j]; omega
    have hi_pos : 1 ≤ i := by omega
    have hI_le2 : I_m ≤ locIntPowIdeal v₀ (j + 1) := fun r (hr : Valued.v (r : K) ≤ _) =>
      hr.trans (WithZero.exp_le_exp.mpr (by omega))
    have hI_le3 : locIntPowIdeal v₀ (j + 1) ≤ I_j := fun r (hr : Valued.v (r : K) ≤ _) =>
      hr.trans (WithZero.exp_le_exp.mpr (by omega))
    let I_j1 := locIntPowIdeal v₀ (j + 1)
    let e_step := addSubgroup_quotient_equiv_prod I_m I_j1 I_j hI_le2 hI_le3
    have : Finite (I_j1 ⧸ I_m.addSubgroupOf I_j1) :=
      Finite.of_injective (fun a => e_step.symm (a, 0))
        fun a b h => (Prod.ext_iff.mp (e_step.symm.injective h)).1
    let : Fintype (I_j1 ⧸ I_m.addSubgroupOf I_j1) := Fintype.ofFinite _
    have : Finite (I_j ⧸ I_j1.addSubgroupOf I_j) :=
      Finite.of_injective (fun b => e_step.symm (0, b))
        fun a b h => (Prod.ext_iff.mp (e_step.symm.injective h)).2
    let : Fintype (I_j ⧸ I_j1.addSubgroupOf I_j) := Fintype.ofFinite _
    rw [← Equiv.sum_comp e_step.symm, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h_fib (b : I_j ⧸ I_j1.addSubgroupOf I_j) :
        f_GL2 ((aMat v₀ (m : ℤ) ((c₀ + (e_step.symm (a, b)).out.1 : R) : K))⁻¹ * C *
          aMat v₀ (m : ℤ) ((c₀ + (e_step.symm (a, b)).out.1 : R) : K)) =
          if b = 0 then ((v₀.q : ℂ) - 1) * α else -α := by
      set z := (e_step.symm (a, b)).out.1
      have hz_j : Valued.v (z : K) ≤ WithZero.exp (-(j : ℤ)) := (e_step.symm (a, b)).out.2
      rw [h_m_eval z hz_j]
      have hlt_iff : Valued.v (Q (c₀.1 + z.1)) < WithZero.exp (-(m : ℤ)) ↔ b = 0 := by
        have hb_iff : b = 0 ↔ z ∈ I_j1 := by
          have h1 : (QuotientAddGroup.mk (e_step.symm (a, b)).out :
              I_j ⧸ I_j1.addSubgroupOf I_j) = b :=
            congrArg Prod.snd (e_step.apply_symm_apply (a, b))
          rw [← h1, QuotientAddGroup.eq_zero_iff]
          rfl
        rw [hb_iff]
        have hQ_exp : Q (c₀.1 + z.1) = z.1 ^ 2 + (2 * c₀.1 + t) * z.1 + Q c₀.1 := by dsimp [Q]; ring
        have hlin_lt : Valued.v ((2 * c₀.1 + t) * z.1) < WithZero.exp (-(m : ℤ)) := by
          rw [map_mul]
          calc Valued.v (2 * c₀.1 + t) * Valued.v (z : K)
              ≤ WithZero.exp (-(((N + 1) / 2 : ℕ) : ℤ)) * WithZero.exp (-(j : ℤ)) :=
                mul_le_mul' hderiv_le hz_j
            _ = WithZero.exp (-(((N + 1) / 2 : ℕ) : ℤ) + -(j : ℤ)) :=
                (WithZero.exp_add _ _).symm
            _ < WithZero.exp (-(m : ℤ)) := WithZero.exp_lt_exp.mpr (by omega)
        have hQc0_lt : Valued.v (Q c₀.1) < WithZero.exp (-(m : ℤ)) := by
          rw [hc₀_val, WithZero.exp_lt_exp]; omega
        rw [hQ_exp]
        constructor
        · intro hlt
          by_contra hnot
          have hz_gt : WithZero.exp (-((j + 1 : ℕ) : ℤ)) < Valued.v (z : K) := not_le.mp hnot
          have hz0 : (z : K) ≠ 0 := fun h0 => by
            rw [h0, map_zero] at hz_gt; exact absurd hz_gt (not_lt_of_ge zero_le)
          obtain ⟨wz, hwz⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hz0)
          rw [← hwz] at hz_gt hz_j
          have hwz_eq : Multiplicative.toAdd wz = -(j : ℤ) := by
            have h1 : -((j + 1 : ℕ) : ℤ) < Multiplicative.toAdd wz :=
              WithZero.exp_lt_exp.mp hz_gt
            have h2 : Multiplicative.toAdd wz ≤ -(j : ℤ) := WithZero.exp_le_exp.mp hz_j
            omega
          have hz2_val : Valued.v (z.1 ^ 2) = WithZero.exp (-(m : ℤ)) := by
            rw [map_pow, ← hwz,
              show (wz : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd wz) from rfl,
              sq, ← WithZero.exp_add, hwz_eq]
            congr 1; omega
          have h_z2_eq : z.1 ^ 2 = (z.1 ^ 2 + (2 * c₀.1 + t) * z.1 + Q c₀.1) - ((2 * c₀.1 + t) * z.1 + Q c₀.1) := by ring
          have hlt_m : Valued.v (z.1 ^ 2) < WithZero.exp (-(m : ℤ)) := by
            nth_rw 1 [h_z2_eq]
            exact (Valuation.map_sub _ _ _).trans_lt (max_lt hlt
              ((Valuation.map_add _ _ _).trans_lt (max_lt hlin_lt hQc0_lt)))
          rw [hz2_val] at hlt_m
          exact lt_irrefl _ hlt_m
        · intro hz_j1
          refine (Valuation.map_add _ _ _).trans_lt (max_lt ((Valuation.map_add _ _ _).trans_lt
            (max_lt ?_ hlin_lt)) hQc0_lt)
          rw [map_pow]
          calc Valued.v (z : K) ^ 2
              ≤ WithZero.exp (-((j + 1 : ℕ) : ℤ)) ^ 2 := pow_le_pow_left₀ zero_le hz_j1 2
            _ = WithZero.exp (2 * -((j + 1 : ℕ) : ℤ)) := by rw [sq, ← WithZero.exp_add]; congr 1; omega
            _ < WithZero.exp (-(m : ℤ)) := WithZero.exp_lt_exp.mpr (by omega)
      simp only [hlt_iff]
    simp_rw [h_fib]
    have hsum_0 : (∑ b : I_j ⧸ I_j1.addSubgroupOf I_j,
        if b = 0 then ((v₀.q : ℂ) - 1) * α else -α) =
        ((v₀.q : ℂ) - 1) * α + ((Fintype.card (I_j ⧸ I_j1.addSubgroupOf I_j) - 1 : ℕ) : ℂ) * (-α) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : I_j ⧸ I_j1.addSubgroupOf I_j)),
        ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      congr 1
      have hrest : ∀ b ∈ Finset.univ.erase (0 : I_j ⧸ I_j1.addSubgroupOf I_j),
          (if b = 0 then ((v₀.q : ℂ) - 1) * α else -α) = -α := fun b hb =>
        ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_erase.mp hb).1
      rw [Finset.sum_congr rfl hrest, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul]
    have hcard_step : Fintype.card (I_j ⧸ I_j1.addSubgroupOf I_j) = v₀.q := by
      have e_mid := addSubgroup_quotient_equiv_prod I_j1 I_j ⊤ hI_le3 le_top
      have e_r1 : (R ⧸ I_j1) ≃ ((⊤ : AddSubgroup R) ⧸ I_j1.addSubgroupOf ⊤) :=
        (QuotientAddGroup.congr (I_j1.addSubgroupOf ⊤) I_j1 (AddSubgroup.topEquiv (G := R))
          (by ext r; simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf]
              exact ⟨fun ⟨a, ha, hae⟩ => hae ▸ ha, fun hr => ⟨⟨r, trivial⟩, hr, rfl⟩⟩)).symm.toEquiv
      have e_r2 : ((⊤ : AddSubgroup R) ⧸ I_j.addSubgroupOf ⊤) ≃ (R ⧸ I_j) :=
        (QuotientAddGroup.congr (I_j.addSubgroupOf ⊤) I_j (AddSubgroup.topEquiv (G := R))
          (by ext r; simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf]
              exact ⟨fun ⟨a, ha, hae⟩ => hae ▸ ha, fun hr => ⟨⟨r, trivial⟩, hr, rfl⟩⟩)).toEquiv
      have e_tot := e_r1.trans (e_mid.trans (Equiv.prodCongr (Equiv.refl _) e_r2))
      have hc := Nat.card_congr e_tot
      rw [Nat.card_prod, (card_fin_locInt_mod_pi_pow v₀ (j + 1)).2,
        (card_fin_locInt_mod_pi_pow v₀ j).2, pow_succ', Nat.card_eq_fintype_card] at hc
      exact Nat.eq_of_mul_eq_mul_right (pow_pos (by have := v₀.one_lt_q; omega) j) hc.symm
    rw [hsum_0, hcard_step, Nat.cast_sub (by have := v₀.one_lt_q; omega), Nat.cast_one]
    ring

end EllMatch

end Lib.HilbertGalois.LCO
