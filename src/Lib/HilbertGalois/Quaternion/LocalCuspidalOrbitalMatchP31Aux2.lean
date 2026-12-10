module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP20
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP31Aux1
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP13
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP28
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
lemma ell_match_sum_step1 (v₀ : New.FinPlace F) {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    (θ : K₂ˣ →* ℂˣ) {t d : New.LocField v₀}
    (ht_le : Valued.v t ≤ 1) (hd_val : Valued.v d = 1) (hd_ne : d ≠ 0)
    (M_bd : ℕ) [∀ m : ℕ, Fintype (New.LocInt v₀ ⧸ locIntPowIdeal v₀ m)]
    (hdisc_lb : ∀ y : New.LocField v₀, Valued.v (4 * d - t ^ 2) ≤ Valued.v (y ^ 2 + t * y + d))
    (hM_bd_lt : WithZero.exp (-(M_bd : ℤ)) < Valued.v (4 * d - t ^ 2)) :
    let K := New.LocField v₀
    let R := New.LocInt v₀
    let C : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, t] (by
      rw [Matrix.det_fin_two]; simpa using hd_ne)
    localGL2TreeOrbitalFn v₀ (localGL2Depth0TestFn v₀ K₂ θ) C =
      ∑ m ∈ Finset.range (M_bd + 1),
        ∑ q : R ⧸ locIntPowIdeal v₀ m,
          localGL2Depth0TestFn v₀ K₂ θ
            ((aMat v₀ (m : ℤ) (q.out : K))⁻¹ * C * aMat v₀ (m : ℤ) (q.out : K)) := by
  intro K R C
  let G := GL (Fin 2) K
  let Kt := K_tree v₀
  let f_GL2 := localGL2Depth0TestFn v₀ K₂ θ
  let ϖ : K := New.uniformizer v₀
  have hϖ_val : Valued.v (New.uniformizer v₀ : K) = WithZero.exp (-1) := New.v_uniformizer v₀
  obtain ⟨e_cos, he_cos⟩ := gl2_tree_cosets_equiv v₀
  have hcos_rep (m : ℤ) (y : K) :
      f_GL2 ((e_cos ⟨m, QuotientAddGroup.mk y⟩).out⁻¹ * C * (e_cos ⟨m, QuotientAddGroup.mk y⟩).out) =
        f_GL2 ((aMat v₀ m y)⁻¹ * C * aMat v₀ m y) := by
    have hk_mem : (aMat v₀ m y)⁻¹ * (e_cos ⟨m, QuotientAddGroup.mk y⟩).out ∈ Kt := by
      apply QuotientGroup.eq.mp
      rw [QuotientGroup.out_eq', he_cos]
    have hconj : (e_cos ⟨m, QuotientAddGroup.mk y⟩).out⁻¹ * C * (e_cos ⟨m, QuotientAddGroup.mk y⟩).out =
        ((aMat v₀ m y)⁻¹ * (e_cos ⟨m, QuotientAddGroup.mk y⟩).out)⁻¹ *
          ((aMat v₀ m y)⁻¹ * C * aMat v₀ m y) *
          ((aMat v₀ m y)⁻¹ * (e_cos ⟨m, QuotientAddGroup.mk y⟩).out) := by group
    rw [hconj]
    exact localGL2Depth0TestFn_conj_K_tree v₀ hdeg θ hk_mem _
  let emb : (Σ m : Fin (M_bd + 1), R ⧸ locIntPowIdeal v₀ m.1) →
      (Σ m : ℤ, K ⧸ locFieldPowSubgroup v₀ m) :=
    fun ⟨m, q⟩ => ⟨(m.1 : ℤ), QuotientAddGroup.mk (q.out : K)⟩
  have hemb_inj : Function.Injective emb := by
    rintro ⟨m₁, q₁⟩ ⟨m₂, q₂⟩ h
    have hm_eq : (m₁.1 : ℤ) = (m₂.1 : ℤ) := congrArg Sigma.fst h
    have hm : m₁ = m₂ := Fin.ext (by omega)
    subst hm
    have hq_eq : (QuotientAddGroup.mk (q₁.out : K) : K ⧸ locFieldPowSubgroup v₀ (m₁.1 : ℤ)) =
        QuotientAddGroup.mk (q₂.out : K) := by
      have hs := Sigma.ext_iff.mp h
      exact eq_of_heq hs.2
    rw [QuotientAddGroup.eq] at hq_eq
    have hq_mem : (-q₁.out + q₂.out : R) ∈ locIntPowIdeal v₀ m₁.1 := hq_eq
    have hq' : q₁ = q₂ := by
      rw [← QuotientAddGroup.out_eq' q₁, ← QuotientAddGroup.out_eq' q₂]
      exact QuotientAddGroup.eq.mpr hq_mem
    rw [hq']
  have hF_zero : ∀ p : (Σ m : ℤ, K ⧸ locFieldPowSubgroup v₀ m),
      p ∉ Finset.univ.image emb →
        f_GL2 ((e_cos p).out⁻¹ * C * (e_cos p).out) = 0 := by
    intro ⟨m, qy⟩ hp_not
    induction qy using QuotientAddGroup.induction_on with | _ y =>
    rw [hcos_rep]
    by_contra hnz
    have hmem := New.mem_intGL.mp (localGL2Depth0TestFn_supp v₀ θ _ hnz)
    have hm0 : 0 ≤ m := by
      by_contra! hm_lt
      have h10 : Valued.v (((aMat v₀ m y)⁻¹ * C * aMat v₀ m y).1 1 0) ≤ 1 :=
        New.mem_LocInt.mp (hmem.1 1 0)
      rw [ell_match_conj_C v₀ hd_ne] at h10
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_zpow₀, hϖ_val,
        withZero_exp_zpow, show m * -1 = -m from by ring] at h10
      exact (not_le_of_gt (WithZero.exp_lt_exp.mpr (by omega))) h10
    have hy_le : Valued.v y ≤ 1 := by
      have h00 : Valued.v (((aMat v₀ m y)⁻¹ * C * aMat v₀ m y).1 0 0) ≤ 1 :=
        New.mem_LocInt.mp (hmem.1 0 0)
      rw [ell_match_conj_C v₀ hd_ne] at h00
      simpa using h00
    let mN : ℕ := m.toNat
    have hmN : (mN : ℤ) = m := Int.toNat_of_nonneg hm0
    let yR : R := ⟨y, New.mem_LocInt.mpr hy_le⟩
    have hm_le_bd : mN ≤ M_bd := by
      have hmem_mN : (aMat v₀ (mN : ℤ) yR.1)⁻¹ * C * aMat v₀ (mN : ℤ) yR.1 ∈ New.localIntGL (Fin 2) v₀ := by
        rw [hmN]
        exact localGL2Depth0TestFn_supp v₀ θ _ hnz
      have h01 := (ell_match_mem_iff v₀ ht_le hd_val hd_ne mN yR).mp hmem_mN
      have hlt : WithZero.exp (-(M_bd : ℤ)) < WithZero.exp (-(mN : ℤ)) :=
        hM_bd_lt.trans_le ((hdisc_lb yR.1).trans h01)
      rw [WithZero.exp_lt_exp] at hlt
      omega
    apply hp_not
    rw [Finset.mem_image]
    let mF : Fin (M_bd + 1) := ⟨mN, by omega⟩
    let qR : R ⧸ locIntPowIdeal v₀ mN := QuotientAddGroup.mk yR
    refine ⟨⟨mF, qR⟩, Finset.mem_univ _, ?_⟩
    dsimp only [emb]
    have hq_eq : (⟨(mN : ℤ), QuotientAddGroup.mk (qR.out : K)⟩ :
          Σ n : ℤ, K ⧸ locFieldPowSubgroup v₀ n) =
        ⟨(mN : ℤ), QuotientAddGroup.mk (yR : K)⟩ := by
      congr 1
      apply QuotientAddGroup.eq.mpr
      have hout : (-qR.out + yR : R) ∈ locIntPowIdeal v₀ mN :=
        QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' qR)
      exact hout
    exact hq_eq.trans (congrArg (fun n : ℤ =>
      (⟨n, QuotientAddGroup.mk y⟩ : Σ k : ℤ, K ⧸ locFieldPowSubgroup v₀ k)) hmN)
  change (∑' q : G ⧸ Kt, f_GL2 (q.out⁻¹ * C * q.out)) = _
  rw [← Equiv.tsum_eq e_cos, tsum_eq_sum hF_zero,
    Finset.sum_image (fun a _ b _ h => hemb_inj h), Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range (fun m => ∑ q : R ⧸ locIntPowIdeal v₀ m,
    f_GL2 ((aMat v₀ (m : ℤ) (q.out : K))⁻¹ * C * aMat v₀ (m : ℤ) (q.out : K)))]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun q _ => ?_
  exact hcos_rep (m.1 : ℤ) (q.out : K)

omit [NumberField.IsTotallyReal F] in
lemma ell_match_rep_indep (v₀ : New.FinPlace F) {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    (θ : K₂ˣ →* ℂˣ) {t d : New.LocField v₀} (hd_ne : d ≠ 0)
    (m : ℕ) (r₁ r₂ : New.LocInt v₀)
    (hr : (QuotientAddGroup.mk r₁ : New.LocInt v₀ ⧸ locIntPowIdeal v₀ m) = QuotientAddGroup.mk r₂) :
    let K := New.LocField v₀
    let C : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, t] (by
      rw [Matrix.det_fin_two]; simpa using hd_ne)
    localGL2Depth0TestFn v₀ K₂ θ ((aMat v₀ (m : ℤ) (r₁ : K))⁻¹ * C * aMat v₀ (m : ℤ) (r₁ : K)) =
      localGL2Depth0TestFn v₀ K₂ θ ((aMat v₀ (m : ℤ) (r₂ : K))⁻¹ * C * aMat v₀ (m : ℤ) (r₂ : K)) := by
  intro K C
  obtain ⟨e_cos, he_cos⟩ := gl2_tree_cosets_equiv v₀
  have hcos_eq : (QuotientGroup.mk (aMat v₀ (m : ℤ) (r₁ : K)) : GL (Fin 2) K ⧸ K_tree v₀) =
      QuotientGroup.mk (aMat v₀ (m : ℤ) (r₂ : K)) := by
    rw [← he_cos, ← he_cos]
    congr 2
    have hr' : (-r₁ + r₂ : New.LocInt v₀) ∈ locIntPowIdeal v₀ m := QuotientAddGroup.eq.mp hr
    exact QuotientAddGroup.eq.mpr hr'
  have hk_mem : (aMat v₀ (m : ℤ) (r₁ : K))⁻¹ * aMat v₀ (m : ℤ) (r₂ : K) ∈ K_tree v₀ :=
    QuotientGroup.eq.mp hcos_eq
  have hconj : (aMat v₀ (m : ℤ) (r₂ : K))⁻¹ * C * aMat v₀ (m : ℤ) (r₂ : K) =
      ((aMat v₀ (m : ℤ) (r₁ : K))⁻¹ * aMat v₀ (m : ℤ) (r₂ : K))⁻¹ *
        ((aMat v₀ (m : ℤ) (r₁ : K))⁻¹ * C * aMat v₀ (m : ℤ) (r₁ : K)) *
        ((aMat v₀ (m : ℤ) (r₁ : K))⁻¹ * aMat v₀ (m : ℤ) (r₂ : K)) := by group
  rw [hconj]
  exact (localGL2Depth0TestFn_conj_K_tree v₀ hdeg θ hk_mem _).symm

omit [NumberField.IsTotallyReal F] in
lemma ell_match_case_k_c0_exists (v₀ : New.FinPlace F)
    {t d : New.LocField v₀} (ht_le : Valued.v t ≤ 1)
    (M_bd : ℕ) (hdisc_ne : 4 * d - t ^ 2 ≠ 0)
    (hdisc_lb : ∀ y : New.LocField v₀, Valued.v (4 * d - t ^ 2) ≤ Valued.v (y ^ 2 + t * y + d))
    (hM_bd_lt : WithZero.exp (-(M_bd : ℤ)) < Valued.v (4 * d - t ^ 2))
    (r_k : New.ResField v₀)
    (tR : New.LocInt v₀) (dR : (New.LocInt v₀)ˣ) (htR : tR.1 = t) (hdR : dR.1.1 = d)
    (ht_rk : IsLocalRing.residue (New.LocInt v₀) tR = 2 * r_k)
    (hd_rk : IsLocalRing.residue (New.LocInt v₀) dR.1 = r_k ^ 2)
    (h1_mem_Q : ∃ c : New.LocInt v₀, Valued.v (c.1 ^ 2 + t * c.1 + d) ≤ WithZero.exp (-(1 : ℤ))) :
    let R := New.LocInt v₀
    let Q : New.LocField v₀ → New.LocField v₀ := fun r => r ^ 2 + t * r + d
    ∃ (N : ℕ) (c₀ : R), 1 ≤ N ∧ N ≤ M_bd ∧
      (∀ c : R, WithZero.exp (-(N : ℤ)) ≤ Valued.v (Q c.1)) ∧
      Valued.v (Q c₀.1) = WithZero.exp (-(N : ℤ)) ∧
      IsLocalRing.residue R c₀ = -r_k ∧
      Valued.v (2 * c₀.1 + t) ≤ WithZero.exp (-(((N + 1) / 2 : ℕ) : ℤ)) := by
  intro R Q
  let K := New.LocField v₀
  let S_N : Finset ℕ := (Finset.range (M_bd + 1)).filter
    (fun n => ∃ c : R, Valued.v (Q c.1) ≤ WithZero.exp (-(n : ℤ)))
  have h1_SN : 1 ∈ S_N := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by
      have h0_lt : WithZero.exp (-(M_bd : ℤ)) < WithZero.exp (-(1 : ℤ)) := by
        obtain ⟨c, hc⟩ := h1_mem_Q
        exact hM_bd_lt.trans_le ((hdisc_lb c.1).trans hc)
      rw [WithZero.exp_lt_exp] at h0_lt
      omega), h1_mem_Q⟩
  let N : ℕ := S_N.max' ⟨1, h1_SN⟩
  have hN_mem : N ∈ S_N := S_N.max'_mem ⟨1, h1_SN⟩
  have hN_ge1 : 1 ≤ N := Finset.le_max' S_N 1 h1_SN
  have hN_le_bd : N ≤ M_bd := by
    have := (Finset.mem_filter.mp hN_mem).1
    rw [Finset.mem_range] at this; omega
  obtain ⟨c₀, hc₀_le⟩ := (Finset.mem_filter.mp hN_mem).2
  have hc₀_min (c : R) : WithZero.exp (-(N : ℤ)) ≤ Valued.v (Q c.1) := by
    by_contra! hlt
    have hc_ne : Q c.1 ≠ 0 := fun h0 => by
      have h0_lt := hdisc_lb c.1
      dsimp [Q] at h0
      rw [h0, map_zero, nonpos_iff_eq_zero, Valued.v.zero_iff] at h0_lt
      exact hdisc_ne h0_lt
    obtain ⟨w, hw⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hc_ne)
    rw [← hw] at hlt
    have hw_lt : Multiplicative.toAdd w < -(N : ℤ) := by
      change WithZero.exp (Multiplicative.toAdd w) < WithZero.exp (-(N : ℤ)) at hlt
      exact WithZero.exp_lt_exp.mp hlt
    have hN1_mem : N + 1 ∈ S_N := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, c, ?_⟩
      · have hbd' : WithZero.exp (-(M_bd : ℤ)) < WithZero.exp (-((N + 1 : ℕ) : ℤ)) := by
          refine hM_bd_lt.trans_le ((hdisc_lb c.1).trans ?_)
          change Valued.v (Q c.1) ≤ _
          rw [← hw]
          change WithZero.exp (Multiplicative.toAdd w) ≤ WithZero.exp (-((N + 1 : ℕ) : ℤ))
          exact WithZero.exp_le_exp.mpr (by omega)
        rw [WithZero.exp_lt_exp] at hbd'
        omega
      · rw [← hw]
        change WithZero.exp (Multiplicative.toAdd w) ≤ WithZero.exp (-((N + 1 : ℕ) : ℤ))
        exact WithZero.exp_le_exp.mpr (by omega)
    have hle := Finset.le_max' S_N (N + 1) hN1_mem
    omega
  have hc₀_val : Valued.v (Q c₀.1) = WithZero.exp (-(N : ℤ)) := le_antisymm hc₀_le (hc₀_min c₀)
  have hc₀_res : IsLocalRing.residue R c₀ = -r_k := by
    have hc0_lt : Valued.v (Q c₀.1) < 1 := by
      rw [hc₀_val]; exact WithZero.exp_lt_exp.mpr (by omega)
    have h0 : IsLocalRing.residue R ⟨Q c₀.1, New.mem_LocInt.mpr hc0_lt.le⟩ = 0 :=
      (locInt_residue_eq_zero_iff v₀ _).mpr hc0_lt
    have heq : (⟨Q c₀.1, New.mem_LocInt.mpr hc0_lt.le⟩ : R) = c₀ ^ 2 + tR * c₀ + dR.1 := by
      apply Subtype.ext; simp [Q, htR, hdR]
    rw [heq, map_add, map_add, map_pow, map_mul] at h0
    change (IsLocalRing.residue R c₀) ^ 2 + IsLocalRing.residue R tR * (IsLocalRing.residue R c₀) +
      IsLocalRing.residue R dR.1 = 0 at h0
    rw [ht_rk, hd_rk] at h0
    have hsq0 : (IsLocalRing.residue R c₀ + r_k) ^ 2 = 0 := by linear_combination h0
    exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hsq0)
  have hderiv_le : Valued.v (2 * c₀.1 + t) ≤ WithZero.exp (-(((N + 1) / 2 : ℕ) : ℤ)) := by
    by_contra! hgt
    have hd_ne0 : 2 * c₀.1 + t ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hgt; exact absurd hgt (not_lt_of_ge zero_le)
    obtain ⟨w, hw⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hd_ne0)
    rw [← hw] at hgt
    have hw_gt : -(((N + 1) / 2 : ℕ) : ℤ) < Multiplicative.toAdd w := by
      change WithZero.exp (-(((N + 1) / 2 : ℕ) : ℤ)) < WithZero.exp (Multiplicative.toAdd w) at hgt
      exact WithZero.exp_lt_exp.mp hgt
    have hv_2ct : Valued.v (2 * c₀.1 + t) ≤ 1 := by
      have hv2 : Valued.v (2 : K) ≤ 1 := by
        rw [show (2 : K) = 1 + 1 by norm_num]
        exact (Valuation.map_add _ _ _).trans (by simp)
      exact (Valuation.map_add _ _ _).trans
        (max_le (by rw [map_mul]; exact mul_le_one' hv2 (New.mem_LocInt.mp c₀.2)) ht_le)
    have hw_le0 : Multiplicative.toAdd w ≤ 0 := by
      rw [← hw] at hv_2ct
      change WithZero.exp (Multiplicative.toAdd w) ≤ WithZero.exp 0 at hv_2ct
      exact WithZero.exp_le_exp.mp hv_2ct
    let k₀ : ℕ := (-Multiplicative.toAdd w).toNat
    have hk₀_eq : (k₀ : ℤ) = -Multiplicative.toAdd w := Int.toNat_of_nonneg (by omega)
    have hk₀_2lt : 2 * k₀ < N := by omega
    let z : K := -(Q c₀.1) / (2 * c₀.1 + t)
    have hz_val : Valued.v z = WithZero.exp (-((N : ℤ) - (k₀ : ℤ))) := by
      rw [map_div₀, Valuation.map_neg, hc₀_val, ← hw, div_eq_mul_inv]
      change WithZero.exp (-(N : ℤ)) * WithZero.exp (-Multiplicative.toAdd w) = _
      rw [← hk₀_eq, ← WithZero.exp_add]
      congr 1; omega
    have hz_le1 : Valued.v z ≤ 1 := by
      rw [hz_val]; exact WithZero.exp_le_exp.mpr (by omega)
    let c_new : R := c₀ + ⟨z, New.mem_LocInt.mpr hz_le1⟩
    have hQ_new : Q c_new.1 = z ^ 2 := by
      have hz_eq : (2 * c₀.1 + t) * z + Q c₀.1 = 0 := by
        dsimp [z]; field_simp [hd_ne0]; ring
      change (c₀.1 + z) ^ 2 + t * (c₀.1 + z) + d = z ^ 2
      linear_combination hz_eq
    have hlt_min : Valued.v (Q c_new.1) < WithZero.exp (-(N : ℤ)) := by
      rw [hQ_new, map_pow, hz_val, sq, ← WithZero.exp_add, WithZero.exp_lt_exp]
      omega
    exact (not_le_of_gt hlt_min) (hc₀_min c_new)
  exact ⟨N, c₀, hN_ge1, hN_le_bd, hc₀_min, hc₀_val, hc₀_res, hderiv_le⟩

end EllMatch

end Lib.HilbertGalois.LCO
