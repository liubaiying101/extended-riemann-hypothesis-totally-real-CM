module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP05
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP20
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP26
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP23
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP24
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP25
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentityElliptic

lemma ell_O_eval {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (m : ℕ) (δ : GL (Fin 2) (New.LocField v))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace ^ 2 ≠
      4 * (δ.det : New.LocField v))
    (hirred : ¬ ∃ α : New.LocField v,
      α ^ 2 - (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace * α +
        (δ.det : New.LocField v) = 0)
    (hdet_eq : Valued.v δ.1.det = WithZero.exp (-((2 * m : ℕ) : ℤ)))
    (e_ram : ℕ)
    (η : EllAlg (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace (δ.det : New.LocField v))
    (he_ram : e_ram = 1 ∨ e_ram = 2) (hη_im : η.im ≠ 0)
    (hη_nm : Valued.v (ellNm η) = if e_ram = 1 then 1 else WithZero.exp (-1))
    (hη_tr : Valued.v (ellTr η) ≤ if e_ram = 1 then 1 else WithZero.exp (-1))
    (hnorm : ∀ a b : New.LocField v,
      Valued.v (ellNm (ellCoe _ _ a + ellCoe _ _ b * η)) =
        max (Valued.v a ^ 2) ((if e_ram = 1 then 1 else WithZero.exp (-1)) * Valued.v b ^ 2)) :
    let E := New.LocField v
    let K_v := New.localIntGL (Fin 2) v
    let Z_δ : Subgroup (GL (Fin 2) E) := Subgroup.centralizer {δ}
    let b₀ : E := η.im⁻¹
    ∃ s₀ : ℕ, Valued.v b₀ = WithZero.exp (-((m + s₀ : ℕ) : ℤ)) ∧
    Summable (fun q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _) ↦
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      J_fn v m (q.out⁻¹ * δ * q.out)) ∧
    (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      J_fn v m (q.out⁻¹ * δ * q.out)) =
      if e_ram = 1 then
        if m % 2 = 1 then 2 * ∑ r ∈ Finset.range (m / 2 + 1), (v.q : ℂ) ^ (2 * r)
        else if s₀ = 0 then
          2 * ∑ r ∈ Finset.range (m / 2), (v.q : ℂ) ^ (2 * r) + (v.q : ℂ) ^ m
        else
          2 * ∑ r ∈ Finset.range (m / 2 + 1), (v.q : ℂ) ^ (2 * r) +
            2 * ∑ r ∈ Finset.Ico (m + 1) (m + s₀), (v.q : ℂ) ^ r +
            (v.q : ℂ) ^ (m + s₀)
      else
        if m % 2 = 1 then ∑ r ∈ Finset.range (m / 2 + 1), (v.q : ℂ) ^ (2 * r)
        else ∑ r ∈ Finset.range (m / 2 + 1), (v.q : ℂ) ^ (2 * r) +
          ∑ r ∈ Finset.Ico (m + 1) (m + s₀ + 1), (v.q : ℂ) ^ r := by
  intro E K_v Z_δ b₀
  let p₀ := ellTr η
  let q₀ := ellNm η
  let a₀ : E := -η.re * η.im⁻¹
  have hirred_pq : ¬ ∃ α : E, α ^ 2 - p₀ * α + q₀ = 0 := by
    intro ⟨α, hα⟩
    let x : EllAlg p₀ q₀ := ⟨-α, 1⟩
    have hbx : ellBasisMap _ _ η x ≠ 0 := fun h0 ↦
      hη_im (by have him := congrArg EllAlg.im h0; simp [ellBasisMap, x] at him; exact him)
    have hnm : ellNm (ellBasisMap _ _ η x) = 0 := by
      rw [ellBasisMap_nm]; change (-α) ^ 2 + p₀ * (-α) * 1 + q₀ * 1 ^ 2 = 0; linear_combination hα
    exact ellNm_ne_zero hirred hbx hnm
  have hnorm_pq (x : EllAlg p₀ q₀) :
      Valued.v (ellNm x) = max (Valued.v x.re ^ 2)
        ((if e_ram = 1 then 1 else WithZero.exp (-1)) * Valued.v x.im ^ 2) := by
    rw [← ellBasisMap_nm η x]
    exact hnorm x.re x.im
  obtain ⟨g₀, hg₀, hZδ'_eq⟩ := ell_conj_basis_mat v δ hirred η hη_im
  let δ' := g₀⁻¹ * δ * g₀
  let Z_δ' : Subgroup (GL (Fin 2) E) := Subgroup.centralizer {δ'}
  let x₀ : EllAlg p₀ q₀ := ⟨a₀, b₀⟩
  have hx₀ : x₀ ≠ 0 := fun h0 ↦ inv_ne_zero hη_im (congrArg EllAlg.im h0)
  have hδ'_nm : Valued.v (ellNm x₀) = WithZero.exp (-((2 * m : ℕ) : ℤ)) := by
    have hdet' : δ'.1.det = δ.1.det := by
      dsimp only [δ']
      rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, det_val_inv_GL,
        mul_right_comm, inv_mul_cancel₀ (by rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact g₀.det.ne_zero),
        one_mul]
    rw [← ellToMat_det x₀, show ellToMat p₀ q₀ x₀ = δ'.1 from congrArg Units.val hg₀.symm, hdet']
    exact hdet_eq
  have ha₀_le : Valued.v a₀ ≤ WithZero.exp (-(m : ℤ)) := by
    have hsq : Valued.v a₀ ^ 2 ≤ WithZero.exp (-((2 * m : ℕ) : ℤ)) := by
      rw [← hδ'_nm, hnorm_pq]
      exact le_max_left _ _
    rcases eq_or_ne (Valued.v a₀) 0 with h0 | hne0
    · rw [h0]; exact zero_le
    · obtain ⟨ea, hea⟩ := WithZero.ne_zero_iff_exists.mp hne0
      rw [← hea, show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
        ← WithZero.exp_nsmul, nsmul_eq_mul, WithZero.exp_le_exp] at hsq
      rw [← hea, show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
        WithZero.exp_le_exp]
      omega
  have hb₀_le : Valued.v b₀ ≤ WithZero.exp (-(m : ℤ)) := by
    have hsq : (if e_ram = 1 then (1 : WithZero (Multiplicative ℤ)) else WithZero.exp (-1)) *
        Valued.v b₀ ^ 2 ≤ WithZero.exp (-((2 * m : ℕ) : ℤ)) := by
      rw [← hδ'_nm, hnorm_pq]
      exact le_max_right (Valued.v a₀ ^ 2) _
    have hne0 : Valued.v b₀ ≠ 0 := Valued.v.ne_zero_iff.mpr (inv_ne_zero hη_im)
    obtain ⟨eb, heb⟩ := WithZero.ne_zero_iff_exists.mp hne0
    rw [← heb, show (eb : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd eb) from rfl,
      ← WithZero.exp_nsmul, nsmul_eq_mul] at hsq
    rw [← heb, show (eb : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd eb) from rfl,
      WithZero.exp_le_exp]
    rcases he_ram with rfl | rfl
    · simp only [↓reduceIte, one_mul, WithZero.exp_le_exp] at hsq; omega
    · simp only [OfNat.ofNat_ne_one, ↓reduceIte, ← WithZero.exp_add, WithZero.exp_le_exp] at hsq; omega
  have hb₀_ne0 : Valued.v b₀ ≠ 0 := Valued.v.ne_zero_iff.mpr (inv_ne_zero hη_im)
  obtain ⟨eb, heb⟩ := WithZero.ne_zero_iff_exists.mp hb₀_ne0
  have heb_le : Multiplicative.toAdd eb ≤ -(m : ℤ) := by
    rw [← heb, show (eb : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd eb) from rfl,
      WithZero.exp_le_exp] at hb₀_le
    exact hb₀_le
  let s₀ : ℕ := (-(m : ℤ) - Multiplicative.toAdd eb).toNat
  have hb₀_v : Valued.v b₀ = WithZero.exp (-((m + s₀ : ℕ) : ℤ)) := by
    rw [← heb, show (eb : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd eb) from rfl,
      WithZero.exp_inj]
    omega
  refine ⟨s₀, hb₀_v, ?_⟩
  let Z := ellCentSubgroup hirred_pq
  have hZδ'_Z : Z_δ' = Z := hZδ'_eq
  have hmc := ell_Z_closed_and_maxCompact v he_ram hη_nm hη_tr hirred_pq hnorm_pq
  have hmc' : maxCompactSubgroup Z_δ' = Z ⊓ K_v := by rw [hZδ'_Z]; exact hmc.2.2.2.1
  let ϖ_v := New.uniformizer v
  have hϖ_v : Valued.v ϖ_v.1 = WithZero.exp (-1) := New.v_uniformizer v
  let h_mat (d : ℕ) : GL (Fin 2) E := diagGL2 (1 : Eˣ) (ϖ_v ^ d)
  have hbij' : Function.Bijective (fun d : ℕ ↦ DoubleCoset.mk Z_δ' K_v (h_mat d)) := by
    rw [hZδ'_Z]; exact ell_doubleCoset_equiv v he_ram hη_nm hη_tr hirred_pq hnorm_pq
  let eqv := Equiv.ofBijective (fun d : ℕ ↦ DoubleCoset.mk Z_δ' K_v (h_mat d)) hbij'
  let term' (q : DoubleCoset.Quotient (Z_δ' : Set _) (K_v : Set _)) : ℂ :=
    commensIndex (maxCompactSubgroup Z_δ') (Z_δ' ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
    J_fn v m (q.out⁻¹ * δ' * q.out)
  have hterm_d (d : ℕ) (q : DoubleCoset.Quotient (Z_δ' : Set _) (K_v : Set _))
      (hq : DoubleCoset.mk Z_δ' K_v q.out = DoubleCoset.mk Z_δ' K_v (h_mat d)) :
      term' q = commensIndex (Z ⊓ K_v) (Z ⊓ K_v.map (MulAut.conj (h_mat d)).toMonoidHom) *
        J_fn v m ((h_mat d)⁻¹ * δ' * h_mat d) := by
    obtain ⟨z, hz, k, hk, heq⟩ := DoubleCoset.eq.mp hq
    have hzZ : z ∈ Z := hZδ'_Z ▸ hz
    have hZ_comm : ∀ a ∈ Z, z⁻¹ * a * z = a := by
      intro a ha
      obtain ⟨xa, hxa, rfl⟩ := ha
      obtain ⟨xz, hxz, rfl⟩ := hzZ
      have hcomm : ellToMatGL hirred_pq xa hxa * ellToMatGL hirred_pq xz hxz =
          ellToMatGL hirred_pq xz hxz * ellToMatGL hirred_pq xa hxa := by
        apply Units.ext; change ellToMat p₀ q₀ xa * ellToMat p₀ q₀ xz = ellToMat p₀ q₀ xz * ellToMat p₀ q₀ xa
        rw [← ellToMat_mul, ← ellToMat_mul, mul_comm]
      rw [mul_assoc, hcomm, ← mul_assoc, inv_mul_cancel, one_mul]
    have hZ_comm' : ∀ a ∈ Z, z * a * z⁻¹ = a := fun a ha ↦ by
      calc z * a * z⁻¹ = z * (z⁻¹ * a * z) * z⁻¹ := by rw [hZ_comm a ha]
        _ = a := by group
    have hq_eq : q.out = z⁻¹ * h_mat d * k⁻¹ := by rw [heq]; group
    have hstab_eq : Z_δ' ⊓ K_v.map (MulAut.conj q.out).toMonoidHom =
        Z ⊓ K_v.map (MulAut.conj (h_mat d)).toMonoidHom := by
      have hZ_rep : Z_δ' ⊓ K_v.map (MulAut.conj q.out).toMonoidHom =
          Z ⊓ K_v.map (MulAut.conj q.out).toMonoidHom := congrArg (· ⊓ _) hZδ'_Z
      rw [hZ_rep]; ext a
      simp only [Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨haZ, k', hk', heq_k⟩
        have hk'_conj : (q.out)⁻¹ * a * q.out ∈ K_v := by
          have : (q.out)⁻¹ * a * q.out = k' := by rw [← heq_k]; group
          rwa [this]
        have hhd_conj : (h_mat d)⁻¹ * a * h_mat d = k⁻¹ * (q.out⁻¹ * a * q.out) * k := by
          calc (h_mat d)⁻¹ * a * h_mat d
              = (h_mat d)⁻¹ * (z * a * z⁻¹) * h_mat d := by rw [hZ_comm' a haZ]
            _ = (z⁻¹ * h_mat d)⁻¹ * a * (z⁻¹ * h_mat d) := by group
            _ = (q.out * k)⁻¹ * a * (q.out * k) := by rw [hq_eq]; group
            _ = k⁻¹ * (q.out⁻¹ * a * q.out) * k := by group
        refine ⟨haZ, (h_mat d)⁻¹ * a * h_mat d, ?_, by group⟩
        rw [hhd_conj]
        exact K_v.mul_mem (K_v.mul_mem (K_v.inv_mem hk) hk'_conj) hk
      · rintro ⟨haZ, k', hk', heq_k⟩
        have hhd_conj : (h_mat d)⁻¹ * a * h_mat d ∈ K_v := by
          have : (h_mat d)⁻¹ * a * h_mat d = k' := by rw [← heq_k]; group
          rwa [this]
        have hq_conj : q.out⁻¹ * a * q.out = k * ((h_mat d)⁻¹ * a * h_mat d) * k⁻¹ := by
          calc q.out⁻¹ * a * q.out
              = (z⁻¹ * h_mat d * k⁻¹)⁻¹ * a * (z⁻¹ * h_mat d * k⁻¹) := by rw [hq_eq]
            _ = k * ((h_mat d)⁻¹ * (z * a * z⁻¹) * h_mat d) * k⁻¹ := by group
            _ = k * ((h_mat d)⁻¹ * a * h_mat d) * k⁻¹ := by rw [hZ_comm' a haZ]
        refine ⟨haZ, q.out⁻¹ * a * q.out, ?_, by group⟩
        rw [hq_conj]
        exact K_v.mul_mem (K_v.mul_mem hk hhd_conj) (K_v.inv_mem hk)
    have hz_δ' : z * δ' * z⁻¹ = δ' := by
      have : δ' ∈ Z_δ' := Subgroup.mem_centralizer_iff.mpr fun _ h ↦ by rw [h]
      exact hZ_comm' δ' (hZδ'_Z ▸ this)
    have hJ_eq : J_fn v m (q.out⁻¹ * δ' * q.out) = J_fn v m ((h_mat d)⁻¹ * δ' * h_mat d) := by
      have hconj : q.out⁻¹ * δ' * q.out = k * ((h_mat d)⁻¹ * δ' * h_mat d) * k⁻¹ := by
        calc q.out⁻¹ * δ' * q.out = (z⁻¹ * h_mat d * k⁻¹)⁻¹ * δ' * (z⁻¹ * h_mat d * k⁻¹) := by rw [hq_eq]
          _ = k * ((h_mat d)⁻¹ * (z * δ' * z⁻¹) * h_mat d) * k⁻¹ := by group
          _ = k * ((h_mat d)⁻¹ * δ' * h_mat d) * k⁻¹ := by rw [hz_δ']
      rw [hconj, J_fn_biInv v m hk (K_v.inv_mem hk)]
    dsimp only [term']
    rw [hmc', hstab_eq, hJ_eq]
  have hJ_eval (d : ℕ) :
      J_fn v m ((h_mat d)⁻¹ * δ' * h_mat d) =
        ∑ j ∈ Finset.range (m + 1), if j + d ≤ m + s₀ then (-(v.q : ℂ)) ^ j else 0 :=
    ell_J_eval v m d s₀ e_ram he_ram p₀ q₀ a₀ b₀ δ' (congrArg Units.val hg₀)
      hη_nm hη_tr ha₀_le hb₀_v hδ'_nm
  let term_d (d : ℕ) : ℂ :=
    (if d = 0 then (1 : ℂ) else if e_ram = 1 then ((v.q : ℂ) + 1) * (v.q : ℂ) ^ (d - 1) else (v.q : ℂ) ^ d) *
      ∑ j ∈ Finset.range (m + 1), if j + d ≤ m + s₀ then (-(v.q : ℂ)) ^ j else 0
  have hterm_eqv (d : ℕ) : term' (eqv d) = term_d d := by
    have hmk : DoubleCoset.mk Z_δ' K_v (eqv d).out = DoubleCoset.mk Z_δ' K_v (h_mat d) :=
      Quotient.out_eq (DoubleCoset.mk Z_δ' K_v (h_mat d))
    rw [hterm_d d (eqv d) hmk, ell_card_stab v he_ram hη_nm hη_tr hirred_pq hnorm_pq d, hJ_eval d]
  have hsupp_d : ∀ d : ℕ, d ∉ Finset.range (m + s₀ + 1) → term_d d = 0 := by
    intro d hd
    rw [Finset.mem_range] at hd
    have h0 : (∑ j ∈ Finset.range (m + 1), if j + d ≤ m + s₀ then (-(v.q : ℂ)) ^ j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> [omega; rfl]
    dsimp only [term_d]; rw [h0, mul_zero]
  have h_summ_d : Summable term_d := summable_of_ne_finset_zero hsupp_d
  have h_summ' : Summable term' := by
    rw [← Equiv.summable_iff eqv]
    exact h_summ_d.congr fun d ↦ (hterm_eqv d).symm
  refine ⟨conj_O_summable v δ g₀ hreg (J_fn v m) (fun _ hu _ hk g ↦ J_fn_biInv v m hu hk g) h_summ', ?_⟩
  have h_eq_conj := conj_O_eq v δ g₀ hreg (J_fn v m) (fun _ hu _ hk g ↦ J_fn_biInv v m hu hk g)
  rw [← h_eq_conj]
  change (∑' q, term' q) = _
  rw [← Equiv.tsum_eq eqv term', tsum_congr hterm_eqv, tsum_eq_sum hsupp_d]
  rcases he_ram with rfl | rfl
  · simp only [↓reduceIte]
    have hsplit : (∑ d ∈ Finset.range (m + s₀ + 1), term_d d) =
        (∑ d ∈ Finset.range (m + s₀ + 1), (v.q : ℂ) ^ d *
          ∑ j ∈ Finset.range (m + 1), if j + d ≤ m + s₀ then (-(v.q : ℂ)) ^ j else 0) +
        ∑ d ∈ Finset.range (m + s₀ + 1), (if d = 0 then (0 : ℂ) else (v.q : ℂ) ^ (d - 1)) *
          ∑ j ∈ Finset.range (m + 1), if j + d ≤ m + s₀ then (-(v.q : ℂ)) ^ j else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      dsimp only [term_d]
      rw [← add_mul]; congr 1
      cases d with
      | zero => simp only [↓reduceIte, pow_zero, add_zero]
      | succ d => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_succ']; ring
    rw [hsplit, ell_double_sum_eval (v.q : ℂ) m s₀, ell_double_sum_shift (v.q : ℂ) m s₀]
    split_ifs with hm hs0
    · ring
    · have hsum_succ : (∑ r ∈ Finset.range (m / 2 + 1), (v.q : ℂ) ^ (2 * r)) =
          (∑ r ∈ Finset.range (m / 2), (v.q : ℂ) ^ (2 * r)) + (v.q : ℂ) ^ m := by
        rw [Finset.sum_range_succ, show 2 * (m / 2) = m by omega]
      simp only [hs0, add_zero, Finset.Ico_self, Finset.sum_empty]
      rw [hsum_succ]; ring
    · have hico_split : (∑ r ∈ Finset.Ico (m + 1) (m + s₀ + 1), (v.q : ℂ) ^ r) =
          (∑ r ∈ Finset.Ico (m + 1) (m + s₀), (v.q : ℂ) ^ r) + (v.q : ℂ) ^ (m + s₀) :=
        Finset.sum_Ico_succ_top (a := m + 1) (b := m + s₀) (by omega) (fun r ↦ (v.q : ℂ) ^ r)
      rw [hico_split]; ring
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte]
    have hsplit : (∑ d ∈ Finset.range (m + s₀ + 1), term_d d) =
        ∑ d ∈ Finset.range (m + s₀ + 1), (v.q : ℂ) ^ d *
          ∑ j ∈ Finset.range (m + 1), if j + d ≤ m + s₀ then (-(v.q : ℂ)) ^ j else 0 := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      dsimp only [term_d]
      cases d with
      | zero => simp only [↓reduceIte, pow_zero, one_mul]
      | succ d => simp only [Nat.succ_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
    rw [hsplit, ell_double_sum_eval (v.q : ℂ) m s₀]

end CoreIdentityElliptic

section CoreIdentityEllipticW

instance {E : Type*} [CommRing E] (t n : E) : Zero (EllAlg t n) := ⟨⟨0, 0⟩⟩
instance {E : Type*} [CommRing E] (t n : E) : One (EllAlg t n) := ⟨⟨1, 0⟩⟩
instance {E : Type*} [Add E] (t n : E) : Add (EllAlg t n) :=
  ⟨fun x y ↦ ⟨x.re + y.re, x.im + y.im⟩⟩
instance {E : Type*} [Neg E] (t n : E) : Neg (EllAlg t n) :=
  ⟨fun x ↦ ⟨-x.re, -x.im⟩⟩
instance {E : Type*} [Sub E] (t n : E) : Sub (EllAlg t n) :=
  ⟨fun x y ↦ ⟨x.re - y.re, x.im - y.im⟩⟩
instance {E : Type*} [CommRing E] (t n : E) : Mul (EllAlg t n) :=
  ⟨fun x y ↦ ⟨x.re * y.re - n * x.im * y.im, x.re * y.im + x.im * y.re + t * x.im * y.im⟩⟩
instance {E : Type*} [CommRing E] (t n : E) : CommRing (EllAlg t n) where
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

lemma v_add_eq_max_of_ne {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    {x y : New.LocField u} (hne : Valued.v x ≠ Valued.v y) :
    Valued.v (x + y) = max (Valued.v x) (Valued.v y) := by
  refine le_antisymm (Valued.v.map_add_le (le_max_left _ _) (le_max_right _ _)) ?_
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · rw [max_eq_right hxy.le]
    by_contra hlt; rw [not_le] at hlt
    have hle := Valued.v.map_add_le (le_max_left (Valued.v (x + y)) (Valued.v (-x))) (le_max_right _ _)
    rw [show x + y + -x = y by ring] at hle
    exact not_lt.mpr hle (max_lt hlt (by rwa [Valuation.map_neg Valued.v]))
  · rw [max_eq_left hyx.le]
    by_contra hlt; rw [not_le] at hlt
    have hle := Valued.v.map_add_le (le_max_left (Valued.v (x + y)) (Valued.v (-y))) (le_max_right _ _)
    rw [show x + y + -y = x by ring] at hle
    exact not_lt.mpr hle (max_lt hlt (by rwa [Valuation.map_neg Valued.v]))

noncomputable def inertInclInt {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2) :
    New.LocInt (w.below F) →+* New.LocInt w :=
  RingHom.codRestrict
    ((New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl).comp (New.LocInt (w.below F)).subtype)
    (New.LocInt w) fun x ↦ by
      change Valued.v (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl x.1) ≤ 1
      rw [v_locIncl_inert F hd h2 hσ hwσ hinert]
      exact x.2

lemma isLocalHom_inertInclInt {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2) :
    IsLocalHom (inertInclInt hd h2 hσ hwσ hinert) :=
  ⟨fun x hx ↦ by
    rw [isUnit_iff_exists_inv] at hx ⊢
    obtain ⟨y, hy⟩ := hx
    have hvy : Valued.v (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl x.1) *
        Valued.v y.1 = 1 := by
      have := congrArg (fun z : New.LocInt w ↦ Valued.v z.1) hy
      simpa [inertInclInt] using this
    have h1 : Valued.v (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl x.1) ≤ 1 := by
      rw [v_locIncl_inert F hd h2 hσ hwσ hinert]; exact x.2
    have hle : Valued.v (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl x.1) = 1 :=
      le_antisymm h1 (by
        by_contra hlt; push Not at hlt
        have hlt2 : Valued.v (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl x.1) *
            Valued.v y.1 < 1 :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left y.2 zero_le) (by rwa [mul_one])
        exact hlt2.ne hvy)
    rw [v_locIncl_inert F hd h2 hσ hwσ hinert] at hle
    have hx_ne : x.1 ≠ 0 := fun h0 ↦ by simp [h0] at hle
    exact ⟨⟨x.1⁻¹, by change Valued.v x.1⁻¹ ≤ 1; rw [map_inv₀, hle, inv_one]⟩,
      Subtype.ext (mul_inv_cancel₀ hx_ne)⟩⟩

noncomputable def inertSigmaInt {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    New.LocInt w →+* New.LocInt w :=
  RingHom.codRestrict
    ((New.locMap (quadExtGalAut F d).toRingHom hwσ).comp (New.LocInt w).subtype)
    (New.LocInt w) fun x ↦ by
      change Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ x.1) ≤ 1
      rw [v_locSigma F hwσ]; exact x.2

end CoreIdentityEllipticW

end Lib.HilbertGalois.QBCI
