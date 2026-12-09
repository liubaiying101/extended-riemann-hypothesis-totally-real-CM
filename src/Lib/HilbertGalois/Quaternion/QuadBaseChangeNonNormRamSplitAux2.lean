module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP18
import Lib.HilbertGalois.Quaternion.QuadBaseChangeNonNormRamSplitAux
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP22
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP29
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP31
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP39
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Ramified Split Non-Norm Orbital Vanishing

Proves `local_orbital_ramified_split_nonNorm`: at a tamely ramified place `w` over `v`, if a
regular split element `δ ∈ GL₂(F_v)` has eigenvalues `lam₁ ≠ lam₂` that are both non-norms
(`localQuadCharVal = -1`), then the local orbital integral of
`localKAvg v (localRamBaseSubgroup v) (localRamHeckeTPow F d w hwσ n)` vanishes on `δ`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCNN

private lemma conj_O_H_eq {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    (H : Subgroup (GL (Fin 2) (New.LocField u)))
    (δ P : GL (Fin 2) (New.LocField u))
    (φ : GL (Fin 2) (New.LocField u) → ℂ)
    (hφ : ∀ g h, h ∈ H → φ (h⁻¹ * g * h) = φ g) :
    let δ' := P⁻¹ * δ * P
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField u)) := Subgroup.centralizer {δ}
    let Z_δ' : Subgroup (GL (Fin 2) (New.LocField u)) := Subgroup.centralizer {δ'}
    (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (H : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ H.map (MulAut.conj q.out).toMonoidHom) *
      φ (q.out⁻¹ * δ * q.out)) =
    ∑' q : DoubleCoset.Quotient (Z_δ' : Set _) (H : Set _),
      commensIndex (maxCompactSubgroup Z_δ') (Z_δ' ⊓ H.map (MulAut.conj q.out).toMonoidHom) *
      φ (q.out⁻¹ * δ' * q.out) := by
  intro δ' Z_δ Z_δ'
  have hZ_eq : Z_δ.map (MulAut.conj P⁻¹).toMonoidHom = Z_δ' := by
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
      Z_δ, Z_δ', Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    constructor
    · rintro ⟨a, ha, rfl⟩
      calc δ' * (P⁻¹ * a * P) = P⁻¹ * (δ * a) * P := by dsimp only [δ']; group
        _ = P⁻¹ * (a * δ) * P := by rw [ha]
        _ = (P⁻¹ * a * P) * δ' := by dsimp only [δ']; group
    · intro h
      refine ⟨P * x * P⁻¹, ?_, by group⟩
      calc δ * (P * x * P⁻¹) = P * (δ' * x) * P⁻¹ := by dsimp only [δ']; group
        _ = P * (x * δ') * P⁻¹ := by rw [h]
        _ = (P * x * P⁻¹) * δ := by dsimp only [δ']; group
  have hZ'_mem : ∀ {a}, a ∈ Z_δ → P⁻¹ * a * P ∈ Z_δ' := fun {a} ha ↦ by
    rw [← hZ_eq]; exact ⟨a, ha, rfl⟩
  have hZ_mem : ∀ {a}, a ∈ Z_δ' → P * a * P⁻¹ ∈ Z_δ := fun {a} ha ↦ by
    rw [← hZ_eq] at ha; obtain ⟨x, hx, hxa⟩ := ha
    rw [← hxa, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rwa [show P * (P⁻¹ * x * P⁻¹⁻¹) * P⁻¹ = x by group]
  let e : DoubleCoset.Quotient (Z_δ : Set _) (H : Set _) ≃
      DoubleCoset.Quotient (Z_δ' : Set _) (H : Set _) :=
    { toFun := Quotient.lift (fun g ↦ DoubleCoset.mk Z_δ' H (P⁻¹ * g)) fun a b hab ↦
        DoubleCoset.eq.mpr <| by
          obtain ⟨z, hz, h, hh, rfl⟩ := DoubleCoset.rel_iff.mp hab
          exact ⟨P⁻¹ * z * P, hZ'_mem hz, h, hh, by group⟩
      invFun := Quotient.lift (fun g ↦ DoubleCoset.mk Z_δ H (P * g)) fun a b hab ↦
        DoubleCoset.eq.mpr <| by
          obtain ⟨z', hz', h, hh, rfl⟩ := DoubleCoset.rel_iff.mp hab
          exact ⟨P * z' * P⁻¹, hZ_mem hz', h, hh, by group⟩
      left_inv := Quotient.ind fun g ↦ by
        change DoubleCoset.mk Z_δ H (P * (P⁻¹ * g)) = DoubleCoset.mk Z_δ H g
        exact DoubleCoset.eq.mpr ⟨1, Z_δ.one_mem, 1, H.one_mem, by group⟩
      right_inv := Quotient.ind fun g ↦ by
        change DoubleCoset.mk Z_δ' H (P⁻¹ * (P * g)) = DoubleCoset.mk Z_δ' H g
        exact DoubleCoset.eq.mpr ⟨1, Z_δ'.one_mem, 1, H.one_mem, by group⟩ }
  rw [← Equiv.tsum_eq e]
  refine tsum_congr fun q ↦ ?_
  have hmk : DoubleCoset.mk Z_δ' H (P⁻¹ * q.out) = DoubleCoset.mk Z_δ' H (e q).out := by
    rw [DoubleCoset.out_eq']; conv_rhs => rw [← DoubleCoset.out_eq' q]
    dsimp only [e]; rfl
  obtain ⟨z', hz', h, hh, hq_out⟩ := DoubleCoset.eq.mp hmk
  have hz'_comm : z'⁻¹ * δ' * z' = δ' := by
    have hcomm : δ' * z' = z' * δ' := hz' δ' rfl
    calc z'⁻¹ * δ' * z' = z'⁻¹ * (δ' * z') := by group
      _ = z'⁻¹ * (z' * δ') := by rw [hcomm]
      _ = δ' := by group
  have hval : φ ((e q).out⁻¹ * δ' * (e q).out) = φ (q.out⁻¹ * δ * q.out) := by
    rw [hq_out]
    calc φ ((z' * (P⁻¹ * q.out) * h)⁻¹ * δ' * (z' * (P⁻¹ * q.out) * h))
        = φ (h⁻¹ * ((P⁻¹ * q.out)⁻¹ * (z'⁻¹ * δ' * z') * (P⁻¹ * q.out)) * h) := by congr 1; group
      _ = φ ((P⁻¹ * q.out)⁻¹ * δ' * (P⁻¹ * q.out)) := by rw [hz'_comm, hφ _ h hh]
      _ = φ (q.out⁻¹ * δ * q.out) := by congr 1; dsimp only [δ']; group
  have hci : commensIndex (maxCompactSubgroup Z_δ')
        (Z_δ' ⊓ H.map (MulAut.conj (e q).out).toMonoidHom) =
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ H.map (MulAut.conj q.out).toMonoidHom) := by
    rw [hq_out, QBCR.commensIndex_doubleCoset_eq Z_δ' H hz' hh]
    have hM_eq : (maxCompactSubgroup Z_δ).map (MulAut.conj P⁻¹).toMonoidHom =
        maxCompactSubgroup Z_δ' := by
      rw [QBCR.maxCompactSubgroup_map_conj_aut, hZ_eq]
    have hH_eq : (Z_δ ⊓ H.map (MulAut.conj q.out).toMonoidHom).map (MulAut.conj P⁻¹).toMonoidHom =
        Z_δ' ⊓ H.map (MulAut.conj (P⁻¹ * q.out)).toMonoidHom := by
      ext g
      have hK_eq : (H.map (MulAut.conj q.out).toMonoidHom).map (MulAut.conj P⁻¹).toMonoidHom =
          H.map (MulAut.conj (P⁻¹ * q.out)).toMonoidHom := by
        ext x
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨a, ha, by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]; group⟩
        · rintro ⟨a, ha, rfl⟩
          exact ⟨q.out * a * q.out⁻¹, ⟨a, ha, rfl⟩, by
            simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]; group⟩
      constructor
      · rintro ⟨a, ⟨haZ, haK⟩, rfl⟩
        exact ⟨hZ_eq ▸ ⟨a, haZ, rfl⟩, hK_eq ▸ ⟨_, haK, rfl⟩⟩
      · rintro ⟨hgZ', hgK'⟩
        rw [← hZ_eq] at hgZ'; rw [← hK_eq] at hgK'
        rcases hgZ' with ⟨a, haZ, ha⟩
        rcases hgK' with ⟨b, hbK, hb⟩
        exact ⟨a, ⟨haZ, ((MulAut.conj P⁻¹).injective (ha.trans hb.symm)) ▸ hbK⟩, ha⟩
    rw [← hM_eq, ← hH_eq, QBCR.commensIndex_map_aut]
  rw [hval, hci]

private lemma val_le_one_of_add_mul_le_one {K : Type} [Field K] [NumberField K] {v : New.FinPlace K}
    {a b : New.LocField v} (hadd : Valued.v (a + b) ≤ 1) (hmul : Valued.v (a * b) ≤ 1) :
    Valued.v a ≤ 1 ∧ Valued.v b ≤ 1 := by
  by_cases ha : Valued.v a ≤ 1
  · refine ⟨ha, ?_⟩
    rw [show b = (a + b) - a by ring, sub_eq_add_neg]
    exact (Valuation.map_add _ _ _).trans (max_le hadd (by rwa [Valuation.map_neg]))
  · exfalso
    have hagt : 1 < Valued.v a := lt_of_not_ge ha
    have hblt : Valued.v b < 1 := by
      by_contra! hbge
      have h1 : 1 < Valued.v (a * b) := by
        rw [map_mul]
        calc 1 = 1 * 1 := (one_mul 1).symm
          _ < Valued.v a * 1 := mul_lt_mul_of_pos_right hagt one_pos
          _ ≤ Valued.v a * Valued.v b := mul_le_mul_of_nonneg_left hbge zero_le
      exact (lt_of_lt_of_le h1 hmul).false
    have hneq : Valued.v a ≠ Valued.v b := (hblt.trans hagt).ne'
    have hsum_gt : 1 < Valued.v (a + b) := by
      rw [Valued.v.map_add_of_distinct_val hneq, max_eq_left (hblt.le.trans hagt.le)]
      exact hagt
    exact (lt_of_lt_of_le hsum_gt hadd).false

lemma base_split_vanishing {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k : ℕ) (δ P : GL (Fin 2) (New.LocField (w.below F)))
    {lam₁ lam₂ : New.LocField (w.below F)} (hne : lam₁ ≠ lam₂)
    (hδ : (P⁻¹ * δ * P).1 = Matrix.diagonal ![lam₁, lam₂])
    (hlam₁ : localQuadCharVal F d w hwσ lam₁ = -1)
    (hlam₂ : localQuadCharVal F d w hwσ lam₂ = -1) :
    let v := w.below F
    let K_v := New.localIntGL (Fin 2) v
    let I_v := localIwahori v
    let Z_δ := Subgroup.centralizer {δ}
    2 * (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      QBCR.matBallFn v k (q.out⁻¹ * δ * q.out)) +
    (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
      QBCR.iwahoriPsi F d w hwσ k (p.out⁻¹ * δ * p.out)) = 0 := by
  intro v K_v I_v Z_δ
  let δ₀ := P⁻¹ * δ * P
  let Z_δ₀ := Subgroup.centralizer {δ₀}
  have hmat_right (g h : GL (Fin 2) (New.LocField v)) (hh : h ∈ K_v) :
      QBCR.matBallFn v k (g * h) = QBCR.matBallFn v k g := by
    have hinv_T : ∀ {x u : GL (Fin 2) (New.LocField v)}, u ∈ K_v →
        (∀ i j : Fin 2, Valued.v (x.1 i j) ≤ 1) ∧
          Valued.v (x.det : New.LocField v) = WithZero.exp (-(k : ℤ)) →
        (∀ i j : Fin 2, Valued.v ((x * u).1 i j) ≤ 1) ∧
          Valued.v ((x * u).det : New.LocField v) = WithZero.exp (-(k : ℤ)) := by
      intro x u hu ⟨hx_ent, hx_det⟩
      obtain ⟨hu_ent, hu_det⟩ := (QBCR.mem_localIntGL_iff_det v u).mp hu
      refine ⟨fun i j ↦ ?_, ?_⟩
      · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
        exact (Valuation.map_add _ _ _).trans (max_le
          (by rw [map_mul]; exact mul_le_one' (hx_ent i 0) (hu_ent 0 j))
          (by rw [map_mul]; exact mul_le_one' (hx_ent i 1) (hu_ent 1 j)))
      · rw [map_mul, Units.val_mul, map_mul, hx_det, hu_det, mul_one]
    have hiff : ((∀ i j : Fin 2, Valued.v ((g * h).1 i j) ≤ 1) ∧
          Valued.v ((g * h).det : New.LocField v) = WithZero.exp (-(k : ℤ))) ↔
        ((∀ i j : Fin 2, Valued.v (g.1 i j) ≤ 1) ∧
          Valued.v (g.det : New.LocField v) = WithZero.exp (-(k : ℤ))) :=
      ⟨fun hyp ↦ by simpa using hinv_T (K_v.inv_mem hh) hyp, hinv_T hh⟩
    simp only [QBCR.matBallFn, hiff]
  have hOK_conj := conj_O_H_eq v K_v δ P (QBCR.matBallFn v k)
    fun g h hh ↦ by rw [hmat_right _ h hh, QBCR.matBallFn_left_K v k (K_v.inv_mem hh)]
  have hOI_conj := conj_O_H_eq v I_v δ P (QBCR.iwahoriPsi F d w hwσ k)
    fun g h hh ↦ QBCR.iwahoriPsi_conj_I hd.pos hd8 hσ w hwσ hram k g h hh
  dsimp only at hOK_conj hOI_conj
  rw [hOK_conj, hOI_conj]
  by_cases hcond : Valued.v (δ₀.1.trace : New.LocField v) ≤ 1 ∧
      Valued.v (δ₀.det : New.LocField v) = WithZero.exp (-(k : ℤ))
  · have htr_eq : (δ₀.1.trace : New.LocField v) = lam₁ + lam₂ := by
      rw [hδ, Matrix.trace_fin_two]; simp
    have hdet_eq : (δ₀.det : New.LocField v) = lam₁ * lam₂ := by
      change δ₀.1.det = _; rw [hδ, Matrix.det_diagonal, Fin.prod_univ_two]; rfl
    have hmul_le : Valued.v (lam₁ * lam₂) ≤ 1 := by
      rw [← hdet_eq, hcond.2, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    obtain ⟨hlam₁_le, hlam₂_le⟩ := val_le_one_of_add_mul_le_one (htr_eq ▸ hcond.1) hmul_le
    obtain ⟨u₀, hu₀_v, hu₀_char⟩ := exists_unit_nonNorm_ram hd.pos hd8 hσ w hwσ hram
    let s_u := Matrix.GeneralLinearGroup.scalar (Fin 2) u₀
    let δ_plus := s_u * δ₀
    let Z_plus := Subgroup.centralizer {δ_plus}
    have hZ_plus_eq : Z_plus = Z_δ₀ := by
      ext x; simp only [Z_plus, Z_δ₀, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
      have hcomm : x * s_u = s_u * x := by
        apply Units.ext; refine Matrix.ext fun i j ↦ ?_
        simp [s_u, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul,
          mul_comm]
      constructor <;> intro h
      · exact mul_left_cancel (by
          calc s_u * (δ₀ * x) = (s_u * δ₀) * x := by group
            _ = x * (s_u * δ₀) := h
            _ = (x * s_u) * δ₀ := by group
            _ = (s_u * x) * δ₀ := by rw [hcomm]
            _ = s_u * (x * δ₀) := by group)
      · calc (s_u * δ₀) * x = s_u * (δ₀ * x) := by group
          _ = s_u * (x * δ₀) := by rw [h]
          _ = (s_u * x) * δ₀ := by group
          _ = (x * s_u) * δ₀ := by rw [← hcomm]
          _ = x * (s_u * δ₀) := by group
    have hne_plus : (u₀ : New.LocField v) * lam₁ ≠ (u₀ : New.LocField v) * lam₂ :=
      fun h ↦ hne (mul_left_cancel₀ u₀.ne_zero h)
    have hδ_plus : δ_plus.1 = Matrix.diagonal ![(u₀ : New.LocField v) * lam₁,
        (u₀ : New.LocField v) * lam₂] := by
      refine Matrix.ext fun i j ↦ ?_
      change (s_u.1 * δ₀.1) i j = _
      rw [hδ]; fin_cases i <;> fin_cases j <;> simp [s_u, Matrix.scalar_apply]
    have hlam₁_p_le : Valued.v ((u₀ : New.LocField v) * lam₁) ≤ 1 := by
      rw [map_mul, hu₀_v, one_mul]; exact hlam₁_le
    have hlam₂_p_le : Valued.v ((u₀ : New.LocField v) * lam₂) ≤ 1 := by
      rw [map_mul, hu₀_v, one_mul]; exact hlam₂_le
    have hdet_plus : Valued.v (δ_plus.det : New.LocField v) = WithZero.exp (-(k : ℤ)) := by
      have hs_det : Valued.v (s_u.det : New.LocField v) = 1 := by
        change Valued.v (s_u.1.det) = 1
        simp [s_u, Matrix.scalar_apply, hu₀_v]
      rw [show δ_plus = s_u * δ₀ from rfl, map_mul, Units.val_mul, map_mul, hs_det, one_mul, hcond.2]
    have hdiff_ne : Valued.v ((u₀ : New.LocField v) * lam₂ - (u₀ : New.LocField v) * lam₁) ≠ 0 :=
      Valued.v.ne_zero_iff.mpr (sub_ne_zero.mpr hne_plus.symm)
    obtain ⟨ec, hec⟩ := WithZero.ne_zero_iff_exists.mp hdiff_ne
    let c_diff : ℕ := (-Multiplicative.toAdd ec).natAbs
    have hc_le : Multiplicative.toAdd ec ≤ 0 := by
      have hv1 : Valued.v ((u₀ : New.LocField v) * lam₂ - (u₀ : New.LocField v) * lam₁) ≤ 1 :=
        Valued.v.map_sub_le hlam₂_p_le hlam₁_p_le
      rw [← hec, show (ec : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ec) from rfl,
        ← WithZero.exp_zero, WithZero.exp_le_exp] at hv1
      exact hv1
    have hdiff : Valued.v ((u₀ : New.LocField v) * lam₂ - (u₀ : New.LocField v) * lam₁) =
        WithZero.exp (-(c_diff : ℤ)) := by
      rw [← hec]; have : (c_diff : ℤ) = -Multiplicative.toAdd ec := by simp [c_diff]; omega
      rw [this, neg_neg]; rfl
    have hu₀_val : localQuadCharVal F d w hwσ (u₀ : New.LocField v) = -1 := by
      simpa [localQuadCharVal, u₀.ne_zero] using hu₀_char
    have hχ₁ : localQuadCharVal F d w hwσ ((u₀ : New.LocField v) * lam₁) = 1 := by
      rw [QBCR.localQuadCharVal_mul hd.pos hd8 hσ w hwσ hram, hu₀_val, hlam₁]; norm_num
    have hχ₂ : localQuadCharVal F d w hwσ ((u₀ : New.LocField v) * lam₂) = 1 := by
      rw [QBCR.localQuadCharVal_mul hd.pos hd8 hσ w hwσ hram, hu₀_val, hlam₂]; norm_num
    obtain ⟨hOK_p, hOI_p⟩ := QBCR.split_orbital_K_and_I_eq hd.pos hd8 hσ w hwσ hram k δ_plus
      hne_plus hδ_plus hlam₁_p_le hlam₂_p_le hdet_plus hdiff hχ₁ hχ₂
    have hs_u_I : s_u ∈ I_v := (QBCR.mem_localIwahori_iff v s_u).mpr
      ⟨(QBCR.mem_localIntGL_iff_det v s_u).mpr ⟨fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [s_u, Matrix.scalar_apply, hu₀_v],
        by change Valued.v s_u.1.det = 1; simp [s_u, Matrix.scalar_apply, hu₀_v]⟩,
       by simp [s_u, Matrix.scalar_apply]⟩
    have hs_u_K : s_u ∈ K_v := QBCR.localIwahori_le_localIntGL v hs_u_I
    have hOK_eq : (∑' q : DoubleCoset.Quotient (Z_plus : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_plus) (Z_plus ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        QBCR.matBallFn v k (q.out⁻¹ * δ_plus * q.out)) =
        ∑' q : DoubleCoset.Quotient (Z_δ₀ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ₀) (Z_δ₀ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        QBCR.matBallFn v k (q.out⁻¹ * δ₀ * q.out) := by
      have haux (Z : Subgroup (GL (Fin 2) (New.LocField v))) (hZ : Z_plus = Z) :
          (∑' q : DoubleCoset.Quotient (Z_plus : Set _) (K_v : Set _),
            commensIndex (maxCompactSubgroup Z_plus) (Z_plus ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
            QBCR.matBallFn v k (q.out⁻¹ * δ_plus * q.out)) =
          ∑' q : DoubleCoset.Quotient (Z : Set _) (K_v : Set _),
            commensIndex (maxCompactSubgroup Z) (Z ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
            QBCR.matBallFn v k (q.out⁻¹ * δ₀ * q.out) := by
        subst hZ
        refine tsum_congr fun q ↦ ?_
        have hcomm : q.out⁻¹ * s_u = s_u * q.out⁻¹ := by
          apply Units.ext; refine Matrix.ext fun i j ↦ ?_
          simp [s_u, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul,
            mul_comm]
        rw [show q.out⁻¹ * δ_plus * q.out = s_u * (q.out⁻¹ * δ₀ * q.out) by
          calc q.out⁻¹ * (s_u * δ₀) * q.out = (q.out⁻¹ * s_u) * (δ₀ * q.out) := by group
            _ = (s_u * q.out⁻¹) * (δ₀ * q.out) := by rw [hcomm]
            _ = s_u * (q.out⁻¹ * δ₀ * q.out) := by group,
          QBCR.matBallFn_left_K v k hs_u_K]
      exact haux Z_δ₀ hZ_plus_eq
    have hOI_eq : (∑' p : DoubleCoset.Quotient (Z_plus : Set _) (I_v : Set _),
        commensIndex (maxCompactSubgroup Z_plus) (Z_plus ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
        QBCR.iwahoriPsi F d w hwσ k (p.out⁻¹ * δ_plus * p.out)) =
        -(∑' p : DoubleCoset.Quotient (Z_δ₀ : Set _) (I_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ₀) (Z_δ₀ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
        QBCR.iwahoriPsi F d w hwσ k (p.out⁻¹ * δ₀ * p.out)) := by
      have haux (Z : Subgroup (GL (Fin 2) (New.LocField v))) (hZ : Z_plus = Z) :
          (∑' p : DoubleCoset.Quotient (Z_plus : Set _) (I_v : Set _),
            commensIndex (maxCompactSubgroup Z_plus) (Z_plus ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
            QBCR.iwahoriPsi F d w hwσ k (p.out⁻¹ * δ_plus * p.out)) =
          -(∑' p : DoubleCoset.Quotient (Z : Set _) (I_v : Set _),
            commensIndex (maxCompactSubgroup Z) (Z ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
            QBCR.iwahoriPsi F d w hwσ k (p.out⁻¹ * δ₀ * p.out)) := by
        subst hZ
        rw [← tsum_neg]
        refine tsum_congr fun p ↦ ?_
        have hcomm : p.out⁻¹ * s_u = s_u * p.out⁻¹ := by
          apply Units.ext; refine Matrix.ext fun i j ↦ ?_
          simp [s_u, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul,
            mul_comm]
        obtain ⟨hbi, -⟩ := QBCR.iwahoriPsi_biEquiv_support hd.pos hd8 hσ w hwσ hram k
        rw [show p.out⁻¹ * δ_plus * p.out = s_u * (p.out⁻¹ * δ₀ * p.out) by
          calc p.out⁻¹ * (s_u * δ₀) * p.out = (p.out⁻¹ * s_u) * (δ₀ * p.out) := by group
            _ = (s_u * p.out⁻¹) * (δ₀ * p.out) := by rw [hcomm]
            _ = s_u * (p.out⁻¹ * δ₀ * p.out) := by group,
          (hbi s_u (p.out⁻¹ * δ₀ * p.out) hs_u_I).1,
          show localQuadCharVal F d w hwσ (s_u.1 0 0) = -1 by
            simpa [s_u, Matrix.scalar_apply] using hu₀_val]
        ring
      exact haux Z_δ₀ hZ_plus_eq
    rw [← hOK_eq, hOK_p, show (∑' p : DoubleCoset.Quotient (Z_δ₀ : Set _) (I_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ₀) (Z_δ₀ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
        QBCR.iwahoriPsi F d w hwσ k (p.out⁻¹ * δ₀ * p.out)) = -(2 * (v.q : ℂ) ^ c_diff) by
      have h1 := hOI_eq.symm.trans hOI_p
      exact neg_eq_iff_eq_neg.mp h1]
    ring
  · have htr_c (A g : GL (Fin 2) (New.LocField v)) : A.1.trace = (g⁻¹ * A * g).1.trace := by
      rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, Matrix.one_mul]
    have htr_det_v {g : GL (Fin 2) (New.LocField v)}
        (hint : ∀ i j : Fin 2, Valued.v ((g⁻¹ * δ₀ * g).1 i j) ≤ 1)
        (hdet : Valued.v ((g⁻¹ * δ₀ * g).det : New.LocField v) = WithZero.exp (-(k : ℤ))) :
        False := by
      apply hcond
      refine ⟨?_, ?_⟩
      · rw [htr_c δ₀ g, Matrix.trace_fin_two]
        exact (Valuation.map_add _ _ _).trans (max_le (hint 0 0) (hint 1 1))
      · rwa [show (g⁻¹ * δ₀ * g).det = δ₀.det by
          rw [map_mul, map_mul, map_inv, mul_comm _ δ₀.det, mul_assoc, inv_mul_cancel, mul_one]] at hdet
    have hOK : ∀ q : DoubleCoset.Quotient (Z_δ₀ : Set _) (K_v : Set _),
        QBCR.matBallFn v k (q.out⁻¹ * δ₀ * q.out) = 0 := fun q ↦ by
      by_contra h0; dsimp only [QBCR.matBallFn] at h0
      split_ifs at h0 with h; exact htr_det_v h.1 h.2; exact h0 rfl
    have hOI : ∀ p : DoubleCoset.Quotient (Z_δ₀ : Set _) (I_v : Set _),
        QBCR.iwahoriPsi F d w hwσ k (p.out⁻¹ * δ₀ * p.out) = 0 := fun p ↦ by
      by_contra h0
      obtain ⟨hint, hdet⟩ := QBCR.iwahoriPsi_support_ball hd.pos hd8 hσ w hwσ hram k _ h0
      exact htr_det_v hint hdet
    have h1 : (∑' q : DoubleCoset.Quotient (Z_δ₀ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ₀) (Z_δ₀ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        QBCR.matBallFn v k (q.out⁻¹ * δ₀ * q.out)) = 0 :=
      (tsum_congr fun q ↦ by rw [hOK q, mul_zero]).trans tsum_zero
    have h2 : (∑' p : DoubleCoset.Quotient (Z_δ₀ : Set _) (I_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ₀) (Z_δ₀ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
        QBCR.iwahoriPsi F d w hwσ k (p.out⁻¹ * δ₀ * p.out)) = 0 :=
      (tsum_congr fun p ↦ by rw [hOI p, mul_zero]).trans tsum_zero
    change 2 * (∑' q : DoubleCoset.Quotient (Z_δ₀ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ₀) (Z_δ₀ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        QBCR.matBallFn v k (q.out⁻¹ * δ₀ * q.out)) +
      (∑' p : DoubleCoset.Quotient (Z_δ₀ : Set _) (I_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ₀) (Z_δ₀ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
        QBCR.iwahoriPsi F d w hwσ k (p.out⁻¹ * δ₀ * p.out)) = 0
    rw [h1, h2]; norm_num


end Lib.HilbertGalois.QBCNN

