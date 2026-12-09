module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP32
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP09
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP34
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP35
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP36
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma split_orbital_avg_eq_sum_V {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) (k : ℕ) (δ : GL (Fin 2) (New.LocField u))
    {lam₁ lam₂ : New.LocField u} (hne : lam₁ ≠ lam₂)
    (hδ : δ.1 = Matrix.diagonal ![lam₁, lam₂])
    (_hlam₁_le : Valued.v lam₁ ≤ 1) (_hlam₂_le : Valued.v lam₂ ≤ 1)
    {c_diff : ℕ} (hdiff : Valued.v (lam₂ - lam₁) = WithZero.exp (-(c_diff : ℤ)))
    (φ : GL (Fin 2) (New.LocField u) → ℂ)
    (hφ_conj : ∀ g k₁, k₁ ∈ New.localIntGL (Fin 2) u → φ (k₁⁻¹ * g * k₁) = φ g)
    (hφ_supp : ∀ g, φ g ≠ 0 → matBallFn u k g ≠ 0) :
    let K_u := New.localIntGL (Fin 2) u
    let Z_δ := Subgroup.centralizer {δ}
    let B_c := locIntBallSubgroup u (-(c_diff : ℤ))
    let B₀ := (locIntBallSubgroup u 0).addSubgroupOf B_c
    ∀ [Fintype (B_c ⧸ B₀)],
    (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_u : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_u.map (MulAut.conj q.out).toMonoidHom) *
      φ (q.out⁻¹ * δ * q.out)) =
    ∑ x : B_c ⧸ B₀, φ ((glUpperOne u x.out.1)⁻¹ * δ * (glUpperOne u x.out.1)) := by
  intro K_u Z_δ B_c B₀ _
  let V := B_c ⧸ B₀
  let M : Subgroup (GL (Fin 2) (New.LocField u)) := Z_δ ⊓ K_u
  have hM_eq : maxCompactSubgroup Z_δ = M := maxCompactSubgroup_diag_eq u hne hδ
  let actRatio (m : M) : New.LocField u := m.1.1 0 0 * (m.1.1 1 1)⁻¹
  have hactRatio_v (m : M) : Valued.v (actRatio m) = 1 := by
    obtain ⟨_, _, h00, h11⟩ := split_diag_M_properties u δ hne hδ m
    simp [actRatio, h00, h11]
  have hactRatio_one : actRatio 1 = 1 := by simp [actRatio]
  have hactRatio_mul (m₁ m₂ : M) : actRatio (m₁ * m₂) = actRatio m₁ * actRatio m₂ := by
    obtain ⟨h1_01, h1_10, _, _⟩ := split_diag_M_properties u δ hne hδ m₁
    obtain ⟨h2_01, h2_10, _, _⟩ := split_diag_M_properties u δ hne hδ m₂
    have h00 : (m₁ * m₂).1.1 0 0 = m₁.1.1 0 0 * m₂.1.1 0 0 := by
      change (m₁.1.1 * m₂.1.1) 0 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_two, h1_01, h2_10]
    have h11 : (m₁ * m₂).1.1 1 1 = m₁.1.1 1 1 * m₂.1.1 1 1 := by
      change (m₁.1.1 * m₂.1.1) 1 1 = _; simp [Matrix.mul_apply, Fin.sum_univ_two, h1_10, h2_01]
    simp only [actRatio, h00, h11, mul_inv]; ring
  let instMA : MulAction M V :=
    { smul := fun m x ↦ QuotientAddGroup.map B₀ B₀
        { toFun := fun y ↦ ⟨actRatio m * y.1, (mem_locIntBallSubgroup u _).mpr (by
            rw [map_mul, hactRatio_v m, one_mul]; exact y.2)⟩
          map_zero' := Subtype.ext (mul_zero _)
          map_add' := fun a b ↦ Subtype.ext (mul_add _ a.1 b.1) }
        (fun y hy ↦ by
          rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup_zero]
          rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup_zero] at hy
          change Valued.v (actRatio m * y.1) ≤ 1
          rw [map_mul, hactRatio_v m, one_mul]; exact hy) x
      one_smul := Quotient.ind fun x ↦ congrArg QuotientAddGroup.mk (Subtype.ext (by
        change actRatio 1 * x.1 = x.1; rw [hactRatio_one, one_mul]))
      mul_smul := fun m₁ m₂ ↦ Quotient.ind fun x ↦ congrArg QuotientAddGroup.mk (Subtype.ext (by
        change actRatio (m₁ * m₂) * x.1 = actRatio m₁ * (actRatio m₂ * x.1)
        rw [hactRatio_mul, mul_assoc])) }
  let _ : MulAction M V := instMA
  let toDC : Quotient (MulAction.orbitRel M V) →
      DoubleCoset.Quotient (Z_δ : Set (GL (Fin 2) (New.LocField u)))
        (K_u : Set (GL (Fin 2) (New.LocField u))) :=
    fun orb ↦ DoubleCoset.mk Z_δ K_u
      (glUpperOne u (Quotient.out (Quotient.out orb : V) : B_c).1)
  have hsame_dc {x₁ x₂ : B_c} :
      DoubleCoset.mk Z_δ K_u (glUpperOne u x₁.1) =
          DoubleCoset.mk Z_δ K_u (glUpperOne u x₂.1) ↔
        (Quotient.mk'' (QuotientAddGroup.mk x₁ : V) : Quotient (MulAction.orbitRel M V)) =
          Quotient.mk'' (QuotientAddGroup.mk x₂ : V) := by
    rw [split_same_dc_raw u δ hne hδ x₁.1 x₂.1, eq_comm, Quotient.eq'']
    constructor
    · rintro ⟨m, hm⟩
      refine MulAction.mem_orbit_iff.mpr ⟨m, QuotientAddGroup.eq.mpr ?_⟩
      change Valued.v (-(actRatio m * x₁.1) + x₂.1) ≤ WithZero.exp (-0)
      simpa [actRatio] using hm
    · intro h
      obtain ⟨m, hm⟩ := MulAction.mem_orbit_iff.mp h
      refine ⟨m, ?_⟩
      have hq := QuotientAddGroup.eq.mp hm
      change Valued.v (-(actRatio m * x₁.1) + x₂.1) ≤ WithZero.exp (-0) at hq
      simpa [actRatio] using hq
  have htoDC_inj : Function.Injective toDC := fun o₁ o₂ h ↦ by
    have h1 := hsame_dc.mp h
    have hq1 : (QuotientAddGroup.mk o₁.out.out : V) = o₁.out := Quotient.out_eq' o₁.out
    have hq2 : (QuotientAddGroup.mk o₂.out.out : V) = o₂.out := Quotient.out_eq' o₂.out
    rw [hq1, hq2, Quotient.out_eq', Quotient.out_eq'] at h1
    exact h1
  have hstab (x : B_c) :
      Z_δ ⊓ K_u.map (MulAut.conj (glUpperOne u x.1)).toMonoidHom =
        (MulAction.stabilizer M (QuotientAddGroup.mk x : V)).map M.subtype := by
    ext z
    rw [split_stab_raw u δ hne hδ x.1 z]
    simp only [Subgroup.mem_map, MulAction.mem_stabilizer_iff, Subgroup.coe_subtype]
    constructor
    · rintro ⟨m, rfl, hm⟩
      refine ⟨m, QuotientAddGroup.eq.mpr ?_, rfl⟩
      change Valued.v (-(actRatio m * x.1) + x.1) ≤ WithZero.exp (-0)
      simpa [actRatio] using hm
    · rintro ⟨m, hm, rfl⟩
      refine ⟨m, rfl, ?_⟩
      have hq := QuotientAddGroup.eq.mp hm
      change Valued.v (-(actRatio m * x.1) + x.1) ≤ WithZero.exp (-0) at hq
      simpa [actRatio] using hq
  have hball_le (x : New.LocField u) (hb : matBallFn u k ((glUpperOne u x)⁻¹ * δ * glUpperOne u x) ≠ 0) :
      Valued.v x ≤ WithZero.exp (c_diff : ℤ) := by
    have hhint : ∀ i j : Fin 2, Valued.v (((glUpperOne u x)⁻¹ * δ * glUpperOne u x).1 i j) ≤ 1 := by
      dsimp only [matBallFn] at hb
      split_ifs at hb with h; exact h.1; exact (hb rfl).elim
    have hdiag_conj : ((glUpperOne u x)⁻¹ * δ * glUpperOne u x).1 = !![lam₁, (lam₁ - lam₂) * x; 0, lam₂] := by
      have hx_inv : (glUpperOne u x)⁻¹.1 = !![1, -x; 0, 1] := by
        have hmul : (glUpperOne u x).1 * !![1, -x; 0, 1] = 1 := by
          rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
          exact ⟨⟨by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two],
            by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two]⟩,
            ⟨by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two],
            by simp [glUpperOne, Matrix.mul_apply, Fin.sum_univ_two]⟩⟩
        calc ((glUpperOne u x)⁻¹).1 = ((glUpperOne u x)⁻¹).1 * 1 := (Matrix.mul_one _).symm
          _ = ((glUpperOne u x)⁻¹).1 * ((glUpperOne u x).1 * !![1, -x; 0, 1]) := by rw [hmul]
          _ = ((glUpperOne u x)⁻¹ * glUpperOne u x).1 * !![1, -x; 0, 1] := by
              rw [← Matrix.mul_assoc, Units.val_mul]
          _ = !![1, -x; 0, 1] := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
      have hx_mat : (glUpperOne u x).1 = !![1, x; 0, 1] := rfl
      rw [Units.val_mul, Units.val_mul, hx_inv, hδ, hx_mat]
      have hD : Matrix.diagonal ![lam₁, lam₂] = !![lam₁, 0; 0, lam₂] := by
        rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rw [hD, ← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
      exact ⟨⟨by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring,
        by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring⟩,
        ⟨by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring,
        by simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring⟩⟩
    have h01 := hhint 0 1
    rw [hdiag_conj] at h01
    change Valued.v ((lam₁ - lam₂) * x) ≤ 1 at h01
    have hsub_v : Valued.v (lam₁ - lam₂) = WithZero.exp (-(c_diff : ℤ)) := by
      rw [show lam₁ - lam₂ = -(lam₂ - lam₁) by ring, Valuation.map_neg, hdiff]
    rw [map_mul, hsub_v] at h01
    calc Valued.v x = WithZero.exp (c_diff : ℤ) * (WithZero.exp (-(c_diff : ℤ)) * Valued.v x) := by
          rw [← mul_assoc, ← WithZero.exp_add]; simp
      _ ≤ WithZero.exp (c_diff : ℤ) * 1 := mul_le_mul_of_nonneg_left h01 zero_le
      _ = WithZero.exp (c_diff : ℤ) := mul_one _
  have hcover (q : DoubleCoset.Quotient (Z_δ : Set _) (K_u : Set _))
      (hq : φ (q.out⁻¹ * δ * q.out) ≠ 0) : q ∈ Set.range toDC := by
    have hball_q := hφ_supp _ hq
    obtain ⟨b, k_r, hb10, hk_r, hq_eq⟩ := exists_upperTri_mul_K u q.out
    let z : GL (Fin 2) (New.LocField u) :=
      Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![b.1 0 0, b.1 1 1]) (by
        rw [Matrix.det_diagonal, Fin.prod_univ_two]
        have hbd : b.1.det = b.1 0 0 * b.1 1 1 := by
          rw [Matrix.det_fin_two, hb10, mul_zero, sub_zero]
        exact isUnit_iff_ne_zero.mpr (hbd ▸ b.det.ne_zero))
    have hzZ : z ∈ Z_δ := (mem_centralizer_diag_iff hne hδ z).mpr ⟨rfl, rfl⟩
    let x := (b.1 0 0)⁻¹ * b.1 0 1
    have hb_eq : b = z * glUpperOne u x := by
      apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      rw [Units.val_mul]
      have h00 : b.1 0 0 ≠ 0 := fun h0 ↦ b.det.ne_zero (by
        change b.1.det = 0; rw [Matrix.det_fin_two, h0, hb10]; ring)
      fin_cases i <;> fin_cases j <;>
        simp [z, glUpperOne, Matrix.mul_apply, Fin.sum_univ_two, hb10, x, h00]
    have hball_x : matBallFn u k ((glUpperOne u x)⁻¹ * δ * (glUpperOne u x)) ≠ 0 := by
      have hzd : z⁻¹ * δ * z = δ := by
        have hcm : δ * z = z * δ := hzZ δ rfl
        calc z⁻¹ * δ * z = z⁻¹ * (δ * z) := by group
          _ = z⁻¹ * (z * δ) := by rw [hcm]
          _ = δ := by group
      have heq : q.out⁻¹ * δ * q.out =
          k_r⁻¹ * ((glUpperOne u x)⁻¹ * δ * (glUpperOne u x)) * k_r := by
        rw [hq_eq, hb_eq]
        calc (z * glUpperOne u x * k_r)⁻¹ * δ * (z * glUpperOne u x * k_r)
            = k_r⁻¹ * ((glUpperOne u x)⁻¹ * (z⁻¹ * δ * z) * glUpperOne u x) * k_r := by group
          _ = k_r⁻¹ * ((glUpperOne u x)⁻¹ * δ * glUpperOne u x) * k_r := by rw [hzd]
      rwa [heq, matBallFn_biinv u k _ _ _ (K_u.inv_mem hk_r) hk_r] at hball_q
    let x_b : B_c := ⟨x, (mem_locIntBallSubgroup u _).mpr (by simpa using hball_le x hball_x)⟩
    let orb : Quotient (MulAction.orbitRel M V) := Quotient.mk'' (QuotientAddGroup.mk x_b : V)
    refine ⟨orb, ?_⟩
    have h1 : DoubleCoset.mk Z_δ K_u (glUpperOne u x_b.1) = q := by
      rw [← DoubleCoset.out_eq' q, hq_eq, hb_eq]
      exact DoubleCoset.eq.mpr ⟨z, hzZ, k_r, hk_r, rfl⟩
    have h2 : toDC orb = DoubleCoset.mk Z_δ K_u (glUpperOne u x_b.1) := by
      change DoubleCoset.mk Z_δ K_u (glUpperOne u orb.out.out.1) = _
      have hq_orb : (QuotientAddGroup.mk orb.out.out : V) = orb.out := Quotient.out_eq' orb.out
      rw [hsame_dc, hq_orb, Quotient.out_eq' orb]
    exact h2.trans h1
  have hweight (orb : Quotient (MulAction.orbitRel M V)) :
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_u.map (MulAut.conj (toDC orb).out).toMonoidHom) =
        (Nat.card (M ⧸ MulAction.stabilizer M orb.out) : ℂ) := by
    have hmem : (toDC orb).out ∈ DoubleCoset.doubleCoset (glUpperOne u orb.out.out.1) (Z_δ : Set _) K_u := by
      have hmk : DoubleCoset.mk Z_δ K_u (toDC orb).out =
          DoubleCoset.mk Z_δ K_u (glUpperOne u orb.out.out.1) := by
        rw [DoubleCoset.out_eq']
      exact DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.eq.mp hmk.symm)
    rcases DoubleCoset.mem_doubleCoset.mp hmem with ⟨z, hz, k', hk', hq_out⟩
    rw [hq_out, commensIndex_doubleCoset_eq Z_δ K_u hz hk', hM_eq]
    have hq_orb : (QuotientAddGroup.mk orb.out.out : V) = orb.out := Quotient.out_eq' orb.out
    rw [hstab orb.out.out, hq_orb]
    let H := MulAction.stabilizer M orb.out
    have hsub_eq : (H.map M.subtype).subgroupOf M = H := by
      ext m; simp [Subgroup.mem_subgroupOf, Subgroup.mem_map]
    have hfin_MH : Finite (M ⧸ (H.map M.subtype).subgroupOf M) := by
      rw [hsub_eq]
      exact Finite.of_injective
        (Quotient.lift (fun m : M ↦ m • orb.out) fun m₁ m₂ h ↦ by
          have h12 : m₁⁻¹ * m₂ ∈ H := QuotientGroup.leftRel_apply.mp h
          rw [MulAction.mem_stabilizer_iff] at h12
          calc m₁ • orb.out = m₁ • ((m₁⁻¹ * m₂) • orb.out) := by rw [h12]
            _ = m₂ • orb.out := by rw [← mul_smul]; simp)
        (Quotient.ind fun m₁ ↦ Quotient.ind fun m₂ h ↦ by
          change m₁ • orb.out = m₂ • orb.out at h
          exact QuotientGroup.eq.mpr (by
            change m₁⁻¹ * m₂ ∈ H
            rw [MulAction.mem_stabilizer_iff, mul_smul, ← h, inv_smul_smul]))
    have heq_sub : H.map M.subtype ≤ M := by rintro _ ⟨m, _, rfl⟩; exact m.2
    rw [commensIndex_eq_natCard_of_le M (H.map M.subtype) heq_sub, hsub_eq]
  let fV (x : V) : ℂ := φ ((glUpperOne u x.out.1)⁻¹ * δ * (glUpperOne u x.out.1))
  have hfV_dc {x y : B_c} (hmk : DoubleCoset.mk Z_δ K_u (glUpperOne u x.1) =
      DoubleCoset.mk Z_δ K_u (glUpperOne u y.1)) :
      φ ((glUpperOne u x.1)⁻¹ * δ * (glUpperOne u x.1)) =
      φ ((glUpperOne u y.1)⁻¹ * δ * (glUpperOne u y.1)) := by
    rcases DoubleCoset.eq.mp hmk with ⟨z, hz, k', hk', heq⟩
    have hzd : z⁻¹ * δ * z = δ := by
      have hcm : δ * z = z * δ := hz δ rfl
      calc z⁻¹ * δ * z = z⁻¹ * (δ * z) := by group
        _ = z⁻¹ * (z * δ) := by rw [hcm]
        _ = δ := by group
    have hconj : (glUpperOne u y.1)⁻¹ * δ * (glUpperOne u y.1) =
        k'⁻¹ * ((glUpperOne u x.1)⁻¹ * δ * (glUpperOne u x.1)) * k' := by
      rw [heq]
      calc (z * glUpperOne u x.1 * k')⁻¹ * δ * (z * glUpperOne u x.1 * k')
          = k'⁻¹ * ((glUpperOne u x.1)⁻¹ * (z⁻¹ * δ * z) * glUpperOne u x.1) * k' := by group
        _ = _ := by rw [hzd]
    rw [hconj, hφ_conj _ k' hk']
  have hfV_inv (m : M) (x : V) : fV (m • x) = fV x := hfV_dc (hsame_dc.mpr (by
    have hq1 : (QuotientAddGroup.mk (m • x).out : V) = m • x := Quotient.out_eq' (m • x)
    have hq2 : (QuotientAddGroup.mk x.out : V) = x := Quotient.out_eq' x
    rw [hq1, hq2]
    exact Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨m, rfl⟩)))
  have hfV_orb (orb : Quotient (MulAction.orbitRel M V)) :
      φ ((toDC orb).out⁻¹ * δ * (toDC orb).out) = fV orb.out := by
    have hmem : (toDC orb).out ∈ DoubleCoset.doubleCoset (glUpperOne u orb.out.out.1) (Z_δ : Set _) K_u := by
      have hmk : DoubleCoset.mk Z_δ K_u (toDC orb).out =
          DoubleCoset.mk Z_δ K_u (glUpperOne u orb.out.out.1) := by
        rw [DoubleCoset.out_eq']
      exact DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.eq.mp hmk.symm)
    rcases DoubleCoset.mem_doubleCoset.mp hmem with ⟨z, hz, k', hk', hq_out⟩
    have hzd : z⁻¹ * δ * z = δ := by
      have hcm : δ * z = z * δ := hz δ rfl
      calc z⁻¹ * δ * z = z⁻¹ * (δ * z) := by group
        _ = z⁻¹ * (z * δ) := by rw [hcm]
        _ = δ := by group
    have heq : (toDC orb).out⁻¹ * δ * (toDC orb).out =
        k'⁻¹ * ((glUpperOne u orb.out.out.1)⁻¹ * δ * (glUpperOne u orb.out.out.1)) * k' := by
      rw [hq_out]
      calc (z * glUpperOne u orb.out.out.1 * k')⁻¹ * δ * (z * glUpperOne u orb.out.out.1 * k')
          = k'⁻¹ * ((glUpperOne u orb.out.out.1)⁻¹ * (z⁻¹ * δ * z) * glUpperOne u orb.out.out.1) * k' := by group
        _ = _ := by rw [hzd]
    rw [heq, hφ_conj _ k' hk']
  let _ : Fintype (Quotient (MulAction.orbitRel M V)) := Fintype.ofFinite _
  have htsum_eq :
      (∑' orb : Quotient (MulAction.orbitRel M V),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_u.map (MulAut.conj (toDC orb).out).toMonoidHom) *
        φ ((toDC orb).out⁻¹ * δ * (toDC orb).out)) =
      ∑ orb : Quotient (MulAction.orbitRel M V),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_u.map (MulAut.conj (toDC orb).out).toMonoidHom) *
        φ ((toDC orb).out⁻¹ * δ * (toDC orb).out) := tsum_fintype _
  rw [tsum_eq_sum (s := Finset.univ.image toDC) (fun q hq ↦ by
    have hm0 : φ (q.out⁻¹ * δ * q.out) = 0 := by
      by_contra hne0
      exact hq (Finset.mem_image.mpr (by obtain ⟨orb, horb⟩ := hcover q hne0; exact ⟨orb, Finset.mem_univ orb, horb⟩))
    rw [hm0, mul_zero]), Finset.sum_image (fun a _ b _ h ↦ htoDC_inj h), ← htsum_eq]
  exact tsum_orbit_card_eq_card (G := M) (α := V) fV hfV_inv _ (fun orb ↦ by
    rw [hweight orb, hfV_orb orb])

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
