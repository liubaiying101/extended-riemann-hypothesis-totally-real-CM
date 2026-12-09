module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP11
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP33
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP13
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP30
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentityEllipticW

noncomputable def twistedLatticeDoubleCosetEquiv {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) (ϖ : (New.LocField u)ˣ) (hϖ : Valued.v ϖ.1 = WithZero.exp (-1)) :
    (ℤ × (New.LocField u ⧸ (New.LocInt u).toAddSubgroup)) ≃
      DoubleCoset.Quotient
        (Subgroup.zpowers (Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ) : Set _)
        (New.localIntGL (Fin 2) u : Set (GL (Fin 2) (New.LocField u))) :=
  let Λ₀ : Subgroup (GL (Fin 2) (New.LocField u)) :=
    Subgroup.zpowers (Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ)
  let K_u := New.localIntGL (Fin 2) u
  Equiv.ofBijective
    (fun p ↦ DoubleCoset.mk Λ₀ K_u (diagGL2 (1 : (New.LocField u)ˣ) (ϖ ^ p.1) * uMat p.2.out))
    ⟨fun ⟨e₁, q₁⟩ ⟨e₂, q₂⟩ h ↦ by
      obtain ⟨l, hl, k, hk, heq⟩ := DoubleCoset.eq.mp h
      obtain ⟨a, rfl⟩ := hl
      have hs : Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ ^ a = diagGL2 (ϖ ^ a) (ϖ ^ a) :=
        scalar_zpow_eq_diagGL2 ϖ a
      have hk_eq : k = (uMat q₁.out)⁻¹ * diagGL2 (ϖ ^ (-a)) (ϖ ^ (e₂ - e₁ - a)) * uMat q₂.out := by
        have hinv : (diagGL2 (ϖ ^ a) (ϖ ^ (a + e₁)))⁻¹ = diagGL2 (ϖ ^ (-a)) (ϖ ^ (-(a + e₁))) := by
          rw [diagGL2_inv, zpow_neg, zpow_neg]
        have hl1 : diagGL2 (ϖ ^ a) (ϖ ^ a) * diagGL2 (1 : (New.LocField u)ˣ) (ϖ ^ e₁) =
            diagGL2 (ϖ ^ a) (ϖ ^ (a + e₁)) := by
          rw [diagGL2_mul, mul_one, zpow_add]
        have hinv2 : diagGL2 (ϖ ^ (-a)) (ϖ ^ (-(a + e₁))) *
            diagGL2 (1 : (New.LocField u)ˣ) (ϖ ^ e₂) =
            diagGL2 (ϖ ^ (-a)) (ϖ ^ (e₂ - e₁ - a)) := by
          rw [diagGL2_mul, mul_one, ← zpow_add]
          congr 2; ring
        calc k = (uMat q₁.out)⁻¹ * (diagGL2 (ϖ ^ a) (ϖ ^ (a + e₁)))⁻¹ *
              ((diagGL2 (ϖ ^ a) (ϖ ^ a) * (diagGL2 1 (ϖ ^ e₁) * uMat q₁.out)) * k) := by
                rw [← mul_assoc (diagGL2 (ϖ ^ a) (ϖ ^ a)) (diagGL2 1 (ϖ ^ e₁)) (uMat q₁.out), hl1]
                group
          _ = (uMat q₁.out)⁻¹ * diagGL2 (ϖ ^ (-a)) (ϖ ^ (-(a + e₁))) *
              (diagGL2 1 (ϖ ^ e₂) * uMat q₂.out) := by
                rw [← hs, heq, hinv]
          _ = (uMat q₁.out)⁻¹ * diagGL2 (ϖ ^ (-a)) (ϖ ^ (e₂ - e₁ - a)) * uMat q₂.out := by
                rw [← mul_assoc, mul_assoc (uMat q₁.out)⁻¹, hinv2, mul_assoc]
      have hk_val : k.1 = !![(ϖ ^ (-a) : New.LocField u),
            (ϖ ^ (-a) : New.LocField u) * q₂.out - (ϖ ^ (e₂ - e₁ - a) : New.LocField u) * q₁.out;
            0, (ϖ ^ (e₂ - e₁ - a) : New.LocField u)] := by
        rw [hk_eq]
        simpa [Units.val_zpow_eq_zpow_val] using
          uMat_inv_diag_mul (ϖ ^ (-a)) (ϖ ^ (e₂ - e₁ - a)) q₁.out q₂.out
      rw [mem_intGL_iff_det_fin2] at hk
      have h00 : Valued.v (k 0 0) ≤ 1 := hk.1 0 0
      have h11 : Valued.v (k 1 1) ≤ 1 := hk.1 1 1
      have hdet : Valued.v k.1.det = 1 := hk.2
      have h01 : Valued.v (k 0 1) ≤ 1 := hk.1 0 1
      have h00_v : Valued.v (k 0 0) = WithZero.exp a := by
        have h00_eq : k.1 0 0 = ϖ.1 ^ (-a) := by rw [hk_val]; rfl
        rw [h00_eq, map_zpow₀, hϖ, ← WithZero.exp_zsmul, smul_eq_mul]; congr 1; ring
      have h11_v : Valued.v (k 1 1) = WithZero.exp (a + e₁ - e₂) := by
        have h11_eq : k.1 1 1 = ϖ.1 ^ (e₂ - e₁ - a) := by rw [hk_val]; rfl
        rw [h11_eq, map_zpow₀, hϖ, ← WithZero.exp_zsmul, smul_eq_mul]; congr 1; ring
      have hdet_v : Valued.v k.1.det = WithZero.exp (2 * a + e₁ - e₂) := by
        have hdet_eq : k.1.det = ϖ.1 ^ (-a) * ϖ.1 ^ (e₂ - e₁ - a) := by
          rw [hk_val, Matrix.det_fin_two]; simp
        rw [hdet_eq, map_mul, map_zpow₀, map_zpow₀, hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_zsmul,
          smul_eq_mul, ← WithZero.exp_add]; congr 1; ring
      rw [h00_v, ← WithZero.exp_zero, WithZero.exp_le_exp] at h00
      rw [h11_v, ← WithZero.exp_zero, WithZero.exp_le_exp] at h11
      rw [hdet_v, ← WithZero.exp_zero, WithZero.exp_inj] at hdet
      have ha0 : a = 0 := by omega
      have he : e₁ = e₂ := by omega
      have h01_eq : k 0 1 = q₂.out - q₁.out := by
        rw [hk_val, ha0, he]; simp
      rw [h01_eq] at h01
      have hsub : -q₁.out + q₂.out ∈ New.LocInt u := by
        change Valued.v (-q₁.out + q₂.out) ≤ 1
        rwa [show -q₁.out + q₂.out = q₂.out - q₁.out by ring]
      exact Prod.ext he (by rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]; exact QuotientAddGroup.eq.mpr hsub),
    fun x ↦ by
      obtain ⟨q, hq⟩ := (diagDoubleCosetEquiv u ϖ hϖ).surjective
        (DoubleCoset.mk (diagLattice ϖ) K_u x.out)
      obtain ⟨l, ⟨a, b, rfl⟩, k, hk, heq⟩ := DoubleCoset.eq.mp hq
      have hspl : diagGL2 (ϖ ^ a) (ϖ ^ b) =
          Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ ^ a * diagGL2 1 (ϖ ^ (b - a)) := by
        have hs : Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ ^ a = diagGL2 (ϖ ^ a) (ϖ ^ a) :=
          scalar_zpow_eq_diagGL2 ϖ a
        rw [hs, diagGL2_mul, mul_one, ← zpow_add]
        congr 2; ring
      refine ⟨⟨b - a, q⟩, ?_⟩
      change DoubleCoset.mk Λ₀ K_u (diagGL2 1 (ϖ ^ (b - a)) * uMat q.out) = x
      rw [← Quotient.out_eq x]
      refine DoubleCoset.eq.mpr ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ ^ a, ⟨a, rfl⟩, k, hk, ?_⟩
      calc x.out = diagGL2 (ϖ ^ a) (ϖ ^ b) * uMat q.out * k := heq
        _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ ^ a * diagGL2 1 (ϖ ^ (b - a))) * uMat q.out * k := by
            rw [hspl]
        _ = Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ ^ a * (diagGL2 1 (ϖ ^ (b - a)) * uMat q.out) * k := by
            group⟩

lemma twisted_e1_mat_entries {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (α' ϖ_w : (New.LocField w)ˣ)
    (hσ_ϖw : New.locMap (quadExtGalAut F d).toRingHom hwσ ϖ_w.1 = ϖ_w.1)
    (e : ℤ) (z : New.LocField w) :
    let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
    let σ_loc := Matrix.GeneralLinearGroup.map σ
    let γ'' : GL (Fin 2) (New.LocField w) :=
      Matrix.GeneralLinearGroup.mk'' !![0, 1; α'.1, 0] (by simp [Matrix.det_fin_two])
    let g := diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ e) * uMat z
    (g⁻¹ * γ'' * σ_loc g).1 =
      !![-α'.1 * ϖ_w.1 ^ (-e) * z,
          ϖ_w.1 ^ e - α'.1 * ϖ_w.1 ^ (-e) * (z * σ z);
        α'.1 * ϖ_w.1 ^ (-e),
          α'.1 * ϖ_w.1 ^ (-e) * σ z] ∧
    (g⁻¹ * γ'' * σ_loc g).1.det = -α'.1 := by
  intro σ σ_loc γ'' g
  have hσ_g : σ_loc g = diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ e) * uMat (σ z) := by
    dsimp only [g, σ_loc]
    rw [map_mul, map_diagGL2, map_uMat, map_one, map_zpow,
      show Units.map σ.toMonoidHom ϖ_w = ϖ_w from Units.ext hσ_ϖw]
  have hinv_g : g⁻¹ = uMat (-z) * diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ (-e)) := by
    dsimp only [g]
    rw [mul_inv_rev, uMat_inv, diagGL2_inv, inv_one, zpow_neg]
  have hM : (g⁻¹ * γ'' * σ_loc g).1 =
      !![-α'.1 * ϖ_w.1 ^ (-e) * z, ϖ_w.1 ^ e - α'.1 * ϖ_w.1 ^ (-e) * (z * σ z);
        α'.1 * ϖ_w.1 ^ (-e), α'.1 * ϖ_w.1 ^ (-e) * σ z] := by
    rw [hinv_g, hσ_g]
    refine Matrix.ext fun i j ↦ ?_
    have hd_inv : (diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ (-e))).1 =
        !![1, 0; 0, ϖ_w.1 ^ (-e)] := by
      refine Matrix.ext fun a b ↦ ?_; fin_cases a <;> fin_cases b <;> simp [diagGL2_val]
    have hd_pos : (diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ e)).1 =
        !![1, 0; 0, ϖ_w.1 ^ e] := by
      refine Matrix.ext fun a b ↦ ?_; fin_cases a <;> fin_cases b <;> simp [diagGL2_val]
    have hu1 : (uMat (-z)).1 = !![1, -z; 0, 1] := uMat_val (-z)
    have hu2 : (uMat (σ z)).1 = !![1, σ z; 0, 1] := uMat_val (σ z)
    have hγ : γ''.1 = !![0, 1; α'.1, 0] := rfl
    change (((uMat (-z)).1 * (diagGL2 1 (ϖ_w ^ (-e))).1 * γ''.1) *
      ((diagGL2 1 (ϖ_w ^ e)).1 * (uMat (σ z)).1)) i j = _
    rw [hd_inv, hd_pos, hu1, hu2, hγ]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, add_zero, zero_add, mul_one, one_mul]
      ring
    · obtain rfl := Fin.eq_zero j'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
      ring
    · obtain rfl := Fin.eq_zero i'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
      ring
    · obtain rfl := Fin.eq_zero i'; obtain rfl := Fin.eq_zero j'
      rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
      ring
  refine ⟨hM, ?_⟩
  rw [hM, Matrix.det_fin_two]
  have hϖ_ne : ϖ_w.1 ≠ 0 := ϖ_w.ne_zero
  calc (-α'.1 * ϖ_w.1 ^ (-e) * z) * (α'.1 * ϖ_w.1 ^ (-e) * σ z) -
        (ϖ_w.1 ^ e - α'.1 * ϖ_w.1 ^ (-e) * (z * σ z)) * (α'.1 * ϖ_w.1 ^ (-e))
      = -(α'.1 * (ϖ_w.1 ^ (-e) * ϖ_w.1 ^ e)) := by ring
    _ = -α'.1 := by rw [← zpow_add₀ hϖ_ne, neg_add_cancel, zpow_zero, mul_one]

lemma twisted_e1_well_eq {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (ϖ_w_int : New.LocInt w) (hϖw_v : Valued.v ϖ_w_int.1 = WithZero.exp (-1))
    (n : ℕ) (α_target : New.LocField w) (x y : New.LocInt w)
    (hxy : (QuotientAddGroup.mk x : New.LocInt w ⧸ (AddMonoidHom.mulLeft (ϖ_w_int ^ n)).range) =
      QuotientAddGroup.mk y) :
    let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
    Valued.v (x.1 * σ x.1 - α_target) ≤ WithZero.exp (-(n : ℤ)) ↔
      Valued.v (y.1 * σ y.1 - α_target) ≤ WithZero.exp (-(n : ℤ)) := by
  intro σ
  have hmem := QuotientAddGroup.eq.mp hxy
  rw [locInt_mulLeft_pow_iff w ϖ_w_int hϖw_v n] at hmem
  have hdiff : Valued.v (y.1 * σ y.1 - x.1 * σ x.1) ≤ WithZero.exp (-(n : ℤ)) := by
    have heq : y.1 * σ y.1 - x.1 * σ x.1 = (y.1 - x.1) * σ y.1 + x.1 * σ (y.1 - x.1) := by
      rw [map_sub]; ring
    rw [heq]
    refine Valued.v.map_add_le ?_ ?_
    · rw [map_mul, show y.1 - x.1 = (-x + y).1 from by push_cast; ring]
      calc Valued.v ((-x + y).1) * Valued.v (σ y.1)
          ≤ WithZero.exp (-(n : ℤ)) * 1 :=
            mul_le_mul hmem (by rw [v_locSigma F hwσ]; exact y.2) zero_le zero_le
        _ = WithZero.exp (-(n : ℤ)) := mul_one _
    · rw [map_mul, v_locSigma F hwσ, show y.1 - x.1 = (-x + y).1 from by push_cast; ring]
      calc Valued.v x.1 * Valued.v ((-x + y).1)
          ≤ 1 * WithZero.exp (-(n : ℤ)) := mul_le_mul x.2 hmem zero_le zero_le
        _ = WithZero.exp (-(n : ℤ)) := one_mul _
  constructor <;> intro h
  · rw [show y.1 * σ y.1 - α_target = (x.1 * σ x.1 - α_target) + (y.1 * σ y.1 - x.1 * σ x.1) by ring]
    exact Valued.v.map_add_le h hdiff
  · rw [show x.1 * σ x.1 - α_target = (y.1 * σ y.1 - α_target) - (y.1 * σ y.1 - x.1 * σ x.1) by ring]
    exact Valued.v.map_sub_le h hdiff

lemma twisted_e1_quot_lift_card {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (k u : ℕ) (ϖ_w : (New.LocField w)ˣ) (hϖw_v : Valued.v ϖ_w.1 = WithZero.exp (-1))
    (α_target : New.LocField w) :
    let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
    let ϖ_w_int : New.LocInt w := ⟨ϖ_w.1, hϖw_v.le.trans (WithZero.exp_le_exp.mpr (by omega))⟩
    let R_full := New.LocInt w ⧸ (AddMonoidHom.mulLeft (ϖ_w_int ^ (k + u + 1))).range
    Nat.card { q : New.LocField w ⧸ (New.LocInt w).toAddSubgroup |
        Valued.v q.out ≤ WithZero.exp ((k + u + 1 : ℕ) : ℤ) ∧
        Valued.v ((ϖ_w.1 ^ (k + u + 1) * q.out) * σ (ϖ_w.1 ^ (k + u + 1) * q.out) - α_target) ≤
          WithZero.exp (-((u + 1 : ℕ) : ℤ)) } =
      Nat.card { r : R_full | Valued.v (r.out.1 * σ r.out.1 - α_target) ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) } := by
  intro σ ϖ_w_int R_full
  have hsub_full_u : (AddMonoidHom.mulLeft (ϖ_w_int ^ (k + u + 1))).range ≤
      (AddMonoidHom.mulLeft (ϖ_w_int ^ (u + 1))).range := fun a ha ↦ by
    rw [locInt_mulLeft_pow_iff w ϖ_w_int hϖw_v (k + u + 1)] at ha
    rw [locInt_mulLeft_pow_iff w ϖ_w_int hϖw_v (u + 1)]
    exact le_trans ha (WithZero.exp_le_exp.mpr (by omega))
  have hwell_full (x y : New.LocInt w)
      (hxy : (QuotientAddGroup.mk x : R_full) = QuotientAddGroup.mk y) :
      Valued.v (x.1 * σ x.1 - α_target) ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) ↔
        Valued.v (y.1 * σ y.1 - α_target) ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) :=
    twisted_e1_well_eq hwσ ϖ_w_int hϖw_v (u + 1) α_target x y
      (QuotientAddGroup.eq.mpr (hsub_full_u (QuotientAddGroup.eq.mp hxy)))
  have h_quot_int (q : New.LocField w ⧸ (New.LocInt w).toAddSubgroup)
      (hq : Valued.v q.out ≤ WithZero.exp ((k + u + 1 : ℕ) : ℤ)) :
      Valued.v (ϖ_w.1 ^ (k + u + 1) * q.out) ≤ 1 := by
    rw [map_mul, map_pow, hϖw_v, ← WithZero.exp_nsmul, nsmul_eq_mul]
    calc WithZero.exp (((k + u + 1 : ℕ) : ℤ) * -1) * Valued.v q.out
        ≤ WithZero.exp (((k + u + 1 : ℕ) : ℤ) * -1) * WithZero.exp ((k + u + 1 : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_left hq zero_le
      _ = 1 := by
          rw [← WithZero.exp_add,
            show ((k + u + 1 : ℕ) : ℤ) * -1 + ((k + u + 1 : ℕ) : ℤ) = 0 by ring,
            WithZero.exp_zero]
  let fwd : { q : New.LocField w ⧸ (New.LocInt w).toAddSubgroup |
        Valued.v q.out ≤ WithZero.exp ((k + u + 1 : ℕ) : ℤ) ∧
        Valued.v ((ϖ_w.1 ^ (k + u + 1) * q.out) * σ (ϖ_w.1 ^ (k + u + 1) * q.out) - α_target) ≤
          WithZero.exp (-((u + 1 : ℕ) : ℤ)) } →
      { r : R_full | Valued.v (r.out.1 * σ r.out.1 - α_target) ≤ WithZero.exp (-((u + 1 : ℕ) : ℤ)) } :=
    fun q ↦
      let y : New.LocInt w := ⟨ϖ_w.1 ^ (k + u + 1) * q.1.out, h_quot_int q.1 q.2.1⟩
      ⟨QuotientAddGroup.mk y, (hwell_full _ y (Quotient.out_eq _)).mpr q.2.2⟩
  have hinj : Function.Injective fwd := by
    intro q₁ q₂ h
    apply Subtype.ext
    have hmk : (QuotientAddGroup.mk ⟨ϖ_w.1 ^ (k + u + 1) * q₁.1.out, h_quot_int q₁.1 q₁.2.1⟩ : R_full) =
        QuotientAddGroup.mk ⟨ϖ_w.1 ^ (k + u + 1) * q₂.1.out, h_quot_int q₂.1 q₂.2.1⟩ :=
      congrArg Subtype.val h
    have hmem := QuotientAddGroup.eq.mp hmk
    rw [locInt_mulLeft_pow_iff w ϖ_w_int hϖw_v (k + u + 1)] at hmem
    conv_lhs => rw [← Quotient.out_eq q₁.1]
    conv_rhs => rw [← Quotient.out_eq q₂.1]
    apply QuotientAddGroup.eq.mpr
    change Valued.v (-q₁.1.out + q₂.1.out) ≤ 1
    have hpow1 : ϖ_w.1 ^ (-((k + u + 1 : ℕ) : ℤ)) * ϖ_w.1 ^ (k + u + 1) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ ϖ_w.ne_zero, neg_add_cancel, zpow_zero]
    have heq : -q₁.1.out + q₂.1.out =
        ϖ_w.1 ^ (-((k + u + 1 : ℕ) : ℤ)) * (-(ϖ_w.1 ^ (k + u + 1) * q₁.1.out) + ϖ_w.1 ^ (k + u + 1) * q₂.1.out) := by
      calc -q₁.1.out + q₂.1.out
          = (ϖ_w.1 ^ (-((k + u + 1 : ℕ) : ℤ)) * ϖ_w.1 ^ (k + u + 1)) * (-q₁.1.out + q₂.1.out) := by
            rw [hpow1, one_mul]
        _ = _ := by ring
    rw [heq, map_mul, map_zpow₀, hϖw_v, ← WithZero.exp_zsmul, smul_eq_mul]
    calc WithZero.exp (-((k + u + 1 : ℕ) : ℤ) * -1) *
          Valued.v (-(ϖ_w.1 ^ (k + u + 1) * q₁.1.out) + ϖ_w.1 ^ (k + u + 1) * q₂.1.out)
        ≤ WithZero.exp ((k + u + 1 : ℕ) : ℤ) * WithZero.exp (-((k + u + 1 : ℕ) : ℤ)) :=
          mul_le_mul (WithZero.exp_le_exp.mpr (by omega)) hmem zero_le zero_le
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  have hsurj : Function.Surjective fwd := by
    intro r
    let z := ϖ_w.1 ^ (-((k + u + 1 : ℕ) : ℤ)) * r.1.out.1
    let q : New.LocField w ⧸ (New.LocInt w).toAddSubgroup := QuotientAddGroup.mk z
    have hq_diff : Valued.v (q.out - z) ≤ 1 := by
      have hmem := QuotientAddGroup.eq.mp (Quotient.out_eq q)
      rw [show q.out - z = -(-q.out + z) by ring]
      exact (New.LocInt w).toAddSubgroup.neg_mem hmem
    have hprod_diff : Valued.v (ϖ_w.1 ^ (k + u + 1) * q.out - r.1.out.1) ≤
        WithZero.exp (-((k + u + 1 : ℕ) : ℤ)) := by
      have hpow1 : ϖ_w.1 ^ (k + u + 1) * ϖ_w.1 ^ (-((k + u + 1 : ℕ) : ℤ)) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ ϖ_w.ne_zero, add_neg_cancel, zpow_zero]
      have heq : ϖ_w.1 ^ (k + u + 1) * q.out - r.1.out.1 =
          ϖ_w.1 ^ (k + u + 1) * (q.out - z) := by
        dsimp only [z]
        calc ϖ_w.1 ^ (k + u + 1) * q.out - r.1.out.1
            = ϖ_w.1 ^ (k + u + 1) * q.out -
              (ϖ_w.1 ^ (k + u + 1) * ϖ_w.1 ^ (-((k + u + 1 : ℕ) : ℤ))) * r.1.out.1 := by
              rw [hpow1, one_mul]
          _ = _ := by ring
      rw [heq, map_mul, map_pow, hϖw_v, ← WithZero.exp_nsmul, nsmul_eq_mul]
      calc WithZero.exp (((k + u + 1 : ℕ) : ℤ) * -1) * Valued.v (q.out - z)
          ≤ WithZero.exp (-((k + u + 1 : ℕ) : ℤ)) * 1 := by
            refine mul_le_mul (WithZero.exp_le_exp.mpr (by omega)) hq_diff zero_le zero_le
        _ = WithZero.exp (-((k + u + 1 : ℕ) : ℤ)) := mul_one _
    have hy_int : Valued.v (ϖ_w.1 ^ (k + u + 1) * q.out) ≤ 1 := by
      rw [show ϖ_w.1 ^ (k + u + 1) * q.out = r.1.out.1 + (ϖ_w.1 ^ (k + u + 1) * q.out - r.1.out.1) by ring]
      exact Valued.v.map_add_le r.1.out.2
        (hprod_diff.trans (WithZero.exp_le_exp.mpr (by omega)))
    have hy_eq : (QuotientAddGroup.mk ⟨ϖ_w.1 ^ (k + u + 1) * q.out, hy_int⟩ : R_full) = r.1 := by
      conv_rhs => rw [← Quotient.out_eq r.1]
      apply QuotientAddGroup.eq.mpr
      rw [locInt_mulLeft_pow_iff w ϖ_w_int hϖw_v (k + u + 1)]
      change Valued.v (-(ϖ_w.1 ^ (k + u + 1) * q.out) + r.1.out.1) ≤ WithZero.exp (-((k + u + 1 : ℕ) : ℤ))
      rwa [show -(ϖ_w.1 ^ (k + u + 1) * q.out) + r.1.out.1 =
        -(ϖ_w.1 ^ (k + u + 1) * q.out - r.1.out.1) by ring, Valuation.map_neg Valued.v]
    have hq_le : Valued.v q.out ≤ WithZero.exp ((k + u + 1 : ℕ) : ℤ) := by
      rw [map_mul, map_pow, hϖw_v, ← WithZero.exp_nsmul, nsmul_eq_mul] at hy_int
      calc Valued.v q.out = WithZero.exp ((k + u + 1 : ℕ) : ℤ) *
            (WithZero.exp (((k + u + 1 : ℕ) : ℤ) * -1) * Valued.v q.out) := by
            rw [← mul_assoc, ← WithZero.exp_add,
              show ((k + u + 1 : ℕ) : ℤ) + ((k + u + 1 : ℕ) : ℤ) * -1 = 0 by ring,
              WithZero.exp_zero, one_mul]
        _ ≤ WithZero.exp ((k + u + 1 : ℕ) : ℤ) * 1 := mul_le_mul_of_nonneg_left hy_int zero_le
        _ = WithZero.exp ((k + u + 1 : ℕ) : ℤ) := mul_one _
    exact ⟨⟨q, ⟨hq_le, (hwell_full _ r.1.out (hy_eq.trans (Quotient.out_eq r.1).symm)).mpr r.2⟩⟩, Subtype.ext hy_eq⟩
  exact Nat.card_congr (Equiv.ofBijective fwd ⟨hinj, hsurj⟩)

end CoreIdentityEllipticW

end Lib.HilbertGalois.QBCI
