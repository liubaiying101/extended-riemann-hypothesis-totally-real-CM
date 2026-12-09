module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeNonNorm
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeNonNormRamSplit
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeNonNormSplitInert
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorShiftMatch
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceNorm
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceNormAux
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeNonNormInert
import Lib.HilbertGalois.Quaternion.QuadBaseChangeNonNormSplitInertAux
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Unified shifted non-norm vanishing (inert and ramified places)

Combines `local_orbital_inert_eq_zero_of_nonNorm`, `QBCNN.local_orbital_inert_split_nonNorm`,
`local_orbital_ramified_eq_zero_of_nonNorm`, and `QBCNN.local_orbital_ramified_split_nonNorm` into
`local_orbital_eq_zero_of_not_isLocalTwistedNormAt_shift`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- Unified inert + ramified non-norm vanishing (with arbitrary central-scalar shift `s_v = N(z_w)⁻¹`):
if `¬ IsLocalTwistedNormAt F d w hwσ δ`, the local `F`-orbital integral vanishes. -/
theorem local_orbital_eq_zero_of_not_isLocalTwistedNormAt_shift
    {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    {δ : GL (Fin 2) F}
    (hreg : (δ : Matrix (Fin 2) (Fin 2) F).trace ^ 2 ≠ 4 * (δ.det : F))
    (hnot : ¬ IsLocalTwistedNormAt F d w hwσ δ) (n : ℕ) (z_w : (New.LocField w)ˣ) :
    let v := w.below F
    let K_v := New.localIntGL (Fin 2) v
    let δ_v := Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField v)) δ
    let s_v := Matrix.GeneralLinearGroup.scalar (Fin 2) (localNormAt F hd h2 hσ w hwσ z_w)⁻¹
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ_v}
    (w.q = v.q ^ 2 →
      (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        localConvPow v K_v (localInertBaseFn v) n (s_v * (q.out⁻¹ * δ_v * q.out))) = 0) ∧
    (w.asIdeal.ramificationIdx (𝓞 F) = 2 →
      (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        localKAvg v (localRamBaseSubgroup v)
          (fun g ↦ localRamHeckeTPow F d w hwσ n (s_v * g)) (q.out⁻¹ * δ_v * q.out)) = 0) := by
  intro v K_v δ_v s_v Z_δ
  let c_v : (New.LocField v)ˣ := (localNormAt F hd h2 hσ w hwσ z_w)⁻¹
  let δ' := s_v * δ_v
  have hZ_eq : Subgroup.centralizer {δ'} = Z_δ := by
    ext g; simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq, Z_δ]
    have hcomm := scalar_comm_gl2_factor c_v g
    constructor <;> intro h
    · exact mul_left_cancel (by
        calc s_v * (δ_v * g) = (s_v * δ_v) * g := by group
          _ = g * (s_v * δ_v) := h
          _ = (g * s_v) * δ_v := by group
          _ = (s_v * g) * δ_v := by rw [hcomm]
          _ = s_v * (g * δ_v) := by group)
    · calc (s_v * δ_v) * g = s_v * (δ_v * g) := by group
        _ = s_v * (g * δ_v) := by rw [h]
        _ = (s_v * g) * δ_v := by group
        _ = (g * s_v) * δ_v := by rw [← hcomm]
        _ = g * (s_v * δ_v) := by group
  have hreg_v : δ_v.1.trace ^ 2 ≠ 4 * (δ_v.det : New.LocField v) := fun heq ↦ hreg (by
    apply (algebraMap F (New.LocField v)).injective
    have htr : δ_v.1.trace = algebraMap F (New.LocField v) δ.1.trace := by
      simp [δ_v, Matrix.trace_fin_two]
    have hdet : (δ_v.det : New.LocField v) = algebraMap F (New.LocField v) (δ.det : F) := by
      simp [δ_v, Matrix.GeneralLinearGroup.map_det]
    simpa [htr, hdet, map_pow, map_mul, map_ofNat] using heq)
  have hreg' : δ'.1.trace ^ 2 ≠ 4 * (δ'.det : New.LocField v) := fun heq ↦ hreg_v (by
    have htr : δ'.1.trace = (c_v : New.LocField v) * δ_v.1.trace := by
      have hs : s_v.1 = Matrix.scalar (Fin 2) (c_v : New.LocField v) := rfl
      change (s_v.1 * δ_v.1).trace = _; rw [hs, Matrix.trace_fin_two]; simp [Matrix.trace_fin_two]; ring
    have hdet : (δ'.det : New.LocField v) = (c_v : New.LocField v) ^ 2 * (δ_v.det : New.LocField v) := by
      dsimp only [δ']
      rw [map_mul, Units.val_mul]
      have hsd : (s_v.det : New.LocField v) = (c_v : New.LocField v) ^ 2 := by
        change (Matrix.scalar (Fin 2) (c_v : New.LocField v)).det = _
        rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two, sq]
      rw [hsd]
    rw [htr, hdet, mul_pow] at heq
    exact mul_left_cancel₀ (pow_ne_zero 2 c_v.ne_zero) (by linear_combination heq))
  have hc_norm : localQuadChar F d w hwσ c_v = 1 := by
    rw [show c_v = localNormAt F hd h2 hσ w hwσ z_w⁻¹ from (map_inv _ _).symm]
    exact localQuadChar_localNormAt F hd h2 hσ w hwσ z_w⁻¹
  have hchar_mul_norm (x : (New.LocField v)ˣ) :
      localQuadChar F d w hwσ (c_v * x) = localQuadChar F d w hwσ x := by
    have ⟨yc, hyc⟩ : ∃ y : (New.LocField w)ˣ,
        Units.map (New.locMap (algebraMap F (quadExtField F d)) rfl).toMonoidHom c_v =
          y * Units.map (New.locMap (quadExtGalAut F d).toRingHom hwσ).toMonoidHom y := by
      dsimp only [localQuadChar] at hc_norm
      split_ifs at hc_norm with h; exact h; norm_num at hc_norm
    simp only [localQuadChar]
    congr 1; apply propext
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨yc⁻¹ * y, ?_⟩
      rw [map_mul, hyc] at hy
      rw [map_mul, map_inv]
      have h1 : Units.map (New.locMap (algebraMap F (quadExtField F d)) rfl).toMonoidHom x =
          (yc * Units.map (New.locMap (quadExtGalAut F d).toRingHom hwσ).toMonoidHom yc)⁻¹ *
            (y * Units.map (New.locMap (quadExtGalAut F d).toRingHom hwσ).toMonoidHom y) :=
        eq_inv_mul_of_mul_eq hy
      rw [h1, mul_inv]
      ac_rfl
    · rintro ⟨y, hy⟩
      refine ⟨yc * y, ?_⟩
      rw [map_mul, hyc, hy, map_mul]
      ac_rfl
  have hdet_eq : δ_v.det = Units.map (algebraMap F (New.LocField v)).toMonoidHom δ.det :=
    Matrix.GeneralLinearGroup.map_det _ _
  have hdet'_char : localQuadChar F d w hwσ δ'.det = localQuadChar F d w hwσ δ_v.det := by
    have hd' : δ'.det = c_v * (c_v * δ_v.det) := Units.ext (by
      dsimp only [δ']
      rw [map_mul, Units.val_mul]
      have hsd : (s_v.det : New.LocField v) = (c_v : New.LocField v) * (c_v : New.LocField v) := by
        change (Matrix.scalar (Fin 2) (c_v : New.LocField v)).det = _
        rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two]
      rw [hsd]; simp [mul_assoc])
    rw [hd', hchar_mul_norm, hchar_mul_norm]
  have hshift_O (φ : GL (Fin 2) (New.LocField v) → ℂ) :
      (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        φ (s_v * (q.out⁻¹ * δ_v * q.out))) =
      ∑' q : DoubleCoset.Quotient (Subgroup.centralizer {δ'} : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup (Subgroup.centralizer {δ'}))
          (Subgroup.centralizer {δ'} ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        φ (q.out⁻¹ * δ' * q.out) := by
    rw [hZ_eq]; refine tsum_congr fun q ↦ ?_; congr 1
    dsimp only [δ', s_v, c_v]; rw [← mul_assoc q.out⁻¹, scalar_comm_gl2_factor _ q.out⁻¹]; group
  have hKAvg_shift (g : GL (Fin 2) (New.LocField v)) :
      localKAvg v (localRamBaseSubgroup v) (fun x ↦ localRamHeckeTPow F d w hwσ n (s_v * x)) g =
        localKAvg v (localRamBaseSubgroup v) (localRamHeckeTPow F d w hwσ n) (s_v * g) := by
    simp only [localKAvg]; congr 1; refine tsum_congr fun k ↦ ?_; congr 1
    dsimp only [s_v]
    rw [← mul_assoc (k.out : GL (Fin 2) (New.LocField v))⁻¹,
      scalar_comm_gl2_factor (localNormAt F hd h2 hσ w hwσ z_w)⁻¹]; group
  simp only [IsLocalTwistedNormAt, not_and_or, not_forall] at hnot
  rcases hnot with hdet_ne | ⟨P, lam₁, lam₂, hne, hdiag, hlam₁_ne1⟩
  · have hdet_m1 : localQuadChar F d w hwσ δ'.det = -1 := by
      rw [hdet'_char, hdet_eq]
      dsimp only [localQuadChar] at hdet_ne ⊢
      split_ifs at hdet_ne ⊢; exact absurd rfl hdet_ne; rfl
    refine ⟨fun hinert ↦ ?_, fun hram ↦ ?_⟩
    · rw [hshift_O]; exact local_orbital_inert_eq_zero_of_nonNorm hd hd8 h2 hσ w hwσ hinert δ' hdet_m1 n
    · simp_rw [hKAvg_shift]; rw [hshift_O]
      exact local_orbital_ramified_eq_zero_of_nonNorm hd hd8 hσ w hwσ hram δ' hreg' hdet_m1 n
  · by_cases hdet_m1 : localQuadChar F d w hwσ δ'.det = -1
    · refine ⟨fun hinert ↦ ?_, fun hram ↦ ?_⟩
      · rw [hshift_O]; exact local_orbital_inert_eq_zero_of_nonNorm hd hd8 h2 hσ w hwσ hinert δ' hdet_m1 n
      · simp_rw [hKAvg_shift]; rw [hshift_O]
        exact local_orbital_ramified_eq_zero_of_nonNorm hd hd8 hσ w hwσ hram δ' hreg' hdet_m1 n
    · have hdet_1 : localQuadChar F d w hwσ δ_v.det = 1 := by
        rw [← hdet'_char]; dsimp only [localQuadChar] at hdet_m1 ⊢
        split_ifs at hdet_m1 ⊢; rfl; exact absurd rfl hdet_m1
      have hdet_mul : (δ_v.det : New.LocField v) = lam₁ * lam₂ := by
        have h1 : (P⁻¹ * δ_v * P).det = δ_v.det := by
          rw [map_mul, map_mul, map_inv, mul_comm _ δ_v.det, mul_assoc, inv_mul_cancel, mul_one]
        rw [← h1]; change (P⁻¹ * δ_v * P).1.det = _; rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_two]; rfl
      have hl1_ne : lam₁ ≠ 0 := fun h0 ↦ δ_v.det.ne_zero (by rw [hdet_mul, h0, zero_mul])
      have hl2_ne : lam₂ ≠ 0 := fun h0 ↦ δ_v.det.ne_zero (by rw [hdet_mul, h0, mul_zero])
      let u₁ : (New.LocField v)ˣ := Units.mk0 lam₁ hl1_ne
      let u₂ : (New.LocField v)ˣ := Units.mk0 lam₂ hl2_ne
      have hu12 : δ_v.det = u₁ * u₂ := Units.ext hdet_mul
      have hu1_m1 : localQuadChar F d w hwσ u₁ = -1 := by
        simp only [localQuadCharVal, hl1_ne, ↓reduceDIte] at hlam₁_ne1
        dsimp only [localQuadChar] at hlam₁_ne1 ⊢
        split_ifs at hlam₁_ne1 ⊢; exact absurd rfl hlam₁_ne1; rfl
      have hdiag' : (P⁻¹ * δ' * P).1 = Matrix.diagonal ![(c_v : New.LocField v) * lam₁, (c_v : New.LocField v) * lam₂] := by
        have h1 : P⁻¹ * δ' * P = s_v * (P⁻¹ * δ_v * P) := by
          dsimp only [δ', s_v, c_v]; rw [← mul_assoc P⁻¹, scalar_comm_gl2_factor _ P⁻¹]; group
        rw [h1, Units.val_mul, show s_v.1 = Matrix.scalar (Fin 2) (c_v : New.LocField v) from rfl, hdiag]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have hne' : (c_v : New.LocField v) * lam₁ ≠ (c_v : New.LocField v) * lam₂ :=
        fun h ↦ hne (mul_left_cancel₀ c_v.ne_zero h)
      refine ⟨fun hinert ↦ ?_, fun hram ↦ ?_⟩
      · have hu2_m1 : localQuadChar F d w hwσ u₂ = -1 := by
          obtain ⟨a, ha⟩ := QBCNN.val_odd_of_localQuadChar_neg_one hd hd8 h2 hσ hwσ hinert u₁ hu1_m1
          have hprod_norm : ∃ y : (New.LocField w)ˣ,
              Units.map (New.locMap (algebraMap F (quadExtField F d)) rfl).toMonoidHom (u₁ * u₂) =
                y * Units.map (New.locMap (quadExtGalAut F d).toRingHom hwσ).toMonoidHom y := by
            rw [← hu12]; dsimp only [localQuadChar] at hdet_1
            split_ifs at hdet_1 with h; exact h; norm_num at hdet_1
          obtain ⟨y, hy⟩ := hprod_norm
          have hv_even : ∃ m : ℤ, Valued.v (u₁.1 * u₂.1) = WithZero.exp (2 * m) := by
            obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr y.ne_zero)
            refine ⟨k.toAdd, ?_⟩
            have h1 := congrArg (fun x : (New.LocField w)ˣ ↦ Valued.v x.1) hy
            simp only [Units.coe_map, Units.val_mul, map_mul] at h1
            change Valued.v (New.locMap (algebraMap F (quadExtField F d)) rfl u₁.1) *
              Valued.v (New.locMap (algebraMap F (quadExtField F d)) rfl u₂.1) =
              Valued.v y.1 * Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ y.1) at h1
            rw [QBCI.v_locIncl_inert F hd h2 hσ hwσ hinert,
              QBCI.v_locIncl_inert F hd h2 hσ hwσ hinert, QBCI.v_locSigma F hwσ, ← map_mul] at h1
            rw [h1, ← hk]; change WithZero.exp k.toAdd * WithZero.exp k.toAdd = _
            rw [← WithZero.exp_add]; congr 1; ring
          obtain ⟨m, hm⟩ := hv_even
          dsimp only [localQuadChar]
          split_ifs with h2n
          · exfalso; obtain ⟨y₂, hy₂⟩ := h2n
            obtain ⟨k₂, hk₂⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr y₂.ne_zero)
            have h2v : Valued.v u₂.1 = WithZero.exp (2 * k₂.toAdd) := by
              have h1 := congrArg (fun x : (New.LocField w)ˣ ↦ Valued.v x.1) hy₂
              simp only [Units.coe_map, Units.val_mul, map_mul] at h1
              change Valued.v (New.locMap (algebraMap F (quadExtField F d)) rfl u₂.1) =
                Valued.v y₂.1 * Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ y₂.1) at h1
              rw [QBCI.v_locIncl_inert F hd h2 hσ hwσ hinert, QBCI.v_locSigma F hwσ] at h1
              rw [h1, ← hk₂]; change WithZero.exp k₂.toAdd * WithZero.exp k₂.toAdd = _
              rw [← WithZero.exp_add]; congr 1; ring
            rw [map_mul, ha, h2v, ← WithZero.exp_add] at hm
            have hlog := WithZero.exp_injective hm; omega
          · rfl
        rw [hshift_O]
        exact QBCNN.local_orbital_inert_split_nonNorm hd hd8 h2 hσ w hwσ hinert δ' P
          (c_v * u₁) (c_v * u₂) hne' hreg' (Units.ext hdiag')
          (by rw [hchar_mul_norm, hu1_m1]) (by rw [hchar_mul_norm, hu2_m1]) n
      · have hu2_m1 : localQuadChar F d w hwσ u₂ = -1 := by
          rw [hu12, QBCR.localQuadChar_mul hd.pos hd8 hσ w hwσ hram, hu1_m1] at hdet_1
          linear_combination -hdet_1
        simp_rw [hKAvg_shift]; rw [hshift_O]
        exact QBCNN.local_orbital_ramified_split_nonNorm hd hd8 hσ w hwσ hram δ' P hne' hdiag'
          (by simp only [localQuadCharVal, mul_ne_zero c_v.ne_zero hl1_ne, ↓reduceDIte]
              simpa [u₁] using (hchar_mul_norm u₁).trans hu1_m1)
          (by simp only [localQuadCharVal, mul_ne_zero c_v.ne_zero hl2_ne, ↓reduceDIte]
              simpa [u₂] using (hchar_mul_norm u₂).trans hu2_m1) n

end Lib.HilbertGalois
