module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP06
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP13
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP11
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP14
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

namespace Lib.HilbertGalois.QBCR

section IwahoriAlgebra
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma localConv_iwahoriU1 {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (φ : GL (Fin 2) (New.LocField (w.below F)) → ℂ)
    (hφ_left : ∀ u ∈ localIwahori (w.below F), ∀ g,
      φ (u * g) = localQuadCharVal F d w hwσ (u.1 0 0) * φ g)
    (g : GL (Fin 2) (New.LocField (w.below F))) :
    let v := w.below F
    let _ : Fintype (New.ResField v) := Fintype.ofFinite (New.ResField v)
    localConv v (localIwahori v) (localIwahoriU1 F d w hwσ) φ g =
      ∑ c : New.ResField v, localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v) *
        φ ((iwahoriR1 v c)⁻¹ * g) := by
  intro v _
  let I_v := localIwahori v
  let d₁ : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1])
      (by simp [Matrix.det_diagonal])
  have hbi := localIwahoriU_biEquiv hd hd8 hσ w hwσ hram
  have hcover (r : GL (Fin 2) (New.LocField v) ⧸ I_v)
      (hr : localIwahoriU1 F d w hwσ r.out * φ (r.out⁻¹ * g) ≠ 0) :
      ∃ c : New.ResField v, QuotientGroup.mk (iwahoriR1 v c) = r := by
    have hU1 : localIwahoriU1 F d w hwσ r.out ≠ 0 := left_ne_zero_of_mul hr
    have hdc : r.out ∈ DoubleCoset.doubleCoset d₁ I_v I_v := by
      dsimp only [localIwahoriU1] at hU1
      split_ifs at hU1 with h; exact h; exact absurd rfl hU1
    obtain ⟨hint, hdet, h10, h11⟩ := (mem_dc_d1_iff v r.out).mp hdc
    have hdiv_le : Valued.v (r.out.1 0 1 / r.out.1 1 1) ≤ 1 := by
      rw [map_div₀, h11, div_one]; exact hint 0 1
    let c := IsLocalRing.residue (New.LocInt v) ⟨r.out.1 0 1 / r.out.1 1 1, hdiv_le⟩
    refine ⟨c, ?_⟩
    have hmul_I : (iwahoriR1 v c)⁻¹ * r.out ∈ I_v := by
      obtain ⟨hr00, hr01, hr10, hr11⟩ := iwahoriR1_inv_entries v c
      have hm00 : ((iwahoriR1 v c)⁻¹ * r.out).1 0 0 = (New.uniformizer v : New.LocField v)⁻¹ *
          (r.out.1 0 0 - (repRes v c : New.LocInt v) * r.out.1 1 0) := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr00, hr01]; ring
      have hm01 : ((iwahoriR1 v c)⁻¹ * r.out).1 0 1 = (New.uniformizer v : New.LocField v)⁻¹ *
          (r.out.1 0 1 - (repRes v c : New.LocInt v) * r.out.1 1 1) := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr00, hr01]; ring
      have hm10 : ((iwahoriR1 v c)⁻¹ * r.out).1 1 0 = r.out.1 1 0 := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr10, hr11]; ring
      have hm11 : ((iwahoriR1 v c)⁻¹ * r.out).1 1 1 = r.out.1 1 1 := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr10, hr11]; ring
      have h01_lt : Valued.v (r.out.1 0 1 - (repRes v c : New.LocInt v) * r.out.1 1 1) < 1 := by
        have h11ne : r.out.1 1 1 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [h11]; exact one_ne_zero)
        rw [show r.out.1 0 1 - (repRes v c : New.LocInt v) * r.out.1 1 1 =
            (r.out.1 0 1 / r.out.1 1 1 - (repRes v c : New.LocInt v)) * r.out.1 1 1 by
            field_simp [h11ne], map_mul, h11, mul_one]
        change Valued.v (((⟨r.out.1 0 1 / r.out.1 1 1, hdiv_le⟩ : New.LocInt v) : New.LocField v) -
          (repRes v c : New.LocInt v)) < 1
        rw [v_sub_lt_one_iff_residue_eq, residue_repRes]
      have h01_le := val_le_exp_neg_one_of_lt_one v h01_lt
      have hm01_le : Valued.v (((iwahoriR1 v c)⁻¹ * r.out).1 0 1) ≤ 1 := by
        rw [hm01, map_mul, map_inv₀, New.v_uniformizer v]
        calc (WithZero.exp (-1))⁻¹ * Valued.v _ ≤ (WithZero.exp (-1))⁻¹ * WithZero.exp (-1) :=
              mul_le_mul_of_nonneg_left h01_le zero_le
          _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
      have h00_val : Valued.v (r.out.1 0 0 - (repRes v c : New.LocInt v) * r.out.1 1 0) =
          WithZero.exp (-1) := by
        have hrel : r.out.1 1 1 * (r.out.1 0 0 - (repRes v c : New.LocInt v) * r.out.1 1 0) =
            (r.out.det : New.LocField v) +
            (r.out.1 0 1 - (repRes v c : New.LocInt v) * r.out.1 1 1) * r.out.1 1 0 := by
          rw [show (r.out.det : New.LocField v) = r.out.1 0 0 * r.out.1 1 1 - r.out.1 0 1 * r.out.1 1 0 from
            Matrix.det_fin_two r.out.1]; ring
        have ht2_lt : Valued.v ((r.out.1 0 1 - (repRes v c : New.LocInt v) * r.out.1 1 1) * r.out.1 1 0) <
            WithZero.exp (-1) := by
          rw [map_mul]
          calc Valued.v _ * Valued.v (r.out.1 1 0) ≤ WithZero.exp (-1) * WithZero.exp (-1) :=
                mul_le_mul' h01_le (val_le_exp_neg_one_of_lt_one v h10)
            _ < WithZero.exp (-1) := by rw [← WithZero.exp_add]; exact WithZero.exp_lt_exp.mpr (by omega)
        have hprod := congrArg Valued.v hrel
        rw [map_mul, h11, one_mul, Valued.v.map_add_of_distinct_val (by rw [hdet]; exact ht2_lt.ne'),
          hdet, max_eq_left ht2_lt.le] at hprod
        exact hprod
      have hm00_le : Valued.v (((iwahoriR1 v c)⁻¹ * r.out).1 0 0) ≤ 1 := by
        rw [hm00, map_mul, map_inv₀, New.v_uniformizer v, h00_val, inv_mul_cancel₀ WithZero.exp_ne_zero]
      have hmdet : Valued.v (((iwahoriR1 v c)⁻¹ * r.out).det : New.LocField v) = 1 := by
        rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
          iwahoriR1_det, New.v_uniformizer v, hdet, inv_mul_cancel₀ WithZero.exp_ne_zero]
      rw [mem_localIwahori_iff, mem_localIntGL_iff_det]
      refine ⟨⟨fun i j ↦ ?_, hmdet⟩, by rw [hm10]; exact h10⟩
      match i, j with
      | 0, 0 => exact hm00_le
      | 0, 1 => exact hm01_le
      | 1, 0 => rw [hm10]; exact h10.le
      | 1, 1 => rw [hm11, h11]
    exact (QuotientGroup.eq.mpr hmul_I).trans (Quotient.out_eq' r)
  rw [localConv, tsum_eq_sum (s := Finset.univ.image fun c : New.ResField v ↦
      (QuotientGroup.mk (iwahoriR1 v c) : GL (Fin 2) (New.LocField v) ⧸ I_v)) fun r hr ↦ by
    by_contra h0
    obtain ⟨c, rfl⟩ := hcover r h0
    exact hr (Finset.mem_image_of_mem _ (Finset.mem_univ c))]
  rw [Finset.sum_image fun c₁ _ c₂ _ h ↦ iwahoriR1_coset_inj v h]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  let r₀ := iwahoriR1 v c
  let u := r₀⁻¹ * (QuotientGroup.mk r₀ : GL (Fin 2) (New.LocField v) ⧸ I_v).out
  have hu : u ∈ I_v := QuotientGroup.eq.mp (Quotient.out_eq' (QuotientGroup.mk r₀)).symm
  have hrout : (QuotientGroup.mk r₀ : GL (Fin 2) (New.LocField v) ⧸ I_v).out = r₀ * u := by
    dsimp only [u]; group
  rw [hrout, (hbi u r₀ hu).2.1, show (r₀ * u)⁻¹ * g = u⁻¹ * (r₀⁻¹ * g) by group,
    hφ_left u⁻¹ (I_v.inv_mem hu)]
  have hu_inv : localQuadCharVal F d w hwσ ((u⁻¹).1 0 0) =
      localQuadCharVal F d w hwσ (u.1 0 0) := by
    have hsq : localQuadCharVal F d w hwσ ((u⁻¹).1 0 0) * localQuadCharVal F d w hwσ (u.1 0 0) = 1 := by
      rw [← localQuadCharVal_iwahori_mul hd hd8 hσ w hwσ hram (I_v.inv_mem hu) hu, inv_mul_cancel]
      simp only [Units.val_one, Matrix.one_apply_eq, localQuadCharVal, one_ne_zero, ↓reduceDIte,
        localQuadChar]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨1, by simp⟩ h
    have hne : u.1 0 0 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [(localIwahori_diag_v_eq_one hu).1]; exact one_ne_zero)
    rcases localQuadChar_sq w hwσ (Units.mk0 (u.1 0 0) hne) with h | h
    · have hu1 : localQuadCharVal F d w hwσ (u.1 0 0) = 1 := by simp [localQuadCharVal, hne, h]
      rw [hu1, mul_one] at hsq; rw [hsq, hu1]
    · have hu1 : localQuadCharVal F d w hwσ (u.1 0 0) = -1 := by simp [localQuadCharVal, hne, h]
      rw [hu1] at hsq
      have hu2 : localQuadCharVal F d w hwσ ((u⁻¹).1 0 0) = -1 := by linear_combination -hsq
      rw [hu2, hu1]
  have hu_sq : localQuadCharVal F d w hwσ (u.1 0 0) ^ 2 = 1 := by
    have hne : u.1 0 0 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [(localIwahori_diag_v_eq_one hu).1]; exact one_ne_zero)
    simp only [localQuadCharVal, hne, ↓reduceDIte]
    rcases localQuadChar_sq w hwσ (Units.mk0 (u.1 0 0) hne) with h | h <;> simp [h]
  have hU1_r0 : localIwahoriU1 F d w hwσ r₀ =
      localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v) := by
    simp only [localIwahoriU1]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (iwahoriR1_dc v c) h, iwahoriR1_det,
      show r₀.1 1 1 = 1 from rfl, div_one]
  rw [hU1_r0, hu_inv]
  calc localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v) *
          localQuadCharVal F d w hwσ (u.1 0 0) * (localQuadCharVal F d w hwσ (u.1 0 0) * φ (r₀⁻¹ * g))
      = localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v) *
          (localQuadCharVal F d w hwσ (u.1 0 0) ^ 2) * φ (r₀⁻¹ * g) := by ring
    _ = localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v) * φ (r₀⁻¹ * g) := by
          rw [hu_sq, mul_one]

lemma localQuadCharVal_one {d : ℕ}
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    localQuadCharVal F d w hwσ (1 : New.LocField (w.below F)) = 1 := by
  simp only [localQuadCharVal, one_ne_zero, ↓reduceDIte, localQuadChar]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨1, by simp⟩ h

lemma localQuadCharVal_sq {d : ℕ}
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    {x : New.LocField (w.below F)} (hx : x ≠ 0) :
    localQuadCharVal F d w hwσ x ^ 2 = 1 := by
  simp only [localQuadCharVal, hx, ↓reduceDIte]
  rcases localQuadChar_sq w hwσ (Units.mk0 x hx) with h | h <;> simp [h]

lemma localQuadCharVal_inv {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (x : New.LocField (w.below F)) :
    localQuadCharVal F d w hwσ x⁻¹ = localQuadCharVal F d w hwσ x := by
  by_cases hx : x = 0
  · subst hx; simp [localQuadCharVal]
  · have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
    simp only [localQuadCharVal, hx, hxi, ↓reduceDIte]
    rw [show Units.mk0 x⁻¹ hxi = (Units.mk0 x hx)⁻¹ from Units.ext rfl]
    exact localQuadChar_inv hd hd8 hσ w hwσ hram _

lemma localQuadCharVal_iwahori_inv {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {u : GL (Fin 2) (New.LocField (w.below F))} (hu : u ∈ localIwahori (w.below F)) :
    localQuadCharVal F d w hwσ ((u⁻¹).1 0 0) = localQuadCharVal F d w hwσ (u.1 0 0) := by
  let I_v := localIwahori (w.below F)
  have hsq : localQuadCharVal F d w hwσ ((u⁻¹).1 0 0) * localQuadCharVal F d w hwσ (u.1 0 0) = 1 := by
    rw [← localQuadCharVal_iwahori_mul hd hd8 hσ w hwσ hram (I_v.inv_mem hu) hu, inv_mul_cancel,
      Units.val_one, Matrix.one_apply_eq, localQuadCharVal_one w hwσ]
  have hne : u.1 0 0 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [(localIwahori_diag_v_eq_one hu).1]; exact one_ne_zero)
  rcases localQuadChar_sq w hwσ (Units.mk0 (u.1 0 0) hne) with h | h
  · have hu1 : localQuadCharVal F d w hwσ (u.1 0 0) = 1 := by simp [localQuadCharVal, hne, h]
    rw [hu1, mul_one] at hsq; rw [hsq, hu1]
  · have hu1 : localQuadCharVal F d w hwσ (u.1 0 0) = -1 := by simp [localQuadCharVal, hne, h]
    rw [hu1] at hsq
    have hu2 : localQuadCharVal F d w hwσ ((u⁻¹).1 0 0) = -1 := by linear_combination -hsq
    rw [hu2, hu1]

lemma scalar_inv_entries {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (x : (New.LocField v)ˣ) :
    let s := Matrix.GeneralLinearGroup.scalar (Fin 2) x
    (s⁻¹).1 0 0 = (x : New.LocField v)⁻¹ ∧ (s⁻¹).1 0 1 = 0 ∧
    (s⁻¹).1 1 0 = 0 ∧ (s⁻¹).1 1 1 = (x : New.LocField v)⁻¹ := by
  intro s
  have hdet : (s.det : New.LocField v) = (x : New.LocField v) * (x : New.LocField v) := by
    rw [show (s.det : New.LocField v) = s.1.det from rfl, Matrix.det_fin_two]
    have h00 : s.1 0 0 = (x : New.LocField v) := rfl
    have h01 : s.1 0 1 = 0 := rfl
    have h10 : s.1 1 0 = 0 := rfl
    have h11 : s.1 1 1 = (x : New.LocField v) := rfl
    rw [h00, h01, h10, h11]; ring
  rw [gl_fin_two_inv_entries]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (s.1 1 1) / (s.det : New.LocField v) = _
    rw [show s.1 1 1 = (x : New.LocField v) from rfl, hdet, div_mul_cancel_left₀ x.ne_zero]
  · change -(s.1 0 1) / (s.det : New.LocField v) = 0
    rw [show s.1 0 1 = 0 from rfl]; simp
  · change -(s.1 1 0) / (s.det : New.LocField v) = 0
    rw [show s.1 1 0 = 0 from rfl]; simp
  · change (s.1 0 0) / (s.det : New.LocField v) = _
    rw [show s.1 0 0 = (x : New.LocField v) from rfl, hdet, div_mul_cancel_left₀ x.ne_zero]

lemma val_mul_lt_one_of_lt_of_le {R : Type*} [Ring R] (v : Valuation R (WithZero (Multiplicative ℤ)))
    {a b : R} (ha : v a < 1) (hb : v b ≤ 1) : v (a * b) < 1 := by
  rw [map_mul]
  calc v a * v b ≤ v a * 1 := mul_le_mul_of_nonneg_left hb zero_le
    _ = v a := mul_one _
    _ < 1 := ha

lemma val_mul_lt_one_of_le_of_lt {R : Type*} [Ring R] (v : Valuation R (WithZero (Multiplicative ℤ)))
    {a b : R} (ha : v a ≤ 1) (hb : v b < 1) : v (a * b) < 1 := by
  rw [map_mul]
  calc v a * v b ≤ 1 * v b := mul_le_mul_of_nonneg_right ha zero_le
    _ = v b := one_mul _
    _ < 1 := hb

lemma localConv_iwahoriU2 {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (φ : GL (Fin 2) (New.LocField (w.below F)) → ℂ)
    (hφ_left : ∀ u ∈ localIwahori (w.below F), ∀ g,
      φ (u * g) = localQuadCharVal F d w hwσ (u.1 0 0) * φ g)
    (g : GL (Fin 2) (New.LocField (w.below F))) :
    let v := w.below F
    let _ : Fintype (New.ResField v) := Fintype.ofFinite (New.ResField v)
    localConv v (localIwahori v) (localIwahoriU2 F d w hwσ) φ g =
      ∑ c : New.ResField v, φ ((iwahoriR2 v c)⁻¹ * g) := by
  intro v _
  let I_v := localIwahori v
  let d₂ : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)])
      (by simp [Matrix.det_diagonal])
  let ϖ : (New.LocField v)ˣ := New.uniformizer v
  have hbi := localIwahoriU_biEquiv hd hd8 hσ w hwσ hram
  have hcover (r : GL (Fin 2) (New.LocField v) ⧸ I_v)
      (hr : localIwahoriU2 F d w hwσ r.out * φ (r.out⁻¹ * g) ≠ 0) :
      ∃ c : New.ResField v, QuotientGroup.mk (iwahoriR2 v c) = r := by
    have hU2 : localIwahoriU2 F d w hwσ r.out ≠ 0 := left_ne_zero_of_mul hr
    have hdc : r.out ∈ DoubleCoset.doubleCoset d₂ I_v I_v := by
      dsimp only [localIwahoriU2] at hU2
      split_ifs at hU2 with h; exact h; exact absurd rfl hU2
    obtain ⟨hint, hdet, h10, h00⟩ := (mem_dc_d2_iff v r.out).mp hdc
    have h10_le := val_le_exp_neg_one_of_lt_one v h10
    have hdiv_le : Valued.v ((ϖ : New.LocField v)⁻¹ * r.out.1 1 0 / r.out.1 0 0) ≤ 1 := by
      rw [map_div₀, h00, div_one, map_mul, map_inv₀, New.v_uniformizer v]
      calc (WithZero.exp (-1))⁻¹ * Valued.v (r.out.1 1 0)
          ≤ (WithZero.exp (-1))⁻¹ * WithZero.exp (-1) := mul_le_mul_of_nonneg_left h10_le zero_le
        _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
    let c := IsLocalRing.residue (New.LocInt v) ⟨(ϖ : New.LocField v)⁻¹ * r.out.1 1 0 / r.out.1 0 0, hdiv_le⟩
    refine ⟨c, ?_⟩
    have hmul_I : (iwahoriR2 v c)⁻¹ * r.out ∈ I_v := by
      obtain ⟨hr00, hr01, hr10, hr11⟩ := iwahoriR2_inv_entries v c
      have hm00 : ((iwahoriR2 v c)⁻¹ * r.out).1 0 0 = r.out.1 0 0 := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr00, hr01]; ring
      have hm01 : ((iwahoriR2 v c)⁻¹ * r.out).1 0 1 = r.out.1 0 1 := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr00, hr01]; ring
      have hm10 : ((iwahoriR2 v c)⁻¹ * r.out).1 1 0 =
          (ϖ : New.LocField v)⁻¹ * r.out.1 1 0 - (repRes v c : New.LocInt v) * r.out.1 0 0 := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr10, hr11]; ring
      have hm11 : ((iwahoriR2 v c)⁻¹ * r.out).1 1 1 =
          (ϖ : New.LocField v)⁻¹ * r.out.1 1 1 - (repRes v c : New.LocInt v) * r.out.1 0 1 := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr10, hr11]; ring
      have hm10_lt : Valued.v (((iwahoriR2 v c)⁻¹ * r.out).1 1 0) < 1 := by
        have h00ne : r.out.1 0 0 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [h00]; exact one_ne_zero)
        have hsub : Valued.v ((ϖ : New.LocField v)⁻¹ * r.out.1 1 0 / r.out.1 0 0 -
            (repRes v c : New.LocInt v)) < 1 := by
          change Valued.v (((⟨(ϖ : New.LocField v)⁻¹ * r.out.1 1 0 / r.out.1 0 0, hdiv_le⟩ : New.LocInt v) :
            New.LocField v) - (repRes v c : New.LocInt v)) < 1
          rw [v_sub_lt_one_iff_residue_eq, residue_repRes]
        rw [hm10, show (ϖ : New.LocField v)⁻¹ * r.out.1 1 0 - (repRes v c : New.LocInt v) * r.out.1 0 0 =
            ((ϖ : New.LocField v)⁻¹ * r.out.1 1 0 / r.out.1 0 0 - (repRes v c : New.LocInt v)) * r.out.1 0 0 by
            field_simp [h00ne], map_mul, h00, mul_one]
        exact hsub
      have hm11_val : Valued.v (((iwahoriR2 v c)⁻¹ * r.out).1 1 1) = 1 := by
        have hrel : r.out.1 0 0 * ((iwahoriR2 v c)⁻¹ * r.out).1 1 1 =
            (ϖ : New.LocField v)⁻¹ * (r.out.det : New.LocField v) +
              r.out.1 0 1 * ((iwahoriR2 v c)⁻¹ * r.out).1 1 0 := by
          rw [hm10, hm11, show (r.out.det : New.LocField v) = r.out.1 0 0 * r.out.1 1 1 - r.out.1 0 1 * r.out.1 1 0 from
            Matrix.det_fin_two r.out.1]; ring
        have ht1_v : Valued.v ((ϖ : New.LocField v)⁻¹ * (r.out.det : New.LocField v)) = 1 := by
          rw [map_mul, map_inv₀, New.v_uniformizer v, hdet, inv_mul_cancel₀ WithZero.exp_ne_zero]
        have ht2_lt : Valued.v (r.out.1 0 1 * ((iwahoriR2 v c)⁻¹ * r.out).1 1 0) < 1 :=
          val_mul_lt_one_of_le_of_lt Valued.v (hint 0 1) hm10_lt
        have hprod := congrArg Valued.v hrel
        rw [map_mul, h00, one_mul, Valued.v.map_add_of_distinct_val (by rw [ht1_v]; exact ht2_lt.ne'),
          ht1_v, max_eq_left ht2_lt.le] at hprod
        exact hprod
      have hmdet : Valued.v (((iwahoriR2 v c)⁻¹ * r.out).det : New.LocField v) = 1 := by
        rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
          iwahoriR2_det, New.v_uniformizer v, hdet, inv_mul_cancel₀ WithZero.exp_ne_zero]
      rw [mem_localIwahori_iff, mem_localIntGL_iff_det]
      refine ⟨⟨fun i j ↦ ?_, hmdet⟩, hm10_lt⟩
      match i, j with
      | 0, 0 => rw [hm00, h00]
      | 0, 1 => rw [hm01]; exact hint 0 1
      | 1, 0 => exact hm10_lt.le
      | 1, 1 => rw [hm11_val]
    exact (QuotientGroup.eq.mpr hmul_I).trans (Quotient.out_eq' r)
  rw [localConv, tsum_eq_sum (s := Finset.univ.image fun c : New.ResField v ↦
      (QuotientGroup.mk (iwahoriR2 v c) : GL (Fin 2) (New.LocField v) ⧸ I_v)) fun r hr ↦ by
    by_contra h0
    obtain ⟨c, rfl⟩ := hcover r h0
    exact hr (Finset.mem_image_of_mem _ (Finset.mem_univ c))]
  rw [Finset.sum_image fun c₁ _ c₂ _ h ↦ iwahoriR2_coset_inj v h]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  let r₀ := iwahoriR2 v c
  let u := r₀⁻¹ * (QuotientGroup.mk r₀ : GL (Fin 2) (New.LocField v) ⧸ I_v).out
  have hu : u ∈ I_v := QuotientGroup.eq.mp (Quotient.out_eq' (QuotientGroup.mk r₀)).symm
  have hrout : (QuotientGroup.mk r₀ : GL (Fin 2) (New.LocField v) ⧸ I_v).out = r₀ * u := by
    dsimp only [u]; group
  rw [hrout, (hbi u r₀ hu).2.2.2, show (r₀ * u)⁻¹ * g = u⁻¹ * (r₀⁻¹ * g) by group,
    hφ_left u⁻¹ (I_v.inv_mem hu)]
  have hu_inv : localQuadCharVal F d w hwσ ((u⁻¹).1 0 0) = localQuadCharVal F d w hwσ (u.1 0 0) :=
    localQuadCharVal_iwahori_inv hd hd8 hσ w hwσ hram hu
  have hu_sq : localQuadCharVal F d w hwσ (u.1 0 0) ^ 2 = 1 :=
    localQuadCharVal_sq w hwσ (Valued.v.zero_iff.not.mp (by rw [(localIwahori_diag_v_eq_one hu).1]; exact one_ne_zero))
  have hU2_r0 : localIwahoriU2 F d w hwσ r₀ = 1 := by
    simp only [localIwahoriU2]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (iwahoriR2_dc v c) h, show r₀.1 0 0 = 1 from rfl,
      localQuadCharVal_one w hwσ]
  rw [hU2_r0, hu_inv]
  calc 1 * localQuadCharVal F d w hwσ (u.1 0 0) * (localQuadCharVal F d w hwσ (u.1 0 0) * φ (r₀⁻¹ * g))
      = (localQuadCharVal F d w hwσ (u.1 0 0) ^ 2) * φ (r₀⁻¹ * g) := by ring
    _ = φ (r₀⁻¹ * g) := by rw [hu_sq, one_mul]

end IwahoriAlgebra

end Lib.HilbertGalois.QBCR
