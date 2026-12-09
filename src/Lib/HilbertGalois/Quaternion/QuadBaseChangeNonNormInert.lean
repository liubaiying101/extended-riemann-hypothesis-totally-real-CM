module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeNonNormInertAux
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Inert non-norm vanishing for `localInertBaseFn` convolution powers

Proves `local_orbital_inert_eq_zero_of_nonNorm`: at an inert place `w` over `v` (`w.q = v.q ^ 2`,
`d % 8 = 1`), any `δ` with `localQuadChar F d w hwσ δ.det = -1` has vanishing inert orbital integral
`O (localConvPow v K_v (localInertBaseFn v) n) = 0`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma inert_unit_is_localNorm {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (u : (New.LocField (w.below F))ˣ) (hu : Valued.v (u : New.LocField (w.below F)) = 1) :
    localQuadChar F d w hwσ u = 1 := by
  let _ := QBCNN.isLocalHom_inertLocIntHom hd h2 hσ hwσ hinert
  let _ := QBCNN.isLocalHom_inertSigmaIntHom (F := F) hwσ
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w :=
    New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  have h2v : Valued.v (2 : New.LocField v) = 1 := QBCNN.v_two_eq_one_of_inert hd hd8 h2 hσ hwσ
  have hv_incl : ∀ x : New.LocField v, Valued.v (ι x) = Valued.v x :=
    QBCI.v_locIncl_inert F hd h2 hσ hwσ hinert
  have hv_sig : ∀ x : New.LocField w, Valued.v (σ x) = Valued.v x := QBCI.v_locSigma F hwσ
  let ι_res := IsLocalRing.ResidueField.map (QBCNN.inertLocIntHom hd h2 hσ hwσ hinert)
  let σ_res := IsLocalRing.ResidueField.map (QBCNN.inertSigmaIntHom (F := F) hwσ)
  obtain ⟨hfrob_eq_σ, hsurj⟩ := QBCNN.inert_res_norm_surj hd hd8 h2 hσ hwσ hinert
  let u_int : (New.LocInt v)ˣ :=
    ⟨⟨u.1, hu.le⟩, ⟨u⁻¹.1, by
      change Valued.v ((u⁻¹ : (New.LocField v)ˣ).1) ≤ 1
      rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]⟩,
      Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩
  let u_res : (New.ResField v)ˣ := Units.map (IsLocalRing.residue (New.LocInt v)).toMonoidHom u_int
  obtain ⟨y_res, hy_res⟩ := hsurj u_res
  obtain ⟨y₀_int, hy₀_int⟩ := IsLocalRing.residue_surjective (y_res : New.ResField w)
  have hy₀_v : Valued.v (y₀_int.1 : New.LocField w) = 1 := by
    refine le_antisymm y₀_int.2 (not_lt.mp fun hlt ↦ y_res.ne_zero ?_)
    rw [← hy₀_int, IsLocalRing.residue_eq_zero_iff]
    exact (Valued.v (R := New.LocField w)).mem_maximalIdeal_iff.mpr hlt
  have hy₀_ne : (y₀_int.1 : New.LocField w) ≠ 0 :=
    Valued.v.zero_iff.not.mp (by rw [hy₀_v]; exact one_ne_zero)
  let y₀ : (New.LocField w)ˣ := Units.mk0 y₀_int.1 hy₀_ne
  let n₀ : New.LocField w := y₀.1 * σ y₀.1
  have hn₀_fix : σ n₀ = n₀ := by
    dsimp only [n₀]
    rw [map_mul, QBCI.locSigma_involutive F hσ hwσ, mul_comm]
  obtain ⟨m₀, hm₀⟩ := (QBCI.fixedPoints_locSigma F hd h2 hσ hwσ n₀).mp hn₀_fix
  have hm₀_v : Valued.v m₀ = 1 := by
    rw [← hv_incl, hm₀]
    change Valued.v (y₀.1 * σ y₀.1) = 1
    rw [map_mul, hv_sig]
    change Valued.v y₀_int.1 * Valued.v y₀_int.1 = 1
    rw [hy₀_v, mul_one]
  have hm₀_ne : m₀ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [hm₀_v]; exact one_ne_zero)
  let m₀_u : (New.LocField v)ˣ := Units.mk0 m₀ hm₀_ne
  have hm₀_res : IsLocalRing.residue (New.LocInt v) ⟨m₀, hm₀_v.le⟩ = u_res.1 := by
    apply ι_res.injective
    have hn₀_le : Valued.v (y₀.1 * σ y₀.1) ≤ 1 := by
      change Valued.v n₀ ≤ 1; rw [← hm₀, hv_incl]; exact hm₀_v.le
    have hl : ι_res (IsLocalRing.residue (New.LocInt v) ⟨m₀, hm₀_v.le⟩) =
        IsLocalRing.residue (New.LocInt w) ⟨y₀.1 * σ y₀.1, hn₀_le⟩ := by
      change IsLocalRing.residue _ (QBCNN.inertLocIntHom hd h2 hσ hwσ hinert ⟨m₀, hm₀_v.le⟩) = _
      congr 1; exact Subtype.ext hm₀
    have hr : IsLocalRing.residue (New.LocInt w) ⟨y₀.1 * σ y₀.1, hn₀_le⟩ =
        (y_res : New.ResField w) ^ (v.q + 1) := by
      have hmul_int : (⟨y₀.1 * σ y₀.1, hn₀_le⟩ : New.LocInt w) =
          y₀_int * QBCNN.inertSigmaIntHom (F := F) hwσ y₀_int := Subtype.ext rfl
      rw [hmul_int, map_mul]
      change IsLocalRing.residue _ y₀_int * σ_res (IsLocalRing.residue _ y₀_int) = _
      rw [hy₀_int, hfrob_eq_σ, pow_succ, mul_comm]
    have hu_res_eq : ι_res u_res.1 = (y_res : New.ResField w) ^ (v.q + 1) := by
      have := congrArg Units.val hy_res
      simpa using this.symm
    exact hl.trans (hr.trans hu_res_eq.symm)
  let c : (New.LocField v)ˣ := u * m₀_u⁻¹
  have hc_v : Valued.v (c : New.LocField v) = 1 := by
    change Valued.v (u.1 * (m₀_u⁻¹).1) = 1
    rw [Units.val_inv_eq_inv_val, map_mul, map_inv₀, hu]
    change 1 * (Valued.v m₀)⁻¹ = 1
    rw [hm₀_v, inv_one, mul_one]
  have hc_lt : Valued.v ((1 : New.LocField v) ^ 2 - (c : New.LocField v)) < Valued.v (4 : New.LocField v) := by
    have h4v : Valued.v (4 : New.LocField v) = 1 := by
      rw [show (4 : New.LocField v) = 2 ^ 2 by norm_num, map_pow, h2v, one_pow]
    rw [one_pow, h4v, Valuation.map_sub_swap]
    have hm_inv_int : Valued.v m₀⁻¹ ≤ 1 := by rw [map_inv₀, hm₀_v, inv_one]
    have hres_sub : IsLocalRing.residue (New.LocInt v) ⟨c.1 - 1, Valued.v.map_sub_le hc_v.le (by simp)⟩ = 0 := by
      have hc1_eq : (⟨c.1 - 1, Valued.v.map_sub_le hc_v.le (by simp)⟩ : New.LocInt v) =
          u_int.1 * ⟨m₀⁻¹, hm_inv_int⟩ - 1 := Subtype.ext rfl
      rw [hc1_eq, map_sub, map_one, sub_eq_zero, map_mul]
      have hm_inv : IsLocalRing.residue (New.LocInt v) ⟨m₀⁻¹, hm_inv_int⟩ * u_res.1 = 1 := by
        rw [← hm₀_res, ← map_mul]
        exact (congrArg (IsLocalRing.residue (New.LocInt v))
          (Subtype.ext (inv_mul_cancel₀ hm₀_ne) :
            (⟨m₀⁻¹, hm_inv_int⟩ * ⟨m₀, hm₀_v.le⟩ : New.LocInt v) = 1)).trans (map_one _)
      calc IsLocalRing.residue _ u_int.1 * IsLocalRing.residue _ ⟨m₀⁻¹, hm_inv_int⟩
          = u_res.1 * IsLocalRing.residue _ ⟨m₀⁻¹, hm_inv_int⟩ := rfl
        _ = 1 := by rw [mul_comm]; exact hm_inv
    rw [IsLocalRing.residue_eq_zero_iff] at hres_sub
    exact (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp hres_sub
  obtain ⟨x, hx_sq, _⟩ := QBCR.hensel_sq_locField v (by simp) hc_lt
  have hx_ne : x ≠ 0 := fun h0 ↦ c.ne_zero (by rw [← hx_sq, h0, zero_pow two_ne_zero])
  let xu := Units.mk0 x hx_ne
  simp only [localQuadChar]
  refine ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨y₀ * Units.map ι.toMonoidHom xu, Units.ext ?_⟩ hnot
  change ι u.1 = (y₀.1 * ι x) * σ (y₀.1 * ι x)
  have hu_eq : u.1 = m₀ * x ^ 2 := by
    calc u.1 = m₀ * (u.1 * m₀⁻¹) := by field_simp [hm₀_ne]
      _ = m₀ * c.1 := rfl
      _ = m₀ * x ^ 2 := by rw [hx_sq]
  rw [hu_eq, map_mul, map_pow, hm₀, sq, map_mul, QBCI.locSigma_comp_locIncl]
  dsimp only [n₀]; ring

lemma inert_even_v_is_localNorm {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (x : (New.LocField (w.below F))ˣ) (m : ℤ)
    (hx : Valued.v (x : New.LocField (w.below F)) = WithZero.exp (2 * m)) :
    localQuadChar F d w hwσ x = 1 := by
  let v := w.below F
  let ϖ : (New.LocField v)ˣ := New.uniformizer v
  let u : (New.LocField v)ˣ := x * ϖ ^ (2 * m)
  have hu_v : Valued.v (u : New.LocField v) = 1 := by
    dsimp only [u]
    have hexp : (WithZero.exp (-1 : ℤ)) ^ (2 * m) = WithZero.exp (-(2 * m)) := by
      rw [← WithZero.exp_zsmul]; simp
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, hx, map_zpow₀, New.v_uniformizer,
      hexp, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  have hunit := inert_unit_is_localNorm hd hd8 h2 hσ hwσ hinert u hu_v
  simp only [localQuadChar] at hunit ⊢
  split_ifs at hunit with hu_ex
  · obtain ⟨yu, hyu⟩ := hu_ex
    let ι := New.locMap (w := w) (algebraMap F (quadExtField F d)) rfl
    let σ := New.locMap (w := w) (quadExtGalAut F d).toRingHom hwσ
    refine ite_eq_left_iff.mpr fun hnot ↦
      absurd ⟨yu * Units.map ι.toMonoidHom (ϖ ^ (-m)), Units.ext ?_⟩ hnot
    have hx_eq : x.1 = u.1 * (ϖ.1 ^ (-m)) ^ 2 := by
      dsimp only [u]
      rw [Units.val_mul, Units.val_zpow_eq_zpow_val, ← zpow_natCast (ϖ.1 ^ (-m)) 2,
        ← zpow_mul, mul_assoc, ← zpow_add₀ ϖ.ne_zero,
        show 2 * m + -m * (2 : ℕ) = 0 by ring, zpow_zero, mul_one]
    have hyu' : ι u.1 = yu.1 * σ yu.1 := Units.ext_iff.mp hyu
    change ι x.1 = (yu.1 * ι (ϖ ^ (-m) : (New.LocField v)ˣ).1) *
      σ (yu.1 * ι (ϖ ^ (-m) : (New.LocField v)ˣ).1)
    rw [hx_eq, map_mul, map_pow, hyu', Units.val_zpow_eq_zpow_val, map_mul,
      QBCI.locSigma_comp_locIncl, sq]
    ring
  · exact absurd hunit (by norm_num)

lemma v_det_localConvPow_inert {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) :
    ∀ (n : ℕ) (g : GL (Fin 2) (New.LocField v)),
      localConvPow v (New.localIntGL (Fin 2) v) (localInertBaseFn v) n g ≠ 0 →
      Valued.v (g.det : New.LocField v) = WithZero.exp (-((2 * n : ℕ) : ℤ)) := by
  let K_v := New.localIntGL (Fin 2) v
  have hv_K : ∀ k ∈ K_v, Valued.v (k.det : New.LocField v) = 1 := fun k hk ↦
    ((QBCI.mem_intGL_iff_det_fin2 v k).mp hk).2
  have hv_T : ∀ g, localSphericalHeckeT v g ≠ 0 →
      Valued.v (g.det : New.LocField v) = WithZero.exp (-1) := fun g hg ↦ by
    dsimp only [localSphericalHeckeT] at hg
    let d_v : GL (Fin 2) (New.LocField v) :=
      Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1])
        (by simp [Matrix.det_diagonal])
    have hmem : g ∈ DoubleCoset.doubleCoset d_v K_v K_v :=
      (ite_ne_right_iff.mp hg).1
    rcases DoubleCoset.mem_doubleCoset.mp hmem with ⟨a, ha, b, hb, rfl⟩
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, map_mul, map_mul, hv_K a ha, hv_K b hb,
      one_mul, mul_one]
    change Valued.v ((Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1]).det) = _
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp [New.v_uniformizer]
  have hv_base : ∀ g, localInertBaseFn v g ≠ 0 →
      Valued.v (g.det : New.LocField v) = WithZero.exp (-2) := fun g hg ↦ by
    dsimp only [localInertBaseFn] at hg
    by_cases h1 : localConv v K_v (localSphericalHeckeT v) (localSphericalHeckeT v) g ≠ 0
    · obtain ⟨r, hr⟩ : ∃ r : GL (Fin 2) (New.LocField v) ⧸ K_v,
          localSphericalHeckeT v r.out * localSphericalHeckeT v (r.out⁻¹ * g) ≠ 0 := by
        by_contra! h0; exact h1 (by simp [localConv, h0])
      have hv1 := hv_T r.out (left_ne_zero_of_mul hr)
      have hv2 := hv_T (r.out⁻¹ * g) (right_ne_zero_of_mul hr)
      have hdet : g.det = r.out.det * (r.out⁻¹ * g).det := by rw [← map_mul, mul_inv_cancel_left]
      rw [hdet, Units.val_mul, map_mul, hv1, hv2, ← WithZero.exp_add]; rfl
    · push Not at h1
      rw [h1, zero_sub, neg_ne_zero, mul_ne_zero_iff] at hg
      let s_v : GL (Fin 2) (New.LocField v) :=
        Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)
      have hmem : g ∈ DoubleCoset.doubleCoset s_v K_v K_v := (ite_ne_right_iff.mp hg.2).1
      rcases DoubleCoset.mem_doubleCoset.mp hmem with ⟨a, ha, b, hb, rfl⟩
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul, map_mul, map_mul, hv_K a ha, hv_K b hb,
        one_mul, mul_one]
      change Valued.v ((Matrix.scalar (Fin 2) (New.uniformizer v : New.LocField v)).det) = _
      simp [Matrix.scalar, Matrix.det_diagonal, New.v_uniformizer]
  intro n
  induction n with
  | zero =>
    intro g hg
    have hmem : g ∈ K_v := (ite_ne_right_iff.mp hg).1
    simpa using hv_K g hmem
  | succ n ih =>
    intro g hg
    obtain ⟨r, hr⟩ : ∃ r : GL (Fin 2) (New.LocField v) ⧸ K_v,
        localInertBaseFn v r.out *
          localConvPow v K_v (localInertBaseFn v) n (r.out⁻¹ * g) ≠ 0 := by
      by_contra! h0; exact hg (by simp [localConvPow, localConv, K_v, h0])
    have hv1 := hv_base r.out (left_ne_zero_of_mul hr)
    have hv2 := ih (r.out⁻¹ * g) (right_ne_zero_of_mul hr)
    have hdet : g.det = r.out.det * (r.out⁻¹ * g).det := by rw [← map_mul, mul_inv_cancel_left]
    rw [hdet, Units.val_mul, map_mul, hv1, hv2, ← WithZero.exp_add]
    congr 1; push_cast; ring

theorem local_orbital_inert_eq_zero_of_nonNorm {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hchar : localQuadChar F d w hwσ δ.det = -1) (n : ℕ) :
    let K_v := New.localIntGL (Fin 2) (w.below F)
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField (w.below F))) := Subgroup.centralizer {δ}
    (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      localConvPow (w.below F) K_v (localInertBaseFn (w.below F)) n (q.out⁻¹ * δ * q.out)) = 0 := by
  intro K_v Z_δ
  have hzero : ∀ q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      localConvPow (w.below F) K_v (localInertBaseFn (w.below F)) n (q.out⁻¹ * δ * q.out) = 0 := fun q ↦ by
    by_contra hq
    have hne := right_ne_zero_of_mul hq
    have hv := v_det_localConvPow_inert (w.below F) n (q.out⁻¹ * δ * q.out) hne
    have h1 := inert_even_v_is_localNorm hd hd8 h2 hσ hwσ hinert (q.out⁻¹ * δ * q.out).det (-(n : ℤ))
      (by rw [hv]; congr 1; push_cast; ring)
    have hdet_conj : (q.out⁻¹ * δ * q.out).det = δ.det := by
      rw [map_mul, map_mul, map_inv, mul_comm q.out.det⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    rw [hdet_conj, hchar] at h1
    norm_num at h1
  simp_rw [hzero, tsum_zero]

end Lib.HilbertGalois
