module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalUnramCohomology
import Lib.HilbertGalois.BaseChange.LocalUnramEllipticInertAux
import Lib.HilbertGalois.BaseChange.LocalUnramEllipticOrder
import Lib.HilbertGalois.BaseChange.LocalUnramEllipticSplitAux
import Lib.HilbertGalois.BaseChange.LocalUnramHelpers
import Lib.HilbertGalois.BaseChange.LocalUnramNorm
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Twisted-conjugation descent of elliptic norms into the conductor order

For regular elliptic `γ = a · 1 + π_u^d · M` (`v_u(det γ) = 1`) and `δ` with `N(δ) ∼ ι(γ)`,
`σ_loc`-conjugates `δ` to `δ₀` with `N(δ₀) = ι(γ)` and `δ₀ ∈ 𝓞_w · 1 + π_u^d 𝓞_w · ι(M)`:
* `elliptic_exists_twisted_conj_inert`: inert case (`γ` remains elliptic over `L_w`);
* `elliptic_exists_twisted_conj_split`: split case (`p = 2` and `γ` splits over `L_w`).
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section UnramEllipticDescent

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma locTwistedNorm_scalar_mul {w : New.FinPlace L}
    (τ : New.LocField w →+* New.LocField w) (n : ℕ) (z : (New.LocField w)ˣ)
    (g : GL (Fin 2) (New.LocField w)) :
    locTwistedNorm τ n (Matrix.GeneralLinearGroup.scalar (Fin 2) z * g) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (∏ i ∈ Finset.range n, Units.map (τ ^ i).toMonoidHom z) *
        locTwistedNorm τ n g := by
  induction n with
  | zero => simp [locTwistedNorm]
  | succ n ih =>
    have hcomm (c : (New.LocField w)ˣ) (m : GL (Fin 2) (New.LocField w)) :
        m * Matrix.GeneralLinearGroup.scalar (Fin 2) c =
          Matrix.GeneralLinearGroup.scalar (Fin 2) c * m :=
      Units.ext (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm])
    have hmap_sc (c : (New.LocField w)ˣ) :
        Matrix.GeneralLinearGroup.map τ (Matrix.GeneralLinearGroup.scalar (Fin 2) c) =
          Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map τ.toMonoidHom c) :=
      Units.ext (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    rw [locTwistedNorm, ih, map_mul, hmap_sc, map_prod]
    simp_rw [show ∀ i, Units.map τ.toMonoidHom (Units.map (τ ^ i).toMonoidHom z) =
      Units.map (τ ^ (i + 1)).toMonoidHom z from fun i ↦ Units.ext (by simp [pow_succ'])]
    rw [mul_assoc, ← mul_assoc g, hcomm _ g, mul_assoc, ← mul_assoc, ← map_mul]
    congr 2
    rw [mul_comm z]
    nth_rw 2 [← show Units.map (τ ^ 0).toMonoidHom z = z from Units.ext (by simp)]
    rw [← Finset.prod_range_succ' (fun i ↦ Units.map (τ ^ i).toMonoidHom z) n]

private lemma map_incl_val_eq {u : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = u)
    (γ : GL (Fin 2) (New.LocField u)) (M : Matrix (Fin 2) (Fin 2) (New.LocField u))
    (a : New.LocField u) (d : ℕ)
    (hγ_eq : γ.val = a • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) +
      ((New.uniformizer u).val ^ d) • M) :
    let ι := New.locMap (algebraMap F L) hw
    (Matrix.GeneralLinearGroup.map ι γ).val =
      ι a • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) +
        ι ((New.uniformizer u).val ^ d) • M.map ι := by
  intro ι
  refine Matrix.ext fun i j ↦ ?_
  have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) (New.LocField u) ↦ ι (X i j)) hγ_eq
  rw [Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply, h]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul,
    Matrix.one_apply, Matrix.map_apply]
  split_ifs <;> simp

private lemma exists_conj_norm_eq_and_span {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    (γ : GL (Fin 2) (New.LocField u)) (δ : GL (Fin 2) (New.LocField w))
    (hnorm : IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ γ)
    (hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det)
    (M : Matrix (Fin 2) (Fin 2) (New.LocField u)) (a : New.LocField u) (d : ℕ)
    (hγ_eq : γ.val = a • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) +
      ((New.uniformizer u).val ^ d) • M) :
    let σ_loc := New.locMap σ.toRingHom hw_fix
    let ι := New.locMap (algebraMap F L) hw
    ∃ (h : GL (Fin 2) (New.LocField w)) (c₁ r₁ : New.LocField w),
      locTwistedNorm σ_loc p (h⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc h) =
        Matrix.GeneralLinearGroup.map ι γ ∧
      (h⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc h).val =
        c₁ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + r₁ • M.map ι := by
  intro σ_loc ι
  obtain ⟨h, hh⟩ := hnorm
  set δ₁ := h⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc h
  have hσ_pow : σ_loc ^ p = 1 := unram_locMap_sigma_pow σ hσ_ord hw_fix
  have hN₁ : locTwistedNorm σ_loc p δ₁ = Matrix.GeneralLinearGroup.map ι γ := by
    rw [show δ₁ = h⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc h from rfl,
      unram_locTwistedNorm_conj, hσ_pow, RingHom.one_def, Matrix.GeneralLinearGroup.map_id,
      MonoidHom.id_apply, hh]
  have hσ_fix_γ : Matrix.GeneralLinearGroup.map σ_loc (Matrix.GeneralLinearGroup.map ι γ) =
      Matrix.GeneralLinearGroup.map ι γ := Units.ext <| Matrix.ext fun i j ↦ by
    dsimp only [σ_loc, ι]
    simpa using RingHom.congr_fun (unram_locMap_sigma_comp_incl hw σ hw_fix) (γ.val i j)
  have hcomm : δ₁.val * (Matrix.GeneralLinearGroup.map ι γ).val =
      (Matrix.GeneralLinearGroup.map ι γ).val * δ₁.val := by
    have hmul : δ₁ * Matrix.GeneralLinearGroup.map ι γ =
        Matrix.GeneralLinearGroup.map ι γ * δ₁ := by
      calc δ₁ * Matrix.GeneralLinearGroup.map ι γ
          = δ₁ * Matrix.GeneralLinearGroup.map σ_loc (locTwistedNorm σ_loc p δ₁) := by
            rw [hN₁, hσ_fix_γ]
        _ = locTwistedNorm σ_loc (p + 1) δ₁ := rfl
        _ = locTwistedNorm σ_loc p δ₁ * Matrix.GeneralLinearGroup.map (σ_loc ^ p) δ₁ :=
            unram_locTwistedNorm_succ_right σ_loc p δ₁
        _ = Matrix.GeneralLinearGroup.map ι γ * δ₁ := by
            rw [hN₁, hσ_pow, RingHom.one_def, Matrix.GeneralLinearGroup.map_id,
              MonoidHom.id_apply]
    simpa [Units.val_mul] using congrArg Units.val hmul
  have hreg_w : (Matrix.GeneralLinearGroup.map ι γ).val.trace ^ 2 ≠
      4 * (Matrix.GeneralLinearGroup.map ι γ).val.det := by
    have htr : (Matrix.GeneralLinearGroup.map ι γ).val.trace = ι γ.val.trace := by
      simp [Matrix.trace_fin_two]
    have hdet : (Matrix.GeneralLinearGroup.map ι γ).val.det = ι γ.val.det := by
      simp [Matrix.det_fin_two]
    rw [htr, hdet]
    intro heq
    apply hreg
    apply ι.injective
    simpa [map_pow, map_mul, map_ofNat] using heq
  obtain ⟨c₀, r₀, hδ₁_eq⟩ :=
    (regular_centralizer_eq_span (F := L) (Matrix.GeneralLinearGroup.map ι γ) hreg_w δ₁.val).mp hcomm
  refine ⟨h, c₀ + r₀ * ι a, r₀ * ι ((New.uniformizer u).val ^ d), hN₁, ?_⟩
  rw [hδ₁_eq, map_incl_val_eq hw γ M a d hγ_eq, smul_add, smul_smul, smul_smul,
    add_smul, ← add_assoc]

/-- **Subcase E1 (`γ` stays elliptic over `L_w`)**: `δ` is `σ_loc`-conjugate to `δ₀` with
`locTwistedNorm σ_loc p δ₀ = map ι γ` and `δ₀ = c · 1 + (ι(π_u^d) * r) · ι(M)` (`c, r ∈ 𝓞_w`). -/
theorem elliptic_exists_twisted_conj_inert {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    (γ : GL (Fin 2) (New.LocField u)) (δ : GL (Fin 2) (New.LocField w))
    (hnorm : IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ γ)
    (hdet : Valued.v γ.val.det = 1) (hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det)
    (hellip : ∀ μ : New.LocField u, μ ^ 2 - γ.val.trace * μ + γ.val.det ≠ 0)
    (hellip_w : ∀ μ : New.LocField w,
      μ ^ 2 - New.locMap (algebraMap F L) hw γ.val.trace * μ +
        New.locMap (algebraMap F L) hw γ.val.det ≠ 0)
    (M : Matrix (Fin 2) (Fin 2) (New.LocField u)) (a : New.LocField u) (d : ℕ)
    (hM_tr : Valued.v M.trace ≤ 1) (hM_det : Valued.v M.det ≤ 1) (ha : Valued.v a ≤ 1)
    (hγ_eq : γ.val = a • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) +
      ((New.uniformizer u).val ^ d) • M)
    (hmax : ∀ c r : New.LocField u,
      Valued.v (c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + r • M).trace ≤ 1 →
      Valued.v (c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + r • M).det ≤ 1 →
      Valued.v c ≤ 1 ∧ Valued.v r ≤ 1) :
    let σ_loc := New.locMap σ.toRingHom hw_fix
    let ι := New.locMap (algebraMap F L) hw
    ∃ (g : GL (Fin 2) (New.LocField w)) (c r : New.LocField w),
      Valued.v c ≤ 1 ∧ Valued.v r ≤ 1 ∧
      locTwistedNorm σ_loc p (g⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc g) =
        Matrix.GeneralLinearGroup.map ι γ ∧
      (g⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc g).val =
        c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) +
          (ι ((New.uniformizer u).val ^ d) * r) • M.map ι := by
  intro σ_loc ι
  obtain ⟨h, c₁, r₁, hN₁, hδ₁_eq⟩ :=
    exists_conj_norm_eq_and_span hw σ hσ_ord hw_fix γ δ hnorm hreg M a d hγ_eq
  set δ₁ := h⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc h
  by_cases hd0 : d = 0
  · subst hd0
    have hδ₁_det_v : Valued.v δ₁.val.det ≤ 1 := by
      have hdet_N := congrArg (fun m : GL (Fin 2) (New.LocField w) ↦ m.val.det) hN₁
      rw [← unram_locTwistedNorm_det hw hp hdeg σ hσ_ord hw_fix δ₁] at hdet_N
      have hι_det : (Matrix.GeneralLinearGroup.map ι γ).val.det = ι γ.val.det := by
        simp [Matrix.det_fin_two]
      have hnorm_det_v : Valued.v (localNormAt hw (Matrix.GeneralLinearGroup.det δ₁)).val = 1 := by
        rw [← unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix, hdet_N, hι_det,
          unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix]
        exact hdet
      rw [unram_v_localNormAt hw hw_inert] at hnorm_det_v
      exact le_of_not_gt fun hgt ↦ (one_lt_pow₀ hgt hp.ne_zero).ne' hnorm_det_v
    have ⟨hc₁, hr₁⟩ := elliptic_order_maximal_over_unram hw hp hdeg hw_inert σ hσ_ord hw_fix γ
      hdet hreg hellip hellip_w M a 0 hM_tr hM_det ha hγ_eq hmax c₁ r₁ (by rw [← hδ₁_eq]; exact hδ₁_det_v)
    refine ⟨h, c₁, r₁, hc₁, hr₁, hN₁, ?_⟩
    dsimp only [δ₁, σ_loc, ι] at hδ₁_eq ⊢
    simpa [pow_zero, map_one, one_mul] using hδ₁_eq
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    set π := (New.uniformizer u).val
    have hπ_ne : π ≠ 0 := (New.uniformizer u).ne_zero
    have hπd_lt : Valued.v (π ^ d) < 1 := by
      rw [map_pow, New.v_uniformizer, ← WithZero.exp_nsmul, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      simp; omega
    have htr_γ : γ.val.trace = 2 * a + π ^ d * M.trace := by
      rw [hγ_eq]; simp [Matrix.trace_fin_two]; ring
    have hdet_γ : γ.val.det = a ^ 2 + a * π ^ d * M.trace + (π ^ d) ^ 2 * M.det := by
      rw [hγ_eq]; simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
    have ha_v : Valued.v a = 1 := by
      refine ha.eq_or_lt.resolve_right fun ha_lt ↦ ?_
      have hv_det_lt : Valued.v γ.val.det < 1 := by
        rw [hdet_γ]
        refine (Valuation.map_add _ _ _).trans_lt (max_lt ((Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)) ?_)
        · rw [map_pow]; exact pow_lt_one₀ zero_le ha_lt two_ne_zero
        · rw [Valuation.map_mul, Valuation.map_mul]
          exact (mul_le_of_le_one_right' hM_tr).trans_lt ((mul_le_of_le_one_left' ha).trans_lt hπd_lt)
        · rw [Valuation.map_mul, map_pow]
          exact (mul_le_of_le_one_right' hM_det).trans_lt (pow_lt_one₀ zero_le hπd_lt two_ne_zero)
      exact hv_det_lt.ne hdet
    have ha_ne : a ≠ 0 := fun h0 ↦ by simp [h0] at ha_v
    set a_u : (New.LocField u)ˣ := Units.mk0 a ha_ne
    obtain ⟨y, hy_v, hy_norm⟩ := unram_localNormAt_surj_units hw hp hdeg hw_inert σ hσ_ord hw_fix (a := a_u) ha_v
    have hM_reg : M.trace ^ 2 ≠ 4 * M.det := fun hM_eq ↦ hreg <| by
      rw [htr_γ, hdet_γ]
      linear_combination (π ^ d) ^ 2 * hM_eq
    obtain ⟨β, cβ, rβ, hcβ, hrβ, hβ_eq, hβ_norm⟩ :=
      elliptic_inert_norm_lift_principal hw hp hdeg hw_inert σ hσ_ord hw_fix M hM_tr hM_det hM_reg
        hd_pos 0 a⁻¹ (by simp) (by rw [map_inv₀, ha_v, inv_one])
    set δ₀ := Matrix.GeneralLinearGroup.scalar (Fin 2) y * β
    have hN_sc : ∏ i ∈ Finset.range p, σ_loc^[i] y.val = ι a := by
      dsimp only [σ_loc, ι]
      simpa [RingHom.coe_pow, a_u] using (unram_localNormAt_eq_prod hw hp hdeg σ hσ_ord hw_fix y).symm.trans
        (congrArg (fun z : (New.LocField u)ˣ ↦ New.locMap (algebraMap F L) hw z.val) hy_norm)
    have hιa_ne : ι a ≠ 0 := fun h0 ↦ ha_ne (ι.injective (by simpa using h0))
    have hN₀ : locTwistedNorm σ_loc p δ₀ = Matrix.GeneralLinearGroup.map ι γ := by
      refine Units.ext <| Matrix.ext fun i j ↦ ?_
      have hsc_norm : locTwistedNorm σ_loc p δ₀ =
          Matrix.GeneralLinearGroup.scalar (Fin 2) (∏ i ∈ Finset.range p, Units.map (σ_loc ^ i).toMonoidHom y) *
            locTwistedNorm σ_loc p β := locTwistedNorm_scalar_mul σ_loc p y β
      rw [hsc_norm, Units.val_mul, hβ_norm, map_incl_val_eq hw γ M a d hγ_eq]
      dsimp only [ι] at hιa_ne
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hN_sc] <;>
        · dsimp only [ι]; field_simp [hιa_ne]
    have hMw_ellip : ∀ μ : New.LocField w,
        μ ^ 2 - (M.map ι).trace * μ + (M.map ι).det ≠ 0 := fun μ hμ ↦ by
      have hιπ_ne : ι (π ^ d) ≠ 0 := fun h0 ↦ pow_ne_zero d hπ_ne (ι.injective (by simpa using h0))
      apply hellip_w (ι a + ι (π ^ d) * μ)
      have htr_w : ι γ.val.trace = 2 * ι a + ι (π ^ d) * (M.map ι).trace := by
        rw [htr_γ]; simp [Matrix.trace_fin_two, map_ofNat]
      have hdet_w : ι γ.val.det = ι a ^ 2 + ι a * ι (π ^ d) * (M.map ι).trace +
          ι (π ^ d) ^ 2 * (M.map ι).det := by
        rw [hdet_γ]; simp [Matrix.trace_fin_two, Matrix.det_fin_two]
      rw [htr_w, hdet_w]
      linear_combination ι (π ^ d) ^ 2 * hμ
    have hδ₀_span : ∃ c₀ r₀ : New.LocField w,
        δ₀.val = c₀ • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + r₀ • M.map ι := by
      refine ⟨y.val * (1 + ι (π ^ d) * cβ), y.val * (ι (π ^ d) * rβ), Matrix.ext fun i j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;>
        simp [δ₀, hβ_eq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    obtain ⟨t, ht⟩ := elliptic_inert_hilbert90_span hw hp hdeg hw_inert σ hσ_ord hw_fix M hMw_ellip
      δ₁ δ₀ ⟨c₁, r₁, hδ₁_eq⟩ hδ₀_span (hN₁.trans hN₀.symm)
    have hconj_eq : (h * t)⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc (h * t) = δ₀ := by
      calc (h * t)⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc (h * t)
          = t⁻¹ * (h⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc h) *
              Matrix.GeneralLinearGroup.map σ_loc t := by
            rw [mul_inv_rev, map_mul]; group
        _ = δ₀ := ht
    have hπd_w : Valued.v (ι (π ^ d)) ≤ 1 := by
      rw [unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix]; exact hπd_lt.le
    refine ⟨h * t, y.val * (1 + ι (π ^ d) * cβ), y.val * rβ, ?_, ?_, hconj_eq.symm ▸ hN₀, ?_⟩
    · rw [Valuation.map_mul, hy_v, one_mul]
      exact (Valuation.map_add _ _ _).trans (max_le (by simp)
        (by rw [Valuation.map_mul]; exact mul_le_one' hπd_w hcβ))
    · rw [Valuation.map_mul, hy_v, one_mul]; exact hrβ
    · rw [hconj_eq]
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [δ₀, hβ_eq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **Subcase E2 (`γ` splits over `L_w`, forcing `p = 2`)**: `δ` is `σ_loc`-conjugate to `δ₀`
with `locTwistedNorm σ_loc p δ₀ = map ι γ` and `δ₀ = c · 1 + (ι(π_u^d) * r) · ι(M)`
(`c, r ∈ 𝓞_w`). -/
theorem elliptic_exists_twisted_conj_split {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    (γ : GL (Fin 2) (New.LocField u)) (δ : GL (Fin 2) (New.LocField w))
    (hnorm : IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ γ)
    (hdet : Valued.v γ.val.det = 1) (hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det)
    (hellip : ∀ μ : New.LocField u, μ ^ 2 - γ.val.trace * μ + γ.val.det ≠ 0)
    (hsplit_w : ∃ μ : New.LocField w,
      μ ^ 2 - New.locMap (algebraMap F L) hw γ.val.trace * μ +
        New.locMap (algebraMap F L) hw γ.val.det = 0)
    (M : Matrix (Fin 2) (Fin 2) (New.LocField u)) (a : New.LocField u) (d : ℕ)
    (hM_tr : Valued.v M.trace ≤ 1) (hM_det : Valued.v M.det ≤ 1) (ha : Valued.v a ≤ 1)
    (hγ_eq : γ.val = a • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) +
      ((New.uniformizer u).val ^ d) • M)
    (hmax : ∀ c r : New.LocField u,
      Valued.v (c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + r • M).trace ≤ 1 →
      Valued.v (c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + r • M).det ≤ 1 →
      Valued.v c ≤ 1 ∧ Valued.v r ≤ 1) :
    let σ_loc := New.locMap σ.toRingHom hw_fix
    let ι := New.locMap (algebraMap F L) hw
    ∃ (g : GL (Fin 2) (New.LocField w)) (c r : New.LocField w),
      Valued.v c ≤ 1 ∧ Valued.v r ≤ 1 ∧
      locTwistedNorm σ_loc p (g⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc g) =
        Matrix.GeneralLinearGroup.map ι γ ∧
      (g⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc g).val =
        c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) +
          (ι ((New.uniformizer u).val ^ d) * r) • M.map ι := by
  intro σ_loc ι
  obtain ⟨hp2, μ, hμ_tr, hμ_det, hμ_v, hμ_diff⟩ :=
    elliptic_split_forces_two_and_root hw hp hdeg hw_inert σ hσ_ord hw_fix γ hellip hsplit_w
      M a d hM_tr hM_det hγ_eq hmax
  subst hp2
  obtain ⟨h, c₁, r₁, hN₁, hδ₁_eq⟩ :=
    exists_conj_norm_eq_and_span hw σ hσ_ord hw_fix γ δ hnorm hreg M a d hγ_eq
  set δ₁ := h⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc h
  obtain ⟨δ₀, c, r, hc, hr, hN₀, hδ₀_eq⟩ :=
    elliptic_split_exists_norm_lift hw hdeg hw_inert σ hσ_ord hw_fix γ hdet M a d
      hM_tr hM_det ha hγ_eq μ hμ_tr hμ_det hμ_v hμ_diff
  have hμ_ne : μ ≠ σ_loc μ := fun heq ↦ by
    rw [← heq, sub_self, map_zero] at hμ_diff
    exact zero_ne_one hμ_diff
  obtain ⟨t, ht⟩ := elliptic_split_hilbert90_span hw σ hσ_ord hw_fix M μ hμ_tr hμ_det hμ_ne
    δ₁ δ₀ ⟨c₁, r₁, hδ₁_eq⟩ ⟨c, ι ((New.uniformizer u).val ^ d) * r, hδ₀_eq⟩
    (hN₁.trans hN₀.symm)
  have hconj_eq : (h * t)⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc (h * t) = δ₀ := by
    calc (h * t)⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc (h * t)
        = t⁻¹ * (h⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc h) *
            Matrix.GeneralLinearGroup.map σ_loc t := by
          rw [mul_inv_rev, map_mul]; group
      _ = δ₀ := ht
  refine ⟨h * t, c, r, hc, hr, hconj_eq.symm ▸ hN₀, hconj_eq.symm ▸ hδ₀_eq⟩

end UnramEllipticDescent

end Lib.HilbertGalois.BaseChange
