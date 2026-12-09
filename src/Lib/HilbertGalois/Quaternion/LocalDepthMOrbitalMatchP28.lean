module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP24
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP27
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP07
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP18
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP25
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP26
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section OrbitalMatching

omit [IsTotallyReal F] in
lemma ell_companion_tree_supp (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)]
    (m : ℕ) (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (c₀ : New.ResField v₀)
    {t n : New.LocField v₀} (ht1 : Valued.v t ≤ 1) (hn1 : Valued.v n ≤ 1)
    {Γ : GL (Fin 2) (New.LocField v₀)}
    (hΓ_eq : Γ.1 = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) • !![0, -n; 1, t])
    (d : ℕ) (hmin : ∀ a : New.LocInt v₀,
      WithZero.exp (-(d : ℤ)) ≤ Valued.v ((a : New.LocField v₀) ^ 2 - t * (a : New.LocField v₀) + n))
    [∀ r : ℕ, Fintype (New.LocInt v₀ ⧸ locIntPowAdd v₀ r)] :
    localGL2TreeOrbitalFn v₀ (fGL2 v₀ m hm ω u hu c₀) Γ =
      ∑ r ∈ Finset.range (d + 1), ∑ x_bar : New.LocInt v₀ ⧸ locIntPowAdd v₀ r,
        fGL2 v₀ m hm ω u hu c₀
          ((treeVert v₀ (r : ℤ) ((Quotient.out x_bar : New.LocInt v₀) : New.LocField v₀))⁻¹ * Γ *
            treeVert v₀ (r : ℤ) ((Quotient.out x_bar : New.LocInt v₀) : New.LocField v₀)) ∧
    Summable fun q : GL (Fin 2) (New.LocField v₀) ⧸ K_tree v₀ ↦
      fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * Γ * q.out) := by
  let K := New.LocField v₀
  let R := New.LocInt v₀
  let ϖ : K := New.uniformizer v₀
  let C : Matrix (Fin 2) (Fin 2) K := !![0, -n; 1, t]
  let vert (p : Σ r : ℕ, R ⧸ locIntPowAdd v₀ r) : GL (Fin 2) K ⧸ K_tree v₀ :=
    QuotientGroup.mk (treeVert v₀ (p.1 : ℤ) ((Quotient.out p.2 : R) : K))
  let S_d : Finset (Σ r : ℕ, R ⧸ locIntPowAdd v₀ r) :=
    (Finset.range (d + 1)).sigma fun _ ↦ Finset.univ
  have hsupp : ∀ q : GL (Fin 2) K ⧸ K_tree v₀,
      q ∉ S_d.image vert → fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * Γ * q.out) = 0 := by
    intro q hq
    by_contra hnz
    have hmem : q.out⁻¹ * Γ * q.out ∈ H_GL2 v₀ m := by
      by_contra hnot
      exact hnz (by rw [fGL2, dite_eq_right hnot])
    obtain ⟨u_i, k_i, hu10, hk_i, hqk⟩ := iwasawa_GL2_upper v₀ q.out
    have hu_det_mul : u_i.1 0 0 * u_i.1 1 1 ≠ 0 := by
      simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hu10] using u_i.det.ne_zero
    have hu00 : u_i.1 0 0 ≠ 0 := left_ne_zero_of_mul hu_det_mul
    have hu11 : u_i.1 1 1 ≠ 0 := right_ne_zero_of_mul hu_det_mul
    obtain ⟨s, w, hsw⟩ := v_factor_varpi_unit v₀ (div_ne_zero hu00 hu11)
    let a : K := -(u_i.1 0 1 / u_i.1 1 1)
    let u₁₁_u : Kˣ := Units.mk0 (u_i.1 1 1) hu11
    let Ms : GL (Fin 2) K := treeVert v₀ s a
    let kw : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![(w.1 : K), 0; 0, 1]
      (by simp [Matrix.det_fin_two, w.ne_zero])
    have hkw : kw ∈ New.localIntGL (Fin 2) v₀ :=
      mem_localIntGL_of_entries v₀ (New.mem_LocInt.mp w.1.2) (by simp [kw]) (by simp [kw]) (by simp [kw])
        (by simp [kw, Matrix.det_fin_two, v_unit_eq_one v₀ w])
    have hq_decomp : q.out = Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u * Ms * (kw * k_i) := by
      have hu_eq : u_i = Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u * Ms * kw := by
        apply Units.ext; rw [Units.val_mul, show (Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u * Ms).1 = u₁₁_u.1 • Ms.1 from scalar_gl_mul_eq _ _]
        refine mat_fin2_ext ?_ ?_ ?_ ?_ <;>
          simp only [Matrix.smul_apply, smul_eq_mul, Ms, treeVert, kw, gl_mk''_val, u₁₁_u, Units.val_mk0, a,
            Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
            mul_one]
        · calc u_i.1 0 0 = u_i.1 1 1 * (u_i.1 0 0 / u_i.1 1 1) := (mul_div_cancel₀ _ hu11).symm
            _ = u_i.1 1 1 * (ϖ ^ s * (w.1 : K)) := by rw [hsw]
            _ = u_i.1 1 1 * ϖ ^ s * (w.1 : K) := (mul_assoc _ _ _).symm
        · field_simp [hu11]
        · exact hu10
      rw [hqk, hu_eq, mul_assoc]
    have hMs_mem : Ms⁻¹ * Γ * Ms ∈ H_GL2 v₀ m := by
      let k' := kw * k_i
      have hk' : k' ∈ New.localIntGL (Fin 2) v₀ := (New.localIntGL (Fin 2) v₀).mul_mem hkw hk_i
      have hcomm : Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u * Γ =
          Γ * Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u :=
        (Subgroup.mem_center_iff.mp ((gl2_center_iff _).mpr ⟨u₁₁_u, rfl⟩) Γ).symm
      have heq_conj : Ms⁻¹ * Γ * Ms = k' * (q.out⁻¹ * Γ * q.out) * k'⁻¹ := by
        rw [hq_decomp]
        calc Ms⁻¹ * Γ * Ms
            = k' * ((k'⁻¹ * Ms⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u)⁻¹) * Γ *
                (Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u * Ms * k')) * k'⁻¹ := by
                  have hc : (Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u)⁻¹ * Γ *
                      Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u = Γ := by
                    rw [mul_assoc, ← hcomm, ← mul_assoc, inv_mul_cancel, one_mul]
                  calc Ms⁻¹ * Γ * Ms
                      = Ms⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u)⁻¹ * Γ *
                          Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u) * Ms := by rw [hc]
                    _ = k' * ((k'⁻¹ * Ms⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u)⁻¹) * Γ *
                          (Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u * Ms * k')) * k'⁻¹ := by group
          _ = k' * ((Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u * Ms * k')⁻¹ * Γ *
                (Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u * Ms * k')) * k'⁻¹ := by
                  simp only [_root_.mul_inv_rev, mul_assoc]
      rw [heq_conj]
      simpa using H_GL2_conj_mem v₀ m ((New.localIntGL (Fin 2) v₀).inv_mem hk') hmem
    have hMs_ent := (ell_companion_H_iff v₀ m hm ht1 hn1 hΓ_eq Ms).mp hMs_mem
    have hC_eq := treeVert_conj_companion v₀ t n s a
    have h10_le : Valued.v (ϖ ^ s) ≤ 1 := by
      have h := hMs_ent 1 0
      change Valued.v ((Ms.inv * C * Ms.1) 1 0) ≤ 1 at h
      rw [hC_eq] at h; simpa using h
    have hs_nonneg : 0 ≤ s := by
      rw [v_varpi_zpow, ← WithZero.exp_zero, WithZero.exp_le_exp] at h10_le; omega
    let r := s.toNat
    have hrs : (r : ℤ) = s := Int.toNat_of_nonneg hs_nonneg
    have ha_le : Valued.v a ≤ 1 := by
      have h := hMs_ent 0 0
      change Valued.v ((Ms.inv * C * Ms.1) 0 0) ≤ 1 at h
      rw [hC_eq] at h; simpa using h
    let aR : R := ⟨a, New.mem_LocInt.mpr ha_le⟩
    have h01_le : Valued.v (a ^ 2 - t * a + n) ≤ WithZero.exp (-(r : ℤ)) := by
      have h := hMs_ent 0 1
      change Valued.v ((Ms.inv * C * Ms.1) 0 1) ≤ 1 at h
      rw [hC_eq] at h
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Valuation.map_neg, map_mul] at h
      rw [v_varpi_zpow, neg_neg] at h
      calc Valued.v (a ^ 2 - t * a + n)
          = WithZero.exp (-(r : ℤ)) * (WithZero.exp (r : ℤ) * Valued.v (a ^ 2 - t * a + n)) := by
              rw [← mul_assoc, ← WithZero.exp_add]; simp
        _ ≤ WithZero.exp (-(r : ℤ)) * 1 := by
              rw [← hrs] at h; exact mul_le_mul_of_nonneg_left h zero_le
        _ = WithZero.exp (-(r : ℤ)) := mul_one _
    have hr_le_d : r ≤ d := by
      have h2 := (hmin aR).trans h01_le
      rw [WithZero.exp_le_exp] at h2; omega
    let x_bar : R ⧸ locIntPowAdd v₀ r := QuotientAddGroup.mk aR
    apply hq
    refine Finset.mem_image.mpr ⟨⟨r, x_bar⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_univ _⟩, ?_⟩
    dsimp [vert]
    have hdiff_le : Valued.v (((Quotient.out x_bar : R) : K) - (aR : K)) ≤ WithZero.exp (-(r : ℤ)) := by
      have hsub : (Quotient.out x_bar : R) - aR ∈ locIntPowAdd v₀ r := by
        have h1 : -(Quotient.out x_bar : R) + aR ∈ locIntPowAdd v₀ r :=
          QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' x_bar)
        simpa [sub_eq_neg_add, add_comm] using (locIntPowAdd v₀ r).neg_mem h1
      exact hsub
    rw [treeVert_eq_mk v₀ hdiff_le, ← Quotient.out_eq' q, QuotientGroup.eq]
    have hMs_eq : Ms = treeVert v₀ (r : ℤ) (aR : K) := by dsimp [Ms]; rw [hrs]
    rw [← hMs_eq, hq_decomp]
    have hc_ms : Ms⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u =
        Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u * Ms⁻¹ :=
      Subgroup.mem_center_iff.mp ((gl2_center_iff _).mpr ⟨u₁₁_u, rfl⟩) Ms⁻¹
    have h1 : Ms⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u * Ms * (kw * k_i)) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u * (kw * k_i) := by
      calc Ms⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u * Ms * (kw * k_i))
          = (Ms⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u) * Ms * (kw * k_i) := by group
        _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u * Ms⁻¹) * Ms * (kw * k_i) := by rw [hc_ms]
        _ = Matrix.GeneralLinearGroup.scalar (Fin 2) u₁₁_u * (kw * k_i) := by group
    rw [h1]
    exact (K_tree v₀).mul_mem
      (Subgroup.mem_sup_left ((gl2_center_iff _).mpr ⟨u₁₁_u, rfl⟩))
      (Subgroup.mem_sup_right ((New.localIntGL (Fin 2) v₀).mul_mem hkw hk_i))
  refine ⟨?_, summable_of_ne_finset_zero hsupp⟩
  rw [localGL2TreeOrbitalFn, tsum_eq_sum hsupp, Finset.sum_image (fun a _ b _ h ↦ treeVert_inj v₀ h), Finset.sum_sigma]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x_bar _ ↦ ?_
  let mv := treeVert v₀ (r : ℤ) ((Quotient.out x_bar : R) : K)
  have hk_mem : mv⁻¹ * (vert ⟨r, x_bar⟩).out ∈ K_tree v₀ :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' (vert ⟨r, x_bar⟩)).symm
  let k := mv⁻¹ * (vert ⟨r, x_bar⟩).out
  have hq_eq : (vert ⟨r, x_bar⟩).out = mv * k := by dsimp [k]; group
  rw [hq_eq, show (mv * k)⁻¹ * Γ * (mv * k) = k⁻¹ * (mv⁻¹ * Γ * mv) * k by group]
  exact fGL2_conj_K_tree v₀ m hm ω u hu c₀ hk_mem _

omit [IsTotallyReal F] in
lemma ell_companion_d_pos_eval (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)]
    (m : ℕ) (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (hu_ne : ∃ a₀ : New.ResField v₀, u a₀ ≠ 0)
    (c₀ : New.ResField v₀) (hc₀ : ∀ x : New.ResField v₀, x ^ 2 - x + c₀ ≠ 0)
    {t n : New.LocField v₀} (ht1 : Valued.v t ≤ 1) (hn1 : Valued.v n ≤ 1)
    {Γ : GL (Fin 2) (New.LocField v₀)}
    (hΓ_eq : Γ.1 = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) • !![0, -n; 1, t])
    (d : ℕ) (hd_pos : 1 ≤ d)
    (hy_nrd : Valued.v n = WithZero.exp (-(d : ℤ)))
    (hy_trd : Valued.v t ^ 2 ≤ WithZero.exp (-(d : ℤ)))
    (hmin : ∀ a : New.LocInt v₀,
      WithZero.exp (-(d : ℤ)) ≤ Valued.v ((a : New.LocField v₀) ^ 2 - t * (a : New.LocField v₀) + n))
    [∀ r : ℕ, Fintype (New.LocInt v₀ ⧸ locIntPowAdd v₀ r)] :
    ∑ r ∈ Finset.range (d + 1), ∑ x_bar : New.LocInt v₀ ⧸ locIntPowAdd v₀ r,
      fGL2 v₀ m hm ω u hu c₀
        ((treeVert v₀ (r : ℤ) ((Quotient.out x_bar : New.LocInt v₀) : New.LocField v₀))⁻¹ * Γ *
          treeVert v₀ (r : ℤ) ((Quotient.out x_bar : New.LocInt v₀) : New.LocField v₀)) =
      -((2 : ℂ) / ((v₀.q : ℂ) - 1)) := by
  let K := New.LocField v₀
  let R := New.LocInt v₀
  let C : Matrix (Fin 2) (Fin 2) K := !![0, -n; 1, t]
  have hq0 : (v₀.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr v₀.q_ne_zero
  have hqm1 : (v₀.q : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast v₀.one_lt_q.ne')
  have ht_ord : Valued.v t ≤ WithZero.exp (-(((d + 1) / 2 : ℕ) : ℤ)) := by
    by_cases ht0 : Valued.v t = 0
    · simp [ht0]
    · obtain ⟨gt, hgt⟩ := WithZero.ne_zero_iff_exists.mp ht0
      rw [← hgt, ← WithZero.coe_pow, WithZero.exp, WithZero.coe_le_coe] at hy_trd
      have h2t : 2 * Multiplicative.toAdd gt ≤ -(d : ℤ) := by
        have := Multiplicative.toAdd_le.mpr hy_trd
        simpa [toAdd_pow, nsmul_eq_mul] using this
      rw [← hgt, WithZero.exp, WithZero.coe_le_coe]
      exact Multiplicative.toAdd_le.mp (by rw [toAdd_ofAdd]; omega)
  let S : ℕ → ℂ := fun r ↦ ∑ x_bar : R ⧸ locIntPowAdd v₀ r,
    fGL2 v₀ m hm ω u hu c₀
      ((treeVert v₀ (r : ℤ) ((Quotient.out x_bar : R) : K))⁻¹ * Γ *
        treeVert v₀ (r : ℤ) ((Quotient.out x_bar : R) : K))
  have hS0 : S 0 = -((v₀.q : ℂ) - 1)⁻¹ := by
    dsimp [S]
    have htop : locIntPowAdd v₀ 0 = ⊤ :=
      eq_top_iff.mpr fun r _ ↦ by simpa [locIntPowAdd] using New.mem_LocInt.mp r.property
    have : Subsingleton (R ⧸ locIntPowAdd v₀ 0) :=
      ⟨fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦ QuotientAddGroup.eq.mpr (htop ▸ trivial)⟩
    rw [Fintype.sum_eq_single (0 : R ⧸ locIntPowAdd v₀ 0) (fun q hq ↦ absurd (Subsingleton.elim q 0) hq)]
    have hx_int : treeVert v₀ (0 : ℤ) ((Quotient.out (0 : R ⧸ locIntPowAdd v₀ 0) : R) : K) ∈ New.localIntGL (Fin 2) v₀ :=
      mem_localIntGL_of_entries v₀ (by simp [treeVert])
        (by simpa [treeVert] using New.mem_LocInt.mp (Quotient.out (0 : R ⧸ locIntPowAdd v₀ 0) : R).property)
        (by simp [treeVert]) (by simp [treeVert]) (by simp [treeVert, Matrix.det_fin_two])
    rw [fGL2_conj v₀ m hm ω u hu c₀ hx_int Γ]
    have h1_inv : (1 : GL (Fin 2) K)⁻¹ * Γ * 1 = Γ := by group
    have hle1 : ∀ i j : Fin 2, Valued.v (((1 : GL (Fin 2) K).inv * C * (1 : GL (Fin 2) K).1) i j) ≤ 1 := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [C, ht1, hn1]
    rw [← h1_inv, ell_companion_conj_eval v₀ m hm ω u hu c₀ hc₀ ht1 hn1 hΓ_eq 1 hle1]
    have ht_lt : Valued.v t < 1 := ht_ord.trans_lt (WithZero.exp_lt_one_iff.mpr (by omega))
    have hn_lt : Valued.v n < 1 := hy_nrd.symm ▸ WithZero.exp_lt_one_iff.mpr (by omega)
    have hmat0 : (Matrix.of fun i j ↦ IsLocalRing.residue R ⟨((1 : GL (Fin 2) K).inv * C * (1 : GL (Fin 2) K).1) i j,
        New.mem_LocInt.mpr (hle1 i j)⟩) = !![0, 0; (1 : New.ResField v₀), 0] := by
      refine mat_fin2_ext ?_ ?_ ?_ ?_
      · rw [Matrix.of_apply, show (⟨((1 : GL (Fin 2) K).inv * C * (1 : GL (Fin 2) K).1) 0 0,
            New.mem_LocInt.mpr (hle1 0 0)⟩ : R) = 0 from Subtype.ext (by simp [C]), map_zero]; rfl
      · dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [residue_eq_zero_iff_v_lt_one]; simpa [C] using hn_lt
      · rw [Matrix.of_apply, show (⟨((1 : GL (Fin 2) K).inv * C * (1 : GL (Fin 2) K).1) 1 0,
            New.mem_LocInt.mpr (hle1 1 0)⟩ : R) = 1 from Subtype.ext (by simp [C]), map_one]; rfl
      · dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [residue_eq_zero_iff_v_lt_one]; simpa [C] using ht_lt
    let rot : GL (Fin 2) (New.ResField v₀) :=
      Matrix.GeneralLinearGroup.mk'' !![(0 : New.ResField v₀), 1; 1, 0] (by simp [Matrix.det_fin_two])
    have hrot_inv_gl : rot⁻¹ = rot := by
      refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
      rw [Units.val_mul]
      refine mat_fin2_ext ?_ ?_ ?_ ?_ <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_two]
    have hrot_inv : rot.inv = !![(0 : New.ResField v₀), 1; 1, 0] := by
      change (rot⁻¹ : GL (Fin 2) (New.ResField v₀)).1 = _; rw [hrot_inv_gl]; rfl
    have hrot_conj : rot.inv * !![0, 0; (1 : New.ResField v₀), 0] * rot.1 =
        (0 : New.ResField v₀) • (1 : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) + !![0, 1; 0, 0] := by
      rw [hrot_inv]
      refine mat_fin2_ext ?_ ?_ ?_ ?_ <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmat0, ← obSum_conj v₀ u c₀ rot !![0, 0; (1 : New.ResField v₀), 0], hrot_conj,
      obSum_nilp v₀ u hu_ne c₀ hc₀ 0 one_ne_zero, map_zero, toMul_zero, Units.val_one, inv_one, mul_one]
    field_simp [hq0, hqm1]
  have hS_pos {r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) :
      S r =
        if r = d then -((v₀.q : ℂ) ^ (d / 2)) / ((v₀.q : ℂ) - 1)
        else if r % 2 = 1 then (v₀.q : ℂ) ^ (r / 2)
        else 0 :=
    ell_companion_S_pos v₀ m hm ω u hu hu_ne c₀ hc₀ ht1 hn1 hΓ_eq d hd_pos hy_nrd ht_ord hmin hr1 hrd
  change ∑ r ∈ Finset.range (d + 1), S r = _
  rw [Finset.sum_range_succ]
  have hd_split : ∑ r ∈ Finset.range d, S r = S 0 + ∑ r ∈ Finset.Ico 1 d, S r := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hd_pos]
  have hIco_odd : ∑ r ∈ Finset.Ico 1 d, S r = ∑ j ∈ Finset.range (d / 2), (v₀.q : ℂ) ^ j := by
    have hpart : ∑ r ∈ Finset.Ico 1 d, S r =
        ∑ r ∈ (Finset.Ico 1 d).filter (fun r ↦ r % 2 = 1), S r +
          ∑ r ∈ (Finset.Ico 1 d).filter (fun r ↦ r % 2 ≠ 1), S r :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 d) (fun r ↦ r % 2 = 1) S).symm
    have heven0 : ∑ r ∈ (Finset.Ico 1 d).filter (fun r ↦ r % 2 ≠ 1), S r = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      obtain ⟨hr_ico, hnot_odd⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr1, hrd⟩ := Finset.mem_Ico.mp hr_ico
      rw [hS_pos hr1 hrd.le, ite_eq_right (fun h ↦ absurd h hrd.ne), ite_eq_right (fun h ↦ absurd h hnot_odd)]
    rw [hpart, heven0, add_zero]
    refine Finset.sum_bij'
      (fun r _ ↦ r / 2)
      (fun j _ ↦ 2 * j + 1)
      (fun r hr ↦ by
        obtain ⟨hr_ico, _⟩ := Finset.mem_filter.mp hr
        obtain ⟨_, hrd⟩ := Finset.mem_Ico.mp hr_ico
        exact Finset.mem_range.mpr (by omega))
      (fun j hj ↦ by
        have hj_lt := Finset.mem_range.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun r hr ↦ by have hodd := (Finset.mem_filter.mp hr).2; omega)
      (fun j _ ↦ by omega)
      (fun r hr ↦ by
        obtain ⟨hr_ico, hodd⟩ := Finset.mem_filter.mp hr
        obtain ⟨hr1, hrd⟩ := Finset.mem_Ico.mp hr_ico
        rw [hS_pos hr1 hrd.le, ite_eq_right (fun h ↦ absurd h hrd.ne), ite_eq_left hodd])
  have hgeom : (∑ j ∈ Finset.range (d / 2), (v₀.q : ℂ) ^ j) * ((v₀.q : ℂ) - 1) =
      (v₀.q : ℂ) ^ (d / 2) - 1 := by
    simpa using geom_sum_mul (v₀.q : ℂ) (d / 2)
  have hgeom_div : ∑ j ∈ Finset.range (d / 2), (v₀.q : ℂ) ^ j =
      ((v₀.q : ℂ) ^ (d / 2) - 1) / ((v₀.q : ℂ) - 1) :=
    eq_div_of_mul_eq hqm1 hgeom
  have hSd : S d = -((v₀.q : ℂ) ^ (d / 2)) / ((v₀.q : ℂ) - 1) := by
    rw [hS_pos hd_pos (le_refl d), ite_eq_left rfl]
  rw [hd_split, hIco_odd, hS0, hgeom_div, hSd]
  field_simp [hqm1]; ring

end OrbitalMatching

end Lib.HilbertGalois.LDM
