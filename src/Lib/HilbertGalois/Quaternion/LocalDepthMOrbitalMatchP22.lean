module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP22Aux1
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP22Aux2
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP07
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP18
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
lemma split_vanish_diag (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)] (m : ℕ)
    (hm : 1 ≤ m) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (hu_ne : ∃ a₀ : New.ResField v₀, u a₀ ≠ 0)
    (c₀ : New.ResField v₀) (hc₀ : ∀ x : New.ResField v₀, x ^ 2 - x + c₀ ≠ 0)
    {r₁ r₂ : New.LocField v₀} (hne : r₁ ≠ r₂) (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0)
    (_hdet1 : Valued.v (r₁ * r₂) = 1) :
    let γ₁ : GL (Fin 2) (New.LocField v₀) := Matrix.GeneralLinearGroup.mk'' !![r₁, 0; 0, r₂]
      (by simp [Matrix.det_fin_two, hr₁0, hr₂0])
    localGL2SplitOrbitalFn v₀ (fGL2 v₀ m hm ω u hu c₀) γ₁ = 0 ∧
    Summable fun q : DoubleCoset.Quotient (Subgroup.centralizer {γ₁} : Set _) (K_tree v₀ : Set _) ↦
      ((Nat.card (((Subgroup.centralizer {γ₁} ⊓ K_tree v₀ : Subgroup _) ⧸
          ((Subgroup.centralizer {γ₁} ⊓ K_tree v₀) ⊓
            (Subgroup.centralizer {γ₁} ⊓
              (K_tree v₀).map (MulAut.conj q.out).toMonoidHom)).subgroupOf
            (Subgroup.centralizer {γ₁} ⊓ K_tree v₀))) : ℂ) /
        (Nat.card (((Subgroup.centralizer {γ₁} ⊓
            (K_tree v₀).map (MulAut.conj q.out).toMonoidHom : Subgroup _) ⧸
          ((Subgroup.centralizer {γ₁} ⊓ K_tree v₀) ⊓
            (Subgroup.centralizer {γ₁} ⊓
              (K_tree v₀).map (MulAut.conj q.out).toMonoidHom)).subgroupOf
            (Subgroup.centralizer {γ₁} ⊓
              (K_tree v₀).map (MulAut.conj q.out).toMonoidHom))) : ℂ)) *
        fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * γ₁ * q.out) := by
  intro γ₁
  let K := New.LocField v₀
  let R := New.LocInt v₀
  let ϖ : K := New.uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  let term (q : DoubleCoset.Quotient (diagZ v₀ hr₁0 hr₂0 : Set (GL (Fin 2) K))
      (K_tree v₀ : Set (GL (Fin 2) K))) : ℂ :=
    ((Nat.card (diagH0 v₀ hr₁0 hr₂0 ⧸
        (diagH0 v₀ hr₁0 hr₂0 ⊓ diagHConj v₀ hr₁0 hr₂0 q.out).subgroupOf (diagH0 v₀ hr₁0 hr₂0)) : ℂ) /
      (Nat.card (diagHConj v₀ hr₁0 hr₂0 q.out ⧸
        (diagH0 v₀ hr₁0 hr₂0 ⊓ diagHConj v₀ hr₁0 hr₂0 q.out).subgroupOf (diagHConj v₀ hr₁0 hr₂0 q.out)) : ℂ)) *
      fGL2 v₀ m hm ω u hu c₀ (q.out⁻¹ * diagγ₁ v₀ hr₁0 hr₂0 * q.out)
  have hterm_nat (r : ℕ) : term (diagENat v₀ hne hr₁0 hr₂0 r) =
      (if r = 0 then 1 else ((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ (r - 1)) *
        fGL2 v₀ m hm ω u hu c₀ ((diagUr v₀ r)⁻¹ * diagγ₁ v₀ hr₁0 hr₂0 * diagUr v₀ r) := by
    dsimp [term]
    obtain ⟨hH, hf⟩ := diagH_dc v₀ m hm ω u hu c₀ hne hr₁0 hr₂0 (diagENat v₀ hne hr₁0 hr₂0 r) r rfl
    rw [hH, hf, diag_weight v₀ hne hr₁0 hr₂0 r]
  by_cases hcond : Valued.v r₁ = 1 ∧ Valued.v r₂ = 1 ∧ Valued.v (r₁ - r₂) ≤ WithZero.exp (-(m : ℤ))
  · obtain ⟨hv1, hv2, hsub_m⟩ := hcond
    have hne_diff : Valued.v (r₁ - r₂) ≠ 0 := Valued.v.zero_iff.not.mpr (sub_ne_zero.mpr hne)
    obtain ⟨gd, hgd⟩ := WithZero.ne_zero_iff_exists.mp hne_diff
    have hgd_le : Multiplicative.toAdd gd ≤ -(m : ℤ) := by
      rw [← hgd, WithZero.exp, WithZero.coe_le_coe] at hsub_m
      exact Multiplicative.toAdd_le.mpr hsub_m
    let k : ℕ := (-(Multiplicative.toAdd gd) - (m : ℤ)).toNat
    have hvk : Valued.v (r₁ - r₂) = WithZero.exp (-((m + k : ℕ) : ℤ)) := by
      rw [← hgd]; congr 1
      have : -((m + k : ℕ) : ℤ) = Multiplicative.toAdd gd := by dsimp [k]; omega
      exact this.symm ▸ rfl
    have hvanish_gt : ∀ r : ℕ, k < r → term (diagENat v₀ hne hr₁0 hr₂0 r) = 0 := by
      intro r hr
      rw [hterm_nat r]
      have hnotin : (diagUr v₀ r)⁻¹ * diagγ₁ v₀ hr₁0 hr₂0 * diagUr v₀ r ∉ H_GL2 v₀ m := fun hmem ↦ by
        have hle := ((diag_H_GL2_iff v₀ m hm hr₁0 hr₂0 r).mp hmem).2.2
        rw [hvk, WithZero.exp_le_exp] at hle; omega
      rw [show fGL2 v₀ m hm ω u hu c₀ ((diagUr v₀ r)⁻¹ * diagγ₁ v₀ hr₁0 hr₂0 * diagUr v₀ r) = 0 from by
          rw [fGL2, dite_eq_right hnotin],
        mul_zero]
    have hsum_eq : localGL2SplitOrbitalFn v₀ (fGL2 v₀ m hm ω u hu c₀) γ₁ =
        ∑ r ∈ Finset.range (k + 1), term (diagENat v₀ hne hr₁0 hr₂0 r) := by
      rw [localGL2SplitOrbitalFn]
      change ∑' q, term q = _
      rw [← Equiv.tsum_eq (diagENat v₀ hne hr₁0 hr₂0) term]
      exact tsum_eq_sum fun r hr ↦ hvanish_gt r (by by_contra! hle; exact hr (Finset.mem_range.mpr (by omega)))
    have hsum_term : Summable term :=
      summable_of_ne_finset_zero (s := (Finset.range (k + 1)).image (diagENat v₀ hne hr₁0 hr₂0)) fun q hq ↦ by
        have hgt : k < (diagENat v₀ hne hr₁0 hr₂0).symm q := by
          by_contra! hle
          exact hq (Finset.mem_image.mpr ⟨(diagENat v₀ hne hr₁0 hr₂0).symm q, Finset.mem_range.mpr (by omega),
            (diagENat v₀ hne hr₁0 hr₂0).apply_symm_apply q⟩)
        simpa only [Equiv.apply_symm_apply] using hvanish_gt ((diagENat v₀ hne hr₁0 hr₂0).symm q) hgt
    refine ⟨?_, hsum_term⟩
    rw [hsum_eq]
    let r₂u : Rˣ :=
      ⟨⟨r₂, New.mem_LocInt.mpr hv2.le⟩, ⟨r₂⁻¹, New.mem_LocInt.mpr (by rw [map_inv₀, hv2, inv_one])⟩,
       Subtype.ext (mul_inv_cancel₀ hr₂0), Subtype.ext (inv_mul_cancel₀ hr₂0)⟩
    have hqm1 : (v₀.q : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast v₀.one_lt_q.ne')
    have hf_eval (r : ℕ) (hr : r ≤ k) :
        fGL2 v₀ m hm ω u hu c₀ ((diagUr v₀ r)⁻¹ * diagγ₁ v₀ hr₁0 hr₂0 * diagUr v₀ r) =
          if k = 0 then 0 else
          if r < k then ((ω r₂u)⁻¹ : ℂ)
          else -((v₀.q : ℂ) - 1)⁻¹ * ((ω r₂u)⁻¹ : ℂ) := by
      let km_mat : GL (Fin 2) K :=
        Matrix.GeneralLinearGroup.mk'' !![r₁ / r₂, (r₁ - r₂) * ϖ ^ (-(r : ℤ)) / r₂; 0, 1]
          (by simp [Matrix.det_fin_two, hr₁0, hr₂0])
      have h00_v : Valued.v ((r₁ / r₂ - 1) / ϖ ^ (m : ℤ)) = WithZero.exp (-(k : ℤ)) := by
        rw [show (r₁ / r₂ - 1) / ϖ ^ (m : ℤ) = (r₁ - r₂) / (r₂ * ϖ ^ (m : ℤ)) by field_simp [hr₂0, hϖ_ne]]
        rw [map_div₀, map_mul, hv2, one_mul, v_varpi_zpow, hvk, ← WithZero.exp_sub]
        congr 1; omega
      have h01_v : Valued.v (((r₁ - r₂) * ϖ ^ (-(r : ℤ)) / r₂) / ϖ ^ (m : ℤ)) =
          WithZero.exp (-((k - r : ℕ) : ℤ)) := by
        rw [map_div₀, map_div₀, map_mul, hvk, hv2, div_one, v_varpi_zpow, v_varpi_zpow,
          ← WithZero.exp_add, ← WithZero.exp_sub]
        congr 1; omega
      have h00_le1 : Valued.v ((r₁ / r₂ - 1) / ϖ ^ (m : ℤ)) ≤ 1 := by
        rw [h00_v, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
      have h01_le1 : Valued.v (((r₁ - r₂) * ϖ ^ (-(r : ℤ)) / r₂) / ϖ ^ (m : ℤ)) ≤ 1 := by
        rw [h01_v, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
      have hkm_mem : km_mat ∈ New.localCongruence (Fin 2) v₀ (m - 1) := by
        have hkm00_v : Valued.v (km_mat.1 0 0 - 1) ≤ WithZero.exp (-(m : ℤ)) := by
          have h1 := mul_le_of_le_one_right (zero_le : 0 ≤ WithZero.exp (-(m : ℤ))) h00_le1
          calc Valued.v (km_mat.1 0 0 - 1)
              = Valued.v (ϖ ^ (m : ℤ) * ((r₁ / r₂ - 1) / ϖ ^ (m : ℤ))) := by
                  congr 1; exact (mul_div_cancel₀ _ (zpow_ne_zero _ hϖ_ne)).symm
            _ = WithZero.exp (-(m : ℤ)) * Valued.v ((r₁ / r₂ - 1) / ϖ ^ (m : ℤ)) := by
                  rw [map_mul, v_varpi_zpow]
            _ ≤ WithZero.exp (-(m : ℤ)) := h1
        have hkm01_v : Valued.v (km_mat.1 0 1) ≤ WithZero.exp (-(m : ℤ)) := by
          have h1 := mul_le_of_le_one_right (zero_le : 0 ≤ WithZero.exp (-(m : ℤ))) h01_le1
          calc Valued.v (km_mat.1 0 1)
              = Valued.v (ϖ ^ (m : ℤ) * (((r₁ - r₂) * ϖ ^ (-(r : ℤ)) / r₂) / ϖ ^ (m : ℤ))) := by
                  congr 1; exact (mul_div_cancel₀ _ (zpow_ne_zero _ hϖ_ne)).symm
            _ = WithZero.exp (-(m : ℤ)) * Valued.v (((r₁ - r₂) * ϖ ^ (-(r : ℤ)) / r₂) / ϖ ^ (m : ℤ)) := by
                  rw [map_mul, v_varpi_zpow]
            _ ≤ WithZero.exp (-(m : ℤ)) := h1
        refine ⟨mem_localIntGL_of_entries v₀
          (by simp [km_mat, map_div₀, hv1, hv2])
          (hkm01_v.trans (WithZero.exp_le_exp.mpr (by omega)))
          (by simp [km_mat]) (by simp [km_mat])
          (by simp [km_mat, Matrix.det_fin_two, map_div₀, hv1, hv2]),
          fun i j ↦ ?_⟩
        change Valued.v ((km_mat.1 - 1) i j) ≤ WithZero.exp (-((m - 1).succ : ℤ))
        rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
        fin_cases i <;> fin_cases j
        · exact hkm00_v
        · simpa [Matrix.sub_apply, Matrix.one_apply] using hkm01_v
        · simp [km_mat]
        · simp [km_mat]
      have heq_ur : (diagUr v₀ r)⁻¹ * diagγ₁ v₀ hr₁0 hr₂0 * diagUr v₀ r = scalarIntGL v₀ r₂u * km_mat := by
        apply Units.ext
        rw [diag_conj_val v₀ hr₁0 hr₂0 r,
          show (New.uniformizer v₀ : K) = ϖ from rfl,
          show (scalarIntGL v₀ r₂u * km_mat).1 = (r₂u.1 : K) • km_mat.1 from scalar_gl_mul_eq _ _]
        refine mat_fin2_ext ?_ ?_ ?_ ?_ <;>
          simp only [km_mat, gl_mk''_val, Matrix.smul_apply, smul_eq_mul, r₂u,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, mul_zero, mul_one, mul_div_cancel₀ _ hr₂0]
      rw [heq_ur, fGL2_eq_obSum v₀ m hm ω u hu c₀ r₂u ⟨km_mat, hkm_mem⟩]
      let a₀₀ := IsLocalRing.residue R (congrShiftMat v₀ m hm ⟨km_mat, hkm_mem⟩ 0 0)
      let a₀₁ := IsLocalRing.residue R (congrShiftMat v₀ m hm ⟨km_mat, hkm_mem⟩ 0 1)
      have hres_mat : resMatOfCongr v₀ m hm ⟨km_mat, hkm_mem⟩ = !![a₀₀, a₀₁; 0, 0] := by
        refine mat_fin2_ext rfl rfl ?_ ?_
        · change IsLocalRing.residue R (congrShiftMat v₀ m hm ⟨km_mat, hkm_mem⟩ 1 0) = 0
          have h0 : congrShiftMat v₀ m hm ⟨km_mat, hkm_mem⟩ 1 0 = 0 := Subtype.ext (by
            change ((km_mat.1 - 1) 1 0) / ϖ ^ (m : ℤ) = 0; simp [km_mat])
          rw [h0, map_zero]
        · change IsLocalRing.residue R (congrShiftMat v₀ m hm ⟨km_mat, hkm_mem⟩ 1 1) = 0
          have h0 : congrShiftMat v₀ m hm ⟨km_mat, hkm_mem⟩ 1 1 = 0 := Subtype.ext (by
            change ((km_mat.1 - 1) 1 1) / ϖ ^ (m : ℤ) = 0; simp [km_mat])
          rw [h0, map_zero]
      rw [hres_mat, ObGL2_card v₀ c₀ hc₀]
      have ha00_iff : a₀₀ = 0 ↔ 1 ≤ k := by
        dsimp [a₀₀]; rw [residue_eq_zero_iff_v_lt_one]
        change Valued.v (((km_mat.1 - 1) 0 0) / ϖ ^ (m : ℤ)) < 1 ↔ 1 ≤ k
        rw [show ((km_mat.1 - 1) 0 0) / ϖ ^ (m : ℤ) = (r₁ / r₂ - 1) / ϖ ^ (m : ℤ) by
          simp [km_mat], h00_v, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      have ha01_iff : a₀₁ = 0 ↔ r < k := by
        dsimp [a₀₁]; rw [residue_eq_zero_iff_v_lt_one]
        change Valued.v (((km_mat.1 - 1) 0 1) / ϖ ^ (m : ℤ)) < 1 ↔ r < k
        rw [show ((km_mat.1 - 1) 0 1) / ϖ ^ (m : ℤ) = ((r₁ - r₂) * ϖ ^ (-(r : ℤ)) / r₂) / ϖ ^ (m : ℤ) by
          simp [km_mat], h01_v, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte]
        have ha00_ne : a₀₀ ≠ 0 := fun h ↦ absurd (ha00_iff.mp h) (by omega)
        let hconj_u : GL (Fin 2) (New.ResField v₀) :=
          Matrix.GeneralLinearGroup.mk'' !![(1 : New.ResField v₀), -(a₀₁ / a₀₀); 0, 1]
            (by simp [Matrix.det_fin_two])
        have hh_inv : hconj_u.inv = !![(1 : New.ResField v₀), a₀₁ / a₀₀; 0, 1] := by
          apply Matrix.inv_eq_left_inv
          refine mat_fin2_ext ?_ ?_ ?_ ?_ <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two]
        have hconj_eq : hconj_u.inv * !![a₀₀, a₀₁; 0, 0] * hconj_u.1 = !![a₀₀, 0; 0, 0] := by
          refine mat_fin2_ext ?_ ?_ ?_ ?_ <;>
            simp only [hh_inv, hconj_u, gl_mk''_val, Matrix.mul_apply, Fin.sum_univ_two,
              Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
          rw [mul_neg, mul_div_cancel₀ _ ha00_ne, neg_add_cancel]
        rw [← obSum_conj v₀ u c₀ hconj_u !![a₀₀, a₀₁; 0, 0], hconj_eq,
          obSum_split v₀ u hu_ne c₀ hc₀ ha00_ne, mul_zero]
      · simp only [hk0, ↓reduceIte]
        have ha00_eq0 : a₀₀ = 0 := ha00_iff.mpr (by omega)
        rw [ha00_eq0]
        by_cases hrk : r < k
        · simp only [hrk, ↓reduceIte, ha01_iff.mpr hrk]
          have hmat0 : !![(0 : New.ResField v₀), 0; 0, 0] = (0 : New.ResField v₀) • (1 : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) := by
            refine mat_fin2_ext ?_ ?_ ?_ ?_ <;> simp
          rw [hmat0, obSum_scalar v₀ u c₀ hc₀ 0, map_zero, toMul_zero, Units.val_one, inv_one, mul_one]
          have hq1 : 1 ≤ v₀.q := le_of_lt v₀.one_lt_q
          push_cast [hq1]
          field_simp [show (v₀.q : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr v₀.q_ne_zero, hqm1]
        · simp only [hrk, ↓reduceIte]
          have ha01_ne : a₀₁ ≠ 0 := fun h ↦ hrk (ha01_iff.mp h)
          have hmat_nilp : !![(0 : New.ResField v₀), a₀₁; 0, 0] =
              (0 : New.ResField v₀) • (1 : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) + !![0, a₀₁; 0, 0] := by
            refine mat_fin2_ext ?_ ?_ ?_ ?_ <;> simp
          rw [hmat_nilp, obSum_nilp v₀ u hu_ne c₀ hc₀ 0 ha01_ne, map_zero, toMul_zero, Units.val_one,
            inv_one, mul_one]
          have hq1 : 1 ≤ v₀.q := le_of_lt v₀.one_lt_q
          push_cast [hq1]
          field_simp [show (v₀.q : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr v₀.q_ne_zero, hqm1]
    have hsum_terms : (∑ r ∈ Finset.range (k + 1), term (diagENat v₀ hne hr₁0 hr₂0 r)) = 0 := by
      by_cases hk0 : k = 0
      · simp [hk0, hterm_nat, hf_eval 0 (Nat.zero_le k)]
      · have hsum_split : (∑ r ∈ Finset.range (k + 1), term (diagENat v₀ hne hr₁0 hr₂0 r)) =
            (∑ r ∈ Finset.range k, term (diagENat v₀ hne hr₁0 hr₂0 r)) + term (diagENat v₀ hne hr₁0 hr₂0 k) :=
          Finset.sum_range_succ _ k
        have hlt_terms : ∀ r ∈ Finset.range k, term (diagENat v₀ hne hr₁0 hr₂0 r) =
            ((ω r₂u)⁻¹ : ℂ) * (if r = 0 then 1 else ((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ (r - 1)) := by
          intro r hr
          have hrk : r < k := Finset.mem_range.mp hr
          rw [hterm_nat r, hf_eval r hrk.le]
          simp only [hk0, hrk, ↓reduceIte, mul_comm]
        have hsum_lt : (∑ r ∈ Finset.range k, term (diagENat v₀ hne hr₁0 hr₂0 r)) =
            ((ω r₂u)⁻¹ : ℂ) * (v₀.q : ℂ) ^ (k - 1) := by
          rw [Finset.sum_congr rfl hlt_terms, ← Finset.mul_sum]
          congr 1
          have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' hk1
          rw [hk']
          simp only [add_tsub_cancel_right]
          rw [Finset.sum_range_succ']
          simp only [↓reduceIte, add_comm]
          have hshift : (∑ i ∈ Finset.range k', if i + 1 = 0 then (1 : ℂ)
              else ((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ (i + 1 - 1)) =
              ∑ i ∈ Finset.range k', ((v₀.q : ℂ) ^ (i + 1) - (v₀.q : ℂ) ^ i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Nat.succ_ne_zero, ↓reduceIte, add_tsub_cancel_right, sub_mul, one_mul, ← pow_succ']
          rw [hshift, Finset.sum_range_sub (fun i ↦ (v₀.q : ℂ) ^ i) k', pow_zero, add_sub_cancel]
        rw [hsum_split, hsum_lt, hterm_nat k, hf_eval k (le_refl k)]
        simp only [hk0, lt_irrefl, ↓reduceIte]
        field_simp [hqm1]; ring
    exact hsum_terms
  · have hall0 : ∀ q : DoubleCoset.Quotient (diagZ v₀ hr₁0 hr₂0 : Set (GL (Fin 2) K))
        (K_tree v₀ : Set (GL (Fin 2) K)), term q = 0 := fun q ↦ by
      obtain ⟨r, hr⟩ := diagUr_surj v₀ hne hr₁0 hr₂0 q
      have hq' : q = diagENat v₀ hne hr₁0 hr₂0 r := hr.symm
      rw [hq', hterm_nat r]
      have hnotin : (diagUr v₀ r)⁻¹ * diagγ₁ v₀ hr₁0 hr₂0 * diagUr v₀ r ∉ H_GL2 v₀ m := fun hmem ↦ hcond <| by
        have ⟨h1, h2, h3⟩ := (diag_H_GL2_iff v₀ m hm hr₁0 hr₂0 r).mp hmem
        exact ⟨h1, h2, h3.trans (WithZero.exp_le_exp.mpr (by omega))⟩
      rw [show fGL2 v₀ m hm ω u hu c₀ ((diagUr v₀ r)⁻¹ * diagγ₁ v₀ hr₁0 hr₂0 * diagUr v₀ r) = 0 from by
          rw [fGL2, dite_eq_right hnotin],
        mul_zero]
    refine ⟨?_, summable_zero.congr fun q ↦ (hall0 q).symm⟩
    rw [localGL2SplitOrbitalFn]
    change ∑' q, term q = 0
    simp_rw [hall0]; exact tsum_zero

end OrbitalMatching

end Lib.HilbertGalois.LDM
