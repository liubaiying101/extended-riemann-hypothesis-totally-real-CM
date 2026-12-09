module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP09
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP02
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP04
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma k2Rep_character_elliptic {v₀ : New.FinPlace F} {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    (θ : K₂ˣ →* ℂˣ) {M : GL (Fin 2) (New.ResField v₀)}
    (hno_root : ∀ r : New.ResField v₀, ¬ M.val.charpoly.IsRoot r)
    (x : K₂ˣ)
    (hx : (M.val.charpoly).map (algebraMap (New.ResField v₀) K₂) =
      (Polynomial.X - Polynomial.C x.1) * (Polynomial.X - Polynomial.C (x.1 ^ v₀.q))) :
    let _ : Fintype (New.ResField v₀) := Fintype.ofFinite (New.ResField v₀)
    (indRep (k2Subgroup v₀ K₂ hdeg) (θ.comp (k2UnitsEquiv v₀ K₂ hdeg).symm.toMonoidHom)).character M =
      (θ x : ℂ) + (θ (x ^ v₀.q) : ℂ) := by
  let k := New.ResField v₀
  have : Finite k := New.instFiniteResField v₀
  have : Fintype k := Fintype.ofFinite k
  let G := GL (Fin 2) k
  let H := k2Subgroup v₀ K₂ hdeg
  let η := θ.comp (k2UnitsEquiv v₀ K₂ hdeg).symm.toMonoidHom
  let φ := k2AlgHom v₀ K₂ hdeg
  have hx_not_base : x.1 ∉ Set.range (algebraMap k K₂) := by
    rintro ⟨r, hr⟩
    apply hno_root r
    rw [Polynomial.IsRoot]
    apply (algebraMap k K₂).injective
    rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hx, hr]
    simp
  have hxq_ne : x ^ v₀.q ≠ x := by
    intro h0
    apply hx_not_base
    dsimp only [k]
    rw [Set.mem_range, ← k2_mem_range_iff_pow_q v₀ K₂ hdeg]
    exact congrArg Units.val h0
  have hxq_not_base : (x ^ v₀.q).1 ∉ Set.range (algebraMap k K₂) := by
    rintro ⟨r, hr⟩
    apply hx_not_base
    have hfix : (x.1 ^ v₀.q) ^ v₀.q = x.1 ^ v₀.q := by
      rw [← Units.val_pow_eq_pow_val, ← hr, ← map_pow, res_pow_q]
    rw [← pow_mul, ← pow_two, k2_pow_q_sq v₀ K₂ hdeg] at hfix
    rw [Units.val_pow_eq_pow_val] at hr
    exact ⟨r, hr.trans hfix.symm⟩
  have hconj_exists (z : K₂ˣ) (hz_base : z.1 ∉ Set.range (algebraMap k K₂))
      (hz_root : Polynomial.aeval z.1 M.val.charpoly = 0) :
      ∃ y₀ : G, y₀⁻¹ * M * y₀ = Units.map φ.toMonoidHom z := by
    let B := k2AlgHom_basis v₀ K₂ hdeg
    let v₀_vec : Fin 2 → k := ![1, 0]
    let v₁_vec : Fin 2 → k := M.val *ᵥ v₀_vec
    have hv_lin : ∀ a b : k, a • v₀_vec + b • v₁_vec = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      by_cases hb : b = 0
      · rw [hb, zero_smul, add_zero] at hab
        have ha : a = 0 := by
          have := congrFun hab 0
          simpa [v₀_vec] using this
        exact ⟨ha, hb⟩
      · exfalso
        have hMev : M.val *ᵥ v₀_vec = (-a / b) • v₀_vec := by
          ext i
          have hi := congrFun hab i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
          change v₁_vec i = (-a / b) * v₀_vec i
          field_simp [hb]
          linear_combination hi
        apply hno_root (-a / b)
        have hch := mat2_cayley_hamilton M.val
        have h0 : (M.val ^ 2 - M.val.trace • M.val + M.val.det • 1) *ᵥ v₀_vec = 0 := by
          rw [hch, Matrix.zero_mulVec]
        rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
          sq, ← Matrix.mulVec_mulVec, hMev, Matrix.mulVec_smul, hMev, smul_smul, smul_smul,
          Matrix.one_mulVec, ← sub_smul, ← add_smul] at h0
        have hscalar : (-a / b) * (-a / b) - M.val.trace * (-a / b) + M.val.det = 0 := by
          have := congrFun h0 0
          simpa [v₀_vec] using this
        rw [Polynomial.IsRoot, Matrix.charpoly_fin_two, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_C, sq]
        exact hscalar
    let P₀ : Matrix (Fin 2) (Fin 2) k := !![v₀_vec 0, v₁_vec 0; v₀_vec 1, v₁_vec 1]
    have hP₀_det : P₀.det ≠ 0 := by
      intro hdet0
      rw [Matrix.det_fin_two] at hdet0
      dsimp only [P₀] at hdet0
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hdet0
      have hrel0 : (-v₁_vec 0) • v₀_vec + (v₀_vec 0) • v₁_vec = 0 := by
        ext i; fin_cases i
        · simp; ring
        · simp only [Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          change (-v₁_vec 0) * v₀_vec 1 + v₀_vec 0 * v₁_vec 1 = 0
          linear_combination hdet0
      have ⟨_, h0⟩ := hv_lin _ _ hrel0
      simp [v₀_vec] at h0
    let P : G := Matrix.GeneralLinearGroup.mkOfDetNeZero P₀ hP₀_det
    let w₀_vec : Fin 2 → k := B.equivFun 1
    let w₁_vec : Fin 2 → k := φ z.1 *ᵥ w₀_vec
    have hw_lin : ∀ a b : k, a • w₀_vec + b • w₁_vec = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      have h1 : B.equivFun (algebraMap k K₂ a + algebraMap k K₂ b * z.1) = 0 := by
        have ha1 : B.equivFun (algebraMap k K₂ a) = a • w₀_vec := by
          rw [Algebra.algebraMap_eq_smul_one, map_smul]
        have hb1 : B.equivFun (algebraMap k K₂ b * z.1) = b • w₁_vec := by
          have hmul1 : w₁_vec = B.equivFun z.1 := by
            dsimp only [w₁_vec, w₀_vec]; rw [k2AlgHom_mulVec, mul_one]
          rw [hmul1, ← Algebra.smul_def, map_smul]
        rw [map_add, ha1, hb1]; exact hab
      have h2 : algebraMap k K₂ a + algebraMap k K₂ b * z.1 = 0 := B.equivFun.injective (by simpa using h1)
      have hb : b = 0 := by
        by_contra hb0
        apply hz_base
        refine ⟨-a / b, ?_⟩
        have h1' : algebraMap (New.ResField v₀) K₂ b ≠ 0 := (map_ne_zero _).mpr hb0
        change algebraMap (New.ResField v₀) K₂ (-a / b) = z.1
        rw [map_div₀, map_neg, div_eq_iff h1']
        linear_combination -h2
      have ha : a = 0 := by
        rw [hb, map_zero, zero_mul, add_zero] at h2
        exact (algebraMap k K₂).injective (by simpa using h2)
      exact ⟨ha, hb⟩
    let Q₀ : Matrix (Fin 2) (Fin 2) k := !![w₀_vec 0, w₁_vec 0; w₀_vec 1, w₁_vec 1]
    have hQ₀_det : Q₀.det ≠ 0 := by
      intro hdet0
      rw [Matrix.det_fin_two] at hdet0
      dsimp only [Q₀] at hdet0
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hdet0
      have hrel0 : (-w₁_vec 0) • w₀_vec + (w₀_vec 0) • w₁_vec = 0 := by
        ext i; fin_cases i
        · simp; ring
        · simp only [Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          change (-w₁_vec 0) * w₀_vec 1 + w₀_vec 0 * w₁_vec 1 = 0
          linear_combination hdet0
      have hrel1 : (w₁_vec 1) • w₀_vec + (-w₀_vec 1) • w₁_vec = 0 := by
        ext i; fin_cases i
        · simp only [Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          change w₁_vec 1 * w₀_vec 0 + (-w₀_vec 1) * w₁_vec 0 = 0
          linear_combination hdet0
        · simp; ring
      obtain ⟨_, hw00⟩ := hw_lin _ _ hrel0
      obtain ⟨_, hw01⟩ := hw_lin _ _ hrel1
      have hw0_zero : w₀_vec = 0 := by
        ext i; fin_cases i
        · exact hw00
        · exact neg_eq_zero.mp hw01
      exact one_ne_zero (B.equivFun.injective (by simp [w₀_vec, hw0_zero]))
    let Q : G := Matrix.GeneralLinearGroup.mkOfDetNeZero Q₀ hQ₀_det
    let C : Matrix (Fin 2) (Fin 2) k := !![0, -M.val.det; 1, M.val.trace]
    have hPC : M.val * P.val = P.val * C := by
      have hM_sq : M.val *ᵥ v₁_vec = M.val.trace • v₁_vec - M.val.det • v₀_vec := by
        have h0 := congrArg (fun X => X *ᵥ v₀_vec) (mat2_cayley_hamilton M.val)
        rw [Matrix.zero_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, sq, ← Matrix.mulVec_mulVec] at h0
        change M.val *ᵥ v₁_vec - M.val.trace • v₁_vec + M.val.det • v₀_vec = 0 at h0
        ext i
        have hi := congrFun h0 i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linear_combination hi
      ext i j; fin_cases i <;> fin_cases j
      · change (M.val *ᵥ v₀_vec) 0 = _
        simp [P, P₀, C, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two, v₁_vec]
      · change (M.val *ᵥ v₁_vec) 0 = _
        rw [hM_sq]
        simp [P, P₀, C, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two]; ring
      · change (M.val *ᵥ v₀_vec) 1 = _
        simp [P, P₀, C, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two, v₁_vec]
      · change (M.val *ᵥ v₁_vec) 1 = _
        rw [hM_sq]
        simp [P, P₀, C, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hQC : φ z.1 * Q.val = Q.val * C := by
      have hz_sq : z.1 ^ 2 - algebraMap k K₂ M.val.trace * z.1 + algebraMap k K₂ M.val.det = 0 := by
        simpa [Matrix.charpoly_fin_two] using hz_root
      have hφ_sq : φ z.1 *ᵥ w₁_vec = M.val.trace • w₁_vec - M.val.det • w₀_vec := by
        have h1 : z.1 * z.1 = algebraMap k K₂ M.val.trace * z.1 - algebraMap k K₂ M.val.det := by
          linear_combination hz_sq
        have h2 : B.equivFun (z.1 * z.1) =
            B.equivFun (algebraMap k K₂ M.val.trace * z.1 - algebraMap k K₂ M.val.det) :=
          congrArg B.equivFun h1
        rw [map_sub, ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one, map_smul, map_smul] at h2
        have hw1' : w₁_vec = B.equivFun z.1 := by
          dsimp only [w₁_vec, w₀_vec]; rw [k2AlgHom_mulVec, mul_one]
        have hw2' : φ z.1 *ᵥ w₁_vec = B.equivFun (z.1 * z.1) := by
          rw [hw1', k2AlgHom_mulVec]
        rw [hw2', h2, ← hw1']
      ext i j; fin_cases i <;> fin_cases j
      · change (φ z.1 *ᵥ w₀_vec) 0 = _
        simp [Q, Q₀, C, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two, w₁_vec]
      · change (φ z.1 *ᵥ w₁_vec) 0 = _
        rw [hφ_sq]
        simp [Q, Q₀, C, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two]; ring
      · change (φ z.1 *ᵥ w₀_vec) 1 = _
        simp [Q, Q₀, C, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two, w₁_vec]
      · change (φ z.1 *ᵥ w₁_vec) 1 = _
        rw [hφ_sq]
        simp [Q, Q₀, C, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two]; ring
    refine ⟨P * Q⁻¹, Units.ext ?_⟩
    rw [Units.val_mul, Units.val_mul, show (P * Q⁻¹)⁻¹ = Q * P⁻¹ by group, Units.val_mul]
    calc Q.val * P⁻¹.val * M.val * (P.val * Q⁻¹.val)
        = Q.val * (P⁻¹.val * (M.val * P.val)) * Q⁻¹.val := by simp only [mul_assoc]
      _ = Q.val * C * Q⁻¹.val := by
          rw [hPC, ← mul_assoc P⁻¹.val, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = φ z.1 * Q.val * Q⁻¹.val := by rw [← hQC]
      _ = φ z.1 := by rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hx_root : Polynomial.aeval x.1 M.val.charpoly = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hx]
    simp
  have hxq_root : Polynomial.aeval (x ^ v₀.q).1 M.val.charpoly = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hx]
    simp
  obtain ⟨y₁, hy₁⟩ := hconj_exists x hx_not_base hx_root
  obtain ⟨y₂, hy₂⟩ := hconj_exists (x ^ v₀.q) hxq_not_base hxq_root
  have hH_comm (z : K₂ˣ) (h : G) (hh : h ∈ H) :
      h⁻¹ * Units.map φ.toMonoidHom z * h = Units.map φ.toMonoidHom z := by
    obtain ⟨zh, hzh⟩ := hh
    rw [← hzh, ← map_inv, ← map_mul, ← map_mul]
    congr 1
    rw [mul_comm zh⁻¹ z, mul_assoc, inv_mul_cancel, mul_one]
  have hclass (y : G) : y⁻¹ * M * y ∈ H ↔
      (∃ h ∈ H, y = y₁ * h) ∨ (∃ h ∈ H, y = y₂ * h) := by
    constructor
    · rintro ⟨z, hz⟩
      have hcp : (φ z.1).charpoly = M.val.charpoly := by
        have hval : φ z.1 = (y⁻¹ * M * y).val := congrArg Units.val hz
        rw [hval]
        exact mat2_conj_charpoly y M
      have hz_eval : Polynomial.aeval z.1 M.val.charpoly = 0 := by
        rw [← hcp]
        apply k2AlgHom_injective v₀ K₂ hdeg
        rw [map_zero, ← Polynomial.aeval_algHom_apply φ z.1 (φ z.1).charpoly]
        exact Matrix.aeval_self_charpoly (φ z.1)
      have hz_roots : (z.1 - x.1) * (z.1 - x.1 ^ v₀.q) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hx] at hz_eval
        simpa using hz_eval
      rcases mul_eq_zero.mp hz_roots with hzx | hzxq
      · left
        have hzx' : z = x := Units.ext (sub_eq_zero.mp hzx)
        rw [hzx'] at hz
        have hcomm : (y₁⁻¹ * y)⁻¹ * Units.map φ.toMonoidHom x * (y₁⁻¹ * y) =
            Units.map φ.toMonoidHom x := by
          calc (y₁⁻¹ * y)⁻¹ * Units.map φ.toMonoidHom x * (y₁⁻¹ * y)
              = y⁻¹ * (y₁ * (y₁⁻¹ * M * y₁) * y₁⁻¹) * y := by rw [hy₁]; group
            _ = y⁻¹ * M * y := by group
            _ = Units.map φ.toMonoidHom x := hz.symm
        exact ⟨y₁⁻¹ * y, k2AlgHom_centralizer_eq hdeg hx_not_base hcomm, by group⟩
      · right
        have hzxq' : z = x ^ v₀.q := Units.ext (sub_eq_zero.mp hzxq)
        rw [hzxq'] at hz
        have hcomm : (y₂⁻¹ * y)⁻¹ * Units.map φ.toMonoidHom (x ^ v₀.q) * (y₂⁻¹ * y) =
            Units.map φ.toMonoidHom (x ^ v₀.q) := by
          calc (y₂⁻¹ * y)⁻¹ * Units.map φ.toMonoidHom (x ^ v₀.q) * (y₂⁻¹ * y)
              = y⁻¹ * (y₂ * (y₂⁻¹ * M * y₂) * y₂⁻¹) * y := by rw [hy₂]; group
            _ = y⁻¹ * M * y := by group
            _ = Units.map φ.toMonoidHom (x ^ v₀.q) := hz.symm
        exact ⟨y₂⁻¹ * y, k2AlgHom_centralizer_eq hdeg hxq_not_base hcomm, by group⟩
    · rintro (⟨h, hh, rfl⟩ | ⟨h, hh, rfl⟩)
      · have hL : (y₁ * h)⁻¹ * M * (y₁ * h) = Units.map φ.toMonoidHom x := by
          calc (y₁ * h)⁻¹ * M * (y₁ * h) = h⁻¹ * (y₁⁻¹ * M * y₁) * h := by group
            _ = h⁻¹ * Units.map φ.toMonoidHom x * h := by rw [hy₁]
            _ = Units.map φ.toMonoidHom x := hH_comm x h hh
        rw [hL]; exact ⟨x, rfl⟩
      · have hR : (y₂ * h)⁻¹ * M * (y₂ * h) = Units.map φ.toMonoidHom (x ^ v₀.q) := by
          calc (y₂ * h)⁻¹ * M * (y₂ * h) = h⁻¹ * (y₂⁻¹ * M * y₂) * h := by group
            _ = h⁻¹ * Units.map φ.toMonoidHom (x ^ v₀.q) * h := by rw [hy₂]
            _ = Units.map φ.toMonoidHom (x ^ v₀.q) := hH_comm (x ^ v₀.q) h hh
        rw [hR]; exact ⟨x ^ v₀.q, rfl⟩
  have hdisj : Disjoint (Finset.univ.filter fun y : G => ∃ h ∈ H, y = y₁ * h)
      (Finset.univ.filter fun y : G => ∃ h ∈ H, y = y₂ * h) := by
    rw [Finset.disjoint_left]
    rintro y hy1 hy2
    obtain ⟨h1, hh1, rfl⟩ := (Finset.mem_filter.mp hy1).2
    obtain ⟨h2, hh2, h12⟩ := (Finset.mem_filter.mp hy2).2
    have heq_conj : (y₁ * h1)⁻¹ * M * (y₁ * h1) = (y₂ * h2)⁻¹ * M * (y₂ * h2) := by rw [h12]
    have hL : (y₁ * h1)⁻¹ * M * (y₁ * h1) = Units.map φ.toMonoidHom x := by
      calc (y₁ * h1)⁻¹ * M * (y₁ * h1) = h1⁻¹ * (y₁⁻¹ * M * y₁) * h1 := by group
        _ = h1⁻¹ * Units.map φ.toMonoidHom x * h1 := by rw [hy₁]
        _ = _ := hH_comm x h1 hh1
    have hR : (y₂ * h2)⁻¹ * M * (y₂ * h2) = Units.map φ.toMonoidHom (x ^ v₀.q) := by
      calc (y₂ * h2)⁻¹ * M * (y₂ * h2) = h2⁻¹ * (y₂⁻¹ * M * y₂) * h2 := by group
        _ = h2⁻¹ * Units.map φ.toMonoidHom (x ^ v₀.q) * h2 := by rw [hy₂]
        _ = _ := hH_comm (x ^ v₀.q) h2 hh2
    rw [hL, hR] at heq_conj
    exact hxq_ne (Units.ext (k2AlgHom_injective v₀ K₂ hdeg (congrArg Units.val heq_conj.symm)))
  rw [indRep_character]
  let S₁ := Finset.univ.filter fun y : G => ∃ h ∈ H, y = y₁ * h
  let S₂ := Finset.univ.filter fun y : G => ∃ h ∈ H, y = y₂ * h
  have hsum_split : ∑ y : G, (if h : y⁻¹ * M * y ∈ H then (η ⟨y⁻¹ * M * y, h⟩ : ℂ) else 0) =
      (∑ y ∈ S₁, if h : y⁻¹ * M * y ∈ H then (η ⟨y⁻¹ * M * y, h⟩ : ℂ) else 0) +
      (∑ y ∈ S₂, if h : y⁻¹ * M * y ∈ H then (η ⟨y⁻¹ * M * y, h⟩ : ℂ) else 0) := by
    rw [← Finset.sum_union hdisj]
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro y _ hyU
    rw [Finset.mem_union, not_or] at hyU
    have hy_not : y⁻¹ * M * y ∉ H := by
      intro hm
      rcases (hclass y).mp hm with h1 | h2
      · exact hyU.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact hyU.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    simp [hy_not]
  have hS1 : (∑ y ∈ S₁, if h : y⁻¹ * M * y ∈ H then (η ⟨y⁻¹ * M * y, h⟩ : ℂ) else 0) =
      (Nat.card H : ℂ) * (θ x : ℂ) := by
    have heq_y (y : S₁) : (if h : y.1⁻¹ * M * y.1 ∈ H then (η ⟨y.1⁻¹ * M * y.1, h⟩ : ℂ) else 0) =
        (θ x : ℂ) := by
      obtain ⟨h1, hh1, hy_eq⟩ := (Finset.mem_filter.mp y.2).2
      have hconj_val : y.1⁻¹ * M * y.1 = Units.map φ.toMonoidHom x := by
        calc y.1⁻¹ * M * y.1 = (y₁ * h1)⁻¹ * M * (y₁ * h1) := by rw [hy_eq]
          _ = h1⁻¹ * (y₁⁻¹ * M * y₁) * h1 := by group
          _ = h1⁻¹ * Units.map φ.toMonoidHom x * h1 := by rw [hy₁]
          _ = Units.map φ.toMonoidHom x := hH_comm x h1 hh1
      have hm : y.1⁻¹ * M * y.1 ∈ H := by rw [hconj_val]; exact ⟨x, rfl⟩
      simp only [hm, ↓reduceDIte]
      have hconj_x : (⟨y.1⁻¹ * M * y.1, hm⟩ : H) = k2UnitsEquiv v₀ K₂ hdeg x :=
        Subtype.ext hconj_val
      simp [η, hconj_x]
    rw [← Finset.sum_coe_sort S₁]
    have hconst : ∑ y : S₁, (if h : y.1⁻¹ * M * y.1 ∈ H then (η ⟨y.1⁻¹ * M * y.1, h⟩ : ℂ) else 0) =
        ∑ _y : S₁, (θ x : ℂ) := Finset.sum_congr rfl fun y _ => heq_y y
    rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have e1 : H ≃ S₁ :=
      { toFun := fun h => ⟨y₁ * h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2, rfl⟩⟩
        invFun := fun y => ⟨y₁⁻¹ * y.1, by
          obtain ⟨h, hh, hy_eq⟩ := (Finset.mem_filter.mp y.2).2
          simpa [hy_eq] using hh⟩
        left_inv := fun h => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp) }
    rw [← Fintype.card_congr e1, Nat.card_eq_fintype_card]
  have hS2 : (∑ y ∈ S₂, if h : y⁻¹ * M * y ∈ H then (η ⟨y⁻¹ * M * y, h⟩ : ℂ) else 0) =
      (Nat.card H : ℂ) * (θ (x ^ v₀.q) : ℂ) := by
    have heq_y (y : S₂) : (if h : y.1⁻¹ * M * y.1 ∈ H then (η ⟨y.1⁻¹ * M * y.1, h⟩ : ℂ) else 0) =
        (θ (x ^ v₀.q) : ℂ) := by
      obtain ⟨h2, hh2, hy_eq⟩ := (Finset.mem_filter.mp y.2).2
      have hconj_val : y.1⁻¹ * M * y.1 = Units.map φ.toMonoidHom (x ^ v₀.q) := by
        calc y.1⁻¹ * M * y.1 = (y₂ * h2)⁻¹ * M * (y₂ * h2) := by rw [hy_eq]
          _ = h2⁻¹ * (y₂⁻¹ * M * y₂) * h2 := by group
          _ = h2⁻¹ * Units.map φ.toMonoidHom (x ^ v₀.q) * h2 := by rw [hy₂]
          _ = Units.map φ.toMonoidHom (x ^ v₀.q) := hH_comm (x ^ v₀.q) h2 hh2
      have hm : y.1⁻¹ * M * y.1 ∈ H := by rw [hconj_val]; exact ⟨x ^ v₀.q, rfl⟩
      simp only [hm, ↓reduceDIte]
      have hconj_x : (⟨y.1⁻¹ * M * y.1, hm⟩ : H) = k2UnitsEquiv v₀ K₂ hdeg (x ^ v₀.q) :=
        Subtype.ext hconj_val
      simp [η, hconj_x]
    rw [← Finset.sum_coe_sort S₂]
    have hconst : ∑ y : S₂, (if h : y.1⁻¹ * M * y.1 ∈ H then (η ⟨y.1⁻¹ * M * y.1, h⟩ : ℂ) else 0) =
        ∑ _y : S₂, (θ (x ^ v₀.q) : ℂ) := Finset.sum_congr rfl fun y _ => heq_y y
    rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have e2 : H ≃ S₂ :=
      { toFun := fun h => ⟨y₂ * h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2, rfl⟩⟩
        invFun := fun y => ⟨y₂⁻¹ * y.1, by
          obtain ⟨h, hh, hy_eq⟩ := (Finset.mem_filter.mp y.2).2
          simpa [hy_eq] using hh⟩
        left_inv := fun h => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp) }
    rw [← Fintype.card_congr e2, Nat.card_eq_fintype_card]
  have hH_ne : (Nat.card H : ℂ) ≠ 0 := by
    rw [k2Subgroup_card]
    have hq_sq : 1 < v₀.q ^ 2 := by nlinarith [v₀.one_lt_q]
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [hsum_split, hS1, hS2, ← mul_add, ← mul_assoc, inv_mul_cancel₀ hH_ne, one_mul]

end Lib.HilbertGalois.LCO
