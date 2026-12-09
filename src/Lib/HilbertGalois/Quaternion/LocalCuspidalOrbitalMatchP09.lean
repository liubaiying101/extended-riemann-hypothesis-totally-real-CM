module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP08
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP02
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP04
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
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
lemma k2AlgHom_mulVec (v₀ : New.FinPlace F) (K₂ : Type) [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    (a u : K₂) :
    k2AlgHom v₀ K₂ hdeg a *ᵥ (k2AlgHom_basis v₀ K₂ hdeg).equivFun u =
      (k2AlgHom_basis v₀ K₂ hdeg).equivFun (a * u) := by
  let B := k2AlgHom_basis v₀ K₂ hdeg
  ext i
  have hrepr : u = ∑ j : Fin 2, B.equivFun u j • B j := by
    conv_lhs => rw [← B.sum_repr u]
    rfl
  calc (k2AlgHom v₀ K₂ hdeg a *ᵥ B.equivFun u) i
      = ∑ j : Fin 2, B.equivFun u j * B.equivFun (a * B j) i := by
          simp [k2AlgHom, B, Matrix.mulVec, dotProduct, LinearMap.toMatrixAlgEquiv_apply,
            Algebra.lmul, mul_comm, B.equivFun_apply]
    _ = ∑ j : Fin 2, B.equivFun (B.equivFun u j • (a * B j)) i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, Pi.smul_apply, smul_eq_mul]
    _ = B.equivFun (∑ j : Fin 2, B.equivFun u j • (a * B j)) i := by
          rw [map_sum, Finset.sum_apply]
    _ = B.equivFun (a * u) i := by
          have h_eq : ∑ j : Fin 2, B.equivFun u j • (a * B j) = a * u := by
            conv_rhs => rw [hrepr, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]
          rw [h_eq]

noncomputable def k2Subgroup (v₀ : New.FinPlace F) (K₂ : Type) [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2) :
    Subgroup (GL (Fin 2) (New.ResField v₀)) :=
  (Units.map (k2AlgHom v₀ K₂ hdeg).toMonoidHom).range

noncomputable def k2UnitsEquiv (v₀ : New.FinPlace F) (K₂ : Type) [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2) :
    K₂ˣ ≃* k2Subgroup v₀ K₂ hdeg :=
  MulEquiv.ofBijective
    (MonoidHom.codRestrict (Units.map (k2AlgHom v₀ K₂ hdeg).toMonoidHom) (k2Subgroup v₀ K₂ hdeg)
      (fun x => ⟨x, rfl⟩))
    ⟨fun _ _ h => Units.ext (k2AlgHom_injective v₀ K₂ hdeg (congrArg (fun u => u.1.val) h)),
     fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩

omit [NumberField.IsTotallyReal F] in
lemma k2Subgroup_card (v₀ : New.FinPlace F) (K₂ : Type) [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2) :
    Nat.card (k2Subgroup v₀ K₂ hdeg) = v₀.q ^ 2 - 1 := by
  let k := New.ResField v₀
  have : Finite k := New.instFiniteResField v₀
  have : Fintype k := Fintype.ofFinite k
  have : FiniteDimensional k K₂ := .of_finrank_pos (hdeg ▸ Nat.zero_lt_two)
  have : Finite K₂ := Module.finite_of_finite k
  have : Fintype K₂ := Fintype.ofFinite K₂
  have hcard_K2 : Fintype.card K₂ = v₀.q ^ 2 := by
    have h1 := Module.card_eq_pow_finrank (K := k) (V := K₂)
    dsimp only [k] at h1
    rw [hdeg, ← Nat.card_eq_fintype_card (α := New.ResField v₀), New.card_ResField] at h1
    exact h1
  rw [← Nat.card_congr (k2UnitsEquiv v₀ K₂ hdeg).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_units, hcard_K2]

omit [NumberField.IsTotallyReal F] in
lemma k2AlgHom_no_eigenvalue_of_not_base {v₀ : New.FinPlace F} {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    {z : K₂} (hz : z ∉ Set.range (algebraMap (New.ResField v₀) K₂)) (r : New.ResField v₀) :
    (k2AlgHom v₀ K₂ hdeg z - Matrix.scalar (Fin 2) r).det ≠ 0 := by
  let φ := k2AlgHom v₀ K₂ hdeg
  intro hdet0
  have hnu : ¬ IsUnit (φ z - Matrix.scalar (Fin 2) r) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet0]
    exact not_isUnit_zero
  have hsub : φ z - Matrix.scalar (Fin 2) r = φ (z - algebraMap (New.ResField v₀) K₂ r) := by
    rw [map_sub, φ.commutes, Matrix.algebraMap_eq_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
  have hz_ne : z - algebraMap (New.ResField v₀) K₂ r ≠ 0 := fun h0 =>
    hz ⟨r, (sub_eq_zero.mp h0).symm⟩
  exact hnu (hsub ▸ (RingHom.isUnit_map φ.toRingHom (Ne.isUnit hz_ne)))

omit [NumberField.IsTotallyReal F] in
lemma k2AlgHom_charpoly {v₀ : New.FinPlace F} {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    {z : K₂} (hz : z ∉ Set.range (algebraMap (New.ResField v₀) K₂)) :
    ((k2AlgHom v₀ K₂ hdeg z).charpoly).map (algebraMap (New.ResField v₀) K₂) =
      (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (z ^ v₀.q)) := by
  let k := New.ResField v₀
  have : Finite k := New.instFiniteResField v₀
  have : FiniteDimensional k K₂ := .of_finrank_pos (hdeg ▸ Nat.zero_lt_two)
  have : Finite K₂ := Module.finite_of_finite k
  have : Fintype K₂ := Fintype.ofFinite K₂
  let φ := k2AlgHom v₀ K₂ hdeg
  have ht_mem : z + z ^ v₀.q ∈ Set.range (algebraMap k K₂) := by
    rw [Set.mem_range, ← k2_mem_range_iff_pow_q v₀ K₂ hdeg]
    rw [k2_add_pow_q v₀ K₂ hdeg, ← pow_mul, ← pow_two, k2_pow_q_sq v₀ K₂ hdeg, add_comm]
  have hn_mem : z * z ^ v₀.q ∈ Set.range (algebraMap k K₂) := by
    rw [Set.mem_range, ← k2_mem_range_iff_pow_q v₀ K₂ hdeg]
    rw [mul_pow, ← pow_mul, ← pow_two, k2_pow_q_sq v₀ K₂ hdeg, mul_comm]
  obtain ⟨t, ht⟩ := ht_mem
  obtain ⟨n, hn⟩ := hn_mem
  let P : Polynomial k := Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C n
  have hP_map : P.map (algebraMap k K₂) =
      (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (z ^ v₀.q)) := by
    simp only [P, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, ht, hn, map_add, map_mul]
    ring
  have hch_eval : Polynomial.aeval z (φ z).charpoly = 0 := by
    apply k2AlgHom_injective v₀ K₂ hdeg
    rw [map_zero, ← Polynomial.aeval_algHom_apply φ z (φ z).charpoly]
    exact Matrix.aeval_self_charpoly (φ z)
  have hP_eval : Polynomial.aeval z P = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hP_map]
    simp
  let R : Polynomial k := (φ z).charpoly - P
  have hR_eval : Polynomial.aeval z R = 0 := by rw [map_sub, hch_eval, hP_eval, sub_self]
  have hR_deg : R.natDegree ≤ 1 := by
    have h1 : (φ z).charpoly = Polynomial.X ^ 2 - Polynomial.C (φ z).trace * Polynomial.X +
        Polynomial.C (φ z).det := Matrix.charpoly_fin_two (φ z)
    have hR_eq : R = Polynomial.C (t - (φ z).trace) * Polynomial.X +
        Polynomial.C ((φ z).det - n) := by
      dsimp only [R, P]
      rw [h1, map_sub, map_sub]
      ring
    rw [hR_eq]
    calc (Polynomial.C (t - (φ z).trace) * Polynomial.X + Polynomial.C ((φ z).det - n)).natDegree
        ≤ max (Polynomial.C (t - (φ z).trace) * Polynomial.X).natDegree
            (Polynomial.C ((φ z).det - n)).natDegree := Polynomial.natDegree_add_le _ _
      _ ≤ max (0 + 1) 0 := max_le_max
          (Polynomial.natDegree_mul_le.trans (add_le_add (by simp) Polynomial.natDegree_X_le))
          (by simp)
      _ = 1 := by decide
  have hR_eq : R = Polynomial.C (R.coeff 0) + Polynomial.C (R.coeff 1) * Polynomial.X := by
    rw [add_comm]
    exact Polynomial.eq_X_add_C_of_natDegree_le_one hR_deg
  have hR1 : R.coeff 1 = 0 := by
    by_contra hc1
    apply hz
    refine ⟨-(R.coeff 0) / R.coeff 1, ?_⟩
    rw [hR_eq, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X] at hR_eval
    have h1' : algebraMap (New.ResField v₀) K₂ (R.coeff 1) ≠ 0 := (map_ne_zero _).mpr hc1
    change algebraMap (New.ResField v₀) K₂ (-(R.coeff 0) / R.coeff 1) = z
    rw [map_div₀, map_neg, div_eq_iff h1']
    linear_combination -hR_eval
  have hR0 : R.coeff 0 = 0 := by
    rw [hR_eq, hR1, Polynomial.C_0, zero_mul, add_zero, Polynomial.aeval_C] at hR_eval
    exact (algebraMap k K₂).injective (by simpa using hR_eval)
  have hR_zero : R = 0 := by rw [hR_eq, hR1, hR0]; simp
  rw [sub_eq_zero.mp hR_zero, hP_map]

omit [NumberField.IsTotallyReal F] in
lemma k2AlgHom_centralizer_eq {v₀ : New.FinPlace F} {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    {z : K₂ˣ} (hz : z.1 ∉ Set.range (algebraMap (New.ResField v₀) K₂))
    {y : GL (Fin 2) (New.ResField v₀)}
    (hcomm : y⁻¹ * Units.map (k2AlgHom v₀ K₂ hdeg).toMonoidHom z * y =
      Units.map (k2AlgHom v₀ K₂ hdeg).toMonoidHom z) :
    y ∈ k2Subgroup v₀ K₂ hdeg := by
  let k := New.ResField v₀
  let B := k2AlgHom_basis v₀ K₂ hdeg
  let φ := k2AlgHom v₀ K₂ hdeg
  have hy_comm : y.val * φ z.1 = φ z.1 * y.val := by
    have := congrArg (fun g : GL (Fin 2) k => (y * g).val) hcomm
    simpa [mul_assoc, φ] using this.symm
  let w : K₂ := B.equivFun.symm (y.val *ᵥ B.equivFun 1)
  have hspan_basis : ∀ u : K₂, ∃ a b : k, u = algebraMap k K₂ a + algebraMap k K₂ b * z.1 := by
    let B₂ := k2QuadBasis v₀ K₂ hdeg z.1 hz
    intro u
    refine ⟨B₂.repr u 0, B₂.repr u 1, ?_⟩
    have hu := (B₂.sum_repr u).symm
    rw [Fin.sum_univ_two] at hu
    have hB0 : B₂ 0 = 1 := by simp [B₂, k2QuadBasis]
    have hB1 : B₂ 1 = z.1 := by simp [B₂, k2QuadBasis]
    rw [hB0, hB1, Algebra.smul_def, Algebra.smul_def, mul_one] at hu
    exact hu
  have hy_eq : y.val = φ w := by
    apply Matrix.ext_col
    intro j
    have hv : ∃ u : K₂, (fun i => if i = j then (1 : k) else 0) = B.equivFun u :=
      ⟨B.equivFun.symm _, (B.equivFun.apply_symm_apply _).symm⟩
    obtain ⟨u, hu⟩ := hv
    have hu' : ∀ i, y.val i j = (y.val *ᵥ B.equivFun u) i := by
      intro i
      rw [← hu, Matrix.mulVec, dotProduct]
      simp
    have hφ' : ∀ i, (φ w) i j = (φ w *ᵥ B.equivFun u) i := by
      intro i
      rw [← hu, Matrix.mulVec, dotProduct]
      simp
    ext i
    change y.val i j = (φ w) i j
    rw [hu', hφ']
    refine congrFun ?_ i
    obtain ⟨a, b, rfl⟩ := hspan_basis u
    have h1 : y.val *ᵥ B.equivFun 1 = φ w *ᵥ B.equivFun 1 := by
      rw [k2AlgHom_mulVec, mul_one, B.equivFun.apply_symm_apply]
    have hz1 : y.val *ᵥ B.equivFun z.1 = φ w *ᵥ B.equivFun z.1 := by
      have hz_eq : B.equivFun z.1 = φ z.1 *ᵥ B.equivFun 1 := by
        rw [k2AlgHom_mulVec, mul_one]
      rw [hz_eq, Matrix.mulVec_mulVec, hy_comm, ← Matrix.mulVec_mulVec, h1,
        Matrix.mulVec_mulVec, ← map_mul φ, mul_comm z.1 w, map_mul φ, ← Matrix.mulVec_mulVec]
    have ha_eq : B.equivFun (algebraMap k K₂ a) = a • B.equivFun 1 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul]
    have hb_eq : B.equivFun (algebraMap k K₂ b * z.1) = b • B.equivFun z.1 := by
      rw [← Algebra.smul_def, map_smul]
    rw [map_add, ha_eq, hb_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h1, hz1]
  have hw0 : w ≠ 0 := by
    intro h0
    have hy0 : y.val = 0 := by rw [hy_eq, h0, map_zero]
    exact y.det.ne_zero (by rw [Matrix.GeneralLinearGroup.val_det_apply, hy0, Matrix.det_zero])
  exact ⟨Units.mk0 w hw0, Units.ext hy_eq.symm⟩

omit [NumberField.IsTotallyReal F] in
lemma mat2_conj_charpoly {k : Type} [Field k] (y M : GL (Fin 2) k) :
    ((y⁻¹ * M * y).val).charpoly = M.val.charpoly := by
  have htr : (y⁻¹ * M * y).val.trace = M.val.trace := by
    rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle]
    have : y.val * (y⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [this, one_mul]
  have hdt : (y⁻¹ * M * y).val.det = M.val.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, ← Matrix.GeneralLinearGroup.val_det_apply,
      map_mul, map_mul, map_inv, mul_assoc, mul_comm M.det y.det, ← mul_assoc, inv_mul_cancel,
      one_mul]
  rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, htr, hdt]

omit [NumberField.IsTotallyReal F] in
lemma k2Rep_character_scalar {v₀ : New.FinPlace F} {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    (θ : K₂ˣ →* ℂˣ) (c : (New.ResField v₀)ˣ) :
    let _ : Fintype (New.ResField v₀) := Fintype.ofFinite (New.ResField v₀)
    (indRep (k2Subgroup v₀ K₂ hdeg) (θ.comp (k2UnitsEquiv v₀ K₂ hdeg).symm.toMonoidHom)).character
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c) =
      ((v₀.q : ℂ) * ((v₀.q : ℂ) - 1)) *
        (θ (Units.map (algebraMap (New.ResField v₀) K₂).toMonoidHom c) : ℂ) := by
  let k := New.ResField v₀
  have : Finite k := New.instFiniteResField v₀
  have : Fintype k := Fintype.ofFinite k
  let G := GL (Fin 2) k
  let H := k2Subgroup v₀ K₂ hdeg
  let η := θ.comp (k2UnitsEquiv v₀ K₂ hdeg).symm.toMonoidHom
  rw [indRep_character]
  let c_K2 : K₂ˣ := Units.map (algebraMap k K₂).toMonoidHom c
  have hsc : Matrix.GeneralLinearGroup.scalar (Fin 2) c =
      Units.map (k2AlgHom v₀ K₂ hdeg).toMonoidHom c_K2 := by
    apply Units.ext
    change Matrix.scalar (Fin 2) c.1 = k2AlgHom v₀ K₂ hdeg (algebraMap k K₂ c.1)
    rw [(k2AlgHom v₀ K₂ hdeg).commutes, Matrix.algebraMap_eq_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
  have hmem : Matrix.GeneralLinearGroup.scalar (Fin 2) c ∈ H := ⟨c_K2, hsc.symm⟩
  have hconj (y : G) : y⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) c * y =
      Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul]
    exact mat2_conj_scalar y c.1
  have hη : (η ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) c, hmem⟩ : ℂ) = (θ c_K2 : ℂ) := by
    dsimp only [η]
    have hpre : (k2UnitsEquiv v₀ K₂ hdeg).symm ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) c, hmem⟩ = c_K2 := by
      apply (k2UnitsEquiv v₀ K₂ hdeg).injective
      rw [(k2UnitsEquiv v₀ K₂ hdeg).apply_symm_apply]
      exact Subtype.ext hsc
    simp [hpre]
  have hsum : ∀ y : G, (if h : y⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) c * y ∈ H
      then (η ⟨y⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) c * y, h⟩ : ℂ) else 0) = (θ c_K2 : ℂ) := by
    intro y
    have hy : y⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) c * y ∈ H := by rw [hconj y]; exact hmem
    simp only [hy, ↓reduceDIte]
    have hsub : (⟨y⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) c * y, hy⟩ : H) =
        ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) c, hmem⟩ := Subtype.ext (hconj y)
    rw [hsub, hη]
  have hsum_univ : ∑ y : G, (if h : y⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) c * y ∈ H
      then (η ⟨y⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) c * y, h⟩ : ℂ) else 0) =
      (Nat.card G : ℂ) * (θ c_K2 : ℂ) := by
    calc _ = ∑ _y : G, (θ c_K2 : ℂ) := Finset.sum_congr rfl fun y _ => hsum y
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [hsum_univ]
  have hcard_k : Fintype.card k = v₀.q := by rw [← Nat.card_eq_fintype_card, New.card_ResField]
  have hcard_GL : Nat.card G = (v₀.q ^ 2 - 1) * (v₀.q * (v₀.q - 1)) := by
    rw [Matrix.card_GL_field, Fin.prod_univ_two, hcard_k]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, Nat.mod_succ, pow_one]
    have hq2 : 2 ≤ v₀.q := v₀.one_lt_q
    have hsub : v₀.q ^ 2 - v₀.q = v₀.q * (v₀.q - 1) := by
      zify [show 1 ≤ v₀.q by omega, show v₀.q ≤ v₀.q ^ 2 by nlinarith]; ring
    rw [hsub]
  have hcard_H : Nat.card H = v₀.q ^ 2 - 1 := k2Subgroup_card v₀ K₂ hdeg
  have hH_ne : ((v₀.q : ℂ) ^ 2 - 1) ≠ 0 := by
    have hq2 : 2 ≤ v₀.q := v₀.one_lt_q
    intro h0
    have : (v₀.q : ℝ) ^ 2 = 1 := by exact_mod_cast sub_eq_zero.mp h0
    nlinarith [show (2 : ℝ) ≤ v₀.q by exact_mod_cast hq2]
  have hq2 : 1 ≤ v₀.q := by have := v₀.one_lt_q; omega
  have hq_sq : 1 ≤ v₀.q ^ 2 := by nlinarith [v₀.one_lt_q]
  rw [hcard_GL, hcard_H]
  push_cast [hq2, hq_sq]
  field_simp [hH_ne]
  ring

omit [NumberField.IsTotallyReal F] in
lemma k2Rep_character_zero_of_split {v₀ : New.FinPlace F} {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    (θ : K₂ˣ →* ℂˣ) {M : GL (Fin 2) (New.ResField v₀)}
    (hnon : ¬ ∃ c : (New.ResField v₀)ˣ, M = Matrix.GeneralLinearGroup.scalar (Fin 2) c)
    (hr : ∃ r : New.ResField v₀, M.val.charpoly.IsRoot r) :
    let _ : Fintype (New.ResField v₀) := Fintype.ofFinite (New.ResField v₀)
    (indRep (k2Subgroup v₀ K₂ hdeg) (θ.comp (k2UnitsEquiv v₀ K₂ hdeg).symm.toMonoidHom)).character M = 0 := by
  let k := New.ResField v₀
  have : Finite k := New.instFiniteResField v₀
  have : Fintype k := Fintype.ofFinite k
  let H := k2Subgroup v₀ K₂ hdeg
  rw [indRep_character]
  obtain ⟨r, hr_root⟩ := hr
  have hnone : ∀ y : GL (Fin 2) k, y⁻¹ * M * y ∉ H := by
    intro y ⟨z, hz⟩
    have hdet0 : (k2AlgHom v₀ K₂ hdeg z.1 - Matrix.scalar (Fin 2) r).det = 0 := by
      have hconj_cp : (k2AlgHom v₀ K₂ hdeg z.1).charpoly = M.val.charpoly := by
        have hval : k2AlgHom v₀ K₂ hdeg z.1 = (y⁻¹ * M * y).val := congrArg Units.val hz
        rw [hval]
        exact mat2_conj_charpoly y M
      have hr' : (k2AlgHom v₀ K₂ hdeg z.1).charpoly.IsRoot r := hconj_cp ▸ hr_root
      rw [Polynomial.IsRoot, Matrix.charpoly_fin_two, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_C] at hr'
      rw [Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne, Fin.isValue, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true, sub_zero, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
        Matrix.det_fin_two] at hr' ⊢
      linear_combination hr'
    have hz_base : z.1 ∈ Set.range (algebraMap k K₂) := by
      by_contra hnot
      exact k2AlgHom_no_eigenvalue_of_not_base hdeg hnot r hdet0
    obtain ⟨c0, hc0⟩ := hz_base
    have hsc : (y⁻¹ * M * y).val = Matrix.scalar (Fin 2) c0 := by
      rw [← congrArg Units.val hz]
      change k2AlgHom v₀ K₂ hdeg z.1 = _
      rw [← hc0, (k2AlgHom v₀ K₂ hdeg).commutes, Matrix.algebraMap_eq_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
    have hc0_ne : c0 ≠ 0 := fun h0 => by
      have h0' : (y⁻¹ * M * y).val = 0 := by
        rw [hsc, h0]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
      exact (y⁻¹ * M * y).det.ne_zero
        (by rw [Matrix.GeneralLinearGroup.val_det_apply, h0', Matrix.det_zero])
    apply hnon
    refine ⟨Units.mk0 c0 hc0_ne, Units.ext ?_⟩
    have hconj_back : M.val = y.val * (y⁻¹ * M * y).val * (y⁻¹).val := by
      calc M.val = (y * (y⁻¹ * M * y) * y⁻¹).val := by congr 1; group
        _ = _ := by rw [Units.val_mul, Units.val_mul]
    rw [hconj_back, hsc, mat2_conj_scalar']
    rfl
  dsimp only [k, H] at hnone
  have hsum0 : ∑ y : GL (Fin 2) (New.ResField v₀),
      (if h : y⁻¹ * M * y ∈ k2Subgroup v₀ K₂ hdeg
        then ((θ.comp (k2UnitsEquiv v₀ K₂ hdeg).symm.toMonoidHom) ⟨y⁻¹ * M * y, h⟩ : ℂ) else 0) = 0 :=
    Finset.sum_eq_zero fun y _ => by simp only [hnone y, ↓reduceDIte]
  rw [hsum0, mul_zero]

end Lib.HilbertGalois.LCO
