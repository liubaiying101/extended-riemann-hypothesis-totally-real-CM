module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramSubfield
public import Mathlib.Geometry.Manifold.VectorField.Pullback
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Tactic.Lemma

/-!
# Symmetric Product and `K_m(j)` Descent for `LOneK` (`g = 1`)

Proves:
1. `poly_map_mem_subfield_of_aeval_j_mem`: a polynomial `pℂ : ℂ[X]` whose evaluation at `j`
   lies in `K(j)` must have coefficients in `K`.
2. `symmetric_product_poly_mem_levelOne_km`: for any `x : LOneK N m hmN` whose `q_N`-expansion
   has coefficients in `K_m = ℚ(ζ_m)`, the monic polynomial `∏_{g ∈ SL₂(ℤ/Nℤ)} (T - g • x)`
   has coefficients pulled back from `coeffSubfield cuspDatumInfty K_m` on `X(1)`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup MulOpposite NumberField
  Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface UpperHalfPlane
open scoped IntermediateField Matrix MatrixGroups ModularForm Polynomial

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section SymProdDescent

theorem poly_map_mem_subfield_of_aeval_j_mem (K : Subfield ℂ) (pℂ : ℂ[X]) (p q : K[X])
    (hq : q ≠ 0)
    (heq : Polynomial.aeval ModularGroup.jMeromorphicFunction pℂ =
      Polynomial.aeval ModularGroup.jMeromorphicFunction (p.map K.subtype) /
        Polynomial.aeval ModularGroup.jMeromorphicFunction (q.map K.subtype)) :
    ∃ r : K[X], r.map K.subtype = pℂ := by
  have hq0 : Polynomial.aeval ModularGroup.jMeromorphicFunction (q.map K.subtype) ≠ 0 :=
    ModularGroup.aeval_jMeromorphicFunction_ne_zero
      ((Polynomial.map_ne_zero_iff K.subtype_injective).mpr hq)
  have hmul : Polynomial.aeval ModularGroup.jMeromorphicFunction
      (pℂ * q.map K.subtype - p.map K.subtype) = 0 := by
    rw [map_sub, map_mul, heq, div_mul_cancel₀ _ hq0, sub_self]
  have hpoly : pℂ * q.map K.subtype = p.map K.subtype := by
    by_contra hne
    exact ModularGroup.transcendental_jMeromorphicFunction
      ⟨pℂ * q.map K.subtype - p.map K.subtype, sub_ne_zero.mpr hne, hmul⟩
  let lc : K := q.leadingCoeff
  have hlc : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  let q_mon : K[X] := Polynomial.C lc⁻¹ * q
  have hq_mon : q_mon.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc]
  have hdvdC : q_mon.map K.subtype ∣ p.map K.subtype := by
    refine ⟨pℂ * Polynomial.C (K.subtype lc), ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_C]
    calc Polynomial.map K.subtype p
        = (Polynomial.C (K.subtype lc⁻¹) * Polynomial.C (K.subtype lc)) *
            (pℂ * Polynomial.map K.subtype q) := by
          rw [← Polynomial.C_mul, ← map_mul, inv_mul_cancel₀ hlc, map_one, Polynomial.C_1,
            one_mul, hpoly]
      _ = Polynomial.C (K.subtype lc⁻¹) * Polynomial.map K.subtype q *
            (pℂ * Polynomial.C (K.subtype lc)) := by ring
  have hmodC : (p.map K.subtype) %ₘ (q_mon.map K.subtype) = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (hq_mon.map K.subtype)).mpr hdvdC
  have hmodK : p %ₘ q_mon = 0 := by
    apply Polynomial.map_injective K.subtype K.subtype_injective
    rw [Polynomial.map_modByMonic K.subtype hq_mon, hmodC, Polynomial.map_zero]
  have hp_eq : p = q_mon * (p /ₘ q_mon) := by
    have h := Polynomial.modByMonic_add_div p q_mon
    rw [hmodK, zero_add] at h
    exact h.symm
  let r : K[X] := Polynomial.C lc⁻¹ * (p /ₘ q_mon)
  refine ⟨r, ?_⟩
  have hmul_eq : r.map K.subtype * q.map K.subtype = pℂ * q.map K.subtype := by
    rw [← Polynomial.map_mul, show r * q = p by
        dsimp only [r]; conv_rhs => rw [hp_eq]
        dsimp only [q_mon]; ring,
      hpoly]
  exact mul_right_cancel₀ ((Polynomial.map_ne_zero_iff K.subtype_injective).mpr hq) hmul_eq

private lemma exists_unit_zmod_apply_stdAddChar_one (N : ℕ) [NeZero N] (σ : ℂ ≃+* ℂ) :
    ∃ d : (ZMod N)ˣ, σ (ZMod.stdAddChar (1 : ZMod N)) = ZMod.stdAddChar (d : ZMod N) := by
  by_cases hN1 : N = 1
  · subst hN1
    refine ⟨1, ?_⟩
    have h0 : (1 : ZMod 1) = 0 := Subsingleton.elim _ _
    simp [h0]
  have hN_gt : 1 < N := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne N, hN1⟩
  let ζ := ZMod.stdAddChar (1 : ZMod N)
  have hζ := ZMod.isPrimitiveRoot_stdAddChar_one N
  have hσζ : IsPrimitiveRoot (σ ζ) N := hζ.map_of_injective σ.injective
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hσζ.pow_eq_one
  obtain ⟨j, -, hj⟩ := hσζ.eq_pow_of_pow_eq_one hζ.pow_eq_one
  have hij_pow : ζ ^ (i * j) = ζ := by rw [pow_mul, hi, hj]
  have hij_pos : 0 < i * j := by
    by_contra h0
    have h0' : i * j = 0 := by omega
    rw [h0', pow_zero] at hij_pow
    exact hN_gt.ne' (Nat.eq_one_of_dvd_one (hζ.dvd_of_pow_eq_one 1 (by simpa using hij_pow.symm)))
  have hdvd : N ∣ i * j - 1 := by
    refine hζ.dvd_of_pow_eq_one (i * j - 1) ?_
    have hmul : ζ ^ (i * j - 1) * ζ = 1 * ζ := by
      rw [← pow_succ, Nat.sub_add_cancel hij_pos, hij_pow, one_mul]
    exact mul_right_cancel₀ (hζ.ne_zero (NeZero.ne N)) hmul
  have hij_zmod : (i : ZMod N) * (j : ZMod N) = 1 := by
    rw [← Nat.cast_mul, ← sub_eq_zero, ← Nat.cast_one, ← Nat.cast_sub hij_pos,
      ZMod.natCast_eq_zero_iff]
    exact hdvd
  let d : (ZMod N)ˣ := ⟨(i : ZMod N), (j : ZMod N), hij_zmod, mul_comm (i : ZMod N) _ ▸ hij_zmod⟩
  refine ⟨d, ?_⟩
  change σ ζ = ZMod.stdAddChar (i : ZMod N)
  rw [← hi, ← mul_one (i : ZMod N), ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

private def conjDiagSL (N : ℕ) [NeZero N] (d : (ZMod N)ˣ) (g : SL(2, ZMod N)) :
    SL(2, ZMod N) :=
  ⟨Matrix.diagonal ![1, (d⁻¹ : (ZMod N)ˣ).1] * (g : Matrix (Fin 2) (Fin 2) (ZMod N)) *
      Matrix.diagonal ![1, d.1], by
    simp [Matrix.det_mul, Matrix.det_diagonal, g.det_coe]⟩

private lemma conjDiagSL_mul_diag (N : ℕ) [NeZero N] (d : (ZMod N)ˣ) (g : SL(2, ZMod N)) :
    (g : Matrix (Fin 2) (Fin 2) (ZMod N)) * Matrix.diagonal ![1, d.1] =
      Matrix.diagonal ![1, d.1] * (conjDiagSL N d g : Matrix (Fin 2) (Fin 2) (ZMod N)) := by
  have hdd : Matrix.diagonal ![1, d.1] * Matrix.diagonal ![1, (d⁻¹ : (ZMod N)ˣ).1] =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  change _ = Matrix.diagonal ![1, d.1] * (Matrix.diagonal ![1, (d⁻¹ : (ZMod N)ˣ).1] * _ * _)
  rw [← Matrix.mul_assoc (Matrix.diagonal ![1, d.1]), ← Matrix.mul_assoc (Matrix.diagonal ![1, d.1]),
    hdd, Matrix.one_mul]

private def conjDiagSLEquiv (N : ℕ) [NeZero N] (d : (ZMod N)ˣ) :
    SL(2, ZMod N) ≃ SL(2, ZMod N) where
  toFun := conjDiagSL N d
  invFun := conjDiagSL N d⁻¹
  left_inv g := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [conjDiagSL, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]
  right_inv g := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [conjDiagSL, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]

theorem symmetric_product_poly_mem_levelOne_km {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (x : LOneK N m hmN)
    (hx_km : (x.1 : MeromorphicFunction _) ∈
      coeffSubfield (cuspDatumInftyGamma N) (Subfield.closure {z : ℂ | z ^ m = 1})) :
    let P : Polynomial (MeromorphicFunction
        ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient) :=
      ∏ g : SL(2, ZMod N),
        (Polynomial.X - Polynomial.C (unop (modularFunctionActionZMod N g) x.1.1))
    P.Monic ∧ P.eval x.1.1 = 0 ∧
      ∀ k : ℕ, ∃ G : MeromorphicFunction psl2zToPSL2R.range.CompactifiedQuotient,
        Subgroup.compactifiedQuotientComap
          (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R G = P.coeff k ∧
          G ∈ coeffSubfield ModularGroup.cuspDatumInfty (Subfield.closure {z : ℂ | z ^ m = 1}) := by
  classical
  let Km := Subfield.closure {z : ℂ | z ^ m = 1}
  let F := MeromorphicFunction
    ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient
  let P : Polynomial F :=
    ∏ g : SL(2, ZMod N),
      (Polynomial.X - Polynomial.C (unop (modularFunctionActionZMod N g) x.1.1))
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · exact Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  · rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : SL(2, ZMod N))) ?_
    simp
  · have hfix_g : ∀ g₀ : SL(2, ZMod N),
        unop (modularFunctionActionZMod N g₀) (P.coeff k) = P.coeff k := by
      intro g₀
      let φ := (unop (modularFunctionActionZMod N g₀)).toRingHom
      have hmap : P.map φ = P := by
        dsimp only [P]
        rw [Polynomial.map_prod]
        refine Finset.prod_equiv (Equiv.mulRight g₀) (fun _ ↦ by simp) fun g _ ↦ ?_
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        congr 2
        change unop (modularFunctionActionZMod N g₀)
            (unop (modularFunctionActionZMod N g) x.1.1) =
          unop (modularFunctionActionZMod N (g * g₀)) x.1.1
        rw [map_mul, unop_mul, AlgEquiv.mul_apply]
      have hc := congrArg (fun Q : Polynomial F ↦ Q.coeff k) hmap
      rwa [Polynomial.coeff_map] at hc
    obtain ⟨G, hG⟩ := forall_unop_modularFunctionActionZMod_apply_eq_iff.mp hfix_g
    refine ⟨G, hG, ?_⟩
    rw [← Subgroup.CompactifiedQuotient.compactifiedQuotientComap_mem_coeffSubfield_iff
      (D := cuspDatumInftyGamma N) (E := ModularGroup.cuspDatumInfty)
      (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
      (by simp [cuspDatumInftyGamma_scaling, ModularGroup.cuspDatumInfty_scaling]), hG]
    rw [mem_coeffSubfield_iff_forall_modularFunctionCoeffAction_eq]
    intro σ
    obtain ⟨d, hd⟩ := exists_unit_zmod_apply_stdAddChar_one N σ.toRingEquiv
    let ψ := (modularFunctionCoeffAction N σ.toRingEquiv).toRingHom
    have hmap : P.map ψ = P := by
      dsimp only [P]
      rw [Polynomial.map_prod]
      refine Finset.prod_equiv (conjDiagSLEquiv N d) (fun _ ↦ by simp) fun g _ ↦ ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      congr 2
      change modularFunctionCoeffAction N σ.toRingEquiv
          (unop (modularFunctionActionZMod N g) x.1.1) =
        unop (modularFunctionActionZMod N (conjDiagSL N d g)) x.1.1
      rw [modularFunctionCoeffAction_unop_modularFunctionActionZMod hd (conjDiagSL_mul_diag N d g),
        modularFunctionCoeffAction_eq_self_of_mem_coeffSubfield (fun c hc ↦ σ.commutes ⟨c, hc⟩)
          hx_km]
    have hc := congrArg (fun Q : Polynomial F ↦ Q.coeff k) hmap
    rwa [Polynomial.coeff_map] at hc

end SymProdDescent

end Lib.HilbertModularForms.Silliman.DegreeOne
