module

public import Lib.Weil.Unramified.HeckeGL
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM


variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section LocalFieldAndChar

omit [IsTotallyReal F] in
lemma v_varpi_zpow (v₀ : New.FinPlace F) (k : ℤ) :
    Valued.v ((New.uniformizer v₀ : New.LocField v₀) ^ k) = WithZero.exp (-k) := by
  rw [map_zpow₀, New.v_uniformizer, ← WithZero.exp_zsmul]; simp

omit [IsTotallyReal F] in
lemma v_lt_one_iff_le_exp_neg_one (v₀ : New.FinPlace F) {x : New.LocField v₀} :
    Valued.v x < 1 ↔ Valued.v x ≤ WithZero.exp (-1) := by
  by_cases hx : Valued.v x = 0
  · simp [hx]
  · rw [← WithZero.exp_log hx, ← WithZero.exp_zero, WithZero.exp_lt_exp, WithZero.exp_le_exp]
    omega

omit [IsTotallyReal F] in
lemma v_eq_one_of_v_sub_one_lt_one {v₀ : New.FinPlace F} {x : New.LocField v₀}
    (h : Valued.v (x - 1) < 1) : Valued.v x = 1 := by
  simpa [add_sub_cancel] using Valued.v.map_one_add_of_lt h

omit [IsTotallyReal F] in
lemma v_pow_sub_one_lt_one_unit {v₀ : New.FinPlace F} {x : New.LocField v₀}
    (hx : Valued.v x < 1) :
    ∃ u : (New.LocInt v₀)ˣ, (u : New.LocField v₀) = 1 + x := by
  have hv1 : Valued.v (1 + x) = 1 := Valued.v.map_one_add_of_lt hx
  have h1 : 1 + x ≠ 0 := Valued.v.ne_zero_iff.mp (hv1 ▸ one_ne_zero)
  have hv2 : Valued.v ((1 + x)⁻¹) = 1 := by rw [map_inv₀, hv1, inv_one]
  exact ⟨⟨⟨1 + x, New.mem_LocInt.mpr hv1.le⟩, ⟨(1 + x)⁻¹, New.mem_LocInt.mpr hv2.le⟩,
    Subtype.ext (mul_inv_cancel₀ h1), Subtype.ext (inv_mul_cancel₀ h1)⟩, rfl⟩

omit [IsTotallyReal F] in
lemma residue_eq_zero_iff_v_lt_one {v₀ : New.FinPlace F} (x : New.LocInt v₀) :
    IsLocalRing.residue (New.LocInt v₀) x = 0 ↔ Valued.v (x : New.LocField v₀) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hnot
    refine lt_of_le_of_ne (New.mem_LocInt.mp x.property) fun h1 ↦ hnot ?_
    have hx0 : (x : New.LocField v₀) ≠ 0 := Valued.v.ne_zero_iff.mp (h1 ▸ one_ne_zero)
    have hv_inv : Valued.v ((x : New.LocField v₀)⁻¹) ≤ 1 := by rw [map_inv₀, h1, inv_one]
    exact ⟨⟨x, ⟨(x : New.LocField v₀)⁻¹, New.mem_LocInt.mpr hv_inv⟩,
      Subtype.ext (mul_inv_cancel₀ hx0), Subtype.ext (inv_mul_cancel₀ hx0)⟩, rfl⟩
  · rintro hlt ⟨u, rfl⟩
    have hmul : Valued.v ((u : New.LocInt v₀) : New.LocField v₀) *
        Valued.v ((u.inv : New.LocInt v₀) : New.LocField v₀) = 1 := by
      rw [← map_mul]; change Valued.v (((u : New.LocInt v₀) * u.inv : New.LocInt v₀) : New.LocField v₀) = 1
      rw [u.val_inv]; simp
    have hlt' : Valued.v ((u : New.LocInt v₀) : New.LocField v₀) *
        Valued.v ((u.inv : New.LocInt v₀) : New.LocField v₀) < 1 :=
      calc Valued.v ((u : New.LocInt v₀) : New.LocField v₀) *
            Valued.v ((u.inv : New.LocInt v₀) : New.LocField v₀)
          ≤ Valued.v ((u : New.LocInt v₀) : New.LocField v₀) * 1 :=
            mul_le_mul_of_nonneg_left (New.mem_LocInt.mp u.inv.property) zero_le
        _ = Valued.v ((u : New.LocInt v₀) : New.LocField v₀) := mul_one _
        _ < 1 := hlt
    exact hlt'.ne hmul

omit [IsTotallyReal F] in
lemma exists_addChar_of_omega (v₀ : New.FinPlace F)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ) (hm : 1 ≤ m)
    (hω_nontriv : ∃ u : (New.LocInt v₀)ˣ,
      Valued.v ((u : New.LocField v₀) - 1) ≤ WithZero.exp (-(m : ℤ)) ∧ ω u ≠ 1)
    (hω_triv : ∀ u : (New.LocInt v₀)ˣ,
      Valued.v ((u : New.LocField v₀) - 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) → ω u = 1) :
    ∃ u : New.ResField v₀ →+ Additive ℂˣ,
      (∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
        (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
        (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux) ∧
      ∃ a₀ : New.ResField v₀, u a₀ ≠ 0 := by
  let ϖ : New.LocField v₀ := New.uniformizer v₀
  let toK : (New.LocInt v₀)ˣ →* (New.LocField v₀)ˣ :=
    Units.map (New.LocInt v₀).subtype.toMonoidHom
  have htoK (u : (New.LocInt v₀)ˣ) : (toK u : New.LocField v₀) = (u : New.LocField v₀) := rfl
  have hϖm_lt : ∀ x : New.LocInt v₀, Valued.v (ϖ ^ (m : ℤ) * (x : New.LocField v₀)) < 1 := by
    intro x
    rw [map_mul, v_varpi_zpow]
    calc WithZero.exp (-(m : ℤ)) * Valued.v (x : New.LocField v₀)
        ≤ WithZero.exp (-(m : ℤ)) * 1 :=
          mul_le_mul_of_nonneg_left (New.mem_LocInt.mp x.property) zero_le
      _ = WithZero.exp (-(m : ℤ)) := mul_one _
      _ < 1 := WithZero.exp_lt_one_iff.mpr (by omega)
  have hunit (x : New.LocInt v₀) : ∃ ux : (New.LocInt v₀)ˣ, (ux : New.LocField v₀) = 1 + ϖ ^ (m : ℤ) * x :=
    v_pow_sub_one_lt_one_unit (hϖm_lt x)
  choose liftU hliftU using hunit
  have hval_eq (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ) (hux : (ux : New.LocField v₀) = 1 + ϖ ^ (m : ℤ) * x) :
      ω ux = ω (liftU x) := by
    have heq : ux = liftU x := Units.ext (Subtype.ext (hux.trans (hliftU x).symm))
    rw [heq]
  have hmul (x y : New.LocInt v₀) : ω (liftU (x + y)) = ω (liftU x) * ω (liftU y) := by
    rw [← map_mul]
    have hdiff : Valued.v (((liftU (x + y) * (liftU x * liftU y)⁻¹ : (New.LocInt v₀)ˣ) :
        New.LocField v₀) - 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
      have hne : (toK (liftU x * liftU y) : New.LocField v₀) ≠ 0 := Units.ne_zero _
      have h_eq : ((liftU (x + y) * (liftU x * liftU y)⁻¹ : (New.LocInt v₀)ˣ) : New.LocField v₀) - 1 =
          ((toK (liftU (x + y)) : New.LocField v₀) - (toK (liftU x * liftU y) : New.LocField v₀)) *
            (toK (liftU x * liftU y) : New.LocField v₀)⁻¹ := by
        rw [← htoK, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
        field_simp [hne]
      have hv_lift (z : New.LocInt v₀) : Valued.v (toK (liftU z) : New.LocField v₀) = 1 :=
        v_eq_one_of_v_sub_one_lt_one (by rw [htoK, hliftU z, add_sub_cancel_left]; exact hϖm_lt z)
      rw [h_eq, map_mul, map_inv₀, show Valued.v (toK (liftU x * liftU y) : New.LocField v₀) = 1 by
        rw [map_mul, Units.val_mul, map_mul, hv_lift x, hv_lift y, mul_one], inv_one, mul_one]
      have hsub : (toK (liftU (x + y)) : New.LocField v₀) -
          (toK (liftU x * liftU y) : New.LocField v₀) =
          -(ϖ ^ (m : ℤ) * ϖ ^ (m : ℤ) * ((x : New.LocField v₀) * (y : New.LocField v₀))) := by
        rw [map_mul, Units.val_mul, htoK, htoK, htoK, hliftU (x + y), hliftU x, hliftU y]
        push_cast; ring
      rw [hsub, Valuation.map_neg, map_mul, map_mul, map_mul, v_varpi_zpow]
      calc WithZero.exp (-(m : ℤ)) * WithZero.exp (-(m : ℤ)) *
            (Valued.v (x : New.LocField v₀) * Valued.v (y : New.LocField v₀))
          ≤ WithZero.exp (-(m : ℤ)) * WithZero.exp (-(m : ℤ)) * (1 * 1) := by
            gcongr
            · exact New.mem_LocInt.mp x.property
            · exact New.mem_LocInt.mp y.property
        _ ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
            rw [mul_one, mul_one, ← WithZero.exp_add, WithZero.exp_le_exp]; omega
    have htr := hω_triv _ hdiff
    rw [map_mul, map_inv] at htr
    exact eq_of_mul_inv_eq_one htr
  have hker (x : New.LocInt v₀) (hx : IsLocalRing.residue (New.LocInt v₀) x = 0) :
      ω (liftU x) = 1 := by
    apply hω_triv
    rw [hliftU x, add_sub_cancel_left, map_mul, v_varpi_zpow]
    have hx_lt : Valued.v (x : New.LocField v₀) < 1 :=
      (residue_eq_zero_iff_v_lt_one x).mp hx
    have hx_le : Valued.v (x : New.LocField v₀) ≤ WithZero.exp (-1) :=
      (v_lt_one_iff_le_exp_neg_one v₀).mp hx_lt
    calc WithZero.exp (-(m : ℤ)) * Valued.v (x : New.LocField v₀)
        ≤ WithZero.exp (-(m : ℤ)) * WithZero.exp (-1) := by gcongr
      _ = WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
          rw [← WithZero.exp_add]; congr 1; omega
  let f : New.LocInt v₀ →+ Additive ℂˣ :=
    { toFun x := Additive.ofMul (ω (liftU x))
      map_zero' := by
        have h1 : liftU 0 = 1 := Units.ext (Subtype.ext (by simpa using hliftU 0))
        simp [h1]
      map_add' x y := by simp [hmul x y] }
  let u : New.ResField v₀ →+ Additive ℂˣ :=
    QuotientAddGroup.lift (IsLocalRing.maximalIdeal (New.LocInt v₀)).toAddSubgroup f
      (fun x hx ↦ by
        change f x = 0
        have hk := hker x ((IsLocalRing.residue_eq_zero_iff x).mpr hx)
        simp [f, hk])
  have hu_apply (x : New.LocInt v₀) : u (IsLocalRing.residue (New.LocInt v₀) x) = f x := rfl
  refine ⟨u, fun x ux hux ↦ ?_, ?_⟩
  · rw [hu_apply, hval_eq x ux hux]; rfl
  · obtain ⟨u₀, hu₀_val, hu₀_ne⟩ := hω_nontriv
    have hx_mem : ((u₀ : New.LocField v₀) - 1) / ϖ ^ (m : ℤ) ∈ New.LocInt v₀ := by
      rw [New.mem_LocInt, map_div₀, v_varpi_zpow, div_le_one₀ WithZero.exp_pos]
      exact hu₀_val
    let x₀ : New.LocInt v₀ := ⟨((u₀ : New.LocField v₀) - 1) / ϖ ^ (m : ℤ), hx_mem⟩
    have hux₀ : (u₀ : New.LocField v₀) = 1 + ϖ ^ (m : ℤ) * x₀ := by
      have hϖm : ϖ ^ (m : ℤ) ≠ 0 := zpow_ne_zero _ (Units.ne_zero _)
      change (u₀ : New.LocField v₀) = 1 + ϖ ^ (m : ℤ) * (((u₀ : New.LocField v₀) - 1) / ϖ ^ (m : ℤ))
      field_simp [hϖm]; ring
    refine ⟨IsLocalRing.residue (New.LocInt v₀) x₀, ?_⟩
    intro heq
    have h1 := congrArg Additive.toMul heq
    rw [hu_apply] at h1
    change ω (liftU x₀) = 1 at h1
    rw [← hval_eq x₀ u₀ hux₀] at h1
    exact hu₀_ne h1

omit [IsTotallyReal F] in
lemma sum_addChar_mul_eq_zero (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)]
    (u : New.ResField v₀ →+ Additive ℂˣ) (hu : ∃ a₀ : New.ResField v₀, u a₀ ≠ 0)
    {a : New.ResField v₀} (ha : a ≠ 0) :
    ∑ x : New.ResField v₀, ((u (a * x)).toMul : ℂ) = 0 := by
  obtain ⟨a₀, ha₀⟩ := hu
  let t : New.ResField v₀ := a₀ / a
  have hat : a * t = a₀ := mul_div_cancel₀ a₀ ha
  have hc : ((u (a * t)).toMul : ℂ) ≠ 1 := by
    rw [hat]
    intro h
    exact ha₀ (Additive.toMul.injective (Units.ext h))
  have hshift : ((u (a * t)).toMul : ℂ) * ∑ x : New.ResField v₀, ((u (a * x)).toMul : ℂ) =
      ∑ x : New.ResField v₀, ((u (a * x)).toMul : ℂ) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft t) _ _ fun x ↦ ?_
    simp [Equiv.addLeft, mul_add, map_add, toMul_add]
  exact mul_left_cancel₀ (sub_ne_zero.mpr hc) (by linear_combination hshift)

omit [IsTotallyReal F] in
lemma sum_addChar_erase_zero (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)]
    (u : New.ResField v₀ →+ Additive ℂˣ) (hu : ∃ a₀ : New.ResField v₀, u a₀ ≠ 0)
    {a : New.ResField v₀} (ha : a ≠ 0) :
    ∑ x ∈ Finset.univ.erase (0 : New.ResField v₀), ((u (a * x)).toMul : ℂ) = -1 := by
  have hsum := sum_addChar_mul_eq_zero v₀ u hu ha
  rw [← Finset.add_sum_erase Finset.univ (fun x : New.ResField v₀ ↦ ((u (a * x)).toMul : ℂ))
    (Finset.mem_univ 0)] at hsum
  simp only [mul_zero, map_zero, toMul_zero, Units.val_one] at hsum
  linear_combination hsum

omit [IsTotallyReal F] in
lemma exists_c0_irred_quad (v₀ : New.FinPlace F) :
    ∃ c₀ : New.ResField v₀,
      (∀ x : New.ResField v₀, x ^ 2 - x + c₀ ≠ 0) ∧
      (∀ x y : New.ResField v₀, ¬ (x = 0 ∧ y = 0) → y ^ 2 - x * y + c₀ * x ^ 2 ≠ 0) ∧
      Irreducible (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C c₀ :
        Polynomial (New.ResField v₀)) := by
  let k := New.ResField v₀
  let f : k → k := fun x ↦ x - x ^ 2
  have hnot_inj : ¬ Function.Injective f := fun hinj ↦
    zero_ne_one (hinj (by simp [f] : f 0 = f 1))
  have hnot_surj : ¬ Function.Surjective f :=
    mt (Finite.injective_iff_surjective.mpr) hnot_inj
  obtain ⟨c₀, hc₀⟩ := not_forall.mp hnot_surj
  have hc₀' : ∀ x : k, f x ≠ c₀ := not_exists.mp hc₀
  have hno_root : ∀ x : k, x ^ 2 - x + c₀ ≠ 0 := fun x hx ↦
    hc₀' x (by dsimp [f]; linear_combination -hx)
  have hhom : ∀ x y : k, ¬ (x = 0 ∧ y = 0) → y ^ 2 - x * y + c₀ * x ^ 2 ≠ 0 := by
    intro x y hxy heq
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := by simpa using heq
      exact hxy ⟨rfl, hy⟩
    · apply hno_root (y / x)
      field_simp [hx]
      linear_combination heq
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C c₀ : Polynomial k) := by
    let P : Polynomial k := Polynomial.X ^ 2 - Polynomial.X + Polynomial.C c₀
    have hP_deg : P.natDegree = 2 := by
      have h1 : (Polynomial.X - Polynomial.C c₀ : Polynomial k).natDegree < 2 := by
        calc (Polynomial.X - Polynomial.C c₀ : Polynomial k).natDegree
            ≤ max (Polynomial.X : Polynomial k).natDegree (Polynomial.C c₀).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ ≤ max 1 0 := max_le_max Polynomial.natDegree_X_le (by simp)
          _ < 2 := by decide
      rw [show P = Polynomial.X ^ 2 - (Polynomial.X - Polynomial.C c₀) by ring,
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp)]
      simp
    have hP_monic : P.Monic := by
      have h1 : (Polynomial.X - Polynomial.C c₀ : Polynomial k).degree < (Polynomial.X ^ 2 : Polynomial k).degree := by
        calc (Polynomial.X - Polynomial.C c₀ : Polynomial k).degree
            ≤ max (Polynomial.X : Polynomial k).degree (Polynomial.C c₀).degree :=
              Polynomial.degree_sub_le _ _
          _ ≤ max 1 0 := max_le_max Polynomial.degree_X_le Polynomial.degree_C_le
          _ < 2 := by decide
          _ = (Polynomial.X ^ 2 : Polynomial k).degree := by simp
      rw [show P = Polynomial.X ^ 2 - (Polynomial.X - Polynomial.C c₀) by ring]
      exact (Polynomial.monic_X_pow 2).sub_of_left h1
    rw [irreducible_iff]
    refine ⟨fun hu ↦ by have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [hP_deg] at h0; omega,
      fun p q hpq ↦ ?_⟩
    change P = p * q at hpq
    have hp0 : p ≠ 0 := fun h ↦ hP_monic.ne_zero (by rw [hpq, h, zero_mul])
    have hq0 : q ≠ 0 := fun h ↦ hP_monic.ne_zero (by rw [hpq, h, mul_zero])
    have hdeg : p.natDegree + q.natDegree = 2 := by
      rw [← hP_deg, hpq, Polynomial.natDegree_mul hp0 hq0]
    by_cases hpd : p.natDegree = 0
    · left; rw [Polynomial.eq_C_of_natDegree_eq_zero hpd] at hp0 ⊢
      exact Polynomial.isUnit_C.mpr (Ne.isUnit fun h0 ↦ hp0 (by simp [h0]))
    · by_cases hqd : q.natDegree = 0
      · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hqd] at hq0 ⊢
        exact Polynomial.isUnit_C.mpr (Ne.isUnit fun h0 ↦ hq0 (by simp [h0]))
      · have hpd1 : p.natDegree = 1 := by omega
        have hc1 : p.coeff 1 ≠ 0 := fun h0 ↦
          hp0 (Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, hpd1]; exact h0))
        have hpr : p.IsRoot (-p.coeff 0 / p.coeff 1) := by
          rw [Polynomial.IsRoot, Polynomial.eq_X_add_C_of_natDegree_le_one hpd1.le]
          simp; field_simp [hc1]; ring
        have hPr : P.IsRoot (-p.coeff 0 / p.coeff 1) := by
          rw [hpq, Polynomial.IsRoot, Polynomial.eval_mul, hpr.eq_zero, zero_mul]
        simp only [P, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hPr
        exact absurd hPr (hno_root _)
  exact ⟨c₀, hno_root, hhom, hirr⟩

end LocalFieldAndChar

section GL2DepthMTestFn

omit [IsTotallyReal F] in
lemma mem_localIntGL_iff (v₀ : New.FinPlace F) (g : GL (Fin 2) (New.LocField v₀)) :
    g ∈ New.localIntGL (Fin 2) v₀ ↔
      (∀ i j : Fin 2, Valued.v (g.val i j) ≤ 1) ∧ (∀ i j : Fin 2, Valued.v (g.inv i j) ≤ 1) := by
  constructor
  · rintro ⟨M, rfl⟩
    exact ⟨fun i j ↦ New.mem_LocInt.mp (M.1 i j).property,
      fun i j ↦ New.mem_LocInt.mp (M.inv i j).property⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨Matrix.of fun i j ↦ ⟨g.val i j, New.mem_LocInt.mpr (h1 i j)⟩,
      Matrix.of fun i j ↦ ⟨g.inv i j, New.mem_LocInt.mpr (h2 i j)⟩,
      Matrix.ext fun i j ↦ Subtype.ext (by
        have hij := congrFun (congrFun g.val_inv i) j
        change ∑ k, g.val i k * g.inv k j = ((1 : Matrix (Fin 2) (Fin 2) (New.LocInt v₀)) i j : New.LocField v₀)
        rw [← Matrix.mul_apply]; exact hij.trans (by by_cases h : i = j <;> simp [Matrix.one_apply, h])),
      Matrix.ext fun i j ↦ Subtype.ext (by
        have hij := congrFun (congrFun g.inv_val i) j
        change ∑ k, g.inv i k * g.val k j = ((1 : Matrix (Fin 2) (Fin 2) (New.LocInt v₀)) i j : New.LocField v₀)
        rw [← Matrix.mul_apply]; exact hij.trans (by by_cases h : i = j <;> simp [Matrix.one_apply, h]))⟩, ?_⟩
    ext i j; rfl

def locIntToFieldHom (v₀ : New.FinPlace F) :
    (New.LocInt v₀)ˣ →* (New.LocField v₀)ˣ :=
  Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom

def scalarIntGL (v₀ : New.FinPlace F) :
    (New.LocInt v₀)ˣ →* GL (Fin 2) (New.LocField v₀) :=
  (Matrix.GeneralLinearGroup.scalar (Fin 2)).comp (locIntToFieldHom v₀)

def Z_int_GL2 (v₀ : New.FinPlace F) : Subgroup (GL (Fin 2) (New.LocField v₀)) :=
  (scalarIntGL v₀).range

def H_GL2 (v₀ : New.FinPlace F) (m : ℕ) : Subgroup (GL (Fin 2) (New.LocField v₀)) :=
  Z_int_GL2 v₀ ⊔ New.localCongruence (Fin 2) v₀ (m - 1)

omit [IsTotallyReal F] in
lemma scalarIntGL_mem_center (v₀ : New.FinPlace F) (z : (New.LocInt v₀)ˣ)
    (g : GL (Fin 2) (New.LocField v₀)) :
    scalarIntGL v₀ z * g = g * scalarIntGL v₀ z := by
  ext i j
  simp [scalarIntGL, locIntToFieldHom, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]

omit [IsTotallyReal F] in
lemma scalarIntGL_mem_localIntGL (v₀ : New.FinPlace F) (z : (New.LocInt v₀)ˣ) :
    scalarIntGL v₀ z ∈ New.localIntGL (Fin 2) v₀ := by
  rw [mem_localIntGL_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · by_cases h : i = j <;> simp [scalarIntGL, locIntToFieldHom, Matrix.GeneralLinearGroup.coe_scalar,
      h, New.mem_LocInt.mp z.1.property]
  · have hinv : (scalarIntGL v₀ z).inv = diagonal (fun _ ↦ ((z⁻¹ : (New.LocInt v₀)ˣ) : New.LocField v₀)) := by
      change (scalarIntGL v₀ z)⁻¹.val = _; rw [← map_inv]; rfl
    rw [hinv]
    by_cases h : i = j <;> simp [h]
    exact New.mem_LocInt.mp z⁻¹.1.property

omit [IsTotallyReal F] in
lemma H_GL2_le_localIntGL (v₀ : New.FinPlace F) (m : ℕ) :
    H_GL2 v₀ m ≤ New.localIntGL (Fin 2) v₀ := by
  refine sup_le ?_ (fun g hg ↦ hg.1)
  rintro _ ⟨z, rfl⟩
  exact scalarIntGL_mem_localIntGL v₀ z

omit [IsTotallyReal F] in
lemma mem_H_GL2_iff (v₀ : New.FinPlace F) (m : ℕ) (g : GL (Fin 2) (New.LocField v₀)) :
    g ∈ H_GL2 v₀ m ↔ ∃ (z : (New.LocInt v₀)ˣ) (k : New.localCongruence (Fin 2) v₀ (m - 1)),
      g = scalarIntGL v₀ z * k.1 := by
  constructor
  · intro hg
    let S : Subgroup (GL (Fin 2) (New.LocField v₀)) :=
      { carrier := {x | ∃ (z : (New.LocInt v₀)ˣ) (k : New.localCongruence (Fin 2) v₀ (m - 1)),
          x = scalarIntGL v₀ z * k.1}
        one_mem' := ⟨1, 1, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨z₁, k₁, rfl⟩ ⟨z₂, k₂, rfl⟩
          refine ⟨z₁ * z₂, k₁ * k₂, ?_⟩
          rw [map_mul, Subgroup.coe_mul]
          calc scalarIntGL v₀ z₁ * k₁.1 * (scalarIntGL v₀ z₂ * k₂.1)
              = scalarIntGL v₀ z₁ * (k₁.1 * scalarIntGL v₀ z₂) * k₂.1 := by simp only [mul_assoc]
            _ = scalarIntGL v₀ z₁ * (scalarIntGL v₀ z₂ * k₁.1) * k₂.1 := by
                rw [(scalarIntGL_mem_center v₀ z₂ k₁.1).symm]
            _ = scalarIntGL v₀ z₁ * scalarIntGL v₀ z₂ * (k₁.1 * k₂.1) := by simp only [mul_assoc]
        inv_mem' := by
          rintro _ ⟨z, k, rfl⟩
          refine ⟨z⁻¹, k⁻¹, ?_⟩
          rw [_root_.mul_inv_rev, map_inv, Subgroup.coe_inv, ← map_inv,
            (scalarIntGL_mem_center v₀ z⁻¹ _).symm] }
    have hle : H_GL2 v₀ m ≤ S := sup_le (by rintro _ ⟨z, rfl⟩; exact ⟨z, 1, by simp⟩)
      (fun k hk ↦ ⟨1, ⟨k, hk⟩, by simp⟩)
    exact hle hg
  · rintro ⟨z, k, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨z, rfl⟩) (Subgroup.mem_sup_right k.2)

end GL2DepthMTestFn

end Lib.HilbertGalois.LDM
