module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GeneralLinear

/-!
# Arithmetic Modular Function Subfield `LOneK` and `G`-Action (`g = 1`)

For level `N = p^e * m` with `m ∣ N`, defines:
1. `HOneKSubgroup N m hmN ≤ GL(2, ℤ/Nℤ)`: upper-triangular matrices with `(0, 0) = 1` and
   `det ≡ 1 (mod m)`.
2. `LOneK N m hmN`: the fixed subfield of `modularFunctionField N` under `HOneKSubgroup N m hmN`.
3. `gActionLOneK hmN a`: the action of `G := (ZMod N)ˣ` on `LOneK N m hmN` via
   `diagSL N a = diag(a⁻¹, a)`, fixing `ℚ(ζ_m)(j)` and trivial on `-1`.
-/

@[expose] public section

noncomputable section

open CongruenceSubgroup Matrix.SpecialLinearGroup MulOpposite Subgroup.CompactifiedQuotient TauCeti
open scoped Matrix MatrixGroups

namespace Lib.HilbertModularForms.Silliman.DegreeOne

/-- Subgroup `H₁(N, m) := { γ ∈ GL₂(ℤ/Nℤ) | γ 1 0 = 0 ∧ γ 0 0 = 1 ∧ (det γ mod m) = 1 }`. -/
def HOneKSubgroup (N m : ℕ) [NeZero N] [NeZero m] (hmN : m ∣ N) :
    Subgroup (GL (Fin 2) (ZMod N)) where
  carrier := {γ | γ 1 0 = 0 ∧ γ 0 0 = 1 ∧
    Units.map (ZMod.castHom hmN (ZMod m)).toMonoidHom (Matrix.GeneralLinearGroup.det γ) = 1}
  one_mem' := ⟨rfl, rfl, by simp⟩
  mul_mem' := by
    rintro γ δ ⟨hγ10, hγ00, hγd⟩ ⟨hδ10, hδ00, hδd⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hγ10, zero_mul, hδ10,
        mul_zero, add_zero]
    · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hγ00, hδ00, mul_one,
        hδ10, mul_zero, add_zero]
    · simp only [map_mul, hγd, hδd, one_mul]
  inv_mem' := by
    rintro γ ⟨hγ10, hγ00, hγd⟩
    have hmul : (γ⁻¹ : GL (Fin 2) (ZMod N)) * γ = 1 := inv_mul_cancel γ
    have e10 := congrArg (fun M : GL (Fin 2) (ZMod N) ↦ M 1 0) hmul
    have e00 := congrArg (fun M : GL (Fin 2) (ZMod N) ↦ M 0 0) hmul
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hγ10, hγ00, mul_one,
      mul_zero, add_zero, Units.val_one, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      Matrix.one_apply_eq] at e10 e00
    exact ⟨e10, e00, by simp only [map_inv, hγd, inv_one]⟩

/-- Diagonal `SL₂(ℤ/Nℤ)` element `diag(a⁻¹, a)` for `a : (ZMod N)ˣ`. -/
def diagSL (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) : SL(2, ZMod N) :=
  ⟨Matrix.diagonal ![(a⁻¹ : (ZMod N)ˣ).1, a.1], by
    simp only [Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ← Units.val_mul, inv_mul_cancel,
      Units.val_one]⟩

@[simp]
theorem diagSL_apply (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) (i j : Fin 2) :
    diagSL N a i j = Matrix.diagonal ![(a⁻¹ : (ZMod N)ˣ).1, a.1] i j := rfl

@[simp]
theorem diagSL_mul (N : ℕ) [NeZero N] (a b : (ZMod N)ˣ) :
    diagSL N (a * b) = diagSL N a * diagSL N b := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [diagSL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

@[simp]
theorem diagSL_one (N : ℕ) [NeZero N] : diagSL N 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagSL]

@[simp]
theorem diagSL_neg_one (N : ℕ) [NeZero N] : diagSL N (-1) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagSL]

theorem diagSL_normalizes_hOneKSubgroup {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (a : (ZMod N)ˣ) {γ : GL (Fin 2) (ZMod N)} (hγ : γ ∈ HOneKSubgroup N m hmN) :
    (diagSL N a : GL (Fin 2) (ZMod N)) * γ * (diagSL N a : GL (Fin 2) (ZMod N))⁻¹ ∈
      HOneKSubgroup N m hmN := by
  rcases hγ with ⟨h10, h00, hd⟩
  have ha_inv : ((diagSL N a : GL (Fin 2) (ZMod N))⁻¹ : GL (Fin 2) (ZMod N)) =
      (diagSL N a⁻¹ : GL (Fin 2) (ZMod N)) := by
    symm
    exact eq_inv_of_mul_eq_one_left (by
      rw [← map_mul, ← diagSL_mul, inv_mul_cancel, diagSL_one, map_one])
  refine ⟨?_, ?_, ?_⟩
  · rw [ha_inv]
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_GL_coe_matrix, diagSL_apply, Matrix.diagonal_apply]
    simp [h10]
  · rw [ha_inv]
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_GL_coe_matrix, diagSL_apply, Matrix.diagonal_apply]
    simp [h00]
  · simp only [map_mul, map_inv, Matrix.SpecialLinearGroup.coeToGL_det, one_mul,
      inv_one, mul_one, hd]

/-- The modular function subfield `LOneK N m` fixed by `HOneKSubgroup N m hmN`. -/
def LOneK (N m : ℕ) [NeZero N] [NeZero m] (hmN : m ∣ N) :
    Subfield (modularFunctionField N) where
  carrier := {F | ∀ γ ∈ HOneKSubgroup N m hmN, unop (modularFunctionFieldGLAction N γ) F = F}
  one_mem' γ _ := map_one _
  mul_mem' {x y} hx hy γ hγ := by rw [map_mul, hx γ hγ, hy γ hγ]
  zero_mem' γ _ := map_zero _
  add_mem' {x y} hx hy γ hγ := by rw [map_add, hx γ hγ, hy γ hγ]
  neg_mem' {x} hx γ hγ := by rw [map_neg, hx γ hγ]
  inv_mem' {x} hx γ hγ := by rw [map_inv₀, hx γ hγ]

theorem cyclotomicConjugate_eq_self_of_dvd {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    {d : (ZMod N)ˣ} (hd : Units.map (ZMod.castHom hmN (ZMod m)).toMonoidHom d = 1)
    {z : ℂ} (hz : z ^ m = 1) :
    ((d.cyclotomicConjugate ⟨z, Subfield.subset_closure (by
      obtain ⟨k, rfl⟩ := hmN
      change z ^ (m * k) = 1
      rw [pow_mul, hz, one_pow])⟩) : ℂ) = z := by
  by_cases hN1 : N = 1
  · subst hN1
    have hm1 : m = 1 := Nat.eq_one_of_dvd_one hmN
    subst hm1
    have hz1 : z = 1 := by simpa using hz
    subst hz1
    exact congrArg Subtype.val (map_one d.cyclotomicConjugate)
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr hN1
  obtain ⟨σ, hσ⟩ := d.exists_ringEquiv_apply_stdAddChar_one
  rw [d.coe_cyclotomicConjugate (σ := (σ : ℂ →+* ℂ)) hσ]
  have hzN : z ^ N = 1 := by obtain ⟨k, rfl⟩ := hmN; rw [pow_mul, hz, one_pow]
  obtain ⟨i, -, rfl⟩ := (ZMod.isPrimitiveRoot_stdAddChar_one N).eq_pow_of_pow_eq_one hzN
  have hd_pos : 1 ≤ d.val.val := Nat.pos_of_ne_zero fun h0 ↦ by
    have : (d : ZMod N) = 0 := by rw [← ZMod.natCast_zmod_val d.1, h0, Nat.cast_zero]
    exact d.ne_zero this
  have hm_dvd : m ∣ d.val.val - 1 := by
    have hmod : ((d.val.val : ℕ) : ZMod m) = 1 := by
      have h1 := congrArg Units.val hd
      simpa using h1
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hd_pos, sub_eq_zero]
    simpa using hmod
  obtain ⟨t, ht⟩ := hm_dvd
  have hd_eq : d.val.val = 1 + m * t := by omega
  have hpow_d : ZMod.stdAddChar (d : ZMod N) = ZMod.stdAddChar (1 : ZMod N) ^ d.val.val := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [RingEquiv.coe_toRingHom, map_pow, hσ, hpow_d, ← pow_mul, mul_comm d.val.val i, pow_mul,
    hd_eq, pow_add, pow_mul, hz, one_pow, mul_one, pow_one]

theorem modularFunctionFieldConst_mem_lOneK {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    {c : ℂ} (hc : c ∈ Subfield.closure {z : ℂ | z ^ m = 1}) :
    modularFunctionFieldConst N ⟨c, Subfield.closure_mono (fun z hz ↦ by
      obtain ⟨k, rfl⟩ := hmN
      change z ^ (m * k) = 1
      rw [pow_mul, hz, one_pow]) hc⟩ ∈ LOneK N m hmN := by
  intro γ hγ
  rw [unop_modularFunctionFieldGLAction_modularFunctionFieldConst]
  congr 1
  apply Subtype.ext
  let cycN := Subfield.closure {z : ℂ | z ^ N = 1}
  let eqF : Subfield cycN :=
    (Matrix.GeneralLinearGroup.det γ).cyclotomicConjugate.eqLocusField (RingHom.id cycN)
  have hle : Subfield.closure {z : ℂ | z ^ m = 1} ≤ eqF.map cycN.subtype := by
    refine Subfield.closure_le.mpr fun z hz ↦ ?_
    have hzN : z ∈ cycN := Subfield.subset_closure (by
      obtain ⟨k, rfl⟩ := hmN
      change z ^ (m * k) = 1
      rw [pow_mul, show z ^ m = 1 from hz, one_pow])
    refine ⟨⟨z, hzN⟩, ?_, rfl⟩
    change (Matrix.GeneralLinearGroup.det γ).cyclotomicConjugate ⟨z, hzN⟩ = ⟨z, hzN⟩
    exact Subtype.ext (cyclotomicConjugate_eq_self_of_dvd hmN hγ.2.2 hz)
  obtain ⟨c', hc', hc_eq⟩ := hle hc
  have hcc : c' = ⟨c, Subfield.closure_mono (fun z hz ↦ by
      obtain ⟨k, rfl⟩ := hmN
      change z ^ (m * k) = 1
      rw [pow_mul, hz, one_pow]) hc⟩ := Subtype.ext hc_eq
  rw [← hcc]
  exact congrArg Subtype.val hc'

theorem modularFunctionFieldMapOfLevelOne_mem_lOneK {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (F : coeffSubfield ModularGroup.cuspDatumInfty ⊥) :
    modularFunctionFieldMapOfLevelOne N F ∈ LOneK N m hmN := fun γ _ ↦ by
  simp

/-- Action of `a : (ZMod N)ˣ` on `LOneK N m hmN` via `diagSL N a = diag(a⁻¹, a)`. -/
def gActionLOneK {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) (a : (ZMod N)ˣ) :
    LOneK N m hmN ≃+* LOneK N m hmN where
  toFun F := ⟨unop (modularFunctionFieldGLAction N (diagSL N a)) F.1, fun γ hγ ↦ by
    have hconj := F.2 _ (diagSL_normalizes_hOneKSubgroup hmN a hγ)
    have hcomm : unop (modularFunctionFieldGLAction N γ)
        (unop (modularFunctionFieldGLAction N (diagSL N a)) F.1) =
        unop (modularFunctionFieldGLAction N (diagSL N a))
          (unop (modularFunctionFieldGLAction N
            ((diagSL N a : GL (Fin 2) (ZMod N)) * γ *
              (diagSL N a : GL (Fin 2) (ZMod N))⁻¹)) F.1) := by
      simp only [map_mul, map_inv, unop_mul, unop_inv,
        RingAut.mul_apply, RingAut.inv_apply, RingEquiv.apply_symm_apply]
    rw [hcomm, hconj]⟩
  invFun F := ⟨unop (modularFunctionFieldGLAction N (diagSL N a⁻¹)) F.1, fun γ hγ ↦ by
    have hconj := F.2 _ (diagSL_normalizes_hOneKSubgroup hmN a⁻¹ hγ)
    have hcomm : unop (modularFunctionFieldGLAction N γ)
        (unop (modularFunctionFieldGLAction N (diagSL N a⁻¹)) F.1) =
        unop (modularFunctionFieldGLAction N (diagSL N a⁻¹))
          (unop (modularFunctionFieldGLAction N
            ((diagSL N a⁻¹ : GL (Fin 2) (ZMod N)) * γ *
              (diagSL N a⁻¹ : GL (Fin 2) (ZMod N))⁻¹)) F.1) := by
      simp only [map_mul, map_inv, unop_mul, unop_inv,
        RingAut.mul_apply, RingAut.inv_apply, RingEquiv.apply_symm_apply]
    rw [hcomm, hconj]⟩
  left_inv F := Subtype.ext <| by
    change unop (modularFunctionFieldGLAction N (diagSL N a⁻¹))
      (unop (modularFunctionFieldGLAction N (diagSL N a)) F.1) = F.1
    rw [← RingAut.mul_apply, ← unop_mul, ← map_mul, ← map_mul,
      ← diagSL_mul, mul_inv_cancel, diagSL_one, map_one, map_one, unop_one, RingAut.one_apply]
  right_inv F := Subtype.ext <| by
    change unop (modularFunctionFieldGLAction N (diagSL N a))
      (unop (modularFunctionFieldGLAction N (diagSL N a⁻¹)) F.1) = F.1
    rw [← RingAut.mul_apply, ← unop_mul, ← map_mul, ← map_mul,
      ← diagSL_mul, inv_mul_cancel, diagSL_one, map_one, map_one, unop_one, RingAut.one_apply]
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem gActionLOneK_mul {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) (a b : (ZMod N)ˣ)
    (F : LOneK N m hmN) :
    gActionLOneK hmN (a * b) F = gActionLOneK hmN b (gActionLOneK hmN a F) := by
  apply Subtype.ext
  change unop (modularFunctionFieldGLAction N (diagSL N (a * b))) F.1 =
    unop (modularFunctionFieldGLAction N (diagSL N b))
      (unop (modularFunctionFieldGLAction N (diagSL N a)) F.1)
  rw [diagSL_mul, map_mul, map_mul, unop_mul, RingAut.mul_apply]

theorem gActionLOneK_neg_one {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) (F : LOneK N m hmN) :
    gActionLOneK hmN (-1) F = F := by
  apply Subtype.ext
  change unop (modularFunctionFieldGLAction N (diagSL N (-1))) F.1 = F.1
  rw [diagSL_neg_one, Matrix.SpecialLinearGroup.toGL_neg_one, modularFunctionFieldGLAction_neg,
    map_one, unop_one, RingAut.one_apply]

theorem gActionLOneK_fixes_levelOne {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (a : (ZMod N)ˣ) (F : coeffSubfield ModularGroup.cuspDatumInfty ⊥) :
    gActionLOneK hmN a ⟨modularFunctionFieldMapOfLevelOne N F,
      modularFunctionFieldMapOfLevelOne_mem_lOneK hmN F⟩ =
      ⟨modularFunctionFieldMapOfLevelOne N F,
        modularFunctionFieldMapOfLevelOne_mem_lOneK hmN F⟩ := by
  apply Subtype.ext
  simp [gActionLOneK]

theorem gActionLOneK_fixes_const {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (a : (ZMod N)ˣ) (c : Subfield.closure {z : ℂ | z ^ N = 1})
    (hmem : modularFunctionFieldConst N c ∈ LOneK N m hmN) :
    gActionLOneK hmN a ⟨modularFunctionFieldConst N c, hmem⟩ =
      ⟨modularFunctionFieldConst N c, hmem⟩ := by
  apply Subtype.ext
  change unop (modularFunctionFieldGLAction N (diagSL N a)) (modularFunctionFieldConst N c) =
    modularFunctionFieldConst N c
  rw [unop_modularFunctionFieldGLAction_modularFunctionFieldConst,
    Matrix.SpecialLinearGroup.coeToGL_det]
  congr 1
  exact Subtype.ext ((1 : (ZMod N)ˣ).coe_cyclotomicConjugate (σ := RingHom.id ℂ)
    (by simp) c)

end Lib.HilbertModularForms.Silliman.DegreeOne
