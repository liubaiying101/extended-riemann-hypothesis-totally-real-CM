module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramSubfield

/-!
# Congruence Properties, `K_glob` `q`-Expansions, and `CuspPUnram` Stabilizers (`g = 1`)

For level `N = pe * m` with `Nat.Coprime m pe` and `p ∣ pe`:
1. CRT and matrix conjugation lemmas showing `A * diag(1, d') * A⁻¹ ∈ HOneKSubgroup N m hmN`
   when `pe ∣ A 1 0` and `d' ≡ 1 (mod m)`, and `A * T^{w_A} * A⁻¹ ∈ HOneKSubgroup N m hmN` for
   `w_A := N / gcd((A 1 0).natAbs, N) ∣ m`.
2. Every `F ∈ LOneK N m hmN` has `q_{w_A}`-expansion at `A • ∞` with coefficients in
   `CyclotomicField m ℚ` (via `cyclotomicFieldToComplex m`).
3. For `3 ≤ pe`, the stabilizer in `G := (ZMod N)ˣ` of the `Γ₁(N)`-cusp `[A • ∞]` lies in
   `{±1} × S₀` where `Nat.Coprime (Nat.card (S0 N pe m)) p`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup MulOpposite Subgroup.CompactifiedQuotient
  TauCeti TauCeti.RiemannSurface UpperHalfPlane
open scoped Matrix MatrixGroups IntermediateField

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section CRTAndCongruence

theorem zmod_eq_zero_of_castHom_eq_zero {pe m : ℕ} [NeZero pe] [NeZero m]
    (hcop : Nat.Coprime m pe) (z : ZMod (pe * m))
    (h1 : ZMod.castHom (dvd_mul_right pe m) (ZMod pe) z = 0)
    (h2 : ZMod.castHom (dvd_mul_left m pe) (ZMod m) z = 0) : z = 0 := by
  have hpe : pe ∣ z.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [ZMod.natCast_val] using h1
  have hm : m ∣ z.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [ZMod.natCast_val] using h2
  have hmul : pe * m ∣ z.val := hcop.symm.mul_dvd_of_dvd_of_dvd hpe hm
  rw [← ZMod.natCast_zmod_val z, (ZMod.natCast_eq_zero_iff z.val (pe * m)).mpr hmul]

theorem zmod_eq_of_castHom_eq {pe m : ℕ} [NeZero pe] [NeZero m] (hcop : Nat.Coprime m pe)
    {x y : ZMod (pe * m)}
    (h1 : ZMod.castHom (dvd_mul_right pe m) (ZMod pe) x =
      ZMod.castHom (dvd_mul_right pe m) (ZMod pe) y)
    (h2 : ZMod.castHom (dvd_mul_left m pe) (ZMod m) x =
      ZMod.castHom (dvd_mul_left m pe) (ZMod m) y) : x = y :=
  sub_eq_zero.mp (zmod_eq_zero_of_castHom_eq_zero hcop (x - y)
    (by rw [map_sub, h1, sub_self]) (by rw [map_sub, h2, sub_self]))

/-- Conjugating `diag(1, d')` by `A ∈ SL₂(ℤ)` (`pe ∣ A 1 0`) lands in `HOneKSubgroup` when
`d' ≡ 1 (mod m)`. -/
theorem sl2z_conj_diag_one_mem_hOneKSubgroup {pe m : ℕ} [NeZero pe] [NeZero m]
    (hcop : Nat.Coprime m pe) (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0)
    {d' : (ZMod (pe * m))ˣ}
    (hd' : Units.map (ZMod.castHom (dvd_mul_left m pe) (ZMod m)).toMonoidHom d' = 1) :
    let N := pe * m
    let AGL : GL (Fin 2) (ZMod N) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A
    AGL * diagGL ![1, d'] * AGL⁻¹ ∈
      HOneKSubgroup N m (dvd_mul_left m pe) := by
  intro N AGL
  let D : GL (Fin 2) (ZMod N) := diagGL ![1, d']
  have hD_det : Matrix.GeneralLinearGroup.det D = d' := by
    simp [D]
  have hdet : Units.map (ZMod.castHom (dvd_mul_left m pe) (ZMod m)).toMonoidHom
      (Matrix.GeneralLinearGroup.det (AGL * D * AGL⁻¹)) = 1 := by
    simp only [map_mul, map_inv, hD_det, mul_inv_cancel_comm, hd']
  have hcast_m : Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_mul_left m pe) (ZMod m)) D = 1 := by
    ext i j
    have hd'_m : ZMod.castHom (dvd_mul_left m pe) (ZMod m) (d' : ZMod N) = 1 := by
      simpa using congrArg Units.val hd'
    fin_cases i <;> fin_cases j <;> simp [D, hd'_m]
  have hM_m : Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_mul_left m pe) (ZMod m))
      (AGL * D * AGL⁻¹) = 1 := by
    rw [map_mul, map_mul, hcast_m, mul_one, ← map_mul, mul_inv_cancel, map_one]
  have h10_m : ZMod.castHom (dvd_mul_left m pe) (ZMod m) ((AGL * D * AGL⁻¹) 1 0) = 0 := by
    have h := congrArg (fun M : GL (Fin 2) (ZMod m) ↦ M 1 0) hM_m
    change ZMod.castHom (dvd_mul_left m pe) (ZMod m) ((AGL * D * AGL⁻¹) 1 0) =
      ((1 : GL (Fin 2) (ZMod m)) : Matrix (Fin 2) (Fin 2) (ZMod m)) 1 0 at h
    simpa using h
  have h00_m : ZMod.castHom (dvd_mul_left m pe) (ZMod m) ((AGL * D * AGL⁻¹) 0 0) = 1 := by
    have h := congrArg (fun M : GL (Fin 2) (ZMod m) ↦ M 0 0) hM_m
    change ZMod.castHom (dvd_mul_left m pe) (ZMod m) ((AGL * D * AGL⁻¹) 0 0) =
      ((1 : GL (Fin 2) (ZMod m)) : Matrix (Fin 2) (Fin 2) (ZMod m)) 0 0 at h
    simpa using h
  let Ape : SL(2, ZMod pe) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod pe)) A
  have hApe10 : Ape 1 0 = 0 := by
    change ((A 1 0 : ℤ) : ZMod pe) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (A 1 0) pe).mpr hA10
  have hdetApe : Ape 0 0 * Ape 1 1 = 1 := by
    have h := Ape.det_coe
    rw [Matrix.det_fin_two] at h
    simpa [hApe10] using h
  let castpe := Matrix.GeneralLinearGroup.map (n := Fin 2)
    (ZMod.castHom (dvd_mul_right pe m) (ZMod pe))
  have hAGL_pe : castpe AGL = Ape := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [castpe, AGL, Ape]
  have hAGLinv_pe : castpe AGL⁻¹ = (Ape : GL (Fin 2) (ZMod pe))⁻¹ := by
    rw [map_inv, hAGL_pe]
  have hApe_inv : (((Ape : GL (Fin 2) (ZMod pe))⁻¹ : GL (Fin 2) (ZMod pe)) :
      Matrix (Fin 2) (Fin 2) (ZMod pe)) = !![Ape 1 1, -Ape 0 1; 0, Ape 0 0] := by
    have hinv : (Ape : GL (Fin 2) (ZMod pe))⁻¹ =
        Matrix.SpecialLinearGroup.toGL (R := ZMod pe) Ape⁻¹ :=
      (map_inv (Matrix.SpecialLinearGroup.toGL (R := ZMod pe)) Ape).symm
    have hinv' := congrArg (fun M : GL (Fin 2) (ZMod pe) ↦
      (M : Matrix (Fin 2) (Fin 2) (ZMod pe))) hinv
    rw [hinv']
    change ((Ape⁻¹ : SL(2, ZMod pe)) : Matrix (Fin 2) (Fin 2) (ZMod pe)) = _
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    simp [hApe10]
  have hDpe10 : (castpe D) 1 0 = 0 := by simp [castpe, D]
  have hDpe00 : (castpe D) 0 0 = 1 := by simp [castpe, D]
  have hDpe01 : (castpe D) 0 1 = 0 := by simp [castpe, D]
  have h10_pe : ZMod.castHom (dvd_mul_right pe m) (ZMod pe) ((AGL * D * AGL⁻¹) 1 0) = 0 := by
    change ((castpe (AGL * D * AGL⁻¹) : GL (Fin 2) (ZMod pe)) :
      Matrix (Fin 2) (Fin 2) (ZMod pe)) 1 0 = 0
    rw [map_mul, map_mul, hAGL_pe, hAGLinv_pe]
    simp only [Units.val_mul]
    rw [hApe_inv]
    simp only [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_GL_coe_matrix, hApe10, hDpe10, hDpe00, hDpe01]
    simp
  have h00_pe : ZMod.castHom (dvd_mul_right pe m) (ZMod pe) ((AGL * D * AGL⁻¹) 0 0) = 1 := by
    change ((castpe (AGL * D * AGL⁻¹) : GL (Fin 2) (ZMod pe)) :
      Matrix (Fin 2) (Fin 2) (ZMod pe)) 0 0 = 1
    rw [map_mul, map_mul, hAGL_pe, hAGLinv_pe]
    simp only [Units.val_mul]
    rw [hApe_inv]
    simp only [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_GL_coe_matrix, hDpe10, hDpe00, hDpe01]
    simpa [zero_mul, mul_zero, add_zero, mul_one] using hdetApe
  refine ⟨zmod_eq_zero_of_castHom_eq_zero hcop _ h10_pe h10_m,
    zmod_eq_of_castHom_eq hcop (h00_pe.trans (map_one _).symm) (h00_m.trans (map_one _).symm),
    hdet⟩

/-- Conjugating `T^{w_A}` by `A ∈ SL₂(ℤ)` (`w_A = N / gcd(|A₁₀|, N)`) lands in `HOneKSubgroup`. -/
theorem sl2z_conj_T_pow_mem_hOneKSubgroup {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (A : SL(2, ℤ)) :
    let w := N / Nat.gcd (A 1 0).natAbs N
    let AGL : GL (Fin 2) (ZMod N) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A
    let TGL : GL (Fin 2) (ZMod N) :=
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (ModularGroup.T ^ (w : ℤ))
    AGL * TGL * AGL⁻¹ ∈ HOneKSubgroup N m hmN := by
  intro w AGL TGL
  let g := Nat.gcd (A 1 0).natAbs N
  have hg_dvd_N : g ∣ N := Nat.gcd_dvd_right _ _
  have hw_mul : w * A 1 0 = (N : ℤ) * ((A 1 0) / g) := by
    have hg_dvd_A : (g : ℤ) ∣ A 1 0 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    obtain ⟨t, ht⟩ := hg_dvd_A
    have hNw : w * g = N := Nat.div_mul_cancel hg_dvd_N
    have ht' : A 1 0 / g = t := by
      have hg0 : (g : ℤ) ≠ 0 := by
        exact_mod_cast (Nat.gcd_pos_of_pos_right _ (NeZero.pos N)).ne'
      rw [ht, mul_comm, Int.mul_ediv_cancel _ hg0]
    rw [ht', ht, ← mul_assoc]
    have hNwZ : (w : ℤ) * g = N := by exact_mod_cast hNw
    rw [hNwZ]
  have hwA10_zmod : (w : ZMod N) * (A 1 0 : ZMod N) = 0 := by
    rw [← Int.cast_natCast, ← Int.cast_mul, hw_mul, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul]
  have hAGL_inv : ((AGL⁻¹ : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) =
      !![(A 1 1 : ZMod N), -(A 0 1 : ZMod N); -(A 1 0 : ZMod N), (A 0 0 : ZMod N)] := by
    have hAinv := Matrix.SpecialLinearGroup.SL2_inv_expl (Matrix.SpecialLinearGroup.map
      (Int.castRingHom (ZMod N)) A)
    have h1 : ((AGL⁻¹ : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) =
        (((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A)⁻¹ :
          SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) := by
      have hi : AGL⁻¹ = Matrix.SpecialLinearGroup.toGL (R := ZMod N)
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A)⁻¹ :=
        (map_inv (Matrix.SpecialLinearGroup.toGL (R := ZMod N)) _).symm
      exact congrArg (fun M : GL (Fin 2) (ZMod N) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod N))) hi
    rw [h1, hAinv]
    simp
  have hTGL : (TGL : Matrix (Fin 2) (Fin 2) (ZMod N)) = !![1, (w : ZMod N); 0, 1] := by
    ext i j
    have hTw : ((ModularGroup.T ^ (w : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, (w : ℤ); 0, 1] := _root_.ModularGroup.coe_T_zpow (w : ℤ)
    have hmap : (TGL : Matrix (Fin 2) (Fin 2) (ZMod N)) =
        Matrix.map ((ModularGroup.T ^ (w : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
          (Int.castRingHom (ZMod N)) := rfl
    rw [hmap, hTw]
    fin_cases i <;> fin_cases j <;> simp
  have hdetA : (A 0 0 : ZMod N) * (A 1 1 : ZMod N) - (A 0 1 : ZMod N) * (A 1 0 : ZMod N) = 1 := by
    have h := congrArg (Int.castRingHom (ZMod N)) A.det_coe
    rw [Matrix.det_fin_two] at h
    simpa using h
  refine ⟨?_, ?_, ?_⟩
  · change ((AGL * TGL * AGL⁻¹ : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 0 = 0
    simp only [Units.val_mul]
    rw [hTGL, hAGL_inv]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, AGL]
    calc ((A 1 0 : ZMod N) * 1 + (A 1 1 : ZMod N) * 0) * (A 1 1 : ZMod N) +
          ((A 1 0 : ZMod N) * (w : ZMod N) + (A 1 1 : ZMod N) * 1) * -(A 1 0 : ZMod N)
        = -(((w : ZMod N) * (A 1 0 : ZMod N)) * (A 1 0 : ZMod N)) := by ring
      _ = 0 := by rw [hwA10_zmod, zero_mul, neg_zero]
  · change ((AGL * TGL * AGL⁻¹ : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) 0 0 = 1
    simp only [Units.val_mul]
    rw [hTGL, hAGL_inv]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, AGL]
    calc ((A 0 0 : ZMod N) * 1 + (A 0 1 : ZMod N) * 0) * (A 1 1 : ZMod N) +
          ((A 0 0 : ZMod N) * (w : ZMod N) + (A 0 1 : ZMod N) * 1) * -(A 1 0 : ZMod N)
        = ((A 0 0 : ZMod N) * (A 1 1 : ZMod N) - (A 0 1 : ZMod N) * (A 1 0 : ZMod N)) -
            (A 0 0 : ZMod N) * ((w : ZMod N) * (A 1 0 : ZMod N)) := by ring
      _ = 1 := by rw [hdetA, hwA10_zmod, mul_zero, sub_zero]
  · simp [AGL, TGL]

theorem cuspWidth_dvd_m {pe m : ℕ} [NeZero pe] [NeZero m] (A : SL(2, ℤ))
    (hA10 : (pe : ℤ) ∣ A 1 0) :
    (pe * m) / Nat.gcd (A 1 0).natAbs (pe * m) ∣ m := by
  have hpe_abs : pe ∣ (A 1 0).natAbs := Int.natCast_dvd.mp hA10
  have hpe_gcd : pe ∣ Nat.gcd (A 1 0).natAbs (pe * m) := Nat.dvd_gcd hpe_abs (dvd_mul_right pe m)
  obtain ⟨t, ht⟩ := hpe_gcd
  have ht0 : t ≠ 0 := by
    rintro rfl; simp only [mul_zero] at ht
    exact (Nat.gcd_pos_of_pos_right _ (mul_pos (NeZero.pos pe) (NeZero.pos m))).ne' ht
  have hdvd : pe * t ∣ pe * m := ht ▸ Nat.gcd_dvd_right _ _
  obtain ⟨u, hu⟩ := (mul_dvd_mul_iff_left (NeZero.ne pe)).mp hdvd
  have hdiv : (pe * m) / (pe * t) = u := by
    rw [hu, show pe * (t * u) = (pe * t) * u by ring, Nat.mul_div_cancel_left _
      (mul_pos (NeZero.pos pe) (Nat.pos_of_ne_zero ht0))]
  rw [ht, hdiv]
  exact ⟨t, hu.trans (mul_comm t u)⟩

end CRTAndCongruence

section LOneKCoeffSubfield

/-- For `F ∈ LOneK (pe * m) m` and `A ∈ SL(2, ℤ)` with `pe ∣ A 1 0`, the translate `F ∘ A` has
all its Laurent coefficients at `∞` (in `q_N`) inside `ℚ(ζ_m) ⊆ ℂ`. -/
theorem unop_modularFunctionAction_mem_coeffSubfield {pe m : ℕ} [NeZero pe] [NeZero m]
    (hcop : Nat.Coprime m pe) (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0)
    (F : LOneK (pe * m) m (dvd_mul_left m pe)) :
    unop (modularFunctionAction (pe * m) A)
        (F.1 : MeromorphicFunction
          ((_root_.CongruenceSubgroup.Gamma (pe * m)).map sl2zToPSL2R).CompactifiedQuotient) ∈
      coeffSubfield (cuspDatumInftyGamma (pe * m)) (Subfield.closure {z : ℂ | z ^ m = 1}) := by
  set N := pe * m
  have : NeZero N := inferInstance
  let hmN : m ∣ N := dvd_mul_left m pe
  rw [mem_coeffSubfield_iff_forall_modularFunctionCoeffAction_eq]
  intro σ
  have hζ := ZMod.isPrimitiveRoot_stdAddChar_one N
  have hσζ : IsPrimitiveRoot (σ (ZMod.stdAddChar (1 : ZMod N))) N :=
    hζ.map_of_injective σ.injective
  obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hσζ.pow_eq_one
  have hk_cop : Nat.Coprime k N := (hζ.pow_iff_coprime (NeZero.pos N) k).mp (hk.symm ▸ hσζ)
  let d' : (ZMod N)ˣ := ZMod.unitOfCoprime k hk_cop
  have hσ_eq : σ.toRingEquiv (ZMod.stdAddChar (1 : ZMod N)) = ZMod.stdAddChar (d' : ZMod N) := by
    change σ (ZMod.stdAddChar (1 : ZMod N)) = _
    rw [← hk, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
    simp [d', ZMod.coe_unitOfCoprime]
  have hd'_m : Units.map (ZMod.castHom hmN (ZMod m)).toMonoidHom d' = 1 := by
    by_cases hm1 : m = 1
    · subst hm1; exact Subsingleton.elim _ _
    have hN_ne1 : N ≠ 1 := fun hN1 ↦ hm1 (Nat.eq_one_of_dvd_one (hN1 ▸ hmN))
    have hζpe_mem : (ZMod.stdAddChar (1 : ZMod N)) ^ pe ∈ Subfield.closure {z : ℂ | z ^ m = 1} := by
      refine Subfield.subset_closure ?_
      change ((ZMod.stdAddChar (1 : ZMod N)) ^ pe) ^ m = 1
      rw [← pow_mul, hζ.pow_eq_one]
    have hfix : (σ (ZMod.stdAddChar (1 : ZMod N))) ^ pe = (ZMod.stdAddChar (1 : ZMod N)) ^ pe := by
      rw [← map_pow]
      exact σ.commutes ⟨_, hζpe_mem⟩
    have hstd (n : ℕ) : ZMod.stdAddChar (n : ZMod N) = ZMod.stdAddChar (1 : ZMod N) ^ n := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
    rw [show σ (ZMod.stdAddChar (1 : ZMod N)) = ZMod.stdAddChar (d' : ZMod N) from hσ_eq,
      ← ZMod.natCast_zmod_val (d' : ZMod N), hstd, ← pow_mul, mul_comm _ pe] at hfix
    have hpow_mod (n : ℕ) : (ZMod.stdAddChar (1 : ZMod N)) ^ n =
        (ZMod.stdAddChar (1 : ZMod N)) ^ (n % N) := by
      conv_lhs => rw [← Nat.div_add_mod n N, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    rw [hpow_mod (pe * (d' : ZMod N).val), hpow_mod pe] at hfix
    have hmod : pe * (d' : ZMod N).val ≡ pe [MOD N] :=
      hζ.pow_inj (Nat.mod_lt _ (NeZero.pos N)) (Nat.mod_lt _ (NeZero.pos N)) hfix
    have hge : 1 ≤ (d' : ZMod N).val := Nat.pos_of_ne_zero fun h0 ↦ by
      have hval := ZMod.val_coe_unit_coprime d'
      rw [h0, Nat.coprime_zero_left] at hval
      exact hN_ne1 hval
    have hdvd : pe * m ∣ pe * ((d' : ZMod N).val - 1) := by
      have h1 : (pe * (d' : ZMod N).val : ℤ) ≡ pe [ZMOD (pe * m : ℕ)] :=
        Int.natCast_modEq_iff.mpr hmod
      obtain ⟨t, ht⟩ := h1.symm.dvd
      push_cast at ht
      have hsub : ((pe * ((d' : ZMod N).val - 1) : ℕ) : ℤ) = ((pe * m : ℕ) : ℤ) * t := by
        push_cast [hge]; linarith
      exact Int.ofNat_dvd.mp ⟨t, hsub⟩
    have hm_dvd : m ∣ (d' : ZMod N).val - 1 :=
      (Nat.mul_dvd_mul_iff_left (NeZero.pos pe)).mp hdvd
    apply Units.ext
    change ZMod.castHom hmN (ZMod m) (d' : ZMod N) = 1
    rw [← ZMod.natCast_zmod_val (d' : ZMod N), map_natCast, ← sub_eq_zero,
      ← Nat.cast_one, ← Nat.cast_sub hge,
      (ZMod.natCast_eq_zero_iff ((d' : ZMod N).val - 1) m).mpr hm_dvd]
  let g : SL(2, ZMod N) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A
  let D : GL (Fin 2) (ZMod N) := TauCeti.diagGL ![1, d']
  let g' : SL(2, ZMod N) := (D⁻¹ * (g : GL (Fin 2) (ZMod N)) * D).slFactor
  have hdet1 : Matrix.GeneralLinearGroup.det (D⁻¹ * (g : GL (Fin 2) (ZMod N)) * D) = 1 := by
    simp [map_mul, map_inv]
  have hg' : (g' : GL (Fin 2) (ZMod N)) = D⁻¹ * (g : GL (Fin 2) (ZMod N)) * D :=
    Matrix.GeneralLinearGroup.toGL_slFactor_of_det_eq_one hdet1
  have hcomm : (g : Matrix (Fin 2) (Fin 2) (ZMod N)) * Matrix.diagonal ![1, (d' : ZMod N)] =
      Matrix.diagonal ![1, (d' : ZMod N)] * g' := by
    have h1 : ((g : GL (Fin 2) (ZMod N)) * D : GL (Fin 2) (ZMod N)) =
        D * (g' : GL (Fin 2) (ZMod N)) := by
      rw [hg', ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    have h2 := congrArg
      (fun M : GL (Fin 2) (ZMod N) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod N))) h1
    simp only [Units.val_mul, D, diagGL_coe] at h2
    have hdiag : (fun i : Fin 2 ↦ ((![1, d'] i : (ZMod N)ˣ) : ZMod N)) = ![1, (d' : ZMod N)] := by
      ext i; fin_cases i <;> rfl
    rwa [hdiag] at h2
  rw [← modularFunctionActionZMod_map,
    modularFunctionCoeffAction_unop_modularFunctionActionZMod hσ_eq hcomm,
    ← coe_modularFunctionFieldDiagAction_apply hσ_eq F.1,
    ← unop_modularFunctionFieldGLAction_diagGL d']
  have hconj : (g : GL (Fin 2) (ZMod N)) * D * (g : GL (Fin 2) (ZMod N))⁻¹ ∈
      HOneKSubgroup N m hmN := by
    convert sl2z_conj_diag_one_mem_hOneKSubgroup hcop A hA10 hd'_m
  have hfix : unop (modularFunctionFieldGLAction N
      ((g : GL (Fin 2) (ZMod N)) * D * (g : GL (Fin 2) (ZMod N))⁻¹)) F.1 = F.1 := F.2 _ hconj
  calc (unop (modularFunctionActionZMod N g')
        ((unop (modularFunctionFieldGLAction N D) F.1 : modularFunctionField N) :
          MeromorphicFunction _))
      = ((unop (modularFunctionFieldActionZMod N g')
          (unop (modularFunctionFieldGLAction N D) F.1) : modularFunctionField N) :
            MeromorphicFunction _) :=
        (coe_unop_modularFunctionFieldActionZMod_apply g' _).symm
    _ = ((unop (modularFunctionFieldGLAction N (D * g')) F.1 : modularFunctionField N) :
          MeromorphicFunction _) := by
        rw [← modularFunctionFieldGLAction_toGL, map_mul, unop_mul, RingAut.mul_apply]
    _ = ((unop (modularFunctionFieldGLAction N ((g : GL _ _) * D)) F.1 : modularFunctionField N) :
          MeromorphicFunction _) := by
        have : D * (g' : GL (Fin 2) (ZMod N)) = (g : GL (Fin 2) (ZMod N)) * D := by
          rw [hg', ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
        rw [this]
    _ = ((unop (modularFunctionFieldGLAction N g)
          (unop (modularFunctionFieldGLAction N ((g : GL _ _) * D * (g : GL _ _)⁻¹)) F.1) :
            modularFunctionField N) : MeromorphicFunction _) := by
        rw [← RingAut.mul_apply, ← unop_mul, ← map_mul, mul_assoc, mul_assoc, inv_mul_cancel,
          mul_one]
    _ = ((unop (modularFunctionFieldGLAction N g) F.1 : modularFunctionField N) :
          MeromorphicFunction _) := by
        rw [hfix]
    _ = unop (modularFunctionActionZMod N g)
          (F.1 : MeromorphicFunction
            ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient) := by
        rw [modularFunctionFieldGLAction_toGL]
        exact coe_unop_modularFunctionFieldActionZMod_apply g F.1

end LOneKCoeffSubfield

end Lib.HilbertModularForms.Silliman.DegreeOne
