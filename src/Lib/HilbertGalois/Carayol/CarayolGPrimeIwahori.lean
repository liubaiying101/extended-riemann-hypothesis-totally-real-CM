module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeHecke
public import Lib.HilbertGalois.Carayol.CarayolGPrimeLocalMat
import Lib.HilbertGalois.Carayol.CarayolBergmanWoodsHoleEllipticAux

/-!
# Native `G'` Pro-`p` Iwahori Central Vanishing

Proves `heckeWeight_pow_central_eq_zero_gPrime`: for `m ≥ 1` and `K' ≤ carayolSimilProIwahoriAt`,
all central rational orbital weights vanish under powers of `U_t` or `U_t⁻` at `w₁`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix Submodule Valued
open scoped Quaternion NumberField Matrix

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section CentralVanishing

private lemma isLocalIwahoriMat_of_proIwahoriE {E : Type} [Field E] [NumberField E]
    {w : New.FinPlace E} {M : GL (Fin 2) (New.LocField w)} (hM : M ∈ New.proIwahori) :
    IsLocalIwahoriMat w M.val := by
  have hm := New.mem_proIwahori.mp hM
  have hmi := New.mem_proIwahori.mp (New.proIwahori.inv_mem hM)
  have h1 : Valued.v (M.val.det * (M⁻¹ : GL (Fin 2) (New.LocField w)).val.det) = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, map_one]
  have hd_le (A : Matrix (Fin 2) (Fin 2) (New.LocField w)) (hA : ∀ i j, Valued.v (A i j) ≤ 1) :
      Valued.v A.det ≤ 1 := by
    rw [Matrix.det_fin_two]
    exact Valued.v.map_sub_le (by rw [map_mul]; exact mul_le_one' (hA 0 0) (hA 1 1))
      (by rw [map_mul]; exact mul_le_one' (hA 0 1) (hA 1 0))
  rw [map_mul] at h1
  refine ⟨hm.1, le_antisymm (hd_le M.val hm.1) ?_, hm.2.1 1 0 (by decide)⟩
  exact not_lt.mp fun hlt ↦ (mul_lt_one_of_lt_of_le hlt (hd_le _ hmi.1)).ne h1

/-- Index tuple for the `m`-fold Hecke power on `G'(𝔸_f)`. -/
def PowIdxG' (ι : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => ι × PowIdxG' ι n

/-- `m`-fold product kernel `(I^m, a^m, h^m)` on `G'(𝔸_f)`. -/
def powKernelG' {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {ι : Type} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d) :
    ∀ m : ℕ, Finset (PowIdxG' ι m) × (PowIdxG' ι m → ℂ) × (PowIdxG' ι m → carayolSimilAdelic D d)
  | 0 => (({()} : Finset Unit), fun _ ↦ 1, fun _ ↦ 1)
  | m + 1 =>
    let k := powKernelG' I a h m
    (I ×ˢ k.1, fun p ↦ a p.1 * k.2.1 p.2, fun p ↦ h p.1 * k.2.2 p.2)

/-- Product of per-index units at `w₁` over `PowIdxG' ι m`. -/
private def powScalarG' {E : Type} [Field E] [NumberField E] (w₁ : New.FinPlace E) {ι : Type}
    (s_u : ι → (New.LocField w₁)ˣ) : ∀ {m : ℕ}, PowIdxG' ι m → (New.LocField w₁)ˣ
  | 0, _ => 1
  | _ + 1, p => s_u p.1 * powScalarG' w₁ s_u p.2

open Classical in
lemma heckeWeight_pow_central_not_mem_gPrime {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K' : Subgroup (carayolSimilAdelic D d)}
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (hK'_pro : K' ≤ (New.proIwahori (n := Fin 2) (F := New.LocField w₁)).comap
      (carayolSimilLocalMatrixAt w₁ φ₁))
    {ι : Type} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d) (isDual : Bool)
    (s_u : ι → (New.LocField w₁)ˣ)
    (hstep : ∀ i ∈ I, ∃ P₁ P₂ : GL (Fin 2) (New.LocField w₁),
      P₁ ∈ New.proIwahori ∧ P₂ ∈ New.proIwahori ∧
      (carayolSimilLocalMatrixAt w₁ φ₁ (h i)).val = (s_u i).val •
        (P₁ * (let u_ϖ := Units.map (carayolLocFieldIncl d w₁).toMonoidHom (New.uniformizer (w₁.below F))
               if isDual then TauCeti.diagGL ![u_ϖ⁻¹, u_ϖ] else TauCeti.diagGL ![u_ϖ, u_ϖ⁻¹]) * P₂).val)
    {m : ℕ} (hm : 1 ≤ m) (c_rep : carayolSimilAdelic D d)
    (γ_z : carayolSimilRatPos D d) (zF : Fˣ) (e_z : (cmCompositum F d)ˣ)
    (hγ_z : γ_z.1.val = e_z.val • quatMap (algebraMap F (cmCompositum F d)) (centralUnit D zF).val) :
    ∀ p ∈ (powKernelG' I a h m).1,
      c_rep⁻¹ * carayolSimilRatPosToAdelic γ_z * c_rep * (powKernelG' I a h m).2.2 p ∉ K' := by
  let E := cmCompositum F d
  let u_ϖ : (New.LocField w₁)ˣ :=
    Units.map (carayolLocFieldIncl d w₁).toMonoidHom (New.uniformizer (w₁.below F))
  let ϖ : New.LocField w₁ := u_ϖ.val
  have hϖ : ϖ ≠ 0 := u_ϖ.ne_zero
  have hu_lt : Valued.v ϖ < 1 := by
    obtain ⟨r₀, hr₀, hr_pow⟩ := New.exists_v_locMap_eq_pow (algebraMap F E) (rfl : w₁.below F = w₁.below F)
    change Valued.v (carayolLocFieldIncl d w₁ (New.uniformizer (w₁.below F)).val) < 1
    rw [carayolLocFieldIncl, hr_pow, New.v_uniformizer]
    exact pow_lt_one₀ zero_le (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; decide) hr₀
  have hpi2 : Valued.v (ϖ ^ 2) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le hu_lt two_ne_zero
  have hDu_ut : IsUtScaledMat w₁ (ϖ • (TauCeti.diagGL ![u_ϖ, u_ϖ⁻¹]).val) := by
    have hdiag : ϖ • (TauCeti.diagGL ![u_ϖ, u_ϖ⁻¹]).val = Matrix.diagonal ![ϖ ^ 2, (1 : New.LocField w₁)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ϖ, sq, hϖ]
    rw [hdiag]
    refine ⟨fun i j ↦ ?_, by simp, by simp, by simp [Matrix.det_diagonal]; exact pow_lt_one₀ zero_le hu_lt two_ne_zero⟩
    fin_cases i <;> fin_cases j <;> simp; exact pow_le_one₀ zero_le hu_lt.le
  have hDu_inv : IsUtInvScaledMat w₁ (ϖ • (TauCeti.diagGL ![u_ϖ⁻¹, u_ϖ]).val) := by
    have hdiag : ϖ • (TauCeti.diagGL ![u_ϖ⁻¹, u_ϖ]).val = Matrix.diagonal ![(1 : New.LocField w₁), ϖ ^ 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ϖ, sq, hϖ]
    rw [hdiag]
    refine ⟨fun i j ↦ ?_, by simp, by simp, by simp [Matrix.det_diagonal]; exact pow_lt_one₀ zero_le hu_lt two_ne_zero⟩
    fin_cases i <;> fin_cases j <;> simp; exact pow_le_one₀ zero_le hu_lt.le
  have hstep_sc {i : ι} (hi : i ∈ I) :
      if isDual then IsUtInvScaledMat w₁ ((ϖ * (s_u i).val⁻¹) • (carayolSimilLocalMatrixAt w₁ φ₁ (h i)).val)
      else IsUtScaledMat w₁ ((ϖ * (s_u i).val⁻¹) • (carayolSimilLocalMatrixAt w₁ φ₁ (h i)).val) := by
    obtain ⟨P₁, P₂, hP₁, hP₂, hhi⟩ := hstep i hi
    have h1 := isLocalIwahoriMat_of_proIwahoriE hP₁
    have h2 := isLocalIwahoriMat_of_proIwahoriE hP₂
    rw [hhi, smul_smul, mul_assoc, inv_mul_cancel₀ (s_u i).ne_zero, mul_one,
      Units.val_mul, Units.val_mul, ← smul_mul_assoc, ← mul_smul_comm]
    cases isDual
    · exact isUtScaledMat_iwahori_mul_right (isUtScaledMat_iwahori_mul_left h1 hDu_ut) h2
    · exact isUtInvScaledMat_iwahori_mul_right (isUtInvScaledMat_iwahori_mul_left h1 hDu_inv) h2
  have hsm (c₁ c₂ : New.LocField w₁) (A B : Matrix (Fin 2) (Fin 2) (New.LocField w₁)) :
      (c₁ * c₂) • (A * B) = (c₁ • A) * (c₂ • B) := by
    ext i j; simp [Matrix.mul_apply]; ring
  have hpow (k : ℕ) (hk : 1 ≤ k) : ∀ p ∈ (powKernelG' I a h k).1,
      if isDual then IsUtInvScaledMat w₁ ((ϖ ^ k * (powScalarG' w₁ s_u p).val⁻¹) •
        (carayolSimilLocalMatrixAt w₁ φ₁ ((powKernelG' I a h k).2.2 p)).val)
      else IsUtScaledMat w₁ ((ϖ ^ k * (powScalarG' w₁ s_u p).val⁻¹) •
        (carayolSimilLocalMatrixAt w₁ φ₁ ((powKernelG' I a h k).2.2 p)).val) := by
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        intro p hp; obtain ⟨hp1, _⟩ := Finset.mem_product.mp hp
        simpa [powKernelG', powScalarG'] using hstep_sc hp1
      | succ k =>
        intro p hp; obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        have hmul_inv : ϖ ^ (k + 1 + 1) * (powScalarG' w₁ s_u p).val⁻¹ =
            (ϖ * (s_u p.1).val⁻¹) * (ϖ ^ (k + 1) * (powScalarG' w₁ s_u p.2).val⁻¹) := by
          change ϖ ^ (k + 2) * (s_u p.1 * powScalarG' w₁ s_u p.2).val⁻¹ = _
          rw [Units.val_mul, mul_inv, pow_succ']; ring
        change if isDual then IsUtInvScaledMat w₁ ((ϖ ^ (k + 1 + 1) * (powScalarG' w₁ s_u p).val⁻¹) •
            (carayolSimilLocalMatrixAt w₁ φ₁ (h p.1 * (powKernelG' I a h (k + 1)).2.2 p.2)).val)
          else IsUtScaledMat w₁ ((ϖ ^ (k + 1 + 1) * (powScalarG' w₁ s_u p).val⁻¹) •
            (carayolSimilLocalMatrixAt w₁ φ₁ (h p.1 * (powKernelG' I a h (k + 1)).2.2 p.2)).val)
        rw [map_mul, Units.val_mul, hmul_inv, hsm]
        cases isDual
        · exact isUtScaledMat_mul (hstep_sc hp1) (ih (by omega) p.2 hp2)
        · exact isUtInvScaledMat_mul (hstep_sc hp1) (ih (by omega) p.2 hp2)
  have hz_sc : ∃ a_u : (New.LocField w₁)ˣ,
      (carayolSimilLocalMatrixAt w₁ φ₁ (c_rep⁻¹ * carayolSimilRatPosToAdelic γ_z * c_rep)).val =
        a_u.val • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w₁)) := by
    let a_val : E := e_z.val * algebraMap F E zF.val
    have ha_ne : a_val ≠ 0 := mul_ne_zero e_z.ne_zero (map_ne_zero _ |>.mpr zF.ne_zero)
    let a_u : (New.LocField w₁)ˣ :=
      Units.map ((New.evalAt w₁).comp (algebraMap E (New.𝔸f E))).toMonoidHom (Units.mk0 a_val ha_ne)
    refine ⟨a_u, ?_⟩
    have hγ_z' : γ_z.1.val = ⟨a_val, 0, 0, 0⟩ := by
      rw [hγ_z]; exact QuaternionAlgebra.ext rfl (by simp [centralUnit, quatMap, smul_eq_mul])
        (by simp [centralUnit, quatMap, smul_eq_mul]) (by simp [centralUnit, quatMap, smul_eq_mul])
    have hγ_ev : carayolEvalAtE D E w₁ (carayolSimilRatPosToAdelic γ_z).val.val = ⟨a_u.1, 0, 0, 0⟩ := by
      change quatMap (New.evalAt w₁) (quatMap (algebraMap E (New.𝔸f E)) γ_z.1.val) = _
      rw [hγ_z']
      refine QuaternionAlgebra.ext rfl ?_ ?_ ?_ <;>
        exact (by change New.evalAt w₁ (algebraMap E (New.𝔸f E) 0) = 0; simp)
    have hcent_ev : carayolEvalAtE D E w₁ (c_rep⁻¹ * carayolSimilRatPosToAdelic γ_z * c_rep).val.val =
        ⟨a_u.1, 0, 0, 0⟩ := by
      change carayolEvalAtE D E w₁ ((c_rep.val⁻¹).val * (carayolSimilRatPosToAdelic γ_z).val.val * c_rep.val.val) = _
      rw [map_mul, map_mul, hγ_ev]
      have hcomm : (⟨a_u.1, 0, 0, 0⟩ : carayolLocalAlg D E w₁) * carayolEvalAtE D E w₁ c_rep.val.val =
          carayolEvalAtE D E w₁ c_rep.val.val * ⟨a_u.1, 0, 0, 0⟩ := by
        change algebraMap (New.LocField w₁) (carayolLocalAlg D E w₁) a_u.1 * _ =
          _ * algebraMap (New.LocField w₁) (carayolLocalAlg D E w₁) a_u.1
        exact Algebra.commutes a_u.1 (carayolEvalAtE D E w₁ c_rep.val.val)
      rw [mul_assoc, hcomm, ← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        map_one, one_mul]
    change carayolLocalAlgHomAt w₁ φ₁ (carayolEvalAtE D E w₁ (c_rep⁻¹ * carayolSimilRatPosToAdelic γ_z * c_rep).val.val) = _
    rw [hcent_ev, carayolLocalAlgHomAt_smul]
  obtain ⟨a_u, ha_eq⟩ := hz_sc
  intro p hp hmem
  have hI : IsLocalIwahoriMat w₁
      (carayolSimilLocalMatrixAt w₁ φ₁
        (c_rep⁻¹ * carayolSimilRatPosToAdelic γ_z * c_rep * (powKernelG' I a h m).2.2 p)).val :=
    isLocalIwahoriMat_of_proIwahoriE (hK'_pro hmem)
  have hmat : (carayolSimilLocalMatrixAt w₁ φ₁
      (c_rep⁻¹ * carayolSimilRatPosToAdelic γ_z * c_rep * (powKernelG' I a h m).2.2 p)).val =
      (a_u.val * (ϖ⁻¹ ^ m * (powScalarG' w₁ s_u p).val)) •
        ((ϖ ^ m * (powScalarG' w₁ s_u p).val⁻¹) • (carayolSimilLocalMatrixAt w₁ φ₁ ((powKernelG' I a h m).2.2 p)).val) := by
    rw [map_mul, Units.val_mul, ha_eq, smul_mul_assoc, one_mul, smul_smul]
    congr 1
    calc a_u.val
        = a_u.val * ((ϖ⁻¹ * ϖ) ^ m * ((powScalarG' w₁ s_u p).val * (powScalarG' w₁ s_u p).val⁻¹)) := by
            rw [inv_mul_cancel₀ hϖ, one_pow, mul_inv_cancel₀ (powScalarG' w₁ s_u p).ne_zero, mul_one, mul_one]
      _ = _ := by rw [mul_pow]; ring
  rw [hmat] at hI
  have hsc := hpow m hm p hp
  cases isDual
  · exact not_isLocalIwahoriMat_smul_utScaled _ hsc hI
  · exact not_isLocalIwahoriMat_smul_utInvScaled _ hsc hI

open Classical in
lemma heckeWeight_pow_central_eq_zero_gPrime {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K' : Subgroup (carayolSimilAdelic D d)}
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (hK'_pro : K' ≤ (New.proIwahori (n := Fin 2) (F := New.LocField w₁)).comap
      (carayolSimilLocalMatrixAt w₁ φ₁))
    {ι : Type} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d) (isDual : Bool)
    (s_u : ι → (New.LocField w₁)ˣ)
    (hstep : ∀ i ∈ I, ∃ P₁ P₂ : GL (Fin 2) (New.LocField w₁),
      P₁ ∈ New.proIwahori ∧ P₂ ∈ New.proIwahori ∧
      (carayolSimilLocalMatrixAt w₁ φ₁ (h i)).val = (s_u i).val •
        (P₁ * (let u_ϖ := Units.map (carayolLocFieldIncl d w₁).toMonoidHom (New.uniformizer (w₁.below F))
               if isDual then TauCeti.diagGL ![u_ϖ⁻¹, u_ϖ] else TauCeti.diagGL ![u_ϖ, u_ϖ⁻¹]) * P₂).val)
    {m : ℕ} (hm : 1 ≤ m) (c_rep : carayolSimilAdelic D d)
    (γ_z : carayolSimilRatPos D d) (zF : Fˣ) (e_z : (cmCompositum F d)ˣ)
    (hγ_z : γ_z.1.val = e_z.val • quatMap (algebraMap F (cmCompositum F d)) (centralUnit D zF).val) :
    gPrimeHeckeWeight D K' (powKernelG' I a h m).1 (powKernelG' I a h m).2.1
        (powKernelG' I a h m).2.2 (c_rep⁻¹ * carayolSimilRatPosToAdelic γ_z * c_rep) = 0 :=
  Finset.sum_eq_zero fun p hp ↦ ite_eq_right_iff.mpr fun hmem ↦ False.elim
    (heckeWeight_pow_central_not_mem_gPrime w₁ φ₁ hK'_pro I a h isDual s_u hstep hm c_rep γ_z zF e_z hγ_z p hp hmem)

end CentralVanishing

end Lib.HilbertGalois.Carayol
