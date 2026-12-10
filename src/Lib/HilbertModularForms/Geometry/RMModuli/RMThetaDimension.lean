module

public import Lib.HilbertModularForms.Geometry.RMModuli.OddPolarization
public import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaTori
import Lib.Shimura.ComplexTheta.DimensionFormula

/-!
# RM theta-space dimension formula and char-`2`-safe dual-torsion cardinality

Computes `Nat.card (rmDualTorsion P e n τ) = (n ^ [F : ℚ] · polDegree P e)²`, deduces the theta
dimension `dim_ℂ rmThetaSpace P e n τ = n ^ [F : ℚ] · polDegree P e` via
`Lib.Shimura.ComplexTheta.DimensionFormula`, and establishes `gcd(|rmDualTorsion|, 2p) = 1`.
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace Submodule TauCeti.HilbertModular
open Lib.HilbertModularForms New
open scoped Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.RMModuli

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private theorem relIndex_fractionalIdeal {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hJI : (J : FractionalIdeal (𝓞 F)⁰ F) ≤ I) :
    ((J : Submodule (𝓞 F) F).toAddSubgroup.relIndex (I : Submodule (𝓞 F) F).toAddSubgroup : ℚ) =
      FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) /
        FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) := by
  let e (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :=
    (integralBasis F).indexEquiv (basisOfFractionalIdeal F L)
  let b (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) := (basisOfFractionalIdeal F L).reindex (e L).symm
  have closure_eq (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
      (L : Submodule (𝓞 F) F).toAddSubgroup = AddSubgroup.closure (Set.range (b L)) := by
    ext x; simp [b, ← Submodule.span_int_eq_addSubgroupClosure, mem_span_basisOfFractionalIdeal]
  rw [AddSubgroup.relIndex_eq_abs_det _ _ hJI (b J) (b I) (closure_eq J) (closure_eq I),
    ← det_basisOfFractionalIdeal_eq_absNorm F I (e I),
    ← det_basisOfFractionalIdeal_eq_absNorm F J (e J), ← (integralBasis F).det_mul_det (b I) (b J),
    abs_mul, mul_div_cancel_left₀ _ (abs_ne_zero.mpr ((integralBasis F).isUnit_det _).ne_zero)]

/-- Exact cardinality of the RM dual-lattice torsion quotient:
`|rmDualTorsion P e n τ| = (n ^ [F : ℚ] · polDegree P e)²`. -/
theorem card_rmDualTorsion
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p : ℕ} {e : F} (he : IsOddPolChoice P p e)
    {n : ℕ} (hn : n ≠ 0) (τ : HilbertHalfSpace F) :
    Nat.card (rmDualTorsion P e n τ) = (n ^ Module.finrank ℚ F * polDegree P e) ^ 2 := by
  have := rmLattice_discrete P τ
  have := rmLattice_isZLattice P τ
  have hAH := rmIsAppellHumbert P he.1 n τ
  have hpos := rmAutomorphyForm_isPosRiemann he.2.1 hn τ
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have he0 : e ≠ 0 := fun h ↦
    (NumberField.isTotallyPositive_iff.mp he.2.1 w₀ (IsTotallyReal.isReal w₀)).ne' (by simp [h])
  have hne : (n : F) * e ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) he0
  let L₀ : Submodule ℤ (Fin 2 → F) :=
    (polarizationLattice (P : FractionalIdeal (𝓞 F)⁰ F)).restrictScalars ℤ
  let D₀ : Submodule ℤ (Fin 2 → F) := (rmDualLattice P e n τ).comap (rmPeriodMap τ)
  have hD_map : Submodule.map (rmPeriodMap τ) D₀ = rmDualLattice P e n τ := by
    refine le_antisymm (Submodule.map_comap_le (rmPeriodMap τ) _) fun v hv ↦ ?_
    obtain ⟨N, hN, hNL⟩ := hAH.exists_nsmul_mem_of_mem_dualLattice
    obtain ⟨y, _, hy_eq⟩ := hNL v hv
    have hsmul : (N : ℝ) • rmPeriodMap τ ((N : F)⁻¹ • y) = (N : ℝ) • v := by
      rw [Nat.cast_smul_eq_nsmul ℝ N v, ← hy_eq, Nat.cast_smul_eq_nsmul ℝ N,
        ← map_nsmul, ← Nat.cast_smul_eq_nsmul F N, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN), one_smul]
    have heq := (smul_right_inj (Nat.cast_ne_zero.mpr hN)).mp hsmul
    exact ⟨(N : F)⁻¹ • y, by simpa [D₀, heq] using hv, heq⟩
  let eD : D₀ ≃ₗ[ℤ] rmDualLattice P e n τ :=
    (Submodule.equivMapOfInjective (rmPeriodMap τ) (rmPeriodMap_injective τ) D₀).trans
      (LinearEquiv.ofEq _ _ hD_map)
  have hmapL : (L₀.submoduleOf D₀).map (eD : D₀ →ₗ[ℤ] rmDualLattice P e n τ) =
      (rmLattice P τ).submoduleOf (rmDualLattice P e n τ) := by
    ext ⟨v, hv⟩
    simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap,
      LinearEquiv.coe_coe, Submodule.coe_subtype]
    refine ⟨fun ⟨⟨x, _⟩, hxL, hx⟩ ↦ ?_,
      fun ⟨x, hxL, hxv⟩ ↦ ⟨⟨x, by simpa [D₀, hxv] using hv⟩, hxL, Subtype.ext hxv⟩⟩
    obtain ⟨rfl⟩ := (congrArg Subtype.val hx : rmPeriodMap τ x = v)
    exact Submodule.mem_map_of_mem hxL
  let u : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hne)
  let d1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 (FractionalIdeal.dual ℤ ℚ 1) (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
  let I₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ := u⁻¹ * P
  let I₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ := u⁻¹ * d1
  let J₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ := 1
  let J₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ := polarizationCoordinateIdeal P
  have hD_mem (x : Fin 2 → F) :
      x ∈ D₀ ↔ x 0 ∈ (I₀ : FractionalIdeal (𝓞 F)⁰ F) ∧
        x 1 ∈ (I₁ : FractionalIdeal (𝓞 F)⁰ F) := by
    have hmul (M : FractionalIdeal (𝓞 F)⁰ F) (z : F) :
        ((n : F) * e) * z ∈ M ↔
          z ∈ ((u⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) * M := by
      have hu_inv : ((u⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) =
          FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e)⁻¹ := by
        rw [Units.val_inv_eq_inv_val, Units.val_mk0]
        exact FractionalIdeal.spanSingleton_inv (K := F) ((n : F) * e)
      rw [hu_inv, FractionalIdeal.mem_singleton_mul]
      exact ⟨fun h ↦ ⟨((n : F) * e) * z, h, by field_simp [hne]⟩,
        fun ⟨y, hy, hyz⟩ ↦ by rw [hyz, mul_inv_cancel_left₀ hne]; exact hy⟩
    simp only [I₀, I₁, Units.val_mul]
    rw [← hmul (P : FractionalIdeal (𝓞 F)⁰ F) (x 0), ← hmul (d1 : FractionalIdeal (𝓞 F)⁰ F) (x 1)]
    change x ∈ D₀ ↔ (((n : F) * e) • x) 0 ∈ (P : FractionalIdeal (𝓞 F)⁰ F) ∧
      (((n : F) * e) • x) 1 ∈ FractionalIdeal.dual ℤ ℚ 1
    rw [← mem_dualSubmodule_polarizationLattice (c := (P : FractionalIdeal (𝓞 F)⁰ F)) P.ne_zero]
    simp only [D₀, Submodule.mem_comap, RealComplexForm.dualLattice, Submodule.copy_eq,
      LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_one, rmLattice, Submodule.mem_map,
      Submodule.restrictScalars_mem, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      rmAutomorphyForm_riemannForm_periodMap]
    refine forall₂_congr fun y _ ↦ ?_
    have heq : (n : ℝ) * (Algebra.trace ℚ F (e * (x 1 * y 0 - x 0 * y 1)) : ℝ) =
        -((TauCeti.traceWedgeForm ℚ 1 (((n : F) * e) • x) y : ℚ) : ℝ) := by
      have htr : (n : ℚ) * Algebra.trace ℚ F (e * (x 1 * y 0 - x 0 * y 1)) =
          -TauCeti.traceWedgeForm ℚ 1 (((n : F) * e) • x) y := by
        rw [TauCeti.traceWedgeForm_apply, ← nsmul_eq_mul, ← map_nsmul, ← map_neg,
          nsmul_eq_mul]
        congr 1; simp only [Pi.smul_apply, smul_eq_mul, one_mul]; ring
      exact_mod_cast congrArg (algebraMap ℚ ℝ) htr
    rw [heq]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, Rat.cast_injective (by simpa [map_neg] using congrArg Neg.neg hk)⟩,
      fun ⟨k, hk⟩ ↦ ⟨-k, by simp [map_neg, ← hk]⟩⟩
  have hL_le_D : L₀ ≤ D₀ := fun x hx ↦ hAH.le_dualLattice (Submodule.mem_map_of_mem hx)
  have hJI₀ : (J₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ I₀ := fun a ha ↦
    (hD_mem ![a, 0]).mp (hL_le_D (mem_polarizationLattice.mpr ⟨ha, Submodule.zero_mem _⟩)) |>.1
  have hJI₁ : (J₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ I₁ := fun b hb ↦ by
    rw [coe_polarizationCoordinateIdeal] at hb
    exact (hD_mem ![0, b]).mp (hL_le_D (mem_polarizationLattice.mpr ⟨Submodule.zero_mem _, hb⟩)) |>.2
  let SI₀ := ((I₀ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ
  let SI₁ := ((I₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ
  let SJ₀ := ((J₀ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ
  let SJ₁ := ((J₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ
  let ψ : D₀ →ₗ[ℤ] (SI₀ ⧸ SJ₀.submoduleOf SI₀) × (SI₁ ⧸ SJ₁.submoduleOf SI₁) :=
    { toFun x := (Submodule.Quotient.mk ⟨x.1 0, (hD_mem x.1).mp x.2 |>.1⟩,
        Submodule.Quotient.mk ⟨x.1 1, (hD_mem x.1).mp x.2 |>.2⟩)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hker : LinearMap.ker ψ = L₀.submoduleOf D₀ := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    change Submodule.Quotient.mk (⟨x 0, (hD_mem x).mp hx |>.1⟩ : SI₀) = 0 ∧
      Submodule.Quotient.mk (⟨x 1, (hD_mem x).mp hx |>.2⟩ : SI₁) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
    simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype, L₀,
      Submodule.restrictScalars_mem, mem_polarizationLattice]
    change x 0 ∈ (J₀ : FractionalIdeal (𝓞 F)⁰ F) ∧ x 1 ∈ (J₁ : FractionalIdeal (𝓞 F)⁰ F) ↔ _
    simp only [J₀, J₁, Units.val_one, coe_polarizationCoordinateIdeal]
  have hsurj : Function.Surjective ψ := by
    rintro ⟨q₀, q₁⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    exact ⟨⟨![a.1, b.1], (hD_mem ![a.1, b.1]).mpr ⟨a.2, b.2⟩⟩, rfl⟩
  have hcard : Nat.card (rmDualTorsion P e n τ) =
      (SJ₀.toAddSubgroup.relIndex SI₀.toAddSubgroup) *
        (SJ₁.toAddSubgroup.relIndex SI₁.toAddSubgroup) := by
    have hq1 := Nat.card_congr (Submodule.Quotient.equiv _ _ eD hmapL).toEquiv
    have hq2 := Nat.card_congr (ψ.quotKerEquivOfSurjective hsurj).toEquiv
    rw [hker] at hq2
    change Nat.card (rmDualLattice P e n τ ⧸ (rmLattice P τ).submoduleOf (rmDualLattice P e n τ)) = _
    rw [← hq1, hq2, Nat.card_prod]
    rfl
  have hpol : (polDegree P e : ℚ) =
      |Algebra.norm ℚ e| / FractionalIdeal.absNorm (P : FractionalIdeal (𝓞 F)⁰ F) := by
    have hcoe : ((polIndexIdeal P e : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ e * (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
      have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ e * (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
        calc FractionalIdeal.spanSingleton (𝓞 F)⁰ e * (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F)
          _ ≤ (P : FractionalIdeal (𝓞 F)⁰ F) * (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
              gcongr; exact FractionalIdeal.spanSingleton_le_iff_mem.mpr he.1
          _ = 1 := mul_inv_cancel₀ P.ne_zero
      ext x
      simp only [FractionalIdeal.mem_coeIdeal, polIndexIdeal, Submodule.mem_comap,
        Algebra.linearMap_apply, FractionalIdeal.mem_coeToSubmodule]
      refine ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ?_⟩
      obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hle hx)
      exact ⟨a, ha.symm ▸ hx, ha⟩
    rw [polDegree, ← FractionalIdeal.coeIdeal_absNorm (K := F), hcoe, map_mul,
      FractionalIdeal.absNorm_span_singleton, map_inv₀, div_eq_mul_inv]
  have hn_norm : |Algebra.norm ℚ (n : F)| = (n : ℚ) ^ Module.finrank ℚ F := by
    rw [← map_natCast (algebraMap ℚ F) n, Algebra.norm_algebraMap,
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n) _)]
  have hq : (Nat.card (rmDualTorsion P e n τ) : ℚ) =
      ((n ^ Module.finrank ℚ F * polDegree P e) ^ 2 : ℕ) := by
    rw [hcard, Nat.cast_mul]
    change ((J₀ : Submodule (𝓞 F) F).toAddSubgroup.relIndex (I₀ : Submodule (𝓞 F) F).toAddSubgroup : ℚ) *
      ((J₁ : Submodule (𝓞 F) F).toAddSubgroup.relIndex (I₁ : Submodule (𝓞 F) F).toAddSubgroup : ℚ) = _
    rw [relIndex_fractionalIdeal hJI₀, relIndex_fractionalIdeal hJI₁]
    simp only [I₀, I₁, J₀, J₁, d1, u, Units.val_mul, Units.val_one, Units.val_inv_eq_inv_val,
      Units.val_mk0, coe_polarizationCoordinateIdeal, map_mul, map_inv₀, FractionalIdeal.absNorm_one,
      FractionalIdeal.absNorm_span_singleton, hn_norm]
    have hP0 : FractionalIdeal.absNorm (P : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      (FractionalIdeal.absNorm_eq_zero_iff.not.mpr P.ne_zero)
    have hd0 : FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) ≠ 0 :=
      (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero))
    have heN0 : |Algebra.norm ℚ e| ≠ 0 :=
      abs_ne_zero.mpr ((Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr he0)
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, hpol]
    field_simp [hP0, hd0, heN0, hn]
  exact Nat.cast_injective hq

/-- Dimension formula: `dim_ℂ rmThetaSpace P e n τ = n ^ [F : ℚ] · polDegree P e`. -/
theorem rmThetaSpace_finrank
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p : ℕ} {e : F} (he : IsOddPolChoice P p e)
    {n : ℕ} (hn : n ≠ 0) (τ : HilbertHalfSpace F) :
    Module.finrank ℂ (rmThetaSpace P e n τ) =
      n ^ Module.finrank ℚ F * polDegree P e := by
  have := rmLattice_discrete P τ
  have := rmLattice_isZLattice P τ
  have := rmIsAppellHumbert P he.1 n τ
  have := rmAutomorphyForm_isPosRiemann he.2.1 hn τ
  have hsq := New.IsAppellHumbert.finrank_thetaSpace_sq
    (L := rmLattice P τ) (B := rmAutomorphyForm e n τ) (χ := rmMultiplier e n τ)
  have hcard := card_rmDualTorsion P he hn τ
  change _ = Nat.card (rmDualTorsion P e n τ) at hsq
  rw [hcard] at hsq
  exact Nat.pow_left_injective (by norm_num) hsq

/-- Char-`2`-safe dual-torsion cardinality: `gcd(|rmDualTorsion|, 2p) = 1` when `gcd(n, 2p) = 1`. -/
theorem rmDualTorsion_card_coprime
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p : ℕ} {e : F} (he : IsOddPolChoice P p e)
    {n : ℕ} (hn : Nat.Coprime n (2 * p)) (τ : HilbertHalfSpace F) :
    Nat.Coprime (Nat.card (rmDualTorsion P e n τ)) (2 * p) := by
  have hn0 : n ≠ 0 := fun h ↦ by
    rw [h, Nat.coprime_zero_left] at hn; omega
  rw [card_rmDualTorsion P he hn0 τ]
  exact ((hn.pow_left _).mul_left he.2.2).pow_left 2

end Lib.HilbertModularForms.Geometry.RMModuli
