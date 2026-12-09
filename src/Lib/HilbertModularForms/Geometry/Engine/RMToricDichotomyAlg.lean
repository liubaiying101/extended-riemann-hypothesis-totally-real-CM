module

public import Lib.HilbertModularForms.Geometry.Compactification.AdmissibleFan
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Algebraic RM Toric-Rank Dichotomy (`t ∈ {0, g}`) and Fractional-Ideal Classification

Establishes the pure commutative-algebra core of the Rapoport / Chai–Faltings RM degeneration
dichotomy:
1. Any finitely generated torsion-free `ℤ`-module `X` carrying an `𝓞_F`-module structure has
   `[F : ℚ] ∣ finrank ℤ X`.
2. Hence if `finrank ℤ X ≤ [F : ℚ]`, either `X = 0` (abelian reduction) or `finrank ℤ X = [F : ℚ]`
   (purely toric Tate cusp).
3. In the rank-`g` case, `X ≃ₗ[𝓞_F] 𝔞` for a nonzero fractional ideal `𝔞`, and its `ℤ`-dual
   `Hom_ℤ(𝔞, ℤ)` with its natural `𝓞_F`-action is `𝓞_F`-isomorphic to `dualFractionalIdeal 𝔞`.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F]

/-- The `ℤ`-dual `Hom_ℤ(M, ℤ)` of an `𝓞_F`-module `M`, equipped with its canonical
`𝓞_F`-module structure `(c • φ) m = φ (c • m)`. -/
structure RMIntDual (F : Type) [Field F] [NumberField F] (M : Type*) [AddCommGroup M]
    [Module (𝓞 F) M] where
  toLinearMap : M →ₗ[ℤ] ℤ

namespace RMIntDual
variable {M : Type*} [AddCommGroup M] [Module (𝓞 F) M]

@[ext] theorem ext {φ ψ : RMIntDual F M} (h : φ.toLinearMap = ψ.toLinearMap) : φ = ψ := by
  cases φ; cases ψ; congr

instance instAddCommGroup : AddCommGroup (RMIntDual F M) where
  zero := ⟨0⟩
  add φ ψ := ⟨φ.toLinearMap + ψ.toLinearMap⟩
  neg φ := ⟨-φ.toLinearMap⟩
  sub φ ψ := ⟨φ.toLinearMap - ψ.toLinearMap⟩
  nsmul n φ := ⟨n • φ.toLinearMap⟩
  zsmul n φ := ⟨n • φ.toLinearMap⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  add_comm _ _ := ext (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n φ := ext <| by ext m; change ((n : ℤ) + 1) • φ.toLinearMap m = (n : ℤ) • φ.toLinearMap m + φ.toLinearMap m; rw [add_zsmul, one_zsmul]
  zsmul_neg' n φ := ext <| by ext m; change Int.negSucc n • φ.toLinearMap m = -((n.succ : ℤ) • φ.toLinearMap m); rw [negSucc_zsmul, natCast_zsmul]

instance instModule : Module (𝓞 F) (RMIntDual F M) where
  smul c φ :=
    ⟨{ toFun := fun m ↦ φ.toLinearMap (c • m)
       map_add' := fun x y ↦ by rw [smul_add, map_add]
       map_smul' := fun k m ↦ by
         change φ.toLinearMap (c • (k • m)) = k • φ.toLinearMap (c • m)
         rw [show c • (k • m) = k • (c • m) from map_zsmul (LinearMap.lsmul (𝓞 F) M c) k m, map_zsmul] }⟩
  one_smul φ := ext <| by ext m; change φ.toLinearMap ((1 : 𝓞 F) • m) = _; rw [one_smul]
  mul_smul c d φ := ext <| by ext m; change φ.toLinearMap ((c * d) • m) = φ.toLinearMap (d • (c • m)); rw [mul_comm c d, mul_smul]
  smul_zero _ := ext <| by ext m; rfl
  smul_add _ _ _ := ext <| by ext m; rfl
  add_smul c d φ := ext <| by ext m; change φ.toLinearMap ((c + d) • m) = φ.toLinearMap (c • m) + φ.toLinearMap (d • m); rw [add_smul, map_add]
  zero_smul φ := ext <| by ext m; change φ.toLinearMap ((0 : 𝓞 F) • m) = 0; rw [zero_smul, map_zero]
end RMIntDual

omit [NumberField F] in
private lemma instIsScalarTower_int_ringOfIntegers (X : Type*) [AddCommGroup X] [Module (𝓞 F) X] :
    IsScalarTower ℤ (𝓞 F) X where
  smul_assoc k c x := by
    rw [Algebra.smul_def, mul_smul]
    change (k : 𝓞 F) • (c • x) = k • (c • x)
    rw [Int.cast_smul_eq_zsmul]

private lemma exists_mul_eq_int (c : (𝓞 F)⁰) :
    ∃ (a : 𝓞 F) (m : ℤ⁰), a * c.1 = (m : 𝓞 F) := by
  have hcF : (c.1 : F) ≠ 0 := fun h ↦ nonZeroDivisors.coe_ne_zero c (Subtype.ext h)
  obtain ⟨⟨m, hm⟩, hm_int⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (R := ℤ) (Rₘ := ℚ) (S := F) ℤ⁰ (c.1 : F)⁻¹ (Algebra.IsIntegral.isIntegral _)
  refine ⟨⟨m • (c.1 : F)⁻¹, hm_int⟩, ⟨m, hm⟩, Subtype.ext ?_⟩
  change (m • (c.1 : F)⁻¹) * (c.1 : F) = (m : F)
  rw [zsmul_eq_mul, mul_assoc, inv_mul_cancel₀ hcF, mul_one]

private lemma isTorsionFree_ringOfIntegers (X : Type*) [AddCommGroup X] [Module (𝓞 F) X]
    [Module.IsTorsionFree ℤ X] : Module.IsTorsionFree (𝓞 F) X := by
  have := instIsScalarTower_int_ringOfIntegers (F := F) X
  refine ⟨fun {c} hc {x y} hxy ↦ ?_⟩
  have hc0 : c ≠ 0 := hc.ne_zero
  obtain ⟨a, m, hac⟩ := exists_mul_eq_int (F := F) ⟨c, mem_nonZeroDivisors_of_ne_zero hc0⟩
  have hm_eq : (m : ℤ) • x = (m : ℤ) • y := by
    simp_rw [← Int.cast_smul_eq_zsmul (𝓞 F), ← hac, mul_smul]
    exact congrArg (a • ·) hxy
  exact smul_right_injective X (nonZeroDivisors.coe_ne_zero m) hm_eq

private lemma isLocalizedModule_int_localizedModule (X : Type*) [AddCommGroup X] [Module (𝓞 F) X] :
    IsLocalizedModule ℤ⁰ ((LocalizedModule.mkLinearMap (𝓞 F)⁰ X).restrictScalars ℤ) where
  map_units k := by
    have := instIsScalarTower_int_ringOfIntegers (F := F) (LocalizedModule (𝓞 F)⁰ X)
    have hk : (k : 𝓞 F) ∈ (𝓞 F)⁰ :=
      mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero k))
    obtain ⟨u, hu⟩ :=
      IsLocalizedModule.map_units (LocalizedModule.mkLinearMap (𝓞 F)⁰ X) ⟨(k : 𝓞 F), hk⟩
    refine ⟨⟨algebraMap ℤ (Module.End ℤ (LocalizedModule (𝓞 F)⁰ X)) k.1,
      u.inv.restrictScalars ℤ, LinearMap.ext fun x ↦ ?_, LinearMap.ext fun x ↦ ?_⟩, rfl⟩
    · have h1 := LinearMap.congr_fun u.mul_inv x
      change (k : ℤ) • u.inv x = x
      rw [← Int.cast_smul_eq_zsmul (𝓞 F)]
      change (algebraMap (𝓞 F) (Module.End (𝓞 F) (LocalizedModule (𝓞 F)⁰ X)) (k : 𝓞 F) *
        (u⁻¹ : (Module.End (𝓞 F) (LocalizedModule (𝓞 F)⁰ X))ˣ).1) x =
          (1 : Module.End (𝓞 F) (LocalizedModule (𝓞 F)⁰ X)) x
      rw [← hu]
      exact h1
    · have h2 := LinearMap.congr_fun u.inv_mul x
      change u.inv ((k : ℤ) • x) = x
      rw [← Int.cast_smul_eq_zsmul (𝓞 F)]
      change ((u⁻¹ : (Module.End (𝓞 F) (LocalizedModule (𝓞 F)⁰ X))ˣ).1 *
        algebraMap (𝓞 F) (Module.End (𝓞 F) (LocalizedModule (𝓞 F)⁰ X)) (k : 𝓞 F)) x =
          (1 : Module.End (𝓞 F) (LocalizedModule (𝓞 F)⁰ X)) x
      rw [← hu]
      exact h2
  surj y := by
    obtain ⟨⟨x, s⟩, h⟩ :=
      IsLocalizedModule.surj (𝓞 F)⁰ (LocalizedModule.mkLinearMap (𝓞 F)⁰ X) y
    obtain ⟨a, m, has⟩ := exists_mul_eq_int (F := F) s
    refine ⟨⟨a • x, m⟩, ?_⟩
    change (m : ℤ) • y = LocalizedModule.mkLinearMap (𝓞 F)⁰ X (a • x)
    have := instIsScalarTower_int_ringOfIntegers (F := F) (LocalizedModule (𝓞 F)⁰ X)
    rw [← Int.cast_smul_eq_zsmul (𝓞 F), ← has, mul_smul]
    change a • (s.1 • y) = _
    rw [← Submonoid.smul_def, h, map_smul]
  exists_of_eq {x₁ x₂} h := by
    obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := (𝓞 F)⁰) h
    obtain ⟨a, m, has⟩ := exists_mul_eq_int (F := F) s
    refine ⟨m, ?_⟩
    have := instIsScalarTower_int_ringOfIntegers (F := F) X
    change (m : ℤ) • x₁ = (m : ℤ) • x₂
    simp_rw [← Int.cast_smul_eq_zsmul (𝓞 F), ← has, mul_smul]
    exact congrArg (a • ·) hs

private lemma finrank_tower_helper (L XF : Type*) [Field L] [AddCommGroup XF]
    [Module L XF] (instAlgQL : Algebra ℚ L) (instModQXF : Module ℚ XF)
    (instSTZQ : IsScalarTower ℤ ℚ XF) (instSTQL : IsScalarTower ℚ L XF) :
    Module.finrank ℤ XF = Module.finrank L XF * Module.finrank ℚ L := by
  rw [← IsFractionRing.finrank_right_eq ℤ ℚ XF, ← Module.finrank_mul_finrank ℚ L XF, mul_comm]

private lemma finrank_int_eq_finrank_loc_mul_degree (X : Type*) [AddCommGroup X] [Module (𝓞 F) X] :
    Module.finrank ℤ X =
      Module.finrank (Localization (𝓞 F)⁰) (LocalizedModule (𝓞 F)⁰ X) * Module.finrank ℚ F := by
  let L := Localization (𝓞 F)⁰
  let XF := LocalizedModule (𝓞 F)⁰ X
  let ι : X →ₗ[ℤ] XF := (LocalizedModule.mkLinearMap (𝓞 F)⁰ X).restrictScalars ℤ
  have := isLocalizedModule_int_localizedModule (F := F) X
  have h1 : Module.finrank ℤ XF = Module.finrank ℤ X :=
    IsLocalizedModule.finrank_eq ℤ⁰ ι le_rfl
  let e : F ≃ₐ[𝓞 F] L := IsLocalization.algEquiv (𝓞 F)⁰ F L
  let instAlgQL : Algebra ℚ L := RingHom.toAlgebra (e.toRingHom.comp (algebraMap ℚ F))
  let instModQXF : Module ℚ XF := Module.compHom XF (algebraMap ℚ L)
  have instSTZQ : IsScalarTower ℤ ℚ XF := ⟨fun k q x ↦ by
    change algebraMap ℚ L (k • q) • x = (k : ℤ) • (algebraMap ℚ L q • x)
    rw [zsmul_eq_mul, map_mul, map_intCast, mul_smul, ← Int.cast_smul_eq_zsmul L]⟩
  have instSTQL : IsScalarTower ℚ L XF := ⟨fun q l x ↦ by
    change (algebraMap ℚ L q * l) • x = algebraMap ℚ L q • (l • x)
    rw [mul_smul]⟩
  have h23 := finrank_tower_helper L XF instAlgQL instModQXF instSTZQ instSTQL
  let eQ : F ≃ₗ[ℚ] L :=
    { e with
      map_smul' := fun q x ↦ by
        change e (q • x) = algebraMap ℚ L q * e x
        rw [Algebra.smul_def, map_mul]
        rfl }
  have hdeg : Module.finrank ℚ F = Module.finrank ℚ L := eQ.finrank_eq
  rw [← h1, h23, ← hdeg]

theorem finrank_int_eq_mul_degree_of_rm {X : Type*} [AddCommGroup X] [Module (𝓞 F) X]
    [Module.Finite ℤ X] [Module.IsTorsionFree ℤ X] :
    ∃ r : ℕ, Module.finrank ℤ X = r * Module.finrank ℚ F :=
  ⟨Module.finrank (Localization (𝓞 F)⁰) (LocalizedModule (𝓞 F)⁰ X),
    finrank_int_eq_finrank_loc_mul_degree (F := F) X⟩

theorem degree_dvd_finrank_int_of_rm {X : Type*} [AddCommGroup X] [Module (𝓞 F) X]
    [Module.Finite ℤ X] [Module.IsTorsionFree ℤ X] :
    Module.finrank ℚ F ∣ Module.finrank ℤ X := by
  obtain ⟨r, hr⟩ := finrank_int_eq_mul_degree_of_rm (F := F) (X := X)
  exact ⟨r, by rw [hr, mul_comm]⟩

theorem rm_toric_rank_dichotomy {X : Type*} [AddCommGroup X] [Module (𝓞 F) X]
    [Module.Finite ℤ X] [Module.IsTorsionFree ℤ X]
    (hle : Module.finrank ℤ X ≤ Module.finrank ℚ F) :
    Module.finrank ℤ X = 0 ∨ Module.finrank ℤ X = Module.finrank ℚ F := by
  obtain ⟨r, hr⟩ := finrank_int_eq_mul_degree_of_rm (F := F) (X := X)
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  rw [hr] at hle ⊢
  rcases r with _ | _ | r
  · left; simp
  · right; simp
  · exfalso; nlinarith

theorem subsingleton_of_finrank_int_eq_zero {X : Type*} [AddCommGroup X]
    [Module.Finite ℤ X] [Module.IsTorsionFree ℤ X] (h0 : Module.finrank ℤ X = 0) :
    Subsingleton X :=
  ⟨fun x y ↦ sub_eq_zero.mp <| by
    obtain ⟨a, ha, hax⟩ := Module.finrank_eq_zero_iff.mp h0 (x - y)
    exact (smul_eq_zero.mp hax).resolve_left ha⟩

theorem exists_fractionalIdeal_equiv_of_rm_rank_one {X : Type*} [AddCommGroup X]
    [Module (𝓞 F) X] [Module.Finite ℤ X] [Module.IsTorsionFree ℤ X]
    (hr : Module.finrank ℤ X = Module.finrank ℚ F) :
    ∃ 𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ,
      Nonempty (X ≃ₗ[𝓞 F] (𝔞 : FractionalIdeal (𝓞 F)⁰ F)) := by
  have := isTorsionFree_ringOfIntegers (F := F) X
  let L := Localization (𝓞 F)⁰
  let XF := LocalizedModule (𝓞 F)⁰ X
  have hfin : Module.finrank L XF = 1 := by
    have hmul := finrank_int_eq_finrank_loc_mul_degree (F := F) X
    rw [hr] at hmul
    have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
    nlinarith
  let ι : X →ₗ[𝓞 F] XF := LocalizedModule.mkLinearMap (𝓞 F)⁰ X
  have hι : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : ι x = ι 0 := by simpa using hx
    obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := (𝓞 F)⁰) (f := ι) hx'
    rw [smul_zero, Submonoid.smul_def] at hs
    exact (smul_eq_zero.mp hs).resolve_left (nonZeroDivisors.coe_ne_zero s)
  have : Module.Finite L XF := Module.finite_of_finrank_pos (by omega)
  let φ : XF ≃ₗ[L] L := LinearEquiv.ofFinrankEq XF L (by rw [hfin, Module.finrank_self])
  let e : L ≃ₐ[𝓞 F] F := IsLocalization.algEquiv (𝓞 F)⁰ L F
  let ψ : X →ₗ[𝓞 F] F :=
    (e.toLinearEquiv.restrictScalars (𝓞 F)).toLinearMap ∘ₗ
      (φ.restrictScalars (𝓞 F)).toLinearMap ∘ₗ ι
  have hψ : Function.Injective ψ :=
    e.injective.comp (φ.injective.comp hι)
  let M : Submodule (𝓞 F) F := LinearMap.range ψ
  let eM : X ≃ₗ[𝓞 F] M := LinearEquiv.ofInjective ψ hψ
  have : Module.Finite (𝓞 F) X := Module.Finite.of_restrictScalars_finite ℤ (𝓞 F) X
  have hMFG : M.FG := by
    rw [show M = Submodule.map ψ ⊤ from (Submodule.map_top ψ).symm]
    exact (Module.Finite.fg_top (R := 𝓞 F) (M := X)).map ψ
  let 𝔞₀ : FractionalIdeal (𝓞 F)⁰ F := ⟨M, FractionalIdeal.isFractional_of_fg hMFG⟩
  have : Nontrivial X := Module.nontrivial_of_finrank_pos (by rw [hr]; exact Module.finrank_pos)
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have h𝔞ne : 𝔞₀ ≠ 0 := by
    intro h0
    have hmem : ψ x ∈ (𝔞₀ : Submodule (𝓞 F) F) := ⟨x, rfl⟩
    rw [h0] at hmem
    exact hx (hψ (by simpa using hmem))
  refine ⟨Units.mk0 𝔞₀ h𝔞ne, ⟨eM⟩⟩

private noncomputable def dualPair (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (y : (dualFractionalIdeal 𝔞 : FractionalIdeal (𝓞 F)⁰ F))
    (x : (𝔞 : FractionalIdeal (𝓞 F)⁰ F)) : ℤ :=
  ((FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (Units.ne_zero 𝔞)).mp y.2 x.1 x.2).choose

private lemma dualPair_spec (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (y : (dualFractionalIdeal 𝔞 : FractionalIdeal (𝓞 F)⁰ F))
    (x : (𝔞 : FractionalIdeal (𝓞 F)⁰ F)) :
    (dualPair (F := F) 𝔞 y x : ℚ) = Algebra.trace ℚ F (y.1 * x.1) := by
  have h := ((FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (Units.ne_zero 𝔞)).mp
    y.2 x.1 x.2).choose_spec
  simpa [dualPair, algebraMap_int_eq, eq_intCast, Algebra.traceForm_apply] using h

private noncomputable def dualToRMIntDual (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (dualFractionalIdeal 𝔞 : FractionalIdeal (𝓞 F)⁰ F) →ₗ[𝓞 F]
      RMIntDual F (𝔞 : FractionalIdeal (𝓞 F)⁰ F) where
  toFun y :=
    { toLinearMap :=
        { toFun := fun x ↦ dualPair (F := F) 𝔞 y x
          map_add' := fun x₁ x₂ ↦ Int.cast_injective (α := ℚ) <| by
            simp only [Int.cast_add, dualPair_spec, Submodule.coe_add, mul_add, map_add]
          map_smul' := fun k x ↦ Int.cast_injective (α := ℚ) <| by
            simp only [RingHom.id_apply, smul_eq_mul, Int.cast_mul, dualPair_spec]
            change Algebra.trace ℚ F (y.1 * (k • x.1)) = (k : ℚ) * Algebra.trace ℚ F (y.1 * x.1)
            rw [mul_smul_comm, map_zsmul, zsmul_eq_mul] } }
  map_add' y₁ y₂ := RMIntDual.ext <| LinearMap.ext fun x ↦ Int.cast_injective (α := ℚ) <| by
    change (dualPair (F := F) 𝔞 (y₁ + y₂) x : ℚ) =
      ((dualPair (F := F) 𝔞 y₁ x + dualPair (F := F) 𝔞 y₂ x : ℤ) : ℚ)
    simp only [Int.cast_add, dualPair_spec, Submodule.coe_add, add_mul, map_add]
  map_smul' c y := RMIntDual.ext <| LinearMap.ext fun x ↦ Int.cast_injective (α := ℚ) <| by
    change (dualPair (F := F) 𝔞 (c • y) x : ℚ) = (dualPair (F := F) 𝔞 y (c • x) : ℚ)
    simp only [dualPair_spec, SetLike.val_smul, Algebra.smul_def, mul_assoc]
    rw [mul_left_comm]

theorem nonempty_rmIntDual_equiv_dualFractionalIdeal (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Nonempty (RMIntDual F (𝔞 : FractionalIdeal (𝓞 F)⁰ F) ≃ₗ[𝓞 F]
      (dualFractionalIdeal 𝔞 : FractionalIdeal (𝓞 F)⁰ F)) := by
  let b := NumberField.basisOfFractionalIdeal F 𝔞
  have hb_mem : ∀ i, b i ∈ (𝔞 : FractionalIdeal (𝓞 F)⁰ F) := fun i ↦ by
    dsimp only [b]
    rw [NumberField.basisOfFractionalIdeal_apply]
    exact (NumberField.fractionalIdealBasis F 𝔞.val i).2
  have hΦ_inj : Function.Injective (dualToRMIntDual (F := F) 𝔞) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    ext
    refine (traceForm_nondegenerate ℚ F).1 y.1 fun z ↦ ?_
    rw [← Module.Basis.sum_repr b z, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, Algebra.traceForm_apply, ← dualPair_spec (F := F) 𝔞 y ⟨b i, hb_mem i⟩]
    have h0 : dualPair (F := F) 𝔞 y ⟨b i, hb_mem i⟩ = 0 :=
      congrArg (fun f : RMIntDual F _ ↦ f.toLinearMap ⟨b i, hb_mem i⟩) hy
    rw [h0, Int.cast_zero, mul_zero]
  have hΦ_surj : Function.Surjective (dualToRMIntDual (F := F) 𝔞) := by
    intro φ
    let ψ : F →ₗ[ℚ] ℚ := b.constr ℚ fun i ↦ (φ.toLinearMap ⟨b i, hb_mem i⟩ : ℚ)
    let y : F := ((Algebra.traceForm ℚ F).toDual (traceForm_nondegenerate ℚ F)).symm ψ
    have hy_basis : ∀ i, Algebra.trace ℚ F (y * b i) = (φ.toLinearMap ⟨b i, hb_mem i⟩ : ℚ) :=
      fun i ↦ by
        rw [← Algebra.traceForm_apply, LinearMap.BilinForm.apply_toDual_symm_apply]
        exact b.constr_basis ℚ _ i
    have hy_all : ∀ (x : F) (hx : x ∈ (𝔞 : FractionalIdeal (𝓞 F)⁰ F)),
        Algebra.trace ℚ F (y * x) = (φ.toLinearMap ⟨x, hx⟩ : ℚ) := by
      intro x hx
      have hspan : x ∈ Submodule.span ℤ (Set.range b) :=
        (NumberField.mem_span_basisOfFractionalIdeal F).mpr hx
      induction hspan using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨i, rfl⟩ := hu
        exact hy_basis i
      | zero =>
        rw [mul_zero, map_zero]
        exact congrArg ((↑) : ℤ → ℚ) (φ.toLinearMap.map_zero).symm
      | add u v hu hv ihu ihv =>
        have hu' : u ∈ (𝔞 : FractionalIdeal (𝓞 F)⁰ F) :=
          (NumberField.mem_span_basisOfFractionalIdeal F).mp hu
        have hv' : v ∈ (𝔞 : FractionalIdeal (𝓞 F)⁰ F) :=
          (NumberField.mem_span_basisOfFractionalIdeal F).mp hv
        rw [mul_add, map_add, ihu hu', ihv hv', ← Int.cast_add,
          ← φ.toLinearMap.map_add ⟨u, hu'⟩ ⟨v, hv'⟩]
        rfl
      | smul k u hu ihu =>
        have hu' : u ∈ (𝔞 : FractionalIdeal (𝓞 F)⁰ F) :=
          (NumberField.mem_span_basisOfFractionalIdeal F).mp hu
        rw [mul_smul_comm, map_zsmul, ihu hu', zsmul_eq_mul, ← Int.cast_mul]
        congr 1
        rw [← smul_eq_mul, ← map_zsmul φ.toLinearMap k ⟨u, hu'⟩]
        rfl
    have hy_mem : y ∈ (dualFractionalIdeal 𝔞 : FractionalIdeal (𝓞 F)⁰ F) := by
      change y ∈ FractionalIdeal.dual ℤ ℚ (𝔞 : FractionalIdeal (𝓞 F)⁰ F)
      rw [FractionalIdeal.mem_dual (Units.ne_zero 𝔞)]
      intro x hx
      exact ⟨φ.toLinearMap ⟨x, hx⟩, by simpa [Algebra.traceForm_apply] using (hy_all x hx).symm⟩
    refine ⟨⟨y, hy_mem⟩, RMIntDual.ext <| LinearMap.ext fun x ↦ Int.cast_injective (α := ℚ) ?_⟩
    change (dualPair (F := F) 𝔞 ⟨y, hy_mem⟩ x : ℚ) = (φ.toLinearMap x : ℚ)
    rw [dualPair_spec, hy_all x.1 x.2]
  exact ⟨(LinearEquiv.ofBijective (dualToRMIntDual (F := F) 𝔞) ⟨hΦ_inj, hΦ_surj⟩).symm⟩

theorem rm_semistable_dim_dichotomy {t a : ℕ} (hsum : t + a = Module.finrank ℚ F)
    (hdvd : Module.finrank ℚ F ∣ t) :
    (t = 0 ∧ a = Module.finrank ℚ F) ∨ (t = Module.finrank ℚ F ∧ a = 0) := by
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  obtain ⟨k, hk⟩ := hdvd
  rcases k with _ | _ | k
  · left; omega
  · right; omega
  · exfalso; rw [hk] at hsum; nlinarith

end Lib.HilbertModularForms.Geometry.Engine
