module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLocEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.TwistedField
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI

/-!
# Compatibility & Clear-Denominator Lemmas for `OrbitK1LocRing` (`GlobalEval/OrbitLocCompat`)

1. `exists_clearDenom_orbitCompositum`: writes any element of `OrbitCompositumRing` as a quotient
   `∑ c_i ⊗ₜ e_i / d` over an affine open `U_V`.
2. `orbitK1LocTensorEval_eq_of_le`: restriction compatibility of `orbitK1LocTensorEval` across
   nested affine opens `U_V' ≤ U_V`.
3. `orbitK1LocTensorEval_act`: `OrbitG0`-equivariance of `orbitK1LocTensorEval` along
   `orbitK1Act h`.
4. `orbitK1Pt_orbitCore`: invariance of `orbitK1Pt` under `orbitCore M 𝔫 c₀`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  New New.PointFn New.Variety
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section OrbitLocCompat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)

/-- Clears denominators of any element `x : OrbitCompositumRing` on a nonempty affine open `U_V`. -/
theorem exists_clearDenom_orbitCompositum
    (U_V : (orbitK1μ M 𝔫 c₀).Opens) [Nonempty U_V] (hU_V : IsAffineOpen U_V)
    (x : OrbitCompositumRing M 𝔫 c₀) :
    ∃ (d : Γ(orbitK1μ M 𝔫 c₀, U_V)) (_hd : d ≠ 0) (n : ℕ)
      (c : Fin n → Γ(orbitK1μ M 𝔫 c₀, U_V)) (e : Fin n → OrbitEcyc M 𝔫),
      ∀ (τ : HilbertHalfSpace F) (hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V)
        (_hd_ne : PointFn.ofSection d (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) ≠ 0),
        letI : IsDomain M.OGlob := M.isDomain_OGlob
        letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
        letI : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) :=
          orbitK1LocKGlobAlg M 𝔫 c₀ U_V τ hτV
        ∃ xA : OrbitK1LocRing M 𝔫 c₀ U_V τ hτV ⊗[M.KGlob] OrbitEcyc M 𝔫,
          orbitK1LocTensorIncl M 𝔫 c₀ U_V hU_V τ hτV xA = x ∧
          orbitK1LocTensorEval M 𝔫 c₀ U_V τ hτV xA =
            (∑ i : Fin n, PointFn.ofSection (c i) (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) *
              orbitEcycToComplex M 𝔫 (e i)) /
              PointFn.ofSection d (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (orbitK1μ M 𝔫 c₀).functionField := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  let : Algebra M.KGlob ℂ := (orbitKGlobToComplex M).toAlgebra
  have : IsFractionRing Γ(orbitK1μ M 𝔫 c₀, U_V) (orbitK1μ M 𝔫 c₀).functionField :=
    functionField_isFractionRing_of_isAffineOpen _ U_V hU_V
  induction x using TensorProduct.inductionOn with
  | tmul a e₀ =>
    obtain ⟨⟨c₀_s, d₀⟩, hd₀⟩ := IsLocalization.surj (nonZeroDivisors Γ(orbitK1μ M 𝔫 c₀, U_V)) a
    refine ⟨d₀.1, nonZeroDivisors.ne_zero d₀.2, 1, fun _ ↦ c₀_s, fun _ ↦ e₀,
      fun τ hτV hd_ne ↦ ?_⟩
    let : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) := orbitK1LocKGlobAlg M 𝔫 c₀ U_V τ hτV
    let d_sub : orbitK1NonzeroSubmonoid M 𝔫 c₀ U_V τ hτV := ⟨d₀.1, hd_ne⟩
    refine ⟨IsLocalization.mk' (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) c₀_s d_sub ⊗ₜ[M.KGlob] e₀,
      ?_, ?_⟩
    · rw [orbitK1LocTensorIncl, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      congr 1
      have hmk : orbitK1LocToFuncField M 𝔫 c₀ U_V hU_V τ hτV
          (IsLocalization.mk' (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) c₀_s d_sub) *
          ((orbitK1μ M 𝔫 c₀).germToFunctionField U_V).hom d₀.1 =
          ((orbitK1μ M 𝔫 c₀).germToFunctionField U_V).hom c₀_s := by
        rw [← orbitK1LocToFuncField_algebraMap M 𝔫 c₀ U_V hU_V τ hτV d₀.1, ← map_mul,
          IsLocalization.mk'_spec, orbitK1LocToFuncField_algebraMap]
      have hd_neK : ((orbitK1μ M 𝔫 c₀).germToFunctionField U_V).hom d₀.1 ≠ 0 :=
        (IsLocalization.map_units _ d₀).ne_zero
      exact mul_right_cancel₀ hd_neK (hmk.trans hd₀.symm)
    · rw [orbitK1LocTensorEval, Algebra.TensorProduct.lift_tmul, Finset.univ_unique,
        Finset.sum_singleton]
      have hmk : orbitK1LocEval M 𝔫 c₀ U_V τ hτV
          (IsLocalization.mk' (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) c₀_s d_sub) *
          PointFn.ofSection d₀.1 (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) =
          PointFn.ofSection c₀_s (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) := by
        rw [← orbitK1LocEval_algebraMap M 𝔫 c₀ U_V τ hτV d₀.1, ← map_mul,
          IsLocalization.mk'_spec, orbitK1LocEval_algebraMap]
      change orbitK1LocEval M 𝔫 c₀ U_V τ hτV _ * orbitEcycToComplex M 𝔫 e₀ = _
      rw [eq_div_of_mul_eq hd_ne hmk, div_mul_eq_mul_div]
  | add x₁ x₂ ih₁ ih₂ =>
    obtain ⟨d₁, hd₁, n₁, c₁, e₁, h₁⟩ := ih₁
    obtain ⟨d₂, hd₂, n₂, c₂, e₂, h₂⟩ := ih₂
    let c : Fin (n₁ + n₂) → Γ(orbitK1μ M 𝔫 c₀, U_V) :=
      Fin.append (fun i ↦ d₂ * c₁ i) (fun j ↦ d₁ * c₂ j)
    let e : Fin (n₁ + n₂) → OrbitEcyc M 𝔫 := Fin.append e₁ e₂
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, n₁ + n₂, c, e, fun τ hτV hd_ne ↦ ?_⟩
    have hmul : PointFn.ofSection (d₁ * d₂) (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) =
        PointFn.ofSection d₁ (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) *
          PointFn.ofSection d₂ (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) := by
      rw [ofSection_eq hτV, map_mul, ← ofSection_eq hτV, ← ofSection_eq hτV]
    rw [hmul] at hd_ne
    obtain ⟨xA₁, hx₁_incl, hx₁_ev⟩ := h₁ τ hτV (left_ne_zero_of_mul hd_ne)
    obtain ⟨xA₂, hx₂_incl, hx₂_ev⟩ := h₂ τ hτV (right_ne_zero_of_mul hd_ne)
    refine ⟨xA₁ + xA₂, by rw [map_add, hx₁_incl, hx₂_incl], ?_⟩
    rw [map_add, hx₁_ev, hx₂_ev, hmul, Fin.sum_univ_add]
    have hL : ∑ i : Fin n₁, PointFn.ofSection (c (Fin.castAdd n₂ i)) (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) *
        orbitEcycToComplex M 𝔫 (e (Fin.castAdd n₂ i)) =
        PointFn.ofSection d₂ (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) *
          ∑ i : Fin n₁, PointFn.ofSection (c₁ i) (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) *
            orbitEcycToComplex M 𝔫 (e₁ i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [c, e, Fin.append_left]
      rw [ofSection_eq hτV, map_mul, ← ofSection_eq hτV, ← ofSection_eq hτV, mul_assoc]
    have hR : ∑ j : Fin n₂, PointFn.ofSection (c (Fin.natAdd n₁ j)) (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) *
        orbitEcycToComplex M 𝔫 (e (Fin.natAdd n₁ j)) =
        PointFn.ofSection d₁ (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) *
          ∑ j : Fin n₂, PointFn.ofSection (c₂ j) (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) *
            orbitEcycToComplex M 𝔫 (e₂ j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [c, e, Fin.append_right]
      rw [ofSection_eq hτV, map_mul, ← ofSection_eq hτV, ← ofSection_eq hτV, mul_assoc]
    rw [hL, hR]; field_simp [left_ne_zero_of_mul hd_ne, right_ne_zero_of_mul hd_ne]

/-- Restriction compatibility of `orbitK1LocTensorEval` across nested affine opens `U_V' ≤ U_V`. -/
theorem orbitK1LocTensorEval_eq_of_le {U_V' U_V : (orbitK1μ M 𝔫 c₀).Opens}
    [Nonempty U_V'] [Nonempty U_V] (hU_V' : IsAffineOpen U_V') (hU_V : IsAffineOpen U_V)
    (hle : U_V' ≤ U_V) {τ : HilbertHalfSpace F} (hτV' : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V')
    (xA : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
      letI : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V τ (hτV'.mono hle)) :=
        orbitK1LocKGlobAlg M 𝔫 c₀ U_V τ (hτV'.mono hle)
      OrbitK1LocRing M 𝔫 c₀ U_V τ (hτV'.mono hle) ⊗[M.KGlob] OrbitEcyc M 𝔫)
    (xA' : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
      letI : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V' τ hτV') :=
        orbitK1LocKGlobAlg M 𝔫 c₀ U_V' τ hτV'
      OrbitK1LocRing M 𝔫 c₀ U_V' τ hτV' ⊗[M.KGlob] OrbitEcyc M 𝔫)
    (hinc : orbitK1LocTensorIncl M 𝔫 c₀ U_V hU_V τ (hτV'.mono hle) xA =
      orbitK1LocTensorIncl M 𝔫 c₀ U_V' hU_V' τ hτV' xA') :
    orbitK1LocTensorEval M 𝔫 c₀ U_V τ (hτV'.mono hle) xA =
      orbitK1LocTensorEval M 𝔫 c₀ U_V' τ hτV' xA' := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (orbitK1μ M 𝔫 c₀).functionField := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  let : Algebra M.KGlob ℂ := (orbitKGlobToComplex M).toAlgebra
  let : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V τ (hτV'.mono hle)) :=
    orbitK1LocKGlobAlg M 𝔫 c₀ U_V τ (hτV'.mono hle)
  let : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V' τ hτV') :=
    orbitK1LocKGlobAlg M 𝔫 c₀ U_V' τ hτV'
  let res : Γ(orbitK1μ M 𝔫 c₀, U_V) →+* Γ(orbitK1μ M 𝔫 c₀, U_V') :=
    ((orbitK1μ M 𝔫 c₀).presheaf.map (homOfLE hle).op).hom
  let ρ0 : OrbitK1LocRing M 𝔫 c₀ U_V τ (hτV'.mono hle) →+* OrbitK1LocRing M 𝔫 c₀ U_V' τ hτV' :=
    IsLocalization.lift (M := orbitK1NonzeroSubmonoid M 𝔫 c₀ U_V τ (hτV'.mono hle))
      (g := (algebraMap Γ(orbitK1μ M 𝔫 c₀, U_V') (OrbitK1LocRing M 𝔫 c₀ U_V' τ hτV')).comp res)
      fun y ↦ IsLocalization.map_units (OrbitK1LocRing M 𝔫 c₀ U_V' τ hτV')
        (⟨res y.1, by
          change PointFn.ofSection _ (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) ≠ 0
          rw [ofSection_map (s := y.1) (homOfLE hle).op hτV']; exact y.2⟩ :
          orbitK1NonzeroSubmonoid M 𝔫 c₀ U_V' τ hτV')
  let ρ : OrbitK1LocRing M 𝔫 c₀ U_V τ (hτV'.mono hle) →ₐ[M.KGlob]
      OrbitK1LocRing M 𝔫 c₀ U_V' τ hτV' :=
    { toRingHom := ρ0
      commutes' := fun k ↦ by
        have hcomp : ρ0.comp (algebraMap M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V τ (hτV'.mono hle))) =
            algebraMap M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V' τ hτV') := by
          refine IsLocalization.ringHom_ext (nonZeroDivisors M.OGlob) ?_
          ext r
          change ρ0 (IsLocalization.lift _ (algebraMap M.OGlob M.KGlob r)) =
            IsLocalization.lift _ (algebraMap M.OGlob M.KGlob r)
          rw [IsLocalization.lift_eq, IsLocalization.lift_eq]
          change ρ0 (algebraMap Γ(orbitK1μ M 𝔫 c₀, U_V) _ (orbitK1BaseSecHom M 𝔫 c₀ U_V r)) =
            algebraMap Γ(orbitK1μ M 𝔫 c₀, U_V') _ (orbitK1BaseSecHom M 𝔫 c₀ U_V' r)
          rw [IsLocalization.lift_eq, RingHom.comp_apply]
          congr 1
          change (((Scheme.ΓSpecIso (.of M.OGlob)).inv ≫
              (orbitK1Base M 𝔫 c₀ (muLine P 𝔫)).appLE ⊤ U_V le_top) ≫
              (orbitK1μ M 𝔫 c₀).presheaf.map (homOfLE hle).op) r = _
          dsimp only [orbitK1BaseSecHom, Scheme.Hom.appLE]
          rw [Category.assoc, Category.assoc, ← Functor.map_comp]; rfl
        exact RingHom.congr_fun hcomp k }
  let ρT := Algebra.TensorProduct.map ρ (AlgHom.id M.KGlob (OrbitEcyc M 𝔫))
  have hρ_inc : ∀ z, orbitK1LocTensorIncl M 𝔫 c₀ U_V' hU_V' τ hτV' (ρT z) =
      orbitK1LocTensorIncl M 𝔫 c₀ U_V hU_V τ (hτV'.mono hle) z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
    | tmul a e =>
      simp only [ρT, orbitK1LocTensorIncl, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      congr 1
      have hcomp : (orbitK1LocToFuncField M 𝔫 c₀ U_V' hU_V' τ hτV').toRingHom.comp ρ0 =
          (orbitK1LocToFuncField M 𝔫 c₀ U_V hU_V τ (hτV'.mono hle)).toRingHom := by
        refine IsLocalization.ringHom_ext (orbitK1NonzeroSubmonoid M 𝔫 c₀ U_V τ (hτV'.mono hle)) ?_
        ext s
        change orbitK1LocToFuncField M 𝔫 c₀ U_V' hU_V' τ hτV' (ρ0 (algebraMap _ _ s)) =
          orbitK1LocToFuncField M 𝔫 c₀ U_V hU_V τ (hτV'.mono hle) (algebraMap _ _ s)
        rw [IsLocalization.lift_eq, RingHom.comp_apply, orbitK1LocToFuncField_algebraMap,
          orbitK1LocToFuncField_algebraMap]
        exact ConcreteCategory.congr_hom ((orbitK1μ M 𝔫 c₀).presheaf.germ_res (homOfLE hle)
          (genericPoint _) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U_V')) s
      exact RingHom.congr_fun hcomp a
  have hρ_ev : ∀ z, orbitK1LocTensorEval M 𝔫 c₀ U_V' τ hτV' (ρT z) =
      orbitK1LocTensorEval M 𝔫 c₀ U_V τ (hτV'.mono hle) z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
    | tmul a e =>
      simp only [ρT, orbitK1LocTensorEval, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.lift_tmul]
      congr 1
      have hcomp : (orbitK1LocEval M 𝔫 c₀ U_V' τ hτV').toRingHom.comp ρ0 =
          (orbitK1LocEval M 𝔫 c₀ U_V τ (hτV'.mono hle)).toRingHom := by
        refine IsLocalization.ringHom_ext (orbitK1NonzeroSubmonoid M 𝔫 c₀ U_V τ (hτV'.mono hle)) ?_
        ext s
        change orbitK1LocEval M 𝔫 c₀ U_V' τ hτV' (ρ0 (algebraMap _ _ s)) =
          orbitK1LocEval M 𝔫 c₀ U_V τ (hτV'.mono hle) (algebraMap _ _ s)
        rw [IsLocalization.lift_eq, RingHom.comp_apply, orbitK1LocEval_algebraMap,
          orbitK1LocEval_algebraMap]
        exact ofSection_map (s := s) (homOfLE hle).op hτV'
      exact RingHom.congr_fun hcomp a
  have hxeq : ρT xA = xA' :=
    orbitK1LocTensorIncl_injective M 𝔫 c₀ U_V' hU_V' τ hτV' ((hρ_inc xA).trans hinc)
  rw [← hρ_ev xA, hxeq]

/-- `OrbitG0`-equivariance of `orbitK1LocTensorEval` along `orbitK1Act h`. -/
theorem orbitK1LocTensorEval_act (h : OrbitG0 M 𝔫 c₀) (U_V : (orbitK1μ M 𝔫 c₀).Opens)
    [Nonempty U_V] (hU_V : IsAffineOpen U_V) (τ : HilbertHalfSpace F)
    (hτV : LandsIn (orbitK1Pt M 𝔫 c₀ ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ)) U_V)
    (xA : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
      letI : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V
        ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ) hτV) :=
        orbitK1LocKGlobAlg M 𝔫 c₀ U_V _ hτV
      OrbitK1LocRing M 𝔫 c₀ U_V ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ) hτV ⊗[M.KGlob]
        OrbitEcyc M 𝔫) :
    let σV := (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h).asIso.hom
    let U_V' : (orbitK1μ M 𝔫 c₀).Opens := σV ⁻¹ᵁ U_V
    have hτV' : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V' := by
      have hpt : orbitK1Pt M 𝔫 c₀ τ ≫ σV = orbitK1Pt M 𝔫 c₀ ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ) :=
        congrArg Over.Hom.left (orbitK1ActOver_point M 𝔫 c₀ (muLine P 𝔫) h τ)
      exact landsIn_iff_mem.mpr (by
        change σV (orbitK1Pt M 𝔫 c₀ τ specCPt) ∈ U_V
        rw [← Scheme.Hom.comp_apply, hpt]; exact landsIn_iff_mem.mp hτV)
    have hU_V' : IsAffineOpen U_V' := hU_V.preimage_of_isIso σV
    haveI : Nonempty U_V' := ⟨⟨orbitK1Pt M 𝔫 c₀ τ specCPt, landsIn_iff_mem.mp hτV'⟩⟩
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
    letI : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V' τ hτV') :=
      orbitK1LocKGlobAlg M 𝔫 c₀ U_V' τ hτV'
    ∀ xA' : OrbitK1LocRing M 𝔫 c₀ U_V' τ hτV' ⊗[M.KGlob] OrbitEcyc M 𝔫,
      orbitK1LocTensorIncl M 𝔫 c₀ U_V' hU_V' τ hτV' xA' =
        orbitCompositumG0Aut M 𝔫 c₀ h (orbitK1LocTensorIncl M 𝔫 c₀ U_V hU_V _ hτV xA) →
      orbitK1LocTensorEval M 𝔫 c₀ U_V' τ hτV' xA' =
        orbitK1LocTensorEval M 𝔫 c₀ U_V _ hτV xA := by
  intro σV U_V' hτV' hU_V' xA' hinc
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (orbitK1μ M 𝔫 c₀).functionField := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  let : Algebra M.KGlob ℂ := (orbitKGlobToComplex M).toAlgebra
  let : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V _ hτV) := orbitK1LocKGlobAlg M 𝔫 c₀ U_V _ hτV
  let : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V' τ hτV') := orbitK1LocKGlobAlg M 𝔫 c₀ U_V' τ hτV'
  have hpt : orbitK1Pt M 𝔫 c₀ τ ≫ σV = orbitK1Pt M 𝔫 c₀ ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ) :=
    congrArg Over.Hom.left (orbitK1ActOver_point M 𝔫 c₀ (muLine P 𝔫) h τ)
  have hσ_app : σV.app U_V = σV.appLE U_V U_V' le_rfl := by
    dsimp only [Scheme.Hom.appLE]
    rw [Subsingleton.elim (homOfLE (le_rfl : U_V' ≤ σV ⁻¹ᵁ U_V)) (𝟙 _), op_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  let ρ0 : OrbitK1LocRing M 𝔫 c₀ U_V _ hτV →+* OrbitK1LocRing M 𝔫 c₀ U_V' τ hτV' :=
    IsLocalization.lift (M := orbitK1NonzeroSubmonoid M 𝔫 c₀ U_V _ hτV)
      (g := (algebraMap Γ(orbitK1μ M 𝔫 c₀, U_V') (OrbitK1LocRing M 𝔫 c₀ U_V' τ hτV')).comp (σV.app U_V).hom)
      fun y ↦ IsLocalization.map_units (OrbitK1LocRing M 𝔫 c₀ U_V' τ hτV')
        (⟨σV.app U_V y.1, by
          change PointFn.ofSection (σV.app U_V y.1) (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) ≠ 0
          rw [hσ_app, PointFn.ofSection_appLE (x := orbitK1Pt M 𝔫 c₀ τ) σV le_rfl y.1 hτV', hpt]
          exact y.2⟩ :
          orbitK1NonzeroSubmonoid M 𝔫 c₀ U_V' τ hτV')
  let ρ : OrbitK1LocRing M 𝔫 c₀ U_V _ hτV →ₐ[M.KGlob] OrbitK1LocRing M 𝔫 c₀ U_V' τ hτV' :=
    { toRingHom := ρ0
      commutes' := fun k ↦ by
        have hcomp : ρ0.comp (algebraMap M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V _ hτV)) =
            algebraMap M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V' τ hτV') := by
          refine IsLocalization.ringHom_ext (nonZeroDivisors M.OGlob) ?_
          ext r
          change ρ0 (IsLocalization.lift _ (algebraMap M.OGlob M.KGlob r)) =
            IsLocalization.lift _ (algebraMap M.OGlob M.KGlob r)
          rw [IsLocalization.lift_eq, IsLocalization.lift_eq]
          change ρ0 (algebraMap Γ(orbitK1μ M 𝔫 c₀, U_V) _ (orbitK1BaseSecHom M 𝔫 c₀ U_V r)) =
            algebraMap Γ(orbitK1μ M 𝔫 c₀, U_V') _ (orbitK1BaseSecHom M 𝔫 c₀ U_V' r)
          rw [IsLocalization.lift_eq, RingHom.comp_apply]
          congr 1
          change (((Scheme.ΓSpecIso (.of M.OGlob)).inv ≫
              (orbitK1Base M 𝔫 c₀ (muLine P 𝔫)).appLE ⊤ U_V le_top) ≫ σV.app U_V) r = _
          rw [Category.assoc]
          have hover : σV ≫ orbitK1Base M 𝔫 c₀ (muLine P 𝔫) = orbitK1Base M 𝔫 c₀ (muLine P 𝔫) :=
            Over.w (orbitK1ActOver M 𝔫 c₀ (muLine P 𝔫) h)
          have h1 : (orbitK1Base M 𝔫 c₀ (muLine P 𝔫)).appLE ⊤ U_V le_top ≫ σV.app U_V =
              (σV ≫ orbitK1Base M 𝔫 c₀ (muLine P 𝔫)).appLE ⊤ U_V' le_top := by
            rw [hσ_app]
            exact Scheme.Hom.appLE_comp_appLE σV (orbitK1Base M 𝔫 c₀ (muLine P 𝔫)) _ _ _ le_top le_rfl
          have hcongr : ∀ {a b : orbitK1μ M 𝔫 c₀ ⟶ Spec (.of M.OGlob)} (_ : a = b),
              a.appLE ⊤ U_V' le_top = b.appLE ⊤ U_V' le_top := by rintro _ _ rfl; rfl
          rw [h1, hcongr hover]; rfl
        exact RingHom.congr_fun hcomp k }
  let ρT := Algebra.TensorProduct.map ρ (AlgHom.id M.KGlob (OrbitEcyc M 𝔫))
  have hρ_inc : ∀ z, orbitK1LocTensorIncl M 𝔫 c₀ U_V' hU_V' τ hτV' (ρT z) =
      orbitCompositumG0Aut M 𝔫 c₀ h (orbitK1LocTensorIncl M 𝔫 c₀ U_V hU_V _ hτV z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add a b iha ihb => rw [map_add, map_add, map_add, map_add, iha, ihb]
    | tmul a e =>
      simp only [ρT, orbitK1LocTensorIncl, orbitCompositumG0Aut, Algebra.TensorProduct.congr,
        AlgEquiv.ofAlgHom_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      congr 1
      have hcomp : (orbitK1LocToFuncField M 𝔫 c₀ U_V' hU_V' τ hτV').toRingHom.comp ρ0 =
          (orbitK1G0Aut M 𝔫 c₀ h).toRingHom.comp
            (orbitK1LocToFuncField M 𝔫 c₀ U_V hU_V _ hτV).toRingHom := by
        refine IsLocalization.ringHom_ext (orbitK1NonzeroSubmonoid M 𝔫 c₀ U_V _ hτV) ?_
        ext s
        change orbitK1LocToFuncField M 𝔫 c₀ U_V' hU_V' τ hτV' (ρ0 (algebraMap _ _ s)) =
          dominantFunctionFieldMap σV (orbitK1LocToFuncField M 𝔫 c₀ U_V hU_V _ hτV (algebraMap _ _ s))
        rw [IsLocalization.lift_eq, RingHom.comp_apply, orbitK1LocToFuncField_algebraMap,
          orbitK1LocToFuncField_algebraMap]
        exact (ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap σV U_V) s).symm
      exact RingHom.congr_fun hcomp a
  have hρ_ev : ∀ z, orbitK1LocTensorEval M 𝔫 c₀ U_V' τ hτV' (ρT z) =
      orbitK1LocTensorEval M 𝔫 c₀ U_V _ hτV z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
    | tmul a e =>
      simp only [ρT, orbitK1LocTensorEval, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.lift_tmul]
      congr 1
      have hcomp : (orbitK1LocEval M 𝔫 c₀ U_V' τ hτV').toRingHom.comp ρ0 =
          (orbitK1LocEval M 𝔫 c₀ U_V _ hτV).toRingHom := by
        refine IsLocalization.ringHom_ext (orbitK1NonzeroSubmonoid M 𝔫 c₀ U_V _ hτV) ?_
        ext s
        change orbitK1LocEval M 𝔫 c₀ U_V' τ hτV' (ρ0 (algebraMap _ _ s)) =
          orbitK1LocEval M 𝔫 c₀ U_V _ hτV (algebraMap _ _ s)
        rw [IsLocalization.lift_eq, RingHom.comp_apply, orbitK1LocEval_algebraMap,
          orbitK1LocEval_algebraMap]
        change PointFn.ofSection (σV.app U_V s) (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) = _
        rw [hσ_app, PointFn.ofSection_appLE (x := orbitK1Pt M 𝔫 c₀ τ) σV le_rfl s hτV', hpt]
      exact RingHom.congr_fun hcomp a
  have hxeq : xA' = ρT xA :=
    orbitK1LocTensorIncl_injective M 𝔫 c₀ U_V' hU_V' τ hτV' (hinc.trans (hρ_inc xA).symm)
  rw [hxeq, hρ_ev xA]

/-- Exact invariance of `orbitK1Pt M 𝔫 c₀` under `orbitCore M 𝔫 c₀`. -/
theorem orbitK1Pt_orbitCore {γ : diamondOrbitSubgroup P 𝔫 c₀} (hγ : γ ∈ orbitCore M 𝔫 c₀)
    (τ : HilbertHalfSpace F) :
    orbitK1Pt M 𝔫 c₀ ((γ : GL (Fin 2) F) • τ) = orbitK1Pt M 𝔫 c₀ τ := by
  have hover : (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point ((γ : GL (Fin 2) F) • τ) =
      (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ := by
    refine (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).hom_ext fun k ↦ ?_
    rw [ReducedClosure.point_comp_proj, ReducedClosure.point_comp_proj]
    have h1 : (QuotientGroup.mk γ : OrbitG0 M 𝔫 c₀) = 1 :=
      (QuotientGroup.eq_one_iff γ).mpr hγ
    have hshift : ∀ (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫),
        (QuotientGroup.mk (orbitG0Rep M 𝔫 c₀ j.1 * γ) : OrbitG0 M 𝔫 c₀) =
          QuotientGroup.mk (orbitG0Rep M 𝔫 c₀ j.1) := fun j ↦ by
      rw [QuotientGroup.mk_mul, h1, mul_one]
    rcases k with j | ⟨j, t⟩
    · have hinv := (etaU_and_torsion_eq_of_mk_eq M 𝔫 c₀ (hshift j) j.2 τ).1
      have heq : orbitElem M 𝔫 c₀ j.1 j.2 • ((γ : GL (Fin 2) F) • τ) =
          (orbitRep P 𝔫 c₀ j.2 * ((orbitG0Rep M 𝔫 c₀ j.1 * γ : diamondOrbitSubgroup P 𝔫 c₀) : GL (Fin 2) F)) • τ := by
        rw [← gl2_mul_smul, orbitElem]; simp [mul_assoc]
      exact Over.OverMorphism.ext (by
        change (M.X _).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • ((γ : GL (Fin 2) F) • τ)) =
          (M.X _).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • τ)
        rw [heq]; exact hinv)
    · have hinv := etaU_and_torsion_eq_of_mk_eq M 𝔫 c₀ (hshift j) j.2 τ
      have heq : orbitElem M 𝔫 c₀ j.1 j.2 • ((γ : GL (Fin 2) F) • τ) =
          (orbitRep P 𝔫 c₀ j.2 * ((orbitG0Rep M 𝔫 c₀ j.1 * γ : diamondOrbitSubgroup P 𝔫 c₀) : GL (Fin 2) F)) • τ := by
        rw [← gl2_mul_smul, orbitElem]; simp [mul_assoc]
      change rmTorsionComplexPt M 𝔫 (orbitClass 𝔫 c₀ j.2) t.1 (orbitElem M 𝔫 c₀ j.1 j.2 • ((γ : GL (Fin 2) F) • τ)) =
        rmTorsionComplexPt M 𝔫 (orbitClass 𝔫 c₀ j.2) t.1 (orbitElem M 𝔫 c₀ j.1 j.2 • τ)
      rw [heq]
      apply Over.OverMorphism.ext
      have : IsClosedImmersion (rmMTorsionι (M.X (orbitClass 𝔫 c₀ j.2)) (torsNorm_ne_zero 𝔫)).left :=
        isClosedImmersion_rmMTorsionι _ _
      apply (cancel_mono (rmMTorsionι (M.X (orbitClass 𝔫 c₀ j.2)) (torsNorm_ne_zero 𝔫)).left).mp
      rw [rmTorsionComplexPt_comp_ι, rmTorsionComplexPt_comp_ι]
      exact hinv.2.1 (torsIdxRep t.1) (torsIdxRep_mem P 𝔫 (orbitClass 𝔫 c₀ j.2) t.1)
  exact congrArg Over.Hom.left hover

end OrbitLocCompat

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
