module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtDivisorSetup
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartDensity
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.PrimitiveFormTransfer
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Homogenized Sheet Relations `R` and `(D_prim, N_prim)` on `V_ℂ` (`ExtDivisorRel`)

Transfers the analytic relations `R(x; α) = 0` and `D_prim a (x) * (h_a / f₀) = N_prim a (x; α)`
from `ExtSheetPackage ep` into `Γ(C_ext_ℂ ep, V_ℂ ep j.1)` so they hold at any `χ_C` with
`χ_C (extF0C ep j pkg) ≠ 0`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter NumberField NumberField.InfinitePlace
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical nonZeroDivisors NumberField Polynomial

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section DivisorRel

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

attribute [local instance] extOAlgebraℂ

/-- `ℂ`-algebra evaluation on `HolomorphicHalfSpaceRing F` at `τ`. -/
def halfSpaceEvalAlgHom (τ : HilbertHalfSpace F) : HolomorphicHalfSpaceRing F →ₐ[ℂ] ℂ where
  toFun f := f.1 τ; map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl
  map_add' _ _ := rfl; commutes' _ := rfl

omit [IsTotallyReal F] in
lemma holHalfSpace_homPoly_frac {ι : Type*} (f₀ : HolomorphicHalfSpaceRing F)
    (hf₀ : f₀ ≠ 0) (f : ι → HolomorphicHalfSpaceRing F) (Q : MvPolynomial ι ℂ) :
    let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
    let L := FractionRing (HolomorphicHalfSpaceRing F)
    let ιH := algebraMap (HolomorphicHalfSpaceRing F) L
    ιH (∑ m ∈ Q.support, Q.coeff m • (f₀ ^ (Q.totalDegree - m.sum fun _ k ↦ k) *
        ∏ k ∈ m.support, f k ^ m k)) =
      ιH (f₀ ^ Q.totalDegree) * MvPolynomial.eval₂ (algebraMap ℂ L) (fun k ↦ ιH (f k) / ιH f₀) Q := by
  dsimp only
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let L := FractionRing (HolomorphicHalfSpaceRing F); let ιH := algebraMap (HolomorphicHalfSpaceRing F) L
  have hf₀L : ιH f₀ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hf₀
  have hι_sum (s : Finset (ι →₀ ℕ)) (g : _ → HolomorphicHalfSpaceRing F) :
      ιH (∑ m ∈ s, g m) = ∑ m ∈ s, ιH (g m) := by
    induction s using Finset.induction_on with
    | empty => exact ιH.map_zero
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ιH.map_add, ih]
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum, hι_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hp1 : ιH (∏ k ∈ m.support, f k ^ m k) = ∏ k ∈ m.support, ιH (f k) ^ m k := by
    induction m.support using Finset.induction_on with
    | empty => exact ιH.map_one
    | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ιH.map_mul, ιH.map_pow, ih]
  have hpr : (∏ k ∈ m.support, (ιH (f k) / ιH f₀) ^ m k) =
      (∏ k ∈ m.support, ιH (f k) ^ m k) / ιH f₀ ^ (m.sum fun _ c ↦ c) := by
    rw [Finsupp.sum_of_support_subset _ Finset.Subset.rfl _ (fun _ _ ↦ rfl),
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ div_pow _ _ _
  rw [Algebra.smul_def, ιH.map_mul, ιH.map_mul, ιH.map_pow, hp1, hpr, ιH.map_pow]
  change algebraMap ℂ L (Q.coeff m) * _ = _
  dsimp only [L] at *; field_simp [hf₀L]
  conv_rhs => rw [← Nat.sub_add_cancel (MvPolynomial.le_totalDegree hm), pow_add]
  ring

lemma homPolyC_hom (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) (pkg : ExtSheetPackage ep)
    (Q : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)
    (χ_C : letI := cExtCAlgebra ep (V_ℂ ep j.1); Γ(C_ext_ℂ ep, V_ℂ ep j.1) →ₐ[ℂ] ℂ)
    (hf0 : χ_C (extF0C ep j pkg) ≠ 0) :
    χ_C (homPolyC ep j pkg Q) = χ_C (extF0C ep j pkg) ^ Q.totalDegree *
      MvPolynomial.eval (fun k ↦ χ_C (extFkC ep j pkg k) / χ_C (extF0C ep j pkg)) Q := by
  let _ := cExtCAlgebra ep (V_ℂ ep j.1)
  rw [homPolyC, map_sum, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [map_smul, map_mul, map_pow, map_prod, smul_eq_mul]; simp_rw [map_pow]
  have hpr : (∏ k ∈ m.support, χ_C (extFkC ep j pkg k) ^ m k) =
      χ_C (extF0C ep j pkg) ^ (m.sum fun _ c ↦ c) *
        ∏ k ∈ m.support, (χ_C (extFkC ep j pkg k) / χ_C (extF0C ep j pkg)) ^ m k := by
    rw [Finsupp.sum_of_support_subset _ Finset.Subset.rfl _ (fun _ _ ↦ rfl),
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [← mul_pow, mul_div_cancel₀ _ hf0]
  rw [hpr, ← mul_assoc (χ_C (extF0C ep j pkg) ^ _), ← pow_add,
    Nat.sub_add_cancel (MvPolynomial.le_totalDegree hm)]
  change Q.coeff m * (χ_C (extF0C ep j pkg) ^ Q.totalDegree * _) = χ_C (extF0C ep j pkg) ^ Q.totalDegree * _
  ring

private def extPAlphaNum (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) (pkg : ExtSheetPackage ep) :
    Γ(C_ext_ℂ ep, V_ℂ ep j.1) :=
  let _ := cExtCAlgebra ep (V_ℂ ep j.1)
  ∑ m ∈ pkg.P_α.support, pkg.P_α.coeff m •
    (extF0C ep j pkg ^ (pkg.P_α.totalDegree - m.sum fun _ k ↦ k) *
      ∏ a ∈ m.support, extRatioC ep j a ^ m a)

private lemma extPAlphaNum_eval (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep)
    (pkg : ExtSheetPackage ep) {z : InfinitePlace F → ℂ} (hz : z ∈ V_chart ep j.1)
    (hf0 : pkg.f₀.1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) ≠ 0) :
    (evC_ext ep j.1 (extPAlphaNum ep j pkg)).eval hz =
      ((evC_ext ep j.1 (extF0C ep j pkg)).eval hz) ^ pkg.P_α.totalDegree *
        (pkg.A_prim.1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) /
          pkg.f₀.1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) ^ pkg.m_prim) := by
  let _ := cExtCAlgebra ep (V_ℂ ep j.1)
  let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let L := FractionRing (HolomorphicHalfSpaceRing F)
  let ιH := algebraMap (HolomorphicHalfSpaceRing F) L
  let d_P := pkg.P_α.totalDegree
  let G_P : HolomorphicHalfSpaceRing F := ∑ m ∈ pkg.P_α.support, pkg.P_α.coeff m •
    (pkg.f₀ ^ (d_P - m.sum fun _ k ↦ k) * ∏ a ∈ m.support, rmExtNullForm ep a ^ m a)
  have hG_P : pkg.f₀ ^ pkg.m_prim * G_P = pkg.A_prim * pkg.f₀ ^ d_P := IsFractionRing.injective _ L <| by
    have hL := holHalfSpace_homPoly_frac pkg.f₀ pkg.hf₀_ne (rmExtNullForm ep) pkg.P_α
    change ιH G_P = _ at hL
    have hP := pkg.hP_α; dsimp only at hP
    rw [ιH.map_mul, hL, hP, ιH.map_mul, ← mul_assoc, mul_comm (ιH (pkg.f₀ ^ pkg.m_prim)), mul_assoc,
      mul_div_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (pow_ne_zero _ pkg.hf₀_ne)),
      mul_comm]
  have hval : pkg.f₀.1 τ ^ pkg.m_prim * G_P.1 τ = pkg.A_prim.1 τ * pkg.f₀.1 τ ^ d_P :=
    congrArg (fun f : HolomorphicHalfSpaceRing F ↦ f.1 τ) hG_P
  have hG_eq : G_P.1 τ = (rmExtNullForm ep j.1).1 τ ^ d_P *
      (evC_ext ep j.1 (extPAlphaNum ep j pkg)).eval hz := by
    let ev := (openHolEvalAlgHom hz).comp (evC_ext ep j.1)
    change halfSpaceEvalAlgHom τ G_P = (rmExtNullForm ep j.1).1 τ ^ d_P * ev (extPAlphaNum ep j pkg)
    rw [extPAlphaNum, map_sum ev]; dsimp only [G_P]; rw [map_sum (halfSpaceEvalAlgHom τ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [map_smul (halfSpaceEvalAlgHom τ), map_mul (halfSpaceEvalAlgHom τ), map_pow (halfSpaceEvalAlgHom τ),
      map_prod (halfSpaceEvalAlgHom τ), map_smul ev, map_mul ev, map_pow ev, map_prod ev, smul_eq_mul, smul_eq_mul]
    simp_rw [map_pow]
    have hpr : (∏ a ∈ m.support, (ev (extRatioC ep j a)) ^ m a) =
        (∏ a ∈ m.support, (rmExtNullForm ep a).1 τ ^ m a) /
          (rmExtNullForm ep j.1).1 τ ^ (m.sum fun _ c ↦ c) := by
      rw [Finsupp.sum_of_support_subset _ Finset.Subset.rfl _ (fun _ _ ↦ rfl),
        ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun a _ ↦ by
        change (evC_ext ep j.1 (extRatioC ep j a)).eval hz ^ _ = _; rw [extRatioC_eval ep j a hz, div_pow]
    change pkg.P_α.coeff m * (pkg.f₀.1 τ ^ _ * ∏ a ∈ m.support, (rmExtNullForm ep a).1 τ ^ m a) = _
    rw [hpr, show ev (extF0C ep j pkg) = pkg.f₀.1 τ / (rmExtNullForm ep j.1).1 τ from extF0C_eval ep j pkg hz, div_pow]
    dsimp only [τ, d_P]; field_simp [hz.2]
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (MvPolynomial.le_totalDegree hm)]
  rw [hG_eq] at hval
  have heq : (evC_ext ep j.1 (extPAlphaNum ep j pkg)).eval hz * (rmExtNullForm ep j.1).1 τ ^ d_P *
      pkg.f₀.1 τ ^ pkg.m_prim = pkg.A_prim.1 τ * pkg.f₀.1 τ ^ d_P := by linear_combination hval
  rw [extF0C_eval ep j pkg hz, div_pow]; field_simp [hf0, hz.2]; linear_combination heq

private lemma extPAlphaNum_hom (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) (pkg : ExtSheetPackage ep)
    (χ_C : letI := cExtCAlgebra ep (V_ℂ ep j.1); Γ(C_ext_ℂ ep, V_ℂ ep j.1) →ₐ[ℂ] ℂ)
    (hf0 : χ_C (extF0C ep j pkg) ≠ 0) :
    χ_C (extPAlphaNum ep j pkg) = χ_C (extF0C ep j pkg) ^ pkg.P_α.totalDegree *
      MvPolynomial.eval (fun a ↦ χ_C (extRatioC ep j a) / χ_C (extF0C ep j pkg)) pkg.P_α := by
  let _ := cExtCAlgebra ep (V_ℂ ep j.1)
  rw [extPAlphaNum, map_sum, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [map_smul, map_mul, map_pow, map_prod, smul_eq_mul]; simp_rw [map_pow]
  have hpr : (∏ a ∈ m.support, χ_C (extRatioC ep j a) ^ m a) =
      χ_C (extF0C ep j pkg) ^ (m.sum fun _ c ↦ c) *
        ∏ a ∈ m.support, (χ_C (extRatioC ep j a) / χ_C (extF0C ep j pkg)) ^ m a := by
    rw [Finsupp.sum_of_support_subset _ Finset.Subset.rfl _ (fun _ _ ↦ rfl),
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_; rw [← mul_pow, mul_div_cancel₀ _ hf0]
  rw [hpr, ← mul_assoc (χ_C (extF0C ep j pkg) ^ _), ← pow_add,
    Nat.sub_add_cancel (MvPolynomial.le_totalDegree hm)]
  change pkg.P_α.coeff m * (χ_C (extF0C ep j pkg) ^ pkg.P_α.totalDegree * _) =
    χ_C (extF0C ep j pkg) ^ pkg.P_α.totalDegree * _
  ring

private lemma evC_ext_eq_zero_of_dense_f0 (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep)
    (pkg : ExtSheetPackage ep) (s : Γ(C_ext_ℂ ep, V_ℂ ep j.1))
    (hs : ∀ (z : InfinitePlace F → ℂ) (hz : z ∈ V_chart ep j.1),
      pkg.f₀.1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) ≠ 0 → (evC_ext ep j.1 s).eval hz = 0) :
    s = 0 := evC_ext_injective ep j <| by
  ext z hz; rw [map_zero, HolomorphicOnOpen.eval_zero hz] at *; by_contra hne
  have hcont : ContinuousAt (fun w ↦ extendZero F (V_chart ep j.1) (evC_ext ep j.1 s).1 w) z :=
    (evC_ext ep j.1 s).2.continuousOn.continuousAt ((isOpen_V_chart ep j.1).mem_nhds hz)
  have hne' : extendZero F (V_chart ep j.1) (evC_ext ep j.1 s).1 z ≠ 0 := by
    rw [extendZero_apply_of_mem _ hz]; exact hne
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem ((isOpen_V_chart ep j.1).mem_nhds hz) (hcont.eventually_ne hne'))
  obtain ⟨z₁, hz₁_ball, hf0_z₁⟩ := halfSpaceSet_restrict_ne_zero pkg.hf₀_ne hr fun w hw ↦ (hr_sub hw).1.1
  have h0 := hs z₁ (hr_sub hz₁_ball).1 hf0_z₁
  have hbad := (hr_sub hz₁_ball).2
  rw [Set.mem_ofPred_eq, extendZero_apply_of_mem _ (hr_sub hz₁_ball).1] at hbad
  exact hbad h0

lemma extR_hom_annihilates (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep)
    (pkg : ExtSheetPackage ep)
    (χ_C : letI := cExtCAlgebra ep (V_ℂ ep j.1); Γ(C_ext_ℂ ep, V_ℂ ep j.1) →ₐ[ℂ] ℂ)
    (hf0 : χ_C (extF0C ep j pkg) ≠ 0) :
    let x := fun k ↦ χ_C (extFkC ep j pkg k) / χ_C (extF0C ep j pkg)
    let α := MvPolynomial.eval (fun a ↦ χ_C (extRatioC ep j a) / χ_C (extF0C ep j pkg)) pkg.P_α
    (pkg.R.map (MvPolynomial.eval x)).eval α = 0 := by
  let _ := cExtCAlgebra ep (V_ℂ ep j.1)
  let d_P := pkg.P_α.totalDegree
  let D_R := (Finset.range (pkg.R.natDegree + 1)).sup fun i ↦ (pkg.R.coeff i).totalDegree
  let R_hom_C : Γ(C_ext_ℂ ep, V_ℂ ep j.1) := ∑ i ∈ Finset.range (pkg.R.natDegree + 1),
    (homPolyC ep j pkg (pkg.R.coeff i) * extF0C ep j pkg ^ (D_R - (pkg.R.coeff i).totalDegree)) *
      extPAlphaNum ep j pkg ^ i * (extF0C ep j pkg ^ d_P) ^ (pkg.R.natDegree - i)
  have hR0 : R_hom_C = 0 := evC_ext_eq_zero_of_dense_f0 ep j pkg R_hom_C fun z hz hf0_z ↦ by
    let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    let x_z := fun k ↦ (pkg.f_basis k).1 τ / pkg.f₀.1 τ
    let α_z := pkg.A_prim.1 τ / pkg.f₀.1 τ ^ pkg.m_prim
    let f0c := (evC_ext ep j.1 (extF0C ep j pkg)).eval hz
    let ev := (openHolEvalAlgHom hz).comp (evC_ext ep j.1)
    change ev R_hom_C = 0; rw [map_sum]
    have hterm (i : ℕ) (hi : i ∈ Finset.range (pkg.R.natDegree + 1)) :
        ev ((homPolyC ep j pkg (pkg.R.coeff i) * extF0C ep j pkg ^ (D_R - (pkg.R.coeff i).totalDegree)) *
          extPAlphaNum ep j pkg ^ i * (extF0C ep j pkg ^ d_P) ^ (pkg.R.natDegree - i)) =
        f0c ^ (D_R + pkg.R.natDegree * d_P) * (MvPolynomial.eval x_z (pkg.R.coeff i) * α_z ^ i) := by
      simp only [map_mul, map_pow]
      change (ev (homPolyC ep j pkg (pkg.R.coeff i)) * f0c ^ (D_R - (pkg.R.coeff i).totalDegree)) *
        ev (extPAlphaNum ep j pkg) ^ i * (f0c ^ d_P) ^ (pkg.R.natDegree - i) = _
      rw [show ev (homPolyC ep j pkg (pkg.R.coeff i)) = f0c ^ (pkg.R.coeff i).totalDegree *
          MvPolynomial.eval x_z (pkg.R.coeff i) from homPolyC_eval ep j pkg _ hz hf0_z,
        show ev (extPAlphaNum ep j pkg) = f0c ^ d_P * α_z from extPAlphaNum_eval ep j pkg hz hf0_z]
      have hsub : (pkg.R.coeff i).totalDegree ≤ D_R :=
        (Finset.le_sup (f := fun i ↦ (pkg.R.coeff i).totalDegree) hi : _)
      have hdeg : i ≤ pkg.R.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_pow, show (f0c ^ (pkg.R.coeff i).totalDegree * MvPolynomial.eval x_z (pkg.R.coeff i) *
            f0c ^ (D_R - (pkg.R.coeff i).totalDegree)) * ((f0c ^ d_P) ^ i * α_z ^ i) *
            (f0c ^ d_P) ^ (pkg.R.natDegree - i) =
          (f0c ^ (pkg.R.coeff i).totalDegree * f0c ^ (D_R - (pkg.R.coeff i).totalDegree)) *
            ((f0c ^ d_P) ^ i * (f0c ^ d_P) ^ (pkg.R.natDegree - i)) *
            (MvPolynomial.eval x_z (pkg.R.coeff i) * α_z ^ i) by ring]
      rw [← pow_add, Nat.add_sub_cancel' hsub, ← pow_add, Nat.add_sub_cancel' hdeg, ← pow_mul,
        ← pow_add, mul_comm pkg.R.natDegree d_P]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hann := pkg.hR_ann τ hf0_z
    rw [Polynomial.eval_eq_sum_range, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _
      (by simp [pkg.hR_monic.leadingCoeff])] at hann
    simp only [Polynomial.coeff_map] at hann; rw [hann, mul_zero]
  have hχR := congrArg χ_C hR0; rw [map_zero, map_sum] at hχR
  let x := fun k ↦ χ_C (extFkC ep j pkg k) / χ_C (extF0C ep j pkg)
  let α := MvPolynomial.eval (fun a ↦ χ_C (extRatioC ep j a) / χ_C (extF0C ep j pkg)) pkg.P_α
  have hterm (i : ℕ) (hi : i ∈ Finset.range (pkg.R.natDegree + 1)) :
      χ_C ((homPolyC ep j pkg (pkg.R.coeff i) * extF0C ep j pkg ^ (D_R - (pkg.R.coeff i).totalDegree)) *
        extPAlphaNum ep j pkg ^ i * (extF0C ep j pkg ^ d_P) ^ (pkg.R.natDegree - i)) =
      χ_C (extF0C ep j pkg) ^ (D_R + pkg.R.natDegree * d_P) * (MvPolynomial.eval x (pkg.R.coeff i) * α ^ i) := by
    simp only [map_mul, map_pow, homPolyC_hom ep j pkg _ χ_C hf0, extPAlphaNum_hom ep j pkg χ_C hf0]
    have hsub : (pkg.R.coeff i).totalDegree ≤ D_R :=
      (Finset.le_sup (f := fun i ↦ (pkg.R.coeff i).totalDegree) hi : _)
    have hdeg : i ≤ pkg.R.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_pow, show (χ_C (extF0C ep j pkg) ^ (pkg.R.coeff i).totalDegree * MvPolynomial.eval x (pkg.R.coeff i) *
          χ_C (extF0C ep j pkg) ^ (D_R - (pkg.R.coeff i).totalDegree)) *
          ((χ_C (extF0C ep j pkg) ^ d_P) ^ i * α ^ i) * (χ_C (extF0C ep j pkg) ^ d_P) ^ (pkg.R.natDegree - i) =
        (χ_C (extF0C ep j pkg) ^ (pkg.R.coeff i).totalDegree * χ_C (extF0C ep j pkg) ^ (D_R - (pkg.R.coeff i).totalDegree)) *
          ((χ_C (extF0C ep j pkg) ^ d_P) ^ i * (χ_C (extF0C ep j pkg) ^ d_P) ^ (pkg.R.natDegree - i)) *
          (MvPolynomial.eval x (pkg.R.coeff i) * α ^ i) by ring]
    rw [← pow_add, Nat.add_sub_cancel' hsub, ← pow_add, Nat.add_sub_cancel' hdeg, ← pow_mul,
      ← pow_add, mul_comm pkg.R.natDegree d_P]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hχR
  have hev := (mul_eq_zero.mp hχR).resolve_left (pow_ne_zero _ hf0)
  dsimp only
  rw [Polynomial.eval_eq_sum_range, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _
    (by simp [pkg.hR_monic.leadingCoeff])]
  simpa only [Polynomial.coeff_map] using hev

lemma extDN_hom_rel (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep)
    (pkg : ExtSheetPackage ep) (a : ExtIndex ep)
    (χ_C : letI := cExtCAlgebra ep (V_ℂ ep j.1); Γ(C_ext_ℂ ep, V_ℂ ep j.1) →ₐ[ℂ] ℂ)
    (hf0 : χ_C (extF0C ep j pkg) ≠ 0) :
    let x := fun k ↦ χ_C (extFkC ep j pkg k) / χ_C (extF0C ep j pkg)
    let α := MvPolynomial.eval (fun b ↦ χ_C (extRatioC ep j b) / χ_C (extF0C ep j pkg)) pkg.P_α
    MvPolynomial.eval x (pkg.D_prim a) * (χ_C (extRatioC ep j a) / χ_C (extF0C ep j pkg)) =
      ((pkg.N_prim a).map (MvPolynomial.eval x)).eval α := by
  let _ := cExtCAlgebra ep (V_ℂ ep j.1)
  let N := pkg.N_prim a; let D := pkg.D_prim a
  let d_P := pkg.P_α.totalDegree; let d_N := N.natDegree
  let D_aN := max D.totalDegree ((Finset.range (d_N + 1)).sup fun i ↦ (N.coeff i).totalDegree)
  let lhs_C := homPolyC ep j pkg D * extF0C ep j pkg ^ (D_aN - D.totalDegree + d_N * d_P) * extRatioC ep j a
  let rhs_C := ∑ i ∈ Finset.range (d_N + 1),
    (homPolyC ep j pkg (N.coeff i) * extF0C ep j pkg ^ (D_aN - (N.coeff i).totalDegree)) *
      extPAlphaNum ep j pkg ^ i * (extF0C ep j pkg ^ d_P) ^ (d_N - i) * extF0C ep j pkg
  have hdiff0 : lhs_C - rhs_C = 0 := evC_ext_eq_zero_of_dense_f0 ep j pkg (lhs_C - rhs_C) fun z hz hf0_z ↦ by
    let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    let x_z := fun k ↦ (pkg.f_basis k).1 τ / pkg.f₀.1 τ
    let α_z := pkg.A_prim.1 τ / pkg.f₀.1 τ ^ pkg.m_prim
    let ev := (openHolEvalAlgHom hz).comp (evC_ext ep j.1)
    let f0c := ev (extF0C ep j pkg)
    have hrel := eval_ratio_relation_at_halfSpace pkg.hf₀_ne pkg.f_basis (rmExtNullForm ep a)
      pkg.A_prim 1 pkg.m_prim D N (by simpa only [pow_one] using (pkg.hDN a).2) hf0_z
    simp only [pow_one] at hrel
    have hlhs : ev lhs_C =
        f0c ^ (D_aN + d_N * d_P + 1) * (MvPolynomial.eval x_z D * ((rmExtNullForm ep a).1 τ / pkg.f₀.1 τ)) := by
      simp only [lhs_C, map_mul, map_pow]
      rw [show ev (homPolyC ep j pkg D) = f0c ^ D.totalDegree * MvPolynomial.eval x_z D from homPolyC_eval ep j pkg D hz hf0_z,
        show ev (extRatioC ep j a) = f0c * ((rmExtNullForm ep a).1 τ / pkg.f₀.1 τ) from by
          change (evC_ext ep j.1 (extRatioC ep j a)).eval hz = (evC_ext ep j.1 (extF0C ep j pkg)).eval hz * _
          rw [extRatioC_eval ep j a hz, extF0C_eval ep j pkg hz]; dsimp only [τ]; field_simp [hf0_z, hz.2]]
      change f0c ^ D.totalDegree * MvPolynomial.eval x_z D * f0c ^ (D_aN - D.totalDegree + d_N * d_P) *
          (f0c * ((rmExtNullForm ep a).1 τ / pkg.f₀.1 τ)) = _
      rw [show f0c ^ D.totalDegree * MvPolynomial.eval x_z D * f0c ^ (D_aN - D.totalDegree + d_N * d_P) *
            (f0c * ((rmExtNullForm ep a).1 τ / pkg.f₀.1 τ)) =
          (f0c ^ D.totalDegree * f0c ^ (D_aN - D.totalDegree + d_N * d_P) * f0c) *
            (MvPolynomial.eval x_z D * ((rmExtNullForm ep a).1 τ / pkg.f₀.1 τ)) by ring,
        ← pow_add, ← pow_succ]
      congr 2; have : D.totalDegree ≤ D_aN := le_max_left _ _; omega
    have hrhs : ev rhs_C =
        f0c ^ (D_aN + d_N * d_P + 1) * (N.map (MvPolynomial.eval x_z)).eval α_z := by
      rw [map_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hsub : (N.coeff i).totalDegree ≤ D_aN :=
        ((Finset.le_sup (f := fun i ↦ (N.coeff i).totalDegree) hi).trans (le_max_right _ _) : _)
      have hdeg : i ≤ d_N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [map_mul, map_pow, Polynomial.coeff_map]
      rw [show ev (homPolyC ep j pkg (N.coeff i)) = f0c ^ (N.coeff i).totalDegree *
          MvPolynomial.eval x_z (N.coeff i) from homPolyC_eval ep j pkg _ hz hf0_z,
        show ev (extPAlphaNum ep j pkg) = f0c ^ d_P * α_z from extPAlphaNum_eval ep j pkg hz hf0_z, mul_pow]
      rw [show (f0c ^ (N.coeff i).totalDegree * MvPolynomial.eval x_z (N.coeff i) *
            f0c ^ (D_aN - (N.coeff i).totalDegree)) * ((f0c ^ d_P) ^ i * α_z ^ i) *
            (f0c ^ d_P) ^ (d_N - i) * f0c =
          (f0c ^ (N.coeff i).totalDegree * f0c ^ (D_aN - (N.coeff i).totalDegree)) *
            ((f0c ^ d_P) ^ i * (f0c ^ d_P) ^ (d_N - i)) * f0c * (MvPolynomial.eval x_z (N.coeff i) * α_z ^ i) by ring]
      rw [← pow_add, Nat.add_sub_cancel' hsub, ← pow_add, Nat.add_sub_cancel' hdeg, ← pow_mul,
        mul_comm d_N d_P, ← pow_add, ← pow_succ]
    have hrhs' : (N.map (MvPolynomial.eval x_z)).eval α_z =
        ((N.map (MvPolynomial.eval fun k ↦ (pkg.f_basis k).1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) /
          pkg.f₀.1 (fun w ↦ UpperHalfPlane.ofComplex (z w)))).eval
            (pkg.A_prim.1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) /
              pkg.f₀.1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) ^ pkg.m_prim)) := rfl
    change ev (lhs_C - rhs_C) = 0; rw [map_sub, hlhs, hrhs]; rw [← hrel]; ring
  have hχ_eq : χ_C lhs_C = χ_C rhs_C := sub_eq_zero.mp (by rw [← map_sub, hdiff0, map_zero])
  let x := fun k ↦ χ_C (extFkC ep j pkg k) / χ_C (extF0C ep j pkg)
  let α := MvPolynomial.eval (fun b ↦ χ_C (extRatioC ep j b) / χ_C (extF0C ep j pkg)) pkg.P_α
  have hlhs_χ : χ_C lhs_C =
      χ_C (extF0C ep j pkg) ^ (D_aN + d_N * d_P + 1) *
        (MvPolynomial.eval x D * (χ_C (extRatioC ep j a) / χ_C (extF0C ep j pkg))) := by
    simp only [lhs_C, map_mul, map_pow, homPolyC_hom ep j pkg D χ_C hf0]
    conv_lhs => rw [(mul_div_cancel₀ _ hf0 : χ_C (extF0C ep j pkg) * (χ_C (extRatioC ep j a) / χ_C (extF0C ep j pkg)) = χ_C (extRatioC ep j a)).symm]
    change χ_C (extF0C ep j pkg) ^ D.totalDegree * MvPolynomial.eval x D *
        χ_C (extF0C ep j pkg) ^ (D_aN - D.totalDegree + d_N * d_P) *
        (χ_C (extF0C ep j pkg) * (χ_C (extRatioC ep j a) / χ_C (extF0C ep j pkg))) = _
    rw [show χ_C (extF0C ep j pkg) ^ D.totalDegree * MvPolynomial.eval x D *
          χ_C (extF0C ep j pkg) ^ (D_aN - D.totalDegree + d_N * d_P) *
          (χ_C (extF0C ep j pkg) * (χ_C (extRatioC ep j a) / χ_C (extF0C ep j pkg))) =
        (χ_C (extF0C ep j pkg) ^ D.totalDegree * χ_C (extF0C ep j pkg) ^ (D_aN - D.totalDegree + d_N * d_P) *
          χ_C (extF0C ep j pkg)) * (MvPolynomial.eval x D * (χ_C (extRatioC ep j a) / χ_C (extF0C ep j pkg))) by ring,
      ← pow_add, ← pow_succ]
    congr 2; have : D.totalDegree ≤ D_aN := le_max_left _ _; omega
  have hrhs_χ : χ_C rhs_C =
      χ_C (extF0C ep j pkg) ^ (D_aN + d_N * d_P + 1) * (N.map (MvPolynomial.eval x)).eval α := by
    rw [map_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsub : (N.coeff i).totalDegree ≤ D_aN :=
      ((Finset.le_sup (f := fun i ↦ (N.coeff i).totalDegree) hi).trans (le_max_right _ _) : _)
    have hdeg : i ≤ d_N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [map_mul, map_pow, homPolyC_hom ep j pkg _ χ_C hf0, extPAlphaNum_hom ep j pkg χ_C hf0, mul_pow, Polynomial.coeff_map]
    rw [show (χ_C (extF0C ep j pkg) ^ (N.coeff i).totalDegree * MvPolynomial.eval x (N.coeff i) *
          χ_C (extF0C ep j pkg) ^ (D_aN - (N.coeff i).totalDegree)) *
          ((χ_C (extF0C ep j pkg) ^ d_P) ^ i * α ^ i) * (χ_C (extF0C ep j pkg) ^ d_P) ^ (d_N - i) *
          χ_C (extF0C ep j pkg) =
        (χ_C (extF0C ep j pkg) ^ (N.coeff i).totalDegree * χ_C (extF0C ep j pkg) ^ (D_aN - (N.coeff i).totalDegree)) *
          ((χ_C (extF0C ep j pkg) ^ d_P) ^ i * (χ_C (extF0C ep j pkg) ^ d_P) ^ (d_N - i)) *
          χ_C (extF0C ep j pkg) * (MvPolynomial.eval x (N.coeff i) * α ^ i) by ring]
    rw [← pow_add, Nat.add_sub_cancel' hsub, ← pow_add, Nat.add_sub_cancel' hdeg, ← pow_mul,
      mul_comm d_N d_P, ← pow_add, ← pow_succ]
  rw [hlhs_χ, hrhs_χ] at hχ_eq
  exact mul_left_cancel₀ (pow_ne_zero _ hf0) hχ_eq

end DivisorRel

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
