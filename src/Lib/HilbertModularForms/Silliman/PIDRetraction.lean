module

public import Lib.BrumerStark.GroupRingForms.OddRingProps
public import Lib.DeligneRibet.PadicLFunction.StickelbergerCongruence
import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
import Lib.BrumerStark.GroupRingForms.QExpPrinciple
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.HilbertModularForms.FiniteDim.FiniteDimensional
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Lattice

/-!
# PID/DVR Retractions, `q`-Expansion Descent, and Case-1 Ratio Descent

* `algebraMap_injective_of_finite_padicInt`, `exists_pid_retraction`, `baseChangeRetraction`,
  `retractTensorLeft`: `O`-linear retractions and base changes for finite DVR/PID extensions.
* `QExpansion.mapLinear`: preserves `formsOver`, `cuspFormsOver`, `CoeffModEq`, and
  `cuspFormsOverChar` (under `DiamondIntegralCuspStable`, without `(a1)`).
* `descend_ratio_of_retraction`, `exists_case1_stickelberger_ratio_descend`: ratio descent.
-/
@[expose] public section
noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum TauCeti TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark Lib.HilbertModularForms Lib.Iwasawa Lib.DeligneRibet.PadicLFunction
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct nonZeroDivisors IsMulCommutative

namespace Lib.HilbertModularForms.Silliman

/-! ### 1. PID / DVR retractions and base change -/
section PIDRetraction
/-- Any `ℤ_[ℓ]`-algebra map `O → O'` between domains finite over `ℤ_[ℓ]` with `O'` a DVR is injective. -/
theorem algebraMap_injective_of_finite_padicInt {ℓ : ℕ} [Fact ℓ.Prime] {O O' : Type}
    [CommRing O] [IsDomain O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] [Algebra O O']
    [IsScalarTower ℤ_[ℓ] O O'] : Function.Injective (algebraMap O O') := by
  rw [injective_iff_map_eq_zero]; intro x hx; by_contra hx0
  obtain ⟨p, hpm, hpe⟩ := Algebra.IsIntegral.isIntegral (R := ℤ_[ℓ]) x
  obtain ⟨i, hi0, himem⟩ := Ideal.exists_coeff_ne_zero_mem_comap_of_root_mem hx0 (RingHom.mem_ker.mpr hx) hpm.ne_zero hpe
  exact hi0 (Ribet.algebraMap_padicInt_injective_of_dvr (ℓ := ℓ) (O := O') <| by rw [IsScalarTower.algebraMap_apply ℤ_[ℓ] O O', map_zero]; exact himem)

/-- **PID retraction (`Trap 6`):** finite domain extensions `O ↪ O'` over a PID admit `π : O' →ₗ[O] O` with `π 1 = 1`. -/
theorem exists_pid_retraction {O O' : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
    [CommRing O'] [IsDomain O'] [Algebra O O'] [Module.Finite O O'] (hinj : Function.Injective (algebraMap O O')) :
    ∃ π : O' →ₗ[O] O, (∀ c : O, π (algebraMap O O' c) = c) ∧ π 1 = 1 := by
  let S₁ : Submodule O O' := LinearMap.range (Algebra.linearMap O O')
  have htf : Module.IsTorsionFree O (O' ⧸ S₁) := Module.isTorsionFree_iff_smul_eq_zero.mpr fun c q hcq ↦ by
    rcases eq_or_ne c 0 with rfl | hc0; · exact Or.inl rfl
    right; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S₁ q
    rw [← Submodule.Quotient.mk_smul] at hcq; rw [Submodule.Quotient.mk_eq_zero] at hcq ⊢
    obtain ⟨a, ha⟩ := hcq; rw [Algebra.linearMap_apply, Algebra.smul_def] at ha
    let g : O →+* FractionRing O' := (algebraMap O' (FractionRing O')).comp (algebraMap O O')
    have hg : Function.Injective g := (IsFractionRing.injective O' (FractionRing O')).comp hinj
    let φ : FractionRing O →+* FractionRing O' := IsFractionRing.lift hg
    have hφa (u : O) : φ (algebraMap O (FractionRing O) u) = g u := IsFractionRing.lift_algebraMap hg u
    let r : FractionRing O := algebraMap O (FractionRing O) a / algebraMap O (FractionRing O) c
    have hφr : φ r = algebraMap O' (FractionRing O') x := by
      have hcK : algebraMap O (FractionRing O) c ≠ 0 := fun h ↦ hc0 (IsFractionRing.injective O (FractionRing O) (h.trans (map_zero _).symm))
      rw [map_div₀, div_eq_iff fun h ↦ hcK (φ.injective (h.trans (map_zero _).symm)), hφa a, hφa c]
      simp only [g, RingHom.comp_apply, ← map_mul, ha, mul_comm]
    have hr_int : IsIntegral O r := by
      obtain ⟨p, hpm, hpe⟩ := Algebra.IsIntegral.isIntegral (R := O) x; refine ⟨p, hpm, φ.injective ?_⟩
      rw [map_zero, Polynomial.hom_eval₂, hφr, show φ.comp (algebraMap O (FractionRing O)) = g from RingHom.ext hφa]
      change Polynomial.eval₂ ((algebraMap O' (FractionRing O')).comp (algebraMap O O')) _ p = 0
      rw [← Polynomial.hom_eval₂, hpe, map_zero]
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr_int
    exact ⟨b, IsFractionRing.injective O' (FractionRing O') (by rw [Algebra.linearMap_apply, ← hφr, ← hb]; exact (hφa b).symm)⟩
  have : Module.Finite O (O' ⧸ S₁) := Module.Finite.of_surjective S₁.mkQ S₁.mkQ_surjective
  have : Module.Free O (O' ⧸ S₁) := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := Module.projective_lifting_property S₁.mkQ LinearMap.id S₁.mkQ_surjective
  let projS₁ : O' →ₗ[O] S₁ := LinearMap.codRestrict S₁ (LinearMap.id - s.comp S₁.mkQ) fun x ↦ by
    rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, ← Submodule.Quotient.mk_eq_zero,
      Submodule.Quotient.mk_sub, sub_eq_zero]; exact (LinearMap.congr_fun hs (S₁.mkQ x)).symm
  let e : O ≃ₗ[O] S₁ := LinearEquiv.ofInjective (Algebra.linearMap O O') hinj
  let π : O' →ₗ[O] O := e.symm.toLinearMap.comp projS₁
  have hπ (c : O) : π (algebraMap O O' c) = c := by
    apply e.injective; apply Subtype.ext; rw [show e (π (algebraMap O O' c)) = projS₁ (algebraMap O O' c) from e.apply_symm_apply _]
    have h0 : S₁.mkQ (algebraMap O O' c) = 0 := (Submodule.Quotient.mk_eq_zero S₁).mpr ⟨c, rfl⟩
    change algebraMap O O' c - s (S₁.mkQ (algebraMap O O' c)) = algebraMap O O' c; rw [h0, map_zero, sub_zero]
  exact ⟨π, hπ, by simpa using hπ 1⟩

section BaseChange
variable {O O' R : Type*} [CommRing O] [CommRing O'] [CommRing R] [Algebra O O'] [Algebra O R]

/-- Base change of `π_O : O' →ₗ[O] O` to an `R`-linear retraction `(R ⊗[O] O') →ₗ[R] R`. -/
def baseChangeRetraction (π_O : O' →ₗ[O] O) : (R ⊗[O] O') →ₗ[R] R where
  toFun := TensorProduct.lift (LinearMap.mk₂ O (fun (r : R) (a : O') ↦ π_O a • r)
    (fun _ _ _ ↦ smul_add _ _ _) (fun _ _ _ ↦ smul_comm _ _ _) (fun _ _ _ ↦ by rw [map_add, add_smul]) (fun _ _ _ ↦ by rw [map_smul, smul_assoc]))
  map_add' := map_add _
  map_smul' r x := by
    induction x using TensorProduct.inductionOn with
    | tmul s a => change π_O a • (r * s) = r * (π_O a • s); rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]
    | add _ _ hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

@[simp] theorem baseChangeRetraction_tmul (π_O : O' →ₗ[O] O) (r : R) (a : O') : baseChangeRetraction π_O (r ⊗ₜ[O] a) = π_O a • r := rfl
@[simp] theorem baseChangeRetraction_one_tmul_one {π_O : O' →ₗ[O] O} (hπ1 : π_O 1 = 1) : baseChangeRetraction π_O (1 ⊗ₜ[O] 1 : R ⊗[O] O') = 1 := by simp [hπ1]
/-- Left-factor tensor variant `(O' ⊗[O] R) →ₗ[O] R` of `baseChangeRetraction`. -/
def retractTensorLeft (π_O : O' →ₗ[O] O) : (O' ⊗[O] R) →ₗ[O] R :=
  ((baseChangeRetraction π_O).restrictScalars O).comp (Algebra.TensorProduct.comm O O' R).toLinearMap
@[simp] theorem retractTensorLeft_tmul (π_O : O' →ₗ[O] O) (a : O') (r : R) : retractTensorLeft π_O (a ⊗ₜ[O] r) = π_O a • r := rfl
theorem retractTensorLeft_mul_includeRight (π_O : O' →ₗ[O] O) (x : O' ⊗[O] R) (r : R) :
    retractTensorLeft π_O (x * (1 ⊗ₜ[O] r)) = retractTensorLeft π_O x * r := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => rw [Algebra.TensorProduct.tmul_mul_tmul, retractTensorLeft_tmul, retractTensorLeft_tmul, mul_one, smul_mul_assoc]
  | add _ _ hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul]
end BaseChange
end PIDRetraction
/-! ### 2. `QExpansion.mapLinear`, `cuspFormsOver`, `CoeffModEq`, and `cuspFormsOverChar` -/
section QExpansionDescent
variable {F : Type*} [Field F] [NumberField F]
section MapLinear
variable {A B C : Type*} [Semiring A] [AddCommMonoid B] [Module A B] [AddCommMonoid C] [Module A C]
/-- Pushforward of formal `q`-expansions along an `A`-linear map `f : B →ₗ[A] C`. -/
def _root_.Lib.HilbertModularForms.QExpansion.mapLinear (f : B →ₗ[A] C) : QExpansion F B →ₗ[A] QExpansion F C where
  toFun c := (fun 𝔪 ↦ f (c.1 𝔪), fun cl ↦ f (c.2 cl))
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
@[simp] theorem QExpansion_mapLinear_coeff (f : B →ₗ[A] C) (c : QExpansion F B) (𝔪 : (Ideal (𝓞 F))⁰) : (QExpansion.mapLinear f c).coeff 𝔪 = f (c.coeff 𝔪) := rfl
@[simp] theorem QExpansion_mapLinear_const (f : B →ₗ[A] C) (c : QExpansion F B) (cl : NarrowClassGroup F) : (QExpansion.mapLinear f c).const cl = f (c.const cl) := rfl
end MapLinear
section RingDescent
variable {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']
theorem QExpansion_mapLinear_map_algebraMap {π : R' →ₗ[R] R} (hπ1 : π 1 = 1) (c : QExpansion F R) :
    QExpansion.mapLinear π (QExpansion.map (algebraMap R R') c) = c := by
  have hπa (r : R) : π (algebraMap R R' r) = r := by rw [Algebra.algebraMap_eq_smul_one, map_smul, hπ1, smul_eq_mul, mul_one]
  ext 𝔪 <;> simp [QExpansion.mapLinear, QExpansion.map, hπa]
private lemma QExpansion_mapLinear_smul_intCast (π : R' →ₗ[R] R) (a' : R') (z : QExpansion F ℤ) :
    QExpansion.mapLinear π (a' • QExpansion.map (Int.castRingHom R') z) = π a' • QExpansion.map (Int.castRingHom R) z := by
  have hmul (n : ℤ) : π (a' * (n : R')) = π a' * (n : R) := by rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  ext 𝔪 <;> exact hmul _
private lemma QExpansion_mapLinear_mem_span_intCast (π : R' →ₗ[R] R) {S : Set (QExpansion F ℤ)} {c' : QExpansion F R'}
    (hc' : c' ∈ Submodule.span R' (QExpansion.map (Int.castRingHom R') '' S)) :
    QExpansion.mapLinear π c' ∈ Submodule.span R (QExpansion.map (Int.castRingHom R) '' S) := by
  obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.mp hc'; rw [map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_; obtain ⟨z, hz, hzeq⟩ := (g i).2
  rw [← hzeq, QExpansion_mapLinear_smul_intCast]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, hz, rfl⟩)
theorem QExpansion_mapLinear_mem_formsOver [NumberField.IsTotallyReal F] (P : PolarizationData F) (k : ℤ)
    (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (π : R' →ₗ[R] R) {c' : QExpansion F R'} (hc' : c' ∈ formsOver P k K R') :
    QExpansion.mapLinear π c' ∈ formsOver P k K R := QExpansion_mapLinear_mem_span_intCast π hc'
theorem QExpansion_mapLinear_mem_cuspFormsOver [NumberField.IsTotallyReal F] (P : PolarizationData F) (k : ℤ)
    (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (π : R' →ₗ[R] R) {c' : QExpansion F R'} (hc' : c' ∈ cuspFormsOver P k K R') :
    QExpansion.mapLinear π c' ∈ cuspFormsOver P k K R := QExpansion_mapLinear_mem_span_intCast π hc'
theorem QExpansion_mapLinear_coeffModEq_map (π : R' →ₗ[R] R) {I : Ideal R} {c₁ c₂ : QExpansion F R'}
    (h : QExpansion.CoeffModEq (I.map (algebraMap R R')) c₁ c₂) :
    QExpansion.CoeffModEq I (QExpansion.mapLinear π c₁) (QExpansion.mapLinear π c₂) := fun 𝔪 ↦ by
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp (h 𝔪)
  rw [QExpansion_mapLinear_coeff, QExpansion_mapLinear_coeff, ← map_sub, ← hfg, map_sum]
  refine Ideal.sum_mem I fun i _ ↦ ?_; obtain ⟨a, ha, haeq⟩ := (g i).2
  rw [← haeq, smul_eq_mul, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul]; exact I.mul_mem_right _ ha
theorem QExpansion_mapLinear_coeffModEq_span (π : R' →ₗ[R] R) {a : R} {c₁ c₂ : QExpansion F R'}
    (h : QExpansion.CoeffModEq (Ideal.span {algebraMap R R' a}) c₁ c₂) :
    QExpansion.CoeffModEq (Ideal.span {a}) (QExpansion.mapLinear π c₁) (QExpansion.mapLinear π c₂) := fun 𝔪 ↦ by
  obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton.mp (h 𝔪)
  rw [QExpansion_mapLinear_coeff, QExpansion_mapLinear_coeff, ← map_sub, hr', ← Algebra.smul_def, map_smul, smul_eq_mul, Ideal.mem_span_singleton]
  exact dvd_mul_right a (π r')
end RingDescent

private def diamondOverOp {B : Type*} [CommRing B] (J : Finset (QExpIndex F)) (wQ : J → QExpansion F ℤ) : QExpansion F B →ₗ[B] QExpansion F B where
  toFun d := ∑ j : J, qExpToFun d j.1 • QExpansion.map (Int.castRingHom B) (wQ j)
  map_add' _ _ := by simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul, Finset.smul_sum]
private lemma diamondOverOp_map {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B) (J : Finset (QExpIndex F)) (wQ : J → QExpansion F ℤ) (d : QExpansion F A) :
    QExpansion.map g (diamondOverOp J wQ d) = diamondOverOp J wQ (QExpansion.map g d) := by
  dsimp only [diamondOverOp, LinearMap.coe_mk, AddHom.coe_mk]; rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hq : qExpToFun (QExpansion.map g d) j.1 = g (qExpToFun d j.1) := by cases j.1 <;> rfl
  rw [← QExpansion.mapSemilinear_apply g, (QExpansion.mapSemilinear g).map_smulₛₗ, QExpansion.mapSemilinear_apply, ← QExpansion.map_comp, show g.comp (Int.castRingHom A) = Int.castRingHom B from RingHom.ext_int _ _, hq]
private lemma diamondOverOp_mapLinear {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R'] (π : R' →ₗ[R] R) (J : Finset (QExpIndex F)) (wQ : J → QExpansion F ℤ) (d : QExpansion F R') :
    QExpansion.mapLinear π (diamondOverOp J wQ d) = diamondOverOp J wQ (QExpansion.mapLinear π d) := by
  dsimp only [diamondOverOp, LinearMap.coe_mk, AddHom.coe_mk]; rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hq : qExpToFun (QExpansion.mapLinear π d) j.1 = π (qExpToFun d j.1) := by cases j.1 <;> rfl
  rw [QExpansion_mapLinear_smul_intCast, hq]
private lemma map_mem_cuspFormsOver [NumberField.IsTotallyReal F] (P : PolarizationData F) (k : ℤ) (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    {d : QExpansion F A} (hd : d ∈ cuspFormsOver P k K A) : QExpansion.map g d ∈ cuspFormsOver P k K B := by
  obtain ⟨n, a, s, rfl⟩ := Submodule.mem_span_set'.mp hd; rw [map_sum]; refine Submodule.sum_mem _ fun i _ ↦ ?_; obtain ⟨z, hz, hzeq⟩ := (s i).2
  rw [← hzeq, ← QExpansion.mapSemilinear_apply g, (QExpansion.mapSemilinear g).map_smulₛₗ, QExpansion.mapSemilinear_apply, ← QExpansion.map_comp, show g.comp (Int.castRingHom A) = Int.castRingHom B from RingHom.ext_int _ _]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, hz, rfl⟩)
section DiamondAndChar
variable [NumberField.IsTotallyReal F]
/-- Central diamond operators preserve `CuspForms k (K1 𝔫)`. -/
theorem diamond_mem_CuspForms {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {f : AdelicFn F} (hf : f ∈ CuspForms k (K1 𝔫)) : diamond 𝔫 𝔞 f ∈ CuspForms k (K1 𝔫) := by
  let s := scalarGL (primeToIdele 𝔫 𝔞)
  have hcent (x : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : x * s = s * x := by ext i j; simp [s, scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
  refine ⟨⟨⟨⟨mem_automorphicSubmodule_iff.mpr fun γ hγ h ↦ by simpa [diamond, rightTranslate, mul_assoc] using mem_automorphicSubmodule_iff.mp hf.1.1.1.1 γ hγ (h * s),
    mem_invariantSubmodule_iff.mpr fun u hu z h ↦ by change f z (h * u * s) = f z (h * s); rw [mul_assoc, hcent u, ← mul_assoc]; exact mem_invariantSubmodule_iff.mp hf.1.1.1.2 u hu z (h * s)⟩,
    fun h ↦ hf.1.1.2 (h * s)⟩, fun h ↦ hf.1.2 (h * s)⟩, fun h ↦ hf.2 (h * s)⟩
/-- `Trap 1` input: the diamond operators `diamond 𝔫 𝔞` stabilize `integralCuspQExp P k (K1 𝔫)`. -/
def DiamondIntegralCuspStable (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) : Prop :=
  ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {f : AdelicFn F}, f ∈ CuspForms k (K1 𝔫) →
    (∃ c : QExpansion F ℤ, QExpansion.map (Int.castRingHom ℂ) c = qExp P k f) →
    ∃ c' : QExpansion F ℤ, QExpansion.map (Int.castRingHom ℂ) c' = qExp P k (diamond 𝔫 𝔞 f)

/-- **`Trap 6` nebentypus descent:** given `DiamondIntegralCuspStable P k 𝔫` and an `R`-linear
retraction `π : R' →ₗ[R] R` from `R'` separated by `ℂ`-points, `QExpansion.mapLinear π` preserves
`cuspFormsOverChar` (without needing `(a1)`). -/
theorem QExpansion_mapLinear_mem_cuspFormsOverChar (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (hdiam : DiamondIntegralCuspStable P k 𝔫) {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']
    (hsep' : ∀ a : R', (∀ φ : R' →+* ℂ, φ a = 0) → a = 0) (π : R' →ₗ[R] R)
    {ψ : NarrowRayClassGroup 𝔫 →* Rˣ} {c' : QExpansion F R'}
    (hc' : c' ∈ cuspFormsOverChar P k 𝔫 R' ((Units.map (algebraMap R R').toMonoidHom).comp ψ)) :
    QExpansion.mapLinear π c' ∈ cuspFormsOverChar P k 𝔫 R ψ := by
  classical
  have hc_over := QExpansion_mapLinear_mem_cuspFormsOver P k (K1 𝔫) π hc'.1
  refine ⟨hc_over, (Submodule.mem_iInf _).2 fun φ ↦ ?_⟩
  let eQ := qExpToFun (F := F) (A := ℤ); let L : Submodule ℤ (QExpIndex F → ℤ) := (integralCuspQExp P k (K1 𝔫)).toIntSubmodule.map eQ.toLinearMap
  have : Module.Finite ℤ (integralCuspQExp P k (K1 𝔫)).toIntSubmodule := instModuleFinite_integralCuspQExp P k 𝔫
  have : Module.Finite ℤ L := Module.Finite.map _ _
  obtain ⟨J, p, hp⟩ := exists_finset_saturated_retraction L fun n x hn hnx ↦ by
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hnx
    exact Submodule.mem_map.mpr ⟨eQ.symm x, integralCuspQExp_saturated P k (K1 𝔫) hn ((eQ.injective (by rw [map_zsmul, eQ.apply_symm_apply, ← hyx]; rfl) : n • eQ.symm x = y) ▸ hy), eQ.apply_symm_apply x⟩
  let vQ : J → QExpansion F ℤ := fun j ↦ eQ.symm (p (Pi.single j (1 : ℤ))).1
  have hvQ_mem (j : J) : vQ j ∈ integralCuspQExp P k (K1 𝔫) := by obtain ⟨y, hy, hyeq⟩ := Submodule.mem_map.mp (p (Pi.single j (1 : ℤ))).2; simpa [vQ, ← hyeq] using (show y ∈ integralCuspQExp P k (K1 𝔫) from hy)
  have hx_repr : ∀ x ∈ integralCuspQExp P k (K1 𝔫), x = ∑ j : J, qExpToFun x j.1 • vQ j := fun x hx ↦ by
    have hdecomp : (fun j : J ↦ (eQ x) j.1) = ∑ j : J, eQ x j.1 • Pi.single j (1 : ℤ) := by ext t; simp [Finset.sum_apply, Pi.single_apply]
    have hval := congrArg (fun z : L ↦ eQ.symm z.1) (hp ⟨eQ x, Submodule.mem_map_of_mem hx⟩)
    rw [hdecomp, map_sum, Submodule.coe_sum, map_sum] at hval; simp only [map_smul, Submodule.coe_smul_of_tower] at hval; simpa [eQ] using hval.symm
  have hhol := (CuspForms_le_ModularForms k (K1 𝔫)).trans (ModularForms_le_holomorphic k (K1 𝔫))
  let fJ (j : J) : AdelicFn F := ((mem_qExpImage_iff P k hhol).mp (hvQ_mem j)).choose
  have hfJ_mem (j : J) : fJ j ∈ CuspForms k (K1 𝔫) := ((mem_qExpImage_iff P k hhol).mp (hvQ_mem j)).choose_spec.1
  have hfJ_q (j : J) : qExp P k (fJ j) = QExpansion.map (Int.castRingHom ℂ) (vQ j) := ((mem_qExpImage_iff P k hhol).mp (hvQ_mem j)).choose_spec.2
  let wQ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (j : J) : QExpansion F ℤ := (hdiam 𝔞 (hfJ_mem j) ⟨vQ j, (hfJ_q j).symm⟩).choose
  have hwQ_spec (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (j : J) : QExpansion.map (Int.castRingHom ℂ) (wQ 𝔞 j) = qExp P k (diamond 𝔫 𝔞 (fJ j)) :=
    (hdiam 𝔞 (hfJ_mem j) ⟨vQ j, (hfJ_q j).symm⟩).choose_spec
  have hdOver_complex (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {y : QExpansion F ℂ} (hy : y ∈ cuspFormsOver P k (K1 𝔫) ℂ)
      (f : AdelicFn F) (hf : f ∈ CuspForms k (K1 𝔫)) (hfq : qExp P k f = y) : diamondOverOp J (wQ 𝔞) y = qExp P k (diamond 𝔫 𝔞 f) := by
    obtain ⟨n, a, g, rfl⟩ := Submodule.mem_span_set'.mp hy
    let xI (i : Fin n) : QExpansion F ℤ := (g i).2.choose
    have hxI_mem (i : Fin n) : xI i ∈ integralCuspQExp P k (K1 𝔫) := (g i).2.choose_spec.1
    have hxI_eq (i : Fin n) : QExpansion.map (Int.castRingHom ℂ) (xI i) = (g i).1 := (g i).2.choose_spec.2
    let f' : AdelicFn F := ∑ i : Fin n, a i • ∑ j : J, (qExpToFun (A := ℤ) (xI i) j.1 : ℂ) • fJ j
    have hf'_mem : f' ∈ CuspForms k (K1 𝔫) := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hfJ_mem j))
    have hq_sub (h : AdelicFn F) (hh : h ∈ CuspForms k (K1 𝔫)) : qExp P k h = qExpLinear P k ⟨h, hhol hh⟩ := rfl
    have hf'_q : qExp P k f' = ∑ i : Fin n, a i • (g i : QExpansion F ℂ) := by
      rw [hq_sub f' hf'_mem, show (⟨f', hhol hf'_mem⟩ : holomorphicSubmodule) = ∑ i : Fin n, a i • ∑ j : J, (qExpToFun (A := ℤ) (xI i) j.1 : ℂ) • ⟨fJ j, hhol (hfJ_mem j)⟩ from Subtype.ext (by simp [f']), map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul, map_sum, ← hxI_eq i]; congr 1; conv_rhs => rw [hx_repr (xI i) (hxI_mem i), map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul, ← hq_sub _ (hfJ_mem j), hfJ_q j, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ]
    rw [qExp_injOn P k 𝔫 (CuspForms_le_ModularForms k (K1 𝔫) hf) (CuspForms_le_ModularForms k (K1 𝔫) hf'_mem) (hfq.trans hf'_q.symm),
      hq_sub _ (diamond_mem_CuspForms 𝔞 hf'_mem), show (⟨diamond 𝔫 𝔞 f', hhol (diamond_mem_CuspForms 𝔞 hf'_mem)⟩ : holomorphicSubmodule) =
        ∑ i : Fin n, a i • ∑ j : J, (qExpToFun (A := ℤ) (xI i) j.1 : ℂ) • ⟨diamond 𝔫 𝔞 (fJ j), hhol (diamond_mem_CuspForms 𝔞 (hfJ_mem j))⟩ from Subtype.ext (by simp [f', map_sum, map_smul]), map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul, map_smul, map_sum]; congr 1
    dsimp only [diamondOverOp, LinearMap.coe_mk, AddHom.coe_mk]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hq : qExpToFun (g i : QExpansion F ℂ) j.1 = (qExpToFun (A := ℤ) (xI i) j.1 : ℂ) := by rw [← hxI_eq i]; cases j.1 <;> rfl
    rw [map_smul, hq, ← hq_sub _ (diamond_mem_CuspForms 𝔞 (hfJ_mem j)), hwQ_spec 𝔞 j]
  have hd_eigen (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) :
      diamondOverOp J (wQ 𝔞) (QExpansion.mapLinear π c') = (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : R) • QExpansion.mapLinear π c' := by
    let lam : R := (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : R)
    have hR' : diamondOverOp J (wQ 𝔞) c' = lam • c' := by
      have hφ' (φ' : R' →+* ℂ) : QExpansion.map φ' (diamondOverOp J (wQ 𝔞) c') = QExpansion.map φ' (lam • c') := by
        obtain ⟨f, hf, hfq⟩ := (mem_qExpImage_iff P k ((CuspFormsChar_le_CuspForms k 𝔫 _).trans hhol)).mp ((Submodule.mem_iInf _).1 hc'.2 φ')
        rw [QExpansion.mapSemilinear_apply] at hfq
        have hfd : diamond 𝔫 𝔞 f = φ' (algebraMap R R' lam) • f := by
          have h := (Submodule.mem_iInf _).1 hf.1.2 𝔞; rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at h; simpa [lam] using h
        rw [diamondOverOp_map φ', hdOver_complex 𝔞 (map_mem_cuspFormsOver P k (K1 𝔫) φ' hc'.1) f (CuspFormsChar_le_CuspForms k 𝔫 _ hf) hfq, hfd,
          show qExp P k (φ' (algebraMap R R' lam) • f) = φ' (algebraMap R R' lam) • qExp P k f from (qExpLinear P k).map_smul _ ⟨f, hhol (CuspFormsChar_le_CuspForms k 𝔫 _ hf)⟩, hfq]
        ext <;> simp [QExpansion.map, Algebra.smul_def]
      ext 𝔪
      · exact sub_eq_zero.mp (hsep' _ fun φ' ↦ by rw [map_sub, sub_eq_zero]; exact congrFun (congrArg Prod.fst (hφ' φ')) 𝔪)
      · exact sub_eq_zero.mp (hsep' _ fun φ' ↦ by rw [map_sub, sub_eq_zero]; exact congrFun (congrArg Prod.snd (hφ' φ')) 𝔪)
    rw [← diamondOverOp_mapLinear π, hR', map_smul]
  have hφ_over := map_mem_cuspFormsOver P k (K1 𝔫) φ hc_over
  obtain ⟨f, hf, hfq⟩ := (mem_qExpImage_iff P k hhol).mp (Submodule.span_le.mpr (by rintro _ ⟨x, hx, rfl⟩; exact hx) hφ_over)
  change QExpansion.map φ (QExpansion.mapLinear π c') ∈ qExpImage P k (CuspFormsChar k 𝔫 _)
  rw [mem_qExpImage_iff P k ((CuspFormsChar_le_CuspForms k 𝔫 _).trans hhol)]
  refine ⟨f, ⟨⟨hf.1, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩, hf.2⟩, hfq⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  refine qExp_injOn P k 𝔫 (CuspForms_le_ModularForms k (K1 𝔫) (diamond_mem_CuspForms 𝔞 hf)) ((ModularForms k (K1 𝔫)).smul_mem _ (CuspForms_le_ModularForms k (K1 𝔫) hf)) ?_
  rw [← hdOver_complex 𝔞 hφ_over f hf hfq, ← diamondOverOp_map φ, hd_eigen 𝔞, ← QExpansion.mapSemilinear_apply φ,
    (QExpansion.mapSemilinear φ).map_smulₛₗ, QExpansion.mapSemilinear_apply, ← hfq]
  exact ((qExpLinear P k).map_smul _ ⟨f, hhol hf⟩).symm

end DiamondAndChar
end QExpansionDescent
/-! ### 3. Non-zerodivisor ratio descent -/
section RatioDescent
/-- **General non-zerodivisor ratio descent (`Audit A Gap 3`):** descends `x' * a = b` along `π : R' →ₗ[R] R` (`π 1 = 1`). -/
theorem descend_ratio_of_retraction {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']
    {π : R' →ₗ[R] R} (hπ1 : π 1 = 1) {a b : R} {x' : R'}
    (heq : x' * algebraMap R R' a = algebraMap R R' b) (ha : algebraMap R R' a ∈ R'⁰) :
    π x' * a = b ∧ algebraMap R R' (π x') = x' ∧ (x' ∈ R'⁰ → π x' ∈ R⁰) := by
  have hπa (r : R) : π (algebraMap R R' r) = r := by rw [Algebra.algebraMap_eq_smul_one, map_smul, hπ1, smul_eq_mul, mul_one]
  have hmul : π x' * a = b := by have := congrArg π heq; rwa [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, hπa, mul_comm] at this
  have hlift : algebraMap R R' (π x') = x' := sub_eq_zero.mp <| (mem_nonZeroDivisors_iff.mp ha).2 _ (by rw [sub_mul, ← map_mul, hmul, heq, sub_self])
  refine ⟨hmul, hlift, fun hx' ↦ mem_nonZeroDivisors_iff.mpr ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩⟩
  · rw [← hπa y, (mem_nonZeroDivisors_iff.mp hx').1 (algebraMap R R' y) (by rw [← hlift, ← map_mul, hy, map_zero]), map_zero]
  · rw [← hπa y, (mem_nonZeroDivisors_iff.mp hx').2 (algebraMap R R' y) (by rw [← hlift, ← map_mul, hy, map_zero]), map_zero]

/-- **Case-1 Stickelberger ratio descent (`Audit A Gap 3`):** descends `x'` from
`exists_case1_stickelberger_ratio` over a finite DVR extension `O' ⊇ S.O` back to `x ∈ S.R⁰`. -/
theorem exists_case1_stickelberger_ratio_descend {ℓ : ℕ} [Fact ℓ.Prime] (hℓ_odd : ℓ ≠ 2)
    {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Field H] [NumberField H]
    [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H] (S : OddHMFSetup ℓ F H)
    [Nontrivial S.R] (hSram : S.Sram = ∅) (O' : Type) [CommRing O'] [IsDomain O'] [CharZero O']
    [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] [Algebra S.O O']
    [IsScalarTower ℤ_[ℓ] S.O O'] (Ψ : Set ((H ≃ₐ[F] H) →* O'ˣ)) [Finite Ψ] [Nonempty Ψ]
    [IsLocalRing Ψ.charGroupRing] (e : (O' ⊗[S.O] S.R) ≃ₐ[O'] Ψ.charGroupRing)
    (he_compat : ∀ z : MonoidAlgebra ℤ (H ≃ₐ[F] H),
      e (1 ⊗ₜ[S.O] algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) S.R z) =
        Set.charGroupRing.proj Ψ (MonoidAlgebra.mapRingHom (H ≃ₐ[F] H) (Int.castRingHom O') z))
    {Θ_0 : MonoidAlgebra ℚ (H ≃ₐ[F] H)} (hΘ_0 : IsStickelbergerSharpAtOneSubT F H ∅ ∅ 1 Θ_0)
    (hΘ0_ne : ∀ ψ : Ψ, charEvalRat ψ.1 Θ_0 ≠ 0) :
    ∃ N : ℕ, ∀ (k : ℕ), 2 ≤ k → (ℓ - 1) * ℓ ^ N ∣ (k - 1) →
      ∀ (Θ_k : MonoidAlgebra ℚ (H ≃ₐ[F] H)), IsStickelbergerSharpAtOneSubT F H ∅ ∅ k Θ_k →
        (∀ ψ : Ψ, charEvalRat ψ.1 Θ_k ≠ 0) → ∃ x ∈ S.R⁰,
          (∀ ψ : Ψ, algebraMap O' (FractionRing O') ((e (1 ⊗ₜ[S.O] x) : Ψ → O') ψ) * charEvalRat ψ.1 Θ_0 = charEvalRat ψ.1 Θ_k) ∧
          let : IsLocalRing S.R := isLocalRing_oddR S
          x - algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) S.R
            (∏ v ∈ primesDividing F ℓ, (1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F v)) (1 : ℤ))) ∈
            IsLocalRing.maximalIdeal S.R := by
  classical
  have : Module.Finite ℤ_[ℓ] S.O := S.finiteO
  have : Module.Finite S.O O' := Module.Finite.of_restrictScalars_finite ℤ_[ℓ] S.O O'
  obtain ⟨π_O, _, hπO1⟩ := exists_pid_retraction (algebraMap_injective_of_finite_padicInt (ℓ := ℓ) (O := S.O) (O' := O'))
  let π_R : (S.R ⊗[S.O] O') →ₗ[S.R] S.R := baseChangeRetraction π_O
  let e' : (S.R ⊗[S.O] O') ≃+* Ψ.charGroupRing := (Algebra.TensorProduct.comm S.O S.R O').toRingEquiv.trans e.toRingEquiv
  have : IsAdicComplete (Ideal.span {(ℓ : O')}) O' := isAdicComplete_span_prime_of_finite O'
  have hℓ_mem : (ℓ : O') ∈ IsLocalRing.maximalIdeal O' := (IsLocalRing.ringJacobson_eq_maximalIdeal O' ▸ IsAdicComplete.le_jacobson (Ideal.span {(ℓ : O')})) (Ideal.subset_span rfl)
  have hloc : IsLocalization.Away (ℓ : O') (FractionRing O') := by
    have hℓ0 : (ℓ : O') ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O'; obtain ⟨eℓ, uℓ, huℓ⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hℓ0 hϖ
    have heℓ : 1 ≤ eℓ := by by_contra h0; rw [show eℓ = 0 by omega, pow_zero, mul_one] at huℓ; exact (IsLocalRing.mem_maximalIdeal (ℓ : O')).mp hℓ_mem (huℓ ▸ uℓ.isUnit)
    refine ⟨?_, ?_, fun h ↦ ⟨1, by simp [IsFractionRing.injective O' (FractionRing O') h]⟩⟩
    · rintro ⟨_, m, rfl⟩; exact isUnit_iff_ne_zero.mpr (by rw [map_pow]; exact pow_ne_zero m fun h ↦ hℓ0 (IsFractionRing.injective O' (FractionRing O') (h.trans (map_zero _).symm)))
    · intro z; obtain ⟨⟨a, ⟨b, hb0⟩⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors O') z
      obtain ⟨n, ub, hub⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hb0) hϖ
      obtain ⟨c, hc⟩ : b ∣ (ℓ : O') ^ n := by rw [hub, huℓ, mul_pow, ← pow_mul]; exact mul_dvd_mul ub.isUnit.dvd (pow_dvd_pow ϖ (by nlinarith))
      exact ⟨⟨a * c, ⟨(ℓ : O') ^ n, n, rfl⟩⟩, by change z * algebraMap O' (FractionRing O') ((ℓ : O') ^ n) = algebraMap O' (FractionRing O') (a * c); rw [hc, map_mul, map_mul, ← mul_assoc, hab]⟩
  have hS0_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ (∅ : Finset (HeightOneSpectrum (𝓞 F))) → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal := fun v _ ↦ by
    by_contra hnot; have := (S.hSram v).mpr hnot; rw [hSram] at this; exact Finset.notMem_empty v this
  obtain ⟨N, hN⟩ := exists_case1_stickelberger_ratio F H ℓ hℓ_odd ∅ hS0_ram (Finset.disjoint_empty_left _) O' hℓ_mem Ψ hΘ_0 hΘ0_ne
  refine ⟨N, fun k hk2 hdvd Θ_k hΘ_k hΘk_ne ↦ ?_⟩; obtain ⟨x', hx'_nzd, hx'_eval, hx'_cong⟩ := hN k hk2 hdvd Θ_k hΘ_k hΘk_ne
  let G := (H ≃ₐ[F] H); let := Fintype.ofFinite G; let ι := algebraMap O' (FractionRing O')
  let d : ℕ := ∏ σ : G, (Θ_0.coeff σ).den * (Θ_k.coeff σ).den
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun σ _ ↦ mul_ne_zero (Θ_0.coeff σ).den_nz (Θ_k.coeff σ).den_nz
  have hclear (Θ : MonoidAlgebra ℚ G) (hΘd : ∀ σ : G, (Θ.coeff σ).den ∣ d) :
      ∃ ΘZ : MonoidAlgebra ℤ G, ∀ σ : G, (ΘZ.coeff σ : ℚ) = (d : ℚ) * Θ.coeff σ := by
    let c (τ : G) : ℤ := (Θ.coeff τ).num * (d / (Θ.coeff τ).den : ℕ)
    refine ⟨∑ τ : G, MonoidAlgebra.single τ (c τ), fun σ ↦ ?_⟩
    have hc : (∑ τ : G, MonoidAlgebra.single τ (c τ)).coeff σ = c σ := by
      simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [hc]; dsimp only [c]; rw [Int.cast_mul, Int.cast_natCast]
    conv_rhs => rw [← Rat.num_div_den (Θ.coeff σ)]
    rw [mul_div_assoc', eq_div_iff (Nat.cast_ne_zero.mpr (Θ.coeff σ).den_nz), mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel (hΘd σ)]; ring
  obtain ⟨Θ0Z, hΘ0Z⟩ := hclear Θ_0 fun σ ↦ dvd_trans (dvd_mul_right _ _) (Finset.dvd_prod_of_mem _ (Finset.mem_univ σ))
  obtain ⟨ΘkZ, hΘkZ⟩ := hclear Θ_k fun σ ↦ dvd_trans (dvd_mul_left _ _) (Finset.dvd_prod_of_mem _ (Finset.mem_univ σ))
  let a : S.R := algebraMap (MonoidAlgebra ℤ G) S.R Θ0Z; let b : S.R := algebraMap (MonoidAlgebra ℤ G) S.R ΘkZ
  have heval_clear (Θ : MonoidAlgebra ℚ G) (ΘZ : MonoidAlgebra ℤ G) (hZ : ∀ σ : G, (ΘZ.coeff σ : ℚ) = (d : ℚ) * Θ.coeff σ) (ψ : Ψ) :
      ι ((e' (algebraMap (MonoidAlgebra ℤ G) S.R ΘZ ⊗ₜ[S.O] 1) : Ψ → O') ψ) = (d : FractionRing O') * charEvalRat ψ.1 Θ := by
    change ι ((e (1 ⊗ₜ[S.O] algebraMap (MonoidAlgebra ℤ G) S.R ΘZ) : Ψ → O') ψ) = _
    rw [he_compat ΘZ, Set.charGroupRing.coe_proj_apply]; dsimp only [charEvalRat]
    have hsumZ : ΘZ = ∑ σ : G, MonoidAlgebra.single σ (ΘZ.coeff σ) := by ext σ; simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
    have hsumQ : Θ = ∑ σ : G, MonoidAlgebra.single σ (Θ.coeff σ) := by ext σ; simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
    conv_lhs => rw [hsumZ, map_sum, map_sum, map_sum]
    conv_rhs => rw [hsumQ, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hq := congrArg (Rat.cast : ℚ → FractionRing O') (hZ σ); rw [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at hq
    have hce1 : ψ.1.charEval (MonoidAlgebra.single σ ((ΘZ.coeff σ : ℤ) : O')) = (ΘZ.coeff σ : O') * (ψ.1 σ : O') := by simp [MonoidHom.charEval]
    have hce2 : ((Units.map ι.toMonoidHom).comp ψ.1).charEval (MonoidAlgebra.single σ ((Θ.coeff σ : ℚ) : FractionRing O')) = (Θ.coeff σ : FractionRing O') * ι (ψ.1 σ : O') := by simp [MonoidHom.charEval]
    simp only [MonoidAlgebra.mapRingHom_single, Int.coe_castRingHom]
    change ι (ψ.1.charEval (MonoidAlgebra.single σ (ΘZ.coeff σ : O'))) = (d : FractionRing O') * ((Units.map ι.toMonoidHom).comp ψ.1).charEval (MonoidAlgebra.single σ (Θ.coeff σ : FractionRing O'))
    rw [hce1, hce2, map_mul, map_intCast, hq]; ring
  have hrel' : e'.symm x' * algebraMap S.R (S.R ⊗[S.O] O') a = algebraMap S.R (S.R ⊗[S.O] O') b := by
    apply e'.injective; rw [map_mul, e'.apply_symm_apply]; apply Set.charGroupRing.ext; intro ψ; apply IsFractionRing.injective O' (FractionRing O')
    change ι ((x' : Ψ → O') ψ * (e' (a ⊗ₜ[S.O] 1) : Ψ → O') ψ) = ι ((e' (b ⊗ₜ[S.O] 1) : Ψ → O') ψ)
    rw [map_mul, heval_clear Θ_0 Θ0Z hΘ0Z ψ, heval_clear Θ_k ΘkZ hΘkZ ψ, mul_left_comm, hx'_eval ψ]
  have hnzd_pull {u : Ψ.charGroupRing} (hu : u ∈ (Ψ.charGroupRing)⁰) : e'.symm u ∈ (S.R ⊗[S.O] O')⁰ := mem_nonZeroDivisors_iff.mpr
    ⟨fun y hy ↦ e'.injective (((mem_nonZeroDivisors_iff.mp hu).1 (e' y) (by rw [← e'.apply_symm_apply u, ← map_mul, hy, map_zero])).trans (map_zero e').symm),
     fun y hy ↦ e'.injective (((mem_nonZeroDivisors_iff.mp hu).2 (e' y) (by rw [← e'.apply_symm_apply u, ← map_mul, hy, map_zero])).trans (map_zero e').symm)⟩
  have ha_nzd : algebraMap S.R (S.R ⊗[S.O] O') a ∈ (S.R ⊗[S.O] O')⁰ := by
    have hea : e' (algebraMap S.R (S.R ⊗[S.O] O') a) ∈ (Ψ.charGroupRing)⁰ := by
      rw [Set.charGroupRing.mem_nonZeroDivisors_iff (Ψ := Ψ) (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')]
      intro ψ h0; have := heval_clear Θ_0 Θ0Z hΘ0Z ψ; rw [show (e' (a ⊗ₜ[S.O] 1) : Ψ → O') ψ = 0 from h0, map_zero] at this
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hd0) (hΘ0_ne ψ) this.symm
    simpa [e'.symm_apply_apply] using hnzd_pull hea
  obtain ⟨_, hlift, hnzd⟩ := descend_ratio_of_retraction (π := π_R) (baseChangeRetraction_one_tmul_one hπO1) hrel' ha_nzd
  let x : S.R := π_R (e'.symm x')
  have hex : e (1 ⊗ₜ[S.O] x) = x' := by change e' (algebraMap S.R (S.R ⊗[S.O] O') x) = x'; rw [hlift, e'.apply_symm_apply]
  refine ⟨x, hnzd (hnzd_pull hx'_nzd), fun ψ ↦ by simpa [hex] using hx'_eval ψ, ?_⟩
  let _ : IsLocalRing S.R := isLocalRing_oddR S; rw [IsLocalRing.mem_maximalIdeal]; intro hu
  let E_Z : MonoidAlgebra ℤ G := ∏ v ∈ primesDividing F ℓ, (1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F v)) (1 : ℤ))
  have hE_eq : e (1 ⊗ₜ[S.O] algebraMap (MonoidAlgebra ℤ G) S.R E_Z) =
      Set.charGroupRing.proj Ψ (∏ v ∈ primesDividing F ℓ, (1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F v)) (1 : O'))) := by
    rw [he_compat E_Z]; congr 1; simp [E_Z, map_prod, MonoidAlgebra.mapRingHom_single]
  have hm (r : S.R) : (e'.toRingHom.comp (algebraMap S.R (S.R ⊗[S.O] O'))) r = e (1 ⊗ₜ[S.O] r) := rfl
  have hmap := hu.map (e'.toRingHom.comp (algebraMap S.R (S.R ⊗[S.O] O')))
  rw [map_sub, hm, hm, hex, hE_eq] at hmap
  exact (IsLocalRing.mem_maximalIdeal _).mp hx'_cong hmap

end RatioDescent
end Lib.HilbertModularForms.Silliman
