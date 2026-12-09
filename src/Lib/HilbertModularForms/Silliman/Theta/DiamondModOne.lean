module

public import Lib.HilbertModularForms.Analytic.Adelic
public import Lib.HilbertModularForms.Analytic.Components
public import Lib.HilbertModularForms.Analytic.Forms
public import Lib.HilbertModularForms.Analytic.GroupRing
public import Lib.HilbertModularForms.Analytic.HalfSpace
public import Lib.HilbertModularForms.Analytic.PolarizationData
public import Lib.HilbertModularForms.Analytic.QExpansion
public import Lib.HilbertModularForms.Geometry.Engine.ComplexAnalyticCuspBridge
public import Lib.HilbertModularForms.Hecke.CuspFiniteness
public import Lib.HilbertModularForms.Interface.CuspLabels
public import Lib.HilbertModularForms.Silliman.HasseLiftBS2
public import Lib.HilbertModularForms.Silliman.Theta.ThetaFourierUnit
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar

/-!
# `NarrowRayClassGroup 1` Diamond Action, `qExp_one`, and Level-1 `constTermMap` Linearity

Establishes the `NarrowRayClassGroup 1` diamond action `diamondAct1` on even-weight `ModularForms k (K1 1)`,
its multiplicativity under `mulFn`, `qExp_one` via `integral_unitCube_eF_eq`, and linearity of
`constTermMap P p k 1`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Theta

section DiamondModOne

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private theorem scalarGL_central (x : 𝔸ᶠ[𝓞 F, F]ˣ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    g * scalarGL x = scalarGL x * g := by
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [scalarGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem diamond_mem_ModularForms_one {k : ℤ}
    (𝔞 : idealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)))
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 (1 : (Ideal (𝓞 F))⁰))) :
    diamond 1 𝔞 f ∈ ModularForms k (K1 1) := by
  refine ⟨⟨⟨mem_automorphicSubmodule_iff.mpr fun γ hγ g ↦ ?_,
    mem_invariantSubmodule_iff.mpr fun u hu z g ↦ ?_⟩,
    fun g ↦ hf.1.2 (g * scalarGL (primeToIdele 1 𝔞))⟩,
    fun g ↦ hf.2 (g * scalarGL (primeToIdele 1 𝔞))⟩
  · simpa [diamond, rightTranslate, mul_assoc] using
      mem_automorphicSubmodule_iff.mp hf.1.1.1 γ hγ (g * scalarGL (primeToIdele 1 𝔞))
  · have h := mem_invariantSubmodule_iff.mp hf.1.1.2 u hu z (g * scalarGL (primeToIdele 1 𝔞))
    change f z (g * u * scalarGL (primeToIdele 1 𝔞)) = f z (g * scalarGL (primeToIdele 1 𝔞))
    rw [mul_assoc, scalarGL_central, ← mul_assoc]
    exact h

omit [NumberField.IsTotallyReal F] in
theorem diamond_one_mulFn (𝔞 : idealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)))
    (f₁ f₂ : AdelicFn F) :
    diamond 1 𝔞 (mulFn f₁ f₂) = mulFn (diamond 1 𝔞 f₁) (diamond 1 𝔞 f₂) := by
  ext z g; rfl

omit [NumberField.IsTotallyReal F] in
private theorem diagEmb_scalar_eq (α : Fˣ) :
    diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α) =
      scalarGL (unitEmbedding (𝓞 F) F α) := by
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [diagEmb, scalarGL, Matrix.scalar_apply, unitEmbedding]

theorem diamond_one_eq_of_rayClassMk_eq {k : ℤ} (hk : Even k)
    {𝔞 𝔟 : idealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰))}
    (heq : rayClassMk (narrowRayModulus 1) 𝔞 = rayClassMk (narrowRayModulus 1) 𝔟)
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 1)) :
    diamond 1 𝔞 f = diamond 1 𝔟 f := by
  have hmk1 : rayClassMk (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)) (𝔞 * 𝔟⁻¹) = 1 := by
    rw [map_mul, map_inv, heq, mul_inv_cancel]
  obtain ⟨α, _, hα_id⟩ := mem_ray_iff.mp (rayClassMk_eq_one_iff.mp hmk1)
  let x := primeToIdele 1 𝔞
  let y := primeToIdele 1 𝔟
  let uα := unitEmbedding (𝓞 F) F α
  let u : 𝔸ᶠ[𝓞 F, F]ˣ := (uα * y)⁻¹ * x
  have hu_int : u ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, map_mul,
      toFractionalIdeal_unitEmbedding, toFractionalIdeal_primeToIdele,
      toFractionalIdeal_primeToIdele, hα_id]
    have hcoe : ((𝔞 * 𝔟⁻¹ : idealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰))) :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) =
        (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) * (𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)⁻¹ := rfl
    rw [hcoe]; group
  have hu_K1 : scalarGL u ∈ K1 (1 : (Ideal (𝓞 F))⁰) :=
    scalarGL_mem_K1_of_sub_one_mem 1 hu_int (by simp [Ideal.one_eq_top, completedIdeal_top])
  have hx_eq : x = uα * y * u := by simp [u, mul_assoc]
  have hsc : Matrix.GeneralLinearGroup.scalar (Fin 2) α ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, Matrix.GeneralLinearGroup.val_det_apply]
    have hdet : ((Matrix.GeneralLinearGroup.scalar (Fin 2) α : GL (Fin 2) F) :
        Matrix (Fin 2) (Fin 2) F).det = (α : F) ^ 2 := by simp [Matrix.scalar_apply, sq]
    rw [hdet]
    change NumberField.IsTotallyPositive ((α : F) ^ 2)
    rw [NumberField.isTotallyPositive_iff]
    intro w hw; rw [map_pow]
    exact sq_pos_of_ne_zero ((map_ne_zero_iff _ (RingHom.injective _)).mpr α.ne_zero)
  ext z g
  change f z (g * scalarGL x) = f z (g * scalarGL y)
  rw [hx_eq, map_mul, map_mul, ← mul_assoc, mem_invariantSubmodule_iff.mp hf.1.1.2 (scalarGL u) hu_K1,
    ← mul_assoc, scalarGL_central uα g, mul_assoc, ← diagEmb_scalar_eq α]
  have haut := congr_fun (mem_automorphicSubmodule_iff.mp hf.1.1.1 _ hsc (g * scalarGL y)) z
  have hsmul : (Matrix.GeneralLinearGroup.scalar (Fin 2) α) • z = z := by
    ext w
    have hmap : toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) α) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (realEmb w).toMonoidHom α) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, Matrix.scalar_apply]
    simp [Lib.HilbertModularForms.smul_apply, hmap]
  have hfac : automorphyFactor k (Matrix.GeneralLinearGroup.scalar (Fin 2) α) z = 1 := by
    rw [automorphyFactor_scalar]; split_ifs
    · rfl
    · exact hk.neg_one_zpow
  rw [slash, hfac, one_mul, hsmul] at haut
  exact haut

theorem diamond_one_comp {k : ℤ}
    (𝔞 𝔟 : idealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)))
    (f : AdelicFn F) (hf : f ∈ ModularForms k (K1 1)) :
    diamond 1 𝔞 (diamond 1 𝔟 f) = diamond 1 (𝔞 * 𝔟) f := by
  have hx : toFractionalIdeal (primeToIdele 1 𝔟 * primeToIdele 1 𝔞) =
      ((𝔞 * 𝔟 : idealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰))) :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) := by
    rw [map_mul, toFractionalIdeal_primeToIdele, toFractionalIdeal_primeToIdele, mul_comm]; rfl
  have hx1 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ (1 : (Ideal (𝓞 F))⁰).1 →
      ((primeToIdele 1 𝔟 * primeToIdele 1 𝔞 : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = 1 := by
    intro v hv
    rw [Units.val_mul, FiniteAdeleRing.mul_apply,
      primeToIdele_apply_eq_one 1 𝔟 hv, primeToIdele_apply_eq_one 1 𝔞 hv, mul_one]
  have heq : diamond 1 𝔞 (diamond 1 𝔟 f) =
      rightTranslate (scalarGL (primeToIdele 1 𝔟 * primeToIdele 1 𝔞)) f := by
    ext z g
    simp only [diamond, rightTranslate, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]
    rw [← map_mul, mul_comm (primeToIdele 1 𝔟) (primeToIdele 1 𝔞), map_mul]
  rw [heq]
  exact diamond_eq_rightTranslate_scalarGL (𝔞 * 𝔟) hx hx1 hf

/-- Choose a representative `idealsPrimeTo (narrowRayModulus 1)` for each narrow ray class. -/
def rep1 (a : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰)) :
    idealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)) :=
  Classical.choose (rayClassMk_surjective (narrowRayModulus 1) a)

omit [NumberField.IsTotallyReal F] in
theorem rayClassMk_rep1 (a : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰)) :
    rayClassMk (narrowRayModulus 1) (rep1 a) = a :=
  Classical.choose_spec (rayClassMk_surjective (narrowRayModulus 1) a)

/-- The `NarrowRayClassGroup 1`-action on `ModularForms k (K1 1)` via `diamond 1`. -/
def diamondAct1 (a : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰)) : AdelicFn F →ₗ[ℂ] AdelicFn F :=
  diamond 1 (rep1 a)

theorem diamondAct1_eq {k : ℤ} (hk : Even k)
    (a : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰))
    (𝔞 : idealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)))
    (h𝔞 : rayClassMk (narrowRayModulus 1) 𝔞 = a)
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 1)) :
    diamondAct1 a f = diamond 1 𝔞 f :=
  diamond_one_eq_of_rayClassMk_eq hk ((rayClassMk_rep1 a).trans h𝔞.symm) hf

theorem diamondAct1_mem {k : ℤ}
    (a : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰))
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 1)) :
    diamondAct1 a f ∈ ModularForms k (K1 1) :=
  diamond_mem_ModularForms_one (rep1 a) hf

theorem diamondAct1_one {k : ℤ} (hk : Even k) {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 1)) :
    diamondAct1 1 f = f := by
  rw [diamondAct1_eq hk 1 1 (map_one _) hf]
  have h1 : toFractionalIdeal (1 : 𝔸ᶠ[𝓞 F, F]ˣ) =
      ((1 : idealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰))) :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) := by simp
  have h1' : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ (1 : (Ideal (𝓞 F))⁰).1 →
      ((1 : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = 1 := fun _ _ ↦ rfl
  rw [← diamond_eq_rightTranslate_scalarGL 1 h1 h1' hf]
  ext z g; simp [rightTranslate, scalarGL]

theorem diamondAct1_mul {k : ℤ} (hk : Even k)
    (a b : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰))
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 1)) :
    diamondAct1 a (diamondAct1 b f) = diamondAct1 (a * b) f := by
  dsimp only [diamondAct1]
  rw [diamond_one_comp _ _ f hf]
  exact (diamondAct1_eq hk (a * b) (rep1 a * rep1 b)
    (by rw [map_mul, rayClassMk_rep1, rayClassMk_rep1]) hf).symm

omit [NumberField.IsTotallyReal F] in
theorem diamondAct1_mulFn (a : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰)) (f₁ f₂ : AdelicFn F) :
    diamondAct1 a (mulFn f₁ f₂) = mulFn (diamondAct1 a f₁) (diamondAct1 a f₂) :=
  diamond_one_mulFn (rep1 a) f₁ f₂

theorem one_mem_ModularForms_zero (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) :
    (fun (_ : HilbertHalfSpace F) (_ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) ↦ (1 : ℂ)) ∈ ModularForms 0 K := by
  refine ⟨⟨⟨mem_automorphicSubmodule_iff.mpr fun γ _ g ↦ ?_,
    mem_invariantSubmodule_iff.mpr fun _ _ _ _ ↦ rfl⟩,
    fun _ ↦ isHolomorphic_const 1⟩,
    fun _ ↦ Asymptotics.isBigO_refl _ _⟩
  ext z; simp [slash, automorphyFactor, detNormFactor]

private theorem fourierCoeff_const_one_zero (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    fourierCoeff I (fun _ : HilbertHalfSpace F ↦ (1 : ℂ)) 0 = 1 := by
  rw [fourierCoeff_of_mem_dual _ (Submodule.zero_mem _)]
  have he0 : ∀ z : HilbertHalfSpace F, (1 : ℂ) * (eF (0 : F) z)⁻¹ = eF (0 : F) z := fun z ↦ by
    simp [eF]
  simp_rw [he0, integral_unitCube_eF_eq I (Submodule.zero_mem _)]; simp

private theorem fourierCoeff_const_one_pos (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {b : F} (hbpos : NumberField.IsTotallyPositive b) :
    fourierCoeff I (fun _ : HilbertHalfSpace F ↦ (1 : ℂ)) b = 0 := by
  by_cases hb : b ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)
  · rw [fourierCoeff_of_mem_dual _ hb]
    have hb0 : b ≠ 0 := fun h ↦ by
      have ht := NumberField.isTotallyPositive_iff.mp hbpos (Classical.arbitrary _) (IsTotallyReal.isReal _)
      rw [h, map_zero] at ht; exact lt_irrefl 0 ht
    have heneg : ∀ z : HilbertHalfSpace F, (1 : ℂ) * (eF b z)⁻¹ = eF (-b) z := fun z ↦ by
      simp [eF, map_neg, neg_mul, Complex.exp_neg]
    simp_rw [heneg, integral_unitCube_eF_eq I (Submodule.neg_mem _ hb)]
    simp [neg_eq_zero.not.mpr hb0]
  · exact fourierCoeff_eq_zero_of_not_mem_dual (isHolomorphic_const 1) (fun _ _ _ ↦ rfl) hb

theorem qExp_one (P : PolarizationData F) :
    qExp P 0 (fun _ _ ↦ (1 : ℂ)) = qExpOne ℂ := by
  ext 𝔪
  · simp only [qExp, qExpOne, component, normFactor, Int.cast_zero, zero_div,
      neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one]
    exact fourierCoeff_const_one_pos (periodIdeal P (posGeneratorClass 𝔪)) (posGenerator_spec P 𝔪).1
  · simp only [qExp, qExpOne, component, normFactor, Int.cast_zero, zero_div,
      neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one]
    exact fourierCoeff_const_one_zero (periodIdeal P _)

theorem constTermMap_one (P : PolarizationData F) (p : ℕ) :
    ∀ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], constTermMap P p 0 1 (fun _ _ ↦ (1 : ℂ)) g = 1 := by
  intro g
  have h1 : mkAdelicCusp (1 : (Ideal (𝓞 F))⁰) g ∈ CuspPUnram p 1 := fun v ↦ by
    have hexp : (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)).exponent v = 0 := by
      by_contra hne
      have hdvd := (Modulus.mem_support_iff _ v).mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).mpr hne)
      exact v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd (by simpa using hdvd)))
    simp [hexp]
  simp only [constTermMap, h1, ↓reduceIte]
  rw [normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P (one_mem_ModularForms_zero _)]
  have hdiff : diffNormFactor F 0 = 1 := by simp [diffNormFactor]
  have hwt : adelicConstWeight 0 g = 1 := by simp [adelicConstWeight]
  have hraw : rawConstTerm 1 (fun _ _ ↦ (1 : ℂ)) g = 1 :=
    rawConstTerm_eq_of_tendsto (one_mem_ModularForms_zero _) tendsto_const_nhds
  simp [adelicNormConstTerm, hdiff, hwt, hraw]

theorem constTermMap_sum_one {ι : Type*} [DecidableEq ι] (P : PolarizationData F) (p : ℕ)
    {k : ℤ} (s : Finset ι) (f : ι → AdelicFn F)
    (hf : ∀ i ∈ s, f i ∈ ModularForms k (K1 1)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    constTermMap P p k 1 (∑ i ∈ s, f i) g = ∑ i ∈ s, constTermMap P p k 1 (f i) g := by
  induction s using Finset.induction_on with
  | empty =>
    simp [constTermMap, normConstTermAdelic, normConstTerm, fourierCoeff_of_mem_dual _ (Submodule.zero_mem _)]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hmem_s : (∑ j ∈ s, f j) ∈ ModularForms k (K1 1) :=
      Submodule.sum_mem _ fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hmem_i := hf i (Finset.mem_insert_self i s)
    have hmem_add := (ModularForms k (K1 1)).add_mem hmem_i hmem_s
    have hadd := rawConstTerm_add hmem_i hmem_s g
    have ihs := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simp only [constTermMap] at ihs ⊢
    split_ifs with hmk
    · have ih' : normConstTermAdelic P k 1 (∑ j ∈ s, f j) g =
          ∑ j ∈ s, normConstTermAdelic P k 1 (f j) g := by simpa [hmk] using ihs
      rw [normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hmem_add,
        normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hmem_i,
        ← ih', normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hmem_s]
      simp only [adelicNormConstTerm, hadd]; ring
    · simp

theorem constTermMap_smul_one (P : PolarizationData F) (p : ℕ) {k : ℤ} (c : ℂ)
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 1)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    constTermMap P p k 1 (c • f) g = c * constTermMap P p k 1 f g := by
  have hmem := (ModularForms k (K1 1)).smul_mem c hf
  simp only [constTermMap]; split_ifs
  · rw [normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hmem,
      normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hf]
    simp only [adelicNormConstTerm, rawConstTerm_smul c hf g]; ring
  · simp

/-- Pointwise `n`-th power of an adelic function under `mulFn`. -/
def fnPow (f : AdelicFn F) : ℕ → AdelicFn F
  | 0 => fun _ _ ↦ 1
  | n + 1 => mulFn (fnPow f n) f

omit [NumberField.IsTotallyReal F] in
theorem fnPow_zero (f : AdelicFn F) : fnPow f 0 = fun _ _ ↦ 1 := rfl
omit [NumberField.IsTotallyReal F] in
theorem fnPow_succ (f : AdelicFn F) (n : ℕ) : fnPow f (n + 1) = mulFn (fnPow f n) f := rfl

omit [NumberField.IsTotallyReal F] in
theorem fnPow_one (f : AdelicFn F) : fnPow f 1 = f := by
  ext z g; simp [fnPow, mulFn]

omit [NumberField.IsTotallyReal F] in
theorem fnPow_add (f : AdelicFn F) (a : ℕ) : ∀ b : ℕ, fnPow f (a + b) = mulFn (fnPow f a) (fnPow f b)
  | 0 => by ext z g; simp [fnPow, mulFn]
  | b + 1 => by
    rw [← add_assoc, fnPow_succ, fnPow_add f a b, fnPow_succ]
    ext z g; simp [mulFn]; ring

theorem fnPow_mem_ModularForms {k : ℤ} {K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    {f : AdelicFn F} (hf : f ∈ ModularForms k K) :
    ∀ n : ℕ, fnPow f n ∈ ModularForms (n * k) K
  | 0 => by simpa [fnPow] using one_mem_ModularForms_zero K
  | n + 1 => by
    have ih := fnPow_mem_ModularForms hf n
    have h := mulFn_mem_ModularForms ih hf
    simpa [fnPow, add_mul, one_mul] using h

theorem qExp_fnPow (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    ∀ n : ℕ, qExp P (n * k) (fnPow f n) = qExpPow P (qExp P k f) n
  | 0 => by simpa [fnPow, qExpPow] using qExp_one P
  | n + 1 => by
    have hmul := qExp_mulFn P (fnPow_mem_ModularForms hf n) hf
    have ih := qExp_fnPow P hf n
    simpa [fnPow, qExpPow, add_mul, one_mul, ih] using hmul

theorem constTermMap_fnPow (P : PolarizationData F) (p : ℕ) {k : ℤ}
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 1)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    ∀ n : ℕ, constTermMap P p (n * k) 1 (fnPow f n) g = (constTermMap P p k 1 f g) ^ n
  | 0 => by simpa [fnPow] using constTermMap_one P p g
  | n + 1 => by
    have hmul := constTermMap_mulFn P p (fnPow_mem_ModularForms hf n) hf g
    have ih := constTermMap_fnPow P p hf g n
    simpa [fnPow, add_mul, one_mul, ih, pow_succ] using hmul

omit [NumberField.IsTotallyReal F] in
theorem diamond_one_fnPow (𝔞 : idealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)))
    (f : AdelicFn F) :
    ∀ n : ℕ, diamond 1 𝔞 (fnPow f n) = fnPow (diamond 1 𝔞 f) n
  | 0 => rfl
  | n + 1 => by
    rw [fnPow_succ, diamond_one_mulFn, diamond_one_fnPow 𝔞 f n, fnPow_succ]

omit [NumberField.IsTotallyReal F] in
theorem diamondAct1_fnPow (a : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰)) (f : AdelicFn F)
    (n : ℕ) :
    diamondAct1 a (fnPow f n) = fnPow (diamondAct1 a f) n :=
  diamond_one_fnPow (rep1 a) f n

/-- Pointwise `mulFn` product over a `Finset`, of weight `s.card * k`. -/
def mulFnProd {ι : Type*} (s : Finset ι) (f : ι → AdelicFn F) : AdelicFn F :=
  fun z g ↦ ∏ i ∈ s, f i z g

omit [NumberField.IsTotallyReal F] in
theorem mulFnProd_empty {ι : Type*} (f : ι → AdelicFn F) :
    mulFnProd ∅ f = fun _ _ ↦ 1 := by
  ext z g; simp [mulFnProd]

omit [NumberField.IsTotallyReal F] in
theorem mulFnProd_insert {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    (f : ι → AdelicFn F) :
    mulFnProd (insert i s) f = mulFn (f i) (mulFnProd s f) := by
  ext z g; simp [mulFnProd, mulFn, Finset.prod_insert hi]

theorem mulFnProd_mem_ModularForms {ι : Type*} [DecidableEq ι] (s : Finset ι) (k : ℤ)
    (f : ι → AdelicFn F) (hf : ∀ i ∈ s, f i ∈ ModularForms k (K1 1)) :
    mulFnProd s f ∈ ModularForms (s.card * k) (K1 1) := by
  induction s using Finset.induction_on with
  | empty => simpa [mulFnProd_empty] using one_mem_ModularForms_zero (K1 1)
  | @insert i s hi ih =>
    rw [mulFnProd_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm _ k]
    exact mulFn_mem_ModularForms (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

omit [NumberField.IsTotallyReal F] in
theorem diamondAct1_mulFnProd {ι : Type*} (s : Finset ι)
    (a : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰)) (f : ι → AdelicFn F) :
    diamondAct1 a (mulFnProd s f) = mulFnProd s (fun i ↦ diamondAct1 a (f i)) := by
  ext z g; simp [diamondAct1, diamond, rightTranslate, mulFnProd]

end DiamondModOne

end Lib.HilbertModularForms.Silliman.Theta
