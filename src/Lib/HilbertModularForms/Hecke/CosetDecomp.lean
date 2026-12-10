module

public import Lib.HilbertModularForms.Hecke.Operators
import Mathlib.Tactic.TypeStar

/-!
# Explicit left-coset decompositions of `K₁(𝔫) diag(ϖ_𝔮, 1) K₁(𝔫)`

Provides local prime uniformizers `primeUniformizer`, local upper-triangular left-coset
representatives `heckeCosetRep 𝔮 h𝔮 r` (`r : 𝓞 F ⧸ 𝔮.1`), and the extra representative
`heckeInfRep 𝔮 h𝔮 = diag(1, ϖ_𝔮)` occurring when `𝔮 ∤ 𝔫`. All representatives are supported
solely at the single finite place `v = primePlace 𝔮 h𝔮`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- The height-one prime spectrum point attached to a nonzero prime ideal `𝔮`. -/
def primePlace (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) : HeightOneSpectrum (𝓞 F) :=
  ⟨𝔮.1, h𝔮, by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2⟩

/-- A finite idele generating `𝔮` and equal to `1` at every finite place `v ≠ primePlace 𝔮 h𝔮`. -/
def primeUniformizer (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) : 𝔸ᶠ[𝓞 F, F]ˣ :=
  Classical.epsilon fun ϖ : 𝔸ᶠ[𝓞 F, F]ˣ ↦
    toFractionalIdeal ϖ = FractionalIdeal.mk0 F 𝔮 ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v ≠ primePlace 𝔮 h𝔮 → (ϖ : 𝔸ᶠ[𝓞 F, F]) v = 1

/-- The finite adele equal to `a` at the single finite place `v` and `0` at all `w ≠ v`. -/
def localAdele (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) : 𝔸ᶠ[𝓞 F, F] :=
  FiniteAdeleRing.single F v (algebraMap (𝓞 F) (v.adicCompletion F) a)

/-- Local upper-triangular left-coset representative `[[ϖ_𝔮, r], [0, 1]]` supported solely at
`v = primePlace 𝔮 h𝔮` (equal to `1` at all other places). -/
def heckeCosetRep (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) (r : 𝓞 F ⧸ 𝔮.1) :
    GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
  Matrix.GeneralLinearGroup.upperRightHom (localAdele (primePlace 𝔮 h𝔮) r.out) *
    diagGL (primeUniformizer 𝔮 h𝔮) 1

/-- Extra left-coset representative `diag(1, ϖ_𝔮)` occurring in `T_𝔮` when `𝔮 ∤ 𝔫`, supported
solely at `v = primePlace 𝔮 h𝔮`. -/
def heckeInfRep (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
  diagGL 1 (primeUniformizer 𝔮 h𝔮)

/-! ### Specification of `primeUniformizer` and local support properties -/

theorem exists_primeUniformizer (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) :
    ∃ ϖ : 𝔸ᶠ[𝓞 F, F]ˣ,
      toFractionalIdeal ϖ = FractionalIdeal.mk0 F 𝔮 ∧
        ∀ v : HeightOneSpectrum (𝓞 F), v ≠ primePlace 𝔮 h𝔮 → (ϖ : 𝔸ᶠ[𝓞 F, F]) v = 1 := by
  classical
  obtain ⟨x₀, hx₀⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔮)
  let v₀ := primePlace 𝔮 h𝔮
  let f : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F :=
    fun v ↦ if v = v₀ then (x₀ : 𝔸ᶠ[𝓞 F, F]) v else 1
  have hfin_ne : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, v ≠ v₀ :=
    Filter.eventually_cofinite.mpr (by simp)
  let b : 𝔸ᶠ[𝓞 F, F] := ⟨f, by filter_upwards [hfin_ne] with v hne; simp [f, hne, one_mem]⟩
  have hb : IsUnit b := isUnit_iff.mpr
    ⟨fun v ↦ by change f v ≠ 0; by_cases hv : v = v₀ <;> simp [f, hv, coe_units_apply_ne_zero x₀ v],
     by filter_upwards [hfin_ne] with v hne; change Valued.v (f v) = 1; simp [f, hne]⟩
  refine ⟨hb.unit, ?_, fun v hv ↦ by change f v = 1; have hne : v ≠ v₀ := hv; simp [f, hne]⟩
  have hord (v : HeightOneSpectrum (𝓞 F)) : adicOrd hb.unit v = adicOrd x₀ v := by
    by_cases hv : v = v₀
    · subst hv
      rw [adicOrd_def, adicOrd_def, IsUnit.unit_spec, show b v₀ = (x₀ : 𝔸ᶠ[𝓞 F, F]) v₀ by
        change f v₀ = _; simp [f]]
    · have hzero : adicOrd x₀ v = 0 := by
        rw [← count_coe_toFractionalIdeal x₀ v, hx₀, FractionalIdeal.coe_mk0]
        refine (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero 𝔮.2)).mpr
          fun hdvd ↦ hv (HeightOneSpectrum.ext ((h𝔮.isMaximal (by
            simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2)).eq_of_le
              v.isPrime.ne_top (Ideal.le_of_dvd hdvd)).symm)
      rw [adicOrd_def, IsUnit.unit_spec, show b v = 1 by change f v = 1; simp [f, hv],
        map_one, WithZero.log_one, neg_zero, hzero]
  rw [toFractionalIdeal_apply]; simp_rw [hord]; rw [← toFractionalIdeal_apply, hx₀]

theorem toFractionalIdeal_primeUniformizer (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) :
    toFractionalIdeal (primeUniformizer 𝔮 h𝔮) = FractionalIdeal.mk0 F 𝔮 :=
  (Classical.epsilon_spec (exists_primeUniformizer 𝔮 h𝔮)).1

theorem primeUniformizer_apply_ne (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ≠ primePlace 𝔮 h𝔮) :
    ((primeUniformizer 𝔮 h𝔮 : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = 1 :=
  (Classical.epsilon_spec (exists_primeUniformizer 𝔮 h𝔮)).2 v hv

theorem localAdele_mem_integralAdeles (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) :
    localAdele v a ∈ integralAdeles (𝓞 F) F := by
  rw [localAdele, mem_integralAdeles, single_mem_integralAdeles_iff,
    IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F)]
  exact mem_integralAdeles.mp ((algebraMap_mem_integralAdeles_iff (R := 𝓞 F)
    (algebraMap (𝓞 F) F a)).mpr ⟨a, rfl⟩) v

theorem heckeCosetRep_apply_ne (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) (r : 𝓞 F ⧸ 𝔮.1)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ≠ primePlace 𝔮 h𝔮) (i j : Fin 2) :
    ((heckeCosetRep 𝔮 h𝔮 r : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v =
      (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v := by
  have h1 := primeUniformizer_apply_ne 𝔮 h𝔮 hv
  have h0 : localAdele (primePlace 𝔮 h𝔮) r.out v = 0 := by rw [localAdele, single_apply_of_ne hv]
  fin_cases i <;> fin_cases j <;>
    simp [heckeCosetRep, diagGL, Matrix.mul_apply, Fin.sum_univ_two, h1, h0]

theorem heckeInfRep_apply_ne (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ≠ primePlace 𝔮 h𝔮) (i j : Fin 2) :
    ((heckeInfRep 𝔮 h𝔮 : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v =
      (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v := by
  have h1 := primeUniformizer_apply_ne 𝔮 h𝔮 hv
  fin_cases i <;> fin_cases j <;> simp [heckeInfRep, diagGL, TauCeti.diagGL_apply, h1]

private theorem commute_of_disjoint_places {v₁ v₂ : HeightOneSpectrum (𝓞 F)} (hne : v₁ ≠ v₂)
    {g₁ g₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (h₁ : ∀ i j (v : HeightOneSpectrum (𝓞 F)), v ≠ v₁ →
      (g₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v =
        (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v)
    (h₂ : ∀ i j (v : HeightOneSpectrum (𝓞 F)), v ≠ v₂ →
      (g₂ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v =
        (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v) :
    g₁ * g₂ = g₂ * g₁ := by
  apply Units.ext; apply Matrix.ext; intro i j; apply Subtype.ext; funext v
  change (∑ k : Fin 2, (g₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i k *
      (g₂ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) k j) v =
    (∑ k : Fin 2, (g₂ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i k *
      (g₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) k j) v
  simp only [Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply]
  by_cases hv₁ : v = v₁
  · have hv₂ : v ≠ v₂ := hv₁ ▸ hne; fin_cases i <;> fin_cases j <;> simp [h₂ _ _ v hv₂]
  · fin_cases i <;> fin_cases j <;> simp [h₁ _ _ v hv₁]

theorem heckeCosetRep_comm_of_ne {𝔮₁ 𝔮₂ : (Ideal (𝓞 F))⁰} (h₁ : 𝔮₁.1.IsPrime)
    (h₂ : 𝔮₂.1.IsPrime) (hne : 𝔮₁ ≠ 𝔮₂) (r₁ : 𝓞 F ⧸ 𝔮₁.1) (r₂ : 𝓞 F ⧸ 𝔮₂.1) :
    heckeCosetRep 𝔮₁ h₁ r₁ * heckeCosetRep 𝔮₂ h₂ r₂ =
      heckeCosetRep 𝔮₂ h₂ r₂ * heckeCosetRep 𝔮₁ h₁ r₁ :=
  commute_of_disjoint_places (fun h ↦ hne (Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)))
    (fun i j _ hv ↦ heckeCosetRep_apply_ne 𝔮₁ h₁ r₁ hv i j)
    (fun i j _ hv ↦ heckeCosetRep_apply_ne 𝔮₂ h₂ r₂ hv i j)

theorem heckeCosetRep_comm_heckeInfRep_of_ne {𝔮₁ 𝔮₂ : (Ideal (𝓞 F))⁰} (h₁ : 𝔮₁.1.IsPrime)
    (h₂ : 𝔮₂.1.IsPrime) (hne : 𝔮₁ ≠ 𝔮₂) (r₁ : 𝓞 F ⧸ 𝔮₁.1) :
    heckeCosetRep 𝔮₁ h₁ r₁ * heckeInfRep 𝔮₂ h₂ =
      heckeInfRep 𝔮₂ h₂ * heckeCosetRep 𝔮₁ h₁ r₁ :=
  commute_of_disjoint_places (fun h ↦ hne (Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)))
    (fun i j _ hv ↦ heckeCosetRep_apply_ne 𝔮₁ h₁ r₁ hv i j)
    (fun i j _ hv ↦ heckeInfRep_apply_ne 𝔮₂ h₂ hv i j)

theorem heckeInfRep_comm_of_ne {𝔮₁ 𝔮₂ : (Ideal (𝓞 F))⁰} (h₁ : 𝔮₁.1.IsPrime)
    (h₂ : 𝔮₂.1.IsPrime) (hne : 𝔮₁ ≠ 𝔮₂) :
    heckeInfRep 𝔮₁ h₁ * heckeInfRep 𝔮₂ h₂ =
      heckeInfRep 𝔮₂ h₂ * heckeInfRep 𝔮₁ h₁ :=
  commute_of_disjoint_places (fun h ↦ hne (Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)))
    (fun i j _ hv ↦ heckeInfRep_apply_ne 𝔮₁ h₁ hv i j)
    (fun i j _ hv ↦ heckeInfRep_apply_ne 𝔮₂ h₂ hv i j)

theorem heckeInfRep_eq_scalar_mul_diag_inv (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) :
    heckeInfRep 𝔮 h𝔮 =
      scalarGL (primeUniformizer 𝔮 h𝔮) * diagGL (primeUniformizer 𝔮 h𝔮)⁻¹ 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [heckeInfRep, scalarGL, diagGL, TauCeti.diagGL_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Explicit left-coset decompositions for `heckeT` / `heckeU` -/
private theorem primeUniformizer_mem_integralAdeles (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) :
    ((primeUniformizer 𝔮 h𝔮 : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by
  rw [← toFractionalIdeal_le_one_iff, toFractionalIdeal_primeUniformizer, FractionalIdeal.coe_mk0]; exact FractionalIdeal.coeIdeal_le_one
private theorem primeUniformizer_inv_apply_ne (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) {v : HeightOneSpectrum (𝓞 F)} (hv : v ≠ primePlace 𝔮 h𝔮) :
    (((primeUniformizer 𝔮 h𝔮)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = 1 := by
  have h : (((primeUniformizer 𝔮 h𝔮)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v * ((primeUniformizer 𝔮 h𝔮 : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = 1 := by
    rw [← FiniteAdeleRing.mul_apply, Units.inv_mul, FiniteAdeleRing.one_apply]
  rwa [primeUniformizer_apply_ne 𝔮 h𝔮 hv, mul_one] at h
private theorem valued_primeUniformizer_self (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) :
    Valued.v (((primeUniformizer 𝔮 h𝔮 : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) (primePlace 𝔮 h𝔮)) = WithZero.exp (-1) := by
  have hord : adicOrd (primeUniformizer 𝔮 h𝔮) (primePlace 𝔮 h𝔮) = 1 := by
    rw [← count_coe_toFractionalIdeal, toFractionalIdeal_primeUniformizer, FractionalIdeal.coe_mk0]; exact FractionalIdeal.count_self F _
  rw [adicOrd_def, neg_eq_iff_eq_neg] at hord; rw [← WithZero.exp_log (valued_coe_units_apply_ne_zero _ (primePlace 𝔮 h𝔮)), hord]
private theorem diagGL_inv (a b : 𝔸ᶠ[𝓞 F, F]ˣ) : (diagGL a b)⁻¹ = diagGL a⁻¹ b⁻¹ :=
  inv_eq_of_mul_eq_one_left <| by ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two]
private theorem det_diagGL (a b : 𝔸ᶠ[𝓞 F, F]ˣ) : Matrix.GeneralLinearGroup.det (diagGL a b) = a * b := Units.ext (by simp [diagGL])
private theorem primeUniformizer_inv_mul_mem_integralAdeles (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) {x : 𝔸ᶠ[𝓞 F, F]}
    (hv₀ : Valued.v (x (primePlace 𝔮 h𝔮)) ≤ WithZero.exp (-1)) (hne : ∀ v, v ≠ primePlace 𝔮 h𝔮 → x v ∈ v.adicCompletionIntegers F) :
    (((primeUniformizer 𝔮 h𝔮)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * x ∈ integralAdeles (𝓞 F) F := by
  rw [mem_integralAdeles]; intro v; rw [HeightOneSpectrum.mem_adicCompletionIntegers, FiniteAdeleRing.mul_apply, map_mul]
  by_cases hv : v = primePlace 𝔮 h𝔮
  · subst hv; rw [valued_coe_units_inv_apply, valued_primeUniformizer_self, ← WithZero.exp_neg, neg_neg]
    exact (mul_le_mul' le_rfl hv₀).trans_eq (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])
  · rw [primeUniformizer_inv_apply_ne 𝔮 h𝔮 hv, map_one, one_mul]; exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp (hne v hv)
private theorem heckeT_eq_smul_heckeOperator (k : ℤ) (𝔫 𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) {f : AdelicFn F} (hf : f ∈ invariantSubmodule (K1 𝔫)) :
    heckeT k 𝔫 𝔮 f = heckeNormFactor k 𝔮 • heckeOperator (diagGL (primeUniformizer 𝔮 h𝔮) 1) (K1 𝔫) f := by
  rw [heckeT, LinearMap.smul_apply]; congr 1
  have := finite_decompQuotient_K1 𝔫 (diagGL (idealIdele (FractionalIdeal.mk0 F 𝔮)) 1)
  have := finite_decompQuotient_K1 𝔫 (diagGL (primeUniformizer 𝔮 h𝔮) 1)
  let u := (idealIdele (FractionalIdeal.mk0 F 𝔮))⁻¹ * primeUniformizer 𝔮 h𝔮
  obtain ⟨hu1, hu2⟩ := mem_integralUnits_iff_val_mem_and_inv_mem.mp <| show u ∈ integralUnits (𝓞 F) F by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, toFractionalIdeal_idealIdele, toFractionalIdeal_primeUniformizer, inv_mul_cancel]
  have hdiag : diagGL u 1 ∈ K1 𝔫 := mem_level1_iff.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [diagGL, TauCeti.diagGL_apply, hu1, zero_mem, one_mem],
     fun i j ↦ by rw [diagGL_inv]; fin_cases i <;> fin_cases j <;> simp [diagGL, TauCeti.diagGL_apply, hu2, zero_mem, one_mem],
     by convert (completedIdeal F 𝔫.1).zero_mem; apply Subtype.ext; simp [diagGL, TauCeti.diagGL_apply],
     by convert (completedIdeal F 𝔫.1).zero_mem; apply Subtype.ext; simp [diagGL, TauCeti.diagGL_apply]⟩
  refine (heckeOperator_eq_of_mem_doubleCoset (mem_doubleCoset.mpr ⟨1, (K1 𝔫).one_mem, diagGL u 1, hdiag, ?_⟩) hf).symm
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL, TauCeti.diagGL_apply, Matrix.mul_apply, Fin.sum_univ_two, u]
private theorem mem_K1_of_entries {𝔫 : (Ideal (𝓞 F))⁰} {M k : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hk : k ∈ K1 𝔫) (hdet : Matrix.GeneralLinearGroup.det M = Matrix.GeneralLinearGroup.det k)
    (hent : ∀ i j, (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F)
    (hc : (⟨_, hent 1 0⟩ : integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1) (hd : (⟨_, hent 1 1⟩ - 1 : integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1) : M ∈ K1 𝔫 := by
  rw [mem_level1_iff]; have hk_inv := (mem_level1_iff.mp hk).2.1
  have hdet_inv : (((Matrix.GeneralLinearGroup.det M)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by
    rw [show (((Matrix.GeneralLinearGroup.det M)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) = Matrix.det (↑k⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) by
      rw [hdet, ← map_inv, Matrix.GeneralLinearGroup.val_det_apply], Matrix.det_fin_two]
    exact sub_mem (mul_mem (hk_inv 0 0) (hk_inv 1 1)) (mul_mem (hk_inv 0 1) (hk_inv 1 0))
  have h1 : (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * ((((Matrix.GeneralLinearGroup.det M)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) •
      Matrix.adjugate (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, ← Matrix.GeneralLinearGroup.val_det_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have hinv_eq : (↑M⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = (((Matrix.GeneralLinearGroup.det M)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) •
      Matrix.adjugate (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) :=
    (by rw [h1, Matrix.mul_one] : (↑M⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = ↑M⁻¹ * ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * _)).trans
      (by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul])
  refine ⟨hent, fun i j ↦ ?_, hc, hd⟩; rw [hinv_eq, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> dsimp only <;> exact mul_mem hdet_inv (by first | exact hent _ _ | exact neg_mem (hent _ _))
private theorem heckeCosetRep_inv_coe (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) (r : 𝓞 F ⧸ 𝔮.1) :
    (↑(heckeCosetRep 𝔮 h𝔮 r)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = !![(((primeUniformizer 𝔮 h𝔮)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]),
      -(((primeUniformizer 𝔮 h𝔮)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * localAdele (primePlace 𝔮 h𝔮) r.out; 0, 1] := by
  rw [heckeCosetRep, mul_inv_rev, diagGL_inv, inv_one, Units.val_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two]
private theorem heckeCosetRep_mem_doubleCoset (𝔫 𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) (r : 𝓞 F ⧸ 𝔮.1) :
    heckeCosetRep 𝔮 h𝔮 r ∈ doubleCoset (diagGL (primeUniformizer 𝔮 h𝔮) 1) (K1 𝔫 : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (K1 𝔫) :=
  mem_doubleCoset.mpr ⟨_, upperRightHom_mem_level1 (localAdele_mem_integralAdeles (primePlace 𝔮 h𝔮) r.out) 𝔫.1, 1, (K1 𝔫).one_mem, by simp [heckeCosetRep]⟩
private theorem heckeCosetRep_quot_inj (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) (𝔫 : (Ideal (𝓞 F))⁰) :
    Function.Injective fun r : 𝓞 F ⧸ 𝔮.1 ↦ (heckeCosetRep 𝔮 h𝔮 r : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫) := by
  intro r₁ r₂ h; rw [QuotientGroup.eq] at h; let v₀ := primePlace 𝔮 h𝔮; let ϖ := primeUniformizer 𝔮 h𝔮
  have hv01 : Valued.v (((↑(heckeCosetRep 𝔮 h𝔮 r₁)⁻¹ * heckeCosetRep 𝔮 h𝔮 r₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 v₀) ≤ 1 :=
    (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v₀).mp (mem_integralAdeles.mp ((mem_level1_iff.mp h).1 0 1) v₀)
  have hcalc : ((↑(heckeCosetRep 𝔮 h𝔮 r₁)⁻¹ * heckeCosetRep 𝔮 h𝔮 r₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 =
      ((ϖ⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (localAdele v₀ r₂.out - localAdele v₀ r₁.out) := by
    rw [Units.val_mul, heckeCosetRep_inv_coe, heckeCosetRep, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]; simp [Matrix.mul_apply, Fin.sum_univ_two, diagGL, v₀, ϖ]; ring
  rw [hcalc, FiniteAdeleRing.mul_apply, map_mul, valued_coe_units_inv_apply, valued_primeUniformizer_self, FiniteAdeleRing.sub_apply, localAdele,
    single_apply_self, localAdele, single_apply_self, ← map_sub, IsScalarTower.algebraMap_apply (𝓞 F) F (v₀.adicCompletion F),
    show (algebraMap F (v₀.adicCompletion F)) (algebraMap (𝓞 F) F (r₂.out - r₁.out)) = ((algebraMap (𝓞 F) F (r₂.out - r₁.out)) : v₀.adicCompletion F) from rfl,
    v₀.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_of_algebraMap] at hv01
  have hle : v₀.intValuation (r₂.out - r₁.out) ≤ WithZero.exp (-1) := by simpa [← mul_assoc, ← WithZero.exp_add] using mul_le_mul' (le_refl (WithZero.exp (-1 : ℤ))) hv01
  have hmem : r₂.out - r₁.out ∈ 𝔮.1 := by simpa [v₀, primePlace] using (v₀.intValuation_le_pow_iff_mem (r₂.out - r₁.out) 1).mp hle
  rw [← Quotient.out_eq r₁, ← Quotient.out_eq r₂]; exact (Ideal.Quotient.eq.mpr hmem).symm
private theorem exists_heckeCosetRep_of_valued_d_eq_one (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) {𝔫 : (Ideal (𝓞 F))⁰} {k : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hk : k ∈ K1 𝔫) (hd1 : Valued.v ((k : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 (primePlace 𝔮 h𝔮)) = 1) :
    ∃ r : 𝓞 F ⧸ 𝔮.1, (heckeCosetRep 𝔮 h𝔮 r : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫) = k * diagGL (primeUniformizer 𝔮 h𝔮) 1 := by
  let v₀ := primePlace 𝔮 h𝔮; let ϖ := primeUniformizer 𝔮 h𝔮; let b := (k : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1; let d := (k : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1
  have ⟨hk_int, _, hkc, hkd⟩ := mem_level1_iff.mp hk
  have hy₀_mem : single F v₀ (b v₀ * (d v₀)⁻¹) ∈ integralAdeles (𝓞 F) F := by
    rw [mem_integralAdeles, single_mem_integralAdeles_iff, HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀, hd1, inv_one, mul_one]
    exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v₀).mp (mem_integralAdeles.mp (hk_int 0 1) v₀)
  obtain ⟨s, hs⟩ := exists_sub_mem_completedIdeal v₀.ne_bot ⟨_, hy₀_mem⟩; let r : 𝓞 F ⧸ 𝔮.1 := Ideal.Quotient.mk 𝔮.1 s
  have hmem_sub : ⟨_, hy₀_mem⟩ - algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) r.out ∈ completedIdeal F 𝔮.1 := by
    have hrs : algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (r.out - s) ∈ completedIdeal F 𝔮.1 :=
      algebraMap_mem_completedIdeal (Ideal.Quotient.eq.mp (Quotient.out_eq r))
    rw [map_sub] at hrs
    exact (sub_sub_sub_cancel_right ⟨_, hy₀_mem⟩ (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) r.out) (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) s) : _ = _) ▸
      sub_mem (hs : _ ∈ completedIdeal F 𝔮.1) hrs
  have hval_bd : Valued.v (b v₀ - algebraMap (𝓞 F) (v₀.adicCompletion F) r.out * d v₀) ≤ WithZero.exp (-1) := by
    have hd_ne : d v₀ ≠ 0 := fun h0 ↦ absurd (by rw [h0, map_zero] at hd1; exact hd1) zero_ne_one
    have hsub := valued_le_of_mem_completedIdeal (v := v₀) (k := 1) (by simp [v₀, primePlace]) hmem_sub; rw [Subalgebra.coe_sub, FiniteAdeleRing.sub_apply, single_apply_self] at hsub
    rw [show b v₀ - algebraMap (𝓞 F) (v₀.adicCompletion F) r.out * d v₀ = (b v₀ * (d v₀)⁻¹ - algebraMap (𝓞 F) (v₀.adicCompletion F) r.out) * d v₀ by
      rw [sub_mul, mul_assoc, inv_mul_cancel₀ hd_ne, mul_one], map_mul, hd1, mul_one]; exact hsub
  refine ⟨r, QuotientGroup.eq.mpr ?_⟩; let M := (heckeCosetRep 𝔮 h𝔮 r)⁻¹ * (k * diagGL ϖ 1)
  have hM_eq : (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = !![(k : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 - localAdele v₀ r.out * (k : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0,
      ((ϖ⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (b - localAdele v₀ r.out * d); (k : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 * (ϖ : 𝔸ᶠ[𝓞 F, F]), d] := by
    have hϖ : (((ϖ⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (ϖ : 𝔸ᶠ[𝓞 F, F])) = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    apply Matrix.ext; intro i j; dsimp only [M]; rw [Units.val_mul, Units.val_mul, heckeCosetRep_inv_coe]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, diagGL, b, d, ϖ, v₀]
    · linear_combination ((k : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 - localAdele v₀ r.out * (k : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) * hϖ
    · ring
  have hM_int : ∀ i j, (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> rw [hM_eq] <;> dsimp only
    · exact sub_mem (hk_int 0 0) (mul_mem (localAdele_mem_integralAdeles _ _) (hk_int 1 0))
    · refine primeUniformizer_inv_mul_mem_integralAdeles 𝔮 h𝔮 (by change Valued.v (b v₀ - localAdele v₀ r.out v₀ * d v₀) ≤ _; rw [localAdele, single_apply_self]; exact hval_bd)
        fun v hv ↦ by change b v - localAdele v₀ r.out v * d v ∈ _; rw [localAdele, single_apply_of_ne hv, zero_mul, sub_zero]; exact mem_integralAdeles.mp (hk_int 0 1) v
    · exact mul_mem (hk_int 1 0) (primeUniformizer_mem_integralAdeles 𝔮 h𝔮)
    · exact hk_int 1 1
  have hM_det : Matrix.GeneralLinearGroup.det M = Matrix.GeneralLinearGroup.det k := by
    have hdet_ur : Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.upperRightHom (localAdele v₀ r.out)) = 1 := Units.ext (by simp)
    rw [show M = (heckeCosetRep 𝔮 h𝔮 r)⁻¹ * (k * diagGL ϖ 1) from rfl, heckeCosetRep, map_mul, map_mul, map_inv, map_mul, hdet_ur, one_mul, det_diagGL, mul_one, ← mul_assoc]
    exact inv_mul_cancel_comm ϖ _
  exact mem_K1_of_entries hk hM_det hM_int
    ((Subtype.ext (by change (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 = _; rw [hM_eq]; rfl) : (⟨_, hM_int 1 0⟩ : integralAdeles (𝓞 F) F) = ⟨_, hk_int 1 0⟩ * ⟨ϖ, primeUniformizer_mem_integralAdeles 𝔮 h𝔮⟩) ▸ Ideal.mul_mem_right _ _ hkc)
    ((Subtype.ext (by change (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 - 1 = _; rw [hM_eq]; rfl) : (⟨_, hM_int 1 1⟩ - 1 : integralAdeles (𝓞 F) F) = ⟨d, hk_int 1 1⟩ - 1) ▸ hkd)
private theorem single_mem_completedIdeal_of_not_dvd {𝔫 𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime) (hndvd : ¬ 𝔮.1 ∣ 𝔫.1)
    {y : (primePlace 𝔮 h𝔮).adicCompletion F} (hy : y ∈ (primePlace 𝔮 h𝔮).adicCompletionIntegers F) :
    (⟨single F (primePlace 𝔮 h𝔮) y, (mem_integralAdeles).mpr ((single_mem_integralAdeles_iff _).mpr hy)⟩ : integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1 := by
  have h𝔫0 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫0, single_mem_finiteAdelicIdeal_iff, show FractionalIdeal.count F (primePlace 𝔮 h𝔮) (FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F) = 0 from by
    rw [FractionalIdeal.coe_mk0]; exact (FractionalIdeal.count_coeIdeal_eq_zero_iff h𝔫0).mpr hndvd, neg_zero, WithZero.exp_zero]
  exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F _).mp hy
private theorem heckeInfRep_mem_doubleCoset {𝔫 𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime) (hndvd : ¬ 𝔮.1 ∣ 𝔫.1) :
    heckeInfRep 𝔮 h𝔮 ∈ doubleCoset (diagGL (primeUniformizer 𝔮 h𝔮) 1) (K1 𝔫 : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (K1 𝔫) := by
  let v₀ := primePlace 𝔮 h𝔮; let c₀ : 𝔸ᶠ[𝓞 F, F] := single F v₀ 1
  have hc₀_int : c₀ ∈ integralAdeles (𝓞 F) F := (mem_integralAdeles).mpr ((single_mem_integralAdeles_iff _).mpr (one_mem _))
  have ha₀_int : (1 - c₀) ∈ integralAdeles (𝓞 F) F := sub_mem (one_mem _) hc₀_int
  have hc₀_sq : c₀ * c₀ = c₀ := by apply DFunLike.coe_injective; funext v; rw [FiniteAdeleRing.mul_apply]; cases eq_or_ne v v₀ with | inl hv => subst hv; simp [c₀] | inr hv => simp [c₀, hv]
  have hkill : (1 - c₀) * ((primeUniformizer 𝔮 h𝔮 : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) = 1 - c₀ := by
    apply DFunLike.coe_injective; funext v; rw [FiniteAdeleRing.mul_apply]; cases eq_or_ne v v₀ with | inl hv => subst hv; simp [c₀] | inr hv => simp [c₀, hv, primeUniformizer_apply_ne 𝔮 h𝔮 hv]
  let w : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := ⟨!![1 - c₀, -c₀; c₀, 1 - c₀], !![1 - c₀, c₀; -c₀, 1 - c₀],
    (by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination 2 * hc₀_sq | ring),
    (by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination 2 * hc₀_sq | ring)⟩
  have hw_mem : w ∈ K1 𝔫 := by
    rw [mem_level1_iff]; refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [w, ha₀_int, hc₀_int, neg_mem hc₀_int],
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [w, ha₀_int, hc₀_int, neg_mem hc₀_int], single_mem_completedIdeal_of_not_dvd h𝔮 hndvd (one_mem _), ?_⟩
    exact (Subtype.ext (by change (1 - c₀) - 1 = single F v₀ (-1); rw [sub_sub_cancel_left, map_neg]) : (⟨_, ha₀_int⟩ - 1 : integralAdeles (𝓞 F) F) = ⟨_, _⟩) ▸
      single_mem_completedIdeal_of_not_dvd h𝔮 hndvd (neg_mem (one_mem _))
  refine mem_doubleCoset.mpr ⟨w, hw_mem, w⁻¹, (K1 𝔫).inv_mem hw_mem, ?_⟩
  have hdm (a b : 𝔸ᶠ[𝓞 F, F]ˣ) : (diagGL a b : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = !![(a : 𝔸ᶠ[𝓞 F, F]), 0; 0, (b : 𝔸ᶠ[𝓞 F, F])] := by apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [diagGL, TauCeti.diagGL_apply]
  apply Units.ext; apply Matrix.ext; intro i j; rw [Units.val_mul, Units.val_mul, heckeInfRep, hdm, hdm]; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, w]
  · linear_combination -hkill - (((primeUniformizer 𝔮 h𝔮 : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) + 1) * hc₀_sq
  · linear_combination (((primeUniformizer 𝔮 h𝔮 : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) - 1) * hc₀_sq
  · linear_combination (((primeUniformizer 𝔮 h𝔮 : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) - 1) * hc₀_sq
  · linear_combination hkill - (((primeUniformizer 𝔮 h𝔮 : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) + 1) * hc₀_sq
private theorem heckeInfRep_ne_cosetRep_quot (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) (𝔫 : (Ideal (𝓞 F))⁰) (r : 𝓞 F ⧸ 𝔮.1) :
    (heckeInfRep 𝔮 h𝔮 : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫) ≠ heckeCosetRep 𝔮 h𝔮 r := by
  intro h; rw [QuotientGroup.eq] at h
  have hval := (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F (primePlace 𝔮 h𝔮)).mp (mem_integralAdeles.mp ((mem_level1_iff.mp h).1 1 1) (primePlace 𝔮 h𝔮))
  have heq : ((↑(heckeInfRep 𝔮 h𝔮)⁻¹ * heckeCosetRep 𝔮 h𝔮 r : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 = (((primeUniformizer 𝔮 h𝔮)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) := by
    rw [Units.val_mul, heckeInfRep, diagGL_inv, inv_one, heckeCosetRep, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]; simp [diagGL, TauCeti.diagGL_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [heq, valued_coe_units_inv_apply, valued_primeUniformizer_self, ← WithZero.exp_neg, neg_neg] at hval; exact absurd hval (by simp)
private theorem heckeInfRep_quot_of_valued_d_ne_one {𝔫 𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime) (hndvd : ¬ 𝔮.1 ∣ 𝔫.1) {k : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hk : k ∈ K1 𝔫) (hd1 : Valued.v ((k : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 (primePlace 𝔮 h𝔮)) ≠ 1) :
    (heckeInfRep 𝔮 h𝔮 : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫) = k * diagGL (primeUniformizer 𝔮 h𝔮) 1 := by
  let v₀ := primePlace 𝔮 h𝔮; let ϖ := primeUniformizer 𝔮 h𝔮; have ⟨hk_int, _, hkc, hkd⟩ := mem_level1_iff.mp hk
  refine QuotientGroup.eq.mpr ?_; let M := (heckeInfRep 𝔮 h𝔮)⁻¹ * (k * diagGL ϖ 1)
  have hM_eq : (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = !![(k : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 * (ϖ : 𝔸ᶠ[𝓞 F, F]), (k : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1;
      (k : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0, ((ϖ⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (k : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1] := by
    have hϖ : (((ϖ⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (ϖ : 𝔸ᶠ[𝓞 F, F])) = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    apply Matrix.ext; intro i j; dsimp only [M]; rw [Units.val_mul, Units.val_mul, heckeInfRep, diagGL_inv, inv_one]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, diagGL, ϖ]; · linear_combination (k : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 * hϖ
  have hval_d : Valued.v ((k : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 v₀) ≤ WithZero.exp (-1) := by
    have hdlt := lt_of_le_of_ne ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v₀).mp (mem_integralAdeles.mp (hk_int 1 1) v₀)) hd1
    rcases eq_or_ne (Valued.v ((k : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 v₀)) 0 with h0 | hne0
    · simp [h0]
    · rw [← WithZero.exp_log hne0] at hdlt ⊢; exact WithZero.exp_le_exp.mpr (Int.le_sub_one_of_lt (by simpa using hdlt))
  have hM_int : ∀ i j, (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> rw [hM_eq] <;> dsimp only
    · exact mul_mem (hk_int 0 0) (primeUniformizer_mem_integralAdeles 𝔮 h𝔮)
    · exact hk_int 0 1
    · exact hk_int 1 0
    · exact primeUniformizer_inv_mul_mem_integralAdeles 𝔮 h𝔮 hval_d fun v _ ↦ mem_integralAdeles.mp (hk_int 1 1) v
  have hM_det : Matrix.GeneralLinearGroup.det M = Matrix.GeneralLinearGroup.det k := by
    rw [show M = (heckeInfRep 𝔮 h𝔮)⁻¹ * (k * diagGL ϖ 1) from rfl, heckeInfRep, map_mul, map_mul, map_inv, det_diagGL, det_diagGL, one_mul, mul_one, ← mul_assoc]; exact inv_mul_cancel_comm ϖ _
  refine mem_K1_of_entries hk hM_det hM_int ((Subtype.ext (by change (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 = _; rw [hM_eq]; rfl) : (⟨_, hM_int 1 0⟩ : integralAdeles (𝓞 F) F) = ⟨_, hk_int 1 0⟩) ▸ hkc) ?_
  have hy_mem : ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 v₀ - (k : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 v₀) ∈ v₀.adicCompletionIntegers F :=
    sub_mem (mem_integralAdeles.mp (hM_int 1 1) v₀) (mem_integralAdeles.mp (hk_int 1 1) v₀)
  have hM11 : (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 = ((ϖ⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (k : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 := by rw [hM_eq]; rfl
  have h11 : (⟨_, hM_int 1 1⟩ - 1 : integralAdeles (𝓞 F) F) = (⟨_, hk_int 1 1⟩ - 1) + ⟨single F v₀ _, (mem_integralAdeles).mpr ((single_mem_integralAdeles_iff _).mpr hy_mem)⟩ := by
    apply Subtype.ext; apply DFunLike.coe_injective; funext v; simp only [Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_one, FiniteAdeleRing.add_apply, FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply]
    cases eq_or_ne v v₀ with | inl h => subst h; rw [single_apply_self]; ring | inr h => rw [single_apply_of_ne h, add_zero, hM11, FiniteAdeleRing.mul_apply, primeUniformizer_inv_apply_ne 𝔮 h𝔮 h, one_mul]
  exact h11 ▸ Ideal.add_mem _ hkd (single_mem_completedIdeal_of_not_dvd h𝔮 hndvd hy_mem)
/-- Explicit coset decomposition of `U_𝔮` (`𝔮 ∣ 𝔫`): `N 𝔮` upper-triangular local cosets. -/
theorem heckeT_eq_sum_of_dvd (k : ℤ) {𝔫 𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime)
    (hdvd : 𝔮.1 ∣ 𝔫.1) [Fintype (𝓞 F ⧸ 𝔮.1)] {f : AdelicFn F}
    (hf : f ∈ invariantSubmodule (K1 𝔫)) :
    heckeT k 𝔫 𝔮 f =
      heckeNormFactor k 𝔮 • ∑ r : 𝓞 F ⧸ 𝔮.1, rightTranslate (heckeCosetRep 𝔮 h𝔮 r) f := by
  rw [heckeT_eq_smul_heckeOperator k 𝔫 𝔮 h𝔮 hf]; congr 1; have := finite_decompQuotient_K1 𝔫 (diagGL (primeUniformizer 𝔮 h𝔮) 1)
  refine heckeOperator_eq_sum_of_leftCosets (heckeCosetRep 𝔮 h𝔮) (heckeCosetRep_mem_doubleCoset 𝔫 𝔮 h𝔮) (fun x hx ↦ ?_) (heckeCosetRep_quot_inj 𝔮 h𝔮 𝔫) hf
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := mem_doubleCoset.mp hx
  have hkd1 : Valued.v ((k₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 (primePlace 𝔮 h𝔮)) = 1 := by
    have hlt : Valued.v ((k₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 (primePlace 𝔮 h𝔮) - 1) < Valued.v (1 : (primePlace 𝔮 h𝔮).adicCompletion F) := by
      simpa using lt_of_le_of_lt (valued_le_of_mem_completedIdeal (v := primePlace 𝔮 h𝔮) (k := 1) (by simpa [primePlace] using Ideal.le_of_dvd hdvd) (mem_level1_iff.mp hk₁).2.2.2) (by simp)
    simpa [sub_eq_add_neg, add_assoc] using (Valuation.map_add_of_distinct_val Valued.v (ne_of_lt hlt).symm).trans (max_eq_left hlt.le)
  obtain ⟨r, hr⟩ := exists_heckeCosetRep_of_valued_d_eq_one 𝔮 h𝔮 hk₁ hkd1; refine ⟨r, ?_⟩; rw [hr, QuotientGroup.eq]; simpa [mul_assoc] using hk₂
/-- Explicit coset decomposition of `T_𝔮` (`𝔮 ∤ 𝔫`): `N 𝔮` upper-triangular local cosets plus
`diag(1, ϖ_𝔮)`. -/
theorem heckeT_eq_sum_of_not_dvd (k : ℤ) {𝔫 𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime)
    (hndvd : ¬ 𝔮.1 ∣ 𝔫.1) [Fintype (𝓞 F ⧸ 𝔮.1)] {f : AdelicFn F}
    (hf : f ∈ invariantSubmodule (K1 𝔫)) :
    heckeT k 𝔫 𝔮 f =
      heckeNormFactor k 𝔮 •
        (∑ r : 𝓞 F ⧸ 𝔮.1, rightTranslate (heckeCosetRep 𝔮 h𝔮 r) f +
          rightTranslate (heckeInfRep 𝔮 h𝔮) f) := by
  rw [heckeT_eq_smul_heckeOperator k 𝔫 𝔮 h𝔮 hf]; congr 1; have := finite_decompQuotient_K1 𝔫 (diagGL (primeUniformizer 𝔮 h𝔮) 1)
  let rep : Option (𝓞 F ⧸ 𝔮.1) → GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := fun o ↦ o.elim (heckeInfRep 𝔮 h𝔮) (heckeCosetRep 𝔮 h𝔮)
  have hsum : heckeOperator (diagGL (primeUniformizer 𝔮 h𝔮) 1) (K1 𝔫) f = ∑ i : Option (𝓞 F ⧸ 𝔮.1), rightTranslate (rep i) f := by
    refine heckeOperator_eq_sum_of_leftCosets rep (by rintro (_ | r) <;> [exact heckeInfRep_mem_doubleCoset h𝔮 hndvd; exact heckeCosetRep_mem_doubleCoset 𝔫 𝔮 h𝔮 r]) ?_ ?_ hf
    · intro x hx; obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := mem_doubleCoset.mp hx
      by_cases hd1 : Valued.v ((k₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 (primePlace 𝔮 h𝔮)) = 1
      · obtain ⟨r, hr⟩ := exists_heckeCosetRep_of_valued_d_eq_one 𝔮 h𝔮 hk₁ hd1; refine ⟨some r, ?_⟩; rw [show rep (some r) = heckeCosetRep 𝔮 h𝔮 r from rfl, hr, QuotientGroup.eq]; simpa [mul_assoc] using hk₂
      · refine ⟨none, ?_⟩; rw [show rep none = heckeInfRep 𝔮 h𝔮 from rfl, heckeInfRep_quot_of_valued_d_ne_one h𝔮 hndvd hk₁ hd1, QuotientGroup.eq]; simpa [mul_assoc] using hk₂
    · rintro (_ | r₁) (_ | r₂) h <;> first | rfl | exact absurd h (heckeInfRep_ne_cosetRep_quot 𝔮 h𝔮 𝔫 _) |
        exact absurd h.symm (heckeInfRep_ne_cosetRep_quot 𝔮 h𝔮 𝔫 _) | exact congrArg some (heckeCosetRep_quot_inj 𝔮 h𝔮 𝔫 h)
  rw [hsum, Fintype.sum_option, add_comm]; rfl
end Lib.HilbertModularForms
