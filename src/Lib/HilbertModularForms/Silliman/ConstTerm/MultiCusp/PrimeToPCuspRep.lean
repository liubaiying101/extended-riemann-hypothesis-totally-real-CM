module

public import Lib.HilbertModularForms.Interface.CuspLabels
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspDetOne
import Lib.HilbertModularForms.Geometry.Engine.ComplexAnalyticCuspBridge
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.CoprimeRepresentative

/-!
# Prime-to-`p` Polarization Data and `p`-Unit Normalized Cusp Representatives

1. `exists_primeToP_polarizationData`: constructs `P' : PolarizationData F` with `p ∤ absNorm (P'.t cl)`
   for every `cl : NarrowClassGroup F`.
2. `exists_pUnitNormalized_cuspRep`: for every cusp `c : AdelicCusp F 𝔫`, constructs `𝒜 : CuspRep F`
   with `𝒜.toCusp P' 𝔫 = c`, `𝒜.mat.det = 1`, and `cuspB P' 𝒜` an integral ideal of norm coprime
   to `p`, so the different / `cuspB` / `normFactor` / `detNormFactor` normalization ratio at
   weight step `2 * m` is a `p`-adic unit `cuspStepPUnit p m I J hI hJ : ℤ_[p]ˣ`.
3. `constTermMap_eq_of_polarization`: `constTermMap P p k 𝔫 f = constTermMap P' p k 𝔫 f` via
   `normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsLocalRing NumberField
  TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp

section PrimeToPPolarization

variable {F : Type} [Field F] [NumberField F]

/-- Any natural number not divisible by prime `p` is a unit in `ℤ_[p]`. -/
theorem isUnit_natCast_padicInt_of_not_dvd {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : ¬ p ∣ n) :
    IsUnit (n : ℤ_[p]) := by
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime p n := hp.coprime_iff_not_dvd.mpr hn
  have hp_not_unit : ¬ IsUnit (p : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_p]
    exact inv_ne_one.mpr (Nat.cast_ne_one.mpr hp.ne_one)
  have hp_mem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
    (IsLocalRing.mem_maximalIdeal (p : ℤ_[p])).mpr hp_not_unit
  have hn_not_mem : (n : ℤ_[p]) ∉ IsLocalRing.maximalIdeal ℤ_[p] := by
    intro hn_mem
    have hbez : (Nat.gcd p n : ℤ) = (p : ℤ) * Nat.gcdA p n + (n : ℤ) * Nat.gcdB p n :=
      Nat.gcd_eq_gcd_ab p n
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have h1 : (1 : ℤ_[p]) = (p : ℤ_[p]) * (Nat.gcdA p n : ℤ_[p]) +
        (n : ℤ_[p]) * (Nat.gcdB p n : ℤ_[p]) := by
      have hc := congrArg (Int.cast : ℤ → ℤ_[p]) hbez
      simpa using hc
    have hmem1 : (1 : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [h1]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp_mem) (Ideal.mul_mem_right _ _ hn_mem)
    exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top ((Ideal.eq_top_iff_one _).mpr hmem1)
  exact (IsLocalRing.notMem_maximalIdeal).mp hn_not_mem

/-- Casting any inverse integer power of a `p`-adic integer unit `n : ℕ` (`¬ p ∣ n`) along ANY
ring hom `φ : O →+* ℂ` (with `[Algebra ℤ_[p] O]`) equals `((n : ℚ) ^ (-m : ℤ) : ℚ) : ℂ`. -/
theorem map_algebraMap_padicInt_unit_inv_pow {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]
    [Algebra ℤ_[p] O] (φ : O →+* ℂ) {n : ℕ} (hn : ¬ p ∣ n) (m : ℕ) :
    let u := (isUnit_natCast_padicInt_of_not_dvd hn).unit
    φ (algebraMap ℤ_[p] O (((u⁻¹ ^ m : ℤ_[p]ˣ) : ℤ_[p]))) =
      ((((n : ℚ) ^ (-(m : ℤ)) : ℚ) : ℝ) : ℂ) := by
  intro u
  have hmul : φ (algebraMap ℤ_[p] O (u⁻¹ : ℤ_[p]ˣ)) * (n : ℂ) = 1 := by
    have h1 : (u⁻¹ : ℤ_[p]ˣ) * u = 1 := inv_mul_cancel u
    have h2 : (u⁻¹ : ℤ_[p]ˣ).1 * (n : ℤ_[p]) = 1 := by
      have hval := congrArg Units.val h1
      simp only [Units.val_mul, Units.val_one] at hval
      exact hval
    have h3 := congrArg (fun z : ℤ_[p] ↦ φ (algebraMap ℤ_[p] O z)) h2
    simpa [map_mul, map_natCast, map_one] using h3
  have hinv : φ (algebraMap ℤ_[p] O (u⁻¹ : ℤ_[p]ˣ)) = (n : ℂ)⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul
  rw [Units.val_pow_eq_pow_val, map_pow, map_pow, hinv]
  push_cast
  rw [zpow_neg, zpow_natCast, inv_pow]

/-- Predicate asserting that every narrow class representative `P.t cl` is a nonzero integral ideal
whose absolute norm is not divisible by `p`. -/
def IsPrimeToPPolarization (p : ℕ) (P : PolarizationData F) : Prop :=
  ∀ cl : NarrowClassGroup F, ∃ I : (Ideal (𝓞 F))⁰,
    (P.t cl : FractionalIdeal (𝓞 F)⁰ F) = ((I : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ∧
      ¬ p ∣ Ideal.absNorm (I : Ideal (𝓞 F))

/-- **Prime-to-`p` Polarization Data (`exists_primeToP_polarizationData`):** every number field admits
`P' : PolarizationData F` with `p ∤ absNorm (P'.t cl)` for every `cl : NarrowClassGroup F`. -/
theorem exists_primeToP_polarizationData (p : ℕ) [Fact p.Prime] :
    ∃ P' : PolarizationData F, IsPrimeToPPolarization p P' := by
  have hp : p.Prime := Fact.out
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  choose I hI_mk hI_cop using
    fun cl : NarrowClassGroup F ↦ NumberField.NarrowClassGroup.exists_mk0_eq_and_isCoprime_absNorm cl hpZ
  let t : NarrowClassGroup F → (FractionalIdeal (𝓞 F)⁰ F)ˣ := fun cl ↦ FractionalIdeal.mk0 F (I cl)
  have ht_mk : ∀ cl, NarrowClassGroup.mk (t cl) = cl := fun cl ↦ by
    change NarrowClassGroup.mk (FractionalIdeal.mk0 F (I cl)) = cl
    rw [NumberField.NarrowClassGroup.mk_mk0]
    exact hI_mk cl
  choose ϖ hϖ using fun cl : NarrowClassGroup F ↦
    toFractionalIdeal_surjective (polarizationCoordinateIdeal (t cl))
  refine ⟨⟨t, ht_mk, ϖ, hϖ⟩, fun cl ↦ ⟨I cl, FractionalIdeal.coe_mk0 F (I cl), fun hdvd ↦ ?_⟩⟩
  have hcop : Nat.Coprime (Ideal.absNorm (I cl : Ideal (𝓞 F))) p :=
    Int.isCoprime_iff_nat_coprime.mp (hI_cop cl)
  exact hp.not_dvd_one (hcop.symm ▸ Nat.dvd_gcd dvd_rfl hdvd)

theorem IsPrimeToPPolarization.absNorm_t_eq {P' : PolarizationData F}
    {cl : NarrowClassGroup F} {I : (Ideal (𝓞 F))⁰}
    (hI : (P'.t cl : FractionalIdeal (𝓞 F)⁰ F) = ((I : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)) :
    FractionalIdeal.absNorm (P'.t cl : FractionalIdeal (𝓞 F)⁰ F) =
      (Ideal.absNorm (I : Ideal (𝓞 F)) : ℚ) := by
  rw [hI, FractionalIdeal.coeIdeal_absNorm]

end PrimeToPPolarization

section PUnitNormalizedCuspRep

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma inv_det_one_row_one {a b c d : F} (hdet : a * d - b * c = 1) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) F)⁻¹ 1 0 = -c ∧
      (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) F)⁻¹ 1 1 = a := by
  have hmul : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) F) * !![d, -b; -c, a] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  rw [Matrix.inv_eq_right_inv hmul]
  simp

omit [NumberField.IsTotallyReal F] in
private lemma toCusp_eq_of_cuspRep_det_one {P' : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {𝒜₀ 𝒜₁ : CuspRep F} (hcl : 𝒜₁.cl = 𝒜₀.cl) (ha : 𝒜₁.a = 𝒜₀.a) (hc : 𝒜₁.c = 𝒜₀.c)
    (hdet : 𝒜₁.mat.det = 1) :
    𝒜₁.toCusp P' 𝔫 = 𝒜₀.toCusp P' 𝔫 := by
  let b : GL (Fin 2) F := 𝒜₁.mat⁻¹ * 𝒜₀.mat
  have hdet1 : (𝒜₁.mat : Matrix (Fin 2) (Fin 2) F) 0 0 * (𝒜₁.mat : Matrix (Fin 2) (Fin 2) F) 1 1 -
      (𝒜₁.mat : Matrix (Fin 2) (Fin 2) F) 0 1 * (𝒜₁.mat : Matrix (Fin 2) (Fin 2) F) 1 0 = 1 := by
    rw [← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply, hdet, Units.val_one]
  have hm1 : (𝒜₁.mat : Matrix (Fin 2) (Fin 2) F) =
      !![(𝒜₁.mat : Matrix (Fin 2) (Fin 2) F) 0 0, (𝒜₁.mat : Matrix (Fin 2) (Fin 2) F) 0 1;
         (𝒜₁.mat : Matrix (Fin 2) (Fin 2) F) 1 0, (𝒜₁.mat : Matrix (Fin 2) (Fin 2) F) 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hinv_row := inv_det_one_row_one hdet1
  rw [← hm1, ← Matrix.coe_units_inv] at hinv_row
  have hb10 : (b : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
    change ((↑𝒜₁.mat⁻¹ : Matrix (Fin 2) (Fin 2) F) * (𝒜₀.mat : Matrix (Fin 2) (Fin 2) F)) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hinv_row.1, hinv_row.2]
    change -𝒜₁.c * 𝒜₀.a + 𝒜₁.a * 𝒜₀.c = 0
    rw [ha, hc]; ring
  have hb_det : b.det = 𝒜₀.mat.det := by simp [b, hdet]
  have hb_mem : b ∈ BorelPlus F :=
    ⟨by rw [mem_GL2Plus_iff, hb_det]; exact mem_GL2Plus_iff.mp 𝒜₀.det_pos, hb10⟩
  have hgl : cuspRepToGL P' 𝒜₁ = diagEmb b * cuspRepToGL P' 𝒜₀ := by
    change diagEmb 𝒜₁.mat⁻¹ * componentRep P' 𝒜₁.cl =
      diagEmb (𝒜₁.mat⁻¹ * 𝒜₀.mat) * (diagEmb 𝒜₀.mat⁻¹ * componentRep P' 𝒜₀.cl)
    rw [hcl, map_mul, mul_assoc, ← mul_assoc (diagEmb 𝒜₀.mat), ← map_mul, mul_inv_cancel,
      map_one, one_mul]
  rw [CuspRep.toCusp, CuspRep.toCusp, hgl]
  exact Quotient.sound ⟨b⁻¹, inv_mem hb_mem, 1, one_mem _, by
    rw [map_inv, ← mul_assoc, inv_mul_cancel, one_mul, mul_one]⟩

/-- **`p`-Unit Normalized Cusp Representative:** for every `P'` satisfying
`IsPrimeToPPolarization p P'` and every cusp `c : AdelicCusp F 𝔫`, there exists `𝒜 : CuspRep F`
representing `c` (`𝒜.toCusp P' 𝔫 = c`) with `𝒜.mat.det = 1`, `P'.t 𝒜.cl` integral of norm
coprime to `p`, and `cuspB P' 𝒜` integral of norm coprime to `p`. -/
theorem exists_pUnitNormalized_cuspRep {p : ℕ} [Fact p.Prime] {P' : PolarizationData F}
    (hP' : IsPrimeToPPolarization p P') (𝔫 : (Ideal (𝓞 F))⁰) (c : AdelicCusp F 𝔫) :
    ∃ (𝒜 : CuspRep F) (I J : (Ideal (𝓞 F))⁰),
      𝒜.toCusp P' 𝔫 = c ∧
      𝒜.mat.det = 1 ∧
      (P'.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) = ((I : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ∧
      ¬ p ∣ Ideal.absNorm (I : Ideal (𝓞 F)) ∧
      (cuspB P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) = ((J : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ∧
      ¬ p ∣ Ideal.absNorm (J : Ideal (𝓞 F)) := by
  have hp : p.Prime := Fact.out
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  let g0 := Quotient.out c
  have hg0 : mkAdelicCusp 𝔫 g0 = c := Quotient.out_eq c
  let 𝒜₀ := cuspRepOfGL P' 𝔫 g0
  have h𝒜₀_cusp : 𝒜₀.toCusp P' 𝔫 = c := (cuspRepOfGL_toCusp P' 𝔫 g0).trans hg0
  obtain ⟨𝒜₁, hcl₁, ha₁, hc₁, hdet₁, -, -, -⟩ := exists_cuspRep_det_one P' 1 𝔫 1 𝒜₀
  have h𝒜₁_cusp : 𝒜₁.toCusp P' 𝔫 = c :=
    (toCusp_eq_of_cuspRep_det_one hcl₁ ha₁ hc₁ hdet₁).trans h𝒜₀_cusp
  obtain ⟨J, hJ_mk, hJ_cop⟩ := NumberField.NarrowClassGroup.exists_mk0_eq_and_isCoprime_absNorm
    (NarrowClassGroup.mk (cuspB P' 𝒜₁)) hpZ
  have hJ_not_dvd : ¬ p ∣ Ideal.absNorm (J : Ideal (𝓞 F)) := by
    have hcop : Nat.Coprime (Ideal.absNorm (J : Ideal (𝓞 F))) p :=
      Int.isCoprime_iff_nat_coprime.mp hJ_cop
    intro hdvd
    exact hp.not_dvd_one (hcop.symm ▸ Nat.dvd_gcd dvd_rfl hdvd)
  have hmk_eq : NarrowClassGroup.mk (FractionalIdeal.mk0 F J) = NarrowClassGroup.mk (cuspB P' 𝒜₁) := by
    rw [NumberField.NarrowClassGroup.mk_mk0]; exact hJ_mk
  obtain ⟨z, hz, hz_eq⟩ := NarrowClassGroup.mk_eq_mk_iff.mp hmk_eq
  obtain ⟨x, -, rfl⟩ := mem_narrowPrincipalSubgroup.mp hz
  let d : GL (Fin 2) F := diagGLF x⁻¹ x
  have hd_det : d.det = 1 := Units.ext <| by simp [d, diagGLF]
  have hd_pos : d ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, hd_det]
    exact NumberField.isTotallyPositive_one
  let 𝒜 : CuspRep F :=
    { mat := 𝒜₁.mat * d
      det_pos := (GL2Plus F).mul_mem 𝒜₁.det_pos hd_pos
      cl := 𝒜₁.cl }
  have h𝒜_det : 𝒜.mat.det = 1 := by simp [𝒜, hdet₁, hd_det]
  have h𝒜_a : 𝒜.a = ((x⁻¹ : Fˣ) : F) * 𝒜₁.a := by
    change (𝒜₁.mat * d).1 0 0 = _
    simp [d, diagGLF, Matrix.mul_apply, Fin.sum_univ_two, CuspRep.a, mul_comm]
  have h𝒜_c : 𝒜.c = ((x⁻¹ : Fˣ) : F) * 𝒜₁.c := by
    change (𝒜₁.mat * d).1 1 0 = _
    simp [d, diagGLF, Matrix.mul_apply, Fin.sum_univ_two, CuspRep.c, mul_comm]
  have hB_eq : (cuspB P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) =
      ((J : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := by
    have hspan_mul : (cuspB P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) =
        ((toPrincipalIdeal (𝓞 F) F x⁻¹ * cuspB P' 𝒜₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
          FractionalIdeal (𝓞 F)⁰ F) := by
      change FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a ⊔
          FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c * (periodIdeal P' 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) =
        (toPrincipalIdeal (𝓞 F) F x⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
          (FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜₁.a ⊔
            FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜₁.c *
              (periodIdeal P' 𝒜₁.cl : FractionalIdeal (𝓞 F)⁰ F))
      rw [h𝒜_a, h𝒜_c, coe_toPrincipalIdeal]
      change FractionalIdeal.spanSingleton (𝓞 F)⁰ (((x⁻¹ : Fˣ) : F) * 𝒜₁.a) ⊔
          FractionalIdeal.spanSingleton (𝓞 F)⁰ (((x⁻¹ : Fˣ) : F) * 𝒜₁.c) *
            (periodIdeal P' 𝒜₁.cl : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ ((x⁻¹ : Fˣ) : F) *
            (FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜₁.a ⊔
              FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜₁.c *
                (periodIdeal P' 𝒜₁.cl : FractionalIdeal (𝓞 F)⁰ F))
      rw [map_mul (FractionalIdeal.spanSingleton (𝓞 F)⁰),
        map_mul (FractionalIdeal.spanSingleton (𝓞 F)⁰), mul_assoc]
      change FractionalIdeal.spanSingleton (𝓞 F)⁰ ((x⁻¹ : Fˣ) : F) *
          FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜₁.a +
          FractionalIdeal.spanSingleton (𝓞 F)⁰ ((x⁻¹ : Fˣ) : F) *
            (FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜₁.c *
              (periodIdeal P' 𝒜₁.cl : FractionalIdeal (𝓞 F)⁰ F)) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ ((x⁻¹ : Fˣ) : F) *
          (FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜₁.a +
            FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜₁.c *
              (periodIdeal P' 𝒜₁.cl : FractionalIdeal (𝓞 F)⁰ F))
      exact (mul_add _ _ _).symm
    have hinv_eq : toPrincipalIdeal (𝓞 F) F x⁻¹ * cuspB P' 𝒜₁ = FractionalIdeal.mk0 F J := by
      rw [← hz_eq, map_inv, mul_comm (FractionalIdeal.mk0 F J), ← mul_assoc, inv_mul_cancel, one_mul]
    rw [hspan_mul, hinv_eq, FractionalIdeal.coe_mk0]
  have h𝒜_cusp : 𝒜.toCusp P' 𝔫 = c := by
    have hgl : cuspRepToGL P' 𝒜 = diagEmb d⁻¹ * cuspRepToGL P' 𝒜₁ := by
      change diagEmb (𝒜₁.mat * d)⁻¹ * componentRep P' 𝒜₁.cl =
        diagEmb d⁻¹ * (diagEmb 𝒜₁.mat⁻¹ * componentRep P' 𝒜₁.cl)
      rw [mul_inv_rev, map_mul, mul_assoc]
    rw [CuspRep.toCusp, hgl, ← h𝒜₁_cusp]
    exact Quotient.sound ⟨d, ⟨hd_pos, by simp [d, diagGLF]⟩, 1, one_mem _, by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul, mul_one]⟩
  obtain ⟨I, hI_eq, hI_not_dvd⟩ := hP' 𝒜.cl
  exact ⟨𝒜, I, J, h𝒜_cusp, h𝒜_det, hI_eq, hI_not_dvd, hB_eq, hJ_not_dvd⟩

/-- The rational `p`-adic unit `(absNorm I)^(-m) * (absNorm J)^(-2*m) ∈ ℤ_[p]ˣ` giving the
weight-`2*m` Tate-vs-DK constant-term normalization factor at a prime-to-`p` cusp representative. -/
def cuspStepPUnit (p : ℕ) [Fact p.Prime] (m : ℕ) (I J : (Ideal (𝓞 F))⁰)
    (hI : ¬ p ∣ Ideal.absNorm (I : Ideal (𝓞 F)))
    (hJ : ¬ p ∣ Ideal.absNorm (J : Ideal (𝓞 F))) : ℤ_[p]ˣ :=
  ((isUnit_natCast_padicInt_of_not_dvd hI).unit⁻¹ ^ m) *
    ((isUnit_natCast_padicInt_of_not_dvd hJ).unit⁻¹ ^ (2 * m))

omit [NumberField.IsTotallyReal F] in
/-- Complex evaluation of `cuspStepPUnit p m I J` matches `normFactor * cuspB^(-2m) * detNormFactor`
and equals `diffNormFactor * adelicConstWeight` from `normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm`. -/
theorem map_cuspStepPUnit_eq_normRatio {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]
    [Algebra ℤ_[p] O] (φ : O →+* ℂ) (P' : PolarizationData F) (m : ℕ)
    (𝒜 : CuspRep F) {I J : (Ideal (𝓞 F))⁰}
    (hdet : 𝒜.mat.det = 1)
    (hI : (P'.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) = ((I : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F))
    (hpI : ¬ p ∣ Ideal.absNorm (I : Ideal (𝓞 F)))
    (hJ : (cuspB P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) = ((J : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F))
    (hpJ : ¬ p ∣ Ideal.absNorm (J : Ideal (𝓞 F))) :
    φ (algebraMap ℤ_[p] O (cuspStepPUnit p m I J hpI hpJ : ℤ_[p])) =
      normFactor P' (2 * m : ℤ) 𝒜.cl *
        ((((FractionalIdeal.absNorm (cuspB P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          (-(2 * m : ℤ) : ℝ) : ℝ) : ℂ) *
        detNormFactor (2 * m : ℤ) 𝒜.mat := by
  have h1 := map_algebraMap_padicInt_unit_inv_pow φ hpI m
  have h2 := map_algebraMap_padicInt_unit_inv_pow φ hpJ (2 * m)
  dsimp only at h1 h2
  rw [cuspStepPUnit, Units.val_mul, map_mul, map_mul, h1, h2]
  have hT_abs : FractionalIdeal.absNorm (P'.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) =
      (Ideal.absNorm (I : Ideal (𝓞 F)) : ℚ) := IsPrimeToPPolarization.absNorm_t_eq hI
  have hB_abs : FractionalIdeal.absNorm (cuspB P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) =
      (Ideal.absNorm (J : Ideal (𝓞 F)) : ℚ) := by
    rw [hJ, FractionalIdeal.coeIdeal_absNorm]
  have hnf : normFactor P' (2 * m : ℤ) 𝒜.cl =
      ((((Ideal.absNorm (I : Ideal (𝓞 F)) : ℚ) ^ (-(m : ℤ)) : ℚ) : ℝ) : ℂ) := by
    unfold normFactor
    rw [hT_abs]
    congr 1
    rw [show -((2 * (m : ℤ) : ℤ) : ℝ) / 2 = ((-(m : ℤ) : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_intCast]
    push_cast; rfl
  have hbf : ((((FractionalIdeal.absNorm (cuspB P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
        (-(2 * m : ℤ) : ℝ) : ℝ) : ℂ) =
      ((((Ideal.absNorm (J : Ideal (𝓞 F)) : ℚ) ^ (-((2 * m : ℕ) : ℤ)) : ℚ) : ℝ) : ℂ) := by
    rw [hB_abs]
    congr 1
    rw [show (-((2 * (m : ℤ) : ℤ) : ℝ)) = ((-((2 * m : ℕ) : ℤ) : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_intCast]
    push_cast; rfl
  have hdet_eq : detNormFactor (2 * m : ℤ) 𝒜.mat = 1 := by
    simp [detNormFactor, hdet]
  rw [hnf, hbf, hdet_eq, mul_one]

/-- The rational `p`-adic unit `(absNorm J)^(-k) ∈ ℤ_[p]ˣ` giving the `cuspB`-only
constant-term normalization factor at weight `k : ℕ` (after rescaling the complex uniformization
by `N(P.t cl)^{-1/(2g)}`, which cancels `normFactor` completely for all `p` including `p = 2`). -/
def cuspBOnlyPUnit (p : ℕ) [Fact p.Prime] (k : ℕ) (J : (Ideal (𝓞 F))⁰)
    (hJ : ¬ p ∣ Ideal.absNorm (J : Ideal (𝓞 F))) : ℤ_[p]ˣ :=
  (isUnit_natCast_padicInt_of_not_dvd hJ).unit⁻¹ ^ k

omit [NumberField.IsTotallyReal F] in
/-- Complex evaluation of `cuspBOnlyPUnit p k J` matches `N(cuspB P' 𝒜)^(-k) * detNormFactor k 𝒜.mat`. -/
theorem map_cuspBOnlyPUnit_eq {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]
    [Algebra ℤ_[p] O] (φ : O →+* ℂ) (P' : PolarizationData F) (k : ℕ)
    (𝒜 : CuspRep F) {J : (Ideal (𝓞 F))⁰}
    (hdet : 𝒜.mat.det = 1)
    (hJ : (cuspB P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) = ((J : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F))
    (hpJ : ¬ p ∣ Ideal.absNorm (J : Ideal (𝓞 F))) :
    φ (algebraMap ℤ_[p] O (cuspBOnlyPUnit p k J hpJ : ℤ_[p])) =
      ((((FractionalIdeal.absNorm (cuspB P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          (-(k : ℤ) : ℝ) : ℝ) : ℂ) *
        detNormFactor (k : ℤ) 𝒜.mat := by
  have h2 := map_algebraMap_padicInt_unit_inv_pow φ hpJ k
  dsimp only at h2
  rw [cuspBOnlyPUnit, h2]
  have hB_abs : FractionalIdeal.absNorm (cuspB P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) =
      (Ideal.absNorm (J : Ideal (𝓞 F)) : ℚ) := by
    rw [hJ, FractionalIdeal.coeIdeal_absNorm]
  have hbf : ((((FractionalIdeal.absNorm (cuspB P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
        (-(k : ℤ) : ℝ) : ℝ) : ℂ) =
      ((((Ideal.absNorm (J : Ideal (𝓞 F)) : ℚ) ^ (-(k : ℤ)) : ℚ) : ℝ) : ℂ) := by
    rw [hB_abs]; congr 1
    rw [show (-((k : ℤ) : ℝ)) = ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]
    push_cast; rfl
  have hdet_eq : detNormFactor (k : ℤ) 𝒜.mat = 1 := by simp [detNormFactor, hdet]
  rw [hbf, hdet_eq, mul_one]

/-- `constTermMap P p k 𝔫 f` is independent of the choice of `PolarizationData` `P` vs `P'`, via
`normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm`. -/
theorem constTermMap_eq_of_polarization (P P' : PolarizationData F) (p : ℕ) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    constTermMap P p k 𝔫 f = constTermMap P' p k 𝔫 f := by
  ext g
  simp only [constTermMap]
  split_ifs
  · rw [normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P hf,
      normConstTermAdelic_eq_diffNorm_mul_adelicNormConstTerm P' hf]
  · rfl

end PUnitNormalizedCuspRep

end Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
