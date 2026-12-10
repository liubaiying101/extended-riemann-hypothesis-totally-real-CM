module

public import Lib.HilbertModularForms.Interface.CuspLabels
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspCInftyChar
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspDetOne
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Lib.HilbertModularForms.Eisenstein.Analytic.DepletionHelpers
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Cusp-shift reduction for `normConstTerm` under `levelRaise k 𝔪`

Constructs the shifted cusp representative `𝒜' = (diag(t⁻¹, 1) 𝒜.mat, 𝒜.cl · [𝔪])` such that
`cuspRepToGL P 𝒜 * diag(ϖ_𝔪⁻¹, 1) = cuspRepToGL P 𝒜' * diag(u, 1)` with `u ∈ Ôˣ`
(`exists_levelRaise_shiftedCusp`), and deduces the exact `normConstTerm` transfer identity
`normConstTerm_levelRaise_eq_shifted` for any `f ∈ ModularForms k (K1 𝔫₀)`.
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F]

private theorem prodIdeal_support_eq_of_squarefree {𝔪 : (Ideal (𝓞 F))⁰} (hsq : Squarefree 𝔪.1) :
    𝔪 = prodIdeal (narrowRayModulus 𝔪).support := by
  have h1 : (prodIdeal (narrowRayModulus 𝔪).support).1 ∣ 𝔪.1 :=
    prodIdeal_dvd_iff.mpr fun v hv ↦ (Modulus.mem_support_iff (narrowRayModulus 𝔪) v).mp hv
  have h2 : 𝔪.1 ∣ (prodIdeal (narrowRayModulus 𝔪).support).1 := by
    refine Ideal.dvd_iff_le.mpr fun y hy ↦ (narrowRayModulus 𝔪).mem_finitePart_of_forall_mem_pow_exponent fun v hv ↦ ?_
    have hv' : v ∈ (narrowRayModulus 𝔪).support := (Modulus.mem_support_iff _ v).mpr hv
    have hexp_le : (narrowRayModulus 𝔪).exponent v ≤ 1 := by
      by_contra! hgt
      exact v.isPrime.ne_top (Ideal.isUnit_iff.mp (hsq v.asIdeal
        (by rw [← pow_two]; exact (Modulus.pow_dvd_finitePart_iff_le_exponent (narrowRayModulus 𝔪) v).mpr hgt)))
    rw [le_antisymm hexp_le (Modulus.exponent_pos_of_mem_support hv'), pow_one]
    exact (Ideal.le_of_dvd (prime_dvd_prodIdeal_iff.mpr hv')) hy
  exact Subtype.ext (le_antisymm (Ideal.le_of_dvd h1) (Ideal.le_of_dvd h2))

private theorem exponent_primeIdeal0_self (v : HeightOneSpectrum (𝓞 F)) :
    (narrowRayModulus (primeIdeal0 v)).exponent v = 1 := by
  apply le_antisymm
  · by_contra! hgt
    have h2 : v.asIdeal * v.asIdeal ∣ v.asIdeal := by
      rw [← pow_two]; exact (Modulus.pow_dvd_finitePart_iff_le_exponent (narrowRayModulus (primeIdeal0 v)) v).mpr hgt
    have h1 : v.asIdeal ∣ (1 : Ideal (𝓞 F)) := (mul_dvd_mul_iff_left v.ne_bot).mp (by simpa using h2)
    rw [Ideal.one_eq_top] at h1; exact v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd h1))
  · exact (Modulus.pow_dvd_finitePart_iff_le_exponent _ v).mp (by rw [pow_one]; rfl)

private theorem exponent_primeIdeal0_ne {v w : HeightOneSpectrum (𝓞 F)} (hvw : w ≠ v) :
    (narrowRayModulus (primeIdeal0 v)).exponent w = 0 := by
  refine not_not.mp ((Modulus.mem_support_iff_exponent_ne_zero _ w).not.mp fun hm ↦ ?_)
  exact hvw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top
    (Ideal.le_of_dvd ((Modulus.mem_support_iff _ w).mp hm))).symm)

private theorem cInftySet_iff_not_c0Set_primeIdeal0 (P : PolarizationData F)
    {𝔫 : (Ideal (𝓞 F))⁰} {v : HeightOneSpectrum (𝓞 F)} (hvn : v.asIdeal ∣ 𝔫.1) (𝒜 : CuspRep F) :
    𝒜.toCusp P 𝔫 ∈ CInftySet (primeIdeal0 v) 𝔫 ↔ 𝒜.toCusp P 𝔫 ∉ C0Set (primeIdeal0 v) 𝔫 := by
  have hn1 : 1 ≤ (narrowRayModulus 𝔫).exponent v :=
    (Modulus.pow_dvd_finitePart_iff_le_exponent _ v).mp (by simpa [narrowRayModulus] using hvn)
  have hmin1 : min ((narrowRayModulus (primeIdeal0 v)).exponent v) ((narrowRayModulus 𝔫).exponent v) = 1 := by
    rw [exponent_primeIdeal0_self]; exact min_eq_left hn1
  have h0_iff : 𝒜.toCusp P 𝔫 ∈ C0Set (primeIdeal0 v) 𝔫 ↔
      Valued.v (invCol (cuspRepToGL P 𝒜) 0 v) ≤ Valued.v (invCol (cuspRepToGL P 𝒜) 1 v) :=
    ⟨fun h ↦ h v (dvd_refl _) hvn, fun h w hw _ ↦
      (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd hw)).symm) ▸ h⟩
  have hinf_iff : 𝒜.toCusp P 𝔫 ∈ CInftySet (primeIdeal0 v) 𝔫 ↔
      Valued.v (invCol (cuspRepToGL P 𝒜) 1 v) ≤ WithZero.exp (-1 : ℤ) *
        max (Valued.v (invCol (cuspRepToGL P 𝒜) 0 v)) (Valued.v (invCol (cuspRepToGL P 𝒜) 1 v)) := by
    refine ⟨fun h ↦ by have hv := h v; rwa [hmin1] at hv, fun h w ↦ ?_⟩
    by_cases hwv : w = v
    · subst hwv; rwa [hmin1]
    · simp [exponent_primeIdeal0_ne hwv]
  rw [h0_iff, hinf_iff]
  set x := Valued.v (invCol (cuspRepToGL P 𝒜) 0 v); set y := Valued.v (invCol (cuspRepToGL P 𝒜) 1 v)
  by_cases hy0 : y = 0
  · have hx0 : x ≠ 0 := (invCol_ne_zero_pair (cuspRepToGL P 𝒜) v).elim
      (fun h ↦ (Valued.v.pos_iff.mpr h).ne') (fun h ↦ absurd ((Valued.v).zero_iff.mp hy0) h)
    simp [hy0, hx0]
  · have hmax_ne : max x y ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hy0) (le_max_right _ _))
    have hm_iff : y.log < (max x y).log ↔ ¬ x ≤ y := by
      rw [← WithZero.exp_lt_exp, WithZero.exp_log hy0, WithZero.exp_log hmax_ne]
      exact ⟨fun hlt hxy ↦ by rw [max_eq_right hxy] at hlt; exact lt_irrefl _ hlt,
        fun hnot ↦ lt_of_le_of_ne (le_max_right _ _) fun heq ↦ hnot ((le_max_left x y).trans heq.symm.le)⟩
    nth_rw 1 [← WithZero.exp_log hy0, ← WithZero.exp_log hmax_ne]
    rw [← WithZero.exp_add, WithZero.exp_le_exp, ← hm_iff]; omega

open Classical in
private theorem jSet_partition (P : PolarizationData F) {𝔫 𝔪 : (Ideal (𝓞 F))⁰}
    (hmn : 𝔪.1 ∣ 𝔫.1) (hsqm : Squarefree 𝔪.1) (𝒜 : CuspRep F) :
    𝔪 = prodIdeal (JSet P 𝔫 𝔪 𝒜) * prodIdeal (JSetCompl P 𝔫 𝔪 𝒜) := by
  have hcomp : JSetCompl P 𝔫 𝔪 𝒜 = (narrowRayModulus 𝔪).support \ JSet P 𝔫 𝔪 𝒜 := by
    ext v; simp only [JSetCompl, JSet, Finset.mem_sdiff, Finset.mem_filter, Modulus.mem_support_iff]
    exact ⟨fun ⟨hv, hinf⟩ ↦ ⟨hv, fun ⟨_, h0⟩ ↦ ((cInftySet_iff_not_c0Set_primeIdeal0 P (dvd_trans hv hmn) 𝒜).mp hinf) h0⟩,
      fun ⟨hv, hnot⟩ ↦ ⟨hv, (cInftySet_iff_not_c0Set_primeIdeal0 P (dvd_trans hv hmn) 𝒜).mpr fun h0 ↦ hnot ⟨hv, h0⟩⟩⟩
  nth_rw 1 [prodIdeal_support_eq_of_squarefree hsqm]; rw [hcomp]
  simp only [prodIdeal]
  rw [mul_comm]
  convert (Finset.prod_sdiff (Finset.filter_subset
    (fun v ↦ 𝒜.toCusp P 𝔫 ∈ C0Set (primeIdeal0 v) 𝔫) (narrowRayModulus 𝔪).support)).symm <;> rfl

private theorem cInftySet_primeIdeal0_iff_dvd_cuspC (P : PolarizationData F)
    {𝔫 : (Ideal (𝓞 F))⁰} {v : HeightOneSpectrum (𝓞 F)} (hvn : v.asIdeal ∣ 𝔫.1) (𝒜 : CuspRep F) :
    𝒜.toCusp P 𝔫 ∈ CInftySet (primeIdeal0 v) 𝔫 ↔ v.asIdeal ∣ cuspC P 𝒜 := by
  have hsplit : 𝔫 = idealDiv 𝔫 (primeIdeal0 v) * primeIdeal0 v := by rw [mul_comm]; exact idealDiv_spec hvn
  conv_lhs => rw [hsplit]
  exact cInftySet_iff_dvd_cuspC P (idealDiv 𝔫 (primeIdeal0 v)) (primeIdeal0 v) 𝒜

private theorem absNorm_frac_inv (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    FractionalIdeal.absNorm ((I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) =
      (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F))⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])

private theorem diagGL_one_mul (a b : 𝔸ᶠ[𝓞 F, F]ˣ) : diagGL a 1 * diagGL b 1 = diagGL (a * b) 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL, TauCeti.diagGL_apply, Matrix.mul_apply]

/-- Elementary cusp shift for `levelRaise k 𝔪` when `𝔪 ∣ 𝔩` is squarefree and coprime to `𝔫₀`. -/
theorem exists_levelRaise_shiftedCusp (P : PolarizationData F) (𝔫₀ 𝔩 𝔪 : (Ideal (𝓞 F))⁰)
    (hsql : Squarefree 𝔩.1) (hcopl : IsCoprime 𝔫₀.1 𝔩.1) (hml : 𝔪.1 ∣ 𝔩.1) (𝒜 : CuspRep F) :
    let 𝔫 := 𝔫₀ * 𝔩
    let 𝔪₀ := prodIdeal (JSet P 𝔫 𝔪 𝒜)
    let 𝔪Inf := prodIdeal (JSetCompl P 𝔫 𝔪 𝒜)
    ∃ (t : Fˣ) (𝒜' : CuspRep F) (u : 𝔸ᶠ[𝓞 F, F]ˣ),
      NumberField.IsTotallyPositive (t : F) ∧
      u ∈ integralUnits (𝓞 F) F ∧
      𝒜'.cl = 𝒜.cl * NarrowClassGroup.mk0 𝔪 ∧
      𝒜'.mat = diagGLF t⁻¹ 1 * 𝒜.mat ∧
      P.t 𝒜'.cl = toPrincipalIdeal (𝓞 F) F t * P.t 𝒜.cl * FractionalIdeal.mk0 F 𝔪 ∧
      periodIdeal P 𝒜'.cl =
        (toPrincipalIdeal (𝓞 F) F t)⁻¹ * periodIdeal P 𝒜.cl * (FractionalIdeal.mk0 F 𝔪)⁻¹ ∧
      cuspRepToGL P 𝒜 * diagGL (idealIdele (FractionalIdeal.mk0 F 𝔪))⁻¹ 1 =
        cuspRepToGL P 𝒜' * diagGL u 1 ∧
      𝔪 = 𝔪₀ * 𝔪Inf ∧
      cuspB P 𝒜' = (toPrincipalIdeal (𝓞 F) F t)⁻¹ * cuspB P 𝒜 * (FractionalIdeal.mk0 F 𝔪₀)⁻¹ ∧
      (cuspC P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) =
        (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) *
          ((FractionalIdeal.mk0 F 𝔪Inf)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
  classical
  intro 𝔫 𝔪₀ 𝔪Inf; let _ := hcopl
  let cl' : NarrowClassGroup F := 𝒜.cl * NarrowClassGroup.mk0 𝔪
  obtain ⟨z, hz, hzeq⟩ := NarrowClassGroup.mk_eq_mk_iff.mp
    (by rw [map_mul, P.mk_t, P.mk_t, NarrowClassGroup.mk_mk0] :
      NarrowClassGroup.mk (P.t 𝒜.cl * FractionalIdeal.mk0 F 𝔪) = NarrowClassGroup.mk (P.t cl'))
  obtain ⟨t, ht, rfl⟩ := mem_narrowPrincipalSubgroup.mp hz
  have ht_pos : diagGLF t⁻¹ 1 ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff]; simpa [diagGLF, TauCeti.diagGL_coe, Matrix.det_diagonal] using ht.inv
  let 𝒜' : CuspRep F := ⟨diagGLF t⁻¹ 1 * 𝒜.mat, mul_mem ht_pos 𝒜.det_pos, cl'⟩
  let t_𝔸 : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F t; let ϖ := idealIdele (FractionalIdeal.mk0 F 𝔪)
  let u : 𝔸ᶠ[𝓞 F, F]ˣ := (t_𝔸 * P.ϖ cl')⁻¹ * (P.ϖ 𝒜.cl * ϖ⁻¹)
  have htP : P.t cl' = toPrincipalIdeal (𝓞 F) F t * P.t 𝒜.cl * FractionalIdeal.mk0 F 𝔪 := by rw [← hzeq]; ac_rfl
  have hper : periodIdeal P cl' = (toPrincipalIdeal (𝓞 F) F t)⁻¹ * periodIdeal P 𝒜.cl * (FractionalIdeal.mk0 F 𝔪)⁻¹ := by
    apply Units.ext; simp only [periodIdeal, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, Units.val_mul, Units.val_inv_eq_inv_val, htP, mul_inv]; ring
  have hu_int : u ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker]
    have hmul : toFractionalIdeal (t_𝔸 * P.ϖ cl') = toFractionalIdeal (P.ϖ 𝒜.cl * ϖ⁻¹) := by
      rw [map_mul, map_mul, map_inv, toFractionalIdeal_unitEmbedding, P.toFractionalIdeal_ϖ, P.toFractionalIdeal_ϖ, toFractionalIdeal_idealIdele]
      change toPrincipalIdeal (𝓞 F) F t * periodIdeal P cl' = periodIdeal P 𝒜.cl * (FractionalIdeal.mk0 F 𝔪)⁻¹
      rw [hper, mul_assoc, mul_inv_cancel_left]
    simp only [u, map_mul, map_inv, hmul, inv_mul_cancel]
  have hgl : cuspRepToGL P 𝒜 * diagGL ϖ⁻¹ 1 = cuspRepToGL P 𝒜' * diagGL u 1 := by
    have hmat_inv : diagEmb 𝒜'.mat⁻¹ = diagEmb 𝒜.mat⁻¹ * diagGL t_𝔸 1 := by
      have hinv : 𝒜'.mat⁻¹ = 𝒜.mat⁻¹ * diagGLF t 1 := by
        apply inv_eq_of_mul_eq_one_right
        rw [show 𝒜'.mat = diagGLF t⁻¹ 1 * 𝒜.mat from rfl, mul_assoc, ← mul_assoc 𝒜.mat, mul_inv_cancel, one_mul]
        ext i j; fin_cases i <;> fin_cases j <;> simp [diagGLF]
      rw [hinv, map_mul]; congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagEmb, diagGLF, diagGL, TauCeti.diagGL_apply, unitEmbedding_apply, t_𝔸]
    calc cuspRepToGL P 𝒜 * diagGL ϖ⁻¹ 1
        = diagEmb 𝒜.mat⁻¹ * (diagGL (P.ϖ 𝒜.cl) 1 * diagGL ϖ⁻¹ 1) := by simp only [cuspRepToGL, componentRep, mul_assoc]
      _ = diagEmb 𝒜.mat⁻¹ * diagGL (P.ϖ 𝒜.cl * ϖ⁻¹) 1 := by rw [diagGL_one_mul]
      _ = diagEmb 𝒜.mat⁻¹ * (diagGL t_𝔸 1 * diagGL (P.ϖ cl') 1 * diagGL u 1) := by
          rw [diagGL_one_mul, diagGL_one_mul]; congr 2; exact (mul_inv_cancel_left (t_𝔸 * P.ϖ cl') (P.ϖ 𝒜.cl * ϖ⁻¹)).symm
      _ = cuspRepToGL P 𝒜' * diagGL u 1 := by simp only [cuspRepToGL, componentRep, hmat_inv, mul_assoc]; rfl
  have hm_part := jSet_partition P (𝔫 := 𝔫) (dvd_mul_of_dvd_right hml 𝔫₀.1) (hsql.squarefree_of_dvd hml) 𝒜
  have hm_frac : FractionalIdeal.mk0 F 𝔪 = FractionalIdeal.mk0 F 𝔪₀ * FractionalIdeal.mk0 F 𝔪Inf := Units.ext <| by
    rw [Units.val_mul]; simp only [FractionalIdeal.coe_mk0]; rw [hm_part, Submonoid.coe_mul, FractionalIdeal.coeIdeal_mul]
  have hc' : 𝒜'.c = 𝒜.c := by
    change (diagGLF t⁻¹ 1 * 𝒜.mat : Matrix (Fin 2) (Fin 2) F) 1 0 = _; simp [diagGLF, Matrix.mul_apply, Fin.sum_univ_two, CuspRep.c]
  have hB : cuspB P 𝒜' = (toPrincipalIdeal (𝓞 F) F t)⁻¹ * cuspB P 𝒜 * (FractionalIdeal.mk0 F 𝔪₀)⁻¹ := by
    let Tinv : FractionalIdeal (𝓞 F)⁰ F := (toPrincipalIdeal (𝓞 F) F t : FractionalIdeal (𝓞 F)⁰ F)⁻¹
    let Minv : FractionalIdeal (𝓞 F)⁰ F := (FractionalIdeal.mk0 F 𝔪 : FractionalIdeal (𝓞 F)⁰ F)⁻¹
    let M0 : FractionalIdeal (𝓞 F)⁰ F := (FractionalIdeal.mk0 F 𝔪₀ : FractionalIdeal (𝓞 F)⁰ F); let M0inv := M0⁻¹
    let Minf : FractionalIdeal (𝓞 F)⁰ F := (FractionalIdeal.mk0 F 𝔪Inf : FractionalIdeal (𝓞 F)⁰ F); let Minfinv := Minf⁻¹
    let I₀ := FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a
    let I₁ := FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c * (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)
    let B : FractionalIdeal (𝓞 F)⁰ F := (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F); let Binv := B⁻¹
    let A := I₀ * Binv; let C := I₁ * Binv
    have hBBinv : B * Binv = 1 := mul_inv_cancel₀ (Units.ne_zero (cuspB P 𝒜))
    have hAC : A ⊔ C = 1 := by change I₀ * Binv + I₁ * Binv = 1; rw [← add_mul]; exact hBBinv
    have hAle : A ≤ 1 := hAC ▸ le_sup_left; have hCle : C ≤ 1 := hAC ▸ le_sup_right
    have hCeq : (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) = C := cuspC_coe_eq P 𝒜
    have hM0_val : M0 = (𝔪₀.1 : FractionalIdeal (𝓞 F)⁰ F) := FractionalIdeal.coe_mk0 (K := F) 𝔪₀
    have hMinf_val : Minf = (𝔪Inf.1 : FractionalIdeal (𝓞 F)⁰ F) := FractionalIdeal.coe_mk0 (K := F) 𝔪Inf
    have hM0_le : M0 ≤ 1 := hM0_val ▸ FractionalIdeal.coeIdeal_le_one
    have hMinf_le : Minf ≤ 1 := hMinf_val ▸ FractionalIdeal.coeIdeal_le_one
    have hMinf_inv : Minf * Minfinv = 1 := mul_inv_cancel₀ (Units.ne_zero (FractionalIdeal.mk0 F 𝔪Inf))
    have h1_le_Minfinv : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ Minfinv := by
      have hmul := mul_le_mul_of_nonneg_right hMinf_le (FractionalIdeal.zero_le Minfinv); rwa [hMinf_inv, one_mul] at hmul
    have hMinf_dvd : 𝔪Inf.1 ∣ cuspC P 𝒜 := prodIdeal_dvd_iff.mpr fun v hv ↦
      (cInftySet_primeIdeal0_iff_dvd_cuspC P (dvd_mul_of_dvd_right (dvd_trans ((Modulus.mem_support_iff (narrowRayModulus 𝔪) v).mp
        (Finset.mem_filter.mp hv).1) hml) 𝔫₀.1) 𝒜).mp (Finset.mem_filter.mp hv).2
    have hCMinf : C * Minfinv ≤ 1 := by
      have hle : C ≤ Minf := by rw [← hCeq, hMinf_val]; exact (FractionalIdeal.coeIdeal_le_coeIdeal F).mpr (Ideal.le_of_dvd hMinf_dvd)
      have hmul := mul_le_mul_of_nonneg_right hle (FractionalIdeal.zero_le Minfinv); rwa [hMinf_inv] at hmul
    have hM0C_ideal : 𝔪₀.1 ⊔ cuspC P 𝒜 = ⊤ := by
      by_contra hnt; obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal _ hnt
      have hcoe : (prodIdeal (JSet P 𝔫 𝔪 𝒜)).1 = ∏ v ∈ JSet P 𝔫 𝔪 𝒜, v.asIdeal := by
        clear hnt hm_le; induction JSet P 𝔫 𝔪 𝒜 using Finset.induction with
        | empty => simp [prodIdeal]
        | @insert v s hv ih => simp only [prodIdeal, Finset.prod_insert hv, Submonoid.coe_mul] at ih ⊢; rw [ih]; rfl
      have hex : ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∏ v ∈ S, v.asIdeal) ≤ m → ∃ v ∈ S, v.asIdeal ≤ m := fun S ↦ by
        induction S using Finset.induction with
        | empty => intro h; rw [Finset.prod_empty, Ideal.one_eq_top] at h; exact absurd (top_le_iff.mp h) hm_max.ne_top
        | @insert a s ha ih =>
          intro h; rw [Finset.prod_insert ha] at h
          rcases hm_max.isPrime.mul_le.mp h with h1 | h2
          · exact ⟨a, Finset.mem_insert_self a s, h1⟩
          · obtain ⟨w, hws, hwm⟩ := ih h2; exact ⟨w, Finset.mem_insert_of_mem hws, hwm⟩
      obtain ⟨v, hv, hvm⟩ := hex _ (hcoe ▸ le_sup_left.trans hm_le)
      have hvd : v.asIdeal ∣ cuspC P 𝒜 := Ideal.dvd_iff_le.mpr (v.isMaximal.eq_of_le hm_max.ne_top hvm ▸ le_sup_right.trans hm_le)
      have hvn : v.asIdeal ∣ 𝔫.1 := dvd_mul_of_dvd_right (dvd_trans ((Modulus.mem_support_iff (narrowRayModulus 𝔪) v).mp (Finset.mem_filter.mp hv).1) hml) 𝔫₀.1
      exact ((cInftySet_iff_not_c0Set_primeIdeal0 P hvn 𝒜).mp ((cInftySet_primeIdeal0_iff_dvd_cuspC P hvn 𝒜).mpr hvd)) (Finset.mem_filter.mp hv).2
    have hM0C : M0 ⊔ C = 1 := by
      have hsup : (𝔪₀.1 : FractionalIdeal (𝓞 F)⁰ F) ⊔ (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) = ↑(𝔪₀.1 ⊔ cuspC P 𝒜) := (FractionalIdeal.coeIdeal_sup _ _).symm
      rw [hM0_val, ← hCeq, hsup, hM0C_ideal, FractionalIdeal.coeIdeal_top]
    have hAM0C : A * M0 ⊔ C * Minfinv = 1 := by
      refine le_antisymm (sup_le ((mul_le_mul hAle hM0_le zero_le zero_le).trans_eq (one_mul 1)) hCMinf) ?_
      have h1 : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ A * M0 ⊔ C := by
        calc (1 : FractionalIdeal (𝓞 F)⁰ F) = (A ⊔ C) * (M0 ⊔ C) := by rw [hAC, hM0C, one_mul]
          _ = (A * M0 + C * M0) + (A * C + C * C) := by change (A + C) * (M0 + C) = _; rw [mul_add, add_mul, add_mul]
          _ ≤ A * M0 ⊔ C := sup_le (sup_le le_sup_left (le_sup_of_le_right ((mul_le_mul_of_nonneg_left hM0_le zero_le).trans_eq (mul_one C))))
              (sup_le (le_sup_of_le_right ((mul_le_mul_of_nonneg_right hAle zero_le).trans_eq (one_mul C)))
                (le_sup_of_le_right ((mul_le_mul_of_nonneg_right hCle zero_le).trans_eq (one_mul C))))
      exact h1.trans (sup_le_sup_left (by simpa using mul_le_mul_of_nonneg_left h1_le_Minfinv zero_le) _)
    have hMinv_eq : Minv = M0inv * Minfinv := by dsimp only [Minv, M0inv, Minfinv, M0, Minf]; rw [hm_frac, Units.val_mul, mul_inv, mul_comm]
    have hB_unshifted : I₀ ⊔ I₁ * Minv = B * M0inv := by
      have hmul := congrArg (· * (B * M0inv)) hAM0C; have hM0_inv : M0 * M0inv = 1 := mul_inv_cancel₀ (Units.ne_zero (FractionalIdeal.mk0 F 𝔪₀))
      change (A * M0 + C * Minfinv) * (B * M0inv) = 1 * (B * M0inv) at hmul; rw [add_mul, one_mul] at hmul
      have hL1 : A * M0 * (B * M0inv) = I₀ := by dsimp only [A]; calc I₀ * Binv * M0 * (B * M0inv) = I₀ * (B * Binv) * (M0 * M0inv) := by ring
        _ = I₀ := by rw [hBBinv, hM0_inv, mul_one, mul_one]
      have hL2 : C * Minfinv * (B * M0inv) = I₁ * Minv := by dsimp only [C]; calc I₁ * Binv * Minfinv * (B * M0inv) = I₁ * (B * Binv) * (M0inv * Minfinv) := by ring
        _ = I₁ * Minv := by rw [hBBinv, mul_one, ← hMinv_eq]
      rwa [hL1, hL2] at hmul
    apply Units.ext
    have ha' : 𝒜'.a = ((t⁻¹ : Fˣ) : F) * 𝒜.a := by
      change (diagGLF t⁻¹ 1 * 𝒜.mat : Matrix (Fin 2) (Fin 2) F) 0 0 = _; simp [diagGLF, Matrix.mul_apply, Fin.sum_univ_two, CuspRep.a]
    have hTinv : Tinv = FractionalIdeal.spanSingleton (𝓞 F)⁰ ((t⁻¹ : Fˣ) : F) := by
      rw [show Tinv = ((toPrincipalIdeal (𝓞 F) F t⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) by rw [map_inv, Units.val_inv_eq_inv_val], coe_toPrincipalIdeal]
    have hLHS : (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) = Tinv * (I₀ ⊔ I₁ * Minv) := by
      change FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.a + FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.c * (periodIdeal P 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) = Tinv * (I₀ + I₁ * Minv)
      rw [ha', hc', map_mul, ← hTinv, mul_add]; congr 1
      rw [show (periodIdeal P 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) = Tinv * (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) * Minv by
        change (periodIdeal P cl' : FractionalIdeal (𝓞 F)⁰ F) = _; rw [hper, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]]
      dsimp only [I₁]; ring
    rw [hLHS, hB_unshifted, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, ← mul_assoc]
  refine ⟨t, 𝒜', u, ht, hu_int, rfl, rfl, htP, hper, hgl, hm_part, hB, ?_⟩
  rw [cuspC_coe_eq, cuspC_coe_eq, hc', hper, hB, hm_frac]; simp only [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv, inv_inv]
  let T : FractionalIdeal (𝓞 F)⁰ F := toPrincipalIdeal (𝓞 F) F t; let M0 : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.mk0 F 𝔪₀
  have hC_rearr : FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c * (T⁻¹ * (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) * (M0⁻¹ * (FractionalIdeal.mk0 F 𝔪Inf : FractionalIdeal (𝓞 F)⁰ F)⁻¹)) * (T * (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * M0) =
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c * (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) * (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F)⁻¹) * (FractionalIdeal.mk0 F 𝔪Inf : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (T⁻¹ * T) * (M0⁻¹ * M0) := by ring
  rw [hC_rearr, inv_mul_cancel₀ (Units.ne_zero _), inv_mul_cancel₀ (Units.ne_zero _), mul_one, mul_one]

/-- Exact transfer of `normConstTerm` under `levelRaise k 𝔪` to the shifted cusp `𝒜'`. -/
theorem normConstTerm_levelRaise_eq_shifted [NumberField.IsTotallyReal F] (P : PolarizationData F)
    (k : ℤ) (𝔫₀ 𝔩 𝔪 : (Ideal (𝓞 F))⁰)
    (hsql : Squarefree 𝔩.1) (hcopl : IsCoprime 𝔫₀.1 𝔩.1) (hml : 𝔪.1 ∣ 𝔩.1)
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫₀))
    (𝒜 𝒜' : CuspRep F) (t : Fˣ) (u : 𝔸ᶠ[𝓞 F, F]ˣ)
    (ht : NumberField.IsTotallyPositive (t : F)) (hu : u ∈ integralUnits (𝓞 F) F)
    (hcl : 𝒜'.cl = 𝒜.cl * NarrowClassGroup.mk0 𝔪) (hmat : 𝒜'.mat = diagGLF t⁻¹ 1 * 𝒜.mat)
    (htP : P.t 𝒜'.cl = toPrincipalIdeal (𝓞 F) F t * P.t 𝒜.cl * FractionalIdeal.mk0 F 𝔪)
    (hgl : cuspRepToGL P 𝒜 * diagGL (idealIdele (FractionalIdeal.mk0 F 𝔪))⁻¹ 1 =
      cuspRepToGL P 𝒜' * diagGL u 1)
    (hB : cuspB P 𝒜' = (toPrincipalIdeal (𝓞 F) F t)⁻¹ * cuspB P 𝒜 *
      (FractionalIdeal.mk0 F (prodIdeal (JSet P (𝔫₀ * 𝔩) 𝔪 𝒜)))⁻¹) :
    normConstTerm P k (𝔫₀ * 𝔩) (levelRaise k 𝔪 f) 𝒜 =
      (∏ v ∈ JSet P (𝔫₀ * 𝔩) 𝔪 𝒜, ((Ideal.absNorm v.asIdeal : ℂ) ^ k)⁻¹) *
        normConstTerm P k 𝔫₀ f 𝒜' := by
  let _ := hsql; let _ := hcopl; let _ := hcl; let _ := ht; let 𝔪₀ := prodIdeal (JSet P (𝔫₀ * 𝔩) 𝔪 𝒜)
  let c_m : ℂ := (((Ideal.absNorm 𝔪.1 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ)
  have hm_pos : (0 : ℝ) < Ideal.absNorm 𝔪.1 := by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2))
  have hc_m_ne : c_m ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hm_pos _).ne'
  have hslice : (fun z ↦ (levelRaise k 𝔪 f) z (cuspRepToGL P 𝒜)) = c_m • (fun z ↦ f z (cuspRepToGL P 𝒜')) := funext fun z ↦ by
    change c_m * f z (cuspRepToGL P 𝒜 * diagGL (idealIdele (FractionalIdeal.mk0 F 𝔪))⁻¹ 1) = c_m * f z (cuspRepToGL P 𝒜')
    rw [hgl, mem_invariantSubmodule_iff.mp hf.1.1.2 (diagGL u 1) (diagGL_mem_K1_of_mem_integralUnits 𝔫₀ hu) z (cuspRepToGL P 𝒜')]
  have hf_raise : levelRaise k 𝔪 f ∈ ModularForms k (K1 (𝔫₀ * 𝔩)) :=
    ModularForms_antitone k (K1_antitone_of_dvd (mul_dvd_mul_left 𝔫₀.1 hml)) (levelRaise_mem hf)
  have hper₁ : IsPeriodic (cuspPeriodIdeal (𝔫₀ * 𝔩) (cuspRepToGL P 𝒜)) (fun z ↦ f z (cuspRepToGL P 𝒜')) := fun β hβ z ↦ by
    have h1 := congrFun hslice (addReal β z); have h2 := congrFun hslice z
    dsimp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    exact mul_left_cancel₀ hc_m_ne (h1.symm.trans ((isPeriodic_at_cusp hf_raise (cuspRepToGL P 𝒜) β hβ z).trans h2))
  obtain ⟨M₁, hM₁, _⟩ := cuspPeriodIdeal_spec (𝔫₀ * 𝔩) (cuspRepToGL P 𝒜)
  obtain ⟨M₂, hM₂, _⟩ := cuspPeriodIdeal_spec 𝔫₀ (cuspRepToGL P 𝒜')
  let I₃ := FractionalIdeal.mk0 F (M₁ * M₂)
  have hle₁ : (I₃ : FractionalIdeal (𝓞 F)⁰ F) ≤ cuspPeriodIdeal (𝔫₀ * 𝔩) (cuspRepToGL P 𝒜) := by
    rw [hM₁, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0]; exact (FractionalIdeal.coeIdeal_le_coeIdeal F).mpr Ideal.mul_le_left
  have hle₂ : (I₃ : FractionalIdeal (𝓞 F)⁰ F) ≤ cuspPeriodIdeal 𝔫₀ (cuspRepToGL P 𝒜') := by
    rw [hM₂, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0]; exact (FractionalIdeal.coeIdeal_le_coeIdeal F).mpr Ideal.mul_le_right
  have hfc_eq : fourierCoeff (cuspPeriodIdeal (𝔫₀ * 𝔩) (cuspRepToGL P 𝒜)) (fun z ↦ (levelRaise k 𝔪 f) z (cuspRepToGL P 𝒜)) 0 =
      c_m * fourierCoeff (cuspPeriodIdeal 𝔫₀ (cuspRepToGL P 𝒜')) (fun z ↦ f z (cuspRepToGL P 𝒜')) 0 := by
    rw [hslice, fourierCoeff_smul, ← fourierCoeff_zero_eq_of_le hle₁ (hf.1.2 _) hper₁, fourierCoeff_zero_eq_of_le hle₂ (hf.1.2 _) (isPeriodic_at_cusp hf (cuspRepToGL P 𝒜'))]
  have hm0_pos : (0 : ℝ) < Ideal.absNorm 𝔪₀.1 := by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪₀.2))
  have ht_pos_norm : (0 : ℝ) < |((Algebra.norm ℚ (t : F) : ℚ) : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr t.ne_zero))
  have htcl_pos : (0 : ℝ) < (FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  have hprod_J : (∏ v ∈ JSet P (𝔫₀ * 𝔩) 𝔪 𝒜, ((Ideal.absNorm v.asIdeal : ℂ) ^ k)⁻¹) =
      (((Ideal.absNorm 𝔪₀.1 : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) := by
    have hterm : ∀ v ∈ JSet P (𝔫₀ * 𝔩) 𝔪 𝒜,
        ((Ideal.absNorm v.asIdeal : ℂ) ^ k)⁻¹ = (((Ideal.absNorm v.asIdeal : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) := fun v _ ↦ by
      rw [← zpow_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_zpow, ← Real.rpow_intCast]; simp
    have hprod_rpow : ∀ S : Finset (HeightOneSpectrum (𝓞 F)),
        ∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ (-(k : ℝ)) = (∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ)) ^ (-(k : ℝ)) := fun S ↦ by
      classical
      induction S using Finset.induction with
      | empty => simp
      | @insert v s hv ih => rw [Finset.prod_insert hv, Finset.prod_insert hv, ih, Real.mul_rpow (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
    have hnorm_prod : Ideal.absNorm 𝔪₀.1 = ∏ v ∈ JSet P (𝔫₀ * 𝔩) 𝔪 𝒜, Ideal.absNorm v.asIdeal := by
      classical
      change Ideal.absNorm (prodIdeal (JSet P (𝔫₀ * 𝔩) 𝔪 𝒜)).1 = _
      induction JSet P (𝔫₀ * 𝔩) 𝔪 𝒜 using Finset.induction with
      | empty => simp [prodIdeal]
      | @insert v s hv ih => rw [prodIdeal_insert hv, Submonoid.coe_mul, map_mul, Finset.prod_insert hv, ih]; rfl
    rw [Finset.prod_congr rfl hterm, ← Complex.ofReal_prod, hprod_rpow, ← Nat.cast_prod, ← hnorm_prod]
  have hnormF : normFactor P k 𝒜'.cl = (((|((Algebra.norm ℚ (t : F) : ℚ) : ℝ)| ^ (-(k : ℝ) / 2) : ℝ) : ℂ)) * normFactor P k 𝒜.cl * c_m := by
    simp only [normFactor, c_m, ← Complex.ofReal_mul]; congr 1
    have habs : (FractionalIdeal.absNorm (P.t 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ) =
        |((Algebra.norm ℚ (t : F) : ℚ) : ℝ)| * ((FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ) * Ideal.absNorm 𝔪.1) := by
      simpa [coe_toPrincipalIdeal, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_abs, mul_assoc] using
        congrArg (fun I : FractionalIdeal (𝓞 F)⁰ F ↦ (FractionalIdeal.absNorm I : ℝ)) (congrArg Units.val htP)
    rw [habs, Real.mul_rpow ht_pos_norm.le (mul_nonneg htcl_pos.le hm_pos.le), Real.mul_rpow htcl_pos.le hm_pos.le]; ring
  have hB_pow : ((((FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) =
      ((|((Algebra.norm ℚ (t : F) : ℚ) : ℝ)| ^ (k : ℝ) : ℝ) : ℂ) *
        ((((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) *
        (((Ideal.absNorm 𝔪₀.1 : ℝ) ^ (k : ℝ) : ℝ) : ℂ) := by
    simp only [← Complex.ofReal_mul]; congr 1
    have habs : (FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℝ) =
        (|((Algebra.norm ℚ (t : F) : ℚ) : ℝ)|)⁻¹ * ((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℝ) * (Ideal.absNorm 𝔪₀.1 : ℝ)⁻¹) := by
      simpa [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, absNorm_frac_inv, coe_toPrincipalIdeal, FractionalIdeal.absNorm_span_singleton,
        FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_inv, Rat.cast_abs, mul_assoc] using
        congrArg (fun I : FractionalIdeal (𝓞 F)⁰ F ↦ (FractionalIdeal.absNorm I : ℝ)) (congrArg Units.val hB)
    have hB_nonneg : (0 : ℝ) ≤ (FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℝ) :=
      Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)
    rw [habs, Real.mul_rpow (inv_nonneg.mpr ht_pos_norm.le) (mul_nonneg hB_nonneg (inv_nonneg.mpr hm0_pos.le)),
      Real.mul_rpow hB_nonneg (inv_nonneg.mpr hm0_pos.le), Real.inv_rpow ht_pos_norm.le, Real.inv_rpow hm0_pos.le,
      ← Real.rpow_neg ht_pos_norm.le, ← Real.rpow_neg hm0_pos.le, neg_neg]; ring
  have hdetF : detNormFactor k 𝒜'.mat = ((|((Algebra.norm ℚ (t : F) : ℚ) : ℝ)| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * detNormFactor k 𝒜.mat := by
    simp only [detNormFactor, ← Complex.ofReal_mul]; congr 1
    have hdet : 𝒜'.mat.det = t⁻¹ * 𝒜.mat.det := Units.ext <| by rw [hmat]; simp [diagGLF, Matrix.det_fin_two]
    have hnorm_inv : Algebra.norm ℚ ((t⁻¹ : Fˣ) : F) = (Algebra.norm ℚ (t : F))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
    rw [hdet, Units.val_mul, map_mul, hnorm_inv, Rat.cast_mul, Rat.cast_inv, abs_mul, abs_inv,
      Real.mul_rpow (inv_nonneg.mpr (abs_nonneg _)) (abs_nonneg _), Real.inv_rpow (abs_nonneg _),
      ← Real.rpow_neg (abs_nonneg _), neg_div]
  have hscalar : (((Ideal.absNorm 𝔪₀.1 : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) * (normFactor P k 𝒜'.cl *
        ((((FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) * detNormFactor k 𝒜'.mat) =
      c_m * normFactor P k 𝒜.cl * ((((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) * detNormFactor k 𝒜.mat := by
    rw [hnormF, hB_pow, hdetF]
    have hm0_cancel : (((Ideal.absNorm 𝔪₀.1 : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) * (((Ideal.absNorm 𝔪₀.1 : ℝ) ^ (k : ℝ) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hm0_pos, neg_add_cancel, Real.rpow_zero, Complex.ofReal_one]
    have ht_cancel : ((|((Algebra.norm ℚ (t : F) : ℚ) : ℝ)| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * ((|((Algebra.norm ℚ (t : F) : ℚ) : ℝ)| ^ (k : ℝ) : ℝ) : ℂ) *
        ((|((Algebra.norm ℚ (t : F) : ℚ) : ℝ)| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_add ht_pos_norm, ← Real.rpow_add ht_pos_norm,
        show -(k : ℝ) / 2 + (k : ℝ) + -(k : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
    calc _ = ((((Ideal.absNorm 𝔪₀.1 : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) * (((Ideal.absNorm 𝔪₀.1 : ℝ) ^ (k : ℝ) : ℝ) : ℂ)) *
          (((|((Algebra.norm ℚ (t : F) : ℚ) : ℝ)| ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * ((|((Algebra.norm ℚ (t : F) : ℚ) : ℝ)| ^ (k : ℝ) : ℝ) : ℂ) *
            ((|((Algebra.norm ℚ (t : F) : ℚ) : ℝ)| ^ (-(k : ℝ) / 2) : ℝ) : ℂ)) * (c_m * normFactor P k 𝒜.cl *
            ((((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) * detNormFactor k 𝒜.mat) := by ring
      _ = _ := by rw [hm0_cancel, ht_cancel, one_mul, one_mul]
  rw [normConstTerm, normConstTerm, hfc_eq, hprod_J]
  have hL : c_m * fourierCoeff (cuspPeriodIdeal 𝔫₀ (cuspRepToGL P 𝒜')) (fun z ↦ f z (cuspRepToGL P 𝒜')) 0 *
      normFactor P k 𝒜.cl * ((((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) *
      detNormFactor k 𝒜.mat =
      fourierCoeff (cuspPeriodIdeal 𝔫₀ (cuspRepToGL P 𝒜')) (fun z ↦ f z (cuspRepToGL P 𝒜')) 0 *
        (c_m * normFactor P k 𝒜.cl * ((((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) *
          detNormFactor k 𝒜.mat) := by ring
  rw [hL, ← hscalar]; ring

end Lib.HilbertModularForms
