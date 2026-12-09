module

public import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisDefs
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Eisenstein.Analytic.FracQuotCharHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisDiamondMatrix
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisScalePrincipal
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Spectral slash covariance of `heckeEisRawS` under the diamond operator `S(𝔞)`

Proves `heckeEisRawS_diamond_slash` by summing `heckeEisClassSum_diamond_slash` over
`ClassGroup (𝓞 F)` via `heckeEisClassSum_scale_principal` and canceling the `P.t cl / P.t cl'`,
`𝔞.1`, and `det γ⁻¹` norm factors.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Spectral diamond covariance of `heckeEisRawS` for `Re(2s + k) > 2`. -/
theorem heckeEisRawS_diamond_slash (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (cl : NarrowClassGroup F) (𝔞 : idealsPrimeTo (narrowRayModulus (𝔫₁ * 𝔫₂)))
    {cl' : NarrowClassGroup F} {γ : GL (Fin 2) F} {u : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)}
    (hγ : γ ∈ GL2Plus F) (hu : u ∈ K1 (𝔫₁ * 𝔫₂))
    (hdecomp : componentRep P cl * scalarGL (primeToIdele (𝔫₁ * 𝔫₂) 𝔞) =
      diagEmb γ * componentRep P cl' * u)
    {s : ℂ} (hs : 2 < 2 * s.re + (k : ℝ)) :
    slashSpectral k s γ⁻¹ (fun z ↦ heckeEisRawS P k χ₁ χ₂ cl' z s) =
      fun z ↦
        (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂ (rayClassMk (narrowRayModulus (𝔫₁ * 𝔫₂)) 𝔞) : ℂ) *
          heckeEisRawS P k χ₁ χ₂ cl z s := by
  classical
  let _ : Fintype (ClassGroup (𝓞 F)) := Fintype.ofFinite _
  let N : (FractionalIdeal (𝓞 F)⁰ F)ˣ → ℝ := fun I ↦
    ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)
  have hNpos : ∀ I : (FractionalIdeal (𝓞 F)⁰ F)ˣ, 0 < N I := fun I ↦
    Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I))))
  have hNmul : ∀ I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ, N (I * J) = N I * N J := fun I J ↦ by
    simp only [N, Units.val_mul, map_mul, Rat.cast_mul]
  have hNinv : ∀ I : (FractionalIdeal (𝓞 F)⁰ F)ˣ, N I⁻¹ = (N I)⁻¹ := fun I ↦ by
    simp only [N, Units.val_inv_eq_inv_val, map_inv₀, Rat.cast_inv]
  have hcpow_mul : ∀ {a b : ℝ}, 0 ≤ a → ∀ w : ℂ,
      ((a * b : ℝ) : ℂ) ^ w = (a : ℂ) ^ w * (b : ℂ) ^ w :=
    fun {a b} ha w ↦ by rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow ha]
  have hcpow_inv : ∀ {a : ℝ}, 0 < a → ∀ w : ℂ, ((a⁻¹ : ℝ) : ℂ) ^ w = ((a : ℝ) : ℂ) ^ (-w) :=
    fun {a} ha w ↦ by
      rw [Complex.cpow_neg]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← Complex.ofReal_mul_cpow (inv_pos.mpr ha).le, ← Complex.ofReal_mul,
        inv_mul_cancel₀ ha.ne', Complex.ofReal_one, Complex.one_cpow]
  let M : (FractionalIdeal (𝓞 F)⁰ F)ˣ := periodIdeal P cl * (periodIdeal P cl')⁻¹ * 𝔞.1
  let e : ClassGroup (𝓞 F) ≃ ClassGroup (𝓞 F) := Equiv.mulRight (ClassGroup.mk F M)
  have hwide_mk : ∀ c : ClassGroup (𝓞 F), ClassGroup.mk F (wideClassRep c) = c := fun c ↦ by
    rw [wideClassRep, ClassGroup.mk_mk0]; exact Classical.epsilon_spec (ClassGroup.mk0_surjective c)
  have hdet_eq : periodIdeal P cl * 𝔞.1 ^ 2 = toPrincipalIdeal (𝓞 F) F γ.det * periodIdeal P cl' := by
    have hdet := congrArg Matrix.GeneralLinearGroup.det hdecomp
    have h1 : (componentRep P cl).det = P.ϖ cl := by
      simp [componentRep, diagGL, TauCeti.det_diagGL, Fin.prod_univ_two]
    have h2 : (componentRep P cl').det = P.ϖ cl' := by
      simp [componentRep, diagGL, TauCeti.det_diagGL, Fin.prod_univ_two]
    have h3 : (scalarGL (primeToIdele (𝔫₁ * 𝔫₂) 𝔞)).det = (primeToIdele (𝔫₁ * 𝔫₂) 𝔞) ^ 2 := by
      ext1; simp [scalarGL, sq]
    have h4' : FiniteAdeleRing.toFractionalIdeal (diagEmb γ).det =
        toPrincipalIdeal (𝓞 F) F γ.det := by
      rw [diagEmb, Matrix.GeneralLinearGroup.map_det]
      exact FiniteAdeleRing.toFractionalIdeal_unitEmbedding γ.det
    have hu_det : FiniteAdeleRing.toFractionalIdeal u.det = 1 :=
      (FiniteAdeleRing.ker_toFractionalIdeal (R := 𝓞 F) (K := F)).ge
        (det_K1 (𝔫₁ * 𝔫₂) ▸ Subgroup.mem_map_of_mem _ hu)
    have htf := congrArg FiniteAdeleRing.toFractionalIdeal hdet
    simp only [map_mul, h1, h2, h3, h4', map_pow, P.toFractionalIdeal_ϖ,
      toFractionalIdeal_primeToIdele, hu_det, mul_one] at htf
    exact htf
  have hNper : ∀ c : NarrowClassGroup F,
      N (periodIdeal P c) = (N (P.t c))⁻¹ * ((Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ) : ℝ)⁻¹ :=
    fun c ↦ by simp only [N]; rw [absNorm_periodIdeal]; push_cast; rfl
  have hdiff_ne : ((Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ) : ℝ) ≠ 0 := fun h0 ↦ by
    have h := hNper cl
    rw [h0, inv_zero, mul_zero] at h
    exact (hNpos (periodIdeal P cl)).ne' h
  have hdet_norm : |(Algebra.norm ℚ ((γ⁻¹).det : F) : ℝ)| =
      N (P.t cl) * (N (P.t cl'))⁻¹ * (N 𝔞.1 ^ 2)⁻¹ := by
    have hNdet := congrArg N hdet_eq
    rw [hNmul, hNmul, show N (𝔞.1 ^ 2) = N 𝔞.1 ^ 2 by rw [sq, hNmul, sq],
      show N (toPrincipalIdeal (𝓞 F) F γ.det) = |(Algebra.norm ℚ (γ.det : F) : ℝ)| by
        simp only [N, coe_toPrincipalIdeal, absNorm_spanSingleton_eq]; push_cast; rfl,
      hNper cl, hNper cl'] at hNdet
    have hnorm_inv : Algebra.norm ℚ ((γ⁻¹).det : F) = (Algebra.norm ℚ (γ.det : F))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by
        rw [← map_mul, map_inv, Units.val_inv_eq_inv_val, inv_mul_cancel₀ γ.det.ne_zero, map_one])
    have hinv_det : |(Algebra.norm ℚ ((γ⁻¹).det : F) : ℝ)| =
        |(Algebra.norm ℚ (γ.det : F) : ℝ)|⁻¹ := by
      rw [hnorm_inv, Rat.cast_inv, abs_inv]
    have hγne : |(Algebra.norm ℚ (γ.det : F) : ℝ)| ≠ 0 := by
      rw [abs_ne_zero, Rat.cast_ne_zero]
      exact (Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr γ.det.ne_zero
    rw [hinv_det]
    field_simp [hγne, (hNpos (P.t cl)).ne', (hNpos (P.t cl')).ne', (hNpos 𝔞.1).ne', hdiff_ne] at hNdet ⊢
    linarith
  have hM_norm : N M = (N (P.t cl))⁻¹ * N (P.t cl') * N 𝔞.1 := by
    simp only [M, hNmul, hNinv, hNper]
    field_simp [(hNpos (P.t cl)).ne', (hNpos (P.t cl')).ne', hdiff_ne]
  have hterm : ∀ (c : ClassGroup (𝓞 F)) (z : HilbertHalfSpace F),
      automorphyFactorSpectral k s γ⁻¹ z *
        (((N (wideClassRep (e c)) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
          heckeEisClassSum P k χ₁ χ₂ cl' (wideClassRep (e c)) (γ⁻¹ • z) s) =
      detNormFactor k γ⁻¹ * (((|(Algebra.norm ℚ ((γ⁻¹).det : F) : ℝ)| : ℝ) : ℂ) ^ s) *
        (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂ (rayClassMk (narrowRayModulus (𝔫₁ * 𝔫₂)) 𝔞) : ℂ) *
        (((N (wideClassRep c * M) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
          heckeEisClassSum P k χ₁ χ₂ cl (wideClassRep c) z s) := by
    intro c z
    let 𝔯 := wideClassRep c
    let 𝔯' := 𝔯 * M
    obtain ⟨x, hx⟩ := (FractionalIdeal.isPrincipal_iff _).mp
      ((ClassGroup.mk_eq_one_iff (R := 𝓞 F) (K := F) (I := wideClassRep (e c) * 𝔯'⁻¹)).mp <| by
        rw [map_mul, map_inv, hwide_mk, map_mul, hwide_mk]; simp [e])
    have hx0 : x ≠ 0 := fun h0 ↦
      Units.ne_zero (wideClassRep (e c) * 𝔯'⁻¹) (by rw [hx, h0, map_zero])
    let μ : Fˣ := Units.mk0 x hx0
    have hrep_eq : wideClassRep (e c) = toPrincipalIdeal (𝓞 F) F μ * 𝔯' := Units.ext <| by
      have hx' : (wideClassRep (e c) : FractionalIdeal (𝓞 F)⁰ F) *
          ((𝔯'⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) =
          FractionalIdeal.spanSingleton (𝓞 F)⁰ (μ : F) := by
        simpa [μ, Units.val_mul] using hx
      have hmul := congrArg (· * (𝔯' : FractionalIdeal (𝓞 F)⁰ F)) hx'
      rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one] at hmul
      rw [hmul, Units.val_mul (toPrincipalIdeal (𝓞 F) F μ) 𝔯', coe_toPrincipalIdeal]
    have hNrep : N (wideClassRep (e c)) = |(Algebra.norm ℚ (μ : F) : ℝ)| * N 𝔯' := by
      rw [hrep_eq, hNmul]
      congr 1
      simp only [N, coe_toPrincipalIdeal, absNorm_spanSingleton_eq]; push_cast; rfl
    have hscale := heckeEisClassSum_scale_principal P hk χ₁ χ₂ hsgn cl' 𝔯' μ (γ⁻¹ • z) hs
    have hdiam := congrFun (heckeEisClassSum_diamond_slash P hk χ₁ χ₂ hsgn cl 𝔞 hγ hu hdecomp 𝔯 hs) z
    dsimp only [slashSpectral] at hdiam
    rw [show 𝔯 * periodIdeal P cl * (periodIdeal P cl')⁻¹ * 𝔞.1 = 𝔯' from by dsimp [𝔯', M]; ac_rfl] at hdiam
    rw [hNrep, hcpow_mul (abs_nonneg _), mul_assoc,
      mul_left_comm (((|(Algebra.norm ℚ (μ : F) : ℝ)| : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s)),
      hrep_eq, hscale, mul_left_comm (automorphyFactorSpectral k s γ⁻¹ z), hdiam]
    ring
  have hfac : (heckeEisConst P k 𝔫₁ 𝔫₂ cl' *
      ((N (P.t cl') : ℂ) ^ (-s))) *
      (detNormFactor k γ⁻¹ * (((|(Algebra.norm ℚ ((γ⁻¹).det : F) : ℝ)| : ℝ) : ℂ) ^ s)) *
      ((N M : ℂ) ^ ((k : ℂ) + 2 * s)) =
      heckeEisConst P k 𝔫₁ 𝔫₂ cl * ((N (P.t cl) : ℂ) ^ (-s)) := by
    have hdet_pos : 0 < |(Algebra.norm ℚ ((γ⁻¹).det : F) : ℝ)| := by
      rw [hdet_norm]
      exact mul_pos (mul_pos (hNpos (P.t cl)) (inv_pos.mpr (hNpos (P.t cl'))))
        (inv_pos.mpr (pow_pos (hNpos 𝔞.1) 2))
    have hdn : detNormFactor k γ⁻¹ * (((|(Algebra.norm ℚ ((γ⁻¹).det : F) : ℝ)| : ℝ) : ℂ) ^ s) =
        ((|(Algebra.norm ℚ ((γ⁻¹).det : F) : ℝ)| : ℝ) : ℂ) ^ ((k : ℂ) / 2 + s) := by
      rw [detNormFactor, Complex.ofReal_cpow (abs_nonneg _), Complex.ofReal_div,
        Complex.ofReal_intCast, Complex.ofReal_ofNat,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hdet_pos.ne')]
    have hnf_eq : ∀ c : NarrowClassGroup F,
        normFactor P k c * ((N (P.t c) : ℂ) ^ (-s)) =
          ((N (P.t c) : ℂ) ^ (-(k : ℂ) / 2 - s)) := fun c ↦ by
      rw [normFactor, Complex.ofReal_cpow (hNpos (P.t c)).le, Complex.ofReal_div,
        Complex.ofReal_neg, Complex.ofReal_intCast, Complex.ofReal_ofNat,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hNpos (P.t c)).ne')]
      rfl
    have hdet_cpow : ((|(Algebra.norm ℚ ((γ⁻¹).det : F) : ℝ)| : ℝ) : ℂ) ^ ((k : ℂ) / 2 + s) =
        ((N (P.t cl) : ℂ) ^ ((k : ℂ) / 2 + s)) *
          ((N (P.t cl') : ℂ) ^ (-((k : ℂ) / 2 + s))) *
          ((N 𝔞.1 : ℂ) ^ (-((k : ℂ) + 2 * s))) := by
      rw [hdet_norm,
        hcpow_mul (mul_nonneg (hNpos (P.t cl)).le (inv_nonneg.mpr (hNpos (P.t cl')).le)),
        hcpow_mul (hNpos (P.t cl)).le,
        hcpow_inv (hNpos (P.t cl')),
        hcpow_inv (pow_pos (hNpos 𝔞.1) 2),
        sq, hcpow_mul (hNpos 𝔞.1).le,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hNpos 𝔞.1).ne')]
      congr 2; ring
    have hM_cpow : (N M : ℂ) ^ ((k : ℂ) + 2 * s) =
        ((N (P.t cl) : ℂ) ^ (-((k : ℂ) + 2 * s))) *
          ((N (P.t cl') : ℂ) ^ ((k : ℂ) + 2 * s)) *
          ((N 𝔞.1 : ℂ) ^ ((k : ℂ) + 2 * s)) := by
      rw [hM_norm,
        hcpow_mul (mul_nonneg (inv_nonneg.mpr (hNpos (P.t cl)).le) (hNpos (P.t cl')).le),
        hcpow_mul (inv_nonneg.mpr (hNpos (P.t cl)).le),
        hcpow_inv (hNpos (P.t cl))]
    have hconst_split : ∀ c : NarrowClassGroup F,
        heckeEisConst P k 𝔫₁ 𝔫₂ c * ((N (P.t c) : ℂ) ^ (-s)) =
          (heckeEisConst P k 𝔫₁ 𝔫₂ cl / normFactor P k cl) *
            (normFactor P k c * ((N (P.t c) : ℂ) ^ (-s))) := fun c ↦ by
      have hne : normFactor P k cl ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.rpow_pos_of_pos (hNpos (P.t cl)) _).ne'
      simp only [heckeEisConst]
      rw [mul_div_right_comm _ (normFactor P k c), mul_assoc, div_div,
        mul_div_mul_right _ _ hne]
    rw [hconst_split cl', hconst_split cl, hnf_eq cl', hnf_eq cl, hdn, hdet_cpow, hM_cpow]
    have hcl_pow : (N (P.t cl) : ℂ) ^ ((k : ℂ) / 2 + s) * (N (P.t cl) : ℂ) ^ (-((k : ℂ) + 2 * s)) =
        (N (P.t cl) : ℂ) ^ (-(k : ℂ) / 2 - s) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hNpos (P.t cl)).ne')]; congr 1; ring
    have hcl'_pow : (N (P.t cl') : ℂ) ^ (-(k : ℂ) / 2 - s) * (N (P.t cl') : ℂ) ^ (-((k : ℂ) / 2 + s)) *
        (N (P.t cl') : ℂ) ^ ((k : ℂ) + 2 * s) = 1 := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hNpos (P.t cl')).ne'),
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hNpos (P.t cl')).ne')]
      convert Complex.cpow_zero (N (P.t cl') : ℂ) using 2; ring
    have ha_pow : (N 𝔞.1 : ℂ) ^ (-((k : ℂ) + 2 * s)) * (N 𝔞.1 : ℂ) ^ ((k : ℂ) + 2 * s) = 1 := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hNpos 𝔞.1).ne')]
      convert Complex.cpow_zero (N 𝔞.1 : ℂ) using 2; ring
    calc (heckeEisConst P k 𝔫₁ 𝔫₂ cl / normFactor P k cl) * (N (P.t cl') : ℂ) ^ (-(k : ℂ) / 2 - s) *
          ((N (P.t cl) : ℂ) ^ ((k : ℂ) / 2 + s) * (N (P.t cl') : ℂ) ^ (-((k : ℂ) / 2 + s)) *
            (N 𝔞.1 : ℂ) ^ (-((k : ℂ) + 2 * s))) *
          ((N (P.t cl) : ℂ) ^ (-((k : ℂ) + 2 * s)) * (N (P.t cl') : ℂ) ^ ((k : ℂ) + 2 * s) *
            (N 𝔞.1 : ℂ) ^ ((k : ℂ) + 2 * s))
        = (heckeEisConst P k 𝔫₁ 𝔫₂ cl / normFactor P k cl) *
            ((N (P.t cl) : ℂ) ^ ((k : ℂ) / 2 + s) * (N (P.t cl) : ℂ) ^ (-((k : ℂ) + 2 * s))) *
            ((N (P.t cl') : ℂ) ^ (-(k : ℂ) / 2 - s) * (N (P.t cl') : ℂ) ^ (-((k : ℂ) / 2 + s)) *
              (N (P.t cl') : ℂ) ^ ((k : ℂ) + 2 * s)) *
            ((N 𝔞.1 : ℂ) ^ (-((k : ℂ) + 2 * s)) * (N 𝔞.1 : ℂ) ^ ((k : ℂ) + 2 * s)) := by ring
      _ = _ := by rw [hcl_pow, hcl'_pow, ha_pow, mul_one, mul_one]
  ext z
  dsimp only [slashSpectral, heckeEisRawS]
  simp_rw [finsum_eq_sum_of_fintype]
  rw [mul_left_comm (automorphyFactorSpectral k s γ⁻¹ z)]
  have h1 : automorphyFactorSpectral k s γ⁻¹ z *
      ∑ c : ClassGroup (𝓞 F),
        ((N (wideClassRep c) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
          heckeEisClassSum P k χ₁ χ₂ cl' (wideClassRep c) (γ⁻¹ • z) s =
      detNormFactor k γ⁻¹ * (((|(Algebra.norm ℚ ((γ⁻¹).det : F) : ℝ)| : ℝ) : ℂ) ^ s) *
        (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂ (rayClassMk (narrowRayModulus (𝔫₁ * 𝔫₂)) 𝔞) : ℂ) *
        ((N M : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
        ∑ c : ClassGroup (𝓞 F),
          ((N (wideClassRep c) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
            heckeEisClassSum P k χ₁ χ₂ cl (wideClassRep c) z s := by
    rw [← Equiv.sum_comp e, Finset.mul_sum, Finset.sum_congr rfl fun c _ ↦ hterm c z,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hNmul, hcpow_mul (hNpos (wideClassRep c)).le]
    ring
  rw [h1]
  calc heckeEisConst P k 𝔫₁ 𝔫₂ cl' * (N (P.t cl') : ℂ) ^ (-s) * rayCharGaussSum χ₂ *
        (detNormFactor k γ⁻¹ * (((|(Algebra.norm ℚ ((γ⁻¹).det : F) : ℝ)| : ℝ) : ℂ) ^ s) *
          (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂ (rayClassMk (narrowRayModulus (𝔫₁ * 𝔫₂)) 𝔞) : ℂ) *
          ((N M : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
          ∑ c : ClassGroup (𝓞 F),
            ((N (wideClassRep c) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
              heckeEisClassSum P k χ₁ χ₂ cl (wideClassRep c) z s)
      = (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂ (rayClassMk (narrowRayModulus (𝔫₁ * 𝔫₂)) 𝔞) : ℂ) *
          (heckeEisConst P k 𝔫₁ 𝔫₂ cl' * (N (P.t cl') : ℂ) ^ (-s) *
            (detNormFactor k γ⁻¹ * (((|(Algebra.norm ℚ ((γ⁻¹).det : F) : ℝ)| : ℝ) : ℂ) ^ s)) *
            ((N M : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s)) *
          rayCharGaussSum χ₂ *
          ∑ c : ClassGroup (𝓞 F), ((N (wideClassRep c) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
            heckeEisClassSum P k χ₁ χ₂ cl (wideClassRep c) z s := by ring
    _ = _ := by rw [hfac]; ring

end Lib.HilbertModularForms
