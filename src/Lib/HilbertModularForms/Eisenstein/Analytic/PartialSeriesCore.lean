module

public import Lib.HilbertModularForms.Analytic.HalfSpace
public import Mathlib.RingTheory.FractionalIdeal.Norm
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.ModularForms.Hilbert.CuspUnits

/-!
# Hecke–Eisenstein partial series core definitions and algebraic invariances

Defines `eisUnits`, `diagUnitAction`, `diagUnitActionF`, `inCosetPair`, `idealCovolume`,
`eisTerm`, `automorphyFactorSpectral`, `slashSpectral`, `partialEis`, `innerLatticeSum`,
`xiIntegral`, `archFourierCoeff`, and proves unit finite-index, unit invariance, and `GL₂⁺(F)`
spectral slash equivariance of `eisTerm`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- Congruence unit subgroup `U = {u ∈ 𝓞_Fˣ : u ≡ 1 (mod 𝔫), (N u)^k = 1}` (DK21 §4). -/
def eisUnits (𝔫 : (Ideal (𝓞 F))⁰) (k : ℤ) : Subgroup (𝓞 F)ˣ where
  carrier := {u | ((u : 𝓞 F) - 1 ∈ 𝔫.1) ∧ (Algebra.norm ℚ ((u : 𝓞 F) : F)) ^ k = 1}
  one_mem' := ⟨by simp, by simp⟩
  mul_mem' {u v} hu hv := ⟨by
    have h : ((u * v : (𝓞 F)ˣ) : 𝓞 F) - 1 = (u : 𝓞 F) * ((v : 𝓞 F) - 1) + ((u : 𝓞 F) - 1) := by
      simp; ring
    exact h ▸ 𝔫.1.add_mem (𝔫.1.mul_mem_left _ hv.1) hu.1,
    by simp [map_mul, mul_zpow, hu.2, hv.2]⟩
  inv_mem' {u} hu := ⟨by
    have h1 : ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * (u : 𝓞 F) = 1 := by simp
    have h : ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 = -((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * ((u : 𝓞 F) - 1) := by
      linear_combination h1
    exact h ▸ 𝔫.1.mul_mem_left _ hu.1,
    by
      have h1 : (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * (((u : (𝓞 F)ˣ) : 𝓞 F) : F) = 1 := by
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      have hnorm : Algebra.norm ℚ (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) *
          Algebra.norm ℚ (((u : (𝓞 F)ˣ) : 𝓞 F) : F) = 1 := by rw [← map_mul, h1, map_one]
      rw [eq_inv_of_mul_eq_one_left hnorm, inv_zpow, hu.2, inv_one]⟩

/-- Diagonal multiplicative action of a unit subgroup `U ≤ 𝓞_Fˣ` on `F × F`. -/
@[instance_reducible]
def diagUnitAction (U : Subgroup (𝓞 F)ˣ) : MulAction U (F × F) where
  smul ε p := (((ε.1 : 𝓞 F) : F) * p.1, ((ε.1 : 𝓞 F) : F) * p.2)
  one_smul p := by ext <;> change ((1 : (𝓞 F)ˣ) : F) * _ = _ <;> simp
  mul_smul ε₁ ε₂ p := by
    ext <;> change (((ε₁.1 * ε₂.1 : (𝓞 F)ˣ) : 𝓞 F) : F) * _ =
      (((ε₁.1 : 𝓞 F) : F) * (((ε₂.1 : 𝓞 F) : F) * _)) <;> simp [mul_assoc]

/-- Multiplicative action of a unit subgroup `U ≤ 𝓞_Fˣ` on `F`. -/
@[instance_reducible]
def diagUnitActionF (U : Subgroup (𝓞 F)ˣ) : MulAction U F where
  smul ε x := ((ε.1 : 𝓞 F) : F) * x
  one_smul x := by change ((1 : (𝓞 F)ˣ) : F) * x = x; simp
  mul_smul ε₁ ε₂ x := by
    change (((ε₁.1 * ε₂.1 : (𝓞 F)ˣ) : 𝓞 F) : F) * x =
      (((ε₁.1 : 𝓞 F) : F) * (((ε₂.1 : 𝓞 F) : F) * x)); simp [mul_assoc]

/-- Coset membership predicate `(u, v) ∈ (u₀ + L₁) × (v₀ + L₂)`. -/
def inCosetPair (L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u₀ v₀ : F) (p : F × F) : Prop :=
  p.1 - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) ∧ p.2 - v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F)

/-- Euclidean covolume `N(L) √|d_F|` of a fractional ideal `L ⊆ F ⊗ ℝ`. -/
def idealCovolume (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : ℝ :=
  ((FractionalIdeal.absNorm (L : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) *
    Real.sqrt |(NumberField.discr F : ℝ)|

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- Single Eisenstein term `∏_w (u_w z_w + v_w)^{-k} |u_w z_w + v_w|^{-2s}` (`0` at `(0, 0)`). -/
def eisTerm (k : ℤ) (s : ℂ) (u v : F) (z : HilbertHalfSpace F) : ℂ :=
  open Classical in
  if u = 0 ∧ v = 0 then 0
  else ∏ w : InfinitePlace F,
    let ζ : ℂ := (realEmb w u : ℂ) * (z w : ℂ) + (realEmb w v : ℂ)
    ζ ^ (-k) * ((‖ζ‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)

/-- Spectral weight-`(k, s)` automorphy factor `|N det γ|^{k/2 + s} ∏_w (c_w z_w + d_w)^{-k} |·|^{-2s}`. -/
def automorphyFactorSpectral (k : ℤ) (s : ℂ) (γ : GL (Fin 2) F) (z : HilbertHalfSpace F) : ℂ :=
  detNormFactor k γ * (((|(Algebra.norm ℚ (γ.det : F) : ℝ)| : ℝ) : ℂ) ^ s) *
    ∏ w : InfinitePlace F,
      let d := UpperHalfPlane.denom (toGLReal w γ) (z w)
      d ^ (-k) * ((‖d‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)

/-- Spectral weight-`(k, s)` slash operator `(φ |_{k,s} γ)(z)`. -/
def slashSpectral (k : ℤ) (s : ℂ) (γ : GL (Fin 2) F) (φ : HilbertHalfSpace F → ℂ) :
    HilbertHalfSpace F → ℂ :=
  fun z ↦ automorphyFactorSpectral k s γ z * φ (γ • z)

/-- Partial Hecke–Eisenstein series `∑_{(u,v) ≡ (u₀,v₀) (mod L₁ × L₂) / U} eisTerm k s u v z`. -/
def partialEis (k : ℤ) (U : Subgroup (𝓞 F)ˣ) (L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (u₀ v₀ : F) (z : HilbertHalfSpace F) (s : ℂ) : ℂ :=
  letI : MulAction U (F × F) := diagUnitAction U
  open Classical in
  ∑' q : Quotient (MulAction.orbitRel U (F × F)),
    if inCosetPair L₁ L₂ u₀ v₀ (Quotient.out q) then
      eisTerm k s (Quotient.out q).1 (Quotient.out q).2 z
    else 0

/-- Inner lattice sum `∑_{v ∈ L₂} eisTerm k s u (v₀ + v) z` for fixed `u ≠ 0`. -/
def innerLatticeSum (k : ℤ) (L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u v₀ : F)
    (z : HilbertHalfSpace F) (s : ℂ) : ℂ :=
  ∑' v : (L₂ : FractionalIdeal (𝓞 F)⁰ F), eisTerm k s u (v₀ + v.1) z

/-- One-dimensional archimedean Fourier integral `ξ(y, t; k + s, s)` (Shimura 1978 §3). -/
def xiIntegral (k : ℤ) (s : ℂ) (y t : ℝ) : ℂ :=
  ∫ x : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I) ^ (-k) *
    (((x ^ (2 : ℕ) + y ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)) *
    Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ))

/-- Product of archimedean Fourier integrals with horizontal phase `e^{2πi ∑_w u_w t_w Re(z_w)}`. -/
def archFourierCoeff (k : ℤ) (s : ℂ) (u t : F) (z : HilbertHalfSpace F) : ℂ :=
  (∏ w : InfinitePlace F, xiIntegral k s (realEmb w u * (z w).im) (realEmb w t)) *
    Complex.exp (2 * Real.pi * Complex.I *
      ∑ w : InfinitePlace F, (realEmb w (u * t) : ℂ) * ((z w).re : ℂ))

theorem prod_realEmb_eq_norm (x : F) :
    ∏ w : InfinitePlace F, realEmb w x = (Algebra.norm ℚ x : ℝ) := by
  have h : ((∏ w : InfinitePlace F, realEmb w x : ℝ) : ℂ) = ((Algebra.norm ℚ x : ℚ) : ℂ) := by
    rw [Complex.ofReal_prod, ← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ x),
      Algebra.norm_eq_prod_embeddings ℚ ℂ x,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x)
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) (fun _ ↦ rfl)]
    exact Fintype.prod_bijective InfinitePlace.embedding ⟨InfinitePlace.embedding_injective F,
      fun φ ↦ ⟨InfinitePlace.mk φ,
        InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩ _ _
      fun w ↦ by simp [realEmb, InfinitePlace.embedding_of_isReal_apply]
  exact_mod_cast h

theorem prod_ofReal_cpow {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (z : ℂ) :
    ∏ i ∈ S, ((f i : ℝ) : ℂ) ^ z = ((∏ i ∈ S, f i : ℝ) : ℂ) ^ z := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ← Complex.ofReal_mul_cpow (hf a (Finset.mem_insert_self a s)), Complex.ofReal_mul]

theorem norm_eisTerm_factor_eq {k : ℤ} {s : ℂ} {ζ : ℂ} (hζ : ζ ≠ 0) :
    ‖ζ ^ (-k) * ((‖ζ‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)‖ = ‖ζ‖ ^ (-(2 * s.re + (k : ℝ))) := by
  have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  rw [norm_mul, norm_zpow, Complex.norm_cpow_eq_rpow_re_of_pos (sq_pos_of_pos hpos),
    Complex.neg_re, ← Real.rpow_natCast ‖ζ‖ 2, ← Real.rpow_mul hpos.le,
    ← Real.rpow_intCast ‖ζ‖ (-k), ← Real.rpow_add hpos]
  congr 1; push_cast; ring

omit [NumberField.IsTotallyReal F] in
theorem eisUnits_finiteIndex (𝔫 : (Ideal (𝓞 F))⁰) (k : ℤ) : (eisUnits 𝔫 k).FiniteIndex := by
  have h𝔫 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  have := TauCeti.HilbertCusp.finiteIndex_cuspUnitsOne h𝔫 h𝔫
  refine Subgroup.finiteIndex_of_le (H := NumberField.totallyPositiveIntegerUnits ⊓
    TauCeti.HilbertCusp.cuspUnitsOne 𝔫.1 𝔫.1) fun u hu ↦ ?_
  rw [Subgroup.mem_inf, NumberField.mem_totallyPositiveIntegerUnits,
    TauCeti.HilbertCusp.mem_cuspUnitsOne, inf_idem] at hu
  have hnormZ : Algebra.norm ℤ (u : 𝓞 F) = 1 :=
    Units.norm_eq_one_of_isTotallyPositive u hu.1
  have hnormQ : Algebra.norm ℚ ((u : 𝓞 F) : F) = 1 := by
    rw [← Algebra.coe_norm_int (K := F) (u : 𝓞 F), hnormZ, Int.cast_one]
  exact ⟨hu.2, by rw [hnormQ, one_zpow]⟩

theorem eisTerm_unit_smul {k : ℤ} {ε : (𝓞 F)ˣ} (hε : (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    (s : ℂ) (u v : F) (z : HilbertHalfSpace F) :
    eisTerm k s (((ε : 𝓞 F) : F) * u) (((ε : 𝓞 F) : F) * v) z = eisTerm k s u v z := by
  classical
  have he : ((ε : 𝓞 F) : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ε.ne_zero
  simp only [eisTerm, mul_eq_zero, he, false_or]
  split_ifs with h0
  · rfl
  · have hprod_k : ∏ w : InfinitePlace F, (realEmb w ((ε : 𝓞 F) : F) : ℂ) ^ (-k) = 1 := by
      let powHom : ℂ →* ℂ :=
        { toFun := (· ^ (-k)), map_one' := one_zpow _, map_mul' := fun a b ↦ mul_zpow a b (-k) }
      change ∏ w : InfinitePlace F, powHom (realEmb w ((ε : 𝓞 F) : F) : ℂ) = 1
      rw [← map_prod powHom (fun w : InfinitePlace F ↦ (realEmb w ((ε : 𝓞 F) : F) : ℂ)) Finset.univ]
      change (∏ w : InfinitePlace F, (realEmb w ((ε : 𝓞 F) : F) : ℂ)) ^ (-k) = 1
      rw [← Complex.ofReal_prod, prod_realEmb_eq_norm, zpow_neg, inv_eq_one]
      exact_mod_cast hε
    have hprod_s : ∏ w : InfinitePlace F, ((realEmb w ((ε : 𝓞 F) : F) ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s) = 1 := by
      rw [prod_ofReal_cpow Finset.univ _ (fun _ _ ↦ sq_nonneg _), Finset.prod_pow,
        prod_realEmb_eq_norm]
      rcases Int.isUnit_iff.mp (ε.isUnit.map (Algebra.norm ℤ)) with h1 | h1 <;>
        simp [← Algebra.coe_norm_int (K := F) (ε : 𝓞 F), h1]
    have hterm : ∀ w : InfinitePlace F,
        ((realEmb w (((ε : 𝓞 F) : F) * u) : ℂ) * (z w : ℂ) +
            (realEmb w (((ε : 𝓞 F) : F) * v) : ℂ)) ^ (-k) *
          ((‖(realEmb w (((ε : 𝓞 F) : F) * u) : ℂ) * (z w : ℂ) +
            (realEmb w (((ε : 𝓞 F) : F) * v) : ℂ)‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s) =
        ((realEmb w ((ε : 𝓞 F) : F) : ℂ) ^ (-k) *
            ((realEmb w ((ε : 𝓞 F) : F) ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)) *
          (((realEmb w u : ℂ) * (z w : ℂ) + (realEmb w v : ℂ)) ^ (-k) *
            ((‖(realEmb w u : ℂ) * (z w : ℂ) + (realEmb w v : ℂ)‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)) := by
      intro w
      set ζ : ℂ := (realEmb w u : ℂ) * (z w : ℂ) + (realEmb w v : ℂ)
      set c : ℝ := realEmb w ((ε : 𝓞 F) : F)
      have hζ : (realEmb w (((ε : 𝓞 F) : F) * u) : ℂ) * (z w : ℂ) +
          (realEmb w (((ε : 𝓞 F) : F) * v) : ℂ) = (c : ℂ) * ζ := by
        simp [c, ζ, map_mul]; ring
      rw [hζ, mul_zpow, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Complex.ofReal_mul, Complex.ofReal_mul_cpow (sq_nonneg c)]
      ring
    simp_rw [hterm, Finset.prod_mul_distrib, hprod_k, hprod_s, mul_one, one_mul]

theorem automorphyFactorSpectral_zero (k : ℤ) (γ : GL (Fin 2) F) (z : HilbertHalfSpace F) :
    automorphyFactorSpectral k 0 γ z = automorphyFactor k γ z := by
  simp [automorphyFactorSpectral, automorphyFactor]

theorem slashSpectral_zero (k : ℤ) (γ : GL (Fin 2) F) (φ : HilbertHalfSpace F → ℂ) :
    slashSpectral k 0 γ φ = slash k γ φ := by
  ext z; simp [slashSpectral, slash, automorphyFactorSpectral_zero]

theorem eisTerm_slashSpectral (k : ℤ) (s : ℂ) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (u v : F) (z : HilbertHalfSpace F) :
    slashSpectral k s γ (eisTerm k s u v) z =
      detNormFactor k γ * (((|(Algebra.norm ℚ (γ.det : F) : ℝ)| : ℝ) : ℂ) ^ s) *
        eisTerm k s
          (u * (γ : Matrix (Fin 2) (Fin 2) F) 0 0 + v * (γ : Matrix (Fin 2) (Fin 2) F) 1 0)
          (u * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 + v * (γ : Matrix (Fin 2) (Fin 2) F) 1 1) z := by
  classical
  let u' : F := u * (γ : Matrix (Fin 2) (Fin 2) F) 0 0 + v * (γ : Matrix (Fin 2) (Fin 2) F) 1 0
  let v' : F := u * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 + v * (γ : Matrix (Fin 2) (Fin 2) F) 1 1
  have hzero : (u = 0 ∧ v = 0) ↔ (u' = 0 ∧ v' = 0) := by
    refine ⟨fun ⟨hu, hv⟩ ↦ by simp [u', v', hu, hv], fun ⟨hu', hv'⟩ ↦ ?_⟩
    have hM : (γ : Matrix (Fin 2) (Fin 2) F) * ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h00 := congr_fun (congr_fun hM 0) 0
    have h01 := congr_fun (congr_fun hM 0) 1
    have h10 := congr_fun (congr_fun hM 1) 0
    have h11 := congr_fun (congr_fun hM 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, ↓reduceIte,
      Fin.isValue, Fin.reduceEq] at h00 h01 h10 h11
    constructor
    · linear_combination ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 * hu' +
        ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 * hv' - u * h00 - v * h10
    · linear_combination ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 * hu' +
        ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 * hv' - u * h01 - v * h11
  simp only [slashSpectral, automorphyFactorSpectral, eisTerm]
  change _ * (if u = 0 ∧ v = 0 then 0 else _) = _ * (if u' = 0 ∧ v' = 0 then 0 else _)
  split_ifs with h1 h2 h3
  · simp
  · exact absurd (hzero.mp h1) h2
  · exact absurd (hzero.mpr h3) h1
  · rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    set d := UpperHalfPlane.denom (toGLReal w γ) (z w)
    set ζ := (realEmb w u : ℂ) * ((γ • z) w : ℂ) + (realEmb w v : ℂ)
    set ζ' := (realEmb w u' : ℂ) * (z w : ℂ) + (realEmb w v' : ℂ)
    have hdζ : d * ζ = ζ' := by
      have hsmul : ((γ • z) w : ℂ) = UpperHalfPlane.num (toGLReal w γ) (z w) / d := by
        rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hγ w)]
      dsimp only [ζ]
      rw [hsmul, mul_add, mul_left_comm, mul_div_cancel₀ _ (UpperHalfPlane.denom_ne_zero _ _)]
      simp only [d, ζ', u', v', UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal,
        Matrix.GeneralLinearGroup.map_apply,
        Complex.ofReal_add, Complex.ofReal_mul, map_add, map_mul]
      ring
    rw [show d ^ (-k) * ((‖d‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s) *
        (ζ ^ (-k) * ((‖ζ‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)) =
      (d * ζ) ^ (-k) * (((‖d‖ ^ (2 : ℕ) * ‖ζ‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)) by
        rw [mul_zpow, Complex.ofReal_mul, Complex.ofReal_mul_cpow (sq_nonneg _)]; ring,
      hdζ, ← mul_pow, ← norm_mul, hdζ]

end TotallyReal

end Lib.HilbertModularForms
