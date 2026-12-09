module

public import Lib.HilbertModularForms.Eisenstein.WkCoeff
public import Lib.HilbertModularForms.Interface.CuspLabels
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Silliman.CuspHelper
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Diagonal Restriction Level and Explicit Dyadic Cusp `γ = [[1, 0], [2^b, 1]]`

Constructs `PolarizationData F` with `P.t 1 = 1` (`periodIdeal P 1 = 𝔡_F⁻¹`), defines the
integral different `diffIdeal P hP` and the explicit lower-triangular matrix `gammaLowerTwoPow b`,
and proves `exists_diag_level_and_cusp`: for `𝔫 = wkLevel 𝔠 T ∅ .one`, there exist `b ≥ 1` and
odd `M' ≥ 5` with `2^b * M' ∈ 𝔡_F * 𝔫` and `(gammaLowerCuspRep b).toCusp P 𝔫 ∈ CuspPUnram 2 𝔫 \ CInftySet 𝔫 𝔫`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields Lib.HilbertModularForms Lib.HilbertModularForms.Silliman
open scoped Matrix MatrixGroups nonZeroDivisors NumberField

section PolarizationAndLevel

variable {F : Type} [Field F] [NumberField F]

/-- Every number field admits `PolarizationData F` with `P.t 1 = 1` (so `periodIdeal P 1 = 𝔡_F⁻¹`
and `normFactor P k 1 = 1`). -/
theorem exists_polarizationData_t_one : ∃ P : PolarizationData F, P.t 1 = 1 := by
  classical
  choose t₀ ht₀ using fun c : NarrowClassGroup F ↦ NarrowClassGroup.mk_surjective c
  let t : NarrowClassGroup F → (FractionalIdeal (𝓞 F)⁰ F)ˣ := fun c ↦ if c = 1 then 1 else t₀ c
  have hmk : ∀ c, NarrowClassGroup.mk (t c) = c := fun c ↦ by
    dsimp only [t]; split_ifs with hc
    · subst hc; exact map_one _
    · exact ht₀ c
  choose ϖ hϖ using fun c : NarrowClassGroup F ↦
    toFractionalIdeal_surjective (TauCeti.HilbertModular.polarizationCoordinateIdeal (t c))
  exact ⟨⟨t, hmk, ϖ, hϖ⟩, by simp [t]⟩

/-- When `P.t 1 = 1`, `(1 : FractionalIdeal) ≤ periodIdeal P 1` (since `𝓞_F ⊆ 𝔡_F⁻¹`). -/
theorem one_le_periodIdeal_one (P : PolarizationData F) (hP : P.t 1 = 1) :
    (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ (periodIdeal P 1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [periodIdeal, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, hP, Units.val_one,
    inv_one, one_mul]
  intro x hx
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro y hy
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hx
  obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hy
  refine ⟨Algebra.trace ℤ (𝓞 F) (a * b), ?_⟩
  rw [Algebra.traceForm_apply, ← map_mul]
  exact Algebra.coe_trace_int (K := F) (a * b)

/-- When `P.t 1 = 1`, `((periodIdeal P 1)⁻¹ : FractionalIdeal) ≤ 1` (the different `𝔡_F` is integral). -/
theorem inv_periodIdeal_one_le_one (P : PolarizationData F) (hP : P.t 1 = 1) :
    ((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
  have h1 := one_le_periodIdeal_one P hP
  calc ((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F)
      = ((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) * 1 := (mul_one _).symm
    _ ≤ ((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) * (periodIdeal P 1 : FractionalIdeal (𝓞 F)⁰ F) :=
        mul_le_mul_right h1 _
    _ = 1 := by rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- The integral different ideal `𝔡_F = (periodIdeal P 1)⁻¹ ⊆ 𝓞_F` as an element of `(Ideal (𝓞 F))⁰`. -/
def diffIdeal (P : PolarizationData F) (hP : P.t 1 = 1) : (Ideal (𝓞 F))⁰ :=
  let J : FractionalIdeal (𝓞 F)⁰ F := ((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F)
  let I : Ideal (𝓞 F) := Submodule.comap (Algebra.linearMap (𝓞 F) F) (J : Submodule (𝓞 F) F)
  have hI : (I : FractionalIdeal (𝓞 F)⁰ F) = J := FractionalIdeal.ext fun x ↦ by
    rw [FractionalIdeal.mem_coeIdeal]
    refine ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ?_⟩
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (inv_periodIdeal_one_le_one P hP hx)
    exact ⟨a, show Algebra.linearMap (𝓞 F) F a ∈ (J : Submodule (𝓞 F) F) from by
      rwa [Algebra.linearMap_apply, ha], ha⟩
  ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦
    (Units.ne_zero (periodIdeal P 1)⁻¹) (by
      rw [Units.val_inv_eq_inv_val]
      change J = 0
      rw [← hI, h0]; rfl)⟩

theorem coe_diffIdeal (P : PolarizationData F) (hP : P.t 1 = 1) :
    ((diffIdeal P hP).1 : FractionalIdeal (𝓞 F)⁰ F) =
      ((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
  refine FractionalIdeal.ext fun x ↦ ?_
  rw [FractionalIdeal.mem_coeIdeal]
  refine ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ?_⟩
  obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (inv_periodIdeal_one_le_one P hP hx)
  exact ⟨a, show Algebra.linearMap (𝓞 F) F a ∈
    (((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) from by
    rwa [Algebra.linearMap_apply, ha], ha⟩

/-- The explicit lower-triangular matrix `γ = [[1, 0], [2^b, 1]] ∈ SL₂(ℤ)`. -/
def gammaLowerTwoPow (b : ℕ) : SL(2, ℤ) :=
  ⟨!![1, 0; (2 : ℤ) ^ b, 1], by simp [Matrix.det_fin_two]⟩

/-- `gammaLowerTwoPow b ≡ I₂ (mod 2^b)` in `SL₂(ℤ/2^bℤ)`. -/
theorem gammaLowerTwoPow_mod_eq_one (b : ℕ) :
    (gammaLowerTwoPow b : SL(2, ZMod (2 ^ b))) = 1 := by
  ext i j
  change (Int.castRingHom (ZMod (2 ^ b))) ((gammaLowerTwoPow b : Matrix (Fin 2) (Fin 2) ℤ) i j) =
    (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ b))) i j
  fin_cases i <;> fin_cases j <;> simp [gammaLowerTwoPow]
  norm_cast
  exact ZMod.natCast_self (2 ^ b)

/-- The `CuspRep F` attached to `γ = [[1, 0], [2^b, 1]]` on the `cl = 1` component. -/
def gammaLowerCuspRep (b : ℕ) : CuspRep F :=
  ⟨Matrix.SpecialLinearGroup.mapGL F (gammaLowerTwoPow b),
    by simp [mem_GL2Plus_iff], 1⟩

/-- Given `P` (`P.t 1 = 1`) and `𝔫 = 𝔠 * prodIdeal T` (`supp(𝔠) ⊆ S_2`, `T ∩ S_2 = ∅`, `T.Nonempty`),
there exist `b ≥ 1` and odd `M' ≥ 5` such that `N = 2^b * M'` lies in `𝔡_F * 𝔫`, AND
`γ = [[1, 0], [2^b, 1]]` defines a cusp in `CuspPUnram 2 𝔫 \ CInftySet 𝔫 𝔫`. -/
theorem exists_diag_level_and_cusp (P : PolarizationData F) (hP : P.t 1 = 1)
    {𝔠 : (Ideal (𝓞 F))⁰} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (h𝔠_p : ∀ v ∈ (narrowRayModulus 𝔠).support, (2 : 𝓞 F) ∈ v.asIdeal)
    (hT_p : ∀ v ∈ T, (2 : 𝓞 F) ∉ v.asIdeal)
    (hT_ne : T.Nonempty) :
    let 𝔫 := wkLevel 𝔠 T ∅ .one
    ∃ (b M' : ℕ), 1 ≤ b ∧ 5 ≤ M' ∧ Odd M' ∧
      let N := 2 ^ b * M'
      ((N : 𝓞 F) : F) ∈ ((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
        (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      (gammaLowerCuspRep (F := F) b).toCusp P 𝔫 ∈ CuspPUnram 2 𝔫 ∧
      (gammaLowerCuspRep (F := F) b).toCusp P 𝔫 ∉ CInftySet 𝔫 𝔫 := by
  intro 𝔫
  let 𝔡 := diffIdeal P hP
  let J : Ideal (𝓞 F) := (𝔡 * 𝔫).1
  have hN₀_pos : 0 < Ideal.absNorm J :=
    Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors (𝔡 * 𝔫))
  let N₀ : ℕ := Ideal.absNorm J
  have hN₀_mem : (N₀ : 𝓞 F) ∈ J := Ideal.absNorm_mem J
  let b₀ : ℕ := multiplicity 2 N₀
  let M₀ : ℕ := N₀ / 2 ^ b₀
  have h2dvd : 2 ^ b₀ ∣ N₀ := pow_multiplicity_dvd 2 N₀
  have hN₀_eq : N₀ = 2 ^ b₀ * M₀ := (Nat.mul_div_cancel' h2dvd).symm
  have hM₀_odd : Odd M₀ := by
    rw [Nat.odd_iff]
    by_contra h
    have h2 : 2 ∣ M₀ := Nat.dvd_of_mod_eq_zero (by omega)
    have hpow : 2 ^ (b₀ + 1) ∣ N₀ := by
      rw [pow_succ, hN₀_eq]; exact mul_dvd_mul_left _ h2
    have hfin : FiniteMultiplicity 2 N₀ := Nat.finiteMultiplicity_iff.mpr ⟨by omega, hN₀_pos⟩
    have hle : b₀ + 1 ≤ b₀ := (hfin.pow_dvd_iff_le_multiplicity).mp hpow
    omega
  let b : ℕ := max 1 b₀
  let M' : ℕ := 5 * M₀
  have hb1 : 1 ≤ b := le_max_left _ _
  have hM₀_pos : 0 < M₀ := by
    by_contra h0
    have hM0 : M₀ = 0 := Nat.eq_zero_of_not_pos h0
    rw [hM0, mul_zero] at hN₀_eq
    exact hN₀_pos.ne' hN₀_eq
  have hM'5 : 5 ≤ M' := by dsimp [M']; omega
  have hM'_odd : Odd M' := by
    obtain ⟨k, hk⟩ := hM₀_odd
    exact ⟨5 * k + 2, by dsimp [M']; omega⟩
  let g := cuspRepToGL P (gammaLowerCuspRep (F := F) b)
  have hg_inv : g⁻¹ = diagGL (P.ϖ 1)⁻¹ 1 * diagEmb (Matrix.SpecialLinearGroup.mapGL F (gammaLowerTwoPow b)) := by
    change (diagEmb (Matrix.SpecialLinearGroup.mapGL F (gammaLowerTwoPow b))⁻¹ * componentRep P 1)⁻¹ = _
    rw [mul_inv_rev, map_inv, inv_inv]
    congr 1
    apply inv_eq_of_mul_eq_one_right
    change diagGL (P.ϖ 1) 1 * diagGL (P.ϖ 1)⁻¹ 1 = 1
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL]
  have hmap_entry (i j : Fin 2) :
      ((Matrix.SpecialLinearGroup.mapGL F (gammaLowerTwoPow b) : GL (Fin 2) F) :
        Matrix (Fin 2) (Fin 2) F) i j = ((gammaLowerTwoPow b i j : ℤ) : F) := by
    change (algebraMap ℤ F) (gammaLowerTwoPow b i j) = _; simp
  have hinv0 (v : HeightOneSpectrum (𝓞 F)) :
      invCol g 0 v = (((P.ϖ 1)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v := by
    change ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) v = _
    rw [hg_inv]
    change (((diagGL (P.ϖ 1)⁻¹ 1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
      (diagEmb (Matrix.SpecialLinearGroup.mapGL F (gammaLowerTwoPow b)) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) 0 0) v = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have h00 : ((diagEmb (Matrix.SpecialLinearGroup.mapGL F (gammaLowerTwoPow b)) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) = 1 := by
      change algebraMap F 𝔸ᶠ[𝓞 F, F] _ = 1
      rw [hmap_entry]; simp [gammaLowerTwoPow]
    simp [diagGL, h00]
  have hinv1 (v : HeightOneSpectrum (𝓞 F)) :
      invCol g 1 v = algebraMap F (v.adicCompletion F) ((2 ^ b : ℕ) : F) := by
    change ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v = _
    rw [hg_inv]
    change (((diagGL (P.ϖ 1)⁻¹ 1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
      (diagEmb (Matrix.SpecialLinearGroup.mapGL F (gammaLowerTwoPow b)) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) 1 0) v = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have h10 : ((diagEmb (Matrix.SpecialLinearGroup.mapGL F (gammaLowerTwoPow b)) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) = algebraMap F 𝔸ᶠ[𝓞 F, F] ((2 ^ b : ℕ) : F) := by
      change algebraMap F 𝔸ᶠ[𝓞 F, F] _ = _
      rw [hmap_entry]; simp [gammaLowerTwoPow]
    simp [diagGL, h10]
    rfl
  have hϖ_val (v : HeightOneSpectrum (𝓞 F)) :
      Valued.v ((((P.ϖ 1)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) =
        WithZero.exp (-((narrowRayModulus 𝔡).exponent v : ℤ)) := by
    have hord : adicOrd (P.ϖ 1)⁻¹ v = ((narrowRayModulus 𝔡).exponent v : ℤ) := by
      rw [← count_coe_toFractionalIdeal (P.ϖ 1)⁻¹ v, map_inv, P.toFractionalIdeal_ϖ 1]
      change FractionalIdeal.count (K := F) v (((periodIdeal P 1)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
        FractionalIdeal (𝓞 F)⁰ F) = _
      rw [Units.val_inv_eq_inv_val, ← coe_diffIdeal P hP,
        FractionalIdeal.count_coeIdeal (K := F) v (nonZeroDivisors.ne_zero 𝔡.2),
        Modulus.exponent_def, narrowRayModulus_finitePart]
    rw [← hord, adicOrd_def]
    have hne : Valued.v ((((P.ϖ 1)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) ≠ 0 :=
      Valued.v.ne_zero_iff.mpr (coe_units_apply_ne_zero (P.ϖ 1)⁻¹ v)
    rw [neg_neg, WithZero.exp_log hne]
  have hpPart_𝔫 : pPartIdeal 2 𝔫 = 𝔠 := (pPartIdeal_wkLevel_eq 2 h𝔠_p hT_p).2
  refine ⟨b, M', hb1, hM'5, hM'_odd, ?_, ?_, ?_⟩
  · have hdvdN : N₀ ∣ 2 ^ b * M' := by
      rw [hN₀_eq]
      exact mul_dvd_mul (Nat.pow_dvd_pow 2 (le_max_right 1 b₀)) ⟨5, by dsimp [M']; ring⟩
    obtain ⟨q, hq⟩ := hdvdN
    have hNmem : ((2 ^ b * M' : ℕ) : 𝓞 F) ∈ J := by
      rw [hq, Nat.cast_mul]; exact J.mul_mem_right _ hN₀_mem
    have hJcoe : (J : FractionalIdeal (𝓞 F)⁰ F) =
        ((periodIdeal P 1)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      change ((𝔡.1 * 𝔫.1 : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) = _
      rw [FractionalIdeal.coeIdeal_mul, coe_diffIdeal P hP]
    rw [← hJcoe, FractionalIdeal.mem_coeIdeal]
    exact ⟨((2 ^ b * M' : ℕ) : 𝓞 F), hNmem, rfl⟩
  · change cuspInftyPred (pPartIdeal 2 𝔫) 𝔫 g
    rw [hpPart_𝔫]
    intro v
    rw [hinv0, hinv1]
    by_cases hv2 : (2 : 𝓞 F) ∈ v.asIdeal
    · have hM₀_notmem : (M₀ : 𝓞 F) ∉ v.asIdeal := fun hMmem ↦ by
        have hcop : IsCoprime (2 : ℤ) (M₀ : ℤ) := by
          obtain ⟨k, hk⟩ := hM₀_odd
          refine ⟨-k, 1, ?_⟩; push_cast [hk]; ring
        obtain ⟨x, y, hxy⟩ := hcop
        have h1 : (1 : 𝓞 F) ∈ v.asIdeal := by
          have := congrArg (Int.cast (R := 𝓞 F)) hxy
          push_cast at this
          rw [← this]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hv2) (Ideal.mul_mem_left _ _ hMmem)
        exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
      have hvalM₀ : Valued.v (algebraMap F (v.adicCompletion F) (M₀ : F)) = 1 := by
        change Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F (M₀ : 𝓞 F))) = 1
        erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
          HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.intValuation_eq_one_iff]
        exact hM₀_notmem
      have hN₀_dvd : v.asIdeal ^ ((narrowRayModulus (𝔡 * 𝔫)).exponent v) ∣ J :=
        (narrowRayModulus (𝔡 * 𝔫)).pow_exponent_dvd_finitePart v
      have hN₀_val : Valued.v (algebraMap F (v.adicCompletion F) (N₀ : F)) ≤
          WithZero.exp (-((narrowRayModulus (𝔡 * 𝔫)).exponent v : ℤ)) := by
        change Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F (N₀ : 𝓞 F))) ≤ _
        erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
          HeightOneSpectrum.valuation_of_algebraMap]
        exact (HeightOneSpectrum.intValuation_le_pow_iff_mem v _ _).mpr (Ideal.le_of_dvd hN₀_dvd hN₀_mem)
      have h2_le_one : Valued.v (algebraMap F (v.adicCompletion F) (2 : F)) ≤ 1 := by
        change Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F (2 : 𝓞 F))) ≤ 1
        erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
          HeightOneSpectrum.valuation_of_algebraMap]
        exact HeightOneSpectrum.intValuation_le_one v 2
      have h2b_le : Valued.v (algebraMap F (v.adicCompletion F) ((2 ^ b : ℕ) : F)) ≤
          Valued.v (algebraMap F (v.adicCompletion F) (N₀ : F)) := by
        rw [hN₀_eq, Nat.cast_mul, map_mul, map_mul, hvalM₀, mul_one]
        simpa only [Nat.cast_pow, Nat.cast_ofNat, map_pow] using
          pow_le_pow_of_le_one zero_le h2_le_one (le_max_right 1 b₀)
      calc Valued.v (algebraMap F (v.adicCompletion F) ((2 ^ b : ℕ) : F))
          ≤ Valued.v (algebraMap F (v.adicCompletion F) (N₀ : F)) := h2b_le
        _ ≤ WithZero.exp (-((narrowRayModulus (𝔡 * 𝔫)).exponent v : ℤ)) := hN₀_val
        _ = WithZero.exp (-((narrowRayModulus 𝔫).exponent v : ℤ)) *
              WithZero.exp (-((narrowRayModulus 𝔡).exponent v : ℤ)) := by
            rw [narrowRayModulus_exponent_mul, Nat.cast_add, neg_add, add_comm, ← WithZero.exp_add]
        _ ≤ WithZero.exp (-((min ((narrowRayModulus 𝔠).exponent v)
              ((narrowRayModulus 𝔫).exponent v) : ℕ) : ℤ)) *
              Valued.v ((((P.ϖ 1)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) := by
            rw [hϖ_val]
            refine mul_le_mul_of_nonneg_right (WithZero.exp_le_exp.mpr ?_) zero_le
            omega
        _ ≤ WithZero.exp (-((min ((narrowRayModulus 𝔠).exponent v)
              ((narrowRayModulus 𝔫).exponent v) : ℕ) : ℤ)) *
              max (Valued.v ((((P.ϖ 1)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v))
                (Valued.v (algebraMap F (v.adicCompletion F) ((2 ^ b : ℕ) : F))) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le
    · have hvc : (narrowRayModulus 𝔠).exponent v = 0 :=
        not_ne_iff.mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).not.mp fun hv ↦ hv2 (h𝔠_p v hv))
      simp [hvc]
  · change ¬ cuspInftyPred 𝔫 𝔫 g
    intro h
    obtain ⟨t₀, ht₀⟩ := hT_ne
    have ht := h t₀
    rw [hinv0, hinv1, min_self] at ht
    have h2_val : Valued.v (algebraMap F (t₀.adicCompletion F) ((2 ^ b : ℕ) : F)) = 1 := by
      have h2_1 : Valued.v (algebraMap F (t₀.adicCompletion F) (2 : F)) = 1 := by
        change Valued.v (algebraMap F (t₀.adicCompletion F) (algebraMap (𝓞 F) F (2 : 𝓞 F))) = 1
        erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
          HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.intValuation_eq_one_iff]
        exact hT_p t₀ ht₀
      simp only [Nat.cast_pow, Nat.cast_ofNat, map_pow, h2_1, one_pow]
    have hϖ_le : Valued.v ((((P.ϖ 1)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) t₀) ≤ 1 := by
      rw [hϖ_val t₀, ← WithZero.exp_zero]
      exact WithZero.exp_le_exp.mpr (by omega)
    rw [h2_val, max_eq_right hϖ_le, mul_one] at ht
    have hpos : 0 < (narrowRayModulus 𝔫).exponent t₀ :=
      Modulus.exponent_pos_of_mem_support ((Modulus.mem_support_iff _ t₀).mpr
        (dvd_mul_of_dvd_right (prime_dvd_prodIdeal_iff.mpr ht₀) 𝔠.1))
    have hlt : WithZero.exp (-((narrowRayModulus 𝔫).exponent t₀ : ℤ)) < 1 :=
      WithZero.exp_lt_one_iff.mpr (by omega)
    exact not_lt.mpr ht hlt

end PolarizationAndLevel

end Lib.HilbertModularForms.Silliman.Dyadic
