module

public import Lib.HilbertModularForms.Hecke.CosetDecomp
public import Lib.HilbertModularForms.Hecke.CuspFiniteness
import Mathlib.Tactic.TypeStar

/-!
# Local valuation action of `heckeCosetRep` on `invCol`, `CInftySet`, and `adelicConstWeight`

Proves the local `v₀`-adic valuation behavior of `g ↦ g * heckeCosetRep 𝔮 h𝔮 r` (`𝔮` prime):
* `narrowRayModulus` exponent helpers (`exponent_mul`, `exponent_primeIdeal0`, `exponent_one`,
  `exponent_le_of_dvd`).
* Case 1 (`v(y) < v(x)`): `cuspInftyPred_heckeCosetRep_self`, `cuspInftyPred_heckeCosetRep_step`.
* Case 2 (`v(x) ≤ v(y)`): `exists_unique_coset_of_le`, `adelicConstWeight_heckeCosetRep_of_le`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-! ### `narrowRayModulus` exponent and `CInftySet` helpers -/

theorem mem_CInftySet_mk {𝔞 𝔫 : (Ideal (𝓞 F))⁰} {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} :
    mkAdelicCusp 𝔫 g ∈ CInftySet 𝔞 𝔫 ↔ cuspInftyPred 𝔞 𝔫 g := Iff.rfl

theorem mem_CInftySet_out {𝔞 𝔫 : (Ideal (𝓞 F))⁰} {C : AdelicCusp F 𝔫} :
    C ∈ CInftySet 𝔞 𝔫 ↔ cuspInftyPred 𝔞 𝔫 C.out := by
  conv_lhs => rw [← Quotient.out_eq C]
  rfl

theorem narrowRayModulus_exponent_mul (𝔞 𝔟 : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) :
    (narrowRayModulus (𝔞 * 𝔟)).exponent v =
      (narrowRayModulus 𝔞).exponent v + (narrowRayModulus 𝔟).exponent v := by
  have ha0 : Associates.mk 𝔞.1 ≠ 0 := by
    rw [Associates.mk_ne_zero]; exact nonZeroDivisors.ne_zero 𝔞.2
  have hb0 : Associates.mk 𝔟.1 ≠ 0 := by
    rw [Associates.mk_ne_zero]; exact nonZeroDivisors.ne_zero 𝔟.2
  simp only [Modulus.exponent_def, narrowRayModulus_finitePart, Submonoid.coe_mul,
    ← Associates.mk_mul_mk]
  exact Associates.count_mul ha0 hb0
    (Associates.prime_mk.mpr (Ideal.prime_of_isPrime v.ne_bot v.isPrime)).irreducible

theorem narrowRayModulus_exponent_le_of_dvd {𝔞 𝔟 : (Ideal (𝓞 F))⁰} (h : 𝔞.1 ∣ 𝔟.1)
    (v : HeightOneSpectrum (𝓞 F)) :
    (narrowRayModulus 𝔞).exponent v ≤ (narrowRayModulus 𝔟).exponent v :=
  (Modulus.pow_dvd_finitePart_iff_le_exponent (narrowRayModulus 𝔟) v).mp
    ((Modulus.pow_exponent_dvd_finitePart (narrowRayModulus 𝔞) v).trans h)

theorem narrowRayModulus_exponent_primeIdeal0_self (v₀ : HeightOneSpectrum (𝓞 F)) :
    (narrowRayModulus (primeIdeal0 v₀)).exponent v₀ = 1 := by
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    have h2 : v₀.asIdeal ^ 2 ∣ v₀.asIdeal :=
      (Modulus.pow_dvd_finitePart_iff_le_exponent (narrowRayModulus (primeIdeal0 v₀)) v₀).mpr hgt
    rw [sq] at h2
    obtain ⟨J, hJ⟩ := h2
    have hne : v₀.asIdeal ≠ 0 := by simpa [Ideal.zero_eq_bot] using v₀.ne_bot
    have h1 : v₀.asIdeal * J = 1 := mul_left_cancel₀ hne (by simpa [mul_assoc] using hJ.symm)
    exact v₀.isPrime.ne_top (top_le_iff.mp (by rw [← Ideal.one_eq_top, ← h1]; exact Ideal.mul_le_left))
  · exact Modulus.exponent_pos_of_mem_support
      ((Modulus.mem_support_iff (narrowRayModulus (primeIdeal0 v₀)) v₀).mpr dvd_rfl)

theorem narrowRayModulus_exponent_primeIdeal0_ne {v₀ v : HeightOneSpectrum (𝓞 F)} (hv : v ≠ v₀) :
    (narrowRayModulus (primeIdeal0 v₀)).exponent v = 0 := by
  by_contra hne
  have hdvd : v.asIdeal ∣ v₀.asIdeal := (Modulus.mem_support_iff (narrowRayModulus (primeIdeal0 v₀)) v).mp
    ((Modulus.mem_support_iff_exponent_ne_zero _ v).mpr hne)
  exact hv (HeightOneSpectrum.ext ((v₀.isPrime.isMaximal v₀.ne_bot).eq_of_le v.isPrime.ne_top
    (Ideal.le_of_dvd hdvd)).symm)

theorem narrowRayModulus_exponent_one (v : HeightOneSpectrum (𝓞 F)) :
    (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)).exponent v = 0 := by
  by_contra hne
  have hdvd : v.asIdeal ∣ (1 : Ideal (𝓞 F)) :=
    (Modulus.mem_support_iff (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)) v).mp
      ((Modulus.mem_support_iff_exponent_ne_zero _ v).mpr hne)
  rw [Ideal.one_eq_top] at hdvd
  exact v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd hdvd))

/-! ### Local action of `heckeCosetRep` on `invCol` -/

private theorem valued_primeUniformizer_at_self (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) :
    Valued.v (((primeUniformizer 𝔮 h𝔮 : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) (primePlace 𝔮 h𝔮)) =
      WithZero.exp (-1) := by
  have hord : adicOrd (primeUniformizer 𝔮 h𝔮) (primePlace 𝔮 h𝔮) = 1 := by
    rw [← count_coe_toFractionalIdeal, toFractionalIdeal_primeUniformizer, FractionalIdeal.coe_mk0]
    exact FractionalIdeal.count_self F _
  rw [adicOrd_def, neg_eq_iff_eq_neg] at hord
  rw [← WithZero.exp_log (valued_coe_units_apply_ne_zero _ (primePlace 𝔮 h𝔮)), hord]

private theorem heckeCosetRep_inv_matrix (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) (r : 𝓞 F ⧸ 𝔮.1) :
    (↑(heckeCosetRep 𝔮 h𝔮 r)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      !![(((primeUniformizer 𝔮 h𝔮)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]),
        -(((primeUniformizer 𝔮 h𝔮)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
          localAdele (primePlace 𝔮 h𝔮) r.out; 0, 1] := by
  have hdi : (diagGL (primeUniformizer 𝔮 h𝔮) 1)⁻¹ = diagGL (primeUniformizer 𝔮 h𝔮)⁻¹ 1 :=
    inv_eq_of_mul_eq_one_left <| by
      apply Units.ext; apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two]
  rw [heckeCosetRep, mul_inv_rev, hdi, Units.val_mul]
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two]

theorem invCol_heckeCosetRep_ne (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) (r : 𝓞 F ⧸ 𝔮.1)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (i : Fin 2) {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ≠ primePlace 𝔮 h𝔮) :
    invCol (g * heckeCosetRep 𝔮 h𝔮 r) i v = invCol g i v := by
  have hϖ : (((primeUniformizer 𝔮 h𝔮)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = 1 := by
    have h := congrArg (fun a : 𝔸ᶠ[𝓞 F, F] ↦ a v) (Units.inv_mul (primeUniformizer 𝔮 h𝔮))
    rw [FiniteAdeleRing.mul_apply, primeUniformizer_apply_ne 𝔮 h𝔮 hv, mul_one] at h; exact h
  have hloc : localAdele (primePlace 𝔮 h𝔮) r.out v = 0 := by rw [localAdele, single_apply_of_ne hv]
  have hneg : ∀ x : 𝔸ᶠ[𝓞 F, F], (-x) v = -(x v) := fun _ ↦ rfl
  have hm : (↑(g * heckeCosetRep 𝔮 h𝔮 r)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      (↑(heckeCosetRep 𝔮 h𝔮 r)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by rw [mul_inv_rev]; rfl
  change (((↑(g * heckeCosetRep 𝔮 h𝔮 r)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i 0) v) = _
  rw [hm, heckeCosetRep_inv_matrix, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i
  · simp [invCol, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, hneg, hϖ, hloc]
  · simp [invCol]

theorem invCol_heckeCosetRep_self_zero (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) (r : 𝓞 F ⧸ 𝔮.1)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    invCol (g * heckeCosetRep 𝔮 h𝔮 r) 0 (primePlace 𝔮 h𝔮) =
      (((primeUniformizer 𝔮 h𝔮)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) (primePlace 𝔮 h𝔮) *
        (invCol g 0 (primePlace 𝔮 h𝔮) -
          algebraMap (𝓞 F) ((primePlace 𝔮 h𝔮).adicCompletion F) r.out *
            invCol g 1 (primePlace 𝔮 h𝔮)) := by
  have hneg : ∀ x : 𝔸ᶠ[𝓞 F, F], (-x) (primePlace 𝔮 h𝔮) = -(x (primePlace 𝔮 h𝔮)) := fun _ ↦ rfl
  have hm : (↑(g * heckeCosetRep 𝔮 h𝔮 r)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      (↑(heckeCosetRep 𝔮 h𝔮 r)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by rw [mul_inv_rev]; rfl
  change (((↑(g * heckeCosetRep 𝔮 h𝔮 r)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) _) = _
  rw [hm, heckeCosetRep_inv_matrix, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, hneg, localAdele, single_apply_self, invCol]
  ring

theorem invCol_heckeCosetRep_self_one (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) (r : 𝓞 F ⧸ 𝔮.1)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    invCol (g * heckeCosetRep 𝔮 h𝔮 r) 1 (primePlace 𝔮 h𝔮) =
      invCol g 1 (primePlace 𝔮 h𝔮) := by
  have hm : (↑(g * heckeCosetRep 𝔮 h𝔮 r)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      (↑(heckeCosetRep 𝔮 h𝔮 r)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by rw [mul_inv_rev]; rfl
  change (((↑(g * heckeCosetRep 𝔮 h𝔮 r)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) _) = _
  rw [hm, heckeCosetRep_inv_matrix, Matrix.mul_apply, Fin.sum_univ_two]
  simp [invCol]

/-! ### Case 1 (`v(y) < v(x)`): order raising and `CInftySet` preservation -/

private theorem valued_algebraMap_int_le_one (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) :
    Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) a) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F)]
  exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp
    (mem_integralAdeles.mp ((algebraMap_mem_integralAdeles_iff (R := 𝓞 F)
      (algebraMap (𝓞 F) F a)).mpr ⟨a, rfl⟩) v)

private theorem valued_heckeCosetRep_of_lt (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime) (r : 𝓞 F ⧸ 𝔮.1)
    {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hlt : Valued.v (invCol g 1 (primePlace 𝔮 h𝔮)) < Valued.v (invCol g 0 (primePlace 𝔮 h𝔮))) :
    Valued.v (invCol (g * heckeCosetRep 𝔮 h𝔮 r) 0 (primePlace 𝔮 h𝔮)) =
      WithZero.exp 1 * Valued.v (invCol g 0 (primePlace 𝔮 h𝔮)) := by
  set v₀ := primePlace 𝔮 h𝔮
  rw [invCol_heckeCosetRep_self_zero, map_mul, valued_coe_units_inv_apply,
    valued_primeUniformizer_at_self, ← WithZero.exp_neg, neg_neg]
  congr 1
  have hlt' : Valued.v (algebraMap (𝓞 F) (v₀.adicCompletion F) r.out * invCol g 1 v₀) <
      Valued.v (invCol g 0 v₀) := by
    rw [map_mul]; exact (mul_le_of_le_one_left zero_le (valued_algebraMap_int_le_one v₀ r.out)).trans_lt hlt
  have heq := (Valued.v).map_add_of_distinct_val (show Valued.v (invCol g 0 v₀) ≠
    Valued.v (-(algebraMap (𝓞 F) (v₀.adicCompletion F) r.out * invCol g 1 v₀)) by
      rw [Valuation.map_neg]; exact hlt'.ne')
  rw [← sub_eq_add_neg, Valuation.map_neg, max_eq_left hlt'.le] at heq
  exact heq

private theorem invCol_one_lt_zero_of_exp_pos {𝔞 𝔫 : (Ideal (𝓞 F))⁰} {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    {v : HeightOneSpectrum (𝓞 F)} (hg : cuspInftyPred 𝔞 𝔫 g)
    (he : 0 < min ((narrowRayModulus 𝔞).exponent v) ((narrowRayModulus 𝔫).exponent v)) :
    Valued.v (invCol g 1 v) < Valued.v (invCol g 0 v) := by
  set e : ℕ := min ((narrowRayModulus 𝔞).exponent v) ((narrowRayModulus 𝔫).exponent v)
  have hexp_lt : WithZero.exp (-(e : ℤ)) < 1 := by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
  have hlt_max : Valued.v (invCol g 1 v) < max (Valued.v (invCol g 0 v)) (Valued.v (invCol g 1 v)) := by
    have hmul := mul_lt_mul_of_pos_right hexp_lt (pos_iff_ne_zero.mpr (max_invCol_ne_zero g v))
    rw [one_mul] at hmul
    exact (hg v).trans_lt hmul
  by_contra hge; rw [max_eq_right (not_lt.mp hge)] at hlt_max; exact lt_irrefl _ hlt_max

theorem cuspInftyPred_heckeCosetRep_self {𝔞 𝔫 𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime)
    (r : 𝓞 F ⧸ 𝔮.1) {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hg : cuspInftyPred 𝔞 𝔫 g) :
    cuspInftyPred 𝔞 𝔫 (g * heckeCosetRep 𝔮 h𝔮 r) := by
  intro v
  by_cases hv : v = primePlace 𝔮 h𝔮
  · subst hv; set v₀ := primePlace 𝔮 h𝔮
    set e : ℕ := min ((narrowRayModulus 𝔞).exponent v₀) ((narrowRayModulus 𝔫).exponent v₀)
    by_cases he : e = 0
    · change Valued.v _ ≤ WithZero.exp (-(e : ℤ)) * _
      simp only [he, Nat.cast_zero, neg_zero, WithZero.exp_zero, one_mul]; exact le_max_right _ _
    · have hlt := invCol_one_lt_zero_of_exp_pos hg (Nat.pos_of_ne_zero he)
      rw [invCol_heckeCosetRep_self_one, valued_heckeCosetRep_of_lt 𝔮 h𝔮 r hlt]
      have h1 : Valued.v (invCol g 1 v₀) ≤ WithZero.exp (-(e : ℤ)) * Valued.v (invCol g 0 v₀) := by
        simpa [e, max_eq_left hlt.le] using hg v₀
      have hexp1 : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (1 : ℤ) := by
        rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega)
      exact h1.trans ((mul_le_mul_of_nonneg_left
        (by simpa using mul_le_mul_of_nonneg_right hexp1 (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ _))
        zero_le).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le))
  · simpa only [invCol_heckeCosetRep_ne 𝔮 h𝔮 r g 0 hv, invCol_heckeCosetRep_ne 𝔮 h𝔮 r g 1 hv] using hg v

theorem cuspInftyPred_heckeCosetRep_step {𝔞 𝔫 𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime)
    (h𝔮𝔞 : 𝔮.1 ∣ 𝔞.1) (h𝔮𝔫 : 𝔮.1 ∣ 𝔫.1) (r : 𝓞 F ⧸ 𝔮.1) {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hg : cuspInftyPred 𝔞 𝔫 g) :
    cuspInftyPred (𝔞 * 𝔮) 𝔫 (g * heckeCosetRep 𝔮 h𝔮 r) := by
  intro v
  have hq_eq : 𝔮 = primeIdeal0 (primePlace 𝔮 h𝔮) := Subtype.ext rfl
  have hmul_exp : (narrowRayModulus (𝔞 * 𝔮)).exponent v =
      (narrowRayModulus 𝔞).exponent v + (narrowRayModulus 𝔮).exponent v :=
    narrowRayModulus_exponent_mul 𝔞 𝔮 v
  by_cases hv : v = primePlace 𝔮 h𝔮
  · subst hv; set v₀ := primePlace 𝔮 h𝔮
    have hq_exp : (narrowRayModulus 𝔮).exponent v₀ = 1 := by
      rw [hq_eq]; exact narrowRayModulus_exponent_primeIdeal0_self v₀
    have ha_pos : 0 < (narrowRayModulus 𝔞).exponent v₀ :=
      Modulus.exponent_pos_of_mem_support ((Modulus.mem_support_iff _ v₀).mpr h𝔮𝔞)
    have hn_pos : 0 < (narrowRayModulus 𝔫).exponent v₀ :=
      Modulus.exponent_pos_of_mem_support ((Modulus.mem_support_iff _ v₀).mpr h𝔮𝔫)
    set e : ℕ := min ((narrowRayModulus 𝔞).exponent v₀) ((narrowRayModulus 𝔫).exponent v₀)
    have hlt := invCol_one_lt_zero_of_exp_pos hg (lt_min ha_pos hn_pos)
    have h1 : Valued.v (invCol g 1 v₀) ≤ WithZero.exp (-(e : ℤ)) * Valued.v (invCol g 0 v₀) := by
      simpa [e, max_eq_left hlt.le] using hg v₀
    rw [invCol_heckeCosetRep_self_one, valued_heckeCosetRep_of_lt 𝔮 h𝔮 r hlt]
    have hmin_le : min ((narrowRayModulus (𝔞 * 𝔮)).exponent v₀) ((narrowRayModulus 𝔫).exponent v₀) ≤ e + 1 := by
      rw [hmul_exp, hq_exp]; omega
    have hexp_step : WithZero.exp (-(e : ℤ)) ≤
        WithZero.exp (-((min ((narrowRayModulus (𝔞 * 𝔮)).exponent v₀) ((narrowRayModulus 𝔫).exponent v₀) : ℕ) : ℤ)) *
          WithZero.exp (1 : ℤ) := by
      rw [← WithZero.exp_add]; exact WithZero.exp_le_exp.mpr (by omega)
    exact h1.trans <| (mul_le_mul_of_nonneg_right hexp_step zero_le).trans <| by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le
  · have hq0 : (narrowRayModulus 𝔮).exponent v = 0 := by
      rw [hq_eq]; exact narrowRayModulus_exponent_primeIdeal0_ne hv
    simpa only [hmul_exp, hq0, add_zero, invCol_heckeCosetRep_ne 𝔮 h𝔮 r g 0 hv,
      invCol_heckeCosetRep_ne 𝔮 h𝔮 r g 1 hv] using hg v

/-! ### Case 2 (`v(x) ≤ v(y)`): unique surviving coset and `(N 𝔮)^{k / 2}` weight shift -/

theorem exists_unique_coset_of_le (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime)
    {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hle : Valued.v (invCol g 0 (primePlace 𝔮 h𝔮)) ≤ Valued.v (invCol g 1 (primePlace 𝔮 h𝔮))) :
    ∃ r₀ : 𝓞 F ⧸ 𝔮.1,
      (Valued.v (invCol (g * heckeCosetRep 𝔮 h𝔮 r₀) 0 (primePlace 𝔮 h𝔮)) ≤
        Valued.v (invCol (g * heckeCosetRep 𝔮 h𝔮 r₀) 1 (primePlace 𝔮 h𝔮))) ∧
      ∀ r : 𝓞 F ⧸ 𝔮.1, r ≠ r₀ →
        Valued.v (invCol (g * heckeCosetRep 𝔮 h𝔮 r) 1 (primePlace 𝔮 h𝔮)) ≤
          WithZero.exp (-1) * Valued.v (invCol (g * heckeCosetRep 𝔮 h𝔮 r) 0 (primePlace 𝔮 h𝔮)) := by
  set v₀ := primePlace 𝔮 h𝔮
  set x := invCol g 0 v₀; set y := invCol g 1 v₀
  have hy0 : y ≠ 0 := fun hy ↦ max_invCol_ne_zero g v₀ <| by
    rw [max_eq_right hle, hy, map_zero]
  have hy_pos : 0 < Valued.v y := (Valued.v).pos_iff.mpr hy0
  have hxy_int : x * y⁻¹ ∈ v₀.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀]
    exact mul_inv_le_one_of_le₀ hle zero_le
  have hsing_int : single F v₀ (x * y⁻¹) ∈ integralAdeles (𝓞 F) F :=
    (mem_integralAdeles).mpr ((single_mem_integralAdeles_iff _).mpr hxy_int)
  obtain ⟨s, hs⟩ := exists_sub_mem_completedIdeal v₀.ne_bot ⟨_, hsing_int⟩
  let r₀ : 𝓞 F ⧸ 𝔮.1 := Ideal.Quotient.mk 𝔮.1 s
  have hmem_sub : ⟨_, hsing_int⟩ - algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) r₀.out ∈
      completedIdeal F 𝔮.1 := by
    have hrs : algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (r₀.out - s) ∈ completedIdeal F 𝔮.1 :=
      algebraMap_mem_completedIdeal (Ideal.Quotient.eq.mp (Quotient.out_eq r₀))
    rw [map_sub] at hrs
    exact (sub_sub_sub_cancel_right ⟨_, hsing_int⟩ (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) r₀.out)
      (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) s) : _ = _) ▸ sub_mem (hs : _ ∈ completedIdeal F 𝔮.1) hrs
  have hval_r₀ : Valued.v (x - algebraMap (𝓞 F) (v₀.adicCompletion F) r₀.out * y) ≤
      WithZero.exp (-1) * Valued.v y := by
    have hsub := valued_le_of_mem_completedIdeal (v := v₀) (k := 1) (by simp [v₀, primePlace]) hmem_sub
    rw [Subalgebra.coe_sub, FiniteAdeleRing.sub_apply, single_apply_self] at hsub
    have hfactor : x - algebraMap (𝓞 F) (v₀.adicCompletion F) r₀.out * y =
        (x * y⁻¹ - algebraMap (𝓞 F) (v₀.adicCompletion F) r₀.out) * y := by
      rw [sub_mul, mul_assoc, inv_mul_cancel₀ hy0, mul_one]
    rw [hfactor, map_mul]; exact mul_le_mul_of_nonneg_right hsub zero_le
  refine ⟨r₀, ?_, fun r hr ↦ ?_⟩
  · rw [invCol_heckeCosetRep_self_zero, invCol_heckeCosetRep_self_one, map_mul,
      valued_coe_units_inv_apply, valued_primeUniformizer_at_self, ← WithZero.exp_neg, neg_neg]
    exact (mul_le_mul_of_nonneg_left hval_r₀ zero_le).trans_eq <| by
      rw [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul]
  · have hnotmem : r₀.out - r.out ∉ 𝔮.1 := fun hmem ↦ hr <| by
      rw [← Quotient.out_eq r, ← Quotient.out_eq r₀]; exact (Ideal.Quotient.eq.mpr hmem).symm
    have hval_diff : Valued.v (algebraMap (𝓞 F) (v₀.adicCompletion F) (r₀.out - r.out)) = 1 := by
      rw [IsScalarTower.algebraMap_apply (𝓞 F) F (v₀.adicCompletion F),
        show (algebraMap F (v₀.adicCompletion F)) (algebraMap (𝓞 F) F (r₀.out - r.out)) =
          ((algebraMap (𝓞 F) F (r₀.out - r.out)) : v₀.adicCompletion F) from rfl,
        v₀.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_of_algebraMap]
      refine le_antisymm (v₀.intValuation_le_one _) ?_
      by_contra hlt; push Not at hlt
      have hle1 : v₀.intValuation (r₀.out - r.out) ≤ WithZero.exp (-1) := by
        rcases eq_or_ne (v₀.intValuation (r₀.out - r.out)) 0 with h0 | hne0
        · simp [h0]
        · rw [← WithZero.exp_log hne0] at hlt ⊢
          exact WithZero.exp_le_exp.mpr (Int.le_sub_one_of_lt (by simpa using hlt))
      exact hnotmem (by simpa [v₀, primePlace] using (v₀.intValuation_le_pow_iff_mem (r₀.out - r.out) 1).mp hle1)
    have hlt_diff : Valued.v (x - algebraMap (𝓞 F) (v₀.adicCompletion F) r₀.out * y) <
        Valued.v (algebraMap (𝓞 F) (v₀.adicCompletion F) (r₀.out - r.out) * y) := by
      rw [map_mul, hval_diff, one_mul]
      exact hval_r₀.trans_lt (by simpa using mul_lt_mul_of_pos_right (show WithZero.exp (-1 : ℤ) < 1 by simp) hy_pos)
    have hsplit : x - algebraMap (𝓞 F) (v₀.adicCompletion F) r.out * y =
        (x - algebraMap (𝓞 F) (v₀.adicCompletion F) r₀.out * y) +
          algebraMap (𝓞 F) (v₀.adicCompletion F) (r₀.out - r.out) * y := by
      rw [map_sub]; ring
    have hval_r : Valued.v (x - algebraMap (𝓞 F) (v₀.adicCompletion F) r.out * y) = Valued.v y := by
      rw [hsplit, (Valued.v).map_add_of_distinct_val hlt_diff.ne, max_eq_right hlt_diff.le,
        map_mul, hval_diff, one_mul]
    rw [invCol_heckeCosetRep_self_zero, invCol_heckeCosetRep_self_one, map_mul,
      valued_coe_units_inv_apply, valued_primeUniformizer_at_self, ← WithZero.exp_neg, neg_neg,
      hval_r, ← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]

theorem adelicConstWeight_heckeCosetRep_of_le (k : ℤ) (𝔮 : (Ideal (𝓞 F))⁰) (h𝔮 : 𝔮.1.IsPrime)
    (r : 𝓞 F ⧸ 𝔮.1) {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hle : Valued.v (invCol g 0 (primePlace 𝔮 h𝔮)) ≤ Valued.v (invCol g 1 (primePlace 𝔮 h𝔮)))
    (hle' : Valued.v (invCol (g * heckeCosetRep 𝔮 h𝔮 r) 0 (primePlace 𝔮 h𝔮)) ≤
      Valued.v (invCol (g * heckeCosetRep 𝔮 h𝔮 r) 1 (primePlace 𝔮 h𝔮))) :
    adelicConstWeight k g =
      (Ideal.absNorm 𝔮.1 : ℝ) ^ ((k : ℝ) / 2) * adelicConstWeight k (g * heckeCosetRep 𝔮 h𝔮 r) := by
  have hcol : toFractionalIdeal (colIdele (g * heckeCosetRep 𝔮 h𝔮 r)) = toFractionalIdeal (colIdele g) := by
    refine toFractionalIdeal_eq_of_valued_eq fun v ↦ ?_
    rw [valued_colIdele, valued_colIdele]
    by_cases hv : v = primePlace 𝔮 h𝔮
    · subst hv; rw [max_eq_right hle', max_eq_right hle, invCol_heckeCosetRep_self_one]
    · rw [invCol_heckeCosetRep_ne 𝔮 h𝔮 r g 0 hv, invCol_heckeCosetRep_ne 𝔮 h𝔮 r g 1 hv]
  have hdet_rep : (heckeCosetRep 𝔮 h𝔮 r).det = primeUniformizer 𝔮 h𝔮 := Units.ext <| by
    simp [heckeCosetRep, diagGL]
  have hdet : (FractionalIdeal.absNorm (toFractionalIdeal (g * heckeCosetRep 𝔮 h𝔮 r).det :
        FractionalIdeal (𝓞 F)⁰ F) : ℝ) =
      (FractionalIdeal.absNorm (toFractionalIdeal g.det : FractionalIdeal (𝓞 F)⁰ F) : ℝ) *
        (Ideal.absNorm 𝔮.1 : ℝ) := by
    rw [map_mul, hdet_rep, map_mul, toFractionalIdeal_primeUniformizer, Units.val_mul,
      map_mul, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm]; push_cast; rfl
  have hnq : (0 : ℝ) < Ideal.absNorm 𝔮.1 := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
      (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2))
  unfold adelicConstWeight
  rw [map_inv, map_inv, hcol, hdet, Real.mul_rpow (absNorm_toFractionalIdeal_pos _).le hnq.le]
  have hcancel : (Ideal.absNorm 𝔮.1 : ℝ) ^ ((k : ℝ) / 2) * (Ideal.absNorm 𝔮.1 : ℝ) ^ (-(k : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hnq, neg_div, add_neg_cancel, Real.rpow_zero]
  have hrearr :
      (Ideal.absNorm 𝔮.1 : ℝ) ^ ((k : ℝ) / 2) *
        ((FractionalIdeal.absNorm (toFractionalIdeal (colIdele g))⁻¹.val : ℝ) ^ k *
          ((FractionalIdeal.absNorm (toFractionalIdeal g.det : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ (-(k : ℝ) / 2) *
            (Ideal.absNorm 𝔮.1 : ℝ) ^ (-(k : ℝ) / 2))) =
      ((Ideal.absNorm 𝔮.1 : ℝ) ^ ((k : ℝ) / 2) * (Ideal.absNorm 𝔮.1 : ℝ) ^ (-(k : ℝ) / 2)) *
        ((FractionalIdeal.absNorm (toFractionalIdeal (colIdele g))⁻¹.val : ℝ) ^ k *
          (FractionalIdeal.absNorm (toFractionalIdeal g.det : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ (-(k : ℝ) / 2)) := by
    ring
  rw [hrearr, hcancel, one_mul]

end Lib.HilbertModularForms
