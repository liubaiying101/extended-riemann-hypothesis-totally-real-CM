module

public import Lib.HilbertGalois.Rational.KernelCharDefs
public import Lib.HilbertModularForms.Interface.CuspLabels
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Geometry.Engine.RatModularCurveEngine
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.Lemma

/-!
# Rational `primeToIdele` Decomposition and `SL(2, ℤ) · B⁺(ℚ)` Factorization (`g = 1`)

Provides:
1. `exists_sl2z_mul_borelPlus_of_gl2plus`: every `γ ∈ GL₂⁺(ℚ)` factors as `mapGL ℚ A * b` with
   `A ∈ SL(2, ℤ)` and `b ∈ BorelPlus ℚ`.
2. `ratNarrowRayEquivZModOfEq` and `coe_ratNarrowRayEquivZMod_idealClass`.
3. `rat_primeToIdele_decomp`: writes `primeToIdele 𝔫 𝔞 = unitEmbedding r * w` (`r > 0`, `w ∈ Ôˣ`)
   with `diagEmb (mapGL ℚ γ) * scalarGL w ∈ K1 𝔫` for any `γ ∈ Γ₀(N)` matching
   `ratNarrowRayEquivZMod 𝔫 [𝔞]`.
-/

@[expose] public section

noncomputable section

open CongruenceSubgroup IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Matrix.SpecialLinearGroup NumberField TauCeti
  TauCeti.GlobalNumberFields
open Lib.HilbertGalois.Rational Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped Matrix MatrixGroups nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section RayAndPrimeToIdele

lemma exists_sl2z_mul_borelPlus_of_gl2plus {γ : GL (Fin 2) ℚ} (hγ : γ ∈ GL2Plus ℚ) :
    ∃ (A : SL(2, ℤ)) (b : GL (Fin 2) ℚ), b ∈ BorelPlus ℚ ∧ γ = mapGL ℚ A * b := by
  let a00 : ℚ := (γ : Matrix (Fin 2) (Fin 2) ℚ) 0 0
  let a10 : ℚ := (γ : Matrix (Fin 2) (Fin 2) ℚ) 1 0
  let D : ℤ := (a00.den : ℤ) * a10.den
  let c : ℤ := a00.num * a10.den
  let d : ℤ := a10.num * a00.den
  have hDpos : (0 : ℚ) < D := by
    push_cast [D]; exact mul_pos (Nat.cast_pos.mpr a00.den_pos) (Nat.cast_pos.mpr a10.den_pos)
  have hc : (c : ℚ) = (D : ℚ) * a00 := by
    simp only [c, D, Int.cast_mul, Int.cast_natCast]; rw [← Rat.mul_den_eq_num a00]; ring
  have hd : (d : ℚ) = (D : ℚ) * a10 := by
    simp only [d, D, Int.cast_mul, Int.cast_natCast]; rw [← Rat.mul_den_eq_num a10]; ring
  have hdet_pos : 0 < (γ : Matrix (Fin 2) (Fin 2) ℚ).det := by
    simpa [realEmb] using (NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ))
      Rat.infinitePlace (NumberField.IsTotallyReal.isReal _)
  have hcd_ne : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h; rw [not_or] at h
    have h00 : a00 = 0 :=
      (mul_eq_zero.mp (by rw [← hc, of_not_not h.1, Int.cast_zero])).resolve_left hDpos.ne'
    have h10 : a10 = 0 :=
      (mul_eq_zero.mp (by rw [← hd, of_not_not h.2, Int.cast_zero])).resolve_left hDpos.ne'
    have : (γ : Matrix (Fin 2) (Fin 2) ℚ).det = 0 := by
      rw [Matrix.det_fin_two]; change a00 * _ - _ * a10 = 0; rw [h00, h10]; ring
    linarith
  let g : ℤ := (Int.gcd c d : ℤ)
  have hg_pos : (0 : ℤ) < g := Int.natCast_pos.mpr (Int.gcd_pos_iff.mpr hcd_ne)
  let c' : ℤ := c / g
  let d' : ℤ := d / g
  have hgcd1 : Int.gcd c' d' = 1 := by
    simpa [g, c', d', Int.natAbs_natCast] using
      (Int.gcd_div (Int.gcd_dvd_left c d) (Int.gcd_dvd_right c d)).trans
        (Nat.div_self (Int.gcd_pos_iff.mpr hcd_ne))
  have hbez : Int.gcdA c' d' * c' + Int.gcdB c' d' * d' = 1 := by
    have h1 := Int.gcd_eq_gcd_ab c' d'; rw [hgcd1] at h1; linear_combination -h1
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![Int.gcdA c' d', Int.gcdB c' d'; -d', c']
  let τ : SL(2, ℤ) := ⟨M, by simp [M, Matrix.det_fin_two]; linear_combination hbez⟩
  have hτ_pos : mapGL ℚ τ ∈ GL2Plus ℚ := by simp [mem_GL2Plus_iff]
  refine ⟨τ⁻¹, mapGL ℚ τ * γ, ⟨mul_mem hτ_pos hγ, ?_⟩, by simp⟩
  change ((mapGL ℚ τ : Matrix (Fin 2) (Fin 2) ℚ) * (γ : Matrix (Fin 2) (Fin 2) ℚ)) 1 0 = 0
  rw [Matrix.mul_apply, Fin.sum_univ_two,
    show (mapGL ℚ τ : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = (-d' : ℚ) by
      change (Int.castRingHom ℚ) (M 1 0) = _; simp [M],
    show (mapGL ℚ τ : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = (c' : ℚ) by
      change (Int.castRingHom ℚ) (M 1 1) = _; simp [M]]
  apply mul_left_cancel₀ (mul_ne_zero (Int.cast_ne_zero.mpr hg_pos.ne') hDpos.ne')
  have hcc : c = c' * g := (Int.ediv_mul_cancel (Int.gcd_dvd_left c d)).symm
  have hdd : d = d' * g := (Int.ediv_mul_cancel (Int.gcd_dvd_right c d)).symm
  calc (g : ℚ) * (D : ℚ) * ((-d' : ℚ) * a00 + (c' : ℚ) * a10)
      = -(((d' * g : ℤ) : ℚ) * ((D : ℚ) * a00)) + (((c' * g : ℤ) : ℚ) * ((D : ℚ) * a10)) := by
          push_cast; ring
    _ = (g : ℚ) * (D : ℚ) * 0 := by rw [← hdd, ← hcc, hc, hd]; ring

/-- Transport `ratNarrowRayEquivZMod 𝔫` across `hN : Ideal.absNorm 𝔫.1 = N`. -/
def ratNarrowRayEquivZModOfEq (𝔫 : (Ideal (𝓞 ℚ))⁰) {N : ℕ} (hN : Ideal.absNorm 𝔫.1 = N) :
    NarrowRayClassGroup 𝔫 ≃* (ZMod N)ˣ :=
  (ratNarrowRayEquivZMod 𝔫).trans (Units.mapEquiv (ZMod.ringEquivCongr hN).toMulEquiv)

lemma coe_ratNarrowRayEquivZMod_idealClass (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (J : integralIdealsPrimeTo (narrowRayModulus 𝔫)) :
    ((ratNarrowRayEquivZMod 𝔫 (idealClass (narrowRayModulus 𝔫) J) :
      (ZMod (Ideal.absNorm 𝔫.1))ˣ) : ZMod (Ideal.absNorm 𝔫.1)) =
      (Ideal.absNorm (J : Ideal (𝓞 ℚ)) : ZMod (Ideal.absNorm 𝔫.1)) := by
  have aux : ∀ (𝔪 : Modulus ℚ)
      (h : 𝔪 = ratModulus (Ideal.absNorm 𝔫.1) (absNorm_ne_zero_of_mem 𝔫))
      (I : integralIdealsPrimeTo 𝔪),
      ((h.symm.rec (motive := fun 𝔪' _ ↦ RayClassGroup 𝔪' ≃* (ZMod (Ideal.absNorm 𝔫.1))ˣ)
        (ratModulusEquivZMod (Ideal.absNorm 𝔫.1) (absNorm_ne_zero_of_mem 𝔫))
        (idealClass 𝔪 I) : (ZMod (Ideal.absNorm 𝔫.1))ˣ) : ZMod (Ideal.absNorm 𝔫.1)) =
        (Ideal.absNorm (I : Ideal (𝓞 ℚ)) : ZMod (Ideal.absNorm 𝔫.1)) := by
    rintro _ rfl I; exact coe_ratModulusEquivZMod_idealClass _ _ I
  exact aux (narrowRayModulus 𝔫) (narrowRayModulus_eq_ratModulus 𝔫) J

lemma rat_absNorm_span_nat (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
  rw [Ideal.absNorm_span_singleton,
    show (n : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) (n : ℤ) from by simp,
    Algebra.norm_algebraMap, Rat.ringOfIntegersEquiv.toIntLinearEquiv.finrank_eq,
    Module.finrank_self, pow_one, Int.natAbs_natCast]

private lemma rat_fracIdeal_eq_span_pos (I : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) :
    ∃ r : ℚ, 0 < r ∧ (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ r := by
  obtain ⟨a, aI, ha0, hI⟩ := FractionalIdeal.exists_eq_spanSingleton_mul (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ)
  have haI0 : aI ≠ ⊥ := fun h ↦ I.ne_zero (by simp [h] at hI)
  obtain ⟨haI_span, haI_pos⟩ := rat_ideal_eq_span_absNorm ⟨aI, mem_nonZeroDivisors_iff_ne_zero.mpr haI0⟩
  let az : ℤ := Rat.ringOfIntegersEquiv a
  have haz : (az : ℚ) = a := Rat.ringOfIntegersEquiv_apply_coe a
  have haz0 : az ≠ 0 := fun h ↦ ha0 (Rat.ringOfIntegersEquiv.injective (h.trans (map_zero _).symm))
  refine ⟨(Ideal.absNorm aI : ℚ) / |(az : ℚ)|,
    div_pos (Nat.cast_pos.mpr haI_pos) (abs_pos.mpr (Int.cast_ne_zero.mpr haz0)), ?_⟩
  have hspan_neg : ∀ x : ℚ,
      FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (-x) = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ x := fun x ↦
    FractionalIdeal.ext fun y ↦ by
      simp only [FractionalIdeal.mem_spanSingleton, Algebra.smul_def, mul_neg]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨-u, by simpa using hu⟩, fun ⟨u, hu⟩ ↦ ⟨-u, by simpa using hu⟩⟩
  have hspan_a : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ ((a : ℚ)⁻¹) =
      FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (|(az : ℚ)|⁻¹) := by
    rw [← haz]
    exact (le_or_gt (0 : ℚ) az).elim (fun h ↦ by rw [abs_of_nonneg h])
      (fun h ↦ by rw [abs_of_neg h, inv_neg, hspan_neg])
  have haI_span' : aI = Ideal.span {((Ideal.absNorm aI : ℕ) : 𝓞 ℚ)} := haI_span
  conv_lhs => rw [hI, haI_span', FractionalIdeal.coeIdeal_span_singleton, map_natCast, hspan_a,
    ← map_mul (FractionalIdeal.spanSingleton (𝓞 ℚ)⁰)]
  rw [mul_comm, ← div_eq_mul_inv]

private lemma rat_adele_algebraMap_apply (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚ) :
    (algebraMap ℚ 𝔸ᶠ[𝓞 ℚ, ℚ] x) v = algebraMap ℚ (v.adicCompletion ℚ) x := by
  let f : ℚ →+* v.adicCompletion ℚ :=
    { toFun := fun q ↦ (algebraMap ℚ 𝔸ᶠ[𝓞 ℚ, ℚ] q) v
      map_one' := by simp [FiniteAdeleRing.one_apply]
      map_mul' := fun a b ↦ by simp [map_mul, FiniteAdeleRing.mul_apply]
      map_zero' := by simp [FiniteAdeleRing.zero_apply]
      map_add' := fun a b ↦ by simp [map_add, FiniteAdeleRing.add_apply] }
  exact RingHom.congr_fun (Subsingleton.elim f (algebraMap ℚ (v.adicCompletion ℚ))) x

private lemma rat_unitEmbedding_apply (v : HeightOneSpectrum (𝓞 ℚ)) (u : ℚˣ) :
    ((unitEmbedding (𝓞 ℚ) ℚ u : 𝔸ᶠ[𝓞 ℚ, ℚ]ˣ) : 𝔸ᶠ[𝓞 ℚ, ℚ]) v =
      algebraMap ℚ (v.adicCompletion ℚ) (u : ℚ) := by
  change (algebraMap ℚ 𝔸ᶠ[𝓞 ℚ, ℚ] (u : ℚ)) v = _
  exact rat_adele_algebraMap_apply v (u : ℚ)

private lemma rat_valued_algebraMap (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚ) :
    Valued.v (algebraMap ℚ (v.adicCompletion ℚ) x) = v.valuation ℚ x := by
  rw [← rat_adele_algebraMap_apply v x, FiniteAdeleRing.algebraMap_apply]
  exact v.valuedAdicCompletion_eq_valuation' x

private lemma rat_nat_val_eq_one_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}
    (hn : (n : 𝓞 ℚ) ∉ v.asIdeal) :
    Valued.v (algebraMap ℚ (v.adicCompletion ℚ) (n : ℚ)) = 1 := by
  rw [rat_valued_algebraMap, show (n : ℚ) = algebraMap (𝓞 ℚ) ℚ (n : 𝓞 ℚ) by simp,
    HeightOneSpectrum.valuation_of_algebraMap]
  exact v.intValuation_eq_one_iff.mpr hn

private lemma rat_int_val_le_one (v : HeightOneSpectrum (𝓞 ℚ)) (z : ℤ) :
    Valued.v (algebraMap ℚ (v.adicCompletion ℚ) (z : ℚ)) ≤ 1 := by
  rw [rat_valued_algebraMap, show (z : ℚ) = algebraMap (𝓞 ℚ) ℚ (z : 𝓞 ℚ) by simp,
    HeightOneSpectrum.valuation_of_algebraMap]
  exact v.intValuation_le_one _

private lemma rat_mem_completedIdeal_of_forall_val (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (x : integralAdeles (𝓞 ℚ) ℚ)
    (hx : ∀ v : HeightOneSpectrum (𝓞 ℚ), v.asIdeal ∣ 𝔫.1 →
      Valued.v (algebraMap ℚ (v.adicCompletion ℚ) ((Ideal.absNorm 𝔫.1 : ℚ)⁻¹) *
        (x : 𝔸ᶠ[𝓞 ℚ, ℚ]) v) ≤ 1) :
    x ∈ completedIdeal ℚ 𝔫.1 := by
  have h𝔫0 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  have hN0 : (Ideal.absNorm 𝔫.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (absNorm_ne_zero_of_mem 𝔫)
  let t : 𝔸ᶠ[𝓞 ℚ, ℚ]ˣ := unitEmbedding (𝓞 ℚ) ℚ (Units.mk0 (Ideal.absNorm 𝔫.1 : ℚ) hN0)
  have ht : toFractionalIdeal t = FractionalIdeal.mk0 ℚ 𝔫 := Units.ext <| by
    rw [toFractionalIdeal_unitEmbedding, coe_toPrincipalIdeal, Units.val_mk0,
      FractionalIdeal.coe_mk0]
    conv_rhs => rw [(rat_ideal_eq_span_absNorm 𝔫).1, FractionalIdeal.coeIdeal_span_singleton,
      map_natCast]
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫0, mem_finiteAdelicIdeal_iff t ht,
    mem_integralAdeles]
  intro v
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, FiniteAdeleRing.mul_apply]
  have hti : ((t⁻¹ : 𝔸ᶠ[𝓞 ℚ, ℚ]ˣ) : 𝔸ᶠ[𝓞 ℚ, ℚ]) v =
      algebraMap ℚ (v.adicCompletion ℚ) ((Ideal.absNorm 𝔫.1 : ℚ)⁻¹) := by
    rw [show t⁻¹ = unitEmbedding (𝓞 ℚ) ℚ (Units.mk0 (Ideal.absNorm 𝔫.1 : ℚ) hN0)⁻¹ from
      (map_inv _ _).symm, rat_unitEmbedding_apply]; rfl
  rw [hti]
  by_cases hv : v.asIdeal ∣ 𝔫.1
  · exact hx v hv
  · have hN_nm : (Ideal.absNorm 𝔫.1 : 𝓞 ℚ) ∉ v.asIdeal := fun hmem ↦
      hv (by rw [(rat_ideal_eq_span_absNorm 𝔫).1]; exact Ideal.dvd_span_singleton.mpr hmem)
    rw [map_mul, map_inv₀, map_inv₀, rat_nat_val_eq_one_of_notMem hN_nm, inv_one, one_mul]
    exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 ℚ) ℚ v).mp (mem_integralAdeles.mp x.2 v)

/-- Decomposes `primeToIdele 𝔫 𝔞 = unitEmbedding r * w` with `r > 0`, `w ∈ Ôˣ`, such that
`diagEmb (mapGL ℚ γ) * scalarGL w ∈ K1 𝔫` for every `γ ∈ Γ₀(N)` with
`γ 1 1 ≡ ratNarrowRayEquivZMod 𝔫 [𝔞] (mod N)`. -/
theorem rat_primeToIdele_decomp (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) :
    ∃ (r : ℚˣ) (w : 𝔸ᶠ[𝓞 ℚ, ℚ]ˣ),
      0 < (r : ℚ) ∧
      w ∈ integralUnits (𝓞 ℚ) ℚ ∧
      primeToIdele 𝔫 𝔞 = unitEmbedding (𝓞 ℚ) ℚ r * w ∧
      ∀ (γ : SL(2, ℤ)),
        ((γ 1 0 : ℤ) : ZMod (Ideal.absNorm 𝔫.1)) = 0 →
        ((γ 1 1 : ℤ) : ZMod (Ideal.absNorm 𝔫.1)) =
          (ratNarrowRayEquivZMod 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞) :
            ZMod (Ideal.absNorm 𝔫.1)) →
        diagEmb (mapGL ℚ γ) * scalarGL w ∈ K1 𝔫 := by
  set N := Ideal.absNorm 𝔫.1 with hN_def
  have hN_ne : N ≠ 0 := absNorm_ne_zero_of_mem 𝔫
  have : NeZero N := ⟨hN_ne⟩
  obtain ⟨r₀, hr₀_pos, hr₀_span⟩ := rat_fracIdeal_eq_span_pos 𝔞.1
  let d₁ : ℕ := r₀.num.natAbs
  let d₂ : ℕ := r₀.den
  have hd₁_eq : (d₁ : ℤ) = r₀.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hr₀_pos).le
  have hd₁_pos : 0 < d₁ := Int.natAbs_pos.mpr (Rat.num_pos.mpr hr₀_pos).ne'
  have hd₂_pos : 0 < d₂ := r₀.den_pos
  have hr₀_eq : r₀ = (d₁ : ℚ) / (d₂ : ℚ) := by
    rw [show (d₁ : ℚ) = ((d₁ : ℤ) : ℚ) from rfl, hd₁_eq]; exact (Rat.num_div_den r₀).symm
  have hd_notMem : ∀ v : HeightOneSpectrum (𝓞 ℚ), v.asIdeal ∣ 𝔫.1 →
      (d₁ : 𝓞 ℚ) ∉ v.asIdeal ∧ (d₂ : 𝓞 ℚ) ∉ v.asIdeal := by
    intro v hv
    have hcnt : FractionalIdeal.count ℚ v (𝔞.1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = 0 :=
      TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp 𝔞.2 v
        ((Modulus.mem_support_iff _ v).mpr hv)
    rw [hr₀_span, FractionalIdeal.count_spanSingleton_eq_neg_log_valuation, neg_eq_zero] at hcnt
    have hvr : v.valuation ℚ r₀ = 1 := by
      have hne : v.valuation ℚ r₀ ≠ 0 := (v.valuation ℚ).zero_iff.not.mpr hr₀_pos.ne'
      rw [← WithZero.exp_log hne, hcnt, WithZero.exp_zero]
    have hvd_eq : v.intValuation (d₁ : 𝓞 ℚ) = v.intValuation (d₂ : 𝓞 ℚ) := by
      rw [hr₀_eq, map_div₀] at hvr
      have h1 : v.valuation ℚ (d₁ : ℚ) = v.intValuation (d₁ : 𝓞 ℚ) := by
        rw [show (d₁ : ℚ) = algebraMap (𝓞 ℚ) ℚ (d₁ : 𝓞 ℚ) by simp, v.valuation_of_algebraMap]
      have h2 : v.valuation ℚ (d₂ : ℚ) = v.intValuation (d₂ : 𝓞 ℚ) := by
        rw [show (d₂ : ℚ) = algebraMap (𝓞 ℚ) ℚ (d₂ : 𝓞 ℚ) by simp, v.valuation_of_algebraMap]
      have h2_ne : v.intValuation (d₂ : 𝓞 ℚ) ≠ 0 := by
        rw [← h2]; exact (v.valuation ℚ).zero_iff.not.mpr (Nat.cast_ne_zero.mpr hd₂_pos.ne')
      rw [h1, h2, div_eq_one_iff_eq h2_ne] at hvr; exact hvr
    have hnot_both : ¬ ((d₁ : 𝓞 ℚ) ∈ v.asIdeal ∧ (d₂ : 𝓞 ℚ) ∈ v.asIdeal) := by
      rintro ⟨h1, h2⟩
      have hcop : Nat.Coprime d₁ d₂ := r₀.reduced
      obtain ⟨s, t, hst⟩ := Nat.isCoprime_iff_coprime.mpr hcop
      have hone : (1 : 𝓞 ℚ) ∈ v.asIdeal := by
        have heq : (s : 𝓞 ℚ) * (d₁ : 𝓞 ℚ) + (t : 𝓞 ℚ) * (d₂ : 𝓞 ℚ) = 1 := by
          simpa [map_add, map_mul, map_intCast, map_natCast] using
            congrArg (Int.castRingHom (𝓞 ℚ)) hst
        exact heq ▸ v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ h1) (v.asIdeal.mul_mem_left _ h2)
      exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hone isUnit_one)
    refine ⟨fun h1 ↦ hnot_both ⟨h1, (v.intValuation_lt_one_iff_mem _).mp ?_⟩,
      fun h2 ↦ hnot_both ⟨(v.intValuation_lt_one_iff_mem _).mp ?_, h2⟩⟩
    · rw [← hvd_eq]; exact (v.intValuation_lt_one_iff_mem _).mpr h1
    · rw [hvd_eq]; exact (v.intValuation_lt_one_iff_mem _).mpr h2
  let J₁ : integralIdealsPrimeTo (narrowRayModulus 𝔫) := ⟨Ideal.span {(d₁ : 𝓞 ℚ)},
    TauCeti.NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
      ⟨by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hd₁_pos.ne',
       fun v hv hdvd ↦ (hd_notMem v ((Modulus.mem_support_iff _ v).mp hv)).1
         (Ideal.dvd_span_singleton.mp hdvd)⟩⟩
  let J₂ : integralIdealsPrimeTo (narrowRayModulus 𝔫) := ⟨Ideal.span {(d₂ : 𝓞 ℚ)},
    TauCeti.NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
      ⟨by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hd₂_pos.ne',
       fun v hv hdvd ↦ (hd_notMem v ((Modulus.mem_support_iff _ v).mp hv)).2
         (Ideal.dvd_span_singleton.mp hdvd)⟩⟩
  have hray_eq : rayClassMk (narrowRayModulus 𝔫) 𝔞 =
      idealClass (narrowRayModulus 𝔫) J₁ * (idealClass (narrowRayModulus 𝔫) J₂)⁻¹ := by
    rw [idealClass_apply, idealClass_apply, ← map_inv, ← map_mul]
    refine congrArg (rayClassMk (narrowRayModulus 𝔫)) (Subtype.ext (Units.ext ?_))
    rw [Submonoid.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val,
      TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom,
      TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom,
      hr₀_span, hr₀_eq, div_eq_mul_inv, map_mul, ← FractionalIdeal.spanSingleton_inv]
    simp [J₁, J₂, FractionalIdeal.coeIdeal_span_singleton]
  have ha_mul : (ratNarrowRayEquivZMod 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ZMod N) *
      (d₂ : ZMod N) = (d₁ : ZMod N) := by
    have h1 := coe_ratNarrowRayEquivZMod_idealClass 𝔫 J₁
    have h2 := coe_ratNarrowRayEquivZMod_idealClass 𝔫 J₂
    rw [rat_absNorm_span_nat] at h1 h2
    have h3 : ratNarrowRayEquivZMod 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞) *
        ratNarrowRayEquivZMod 𝔫 (idealClass (narrowRayModulus 𝔫) J₂) =
        ratNarrowRayEquivZMod 𝔫 (idealClass (narrowRayModulus 𝔫) J₁) := by
      rw [hray_eq, map_mul, map_inv, inv_mul_cancel_right]
    have h4 := congrArg Units.val h3
    rw [Units.val_mul] at h4
    exact (h2 ▸ h4).trans h1
  let r : ℚˣ := Units.mk0 r₀ hr₀_pos.ne'
  let w : 𝔸ᶠ[𝓞 ℚ, ℚ]ˣ := (unitEmbedding (𝓞 ℚ) ℚ r)⁻¹ * primeToIdele 𝔫 𝔞
  have hw_int : w ∈ integralUnits (𝓞 ℚ) ℚ := by
    rw [← ker_toFractionalIdeal (R := 𝓞 ℚ) (K := ℚ), MonoidHom.mem_ker]
    dsimp only [w]
    rw [map_mul, map_inv, toFractionalIdeal_unitEmbedding, toFractionalIdeal_primeToIdele]
    have hpr : toPrincipalIdeal (𝓞 ℚ) ℚ r = 𝔞.1 := Units.ext <| by
      rw [coe_toPrincipalIdeal, hr₀_span]; rfl
    rw [hpr, inv_mul_cancel]
  obtain ⟨hw_mem, hw_inv⟩ := mem_integralUnits_iff_val_mem_and_inv_mem.mp hw_int
  refine ⟨r, w, hr₀_pos, hw_int, by dsimp only [w]; rw [mul_inv_cancel_left],
    fun γ hγ10 hγ11 ↦ ?_⟩
  have hint_z : ∀ z : ℤ, algebraMap ℚ 𝔸ᶠ[𝓞 ℚ, ℚ] (z : ℚ) ∈ integralAdeles (𝓞 ℚ) ℚ := fun z ↦
    mem_integralAdeles.mpr fun v ↦
      (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 ℚ) ℚ v).mpr <| by
        rw [rat_adele_algebraMap_apply]; exact rat_int_val_le_one v z
  have hu_entry : ∀ i j : Fin 2,
      ((diagEmb (mapGL ℚ γ) * scalarGL w : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) i j =
        algebraMap ℚ 𝔸ᶠ[𝓞 ℚ, ℚ] ((γ i j : ℤ) : ℚ) * (w : 𝔸ᶠ[𝓞 ℚ, ℚ]) := fun i j ↦ by
    simp [diagEmb, scalarGL, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases j <;> simp
  have hu_inv_entry : ∀ i j : Fin 2,
      (((diagEmb (mapGL ℚ γ) * scalarGL w)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) i j =
        ((w⁻¹ : 𝔸ᶠ[𝓞 ℚ, ℚ]ˣ) : 𝔸ᶠ[𝓞 ℚ, ℚ]) *
          algebraMap ℚ 𝔸ᶠ[𝓞 ℚ, ℚ] ((γ⁻¹ i j : ℤ) : ℚ) := fun i j ↦ by
    rw [mul_inv_rev, ← map_inv, ← map_inv, ← map_inv, Units.val_mul,
      Matrix.mul_apply, Fin.sum_univ_two]
    have hsc : (↑(scalarGL w⁻¹) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) =
        Matrix.diagonal fun _ ↦ ((w⁻¹ : 𝔸ᶠ[𝓞 ℚ, ℚ]ˣ) : 𝔸ᶠ[𝓞 ℚ, ℚ]) := rfl
    have hdg (a b : Fin 2) : (↑(diagEmb (mapGL ℚ γ⁻¹)) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) a b =
        algebraMap ℚ 𝔸ᶠ[𝓞 ℚ, ℚ] ((γ⁻¹ a b : ℤ) : ℚ) := rfl
    rw [hsc, hdg, hdg]; fin_cases i <;> simp
  refine mem_level1_iff.mpr
    ⟨fun i j ↦ by rw [hu_entry]; exact mul_mem (hint_z _) hw_mem,
     fun i j ↦ by rw [hu_inv_entry]; exact mul_mem hw_inv (hint_z _), ?_, ?_⟩
  · obtain ⟨k₀, hk₀⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) N).mp hγ10
    refine rat_mem_completedIdeal_of_forall_val 𝔫 _ fun v _ ↦ ?_
    change Valued.v (algebraMap ℚ (v.adicCompletion ℚ) ((N : ℚ)⁻¹) *
      (((diagEmb (mapGL ℚ γ) * scalarGL w : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) 1 0) v) ≤ 1
    rw [hu_entry 1 0, FiniteAdeleRing.mul_apply, ← mul_assoc,
      rat_adele_algebraMap_apply, ← map_mul]
    have hmul_q : (N : ℚ)⁻¹ * ((γ 1 0 : ℤ) : ℚ) = (k₀ : ℚ) := by
      rw [hk₀, Int.cast_mul, Int.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN_ne)]
    rw [hmul_q, map_mul]
    exact mul_le_one' (rat_int_val_le_one v k₀)
      ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 ℚ) ℚ v).mp (mem_integralAdeles.mp hw_mem v))
  · have hcong : ((γ 1 1 * (d₂ : ℤ) - (d₁ : ℤ) : ℤ) : ZMod N) = 0 := by
      push_cast; rw [hγ11, ha_mul, sub_self]
    obtain ⟨k₁, hk₁⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hcong
    refine rat_mem_completedIdeal_of_forall_val 𝔫 _ fun v hv ↦ ?_
    have hwv : (w : 𝔸ᶠ[𝓞 ℚ, ℚ]) v = algebraMap ℚ (v.adicCompletion ℚ) (r₀⁻¹) := by
      dsimp only [w]
      rw [Units.val_mul, FiniteAdeleRing.mul_apply, primeToIdele_apply_eq_one 𝔫 𝔞 hv, mul_one,
        show (unitEmbedding (𝓞 ℚ) ℚ r)⁻¹ = unitEmbedding (𝓞 ℚ) ℚ r⁻¹ from (map_inv _ _).symm,
        rat_unitEmbedding_apply]; rfl
    change Valued.v (algebraMap ℚ (v.adicCompletion ℚ) ((N : ℚ)⁻¹) *
      ((((diagEmb (mapGL ℚ γ) * scalarGL w : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) 1 1 - 1) v)) ≤ 1
    rw [FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply, hu_entry 1 1,
      FiniteAdeleRing.mul_apply, hwv, rat_adele_algebraMap_apply,
      ← map_one (algebraMap ℚ (v.adicCompletion ℚ)), ← map_mul, ← map_sub, ← map_mul]
    have hq : (N : ℚ)⁻¹ * (((γ 1 1 : ℤ) : ℚ) * r₀⁻¹ - 1) = (k₁ : ℚ) / (d₁ : ℚ) := by
      have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_ne
      have hd1q : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁_pos.ne'
      have hd2q : (d₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₂_pos.ne'
      have hk1q : ((γ 1 1 : ℤ) : ℚ) * (d₂ : ℚ) - (d₁ : ℚ) = (N : ℚ) * (k₁ : ℚ) := by
        exact_mod_cast hk₁
      rw [hr₀_eq, inv_div]; field_simp; linarith
    rw [hq, map_div₀, map_div₀, rat_nat_val_eq_one_of_notMem (hd_notMem v hv).1, div_one]
    exact rat_int_val_le_one v k₁

end RayAndPrimeToIdele

end Lib.HilbertModularForms.Silliman.DegreeOne
