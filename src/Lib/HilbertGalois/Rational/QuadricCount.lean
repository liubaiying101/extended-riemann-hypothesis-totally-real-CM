module

public import Lib.HilbertGalois.Rational.KernelAnalyticDefs
import Lib.HilbertGalois.Rational.DivisorFourthBound
import Lib.HilbertGalois.Rational.KernelCharProps
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma

/-!
# Quadric lattice-point counting bound on `kernelShell d 𝔫 ψ m T`

* `finite_kernelShell`: `kernelShell d 𝔫 ψ m T` is finite for every `m : ℕ` and `T : ℝ`.
* `ncard_kernelShell_le`: for `1 ≤ m` and `1 ≤ T`,
  `((kernelShell d 𝔫 ψ m T).ncard : ℝ) ≤ 700 * T ^ 2 * ((d * m : ℝ) + T ^ 2) ^ (1 / 4 : ℝ)`.
  Proof splits into `a = 0` (`≤ 30 T²`), `a ≠ 0 ∧ c = 0` (`≤ 30 T²`), and `a ≠ 0 ∧ c ≠ 0` (at most
  `25 T²` choices of `y`, each with `≤ 24 (d m + T²)^{1/4}` divisors `(a, c)` via
  `card_divisors_le_twelve_rpow`).
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- For any `M : ℤ` and `B : ℤ`, the quadratic equation `u² + B u - ((d - 1)/4) B² = M` has at
most `2` integer solutions `u : ℤ`. -/
theorem ncard_quad_solutions_le_two (d : ℕ) (B M : ℤ) :
    { u : ℤ | u ^ 2 + u * B - ((d : ℤ) - 1) / 4 * B ^ 2 = M }.Finite ∧
    { u : ℤ | u ^ 2 + u * B - ((d : ℤ) - 1) / 4 * B ^ 2 = M }.ncard ≤ 2 := by
  set S : Set ℤ := { u : ℤ | u ^ 2 + u * B - ((d : ℤ) - 1) / 4 * B ^ 2 = M }
  rcases S.eq_empty_or_nonempty with hS | ⟨u₀, hu₀⟩
  · simp [hS]
  · have hsub : S ⊆ (({u₀, -u₀ - B} : Finset ℤ) : Set ℤ) := by
      intro u hu
      have hfac : (u - u₀) * (u + u₀ + B) = 0 := by
        have h1 : u ^ 2 + u * B - ((d : ℤ) - 1) / 4 * B ^ 2 = M := hu
        have h2 : u₀ ^ 2 + u₀ * B - ((d : ℤ) - 1) / 4 * B ^ 2 = M := hu₀
        linear_combination h1 - h2
      rcases mul_eq_zero.mp hfac with h | h
      · have heq : u = u₀ := sub_eq_zero.mp h
        simp [heq]
      · have heq : u = -u₀ - B := by linarith
        simp [heq]
    refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
    calc
      S.ncard ≤ (({u₀, -u₀ - B} : Finset ℤ) : Set ℤ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ({u₀, -u₀ - B} : Finset ℤ).card := Set.ncard_coe_finset _
      _ ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)

private lemma realEmb_pos_neg_omega {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)] :
    realEmb (realQuadPosPlace d) ((realQuadOmega d hd8 : 𝓞 (realQuadField d)) : realQuadField d) =
      (1 + Real.sqrt d) / 2 ∧
    realEmb (realQuadNegPlace d) ((realQuadOmega d hd8 : 𝓞 (realQuadField d)) : realQuadField d) =
      (1 - Real.sqrt d) / 2 := by
  obtain ⟨hp, hn⟩ := realEmb_pos_neg_sqrt hd
  change realEmb (realQuadPosPlace d) ((1 + realQuadSqrtMem d) / 2) = _ ∧
    realEmb (realQuadNegPlace d) ((1 + realQuadSqrtMem d) / 2) = _
  refine ⟨?_, ?_⟩
  · rw [map_div₀, map_add, map_one, map_ofNat, hp]
  · rw [map_div₀, map_add, map_one, map_ofNat, hn]; ring

private lemma realQuadNorm_eq_mul_realEmb {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)] (y : 𝓞 (realQuadField d)) :
    (realQuadNorm d y : ℝ) =
      realEmb (realQuadPosPlace d) (y : realQuadField d) *
        realEmb (realQuadNegPlace d) (y : realQuadField d) := by
  have hmul := congrArg (fun z : 𝓞 (realQuadField d) ↦
    realEmb (realQuadPosPlace d) (z : realQuadField d)) (realQuadConj_mul_self hd hd8 y)
  have h1 : ((y * realQuadConj d y : 𝓞 (realQuadField d)) : realQuadField d) =
      (y : realQuadField d) * quadGalAut d (y : realQuadField d) := rfl
  have h2 : (((realQuadNorm d y : ℤ) : 𝓞 (realQuadField d)) : realQuadField d) =
      (realQuadNorm d y : realQuadField d) := by simp
  rw [h1, h2, map_mul, map_intCast, ← realEmb_negPlace_eq_posPlace_conj hd (y : realQuadField d)] at hmul
  exact hmul.symm

private lemma realEmb_coord_diff_sum {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)] (u B : ℤ) :
    let y : 𝓞 (realQuadField d) :=
      (u : 𝓞 (realQuadField d)) + (B : 𝓞 (realQuadField d)) * realQuadOmega d hd8
    realEmb (realQuadPosPlace d) (y : realQuadField d) -
        realEmb (realQuadNegPlace d) (y : realQuadField d) = (B : ℝ) * Real.sqrt d ∧
      realEmb (realQuadPosPlace d) (y : realQuadField d) +
        realEmb (realQuadNegPlace d) (y : realQuadField d) = 2 * (u : ℝ) + (B : ℝ) := by
  dsimp only
  obtain ⟨hp, hn⟩ := realEmb_pos_neg_omega hd hd8
  have hy : (((u : 𝓞 (realQuadField d)) + (B : 𝓞 (realQuadField d)) * realQuadOmega d hd8 :
      𝓞 (realQuadField d)) : realQuadField d) =
      (u : realQuadField d) + (B : realQuadField d) *
        ((realQuadOmega d hd8 : 𝓞 (realQuadField d)) : realQuadField d) := by simp
  rw [hy, map_add, map_mul, map_intCast, map_intCast, hp,
    map_add, map_mul, map_intCast, map_intCast, hn]
  exact ⟨by ring, by ring⟩

private lemma int_mem_Icc_floor_of_sq_le {z : ℤ} {R : ℝ} (hR : 0 ≤ R)
    (hz : (z : ℝ) ^ 2 ≤ R ^ 2) : z ∈ Finset.Icc (-⌊R⌋) ⌊R⌋ := by
  have habs : |(z : ℝ)| ≤ R := by
    rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq hR]
    exact Real.sqrt_le_sqrt (by simpa [sq_abs] using hz)
  exact Finset.mem_Icc.mpr (abs_le.mp (Int.le_floor.mpr (by exact_mod_cast habs)))

private lemma shell_coord_bounds {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)] {X : KernelVec d} {T : ℝ}
    (hX : kernelNormSq d X ≤ T ^ 2) :
    X.a ∈ Finset.Icc (-⌊|T|⌋) ⌊|T|⌋ ∧ X.c ∈ Finset.Icc (-⌊|T|⌋) ⌊|T|⌋ ∧
    ∃ u ∈ Finset.Icc (-⌊2 * |T|⌋) ⌊2 * |T|⌋, ∃ B ∈ Finset.Icc (-⌊|T|⌋) ⌊|T|⌋,
      X.y = (u : 𝓞 (realQuadField d)) + (B : 𝓞 (realQuadField d)) * realQuadOmega d hd8 := by
  set y₁ := realEmb (realQuadPosPlace d) (X.y : realQuadField d)
  set y₂ := realEmb (realQuadNegPlace d) (X.y : realQuadField d)
  have hT2 : T ^ 2 = |T| ^ 2 := (sq_abs T).symm
  dsimp [kernelNormSq] at hX
  have ha_sq : (X.a : ℝ) ^ 2 ≤ |T| ^ 2 := by
    nlinarith [sq_nonneg y₁, sq_nonneg y₂, sq_nonneg (X.c : ℝ)]
  have hc_sq : (X.c : ℝ) ^ 2 ≤ |T| ^ 2 := by
    nlinarith [sq_nonneg (X.a : ℝ), sq_nonneg y₁, sq_nonneg y₂]
  have hy_sq : y₁ ^ 2 + y₂ ^ 2 ≤ |T| ^ 2 := by
    nlinarith [sq_nonneg (X.a : ℝ), sq_nonneg (X.c : ℝ)]
  obtain ⟨⟨u, B⟩, huB, -⟩ := exists_unique_int_omega hd hd8 X.y
  obtain ⟨hdiff, hsum⟩ := realEmb_coord_diff_sum hd hd8 u B
  have hdiff' : y₁ - y₂ = (B : ℝ) * Real.sqrt d := by simpa [y₁, y₂, huB] using hdiff
  have hsum' : y₁ + y₂ = 2 * (u : ℝ) + (B : ℝ) := by simpa [y₁, y₂, huB] using hsum
  have hB_sq : (B : ℝ) ^ 2 ≤ |T| ^ 2 := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.two_le
    have h1 : (B : ℝ) ^ 2 * (d : ℝ) = (y₁ - y₂) ^ 2 := by
      rw [hdiff', mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have h2 : (y₁ - y₂) ^ 2 ≤ 2 * (y₁ ^ 2 + y₂ ^ 2) := by nlinarith [sq_nonneg (y₁ + y₂)]
    nlinarith [sq_nonneg (B : ℝ)]
  have hB_abs : |(B : ℝ)| ≤ |T| := by
    rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (abs_nonneg T)]
    exact Real.sqrt_le_sqrt (by simpa [sq_abs] using hB_sq)
  have hu_sq : (u : ℝ) ^ 2 ≤ (2 * |T|) ^ 2 := by
    have h1 : (2 * (u : ℝ) + (B : ℝ)) ^ 2 ≤ (2 * |T|) ^ 2 := by
      rw [← hsum']; nlinarith [sq_nonneg (y₁ - y₂)]
    have h2 : |2 * (u : ℝ) + (B : ℝ)| ≤ 2 * |T| := by
      rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ 2 * |T|)]
      exact Real.sqrt_le_sqrt (by simpa [sq_abs] using h1)
    have h3 : |(u : ℝ)| ≤ 2 * |T| := by
      have h2u : 2 * |(u : ℝ)| = |(2 * (u : ℝ) + (B : ℝ)) - (B : ℝ)| := by
        rw [show (2 * (u : ℝ) + (B : ℝ)) - (B : ℝ) = 2 * (u : ℝ) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_sub (2 * (u : ℝ) + (B : ℝ)) (B : ℝ), abs_nonneg T]
    rw [← sq_abs (u : ℝ)]
    nlinarith [abs_nonneg (u : ℝ), abs_nonneg T]
  exact ⟨int_mem_Icc_floor_of_sq_le (abs_nonneg T) ha_sq,
    int_mem_Icc_floor_of_sq_le (abs_nonneg T) hc_sq,
    u, int_mem_Icc_floor_of_sq_le (by positivity) hu_sq,
    B, int_mem_Icc_floor_of_sq_le (abs_nonneg T) hB_sq, huB⟩

/-- Every norm shell `kernelShell d 𝔫 ψ m T` is finite. -/
theorem finite_kernelShell {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (m : ℕ) (T : ℝ) :
    (kernelShell d 𝔫 ψ m T).Finite := by
  classical
  let I := Finset.Icc (-⌊|T|⌋) ⌊|T|⌋
  let I₂ := Finset.Icc (-⌊2 * |T|⌋) ⌊2 * |T|⌋
  let F : Finset (KernelVec d) := (I ×ˢ I₂ ×ˢ I ×ˢ I).image fun p ↦
    ⟨p.1, (p.2.1 : 𝓞 (realQuadField d)) + (p.2.2.1 : 𝓞 (realQuadField d)) * realQuadOmega d hd8,
      p.2.2.2⟩
  have himg : (Subtype.val '' kernelShell d 𝔫 ψ m T) ⊆ (F : Set (KernelVec d)) := by
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨ha, hc, u, hu, B, hB, hy⟩ := shell_coord_bounds hd hd8 hX
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(X.1.a, u, B, X.1.c), ?_, by ext <;> simp [hy]⟩)
    exact Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hu, Finset.mem_product.mpr ⟨hB, hc⟩⟩⟩
  exact Set.Finite.of_finite_image ((Finset.finite_toSet F).subset himg) Subtype.coe_injective.injOn

private lemma card_Icc_neg_floor_le {R : ℝ} (hR : 0 ≤ R) :
    ((Finset.Icc (-⌊R⌋) ⌊R⌋).card : ℝ) ≤ 2 * R + 1 := by
  have h0 : 0 ≤ ⌊R⌋ := Int.floor_nonneg.mpr hR
  rw [Int.card_Icc, show ⌊R⌋ + 1 - -⌊R⌋ = 2 * ⌊R⌋ + 1 by ring]
  have hcast : ((2 * ⌊R⌋ + 1).toNat : ℝ) = ((2 * ⌊R⌋ + 1 : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [hcast]; push_cast; linarith [Int.floor_le R]

private lemma ncard_zero_coord_le {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)]
    {𝔫 : (Ideal (𝓞 ℚ))⁰} {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ} {m : ℕ} {T : ℝ} (hT : 1 ≤ T)
    (f : ℤ → 𝓞 (realQuadField d) → KernelVec d)
    {A : Set (kernelFiber d 𝔫 ψ m)} (hA : A ⊆ kernelShell d 𝔫 ψ m T)
    (hnorm : ∀ X ∈ A, realQuadNorm d X.1.y = -((d : ℤ) * (m : ℤ)))
    (hform : ∀ X ∈ A, ∃ t ∈ Finset.Icc (-⌊T⌋) ⌊T⌋, X.1 = f t X.1.y) :
    (A.ncard : ℝ) ≤ 18 * T ^ 2 := by
  classical
  let I := Finset.Icc (-⌊T⌋) ⌊T⌋
  have hQ : ∀ B : ℤ,
      { u : ℤ | u ^ 2 + u * B - ((d : ℤ) - 1) / 4 * B ^ 2 = -((d : ℤ) * (m : ℤ)) }.Finite ∧
      { u : ℤ | u ^ 2 + u * B - ((d : ℤ) - 1) / 4 * B ^ 2 = -((d : ℤ) * (m : ℤ)) }.ncard ≤ 2 :=
    fun B ↦ ncard_quad_solutions_le_two d B (-((d : ℤ) * (m : ℤ)))
  let F : Finset (KernelVec d) :=
    I.biUnion fun B ↦ (hQ B).1.toFinset.biUnion fun u ↦
      I.image fun t ↦ f t ((u : 𝓞 (realQuadField d)) + (B : 𝓞 (realQuadField d)) * realQuadOmega d hd8)
  have himg : (Subtype.val '' A) ⊆ (F : Set (KernelVec d)) := by
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨_, _, u, _, B, hB, hy⟩ := shell_coord_bounds hd hd8 (hA hX)
    rw [abs_of_nonneg (by linarith)] at hB
    obtain ⟨t, ht, hft⟩ := hform X hX
    have hu_sol : u ^ 2 + u * B - ((d : ℤ) - 1) / 4 * B ^ 2 = -((d : ℤ) * (m : ℤ)) := by
      rw [← (realQuadNorm_trace_omega hd hd8 u B).1, ← hy]; exact hnorm X hX
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_biUnion.mpr
      ⟨u, (hQ B).1.mem_toFinset.mpr hu_sol, Finset.mem_image.mpr ⟨t, ht, by rw [← hy]; exact hft.symm⟩⟩⟩)
  have hcardF : (F.card : ℝ) ≤ 18 * T ^ 2 := by
    have hle : F.card ≤ I.card * (2 * I.card) := by
      dsimp only [F]
      refine Finset.card_biUnion_le.trans ?_
      calc
        ∑ B ∈ I, ((hQ B).1.toFinset.biUnion fun u ↦ I.image fun t ↦
            f t ((u : 𝓞 (realQuadField d)) + (B : 𝓞 (realQuadField d)) * realQuadOmega d hd8)).card
          ≤ ∑ B ∈ I, ∑ _u ∈ (hQ B).1.toFinset, I.card :=
            Finset.sum_le_sum fun B _ ↦ Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
        _ ≤ ∑ B ∈ I, 2 * I.card := by
            refine Finset.sum_le_sum fun B _ ↦ ?_
            rw [Finset.sum_const, smul_eq_mul]
            have hcardQ : (hQ B).1.toFinset.card ≤ 2 := by
              rw [← Set.ncard_coe_finset, (hQ B).1.coe_toFinset]; exact (hQ B).2
            exact Nat.mul_le_mul_right _ hcardQ
        _ = I.card * (2 * I.card) := by rw [Finset.sum_const, smul_eq_mul]
    have hI : (I.card : ℝ) ≤ 3 * T := by linarith [card_Icc_neg_floor_le (by linarith : (0 : ℝ) ≤ T)]
    have hleR : (F.card : ℝ) ≤ (I.card : ℝ) * (2 * (I.card : ℝ)) := by exact_mod_cast hle
    nlinarith [show (0 : ℝ) ≤ (I.card : ℝ) by positivity]
  have hncard : A.ncard ≤ F.card := by
    rw [← Set.ncard_image_of_injective A Subtype.coe_injective, ← Set.ncard_coe_finset F]
    exact Set.ncard_le_ncard himg (Finset.finite_toSet F)
  exact le_trans (by exact_mod_cast hncard) hcardF

/-- Explicit lattice-point count on the quadric fiber `q_lat(X) = d * m` (`1 ≤ m`, `1 ≤ T`):
`#{X ∈ kernelFiber d 𝔫 ψ m : kernelNormSq d X ≤ T²} ≤ 700 * T² * (d m + T²)^{1/4}`. -/
theorem ncard_kernelShell_le {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {m : ℕ} (hm : 1 ≤ m) {T : ℝ} (hT : 1 ≤ T) :
    ((kernelShell d 𝔫 ψ m T).ncard : ℝ) ≤
      700 * T ^ 2 * (((d : ℝ) * (m : ℝ)) + T ^ 2) ^ (1 / 4 : ℝ) := by
  classical
  have _ := hm
  set S := kernelShell d 𝔫 ψ m T
  set S₀ : Set (kernelFiber d 𝔫 ψ m) := { X ∈ S | X.1.a = 0 }
  set S₁ : Set (kernelFiber d 𝔫 ψ m) := { X ∈ S | X.1.a ≠ 0 ∧ X.1.c = 0 }
  set S₂ : Set (kernelFiber d 𝔫 ψ m) := { X ∈ S | X.1.a ≠ 0 ∧ X.1.c ≠ 0 }
  have hfinS : S.Finite := finite_kernelShell hd hd8 𝔫 ψ m T
  have hfin0 : S₀.Finite := hfinS.subset fun _ h ↦ h.1
  have hfin1 : S₁.Finite := hfinS.subset fun _ h ↦ h.1
  have hfin2 : S₂.Finite := hfinS.subset fun _ h ↦ h.1
  have hsubS : S ⊆ S₀ ∪ (S₁ ∪ S₂) := fun X hX ↦ by
    by_cases ha : X.1.a = 0
    · exact Or.inl ⟨hX, ha⟩
    · by_cases hc : X.1.c = 0 <;> [exact Or.inr (Or.inl ⟨hX, ha, hc⟩); exact Or.inr (Or.inr ⟨hX, ha, hc⟩)]
  have hsplit : (S.ncard : ℝ) ≤ (S₀.ncard : ℝ) + (S₁.ncard : ℝ) + (S₂.ncard : ℝ) := by
    have h1 : S.ncard ≤ S₀.ncard + (S₁.ncard + S₂.ncard) :=
      (Set.ncard_le_ncard hsubS (hfin0.union (hfin1.union hfin2))).trans
        ((Set.ncard_union_le S₀ (S₁ ∪ S₂)).trans (Nat.add_le_add_left (Set.ncard_union_le S₁ S₂) _))
    exact_mod_cast (by omega : S.ncard ≤ S₀.ncard + S₁.ncard + S₂.ncard)
  have hTabs : |T| = T := abs_of_nonneg (by linarith)
  have hS₀ : (S₀.ncard : ℝ) ≤ 18 * T ^ 2 := by
    refine ncard_zero_coord_le hd hd8 hT (fun c y ↦ ⟨0, y, c⟩) (fun _ h ↦ h.1)
      (fun X hX ↦ by have hq := X.2; simp only [kernelQuadLat, hX.2, mul_zero, zero_mul, zero_add] at hq; linarith)
      (fun X hX ↦ by obtain ⟨_, hc, _⟩ := shell_coord_bounds hd hd8 hX.1; rw [hTabs] at hc; exact ⟨X.1.c, hc, by ext <;> simp [hX.2]⟩)
  have hS₁ : (S₁.ncard : ℝ) ≤ 18 * T ^ 2 := by
    refine ncard_zero_coord_le hd hd8 hT (fun a y ↦ ⟨a, y, 0⟩) (fun _ h ↦ h.1)
      (fun X hX ↦ by have hq := X.2; simp only [kernelQuadLat, hX.2.2, mul_zero, zero_add] at hq; linarith)
      (fun X hX ↦ by obtain ⟨ha, _, _⟩ := shell_coord_bounds hd hd8 hX.1; rw [hTabs] at ha; exact ⟨X.1.a, ha, by ext <;> simp [hX.2.2]⟩)
  have hN1_ne : kernelCofactor 𝔫 ψ ≠ 0 := (kernelModulus_mul_cofactor 𝔫 ψ).2.2.1
  let I := Finset.Icc (-⌊T⌋) ⌊T⌋
  let I₂ := Finset.Icc (-⌊2 * T⌋) ⌊2 * T⌋
  let Y₀ : Finset (𝓞 (realQuadField d)) :=
    ((I₂ ×ˢ I).image fun p ↦
        (p.1 : 𝓞 (realQuadField d)) + (p.2 : 𝓞 (realQuadField d)) * realQuadOmega d hd8).filter
      fun y ↦ (realEmb (realQuadPosPlace d) (y : realQuadField d)) ^ 2 +
        (realEmb (realQuadNegPlace d) (y : realQuadField d)) ^ 2 ≤ T ^ 2
  let K : 𝓞 (realQuadField d) → ℕ := fun y ↦ ((d : ℤ) * (m : ℤ) + realQuadNorm d y).natAbs
  let cOf : 𝓞 (realQuadField d) → ℤ → ℤ := fun y a ↦
    -((d : ℤ) * (m : ℤ) + realQuadNorm d y) / ((kernelCofactor 𝔫 ψ : ℤ) * a)
  let AOf : 𝓞 (realQuadField d) → Finset ℤ := fun y ↦
    (K y).divisors.biUnion fun q ↦ {(q : ℤ), -(q : ℤ)}
  let F₂ : Finset (KernelVec d) := Y₀.biUnion fun y ↦ (AOf y).image fun a ↦ ⟨a, y, cOf y a⟩
  have himg₂ : (Subtype.val '' S₂) ⊆ (F₂ : Set (KernelVec d)) := by
    rintro _ ⟨X, hX, rfl⟩
    have hXshell : kernelNormSq d X.1 ≤ T ^ 2 := hX.1
    obtain ⟨_, _, u, hu, B, hB, hy⟩ := shell_coord_bounds hd hd8 hXshell
    rw [hTabs] at hu hB
    have hy_mem : X.1.y ∈ Y₀ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(u, B), Finset.mem_product.mpr ⟨hu, hB⟩, hy.symm⟩, ?_⟩
      dsimp [kernelNormSq] at hXshell; nlinarith [sq_nonneg (X.1.a : ℝ), sq_nonneg (X.1.c : ℝ)]
    have hq_eq : (kernelCofactor 𝔫 ψ : ℤ) * X.1.a * X.1.c =
        -((d : ℤ) * (m : ℤ) + realQuadNorm d X.1.y) := by
      have hq := X.2; dsimp [kernelQuadLat] at hq; linarith
    have hK_ne : K X.1.y ≠ 0 := Int.natAbs_ne_zero.mpr (neg_ne_zero.mp (by
      rw [← hq_eq]; exact mul_ne_zero (mul_ne_zero (Int.natCast_ne_zero.mpr hN1_ne) hX.2.1) hX.2.2))
    have ha_dvd : X.1.a.natAbs ∣ K X.1.y := by
      have h := congrArg Int.natAbs hq_eq
      rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at h
      exact ⟨kernelCofactor 𝔫 ψ * X.1.c.natAbs, by dsimp only [K]; rw [← h]; ring⟩
    have ha_mem : X.1.a ∈ AOf X.1.y := by
      refine Finset.mem_biUnion.mpr ⟨X.1.a.natAbs, Nat.mem_divisors.mpr ⟨ha_dvd, hK_ne⟩, ?_⟩
      rcases Int.natAbs_eq X.1.a with h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))
    have hc_eq : cOf X.1.y X.1.a = X.1.c := by
      dsimp [cOf]; rw [← hq_eq]
      exact Int.mul_ediv_cancel_left X.1.c (mul_ne_zero (Int.natCast_ne_zero.mpr hN1_ne) hX.2.1)
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨X.1.y, hy_mem,
      Finset.mem_image.mpr ⟨X.1.a, ha_mem, by ext <;> simp [hc_eq]⟩⟩)
  have hY₀_card : (Y₀.card : ℝ) ≤ 15 * T ^ 2 := by
    have h1 : Y₀.card ≤ I₂.card * I.card :=
      (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (Finset.card_product _ _).le)
    have hI : (I.card : ℝ) ≤ 3 * T := by linarith [card_Icc_neg_floor_le (by linarith : (0 : ℝ) ≤ T)]
    have hI₂ : (I₂.card : ℝ) ≤ 5 * T := by linarith [card_Icc_neg_floor_le (by linarith : (0 : ℝ) ≤ 2 * T)]
    have h1R : (Y₀.card : ℝ) ≤ (I₂.card : ℝ) * (I.card : ℝ) := by exact_mod_cast h1
    nlinarith [show (0 : ℝ) ≤ (I.card : ℝ) by positivity, show (0 : ℝ) ≤ (I₂.card : ℝ) by positivity]
  have hA_card : ∀ y ∈ Y₀, ((AOf y).card : ℝ) ≤ 24 * (((d : ℝ) * (m : ℝ)) + T ^ 2) ^ (1 / 4 : ℝ) := by
    intro y hy
    by_cases hK0 : K y = 0
    · simp [AOf, hK0]; positivity
    · have hdiv := card_divisors_le_twelve_rpow (Nat.pos_of_ne_zero hK0)
      have hA_le : (AOf y).card ≤ 2 * (K y).divisors.card := by
        dsimp only [AOf]
        refine Finset.card_biUnion_le.trans ?_
        calc
          ∑ q ∈ (K y).divisors, ({(q : ℤ), -(q : ℤ)} : Finset ℤ).card
            ≤ ∑ _q ∈ (K y).divisors, 2 := Finset.sum_le_sum fun q _ ↦
              (Finset.card_insert_le _ _).trans (by simp)
          _ = 2 * (K y).divisors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hy_sq := (Finset.mem_filter.mp hy).2
      have hnorm_le : |(realQuadNorm d y : ℝ)| ≤ T ^ 2 := by
        rw [realQuadNorm_eq_mul_realEmb hd hd8 y, abs_mul]
        nlinarith [sq_nonneg (|realEmb (realQuadPosPlace d) (y : realQuadField d)| -
          |realEmb (realQuadNegPlace d) (y : realQuadField d)|),
          sq_abs (realEmb (realQuadPosPlace d) (y : realQuadField d)),
          sq_abs (realEmb (realQuadNegPlace d) (y : realQuadField d))]
      have hKR : ((K y : ℕ) : ℝ) ≤ (d : ℝ) * (m : ℝ) + T ^ 2 := by
        have hK_abs : ((K y : ℕ) : ℝ) = |(d : ℝ) * (m : ℝ) + (realQuadNorm d y : ℝ)| := by
          dsimp only [K]; rw [← Int.cast_natCast, Int.natCast_natAbs]; push_cast; rfl
        rw [hK_abs]
        calc
          |(d : ℝ) * (m : ℝ) + (realQuadNorm d y : ℝ)|
            ≤ |(d : ℝ) * (m : ℝ)| + |(realQuadNorm d y : ℝ)| := abs_add_le _ _
          _ = (d : ℝ) * (m : ℝ) + |(realQuadNorm d y : ℝ)| := by rw [abs_of_nonneg (by positivity)]
          _ ≤ (d : ℝ) * (m : ℝ) + T ^ 2 := by linarith
      have hrpow_le : ((K y : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ ((d : ℝ) * (m : ℝ) + T ^ 2) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hKR (by norm_num)
      have hA_leR : ((AOf y).card : ℝ) ≤ 2 * ((K y).divisors.card : ℝ) := by exact_mod_cast hA_le
      nlinarith
  have hS₂ : (S₂.ncard : ℝ) ≤ 360 * T ^ 2 * (((d : ℝ) * (m : ℝ)) + T ^ 2) ^ (1 / 4 : ℝ) := by
    have hncard : S₂.ncard ≤ F₂.card := by
      rw [← Set.ncard_image_of_injective S₂ Subtype.coe_injective, ← Set.ncard_coe_finset F₂]
      exact Set.ncard_le_ncard himg₂ (Finset.finite_toSet F₂)
    have hnat : F₂.card ≤ ∑ y ∈ Y₀, (AOf y).card := by
      dsimp only [F₂]
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
    have hF₂_le : (F₂.card : ℝ) ≤ (Y₀.card : ℝ) * (24 * (((d : ℝ) * (m : ℝ)) + T ^ 2) ^ (1 / 4 : ℝ)) := by
      calc
        (F₂.card : ℝ) ≤ ∑ y ∈ Y₀, ((AOf y).card : ℝ) := by exact_mod_cast hnat
        _ ≤ ∑ _y ∈ Y₀, (24 * (((d : ℝ) * (m : ℝ)) + T ^ 2) ^ (1 / 4 : ℝ)) := Finset.sum_le_sum hA_card
        _ = (Y₀.card : ℝ) * (24 * (((d : ℝ) * (m : ℝ)) + T ^ 2) ^ (1 / 4 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hbase_nonneg : 0 ≤ 24 * (((d : ℝ) * (m : ℝ)) + T ^ 2) ^ (1 / 4 : ℝ) := by positivity
    calc
      (S₂.ncard : ℝ) ≤ (F₂.card : ℝ) := by exact_mod_cast hncard
      _ ≤ (Y₀.card : ℝ) * (24 * (((d : ℝ) * (m : ℝ)) + T ^ 2) ^ (1 / 4 : ℝ)) := hF₂_le
      _ ≤ (15 * T ^ 2) * (24 * (((d : ℝ) * (m : ℝ)) + T ^ 2) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hY₀_card hbase_nonneg
      _ = 360 * T ^ 2 * (((d : ℝ) * (m : ℝ)) + T ^ 2) ^ (1 / 4 : ℝ) := by ring
  have hrpow_ge_one : 1 ≤ (((d : ℝ) * (m : ℝ)) + T ^ 2) ^ (1 / 4 : ℝ) := by
    refine Real.one_le_rpow ?_ (by norm_num)
    have hdm : 0 ≤ (d : ℝ) * (m : ℝ) := by positivity
    nlinarith
  nlinarith [show (0 : ℝ) ≤ T ^ 2 by positivity]

end Lib.HilbertGalois.Rational
