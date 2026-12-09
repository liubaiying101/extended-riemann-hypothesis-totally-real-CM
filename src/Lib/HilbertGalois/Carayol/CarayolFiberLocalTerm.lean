module

public import Lib.General.Combinatorics
public import Lib.HilbertGalois.Carayol.CarayolSymCauchy
public import Lib.HilbertGalois.Carayol.ImaginaryQuadSplit
public import Lib.HilbertGalois.Carayol.KugaSatoBundle
import Lib.HilbertGalois.Carayol.CarayolRealSplitting
import Lib.Shimura.Uniformisation.HolomorphicFamilies

/-!
# Carayol quaternionic Kuga–Sato fiber local term & Morita separation (`K5`)

Models the Woods Hole fiber local-term polynomial on `A^ν` (`ν = kugaSatoExp w`) with
`𝓞 E_d`-multiplier `2 α`, and proves Morita separation & top Hodge-weight extraction:
1. `carayolElemSymm4Poly` & `rootCoeffEval_carayolElemSymm4Poly`: universal degree-4 symmetric poly.
2. `carayolFiberLieRoots`, `carayolFiberLocalTerm`, `eval_one_carayolFiberLocalTerm`:
   split `(2, 2)` and ramified `(0, 4)` Morita-`2` fiber polynomials evaluating at `1` to the norm.
3. `carayol_morita_separation_of_null` & `carayol_morita_separation_trace_of_null`:
   extracting `coeff (w.k τ₀ - 1)` isolates the Cauchy combination of `tr(D.indefWeightRep τ₀ w_b γ)`.
-/

@[expose] public section
noncomputable section
open NumberField Complex Matrix Polynomial Finset
open scoped Quaternion Matrix NumberField
namespace Lib.HilbertGalois.Carayol
section UniversalPoly
/-- Universal degree-4 polynomial realizing `hₙ(r₀, r₁, r₂, r₃)` on coefficients of `(X - r₀)⋯(X - r₃)`. -/
def carayolElemSymm4Poly (n : ℕ) : MvPolynomial (Fin 4) ℤ :=
  (Polynomial.X ^ (n + 3) %ₘ Polynomial.freeMonic ℤ 4).coeff 3

lemma carayolElemSymm4Poly_totalDegree_le (n : ℕ) : (carayolElemSymm4Poly n).totalDegree ≤ n := by
  have hdeg_step (m : ℕ) : ∀ k, ((Polynomial.X ^ (m + 3) %ₘ Polynomial.freeMonic ℤ 4).coeff k).totalDegree ≤ m := by
    induction m with
    | zero =>
      intro k; have hk : Polynomial.X ^ (0 + 3) %ₘ Polynomial.freeMonic ℤ 4 = Polynomial.X ^ 3 :=
        Polynomial.modByMonic_eq_self_iff (Polynomial.monic_freeMonic ℤ 4) |>.mpr
          (by rw [Polynomial.degree_freeMonic, Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by decide))
      rw [hk, Polynomial.coeff_X_pow]; split_ifs <;> simp
    | succ m ih =>
      have hdiv : Polynomial.freeMonic ℤ 4 ∣
          Polynomial.X ^ (m + 1 + 3) - (Polynomial.X * (Polynomial.X ^ (m + 3) %ₘ Polynomial.freeMonic ℤ 4) -
            Polynomial.C ((Polynomial.X ^ (m + 3) %ₘ Polynomial.freeMonic ℤ 4).coeff 3) * Polynomial.freeMonic ℤ 4) := by
        have hm := Polynomial.modByMonic_add_div (Polynomial.X ^ (m + 3)) (Polynomial.freeMonic ℤ 4)
        have hm' : Polynomial.X ^ (m + 1 + 3) = Polynomial.X *
            (Polynomial.X ^ (m + 3) %ₘ Polynomial.freeMonic ℤ 4 +
              Polynomial.freeMonic ℤ 4 * (Polynomial.X ^ (m + 3) /ₘ Polynomial.freeMonic ℤ 4)) := by
          rw [hm, show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ']
        exact ⟨Polynomial.X * (Polynomial.X ^ (m + 3) /ₘ Polynomial.freeMonic ℤ 4) +
          Polynomial.C ((Polynomial.X ^ (m + 3) %ₘ Polynomial.freeMonic ℤ 4).coeff 3), by rw [hm']; ring⟩
      have hlt : (Polynomial.X * (Polynomial.X ^ (m + 3) %ₘ Polynomial.freeMonic ℤ 4) -
          Polynomial.C ((Polynomial.X ^ (m + 3) %ₘ Polynomial.freeMonic ℤ 4).coeff 3) * Polynomial.freeMonic ℤ 4).degree <
          (Polynomial.freeMonic ℤ 4).degree := by
        have hrem_coeff : ∀ j ≥ 4, (Polynomial.X ^ (m + 3) %ₘ Polynomial.freeMonic ℤ 4).coeff j = 0 :=
          Polynomial.degree_lt_iff_coeff_zero _ 4 |>.mp
            (by rw [← Polynomial.degree_freeMonic (R := ℤ)]; exact Polynomial.degree_modByMonic_lt _ (Polynomial.monic_freeMonic ℤ 4))
        rw [Polynomial.degree_freeMonic]; refine Polynomial.degree_lt_iff_coeff_zero _ 4 |>.mpr fun j hj ↦ ?_
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]; rcases j with _ | j; · omega
        · rw [Polynomial.coeff_X_mul]; by_cases hj3 : j = 3
          · subst hj3; rw [show (3 + 1 : ℕ) = (Polynomial.freeMonic ℤ 4).natDegree by rw [Polynomial.natDegree_freeMonic],
              (Polynomial.monic_freeMonic ℤ 4).coeff_natDegree, mul_one, sub_self]
          · have hF : (Polynomial.freeMonic ℤ 4).coeff (j + 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_freeMonic]; omega)
            rw [hrem_coeff j (by omega), hF, mul_zero, sub_zero]
      have hstep : Polynomial.X ^ (m + 1 + 3) %ₘ Polynomial.freeMonic ℤ 4 =
          Polynomial.X * (Polynomial.X ^ (m + 3) %ₘ Polynomial.freeMonic ℤ 4) -
            Polynomial.C ((Polynomial.X ^ (m + 3) %ₘ Polynomial.freeMonic ℤ 4).coeff 3) * Polynomial.freeMonic ℤ 4 :=
        (Polynomial.modByMonic_eq_of_dvd_sub (Polynomial.monic_freeMonic ℤ 4) hdiv).trans
          (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_freeMonic ℤ 4) |>.mpr hlt)
      intro k; rw [hstep, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rcases k with _ | k <;> [simp; exact by rw [Polynomial.coeff_X_mul]; exact (ih k).trans (Nat.le_succ m)]
      · have hc : ((Polynomial.freeMonic ℤ 4).coeff k).totalDegree ≤ 1 := by
          by_cases hk5 : k < 5
          · interval_cases k <;> simp [Polynomial.coeff_freeMonic, MvPolynomial.totalDegree_X]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_freeMonic]; omega)]; simp
        exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (ih 3) hc)
  exact hdeg_step n 3

private lemma coeff_modByMonic_mul_X_sub_C {R : Type} [CommRing R] [IsDomain R] {f : R[X]}
    (hf : f.Monic) (hd : 1 ≤ f.natDegree) (a : R) (n : ℕ) :
    (Polynomial.X ^ (n + f.natDegree) %ₘ (f * (Polynomial.X - Polynomial.C a))).coeff f.natDegree =
      ∑ m ∈ range (n + 1), a ^ (n - m) * (Polynomial.X ^ (m + f.natDegree - 1) %ₘ f).coeff (f.natDegree - 1) := by
  set d := f.natDegree
  set P : R[X] := ∑ m ∈ range (n + 1), Polynomial.C (a ^ (n - m)) * (Polynomial.X ^ (m + d - 1) %ₘ f)
  set Q : R[X] := ∑ m ∈ range (n + 1), Polynomial.C (a ^ (n - m)) * (Polynomial.X ^ (m + d - 1) /ₘ f)
  set Rem : R[X] := (Polynomial.X - Polynomial.C a) * P + Polynomial.C (a ^ (n + 1)) * Polynomial.X ^ (d - 1)
  have htele : (Polynomial.X - Polynomial.C a) * (∑ m ∈ range (n + 1), Polynomial.C (a ^ (n - m)) * Polynomial.X ^ (m + d - 1)) =
      Polynomial.X ^ (n + d) - Polynomial.C (a ^ (n + 1)) * Polynomial.X ^ (d - 1) := by
    rw [mul_sum, sum_congr rfl fun m hm ↦ ?_, sum_range_sub (fun m ↦ Polynomial.C (a ^ (n + 1 - m)) * Polynomial.X ^ (m + d - 1)) (n + 1)]
    · simp only [Nat.sub_self, pow_zero, map_one, one_mul, Nat.zero_add, Nat.sub_zero, show n + 1 + d - 1 = n + d by omega]
    · have hm' := mem_range.mp hm
      rw [sub_mul, ← mul_assoc, mul_comm Polynomial.X (Polynomial.C _), mul_assoc, ← pow_succ',
        show m + d - 1 + 1 = m + 1 + d - 1 by omega, show n + 1 - (m + 1) = n - m by omega,
        ← mul_assoc, ← map_mul, show a * a ^ (n - m) = a ^ (n + 1 - m) by rw [show n + 1 - m = (n - m) + 1 by omega, pow_succ']]
  have hdiv_mod : ∑ m ∈ range (n + 1), Polynomial.C (a ^ (n - m)) * Polynomial.X ^ (m + d - 1) = P + Q * f := by
    simp only [P, Q, sum_mul, mul_assoc, ← sum_add_distrib]
    exact sum_congr rfl fun m _ ↦ by rw [← mul_add, mul_comm _ f, Polynomial.modByMonic_add_div]
  have hdvd : f * (Polynomial.X - Polynomial.C a) ∣ Polynomial.X ^ (n + d) - Rem := ⟨Q, by
    rw [hdiv_mod, mul_add] at htele; dsimp only [Rem]
    rw [show Polynomial.X ^ (n + d) - ((Polynomial.X - Polynomial.C a) * P + Polynomial.C (a ^ (n + 1)) * Polynomial.X ^ (d - 1)) =
      (Polynomial.X ^ (n + d) - Polynomial.C (a ^ (n + 1)) * Polynomial.X ^ (d - 1)) - (Polynomial.X - Polynomial.C a) * P by ring, ← htele]; ring⟩
  have hsum_coeff {ι : Type} (s : Finset ι) (g : ι → R[X]) (k : ℕ) : (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
    classical exact Finset.induction_on s (by simp) fun u t hu ih ↦ by rw [Finset.sum_insert hu, coeff_add, ih, Finset.sum_insert hu]
  have hP_coeff : ∀ k ≥ d, P.coeff k = 0 := fun k hk ↦ by
    dsimp only [P]; rw [hsum_coeff]; exact sum_eq_zero fun m _ ↦ by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_degree_lt
        ((Polynomial.degree_modByMonic_lt _ hf).trans_eq (Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero hf)) |>.trans_le (WithBot.coe_le_coe.mpr hk)), mul_zero]
  have hRem_deg : Rem.degree < (f * (Polynomial.X - Polynomial.C a)).degree := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero (hf.mul (Polynomial.monic_X_sub_C a))),
      Polynomial.Monic.natDegree_mul hf (Polynomial.monic_X_sub_C a), Polynomial.natDegree_X_sub_C]
    refine (Polynomial.degree_lt_iff_coeff_zero Rem (d + 1)).mpr fun k hk ↦ ?_
    dsimp only [Rem]; rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega), add_zero,
      sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hP_coeff k (by omega), mul_zero, sub_zero]
    rcases k with _ | k
    · omega
    · rw [Polynomial.coeff_X_mul, hP_coeff k (by omega)]
  have hrem_eq := (Polynomial.modByMonic_eq_of_dvd_sub (hf.mul (Polynomial.monic_X_sub_C a)) hdvd).trans
    (Polynomial.modByMonic_eq_self_iff (hf.mul (Polynomial.monic_X_sub_C a)) |>.mpr hRem_deg)
  have hXP : ((Polynomial.X - Polynomial.C a) * P).coeff d = P.coeff (d - 1) := by
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hP_coeff d le_rfl, mul_zero, sub_zero]
    conv_lhs => rw [show d = (d - 1) + 1 by omega, Polynomial.coeff_X_mul]
  rw [hrem_eq]; dsimp only [Rem]; rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega), add_zero, hXP]
  dsimp only [P]; rw [hsum_coeff]; exact sum_congr rfl fun m _ ↦ Polynomial.coeff_C_mul _

lemma rootCoeffEval_carayolElemSymm4Poly {R : Type} [CommRing R] [IsDomain R] (r : Fin 4 → R) (n : ℕ) :
    New.Variety.rootCoeffEval (Multiset.ofList [r 0, r 1, r 2, r 3]) (carayolElemSymm4Poly n) =
      carayolCompleteHomog4 r n := by
  let f₀ : R[X] := Polynomial.X - Polynomial.C (r 0); let f₁ : R[X] := f₀ * (Polynomial.X - Polynomial.C (r 1))
  let f₂ : R[X] := f₁ * (Polynomial.X - Polynomial.C (r 2)); let f₃ : R[X] := f₂ * (Polynomial.X - Polynomial.C (r 3))
  have hf₀ := Polynomial.monic_X_sub_C (r 0); have hf₁ := hf₀.mul (Polynomial.monic_X_sub_C (r 1)); have hf₂ := hf₁.mul (Polynomial.monic_X_sub_C (r 2))
  have hd₀ : f₀.natDegree = 1 := Polynomial.natDegree_X_sub_C _
  have hd₁ : f₁.natDegree = 2 := by rw [hf₀.natDegree_mul (Polynomial.monic_X_sub_C _), hd₀, Polynomial.natDegree_X_sub_C]
  have hd₂ : f₂.natDegree = 3 := by rw [hf₁.natDegree_mul (Polynomial.monic_X_sub_C _), hd₁, Polynomial.natDegree_X_sub_C]
  let φ := (MvPolynomial.mapEquivMonic ℤ R 4).symm (.mk (Lagrange.nodal univ r) Lagrange.nodal_monic (by simp))
  have hmap : (Polynomial.freeMonic ℤ 4).map φ = f₃ := by
    have h0 : (Polynomial.freeMonic ℤ 4).map φ = Lagrange.nodal univ r :=
      congrArg Subtype.val ((MvPolynomial.mapEquivMonic ℤ R 4).apply_symm_apply _)
    rw [h0]; simp only [Lagrange.nodal, Fin.prod_univ_four, f₃, f₂, f₁, f₀]
  have hφ : New.Variety.rootCoeffEval (a := 4) (Multiset.ofList [r 0, r 1, r 2, r 3]) = φ :=
    MvPolynomial.algHom_ext fun k ↦ by
      rw [show (Multiset.ofList [r 0, r 1, r 2, r 3] : Multiset R) = univ.val.map r from rfl]
      simp [New.Variety.rootCoeffEval, φ, MvPolynomial.mapEquivMonic, Lagrange.nodal, ← Fin.prod_ofFn]
  have hcoe : New.Variety.rootCoeffEval (a := 4) (Multiset.ofList [r 0, r 1, r 2, r 3]) (carayolElemSymm4Poly n) =
      (Polynomial.X ^ (n + 3) %ₘ f₃).coeff 3 := by
    rw [hφ]; unfold carayolElemSymm4Poly
    rw [← AlgHom.coe_toRingHom, ← Polynomial.coeff_map, Polynomial.map_modByMonic _ (Polynomial.monic_freeMonic ℤ 4),
      Polynomial.map_pow, Polynomial.map_X, hmap]
  rw [hcoe]
  have hstep1 (m : ℕ) : (Polynomial.X ^ (m + 1) %ₘ f₁).coeff 1 = carayolCompleteHomog2 (r 0) (r 1) m := by
    have h := coeff_modByMonic_mul_X_sub_C hf₀ (hd₀ ▸ le_rfl) (r 1) m; rw [hd₀] at h
    rw [h, carayolCompleteHomog2_comm, carayolCompleteHomog2]; refine sum_congr rfl fun x _ ↦ ?_
    simp only [Polynomial.modByMonic_X_sub_C_eq_C_eval, Polynomial.eval_X_pow, Nat.add_sub_cancel, Polynomial.coeff_C, ↓reduceIte, mul_comm]
  have hstep2 (m : ℕ) : (Polynomial.X ^ (m + 2) %ₘ f₂).coeff 2 = ∑ l ∈ range (m + 1), carayolCompleteHomog2 (r 0) (r 1) l * r 2 ^ (m - l) := by
    have h := coeff_modByMonic_mul_X_sub_C hf₁ (by rw [hd₁]; decide) (r 2) m; rw [hd₁] at h
    rw [h]; refine sum_congr rfl fun l _ ↦ by rw [show l + 2 - 1 = l + 1 by omega, show (2 : ℕ) - 1 = 1 by decide, hstep1, mul_comm]
  have hstep3 := coeff_modByMonic_mul_X_sub_C hf₂ (by rw [hd₂]; decide) (r 3) n; rw [hd₂] at hstep3
  rw [hstep3, show ∑ m ∈ range (n + 1), r 3 ^ (n - m) * (Polynomial.X ^ (m + 3 - 1) %ₘ f₂).coeff (3 - 1) =
      ∑ m ∈ range (n + 1), ∑ l ∈ range (m + 1), r 3 ^ (n - m) * (carayolCompleteHomog2 (r 0) (r 1) l * r 2 ^ (m - l)) from
    sum_congr rfl fun m _ ↦ by rw [show m + 3 - 1 = m + 2 by omega, show (3 : ℕ) - 1 = 2 by decide, hstep2, mul_sum]]
  rw [show ∑ m ∈ range (n + 1), ∑ l ∈ range (m + 1), r 3 ^ (n - m) * (carayolCompleteHomog2 (r 0) (r 1) l * r 2 ^ (m - l)) =
      ∑ m ∈ range (n + 1), ∑ l ∈ range (n + 1), if l ≤ m then r 3 ^ (n - m) * (carayolCompleteHomog2 (r 0) (r 1) l * r 2 ^ (m - l)) else 0 from
    sum_congr rfl fun m hm ↦ by have := mem_range.mp hm; rw [← sum_filter, show (range (n + 1)).filter (· ≤ m) = range (m + 1) by ext l; simp only [mem_filter, mem_range]; omega]]
  rw [Finset.sum_comm]; unfold carayolCompleteHomog4
  refine sum_congr rfl fun l hl ↦ ?_; have hl' := mem_range.mp hl
  rw [← sum_filter, show (range (n + 1)).filter (l ≤ ·) = Ico l (n + 1) by ext m; simp only [mem_filter, mem_range, mem_Ico]; omega,
    Finset.sum_Ico_eq_sum_range, show n + 1 - l = n - l + 1 by omega]
  conv_rhs => rw [carayolCompleteHomog2_comm (r 2) (r 3) (n - l)]; dsimp only [carayolCompleteHomog2]
  rw [mul_sum]; refine sum_congr rfl fun j hj ↦ ?_; have hj' := mem_range.mp hj
  rw [show n - (l + j) = n - l - j by omega, show l + j - l = j by omega]
  conv_lhs => dsimp only [carayolCompleteHomog2]
  ring

lemma rootCoeffEval_carayolElemSymm4Poly' {R : Type} [CommRing R] [IsDomain R] (a b c d : R) (n : ℕ) :
    New.Variety.rootCoeffEval (Multiset.ofList [a, b, c, d]) (carayolElemSymm4Poly n) =
      carayolCompleteHomog4 ![a, b, c, d] n := rootCoeffEval_carayolElemSymm4Poly ![a, b, c, d] n

end UniversalPoly

section FiberLocalTerm

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Lie roots on `H¹(A)_σ` (`card = 4`) in `ℂ[X]`: signature `(2, 2)` with Morita mult `2` at `τ₀`,
and signature `(0, 4)` with Morita mult `2` at `τ ≠ τ₀`. -/
def carayolFiberLieRoots (τ₀ : InfinitePlace F) (μ₁ μ₂ : InfinitePlace F → ℂ)
    {d : ℕ} (σ : cmCompositum F d →+* ℂ) : Multiset (Polynomial ℂ) :=
  let τ := InfinitePlace.mk (σ.comp (algebraMap F (cmCompositum F d)))
  open scoped Classical in
  if τ = τ₀ then Multiset.ofList [C (μ₁ τ₀) * X, C (μ₁ τ₀) * X, C (μ₂ τ₀), C (μ₂ τ₀)]
  else Multiset.ofList [C (μ₁ τ), C (μ₂ τ), C (μ₁ τ), C (μ₂ τ)]

omit [NumberField F] [IsTotallyReal F] in
lemma carayolFiberLieRoots_card {d : ℕ} (τ₀ : InfinitePlace F) (μ₁ μ₂ : InfinitePlace F → ℂ)
    (σ : cmCompositum F d →+* ℂ) : (carayolFiberLieRoots τ₀ μ₁ μ₂ σ).card = 4 := by
  unfold carayolFiberLieRoots; dsimp only; split_ifs <;> rfl

/-- Carayol Woods Hole fiber local term polynomial on `A^ν` at an isolated fixed point with
`τ₀`-base factor `(μ₁ X - μ₂) / (μ₁ - μ₂)` and `𝓞 E_d`-multiplier `α : Fin ν → 𝓞 E_d`. -/
def carayolFiberLocalTerm {d ν : ℕ} (τ₀ : InfinitePlace F) (μ₁ μ₂ : InfinitePlace F → ℂ)
    (α : Fin ν → 𝓞 (cmCompositum F d)) : Polynomial ℂ :=
  ((C (μ₁ τ₀) * X - C (μ₂ τ₀)) * C ((μ₁ τ₀ - μ₂ τ₀)⁻¹)) *
    ∏ i : Fin ν, ∏ σ : cmCompositum F d →+* ℂ,
      ((carayolFiberLieRoots τ₀ μ₁ μ₂ σ).map fun t ↦ 1 - C (σ (α i : cmCompositum F d)) * t).prod

omit [IsTotallyReal F] in
/-- At `X = 1`, `carayolFiberLocalTerm` evaluates to `∏_i ∏_σ det_{M₂}(1 - σ(α_i) γ_σ)^2`. -/
theorem eval_one_carayolFiberLocalTerm {d ν : ℕ} (τ₀ : InfinitePlace F) {μ₁ μ₂ : InfinitePlace F → ℂ}
    (hdiff : μ₁ τ₀ ≠ μ₂ τ₀) (α : Fin ν → 𝓞 (cmCompositum F d)) :
    (carayolFiberLocalTerm τ₀ μ₁ μ₂ α).eval 1 =
      ∏ i : Fin ν, ∏ σ : cmCompositum F d →+* ℂ,
        let τ := InfinitePlace.mk (σ.comp (algebraMap F (cmCompositum F d)))
        ((1 - σ (α i : cmCompositum F d) * μ₁ τ) * (1 - σ (α i : cmCompositum F d) * μ₂ τ)) ^ 2 := by
  unfold carayolFiberLocalTerm
  simp only [eval_mul, eval_sub, eval_C, eval_X, mul_one, mul_inv_cancel₀ (sub_ne_zero.mpr hdiff),
    one_mul, eval_prod, eval_multiset_prod, Multiset.map_map, Function.comp_def]
  refine Fintype.prod_congr _ _ fun i ↦ Fintype.prod_congr _ _ fun σ ↦ ?_
  unfold carayolFiberLieRoots; dsimp only; split_ifs with h
  · subst h; simp only [Multiset.map_coe, List.map_cons, List.map_nil, Multiset.prod_coe,
      List.prod_cons, List.prod_nil, mul_one, eval_one, eval_mul, eval_C, eval_X]; ring
  · simp only [Multiset.map_coe, List.map_cons, List.map_nil, Multiset.prod_coe,
      List.prod_cons, List.prod_nil, mul_one, eval_one, eval_C]; ring

/-- **Morita Separation (`K5` polynomial identity)**: vanishing of a `ℂ`-linear functional `L` on
`j ↦ C(c_pt j) * carayolFiberLocalTerm τ₀ (μ₁ j) (μ₂ j) (2 * α)` for all `α` isolates the product
of the `(2, 2)` split factor at `τ₀` and the Morita-`2` Cauchy sums at `τ ≠ τ₀`. -/
theorem carayol_morita_separation_of_null {τ₀ : InfinitePlace F}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w : QuatWeight F} (hw : ∀ τ, 2 ≤ w.k τ)
    {J : Type*} (c_pt : J → ℂ) (μ₁ μ₂ : J → InfinitePlace F → ℂ)
    (L : (J → Polynomial ℂ) →ₗ[ℂ] ℂ)
    (hnull : ∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
      L (fun j ↦ C (c_pt j) * carayolFiberLocalTerm τ₀ (μ₁ j) (μ₂ j) (2 * α)) = 0) :
    L (fun j ↦ C (c_pt j) * ((C (μ₁ j τ₀) * X - C (μ₂ j τ₀)) * C ((μ₁ j τ₀ - μ₂ j τ₀)⁻¹)) *
      carayolCompleteHomog4 ![C (μ₁ j τ₀) * X, C (μ₁ j τ₀) * X, C (μ₂ j τ₀), C (μ₂ j τ₀)] (w.k τ₀ - 2) *
      ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        C (∑ k ∈ range ((w.k τ.1 - 2) / 2 + 1),
          ((w.k τ.1 - 1 - 2 * k : ℕ) : ℂ) * (μ₁ j τ.1 * μ₂ j τ.1) ^ k *
            carayolCompleteHomog2 (μ₁ j τ.1) (μ₂ j τ.1) (w.k τ.1 - 2 - 2 * k))) = 0 := by
  classical
  let E := cmCompositum F d
  let proj : (E →+* ℂ) → InfinitePlace F := fun σ ↦ InfinitePlace.mk (σ.comp (algebraMap F E))
  let q : (E →+* ℂ) → MvPolynomial (Fin 4) ℤ := fun σ ↦
    if σ = cmEmbAt F d (proj σ) then carayolElemSymm4Poly (w.k (proj σ) - 2) else 1
  have h_deg : ∀ σ : E →+* ℂ, (q σ).totalDegree ≤ Fintype.card (Fin (kugaSatoExp w)) := fun σ ↦ by
    rw [Fintype.card_fin]; dsimp only [q]; split_ifs
    · unfold kugaSatoExp
      exact (carayolElemSymm4Poly_totalDegree_le _).trans
        (Finset.single_le_sum (f := fun τ : InfinitePlace F ↦ w.k τ - 2) (fun _ _ ↦ Nat.zero_le _) (mem_univ (proj σ)))
    · simp
  let wgt (j : J) : Polynomial ℂ := C (c_pt j) * ((C (μ₁ j τ₀) * X - C (μ₂ j τ₀)) * C ((μ₁ j τ₀ - μ₂ j τ₀)⁻¹))
  let L' : (J → Polynomial ℂ) →ₗ[ℂ] ℂ :=
    { toFun g := L fun j ↦ wgt j * g j
      map_add' f g := by rw [show (fun j ↦ wgt j * (f + g) j) = (fun j ↦ wgt j * f j) + (fun j ↦ wgt j * g j) from
        funext fun j ↦ by simp only [Pi.add_apply, mul_add], map_add]
      map_smul' a f := by rw [show (fun j ↦ wgt j * (a • f) j) = a • fun j ↦ wgt j * f j from
        funext fun j ↦ by simp only [Pi.smul_apply, Algebra.smul_def, mul_left_comm], map_smul]; rfl }
  have hL' : ∀ α : Fin (kugaSatoExp w) → 𝓞 E, L' (fun j ↦ ∏ i : Fin (kugaSatoExp w), ∏ σ : E →+* ℂ,
      ((carayolFiberLieRoots τ₀ (μ₁ j) (μ₂ j) σ).map fun t ↦
        1 - algebraMap ℂ (Polynomial ℂ) (σ (2 * α i : 𝓞 E)) * t).prod) = 0 := fun α ↦ by
    have heq : (fun j ↦ wgt j * ∏ i : Fin (kugaSatoExp w), ∏ σ : E →+* ℂ, ((carayolFiberLieRoots τ₀ (μ₁ j) (μ₂ j) σ).map
        fun t ↦ 1 - algebraMap ℂ (Polynomial ℂ) (σ (2 * α i : 𝓞 E)) * t).prod) =
        fun j ↦ C (c_pt j) * carayolFiberLocalTerm τ₀ (μ₁ j) (μ₂ j) (2 * α) := funext fun j ↦ by
      dsimp only [E, wgt, carayolFiberLocalTerm]
      simp only [mul_assoc, C_eq_algebraMap, Pi.mul_apply, Pi.ofNat_apply, map_mul]
    rw [show L' _ = L _ from rfl, heq]; exact hnull α
  have hres := New.Variety.map_prod_rootCoeffEval_eq_zero h_deg
    (New.Variety.algebraicIndependent_embedding_two_mul (ι := Fin (kugaSatoExp w)) (E := E))
    (fun j σ ↦ carayolFiberLieRoots_card τ₀ (μ₁ j) (μ₂ j) σ) L' hL'
  have hproj (τ : InfinitePlace F) : proj (cmEmbAt F d τ) = τ := by
    change InfinitePlace.mk ((cmEmbAt F d τ).comp (algebraMap F E)) = τ
    rw [← InfinitePlace.mk_embedding τ]; congr 1; ext1 c
    simpa [HilbertModularForms.realEmb, InfinitePlace.embedding_of_isReal_apply] using (cmEmbAt_spec (F := F) d τ).1 c
  have hcm_inj : Function.Injective (cmEmbAt F d : InfinitePlace F → (E →+* ℂ)) :=
    fun τ₁ τ₂ h ↦ by simpa only [hproj] using congrArg proj h
  have hroot_eval (j : J) : (∏ σ : E →+* ℂ, New.Variety.rootCoeffEval (carayolFiberLieRoots τ₀ (μ₁ j) (μ₂ j) σ) (q σ)) =
      carayolCompleteHomog4 ![C (μ₁ j τ₀) * X, C (μ₁ j τ₀) * X, C (μ₂ j τ₀), C (μ₂ j τ₀)] (w.k τ₀ - 2) *
      ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        C (∑ k ∈ range ((w.k τ.1 - 2) / 2 + 1),
          ((w.k τ.1 - 1 - 2 * k : ℕ) : ℂ) * (μ₁ j τ.1 * μ₂ j τ.1) ^ k *
            carayolCompleteHomog2 (μ₁ j τ.1) (μ₂ j τ.1) (w.k τ.1 - 2 - 2 * k)) := by
    have hfilt : (Finset.univ.filter fun σ : E →+* ℂ ↦ σ = cmEmbAt F d (proj σ)) =
        Finset.image (cmEmbAt F d) Finset.univ := by
      ext σ; simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun h ↦ ⟨proj σ, h.symm⟩, fun ⟨τ, hτ⟩ ↦ by rw [← hτ, hproj]⟩
    have hsplit : ∏ σ : E →+* ℂ, New.Variety.rootCoeffEval (carayolFiberLieRoots τ₀ (μ₁ j) (μ₂ j) σ) (q σ) =
        ∏ τ : InfinitePlace F, New.Variety.rootCoeffEval (carayolFiberLieRoots τ₀ (μ₁ j) (μ₂ j) (cmEmbAt F d τ))
          (carayolElemSymm4Poly (w.k τ - 2)) := by
      rw [← prod_filter_mul_prod_filter_not Finset.univ (fun σ : E →+* ℂ ↦ σ = cmEmbAt F d (proj σ))]
      have hnot : (∏ σ ∈ Finset.univ.filter (fun σ : E →+* ℂ ↦ σ ≠ cmEmbAt F d (proj σ)),
          New.Variety.rootCoeffEval (carayolFiberLieRoots τ₀ (μ₁ j) (μ₂ j) σ) (q σ)) = 1 :=
        prod_eq_one fun σ hσ ↦ by dsimp only [q]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (mem_filter.mp hσ).2, map_one]
      rw [hnot, mul_one, hfilt, prod_image (fun τ₁ _ τ₂ _ h ↦ hcm_inj h)]
      exact prod_congr rfl fun τ _ ↦ by simp only [q, hproj, ↓reduceIte]
    rw [hsplit, ← mul_prod_erase Finset.univ _ (mem_univ τ₀)]; congr 1
    · have hlie0 : carayolFiberLieRoots τ₀ (μ₁ j) (μ₂ j) (cmEmbAt F d τ₀) =
          Multiset.ofList [C (μ₁ j τ₀) * X, C (μ₁ j τ₀) * X, C (μ₂ j τ₀), C (μ₂ j τ₀)] := by
        unfold carayolFiberLieRoots; dsimp only; rw [show InfinitePlace.mk ((cmEmbAt F d τ₀).comp (algebraMap F (cmCompositum F d))) = τ₀ from hproj τ₀, ite_eq_left_iff]; intro h; exact (h rfl).elim
      rw [hlie0]; exact rootCoeffEval_carayolElemSymm4Poly' (C (μ₁ j τ₀) * X) (C (μ₁ j τ₀) * X) (C (μ₂ j τ₀)) (C (μ₂ j τ₀)) (w.k τ₀ - 2)
    · rw [Finset.prod_subtype (Finset.univ.erase τ₀) (p := (· ≠ τ₀)) (fun τ ↦ by simp only [Finset.mem_erase, Finset.mem_univ, and_true])]
      refine prod_congr rfl fun τ _ ↦ ?_
      have hlie1 : carayolFiberLieRoots τ₀ (μ₁ j) (μ₂ j) (cmEmbAt F d τ.1) =
          Multiset.ofList [C (μ₁ j τ.1), C (μ₂ j τ.1), C (μ₁ j τ.1), C (μ₂ j τ.1)] := by
        unfold carayolFiberLieRoots; dsimp only; rw [show InfinitePlace.mk ((cmEmbAt F d τ.1).comp (algebraMap F (cmCompositum F d))) = τ.1 from hproj τ.1, ite_eq_right_iff]; intro h; exact absurd h τ.2
      rw [hlie1, rootCoeffEval_carayolElemSymm4Poly', carayolCompleteHomog4_cauchy_ramified, map_sum]
      refine sum_congr rfl fun k hk ↦ ?_; have hk' := mem_range.mp hk; have hwk := hw τ.1
      rw [show w.k τ.1 - 2 + 1 - 2 * k = w.k τ.1 - 1 - 2 * k by omega, map_mul, map_mul, map_natCast, map_pow, map_mul]
      congr 2; dsimp only [carayolCompleteHomog2]; rw [map_sum]; exact sum_congr rfl fun i _ ↦ by simp only [map_mul, map_pow]
  have hres' : (fun j ↦ wgt j * ∏ σ : E →+* ℂ, New.Variety.rootCoeffEval (carayolFiberLieRoots τ₀ (μ₁ j) (μ₂ j) σ) (q σ)) =
      fun j ↦ C (c_pt j) * ((C (μ₁ j τ₀) * X - C (μ₂ j τ₀)) * C ((μ₁ j τ₀ - μ₂ j τ₀)⁻¹)) *
        carayolCompleteHomog4 ![C (μ₁ j τ₀) * X, C (μ₁ j τ₀) * X, C (μ₂ j τ₀), C (μ₂ j τ₀)] (w.k τ₀ - 2) *
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, C (∑ k ∈ range ((w.k τ.1 - 2) / 2 + 1),
          ((w.k τ.1 - 1 - 2 * k : ℕ) : ℂ) * (μ₁ j τ.1 * μ₂ j τ.1) ^ k * carayolCompleteHomog2 (μ₁ j τ.1) (μ₂ j τ.1) (w.k τ.1 - 2 - 2 * k)) :=
    funext fun j ↦ by dsimp only [wgt]; rw [hroot_eval j]; ring
  rw [show L' _ = L _ from rfl, hres'] at hres; exact hres

open scoped Classical in
/-- Multiplicity of Cauchy summand `b` in Morita-`2` separation (`≠ 0` at `b = 0` when `∀ τ, 2 ≤ w.k τ`). -/
def carayolCauchyMult {F : Type} [Field F] [NumberField F] (w : QuatWeight F) (τ₀ : InfinitePlace F)
    (b : {τ : InfinitePlace F // τ ≠ τ₀} → ℕ) : ℂ :=
  ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, ((w.k τ.1 - 1 - 2 * b τ : ℕ) : ℂ)

open scoped Classical in
lemma carayolCauchyMult_zero_ne_zero {F : Type} [Field F] [NumberField F] {w : QuatWeight F} {τ₀ : InfinitePlace F}
    (hw : ∀ τ, 2 ≤ w.k τ) : carayolCauchyMult w τ₀ 0 ≠ 0 := by
  unfold carayolCauchyMult; rw [prod_ne_zero_iff]
  intro τ _; simp only [Pi.zero_apply, mul_zero, Nat.sub_zero, Nat.cast_ne_zero]; have := hw τ.1; omega

/-- **Top Hodge-weight extraction (`K5`)**: extracting `coeff (w.k τ₀ - 1)` from a null family of
Carayol local terms yields the Cauchy linear combination of `tr(D.indefWeightRep τ₀ (carayolCauchyWeight w τ₀ b) γ)`
times the one-sided `τ₀` elliptic factor `μ₁^{k₀ - 1} / (μ₁ - μ₂)`. -/
theorem carayol_morita_separation_trace_of_null {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w : QuatWeight F} (hw : ∀ τ, 2 ≤ w.k τ)
    {J : Type*} (c_pt : J → ℂ) (μ₁ μ₂ : J → InfinitePlace F → ℂ) (γ_pt : J → D.Carrierˣ)
    (hγ_tr : ∀ j (τ : {τ : InfinitePlace F // τ ≠ τ₀}),
      μ₁ j τ.1 + μ₂ j τ.1 = (D.toGL2Complex τ.1 (γ_pt j)).val.trace)
    (hγ_det : ∀ j (τ : {τ : InfinitePlace F // τ ≠ τ₀}),
      μ₁ j τ.1 * μ₂ j τ.1 = (D.toGL2Complex τ.1 (γ_pt j)).val.det)
    (M : (J → ℂ) →ₗ[ℂ] ℂ)
    (hnull : ∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
      M (fun j ↦ (C (c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ w.detPow τ.1) *
        carayolFiberLocalTerm τ₀ (μ₁ j) (μ₂ j) (2 * α)).coeff (w.k τ₀ - 1)) = 0) :
    ∑ b ∈ Fintype.piFinset (fun τ : {τ : InfinitePlace F // τ ≠ τ₀} ↦ range ((w.k τ.1 - 2) / 2 + 1)),
      ((w.k τ₀ - 1 : ℕ) : ℂ) * carayolCauchyMult w τ₀ b *
        M (fun j ↦ c_pt j * (μ₁ j τ₀ ^ (w.k τ₀ - 1) / (μ₁ j τ₀ - μ₂ j τ₀)) *
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ (carayolCauchyWeight w τ₀ b))
            (D.indefWeightRep τ₀ (carayolCauchyWeight w τ₀ b) (γ_pt j))) = 0 := by
  classical
  let L : (J → Polynomial ℂ) →ₗ[ℂ] ℂ :=
    { toFun g := M fun j ↦ (g j).coeff (w.k τ₀ - 1)
      map_add' f g := by rw [show (fun j ↦ ((f + g) j).coeff (w.k τ₀ - 1)) = (fun j ↦ (f j).coeff (w.k τ₀ - 1)) +
        (fun j ↦ (g j).coeff (w.k τ₀ - 1)) from funext fun j ↦ by simp only [Pi.add_apply, coeff_add], map_add]
      map_smul' a f := by rw [show (fun j ↦ ((a • f) j).coeff (w.k τ₀ - 1)) = a • fun j ↦ (f j).coeff (w.k τ₀ - 1) from
        funext fun j ↦ by simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, ← C_eq_algebraMap, coeff_C_mul], map_smul]; rfl }
  have hsep := carayol_morita_separation_of_null (d := d) hw
    (fun j ↦ c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ w.detPow τ.1) μ₁ μ₂ L hnull
  have hk₀ : w.k τ₀ - 2 + 1 = w.k τ₀ - 1 := by have := hw τ₀; omega
  let S := Fintype.piFinset (fun τ : {τ : InfinitePlace F // τ ≠ τ₀} ↦ range ((w.k τ.1 - 2) / 2 + 1))
  let term (b : {τ : InfinitePlace F // τ ≠ τ₀} → ℕ) (j : J) : ℂ := c_pt j * (μ₁ j τ₀ ^ (w.k τ₀ - 1) / (μ₁ j τ₀ - μ₂ j τ₀)) *
    LinearMap.trace ℂ (IndefWeightSpace F τ₀ (carayolCauchyWeight w τ₀ b)) (D.indefWeightRep τ₀ (carayolCauchyWeight w τ₀ b) (γ_pt j))
  let lhs (j : J) : Polynomial ℂ :=
    C (c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ w.detPow τ.1) *
      ((C (μ₁ j τ₀) * X - C (μ₂ j τ₀)) * C ((μ₁ j τ₀ - μ₂ j τ₀)⁻¹)) *
      carayolCompleteHomog4 ![C (μ₁ j τ₀) * X, C (μ₁ j τ₀) * X, C (μ₂ j τ₀), C (μ₂ j τ₀)] (w.k τ₀ - 2) *
      ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, C (∑ k ∈ range ((w.k τ.1 - 2) / 2 + 1),
        ((w.k τ.1 - 1 - 2 * k : ℕ) : ℂ) * (μ₁ j τ.1 * μ₂ j τ.1) ^ k * carayolCompleteHomog2 (μ₁ j τ.1) (μ₂ j τ.1) (w.k τ.1 - 2 - 2 * k))
  have hcoeff (j : J) : (lhs j).coeff (w.k τ₀ - 1) = ∑ b ∈ S, ((w.k τ₀ - 1 : ℕ) : ℂ) * carayolCauchyMult w τ₀ b * term b j := by
    dsimp only [lhs]; rw [← map_prod C _ _]
    set A := c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ w.detPow τ.1
    set B := (μ₁ j τ₀ - μ₂ j τ₀)⁻¹
    set Pτ := ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, ∑ k ∈ range ((w.k τ.1 - 2) / 2 + 1),
      ((w.k τ.1 - 1 - 2 * k : ℕ) : ℂ) * (μ₁ j τ.1 * μ₂ j τ.1) ^ k * carayolCompleteHomog2 (μ₁ j τ.1) (μ₂ j τ.1) (w.k τ.1 - 2 - 2 * k)
    set F₀ := (C (μ₁ j τ₀) * X - C (μ₂ j τ₀)) * carayolCompleteHomog4 ![C (μ₁ j τ₀) * X, C (μ₁ j τ₀) * X, C (μ₂ j τ₀), C (μ₂ j τ₀)] (w.k τ₀ - 2)
    rw [show C A * ((C (μ₁ j τ₀) * X - C (μ₂ j τ₀)) * C B) * carayolCompleteHomog4 ![C (μ₁ j τ₀) * X, C (μ₁ j τ₀) * X, C (μ₂ j τ₀), C (μ₂ j τ₀)] (w.k τ₀ - 2) * C Pτ =
      C (A * B * Pτ) * F₀ by simp only [F₀, map_mul]; ring]
    rw [coeff_C_mul, ← hk₀, split_poly_coeff_top (μ₁ j τ₀) (μ₂ j τ₀) (w.k τ₀ - 2) (w.k τ₀ - 2) le_rfl, ite_eq_left rfl, hk₀]
    dsimp only [Pτ]; rw [Finset.prod_univ_sum, mul_sum, sum_mul]; refine sum_congr rfl fun b _ ↦ ?_
    have htr_b := trace_indefWeightRep_eq D τ₀ (carayolCauchyWeight w τ₀ b) (γ_pt j) (hγ_tr j) (hγ_det j)
    have hdet_b : (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ (carayolCauchyWeight w τ₀ b).detPow τ.1) =
        (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ w.detPow τ.1) * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (μ₁ j τ.1 * μ₂ j τ.1) ^ b τ := by
      rw [← prod_mul_distrib]; refine prod_congr rfl fun τ _ ↦ ?_
      dsimp only [carayolCauchyWeight]; split_ifs with h; · exact absurd h τ.2
      rw [zpow_add₀ (Units.ne_zero _), zpow_natCast, hγ_det j τ]; rfl
    have hprod_b : ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, ((w.k τ.1 - 1 - 2 * b τ : ℕ) : ℂ) * (μ₁ j τ.1 * μ₂ j τ.1) ^ b τ * carayolCompleteHomog2 (μ₁ j τ.1) (μ₂ j τ.1) (w.k τ.1 - 2 - 2 * b τ) =
        carayolCauchyMult w τ₀ b * (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (μ₁ j τ.1 * μ₂ j τ.1) ^ b τ) * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, carayolCompleteHomog2 (μ₁ j τ.1) (μ₂ j τ.1) ((carayolCauchyWeight w τ₀ b).k τ.1 - 2) := by
      simp only [carayolCauchyMult, ← prod_mul_distrib]; refine prod_congr rfl fun τ _ ↦ ?_
      dsimp only [carayolCauchyWeight]; split_ifs with h; · exact absurd h τ.2
      · rw [show w.k τ.1 - 2 - 2 * b τ = w.k τ.1 - 2 * b ⟨τ.1, h⟩ - 2 by change _ = w.k τ.1 - 2 * b τ - 2; omega]
    dsimp only [term, A, B]; rw [htr_b, hdet_b, hprod_b, div_eq_mul_inv]; ring
  have hfun : (fun j ↦ (lhs j).coeff (w.k τ₀ - 1)) = ∑ b ∈ S, (((w.k τ₀ - 1 : ℕ) : ℂ) * carayolCauchyMult w τ₀ b) • term b :=
    funext fun j ↦ by rw [hcoeff j, Finset.sum_apply]; exact sum_congr rfl fun b _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hsep' : M (fun j ↦ (lhs j).coeff (w.k τ₀ - 1)) = 0 := hsep
  rw [hfun, map_sum] at hsep'; dsimp only [S, term] at hsep'; simp only [map_smul, smul_eq_mul] at hsep'; simp_rw [mul_assoc] at hsep' ⊢; exact hsep'

end FiberLocalTerm

end Lib.HilbertGalois.Carayol
