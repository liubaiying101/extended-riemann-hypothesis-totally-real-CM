module

public import Lib.HilbertModularForms.Geometry.Igusa.OrdinaryCMField
import Mathlib.Tactic.Lemma

/-!
# Ordinary CM Type Embeddings for `K = F[x]/(x^2 + c x + q^b)`

Constructs the ordinary CM type `ordinaryCMType P hv` picking the unique `v`-unit root embedding
above each infinite place of `F`, and proves its valuation and complex-conjugation properties.
-/

@[expose] public section

noncomputable section

open NumberField Complex NNReal Ideal Submodule
open scoped NumberField nonZeroDivisors

namespace Lib.HilbertModularForms.Geometry.Igusa

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
variable {p r m n a : ℕ} {u : (𝓞 F ⧸ pPowIdeal F p n)ˣ}

/-- The complex tangent space `K ⊗_ℚ ℝ ≃ (InfinitePlace F → ℂ)` of the CM torus `A_K`. -/
abbrev CMVec (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F → ℂ

/-- The principal level ideal `(m)` in `𝓞 F`. -/
abbrev levelIdeal (F : Type) [Field F] [NumberField F] (m : ℕ) : Ideal (𝓞 F) :=
  Ideal.span {(m : 𝓞 F)}

private lemma val_natCast_le_one (v : Valuation ℂ ℝ≥0) : ∀ k : ℕ, v k ≤ 1
  | 0 => by simp
  | k + 1 => by
    rw [Nat.cast_add, Nat.cast_one]
    exact (v.map_add _ _).trans (max_le (val_natCast_le_one v k) (by simp))

private lemma val_intCast_le_one (v : Valuation ℂ ℝ≥0) : ∀ k : ℤ, v k ≤ 1
  | Int.ofNat n => by simpa using val_natCast_le_one v n
  | Int.negSucc n => by rw [Int.cast_negSucc, v.map_neg]; exact val_natCast_le_one v (n + 1)

private lemma val_le_one_of_isIntegral {v : Valuation ℂ ℝ≥0} {z : ℂ} (hz : IsIntegral ℤ z) :
    v z ≤ 1 := by
  by_contra! hgt
  obtain ⟨q, hq, hqz⟩ := hz
  have hd : 0 < q.natDegree := Nat.pos_of_ne_zero fun h0 ↦ by
    have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq h0
    simp [hq1] at hqz
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hq.coeff_natDegree,
    map_one, one_mul, add_eq_zero_iff_eq_neg] at hqz
  simp only [eq_intCast] at hqz
  have hlt : v z ^ q.natDegree < v z ^ q.natDegree := by
    calc v z ^ q.natDegree
      _ = v (z ^ q.natDegree) := (v.map_pow z _).symm
      _ = v (∑ i ∈ Finset.range q.natDegree, (q.coeff i : ℂ) * z ^ i) := by
        rw [hqz, v.map_neg]
      _ ≤ v z ^ (q.natDegree - 1) := v.map_sum_le fun i hi ↦ by
        rw [v.map_mul, v.map_pow]
        exact (mul_le_mul' (val_intCast_le_one v _)
          (pow_le_pow_right₀ hgt.le (Nat.le_pred_of_lt (Finset.mem_range.mp hi)))).trans_eq
          (one_mul _)
      _ < v z ^ q.natDegree := pow_lt_pow_right₀ hgt (Nat.sub_lt hd zero_lt_one)
  exact lt_irrefl _ hlt

private lemma val_embedding_c_eq_one (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) (w : InfinitePlace F) :
    v (w.embedding (P.c : F)) = 1 := by
  have hint : ∀ x : 𝓞 F, v (w.embedding (x : F)) ≤ 1 := fun x ↦
    val_le_one_of_isIntegral ((NumberField.RingOfIntegers.isIntegral_coe x).map w.embedding.toIntAlgHom)
  refine le_antisymm (hint P.c) (not_lt.mp fun hlt ↦ ?_)
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (-(u : 𝓞 F ⧸ pPowIdeal F p n))
  have hcd : P.c * d - 1 ∈ pPowIdeal F p n := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, P.c_mod_pPow, hd]
    simp
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hcd
  have heq : (1 : ℂ) = w.embedding (P.c : F) * w.embedding (d : F) -
      w.embedding (k : F) * (p : ℂ) ^ n := by
    have hk' := congrArg (fun x : 𝓞 F ↦ w.embedding (x : F)) hk
    simp only [map_sub, map_mul, map_one, map_pow, map_natCast] at hk'
    linear_combination -hk'
  have hpn : v ((p : ℂ) ^ n) < 1 := by
    rw [v.map_pow]
    exact pow_lt_one₀ (by positivity) hv (by have := P.hn; omega)
  have h1 : (1 : ℝ≥0) < 1 := by
    calc (1 : ℝ≥0) = v 1 := v.map_one.symm
      _ = v (w.embedding (P.c : F) * w.embedding (d : F) - w.embedding (k : F) * (p : ℂ) ^ n) := by
        rw [← heq]
      _ ≤ max (v (w.embedding (P.c : F) * w.embedding (d : F)))
          (v (w.embedding (k : F) * (p : ℂ) ^ n)) := v.map_sub _ _
      _ < 1 := max_lt
        (by rw [v.map_mul]; exact (mul_le_of_le_one_right (by positivity) (hint d)).trans_lt hlt)
        (by rw [v.map_mul]; exact (mul_le_of_le_one_left (by positivity) (hint k)).trans_lt hpn)
  exact lt_irrefl _ h1

omit [NumberField F] in
/-- Real embeddings of totally real `F` have zero imaginary part. -/
lemma embedding_im_eq_zero (w : InfinitePlace F) (x : F) : (w.embedding x).im = 0 := by
  have hx := NumberField.ComplexEmbedding.isReal_iff.mp
    (NumberField.IsTotallyReal.complexEmbedding_isReal w.embedding)
  have him : -(w.embedding x).im = (w.embedding x).im := by
    simpa [Complex.conj_im] using congrArg (fun φ : F →+* ℂ ↦ (φ x).im) hx
  linarith

/-- Above each real infinite place `w` of `F`, there is a unique complex embedding `τ : K →+* ℂ`
extending `w.embedding` for which `τ(π)` is a `v`-unit (`v (τ π) = 1`). -/
theorem existsUnique_ordinaryEmbedding (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) (w : InfinitePlace F) :
    ∃! τ : P.CMField →+* ℂ,
      (∀ x : F, τ (AdjoinRoot.of P.weilPoly x) = w.embedding x) ∧ v (τ P.frobRoot) = 1 := by
  set r_c : ℝ := (w.embedding (P.c : F)).re
  have hcw : w.embedding (P.c : F) = (r_c : ℂ) :=
    Complex.ext rfl (embedding_im_eq_zero w (P.c : F))
  set Δ : ℝ := 4 * (P.qPow : ℝ) - r_c ^ 2
  have hΔ : 0 < Δ := by
    have hd := P.disc_neg w
    change r_c ^ 2 < 4 * ((P.qPow : ℕ) : ℝ) at hd
    linarith
  set s : ℝ := Real.sqrt Δ
  have hs2 : (s : ℂ) ^ 2 = (Δ : ℂ) := by exact_mod_cast Real.sq_sqrt hΔ.le
  let z₁ : ℂ := (-(r_c : ℂ) + (s : ℂ) * I) / 2
  let z₂ : ℂ := (-(r_c : ℂ) - (s : ℂ) * I) / 2
  have hz_sum : z₁ + z₂ = -w.embedding (P.c : F) := by rw [hcw]; dsimp [z₁, z₂]; ring
  have hz_mul : z₁ * z₂ = (P.qPow : ℂ) := by
    dsimp [z₁, z₂]
    calc (-(r_c : ℂ) + (s : ℂ) * I) / 2 * ((-(r_c : ℂ) - (s : ℂ) * I) / 2)
      _ = ((r_c : ℂ) ^ 2 - (s : ℂ) ^ 2 * I ^ 2) / 4 := by ring
      _ = ((r_c : ℂ) ^ 2 + (Δ : ℂ)) / 4 := by rw [I_sq, hs2]; ring
      _ = (P.qPow : ℂ) := by simp [Δ]
  have hpoly : ∀ z : ℂ, z ^ 2 + w.embedding (P.c : F) * z + (P.qPow : ℂ) = (z - z₁) * (z - z₂) := by
    intro z
    calc z ^ 2 + w.embedding (P.c : F) * z + (P.qPow : ℂ)
      _ = z ^ 2 - (z₁ + z₂) * z + z₁ * z₂ := by rw [hz_sum, hz_mul]; ring
      _ = (z - z₁) * (z - z₂) := by ring
  have hroot : ∀ z : ℂ, (z = z₁ ∨ z = z₂) →
      Polynomial.eval₂ w.embedding z P.weilPoly = 0 := fun z hz ↦ by
    rw [OrdinaryCMParams.weilPoly, Polynomial.eval₂_add, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      Polynomial.eval₂_C, map_natCast, hpoly]
    rcases hz with rfl | rfl <;> simp
  have hv_sum : v (z₁ + z₂) = 1 := by
    rw [hz_sum, v.map_neg]
    exact val_embedding_c_eq_one P hv w
  have hv_q : v (P.qPow : ℂ) < 1 := by
    rw [OrdinaryCMParams.qPow, Nat.cast_pow, v.map_pow]
    exact pow_lt_one₀ (by positivity) hv (Nat.mul_pos P.hr P.hb).ne'
  have hv_le : ∀ z : ℂ, z ^ 2 + w.embedding (P.c : F) * z + (P.qPow : ℂ) = 0 → v z ≤ 1 := by
    intro z hz
    by_contra! hgt
    have hz' : z ^ 2 = -(w.embedding (P.c : F) * z + (P.qPow : ℂ)) := by linear_combination hz
    have hle : v z ^ 2 ≤ v z := by
      calc v z ^ 2 = v (z ^ 2) := (v.map_pow z 2).symm
        _ = v (w.embedding (P.c : F) * z + (P.qPow : ℂ)) := by rw [hz', v.map_neg]
        _ ≤ max (v (w.embedding (P.c : F)) * v z) (v (P.qPow : ℂ)) := by
          rw [← v.map_mul]; exact v.map_add _ _
        _ = v z := by
          rw [val_embedding_c_eq_one P hv w, one_mul]
          exact max_eq_left (hv_q.le.trans hgt.le)
    rw [sq] at hle
    exact (lt_mul_of_one_lt_left (zero_lt_one.trans hgt) hgt).not_ge hle
  have hchoose : ∃ z, (z = z₁ ∨ z = z₂) ∧ v z = 1 ∧
      ∀ z', (z' = z₁ ∨ z' = z₂) → v z' = 1 → z' = z := by
    have hv₁_le := hv_le z₁ (by rw [hpoly]; simp)
    have hv₂_le := hv_le z₂ (by rw [hpoly]; simp)
    have hnot_both : ¬(v z₁ = 1 ∧ v z₂ = 1) := by
      rintro ⟨h1, h2⟩
      have hmul : v (z₁ * z₂) = 1 := by rw [v.map_mul, h1, h2, mul_one]
      exact hv_q.ne (hz_mul ▸ hmul)
    by_cases h1 : v z₁ = 1
    · refine ⟨z₁, Or.inl rfl, h1, fun z' hz' hv' ↦ ?_⟩
      rcases hz' with rfl | rfl
      · rfl
      · exact absurd ⟨h1, hv'⟩ hnot_both
    · have h2 : v z₂ = 1 := by
        refine le_antisymm hv₂_le (not_lt.mp fun h2lt ↦ ?_)
        have h1lt : v z₁ < 1 := lt_of_le_of_ne hv₁_le h1
        exact (hv_sum.symm.trans_le (v.map_add z₁ z₂)).not_gt (max_lt h1lt h2lt)
      refine ⟨z₂, Or.inr rfl, h2, fun z' hz' hv' ↦ ?_⟩
      rcases hz' with rfl | rfl
      · exact absurd ⟨hv', h2⟩ hnot_both
      · rfl
  obtain ⟨z, hz, hvz, hz_uniq⟩ := hchoose
  refine ⟨AdjoinRoot.lift w.embedding z (hroot z hz), ⟨fun x ↦ AdjoinRoot.lift_of _, ?_⟩, ?_⟩
  · simpa [OrdinaryCMParams.frobRoot] using hvz
  · rintro τ ⟨hτF, hτv⟩
    have hτ_root : τ P.frobRoot = z₁ ∨ τ P.frobRoot = z₂ := by
      have hsq := congrArg τ P.frobRoot_sq_add
      rw [map_add, map_add, map_mul, map_pow, hτF, hτF, map_natCast, map_zero, hpoly,
        mul_eq_zero, sub_eq_zero, sub_eq_zero] at hsq
      exact hsq
    have hτz : τ P.frobRoot = z := hz_uniq (τ P.frobRoot) hτ_root hτv
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun x ↦ ?_) ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, hτF, AdjoinRoot.lift_of]
    · change τ (AdjoinRoot.root P.weilPoly) = z at hτz
      change τ (AdjoinRoot.root P.weilPoly) =
        (AdjoinRoot.lift w.embedding z (hroot z hz)) (AdjoinRoot.root P.weilPoly)
      rw [hτz, AdjoinRoot.lift_root]

/-- The ordinary CM type `Φ_ord`: for each infinite place `w` of `F`, the unique embedding
`K →+* ℂ` extending `w.embedding` with `v (τ π) = 1`. -/
def ordinaryCMType (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) (w : InfinitePlace F) : P.CMField →+* ℂ :=
  (existsUnique_ordinaryEmbedding P hv w).choose

lemma ordinaryCMType_comp_of (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) (w : InfinitePlace F) (x : F) :
    ordinaryCMType P hv w (AdjoinRoot.of P.weilPoly x) = w.embedding x :=
  (existsUnique_ordinaryEmbedding P hv w).choose_spec.1.1 x

lemma ordinaryCMType_val_frobRoot (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) (w : InfinitePlace F) :
    v (ordinaryCMType P hv w P.frobRoot) = 1 :=
  (existsUnique_ordinaryEmbedding P hv w).choose_spec.1.2

/-- The conjugate root `star π` has `v`-valuation `v (q^b) < 1` at every place of `Φ_ord`. -/
lemma ordinaryCMType_val_conj_frobRoot (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) (w : InfinitePlace F) :
    v (ordinaryCMType P hv w (star P.frobRoot)) = v (P.qPow : ℂ) := by
  have hmul : P.frobRoot * star P.frobRoot = AdjoinRoot.of P.weilPoly (P.qPow : F) := by
    change P.frobRoot * P.conjHom (AdjoinRoot.root P.weilPoly) = _
    rw [OrdinaryCMParams.conjHom, AdjoinRoot.liftAlgHom_root]
    linear_combination -P.frobRoot_sq_add
  have hτ := congrArg (fun x ↦ v (ordinaryCMType P hv w x)) hmul
  rw [map_mul, v.map_mul, ordinaryCMType_val_frobRoot, one_mul, ordinaryCMType_comp_of,
    map_natCast] at hτ
  exact hτ

/-- `Φ_ord` intertwines algebraic conjugation `star` on `K` with complex conjugation on `ℂ`. -/
lemma ordinaryCMType_star (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) (w : InfinitePlace F) (x : P.CMField) :
    ordinaryCMType P hv w (star x) = star (ordinaryCMType P hv w x) := by
  let τ := ordinaryCMType P hv w
  let φ₁ : P.CMField →+* ℂ := τ.comp P.conjHom.toRingHom
  let φ₂ : P.CMField →+* ℂ := (starRingEnd ℂ).comp τ
  have h_eq : φ₁ = φ₂ := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun y ↦ ?_) ?_
    · change τ (P.conjHom (algebraMap F P.CMField y)) = star (τ (AdjoinRoot.of P.weilPoly y))
      rw [P.conjHom.commutes]
      change τ (AdjoinRoot.of P.weilPoly y) = star (τ (AdjoinRoot.of P.weilPoly y))
      rw [ordinaryCMType_comp_of]
      exact Complex.ext rfl (by simp [Complex.conj_im, embedding_im_eq_zero w y])
    · change τ (P.conjHom (AdjoinRoot.root P.weilPoly)) = star (τ (AdjoinRoot.root P.weilPoly))
      have hconj : P.conjHom (AdjoinRoot.root P.weilPoly) =
          -AdjoinRoot.of P.weilPoly (P.c : F) - P.frobRoot := by
        rw [OrdinaryCMParams.conjHom, AdjoinRoot.liftAlgHom_root]
      have hsq : τ P.frobRoot ^ 2 + w.embedding (P.c : F) * τ P.frobRoot + (P.qPow : ℂ) = 0 := by
        have h := congrArg τ P.frobRoot_sq_add
        rw [map_add, map_add, map_mul, map_pow, ordinaryCMType_comp_of, ordinaryCMType_comp_of,
          map_natCast, map_zero] at h
        exact h
      have hc_star : star (w.embedding (P.c : F)) = w.embedding (P.c : F) :=
        Complex.ext rfl (by simp [Complex.conj_im, embedding_im_eq_zero w (P.c : F)])
      have hsq_star :
          (star (τ P.frobRoot)) ^ 2 + w.embedding (P.c : F) * star (τ P.frobRoot) + (P.qPow : ℂ) = 0 := by
        have h := congrArg star hsq
        rwa [star_add, star_add, star_mul', star_pow, hc_star, star_natCast, star_zero] at h
      have hne : τ P.frobRoot ≠ star (τ P.frobRoot) := by
        intro heq
        have him : (τ P.frobRoot).im = 0 := by
          have := congrArg Complex.im heq
          simp only [Complex.star_def, Complex.conj_im] at this
          linarith
        have hre : (τ P.frobRoot) = ((τ P.frobRoot).re : ℂ) := Complex.ext rfl him
        have hre_sq : (τ P.frobRoot).re ^ 2 + (w.embedding (P.c : F)).re * (τ P.frobRoot).re +
            (P.qPow : ℝ) = 0 := by
          have h := congrArg Complex.re hsq
          rw [hre] at h
          have hc : w.embedding (P.c : F) = ((w.embedding (P.c : F)).re : ℂ) :=
            Complex.ext rfl (embedding_im_eq_zero w (P.c : F))
          rw [hc] at h
          norm_cast at h
        have hd := P.disc_neg w
        change (w.embedding (P.c : F)).re ^ 2 < 4 * ((P.qPow : ℕ) : ℝ) at hd
        nlinarith [sq_nonneg (2 * (τ P.frobRoot).re + (w.embedding (P.c : F)).re)]
      have hsum : τ P.frobRoot + star (τ P.frobRoot) = -w.embedding (P.c : F) := by
        have hdiff : (τ P.frobRoot - star (τ P.frobRoot)) *
            (τ P.frobRoot + star (τ P.frobRoot) + w.embedding (P.c : F)) = 0 := by
          linear_combination hsq - hsq_star
        exact eq_neg_of_add_eq_zero_left
          ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne))
      rw [hconj, map_sub, map_neg, ordinaryCMType_comp_of]
      change -w.embedding (P.c : F) - τ P.frobRoot = star (τ P.frobRoot)
      linear_combination -hsum
  exact DFunLike.congr_fun h_eq x

/-- The Frobenius root has nonzero imaginary part under every embedding in `Φ_ord`. -/
lemma ordinaryCMType_frobRoot_im_ne_zero (P : OrdinaryCMParams F p r m n a u)
    {v : Valuation ℂ ℝ≥0} (hv : v p < 1) (w : InfinitePlace F) :
    (ordinaryCMType P hv w P.frobRoot).im ≠ 0 := by
  intro him
  have hsq : (ordinaryCMType P hv w P.frobRoot) ^ 2 +
      w.embedding (P.c : F) * ordinaryCMType P hv w P.frobRoot + (P.qPow : ℂ) = 0 := by
    have h := congrArg (ordinaryCMType P hv w) P.frobRoot_sq_add
    rw [map_add, map_add, map_mul, map_pow, ordinaryCMType_comp_of, ordinaryCMType_comp_of,
      map_natCast, map_zero] at h
    exact h
  have hre : ordinaryCMType P hv w P.frobRoot = ((ordinaryCMType P hv w P.frobRoot).re : ℂ) :=
    Complex.ext rfl him
  have hre_sq : (ordinaryCMType P hv w P.frobRoot).re ^ 2 +
      (w.embedding (P.c : F)).re * (ordinaryCMType P hv w P.frobRoot).re + (P.qPow : ℝ) = 0 := by
    have h := congrArg Complex.re hsq
    have hc : w.embedding (P.c : F) = ((w.embedding (P.c : F)).re : ℂ) :=
      Complex.ext rfl (embedding_im_eq_zero w (P.c : F))
    rw [hre, hc] at h
    norm_cast at h
  have hd := P.disc_neg w
  change (w.embedding (P.c : F)).re ^ 2 < 4 * ((P.qPow : ℕ) : ℝ) at hd
  nlinarith [sq_nonneg (2 * (ordinaryCMType P hv w P.frobRoot).re + (w.embedding (P.c : F)).re)]

end Lib.HilbertModularForms.Geometry.Igusa
