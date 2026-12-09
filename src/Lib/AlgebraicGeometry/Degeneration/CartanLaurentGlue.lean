module

public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.LaurentCover.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Group.Quotient

/-!
# Bounded Laurent Splitting and Cartan's Lemma on a Two-Piece Laurent Cover

For an affinoid Banach `K`-algebra `A` and `f : A`, let `L(f) = A⟨f⟩`, `G(f) = A⟨f⁻¹⟩`, and
`O(f) = A⟨f, f⁻¹⟩` carry their canonical quotient Gauss norms.

* `exists_bounded_laurent_split`: bounded splitting of `geToOverlap f v - leToOverlap f u = w`.
* `exists_cartan_factorization` and `exists_cartan_factorization_le_ge`: Cartan's lemma factoring
  matrices `1 + E` close to `1` over `O(f)` into products of invertible matrices over `G(f)` and `L(f)`.
* `exists_laurentOverlap_approx_ge` and `exists_laurentOverlap_approx_pow_le`: dense Laurent
  polynomial approximation in `O(f)` by elements of `G(f)` and `f⁻ᴺ • A`.
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration

open Filter Topology TauCeti TauCeti.LaurentCover

local notation "L(" f ")" => LaurentFraction (fun _ : Fin 1 ↦ f) (Fin.elim0 : Fin 0 → _)
local notation "G(" f ")" => LaurentFraction (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 ↦ f)
local notation "O(" f ")" => LaurentFraction (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f)

section MatrixNeumann

private def cMatNorm {n : ℕ} {B : Type*} [SeminormedAddCommGroup B] (M : Matrix (Fin n) (Fin n) B) : ℝ :=
  ⨆ i, ⨆ j, ‖M i j‖

private lemma cMatNorm_nonneg {n : ℕ} {B : Type*} [SeminormedAddCommGroup B] (M : Matrix (Fin n) (Fin n) B) :
    0 ≤ cMatNorm M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cMatNorm]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, hn⟩
      (le_ciSup_of_le (Set.finite_range (fun j ↦ ‖M ⟨0, hn⟩ j‖)).bddAbove ⟨0, hn⟩ (norm_nonneg _))

private lemma norm_entry_le_cMatNorm {n : ℕ} {B : Type*} [SeminormedAddCommGroup B]
    (M : Matrix (Fin n) (Fin n) B) (i j : Fin n) : ‖M i j‖ ≤ cMatNorm M :=
  le_ciSup_of_le (Set.finite_range _).bddAbove i (le_ciSup (Set.finite_range (fun j ↦ ‖M i j‖)).bddAbove j)

private lemma cMatNorm_le {n : ℕ} {B : Type*} [SeminormedAddCommGroup B] {M : Matrix (Fin n) (Fin n) B}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i j, ‖M i j‖ ≤ C) : cMatNorm M ≤ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [cMatNorm] using hC
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; exact ciSup_le fun i ↦ ciSup_le fun j ↦ h i j

private lemma cMatNorm_neg {n : ℕ} {B : Type*} [SeminormedAddCommGroup B] (M : Matrix (Fin n) (Fin n) B) :
    cMatNorm (-M) = cMatNorm M := by simp only [cMatNorm, Matrix.neg_apply, norm_neg]

private lemma cMatNorm_add_le {n : ℕ} {B : Type*} [SeminormedAddCommGroup B] [IsUltrametricDist B]
    (X Y : Matrix (Fin n) (Fin n) B) : cMatNorm (X + Y) ≤ max (cMatNorm X) (cMatNorm Y) :=
  cMatNorm_le (le_max_of_le_left (cMatNorm_nonneg X)) fun i j ↦
    (IsUltrametricDist.norm_add_le_max (X i j) (Y i j)).trans (max_le_max (norm_entry_le_cMatNorm X i j) (norm_entry_le_cMatNorm Y i j))

private lemma cMatNorm_sub_le {n : ℕ} {B : Type*} [SeminormedAddCommGroup B] [IsUltrametricDist B]
    (X Y : Matrix (Fin n) (Fin n) B) : cMatNorm (X - Y) ≤ max (cMatNorm X) (cMatNorm Y) := by
  rw [sub_eq_add_neg]; simpa [cMatNorm_neg] using cMatNorm_add_le X (-Y)

private lemma cMatNorm_mul_le {n : ℕ} {B : Type*} [NormedCommRing B] [IsUltrametricDist B]
    (X Y : Matrix (Fin n) (Fin n) B) : cMatNorm (X * Y) ≤ cMatNorm X * cMatNorm Y :=
  cMatNorm_le (mul_nonneg (cMatNorm_nonneg X) (cMatNorm_nonneg Y)) fun i j ↦ by
    rw [Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (cMatNorm_nonneg X) (cMatNorm_nonneg Y))
      fun k _ ↦ (norm_mul_le _ _).trans (mul_le_mul (norm_entry_le_cMatNorm X i k) (norm_entry_le_cMatNorm Y k j) (norm_nonneg _) (cMatNorm_nonneg X))

private lemma cMatNorm_pow_succ_le {n : ℕ} {B : Type*} [NormedCommRing B] [IsUltrametricDist B]
    (X : Matrix (Fin n) (Fin n) B) (k : ℕ) : cMatNorm (X ^ (k + 1)) ≤ cMatNorm X ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ]; exact (cMatNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (cMatNorm_nonneg X))

private lemma isUnit_one_add_of_cMatNorm_lt_one {n : ℕ} {B : Type*} [NormedCommRing B]
    [IsUltrametricDist B] [CompleteSpace B] {M : Matrix (Fin n) (Fin n) B} (hM : cMatNorm M < 1) :
    IsUnit ((1 : Matrix (Fin n) (Fin n) B) + M) := by
  have hsum (i j : Fin n) : Summable (fun k : ℕ ↦ ((-M) ^ k) i j) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ cMatNorm M ^ (k + 1))
      ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (cMatNorm_nonneg M) hM)) fun k ↦ ?_
    simpa [cMatNorm_neg] using (norm_entry_le_cMatNorm ((-M) ^ (k + 1)) i j).trans (cMatNorm_pow_succ_le (-M) k)
  let S : Matrix (Fin n) (Fin n) B := Matrix.of fun i j ↦ ∑' k : ℕ, ((-M) ^ k) i j
  let T : ℕ → Matrix (Fin n) (Fin n) B := fun N ↦ ∑ k ∈ Finset.range N, (-M) ^ k
  have hT_lim (i j : Fin n) : Tendsto (fun N ↦ (T N) i j) atTop (𝓝 (S i j)) :=
    (hsum i j).hasSum.tendsto_sum_nat.congr fun N ↦ by simp [T, Matrix.sum_apply]
  have hpow0 (i j : Fin n) : Tendsto (fun N ↦ ((-M) ^ N) i j) atTop (𝓝 0) :=
    squeeze_zero_norm' (a := fun N ↦ cMatNorm M ^ N)
      (by filter_upwards [eventually_ge_atTop 1] with N hN
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN)
          simpa [cMatNorm_neg] using (norm_entry_le_cMatNorm ((-M) ^ (k + 1)) i j).trans (cMatNorm_pow_succ_le (-M) k))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (cMatNorm_nonneg M) hM)
  have hT_r (N : ℕ) : T N * (1 + M) = 1 - (-M) ^ N := by
    induction N with
    | zero => simp [T]
    | succ N ih =>
      simp only [T, Finset.sum_range_succ, add_mul]
      rw [show (∑ x ∈ Finset.range N, (-M) ^ x) * (1 + M) = 1 - (-M) ^ N from ih, pow_succ]; noncomm_ring
  have hS_r : S * (1 + M) = 1 := Matrix.ext fun i j ↦ tendsto_nhds_unique
    (show Tendsto (fun N ↦ (T N * (1 + M)) i j) atTop (𝓝 ((S * (1 + M)) i j)) by
      simp_rw [Matrix.mul_apply]; exact tendsto_finsetSum _ fun k _ ↦ (hT_lim i k).mul_const _)
    (show Tendsto (fun N ↦ (T N * (1 + M)) i j) atTop (𝓝 ((1 : Matrix (Fin n) (Fin n) B) i j)) by
      simp_rw [hT_r, Matrix.sub_apply]; simpa using tendsto_const_nhds.sub (hpow0 i j))
  exact ⟨⟨1 + M, S, mul_eq_one_comm.mp hS_r, hS_r⟩, rfl⟩

end MatrixNeumann

section BoundedSplitAndCartan

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]

/-- **Bounded splitting on a two-piece Laurent cover**: equipping `L(f)`, `G(f)`, and `O(f)` with
their canonical quotient Gauss norms, there exists `C > 0` such that every `w : O(f)` splits as
`geToOverlap f v - leToOverlap f u = w` with `‖u‖ ≤ C * ‖w‖` and `‖v‖ ≤ C * ‖w‖`. -/
theorem exists_bounded_laurent_split (hA : IsAffinoidAlgebra K A) (f : A) :
    ∃ C > 0, ∀ w : O(f), ∃ (u : L(f)) (v : G(f)),
      geToOverlap f v - leToOverlap f u = w ∧ ‖u‖ ≤ C * ‖w‖ ∧ ‖v‖ ≤ C * ‖w‖ := by
  have := hA.isRestricted_subring.isClosed_ideal (laurentFractionIdeal (fun _ : Fin 1 ↦ f) (Fin.elim0 : Fin 0 → A))
  have := hA.isRestricted_subring.isClosed_ideal (laurentFractionIdeal (Fin.elim0 : Fin 0 → A) (fun _ : Fin 1 ↦ f))
  have := hA.isRestricted_subring.isClosed_ideal (laurentFractionIdeal (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f))
  have := (LaurentFraction.isAffinoidAlgebra hA (fun _ : Fin 1 ↦ f) (Fin.elim0 : Fin 0 → A)).isNoetherianRing
  have := (LaurentFraction.isAffinoidAlgebra hA (Fin.elim0 : Fin 0 → A) (fun _ : Fin 1 ↦ f)).isNoetherianRing
  have hO := LaurentFraction.isAffinoidAlgebra hA (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f)
  let d : (L(f) × G(f)) →L[K] O(f) :=
    { toFun := fun p ↦ geToOverlap f p.2 - leToOverlap f p.1
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
        rw [← AlgHom.restrictScalars_apply K (geToOverlap f), ← AlgHom.restrictScalars_apply K (leToOverlap f),
          map_smul, map_smul, smul_sub]; rfl
      cont := ((hO.continuous_algHom ((geToOverlap f).restrictScalars K)).comp continuous_snd).sub
        ((hO.continuous_algHom ((leToOverlap f).restrictScalars K)).comp continuous_fst) }
  obtain ⟨C, hC_pos, hpre⟩ := d.exists_preimage_norm_le fun w ↦ by
    obtain ⟨⟨u, v⟩, huv⟩ := diff_surjective f w; rw [diff_apply] at huv; exact ⟨(u, v), huv⟩
  refine ⟨C, hC_pos, fun w ↦ ?_⟩
  obtain ⟨⟨u, v⟩, huv_eq, huv_norm⟩ := hpre w
  exact ⟨u, v, huv_eq, (norm_fst_le (u, v)).trans huv_norm, (norm_snd_le (u, v)).trans huv_norm⟩

/-- **Cartan's Lemma on a two-piece Laurent cover** (`ge * le` order): for every `n : ℕ`, there
exists `ε > 0` such that every matrix `1 + E` over `O(f)` with `‖E i j‖ ≤ ε` factors as
`(geToOverlap f).mapMatrix V * (leToOverlap f).mapMatrix U` with `U ∈ GL_n(L(f))` and
`V ∈ GL_n(G(f))`. -/
theorem exists_cartan_factorization (hA : IsAffinoidAlgebra K A) (f : A) (n : ℕ) :
    ∃ ε > 0, ∀ E : Matrix (Fin n) (Fin n) (O(f)), (∀ i j, ‖E i j‖ ≤ ε) →
      ∃ (U : (Matrix (Fin n) (Fin n) (L(f)))ˣ) (V : (Matrix (Fin n) (Fin n) (G(f)))ˣ),
        (1 : Matrix (Fin n) (Fin n) (O(f))) + E =
          (geToOverlap f).mapMatrix V.1 * (leToOverlap f).mapMatrix U.1 := by
  have := hA.isRestricted_subring.isClosed_ideal (laurentFractionIdeal (fun _ : Fin 1 ↦ f) (Fin.elim0 : Fin 0 → A))
  have := hA.isRestricted_subring.isClosed_ideal (laurentFractionIdeal (Fin.elim0 : Fin 0 → A) (fun _ : Fin 1 ↦ f))
  have := hA.isRestricted_subring.isClosed_ideal (laurentFractionIdeal (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f))
  have := (LaurentFraction.isAffinoidAlgebra hA (fun _ : Fin 1 ↦ f) (Fin.elim0 : Fin 0 → A)).isNoetherianRing
  have := (LaurentFraction.isAffinoidAlgebra hA (Fin.elim0 : Fin 0 → A) (fun _ : Fin 1 ↦ f)).isNoetherianRing
  have hO := LaurentFraction.isAffinoidAlgebra hA (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f)
  have hle_cont : Continuous (leToOverlap f) := hO.continuous_algHom ((leToOverlap f).restrictScalars K)
  have hge_cont : Continuous (geToOverlap f) := hO.continuous_algHom ((geToOverlap f).restrictScalars K)
  let leCLM : L(f) →L[K] O(f) := ⟨((leToOverlap f).restrictScalars K).toLinearMap, hle_cont⟩
  let geCLM : G(f) →L[K] O(f) := ⟨((geToOverlap f).restrictScalars K).toLinearMap, hge_cont⟩
  obtain ⟨Csp, hCsp_pos, hsplit⟩ := exists_bounded_laurent_split hA f
  choose sL sG hs_eq hsL_bd hsG_bd using hsplit
  let M : ℝ := max 1 (max Csp (max (‖leCLM‖ * Csp) (‖geCLM‖ * Csp)))
  have hM_one : 1 ≤ M := le_max_left _ _; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_one
  have hCsp_M : Csp ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hle_M : ‖leCLM‖ * Csp ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hge_M : ‖geCLM‖ * Csp ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  let ε : ℝ := (2 * M ^ 2)⁻¹; have hε_pos : 0 < ε := by positivity
  have hM2ε : M ^ 2 * ε = 1 / 2 := by dsimp [ε]; field_simp
  have hMε : M * ε ≤ 1 / 2 := by nlinarith
  have hε_half : ε ≤ 1 / 2 := by nlinarith
  refine ⟨ε, hε_pos, fun E hE ↦ ?_⟩
  let B₁ (X : Matrix (Fin n) (Fin n) (O(f))) : Matrix (Fin n) (Fin n) (L(f)) := Matrix.of fun i j ↦ sL (X i j)
  let B₂ (X : Matrix (Fin n) (Fin n) (O(f))) : Matrix (Fin n) (Fin n) (G(f)) := Matrix.of fun i j ↦ sG (X i j)
  let leM : Matrix (Fin n) (Fin n) (L(f)) →ₐ[A] Matrix (Fin n) (Fin n) (O(f)) := (leToOverlap f).mapMatrix
  let geM : Matrix (Fin n) (Fin n) (G(f)) →ₐ[A] Matrix (Fin n) (Fin n) (O(f)) := (geToOverlap f).mapMatrix
  have hB_eq (X) : geM (B₂ X) - leM (B₁ X) = X := Matrix.ext fun i j ↦ hs_eq (X i j)
  have hB₁_bd (X) : cMatNorm (B₁ X) ≤ M * cMatNorm X := cMatNorm_le (mul_nonneg hM_pos.le (cMatNorm_nonneg X)) fun i j ↦
    (hsL_bd (X i j)).trans (mul_le_mul hCsp_M (norm_entry_le_cMatNorm X i j) (norm_nonneg _) hM_pos.le)
  have hB₂_bd (X) : cMatNorm (B₂ X) ≤ M * cMatNorm X := cMatNorm_le (mul_nonneg hM_pos.le (cMatNorm_nonneg X)) fun i j ↦
    (hsG_bd (X i j)).trans (mul_le_mul hCsp_M (norm_entry_le_cMatNorm X i j) (norm_nonneg _) hM_pos.le)
  have hleB₁_bd (X) : cMatNorm (leM (B₁ X)) ≤ M * cMatNorm X := cMatNorm_le (mul_nonneg hM_pos.le (cMatNorm_nonneg X)) fun i j ↦
    (leCLM.le_opNorm (sL (X i j))).trans ((mul_le_mul_of_nonneg_left (hsL_bd (X i j)) (norm_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul hle_M (norm_entry_le_cMatNorm X i j) (norm_nonneg _) hM_pos.le))
  have hgeB₂_bd (X) : cMatNorm (geM (B₂ X)) ≤ M * cMatNorm X := cMatNorm_le (mul_nonneg hM_pos.le (cMatNorm_nonneg X)) fun i j ↦
    (geCLM.le_opNorm (sG (X i j))).trans ((mul_le_mul_of_nonneg_left (hsG_bd (X i j)) (norm_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul hge_M (norm_entry_le_cMatNorm X i j) (norm_nonneg _) hM_pos.le))
  let stepE (X) : Matrix (Fin n) (Fin n) (O(f)) :=
    X * leM (B₁ X) - geM (B₂ X) * leM (B₁ X) - geM (B₂ X) * X - geM (B₂ X) * X * leM (B₁ X)
  let seq : ℕ → Matrix (Fin n) (Fin n) (O(f)) × Matrix (Fin n) (Fin n) (G(f)) × Matrix (Fin n) (Fin n) (L(f)) :=
    Nat.rec (E, 0, 0) fun _ st ↦
      (stepE st.1, st.2.1 - B₂ st.1 - B₂ st.1 * st.2.1, st.2.2 + B₁ st.1 + st.2.2 * B₁ st.1)
  have hE_bd (k : ℕ) : cMatNorm (seq k).1 ≤ (1 / 2 : ℝ) ^ k * ε := by
    induction k with
    | zero => simpa [seq] using cMatNorm_le hε_pos.le hE
    | succ k ih =>
      set X := (seq k).1; have hX_nn := cMatNorm_nonneg X
      have hX_le : cMatNorm X ≤ ε := ih.trans (mul_le_of_le_one_left hε_pos.le (pow_le_one₀ (by norm_num) (by norm_num)))
      have hM2X : M ^ 2 * cMatNorm X ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hX_le (sq_nonneg M)).trans_eq hM2ε
      have hMX : M * cMatNorm X ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hX_le hM_pos.le).trans hMε
      have hX1 : cMatNorm X ≤ 1 := hX_le.trans (hε_half.trans (by norm_num))
      have h1 : cMatNorm (X * leM (B₁ X)) ≤ 1 / 2 * cMatNorm X :=
        (cMatNorm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hleB₁_bd X) hX_nn).trans (by nlinarith))
      have h2 : cMatNorm (geM (B₂ X) * leM (B₁ X)) ≤ 1 / 2 * cMatNorm X :=
        (cMatNorm_mul_le _ _).trans ((mul_le_mul (hgeB₂_bd X) (hleB₁_bd X) (cMatNorm_nonneg _) (mul_nonneg hM_pos.le hX_nn)).trans
          (by rw [show M * cMatNorm X * (M * cMatNorm X) = (M ^ 2 * cMatNorm X) * cMatNorm X by ring]; exact mul_le_mul_of_nonneg_right hM2X hX_nn))
      have h3 : cMatNorm (geM (B₂ X) * X) ≤ 1 / 2 * cMatNorm X :=
        (cMatNorm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (hgeB₂_bd X) hX_nn).trans (by nlinarith))
      have h4 : cMatNorm (geM (B₂ X) * X * leM (B₁ X)) ≤ 1 / 2 * cMatNorm X :=
        ((cMatNorm_mul_le _ _).trans <| mul_le_mul ((cMatNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hgeB₂_bd X) hX_nn))
          (hleB₁_bd X) (cMatNorm_nonneg _) (mul_nonneg (mul_nonneg hM_pos.le hX_nn) hX_nn)).trans <| by
            rw [show M * cMatNorm X * cMatNorm X * (M * cMatNorm X) = (M ^ 2 * cMatNorm X) * cMatNorm X * cMatNorm X by ring]
            exact (mul_le_mul_of_nonneg_right (mul_le_mul hM2X hX1 hX_nn (by norm_num)) hX_nn).trans_eq (by ring)
      exact ((cMatNorm_sub_le _ _).trans (max_le ((cMatNorm_sub_le _ _).trans (max_le ((cMatNorm_sub_le _ _).trans (max_le h1 h2)) h3)) h4)).trans
        ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by rw [pow_succ']; ring))
  have hPQ_bd (k : ℕ) : cMatNorm (seq k).2.1 ≤ 1 / 2 ∧ cMatNorm (seq k).2.2 ≤ 1 / 2 := by
    induction k with
    | zero => exact ⟨cMatNorm_le (by norm_num) fun _ _ ↦ by simp [seq], cMatNorm_le (by norm_num) fun _ _ ↦ by simp [seq]⟩
    | succ k ih =>
      have hX_le : cMatNorm (seq k).1 ≤ ε := (hE_bd k).trans (mul_le_of_le_one_left hε_pos.le (pow_le_one₀ (by norm_num) (by norm_num)))
      have hB1 : cMatNorm (B₁ (seq k).1) ≤ 1 / 2 := (hB₁_bd _).trans ((mul_le_mul_of_nonneg_left hX_le hM_pos.le).trans hMε)
      have hB2 : cMatNorm (B₂ (seq k).1) ≤ 1 / 2 := (hB₂_bd _).trans ((mul_le_mul_of_nonneg_left hX_le hM_pos.le).trans hMε)
      exact ⟨(cMatNorm_sub_le _ _).trans (max_le ((cMatNorm_sub_le _ _).trans (max_le ih.1 hB2))
          ((cMatNorm_mul_le _ _).trans (by nlinarith [cMatNorm_nonneg (B₂ (seq k).1), cMatNorm_nonneg (seq k).2.1]))),
        (cMatNorm_add_le _ _).trans (max_le ((cMatNorm_add_le _ _).trans (max_le ih.2 hB1))
          ((cMatNorm_mul_le _ _).trans (by nlinarith [cMatNorm_nonneg (B₁ (seq k).1), cMatNorm_nonneg (seq k).2.2])))⟩
  have hPQ_step (k : ℕ) : cMatNorm ((seq (k + 1)).2.1 - (seq k).2.1) ≤ 1 / 2 * (1 / 2 : ℝ) ^ k ∧
      cMatNorm ((seq (k + 1)).2.2 - (seq k).2.2) ≤ 1 / 2 * (1 / 2 : ℝ) ^ k := by
    have hMb : M * cMatNorm (seq k).1 ≤ 1 / 2 * (1 / 2 : ℝ) ^ k :=
      (mul_le_mul_of_nonneg_left (hE_bd k) hM_pos.le).trans
        (by rw [show M * ((1 / 2 : ℝ) ^ k * ε) = (M * ε) * (1 / 2 : ℝ) ^ k by ring]; gcongr)
    have hB1 := (hB₁_bd (seq k).1).trans hMb; have hB2 := (hB₂_bd (seq k).1).trans hMb
    refine ⟨?_, ?_⟩
    · rw [show (seq (k + 1)).2.1 - (seq k).2.1 = -(B₂ (seq k).1 + B₂ (seq k).1 * (seq k).2.1) by
        change (seq k).2.1 - B₂ (seq k).1 - B₂ (seq k).1 * (seq k).2.1 - (seq k).2.1 = _; abel, cMatNorm_neg]
      exact (cMatNorm_add_le _ _).trans (max_le hB2 ((cMatNorm_mul_le _ _).trans
        ((mul_le_mul hB2 (hPQ_bd k).1 (cMatNorm_nonneg _) (by positivity)).trans (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]))))
    · rw [show (seq (k + 1)).2.2 - (seq k).2.2 = B₁ (seq k).1 + (seq k).2.2 * B₁ (seq k).1 by
        change (seq k).2.2 + B₁ (seq k).1 + (seq k).2.2 * B₁ (seq k).1 - (seq k).2.2 = _; abel]
      exact (cMatNorm_add_le _ _).trans (max_le hB1 ((cMatNorm_mul_le _ _).trans
        ((mul_le_mul (hPQ_bd k).2 hB1 (cMatNorm_nonneg _) (by norm_num)).trans (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]))))
  have hprod (k : ℕ) : geM (1 + (seq k).2.1) * (1 + E) * leM (1 + (seq k).2.2) = 1 + (seq k).1 := by
    induction k with
    | zero => simp [seq, map_one]
    | succ k ih =>
      have hP : 1 + (seq (k + 1)).2.1 = (1 - B₂ (seq k).1) * (1 + (seq k).2.1) := by
        change 1 + ((seq k).2.1 - B₂ (seq k).1 - B₂ (seq k).1 * (seq k).2.1) = _; noncomm_ring
      have hQ : 1 + (seq (k + 1)).2.2 = (1 + (seq k).2.2) * (1 + B₁ (seq k).1) := by
        change 1 + ((seq k).2.2 + B₁ (seq k).1 + (seq k).2.2 * B₁ (seq k).1) = _; noncomm_ring
      rw [hP, hQ, map_mul, map_mul]
      calc geM (1 - B₂ (seq k).1) * geM (1 + (seq k).2.1) * (1 + E) * (leM (1 + (seq k).2.2) * leM (1 + B₁ (seq k).1))
          = geM (1 - B₂ (seq k).1) * (geM (1 + (seq k).2.1) * (1 + E) * leM (1 + (seq k).2.2)) * leM (1 + B₁ (seq k).1) := by simp only [mul_assoc]
        _ = (1 - geM (B₂ (seq k).1)) * (1 + (seq k).1) * (1 + leM (B₁ (seq k).1)) := by rw [ih, map_sub, map_add, map_one, map_one]
        _ = 1 + stepE (seq k).1 := by
            apply sub_eq_zero.mp
            calc (1 - geM (B₂ (seq k).1)) * (1 + (seq k).1) * (1 + leM (B₁ (seq k).1)) - (1 + stepE (seq k).1)
                = (seq k).1 - (geM (B₂ (seq k).1) - leM (B₁ (seq k).1)) := by dsimp only [stepE]; noncomm_ring
              _ = 0 := by rw [hB_eq, sub_self]
  have hP_lim (i j : Fin n) : ∃ p : G(f), Tendsto (fun k ↦ (seq k).2.1 i j) atTop (𝓝 p) :=
    cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric (1 / 2) (1 / 2) (by norm_num) fun k ↦ by
      rw [dist_comm, dist_eq_norm]; exact (norm_entry_le_cMatNorm ((seq (k + 1)).2.1 - (seq k).2.1) i j).trans (hPQ_step k).1
  have hQ_lim (i j : Fin n) : ∃ q : L(f), Tendsto (fun k ↦ (seq k).2.2 i j) atTop (𝓝 q) :=
    cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric (1 / 2) (1 / 2) (by norm_num) fun k ↦ by
      rw [dist_comm, dist_eq_norm]; exact (norm_entry_le_cMatNorm ((seq (k + 1)).2.2 - (seq k).2.2) i j).trans (hPQ_step k).2
  choose ΔP hΔP using hP_lim; choose ΔQ hΔQ using hQ_lim
  let ΔPm : Matrix (Fin n) (Fin n) (G(f)) := Matrix.of ΔP; let ΔQm : Matrix (Fin n) (Fin n) (L(f)) := Matrix.of ΔQ
  obtain ⟨Pu, hPu⟩ := isUnit_one_add_of_cMatNorm_lt_one (M := ΔPm) <| (cMatNorm_le (by norm_num) fun i j ↦
    le_of_tendsto (hΔP i j).norm (Eventually.of_forall fun k ↦ (norm_entry_le_cMatNorm (seq k).2.1 i j).trans (hPQ_bd k).1)).trans_lt (by norm_num)
  obtain ⟨Qu, hQu⟩ := isUnit_one_add_of_cMatNorm_lt_one (M := ΔQm) <| (cMatNorm_le (by norm_num) fun i j ↦
    le_of_tendsto (hΔQ i j).norm (Eventually.of_forall fun k ↦ (norm_entry_le_cMatNorm (seq k).2.2 i j).trans (hPQ_bd k).2)).trans_lt (by norm_num)
  have hlim : geM (1 + ΔPm) * (1 + E) * leM (1 + ΔQm) = 1 := Matrix.ext fun i j ↦
    tendsto_nhds_unique
      (show Tendsto (fun k ↦ (geM (1 + (seq k).2.1) * (1 + E) * leM (1 + (seq k).2.2)) i j)
          atTop (𝓝 ((geM (1 + ΔPm) * (1 + E) * leM (1 + ΔQm)) i j)) by
        simp_rw [Matrix.mul_apply]
        exact tendsto_finsetSum _ fun b _ ↦ Tendsto.mul (tendsto_finsetSum _ fun a _ ↦ Tendsto.mul_const _
          ((hge_cont.tendsto _).comp (tendsto_const_nhds.add (hΔP i a))))
          ((hle_cont.tendsto _).comp (tendsto_const_nhds.add (hΔQ b j))))
      (show Tendsto (fun k ↦ (geM (1 + (seq k).2.1) * (1 + E) * leM (1 + (seq k).2.2)) i j)
          atTop (𝓝 ((1 : Matrix (Fin n) (Fin n) (O(f))) i j)) by
        simp_rw [hprod, Matrix.add_apply]
        simpa using tendsto_const_nhds.add (squeeze_zero_norm
          (fun k ↦ (norm_entry_le_cMatNorm (seq k).1 i j).trans (hE_bd k))
          (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const ε)))
  refine ⟨Qu⁻¹, Pu⁻¹, ?_⟩
  have h1 : geM Pu.1 * (1 + E) * leM Qu.1 = 1 := by rw [hPu, hQu]; exact hlim
  calc (1 : Matrix (Fin n) (Fin n) (O(f))) + E
      = geM (Pu⁻¹).1 * (geM Pu.1 * (1 + E) * leM Qu.1) * leM (Qu⁻¹).1 := by
        simp only [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
        simp only [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
    _ = geM (Pu⁻¹).1 * leM (Qu⁻¹).1 := by rw [h1, mul_one]

/-- **Cartan's Lemma on a two-piece Laurent cover** (`le * ge` order), obtained from
`exists_cartan_factorization` by matrix transposition. -/
theorem exists_cartan_factorization_le_ge (hA : IsAffinoidAlgebra K A) (f : A) (n : ℕ) :
    ∃ ε > 0, ∀ E : Matrix (Fin n) (Fin n) (O(f)), (∀ i j, ‖E i j‖ ≤ ε) →
      ∃ (U : (Matrix (Fin n) (Fin n) (L(f)))ˣ) (V : (Matrix (Fin n) (Fin n) (G(f)))ˣ),
        (1 : Matrix (Fin n) (Fin n) (O(f))) + E = (leToOverlap f).mapMatrix U.1 * (geToOverlap f).mapMatrix V.1 := by
  obtain ⟨ε, hε_pos, hcartan⟩ := exists_cartan_factorization hA f n
  refine ⟨ε, hε_pos, fun E hE ↦ ?_⟩
  obtain ⟨U, V, hUV⟩ := hcartan E.transpose fun i j ↦ hE j i
  have ht := congrArg Matrix.transpose hUV
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_transpose, Matrix.transpose_mul] at ht
  exact ⟨⟨U.1.transpose, (U⁻¹).1.transpose, by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩,
    ⟨V.1.transpose, (V⁻¹).1.transpose, by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩, ht⟩

end BoundedSplitAndCartan

section LaurentApproximation

variable {A : Type*} [NormedCommRing A] [IsUltrametricDist A]

private lemma mk_polynomialToRestricted_overlap (f : A) (p : MvPolynomial (Fin 2) A) :
    Ideal.Quotient.mk (laurentFractionIdeal (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f))
        (TauCeti.MvPowerSeries.polynomialToRestricted (fun _ : Fin 2 ↦ 1) p) =
      MvPolynomial.eval₂ (algebraMap A (O(f))) ![algebraMap A _ f, Ring.inverse (algebraMap A _ f)] p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval₂_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Ideal.Quotient.mk_algebraMap]
  | add p q hp hq => simp only [map_add, MvPolynomial.eval₂_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp, TauCeti.MvPowerSeries.polynomialToRestricted_X]
    congr 1; fin_cases k
    · exact LaurentFraction.mk_X_castAdd (f := fun _ : Fin 1 ↦ f) (g := fun _ : Fin 1 ↦ f) 0
    · exact LaurentFraction.mk_X_natAdd (f := fun _ : Fin 1 ↦ f) (g := fun _ : Fin 1 ↦ f) 0

/-- Density of `geToOverlap f` in the overlap `A⟨f, f⁻¹⟩`. -/
theorem exists_laurentOverlap_approx_ge (f : A) (w : O(f)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : G(f), ‖w - geToOverlap f v‖ < δ := by
  let I := laurentFractionIdeal (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f)
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨_, hp_ball, ⟨p, rfl⟩⟩ := Metric.dense_iff.mp
    (TauCeti.MvPowerSeries.denseRange_polynomialToRestricted (R := A) (c := fun _ : Fin 2 ↦ 1)) g δ hδ
  refine ⟨MvPolynomial.eval₂ (algebraMap A (G(f))) ![algebraMap A _ f, Ring.inverse (algebraMap A _ f)] p, ?_⟩
  have hv : geToOverlap f (MvPolynomial.eval₂ (algebraMap A (G(f))) ![algebraMap A _ f, Ring.inverse (algebraMap A _ f)] p) =
      Ideal.Quotient.mk I (TauCeti.MvPowerSeries.polynomialToRestricted (fun _ : Fin 2 ↦ 1) p) := by
    rw [mk_polynomialToRestricted_overlap f p]
    refine (MvPolynomial.hom_eval₂ p (algebraMap A _) (geToOverlap f).toRingHom _).trans ?_
    congr 1
    · ext a; exact (geToOverlap f).commutes a
    · funext k; fin_cases k
      · exact (geToOverlap f).commutes f
      · exact ((LaurentFraction.isUnit_algebraMap (f := (Fin.elim0 : Fin 0 → A)) (g := fun _ : Fin 1 ↦ f) 0).map_ringInverse
          (geToOverlap f)).trans (congrArg Ring.inverse ((geToOverlap f).commutes f))
  rw [hv, ← map_sub]
  exact (Ideal.Quotient.norm_mk_le I _).trans_lt (by simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hp_ball)

/-- Dense Laurent-polynomial approximation in `A⟨f, f⁻¹⟩` by elements of the form `f⁻ᴺ * a`
with `a ∈ A`. -/
theorem exists_laurentOverlap_approx_pow_le (f : A) (w : O(f)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (a : A), ‖w - Ring.inverse (algebraMap A (O(f)) f) ^ N * algebraMap A _ a‖ < δ := by
  classical
  let I := laurentFractionIdeal (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f)
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨_, hp_ball, ⟨p, rfl⟩⟩ := Metric.dense_iff.mp
    (TauCeti.MvPowerSeries.denseRange_polynomialToRestricted (R := A) (c := fun _ : Fin 2 ↦ 1)) g δ hδ
  let fO : O(f) := algebraMap A _ f; let fiO : O(f) := Ring.inverse fO
  have hpow_inv (k : ℕ) : fiO ^ k * fO ^ k = 1 := by
    rw [← mul_pow, LaurentFraction.inverse_algebraMap_mul_algebraMap (f := fun _ : Fin 1 ↦ f) (g := fun _ : Fin 1 ↦ f) 0, one_pow]
  let N : ℕ := p.totalDegree
  refine ⟨N, ∑ t ∈ p.support, p.coeff t * f ^ (t 0 + (N - t 1)), ?_⟩
  have ha_eq : fiO ^ N * algebraMap A (O(f)) (∑ t ∈ p.support, p.coeff t * f ^ (t 0 + (N - t 1))) =
      Ideal.Quotient.mk I (TauCeti.MvPowerSeries.polynomialToRestricted (fun _ : Fin 2 ↦ 1) p) := by
    rw [mk_polynomialToRestricted_overlap f p, MvPolynomial.eval₂_eq', map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht1 : t 1 ≤ N := (show t 1 ≤ t.sum fun _ e ↦ e by
      by_cases hmem : (1 : Fin 2) ∈ t.support
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
      · simp [Finsupp.notMem_support_iff.mp hmem]).trans (MvPolynomial.le_totalDegree ht)
    rw [Fin.prod_univ_two, map_mul, map_pow, pow_add]
    have hsplit : fiO ^ N = fiO ^ (t 1) * fiO ^ (N - t 1) := by rw [← pow_add, Nat.add_sub_of_le ht1]
    calc fiO ^ N * (algebraMap A (O(f)) (p.coeff t) * (fO ^ (t 0) * fO ^ (N - t 1)))
        = algebraMap A (O(f)) (p.coeff t) * (fO ^ (t 0) * fiO ^ (t 1)) * (fiO ^ (N - t 1) * fO ^ (N - t 1)) := by
            rw [hsplit]; ring
      _ = algebraMap A (O(f)) (p.coeff t) * (fO ^ (t 0) * fiO ^ (t 1)) := by rw [hpow_inv, mul_one]
  rw [ha_eq, ← map_sub]
  exact (Ideal.Quotient.norm_mk_le I _).trans_lt (by simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hp_ball)

end LaurentApproximation

end Lib.AlgebraicGeometry.Degeneration
