module

public import Lib.HilbertGalois.Carayol.CarayolSelfDualBase
import Lib.HilbertGalois.Carayol.CarayolSelfDualLocalDuality
import Lib.HilbertGalois.Carayol.CarayolUnitAlpha
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic

/-!
# `Q`-coprime scale `N₀` and finite `Q`-coprime dual torsion `carayolBaseDualQuot`

Re-exports `CarayolSelfDualLocalDuality` (and `CarayolSelfDualBase`), and proves
`exists_carayolSelfDual_scale_and_coprime_dual`.
-/

@[expose] public section
noncomputable section
open NumberField
open scoped Quaternion NumberField

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma q_eq_of_mem_ideal {E : Type} [Field E] [NumberField E] {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    {w : New.FinPlace E} {q₁ q₂ : ℕ} (h1 : q₁ ∈ Q) (h2 : q₂ ∈ Q) (hw1 : (q₁ : 𝓞 E) ∈ w.asIdeal) (hw2 : (q₂ : 𝓞 E) ∈ w.asIdeal) : q₁ = q₂ := by
  by_contra hne
  obtain ⟨u, v, huv⟩ := (Nat.prime_iff_prime_int.mp (hQ q₁ h1)).coprime_iff_not_dvd.mpr fun hd ↦
    hne (((hQ q₂ h2).eq_one_or_self_of_dvd q₁ (Int.natCast_dvd_natCast.mp hd)).resolve_left (hQ q₁ h1).ne_one)
  have huvE : (u : 𝓞 E) * (q₁ : 𝓞 E) + (v : 𝓞 E) * (q₂ : 𝓞 E) = 1 := by exact_mod_cast huv
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (huvE ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hw1) (w.asIdeal.mul_mem_left _ hw2)))

private lemma splitNegHalf_xor_at_Q (d : ℕ) [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ New.chiK d q = 1) (b : ℕ → ℤ)
    (hb : ∀ q ∈ Q, ((q : 𝓞 (cmCompositum F d)) ∣ (carayolHalfInt F d - (b q : 𝓞 _)) *
      (star (carayolHalfInt F d) - (b q : 𝓞 _))) ∧ IsCoprime (carayolHalfInt F d - (b q : 𝓞 _)) (star (carayolHalfInt F d) - (b q : 𝓞 _)))
    {w : New.FinPlace (cmCompositum F d)} (hw : ∃ q ∈ Q, (q : 𝓞 (cmCompositum F d)) ∈ w.asIdeal) :
    w ∈ carayolSplitNegHalf (F := F) d Q b ↔ star w ∉ carayolSplitNegHalf (F := F) d Q b := by
  obtain ⟨q, hq, hqw⟩ := hw; have hqw_s : (q : 𝓞 (cmCompositum F d)) ∈ (star w).asIdeal := New.mem_star_place.mpr (by simpa using hqw)
  obtain ⟨_, hxor⟩ := split_place_star_ne_and_xor (hb q hq).1 (hb q hq).2 hqw; have hQ' : ∀ r ∈ Q, r.Prime := fun r hr ↦ (hQ r hr).1
  have h1 : w ∈ carayolSplitNegHalf (F := F) d Q b ↔ carayolHalfInt F d - (b q : 𝓞 (cmCompositum F d)) ∈ (star w).asIdeal :=
    ⟨fun ⟨q', hq', hq'w, hm⟩ ↦ by rw [q_eq_of_mem_ideal hQ' hq' hq hq'w hqw] at hm; simpa [New.mem_star_place, star_sub] using hm,
     fun h ↦ ⟨q, hq, hqw, by simpa [New.mem_star_place, star_sub] using h⟩⟩
  have h2 : star w ∈ carayolSplitNegHalf (F := F) d Q b ↔ carayolHalfInt F d - (b q : 𝓞 (cmCompositum F d)) ∈ w.asIdeal :=
    ⟨fun ⟨q', hq', hq's, hm⟩ ↦ by rw [q_eq_of_mem_ideal hQ' hq' hq hq's hqw_s] at hm; simpa [star_sub] using New.mem_star_place.mp hm,
     fun h ↦ ⟨q, hq, hqw_s, New.mem_star_place.mpr (by simpa [star_sub] using h)⟩⟩
  rw [h1, h2, hxor, not_not]

/-- For every finite place `w` over `q ∈ Q` (`chiK d q = 1`), `carayolSelfDualLocal` is exactly
self-dual for `carayolAdelicPairing α` (both directions, no scaling factor at `q`). -/
theorem carayolSelfDualLocal_selfDual_at_split {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {α : (carayolAlg D (cmCompositum F d))ˣ} (hα_herm : carayolStar α.val = α.val)
    {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ New.chiK d q = 1) (b : ℕ → ℤ)
    (hb : ∀ q ∈ Q, ((q : 𝓞 (cmCompositum F d)) ∣ (carayolHalfInt F d - (b q : 𝓞 _)) *
      (star (carayolHalfInt F d) - (b q : 𝓞 _))) ∧
      IsCoprime (carayolHalfInt F d - (b q : 𝓞 _)) (star (carayolHalfInt F d) - (b q : 𝓞 _)))
    {w : New.FinPlace (cmCompositum F d)} (hw : ∃ q ∈ Q, (q : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (y : carayolLocalAlg D (cmCompositum F d) w) :
    y ∈ carayolSelfDualLocal 𝒪 d α Q b w ↔
      ∀ x ∈ carayolSelfDualLocal 𝒪 d α Q b (star w),
        carayolAdelicPairing α (carayolSingleAdd D d (star w) x) (carayolSingleAdd D d w y) = 1 := by
  have hxor := splitNegHalf_xor_at_Q (F := F) d hQ b hb hw
  classical
  by_cases hw_s : w ∈ carayolSplitNegHalf (F := F) d Q b
  · simp only [carayolSelfDualLocal, hw_s, hxor.mp hw_s, ↓reduceIte]; rfl
  · simp only [carayolSelfDualLocal, hw_s, not_not.mp (mt hxor.mpr hw_s), ↓reduceIte]
    have aux (u w' : New.FinPlace (cmCompositum F d)) (huw : star u = w') (y' : carayolLocalAlg D _ w') :
        y' ∈ localCarayolOrder 𝒪 d w' ↔ ∀ x ∈ carayolLocalDual 𝒪 d α u,
          carayolAdelicPairing α (carayolSingleAdd D d u x) (carayolSingleAdd D d w' y') = 1 := by
      subst huw; rw [mem_localCarayolOrder_iff_forall_localDual 𝒪 d α u y']
      exact forall₂_congr fun x _ ↦ by rw [carayolAdelicPairing_skew hα_herm, inv_eq_one]
    exact aux (star w) w (star_star w) y

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma exists_coprime_part (E : Type*) [Field E] [NumberField E] (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    ∀ M : ℕ, 0 < M → ∃ N₀ M_Q : ℕ, 0 < N₀ ∧ M = M_Q * N₀ ∧ (∀ q ∈ Q, ¬ q ∣ N₀) ∧
      ∀ w : New.FinPlace E, (∀ q ∈ Q, (q : 𝓞 E) ∉ w.asIdeal) → Valued.v (M_Q : New.LocField w) = 1
  | 0, h => absurd h (lt_irrefl 0)
  | M + 1, _ => by
    classical
    by_cases hex : ∃ q ∈ Q, q ∣ M + 1
    · obtain ⟨q, hq, hqM⟩ := hex; have _ : (M + 1) / q < M + 1 := Nat.div_lt_self (Nat.succ_pos M) (hQ q hq).one_lt
      obtain ⟨N₀, M_Q', hN₀, hEq, hndvd, hv⟩ := exists_coprime_part E Q hQ ((M + 1) / q)
        (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos M) hqM) (hQ q hq).pos)
      refine ⟨N₀, q * M_Q', hN₀, by rw [mul_assoc, ← hEq, Nat.mul_div_cancel' hqM], hndvd, fun w hw ↦ ?_⟩
      rw [Nat.cast_mul, map_mul, hv w hw, mul_one]; simpa using New.v_algebraMap_eq_one (w := w) (x := (q : 𝓞 E)) (hw q hq)
    · push Not at hex; exact ⟨M + 1, 1, Nat.succ_pos M, (one_mul _).symm, hex, fun w _ ↦ by simp⟩
termination_by M => M

private lemma carayolAdelicPairing_add_left {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {α : (carayolAlg D (cmCompositum F d))ˣ} (hα_herm : carayolStar α.val = α.val) (x₁ x₂ y : carayolAdelicAlg D (cmCompositum F d)) :
    carayolAdelicPairing α (x₁ + x₂) y = carayolAdelicPairing α x₁ y * carayolAdelicPairing α x₂ y := by
  rw [carayolAdelicPairing_skew hα_herm (x₁ + x₂), carayolAdelicPairing_add_right, mul_inv,
    ← carayolAdelicPairing_skew hα_herm, ← carayolAdelicPairing_skew hα_herm]

omit [NumberField.IsTotallyReal F] in
private lemma carayolAdelicPairing_nsmul_right {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (x y : carayolAdelicAlg D (cmCompositum F d)) (n : ℕ) :
    carayolAdelicPairing α x (n • y) = (carayolAdelicPairing α x y) ^ n := by
  induction n with | zero => simp [carayolAdelicPairing_zero_right] | succ n ih => rw [succ_nsmul, carayolAdelicPairing_add_right, ih, pow_succ]

omit [NumberField.IsTotallyReal F] in
private lemma carayolEvalAtE_cmIncl {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] (w : New.FinPlace (cmCompositum F d)) (e : New.𝔸f (cmCompositum F d)) :
    carayolEvalAtE D (cmCompositum F d) w (carayolCMInclAdelic D (cmCompositum F d) e) =
      algebraMap (New.LocField w) (carayolLocalAlg D (cmCompositum F d) w) (New.evalAt w e) := rfl

omit [NumberField.IsTotallyReal F] in
private lemma continuous_carayolPairingArg {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) :
    Continuous (fun p : carayolAdelicAlg D (cmCompositum F d) × carayolAdelicAlg D (cmCompositum F d) ↦
      quatTrd (p.1 * carayolDiagEmbE D _ (carayolSkewElem F D d) * carayolStarAdelic p.2 * carayolDiagEmbE D _ α.val)) := by
  let ι := (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))).comp (algebraMap F (cmCompositum F d))
  have hre : Continuous fun z : carayolAdelicAlg D (cmCompositum F d) ↦ z.re := (continuous_apply 0).comp
    (continuous_induced_dom : Continuous (QuaternionAlgebra.equivTuple (ι D.a) 0 (ι D.b) : carayolAdelicAlg D _ → Fin 4 → New.𝔸f _))
  have htrd : Continuous (quatTrd : carayolAdelicAlg D (cmCompositum F d) → New.𝔸f (cmCompositum F d)) := by
    rw [show (quatTrd : carayolAdelicAlg D _ → New.𝔸f _) = fun z ↦ z.re + z.re from funext fun z ↦ by simp [quatTrd, two_mul]]; exact hre.add hre
  have : ContinuousMul (carayolAdelicAlg D (cmCompositum F d)) := ⟨continuous_carayolAdelicAlg_mul D (cmCompositum F d)⟩
  exact htrd.comp (((continuous_fst.mul continuous_const).mul ((continuous_carayolStarAdelic D (cmCompositum F d)).comp continuous_snd)).mul continuous_const)

private def carayolFormBilin {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) : LinearMap.BilinForm ℚ (carayolAlg D (cmCompositum F d)) :=
  LinearMap.mk₂ ℚ (carayolForm α (carayolTwistSkew F D d α)) (fun _ _ _ ↦ by simp only [carayolForm, add_mul, map_add])
    (fun c _ _ ↦ by simp only [carayolForm, smul_mul_assoc]; rw [← IsScalarTower.algebraMap_smul (cmCompositum F d) c, LinearMap.map_smul, IsScalarTower.algebraMap_smul, map_smul])
    (fun _ y₁ y₂ ↦ by
      have hadd (u v : carayolAlg D (cmCompositum F d)) : carayolStar (u + v) = carayolStar u + carayolStar v := by rcases u with ⟨_, _, _, _⟩; rcases v with ⟨_, _, _, _⟩; ext <;> simp [carayolStar, add_comm]
      simp only [carayolForm, carayolInv, hadd, mul_add, add_mul, map_add])
    (fun c _ _ ↦ by
      have hsm (u : carayolAlg D (cmCompositum F d)) : carayolStar (c • u) = algebraMap ℚ (cmCompositum F d) c • carayolStar u := by
        rw [← IsScalarTower.algebraMap_smul (cmCompositum F d) c u]; rcases u with ⟨_, _, _, _⟩; ext <;> simp [carayolStar, Algebra.smul_def]
      simp only [carayolForm, carayolInv, hsm, mul_smul_comm, smul_mul_assoc]; rw [LinearMap.map_smul, IsScalarTower.algebraMap_smul, map_smul])

private lemma carayolFormBilin_nondegenerate {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {α : (carayolAlg D (cmCompositum F d))ˣ} (hα_herm : carayolStar α.val = α.val) : (carayolFormBilin (F := F) d α).Nondegenerate := by
  have ha := cmCompositum_star_algebraMap F d D.a; have hb := cmCompositum_star_algebraMap F d D.b
  obtain ⟨hγ_unit, hγ_skew⟩ := carayolTwistSkew_isUnit_and_skew d hα_herm
  let Φ := carayolFormBilin (F := F) d α; let γ := carayolTwistSkew F D d α
  have hsepR : Φ.SeparatingRight := fun y hy ↦ by
    let w := γ * carayolInv α y
    have htr (z : carayolAlg D (cmCompositum F d)) : Algebra.trace ℚ (cmCompositum F d) (quatTrd (z * w)) = 0 := by
      have h : carayolForm α γ z y = 0 := hy z; dsimp [carayolForm] at h; rwa [mul_assoc] at h
    have h0 (c : cmCompositum F d) (hc : ∀ r : cmCompositum F d, Algebra.trace ℚ (cmCompositum F d) (r * c) = 0) : c = 0 :=
      (_root_.traceForm_nondegenerate ℚ (cmCompositum F d)).1 c fun r ↦ by simpa [Algebra.traceForm_apply, mul_comm] using hc r
    have hre : w.re = 0 := (mul_eq_zero.mp (h0 (2 * w.re) fun r ↦ by convert htr ⟨r, 0, 0, 0⟩ using 2; rcases w with ⟨_, _, _, _⟩; simp [quatTrd, two_mul]; ring)).resolve_left two_ne_zero
    have himI : w.imI = 0 := (mul_eq_zero.mp (h0 (2 * algebraMap F _ D.a * w.imI) fun r ↦ by convert htr ⟨0, r, 0, 0⟩ using 2; rcases w with ⟨_, _, _, _⟩; simp [quatTrd, two_mul]; ring)).resolve_left (mul_ne_zero two_ne_zero ((map_ne_zero _).mpr D.ha))
    have himJ : w.imJ = 0 := (mul_eq_zero.mp (h0 (2 * algebraMap F _ D.b * w.imJ) fun r ↦ by convert htr ⟨0, 0, r, 0⟩ using 2; rcases w with ⟨_, _, _, _⟩; simp [quatTrd, two_mul]; ring)).resolve_left (mul_ne_zero two_ne_zero ((map_ne_zero _).mpr D.hb))
    have himK : w.imK = 0 := (mul_eq_zero.mp (h0 (-2 * algebraMap F _ D.a * algebraMap F _ D.b * w.imK) fun r ↦ by convert htr ⟨0, 0, 0, r⟩ using 2; rcases w with ⟨_, _, _, _⟩; simp [quatTrd, two_mul]; ring)).resolve_left (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) ((map_ne_zero _).mpr D.ha)) ((map_ne_zero _).mpr D.hb))
    have hs0 : carayolStar (0 : carayolAlg D (cmCompositum F d)) = 0 := by ext <;> simp [carayolStar]
    simpa [carayolInv_involutive ha hb hα_herm y, show carayolInv α 0 = 0 by simp [carayolInv, hs0]] using congrArg (carayolInv α) (hγ_unit.mul_right_eq_zero.mp (QuaternionAlgebra.ext hre himI himJ himK))
  refine ⟨fun x hx ↦ hsepR x fun u ↦ ?_, hsepR⟩
  have h1 := carayolForm_alternating ha hb hα_herm hγ_skew (x + u); have h2 := carayolForm_alternating ha hb hα_herm hγ_skew x; have h3 := carayolForm_alternating ha hb hα_herm hγ_skew u
  change Φ (x + u) (x + u) = 0 at h1; change Φ x x = 0 at h2; change Φ u u = 0 at h3
  simp only [map_add, LinearMap.add_apply, h2, h3, zero_add, add_zero] at h1; rwa [hx u, add_zero] at h1

private lemma carayolBaseDualQuot_finite {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {α : (carayolAlg D (cmCompositum F d))ˣ} (hα_herm : carayolStar α.val = α.val) (Q : Finset ℕ) (b : ℕ → ℤ) {N₀ : ℕ}
    (hN₀ : 0 < N₀) : Finite (carayolBaseDualQuot 𝒪 d α Q b N₀) := by
  let Λ := carayolSelfDualFrameLat 𝒪 d α Q b 1; have : Module.Finite ℚ (carayolAlg D (cmCompositum F d)) := Module.Finite.trans (cmCompositum F d) _
  obtain ⟨_, M₁, _, hM₁_pos, _, hM₁_mem, _⟩ := isOpen_and_commensurable_carayolSelfDual 𝒪 d α Q b 1
  have hΛ_span : Submodule.span ℚ (Λ : Set (carayolAlg D (cmCompositum F d))) = ⊤ := by
    rw [eq_top_iff, ← carayolOrder_span_rat 𝒪 d]; refine Submodule.span_le.mpr fun a ha ↦ ?_
    rw [show a = (M₁ : ℚ)⁻¹ • ((M₁ : ℤ) • a) by rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; simp [hM₁_pos.ne']]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (hM₁_mem a ha))
  have hclear (v : carayolAlg D (cmCompositum F d)) : ∃ n : ℕ, 0 < n ∧ (n : ℤ) • v ∈ Λ :=
    Submodule.span_induction (fun y hy ↦ ⟨1, one_pos, by simpa using hy⟩) ⟨1, one_pos, by simp⟩
      (fun u v _ _ ⟨n₁, h₁, hu⟩ ⟨n₂, h₂, hv⟩ ↦ ⟨n₁ * n₂, Nat.mul_pos h₁ h₂, by
        rw [smul_add, Nat.cast_mul]; exact Λ.add_mem (by rw [mul_comm, mul_smul]; exact Λ.smul_mem _ hu) (by rw [mul_smul]; exact Λ.smul_mem _ hv)⟩)
      (fun q u _ ⟨n₁, h₁, hu⟩ ↦ ⟨n₁ * q.den, Nat.mul_pos h₁ q.pos, by
        rw [show ((n₁ * q.den : ℕ) : ℤ) • (q • u) = q.num • ((n₁ : ℤ) • u) by
          simp_rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; congr 1; push_cast; rw [mul_assoc, Rat.den_mul_eq_num]; ring]
        exact Λ.smul_mem _ hu⟩) (hΛ_span ▸ Submodule.mem_top : v ∈ Submodule.span ℚ (Λ : Set _))
  let e := Module.finBasis ℚ (carayolAlg D (cmCompositum F d)); choose k hk_pos hk_mem using fun i ↦ hclear (e i)
  let bas : Module.Basis _ ℚ (carayolAlg D (cmCompositum F d)) := e.unitsSMul fun i ↦ Units.mk0 (k i : ℚ) (Nat.cast_ne_zero.mpr (hk_pos i).ne')
  have hbas_mem (i) : bas i ∈ Λ := by simpa [bas, Module.Basis.unitsSMul_apply, ← Int.cast_smul_eq_zsmul ℚ] using hk_mem i
  let Φ := carayolFormBilin (F := F) d α; have hΦ := carayolFormBilin_nondegenerate d hα_herm
  let bStar := Φ.flip.dualBasis hΦ.flip bas; choose c hc_pos hc_mem using fun i ↦ hclear (bStar i)
  let C : ℕ := ∏ i, c i; let K := N₀ * C; have hK_pos : 0 < K := Nat.mul_pos hN₀ (Finset.prod_pos fun i _ ↦ hc_pos i)
  let g := fun i ↦ (N₀ : ℚ)⁻¹ • bStar i
  have hKg (i) : (K : ℤ) • g i ∈ Λ := by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ i)
    have hNg : (N₀ : ℤ) • g i = bStar i := by rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN₀.ne'), one_smul]
    rw [show (K : ℤ) • g i = (m : ℤ) • ((c i : ℤ) • bStar i) by
      rw [← hNg, show K = (m * c i) * N₀ by dsimp only [K, C]; rw [hm, mul_comm (c i), mul_comm _ N₀], Nat.cast_mul, Nat.cast_mul, mul_smul, mul_smul]]
    exact Λ.smul_mem _ (hc_mem i)
  have hcoeff (y : ↥(carayolBaseDualLat 𝒪 d α Q b N₀)) (i) : ∃ m : ℤ, (N₀ : ℚ) * bStar.repr y.1 i = m := by rw [LinearMap.BilinForm.dualBasis_repr_apply]; exact y.2 (bas i) (hbas_mem i)
  let m (y : ↥(carayolBaseDualLat 𝒪 d α Q b N₀)) (i) : ℤ := Classical.choose (hcoeff y i)
  have hy_eq (y) : y.1 = ∑ i, m y i • g i := by
    conv_lhs => rw [← bStar.sum_repr y.1]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, ← Classical.choose_spec (hcoeff y i)]; field_simp [Nat.cast_ne_zero.mpr hN₀.ne']
  let rep (q : carayolBaseDualQuot 𝒪 d α Q b N₀) := Classical.choose (QuotientAddGroup.mk_surjective q)
  have hrep (q : carayolBaseDualQuot 𝒪 d α Q b N₀) : QuotientAddGroup.mk (rep q) = q := Classical.choose_spec (QuotientAddGroup.mk_surjective q)
  let φ : carayolBaseDualQuot 𝒪 d α Q b N₀ → (_ → Fin K) := fun q i ↦ ⟨(m (rep q) i % K).toNat, by
    have h1 := Int.emod_nonneg (m (rep q) i) (Int.natCast_ne_zero.mpr hK_pos.ne'); have h2 := Int.emod_lt_of_pos (m (rep q) i) (Int.natCast_pos.mpr hK_pos); omega⟩
  refine Finite.of_injective φ fun q₁ q₂ hq ↦ ?_
  have hmem : rep q₂ - rep q₁ ∈ (Λ.comap (carayolBaseDualLat 𝒪 d α Q b N₀).subtype).toAddSubgroup := by
    have hsub : (rep q₂).1 - (rep q₁).1 = ∑ i, ((m (rep q₂) i - m (rep q₁) i) / K) • ((K : ℤ) • g i) := by
      conv_lhs => rw [hy_eq (rep q₂), hy_eq (rep q₁), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hme : m (rep q₂) i % K = m (rep q₁) i % K := by
        have hnn (a : ℤ) : ((a % K).toNat : ℤ) = a % K := Int.toNat_of_nonneg (Int.emod_nonneg a (Int.natCast_ne_zero.mpr hK_pos.ne'))
        have h1 := congrArg (Nat.cast (R := ℤ)) (congrArg (fun f ↦ (f i : ℕ)) hq.symm); dsimp [φ] at h1; rwa [hnn, hnn] at h1
      obtain ⟨d, hd⟩ := Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hme, sub_self, Int.zero_emod] : (m (rep q₂) i - m (rep q₁) i) % K = 0)
      rw [← sub_smul, hd, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hK_pos.ne'), mul_comm, mul_smul]
    change (rep q₂).1 - (rep q₁).1 ∈ Λ; rw [hsub]; exact Λ.sum_mem fun i _ ↦ Λ.smul_mem _ (hKg i)
  have hmk : QuotientAddGroup.mk (rep q₁) = QuotientAddGroup.mk (rep q₂) := QuotientAddGroup.eq.mpr (by rw [neg_add_eq_sub]; exact hmem)
  rwa [hrep q₁, hrep q₂] at hmk

omit [NumberField.IsTotallyReal F] in
private lemma exists_diagEmbE_sub_mem_open {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    {U : Set (carayolAdelicAlg D (cmCompositum F d))} (hU : IsOpen U) (h0 : 0 ∈ U) (z : carayolAdelicAlg D (cmCompositum F d)) :
    ∃ a : carayolAlg D (cmCompositum F d), carayolDiagEmbE D (cmCompositum F d) a - z ∈ U := by
  have : ContinuousAdd (carayolAdelicAlg D (cmCompositum F d)) := quat_continuousAdd
  let toAd : New.𝔸f (cmCompositum F d) × New.𝔸f (cmCompositum F d) × New.𝔸f (cmCompositum F d) × New.𝔸f (cmCompositum F d) →
      carayolAdelicAlg D (cmCompositum F d) := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  have hcont : Continuous toAd := continuous_induced_rng.mpr (continuous_pi fun i ↦ by
    fin_cases i <;> [exact continuous_fst; exact continuous_fst.comp continuous_snd;
      exact continuous_fst.comp (continuous_snd.comp continuous_snd); exact continuous_snd.comp (continuous_snd.comp continuous_snd)])
  have hzV : (z.re, z.imI, z.imJ, z.imK) ∈ toAd ⁻¹' ((fun u ↦ u + (-z)) ⁻¹' U) := by
    change (⟨z.re, z.imI, z.imJ, z.imK⟩ : carayolAdelicAlg D _) + (-z) ∈ U
    rw [show (⟨z.re, z.imI, z.imJ, z.imK⟩ : carayolAdelicAlg D _) = z from rfl, add_neg_cancel]; exact h0
  obtain ⟨⟨a₀, a₁, a₂, a₃⟩, ha⟩ := (New.denseRange_algebraMap_finAdele.prodMap (New.denseRange_algebraMap_finAdele.prodMap
    (New.denseRange_algebraMap_finAdele.prodMap New.denseRange_algebraMap_finAdele))).exists_mem_open
    ((hU.preimage (continuous_id.add continuous_const)).preimage hcont) ⟨(z.re, z.imI, z.imJ, z.imK), hzV⟩
  exact ⟨⟨a₀, a₁, a₂, a₃⟩, by rw [sub_eq_add_neg]; exact ha⟩

private lemma exists_Q_coprime_scale {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {α : (carayolAlg D (cmCompositum F d))ˣ} (hα_herm : carayolStar α.val = α.val) {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ New.chiK d q = 1) (b : ℕ → ℤ)
    (hb : ∀ q ∈ Q, ((q : 𝓞 (cmCompositum F d)) ∣ (carayolHalfInt F d - (b q : 𝓞 _)) * (star (carayolHalfInt F d) - (b q : 𝓞 _))) ∧
      IsCoprime (carayolHalfInt F d - (b q : 𝓞 _)) (star (carayolHalfInt F d) - (b q : 𝓞 _))) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ (∀ q ∈ Q, ¬ q ∣ N₀) ∧ ∀ x ∈ carayolSelfDualAdelicLat 𝒪 d α Q b, ∀ y ∈ carayolSelfDualAdelicLat 𝒪 d α Q b, carayolAdelicPairing α x (N₀ • y) = 1 := by
  let f : carayolAdelicAlg D (cmCompositum F d) × carayolAdelicAlg D (cmCompositum F d) → New.𝔸f (cmCompositum F d) :=
    fun p ↦ quatTrd (p.1 * carayolDiagEmbE D _ (carayolSkewElem F D d) * carayolStarAdelic p.2 * carayolDiagEmbE D _ α.val)
  let K : Set (New.𝔸f (cmCompositum F d)) := f '' ((adelicCarayolOrder 𝒪 d : Set _) ×ˢ (adelicCarayolOrder 𝒪 d : Set _))
  have hK : IsCompact K := ((isCompact_adelicCarayolOrder 𝒪 d).prod (isCompact_adelicCarayolOrder 𝒪 d)).image (continuous_carayolPairingArg (F := F) α)
  obtain ⟨t, _, ht_cov⟩ := hK.elim_nhds_subcover (fun x ↦ (fun y ↦ y - x) ⁻¹' (New.Ô (cmCompositum F d) : Set _))
    fun x _ ↦ (New.isOpen_Ô.preimage (continuous_sub_right x)).mem_nhds (by simp)
  obtain ⟨M, hM0, hM_mem⟩ := New.exists_forall_mul_mem_Ô (fun x : t ↦ x.1)
  have hM : ∀ z ∈ K, (M : New.𝔸f _) * z ∈ New.Ô _ := fun z hz ↦ by
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (ht_cov hz); simpa [mul_sub] using (New.Ô _).add_mem ((New.Ô _).mul_mem (natCast_mem (New.Ô _) M) hzx) (hM_mem ⟨x, hx⟩)
  obtain ⟨N₀, M_Q, hN₀_pos, hM_eq, hndvd, hvM_Q⟩ := exists_coprime_part (cmCompositum F d) Q (fun q hq ↦ (hQ q hq).1) M (Nat.pos_of_ne_zero hM0)
  refine ⟨N₀, hN₀_pos, hndvd, fun x hx y hy ↦ ?_⟩
  let WQ : Set (New.FinPlace (cmCompositum F d)) := {w | ∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal}
  have hWQ_fin : WQ.Finite := (Q.finite_toSet.biUnion fun q hq ↦ @New.finite_natCast_mem _ _ _ q ⟨(hQ q hq).1.ne_zero⟩).subset
    fun w ⟨q, hq, hqw⟩ ↦ Set.mem_iUnion₂.mpr ⟨q, Finset.mem_coe.mpr hq, hqw⟩
  let WFin := hWQ_fin.toFinset; let eQ : New.𝔸f (cmCompositum F d) := New.idem WQ
  have heQ_star : star eQ = eQ := by
    rw [show eQ = New.idem WQ from rfl, New.star_idem]; congr 1; ext w
    exact ⟨fun ⟨q, hq, hqw⟩ ↦ ⟨q, hq, by simpa using hqw⟩, fun ⟨q, hq, hqw⟩ ↦ ⟨q, hq, New.mem_star_place.mpr (by simpa using hqw)⟩⟩
  let xQ := carayolCMInclAdelic D _ eQ * x; let xOff := carayolCMInclAdelic D _ (1 - eQ) * x
  let yQ := carayolCMInclAdelic D _ eQ * (N₀ • y); let yOff := carayolCMInclAdelic D _ (1 - eQ) * (N₀ • y)
  have hsplitQ (z : carayolAdelicAlg D (cmCompositum F d)) : carayolCMInclAdelic D _ eQ * z = ∑ w ∈ WFin, carayolSingleAdd D d w (carayolEvalAtE D _ w z) := by
    refine carayolAdelicAlg_ext fun v ↦ ?_; rw [map_sum, map_mul, carayolEvalAtE_cmIncl, New.evalAt_apply]
    by_cases hv : v ∈ WFin
    · rw [Finset.sum_eq_single v (fun u _ huv ↦ carayolEvalAtE_singleAdd_ne huv.symm _) (fun h ↦ absurd hv h), carayolEvalAtE_singleAdd_same]; dsimp only [eQ]; rw [New.idem_of_mem (hWQ_fin.mem_toFinset.mp hv), map_one, one_mul]
    · dsimp only [eQ]; rw [New.idem_of_notMem (fun h ↦ hv (hWQ_fin.mem_toFinset.mpr h)), map_zero, zero_mul]; exact (Finset.sum_eq_zero fun u hu ↦ carayolEvalAtE_singleAdd_ne (ne_of_mem_of_not_mem hu hv).symm _).symm
  have hoff_mem (z : carayolAdelicAlg D (cmCompositum F d)) (hz : z ∈ carayolSelfDualAdelicLat 𝒪 d α Q b) : carayolCMInclAdelic D _ (1 - eQ) * z ∈ adelicCarayolOrder 𝒪 d := fun w ↦ by
    rw [map_mul, carayolEvalAtE_cmIncl, map_sub, map_one, New.evalAt_apply]; dsimp only [eQ]
    by_cases hw : w ∈ WQ
    · simp only [New.idem_of_mem hw, sub_self, map_zero, zero_mul, zero_mem]
    · have hw_neg : w ∉ carayolSplitNegHalf (F := F) d Q b := fun ⟨q, hq, hqw, _⟩ ↦ hw ⟨q, hq, hqw⟩
      have hzw := hz w; simp only [carayolSelfDualLocal, hw_neg, ↓reduceIte] at hzw; simpa only [New.idem_of_notMem hw, sub_zero, map_one, one_mul] using show _ ∈ localCarayolOrder 𝒪 d w from hzw
  have hsumR (s : Finset (New.FinPlace (cmCompositum F d))) (z) (g : _ → carayolAdelicAlg D (cmCompositum F d)) : carayolAdelicPairing α z (∑ u ∈ s, g u) = ∏ u ∈ s, carayolAdelicPairing α z (g u) := by
    classical
    exact Finset.induction_on s (by simp [carayolAdelicPairing_zero_right]) fun a s ha ih ↦ by rw [Finset.sum_insert ha, Finset.prod_insert ha, carayolAdelicPairing_add_right, ih]
  have hQ_pair : carayolAdelicPairing α xQ yQ = 1 := by
    dsimp only [xQ, yQ]; rw [hsplitQ x, hsplitQ (N₀ • y), carayolAdelicPairing_skew hα_herm, hsumR, inv_eq_one]
    refine Finset.prod_eq_one fun u hu ↦ ?_; rw [carayolAdelicPairing_skew hα_herm, inv_eq_one, hsumR]; refine Finset.prod_eq_one fun w _ ↦ ?_
    by_cases hwu : w = star u
    · subst hwu; rw [carayolAdelicPairing_skew hα_herm, inv_eq_one]
      have hny : carayolEvalAtE D (cmCompositum F d) (star u) (N₀ • y) ∈ carayolSelfDualLocal 𝒪 d α Q b (star u) := (nsmul_mem hy N₀) (star u)
      exact (carayolSelfDualLocal_selfDual_at_split 𝒪 d hα_herm hQ b hb (hWQ_fin.mem_toFinset.mp hu)
        (carayolEvalAtE D _ u x)).mp (hx u) (carayolEvalAtE D _ (star u) (N₀ • y)) hny
    · have h0 : carayolSingleAdd D d u (carayolEvalAtE D _ u x) * carayolDiagEmbE D _ (carayolSkewElem F D d) *
          carayolStarAdelic (carayolSingleAdd D d w (carayolEvalAtE D _ w (N₀ • y))) * carayolDiagEmbE D _ α.val = 0 := by
        refine carayolAdelicAlg_ext fun v ↦ ?_; rw [map_mul, map_mul, map_mul, map_zero, carayolStarAdelic_singleAdd]
        by_cases hvu : v = star w
        · subst hvu; rw [carayolEvalAtE_singleAdd_ne (fun h ↦ hwu (by rw [← h, star_star])), zero_mul, zero_mul, zero_mul]
        · rw [carayolEvalAtE_singleAdd_ne hvu, mul_zero, zero_mul]
      dsimp only [carayolAdelicPairing]; rw [h0]; simp
  have hOff_pair : carayolAdelicPairing α xOff yOff = 1 := by
    have hmem_M := hM _ ⟨⟨xOff, carayolCMInclAdelic D _ (1 - eQ) * y⟩, ⟨hoff_mem x hx, hoff_mem y hy⟩, rfl⟩
    have hmem_N₀ : (N₀ : New.𝔸f (cmCompositum F d)) * f (xOff, carayolCMInclAdelic D _ (1 - eQ) * y) ∈ New.Ô _ := by
      refine New.mem_Ô.mpr fun w ↦ ?_
      by_cases hw : w ∈ WQ
      · have hxOff_w : carayolEvalAtE D _ w xOff = 0 := by dsimp [xOff, eQ]; rw [map_mul, carayolEvalAtE_cmIncl, map_sub, map_one, New.evalAt_apply, New.idem_of_mem hw, sub_self, map_zero, zero_mul]
        have hre0 : New.evalAt w (xOff * carayolDiagEmbE D _ (carayolSkewElem F D d) * carayolStarAdelic (carayolCMInclAdelic D _ (1 - eQ) * y) * carayolDiagEmbE D _ α.val).re = 0 :=
          congrArg QuaternionAlgebra.re (by rw [map_mul, map_mul, map_mul, hxOff_w, zero_mul, zero_mul, zero_mul] :
            carayolEvalAtE D _ w (xOff * carayolDiagEmbE D _ (carayolSkewElem F D d) * carayolStarAdelic (carayolCMInclAdelic D _ (1 - eQ) * y) * carayolDiagEmbE D _ α.val) = 0)
        have hf0 : f (xOff, carayolCMInclAdelic D _ (1 - eQ) * y) w = 0 := by
          have htr (u : carayolAdelicAlg D (cmCompositum F d)) : quatTrd u = u.re + u.re := two_mul u.re; dsimp only [f]; change New.evalAt w (quatTrd _) = 0; rw [htr, map_add, hre0, add_zero]
        change Valued.v ((N₀ : New.𝔸f _) w * f (xOff, carayolCMInclAdelic D _ (1 - eQ) * y) w) ≤ 1; rw [hf0, mul_zero, map_zero]; exact zero_le_one
      · have hMw := New.mem_Ô.mp hmem_M w; change Valued.v ((M : New.𝔸f _) w * f (xOff, carayolCMInclAdelic D _ (1 - eQ) * y) w) ≤ 1 at hMw
        rwa [New.finAdele_natCast_apply, hM_eq, Nat.cast_mul, mul_assoc, map_mul, hvM_Q w (fun q hq hqw ↦ hw ⟨q, hq, hqw⟩), one_mul] at hMw
    have hsmul_f : f (xOff, yOff) = (N₀ : New.𝔸f _) * f (xOff, carayolCMInclAdelic D _ (1 - eQ) * y) := by
      let z := carayolCMInclAdelic D _ (1 - eQ) * y; have hstar_ns : carayolStarAdelic (N₀ • z) = N₀ • carayolStarAdelic z := by rcases z with ⟨_, _, _, _⟩; ext <;> simp [carayolStarAdelic]
      dsimp only [f]; rw [show yOff = N₀ • z by dsimp [yOff, z]; rw [mul_smul_comm], hstar_ns, mul_smul_comm, smul_mul_assoc, map_nsmul, nsmul_eq_mul]
    change New.ψf (cmCompositum F d) (f (xOff, yOff)) = 1; rw [hsmul_f]; exact New.ψf_eq_one_of_mem hmem_N₀
  have hcm0 (e₁ e₂ : New.𝔸f (cmCompositum F d)) (he : e₁ * star e₂ = 0) (u v : carayolAdelicAlg D (cmCompositum F d)) : carayolAdelicPairing α (carayolCMInclAdelic D _ e₁ * u) (carayolCMInclAdelic D _ e₂ * v) = 1 := by
    have h0 : carayolCMInclAdelic D _ e₁ * u * carayolDiagEmbE D _ (carayolSkewElem F D d) * carayolStarAdelic (carayolCMInclAdelic D _ e₂ * v) * carayolDiagEmbE D _ α.val = 0 := by
      refine carayolAdelicAlg_ext fun w ↦ ?_; simp only [carayolStarAdelic_mul (cmCompositum_star_algebraMap F d), carayolStarAdelic_cmIncl, map_zero, map_mul, carayolEvalAtE_cmIncl]
      rcases mul_eq_zero.mp (by rw [← map_mul, he, map_zero] : New.evalAt w e₁ * New.evalAt w (star e₂) = 0) with hw | hw <;> simp only [hw, map_zero, zero_mul, mul_zero]
    simp [carayolAdelicPairing, h0]
  have hx_split : xQ + xOff = x := by dsimp [xQ, xOff]; rw [← add_mul, ← map_add, add_sub_cancel, map_one, one_mul]
  have hy_split : yQ + yOff = N₀ • y := by dsimp [yQ, yOff]; rw [← add_mul, ← map_add, add_sub_cancel, map_one, one_mul]
  rw [← hx_split, ← hy_split, carayolAdelicPairing_add_left hα_herm, carayolAdelicPairing_add_right, carayolAdelicPairing_add_right, hQ_pair,
    hcm0 _ _ (by rw [star_sub, star_one, heQ_star, mul_sub, mul_one, New.idem_mul_self, sub_self]),
    hcm0 _ _ (by rw [heQ_star, sub_mul, one_mul, New.idem_mul_self, sub_self]), hOff_pair, one_mul, mul_one]

/-- Existence of a positive `Q`-coprime scale `N₀` making `N₀ · carayolAdelicPairing α` trivial on
`carayolSelfDualAdelicLat` and giving a finite dual quotient `carayolBaseDualQuot` of order coprime
to every `q ∈ Q` (in particular odd when `2 ∈ Q`). -/
theorem exists_carayolSelfDual_scale_and_coprime_dual {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {α : (carayolAlg D (cmCompositum F d))ˣ} (hα_herm : carayolStar α.val = α.val)
    {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ New.chiK d q = 1) (b : ℕ → ℤ)
    (hb : ∀ q ∈ Q, ((q : 𝓞 (cmCompositum F d)) ∣ (carayolHalfInt F d - (b q : 𝓞 _)) *
      (star (carayolHalfInt F d) - (b q : 𝓞 _))) ∧
      IsCoprime (carayolHalfInt F d - (b q : 𝓞 _)) (star (carayolHalfInt F d) - (b q : 𝓞 _))) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ (∀ q ∈ Q, ¬ q ∣ N₀) ∧
      (∀ x ∈ carayolSelfDualAdelicLat 𝒪 d α Q b, ∀ y ∈ carayolSelfDualAdelicLat 𝒪 d α Q b,
        carayolAdelicPairing α x (N₀ • y) = 1) ∧
      carayolSelfDualFrameLat 𝒪 d α Q b 1 ≤ carayolBaseDualLat 𝒪 d α Q b N₀ ∧
      Finite (carayolBaseDualQuot 𝒪 d α Q b N₀) ∧
      ∀ q ∈ Q, ¬ q ∣ Nat.card (carayolBaseDualQuot 𝒪 d α Q b N₀) := by
  obtain ⟨N₀, hN₀_pos, hndvd, hpair⟩ := exists_Q_coprime_scale 𝒪 d hα_herm hQ b hb
  have hle : carayolSelfDualFrameLat 𝒪 d α Q b 1 ≤ carayolBaseDualLat 𝒪 d α Q b N₀ := fun y hy a ha ↦ by
    have h1 := hpair _ (by simpa [carayolSelfDualFrameLat] using ha) _ (by simpa [carayolSelfDualFrameLat] using hy)
    simp only [← map_nsmul, carayolAdelicPairing_diagEmbE, Real.fourierChar_eq_one_iff] at h1; obtain ⟨m, hm⟩ := h1
    have hform : carayolForm α (carayolTwistSkew F D d α) a (N₀ • y) = (N₀ : ℚ) * carayolForm α (carayolTwistSkew F D d α) a y := by
      change (carayolFormBilin (F := F) d α a) (N₀ • y) = _; rw [map_nsmul, nsmul_eq_mul]; rfl
    refine ⟨m, Rat.cast_injective (α := ℝ) ?_⟩; rw [← hform]; simpa using hm
  have hfin := carayolBaseDualQuot_finite 𝒪 d hα_herm Q b hN₀_pos
  refine ⟨N₀, hN₀_pos, hndvd, hpair, hle, hfin, fun q hq hqdvd ↦ ?_⟩
  classical
  let Λ := carayolSelfDualFrameLat 𝒪 d α Q b 1; let : Fintype (carayolBaseDualQuot 𝒪 d α Q b N₀) := Fintype.ofFinite _
  have hqp : q.Prime := (hQ q hq).1; have : Fact q.Prime := ⟨hqp⟩; rw [Nat.card_eq_fintype_card] at hqdvd
  obtain ⟨x₀, hx₀⟩ := exists_prime_addOrderOf_dvd_card q hqdvd; have hx₀_ne : x₀ ≠ 0 := fun h ↦ by simp [h] at hx₀; exact hqp.ne_one hx₀.symm
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x₀; have hy_not : y.1 ∉ Λ := fun hyΛ ↦ hx₀_ne ((QuotientAddGroup.eq_zero_iff _).mpr hyΛ)
  have hqy : (q : ℤ) • y.1 ∈ Λ := by simpa using (QuotientAddGroup.eq_zero_iff _).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mp hx₀.dvd)
  refine hy_not fun w ↦ ?_
  change carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D _ y.1 * 1) ∈ carayolSelfDualLocal 𝒪 d α Q b w
  rw [mul_one]; let yw := carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D _ y.1)
  have hqy_w : (q : ℤ) • yw ∈ carayolSelfDualLocal 𝒪 d α Q b w := by simpa [yw, map_zsmul, carayolSelfDualFrameLat] using hqy w
  by_cases hwq : (q : 𝓞 (cmCompositum F d)) ∈ w.asIdeal
  · refine (carayolSelfDualLocal_selfDual_at_split 𝒪 d hα_herm hQ b hb ⟨q, hq, hwq⟩ yw).mpr fun xw hxw ↦ ?_
    let z := carayolSingleAdd D d (star w) xw
    have hz_mem : z ∈ carayolSelfDualAdelicLat 𝒪 d α Q b := fun v ↦ by
      by_cases hv : v = star w
      · subst hv; simpa [z, carayolEvalAtE_singleAdd_same] using hxw
      · simp [z, carayolEvalAtE_singleAdd_ne hv]
    have hpair_eq : carayolAdelicPairing α z (carayolDiagEmbE D _ y.1) = carayolAdelicPairing α z (carayolSingleAdd D d w yw) := by
      change New.ψf (cmCompositum F d) (quatTrd _) = New.ψf (cmCompositum F d) (quatTrd _)
      congr 2; refine carayolAdelicAlg_ext fun v ↦ ?_; rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
      by_cases hv : v = star w
      · subst hv; congr 1; congr 1; rw [carayolStarAdelic_diagEmbE, carayolStarAdelic_singleAdd, carayolEvalAtE_singleAdd_same]
        have hloc (c : cmCompositum F d) : New.conjLoc (rfl : star w = star w) (New.evalAt w (algebraMap _ (New.𝔸f _) c)) = New.evalAt (star w) (algebraMap _ (New.𝔸f _) (star c)) :=
          New.locMap_algebraMap (starRingEnd (cmCompositum F d)) (star_eq_iff_star_eq.mp rfl) c
        let evs := (New.evalAt (star w)).comp (algebraMap (cmCompositum F d) (New.𝔸f _))
        refine QuaternionAlgebra.ext (hloc y.1.re).symm ?_ ?_ ?_ <;> exact ((congrArg Neg.neg (hloc _)).trans (map_neg evs _).symm).symm
      · dsimp only [z]; simp only [carayolEvalAtE_singleAdd_ne hv, zero_mul]
    let U : Set (carayolAdelicAlg D (cmCompositum F d)) := (carayolSelfDualAdelicLat 𝒪 d α Q b : Set _) ∩ ((fun u ↦ quatTrd (u * carayolDiagEmbE D _ (carayolSkewElem F D d) *
        carayolStarAdelic (carayolDiagEmbE D _ y.1) * carayolDiagEmbE D _ α.val)) ⁻¹' (New.Ô (cmCompositum F d) : Set (New.𝔸f (cmCompositum F d))))
    have hU_open : IsOpen U := (isOpen_and_commensurable_carayolSelfDual 𝒪 d α Q b 1).1.inter (New.isOpen_Ô.preimage ((continuous_carayolPairingArg (F := F) α).comp (continuous_id.prodMk continuous_const)))
    obtain ⟨a, ha_sub⟩ := exists_diagEmbE_sub_mem_open hU_open ⟨zero_mem _, by simp⟩ z
    have ha_lat : a ∈ Λ := by simpa [Λ, carayolSelfDualFrameLat, sub_add_cancel] using (carayolSelfDualAdelicLat 𝒪 d α Q b).add_mem ha_sub.1 hz_mem
    have ha_pair : carayolAdelicPairing α (carayolDiagEmbE D _ a) (carayolDiagEmbE D _ y.1) = carayolAdelicPairing α z (carayolDiagEmbE D _ y.1) := by
      rw [show carayolDiagEmbE D _ a = (carayolDiagEmbE D _ a - z) + z from (sub_add_cancel _ _).symm, carayolAdelicPairing_add_left hα_herm,
        show carayolAdelicPairing α (carayolDiagEmbE D _ a - z) (carayolDiagEmbE D _ y.1) = 1 from New.ψf_eq_one_of_mem ha_sub.2, one_mul]
    let ζ := carayolAdelicPairing α z (carayolSingleAdd D d w yw)
    have hζ_N₀ : ζ ^ N₀ = 1 := by
      obtain ⟨m, hm⟩ := y.2 a ha_lat; have hζ_eq : ζ = Real.fourierChar (carayolForm α (carayolTwistSkew F D d α) a y.1) := by dsimp only [ζ]; rw [← hpair_eq, ← ha_pair, carayolAdelicPairing_diagEmbE]
      rw [hζ_eq, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← Rat.cast_natCast, ← Rat.cast_mul, hm, Rat.cast_intCast, Real.fourierChar_eq_one_iff]; exact ⟨m, rfl⟩
    have hζ_q : ζ ^ q = 1 := by
      rw [← carayolAdelicPairing_nsmul_right α z _ q, show q • carayolSingleAdd D d w yw = carayolSingleAdd D d w ((q : ℤ) • yw) from by rw [natCast_zsmul]; exact ((carayolSingleAddHom D d w).map_nsmul q yw).symm]
      exact (carayolSelfDualLocal_selfDual_at_split 𝒪 d hα_herm hQ b hb ⟨q, hq, hwq⟩ _).mp hqy_w _ hxw
    have hord1 : orderOf ζ ∣ Nat.gcd q N₀ := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hζ_q) (orderOf_dvd_iff_pow_eq_one.mpr hζ_N₀)
    rw [hqp.coprime_iff_not_dvd.mpr (hndvd q hq)] at hord1; exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord1)
  · have hinv_loc (v : New.FinPlace (cmCompositum F d)) (hvq : (q : 𝓞 _) ∉ v.asIdeal) : ∃ c : New.LocInt v, (c : New.LocField v) * (q : New.LocField v) = 1 := by
      have hv1 : Valued.v (q : New.LocField v) = 1 := by simpa using New.v_algebraMap_eq_one (w := v) (x := (q : 𝓞 (cmCompositum F d))) hvq
      exact ⟨⟨(q : New.LocField v)⁻¹, by rw [New.mem_LocInt, map_inv₀, hv1, inv_one]⟩, inv_mul_cancel₀ fun h0 ↦ by simp [h0] at hv1⟩
    have hsm_cancel (v : New.FinPlace (cmCompositum F d)) (c : New.LocField v) (hc : c * (q : New.LocField v) = 1) (z : carayolLocalAlg D (cmCompositum F d) v) :
        algebraMap (New.LocField v) (carayolLocalAlg D _ v) c * ((q : ℤ) • z) = z := by
      rw [← Algebra.smul_def, natCast_zsmul, ← Nat.cast_smul_eq_nsmul (New.LocField v), smul_smul, hc, one_smul]
    by_cases hw_s : w ∈ carayolSplitNegHalf (F := F) d Q b
    · simp only [carayolSelfDualLocal, hw_s, ↓reduceIte] at hqy_w ⊢; intro x hx; obtain ⟨c, hc⟩ := hinv_loc (star w) (by rw [New.mem_star_place, star_natCast]; exact hwq)
      let x' := algebraMap (New.LocField (star w)) (carayolLocalAlg D _ (star w)) (c : New.LocField (star w)) * x
      have hx' : x' ∈ localCarayolOrder 𝒪 d (star w) := (localCarayolOrder 𝒪 d (star w)).mul_mem (Subring.subset_closure (Or.inl ⟨c, rfl⟩)) hx
      have hqx' : (q : ℤ) • x' = x := by dsimp only [x']; rw [← mul_smul_comm]; exact hsm_cancel (star w) c hc x
      rw [← hqx', natCast_zsmul, show carayolSingleAdd D d (star w) (q • x') = q • carayolSingleAdd D d (star w) x' from (carayolSingleAddHom D d (star w)).map_nsmul q x',
        carayolAdelicPairing_skew hα_herm, carayolAdelicPairing_nsmul_right, ← inv_pow, ← carayolAdelicPairing_skew hα_herm, ← carayolAdelicPairing_nsmul_right,
        show q • carayolSingleAdd D d w yw = carayolSingleAdd D d w ((q : ℤ) • yw) from by rw [natCast_zsmul]; exact ((carayolSingleAddHom D d w).map_nsmul q yw).symm]
      exact hqy_w x' hx'
    · simp only [carayolSelfDualLocal, hw_s, ↓reduceIte] at hqy_w ⊢; obtain ⟨c, hc⟩ := hinv_loc w hwq
      have h := (localCarayolOrder 𝒪 d w).mul_mem (Subring.subset_closure (Or.inl ⟨c, rfl⟩)) hqy_w; dsimp only [Function.comp_def] at h
      rwa [hsm_cancel w (algebraMap (New.LocInt w) (New.LocField w) c) hc yw] at h

end Lib.HilbertGalois.Carayol