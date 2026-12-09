module

public import Lib.AlgebraicGeometry.Degeneration.PeriodLatticeRank
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Full-Rank Period Lattices and Surjectivity of Tate Uniformization

Completes the period-lattice and surjectivity theory building on `PeriodLatticeCompact` and
`PeriodLatticeRank`:
1. `exists_periodLattice_basis_of_discrete_of_finite_quotient`: under discreteness of `u.ker` and
   a finite-quotient condition over a discrete-valuation subfield `E ⊆ K`, `u.ker` is free abelian
   of rank `g` with `ℝ`-linearly independent `logNorm`, and `[u.ker : map_E '' Y_E] < ∞`.
2. `mulEquiv_fin_int_of_periodLattice`: any such `ℤ`-basis of `Y` yields
   `Y ≃* Multiplicative (Fin g → ℤ)`.
3. `surjective_of_torsion_card_and_compact_tower`: surjectivity of `u : (Fin g → Kˣ) →* A` in
   characteristic zero from `u.ker ≃* Multiplicative (Fin g → ℤ)`, torsion cardinality
   `#A[m] = m ^ (2 * g)`, and `∀ a : A, ∃ N > 0, a ^ N ∈ Set.range u`.
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration

open Metric Module Submodule

section PeriodLatticeBasis

private def logN {K : Type*} [NormedField K] {g : ℕ} (y : Fin g → Kˣ) (i : Fin g) : ℝ :=
  -Real.log ‖(y i : K)‖

private lemma logN_mul {K : Type*} [NormedField K] {g : ℕ} (x y : Fin g → Kˣ) :
    logN (x * y) = logN x + logN y := by
  ext i; simp only [logN, Pi.mul_apply, Units.val_mul, norm_mul, Pi.add_apply]
  rw [Real.log_mul (norm_ne_zero_iff.mpr (x i).ne_zero) (norm_ne_zero_iff.mpr (y i).ne_zero)]; ring

private lemma logN_zpow {K : Type*} [NormedField K] {g : ℕ} (x : Fin g → Kˣ) (k : ℤ) :
    logN (x ^ k) = (k : ℝ) • logN x := by
  ext i; simp only [logN, Pi.pow_apply, Units.val_zpow_eq_zpow_val, norm_zpow, Real.log_zpow,
    Pi.smul_apply, smul_eq_mul]; ring

private lemma logN_prod {K : Type*} [NormedField K] {g : ℕ} (f : Fin g → (Fin g → Kˣ)) :
    logN (∏ j, f j) = ∑ j, logN (f j) := by
  classical
  have h : ∀ s : Finset (Fin g), logN (∏ j ∈ s, f j) = ∑ j ∈ s, logN (f j) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => ext i; simp [logN]
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, logN_mul, ih]
  exact h Finset.univ

/-- Under the hypotheses of `exists_rank_g_basis_of_finite_quotient` plus discreteness of `u.ker`,
`u.ker` itself is a free abelian group of rank `g` with `ℝ`-linearly independent `logNorm` and
`[u.ker : map_E '' Y_E] < ∞`. -/
theorem exists_periodLattice_basis_of_discrete_of_finite_quotient {E K A : Type*}
    [NontriviallyNormedField E] [NormedField K] [CommGroup A] {g : ℕ} (ι : E →+* K)
    (hι : ∀ e : E, ‖ι e‖ = ‖e‖) (u : (Fin g → Kˣ) →* A) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hc : ∀ x : Eˣ, ∃ k : ℤ, ‖(x : E)‖ = c ^ k)
    (h_fin : Finite ((Fin g → Eˣ) ⧸ (unitTorusSubgroup E g ⊔ u.ker.comap (torusMap ι g))))
    (h_discr : ∃ δ' ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ u.ker, y ∈ torusPolyannulus K g δ' → y = 1) :
    (∃ b : Fin g → u.ker,
      LinearIndependent ℝ (fun j i ↦ -Real.log ‖((b j).1 i : K)‖) ∧
      Subgroup.closure (Set.range fun j ↦ (b j).1) = u.ker) ∧
    Finite (u.ker ⧸ ((u.ker.comap (torusMap ι g)).map (torusMap ι g)).subgroupOf u.ker) := by
  by_cases hg : g = 0
  · subst hg
    have : Subsingleton u.ker := ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    have : Subsingleton (u.ker ⧸ ((u.ker.comap (torusMap ι 0)).map (torusMap ι 0)).subgroupOf u.ker) :=
      ⟨fun a b ↦ by obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a; obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b; rw [Subsingleton.elim x y]⟩
    refine ⟨⟨Fin.elim0, linearIndependent_empty_type, ?_⟩, Finite.of_subsingleton⟩
    ext y; simp [Subsingleton.elim y 1]
  have : Nonempty (Fin g) := ⟨⟨0, Nat.pos_of_ne_zero hg⟩⟩
  obtain ⟨h_inj, η, _, hη⟩ := discrete_logNorm_ker u h_discr
  obtain ⟨_, _, bE, hbE_lin, hbE_span⟩ :=
    exists_rank_g_basis_of_finite_quotient ι hι u hc0 hc1 hc h_fin h_inj
  have hinj_log : Function.Injective (fun y : u.ker ↦ logN y.1) := fun y₁ y₂ heq ↦ by
    have hdiff : logN (y₁.1 * y₂.1⁻¹) = 0 := by
      have h2 := logN_mul (y₁.1 * y₂.1⁻¹) y₂.1
      rw [inv_mul_cancel_right, show logN y₁.1 = logN y₂.1 from heq] at h2
      exact add_right_cancel (b := logN y₂.1) (by rw [← h2, zero_add])
    have h1 : y₁.1 * y₂.1⁻¹ = 1 := h_inj _ (u.ker.mul_mem y₁.2 (u.ker.inv_mem y₂.2)) fun i ↦ by
      have h0 := congr_fun hdiff i; simp only [logN, Pi.zero_apply, neg_eq_zero] at h0
      rcases Real.log_eq_zero.mp h0 with h | h | h
      · exact absurd h (norm_pos_iff.mpr ((y₁.1 * y₂.1⁻¹) i).ne_zero).ne'
      · exact h
      · exact absurd h (by linarith [norm_nonneg (((y₁.1 * y₂.1⁻¹) i : K))])
    exact Subtype.ext (mul_inv_eq_one.mp h1)
  let b₀ : Fin g → u.ker := fun j ↦ ⟨torusMap ι g (bE j).1, (bE j).2⟩
  have hb₀_lin : LinearIndependent ℝ (fun j ↦ logN (b₀ j).1) := by
    convert hbE_lin using 2; ext i; simp [logN, b₀, torusMap, hι]
  let B : Basis (Fin g) ℝ (Fin g → ℝ) :=
    basisOfTopLeSpanOfCardEqFinrank (fun j ↦ logN (b₀ j).1)
      (le_top.trans_eq (hb₀_lin.span_eq_top_of_card_eq_finrank (by simp)).symm) (by simp)
  let Y₀ : Subgroup u.ker := ((u.ker.comap (torusMap ι g)).map (torusMap ι g)).subgroupOf u.ker
  let M : ℝ := ∑ j : Fin g, ‖B j‖
  let F : Set u.ker := {y | ∀ i, |logN y.1 i| ≤ M}
  have hF_fin : F.Finite := by
    obtain ⟨S, hS_fin, hS_cov⟩ := Metric.totallyBounded_iff.mp
      (isCompact_univ_pi fun _ : Fin g ↦ isCompact_Icc (a := -M) (b := M)).totallyBounded (η / 2) (by positivity)
    choose p hpS hp_ball using fun y : F ↦ Set.mem_iUnion₂.mp (hS_cov (fun i _ ↦ abs_le.mp (y.2 i)))
    have : Finite S := hS_fin
    refine Set.finite_coe_iff.mp (Finite.of_injective (fun y : F ↦ (⟨p y, hpS y⟩ : S)) fun y₁ y₂ hpeq ↦ ?_)
    have hp_eq : p y₁ = p y₂ := congr_arg Subtype.val hpeq
    have hdist : dist (logN y₁.1.1) (logN y₂.1.1) < η := calc
      dist (logN y₁.1.1) (logN y₂.1.1) ≤ dist (logN y₁.1.1) (p y₂) + dist (p y₂) (logN y₂.1.1) := dist_triangle _ _ _
      _ < η / 2 + η / 2 := add_lt_add (hp_eq ▸ hp_ball y₁) (by rw [dist_comm]; exact hp_ball y₂)
      _ = η := add_halves η
    by_contra hne
    obtain ⟨i, hi⟩ := hη _ (u.ker.mul_mem y₁.1.2 (u.ker.inv_mem y₂.1.2))
      (fun h1 ↦ hne (Subtype.ext (Subtype.ext (mul_inv_eq_one.mp h1))))
    have hsub : logN (y₁.1.1 * y₂.1.1⁻¹) = logN y₁.1.1 - logN y₂.1.1 := by
      rw [logN_mul, show logN y₂.1.1⁻¹ = -logN y₂.1.1 by ext k; simp [logN], sub_eq_add_neg]
    exact absurd hi (not_le_of_gt (by
      change |logN (y₁.1.1 * y₂.1.1⁻¹) i| < η; rw [hsub, Pi.sub_apply, ← Real.dist_eq]
      exact (dist_le_pi_dist _ _ i).trans_lt hdist))
  have hfin_quot : Finite (u.ker ⧸ Y₀) := by
    have : Finite F := hF_fin
    refine Finite.of_surjective (fun y : F ↦ QuotientGroup.mk (s := Y₀) y.1) fun q ↦ ?_
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    let k : Fin g → ℤ := fun j ↦ Int.floor (B.repr (logN y.1) j)
    let y' : u.ker := y * (∏ j : Fin g, b₀ j ^ (-k j))
    have hprod_coe : ((∏ j : Fin g, b₀ j ^ (-k j) : u.ker) : Fin g → Kˣ) = ∏ j : Fin g, (b₀ j).1 ^ (-k j) := by
      simp
    have hy'F : y' ∈ F := fun i ↦ by
      have hcoord : logN y'.1 = ∑ j : Fin g, (B.repr (logN y.1) j - (k j : ℝ)) • B j := by
        simp only [y', Subgroup.coe_mul, hprod_coe, logN_mul, logN_prod, logN_zpow,
          Int.cast_neg, neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
        conv_lhs => rw [← B.sum_repr (logN y.1)]
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by simp [B, sub_smul]
      rw [hcoord, Finset.sum_apply]
      calc |∑ j : Fin g, ((B.repr (logN y.1) j - (k j : ℝ)) • B j) i|
          ≤ ∑ j : Fin g, |(B.repr (logN y.1) j - (k j : ℝ)) * B j i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin g, 1 * ‖B j‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; refine mul_le_mul ?_ ((norm_le_pi_norm (B j) i).trans_eq rfl) (abs_nonneg _) zero_le_one
            dsimp only [k]; exact abs_le.mpr ⟨by linarith [Int.floor_le (B.repr (logN y.1) j)],
              by linarith [Int.lt_floor_add_one (B.repr (logN y.1) j)]⟩
        _ = M := by simp [M]
    refine ⟨⟨y', hy'F⟩, ?_⟩
    rw [QuotientGroup.eq]
    refine ⟨∏ j : Fin g, (bE j).1 ^ (k j),
      (u.ker.comap (torusMap ι g)).prod_mem fun j _ ↦ (u.ker.comap (torusMap ι g)).zpow_mem (bE j).2 _, ?_⟩
    have hcoe : ((⟨y', hy'F⟩ : F).1⁻¹ * y : u.ker).1 = torusMap ι g (∏ j : Fin g, (bE j).1 ^ k j) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, y', hprod_coe, mul_inv_rev, mul_assoc, b₀, map_prod, map_zpow]
      have hpi : (∏ j : Fin g, torusMap ι g (bE j).1 ^ (-k j))⁻¹ = ∏ j : Fin g, torusMap ι g (bE j).1 ^ k j := by
        simp [Finset.prod_inv_distrib, zpow_neg]
      rw [hpi, inv_mul_cancel, mul_one]
    exact hcoe.symm
  let d : ℕ := Nat.card (u.ker ⧸ Y₀)
  have hd_pos : 0 < d := Nat.card_pos
  have hd_int : ∀ y : u.ker, ∃ c : Fin g → ℤ, ∀ j, (d : ℝ) * B.repr (logN y.1) j = c j := fun y ↦ by
    obtain ⟨z, hz, hzy⟩ := show y ^ d ∈ Y₀ by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← orderOf_dvd_iff_pow_eq_one]
      exact orderOf_dvd_natCard _
    obtain ⟨c, hc_prod⟩ := mem_closure_range_iff_prod_zpow (fun j ↦ (bE j).1) (hbE_span.symm ▸ hz)
    refine ⟨c, fun j ↦ ?_⟩
    have h1 : logN (y.1 ^ d) = ∑ k : Fin g, (c k : ℝ) • B k := by
      have hzy' : y.1 ^ d = ∏ k : Fin g, (b₀ k).1 ^ c k := by
        change (torusMap ι g) z = y.1 ^ d at hzy
        rw [← hzy, ← hc_prod]; simp [b₀, map_prod, map_zpow]
      rw [hzy', logN_prod]; exact Finset.sum_congr rfl fun k _ ↦ by rw [logN_zpow]; simp [B]
    have h2 : logN (y.1 ^ d) = (d : ℝ) • logN y.1 := by simpa using logN_zpow y.1 (d : ℤ)
    have h3 := congr_arg (fun v ↦ B.repr v j) (h2.symm.trans h1)
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_sum, Basis.repr_self,
      Finsupp.smul_single] at h3
    simpa [Finsupp.single_apply] using h3
  let ψ : u.ker →* Multiplicative (Fin g → ℤ) :=
    { toFun := fun y ↦ Multiplicative.ofAdd (fun j ↦ Int.floor ((d : ℝ) * B.repr (logN y.1) j))
      map_one' := by
        have hlog1 : logN (1 : Fin g → Kˣ) = 0 := by ext i; simp [logN]
        apply Multiplicative.toAdd.injective; ext j; simp [hlog1]
      map_mul' := fun y₁ y₂ ↦ by
        obtain ⟨c₁, hc₁⟩ := hd_int y₁; obtain ⟨c₂, hc₂⟩ := hd_int y₂
        rw [← ofAdd_add]; congr 1; ext j
        simp only [Subgroup.coe_mul, logN_mul, map_add, Finsupp.coe_add, Pi.add_apply, mul_add,
          hc₁ j, hc₂ j, ← Int.cast_add, Int.floor_intCast] }
  have hψ_spec : ∀ y : u.ker, ∀ j, (Multiplicative.toAdd (ψ y) j : ℝ) = (d : ℝ) * B.repr (logN y.1) j :=
    fun y j ↦ by obtain ⟨c, hc⟩ := hd_int y; change (Int.floor _ : ℝ) = _; rw [hc j, Int.floor_intCast]
  have hψ_inj : Function.Injective ψ := fun y₁ y₂ heq ↦ hinj_log <| B.repr.injective <| Finsupp.ext fun j ↦
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd_pos.ne') (by rw [← hψ_spec y₁ j, ← hψ_spec y₂ j, heq])
  let N : Submodule ℤ (Fin g → ℤ) :=
    { carrier := {z | ∃ y : u.ker, Multiplicative.toAdd (ψ y) = z}, zero_mem' := ⟨1, by simp⟩
      add_mem' := by rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ * y₂, by simp⟩
      smul_mem' := by rintro k _ ⟨y, rfl⟩; exact ⟨y ^ k, by simp⟩ }
  have hfin_N : Finite ((Fin g → ℤ) ⧸ N) := by
    refine finite_quotient_of_smul_mem N (Int.natCast_ne_zero.mpr hd_pos.ne') fun m ↦
      ⟨∏ j : Fin g, b₀ j ^ m j, funext fun j ↦ Int.cast_injective (α := ℝ) ?_⟩
    rw [hψ_spec, Int.cast_mul, Int.cast_natCast]; congr 1
    have hprod_coe : ((∏ j : Fin g, b₀ j ^ m j : u.ker) : Fin g → Kˣ) = ∏ j : Fin g, (b₀ j).1 ^ m j := by simp
    have hB_self : ∀ x : Fin g, B.repr (logN (b₀ x).1) = Finsupp.single x 1 := fun x ↦ by
      have : logN (b₀ x).1 = B x := by simp [B]
      rw [this, B.repr_self]
    rw [hprod_coe, logN_prod]
    simp [logN_zpow, map_sum, map_smul, hB_self, Finsupp.single_apply]
  obtain ⟨bN, hbN_lin⟩ := valInt_of_fin_index_submodule N hfin_N
  choose b hb_val using fun j : Fin g ↦ (bN j).2
  refine ⟨⟨b, ?_, ?_⟩, hfin_quot⟩
  · refine linearIndependent_iff'.mpr fun s f hf j hj ↦ linearIndependent_iff'.mp hbN_lin s f ?_ j hj
    ext k
    change ∑ i ∈ s, f i • logN (b i).1 = 0 at hf
    have hsum : ∑ i ∈ s, f i * B.repr (logN (b i).1) k = 0 := by
      simpa [map_sum, map_smul, smul_eq_mul] using congr_arg (fun v ↦ B.repr v k) hf
    calc (∑ i ∈ s, f i • fun k ↦ ((bN i : Fin g → ℤ) k : ℝ)) k
        = ∑ i ∈ s, f i * ((d : ℝ) * B.repr (logN (b i).1) k) := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← hb_val i, hψ_spec (b i) k]
      _ = (d : ℝ) * ∑ i ∈ s, f i * B.repr (logN (b i).1) k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by rw [hsum, mul_zero]
  · refine le_antisymm ((Subgroup.closure_le (K := u.ker)).mpr fun _ ⟨j, hj⟩ ↦ hj ▸ (b j).2) fun y hy ↦ ?_
    have hyN : Multiplicative.toAdd (ψ ⟨y, hy⟩) ∈ N := ⟨⟨y, hy⟩, rfl⟩
    let w : u.ker := ∏ j : Fin g, b j ^ (bN.repr ⟨_, hyN⟩ j)
    have hψw : ψ w = ψ ⟨y, hy⟩ := Multiplicative.toAdd.injective (by
      simp only [w, map_prod, map_zpow, toAdd_prod, toAdd_zpow, hb_val]
      have hsum : ∑ j, bN.repr ⟨_, hyN⟩ j • (bN j : Fin g → ℤ) = Multiplicative.toAdd (ψ ⟨y, hy⟩) := by
        have h := congr_arg Subtype.val (bN.sum_repr ⟨_, hyN⟩)
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h
      exact hsum)
    have hyw : y = w.1 := (congr_arg (Subtype.val : u.ker → Fin g → Kˣ) (hψ_inj hψw)).symm
    have hw_coe : w.1 = ∏ j : Fin g, (b j).1 ^ (bN.repr ⟨_, hyN⟩ j) := by simp [w]
    rw [hyw, hw_coe]
    exact Subgroup.prod_mem _ fun j _ ↦ Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self j)) _

/-- Any `ℤ`-basis of `Y ≤ (Kˣ)^g` whose `logNorm` is `ℝ`-linearly independent gives an
isomorphism `Y ≃* Multiplicative (Fin g → ℤ)`. -/
theorem mulEquiv_fin_int_of_periodLattice {K : Type*} [NormedField K] {g : ℕ}
    {Y : Subgroup (Fin g → Kˣ)} (b : Fin g → Y)
    (hlin : LinearIndependent ℝ (fun j i ↦ -Real.log ‖((b j).1 i : K)‖))
    (hspan : Subgroup.closure (Set.range fun j ↦ (b j).1) = Y) :
    Nonempty (Y ≃* Multiplicative (Fin g → ℤ)) := by
  let φ : Multiplicative (Fin g → ℤ) →* Y :=
    { toFun := fun c ↦ ∏ j : Fin g, b j ^ (Multiplicative.toAdd c j)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib] }
  have hinj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun c hc ↦ by
    have h1 : (∏ j : Fin g, (b j).1 ^ (Multiplicative.toAdd c j)) = 1 := by simpa [φ] using congr_arg Subtype.val hc
    have hlog : ∑ j : Fin g, (Multiplicative.toAdd c j : ℝ) • logN (b j).1 = 0 := by
      have hprod_log := logN_prod (fun j ↦ (b j).1 ^ (Multiplicative.toAdd c j))
      rw [h1, show logN (1 : Fin g → Kˣ) = 0 by ext i; simp [logN]] at hprod_log
      calc ∑ j : Fin g, (Multiplicative.toAdd c j : ℝ) • logN (b j).1
          = ∑ j : Fin g, logN ((b j).1 ^ Multiplicative.toAdd c j) := Finset.sum_congr rfl fun j _ ↦ (logN_zpow _ _).symm
        _ = 0 := hprod_log.symm
    have hc0 := linearIndependent_iff'.mp hlin Finset.univ (fun j ↦ (Multiplicative.toAdd c j : ℝ)) hlog
    have hc0' : Multiplicative.toAdd c = 0 :=
      funext fun j ↦ Int.cast_injective ((hc0 j (Finset.mem_univ j)).trans Int.cast_zero.symm)
    exact Multiplicative.toAdd.injective (hc0'.trans toAdd_one.symm)
  have hsurj : Function.Surjective φ := fun ⟨y, hy⟩ ↦ by
    obtain ⟨c, hc⟩ := mem_closure_range_iff_prod_zpow (fun j ↦ (b j).1) (hspan.symm ▸ hy)
    exact ⟨Multiplicative.ofAdd c, Subtype.ext (by simpa [φ] using hc)⟩
  exact ⟨(MulEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩

end PeriodLatticeBasis

section Surjectivity

private def powKernelSubgroup (G : Type*) [CommGroup G] (m : ℕ) : Subgroup G where
  carrier := {g | g ^ m = 1}
  one_mem' := one_pow m
  mul_mem' {a b} ha hb := show (a * b) ^ m = 1 by
    change a ^ m = 1 at ha; change b ^ m = 1 at hb; rw [mul_pow, ha, hb, mul_one]
  inv_mem' {a} ha := show a⁻¹ ^ m = 1 by change a ^ m = 1 at ha; rw [inv_pow, ha, inv_one]

private lemma natCard_units_pow_eq_one {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {m : ℕ} (hm : 0 < m) : Nat.card {x : Kˣ // x ^ m = 1} = m := by
  let f : Polynomial K := Polynomial.X ^ m - 1
  have hsep : f.Separable := Polynomial.separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr hm.ne') one_ne_zero
  have hcard : Fintype.card (f.rootSet K) = m := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits_domain f)]
    unfold f; rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  let e : {x : Kˣ // x ^ m = 1} ≃ f.rootSet K :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨(x : K), (Polynomial.mem_rootSet_of_ne hsep.ne_zero).mpr (by
        simp [f, ← Units.val_pow_eq_pow_val, hx])⟩
      invFun := fun ⟨r, hr⟩ ↦ by
        have hrm : r ^ m = 1 := by
          simpa [f, sub_eq_zero] using (Polynomial.mem_rootSet_of_ne hsep.ne_zero).mp hr
        have hr0 : r ≠ 0 := by rintro rfl; rw [zero_pow hm.ne'] at hrm; exact zero_ne_one hrm
        exact ⟨Units.mk0 r hr0, Units.ext (by simpa using hrm)⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Units.ext rfl)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, hcard]

/-- Surjectivity of `u : (Fin g → Kˣ) →* A` from `u.ker ≃* Multiplicative (Fin g → ℤ)`,
`m`-torsion cardinality `m ^ (2 * g)` on `A`, and `∀ a : A, ∃ N > 0, a ^ N ∈ Set.range u`. -/
theorem surjective_of_torsion_card_and_compact_tower {K A : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] [CommGroup A] {g : ℕ} (u : (Fin g → Kˣ) →* A)
    (h_free : Nonempty (u.ker ≃* Multiplicative (Fin g → ℤ)))
    (h_torsion : ∀ m : ℕ, 0 < m → Nat.card {a : A // a ^ m = 1} = m ^ (2 * g))
    (h_pow : ∀ a : A, ∃ N : ℕ, 0 < N ∧ a ^ N ∈ Set.range u) :
    Function.Surjective u := by
  obtain ⟨eY⟩ := h_free
  let Y := u.ker
  let Q := (Fin g → Kˣ) ⧸ Y
  have h_sub_range : ∀ {m : ℕ}, 0 < m → ∀ a : A, a ^ m = 1 → a ∈ Set.range u := by
    intro m hm
    let Q_m := powKernelSubgroup Q m; let T_m := powKernelSubgroup (Fin g → Kˣ) m
    let Ym : Subgroup Y :=
      { carrier := {y | ∃ z : Y, z ^ m = y}, one_mem' := ⟨1, one_pow m⟩
        mul_mem' := by rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩; exact ⟨z₁ * z₂, mul_pow z₁ z₂ m⟩
        inv_mem' := by rintro _ ⟨z, rfl⟩; exact ⟨z⁻¹, inv_pow z m⟩ }
    let f : Q_m →* Y ⧸ Ym :=
      { toFun := fun ⟨q, hq⟩ ↦ QuotientGroup.mk ⟨(Quotient.out q) ^ m, by
          rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.out_eq']; exact hq⟩
        map_one' := by
          change QuotientGroup.mk _ = 1; rw [QuotientGroup.eq_one_iff]
          exact ⟨⟨Quotient.out (1 : Q), (QuotientGroup.eq_one_iff _).mp (QuotientGroup.out_eq' (1 : Q))⟩, Subtype.ext (by simp)⟩
        map_mul' := fun ⟨q₁, _⟩ ⟨q₂, _⟩ ↦ by
          change QuotientGroup.mk _ = QuotientGroup.mk _ * QuotientGroup.mk _; rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
          have hdiff : (Quotient.out (q₁ * q₂))⁻¹ * (Quotient.out q₁ * Quotient.out q₂) ∈ Y := by
            rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
              QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq', QuotientGroup.out_eq', inv_mul_cancel]
          exact ⟨⟨_, hdiff⟩, Subtype.ext (by simp [mul_pow, inv_pow])⟩ }
    have hker_f : f.ker ≃* T_m := by
      let ι : T_m →* f.ker :=
        { toFun := fun ⟨t, ht⟩ ↦ ⟨⟨QuotientGroup.mk t, by
            change (QuotientGroup.mk (s := Y) t) ^ m = 1; rw [← QuotientGroup.mk_pow, ht, QuotientGroup.mk_one]⟩, by
            change f _ = 1; dsimp [f]; rw [QuotientGroup.eq_one_iff]
            have hdiff : Quotient.out (QuotientGroup.mk (s := Y) t) * t⁻¹ ∈ Y := by
              rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq', mul_inv_cancel]
            exact ⟨⟨_, hdiff⟩, Subtype.ext (by simp [mul_pow, show t ^ m = 1 from ht])⟩⟩
          map_one' := Subtype.ext (Subtype.ext rfl), map_mul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
      refine (MulEquiv.ofBijective ι ⟨(injective_iff_map_eq_one ι).mpr fun ⟨t, ht⟩ h1 ↦ ?_, fun ⟨⟨q, _⟩, hfq⟩ ↦ ?_⟩).symm
      · have htY : t ∈ Y := (QuotientGroup.eq_one_iff _).mp (congr_arg (fun z ↦ (z.1 : Q)) h1)
        have het : eY ⟨t, htY⟩ ^ m = 1 := by rw [← map_pow, show (⟨t, htY⟩ : Y) ^ m = 1 from Subtype.ext ht, map_one]
        have h0 : Multiplicative.toAdd (eY ⟨t, htY⟩) = 0 := funext fun j ↦
          (mul_eq_zero.mp (by simpa [toAdd_pow, toAdd_one] using congr_fun (congr_arg Multiplicative.toAdd het) j)).resolve_left
            (Nat.cast_ne_zero.mpr hm.ne')
        have h1Y : (⟨t, htY⟩ : Y) = 1 := eY.injective ((Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)).trans (map_one eY).symm)
        exact Subtype.ext (congr_arg (Subtype.val : Y → Fin g → Kˣ) h1Y)
      · obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
        change f _ = 1 at hfq; dsimp [f] at hfq; rw [QuotientGroup.eq_one_iff] at hfq
        obtain ⟨⟨z, hzY⟩, hzpow⟩ := hfq
        refine ⟨⟨Quotient.out (QuotientGroup.mk (s := Y) t) * z⁻¹, by
          change _ ^ m = 1; have := congr_arg Subtype.val hzpow; dsimp at this; rw [mul_pow, inv_pow, this, mul_inv_cancel]⟩,
          Subtype.ext (Subtype.ext ?_)⟩
        change QuotientGroup.mk (s := Y) _ = QuotientGroup.mk t
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq', (QuotientGroup.eq_one_iff _).mpr hzY, inv_one, mul_one]
    have hf_surj : Function.Surjective f := fun q ↦ by
      obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨t, ht⟩ := exists_torus_nth_root hm y
      refine ⟨⟨QuotientGroup.mk t, by change (QuotientGroup.mk (s := Y) t) ^ m = 1; rw [← QuotientGroup.mk_pow, ht, (QuotientGroup.eq_one_iff _).mpr hy]⟩, ?_⟩
      change QuotientGroup.mk _ = QuotientGroup.mk _; rw [QuotientGroup.eq]
      have hdiff : (Quotient.out (QuotientGroup.mk (s := Y) t))⁻¹ * t ∈ Y := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq', inv_mul_cancel]
      exact ⟨⟨_, hdiff⟩, Subtype.ext (by simp [mul_pow, inv_pow, ht])⟩
    have hQ_card : Nat.card Q_m = Nat.card f.ker * Nat.card (Y ⧸ Ym) := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
      rwa [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv, mul_comm] at h1
    have hTm_card : Nat.card T_m = m ^ g := by
      let eT : T_m ≃ (Fin g → {x : Kˣ // x ^ m = 1}) :=
        { toFun := fun ⟨t, ht⟩ i ↦ ⟨t i, congr_fun ht i⟩, invFun := fun f ↦ ⟨fun i ↦ (f i).1, funext fun i ↦ (f i).2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr eT, Nat.card_fun, natCard_units_pow_eq_one hm, Nat.card_fin]
    have hYm_card : Nat.card (Y ⧸ Ym) = m ^ g := by
      have : NeZero m := ⟨hm.ne'⟩
      let qm : Y →* Multiplicative (Fin g → ZMod m) :=
        { toFun := fun y ↦ Multiplicative.ofAdd (fun j ↦ (Multiplicative.toAdd (eY y) j : ZMod m))
          map_one' := by ext j; simp, map_mul' := fun _ _ ↦ by rw [← ofAdd_add]; congr 1; ext j; simp }
      have hqm_surj : Function.Surjective qm := fun z ↦
        ⟨eY.symm (Multiplicative.ofAdd (fun j ↦ (Multiplicative.toAdd z j).val)),
          Multiplicative.toAdd.injective (funext fun j ↦ by
            dsimp [qm]; simp only [MulEquiv.apply_symm_apply, toAdd_ofAdd, Int.cast_natCast]; exact ZMod.natCast_zmod_val _)⟩
      have hqm_ker : qm.ker = Ym := by
        ext y; simp only [MonoidHom.mem_ker, Subgroup.mem_mk, qm, Ym]
        refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ ↦ Multiplicative.toAdd.injective (funext fun j ↦ by simp [← hz])⟩
        choose k hk using fun j ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          (by simpa [toAdd_one] using congr_fun (congr_arg Multiplicative.toAdd h) j)
        exact ⟨eY.symm (Multiplicative.ofAdd k), eY.injective (Multiplicative.toAdd.injective (funext fun j ↦ by simp [hk j]))⟩
      rw [← hqm_ker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective qm hqm_surj).toEquiv,
        Nat.card_congr (Multiplicative.toAdd : Multiplicative (Fin g → ZMod m) ≃ (Fin g → ZMod m)),
        Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hQm_card : Nat.card Q_m = m ^ (2 * g) := by
      rw [hQ_card, Nat.card_congr hker_f.toEquiv, hTm_card, hYm_card, ← pow_add, two_mul]
    let ι_u : Q_m → {a : A // a ^ m = 1} := fun ⟨q, hq⟩ ↦ ⟨QuotientGroup.kerLift u q, by rw [← map_pow, hq, map_one]⟩
    have h_ne0 : m ^ (2 * g) ≠ 0 := pow_ne_zero _ hm.ne'
    have hFQ : Finite Q_m := Nat.finite_of_card_ne_zero (hQm_card ▸ h_ne0)
    have hFA : Finite {a : A // a ^ m = 1} := Nat.finite_of_card_ne_zero ((h_torsion m hm) ▸ h_ne0)
    let _ := Fintype.ofFinite Q_m; let _ := Fintype.ofFinite {a : A // a ^ m = 1}
    intro a ha
    obtain ⟨⟨q, _⟩, hqa⟩ := ((Fintype.bijective_iff_injective_and_card ι_u).mpr
      ⟨fun _ _ heq ↦ Subtype.ext (QuotientGroup.kerLift_injective u (congr_arg Subtype.val heq)),
        by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hQm_card, h_torsion m hm]⟩).2 ⟨a, ha⟩
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨t, congr_arg Subtype.val hqa⟩
  intro a
  obtain ⟨N, hN, x, hx⟩ := h_pow a
  obtain ⟨y, hy⟩ := exists_torus_nth_root hN x
  obtain ⟨z, hz⟩ := h_sub_range hN (a * (u y)⁻¹) (by rw [mul_pow, inv_pow, ← map_pow, hy, hx, mul_inv_cancel])
  exact ⟨z * y, by rw [map_mul, hz, inv_mul_cancel_right]⟩

end Surjectivity

end Lib.AlgebraicGeometry.Degeneration
