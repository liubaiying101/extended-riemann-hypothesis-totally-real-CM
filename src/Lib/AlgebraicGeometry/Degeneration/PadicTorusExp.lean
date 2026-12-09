module

public import Lib.AlgebraicGeometry.Degeneration.FormalGroupLog
public import Lib.AlgebraicGeometry.Degeneration.PeriodLatticeCompact
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.AnalyticSubst
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Radius

/-!
# p-adic Torus Exponential, Linearity of Additive Analytic Maps, and Local Surjectivity

1. `mulCommFormalGroupLaw`: multiplicative formal group law `X_i + Y_i + X_i Y_i`, its convergent
   exponential `torusExpSeries` and group homomorphism `torusExpPt` into `unitTorusSubgroup K g`.
2. `exists_nat_norm_lt_one_of_finite_residueField`, `eq_zero_of_eval_seq_zero`, and
   `additive_isRestricted_eq_mulVec`: analytic rigidity and linearity over `DVRFrac V E`.
3. `exists_ball_subset_range_of_injective_mulVec`: open ball in the image of an injective matrix.
-/

@[expose] public section
noncomputable section

open Filter MvPowerSeries TauCeti.MvPowerSeries
open scoped Matrix Topology

namespace Lib.AlgebraicGeometry.Degeneration

section MulFormalGroup

/-- The multiplicative `g`-dimensional commutative formal group law `F_i(X, Y) = X_i + Y_i + X_i Y_i`. -/
def mulCommFormalGroupLaw (K : Type*) [CommRing K] (g : ℕ) : CommFormalGroupLaw K g where
  toFun i := X (Sum.inl i) + X (Sum.inr i) + X (Sum.inl i) * X (Sum.inr i)
  zero_left i := by
    have hs : HasSubst (Sum.elim (0 : Fin g → MvPowerSeries (Fin g) K) X) := hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
    rw [subst_add hs, subst_add hs, subst_mul hs, subst_X hs, subst_X hs]; simp
  zero_right i := by
    have hs : HasSubst (Sum.elim X (0 : Fin g → MvPowerSeries (Fin g) K)) := hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
    rw [subst_add hs, subst_add hs, subst_mul hs, subst_X hs, subst_X hs]; simp
  comm i := by
    have hs : HasSubst (Sum.elim (fun j ↦ (X (Sum.inr j) : MvPowerSeries (Fin g ⊕ Fin g) K)) (fun j ↦ X (Sum.inl j))) :=
      hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
    rw [subst_add hs, subst_add hs, subst_mul hs, subst_X hs, subst_X hs]; dsimp; ring
  assoc i := by
    have h12 : HasSubst (Sum.elim (fun k : Fin g ↦ (X (Sum.inl k) : MvPowerSeries (Fin g ⊕ (Fin g ⊕ Fin g)) K)) (fun k ↦ X (Sum.inr (Sum.inl k)))) :=
      hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
    have h23 : HasSubst (Sum.elim (fun k : Fin g ↦ (X (Sum.inr (Sum.inl k)) : MvPowerSeries (Fin g ⊕ (Fin g ⊕ Fin g)) K)) (fun k ↦ X (Sum.inr (Sum.inr k)))) :=
      hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
    have hF12 (j : Fin g) : MvPowerSeries.subst (Sum.elim (fun k : Fin g ↦ (X (Sum.inl k) : MvPowerSeries (Fin g ⊕ (Fin g ⊕ Fin g)) K)) (fun k ↦ X (Sum.inr (Sum.inl k))))
        (X (Sum.inl j) + X (Sum.inr j) + X (Sum.inl j) * X (Sum.inr j) : MvPowerSeries (Fin g ⊕ Fin g) K) =
        X (Sum.inl j) + X (Sum.inr (Sum.inl j)) + X (Sum.inl j) * X (Sum.inr (Sum.inl j)) := by
      rw [subst_add h12, subst_add h12, subst_mul h12, subst_X h12, subst_X h12]; rfl
    have hF23 (j : Fin g) : MvPowerSeries.subst (Sum.elim (fun k : Fin g ↦ (X (Sum.inr (Sum.inl k)) : MvPowerSeries (Fin g ⊕ (Fin g ⊕ Fin g)) K)) (fun k ↦ X (Sum.inr (Sum.inr k))))
        (X (Sum.inl j) + X (Sum.inr j) + X (Sum.inl j) * X (Sum.inr j) : MvPowerSeries (Fin g ⊕ Fin g) K) =
        X (Sum.inr (Sum.inl j)) + X (Sum.inr (Sum.inr j)) + X (Sum.inr (Sum.inl j)) * X (Sum.inr (Sum.inr j)) := by
      rw [subst_add h23, subst_add h23, subst_mul h23, subst_X h23, subst_X h23]; rfl
    simp only [hF12, hF23]
    have hL : HasSubst (Sum.elim (fun j ↦ (X (Sum.inl j) + X (Sum.inr (Sum.inl j)) + X (Sum.inl j) * X (Sum.inr (Sum.inl j)) : MvPowerSeries (Fin g ⊕ (Fin g ⊕ Fin g)) K))
        (fun j ↦ X (Sum.inr (Sum.inr j)))) := hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
    have hR : HasSubst (Sum.elim (fun j ↦ (X (Sum.inl j) : MvPowerSeries (Fin g ⊕ (Fin g ⊕ Fin g)) K))
        (fun j ↦ X (Sum.inr (Sum.inl j)) + X (Sum.inr (Sum.inr j)) + X (Sum.inr (Sum.inl j)) * X (Sum.inr (Sum.inr j)))) := hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
    rw [subst_add hL, subst_add hL, subst_mul hL, subst_X hL, subst_X hL, subst_add hR, subst_add hR, subst_mul hR, subst_X hR, subst_X hR]
    simp only [Sum.elim_inl, Sum.elim_inr]; ring

theorem isRestricted_mulCommFormalGroupLaw (K : Type*) [NormedField K] [IsUltrametricDist K] (g : ℕ) (i : Fin g) :
    IsRestricted (fun _ ↦ (1 : ℝ)) ((mulCommFormalGroupLaw K g).toFun i) :=
  ((isRestricted_X _ _).add (isRestricted_X _ _)).add ((isRestricted_X _ _).mul (isRestricted_X _ _))

section TorusExp
universe u
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] {g : ℕ}

/-- Convergence radius `r_exp ∈ (0, 1)` for the `p`-adic torus exponential. -/
def torusExpRadius (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (g : ℕ) : ℝ :=
  min ((mulCommFormalGroupLaw K g).exists_isRestricted_formalLog_and_formalExp.{u, u} ⟨1, zero_lt_one, isRestricted_mulCommFormalGroupLaw K g⟩).choose (1 / 2)

theorem torusExpRadius_mem_Ioo : torusExpRadius K g ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨lt_min ((mulCommFormalGroupLaw K g).exists_isRestricted_formalLog_and_formalExp.{u, u} ⟨1, zero_lt_one, isRestricted_mulCommFormalGroupLaw K g⟩).choose_spec.choose (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩

theorem torusExpRadius_pos : 0 < torusExpRadius K g := torusExpRadius_mem_Ioo.1
theorem torusExpRadius_le_choose :
    torusExpRadius K g ≤ ((mulCommFormalGroupLaw K g).exists_isRestricted_formalLog_and_formalExp.{u, u} ⟨1, zero_lt_one, isRestricted_mulCommFormalGroupLaw K g⟩).choose :=
  min_le_left _ _

instance instFactTorusExpRadius : Fact (0 < torusExpRadius K g) := ⟨torusExpRadius_pos⟩

/-- The restricted formal exponential series for the multiplicative group law at radius `torusExpRadius K g`. -/
def torusExpSeries (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (g : ℕ) :
    Fin g → IsRestricted.subring (R := K) (fun _ : Fin g ↦ torusExpRadius K g) :=
  fun i ↦ ⟨(mulCommFormalGroupLaw K g).formalExp i,
    isRestricted_of_le ((((mulCommFormalGroupLaw K g).exists_isRestricted_formalLog_and_formalExp.{u, u} ⟨1, zero_lt_one, isRestricted_mulCommFormalGroupLaw K g⟩).choose_spec.choose_spec.choose_spec.choose) i)
      (fun _ ↦ torusExpRadius_pos.le) (fun _ ↦ torusExpRadius_le_choose)⟩

theorem torusExpSeries_constantCoeff (i : Fin g) :
    constantCoeff ((torusExpSeries K g i : MvPowerSeries (Fin g) K)) = 0 :=
  (mulCommFormalGroupLaw K g).formalExp_constantCoeff i

theorem norm_torusExpSeries_le (i : Fin g) : ‖torusExpSeries K g i‖ ≤ torusExpRadius K g := by
  let hEx := (mulCommFormalGroupLaw K g).exists_isRestricted_formalLog_and_formalExp.{u, u} ⟨1, zero_lt_one, isRestricted_mulCommFormalGroupLaw K g⟩
  let ε := hEx.choose; obtain ⟨hε, _, hexp, _, hrest⟩ := hEx.choose_spec
  have hεF : Fact (0 < ε) := ⟨hε⟩
  obtain ⟨_, hexp_norm, _⟩ := @hrest hεF
  have : ∀ j : Fin g, Fact (0 < (fun _ : Fin g ↦ ε) j) := fun _ ↦ hεF
  rw [norm_le_iff]; intro α
  by_cases hα : α = 0
  · subst hα; rw [Finsupp.prod_zero_index, mul_one, coeff_zero_eq_constantCoeff_apply, torusExpSeries_constantCoeff, norm_zero]; exact torusExpRadius_pos.le
  · obtain ⟨m, hm⟩ := Finsupp.ne_iff.mp hα
    have hdeg1 : 1 ≤ α.degree := (Nat.pos_of_ne_zero hm).trans_le
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)).trans_eq (Finsupp.sum_fintype α (fun _ n ↦ n) (fun _ ↦ rfl)).symm)
    have hprod_r : α.prod (fun _ n ↦ torusExpRadius K g ^ n) = (torusExpRadius K g) ^ α.degree := by rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]; rfl
    have hprod_ε : α.prod (fun _ n ↦ ε ^ n) = ε ^ α.degree := by rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]; rfl
    have hc_ε := (norm_coeff_mul_prod_le ⟨(mulCommFormalGroupLaw K g).formalExp i, hexp i⟩ α).trans (hexp_norm i)
    rw [hprod_ε] at hc_ε; rw [hprod_r]
    have hrat : (torusExpRadius K g / ε) ^ α.degree ≤ torusExpRadius K g / ε :=
      (pow_le_pow_of_le_one (div_nonneg torusExpRadius_pos.le hε.le) ((div_le_one hε).mpr torusExpRadius_le_choose) hdeg1).trans_eq (pow_one _)
    calc ‖coeff α ((mulCommFormalGroupLaw K g).formalExp i)‖ * (torusExpRadius K g) ^ α.degree
        = (‖coeff α ((mulCommFormalGroupLaw K g).formalExp i)‖ * ε ^ α.degree) * (torusExpRadius K g / ε) ^ α.degree := by rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hε.ne']
      _ ≤ ε * (torusExpRadius K g / ε) := mul_le_mul hc_ε hrat (pow_nonneg (div_nonneg torusExpRadius_pos.le hε.le) _) hε.le
      _ = torusExpRadius K g := mul_div_cancel₀ _ hε.ne'

omit [CompleteSpace K] [CharZero K] in
private lemma norm_one_add_eq_one_of_norm_lt_one {x : K} (hx : ‖x‖ < 1) : ‖1 + x‖ = 1 := by
  refine le_antisymm ((IsUltrametricDist.norm_add_le_max 1 x).trans (max_le (by simp) hx.le)) ?_
  have h1 := IsUltrametricDist.norm_add_le_max (1 + x) (-x); rw [add_neg_cancel_right, norm_one, norm_neg] at h1
  exact (le_max_iff.mp h1).resolve_right (not_le.mpr hx)

/-- The exponential map from the polydisc `D(K, r_exp)` into the torus `(Fin g → Kˣ)`. -/
def torusExpPt (z : {z : Fin g → K // ∀ i, ‖z i‖ ≤ torusExpRadius K g}) : Fin g → Kˣ := fun i ↦
  let y := restrictedEval₂ (RingHom.id K) z.1 (fun _ ↦ le_rfl) z.2 (torusExpSeries K g i)
  have hy_norm : ‖y‖ ≤ torusExpRadius K g := (norm_restrictedEval₂_le _ _ _ _ _).trans (norm_torusExpSeries_le i)
  Units.mk0 (1 + y) (norm_ne_zero_iff.mp (by rw [norm_one_add_eq_one_of_norm_lt_one (hy_norm.trans_lt torusExpRadius_mem_Ioo.2)]; norm_num))

theorem torusExpPt_coe (z : {z : Fin g → K // ∀ i, ‖z i‖ ≤ torusExpRadius K g}) (i : Fin g) :
    (torusExpPt z i : K) = 1 + restrictedEval₂ (RingHom.id K) z.1 (fun _ ↦ le_rfl) z.2 (torusExpSeries K g i) := rfl

theorem norm_torusExpPt_sub_one_le (z : {z : Fin g → K // ∀ i, ‖z i‖ ≤ torusExpRadius K g}) (i : Fin g) :
    ‖(torusExpPt z i : K) - 1‖ ≤ torusExpRadius K g := by
  rw [torusExpPt_coe, add_sub_cancel_left]; exact (norm_restrictedEval₂_le _ _ _ _ _).trans (norm_torusExpSeries_le i)

theorem torusExpPt_mem_unitTorus (z : {z : Fin g → K // ∀ i, ‖z i‖ ≤ torusExpRadius K g}) :
    torusExpPt z ∈ unitTorusSubgroup K g := fun i ↦ by
  rw [torusExpPt_coe]; refine norm_one_add_eq_one_of_norm_lt_one ?_
  have h := (norm_torusExpPt_sub_one_le z i).trans_lt torusExpRadius_mem_Ioo.2
  rwa [torusExpPt_coe, add_sub_cancel_left] at h

theorem torusExpPt_zero : torusExpPt ⟨(0 : Fin g → K), fun _ ↦ by simp [torusExpRadius_pos.le]⟩ = 1 := by
  ext i; rw [Pi.one_apply, Units.val_one, torusExpPt_coe, restrictedEval₂_apply, TauCeti.Huber.weightedEval_def]
  have hzero : ∀ α : Fin g →₀ ℕ, TauCeti.Huber.weightedEvalTerm (RingHom.id K) (0 : Fin g → K) ((torusExpSeries K g i : MvPowerSeries (Fin g) K)) α = 0 := fun α ↦ by
    rw [TauCeti.Huber.weightedEvalTerm_def]
    by_cases hα : α = 0
    · subst hα; simp [coeff_zero_eq_constantCoeff_apply, torusExpSeries_constantCoeff]
    · obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hα
      rw [RingHom.id_apply, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj]), mul_zero]
  change 1 + ∑' α, TauCeti.Huber.weightedEvalTerm (RingHom.id K) (0 : Fin g → K) ((torusExpSeries K g i : MvPowerSeries (Fin g) K)) α = 1
  simp only [hzero, tsum_zero, add_zero]

omit [CharZero K] in
private lemma evalF_mul_eq (ε : ℝ) [Fact (0 < ε)] (hFε : ∀ i, IsRestricted (fun _ ↦ ε) ((mulCommFormalGroupLaw K g).toFun i))
    {a b : Fin g → K} (hφ : ∀ r : K, ‖algebraMap K K r‖ ≤ ‖r‖) (hab : ∀ k, ‖Sum.elim a b (finSumFinEquiv.symm k)‖ ≤ ε) (i : Fin g) :
    restrictedEval₂ (algebraMap K K) (fun k ↦ Sum.elim a b (finSumFinEquiv.symm k)) hφ hab
      (IsRestricted.renameAlgEquiv finSumFinEquiv (fun _ ↦ ε) ⟨(mulCommFormalGroupLaw K g).toFun i, hFε i⟩) =
      a i + b i + a i * b i := by
  have hren : IsRestricted.renameAlgEquiv finSumFinEquiv (fun _ ↦ ε) ⟨(mulCommFormalGroupLaw K g).toFun i, hFε i⟩ =
      ⟨X (finSumFinEquiv (Sum.inl i)), isRestricted_X _ _⟩ + ⟨X (finSumFinEquiv (Sum.inr i)), isRestricted_X _ _⟩ +
        ⟨X (finSumFinEquiv (Sum.inl i)), isRestricted_X _ _⟩ * ⟨X (finSumFinEquiv (Sum.inr i)), isRestricted_X _ _⟩ :=
    Subtype.ext (by simp [mulCommFormalGroupLaw, rename_X])
  rw [hren, map_add, map_add, map_mul, restrictedEval₂_X, restrictedEval₂_X, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl

theorem torusExpPt_add (z₁ z₂ : {z : Fin g → K // ∀ i, ‖z i‖ ≤ torusExpRadius K g})
    (h12 : ∀ i, ‖(z₁.1 + z₂.1) i‖ ≤ torusExpRadius K g := fun i ↦ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (z₁.2 i) (z₂.2 i))) :
    torusExpPt ⟨z₁.1 + z₂.1, h12⟩ = torusExpPt z₁ * torusExpPt z₂ := by
  let hEx := (mulCommFormalGroupLaw K g).exists_isRestricted_formalLog_and_formalExp.{u, u} ⟨1, zero_lt_one, isRestricted_mulCommFormalGroupLaw K g⟩
  let ε := hEx.choose; obtain ⟨hε, _, hexp, hFε, hrest⟩ := hEx.choose_spec
  have hεF : Fact (0 < ε) := ⟨hε⟩; obtain ⟨_, _, _, hres⟩ := @hrest hεF; obtain ⟨_, _, _, _, _, hadd_exp⟩ := hres (A := K)
  let z₁' : {x : Fin g → K // ∀ i, ‖x i‖ ≤ ε} := ⟨z₁.1, fun i ↦ (z₁.2 i).trans torusExpRadius_le_choose⟩
  let z₂' : {x : Fin g → K // ∀ i, ‖x i‖ ≤ ε} := ⟨z₂.1, fun i ↦ (z₂.2 i).trans torusExpRadius_le_choose⟩
  ext i; rw [Pi.mul_apply, Units.val_mul, torusExpPt_coe, torusExpPt_coe, torusExpPt_coe]
  have h12' := congrFun (hadd_exp z₁' z₂') i; dsimp only at h12'; rw [evalF_mul_eq ε hFε] at h12'
  have hval (w : {z : Fin g → K // ∀ i, ‖z i‖ ≤ torusExpRadius K g}) (j : Fin g) :
      restrictedEval₂ (RingHom.id K) w.1 (fun _ ↦ le_rfl) w.2 (torusExpSeries K g j) =
        restrictedEval₂ (algebraMap K K) w.1 (fun _ ↦ le_rfl) (fun k ↦ (w.2 k).trans torusExpRadius_le_choose) ⟨(mulCommFormalGroupLaw K g).formalExp j, hexp j⟩ := by
    simp only [restrictedEval₂_apply, Algebra.algebraMap_self]; rfl
  rw [hval z₁ i, hval z₂ i, hval ⟨z₁.1 + z₂.1, h12⟩ i]; erw [← h12']; ring

theorem torusExpPt_injective : Function.Injective (torusExpPt (K := K) (g := g)) := by
  let hEx := (mulCommFormalGroupLaw K g).exists_isRestricted_formalLog_and_formalExp.{u, u} ⟨1, zero_lt_one, isRestricted_mulCommFormalGroupLaw K g⟩
  let ε := hEx.choose; obtain ⟨hε, _, hexp, _, hrest⟩ := hEx.choose_spec
  obtain ⟨_, _, _, hres⟩ := @hrest ⟨hε⟩; obtain ⟨_, hExp_bij, _, _, _, _⟩ := hres (A := K)
  intro z₁ z₂ hz
  let z₁' : {x : Fin g → K // ∀ i, ‖x i‖ ≤ ε} := ⟨z₁.1, fun k ↦ (z₁.2 k).trans torusExpRadius_le_choose⟩
  let z₂' : {x : Fin g → K // ∀ i, ‖x i‖ ≤ ε} := ⟨z₂.1, fun k ↦ (z₂.2 k).trans torusExpRadius_le_choose⟩
  have hsub : ∀ i, restrictedEval₂ (algebraMap K K) z₁'.1 (fun r ↦ by rw [Algebra.algebraMap_self]; rfl) z₁'.2 ⟨(mulCommFormalGroupLaw K g).formalExp i, hexp i⟩ =
      restrictedEval₂ (algebraMap K K) z₂'.1 (fun r ↦ by rw [Algebra.algebraMap_self]; rfl) z₂'.2 ⟨(mulCommFormalGroupLaw K g).formalExp i, hexp i⟩ := fun i ↦ by
    have hi := congrArg (fun f : Fin g → Kˣ ↦ (f i : K)) hz
    simp only [torusExpPt_coe, add_left_cancel_iff, restrictedEval₂_apply] at hi ⊢
    dsimp only [torusExpSeries, z₁', z₂'] at hi ⊢
    simpa only [Algebra.algebraMap_self] using hi
  have hz' : z₁'.1 = z₂'.1 := congrArg Subtype.val (hExp_bij.1 (Subtype.ext (funext hsub)))
  exact Subtype.ext hz'

end TorusExp
end MulFormalGroup

section AnalyticLinearity

/-- For a DVR `V` with finite residue field, some positive integer `p` has norm `< 1` in `DVRFrac V E`. -/
theorem exists_nat_norm_lt_one_of_finite_residueField {V E : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field E] [Algebra V E] [IsFractionRing V E] [Finite (IsLocalRing.ResidueField V)] :
    ∃ p : ℕ, 0 < p ∧ ‖(p : DVRFrac V E)‖ < 1 := by
  have := Fintype.ofFinite (IsLocalRing.ResidueField V)
  let p : ℕ := Fintype.card (IsLocalRing.ResidueField V)
  refine ⟨p, Fintype.card_pos, ?_⟩
  have hp_res : IsLocalRing.residue V (p : V) = 0 := by
    rw [map_natCast, ← nsmul_one]; exact addOrderOf_dvd_iff_nsmul_eq_zero.mp addOrderOf_dvd_card
  have hp_mem : (p : V) ∈ IsLocalRing.maximalIdeal V := by rwa [← IsLocalRing.ker_residue, RingHom.mem_ker]
  simpa only [map_natCast] using (norm_algebraMap_lt_one_iff (E := E) (p : V)).mpr hp_mem

/-- A 1-variable restricted power series vanishing on a sequence `t m → 0` with `t m ≠ 0` is zero. -/
theorem eq_zero_of_eval_seq_zero {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {r : ℝ} [hr : Fact (0 < r)] (f : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ r))
    (t : ℕ → K) (ht_ne : ∀ m, t m ≠ 0) (ht_le : ∀ m, ‖t m‖ ≤ r) (ht_lim : Tendsto t atTop (𝓝 0))
    (hf : ∀ m, restrictedEval₂ (RingHom.id K) (fun _ ↦ t m) (fun _ ↦ le_rfl) (fun _ ↦ ht_le m) f = 0) :
    f = 0 := by
  by_contra hne
  have hex : ∃ k : ℕ, coeff (Finsupp.single 0 k) (f : MvPowerSeries (Fin 1) K) ≠ 0 := by
    by_contra h; push Not at h; apply hne; ext α
    have hα : α = Finsupp.single 0 (α 0) := Finsupp.ext fun i ↦ by fin_cases i; simp
    rw [hα]; exact h (α 0)
  classical
  let k₀ := Nat.find hex
  have hk₀ : coeff (Finsupp.single 0 k₀) (f : MvPowerSeries (Fin 1) K) ≠ 0 := Nat.find_spec hex
  have hlt : ∀ k < k₀, coeff (Finsupp.single 0 k) (f : MvPowerSeries (Fin 1) K) = 0 := fun _ h ↦ not_ne_iff.mp (Nat.find_min hex h)
  let c₀ := coeff (Finsupp.single 0 k₀) (f : MvPowerSeries (Fin 1) K)
  have hc₀ : 0 < ‖c₀‖ := norm_pos_iff.mpr hk₀
  obtain ⟨m, hm⟩ := ((by simpa using tendsto_const_nhds.mul ht_lim.norm : Tendsto (fun m ↦ (‖f‖ / r ^ (k₀ + 1)) * ‖t m‖) atTop (𝓝 0)).eventually (gt_mem_nhds hc₀)).exists
  let α₀ : Fin 1 →₀ ℕ := Finsupp.single 0 k₀
  let u := TauCeti.Huber.weightedEvalTerm (RingHom.id K) (fun _ : Fin 1 ↦ t m) (f : MvPowerSeries (Fin 1) K)
  have hu_sum : Summable u := f.property.summable_weightedEvalTerm _ _ (fun _ ↦ le_rfl) (fun _ ↦ ht_le m)
  have hu_zero : ∑' α, u α = 0 := by simpa [u] using (hasSum_restrictedEval₂ (RingHom.id K) (fun _ ↦ t m) (fun _ ↦ le_rfl) (fun _ ↦ ht_le m) f).tsum_eq.trans (hf m)
  let B : ℝ := (‖f‖ / r ^ (k₀ + 1)) * ‖t m‖ ^ (k₀ + 1)
  have hB : 0 ≤ B := mul_nonneg (div_nonneg (norm_nonneg _) (pow_nonneg hr.out.le _)) (pow_nonneg (norm_nonneg _) _)
  have hrest_le : ∀ α : Fin 1 →₀ ℕ, ‖if α = α₀ then (0 : K) else u α‖ ≤ B := fun α ↦ by
    split_ifs with hα
    · simp [hB]
    · have hαeq : α = Finsupp.single 0 (α 0) := Finsupp.ext fun i ↦ by fin_cases i; simp
      by_cases hcmp : α 0 < k₀
      · simp only [u, TauCeti.Huber.weightedEvalTerm_def]; rw [hαeq]; simp [hlt (α 0) hcmp, hB]
      · have hgt : k₀ + 1 ≤ α 0 := Nat.succ_le_of_lt (lt_of_le_of_ne (not_lt.mp hcmp) fun heq ↦ hα (hαeq.trans (congrArg _ heq.symm)))
        have hcoeff_le : ‖coeff α (f : MvPowerSeries (Fin 1) K)‖ * r ^ (α 0) ≤ ‖f‖ := by
          have := norm_coeff_mul_prod_le f α; rwa [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_one] at this
        have hnorm_u : ‖u α‖ ≤ ‖coeff α (f : MvPowerSeries (Fin 1) K)‖ * ‖t m‖ ^ (α 0) := by
          simp only [u, TauCeti.Huber.weightedEvalTerm_def, Fin.prod_univ_one, RingHom.id_apply]
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (norm_nonneg _))
        have hpow : (‖t m‖ / r) ^ (α 0) ≤ (‖t m‖ / r) ^ (k₀ + 1) :=
          pow_le_pow_of_le_one (div_nonneg (norm_nonneg _) hr.out.le) ((div_le_one hr.out).mpr (ht_le m)) hgt
        calc ‖u α‖ ≤ (‖coeff α (f : MvPowerSeries (Fin 1) K)‖ * r ^ (α 0)) * (‖t m‖ / r) ^ (α 0) := by rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr.out.ne']; exact hnorm_u
          _ ≤ ‖f‖ * (‖t m‖ / r) ^ (k₀ + 1) := mul_le_mul hcoeff_le hpow (pow_nonneg (div_nonneg (norm_nonneg _) hr.out.le) _) (norm_nonneg _)
          _ = B := by rw [div_pow]; ring
  have htsum_eq : ∑' α, (if α = α₀ then (0 : K) else u α) = -u α₀ := by
    have hsplit : (fun α ↦ if α = α₀ then (0 : K) else u α) = (fun α ↦ u α - if α = α₀ then u α₀ else 0) := by ext α; split_ifs <;> simp [*]
    have htsum_one : ∑' b : Fin 1 →₀ ℕ, (if b = α₀ then u α₀ else 0) = u α₀ := (tsum_eq_single α₀ fun b hb ↦ by simp [hb]).trans (by simp)
    rw [hsplit, Summable.tsum_sub hu_sum (summable_of_ne_finset_zero (s := {α₀}) fun α h ↦ by simp [show α ≠ α₀ by simpa using h]), htsum_one, hu_zero, zero_sub]
  have huα₀ : ‖u α₀‖ = ‖c₀‖ * ‖t m‖ ^ k₀ := by simp [u, α₀, c₀, TauCeti.Huber.weightedEvalTerm_def]
  have hlt_B : B < ‖u α₀‖ := by rw [huα₀, show B = ((‖f‖ / r ^ (k₀ + 1)) * ‖t m‖) * ‖t m‖ ^ k₀ by rw [pow_succ]; ring]; exact mul_lt_mul_of_pos_right hm (pow_pos (norm_pos_iff.mpr (ht_ne m)) _)
  have hle_B : ‖u α₀‖ ≤ B := by simpa only [htsum_eq, norm_neg] using IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hB hrest_le
  exact absurd (hle_B.trans_lt hlt_B) (lt_irrefl _)

private lemma restrictedEval₂_arg_congr {k : ℕ} {R S : Type*} [NormedCommRing R] [NormedCommRing S] [IsUltrametricDist R] [IsUltrametricDist S] [CompleteSpace S]
    {c : Fin k → ℝ} (φ : R →+* S) (hφ : ∀ r, ‖φ r‖ ≤ ‖r‖) {a b : Fin k → S} (hab : a = b) (ha : ∀ i, ‖a i‖ ≤ c i) (hb : ∀ i, ‖b i‖ ≤ c i)
    (f : IsRestricted.subring (R := R) c) : restrictedEval₂ φ a hφ ha f = restrictedEval₂ φ b hφ hb f := by subst hab; rfl

/-- Any additive restricted power series map on `D(DVRFrac V E, r₀)` is `K`-linear (`z ↦ M *ᵥ z`). -/
theorem additive_isRestricted_eq_mulVec {V E : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field E] [Algebra V E] [IsFractionRing V E] [Finite (IsLocalRing.ResidueField V)] [CharZero E]
    [CompleteSpace (DVRFrac V E)] {g : ℕ} {r₀ : ℝ} [hr₀ : Fact (0 < r₀)]
    (L : Fin g → IsRestricted.subring (R := DVRFrac V E) (fun _ : Fin g ↦ r₀))
    (hadd : ∀ z₁ z₂ : {z : Fin g → DVRFrac V E // ∀ i, ‖z i‖ ≤ r₀}, ∀ (h12 : ∀ i, ‖(z₁.1 + z₂.1) i‖ ≤ r₀),
      ∀ i, restrictedEval₂ (RingHom.id (DVRFrac V E)) (z₁.1 + z₂.1) (fun _ ↦ le_rfl) h12 (L i) =
        restrictedEval₂ (RingHom.id _) z₁.1 (fun _ ↦ le_rfl) z₁.2 (L i) + restrictedEval₂ (RingHom.id _) z₂.1 (fun _ ↦ le_rfl) z₂.2 (L i)) :
    let M : Matrix (Fin g) (Fin g) (DVRFrac V E) := fun i j ↦ coeff (Finsupp.single j 1) (L i).1
    ∀ (z : {z : Fin g → DVRFrac V E // ∀ i, ‖z i‖ ≤ r₀}) (i : Fin g),
      restrictedEval₂ (RingHom.id (DVRFrac V E)) z.1 (fun _ ↦ le_rfl) z.2 (L i) = (M *ᵥ z.1) i := by
  let K := DVRFrac V E
  have : CharZero K := ⟨fun a b h ↦ Nat.cast_injective (R := E) (by simpa using congrArg (WithVal.equiv (dvrValuation V E)) h)⟩
  obtain ⟨p, hp_pos, hp_norm⟩ := exists_nat_norm_lt_one_of_finite_residueField (V := V) (E := E)
  intro M z i
  have hnat_smul (n : ℕ) (w : {w : Fin g → K // ∀ j, ‖w j‖ ≤ r₀}) (hn : ∀ j, ‖((n : K) • w.1) j‖ ≤ r₀) :
      restrictedEval₂ (RingHom.id K) ((n : K) • w.1) (fun _ ↦ le_rfl) hn (L i) = (n : K) * restrictedEval₂ (RingHom.id K) w.1 (fun _ ↦ le_rfl) w.2 (L i) := by
    induction n with
    | zero =>
      have h0w : ∀ j, ‖(0 : Fin g → K) j‖ ≤ r₀ := fun _ ↦ by simp [hr₀.out.le]
      have h00 := hadd ⟨0, h0w⟩ ⟨0, h0w⟩ (fun j ↦ by simp [hr₀.out.le]) i; simp only [add_zero] at h00
      have hz : restrictedEval₂ (RingHom.id K) (0 : Fin g → K) (fun _ ↦ le_rfl) h0w (L i) = 0 := by linear_combination -h00
      simpa only [Nat.cast_zero, zero_smul, zero_mul] using hz
    | succ n ih =>
      have hn' : ∀ j, ‖((n : K) • w.1) j‖ ≤ r₀ := fun j ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K n)).trans (w.2 j)
      have hsum : ((n + 1 : ℕ) : K) • w.1 = (n : K) • w.1 + w.1 := by ext j; simp [add_mul]
      have h12 : ∀ j, ‖((n : K) • w.1 + w.1) j‖ ≤ r₀ := fun j ↦ by rw [← hsum]; exact hn j
      calc restrictedEval₂ (RingHom.id K) ((↑(n + 1) : K) • w.1) (fun _ ↦ le_rfl) hn (L i)
          = restrictedEval₂ (RingHom.id K) ((n : K) • w.1 + w.1) (fun _ ↦ le_rfl) h12 (L i) := restrictedEval₂_arg_congr _ _ hsum _ _ _
        _ = restrictedEval₂ (RingHom.id K) ((n : K) • w.1) (fun _ ↦ le_rfl) hn' (L i) + restrictedEval₂ (RingHom.id K) w.1 (fun _ ↦ le_rfl) w.2 (L i) := hadd ⟨_, hn'⟩ w h12 i
        _ = (↑(n + 1) : K) * restrictedEval₂ (RingHom.id K) w.1 (fun _ ↦ le_rfl) w.2 (L i) := by rw [ih hn']; push_cast; ring
  let : ∀ j : Fin 1, Fact (0 < (fun _ : Fin 1 ↦ (1 : ℝ)) j) := fun _ ↦ ⟨zero_lt_one⟩
  let R₁ := IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ)); let X₀ : R₁ := ⟨X 0, isRestricted_X _ 0⟩
  let gz : Fin g → R₁ := fun j ↦ algebraMap K R₁ (z.1 j) * X₀
  have hgz : ∀ j, ‖gz j‖ ≤ r₀ := fun j ↦ (norm_mul_le _ _).trans <|
    ((mul_le_mul (norm_algebraMap_isRestrictedSubring _).le (norm_X 0).le (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)).trans (z.2 j)
  let val := restrictedEval₂ (RingHom.id K) z.1 (fun _ ↦ le_rfl) z.2 (L i)
  let H : R₁ := restrictedAnalyticSubst gz hgz (L i) - algebraMap K R₁ val * X₀
  have hH_zero : ∀ m : ℕ, restrictedEval₂ (RingHom.id K) (fun _ ↦ (p ^ m : K)) (fun _ ↦ le_rfl)
      (fun _ ↦ by simpa [norm_pow] using pow_le_one₀ (norm_nonneg _) hp_norm.le) H = 0 := fun m ↦ by
    let ht_le : ∀ _ : Fin 1, ‖(p ^ m : K)‖ ≤ 1 := fun _ ↦ by simpa [norm_pow] using pow_le_one₀ (norm_nonneg _) hp_norm.le
    have hgz_eval : (fun j ↦ restrictedEval₂ (RingHom.id K) (fun _ ↦ (p ^ m : K)) (fun _ ↦ le_rfl) ht_le (gz j)) = ((p ^ m : ℕ) : K) • z.1 :=
      funext fun j ↦ by
        dsimp only [gz, R₁]
        rw [map_mul, restrictedEval₂_algebraMap]; simp only [X₀, restrictedEval₂_X, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_comm, Nat.cast_pow]
    have hsmul_le : ∀ j, ‖(((p ^ m : ℕ) : K) • z.1) j‖ ≤ r₀ := fun j ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Nat.cast_pow]; exact (mul_le_of_le_one_left (norm_nonneg _) (ht_le 0)).trans (z.2 j)
    have hsub_eval := restrictedEval₂_restrictedAnalyticSubst (RingHom.id K) (fun _ ↦ le_rfl) (fun _ ↦ (p ^ m : K)) ht_le gz hgz (L i)
    change restrictedEval₂ (RingHom.id K) (fun _ ↦ (p ^ m : K)) (fun _ ↦ le_rfl) ht_le (restrictedAnalyticSubst gz hgz (L i) - algebraMap K R₁ val * X₀) = 0
    dsimp only [R₁] at hsub_eval ⊢
    rw [map_sub, map_mul, restrictedEval₂_algebraMap, restrictedEval₂_X, RingHom.id_apply, hsub_eval,
      restrictedEval₂_arg_congr _ _ hgz_eval _ hsmul_le, hnat_smul (p ^ m) z hsmul_le, Nat.cast_pow, mul_comm val _, sub_self]
  have hH : H = 0 := eq_zero_of_eval_seq_zero H (fun m ↦ (p ^ m : K)) (fun m ↦ pow_ne_zero m (Nat.cast_ne_zero.mpr hp_pos.ne'))
    (fun m ↦ by simpa [norm_pow] using pow_le_one₀ (norm_nonneg _) hp_norm.le)
    (by simpa [tendsto_zero_iff_norm_tendsto_zero, norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp_norm) hH_zero
  have hc := congrArg (fun f : R₁ ↦ coeff (Finsupp.single 0 1) (f : MvPowerSeries (Fin 1) K)) (sub_eq_zero.mp hH)
  rw [coeff_restrictedAnalyticSubst] at hc
  have hR_coeff : coeff (Finsupp.single 0 1) ((algebraMap K R₁ val * X₀ : R₁) : MvPowerSeries (Fin 1) K) = val := by
    rw [Subring.coe_mul, coe_algebraMap_isRestrictedSubring]; simp [X₀]
  have hterm (α : Fin g →₀ ℕ) : coeff α (L i).1 * coeff (Finsupp.single 0 1) (∏ j, ((gz j : MvPowerSeries (Fin 1) K) ^ α j)) =
      if α.degree = 1 then coeff α (L i).1 * ∏ j, (z.1 j) ^ α j else 0 := by
    have hprod_gz : ∏ j, ((gz j : MvPowerSeries (Fin 1) K) ^ α j) = C (∏ j, (z.1 j) ^ α j) * X 0 ^ α.degree := by
      have hfac (j : Fin g) : (gz j : MvPowerSeries (Fin 1) K) ^ α j = C ((z.1 j) ^ α j) * X 0 ^ α j := by
        rw [Subring.coe_mul, coe_algebraMap_isRestrictedSubring, mul_pow, ← map_pow]
      simp_rw [hfac, Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
      rw [show (∑ j : Fin g, α j) = α.degree from (Finsupp.sum_fintype α (fun _ n ↦ n) (fun _ ↦ rfl)).symm]
    rw [hprod_gz, coeff_C_mul, coeff_X_pow]
    by_cases hdeg : α.degree = 1
    · simp [hdeg]
    · simp [hdeg, Ne.symm hdeg]
  simp_rw [hterm] at hc
  let S₁ : Finset (Fin g →₀ ℕ) := Finset.univ.image fun j : Fin g ↦ Finsupp.single j 1
  have hsupp : ∀ α ∉ S₁, (if α.degree = 1 then coeff α (L i).1 * ∏ j, (z.1 j) ^ α j else 0) = 0 := fun α hα ↦ by
    split_ifs with hdeg
    · exfalso; apply hα
      have hsum : ∑ j : Fin g, α j = 1 := (Finsupp.sum_fintype α (fun _ n ↦ n) (fun _ ↦ rfl)).symm.trans hdeg
      obtain ⟨j, _, hj_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
      have hj1 : α j = 1 := le_antisymm ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq hsum) (Nat.pos_of_ne_zero hj_pos)
      have hle := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j); rw [hsum, hj1] at hle
      have hother : ∀ k ≠ j, α k = 0 := fun k hkj ↦ Finset.sum_eq_zero_iff.mp (by omega : ∑ x ∈ Finset.univ.erase j, α x = 0) k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, Finsupp.ext fun k ↦ by by_cases h : k = j <;> simp [h, hj1, hother]⟩
    · rfl
  rw [tsum_eq_sum hsupp, Finset.sum_image (fun a _ b _ h ↦ Finsupp.single_left_injective one_ne_zero h), hR_coeff] at hc
  change val = (M *ᵥ z.1) i; rw [← hc, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [M, Finsupp.single_apply]

end AnalyticLinearity

section LinearSurjectivity

/-- If `v ↦ M *ᵥ v` is injective on a closed polydisc `‖z i‖ ≤ r₀` (`r₀ > 0`), then `M.det ≠ 0`
and a closed ball `‖w i‖ ≤ ε₁` lies in the image of that polydisc. -/
theorem exists_ball_subset_range_of_injective_mulVec {K : Type*} [NontriviallyNormedField K] {g : ℕ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (M : Matrix (Fin g) (Fin g) K)
    (hinj : ∀ z₁ z₂ : {z : Fin g → K // ∀ i, ‖z i‖ ≤ r₀}, M *ᵥ z₁.1 = M *ᵥ z₂.1 → z₁ = z₂) :
    M.det ≠ 0 ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ w : Fin g → K, (∀ i, ‖w i‖ ≤ ε₁) → ∃ z : Fin g → K, (∀ i, ‖z i‖ ≤ r₀) ∧ M *ᵥ z = w := by
  have hker : ∀ v : Fin g → K, M *ᵥ v = 0 → v = 0 := fun v hv ↦ by
    by_contra hv0
    let R : ℝ := 1 + ∑ i : Fin g, ‖v i‖; have hR : 0 < R := by positivity
    obtain ⟨t, ht0, ht_lt⟩ := NormedField.exists_norm_lt K (div_pos hr₀ hR)
    have htv : ∀ i, ‖(t • v) i‖ ≤ r₀ := fun i ↦ by
      have hle : ‖v i‖ ≤ R := (Finset.single_le_sum (fun j _ ↦ norm_nonneg (v j)) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
      calc ‖(t • v) i‖ = ‖t‖ * ‖v i‖ := by simp [norm_mul]
        _ ≤ (r₀ / R) * R := mul_le_mul ht_lt.le hle (norm_nonneg _) (div_pos hr₀ hR).le
        _ = r₀ := div_mul_cancel₀ _ hR.ne'
    have heq := congrArg Subtype.val (hinj ⟨t • v, htv⟩ ⟨0, fun _ ↦ by simp [hr₀.le]⟩ (by simp [Matrix.mulVec_smul, hv]))
    exact hv0 ((smul_eq_zero.mp heq).resolve_left (norm_pos_iff.mp ht0))
  have hdet : M.det ≠ 0 := by
    have hne : ¬ ∃ v ≠ 0, M *ᵥ v = 0 := fun ⟨v, hv, h⟩ ↦ hv (hker v h)
    rwa [Matrix.exists_mulVec_eq_zero_iff] at hne
  let B : ℝ := 1 + ∑ i : Fin g, ∑ j : Fin g, ‖M⁻¹ i j‖; have hB : 0 < B := by positivity
  refine ⟨hdet, r₀ / B, div_pos hr₀ hB, fun w hw ↦ ⟨M⁻¹ *ᵥ w, fun i ↦ ?_, ?_⟩⟩
  · have hsum_le : ∑ j : Fin g, ‖M⁻¹ i j‖ ≤ B :=
      (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    calc ‖(M⁻¹ *ᵥ w) i‖ = ‖∑ j, M⁻¹ i j * w j‖ := rfl
      _ ≤ ∑ j, ‖M⁻¹ i j * w j‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖M⁻¹ i j‖ * (r₀ / B) := Finset.sum_le_sum fun j _ ↦ (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hw j) (norm_nonneg _))
      _ ≤ B * (r₀ / B) := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hsum_le (div_pos hr₀ hB).le
      _ = r₀ := mul_div_cancel₀ _ hB.ne'
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

end LinearSurjectivity

end Lib.AlgebraicGeometry.Degeneration
