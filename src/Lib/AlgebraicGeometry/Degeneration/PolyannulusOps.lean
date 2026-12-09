module

public import Lib.AlgebraicGeometry.Degeneration.PadicTorusExp
public import Lib.AlgebraicGeometry.Degeneration.PolyannulusBoxGlue
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.AnalyticSubst
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Radius

/-! # Functorial `Polyannulus` Operations and 1D Multiplicative `log(1 + z)` / `exp(w) - 1` -/
@[expose] public section
noncomputable section
namespace Lib.AlgebraicGeometry.Degeneration
open Filter MvPowerSeries TauCeti.MvPowerSeries
open scoped Topology

section MapRingHom
namespace Polyannulus
variable {K L : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [IsUltrametricDist L] [CompleteSpace L] (ι : K →+* L) (hι : ∀ x, ‖ι x‖ = ‖x‖) {g : ℕ}
/-- Isometric base change `Polyannulus K g r →+* Polyannulus L g r` along an isometry `ι : K →+* L`. -/
def mapRingHom (r : PolyannulusRadii g) : Polyannulus K g r →+* Polyannulus L g r where
  toFun f := ⟨fun m ↦ ι (f.coeff m), f.tendsto_zero.congr fun m ↦ by rw [hι]⟩
  map_one' := ext fun m ↦ by simp only [← monomial_zero_one, monomial_coeff]; split_ifs <;> simp
  map_mul' f h := ext fun m ↦ by
    have hcont : Continuous ι := AddMonoidHomClass.continuous_of_bound ι 1 fun x ↦ by rw [one_mul, hι]
    simpa [mul_coeff, map_mul] using ((summable_mul_coeff f h m).hasSum.map ι.toAddMonoidHom hcont).tsum_eq.symm
  map_zero' := ext fun _ ↦ map_zero ι
  map_add' _ _ := ext fun _ ↦ map_add ι _ _
@[simp] theorem mapRingHom_coeff (r : PolyannulusRadii g) (f : Polyannulus K g r) (m : Fin g → ℤ) : (mapRingHom ι hι r f).coeff m = ι (f.coeff m) := rfl
theorem norm_mapRingHom (r : PolyannulusRadii g) (f : Polyannulus K g r) : ‖mapRingHom ι hι r f‖ = ‖f‖ := by simp only [norm_def, mapRingHom_coeff, hι]
@[simp] theorem mapRingHom_monomial (r : PolyannulusRadii g) (m : Fin g → ℤ) (c : K) : mapRingHom ι hι r (monomial r m c) = monomial r m (ι c) := by ext n; simp only [mapRingHom_coeff, monomial_coeff]; split_ifs <;> simp
theorem mapRingHom_restrict {r₁ r₂ : PolyannulusRadii g} (hle : r₁ ≤ r₂) (f : Polyannulus K g r₂) : mapRingHom ι hι r₁ (restrict hle f) = restrict hle (mapRingHom ι hι r₂ f) := rfl
theorem ideal_span_mapRingHom_eq_top (r : PolyannulusRadii g) {κ : Type*} (F : κ → Polyannulus K g r) (hF : Ideal.span (Set.range F) = ⊤) : Ideal.span (Set.range fun j ↦ mapRingHom ι hι r (F j)) = ⊤ := by
  change Ideal.span (Set.range (⇑(mapRingHom ι hι r) ∘ F)) = ⊤; rw [Set.range_comp, ← Ideal.map_span, hF, Ideal.map_top]
theorem eval_mapRingHom (r : PolyannulusRadii g) (x : Fin g → Lˣ) (hx : ∀ i, r.ρ i ≤ ‖(x i).val‖ ∧ ‖(x i).val‖ ≤ r.R i) (x₀ : Fin g → Kˣ) (hx₀_eq : ∀ i, (x i : L) = ι (x₀ i)) (f : Polyannulus K g r) :
    let hx₀ : ∀ i, r.ρ i ≤ ‖(x₀ i).val‖ ∧ ‖(x₀ i).val‖ ≤ r.R i := fun i ↦ by simpa [← hι (x₀ i : K), ← hx₀_eq i] using hx i
    eval r x hx (mapRingHom ι hι r f) = ι (eval r x₀ hx₀ f) := by
  intro hx₀; have hcont : Continuous ι := AddMonoidHomClass.continuous_of_bound ι 1 fun x ↦ by rw [one_mul, hι]
  have hchar (m : Fin g → ℤ) : (evalChar m x).val = ι (evalChar m x₀).val := by simp only [evalChar, ← Units.coeHom_apply, map_prod, map_zpow]; simp [hx₀_eq]
  rw [eval_apply, eval_apply]; change _ = ι.toAddMonoidHom _; rw [← ((summable_evalTerm r x₀ hx₀ f).hasSum.map ι.toAddMonoidHom hcont).tsum_eq]
  exact tsum_congr fun m ↦ by simp [Algebra.algebraMap_self, map_mul, hchar m]
end Polyannulus
end MapRingHom

section SliceAndEmbed
namespace Polyannulus

open Classical in
private lemma exists_finset_monomial_norm_sub_lt' {K : Type*} [NormedField K] {g : ℕ} {r : PolyannulusRadii g} (f : Polyannulus K g r) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset (Fin g → ℤ), ‖f - ∑ m ∈ s, monomial r m (f.coeff m)‖ < ε := by
  have hfin := f.finite_norm_coeff_mul_weight_ge (half_pos hε); refine ⟨hfin.toFinset, (norm_le_iff.mpr fun k ↦ ?_).trans_lt (half_lt_self hε)⟩
  have hsum (s : Finset (Fin g → ℤ)) : (∑ m ∈ s, monomial r m (f.coeff m)).coeff k = if k ∈ s then f.coeff k else 0 := by
    induction s using Finset.induction_on with | empty => simp | insert a t ha ih => rw [Finset.sum_insert ha, add_coeff, ih, monomial_coeff]; split_ifs <;> simp_all
  rw [sub_coeff, hsum hfin.toFinset]; split_ifs with hk; · simp [(half_pos hε).le]
  · rw [sub_zero]; exact (not_le.mp fun hge ↦ hk (hfin.mem_toFinset.mpr hge)).le

private lemma eq_of_bounded_linear_monomial {K A : Type*} [NormedField K] [NormedAddCommGroup A] [NormedSpace K A] [IsUltrametricDist A]
    {g : ℕ} {r : PolyannulusRadii g} (L₁ L₂ : Polyannulus K g r →ₗ[K] A) (hL₁ : ∀ f, ‖L₁ f‖ ≤ ‖f‖) (hL₂ : ∀ f, ‖L₂ f‖ ≤ ‖f‖)
    (hmon : ∀ m c, L₁ (monomial r m c) = L₂ (monomial r m c)) (f : Polyannulus K g r) : L₁ f = L₂ f := by
  refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)))
  obtain ⟨s, hs⟩ := exists_finset_monomial_norm_sub_lt' f hε; let fs := ∑ m ∈ s, monomial r m (f.coeff m)
  rw [show L₁ f - L₂ f = L₁ (f - fs) - L₂ (f - fs) by simp [fs, map_sub, map_sum, hmon], zero_add, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hL₁ _).trans hs.le) ((norm_neg _).trans_le ((hL₂ _).trans hs.le)))

theorem mul_eq_of_bounded_linear_monomial {K A : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [NormedCommRing A] [IsUltrametricDist A]
    [NormedAlgebra K A] {g : ℕ} {r : PolyannulusRadii g} (L : Polyannulus K g r →ₗ[K] A) (hL : ∀ f, ‖L f‖ ≤ ‖f‖)
    (hmul : ∀ m₁ m₂ c₁ c₂, L (monomial r m₁ c₁ * monomial r m₂ c₂) = L (monomial r m₁ c₁) * L (monomial r m₂ c₂)) (f h : Polyannulus K g r) : L (f * h) = L f * L h := by
  refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)))
  let M : ℝ := max 1 (max ‖f‖ ‖h‖); have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨s, hs⟩ := exists_finset_monomial_norm_sub_lt' f (lt_min zero_lt_one (div_pos hε hM))
  obtain ⟨t, ht⟩ := exists_finset_monomial_norm_sub_lt' h (lt_min zero_lt_one (div_pos hε hM))
  let fs := ∑ m ∈ s, monomial r m (f.coeff m); let hs_sum := ∑ n ∈ t, monomial r n (h.coeff n)
  have hbd {u fs_u : Polyannulus K g r} (hu : ‖u‖ ≤ M) (hsu : ‖u - fs_u‖ < min 1 (ε / M)) : ‖fs_u‖ ≤ M :=
    (show ‖fs_u‖ = ‖u + -(u - fs_u)‖ by congr 1; abel).trans_le ((IsUltrametricDist.norm_add_le_max u (-(u - fs_u))).trans
      (max_le hu ((norm_neg _).trans_le (hsu.le.trans ((min_le_left _ _).trans (le_max_left _ _))))))
  have hmul_st : L (fs * hs_sum) = L fs * L hs_sum := by simp only [fs, hs_sum, Finset.sum_mul, Finset.mul_sum, map_sum, hmul]
  rw [show L (f * h) - L f * L h = (L ((f - fs) * h) + L (fs * (h - hs_sum))) + (-(L (f - fs) * L hs_sum) + -(L f * L (h - hs_sum))) by simp only [map_sub, hmul_st, mul_sub, sub_mul]; abel, zero_add]
  have hb {x y : ℝ} (hx : x ≤ ε / M) (hy : y ≤ M) (hy0 : 0 ≤ y) : x * y ≤ ε := (mul_le_mul hx hy hy0 (div_pos hε hM).le).trans_eq (div_mul_cancel₀ _ hM.ne')
  have hfM : ‖f‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _); have hhM : ‖h‖ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  exact (IsUltrametricDist.norm_add_le_max _ _).trans <| max_le ((IsUltrametricDist.norm_add_le_max _ _).trans <| max_le
    ((hL _).trans ((norm_mul_le _ _).trans (hb (hs.le.trans (min_le_right _ _)) hhM (norm_nonneg _))))
    ((hL _).trans ((norm_mul_le _ _).trans (by rw [mul_comm]; exact hb (ht.le.trans (min_le_right _ _)) (hbd hfM hs) (norm_nonneg _)))))
    ((IsUltrametricDist.norm_add_le_max _ _).trans <| max_le
      (by rw [norm_neg]; exact (norm_mul_le _ _).trans (hb ((hL _).trans (hs.le.trans (min_le_right _ _))) ((hL _).trans (hbd hhM ht)) (norm_nonneg _)))
      (by rw [norm_neg, mul_comm]; exact (norm_mul_le _ _).trans (hb ((hL _).trans (ht.le.trans (min_le_right _ _))) ((hL f).trans hfM) (norm_nonneg _))))

def boundedAlgHom {K A : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [NormedCommRing A] [IsUltrametricDist A] [NormedAlgebra K A]
    {g : ℕ} {r : PolyannulusRadii g} (toFun : Polyannulus K g r → A) (hadd : ∀ f h, toFun (f + h) = toFun f + toFun h) (hsmul : ∀ (c : K) f, toFun (c • f) = c • toFun f)
    (hbd : ∀ f, ‖toFun f‖ ≤ ‖f‖) (h1 : toFun 1 = 1) (hmul : ∀ m₁ m₂ c₁ c₂, toFun (monomial r m₁ c₁ * monomial r m₂ c₂) = toFun (monomial r m₁ c₁) * toFun (monomial r m₂ c₂)) :
    Polyannulus K g r →ₐ[K] A :=
  let L : Polyannulus K g r →ₗ[K] A := { toFun := toFun, map_add' := hadd, map_smul' := hsmul }
  { toFun := toFun, map_one' := h1, map_mul' := mul_eq_of_bounded_linear_monomial L hbd hmul, map_zero' := L.map_zero, map_add' := hadd,
    commutes' := fun c ↦ by have hsm : c • (1 : Polyannulus K g r) = monomial r 0 c := by ext m; simp [← monomial_zero_one]
                            rw [algebraMap_eq_monomial, ← hsm, hsmul, h1, Algebra.algebraMap_eq_smul_one] }

section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ}

open Classical in omit [CompleteSpace K] in
theorem coordSlice_tendsto (i : Fin g) (f : Polyannulus K g (PolyannulusRadii.unit g)) :
    Tendsto (fun m : Fin 1 → ℤ ↦ ‖∑' n, if n i = m 0 then f.coeff n else 0‖ * polyannulusWeight (PolyannulusRadii.unit 1).ρ (PolyannulusRadii.unit 1).R m) cofinite (𝓝 0) :=
  Metric.tendsto_nhds.mpr fun ε hε ↦ by
    let S : Set (Fin g → ℤ) := {n | ε / 2 ≤ ‖f.coeff n‖}
    have hS : S.Finite := by simpa [PolyannulusRadii.unit, polyannulusWeight_one] using f.finite_norm_coeff_mul_weight_ge (half_pos hε)
    filter_upwards [(hS.toFinset.image fun n (_ : Fin 1) ↦ n i).finite_toSet.compl_mem_cofinite] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (polyannulusWeight_pos (PolyannulusRadii.unit 1).pos (PolyannulusRadii.unit 1).le m).le)]
    simp only [PolyannulusRadii.unit, polyannulusWeight_one, mul_one]; refine (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (half_pos hε).le fun n ↦ ?_).trans_lt (half_lt_self hε)
    split_ifs with hn; · exact (not_le.mp fun hge ↦ hm (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, hS.mem_toFinset.mpr hge, funext fun j ↦ by fin_cases j; exact hn⟩))).le
    · simp [(half_pos hε).le]

def coordSliceFun (i : Fin g) (f : Polyannulus K g (PolyannulusRadii.unit g)) : Polyannulus K 1 (PolyannulusRadii.unit 1) :=
  ⟨fun m ↦ ∑' n, if n i = m 0 then f.coeff n else 0, coordSlice_tendsto i f⟩

omit [CompleteSpace K] in
theorem coordSliceFun_monomial (i : Fin g) (n : Fin g → ℤ) (c : K) :
    coordSliceFun i (monomial (PolyannulusRadii.unit g) n c) = monomial (PolyannulusRadii.unit 1) (fun _ ↦ n i) c := by
  ext m; change (∑' a, if a i = m 0 then (monomial (PolyannulusRadii.unit g) n c).coeff a else 0) = _; rw [monomial_coeff]; split_ifs with hm
  · rw [hm, tsum_eq_single n (fun a ha ↦ by simp [ha])]; simp
  · have h0 (a : Fin g → ℤ) : (if a i = m 0 then (monomial (PolyannulusRadii.unit g) n c).coeff a else 0) = 0 := by
      rw [monomial_coeff]; by_cases ha : a = n; · subst ha; rw [ite_eq_right fun h ↦ hm (funext fun j ↦ by fin_cases j; exact h.symm)]
      · simp [ha]
    rw [show (fun a ↦ if a i = m 0 then (monomial (PolyannulusRadii.unit g) n c).coeff a else 0) = fun _ ↦ 0 from funext h0]; simp

theorem norm_coordSliceFun_le (i : Fin g) (f : Polyannulus K g (PolyannulusRadii.unit g)) : ‖coordSliceFun i f‖ ≤ ‖f‖ := norm_le_iff.mpr fun m ↦ by
  change ‖∑' n, if n i = m 0 then f.coeff n else 0‖ * polyannulusWeight _ _ m ≤ ‖f‖; simp only [PolyannulusRadii.unit, polyannulusWeight_one, mul_one]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg f) fun n ↦ ?_
  by_cases hn : n i = m 0; · rw [ite_eq_left hn]; simpa [PolyannulusRadii.unit, polyannulusWeight_one] using norm_coeff_mul_weight_le f n
  · rw [ite_eq_right hn, norm_zero]; exact norm_nonneg f

/-- Coordinate slice `T^1 ↪ T^g` sending `X_j ↦ 1` (`j ≠ i`) and `X_i ↦ X_0`. -/
def coordSlice (i : Fin g) : Polyannulus K g (PolyannulusRadii.unit g) →ₐ[K] Polyannulus K 1 (PolyannulusRadii.unit 1) :=
  boundedAlgHom (coordSliceFun i)
    (fun f h ↦ ext fun m ↦ by
      have hs (p : Polyannulus K g (PolyannulusRadii.unit g)) : Summable fun n ↦ if n i = m 0 then p.coeff n else 0 :=
        NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| squeeze_zero_norm (a := fun n ↦ ‖p.coeff n‖)
          (fun n ↦ by by_cases hn : n i = m 0 <;> simp [hn]) (by simpa [PolyannulusRadii.unit, polyannulusWeight_one] using p.tendsto_zero)
      change ∑' n, (if n i = m 0 then (f + h).coeff n else 0) = _
      rw [show (fun n ↦ if n i = m 0 then (f + h).coeff n else 0) = fun n ↦ (if n i = m 0 then f.coeff n else 0) + (if n i = m 0 then h.coeff n else 0) from
        funext fun n ↦ by split_ifs <;> simp [add_coeff], (hs f).tsum_add (hs h)]; rfl)
    (fun c f ↦ ext fun m ↦ by
      change ∑' n, (if n i = m 0 then (c • f).coeff n else 0) = _
      rw [show (fun n ↦ if n i = m 0 then (c • f).coeff n else 0) = fun n ↦ c * (if n i = m 0 then f.coeff n else 0) from
        funext fun n ↦ by split_ifs <;> simp [smul_coeff], tsum_mul_left]; rfl)
    (norm_coordSliceFun_le i) (by rw [← monomial_zero_one, coordSliceFun_monomial]; rfl)
    (fun m₁ m₂ c₁ c₂ ↦ by rw [monomial_mul, coordSliceFun_monomial, coordSliceFun_monomial, coordSliceFun_monomial, monomial_mul]; rfl)

@[simp] theorem coordSlice_monomial (i : Fin g) (n : Fin g → ℤ) (c : K) : coordSlice i (monomial (PolyannulusRadii.unit g) n c) = monomial (PolyannulusRadii.unit 1) (fun _ ↦ n i) c := coordSliceFun_monomial i n c
theorem norm_coordSlice_le (i : Fin g) (f : Polyannulus K g (PolyannulusRadii.unit g)) : ‖coordSlice i f‖ ≤ ‖f‖ := norm_coordSliceFun_le i f

theorem eval_coordSlice (i : Fin g) (t : Kˣ) (ht : ‖(t : K)‖ = 1) (f : Polyannulus K g (PolyannulusRadii.unit g)) :
    let ht₁ : ∀ j : Fin 1, (PolyannulusRadii.unit 1).ρ j ≤ ‖(t : K)‖ ∧ ‖(t : K)‖ ≤ (PolyannulusRadii.unit 1).R j := fun _ ↦ ⟨ht.ge, ht.le⟩
    let htg : ∀ j : Fin g, (PolyannulusRadii.unit g).ρ j ≤ ‖(Function.update (1 : Fin g → Kˣ) i t j : K)‖ ∧ ‖(Function.update (1 : Fin g → Kˣ) i t j : K)‖ ≤ (PolyannulusRadii.unit g).R j :=
      fun j ↦ by by_cases hj : j = i <;> simp [PolyannulusRadii.unit, hj, ht]
    eval (PolyannulusRadii.unit 1) (fun _ ↦ t) ht₁ (coordSlice i f) = eval (PolyannulusRadii.unit g) (Function.update (1 : Fin g → Kˣ) i t) htg f := by
  intro ht₁ htg
  refine eq_of_bounded_linear_monomial ((eval (PolyannulusRadii.unit 1) (fun _ ↦ t) ht₁).toLinearMap.comp (coordSlice i).toLinearMap)
    (eval (PolyannulusRadii.unit g) (Function.update (1 : Fin g → Kˣ) i t) htg).toLinearMap (fun h ↦ (norm_eval_le _ _ ht₁ _).trans (norm_coordSlice_le i h)) (fun h ↦ norm_eval_le _ _ htg h) (fun m c ↦ ?_) f
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, coordSlice_monomial, eval_monomial, evalChar, Fin.prod_univ_one]
  exact congrArg (algebraMap K K c * ·) (congrArg Units.val ((Finset.prod_eq_single i (fun j _ hj ↦ by simp [Function.update_of_ne hj]) (fun hm ↦ (hm (Finset.mem_univ i)).elim)).trans (by simp)).symm)

private lemma coordEmbed_weight_le (i : Fin g) (r₁ : PolyannulusRadii 1) (r : PolyannulusRadii g) (hr : r₁.ρ 0 ≤ r.ρ i ∧ r.R i ≤ r₁.R 0)
    {n : Fin g → ℤ} (hn : ∀ j ≠ i, n j = 0) : polyannulusWeight r.ρ r.R n ≤ polyannulusWeight r₁.ρ r₁.R (fun _ ↦ n i) := by
  rw [polyannulusWeight, Finset.prod_eq_single i (fun j _ hj ↦ by simp [hn j hj]) (fun hm ↦ (hm (Finset.mem_univ i)).elim), polyannulusWeight, Fin.prod_univ_one]
  by_cases hni : 0 ≤ n i
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n i = k := ⟨(n i).toNat, (Int.toNat_of_nonneg hni).symm⟩
    rw [ite_eq_left hni, ite_eq_left hni, hk, zpow_natCast, zpow_natCast]; exact pow_le_pow_left₀ ((r₁.pos 0).le.trans (hr.1.trans (r.le i))) hr.2 k
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n i = -(k : ℤ) := ⟨(-(n i)).toNat, by have := Int.toNat_of_nonneg (show 0 ≤ -n i by omega); omega⟩
    rw [ite_eq_right hni, ite_eq_right hni, hk, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]; exact inv_anti₀ (pow_pos (r₁.pos 0) k) (pow_le_pow_left₀ (r₁.pos 0).le hr.1 k)

open Classical in omit [IsUltrametricDist K] [CompleteSpace K] in
theorem coordEmbed_tendsto (i : Fin g) (r₁ : PolyannulusRadii 1) (r : PolyannulusRadii g) (hr : r₁.ρ 0 ≤ r.ρ i ∧ r.R i ≤ r₁.R 0) (f : Polyannulus K 1 r₁) :
    Tendsto (fun n ↦ ‖if ∀ j ≠ i, n j = 0 then f.coeff (fun _ ↦ n i) else 0‖ * polyannulusWeight r.ρ r.R n) cofinite (𝓝 0) :=
  Metric.tendsto_nhds.mpr fun ε hε ↦ by
    have hfin := f.finite_norm_coeff_mul_weight_ge hε
    filter_upwards [(hfin.toFinset.image fun m ↦ Pi.single i (m 0)).finite_toSet.compl_mem_cofinite] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (polyannulusWeight_pos r.pos r.le n).le)]
    by_cases hsup : ∀ j ≠ i, n j = 0
    · rw [ite_eq_left hsup]; refine lt_of_not_ge fun hge ↦ hn (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨fun _ ↦ n i, hfin.mem_toFinset.mpr
        (hge.trans (mul_le_mul_of_nonneg_left (coordEmbed_weight_le i r₁ r hr hsup) (norm_nonneg _))), funext fun j ↦ by by_cases hj : j = i <;> simp [hj, hsup]⟩))
    · rw [ite_eq_right hsup, norm_zero, zero_mul]; exact hε

def coordEmbedFun (i : Fin g) (r₁ : PolyannulusRadii 1) (r : PolyannulusRadii g) (hr : r₁.ρ 0 ≤ r.ρ i ∧ r.R i ≤ r₁.R 0) (f : Polyannulus K 1 r₁) : Polyannulus K g r :=
  ⟨fun n ↦ if ∀ j ≠ i, n j = 0 then f.coeff (fun _ ↦ n i) else 0, coordEmbed_tendsto i r₁ r hr f⟩

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem coordEmbedFun_monomial (i : Fin g) (r₁ : PolyannulusRadii 1) (r : PolyannulusRadii g) (hr : r₁.ρ 0 ≤ r.ρ i ∧ r.R i ≤ r₁.R 0) (m : Fin 1 → ℤ) (c : K) :
    coordEmbedFun i r₁ r hr (monomial r₁ m c) = monomial r (Pi.single i (m 0)) c := by
  ext n; change (if ∀ j ≠ i, n j = 0 then (monomial r₁ m c).coeff (fun _ ↦ n i) else 0) = (monomial r (Pi.single i (m 0)) c).coeff n
  by_cases h : n = Pi.single i (m 0); · subst h; simp [funext_iff, Fin.forall_fin_one]
  · simp only [monomial_coeff, ite_eq_right h]; split_ifs with h1 h2; · exact (h (funext fun j ↦ by by_cases hj : j = i <;> simp [hj, h1, congrFun h2 0])).elim
    · rfl
    · rfl

theorem norm_coordEmbedFun_le (i : Fin g) (r₁ : PolyannulusRadii 1) (r : PolyannulusRadii g) (hr : r₁.ρ 0 ≤ r.ρ i ∧ r.R i ≤ r₁.R 0) (f : Polyannulus K 1 r₁) :
    ‖coordEmbedFun i r₁ r hr f‖ ≤ ‖f‖ := norm_le_iff.mpr fun n ↦ by
  change ‖if ∀ j ≠ i, n j = 0 then f.coeff (fun _ ↦ n i) else 0‖ * polyannulusWeight r.ρ r.R n ≤ ‖f‖
  by_cases hsup : ∀ j ≠ i, n j = 0; · rw [ite_eq_left hsup]; exact (mul_le_mul_of_nonneg_left (coordEmbed_weight_le i r₁ r hr hsup) (norm_nonneg _)).trans (norm_coeff_mul_weight_le f _)
  · rw [ite_eq_right hsup, norm_zero, zero_mul]; exact norm_nonneg f

/-- Coordinate projection `T^g → T^1` sending `X_0 ↦ X_i`. -/
def coordEmbed (i : Fin g) (r₁ : PolyannulusRadii 1) (r : PolyannulusRadii g) (hr : r₁.ρ 0 ≤ r.ρ i ∧ r.R i ≤ r₁.R 0) : Polyannulus K 1 r₁ →ₐ[K] Polyannulus K g r :=
  boundedAlgHom (coordEmbedFun i r₁ r hr)
    (fun (f h : Polyannulus K 1 r₁) ↦ ext fun n ↦ by
      change (coordEmbedFun i r₁ r hr (f + h)).coeff n = (coordEmbedFun i r₁ r hr f + coordEmbedFun i r₁ r hr h).coeff n
      rw [add_coeff]; dsimp only [coordEmbedFun]; rw [add_coeff]; by_cases hs : ∀ j ≠ i, n j = 0
      · rw [ite_eq_left hs, ite_eq_left hs, ite_eq_left hs]
      · rw [ite_eq_right hs, ite_eq_right hs, ite_eq_right hs, add_zero])
    (fun (c : K) (f : Polyannulus K 1 r₁) ↦ ext fun n ↦ by
      change (coordEmbedFun i r₁ r hr (c • f)).coeff n = (c • coordEmbedFun i r₁ r hr f).coeff n
      rw [smul_coeff]; dsimp only [coordEmbedFun]; rw [smul_coeff]; by_cases hs : ∀ j ≠ i, n j = 0
      · rw [ite_eq_left hs, ite_eq_left hs]
      · rw [ite_eq_right hs, ite_eq_right hs, mul_zero])
    (norm_coordEmbedFun_le i r₁ r hr) (by rw [← monomial_zero_one, coordEmbedFun_monomial]; simp [monomial_zero_one])
    (fun m₁ m₂ c₁ c₂ ↦ by rw [monomial_mul, coordEmbedFun_monomial, coordEmbedFun_monomial, coordEmbedFun_monomial, monomial_mul, Pi.add_apply, Pi.single_add])
@[simp] theorem coordEmbed_monomial (i : Fin g) (r₁ : PolyannulusRadii 1) (r : PolyannulusRadii g) (hr : r₁.ρ 0 ≤ r.ρ i ∧ r.R i ≤ r₁.R 0) (m : Fin 1 → ℤ) (c : K) : coordEmbed i r₁ r hr (monomial r₁ m c) = monomial r (Pi.single i (m 0)) c := coordEmbedFun_monomial i r₁ r hr m c
theorem norm_coordEmbed_le (i : Fin g) (r₁ : PolyannulusRadii 1) (r : PolyannulusRadii g) (hr : r₁.ρ 0 ≤ r.ρ i ∧ r.R i ≤ r₁.R 0) (f : Polyannulus K 1 r₁) : ‖coordEmbed i r₁ r hr f‖ ≤ ‖f‖ := norm_coordEmbedFun_le i r₁ r hr f
theorem coordSlice_comp_coordEmbed (i : Fin g) : (coordSlice i).comp (coordEmbed i (PolyannulusRadii.unit 1) (PolyannulusRadii.unit g) (by simp [PolyannulusRadii.unit])) = AlgHom.id K (Polyannulus K 1 (PolyannulusRadii.unit 1)) := by
  have hu : (PolyannulusRadii.unit 1).ρ 0 ≤ (PolyannulusRadii.unit g).ρ i ∧ (PolyannulusRadii.unit g).R i ≤ (PolyannulusRadii.unit 1).R 0 := by simp [PolyannulusRadii.unit]
  exact AlgHom.ext fun f ↦ eq_of_bounded_linear_monomial ((coordSlice i).comp (coordEmbed i _ _ hu)).toLinearMap (AlgHom.id K _).toLinearMap (fun h ↦ (norm_coordSlice_le i _).trans (norm_coordEmbed_le i _ _ hu h)) (fun _ ↦ le_rfl)
    (fun m c ↦ by simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.id_apply, coordEmbed_monomial, coordSlice_monomial]; congr 1; ext j; fin_cases j; simp) f
theorem eval_coordEmbed (i : Fin g) (r₁ : PolyannulusRadii 1) (r : PolyannulusRadii g) (hr : r₁.ρ 0 ≤ r.ρ i ∧ r.R i ≤ r₁.R 0) (x : Fin g → Kˣ) (hx : ∀ j, r.ρ j ≤ ‖(x j).val‖ ∧ ‖(x j).val‖ ≤ r.R j) (f : Polyannulus K 1 r₁) :
    let hxi : ∀ j : Fin 1, r₁.ρ j ≤ ‖(x i).val‖ ∧ ‖(x i).val‖ ≤ r₁.R j := fun j ↦ by fin_cases j; exact ⟨hr.1.trans (hx i).1, (hx i).2.trans hr.2⟩
    eval r x hx (coordEmbed i r₁ r hr f) = eval r₁ (fun _ ↦ x i) hxi f := by
  intro hxi; refine eq_of_bounded_linear_monomial ((eval r x hx).comp (coordEmbed i r₁ r hr)).toLinearMap (eval r₁ (fun _ ↦ x i) hxi).toLinearMap (fun h ↦ (norm_eval_le r x hx _).trans (norm_coordEmbed_le i r₁ r hr h)) (fun h ↦ norm_eval_le r₁ _ hxi h) (fun m c ↦ ?_) f
  simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, coordEmbed_monomial, eval_monomial, evalChar]; congr 1
  exact congrArg Units.val ((Finset.prod_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (fun hm ↦ (hm (Finset.mem_univ i)).elim)).trans (by simp))
end
end Polyannulus
end SliceAndEmbed

section BoxTranslation
theorem unitBox_zero_scale_eq {K : Type*} [NormedField K] {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {g : ℕ} {π₁ : Kˣ} (hπ₁ : ‖(π₁ : K)‖ = q) (k : Fin g → ℤ) :
    (unitBox q hq0 hq1 (0 : Fin g → ℤ)).scale (fun i ↦ ‖((π₁ ^ k i : Kˣ) : K)‖) (fun i ↦ norm_pos_iff.mpr (π₁ ^ k i).ne_zero) = unitBox q hq0 hq1 k := by
  ext i <;> simp [PolyannulusRadii.scale, unitBox, boxRadii, Units.val_zpow_eq_zpow_val, hπ₁, zpow_add_one₀ hq0.ne']
namespace Polyannulus
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ}
/-- Isometric `K`-algebra equivalence translating `r` to `r.scale ‖a‖` (`f ↦ (x ↦ f(a⁻¹ * x))`). -/
def scaleEquiv (a : Fin g → Kˣ) (r : PolyannulusRadii g) : Polyannulus K g r ≃ₐ[K] Polyannulus K g (r.scale (fun i ↦ ‖(a i : K)‖) fun i ↦ norm_pos_iff.mpr (a i).ne_zero) := (translate a r).symm
theorem norm_scaleEquiv (a : Fin g → Kˣ) (r : PolyannulusRadii g) (f : Polyannulus K g r) : ‖scaleEquiv a r f‖ = ‖f‖ := ((norm_translate a r ((translate a r).symm f)).symm).trans (congrArg norm ((translate a r).apply_symm_apply f))
theorem eval_scaleEquiv (a : Fin g → Kˣ) (r : PolyannulusRadii g) (x : Fin g → Kˣ)
    (hx : ∀ i, (r.scale (fun i ↦ ‖(a i : K)‖) fun i ↦ norm_pos_iff.mpr (a i).ne_zero).ρ i ≤ ‖(x i).val‖ ∧ ‖(x i).val‖ ≤ (r.scale (fun i ↦ ‖(a i : K)‖) fun i ↦ norm_pos_iff.mpr (a i).ne_zero).R i) (f : Polyannulus K g r) :
    let hx' : ∀ i, r.ρ i ≤ ‖((a⁻¹ * x) i).val‖ ∧ ‖((a⁻¹ * x) i).val‖ ≤ r.R i := fun i ↦ by
      have ha : 0 < ‖(a i : K)‖ := norm_pos_iff.mpr (a i).ne_zero; simpa [PolyannulusRadii.scale, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, inv_mul_le_iff₀ ha, le_inv_mul_iff₀ ha] using hx i
    eval _ x hx (scaleEquiv a r f) = eval r (a⁻¹ * x) hx' f := by
  intro hx'; have h1 := eval_translate a r (a⁻¹ * x) hx' (scaleEquiv a r f); have hfix : (fun i ↦ Units.map (algebraMap K K : K →* K) (a i) * (a⁻¹ * x) i) = x := funext fun i ↦ by simp
  rw [show translate a r (scaleEquiv a r f) = f from (translate a r).apply_symm_apply f] at h1
  have hcongr (x₁ x₂ : Fin g → Kˣ) (hx₁ : ∀ i, (r.scaleUnits a).ρ i ≤ ‖(x₁ i).val‖ ∧ ‖(x₁ i).val‖ ≤ (r.scaleUnits a).R i) (hx₂ : ∀ i, (r.scaleUnits a).ρ i ≤ ‖(x₂ i).val‖ ∧ ‖(x₂ i).val‖ ≤ (r.scaleUnits a).R i) (h : x₁ = x₂) : eval (r.scaleUnits a) x₁ hx₁ (scaleEquiv a r f) = eval (r.scaleUnits a) x₂ hx₂ (scaleEquiv a r f) := by subst h; rfl
  exact (hcongr _ _ _ _ hfix.symm).trans h1.symm
theorem scaleEquiv_restrict (a : Fin g → Kˣ) {r₁ r₂ : PolyannulusRadii g} (h : r₁ ≤ r₂) (f : Polyannulus K g r₂) : restrict (fun i ↦ ⟨mul_le_mul_of_nonneg_left (h i).1 (norm_nonneg _), mul_le_mul_of_nonneg_left (h i).2 (norm_nonneg _)⟩) (scaleEquiv a r₂ f) = scaleEquiv a r₁ (restrict h f) := rfl
theorem ideal_span_scaleEquiv_eq_top (a : Fin g → Kˣ) (r : PolyannulusRadii g) {ι : Type*} (F : ι → Polyannulus K g r) (hF : Ideal.span (Set.range F) = ⊤) : Ideal.span (Set.range fun j ↦ scaleEquiv a r (F j)) = ⊤ := by
  change Ideal.span (Set.range (⇑(scaleEquiv a r).toAlgHom.toRingHom ∘ F)) = ⊤; rw [Set.range_comp, ← Ideal.map_span, hF, Ideal.map_top]
end Polyannulus
end BoxTranslation

section OneDimMulLogExp
universe u v
/-- The 1D restricted formal logarithm series `log(1 + T)` at radius `torusExpRadius K 1`. -/
def torusLogSeries (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ torusExpRadius K 1) :=
  ⟨(mulCommFormalGroupLaw K 1).formalLog 0, isRestricted_of_le ((((mulCommFormalGroupLaw K 1).exists_isRestricted_formalLog_and_formalExp.{u, u}
    ⟨1, zero_lt_one, isRestricted_mulCommFormalGroupLaw K 1⟩).choose_spec.choose_spec.choose) 0) (fun _ ↦ torusExpRadius_pos.le) (fun _ ↦ torusExpRadius_le_choose)⟩

private lemma norm_torusLogSeries_le {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] : ‖torusLogSeries K‖ ≤ torusExpRadius K 1 := by
  let hEx := (mulCommFormalGroupLaw K 1).exists_isRestricted_formalLog_and_formalExp.{u, u} ⟨1, zero_lt_one, isRestricted_mulCommFormalGroupLaw K 1⟩
  let ε := hEx.choose; obtain ⟨hε, hlog, _, _, hrest⟩ := hEx.choose_spec; have hεF : Fact (0 < ε) := ⟨hε⟩; obtain ⟨hlog_norm, _, _⟩ := @hrest hεF
  have : ∀ j : Fin 1, Fact (0 < (fun _ : Fin 1 ↦ ε) j) := fun _ ↦ hεF; rw [norm_le_iff]; intro α
  by_cases hα : α = 0; · subst hα; simp [torusLogSeries, coeff_zero_eq_constantCoeff_apply, (mulCommFormalGroupLaw K 1).formalLog_constantCoeff, torusExpRadius_pos.le]
  · have hα0 : 1 ≤ α 0 := Nat.pos_of_ne_zero fun h0 ↦ hα (Finsupp.ext fun j ↦ by fin_cases j; exact h0)
    have hc_ε := (norm_coeff_mul_prod_le ⟨(mulCommFormalGroupLaw K 1).formalLog 0, hlog 0⟩ α).trans (hlog_norm 0); rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_one] at hc_ε ⊢
    calc ‖coeff α ((mulCommFormalGroupLaw K 1).formalLog 0)‖ * torusExpRadius K 1 ^ α 0 = (‖coeff α ((mulCommFormalGroupLaw K 1).formalLog 0)‖ * ε ^ α 0) * (torusExpRadius K 1 / ε) ^ α 0 := by rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hε.ne']
      _ ≤ ε * (torusExpRadius K 1 / ε) := mul_le_mul hc_ε ((pow_le_pow_of_le_one (div_nonneg torusExpRadius_pos.le hε.le) ((div_le_one hε).mpr torusExpRadius_le_choose) hα0).trans_eq (pow_one _)) (pow_nonneg (div_nonneg torusExpRadius_pos.le hε.le) _) hε.le
      _ = torusExpRadius K 1 := mul_div_cancel₀ _ hε.ne'

section AlgebraLogExp
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
variable {B : Type v} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B]

theorem norm_algMap_le {K : Type u} {B : Type v} [NormedField K] [NormedCommRing B] [NormOneClass B] [NormedAlgebra K B] (c : K) : ‖algebraMap K B c‖ ≤ ‖c‖ := by
  rw [Algebra.algebraMap_eq_smul_one]; exact (norm_smul_le c (1 : B)).trans_eq (by simp)

/-- 1D multiplicative formal logarithm `log(1 + z)` on any complete ultrametric Banach `K`-algebra `B`. -/
def mulLog1p (z : B) (hz : ‖z‖ ≤ torusExpRadius K 1) : B := restrictedEval₂ (algebraMap K B) (fun _ ↦ z) norm_algMap_le (fun _ ↦ hz) (torusLogSeries K)
/-- 1D multiplicative formal exponential `exp(w) - 1` on any complete ultrametric Banach `K`-algebra `B`. -/
def mulExp1m (w : B) (hw : ‖w‖ ≤ torusExpRadius K 1) : B := restrictedEval₂ (algebraMap K B) (fun _ ↦ w) norm_algMap_le (fun _ ↦ hw) (torusExpSeries K 1 0)

omit [CompleteSpace K] [CharZero K] in
private lemma restrictedEval₂_congr_radius {r₁ r₂ : ℝ} {f : MvPowerSeries (Fin 1) K} {hf₁ : IsRestricted (fun _ : Fin 1 ↦ r₁) f} {hf₂ : IsRestricted (fun _ : Fin 1 ↦ r₂) f}
    (u v : Fin 1 → B) (hu : ∀ j, ‖u j‖ ≤ r₁) (hv : ∀ j, ‖v j‖ ≤ r₂) (huv : u = v) : restrictedEval₂ (algebraMap K B) u norm_algMap_le hu ⟨f, hf₁⟩ = restrictedEval₂ (algebraMap K B) v norm_algMap_le hv ⟨f, hf₂⟩ := by subst huv; simp only [restrictedEval₂_apply]

private lemma norm_restrictedEval₂_oneDim_le (S : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ torusExpRadius K 1)) (hS0 : constantCoeff S.1 = 0) (hS_norm : ‖S‖ ≤ torusExpRadius K 1)
    {z : B} (hz : ‖z‖ ≤ torusExpRadius K 1) {r : ℝ} (hzr : ‖z‖ ≤ r) (hr : r ≤ torusExpRadius K 1) : ‖restrictedEval₂ (algebraMap K B) (fun _ ↦ z) norm_algMap_le (fun _ ↦ hz) S‖ ≤ r := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hzr; rw [← (hasSum_restrictedEval₂ (algebraMap K B) (fun _ ↦ z) norm_algMap_le (fun _ ↦ hz) S).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hr0 fun α ↦ ?_
  by_cases hα : α = 0; · subst hα; simp [TauCeti.Huber.weightedEvalTerm_def, coeff_zero_eq_constantCoeff_apply, hS0, hr0]
  · have hα0 : 1 ≤ α 0 := Nat.pos_of_ne_zero fun h0 ↦ hα (Finsupp.ext fun j ↦ by fin_cases j; exact h0)
    have ht1 : ‖TauCeti.Huber.weightedEvalTerm (algebraMap K B) (fun _ ↦ z) S.1 α‖ ≤ ‖coeff α S.1‖ * r ^ α 0 := by
      rw [TauCeti.Huber.weightedEvalTerm_def, Fin.prod_univ_one]; exact (norm_mul_le _ _).trans (mul_le_mul (norm_algMap_le _) ((norm_pow_le' _ hα0).trans (pow_le_pow_left₀ (norm_nonneg _) hzr _)) (norm_nonneg _) (norm_nonneg _))
    have hc_le : ‖coeff α S.1‖ * torusExpRadius K 1 ^ α 0 ≤ torusExpRadius K 1 := by have := (norm_coeff_mul_prod_le S α).trans hS_norm; rwa [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_one] at this
    calc _ ≤ ‖coeff α S.1‖ * r ^ α 0 := ht1
      _ = (‖coeff α S.1‖ * torusExpRadius K 1 ^ α 0) * (r / torusExpRadius K 1) ^ α 0 := by rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ torusExpRadius_pos.ne']
      _ ≤ torusExpRadius K 1 * (r / torusExpRadius K 1) := mul_le_mul hc_le ((pow_le_pow_of_le_one (div_nonneg hr0 torusExpRadius_pos.le) ((div_le_one torusExpRadius_pos).mpr hr) hα0).trans_eq (pow_one _)) (pow_nonneg (div_nonneg hr0 torusExpRadius_pos.le) _) torusExpRadius_pos.le
      _ = r := mul_div_cancel₀ _ torusExpRadius_pos.ne'

theorem norm_mulLog1p_le_of_le {z : B} (hz : ‖z‖ ≤ torusExpRadius K 1) {r : ℝ} (hzr : ‖z‖ ≤ r) (hr : r ≤ torusExpRadius K 1) : ‖mulLog1p z hz‖ ≤ r := norm_restrictedEval₂_oneDim_le _ ((mulCommFormalGroupLaw K 1).formalLog_constantCoeff 0) norm_torusLogSeries_le hz hzr hr
theorem norm_mulLog1p_le_norm (z : B) (hz : ‖z‖ ≤ torusExpRadius K 1) : ‖mulLog1p z hz‖ ≤ ‖z‖ := norm_mulLog1p_le_of_le hz le_rfl hz
theorem norm_mulLog1p_le (z : B) (hz : ‖z‖ ≤ torusExpRadius K 1) : ‖mulLog1p z hz‖ ≤ torusExpRadius K 1 := (norm_mulLog1p_le_norm z hz).trans hz
theorem norm_mulExp1m_le_of_le {w : B} (hw : ‖w‖ ≤ torusExpRadius K 1) {r : ℝ} (hwr : ‖w‖ ≤ r) (hr : r ≤ torusExpRadius K 1) : ‖mulExp1m w hw‖ ≤ r := norm_restrictedEval₂_oneDim_le _ (torusExpSeries_constantCoeff 0) (norm_torusExpSeries_le 0) hw hwr hr
theorem norm_mulExp1m_le_norm (w : B) (hw : ‖w‖ ≤ torusExpRadius K 1) : ‖mulExp1m w hw‖ ≤ ‖w‖ := norm_mulExp1m_le_of_le hw le_rfl hw
theorem norm_mulExp1m_le (w : B) (hw : ‖w‖ ≤ torusExpRadius K 1) : ‖mulExp1m w hw‖ ≤ torusExpRadius K 1 := (norm_mulExp1m_le_norm w hw).trans hw
@[simp] theorem mulLog1p_zero : mulLog1p (K := K) (0 : B) (by simp [torusExpRadius_pos.le]) = 0 := norm_eq_zero.mp (le_antisymm (by simpa using norm_mulLog1p_le_norm (K := K) (0 : B) (by simp [torusExpRadius_pos.le])) (norm_nonneg _))
@[simp] theorem mulExp1m_zero : mulExp1m (K := K) (0 : B) (by simp [torusExpRadius_pos.le]) = 0 := norm_eq_zero.mp (le_antisymm (by simpa using norm_mulExp1m_le_norm (K := K) (0 : B) (by simp [torusExpRadius_pos.le])) (norm_nonneg _))

private lemma restrictedEval₂_subst_id {ε : ℝ} [Fact (0 < ε)] (hεle : torusExpRadius K 1 ≤ ε) (f g : Fin 1 → MvPowerSeries (Fin 1) K)
    (hf : ∀ i, IsRestricted (fun _ ↦ ε) (f i)) (hg : IsRestricted (fun _ ↦ ε) (g 0)) (hfn : ∀ i, ‖(⟨f i, hf i⟩ : IsRestricted.subring (fun _ : Fin 1 ↦ ε))‖ ≤ ε)
    (hfc : ∀ i, constantCoeff (f i) = 0) (hsub : (g 0).subst f = X 0) (hf₁ : IsRestricted (fun _ ↦ torusExpRadius K 1) (f 0))
    (hg₁ : IsRestricted (fun _ ↦ torusExpRadius K 1) (g 0)) {z : B} (hz : ‖z‖ ≤ torusExpRadius K 1)
    (hw : ‖restrictedEval₂ (algebraMap K B) (fun _ ↦ z) norm_algMap_le (fun _ ↦ hz) ⟨f 0, hf₁⟩‖ ≤ torusExpRadius K 1) :
    restrictedEval₂ (algebraMap K B) (fun _ ↦ restrictedEval₂ (algebraMap K B) (fun _ ↦ z) norm_algMap_le (fun _ ↦ hz) ⟨f 0, hf₁⟩) norm_algMap_le (fun _ ↦ hw) ⟨g 0, hg₁⟩ = z := by
  have hz_ε : ‖z‖ ≤ ε := hz.trans hεle
  have h1 := restrictedEval₂_congr_radius (hf₁ := hf₁) (hf₂ := hf 0) (fun _ ↦ z) (fun _ ↦ z) (fun _ ↦ hz) (fun _ ↦ hz_ε) rfl
  have h2 := restrictedEval₂_congr_radius (hf₁ := hg₁) (hf₂ := hg) _ _ (fun _ ↦ hw) (fun _ ↦ (norm_restrictedEval₂_le _ _ _ _ _).trans (hfn 0)) (funext fun _ ↦ h1)
  have h2b := restrictedEval₂_congr_radius (hf₁ := hg) (hf₂ := hg) _ (fun i ↦ restrictedEval₂ (algebraMap K B) (fun _ ↦ z) norm_algMap_le (fun _ ↦ hz_ε) ⟨f i, hf i⟩)
    (fun _ ↦ (norm_restrictedEval₂_le _ _ _ _ _).trans (hfn 0)) (fun i ↦ (norm_restrictedEval₂_le _ _ _ _ _).trans (hfn i)) (funext fun i ↦ by fin_cases i; rfl)
  have h3 := restrictedEval₂_restrictedAnalyticSubst (algebraMap K B) norm_algMap_le (fun _ ↦ z) (fun _ ↦ hz_ε) (fun i ↦ ⟨f i, hf i⟩) hfn ⟨g 0, hg⟩
  have hs : restrictedAnalyticSubst (fun i ↦ ⟨f i, hf i⟩) hfn ⟨g 0, hg⟩ = ⟨X 0, isRestricted_X _ 0⟩ :=
    Subtype.ext ((coe_restrictedAnalyticSubst_eq_subst _ _ (hasSubst_of_constantCoeff_zero hfc) _).trans hsub)
  rw [hs, restrictedEval₂_X] at h3; exact h2.trans (h2b.trans h3.symm)

theorem mulExp1m_mulLog1p (z : B) (hz : ‖z‖ ≤ torusExpRadius K 1) : mulExp1m (mulLog1p z hz) (norm_mulLog1p_le z hz) = z := by
  let hEx := (mulCommFormalGroupLaw K 1).exists_isRestricted_formalLog_and_formalExp.{u, u} ⟨1, zero_lt_one, isRestricted_mulCommFormalGroupLaw K 1⟩
  let ε := hEx.choose; obtain ⟨hε, hlog, hexp, _, hrest⟩ := hEx.choose_spec; have hεF : Fact (0 < ε) := ⟨hε⟩; obtain ⟨hlog_norm, _, _, _⟩ := @hrest hεF
  dsimp only [mulExp1m, mulLog1p]; exact restrictedEval₂_subst_id torusExpRadius_le_choose _ _ hlog (hexp 0) hlog_norm (mulCommFormalGroupLaw K 1).formalLog_constantCoeff
    ((mulCommFormalGroupLaw K 1).formalExp_subst_formalLog 0) (torusLogSeries K).2 (torusExpSeries K 1 0).2 hz (norm_mulLog1p_le z hz)

theorem mulLog1p_mulExp1m (w : B) (hw : ‖w‖ ≤ torusExpRadius K 1) : mulLog1p (mulExp1m w hw) (norm_mulExp1m_le w hw) = w := by
  let hEx := (mulCommFormalGroupLaw K 1).exists_isRestricted_formalLog_and_formalExp.{u, u} ⟨1, zero_lt_one, isRestricted_mulCommFormalGroupLaw K 1⟩
  let ε := hEx.choose; obtain ⟨hε, hlog, hexp, _, hrest⟩ := hEx.choose_spec; have hεF : Fact (0 < ε) := ⟨hε⟩; obtain ⟨_, hexp_norm, _, _⟩ := @hrest hεF
  dsimp only [mulLog1p, mulExp1m]; exact restrictedEval₂_subst_id torusExpRadius_le_choose _ _ hexp (hlog 0) hexp_norm (mulCommFormalGroupLaw K 1).formalExp_constantCoeff
    ((mulCommFormalGroupLaw K 1).formalLog_subst_formalExp 0) (torusExpSeries K 1 0).2 (torusLogSeries K).2 hw (norm_mulExp1m_le w hw)

theorem mulLog1p_mul {z₁ z₂ : B} (hz₁ : ‖z₁‖ ≤ torusExpRadius K 1) (hz₂ : ‖z₂‖ ≤ torusExpRadius K 1)
    (h₁₂ : ‖z₁ + z₂ + z₁ * z₂‖ ≤ torusExpRadius K 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hz₁ hz₂))
      (le_trans (norm_mul_le _ _) ((mul_le_mul_of_nonneg_left (hz₂.trans torusExpRadius_mem_Ioo.2.le) (norm_nonneg _)).trans_eq (mul_one _) |>.trans hz₁)))) :
    mulLog1p (z₁ + z₂ + z₁ * z₂) h₁₂ = mulLog1p z₁ hz₁ + mulLog1p z₂ hz₂ := by
  let hEx := (mulCommFormalGroupLaw K 1).exists_isRestricted_formalLog_and_formalExp.{u, u} ⟨1, zero_lt_one, isRestricted_mulCommFormalGroupLaw K 1⟩
  let ε := hEx.choose; obtain ⟨hε, hlog, _, hFε, hrest⟩ := hEx.choose_spec; have hεF : Fact (0 < ε) := ⟨hε⟩; obtain ⟨_, _, hF_norm, _⟩ := @hrest hεF
  let e := finSumFinEquiv (m := 1) (n := 1); let R₂ := IsRestricted.subring (R := K) (fun _ : Fin (1 + 1) ↦ ε)
  let Fε : Fin 1 → R₂ := fun j ↦ IsRestricted.renameAlgEquiv e (fun _ ↦ ε) ⟨(mulCommFormalGroupLaw K 1).toFun j, hFε j⟩
  have hF_coe (j : Fin 1) : (Fε j : MvPowerSeries (Fin (1 + 1)) K) = rename e ((mulCommFormalGroupLaw K 1).toFun j) := by simp [Fε, IsRestricted.coe_renameAlgEquiv]
  have hFε_norm (j : Fin 1) : ‖Fε j‖ ≤ ε := (IsRestricted.norm_renameAlgEquiv e (fun _ ↦ ε) _).trans_le (hF_norm j)
  let inlε : Fin 1 → R₂ := fun j ↦ ⟨X (e (Sum.inl j)), isRestricted_X _ _⟩; let inrε : Fin 1 → R₂ := fun j ↦ ⟨X (e (Sum.inr j)), isRestricted_X _ _⟩
  have hcomp : restrictedAnalyticSubst Fε hFε_norm ⟨(mulCommFormalGroupLaw K 1).formalLog 0, hlog 0⟩ =
      restrictedAnalyticSubst inlε (fun _ ↦ (norm_X _).le) ⟨(mulCommFormalGroupLaw K 1).formalLog 0, hlog 0⟩ + restrictedAnalyticSubst inrε (fun _ ↦ (norm_X _).le) ⟨(mulCommFormalGroupLaw K 1).formalLog 0, hlog 0⟩ := by
    refine Subtype.ext ?_
    rw [coe_restrictedAnalyticSubst_eq_subst _ _ (hasSubst_of_constantCoeff_zero fun j ↦ by rw [hF_coe, constantCoeff_rename, (mulCommFormalGroupLaw K 1).constantCoeff_toFun]), Subring.coe_add,
      coe_restrictedAnalyticSubst_eq_subst _ _ (hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _), coe_restrictedAnalyticSubst_eq_subst _ _ (hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _)]
    simp only [Fε, IsRestricted.coe_renameAlgEquiv, renameEquiv_apply]; change ((mulCommFormalGroupLaw K 1).formalLog 0).subst (fun j ↦ rename e ((mulCommFormalGroupLaw K 1).toFun j)) = _
    rw [← rename_subst e _ (mulCommFormalGroupLaw K 1).hasSubst_toFun, (mulCommFormalGroupLaw K 1).formalLog_add 0, map_add,
      rename_subst e _ (CommFormalGroupLaw.hasSubst_inl (K := K)), rename_subst e _ (CommFormalGroupLaw.hasSubst_inr (K := K))]; simp [rename_X]; rfl
  let b : Fin (1 + 1) → B := fun k ↦ Sum.elim (fun _ ↦ z₁) (fun _ ↦ z₂) (e.symm k)
  have hb : ∀ k, ‖b k‖ ≤ ε := fun k ↦ by have h12_ε : torusExpRadius K 1 ≤ ε := torusExpRadius_le_choose; rcases h : e.symm k with r | r <;> [simpa [b, h] using hz₁.trans h12_ε; simpa [b, h] using hz₂.trans h12_ε]
  have hren : Fε 0 = inlε 0 + inrε 0 + inlε 0 * inrε 0 := Subtype.ext (by have ht0 : (mulCommFormalGroupLaw K 1).toFun 0 = X (Sum.inl 0) + X (Sum.inr 0) + X (Sum.inl 0) * X (Sum.inr 0) := rfl; rw [hF_coe, ht0, map_add, map_add, map_mul, rename_X, rename_X]; rfl)
  have hF_eval : restrictedEval₂ (algebraMap K B) b norm_algMap_le hb (Fε 0) = z₁ + z₂ + z₁ * z₂ := by rw [hren, map_add, map_add, map_mul, restrictedEval₂_X, restrictedEval₂_X]; simp [b]
  have hL := (restrictedEval₂_restrictedAnalyticSubst (algebraMap K B) norm_algMap_le b hb Fε hFε_norm ⟨(mulCommFormalGroupLaw K 1).formalLog 0, hlog 0⟩).symm
  rw [hcomp, map_add, restrictedEval₂_restrictedAnalyticSubst (algebraMap K B) norm_algMap_le b hb inlε (fun _ ↦ (norm_X _).le), restrictedEval₂_restrictedAnalyticSubst (algebraMap K B) norm_algMap_le b hb inrε (fun _ ↦ (norm_X _).le)] at hL
  have hL0 := restrictedEval₂_congr_radius (hf₁ := (torusLogSeries K).2) (hf₂ := hlog 0) (fun _ ↦ z₁ + z₂ + z₁ * z₂) (fun j ↦ restrictedEval₂ (algebraMap K B) b norm_algMap_le hb (Fε j)) (fun _ ↦ h₁₂) (fun j ↦ (norm_restrictedEval₂_le _ _ _ _ _).trans (hFε_norm j)) (funext fun j ↦ by fin_cases j; exact hF_eval.symm)
  have h1 := restrictedEval₂_congr_radius (hf₁ := (torusLogSeries K).2) (hf₂ := hlog 0) (fun _ ↦ z₁) (fun j ↦ restrictedEval₂ (algebraMap K B) b norm_algMap_le hb (inlε j)) (fun _ ↦ hz₁) (fun j ↦ (norm_restrictedEval₂_le _ _ _ _ _).trans (norm_X _).le) (funext fun j ↦ by fin_cases j; simp [inlε, b, restrictedEval₂_X])
  have h2 := restrictedEval₂_congr_radius (hf₁ := (torusLogSeries K).2) (hf₂ := hlog 0) (fun _ ↦ z₂) (fun j ↦ restrictedEval₂ (algebraMap K B) b norm_algMap_le hb (inrε j)) (fun _ ↦ hz₂) (fun j ↦ (norm_restrictedEval₂_le _ _ _ _ _).trans (norm_X _).le) (funext fun j ↦ by fin_cases j; simp [inrε, b, restrictedEval₂_X])
  dsimp only [mulLog1p]; exact hL0.trans (hL.trans (congrArg₂ (· + ·) h1.symm h2.symm))
theorem mulExp1m_add {w₁ w₂ : B} (hw₁ : ‖w₁‖ ≤ torusExpRadius K 1) (hw₂ : ‖w₂‖ ≤ torusExpRadius K 1) (h₁₂ : ‖w₁ + w₂‖ ≤ torusExpRadius K 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hw₁ hw₂)) :
    1 + mulExp1m (w₁ + w₂) h₁₂ = (1 + mulExp1m w₁ hw₁) * (1 + mulExp1m w₂ hw₂) := by
  have hprod : ‖mulExp1m w₁ hw₁ + mulExp1m w₂ hw₂ + mulExp1m w₁ hw₁ * mulExp1m w₂ hw₂‖ ≤ torusExpRadius K 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_mulExp1m_le w₁ hw₁) (norm_mulExp1m_le w₂ hw₂)))
      (calc ‖mulExp1m w₁ hw₁ * mulExp1m w₂ hw₂‖ ≤ ‖mulExp1m w₁ hw₁‖ * ‖mulExp1m w₂ hw₂‖ := norm_mul_le _ _
        _ ≤ ‖mulExp1m w₁ hw₁‖ * 1 := mul_le_mul_of_nonneg_left ((norm_mulExp1m_le w₂ hw₂).trans torusExpRadius_mem_Ioo.2.le) (norm_nonneg _)
        _ ≤ torusExpRadius K 1 := by simpa using norm_mulExp1m_le w₁ hw₁))
  have hlog : mulLog1p (mulExp1m w₁ hw₁ + mulExp1m w₂ hw₂ + mulExp1m w₁ hw₁ * mulExp1m w₂ hw₂) hprod = w₁ + w₂ := by rw [mulLog1p_mul (norm_mulExp1m_le w₁ hw₁) (norm_mulExp1m_le w₂ hw₂), mulLog1p_mulExp1m, mulLog1p_mulExp1m]
  have hc := restrictedEval₂_congr_radius (hf₁ := (torusExpSeries K 1 0).2) (hf₂ := (torusExpSeries K 1 0).2) (fun _ ↦ w₁ + w₂) (fun _ ↦ mulLog1p _ hprod) (fun _ ↦ h₁₂) (fun _ ↦ norm_mulLog1p_le _ hprod) (funext fun _ ↦ hlog.symm)
  rw [show mulExp1m (w₁ + w₂) h₁₂ = mulExp1m w₁ hw₁ + mulExp1m w₂ hw₂ + mulExp1m w₁ hw₁ * mulExp1m w₂ hw₂ from hc.trans (mulExp1m_mulLog1p _ hprod)]; ring
theorem isUnit_one_add_mulExp1m (w : B) (hw : ‖w‖ ≤ torusExpRadius K 1) : IsUnit (1 + mulExp1m w hw) :=
  isUnit_iff_exists_inv.mpr ⟨1 + mulExp1m (-w) (by simpa using hw), by rw [← mulExp1m_add hw (by simpa using hw) (by simp [torusExpRadius_pos.le])]; simp [mulExp1m_zero]⟩
private lemma map_restrictedEval₂_oneDim {B₁ B₂ : Type*} [NormedCommRing B₁] [NormOneClass B₁] [IsUltrametricDist B₁] [CompleteSpace B₁] [NormedAlgebra K B₁]
    [NormedCommRing B₂] [NormOneClass B₂] [IsUltrametricDist B₂] [CompleteSpace B₂] [NormedAlgebra K B₂] (φ : B₁ →ₐ[K] B₂) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖)
    (S : IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ torusExpRadius K 1)) {z : B₁} (hz₁ : ‖z‖ ≤ torusExpRadius K 1) (hz₂ : ‖φ z‖ ≤ torusExpRadius K 1) :
    φ (restrictedEval₂ (algebraMap K B₁) (fun _ ↦ z) norm_algMap_le (fun _ ↦ hz₁) S) = restrictedEval₂ (algebraMap K B₂) (fun _ ↦ φ z) norm_algMap_le (fun _ ↦ hz₂) S := by
  have hcont : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun x ↦ by simpa using hφ x
  rw [← (hasSum_restrictedEval₂ (algebraMap K B₁) (fun _ ↦ z) norm_algMap_le (fun _ ↦ hz₁) S).tsum_eq, ← (hasSum_restrictedEval₂ (algebraMap K B₂) (fun _ ↦ φ z) norm_algMap_le (fun _ ↦ hz₂) S).tsum_eq]
  change φ.toAddMonoidHom (∑' α, TauCeti.Huber.weightedEvalTerm (algebraMap K B₁) (fun _ ↦ z) S.1 α) = _
  rw [← ((S.property.summable_weightedEvalTerm (algebraMap K B₁) (fun _ ↦ z) norm_algMap_le (fun _ ↦ hz₁)).hasSum.map φ.toAddMonoidHom hcont).tsum_eq]
  exact tsum_congr fun α ↦ by simp [TauCeti.Huber.weightedEvalTerm_def, map_mul, map_pow, AlgHom.commutes]
theorem map_mulLog1p {B₁ B₂ : Type*} [NormedCommRing B₁] [NormOneClass B₁] [IsUltrametricDist B₁] [CompleteSpace B₁] [NormedAlgebra K B₁]
    [NormedCommRing B₂] [NormOneClass B₂] [IsUltrametricDist B₂] [CompleteSpace B₂] [NormedAlgebra K B₂] (φ : B₁ →ₐ[K] B₂) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) {z : B₁} (hz : ‖z‖ ≤ torusExpRadius K 1) :
    φ (mulLog1p z hz) = mulLog1p (φ z) ((hφ z).trans hz) := map_restrictedEval₂_oneDim φ hφ (torusLogSeries K) hz ((hφ z).trans hz)
theorem map_mulExp1m {B₁ B₂ : Type*} [NormedCommRing B₁] [NormOneClass B₁] [IsUltrametricDist B₁] [CompleteSpace B₁] [NormedAlgebra K B₁]
    [NormedCommRing B₂] [NormOneClass B₂] [IsUltrametricDist B₂] [CompleteSpace B₂] [NormedAlgebra K B₂] (φ : B₁ →ₐ[K] B₂) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) {w : B₁} (hw : ‖w‖ ≤ torusExpRadius K 1) :
    φ (mulExp1m w hw) = mulExp1m (φ w) ((hφ w).trans hw) := map_restrictedEval₂_oneDim φ hφ (torusExpSeries K 1 0) hw ((hφ w).trans hw)
end AlgebraLogExp
end OneDimMulLogExp
end Lib.AlgebraicGeometry.Degeneration
