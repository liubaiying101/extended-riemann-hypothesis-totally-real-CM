module

public import Lib.AlgebraicGeometry.Degeneration.PolyannulusBoxGlue
public import Lib.AlgebraicGeometry.Degeneration.ThetaHeisenbergMatchBase
public import Lib.General.Geometry.ProjectiveSpace
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Automorphy Factors, Ampleness, and Operator Intertwining from Projective Entire Sections

Constructs `EntireAutomorphyFactor` from projective tuples on `EntireLaurent K g` spanning `⊤`
on every `symmBox`, proves `Function.Injective a.φ` and `a.IsAmple` from a projective embedding,
and establishes Heisenberg translation and `[-1]`-involution intertwining.
-/

@[expose] public section
noncomputable section

open Filter CategoryTheory AlgebraicGeometry
open scoped Topology

namespace Lib.AlgebraicGeometry.Degeneration

section Helpers
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ}

private lemma symmBox_covers (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (R : PolyannulusRadii g) :
    ∃ N : ℕ, 1 ≤ N ∧ R ≤ symmBox q hq0 hq1 g N := by
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
  have hfor (i : Fin g) : ∃ N : ℕ, ∀ n ≥ N, q ^ (n + 1) ≤ R.ρ i ∧ R.R i ≤ q ^ (-((n + 1 : ℕ) : ℤ)) := by
    obtain ⟨N₁, hN₁⟩ := (htend.eventually (ge_mem_nhds (R.pos i))).exists_forall_of_atTop
    obtain ⟨N₂, hN₂⟩ := (htend.eventually (ge_mem_nhds (inv_pos.mpr ((R.pos i).trans_le (R.le i))))).exists_forall_of_atTop
    refine ⟨max N₁ N₂, fun n hn ↦ ⟨hN₁ (n + 1) (by omega), ?_⟩⟩
    rw [zpow_neg, zpow_natCast]; exact (le_inv_comm₀ (pow_pos hq0 (n + 1)) ((R.pos i).trans_le (R.le i))).mp (hN₂ (n + 1) (by omega))
  choose Nf hNf using hfor; refine ⟨Finset.univ.sup Nf + 1, by omega, fun i ↦ ?_⟩
  have h := hNf i (Finset.univ.sup Nf) (Finset.le_sup (Finset.mem_univ i))
  exact ⟨by change q ^ ((Finset.univ.sup Nf + 1 : ℕ) : ℤ) ≤ R.ρ i; rw [zpow_natCast]; exact h.1, by simpa [symmBox, boxRadii] using h.2⟩

private lemma ideal_span_map_surj {A B ι : Type*} [CommRing A] [CommRing B] (φ : A ≃+* B)
    (F : ι → A) (hF : Ideal.span (Set.range F) = ⊤) : Ideal.span (Set.range fun j ↦ φ (F j)) = ⊤ := by
  change Ideal.span (Set.range (⇑φ ∘ F)) = ⊤; rw [Set.range_comp, ← Ideal.map_span, hF, Ideal.map_top]

theorem ideal_span_symmBox_translate {q : ℝ} {hq0 : 0 < q} {hq1 : q < 1} {ι : Type*}
    (F : ι → EntireLaurent K g) (hF : ∀ N : ℕ, 1 ≤ N → Ideal.span (Set.range fun j ↦ (F j).toPolyannulus (symmBox q hq0 hq1 g N)) = ⊤)
    (y : Fin g → Kˣ) (N : ℕ) :
    Ideal.span (Set.range fun j ↦ (EntireLaurent.translate y (F j)).toPolyannulus (symmBox q hq0 hq1 g N)) = ⊤ := by
  obtain ⟨M, hM, hle⟩ := symmBox_covers q hq0 hq1 ((symmBox q hq0 hq1 g N).scaleUnits y)
  have h1 : Ideal.span (Set.range fun j ↦ (F j).toPolyannulus ((symmBox q hq0 hq1 g N).scaleUnits y)) = ⊤ := by
    have hr := congrArg (Ideal.map (Polyannulus.restrict (K := K) hle).toRingHom) (hF M hM)
    rwa [Ideal.map_top, Ideal.map_span, ← Set.range_comp] at hr
  have heq : (fun j ↦ (Polyannulus.translate y (symmBox q hq0 hq1 g N)).toRingEquiv ((F j).toPolyannulus ((symmBox q hq0 hq1 g N).scaleUnits y))) =
      fun j ↦ (EntireLaurent.translate y (F j)).toPolyannulus (symmBox q hq0 hq1 g N) := funext fun j ↦ Polyannulus.ext fun _ ↦ rfl
  rw [← heq]; exact ideal_span_map_surj (Polyannulus.translate y (symmBox q hq0 hq1 g N)).toRingEquiv _ h1

private lemma polyannulus_unit_unique {R ι : Type*} [CommRing R] [Fintype ι] {F : ι → R}
    (hF : Ideal.span (Set.range F) = ⊤) {u₁ u₂ : Rˣ} (h : ∀ j : ι, (u₁ : R) * F j = (u₂ : R) * F j) : u₁ = u₂ := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hF ▸ Submodule.mem_top : (1 : R) ∈ _)
  have step (u : Rˣ) : (u : R) = ∑ j : ι, c j * ((u : R) * F j) := by
    conv_lhs => rw [← mul_one (u : R), ← hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact Units.ext ((step u₁).trans <| (Finset.sum_congr rfl fun j _ ↦ by rw [h j]).trans (step u₂).symm)

private lemma exists_nonzero_coeff_of_span {r : PolyannulusRadii g} {ι : Type*} (F : ι → EntireLaurent K g)
    (hF : Ideal.span (Set.range fun j ↦ (F j).toPolyannulus r) = ⊤) : ∃ (j₀ : ι) (m₀ : Fin g → ℤ), (F j₀).coeff m₀ ≠ 0 := by
  by_contra! hzero
  have hbot : Ideal.span (Set.range fun j ↦ (F j).toPolyannulus r) = ⊥ :=
    Ideal.span_eq_bot.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ Polyannulus.ext fun m ↦ hzero j m
  rw [hbot] at hF
  have hc := congrArg (fun p : Polyannulus K g r ↦ p.coeff 0) (Ideal.mem_bot.mp (hF ▸ Submodule.mem_top) : (1 : Polyannulus K g r) = 0)
  change (if (0 : Fin g → ℤ) = 0 then (1 : K) else 0) = 0 at hc; simp at hc
end Helpers
section GlobalUnit
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {ι : Type*} [Fintype ι]

/-- **Global unit from cross-multiplication**: two projective tuples on `EntireLaurent K g`
spanning `⊤` on every `symmBox` and satisfying `G j₁ * F j₂ = G j₂ * F j₁` differ by a unique
global unit of `EntireLaurent K g`. -/
theorem exists_entireUnit_of_cross_mul_eq
    (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) {m_rat : ℕ} (hm_rat : 0 < m_rat)
    {F G : ι → EntireLaurent K g}
    (hF : ∀ N : ℕ, 1 ≤ N → Ideal.span (Set.range fun j ↦ (F j).toPolyannulus
      (symmBox (‖ϖ‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) g N)) = ⊤)
    (hG : ∀ N : ℕ, 1 ≤ N → Ideal.span (Set.range fun j ↦ (G j).toPolyannulus
      (symmBox (‖ϖ‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) g N)) = ⊤)
    (hcross : ∀ j₁ j₂ : ι, G j₁ * F j₂ = G j₂ * F j₁) :
    ∃! u : (EntireLaurent K g)ˣ, ∀ j : ι, G j = (u : EntireLaurent K g) * F j := by
  classical
  let q := ‖ϖ‖ ^ (1 / (m_rat : ℝ)); have hq0 : 0 < q := Real.rpow_pos_of_pos hϖ0 _; have hq1 : q < 1 := Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)
  let r (N : ℕ) := symmBox q hq0 hq1 g (N + 1)
  have hle (N : ℕ) : r N ≤ r (N + 1) := boxRadii_le_boxRadii (fun _ ↦ by omega) (fun _ ↦ by omega)
  choose uN huN using fun N : ℕ ↦ exists_unit_of_cross_mul_eq (hG (N + 1) (by omega)) (hF (N + 1) (by omega))
    fun j₁ j₂ ↦ congrArg (EntireLaurent.toPolyannulus (r N)) (hcross j₁ j₂)
  have hres (N : ℕ) : Units.map (Polyannulus.restrict (hle N)).toMonoidHom (uN (N + 1)) = uN N :=
    polyannulus_unit_unique (hF (N + 1) (by omega)) fun j ↦ by
      change Polyannulus.restrict (hle N) ((uN (N + 1) : Polyannulus K g _) * (F j).toPolyannulus (r (N + 1))) = _
      rw [← huN (N + 1) j]; exact (Polyannulus.ext fun _ ↦ rfl : Polyannulus.restrict (hle N) ((G j).toPolyannulus (r (N + 1))) =
        (G j).toPolyannulus (r N)).trans (huN N j)
  have hcoeff (N : ℕ) (m : Fin g → ℤ) : (uN N : Polyannulus K g (r N)).coeff m = (uN 0 : Polyannulus K g (r 0)).coeff m ∧
      ((uN N)⁻¹ : (Polyannulus K g (r N))ˣ).val.coeff m = ((uN 0)⁻¹ : (Polyannulus K g (r 0))ˣ).val.coeff m := by
    induction N with
    | zero => exact ⟨rfl, rfl⟩
    | succ N ih =>
      exact ⟨(congrArg (·.coeff m) (congrArg Units.val (hres N))).trans ih.1,
        (congrArg (·.coeff m) (congrArg (fun x : (Polyannulus K g (r N))ˣ ↦ ((x⁻¹ : _ˣ) : Polyannulus K g (r N))) (hres N))).trans ih.2⟩
  let u_glob : EntireLaurent K g := ⟨fun m ↦ (uN 0 : Polyannulus K g (r 0)).coeff m, fun R ↦ by
    obtain ⟨N, _, hRN⟩ := symmBox_covers q hq0 hq1 R; obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    exact (Polyannulus.restrict hRN (uN M : Polyannulus K g (r M))).tendsto_zero.congr fun m ↦ by simp [(hcoeff M m).1]⟩
  let v_glob : EntireLaurent K g := ⟨fun m ↦ ((uN 0)⁻¹ : (Polyannulus K g (r 0))ˣ).val.coeff m, fun R ↦ by
    obtain ⟨N, _, hRN⟩ := symmBox_covers q hq0 hq1 R; obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    exact (Polyannulus.restrict hRN ((uN M)⁻¹ : (Polyannulus K g (r M))ˣ).val).tendsto_zero.congr fun m ↦ by simp [(hcoeff M m).2]⟩
  have huv : u_glob * v_glob = 1 := EntireLaurent.toPolyannulus_injective (r 0) <| by rw [map_mul, map_one]; exact (uN 0).mul_inv
  refine ⟨⟨u_glob, v_glob, huv, (mul_comm _ _).trans huv⟩, fun j ↦ EntireLaurent.toPolyannulus_injective (r 0) (by rw [map_mul]; exact huN 0 j), ?_⟩
  rintro w hw
  have hu_eq := polyannulus_unit_unique (hF 1 le_rfl) (u₁ := Units.map (EntireLaurent.toPolyannulus (r 0)).toMonoidHom w)
    (u₂ := uN 0) fun j ↦ by
      rw [Units.coe_map]; change (EntireLaurent.toPolyannulus (r 0)) (w : EntireLaurent K g) * _ = _
      rw [← map_mul, ← hw j]; exact huN 0 j
  exact Units.ext <| EntireLaurent.toPolyannulus_injective (r 0) <| congrArg Units.val hu_eq
end GlobalUnit
section AutomorphyAndOperators
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {ι : Type*} [Fintype ι]

/-- Constructs the `EntireAutomorphyFactor K g Y` attached to a `Y`-projective tuple `F`
on `EntireLaurent K g` satisfying `translate y.1 (F j₁) * F j₂ = translate y.1 (F j₂) * F j₁`. -/
def entireAutomorphyFactorOfProjective
    (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) {m_rat : ℕ} (hm_rat : 0 < m_rat)
    (F : ι → EntireLaurent K g)
    (hF : ∀ N : ℕ, 1 ≤ N → Ideal.span (Set.range fun j ↦ (F j).toPolyannulus
      (symmBox (‖ϖ‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) g N)) = ⊤)
    (Y : Subgroup (Fin g → Kˣ))
    (h_period : ∀ y : Y, ∀ j₁ j₂ : ι, EntireLaurent.translate y.1 (F j₁) * F j₂ = EntireLaurent.translate y.1 (F j₂) * F j₁) :
    EntireAutomorphyFactor K g Y :=
  let h_ex (y : Y) := exists_entireUnit_of_cross_mul_eq ϖ hϖ0 hϖ1 hm_rat hF (fun N _ ↦ ideal_span_symmBox_translate F hF y.1 N) (h_period y)
  { factor := fun y ↦ (h_ex y).choose
    factor_one := ((h_ex 1).choose_spec.2 1 fun j ↦ by simp [EntireLaurent.ext_iff]).symm
    factor_mul := fun y₁ y₂ ↦ by
      let u_prod : (EntireLaurent K g)ˣ := Units.map (EntireLaurent.translate y₂.1).toMonoidHom (h_ex y₁).choose * (h_ex y₂).choose
      have hu_prod : ∀ j : ι, EntireLaurent.translate (y₁ * y₂).1 (F j) = (u_prod : EntireLaurent K g) * F j := fun j ↦ by
        have htr : EntireLaurent.translate (y₁ * y₂).1 (F j) = EntireLaurent.translate y₂.1 (EntireLaurent.translate y₁.1 (F j)) :=
          EntireLaurent.ext fun m ↦ by simp [Subgroup.coe_mul, evalChar_mul, mul_assoc]
        rw [htr, (h_ex y₁).choose_spec.1 j, map_mul, (h_ex y₂).choose_spec.1 j]; dsimp [u_prod]; ring
      exact congrArg Units.val ((h_ex (y₁ * y₂)).choose_spec.2 u_prod hu_prod).symm }

theorem mem_thetaSpace_entireAutomorphyFactorOfProjective
    (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) {m_rat : ℕ} (hm_rat : 0 < m_rat)
    (F : ι → EntireLaurent K g)
    (hF : ∀ N : ℕ, 1 ≤ N → Ideal.span (Set.range fun j ↦ (F j).toPolyannulus
      (symmBox (‖ϖ‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) g N)) = ⊤)
    (Y : Subgroup (Fin g → Kˣ))
    (h_period : ∀ y : Y, ∀ j₁ j₂ : ι, EntireLaurent.translate y.1 (F j₁) * F j₂ = EntireLaurent.translate y.1 (F j₂) * F j₁) :
    ∀ j : ι, F j ∈ ThetaSpace (entireAutomorphyFactorOfProjective ϖ hϖ0 hϖ1 hm_rat F hF Y h_period) := fun j y ↦
  (exists_entireUnit_of_cross_mul_eq ϖ hϖ0 hϖ1 hm_rat hF (fun N _ ↦ ideal_span_symmBox_translate F hF y.1 N) (h_period y)).choose_spec.1 j

/-- **Heisenberg translation intertwining**: if `G ∈ ThetaSpace a` spans `⊤` on every `symmBox`
and cross-multiplies with `translate x₀ F`, then `G j = thetaTranslate x₀ χ_x c_x (F j)` with
`evalChar χ_x y = evalChar (a.φ y) x₀`. -/
theorem exists_thetaTranslate_of_cross_mul
    (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) {m_rat : ℕ} (hm_rat : 0 < m_rat)
    {Y : Subgroup (Fin g → Kˣ)} (a : EntireAutomorphyFactor K g Y)
    {F : ι → EntireLaurent K g}
    (hF : ∀ N : ℕ, 1 ≤ N → Ideal.span (Set.range fun j ↦ (F j).toPolyannulus
      (symmBox (‖ϖ‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) g N)) = ⊤)
    (hF_mem : ∀ j : ι, F j ∈ ThetaSpace a)
    (x₀ : Fin g → Kˣ) {G : ι → EntireLaurent K g}
    (hG : ∀ N : ℕ, 1 ≤ N → Ideal.span (Set.range fun j ↦ (G j).toPolyannulus
      (symmBox (‖ϖ‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) g N)) = ⊤)
    (hG_mem : ∀ j : ι, G j ∈ ThetaSpace a)
    (hcross : ∀ j₁ j₂ : ι, G j₁ * EntireLaurent.translate x₀ (F j₂) = G j₂ * EntireLaurent.translate x₀ (F j₁)) :
    ∃ (χ_x : Fin g → ℤ) (c_x : Kˣ),
      (∀ j : ι, G j = thetaTranslate x₀ χ_x c_x (F j)) ∧ (∀ y : Y, evalChar χ_x y.1 = evalChar (a.φ y) x₀) := by
  obtain ⟨u, hu, -⟩ := exists_entireUnit_of_cross_mul_eq ϖ hϖ0 hϖ1 hm_rat (fun N _ ↦ ideal_span_symmBox_translate F hF x₀ N) hG hcross
  obtain ⟨χ_x, c_x, hu_eq⟩ := (EntireLaurent.isUnit_entireLaurent_iff (u : EntireLaurent K g)).mp u.isUnit
  have hG_eq : ∀ j : ι, G j = thetaTranslate x₀ χ_x c_x (F j) := fun j ↦ by rw [hu j, hu_eq]; rfl
  refine ⟨χ_x, c_x, hG_eq, fun y ↦ ?_⟩
  obtain ⟨j₀, m₀, hm₀⟩ := exists_nonzero_coeff_of_span F (hF 1 le_rfl)
  have h1 := (a.isEquivariant_iff_coeff (G j₀)).mp (hG_mem j₀) y (m₀ + χ_x)
  have h2 : (G j₀).coeff (m₀ + χ_x + a.φ y) = (c_x : K) * (evalChar (m₀ + a.φ y) x₀).val *
      ((a.d y : K) * (evalChar m₀ y.1).val * (F j₀).coeff m₀) := by
    rw [hG_eq j₀, add_right_comm, thetaTranslate_coeff_add, (a.isEquivariant_iff_coeff (F j₀)).mp (hF_mem j₀) y m₀]
  rw [h1, hG_eq j₀, thetaTranslate_coeff_add, evalChar_add, evalChar_add, Units.val_mul, Units.val_mul] at h2
  have hnz : (c_x : K) * (a.d y : K) * (evalChar m₀ y.1).val * (evalChar m₀ x₀).val * (F j₀).coeff m₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero c_x.ne_zero (a.d y).ne_zero) (evalChar m₀ y.1).ne_zero) (evalChar m₀ x₀).ne_zero) hm₀
  exact Units.ext (mul_right_cancel₀ hnz (by linear_combination h2))

private lemma symmBox_weight_neg {q : ℝ} {hq0 : 0 < q} {hq1 : q < 1} (N : ℕ) (m : Fin g → ℤ) :
    polyannulusWeight (symmBox q hq0 hq1 g N).ρ (symmBox q hq0 hq1 g N).R (-m) =
      polyannulusWeight (symmBox q hq0 hq1 g N).ρ (symmBox q hq0 hq1 g N).R m := by
  simp only [polyannulusWeight, symmBox, boxRadii, Pi.neg_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; split_ifs with h1 h2 h3
  · simp [show m i = 0 by omega]
  · rw [← zpow_mul, ← zpow_mul]; congr 1; ring
  · rw [← zpow_mul, ← zpow_mul]; congr 1; ring
  · omega

omit [Fintype ι] in
private lemma ideal_span_symmBox_invert {q : ℝ} {hq0 : 0 < q} {hq1 : q < 1}
    (F : ι → EntireLaurent K g) (hF : ∀ N : ℕ, 1 ≤ N → Ideal.span (Set.range fun j ↦ (F j).toPolyannulus (symmBox q hq0 hq1 g N)) = ⊤)
    {N : ℕ} (hN : 1 ≤ N) :
    Ideal.span (Set.range fun j ↦ (invertLaurent 0 (F j)).toPolyannulus (symmBox q hq0 hq1 g N)) = ⊤ := by
  let r := symmBox q hq0 hq1 g N
  let negSeries (f : Polyannulus K g r) : Polyannulus K g r := ⟨fun m ↦ f.coeff (-m),
    (f.tendsto_zero.comp (Equiv.neg (Fin g → ℤ)).injective.tendsto_cofinite).congr fun m ↦ by
      change ‖f.coeff (-m)‖ * polyannulusWeight r.ρ r.R (-m) = ‖f.coeff (-m)‖ * polyannulusWeight r.ρ r.R m
      rw [symmBox_weight_neg]⟩
  let invEquiv : Polyannulus K g r ≃+* Polyannulus K g r :=
    { toFun := negSeries, invFun := negSeries
      left_inv := fun f ↦ Polyannulus.ext fun m ↦ by simp [negSeries]
      right_inv := fun f ↦ Polyannulus.ext fun m ↦ by simp [negSeries]
      map_mul' := fun f₁ f₂ ↦ Polyannulus.ext fun m ↦ by
        simp only [negSeries, Polyannulus.mul_coeff]; rw [← (Equiv.neg (Fin g → ℤ)).tsum_eq]
        exact tsum_congr fun a ↦ by simp [sub_eq_add_neg, add_comm]
      map_add' := fun _ _ ↦ Polyannulus.ext fun _ ↦ rfl }
  have heq : (fun j ↦ invEquiv ((F j).toPolyannulus r)) = fun j ↦ (invertLaurent 0 (F j)).toPolyannulus r :=
    funext fun j ↦ Polyannulus.ext fun m ↦ by change (F j).coeff (-m) = (F j).coeff (-m - 0); rw [sub_zero]
  rw [← heq]; exact ideal_span_map_surj invEquiv _ (hF N hN)

/-- **`[-1]`-involution intertwining & symmetry law**: if `G ∈ ThetaSpace a` spans `⊤` on every
`symmBox` and cross-multiplies with `invertLaurent 0 F`, then `G j = (ε : K) • invertLaurent χ₀ (F j)`
and `a.d y = a.d y⁻¹ * evalChar χ₀ y.1`. -/
theorem exists_sym_and_invertLaurent_of_cross_mul
    (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) {m_rat : ℕ} (hm_rat : 0 < m_rat)
    {Y : Subgroup (Fin g → Kˣ)} (a : EntireAutomorphyFactor K g Y)
    {F : ι → EntireLaurent K g}
    (hF : ∀ N : ℕ, 1 ≤ N → Ideal.span (Set.range fun j ↦ (F j).toPolyannulus
      (symmBox (‖ϖ‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) g N)) = ⊤)
    (hF_mem : ∀ j : ι, F j ∈ ThetaSpace a)
    {G : ι → EntireLaurent K g}
    (hG : ∀ N : ℕ, 1 ≤ N → Ideal.span (Set.range fun j ↦ (G j).toPolyannulus
      (symmBox (‖ϖ‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) g N)) = ⊤)
    (hG_mem : ∀ j : ι, G j ∈ ThetaSpace a)
    (hcross : ∀ j₁ j₂ : ι, G j₁ * invertLaurent 0 (F j₂) = G j₂ * invertLaurent 0 (F j₁)) :
    ∃ (χ₀ : Fin g → ℤ) (ε : Kˣ),
      (∀ j : ι, G j = (ε : K) • invertLaurent χ₀ (F j)) ∧ (∀ y : Y, a.d y = a.d y⁻¹ * evalChar χ₀ y.1) := by
  obtain ⟨u, hu, -⟩ := exists_entireUnit_of_cross_mul_eq ϖ hϖ0 hϖ1 hm_rat (fun _ hN ↦ ideal_span_symmBox_invert F hF hN) hG hcross
  obtain ⟨m₀, ε, hu_eq⟩ := (EntireLaurent.isUnit_entireLaurent_iff (u : EntireLaurent K g)).mp u.isUnit
  let χ₀ := -m₀
  have hG_eq : ∀ j : ι, G j = (ε : K) • invertLaurent χ₀ (F j) := fun j ↦ by
    ext m; rw [hu j, hu_eq, EntireLaurent.mul_coeff, tsum_eq_single m₀ (fun b hb ↦ by simp [hb])]
    simp [χ₀, add_comm, sub_eq_add_neg]
  refine ⟨χ₀, ε, hG_eq, fun y ↦ ?_⟩
  obtain ⟨j₀, m₁, hm₁⟩ := exists_nonzero_coeff_of_span F (hF 1 le_rfl); let χs := -m₁ - χ₀
  have h1 := (a.isEquivariant_iff_coeff (G j₀)).mp (hG_mem j₀) y χs
  have h2 : (G j₀).coeff (χs + a.φ y) = (ε : K) * ((a.d y⁻¹ : K) * (evalChar m₁ (y⁻¹).1).val * (F j₀).coeff m₁) := by
    rw [hG_eq j₀, EntireLaurent.smul_coeff, invertLaurent_coeff,
      show -(χs + a.φ y) - χ₀ = m₁ + a.φ y⁻¹ by rw [a.φ_inv]; dsimp [χs]; abel,
      (a.isEquivariant_iff_coeff (F j₀)).mp (hF_mem j₀) y⁻¹ m₁]
  have hGχ : (G j₀).coeff χs = (ε : K) * (F j₀).coeff m₁ := by
    rw [hG_eq j₀, EntireLaurent.smul_coeff, invertLaurent_coeff, show -χs - χ₀ = m₁ by dsimp [χs]; abel]
  have hev : (evalChar χs y.1).val = (evalChar m₁ (y⁻¹).1).val * (evalChar χ₀ y.1).val⁻¹ := by
    have hch : evalChar χs y.1 = evalChar m₁ (y⁻¹).1 * (evalChar χ₀ y.1)⁻¹ := by
      rw [show χs = -m₁ + -χ₀ by dsimp [χs]; abel, evalChar_add, evalChar_neg, evalChar_neg]; congr 1
      simp only [evalChar, Subgroup.coe_inv, Pi.inv_apply, inv_zpow, Finset.prod_inv_distrib]
    simpa [Units.val_mul, Units.val_inv_eq_inv_val] using congrArg Units.val hch
  rw [h1, hGχ, hev] at h2
  have hd_eq : (a.d y : K) * (evalChar χ₀ y.1).val⁻¹ = (a.d y⁻¹ : K) :=
    mul_right_cancel₀ (mul_ne_zero (mul_ne_zero ε.ne_zero hm₁) (evalChar m₁ (y⁻¹).1).ne_zero) (by linear_combination h2)
  exact Units.ext (by rw [Units.val_mul, ← hd_eq, mul_assoc, inv_mul_cancel₀ (evalChar χ₀ y.1).ne_zero, mul_one])

end AutomorphyAndOperators

section Ampleness

private lemma exists_unit_norm_one_zpow_ne_one {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) {z : ℤ} (hz : z ≠ 0) : ∃ t : Kˣ, ‖(t : K)‖ = 1 ∧ t ^ z ≠ 1 := by
  classical
  let seq (n : ℕ) : K := 1 + ϖ ^ (n + 1)
  have hseq_norm (n : ℕ) : ‖seq n‖ = 1 := by
    have hlt : ‖ϖ ^ (n + 1)‖ < ‖(1 : K)‖ := by rw [norm_pow, norm_one]; exact pow_lt_one₀ hϖ0.le hϖ1 (Nat.succ_ne_zero n)
    dsimp only [seq]; rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, norm_one]
  have hseq_inj : Function.Injective seq := fun n₁ n₂ h ↦ by
    have hpow : ‖ϖ‖ ^ (n₁ + 1) = ‖ϖ‖ ^ (n₂ + 1) := by
      simpa [seq, norm_pow] using congrArg (fun x : K ↦ ‖x - 1‖) h
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (pow_lt_pow_right_of_lt_one₀ hϖ0 hϖ1 (Nat.succ_lt_succ hlt)).ne' hpow
    · exact (pow_lt_pow_right_of_lt_one₀ hϖ0 hϖ1 (Nat.succ_lt_succ hlt)).ne hpow
  let p : Polynomial K := Polynomial.X ^ z.natAbs - 1
  have hp0 : p ≠ 0 := fun h0 ↦ neg_ne_zero.mpr (one_ne_zero (α := K)) <| by
    simpa [p, zero_pow (Int.natAbs_pos.mpr hz).ne'] using congrArg (Polynomial.eval 0) h0
  obtain ⟨n, hn⟩ := (Set.infinite_univ.sdiff ((p.roots.toFinset.finite_toSet).preimage hseq_inj.injOn)).nonempty
  refine ⟨Units.mk0 (seq n) (norm_pos_iff.mp (by rw [hseq_norm]; exact zero_lt_one)), hseq_norm n, fun h1 ↦ hn.2 ?_⟩
  change seq n ∈ (p.roots.toFinset : Set K)
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
  dsimp only [p]; rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
  have hkn : (seq n) ^ z = 1 := by simpa using congrArg Units.val h1
  rcases Int.natAbs_eq z with h | h
  · rw [← zpow_natCast, ← h, hkn]
  · rw [← zpow_natCast, show (z.natAbs : ℤ) = -z by omega, zpow_neg, hkn, inv_one]

private lemma eval_eq_of_evalChar_sub_eq_one {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {g : ℕ} (f : EntireLaurent K g) (m₀ : Fin g → ℤ) (x : Fin g → Kˣ)
    (hx : ∀ m, f.coeff m ≠ 0 → evalChar (m - m₀) x = 1) :
    EntireLaurent.eval (K := K) x f = (evalChar m₀ x).val * EntireLaurent.eval (K := K) 1 f := by
  rw [EntireLaurent.eval_apply, EntireLaurent.eval_apply, ← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
  by_cases hm : f.coeff m = 0; · simp [hm]
  · have hevm : (evalChar m x).val = (evalChar m₀ x).val := by
      rw [← sub_add_cancel m m₀, evalChar_add, Units.val_mul, hx m hm, Units.val_one, one_mul]
    rw [Algebra.algebraMap_self_apply, hevm, evalChar_one, Units.val_one, mul_one, mul_comm]

private lemma exists_torus_unit_eval_eq_of_φ_eq_zero {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {g : ℕ} {ι : Type*} [Fintype ι] (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1)
    {F : ι → EntireLaurent K g} (j₀ : ι) (m₀ : Fin g → ℤ) (hm₀ : (F j₀).coeff m₀ ≠ 0)
    {Y : Subgroup (Fin g → Kˣ)} (hY : IsPeriodLattice Y) (a : EntireAutomorphyFactor K g Y)
    (hF_mem : ∀ j : ι, F j ∈ ThetaSpace a) {y : Y} (hy1 : y ≠ 1) (hφy : a.φ y = 0) :
    ∃ x : Fin g → Kˣ, (∀ i, ‖(x i : K)‖ = 1) ∧ x ≠ 1 ∧
      ∀ j : ι, EntireLaurent.eval (K := K) x (F j) = (evalChar m₀ x).val * EntireLaurent.eval (K := K) 1 (F j) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (fun h ↦ hy1 (Subtype.ext (hY.inj y.1 y.2 h))); change logNorm y.1 i₀ ≠ 0 at hi₀
  let S_ker : AddSubgroup (Fin g → ℤ) :=
    { carrier := {m | evalChar m y.1 = 1}, zero_mem' := evalChar_zero y.1
      add_mem' := fun ha hb ↦ by simp only [Set.mem_ofPred_eq, evalChar_add]; rw [ha, hb, mul_one]
      neg_mem' := fun ha ↦ by simp only [Set.mem_ofPred_eq, evalChar_neg]; rw [ha, inv_one] }
  have hm_mem : ∀ (j : ι) (m : Fin g → ℤ), (F j).coeff m ≠ 0 → m - m₀ ∈ S_ker := fun j m hm ↦ by
    have hrec := (a.isEquivariant_iff_coeff (F j)).mp (hF_mem j) y m
    have hrec0 := (a.isEquivariant_iff_coeff (F j₀)).mp (hF_mem j₀) y m₀
    rw [hφy, add_zero] at hrec hrec0
    have hev : evalChar m y.1 = evalChar m₀ y.1 := Units.ext (mul_left_cancel₀ (a.d y).ne_zero
      ((mul_right_cancel₀ hm (hrec.symm.trans (one_mul _).symm)).trans
        (mul_right_cancel₀ hm₀ (hrec0.symm.trans (one_mul _).symm)).symm))
    change evalChar (m - m₀) y.1 = 1; rw [sub_eq_add_neg, evalChar_add, evalChar_neg, hev, mul_inv_cancel]
  obtain ⟨v, hv_ne, hv_ker⟩ : ∃ v : Fin g → ℤ, v ≠ 0 ∧ ∀ m ∈ S_ker, ∑ i : Fin g, m i * v i = 0 := by
    let toQ (m : Fin g → ℤ) : Fin g → ℚ := fun i ↦ (m i : ℚ)
    let W : Submodule ℚ (Fin g → ℚ) := Submodule.span ℚ (toQ '' (S_ker : Set (Fin g → ℤ)))
    let ψ : (Fin g → ℚ) →ₗ[ℚ] ℝ :=
      { toFun := fun w ↦ ∑ i : Fin g, (w i : ℝ) * logNorm y.1 i
        map_add' := fun _ _ ↦ by simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r w ↦ by simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply, Rat.smul_def] }
    have hW_ker : W ≤ LinearMap.ker ψ := Submodule.span_le.mpr fun _ ⟨m, hm, hm_eq⟩ ↦ by
      subst hm_eq; rw [SetLike.mem_coe, LinearMap.mem_ker]; change ∑ i : Fin g, (m i : ℝ) * logNorm y.1 i = 0
      rw [← neg_log_norm_evalChar, show evalChar m y.1 = 1 from hm]; simp
    have he₀_notW : toQ (Pi.single i₀ 1) ∉ W := fun hmem ↦ hi₀ <| by
      have h0 := hW_ker hmem; rw [LinearMap.mem_ker] at h0
      change ∑ i : Fin g, (toQ (Pi.single i₀ 1) i : ℝ) * logNorm y.1 i = 0 at h0
      simpa only [toQ, Pi.single_apply, apply_ite, Int.cast_one, Int.cast_zero, Rat.cast_one, Rat.cast_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h0
    let B := Module.Basis.ofVectorSpace ℚ ((Fin g → ℚ) ⧸ W)
    have hq_ne : W.mkQ (toQ (Pi.single i₀ 1)) ≠ 0 := by rwa [ne_eq, LinearMap.mem_ker.symm, Submodule.ker_mkQ]
    obtain ⟨b, hb⟩ : ∃ b, B.repr (W.mkQ (toQ (Pi.single i₀ 1))) b ≠ 0 := by
      by_contra! h; apply hq_ne; apply B.repr.injective; ext b; rw [map_zero, Finsupp.zero_apply]; exact h b
    let f : (Fin g → ℚ) →ₗ[ℚ] ℚ := (B.coord b).comp W.mkQ
    let D : ℤ := ∏ k : Fin g, ((f (Pi.single k 1)).den : ℤ)
    have hD_ne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ ↦ Int.natCast_ne_zero.mpr (f (Pi.single k 1)).pos.ne')
    let v (i : Fin g) : ℤ := (f (Pi.single i 1)).num * ∏ k ∈ Finset.univ.erase i, ((f (Pi.single k 1)).den : ℤ)
    have hf_expand (w : Fin g → ℚ) : ∑ i : Fin g, w i * (v i : ℚ) = f w * (D : ℚ) := by
      have hvQ (i : Fin g) : (v i : ℚ) = f (Pi.single i 1) * (D : ℚ) := by
        simp only [v, D, Int.cast_mul, Int.cast_prod, Int.cast_natCast]
        rw [← Rat.mul_den_eq_num, mul_assoc, Finset.mul_prod_erase Finset.univ (fun k ↦ ((f (Pi.single k 1)).den : ℚ)) (Finset.mem_univ i)]
      conv_rhs => rw [show w = ∑ i : Fin g, w i • Pi.single i 1 from by ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
      simp only [map_smul, smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hvQ, mul_assoc]
    refine ⟨v, fun hv0 ↦ (mul_ne_zero hb hD_ne) <| by
      change f (toQ (Pi.single i₀ 1)) * (D : ℚ) = 0; rw [← hf_expand]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hv0], fun m hm ↦ Int.cast_injective (α := ℚ) <| by
      have hmk : W.mkQ (toQ m) = 0 := LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact Submodule.subset_span ⟨m, hm, rfl⟩)
      have hf0 : f (toQ m) = 0 := by change B.coord b (W.mkQ (toQ m)) = 0; rw [hmk, map_zero]
      push_cast; rw [hf_expand (toQ m), hf0, zero_mul]⟩
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hv_ne
  obtain ⟨t, ht_norm, ht_pow⟩ := exists_unit_norm_one_zpow_ne_one ϖ hϖ0 hϖ1 hi₁
  let x : Fin g → Kˣ := fun i ↦ t ^ (v i)
  have hzsum (s : Finset (Fin g)) (e : Fin g → ℤ) : t ^ ∑ i ∈ s, e i = ∏ i ∈ s, t ^ e i := by
    classical induction s using Finset.induction_on with | empty => simp | insert a s ha ih => simp [ha, zpow_add, ih]
  refine ⟨x, fun i ↦ by simp [x, Units.val_zpow_eq_zpow_val, ht_norm], fun h1 ↦ ht_pow (congrFun h1 i₁), fun j ↦
    eval_eq_of_evalChar_sub_eq_one (F j) m₀ x fun m hm ↦ ?_⟩
  rw [show evalChar (m - m₀) x = t ^ (∑ i : Fin g, (m - m₀) i * v i) from by
    rw [hzsum]; refine Finset.prod_congr rfl fun i _ ↦ ?_; simp [x, ← zpow_mul, mul_comm], hv_ker (m - m₀) (hm_mem j m hm), zpow_zero]

/-- **Injectivity of `a.φ` and `a.IsAmple`** from a projective embedding with homogeneous coordinates
given by `EntireLaurent.eval x (F j)` and injectivity on the unit torus. -/
theorem isAmple_of_projective_entire
    {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} {ι : Type} [Fintype ι] (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) {m_rat : ℕ} (hm_rat : 0 < m_rat)
    (F : ι → EntireLaurent K g)
    (hF : ∀ N : ℕ, 1 ≤ N → Ideal.span (Set.range fun j ↦ (F j).toPolyannulus
      (symmBox (‖ϖ‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) g N)) = ⊤)
    (Y : Subgroup (Fin g → Kˣ)) (hY : IsPeriodLattice Y)
    (h_period : ∀ y : Y, ∀ j₁ j₂ : ι, EntireLaurent.translate y.1 (F j₁) * F j₂ = EntireLaurent.translate y.1 (F j₂) * F j₁)
    (A : Over (Spec (CommRingCat.of K))) (L : New.LineBundle A.left ι) (hL : L.IsProjEmbedding A.hom)
    (u : (Fin g → Kˣ) → (Spec (CommRingCat.of K) ⟶ A.left)) (hu_hom : ∀ x : Fin g → Kˣ, u x ≫ A.hom = 𝟙 _)
    (hu_coords : ∀ x : Fin g → Kˣ, L.IsHomogeneousCoords (u x) (fun j ↦ EntireLaurent.eval x (F j)))
    (hu_inj_unit : ∀ x : Fin g → Kˣ, (∀ i, ‖(x i : K)‖ = 1) → u x = u 1 → x = 1) :
    let a := entireAutomorphyFactorOfProjective ϖ hϖ0 hϖ1 hm_rat F hF Y h_period
    Function.Injective a.φ ∧ a.IsAmple := by
  intro a
  have hF_mem := mem_thetaSpace_entireAutomorphyFactorOfProjective ϖ hϖ0 hϖ1 hm_rat F hF Y h_period
  obtain ⟨j₀, m₀, hm₀⟩ := exists_nonzero_coeff_of_span F (hF 1 le_rfl)
  have hφ_inj : Function.Injective a.φ := fun y₁ y₂ hφ12 ↦ by
    by_contra hne
    let y : Y := y₁ * y₂⁻¹
    have hy1 : y ≠ 1 := fun h ↦ hne (Subtype.ext (mul_inv_eq_one.mp (congrArg Subtype.val h)))
    have hφy : a.φ y = 0 := by simp [y, hφ12]
    obtain ⟨x, hx_norm, hx_ne, heval_eq⟩ := exists_torus_unit_eval_eq_of_φ_eq_zero ϖ hϖ0 hϖ1 j₀ m₀ hm₀ hY a hF_mem hy1 hφy
    have hfun : (fun j ↦ EntireLaurent.eval (K := K) x (F j)) = (evalChar m₀ x).val • fun j ↦ EntireLaurent.eval (K := K) 1 (F j) :=
      funext heval_eq
    have hux_coords : L.IsHomogeneousCoords (u x) ((evalChar m₀ x).val • fun j ↦ EntireLaurent.eval (K := K) 1 (F j)) := by
      rw [← hfun]; exact hu_coords x
    exact hx_ne (hu_inj_unit x hx_norm <| hL.eq_of_isHomogeneousCoords ((hu_hom x).trans (hu_hom 1).symm)
      hux_coords ((hu_coords 1).smul (evalChar m₀ x).isUnit) (L.exists_landsIn (u x)))
  exact ⟨hφ_inj, a.isAmple_of_exists_equivariant hY hφ_inj ⟨F j₀, fun h ↦ hm₀ (by simp [h]), hF_mem j₀⟩⟩
end Ampleness
end Lib.AlgebraicGeometry.Degeneration
