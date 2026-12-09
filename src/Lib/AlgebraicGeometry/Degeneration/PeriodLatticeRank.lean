module

public import Lib.AlgebraicGeometry.Degeneration.PeriodLatticeCompact
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.TypeStar

/-!
# Period Lattices: Discreteness and Finite-Index Rank-g Sublattices

Develops:
1. `discrete_logNorm_ker`: discreteness of `u.ker` in a polyannulus neighborhood of `1` yields
   injectivity of `logNorm` on `u.ker` and uniform discreteness in `ℝ^g`.
2. `valInt`, `valIntSubmodule`, and `exists_rank_g_basis_of_finite_quotient`: a finite-quotient
   condition over a discrete-valuation subfield `E ⊆ K` forces `valInt` to embed `Y_E` onto a
   finite-index subgroup of `Fin g → ℤ`, giving a `ℤ`-basis of `Y_E` whose `logNorm` is
   `ℝ`-linearly independent.
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration

open Metric Module Submodule

section Discreteness

/-- Discreteness of `u.ker` in a polyannulus neighborhood of `1` implies injectivity of `logNorm`
on `u.ker` and a uniform positive lower bound on `‖logNorm y‖_∞` for `y ∈ u.ker \ {1}`. -/
theorem discrete_logNorm_ker {K A : Type*} [NormedField K] [CommGroup A] {g : ℕ}
    (u : (Fin g → Kˣ) →* A)
    (h_discr : ∃ δ' ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ u.ker, y ∈ torusPolyannulus K g δ' → y = 1) :
    (∀ y ∈ u.ker, (∀ i, ‖(y i : K)‖ = 1) → y = 1) ∧
      (∃ η > 0, ∀ y ∈ u.ker, y ≠ 1 → ∃ i, η ≤ |-Real.log ‖(y i : K)‖|) := by
  obtain ⟨δ', ⟨hδ0, hδ1⟩, hδ⟩ := h_discr
  refine ⟨fun y hy h1 ↦ hδ y hy (fun i ↦ ⟨by linarith [h1 i], by linarith [h1 i]⟩),
    min (-Real.log (1 - δ')) (Real.log (1 + δ')),
    lt_min (neg_pos.mpr (Real.log_neg (by linarith) (by linarith)))
      (Real.log_pos (by linarith)), fun y hy hne ↦ ?_⟩
  have hnot : ¬ y ∈ torusPolyannulus K g δ' := fun hmem ↦ hne (hδ y hy hmem)
  simp only [torusPolyannulus, Set.mem_ofPred_eq, not_forall, not_and, not_le] at hnot
  obtain ⟨i, hi⟩ := hnot
  refine ⟨i, ?_⟩
  have hpos : 0 < ‖(y i : K)‖ := norm_pos_iff.mpr (y i).ne_zero
  rcases lt_or_ge ‖(y i : K)‖ (1 - δ') with hlt | hge
  · exact (min_le_left _ _).trans
      ((neg_le_neg (Real.log_le_log hpos hlt.le)).trans (le_abs_self _))
  · exact (min_le_right _ _).trans
      ((Real.log_le_log (by linarith) (hi hge).le).trans (by rw [abs_neg]; exact le_abs_self _))

end Discreteness

section SublatticeRank

/-- Coordinatewise unit embedding `(Fin g → Eˣ) →* (Fin g → Kˣ)` induced by `ι : E →+* K`. -/
def torusMap {E K : Type*} [Ring E] [Ring K] (ι : E →+* K) (g : ℕ) :
    (Fin g → Eˣ) →* (Fin g → Kˣ) where
  toFun x i := Units.map ι.toMonoidHom (x i)
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _

/-- Discrete-valuation integer exponent map `x ↦ (i ↦ k_i)` where `‖x i‖ = c ^ k_i`. -/
def valInt {E : Type*} [NormedField E] (g : ℕ) {c : ℝ}
    (hc : ∀ x : Eˣ, ∃ k : ℤ, ‖(x : E)‖ = c ^ k) (x : Fin g → Eˣ) (i : Fin g) : ℤ :=
  Classical.choose (hc (x i))

theorem valInt_spec {E : Type*} [NormedField E] {g : ℕ} {c : ℝ}
    (hc : ∀ x : Eˣ, ∃ k : ℤ, ‖(x : E)‖ = c ^ k) (x : Fin g → Eˣ) (i : Fin g) :
    ‖(x i : E)‖ = c ^ valInt g hc x i :=
  Classical.choose_spec (hc (x i))

theorem valInt_mul {E : Type*} [NormedField E] {g : ℕ} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hc : ∀ x : Eˣ, ∃ k : ℤ, ‖(x : E)‖ = c ^ k) (x y : Fin g → Eˣ) :
    valInt g hc (x * y) = valInt g hc x + valInt g hc y := by
  ext i; apply (zpow_right_strictAnti₀ hc0 hc1).injective; dsimp only
  rw [Pi.add_apply, zpow_add₀ hc0.ne', ← valInt_spec hc x i, ← valInt_spec hc y i,
    ← valInt_spec hc (x * y) i, Pi.mul_apply, Units.val_mul, norm_mul]

theorem valInt_eq_zero_iff {E : Type*} [NormedField E] {g : ℕ} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hc : ∀ x : Eˣ, ∃ k : ℤ, ‖(x : E)‖ = c ^ k) (x : Fin g → Eˣ) :
    valInt g hc x = 0 ↔ x ∈ unitTorusSubgroup E g := by
  refine ⟨fun h i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · rw [valInt_spec hc x i, congr_fun h i, Pi.zero_apply, zpow_zero]
  · apply (zpow_right_strictAnti₀ hc0 hc1).injective; dsimp only
    rw [Pi.zero_apply, zpow_zero, ← valInt_spec hc x i, h i]

/-- Image of a subgroup `Y_E ≤ (Fin g → Eˣ)` under `valInt`, as a `ℤ`-submodule of `Fin g → ℤ`. -/
def valIntSubmodule {E : Type*} [NormedField E] {g : ℕ} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hc : ∀ x : Eˣ, ∃ k : ℤ, ‖(x : E)‖ = c ^ k) (Y_E : Subgroup (Fin g → Eˣ)) :
    Submodule ℤ (Fin g → ℤ) where
  carrier := {z | ∃ y ∈ Y_E, valInt g hc y = z}
  zero_mem' := ⟨1, Y_E.one_mem, (valInt_eq_zero_iff hc0 hc1 hc _).mpr (unitTorusSubgroup E g).one_mem⟩
  add_mem' := by rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩; exact ⟨y₁ * y₂, Y_E.mul_mem hy₁ hy₂, valInt_mul hc0 hc1 hc y₁ y₂⟩
  smul_mem' := by
    rintro k _ ⟨y, hy, rfl⟩; refine ⟨y ^ k, Y_E.zpow_mem hy k, funext fun i ↦ ?_⟩
    apply (zpow_right_strictAnti₀ hc0 hc1).injective; dsimp only
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul, ← valInt_spec hc y i,
      ← norm_zpow, ← Units.val_zpow_eq_zpow_val, ← Pi.pow_apply, ← valInt_spec hc (y ^ k) i]

theorem finite_quotient_of_smul_mem {g : ℕ} (N : Submodule ℤ (Fin g → ℤ)) {d : ℤ}
    (hd : d ≠ 0) (hdiv_mem : ∀ m : Fin g → ℤ, (fun i ↦ d * m i) ∈ N) :
    Finite ((Fin g → ℤ) ⧸ N) := by
  have : NeZero d.natAbs := ⟨Int.natAbs_ne_zero.mpr hd⟩
  refine Finite.of_surjective (fun z : Fin g → ZMod d.natAbs ↦
    Submodule.Quotient.mk (fun i ↦ (z i).val)) fun q ↦ ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine ⟨fun i ↦ (z i : ZMod d.natAbs), ?_⟩
  rw [Submodule.Quotient.eq]
  have hdiv : ∀ i : Fin g, ∃ m : ℤ, ((z i : ZMod d.natAbs).val : ℤ) - z i = d * m := fun i ↦ by
    have hm : (((z i : ZMod d.natAbs).val : ℤ) : ZMod d.natAbs) = (z i : ZMod d.natAbs) := by simp
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd] at hm
    exact hm
  choose m hm using hdiv
  have hfun : (fun i ↦ ((z i : ZMod d.natAbs).val : ℤ)) - z = fun i ↦ d * m i := funext hm
  rw [hfun]; exact hdiv_mem m

theorem valInt_of_fin_index_submodule {g : ℕ} (N : Submodule ℤ (Fin g → ℤ))
    (hfin : Finite ((Fin g → ℤ) ⧸ N)) :
    ∃ b : Basis (Fin g) ℤ N, LinearIndependent ℝ (fun j i ↦ ((b j : Fin g → ℤ) i : ℝ)) := by
  let d : ℕ := Nat.card ((Fin g → ℤ) ⧸ N)
  have hd_pos : 0 < d := Nat.card_pos
  have hd_mem : ∀ z : Fin g → ℤ, (d : ℤ) • z ∈ N := fun z ↦ by
    rw [← Submodule.Quotient.mk_eq_zero]
    change (d : ℤ) • Submodule.Quotient.mk (p := N) z = 0
    rw [natCast_zsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero]
    exact addOrderOf_dvd_natCard _
  obtain ⟨n, _, bN, f, _, _⟩ := N.smithNormalForm (Pi.basisFun ℤ (Fin g))
  have hle : n ≤ g := by simpa using Fintype.card_le_of_injective f f.injective
  let v : Fin n → (Fin g → ℝ) := fun j i ↦ ((bN j : Fin g → ℤ) i : ℝ)
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := fun w _ ↦ by
    have hpi : ∀ i : Fin g, Pi.single i (1 : ℝ) ∈ Submodule.span ℝ (Set.range v) := fun i ↦ by
      have hiN : (d : ℤ) • Pi.single i (1 : ℤ) ∈ N := hd_mem _
      have hk' : ∀ k, ∑ j : Fin n, bN.repr ⟨(d : ℤ) • Pi.single i 1, hiN⟩ j * (bN j : Fin g → ℤ) k =
          (d : ℤ) * (Pi.single i (1 : ℤ) : Fin g → ℤ) k := fun k ↦ by
        calc ∑ j : Fin n, bN.repr ⟨(d : ℤ) • Pi.single i 1, hiN⟩ j * (bN j : Fin g → ℤ) k
            = ((∑ j : Fin n, bN.repr ⟨(d : ℤ) • Pi.single i 1, hiN⟩ j • bN j : N) : Fin g → ℤ) k := by
              simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          _ = ((d : ℤ) • (Pi.single i (1 : ℤ) : Fin g → ℤ)) k := by rw [bN.sum_repr]
      have hsum : (d : ℝ) • Pi.single i (1 : ℝ) = ∑ j : Fin n, (bN.repr ⟨_, hiN⟩ j : ℝ) • v j := by
        ext k
        calc ((d : ℝ) • Pi.single i (1 : ℝ)) k
            = (((d : ℤ) * (Pi.single i (1 : ℤ) : Fin g → ℤ) k : ℤ) : ℝ) := by
              by_cases hik : k = i <;> simp [hik]
          _ = ((∑ j : Fin n, bN.repr ⟨(d : ℤ) • Pi.single i 1, hiN⟩ j * (bN j : Fin g → ℤ) k : ℤ) : ℝ) := by
              rw [hk' k]
          _ = (∑ j : Fin n, (bN.repr ⟨_, hiN⟩ j : ℝ) • v j) k := by
              push_cast; simp [v, Finset.sum_apply, smul_eq_mul]
      have hpi_eq : Pi.single i (1 : ℝ) = (d : ℝ)⁻¹ • ((d : ℝ) • Pi.single i (1 : ℝ)) :=
        (inv_smul_smul₀ (Nat.cast_ne_zero.mpr hd_pos.ne') _).symm
      rw [hpi_eq, hsum]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    rw [← Finset.univ_sum_single w]
    exact Submodule.sum_mem _ fun i _ ↦ by
      have hwi : Pi.single i (w i) = w i • Pi.single i (1 : ℝ) := by
        ext k; by_cases hik : k = i <;> simp [hik]
      rw [hwi]; exact Submodule.smul_mem _ _ (hpi i)
  have hge : g ≤ n := by
    have hfr := Submodule.finrank_mono hspan
    rw [finrank_top, Module.finrank_fin_fun] at hfr
    exact hfr.trans ((finrank_range_le_card v).trans (by simp))
  let e : Fin g ≃ Fin n := (Equiv.cast (congrArg Fin (le_antisymm hle hge))).symm
  let bN' : Basis (Fin g) ℤ N := bN.reindex e.symm
  refine ⟨bN', linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)⟩
  convert hspan using 2
  ext x; exact ⟨fun ⟨j, hj⟩ ↦ ⟨e j, by simpa [bN', v] using hj⟩,
    fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa [bN', v] using hj⟩⟩

theorem mem_closure_range_iff_prod_zpow {G : Type*} [CommGroup G] {g : ℕ} (f : Fin g → G)
    {z : G} (hz : z ∈ Subgroup.closure (Set.range f)) :
    ∃ c : Fin g → ℤ, ∏ j, f j ^ c j = z := by
  let S : Subgroup G :=
    { carrier := {w | ∃ c : Fin g → ℤ, ∏ j, f j ^ c j = w}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, by simp [zpow_add, Finset.prod_mul_distrib]⟩
      inv_mem' := by rintro _ ⟨c, rfl⟩; exact ⟨-c, by simp [Finset.prod_inv_distrib]⟩ }
  exact (Subgroup.closure_le (K := S)).mpr (by
    rintro _ ⟨j, rfl⟩; classical exact ⟨Pi.single j 1, by simp [Pi.single_apply, Finset.prod_ite_eq']⟩) hz

/-- Given a discrete-valuation subfield `E ⊆ K` (`NontriviallyNormedField E`) such that
`(Fin g → Eˣ) ⧸ (unitTorusSubgroup E g ⊔ Y_E)` is finite and `u.ker` has no nontrivial unit-norm
elements, `valInt` embeds `Y_E` onto a finite-index subgroup of `Fin g → ℤ`, and `Y_E` is free
abelian of rank `g` with `ℝ`-linearly independent `logNorm`. -/
theorem exists_rank_g_basis_of_finite_quotient {E K A : Type*} [NontriviallyNormedField E]
    [NormedField K] [CommGroup A] {g : ℕ} (ι : E →+* K) (hι : ∀ e : E, ‖ι e‖ = ‖e‖)
    (u : (Fin g → Kˣ) →* A) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hc : ∀ x : Eˣ, ∃ k : ℤ, ‖(x : E)‖ = c ^ k)
    (h_fin : Finite ((Fin g → Eˣ) ⧸ (unitTorusSubgroup E g ⊔ u.ker.comap (torusMap ι g))))
    (h_inj : ∀ y ∈ u.ker, (∀ i, ‖(y i : K)‖ = 1) → y = 1) :
    let Y_E : Subgroup (Fin g → Eˣ) := u.ker.comap (torusMap ι g)
    Set.InjOn (valInt g hc) Y_E ∧
      Finite ((Fin g → ℤ) ⧸ valIntSubmodule hc0 hc1 hc Y_E) ∧
      ∃ bE : Fin g → Y_E,
        LinearIndependent ℝ (fun j i ↦ -Real.log ‖ι ((bE j).1 i : E)‖) ∧
        Subgroup.closure (Set.range fun j ↦ (bE j).1) = Y_E := by
  intro Y_E
  have hinj_YE : Set.InjOn (valInt g hc) Y_E := fun y₁ hy₁ y₂ hy₂ heq ↦ by
    have hdiff : valInt g hc (y₁ * y₂⁻¹) = 0 := by
      have h0 := valInt_mul hc0 hc1 hc (y₁ * y₂⁻¹) y₂
      rw [inv_mul_cancel_right, heq] at h0
      exact add_right_cancel (b := valInt g hc y₂) (by rw [← h0, zero_add])
    have h1 : torusMap ι g (y₁ * y₂⁻¹) = 1 := h_inj _ (Y_E.mul_mem hy₁ (Y_E.inv_mem hy₂))
      fun i ↦ by simpa [torusMap, hι] using (valInt_eq_zero_iff hc0 hc1 hc _).mp hdiff i
    have hinj_map : Function.Injective (torusMap ι g) := fun a b hab ↦ funext fun i ↦
      Units.ext (ι.injective (by simpa [torusMap] using congr_arg Units.val (congr_fun hab i)))
    exact mul_inv_eq_one.mp (hinj_map (h1.trans (torusMap ι g).map_one.symm))
  let R : Submodule ℤ (Fin g → ℤ) := valIntSubmodule hc0 hc1 hc ⊤
  let N : Submodule ℤ (Fin g → ℤ) := valIntSubmodule hc0 hc1 hc Y_E
  have hfin_R : Finite (R ⧸ N.comap R.subtype) := by
    refine Finite.of_surjective (fun q : (Fin g → Eˣ) ⧸ (unitTorusSubgroup E g ⊔ Y_E) ↦
      Submodule.Quotient.mk ⟨valInt g hc (Quotient.out q), ⟨Quotient.out q, trivial, rfl⟩⟩) fun r ↦ ?_
    obtain ⟨⟨_, ⟨x, _, rfl⟩⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ r
    refine ⟨QuotientGroup.mk x, ?_⟩
    rw [Submodule.Quotient.eq]
    have hq : Quotient.out (QuotientGroup.mk (s := unitTorusSubgroup E g ⊔ Y_E) x) * x⁻¹ ∈
        unitTorusSubgroup E g ⊔ Y_E := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul (N := unitTorusSubgroup E g ⊔ Y_E),
        QuotientGroup.mk_inv, QuotientGroup.out_eq', mul_inv_cancel]
    obtain ⟨u₁, hu₁, u₂, hu₂, hprod⟩ := Subgroup.mem_sup.mp hq
    have h1 := valInt_mul hc0 hc1 hc u₁ u₂
    rw [hprod, (valInt_eq_zero_iff hc0 hc1 hc u₁).mpr hu₁, zero_add] at h1
    have h2 := valInt_mul hc0 hc1 hc (Quotient.out (QuotientGroup.mk (s := unitTorusSubgroup E g ⊔ Y_E) x) * x⁻¹) x
    rw [inv_mul_cancel_right] at h2
    refine ⟨u₂, hu₂, ?_⟩
    change valInt g hc u₂ = valInt g hc (Quotient.out (QuotientGroup.mk (s := unitTorusSubgroup E g ⊔ Y_E) x)) - valInt g hc x
    rw [← h1]
    exact eq_sub_of_add_eq h2.symm
  have hfin_Z_R : Finite ((Fin g → ℤ) ⧸ R) := by
    obtain ⟨x₀, hx₀⟩ := NormedField.exists_one_lt_norm E
    let u₀ : Eˣ := Units.mk0 x₀ (norm_pos_iff.mp (by linarith))
    let k₀ : ℤ := Classical.choose (hc u₀)
    have hk₀_spec : ‖(u₀ : E)‖ = c ^ k₀ := Classical.choose_spec (hc u₀)
    have hk₀ : k₀ ≠ 0 := fun h0 ↦ by
      rw [h0, zpow_zero] at hk₀_spec; linarith [show ‖(u₀ : E)‖ = ‖x₀‖ from rfl]
    refine finite_quotient_of_smul_mem R hk₀ fun m ↦ ⟨fun i ↦ u₀ ^ m i, trivial, funext fun i ↦ ?_⟩
    apply (zpow_right_strictAnti₀ hc0 hc1).injective; dsimp only
    rw [← valInt_spec hc (fun i ↦ u₀ ^ m i) i, Units.val_zpow_eq_zpow_val, norm_zpow,
      hk₀_spec, ← zpow_mul]
  have hfin_N : Finite ((Fin g → ℤ) ⧸ N) := by
    refine Finite.of_surjective (fun p : (R ⧸ N.comap R.subtype) × ((Fin g → ℤ) ⧸ R) ↦
      Submodule.Quotient.mk ((Quotient.out p.1 : R).1 + Quotient.out p.2)) fun q ↦ ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    let qR := Submodule.Quotient.mk (p := R) z
    have hmemR : z - Quotient.out qR ∈ R := (Submodule.Quotient.eq R).mp (Quotient.out_eq qR).symm
    let pR : R ⧸ N.comap R.subtype := Submodule.Quotient.mk ⟨z - Quotient.out qR, hmemR⟩
    refine ⟨(pR, qR), ?_⟩
    rw [Submodule.Quotient.eq]
    have hpR : (Quotient.out pR : R).1 - (z - Quotient.out qR) ∈ N :=
      (Submodule.Quotient.eq (N.comap R.subtype)).mp (Quotient.out_eq pR)
    have heq : (Quotient.out pR : R).1 + Quotient.out qR - z =
        (Quotient.out pR : R).1 - (z - Quotient.out qR) := by abel
    exact heq ▸ hpR
  obtain ⟨bN, hb_lin⟩ := valInt_of_fin_index_submodule N hfin_N
  choose bE_raw hbE_mem hbE_val using fun j : Fin g ↦ (bN j).2
  let bE : Fin g → Y_E := fun j ↦ ⟨bE_raw j, hbE_mem j⟩
  refine ⟨hinj_YE, hfin_N, bE, ?_, ?_⟩
  · have hscale : (fun j i ↦ -Real.log ‖ι ((bE j).1 i : E)‖) =
        fun j ↦ (-Real.log c) • (fun i ↦ ((bN j : Fin g → ℤ) i : ℝ)) := by
      ext j i
      rw [hι, valInt_spec hc (bE j).1 i, Real.log_zpow, Pi.smul_apply, smul_eq_mul,
        ← show valInt g hc (bE j).1 i = (bN j : Fin g → ℤ) i from congr_fun (hbE_val j) i]
      ring
    rw [hscale]
    exact hb_lin.map' (LinearMap.lsmul ℝ (Fin g → ℝ) (-Real.log c))
      (LinearMap.ker_eq_bot.mpr (smul_right_injective _ (neg_ne_zero.mpr (Real.log_neg hc0 hc1).ne)))
  · refine le_antisymm ((Subgroup.closure_le (K := Y_E)).mpr fun _ ⟨j, hj⟩ ↦ hj ▸ hbE_mem j) fun y hy ↦ ?_
    have hyN : valInt g hc y ∈ N := ⟨y, hy, rfl⟩
    let w : Fin g → Eˣ := ∏ j : Fin g, (bE j).1 ^ (bN.repr ⟨valInt g hc y, hyN⟩ j)
    have hw_val : valInt g hc w = valInt g hc y := by
      have h1 : ∀ s : Finset (Fin g), ∀ f : Fin g → Fin g → Eˣ,
          valInt g hc (∏ j ∈ s, f j) = ∑ j ∈ s, valInt g hc (f j) := fun s f ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simpa using (valInt_eq_zero_iff hc0 hc1 hc 1).mpr (unitTorusSubgroup E g).one_mem
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, valInt_mul hc0 hc1 hc, ih]
      rw [h1]; ext i
      have hsum' : ∑ j : Fin g, bN.repr ⟨valInt g hc y, hyN⟩ j * (bN j : Fin g → ℤ) i = valInt g hc y i := by
        calc ∑ j : Fin g, bN.repr ⟨valInt g hc y, hyN⟩ j * (bN j : Fin g → ℤ) i
            = ((∑ j : Fin g, bN.repr ⟨valInt g hc y, hyN⟩ j • bN j : N) : Fin g → ℤ) i := by
              simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          _ = valInt g hc y i := by rw [bN.sum_repr]
      rw [← hsum', Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      apply (zpow_right_strictAnti₀ hc0 hc1).injective; dsimp only
      rw [← valInt_spec hc _ i, Pi.pow_apply, Units.val_zpow_eq_zpow_val, norm_zpow,
        valInt_spec hc (bE j).1 i, show valInt g hc (bE j).1 i = (bN j : Fin g → ℤ) i from
          congr_fun (hbE_val j) i, ← zpow_mul, mul_comm]
    rw [hinj_YE hy (Y_E.prod_mem fun j _ ↦ Y_E.zpow_mem (bE j).2 _) hw_val.symm]
    exact Subgroup.prod_mem _ fun j _ ↦ Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self j)) _

end SublatticeRank

end Lib.AlgebraicGeometry.Degeneration
