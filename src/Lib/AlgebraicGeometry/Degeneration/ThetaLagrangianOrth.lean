module

public import Lib.AlgebraicGeometry.Degeneration.ThetaHeisenberg
import Lib.AlgebraicGeometry.Degeneration.ThetaValuationBase
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Lagrangian Orthogonality and `[2]^*`-Rigidity

Provides two algebraic bridges for `ThetaHeisenbergMatch` and `TwoTorsionTriv`:
1. `lagrangian_orth_of_commutator`: finite abelian character duality deriving the Lagrangian
   orthogonality condition from commutator vanishing on `Lg` and injectivity of `x_tor`.
2. `powTwoLaurent`, `powTwoLaurent_mul_monomial_equivariant`, and `unique_rigidTwoUnit`:
   `[2]^* L ≅ L^{⊗4}` rigidity on `EntireLaurent K g`.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology Matrix

namespace Lib.AlgebraicGeometry.Degeneration

section Helpers

private lemma evalChar_inv_right' {G : Type*} [CommGroup G] {g : ℕ} (m : Fin g → ℤ) (x : Fin g → G) :
    evalChar m x⁻¹ = (evalChar m x)⁻¹ := by simp only [evalChar, Pi.inv_apply, inv_zpow, Finset.prod_inv_distrib]

private lemma eq_two_nsmul_ediv {g : ℕ} {m : Fin g → ℤ} (h : ∀ i : Fin g, (2 : ℤ) ∣ m i) : m = 2 • fun i ↦ m i / 2 :=
  funext fun i ↦ by rw [Pi.smul_apply, two_nsmul]; have := Int.mul_ediv_cancel' (h i); omega

private lemma natCard_le_of_inj_addChar {G H K : Type*} [Finite G] [Finite H] [AddCommGroup G] [Field K]
    (f : H → AddChar G K) (hf : Function.Injective f) : Nat.card H ≤ Nat.card G := by
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite H
  have hli : LinearIndependent K (fun h : H ↦ (⇑(f h).toMonoidHom : Multiplicative G → K)) :=
    (linearIndependent_monoidHom (Multiplicative G) K).comp (fun h ↦ (f h).toMonoidHom)
      fun _ _ heq ↦ hf (AddChar.toMonoidHomEquiv.injective heq)
  simpa [Nat.card_eq_fintype_card, Module.finrank_fintype_fun_eq_card] using hli.fintype_card_le_finrank

private lemma monomial_mul_coeff {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} (χ : Fin g → ℤ) (c : K) (f : EntireLaurent K g) (m : Fin g → ℤ) :
    (EntireLaurent.monomial χ c * f).coeff m = c * f.coeff (m - χ) := by
  rw [EntireLaurent.mul_coeff, tsum_eq_single χ (fun a ha ↦ by simp [ha])]; simp [EntireLaurent.monomial_coeff]

end Helpers

section LagrangianOrthogonality

theorem evalChar_comm_eq_of_thetaTranslate_comm
    {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ}
    {x₁ x₂ : Fin g → Kˣ} {χ₁ χ₂ : Fin g → ℤ} {c₁ c₂ : Kˣ} {f : EntireLaurent K g} (hf : f ≠ 0)
    (hcomm : thetaTranslate x₁ χ₁ c₁ (thetaTranslate x₂ χ₂ c₂ f) =
      thetaTranslate x₂ χ₂ c₂ (thetaTranslate x₁ χ₁ c₁ f)) : evalChar χ₂ x₁ = evalChar χ₁ x₂ := by
  rw [thetaTranslate_commutator x₁ x₂ χ₁ χ₂ c₁ c₂ f] at hcomm
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fin g → ℤ, f.coeff m₀ ≠ 0 := by by_contra! h; exact hf (EntireLaurent.ext h)
  have hne : (thetaTranslate x₂ χ₂ c₂ (thetaTranslate x₁ χ₁ c₁ f)).coeff (m₀ + χ₁ + χ₂) ≠ 0 := by
    rw [thetaTranslate_coeff_add, thetaTranslate_coeff_add]
    exact mul_ne_zero (mul_ne_zero c₂.ne_zero (Units.ne_zero _)) (mul_ne_zero (mul_ne_zero c₁.ne_zero (Units.ne_zero _)) hm₀)
  have hcoeff := congrArg (fun p : EntireLaurent K g ↦ p.coeff (m₀ + χ₁ + χ₂)) hcomm
  rw [EntireLaurent.smul_coeff] at hcoeff
  exact eq_of_mul_inv_eq_one (Units.ext (mul_right_cancel₀ hne (by simpa using hcoeff)))

theorem lagrangian_orth_of_commutator
    {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} {Y : Subgroup (Fin g → Kˣ)} {a : EntireAutomorphyFactor K g Y} (ha : a.IsAmple)
    {T : Type*} [AddCommGroup T] [Fintype T] (Lg H_tor : AddSubgroup T) {d : ℕ}
    (hd_eq : d = Nat.card ((Fin g → ℤ) ⧸ a.polRange)) (hLg_card : Nat.card Lg = d) (_hHtor_card : Nat.card H_tor = d)
    (x_of : T → Fin g → Kˣ) (χ_of : T → Fin g → ℤ)
    (hcompat : ∀ s : T, ∀ y : Y, evalChar (χ_of s) y.1 = evalChar (a.φ y) (x_of s))
    (hχ_add : ∀ s₁ s₂ : T, χ_of (s₁ + s₂) - (χ_of s₁ + χ_of s₂) ∈ a.polRange) (hHtor_def : ∀ s : T, s ∈ H_tor ↔ χ_of s ∈ a.polRange)
    (x_tor : H_tor → Fin g → Kˣ) (hx_tor_def : ∀ h : H_tor, ∃ y : Y, a.φ y = χ_of h.1 ∧ x_tor h = x_of h.1 * y.1⁻¹)
    (hx_tor_inj : Function.Injective x_tor) (h_comm_Lg : ∀ l₁ l₂ : Lg, evalChar (χ_of l₂.1) (x_of l₁.1) = evalChar (χ_of l₁.1) (x_of l₂.1)) :
    let L₀ := (AddSubgroup.closure (Set.range fun l : Lg ↦ χ_of l.1)) ⊔ a.polRange
    ∀ χ : Fin g → ℤ, (∀ l : Lg, ∀ hl : l.1 ∈ H_tor, evalChar χ (x_tor ⟨l.1, hl⟩) = 1) → χ ∈ L₀ := by
  classical
  intro L₀ χ hχ_perp
  let Q := (Fin g → ℤ) ⧸ a.polRange
  have hQ_fin : Finite Q := a.finite_quotient_polRange ha.1 ha.2.1
  let _ : Fintype Q := Fintype.ofFinite Q
  have hx_tor_pol : ∀ (h : H_tor) (y : Y), evalChar (a.φ y) (x_tor h) = 1 := fun h y ↦ by
    obtain ⟨y_h, hy_h, hx_eq⟩ := hx_tor_def h
    rw [hx_eq, evalChar_mul, evalChar_inv_right', a.pairing_symm y y_h, hy_h, ← hcompat h.1 y, mul_inv_cancel]
  let pair : H_tor → AddChar Q K := fun h ↦
    AddChar.toAddMonoidHomEquiv.symm <| QuotientAddGroup.lift a.polRange
      { toFun := fun ξ ↦ Additive.ofMul (evalChar ξ (x_tor h)).val
        map_zero' := by simp
        map_add' := fun ξ₁ ξ₂ ↦ by simp [evalChar_add, Units.val_mul, ofMul_mul] }
      fun ξ hξ ↦ by obtain ⟨y, rfl⟩ := a.mem_polRange.mp hξ; simp [hx_tor_pol h y]
  have hpair_apply : ∀ (h : H_tor) (ξ : Fin g → ℤ),
      pair h (QuotientAddGroup.mk' a.polRange ξ) = (evalChar ξ (x_tor h)).val := fun _ _ ↦ rfl
  have hpair_inj : Function.Injective pair := fun h₁ h₂ heq ↦ hx_tor_inj <| funext fun i ↦ Units.ext <| by
    have h1 : ∀ h : H_tor, (evalChar (Pi.single i 1) (x_tor h)).val = (x_tor h i : K) := fun h ↦ by
      rw [evalChar, Finset.prod_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp), Pi.single_eq_same, zpow_one]
    have hi := DFunLike.ext_iff.mp heq (QuotientAddGroup.mk' a.polRange (Pi.single i 1))
    rwa [hpair_apply, hpair_apply, h1 h₁, h1 h₂] at hi
  let K₀ : AddSubgroup T := Lg ⊓ H_tor
  let ψ_Lg : Lg →+ Q :=
    { toFun := fun l ↦ QuotientAddGroup.mk' a.polRange (χ_of l.1)
      map_zero' := (QuotientAddGroup.eq_zero_iff _).mpr <| by
        have h00 := hχ_add 0 0; rw [add_zero, show χ_of 0 - (χ_of 0 + χ_of 0) = -χ_of 0 by abel] at h00
        exact a.polRange.neg_mem_iff.mp h00
      map_add' := fun l₁ l₂ ↦ by
        rw [← map_add, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq, AddSubgroup.coe_add,
          show -χ_of (l₁.1 + l₂.1) + (χ_of l₁.1 + χ_of l₂.1) = -(χ_of (l₁.1 + l₂.1) - (χ_of l₁.1 + χ_of l₂.1)) by abel]
        exact a.polRange.neg_mem (hχ_add l₁.1 l₂.1) }
  let M_Lg : AddSubgroup Q := ψ_Lg.range
  have hM_Lg_mem : ∀ ξ : Fin g → ℤ, QuotientAddGroup.mk' a.polRange ξ ∈ M_Lg ↔ ξ ∈ L₀ := fun ξ ↦ by
    constructor
    · rintro ⟨l, hl⟩
      have hdiff : ξ - χ_of l.1 ∈ a.polRange := (QuotientAddGroup.eq_zero_iff _).mp <| by
        change QuotientAddGroup.mk' a.polRange (ξ - χ_of l.1) = 0; rw [map_sub, sub_eq_zero, ← hl]; rfl
      rw [show ξ = χ_of l.1 + (ξ - χ_of l.1) by abel]; exact AddSubgroup.add_mem_sup (AddSubgroup.subset_closure ⟨l, rfl⟩) hdiff
    · intro hξ; obtain ⟨k₁, hk₁, k₂, hk₂, hsum⟩ := AddSubgroup.mem_sup.mp hξ
      have hmk : QuotientAddGroup.mk' a.polRange ξ = QuotientAddGroup.mk' a.polRange k₁ := by
        rw [← hsum, map_add]; simp only [QuotientAddGroup.mk'_apply]; rw [(QuotientAddGroup.eq_zero_iff k₂).mpr hk₂, add_zero]
      have hclos : ∀ k ∈ AddSubgroup.closure (Set.range fun l : Lg ↦ χ_of l.1), QuotientAddGroup.mk' a.polRange k ∈ M_Lg := fun k hk ↦ by
        induction hk using AddSubgroup.closure_induction with
        | mem x hx => obtain ⟨l, rfl⟩ := hx; exact ⟨l, rfl⟩
        | zero => rw [map_zero]; exact M_Lg.zero_mem
        | add x y _ _ hx hy => rw [map_add]; exact M_Lg.add_mem hx hy
        | neg x _ hx => rw [map_neg]; exact M_Lg.neg_mem hx
      rw [hmk]; exact hclos k₁ hk₁
  have hK₀_ker : Nat.card ψ_Lg.ker = Nat.card K₀ := Nat.card_congr
    { toFun := fun l ↦ ⟨l.1.1, ⟨l.1.2, (hHtor_def l.1.1).mpr ((QuotientAddGroup.eq_zero_iff _).mp l.2)⟩⟩
      invFun := fun k ↦ ⟨⟨k.1, k.2.1⟩, (QuotientAddGroup.eq_zero_iff _).mpr ((hHtor_def k.1).mp k.2.2)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hM_Lg_card : Nat.card M_Lg * Nat.card K₀ = d := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ_Lg).toEquiv, ← hK₀_ker, ← hLg_card]
    exact ψ_Lg.ker.index_mul_card
  let K₀_perp : AddSubgroup Q := ⨅ k : K₀, (pair ⟨k.1, k.2.2⟩).toAddMonoidHom.ker
  have hK₀_perp_iff : ∀ q : Q, q ∈ K₀_perp ↔ ∀ k : K₀, pair ⟨k.1, k.2.2⟩ q = 1 := fun q ↦ by
    simp only [K₀_perp, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker, AddChar.toAddMonoidHom_apply, ofMul_eq_zero]
  have hM_le_perp : M_Lg ≤ K₀_perp := by
    rintro _ ⟨l, rfl⟩; rw [hK₀_perp_iff]; intro k
    obtain ⟨y_k, hy_k, hx_eq⟩ := hx_tor_def ⟨k.1, k.2.2⟩
    change (evalChar (χ_of l.1) (x_tor ⟨k.1, k.2.2⟩)).val = 1
    rw [hx_eq, evalChar_mul, evalChar_inv_right', hcompat l.1 y_k, hy_k, h_comm_Lg l ⟨k.1, k.2.1⟩, mul_inv_cancel, Units.val_one]
  let pairQ : K₀ → AddChar (Q ⧸ K₀_perp) K := fun k ↦
    AddChar.toAddMonoidHomEquiv.symm <| QuotientAddGroup.lift K₀_perp (pair ⟨k.1, k.2.2⟩).toAddMonoidHom
      fun q hq ↦ by simpa [ofMul_eq_zero] using (hK₀_perp_iff q).mp hq k
  have hpairQ_inj : Function.Injective pairQ := fun k₁ k₂ heq ↦ by
    have hp : (⟨k₁.1, k₁.2.2⟩ : H_tor) = ⟨k₂.1, k₂.2.2⟩ := hpair_inj <| by
      ext q; exact DFunLike.ext_iff.mp heq (QuotientAddGroup.mk q)
    exact Subtype.ext (congrArg (Subtype.val : ↥H_tor → T) hp)
  have hperp_le : Nat.card K₀_perp ≤ Nat.card M_Lg := by
    have hmul : Nat.card (Q ⧸ K₀_perp) * Nat.card K₀_perp = d := K₀_perp.index_mul_card.trans hd_eq.symm
    have hle : Nat.card K₀ * Nat.card K₀_perp ≤ Nat.card K₀ * Nat.card M_Lg := by
      calc Nat.card K₀ * Nat.card K₀_perp ≤ Nat.card (Q ⧸ K₀_perp) * Nat.card K₀_perp :=
              Nat.mul_le_mul_right _ (natCard_le_of_inj_addChar pairQ hpairQ_inj)
        _ = d := hmul
        _ = Nat.card K₀ * Nat.card M_Lg := by rw [← hM_Lg_card, mul_comm]
    exact Nat.le_of_mul_le_mul_left hle Nat.card_pos
  exact (hM_Lg_mem χ).mp (AddSubgroup.eq_of_le_of_card_ge hM_le_perp hperp_le ▸
    (hK₀_perp_iff _).mpr fun k ↦ congrArg Units.val (hχ_perp ⟨k.1, k.2.1⟩ k.2.2))

theorem lagrangian_orth_of_commutator_eq
    {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} {Y : Subgroup (Fin g → Kˣ)} {a : EntireAutomorphyFactor K g Y} (ha : a.IsAmple)
    {T : Type*} [AddCommGroup T] [Fintype T] (Lg H_tor : AddSubgroup T) {d : ℕ}
    (hd_eq : d = Nat.card ((Fin g → ℤ) ⧸ a.polRange)) (hLg_card : Nat.card Lg = d) (hHtor_card : Nat.card H_tor = d)
    (x_of : T → Fin g → Kˣ) (χ_of : T → Fin g → ℤ)
    (hcompat : ∀ s : T, ∀ y : Y, evalChar (χ_of s) y.1 = evalChar (a.φ y) (x_of s))
    (hχ_add : ∀ s₁ s₂ : T, χ_of (s₁ + s₂) - (χ_of s₁ + χ_of s₂) ∈ a.polRange) (hHtor_def : ∀ s : T, s ∈ H_tor ↔ χ_of s ∈ a.polRange)
    (x_tor : H_tor → Fin g → Kˣ) (hx_tor_def : ∀ h : H_tor, ∃ y : Y, a.φ y = χ_of h.1 ∧ x_tor h = x_of h.1 * y.1⁻¹)
    (hx_tor_inj : Function.Injective x_tor) (h_comm_Lg : ∀ l₁ l₂ : Lg, evalChar (χ_of l₂.1) (x_of l₁.1) = evalChar (χ_of l₁.1) (x_of l₂.1)) :
    ∀ χ : Fin g → ℤ, (∀ (l : Lg) (y : Y), χ_of l.1 = a.φ y → evalChar χ (x_of l.1) = evalChar χ y.1) →
      χ ∈ (AddSubgroup.closure (Set.range fun l : Lg ↦ χ_of l.1)) ⊔ a.polRange := fun χ hχ ↦ by
  refine lagrangian_orth_of_commutator ha Lg H_tor hd_eq hLg_card hHtor_card x_of χ_of hcompat hχ_add hHtor_def
    x_tor hx_tor_def hx_tor_inj h_comm_Lg χ fun l hl ↦ ?_
  obtain ⟨y, hy, hx_eq⟩ := hx_tor_def ⟨l.1, hl⟩
  rw [hx_eq, evalChar_mul, evalChar_inv_right', hχ l y hy.symm, mul_inv_cancel]

end LagrangianOrthogonality

section PowTwoRigidity
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ}

private def sqRadii (r : PolyannulusRadii g) : PolyannulusRadii g :=
  ⟨fun i ↦ r.ρ i ^ 2, fun i ↦ r.R i ^ 2, fun i ↦ sq_pos_of_pos (r.pos i), fun i ↦ pow_le_pow_left₀ (r.pos i).le (r.le i) 2⟩

private lemma polyannulusWeight_two_nsmul (r : PolyannulusRadii g) (k : Fin g → ℤ) :
    polyannulusWeight r.ρ r.R (2 • k) = polyannulusWeight (sqRadii r).ρ (sqRadii r).R k := by
  simp only [polyannulusWeight, Pi.smul_apply, two_nsmul]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only [sqRadii]; split_ifs <;> first | omega | (rw [← two_mul, zpow_mul]; norm_cast)

/-- Pullback `[2]^* f(X) = f(X^2)` on `EntireLaurent K g`. -/
def powTwoLaurent (f : EntireLaurent K g) : EntireLaurent K g where
  coeff m := if ∀ i : Fin g, (2 : ℤ) ∣ m i then f.coeff (fun i ↦ m i / 2) else 0
  tendsto_zero r := by
    rw [Metric.tendsto_nhds]; intro ε hε; rw [eventually_cofinite]
    let r_sq := sqRadii r
    let S := {k : Fin g → ℤ | ε ≤ ‖f.coeff k‖ * polyannulusWeight r_sq.ρ r_sq.R k}
    have hS : S.Finite := (Metric.tendsto_nhds.mp (f.tendsto_zero r_sq) ε hε).subset fun k hk ↦ by
      change ¬ dist (‖f.coeff k‖ * polyannulusWeight r_sq.ρ r_sq.R k) 0 < ε
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (polyannulusWeight_pos r_sq.pos r_sq.le k).le), not_lt]
      exact hk
    refine (hS.image (fun k ↦ 2 • k)).subset fun m hm ↦ ?_
    simp only [Set.mem_ofPred_eq, not_lt, Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (polyannulusWeight_pos r.pos r.le m).le)] at hm
    by_cases hdiv : ∀ i : Fin g, (2 : ℤ) ∣ m i
    · have hm_eq := eq_two_nsmul_ediv hdiv
      have hm_w : polyannulusWeight r.ρ r.R m = polyannulusWeight r_sq.ρ r_sq.R (fun i ↦ m i / 2) := by
        conv_lhs => rw [hm_eq, polyannulusWeight_two_nsmul]
      have hc_eq : (if ∀ i, (2 : ℤ) ∣ m i then f.coeff (fun i ↦ m i / 2) else 0) = f.coeff (fun i ↦ m i / 2) := by split_ifs; rfl
      change ε ≤ ‖if ∀ i, (2 : ℤ) ∣ m i then f.coeff (fun i ↦ m i / 2) else 0‖ * polyannulusWeight r.ρ r.R m at hm
      rw [hc_eq, hm_w] at hm; exact ⟨fun i ↦ m i / 2, hm, hm_eq.symm⟩
    · simp only [hdiv, ↓reduceIte, norm_zero, zero_mul] at hm; exact absurd hm hε.not_ge

private lemma evalChar_two_nsmul {G : Type*} [CommGroup G] (k : Fin g → ℤ) (x : Fin g → G) :
    evalChar (2 • k) x = evalChar k (x ^ 2) := by
  simp only [evalChar, Pi.smul_apply, two_nsmul, Pi.pow_apply]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← two_mul, zpow_mul]; norm_cast

omit [IsUltrametricDist K] [CompleteSpace K] in
@[simp] theorem powTwoLaurent_coeff_two_nsmul (f : EntireLaurent K g) (k : Fin g → ℤ) :
    (powTwoLaurent f).coeff (2 • k) = f.coeff k := by
  have hdiv : ∀ i : Fin g, (2 : ℤ) ∣ (2 • k) i := fun i ↦ ⟨k i, by simp⟩
  have hk : (fun i ↦ (2 • k) i / 2) = k := funext fun i ↦ by
    rw [Pi.smul_apply, two_nsmul, ← two_mul]; exact Int.mul_ediv_cancel_left (k i) (by decide)
  change (if ∀ i : Fin g, (2 : ℤ) ∣ (2 • k) i then f.coeff (fun i ↦ (2 • k) i / 2) else 0) = f.coeff k
  split_ifs; exact congrArg f.coeff hk

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem powTwoLaurent_coeff_of_not_dvd (f : EntireLaurent K g) {m : Fin g → ℤ}
    (hm : ¬ ∀ i : Fin g, (2 : ℤ) ∣ m i) : (powTwoLaurent f).coeff m = 0 := by
  change (if ∀ i : Fin g, (2 : ℤ) ∣ m i then f.coeff (fun i ↦ m i / 2) else 0) = 0; split_ifs; rfl

theorem powTwoLaurent_eval (x : Fin g → Kˣ) (f : EntireLaurent K g) :
    EntireLaurent.eval (L := K) x (powTwoLaurent f) = EntireLaurent.eval (L := K) (x ^ 2) f := by
  let φ : (Fin g → ℤ) → (Fin g → ℤ) := fun k ↦ 2 • k
  have hφ_inj : Function.Injective φ := fun k₁ k₂ h ↦ funext fun i ↦ by
    have hi := congrFun h i; dsimp only [φ] at hi; rw [two_nsmul, two_nsmul, Pi.add_apply, Pi.add_apply] at hi; omega
  let G : (Fin g → ℤ) → K := fun m ↦ (powTwoLaurent f).coeff m * (evalChar m x).val
  have hG_zero : ∀ m ∉ Set.range φ, G m = 0 := fun m hm ↦ by
    have hnot : ¬ ∀ i : Fin g, (2 : ℤ) ∣ m i := fun hdiv ↦ hm ⟨fun i ↦ m i / 2, (eq_two_nsmul_ediv hdiv).symm⟩
    simp [G, powTwoLaurent_coeff_of_not_dvd f hnot]
  have hsG : HasSum (G ∘ φ) (EntireLaurent.eval (L := K) (x ^ 2) f) := by
    rw [EntireLaurent.eval_apply]
    convert (EntireLaurent.summable_eval_term (L := K) (x ^ 2) f).hasSum using 1
    ext k; dsimp only [Function.comp_apply, G, φ]
    rw [powTwoLaurent_coeff_two_nsmul, evalChar_two_nsmul, Algebra.algebraMap_self_apply]
  rw [EntireLaurent.eval_apply]; exact ((hφ_inj.hasSum_iff hG_zero).mp hsG).tsum_eq

theorem powTwoLaurent_translate (y : Fin g → Kˣ) (f : EntireLaurent K g) :
    EntireLaurent.translate y (powTwoLaurent f) = powTwoLaurent (EntireLaurent.translate (y ^ 2) f) := by
  ext m; rw [EntireLaurent.translate_coeff]
  by_cases hdiv : ∀ i : Fin g, (2 : ℤ) ∣ m i
  · rw [eq_two_nsmul_ediv hdiv, powTwoLaurent_coeff_two_nsmul, powTwoLaurent_coeff_two_nsmul,
      EntireLaurent.translate_coeff, evalChar_two_nsmul]
  · simp [powTwoLaurent_coeff_of_not_dvd _ hdiv]

theorem powTwoLaurent_monomial_mul (χ : Fin g → ℤ) (c : K) (f : EntireLaurent K g) :
    powTwoLaurent (EntireLaurent.monomial χ c * f) = EntireLaurent.monomial (2 • χ) c * powTwoLaurent f := by
  ext m; rw [monomial_mul_coeff]
  by_cases hdiv : ∀ i : Fin g, (2 : ℤ) ∣ m i
  · let k := fun i ↦ m i / 2
    rw [show m = 2 • k from eq_two_nsmul_ediv hdiv, powTwoLaurent_coeff_two_nsmul, monomial_mul_coeff,
      show 2 • k - 2 • χ = 2 • (k - χ) by ext i; simp; ring, powTwoLaurent_coeff_two_nsmul]
  · have hdiv' : ¬ ∀ i : Fin g, (2 : ℤ) ∣ (m - 2 • χ) i := fun h ↦ hdiv fun i ↦ by
      obtain ⟨q, hq⟩ := h i; exact ⟨q + χ i, by dsimp only [Pi.sub_apply, Pi.smul_apply] at hq; rw [two_nsmul] at hq; omega⟩
    rw [powTwoLaurent_coeff_of_not_dvd _ hdiv, powTwoLaurent_coeff_of_not_dvd _ hdiv', mul_zero]

private lemma factor_pow_four {Y : Subgroup (Fin g → Kˣ)} (a : EntireAutomorphyFactor K g Y) (y : Y) :
    (a.factor y : EntireLaurent K g) ^ 4 = EntireLaurent.monomial (-((4 : ℤ) • a.φ y)) (((a.d y : K)⁻¹) ^ 4) := by
  rw [a.factor_eq_monomial, show (4 : ℕ) = 2 + 2 by rfl, pow_add, pow_two, EntireLaurent.monomial_mul,
    EntireLaurent.monomial_mul, show -a.φ y + -a.φ y + (-a.φ y + -a.φ y) = -((4 : ℤ) • a.φ y) by ext i; simp; ring,
    show ((a.d y : K)⁻¹ * (a.d y : K)⁻¹ * ((a.d y : K)⁻¹ * (a.d y : K)⁻¹)) = ((a.d y : K)⁻¹) ^ 4 by ring]

private lemma d_inv_pow_four {Y : Subgroup (Fin g → Kˣ)} (a : EntireAutomorphyFactor K g Y) (χ₀ : Fin g → ℤ)
    (hsym : ∀ y : Y, a.d y = a.d y⁻¹ * evalChar χ₀ y.1) (y : Y) :
    ((a.d y : K)⁻¹) ^ 4 = (evalChar (-χ₀) y.1).val * (a.d (y ^ 2) : K)⁻¹ := by
  have h := congrArg (Units.val : Kˣ → K) (a.d_pow_four_eq χ₀ hsym y)
  simp only [Units.val_pow_eq_pow_val, Units.val_mul] at h
  rw [evalChar_neg, Units.val_inv_eq_inv_val]
  have h1 : (a.d y : K) ≠ 0 := (a.d y).ne_zero; have h2 : (a.d (y ^ 2) : K) ≠ 0 := (a.d (y ^ 2)).ne_zero; have h3 : (evalChar χ₀ y.1).val ≠ 0 := (evalChar χ₀ y.1).ne_zero
  field_simp; rw [h]; ring

private lemma translate_monomial_mul_powTwo {Y : Subgroup (Fin g → Kˣ)} (a : EntireAutomorphyFactor K g Y)
    (m : Fin g → ℤ) (c : K) {f : EntireLaurent K g} (hf : f ∈ ThetaSpace a) (y : Y) :
    EntireLaurent.translate y.1 (EntireLaurent.monomial m c * powTwoLaurent f) =
      EntireLaurent.monomial (-((4 : ℤ) • a.φ y)) ((evalChar m y.1).val * (a.d (y ^ 2) : K)⁻¹) *
        (EntireLaurent.monomial m c * powTwoLaurent f) := by
  have htr : EntireLaurent.translate (y.1 ^ 2) f = EntireLaurent.monomial (-(a.φ (y ^ 2))) ((a.d (y ^ 2) : K)⁻¹) * f := by
    have h := hf (y ^ 2); rwa [Subgroup.coe_pow, a.factor_eq_monomial] at h
  have hφ4 : 2 • -(a.φ (y ^ 2)) = -((4 : ℤ) • a.φ y) := by ext i; simp [sq, a.φ_mul]; ring
  rw [map_mul, EntireLaurent.translate_monomial, powTwoLaurent_translate, htr, powTwoLaurent_monomial_mul, hφ4, ← mul_assoc, ← mul_assoc]
  congr 1; rw [EntireLaurent.monomial_mul, EntireLaurent.monomial_mul, add_comm m]; congr 1; ring

theorem powTwoLaurent_mul_monomial_equivariant {Y : Subgroup (Fin g → Kˣ)} (a : EntireAutomorphyFactor K g Y)
    (χ₀ : Fin g → ℤ) (hsym : ∀ y : Y, a.d y = a.d y⁻¹ * evalChar χ₀ y.1) {f : EntireLaurent K g} (hf : f ∈ ThetaSpace a) (y : Y) :
    EntireLaurent.translate y.1 (EntireLaurent.monomial (-χ₀) (1 : K) * powTwoLaurent f) =
      ((a.factor y : EntireLaurent K g) ^ 4) * (EntireLaurent.monomial (-χ₀) (1 : K) * powTwoLaurent f) := by
  rw [translate_monomial_mul_powTwo a (-χ₀) 1 hf y, factor_pow_four, d_inv_pow_four a χ₀ hsym y]

theorem unique_rigidTwoUnit {Y : Subgroup (Fin g → Kˣ)} (a : EntireAutomorphyFactor K g Y)
    (χ₀ : Fin g → ℤ) (hsym : ∀ y : Y, a.d y = a.d y⁻¹ * evalChar χ₀ y.1) (hY : IsPeriodLattice Y)
    (u : (EntireLaurent K g)ˣ) (hu1 : (u : EntireLaurent K g).eval (L := K) 1 = 1) {f : EntireLaurent K g} (hf : f ∈ ThetaSpace a) (hf0 : f ≠ 0)
    (heq : ∀ y : Y, EntireLaurent.translate y.1 ((u : EntireLaurent K g) * powTwoLaurent f) =
      ((a.factor y : EntireLaurent K g) ^ 4) * ((u : EntireLaurent K g) * powTwoLaurent f)) :
    (u : EntireLaurent K g) = EntireLaurent.monomial (-χ₀) (1 : K) := by
  obtain ⟨m, c, hu_eq⟩ := (EntireLaurent.isUnit_entireLaurent_iff (u : EntireLaurent K g)).mp u.isUnit
  have hc1 : (c : K) = 1 := by
    have he := congrArg (EntireLaurent.eval (L := K) 1) hu_eq
    rw [hu1, EntireLaurent.eval_monomial, Algebra.algebraMap_self_apply, evalChar_one, Units.val_one, mul_one] at he; exact he.symm
  have hu_mon : (u : EntireLaurent K g) = EntireLaurent.monomial m (1 : K) := by rw [hu_eq, hc1]
  have hm_eq : ∀ y : Y, evalChar m y.1 = evalChar (-χ₀) y.1 := fun y ↦ by
    have hy := heq y
    rw [hu_mon, translate_monomial_mul_powTwo a m 1 hf y, factor_pow_four] at hy
    let gsec := EntireLaurent.monomial m (1 : K) * powTwoLaurent f
    obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fin g → ℤ, f.coeff m₀ ≠ 0 := by by_contra! h; exact hf0 (EntireLaurent.ext h)
    have hg0 : gsec.coeff (m + 2 • m₀) ≠ 0 := by
      dsimp only [gsec]; rw [monomial_mul_coeff, add_sub_cancel_left, powTwoLaurent_coeff_two_nsmul, one_mul]; exact hm₀
    have hc := congrArg (fun p : EntireLaurent K g ↦ p.coeff ((m + 2 • m₀) + (-((4 : ℤ) • a.φ y)))) hy
    rw [monomial_mul_coeff (-((4 : ℤ) • a.φ y)), monomial_mul_coeff (-((4 : ℤ) • a.φ y)), add_sub_cancel_right] at hc
    exact Units.ext (mul_right_cancel₀ (inv_ne_zero (a.d (y ^ 2)).ne_zero) ((mul_right_cancel₀ hg0 hc).trans (d_inv_pow_four a χ₀ hsym y)))
  obtain ⟨b, hb_lin, _⟩ := hY.exists_basis
  let B : Matrix (Fin g) (Fin g) ℝ := Matrix.of fun j i ↦ logNorm (b j).1 i
  have hB_det : B.det ≠ 0 := fun hdet ↦ by
    obtain ⟨n, hn0, hn⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    exact hn0 (funext fun i ↦ Fintype.linearIndependent_iff.mp hb_lin n (funext fun k ↦ by simpa [B, Matrix.vecMul, dotProduct] using congrFun hn k) i)
  let v : Fin g → ℝ := fun i ↦ ((m + χ₀) i : ℝ)
  have hBv : B *ᵥ v = 0 := funext fun j ↦ by
    have hlog := congrArg (fun z : Kˣ ↦ -Real.log ‖(z : K)‖) (show evalChar (m + χ₀) (b j).1 = 1 by rw [evalChar_add, hm_eq (b j), evalChar_neg, inv_mul_cancel])
    rw [neg_log_norm_evalChar, Units.val_one, norm_one, Real.log_one, neg_zero] at hlog
    simpa [B, v, Matrix.mulVec, dotProduct, mul_comm] using hlog
  have hv0 : v = 0 := by rw [← Matrix.one_mulVec v, ← Matrix.nonsing_inv_mul B hB_det.isUnit, ← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_zero]
  have hm_neg : m = -χ₀ := funext fun i ↦ by
    have hiZ : (m + χ₀) i = 0 := Int.cast_injective (α := ℝ) (by simpa [v] using congrFun hv0 i)
    simp only [Pi.add_apply] at hiZ; simp only [Pi.neg_apply]; omega
  rw [hu_mon, hm_neg]

end PowTwoRigidity

end Lib.AlgebraicGeometry.Degeneration
