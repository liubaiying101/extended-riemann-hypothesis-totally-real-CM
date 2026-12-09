module

public import Lib.General.Groups.RationalGL2.SL2StraighteningHelper1
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring

/-!
# Helper part 2 for `SL2Straightening`
-/

@[expose] public section

namespace RationalGL2

namespace SL2StraighteningHelper

universe u

section

variable (k : Type u) [Field k]

/-- **Exact divisibility by `p_{0, 1}`** (characteristic-free): if `p_{0, 1} * f` lies in
`bracketSubalgebra k m`, then `f` already lies in `bracketSubalgebra k m`. -/
theorem mem_bracketSubalgebra_of_mul_p01_mem {m : ℕ} (hm : 2 ≤ m) {f : vecCoordRing k m}
    (hf : pluckerBracket k ⟨0, by omega⟩ ⟨1, by omega⟩ * f ∈ bracketSubalgebra k m) :
    f ∈ bracketSubalgebra k m := by
  classical
  let p01 : Fin m × Fin m := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let p01B := pluckerBracket k p01.1 p01.2
  have hmem : p01B * f ∈ (bracketSubalgebra k m).toSubmodule := hf
  rw [bracketSubalgebra_eq_span_standard k m] at hmem
  have hrange : { g : vecCoordRing k m | ∃ L : List (Fin m × Fin m),
      IsStandardPairs L ∧ g = standardMonomial k L } =
      Set.range (fun L : { L : List (Fin m × Fin m) // IsStandardPairs L } ↦
        standardMonomial k L.1) := by ext g; simp [eq_comm]
  rw [hrange, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  rcases hmem with ⟨c, hc⟩
  let φ : vecCoordRing k m →ₐ[k] MvPolynomial (Fin 2) (vecCoordRing k (m - 1)) :=
    MvPolynomial.aeval fun (a, j) ↦
      if a.val = 0 then MvPolynomial.X 0 * MvPolynomial.C (MvPolynomial.X (⟨0, by omega⟩, j))
      else if a.val = 1 then MvPolynomial.X 1 * MvPolynomial.C (MvPolynomial.X (⟨0, by omega⟩, j))
      else MvPolynomial.C (MvPolynomial.X (⟨a.val - 1, by omega⟩, j))
  have hφ01 : φ p01B = 0 := by
    simp only [p01B, p01, pluckerBracket, map_sub, map_mul, MvPolynomial.aeval_X, φ]; simp; ring
  have hφ_mem : ∀ L : List (Fin m × Fin m), p01 ∈ L → φ (standardMonomial k L) = 0 := by
    intro L hL; induction L with
    | nil => cases hL
    | cons p t ih =>
      simp only [standardMonomial, List.map_cons, List.prod_cons, map_mul]
      rcases List.mem_cons.mp hL with rfl | ht
      · change φ p01B * _ = 0; rw [hφ01, zero_mul]
      · change _ * φ (standardMonomial k t) = 0; rw [ih ht, mul_zero]
  let squash : Fin m × Fin m → Fin (m - 1) × Fin (m - 1) := fun p ↦
    (⟨p.1.val - 1, by omega⟩, ⟨p.2.val - 1, by omega⟩)
  let r0 : List (Fin m × Fin m) → ℕ := fun L ↦ (L.filter fun p ↦ decide (p.1.val = 0)).length
  let r1 : List (Fin m × Fin m) → ℕ := fun L ↦ (L.filter fun p ↦ decide (p.1.val = 1)).length
  have hφ_pb : ∀ a b : Fin m, a < b → (a, b) ≠ p01 →
      φ (pluckerBracket k a b) = MvPolynomial.monomial
        (Finsupp.single 0 (if a.val = 0 then 1 else 0) +
          Finsupp.single 1 (if a.val = 1 then 1 else 0))
        (pluckerBracket k (squash (a, b)).1 (squash (a, b)).2) := by
    intro a b hab hne
    have hbv : 2 ≤ b.val := by
      by_contra hb; have hb1 : b.val = 1 := by have : a.val < b.val := hab; omega
      have ha0 : a.val = 0 := by have : a.val < b.val := hab; omega
      exact hne (Prod.ext (Fin.ext ha0) (Fin.ext hb1))
    have hX : ∀ x : Fin m, ∀ j : Fin 2,
        φ (MvPolynomial.X (x, j)) =
          (if x.val = 0 then MvPolynomial.X 0 else if x.val = 1 then MvPolynomial.X 1 else 1) *
            MvPolynomial.C (MvPolynomial.X (⟨x.val - 1, by omega⟩, j)) := by
      intro x j; dsimp only [φ]; rw [MvPolynomial.aeval_X]; dsimp only
      split_ifs with h0 h1
      · congr 2; ext; simp [h0]
      · congr 2; ext; simp [h1]
      · rw [one_mul]
    have hpb_φ : φ (pluckerBracket k a b) =
        (if a.val = 0 then MvPolynomial.X 0 else if a.val = 1 then MvPolynomial.X 1 else 1) *
          MvPolynomial.C (pluckerBracket k (squash (a, b)).1 (squash (a, b)).2) := by
      simp only [pluckerBracket, map_sub, map_mul, hX, squash]
      have hb0 : b.val ≠ 0 := by omega
      have hb1 : b.val ≠ 1 := by omega
      simp only [hb0, hb1, ↓reduceIte]; ring
    rw [hpb_φ]
    split_ifs with ha0 ha1 <;>
    · rw [MvPolynomial.C_apply]
      try (rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul])
      try (rw [one_mul])
      congr 2; ext i; fin_cases i <;> simp_all
  have hφ_notmem : ∀ L : List (Fin m × Fin m),
      (∀ p ∈ L, p.1 < p.2) → p01 ∉ L →
      φ (standardMonomial k L) = MvPolynomial.monomial
        (Finsupp.single 0 (r0 L) + Finsupp.single 1 (r1 L))
        (standardMonomial k (L.map squash)) := by
    intro L hL hnL; induction L with
    | nil => simp [standardMonomial, r0, r1]
    | cons p t ih =>
      rcases p with ⟨a, b⟩
      have iht := ih (fun q hq ↦ hL q (by simp [hq])) (fun h ↦ hnL (List.mem_cons_of_mem _ h))
      simp only [standardMonomial, List.map_cons, List.prod_cons, map_mul] at iht ⊢
      rw [iht, hφ_pb a b (hL _ List.mem_cons_self) (fun h ↦ hnL (h ▸ List.mem_cons_self)),
        MvPolynomial.monomial_mul_monomial]
      congr 2; simp only [r0, r1, List.filter_cons]
      ext i; fin_cases i <;> (simp; split_ifs <;> simp; omega)
  have hsq_std : ∀ L : List (Fin m × Fin m),
      IsStandardPairs L → p01 ∉ L → IsStandardPairs (L.map squash) := by
    intro L hL hnL; refine ⟨?_, hL.2.map _ fun _ _ h ↦
      ⟨by change _ - 1 ≤ _ - 1; have : _ ≤ _ := h.1; omega,
       by change _ - 1 ≤ _ - 1; have : _ ≤ _ := h.2; omega⟩⟩
    intro q hq; rcases List.mem_map.mp hq with ⟨⟨a, b⟩, hab, rfl⟩
    have hlt : a.val < b.val := hL.1 (a, b) hab
    have hne : (a, b) ≠ p01 := fun h ↦ hnL (h ▸ hab)
    change a.val - 1 < b.val - 1
    by_cases ha : a.val = 0
    · have hb : b.val ≠ 1 := fun h ↦ hne (Prod.ext (Fin.ext ha) (Fin.ext h)); omega
    · omega
  have hsq_inj : ∀ {L₁ L₂ : List (Fin m × Fin m)},
      IsStandardPairs L₁ → IsStandardPairs L₂ → p01 ∉ L₁ → p01 ∉ L₂ →
      r0 L₁ = r0 L₂ → r1 L₁ = r1 L₂ → L₁.map squash = L₂.map squash → L₁ = L₂ := by
    have hcnt0 : ∀ (L : List (Fin m × Fin m)) (a : Fin m),
        (L.map Prod.fst).count a =
          if a.val = 0 then r0 L else if a.val = 1 then r1 L
          else ((L.map squash).map Prod.fst).count ⟨a.val - 1, by omega⟩ := by
      intro L a; induction L with
      | nil => simp [r0, r1]
      | cons p t ih =>
        simp only [List.map_cons, List.count_cons, r0, r1, List.filter_cons, ih]
        split_ifs <;> simp_all [squash, Fin.ext_iff]; omega
    have hcnt2 : ∀ (L : List (Fin m × Fin m)), (∀ p ∈ L, p.1 < p.2) → p01 ∉ L → ∀ b : Fin m,
        (L.map Prod.snd).count b =
          if hb : 2 ≤ b.val then ((L.map squash).map Prod.snd).count ⟨b.val - 1, by omega⟩ else 0 := by
      intro L hL hnL b; induction L with
      | nil => simp
      | cons p t ih =>
        have hp_lt : p.1.val < p.2.val := hL p List.mem_cons_self
        have hp_ne : p ≠ p01 := fun h ↦ hnL (h ▸ List.mem_cons_self)
        have hp2 : 2 ≤ p.2.val := by
          by_contra h; have : p.2.val = 1 := by omega
          have : p.1.val = 0 := by omega
          exact hp_ne (Prod.ext (Fin.ext ‹_›) (Fin.ext ‹_›))
        rw [List.map_cons, List.count_cons, ih (fun q hq ↦ hL q (by simp [hq]))
          (fun h ↦ hnL (List.mem_cons_of_mem _ h))]
        by_cases hb : 2 ≤ b.val
        · simp only [hb, ↓reduceDIte]
          by_cases hpb : p.2 = b
          · subst hpb; simp [squash]
          · have hne : (⟨p.2.val - 1, by omega⟩ : Fin (m - 1)) ≠ ⟨b.val - 1, by omega⟩ := by
              intro h; apply hpb; ext; have := congrArg Fin.val h; dsimp at this; omega
            simp [squash, hpb, hne]
        · simp only [hb, ↓reduceDIte]
          have hpb : p.2 ≠ b := fun h ↦ hb (h ▸ hp2)
          simp [hpb]
    intro L₁ L₂ h1 h2 hn1 hn2 hr0 hr1 hmap
    have hfst : L₁.map Prod.fst = L₂.map Prod.fst :=
      (List.perm_iff_count.mpr fun a ↦ by rw [hcnt0 L₁ a, hcnt0 L₂ a, hr0, hr1, hmap]).eq_of_pairwise
        (fun _ _ _ _ ha hb ↦ le_antisymm ha hb) (h1.2.map _ fun _ _ h ↦ h.1) (h2.2.map _ fun _ _ h ↦ h.1)
    have hsnd : L₁.map Prod.snd = L₂.map Prod.snd :=
      (List.perm_iff_count.mpr fun b ↦ by rw [hcnt2 L₁ h1.1 hn1 b, hcnt2 L₂ h2.1 hn2 b, hmap]).eq_of_pairwise
        (fun _ _ _ _ ha hb ↦ le_antisymm ha hb) (h1.2.map _ fun _ _ h ↦ h.2) (h2.2.map _ fun _ _ h ↦ h.2)
    rw [← zip_map_fst_snd L₁, ← zip_map_fst_snd L₂, hfst, hsnd]
  have hall_p01 : ∀ L ∈ c.support, p01 ∈ L.1 := by
    intro L₀ hL₀; by_contra hnL₀
    have hsum0 : ∑ X ∈ c.support, c X • φ (standardMonomial k X.1) = 0 := by
      have h1 : φ (p01B * f) = 0 := by rw [map_mul, hφ01, zero_mul]
      rw [← hc, Finsupp.sum, map_sum] at h1; simpa [map_smul] using h1
    let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 (r0 L₀.1) + Finsupp.single 1 (r1 L₀.1)
    have hcoeff0 := congrArg (fun p ↦ p.coeff d₀) hsum0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum] at hcoeff0
    let s'' := c.support.filter fun X ↦ p01 ∉ X.1 ∧ r0 X.1 = r0 L₀.1 ∧ r1 X.1 = r1 L₀.1
    have hsub_sum : ∑ X ∈ s'', c X • standardMonomial k (X.1.map squash) = 0 := by
      rw [← hcoeff0, ← Finset.sum_filter_add_sum_filter_not c.support
        (fun X ↦ p01 ∉ X.1 ∧ r0 X.1 = r0 L₀.1 ∧ r1 X.1 = r1 L₀.1)]
      have h2nd : ∑ X ∈ c.support.filter
          (fun X ↦ ¬ (p01 ∉ X.1 ∧ r0 X.1 = r0 L₀.1 ∧ r1 X.1 = r1 L₀.1)),
          (c X • φ (standardMonomial k X.1)).coeff d₀ = 0 := by
        refine Finset.sum_eq_zero fun X hX ↦ ?_
        simp only [Finset.mem_filter, not_and] at hX
        by_cases hmem : p01 ∈ X.1
        · rw [hφ_mem X.1 hmem, smul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        · rw [hφ_notmem X.1 X.2.1 hmem, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
            MvPolynomial.coeff_monomial]
          have hne : Finsupp.single 0 (r0 X.1) + Finsupp.single 1 (r1 X.1) ≠ d₀ := by
            intro heq; apply hX.2 hmem
            · simpa [d₀] using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) heq
            · simpa [d₀] using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 1) heq
          simp [hne]
      rw [h2nd, add_zero]
      refine Finset.sum_congr rfl fun X hX ↦ ?_
      have hmem := (Finset.mem_filter.mp hX).2.1
      have hr := (Finset.mem_filter.mp hX).2.2
      rw [hφ_notmem X.1 X.2.1 hmem, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        MvPolynomial.coeff_monomial]
      simp only [d₀, hr.1, hr.2, ↓reduceIte, Algebra.smul_def]
    let ψ : s'' → { M : List (Fin (m - 1) × Fin (m - 1)) // IsStandardPairs M } :=
      fun X ↦ ⟨X.1.1.map squash, hsq_std X.1.1 X.1.2 (Finset.mem_filter.mp X.2).2.1⟩
    have hψ_inj : Function.Injective ψ := fun X Y hXY ↦ by
      have hX := (Finset.mem_filter.mp X.2).2; have hY := (Finset.mem_filter.mp Y.2).2
      exact Subtype.ext (Subtype.ext (hsq_inj X.1.2 Y.1.2 hX.1 hY.1
        (hX.2.1.trans hY.2.1.symm) (hX.2.2.trans hY.2.2.symm) (congrArg Subtype.val hXY)))
    have hattach : ∑ X : s'', c X.1 • standardMonomial k (ψ X).1 = 0 := by
      dsimp only [ψ]
      rw [Finset.univ_eq_attach, Finset.sum_attach s'' (fun X ↦ c X • standardMonomial k (X.1.map squash))]
      exact hsub_sum
    have hc0 := linearIndependent_iff'.mp ((standardMonomial_linearIndependent k (m - 1)).comp ψ hψ_inj)
      Finset.univ (fun X ↦ c X.1) hattach ⟨L₀, Finset.mem_filter.mpr ⟨hL₀, hnL₀, rfl, rfl⟩⟩ (Finset.mem_univ _)
    exact Finsupp.mem_support_iff.mp hL₀ hc0
  have hhead : ∀ L : List (Fin m × Fin m), IsStandardPairs L → p01 ∈ L → L = p01 :: L.tail := by
    intro L hL hp; cases L with
    | nil => cases hp
    | cons p t =>
      rcases List.mem_cons.mp hp with rfl | ht
      · rfl
      · have hpair := (List.pairwise_cons.mp hL.2).1 p01 ht
        have hp1 : p.1.val ≤ 0 := hpair.1
        have hp2 : p.2.val ≤ 1 := hpair.2
        have hlt : p.1.val < p.2.val := hL.1 p List.mem_cons_self
        have hp_eq : p = p01 :=
          Prod.ext (Fin.ext (by simp [p01]; omega)) (Fin.ext (by simp [p01]; omega))
        rw [hp_eq]; rfl
  have hfac : p01B * f = p01B * ∑ L ∈ c.support, c L • standardMonomial k L.1.tail := by
    rw [← hc, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    conv_lhs => rw [hhead L.1 L.2 (hall_p01 L hL), standardMonomial, List.map_cons, List.prod_cons]
    simp only [p01B, standardMonomial, mul_smul_comm]
  have hp01_ne : p01B ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval fun x : Fin m × Fin 2 ↦ if x.1.val = x.2.val then (1 : k) else 0) h0
    simp [p01B, p01, pluckerBracket] at h1
  rw [mul_left_cancel₀ hp01_ne hfac]
  exact Subalgebra.sum_mem _ fun L _ ↦
    (bracketSubalgebra k m).smul_mem (standardMonomial_mem_bracketSubalgebra k L.1.tail) (c L)

end

end SL2StraighteningHelper

end RationalGL2
