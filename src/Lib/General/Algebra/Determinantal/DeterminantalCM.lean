module

public import Lib.General.Algebra.Determinantal.SegreRing
public import TauCeti.RingTheory.CohenMacaulay.Ring
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.CohenMacaulay.Flat

/-!
# Elementary Cohen–Macaulay property of the `2 × m` determinantal / Segre ring

This file implements `BS2_selfcontained_lead.md` Lemma 7.12 (L777–788):
* Over any field `F` and `m ≥ 1`, `DeterminantalQuot F m = F[x₁..xₘ, y₁..yₘ] / I₂` is an integral
  domain of Krull dimension `m + 1`.
* The `m + 1` homogeneous linear forms `θ₀ = x₀`, `θᵣ = xᵣ - yᵣ₋₁` (`1 ≤ r ≤ m - 1`),
  `θₘ = yₘ₋₁` form a regular sequence making `DeterminantalQuot F m` a free module of rank `m`
  over `F[θ₀, ..., θₘ]`.
* Consequently, `DeterminantalQuot F m` is a Cohen–Macaulay ring over every field `F` (including
  `𝔽₂` and `ℚ`), and by `TauCeti.Ring.IsCohenMacaulay.of_flat`, `DeterminantalQuot ℤ m` is a
  Cohen–Macaulay ring over `ℤ`.
* The first-row ideal `(x₁, ..., xₘ)` satisfies `A_{m, F} / (x₁, ..., xₘ) ≃ₐ[F] F[y₁, ..., yₘ]`,
  hence has exact height `1` (codimension `1`, BS2 Lemma 7.12(3)).

## References

* `BS2_selfcontained_lead.md`, §7.6 (Lemma 7.12).
* `dksw_audit_lead.md`, §2.3.
-/

@[expose] public section

open MvPolynomial

namespace Lib.General.Algebra.Determinantal

universe u

section Generators

variable (R : Type u) [CommRing R]

/-- The image of `X (0, i)` (`xᵢ`) in `DeterminantalQuot R m`. -/
noncomputable def detX {m : ℕ} (i : Fin m) : DeterminantalQuot R m :=
  Ideal.Quotient.mk (detIdeal2 R m) (MvPolynomial.X (0, i))

/-- The image of `X (1, i)` (`yᵢ`) in `DeterminantalQuot R m`. -/
noncomputable def detY {m : ℕ} (i : Fin m) : DeterminantalQuot R m :=
  Ideal.Quotient.mk (detIdeal2 R m) (MvPolynomial.X (1, i))

/-- The `m + 1` linear system-of-parameters forms `θ₀ = x₀`, `θᵣ = xᵣ - yᵣ₋₁` (`1 ≤ r < m`),
`θₘ = yₘ₋₁` in `DeterminantalQuot R m` (BS2 Lemma 7.12(2)). -/
noncomputable def segreTheta (m : ℕ) (hm : 1 ≤ m) (r : Fin (m + 1)) : DeterminantalQuot R m :=
  if h0 : r.val = 0 then
    detX R ⟨0, hm⟩
  else if hlt : r.val < m then
    detX R ⟨r.val, hlt⟩ - detY R ⟨r.val - 1, by omega⟩
  else
    detY R ⟨m - 1, by omega⟩

/-- The polynomial parameterization map `R[T₀, ..., Tₘ] →ₐ[R] DeterminantalQuot R m` sending
`Tᵣ ↦ segreTheta R m hm r`. -/
noncomputable def segreParamAlgHom (m : ℕ) (hm : 1 ≤ m) :
    MvPolynomial (Fin (m + 1)) R →ₐ[R] DeterminantalQuot R m :=
  MvPolynomial.aeval (segreTheta R m hm)

/-- The homogeneous irrelevant maximal ideal `(x₁, ..., xₘ, y₁, ..., yₘ)` of
`DeterminantalQuot R m`. -/
noncomputable def segreIrrelevantIdeal (m : ℕ) : Ideal (DeterminantalQuot R m) :=
  Ideal.span (Set.range fun p : Fin 2 × Fin m =>
    Ideal.Quotient.mk (detIdeal2 R m) (MvPolynomial.X p))

/-- The first-row ideal `I_Z = (x₁, ..., xₘ)` cutting out `Zₘ ⊂ Spec(A_{m, R})`
(BS2 Lemma 7.12(3)). -/
noncomputable def segreFirstRowIdeal (m : ℕ) : Ideal (DeterminantalQuot R m) :=
  Ideal.span (Set.range (detX R (m := m)))

end Generators

private lemma detX_mul_detY (R : Type u) [CommRing R] {m : ℕ} (i j : Fin m) :
    detX R i * detY R j = detX R j * detY R i := by
  apply (segreQuotToSubalgebra_bijective R m).1
  ext1
  change segreEvalHom R m (X (0, i) * X (1, j)) = segreEvalHom R m (X (0, j) * X (1, i))
  simp only [map_mul, segreEvalHom, MvPolynomial.aeval_X]
  ring

section FieldCM

variable (F : Type u) [Field F]

/-- **BS2 Lemma 7.12(1):** Over any field `F`, `DeterminantalQuot F m` is an integral domain. -/
theorem determinantalQuot_isDomain (m : ℕ) : IsDomain (DeterminantalQuot F m) :=
  (AlgEquiv.ofBijective (segreQuotToSubalgebra F m)
    (segreQuotToSubalgebra_bijective F m)).toMulEquiv.isDomain (SegreSubalgebra F m)

private lemma detY_mul_detY_mem (m : ℕ) (hm : 1 ≤ m) (a b : Fin m) : detY F a * detY F b ∈ Submodule.span F { x | ∃ (r : Fin (m + 1)) (c : Fin m), x = segreTheta F m hm r * detY F c } := by
  set S := Submodule.span F { x | ∃ (r : Fin (m + 1)) (c : Fin m), x = segreTheta F m hm r * detY F c }; have hmem r c : segreTheta F m hm r * detY F c ∈ S := Submodule.subset_span ⟨r, c, rfl⟩
  have hlast (x y : Fin m) (hy : y.val + 1 = m) : detY F x * detY F y ∈ S := by have hym : y = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega); have hθ : segreTheta F m hm ⟨m, by omega⟩ = detY F y := (by simp [segreTheta, show m ≠ 0 by omega, hym]); rw [mul_comm, ← hθ]; exact hmem _ x
  suffices h : ∀ (n : ℕ) (a b : Fin m), a.val = n → detY F a * detY F b ∈ S from h a.val a b rfl
  intro n; induction n with
  | zero =>
    intro a b ha; by_cases hb : b.val + 1 = m; · exact hlast a b hb
    have hb' : b.val + 1 < m := (by omega); have ha0 : a = ⟨0, hm⟩ := Fin.ext ha; have hθb : segreTheta F m hm ⟨b.val + 1, by omega⟩ = detX F ⟨b.val + 1, hb'⟩ - detY F b := (by simp [segreTheta, hb']); have hθ0 : segreTheta F m hm ⟨0, by omega⟩ = detX F a := (by simp [segreTheta, ha0]); rw [show detY F a * detY F b = segreTheta F m hm ⟨0, by omega⟩ * detY F ⟨b.val + 1, hb'⟩ - segreTheta F m hm ⟨b.val + 1, by omega⟩ * detY F a by rw [hθ0, hθb]; linear_combination -(detX_mul_detY F a ⟨b.val + 1, hb'⟩)]; exact S.sub_mem (hmem _ _) (hmem _ _)
  | succ k ih =>
    intro a b ha; by_cases hb : b.val + 1 = m; · exact hlast a b hb
    have hb' : b.val + 1 < m := (by omega); have hθb : segreTheta F m hm ⟨b.val + 1, by omega⟩ = detX F ⟨b.val + 1, hb'⟩ - detY F b := (by simp [segreTheta, hb']); have hθa : segreTheta F m hm ⟨a.val, by omega⟩ = detX F a - detY F ⟨k, by omega⟩ := (by simp only [segreTheta, show (⟨a.val, by omega⟩ : Fin (m + 1)).val ≠ 0 by dsimp; omega, ↓reduceDIte, a.isLt, Fin.eta]; congr 2; exact Fin.ext (by dsimp; omega)); rw [show detY F a * detY F b = segreTheta F m hm ⟨a.val, by omega⟩ * detY F ⟨b.val + 1, hb'⟩ + detY F ⟨k, by omega⟩ * detY F ⟨b.val + 1, hb'⟩ - segreTheta F m hm ⟨b.val + 1, by omega⟩ * detY F a by rw [hθa, hθb]; linear_combination -(detX_mul_detY F a ⟨b.val + 1, hb'⟩)]; exact S.sub_mem (S.add_mem (hmem _ _) (ih ⟨k, by omega⟩ ⟨b.val + 1, hb'⟩ rfl)) (hmem _ _)
/-- **BS2 Lemma 7.12(2) (Quadratic vanishing in the Artinian quotient):**
In `Q := A_{m, F} ⧸ (θ₀, ..., θₘ)`, every product of two degree-`1` generators `detY` vanishes. -/
theorem segreTheta_quotient_mul_eq_zero (m : ℕ) (hm : 1 ≤ m) (a b : Fin m) :
    Ideal.Quotient.mk (Ideal.span (Set.range (segreTheta F m hm))) (detY F a * detY F b) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]; have hle : Submodule.span F { x | ∃ (r : Fin (m + 1)) (c : Fin m), x = segreTheta F m hm r * detY F c } ≤ (Ideal.span (Set.range (segreTheta F m hm))).restrictScalars F := (by rw [Submodule.span_le]; rintro _ ⟨r, c, rfl⟩; exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨r, rfl⟩)); exact hle (detY_mul_detY_mem F m hm a b)
private lemma fin_sum_eq_card : ∀ n d : ℕ, Finite {f : Fin n → ℕ // ∑ i, f i = d} ∧ Nat.card {f : Fin n → ℕ // ∑ i, f i = d} = if d = 0 then 1 else if n = 0 then 0 else Nat.choose (n + d - 1) d
  | n, 0 => let e : {f : Fin n → ℕ // ∑ i, f i = 0} ≃ Unit := ⟨fun _ => (), fun _ => ⟨0, by simp⟩, fun ⟨f, hf⟩ => Subtype.ext (funext fun i => (Finset.sum_eq_zero_iff.mp hf i (Finset.mem_univ i)).symm), fun () => rfl⟩; ⟨Finite.of_equiv Unit e.symm, by rw [Nat.card_congr e, Nat.card_unique]; simp⟩
  | 0, d + 1 => let e : {f : Fin 0 → ℕ // ∑ i, f i = d + 1} ≃ Empty := ⟨fun ⟨_, h⟩ => (by simp at h), Empty.elim, fun ⟨_, h⟩ => (by simp at h), (·.elim)⟩; ⟨Finite.of_equiv Empty e.symm, by rw [Nat.card_congr e, Nat.card_of_isEmpty]; simp⟩
  | k + 1, j + 1 => by
    have h1 := fin_sum_eq_card k (j + 1); have h2 := fin_sum_eq_card (k + 1) j; have := h1.1; have := h2.1
    let e : {f : Fin (k + 1) → ℕ // ∑ i, f i = j + 1} ≃ {f : Fin k → ℕ // ∑ i, f i = j + 1} ⊕ {f : Fin (k + 1) → ℕ // ∑ i, f i = j} :=
      { toFun := fun ⟨f, hf⟩ => if h0 : f 0 = 0 then Sum.inl ⟨f ∘ Fin.succ, by simpa [Fin.sum_univ_succ, h0] using hf⟩ else Sum.inr ⟨Function.update f 0 (f 0 - 1), by rw [Fin.sum_univ_succ] at hf ⊢; rw [Function.update_self, Finset.sum_congr rfl fun i _ => Function.update_of_ne (Fin.succ_ne_zero i) _ f]; omega⟩
        invFun := Sum.elim (fun ⟨g, hg⟩ => ⟨Fin.cases 0 g, by simpa [Fin.sum_univ_succ] using hg⟩) (fun ⟨f, hf⟩ => ⟨Function.update f 0 (f 0 + 1), by rw [Fin.sum_univ_succ] at hf ⊢; rw [Function.update_self, Finset.sum_congr rfl fun i _ => Function.update_of_ne (Fin.succ_ne_zero i) _ f]; omega⟩)
        left_inv := fun ⟨f, _⟩ => by by_cases h0 : f 0 = 0 <;> [simp only [h0, ↓reduceDIte, Sum.elim_inl, Subtype.mk.injEq]; simp only [h0, ↓reduceDIte, Sum.elim_inr, Subtype.mk.injEq]] <;> ext i <;> refine Fin.cases (by simp; omega) (fun _ => by simp [Fin.succ_ne_zero]) i
        right_inv := fun | .inl ⟨g, _⟩ => by simp [Fin.cases_zero, Function.comp_def] | .inr ⟨f, _⟩ => by have hne : Function.update f 0 (f 0 + 1) 0 ≠ 0 := (by simp); simp only [Sum.elim_inr, hne, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq]; ext i; refine Fin.cases (by simp) (fun _ => by simp [Fin.succ_ne_zero]) i }
    refine ⟨Finite.of_equiv _ e.symm, ?_⟩; rw [Nat.card_congr e, Nat.card_sum, h1.2, h2.2]; cases k with | zero => cases j <;> simp | succ k' => cases j with | zero => simp [add_comm] | succ j' => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, show k' + 1 + (j' + 1 + 1) - 1 = k' + j' + 2 by omega, show k' + 1 + 1 + (j' + 1) - 1 = k' + j' + 2 by omega, show k' + 1 + 1 + (j' + 1 + 1) - 1 = k' + j' + 3 by omega]; rw [add_comm, show k' + j' + 3 = (k' + j' + 2) + 1 by omega, show j' + 1 + 1 = (j' + 1) + 1 by rfl, ← Nat.choose_succ_succ]
private lemma finrank_homogeneousSubmodule_succ (n d : ℕ) : Module.finrank F (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) F d) = Nat.choose (n + d) d := by
  let e := (LinearEquiv.ofEq _ _ (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported (Fin (n + 1)) F d)).trans (AddMonoidAlgebra.supportedEquivFinsupp _); rw [e.finrank_eq, Module.finrank_eq_nat_card_basis Finsupp.basisSingleOne]
  have hdeg : ∀ s : Fin (n + 1) →₀ ℕ, s.degree = ∑ i, s i := fun s => (by rw [Finsupp.degree]; exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp_all))
  let e2 : {s : Fin (n + 1) →₀ ℕ | s.degree = d} ≃ {f : Fin (n + 1) → ℕ // ∑ i, f i = d} := ⟨fun ⟨s, hs⟩ => ⟨s, by simpa [hdeg] using hs⟩, fun ⟨f, hf⟩ => ⟨Finsupp.equivFunOnFinite.symm f, by simpa [hdeg] using hf⟩, fun _ => Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply _), fun _ => Subtype.ext (Finsupp.equivFunOnFinite.apply_symm_apply _)⟩
  rw [Nat.card_congr e2, (fin_sum_eq_card (n + 1) d).2]; cases d with | zero => simp | succ d' => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; congr 1; omega
private noncomputable def segreGen {m : ℕ} (i : Fin m) : DeterminantalQuot F m := if _ : i.val = 0 then 1 else detY F ⟨i.val - 1, by omega⟩
private noncomputable def segrePsiF (m : ℕ) (hm : 1 ≤ m) : (Fin m → MvPolynomial (Fin (m + 1)) F) →ₗ[F] DeterminantalQuot F m := ⟨⟨fun g => ∑ i, segreParamAlgHom F m hm (g i) * segreGen F i, fun _ _ => by simp [Finset.sum_add_distrib, add_mul]⟩, fun c g => by simp [Finset.smul_sum]⟩
private noncomputable def segreShiftSub (m d : ℕ) (i : Fin m) : Submodule F (MvPolynomial (Fin (m + 1)) F) :=
  if i.val = 0 then MvPolynomial.homogeneousSubmodule (Fin (m + 1)) F d else if d = 0 then ⊥ else MvPolynomial.homogeneousSubmodule (Fin (m + 1)) F (d - 1)
private noncomputable def segreGPiece (m d : ℕ) : Submodule F (Fin m → MvPolynomial (Fin (m + 1)) F) :=
  { carrier := { g | ∀ i, g i ∈ segreShiftSub F m d i }, zero_mem' := fun i => (segreShiftSub F m d i).zero_mem,
    add_mem' := fun ha hb i => (segreShiftSub F m d i).add_mem (ha i) (hb i), smul_mem' := fun c _ ha i => (segreShiftSub F m d i).smul_mem c (ha i) }
private lemma segreEval_X_isHomogeneous (m : ℕ) (a : Fin 2) (b : Fin m) : (segreEvalHom F m (MvPolynomial.X (a, b))).IsHomogeneous 2 := by
  simpa [segreEvalHom, show (2 : ℕ) = 1 + 1 from rfl] using (MvPolynomial.isHomogeneous_X F (Sum.inl a)).mul (MvPolynomial.isHomogeneous_X F (Sum.inr b))
private lemma segreEval_homog {m k : ℕ} {p : MvPolynomial (Fin 2 × Fin m) F} (hp : p.IsHomogeneous k) :
    (segreEvalHom F m p).IsHomogeneous (2 * k) := hp.aeval _ fun w => (MvPolynomial.isHomogeneous_X F (Sum.inl w.1)).mul (MvPolynomial.isHomogeneous_X F (Sum.inr w.2))
private lemma segreParam_isHomogeneous {m k : ℕ} (hm : 1 ≤ m) {p : MvPolynomial (Fin (m + 1)) F} (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) F k) :
    (segreQuotToSubalgebra F m (segreParamAlgHom F m hm p)).1 ∈ MvPolynomial.homogeneousSubmodule (Fin 2 ⊕ Fin m) F (2 * k) := by
  let comp : MvPolynomial (Fin (m + 1)) F →ₐ[F] MvPolynomial (Fin 2 ⊕ Fin m) F := (SegreSubalgebra F m).val.comp ((segreQuotToSubalgebra F m).comp (segreParamAlgHom F m hm))
  have hcomp : comp = MvPolynomial.aeval (fun r => comp (MvPolynomial.X r)) := MvPolynomial.algHom_ext fun r => by simp
  change (comp p).IsHomogeneous (2 * k); rw [hcomp]; refine hp.aeval _ fun r => ?_; simp only [comp, AlgHom.coe_comp, Function.comp_apply, segreParamAlgHom, MvPolynomial.aeval_X, Subalgebra.coe_val]; rw [segreTheta]
  split_ifs <;> [exact segreEval_X_isHomogeneous F m 0 _; (rw [map_sub, Subalgebra.coe_sub]; exact (segreEval_X_isHomogeneous F m 0 _).sub (segreEval_X_isHomogeneous F m 1 _)); exact segreEval_X_isHomogeneous F m 1 _]
private lemma segrePsi_maps_piece {m d : ℕ} (hm : 1 ≤ m) {g : Fin m → MvPolynomial (Fin (m + 1)) F} (hg : g ∈ segreGPiece F m d) :
    segreQuotToSubalgebra F m (segrePsiF F m hm g) ∈ segreHomogeneousPiece F m d := by
  change (SegreSubalgebra F m).val (segreQuotToSubalgebra F m (∑ i, segreParamAlgHom F m hm (g i) * segreGen F i)) ∈ MvPolynomial.homogeneousSubmodule (Fin 2 ⊕ Fin m) F (2 * d)
  rw [map_sum, map_sum (SegreSubalgebra F m).val]; refine Submodule.sum_mem _ fun i _ => ?_; rw [map_mul, map_mul (SegreSubalgebra F m).val]; have hgi := hg i
  by_cases hi : i.val = 0
  · rw [show (SegreSubalgebra F m).val (segreQuotToSubalgebra F m (segreGen F i)) = 1 by simp [segreGen, hi], mul_one]; exact segreParam_isHomogeneous F hm (by simpa [segreShiftSub, hi] using hgi)
  · cases d with | zero => simp only [segreShiftSub, hi, ↓reduceIte, Submodule.mem_bot] at hgi; simp [hgi] | succ k =>
      have hgen : (segreQuotToSubalgebra F m (segreGen F i)).1 ∈ MvPolynomial.homogeneousSubmodule (Fin 2 ⊕ Fin m) F 2 := (by simp only [segreGen, hi, ↓reduceDIte, MvPolynomial.mem_homogeneousSubmodule]; exact segreEval_X_isHomogeneous F m 1 ⟨i.val - 1, by omega⟩)
      have hhom : ((segreQuotToSubalgebra F m (segreParamAlgHom F m hm (g i))).1 * (segreQuotToSubalgebra F m (segreGen F i)).1).IsHomogeneous (2 * k + 2) := (segreParam_isHomogeneous F hm (by simpa [segreShiftSub, hi] using hgi)).mul hgen
      rw [MvPolynomial.mem_homogeneousSubmodule, show 2 * (k + 1) = 2 * k + 2 by omega]; exact hhom
private lemma segre_X_mul_piece {m d : ℕ} (r : Fin (m + 1)) {g : Fin m → MvPolynomial (Fin (m + 1)) F} (hg : g ∈ segreGPiece F m d) :
    (fun i => MvPolynomial.X r * g i) ∈ segreGPiece F m (d + 1) := fun i => by
  have hgi := hg i; change MvPolynomial.X r * g i ∈ segreShiftSub F m (d + 1) i
  by_cases hi : i.val = 0
  · simp only [segreShiftSub, hi, ↓reduceIte, MvPolynomial.mem_homogeneousSubmodule, add_comm d 1]; exact (MvPolynomial.isHomogeneous_X F r).mul (by simpa [segreShiftSub, hi] using hgi)
  · cases d with | zero => simp only [segreShiftSub, hi, ↓reduceIte, Submodule.mem_bot] at hgi; rw [hgi, mul_zero]; exact (segreShiftSub F m 1 i).zero_mem | succ k => simp only [segreShiftSub, hi, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_one_sub_one, MvPolynomial.mem_homogeneousSubmodule, add_comm k 1]; exact (MvPolynomial.isHomogeneous_X F r).mul (by simpa [segreShiftSub, hi] using hgi)
private lemma segre_detY_base_mem {m d : ℕ} (hm : 1 ≤ m) (a : Fin m) {p : MvPolynomial (Fin (m + 1)) F}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) F d) : segreParamAlgHom F m hm p * detY F a ∈ (segreGPiece F m (d + 1)).map (segrePsiF F m hm) := by
  by_cases ha : a.val + 1 = m
  · have ham : a = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega); have hθ : detY F a = segreParamAlgHom F m hm (MvPolynomial.X ⟨m, by omega⟩) := (by simp [segreParamAlgHom, segreTheta, show m ≠ 0 by omega, ham]); rw [hθ, ← map_mul, Submodule.mem_map]
    refine ⟨fun i => if i.val = 0 then p * MvPolynomial.X ⟨m, by omega⟩ else 0, fun i => by by_cases hi : i.val = 0 <;> [exact (by simp only [hi, ↓reduceIte, segreShiftSub, MvPolynomial.mem_homogeneousSubmodule]; exact hp.mul (MvPolynomial.isHomogeneous_X F _)); simp [segreShiftSub, hi]], ?_⟩
    dsimp [segrePsiF]; rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)] <;> [simp [segreGen]; (intro i _ hi; simp [show i.val ≠ 0 from fun h0 => hi (Fin.ext h0)]); (intro h; exact absurd (Finset.mem_univ _) h)]
  · have ha' : a.val + 1 < m := (by omega); rw [show detY F a = segreGen F ⟨a.val + 1, ha'⟩ by simp [segreGen], Submodule.mem_map]
    refine ⟨fun i => if i = ⟨a.val + 1, ha'⟩ then p else 0, fun i => by by_cases hi : i = ⟨a.val + 1, ha'⟩ <;> simp [segreShiftSub, hi, hp], ?_⟩
    dsimp [segrePsiF]; rw [Finset.sum_eq_single (⟨a.val + 1, ha'⟩ : Fin m)] <;> [simp; (intro i _ hi; simp [hi]); (intro h; exact absurd (Finset.mem_univ _) h)]
private lemma segre_detY_mul_mem {m d : ℕ} (hm : 1 ≤ m) (a : Fin m) {x : DeterminantalQuot F m} (hx : x ∈ (segreGPiece F m d).map (segrePsiF F m hm)) : detY F a * x ∈ (segreGPiece F m (d + 1)).map (segrePsiF F m hm) := by
  rcases hx with ⟨g, hg, rfl⟩; dsimp [segrePsiF]; rw [Finset.mul_sum]; refine Submodule.sum_mem _ fun i _ => ?_; have hgi := hg i
  by_cases hi : i.val = 0
  · rw [show segreGen F i = 1 by simp [segreGen, hi], mul_one, mul_comm]; exact segre_detY_base_mem F hm a (by simpa [segreShiftSub, hi] using hgi)
  · cases d with | zero => simp only [segreShiftSub, hi, ↓reduceIte, Submodule.mem_bot] at hgi; simp [hgi] | succ k =>
      have hgi' : g i ∈ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) F k := (by simpa [segreShiftSub, hi] using hgi); rw [show segreGen F i = detY F ⟨i.val - 1, by omega⟩ by simp [segreGen, hi], mul_left_comm]
      have hspan : ∀ x ∈ Submodule.span F {z : DeterminantalQuot F m | ∃ r c, z = segreTheta F m hm r * detY F c}, segreParamAlgHom F m hm (g i) * x ∈ (segreGPiece F m (k + 1 + 1)).map (segrePsiF F m hm) := fun x hx => by
        induction hx using Submodule.span_induction with
        | mem _ hy => rcases hy with ⟨r, c, rfl⟩; rw [show segreParamAlgHom F m hm (g i) * (segreTheta F m hm r * detY F c) = segreParamAlgHom F m hm (MvPolynomial.X r * g i) * detY F c by simp only [segreParamAlgHom, map_mul, MvPolynomial.aeval_X]; ring]; exact segre_detY_base_mem F hm c (by rw [MvPolynomial.mem_homogeneousSubmodule, add_comm k 1]; exact (MvPolynomial.isHomogeneous_X F r).mul hgi')
        | zero => simp | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact Submodule.add_mem _ ih1 ih2 | smul t _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ t ih
      exact hspan _ (detY_mul_detY_mem F m hm a ⟨i.val - 1, by omega⟩)
private lemma segre_detX_mul_mem {m d : ℕ} (hm : 1 ≤ m) (a : Fin m) {x : DeterminantalQuot F m} (hx : x ∈ (segreGPiece F m d).map (segrePsiF F m hm)) : detX F a * x ∈ (segreGPiece F m (d + 1)).map (segrePsiF F m hm) := by
  by_cases ha : a.val = 0
  · rcases hx with ⟨g, hg, rfl⟩; refine Submodule.mem_map.mpr ⟨_, segre_X_mul_piece F 0 hg, ?_⟩; dsimp [segrePsiF]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [map_mul, mul_assoc, show segreParamAlgHom F m hm (MvPolynomial.X 0) = detX F a by rw [show a = ⟨0, hm⟩ from Fin.ext ha]; simp [segreParamAlgHom, segreTheta]]
  · let r : Fin (m + 1) := ⟨a.val, by omega⟩; have hθ : detX F a = segreTheta F m hm r + detY F ⟨a.val - 1, by omega⟩ := (by simp only [segreTheta, r, ha, ↓reduceDIte, a.isLt]; ring)
    rw [hθ, add_mul]; refine Submodule.add_mem _ ?_ (segre_detY_mul_mem F hm ⟨a.val - 1, by omega⟩ hx); rcases hx with ⟨g, hg, rfl⟩
    refine Submodule.mem_map.mpr ⟨_, segre_X_mul_piece F r hg, ?_⟩; dsimp [segrePsiF]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [map_mul, mul_assoc, show segreParamAlgHom F m hm (MvPolynomial.X r) = segreTheta F m hm r from MvPolynomial.aeval_X _ r]
private lemma segre_mono_mem_piece {m : ℕ} (hm : 1 ≤ m) (s : Fin 2 × Fin m →₀ ℕ) : Ideal.Quotient.mk (detIdeal2 F m) (MvPolynomial.monomial s 1) ∈ (segreGPiece F m s.degree).map (segrePsiF F m hm) := by
  induction s using Finsupp.induction with
  | zero => refine Submodule.mem_map.mpr ⟨fun i => if i.val = 0 then 1 else 0, fun i => by by_cases hi : i.val = 0 <;> [simpa [segreShiftSub, hi] using (⟨1, rfl⟩ : ∃ y : F, MvPolynomial.C y = 1); simp [segreShiftSub, hi]], ?_⟩; dsimp [segrePsiF]; rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)] <;> [simp [segreGen]; (intro i _ hi; simp [show i.val ≠ 0 from fun h0 => hi (Fin.ext h0)]); (intro h; exact absurd (Finset.mem_univ _) h)]
  | single_add p n s _ hn ih => clear hn; induction n with | zero => simpa using ih | succ n ihn =>
      rw [show (Finsupp.single p (n + 1) + s).degree = (Finsupp.single p n + s).degree + 1 by simp only [map_add, Finsupp.degree_single]; omega, show Finsupp.single p (n + 1) + s = Finsupp.single p 1 + (Finsupp.single p n + s) by rw [Nat.add_comm n 1, Finsupp.single_add, add_assoc], ← one_mul (1 : F), ← MvPolynomial.monomial_mul_monomial, show MvPolynomial.monomial (Finsupp.single p 1) (1 : F) = MvPolynomial.X p by rw [← MvPolynomial.X_pow_eq_monomial, pow_one], map_mul]; rcases p with ⟨r, c⟩; fin_cases r <;> [exact segre_detX_mul_mem F hm c ihn; exact segre_detY_mul_mem F hm c ihn]
private lemma segreShiftSub_finite (m d : ℕ) (i : Fin m) : Module.Finite F (segreShiftSub F m d i) := by
  by_cases hi : i.val = 0; · rw [show segreShiftSub F m d i = MvPolynomial.homogeneousSubmodule (Fin (m + 1)) F d by simp [segreShiftSub, hi]]; exact Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg _ F d)
  cases d with | zero => rw [show segreShiftSub F m 0 i = ⊥ by simp [segreShiftSub, hi]]; infer_instance | succ k => rw [show segreShiftSub F m (k + 1) i = MvPolynomial.homogeneousSubmodule (Fin (m + 1)) F k by simp [segreShiftSub, hi]]; exact Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg _ F k)
private noncomputable def segreGPieceEquiv (m d : ℕ) : segreGPiece F m d ≃ₗ[F] (∀ i : Fin m, segreShiftSub F m d i) :=
  { toFun := fun g i => ⟨g.1 i, g.2 i⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
private lemma segreShiftSub_finrank (m d : ℕ) (i : Fin m) : Module.finrank F (segreShiftSub F m d i) = if i.val = 0 then Nat.choose (m + d) d else if d = 0 then 0 else Nat.choose (m + (d - 1)) (d - 1) := by
  by_cases hi : i.val = 0; · simp only [hi, ↓reduceIte]; exact (LinearEquiv.ofEq _ _ (by simp [segreShiftSub, hi])).finrank_eq.trans (finrank_homogeneousSubmodule_succ F m d)
  cases d with | zero => simp only [hi, ↓reduceIte]; exact (LinearEquiv.ofEq _ _ (by simp [segreShiftSub, hi])).finrank_eq.trans (finrank_bot F _) | succ k => simp only [hi, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_one_sub_one]; exact (LinearEquiv.ofEq _ _ (by simp [segreShiftSub, hi])).finrank_eq.trans (finrank_homogeneousSubmodule_succ F m k)
private lemma segreGPiece_finrank (m d : ℕ) (hm : 1 ≤ m) : Module.finrank F (segreGPiece F m d) = Module.finrank F (segreHomogeneousPiece F m d) := by
  let : ∀ i, Module.Finite F (segreShiftSub F m d i) := segreShiftSub_finite F m d; rw [(segreGPieceEquiv F m d).finrank_eq, Module.finrank_pi_fintype, segreHomogeneousPiece_finrank F m hm d]; simp_rw [segreShiftSub_finrank F m d]
  cases d with | zero => rw [Finset.sum_eq_single ⟨0, hm⟩ (fun i _ hi => by simp [show i.val ≠ 0 from fun h => hi (Fin.ext h)]) (fun h => absurd (Finset.mem_univ _) h)]; simp | succ k =>
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hm⟩)]
    have hc : ∀ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), (if i.val = 0 then (m + (k + 1)).choose (k + 1) else if k + 1 = 0 then 0 else (m + (k + 1 - 1)).choose (k + 1 - 1)) = (m + k).choose k := fun i hi => by simp [show i.val ≠ 0 from fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, smul_eq_mul, show (if (⟨0, hm⟩ : Fin m).val = 0 then Nat.choose (m + (k + 1)) (k + 1) else if k + 1 = 0 then 0 else Nat.choose (m + (k + 1 - 1)) (k + 1 - 1)) = Nat.choose (m + (k + 1)) (k + 1) from rfl, show m + (k + 1) - 1 = m + k by omega]
    have hbinom : (k + 1) * Nat.choose (m + k) (k + 1) = m * Nat.choose (m + k) k := (by have h := Nat.choose_succ_right_eq (m + k) k; rw [show m + k - k = m by omega] at h; linarith)
    have hch : Nat.choose (m + (k + 1)) (k + 1) = Nat.choose (m + k) k + Nat.choose (m + k) (k + 1) := (by simpa [add_assoc, add_comm] using Nat.choose_succ_succ (m + k) k)
    have hm1 : (m - 1) * Nat.choose (m + k) k + Nat.choose (m + k) k = m * Nat.choose (m + k) k := (by cases m with | zero => omega | succ _ => simp [add_mul]); linarith
private noncomputable def segrePsiPiece (m d : ℕ) (hm : 1 ≤ m) : segreGPiece F m d →ₗ[F] segreHomogeneousPiece F m d :=
  ⟨⟨fun g => ⟨segreQuotToSubalgebra F m (segrePsiF F m hm g.1), segrePsi_maps_piece F hm g.2⟩, fun _ _ => Subtype.ext (by simp [map_add])⟩, fun _ _ => Subtype.ext (by simp)⟩
private lemma segrePsi_piece_surj (m d : ℕ) (hm : 1 ≤ m) : Function.Surjective (segrePsiPiece F m d hm) := by
  intro ⟨y, hy⟩; obtain ⟨p, hp⟩ := y.2
  have hy' : y.val = segreEvalHom F m (p.homogeneousComponent d) := by
    have hsum : (SegreSubalgebra F m).val y = ∑ k ∈ Finset.range (p.totalDegree + 1), segreEvalHom F m (p.homogeneousComponent k) := by conv_lhs => rw [show (SegreSubalgebra F m).val y = y.val from rfl, ← hp, ← MvPolynomial.sum_homogeneousComponent p]; exact map_sum (segreEvalHom F m) _ _
    have hc := congrArg (MvPolynomial.homogeneousComponent (2 * d)) hsum; have hy0 : ((SegreSubalgebra F m).val y).IsHomogeneous (2 * d) := hy; rw [MvPolynomial.homogeneousComponent_eq_self hy0, map_sum] at hc; change (SegreSubalgebra F m).val y = _; rw [hc]
    by_cases hd : d ∈ Finset.range (p.totalDegree + 1)
    · rw [Finset.sum_eq_single d] <;> [exact MvPolynomial.homogeneousComponent_eq_self (segreEval_homog F (MvPolynomial.homogeneousComponent_mem d p)); (intro k _ _; rw [MvPolynomial.homogeneousComponent_of_mem (segreEval_homog F (MvPolynomial.homogeneousComponent_mem k p))]; split_ifs <;> [omega; rfl]); (intro h; exact absurd hd h)]
    · rw [Finset.sum_eq_zero] <;> [(symm; rw [Finset.mem_range, not_lt] at hd; simp [MvPolynomial.homogeneousComponent_eq_zero _ _ hd]); (intro k hk; rw [MvPolynomial.homogeneousComponent_of_mem (segreEval_homog F (MvPolynomial.homogeneousComponent_mem k p))]; split_ifs with h; exact absurd hk (by rw [show k = d by omega]; exact hd); rfl)]
  have hq : Ideal.Quotient.mk (detIdeal2 F m) (p.homogeneousComponent d) ∈ (segreGPiece F m d).map (segrePsiF F m hm) := by
    rw [← (p.homogeneousComponent d).support_sum_monomial_coeff, map_sum]; refine Submodule.sum_mem _ fun s hs => ?_; have hsd : s.degree = d := (by rw [Finsupp.degree_eq_weight_one]; exact MvPolynomial.homogeneousComponent_mem d p (MvPolynomial.mem_support_iff.mp hs))
    rw [← mul_one ((p.homogeneousComponent d).coeff s), ← MvPolynomial.C_mul_monomial, map_mul, show Ideal.Quotient.mk (detIdeal2 F m) (MvPolynomial.C ((p.homogeneousComponent d).coeff s)) = algebraMap F (DeterminantalQuot F m) ((p.homogeneousComponent d).coeff s) from rfl, ← Algebra.smul_def, ← hsd]; exact Submodule.smul_mem _ _ (segre_mono_mem_piece F hm s)
  rcases hq with ⟨g, hg, hgx⟩; refine ⟨⟨g, hg⟩, Subtype.ext (Subtype.ext ?_)⟩; change (segreQuotToSubalgebra F m (segrePsiF F m hm g)).1 = y.val; rw [hgx]; exact hy'.symm
private lemma segrePsi_piece_inj (m d : ℕ) (hm : 1 ≤ m) : Function.Injective (segrePsiPiece F m d hm) := by
  let : ∀ i, Module.Finite F (segreShiftSub F m d i) := segreShiftSub_finite F m d; have : FiniteDimensional F (segreGPiece F m d) := LinearEquiv.finiteDimensional (segreGPieceEquiv F m d).symm
  have : FiniteDimensional F (segreHomogeneousPiece F m d) := Module.Finite.of_surjective (segrePsiPiece F m d hm) (segrePsi_piece_surj F m d hm)
  have hiff := @LinearMap.injective_iff_surjective_of_finrank_eq_finrank F (segreGPiece F m d) _ _ _ (segreHomogeneousPiece F m d) _ _ _ _ (segreGPiece_finrank F m d hm) (segrePsiPiece F m d hm)
  exact hiff.mpr (segrePsi_piece_surj F m d hm)
private lemma segrePsiF_bij (m : ℕ) (hm : 1 ≤ m) : Function.Bijective (segrePsiF F m hm) := by
  have hsb := segreQuotToSubalgebra_bijective F m; constructor
  · intro g1 g2 hg; suffices h0 : ∀ g, segrePsiF F m hm g = 0 → g = 0 from sub_eq_zero.mp (h0 (g1 - g2) (by rw [map_sub, hg, sub_self]))
    intro g hg0; set N := Finset.univ.sup (fun i : Fin m => (g i).totalDegree) + 1; let gd (d : ℕ) : Fin m → MvPolynomial (Fin (m + 1)) F := fun i => if i.val = 0 then (g i).homogeneousComponent d else if d = 0 then 0 else (g i).homogeneousComponent (d - 1)
    have hgd_mem d : gd d ∈ segreGPiece F m d := fun i => by by_cases hi : i.val = 0 <;> [exact (by simp only [gd, segreShiftSub, hi, ↓reduceIte]; exact MvPolynomial.homogeneousComponent_mem _ _); exact (by cases d with | zero => simp [gd, segreShiftSub, hi] | succ _ => simp only [gd, segreShiftSub, hi, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_one_sub_one]; exact MvPolynomial.homogeneousComponent_mem _ _)]
    have hg_sum : ∑ d ∈ Finset.range (N + 2), gd d = g := by
      funext i; rw [Finset.sum_apply]; have hdeg : (g i).totalDegree < N := Nat.lt_succ_of_le (Finset.le_sup (f := fun i : Fin m => (g i).totalDegree) (Finset.mem_univ i)); have hcomp_sum M (hM : (g i).totalDegree < M) : ∑ d ∈ Finset.range M, (g i).homogeneousComponent d = g i := by rw [show M = ((g i).totalDegree + 1) + (M - ((g i).totalDegree + 1)) by omega, Finset.sum_range_add, MvPolynomial.sum_homogeneousComponent, Finset.sum_eq_zero (fun k hk => MvPolynomial.homogeneousComponent_eq_zero _ _ (by simp only [Finset.mem_range] at hk; omega)), add_zero]
      by_cases hi : i.val = 0 <;> [exact (by simp only [gd, hi, ↓reduceIte]; exact hcomp_sum (N + 2) (by omega)); exact (by rw [Finset.sum_range_succ']; simp only [gd, hi, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_one_sub_one, add_zero]; exact hcomp_sum (N + 1) (by omega))]
    have hsum_val : ∑ d ∈ Finset.range (N + 2), (SegreSubalgebra F m).val (segreQuotToSubalgebra F m (segrePsiF F m hm (gd d))) = 0 := (by rw [← map_sum (SegreSubalgebra F m).val, ← map_sum, ← map_sum (segrePsiF F m hm), hg_sum, hg0, map_zero, map_zero])
    have hhom d : ((SegreSubalgebra F m).val (segreQuotToSubalgebra F m (segrePsiF F m hm (gd d)))).IsHomogeneous (2 * d) := segrePsi_maps_piece F hm (hgd_mem d)
    have hgd_zero : ∀ d ∈ Finset.range (N + 2), gd d = 0 := fun d hd => by
      have hc := congrArg (MvPolynomial.homogeneousComponent (2 * d)) hsum_val; rw [map_zero, map_sum, Finset.sum_eq_single d] at hc
      · rw [MvPolynomial.homogeneousComponent_eq_self (hhom d)] at hc; exact congrArg Subtype.val (@segrePsi_piece_inj F _ m d hm ⟨gd d, hgd_mem d⟩ 0 (by rw [map_zero]; exact Subtype.ext (Subtype.ext hc)))
      · intro k _ hkd; rw [MvPolynomial.homogeneousComponent_of_mem (hhom k)]; exact ite_eq_right_iff.mpr (fun h => absurd h (by omega))
      · exact absurd hd
    rw [← hg_sum, Finset.sum_eq_zero hgd_zero]
  · intro a; obtain ⟨q, hq⟩ := (segreQuotToSubalgebra F m a).2
    have hterm d : ∃ g : segreGPiece F m d, segreQuotToSubalgebra F m (segrePsiF F m hm g.1) = segreQuotToSubalgebra F m (Ideal.Quotient.mk (detIdeal2 F m) (q.homogeneousComponent d)) := (by obtain ⟨g, hg⟩ := segrePsi_piece_surj F m d hm ⟨⟨segreEvalHom F m (q.homogeneousComponent d), q.homogeneousComponent d, rfl⟩, segreEval_homog F (MvPolynomial.homogeneousComponent_mem d q)⟩; exact ⟨g, congrArg Subtype.val hg⟩)
    choose gd hgd using hterm; refine ⟨∑ d ∈ Finset.range (q.totalDegree + 1), (gd d).1, hsb.1 (Subtype.ext ?_)⟩; change (SegreSubalgebra F m).val (segreQuotToSubalgebra F m (segrePsiF F m hm _)) = (SegreSubalgebra F m).val (segreQuotToSubalgebra F m a); rw [map_sum (segrePsiF F m hm), map_sum, map_sum (SegreSubalgebra F m).val]; simp_rw [fun d => congrArg (SegreSubalgebra F m).val (hgd d)]; change (∑ d ∈ Finset.range (q.totalDegree + 1), segreEvalHom F m (q.homogeneousComponent d)) = (segreQuotToSubalgebra F m a).1; rw [← map_sum, MvPolynomial.sum_homogeneousComponent q]; exact hq

/-- **BS2 Lemma 7.12(2) (Noether normalization freeness):** `DeterminantalQuot F m` is a free
module of rank `m` over `F[θ₀, ..., θₘ]` via `segreParamAlgHom F m hm`. -/
theorem segreParamAlgHom_exists_free_basis (m : ℕ) (hm : 1 ≤ m) :
    letI : Algebra (MvPolynomial (Fin (m + 1)) F) (DeterminantalQuot F m) :=
      (segreParamAlgHom F m hm).toRingHom.toAlgebra
    Nonempty (Module.Basis (Fin m) (MvPolynomial (Fin (m + 1)) F) (DeterminantalQuot F m)) := by
  let : Algebra (MvPolynomial (Fin (m + 1)) F) (DeterminantalQuot F m) := (segreParamAlgHom F m hm).toRingHom.toAlgebra; let Ψ : (Fin m → MvPolynomial (Fin (m + 1)) F) →ₗ[MvPolynomial (Fin (m + 1)) F] DeterminantalQuot F m := ⟨⟨segrePsiF F m hm, (segrePsiF F m hm).map_add'⟩, fun p g => by simp only [segrePsiF, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, Algebra.smul_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; change segreParamAlgHom F m hm (p * g i) * segreGen F i = segreParamAlgHom F m hm p * (segreParamAlgHom F m hm (g i) * segreGen F i); rw [map_mul, mul_assoc]⟩
  exact ⟨Module.Basis.ofEquivFun (LinearEquiv.ofBijective Ψ (segrePsiF_bij F m hm)).symm⟩

private lemma detIdeal2_le_ker {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} (f : TwoByMMatrixPoly R m →+* S) (hf : ∀ (row : Fin 2 → Fin 2) (col : Fin 2 → Fin m), f (MvPolynomial.X (row 0, col 0) * MvPolynomial.X (row 1, col 1) - MvPolynomial.X (row 0, col 1) * MvPolynomial.X (row 1, col 0)) = 0) : detIdeal2 R m ≤ RingHom.ker f := by
  rw [detIdeal2, MvPolynomial.determinantalIdeal_le_iff]; intro row col; rw [RingHom.mem_ker, Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_fin_two]; simpa [Matrix.mvPolynomialX_apply] using hf row col
private lemma ringKrullDim_le_of_finite {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S] : ringKrullDim S ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) fun P Q h => by rw [← PrimeSpectrum.asIdeal_lt_asIdeal, PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal]; exact Ideal.IsIntegral.under_lt_under ((PrimeSpectrum.asIdeal_lt_asIdeal P Q).2 h)
private lemma mvPolynomial_ringKrullDim (K : Type*) [Field K] (n : ℕ) : ringKrullDim (MvPolynomial (Fin n) K) = (n : ℕ) := by
  have hK : ringKrullDim K = 0 := le_antisymm (Ring.krullDimLE_iff.mp inferInstance) ringKrullDim_nonneg_of_nontrivial; rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, hK, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
private lemma mvPolynomial_X_isRegular (n : ℕ) : RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) F) (List.ofFn (MvPolynomial.X (R := F) (σ := Fin n))) := by
  open scoped Pointwise in induction n with
  | zero => simp [RingTheory.Sequence.IsRegular.nil]
  | succ n ih =>
    rw [List.ofFn_succ, RingTheory.Sequence.isRegular_cons_iff']; refine ⟨fun a b h => mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) h, ?_⟩
    let P := MvPolynomial (Fin (n + 1)) F; let Q := MvPolynomial (Fin n) F; let fwd : P →+* Q := MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases 0 MvPolynomial.X); let x0 : P := MvPolynomial.X 0
    have hker : ∀ x ∈ (x0 • (⊤ : Submodule P P)).toAddSubgroup, fwd x = 0 := fun x hx => by rcases (Submodule.mem_smul_pointwise_iff_exists x x0 (⊤ : Submodule P P)).1 hx with ⟨q, -, rfl⟩; rw [smul_eq_mul, map_mul, MvPolynomial.eval₂Hom_X', Fin.cases_zero, zero_mul]
    let f : QuotSMulTop x0 P →+ Q := QuotientAddGroup.lift _ fwd.toAddMonoidHom hker; let g : Q →+ QuotSMulTop x0 P := (QuotientAddGroup.mk' _).comp (MvPolynomial.rename Fin.succ).toRingHom.toAddMonoidHom
    have hdiff : ∀ p : P, MvPolynomial.rename Fin.succ (fwd p) - p ∈ Ideal.span {x0} := fun p => by induction p using MvPolynomial.induction_on with
      | C c => dsimp [fwd]; rw [MvPolynomial.eval₂Hom_C, MvPolynomial.rename_C, sub_self]; exact zero_mem _ | add a b ha hb => simpa [map_add, sub_add_sub_comm] using Ideal.add_mem _ ha hb
      | mul_X p i hp => cases i using Fin.cases with | zero => dsimp [fwd]; rw [map_mul, MvPolynomial.eval₂Hom_X', Fin.cases_zero, mul_zero, map_zero, zero_sub, Ideal.neg_mem_iff, Ideal.mem_span_singleton]; exact dvd_mul_left x0 p | succ j => dsimp [fwd] at *; rw [map_mul, MvPolynomial.eval₂Hom_X', Fin.cases_succ, map_mul, MvPolynomial.rename_X, ← sub_mul]; exact Ideal.mul_mem_right _ _ hp
    have hfg : Function.LeftInverse g f := fun x => by induction x using QuotientAddGroup.induction_on with | H p => change QuotientAddGroup.mk (MvPolynomial.rename Fin.succ (fwd p)) = QuotientAddGroup.mk p; rw [QuotientAddGroup.eq, neg_add_eq_sub, ← neg_sub]; rcases Ideal.mem_span_singleton.1 ((Ideal.span {x0}).neg_mem (hdiff p)) with ⟨q, hq⟩; exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨q, trivial, hq.symm⟩
    have hfmk : ∀ p : P, f (QuotientAddGroup.mk p) = fwd p := fun _ => rfl
    have hgf : Function.RightInverse g f := fun q => by induction q using MvPolynomial.induction_on with
      | C c => change f (QuotientAddGroup.mk (MvPolynomial.rename Fin.succ (MvPolynomial.C c))) = _; rw [hfmk, MvPolynomial.rename_C]; exact MvPolynomial.eval₂Hom_C _ _ c | add a b ha hb => simp [map_add, ha, hb]
      | mul_X q i hq => have hmul : g (q * MvPolynomial.X i) = QuotientAddGroup.mk (MvPolynomial.rename Fin.succ q * MvPolynomial.X i.succ) := (by rw [show g (q * MvPolynomial.X i) = QuotientAddGroup.mk (MvPolynomial.rename Fin.succ (q * MvPolynomial.X i)) from rfl, map_mul, MvPolynomial.rename_X]); change f (g (q * MvPolynomial.X i)) = q * MvPolynomial.X i; rw [hmul, hfmk, map_mul, show fwd (MvPolynomial.rename Fin.succ q) = q from hq, show fwd (MvPolynomial.X i.succ) = MvPolynomial.X i from by dsimp [fwd]; rw [MvPolynomial.eval₂Hom_X', Fin.cases_succ]]
    let e : QuotSMulTop x0 P ≃+ Q := { toFun := f, invFun := g, left_inv := hfg, right_inv := hgf, map_add' := f.map_add' }
    refine (e.symm.isRegular_congr ?_).mp ih; rw [List.forall₂_map_right_iff, List.forall₂_iff_get]; refine ⟨by simp, fun i _ h2 q => ?_⟩; simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact (show (Ideal.Quotient.mk (Ideal.span {x0}) (MvPolynomial.X (Fin.succ ⟨i, by simpa using h2⟩))) • (g q) = g (MvPolynomial.X ⟨i, by simpa using h2⟩ * q) by change QuotientAddGroup.mk (MvPolynomial.X _ * MvPolynomial.rename Fin.succ q) = QuotientAddGroup.mk (MvPolynomial.rename Fin.succ (MvPolynomial.X _ * q)); simp [map_mul]).symm
private lemma segreTheta_isRegular_aux (m : ℕ) (hm : 1 ≤ m) : RingTheory.Sequence.IsRegular (DeterminantalQuot F m) (List.ofFn (segreTheta F m hm)) := by
  let : Algebra (MvPolynomial (Fin (m + 1)) F) (DeterminantalQuot F m) := (segreParamAlgHom F m hm).toRingHom.toAlgebra; obtain ⟨b⟩ := segreParamAlgHom_exists_free_basis F m hm; have : Module.Free (MvPolynomial (Fin (m + 1)) F) (DeterminantalQuot F m) := Module.Free.of_basis b
  have hw0 : RingTheory.Sequence.IsWeaklyRegular (DeterminantalQuot F m) (List.ofFn (MvPolynomial.X (R := F) (σ := Fin (m + 1)))) := ((TensorProduct.rid (MvPolynomial (Fin (m + 1)) F) (DeterminantalQuot F m)).isWeaklyRegular_congr _).mp ((mvPolynomial_X_isRegular F (m + 1)).toIsWeaklyRegular.isWeaklyRegular_lTensor)
  have hw : RingTheory.Sequence.IsWeaklyRegular (DeterminantalQuot F m) (List.ofFn (segreTheta F m hm)) := by
    have hmap : List.ofFn (segreTheta F m hm) = (List.ofFn (MvPolynomial.X (R := F) (σ := Fin (m + 1)))).map (algebraMap (MvPolynomial (Fin (m + 1)) F) (DeterminantalQuot F m)) := (by rw [List.map_ofFn]; congr 1; funext r; exact (MvPolynomial.aeval_X _ r).symm); rw [hmap, RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff]; exact hw0
  refine ⟨hw, ?_⟩; rw [Ideal.smul_eq_mul, Ideal.mul_top]; intro htop; let ev0 : DeterminantalQuot F m →ₐ[F] F := (MvPolynomial.aeval (R := F) (0 : Fin 2 ⊕ Fin m → F)).comp ((SegreSubalgebra F m).val.comp (segreQuotToSubalgebra F m))
  have hle : Ideal.ofList (List.ofFn (segreTheta F m hm)) ≤ RingHom.ker ev0.toRingHom := by
    rw [Ideal.ofList, Ideal.span_le]; intro _ hx; simp only [Set.mem_ofPred_eq, List.mem_ofFn] at hx; rcases hx with ⟨r, rfl⟩; rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    have hxy a b : ev0 (Ideal.Quotient.mk (detIdeal2 F m) (MvPolynomial.X (a, b))) = 0 := (by have hsq : (segreQuotToSubalgebra F m (Ideal.Quotient.mk (detIdeal2 F m) (MvPolynomial.X (a, b)))).1 = segreEvalHom F m (MvPolynomial.X (a, b)) := rfl; simp [ev0, hsq, segreEvalHom]); dsimp [segreTheta]; split_ifs <;> simp [detX, detY, hxy]
  have hmem : (1 : DeterminantalQuot F m) ∈ Ideal.ofList (List.ofFn (segreTheta F m hm)) := htop ▸ Submodule.mem_top; have h1 := hle hmem; rw [RingHom.mem_ker, map_one] at h1; exact one_ne_zero h1

/-- **BS2 Lemma 7.12(1):** Over any field `F` and `m ≥ 1`, `DeterminantalQuot F m` has Krull
dimension `m + 1`. -/
theorem ringKrullDim_determinantalQuot (m : ℕ) (hm : 1 ≤ m) :
    ringKrullDim (DeterminantalQuot F m) = (m + 1 : ℕ) := by
  let : Algebra (MvPolynomial (Fin (m + 1)) F) (DeterminantalQuot F m) := (segreParamAlgHom F m hm).toRingHom.toAlgebra; obtain ⟨b⟩ := segreParamAlgHom_exists_free_basis F m hm; have : Module.Finite (MvPolynomial (Fin (m + 1)) F) (DeterminantalQuot F m) := Module.Finite.of_basis b
  have hle : ringKrullDim (DeterminantalQuot F m) ≤ (m + 1 : ℕ) := (by simpa [mvPolynomial_ringKrullDim] using ringKrullDim_le_of_finite (R := MvPolynomial (Fin (m + 1)) F) (S := DeterminantalQuot F m))
  have hge : ((m + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (DeterminantalQuot F m) := (by have hlen := (segreTheta_isRegular_aux F m hm).length_le_supportDim; rwa [List.length_ofFn, Module.supportDim_self_eq_ringKrullDim] at hlen); exact le_antisymm hle hge

/-- **BS2 Lemma 7.12(2):** The `m + 1` linear forms `segreTheta F m hm` form a regular sequence
in `DeterminantalQuot F m`. -/
theorem segreTheta_isRegular (m : ℕ) (hm : 1 ≤ m) :
    RingTheory.Sequence.IsRegular (DeterminantalQuot F m) (List.ofFn (segreTheta F m hm)) :=
  segreTheta_isRegular_aux F m hm

/-- **BS2 Lemma 7.12(2):** Over any field `F` (including `𝔽₂` and `ℚ`) and `m ≥ 1`,
`DeterminantalQuot F m` is a Cohen–Macaulay ring. -/
theorem determinantalQuot_isCohenMacaulay_field (m : ℕ) (hm : 1 ≤ m) :
    TauCeti.Ring.IsCohenMacaulay (DeterminantalQuot F m) := by
  let : Algebra (MvPolynomial (Fin (m + 1)) F) (DeterminantalQuot F m) := (segreParamAlgHom F m hm).toRingHom.toAlgebra; obtain ⟨b⟩ := segreParamAlgHom_exists_free_basis F m hm; have : Module.Free (MvPolynomial (Fin (m + 1)) F) (DeterminantalQuot F m) := Module.Free.of_basis b; have : Module.Finite (MvPolynomial (Fin (m + 1)) F) (DeterminantalQuot F m) := Module.Finite.of_basis b
  have : IsNoetherianRing (DeterminantalQuot F m) := isNoetherianRing_of_surjective (TwoByMMatrixPoly F m) _ _ Ideal.Quotient.mk_surjective
  have : TauCeti.Ring.IsCohenMacaulay (MvPolynomial (Fin (m + 1)) F) := ⟨fun _ _ => MvPolynomial.isCohenMacaulay_localization_atPrime (fun _ _ => (TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero (R := F)).isCohenMacaulay_localization _) _⟩
  refine TauCeti.Ring.IsCohenMacaulay.of_flat (R := MvPolynomial (Fin (m + 1)) F) fun p _ => ?_; have : Module.Finite p.ResidueField (p.Fiber (DeterminantalQuot F m)) := inferInstance; have : IsNoetherianRing (p.Fiber (DeterminantalQuot F m)) := isNoetherian_of_tower p.ResidueField inferInstance
  have : Ring.KrullDimLE 0 (p.Fiber (DeterminantalQuot F m)) := Ring.krullDimLE_iff.mpr <| (ringKrullDim_le_of_finite (R := p.ResidueField) (S := p.Fiber (DeterminantalQuot F m))).trans (Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 0 p.ResidueField))
  exact TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero

/-- **BS2 Lemma 7.12(3):** `DeterminantalQuot F m ⧸ (x₁, ..., xₘ) ≃ₐ[F] F[y₁, ..., yₘ]`. -/
theorem determinantalQuot_quotient_firstRow_equiv (m : ℕ) :
    Nonempty ((DeterminantalQuot F m ⧸ segreFirstRowIdeal F m) ≃ₐ[F] MvPolynomial (Fin m) F) := by
  let φ0 : TwoByMMatrixPoly F m →ₐ[F] MvPolynomial (Fin m) F := MvPolynomial.aeval fun p : Fin 2 × Fin m => if p.1 = 0 then 0 else MvPolynomial.X p.2
  have hker0 : detIdeal2 F m ≤ RingHom.ker φ0.toRingHom := detIdeal2_le_ker φ0.toRingHom fun row col => by simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub, map_mul, φ0, MvPolynomial.aeval_X]; by_cases h1 : row 1 = 0 <;> by_cases h0 : row 0 = 0 <;> simp [h1, h0, mul_comm]
  let φ : DeterminantalQuot F m →ₐ[F] MvPolynomial (Fin m) F := Ideal.Quotient.liftₐ (detIdeal2 F m) φ0 fun a ha => RingHom.mem_ker.1 (hker0 ha)
  have hker1 : segreFirstRowIdeal F m ≤ RingHom.ker φ.toRingHom := by rw [segreFirstRowIdeal, Ideal.span_le]; rintro _ ⟨i, rfl⟩; change Ideal.Quotient.lift (detIdeal2 F m) φ0.toRingHom _ (Ideal.Quotient.mk (detIdeal2 F m) (MvPolynomial.X (0, i))) = 0; rw [Ideal.Quotient.lift_mk]; simp [φ0]
  let f : (DeterminantalQuot F m ⧸ segreFirstRowIdeal F m) →ₐ[F] MvPolynomial (Fin m) F := Ideal.Quotient.liftₐ (segreFirstRowIdeal F m) φ fun a ha => RingHom.mem_ker.1 (hker1 ha)
  let g : MvPolynomial (Fin m) F →ₐ[F] (DeterminantalQuot F m ⧸ segreFirstRowIdeal F m) := MvPolynomial.aeval fun i => Ideal.Quotient.mk (segreFirstRowIdeal F m) (detY F i)
  have hfg : f.comp g = AlgHom.id F _ := MvPolynomial.algHom_ext fun i => by dsimp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq, g]; rw [MvPolynomial.aeval_X]; change Ideal.Quotient.lift (segreFirstRowIdeal F m) φ.toRingHom _ (Ideal.Quotient.mk (segreFirstRowIdeal F m) (detY F i)) = MvPolynomial.X i; rw [Ideal.Quotient.lift_mk]; change φ (detY F i) = _; rw [detY]; change Ideal.Quotient.lift (detIdeal2 F m) φ0.toRingHom _ (Ideal.Quotient.mk (detIdeal2 F m) (MvPolynomial.X (1, i))) = _; rw [Ideal.Quotient.lift_mk]; simp [φ0]
  have hgf : g.comp f = AlgHom.id F _ := by
    refine Ideal.Quotient.algHom_ext _ (Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun p => ?_)); have hfmk : ∀ x, f (Ideal.Quotient.mk (segreFirstRowIdeal F m) x) = φ x := fun _ => rfl; have hφmk : ∀ x, φ (Ideal.Quotient.mk (detIdeal2 F m) x) = φ0 x := fun _ => rfl
    dsimp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq]; rw [show (Ideal.Quotient.mkₐ F (segreFirstRowIdeal F m)) ((Ideal.Quotient.mkₐ F (detIdeal2 F m)) (MvPolynomial.X p)) = Ideal.Quotient.mk (segreFirstRowIdeal F m) (Ideal.Quotient.mk (detIdeal2 F m) (MvPolynomial.X p)) from rfl, hfmk, hφmk]
    rcases p with ⟨r, c⟩; fin_cases r; · simp only [φ0, MvPolynomial.aeval_X]; exact (Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [segreFirstRowIdeal]; exact Ideal.subset_span ⟨c, rfl⟩)).symm
    simp [φ0, g, detY]
  exact ⟨AlgEquiv.ofAlgHom f g hfg hgf⟩

/-- **BS2 Lemma 7.12(3):** Over any field `F` and `m ≥ 1`, the ideal `(x₁, ..., xₘ)` has height
`1` in `DeterminantalQuot F m` (exact codimension `1`). -/
theorem height_segreFirstRowIdeal (m : ℕ) (hm : 1 ≤ m) :
    (segreFirstRowIdeal F m).height = 1 := by
  obtain ⟨e⟩ := determinantalQuot_quotient_firstRow_equiv F m; have : IsDomain (DeterminantalQuot F m ⧸ segreFirstRowIdeal F m) := e.toMulEquiv.isDomain (MvPolynomial (Fin m) F)
  have hp : (segreFirstRowIdeal F m).IsPrime := ⟨Ideal.Quotient.nontrivial_iff.mp inferInstance, fun {a b} hab => by have h := congrArg e (Ideal.Quotient.eq_zero_iff_mem.mpr hab); rw [(Ideal.Quotient.mk (segreFirstRowIdeal F m)).map_mul, map_mul, map_zero, mul_eq_zero] at h; exact h.imp (fun ha => Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (ha.trans (map_zero e).symm))) (fun hb => Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (hb.trans (map_zero e).symm)))⟩
  have hle : (segreFirstRowIdeal F m).height ≤ 1 := by have h := (segreFirstRowIdeal F m).height_add_ringKrullDim_quotient_le; rw [e.toRingEquiv.ringKrullDim, mvPolynomial_ringKrullDim, ringKrullDim_determinantalQuot F m hm, Nat.cast_add, Nat.cast_one, ← WithBot.coe_one, ← WithBot.coe_natCast m, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe, add_comm (m : ℕ∞) 1] at h; exact (WithTop.add_le_add_iff_right (ENat.natCast_ne_top m)).mp h
  have : IsDomain (DeterminantalQuot F m) := determinantalQuot_isDomain F m; have hbot : (⊥ : Ideal (DeterminantalQuot F m)).IsPrime := Ideal.isPrime_bot
  have hlt : (⊥ : Ideal (DeterminantalQuot F m)) < segreFirstRowIdeal F m := by rw [lt_iff_le_and_ne]; refine ⟨bot_le, fun h => ?_⟩; have hx : detX F ⟨0, hm⟩ ∈ (⊥ : Ideal (DeterminantalQuot F m)) := h ▸ Ideal.subset_span ⟨⟨0, hm⟩, rfl⟩; have hx0 : (segreQuotToSubalgebra F m (detX F ⟨0, hm⟩)).1 = 0 := (by rw [Ideal.mem_bot.mp hx, map_zero, ZeroMemClass.coe_zero]); rw [show (segreQuotToSubalgebra F m (detX F ⟨0, hm⟩)).1 = segreEvalHom F m (MvPolynomial.X (0, ⟨0, hm⟩)) from rfl] at hx0; simp only [segreEvalHom, MvPolynomial.aeval_X] at hx0; exact mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _) hx0
  exact le_antisymm hle (le_trans le_add_self (Ideal.height_add_one_le_of_lt_of_isPrime hlt))
end FieldCM
section IntCM
/-- Over `ℤ`, for `m ≥ 1`, `DeterminantalQuot ℤ m` is a Cohen–Macaulay ring (flat over the CM
ring `ℤ` with CM field fibers). -/
theorem determinantalQuot_isCohenMacaulay_int (m : ℕ) (hm : 1 ≤ m) :
    TauCeti.Ring.IsCohenMacaulay (DeterminantalQuot ℤ m) := by
  have : TauCeti.Ring.IsCohenMacaulay ℤ := ⟨fun p _ => by have : IsDomain (Localization.AtPrime p) := IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors; let iso := IsLocalization.orderIsoOfPrime p.primeCompl (Localization.AtPrime p); have : Ring.KrullDimLE 1 (Localization.AtPrime p) := Ring.krullDimLE_iff.mpr <| (Order.krullDim_le_of_strictMono (fun Q : PrimeSpectrum (Localization.AtPrime p) => (⟨(iso ⟨Q.1, Q.2⟩).1, (iso ⟨Q.1, Q.2⟩).2.1⟩ : PrimeSpectrum ℤ)) fun Q1 Q2 h => by change (iso ⟨Q1.1, Q1.2⟩).1 < (iso ⟨Q2.1, Q2.2⟩).1; exact Subtype.mk_lt_mk.mp (iso.strictMono (Subtype.mk_lt_mk.mpr h))).trans (Ring.krullDimLE_iff.mp inferInstance); exact Module.isCohenMacaulay_self_of_isDomain_of_krullDimLE_one⟩
  have : IsNoetherianRing (DeterminantalQuot ℤ m) := isNoetherianRing_of_surjective (TwoByMMatrixPoly ℤ m) _ _ Ideal.Quotient.mk_surjective; have : Module.Flat ℤ (DeterminantalQuot ℤ m) := determinantalQuot_flat_int m; refine TauCeti.Ring.IsCohenMacaulay.of_flat (R := ℤ) fun p _ => ?_
  let m0 : TwoByMMatrixPoly ℤ m →+* DeterminantalQuot p.ResidueField m := (Ideal.Quotient.mk (detIdeal2 p.ResidueField m)).comp (MvPolynomial.map (algebraMap ℤ p.ResidueField))
  have hm0 : detIdeal2 ℤ m ≤ RingHom.ker m0 := detIdeal2_le_ker m0 fun row col => by have hm1 := MvPolynomial.mvPolynomialMinor_mem_determinantalIdeal (R := p.ResidueField) (m := Fin 2) (n := Fin m) row col; rw [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_fin_two] at hm1; simp only [m0, RingHom.comp_apply, map_sub, map_mul, MvPolynomial.map_X]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa [detIdeal2, Matrix.mvPolynomialX_apply] using hm1)
  let fwdR : DeterminantalQuot ℤ m →+* DeterminantalQuot p.ResidueField m := Ideal.Quotient.lift _ m0 fun a ha => RingHom.mem_ker.1 (hm0 ha); let fwd : p.Fiber (DeterminantalQuot ℤ m) →ₐ[p.ResidueField] DeterminantalQuot p.ResidueField m := Algebra.TensorProduct.lift (Algebra.ofId p.ResidueField (DeterminantalQuot p.ResidueField m)) { toRingHom := fwdR, commutes' := fun n => by simp [fwdR, m0] } (fun _ _ => mul_comm _ _)
  let incl : DeterminantalQuot ℤ m →ₐ[ℤ] p.Fiber (DeterminantalQuot ℤ m) := Algebra.TensorProduct.includeRight
  let bwd0 : TwoByMMatrixPoly p.ResidueField m →ₐ[p.ResidueField] p.Fiber (DeterminantalQuot ℤ m) := MvPolynomial.aeval (R := p.ResidueField) (S₁ := p.Fiber (DeterminantalQuot ℤ m)) fun q => incl (Ideal.Quotient.mk (detIdeal2 ℤ m) (MvPolynomial.X q))
  have hbwd0_X (q) : bwd0 (MvPolynomial.X q) = incl (Ideal.Quotient.mk (detIdeal2 ℤ m) (MvPolynomial.X q)) := MvPolynomial.aeval_X _ q
  have hbwd0 : detIdeal2 p.ResidueField m ≤ RingHom.ker bwd0.toRingHom := by
    rw [detIdeal2, MvPolynomial.determinantalIdeal_le_iff]; intro row col; rw [RingHom.mem_ker, Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_fin_two, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]; simp only [Matrix.submatrix_apply, Matrix.mvPolynomialX_apply, map_sub, map_mul, hbwd0_X]
    have hmem := MvPolynomial.mvPolynomialMinor_mem_determinantalIdeal (R := ℤ) (m := Fin 2) (n := Fin m) row col; rw [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_fin_two] at hmem
    have hq : Ideal.Quotient.mk (detIdeal2 ℤ m) (MvPolynomial.X (row 0, col 0) * MvPolynomial.X (row 1, col 1) - MvPolynomial.X (row 0, col 1) * MvPolynomial.X (row 1, col 0)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa [detIdeal2] using hmem)
    rw [← map_mul incl, ← map_mul incl, ← map_sub incl, ← map_mul (Ideal.Quotient.mk (detIdeal2 ℤ m)), ← map_mul (Ideal.Quotient.mk (detIdeal2 ℤ m)), ← map_sub (Ideal.Quotient.mk (detIdeal2 ℤ m)), hq, map_zero]
  let bwd : DeterminantalQuot p.ResidueField m →ₐ[p.ResidueField] p.Fiber (DeterminantalQuot ℤ m) := Ideal.Quotient.liftₐ (detIdeal2 p.ResidueField m) bwd0 fun a ha => RingHom.mem_ker.1 (hbwd0 ha)
  have hfmk : ∀ x, fwd (incl x) = fwdR x := fun x => (Algebra.TensorProduct.lift_tmul (Algebra.ofId p.ResidueField (DeterminantalQuot p.ResidueField m)) { toRingHom := fwdR, commutes' := fun n => by simp [fwdR, m0] } (fun _ _ => mul_comm _ _) 1 x).trans (by simp)
  have hfrmk : ∀ a, fwdR (Ideal.Quotient.mk (detIdeal2 ℤ m) a) = m0 a := fun _ => rfl; have hbmk : ∀ a, bwd (Ideal.Quotient.mk (detIdeal2 p.ResidueField m) a) = bwd0 a := fun _ => rfl
  have h1 : fwd.comp bwd = AlgHom.id p.ResidueField _ := Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun q => by have hq : Ideal.Quotient.mkₐ p.ResidueField (detIdeal2 p.ResidueField m) (MvPolynomial.X q) = Ideal.Quotient.mk (detIdeal2 p.ResidueField m) (MvPolynomial.X q) := rfl; simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq, hq]; rw [hbmk, hbwd0_X, hfmk, hfrmk]; simp [m0])
  have h2 : bwd.comp fwd = AlgHom.id p.ResidueField _ := Algebra.TensorProduct.ext (by ext) (AlgHom.ext fun x => by
    let ψ : DeterminantalQuot ℤ m →ₐ[ℤ] p.Fiber (DeterminantalQuot ℤ m) := ((bwd.comp fwd).restrictScalars ℤ).comp incl; change ψ x = incl x; rcases Ideal.Quotient.mk_surjective x with ⟨q, rfl⟩; induction q using MvPolynomial.induction_on with
    | C n => rw [show Ideal.Quotient.mk (detIdeal2 ℤ m) (MvPolynomial.C n) = algebraMap ℤ (DeterminantalQuot ℤ m) n from rfl, AlgHom.commutes, AlgHom.commutes] | add a b ha hb => rw [(Ideal.Quotient.mk (detIdeal2 ℤ m)).map_add, map_add, map_add, ha, hb]
    | mul_X q i hq => rw [(Ideal.Quotient.mk (detIdeal2 ℤ m)).map_mul, map_mul, map_mul, hq]; congr 1; change bwd (fwd (incl (Ideal.Quotient.mk (detIdeal2 ℤ m) (MvPolynomial.X i)))) = _; rw [hfmk, hfrmk, show m0 (MvPolynomial.X i) = Ideal.Quotient.mk (detIdeal2 p.ResidueField m) (MvPolynomial.X i) by simp [m0], hbmk, hbwd0_X])
  obtain ⟨e⟩ : Nonempty (p.Fiber (DeterminantalQuot ℤ m) ≃ₐ[p.ResidueField] DeterminantalQuot p.ResidueField m) := ⟨AlgEquiv.ofAlgHom fwd bwd h1 h2⟩; have : TauCeti.Ring.IsCohenMacaulay (DeterminantalQuot p.ResidueField m) := determinantalQuot_isCohenMacaulay_field p.ResidueField m hm; exact e.symm.toRingEquiv.isCohenMacaulay
end IntCM
end Lib.General.Algebra.Determinantal
