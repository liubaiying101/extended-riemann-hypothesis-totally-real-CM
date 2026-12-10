module

public import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQ
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.MvPowerSeries.Basic
import Lib.HilbertModularForms.Analytic.FourierTorus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Simplicial Totally Positive Dual Bases and Power-Series Embeddings

Constructs arbitrary simplicial totally positive `ℚ`-bases `B : DualPosBasis M` inside `M^∨`,
their nonnegative trace coordinate map `B.natCoord : M ∩ C(B)^∨ → ℕ^g`, inverse `B.liftCoord`,
and the injective ring homomorphism `B.embedSeriesHom : FormalQSeries F M R →+* MvPowerSeries (Fin g) R`.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Compactification

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- A `ℚ`-basis of `F` consisting of totally positive elements of the trace-dual ideal `M^∨`
(an arbitrary simplicial cone inside `(M^∨)_+`, no unimodularity required). -/
structure DualPosBasis (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) where
  vec : Fin (Fintype.card (InfinitePlace F)) → F
  mem_dual : ∀ i, vec i ∈ FractionalIdeal.dual ℤ ℚ (M : FractionalIdeal (𝓞 F)⁰ F)
  totPos : ∀ i, NumberField.IsTotallyPositive (vec i)
  linIndep : LinearIndependent ℚ vec

lemma card_infinitePlace_eq_finrank :
    Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
  classical
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
  have hc0 : NumberField.InfinitePlace.nrComplexPlaces F = 0 :=
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero F
  have hr : NumberField.InfinitePlace.nrRealPlaces F = Fintype.card (InfinitePlace F) := by
    rw [NumberField.InfinitePlace.nrRealPlaces]
    exact Fintype.card_of_subtype _ fun w ↦ by simp [IsTotallyReal.isReal w]
  omega

namespace DualPosBasis

variable {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}

/-- Trace coordinates `ν ↦ (Tr_{F/ℚ}(ν · v_i))_i` relative to `B : DualPosBasis M`. -/
def coord (B : DualPosBasis M) (ν : F) : Fin (Fintype.card (InfinitePlace F)) → ℚ :=
  fun i ↦ Algebra.trace ℚ F (ν * B.vec i)

/-- Nonnegative integer multi-index `c_B(ν) ∈ ℕ^g` for `ν ∈ M ∩ C(B)^∨`. -/
def natCoord (B : DualPosBasis M) (ν : F) : Fin (Fintype.card (InfinitePlace F)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (B.coord ν i).num.toNat

/-- Embedding `FormalQSeries F M R → MvPowerSeries (Fin g) R` induced by `B : DualPosBasis M`. -/
def embedSeries (B : DualPosBasis M) {R : Type*} [CommRing R] (f : FormalQSeries F M R) :
    MvPowerSeries (Fin (Fintype.card (InfinitePlace F))) R :=
  open scoped Classical in fun α ↦
    if h : ∃ ν : PosSupport M, B.natCoord ν.1 = α then f.coeff h.choose else 0

/-- The `ℚ`-basis of `F` spanned by `B.vec`. -/
def basis (B : DualPosBasis M) :
    Module.Basis (Fin (Fintype.card (InfinitePlace F))) ℚ F :=
  Module.Basis.mk B.linIndep
    (B.linIndep.span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin, card_infinitePlace_eq_finrank])).ge

lemma basis_apply (B : DualPosBasis M) (i : Fin (Fintype.card (InfinitePlace F))) :
    B.basis i = B.vec i := by
  simp [DualPosBasis.basis]

omit [NumberField.IsTotallyReal F] in
lemma natCoord_eq_coord (B : DualPosBasis M) {ν : F} (hν : ν ∈ (M : FractionalIdeal (𝓞 F)⁰ F))
    (hnonneg : ∀ i, 0 ≤ B.coord ν i) (i : Fin (Fintype.card (InfinitePlace F))) :
    ((B.natCoord ν i : ℕ) : ℚ) = B.coord ν i := by
  obtain ⟨z, hz⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (Units.ne_zero M)).mp
    (B.mem_dual i) ν hν
  have hz' : B.coord ν i = (z : ℚ) := by
    simpa [DualPosBasis.coord, Algebra.traceForm_apply, mul_comm] using hz.symm
  have hz0 : 0 ≤ z := by exact_mod_cast (hz' ▸ hnonneg i)
  change ((B.coord ν i).num.toNat : ℚ) = B.coord ν i
  rw [hz', Rat.num_intCast, ← Int.cast_natCast, Int.toNat_of_nonneg hz0]

lemma eq_of_coord_eq (B : DualPosBasis M) {ν₁ ν₂ : F} (h : ∀ i, B.coord ν₁ i = B.coord ν₂ i) :
    ν₁ = ν₂ := by
  refine sub_eq_zero.mp <| (traceForm_nondegenerate ℚ F).1 (ν₁ - ν₂) fun y ↦ ?_
  rw [← B.basis.sum_repr y, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, B.basis_apply, Algebra.traceForm_apply, sub_mul, map_sub]
  have hi := h i; simp only [DualPosBasis.coord] at hi; rw [hi, sub_self, mul_zero]

lemma coord_nonneg_of_posSupport (B : DualPosBasis M) (ν : PosSupport M)
    (i : Fin (Fintype.card (InfinitePlace F))) : 0 ≤ B.coord ν.1 i := by
  rcases ν.2.2 with h0 | hpos
  · simp [DualPosBasis.coord, h0]
  · have hsum : ((B.coord ν.1 i : ℚ) : ℝ) = ∑ w : InfinitePlace F, realEmb w (ν.1 * B.vec i) := by
      exact_mod_cast trace_eq_sum_realEmb (ν.1 * B.vec i)
    exact_mod_cast hsum ▸ Finset.sum_nonneg fun w _ ↦
      (NumberField.isTotallyPositive_iff.mp (hpos.mul (B.totPos i)) w (IsTotallyReal.isReal w)).le

omit [NumberField.IsTotallyReal F] in
lemma natCoord_add_of_nonneg (B : DualPosBasis M) {ν₁ ν₂ : F}
    (h1 : ν₁ ∈ (M : FractionalIdeal (𝓞 F)⁰ F)) (h2 : ν₂ ∈ (M : FractionalIdeal (𝓞 F)⁰ F))
    (hc1 : ∀ i, 0 ≤ B.coord ν₁ i) (hc2 : ∀ i, 0 ≤ B.coord ν₂ i) :
    B.natCoord (ν₁ + ν₂) = B.natCoord ν₁ + B.natCoord ν₂ := by
  ext i; refine Nat.cast_injective (R := ℚ) ?_
  have hc12 : ∀ j, 0 ≤ B.coord (ν₁ + ν₂) j := fun j ↦ by
    simpa [DualPosBasis.coord, add_mul, map_add] using add_nonneg (hc1 j) (hc2 j)
  rw [Finsupp.coe_add, Pi.add_apply, Nat.cast_add,
    B.natCoord_eq_coord (Submodule.add_mem _ h1 h2) hc12 i,
    B.natCoord_eq_coord h1 hc1 i, B.natCoord_eq_coord h2 hc2 i]
  simp [DualPosBasis.coord, add_mul, map_add]

/-- Additive lift `ℕ^g →+ F` inverting `B.natCoord` via the trace-dual basis. -/
def liftCoord (B : DualPosBasis M) : (Fin (Fintype.card (InfinitePlace F)) →₀ ℕ) →+ F where
  toFun α := ((Algebra.traceForm ℚ F).toDual (traceForm_nondegenerate ℚ F)).symm
    (B.basis.constr ℚ fun i ↦ (α i : ℚ))
  map_zero' := by
    rw [← map_zero ((Algebra.traceForm ℚ F).toDual (traceForm_nondegenerate ℚ F)).symm]
    congr 1; exact B.basis.ext fun i ↦ by simp
  map_add' α β := by
    rw [← map_add]; congr 1; exact B.basis.ext fun i ↦ by simp [Nat.cast_add]

lemma coord_liftCoord (B : DualPosBasis M) (α : Fin (Fintype.card (InfinitePlace F)) →₀ ℕ)
    (i : Fin (Fintype.card (InfinitePlace F))) : B.coord (B.liftCoord α) i = (α i : ℚ) := by
  rw [DualPosBasis.coord, ← Algebra.traceForm_apply, ← B.basis_apply]
  exact (LinearMap.BilinForm.apply_toDual_symm_apply _ _).trans (B.basis.constr_basis _ _ i)

lemma liftCoord_natCoord (B : DualPosBasis M) {ν : F} (hν : ν ∈ (M : FractionalIdeal (𝓞 F)⁰ F))
    (hnn : ∀ i, 0 ≤ B.coord ν i) : B.liftCoord (B.natCoord ν) = ν :=
  B.eq_of_coord_eq fun i ↦ (B.coord_liftCoord _ i).trans (B.natCoord_eq_coord hν hnn i)

lemma natCoord_liftCoord (B : DualPosBasis M) (α : Fin (Fintype.card (InfinitePlace F)) →₀ ℕ) :
    B.natCoord (B.liftCoord α) = α :=
  Finsupp.ext fun i ↦ by change (B.coord (B.liftCoord α) i).num.toNat = α i; simp [B.coord_liftCoord]

lemma embedSeries_natCoord (B : DualPosBasis M) {R : Type*} [CommRing R]
    (f : FormalQSeries F M R) (ν : PosSupport M) :
    B.embedSeries f (B.natCoord ν.1) = f.coeff ν := by
  classical
  have h : ∃ μ : PosSupport M, B.natCoord μ.1 = B.natCoord ν.1 := ⟨ν, rfl⟩
  change (if h' : ∃ μ : PosSupport M, B.natCoord μ.1 = B.natCoord ν.1 then f.coeff h'.choose else 0) = _
  simp only [h, ↓reduceDIte]
  congr 1
  exact Subtype.ext <| B.eq_of_coord_eq fun i ↦ by
    rw [← B.natCoord_eq_coord h.choose.2.1 (B.coord_nonneg_of_posSupport _) i,
      ← B.natCoord_eq_coord ν.2.1 (B.coord_nonneg_of_posSupport _) i, h.choose_spec]

lemma embedSeries_of_not (B : DualPosBasis M) {R : Type*} [CommRing R] (f : FormalQSeries F M R)
    {α : Fin (Fintype.card (InfinitePlace F)) →₀ ℕ} (h : ¬ ∃ ν : PosSupport M, B.natCoord ν.1 = α) :
    B.embedSeries f α = 0 := by
  classical
  change (if h' : ∃ ν : PosSupport M, B.natCoord ν.1 = α then f.coeff h'.choose else 0) = 0
  simp only [h, ↓reduceDIte]

/-- The injective ring homomorphism `FormalQSeries F M R →+* MvPowerSeries (Fin g) R`. -/
def embedSeriesHom (B : DualPosBasis M) {R : Type*} [CommRing R] :
    FormalQSeries F M R →+* MvPowerSeries (Fin (Fintype.card (InfinitePlace F))) R where
  toFun := B.embedSeries
  map_zero' := by
    classical
    ext α; change (if h : _ then (0 : R) else 0) = 0; split_ifs <;> rfl
  map_one' := by
    classical
    ext α; rw [MvPowerSeries.coeff_one]; change B.embedSeries 1 α = if α = 0 then 1 else 0
    have h0 : B.natCoord (PosSupport.zero M).1 = 0 := by
      ext i; change (B.coord 0 i).num.toNat = 0; simp [DualPosBasis.coord]
    by_cases h : ∃ ν : PosSupport M, B.natCoord ν.1 = α
    · change (if h' : ∃ ν : PosSupport M, B.natCoord ν.1 = α then (1 : FormalQSeries F M R).coeff h'.choose else 0) = if α = 0 then 1 else 0
      simp only [h, ↓reduceDIte]
      change (if h.choose = PosSupport.zero M then (1 : R) else 0) = if α = 0 then 1 else 0
      have heq : h.choose = PosSupport.zero M ↔ α = 0 :=
        ⟨fun hc ↦ by rw [← h.choose_spec, hc, h0], fun ha ↦ Subtype.ext <| B.eq_of_coord_eq fun i ↦ by
          rw [← B.natCoord_eq_coord h.choose.2.1 (B.coord_nonneg_of_posSupport _) i,
            ← B.natCoord_eq_coord (PosSupport.zero M).2.1 (B.coord_nonneg_of_posSupport _) i,
            h.choose_spec, ha, h0]⟩
      simp [heq]
    · rw [B.embedSeries_of_not _ h]
      have ha : α ≠ 0 := fun ha ↦ h ⟨PosSupport.zero M, h0.trans ha.symm⟩
      simp [ha]
  map_add' f g := by
    classical
    ext α; change B.embedSeries (f + g) α = B.embedSeries f α + B.embedSeries g α
    dsimp only [DualPosBasis.embedSeries]; split_ifs with h
    · rfl
    · simp
  map_mul' f g := by
    classical
    ext α; rw [MvPowerSeries.coeff_mul]
    change B.embedSeries (f * g) α = ∑ p ∈ Finset.antidiagonal α, B.embedSeries f p.1 * B.embedSeries g p.2
    by_cases h : ∃ ν : PosSupport M, B.natCoord ν.1 = α
    · let ν := h.choose
      rw [← h.choose_spec, B.embedSeries_natCoord]
      change ∑ p ∈ posPairs M ν, f.coeff p.1 * g.coeff p.2 =
        ∑ p ∈ Finset.antidiagonal (B.natCoord ν.1), B.embedSeries f p.1 * B.embedSeries g p.2
      let ι : PosSupport M × PosSupport M → _ := fun q ↦ (B.natCoord q.1.1, B.natCoord q.2.1)
      let T := (posPairs M ν).image ι
      have hT_sub : T ⊆ Finset.antidiagonal (B.natCoord ν.1) := by
        rintro _ hm; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
        rw [Finset.mem_antidiagonal, ← B.natCoord_add_of_nonneg q.1.2.1 q.2.2.1
          (B.coord_nonneg_of_posSupport _) (B.coord_nonneg_of_posSupport _), FormalQSeries.mem_posPairs.mp hq]
      have hzero : ∀ p ∈ Finset.antidiagonal (B.natCoord ν.1), p ∉ T →
          B.embedSeries f p.1 * B.embedSeries g p.2 = 0 := by
        intro p hp hpT; by_contra hne
        obtain ⟨a, ha⟩ : ∃ a : PosSupport M, B.natCoord a.1 = p.1 := by
          by_contra hn; exact hne (by rw [B.embedSeries_of_not f hn, zero_mul])
        obtain ⟨b, hb⟩ : ∃ b : PosSupport M, B.natCoord b.1 = p.2 := by
          by_contra hn; exact hne (by rw [B.embedSeries_of_not g hn, mul_zero])
        have hsum : B.natCoord (a.1 + b.1) = B.natCoord ν.1 := by
          rw [B.natCoord_add_of_nonneg a.2.1 b.2.1 (B.coord_nonneg_of_posSupport _)
            (B.coord_nonneg_of_posSupport _), ha, hb, Finset.mem_antidiagonal.mp hp]
        have hab : a.1 + b.1 = ν.1 := B.eq_of_coord_eq fun i ↦ by
          rw [← B.natCoord_eq_coord (Submodule.add_mem _ a.2.1 b.2.1)
            (fun j ↦ B.coord_nonneg_of_posSupport (PosSupport.add a b) j) i,
            ← B.natCoord_eq_coord ν.2.1 (B.coord_nonneg_of_posSupport _) i, hsum]
        exact hpT (Finset.mem_image.mpr ⟨(a, b), FormalQSeries.mem_posPairs.mpr hab, by simp [ι, ha, hb]⟩)
      rw [← Finset.sum_subset hT_sub hzero, Finset.sum_image]
      · exact Finset.sum_congr rfl fun q _ ↦ by dsimp [ι]; rw [B.embedSeries_natCoord, B.embedSeries_natCoord]
      · intro q₁ _ q₂ _ hq
        obtain ⟨hq1, hq2⟩ := Prod.mk.inj hq
        have h1 : q₁.1.1 = q₂.1.1 := B.eq_of_coord_eq fun i ↦ by
          rw [← B.natCoord_eq_coord q₁.1.2.1 (B.coord_nonneg_of_posSupport _) i,
            ← B.natCoord_eq_coord q₂.1.2.1 (B.coord_nonneg_of_posSupport _) i, hq1]
        have h2 : q₁.2.1 = q₂.2.1 := B.eq_of_coord_eq fun i ↦ by
          rw [← B.natCoord_eq_coord q₁.2.2.1 (B.coord_nonneg_of_posSupport _) i,
            ← B.natCoord_eq_coord q₂.2.2.1 (B.coord_nonneg_of_posSupport _) i, hq2]
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · rw [B.embedSeries_of_not _ h]; symm
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      by_cases h1 : ∃ a : PosSupport M, B.natCoord a.1 = p.1
      · by_cases h2 : ∃ b : PosSupport M, B.natCoord b.1 = p.2
        · obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
          exact False.elim <| h ⟨PosSupport.add a b, by
            change B.natCoord (a.1 + b.1) = α
            rw [B.natCoord_add_of_nonneg a.2.1 b.2.1 (B.coord_nonneg_of_posSupport _)
              (B.coord_nonneg_of_posSupport _), ha, hb, Finset.mem_antidiagonal.mp hp]⟩
        · rw [B.embedSeries_of_not g h2, mul_zero]
      · rw [B.embedSeries_of_not f h1, zero_mul]

lemma embedSeriesHom_injective (B : DualPosBasis M) {R : Type*} [CommRing R] :
    Function.Injective (B.embedSeriesHom (R := R)) := by
  intro f g hfg; ext ν
  have h := congrArg (fun s : MvPowerSeries _ R ↦ s (B.natCoord ν.1)) hfg
  simpa [DualPosBasis.embedSeriesHom, B.embedSeries_natCoord] using h

end DualPosBasis

/-- On `M ∩ C(B)^∨`, the nonnegative trace multi-index `B.natCoord` is injective and matches
`B.coord` as integer coordinates. -/
theorem dualPosBasis_natCoord_spec {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (B : DualPosBasis M) :
    (∀ ν ∈ (M : FractionalIdeal (𝓞 F)⁰ F), (∀ i, 0 ≤ B.coord ν i) →
      ∀ i, ((B.natCoord ν i : ℕ) : ℚ) = B.coord ν i) ∧
    (∀ ν₁ ∈ (M : FractionalIdeal (𝓞 F)⁰ F), ∀ ν₂ ∈ (M : FractionalIdeal (𝓞 F)⁰ F),
      (∀ i, 0 ≤ B.coord ν₁ i) → (∀ i, 0 ≤ B.coord ν₂ i) →
      B.natCoord ν₁ = B.natCoord ν₂ → ν₁ = ν₂) :=
  ⟨fun _ hν hnn i ↦ B.natCoord_eq_coord hν hnn i, fun _ h1 _ h2 hc1 hc2 heq ↦
    B.eq_of_coord_eq fun i ↦ by rw [← B.natCoord_eq_coord h1 hc1 i, ← B.natCoord_eq_coord h2 hc2 i, heq]⟩

end Lib.HilbertModularForms.Geometry.Compactification
