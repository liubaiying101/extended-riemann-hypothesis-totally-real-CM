module

public import Lib.General.Geometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Degenerate Theta-Support Locus and Finite Cusp Character Patterns

Defines on `ProjSpace T ⨯ S`:
- the coordinate support `thetaCoordSupport x : Set T` of a point `x : ProjSpace T ⨯ S`;
- the closed proper-coset locus `properCosetClosed S H a` and their finite union
  `rmDegenerateThetaLocus S T`;
- the combinatorial exclusion lemma showing `S + S ≠ univ` whenever `S` lies in a proper coset;
- the concrete finite set of complex cusp character patterns `RMCuspCharPattern T` (`χ · 1_{a + H}`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open New New.ProjSpace
open scoped Pointwise

namespace Lib.HilbertModularForms.Geometry.Engine

/-- Set of coordinate indices `k : T` for which `x : (ProjSpace T ⨯ S : Scheme.{0})` lies in the
standard chart `D₊(X_k)` of `ProjSpace T`. -/
def thetaCoordSupport {S : Scheme.{0}} {T : Type}
    (x : (ProjSpace T ⨯ S : Scheme.{0})) : Set T :=
  {k : T | (prod.fst : ProjSpace T ⨯ S ⟶ ProjSpace T) x ∈ (ProjSpace.hyperplaneBundle T).opens k}

/-- Closed subset of `ProjSpace T ⨯ S` where all coordinates outside the coset `a + H` vanish. -/
def properCosetClosed (S : Scheme.{0}) {T : Type} [AddCommGroup T]
    (H : AddSubgroup T) (a : T) : Set (ProjSpace T ⨯ S : Scheme.{0}) :=
  ⋂ k ∈ (a +ᵥ (H : Set T))ᶜ,
    ((prod.fst : ProjSpace T ⨯ S ⟶ ProjSpace T) ⁻¹'
      ((ProjSpace.hyperplaneBundle T).opens k : Set (ProjSpace T)))ᶜ

/-- Union over all proper subgroups `H < T` and coset representatives `a : T` of
`properCosetClosed S H a`. -/
def rmDegenerateThetaLocus (S : Scheme.{0}) (T : Type) [AddCommGroup T] [Fintype T] :
    Set (ProjSpace T ⨯ S : Scheme.{0}) :=
  ⋃ (H : AddSubgroup T) (_ : H ≠ ⊤) (a : T), properCosetClosed S H a

theorem mem_properCosetClosed_iff {S : Scheme.{0}} {T : Type} [AddCommGroup T]
    {H : AddSubgroup T} {a : T} {x : (ProjSpace T ⨯ S : Scheme.{0})} :
    x ∈ properCosetClosed S H a ↔ thetaCoordSupport x ⊆ a +ᵥ (H : Set T) := by
  simp only [properCosetClosed, thetaCoordSupport, Set.mem_iInter, Set.mem_compl_iff,
    Set.mem_preimage, Set.subset_def, Set.mem_ofPred_eq]
  exact ⟨fun h k hmem ↦ by_contra fun hna ↦ h k hna hmem, fun h k hna hmem ↦ hna (h k hmem)⟩

theorem isClosed_properCosetClosed (S : Scheme.{0}) {T : Type} [AddCommGroup T]
    (H : AddSubgroup T) (a : T) :
    IsClosed (properCosetClosed S H a) := by
  refine isClosed_biInter fun k _ ↦ ?_
  exact (((ProjSpace.hyperplaneBundle T).opens k).isOpen.preimage
    (prod.fst : ProjSpace T ⨯ S ⟶ ProjSpace T).continuous).isClosed_compl

theorem isClosed_rmDegenerateThetaLocus (S : Scheme.{0}) (T : Type)
    [AddCommGroup T] [Fintype T] :
    IsClosed (rmDegenerateThetaLocus S T) := by
  have : Finite (AddSubgroup T) :=
    Finite.of_injective (SetLike.coe : AddSubgroup T → Set T) SetLike.coe_injective
  refine isClosed_iUnion_of_finite fun H ↦ isClosed_iUnion_of_finite fun _ ↦ ?_
  exact isClosed_iUnion_of_finite fun a ↦ isClosed_properCosetClosed S H a

/-- A subset of a proper coset `a + H` cannot have sumset equal to all of `T`. -/
theorem exists_not_mem_add_of_subset_properCoset {T : Type} [AddCommGroup T]
    {H : AddSubgroup T} (hH : H ≠ ⊤) (a : T) {U : Set T} (hU : U ⊆ a +ᵥ (H : Set T)) :
    ∃ s : T, ∀ o ∈ U, s - o ∉ U := by
  obtain ⟨t, ht⟩ : ∃ t : T, t ∉ H := by
    by_contra! hall
    exact hH (top_unique fun x _ ↦ hall x)
  refine ⟨a + a + t, fun o ho hso ↦ ht ?_⟩
  obtain ⟨h₁, hh₁, rfl⟩ := Set.mem_vadd_set.mp (hU ho)
  obtain ⟨h₂, hh₂, hh₂_eq⟩ := Set.mem_vadd_set.mp (hU hso)
  have hsum : t = h₁ + h₂ := by
    have := congr_arg (· + (a + h₁)) hh₂_eq
    simp only [vadd_eq_add, sub_add_cancel] at this
    have hcomm : a + a + t = a + a + (h₁ + h₂) := by
      calc a + a + t = a + h₂ + (a + h₁) := this.symm
        _ = a + a + (h₁ + h₂) := by abel
    exact add_left_cancel hcomm
  simpa [hsum] using H.add_mem hh₁ hh₂

/-- A complex cusp character pattern supported on a proper coset `a + H` of `T`, with cocycle
factors `ζ h₁ h₂` of order dividing `2 * |T|`. -/
structure RMCuspCharPattern (T : Type) [AddCommGroup T] [Fintype T] : Type where
  H : AddSubgroup T
  hH : H ≠ ⊤
  a : T
  val : H → ℂˣ
  val_zero : val 0 = 1
  ζ : H → H → ℂˣ
  ζ_pow : ∀ h₁ h₂ : H, ζ h₁ h₂ ^ (2 * Fintype.card T) = 1
  val_mul : ∀ h₁ h₂ : H, val h₁ * val h₂ = ζ h₁ h₂ * val (h₁ + h₂)

/-- The complex projective coordinate vector attached to a cusp character pattern. -/
def RMCuspCharPattern.vec {T : Type} [AddCommGroup T] [Fintype T]
    (c : RMCuspCharPattern T) : T → ℂ :=
  open Classical in
  fun k ↦ if hk : k - c.a ∈ c.H then (c.val ⟨k - c.a, hk⟩ : ℂ) else 0

theorem RMCuspCharPattern.vec_a {T : Type} [AddCommGroup T] [Fintype T]
    (c : RMCuspCharPattern T) :
    c.vec c.a = 1 := by
  simp only [RMCuspCharPattern.vec, sub_self, c.H.zero_mem, ↓reduceDIte]
  rw [show (⟨0, c.H.zero_mem⟩ : c.H) = 0 from rfl, c.val_zero, Units.val_one]

theorem RMCuspCharPattern.vec_eq_zero_of_notMem {T : Type} [AddCommGroup T] [Fintype T]
    (c : RMCuspCharPattern T) {k : T} (hk : k ∉ c.a +ᵥ (c.H : Set T)) :
    c.vec k = 0 := by
  have hnot : k - c.a ∉ c.H := by
    intro hmem
    exact hk ⟨k - c.a, hmem, add_sub_cancel c.a k⟩
  simp [RMCuspCharPattern.vec, hnot]

theorem RMCuspCharPattern.vec_mul_eq {T : Type} [AddCommGroup T] [Fintype T]
    (c : RMCuspCharPattern T) (h₁ h₂ : c.H) :
    (c.vec (c.a + h₁.1) * c.vec (c.a + h₂.1)) ^ (2 * Fintype.card T) =
      (c.vec c.a * c.vec (c.a + (h₁.1 + h₂.1))) ^ (2 * Fintype.card T) := by
  rw [c.vec_a, one_mul]
  have hh₁ : c.a + h₁.1 - c.a ∈ c.H := by simp [h₁.2]
  have hh₂ : c.a + h₂.1 - c.a ∈ c.H := by simp [h₂.2]
  have hh₁₂ : c.a + (h₁.1 + h₂.1) - c.a ∈ c.H := by simp [c.H.add_mem h₁.2 h₂.2]
  simp only [RMCuspCharPattern.vec, hh₁, hh₂, hh₁₂, ↓reduceDIte]
  have h1 : (⟨c.a + h₁.1 - c.a, hh₁⟩ : c.H) = h₁ := by ext; simp
  have h2 : (⟨c.a + h₂.1 - c.a, hh₂⟩ : c.H) = h₂ := by ext; simp
  have h12 : (⟨c.a + (h₁.1 + h₂.1) - c.a, hh₁₂⟩ : c.H) = h₁ + h₂ := by ext; simp
  rw [h1, h2, h12, ← Units.val_mul, c.val_mul h₁ h₂, Units.val_mul, mul_pow,
    ← Units.val_pow_eq_pow_val, c.ζ_pow h₁ h₂, Units.val_one, one_mul]

private lemma finite_units_pow_eq_one {N : ℕ} (hN : 0 < N) :
    Finite {z : ℂˣ // z ^ N = 1} := by
  classical
  have hne : (Polynomial.X ^ N - 1 : Polynomial ℂ) ≠ 0 := by
    intro h0
    have := congr_arg (Polynomial.eval 0) h0
    simp [hN.ne'] at this
  refine Finite.of_injective
    (fun z : {z : ℂˣ // z ^ N = 1} ↦
      (⟨(z.1 : ℂ), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (by
        have hz : (z.1 : ℂ) ^ N = 1 := by
          rw [← Units.val_pow_eq_pow_val, z.2, Units.val_one]
        simp [Polynomial.IsRoot, hz]))⟩ :
        (Polynomial.X ^ N - 1 : Polynomial ℂ).roots.toFinset)) ?_
  intro z₁ z₂ h
  ext1
  exact Units.ext (congr_arg Subtype.val h)

theorem RMCuspCharPattern.val_pow_eq_one {T : Type} [AddCommGroup T] [Fintype T]
    (c : RMCuspCharPattern T) (h : c.H) :
    c.val h ^ (2 * Fintype.card T * Fintype.card T) = 1 := by
  have h_ind : ∀ k : ℕ, (c.val h ^ (2 * Fintype.card T)) ^ k =
      c.val (k • h) ^ (2 * Fintype.card T) := by
    intro k
    induction k with
    | zero => simp [c.val_zero]
    | succ k ih =>
      rw [pow_succ, ih, ← mul_pow, c.val_mul, mul_pow, c.ζ_pow, one_mul, succ_nsmul]
  rw [pow_mul, h_ind (Fintype.card T)]
  have hzero : Fintype.card T • h = 0 := by
    ext
    simp [card_nsmul_eq_zero]
  rw [hzero, c.val_zero, one_pow]

theorem finite_rmCuspCharPattern (T : Type) [AddCommGroup T] [Fintype T] :
    Finite (RMCuspCharPattern T) := by
  classical
  have : Finite (AddSubgroup T) :=
    Finite.of_injective (SetLike.coe : AddSubgroup T → Set T) SetLike.coe_injective
  have : Finite {z : ℂˣ // z ^ (2 * Fintype.card T) = 1} :=
    finite_units_pow_eq_one (mul_pos two_pos Fintype.card_pos)
  have : Finite {z : ℂˣ // z ^ (2 * Fintype.card T * Fintype.card T) = 1} :=
    finite_units_pow_eq_one (mul_pos (mul_pos two_pos Fintype.card_pos) Fintype.card_pos)
  let emb : RMCuspCharPattern T →
      Σ H : AddSubgroup T,
        T × (H → {z : ℂˣ // z ^ (2 * Fintype.card T * Fintype.card T) = 1}) ×
          (H → H → {z : ℂˣ // z ^ (2 * Fintype.card T) = 1}) :=
    fun c ↦ ⟨c.H, c.a, fun h ↦ ⟨c.val h, c.val_pow_eq_one h⟩,
      fun h₁ h₂ ↦ ⟨c.ζ h₁ h₂, c.ζ_pow h₁ h₂⟩⟩
  refine Finite.of_injective emb ?_
  rintro ⟨H₁, hH₁, a₁, val₁, val0₁, ζ₁, ζp₁, vm₁⟩ ⟨H₂, hH₂, a₂, val₂, val0₂, ζ₂, ζp₂, vm₂⟩ h
  dsimp [emb] at h
  obtain ⟨rfl, hrest⟩ := Sigma.ext_iff.mp h
  rw [heq_eq_eq, Prod.ext_iff] at hrest
  obtain ⟨rfl, hrest'⟩ := hrest
  rw [Prod.ext_iff] at hrest'
  obtain ⟨hval, hζ⟩ := hrest'
  have hval_eq : val₁ = val₂ := funext fun x ↦ Subtype.ext_iff.mp (congr_fun hval x)
  have hζ_eq : ζ₁ = ζ₂ := funext fun x ↦ funext fun y ↦
    Subtype.ext_iff.mp (congr_fun (congr_fun hζ x) y)
  subst hval_eq hζ_eq
  rfl

end Lib.HilbertModularForms.Geometry.Engine
