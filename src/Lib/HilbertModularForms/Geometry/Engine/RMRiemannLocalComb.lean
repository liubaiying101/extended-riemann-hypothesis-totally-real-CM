module

public import Lib.HilbertModularForms.Geometry.Engine.RMFamilyMaps
public import Lib.HilbertModularForms.Geometry.Engine.RMPadding
public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap
import Lib.HilbertModularForms.Geometry.Engine.RMRiemannExact
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Regular RM Riemann Coefficients and Local Combinations on `A ⊗ A`

CM-free counterpart of `New.Variety.exists_isRegularOn_riemann_coefficient` using the exact
`τ`-independent constant of `rmLevelRiemann_relation_exact`, plus the induced
`IsLocalCombination` property for doubled RM Riemann tuples on `A ⊗ A`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.PointFn New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem exists_isRegularOn_rmRiemann_coeff_exact (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    [Fintype (RMLevelIndex P e (r * r * n))]
    {S : Scheme.{0}} {L K κ : Type} [Fintype K] {ι : RMLevelIndex P e (r * r * n) → L}
    {c : L → LineBundle S (RMLevelIndex P e (r * r * n))}
    {R : CommRingCat.{0}} (π : S ⟶ Spec R)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : R))
    (hc : ∀ ω : L, (c ω).IsLinearSystem)
    {η : κ → (Spec (.of ℂ) ⟶ S)} {τ : κ → HilbertHalfSpace F}
    (hx0 : ∀ i : κ, (c (ι 0)).IsHomogeneousCoords (η i)
      (fun s ↦ rmLevelThetaCoord P e n r (τ i) s 0))
    (h_index : ∀ (t : S) (s : RMLevelIndex P e (r * r * n)),
      ∃ o : RMLevelIndex P e (r * r * n),
        RMIsNonvanishingIndex ι c t o ∧ RMIsNonvanishingIndex ι c t (-o) ∧
          RMIsNonvanishingIndex ι c t (s - o))
    {p q : Bool ⊕ K → 𝓞 F × 𝓞 F} (hp : IsRMRiemannTuple r p) (hq : IsRMRiemannTuple r q)
    (hq_inl : ∀ b : Bool, q (.inl b) = (1, 0))
    (μ : (Bool ⊕ K) ⊕ (Bool ⊕ K) → RMLevelIndex P e (r * r * n)) (t : S) :
    ∃ U : S.Opens, t ∈ U ∧
      ∃ (μ' : RMLevelIndex P e (r * r * n) → (Bool ⊕ K) ⊕ (Bool ⊕ K) →
          RMLevelIndex P e (r * r * n)) (rfn : PointFn S),
        IsRegularOn rfn U ∧
        ∀ (i : κ) (y z : RMComplexSpace F), LandsIn (η i) U →
          rfn (.of ℂ) (η i) *
              ∑ s : RMLevelIndex P e (r * r * n),
                rmLevelThetaProduct P e n r (τ i) (rmDoubledCoeffs q p) (μ' s) y z =
            rmLevelThetaProduct P e n r (τ i) (rmDoubledCoeffs p q) μ y z := by
  let k : RMLevelIndex P e (r * r * n) :=
    ∑ l : Bool ⊕ K, rmLevelIndexSmul P e (r * r * n) (p l).1 (μ (.inr l)) -
      ∑ l : K, rmLevelIndexSmul P e (r * r * n) (q (.inr l)).1 (μ (.inl (.inr l)))
  obtain ⟨o, ho, -, ho_sub⟩ := h_index t k
  let ν : Bool ⊕ K → RMLevelIndex P e (r * r * n) :=
    Sum.elim (fun b ↦ cond b (k - o) o) (μ ∘ .inl ∘ .inr)
  let μ' (s : RMLevelIndex P e (r * r * n)) :
      (Bool ⊕ K) ⊕ (Bool ⊕ K) → RMLevelIndex P e (r * r * n) :=
    Sum.elim (fun l ↦ μ (.inr l) - rmLevelIndexSmul P e (r * r * n) (p l).1 s)
      (fun l ↦ ν l + rmLevelIndexSmul P e (r * r * n) (q l).1 s)
  let coeffN : ℕ := (r * n) ^ Module.finrank ℚ F * polDegree P e
  have hT_card : IsUnit (Fintype.card (RMLevelIndex P e (r * r * n)) : R) := by
    rwa [← Nat.card_eq_fintype_card]
  let τs : Γ(S, ⊤) :=
    (coeffN : Γ(S, ⊤)) * ↑(hT_card.map ((Scheme.ΓSpecIso R).inv ≫ π.appTop).hom).unit⁻¹
  let U : S.Opens := (c (ι 0)).opens o ⊓ (c (ι 0)).opens (k - o)
  let rfn : PointFn S :=
    ofSection τs * (c (ι 0)).transition o (μ (.inl (.inl true))) *
      (c (ι 0)).transition (k - o) (μ (.inl (.inl false)))
  have hrfn : IsRegularOn rfn U :=
    (((isRegularOn_ofSection τs).mul
      ((hc (ι 0)).isRegularOn_transition o (μ (.inl (.inl true))))).mul
      ((hc (ι 0)).isRegularOn_transition (k - o) (μ (.inl (.inl false))))).mono
      (le_inf (le_inf le_top inf_le_left) inf_le_right)
  have ht_mem : t ∈ U := ⟨ho 0 o (zero_add o), ho_sub 0 (k - o) (zero_add _)⟩
  refine ⟨U, ht_mem, μ', rfn, hrfn, fun i y z hi ↦ ?_⟩
  obtain ⟨hi1, hi2⟩ := landsIn_inf.1 hi
  have ho_u : IsUnit (rmLevelThetaCoord P e n r (τ i) o 0) :=
    ((hx0 i).landsIn_iff_isUnit o).1 hi1
  have hsub_u : IsUnit (rmLevelThetaCoord P e n r (τ i) (k - o) 0) :=
    ((hx0 i).landsIn_iff_isUnit (k - o)).1 hi2
  have hT_u : IsUnit (Fintype.card (RMLevelIndex P e (r * r * n)) : ℂ) := by
    have hcard := (hT_card.map ((Scheme.ΓSpecIso R).inv ≫ π.appTop).hom).map
      (evalSection (η i) landsIn_top).hom
    simpa only [map_natCast] using hcard
  have h_tau : (Fintype.card (RMLevelIndex P e (r * r * n)) : ℂ) *
      ofSection τs (.of ℂ) (η i) = (coeffN : ℂ) := by
    rw [ofSection_eq landsIn_top, map_mul, map_natCast, mul_left_comm]
    have hinv : (Fintype.card (RMLevelIndex P e (r * r * n)) : ℂ) *
        (evalSection (η i) landsIn_top)
          ↑(hT_card.map ((Scheme.ΓSpecIso R).inv ≫ π.appTop).hom).unit⁻¹ = 1 := by
      rw [← map_natCast (evalSection (η i) landsIn_top).hom,
        ← map_natCast ((Scheme.ΓSpecIso R).inv ≫ π.appTop).hom, ← map_mul,
        (hT_card.map ((Scheme.ΓSpecIso R).inv ≫ π.appTop).hom).mul_val_inv, map_one]
    rw [hinv, mul_one]
  have h1 := (hx0 i).transition_mul_eq ho_u (μ (.inl (.inl true)))
  have h2 := (hx0 i).transition_mul_eq hsub_u (μ (.inl (.inl false)))
  have hsum : ∑ l : Bool ⊕ K, rmLevelIndexSmul P e (r * r * n) (p l).1 (μ (.inr l)) =
      ∑ l : Bool ⊕ K, rmLevelIndexSmul P e (r * r * n) (q l).1 (ν l) := by
    simp [ν, hq_inl, rmLevelIndexSmul_one, k]
  have h_riemann := rmLevelRiemann_relation_exact P he hn hr (τ i) hp hq hsum y z
  have hrm0 : ∀ u : RMComplexSpace F, rmIntAction (0 : 𝓞 F) u = 0 := fun u ↦ by
    ext w; simp [rmIntAction]
  have h_prod_pq :
      rmLevelThetaProduct P e n r (τ i) (rmDoubledCoeffs p q) μ y z *
          (rmLevelThetaCoord P e n r (τ i) o 0 * rmLevelThetaCoord P e n r (τ i) (k - o) 0) =
        (rmLevelThetaCoord P e n r (τ i) (μ (.inl (.inl true))) 0 *
            rmLevelThetaCoord P e n r (τ i) (μ (.inl (.inl false))) 0) *
          (rmLevelThetaProduct P e n r (τ i) q ν y 0 *
            rmLevelThetaProduct P e n r (τ i) p (μ ∘ .inr) y z) := by
    simp only [rmLevelThetaProduct, rmDoubledCoeffs, Fintype.prod_sum_type, Fintype.prod_bool,
      Sum.elim_inl, Sum.elim_inr, ν, hq_inl, hrm0, map_zero, zero_add, Bool.cond_true,
      Bool.cond_false, Function.comp_apply]
    ring
  have h_prod_qp (s : RMLevelIndex P e (r * r * n)) :
      rmLevelThetaProduct P e n r (τ i) (rmDoubledCoeffs q p) (μ' s) y z =
        rmLevelThetaProduct P e n r (τ i) p
            (fun l ↦ μ (.inr l) - rmLevelIndexSmul P e (r * r * n) (p l).1 s) y 0 *
          rmLevelThetaProduct P e n r (τ i) q
            (fun l ↦ ν l + rmLevelIndexSmul P e (r * r * n) (q l).1 s) y z := by
    simp only [rmLevelThetaProduct, rmDoubledCoeffs, μ', Fintype.prod_sum_type, Sum.elim_inl,
      Sum.elim_inr, hrm0, map_zero, zero_add]
  have h_nz : (Fintype.card (RMLevelIndex P e (r * r * n)) : ℂ) *
      (rmLevelThetaCoord P e n r (τ i) o 0 * rmLevelThetaCoord P e n r (τ i) (k - o) 0) ≠ 0 :=
    mul_ne_zero hT_u.ne_zero (mul_ne_zero ho_u.ne_zero hsub_u.ne_zero)
  apply mul_left_cancel₀ h_nz
  calc
    (Fintype.card (RMLevelIndex P e (r * r * n)) : ℂ) *
        (rmLevelThetaCoord P e n r (τ i) o 0 * rmLevelThetaCoord P e n r (τ i) (k - o) 0) *
        (rfn (.of ℂ) (η i) *
          ∑ s : RMLevelIndex P e (r * r * n),
            rmLevelThetaProduct P e n r (τ i) (rmDoubledCoeffs q p) (μ' s) y z)
      = ((Fintype.card (RMLevelIndex P e (r * r * n)) : ℂ) * ofSection τs (.of ℂ) (η i)) *
          ((c (ι 0)).transition o (μ (.inl (.inl true))) (.of ℂ) (η i) *
              rmLevelThetaCoord P e n r (τ i) o 0 *
            ((c (ι 0)).transition (k - o) (μ (.inl (.inl false))) (.of ℂ) (η i) *
              rmLevelThetaCoord P e n r (τ i) (k - o) 0)) *
          ∑ s : RMLevelIndex P e (r * r * n),
            rmLevelThetaProduct P e n r (τ i) (rmDoubledCoeffs q p) (μ' s) y z := by
        dsimp only [rfn, Pi.mul_apply]
        ring
    _ = (coeffN : ℂ) *
          (rmLevelThetaCoord P e n r (τ i) (μ (.inl (.inl true))) 0 *
            rmLevelThetaCoord P e n r (τ i) (μ (.inl (.inl false))) 0) *
          ∑ s : RMLevelIndex P e (r * r * n),
            rmLevelThetaProduct P e n r (τ i) p
                (fun l ↦ μ (.inr l) - rmLevelIndexSmul P e (r * r * n) (p l).1 s) y 0 *
              rmLevelThetaProduct P e n r (τ i) q
                (fun l ↦ ν l + rmLevelIndexSmul P e (r * r * n) (q l).1 s) y z := by
        simp_rw [h_tau, h1, h2, h_prod_qp]
    _ = (rmLevelThetaCoord P e n r (τ i) (μ (.inl (.inl true))) 0 *
          rmLevelThetaCoord P e n r (τ i) (μ (.inl (.inl false))) 0) *
          ((((r * n) ^ Module.finrank ℚ F * polDegree P e : ℕ) : ℂ) *
            ∑ s : RMLevelIndex P e (r * r * n),
              rmLevelThetaProduct P e n r (τ i) p
                  (fun l ↦ μ (.inr l) - rmLevelIndexSmul P e (r * r * n) (p l).1 s) y 0 *
                rmLevelThetaProduct P e n r (τ i) q
                  (fun l ↦ ν l + rmLevelIndexSmul P e (r * r * n) (q l).1 s) y z) := by
        dsimp only [coeffN]
        ring
    _ = (rmLevelThetaCoord P e n r (τ i) (μ (.inl (.inl true))) 0 *
          rmLevelThetaCoord P e n r (τ i) (μ (.inl (.inl false))) 0) *
          ((Fintype.card (RMLevelIndex P e (r * r * n)) : ℂ) *
            rmLevelThetaProduct P e n r (τ i) q ν y 0 *
            rmLevelThetaProduct P e n r (τ i) p (μ ∘ .inr) y z) := by
        rw [← h_riemann]
        rfl
    _ = (Fintype.card (RMLevelIndex P e (r * r * n)) : ℂ) *
        (rmLevelThetaCoord P e n r (τ i) o 0 * rmLevelThetaCoord P e n r (τ i) (k - o) 0) *
        rmLevelThetaProduct P e n r (τ i) (rmDoubledCoeffs p q) μ y z := by
        have h_swap :
            rmLevelThetaCoord P e n r (τ i) (μ (.inl (.inl true))) 0 *
                rmLevelThetaCoord P e n r (τ i) (μ (.inl (.inl false))) 0 *
              ((Fintype.card (RMLevelIndex P e (r * r * n)) : ℂ) *
                rmLevelThetaProduct P e n r (τ i) q ν y 0 *
                rmLevelThetaProduct P e n r (τ i) p (μ ∘ .inr) y z) =
            (Fintype.card (RMLevelIndex P e (r * r * n)) : ℂ) *
              (rmLevelThetaCoord P e n r (τ i) (μ (.inl (.inl true))) 0 *
                  rmLevelThetaCoord P e n r (τ i) (μ (.inl (.inl false))) 0 *
                (rmLevelThetaProduct P e n r (τ i) q ν y 0 *
                  rmLevelThetaProduct P e n r (τ i) p (μ ∘ .inr) y z)) := by ring
        rw [h_swap, ← h_prod_pq]
        ring

theorem isLocalCombination_rmRiemann (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    [Fintype (RMLevelIndex P e (r * r * n))]
    {S : Scheme.{0}} {L K κ : Type} [Fintype K] {ι : RMLevelIndex P e (r * r * n) → L}
    {c : L → LineBundle S (RMLevelIndex P e (r * r * n))}
    {R : CommRingCat.{0}} (π : S ⟶ Spec R)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : R))
    (hc : ∀ ω : L, (c ω).IsLinearSystem)
    {η : κ → (Spec (.of ℂ) ⟶ S)} {τ : κ → HilbertHalfSpace F}
    (hx0 : ∀ i : κ, (c (ι 0)).IsHomogeneousCoords (η i)
      (fun s ↦ rmLevelThetaCoord P e n r (τ i) s 0))
    (h_index : ∀ (t : S) (s : RMLevelIndex P e (r * r * n)),
      ∃ o : RMLevelIndex P e (r * r * n),
        RMIsNonvanishingIndex ι c t o ∧ RMIsNonvanishingIndex ι c t (-o) ∧
          RMIsNonvanishingIndex ι c t (s - o))
    {A : Over S} {eA : ∀ i : κ, RMComplexSpace F → (Over.mk (η i) ⟶ A)}
    {p q : Bool ⊕ K → 𝓞 F × 𝓞 F} (hp : IsRMRiemannTuple r p) (hq : IsRMRiemannTuple r q)
    (hq_inl : ∀ b : Bool, q (.inl b) = (1, 0)) :
    IsLocalCombination (RMLevelIndex P e (r * r * n))
      (fun s : (κ × RMComplexSpace F) × RMComplexSpace F ↦
        (lift (eA s.1.1 s.2) (eA s.1.1 s.1.2)).left)
      (fun s μ ↦ rmLevelThetaProduct P e n r (τ s.1.1) (rmDoubledCoeffs p q) μ s.1.2 s.2)
      (fun s μ ↦ rmLevelThetaProduct P e n r (τ s.1.1) (rmDoubledCoeffs q p) μ s.1.2 s.2) := by
  intro μ t
  obtain ⟨U, hU, μ', rfn, hrfn, h_sum⟩ :=
    exists_isRegularOn_rmRiemann_coeff_exact P he hn hr π hT hc hx0 h_index hp hq hq_inl μ
      ((A ⊗ A).hom t)
  refine ⟨(A ⊗ A).hom ⁻¹ᵁ U, hU, μ', rfn.pull (A ⊗ A).hom, hrfn.pull (A ⊗ A).hom, fun s hs ↦ ?_⟩
  have h_base : (lift (eA s.1.1 s.2) (eA s.1.1 s.1.2)).left ≫ (A ⊗ A).hom = η s.1.1 := Over.w _
  rw [landsIn_preimage, h_base] at hs
  simpa [↓Over.w] using h_sum s.1.1 s.1.2 s.2 hs

end Lib.HilbertModularForms.Geometry.Engine
