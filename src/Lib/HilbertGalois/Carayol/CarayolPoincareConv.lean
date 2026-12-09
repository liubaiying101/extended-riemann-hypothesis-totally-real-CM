module

public import Lib.HilbertGalois.Carayol.CarayolGammaBar
public import Lib.HilbertGalois.Carayol.CarayolPoincareAux
public import Lib.HilbertGalois.Carayol.CarayolUnitaryWeight
import Lib.HilbertGalois.Carayol.CarayolFundDomain
import Lib.HilbertGalois.Carayol.CarayolProperCurve
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Poincaré–Bergman Series Definition, Unitary Norm Formula, and Compact `L¹` Convergence

Defines `poincareTermBar` and `poincareSeries` `P_{z, c, v₀}`, proves coset bijection with
`GammaBar D τ₀ K c.out`, derives the unitary norm identity
`norm_indefWeightUnitaryEquiv_poincareSlashRep`, and establishes compact `L¹` summability
`summable_compact_bergman_barSmul`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal

namespace Lib.HilbertGalois.Carayol

section PoincareDef

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `PlusBar`-descended Poincaré–Bergman slash-weight operator when `centralSign c_w = 1` on `Z_K`. -/
def poincareTermBar (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    {w : QuatWeight F} {c_w : ℤ} (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (K : Subgroup D.QuatAdelic) (hZ : ∀ z ∈ centralStab D K, centralSign c_w z = 1)
    (q : PlusBar D τ₀ K) (z y : UpperHalfPlane) :
    IndefWeightSpace F τ₀ w →ₗ[ℂ] IndefWeightSpace F τ₀ w :=
  Quotient.liftOn' q (fun δ ↦ poincareSlashRep D τ₀ hsplit w δ z y) fun δ₁ δ₂ h ↦ by
    rcases (QuotientGroup.leftRel_apply).mp h with ⟨u, hu, hu_eq⟩
    have hcomm : δ₁ * ⟨centralUnit D u, centralUnit_mem_plusGroup D τ₀ u⟩ =
        ⟨centralUnit D u, centralUnit_mem_plusGroup D τ₀ u⟩ * δ₁ := by
      apply Subtype.ext; apply Units.ext
      change δ₁.1.val * algebraMap F D.Carrier u.val = algebraMap F D.Carrier u.val * δ₁.1.val
      exact (Algebra.commutes u.val δ₁.1.val).symm
    have hδ₂ : δ₂ = ⟨centralUnit D u, centralUnit_mem_plusGroup D τ₀ u⟩ * δ₁ := by
      rw [← hcomm]; exact eq_mul_of_inv_mul_eq (Subtype.ext hu_eq)
    rw [hδ₂, poincareSlashRep_centralUnit D τ₀ hsplit hw_ge hw_par u δ₁ z y, hZ u hu, inv_one,
      one_smul]

@[simp]
lemma poincareTermBar_mk (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    {w : QuatWeight F} {c_w : ℤ} (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (K : Subgroup D.QuatAdelic) (hZ : ∀ z ∈ centralStab D K, centralSign c_w z = 1)
    (δ : D.plusGroup τ₀) (z y : UpperHalfPlane) :
    poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ (δ : PlusBar D τ₀ K) z y =
      poincareSlashRep D τ₀ hsplit w δ z y := rfl

lemma mem_plusBar_coset_congr (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic)
    {δ₁ δ₂ : D.plusGroup τ₀} (hrel : QuotientGroup.leftRel (plusCentralStab D τ₀ K) δ₁ δ₂)
    (c_rep g : D.QuatAdelic) :
    c_rep⁻¹ * D.diagEmb δ₁.1 * g ∈ K ↔ c_rep⁻¹ * D.diagEmb δ₂.1 * g ∈ K := by
  rcases (QuotientGroup.leftRel_apply).mp hrel with ⟨u, hu, hu_eq⟩
  have hδ₂ : δ₂.1 = δ₁.1 * centralUnit D u := eq_mul_of_inv_mul_eq hu_eq
  have hmul : c_rep⁻¹ * D.diagEmb δ₂.1 * g =
      (c_rep⁻¹ * D.diagEmb δ₁.1 * g) * D.diagEmb (centralUnit D u) := by
    have hcomm : D.diagEmb (centralUnit D u) * g = g * D.diagEmb (centralUnit D u) := by
      have h := centralUnit_comm D u g
      rw [mul_assoc] at h; exact inv_mul_eq_iff_eq_mul.mp h
    rw [hδ₂, map_mul, mul_assoc c_rep⁻¹ _ g, mul_assoc (D.diagEmb δ₁.1) _ g, hcomm]
    simp only [mul_assoc]
  rw [hmul]
  exact ⟨fun h1 ↦ K.mul_mem h1 hu, fun h12 ↦ by
    have hinv := K.mul_mem h12 (K.inv_mem hu)
    simpa [mul_assoc] using hinv⟩

section
open Classical

/-- **Cocompact Poincaré–Bergman series** `P_{z, c, v₀} : IndefQuatFn D τ₀ w`. -/
def poincareSeries (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    {w : QuatWeight F} {c_w : ℤ} (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (K : Subgroup D.QuatAdelic) (hZ : ∀ z ∈ centralStab D K, centralSign c_w z = 1)
    (c : QuatCurveComponents D τ₀ K) (z : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w) :
    IndefQuatFn D τ₀ w :=
  fun y g ↦ ∑' q : PlusBar D τ₀ K,
    if c.out⁻¹ * D.diagEmb q.out.1 * g ∈ K then
      poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ q z y v₀
    else 0

lemma poincareSeries_right_inv (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (K : Subgroup D.QuatAdelic) (hZ : ∀ z ∈ centralStab D K, centralSign c_w z = 1)
    (c : QuatCurveComponents D τ₀ K) (z : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w)
    {u : D.QuatAdelic} (hu : u ∈ K) (y : UpperHalfPlane) (g : D.QuatAdelic) :
    poincareSeries D τ₀ hsplit hw_ge hw_par K hZ c z v₀ y (g * u) =
      poincareSeries D τ₀ hsplit hw_ge hw_par K hZ c z v₀ y g := by
  refine tsum_congr fun q ↦ ?_
  have heq : (c.out⁻¹ * D.diagEmb q.out.1 * (g * u) ∈ K) ↔ (c.out⁻¹ * D.diagEmb q.out.1 * g ∈ K) :=
    ⟨fun hgu ↦ by rw [← mul_assoc] at hgu; simpa [mul_assoc] using K.mul_mem hgu (K.inv_mem hu),
      fun hg ↦ by rw [← mul_assoc]; exact K.mul_mem hg hu⟩
  simp only [heq]

end

/-- Coset bijection between `{q : PlusBar | c_rep⁻¹ * diagEmb q.out * g ∈ K}` and `GammaBar`
whenever a witness `δ₀` exists. -/
lemma plusBar_coset_equiv_gammaBar (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) {c_rep g : D.QuatAdelic} {δ₀ : D.plusGroup τ₀}
    (hδ₀ : c_rep⁻¹ * D.diagEmb δ₀.1 * g ∈ K) :
    let φ : GammaBar D τ₀ K c_rep → PlusBar D τ₀ K := fun p ↦
      Quotient.liftOn' p (fun γ ↦ ((γ.1 * δ₀ : D.plusGroup τ₀) : PlusBar D τ₀ K)) fun γ₁ γ₂ h ↦ by
        rcases (QuotientGroup.leftRel_apply).mp h with ⟨u, hu, hu_eq⟩
        apply QuotientGroup.eq.mpr; refine ⟨u, hu, ?_⟩
        have hγ : γ₁.1⁻¹ * γ₂.1 = ⟨centralUnit D u, centralUnit_mem_plusGroup D τ₀ u⟩ := Subtype.ext hu_eq
        have hcomm : (δ₀⁻¹ * (γ₁.1⁻¹ * γ₂.1) * δ₀).1 = centralUnit D u := by
          rw [hγ]; apply Units.ext
          change δ₀.1⁻¹.val * algebraMap F D.Carrier u.val * δ₀.1.val = algebraMap F D.Carrier u.val
          rw [← Algebra.commutes u.val δ₀.1⁻¹.val, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
        simpa [mul_assoc] using hcomm
    Function.Injective φ ∧
      ∀ q : PlusBar D τ₀ K, (c_rep⁻¹ * D.diagEmb q.out.1 * g ∈ K) ↔ q ∈ Set.range φ := by
  intro φ; constructor
  · intro p₁ p₂ hp
    induction p₁ using QuotientGroup.induction_on with | _ γ₁ =>
    induction p₂ using QuotientGroup.induction_on with | _ γ₂ =>
    rcases QuotientGroup.eq.mp hp with ⟨u, hu, hu_eq⟩
    apply QuotientGroup.eq.mpr; refine ⟨u, hu, ?_⟩
    have heq' : δ₀⁻¹ * (γ₁.1⁻¹ * γ₂.1) * δ₀ = ⟨centralUnit D u, centralUnit_mem_plusGroup D τ₀ u⟩ :=
      Subtype.ext (by simpa [mul_assoc] using hu_eq)
    have hconj : γ₁.1⁻¹ * γ₂.1 = δ₀ * ⟨centralUnit D u, centralUnit_mem_plusGroup D τ₀ u⟩ * δ₀⁻¹ := by
      rw [← heq']; simp [mul_assoc]
    have hcomm : (δ₀ * ⟨centralUnit D u, centralUnit_mem_plusGroup D τ₀ u⟩ * δ₀⁻¹).1 = centralUnit D u := by
      apply Units.ext; change δ₀.1.val * algebraMap F D.Carrier u.val * δ₀.1⁻¹.val = algebraMap F D.Carrier u.val
      rw [← Algebra.commutes u.val δ₀.1.val, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    change (γ₁.1⁻¹ * γ₂.1).1 = _; rw [hconj, hcomm]
  · intro q
    induction q using QuotientGroup.induction_on with | _ δ =>
    rw [mem_plusBar_coset_congr D τ₀ K
      (QuotientGroup.leftRel_apply.mpr (QuotientGroup.eq.mp (Quotient.out_eq (δ : PlusBar D τ₀ K)))) c_rep g]
    constructor
    · intro hδ
      have hγK : δ * δ₀⁻¹ ∈ gammaStab D τ₀ K c_rep := by
        change c_rep⁻¹ * D.diagEmb (δ * δ₀⁻¹).1 * c_rep ∈ K
        rw [show c_rep⁻¹ * D.diagEmb (δ * δ₀⁻¹).1 * c_rep =
          (c_rep⁻¹ * D.diagEmb δ.1 * g) * (c_rep⁻¹ * D.diagEmb δ₀.1 * g)⁻¹ by simp [map_mul, map_inv, mul_assoc]]
        exact K.mul_mem hδ (K.inv_mem hδ₀)
      refine ⟨QuotientGroup.mk ⟨δ * δ₀⁻¹, hγK⟩, ?_⟩
      change (((⟨δ * δ₀⁻¹, hγK⟩ : gammaStab D τ₀ K c_rep).1 * δ₀ : D.plusGroup τ₀) :
        PlusBar D τ₀ K) = _
      simp [inv_mul_cancel_right]
    · rintro ⟨p, hp⟩
      induction p using QuotientGroup.induction_on with | _ γ =>
      rw [← mem_plusBar_coset_congr D τ₀ K (QuotientGroup.leftRel_apply.mpr (QuotientGroup.eq.mp hp)) c_rep g]
      rw [show c_rep⁻¹ * D.diagEmb (γ.1 * δ₀).1 * g =
        (c_rep⁻¹ * D.diagEmb γ.1.1 * c_rep) * (c_rep⁻¹ * D.diagEmb δ₀.1 * g) by simp [map_mul, mul_assoc]]
      exact K.mul_mem γ.2 hδ₀

end PoincareDef

section PoincareNormAndConvergence

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma toGL2Real_det_eq_realEmb_nrd' (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (γ : D.Carrierˣ) :
    ((D.toGL2Real τ₀ hsplit γ).det : ℝ) = realEmb τ₀ (D.nrd γ.val) := by
  let φ := Classical.choice hsplit; let x := quatMap (realEmb τ₀) γ.val
  have hx : x ^ 2 - quatTrd x • x + quatNrd x • 1 = 0 := by
    rcases x with ⟨_, _, _, _⟩; ext <;> simp [quatTrd, quatNrd, pow_two] <;> ring
  have hM : (φ x) ^ 2 - quatTrd x • φ x + quatNrd x • 1 = 0 := by
    simpa [map_sub, map_add, map_pow, map_smul, map_one] using congrArg φ hx
  have hCH : (φ x) ^ 2 - (φ x).trace • φ x + (φ x).det • 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring
  have hlin : ((φ x).trace - quatTrd x) • φ x = ((φ x).det - quatNrd x) • 1 := by
    have := congrArg₂ (· - ·) hM hCH; simp only [sub_zero] at this; rw [sub_smul, sub_smul]
    calc (φ x).trace • φ x - quatTrd x • φ x = (φ x ^ 2 - quatTrd x • φ x + quatNrd x • 1) -
        (φ x ^ 2 - (φ x).trace • φ x + (φ x).det • 1) + ((φ x).det • 1 - quatNrd x • 1) := by abel
      _ = _ := by rw [this, zero_add]
  have hdet_eq : (φ x).det = quatNrd x := by
    by_cases h : (φ x).trace - quatTrd x = 0
    · rw [h, zero_smul] at hlin
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hlin
      simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00; linarith
    · set r : ℝ := ((φ x).det - quatNrd x) / ((φ x).trace - quatTrd x)
      have hMr : φ x = r • 1 := by
        simpa [smul_smul, h, r, div_eq_inv_mul] using congrArg (((φ x).trace - quatTrd x)⁻¹ • ·) hlin
      have hxr : x = r • (1 : D.atInfPlace τ₀) := φ.injective (by simpa [map_smul, map_one] using hMr)
      rw [hMr, hxr]; simp [quatNrd, pow_two]
  change (φ x).det = _; rw [hdet_eq]; simp [x, quatNrd, quatMap, QuatAlg.nrd]

/-- Unitary norm formula for `poincareSlashRep` on right cosets `η * δ₀` (`η ∈ Γ_c`). -/
lemma norm_indefWeightUnitaryEquiv_poincareSlashRep (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    {w : QuatWeight F} {c_w : ℤ} (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    {𝒪 : D.QuatOrder} {K : Subgroup D.QuatAdelic} (hK : K ≤ D.adelicOrderUnits 𝒪)
    (c : QuatCurveComponents D τ₀ K) (δ₀ : D.plusGroup τ₀) (η : gammaStab D τ₀ K c.out)
    (z y : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w) :
    let e := indefWeightUnitaryEquiv D τ₀ hindef w
    let P_δ₀ : ℝ := (realEmb τ₀ (D.nrd δ₀.1.val)) ^ (2 - c_w) *
      ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 (D.nrd δ₀.1.val)) ^ (2 - c_w)
    ‖e (poincareSlashRep D τ₀ hsplit w (η.1 * δ₀) z y v₀)‖ =
      Real.sqrt P_δ₀ * ‖e v₀‖ * y.im ^ (-((w.k τ₀ : ℝ) / 2)) *
        (D.toGL2Real τ₀ hsplit η.1.1 • (D.toGL2Real τ₀ hsplit δ₀.1 • y)).im ^ ((w.k τ₀ : ℝ) / 2) *
        ‖carayolBergman1D (w.k τ₀)
          (D.toGL2Real τ₀ hsplit η.1.1 • (D.toGL2Real τ₀ hsplit δ₀.1 • y)) z‖ := by
  intro e P_δ₀
  let δ := η.1 * δ₀
  let M := D.toGL2Real τ₀ hsplit δ.1
  let d : ℝ := realEmb τ₀ (D.nrd δ.1.val)
  let d_η : ℝ := realEmb τ₀ (D.nrd η.1.1.val)
  let d₀ : ℝ := realEmb τ₀ (D.nrd δ₀.1.val)
  have hd_pos : 0 < d := δ.2
  have hdη_pos : 0 < d_η := η.1.2
  have hd₀_pos : 0 < d₀ := δ₀.2
  have hM_det : (M.det : ℝ) = d := toGL2Real_det_eq_realEmb_nrd' D τ₀ hsplit δ.1
  have hM_act : M • y = D.toGL2Real τ₀ hsplit η.1.1 • (D.toGL2Real τ₀ hsplit δ₀.1 • y) := by
    change D.toGL2Real τ₀ hsplit (η.1.1 * δ₀.1) • y = _; rw [map_mul, mul_smul]
  have hP_nn : 0 ≤ P_δ₀ := mul_nonneg (zpow_nonneg hd₀_pos.le _)
    (Finset.prod_nonneg fun τ _ ↦ zpow_nonneg
      (realEmb_nrd_pos_of_not_split (hindef.2 τ.1 τ.2) (Units.ne_zero _)).le _)
  have hexp_ram (τ : {τ : InfinitePlace F // τ ≠ τ₀}) :
      2 * w.detPow τ.1 + ((w.k τ.1 - 2 : ℕ) : ℤ) = c_w - 2 := by
    have := hw_ge τ.1; have := hw_par τ.1; omega
  have hP_η : ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
      (realEmb τ.1 (D.nrd η.1.1.val)) ^ (2 - c_w) = d_η ^ (c_w - 2) := by
    have h1 := prod_realEmb_nrd_eq_one_of_gammaStab hindef hK c.out η
    have hP_eq : d_η * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, realEmb τ.1 (D.nrd η.1.1.val) = 1 := by
      rw [← h1, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)]
      congr 1
      exact Finset.prod_bij (fun (τ : {τ : InfinitePlace F // τ ≠ τ₀}) _ ↦ τ.1)
        (fun τ _ ↦ Finset.mem_erase.mpr ⟨τ.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun τ hτ ↦ ⟨⟨τ, (Finset.mem_erase.mp hτ).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [Finset.prod_zpow, eq_inv_of_mul_eq_one_right hP_eq, inv_zpow, ← zpow_neg, neg_sub]
  have hrep_sq : ‖e (D.indefWeightRep τ₀ w δ.1⁻¹ v₀)‖ ^ 2 =
      d_η ^ (c_w - 2) * (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        (realEmb τ.1 (D.nrd δ₀.1.val)) ^ (2 - c_w)) * ‖e v₀‖ ^ 2 := by
    rw [norm_sq_indefWeightUnitaryEquiv_rep D τ₀ hindef w δ.1⁻¹ v₀]
    congr 1; simp_rw [hexp_ram]
    rw [← hP_η, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    have hnrd : realEmb τ.1 (D.nrd δ.1⁻¹.val) =
        (realEmb τ.1 (D.nrd η.1.1.val))⁻¹ * (realEmb τ.1 (D.nrd δ₀.1.val))⁻¹ := by
      have hinv (u : D.Carrierˣ) : realEmb τ.1 (D.nrd u⁻¹.val) = (realEmb τ.1 (D.nrd u.val))⁻¹ := by
        simp
      rw [show δ.1⁻¹.val = δ₀.1⁻¹.val * η.1.1⁻¹.val from by
        change (η.1.1 * δ₀.1)⁻¹.val = _; rw [mul_inv_rev, Units.val_mul]]
      rw [show D.nrd (δ₀.1⁻¹.val * η.1.1⁻¹.val) = D.nrd δ₀.1⁻¹.val * D.nrd η.1.1⁻¹.val by simp,
        map_mul, hinv, hinv, mul_comm]
    rw [hnrd, mul_zpow, inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg, neg_sub]
  have hden_sq : ‖UpperHalfPlane.denom M y‖ ^ 2 = d * y.im / (M • y).im := by
    have him := UpperHalfPlane.im_smul_eq_div_normSq M y
    rw [hM_det, abs_of_pos hd_pos] at him
    have hnsq_ne : Complex.normSq (UpperHalfPlane.denom M y) ≠ 0 :=
      (Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero M y)).ne'
    rw [← Complex.normSq_eq_norm_sq, eq_div_iff (M • y).im_ne_zero, him]
    field_simp [hnsq_ne]
  have hsq_eq : ‖e (poincareSlashRep D τ₀ hsplit w δ z y v₀)‖ ^ 2 =
      (Real.sqrt P_δ₀ * ‖e v₀‖ * y.im ^ (-((w.k τ₀ : ℝ) / 2)) *
        (M • y).im ^ ((w.k τ₀ : ℝ) / 2) * ‖carayolBergman1D (w.k τ₀) (M • y) z‖) ^ 2 := by
    change ‖e ((carayolBergman1D (w.k τ₀) (M • y) z * (d : ℂ) ^ (1 - w.detPow τ₀) *
      (UpperHalfPlane.denom M y) ^ (-(w.k τ₀ : ℤ))) • D.indefWeightRep τ₀ w δ.1⁻¹ v₀)‖ ^ 2 = _
    rw [e.map_smul, norm_smul, mul_pow, norm_mul, norm_mul, mul_pow, mul_pow, hrep_sq]
    have hn1 : ‖(d : ℂ) ^ (1 - w.detPow τ₀)‖ ^ 2 = d ^ (2 - 2 * w.detPow τ₀) := by
      rw [← Complex.ofReal_zpow, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg hd_pos.le _),
        ← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
    have hn2 : ‖(UpperHalfPlane.denom M y) ^ (-(w.k τ₀ : ℤ))‖ ^ 2 =
        d ^ (-(w.k τ₀ : ℤ)) * (M • y).im ^ (w.k τ₀) * y.im ^ (-(w.k τ₀ : ℤ)) := by
      rw [norm_zpow, ← zpow_natCast, ← _root_.zpow_mul, mul_comm (-(w.k τ₀ : ℤ)), _root_.zpow_mul,
        zpow_natCast, hden_sq, zpow_neg, zpow_natCast, ← inv_pow, inv_div, div_pow, mul_pow]
      simp only [zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv]; ring
    have hd_eq : d = d_η * d₀ := by dsimp [d, d_η, d₀, δ]; simp [map_mul]
    have hpow_d : d ^ (2 - 2 * w.detPow τ₀) * d ^ (-(w.k τ₀ : ℤ)) * d_η ^ (c_w - 2) =
        d₀ ^ (2 - c_w) := by
      rw [← zpow_add₀ hd_pos.ne', show 2 - 2 * w.detPow τ₀ + -(w.k τ₀ : ℤ) = 2 - c_w by
        linarith [hw_par τ₀], hd_eq, mul_zpow, mul_right_comm, ← zpow_add₀ hdη_pos.ne',
        show 2 - c_w + (c_w - 2) = 0 by ring, zpow_zero, one_mul]
    have hexp_y : -((w.k τ₀ : ℝ) / 2) * (2 : ℕ) = ((-(w.k τ₀ : ℤ) : ℤ) : ℝ) := by push_cast; ring
    have hrhs_y : (y.im ^ (-((w.k τ₀ : ℝ) / 2))) ^ 2 = y.im ^ (-(w.k τ₀ : ℤ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul y.im_pos.le, hexp_y, Real.rpow_intCast]
    have hrhs_My : ((M • y).im ^ ((w.k τ₀ : ℝ) / 2)) ^ 2 = (M • y).im ^ (w.k τ₀) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (M • y).im_pos.le,
        show ((w.k τ₀ : ℝ) / 2) * (2 : ℕ) = (w.k τ₀ : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [hn1, hn2]; simp only [mul_pow, Real.sq_sqrt hP_nn, hrhs_y, hrhs_My]; dsimp [P_δ₀]
    linear_combination (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        (realEmb τ.1 (D.nrd δ₀.1.val)) ^ (2 - c_w)) * ‖e v₀‖ ^ 2 * y.im ^ (-(w.k τ₀ : ℤ)) *
      (M • y).im ^ w.k τ₀ * ‖carayolBergman1D (w.k τ₀) (M • y) z‖ ^ 2 * hpow_d
  rw [hM_act] at hsq_eq; exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq_eq

/-- Compact-set `L¹` summability of Bergman kernel translates under `GammaBar`. -/
lemma summable_compact_bergman_barSmul (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪)
    (g₀ : D.QuatAdelic) {k₀ : ℕ} (hk₀ : 3 ≤ k₀) (z : UpperHalfPlane)
    {K₁ : Set UpperHalfPlane} (hK₁ : IsCompact K₁) :
    Summable fun q : GammaBar D τ₀ K g₀ ↦
      ∫ y in K₁, ‖carayolBergman1D k₀ (barSmul D τ₀ hsplit K g₀ q y) z‖ *
        (barSmul D τ₀ hsplit K g₀ q y).im ^ ((k₀ : ℝ) / 2) := by
  have := countable_gammaBar D τ₀ hindef hsplit 𝒪 hKo hK g₀
  let _ := Classical.decEq (GammaBar D τ₀ K g₀)
  let F_dom := quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g₀
  let Kc := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK g₀).choose
  have hKc : IsCompact Kc := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK g₀).choose_spec.1
  let S_K : Set (GammaBar D τ₀ K g₀) := {p | ∃ w ∈ Kc, barSmul D τ₀ hsplit K g₀ p w ∈ K₁}
  have hSK_fin : S_K.Finite :=
    finite_gammaBar_inter_compact D τ₀ hindef hsplit 𝒪 hKo hK g₀ hKc hK₁
  let G : UpperHalfPlane → ℝ := fun u ↦ ‖carayolBergman1D k₀ u z‖ * u.im ^ ((k₀ : ℝ) / 2)
  have hG_cont : Continuous G := by
    have hc1 : Continuous fun u : UpperHalfPlane ↦ carayolBergman1D k₀ u z :=
      continuous_const.mul (Continuous.pow (continuous_const.div
        (UpperHalfPlane.continuous_coe.sub continuous_const)
        (fun u ↦ sub_conj_ne_zero u z)) k₀)
    exact hc1.norm.mul (UpperHalfPlane.continuous_im.rpow_const fun u ↦ Or.inl u.im_ne_zero)
  have hG_int : Integrable G := by
    have heq : G = fun u ↦ ‖carayolBergman1D k₀ z u‖ * u.im ^ ((k₀ : ℝ) / 2) := by
      ext u; dsimp [G]; rw [← carayolBergman1D_conj, Complex.norm_conj]
    rw [heq]; exact integrable_norm_bergman_mul_im_rpow hk₀ z
  have hK₁_sub : K₁ ⊆ ⋃ p ∈ hSK_fin.toFinset, barSmul D τ₀ hsplit K g₀ p '' F_dom := fun y hy ↦ by
    obtain ⟨p, hp⟩ := exists_mem_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g₀ y
    have hp_SK : p⁻¹ ∈ hSK_fin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨barSmul D τ₀ hsplit K g₀ p y,
        quatFundDomain_subset_compact D τ₀ hF hindef hsplit 𝒪 hKo hK g₀ hp, ?_⟩
      rwa [barSmul_inv_smul]
    exact Set.mem_biUnion hp_SK ⟨barSmul D τ₀ hsplit K g₀ p y, hp, barSmul_inv_smul _ _ _ _ _ p y⟩
  have hbi (s : Finset (GammaBar D τ₀ K g₀)) (f : UpperHalfPlane → ℝ≥0∞) :
      ∫⁻ y in ⋃ p ∈ s, barSmul D τ₀ hsplit K g₀ p '' F_dom, f y ≤
        ∑ p ∈ s, ∫⁻ y in barSmul D τ₀ hsplit K g₀ p '' F_dom, f y := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hps]
        exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
  have htsum_fin (s : Finset (GammaBar D τ₀ K g₀))
      (φ : GammaBar D τ₀ K g₀ → GammaBar D τ₀ K g₀ → ℝ≥0∞) :
      (∑' q, ∑ p ∈ s, φ p q) = ∑ p ∈ s, ∑' q, φ p q := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih => simp_rw [Finset.sum_insert hps, tsum_add]; rw [ih]
  have hterm (p q : GammaBar D τ₀ K g₀) :
      ∫⁻ y in barSmul D τ₀ hsplit K g₀ p '' F_dom, ENNReal.ofReal (G (barSmul D τ₀ hsplit K g₀ q y)) =
        ∫⁻ w in F_dom, ENNReal.ofReal (G (barSmul D τ₀ hsplit K g₀ (q * p) w)) := by
    have he := (barSmulHomeo D τ₀ hsplit K g₀ p).toMeasurableEquiv.measurableEmbedding
    have hpre : barSmul D τ₀ hsplit K g₀ p ⁻¹' (barSmul D τ₀ hsplit K g₀ p '' F_dom) = F_dom :=
      (barSmulHomeo D τ₀ hsplit K g₀ p).injective.preimage_image F_dom
    have h1 := ((measurePreserving_barSmul D τ₀ hsplit K g₀ p).setLIntegral_comp_preimage_emb he
      (fun y ↦ ENNReal.ofReal (G (barSmul D τ₀ hsplit K g₀ q y))) (barSmul D τ₀ hsplit K g₀ p '' F_dom)).symm
    rw [hpre] at h1
    exact h1.trans (setLIntegral_congr_fun (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g₀)
      fun w _ ↦ by simp [barSmul_mul])
  have hlin_bd : ∑' q : GammaBar D τ₀ K g₀,
        ∫⁻ y in K₁, ENNReal.ofReal (G (barSmul D τ₀ hsplit K g₀ q y)) ≤
      (hSK_fin.toFinset.card : ℝ≥0∞) * ∫⁻ u : UpperHalfPlane, ENNReal.ofReal (G u) := by
    calc ∑' q : GammaBar D τ₀ K g₀, ∫⁻ y in K₁, ENNReal.ofReal (G (barSmul D τ₀ hsplit K g₀ q y))
        ≤ ∑' q : GammaBar D τ₀ K g₀, ∑ p ∈ hSK_fin.toFinset,
            ∫⁻ y in barSmul D τ₀ hsplit K g₀ p '' F_dom, ENNReal.ofReal (G (barSmul D τ₀ hsplit K g₀ q y)) :=
          tsum_le_tsum (fun q ↦ (lintegral_mono_set hK₁_sub).trans (hbi _ _))
      _ = ∑ p ∈ hSK_fin.toFinset, ∑' q : GammaBar D τ₀ K g₀,
            ∫⁻ y in barSmul D τ₀ hsplit K g₀ p '' F_dom, ENNReal.ofReal (G (barSmul D τ₀ hsplit K g₀ q y)) :=
          htsum_fin hSK_fin.toFinset _
      _ = ∑ _p ∈ hSK_fin.toFinset, ∫⁻ u : UpperHalfPlane, ENNReal.ofReal (G u) :=
          Finset.sum_congr rfl fun p _ ↦ by
            simp_rw [hterm p]
            exact ((Equiv.mulRight p).tsum_eq
              (fun r ↦ ∫⁻ w in F_dom, ENNReal.ofReal (G (barSmul D τ₀ hsplit K g₀ r w)))).trans
              (lintegral_uhp_eq_tsum_fundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g₀
                (fun u ↦ ENNReal.ofReal (G u))).symm
      _ = (hSK_fin.toFinset.card : ℝ≥0∞) * ∫⁻ u : UpperHalfPlane, ENNReal.ofReal (G u) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hlt : ∑' q : GammaBar D τ₀ K g₀, ∫⁻ y in K₁, ENNReal.ofReal (G (barSmul D τ₀ hsplit K g₀ q y)) < ∞ :=
    lt_of_le_of_lt hlin_bd (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (by
      rw [← ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ fun _ ↦ by positivity)]; exact ENNReal.ofReal_lt_top))
  let gnn : GammaBar D τ₀ K g₀ → ℝ≥0 := fun q ↦ (∫ y in K₁, G (barSmul D τ₀ hsplit K g₀ q y)).toNNReal
  have hgnn_coe (q) : (gnn q : ℝ) = ∫ y in K₁, G (barSmul D τ₀ hsplit K g₀ q y) :=
    Real.coe_toNNReal _ (setIntegral_nonneg hK₁.measurableSet fun _ _ ↦ by positivity)
  have hne_top : ∑' q : GammaBar D τ₀ K g₀, ((gnn q : ℝ≥0) : ℝ≥0∞) ≠ ∞ := by
    refine ne_of_eq_of_ne (tsum_congr fun q ↦ ?_) hlt.ne
    have hq_int : IntegrableOn (fun y ↦ G (barSmul D τ₀ hsplit K g₀ q y)) K₁ :=
      (hG_cont.comp (barSmulHomeo D τ₀ hsplit K g₀ q).continuous).continuousOn.integrableOn_compact hK₁
    rw [ENNReal.coe_nnreal_eq, hgnn_coe q, ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all _ fun _ ↦ by positivity)]
  exact (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne_top)).congr hgnn_coe

end PoincareNormAndConvergence

end Lib.HilbertGalois.Carayol
