module

public import Lib.HilbertGalois.Carayol.CarayolHyperbolic1D
public import Lib.HilbertGalois.Carayol.CarayolPoincareKernel
import Lib.HilbertGalois.Carayol.CarayolHyperbolicField
import Lib.HilbertGalois.Carayol.CarayolPoincareSeries
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.Speed
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Hecke Weights, Conjugation-Invariant Orbital Terms, and Diagonal Kernel Trace

Prepares for `CarayolOrbitalSummable` and `CarayolOrbitalUnfold`:
1. `heckeWeight` and bi-`K`-invariance (`heckeOpWeight_right_mul` for `quatHeckeOp` / `quatHeckeT`).
2. `plusConj` conjugation action on `PlusBar` and `heckeWeight_conj_gammaStab`.
3. `orbitalWeightTerm` decomposition into `(√det)^{2 - c_w} * tr(ρ_w(δ⁻¹)) * orbitalIntegrand k₀ M_δ z`,
   continuity (`continuous_orbitalWeightTerm`), and `Γ_c`-conjugation invariance (`orbitalWeightTerm_conj`).
4. Pointwise diagonal kernel trace identity `poincareKernel_diag_trace_eq`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal Pointwise

namespace Lib.HilbertGalois.Carayol

section HeckeWeight

variable {F : Type} [Field F] [NumberField F]

open Classical in
/-- Adelic Hecke weight function attached to `indefHeckeSum D τ₀ w I a h`. -/
def heckeWeight (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → D.QuatAdelic) (x : D.QuatAdelic) : ℂ :=
  ∑ i ∈ I, if x * h i ∈ K then a i else 0

lemma heckeWeight_left_mul (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → D.QuatAdelic)
    {u : D.QuatAdelic} (hu : u ∈ K) (x : D.QuatAdelic) :
    heckeWeight D K I a h (u * x) = heckeWeight D K I a h x := by
  classical
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff : u * x * h i ∈ K ↔ x * h i ∈ K := by
    rw [mul_assoc]; exact K.mul_mem_cancel_left hu
  simp only [hiff]

open Classical in
/-- Right-`K`-invariance of the Hecke weight of a single `quatHeckeOp g K`. -/
lemma heckeOpWeight_right_mul (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (g : D.QuatAdelic) [Fintype (DoubleCoset.DecompQuotient K K g)]
    {u : D.QuatAdelic} (hu : u ∈ K) (x : D.QuatAdelic) :
    heckeWeight D K Finset.univ (fun _ ↦ 1)
        (fun v : DoubleCoset.DecompQuotient K K g ↦ (v.out : D.QuatAdelic) * g) (x * u) =
      heckeWeight D K Finset.univ (fun _ ↦ 1)
        (fun v : DoubleCoset.DecompQuotient K K g ↦ (v.out : D.QuatAdelic) * g) x := by
  let S := (ConjAct.toConjAct g • K).subgroupOf K
  let uk : K := ⟨u, hu⟩
  let act (v : K ⧸ S) : K ⧸ S := uk • v
  have hbij : Function.Bijective act := (MulAction.toPerm uk).bijective
  refine Fintype.sum_bijective act hbij _ _ fun v ↦ ?_
  have hrel : (act v).out⁻¹ * (uk * v.out) ∈ S := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    change (act v : K ⧸ S) = uk • (v.out : K ⧸ S)
    rw [QuotientGroup.out_eq']
  have hK : g⁻¹ * (((act v).out : D.QuatAdelic)⁻¹ * u * (v.out : D.QuatAdelic)) * g ∈ K := by
    have hs := hrel
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ← ConjAct.toConjAct_inv, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv] at hs
    simpa [uk, mul_assoc] using hs
  have heq : (x * u) * ((v.out : D.QuatAdelic) * g) =
      (x * ((act v).out * g)) * (g⁻¹ * (((act v).out : D.QuatAdelic)⁻¹ * u * (v.out : D.QuatAdelic)) * g) := by
    group
  have hiff : (x * u) * ((v.out : D.QuatAdelic) * g) ∈ K ↔ x * ((act v).out * g) ∈ K := by
    rw [heq]; exact K.mul_mem_cancel_right hK
  simp only [hiff]

end HeckeWeight

section OrbitalWeightTerm

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Conjugation action of `D.plusGroup τ₀` on `PlusBar D τ₀ K`. -/
def plusConj (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic)
    (γ : D.plusGroup τ₀) (q : PlusBar D τ₀ K) : PlusBar D τ₀ K :=
  Quotient.liftOn' q (fun δ ↦ ((γ * δ * γ⁻¹ : D.plusGroup τ₀) : PlusBar D τ₀ K)) fun δ₁ δ₂ h ↦ by
    rcases (QuotientGroup.leftRel_apply).mp h with ⟨u, hu, hu_eq⟩
    apply QuotientGroup.eq.mpr; refine ⟨u, hu, ?_⟩
    have hδ : δ₁⁻¹ * δ₂ = ⟨centralUnit D u, centralUnit_mem_plusGroup D τ₀ u⟩ := Subtype.ext hu_eq
    have hconj : (γ * δ₁ * γ⁻¹)⁻¹ * (γ * δ₂ * γ⁻¹) = γ * (δ₁⁻¹ * δ₂) * γ⁻¹ := by group
    rw [hconj, hδ]; apply Units.ext
    change γ.1.val * algebraMap F D.Carrier u.val * γ.1⁻¹.val = algebraMap F D.Carrier u.val
    rw [← Algebra.commutes u.val γ.1.val, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

@[simp]
lemma plusConj_mk (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic)
    (γ δ : D.plusGroup τ₀) :
    plusConj D τ₀ K γ (δ : PlusBar D τ₀ K) = ((γ * δ * γ⁻¹ : D.plusGroup τ₀) : PlusBar D τ₀ K) := rfl

lemma plusConj_one (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic)
    (q : PlusBar D τ₀ K) : plusConj D τ₀ K 1 q = q := by
  induction q using QuotientGroup.induction_on with | _ δ => simp [plusConj_mk]

lemma plusConj_mul (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic)
    (γ₁ γ₂ : D.plusGroup τ₀) (q : PlusBar D τ₀ K) :
    plusConj D τ₀ K (γ₁ * γ₂) q = plusConj D τ₀ K γ₁ (plusConj D τ₀ K γ₂ q) := by
  induction q using QuotientGroup.induction_on with | _ δ =>
  simp only [plusConj_mk, mul_inv_rev, mul_assoc]

lemma heckeWeight_plusBar_congr (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → D.QuatAdelic) (c_rep : D.QuatAdelic)
    {δ₁ δ₂ : D.plusGroup τ₀} (hrel : QuotientGroup.leftRel (plusCentralStab D τ₀ K) δ₁ δ₂) :
    heckeWeight D K I a h (c_rep⁻¹ * D.diagEmb δ₁.1 * c_rep) =
      heckeWeight D K I a h (c_rep⁻¹ * D.diagEmb δ₂.1 * c_rep) := by
  classical
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff := mem_plusBar_coset_congr D τ₀ K hrel c_rep (c_rep * h i)
  simp only [mul_assoc] at hiff ⊢; rw [hiff]

lemma heckeWeight_conj_gammaStab (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → D.QuatAdelic)
    (hRight : ∀ u ∈ K, ∀ x : D.QuatAdelic, heckeWeight D K I a h (x * u) = heckeWeight D K I a h x)
    (c_rep : D.QuatAdelic) (γ : gammaStab D τ₀ K c_rep) (q : PlusBar D τ₀ K) :
    heckeWeight D K I a h (c_rep⁻¹ * D.diagEmb (plusConj D τ₀ K γ.1 q).out.1 * c_rep) =
      heckeWeight D K I a h (c_rep⁻¹ * D.diagEmb q.out.1 * c_rep) := by
  have hrel : QuotientGroup.leftRel (plusCentralStab D τ₀ K)
      (plusConj D τ₀ K γ.1 q).out (γ.1 * q.out * γ.1⁻¹) := by
    refine QuotientGroup.leftRel_apply.mpr (QuotientGroup.eq.mp ?_)
    have hq : (q.out : PlusBar D τ₀ K) = q := QuotientGroup.out_eq' q
    have hp : ((plusConj D τ₀ K γ.1 q).out : PlusBar D τ₀ K) = plusConj D τ₀ K γ.1 q :=
      QuotientGroup.out_eq' _
    change ((plusConj D τ₀ K γ.1 q).out : PlusBar D τ₀ K) =
      ((γ.1 * q.out * γ.1⁻¹ : D.plusGroup τ₀) : PlusBar D τ₀ K)
    rw [hp, ← plusConj_mk, hq]
  rw [heckeWeight_plusBar_congr D τ₀ K I a h c_rep hrel]
  have hmul : c_rep⁻¹ * D.diagEmb (γ.1 * q.out * γ.1⁻¹).1 * c_rep =
      (c_rep⁻¹ * D.diagEmb γ.1.1 * c_rep) * (c_rep⁻¹ * D.diagEmb q.out.1 * c_rep) *
        (c_rep⁻¹ * D.diagEmb γ.1.1 * c_rep)⁻¹ := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc]
    group
  rw [hmul, hRight _ (K.inv_mem γ.2), heckeWeight_left_mul D K I a h γ.2]

/-- Diagonal trace contribution of `q : PlusBar D τ₀ K` at `z : ℍ`. -/
def orbitalWeightTerm (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    {w : QuatWeight F} {c_w : ℤ} (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (K : Subgroup D.QuatAdelic) (hZ : ∀ u ∈ centralStab D K, centralSign c_w u = 1)
    (q : PlusBar D τ₀ K) (z : UpperHalfPlane) : ℂ :=
  LinearMap.trace ℂ (IndefWeightSpace F τ₀ w)
    (poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ q z z) * (z.im : ℂ) ^ (w.k τ₀)

lemma orbitalWeightTerm_mk (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    {w : QuatWeight F} {c_w : ℤ} (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (K : Subgroup D.QuatAdelic) (hZ : ∀ u ∈ centralStab D K, centralSign c_w u = 1)
    (δ : D.plusGroup τ₀) (z : UpperHalfPlane) :
    let M := D.toGL2Real τ₀ hsplit δ.1
    orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ (δ : PlusBar D τ₀ K) z =
      ((Real.sqrt M.det.val : ℂ) ^ (2 - c_w) *
        LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w δ.1⁻¹)) *
        orbitalIntegrand (w.k τ₀) M z := by
  intro M
  let d : ℝ := realEmb τ₀ (D.nrd δ.1.val)
  have hd_pos : 0 < d := δ.2
  have hM_det : M.det.val = d := (toGL2Real_trace_and_det D τ₀ hsplit δ.1).2
  have hd_sqrt : (d : ℂ) = (Real.sqrt M.det.val : ℂ) ^ 2 := by
    rw [hM_det, ← Complex.ofReal_pow, Real.sq_sqrt hd_pos.le]
  have hd_pow : (d : ℂ) ^ (1 - w.detPow τ₀) =
      (Real.sqrt M.det.val : ℂ) ^ (2 - c_w) * (Real.sqrt M.det.val : ℂ) ^ (w.k τ₀) := by
    have hsr0 : (Real.sqrt M.det.val : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hM_det ▸ hd_pos))
    rw [hd_sqrt, ← zpow_natCast _ 2, ← _root_.zpow_mul, ← zpow_natCast _ (w.k τ₀),
      ← zpow_add₀ hsr0]
    congr 1; rw [show ((2 : ℕ) : ℤ) = 2 from rfl]; linarith [hw_par τ₀]
  have hpoinc : poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ (δ : PlusBar D τ₀ K) z z =
      (carayolBergman1D (w.k τ₀) (M • z) z * (d : ℂ) ^ (1 - w.detPow τ₀) *
        (UpperHalfPlane.denom M z) ^ (-(w.k τ₀ : ℤ))) • D.indefWeightRep τ₀ w δ.1⁻¹ := by
    ext v₀; rfl
  rw [orbitalWeightTerm, hpoinc, map_smul, smul_eq_mul, hd_pow, orbitalIntegrand]
  ring

lemma continuous_orbitalWeightTerm (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (K : Subgroup D.QuatAdelic) (hZ : ∀ u ∈ centralStab D K, centralSign c_w u = 1)
    (q : PlusBar D τ₀ K) :
    Continuous (orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q) := by
  induction q using QuotientGroup.induction_on with | _ δ =>
  change Continuous (fun z ↦ orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ (δ : PlusBar D τ₀ K) z)
  simp_rw [orbitalWeightTerm_mk, orbitalIntegrand]
  refine continuous_const.mul (Continuous.mul (Continuous.mul (Continuous.mul ?_ continuous_const) ?_) ?_)
  · exact continuous_const.mul (Continuous.pow (continuous_const.div
      ((UpperHalfPlane.continuous_coe.comp (continuous_const_smul _)).sub
        (Complex.continuous_conj.comp UpperHalfPlane.continuous_coe))
      fun z ↦ sub_conj_ne_zero _ z) _)
  · exact Continuous.zpow₀
      (Continuous.add (continuous_const.mul UpperHalfPlane.continuous_coe) continuous_const) _
      fun z ↦ Or.inl (UpperHalfPlane.denom_ne_zero _ z)
  · exact (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).pow _

lemma orbitalWeightTerm_conj (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    {w : QuatWeight F} {c_w : ℤ} (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (K : Subgroup D.QuatAdelic) (hZ : ∀ u ∈ centralStab D K, centralSign c_w u = 1)
    (γ : D.plusGroup τ₀) (q : PlusBar D τ₀ K) (z : UpperHalfPlane) :
    orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ (plusConj D τ₀ K γ q)
        (D.toGL2Real τ₀ hsplit γ.1 • z) =
      orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q z := by
  induction q using QuotientGroup.induction_on with | _ δ =>
  rw [plusConj_mk, orbitalWeightTerm_mk, orbitalWeightTerm_mk]
  have hM : D.toGL2Real τ₀ hsplit (γ * δ * γ⁻¹).1 =
      D.toGL2Real τ₀ hsplit γ.1 * D.toGL2Real τ₀ hsplit δ.1 * (D.toGL2Real τ₀ hsplit γ.1)⁻¹ := by
    simp [map_mul, map_inv]
  have hdet : (D.toGL2Real τ₀ hsplit (γ * δ * γ⁻¹).1).det.val = (D.toGL2Real τ₀ hsplit δ.1).det.val := by
    rw [hM]; simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    have hne : ((D.toGL2Real τ₀ hsplit γ.1).det : ℝ) ≠ 0 := Units.ne_zero _
    field_simp [hne]
  have htr : LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w (γ * δ * γ⁻¹).1⁻¹) =
      LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w δ.1⁻¹) := by
    have hinv : (γ * δ * γ⁻¹).1⁻¹ = (γ.1 * δ.1⁻¹) * γ.1⁻¹ := by
      simp only [Subgroup.coe_inv, Subgroup.coe_mul]; group
    rw [hinv, map_mul, LinearMap.trace_mul_comm, ← map_mul,
      show γ.1⁻¹ * (γ.1 * δ.1⁻¹) = δ.1⁻¹ by group]
  have hg_pos : 0 < (D.toGL2Real τ₀ hsplit γ.1).det.val := by
    rw [(toGL2Real_trace_and_det D τ₀ hsplit γ.1).2]; exact γ.2
  have hδ_pos : 0 < (D.toGL2Real τ₀ hsplit δ.1).det.val := by
    rw [(toGL2Real_trace_and_det D τ₀ hsplit δ.1).2]; exact δ.2
  rw [hdet, htr, hM, orbitalIntegrand_conj hg_pos hδ_pos (w.k τ₀) z]

open Classical in
lemma poincareKernel_diag_trace_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (hZ : ∀ u ∈ centralStab D K, centralSign c_w u = 1)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → D.QuatAdelic)
    (c : QuatCurveComponents D τ₀ K) (z : UpperHalfPlane) :
    LinearMap.trace ℂ (IndefWeightSpace F τ₀ w)
        (poincareKernel D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK I a h z z c.out c) *
      (z.im : ℂ) ^ (w.k τ₀) =
      ∑' q : PlusBar D τ₀ K,
        heckeWeight D K I a h (c.out⁻¹ * D.diagEmb q.out.1 * c.out) *
          orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q z := by
  let e := indefWeightUnitaryEquiv D τ₀ hindef w
  let ι₀ := ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)
  let b (α : ι₀) : IndefWeightSpace F τ₀ w := e.symm (EuclideanSpace.basisFun ι₀ ℂ α)
  let T (q : PlusBar D τ₀ K) := poincareTermBar D τ₀ hsplit hw_ge hw_par K hZ q z z
  have htr_lin (A : IndefWeightSpace F τ₀ w →ₗ[ℂ] IndefWeightSpace F τ₀ w) :
      LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) A =
        ∑ α : ι₀, ⟪EuclideanSpace.basisFun ι₀ ℂ α, e (A (b α))⟫_ℂ := by
    have hconj : LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) A =
        LinearMap.trace ℂ (EuclideanSpace ℂ ι₀) ((e.toLinearMap.comp A).comp e.symm.toLinearMap) := by
      conv_lhs => rw [show A = e.symm.toLinearMap.comp (e.toLinearMap.comp A) from by ext v; simp]
      rw [LinearMap.trace_comp_comm']
    rw [hconj, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun ι₀ ℂ)]; rfl
  let L_coord (α : ι₀) : IndefWeightSpace F τ₀ w →L[ℂ] ℂ :=
    { toFun := fun v ↦ ⟪EuclideanSpace.basisFun ι₀ ℂ α, e v⟫_ℂ
      map_add' := fun _ _ ↦ by rw [map_add, inner_add_right]
      map_smul' := fun r v ↦ by rw [RingHom.id_apply, e.map_smul, inner_smul_right, smul_eq_mul]
      cont := Continuous.inner continuous_const e.continuous }
  have hs_α (α : ι₀) (i : ι) : Summable fun q : PlusBar D τ₀ K ↦
      if c.out⁻¹ * D.diagEmb q.out.1 * (c.out * h i) ∈ K then L_coord α (T q (b α)) else 0 :=
    ((poincareSeries_summable D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ c z z (b α)
      (c.out * h i)).map (L_coord α) (L_coord α).continuous).congr fun q ↦ by
        by_cases hmem : c.out⁻¹ * D.diagEmb q.out.1 * (c.out * h i) ∈ K <;>
          simp [hmem, L_coord, T]
  have hcoord (α : ι₀) (i : ι) :
      L_coord α (poincareSeries D τ₀ hsplit hw_ge hw_par K hZ c z (b α) z (c.out * h i)) =
        ∑' q : PlusBar D τ₀ K,
          if c.out⁻¹ * D.diagEmb q.out.1 * (c.out * h i) ∈ K then L_coord α (T q (b α)) else 0 := by
    rw [poincareSeries, (L_coord α).map_tsum (poincareSeries_summable D τ₀ hF hindef hsplit hk₀ hw_ge hw_par
      𝒪 hKo hK hZ c z z (b α) (c.out * h i))]
    refine tsum_congr fun q ↦ ?_; split_ifs <;> simp [T]
  have hsum_i (i : ι) : Summable fun q : PlusBar D τ₀ K ↦
      if c.out⁻¹ * D.diagEmb q.out.1 * (c.out * h i) ∈ K then
        (a i * (z.im : ℂ) ^ (w.k τ₀)) * LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (T q)
      else 0 := by
    refine ((summable_sum (s := Finset.univ) fun α _ ↦ hs_α α i).const_smul
      (a i * (z.im : ℂ) ^ (w.k τ₀))).congr fun q ↦ ?_
    simp only [smul_eq_mul]; split_ifs
    · rw [htr_lin]; rfl
    · simp
  have hLHS : LinearMap.trace ℂ (IndefWeightSpace F τ₀ w)
        (poincareKernel D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK I a h z z c.out c) * (z.im : ℂ) ^ (w.k τ₀) =
      ∑ i ∈ I, ∑' q : PlusBar D τ₀ K,
        if c.out⁻¹ * D.diagEmb q.out.1 * (c.out * h i) ∈ K then
          (a i * (z.im : ℂ) ^ (w.k τ₀)) * LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (T q) else 0 := by
    rw [poincareKernel, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    have hpk (α : ι₀) :
        poincareKernelRight D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK (h i) z z c.out c (b α) =
          poincareSeries D τ₀ hsplit hw_ge hw_par K hZ c z (b α) z (c.out * h i) := by
      rw [poincareKernelRight]; split_ifs; rfl
    have hsum_α : LinearMap.trace ℂ (IndefWeightSpace F τ₀ w)
          (poincareKernelRight D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK (h i) z z c.out c) =
        ∑' q : PlusBar D τ₀ K, ∑ α : ι₀,
          if c.out⁻¹ * D.diagEmb q.out.1 * (c.out * h i) ∈ K then L_coord α (T q (b α)) else 0 := by
      calc LinearMap.trace ℂ (IndefWeightSpace F τ₀ w)
            (poincareKernelRight D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK (h i) z z c.out c)
          = ∑ α : ι₀, ∑' q : PlusBar D τ₀ K,
              if c.out⁻¹ * D.diagEmb q.out.1 * (c.out * h i) ∈ K then L_coord α (T q (b α)) else 0 := by
              rw [htr_lin]; refine Finset.sum_congr rfl fun α _ ↦ ?_
              change L_coord α (poincareKernelRight D τ₀ hF hindef hsplit hk₀ hw_ge hw_par
                𝒪 hKo hK (h i) z z c.out c (b α)) = _
              rw [hpk α, hcoord α i]
        _ = ∑' q : PlusBar D τ₀ K, ∑ α : ι₀,
              if c.out⁻¹ * D.diagEmb q.out.1 * (c.out * h i) ∈ K then L_coord α (T q (b α)) else 0 :=
              (Summable.tsum_finsetSum (s := Finset.univ) fun α _ ↦ hs_α α i).symm
    rw [hsum_α, mul_assoc, mul_comm _ ((z.im : ℂ) ^ (w.k τ₀)), ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    rw [Finset.mul_sum]
    split_ifs with hmem
    · simp only [htr_lin, Finset.mul_sum]; rfl
    · simp
  rw [hLHS]
  trans ∑' q : PlusBar D τ₀ K, ∑ i ∈ I,
      if c.out⁻¹ * D.diagEmb q.out.1 * (c.out * h i) ∈ K then
        (a i * (z.im : ℂ) ^ (w.k τ₀)) * LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (T q) else 0
  · exact (Summable.tsum_finsetSum (s := I) fun i _ ↦ hsum_i i).symm
  · refine tsum_congr fun q ↦ ?_
    simp only [heckeWeight, orbitalWeightTerm, Finset.sum_mul, mul_assoc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring

end OrbitalWeightTerm

end Lib.HilbertGalois.Carayol
