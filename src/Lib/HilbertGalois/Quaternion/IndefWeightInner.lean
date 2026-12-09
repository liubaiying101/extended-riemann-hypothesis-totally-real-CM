module

public import Lib.HilbertGalois.Quaternion.BergmanBase
public import Lib.HilbertGalois.Quaternion.IndefQuatDefs
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Lib.HilbertGalois.Quaternion.QuatWeightRep
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Central units of `D` in `K` positive at `τ₀`: `Z_K⁺ = D.centerUnitsIn K ∩ D.plusGroup τ₀`. -/
def QuatAlg.indefCenterUnitsIn (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) : Subgroup (D.plusGroup τ₀) :=
  (D.centerUnitsIn K).subgroupOf (D.plusGroup τ₀)
instance QuatAlg.instNormal_indefCenterUnitsIn (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) : (D.indefCenterUnitsIn τ₀ K).Normal where
  conj_mem := fun γ hγ g ↦ (D.instNormal_centerUnitsIn K).conj_mem γ.1 hγ g.1

/-- Weight scaling factor `∏_{τ ≠ τ₀} |τ(nrd γ)|^{2 detPow τ + k_τ - 2}` for `indefWeightInner`. -/
def indefWeightScale (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (γ : D.Carrierˣ) : ℝ :=
  ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
    |realEmb τ.1 (D.nrd γ.val)| ^ ((2 : ℤ) * w.detPow τ.1 + ((w.k τ.1 : ℤ) - 2))

/-- Central-unit compatibility hypothesis on `IndefQuatForms D τ₀ hsplit w K`: every central unit
`a ∈ Fˣ` with `D.centerUnitsHom a ∈ D.centerUnitsIn K` acts trivially under `indefSlash` vs
`indefWeightRep`. -/
def IndefCentralCompat (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (K : Subgroup D.QuatAdelic) : Prop :=
  ∀ a : Fˣ, D.centerUnitsHom a ∈ D.centerUnitsIn K →
    ((realEmb τ₀ (a : F) : ℂ) ^ ((2 : ℤ) - 2 * w.detPow τ₀ - (w.k τ₀ : ℤ))) •
      LinearMap.id (R := ℂ) (M := IndefWeightSpace F τ₀ w) =
    D.indefWeightRep τ₀ w (D.centerUnitsHom a)

/-- 1D Bergman–Poincaré diagonal integrand for a single coset `q : IndefDoubleCoset D τ₀ K` and
group element `γ ∈ D.plusGroup τ₀` (invariant under `Z_K⁺` and matching `EllipticOrbital1D`). -/
def indefBergmanDiagTerm (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F)
    (φ : D.QuatAdelic → ℂ) (q : D.QuatAdelic) (γ : D.plusGroup τ₀) (z : UpperHalfPlane) : ℂ :=
  let g_τ := D.toGL2Real τ₀ hsplit γ.1
  let det_τ : ℝ := realEmb τ₀ (D.nrd γ.1.val)
  let c_k : ℂ := (((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ)
  φ (q⁻¹ * D.diagEmb γ.1 * q) *
    LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ.1) *
    c_k * ((det_τ : ℂ) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1)) *
    conj ((UpperHalfPlane.denom g_τ z) ^ (-(w.k τ₀ : ℤ))) *
    bergmanFactor1D (w.k τ₀) z (g_τ • z) * (((z.im : ℝ) ^ (w.k τ₀ : ℕ)) : ℂ)

lemma indefWeightDiag_pos (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (idx : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)) :
    0 < indefWeightDiag D τ₀ w idx :=
  Finset.prod_pos fun τ _ ↦ mul_pos
    (inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (idx τ).isLt))))
    (pow_pos (abs_pos.mpr ((map_ne_zero _).mpr D.hb)) _)

lemma indefWeightInner_self_eq (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (u : IndefWeightSpace F τ₀ w) :
    indefWeightInner D τ₀ w u u =
      ((∑ idx, indefWeightDiag D τ₀ w idx * Complex.normSq (u idx) : ℝ) : ℂ) := by
  simp only [indefWeightInner, Complex.ofReal_sum, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun idx _ ↦ by rw [mul_assoc, mul_comm (conj (u idx)) (u idx), Complex.mul_conj]

/-- `indefWeightInner` is Hermitian positive-definite. -/
theorem indefWeightInner_self_pos (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) (w : QuatWeight F)
    {v : IndefWeightSpace F τ₀ w} (hv : v ≠ 0) :
    0 < (indefWeightInner D τ₀ w v v).re ∧ (indefWeightInner D τ₀ w v v).im = 0 := by
  let _ := hcurve
  rw [indefWeightInner_self_eq]
  obtain ⟨idx₀, hidx₀⟩ := Function.ne_iff.mp hv
  refine ⟨?_, Complex.ofReal_im _⟩
  rw [Complex.ofReal_re]
  exact lt_of_lt_of_le (mul_pos (indefWeightDiag_pos D τ₀ w idx₀) (Complex.normSq_pos.mpr hidx₀))
    (Finset.single_le_sum (fun idx _ ↦ mul_nonneg (indefWeightDiag_pos D τ₀ w idx).le
      (Complex.normSq_nonneg _)) (Finset.mem_univ idx₀))

/-- Equivariance of `indefWeightInner` under `D.indefWeightRep τ₀ w γ`. -/
theorem indefWeightInner_rep (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) (w : QuatWeight F)
    (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ) (γ : D.Carrierˣ)
    (u v : IndefWeightSpace F τ₀ w) :
    indefWeightInner D τ₀ w (D.indefWeightRep τ₀ w γ u) (D.indefWeightRep τ₀ w γ v) =
      (indefWeightScale D τ₀ w γ : ℂ) * indefWeightInner D τ₀ w u v := by
  let I := {τ : InfinitePlace F // τ ≠ τ₀}
  have hle (τ : I) : realEmb τ.1 D.a ≤ 0 ∧ realEmb τ.1 D.b ≤ 0 := by
    simpa [D.isSplitAtInfPlace_iff τ.1] using hcurve.2 τ.1 τ.2
  have hb_neg (τ : I) : realEmb τ.1 D.b < 0 := lt_of_le_of_ne (hle τ).2 ((map_ne_zero _).mpr D.hb)
  have ha_neg (τ : I) : realEmb τ.1 D.a < 0 := lt_of_le_of_ne (hle τ).1 ((map_ne_zero _).mpr D.ha)
  have hEmb (τ : InfinitePlace F) (y : F) : τ.embedding y = (realEmb τ y : ℂ) :=
    (InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ) y).symm
  have hmat (τ : I) : ∃ α β : ℂ,
      (D.toGL2Complex τ.1 γ).val = !![α, (realEmb τ.1 D.b : ℂ) * β; conj β, conj α] ∧
      Complex.normSq α - realEmb τ.1 D.b * Complex.normSq β = realEmb τ.1 (D.nrd γ.val) ∧
      (D.toGL2Complex τ.1 γ).det.val = (realEmb τ.1 (D.nrd γ.val) : ℂ) := by
    let s : ℂ := (IsAlgClosed.exists_pow_nat_eq (τ.1.embedding D.a) two_pos).choose
    have hs2 : s ^ 2 = τ.1.embedding D.a := (IsAlgClosed.exists_pow_nat_eq (τ.1.embedding D.a) two_pos).choose_spec
    have hs_conj : conj s = -s := by
      have hsq : (conj s) ^ 2 = s ^ 2 := by rw [← map_pow, hs2, hEmb τ.1 D.a, Complex.conj_ofReal]
      rcases mul_eq_zero.mp (show (conj s - s) * (conj s + s) = 0 by linear_combination hsq) with h | h
      · exfalso
        have hsreal : s = (s.re : ℂ) := Complex.ext rfl (Complex.conj_eq_iff_im.mp (sub_eq_zero.mp h))
        have hre2 : s.re ^ 2 = realEmb τ.1 D.a := Complex.ofReal_injective (by rw [Complex.ofReal_pow, ← hsreal, hs2, hEmb])
        linarith [sq_nonneg s.re, ha_neg τ]
      · exact eq_neg_of_add_eq_zero_left h
    let α : ℂ := (realEmb τ.1 γ.val.re : ℂ) + s * (realEmb τ.1 γ.val.imI : ℂ)
    let β : ℂ := (realEmb τ.1 γ.val.imJ : ℂ) + s * (realEmb τ.1 γ.val.imK : ℂ)
    have hα : conj α = (realEmb τ.1 γ.val.re : ℂ) - s * (realEmb τ.1 γ.val.imI : ℂ) := by simp [α, hs_conj]; ring
    have hβ : conj β = (realEmb τ.1 γ.val.imJ : ℂ) - s * (realEmb τ.1 γ.val.imK : ℂ) := by simp [β, hs_conj]; ring
    have hM : (D.toGL2Complex τ.1 γ).val = !![α, (realEmb τ.1 D.b : ℂ) * β; conj β, conj α] := by
      ext i j; fin_cases i <;> fin_cases j
      · change τ.1.embedding γ.val.re + s * τ.1.embedding γ.val.imI = α; simp [hEmb, α]
      · change τ.1.embedding D.b * (τ.1.embedding γ.val.imJ + s * τ.1.embedding γ.val.imK) = (realEmb τ.1 D.b : ℂ) * β; simp [hEmb, β]
      · change τ.1.embedding γ.val.imJ - s * τ.1.embedding γ.val.imK = conj β; simp [hEmb, hβ]
      · change τ.1.embedding γ.val.re - s * τ.1.embedding γ.val.imI = conj α; simp [hEmb, hα]
    have hnrd_C : ((Complex.normSq α - realEmb τ.1 D.b * Complex.normSq β : ℝ) : ℂ) = (realEmb τ.1 (D.nrd γ.val) : ℂ) := by
      have hna : α * conj α = (Complex.normSq α : ℂ) := Complex.mul_conj α
      have hnb : β * conj β = (Complex.normSq β : ℂ) := Complex.mul_conj β
      have hs2' : s ^ 2 = (realEmb τ.1 D.a : ℂ) := hs2.trans (hEmb τ.1 D.a)
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, ← hna, ← hnb]; rw [hα, hβ]
      simp only [α, β, QuatAlg.nrd, quatNrd, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
        QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
        QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, map_add, map_sub, map_mul, map_neg, zero_mul, add_zero]
      push_cast; linear_combination (-(realEmb τ.1 γ.val.imI : ℂ) ^ 2 + (realEmb τ.1 D.b : ℂ) * (realEmb τ.1 γ.val.imK : ℂ) ^ 2) * hs2'
    refine ⟨α, β, hM, Complex.ofReal_injective hnrd_C, ?_⟩
    change Matrix.det (D.toGL2Complex τ.1 γ).val = (realEmb τ.1 (D.nrd γ.val) : ℂ)
    rw [hM, Matrix.det_fin_two]
    calc α * conj α - (realEmb τ.1 D.b : ℂ) * β * conj β
        = ((Complex.normSq α : ℂ) - (realEmb τ.1 D.b : ℂ) * (Complex.normSq β : ℂ)) := by rw [← Complex.mul_conj α, ← Complex.mul_conj β]; ring
      _ = (realEmb τ.1 (D.nrd γ.val) : ℂ) := by push_cast at hnrd_C; exact hnrd_C
  choose α β hM hnrd hdet using hmat
  have hnrd_pos (τ : I) : 0 < realEmb τ.1 (D.nrd γ.val) := nrd_pos_of_ramInfPlace D τ.1 (hcurve.2 τ.1 τ.2) γ.ne_zero
  have hnrd_ne (τ : I) : (realEmb τ.1 (D.nrd γ.val) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hnrd_pos τ).ne'
  let D_det : ℂ := ∏ τ : I, (D.toGL2Complex τ.1 γ).det.val ^ w.detPow τ.1
  have hD_det : conj D_det * D_det = ∏ τ : I, (realEmb τ.1 (D.nrd γ.val) : ℂ) ^ (2 * w.detPow τ.1) := by
    simp only [D_det, hdet, map_prod, map_zpow₀, Complex.conj_ofReal, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun τ _ ↦ by rw [← zpow_add₀ (hnrd_ne τ), two_mul]
  have hrep (x : IndefWeightSpace F τ₀ w) (idx : ∀ τ : I, Fin (w.k τ.1 - 2 + 1)) :
      D.indefWeightRep τ₀ w γ x idx =
        D_det * ∑ idx' : ∀ τ : I, Fin (w.k τ.1 - 2 + 1),
          (∏ τ : I, symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val (idx τ) (idx' τ)) * x idx' := by
    change (∑ idx', D_det * (∏ τ : I, symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val (idx τ) (idx' τ)) * x idx') = _
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun idx' _ ↦ by ring
  simp only [indefWeightInner, hrep]
  have hexp :
      (∑ idx : ∀ τ : I, Fin (w.k τ.1 - 2 + 1), (indefWeightDiag D τ₀ w idx : ℂ) *
          conj (D_det * ∑ idx₁, (∏ τ : I, symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val (idx τ) (idx₁ τ)) * u idx₁) *
          (D_det * ∑ idx₂, (∏ τ : I, symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val (idx τ) (idx₂ τ)) * v idx₂)) =
      (conj D_det * D_det) *
        ∑ idx₁ : ∀ τ : I, Fin (w.k τ.1 - 2 + 1), ∑ idx₂ : ∀ τ : I, Fin (w.k τ.1 - 2 + 1), conj (u idx₁) * v idx₂ *
        ∑ idx : ∀ τ : I, Fin (w.k τ.1 - 2 + 1), ∏ τ : I,
          (((Nat.choose (w.k τ.1 - 2) (idx τ).1 : ℝ)⁻¹ * |realEmb τ.1 D.b| ^ (idx τ).1 : ℝ) : ℂ) *
            conj (symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val (idx τ) (idx₁ τ)) *
            symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val (idx τ) (idx₂ τ) := by
    simp only [map_mul, map_sum, map_prod, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]; enter [2, idx₁]; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun idx₁ _ ↦ Finset.sum_congr rfl fun idx₂ _ ↦ ?_
    simp only [indefWeightDiag, Complex.ofReal_prod]
    conv_rhs => rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  rw [hexp, hD_det]
  have hinner (idx₁ idx₂ : ∀ τ : I, Fin (w.k τ.1 - 2 + 1)) :
      (∑ idx : ∀ τ : I, Fin (w.k τ.1 - 2 + 1), ∏ τ : I,
        (((Nat.choose (w.k τ.1 - 2) (idx τ).1 : ℝ)⁻¹ * |realEmb τ.1 D.b| ^ (idx τ).1 : ℝ) : ℂ) *
          conj (symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val (idx τ) (idx₁ τ)) *
          symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val (idx τ) (idx₂ τ)) =
      (∏ τ : I, (realEmb τ.1 (D.nrd γ.val) : ℂ) ^ (w.k τ.1 - 2)) *
        (if idx₁ = idx₂ then (indefWeightDiag D τ₀ w idx₁ : ℂ) else 0) := by
    rw [← Fintype.prod_sum (f := fun (τ : I) (i : Fin (w.k τ.1 - 2 + 1)) ↦
      (((Nat.choose (w.k τ.1 - 2) i.1 : ℝ)⁻¹ * |realEmb τ.1 D.b| ^ i.1 : ℝ) : ℂ) *
        conj (symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val i (idx₁ τ)) *
        symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val i (idx₂ τ))]
    have hτ (τ : I) :
        (∑ i : Fin (w.k τ.1 - 2 + 1), (((Nat.choose (w.k τ.1 - 2) i.1 : ℝ)⁻¹ * |realEmb τ.1 D.b| ^ i.1 : ℝ) : ℂ) *
            conj (symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val i (idx₁ τ)) *
            symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val i (idx₂ τ)) =
        (realEmb τ.1 (D.nrd γ.val) : ℂ) ^ (w.k τ.1 - 2) *
          (if idx₁ τ = idx₂ τ then
            (((Nat.choose (w.k τ.1 - 2) (idx₁ τ).1 : ℝ)⁻¹ * |realEmb τ.1 D.b| ^ (idx₁ τ).1 : ℝ) : ℂ) else 0) := by
      rw [hM τ]; simpa [hnrd τ] using symMatrix_hermitian_unitary (w.k τ.1 - 2) (hb_neg τ) (α τ) (β τ) (idx₁ τ) (idx₂ τ)
    simp_rw [hτ, Finset.prod_mul_distrib]; congr 1
    by_cases hij : idx₁ = idx₂
    · subst hij; simp [indefWeightDiag, Complex.ofReal_prod]; rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      obtain ⟨τ, hτ'⟩ := Function.ne_iff.mp hij
      exact Finset.prod_eq_zero (Finset.mem_univ τ) (ite_eq_right_iff.mpr fun h ↦ absurd h hτ')
  simp_rw [hinner]
  have hcollapse :
      (∑ idx₁, ∑ idx₂, conj (u idx₁) * v idx₂ *
        ((∏ τ : I, (realEmb τ.1 (D.nrd γ.val) : ℂ) ^ (w.k τ.1 - 2)) *
          if idx₁ = idx₂ then (indefWeightDiag D τ₀ w idx₁ : ℂ) else 0)) =
      (∏ τ : I, (realEmb τ.1 (D.nrd γ.val) : ℂ) ^ (w.k τ.1 - 2)) *
        ∑ idx₁, (indefWeightDiag D τ₀ w idx₁ : ℂ) * conj (u idx₁) * v idx₁ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx₁ _ ↦ ?_
    rw [Finset.sum_eq_single idx₁ (fun idx₂ _ hne ↦ by simp [Ne.symm hne])
      (fun h ↦ absurd (Finset.mem_univ idx₁) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ring
  rw [hcollapse, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1; simp only [indefWeightScale, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [abs_of_pos (hnrd_pos τ), Complex.ofReal_zpow,
    ← zpow_natCast ((realEmb τ.1 (D.nrd γ.val) : ℂ)) (w.k τ.1 - 2), ← zpow_add₀ (hnrd_ne τ),
    Int.ofNat_sub (hw τ.1), Nat.cast_ofNat]


end Lib.HilbertGalois
