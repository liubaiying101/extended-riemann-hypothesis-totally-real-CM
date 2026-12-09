module

public import Lib.HilbertGalois.Quaternion.GL2RealHypCoords
public import Lib.HilbertGalois.Quaternion.IndefWeightInner
public import Lib.HilbertGalois.Quaternion.QuatToroidalCentralizer
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.DefiniteStab
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix NNReal nonZeroDivisors NumberField

namespace Lib.HilbertGalois.ITF

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Elliptic angle `θ ∈ (0, π)` of `δ ∈ Dˣ(F)` at a split infinite place `τ₀` with
`IsIndefElliptic D τ₀ δ`. -/
def indefEllAngle (D : QuatAlg F) (τ₀ : InfinitePlace F) (δ : D.Carrierˣ) : ℝ :=
  Real.arccos (realEmb τ₀ (D.trd δ.val) / (2 * Real.sqrt (realEmb τ₀ (D.nrd δ.val))))

/-- General-weight elliptic orbital term for a `Dˣ(F)`-conjugacy class
`c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)` on an indefinite Shimura curve
(invariant under `δ ↦ δ * a` for `a ∈ D.centerUnitsIn K` and matching `IndefOrbitalMatch`). -/
def indefOrbitalTerm (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (K : Subgroup D.QuatAdelic) (φ : D.QuatAdelic → ℂ)
    (c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)) : ℂ :=
  let δ : D.Carrierˣ := c.out.out
  if IsIndefElliptic D τ₀ δ then
    (((realEmb τ₀ (D.nrd δ.val) : ℝ) ^ (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) : ℝ) : ℂ) *
      (ellOrbital1D (w.k τ₀) (indefEllAngle D τ₀ δ) +
        ellOrbital1D (w.k τ₀) (-indefEllAngle D τ₀ δ)) *
      LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w δ) *
      ∑' q : Quotient (quatEllDoubleCosetSetoid D K δ),
        ((quatEllStabCard D K δ q.out : ℂ)⁻¹) * φ (q.out⁻¹ * D.diagEmb δ * q.out)
  else 0

/-- General-weight **Indefinite Shimura-Curve Elliptic Trace Formula**: for any
`D.IsIndefiniteCurveQuat τ₀`, `[F : ℚ] ≥ 2`, `w` with `3 ≤ w.k τ₀`, `∀ τ, 2 ≤ w.k τ`, constant
central weight `2 detPow + k = k₀`, compact open `K`, and test function `φ` supported off
`D.centerUnits`, `Tr(indefConvLin D τ₀ w K φ | IndefQuatForms D τ₀ hsplit w K)` equals the finite
sum of `indefOrbitalTerm` over `ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)`. -/
lemma toGL2Real_det_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (γ : D.Carrierˣ) :
    ((D.toGL2Real τ₀ hsplit γ).det : ℝ) = realEmb τ₀ (D.nrd γ.val) := by
  change ((Classical.choice hsplit) (quatMap (realEmb τ₀) γ.val)).det = _
  rw [algEquiv_det_eq_quatNrd']; simp [QuatAlg.nrd, quatNrd, quatMap]

omit [IsTotallyReal F] in
lemma trd_conj_eq (D : QuatAlg F) (g δ : D.Carrierˣ) :
    D.trd (g * δ * g⁻¹).val = D.trd δ.val := by
  have htr_c (x y : D.Carrier) : D.trd (x * y) = D.trd (y * x) := by simp [QuatAlg.trd, quatTrd]; ring
  change D.trd (g.val * δ.val * g.inv) = _; rw [htr_c (g.val * δ.val) g.inv, ← mul_assoc, g.inv_val, one_mul]

omit [NumberField F] [IsTotallyReal F] in
lemma nrd_conj_eq (D : QuatAlg F) (g δ : D.Carrierˣ) :
    D.nrd (g * δ * g⁻¹).val = D.nrd δ.val := by
  change D.nrd (g.val * δ.val * g.inv) = _
  rw [map_mul, map_mul, mul_comm (D.nrd g.val * D.nrd δ.val), ← mul_assoc, ← map_mul, g.inv_val, map_one, one_mul]

omit [IsTotallyReal F] in
lemma diagEmb_centerUnitsHom_comm (D : QuatAlg F) (a : Fˣ) (x : D.QuatAdelic) :
    x * D.diagEmb (D.centerUnitsHom a) = D.diagEmb (D.centerUnitsHom a) * x := by
  apply Units.ext
  have hcoe : (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing) =
      algebraMap (New.𝔸f F) D.AdelicRing (algebraMap F (New.𝔸f F) (a : F)) := by
    apply QuaternionAlgebra.ext <;> simp [QuatAlg.diagEmb, QuatAlg.centerUnitsHom, quatMap]
  change x.val * (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing) =
    (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing) * x.val
  rw [hcoe, Algebra.commutes]

omit [NumberField F] in
lemma toGL2Real_centerUnits' (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (a : Fˣ) :
    D.toGL2Real τ₀ hsplit (D.centerUnitsHom a) =
      Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.mk0 (realEmb τ₀ (a : F)) ((map_ne_zero _).mpr a.ne_zero)) := by
  apply Units.ext; ext i j
  have h1 : quatMap (realEmb τ₀) (D.centerUnitsHom a).val =
      algebraMap ℝ (D.atInfPlace τ₀) (realEmb τ₀ (a : F)) := by
    apply QuaternionAlgebra.ext <;> simp [QuatAlg.centerUnitsHom, quatMap]
  change (Classical.choice hsplit (quatMap (realEmb τ₀) (D.centerUnitsHom a).val)) i j = _
  rw [h1, (Classical.choice hsplit).commutes, Matrix.algebraMap_eq_diagonal,
    Matrix.GeneralLinearGroup.coe_scalar]
  simp [Matrix.diagonal_apply]

lemma isIndefElliptic_conj_iff (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) {δ₁ δ₂ : D.Carrierˣ}
    (h : ConjClasses.mk (QuotientGroup.mk δ₁ : D.Carrierˣ ⧸ D.centerUnitsIn K) =
      ConjClasses.mk (QuotientGroup.mk δ₂)) :
    IsIndefElliptic D τ₀ δ₁ ↔ IsIndefElliptic D τ₀ δ₂ := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at h
  obtain ⟨gq, hgq⟩ := h; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective gq
  have hz : δ₂⁻¹ * (g * δ₁ * g⁻¹) ∈ D.centerUnitsIn K :=
    QuotientGroup.eq.mp (by simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hgq.symm)
  obtain ⟨a, ha⟩ := hz.1
  have hgd : g * δ₁ * g⁻¹ = D.centerUnitsHom a * δ₂ := by
    have h1 : δ₂ * (δ₂⁻¹ * (g * δ₁ * g⁻¹)) = δ₂ * D.centerUnitsHom a := by rw [ha]
    rw [mul_inv_cancel_left] at h1; rw [h1]; apply Units.ext
    change δ₂.val * algebraMap F D.Carrier a.val = algebraMap F D.Carrier a.val * δ₂.val
    exact (Algebra.commutes a.val δ₂.val).symm
  have htr : D.trd δ₁.val = (a : F) * D.trd δ₂.val := by
    rw [← trd_conj_eq D g δ₁, hgd]; change D.trd (algebraMap F D.Carrier a.val * δ₂.val) = _
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; simp [QuatAlg.trd, quatTrd]
  have hnrd : D.nrd δ₁.val = (a : F) ^ 2 * D.nrd δ₂.val := by
    rw [← nrd_conj_eq D g δ₁, hgd]; change D.nrd (algebraMap F D.Carrier a.val * δ₂.val) = _
    rw [map_mul, show D.nrd (algebraMap F D.Carrier a.val) = (a : F) ^ 2 by simp [QuatAlg.nrd, quatNrd, sq]]
  have ha0 : 0 < (realEmb τ₀ (a : F)) ^ 2 := sq_pos_of_ne_zero ((map_ne_zero _).mpr a.ne_zero)
  refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩ <;> dsimp [IsIndefElliptic] at *
  · rw [htr, hnrd, map_mul, map_mul, map_pow, mul_pow] at h₁; nlinarith [ha0]
  · rw [htr, hnrd, map_mul, map_mul, map_pow, mul_pow]; nlinarith [ha0]

lemma indefBergmanDiagTerm_eq_bergmanDiag1D (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (φ : D.QuatAdelic → ℂ)
    (q : D.QuatAdelic) (γ : D.plusGroup τ₀) (z : UpperHalfPlane) :
    indefBergmanDiagTerm D τ₀ hsplit w φ q γ z =
      φ (q⁻¹ * D.diagEmb γ.1 * q) *
        LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ.1) *
        (((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ) *
        (((realEmb τ₀ (D.nrd γ.1.val) : ℝ) ^ (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) : ℝ) : ℂ) *
        bergmanDiag1D (w.k τ₀) (D.toGL2Real τ₀ hsplit γ.1) z := by
  let g := D.toGL2Real τ₀ hsplit γ.1
  let d := realEmb τ₀ (D.nrd γ.1.val)
  have hd_pos : 0 < d := γ.2
  have hg_det : (g.det : ℝ) = d := toGL2Real_det_eq D τ₀ hsplit γ.1
  have hpow : ((d : ℂ) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1)) =
      (((d ^ (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) : ℝ) : ℂ)) *
        conj (((d ^ ((w.k τ₀ : ℝ) / 2) : ℝ) : ℂ)) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.rpow_add hd_pos,
      ← Complex.ofReal_zpow]
    congr 1
    rw [show (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) + (w.k τ₀ : ℝ) / 2 =
        (((w.k τ₀ : ℤ) + w.detPow τ₀ - 1 : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_intCast]
  simp only [indefBergmanDiagTerm, bergmanDiag1D, g, d, hg_det, hpow, map_mul]
  ring

lemma indefBergmanDiagTerm_mul_center (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    (hZ : IndefCentralCompat D τ₀ w K) {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    (q : D.QuatAdelic) (γ : D.plusGroup τ₀) (z : D.indefCenterUnitsIn τ₀ K)
    (w_uhp : UpperHalfPlane) :
    indefBergmanDiagTerm D τ₀ hsplit w φ q (γ * z.1) w_uhp =
      indefBergmanDiagTerm D τ₀ hsplit w φ q γ w_uhp := by
  obtain ⟨a, ha⟩ := z.2.1
  have hza : z.1.1 = D.centerUnitsHom a := ha.symm
  have ha_mem : D.centerUnitsHom a ∈ D.centerUnitsIn K := ha ▸ z.2
  have hz_K : D.diagEmb (D.centerUnitsHom a) ∈ K := ha_mem.2
  have hφ_eq : φ (q⁻¹ * D.diagEmb (γ * z.1).1 * q) = φ (q⁻¹ * D.diagEmb γ.1 * q) := by
    have heq : q⁻¹ * D.diagEmb (γ.1 * z.1.1) * q = (q⁻¹ * D.diagEmb γ.1 * q) * D.diagEmb (D.centerUnitsHom a) := by
      calc q⁻¹ * D.diagEmb (γ.1 * z.1.1) * q
          = q⁻¹ * D.diagEmb γ.1 * (D.diagEmb (D.centerUnitsHom a) * q) := by rw [map_mul, hza]; group
        _ = q⁻¹ * D.diagEmb γ.1 * (q * D.diagEmb (D.centerUnitsHom a)) := by rw [← diagEmb_centerUnitsHom_comm D a q]
        _ = (q⁻¹ * D.diagEmb γ.1 * q) * D.diagEmb (D.centerUnitsHom a) := by group
    change φ (q⁻¹ * D.diagEmb (γ.1 * z.1.1) * q) = _; rw [heq, hφ.2.1 _ hz_K]
  have hrep_eq : LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w (γ * z.1).1) =
      ((realEmb τ₀ (a : F) : ℂ) ^ ((2 : ℤ) - 2 * w.detPow τ₀ - (w.k τ₀ : ℤ))) *
        LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ.1) := by
    change LinearMap.trace ℂ _ (D.indefWeightRep τ₀ w (γ.1 * z.1.1)) = _
    have hmul : D.indefWeightRep τ₀ w (γ.1 * D.centerUnitsHom a) =
        ((realEmb τ₀ (a : F) : ℂ) ^ ((2 : ℤ) - 2 * w.detPow τ₀ - (w.k τ₀ : ℤ))) • D.indefWeightRep τ₀ w γ.1 := by
      rw [map_mul, ← hZ a ha_mem]
      change D.indefWeightRep τ₀ w γ.1 ∘ₗ _ = _
      rw [LinearMap.comp_smul, LinearMap.comp_id]
    rw [hza, hmul, map_smul, smul_eq_mul]
  have ha_ne : realEmb τ₀ (a : F) ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  have ha_C_ne : (realEmb τ₀ (a : F) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_ne
  have hnrd_a : D.nrd (D.centerUnitsHom a).val = (a : F) ^ 2 := by
    simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq]
  have hdet_eq : ((realEmb τ₀ (D.nrd (γ * z.1).1.val) : ℂ) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1)) =
      ((realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1)) *
        ((realEmb τ₀ (a : F) : ℂ) ^ (2 * (w.k τ₀ : ℤ) + 2 * w.detPow τ₀ - 2)) := by
    change ((realEmb τ₀ (D.nrd (γ.1.val * z.1.1.val)) : ℂ) ^ _) = _
    rw [map_mul, hza, hnrd_a, map_mul, map_pow, Complex.ofReal_mul, Complex.ofReal_pow,
      mul_zpow, ← zpow_natCast (realEmb τ₀ (a : F) : ℂ) 2, ← zpow_mul]
    congr 1; congr 1; ring
  have hsc : D.toGL2Real τ₀ hsplit (γ * z.1).1 =
      D.toGL2Real τ₀ hsplit γ.1 *
        Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (realEmb τ₀ (a : F)) ha_ne) := by
    change D.toGL2Real τ₀ hsplit (γ.1 * z.1.1) = _
    rw [map_mul, hza, toGL2Real_centerUnits']
  have hsmul_eq : D.toGL2Real τ₀ hsplit (γ * z.1).1 • w_uhp = D.toGL2Real τ₀ hsplit γ.1 • w_uhp := by
    rw [hsc, mul_smul, UpperHalfPlane.glScalar_smul]
  have hden_eq : UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit (γ * z.1).1) w_uhp =
      (realEmb τ₀ (a : F) : ℂ) * UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.1) w_uhp := by
    rw [hsc]; simp [UpperHalfPlane.denom, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.GeneralLinearGroup.coe_scalar]; ring
  have hconj_den : conj ((UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit (γ * z.1).1) w_uhp) ^ (-(w.k τ₀ : ℤ))) =
      ((realEmb τ₀ (a : F) : ℂ) ^ (-(w.k τ₀ : ℤ))) *
        conj ((UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.1) w_uhp) ^ (-(w.k τ₀ : ℤ))) := by
    rw [hden_eq, mul_zpow, map_mul, map_zpow₀, Complex.conj_ofReal]
  simp only [indefBergmanDiagTerm, hφ_eq, hrep_eq, hdet_eq, hsmul_eq, hconj_den]
  have hcancel : (realEmb τ₀ (a : F) : ℂ) ^ ((2 : ℤ) - 2 * w.detPow τ₀ - (w.k τ₀ : ℤ)) *
      (realEmb τ₀ (a : F) : ℂ) ^ (2 * (w.k τ₀ : ℤ) + 2 * w.detPow τ₀ - 2) *
      (realEmb τ₀ (a : F) : ℂ) ^ (-(w.k τ₀ : ℤ)) = 1 := by
    rw [← zpow_add₀ ha_C_ne, ← zpow_add₀ ha_C_ne,
      show ((2 : ℤ) - 2 * w.detPow τ₀ - (w.k τ₀ : ℤ)) + (2 * (w.k τ₀ : ℤ) + 2 * w.detPow τ₀ - 2) +
        (-(w.k τ₀ : ℤ)) = 0 by ring, zpow_zero]
  linear_combination hcancel * (φ (q⁻¹ * D.diagEmb γ.1 * q) *
    LinearMap.trace ℂ _ (D.indefWeightRep τ₀ w γ.1) * (((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ) *
    ((realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1)) *
    conj (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.1) w_uhp ^ (-(w.k τ₀ : ℤ))) *
    bergmanFactor1D (w.k τ₀) w_uhp (D.toGL2Real τ₀ hsplit γ.1 • w_uhp) *
    ((w_uhp.im : ℝ) ^ (w.k τ₀) : ℂ))

lemma indefBergmanDiagTerm_conj_smul (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) (q : D.QuatAdelic)
    {δ : D.plusGroup τ₀} (hδ : δ ∈ D.indefCosetStab τ₀ K q) (γ : D.plusGroup τ₀)
    (z : UpperHalfPlane) :
    indefBergmanDiagTerm D τ₀ hsplit w φ q (δ * γ * δ⁻¹)
      ((D.toGL2Real τ₀ hsplit δ.1) • z) =
      indefBergmanDiagTerm D τ₀ hsplit w φ q γ z := by
  have hδK : q⁻¹ * D.diagEmb δ.1 * q ∈ K := by
    obtain ⟨k, hk, hkeq⟩ := hδ
    have : q⁻¹ * D.diagEmb δ.1 * q = k := by
      have hk' : q * k * q⁻¹ = D.diagEmb δ.1 := hkeq
      rw [← hk']; group
    rwa [this]
  have hφ_eq : φ (q⁻¹ * D.diagEmb (δ * γ * δ⁻¹).1 * q) = φ (q⁻¹ * D.diagEmb γ.1 * q) := by
    have heq : q⁻¹ * D.diagEmb (δ * γ * δ⁻¹).1 * q =
        (q⁻¹ * D.diagEmb δ.1 * q) * (q⁻¹ * D.diagEmb γ.1 * q) * (q⁻¹ * D.diagEmb δ.1 * q)⁻¹ := by
      change q⁻¹ * D.diagEmb (δ.1 * γ.1 * δ.1⁻¹) * q = _
      simp only [map_mul, map_inv]; group
    rw [heq, hφ.2.1 _ (K.inv_mem hδK), hφ.1 _ hδK]
  have hrep_eq : LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w (δ * γ * δ⁻¹).1) =
      LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ.1) := by
    change LinearMap.trace ℂ _ (D.indefWeightRep τ₀ w (δ.1 * γ.1 * δ.1⁻¹)) = _
    simp only [map_mul]
    rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hnrd_eq : realEmb τ₀ (D.nrd (δ * γ * δ⁻¹).1.val) = realEmb τ₀ (D.nrd γ.1.val) := by
    change realEmb τ₀ (D.nrd (δ.1 * γ.1 * δ.1⁻¹).val) = _
    rw [nrd_conj_eq]
  have hberg : bergmanDiag1D (w.k τ₀) (D.toGL2Real τ₀ hsplit (δ * γ * δ⁻¹).1)
      ((D.toGL2Real τ₀ hsplit δ.1) • z) =
      bergmanDiag1D (w.k τ₀) (D.toGL2Real τ₀ hsplit γ.1) z := by
    have hconj : D.toGL2Real τ₀ hsplit δ.1 * D.toGL2Real τ₀ hsplit γ.1 *
        (D.toGL2Real τ₀ hsplit δ.1)⁻¹ = D.toGL2Real τ₀ hsplit (δ * γ * δ⁻¹).1 := by
      change _ = D.toGL2Real τ₀ hsplit (δ.1 * γ.1 * δ.1⁻¹)
      simp only [map_mul]
      rfl
    have h1 := bergmanDiag1D_conj_smul (w.k τ₀)
      (by rw [toGL2Real_det_eq]; exact γ.2)
      (by rw [toGL2Real_det_eq]; exact δ.2)
      hconj ((D.toGL2Real τ₀ hsplit δ.1) • z)
    rw [inv_smul_smul] at h1
    exact h1.symm
  rw [indefBergmanDiagTerm_eq_bergmanDiag1D, indefBergmanDiagTerm_eq_bergmanDiag1D,
    hφ_eq, hrep_eq, hnrd_eq, hberg]

abbrev indefProjGamma' (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) (q : D.QuatAdelic) : Type _ :=
  D.indefCosetStab τ₀ K q ⧸ (D.indefCenterUnitsIn τ₀ K).subgroupOf (D.indefCosetStab τ₀ K q)

instance instNormal_indefCenterUnitsIn_subgroupOf' (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) (q : D.QuatAdelic) :
    ((D.indefCenterUnitsIn τ₀ K).subgroupOf (D.indefCosetStab τ₀ K q)).Normal :=
  Subgroup.Normal.subgroupOf (D.instNormal_indefCenterUnitsIn τ₀ K) _

@[instance_reducible]
def indefProjGammaAction' (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (K : Subgroup D.QuatAdelic) (q : D.QuatAdelic) :
    MulAction (indefProjGamma' D τ₀ K q) UpperHalfPlane where
  smul δ z := Quotient.liftOn' δ (fun γ : D.indefCosetStab τ₀ K q ↦
      (D.toGL2Real τ₀ hsplit γ.1.1) • z) fun γ₁ γ₂ h ↦ by
    have hmem : ((γ₁⁻¹ * γ₂).1 : D.plusGroup τ₀) ∈ D.indefCenterUnitsIn τ₀ K :=
      Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h)
    obtain ⟨a, ha⟩ := hmem.1
    have hγ₂ : γ₂.1.1 = γ₁.1.1 * D.centerUnitsHom a := by
      have h1 : γ₂.1.1 = γ₁.1.1 * ((D.plusGroup τ₀).subtype (γ₁⁻¹ * γ₂).1) := by
        change γ₂.1.1 = γ₁.1.1 * (γ₁.1⁻¹ * γ₂.1).1; simp
      rwa [← ha] at h1
    rw [hγ₂, map_mul, mul_smul, toGL2Real_centerUnits', UpperHalfPlane.glScalar_smul]
  one_smul z := by change (D.toGL2Real τ₀ hsplit 1) • z = z; simp
  mul_smul δ₁ δ₂ z := QuotientGroup.induction_on δ₁ fun γ₁ ↦
    QuotientGroup.induction_on δ₂ fun γ₂ ↦ by
      change (D.toGL2Real τ₀ hsplit (γ₁.1.1 * γ₂.1.1)) • z = _
      rw [map_mul, mul_smul]; rfl

lemma indefProjGamma_smul_mk' (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (K : Subgroup D.QuatAdelic) (q : D.QuatAdelic)
    (γ : D.indefCosetStab τ₀ K q) (z : UpperHalfPlane) :
    let _ := indefProjGammaAction' D τ₀ hsplit K q
    (QuotientGroup.mk γ : indefProjGamma' D τ₀ K q) • z = (D.toGL2Real τ₀ hsplit γ.1.1) • z := rfl

lemma indefProjGamma_smul_out' (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (K : Subgroup D.QuatAdelic) (q : D.QuatAdelic)
    (δ : indefProjGamma' D τ₀ K q) (z : UpperHalfPlane) :
    let _ := indefProjGammaAction' D τ₀ hsplit K q
    δ • z = (D.toGL2Real τ₀ hsplit δ.out.1.1) • z := by
  let _ := indefProjGammaAction' D τ₀ hsplit K q
  dsimp only
  conv_lhs => arg 1; rw [← QuotientGroup.out_eq' δ]
  exact indefProjGamma_smul_mk' D τ₀ hsplit K q δ.out z

lemma indef_trichotomy (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) (hg : 2 ≤ Module.finrank ℚ F) (γ : D.plusGroup τ₀) :
    γ.1 ∈ D.centerUnits ∨ IsIndefElliptic D τ₀ γ.1 ∨
      4 * realEmb τ₀ (D.nrd γ.1.val) < (realEmb τ₀ (D.trd γ.1.val)) ^ 2 := by
  by_cases hc : γ.1 ∈ D.centerUnits
  · exact Or.inl hc
  · obtain ⟨τ₁, _, hram⟩ := exists_ramInfPlace_ne D τ₀ hcurve hg
    have hne : (D.trd γ.1.val) ^ 2 ≠ 4 * D.nrd γ.1.val :=
      no_unipotent_of_ramInfPlace D ⟨τ₁, hram⟩ hc
    have hne_r : (realEmb τ₀ (D.trd γ.1.val)) ^ 2 ≠ 4 * realEmb τ₀ (D.nrd γ.1.val) := fun h ↦ hne <|
      (realEmb τ₀).injective (by simpa [map_pow, map_mul, map_ofNat] using h)
    rcases lt_or_gt_of_ne hne_r with hlt | hgt
    · exact Or.inr (Or.inl hlt)
    · exact Or.inr (Or.inr hgt)

lemma indefCosetStab_nrd_prod_eq_one' (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) (K : Subgroup D.QuatAdelic)
    (hcpt : IsCompact (K : Set D.QuatAdelic)) {q : D.QuatAdelic}
    {γ : D.plusGroup τ₀} (hγ : γ ∈ D.indefCosetStab τ₀ K q) :
    ∏ τ : InfinitePlace F, realEmb τ (D.nrd γ.1.val) = 1 := by
  let _ := isTopologicalRing_adelicRing D
  let K_q : Subgroup D.QuatAdelic := K.map (MulAut.conj q).toMonoidHom
  have hcpt_Kq : IsCompact (K_q : Set D.QuatAdelic) := by
    have : (K_q : Set D.QuatAdelic) = (fun x ↦ q * x * q⁻¹) '' (K : Set D.QuatAdelic) := by
      ext x; simp [K_q, MulAut.conj_apply]
    rw [this]; exact hcpt.image (by fun_prop)
  have hfin : finIdeleNorm (D.adelicNrd (D.diagEmb γ.1)) = 1 :=
    finIdeleNorm_adelicNrd_eq_one_of_mem_compact D K_q hcpt_Kq hγ
  have hpos (τ : InfinitePlace F) : 0 < realEmb τ (D.nrd γ.1.val) := by
    by_cases hτ : τ = τ₀
    · exact hτ ▸ γ.2
    · exact nrd_pos_of_ramInfPlace D τ (hcurve.2 τ hτ) γ.1.ne_zero
  have hnrd0 : D.nrd γ.1.val ≠ 0 := fun h0 ↦ by
    have := hpos τ₀; rw [h0, map_zero] at this; exact lt_irrefl 0 this
  have hadelic : D.adelicNrd (D.diagEmb γ.1) = New.principalIdele (Units.mk0 (D.nrd γ.1.val) hnrd0) :=
    Units.ext (by change quatNrd (quatMap (algebraMap F (New.𝔸f F)) γ.1.val) = _; simp [QuatAlg.nrd, quatNrd, quatMap])
  have hpf := finIdeleNorm_principal_mul_norm (Units.mk0 (D.nrd γ.1.val) hnrd0)
  simp only [Units.val_mk0] at hpf
  rw [← hadelic, hfin, one_mul, ← prod_realEmb_eq_norm'] at hpf
  rwa [abs_of_pos (Finset.prod_pos fun τ _ ↦ hpos τ)] at hpf

end Lib.HilbertGalois.ITF
