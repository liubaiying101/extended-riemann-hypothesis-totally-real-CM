module

public import Lib.HilbertGalois.Carayol.CarayolFiberCoincidence
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoCanonIso
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoChartCoord
import Lib.HilbertGalois.Carayol.CarayolKugaSatoChartGauge
import Lib.HilbertGalois.Carayol.CarayolSimilEllipticScale
import Lib.HilbertGalois.Carayol.CarayolTangentCMAction
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero

/-!
# Matching the `G'` Orbit Representative with the Elliptic Datum (`CarayolKugaSatoChartMatch`)

Steps (b) and (d) of the `h_chart` field of `CarayolFiberCoincidencePkgE`. Let `o ∈ G'(ℚ)⁺` and
`γ ∈ Dˣ` satisfy the contract relation `a • ι(γ) = b • o⁻¹` (`a, b ∈ E`, `b ≠ 0`). Then

* `carayol_orbit_decomp`: `a ≠ 0`, `o⁻¹ = (a / b) • ι(γ)` and `o = (b / a) • ι(γ⁻¹)`,
* `carayolSimilActUHP_eq_inv_smul`: `o` acts on `ℍ` as `(toGL2Real γ)⁻¹`,
* `carayol_toGL2Real_eq_of_splitQuatToMat`: `toGL2Real γ = gℝ` if
  `splitQuatToMat (Classical.choice hsplit) ι(γ) = gℝ`,
* `carayolCanonRightMul_cm_eq`, `carayol_cm_rightMul_eq`, `carayolCanonRightMul_cm_fixed`:
  in the coordinates `T_z`, `carayolCanonRightMul o z ∘ CM(c)` is `X ↦ c' • (X * ι(γ))` with
  `c * a = c' * b`; at a fixed point it is `CM(c') ∘ carayolRightMulLin ι(γ)`,
* `carayolCanonRightMul_apply_split`, `carayolCanonRightMul_apply_ram`: the automorphy factor of
  `carayolCanonRightMul o z`.
-/

@[expose] public section

noncomputable section

open Complex UpperHalfPlane Matrix NumberField
open scoped Classical

namespace Lib.HilbertGalois.Carayol

section Match

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
  {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ} [Fact (d % 4 = 3)]
  [IsCMField (cmCompositum F d)]

/-- `splitQuatToMat` on `ι(x)`, `x ∈ D`, is the complexification of `e₀ (x ⊗ 1)`. -/
lemma carayol_splitQuatToMat_quatMap_real (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (x : D.Carrier) :
    splitQuatToMat F d e₀ (quatMap (algebraMap F (cmCompositum F d)) x) =
      (e₀ (quatMap (Lib.HilbertModularForms.realEmb τ₀) x)).map (algebraMap ℝ ℂ) := by
  rcases x with ⟨x₀, x₁, x₂, x₃⟩
  have hqr : quatMap (Lib.HilbertModularForms.realEmb τ₀) ⟨x₀, x₁, x₂, x₃⟩ =
      Lib.HilbertModularForms.realEmb τ₀ x₀ • (1 : D.atInfPlace τ₀) +
      Lib.HilbertModularForms.realEmb τ₀ x₁ • ⟨0, 1, 0, 0⟩ +
      Lib.HilbertModularForms.realEmb τ₀ x₂ • ⟨0, 0, 1, 0⟩ +
      Lib.HilbertModularForms.realEmb τ₀ x₃ • ⟨0, 0, 0, 1⟩ := by ext <;> simp [quatMap]
  have hc (r : F) : cmEmbAt F d τ₀ (algebraMap F (cmCompositum F d) r) =
      (Lib.HilbertModularForms.realEmb τ₀ r : ℂ) := (cmEmbAt_spec d τ₀).1 r
  rw [hqr, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  ext i j
  simp [splitQuatToMat, quatMap, hc]
  fin_cases i <;> fin_cases j <;> simp

/-- `toGL2Real γ = gℝ` if `splitQuatToMat (Classical.choice hsplit) ι(γ)` is the
complexification of `gℝ`. -/
lemma carayol_toGL2Real_eq_of_splitQuatToMat (hsplit : D.IsSplitAtInfPlace τ₀) (γ : D.Carrierˣ)
    (gℝ : GL (Fin 2) ℝ)
    (hq₀ : splitQuatToMat F d (Classical.choice hsplit)
      (quatMap (algebraMap F (cmCompositum F d)) γ.val) = gℝ.val.map (algebraMap ℝ ℂ)) :
    D.toGL2Real τ₀ hsplit γ = gℝ := by
  refine Units.ext (Matrix.map_injective (algebraMap ℝ ℂ).injective ?_)
  change (D.toGL2Real τ₀ hsplit γ).val.map (algebraMap ℝ ℂ) = gℝ.val.map (algebraMap ℝ ℂ)
  rw [← hq₀, carayol_splitQuatToMat_quatMap_real]
  rfl

omit [NumberField F] [IsTotallyReal F] [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] in
/-- From `a • ι(γ) = b • o⁻¹` with `b ≠ 0`: `a ≠ 0`, `o⁻¹ = (a / b) • ι(γ)` and
`o = (b / a) • ι(γ⁻¹)`. -/
lemma carayol_orbit_decomp {γ : D.Carrierˣ} {o : (carayolAlg D (cmCompositum F d))ˣ}
    {a b : cmCompositum F d} (hb : b ≠ 0)
    (hrel : a • quatMap (algebraMap F (cmCompositum F d)) γ.val =
      b • (o⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val) :
    a ≠ 0 ∧
      (o⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val =
        (a / b) • quatMap (algebraMap F (cmCompositum F d)) γ.val ∧
      o.val = (b / a) • quatMap (algebraMap F (cmCompositum F d)) (γ⁻¹ : D.Carrierˣ).val := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hrel
    exact (o⁻¹).ne_zero ((smul_eq_zero.mp hrel.symm).resolve_left hb)
  have hinv : (o⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val =
      (a / b) • quatMap (algebraMap F (cmCompositum F d)) γ.val := by
    rw [div_eq_inv_mul, mul_smul, hrel, smul_smul, inv_mul_cancel₀ hb, one_smul]
  refine ⟨ha, hinv, ?_⟩
  have hs : b / a * (a / b) = 1 := by field_simp
  have h1 : ((b / a) • quatMap (algebraMap F (cmCompositum F d)) (γ⁻¹ : D.Carrierˣ).val) *
      (o⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val = 1 := by
    rw [hinv, smul_mul_assoc, mul_smul_comm, smul_smul, hs, one_smul, ← map_mul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  calc o.val = (((b / a) • quatMap (algebraMap F (cmCompositum F d)) (γ⁻¹ : D.Carrierˣ).val) *
        (o⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val) * o.val := by rw [h1, one_mul]
    _ = _ := by rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

/-- If `a • ι(γ) = b • o⁻¹`, then `o` acts on `ℍ` as `(toGL2Real γ)⁻¹`. -/
theorem carayolSimilActUHP_eq_inv_smul (hsplit : D.IsSplitAtInfPlace τ₀)
    (o : carayolSimilRatPos D d) {γ : D.Carrierˣ} {a b : cmCompositum F d} (hb : b ≠ 0)
    (hrel : a • quatMap (algebraMap F (cmCompositum F d)) γ.val =
      b • (o.1⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val) (z : UpperHalfPlane) :
    carayolSimilActUHP τ₀ hsplit o z = (D.toGL2Real τ₀ hsplit γ)⁻¹ • z := by
  obtain ⟨ha, -, hval⟩ := carayol_orbit_decomp hb hrel
  have h := carayolSimilActUHP_eq τ₀ hsplit o (d₀ := γ⁻¹)
    (e := Units.mk0 (b / a) (div_ne_zero hb ha)) hval z
  rwa [map_inv] at h

/-- `carayolCanonRightMul` in the coordinates `T_z`. -/
lemma carayolCanonRightMul_eq_fwd (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (γ : carayolSimilRatPos D d) (z : UpperHalfPlane)
    (v : carayolTangentSpace F) :
    carayolCanonRightMul hindef hsplit d γ z v =
      carayolTanFwd τ₀ (carayolSimilActUHP τ₀ hsplit γ z) (fun τ ↦ carayolTanInv τ₀ z v τ *
        carayolRealEmb F d (Classical.choice hsplit)
          (γ.1⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val τ) := rfl

omit [IsCMField (cmCompositum F d)] in
/-- `carayolCMActionLin` in the coordinates `T_z`. -/
lemma carayolCMActionLin_eq_fwd (z : UpperHalfPlane) (c : 𝓞 (cmCompositum F d))
    (v : carayolTangentSpace F) :
    carayolCMActionLin τ₀ d z c v = carayolTanFwd τ₀ z
      (fun τ ↦ cmEmbAt F d τ (c : cmCompositum F d) • carayolTanInv τ₀ z v τ) := rfl

omit [IsCMField (cmCompositum F d)] in
/-- `carayolRightMulLin` in the coordinates `T_{z₀}`. -/
lemma carayolRightMulLin_eq_fwd (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (z₀ : UpperHalfPlane) (q : carayolAlg D (cmCompositum F d)) (gℝ : GL (Fin 2) ℝ)
    (hg : 0 < gℝ.det.val) (hfix : gℝ • z₀ = z₀)
    (hq₀ : splitQuatToMat F d e₀ q = gℝ.val.map (algebraMap ℝ ℂ)) (v : carayolTangentSpace F) :
    carayolRightMulLin d e₀ z₀ q gℝ hg hfix hq₀ v =
      carayolTanFwd τ₀ z₀ (fun τ ↦ carayolTanInv τ₀ z₀ v τ * carayolRealEmb F d e₀ q τ) := rfl

omit [IsCMField (cmCompositum F d)] in
/-- The CM action in coordinates is independent of the base point. -/
lemma carayolCMActionLin_indep (z z' : UpperHalfPlane) (c : 𝓞 (cmCompositum F d)) :
    carayolCMActionLin τ₀ d z c = carayolCMActionLin τ₀ d z' c := by
  refine LinearMap.ext fun v ↦ ?_
  ext τ i j
  change carayolCMActionFun τ₀ (fun _ ↦ -1) d z c v τ i j =
    carayolCMActionFun τ₀ (fun _ ↦ -1) d z' c v τ i j
  rw [carayolCMActionFun_apply_eq, carayolCMActionFun_apply_eq]

/-- **CM compatibility in coordinates**: if `a • ι(γ) = b • o⁻¹` and `c * a = c' * b`, then
`carayolCanonRightMul o z ∘ CM(c)` is `X ↦ c' • (X * ι(γ))` in the coordinates `T_z`,
`T_{o z}`. -/
theorem carayolCanonRightMul_cm_eq (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (o : carayolSimilRatPos D d) {γ : D.Carrierˣ}
    {a b : cmCompositum F d} (hb : b ≠ 0)
    (hrel : a • quatMap (algebraMap F (cmCompositum F d)) γ.val =
      b • (o.1⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val)
    {c c' : 𝓞 (cmCompositum F d)}
    (hcc : (c : cmCompositum F d) * a = (c' : cmCompositum F d) * b)
    (z : UpperHalfPlane) (v : carayolTangentSpace F) :
    carayolCanonRightMul hindef hsplit d o z (carayolCMActionLin τ₀ d z c v) =
      carayolTanFwd τ₀ (carayolSimilActUHP τ₀ hsplit o z)
        (fun τ ↦ cmEmbAt F d τ (c' : cmCompositum F d) • (carayolTanInv τ₀ z v τ *
          carayolRealEmb F d (Classical.choice hsplit)
            (quatMap (algebraMap F (cmCompositum F d)) γ.val) τ)) := by
  obtain ⟨-, hinv, -⟩ := carayol_orbit_decomp hb hrel
  have hc : (c : cmCompositum F d) * (a / b) = (c' : cmCompositum F d) := by
    rw [mul_div_assoc', hcc, mul_div_assoc, div_self hb, mul_one]
  rw [carayolCanonRightMul_eq_fwd, carayolCMActionLin_eq_fwd, carayolTanInv_fwd]
  congr 1
  funext τ
  rw [hinv, carayolRealEmb_cm_mul_quat, smul_mul_assoc, mul_smul_comm, smul_smul, ← map_mul, hc]

omit [IsCMField (cmCompositum F d)] in
/-- `CM(c') ∘ carayolRightMulLin q` is `X ↦ c' • (X * q)` in the coordinates `T_{z₀}`. -/
theorem carayol_cm_rightMul_eq (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (z₀ : UpperHalfPlane) (q : carayolAlg D (cmCompositum F d)) (gℝ : GL (Fin 2) ℝ)
    (hg : 0 < gℝ.det.val) (hfix : gℝ • z₀ = z₀)
    (hq₀ : splitQuatToMat F d e₀ q = gℝ.val.map (algebraMap ℝ ℂ))
    (c' : 𝓞 (cmCompositum F d)) (v : carayolTangentSpace F) :
    carayolCMActionLin τ₀ d z₀ c' (carayolRightMulLin d e₀ z₀ q gℝ hg hfix hq₀ v) =
      carayolTanFwd τ₀ z₀ (fun τ ↦ cmEmbAt F d τ (c' : cmCompositum F d) •
        (carayolTanInv τ₀ z₀ v τ * carayolRealEmb F d e₀ q τ)) := by
  rw [carayolCMActionLin_eq_fwd, carayolRightMulLin_eq_fwd, carayolTanInv_fwd]

/-- **Identification of the fiber differential** at a fixed point `z₀` of `o`:
`carayolCanonRightMul o z₀ ∘ CM(c) = CM(c') ∘ carayolRightMulLin ι(γ)`. -/
theorem carayolCanonRightMul_cm_fixed (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (o : carayolSimilRatPos D d) {γ : D.Carrierˣ}
    {a b : cmCompositum F d} (hb : b ≠ 0)
    (hrel : a • quatMap (algebraMap F (cmCompositum F d)) γ.val =
      b • (o.1⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val)
    {c c' : 𝓞 (cmCompositum F d)}
    (hcc : (c : cmCompositum F d) * a = (c' : cmCompositum F d) * b)
    (z₀ : UpperHalfPlane) (hz₀ : carayolSimilActUHP τ₀ hsplit o z₀ = z₀) (gℝ : GL (Fin 2) ℝ)
    (hg : 0 < gℝ.det.val) (hfix : gℝ • z₀ = z₀)
    (hq₀ : splitQuatToMat F d (Classical.choice hsplit)
      (quatMap (algebraMap F (cmCompositum F d)) γ.val) = gℝ.val.map (algebraMap ℝ ℂ))
    (v : carayolTangentSpace F) :
    carayolCanonRightMul hindef hsplit d o z₀ (carayolCMActionLin τ₀ d z₀ c v) =
      carayolCMActionLin τ₀ d z₀ c' (carayolRightMulLin d (Classical.choice hsplit) z₀
        (quatMap (algebraMap F (cmCompositum F d)) γ.val) gℝ hg hfix hq₀ v) := by
  rw [carayolCanonRightMul_cm_eq hindef hsplit o hb hrel hcc, carayol_cm_rightMul_eq, hz₀]

lemma carayolRealEmb_inv_mul (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (o : carayolSimilRatPos D d) :
    (∀ τ, carayolRealEmb F d (Classical.choice hsplit)
        (o.1⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val τ *
      carayolRealEmb F d (Classical.choice hsplit) o.1.val τ = 1) ∧
    (∀ τ, carayolRealEmb F d (Classical.choice hsplit) o.1.val τ *
      carayolRealEmb F d (Classical.choice hsplit)
        (o.1⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val τ = 1) :=
  ⟨fun τ ↦ by rw [← carayolRealEmb_mul hindef d, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      carayolRealEmb_one hindef d],
    fun τ ↦ by rw [← carayolRealEmb_mul hindef d, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      carayolRealEmb_one hindef d]⟩

/-- Split-place automorphy factor of `carayolCanonRightMul o z`. -/
theorem carayolCanonRightMul_apply_split (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (o : carayolSimilRatPos D d) {lam : ℂ}
    {gℝ : GL (Fin 2) ℝ} (hdet : 0 < gℝ.det.val)
    (hΓ₀ : carayolRealEmb F d (Classical.choice hsplit)
      (o.1⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val τ₀ = lam • gℝ.val.map (algebraMap ℝ ℂ))
    (z : UpperHalfPlane) (hgz : gℝ • carayolSimilActUHP τ₀ hsplit o z = z)
    (v : carayolTangentSpace F) (i : Fin 2) :
    carayolCanonRightMul hindef hsplit d o z v τ₀ i 0 =
        lam * denom gℝ (carayolSimilActUHP τ₀ hsplit o z) * v τ₀ i 0 ∧
      carayolCanonRightMul hindef hsplit d o z v τ₀ i 1 =
        starRingEnd ℂ lam * denom gℝ (carayolSimilActUHP τ₀ hsplit o z) * v τ₀ i 1 :=
  carayolRightMatCLE_apply_split (τ₀ := τ₀) (z₁ := z) (z₂ := carayolSimilActUHP τ₀ hsplit o z)
    (fun τ ↦ carayolRealEmb F d (Classical.choice hsplit)
      (o.1⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val τ)
    (fun τ ↦ carayolRealEmb F d (Classical.choice hsplit) o.1.val τ)
    (carayolRealEmb_inv_mul hindef hsplit o).1 (carayolRealEmb_inv_mul hindef hsplit o).2
    ⟨lam, gℝ, hdet, hΓ₀, hgz⟩ hdet hΓ₀ hgz v i

/-- Ramified-place form of `carayolCanonRightMul o z` (independent of `z`). -/
theorem carayolCanonRightMul_apply_ram (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (o : carayolSimilRatPos D d) (z : UpperHalfPlane)
    (hτ₀ : ∃ (lam : ℂ) (gℝ : GL (Fin 2) ℝ), 0 < gℝ.det.val ∧
      carayolRealEmb F d (Classical.choice hsplit)
        (o.1⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val τ₀ = lam • gℝ.val.map (algebraMap ℝ ℂ) ∧
      gℝ • carayolSimilActUHP τ₀ hsplit o z = z)
    {τ : InfinitePlace F} (hτ : τ ≠ τ₀) (v : carayolTangentSpace F) (i j : Fin 2) :
    carayolCanonRightMul hindef hsplit d o z v τ i j =
      star (((Matrix.of fun a b ↦ star (v τ a b)) * carayolRealEmb F d (Classical.choice hsplit)
        (o.1⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val τ) i j) :=
  carayolRightMatCLE_apply_ram (τ₀ := τ₀) (z₁ := z) (z₂ := carayolSimilActUHP τ₀ hsplit o z)
    (fun τ ↦ carayolRealEmb F d (Classical.choice hsplit)
      (o.1⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val τ)
    (fun τ ↦ carayolRealEmb F d (Classical.choice hsplit) o.1.val τ)
    (carayolRealEmb_inv_mul hindef hsplit o).1 (carayolRealEmb_inv_mul hindef hsplit o).2
    hτ₀ hτ v i j

end Match

end Lib.HilbertGalois.Carayol
