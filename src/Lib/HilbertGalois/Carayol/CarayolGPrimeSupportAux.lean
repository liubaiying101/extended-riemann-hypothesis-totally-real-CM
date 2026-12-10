module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeConj
import Lib.HilbertGalois.Carayol.CarayolHyperbolicCyclic
import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift

/-!
# Native `G'` Conjugacy Class Support Helpers

1. `gPrime_central_orbital_eq_zero` and `gPrime_discr_sign_indep`.
2. `IsEllipticGPrimeConjOrbit`, `gPrimeEllipticOrbitTerm`, `gPrimeElliptic_rep_fix`, and
   `gPrimeElliptic_support_slice`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set UpperHalfPlane NumberField Lib.HilbertModularForms Matrix
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section EllipticSupport

open Classical in
lemma gPrime_central_orbital_eq_zero (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} {c_w : ℤ}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (hχ_cen : ∀ u : Fˣ,
      (χ (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
        centralSign c_w u)
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d)
    (hRight : ∀ u ∈ K, ∀ x : carayolSimilAdelic D d,
      gPrimeHeckeWeight D K I a h (x * u) = gPrimeHeckeWeight D K I a h x)
    (c : G'CurveComponents D d K) (γ₀ : carayolSimilRatPos D d)
    (hzero : gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ₀ * c.out) = 0) :
    ∑' r : G'ConjAct D K c.out ⧸ MulAction.stabilizer (G'ConjAct D K c.out) γ₀,
      ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
        gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic (r.out • γ₀) * c.out) *
          gPrimeOrbitalTerm D τ₀ hsplit w χ (r.out • γ₀) z = 0 := by
  have hz (r : G'ConjAct D K c.out ⧸ MulAction.stabilizer (G'ConjAct D K c.out) γ₀) :
      ∫ z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c,
        gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic (r.out • γ₀) * c.out) *
          gPrimeOrbitalTerm D τ₀ hsplit w χ (r.out • γ₀) z = 0 := by
    calc _ = ∫ _z in gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c, (0 : ℂ) :=
          setIntegral_congr_fun (measurableSet_gPrimeFundDomain τ₀ hF hindef hsplit 𝒪 hNeat c) fun z _ ↦ by
            rw [gPrimeOrbitalIntegrand_conj_eq D τ₀ hsplit 𝒪 hw_ge hw_par χ hχ_cen hNeat I a h hRight c,
              hzero, zero_mul]
      _ = 0 := MeasureTheory.integral_zero (α := UpperHalfPlane) (G := ℂ)
  rw [tsum_congr hz, tsum_zero]

lemma gPrime_discr_sign_indep {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {γ : carayolSimilRatPos D d}
    {d₁ d₂ : D.plusGroup τ₀} {e₁ e₂ : (cmCompositum F d)ˣ}
    (h₁ : γ.1.val = e₁.val • quatMap (algebraMap F (cmCompositum F d)) d₁.1.val)
    (h₂ : γ.1.val = e₂.val • quatMap (algebraMap F (cmCompositum F d)) d₂.1.val) :
    ∃ u : Fˣ, d₂.1 = centralUnit D u * d₁.1 ∧
      (D.toGL2Real τ₀ hsplit d₂.1).val.discr =
        (realEmb τ₀ u.val) ^ 2 * (D.toGL2Real τ₀ hsplit d₁.1).val.discr := by
  let E := cmCompositum F d
  have hrel : quatMap (algebraMap F E) (d₂.1 * d₁.1⁻¹).val = ⟨(e₂⁻¹ * e₁).val, 0, 0, 0⟩ := by
    have heq := congrArg (fun x : carayolAlg D E ↦ e₂⁻¹.val • x) (h₂.symm.trans h₁)
    rw [smul_smul, Units.inv_mul, one_smul, smul_smul] at heq
    rw [Units.val_mul, map_mul, heq, smul_mul_assoc, ← map_mul, Units.mul_inv, map_one,
      Algebra.smul_def, mul_one]
    rfl
  let x := (d₂.1 * d₁.1⁻¹).val
  have hI : x.imI = 0 := (algebraMap F E).injective ((congrArg QuaternionAlgebra.imI hrel).trans (map_zero _).symm)
  have hJ : x.imJ = 0 := (algebraMap F E).injective ((congrArg QuaternionAlgebra.imJ hrel).trans (map_zero _).symm)
  have hK : x.imK = 0 := (algebraMap F E).injective ((congrArg QuaternionAlgebra.imK hrel).trans (map_zero _).symm)
  have hx_eq : x = algebraMap F D.Carrier x.re := QuaternionAlgebra.ext rfl hI hJ hK
  have hx_ne : x.re ≠ 0 := fun h0 ↦
    Units.ne_zero (d₂.1 * d₁.1⁻¹) (by rw [show (d₂.1 * d₁.1⁻¹).val = x from rfl, hx_eq, h0, map_zero])
  let u : Fˣ := Units.mk0 x.re hx_ne
  have hd_eq : d₂.1 = centralUnit D u * d₁.1 := by
    apply Units.ext
    have hmul : (centralUnit D u).val * d₁.1.val = d₂.1.val := by
      change algebraMap F D.Carrier x.re * d₁.1.val = d₂.1.val
      rw [← hx_eq]
      change (d₂.1 * d₁.1⁻¹).val * d₁.1.val = d₂.1.val
      rw [← Units.val_mul, inv_mul_cancel_right]
    exact hmul.symm
  refine ⟨u, hd_eq, ?_⟩
  have hM : (D.toGL2Real τ₀ hsplit d₂.1).val = (realEmb τ₀ u.val) • (D.toGL2Real τ₀ hsplit d₁.1).val := by
    rw [hd_eq, map_mul, Units.val_mul, toGL2Real_centralUnit_val]; ext i j; simp
  rw [hM, Matrix.discr_fin_two, Matrix.trace_smul, Matrix.det_smul, Fintype.card_fin, smul_eq_mul,
    Matrix.discr_fin_two]
  ring

abbrev IsEllipticGPrimeConjOrbit {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    (c_rep : carayolSimilAdelic D d) (o : G'ConjOrbit D K c_rep) : Prop :=
  (D.toGL2Real τ₀ hsplit (carayolSimilRatPos_hilbert90 (τ₀ := τ₀) o.out.2).choose).IsElliptic

noncomputable def gPrimeEllipticOrbitTerm (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : QuatWeight F) (c_w : ℤ)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ) (K : Subgroup (carayolSimilAdelic D d))
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d)
    (c : G'CurveComponents D d K) (o : G'ConjOrbit D K c.out)
    (hell : IsEllipticGPrimeConjOrbit τ₀ hsplit K c.out o) : ℂ :=
  let h90 := carayolSimilRatPos_hilbert90 (τ₀ := τ₀) o.out.2
  let d₀ : D.plusGroup τ₀ := ⟨h90.choose, h90.choose_spec.choose_spec.1⟩
  let e₀ := h90.choose_spec.choose
  let M := D.toGL2Real τ₀ hsplit d₀.1
  let z₀ := UpperHalfPlane.fixedPt M hell
  let ζ := ellipticMultiplier M z₀
  gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out) *
    (χ (New.principalIdele e₀) : ℂ)⁻¹ *
    ((Real.sqrt M.det.val : ℂ) ^ (2 - c_w) *
      LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w d₀.1⁻¹)) *
    (((Real.sqrt M.det.val : ℂ) ^ (w.k τ₀)) * (UpperHalfPlane.denom M z₀) ^ (-(w.k τ₀ : ℤ)) /
      (1 - ζ⁻¹))

end EllipticSupport

end Lib.HilbertGalois.Carayol
