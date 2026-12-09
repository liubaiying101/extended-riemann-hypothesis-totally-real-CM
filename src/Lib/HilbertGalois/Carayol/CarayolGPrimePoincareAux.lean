module

public import Lib.ClassField.Places.Ideles
public import Lib.HilbertGalois.Carayol.CarayolPoincareAux
public import Lib.HilbertGalois.Carayol.CarayolSimilGroup
public import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift
public import Lib.HilbertGalois.Carayol.CarayolGPrimeBasis
import Lib.HilbertGalois.Carayol.CarayolGammaBar
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Native `G'` Poincaré Kernel Term `gPrimePoincareSlashRep`

Defines `gPrimePoincareSlashRep` on `carayolSimilRatPos D d`, proves `Fˣ`-ambiguity
cancellation under `χ|_{Fˣ} = centralSign c_w`, left `G'(ℚ)⁺`-slash equivariance, and
holomorphicity on `ℍ`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section PoincareSlashRepGPrime

/-- `G'(ℚ)⁺` Poincaré kernel term attached to `γ : carayolSimilRatPos D d`, canceling the
`Fˣ` ambiguity between `E_dˣ` and `Dˣ(ℚ)⁺` via `(χ (principalIdele e_γ))⁻¹`. -/
def gPrimePoincareSlashRep (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (w : QuatWeight F)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ) (γ : carayolSimilRatPos D d)
    (z y : UpperHalfPlane) : IndefWeightSpace F τ₀ w →ₗ[ℂ] IndefWeightSpace F τ₀ w :=
  let h90 := carayolSimilRatPos_hilbert90 (D := D) (τ₀ := τ₀) γ.2
  let d₀ : D.plusGroup τ₀ := ⟨h90.choose, h90.choose_spec.choose_spec.1⟩
  let e_γ : (cmCompositum F d)ˣ := h90.choose_spec.choose
  ((χ (New.principalIdele e_γ) : ℂ)⁻¹) • poincareSlashRep D τ₀ hsplit w d₀ z y

private lemma gPrimeRatPos_hilbert90_ambig {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {d₀ d₁ : D.plusGroup τ₀} {e₀ e₁ : (cmCompositum F d)ˣ}
    (h : e₀ • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val =
      e₁ • quatMap (algebraMap F (cmCompositum F d)) d₁.1.val) :
    ∃ u : Fˣ, d₀.1 = centralUnit D u * d₁.1 ∧
      e₁ = Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u * e₀ := by
  let E := cmCompositum F d
  let x : D.Carrierˣ := d₀.1 * d₁.1⁻¹
  have hq : quatMap (algebraMap F E) x.val = (e₀⁻¹ * e₁).val • 1 := by
    have hmul := congrArg (fun a : carayolAlg D E ↦
      e₀⁻¹.val • (a * quatMap (algebraMap F E) d₁.1⁻¹.val)) h
    have hx_eq : x.val = d₀.1.val * d₁.1⁻¹.val := rfl
    have hinv_d : d₁.1.val * d₁.1⁻¹.val = 1 := Units.mul_inv d₁.1
    change e₀⁻¹.val • (e₀.val • quatMap (algebraMap F E) d₀.1.val *
        quatMap (algebraMap F E) d₁.1⁻¹.val) =
      e₀⁻¹.val • (e₁.val • quatMap (algebraMap F E) d₁.1.val *
        quatMap (algebraMap F E) d₁.1⁻¹.val) at hmul
    rw [smul_mul_assoc, smul_smul, Units.inv_mul, one_smul, ← map_mul, ← hx_eq] at hmul
    rw [smul_mul_assoc, ← map_mul, hinv_d, map_one, smul_smul] at hmul
    exact hmul
  have himI : x.val.imI = 0 := (algebraMap F E).injective
    ((congrArg QuaternionAlgebra.imI hq).trans (by simp))
  have himJ : x.val.imJ = 0 := (algebraMap F E).injective
    ((congrArg QuaternionAlgebra.imJ hq).trans (by simp))
  have himK : x.val.imK = 0 := (algebraMap F E).injective
    ((congrArg QuaternionAlgebra.imK hq).trans (by simp))
  have hxinv_im : x⁻¹.val.imI = 0 ∧ x⁻¹.val.imJ = 0 ∧ x⁻¹.val.imK = 0 := by
    have hx_alg : x.val = algebraMap F D.Carrier x.val.re :=
      QuaternionAlgebra.ext rfl himI himJ himK
    have hx_ne : x.val.re ≠ 0 := fun hz ↦
      x.ne_zero (by rw [hx_alg, hz, map_zero])
    let y : D.Carrier := algebraMap F D.Carrier x.val.re⁻¹
    have hyx : y * x.val = 1 := by
      rw [hx_alg, ← map_mul, inv_mul_cancel₀ hx_ne, map_one]
    have hinv : x⁻¹.val = y := by
      calc x⁻¹.val = 1 * x⁻¹.val := (one_mul _).symm
        _ = (y * x.val) * x⁻¹.val := by rw [hyx]
        _ = y * (x.val * x⁻¹.val) := mul_assoc _ _ _
        _ = y := by rw [Units.mul_inv, mul_one]
    have hinv' : x⁻¹.val = algebraMap F D.Carrier x.val.re⁻¹ := hinv
    exact ⟨by simp [hinv'], by simp [hinv'], by simp [hinv']⟩
  let u : Fˣ :=
    ⟨x.val.re, x⁻¹.val.re,
     by have hmul := congrArg QuaternionAlgebra.re (congrArg Units.val (mul_inv_cancel x))
        simp only [Units.val_mul, Units.val_one, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_one,
          himI, himJ, himK, hxinv_im.1, hxinv_im.2.1, hxinv_im.2.2, zero_mul, mul_zero,
          add_zero, sub_zero] at hmul
        exact hmul,
     by have hmul := congrArg QuaternionAlgebra.re (congrArg Units.val (inv_mul_cancel x))
        simp only [Units.val_mul, Units.val_one, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_one,
          himI, himJ, himK, hxinv_im.1, hxinv_im.2.1, hxinv_im.2.2, zero_mul, mul_zero,
          add_zero, sub_zero] at hmul
        exact hmul⟩
  refine ⟨u, Units.ext (by
      have hd : d₀.1.val = x.val * d₁.1.val := by simp [x]
      have hx_alg : x.val = algebraMap F D.Carrier u.val :=
        QuaternionAlgebra.ext rfl himI himJ himK
      rw [hd, hx_alg]; rfl),
    Units.ext ?_⟩
  have hre : algebraMap F E x.val.re = e₀⁻¹.val * e₁.val := by
    have hqre := congrArg QuaternionAlgebra.re hq
    change algebraMap F E x.val.re = (e₀⁻¹ * e₁).val * 1 at hqre
    rwa [mul_one, Units.val_mul] at hqre
  rw [Units.val_mul]
  change e₁.val = algebraMap F E u.val * e₀.val
  rw [show u.val = x.val.re from rfl, hre, mul_comm e₀⁻¹.val e₁.val, mul_assoc,
    Units.inv_mul, mul_one]

lemma gPrimePoincareSlashRep_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} {c_w : ℤ}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (hχ_cen : ∀ u : Fˣ,
      (χ (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
        centralSign c_w u)
    {γ : carayolSimilRatPos D d} (d₀ : D.plusGroup τ₀) (e_γ : (cmCompositum F d)ˣ)
    (hγ : γ.1.val = e_γ • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val)
    (z y : UpperHalfPlane) :
    gPrimePoincareSlashRep D τ₀ hsplit w χ γ z y =
      ((χ (New.principalIdele e_γ) : ℂ)⁻¹) • poincareSlashRep D τ₀ hsplit w d₀ z y := by
  let E := cmCompositum F d
  let h90 := carayolSimilRatPos_hilbert90 (D := D) (τ₀ := τ₀) γ.2
  let d₁ : D.plusGroup τ₀ := ⟨h90.choose, h90.choose_spec.choose_spec.1⟩
  let e₁ : Eˣ := h90.choose_spec.choose
  have hγ₁ : γ.1.val = e₁ • quatMap (algebraMap F E) d₁.1.val :=
    h90.choose_spec.choose_spec.2
  obtain ⟨u, hu_d, hu_e⟩ := gPrimeRatPos_hilbert90_ambig (hγ.symm.trans hγ₁)
  have hd_eq : d₀ = ⟨centralUnit D u, centralUnit_mem_plusGroup D τ₀ u⟩ * d₁ :=
    Subtype.ext hu_d
  have hpoinc := poincareSlashRep_centralUnit D τ₀ hsplit hw_ge hw_par u d₁ z y
  rw [← hd_eq] at hpoinc
  have hχ_u : (χ (New.principalIdele (Units.map (algebraMap F E).toMonoidHom u)) : ℂ) =
      centralSign c_w u := hχ_cen u
  have he_eq : (χ (New.principalIdele e₁) : ℂ)⁻¹ =
      (centralSign c_w u)⁻¹ * (χ (New.principalIdele e_γ) : ℂ)⁻¹ := by
    rw [hu_e, map_mul New.principalIdele, map_mul, Units.val_mul, mul_inv, hχ_u, mul_comm]
  change ((χ (New.principalIdele e₁) : ℂ)⁻¹) • poincareSlashRep D τ₀ hsplit w d₁ z y = _
  rw [hpoinc, he_eq, smul_smul, mul_comm]

lemma gPrimePoincareSlashRep_slash_left (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} {c_w : ℤ}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (hχ_cen : ∀ u : Fˣ,
      (χ (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
        centralSign c_w u)
    (γ η : carayolSimilRatPos D d) (d_η : D.plusGroup τ₀) (e_η : (cmCompositum F d)ˣ)
    (hη : η.1.val = e_η • quatMap (algebraMap F (cmCompositum F d)) d_η.1.val)
    (z y : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w) :
    indefSlash D τ₀ hsplit w d_η.1
        (fun u ↦ gPrimePoincareSlashRep D τ₀ hsplit w χ γ z u v₀) y =
      (χ (New.principalIdele e_η) : ℂ) • D.indefWeightRep τ₀ w d_η.1
        (gPrimePoincareSlashRep D τ₀ hsplit w χ (γ * η) z y v₀) := by
  let E := cmCompositum F d
  obtain ⟨d₀, e_γ, hd₀_pos, hγ⟩ := carayolSimilRatPos_hilbert90 (D := D) (τ₀ := τ₀) γ.2
  let d₀' : D.plusGroup τ₀ := ⟨d₀, hd₀_pos⟩
  have hγ_eq := gPrimePoincareSlashRep_eq D τ₀ hsplit hw_ge hw_par χ hχ_cen d₀' e_γ hγ z
  have hγη : (γ * η).1.val =
      (e_γ * e_η) • quatMap (algebraMap F E) (d₀' * d_η).1.val := by
    change γ.1.val * η.1.val = _
    rw [hγ, hη, smul_mul_assoc, mul_smul_comm, ← map_mul]
    change e_γ.val • (e_η.val • quatMap (algebraMap F E) (d₀.val * d_η.1.val)) =
      (e_γ.val * e_η.val) • quatMap (algebraMap F E) (d₀.val * d_η.1.val)
    rw [smul_smul]
  have hγη_eq := gPrimePoincareSlashRep_eq D τ₀ hsplit hw_ge hw_par χ hχ_cen
    (d₀' * d_η) (e_γ * e_η) hγη z y
  have hL := poincareSlashRep_slash_left D τ₀ hsplit w d_η (d₀' * d_η) z y v₀
  simp only [mul_inv_cancel_right] at hL
  have hfn : (fun u ↦ gPrimePoincareSlashRep D τ₀ hsplit w χ γ z u v₀) =
      fun u ↦ (χ (New.principalIdele e_γ) : ℂ)⁻¹ • poincareSlashRep D τ₀ hsplit w d₀' z u v₀ :=
    funext fun u ↦ by rw [hγ_eq u]; rfl
  rw [hfn]
  have hsl : indefSlash D τ₀ hsplit w d_η.1
        (fun u ↦ (χ (New.principalIdele e_γ) : ℂ)⁻¹ • poincareSlashRep D τ₀ hsplit w d₀' z u v₀) y =
      (χ (New.principalIdele e_γ) : ℂ)⁻¹ •
        indefSlash D τ₀ hsplit w d_η.1 (fun u ↦ poincareSlashRep D τ₀ hsplit w d₀' z u v₀) y := by
    ext i; simp only [indefSlash, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsl, hL, hγη_eq]
  simp only [LinearMap.smul_apply, map_smul, smul_smul, map_mul New.principalIdele, map_mul,
    Units.val_mul, mul_inv]
  congr 1
  have hne : (χ (New.principalIdele e_η) : ℂ) ≠ 0 := Units.ne_zero _
  rw [mul_comm (χ (New.principalIdele e_η) : ℂ), mul_assoc,
    inv_mul_cancel₀ hne, mul_one]

lemma gPrimePoincareSlashRep_differentiableOn (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : QuatWeight F)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ) (γ : carayolSimilRatPos D d)
    (z : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w)
    (j : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)) :
    DifferentiableOn ℂ
      (fun u : ℂ ↦ gPrimePoincareSlashRep D τ₀ hsplit w χ γ z (UpperHalfPlane.ofComplex u) v₀ j)
      {u : ℂ | 0 < u.im} := by
  let h90 := carayolSimilRatPos_hilbert90 (D := D) (τ₀ := τ₀) γ.2
  let d₀ : D.plusGroup τ₀ := ⟨h90.choose, h90.choose_spec.choose_spec.1⟩
  let M := D.toGL2Real τ₀ hsplit d₀.1
  have hM_pos : 0 < M.det.val := toGL2Real_det_pos_of_plus D τ₀ hsplit d₀.2
  have hden_diff : DifferentiableOn ℂ (fun u : ℂ ↦ (M 1 0 : ℂ) * u + (M 1 1 : ℂ)) {u : ℂ | 0 < u.im} :=
    ((differentiable_const _).mul differentiable_id |>.add (differentiable_const _)).differentiableOn
  have hnum_diff : DifferentiableOn ℂ (fun u : ℂ ↦ (M 0 0 : ℂ) * u + (M 0 1 : ℂ)) {u : ℂ | 0 < u.im} :=
    ((differentiable_const _).mul differentiable_id |>.add (differentiable_const _)).differentiableOn
  have hden_nz : ∀ u ∈ {u : ℂ | 0 < u.im}, (M 1 0 : ℂ) * u + (M 1 1 : ℂ) ≠ 0 := fun u hu ↦ by
    have hof := UpperHalfPlane.ofComplex_apply_of_im_pos hu
    simpa [UpperHalfPlane.denom, hof] using UpperHalfPlane.denom_ne_zero M ⟨u, hu⟩
  have hact_diff : DifferentiableOn ℂ
      (fun u : ℂ ↦ ((M • UpperHalfPlane.ofComplex u : UpperHalfPlane) : ℂ)) {u : ℂ | 0 < u.im} := by
    refine (hnum_diff.div hden_diff hden_nz).congr fun u hu ↦ ?_
    have hof := UpperHalfPlane.ofComplex_apply_of_im_pos hu
    rw [UpperHalfPlane.coe_smul_of_det_pos hM_pos]; simp [UpperHalfPlane.num, UpperHalfPlane.denom, hof]
  have hberg_diff : DifferentiableOn ℂ
      (fun u : ℂ ↦ carayolBergman1D (w.k τ₀) (M • UpperHalfPlane.ofComplex u) z) {u : ℂ | 0 < u.im} :=
    DifferentiableOn.const_mul (DifferentiableOn.pow (DifferentiableOn.div
      (differentiableOn_const _) (hact_diff.sub (differentiableOn_const _)) fun u _ ↦
        sub_conj_ne_zero _ z) _) _
  have hdz_diff : DifferentiableOn ℂ
      (fun u : ℂ ↦ (UpperHalfPlane.denom M (UpperHalfPlane.ofComplex u)) ^ (-(w.k τ₀ : ℤ)))
      {u : ℂ | 0 < u.im} := by
    refine (((hden_diff.pow (w.k τ₀)).inv fun u hu ↦ pow_ne_zero _ (hden_nz u hu)).congr fun u hu ↦ ?_)
    simp [UpperHalfPlane.denom, UpperHalfPlane.ofComplex_apply_of_im_pos hu, zpow_neg, zpow_natCast]
  simp only [gPrimePoincareSlashRep, LinearMap.smul_apply, poincareSlashRep, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.id_coe, id_eq, Pi.smul_apply, smul_eq_mul]
  exact (((hberg_diff.mul (differentiableOn_const _)).mul hdz_diff).mul (differentiableOn_const _)).const_mul _

end PoincareSlashRepGPrime

end Lib.HilbertGalois.Carayol
