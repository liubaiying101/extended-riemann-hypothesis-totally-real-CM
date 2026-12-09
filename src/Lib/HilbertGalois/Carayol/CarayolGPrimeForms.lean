module

public import Lib.HilbertGalois.Carayol.CarayolSimilHeckeMatch
import Lib.HilbertGalois.Carayol.CarayolGPrimeDefs

/-!
# Automorphic Forms on `G'` (`IndefGPrimeForms`) and Extension from `IndefQuatForms`

Defines `IndefGPrimeFn`, `IndefGPrimeForms D τ₀ hsplit d w χ K`, and proves
`carayolSimilExtend_mem_indefGPrimeForms`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Functions on `ℍ × G'(𝔸_f)` valued in `IndefWeightSpace F τ₀ w`. -/
abbrev IndefGPrimeFn (D : QuatAlg F) (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : QuatWeight F) : Type _ :=
  UpperHalfPlane → carayolSimilAdelic D d → IndefWeightSpace F τ₀ w

/-- Automorphic forms `S_{w, χ}(G', K)` on `G'(𝔸_f)` at weight `w` and finite character `χ`. -/
def IndefGPrimeForms (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (w : QuatWeight F)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ) (K : Subgroup (carayolSimilAdelic D d)) :
    Submodule ℂ (IndefGPrimeFn D τ₀ d w) where
  carrier := {f |
    (∀ (γ : carayolSimilRatPos D d) (d₀ : D.plusGroup τ₀) (e_γ : (cmCompositum F d)ˣ),
      γ.1.val = e_γ • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val →
      ∀ (g : carayolSimilAdelic D d) (z : UpperHalfPlane),
        indefSlash D τ₀ hsplit w d₀.1
          (fun u ↦ f u (carayolSimilRatPosToAdelic γ * g)) z =
          (χ (New.principalIdele e_γ) : ℂ) • D.indefWeightRep τ₀ w d₀.1 (f z g)) ∧
    (∀ u ∈ K, ∀ (z : UpperHalfPlane) (g : carayolSimilAdelic D d), f z (g * u) = f z g) ∧
    (∀ (g : carayolSimilAdelic D d)
      (i : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)),
      DifferentiableOn ℂ (fun z : ℂ ↦ f (UpperHalfPlane.ofComplex z) g i) {z : ℂ | 0 < z.im})}
  add_mem' {_ _} h₁ h₂ :=
    ⟨fun γ d₀ e_γ hγ g z ↦ by
      rw [Pi.add_apply, Pi.add_apply, map_add, smul_add, ← h₁.1 γ d₀ e_γ hγ g z,
        ← h₂.1 γ d₀ e_γ hγ g z]
      simp [indefSlash, smul_add],
     fun u hu z g ↦ by simp [h₁.2.1 u hu z g, h₂.2.1 u hu z g],
     fun g i ↦ (h₁.2.2 g i).add (h₂.2.2 g i)⟩
  zero_mem' :=
    ⟨fun _ _ _ _ _ _ ↦ by simp [indefSlash], fun _ _ _ _ ↦ rfl, fun _ _ ↦ differentiableOn_const 0⟩
  smul_mem' c {_} hf :=
    ⟨fun γ d₀ e_γ hγ g z ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, map_smul, smul_comm (χ (New.principalIdele e_γ) : ℂ) c,
        ← hf.1 γ d₀ e_γ hγ g z]
      simp [indefSlash, smul_comm _ c],
     fun u hu z g ↦ by simp [hf.2.1 u hu z g],
     fun g i ↦ (hf.2.2 g i).const_mul c⟩

/-- `carayolSimilExtend f_D χ` lies in `IndefGPrimeForms D τ₀ hsplit d w χ K` whenever `f_D` has
central character `ω_D` extended by `χ` and is right-`K`-invariant. -/
theorem carayolSimilExtend_mem_indefGPrimeForms {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hsplit : D.IsSplitAtInfPlace τ₀} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w : QuatWeight F} {K_D : Subgroup D.QuatAdelic} {f_D : IndefQuatFn D τ₀ w}
    (hf_D : f_D ∈ IndefQuatForms D τ₀ hsplit w K_D)
    {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) (z : UpperHalfPlane) (g : D.QuatAdelic),
      f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g)
    {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    (hχ : ∀ a : (New.𝔸f F)ˣ, χ (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
    {K : Subgroup (carayolSimilAdelic D d)}
    (hfK : ∀ u ∈ K, ∀ (z : UpperHalfPlane) (g : carayolSimilAdelic D d),
      carayolSimilExtend f_D χ z (g * u) = carayolSimilExtend f_D χ z g) :
    carayolSimilExtend f_D χ ∈ IndefGPrimeForms D τ₀ hsplit d w χ K := by
  let E := cmCompositum F d
  refine ⟨fun γ d₀ e_γ hγ g z ↦ ?_, hfK, fun g i ↦ ?_⟩
  · obtain ⟨e_g, q_g, hg⟩ := carayolSimilAdelic_factor_quat_cm g
    have hfd (x : F) : algebraMap E (New.𝔸f E) (algebraMap F E x) =
        New.finAdeleIncl F E (algebraMap F (New.𝔸f F) x) :=
      (New.adeleMap_algebraMap (algebraMap F E) x).symm
    have hq_diag_eq : (carayolQuatInclAdelic D E (D.diagEmb d₀.1)).val =
        quatMap ((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) d₀.1.val :=
      QuaternionAlgebra.ext (hfd _).symm (hfd _).symm (hfd _).symm (hfd _).symm
    have hmul_c (a : New.𝔸f E) (q : carayolAdelicAlg D E) : carayolCMInclAdelic D E a * q = a • q := by
      rcases q with ⟨_, _, _, _⟩; ext <;> simp [carayolCMInclAdelic, smul_eq_mul]
    have hγ_ad : (carayolSimilRatPosToAdelic γ).val =
        Units.map (carayolCMInclAdelic D E).toMonoidHom (New.principalIdele e_γ) *
          carayolQuatInclAdelic D E (D.diagEmb d₀.1) := by
      apply Units.ext
      change quatMap (algebraMap E (New.𝔸f E)) γ.1.val = _
      rw [hγ, Units.val_mul, show (Units.map (carayolCMInclAdelic D E).toMonoidHom
          (New.principalIdele e_γ)).val = carayolCMInclAdelic D E (New.principalIdele e_γ).val from rfl,
        hmul_c, hq_diag_eq]
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        (change algebraMap E (New.𝔸f E) (e_γ.val * _) =
          (New.principalIdele e_γ).val * algebraMap E (New.𝔸f E) _; rw [map_mul]; rfl)
    have hmul : (carayolSimilRatPosToAdelic γ * g).val =
        Units.map (carayolCMInclAdelic D E).toMonoidHom (New.principalIdele e_γ * e_g) *
          carayolQuatInclAdelic D E (D.diagEmb d₀.1 * q_g) := by
      change (carayolSimilRatPosToAdelic γ).val * g.val = _
      rw [hγ_ad, hg, map_mul, map_mul, mul_assoc, ← mul_assoc (carayolQuatInclAdelic D E (D.diagEmb d₀.1)),
        cmIncl_comm_quatIncl, mul_assoc, ← mul_assoc]
    have hfn : (fun u ↦ carayolSimilExtend f_D χ u (carayolSimilRatPosToAdelic γ * g)) =
        fun u ↦ ((χ (New.principalIdele e_γ) : ℂ) * (χ e_g : ℂ)) • f_D u (D.diagEmb d₀.1 * q_g) := by
      funext u; rw [carayolSimilExtend_apply hω hχ u _ hmul, map_mul, Units.val_mul]
    rw [hfn]
    simp only [indefSlash, smul_smul]
    rw [carayolSimilExtend_apply hω hχ z g hg, map_smul]
    have hsl := hf_D.1 d₀.1 d₀.2 q_g z
    simp only [indefSlash] at hsl
    calc (((realEmb τ₀ (D.nrd d₀.1.val) : ℂ) ^ (1 - w.detPow τ₀) *
            UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit d₀.1) z ^ (-(w.k τ₀ : ℤ))) *
          ((χ (New.principalIdele e_γ) : ℂ) * (χ e_g : ℂ))) •
            f_D (D.toGL2Real τ₀ hsplit d₀.1 • z) (D.diagEmb d₀.1 * q_g)
        = ((χ (New.principalIdele e_γ) : ℂ) * (χ e_g : ℂ)) •
            (((realEmb τ₀ (D.nrd d₀.1.val) : ℂ) ^ (1 - w.detPow τ₀) *
              UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit d₀.1) z ^ (-(w.k τ₀ : ℤ))) •
              f_D (D.toGL2Real τ₀ hsplit d₀.1 • z) (D.diagEmb d₀.1 * q_g)) := by
            rw [smul_smul, mul_comm]
      _ = ((χ (New.principalIdele e_γ) : ℂ) * (χ e_g : ℂ)) •
            D.indefWeightRep τ₀ w d₀.1 (f_D z q_g) := by rw [hsl]
      _ = (χ (New.principalIdele e_γ) : ℂ) • (χ e_g : ℂ) •
            D.indefWeightRep τ₀ w d₀.1 (f_D z q_g) := by rw [smul_smul]
  · obtain ⟨e_g, q_g, hg⟩ := carayolSimilAdelic_factor_quat_cm g
    have hfn : (fun z : ℂ ↦ carayolSimilExtend f_D χ (UpperHalfPlane.ofComplex z) g i) =
        fun z : ℂ ↦ (χ e_g : ℂ) * f_D (UpperHalfPlane.ofComplex z) q_g i := by
      funext z; rw [carayolSimilExtend_apply hω hχ (UpperHalfPlane.ofComplex z) g hg]; rfl
    rw [hfn]
    exact (hf_D.2.2 q_g i).const_mul _

end Lib.HilbertGalois.Carayol
