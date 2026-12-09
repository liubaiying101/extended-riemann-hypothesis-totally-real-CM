module

public import Lib.HilbertGalois.Rational.DLevel
public import Lib.HilbertGalois.Rational.KernelAnalyticDefs
import Lib.HilbertGalois.Rational.KernelConvergence
import Lib.HilbertGalois.Rational.KernelWeightInvariance
import Mathlib.Tactic.Lemma

/-!
# `Γ₀(N d 𝓞_K)_1`-automorphy and `a = 0` / `a > 0` split of `ω_m(z)`

* `kernelOmegaM_slash_gamma0`: for `γ ∈ Γ₀(N d 𝓞_K)_1` with lower-right entry `δ ∈ 𝓞 K_d`,
  `slash k γ (kernelOmegaM d k 𝔫 ψ m) z = χ_ψ(N δ) · kernelOmegaM d k 𝔫 ψ m z`.
* `summable_norm_kernelOmegaMZero` & `summable_norm_kernelOmegaMPos`: absolute summability of the
  `a = 0` and `a > 0` sub-sums.
* `kernelOmegaM_eq_zero_add_two_pos`: for odd `k ≥ 3` and odd `ψ` (`χ_ψ(-1) = -1`),
  `ω_m(z) = ω_m^{(0)}(z) + 2 · ω_m^{(+)}(z)`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- Weight-`k` automorphy of `ω_m(z)` under `γ ∈ Γ₀(N d 𝓞_K)_1` with lower-right entry `δ ∈ 𝓞 K_d`
(`P'.t 1 = 1`, `3 ≤ k`, `1 ≤ m`). -/
theorem kernelOmegaM_slash_gamma0 {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    {γ : GL (Fin 2) (realQuadField d)} (hγ : γ ∈ Gamma0 P' (liftLevel d (dLevel d 𝔫)) 1)
    (δ : 𝓞 (realQuadField d))
    (h11 : (γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) 1 1 = (δ : realQuadField d))
    {m : ℕ} (hm : 1 ≤ m) (z : HilbertHalfSpace (realQuadField d)) :
    slash (k : ℤ) γ (kernelOmegaM d k 𝔫 ψ m) z =
      ratDirichletChar 𝔫 ψ (realQuadNorm d δ : ZMod (Ideal.absNorm 𝔫.1)) *
        kernelOmegaM d k 𝔫 ψ m z := by
  have hd : d.Prime := Fact.out
  have hsum_z : Summable fun X : kernelFiber d 𝔫 ψ m ↦ kernelTerm d k 𝔫 ψ X.1 z :=
    ((summable_kernelTerm_and_box_bound hd8 hk3 𝔫 ψ).1 hm z).of_norm
  have hsum_gz : Summable fun X : kernelFiber d 𝔫 ψ m ↦ kernelTerm d k 𝔫 ψ X.1 (γ • z) :=
    ((summable_kernelTerm_and_box_bound hd8 hk3 𝔫 ψ).1 hm (γ • z)).of_norm
  have hbij := (kernelGammaAct_group_and_bijective hd hd8 𝔫 ψ P' ht1).2.2 hγ ((d : ℤ) * (m : ℤ))
  let e : kernelFiber d 𝔫 ψ m ≃ kernelFiber d 𝔫 ψ m :=
    hbij.equiv (kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ)
  have hterm : ∀ X : kernelFiber d 𝔫 ψ m,
      automorphyFactor (k : ℤ) γ z * kernelTerm d k 𝔫 ψ X.1 (γ • z) =
        ratDirichletChar 𝔫 ψ (realQuadNorm d δ : ZMod (Ideal.absNorm 𝔫.1)) *
          kernelTerm d k 𝔫 ψ (e X).1 z := fun X ↦ by
    have hq : (d : ℤ) ∣ kernelQuadLat d (kernelCofactor 𝔫 ψ) X.1 := ⟨m, X.2⟩
    have hpos : 0 < kernelQuadLat d (kernelCofactor 𝔫 ψ) X.1 := by
      rw [X.2]
      exact mul_pos (Int.natCast_pos.mpr hd.pos) (Int.natCast_pos.mpr hm)
    change slash (k : ℤ) γ (kernelTerm d k 𝔫 ψ X.1) z = _
    rw [kernelTerm_slash_gamma0 hd8 𝔫 ψ P' ht1 hγ δ h11 hq hpos z]
    rfl
  calc
    slash (k : ℤ) γ (kernelOmegaM d k 𝔫 ψ m) z
        = automorphyFactor (k : ℤ) γ z *
            ∑' X : kernelFiber d 𝔫 ψ m, kernelTerm d k 𝔫 ψ X.1 (γ • z) := rfl
    _ = ∑' X : kernelFiber d 𝔫 ψ m,
          automorphyFactor (k : ℤ) γ z * kernelTerm d k 𝔫 ψ X.1 (γ • z) := by
        rw [← hsum_gz.tsum_mul_left]
    _ = ∑' X : kernelFiber d 𝔫 ψ m,
          ratDirichletChar 𝔫 ψ (realQuadNorm d δ : ZMod (Ideal.absNorm 𝔫.1)) *
            kernelTerm d k 𝔫 ψ (e X).1 z := tsum_congr hterm
    _ = ratDirichletChar 𝔫 ψ (realQuadNorm d δ : ZMod (Ideal.absNorm 𝔫.1)) *
          ∑' X : kernelFiber d 𝔫 ψ m, kernelTerm d k 𝔫 ψ (e X).1 z :=
        (hsum_z.comp_injective e.injective).tsum_mul_left _
    _ = ratDirichletChar 𝔫 ψ (realQuadNorm d δ : ZMod (Ideal.absNorm 𝔫.1)) *
          kernelOmegaM d k 𝔫 ψ m z := by
        rw [e.tsum_eq (fun X : kernelFiber d 𝔫 ψ m ↦ kernelTerm d k 𝔫 ψ X.1 z)]
        rfl

/-- Absolute summability of the `a = 0` sub-sum `ω_m^{(0)}(z)`. -/
theorem summable_norm_kernelOmegaMZero {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) {m : ℕ} (hm : 1 ≤ m)
    (z : HilbertHalfSpace (realQuadField d)) :
    Summable fun X : { X : kernelFiber d 𝔫 ψ m // X.1.a = 0 } ↦
      ‖kernelTerm d k 𝔫 ψ X.1.1 z‖ :=
  ((summable_kernelTerm_and_box_bound hd8 hk3 𝔫 ψ).1 hm z).comp_injective Subtype.coe_injective

/-- Absolute summability of the `a > 0` sub-sum `ω_m^{(+)}(z)`. -/
theorem summable_norm_kernelOmegaMPos {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) {m : ℕ} (hm : 1 ≤ m)
    (z : HilbertHalfSpace (realQuadField d)) :
    Summable fun X : { X : kernelFiber d 𝔫 ψ m // 0 < X.1.a } ↦
      ‖kernelTerm d k 𝔫 ψ X.1.1 z‖ :=
  ((summable_kernelTerm_and_box_bound hd8 hk3 𝔫 ψ).1 hm z).comp_injective Subtype.coe_injective

private lemma kernelQuadLat_neg {d N₁' : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (X : KernelVec d) :
    kernelQuadLat d N₁' (-X) = kernelQuadLat d N₁' X := by
  have hnorm : realQuadNorm d (-X.y) = realQuadNorm d X.y := by
    apply Int.cast_injective (α := 𝓞 (realQuadField d))
    rw [← realQuadConj_mul_self hd hd8 (-X.y), ← realQuadConj_mul_self hd hd8 X.y, map_neg]
    ring
  simp only [kernelQuadLat, KernelVec.neg_a, KernelVec.neg_y, KernelVec.neg_c, hnorm]
  ring

/-- `±X` folding of `ω_m`: for odd `k ≥ 3` and odd `ψ`, `ω_m(z) = ω_m^{(0)}(z) + 2 · ω_m^{(+)}(z)`. -/
theorem kernelOmegaM_eq_zero_add_two_pos {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    {m : ℕ} (hm : 1 ≤ m) (z : HilbertHalfSpace (realQuadField d)) :
    kernelOmegaM d k 𝔫 ψ m z =
      kernelOmegaMZero d k 𝔫 ψ m z + 2 * kernelOmegaMPos d k 𝔫 ψ m z := by
  have hd : d.Prime := Fact.out
  let f : kernelFiber d 𝔫 ψ m → ℂ := fun X ↦ kernelTerm d k 𝔫 ψ X.1 z
  have hf : Summable f := ((summable_kernelTerm_and_box_bound hd8 hk3 𝔫 ψ).1 hm z).of_norm
  let S0 := { X : kernelFiber d 𝔫 ψ m // X.1.a = 0 }
  let Sp := { X : kernelFiber d 𝔫 ψ m // 0 < X.1.a }
  let Sn := { X : kernelFiber d 𝔫 ψ m // X.1.a < 0 }
  let eSplit : kernelFiber d 𝔫 ψ m ≃ S0 ⊕ (Sp ⊕ Sn) :=
    { toFun := fun X ↦
        if h0 : X.1.a = 0 then Sum.inl ⟨X, h0⟩
        else if hp : 0 < X.1.a then Sum.inr (Sum.inl ⟨X, hp⟩)
        else Sum.inr (Sum.inr ⟨X, lt_of_le_of_ne (not_lt.mp hp) h0⟩)
      invFun := fun s ↦ match s with
        | Sum.inl X => X.1
        | Sum.inr (Sum.inl X) => X.1
        | Sum.inr (Sum.inr X) => X.1
      left_inv := fun X ↦ by
        by_cases h0 : X.1.a = 0 <;> [simp [h0]; by_cases hp : 0 < X.1.a <;> simp [h0, hp]]
      right_inv := fun s ↦ by
        rcases s with ⟨X, h⟩ | ⟨X, h⟩ | ⟨X, h⟩
        · simp [h]
        · simp [h.ne', h]
        · simp [h.ne, not_lt.mpr h.le] }
  let eNeg : Sp ≃ Sn :=
    { toFun := fun X ↦ ⟨⟨-X.1.1, by rw [kernelQuadLat_neg hd hd8]; exact X.1.2⟩,
        by simp only [KernelVec.neg_a]; exact neg_lt_zero.mpr X.2⟩
      invFun := fun X ↦ ⟨⟨-X.1.1, by rw [kernelQuadLat_neg hd hd8]; exact X.1.2⟩,
        by simp only [KernelVec.neg_a]; exact neg_pos.mpr X.2⟩
      left_inv := fun X ↦ Subtype.ext (Subtype.ext (by ext <;> simp))
      right_inv := fun X ↦ Subtype.ext (Subtype.ext (by ext <;> simp)) }
  have hf_split : Summable (f ∘ eSplit.symm) := hf.comp_injective eSplit.symm.injective
  have hf_inl : Summable (fun X : S0 ↦ f (eSplit.symm (Sum.inl X))) :=
    hf_split.comp_injective Sum.inl_injective
  have hf_inr : Summable (fun s : Sp ⊕ Sn ↦ f (eSplit.symm (Sum.inr s))) :=
    hf_split.comp_injective Sum.inr_injective
  have hf_sp : Summable (fun X : Sp ↦ f (eSplit.symm (Sum.inr (Sum.inl X)))) :=
    hf_inr.comp_injective Sum.inl_injective
  have hf_sn : Summable (fun X : Sn ↦ f (eSplit.symm (Sum.inr (Sum.inr X)))) :=
    hf_inr.comp_injective Sum.inr_injective
  have hneg_sum : (∑' X : Sn, f X.1) = ∑' X : Sp, f X.1 := by
    rw [← eNeg.tsum_eq (fun X : Sn ↦ f X.1)]
    exact tsum_congr fun X ↦ kernelTerm_neg hd8 hk 𝔫 ψ hodd X.1.1 z
  calc
    kernelOmegaM d k 𝔫 ψ m z
        = ∑' X : kernelFiber d 𝔫 ψ m, f X := rfl
    _ = ∑' s : S0 ⊕ (Sp ⊕ Sn), f (eSplit.symm s) := (eSplit.symm.tsum_eq f).symm
    _ = (∑' X : S0, f X.1) + ∑' s : Sp ⊕ Sn, f (eSplit.symm (Sum.inr s)) := by
        rw [hf_inl.tsum_sum hf_inr]
        rfl
    _ = (∑' X : S0, f X.1) + ((∑' X : Sp, f X.1) + (∑' X : Sn, f X.1)) := by
        rw [hf_sp.tsum_sum hf_sn]
        rfl
    _ = kernelOmegaMZero d k 𝔫 ψ m z + 2 * kernelOmegaMPos d k 𝔫 ψ m z := by
        rw [hneg_sum]
        change kernelOmegaMZero d k 𝔫 ψ m z +
            (kernelOmegaMPos d k 𝔫 ψ m z + kernelOmegaMPos d k 𝔫 ψ m z) = _
        ring

end Lib.HilbertGalois.Rational
