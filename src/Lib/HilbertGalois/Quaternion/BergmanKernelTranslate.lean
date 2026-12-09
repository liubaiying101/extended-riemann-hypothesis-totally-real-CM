module

public import Lib.HilbertGalois.Quaternion.HilbertQuotMeasure
import Lib.HilbertGalois.Quaternion.BergmanPoincareKernel
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Left translation of the Bergman–Poincaré kernel

`bergmanPoincareKernel_translate`: for `h = γ₀ · g_{c'} · u` with `γ₀ ∈ GL₂⁺(F)`, `u ∈ K₁(𝔫)`,

`j_k(γ₀⁻¹, z') · K_{k,φ}^{(c', c)}(γ₀⁻¹ z', w)
   = ∑_{γ ∈ GL₂⁺(F) / Z_{K₁(𝔫)}} φ(h⁻¹ γ g_c) · K_k(z', γ w) · conj j_k(γ, w)`.

The right-hand side does not depend on the decomposition of `h`; this is the choice-free form of
the twisted diagonal kernel.
-/

@[expose] public section
noncomputable section

open Complex NumberField Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma automorphyFactor_mul_aux (k : ℤ) {γ₁ γ₂ : GL (Fin 2) F}
    (hγ₁ : γ₁ ∈ GL2Plus F) (hγ₂ : γ₂ ∈ GL2Plus F) (w : HilbertHalfSpace F) :
    automorphyFactor k (γ₁ * γ₂) w =
      automorphyFactor k γ₁ (γ₂ • w) * automorphyFactor k γ₂ w := by
  simpa [slash, mul_comm] using congrFun (slash_mul k hγ₁ hγ₂ (fun _ ↦ (1 : ℂ))) w

/-- Summand of the translated kernel: `φ(h⁻¹ γ g_c) · K_k(z', γ w) · conj j_k(γ, w)`. -/
def bergmanTranslateTerm (P : PolarizationData F) (k : ℕ)
    (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (c : NarrowClassGroup F)
    (z' w : HilbertHalfSpace F) (γ : GL (Fin 2) F) : ℂ :=
  φ (h⁻¹ * diagEmb γ * componentRep P c) * bergmanKernel F k z' (γ • w) *
    conj (automorphyFactor (k : ℤ) γ w)

/-- The summand is invariant under right multiplication by central units of `K₁(𝔫)`. -/
theorem bergmanTranslateTerm_mul_center (P : PolarizationData F) {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (c : NarrowClassGroup F) (z' w : HilbertHalfSpace F)
    {γ a : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (ha : a ∈ gl2CenterUnitsIn 𝔫) :
    bergmanTranslateTerm P k φ h c z' w (γ * a) = bergmanTranslateTerm P k φ h c z' w γ := by
  rcases ha with ⟨⟨α, rfl⟩, haK⟩
  have ha_smul : Matrix.GeneralLinearGroup.scalar (Fin 2) α • w = w :=
    smul_eq_self_of_mem_center (Subgroup.mem_center_iff.mpr fun M ↦ Units.ext (Matrix.ext fun i j ↦ by
      simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul,
        mul_comm])) w
  have hcomm : diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α) * componentRep P c =
      componentRep P c * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α) := by
    apply Units.ext; ext i j
    simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul,
      mul_comm]
  have ha_pos : Matrix.GeneralLinearGroup.scalar (Fin 2) α ∈ GL2Plus F :=
    (gl2CenterUnitsIn_le_Gamma P 𝔫 c ⟨⟨α, rfl⟩, haK⟩).1
  simp only [bergmanTranslateTerm, map_mul]
  rw [show h⁻¹ * (diagEmb γ * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α)) *
      componentRep P c = (h⁻¹ * diagEmb γ * componentRep P c) *
        diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α) by
    calc _ = h⁻¹ * diagEmb γ *
          (diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α) * componentRep P c) := by group
      _ = h⁻¹ * diagEmb γ *
          (componentRep P c * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) α)) := by
            rw [hcomm]
      _ = _ := by group,
    hφ.2.1 _ haK, mul_smul, ha_smul, automorphyFactor_mul_aux (k : ℤ) hγ ha_pos w, ha_smul,
    automorphyFactor_gl2CenterUnitsIn k 𝔫 hZ ⟨⟨α, rfl⟩, haK⟩ w, mul_one]

/-- **Left translation of the Bergman–Poincaré kernel.** -/
theorem bergmanPoincareKernel_translate (P : PolarizationData F) {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c c' : NarrowClassGroup F) {γ₀ : GL (Fin 2) F} (hγ₀ : γ₀ ∈ GL2Plus F)
    {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫) {h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hh : h = diagEmb γ₀ * componentRep P c' * u) (z' w : HilbertHalfSpace F) :
    automorphyFactor (k : ℤ) γ₀⁻¹ z' * bergmanPoincareKernel P k 𝔫 φ c' c (γ₀⁻¹ • z') w =
      ∑' γ : GL2Plus F ⧸ (gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F),
        bergmanTranslateTerm P k φ h c z' w γ.out.1 := by
  set H := (gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F) with hH
  let g₀ : GL2Plus F := ⟨γ₀, hγ₀⟩
  have hT (γ : GL (Fin 2) F) (hγ : γ ∈ GL2Plus F) :
      automorphyFactor (k : ℤ) γ₀⁻¹ z' *
        (φ ((componentRep P c')⁻¹ * diagEmb (γ₀⁻¹ * γ) * componentRep P c) *
          bergmanKernel F k (γ₀⁻¹ • z') ((γ₀⁻¹ * γ) • w) *
          conj (automorphyFactor (k : ℤ) (γ₀⁻¹ * γ) w)) =
        bergmanTranslateTerm P k φ h c z' w γ := by
    have hφ' : φ ((componentRep P c')⁻¹ * diagEmb (γ₀⁻¹ * γ) * componentRep P c) =
        φ (h⁻¹ * diagEmb γ * componentRep P c) := by
      rw [show (componentRep P c')⁻¹ * diagEmb (γ₀⁻¹ * γ) * componentRep P c =
          u * (h⁻¹ * diagEmb γ * componentRep P c) by rw [hh, map_mul, map_inv]; group]
      exact hφ.1 u hu _
    have hB := bergmanKernel_smul k (inv_mem hγ₀) z' (γ • w)
    rw [hφ', automorphyFactor_mul_aux (k : ℤ) (inv_mem hγ₀) hγ w, mul_smul, map_mul,
      bergmanTranslateTerm, ← hB]
    ring
  rw [bergmanPoincareKernel, ← tsum_mul_left]
  refine (tsum_congr fun q ↦ ?_).trans
    ((MulAction.toPerm g₀ : Equiv.Perm (GL2Plus F ⧸ H)).tsum_eq
      (fun q : GL2Plus F ⧸ H ↦ bergmanTranslateTerm P k φ h c z' w q.out.1))
  obtain ⟨ζ, hζ⟩ := QuotientGroup.mk_out_eq_mul H (g₀ * q.out)
  have hq : (MulAction.toPerm g₀ : Equiv.Perm (GL2Plus F ⧸ H)) q =
      QuotientGroup.mk (g₀ * q.out) := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  rw [hq, hζ]
  have hcoe : ((g₀ * q.out * (ζ : GL2Plus F) : GL2Plus F) : GL (Fin 2) F) =
      γ₀ * q.out.1 * ((ζ : GL2Plus F) : GL (Fin 2) F) := rfl
  rw [hcoe, bergmanTranslateTerm_mul_center P 𝔫 hZ hφ h c z' w (mul_mem hγ₀ q.out.2)
    (Subgroup.mem_subgroupOf.mp ζ.2), ← hT _ (mul_mem hγ₀ q.out.2), inv_mul_cancel_left]

end Lib.HilbertGalois
