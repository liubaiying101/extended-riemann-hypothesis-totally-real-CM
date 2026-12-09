module

public import Lib.HilbertGalois.Quaternion.BergmanKernelTranslate
public import Lib.HilbertGalois.Quaternion.QuadTwistedTrichotomy
import Lib.HilbertGalois.Quaternion.BergmanPoincareConv
import Lib.HilbertGalois.Quaternion.BergmanTwistedSpectral
import Lib.HilbertGalois.Quaternion.GL2CharProj
import Lib.HilbertGalois.Quaternion.QuadTwistedSupport
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Splitting the twisted diagonal kernel by twisted type

* `summable_bergmanTranslateTerm_norm`: the translated kernel sum converges absolutely.
* `bergmanTranslateKernelOn`: the part of the translated kernel sum over `γ` satisfying a
  predicate.
* `tsum_eq_add_of_split`: splitting an absolutely convergent sum along two exclusive predicates
  off which the summand vanishes.
* `quadTwistedKernel_split`: under the trace-unit hypothesis `htr₀`, the `σ`-twisted diagonal
  kernel of `e_ψ ⋆ φ₀` is the sum of its parts over twisted classes hyperbolic at some real place
  of `F` and over totally imaginary elliptic twisted classes; twisted central and parabolic
  classes do not contribute.
-/

@[expose] public section
noncomputable section

open Complex NumberField Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

/-- Splitting an absolutely convergent sum along two exclusive predicates off which the summand
vanishes. -/
theorem tsum_eq_add_of_split {ι : Type*} (T : ι → ℂ) (p₁ p₂ : ι → Prop)
    (hsum : Summable fun i ↦ ‖T i‖) (h0 : ∀ i, ¬ p₁ i → ¬ p₂ i → T i = 0)
    (hex : ∀ i, p₂ i → ¬ p₁ i) :
    ∑' i, T i = (∑' i, if p₁ i then T i else 0) + ∑' i, if p₂ i then T i else 0 := by
  have hs (p : ι → Prop) : Summable fun i ↦ if p i then T i else 0 :=
    Summable.of_norm_bounded hsum fun i ↦ by
      split_ifs
      · exact le_rfl
      · simp only [norm_zero]; exact norm_nonneg _
  rw [← (hs p₁).tsum_add (hs p₂)]
  refine tsum_congr fun i ↦ ?_
  by_cases h1 : p₁ i
  · by_cases h2 : p₂ i
    · exact absurd h1 (hex i h2)
    · simp [h1, h2]
  · by_cases h2 : p₂ i
    · simp [h1, h2]
    · simp [h1, h2, h0 i h1 h2]

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The part of the translated kernel sum over `γ` satisfying `pred`. -/
def bergmanTranslateKernelOn (P : PolarizationData F) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (c : NarrowClassGroup F)
    (z' w : HilbertHalfSpace F) (pred : GL (Fin 2) F → Prop) : ℂ :=
  ∑' γ : GL2Plus F ⧸ (gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F),
    if pred γ.out.1 then bergmanTranslateTerm P k φ h c z' w γ.out.1 else 0

private lemma automorphyFactor_mul_aux' (k : ℤ) {γ₁ γ₂ : GL (Fin 2) F}
    (hγ₁ : γ₁ ∈ GL2Plus F) (hγ₂ : γ₂ ∈ GL2Plus F) (w : HilbertHalfSpace F) :
    automorphyFactor k (γ₁ * γ₂) w =
      automorphyFactor k γ₁ (γ₂ • w) * automorphyFactor k γ₂ w := by
  simpa [slash, mul_comm] using congrFun (slash_mul k hγ₁ hγ₂ (fun _ ↦ (1 : ℂ))) w

/-- The translated kernel sum converges absolutely. -/
theorem summable_bergmanTranslateTerm_norm (P : PolarizationData F) {k : ℕ} (hk : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c c' : NarrowClassGroup F) {γ₀ : GL (Fin 2) F} (hγ₀ : γ₀ ∈ GL2Plus F)
    {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫) {h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hh : h = diagEmb γ₀ * componentRep P c' * u) (z' w : HilbertHalfSpace F) :
    Summable fun γ : GL2Plus F ⧸ (gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F) ↦
      ‖bergmanTranslateTerm P k φ h c z' w γ.out.1‖ := by
  set H := (gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F) with hH
  let g₀ : GL2Plus F := ⟨γ₀, hγ₀⟩
  have hbase := (summable_bergmanPoincareKernel_norm P hk 𝔫 hφ c' c (γ₀⁻¹ • z') w).mul_left
    ‖automorphyFactor (k : ℤ) γ₀⁻¹ z'‖
  refine ((MulAction.toPerm g₀ : Equiv.Perm (GL2Plus F ⧸ H)).summable_iff).mp
    (hbase.congr fun q ↦ ?_)
  rw [Function.comp_apply, ← norm_mul]
  congr 1
  obtain ⟨ζ, hζ⟩ := QuotientGroup.mk_out_eq_mul H (g₀ * q.out)
  have hq : (MulAction.toPerm g₀ : Equiv.Perm (GL2Plus F ⧸ H)) q =
      QuotientGroup.mk (g₀ * q.out) := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  have hγ : γ₀ * q.out.1 ∈ GL2Plus F := mul_mem hγ₀ q.out.2
  have hcoe : ((g₀ * q.out * (ζ : GL2Plus F) : GL2Plus F) : GL (Fin 2) F) =
      γ₀ * q.out.1 * ((ζ : GL2Plus F) : GL (Fin 2) F) := rfl
  have hφ' : φ ((componentRep P c')⁻¹ * diagEmb q.out.1 * componentRep P c) =
      φ (h⁻¹ * diagEmb (γ₀ * q.out.1) * componentRep P c) := by
    rw [show h⁻¹ * diagEmb (γ₀ * q.out.1) * componentRep P c =
        u⁻¹ * ((componentRep P c')⁻¹ * diagEmb q.out.1 * componentRep P c) by
      rw [hh, map_mul]; group]
    exact (hφ.1 u⁻¹ ((K1 𝔫).inv_mem hu) _).symm
  have hB := bergmanKernel_smul k (inv_mem hγ₀) z' ((γ₀ * q.out.1) • w)
  rw [hq, hζ, hcoe, bergmanTranslateTerm_mul_center P 𝔫 hZ hφ h c z' w hγ
    (Subgroup.mem_subgroupOf.mp ζ.2), bergmanTranslateTerm, ← hφ', ← hB,
    show (q.out.1 : GL (Fin 2) F) • w = γ₀⁻¹ • (γ₀ * q.out.1) • w by rw [mul_smul, inv_smul_smul],
    show automorphyFactor (k : ℤ) q.out.1 w =
        automorphyFactor (k : ℤ) γ₀⁻¹ ((γ₀ * q.out.1) • w) *
          automorphyFactor (k : ℤ) (γ₀ * q.out.1) w by
      rw [← automorphyFactor_mul_aux' (k : ℤ) (inv_mem hγ₀) hγ w, inv_mul_cancel_left], map_mul]
  ring

variable (F' : Type) [Field F'] [NumberField F'] [NumberField.IsTotallyReal F'] [Algebra F' New.Ω]

/-- **Splitting of the twisted diagonal kernel by twisted type.** -/
theorem quadTwistedKernel_split {d k : ℕ} [NumberField.IsTotallyReal (quadExtField F' d)]
    (h2 : Module.finrank F' (quadExtField F' d) = 2)
    (hσ : quadExtGalAut F' d (quadExtSqrtMem F' d) = -quadExtSqrtMem F' d)
    (hk3 : 3 ≤ k) (𝔫 : (Ideal (𝓞 F'))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F' d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F' d))
        (New.𝔸f (quadExtField F' d))).toMonoidHom ε) ∈ K1 (quadExtLevel F' d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F' d)) : quadExtField F' d) ∨ Even k)
    (ψ : NarrowRayClassGroup (quadExtLevel F' d 𝔫) →* ℂˣ)
    (rep : NarrowRayClassGroup (quadExtLevel F' d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F' d 𝔫)))
    (P₀ : PolarizationData (quadExtField F' d))
    {w₁ w₂ : New.FinPlace (quadExtField F' d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F' d).toRingHom w₁ = w₂)
    {φ₀ : GL (Fin 2) (New.𝔸f (quadExtField F' d)) → ℂ}
    (hφ₀ : IsGL2TestFn (K1 (quadExtLevel F' d 𝔫)) φ₀)
    (htr₀ : ∀ g : GL (Fin 2) (New.𝔸f (quadExtField F' d)), φ₀ g ≠ 0 →
      2 ≤ detOrdAt w₁ g + detOrdAt w₂ g ∧
      Valued.v (((g * quadSigmaGL2Adele F' d g : GL (Fin 2) (New.𝔸f (quadExtField F' d))) :
        Matrix (Fin 2) (Fin 2) (New.𝔸f (quadExtField F' d))) 0 0 w₁ +
      ((g * quadSigmaGL2Adele F' d g : GL (Fin 2) (New.𝔸f (quadExtField F' d))) :
        Matrix (Fin 2) (Fin 2) (New.𝔸f (quadExtField F' d))) 1 1 w₁) = 1)
    (c : NarrowClassGroup (quadExtField F' d)) (z : HilbertHalfSpace (quadExtField F' d)) :
    (∑' γ : GL2Plus (quadExtField F' d) ⧸
        (gl2CenterUnitsIn (quadExtLevel F' d 𝔫)).subgroupOf (GL2Plus (quadExtField F' d)),
      bergmanTranslateTerm P₀ k
        (gl2Conv (K1 (quadExtLevel F' d 𝔫)) (charProjTestFn (quadExtLevel F' d 𝔫) ψ rep) φ₀)
        (quadSigmaGL2Adele F' d (componentRep P₀ c)) c (quadSigmaHalfSpace F' d z) z γ.out.1) =
    bergmanTranslateKernelOn P₀ k (quadExtLevel F' d 𝔫)
        (gl2Conv (K1 (quadExtLevel F' d 𝔫)) (charProjTestFn (quadExtLevel F' d 𝔫) ψ rep) φ₀)
        (quadSigmaGL2Adele F' d (componentRep P₀ c)) c (quadSigmaHalfSpace F' d z) z
        (IsQuadTwistedHypAt F' d) +
      bergmanTranslateKernelOn P₀ k (quadExtLevel F' d 𝔫)
        (gl2Conv (K1 (quadExtLevel F' d 𝔫)) (charProjTestFn (quadExtLevel F' d 𝔫) ψ rep) φ₀)
        (quadSigmaGL2Adele F' d (componentRep P₀ c)) c (quadSigmaHalfSpace F' d z) z
        (IsQuadTwistedElliptic F' d) := by
  have hconv : IsGL2TestFn (K1 (quadExtLevel F' d 𝔫)) (gl2Conv (K1 (quadExtLevel F' d 𝔫))
      (charProjTestFn (quadExtLevel F' d 𝔫) ψ rep) φ₀) :=
    isGL2TestFn_gl2Conv (isGL2TestFn_charProjTestFn (quadExtLevel F' d 𝔫) ψ rep) hφ₀
  obtain ⟨hγ₀, u, hu, hg⟩ := twistGamma_spec P₀ (quadExtLevel F' d 𝔫)
    (quadSigmaGL2Adele F' d (componentRep P₀ c))
  have hsum := summable_bergmanTranslateTerm_norm P₀ hk3 (quadExtLevel F' d 𝔫) hZ₀ hconv c _ hγ₀
    hu hg (quadSigmaHalfSpace F' d z) z
  have h0 : ∀ γ : GL2Plus (quadExtField F' d) ⧸
      (gl2CenterUnitsIn (quadExtLevel F' d 𝔫)).subgroupOf (GL2Plus (quadExtField F' d)),
      ¬ IsQuadTwistedHypAt F' d γ.out.1 → ¬ IsQuadTwistedElliptic F' d γ.out.1 →
      bergmanTranslateTerm P₀ k
        (gl2Conv (K1 (quadExtLevel F' d 𝔫)) (charProjTestFn (quadExtLevel F' d 𝔫) ψ rep) φ₀)
        (quadSigmaGL2Adele F' d (componentRep P₀ c)) c (quadSigmaHalfSpace F' d z) z γ.out.1 =
        0 := fun γ hhyp hell ↦ by
    have hcp : IsQuadTwistedCentral F' d γ.out.1 ∨ IsQuadTwistedParabolic F' d γ.out.1 := by
      rcases quadTwisted_trichotomy F' h2 hσ γ.out.1 with h | h | h
      · exact h
      · exact absurd h hhyp
      · exact absurd h hell
    rw [bergmanTranslateTerm, (charProj_conv_twisted_eq_zero F' hσ 𝔫 ψ rep hwσ hφ₀ htr₀ hcp
      (componentRep P₀ c)).2, zero_mul, zero_mul]
  have key := tsum_eq_add_of_split
    (fun γ : GL2Plus (quadExtField F' d) ⧸
        (gl2CenterUnitsIn (quadExtLevel F' d 𝔫)).subgroupOf (GL2Plus (quadExtField F' d)) ↦
      bergmanTranslateTerm P₀ k
        (gl2Conv (K1 (quadExtLevel F' d 𝔫)) (charProjTestFn (quadExtLevel F' d 𝔫) ψ rep) φ₀)
        (quadSigmaGL2Adele F' d (componentRep P₀ c)) c (quadSigmaHalfSpace F' d z) z γ.out.1)
    (fun γ ↦ IsQuadTwistedHypAt F' d γ.out.1) (fun γ ↦ IsQuadTwistedElliptic F' d γ.out.1)
    hsum h0 (fun γ hell ↦ (hell.not_central_parabolic_hyp F').2)
  rw [bergmanTranslateKernelOn, bergmanTranslateKernelOn]
  exact key

end Lib.HilbertGalois
