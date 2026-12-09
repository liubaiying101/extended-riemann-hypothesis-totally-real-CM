module

public import Lib.HilbertGalois.Quaternion.EllOrbitalTwist
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalMatch
public import Lib.HilbertGalois.Quaternion.QuadTwistedBergman
public import Lib.HilbertGalois.Quaternion.QuadTwistedConj
public import Lib.HilbertGalois.Quaternion.QuadTwistedTraceT2
public import Lib.HilbertGalois.Quaternion.SubLevelTraceBase
public import Lib.HilbertGalois.Quaternion.SubLevelTraceSpectral
import Lib.HilbertGalois.Quaternion.DetTwistCharacter
import Lib.HilbertGalois.Quaternion.DetTwistConv

/-!
# Twisted Bergman trace formula on `F₀ = F(√d)` and ramified-base trace formula on `F`

1. `finiteDimensional_cuspForms_quadRamBase` (re-exported from `GL2SubLevelFiniteDim`):
   `CuspForms k (quadRamBaseSubgroup F d 𝔫)` is finite-dimensional over `ℂ`.
2. `gl2_twisted_bergman_trace_eq_ellipticSum` (re-exported from `QuadTwistedTraceT2`):
   expresses `Tr(σ ∘ φ₀ | CuspFormsChar k 𝔫₀ χ₀)` as the explicit twisted elliptic orbital sum of
   `charProjTestFn 𝔫₀ χ₀ rep₀ ⋆ φ₀`.
3. `gl2_ramBase_bergman_trace_eq_ellipticSum`: expresses
   `Tr(φ | CuspForms k (quadRamBaseSubgroup F d 𝔫))` as `[K_ram : K'']⁻¹` times the `K₁(𝔪)`-level
   elliptic orbital sum of the conjugation average `quadRamConjAvg F d 𝔫 φ`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Elliptic orbital term at level `quadRamBaseSubgroup F d 𝔫` on `GL₂(F)` (double-coset quotient
weighted by `(gl2SubEllStabCard)⁻¹`). -/
def gl2RamBaseEllOrbitalTerm (d k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (φ : GL (Fin 2) (New.𝔸f F) → ℂ)
    (c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsInSub F (quadRamBaseSubgroup F d 𝔫))) : ℂ :=
  let γ := c'.out.out
  if IsTotallyImaginaryElliptic γ then
    (∏ τ : InfinitePlace F, (ellOrbital1D k (ellAngle γ τ) + ellOrbital1D k (-ellAngle γ τ))) *
      ∑' q : Quotient (gl2SubEllDoubleCosetSetoid F (quadRamBaseSubgroup F d 𝔫) γ),
        ((gl2SubEllStabCard F (quadRamBaseSubgroup F d 𝔫) γ q.out : ℂ)⁻¹) *
          φ (q.out⁻¹ * diagEmb γ * q.out)
  else 0

/-- **Ramified-base Bergman trace formula on `F`**: for `φ` bi-invariant under
`quadRamBaseSubgroup F d 𝔫` with `SupportedOnTrUnitDetPos v₀ φ` (`v₀ ∉ quadRamSet F d`),
`Tr(φ | CuspForms k K_ram)` equals `[K_ram : K'']⁻¹` times the `K₁(𝔪)`-level elliptic orbital
sum of the `K₁(𝔪) / quadRamCore`-conjugation average `quadRamConjAvg F d 𝔫 φ`. -/
theorem gl2_ramBase_bergman_trace_eq_ellipticSum
    (hg : 2 ≤ Module.finrank ℚ F) (d k : ℕ) (hd : d.Prime) (hd8 : d % 8 = 1)
    (hk_odd : Odd k) (hk3 : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    (hsq : ∀ ε : (𝓞 F)ˣ, (∀ τ : InfinitePlace F, 0 < realEmb τ ((ε : 𝓞 F) : F)) →
      ∀ v : New.FinPlace F, (d : 𝓞 F) ∈ v.asIdeal → ∃ x : 𝓞 F, (ε : 𝓞 F) - x ^ 2 ∈ v.asIdeal)
    (v₀ : HeightOneSpectrum (𝓞 F)) (hv₀ : v₀ ∉ quadRamSet F d)
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ)
    (hpres : ∀ f ∈ CuspForms (k : ℤ) (quadRamBaseSubgroup F d 𝔫),
      gl2ConvOp (quadRamBaseSubgroup F d 𝔫) φ f ∈ CuspForms (k : ℤ) (quadRamBaseSubgroup F d 𝔫))
    (htr : SupportedOnTrUnitDetPos v₀ φ) :
    haveI : FiniteDimensional ℂ (CuspForms (k : ℤ) (quadRamBaseSubgroup F d 𝔫)) :=
      finiteDimensional_cuspForms_quadRamBase F d (k : ℤ) 𝔫
    LinearMap.trace ℂ (CuspForms (k : ℤ) (quadRamBaseSubgroup F d 𝔫))
      ((gl2ConvLin (quadRamBaseSubgroup F d 𝔫) hφ).restrict hpres) =
    ((quadRamCore F d 𝔫).relIndex (quadRamBaseSubgroup F d 𝔫) : ℂ)⁻¹ *
      ∑' c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn (quadRamModulus F d 𝔫)),
        gl2EllOrbitalTerm k (quadRamModulus F d 𝔫) (quadRamConjAvg F d 𝔫 φ) c' := by
  let _ := hd; let _ := hk_odd
  let _ := Fintype.ofFinite (QuadRamQuot F d 𝔫)
  let _ := Fintype.ofFinite (QuadRamChar F d 𝔫)
  let 𝔪 := quadRamModulus F d 𝔫
  have hZₘ : ∀ ε : (𝓞 F)ˣ,
      scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) ∈ K1 𝔪 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k :=
    fun ε hε ↦ hZ ε (K1_quadRamModulus_le F d 𝔫 hε)
  let ρ : QuadRamChar F d 𝔫 → (New.𝔸f F)ˣ →* ℂˣ :=
    fun ψ ↦ (exists_detTwistChar F hd8 𝔫 hsq ψ).choose
  have hρ : ∀ ψ : QuadRamChar F d 𝔫,
      (∀ u : K1 𝔪, (ρ ψ u.1.det : ℂ) = evalQuadRamChar F ψ u) ∧
      (∀ γ ∈ GL2Plus F, ρ ψ (diagEmb γ).det = 1) :=
    fun ψ ↦ (exists_detTwistChar F hd8 𝔫 hsq ψ).choose_spec
  have hspec := trace_quadRamBase_eq_sum_detTwist F (k := (k : ℤ)) 𝔫 hφ hpres ρ hρ
  have hφ'' := isGL2TestFn_quadRamCore_of_quadRamBase F hφ
  have hψ_tr (ψ : QuadRamChar F d 𝔫) :
      LinearMap.trace ℂ (CuspForms (k : ℤ) (K1 𝔪))
          ((gl2ConvLin (K1 𝔪) (isGL2TestFn_K1_detTwistTestFn F (hρ ψ).1 hφ'')).restrict
            (fun _ hf ↦ gl2ConvOp_mem_cuspForms_of_isGL2TestFn F
              (isGL2TestFn_K1_detTwistTestFn F (hρ ψ).1 hφ'') hf)) =
        ∑' c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔪),
          gl2EllOrbitalTerm k 𝔪 (detTwistTestFn F (ρ ψ) (quadRamTestProj F d 𝔫 ψ φ)) c' := by
    have hΦ_ψ := isGL2TestFn_K1_detTwistTestFn F (hρ ψ).1 hφ''
    have htr_ψ := supportedOnTrUnitDetPos_detTwistTestFn F (ψ := ψ) (ρ ψ) hv₀ hφ htr
    exact gl2_bergman_trace_eq_ellipticSum_of_trUnit F hg hk3 𝔪 hZₘ v₀ hΦ_ψ htr_ψ
  rw [Finset.sum_congr rfl fun ψ _ ↦ hψ_tr ψ] at hspec
  rw [tsum_gl2EllOrbitalTerm_sum_quadRamTestProj F k 𝔫 hφ'' ρ hρ] at hspec
  have hcard : (Nat.card (QuadRamQuot F d 𝔫) : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul] at hspec
  have havg_eq : (fun x ↦ ∑ q : QuadRamQuot F d 𝔫, φ (q.out.1 * x * q.out.1⁻¹)) =
      quadRamConjAvg F d 𝔫 φ := by
    ext x; exact (quadRamConjAvg_eq_sum F φ x).symm
  rw [havg_eq] at hspec
  have : Finite (quadRamBaseSubgroup F d 𝔫 ⧸
      (quadRamCore F d 𝔫).subgroupOf (quadRamBaseSubgroup F d 𝔫)) :=
    finite_quadRamBaseQuot F d 𝔫
  have hrel_pos : 0 < (quadRamCore F d 𝔫).relIndex (quadRamBaseSubgroup F d 𝔫) := by
    rw [Subgroup.relIndex, Subgroup.index_eq_card]
    exact Nat.card_pos
  have hrel_ne : ((quadRamCore F d 𝔫).relIndex (quadRamBaseSubgroup F d 𝔫) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hrel_pos.ne'
  rw [← hspec, ← mul_assoc, inv_mul_cancel₀ hrel_ne, one_mul]

end Lib.HilbertGalois
