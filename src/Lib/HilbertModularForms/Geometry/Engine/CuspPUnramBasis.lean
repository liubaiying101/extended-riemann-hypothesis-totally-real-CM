module

public import Lib.HilbertModularForms.Interface.GeometricHMFEngine
public import Lib.HilbertModularForms.Geometry.Engine.CuspOrbitAlgebra
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspAdmissibilityBridge
import Lib.HilbertModularForms.Hecke.CuspFiniteness
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Basis Decomposition of `C_pkSpace` under Admissible Weight

Under `IsAdmissibleWeight p k₀ 𝔫 R` and `Even (k - k₀)`, `borelSign k R b = 1` on cusp
stabilizers (`borelSign_eq_one_of_stabilizes_cuspPUnram`). Using `Quotient.out` representatives
for the finite type `CuspPUnramFin p 𝔫`, this yields the canonical `R`-linear isomorphism
`C_pkSpace p k 𝔫 R ≃ₗ[R] (CuspPUnramFin p 𝔫 → R)` and proves `Module.Free R (C_pkSpace p k 𝔫 R)`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Finite subtype of `p`-unramified adelic cusps at level `𝔫`. -/
abbrev CuspPUnramFin (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : Type _ :=
  { c : AdelicCusp F 𝔫 // c ∈ CuspPUnram p 𝔫 }

theorem finite_cuspPUnramFin (P : PolarizationData F) (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Finite (CuspPUnramFin p 𝔫) :=
  let _ : Finite (AdelicCusp F 𝔫) := finite_adelicCusp P 𝔫
  Subtype.finite

omit [NumberField.IsTotallyReal F] in
lemma borelSign_inv_eq {k : ℤ} {R : Type*} [CommRing R] (b : GL (Fin 2) F)
    (hb : b ∈ BorelPlus F) : borelSign k R b⁻¹ = borelSign k R b := by
  have hm := borelSign_mul k R (inv_mem hb) hb
  rw [inv_mul_cancel, borelSign_one] at hm
  have hsq : borelSign k R b * borelSign k R b = 1 := by rw [← sq]; exact borelSign_sq k R b
  calc borelSign k R b⁻¹ = borelSign k R b⁻¹ * (borelSign k R b * borelSign k R b) := by
        rw [hsq, mul_one]
    _ = (borelSign k R b⁻¹ * borelSign k R b) * borelSign k R b := by ring
    _ = borelSign k R b := by rw [← hm, one_mul]

/-- Canonical `R`-linear isomorphism `C_pkSpace p k 𝔫 R ≃ₗ[R] (CuspPUnramFin p 𝔫 → R)` whenever
`IsAdmissibleWeight p k₀ 𝔫 R` holds with `Even (k - k₀)`. -/
def C_pkSpace_equiv_cuspPUnram_pi {p k₀ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {R : Type} [CommRing R]
    (hadm : IsAdmissibleWeight p k₀ 𝔫 R) {k : ℤ} (hk : Even (k - (k₀ : ℤ))) :
    C_pkSpace p k 𝔫 R ≃ₗ[R] (CuspPUnramFin p 𝔫 → R) := by
  classical
  let toFun : C_pkSpace p k 𝔫 R →ₗ[R] (CuspPUnramFin p 𝔫 → R) :=
    { toFun := fun φ c ↦ φ.1 c.1.out
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective toFun := fun φ₁ φ₂ h ↦ Subtype.ext <| funext fun g ↦ by
    by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫
    · obtain ⟨b, hb, u, hu, hgu⟩ := Quotient.exact (Quotient.out_eq (mkAdelicCusp 𝔫 g))
      have hout : φ₁.1 (mkAdelicCusp 𝔫 g).out = φ₂.1 (mkAdelicCusp 𝔫 g).out :=
        congrFun h ⟨mkAdelicCusp 𝔫 g, hg⟩
      rw [hgu, φ₁.2.2.1 _ u hu, φ₂.2.2.1 _ u hu, φ₁.2.2.2 _ b hb, φ₂.2.2.2 _ b hb, hout]
    · rw [φ₁.2.1 g hg, φ₂.2.1 g hg]
  have hwd : ∀ (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (_hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      {b₁ b₂ : GL (Fin 2) F} (hb₁ : b₁ ∈ BorelPlus F) (hb₂ : b₂ ∈ BorelPlus F)
      {u₁ u₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu₁ : u₁ ∈ K1 𝔫) (hu₂ : u₂ ∈ K1 𝔫)
      (h1 : g = diagEmb b₁ * (mkAdelicCusp 𝔫 g).out * u₁)
      (h2 : g = diagEmb b₂ * (mkAdelicCusp 𝔫 g).out * u₂),
      borelSign k R b₁ = borelSign k R b₂ := by
    intro g hg b₁ b₂ hb₁ hb₂ u₁ u₂ hu₁ hu₂ h1 h2
    have hstab : diagEmb (b₂⁻¹ * b₁) * (mkAdelicCusp 𝔫 g).out * (u₁ * u₂⁻¹) =
        (mkAdelicCusp 𝔫 g).out := by
      rw [map_mul, map_inv]
      calc diagEmb b₂⁻¹ * diagEmb b₁ * (mkAdelicCusp 𝔫 g).out * (u₁ * u₂⁻¹)
          = diagEmb b₂⁻¹ * (diagEmb b₁ * (mkAdelicCusp 𝔫 g).out * u₁) * u₂⁻¹ := by
            simp only [mul_assoc]
        _ = diagEmb b₂⁻¹ * (diagEmb b₂ * (mkAdelicCusp 𝔫 g).out * u₂) * u₂⁻¹ := by
            conv_lhs => rw [← h1, h2]
        _ = (diagEmb b₂⁻¹ * diagEmb b₂) * (mkAdelicCusp 𝔫 g).out * (u₂ * u₂⁻¹) := by
            simp only [mul_assoc]
        _ = (mkAdelicCusp 𝔫 g).out := by
            rw [← map_mul, inv_mul_cancel, map_one, one_mul, mul_inv_cancel, mul_one]
    have hg_out : mkAdelicCusp 𝔫 (mkAdelicCusp 𝔫 g).out ∈ CuspPUnram p 𝔫 := by
      rwa [show mkAdelicCusp 𝔫 (mkAdelicCusp 𝔫 g).out = mkAdelicCusp 𝔫 g from
        Quotient.out_eq (mkAdelicCusp 𝔫 g)]
    have hs := borelSign_eq_one_of_stabilizes_cuspPUnram (R := R) (R' := R) hadm hk hg_out
      (mul_mem (inv_mem hb₂) hb₁) (mul_mem hu₁ (inv_mem hu₂)) hstab
    rw [borelSign_mul k R (inv_mem hb₂) hb₁, borelSign_inv_eq b₂ hb₂] at hs
    calc borelSign k R b₁ = (borelSign k R b₂ * borelSign k R b₂) * borelSign k R b₁ := by
          rw [← sq, borelSign_sq, one_mul]
      _ = borelSign k R b₂ * (borelSign k R b₂ * borelSign k R b₁) := by ring
      _ = borelSign k R b₂ := by rw [hs, mul_one]
  have hsurj : Function.Surjective toFun := fun v ↦ by
    let ψ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R := fun g ↦
      if hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then
        let h := Quotient.exact (Quotient.out_eq (mkAdelicCusp 𝔫 g))
        borelSign k R h.choose * v ⟨mkAdelicCusp 𝔫 g, hg⟩
      else 0
    have hψ_val : ∀ (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
        {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F) {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫)
        (heq : g = diagEmb b * (mkAdelicCusp 𝔫 g).out * u),
        ψ g = borelSign k R b * v ⟨mkAdelicCusp 𝔫 g, hg⟩ := fun g hg b hb u hu heq ↦ by
      simp only [ψ, hg, ↓reduceDIte]
      have hspec := Quotient.exact (Quotient.out_eq (mkAdelicCusp 𝔫 g))
      obtain ⟨hb₀, u₀, hu₀, hgu₀⟩ := hspec.choose_spec
      rw [hwd g hg hb₀ hb hu₀ hu hgu₀ heq]
    have hmk_u : ∀ (g u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]), u ∈ K1 𝔫 →
        mkAdelicCusp 𝔫 (g * u) = mkAdelicCusp 𝔫 g := fun g u hu ↦
      Quotient.sound ⟨1, one_mem _, u⁻¹, inv_mem hu, by
        rw [map_one, one_mul, mul_assoc, mul_inv_cancel, mul_one]⟩
    have hmk_b : ∀ (b : GL (Fin 2) F) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]), b ∈ BorelPlus F →
        mkAdelicCusp 𝔫 (diagEmb b * g) = mkAdelicCusp 𝔫 g := fun b g hb ↦
      Quotient.sound ⟨b⁻¹, inv_mem hb, 1, one_mem _, by
        rw [map_inv, ← mul_assoc, inv_mul_cancel, one_mul, mul_one]⟩
    refine ⟨⟨ψ, fun g hg ↦ by simp [ψ, hg], fun g u hu ↦ ?_, fun g b hb ↦ ?_⟩, funext fun c ↦ ?_⟩
    · by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫
      · have hg' : mkAdelicCusp 𝔫 (g * u) ∈ CuspPUnram p 𝔫 := by rwa [hmk_u g u hu]
        obtain ⟨b₀, hb₀, u₀, hu₀, hgu₀⟩ := Quotient.exact (Quotient.out_eq (mkAdelicCusp 𝔫 g))
        have hgu' : g * u = diagEmb b₀ * (mkAdelicCusp 𝔫 (g * u)).out * (u₀ * u) := by
          rw [hmk_u g u hu]; conv_lhs => rw [hgu₀]
          rw [mul_assoc]
        rw [hψ_val (g * u) hg' hb₀ (mul_mem hu₀ hu) hgu', hψ_val g hg hb₀ hu₀ hgu₀]
        simp only [hmk_u g u hu]
      · have hg' : mkAdelicCusp 𝔫 (g * u) ∉ CuspPUnram p 𝔫 := by rwa [hmk_u g u hu]
        simp [ψ, hg', hg]
    · by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫
      · have hg' : mkAdelicCusp 𝔫 (diagEmb b * g) ∈ CuspPUnram p 𝔫 := by rwa [hmk_b b g hb]
        obtain ⟨b₀, hb₀, u₀, hu₀, hgu₀⟩ := Quotient.exact (Quotient.out_eq (mkAdelicCusp 𝔫 g))
        have hbg : diagEmb b * g =
            diagEmb (b * b₀) * (mkAdelicCusp 𝔫 (diagEmb b * g)).out * u₀ := by
          rw [hmk_b b g hb]; conv_lhs => rw [hgu₀]
          rw [map_mul]; simp only [mul_assoc]
        rw [hψ_val (diagEmb b * g) hg' (mul_mem hb hb₀) hu₀ hbg,
          hψ_val g hg hb₀ hu₀ hgu₀, borelSign_mul k R hb hb₀, mul_assoc]
        simp only [hmk_b b g hb]
      · have hg' : mkAdelicCusp 𝔫 (diagEmb b * g) ∉ CuspPUnram p 𝔫 := by rwa [hmk_b b g hb]
        simp [ψ, hg', hg]
    · have hcq : mkAdelicCusp 𝔫 c.1.out = c.1 := Quotient.out_eq c.1
      have hcout : mkAdelicCusp 𝔫 c.1.out ∈ CuspPUnram p 𝔫 := by rw [hcq]; exact c.2
      have hself : c.1.out = diagEmb (1 : GL (Fin 2) F) * (mkAdelicCusp 𝔫 c.1.out).out * 1 := by
        rw [map_one, one_mul, mul_one]; conv_rhs => rw [hcq]
      have hval := hψ_val c.1.out hcout (one_mem _) (one_mem _) hself
      rw [borelSign_one, one_mul] at hval
      exact hval.trans (by simp [hcq])
  exact LinearEquiv.ofBijective toFun ⟨hinj, hsurj⟩

/-- Under `IsAdmissibleWeight p k₀ 𝔫 R` and `Even (k - k₀)`, `C_pkSpace p k 𝔫 R` is a finite
free `R`-module. -/
theorem C_pkSpace_moduleFree_of_isAdmissibleWeight (P : PolarizationData F) {p k₀ : ℕ}
    {𝔫 : (Ideal (𝓞 F))⁰} {R : Type} [CommRing R] [StrongRankCondition R]
    (hadm : IsAdmissibleWeight p k₀ 𝔫 R) {k : ℤ} (hk : Even (k - (k₀ : ℤ))) :
    Module.Free R (C_pkSpace p k 𝔫 R) := by
  let _ : Finite (CuspPUnramFin p 𝔫) := finite_cuspPUnramFin P p 𝔫
  let _ : Fintype (CuspPUnramFin p 𝔫) := Fintype.ofFinite _
  exact Module.Free.of_equiv (C_pkSpace_equiv_cuspPUnram_pi hadm hk).symm

end Lib.HilbertModularForms.Geometry.Engine
