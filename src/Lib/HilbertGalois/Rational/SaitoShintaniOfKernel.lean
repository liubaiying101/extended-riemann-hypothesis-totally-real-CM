module

public import Lib.HilbertGalois.Rational.BCCoeffDefs
public import Lib.HilbertGalois.Rational.SaitoShintaniDefs
import Lib.HilbertGalois.Rational.BCQExpCriterion
import Lib.HilbertGalois.Rational.RatCoeffRecursion
import Lib.HilbertGalois.Rational.RatCoeffSupport
import Lib.HilbertGalois.Rational.RatFirstCoeffShift

/-!
# `SaitoShintaniLiftProp` from the theta-kernel lift property

Given the hypotheses of `SaitoShintaniLiftProp` for `f`:
1. `exists_ratCoeff_ne_zero_smooth` + `exists_eigen_ratCoeff_one` produce `g ∈ S_k(𝔫, ψ)` with the
   same `T_v` (`v ∤ 𝔫`) and `U_v` (`v ∣ ℓ`) eigenvalues as `f` and `ratCoeff P k g 1 ≠ 0`;
2. `KernelLiftProp` applied to `g` gives `F` at level `𝔫 d 𝓞_{K_d}` with
   `qExp F = C₁ · bcCoeff + C₂ · bcShift` (`b = ratCoeff P k g`);
3. `isRatHeckeSeq_ratCoeff` / `ratCoeff_mul_of_heckeU` give the recursions for `b = ratCoeff P k g`;
4. `saitoShintani_conclusion_of_qExp` concludes (`P := Classical.arbitrary _`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms
  TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace Lib.HilbertGalois.Rational

/-- **Gate 1 reduction:** the explicit theta-kernel contract implies `SaitoShintaniLiftProp`. -/
theorem saitoShintaniLiftProp_of_kernelLift (h : KernelLiftProp) : SaitoShintaniLiftProp := by
  intro d ℓ k T _ hℓ_odd _ hk_odd hk3 𝔫 hℓ_dvd hsplit O' _ _ _ _ _ ι hι ψ f hf hf0 a α hT hU _
  have hk1 : 1 ≤ k := by omega
  let P : PolarizationData ℚ := Classical.arbitrary _
  let χ := (Units.map ι.toMonoidHom).comp ψ
  obtain ⟨n, hn, hsmooth, hfn⟩ :=
    exists_ratCoeff_ne_zero_smooth hk1 P 𝔫 χ hf hf0 (fun v ↦ ι (a v)) hT
  obtain ⟨g, hg, hg1, hgeig⟩ := exists_eigen_ratCoeff_one hk1 P 𝔫 χ hf hn hsmooth
  have hgT : ∀ v : HeightOneSpectrum (𝓞 ℚ), ¬ v.asIdeal ∣ 𝔫.1 →
      heckeT (k : ℤ) 𝔫 (primeIdeal0 v) g = ι (a v) • g :=
    fun v hv ↦ hgeig v (ι (a v)) (hT v hv)
  have hgU : ∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal →
      heckeU (k : ℤ) 𝔫 (primeIdeal0 v) g = ι (α v) • g :=
    fun v hv ↦ hgeig v (ι (α v)) (hU v hv)
  obtain ⟨P', ε, C₁, C₂, wd, F, hε, hεℓ, hwd, hC, hF, hcoeff⟩ :=
    h hℓ_odd hk_odd hk3 𝔫 hℓ_dvd hsplit ι hι ψ P g hg a α hgT hgU
  have hb : IsRatHeckeSeq k 𝔫 ι ψ a (ratCoeff P (k : ℤ) g) :=
    isRatHeckeSeq_ratCoeff hk1 P 𝔫 ι ψ a hg hgT
  have hbU : ∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal → ∀ m : ℕ,
      ratCoeff P (k : ℤ) g (ℓ * m) = ι (α v) * ratCoeff P (k : ℤ) g m :=
    fun v hv m ↦ ratCoeff_mul_of_heckeU hk1 Fact.out P 𝔫 χ hg v hv (hℓ_dvd v hv)
      (ι (α v)) (hgU v hv) m
  obtain ⟨hF0, hFT, hFU⟩ := saitoShintani_conclusion_of_qExp hℓ_odd hk3 𝔫 hℓ_dvd hsplit ι ψ a α
    P' ε (ratCoeff P (k : ℤ) g) C₁ C₂ wd hwd F hε hεℓ hb hbU (by rw [hg1]; exact hfn) hC hF hcoeff
  exact ⟨F, hF, hF0, hFT, hFU⟩

end Lib.HilbertGalois.Rational
