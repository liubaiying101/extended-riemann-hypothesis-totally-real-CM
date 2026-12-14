module

public import Lib.BrumerStark.Statement.GoodBase
public import Lib.General.LinearAlgebra.MatrixPolynomials
public import Lib.HilbertGalois.Interface.CarayolShimura
import Lib.HilbertGalois.Carayol.OddnessArtinSign
import Lib.HilbertGalois.Glue.EvenDegreeLimit
import Lib.HilbertGalois.Glue.FieldOddDescent
import Lib.HilbertGalois.Glue.IntegralOddDescent

/-!
# Split-Prime Final Bridge: `SplitPrimeTwoPlaceProp → HilbertGalRepExistenceProp`

Assembles the two-place geometric realization contract `SplitPrimeTwoPlaceProp` over good base
fields `Lib.BrumerStark.GoodBase F` with `FieldOddDescent`, `OddnessArtinSign`, and
`IntegralOddDescent` to discharge `HilbertGalRepExistenceProp`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix Polynomial
  Lib.HilbertModularForms Lib.HilbertGalois.Glue
open scoped NumberField nonZeroDivisors Matrix Pointwise

namespace Lib.HilbertGalois.Carayol

/-- Two-place geometric realization contract over good base fields `F`. -/
abbrev SplitPrimeTwoPlaceProp : Prop :=
  ∀ {ℓ : ℕ} [New.ThePrime ℓ] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Algebra F New.Ω],
    Lib.BrumerStark.GoodBase F →
    ∀ {u v₀ : New.FinPlace F}, (ℓ : 𝓞 F) ∈ u.asIdeal → (ℓ : 𝓞 F) ∈ v₀.asIdeal → u ≠ v₀ →
    ∀ {k : ℕ}, Odd k → 3 ≤ k →
    ∀ {𝔫 : (Ideal (𝓞 F))⁰},
      (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1) →
    ∀ {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O']
      [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}, Function.Injective ι →
    ∀ (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) {ψ : NarrowRayClassGroup 𝔫 →* O'ˣ} {f : AdelicFn F},
      f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ) → f ≠ 0 →
      ∀ {a α : HeightOneSpectrum (𝓞 F) → O'},
      (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
        heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f) →
      (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
        heckeU (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (α v) • f) →
      (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → IsUnit (α v)) →
      ∃ R : New.GalRep ℓ F (Fin 2), Continuous R ∧ New.IsTraceNondeg R ∧
        ∀ v : New.FinPlace F, ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
          ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
            (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, R g = 1) ∧
            ∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
              (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = j (a v) ∧
              (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det =
                j (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1))

/-- Geometric-Frobenius realization over a good base field `F` at every place away from `𝔫ℓ`,
from the two-place contract `hTwoPlace : SplitPrimeTwoPlaceProp`. -/
theorem exists_geom_rep_all_degrees_splitPrime_of_twoPlace (hTwoPlace : SplitPrimeTwoPlaceProp)
    {ℓ : ℕ} [New.ThePrime ℓ]
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (hGood : Lib.BrumerStark.GoodBase F)
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰}
    (h𝔫 : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    {ι : O' →+* ℂ} (hι : Function.Injective ι) (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)
    {ψ : NarrowRayClassGroup 𝔫 →* O'ˣ} {f : AdelicFn F}
    (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ)) (hf0 : f ≠ 0)
    {a α : HeightOneSpectrum (𝓞 F) → O'}
    (ha : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f)
    (hα : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
      heckeU (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (α v) • f)
    (hαu : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → IsUnit (α v)) :
    ∃ R : New.GalRep ℓ F (Fin 2), Continuous R ∧ New.IsTraceNondeg R ∧
      ∀ v : New.FinPlace F, ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
          (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, R g = 1) ∧
          ∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
            (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = j (a v) ∧
            (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det =
              j (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1)) := by
  obtain ⟨u, v₀, huv, hu, hv₀⟩ := hGood.exists_two_places ℓ
  exact hTwoPlace hGood hu hv₀ huv hk_odd hk3 h𝔫 hι j hf hf0 ha hα hαu

/-- Split-Prime Main Bridge parameterized by `hTwoPlace : SplitPrimeTwoPlaceProp`: over a good base
field the geometric realization of `exists_geom_rep_all_degrees_splitPrime_of_twoPlace` descends to
an integral, semisimple, odd representation in arithmetic Frobenius conventions. -/
theorem hilbertGalRepExistence_of_jl_and_splitPrimeCarayol_of_twoPlace
    (hTwoPlace : SplitPrimeTwoPlaceProp) : HilbertGalRepExistenceProp := by
  intro ℓ hℓ F _ _ _ _ hGood k hk_odd hk3 𝔫 h𝔫 O' _ _ _ _ _ ι hι ψ f hf hf0 a α ha hα hαu
  have : New.ThePrime ℓ := ⟨⟩
  have hdeg : 2 ≤ Module.finrank ℚ F := hGood.two_le_finrank
  obtain ⟨j⟩ := exists_padicAlgHom_of_finite_dvr (ℓ := ℓ) hι
  obtain ⟨R_geom, hRg_cont, hRg_nd, hRg_good⟩ :=
    exists_geom_rep_all_degrees_splitPrime_of_twoPlace hTwoPlace hGood hk_odd hk3 h𝔫 hι j hf hf0 ha hα hαu
  let S : Set (New.FinPlace F) := {v | v.asIdeal ∣ 𝔫.1 ∨ (ℓ : 𝓞 F) ∈ v.asIdeal}
  let dO' : New.FinPlace F → O' := fun v ↦ charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1)
  obtain ⟨R, hR_cont, hR_nd, hR_good⟩ :=
    exists_arith_rep_of_geom (S := S) (a := fun v ↦ j (a v)) (d := fun v ↦ j (dO' v))
      hRg_cont hRg_nd (fun v hv A hA ↦ hRg_good v (fun hdvd ↦ hv (Or.inl hdvd)) (fun hmem ↦ hv (Or.inr hmem)) A hA)
  let S_fin : Finset (New.FinPlace F) := (Ideal.finite_factors (nonZeroDivisors.ne_zero 𝔫.2)).toFinset
  have hS_sub : ∀ v : New.FinPlace F, v ∉ S_fin → v ∉ S := fun v hv hvs ↦ by
    have hndvd : ¬ v.asIdeal ∣ 𝔫.1 := by simpa [S_fin] using hv
    exact hvs.elim hndvd (fun hmem ↦ hndvd (h𝔫 v hmem))
  have htr : ∀ g : Gal(New.Ω/F), ∃ t : O', (R g).val.trace = j t :=
    trace_mem_range_of_chebotarev j hR_cont (S := S_fin) fun v hv A hA σ hσ ↦
      ⟨a v, (hR_good v (hS_sub v hv) A hA).2 σ hσ |>.1⟩
  have hodd : ∀ c : Gal(New.Ω/F), New.IsComplexConj c → (R c : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = -1 :=
    det_complexConj_eq_neg_one_of_cuspForm hdeg hk_odd hι j hf hf0 hR_cont
      (fun v hv1 hv2 A hA g hg ↦ (hR_good v (fun h ↦ h.elim hv1 hv2) A hA).1 g hg)
      (fun v hv1 hv2 A hA σ hσ ↦ (hR_good v (fun h ↦ h.elim hv1 hv2) A hA).2 σ hσ |>.2)
  obtain ⟨ρ, hρ_cont, hρ_ss, hρ_good, hρ_odd⟩ :=
    exists_integral_semisimple_of_odd_arith j hR_cont hR_nd htr exists_complexConj_of_isTotallyReal hodd
      (S := S) (a := a) (d := dO') hR_good
  exact ⟨ρ, hρ_cont, hρ_ss, fun v hv1 hv2 A hA g hg ↦ (hρ_good v (fun h ↦ h.elim hv1 hv2) A hA).1 g hg,
    fun v hv1 hv2 A hA σ hσ ↦ (hρ_good v (fun h ↦ h.elim hv1 hv2) A hA).2 σ hσ |>.1,
    fun v hv1 hv2 A hA σ hσ ↦ (hρ_good v (fun h ↦ h.elim hv1 hv2) A hA).2 σ hσ |>.2, hρ_odd⟩

end Lib.HilbertGalois.Carayol
