module

public import Lib.HilbertGalois.Carayol.IntegralOddDescent
public import Lib.HilbertGalois.Carayol.OddnessArtinSign
public import Lib.HilbertGalois.Interface.CarayolShimura
import Lib.HilbertGalois.Carayol.EvenDegreeLimit
import Lib.HilbertGalois.Carayol.FieldOddDescent
import Lib.HilbertGalois.Glue.GlueHelpers

/-!
# Final bridge: `QuaternionJLProp → CarayolShimuraProp → HilbertGalRepExistenceProp` (`G-#3b`)

Assembles `EvenDegreeLimit` (`exists_geom_rep_even_two_places`), `FieldOddDescent`
(`exists_arith_rep_of_geom`, `trace_mem_range_of_chebotarev`), `OddnessArtinSign`
(`exists_complexConj_of_isTotallyReal`, `det_complexConj_eq_neg_one_of_cuspForm`), and
`IntegralOddDescent` (`exists_integral_semisimple_of_odd_arith`) to discharge seam `G-#3b`
(`HilbertGalRepExistenceProp`) for ALL primes `ℓ` (including `ℓ = 2`), all totally real good base
fields `F` (`Lib.BrumerStark.GoodBase F`), and all odd weights `k ≥ 3`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
  Lib.HilbertModularForms Lib.BrumerStark Lib.HilbertGalois.Glue
open scoped NumberField nonZeroDivisors Matrix

namespace Lib.HilbertGalois.Carayol

/-- Every finite `ℤ_[ℓ]`-DVR `O'` admitting an injective ring homomorphism `ι : O' →+* ℂ`
admits a `ℤ_[ℓ]`-algebra embedding `j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ`. -/
theorem exists_padicAlgHom_of_finite_dvr {ℓ : ℕ} [New.ThePrime ℓ]
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    {ι : O' →+* ℂ} (hι : Function.Injective ι) :
    Nonempty (O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) := by
  obtain ⟨j, -, -⟩ := exists_padicIso_compatible ι hι Set.countable_empty
  exact ⟨j⟩

/-- **Main Bridge Theorem (`G-#2` + `G-#3a` → `G-#3b`)**: `QuaternionJLProp` and
`CarayolShimuraProp` imply `HilbertGalRepExistenceProp` for ALL primes `ℓ` (including `ℓ = 2`),
all totally real good base fields `F` (`Lib.BrumerStark.GoodBase F`), odd parallel weights `k ≥ 3`,
and arbitrary nebentypus `ψ`.

A good base field has even degree and two distinct places `u ≠ v₀` above `ℓ`, which is exactly the
setting of the even-degree two-place geometric realization `exists_geom_rep_even_two_places`. -/
theorem hilbertGalRepExistence_of_jl_and_carayol
    (hJL : QuaternionJLProp) (hCar : CarayolShimuraProp) :
    HilbertGalRepExistenceProp := by
  intro ℓ hℓ F _ _ _ _ hGood k hk_odd hk3 𝔫 h𝔫 O' _ _ _ _ _ ι hι ψ f hf hf0 a α ha hα hαu
  have : New.ThePrime ℓ := ⟨⟩
  have hdeg : 2 ≤ Module.finrank ℚ F := hGood.two_le_finrank
  obtain ⟨j⟩ := exists_padicAlgHom_of_finite_dvr (ℓ := ℓ) hι
  obtain ⟨u, v₀, huv, hu, hv₀⟩ := hGood.exists_two_places ℓ
  obtain ⟨R_geom, hRg_cont, hRg_nd, hRg_good⟩ :=
    exists_geom_rep_even_two_places hJL hCar hdeg hGood.1 hu hv₀ huv hk_odd hk3 h𝔫 hι j
      hf hf0 ha hα hαu
  let S : Set (New.FinPlace F) := {v | v.asIdeal ∣ 𝔫.1 ∨ (ℓ : 𝓞 F) ∈ v.asIdeal}
  let dO' : New.FinPlace F → O' := fun v ↦
    charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1)
  obtain ⟨R, hR_cont, hR_nd, hR_good⟩ :=
    exists_arith_rep_of_geom (S := S) (a := fun v ↦ j (a v)) (d := fun v ↦ j (dO' v))
      hRg_cont hRg_nd (fun v hv A hA ↦ hRg_good v (fun hdvd ↦ hv (Or.inl hdvd))
        (fun hmem ↦ hv (Or.inr hmem)) A hA)
  let S_fin : Finset (New.FinPlace F) :=
    (Ideal.finite_factors (nonZeroDivisors.ne_zero 𝔫.2)).toFinset
  have hS_sub : ∀ v : New.FinPlace F, v ∉ S_fin → v ∉ S := by
    intro v hv hvs
    have hndvd : ¬ v.asIdeal ∣ 𝔫.1 := by simpa [S_fin] using hv
    exact hvs.elim hndvd (fun hmem ↦ hndvd (h𝔫 v hmem))
  have htr : ∀ g : Gal(New.Ω/F), ∃ t : O', (R g).val.trace = j t :=
    trace_mem_range_of_chebotarev j hR_cont (S := S_fin) fun v hv A hA σ hσ ↦
      ⟨a v, (hR_good v (hS_sub v hv) A hA).2 σ hσ |>.1⟩
  have hodd : ∀ c : Gal(New.Ω/F), New.IsComplexConj c →
      (R c : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = -1 :=
    det_complexConj_eq_neg_one_of_cuspForm hdeg hk_odd hι j hf hf0 hR_cont
      (fun v hv1 hv2 A hA g hg ↦
        (hR_good v (fun h ↦ h.elim hv1 hv2) A hA).1 g hg)
      (fun v hv1 hv2 A hA σ hσ ↦
        (hR_good v (fun h ↦ h.elim hv1 hv2) A hA).2 σ hσ |>.2)
  have hc_ex : ∃ c : Gal(New.Ω/F), New.IsComplexConj c ∧ c ^ 2 = 1 :=
    exists_complexConj_of_isTotallyReal
  obtain ⟨ρ, hρ_cont, hρ_ss, hρ_good, hρ_odd⟩ :=
    exists_integral_semisimple_of_odd_arith j hR_cont hR_nd htr hc_ex hodd
      (S := S) (a := a) (d := dO') hR_good
  exact ⟨ρ, hρ_cont, hρ_ss,
    fun v hv1 hv2 A hA g hg ↦ (hρ_good v (fun h ↦ h.elim hv1 hv2) A hA).1 g hg,
    fun v hv1 hv2 A hA σ hσ ↦ (hρ_good v (fun h ↦ h.elim hv1 hv2) A hA).2 σ hσ |>.1,
    fun v hv1 hv2 A hA σ hσ ↦ (hρ_good v (fun h ↦ h.elim hv1 hv2) A hA).2 σ hσ |>.2,
    hρ_odd⟩

end Lib.HilbertGalois.Carayol
