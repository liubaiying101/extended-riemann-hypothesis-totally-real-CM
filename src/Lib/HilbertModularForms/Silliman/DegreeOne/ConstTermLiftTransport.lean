module

public import Lib.HilbertModularForms.Geometry.Engine.RatFinrankOneCusp
public import Lib.HilbertModularForms.Geometry.Engine.RatFinrankOneFourier
public import Lib.HilbertModularForms.Geometry.Engine.RatPolDataTransport
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# `[F : ℚ] = 1` and Polarization Transport for `RouteCppConstTermLiftProp`

Transports the odd-weight constant-term lifting theorem from `(ℚ, ratDefaultPolData)` to any
totally real number field `F` with `Module.finrank ℚ F = 1` and any `P : PolarizationData F`,
preserving `ConstTerm.PrimeToPSquarefreeProp` and characters factoring through `pPartIdeal p 𝔫`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields Lib.BrumerStark Lib.HilbertModularForms
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section FinrankOneTransport

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem finrankOne_primeToPSquarefree_iff (C : FinrankOneCore F) (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    ConstTerm.PrimeToPSquarefreeProp F p 𝔫 ↔
      ConstTerm.PrimeToPSquarefreeProp ℚ p (finrankOneIdealEquiv C 𝔫) := by
  constructor
  · intro h v hvp
    rw [exponent_placeEquiv_eq]
    apply h (finrankOnePlaceEquiv C v)
    intro hwp
    exact hvp (by rwa [mem_placeEquiv_iff, map_natCast] at hwp)
  · intro h w hwp
    let v := (finrankOnePlaceEquiv C).symm w
    have hv : finrankOnePlaceEquiv C v = w := (finrankOnePlaceEquiv C).apply_symm_apply w
    rw [← hv, ← exponent_placeEquiv_eq]
    apply h v
    intro hvp
    apply hwp
    rw [← hv, mem_placeEquiv_iff, map_natCast]
    exact hvp

theorem finrankOne_pPartIdeal_eq (C : FinrankOneCore F) (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    pPartIdeal p (finrankOneIdealEquiv C 𝔫) = finrankOneIdealEquiv C (pPartIdeal p 𝔫) :=
  Subtype.ext (finrankOnePPartIdeal C p 𝔫)

theorem finrankOneRayEquiv_classMap (C : FinrankOneCore F) {𝔪 𝔫 : (Ideal (𝓞 F))⁰}
    (hF : narrowRayModulus 𝔪 ∣ narrowRayModulus 𝔫)
    (hQ : narrowRayModulus (finrankOneIdealEquiv C 𝔪) ∣
      narrowRayModulus (finrankOneIdealEquiv C 𝔫))
    (x : NarrowRayClassGroup 𝔫) :
    classMap hQ (finrankOneRayEquiv C 𝔫 x) = finrankOneRayEquiv C 𝔪 (classMap hF x) := by
  obtain ⟨𝔞, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) x
  rw [finrankOneRayEquiv_rayClassMk, classMap_rayClassMk, classMap_rayClassMk,
    finrankOneRayEquiv_rayClassMk]
  congr 1
  exact Subtype.ext (by
    simp only [finrankOneIdealsPrimeToEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk,
      TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion])

private lemma exists_rat_char_factor_aux (C : FinrankOneCore F) {𝔪 𝔫 : (Ideal (𝓞 F))⁰}
    {𝔪ℚ : (Ideal (𝓞 ℚ))⁰} (h𝔪 : 𝔪ℚ = finrankOneIdealEquiv C 𝔪)
    (hF : narrowRayModulus 𝔪 ∣ narrowRayModulus 𝔫)
    (hQ : narrowRayModulus 𝔪ℚ ∣ narrowRayModulus (finrankOneIdealEquiv C 𝔫))
    {R : Type*} [CommRing R] (ψ₀ : NarrowRayClassGroup 𝔪 →* Rˣ) :
    ∃ ψ₀ℚ : NarrowRayClassGroup 𝔪ℚ →* Rˣ,
      (ψ₀ℚ.comp (classMap hQ)).comp (finrankOneRayEquiv C 𝔫).toMonoidHom =
        ψ₀.comp (classMap hF) := by
  subst h𝔪
  refine ⟨ψ₀.comp (finrankOneRayEquiv C 𝔪).symm.toMonoidHom, MonoidHom.ext fun x ↦ ?_⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [finrankOneRayEquiv_classMap C hF hQ x, (finrankOneRayEquiv C 𝔪).symm_apply_apply]

theorem finrankOne_mem_C_pkChar (C : FinrankOneCore F) (p : ℕ) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    {R : Type*} [CommRing R] (ψℚ : NarrowRayClassGroup (finrankOneIdealEquiv C 𝔫) →* Rˣ)
    {v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R}
    (hv : v ∈ C_pkChar p k 𝔫 R (ψℚ.comp (finrankOneRayEquiv C 𝔫).toMonoidHom)) :
    (finrankOneC_pkEquiv C p k 𝔫 R ⟨v, hv.1⟩).1 ∈
      C_pkChar p k (finrankOneIdealEquiv C 𝔫) R ψℚ := by
  refine ⟨(finrankOneC_pkEquiv C p k 𝔫 R ⟨v, hv.1⟩).2, (Submodule.mem_iInf _).mpr fun 𝔞ℚ ↦ ?_⟩
  let 𝔞 := (finrankOneIdealsPrimeToEquiv C 𝔫).symm 𝔞ℚ
  have h𝔞 : finrankOneIdealsPrimeToEquiv C 𝔫 𝔞 = 𝔞ℚ :=
    (finrankOneIdealsPrimeToEquiv C 𝔫).apply_symm_apply 𝔞ℚ
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero, ← h𝔞]
  have hdia := congrArg Subtype.val
    (finrankOneC_pkEquiv_diamondCusp C p k 𝔫 𝔞 R ⟨v, hv.1⟩)
  dsimp only at hdia
  rw [← hdia, ← finrankOneRayEquiv_rayClassMk C 𝔫 𝔞]
  have hv_eig : diamondCusp 𝔫 𝔞 R v =
      (ψℚ (finrankOneRayEquiv C 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞)) : R) • v := by
    have hm := (Submodule.mem_iInf _).mp hv.2 𝔞
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hm
    exact hm
  have hsub : (⟨diamondCusp 𝔫 𝔞 R v, diamondCusp_mem_C_pkSpace 𝔞 hv.1⟩ : C_pkSpace p k 𝔫 R) =
      (ψℚ (finrankOneRayEquiv C 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞)) : R) • ⟨v, hv.1⟩ :=
    Subtype.ext hv_eig
  rw [hsub, map_smul]
  rfl

/-- Transport the `ℚ` (`ratDefaultPolData`) constant-term lift statement to any totally real `F`
with `Module.finrank ℚ F = 1` and any `P : PolarizationData F`. -/
theorem routeCppConstTermLift_of_rat
    (hrat : ∀ (p : ℕ) [Fact p.Prime] (𝔫ℚ : (Ideal (𝓞 ℚ))⁰),
      ConstTerm.PrimeToPSquarefreeProp ℚ p 𝔫ℚ →
      ∀ (R : Type) [CommRing R] [IsReduced R] [Algebra ℤ_[p] R]
        [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
        (ψ₀ℚ : NarrowRayClassGroup (pPartIdeal p 𝔫ℚ) →* Rˣ),
        ∃ K₀ : ℕ, ∀ (k : ℕ), K₀ ≤ k → k % 2 = 1 →
          IsAdmissibleWeight p k 𝔫ℚ R →
          ∀ (vℚ : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ] → R),
            vℚ ∈ C_pkChar p k 𝔫ℚ R (ψ₀ℚ.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫ℚ))) →
            ∃ Gℚ ∈ formsOverChar ratDefaultPolData k 𝔫ℚ R
                (ψ₀ℚ.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫ℚ))),
              ∀ (φ : R →+* ℂ) (fℚ : AdelicFn ℚ),
                fℚ ∈ ModularFormsChar k 𝔫ℚ
                  ((Units.map φ.toMonoidHom).comp
                    (ψ₀ℚ.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫ℚ)))) →
                qExp ratDefaultPolData k fℚ = QExpansion.map φ Gℚ →
                constTermMap ratDefaultPolData p k 𝔫ℚ fℚ = φ ∘ vℚ)
    (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hF1 : Module.finrank ℚ F = 1) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsqf : ConstTerm.PrimeToPSquarefreeProp F p 𝔫)
    (R : Type) [CommRing R] [IsReduced R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ) :
    ∃ K₀ : ℕ, ∀ (k : ℕ), K₀ ≤ k → k % 2 = 1 →
      IsAdmissibleWeight p k 𝔫 R →
      ∀ (v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R),
        v ∈ C_pkChar p k 𝔫 R (ψ₀.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))) →
        ∃ G_k ∈ formsOverChar P k 𝔫 R (ψ₀.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))),
          ∀ (φ : R →+* ℂ) (f : AdelicFn F),
            f ∈ ModularFormsChar k 𝔫
              ((Units.map φ.toMonoidHom).comp
                (ψ₀.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫)))) →
            qExp P k f = QExpansion.map φ G_k →
            constTermMap P p k 𝔫 f = φ ∘ v := by
  obtain ⟨C⟩ := nonempty_finrankOneCore F hF1
  let 𝔫ℚ : (Ideal (𝓞 ℚ))⁰ := finrankOneIdealEquiv C 𝔫
  have hsqfℚ : ConstTerm.PrimeToPSquarefreeProp ℚ p 𝔫ℚ :=
    (finrankOne_primeToPSquarefree_iff C p 𝔫).mp hsqf
  obtain ⟨ψ₀ℚ, hψ_eq⟩ := exists_rat_char_factor_aux C (finrankOne_pPartIdeal_eq C p 𝔫)
    (narrowRayModulus_pPartIdeal_dvd p 𝔫) (narrowRayModulus_pPartIdeal_dvd p 𝔫ℚ) ψ₀
  let ψℚ : NarrowRayClassGroup 𝔫ℚ →* Rˣ :=
    ψ₀ℚ.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫ℚ))
  have hψ_comp : ψℚ.comp (finrankOneRayEquiv C 𝔫).toMonoidHom =
      ψ₀.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫)) := hψ_eq
  obtain ⟨K₀, hK₀⟩ := hrat p 𝔫ℚ hsqfℚ R ψ₀ℚ
  refine ⟨K₀, fun k hk hkodd hadm v hv ↦ ?_⟩
  have hadmℚ : IsAdmissibleWeight p k 𝔫ℚ R :=
    (finrankOneIsAdmissibleWeight_iff C p k 𝔫 R).mp hadm
  have hv' : v ∈ C_pkChar p k 𝔫 R (ψℚ.comp (finrankOneRayEquiv C 𝔫).toMonoidHom) :=
    hψ_comp.symm ▸ hv
  let vℚ_sub := finrankOneC_pkEquiv C p k 𝔫 R ⟨v, hv.1⟩
  have hvℚ : vℚ_sub.1 ∈ C_pkChar p k 𝔫ℚ R ψℚ :=
    finrankOne_mem_C_pkChar C p k 𝔫 ψℚ hv'
  obtain ⟨Gℚ, hGℚ, hmatch⟩ := hK₀ k hk hkodd hadmℚ vℚ_sub.1 hvℚ
  let G_k : QExpansion F R := (finrankOneQExpEquiv C R).symm Gℚ
  refine ⟨G_k, ?_, fun φ f hf hq ↦ ?_⟩
  · rw [formsOverChar_independent_of_P P (finrankOnePolData C), ← hψ_comp,
      finrankOne_formsOverChar_iff]
    change finrankOneQExpEquiv C R ((finrankOneQExpEquiv C R).symm Gℚ) ∈ _
    rw [(finrankOneQExpEquiv C R).apply_symm_apply]
    exact hGℚ
  · have hfM : f ∈ ModularForms (k : ℤ) (K1 𝔫) := ModularFormsChar_le (k : ℤ) 𝔫 _ hf
    let χℚ : NarrowRayClassGroup 𝔫ℚ →* ℂˣ := (Units.map φ.toMonoidHom).comp ψℚ
    have hχ_comp : χℚ.comp (finrankOneRayEquiv C 𝔫).toMonoidHom =
        (Units.map φ.toMonoidHom).comp
          (ψ₀.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))) := by
      dsimp only [χℚ]; rw [MonoidHom.comp_assoc, hψ_comp]
    have hfℚ : finrankOneAdelicEquiv C f ∈ ModularFormsChar (k : ℤ) 𝔫ℚ χℚ :=
      (finrankOne_modularFormsChar_iff C k 𝔫 χℚ f).mp (hχ_comp.symm ▸ hf)
    have hqℚ : qExp ratDefaultPolData (k : ℤ) (finrankOneAdelicEquiv C f) = QExpansion.map φ Gℚ := by
      rw [← finrankOneQExpEquiv_qExp C hfM, qExp_independent_of_P (finrankOnePolData C) P hfM,
        hq, finrankOneQExpEquiv_map]
      exact congrArg (QExpansion.map φ) ((finrankOneQExpEquiv C R).apply_symm_apply Gℚ)
    have hcℚ := hmatch φ (finrankOneAdelicEquiv C f) hfℚ hqℚ
    ext g
    rw [constTermMap_independent_of_P P (finrankOnePolData C) p hfM]
    have hcg := congrFun hcℚ (finrankOneAGLEquiv C g)
    rw [finrankOneConstTermMap_eq C p hfM (finrankOneAGLEquiv C g),
      (finrankOneAGLEquiv C).symm_apply_apply] at hcg
    exact hcg.trans (by
      change φ (v ((finrankOneAGLEquiv C).symm (finrankOneAGLEquiv C g))) = φ (v g)
      rw [(finrankOneAGLEquiv C).symm_apply_apply])

end FinrankOneTransport

end Lib.HilbertModularForms.Silliman.DegreeOne
