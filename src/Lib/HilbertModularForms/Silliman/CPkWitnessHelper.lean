module

public import Lib.HilbertModularForms.Interface.GeometricHMFEngine
public import Lib.HilbertModularForms.Silliman.CuspInftyVec
import Lib.HilbertModularForms.FiniteDim.IntegralLatticeFG
import Lib.HilbertModularForms.Hecke.CuspConstantTerms
import Mathlib.Tactic.TypeStar

/-!
# `normConstTerm` Linearity, `C_pkChar` Reflection, and `IntegralLatticeFull` Descent

Shared Stage-2 helpers for `DyadicPowerTwo`, `OddCase1Proof`, `OddCase2Proof`, and
`DyadicCongruenceProof`:
1. Linearity of `normConstTerm` and `normConstTerm_stdInftyCuspRep` (`= (qExp P k f).const c`).
2. `C_pkChar` odd-weight invariance, `ℂ`-point separation reflection, and complex-witness membership.
3. `exists_qExp_lift_of_integralLatticeFull`: if `IntegralLatticeFull P k 𝔫` (`k ≠ 0`) and
   `(qExp P k f).coeff` lands in `range ιK`, then all of `qExp P k f` lands in `range ιK`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark
open scoped Matrix nonZeroDivisors NumberField

/-! ### 1. Linearity and `∞`-cusp compatibility of `normConstTerm` -/

section NormConstTerm

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem normConstTerm_zero (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (𝒜 : CuspRep F) :
    normConstTerm P k 𝔫 0 𝒜 = 0 := by
  have h0 : rawConstTerm 𝔫 (0 : AdelicFn F) (cuspRepToGL P 𝒜) = 0 :=
    rawConstTerm_eq_of_tendsto (ModularForms k (K1 𝔫)).zero_mem tendsto_const_nhds
  change rawConstTerm 𝔫 0 (cuspRepToGL P 𝒜) * _ * _ * _ = 0
  rw [h0]; ring

theorem normConstTerm_add (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f₁ f₂ : AdelicFn F}
    (hf₁ : f₁ ∈ ModularForms k (K1 𝔫)) (hf₂ : f₂ ∈ ModularForms k (K1 𝔫)) (𝒜 : CuspRep F) :
    normConstTerm P k 𝔫 (f₁ + f₂) 𝒜 = normConstTerm P k 𝔫 f₁ 𝒜 + normConstTerm P k 𝔫 f₂ 𝒜 := by
  change rawConstTerm 𝔫 (f₁ + f₂) (cuspRepToGL P 𝒜) * _ * _ * _ =
    rawConstTerm 𝔫 f₁ (cuspRepToGL P 𝒜) * _ * _ * _ + rawConstTerm 𝔫 f₂ (cuspRepToGL P 𝒜) * _ * _ * _
  rw [rawConstTerm_add hf₁ hf₂]; ring

theorem normConstTerm_smul (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} (a : ℂ)
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) (𝒜 : CuspRep F) :
    normConstTerm P k 𝔫 (a • f) 𝒜 = a * normConstTerm P k 𝔫 f 𝒜 := by
  change rawConstTerm 𝔫 (a • f) (cuspRepToGL P 𝒜) * _ * _ * _ =
    a * (rawConstTerm 𝔫 f (cuspRepToGL P 𝒜) * _ * _ * _)
  rw [rawConstTerm_smul a hf]; ring

theorem normConstTerm_sum {ι : Type*} (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (s : Finset ι) (f : ι → AdelicFn F) (hf : ∀ i ∈ s, f i ∈ ModularForms k (K1 𝔫)) (𝒜 : CuspRep F) :
    normConstTerm P k 𝔫 (∑ i ∈ s, f i) 𝒜 = ∑ i ∈ s, normConstTerm P k 𝔫 (f i) 𝒜 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normConstTerm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      normConstTerm_add P (hf a (Finset.mem_insert_self a s))
        (Submodule.sum_mem _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

theorem normConstTerm_stdInftyCuspRep (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) (c : NarrowClassGroup F) :
    normConstTerm P k 𝔫 f (stdInftyCuspRep c) = (qExp P k f).const c := by
  have hgl : cuspRepToGL P (stdInftyCuspRep c) = componentRep P c := by
    simp [cuspRepToGL, stdInftyCuspRep]
  have hper : IsPeriodic (periodIdeal P c) (component P c f) := fun β hβ z ↦ by
    have h := component_slash_eq P hf ((unipotentAdd_mem_Gamma_iff P 𝔫 c β).mpr hβ)
    change slash k (Matrix.GeneralLinearGroup.upperRightHom β) (component P c f) = _ at h
    exact (slash_upperRightHom k β (component P c f) z).symm.trans (congrFun h z)
  have hraw : rawConstTerm 𝔫 f (cuspRepToGL P (stdInftyCuspRep c)) =
      fourierCoeff (periodIdeal P c) (component P c f) 0 := by
    rw [hgl]
    exact rawConstTerm_eq_of_tendsto hf
      (tendsto_atImInfty_fourierCoeff_zero (hf.1.2 (componentRep P c)) hper (hf.2 (componentRep P c)))
  have hb : cuspB P (stdInftyCuspRep c) = 1 :=
    Units.ext <| by simp [cuspB, stdInftyCuspRep, CuspRep.a, CuspRep.c]
  have hdet : detNormFactor k (stdInftyCuspRep c).mat = 1 := by
    simp [detNormFactor, stdInftyCuspRep]
  change rawConstTerm 𝔫 f (cuspRepToGL P (stdInftyCuspRep c)) * normFactor P k c * _ * _ =
    fourierCoeff (periodIdeal P c) (component P c f) 0 * normFactor P k c
  rw [hraw, hb, hdet]
  simp

end NormConstTerm

/-! ### 2. `C_pkChar` parity invariance, `ℂ`-point reflection, and complex witnesses -/

section CPkHelpers

variable {F : Type} [Field F] [NumberField F]

theorem borelSign_eq_of_odd {k₁ k₂ : ℤ} (h₁ : Odd k₁) (h₂ : Odd k₂) (B : Type*) [Ring B]
    (b : GL (Fin 2) F) : borelSign k₁ B b = borelSign k₂ B b := by
  classical
  have he₁ : ¬ Even k₁ := Int.not_even_iff_odd.mpr h₁
  have he₂ : ¬ Even k₂ := Int.not_even_iff_odd.mpr h₂
  simp [borelSign, he₁, he₂]

theorem C_pkChar_eq_of_odd (p : ℕ) {k₁ k₂ : ℤ} (h₁ : Odd k₁) (h₂ : Odd k₂) (𝔫 : (Ideal (𝓞 F))⁰)
    (B : Type*) [CommRing B] (ψ : NarrowRayClassGroup 𝔫 →* Bˣ) :
    C_pkChar p k₁ 𝔫 B ψ = C_pkChar p k₂ 𝔫 B ψ := by
  have hsp : C_pkSpace p k₁ 𝔫 B = C_pkSpace p k₂ 𝔫 B := by
    ext φ; simp only [C_pkSpace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, borelSign_eq_of_odd h₁ h₂]
  simp [C_pkChar, hsp]

theorem C_pkChar_map {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {B B' : Type*} [CommRing B]
    [CommRing B'] (f : B →+* B') {ψ : NarrowRayClassGroup 𝔫 →* Bˣ}
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → B} (hφ : φ ∈ C_pkChar p k 𝔫 B ψ) :
    (f ∘ φ) ∈ C_pkChar p k 𝔫 B' ((Units.map f.toMonoidHom).comp ψ) := by
  refine ⟨C_pkSpace_map f hφ.1, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  funext g
  have h := (Submodule.mem_iInf _).1 hφ.2 𝔞
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at h
  have hg := congrArg f (congrFun h g)
  simpa [diamondCusp, Function.comp_apply, map_mul] using hg

theorem C_pkChar_of_complex_sep {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {R : Type*} [CommRing R]
    (hsep : ∀ r : R, (∀ φ : R →+* ℂ, φ r = 0) → r = 0) {ψ : NarrowRayClassGroup 𝔫 →* Rˣ}
    {v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R}
    (hv : ∀ φ : R →+* ℂ, (φ ∘ v) ∈ C_pkChar p k 𝔫 ℂ ((Units.map φ.toMonoidHom).comp ψ)) :
    v ∈ C_pkChar p k 𝔫 R ψ := by
  refine ⟨⟨fun g hg ↦ hsep _ fun φ ↦ (hv φ).1.1 g hg,
    fun g u hu ↦ sub_eq_zero.mp <| hsep _ fun φ ↦ by rw [map_sub, sub_eq_zero]; exact (hv φ).1.2.1 g u hu,
    fun g b hb ↦ sub_eq_zero.mp <| hsep _ fun φ ↦ by
      rw [map_sub, map_mul, sub_eq_zero]
      have hbs : φ (borelSign k R b) = borelSign k ℂ b := by
        classical unfold borelSign; split_ifs <;> simp
      rw [hbs]; exact (hv φ).1.2.2 g b hb⟩,
    (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  funext g
  refine sub_eq_zero.mp <| hsep _ fun φ ↦ ?_
  have h := (Submodule.mem_iInf _).1 (hv φ).2 𝔞
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at h
  have hg := congrFun h g
  rw [map_sub, sub_eq_zero]
  simpa [diamondCusp, Pi.smul_apply, smul_eq_mul, map_mul] using hg

theorem cuspInftyCharVec_mem_C_pkChar_of_complex_witness [NumberField.IsTotallyReal F]
    {p : ℕ} [Fact p.Prime] {P : PolarizationData F} (D : AlgHMFData p F P)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hk₀_odd : Odd (k₀ : ℤ))
    {𝔠 𝔫 : (Ideal (𝓞 F))⁰} (hdiv : 𝔠.1 ∣ 𝔫.1) (h𝔫 : 𝔫 ≠ 1)
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O]
    [Module.Finite ℤ_[p] O] {ζ : O} (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫))
    (ιK : FractionRing O →+* ℂ)
    (hιζ : ιK (algebraMap O (FractionRing O) ζ) = Complex.exp (2 * Real.pi * Complex.I / (cuspRootOrder p 𝔫 : ℂ)))
    (hadmK : IsAdmissibleWeight p k₀ 𝔫 (FractionRing O))
    (ψ₀ : NarrowRayClassGroup 𝔠 →* (FractionRing O)ˣ)
    (ψₙ : NarrowRayClassGroup 𝔫 →* (FractionRing O)ˣ)
    (f : AdelicFn F) (hf : f ∈ ModularFormsChar k₀ 𝔫 ((Units.map ιK.toMonoidHom).comp ψₙ))
    (q : QExpansion F (FractionRing O)) (hq : qExp P k₀ f = QExpansion.map ιK q)
    (C : ℂ) (hC : C ≠ 0)
    (hconst : ∀ g, constTermMap P p k₀ 𝔫 f g =
      C * cuspInftyCharVec P hdiv h𝔫 ℂ ((Units.map ιK.toMonoidHom).comp ψ₀) g)
    {k : ℤ} (hk_odd : Odd k) :
    cuspInftyCharVec P hdiv h𝔫 ℂ ((Units.map ιK.toMonoidHom).comp ψ₀) ∈
      C_pkChar p k 𝔫 ℂ ((Units.map ιK.toMonoidHom).comp ψₙ) := by
  obtain ⟨x, _, hdia, hcx⟩ :=
    D.flatBridge_of_complex k₀ hk₀ 𝔫 O ζ hζ ιK hιζ hadmK ψₙ f hf q hq
  have hmemK : D.constAlg k₀ 𝔫 O ζ hζ (FractionRing O) x ∈ C_pkChar p k₀ 𝔫 (FractionRing O) ψₙ := by
    refine ⟨D.constAlg_mem_C_pkSpace hζ x, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    rw [← D.constAlg_diamondAlg hζ 𝔞 x, hdia (rayClassMk (narrowRayModulus 𝔫) 𝔞)]
    funext g
    exact D.constAlg_mapAlg hζ (f := Algebra.lmul O (FractionRing O) (ψₙ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : FractionRing O)) x g
  have hmemC : (ιK ∘ D.constAlg k₀ 𝔫 O ζ hζ (FractionRing O) x) ∈
      C_pkChar p k₀ 𝔫 ℂ ((Units.map ιK.toMonoidHom).comp ψₙ) := C_pkChar_map ιK hmemK
  have hsmul : C • cuspInftyCharVec P hdiv h𝔫 ℂ ((Units.map ιK.toMonoidHom).comp ψ₀) ∈
      C_pkChar p k₀ 𝔫 ℂ ((Units.map ιK.toMonoidHom).comp ψₙ) := by
    convert hmemC using 1; funext g; exact (hconst g).symm.trans (hcx g).symm
  have hres := (C_pkChar p k₀ 𝔫 ℂ ((Units.map ιK.toMonoidHom).comp ψₙ)).smul_mem C⁻¹ hsmul
  rw [smul_smul, inv_mul_cancel₀ hC, one_smul] at hres
  rwa [C_pkChar_eq_of_odd p hk_odd hk₀_odd]

end CPkHelpers

/-! ### 3. `IntegralLatticeFull` `q`-expansion descent to a subfield `K ↪ ℂ` -/

section LatticeDescent

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private theorem exists_finset_injective_of_injective_pi {V α : Type} [AddCommGroup V]
    [Module ℚ V] [Module.Finite ℚ V] (φ : V →ₗ[ℚ] (α → ℚ)) (hφ : Function.Injective φ) :
    ∃ J : Finset α, Function.Injective (fun v : V ↦ fun j : J ↦ φ v j.1) := by
  classical
  let res (J : Finset α) : V →ₗ[ℚ] (J → ℚ) :=
    { toFun := fun v j ↦ φ v j.1
      map_add' := fun x y ↦ by funext j; simp
      map_smul' := fun c x ↦ by funext j; simp }
  suffices h : ∀ n : ℕ, ∀ J : Finset α, Module.finrank ℚ (LinearMap.ker (res J)) ≤ n →
      ∃ J' : Finset α, LinearMap.ker (res J') = ⊥ by
    obtain ⟨J', hJ'⟩ := h (Module.finrank ℚ (LinearMap.ker (res ∅))) ∅ le_rfl
    exact ⟨J', LinearMap.ker_eq_bot.mp hJ'⟩
  intro n; induction n with
  | zero =>
    intro J hJ; exact ⟨J, Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hJ)⟩
  | succ n ih =>
    intro J hJ
    by_cases hbot : LinearMap.ker (res J) = ⊥
    · exact ⟨J, hbot⟩
    · obtain ⟨v, hv_ker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hφv : φ v ≠ 0 := fun h0 ↦ hv0 (hφ (h0.trans (map_zero φ).symm))
      obtain ⟨a, ha⟩ : ∃ a : α, φ v a ≠ 0 := by
        by_contra hall; push Not at hall; exact hφv (funext hall)
      have hlt : LinearMap.ker (res (insert a J)) < LinearMap.ker (res J) :=
        lt_of_le_of_ne (fun x hx ↦ by
          rw [LinearMap.mem_ker] at hx ⊢; funext j
          exact congrFun hx ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
          fun heq ↦ ha <| by
            have hv_ins : v ∈ LinearMap.ker (res (insert a J)) := heq ▸ hv_ker
            exact congrFun (LinearMap.mem_ker.mp hv_ins) ⟨a, Finset.mem_insert_self a J⟩
      have hfin : Module.finrank ℚ (LinearMap.ker (res (insert a J))) <
          Module.finrank ℚ (LinearMap.ker (res J)) := Submodule.finrank_lt_finrank_of_lt hlt
      exact ih (insert a J) (by omega)

theorem exists_qExp_lift_of_integralLatticeFull (P : PolarizationData F) {k : ℤ} (hk : k ≠ 0)
    {𝔫 : (Ideal (𝓞 F))⁰} (hfull : IntegralLatticeFull P k 𝔫) {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) {K : Type} [Field K] (ιK : K →+* ℂ)
    (q1 : (Ideal (𝓞 F))⁰ → K) (hq1 : ∀ 𝔪, ιK (q1 𝔪) = (qExp P k f).coeff 𝔪) :
    ∃ q : QExpansion F K, qExp P k f = QExpansion.map ιK q := by
  classical
  have : CharZero K := ⟨fun a b h ↦ Nat.cast_injective (R := ℂ) <| by
    have h' := congrArg ιK h; rw [map_natCast, map_natCast] at h'; exact h'⟩
  let S_Z : Set (QExpansion F ℤ) := integralQExp P k (K1 𝔫)
  let V : Submodule ℚ (QExpansion F ℚ) := Submodule.span ℚ (QExpansion.map (Int.castRingHom ℚ) '' S_Z)
  have hfinZ : Module.Finite ℤ (integralQExp P k (K1 𝔫)).toIntSubmodule :=
    instModuleFinite_integralQExp P k 𝔫
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := (integralQExp P k (K1 𝔫)).toIntSubmodule)
  have hfinV : Module.Finite ℚ V := by
    refine Module.Finite.iff_fg.mpr ⟨s.image fun x ↦ QExpansion.map (Int.castRingHom ℚ) x.1,
      le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)⟩
    · intro y hy; rw [Finset.coe_image] at hy
      rcases hy with ⟨x, _, rfl⟩; exact Submodule.subset_span ⟨x.1, x.2, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hzs : (⟨z, hz⟩ : (integralQExp P k (K1 𝔫)).toIntSubmodule) ∈ Submodule.span ℤ (s : Set _) := by
        rw [hs]; trivial
      obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.mp hzs
      have hcz : z = ∑ i : Fin n, c i • (g i).1.1 := by
        have := congrArg Subtype.val hg.symm
        simpa [Submodule.coe_sum] using this
      have hsum : QExpansion.map (Int.castRingHom ℚ) z =
          ∑ i : Fin n, (c i : ℚ) • QExpansion.map (Int.castRingHom ℚ) (g i).1.1 := by
        conv_lhs => rw [hcz, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ext 𝔪 <;> simp [QExpansion.map]
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_image_of_mem _ (g i).2))
  let φ : V →ₗ[ℚ] ((Ideal (𝓞 F))⁰ → ℚ) :=
    { toFun := fun v ↦ v.1.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hV_forms : ∀ w ∈ V, QExpansion.map (Rat.castHom ℂ) w ∈ formsOver P k (K1 𝔫) ℂ := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨z, hz, rfl⟩
      rw [← QExpansion.map_comp,
        show (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
      exact Submodule.subset_span ⟨z, hz, rfl⟩
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a _ _ hx =>
      rw [← QExpansion.mapSemilinear_apply, (QExpansion.mapSemilinear _).map_smulₛₗ,
        QExpansion.mapSemilinear_apply]
      exact Submodule.smul_mem _ _ hx
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]; rintro ⟨w, hw⟩ hv
    have hvC : QExpansion.map (Rat.castHom ℂ) w ∈ formsOver P k (K1 𝔫) ℂ := hV_forms w hw
    have hmem_im : QExpansion.map (Rat.castHom ℂ) w ∈ qExpImage P k (ModularForms k (K1 𝔫)) :=
      Submodule.span_le.mpr (by rintro _ ⟨z, hz, rfl⟩; exact hz) hvC
    obtain ⟨g, hg, hgq⟩ := (mem_qExpImage_iff P k (ModularForms_le_holomorphic k (K1 𝔫))).mp hmem_im
    have hq0 : qExp P k 0 = 0 := (qExpLinear P k).map_zero
    have hcoeff0 : (qExp P k g).coeff = (qExp P k 0).coeff := by
      funext 𝔪; rw [hgq, hq0]
      have hwm : w.1 𝔪 = 0 := congrFun hv 𝔪
      change (Rat.castHom ℂ) (w.1 𝔪) = 0; rw [hwm, map_zero]
    have hg0 := qExp_eq_of_coeff_eq P hk 𝔫 hg (ModularForms k (K1 𝔫)).zero_mem hcoeff0
    rw [hgq, hq0] at hg0
    apply Subtype.ext; ext 𝔪
    · exact congrFun hv 𝔪
    · exact (Rat.castHom ℂ).injective (by
        change (QExpansion.map (Rat.castHom ℂ) w).2 𝔪 = (Rat.castHom ℂ) 0
        rw [hg0, map_zero]; rfl)
  obtain ⟨J, hJ⟩ := exists_finset_injective_of_injective_pi φ hφ_inj
  let resJ : V →ₗ[ℚ] (J → ℚ) :=
    { toFun := fun v j ↦ v.1.1 j.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  obtain ⟨r, hr⟩ := resJ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hJ)
  let a : NarrowClassGroup F → J → ℚ := fun cl j ↦ (r (Pi.single j (1 : ℚ))).1.2 cl
  have hz_eq (z : QExpansion F ℤ) (hz : z ∈ S_Z) (cl : NarrowClassGroup F) :
      (z.2 cl : ℂ) = ∑ j : J, (a cl j : ℂ) * (z.1 j.1 : ℂ) := by
    let v : V := ⟨QExpansion.map (Int.castRingHom ℚ) z, Submodule.subset_span ⟨z, hz, rfl⟩⟩
    have hv : r (resJ v) = v := LinearMap.congr_fun hr v
    have hdecomp : resJ v = ∑ j : J, (z.1 j.1 : ℚ) • Pi.single j (1 : ℚ) := by
      funext t; simp [resJ, v, QExpansion.map, Finset.sum_apply, Pi.single_apply]
    have hq : (z.2 cl : ℚ) = ∑ j : J, a cl j * (z.1 j.1 : ℚ) := by
      have h1 : (r (resJ v)).1.2 cl = (z.2 cl : ℚ) := congrFun (congrArg (fun x : V ↦ x.1.2) hv) cl
      rw [hdecomp, map_sum] at h1
      simp_rw [map_smul] at h1
      rw [← h1, Submodule.coe_sum, Prod.snd_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (z.1 j.1 : ℚ) * a cl j = a cl j * (z.1 j.1 : ℚ)
      exact mul_comm _ _
    exact_mod_cast hq
  have hf_over : qExp P k f ∈ formsOver P k (K1 𝔫) ℂ :=
    hfull ((mem_qExpImage_iff P k (ModularForms_le_holomorphic k (K1 𝔫))).mpr ⟨f, hf, rfl⟩)
  have hf_const (cl : NarrowClassGroup F) :
      (qExp P k f).const cl = ∑ j : J, (a cl j : ℂ) * (qExp P k f).coeff j.1 := by
    obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.mp hf_over
    rw [← hg]; simp only [QExpansion.const, QExpansion.coeff, Prod.snd_sum, Prod.fst_sum,
      Prod.smul_snd, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨z, hz, hzeq⟩ := (g i).2
    rw [← hzeq]
    change c i * (z.2 cl : ℂ) = ∑ j : J, (a cl j : ℂ) * (c i * (z.1 j.1 : ℂ))
    rw [hz_eq z hz cl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨(q1, fun cl ↦ ∑ j : J, (a cl j : K) * q1 j.1), Prod.ext (funext fun 𝔪 ↦ (hq1 𝔪).symm)
    (funext fun cl ↦ ?_)⟩
  change (qExp P k f).const cl = ιK (∑ j : J, (a cl j : K) * q1 j.1)
  rw [hf_const cl, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_ratCast, hq1 j.1]

end LatticeDescent

end Lib.HilbertModularForms.Silliman
