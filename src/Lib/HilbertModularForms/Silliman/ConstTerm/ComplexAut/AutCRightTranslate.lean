module

public import Lib.HilbertModularForms.Analytic.Forms
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.DiamondAdelicConj
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.GeneralAFourier
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.QExpansionCancel
public import Lib.HilbertModularForms.Silliman.Rationality.Descent.IntegralLatticeUnconditional
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.GalTensorAction
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.GeneralABruhatGal
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaComplexGalLift
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Etale.IndEtale

/-!
# Shared `Aut(ℂ)` Lift and Right-Translate Reciprocity Core (`AutCRightTranslate`)

Provides:
1. `exists_autC_modularForm` (`g ≥ 2`, `k ≥ 2`): unconditional `Aut(ℂ)` lift in `ModularForms k (K1 𝔫)`.
2. Public `qExp` / `rightTranslate` helpers (`qExp_smul'`, `rightTranslate_scalarGL_mem_ModularForms`,
   `isPeriodic_component'`, `unitInvariant_component'`).
3. `qExp_rightTranslate_autC_of_shift`: unified core (`DiamondAutC` + `ConstTermAutC`) proving
   that `qExp P k (rightTranslate (scalarGL (primeToIdele 𝔫' 𝔞')) f)` commutes with `τ : ℂ ≃+* ℂ`
   using a `τ`-fixed Eisenstein shift form `H_sh` with constant term `1`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  NumberField TauCeti TauCeti.GlobalNumberFields
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  Lib.HilbertModularForms.Silliman.Rationality.Descent
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut

section Helpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma qexp_map_smul {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (c : A)
    (q : QExpansion F A) :
    QExpansion.map φ (c • q) = φ c • QExpansion.map φ q := by
  ext 𝔪 <;> simp [QExpansion.map, map_mul]

omit [NumberField.IsTotallyReal F] in
lemma qexp_map_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (ψ : B →+* C) (φ : A →+* B) (q : QExpansion F A) :
    QExpansion.map ψ (QExpansion.map φ q) = QExpansion.map (ψ.comp φ) q := by
  ext 𝔪 <;> simp [QExpansion.map]

/-- Unconditional `Aut(ℂ)` lift in `M_k(K₁(𝔫))` for all `g ≥ 2`, `k ≥ 2`, from `S3`. -/
theorem exists_autC_modularForm (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    {k : ℤ} (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫))
    (τ : ℂ ≃+* ℂ) :
    ∃ f_τ ∈ ModularForms k (K1 𝔫),
      qExp P k f_τ = QExpansion.map τ.toRingHom (qExp P k f) := by
  have hLat : qExpImage P k (ModularForms k (K1 𝔫)) ≤ formsOver P k (K1 𝔫) ℂ :=
    (clause1_geTwo_unconditional hF P k hk 𝔫).1
  have hq_mem : qExp P k f ∈ formsOver P k (K1 𝔫) ℂ :=
    hLat ⟨⟨f, ModularForms_le_holomorphic k (K1 𝔫) hf⟩, hf, rfl⟩
  have hmap_stable : ∀ q ∈ formsOver P k (K1 𝔫) ℂ,
      QExpansion.map τ.toRingHom q ∈ formsOver P k (K1 𝔫) ℂ := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      have hcomp : τ.toRingHom.comp (Int.castRingHom ℂ) = Int.castRingHom ℂ := Subsingleton.elim _ _
      rw [qexp_map_comp, hcomp]
      exact Submodule.subset_span ⟨c, hc, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [qexp_map_smul]; exact Submodule.smul_mem _ (τ a) hx
  have hsub : formsOver P k (K1 𝔫) ℂ ≤ qExpImage P k (ModularForms k (K1 𝔫)) := by
    rw [formsOver, Submodule.span_le]
    rintro _ ⟨c, hc, rfl⟩
    exact hc
  exact (mem_qExpImage_iff _ _ (ModularForms_le_holomorphic k (K1 𝔫))).mp
    (hsub (hmap_stable _ hq_mem))

/-- Central `rightTranslate (scalarGL x)` preserves `ModularForms k K`. -/
lemma rightTranslate_scalarGL_mem_ModularForms {k : ℤ} {K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (x : 𝔸ᶠ[𝓞 F, F]ˣ) {f : AdelicFn F} (hf : f ∈ ModularForms k K) :
    rightTranslate (scalarGL x) f ∈ ModularForms k K := by
  have hcomm_emb (γ : GL (Fin 2) F) : diagEmb γ * scalarGL x = scalarGL x * diagEmb γ := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagEmb, scalarGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hcomm_u (u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : u * scalarGL x = scalarGL x * u := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [scalarGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  refine ⟨⟨⟨mem_automorphicSubmodule_iff.mpr fun γ hγ g ↦ ?_,
    mem_invariantSubmodule_iff.mpr fun u hu z g ↦ ?_⟩, fun g ↦ ?_⟩, fun g ↦ ?_⟩
  · have h := mem_automorphicSubmodule_iff.mp hf.1.1.1 γ hγ (g * scalarGL x)
    simpa [rightTranslate, mul_assoc, hcomm_emb γ] using h
  · have h := mem_invariantSubmodule_iff.mp hf.1.1.2 u hu z (g * scalarGL x)
    simpa [rightTranslate, mul_assoc, hcomm_u u] using h
  · exact hf.1.2 (g * scalarGL x)
  · exact hf.2 (g * scalarGL x)

lemma qExp_smul' (P : PolarizationData F) (k : ℤ) (c : ℂ) (f : AdelicFn F) :
    qExp P k (c • f) = c • qExp P k f := by
  ext 𝔪 <;> simp [qExp, component, fourierCoeff_smul, mul_assoc]

omit [NumberField.IsTotallyReal F] in
lemma rightTranslate_mulFn (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (f g : AdelicFn F) :
    rightTranslate h (mulFn f g) = mulFn (rightTranslate h f) (rightTranslate h g) := rfl

lemma isPeriodic_component' (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) (c : NarrowClassGroup F) :
    IsPeriodic (periodIdeal P c) (component P c f) := fun β hβ z ↦ by
  have h := component_slash_eq P hf ((unipotentAdd_mem_Gamma_iff P 𝔫 c β).mpr hβ)
  change slash k (Matrix.GeneralLinearGroup.upperRightHom β) (component P c f) = _ at h
  exact (slash_upperRightHom k β (component P c f) z).symm.trans (congrFun h z)

lemma unitInvariant_component' (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) (c : NarrowClassGroup F)
    {ε : (𝓞 F)ˣ} (hε : ε ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (z : HilbertHalfSpace F) :
    component P c f (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • z) =
      component P c f z := by
  have hεpos := NumberField.mem_totallyPositiveIntegerUnits.mp hε
  have hnorm : Algebra.norm ℚ ((Units.map (algebraMap (𝓞 F) F).toMonoidHom ε : Fˣ) : F) = 1 := by
    simpa [← Algebra.coe_norm_int] using Units.norm_eq_one_of_isTotallyPositive ε hεpos
  have h := congrFun (component_slash_eq P hf (diag_unit_mem_Gamma P 𝔫 c hε)) z
  let α := Units.map (algebraMap (𝓞 F) F).toMonoidHom ε
  have hdet : (diagGLF α 1).det = α := Units.ext <| by simp [diagGLF]
  have hnd : detNormFactor k (diagGLF α 1) = 1 := by
    rw [detNormFactor, hdet, hnorm, Rat.cast_one, abs_one, Real.one_rpow, Complex.ofReal_one]
  have hden (w : InfinitePlace F) :
      UpperHalfPlane.denom (toGLReal w (diagGLF α 1)) (z w) = 1 := by
    simp [UpperHalfPlane.denom, toGLReal, diagGLF, TauCeti.diagGL_apply]
  have hsl : slash k (diagGLF α 1) (component P c f) z =
      component P c f (diagGLF α 1 • z) := by
    simp [slash, automorphyFactor, hnd, hden]
  exact hsl.symm.trans h

end Helpers

section RightTranslateCore

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Unified core: `qExp P k` of `rightTranslate (scalarGL (primeToIdele 𝔫' 𝔞'))` commutes
with `QExpansion.map τ.toRingHom` using a `τ`-fixed Eisenstein shift form `H_sh`. -/
lemma qExp_rightTranslate_autC_of_shift (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) {k : ℤ} {𝔫 𝔫' : (Ideal (𝓞 F))⁰} (h𝔫_dvd : 𝔫.1 ∣ 𝔫'.1)
    {d_glob : ℕ} (hd_pos : 0 < d_glob) (𝔞' : idealsPrimeTo (narrowRayModulus 𝔫'))
    {H_sh : AdelicFn F} {ε : ℂ}
    (hH_mem : H_sh ∈ ModularForms (((d_glob * W_tot P 𝔫' : ℕ) : ℤ) - k) (K1 𝔫'))
    (hH_const : (qExp P (((d_glob * W_tot P 𝔫' : ℕ) : ℤ) - k) H_sh).const = fun _ ↦ 1)
    (hH_map : ∀ τ : ℂ ≃+* ℂ,
      QExpansion.map τ.toRingHom (qExp P (((d_glob * W_tot P 𝔫' : ℕ) : ℤ) - k) H_sh) =
        qExp P (((d_glob * W_tot P 𝔫' : ℕ) : ℤ) - k) H_sh)
    (hH_rt : rightTranslate (scalarGL (primeToIdele 𝔫' 𝔞')) H_sh = ε • H_sh)
    (hε_ne : ε ≠ 0) (hε_fix : ∀ τ : ℂ ≃+* ℂ, τ ε = ε)
    {f f_τ f' f'_τ : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) (hf_τ : f_τ ∈ ModularForms k (K1 𝔫))
    (hf' : f' ∈ ModularForms k (K1 𝔫')) (hf'_τ : f'_τ ∈ ModularForms k (K1 𝔫'))
    (hf'_eq : f' = rightTranslate (scalarGL (primeToIdele 𝔫' 𝔞')) f)
    (hf'τ_eq : f'_τ = rightTranslate (scalarGL (primeToIdele 𝔫' 𝔞')) f_τ)
    (τ : ℂ ≃+* ℂ) (hq : qExp P k f_τ = QExpansion.map τ.toRingHom (qExp P k f)) :
    qExp P k f'_τ = QExpansion.map τ.toRingHom (qExp P k f') := by
  let W : ℤ := ((d_glob * W_tot P 𝔫' : ℕ) : ℤ)
  let w_sh : ℤ := W - k
  have hw_eq : k + w_sh = W := add_sub_cancel k W
  have hf_n' := ModularForms_antitone k (K1_antitone_of_dvd h𝔫_dvd) hf
  have hfτ_n' := ModularForms_antitone k (K1_antitone_of_dvd h𝔫_dvd) hf_τ
  let F₀ := mulFn f H_sh
  let F₀_τ := mulFn f_τ H_sh
  have hF₀ : F₀ ∈ ModularForms W (K1 𝔫') := hw_eq ▸ mulFn_mem_ModularForms hf_n' hH_mem
  have hF₀_τ : F₀_τ ∈ ModularForms W (K1 𝔫') := hw_eq ▸ mulFn_mem_ModularForms hfτ_n' hH_mem
  have hq_F₀ : qExp P W F₀_τ = QExpansion.map τ.toRingHom (qExp P W F₀) := by
    have h1 := qExp_mulFn P hf_n' hH_mem
    have h2 := qExp_mulFn P hfτ_n' hH_mem
    rw [hw_eq] at h1 h2
    rw [h2, h1, QExpansion.map_mul, hq, hH_map τ]
  let F' : AdelicFn F := rightTranslate (scalarGL (primeToIdele 𝔫' 𝔞')) F₀
  let F'_τ : AdelicFn F := rightTranslate (scalarGL (primeToIdele 𝔫' 𝔞')) F₀_τ
  have hF'_eq : F' = ε • mulFn f' H_sh := by
    rw [show F' = mulFn f' (ε • H_sh) from by
      dsimp only [F', F₀]; rw [rightTranslate_mulFn, hf'_eq, hH_rt]]
    ext z g; simp [mulFn]; ring
  have hF'τ_eq : F'_τ = ε • mulFn f'_τ H_sh := by
    rw [show F'_τ = mulFn f'_τ (ε • H_sh) from by
      dsimp only [F'_τ, F₀_τ]; rw [rightTranslate_mulFn, hf'τ_eq, hH_rt]]
    ext z g; simp [mulFn]; ring
  have hF' : F' ∈ ModularForms W (K1 𝔫') :=
    hF'_eq.symm ▸ (ModularForms W (K1 𝔫')).smul_mem ε (hw_eq ▸ mulFn_mem_ModularForms hf' hH_mem)
  have hF'_τ : F'_τ ∈ ModularForms W (K1 𝔫') :=
    hF'τ_eq.symm ▸ (ModularForms W (K1 𝔫')).smul_mem ε (hw_eq ▸ mulFn_mem_ModularForms hf'_τ hH_mem)
  have hfc (cl : NarrowClassGroup F) (ν : PosSupport (dualFracUnit (periodIdeal P cl))) :
      fourierCoeff (periodIdeal P cl) (component P cl F'_τ) ν.1 =
        τ (fourierCoeff (periodIdeal P cl) (component P cl F') ν.1) := by
    obtain ⟨cl_a, A, u₀, N_extra, hA, hu₀, hN_pos, hfac, h_conj⟩ :=
      exists_diamond_conj_K1 P 𝔫' cl 𝔞'
    obtain ⟨D, hmod⟩ := exists_generalA_modSpec P 𝔫' d_glob cl_a A N_extra hN_pos
    obtain ⟨σ_gal, hcompat⟩ := exists_gal_compat_K_glob P 𝔫' τ
    obtain ⟨c_σ, _, hc_pos, hcopD, _, hζσ, hc_mod_all⟩ :=
      exists_cycloChar_coprime hcompat hmod.hD_pos hmod.hmD
    obtain ⟨s, r, hs, hr, hA₁, hA_σ, hu_bez, h_gal⟩ :=
      slash_generalA_gal_qExp hF P 𝔫' hd_pos cl_a hcompat hF₀ hF₀_τ hq_F₀ hA hmod
        hc_pos hcopD hζσ hc_mod_all
    obtain ⟨u_σ, hu_σ, hfac_σ⟩ :=
      h_conj hc_pos (Nat.Coprime.coprime_dvd_right hmod.hND hcopD) hs hr hu_bez
    let g₀ := componentRep P cl_a
    have hγL : E21 r * E12 s ∈ Gamma P 𝔫' cl_a :=
      (Gamma P 𝔫' cl_a).mul_mem (E21_mem_gamma P 𝔫' cl_a hr) (E12_mem_gamma P 𝔫' cl_a hs)
    obtain ⟨x_u, hx_u, hx_eq⟩ := (Subgroup.mem_inf.mp hγL).2
    let u₁ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := x_u * u₀
    have hu₁ : u₁ ∈ K1 𝔫' := (K1 𝔫').mul_mem hx_u hu₀
    have hfac_1 : componentRep P cl * scalarGL (primeToIdele 𝔫' 𝔞') =
        diagEmb (E21 r * (E12 s * A))⁻¹ * componentRep P cl_a * u₁ := by
      have hx_conj : componentRep P cl_a =
          diagEmb (E12 s)⁻¹ * diagEmb (E21 r)⁻¹ * (componentRep P cl_a * x_u) := by
        have hx' : g₀ * x_u * g₀⁻¹ = diagEmb (E21 r) * diagEmb (E12 s) := by
          simpa [g₀, map_mul] using hx_eq
        dsimp only [g₀] at hx'
        rw [show diagEmb (E12 s)⁻¹ * diagEmb (E21 r)⁻¹ = (diagEmb (E21 r) * diagEmb (E12 s))⁻¹ from by
            rw [mul_inv_rev, ← map_inv, ← map_inv], ← hx']
        group
      rw [hfac, mul_inv_rev, mul_inv_rev, map_mul, map_mul]
      conv_lhs => rw [hx_conj]
      rw [map_inv diagEmb (E12 s), map_inv diagEmb (E21 r)]
      dsimp only [u₁]; group
    have hcomp1 : component P cl F' = slash W (E21 r * (E12 s * A)) (component P cl_a F₀) := by
      ext z
      simpa [F', component, rightTranslate, inv_inv] using
        apply_eq_slash_inv_component P hF₀ (inv_mem hA₁) hu₁ hfac_1 z
    have hcomp2 : component P cl F'_τ =
        slash W (conjDiagCσ c_σ hc_pos.ne' (E21 r * (E12 s * A))) (component P cl_a F₀_τ) := by
      ext z
      simpa [F'_τ, component, rightTranslate, inv_inv] using
        apply_eq_slash_inv_component P hF₀_τ (inv_mem hA_σ) hu_σ hfac_σ z
    have hsq_pos {u : (𝓞 F)ˣ} (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) :
        u ^ 2 ∈ NumberField.totallyPositiveIntegerUnits (K := F) := by
      rw [NumberField.mem_totallyPositiveIntegerUnits, NumberField.isTotallyPositive_iff]
      intro w hw
      have h1 := (NumberField.isTotallyPositive_iff.mp
        (NumberField.mem_totallyPositiveIntegerUnits.mp hu) w hw)
      simpa [map_pow] using sq_pos_of_pos h1
    have hres := congrArg (fun S : FormalQSeries F (dualFracUnit (periodIdeal P cl)) ℂ ↦ S.coeff ν)
      (h_gal (periodIdeal P cl) (U := NumberField.totallyPositiveIntegerUnits (K := F))
        Subgroup.FiniteIndex.index_ne_zero
        (hcomp1 ▸ isPeriodic_component' P hF' cl)
        (hcomp2 ▸ isPeriodic_component' P hF'_τ cl)
        (fun u hu z ↦ by
          rw [← hcomp1]
          exact unitInvariant_component' P hF' cl (hsq_pos hu) z)
        (fun u hu z ↦ by
          rw [← hcomp2]
          exact unitInvariant_component' P hF'_τ cl (hsq_pos hu) z))
    rw [← hcomp1, ← hcomp2] at hres
    exact hres.symm
  have hq_F' : qExp P W F'_τ = QExpansion.map τ.toRingHom (qExp P W F') := by
    have hW_even : Even W := (Int.even_natCast _).mpr ((even_W_tot P 𝔫').mul_left d_glob)
    have hnf_fix (cl : NarrowClassGroup F) : τ (normFactor P W cl) = normFactor P W cl := by
      rw [← normFactor_rat_eq P hW_even cl]; simp
    ext 𝔪
    · set cl := posGeneratorClass 𝔪; set b := posGenerator P 𝔪
      have hbd : b ∈ (dualFracUnit (periodIdeal P cl) : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [dualFracUnit, Units.val_mk0, dual_periodIdeal]
        exact FractionalIdeal.spanSingleton_le_iff_mem.mp <| by
          rw [(posGenerator_spec P 𝔪).2]
          simpa using mul_le_mul_of_nonneg_right
            (show (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 from fun _ hx ↦ FractionalIdeal.coeIdeal_le_one hx)
            zero_le
      let ν : PosSupport (dualFracUnit (periodIdeal P cl)) := ⟨b, hbd, Or.inr (posGenerator_spec P 𝔪).1⟩
      change fourierCoeff (periodIdeal P cl) (component P cl F'_τ) ν.1 * normFactor P W cl =
        τ (fourierCoeff (periodIdeal P cl) (component P cl F') ν.1 * normFactor P W cl)
      rw [map_mul, hnf_fix, hfc cl ν]
    · set cl := 𝔪
      let ν : PosSupport (dualFracUnit (periodIdeal P cl)) := ⟨0, Submodule.zero_mem _, Or.inl rfl⟩
      change fourierCoeff (periodIdeal P cl) (component P cl F'_τ) 0 * normFactor P W cl =
        τ (fourierCoeff (periodIdeal P cl) (component P cl F') 0 * normFactor P W cl)
      rw [map_mul, hnf_fix, hfc cl ν]
  have hq_mul : QExpansion.mul P (qExp P k f'_τ) (qExp P w_sh H_sh) =
      QExpansion.mul P (QExpansion.map τ.toRingHom (qExp P k f')) (qExp P w_sh H_sh) := by
    have hL := congrArg (QExpansion.map τ.toRingHom) (qExp_smul' P W ε (mulFn f' H_sh))
    have hR := qExp_smul' P W ε (mulFn f'_τ H_sh)
    rw [← hF'_eq] at hL; rw [← hF'τ_eq] at hR
    have hL' : QExpansion.map τ.toRingHom (qExp P W F') =
        ε • QExpansion.mul P (QExpansion.map τ.toRingHom (qExp P k f')) (qExp P w_sh H_sh) := by
      have hετ : τ.toRingHom ε = ε := hε_fix τ
      rw [hL, qexp_map_smul, hετ, ← hw_eq, qExp_mulFn P hf' hH_mem, QExpansion.map_mul, hH_map τ]
    have hR' : qExp P W F'_τ = ε • QExpansion.mul P (qExp P k f'_τ) (qExp P w_sh H_sh) := by
      rw [hR, ← hw_eq, qExp_mulFn P hf'_τ hH_mem]
    exact smul_right_injective (QExpansion F ℂ) hε_ne (hR'.symm.trans (hq_F'.trans hL'))
  exact QExpansion.mul_right_cancel_of_const_eq_one P (fun c ↦ congrFun hH_const c) hq_mul

end RightTranslateCore

end Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
