module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GeneralSiegelPkg
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GeneralSiegelPkgAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.RMExactStabFwd
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.TranscendentalPoint
import Mathlib.Tactic.Group
import Mathlib.Tactic.HaveI

/-!
# Normalization of `pkg.Γ_stab` Elements and Basic Helpers

Exports:
1. `isHolomorphic_of_isConvergentQSeries`: convergent `q`-series define `IsHolomorphic` functions.
2. `diamondOrbitSubgroup_conj_mem_gammaPrincipal_one`: `diamondOrbitSubgroup P 𝔫 c₀` normalizes
   `GammaPrincipal P 1 c₀`.
3. `normalize_mem_stab`: every `α ∈ pkg.Γ_stab` admits `r : (𝓞 F)ˣ` with
   `β' := scalarUnitGL r⁻¹ * (C.g_q * α * C.g_q⁻¹)` satisfying `det β' = 1`,
   `β' ∈ GammaPrincipal P (rmLevelIdeal ...) c₀`, `β' ∈ Gamma P 𝔫 c₀`, and
   `C.g_q⁻¹ * β' * C.g_q ∈ pkg.Γ_stab`.
-/

@[expose] public section

noncomputable section

open CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsLocalRing NumberField
  TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly

section StabNorm

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Every absolutely convergent formal `q`-series defines a holomorphic function on `ℍ^F`. -/
theorem isHolomorphic_of_isConvergentQSeries {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {f : FormalQSeries F M ℂ} {Ffn : HilbertHalfSpace F → ℂ}
    (hf : IsConvergentQSeries f Ffn) : IsHolomorphic Ffn :=
  differentiableOn_of_isConvergentQSeries hf

omit [NumberField.IsTotallyReal F] in
private lemma k1_le_kPrincipal_one (𝔫 : (Ideal (𝓞 F))⁰) : K1 𝔫 ≤ KPrincipal (F := F) 1 := by
  intro u hu
  obtain ⟨hMint, hMinv, -, -⟩ := mem_level1_iff.mp hu
  exact mem_principalLevel_iff.mpr
    ⟨hMint, hMinv, fun _ _ ↦ by
      rw [OneMemClass.coe_one, Ideal.one_eq_top, completedIdeal_top]; exact Submodule.mem_top⟩

omit [NumberField.IsTotallyReal F] in
/-- `diamondOrbitSubgroup P 𝔫 c₀` normalizes `GammaPrincipal P 1 c₀`. -/
theorem diamondOrbitSubgroup_conj_mem_gammaPrincipal_one
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (γ : diamondOrbitSubgroup P 𝔫 c₀) {β : GL (Fin 2) F} (hβ : β ∈ GammaPrincipal P 1 c₀) :
    (γ : GL (Fin 2) F) * β * (γ : GL (Fin 2) F)⁻¹ ∈ GammaPrincipal P 1 c₀ := by
  obtain ⟨hγ_pos, 𝔞, u, hu, hγ_eq⟩ := γ.2
  obtain ⟨hβ_pos, w, hw, hw_eq⟩ := hβ
  have hu1 : u ∈ KPrincipal (F := F) 1 := k1_le_kPrincipal_one 𝔫 hu
  refine ⟨mul_mem (mul_mem hγ_pos hβ_pos) ((GL2Plus F).inv_mem hγ_pos),
    u * w * u⁻¹, mul_mem (mul_mem hu1 hw) ((KPrincipal (F := F) 1).inv_mem hu1), ?_⟩
  let s := primeToIdele 𝔫 𝔞
  have hL : diagEmb (γ : GL (Fin 2) F) * componentRep P c₀ =
      componentRep P c₀ * u * (scalarGL s)⁻¹ := by
    have h1 := congrArg (fun z ↦ diagEmb (γ : GL (Fin 2) F) * z * (scalarGL s)⁻¹) hγ_eq
    simp only [map_inv] at h1
    dsimp only [s] at h1 ⊢
    group at h1 ⊢
    exact h1
  have hR : (componentRep P c₀)⁻¹ * (diagEmb (γ : GL (Fin 2) F))⁻¹ =
      scalarGL s * u⁻¹ * (componentRep P c₀)⁻¹ := by
    have h := congrArg Inv.inv hL
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using h
  change componentRep P c₀ * (u * w * u⁻¹) * (componentRep P c₀)⁻¹ =
    diagEmb ((γ : GL (Fin 2) F) * β * (γ : GL (Fin 2) F)⁻¹)
  have hw' : diagEmb β = componentRep P c₀ * w * (componentRep P c₀)⁻¹ := hw_eq.symm
  rw [map_mul, map_mul, map_inv, hw']
  have hmid : (diagEmb (γ : GL (Fin 2) F) * componentRep P c₀) * w *
      ((componentRep P c₀)⁻¹ * (diagEmb (γ : GL (Fin 2) F))⁻¹) =
      componentRep P c₀ * (u * w * u⁻¹) * (componentRep P c₀)⁻¹ := by
    rw [hL, hR]
    have hsw : w * scalarGL s = scalarGL s * w := scalarGL_comm s w
    calc componentRep P c₀ * u * (scalarGL s)⁻¹ * w * (scalarGL s * u⁻¹ * (componentRep P c₀)⁻¹)
        = componentRep P c₀ * u * ((scalarGL s)⁻¹ * (w * scalarGL s)) * u⁻¹ *
            (componentRep P c₀)⁻¹ := by group
      _ = componentRep P c₀ * (u * w * u⁻¹) * (componentRep P c₀)⁻¹ := by rw [hsw]; group
  simpa only [mul_assoc] using hmid.symm

/-- Normalize any `α ∈ pkg.Γ_stab` by a unit scalar `r : (𝓞 F)ˣ` so that
`β' := scalarUnitGL r⁻¹ * (C.g_q * α * C.g_q⁻¹)` has determinant `1`, lies in
`GammaPrincipal P (rmLevelIdeal ...) c₀` and `Gamma P 𝔫 c₀`, and conjugates back into `pkg.Γ_stab`. -/
theorem normalize_mem_stab
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {o : OrbitIndex 𝔫}
    {D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)}
    {C : GenOrbitChartCompat U 𝔫 o D} {φ : FracHomℂ U.S.OUnr}
    (pkg : GenFormalChartSiegelPkg U 𝔫 o D C φ)
    {α : GL (Fin 2) F} (hα : α ∈ pkg.Γ_stab) :
    let c₀ := orbitBaseClass 𝔫 o
    ∃ r : (𝓞 F)ˣ,
      let β' := scalarUnitGL r⁻¹ * (C.g_q * α * C.g_q⁻¹)
      (β'.det : F) = 1 ∧
      β' ∈ GammaPrincipal P (rmLevelIdeal (P.t c₀) (U.G.he c₀).1
        (ne_zero_of_isTotallyPositive (U.G.he c₀).2.1)
        (mul_ne_zero (pow_ne_zero (U.G.i c₀) (U.G.hr c₀).pos.ne')
          (mul_ne_zero (mul_ne_zero (U.G.hr c₀).pos.ne' (U.G.hr c₀).pos.ne') one_ne_zero))) c₀ ∧
      β' ∈ Gamma P 𝔫 c₀ ∧
      C.g_q⁻¹ * β' * C.g_q ∈ pkg.Γ_stab := by
  let c₀ := orbitBaseClass 𝔫 o
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  obtain ⟨τ₀, hτ₀, hfix⟩ := pkg.hstab_fwd α hα w₀
  let β := C.g_q * α * C.g_q⁻¹
  have hβ_gp : β ∈ GammaPrincipal P 1 c₀ := pkg.hle_one hα
  have hmk : (QuotientGroup.mk (1 : diamondOrbitSubgroup P 𝔫 c₀) : OrbitG0 U.G 𝔫 c₀) =
      QuotientGroup.mk (orbitG0Rep U.G 𝔫 c₀ 1) := (mk_orbitG0Rep U.G 𝔫 c₀ 1).symm
  have hinv1 := etaU_and_torsion_eq_of_mk_eq U.G 𝔫 c₀ hmk 1 (C.g_q • (α • τ₀))
  have hinv2 := etaU_and_torsion_eq_of_mk_eq U.G 𝔫 c₀ hmk 1 (C.g_q • τ₀)
  have hsm_l (z : HilbertHalfSpace F) :
      (orbitRep P 𝔫 c₀ 1 * ((1 : diamondOrbitSubgroup P 𝔫 c₀) : GL (Fin 2) F)) • z = z := by
    simp [orbitRep_one]
  have hsm_r (z : HilbertHalfSpace F) :
      (orbitRep P 𝔫 c₀ 1 * (orbitG0Rep U.G 𝔫 c₀ 1 : GL (Fin 2) F)) • (C.g_q • z) =
        (orbitElem U.G 𝔫 c₀ 1 1 * C.g_q) • z := by
    rw [← gl2_mul_smul]; rfl
  have hsm_β : β • (C.g_q • τ₀) = C.g_q • (α • τ₀) := by
    dsimp only [β]; simp only [← gl2_mul_smul]; congr 1; group
  have hfix_c (c : NarrowClassGroup F) (hc : orbitClass 𝔫 c₀ 1 = c) :
      (U.G.X c).ηU (β • (C.g_q • τ₀)) = (U.G.X c).ηU (C.g_q • τ₀) ∧
      ∀ t : MuTorsIdx P 𝔫 c,
        (((U.G.X c).u (β • (C.g_q • τ₀))).expMap
            (rmPeriodMap (β • (C.g_q • τ₀)) ![0, muTorsRep t])).left ≫
          ((U.G.X c).toFamily ((U.G.X c).ηU (β • (C.g_q • τ₀)))).left =
        (((U.G.X c).u (C.g_q • τ₀)).expMap
            (rmPeriodMap (C.g_q • τ₀) ![0, muTorsRep t])).left ≫
          ((U.G.X c).toFamily ((U.G.X c).ηU (C.g_q • τ₀))).left := by
    cases hc
    obtain ⟨hη1, hmu1⟩ := hfix (1, 1)
    have ha := hinv1.1; rw [hsm_l, hsm_r] at ha
    have hb := hinv2.1; rw [hsm_l, hsm_r] at hb
    refine ⟨by rw [hsm_β]; exact ha.trans (hη1.trans hb.symm), fun t ↦ ?_⟩
    have ht_mem := torsIdxRep_mem P 𝔫 (orbitClass 𝔫 c₀ 1) (muTorsToTorsIdx P 𝔫 _ t)
    have ht1 := hinv1.2.1 _ ht_mem; rw [hsm_l, hsm_r] at ht1
    have ht2 := hinv2.2.1 _ ht_mem; rw [hsm_l, hsm_r] at ht2
    rw [hsm_β, ← expMap_torsIdxRep_muTors U.G 𝔫 _ t, ← expMap_torsIdxRep_muTors U.G 𝔫 _ t]
    refine ht1.trans (Eq.trans ?_ ht2.symm)
    rw [expMap_torsIdxRep_muTors U.G 𝔫 _ t, expMap_torsIdxRep_muTors U.G 𝔫 _ t]
    exact hmu1 t
  obtain ⟨hη0, hmu0⟩ := hfix_c c₀ (orbitClass_one 𝔫 c₀)
  obtain ⟨r, -, hdet, hgp, -, -, hgam⟩ :=
    rm_stab_congruences_of_etaU_eq P c₀ (U.G.he c₀) odd_one (U.G.hr c₀)
      (by have := U.G.hr3 c₀; omega) (U.G.i c₀) (U.G.X c₀) w₀ hβ_gp
      (not_isAlgebraic_smul w₀ C.hg_pos hτ₀) hη0
  refine ⟨r, hdet, hgp, hgam 𝔫 hmu0, ?_⟩
  have hconj : C.g_q⁻¹ * (scalarUnitGL r⁻¹ * β) * C.g_q = scalarUnitGL r⁻¹ * α := by
    dsimp only [β, scalarUnitGL]; rw [← mul_assoc, ← scalarGLF_mul_comm]; group
  rw [hconj]
  exact mul_mem (pkg.hscalar_unit_mem r⁻¹) hα

end StabNorm

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
