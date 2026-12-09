module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartOrb
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitCuspSectionSep
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.StabBorelAct
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases

/-!
# Unconditional `hdisj_same_orb` and `hstab_orb_raw` for `chartOrbOfChoice` / `chartOrb` (`DisjAndStab`)

Combines analytic section separation (`section_comp_act_ne_of_adelicCusp_ne`) and the Borel action
direction (`chartOrbOfChoice_hstab_orb_mpr`) with adelic cusp-orbit arithmetic to close:
1. `chartOrbOfChoice_hdisj_same_orb` / `chartOrb_hdisj_same_orb`.
2. `chartOrbOfChoice_hstab_orb_mp`, `chartOrbOfChoice_hstab_orb_raw`, `chartOrb_hstab_orb_raw`
   (corrected sign WITHOUT `⁻¹`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsLocalRing NumberField TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

section AdelicCuspArith

omit [NumberField.IsTotallyReal F] in
private lemma scalarGL_comm' (s : 𝔸ᶠ[𝓞 F, F]ˣ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    scalarGL s * g = g * scalarGL s :=
  Units.ext (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [scalarGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm])

omit [NumberField.IsTotallyReal F] in
private lemma mkAdelicCusp_mul_K1_right {𝔫 : (Ideal (𝓞 F))⁰}
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫) :
    mkAdelicCusp 𝔫 (g * u) = mkAdelicCusp 𝔫 g :=
  Quotient.sound (s := adelicCuspSetoid F 𝔫) ⟨1, one_mem _, u⁻¹, inv_mem hu, by simp [mul_assoc]⟩

omit [NumberField.IsTotallyReal F] in
private lemma mkAdelicCusp_mul_scalarGL_congr {𝔫 : (Ideal (𝓞 F))⁰}
    {g₁ g₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (h : mkAdelicCusp 𝔫 g₁ = mkAdelicCusp 𝔫 g₂)
    (s : 𝔸ᶠ[𝓞 F, F]ˣ) :
    mkAdelicCusp 𝔫 (g₁ * scalarGL s) = mkAdelicCusp 𝔫 (g₂ * scalarGL s) := by
  obtain ⟨b, hb, u, hu, hgu⟩ := Quotient.exact h
  refine Quotient.sound (s := adelicCuspSetoid F 𝔫) ⟨b, hb, u, hu, ?_⟩
  rw [hgu]; simp only [mul_assoc]; rw [scalarGL_comm' s u]

omit [NumberField.IsTotallyReal F] in
private lemma mkAdelicCusp_primeToIdele_mul {𝔫 : (Ideal (𝓞 F))⁰}
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (𝔞₁ 𝔞₂ : idealsPrimeTo (narrowRayModulus 𝔫)) :
    mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 (𝔞₁ * 𝔞₂))) =
      mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞₂) * scalarGL (primeToIdele 𝔫 𝔞₁)) := by
  let err : 𝔸ᶠ[𝓞 F, F]ˣ := (primeToIdele 𝔫 (𝔞₁ * 𝔞₂))⁻¹ * (primeToIdele 𝔫 𝔞₂ * primeToIdele 𝔫 𝔞₁)
  have herr : scalarGL err⁻¹ ∈ K1 𝔫 := scalarGL_mem_K1_of_idele_one 𝔫
    (by rw [map_inv, map_mul, map_inv, map_mul, toFractionalIdeal_primeToIdele,
          toFractionalIdeal_primeToIdele, toFractionalIdeal_primeToIdele, Subgroup.coe_mul,
          mul_comm (𝔞₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ), inv_mul_cancel, inv_one])
    (fun v hv ↦ by
      rw [coe_units_inv_apply, Units.val_mul, FiniteAdeleRing.mul_apply, coe_units_inv_apply,
        Units.val_mul, FiniteAdeleRing.mul_apply, primeToIdele_apply_eq_one 𝔫 (𝔞₁ * 𝔞₂) hv,
        primeToIdele_apply_eq_one 𝔫 𝔞₂ hv, primeToIdele_apply_eq_one 𝔫 𝔞₁ hv]
      simp)
  have hprod : scalarGL (primeToIdele 𝔫 (𝔞₁ * 𝔞₂)) =
      scalarGL (primeToIdele 𝔫 𝔞₂) * scalarGL (primeToIdele 𝔫 𝔞₁) * scalarGL err⁻¹ := by
    rw [← map_mul, ← map_mul]; congr 1
    dsimp only [err]; rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [hprod, ← mul_assoc, ← mul_assoc]
  exact mkAdelicCusp_mul_K1_right _ herr

omit [NumberField.IsTotallyReal F] in
private lemma mkAdelicCusp_primeToIdele_inv {𝔫 : (Ideal (𝓞 F))⁰}
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) :
    mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞⁻¹)) =
      mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)⁻¹) := by
  let err : 𝔸ᶠ[𝓞 F, F]ˣ := (primeToIdele 𝔫 𝔞⁻¹)⁻¹ * (primeToIdele 𝔫 𝔞)⁻¹
  have herr : scalarGL err⁻¹ ∈ K1 𝔫 := scalarGL_mem_K1_of_idele_one 𝔫
    (by rw [map_inv, map_mul, map_inv, map_inv, toFractionalIdeal_primeToIdele,
          toFractionalIdeal_primeToIdele, Subgroup.coe_inv, inv_inv, mul_inv_cancel, inv_one])
    (fun v hv ↦ by
      rw [coe_units_inv_apply, Units.val_mul, FiniteAdeleRing.mul_apply, coe_units_inv_apply,
        coe_units_inv_apply, primeToIdele_apply_eq_one 𝔫 𝔞⁻¹ hv, primeToIdele_apply_eq_one 𝔫 𝔞 hv]
      simp)
  have hprod : scalarGL (primeToIdele 𝔫 𝔞⁻¹) = scalarGL (primeToIdele 𝔫 𝔞)⁻¹ * scalarGL err⁻¹ := by
    rw [← map_mul]; congr 1; simp [err]
  rw [hprod, ← mul_assoc]
  exact mkAdelicCusp_mul_K1_right _ herr

private lemma mkAdelicCusp_choice_eq_out_mul (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    ∃ 𝔟 : idealsPrimeTo (narrowRayModulus 𝔫),
      mkAdelicCusp 𝔫 (diagEmb ch.g_q⁻¹ * componentRep P (orbitBaseClass 𝔫 (orbIdx ch.pkg q))) =
        mkAdelicCusp 𝔫 ((Quotient.out q).1.out * scalarGL (primeToIdele 𝔫 𝔟)) := by
  let ch' := ch.normalize
  let c₀ := orbitBaseClass 𝔫 (orbIdx ch.pkg q)
  let q₀ := compQ ch'.pkg q
  obtain ⟨-, 𝔞_q, u_q, hu_q, -, heq_q⟩ := orbitRep_spec P 𝔫 c₀ q₀
  obtain ⟨-, 𝔞_g, u_g, hu_g, heq_g⟩ := (orbitG0Rep U.G 𝔫 c₀ 1).2
  let ρ := orbitRep P 𝔫 c₀ q₀
  let γ_g : GL (Fin 2) F := orbitG0Rep U.G 𝔫 c₀ 1
  let s_q := primeToIdele 𝔫 𝔞_q
  let s_g := primeToIdele 𝔫 𝔞_g
  have h1 : componentRep P c₀ * scalarGL (s_g * s_q) =
      diagEmb (orbitElem U.G 𝔫 c₀ 1 q₀)⁻¹ * componentRep P (orbitClass 𝔫 c₀ q₀) * (u_q * u_g) := by
    calc componentRep P c₀ * scalarGL (s_g * s_q)
        = (componentRep P c₀ * scalarGL s_g) * scalarGL s_q := by rw [map_mul, mul_assoc]
      _ = (diagEmb γ_g⁻¹ * componentRep P c₀ * u_g) * scalarGL s_q := by rw [heq_g]
      _ = diagEmb γ_g⁻¹ * ((componentRep P c₀ * scalarGL s_q) * u_g) := by
          simp only [mul_assoc]; rw [scalarGL_comm' s_q u_g]
      _ = diagEmb γ_g⁻¹ * (diagEmb ρ⁻¹ * componentRep P (orbitClass 𝔫 c₀ q₀) * u_q * u_g) := by
          rw [heq_q]
      _ = diagEmb (orbitElem U.G 𝔫 c₀ 1 q₀)⁻¹ * componentRep P (orbitClass 𝔫 c₀ q₀) * (u_q * u_g) := by
          simp only [orbitElem, mul_inv_rev, map_mul, mul_assoc, ρ, γ_g]
  have hdec : diagEmb (orbitElem U.G 𝔫 c₀ 1 q₀) * componentRep P c₀ =
      componentRep P (orbitClass 𝔫 c₀ q₀) * scalarGL (s_g * s_q)⁻¹ * (u_q * u_g) := by
    have h2 := congrArg (fun z ↦ diagEmb (orbitElem U.G 𝔫 c₀ 1 q₀) * z * scalarGL (s_g * s_q)⁻¹) h1
    have hL : diagEmb (orbitElem U.G 𝔫 c₀ 1 q₀) * (componentRep P c₀ * scalarGL (s_g * s_q)) *
        scalarGL (s_g * s_q)⁻¹ = diagEmb (orbitElem U.G 𝔫 c₀ 1 q₀) * componentRep P c₀ := by
      simp [map_inv, mul_assoc]
    have hR : diagEmb (orbitElem U.G 𝔫 c₀ 1 q₀) * (diagEmb (orbitElem U.G 𝔫 c₀ 1 q₀)⁻¹ *
        componentRep P (orbitClass 𝔫 c₀ q₀) * (u_q * u_g)) * scalarGL (s_g * s_q)⁻¹ =
        componentRep P (orbitClass 𝔫 c₀ q₀) * scalarGL (s_g * s_q)⁻¹ * (u_q * u_g) := by
      simp only [← mul_assoc]; rw [← map_mul diagEmb, mul_inv_cancel, map_one, one_mul]
      simp only [mul_assoc]; rw [scalarGL_comm' (s_g * s_q)⁻¹ (u_q * u_g), mul_assoc]
    rw [← hL, h2, hR]
  have hgq_rel : diagEmb ch.g_q⁻¹ * componentRep P c₀ =
      cuspRepToGL P ch'.𝒜_P * scalarGL (s_g * s_q)⁻¹ * (u_q * u_g) := by
    have hinv : ch.g_q⁻¹ = ch'.𝒜_P.mat⁻¹ * orbitElem U.G 𝔫 c₀ 1 q₀ := by
      change ch'.g_q⁻¹ = _; rw [ch'.hg_q, mul_inv_rev, inv_inv]; rfl
    rw [hinv, map_mul, mul_assoc, hdec]
    change diagEmb ch'.𝒜_P.mat⁻¹ * (componentRep P (orbitClass 𝔫 ch'.c₀ q₀) *
      scalarGL (s_g * s_q)⁻¹ * (u_q * u_g)) = _
    rw [← ch'.hc_q, ← ch'.h𝒜_cl]; simp only [cuspRepToGL, mul_assoc]
  have hcusp_out : mkAdelicCusp 𝔫 (cuspRepToGL P ch'.𝒜_P) = mkAdelicCusp 𝔫 (Quotient.out q).1.out :=
    ch'.h𝒜_cusp.trans (mkAdelicCusp_out_eq (Quotient.out q)).symm
  refine ⟨𝔞_g⁻¹ * 𝔞_q⁻¹, ?_⟩
  rw [hgq_rel, mkAdelicCusp_mul_K1_right _ (mul_mem hu_q hu_g),
    mkAdelicCusp_mul_scalarGL_congr hcusp_out, mul_inv_rev, map_mul, ← mul_assoc,
    mkAdelicCusp_primeToIdele_mul, mkAdelicCusp_primeToIdele_inv]
  exact (mkAdelicCusp_mul_scalarGL_congr
    (mkAdelicCusp_primeToIdele_inv (Quotient.out q).1.out 𝔞_q) (primeToIdele 𝔫 𝔞_g)⁻¹).symm

omit [NumberField.IsTotallyReal F] in
private lemma mkAdelicCusp_gamma_mul_choice {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F}
    (γ : diamondOrbitSubgroup P 𝔫 c₀) (g : GL (Fin 2) F)
    {𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)} {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hu : u ∈ K1 𝔫)
    (heq : componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞) =
      diagEmb (γ : GL (Fin 2) F)⁻¹ * componentRep P c₀ * u) :
    mkAdelicCusp 𝔫 (diagEmb ((γ : GL (Fin 2) F) * g)⁻¹ * componentRep P c₀) =
      mkAdelicCusp 𝔫 (diagEmb g⁻¹ * componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞)) := by
  have h1 : diagEmb (γ : GL (Fin 2) F)⁻¹ * componentRep P c₀ =
      componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞) * u⁻¹ := by
    rw [heq, mul_assoc, mul_inv_cancel, mul_one]
  rw [mul_inv_rev, map_mul, mul_assoc, h1, ← mul_assoc, ← mul_assoc]
  exact mkAdelicCusp_mul_K1_right _ (inv_mem hu)

end AdelicCuspArith

section DisjAndStab

/-- **Unconditional `hdisj_same_orb`** parameterized by any two `GeneralCuspLiftChoice`s. -/
theorem chartOrbOfChoice_hdisj_same_orb (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰)
    {q₁ q₂ : Quotient (cuspDiaSetoid p 𝔫)} (hne : q₁ ≠ q₂)
    (ch₁ : GeneralCuspLiftChoice U 𝔫 q₁) (ch₂ : GeneralCuspLiftChoice U 𝔫 q₂)
    (ho : orbIdx ch₁.pkg q₁ = orbIdx ch₂.pkg q₂)
    (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx ch₁.pkg q₁))) :
    (chartOrbOfChoice U hg 𝔫 ch₁).section_ ≫
        (yOrbUnrAct U 𝔫 (orbIdx ch₁.pkg q₁) h).asIso.hom ≫
        eqToHom (congrArg (yOrbUnr U 𝔫) ho) ≠
      (chartOrbOfChoice U hg 𝔫 ch₂).section_ := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective h
  refine section_comp_act_ne_of_adelicCusp_ne U hg 𝔫 ch₁ ch₂ ho γ fun hcusp ↦ hne ?_
  let c₀ := orbitBaseClass 𝔫 (orbIdx ch₂.pkg q₂)
  have hc_eq : orbitBaseClass 𝔫 (orbIdx ch₁.pkg q₁) = c₀ := congrArg (orbitBaseClass 𝔫) ho
  let γ₂ : diamondOrbitSubgroup P 𝔫 c₀ :=
    ⟨γ.1, Eq.mp (congrArg (fun c ↦ γ.1 ∈ diamondOrbitSubgroup P 𝔫 c) hc_eq) γ.2⟩
  obtain ⟨𝔞_γ, u_γ, hu_γ, heq_γ⟩ := γ₂.2.2
  obtain ⟨𝔟₁, h𝔟₁⟩ := mkAdelicCusp_choice_eq_out_mul U 𝔫 ch₁
  obtain ⟨𝔟₂, h𝔟₂⟩ := mkAdelicCusp_choice_eq_out_mul U 𝔫 ch₂
  have h𝔟₁' : mkAdelicCusp 𝔫 (diagEmb ch₁.g_q⁻¹ * componentRep P c₀) =
      mkAdelicCusp 𝔫 ((Quotient.out q₁).1.out * scalarGL (primeToIdele 𝔫 𝔟₁)) :=
    hc_eq ▸ h𝔟₁
  have hrel : mkAdelicCusp 𝔫 ((Quotient.out q₁).1.out * scalarGL (primeToIdele 𝔫 (𝔞_γ * 𝔟₁))) =
      mkAdelicCusp 𝔫 ((Quotient.out q₂).1.out * scalarGL (primeToIdele 𝔫 𝔟₂)) := by
    rw [mkAdelicCusp_primeToIdele_mul,
      ← mkAdelicCusp_mul_scalarGL_congr h𝔟₁' (primeToIdele 𝔫 𝔞_γ),
      ← mkAdelicCusp_gamma_mul_choice γ₂ ch₁.g_q hu_γ heq_γ]
    exact hcusp.trans h𝔟₂
  have hrel2 : cuspDiaAct p (𝔟₂⁻¹ * (𝔞_γ * 𝔟₁)) (Quotient.out q₁) = Quotient.out q₂ := by
    apply Subtype.ext
    change mkAdelicCusp 𝔫 ((Quotient.out q₁).1.out *
      scalarGL (primeToIdele 𝔫 (𝔟₂⁻¹ * (𝔞_γ * 𝔟₁)))) = (Quotient.out q₂).1
    rw [mkAdelicCusp_primeToIdele_mul, mkAdelicCusp_mul_scalarGL_congr hrel,
      mkAdelicCusp_primeToIdele_inv, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    exact mkAdelicCusp_out_eq (Quotient.out q₂)
  have hset : (cuspDiaSetoid p 𝔫).r (Quotient.out q₁) (Quotient.out q₂) :=
    (cuspDiaSetoid_iff_exists_rayClass p _ _).mpr
      ⟨rayClassMk (narrowRayModulus 𝔫) (𝔟₂⁻¹ * (𝔞_γ * 𝔟₁)),
        (cuspDiaRayAct_rayClassMk p _ _).trans hrel2⟩
  exact (Quotient.out_eq q₁).symm.trans ((Quotient.sound hset).trans (Quotient.out_eq q₂))

/-- **Unconditional `hdisj_same_orb`** for the default family `chartOrb`. -/
theorem chartOrb_hdisj_same_orb (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    (q₁ q₂ : Quotient (cuspDiaSetoid p 𝔫)) (hne : q₁ ≠ q₂)
    (ho : orbIdx (mkPrimeToPCuspPackage p 𝔫) q₁ = orbIdx (mkPrimeToPCuspPackage p 𝔫) q₂)
    (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q₁))) :
    (chartOrb U hg 𝔫 hpr q₁).section_ ≫
        (yOrbUnrAct U 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q₁) h).asIso.hom ≫
        eqToHom (congrArg (yOrbUnr U 𝔫) ho) ≠
      (chartOrb U hg 𝔫 hpr q₂).section_ :=
  chartOrbOfChoice_hdisj_same_orb U hg 𝔫 hne
    (mkGeneralCuspLiftChoice U 𝔫 hpr q₁) (mkGeneralCuspLiftChoice U 𝔫 hpr q₂) ho h

/-- The `→` direction of `hstab_orb_raw` (corrected sign WITHOUT `⁻¹`) for any `GeneralCuspLiftChoice`. -/
theorem chartOrbOfChoice_hstab_orb_mp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    (hd : rayClassMk (narrowRayModulus 𝔫) 𝔞 ∈ diamondStab 𝔫)
    (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx ch.pkg q)))
    (hproj : orbitG0Proj U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx ch.pkg q)) h =
      ⟨rayClassMk (narrowRayModulus 𝔫) 𝔞, hd⟩)
    (hsec : (chartOrbOfChoice U hg 𝔫 ch).section_ ≫
        (yOrbUnrAct U 𝔫 (orbIdx ch.pkg q) h).asIso.hom =
      (chartOrbOfChoice U hg 𝔫 ch).section_) :
    cuspDiaAct p 𝔞 (Quotient.out q) = Quotient.out q := by
  let c₀ := orbitBaseClass 𝔫 (orbIdx ch.pkg q)
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective h
  have hcusp : mkAdelicCusp 𝔫 (diagEmb ((γ : GL (Fin 2) F) * ch.g_q)⁻¹ * componentRep P c₀) =
      mkAdelicCusp 𝔫 (diagEmb ch.g_q⁻¹ * componentRep P c₀) := by
    by_contra hne
    exact section_comp_act_ne_of_adelicCusp_ne U hg 𝔫 ch ch rfl γ hne (by simpa using hsec)
  obtain ⟨𝔞_γ, u_γ, hu_γ, heq_γ⟩ := γ.2.2
  obtain ⟨𝔟, h𝔟⟩ := mkAdelicCusp_choice_eq_out_mul U 𝔫 ch
  have h1 : mkAdelicCusp 𝔫 ((Quotient.out q).1.out * scalarGL (primeToIdele 𝔫 𝔟) *
        scalarGL (primeToIdele 𝔫 𝔞_γ)) =
      mkAdelicCusp 𝔫 ((Quotient.out q).1.out * scalarGL (primeToIdele 𝔫 𝔟)) := by
    rw [← mkAdelicCusp_mul_scalarGL_congr h𝔟,
      ← mkAdelicCusp_gamma_mul_choice γ ch.g_q hu_γ heq_γ]
    exact hcusp.trans h𝔟
  have h2 := mkAdelicCusp_mul_scalarGL_congr h1 (primeToIdele 𝔫 𝔟)⁻¹
  have hfix_γ : cuspDiaAct p 𝔞_γ (Quotient.out q) = Quotient.out q := by
    apply Subtype.ext
    change mkAdelicCusp 𝔫 ((Quotient.out q).1.out * scalarGL (primeToIdele 𝔫 𝔞_γ)) = (Quotient.out q).1
    have hlhs : (Quotient.out q).1.out * scalarGL (primeToIdele 𝔫 𝔟) *
          scalarGL (primeToIdele 𝔫 𝔞_γ) * scalarGL (primeToIdele 𝔫 𝔟)⁻¹ =
        (Quotient.out q).1.out * scalarGL (primeToIdele 𝔫 𝔞_γ) := by
      rw [mul_assoc _ (scalarGL (primeToIdele 𝔫 𝔞_γ)),
        ← scalarGL_comm' (primeToIdele 𝔫 𝔟)⁻¹ (scalarGL (primeToIdele 𝔫 𝔞_γ)),
        ← mul_assoc, mul_assoc (Quotient.out q).1.out, ← map_mul, mul_inv_cancel, map_one, mul_one]
    have hrhs : (Quotient.out q).1.out * scalarGL (primeToIdele 𝔫 𝔟) *
          scalarGL (primeToIdele 𝔫 𝔟)⁻¹ = (Quotient.out q).1.out := by
      rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    rw [hlhs, hrhs] at h2
    exact h2.trans (mkAdelicCusp_out_eq (Quotient.out q))
  have hray : rayClassMk (narrowRayModulus 𝔫) 𝔞 = rayClassMk (narrowRayModulus 𝔫) 𝔞_γ := by
    have hp := (congrArg Subtype.val hproj).symm
    change rayClassMk (narrowRayModulus 𝔫) 𝔞 =
      rayClassMk (narrowRayModulus 𝔫) (diamondOrbitIdeal P 𝔫 c₀ γ) at hp
    rwa [diamondOrbitIdeal_eq γ hu_γ heq_γ] at hp
  exact (cuspDiaAct_eq_of_rayClassMk_eq hray (Quotient.out q)).trans hfix_γ

/-- **Unconditional `hstab_orb_raw`** (corrected sign WITHOUT `⁻¹`) for any `GeneralCuspLiftChoice`. -/
theorem chartOrbOfChoice_hstab_orb_raw (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) :
    (∃ (hd : rayClassMk (narrowRayModulus 𝔫) 𝔞 ∈ diamondStab 𝔫)
        (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx ch.pkg q))),
      orbitG0Proj U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx ch.pkg q)) h =
        ⟨rayClassMk (narrowRayModulus 𝔫) 𝔞, hd⟩ ∧
      (chartOrbOfChoice U hg 𝔫 ch).section_ ≫
          (yOrbUnrAct U 𝔫 (orbIdx ch.pkg q) h).asIso.hom =
        (chartOrbOfChoice U hg 𝔫 ch).section_) ↔
      cuspDiaAct p 𝔞 (Quotient.out q) = Quotient.out q :=
  ⟨fun ⟨hd, h, hproj, hsec⟩ ↦ chartOrbOfChoice_hstab_orb_mp U hg 𝔫 ch 𝔞 hd h hproj hsec,
    chartOrbOfChoice_hstab_orb_mpr U hg 𝔫 ch 𝔞⟩

/-- **Unconditional `hstab_orb_raw`** (corrected sign WITHOUT `⁻¹`) for the default `chartOrb`. -/
theorem chartOrb_hstab_orb_raw (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    (q : Quotient (cuspDiaSetoid p 𝔫)) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) :
    (∃ (hd : rayClassMk (narrowRayModulus 𝔫) 𝔞 ∈ diamondStab 𝔫)
        (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q))),
      orbitG0Proj U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q)) h =
        ⟨rayClassMk (narrowRayModulus 𝔫) 𝔞, hd⟩ ∧
      (chartOrb U hg 𝔫 hpr q).section_ ≫
          (yOrbUnrAct U 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q) h).asIso.hom =
        (chartOrb U hg 𝔫 hpr q).section_) ↔
      cuspDiaAct p 𝔞 (Quotient.out q) = Quotient.out q :=
  chartOrbOfChoice_hstab_orb_raw U hg 𝔫 (mkGeneralCuspLiftChoice U 𝔫 hpr q) 𝔞

end DisjAndStab

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
