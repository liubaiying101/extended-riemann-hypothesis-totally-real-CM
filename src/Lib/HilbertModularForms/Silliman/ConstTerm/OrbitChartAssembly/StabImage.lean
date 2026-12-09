module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueCuspCharts
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.OrbitIndexDia
import Mathlib.Tactic.Group
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.SplitIfs

/-!
# Stabilizer-Image Reduction (`hstab_image`) and `TrueCuspStepDiaProp` (`hcuspStepG_dia`)

1. `eDia_levelCoverTrue_eq`: identifies `(levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g)` with
   the inverse `OrbitQ 𝔫` shift `((g.1 o).1.2)⁻¹ = (g⁻¹.1 o).1.2` on every orbit `o : OrbitIndex 𝔫`.
2. `orbitG0Proj_yTrueActElem_of_mem` & `exists_trueCoverGroup_eq_yTrueActElem`: surjectivity of
   `g ↦ yTrueActElem U.G 𝔫 g⁻¹ o q₀` onto the fiber over `d` in `OrbitG0`.
3. `trueCuspStabImageProp_iff`: reduces `TrueCuspStabImageProp` purely group-theoretically to
   `OrbitG0` stabilizer compatibility on `yOrbUnr U 𝔫 (orbIdx q)`.
4. `trueCuspStepDiaProp_of_stabImage`: proves `TrueCuspStepDiaProp` unconditionally from
   `TrueCuspStabImageProp` for `cuspStepG U 𝔫`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing NumberField
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly

section StabImageReduction

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

theorem eDia_levelCoverTrue_eq (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (g : TrueCoverGroup U.G 𝔫) (o : OrbitIndex 𝔫) :
    (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g) = ((g.1 o).1.2)⁻¹ := by
  change (OrbitFiberProd.proj (trueProj U.G 𝔫) (QuotientGroup.mk 1) g)⁻¹ = ((g.1 o).1.2)⁻¹
  exact congrArg Inv.inv (OrbitFiberProd.proj_eq (trueProj U.G 𝔫) (QuotientGroup.mk 1) o g)

omit [IsTotallyReal F] in
lemma smul_orbitQ_eq_self_iff {𝔫 : (Ideal (𝓞 F))⁰} (d : NarrowRayClassGroup 𝔫) (q₀ : OrbitQ 𝔫) :
    d • q₀ = q₀ ↔ d ∈ diamondStab 𝔫 := by
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q₀
  change QuotientGroup.mk (s := diamondStab 𝔫) (d * r) = QuotientGroup.mk r ↔ d ∈ diamondStab 𝔫
  rw [QuotientGroup.eq]
  have heq : (d * r)⁻¹ * r = d⁻¹ := by
    rw [mul_inv_rev, mul_assoc, mul_comm d⁻¹ r, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [heq]
  exact (diamondStab 𝔫).inv_mem_iff

omit [IsTotallyReal F] in
lemma schreierCocycle_diamondStab_eq_of_mem {𝔫 : (Ideal (𝓞 F))⁰} {d : NarrowRayClassGroup 𝔫}
    (hd : d ∈ diamondStab 𝔫) (q₀ : OrbitQ 𝔫) :
    schreierCocycle (diamondStab 𝔫) d q₀ = ⟨d, hd⟩ := by
  have hsmul : d • q₀ = q₀ := (smul_orbitQ_eq_self_iff d q₀).mpr hd
  apply Subtype.ext
  change (cosetSec (diamondStab 𝔫) (d • q₀))⁻¹ * d * cosetSec (diamondStab 𝔫) q₀ = d
  rw [hsmul, mul_comm _ d, mul_assoc, inv_mul_cancel, mul_one]

theorem orbitG0Proj_yTrueActElem_of_mem (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (g : TrueCoverGroup U.G 𝔫) (o : OrbitIndex 𝔫) (q₀ : OrbitQ 𝔫)
    {d : NarrowRayClassGroup 𝔫}
    (hg : (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g) = d)
    (hfix : (g⁻¹.1 o).1.2 • q₀ = q₀) :
    ∃ hd : d ∈ diamondStab 𝔫,
      orbitG0Proj U.G 𝔫 (orbitBaseClass 𝔫 o) (yTrueActElem U.G 𝔫 g⁻¹ o q₀) = ⟨d, hd⟩ := by
  have hshift : (g⁻¹.1 o).1.2 = d := by
    change ((g.1 o).1.2)⁻¹ = d
    rw [← eDia_levelCoverTrue_eq U 𝔫 g o]
    exact hg
  rw [hshift] at hfix
  have hd : d ∈ diamondStab 𝔫 := (smul_orbitQ_eq_self_iff d q₀).mp hfix
  refine ⟨hd, ?_⟩
  dsimp only [yTrueActElem]
  rw [hshift, (smul_orbitQ_eq_self_iff d q₀).mpr hd, map_mul, map_mul, map_inv]
  have hab : ∀ a b : diamondStab 𝔫, a * b * a⁻¹ = b := fun a b ↦ by
    apply Subtype.ext
    change (a : NarrowRayClassGroup 𝔫) * b * (a : NarrowRayClassGroup 𝔫)⁻¹ = b
    rw [mul_comm (a : NarrowRayClassGroup 𝔫) b, mul_assoc, mul_inv_cancel, mul_one]
  rw [hab]
  have hproj : orbitG0Proj U.G 𝔫 (orbitBaseClass 𝔫 o) ((g⁻¹.1 o).1.1 q₀) =
      schreierCocycle (diamondStab 𝔫) (g⁻¹.1 o).1.2 q₀ :=
    (g⁻¹.1 o).2 q₀
  rw [hproj, hshift]
  exact schreierCocycle_diamondStab_eq_of_mem hd q₀

theorem exists_trueCoverGroup_eq_yTrueActElem (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (q₀ : OrbitQ 𝔫) (d : NarrowRayClassGroup 𝔫)
    (hd : d ∈ diamondStab 𝔫) (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o))
    (hh : orbitG0Proj U.G 𝔫 (orbitBaseClass 𝔫 o) h = ⟨d, hd⟩) :
    ∃ g : TrueCoverGroup U.G 𝔫,
      (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g) = d ∧
      yTrueActElem U.G 𝔫 g⁻¹ o q₀ = h := by
  let c₀ := orbitBaseClass 𝔫 o
  let f_o : OrbitQ 𝔫 → OrbitG0 U.G 𝔫 c₀ := fun q' ↦
    if q' = q₀ then (orbitCosetAlignElem U.G 𝔫 o q₀)⁻¹ * h * orbitCosetAlignElem U.G 𝔫 o q₀
    else (orbitG0Proj_surjective U.G 𝔫 c₀ (schreierCocycle (diamondStab 𝔫) d q')).choose
  have hf_o : ∀ q' : OrbitQ 𝔫,
      orbitG0Proj U.G 𝔫 c₀ (f_o q') = schreierCocycle (diamondStab 𝔫) d q' := by
    intro q'
    dsimp only [f_o]
    split_ifs with hq
    · subst hq
      rw [map_mul, map_mul, map_inv]
      have hab : (orbitG0Proj U.G 𝔫 c₀ (orbitCosetAlignElem U.G 𝔫 o q'))⁻¹ *
            orbitG0Proj U.G 𝔫 c₀ h * orbitG0Proj U.G 𝔫 c₀ (orbitCosetAlignElem U.G 𝔫 o q') =
          orbitG0Proj U.G 𝔫 c₀ h := by
        apply Subtype.ext
        change ((orbitG0Proj U.G 𝔫 c₀ (orbitCosetAlignElem U.G 𝔫 o q') : diamondStab 𝔫) :
              NarrowRayClassGroup 𝔫)⁻¹ *
            (orbitG0Proj U.G 𝔫 c₀ h : NarrowRayClassGroup 𝔫) *
            (orbitG0Proj U.G 𝔫 c₀ (orbitCosetAlignElem U.G 𝔫 o q') : NarrowRayClassGroup 𝔫) =
          (orbitG0Proj U.G 𝔫 c₀ h : NarrowRayClassGroup 𝔫)
        rw [mul_comm _ (orbitG0Proj U.G 𝔫 c₀ h : NarrowRayClassGroup 𝔫), mul_assoc,
          inv_mul_cancel, mul_one]
      rw [hab, hh, schreierCocycle_diamondStab_eq_of_mem hd q']
    · exact (orbitG0Proj_surjective U.G 𝔫 c₀ (schreierCocycle (diamondStab 𝔫) d q')).choose_spec
  let x_o : TwistedWreathExt (orbitG0Proj U.G 𝔫 c₀) := ⟨(f_o, d), hf_o⟩
  have hsurj : ∀ o' : OrbitIndex 𝔫,
      ∃ x : TwistedWreathExt (orbitG0Proj U.G 𝔫 (orbitBaseClass 𝔫 o')),
        trueProj U.G 𝔫 o' x = d :=
    fun o' ↦ TwistedWreathExt.proj_surjective (orbitG0Proj_surjective U.G 𝔫 (orbitBaseClass 𝔫 o')) d
  let g_inv : TrueCoverGroup U.G 𝔫 :=
    ⟨fun o' ↦ if h_eq : o' = o then h_eq ▸ x_o else (hsurj o').choose, by
      intro o₁ o₂
      have hval : ∀ o', trueProj U.G 𝔫 o'
          (if h_eq : o' = o then h_eq ▸ x_o else (hsurj o').choose) = d := by
        intro o'
        split_ifs with h_eq
        · subst h_eq; rfl
        · exact (hsurj o').choose_spec
      rw [hval o₁, hval o₂]⟩
  refine ⟨g_inv⁻¹, ?_, ?_⟩
  · have h1 : (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g_inv) = d⁻¹ := by
      rw [eDia_levelCoverTrue_eq U 𝔫 g_inv o]
      change ((if h_eq : o = o then h_eq ▸ x_o else (hsurj o).choose).1.2)⁻¹ = d⁻¹
      simp only [↓reduceDIte]
      rfl
    let g_invL : (levelCoverTrue U 𝔫).G := g_inv
    change (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g_invL)⁻¹ = d
    rw [map_inv, show (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g_invL) = d⁻¹ from h1, inv_inv]
  · rw [inv_inv]
    have hx : g_inv.1 o = x_o := by
      change (if h_eq : o = o then h_eq ▸ x_o else (hsurj o).choose) = x_o
      simp only [↓reduceDIte]
    dsimp only [yTrueActElem]
    rw [hx]
    have hx2 : x_o.1.2 = d := rfl
    rw [hx2, (smul_orbitQ_eq_self_iff d q₀).mpr hd]
    change orbitCosetAlignElem U.G 𝔫 o q₀ * f_o q₀ * (orbitCosetAlignElem U.G 𝔫 o q₀)⁻¹ = h
    dsimp only [f_o]
    simp only [↓reduceIte]
    group

/-- Purely group-theoretic reduction of `TrueCuspStabImageProp`: `L.G`-stabilizer existence
at `(orbIdx q, compQ q)` is equivalent to `OrbitG0`-stabilizer existence on `yOrbUnr U 𝔫 (orbIdx q)`. -/
theorem trueCuspStabImageProp_iff (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (orbIdx : Quotient (cuspDiaSetoid p 𝔫) → OrbitIndex 𝔫)
    (compQ : Quotient (cuspDiaSetoid p 𝔫) → OrbitQ 𝔫)
    (chartOrb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 (orbIdx q))) :
    TrueCuspStabImageProp U 𝔫 orbIdx compQ chartOrb ↔
      ∀ (q : Quotient (cuspDiaSetoid p 𝔫)) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)),
        (∃ (hd : rayClassMk (narrowRayModulus 𝔫) 𝔞 ∈ diamondStab 𝔫)
            (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx q))),
          orbitG0Proj U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx q)) h =
            ⟨rayClassMk (narrowRayModulus 𝔫) 𝔞, hd⟩ ∧
          (chartOrb q).section_ ≫ (yOrbUnrAct U 𝔫 (orbIdx q) h).asIso.hom =
            (chartOrb q).section_) ↔
          cuspDiaAct p 𝔞 (Quotient.out q) = Quotient.out q := by
  let L := levelCoverTrue U 𝔫
  have hex_iff (q : Quotient (cuspDiaSetoid p 𝔫)) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) :
      (∃ g : L.G,
        L.eDia (QuotientGroup.mk g) = rayClassMk (narrowRayModulus 𝔫) 𝔞 ∧
        (chartOfYOrbUnr U 𝔫 (orbIdx q) (compQ q) (chartOrb q)).section_ ≫
            (L.σY' g⁻¹).asIso.hom =
          (chartOfYOrbUnr U 𝔫 (orbIdx q) (compQ q) (chartOrb q)).section_) ↔
      (∃ (hd : rayClassMk (narrowRayModulus 𝔫) 𝔞 ∈ diamondStab 𝔫)
          (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx q))),
        orbitG0Proj U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx q)) h =
          ⟨rayClassMk (narrowRayModulus 𝔫) 𝔞, hd⟩ ∧
        (chartOrb q).section_ ≫ (yOrbUnrAct U 𝔫 (orbIdx q) h).asIso.hom =
          (chartOrb q).section_) := by
    let o := orbIdx q
    let q₀ := compQ q
    let d := rayClassMk (narrowRayModulus 𝔫) 𝔞
    have : IsOpenImmersion (yTrueUnrι U 𝔫 o q₀) := isOpenImmersion_yTrueUnrι U 𝔫 o q₀
    constructor
    · rintro ⟨g, hg_dia, hg_sec⟩
      let g' : TrueCoverGroup U.G 𝔫 := g
      have hpt : ((chartOfYOrbUnr U 𝔫 o q₀ (chartOrb q)).section_ ≫
          ((levelCoverTrue U 𝔫).σY' g'⁻¹).asIso.hom) (closedPoint (levelCoverTrue U 𝔫).E.O') =
          (chartOfYOrbUnr U 𝔫 o q₀ (chartOrb q)).c := by
        rw [hg_sec]
        exact (chartOfYOrbUnr U 𝔫 o q₀ (chartOrb q)).section_closedPoint
      have hfix : (g'⁻¹.1 o).1.2 • q₀ = q₀ :=
        (chartOfYOrbUnr_eq_pair_of_closedPoint_eq U 𝔫 (chartOrb q) (chartOrb q) g'⁻¹ hpt).2
      obtain ⟨hd, hproj⟩ := orbitG0Proj_yTrueActElem_of_mem U 𝔫 g' o q₀ hg_dia hfix
      refine ⟨hd, yTrueActElem U.G 𝔫 g'⁻¹ o q₀, hproj, ?_⟩
      have hsec' : ((chartOrb q).section_ ≫
            (yOrbUnrAct U 𝔫 o (yTrueActElem U.G 𝔫 g'⁻¹ o q₀)).asIso.hom) ≫
            yTrueUnrι U 𝔫 o q₀ =
          (chartOrb q).section_ ≫ yTrueUnrι U 𝔫 o q₀ := by
        have hcomp := chartOfYOrbUnr_section_comp_act U 𝔫 o q₀ (chartOrb q) g'⁻¹
        rw [hfix] at hcomp
        exact hcomp.symm.trans (hg_sec.trans (chartOfYOrbUnr_section U 𝔫 o q₀ (chartOrb q)))
      exact (cancel_mono (yTrueUnrι U 𝔫 o q₀)).mp hsec'
    · rintro ⟨hd, h, hh, hsec⟩
      obtain ⟨g, hg_dia, hg_el⟩ :=
        exists_trueCoverGroup_eq_yTrueActElem U 𝔫 o q₀ d hd h hh
      let gL : L.G := g
      refine ⟨gL, hg_dia, ?_⟩
      have hfix : (g⁻¹.1 o).1.2 • q₀ = q₀ := by
        have h1 : (g⁻¹.1 o).1.2 = d := by
          change ((g.1 o).1.2)⁻¹ = d
          rw [← eDia_levelCoverTrue_eq U 𝔫 g o]
          exact hg_dia
        rw [h1]
        exact (smul_orbitQ_eq_self_iff d q₀).mpr hd
      change (chartOfYOrbUnr U 𝔫 o q₀ (chartOrb q)).section_ ≫
          ((levelCoverTrue U 𝔫).σY' (g⁻¹ : TrueCoverGroup U.G 𝔫)).asIso.hom =
        (chartOfYOrbUnr U 𝔫 o q₀ (chartOrb q)).section_
      rw [chartOfYOrbUnr_section_comp_act U 𝔫 o q₀ (chartOrb q) g⁻¹, hfix, hg_el, hsec,
        ← chartOfYOrbUnr_section U 𝔫 o q₀ (chartOrb q)]
  exact ⟨fun H q 𝔞 ↦ (hex_iff q 𝔞).symm.trans (H q 𝔞),
    fun H q 𝔞 ↦ (hex_iff q 𝔞).trans (H q 𝔞)⟩

/-- **Unconditional `hcuspStepG_dia` from `TrueCuspStabImageProp`:**
for `cuspStepG U 𝔫`, `TrueCuspStabImageProp` immediately yields `TrueCuspStepDiaProp`. -/
theorem trueCuspStepDiaProp_of_stabImage (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (orbIdx : Quotient (cuspDiaSetoid p 𝔫) → OrbitIndex 𝔫)
    (compQ : Quotient (cuspDiaSetoid p 𝔫) → OrbitQ 𝔫)
    (chartOrb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 (orbIdx q)))
    (hstab : TrueCuspStabImageProp U 𝔫 orbIdx compQ chartOrb) :
    TrueCuspStepDiaProp U 𝔫 orbIdx compQ chartOrb (cuspStepG U 𝔫) := by
  let L := levelCoverTrue U 𝔫
  intro 𝔞 c
  let c' := cuspDiaAct p 𝔞 c
  have hq : (⟦c'⟧ : Quotient (cuspDiaSetoid p 𝔫)) = ⟦c⟧ := cuspDiaAct_mk p 𝔞 c
  let q : Quotient (cuspDiaSetoid p 𝔫) := ⟦c⟧
  let s : NarrowRayClassGroup 𝔫 :=
    (cuspStepRay p c')⁻¹ * rayClassMk (narrowRayModulus 𝔫) 𝔞 * cuspStepRay p c
  have hs_fix : cuspDiaRayAct p s (Quotient.out q) = Quotient.out q := by
    dsimp only [s]
    rw [cuspDiaRayAct_mul, cuspDiaRayAct_mul, cuspStepRay_spec, cuspDiaRayAct_rayClassMk]
    change cuspDiaRayAct p (cuspStepRay p c')⁻¹ c' = Quotient.out q
    have hspec' : cuspDiaRayAct p (cuspStepRay p c') (Quotient.out q) = c' := by
      have h1 := cuspStepRay_spec p c'
      rwa [hq] at h1
    conv_lhs => rhs; rw [← hspec']
    rw [cuspDiaRayAct_inv_cancel]
  obtain ⟨𝔞_s, h𝔞_s⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) s
  have hs_act : cuspDiaAct p 𝔞_s (Quotient.out q) = Quotient.out q := by
    rw [← cuspDiaRayAct_rayClassMk, h𝔞_s]; exact hs_fix
  obtain ⟨h, hh_dia, hh_sec⟩ := (hstab q 𝔞_s).mpr hs_act
  let g : L.G := cuspStepG U 𝔫 c * h * (cuspStepG U 𝔫 c')⁻¹
  refine ⟨g, ?_, ?_⟩
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      map_mul, map_mul, map_inv, eDia_cuspStepG, eDia_cuspStepG, hh_dia, h𝔞_s]
    dsimp only [s]
    rw [inv_inv, mul_comm (cuspStepRay p c)⁻¹, mul_assoc, mul_assoc]
    have hcan : cuspStepRay p c * (cuspStepRay p c)⁻¹ = 1 := mul_inv_cancel _
    rw [← mul_assoc (cuspStepRay p c), hcan, one_mul,
      mul_comm (cuspStepRay p c')⁻¹ (rayClassMk (narrowRayModulus 𝔫) 𝔞),
      mul_assoc, inv_mul_cancel, mul_one]
  · have hmul_hom (a b : L.G) :
        (L.σY' a).asIso.hom ≫ (L.σY' b).asIso.hom = (L.σY' (b * a)).asIso.hom := by
      rw [map_mul, Aut.mul_asIso]; rfl
    have hg_mul : g⁻¹ * cuspStepG U 𝔫 c = cuspStepG U 𝔫 c' * h⁻¹ := by
      dsimp only [g]; group
    have hsec_eq :
        ((chartOfYOrbUnr U 𝔫 (orbIdx q) (compQ q) (chartOrb q)).section_ ≫
            (L.σY' (cuspStepG U 𝔫 c)).asIso.hom) ≫
            (L.σY' g⁻¹).asIso.hom =
          (chartOfYOrbUnr U 𝔫 (orbIdx q) (compQ q) (chartOrb q)).section_ ≫
            (L.σY' (cuspStepG U 𝔫 c')).asIso.hom := by
      rw [Category.assoc, hmul_hom, hg_mul, ← hmul_hom, ← Category.assoc, hh_sec]
    suffices H : ∀ (q' : Quotient (cuspDiaSetoid p 𝔫)) (hq' : q' = q),
        ((chartOfYOrbUnr U 𝔫 (orbIdx q) (compQ q) (chartOrb q)).section_ ≫
            (L.σY' (cuspStepG U 𝔫 c)).asIso.hom) ≫
            (L.σY' g⁻¹).asIso.hom =
          (chartOfYOrbUnr U 𝔫 (orbIdx q') (compQ q') (chartOrb q')).section_ ≫
            (L.σY' (cuspStepG U 𝔫 c')).asIso.hom by
      exact H ⟦c'⟧ hq
    intro q' hq'; subst hq'; exact hsec_eq

end StabImageReduction

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
