module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.ComplexMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.FiberTrivReduce
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitCoreEquiv
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLinEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.PointSheetEval
import Lib.HilbertModularForms.Silliman.ConstTerm.FullCover.FullCoverGroup
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.CrossAutomorphy
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Sheet-Evaluation Engine and `TrueCoverGroup` Constructors

1. `gl2_scalar_comm`, `automorphyFactor_one_ne_zero`, `automorphyFactor_one_inv_apply`.
2. `eDia_trueGlobalCoverμ_eq` & `exists_trueCoverGroup_eq_yTrueActElem_general`: constructs
   elements `g : TrueCoverGroup` with prescribed `eDia [g] = d` and `yTrueActElem g⁻¹ o q = h`.
3. `eval_trueCoverLin_on_sheet`: sheet evaluation theorem reducing `linωInvHom` of
   `trueCoverGluedHodgeLin` between any two classes `c₁, c₂` in the same orbit to a single
   `GL₂⁺(F)` matrix/automorphy identity.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section GroupAndSheetHelpers

variable {F : Type} [Field F]

lemma gl2_scalar_comm (a : Fˣ) (M : GL (Fin 2) F) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) a * M = M * Matrix.GeneralLinearGroup.scalar (Fin 2) a := by
  apply Units.ext
  change (algebraMap F (Matrix (Fin 2) (Fin 2) F) (a : F)) * (M : Matrix (Fin 2) (Fin 2) F) =
    (M : Matrix (Fin 2) (Fin 2) F) * (algebraMap F (Matrix (Fin 2) (Fin 2) F) (a : F))
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

variable [NumberField F] [NumberField.IsTotallyReal F]

lemma automorphyFactor_one_ne_zero {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (τ : HilbertHalfSpace F) :
    automorphyFactor 1 γ τ ≠ 0 := by
  have h1 := automorphyFactor_one_mul (inv_mem hγ) hγ τ
  rw [inv_mul_cancel, automorphyFactor_one_one] at h1
  exact right_ne_zero_of_mul (h1.symm ▸ one_ne_zero)

lemma automorphyFactor_one_inv_apply {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (τ : HilbertHalfSpace F) :
    automorphyFactor 1 γ⁻¹ (γ • τ) = (automorphyFactor 1 γ τ)⁻¹ := by
  have h1 := automorphyFactor_one_mul (inv_mem hγ) hγ τ
  rw [inv_mul_cancel, automorphyFactor_one_one] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

variable (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)

/-- Explicit formula for `(trueGlobalCoverμ (mkTrueSetup P p 𝔫).G 𝔫).eDia [g]` on any orbit `o`. -/
theorem eDia_trueGlobalCoverμ_eq (g : TrueCoverGroup (mkTrueSetup P p 𝔫).G 𝔫) (o : OrbitIndex 𝔫) :
    (trueGlobalCoverμ (mkTrueSetup P p 𝔫).G 𝔫).eDia (QuotientGroup.mk g) = ((g.1 o).1.2)⁻¹ := by
  let U := mkTrueSetup P p 𝔫
  have hcompat : (g.1 (QuotientGroup.mk 1 : OrbitIndex 𝔫)).1.2 = (g.1 o).1.2 :=
    g.2 (QuotientGroup.mk 1 : OrbitIndex 𝔫) o
  change ((OrbitFiberProd.proj (trueProj U.G 𝔫) (QuotientGroup.mk 1 : OrbitIndex 𝔫)) g)⁻¹ = ((g.1 o).1.2)⁻¹
  exact congrArg Inv.inv hcompat

/-- General constructor of `g : TrueCoverGroup` with prescribed `eDia [g] = d`, `trueCoverActQ g⁻¹ q = d • q`,
and `yTrueActElem g⁻¹ o q = h`, whenever the cocycle condition at `q` holds. -/
theorem exists_trueCoverGroup_eq_yTrueActElem_general (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (d : NarrowRayClassGroup 𝔫) (h : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o))
    (hh : orbitG0Proj (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o)
        ((orbitCosetAlignElem (mkTrueSetup P p 𝔫).G 𝔫 o (d • q))⁻¹ * h *
          orbitCosetAlignElem (mkTrueSetup P p 𝔫).G 𝔫 o q) =
      schreierCocycle (diamondStab 𝔫) d q) :
    ∃ g : TrueCoverGroup (mkTrueSetup P p 𝔫).G 𝔫,
      (trueGlobalCoverμ (mkTrueSetup P p 𝔫).G 𝔫).eDia (QuotientGroup.mk g) = d ∧
      trueCoverActQ P p 𝔫 o g⁻¹ q = d • q ∧
      yTrueActElem (mkTrueSetup P p 𝔫).G 𝔫 g⁻¹ o q = h := by
  let U := mkTrueSetup P p 𝔫
  let c₀ := orbitBaseClass 𝔫 o
  let f_o : OrbitQ 𝔫 → OrbitG0 U.G 𝔫 c₀ := fun q' ↦
    if q' = q then (orbitCosetAlignElem U.G 𝔫 o (d • q))⁻¹ * h * orbitCosetAlignElem U.G 𝔫 o q
    else (orbitG0Proj_surjective U.G 𝔫 c₀ (schreierCocycle (diamondStab 𝔫) d q')).choose
  have hf_o : ∀ q' : OrbitQ 𝔫,
      orbitG0Proj U.G 𝔫 c₀ (f_o q') = schreierCocycle (diamondStab 𝔫) d q' := by
    intro q'; dsimp only [f_o]; split_ifs with hq
    · subst hq; exact hh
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
        intro o'; split_ifs with h_eq
        · subst h_eq; rfl
        · exact (hsurj o').choose_spec
      rw [hval o₁, hval o₂]⟩
  have hx : g_inv.1 o = x_o := by
    change (if h_eq : o = o then h_eq ▸ x_o else (hsurj o).choose) = x_o
    simp only [↓reduceDIte]
  refine ⟨g_inv⁻¹, ?_, ?_, ?_⟩
  · have h1 : (trueGlobalCoverμ U.G 𝔫).eDia (QuotientGroup.mk g_inv) = d⁻¹ := by
      rw [eDia_trueGlobalCoverμ_eq P p 𝔫 g_inv o, hx]
    let g_invG : (trueGlobalCoverμ U.G 𝔫).G := g_inv
    change (trueGlobalCoverμ U.G 𝔫).eDia (QuotientGroup.mk g_invG)⁻¹ = d
    rw [map_inv, show (trueGlobalCoverμ U.G 𝔫).eDia (QuotientGroup.mk g_invG) = d⁻¹ from h1, inv_inv]
  · change (((g_inv⁻¹)⁻¹.1 o).1.2) • q = d • q
    rw [inv_inv, hx]
  · rw [inv_inv]; dsimp only [yTrueActElem]; rw [hx]
    change orbitCosetAlignElem U.G 𝔫 o (d • q) * f_o q * (orbitCosetAlignElem U.G 𝔫 o q)⁻¹ = h
    dsimp only [f_o]; simp only [↓reduceIte]; group

private lemma eqToHom_pullbackComp_fst {X Y Z : Scheme.{0}} {f₁ f₂ : X ⟶ Y} (hf : f₁ = f₂)
    (g : Y ⟶ Z) (L : InvertibleSheaf Z) :
    (InvertibleSheaf.pullbackComp f₁ g).inv.app L ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ((InvertibleSheaf.pullback g).obj L)) hf) =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) (congrArg (· ≫ g) hf)) ≫
        (InvertibleSheaf.pullbackComp f₂ g).inv.app L := by subst hf; simp

private lemma eqToHom_pullback_map_ge {X Y : Scheme.{0}} {f₁ f₂ : X ⟶ Y} (hf : f₁ = f₂)
    {L₁ L₂ : InvertibleSheaf Y} (φ : L₁ ⟶ L₂) :
    (InvertibleSheaf.pullback f₁).map φ ≫ eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₂) hf) =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₁) hf) ≫
        (InvertibleSheaf.pullback f₂).map φ := by subst hf; simp

private lemma orbitTriv₀_congr (o : OrbitIndex 𝔫) {τ₁ τ₂ : HilbertHalfSpace F} (hτ : τ₁ = τ₂) :
    (orbitTriv₀ (mkTrueSetup P p 𝔫) o τ₁).hom =
      eqToHom (congrArg (fun τ' ↦ (InvertibleSheaf.pullback
        (yOrbAbelianComplexPt (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) τ')).obj
          (orbitω₀ (mkTrueSetup P p 𝔫) o)) hτ) ≫
        (orbitTriv₀ (mkTrueSetup P p 𝔫) o τ₂).hom := by subst hτ; simp

private lemma fiberTriv₁_eq_of_orbit_eq (c₂ : NarrowClassGroup F) (τ₂ : HilbertHalfSpace F)
    (o : OrbitIndex 𝔫) (q₂ : OrbitQ 𝔫) (ho : orbitIdxOfClass 𝔫 c₂ = o)
    (hq : orbitQOfClass 𝔫 c₂ = q₂) :
    ∃ h2 : (fam_trueSetup P p 𝔫 c₂).D.η τ₂ ≫ (fam_trueSetup P p 𝔫 c₂).U.ι ≫
        q_glob_trueSetup P p 𝔫 c₂ =
      yOrbAbelianComplexPt (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o)
        ((classCrossMat P p 𝔫 c₂)⁻¹ • τ₂) ≫ sheetIncl P p 𝔫 o q₂,
      (fiberTriv₁ (trueCoverGluedHodgeSheaf P p 𝔫) (fam_trueSetup P p 𝔫 c₂)
          (q_glob_trueSetup P p 𝔫 c₂) (eω_glob_trueSetup P p 𝔫 c₂) τ₂).hom =
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj
            (trueCoverGluedHodgeSheaf P p 𝔫)) h2) ≫
          (InvertibleSheaf.pullbackComp
            (yOrbAbelianComplexPt (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o)
              ((classCrossMat P p 𝔫 c₂)⁻¹ • τ₂)) (sheetIncl P p 𝔫 o q₂)).inv.app
            (trueCoverGluedHodgeSheaf P p 𝔫) ≫
          (InvertibleSheaf.pullback
            (yOrbAbelianComplexPt (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o)
              ((classCrossMat P p 𝔫 c₂)⁻¹ • τ₂))).map (sheetGlueIso P p 𝔫 o q₂).hom ≫
          (orbitTriv₀ (mkTrueSetup P p 𝔫) o ((classCrossMat P p 𝔫 c₂)⁻¹ • τ₂)).hom ≫
          ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
            (toSpecℂ ⊤ (((((normFactorScale P (orbitBaseClass 𝔫 o))⁻¹ * discrScale F) ^
                Module.finrank ℚ F)⁻¹) *
              automorphyFactor 1 (classCrossMat P p 𝔫 c₂)⁻¹ τ₂))) := by
  subst ho; subst hq
  exact ⟨fam_eta_comp_q_glob P p 𝔫 c₂ τ₂, fiberTriv₁_trueSetup_eq_orbitTriv₀ P p 𝔫 c₂ τ₂⟩

/-- **Master sheet-evaluation theorem:** given `c₁, c₂` in the same orbit `o`, `g : TrueCoverGroup`,
`α₀ ∈ orbitCore`, point identity `hpt`, and automorphy scalar identity `hs`, proves the exact
weight-1 fiber transformation law for `trueCoverGluedHodgeLin P p 𝔫` at `g`. -/
theorem eval_trueCoverLin_on_sheet (c₁ c₂ : NarrowClassGroup F)
    (ho : orbitIdxOfClass 𝔫 c₁ = orbitIdxOfClass 𝔫 c₂)
    (τ₁ τ₂ : HilbertHalfSpace F) (g : TrueCoverGroup (mkTrueSetup P p 𝔫).G 𝔫)
    (hq' : trueCoverActQ P p 𝔫 (orbitIdxOfClass 𝔫 c₁) g⁻¹ (orbitQOfClass 𝔫 c₁) = orbitQOfClass 𝔫 c₂)
    (α₀ : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 (orbitIdxOfClass 𝔫 c₁)))
    (hα₀ : α₀ ∈ orbitCore (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 (orbitIdxOfClass 𝔫 c₁)))
    (hpt : orbDiaMat (mkTrueSetup P p 𝔫) (orbitBaseClass 𝔫 (orbitIdxOfClass 𝔫 c₁))
          (yTrueActElem (mkTrueSetup P p 𝔫).G 𝔫 g⁻¹ (orbitIdxOfClass 𝔫 c₁) (orbitQOfClass 𝔫 c₁))⁻¹ •
        ((classCrossMat P p 𝔫 c₁)⁻¹ • τ₁) =
      (α₀ : GL (Fin 2) F) • ((classCrossMat P p 𝔫 c₂)⁻¹ • τ₂))
    (s_target : ℂ)
    (hs : automorphyFactor 1 (classCrossMat P p 𝔫 c₁)⁻¹ τ₁ *
        automorphyFactor 1 (orbDiaMat (mkTrueSetup P p 𝔫) (orbitBaseClass 𝔫 (orbitIdxOfClass 𝔫 c₁))
          (yTrueActElem (mkTrueSetup P p 𝔫).G 𝔫 g⁻¹ (orbitIdxOfClass 𝔫 c₁) (orbitQOfClass 𝔫 c₁))⁻¹)
          ((classCrossMat P p 𝔫 c₁)⁻¹ • τ₁) *
        (automorphyFactor 1 (α₀ : GL (Fin 2) F) ((classCrossMat P p 𝔫 c₂)⁻¹ • τ₂))⁻¹ =
      automorphyFactor 1 (classCrossMat P p 𝔫 c₂)⁻¹ τ₂ * s_target) :
    ∃ (hη : ((fam_trueSetup P p 𝔫 c₁).D.η τ₁ ≫ (fam_trueSetup P p 𝔫 c₁).U.ι ≫
            q_glob_trueSetup P p 𝔫 c₁) ≫
          (restrictAction (yTrueActμ (mkTrueSetup P p 𝔫).G 𝔫)
            (isInvariant_yTrueAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫) g⁻¹).asIso.hom =
        (fam_trueSetup P p 𝔫 c₂).D.η τ₂ ≫ (fam_trueSetup P p 𝔫 c₂).U.ι ≫
          q_glob_trueSetup P p 𝔫 c₂),
      (InvertibleSheaf.pullbackComp ((fam_trueSetup P p 𝔫 c₁).D.η τ₁ ≫ (fam_trueSetup P p 𝔫 c₁).U.ι ≫
            q_glob_trueSetup P p 𝔫 c₁)
          (restrictAction (yTrueActμ (mkTrueSetup P p 𝔫).G 𝔫)
            (isInvariant_yTrueAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫) g⁻¹).asIso.hom).inv.app
          (trueCoverGluedHodgeSheaf P p 𝔫) ≫
        (InvertibleSheaf.pullback ((fam_trueSetup P p 𝔫 c₁).D.η τ₁ ≫ (fam_trueSetup P p 𝔫 c₁).U.ι ≫
            q_glob_trueSetup P p 𝔫 c₁)).map
          (linωInvHom (trueCoverGluedHodgeLin P p 𝔫) g) ≫
        (fiberTriv₁ (trueCoverGluedHodgeSheaf P p 𝔫) (fam_trueSetup P p 𝔫 c₁)
          (q_glob_trueSetup P p 𝔫 c₁) (eω_glob_trueSetup P p 𝔫 c₁) τ₁).hom =
      eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj (trueCoverGluedHodgeSheaf P p 𝔫)) hη) ≫
        (fiberTriv₁ (trueCoverGluedHodgeSheaf P p 𝔫) (fam_trueSetup P p 𝔫 c₂)
          (q_glob_trueSetup P p 𝔫 c₂) (eω_glob_trueSetup P p 𝔫 c₂) τ₂).hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ s_target)) := by
  let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c₁; let q₁ := orbitQOfClass 𝔫 c₁
  let c₀ := orbitBaseClass 𝔫 o; let ω_glob := trueCoverGluedHodgeSheaf P p 𝔫
  let σ_glob := restrictAction (yTrueActμ U.G 𝔫) (isInvariant_yTrueAbelianOpenμ U.G 𝔫)
  let σ₀ := yOrbAbelianActμ U.G 𝔫 c₀
  let q' := trueCoverActQ P p 𝔫 o g⁻¹ q₁
  let h_orb := (yTrueActElem U.G 𝔫 g⁻¹ o q₁)⁻¹
  let τ₁' := (classCrossMat P p 𝔫 c₁)⁻¹ • τ₁; let τ₂' := (classCrossMat P p 𝔫 c₂)⁻¹ • τ₂
  let x₁ := yOrbAbelianComplexPt U.G 𝔫 c₀ τ₁'; let x₂ := yOrbAbelianComplexPt U.G 𝔫 c₀ τ₂'
  let p₁ := (fam_trueSetup P p 𝔫 c₁).D.η τ₁ ≫ (fam_trueSetup P p 𝔫 c₁).U.ι ≫ q_glob_trueSetup P p 𝔫 c₁
  let p₂ := (fam_trueSetup P p 𝔫 c₂).D.η τ₂ ≫ (fam_trueSetup P p 𝔫 c₂).U.ι ≫ q_glob_trueSetup P p 𝔫 c₂
  have h1 : p₁ = x₁ ≫ sheetIncl P p 𝔫 o q₁ := fam_eta_comp_q_glob P p 𝔫 c₁ τ₁
  obtain ⟨h2, htriv2⟩ := fiberTriv₁_eq_of_orbit_eq P p 𝔫 c₂ τ₂ o q' ho.symm hq'.symm
  have hx_act : x₁ ≫ (σ₀ h_orb⁻¹).asIso.hom = x₂ := by
    change yOrbAbelianComplexPt U.G 𝔫 c₀ τ₁' ≫ (yOrbAbelianActμ U.G 𝔫 c₀ h_orb⁻¹).asIso.hom = _
    rw [yOrbAbelianComplexPt_act_orbDiaMat U c₀ h_orb τ₁', hpt]
    exact yOrbAbelianComplexPt_orbitCore U.G 𝔫 c₀ hα₀ τ₂'
  have hη : p₁ ≫ (σ_glob g⁻¹).asIso.hom = p₂ := by
    rw [h1, Category.assoc, sheetIncl_act P p 𝔫 g o q₁, ← Category.assoc, hx_act, ← h2]
  refine ⟨hη, ?_⟩
  let C₀ : ℂ := ((((normFactorScale P c₀)⁻¹ * discrScale F) ^ Module.finrank ℚ F)⁻¹)
  have htriv1 := fiberTriv₁_trueSetup_eq_orbitTriv₀ P p 𝔫 c₁ τ₁
  have hpt_sh := trueCoverGluedHodgeLin_point_eval P p 𝔫 g o q₁ x₁
  have hlin0 := orbitLin0_fiber_eval U o h_orb τ₁'
  have hcore := orbitCore_fiberTriv_change U o hα₀ τ₂'
  have hsm_mul (z₁ z₂ : ℂ) :
      (ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ z₁)) :
          𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ z₂)) =
      (ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ (z₁ * z₂))) :
          𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) := by
    apply ObjectProperty.hom_ext
    change (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _ ≫
        (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _ =
      (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _
    rw [← Scheme.Modules.globalSectionsSmul_mul, ← map_mul, mul_comm]
  change (InvertibleSheaf.pullbackComp p₁ (σ_glob g⁻¹).asIso.hom).inv.app ω_glob ≫
      (InvertibleSheaf.pullback p₁).map (linωInvHom (trueCoverGluedHodgeLin P p 𝔫) g) ≫
      (fiberTriv₁ ω_glob (fam_trueSetup P p 𝔫 c₁) (q_glob_trueSetup P p 𝔫 c₁) (eω_glob_trueSetup P p 𝔫 c₁) τ₁).hom = _
  rw [htriv1, htriv2]
  simp only [Category.assoc]
  rw [← Category.assoc ((InvertibleSheaf.pullback p₁).map _),
    eqToHom_pullback_map_ge h1, Category.assoc (eqToHom _),
    ← Category.assoc ((InvertibleSheaf.pullbackComp p₁ _).inv.app ω_glob),
    eqToHom_pullbackComp_fst h1, Category.assoc (eqToHom _),
    reassoc_of% hpt_sh, reassoc_of% hlin0,
    orbitTriv₀_congr P p 𝔫 o hpt, Category.assoc (eqToHom _),
    reassoc_of% hcore]
  simp only [eqToHom_trans_assoc]
  have heq_map := eqToHom_pullback_map_ge hx_act (sheetGlueIso P p 𝔫 o q').hom
  have heq_pb := eqToHom_pullbackComp_fst hx_act (sheetIncl P p 𝔫 o q') ω_glob
  dsimp only [q', σ₀, h_orb, c₀, U] at heq_map heq_pb
  rw [← Category.assoc ((InvertibleSheaf.pullback (x₁ ≫ _)).map _),
    heq_map, Category.assoc (eqToHom _),
    ← Category.assoc ((InvertibleSheaf.pullbackComp (x₁ ≫ _) _).inv.app ω_glob),
    heq_pb]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rw [hsm_mul, hsm_mul, hsm_mul]
  refine congrArg (fun φ ↦ eqToHom _ ≫ (InvertibleSheaf.pullbackComp x₂ (sheetIncl P p 𝔫 o q')).inv.app ω_glob ≫
    (InvertibleSheaf.pullback x₂).map (sheetGlueIso P p 𝔫 o q').hom ≫ (orbitTriv₀ U o τ₂').hom ≫ φ) ?_
  have hsc_eq : (automorphyFactor 1 (α₀ : GL (Fin 2) F) τ₂')⁻¹ *
        (automorphyFactor 1 (orbDiaMat U c₀ h_orb) τ₁' * (C₀ * automorphyFactor 1 (classCrossMat P p 𝔫 c₁)⁻¹ τ₁)) =
      C₀ * automorphyFactor 1 (classCrossMat P p 𝔫 c₂)⁻¹ τ₂ * s_target := by
    calc (automorphyFactor 1 (α₀ : GL (Fin 2) F) τ₂')⁻¹ *
          (automorphyFactor 1 (orbDiaMat U c₀ h_orb) τ₁' * (C₀ * automorphyFactor 1 (classCrossMat P p 𝔫 c₁)⁻¹ τ₁))
        = C₀ * (automorphyFactor 1 (classCrossMat P p 𝔫 c₁)⁻¹ τ₁ *
            automorphyFactor 1 (orbDiaMat U c₀ h_orb) τ₁' *
            (automorphyFactor 1 (α₀ : GL (Fin 2) F) τ₂')⁻¹) := by ring
      _ = C₀ * (automorphyFactor 1 (classCrossMat P p 𝔫 c₂)⁻¹ τ₂ * s_target) := by rw [hs]
      _ = _ := by ring
  refine congrArg (fun z ↦ (ObjectProperty.homMk
    ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ z)) :
      𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))) ?_
  dsimp only [c₀, C₀] at hsc_eq ⊢
  rw [← hsc_eq]

end GroupAndSheetHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
