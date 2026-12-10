module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.ComplexMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.SheetLinEval
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.CrossAutomorphy
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# `Gamma P 𝔫 c` Equivariance (`GlobalEval/GammaEquiv`)

Proves `hgamma₁_glob_trueSetup`, establishing unconditional `Gamma P 𝔫 c` equivariance
(`hgamma₁_glob` of `GlobalComplexHodgeEvalData`) for `mkTrueSetup P p 𝔫` and all primes `p`
(including `p = 2`).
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

section GammaEquivariance

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)

/-- Unconditional `Gamma P 𝔫 c` equivariance (`hgamma₁_glob` of `GlobalComplexHodgeEvalData`)
for `mkTrueSetup P p 𝔫`, valid for all primes `p` (incl. `p = 2`). -/
theorem hgamma₁_glob_trueSetup (c : NarrowClassGroup F) (γ : GL (Fin 2) F) (hγ : γ ∈ Gamma P 𝔫 c)
    (τ : HilbertHalfSpace F) :
    ∃ (h : (trueGlobalCoverμ (mkTrueSetup P p 𝔫).G 𝔫).H₁)
      (hη : ((fam_trueSetup P p 𝔫 c).D.η (γ • τ) ≫ (fam_trueSetup P p 𝔫 c).U.ι ≫
            q_glob_trueSetup P p 𝔫 c) ≫
          (restrictAction (yTrueActμ (mkTrueSetup P p 𝔫).G 𝔫)
            (isInvariant_yTrueAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫) h.1⁻¹).asIso.hom =
        (fam_trueSetup P p 𝔫 c).D.η τ ≫ (fam_trueSetup P p 𝔫 c).U.ι ≫ q_glob_trueSetup P p 𝔫 c),
      (InvertibleSheaf.pullbackComp ((fam_trueSetup P p 𝔫 c).D.η (γ • τ) ≫
            (fam_trueSetup P p 𝔫 c).U.ι ≫ q_glob_trueSetup P p 𝔫 c)
          (restrictAction (yTrueActμ (mkTrueSetup P p 𝔫).G 𝔫)
            (isInvariant_yTrueAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫) h.1⁻¹).asIso.hom).inv.app
          (trueCoverGluedHodgeSheaf P p 𝔫) ≫
        (InvertibleSheaf.pullback ((fam_trueSetup P p 𝔫 c).D.η (γ • τ) ≫
            (fam_trueSetup P p 𝔫 c).U.ι ≫ q_glob_trueSetup P p 𝔫 c)).map
          (linωInvHom (trueCoverGluedHodgeLin P p 𝔫) h.1) ≫
        (fiberTriv₁ (trueCoverGluedHodgeSheaf P p 𝔫) (fam_trueSetup P p 𝔫 c)
          (q_glob_trueSetup P p 𝔫 c) (eω_glob_trueSetup P p 𝔫 c) (γ • τ)).hom =
      eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj (trueCoverGluedHodgeSheaf P p 𝔫)) hη) ≫
        (fiberTriv₁ (trueCoverGluedHodgeSheaf P p 𝔫) (fam_trueSetup P p 𝔫 c)
          (q_glob_trueSetup P p 𝔫 c) (eω_glob_trueSetup P p 𝔫 c) τ).hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
          (toSpecℂ ⊤ (automorphyFactor 1 γ τ)⁻¹)) := by
  let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let q := orbitQOfClass 𝔫 c
  let c₀ := orbitBaseClass 𝔫 o; let γ_c := classCrossMat P p 𝔫 c
  let r_q := orbitRep P 𝔫 c₀ q; let g_d1 := orbDiaSub U c₀ 1
  obtain ⟨lam, -, hγ_c_eq⟩ := classCrossMat_totPos_decomp P p 𝔫 c
  have hγ_plus : γ ∈ GL2Plus F := hγ.1
  have hγ_c_plus : γ_c ∈ GL2Plus F := classCrossMat_mem_GL2Plus P p 𝔫 c
  have hγ₀_Gamma : r_q⁻¹ * γ * r_q ∈ Gamma P 𝔫 c₀ := by
    dsimp only [r_q]
    rw [← orbitRep_conj_mem_Gamma_iff P 𝔫 c₀ q, orbitClass_orbitIdx_orbitQ 𝔫 c]
    convert hγ using 1; group
  let γ₀ : diamondOrbitSubgroup P 𝔫 c₀ := ⟨r_q⁻¹ * γ * r_q, Gamma_le_diamondOrbitSubgroup P 𝔫 c₀ hγ₀_Gamma⟩
  let γ₀' : diamondOrbitSubgroup P 𝔫 c₀ := g_d1⁻¹ * γ₀ * g_d1
  have hγ₀'_mat : (γ₀' : GL (Fin 2) F) = γ_c⁻¹ * γ * γ_c := by
    have h1 : γ_c = Matrix.GeneralLinearGroup.scalar (Fin 2) lam * (r_q * (g_d1 : GL (Fin 2) F)) := by
      dsimp only [γ_c, r_q, g_d1]
      change classCrossMat P p 𝔫 c = _ * (_ * orbDiaMat U c₀ 1)
      simpa only [o, q, c₀, mul_assoc] using hγ_c_eq
    have hinv : γ_c⁻¹ = (g_d1 : GL (Fin 2) F)⁻¹ * r_q⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) lam)⁻¹ := by
      rw [h1, mul_inv_rev, mul_inv_rev, mul_assoc]
    change (g_d1 : GL (Fin 2) F)⁻¹ * (r_q⁻¹ * γ * r_q) * (g_d1 : GL (Fin 2) F) = _
    rw [hinv, h1]
    have hcomm : (Matrix.GeneralLinearGroup.scalar (Fin 2) lam)⁻¹ * γ =
        γ * (Matrix.GeneralLinearGroup.scalar (Fin 2) lam)⁻¹ := by
      rw [← map_inv]; exact gl2_scalar_comm lam⁻¹ γ
    calc (g_d1 : GL (Fin 2) F)⁻¹ * (r_q⁻¹ * γ * r_q) * (g_d1 : GL (Fin 2) F)
        = (g_d1 : GL (Fin 2) F)⁻¹ * r_q⁻¹ *
            ((γ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) lam)⁻¹ *
              Matrix.GeneralLinearGroup.scalar (Fin 2) lam)) * r_q) * (g_d1 : GL (Fin 2) F) := by
            simp only [inv_mul_cancel, mul_one, mul_assoc]
      _ = _ := by rw [← mul_assoc γ, ← hcomm]; simp only [mul_assoc]
  have hγ₀_ker : diamondOrbitProj P 𝔫 c₀ γ₀ = 1 :=
    (mem_ker_diamondOrbitProj_iff P 𝔫 c₀ γ₀).mpr ⟨1, one_mem _, r_q⁻¹ * γ * r_q, hγ₀_Gamma, (one_mul _).symm⟩
  have hγ₀'_ker : diamondOrbitProj P 𝔫 c₀ γ₀' = 1 := by
    simp only [γ₀', map_mul, map_inv, hγ₀_ker, mul_one, inv_mul_cancel]
  let h₀ : OrbitG0 U.G 𝔫 c₀ := QuotientGroup.mk (s := orbitCore U.G 𝔫 c₀) γ₀'
  have hh₀_proj : orbitG0Proj U.G 𝔫 c₀ h₀ = 1 := hγ₀'_ker
  have hcoc : orbitG0Proj U.G 𝔫 c₀ ((orbitCosetAlignElem U.G 𝔫 o ((1 : NarrowRayClassGroup 𝔫) • q))⁻¹ *
        h₀⁻¹ * orbitCosetAlignElem U.G 𝔫 o q) = schreierCocycle (diamondStab 𝔫) 1 q := by
    rw [one_smul, map_mul, map_mul, map_inv, map_inv, hh₀_proj, inv_one, mul_one, inv_mul_cancel,
      schreierCocycle_one]
  obtain ⟨g, hg_dia, hq', hg_el⟩ := exists_trueCoverGroup_eq_yTrueActElem_general P p 𝔫 o q 1 h₀⁻¹ hcoc
  rw [one_smul] at hq'
  have hg_H1 : g ∈ (trueGlobalCoverμ U.G 𝔫).H₁ := by
    let g' : (trueGlobalCoverμ U.G 𝔫).G := g
    have hq1 : (QuotientGroup.mk g' : (trueGlobalCoverμ U.G 𝔫).G ⧸ (trueGlobalCoverμ U.G 𝔫).H₁) = 1 :=
      (trueGlobalCoverμ U.G 𝔫).eDia.injective (hg_dia.trans (map_one _).symm)
    have hmem : (1 : (trueGlobalCoverμ U.G 𝔫).G)⁻¹ * g' ∈ (trueGlobalCoverμ U.G 𝔫).H₁ :=
      QuotientGroup.eq.mp (hq1.symm : QuotientGroup.mk (1 : (trueGlobalCoverμ U.G 𝔫).G) = QuotientGroup.mk g')
    rw [inv_one, one_mul] at hmem
    exact hmem
  have h_orb_eq : (yTrueActElem U.G 𝔫 g⁻¹ o q)⁻¹ = h₀ := by rw [hg_el, inv_inv]
  let α₀ : diamondOrbitSubgroup P 𝔫 c₀ := orbDiaSub U c₀ h₀ * γ₀'
  have hα₀ : α₀ ∈ orbitCore U.G 𝔫 c₀ := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, orbDiaSub_mk U c₀ h₀]; exact inv_mul_cancel h₀
  have horb_mat : orbDiaMat U c₀ h₀ = (α₀ : GL (Fin 2) F) * (γ_c⁻¹ * γ⁻¹ * γ_c) := by
    have h1 : (orbDiaSub U c₀ h₀ : GL (Fin 2) F) = (α₀ : GL (Fin 2) F) * (γ₀' : GL (Fin 2) F)⁻¹ := by
      change _ = ((orbDiaSub U c₀ h₀ : GL (Fin 2) F) * (γ₀' : GL (Fin 2) F)) * (γ₀' : GL (Fin 2) F)⁻¹
      rw [mul_inv_cancel_right]
    have h2 : (γ₀' : GL (Fin 2) F)⁻¹ = γ_c⁻¹ * γ⁻¹ * γ_c := by
      rw [hγ₀'_mat, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
    exact h1.trans (by rw [h2])
  have hpt : orbDiaMat U c₀ (yTrueActElem U.G 𝔫 g⁻¹ o q)⁻¹ • (γ_c⁻¹ • (γ • τ)) =
      (α₀ : GL (Fin 2) F) • (γ_c⁻¹ • τ) := by
    rw [h_orb_eq, horb_mat, gl2_mul_smul]
    congr 1
    rw [← gl2_mul_smul, ← gl2_mul_smul]
    congr 1
    group
  have hs : automorphyFactor 1 γ_c⁻¹ (γ • τ) *
        automorphyFactor 1 (orbDiaMat U c₀ (yTrueActElem U.G 𝔫 g⁻¹ o q)⁻¹) (γ_c⁻¹ • (γ • τ)) *
        (automorphyFactor 1 (α₀ : GL (Fin 2) F) (γ_c⁻¹ • τ))⁻¹ =
      automorphyFactor 1 γ_c⁻¹ τ * (automorphyFactor 1 γ τ)⁻¹ := by
    have hconj_plus : γ_c⁻¹ * γ⁻¹ * γ_c ∈ GL2Plus F :=
      mul_mem (mul_mem (inv_mem hγ_c_plus) (inv_mem hγ_plus)) hγ_c_plus
    have hα₀_plus : (α₀ : GL (Fin 2) F) ∈ GL2Plus F := α₀.2.1
    have hsm : (γ_c⁻¹ * γ⁻¹ * γ_c) • (γ_c⁻¹ • (γ • τ)) = γ_c⁻¹ • τ := by
      rw [← gl2_mul_smul, ← gl2_mul_smul, show γ_c⁻¹ * γ⁻¹ * γ_c * γ_c⁻¹ * γ = γ_c⁻¹ by group]
    rw [h_orb_eq, horb_mat, automorphyFactor_one_mul hα₀_plus hconj_plus, hsm]
    have hne := automorphyFactor_one_ne_zero hα₀_plus (γ_c⁻¹ • τ)
    calc automorphyFactor 1 γ_c⁻¹ (γ • τ) *
          (automorphyFactor 1 (α₀ : GL (Fin 2) F) (γ_c⁻¹ • τ) *
            automorphyFactor 1 (γ_c⁻¹ * γ⁻¹ * γ_c) (γ_c⁻¹ • (γ • τ))) *
          (automorphyFactor 1 (α₀ : GL (Fin 2) F) (γ_c⁻¹ • τ))⁻¹
        = (automorphyFactor 1 (γ_c⁻¹ * γ⁻¹ * γ_c) (γ_c⁻¹ • (γ • τ)) *
            automorphyFactor 1 γ_c⁻¹ (γ • τ)) *
          (automorphyFactor 1 (α₀ : GL (Fin 2) F) (γ_c⁻¹ • τ) *
            (automorphyFactor 1 (α₀ : GL (Fin 2) F) (γ_c⁻¹ • τ))⁻¹) := by ring
      _ = automorphyFactor 1 ((γ_c⁻¹ * γ⁻¹ * γ_c) * γ_c⁻¹) (γ • τ) := by
            rw [mul_inv_cancel₀ hne, mul_one, ← automorphyFactor_one_mul hconj_plus (inv_mem hγ_c_plus)]
      _ = automorphyFactor 1 (γ_c⁻¹ * γ⁻¹) (γ • τ) := by
            rw [show (γ_c⁻¹ * γ⁻¹ * γ_c) * γ_c⁻¹ = γ_c⁻¹ * γ⁻¹ by group]
      _ = automorphyFactor 1 γ_c⁻¹ (γ⁻¹ • (γ • τ)) * automorphyFactor 1 γ⁻¹ (γ • τ) :=
            automorphyFactor_one_mul (inv_mem hγ_c_plus) (inv_mem hγ_plus) (γ • τ)
      _ = automorphyFactor 1 γ_c⁻¹ τ * (automorphyFactor 1 γ τ)⁻¹ := by
            rw [← gl2_mul_smul, inv_mul_cancel, one_smul, automorphyFactor_one_inv_apply hγ_plus τ]
  obtain ⟨hη, hfib⟩ := eval_trueCoverLin_on_sheet P p 𝔫 c c rfl (γ • τ) τ g hq' α₀ hα₀ hpt
    (automorphyFactor 1 γ τ)⁻¹ hs
  exact ⟨⟨g, hg_H1⟩, hη, hfib⟩

end GammaEquivariance

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
