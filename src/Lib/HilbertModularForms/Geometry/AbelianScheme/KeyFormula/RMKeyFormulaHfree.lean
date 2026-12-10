module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaHcovAux
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaHfreeAux
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaHfreeCohAux
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaInstDefs
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GlobalBasis
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaBase
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaSpan

/-!
# RM Key Formula `hfree`: Global Basis Trivialization of `π_* M`

Proves `rm_hfree`: `FiniteLocallyFreeSheaf.free U_K (Fin d) ≅ pushforwardTensorPow h2 A M hpar hproj Nat.one_pos`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory NumberField
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  New New.LineBundle New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] [TauCeti.Ring.IsUniversallyJapanese O]
  {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}

/-- **`rm_hfree`**: `pushforwardTensorPow` at `m = 1` of `(rmAbelianSchemeOver X f, rmThetaSheafOver X f)`
is isomorphic to the free sheaf of rank `d = rmThetaSectionCount P he hn r`. -/
theorem rm_hfree (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug)
    (hιO : Function.Injective ιO)
    [IsLocallyNoetherian (augMinCompactOpenGenFiber X C_aug)]
    [IsReduced (augMinCompactOpenGenFiber X C_aug)]
    (h2 : IsUnit (2 : Γ(augMinCompactOpenGenFiber X C_aug, ⊤)))
    [SmoothOfRelativeDimension (Module.finrank ℚ F)
      (rmAbelianSchemeOver X (rmGenFiberToAbelian X C_aug hA3)).toOver.hom]
    (hpar : @LineBundleClass.ParallelogramLaw _
      (rmAbelianSchemeOver X (rmGenFiberToAbelian X C_aug hA3)).toOver
      (rmAbelianSchemeOver X (rmGenFiberToAbelian X C_aug hA3)).grpObj
      (LineBundleClass.mk (rmThetaSheafOver X (rmGenFiberToAbelian X C_aug hA3))))
    (hproj : RelProjEmbedding (rmAbelianSchemeOver X (rmGenFiberToAbelian X C_aug hA3))
      (rmThetaSheafOver X (rmGenFiberToAbelian X C_aug hA3))) :
    Nonempty (FiniteLocallyFreeSheaf.free (augMinCompactOpenGenFiber X C_aug)
        (Fin (rmThetaSectionCount P he hn r)) ≅
      pushforwardTensorPow h2 (rmAbelianSchemeOver X (rmGenFiberToAbelian X C_aug hA3))
        (rmThetaSheafOver X (rmGenFiberToAbelian X C_aug hA3)) hpar hproj Nat.one_pos) := by
  let U_K := augMinCompactOpenGenFiber X C_aug
  let f := rmGenFiberToAbelian X C_aug hA3
  let A' := rmAbelianSchemeOver X f
  let M' := rmThetaSheafOver X f
  have : IsIntegral U_K := isIntegral_augMinCompactOpenGenFiber hιO X C_aug
  refine pushforward_iso_free_of_fiber_linearIndependent h2 A' M' hpar hproj (rmThetaSections X f)
    (fun x ↦ ?_) (fun x ↦ ?_)
  · let ι_x : Spec (.of (U_K.residueField x)) ⟶ U_K := U_K.fromSpecResidueField x
    obtain ⟨k, _, _, j, hk_span⟩ := rm_exists_algClosed_hasSpanningCoords hT X (ι_x ≫ f)
    let g : Spec (.of k) ⟶ U_K := specMap j ≫ ι_x
    have hrk_eq : (pushforwardTensorPow h2 A' M' hpar hproj Nat.one_pos).rank
          (ι_x (IsLocalRing.closedPoint (U_K.residueField x))) =
        (pushforwardTensorPow h2 A' M' hpar hproj Nat.one_pos).rank
          (g (IsLocalRing.closedPoint k)) :=
      (pushforwardTensorPow h2 A' M' hpar hproj Nat.one_pos).rank.isLocallyConstant.apply_eq_of_isPreconnected
        isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _)
    rw [rank_pushforwardTensorPow_of_field h2 A' M' hpar hproj Nat.one_pos (U_K.residueField x) ι_x,
      rank_pushforwardTensorPow_of_field h2 A' M' hpar hproj Nat.one_pos k g] at hrk_eq
    let _ : (A'.baseChange ι_x).toScheme.Over (Spec (.of (U_K.residueField x))) :=
      ⟨(A'.baseChange ι_x).toOver.hom⟩
    let _ : (A'.baseChange g).toScheme.Over (Spec (.of k)) := ⟨(A'.baseChange g).toOver.hom⟩
    let p_x : (A'.baseChange ι_x).toScheme ⟶ A'.toScheme := pullback.fst A'.toOver.hom ι_x
    let p_g : (A'.baseChange g).toScheme ⟶ A'.toScheme := pullback.fst A'.toOver.hom g
    let eκ := Scheme.Modules.cohomologyBaseLinearEquivOfIso (U_K.residueField x)
      ((Scheme.Modules.pullback p_x).mapIso (ρ_ M'.obj)) 0
    let ek := Scheme.Modules.cohomologyBaseLinearEquivOfIso k
      ((Scheme.Modules.pullback p_g).mapIso (ρ_ M'.obj)) 0
    have hdim_k : Module.finrank k (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback p_g).obj M'.obj) 0) =
        rmThetaSectionCount P he hn r := by
      obtain ⟨Φ, hΦ⟩ := rm_fiber_cohomology_equiv X C_aug hA3 g
      have hli := rm_fiber_theta_coord_linearIndependent hT X (g ≫ f)
      have hsp := rm_fiber_theta_coord_span_eq_top hT X (g ≫ f) (by
        simpa [g, Category.assoc] using hk_span)
      let b := Module.Basis.mk hli (le_of_eq hsp.symm)
      rw [Φ.finrank_eq, Module.finrank_eq_card_basis b, Fintype.card_fin]
    exact eκ.symm.finrank_eq.trans (hrk_eq.trans (ek.finrank_eq.trans hdim_k))
  · let _ : (A'.baseChange ((augMinCompactOpenGenFiber X C_aug).fromSpecResidueField x)).toScheme.Over
        (Spec (.of ((augMinCompactOpenGenFiber X C_aug).residueField x))) :=
      ⟨(A'.baseChange ((augMinCompactOpenGenFiber X C_aug).fromSpecResidueField x)).toOver.hom⟩
    obtain ⟨Φ, hΦ⟩ := rm_fiber_cohomology_equiv
      (K := (augMinCompactOpenGenFiber X C_aug).residueField x)
      X C_aug hA3 ((augMinCompactOpenGenFiber X C_aug).fromSpecResidueField x)
    have hli := rm_fiber_theta_coord_linearIndependent
      (K := (augMinCompactOpenGenFiber X C_aug).residueField x)
      hT X ((augMinCompactOpenGenFiber X C_aug).fromSpecResidueField x ≫ f)
    have hli_eq : LinearIndependent ((augMinCompactOpenGenFiber X C_aug).residueField x)
        (fun j ↦ Φ ((Scheme.Modules.cohomologyZeroEquiv _).symm
          ((pullback.fst (rmAbelianSchemeOver X (rmGenFiberToAbelian X C_aug hA3)).toOver.hom
            ((augMinCompactOpenGenFiber X C_aug).fromSpecResidueField x)).pullbackSections
            (rmThetaSheafOver X (rmGenFiberToAbelian X C_aug hA3)).obj ⊤
            (rmThetaSections X (rmGenFiberToAbelian X C_aug hA3) j)))) := by
      rw [linearIndependent_iff'] at hli ⊢
      intro s g hg j hj
      exact hli s g ((Finset.sum_congr rfl fun k _ ↦ congrArg (g k • ·) (hΦ k).symm).trans hg) j hj
    exact LinearIndependent.of_comp Φ.toLinearMap hli_eq

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
