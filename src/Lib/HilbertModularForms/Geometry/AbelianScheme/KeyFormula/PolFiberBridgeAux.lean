module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.AffineGluing
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeEv
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeH1
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeHodge
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeHodgeMap
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgePairing
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieInjective
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.OpenImmersionCech
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeHodgeRes
import Mathlib.Tactic.Lemma

/-!
# Auxiliary Affine Polarization–Hodge Compatibility Lemmas

Packages `affinePolLieEquiv`, its affine-open restriction compatibility `affinePolLieEquiv_res`,
and pairing compatibility `affineLieAlgResEquiv_pair`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline Lib.HilbertModularForms.Geometry.Engine
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- Affine-open `Γ(S, U)`-linear isomorphism `H¹(A_U, 𝒪) ≃ₗ Lie(A_U)` inverting `polLieChern`. -/
def affinePolLieEquiv {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (A : AbelianScheme S) {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme) (hpol : PolFiberInjective A M) (U : S.affineOpens) :
    let R := Γ(S, U.1)
    let A_U := A.baseChange U.2.fromSpec
    let _ : A_U.toScheme.Over (Spec (.of R)) := ⟨A_U.toOver.hom⟩
    let _ : Module R (Cohomology (SheafOfModules.unit A_U.toScheme.ringCatSheaf) 1) :=
      cohomologyBaseModule R A_U.toScheme _ 1
    Cohomology (SheafOfModules.unit A_U.toScheme.ringCatSheaf) 1 ≃ₗ[R]
      lieAlg R A_U :=
  let R := Γ(S, U.1)
  let A_U := A.baseChange U.2.fromSpec
  let M_U := (InvertibleSheaf.pullback (pullback.fst A.toOver.hom U.2.fromSpec)).obj M
  let _ : A_U.toScheme.Over (Spec (.of R)) := ⟨A_U.toOver.hom⟩
  (LinearEquiv.ofBijective (polLieChern R A_U M_U)
    (polLieChern_bijective_affine (g := g) A M hpol U)).symm

private lemma affineH1Equiv_res_pullback {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (A : AbelianScheme S) {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    {Ua Va : S.affineOpens} (hVU : Va.1 ≤ Ua.1)
    (s : Γ((firstDirectImageUnit A g).obj, Ua.1)) :
    have _ : IsOpenImmersion (affineBaseChangeLift A hVU) :=
      isOpenImmersion_affineBaseChangeLift A hVU
    affineH1Equiv A Va ((firstDirectImageUnit A g).obj.presheaf.map (homOfLE hVU).op s) =
      cohomologyMap (Scheme.Modules.pullbackObjUnitIso (affineBaseChangeLift A hVU)).hom 1
        ((affineBaseChangeLift A hVU).cohomologyPullback
          (SheafOfModules.unit (A.baseChange Ua.2.fromSpec).toScheme.ringCatSheaf) 1
          (affineH1Equiv A Ua s)) := by
  intro _
  let q_VU := affineBaseChangeLift A hVU
  let _ : (A.baseChange Ua.2.fromSpec).toScheme.Over (Spec (.of Γ(S, Ua.1))) :=
    ⟨(A.baseChange Ua.2.fromSpec).toOver.hom⟩
  let _ : (A.baseChange Va.2.fromSpec).toScheme.Over (Spec (.of Γ(S, Ua.1))) :=
    ⟨(A.baseChange Va.2.fromSpec).toOver.hom ≫ Spec.map (S.presheaf.map (homOfLE hVU).op)⟩
  let _ : q_VU.IsOver (Spec (.of Γ(S, Ua.1))) := ⟨affineBaseChangeLift_snd A hVU⟩
  let _ : CompactSpace (A.baseChange Ua.2.fromSpec).toScheme :=
    QuasiCompact.compactSpace_of_compactSpace (A.baseChange Ua.2.fromSpec).toOver.hom
  let _ : CompactSpace (A.baseChange Va.2.fromSpec).toScheme :=
    QuasiCompact.compactSpace_of_compactSpace (A.baseChange Va.2.fromSpec).toOver.hom
  let _ : IsAffineHom q_VU := isAffineHom_affineBaseChangeLift A hVU
  let _ : IsSeparated ((A.baseChange Ua.2.fromSpec).toScheme ↘ Spec (.of Γ(S, Ua.1))) :=
    inferInstanceAs (IsSeparated (A.baseChange Ua.2.fromSpec).toOver.hom)
  let _ : IsSeparated ((A.baseChange Va.2.fromSpec).toScheme ↘ Spec (.of Γ(S, Ua.1))) := by
    change IsSeparated ((A.baseChange Va.2.fromSpec).toOver.hom ≫
      Spec.map (S.presheaf.map (homOfLE hVU).op))
    infer_instance
  exact (affineH1Equiv_res A hVU s).trans
    (openImmersion_cohomologyPullback_eq_exposedCechPullbackHom Γ(S, Ua.1) q_VU 1 _).symm

private lemma polLieChern_affine_res_pullback {S : Scheme.{0}} (A : AbelianScheme S) {g : ℕ}
    [SmoothOfRelativeDimension g A.toOver.hom] (M : InvertibleSheaf A.toScheme)
    {Ua Va : S.affineOpens} (hVU : Va.1 ≤ Ua.1)
    (v : lieAlg Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec)) :
    let R := Γ(S, Ua.1)
    let R' := Γ(S, Va.1)
    let _ : Algebra R R' := (S.presheaf.map (homOfLE hVU).op).hom.toAlgebra
    let A_U := A.baseChange Ua.2.fromSpec
    let A_V := A.baseChange Va.2.fromSpec
    let q_VU := affineBaseChangeLift A hVU
    let M_U := (InvertibleSheaf.pullback (pullback.fst A.toOver.hom Ua.2.fromSpec)).obj M
    let M_V := (InvertibleSheaf.pullback (pullback.fst A.toOver.hom Va.2.fromSpec)).obj M
    let _ : A_U.toScheme.Over (Spec (.of R)) := ⟨A_U.toOver.hom⟩
    let _ : A_V.toScheme.Over (Spec (.of R')) := ⟨A_V.toOver.hom⟩
    have _ : IsOpenImmersion q_VU := isOpenImmersion_affineBaseChangeLift A hVU
    cohomologyMap (Scheme.Modules.pullbackObjUnitIso q_VU).hom 1
        (q_VU.cohomologyPullback (SheafOfModules.unit A_U.toScheme.ringCatSheaf) 1
          (polLieChern R A_U M_U v)) =
      polLieChern R' A_V M_V (affineLieAlgResEquiv A hVU g ((1 : R') ⊗ₜ[R] v)) := by
  intro R R' _ A_U A_V q_VU M_U M_V _ _ _
  let _ : A_V.toScheme.Over (Spec (.of R)) := ⟨A_V.toOver.hom ≫ affineRestrictSpec Ua Va hVU⟩
  let _ : q_VU.IsOver (Spec (.of R)) := ⟨affineBaseChangeLift_snd A hVU⟩
  let _ : CompactSpace A_U.toScheme := QuasiCompact.compactSpace_of_compactSpace A_U.toOver.hom
  let _ : CompactSpace A_V.toScheme := QuasiCompact.compactSpace_of_compactSpace A_V.toOver.hom
  let _ : IsAffineHom q_VU := isAffineHom_affineBaseChangeLift A hVU
  let _ : IsSeparated (A_U.toScheme ↘ Spec (.of R)) := inferInstanceAs (IsSeparated A_U.toOver.hom)
  let _ : IsSeparated (A_V.toScheme ↘ Spec (.of R)) := by
    change IsSeparated (A_V.toOver.hom ≫ affineRestrictSpec Ua Va hVU); infer_instance
  let _ : IsSeparated (A_V.toScheme ↘ Spec (.of R')) := inferInstanceAs (IsSeparated A_V.toOver.hom)
  exact (openImmersion_cohomologyPullback_eq_exposedCechPullbackHom R q_VU 1 _).trans
    (polLieChern_affine_res (g := g) A hVU M v)

/-- Restriction compatibility of `affinePolLieEquiv ∘ affineH1Equiv` along `Va ≤ Ua`. -/
lemma affinePolLieEquiv_res {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (A : AbelianScheme S) {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme) (hpol : PolFiberInjective A M)
    {Ua Va : S.affineOpens} (hVU : Va.1 ≤ Ua.1)
    (s : Γ((firstDirectImageUnit A g).obj, Ua.1)) :
    let _ : Algebra Γ(S, Ua.1) Γ(S, Va.1) := (S.presheaf.map (homOfLE hVU).op).hom.toAlgebra
    affinePolLieEquiv (g := g) A M hpol Va
        (affineH1Equiv A Va
          ((firstDirectImageUnit A g).obj.presheaf.map (homOfLE hVU).op s)) =
      affineLieAlgResEquiv A hVU g
        ((1 : Γ(S, Va.1)) ⊗ₜ[Γ(S, Ua.1)]
          affinePolLieEquiv (g := g) A M hpol Ua (affineH1Equiv A Ua s)) := by
  intro _
  let v := affinePolLieEquiv (g := g) A M hpol Ua (affineH1Equiv A Ua s)
  have hv_chern : affineH1Equiv A Ua s =
      polLieChern Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec)
        ((InvertibleSheaf.pullback (pullback.fst A.toOver.hom Ua.2.fromSpec)).obj M) v := by
    dsimp only [v, affinePolLieEquiv]
    exact ((LinearEquiv.ofBijective _
      (polLieChern_bijective_affine (g := g) A M hpol Ua)).apply_symm_apply _).symm
  have _ : IsOpenImmersion (affineBaseChangeLift A hVU) :=
    isOpenImmersion_affineBaseChangeLift A hVU
  have hcomb : affineH1Equiv A Va
        ((firstDirectImageUnit A g).obj.presheaf.map (homOfLE hVU).op s) =
      polLieChern Γ(S, Va.1) (A.baseChange Va.2.fromSpec)
        ((InvertibleSheaf.pullback (pullback.fst A.toOver.hom Va.2.fromSpec)).obj M)
        (affineLieAlgResEquiv A hVU g ((1 : Γ(S, Va.1)) ⊗ₜ[Γ(S, Ua.1)] v)) :=
    (affineH1Equiv_res_pullback A (g := g) hVU s).trans
      ((congrArg (fun x ↦ cohomologyMap (Scheme.Modules.pullbackObjUnitIso
          (affineBaseChangeLift A hVU)).hom 1
        ((affineBaseChangeLift A hVU).cohomologyPullback _ 1 x)) hv_chern).trans
        (polLieChern_affine_res_pullback A (g := g) M hVU v))
  refine (congrArg (affinePolLieEquiv (g := g) A M hpol Va) hcomb).trans ?_
  dsimp only [affinePolLieEquiv]
  exact (LinearEquiv.ofBijective _
    (polLieChern_bijective_affine (g := g) A M hpol Va)).symm_apply_apply _

/-- Pairing compatibility between `affineLieAlgResEquiv` and `affineHodgeOmegaResEquiv`. -/
lemma affineLieAlgResEquiv_pair {S : Scheme.{0}} (A : AbelianScheme S) {g : ℕ}
    [SmoothOfRelativeDimension g A.toOver.hom] {Ua Va : S.affineOpens} (hVU : Va.1 ≤ Ua.1)
    (v : lieAlg Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec))
    (ω : abelianHodgeOmega Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec)) :
    let _ : Algebra Γ(S, Ua.1) Γ(S, Va.1) := (S.presheaf.map (homOfLE hVU).op).hom.toAlgebra
    (affineLieAlgResEquiv A hVU g ((1 : Γ(S, Va.1)) ⊗ₜ[Γ(S, Ua.1)] v))
        (affineHodgeOmegaResEquiv A hVU ((1 : Γ(S, Va.1)) ⊗ₜ[Γ(S, Ua.1)] ω)) =
      algebraMap Γ(S, Ua.1) Γ(S, Va.1) (v ω) := by
  intro _
  have _ : SmoothOfRelativeDimension g (A.baseChange Ua.2.fromSpec).toOver.hom :=
    smooth_baseChange A g Ua.2.fromSpec
  have ⟨hFinU, hProjU, _⟩ :=
    finite_projective_abelianHodgeOmega Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec) g
  dsimp only [affineLieAlgResEquiv, LinearEquiv.trans_apply]
  rw [LinearEquiv.dualMap_apply]
  erw [LinearEquiv.symm_apply_apply]
  have hd := @dualBaseChangeEquiv_tmul_tmul Γ(S, Ua.1) Γ(S, Va.1) _ _ _
    (abelianHodgeOmega Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec)) _ _ hFinU hProjU
    (1 : Γ(S, Va.1)) (1 : Γ(S, Va.1)) v ω
  have hfin : ∀ (F₁ F₂ : Module.Finite Γ(S, Ua.1)
          (abelianHodgeOmega Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec)))
        (P₁ P₂ : Module.Projective Γ(S, Ua.1)
          (abelianHodgeOmega Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec))),
        (@dualBaseChangeEquiv Γ(S, Ua.1) Γ(S, Va.1) _ _ _
            (abelianHodgeOmega Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec)) _ _ F₁ P₁
          ((1 : Γ(S, Va.1)) ⊗ₜ[Γ(S, Ua.1)] v)) =
        (@dualBaseChangeEquiv Γ(S, Ua.1) Γ(S, Va.1) _ _ _
            (abelianHodgeOmega Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec)) _ _ F₂ P₂
          ((1 : Γ(S, Va.1)) ⊗ₜ[Γ(S, Ua.1)] v)) := by
    intro F₁ F₂ P₁ P₂; cases Subsingleton.elim F₁ F₂; cases Subsingleton.elim P₁ P₂; rfl
  rw [hfin _ hFinU _ hProjU, hd, one_mul, one_mul]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
