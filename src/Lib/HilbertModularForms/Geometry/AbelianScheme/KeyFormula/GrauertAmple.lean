module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GrauertAmpleAffine
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Spec
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Global Relative Ample Vanishing and Pushforward Local Freeness (Link 2)

Globalizes `grauert_ample_affine` from `Spec R` to an arbitrary reduced locally Noetherian scheme
`S` with `IsUnit (2 : Γ(S, ⊤))`. For an abelian scheme `A → S` and an invertible sheaf `M` with
`ParallelogramLaw` and `RelProjEmbedding`, for every `m ≥ 1`:
1. `isZero_higherDirectImage_tensorPow`: `R^q π_* (M^{⊗ m}) = 0` for all `q > 0`.
2. `isFiniteLocallyFree_pushforward_tensorPow`: `π_* (M^{⊗ m})` is a `FiniteLocallyFreeSheaf S`.
3. `rank_pushforwardTensorPow_of_field`: for any field `K` and `f : Spec K ⟶ S`, the rank of
   `π_* (M^{⊗ m})` at `f(pt)` equals `dim_K H⁰(A_K, M_K^{⊗ m})`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

lemma isQuasicoherent_invertibleSheaf {X : Scheme.{0}} (L : InvertibleSheaf X) :
    L.obj.IsQuasicoherent :=
  ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).property

/-- Pullback along an isomorphism of schemes reflects `IsZero`. -/
lemma isZero_of_isZero_pullback_of_isIso {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
    {F : Y.Modules} (h : IsZero ((Scheme.Modules.pullback f).obj F)) : IsZero F := by
  let e : ((Scheme.Modules.pullback (inv f)).obj ((Scheme.Modules.pullback f).obj F)) ≅ F :=
    (Scheme.Modules.pullbackComp (inv f) f).app F ≪≫
      eqToIso (by rw [IsIso.inv_hom_id]) ≪≫ (Scheme.Modules.pullbackId Y).app F
  exact ((Scheme.Modules.pullback (inv f)).map_isZero h).of_iso e.symm

/-- **Global Link 2 (Higher direct image vanishing, arbitrary characteristic)**:
on any reduced locally Noetherian scheme `S`, for `A → S` abelian and `M` with `ParallelogramLaw`
and `RelProjEmbedding`, `R^q π_* (M^{⊗ m}) = 0` for all `m ≥ 1, q > 0`. -/
theorem isZero_higherDirectImage_tensorPow_anyChar {S : Scheme.{0}} [IsLocallyNoetherian S]
    [IsReduced S] (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {m q : ℕ} (hm : 0 < m) (hq : 0 < q) :
    IsZero ((A.toOver.hom.higherDirectImage q).obj (TauCeti.tensorPow M m).obj) := by
  have : (TauCeti.tensorPow M m).obj.IsQuasicoherent :=
    isQuasicoherent_invertibleSheaf (TauCeti.tensorPow M m)
  rw [Scheme.Hom.isZero_higherDirectImage_iff_of_iSup_eq_top A.toOver.hom
    (fun U : S.affineOpens ↦ U.val) (iSup_affineOpens_eq_top S) (TauCeti.tensorPow M m).obj q]
  rintro ⟨U, hU⟩
  let R : Type := Γ(S, U)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : _root_.IsReduced R := IsReduced.component_reduced U
  have : IsAffine U.toScheme := hU
  let AU := A.baseChange hU.fromSpec
  let MU : InvertibleSheaf AU.toScheme :=
    (InvertibleSheaf.pullback (pullback.fst A.toOver.hom hU.fromSpec)).obj M
  have hparU : @LineBundleClass.ParallelogramLaw _ AU.toOver AU.grpObj (LineBundleClass.mk MU) := by
    rw [show LineBundleClass.mk MU =
        LineBundleClass.pullback (pullback.fst A.toOver.hom hU.fromSpec) (LineBundleClass.mk M) from
      (LineBundleClass.pullback_mk (pullback.fst A.toOver.hom hU.fromSpec) M).symm]
    exact parallelogramLaw_baseChange A hpar hU.fromSpec
  have hprojU : RelProjEmbedding AU MU := hproj.baseChange hU.fromSpec
  let _ : AU.toScheme.Over (Spec (.of R)) := ⟨AU.toOver.hom⟩
  have : QuasiCompact (AU.toScheme ↘ Spec (.of R)) := (inferInstance : QuasiCompact AU.toOver.hom)
  have : QuasiSeparated (AU.toScheme ↘ Spec (.of R)) :=
    (inferInstance : QuasiSeparated AU.toOver.hom)
  have hvanU : Subsingleton (Cohomology (TauCeti.tensorPow MU m).obj q) :=
    (grauert_ample_affine_anyChar AU MU hparU hprojU hm).1 q hq
  -- Transport `Subsingleton (Cohomology (MU^{⊗ m}) q)` to `IsZero (R^q π_{U,*} (MU^{⊗ m}))`.
  have : (TauCeti.tensorPow MU m).obj.IsQuasicoherent :=
    isQuasicoherent_invertibleSheaf (TauCeti.tensorPow MU m)
  have hzero_tilde : IsZero (tilde (ModuleCat.of (CommRingCat.of R)
      (Cohomology (TauCeti.tensorPow MU m).obj q))) :=
    (tilde.functor (.of R)).map_isZero (ModuleCat.isZero_iff_subsingleton.mpr hvanU)
  have hzero_AU : IsZero ((AU.toOver.hom.higherDirectImage q).obj (TauCeti.tensorPow MU m).obj) :=
    hzero_tilde.of_iso ((TauCeti.tensorPow MU m).obj.tildeCohomologyIsoHigherDirectImage R q).symm
  -- Compare `R^q (π ∣_ U)_* (Mm|_{π⁻¹ U})` with `R^q π_{U,*} (MU^{⊗ m})` via flat base change along
  -- the isomorphism `hU.isoSpec.inv : Spec R ⟶ U`.
  have hpb1 : IsPullback (A.toOver.hom ⁻¹ᵁ U).ι (A.toOver.hom ∣_ U) A.toOver.hom U.ι :=
    (isPullback_morphismRestrict A.toOver.hom U).flip
  have hfrom : hU.isoSpec.inv ≫ U.ι = hU.fromSpec := by simp [IsAffineOpen.fromSpec]
  have hpb_tot : IsPullback (pullback.fst A.toOver.hom hU.fromSpec) AU.toOver.hom
      A.toOver.hom (hU.isoSpec.inv ≫ U.ι) := by
    rw [hfrom]; exact IsPullback.of_hasPullback A.toOver.hom hU.fromSpec
  let g' : AU.toScheme ⟶ (A.toOver.hom ⁻¹ᵁ U).toScheme :=
    hpb1.lift (pullback.fst A.toOver.hom hU.fromSpec) (AU.toOver.hom ≫ hU.isoSpec.inv)
      (by rw [Category.assoc, hfrom]; exact pullback.condition)
  have hg'_fst : g' ≫ (A.toOver.hom ⁻¹ᵁ U).ι = pullback.fst A.toOver.hom hU.fromSpec :=
    hpb1.lift_fst _ _ _
  have hg'_snd : g' ≫ (A.toOver.hom ∣_ U) = AU.toOver.hom ≫ hU.isoSpec.inv :=
    hpb1.lift_snd _ _ _
  have hpb2 : IsPullback g' AU.toOver.hom (A.toOver.hom ∣_ U) hU.isoSpec.inv := by
    refine IsPullback.of_right (?_ : IsPullback (g' ≫ (A.toOver.hom ⁻¹ᵁ U).ι) AU.toOver.hom
      A.toOver.hom (hU.isoSpec.inv ≫ U.ι)) hg'_snd hpb1
    rw [hg'_fst]; exact hpb_tot
  have : ((TauCeti.tensorPow M m).obj.restrict (A.toOver.hom ⁻¹ᵁ U).ι).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent _).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback (A.toOver.hom ⁻¹ᵁ U).ι).app _).symm inferInstance
  have : IsIso ((higherDirectImageBaseChange hpb2.w q).app
      ((TauCeti.tensorPow M m).obj.restrict (A.toOver.hom ⁻¹ᵁ U).ι)) :=
    hpb2.isIso_higherDirectImageBaseChange_app q
      ((TauCeti.tensorPow M m).obj.restrict (A.toOver.hom ⁻¹ᵁ U).ι)
  obtain ⟨ePow⟩ := InvertibleSheaf.nonempty_pullback_tensorPow_iso
    (pullback.fst A.toOver.hom hU.fromSpec) M m
  let ePull : (Scheme.Modules.pullback g').obj
        ((TauCeti.tensorPow M m).obj.restrict (A.toOver.hom ⁻¹ᵁ U).ι) ≅
      (TauCeti.tensorPow MU m).obj :=
    (Scheme.Modules.pullback g').mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback (A.toOver.hom ⁻¹ᵁ U).ι).app
        (TauCeti.tensorPow M m).obj) ≪≫
      (Scheme.Modules.pullbackComp g' (A.toOver.hom ⁻¹ᵁ U).ι).app (TauCeti.tensorPow M m).obj ≪≫
      eqToIso (congrArg (fun φ ↦ (Scheme.Modules.pullback φ).obj (TauCeti.tensorPow M m).obj)
        hg'_fst) ≪≫ ePow
  have hzero_pb : IsZero ((Scheme.Modules.pullback hU.isoSpec.inv).obj
      (((A.toOver.hom ∣_ U).higherDirectImage q).obj
        ((TauCeti.tensorPow M m).obj.restrict (A.toOver.hom ⁻¹ᵁ U).ι))) :=
    hzero_AU.of_iso (asIso ((higherDirectImageBaseChange hpb2.w q).app _) ≪≫
      (AU.toOver.hom.higherDirectImage q).mapIso ePull)
  exact isZero_of_isZero_pullback_of_isIso hU.isoSpec.inv hzero_pb

/-- Backward-compatible wrapper for `isZero_higherDirectImage_tensorPow_anyChar`. -/
theorem isZero_higherDirectImage_tensorPow {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (_h2 : IsUnit (2 : Γ(S, ⊤))) (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {m q : ℕ} (hm : 0 < m) (hq : 0 < q) :
    IsZero ((A.toOver.hom.higherDirectImage q).obj (TauCeti.tensorPow M m).obj) :=
  isZero_higherDirectImage_tensorPow_anyChar A M hpar hproj hm hq

/-- **Global Link 2 (Local freeness of `π_* (M^{⊗ m})`, arbitrary characteristic)**:
on any reduced locally Noetherian scheme `S`, for `A → S` abelian and `M` with `ParallelogramLaw`
and `RelProjEmbedding`, `π_* (M^{⊗ m})` is finite locally free for every `m ≥ 1`. -/
theorem isFiniteLocallyFree_pushforward_tensorPow_anyChar {S : Scheme.{0}} [IsLocallyNoetherian S]
    [IsReduced S] (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {m : ℕ} (hm : 0 < m) :
    Scheme.Modules.isFiniteLocallyFree S
      ((Scheme.Modules.pushforward A.toOver.hom).obj (TauCeti.tensorPow M m).obj) := by
  have : (TauCeti.tensorPow M m).obj.IsQuasicoherent :=
    isQuasicoherent_invertibleSheaf (TauCeti.tensorPow M m)
  have : ((Scheme.Modules.pushforward A.toOver.hom).obj
      (TauCeti.tensorPow M m).obj).IsQuasicoherent := inferInstance
  rw [Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen]
  intro U hU
  rw [← Scheme.Modules.isFiniteLocallyFree_pullback_fromSpec_iff _ hU]
  let R : Type := Γ(S, U)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : _root_.IsReduced R := IsReduced.component_reduced U
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let AU := A.baseChange hU.fromSpec
  let MU : InvertibleSheaf AU.toScheme :=
    (InvertibleSheaf.pullback (pullback.fst A.toOver.hom hU.fromSpec)).obj M
  have hparU : @LineBundleClass.ParallelogramLaw _ AU.toOver AU.grpObj (LineBundleClass.mk MU) := by
    rw [show LineBundleClass.mk MU =
        LineBundleClass.pullback (pullback.fst A.toOver.hom hU.fromSpec) (LineBundleClass.mk M) from
      (LineBundleClass.pullback_mk (pullback.fst A.toOver.hom hU.fromSpec) M).symm]
    exact parallelogramLaw_baseChange A hpar hU.fromSpec
  have hprojU : RelProjEmbedding AU MU := hproj.baseChange hU.fromSpec
  let _ : AU.toScheme.Over (Spec (.of R)) := ⟨AU.toOver.hom⟩
  have : QuasiCompact (AU.toScheme ↘ Spec (.of R)) := (inferInstance : QuasiCompact AU.toOver.hom)
  have : QuasiSeparated (AU.toScheme ↘ Spec (.of R)) :=
    (inferInstance : QuasiSeparated AU.toOver.hom)
  obtain ⟨-, hfin0, hproj0, -, -⟩ := grauert_ample_affine_anyChar AU MU hparU hprojU hm
  have : (TauCeti.tensorPow MU m).obj.IsQuasicoherent :=
    isQuasicoherent_invertibleSheaf (TauCeti.tensorPow MU m)
  obtain ⟨ePow⟩ := InvertibleSheaf.nonempty_pullback_tensorPow_iso
    (pullback.fst A.toOver.hom hU.fromSpec) M m
  have : IsIso ((Scheme.Modules.pushforwardBaseChange
      (IsPullback.of_hasPullback A.toOver.hom hU.fromSpec).toCommSq).app
        (TauCeti.tensorPow M m).obj) :=
    Scheme.Modules.isIso_pushforwardBaseChange_app
      (IsPullback.of_hasPullback A.toOver.hom hU.fromSpec) (TauCeti.tensorPow M m).obj
  let e : tilde (ModuleCat.of (CommRingCat.of R) (Cohomology (TauCeti.tensorPow MU m).obj 0)) ≅
      (Scheme.Modules.pullback hU.fromSpec).obj
        ((Scheme.Modules.pushforward A.toOver.hom).obj (TauCeti.tensorPow M m).obj) :=
    (TauCeti.tensorPow MU m).obj.tildeCohomologyIsoHigherDirectImage R 0 ≪≫
      (AU.toOver.hom.higherDirectImageZeroIso).app (TauCeti.tensorPow MU m).obj ≪≫
      (Scheme.Modules.pushforward AU.toOver.hom).mapIso ePow.symm ≪≫
      (asIso ((Scheme.Modules.pushforwardBaseChange
        (IsPullback.of_hasPullback A.toOver.hom hU.fromSpec).toCommSq).app
          (TauCeti.tensorPow M m).obj)).symm
  exact (Scheme.Modules.isFiniteLocallyFree (Spec (.of R))).prop_of_iso e
    ((isFiniteLocallyFree_tilde_iff _).mpr ⟨hfin0, hproj0⟩)

/-- Backward-compatible wrapper for `isFiniteLocallyFree_pushforward_tensorPow_anyChar`. -/
theorem isFiniteLocallyFree_pushforward_tensorPow {S : Scheme.{0}} [IsLocallyNoetherian S]
    [IsReduced S] (_h2 : IsUnit (2 : Γ(S, ⊤))) (A : AbelianScheme S)
    (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {m : ℕ} (hm : 0 < m) :
    Scheme.Modules.isFiniteLocallyFree S
      ((Scheme.Modules.pushforward A.toOver.hom).obj (TauCeti.tensorPow M m).obj) :=
  isFiniteLocallyFree_pushforward_tensorPow_anyChar A M hpar hproj hm

/-- Packaged finite locally free pushforward `π_* (M^{⊗ m})` for `m ≥ 1` (arbitrary char). -/
def pushforwardTensorPow_anyChar {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {m : ℕ} (hm : 0 < m) : FiniteLocallyFreeSheaf S :=
  ⟨(Scheme.Modules.pushforward A.toOver.hom).obj (TauCeti.tensorPow M m).obj,
    isFiniteLocallyFree_pushforward_tensorPow_anyChar A M hpar hproj hm⟩

/-- Packaged finite locally free pushforward `π_* (M^{⊗ m})` for `m ≥ 1` (backward-compatible). -/
def pushforwardTensorPow {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (_h2 : IsUnit (2 : Γ(S, ⊤))) (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {m : ℕ} (hm : 0 < m) : FiniteLocallyFreeSheaf S :=
  pushforwardTensorPow_anyChar A M hpar hproj hm

/-- **Global Link 2 (Fiber rank of `π_* (M^{⊗ m})`, arbitrary characteristic)**:
for any field `K` and any `f : Spec K ⟶ S`, the rank of `π_* (M^{⊗ m})` at `f(pt)` equals
`dim_K H⁰(A_K, M_K^{⊗ m})`. -/
theorem rank_pushforwardTensorPow_of_field_anyChar {S : Scheme.{0}} [IsLocallyNoetherian S]
    [IsReduced S] (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {m : ℕ} (hm : 0 < m)
    (K : Type) [Field K] (f : Spec (.of K) ⟶ S) :
    letI : (A.baseChange f).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange f).toOver.hom⟩
    letI : Module K (Cohomology ((Scheme.Modules.pullback (pullback.fst A.toOver.hom f)).obj
        (TauCeti.tensorPow M m).obj) 0) :=
      cohomologyBaseModule K (A.baseChange f).toScheme _ 0
    (pushforwardTensorPow_anyChar A M hpar hproj hm).rank (f (IsLocalRing.closedPoint K)) =
      Module.finrank K (Cohomology ((Scheme.Modules.pullback (pullback.fst A.toOver.hom f)).obj
        (TauCeti.tensorPow M m).obj) 0) := by
  let _ : (A.baseChange f).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange f).toOver.hom⟩
  let pt : Spec (.of K) := IsLocalRing.closedPoint K
  let x : S := f pt
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  let R : Type := Γ(S, U)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : _root_.IsReduced R := IsReduced.component_reduced U
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hf_range : Set.range f ⊆ U := by
    rintro _ ⟨q, rfl⟩
    have hq : q = pt := Subsingleton.elim q pt
    exact hq ▸ hxU
  let fU : Spec (.of K) ⟶ Spec (.of R) :=
    IsOpenImmersion.lift hU.fromSpec f (by
      have hrange : Set.range hU.fromSpec = (U : Set S) := by
        rw [← hU.fromSpec.coe_opensRange, IsAffineOpen.opensRange_fromSpec]
      rwa [hrange])
  have hfU_comp : fU ≫ hU.fromSpec = f := IsOpenImmersion.lift_fac _ _ _
  let φ : CommRingCat.of R ⟶ CommRingCat.of K := Spec.preimage fU
  have hfU_eq : Spec.map φ = fU := Spec.map_preimage fU
  let _ : Algebra R K := φ.hom.toAlgebra
  have hφ_eq : Spec.map (CommRingCat.ofHom (algebraMap R K)) = fU := by
    change Spec.map φ = fU; exact hfU_eq
  let AU := A.baseChange hU.fromSpec
  let MU : InvertibleSheaf AU.toScheme :=
    (InvertibleSheaf.pullback (pullback.fst A.toOver.hom hU.fromSpec)).obj M
  have hparU : @LineBundleClass.ParallelogramLaw _ AU.toOver AU.grpObj (LineBundleClass.mk MU) := by
    rw [show LineBundleClass.mk MU =
        LineBundleClass.pullback (pullback.fst A.toOver.hom hU.fromSpec) (LineBundleClass.mk M) from
      (LineBundleClass.pullback_mk (pullback.fst A.toOver.hom hU.fromSpec) M).symm]
    exact parallelogramLaw_baseChange A hpar hU.fromSpec
  have hprojU : RelProjEmbedding AU MU := hproj.baseChange hU.fromSpec
  let _ : AU.toScheme.Over (Spec (.of R)) := ⟨AU.toOver.hom⟩
  have : QuasiCompact (AU.toScheme ↘ Spec (.of R)) := (inferInstance : QuasiCompact AU.toOver.hom)
  have : QuasiSeparated (AU.toScheme ↘ Spec (.of R)) :=
    (inferInstance : QuasiSeparated AU.toOver.hom)
  obtain ⟨-, hfin0, hproj0, hrank0, hbc⟩ := grauert_ample_affine_anyChar AU MU hparU hprojU hm
  have : (TauCeti.tensorPow M m).obj.IsQuasicoherent :=
    isQuasicoherent_invertibleSheaf (TauCeti.tensorPow M m)
  have : (TauCeti.tensorPow MU m).obj.IsQuasicoherent :=
    isQuasicoherent_invertibleSheaf (TauCeti.tensorPow MU m)
  obtain ⟨ePow⟩ := InvertibleSheaf.nonempty_pullback_tensorPow_iso
    (pullback.fst A.toOver.hom hU.fromSpec) M m
  have : IsIso ((Scheme.Modules.pushforwardBaseChange
      (IsPullback.of_hasPullback A.toOver.hom hU.fromSpec).toCommSq).app
        (TauCeti.tensorPow M m).obj) :=
    Scheme.Modules.isIso_pushforwardBaseChange_app
      (IsPullback.of_hasPullback A.toOver.hom hU.fromSpec) (TauCeti.tensorPow M m).obj
  let E := pushforwardTensorPow_anyChar A M hpar hproj hm
  let M0 : (finiteProjectiveModules (CommRingCat.of R)).FullSubcategory :=
    ⟨ModuleCat.of (CommRingCat.of R) (Cohomology (TauCeti.tensorPow MU m).obj 0),
      finiteProjectiveModules_iff.mpr ⟨hfin0, hproj0⟩⟩
  let eSh : ((FiniteLocallyFreeSheaf.finiteProjectiveEquiv (CommRingCat.of R)).functor.obj M0).obj ≅
      ((FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj E).obj :=
    (TauCeti.tensorPow MU m).obj.tildeCohomologyIsoHigherDirectImage R 0 ≪≫
      (AU.toOver.hom.higherDirectImageZeroIso).app (TauCeti.tensorPow MU m).obj ≪≫
      (Scheme.Modules.pushforward AU.toOver.hom).mapIso ePow.symm ≪≫
      (asIso ((Scheme.Modules.pushforwardBaseChange
        (IsPullback.of_hasPullback A.toOver.hom hU.fromSpec).toCommSq).app
          (TauCeti.tensorPow M m).obj)).symm ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec E).symm
  have hrank_x : E.rank x =
      Module.rankAtStalk (R := R) (Cohomology (TauCeti.tensorPow MU m).obj 0) (fU pt) := by
    have hx_eq : hU.fromSpec (fU pt) = x := by
      change (fU ≫ hU.fromSpec) pt = f pt
      rw [hfU_comp]
    rw [← hx_eq, ← FiniteLocallyFreeSheaf.rank_pullback_apply hU.fromSpec E (fU pt)]
    have h1 := DFunLike.congr_fun (FiniteLocallyFreeSheaf.rank_eq_of_iso eSh.symm) (fU pt)
    exact h1.trans (FiniteLocallyFreeSheaf.rank_finiteProjectiveEquiv_functor_obj_apply M0 (fU pt))
  have hrank_tens : Module.rankAtStalk (R := R) (Cohomology (TauCeti.tensorPow MU m).obj 0) (fU pt) =
      Module.finrank K (K ⊗[R] Cohomology (TauCeti.tensorPow MU m).obj 0) := by
    have hpt : pt.comap (algebraMap R K) = fU pt := by
      rw [← hφ_eq]; rfl
    rw [← hpt, ← Module.rankAtStalk_baseChange, Module.rankAtStalk_eq_finrank_of_free]
    rfl
  -- Identify `(A.baseChange f)` as a pullback of `AU` along `fK : Spec K ⟶ Spec R`.
  let fK := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have hpbU : IsPullback (pullback.fst A.toOver.hom hU.fromSpec) AU.toOver.hom
      A.toOver.hom hU.fromSpec := IsPullback.of_hasPullback A.toOver.hom hU.fromSpec
  have hfK_comp : fK ≫ hU.fromSpec = f := by dsimp [fK]; rw [hφ_eq, hfU_comp]
  let gK : (A.baseChange f).toScheme ⟶ AU.toScheme :=
    hpbU.lift (pullback.fst A.toOver.hom f) ((A.baseChange f).toOver.hom ≫ fK)
      (by rw [Category.assoc, hfK_comp]; exact pullback.condition)
  have hgK_fst : gK ≫ pullback.fst A.toOver.hom hU.fromSpec = pullback.fst A.toOver.hom f :=
    hpbU.lift_fst _ _ _
  have hgK_snd : gK ≫ AU.toOver.hom = (A.baseChange f).toOver.hom ≫ fK :=
    hpbU.lift_snd _ _ _
  have hpbK : IsPullback gK ((A.baseChange f).toScheme ↘ Spec (.of K)) AU.toOver.hom fK := by
    refine IsPullback.of_right (?_ : IsPullback (gK ≫ pullback.fst A.toOver.hom hU.fromSpec)
      ((A.baseChange f).toScheme ↘ Spec (.of K)) A.toOver.hom (fK ≫ hU.fromSpec)) hgK_snd hpbU
    rw [hgK_fst, hfK_comp]
    exact IsPullback.of_hasPullback A.toOver.hom f
  obtain ⟨eBC⟩ := hbc K hpbK
  let p1 : (A.baseChange f).toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom f
  let eMod : (Scheme.Modules.pullback gK).obj (TauCeti.tensorPow MU m).obj ≅
      (Scheme.Modules.pullback p1).obj (TauCeti.tensorPow M m).obj :=
    (Scheme.Modules.pullback gK).mapIso ePow.symm ≪≫
      (Scheme.Modules.pullbackComp gK (pullback.fst A.toOver.hom hU.fromSpec)).app
        (TauCeti.tensorPow M m).obj ≪≫
      eqToIso (congrArg (fun φ ↦ (Scheme.Modules.pullback φ).obj (TauCeti.tensorPow M m).obj)
        hgK_fst)
  let eCoh := cohomologyBaseLinearEquivOfIso K eMod 0
  exact hrank_x.trans (hrank_tens.trans (eBC.trans eCoh).finrank_eq)

/-- Backward-compatible wrapper for `rank_pushforwardTensorPow_of_field_anyChar`. -/
theorem rank_pushforwardTensorPow_of_field {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (_h2 : IsUnit (2 : Γ(S, ⊤))) (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {m : ℕ} (hm : 0 < m)
    (K : Type) [Field K] (f : Spec (.of K) ⟶ S) :
    letI : (A.baseChange f).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange f).toOver.hom⟩
    letI : Module K (Cohomology ((Scheme.Modules.pullback (pullback.fst A.toOver.hom f)).obj
        (TauCeti.tensorPow M m).obj) 0) :=
      cohomologyBaseModule K (A.baseChange f).toScheme _ 0
    (pushforwardTensorPow _h2 A M hpar hproj hm).rank (f (IsLocalRing.closedPoint K)) =
      Module.finrank K (Cohomology ((Scheme.Modules.pullback (pullback.fst A.toOver.hom f)).obj
        (TauCeti.tensorPow M m).obj) 0) :=
  rank_pushforwardTensorPow_of_field_anyChar A M hpar hproj hm K f

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
