module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GenericExt
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.StalkNeron
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.LocalExt
public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMul0
import Mathlib.Tactic.Lemma

/-!
# Generic Extensionality and Gluing of `W`-Maps

On an integral scheme `W`:
1. `wmap_ext_of_generic`: two `W`-maps `Z ⟶ C` (with `Z ⟶ W` quasi-compact, universally open,
   `Z` reduced; `C ⟶ W` locally of finite type, separated) agreeing on `Z ×_W Spec K(W)` agree;
   `wmap_ext_of_generic_mono`: its version for `W`-maps `A ×_W T ⟶ C` along a monomorphism
   `T ⟶ W` through which `Spec K(W) ⟶ W` factors, tested by `pbMap`.
2. `exists_glued_wmap`: local `W`-maps `A ×_W D_i ⟶ B` over open immersions `D_i ⟶ W`, all
   restricting to the same generic `W`-map `Ψ`, glue to a `W`-map `A ×_W U ⟶ B` over
   `U = ⨆ i, range (D_i ⟶ W)` restricting to `Ψ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

open Lib.AlgebraicGeometry.Neron.Existence.StrictBirationalGroupLaw (opensLift opensLift_ι)

universe u

variable {W : Scheme.{u}} [IsIntegral W]

/-- **Generic extensionality of `W`-maps.** -/
theorem wmap_ext_of_generic (Z C : Over W) [QuasiCompact Z.hom] [UniversallyOpen Z.hom]
    [IsReduced Z.left] [LocallyOfFiniteType C.hom] [IsSeparated C.hom] {u v : Z.left ⟶ C.left}
    (hu : u ≫ C.hom = Z.hom) (hv : v ≫ C.hom = Z.hom)
    (h : pullback.fst Z.hom (genericPt W) ≫ u = pullback.fst Z.hom (genericPt W) ≫ v) :
    u = v := by
  have := overHom_ext_of_generic (u := Over.homMk u hu) (v := Over.homMk v hv) (by
    ext1
    apply pullback.hom_ext
    · rw [show ((Over.pullback (genericPt W)).map (Over.homMk u hu)).left ≫
          pullback.fst C.hom (genericPt W) = pullback.fst Z.hom (genericPt W) ≫ u from
          pullback.lift_fst .., show ((Over.pullback (genericPt W)).map (Over.homMk v hv)).left ≫
          pullback.fst C.hom (genericPt W) = pullback.fst Z.hom (genericPt W) ≫ v from
          pullback.lift_fst .., h]
    · exact (Over.w ((Over.pullback (genericPt W)).map (Over.homMk u hu))).trans
        (Over.w ((Over.pullback (genericPt W)).map (Over.homMk v hv))).symm)
  exact congrArg CommaMorphism.left this

/-- The `pbMap`-factorization of the generic fibre projection along a monomorphism. -/
lemma fst_genericPt_eq_pbMap (A : Over W) {T : Scheme.{u}} (t : T ⟶ W) [Mono t]
    (jT : Spec W.functionField ⟶ T) (hjT : jT ≫ t = genericPt W) :
    pullback.fst (pullback.snd A.hom t ≫ t) (genericPt W) =
      pullback.lift (pullback.fst _ (genericPt W) ≫ pullback.fst A.hom t)
        (pullback.snd _ (genericPt W)) (by
          rw [Category.assoc, pullback.condition]; exact pullback.condition) ≫
        pbMap A jT hjT := by
  apply pullback.hom_ext
  · rw [Category.assoc, pbMap_fst, pullback.lift_fst]
  · rw [← cancel_mono t]
    simp only [Category.assoc, pbMap_snd_assoc, pullback.lift_snd_assoc, hjT]
    exact pullback.condition

/-- **Generic extensionality of `W`-maps `A ×_W T ⟶ C` along a monomorphism `T ⟶ W`.** -/
theorem wmap_ext_of_generic_mono (A C : Over W) {T : Scheme.{u}} (t : T ⟶ W) [Mono t]
    [QuasiCompact (pullback.snd A.hom t ≫ t)] [UniversallyOpen (pullback.snd A.hom t ≫ t)]
    [IsReduced (pullback A.hom t)] [LocallyOfFiniteType C.hom] [IsSeparated C.hom]
    (jT : Spec W.functionField ⟶ T) (hjT : jT ≫ t = genericPt W)
    {u v : pullback A.hom t ⟶ C.left} (hu : IsOverMap A C t u) (hv : IsOverMap A C t v)
    (h : pbMap A jT hjT ≫ u = pbMap A jT hjT ≫ v) : u = v := by
  let Z := Over.mk (pullback.snd A.hom t ≫ t)
  have : QuasiCompact Z.hom := inferInstanceAs (QuasiCompact (pullback.snd A.hom t ≫ t))
  have : UniversallyOpen Z.hom := inferInstanceAs (UniversallyOpen (pullback.snd A.hom t ≫ t))
  have : IsReduced Z.left := inferInstanceAs (IsReduced (pullback A.hom t))
  refine wmap_ext_of_generic Z C hu hv ?_
  change pullback.fst (pullback.snd A.hom t ≫ t) (genericPt W) ≫ u =
    pullback.fst (pullback.snd A.hom t ≫ t) (genericPt W) ≫ v
  rw [fst_genericPt_eq_pbMap A t jT hjT, Category.assoc, Category.assoc, h]

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
