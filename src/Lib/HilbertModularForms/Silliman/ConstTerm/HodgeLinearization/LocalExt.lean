module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GenericExt
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.StalkNeron
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.SpreadOut
import Mathlib.Tactic.Lemma

/-!
# Local Extension of Generic `W`-Maps at Points of Codimension `≤ 1`

On an integral, normal, locally Noetherian `W`, for `A : Over W` (quasi-compact, quasi-separated,
smooth) and an abelian scheme `B` over `W`, every `W`-map `Ψ : A ×_W Spec K(W) ⟶ B` extends, around
every point `x` of coheight `≤ 1`, to a `W`-map on `A ×_W D` for a principal affine open
neighbourhood `stalkStage x k : D ⟶ W` of `x` (`exists_local_ext`):
* at the generic point, by spreading out (`exists_spread`);
* at a codimension-one point (`𝒪_{W,x}` a DVR by `IsNormalScheme.isDiscreteValuationRing_stalk`),
  by Néron extension (`existsUnique_neronExt`) and then spreading out.
Also `eq_genericPoint_of_coheight_eq_zero`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

universe u

variable {W : Scheme.{u}}

/-- On an irreducible scheme, the only point of coheight `0` is the generic point. -/
lemma eq_genericPoint_of_coheight_eq_zero [IrreducibleSpace W] {x : W}
    (hx : Order.coheight x = 0) : x = genericPoint W := by
  have hmax : IsMax x := Order.coheight_eq_zero.mp hx
  exact (Specializes.antisymm (hmax (genericPoint_specializes x))
    (genericPoint_specializes x)).eq

/-- The generic point factors through every local scheme `Spec 𝒪_{W,x}`. -/
lemma specMap_stalkSpecializes_genericPt [IsIntegral W] (x : W) :
    Spec.map (W.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ W.fromSpecStalk x =
      genericPt W :=
  Scheme.SpecMap_stalkSpecializes_fromSpecStalk _

/-- **Local extension of generic `W`-maps** around points of coheight `≤ 1`. -/
theorem exists_local_ext [IsIntegral W] [IsLocallyNoetherian W] [IsNormalScheme W]
    (A : Over W) [QuasiCompact A.hom] [QuasiSeparated A.hom] [Smooth A.hom]
    (B : AbelianScheme W) (Ψ : pullback A.hom (genericPt W) ⟶ B.toOver.left)
    (hΨ : IsOverMap A B.toOver (genericPt W) Ψ) (x : W) (hx : Order.coheight x ≤ 1) :
    ∃ (k : (Finset (stalkSubmonoid x))ᵒᵖ) (ψk : pullback A.hom (stalkStage x k) ⟶ B.toOver.left)
      (_ : IsOverMap A B.toOver (stalkStage x k) ψk) (jk : Spec W.functionField ⟶ _)
      (hjk : jk ≫ stalkStage x k = genericPt W), pbMap A jk hjk ≫ ψk = Ψ := by
  -- First produce the extension over the local scheme `Spec 𝒪_{W,x}`.
  obtain ⟨j, hj, ψx, hψx, hcompat⟩ : ∃ (j : Spec W.functionField ⟶ Spec (W.presheaf.stalk x))
      (hj : j ≫ W.fromSpecStalk x = genericPt W)
      (ψx : pullback A.hom (W.fromSpecStalk x) ⟶ B.toOver.left)
      (_ : IsOverMap A B.toOver (W.fromSpecStalk x) ψx), pbMap A j hj ≫ ψx = Ψ := by
    rcases (le_iff_lt_or_eq.mp hx) with hlt | heq
    · have h0 : Order.coheight x = 0 := Order.lt_one_iff.mp hlt
      have hxη := eq_genericPoint_of_coheight_eq_zero h0
      subst hxη
      exact ⟨𝟙 _, Category.id_comp _, Ψ, hΨ, by rw [pbMap_id, Category.id_comp]⟩
    · have : IsDiscreteValuationRing (W.presheaf.stalk x) :=
        IsNormalScheme.isDiscreteValuationRing_stalk x heq
      have : GrpObj ((Over.pullback (W.fromSpecStalk x)).obj B.toOver) :=
        (B.baseChange (W.fromSpecStalk x)).grpObj
      have : Smooth ((Over.pullback (W.fromSpecStalk x)).obj A).hom :=
        inferInstanceAs (Smooth (pullback.snd _ _))
      have : Smooth ((Over.pullback (W.fromSpecStalk x)).obj B.toOver).hom :=
        inferInstanceAs (Smooth (pullback.snd _ _))
      have : IsProper ((Over.pullback (W.fromSpecStalk x)).obj B.toOver).hom :=
        inferInstanceAs (IsProper (pullback.snd _ _))
      have hK : Spec.algebraMap (W.presheaf.stalk x) W.functionField ≫ W.fromSpecStalk x =
          genericPt W := specMap_stalkSpecializes_genericPt x
      obtain ⟨ψx, ⟨hψx, hc⟩, -⟩ := existsUnique_neronExt
        (R := W.presheaf.stalk x) (K := W.functionField) (W.fromSpecStalk x) A B.toOver hK Ψ hΨ
      exact ⟨_, hK, ψx, hψx, hc⟩
  -- Then spread it out to a principal affine neighbourhood.
  obtain ⟨k, ψk, hψk, hk⟩ := exists_spread x A B.toOver ψx hψx
  refine ⟨k, ψk, hψk, j ≫ (stalkCone x).π.app k,
    (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (stalkCone_π_stalkStage x k)).trans hj), ?_⟩
  calc _ = pbMap A j hj ≫ (pbMap A _ (stalkCone_π_stalkStage x k) ≫ ψk) :=
        (congrArg (· ≫ ψk) (pbMap_comp _ (stalkCone_π_stalkStage x k) j hj).symm).trans
          (Category.assoc _ _ _)
    _ = Ψ := (congrArg (pbMap A j hj ≫ ·) hk).trans hcompat

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
