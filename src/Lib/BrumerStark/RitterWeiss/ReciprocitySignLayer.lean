module

public import Lib.BrumerStark.Interface.RitterWeissDatum
public import Lib.BrumerStark.RitterWeiss.RichTop
public import Lib.ClassField.ClassFormationDuality.CanonicalDescent
public import Lib.ClassField.ClassFormationDuality.FiniteDescent
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
import Lib.BrumerStark.RitterWeiss.SplittingFunctoriality
import TauCeti.NumberTheory.ClassFieldTheory.Formation.ArtinMap
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.ArtinLowDegree
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.FinitePlace
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Norm
import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import TauCeti.NumberTheory.NumberField.LocalGlobal.Frobenius
import TauCeti.RepresentationTheory.Homological.TateCohomology.Connecting.GroupHomology
import TauCeti.RepresentationTheory.Homological.TateCohomology.Connecting.LowDegree
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.TateNakayama

/-!
# Kernel Layers of Layer Refinements

Auxiliary results for `ReciprocitySign`: the canonical isomorphism
`kernelLayerGalEquiv : (kernelLayer T).Gal ≃* T.galHom.ker` for a layer refinement `T`, and the
compatibility of restriction with the unitors of `Rep ℤ N`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.ClassField.ClassFormationDuality
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.RitterWeiss

section AbstractSign
open MonoidalCategory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : Formation G}

/-- Canonical group isomorphism `(kernelLayer T).Gal ≃* T.galHom.ker` for a layer refinement `T`. -/
def kernelLayerGalEquiv {old new : NormalLayer G} (T : LayerRefinement old new) :
    (kernelLayer T).Gal ≃* T.galHom.ker :=
  let φN : (kernelLayer T).ground →* T.galHom.ker :=
    { toFun := fun v ↦ ⟨QuotientGroup.mk ⟨v.1, T.same_ground ▸ old.top_le_ground v.2⟩,
        (T.galHom_mk_eq_one_iff _).2 v.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
  have hker : φN.ker = (kernelLayer T).relativeTop := by
    ext ⟨v, _⟩
    rw [MonoidHom.mem_ker, Subtype.ext_iff, OneMemClass.coe_one]
    change QuotientGroup.mk ⟨v, _⟩ = (1 : new.Gal) ↔ _
    rw [QuotientGroup.eq_one_iff]; rfl
  have hsurj : Function.Surjective φN := fun ⟨γ, hγ⟩ ↦ by
    induction γ using QuotientGroup.induction_on with
    | H w => exact ⟨⟨w.1, (T.galHom_mk_eq_one_iff w).1 hγ⟩, Subtype.ext rfl⟩
  (@QuotientGroup.quotientMulEquivOfEq (kernelLayer T).ground _ (kernelLayer T).relativeTop
    φN.ker inferInstance (MonoidHom.normal_ker φN) hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φN hsurj)

theorem kernelLayerGalEquiv_apply_coe {old new : NormalLayer G}
    (T : LayerRefinement old new) (γ : (kernelLayer T).Gal) :
    ((kernelLayerGalEquiv T γ : T.galHom.ker) : new.Gal) =
      ({ same_top := rfl, ground_le := T.same_ground ▸ old.top_le_ground } :
        LayerRestriction (kernelLayer T) new).galHom γ := by
  induction γ using QuotientGroup.induction_on with | H v =>
  erw [MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk,
    QuotientGroup.quotientKerEquivOfRightInverse_apply, QuotientGroup.kerLift_mk,
    LayerRestriction.galHom_mk]
  rfl

theorem res_leftUnitor_eq_rightUnitor {N : Type} [Group N] :
    (λ_ (Rep.trivial ℤ N ℤ)).hom = (ρ_ (Rep.trivial ℤ N ℤ)).hom := by
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [mul_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end AbstractSign

end Lib.BrumerStark.RitterWeiss
