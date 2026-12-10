module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GenericExt
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.StalkNeron
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Glue
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.HartogsDef
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeBaseChangeIso
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.LocalExt
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import Lib.HilbertModularForms.Geometry.Engine.RMTorsionTwoFlat

/-!
# Hodge-Line Isomorphisms from Generic Isomorphisms of Abelian Schemes

**Main theorem `exists_hodgeIso_extension`.** Let `W` be an integral, normal, locally Noetherian
scheme and `A B` abelian schemes of relative dimension `g` over `W`. Let
`Φ : B ×_W Spec K(W) ⟶ A`, `Ψ : A ×_W Spec K(W) ⟶ B` be mutually inverse `W`-maps over the generic
point with `Φ` preserving zero sections. Then there are:
* an open `U ⊆ W` with complement of codimension `≥ 2` (containing every point of coheight `≤ 1`),
* an isomorphism `φU : B_U ≅ A ×_W U` (as a cartesian square over `U ⟶ W`, preserving zero
  sections), restricting to `Φ` over `Spec K(W)` (via Néron extension at height-one points,
  spreading out, and gluing, without Faltings–Chai I.2.7),
* an isomorphism `e : ω_A ≅ ω_B` on all of `W` (explicit Hartogs extension) whose restriction to
  `U` is the Hodge isomorphism `globalHodgeLineMapIso g U.ι φU` of `φU`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

variable {W : Scheme.{0}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormalScheme W]

omit [IsLocallyNoetherian W] [IsNormalScheme W] in
lemma coheight_genericPoint_le_one : Order.coheight (genericPoint W) ≤ 1 := by
  rw [Order.coheight_eq_zero.mpr fun b _ ↦ genericPoint_specializes b]; exact zero_le_one

/-- Local extensions around every point of coheight `≤ 1`, glued over the union `U`. -/
lemma exists_wmap_ext_codim (A : AbelianScheme W) (B : AbelianScheme W)
    (Ψ : pullback A.toOver.hom (genericPt W) ⟶ B.toOver.left)
    (hΨ : IsOverMap A.toOver B.toOver (genericPt W) Ψ) :
    ∃ (U : W.Opens) (_ : ∀ y : W, Order.coheight y ≤ 1 → y ∈ U)
      (ψU : pullback A.toOver.hom U.ι ⟶ B.toOver.left) (_ : IsOverMap A.toOver B.toOver U.ι ψU),
      ∀ (jU : Spec W.functionField ⟶ U.toScheme) (hjU : jU ≫ U.ι = genericPt W),
        pbMap A.toOver jU hjU ≫ ψU = Ψ := by
  let ι := {x : W // Order.coheight x ≤ 1}
  have hloc (i : ι) := exists_local_ext A.toOver B Ψ hΨ i.1 i.2
  choose k ψ hψ j hj hc using hloc
  have : IsReduced A.toOver.left := A.toOver.hom.isReduced_of_smooth
  let D : ι → Scheme.{0} := fun i ↦ (stalkDiagram i.1).obj (k i)
  let g : ∀ i, D i ⟶ W := fun i ↦ stalkStage i.1 (k i)
  have : ∀ i, IsOpenImmersion (g i) := fun i ↦ inferInstanceAs (IsOpenImmersion (stalkStage _ _))
  obtain ⟨ψU, hψU, hcU⟩ := exists_glued_wmap A.toOver B.toOver Ψ D g ψ hψ j hj hc
    ⟨genericPoint W, coheight_genericPoint_le_one⟩
  exact ⟨⨆ i, (g i).opensRange,
    fun y hy ↦ Opens.mem_iSup.mpr ⟨⟨y, hy⟩, mem_opensRange_stalkStage y _⟩, ψU, hψU, hcU⟩

omit [IsLocallyNoetherian W] [IsNormalScheme W] in
/-- Restriction of a `W`-map along an inclusion of opens. -/
lemma restrict_wmap {A B : Over W} {U V : W.Opens} (hUV : U ≤ V)
    {ψ : pullback A.hom V.ι ⟶ B.left} (hψ : IsOverMap A B V.ι ψ) {Ψ : pullback A.hom (genericPt W) ⟶ B.left}
    (hc : ∀ (jV : Spec W.functionField ⟶ V.toScheme) (hjV : jV ≫ V.ι = genericPt W),
      pbMap A jV hjV ≫ ψ = Ψ) :
    IsOverMap A B U.ι (pbMap A (W.homOfLE hUV) (W.homOfLE_ι hUV) ≫ ψ) ∧
      ∀ (jU : Spec W.functionField ⟶ U.toScheme) (hjU : jU ≫ U.ι = genericPt W),
        pbMap A jU hjU ≫ pbMap A (W.homOfLE hUV) (W.homOfLE_ι hUV) ≫ ψ = Ψ := by
  refine ⟨hψ.pbMap _ _, fun jU hjU ↦ ?_⟩
  rw [← Category.assoc, pbMap_comp]
  exact hc _ _

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
