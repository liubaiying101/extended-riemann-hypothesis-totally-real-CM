module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspSplitBaseChange
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalSectionsBaseChange
public import Lib.HilbertModularForms.Silliman.ConstTerm.PullbackAffineSections
public import Lib.HilbertModularForms.Silliman.ConstTerm.PullbackTensorModel
import Lib.HilbertModularForms.Silliman.ConstTerm.FiniteFreeStalkOfBasis

/-!
# Stalkwise Finite Freeness at Boundary Points and `cuspSplit`

Combines the stalk tensor model (`exists_pullback_stalk_tensorModel`) with global-sections
base change (`bijective_pullbackTensorHom_top`) via `FiniteFreeStalkData.ofTensorModel`:
1. `nonempty_finiteFreeStalkData_of_section`: `Nonempty (FiniteFreeStalkData (bcFst s R') y')`
   at every point `y'` of `Y_{extRing E R}` lying over a section of `Y ⟶ Spec E.O'`.
2. `S7OLevelBoundaryData.finiteFreeStalkData_boundary`: establishes stalkwise finite freeness at
   every boundary point of `Y_{extRing L.E R}` (both char `p` and char `0`).
3. `S7OLevelBoundaryData.cuspSplit_of_oLevel_unconditional`: proves `cuspSplit` on every
   `Y_{extRing L.E R}` solely from `O_unr`-level completed-stalk splittings at the points of the
   cusp sections of `Y_base`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Limits
  NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.InvariantQuotient TopologicalSpace
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] instAlgebra_O'_extRing instAlgebra_R'_bdryExtRing

section FiniteFreeOfSection

variable {p : ℕ} [Fact p.Prime]

/-- At any point `y'` of `Y_{extRing E R}` lying over a section `sec : Spec E.O' ⟶ Y` of
`s : Y ⟶ Spec E.O'`, the base-change projection `bcFst s (extRing E R)` carries
`FiniteFreeStalkData` at `y'`. -/
theorem nonempty_finiteFreeStalkData_of_section (E : UnramifiedPadicExt p)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    {Y : Scheme.{0}} (s : Y ⟶ Spec (.of E.O'))
    (sec : Spec (.of E.O') ⟶ Y) (hsec : sec ≫ s = 𝟙 (Spec (.of E.O')))
    (y' : ↥(bcScheme s (extRing E R)))
    (hy' : (bcFst s (extRing E R)).base y' ∈ Set.range sec.base) :
    Nonempty (FiniteFreeStalkData (bcFst s (extRing E R)) y') := by
  classical
  let R' := extRing E R
  let p_bc := bcFst s R'
  let y : Y := p_bc.base y'
  let _ := stalkAlgebraO s y
  let _ := stalkMapAlgebra p_bc y'
  obtain ⟨B, _, _, _, _, π, e, he⟩ := exists_pullback_stalk_tensorModel E R s sec hsec y' hy'
  let ι := Module.Free.ChooseBasisIndex E.O' B
  let β : Module.Basis ι E.O' B := Module.Free.chooseBasis E.O' B
  have : Finite ι := Module.Finite.finite_basis β
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨FiniteFreeStalkData.ofTensorModel p_bc y' β e fun a' ↦ ?_⟩
  let _ := openAlgebraO s ⊤
  let _ := bcOpenAlgebraO s R' (p_bc ⁻¹ᵁ ⊤)
  obtain ⟨u, hu⟩ := (bijective_pullbackTensorHom_top (R' := R') s).2 a'
  have hgerm : ((bcScheme s R').presheaf.germ ⊤ y' (Opens.mem_top y')).hom a' =
      stalkTensorHom s y' (Algebra.TensorProduct.map
        (openGermAlgHom s ⊤ y (Opens.mem_top y)) (AlgHom.id E.O' R') u) := by
    rw [← hu]
    exact stalkTensorHom_germ_comp_pullbackTensorHom s y' ⊤ (Opens.mem_top y) u
  rw [hgerm]
  clear hu hgerm
  induction u using TensorProduct.inductionOn with
  | tmul a r =>
    have htmul : e.symm (stalkTensorHom s y'
        (Algebra.TensorProduct.map (openGermAlgHom s ⊤ y (Opens.mem_top y)) (AlgHom.id E.O' R')
          (a ⊗ₜ[E.O'] r))) =
        (Y.presheaf.germ ⊤ y (Opens.mem_top y)).hom a ⊗ₜ[E.O'] π r := by
      apply e.injective
      rw [e.apply_symm_apply, he]
      rfl
    rw [htmul]
    refine AddSubmonoid.subset_closure ⟨a, π r, rfl, fun j k ↦ ?_⟩
    exact ⟨toGlobalO s (β.coord j (π r * β k)), rfl⟩
  | add u₁ u₂ h₁ h₂ =>
    rw [map_add, map_add, map_add]
    exact AddSubmonoid.add_mem _ h₁ h₂

end FiniteFreeOfSection

section BoundaryApplication

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
  {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}

/-- **Discharge of `(FF)`:** the base-change projection `Y_{R'} ⟶ Y_base` is stalkwise finite
free at EVERY boundary point `y'` (both closed char `p` and generic char `0`). -/
theorem S7OLevelBoundaryData.finiteFreeStalkData_boundary (D : S7OLevelBoundaryData P L Q)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (y' : (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).Y)
    (hy' : y' ∈ Set.range (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).iBdry.base) :
    Nonempty (FiniteFreeStalkData (pullback.fst Q.sBase
      (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' (extRing L.E R))))) y') := by
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (D.fst_mem_iUnion_range_sec R hpos y' hy')
  exact nonempty_finiteFreeStalkData_of_section L.E R Q.sBase (D.sec c) (D.hsec_over c) y' hc

/-- **Unconditional `cuspSplit` from `O_unr`-level splittings:** discharges the frontier field
`CuspSplit r y'` on every `Y_{extRing L.E R}` at every boundary point `y'` solely from `O_unr`-level
completed-stalk splittings at the points of the cusp sections of `Y_base`. -/
theorem S7OLevelBoundaryData.cuspSplit_of_oLevel_unconditional (D : S7OLevelBoundaryData P L Q)
    (hO : ∀ hpos (r : Fin D.hodge.m) (y : ↥(quotient L.σY')),
      y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (D.sec c).base → D.CuspSplitO hpos r y)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (r : Fin D.hodge.m)
    (y' : (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).Y)
    (hy' : y' ∈ Set.range (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).iBdry.base) :
    (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).CuspSplit r y' :=
  D.cuspSplit_of_oLevel hO R hpos (D.finiteFreeStalkData_boundary R hpos) r y' hy'

end BoundaryApplication

end Lib.HilbertModularForms.Silliman.ConstTerm
