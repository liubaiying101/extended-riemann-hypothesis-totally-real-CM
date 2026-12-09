module

public import Lib.BrumerStark.DyadicRW.ConeCompareTop
import Lib.Adelic.Adeles.Basic

/-!
# Comparison Map `DyadicCone → ∇` (Relations)

Shows that `coneKerToNabla rd` kills the relation submodule `coneRelSubmodule F H S T C`, giving the
`ℤ[G]`-linear comparison map `coneToNabla rd : DyadicCone F H S T C → ∇`.

* `vElem`: the element of `V` supported on the coinduced local splitting module at `v ∈ S`.
* `coneRel_le_ker_coneKerToNabla`, `coneToNabla`, `coneToNabla_mk`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

variable (F H) in
/-- The identity morphism `J_{S,T} ⟶ smoothIdelesRepAux F H S T`. -/
def smoothSIdelesToAux (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    smoothSIdelesRep F H S T ⟶ smoothIdelesRepAux F H S T :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ LinearMap.id fun _ _ ↦ rfl)

variable {S T : Finset (HeightOneSpectrum (𝓞 F))} {C : DyadicPlaceChoice F H}
  (rd : RichDiagram F H S T C)

section PiIncl

variable {G ι : Type} [Group G] (M : ι → Rep ℤ G)

open Classical in
/-- The inclusion of the factor `M i₀` into `Rep.pi M`. -/
def piIncl (i₀ : ι) : M i₀ ⟶ Rep.pi M :=
  Rep.piLift fun j ↦ if h : i₀ = j then eqToHom (congrArg M h) else 0

theorem piIncl_self (i₀ : ι) (m : (M i₀).V) : (piIncl M i₀).hom m i₀ = m := by
  rw [piIncl, Rep.piLift_hom_apply]
  split_ifs with h
  · rfl
  · exact absurd rfl h

theorem piIncl_ne (i₀ j : ι) (h : j ≠ i₀) (m : (M i₀).V) : (piIncl M i₀).hom m j = 0 := by
  rw [piIncl, Rep.piLift_hom_apply]
  split_ifs with h'
  · exact absurd h'.symm h
  · rfl

end PiIncl

/-- The element of `V` given by `x ∈ V_{w_v}` in the coinduced factor at `v ∈ S`. -/
def vElem (v : S) (x : (letI := (C.wFin v.1).2;
    localSplittingModule (F := F) (H := H) v.1 (C.wFin v.1).1).V) : rd.V.ρ.asModule :=
  rd.V.ρ.asModuleEquiv.symm
    ((piIncl (fun i ↦ Rep.coind (placeDecomp F H rd.top.S' rd.top.wInf C.wFin i).subtype
        (smoothVLoc F H rd.top.S' rd.top.wInf C.wFin i)) (.inr ⟨v.1, rd.top.hSS' v.2⟩) ≫
      (biprod.inl : smoothV0 F H rd.top.S' rd.top.wInf C.wFin ⟶
        smoothV0 F H rd.top.S' rd.top.wInf C.wFin ⊞ smoothJRest F H T rd.top.S' C.wFin)).hom
    (coindSingle F H (smoothVLoc F H rd.top.S' rd.top.wInf C.wFin (.inr ⟨v.1, rd.top.hSS' v.2⟩))
        x))

theorem θ_vElem (v : S) (x : (letI := (C.wFin v.1).2;
    localSplittingModule (F := F) (H := H) v.1 (C.wFin v.1).1).V) :
    repHomAsLinear rd.θ (vElem rd v x) =
      (globalSplittingModule F H).ρ.asModuleEquiv.symm ((C.ψ v.1).hom x) := by
  classical
  change ((piIncl _ _ ≫ biprod.inl) ≫ rd.θ).hom _ = _
  dsimp only [RichDiagram.θ, richθ]
  rw [Category.assoc, biprod.inl_desc, rep_hom_comp_apply, sumPi_hom_apply,
    Finset.sum_eq_single (.inr ⟨v.1, rd.top.hSS' v.2⟩), piIncl_self]
  · exact coindCounit_coindSingle F H (C.ψ v.1) x
  · intro i _ hi; rw [piIncl_ne _ _ _ hi]; exact map_zero _
  · intro h; exact absurd (Finset.mem_univ _) h

theorem vToW_vElem_ne (v : S) (x : (letI := (C.wFin v.1).2;
    localSplittingModule (F := F) (H := H) v.1 (C.wFin v.1).1).V)
    (j : InfinitePlace F ⊕ rd.top.S') (hj : j ≠ .inr ⟨v.1, rd.top.hSS' v.2⟩) :
    (rd.vToW.hom (rd.V.ρ.asModuleEquiv (vElem rd v x))) j = 0 := by
  classical
  change ((piIncl _ _ ≫ biprod.inl) ≫ richVToW F H S T rd.top.S' rd.top.wInf C.wFin).hom _ j = 0
  dsimp only [richVToW]
  rw [Category.assoc, biprod.inl_fst_assoc, rep_hom_comp_apply, richV0ToW, Rep.piMap_hom_apply,
    piIncl_ne _ _ _ hj]
  exact map_zero _

open Classical in
theorem liftToB_vElem (v : S) (x : (letI := (C.wFin v.1).2;
    localSplittingModule (F := F) (H := H) v.1 (C.wFin v.1).1).V) :
    repHomAsLinear (rd.vToW ≫ rd.bot.γ) (vElem rd v x) =
      coneSToB F H S rd.top.S' (Pi.single v (splittingToGroupRing F H
        ((globalSplittingModule F H).ρ.asModuleEquiv.symm ((C.ψ v.1).hom x)))) := by
  classical
  apply (smoothB F H rd.top.S').ρ.asModuleEquiv.injective
  funext i
  set w := (rd.vToW ≫ rd.bot.γ).hom (rd.V.ρ.asModuleEquiv (vElem rd v x)) with hw_def
  have hsupp : ∀ j, j ≠ (.inr ⟨v.1, rd.top.hSS' v.2⟩ : InfinitePlace F ⊕ rd.top.S') → w j = 0 :=
    rd.bot.γ_support _ _ (vToW_vElem_ne rd v x)
  change w i = _
  by_cases hi : i = .inr ⟨v.1, rd.top.hSS' v.2⟩
  · subst hi
    rw [coneSToB_single_self]
    have h1 : rd.bot.θB.hom w = w (.inr ⟨v.1, rd.top.hSS' v.2⟩) :=
      rd.bot.θB_inr_single v _ w rfl hsupp
    have h2 := θB_vToW_γ rd (vElem rd v x)
    rw [θ_vElem] at h2
    exact h1.symm.trans h2
  · rw [hsupp i hi, coneSToB_single_ne F H S rd.top.S' rd.top.hSS' v _ i hi]

theorem liftToNabla_J (j : (smoothSIdelesRep F H S T).ρ.asModule)
    (hp : (repHomAsLinear (smoothSIdelesToAux F H S T ≫
      richJToV F H S T rd.top.S' rd.top.hSS' rd.top.hS'T rd.top.wInf C.wFin) j,
        (0 : S → MonoidAlgebra ℤ (GalG F H))) ∈ liftDom rd) :
    liftToNabla rd ⟨_, hp⟩ = 0 := by
  refine liftToNabla_eq_zero rd _ ?_
  simp only [liftToB, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.snd_apply,
    LinearMap.fst_apply, map_zero, zero_add]
  rw [← repHomAsLinear_comp_apply]
  simp only [Category.assoc, RichDiagram.vToW]
  rw [reassoc_of% rd.top.jToV_comp_vToW]
  simp only [zero_comp, comp_zero]; rfl

theorem coneRel_le_ker_coneKerToNabla :
    coneRelSubmodule F H S T C ≤ LinearMap.ker (coneKerToNabla rd) := by
  classical
  refine Submodule.span_le.2 ?_
  rintro z (⟨j, rfl⟩ | ⟨v, x, rfl⟩)
  · let x₀ := repHomAsLinear (smoothSIdelesToAux F H S T ≫
      richJToV F H S T rd.top.S' rd.top.hSS' rd.top.hS'T rd.top.wInf C.wFin) j
    have hamb : liftAmbient rd (x₀, 0) = (ideleClassToConeKer F H S
        (repHomAsLinear (smoothSIdelesToIdeleClass F H S T) j)).1 := by
      refine Prod.ext ?_ rfl
      change repHomAsLinear (smoothSIdelesToAux F H S T ≫
        richJToV F H S T rd.top.S' rd.top.hSS' rd.top.hS'T rd.top.wInf C.wFin ≫ rd.θ) j = _
      rw [rd.top.comm_J S rd.top.hSS']; rfl
    have hp : (x₀, (0 : S → MonoidAlgebra ℤ (GalG F H))) ∈ liftDom rd := by
      change liftAmbient rd _ ∈ coneKer F H S; rw [hamb]; exact Submodule.coe_mem _
    have hz : liftToCone rd ⟨_, hp⟩ = ideleClassToConeKer F H S
        (repHomAsLinear (smoothSIdelesToIdeleClass F H S T) j) := Subtype.ext hamb
    rw [SetLike.mem_coe, LinearMap.mem_ker]; beta_reduce
    rw [← hz, coneKerToNabla_liftToCone]
    exact liftToNabla_J rd j hp
  · set y := (globalSplittingModule F H).ρ.asModuleEquiv.symm ((C.ψ v.1).hom x)
    have hamb : liftAmbient rd (vElem rd v x, -Pi.single v (splittingToGroupRing F H y)) =
        (localRelElem F H S C v x).1 := Prod.ext (θ_vElem rd v x) rfl
    have hp : (vElem rd v x, -Pi.single v (splittingToGroupRing F H y)) ∈ liftDom rd := by
      change liftAmbient rd _ ∈ coneKer F H S; rw [hamb]; exact Submodule.coe_mem _
    have hz : liftToCone rd ⟨_, hp⟩ = localRelElem F H S C v x := Subtype.ext hamb
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← hz, coneKerToNabla_liftToCone]
    refine liftToNabla_eq_zero rd _ ?_
    simp only [liftToB, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.snd_apply,
      LinearMap.fst_apply]
    rw [liftToB_vElem, map_neg, neg_add_cancel]

/-- **The comparison map** `DyadicCone F H S T C → ∇` induced by `coneKerToNabla rd`. -/
def coneToNabla : DyadicCone F H S T C →ₗ[MonoidAlgebra ℤ (GalG F H)] rd.rw.nabla.ρ.asModule :=
  (coneRelSubmodule F H S T C).liftQ (coneKerToNabla rd) (coneRel_le_ker_coneKerToNabla rd)

theorem coneToNabla_mk (z : coneKer F H S) :
    coneToNabla rd (Submodule.Quotient.mk z) = coneKerToNabla rd z := rfl

end Lib.BrumerStark.DyadicRW
