module

public import Lib.BrumerStark.RitterWeiss.GlobalDiagramTop
public import Lib.BrumerStark.RitterWeiss.Module
public import Lib.BrumerStark.Selmer.PresentationMap
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Explicit Morphisms and Equivalences for Enriched Ritter–Weiss Diagrams

Complete definitions underlying `RichTop`, `RichBottom`, and `RichData`:
`ideleClassToRayClassSHom`, `smoothSUnitsEquiv`, `wFinAbove`, `richV0ToW`, `richVToW`, `richJToV`,
and `richθ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AdicCompletionExtension Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.RitterWeiss

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Canonical homomorphism `C_H →* Cl_S^T(H)` from the idele class group to the `S`-depleted
`T`-smoothed ray class group. -/
def ideleClassToRayClassSHom (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    IdeleClassGroup (𝓞 H) H →* RayClassGroupS F H S T :=
  (QuotientGroup.mk' (rayClassSubgroupS F H S T)).comp (rayClassQuotient (smoothingModulusT F H T))

/-- Canonical equivalence between the two `smoothSUnits` definitions in `RitterWeiss.Module` and
`Selmer.PresentationMap`. -/
def smoothSUnitsEquiv (S' T : Finset (HeightOneSpectrum (𝓞 F))) :
    Lib.BrumerStark.RitterWeiss.smoothSUnits F H S' T ≃*
      Lib.BrumerStark.smoothSUnits F H S' T where
  toFun u := ⟨⟨u.1, u.2.2⟩, fun w hw ↦ by
    have hnw : w ∉ primesAbove (𝓞 F) (𝓞 H) (S' : Set _) := fun hmem ↦
      hw ⟨w.under (𝓞 F), Finset.mem_coe.mp ((mem_primesAbove_iff (𝓞 F) (𝓞 H) (S' : Set _) w).1 hmem),
        ⟨rfl⟩⟩
    have hv : w.valuation H (u.1 : H) = 1 := u.2.1 w hnw
    simp [placeOrd, hv]⟩
  invFun u := ⟨u.1.1, fun w hw ↦ by
    have hnw : w ∉ primesOverFinset F H S' := fun ⟨v, hv, hlo⟩ ↦
      hw ((mem_primesAbove_iff (𝓞 F) (𝓞 H) (S' : Set _) w).2
        (Finset.mem_coe.mpr ((HeightOneSpectrum.ext hlo.over.symm : w.under (𝓞 F) = v) ▸ hv)))
    have hlog : (w.valuation H (u.1.1 : H)).log = 0 := neg_eq_zero.mp (u.2 w hnw)
    have hne : w.valuation H (u.1.1 : H) ≠ 0 := by simp
    rw [← WithZero.exp_log hne, hlog, WithZero.exp_zero], u.1.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_mul' _ _ := Subtype.ext (Subtype.ext rfl)

/-- Coerce a chosen finite place `wFin v` above `v ∈ S` into `primesAbove (𝓞 F) (𝓞 H) S`. -/
def wFinAbove (S : Finset (HeightOneSpectrum (𝓞 F)))
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) (v : S) :
    ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))) :=
  ⟨(wFin v.1).1, (HeightOneSpectrum.mem_primesAbove_iff (𝓞 F) (𝓞 H) (S : Set _) (wFin v.1).1).2
    (by
      have h : (wFin v.1).1.under (𝓞 F) = v.1 := HeightOneSpectrum.ext (wFin v.1).2.over.symm
      rw [h]
      exact Finset.mem_coe.mpr v.2)⟩

section Galois

variable [IsGalois F H]

/-- Explicit projection `smoothV0 ⟶ smoothW` induced by `smoothVLocToWLoc`. -/
def richV0ToW (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    smoothV0 F H S' wInf wFin ⟶ smoothW F H S S' wInf wFin :=
  Rep.piMap fun i ↦
    (Rep.coindFunctor ℤ (placeDecomp F H S' wInf wFin i).subtype).map
      (smoothVLocToWLoc F H S S' wInf wFin i)

/-- Explicit projection `smoothV ⟶ smoothW` killing the `J_rest` summand. -/
def richVToW (S T S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    smoothV F H T S' wInf wFin ⟶ smoothW F H S S' wInf wFin :=
  biprod.fst ≫ richV0ToW F H S S' wInf wFin

/-- Explicit inclusion `smoothIdelesRepAux F H S₀ T ⟶ smoothV` for `S₀ ⊆ S'`. -/
def richJToV (S₀ T S' : Finset (HeightOneSpectrum (𝓞 F)))
    (hS₀S' : S₀ ⊆ S') (hS'T : Disjoint S' T)
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    smoothIdelesRepAux F H S₀ T ⟶ smoothV F H T S' wInf wFin :=
  (smoothIdelesDecompIso F H S₀ T S' hS₀S' hS'T wInf wFin).hom ≫
    biprod.map
      (Rep.piMap fun i ↦
        (Rep.coindFunctor ℤ (placeDecomp F H S' wInf wFin i).subtype).map
          (smoothJLocToVLoc F H S₀ S' wInf wFin i))
      (𝟙 (smoothJRest F H T S' wFin))

/-- Explicit local-to-global morphism `θ : smoothV ⟶ globalSplittingModule` built from chosen
local splitting maps `ψInf` and `ψFin`. -/
def richθ (S T S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (ψInf : ∀ v : InfinitePlace F,
      letI := infPlaceOver_liesOver F H (wInf v)
      Rep.res (InfinitePlace.decompositionHom v (wInf v).1)
        (infiniteLocalSplittingModule (F := F) (H := H) v (wInf v).1) ⟶
      Rep.res (MulAction.stabilizer (GalG F H) (wInf v).1).subtype (globalSplittingModule F H))
    (ψFin : ∀ v : HeightOneSpectrum (𝓞 F),
      letI := (wFin v).2
      Rep.res (HeightOneSpectrum.decompositionHom v (wFin v).1)
        (localSplittingModule (F := F) (H := H) v (wFin v).1) ⟶
      Rep.res (MulAction.stabilizer (GalG F H) (wFin v).1.asIdeal).subtype
        (globalSplittingModule F H)) :
    smoothV F H T S' wInf wFin ⟶ globalSplittingModule F H :=
  biprod.desc
    (sumPi F H _ fun i : InfinitePlace F ⊕ S' ↦
      match i with | .inl v => coindCounit F H (ψInf v) | .inr v => coindCounit F H (ψFin v.1))
    (restToSmoothSIdeles F H S T S' wFin ≫ smoothIdelesToIdeleClassAux F H S T ≫
      Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))

/-- Canonical `Gal(H/F)`-equivariant inclusion `U_{H,S,T} ⟶ J_{S,T}` into the `(S, T)`-smoothed
ideles (`smoothIdelesRepAux`). -/
def smoothSUnitsToSmoothIdelesAux (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    smoothSUnitsRep F H S T ⟶ smoothIdelesRepAux F H S T :=
  letI := instMulDistribMulActionSmoothIdelesAux F H S T
  let φ : smoothSUnits F H S T →* smoothIdelesSubgroup F H S T :=
    { toFun := fun a ↦ ⟨IdeleGroup.unitEmbedding (𝓞 H) H a.1,
        mem_sIdeles_iff.2 fun w hw ↦ by
          rw [HeightOneSpectrum.ideleFiniteCoord_unitEmbedding]
          have hv : Valued.v (algebraMap H (w.adicCompletion H) (a.1 : H)) =
              w.valuation H (a.1 : H) := w.valuedAdicCompletion_eq_valuation' (a.1 : H)
          change Valued.v (algebraMap H (w.adicCompletion H) (a.1 : H)) = 1
          rw [hv]
          exact a.2.1 w fun h ↦ hw ((mem_primesAbove_iff (𝓞 F) (𝓞 H) (S : Set _) w).1 h),
        unitEmbedding_mem_ideleCongrOneSubgroup_iff.mpr (mem_congruenceSubgroup.mp a.2.2)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul (IdeleGroup.unitEmbedding (𝓞 H) H) a.1 b.1) }
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _ φ.toAdditive.toIntLinearMap
    fun σ a ↦ congrArg Additive.ofMul (Subtype.ext (smul_unitEmbedding σ a.toMul.1).symm)

end Galois

end Lib.BrumerStark.RitterWeiss
