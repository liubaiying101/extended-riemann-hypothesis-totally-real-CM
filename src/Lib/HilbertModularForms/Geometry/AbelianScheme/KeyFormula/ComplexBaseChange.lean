module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Homology.Embedding.MapExtend
public import TauCeti.Algebra.Homology.ModuleCat.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.Homology.ModuleCat.Grauert

/-!
# Canonical Base-Change Map on Homology of Complexes of Modules

For any homological complex `K` of `R`-modules and any `R`-algebra `S`, defines the canonical
`S`-linear base-change morphism

`complexHomologyBaseChange S K j : S ⊗[R] K.homology j →ₗ[S] (S ⊗_R K).homology j`

sending `s ⊗ [z]` to `[s ⊗ z]`, and proves:
1. `complexHomologyBaseChange_tmul_homologyπ`: evaluation on cycles.
2. `complexHomologyBaseChange_naturality`: naturality in chain maps `φ : K ⟶ L`.
3. `complexHomologyBaseChange_extend`: compatibility with `HomologicalComplex.extend`.
4. `bijective_complexHomologyBaseChange_of_isLocallyConstant`: Grauert bijectivity for complexes
   with locally constant fiber homology dimension over a reduced ring `R`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Module TensorProduct
open scoped ChangeOfRings

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section ComplexHomologyBaseChange

variable {R : Type} [CommRing R] (S : Type) [CommRing S] [Algebra R S]
  {ι : Type*} {c : ComplexShape ι}

/-- The canonical unit chain map `K ⟶ restrictScalars (extendScalars K)` of complexes of
`R`-modules. -/
def extendUnitChain (K : HomologicalComplex (ModuleCat.{0} R) c) :
    K ⟶ ((ModuleCat.restrictScalars.{0, 0, 0} (algebraMap R S)).mapHomologicalComplex c).obj
      (((ModuleCat.extendScalars.{0, 0, 0} (algebraMap R S)).mapHomologicalComplex c).obj K) where
  f j := (ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} (algebraMap R S)).unit.app (K.X j)
  comm' i j _ :=
    ((ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} (algebraMap R S)).unit.naturality (K.d i j)).symm

/-- The canonical `S`-linear base-change morphism
`S ⊗[R] K.homology j →ₗ[S] ((extendScalars (algebraMap R S)).mapHomologicalComplex c |>.obj K).homology j`. -/
def complexHomologyBaseChange (K : HomologicalComplex (ModuleCat.{0} R) c) (j : ι) :
    S ⊗[R] K.homology j →ₗ[S]
      (((ModuleCat.extendScalars.{0, 0, 0} (algebraMap R S)).mapHomologicalComplex c).obj
        K).homology j :=
  let F := ModuleCat.extendScalars.{0, 0, 0} (algebraMap R S)
  let G := ModuleCat.restrictScalars.{0, 0, 0} (algebraMap R S)
  let adj := ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} (algebraMap R S)
  let hToRest : K.homology j ⟶ G.obj (((F.mapHomologicalComplex c).obj K).homology j) :=
    HomologicalComplex.homologyMap (extendUnitChain S K) j ≫
      ((((F.mapHomologicalComplex c).obj K).sc j).mapHomologyIso G).hom
  ((ModuleCat.extendScalarsAlgebraMapIso (S := S) (K.homology j)).inv ≫
    (adj.homEquiv _ _).symm hToRest).hom

private lemma extendUnitChain_f_apply (K : HomologicalComplex (ModuleCat.{0} R) c) (j : ι)
    (x : K.X j) :
    ((extendUnitChain S K).f j).hom x = (1 : S) ⊗ₜ[R, algebraMap R S] x :=
  rfl

/-- Evaluation of `complexHomologyBaseChange` on a pure tensor `s ⊗ [z]` of a cycle `z`. -/
lemma complexHomologyBaseChange_tmul_homologyπ (K : HomologicalComplex (ModuleCat.{0} R) c)
    (j : ι) (s : S) (z : K.cycles j) :
    let F := ModuleCat.extendScalars.{0, 0, 0} (algebraMap R S)
    let FK := (F.mapHomologicalComplex c).obj K
    complexHomologyBaseChange S K j (s ⊗ₜ[R] (K.homologyπ j).hom z) =
      (FK.homologyπ j).hom (FK.moduleCatCyclesMk (s ⊗ₜ[R, algebraMap R S] (K.iCycles j).hom z)
        (c.next j) rfl (by
          change (F.map (K.d j (c.next j))).hom (s ⊗ₜ[R, algebraMap R S] (K.iCycles j).hom z) = 0
          have h1 : (F.map (K.d j (c.next j))).hom (s ⊗ₜ[R, algebraMap R S] (K.iCycles j).hom z) =
              s ⊗ₜ[R, algebraMap R S] ((K.d j (c.next j)).hom ((K.iCycles j).hom z)) := rfl
          rw [h1, HomologicalComplex.moduleCat_d_iCycles_apply, TensorProduct.tmul_zero]; rfl)) := by
  let F := ModuleCat.extendScalars.{0, 0, 0} (algebraMap R S)
  let G := ModuleCat.restrictScalars.{0, 0, 0} (algebraMap R S)
  let adj := ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} (algebraMap R S)
  let FK := (F.mapHomologicalComplex c).obj K
  let hToRest : K.homology j ⟶ G.obj (FK.homology j) :=
    HomologicalComplex.homologyMap (extendUnitChain S K) j ≫ ((FK.sc j).mapHomologyIso G).hom
  have hsmul : complexHomologyBaseChange S K j (s ⊗ₜ[R] (K.homologyπ j).hom z) =
      s • (hToRest.hom ((K.homologyπ j).hom z)) := by
    have ht : s ⊗ₜ[R] (K.homologyπ j).hom z = s • ((1 : S) ⊗ₜ[R] (K.homologyπ j).hom z) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    rw [ht, map_smul]
    congr 1
    dsimp only [complexHomologyBaseChange, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
    have hadj : (((adj.homEquiv (K.homology j) (FK.homology j)).symm hToRest).hom)
        ((adj.unit.app (K.homology j)).hom ((K.homologyπ j).hom z)) =
        hToRest.hom ((K.homologyπ j).hom z) := by
      have h := congrArg (fun (φ : K.homology j ⟶ G.obj (FK.homology j)) ↦
          φ.hom ((K.homologyπ j).hom z))
        (adj.homEquiv_unit (K.homology j) (FK.homology j)
          ((adj.homEquiv (K.homology j) (FK.homology j)).symm hToRest))
      simp only [Equiv.apply_symm_apply, ModuleCat.hom_comp, LinearMap.comp_apply] at h
      exact h.symm
    exact hadj
  dsimp only
  rw [hsmul]
  have h1 : hToRest.hom ((K.homologyπ j).hom z) =
      (FK.homologyπ j).hom (FK.moduleCatCyclesMk
        ((1 : S) ⊗ₜ[R, algebraMap R S] (K.iCycles j).hom z) (c.next j) rfl (by
          change (F.map (K.d j (c.next j))).hom
            ((1 : S) ⊗ₜ[R, algebraMap R S] (K.iCycles j).hom z) = 0
          have h0 : (F.map (K.d j (c.next j))).hom
              ((1 : S) ⊗ₜ[R, algebraMap R S] (K.iCycles j).hom z) =
              (1 : S) ⊗ₜ[R, algebraMap R S] ((K.d j (c.next j)).hom ((K.iCycles j).hom z)) := rfl
          rw [h0, HomologicalComplex.moduleCat_d_iCycles_apply, TensorProduct.tmul_zero]; rfl)) := by
    dsimp only [hToRest]
    change (((FK.sc j).mapHomologyIso G).hom).hom
      ((HomologicalComplex.homologyMap (extendUnitChain S K) j).hom ((K.homologyπ j).hom z)) = _
    have hnat := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (extendUnitChain S K) j) z
    simp only [ConcreteCategory.comp_apply] at hnat
    have hnat' : (((FK.sc j).mapHomologyIso G).hom).hom
          ((HomologicalComplex.homologyMap (extendUnitChain S K) j).hom ((K.homologyπ j).hom z)) =
        (((FK.sc j).mapHomologyIso G).hom).hom
          ((((G.mapHomologicalComplex c).obj FK).homologyπ j).hom
            ((HomologicalComplex.cyclesMap (extendUnitChain S K) j).hom z)) :=
      congrArg (((FK.sc j).mapHomologyIso G).hom).hom hnat
    have hp := ConcreteCategory.congr_hom
      (ShortComplex.homologyπ_comp_mapHomologyIso_hom (FK.sc j) G)
      ((HomologicalComplex.cyclesMap (extendUnitChain S K) j).hom z)
    simp only [ConcreteCategory.comp_apply] at hp
    refine hnat'.trans (hp.trans (congrArg (FK.homologyπ j).hom ?_))
    apply FK.moduleCat_iCycles_injective j
    erw [HomologicalComplex.iCycles_moduleCatCyclesMk]
    have hci1 := ConcreteCategory.congr_hom (ShortComplex.mapCyclesIso_hom_iCycles (FK.sc j) G)
      ((HomologicalComplex.cyclesMap (extendUnitChain S K) j).hom z)
    have hci2 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (extendUnitChain S K) j) z
    simp only [ConcreteCategory.comp_apply] at hci1 hci2
    exact hci1.trans hci2
  rw [h1]
  change s • ((FK.homologyπ j).hom _) = _
  rw [← LinearMap.map_smul]
  congr 1
  apply FK.moduleCat_iCycles_injective j
  erw [LinearMap.map_smul, HomologicalComplex.iCycles_moduleCatCyclesMk,
    HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact (ModuleCat.ExtendScalars.smul_tmul (algebraMap R S) s (1 : S) ((K.iCycles j).hom z)).trans
    (by rw [mul_one]; rfl)

/-- Naturality of `complexHomologyBaseChange` in chain maps `φ : K ⟶ L`. -/
theorem complexHomologyBaseChange_naturality {K L : HomologicalComplex (ModuleCat.{0} R) c}
    (φ : K ⟶ L) (j : ι) :
    let F := ModuleCat.extendScalars.{0, 0, 0} (algebraMap R S)
    (HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map φ) j).hom.comp
        (complexHomologyBaseChange S K j) =
      (complexHomologyBaseChange S L j).comp
        ((HomologicalComplex.homologyMap φ j).hom.baseChange S) := by
  let F := ModuleCat.extendScalars.{0, 0, 0} (algebraMap R S)
  let FK := (F.mapHomologicalComplex c).obj K
  let FL := (F.mapHomologicalComplex c).obj L
  apply LinearMap.ext; intro x
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
  | tmul s h =>
    obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective j h
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul,
      HomologicalComplex.moduleCat_homologyMap_homologyπ]
    rw [complexHomologyBaseChange_tmul_homologyπ, complexHomologyBaseChange_tmul_homologyπ,
      HomologicalComplex.moduleCat_homologyMap_homologyπ]
    congr 1
    apply HomologicalComplex.moduleCat_iCycles_injective
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
    erw [HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
    rfl

/-- Compatibility of `complexHomologyBaseChange` with `HomologicalComplex.extend` along an
embedding of complex shapes. -/
theorem complexHomologyBaseChange_extend {ι' : Type*} {c' : ComplexShape ι'}
    (O : HomologicalComplex (ModuleCat.{0} R) c) (e : c.Embedding c')
    {j : ι} {j' : ι'} (hj : e.f j = j') :
    let F := ModuleCat.extendScalars.{0, 0, 0} (algebraMap R S)
    ((HomologicalComplex.homologyMap (HomologicalComplex.mapExtendIso F O e).hom j' ≫
        (((F.mapHomologicalComplex c).obj O).extendHomologyIso e hj).hom).hom).comp
        (complexHomologyBaseChange S (O.extend e) j') =
      (complexHomologyBaseChange S O j).comp
        ((O.extendHomologyIso e hj).hom.hom.baseChange S) := by
  let F := ModuleCat.extendScalars.{0, 0, 0} (algebraMap R S)
  let K := O.extend e
  let FK := (F.mapHomologicalComplex c').obj K
  let FO := (F.mapHomologicalComplex c).obj O
  apply LinearMap.ext; intro x
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
  | tmul s h =>
    obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective j' h
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul]
    have hK_ext : (O.extendHomologyIso e hj).hom.hom ((K.homologyπ j').hom z) =
        (O.homologyπ j).hom ((O.extendCyclesIso e hj).hom.hom z) :=
      ConcreteCategory.congr_hom (O.homologyπ_extendHomologyIso_hom e hj) z
    rw [hK_ext, complexHomologyBaseChange_tmul_homologyπ, complexHomologyBaseChange_tmul_homologyπ]
    let zFK : FK.cycles j' := FK.moduleCatCyclesMk
      (s ⊗ₜ[R, algebraMap R S] (K.iCycles j').hom z) (c'.next j') rfl (by
        change (F.map (K.d j' (c'.next j'))).hom (s ⊗ₜ[R, algebraMap R S] (K.iCycles j').hom z) = 0
        have h1 : (F.map (K.d j' (c'.next j'))).hom (s ⊗ₜ[R, algebraMap R S] (K.iCycles j').hom z) =
            s ⊗ₜ[R, algebraMap R S] ((K.d j' (c'.next j')).hom ((K.iCycles j').hom z)) := rfl
        rw [h1, HomologicalComplex.moduleCat_d_iCycles_apply, TensorProduct.tmul_zero]; rfl)
    change (FO.extendHomologyIso e hj).hom.hom
      ((HomologicalComplex.homologyMap (HomologicalComplex.mapExtendIso F O e).hom j').hom
        ((FK.homologyπ j').hom zFK)) = _
    rw [HomologicalComplex.moduleCat_homologyMap_homologyπ]
    have hFO_ext := ConcreteCategory.congr_hom (FO.homologyπ_extendHomologyIso_hom e hj)
      ((HomologicalComplex.cyclesMap (HomologicalComplex.mapExtendIso F O e).hom j').hom zFK)
    simp only [ConcreteCategory.comp_apply] at hFO_ext
    refine hFO_ext.trans (congrArg (FO.homologyπ j).hom ?_)
    apply HomologicalComplex.moduleCat_iCycles_injective
    have hi1 := ConcreteCategory.congr_hom (FO.extendCyclesIso_hom_iCycles e hj)
      ((HomologicalComplex.cyclesMap (HomologicalComplex.mapExtendIso F O e).hom j').hom zFK)
    simp only [ConcreteCategory.comp_apply] at hi1
    rw [hi1]
    change (FO.extendXIso e hj).hom.hom
      (((FO.extend e).iCycles j').hom
        ((HomologicalComplex.cyclesMap (HomologicalComplex.mapExtendIso F O e).hom j').hom zFK)) = _
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
    erw [HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
    have hme := ConcreteCategory.congr_hom (HomologicalComplex.mapExtendIso_hom_f F O e hj)
      (s ⊗ₜ[R, algebraMap R S] (K.iCycles j').hom z)
    erw [hme]
    have hinv : (FO.extendXIso e hj).hom.hom
        ((FO.extendXIso e hj).inv.hom
          ((F.map (O.extendXIso e hj).hom).hom (s ⊗ₜ[R, algebraMap R S] (K.iCycles j').hom z))) =
        (F.map (O.extendXIso e hj).hom).hom (s ⊗ₜ[R, algebraMap R S] (K.iCycles j').hom z) :=
      ConcreteCategory.congr_hom (FO.extendXIso e hj).inv_hom_id _
    change (FO.extendXIso e hj).hom.hom ((FO.extendXIso e hj).inv.hom _) = _
    erw [hinv]
    have hi2 := ConcreteCategory.congr_hom (O.extendCyclesIso_hom_iCycles e hj) z
    simp only [ConcreteCategory.comp_apply] at hi2
    rw [hi2]
    rfl

/-- Under Grauert's locally constant fiber homology dimension hypothesis over a reduced ring `R`,
the canonical map `complexHomologyBaseChange S K j : S ⊗[R] H_j(K) →ₗ[S] H_j(S ⊗_R K)` is
bijective for EVERY `R`-algebra `S`. -/
theorem bijective_complexHomologyBaseChange_of_isLocallyConstant [IsReduced R]
    (K : HomologicalComplex (ModuleCat.{0} R) c) {i j k : ι}
    (hi : c.prev j = i) (hk : c.next j = k)
    [Module.Finite R (K.X j)] [Module.Finite R (K.X k)] [Module.Projective R (K.X k)]
    (h : IsLocallyConstant fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
      ((((ModuleCat.extendScalars.{0, 0, 0}
        (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex c).obj K).homology j)) :
    Function.Bijective (complexHomologyBaseChange S K j) := by
  let F := ModuleCat.extendScalars.{0, 0, 0} (algebraMap R S)
  let FK := (F.mapHomologicalComplex c).obj K
  let eX (n : ι) := ModuleCat.extendScalarsAlgebraMapIso (S := S) (K.X n)
  let T : ShortComplex (ModuleCat.{0} S) :=
    ShortComplex.mk (ModuleCat.ofHom ((K.d i j).hom.baseChange S))
      (ModuleCat.ofHom ((K.d j k).hom.baseChange S)) (by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        induction x using TensorProduct.inductionOn with
        | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
        | tmul s m =>
          simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zero,
            LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.zero_apply]
          have h0 : (K.d j k).hom ((K.d i j).hom m) = 0 :=
            ConcreteCategory.congr_hom (K.d_comp_d i j k) m
          rw [h0, TensorProduct.tmul_zero])
  let E : FK.sc' i j k ≅ T :=
    ShortComplex.isoMk (eX i) (eX j) (eX k)
      (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (K.d i j)).symm
      (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (K.d j k)).symm
  let eK : K.homology j ≃ₗ[R]
      (LinearMap.ker (K.d j k).hom).map (LinearMap.range (K.d i j).hom).mkQ :=
    ((K.homologyIsoSc' i j k hi hk) ≪≫ (K.sc' i j k).moduleCatHomologyIso).toLinearEquiv ≪≫ₗ
      LinearMap.mapMkQKerEquiv _ _ _
  let eFK : FK.homology j ≃ₗ[S]
      (LinearMap.ker ((K.d j k).hom.baseChange S)).map
        (LinearMap.range ((K.d i j).hom.baseChange S)).mkQ :=
    (FK.homologyIsoSc' i j k hi hk ≪≫ ShortComplex.homologyMapIso E ≪≫
      T.moduleCatHomologyIso).toLinearEquiv ≪≫ₗ LinearMap.mapMkQKerEquiv _ _ _
  have hcomm : eFK.toLinearMap.comp (complexHomologyBaseChange S K j) =
      (LinearMap.homologyBaseChange S (K.d i j).hom (K.d j k).hom).comp
        (eK.baseChange R S _ _).toLinearMap := by
    apply LinearMap.ext; intro x
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
    | tmul s h =>
      obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective j h
      apply Subtype.ext
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.baseChange_tmul]
      rw [LinearMap.coe_homologyBaseChange_tmul]
      have heK : (eK ((K.homologyπ j).hom z) : K.X j ⧸ LinearMap.range (K.d i j).hom) =
          Submodule.Quotient.mk ((K.iCycles j).hom z) := by
        dsimp only [eK, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, Iso.trans_hom,
          ModuleCat.hom_comp, LinearMap.comp_apply]
        rw [K.moduleCatHomologyIso_homologyIsoSc'_homologyπ hi hk z]
        exact LinearMap.coe_mapMkQKerEquiv_mk _ _ _ _
      rw [heK, LinearMap.cokernelBaseChangeEquiv_tmul]
      rw [complexHomologyBaseChange_tmul_homologyπ]
      let z' : FK.cycles j := FK.moduleCatCyclesMk
        (s ⊗ₜ[R, algebraMap R S] (K.iCycles j).hom z) (c.next j) rfl (by
          change (F.map (K.d j (c.next j))).hom (s ⊗ₜ[R, algebraMap R S] (K.iCycles j).hom z) = 0
          have h1 : (F.map (K.d j (c.next j))).hom (s ⊗ₜ[R, algebraMap R S] (K.iCycles j).hom z) =
              s ⊗ₜ[R, algebraMap R S] ((K.d j (c.next j)).hom ((K.iCycles j).hom z)) := rfl
          rw [h1, HomologicalComplex.moduleCat_d_iCycles_apply, TensorProduct.tmul_zero]; rfl)
      change ((LinearMap.mapMkQKerEquiv _ _ _ (T.moduleCatHomologyIso.hom
        ((ShortComplex.homologyMap E.hom) ((FK.homologyIsoSc' i j k hi hk).hom
          ((FK.homologyπ j).hom z'))))).1 : (S ⊗[R] K.X j) ⧸ _) = _
      have hπ1 := ConcreteCategory.congr_hom (FK.π_homologyIsoSc'_hom i j k hi hk) z'
      have hπ2 := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality E.hom)
        ((FK.cyclesIsoSc' i j k hi hk).hom.hom z')
      have hπ3 := ConcreteCategory.congr_hom (T.π_moduleCatCyclesIso_hom)
        ((ShortComplex.cyclesMap E.hom).hom ((FK.cyclesIsoSc' i j k hi hk).hom.hom z'))
      simp only [ConcreteCategory.comp_apply] at hπ1 hπ2 hπ3
      have hz'i : (T.moduleCatCyclesIso.hom.hom
          ((ShortComplex.cyclesMap E.hom).hom ((FK.cyclesIsoSc' i j k hi hk).hom.hom z'))).1 =
          s ⊗ₜ[R] (K.iCycles j).hom z := by
        have h1 := ConcreteCategory.congr_hom T.moduleCatCyclesIso_hom_i
          ((ShortComplex.cyclesMap E.hom).hom ((FK.cyclesIsoSc' i j k hi hk).hom.hom z'))
        have h2 := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i E.hom)
          ((FK.cyclesIsoSc' i j k hi hk).hom.hom z')
        have h3 := ConcreteCategory.congr_hom (FK.cyclesIsoSc'_hom_iCycles i j k hi hk) z'
        simp only [ConcreteCategory.comp_apply] at h1 h2 h3
        refine h1.trans (h2.trans ?_)
        change (eX j).hom.hom ((FK.sc' i j k).iCycles.hom ((FK.cyclesIsoSc' i j k hi hk).hom.hom z')) = _
        rw [h3]
        change (eX j).hom.hom ((FK.iCycles j).hom z') = _
        erw [HomologicalComplex.iCycles_moduleCatCyclesMk]
        exact ModuleCat.extendScalarsAlgebraMapIso_hom_tmul (K.X j) s ((K.iCycles j).hom z)
      rw [hπ1]
      erw [hπ2, hπ3]
      change ((LinearMap.mapMkQKerEquiv _ _ _ (Submodule.Quotient.mk _)).1 : _) = _
      rw [LinearMap.coe_mapMkQKerEquiv_mk]
      exact congrArg Submodule.Quotient.mk hz'i
  have hbij : Function.Bijective (LinearMap.homologyBaseChange S (K.d i j).hom (K.d j k).hom) :=
    LinearMap.homologyBaseChange_bijective_of_isLocallyConstant_finrank_fiber_homology S
      K.hom_d_comp_hom_d (K.isLocallyConstant_finrank_fiber_homology_of_isLocallyConstant hi hk h)
  have hR : Function.Bijective (eFK.toLinearMap.comp (complexHomologyBaseChange S K j)) := by
    rw [hcomm]; exact hbij.comp (eK.baseChange R S _ _).bijective
  exact (eFK.bijective.of_comp_iff' (complexHomologyBaseChange S K j)).mp hR

end ComplexHomologyBaseChange

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
