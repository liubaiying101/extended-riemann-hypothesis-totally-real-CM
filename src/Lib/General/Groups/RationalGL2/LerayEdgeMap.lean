module

public import Lib.General.Groups.RationalGL2.InductionCofree
public import Lib.General.Groups.RationalGL2.LerayLowDeg
public import Lib.General.Groups.RationalGL2.RationalModules
import Lib.General.Groups.RationalGL2.LerayDegZero
import Lib.General.Groups.RationalGL2.RightDerivedLES
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma

/-!
# Leray edge map `Hⁿ(GL₂, Ind(M)) ⟶ Hⁿ(B, M)` and acyclicity criterion
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

private lemma resBCochains_naturality {V W : GL2Mod R} (f : V ⟶ W) (n : ℕ) :
    resBCochains R W n ∘ₗ TauCeti.Comodule.Cohomology.cochainsMap f n =
      TauCeti.Comodule.Cohomology.cochainsMap ((resB R).map f) n ∘ₗ resBCochains R V n := by
  induction n with
  | zero =>
    rw [TauCeti.Comodule.Cohomology.cochainsMap_zero, TauCeti.Comodule.Cohomology.cochainsMap_zero]
    rfl
  | succ n ih =>
    rw [TauCeti.Comodule.Cohomology.cochainsMap_succ, TauCeti.Comodule.Cohomology.cochainsMap_succ]
    refine TensorProduct.ext' fun x h ↦ ?_
    simp only [LinearMap.comp_apply, resBCochains, TensorProduct.map_tmul]
    have ihx := LinearMap.congr_fun ih x
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at ihx
    exact congrArg (· ⊗ₜ[R] (gl2ToB R).hom h) ihx

private lemma resBCochainComplexMap_naturality {V W : GL2Mod R} (f : V ⟶ W) :
    (TauCeti.Comodule.Cohomology.cochainComplexFunctor R (OGL2 R)).map f ≫
        resBCochainComplexMap R W =
      resBCochainComplexMap R V ≫
        (TauCeti.Comodule.Cohomology.cochainComplexFunctor R (OB R)).map ((resB R).map f) := by
  ext n : 1
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    TauCeti.Comodule.Cohomology.cochainComplexMap_f,
    TauCeti.Comodule.Cohomology.cochainComplexMap_f]
  apply ModuleCat.hom_ext
  erw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
  exact resBCochains_naturality R f n

private lemma resBCohomology_naturality {V W : GL2Mod R} (f : V ⟶ W) (n : ℕ) :
    (gl2CohomologyFunctor R n).map f ≫ resBCohomology R W n =
      resBCohomology R V n ≫ (borelCohomologyFunctor R n).map ((resB R).map f) := by
  dsimp only [gl2CohomologyFunctor, borelCohomologyFunctor,
    TauCeti.Comodule.Cohomology.cohomologyFunctor, Functor.comp_map, resBCohomology]
  erw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    resBCochainComplexMap_naturality]
  rfl

noncomputable def edgeMap (M : BMod R) (n : ℕ) :
    gl2Cohomology R ((indBToGL2 R).obj M) n ⟶ borelCohomology R M n :=
  resBCohomology R ((indBToGL2 R).obj M) n ≫
    (borelCohomologyFunctor R n).map ((frobeniusReciprocity R).counit.app M)

private lemma edgeMap_naturality {M N : BMod R} (f : M ⟶ N) (n : ℕ) :
    (gl2CohomologyFunctor R n).map ((indBToGL2 R).map f) ≫ edgeMap R N n =
      edgeMap R M n ≫ (borelCohomologyFunctor R n).map f := by
  dsimp only [edgeMap]
  erw [← Category.assoc, resBCohomology_naturality, Category.assoc,
    ← (borelCohomologyFunctor R n).map_comp, (frobeniusReciprocity R).counit.naturality,
    (borelCohomologyFunctor R n).map_comp, Category.assoc]
  rfl

lemma resBCohomology_eq_map_unit_comp_edge (V : GL2Mod R) (n : ℕ) :
    resBCohomology R V n =
      (gl2CohomologyFunctor R n).map ((frobeniusReciprocity R).unit.app V) ≫
        edgeMap R ((resB R).obj V) n := by
  dsimp only [edgeMap]
  erw [← Category.assoc, resBCohomology_naturality, Category.assoc,
    ← (borelCohomologyFunctor R n).map_comp,
    (frobeniusReciprocity R).left_triangle_components V, (borelCohomologyFunctor R n).map_id,
    Category.comp_id]
  rfl

private lemma isIso_edgeMap_zero (M : BMod R) : IsIso (edgeMap R M 0) := by
  have hcomp : (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R)
        ((indBToGL2 R).obj M)).inv ≫
      edgeMap R M 0 ≫ (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OB R) M).hom =
      (fixedIndIso R).hom.app M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    apply Subtype.ext
    have hinv := (TauCeti.Comodule.Cohomology.homologyπ_cocyclesMk_zero
      (R := R) (H := OGL2 R) (M := (indBToGL2 R).obj M) t).symm
    have hπnat := congrArg (fun φ : _ ⟶ _ ↦ (ModuleCat.Hom.hom φ)
        (TauCeti.Comodule.Cohomology.cocyclesMk (n := 0) (t.1 : (indBToGL2 R).obj M)
          (TauCeti.Comodule.Cohomology.d_zero_eq_zero_of_mem_fixedSubcomodule t.2)))
      (HomologicalComplex.homologyπ_naturality
        (resBCochainComplexMap R ((indBToGL2 R).obj M)) 0)
    have hpi : (HomologicalComplex.homologyMap (resBCochainComplexMap R ((indBToGL2 R).obj M)) 0).hom
          ((TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R)
            ((indBToGL2 R).obj M)).inv.hom t) =
        ((TauCeti.Comodule.Cohomology.cochainComplex R (OB R)
          ((resB R).obj ((indBToGL2 R).obj M))).homologyπ 0).hom
          ((HomologicalComplex.cyclesMap (resBCochainComplexMap R ((indBToGL2 R).obj M)) 0).hom
            (TauCeti.Comodule.Cohomology.cocyclesMk (n := 0) (t.1 : (indBToGL2 R).obj M)
              (TauCeti.Comodule.Cohomology.d_zero_eq_zero_of_mem_fixedSubcomodule t.2))) := by
      rw [hinv]; exact hπnat
    have h0 : ((TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OB R)
          ((resB R).obj ((indBToGL2 R).obj M))).hom.hom
        ((resBCohomology R ((indBToGL2 R).obj M) 0).hom
          ((TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R)
            ((indBToGL2 R).obj M)).inv.hom t))).1 = t.1 := by
      have h1 : ((TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OB R)
            ((resB R).obj ((indBToGL2 R).obj M))).hom.hom
          ((resBCohomology R ((indBToGL2 R).obj M) 0).hom
            ((TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R)
              ((indBToGL2 R).obj M)).inv.hom t))).1 =
          (((TauCeti.Comodule.Cohomology.cochainComplex R (OB R)
            ((resB R).obj ((indBToGL2 R).obj M))).iCycles 0).hom
            ((HomologicalComplex.cyclesMap (resBCochainComplexMap R ((indBToGL2 R).obj M)) 0).hom
              (TauCeti.Comodule.Cohomology.cocyclesMk (n := 0) (t.1 : (indBToGL2 R).obj M)
                (TauCeti.Comodule.Cohomology.d_zero_eq_zero_of_mem_fixedSubcomodule t.2)))) := by
        erw [hpi, TauCeti.Comodule.Cohomology.coe_cohomologyZeroIso_hom_homologyπ]
      have h2 : (((TauCeti.Comodule.Cohomology.cochainComplex R (OB R)
            ((resB R).obj ((indBToGL2 R).obj M))).iCycles 0).hom
            ((HomologicalComplex.cyclesMap (resBCochainComplexMap R ((indBToGL2 R).obj M)) 0).hom
              (TauCeti.Comodule.Cohomology.cocyclesMk (n := 0) (t.1 : (indBToGL2 R).obj M)
                (TauCeti.Comodule.Cohomology.d_zero_eq_zero_of_mem_fixedSubcomodule t.2)))) = t.1 := by
        erw [← LinearMap.comp_apply, ← ModuleCat.hom_comp]
        rw [HomologicalComplex.cyclesMap_i]
        erw [ModuleCat.hom_comp, LinearMap.comp_apply, TauCeti.Comodule.Cohomology.iCycles_cocyclesMk]
      exact h1.trans h2
    have hcounit := congrArg (fun φ : _ ⟶ _ ↦ (ModuleCat.Hom.hom φ)
        ((resBCohomology R ((indBToGL2 R).obj M) 0).hom
          ((TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R)
            ((indBToGL2 R).obj M)).inv.hom t)))
      (TauCeti.Comodule.Cohomology.homologyMap_comp_cohomologyZeroIso_hom
        (R := R) (H := OB R) ((frobeniusReciprocity R).counit.app M))
    have hL : (((TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R)
          ((indBToGL2 R).obj M)).inv ≫ edgeMap R M 0 ≫
          (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OB R) M).hom).hom t).1 =
        ((frobeniusReciprocity R).counit.app M) (t.1 : (indBToGL2 R).obj M) := by
      have hsub := congrArg (fun z : TauCeti.Comodule.fixedSubcomodule R (OB R) M ↦ (z : M))
        hcounit
      have hL1 : (((TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R)
            ((indBToGL2 R).obj M)).inv ≫ edgeMap R M 0 ≫
            (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OB R) M).hom).hom t).1 =
          ((ModuleCat.Hom.hom (ModuleCat.ofHom
            (TauCeti.Comodule.Hom.fixedMap ((frobeniusReciprocity R).counit.app M))))
            ((TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OB R)
              ((resB R).obj ((indBToGL2 R).obj M))).hom.hom
              ((resBCohomology R ((indBToGL2 R).obj M) 0).hom
                ((TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R)
                  ((indBToGL2 R).obj M)).inv.hom t)))).1 := by
        erw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
        exact hsub
      refine hL1.trans ?_
      rw [ModuleCat.hom_ofHom, TauCeti.Comodule.Hom.fixedMap_apply]
      exact congrArg ((frobeniusReciprocity R).counit.app M) h0
    have hR : (((fixedIndIso R).hom.app M).hom t).1 =
        ((frobeniusReciprocity R).counit.app M) (t.1 : (indBToGL2 R).obj M) := by
      change TauCeti.Comodule.cofreeCounit R (OGL2 R) M t.1.1 = _
      rw [frobeniusReciprocity, TauCeti.ComoduleCat.inducedAdjunction_counit_app]
      erw [TauCeti.Comodule.inducedEval_apply]
    exact hL.trans hR.symm
  have hiso : IsIso ((TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R)
      ((indBToGL2 R).obj M)).inv ≫ edgeMap R M 0 ≫
      (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OB R) M).hom) := by
    rw [hcomp]
    exact inferInstanceAs (IsIso ((fixedIndIso R).app M).hom)
  have h1 : IsIso (edgeMap R M 0 ≫
      (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OB R) M).hom) :=
    IsIso.of_isIso_comp_left (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R)
      ((indBToGL2 R).obj M)).inv _
  exact IsIso.of_isIso_comp_right (edgeMap R M 0)
    (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OB R) M).hom

private lemma shortExact_map_resB {S : ShortComplex (GL2Mod R)} (hS : S.ShortExact) :
    (S.map (resB R)).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · exact TauCeti.ComoduleCat.shortComplex_exact _
      (S.comoduleCat_exact_iff_function_exact.1 hS.exact)
  · exact (forget₂ (BMod R) (ModuleCat.{u} R)).mono_of_mono_map
      ((ModuleCat.mono_iff_injective _).mpr hS.comoduleCat_injective_f)
  · exact (forget₂ (BMod R) (ModuleCat.{u} R)).epi_of_epi_map
      ((ModuleCat.epi_iff_surjective _).mpr hS.comoduleCat_surjective_g)

private lemma edgeMap_comp_δ {S : ShortComplex (BMod R)} (hS : S.ShortExact)
    (hSG : (S.map (indBToGL2 R)).ShortExact) (n : ℕ) :
    TauCeti.Comodule.Cohomology.δ hSG n (n + 1) rfl ≫ edgeMap R S.X₁ (n + 1) =
      edgeMap R S.X₃ n ≫ TauCeti.Comodule.Cohomology.δ hS n (n + 1) rfl := by
  let SG := S.map (indBToGL2 R)
  have hSGr : (SG.map (resB R)).ShortExact := shortExact_map_resB R hSG
  let φRes : SG.map (TauCeti.Comodule.Cohomology.cochainComplexFunctor R (OGL2 R)) ⟶
      (SG.map (resB R)).map (TauCeti.Comodule.Cohomology.cochainComplexFunctor R (OB R)) :=
    { τ₁ := resBCochainComplexMap R SG.X₁
      τ₂ := resBCochainComplexMap R SG.X₂
      τ₃ := resBCochainComplexMap R SG.X₃
      comm₁₂ := (resBCochainComplexMap_naturality R SG.f).symm
      comm₂₃ := (resBCochainComplexMap_naturality R SG.g).symm }
  have hδ₁ : TauCeti.Comodule.Cohomology.δ hSG n (n + 1) rfl ≫ resBCohomology R SG.X₁ (n + 1) =
      resBCohomology R SG.X₃ n ≫ TauCeti.Comodule.Cohomology.δ hSGr n (n + 1) rfl :=
    HomologicalComplex.HomologySequence.δ_naturality φRes
      (TauCeti.Comodule.Cohomology.map_cochainComplexFunctor_shortExact hSG)
      (TauCeti.Comodule.Cohomology.map_cochainComplexFunctor_shortExact hSGr) n (n + 1) rfl
  let φCou : SG.map (resB R) ⟶ S :=
    { τ₁ := (frobeniusReciprocity R).counit.app S.X₁
      τ₂ := (frobeniusReciprocity R).counit.app S.X₂
      τ₃ := (frobeniusReciprocity R).counit.app S.X₃
      comm₁₂ := ((frobeniusReciprocity R).counit.naturality S.f).symm
      comm₂₃ := ((frobeniusReciprocity R).counit.naturality S.g).symm }
  have hδ₂ := TauCeti.Comodule.Cohomology.δ_naturality hSGr hS φCou n (n + 1) rfl
  dsimp only [edgeMap]
  erw [← Category.assoc, hδ₁, Category.assoc, hδ₂, ← Category.assoc]

lemma isIso_edgeMap_of_acyclic : ∀ (n : ℕ) (M : BMod R),
    (∀ k, 0 < k → Limits.IsZero ((rightDerivedInd R k).obj M)) → IsIso (edgeMap R M n)
  | 0, M, _ => isIso_edgeMap_zero R M
  | n + 1, M, hA => by
    let I := CategoryTheory.Injective.under M
    let ι : M ⟶ I := CategoryTheory.Injective.ι M
    let Q := Limits.cokernel ι
    let π : I ⟶ Q := Limits.cokernel.π ι
    let S : ShortComplex (BMod R) := ShortComplex.mk ι π (Limits.cokernel.condition ι)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (Limits.cokernelIsCokernel ι)
        mono_f := inferInstance
        epi_g := inferInstance }
    have hSG : (S.map (indBToGL2 R)).ShortExact :=
      map_shortExact_of_isZero_rightDerived_one (indBToGL2 R) hS (hA 1 (by omega))
    have hAQ : ∀ k, 0 < k → Limits.IsZero ((rightDerivedInd R k).obj Q) := fun k hk ↦ by
      obtain ⟨δ, _, _, hex3, _⟩ := exists_rightDerived_connecting (indBToGL2 R) hS k
      have hZI : Limits.IsZero ((rightDerivedInd R k).obj I) := by
        cases k with
        | zero => omega
        | succ m => exact Functor.isZero_rightDerived_obj_injective_succ (indBToGL2 R) m I
      have hZM : Limits.IsZero ((rightDerivedInd R (k + 1)).obj M) := hA (k + 1) (by omega)
      have hepi : Epi ((rightDerivedInd R k).map S.g) :=
        (ShortComplex.exact_iff_epi _ (hZM.eq_of_tgt δ 0)).1 hex3
      have hzero : (rightDerivedInd R k).map S.g = 0 := hZI.eq_of_src _ _
      have h1 : 𝟙 ((rightDerivedInd R k).obj Q) = 0 := by
        rw [← cancel_epi ((rightDerivedInd R k).map S.g), hzero, Limits.comp_zero, Limits.zero_comp]
      exact ⟨fun _ ↦ ⟨⟨0⟩, fun g ↦ by rw [← Category.id_comp g, h1, Limits.zero_comp]; rfl⟩,
        fun _ ↦ ⟨⟨0⟩, fun g ↦ by rw [← Category.comp_id g, h1, Limits.comp_zero]; rfl⟩⟩
    have : IsIso (edgeMap R Q n) := isIso_edgeMap_of_acyclic n Q hAQ
    have hcomm := edgeMap_comp_δ R hS hSG n
    have : Injective ((indBToGL2 R).obj I) := indBToGL2_preserves_injectives R I
    cases n with
    | zero =>
      have : IsIso (edgeMap R I 0) := isIso_edgeMap_zero R I
      have hZI₁ : Limits.IsZero (gl2Cohomology R ((indBToGL2 R).obj I) 1) :=
        isZero_cohomology_injective_succ R (OGL2 R) ((indBToGL2 R).obj I) 0
      have hZB₁ : Limits.IsZero (borelCohomology R I 1) :=
        isZero_cohomology_injective_succ R (OB R) I 0
      have : Epi (TauCeti.Comodule.Cohomology.δ hSG 0 1 rfl) :=
        TauCeti.Comodule.Cohomology.epi_δ_of_isZero hSG 0 hZI₁
      have : Epi (TauCeti.Comodule.Cohomology.δ hS 0 1 rfl) :=
        TauCeti.Comodule.Cohomology.epi_δ_of_isZero hS 0 hZB₁
      have hExG := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (TauCeti.Comodule.Cohomology.mapShortComplex₃_exact hSG (i := 0) (j := 1) rfl)
      have hExB := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (TauCeti.Comodule.Cohomology.mapShortComplex₃_exact hS (i := 0) (j := 1) rfl)
      have hInj : Function.Injective (edgeMap R M 1).hom := by
        rw [injective_iff_map_eq_zero]
        intro z hz
        obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
          (inferInstance : Epi (TauCeti.Comodule.Cohomology.δ hSG 0 1 rfl)) z
        have hcomm_x : (edgeMap R M 1).hom ((TauCeti.Comodule.Cohomology.δ hSG 0 1 rfl).hom x) =
            (TauCeti.Comodule.Cohomology.δ hS 0 1 rfl).hom ((edgeMap R Q 0).hom x) :=
          congrArg (fun φ ↦ ModuleCat.Hom.hom φ x) hcomm
        have hδx : (TauCeti.Comodule.Cohomology.δ hS 0 1 rfl).hom ((edgeMap R Q 0).hom x) = 0 :=
          hcomm_x.symm.trans hz
        obtain ⟨w, hw⟩ := (hExB _).mp hδx
        obtain ⟨u, hu⟩ := (ModuleCat.epi_iff_surjective _).mp
          (inferInstance : Epi (edgeMap R I 0)) w
        have hnat := edgeMap_naturality R π 0
        have hnat_u : (edgeMap R Q 0).hom
              (((gl2CohomologyFunctor R 0).map ((indBToGL2 R).map π)).hom u) =
            ((borelCohomologyFunctor R 0).map π).hom ((edgeMap R I 0).hom u) :=
          congrArg (fun φ ↦ ModuleCat.Hom.hom φ u) hnat
        have heq : (edgeMap R Q 0).hom
            (((gl2CohomologyFunctor R 0).map ((indBToGL2 R).map π)).hom u) =
            (edgeMap R Q 0).hom x := by
          erw [hnat_u, hu, hw]
        have hx : ((gl2CohomologyFunctor R 0).map ((indBToGL2 R).map π)).hom u = x :=
          (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (edgeMap R Q 0)) heq
        rw [← hx]
        exact (hExG _).mpr ⟨u, rfl⟩
      have hSurj : Function.Surjective (edgeMap R M 1).hom := fun y ↦ by
        obtain ⟨q, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
          (inferInstance : Epi (TauCeti.Comodule.Cohomology.δ hS 0 1 rfl)) y
        obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
          (inferInstance : Epi (edgeMap R Q 0)) q
        refine ⟨(TauCeti.Comodule.Cohomology.δ hSG 0 1 rfl).hom x, ?_⟩
        exact congrArg (fun φ ↦ ModuleCat.Hom.hom φ x) hcomm
      have : Mono (edgeMap R M 1) := (ModuleCat.mono_iff_injective _).mpr hInj
      have : Epi (edgeMap R M 1) := (ModuleCat.epi_iff_surjective _).mpr hSurj
      exact isIso_of_mono_of_epi _
    | succ k =>
      have : IsIso (TauCeti.Comodule.Cohomology.δ hSG (k + 1) (k + 2) rfl) :=
        TauCeti.Comodule.Cohomology.isIso_δ_of_isZero hSG (k + 1)
          (isZero_cohomology_injective_succ R (OGL2 R) ((indBToGL2 R).obj I) k)
          (isZero_cohomology_injective_succ R (OGL2 R) ((indBToGL2 R).obj I) (k + 1))
      have : IsIso (TauCeti.Comodule.Cohomology.δ hS (k + 1) (k + 2) rfl) :=
        TauCeti.Comodule.Cohomology.isIso_δ_of_isZero hS (k + 1)
          (isZero_cohomology_injective_succ R (OB R) I k)
          (isZero_cohomology_injective_succ R (OB R) I (k + 1))
      have hiso : IsIso (TauCeti.Comodule.Cohomology.δ hSG (k + 1) (k + 2) rfl ≫
          edgeMap R M (k + 2)) := by
        erw [hcomm]; infer_instance
      exact IsIso.of_isIso_comp_left
        (TauCeti.Comodule.Cohomology.δ hSG (k + 1) (k + 2) rfl) (edgeMap R M (k + 2))


end RationalGL2
