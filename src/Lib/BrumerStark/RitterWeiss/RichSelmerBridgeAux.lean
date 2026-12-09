module

public import Lib.BrumerStark.RitterWeiss.RichDefs
public import TauCeti.NumberTheory.LocalField.UnitFiltration.ValuationSequence
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Auxiliary Exactness and Splitting Lemmas for `RichSelmerBridge`
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AdicCompletionExtension Pointwise

namespace Lib.BrumerStark.RitterWeiss

attribute [local instance] instMulDistribMulActionSmoothIdelesAux

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

omit [IsGalois F H] in
lemma smoothSUnits_to_ideleClass_apply (S' T : Finset (HeightOneSpectrum (𝓞 F)))
    (u : (smoothSUnitsRep F H S' T).V) :
    (smoothIdelesToIdeleClassAux F H S' T).hom ((smoothSUnitsToSmoothIdelesAux F H S' T).hom u) =
      Additive.ofMul ((IdeleGroup.unitEmbedding (𝓞 H) H u.toMul.1 : IdeleGroup (𝓞 H) H) :
        IdeleClassGroup (𝓞 H) H) := by
  rw [smoothIdelesToIdeleClassAux]
  erw [Rep.hom_comp, LinearMap.comp_apply, idelesToIdeleClass_hom_apply]; rfl

omit [IsGalois F H] in
lemma smoothSUnits_to_ideleClass_zero (S' T : Finset (HeightOneSpectrum (𝓞 F))) :
    smoothSUnitsToSmoothIdelesAux F H S' T ≫ smoothIdelesToIdeleClassAux F H S' T = 0 := by
  refine Rep.hom_ext <| DFunLike.ext _ _ fun u ↦ ?_
  rw [rep_hom_comp_apply, smoothSUnits_to_ideleClass_apply]
  exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).2 ⟨u.toMul.1, rfl⟩)

omit [IsGalois F H] in
lemma smoothSUnits_ideleClass_shortExact
    (S' T : Finset (HeightOneSpectrum (𝓞 F))) (hray : rayClassSubgroupS F H S' T = ⊤) :
    (ShortComplex.mk (smoothSUnitsToSmoothIdelesAux F H S' T)
      (smoothIdelesToIdeleClassAux F H S' T)
      (smoothSUnits_to_ideleClass_zero F H S' T)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ((Rep.exact_iff_function_exact _).2 fun x ↦ ?_)
    ((Rep.mono_iff_injective _).2 fun a b hab ↦ ?_)
    ((Rep.epi_iff_surjective _).2 (smoothIdelesToIdeleClassAux_surjective_of_rayClassSubgroupS
      F H S' T hray))
  · refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · have hx' : (smoothIdelesToIdeleClassAux F H S' T).hom x = 0 := hx
      rw [smoothIdelesToIdeleClassAux] at hx'
      erw [Rep.hom_comp, LinearMap.comp_apply, idelesToIdeleClass_hom_apply] at hx'
      have hx0 : (((Rep.toAdditive x).toMul : IdeleGroup (𝓞 H) H) : IdeleClassGroup (𝓞 H) H) = 1 :=
        congrArg Additive.toMul hx'
      obtain ⟨a, ha1, hax⟩ := (mem_principalSubgroup_iff_exists_mem_unit_of_mem_sIdeles
        (Rep.toAdditive x).toMul.2.1).1 ((QuotientGroup.eq_one_iff _).1 hx0)
      have ha2 : a ∈ smoothUnits F H T := mem_congruenceSubgroup.mpr
        (unitEmbedding_mem_ideleCongrOneSubgroup_iff.mp (hax.symm ▸ (Rep.toAdditive x).toMul.2.2))
      exact ⟨Additive.ofMul ⟨a, ha1, ha2⟩,
        Rep.toAdditive.injective (Additive.toMul.injective (Subtype.ext hax))⟩
    · rw [← ha, ← rep_hom_comp_apply, smoothSUnits_to_ideleClass_zero]; rfl
  · exact Additive.toMul.injective <| Subtype.ext <| Units.map_injective
      (AdeleRing.algebraMap_injective (𝓞 H) H)
      (congrArg (fun z : (smoothIdelesRepAux F H S' T).V ↦
        ((Rep.toAdditive z).toMul : IdeleGroup (𝓞 H) H)) hab)

open Classical in
def smoothWLocToW'Loc (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (i : InfinitePlace F ⊕ S') :
    smoothWLoc F H S S' wInf wFin i ⟶ smoothWLoc F H S' S' wInf wFin i :=
  match i with
  | .inl _ => 𝟙 _
  | .inr v =>
      letI := (wFin v.1).2
      if hv : v.1 ∈ S then eqToHom (by simp [smoothWLoc, hv, v.2])
      else
        (eqToHom (by simp [smoothWLoc, hv])) ≫
          (Rep.resFunctor (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)).map
            (localUnramifiedQuotProj (F := F) (H := H) v.1 (wFin v.1).1) ≫
          (eqToHom (by simp [smoothWLoc, v.2]))

def smoothWToW' (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    smoothW F H S S' wInf wFin ⟶ smoothW F H S' S' wInf wFin :=
  Rep.piMap fun i ↦
    (Rep.coindFunctor ℤ (placeDecomp F H S' wInf wFin i).subtype).map
      (smoothWLocToW'Loc F H S S' wInf wFin i)

lemma smoothVLocToWLoc_comp_wLocToW'Loc (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (i : InfinitePlace F ⊕ S') :
    smoothVLocToWLoc F H S S' wInf wFin i ≫ smoothWLocToW'Loc F H S S' wInf wFin i =
      smoothVLocToWLoc F H S' S' wInf wFin i := by
  classical
  cases i with
  | inl v => dsimp only [smoothVLocToWLoc, smoothWLocToW'Loc]; erw [Category.comp_id]
  | inr v =>
    have := (wFin v.1).2
    by_cases hv : v.1 ∈ S
    · simp only [smoothVLocToWLoc, smoothWLocToW'Loc, hv, v.2, ↓reduceDIte, Category.assoc,
        eqToHom_trans]
    · simp only [smoothVLocToWLoc, smoothWLocToW'Loc, hv, v.2, ↓reduceDIte, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have hπ : cokernel.π (localIntegralUnitsToSplitting (F := F) (H := H) v.1 (wFin v.1).1) ≫
          localUnramifiedQuotProj (F := F) (H := H) v.1 (wFin v.1).1 =
          Rep.splittingModuleProj _ _ := cokernel.π_desc _ _ _
      have hres : Rep.resMap (v.1.decompositionHom (wFin v.1).1)
            (cokernel.π (localIntegralUnitsToSplitting (F := F) (H := H) v.1 (wFin v.1).1)) ≫
          Rep.resMap (v.1.decompositionHom (wFin v.1).1)
            (localUnramifiedQuotProj (F := F) (H := H) v.1 (wFin v.1).1) =
          Rep.resMap (v.1.decompositionHom (wFin v.1).1) (Rep.splittingModuleProj _ _) := by
        refine Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ ?_
        rw [← hπ]; rfl
      rw [← Category.assoc]
      erw [hres]

lemma richVToW_comp_smoothWToW' (S T S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    richVToW F H S T S' wInf wFin ≫ smoothWToW' F H S S' wInf wFin =
      richVToW F H S' T S' wInf wFin := by
  dsimp only [richVToW, richV0ToW, smoothWToW']
  rw [Category.assoc]
  congr 1
  refine Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ funext fun i ↦ ?_
  rw [rep_hom_comp_apply, Rep.piMap_hom_apply, Rep.piMap_hom_apply, Rep.piMap_hom_apply]
  change ((Rep.coindFunctor ℤ (placeDecomp F H S' wInf wFin i).subtype).map
      (smoothVLocToWLoc F H S S' wInf wFin i) ≫
    (Rep.coindFunctor ℤ (placeDecomp F H S' wInf wFin i).subtype).map
      (smoothWLocToW'Loc F H S S' wInf wFin i)).hom (x i) = _
  rw [← Functor.map_comp, smoothVLocToWLoc_comp_wLocToW'Loc]

lemma smoothWToW'_comp_θW' (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    smoothWToW' F H S S' wInf wFin ≫ smoothθW F H S' S' wInf wFin =
      smoothθW F H S S' wInf wFin := by
  classical
  dsimp only [smoothWToW', smoothθW, sumPi]
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Category.assoc, Rep.piMap_piProj, Category.assoc, coindCounit_precomp]
  congr 2
  cases i with
  | inl v => dsimp only [smoothWLocToW'Loc]; erw [Category.id_comp]; rfl
  | inr v =>
    have := (wFin v.1).2
    by_cases hv : v.1 ∈ S
    · simp [smoothWLocToW'Loc, smoothθWLoc, hv, v.2]
    · simp only [smoothWLocToW'Loc, smoothθWLoc, hv, v.2, ↓reduceDIte, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

lemma augIdeal_free (G : Type) [Group G] :
    Module.Free ℤ (Rep.augmentationIdeal ℤ G).V :=
  Module.Free.of_injective_of_projective_of_isPrincipalIdealRing
    (Rep.augmentationι ℤ G).hom.toLinearMap
    ((Rep.mono_iff_injective (Rep.augmentationι ℤ G)).1 inferInstance)

lemma exists_kernel_retraction_of_epi_of_free
    {G : Type} [Group G] {A B : Rep ℤ G} (f : A ⟶ B) [Epi f] (hfree : Module.Free ℤ B.V) :
    ∃ r : A.V →+ (kernel f).V, ∀ x, r ((kernel.ι f).hom x) = x := by
  have : Module.Free ℤ B.V := hfree
  have : Module.Projective ℤ B.V := Module.Projective.of_basis (Module.Free.chooseBasis ℤ B.V)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.hom.toLinearMap .id
    ((Rep.epi_iff_surjective f).1 inferInstance)
  have hex (a : A.V) : f.hom a = 0 ↔ ∃ x : (kernel f).V, (kernel.ι f).hom x = a :=
    (Rep.exact_iff_function_exact (ShortComplex.kernelSequence f)).1
      (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f)) a
  choose sec hsec using fun a (ha : f.hom a = 0) ↦ (hex a).mp ha
  have hinj : Function.Injective (kernel.ι f).hom :=
    (Rep.mono_iff_injective (kernel.ι f)).1 inferInstance
  let rFun (a : A.V) : (kernel f).V := sec (a - s (f.hom a)) (by
    have h1 : f.hom (s (f.hom a)) = f.hom a := LinearMap.congr_fun hs (f.hom a)
    rw [map_sub, h1, sub_self])
  have hfr (a : A.V) : (kernel.ι f).hom (rFun a) = a - s (f.hom a) := hsec _ _
  refine ⟨⟨⟨rFun, hinj (by
      change (kernel.ι f).hom (rFun 0) = (kernel.ι f).hom 0
      rw [hfr, map_zero, map_zero, sub_self, map_zero])⟩,
    fun a₁ a₂ ↦ hinj (by
      change (kernel.ι f).hom (rFun (a₁ + a₂)) = (kernel.ι f).hom (rFun a₁ + rFun a₂)
      rw [map_add, hfr, hfr, hfr, map_add, map_add]; abel)⟩,
    fun x ↦ hinj ?_⟩
  change (kernel.ι f).hom (rFun ((kernel.ι f).hom x)) = (kernel.ι f).hom x
  rw [hfr, (hex ((kernel.ι f).hom x)).mpr ⟨x, rfl⟩, map_zero, sub_zero]

omit [IsGalois F H] in
lemma placeOrd_eq_unitsValuationHom
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) [w.asIdeal.LiesOver v.asIdeal]
    (u : Hˣ) :
    (unitsValuationHom (v.adicCompletion F) (w.adicCompletion H)).hom
      (Additive.ofMul (Units.map (algebraMap H (w.adicCompletion H)).toMonoidHom u)) =
      placeOrd w u := by
  erw [unitsValuationHom_apply]
  change (normalizedValuation (w.adicCompletion H)
    (Units.map (algebraMap H (w.adicCompletion H)).toMonoidHom u)).toAdd = placeOrd w u
  have hv : Valued.v (algebraMap H (w.adicCompletion H) (u : H)) = w.valuation H (u : H) :=
    w.valuedAdicCompletion_eq_valuation' (u : H)
  have h1 : ((normalizedValuation (w.adicCompletion H)
      (Units.map (algebraMap H (w.adicCompletion H)).toMonoidHom u) : Multiplicative ℤ) :
        WithZero (Multiplicative ℤ)) = WithZero.exp (placeOrd w u) := by
    rw [← normalizedValuationWithZero_coe]
    change normalizedValuationWithZero (w.adicCompletion H)
      (algebraMap H (w.adicCompletion H) (u : H)) = _
    rw [HeightOneSpectrum.normalizedValuationWithZero_adicCompletion, hv, placeOrd,
      WithZero.exp_neg, WithZero.exp_log (by simp)]
  have h2 : ((normalizedValuation (w.adicCompletion H)
      (Units.map (algebraMap H (w.adicCompletion H)).toMonoidHom u) : Multiplicative ℤ) :
        WithZero (Multiplicative ℤ)) =
      WithZero.exp (normalizedValuation (w.adicCompletion H)
        (Units.map (algebraMap H (w.adicCompletion H)).toMonoidHom u)).toAdd := by
    rw [WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
  exact WithZero.exp_injective (h2.symm.trans h1)

lemma localUnramifiedQuot_j_splitting
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) [w.asIdeal.LiesOver v.asIdeal] :
    ∃ (j : Rep.trivial ℤ (w.adicCompletion H ≃ₐ[v.adicCompletion F] w.adicCompletion H) ℤ ⟶
        localUnramifiedQuotient (F := F) (H := H) v w)
      (r : (localUnramifiedQuotient (F := F) (H := H) v w).V →+ ℤ),
      unitsValuationHom (v.adicCompletion F) (w.adicCompletion H) ≫ j =
        Rep.splittingModuleIncl (localUnitsRep (F := F) (H := H) v w)
          (localFundamentalClass (F := F) (H := H) v w) ≫
        cokernel.π (localIntegralUnitsToSplitting (F := F) (H := H) v w) ∧
      r (j.hom 1) = 1 := by
  let Kv := v.adicCompletion F
  let Lw := w.adicCompletion H
  let πW := cokernel.π (localIntegralUnitsToSplitting (F := F) (H := H) v w)
  have hVS := unitsValuationSequence_shortExact Kv Lw
  rw [unitsValuationSequence_def] at hVS
  have := hVS.epi_g
  let j₀ : localUnitsRep (F := F) (H := H) v w ⟶ localUnramifiedQuotient (F := F) (H := H) v w :=
    Rep.splittingModuleIncl _ _ ≫ πW
  have hj₀ : (ShortComplex.mk (unitFiltrationZeroIncl Kv Lw) (unitsValuationHom Kv Lw)
      (unitFiltrationZeroIncl_comp_unitsValuationHom Kv Lw)).f ≫ j₀ = 0 := by
    change unitFiltrationZeroIncl Kv Lw ≫ Rep.splittingModuleIncl _ _ ≫ πW = 0
    rw [← Category.assoc]
    exact cokernel.condition (localIntegralUnitsToSplitting (F := F) (H := H) v w)
  let j := hVS.exact.desc j₀ hj₀
  have hj_comp : unitsValuationHom Kv Lw ≫ j = j₀ := hVS.exact.g_desc j₀ hj₀
  have hj_inj : Function.Injective j.hom := (injective_iff_map_eq_zero _).2 fun c hc ↦ by
    obtain ⟨a, ha⟩ := (Rep.epi_iff_surjective (unitsValuationHom Kv Lw)).1 hVS.epi_g c
    have ha' : πW.hom ((Rep.splittingModuleIncl _ _).hom a) = 0 := by
      have h1 := ConcreteCategory.congr_hom hj_comp a
      rw [← ConcreteCategory.comp_apply]
      change j₀.hom a = 0
      rw [← h1, ConcreteCategory.comp_apply, ha, hc]
    obtain ⟨z, hz⟩ := ((Rep.exact_iff_function_exact _).1
      (localUnramifiedQuotSES_shortExact (F := F) (H := H) v w).exact _).1 ha'
    rw [← ha, Rep.splittingModuleIncl_injective _ _ hz.symm, unitsValuationHom_eq_zero_iff]
    exact (unitFiltrationZeroIncl_apply Kv Lw z).symm ▸ z.toMul.property
  have hSpl := Rep.splittingModuleSES_shortExact (localUnitsRep (F := F) (H := H) v w)
    (localFundamentalClass (F := F) (H := H) v w)
  rw [Rep.splittingModuleSES_def] at hSpl
  have : Epi (localUnramifiedQuotProj (F := F) (H := H) v w) :=
    have : Epi (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v w)
        (localFundamentalClass (F := F) (H := H) v w)) := hSpl.epi_g
    epi_of_epi_fac (cokernel.π_desc (localIntegralUnitsToSplitting (F := F) (H := H) v w) _ _)
  have hπα : πW ≫ localUnramifiedQuotProj (F := F) (H := H) v w =
      Rep.splittingModuleProj _ _ := cokernel.π_desc _ _ _
  have hfree : Module.Free ℤ (Rep.augmentationIdeal ℤ (Lw ≃ₐ[Kv] Lw)).V :=
    augIdeal_free (Lw ≃ₐ[Kv] Lw)
  have : Module.Projective ℤ (Rep.augmentationIdeal ℤ (Lw ≃ₐ[Kv] Lw)).V :=
    Module.Projective.of_basis (Module.Free.chooseBasis ℤ _)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (localUnramifiedQuotProj (F := F) (H := H) v w).hom.toLinearMap .id
    ((Rep.epi_iff_surjective _).1 inferInstance)
  have hex_j (x : (localUnramifiedQuotient (F := F) (H := H) v w).V) :
      (localUnramifiedQuotProj (F := F) (H := H) v w).hom x = 0 ↔ ∃ c : ℤ, j.hom c = x := by
    refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := (Rep.epi_iff_surjective πW).1 inferInstance x
      have hy : (Rep.splittingModuleProj _ _).hom y = 0 := by
        change (πW ≫ localUnramifiedQuotProj (F := F) (H := H) v w).hom y = 0 at hx
        rwa [hπα] at hx
      obtain ⟨a, ha⟩ := ((Rep.exact_iff_function_exact _).1 hSpl.exact y).1 hy
      exact ⟨(unitsValuationHom Kv Lw).hom a, by
        have h1 := ConcreteCategory.congr_hom hj_comp a
        rw [ConcreteCategory.comp_apply] at h1
        exact h1.trans (congrArg πW.hom ha)⟩
    · rw [← hc]
      change (j ≫ localUnramifiedQuotProj (F := F) (H := H) v w).hom c = 0
      have hjα : j ≫ localUnramifiedQuotProj (F := F) (H := H) v w = 0 :=
        (cancel_epi (unitsValuationHom Kv Lw)).1 (by
          rw [← Category.assoc, hj_comp, comp_zero]
          change Rep.splittingModuleIncl _ _ ≫ πW ≫ localUnramifiedQuotProj v w = 0
          rw [hπα, Rep.splittingModuleIncl_comp_splittingModuleProj])
      rw [hjα]; rfl
  choose sec hsec using fun x (hx : (localUnramifiedQuotProj (F := F) (H := H) v w).hom x = 0) ↦
    (hex_j x).mp hx
  let rFun (x : (localUnramifiedQuotient (F := F) (H := H) v w).V) : ℤ :=
    sec (x - s ((localUnramifiedQuotProj (F := F) (H := H) v w).hom x)) (by
      have h1 := LinearMap.congr_fun hs ((localUnramifiedQuotProj (F := F) (H := H) v w).hom x)
      rw [map_sub]; exact sub_eq_zero.mpr h1.symm)
  have hfr (x) : j.hom (rFun x) = x - s ((localUnramifiedQuotProj (F := F) (H := H) v w).hom x) :=
    hsec _ _
  let r : (localUnramifiedQuotient (F := F) (H := H) v w).V →+ ℤ :=
    ⟨⟨rFun, hj_inj (by
        change j.hom (rFun 0) = j.hom 0
        rw [hfr, map_zero, map_zero, sub_self, map_zero])⟩,
      fun x₁ x₂ ↦ hj_inj (by
        change j.hom (rFun (x₁ + x₂)) = j.hom (rFun x₁ + rFun x₂)
        rw [map_add, hfr, hfr, hfr, map_add, map_add]; abel)⟩
  refine ⟨j, r, hj_comp, hj_inj ?_⟩
  change j.hom (rFun (j.hom 1)) = j.hom 1
  rw [hfr, (hex_j (j.hom 1)).mpr ⟨1, rfl⟩, map_zero, sub_zero]

lemma snake_kernel_shortExact_rep {G : Type} [Group G]
    {U' J' V W' C O Δ : Rep ℤ G}
    {uToJ : U' ⟶ J'} {jToC : J' ⟶ C} (huJC : uToJ ≫ jToC = 0)
    (hSE_uJC : (ShortComplex.mk uToJ jToC huJC).ShortExact)
    {jToV : J' ⟶ V} {vToW : V ⟶ W'} (hjVW : jToV ≫ vToW = 0)
    (hSE_JVW : (ShortComplex.mk jToV vToW hjVW).ShortExact)
    {incl : C ⟶ O} {proj : O ⟶ Δ} (hCO : incl ≫ proj = 0)
    (hSE_C : (ShortComplex.mk incl proj hCO).ShortExact)
    (θ : V ⟶ O) (θW : W' ⟶ Δ)
    (hcommJ : jToV ≫ θ = jToC ≫ incl)
    (hcommW : vToW ≫ θW = θ ≫ proj)
    (u'ToKer : U' ⟶ kernel θ) (hu'ToKer : u'ToKer ≫ kernel.ι θ = uToJ ≫ jToV)
    (kerToW' : kernel θ ⟶ kernel θW) (hkerToW' : kerToW' ≫ kernel.ι θW = kernel.ι θ ≫ vToW)
    (hcomp : u'ToKer ≫ kerToW' = 0) :
    (ShortComplex.mk u'ToKer kerToW' hcomp).ShortExact := by
  have hinj_ιθ : Function.Injective (kernel.ι θ).hom :=
    (Rep.mono_iff_injective (kernel.ι θ)).1 inferInstance
  have hinj_ιW : Function.Injective (kernel.ι θW).hom :=
    (Rep.mono_iff_injective (kernel.ι θW)).1 inferInstance
  refine ShortComplex.ShortExact.mk' ((Rep.exact_iff_function_exact _).2 fun x ↦ ?_)
    ((Rep.mono_iff_injective _).2 fun a b hab ↦ ?_)
    ((Rep.epi_iff_surjective _).2 fun w' ↦ ?_)
  · refine ⟨fun hx ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · have hxW : vToW.hom ((kernel.ι θ).hom x) = 0 := by
        have h1 := congrArg (kernel.ι θW).hom hx
        rw [map_zero, ← rep_hom_comp_apply, hkerToW', rep_hom_comp_apply] at h1
        exact h1
      obtain ⟨j, hj⟩ := ((Rep.exact_iff_function_exact _).1 hSE_JVW.exact _).1 hxW
      have hjC : incl.hom (jToC.hom j) = 0 := by
        rw [← rep_hom_comp_apply, ← hcommJ, rep_hom_comp_apply, hj, ← rep_hom_comp_apply,
          kernel.condition]; rfl
      have hjC0 : jToC.hom j = 0 :=
        (Rep.mono_iff_injective incl).1 hSE_C.mono_f (hjC.trans (map_zero incl.hom).symm)
      obtain ⟨u, hu⟩ := ((Rep.exact_iff_function_exact _).1 hSE_uJC.exact j).1 hjC0
      refine ⟨u, hinj_ιθ ?_⟩
      rw [← rep_hom_comp_apply, hu'ToKer, rep_hom_comp_apply, hu, hj]
    · rw [← hu, ← rep_hom_comp_apply, hcomp]; rfl
  · have hab' : (u'ToKer ≫ kernel.ι θ).hom a = (u'ToKer ≫ kernel.ι θ).hom b :=
      congrArg (kernel.ι θ).hom hab
    rw [hu'ToKer] at hab'
    exact (Rep.mono_iff_injective uToJ).1 hSE_uJC.mono_f
      ((Rep.mono_iff_injective jToV).1 hSE_JVW.mono_f hab')
  · obtain ⟨v, hv⟩ := (Rep.epi_iff_surjective vToW).1 hSE_JVW.epi_g ((kernel.ι θW).hom w')
    have hθv : proj.hom (θ.hom v) = 0 := by
      rw [← rep_hom_comp_apply, ← hcommW, rep_hom_comp_apply, hv, ← rep_hom_comp_apply,
        kernel.condition]; rfl
    obtain ⟨c, hc⟩ := ((Rep.exact_iff_function_exact _).1 hSE_C.exact _).1 hθv
    obtain ⟨j, hj⟩ := (Rep.epi_iff_surjective jToC).1 hSE_uJC.epi_g c
    have hv_ker : θ.hom (v - jToV.hom j) = 0 := by
      rw [map_sub, ← rep_hom_comp_apply, hcommJ, rep_hom_comp_apply, hj, hc, sub_self]
    obtain ⟨x, hx⟩ := ((Rep.exact_iff_function_exact (ShortComplex.kernelSequence θ)).1
      (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel θ)) (v - jToV.hom j)).1 hv_ker
    refine ⟨x, hinj_ιW ?_⟩
    erw [← rep_hom_comp_apply, hkerToW', rep_hom_comp_apply]
    have h0 : vToW.hom (jToV.hom j) = 0 :=
      congrArg (fun f : J' ⟶ W' ↦ f.hom j) hjVW
    rw [show (kernel.ι θ).hom x = v - jToV.hom j from hx, map_sub, hv, h0, sub_zero]

end Lib.BrumerStark.RitterWeiss
