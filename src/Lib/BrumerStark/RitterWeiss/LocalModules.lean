module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.ClassFormation
public import TauCeti.NumberTheory.ClassFieldTheory.Local.ClassFormation
public import TauCeti.NumberTheory.ClassFieldTheory.UnitsLayer
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.DecompositionGroup
public import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.SplittingModule
import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
import TauCeti.NumberTheory.LocalField.UnitFiltration.Unramified
import TauCeti.RepresentationTheory.Homological.TateCohomology.SplittingModule

/-!
# Local Ritter–Weiss Modules `V_w` and Unramified Quotients `W_w ≅ ℤ[G_w]`

For a finite Galois extension `H / F` of number fields and a place `w ∣ v` (finite or infinite):

* `localFundamentalClass` and `infiniteLocalFundamentalClass`: the local fundamental classes
  `u_{H_w/F_v} ∈ H²(Gal(H_w/F_v), H_wˣ)` from TauCeti's local and archimedean class formations.
* `isZero_tateCohomology_res_localIntegralUnits`: subgroup cohomological triviality of `𝒪_{H_w}ˣ`
  at unramified finite places.
* `localSplittingModule` (`V_w`) and `infiniteLocalSplittingModule`: the local splitting modules
  `Rep.splittingModule H_wˣ u_{H_w/F_v}` and their cohomological triviality.
* `localUnramifiedQuotient` (`W_w = V_w / 𝒪_{H_w}ˣ`) and the isomorphism `W_w ≅ ℤ[G_w]`
  identifying `W_w → ΔG_w` with multiplication by `Frob_w - 1` at unramified finite places
  (Dasgupta–Kakde, Appendix A, eqs. (130)–(131), (141)).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory
open scoped NumberField AdicCompletionExtension Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.RitterWeiss

section LocalModules

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

/-- Finite-place local units `H_wˣ` as a `Rep ℤ Gal(H_w/F_v)`. -/
abbrev localUnitsRep (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [w.asIdeal.LiesOver v.asIdeal] :
    Rep ℤ (w.adicCompletion H ≃ₐ[v.adicCompletion F] w.adicCompletion H) :=
  Rep.ofMulDistribMulAction
    (w.adicCompletion H ≃ₐ[v.adicCompletion F] w.adicCompletion H)
    (w.adicCompletion H)ˣ

/-- Finite-place local integral units `𝒪_{H_w}ˣ` as a `Rep ℤ Gal(H_w/F_v)`. -/
abbrev localIntegralUnitsRep (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [w.asIdeal.LiesOver v.asIdeal] :
    Rep ℤ (w.adicCompletion H ≃ₐ[v.adicCompletion F] w.adicCompletion H) :=
  Rep.ofMulDistribMulAction
    (w.adicCompletion H ≃ₐ[v.adicCompletion F] w.adicCompletion H)
    (unitFiltration (w.adicCompletion H) 0)

/-- The local fundamental class `u_{H_w/F_v} ∈ H²(Gal(H_w/F_v), H_wˣ)` at a finite place. -/
def localFundamentalClass (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [w.asIdeal.LiesOver v.asIdeal] :
    groupCohomology (localUnitsRep (F := F) (H := H) v w) 2 :=
  let Kv := v.adicCompletion F
  let Lw := w.adicCompletion H
  let ι : Lw →ₐ[Kv] SeparableClosure Kv := IsSepClosed.lift
  let L := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup Kv Lw)
  layerCohomologyEquiv ι 2 ((localClassFormation Kv).fundamentalClass L)

/-- Archimedean local units `H_wˣ` as a `Rep ℤ Gal(H_w/F_v)`. -/
abbrev infiniteLocalUnitsRep (v : InfinitePlace F) (w : InfinitePlace H) [w.LiesOver v] :
    Rep ℤ (w.Completion ≃ₐ[v.Completion] w.Completion) :=
  Rep.ofMulDistribMulAction (w.Completion ≃ₐ[v.Completion] w.Completion) w.Completionˣ

/-- The archimedean local fundamental class `u_{H_w/F_v} ∈ H²(Gal(H_w/F_v), H_wˣ)`. -/
def infiniteLocalFundamentalClass (v : InfinitePlace F) (w : InfinitePlace H) [w.LiesOver v] :
    groupCohomology (infiniteLocalUnitsRep (F := F) (H := H) v w) 2 :=
  have : IsGalois v.Completion w.Completion := NumberField.InfinitePlace.isGalois_completion v w
  let ι : w.Completion →ₐ[v.Completion] SeparableClosure v.Completion := IsSepClosed.lift
  let L := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup v.Completion w.Completion)
  layerCohomologyEquiv ι 2 ((infiniteClassFormation v).fundamentalClass L)

/-- Subgroup cohomological triviality of unramified local integral units `𝒪_{H_w}ˣ`. -/
theorem isZero_tateCohomology_res_localIntegralUnits
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [w.asIdeal.LiesOver v.asIdeal] [Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal]
    (S : Subgroup (w.adicCompletion H ≃ₐ[v.adicCompletion F] w.adicCompletion H)) [Fintype S] (n : ℤ) :
    IsZero (tateCohomology (Rep.res S.subtype (localIntegralUnitsRep (F := F) (H := H) v w)) n) := by
  let _ := ‹IsGalois F H›; let Kv := v.adicCompletion F; let Lw := w.adicCompletion H; have : IsUnramified Kv Lw := HeightOneSpectrum.isUnramified_adicCompletion_of_isUnramifiedAt v w
  let E := IntermediateField.fixedField S; let _ := finiteIntermediateFieldValuativeRel Kv Lw E; let _ := finiteIntermediateFieldTopology Kv Lw E
  have := finiteIntermediateField_valuativeExtension Kv Lw E; have := finiteIntermediateField_isNonarchimedeanLocalField Kv Lw E; have := IsUnramified.tower_top Kv E Lw
  let e : S ≃* (Lw ≃ₐ[E] Lw) := (MulEquiv.subgroupCongr (IntermediateField.fixingSubgroup_fixedField (H := S))).symm.trans E.fixingSubgroupEquiv
  let e' : (Rep.res S.subtype (localIntegralUnitsRep (F := F) (H := H) v w)).V ≃ₗ[ℤ] (Rep.ofMulDistribMulAction (Lw ≃ₐ[E] Lw) (unitFiltration Lw 0)).V := LinearEquiv.refl ℤ _
  have he : (Rep.res S.subtype (localIntegralUnitsRep (F := F) (H := H) v w)).ρ.IsIntertwiningMap
      ((Rep.ofMulDistribMulAction (Lw ≃ₐ[E] Lw) (unitFiltration Lw 0)).ρ.comp (e : S →* Lw ≃ₐ[E] Lw)) (e' : _ →ₗ[ℤ] _) :=
    ⟨fun _ _ ↦ Rep.toAdditive.injective (Additive.toMul.injective (Subtype.ext (Units.ext rfl)))⟩
  exact (TauCeti.TateCohomology.isZero_tateCohomology_unitFiltration_zero_of_isUnramified (K := E) (L := Lw) n).of_iso (TauCeti.TateCohomology.mapIso he n)

/-- The local Ritter–Weiss splitting module `V_w := Rep.splittingModule H_wˣ u_{H_w/F_v}` at a
finite place `w ∣ v`, fitting in `0 → H_wˣ → V_w → ΔG_w → 0`. -/
abbrev localSplittingModule (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [w.asIdeal.LiesOver v.asIdeal] : Rep ℤ (w.adicCompletion H ≃ₐ[v.adicCompletion F] w.adicCompletion H) :=
  Rep.splittingModule (localUnitsRep (F := F) (H := H) v w) (localFundamentalClass (F := F) (H := H) v w)

/-- The archimedean local splitting module `V_w := Rep.splittingModule H_wˣ u_{H_w/F_v}` at an
infinite place `w ∣ v`. -/
abbrev infiniteLocalSplittingModule (v : InfinitePlace F) (w : InfinitePlace H) [w.LiesOver v] :
    Rep ℤ (w.Completion ≃ₐ[v.Completion] w.Completion) :=
  Rep.splittingModule (infiniteLocalUnitsRep (F := F) (H := H) v w) (infiniteLocalFundamentalClass (F := F) (H := H) v w)

private theorem isZero_splitting {K M : Type} [Field K] [Field M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    (cf : ClassFormation (unitsFormation K)) (ι : M →ₐ[K] SeparableClosure K)
    (u : groupCohomology (Rep.ofMulDistribMulAction (M ≃ₐ[K] M) Mˣ) 2)
    (hu : u = layerCohomologyEquiv ι 2 (cf.fundamentalClass (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K M))))
    (S : Subgroup (M ≃ₐ[K] M)) [Fintype S] (n : ℤ) :
    IsZero (tateCohomology (Rep.res S.subtype (Rep.splittingModule (Rep.ofMulDistribMulAction (M ≃ₐ[K] M) Mˣ) u)) n) := by
  let A := Rep.ofMulDistribMulAction (M ≃ₐ[K] M) Mˣ
  have hsub (T : Subgroup (M ≃ₐ[K] M)) : IsZero (groupCohomology (Rep.res T.subtype A) 1) ∧
      (∀ x, ∃ r : ℤ, r • groupCohomology.map T.subtype (𝟙 (Rep.res T.subtype A)) 2 u = x) ∧
      Finite (ℤ ⧸ Ideal.span {(Nat.card T : ℤ)}) ∧ Nat.card (groupCohomology (Rep.res T.subtype A) 2) = Nat.card (ℤ ⧸ Ideal.span {(Nat.card T : ℤ)}) := by
    let L := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K M); let H' : Subgroup L.Gal := T.comap (layerGalEquiv ι).toMonoidHom; let R := L.subgroupRestriction H'
    let e₀ : H' ≃* T := ⟨⟨fun x ↦ ⟨layerGalEquiv ι x.1, x.2⟩, fun y ↦ ⟨(layerGalEquiv ι).symm y.1, by simp [H']⟩,
      fun _ ↦ Subtype.ext ((layerGalEquiv ι).symm_apply_apply _), fun _ ↦ Subtype.ext ((layerGalEquiv ι).apply_symm_apply _)⟩, fun _ _ ↦ Subtype.ext (map_mul _ _ _)⟩
    let eT : (L.subgroupLayer H').Gal ≃* T := (L.subgroupGalEquiv H').trans e₀
    have heT (γ) : T.subtype (eT γ) = layerGalEquiv ι (R.galHom γ) := congrArg (layerGalEquiv ι) (L.subgroupGalEquiv_apply_coe H' γ)
    have heT_symm (y : T) : R.galHom (eT.symm y) = (layerGalEquiv ι).symm (T.subtype y) := (layerGalEquiv ι).injective (by rw [← heT, eT.apply_symm_apply, (layerGalEquiv ι).apply_symm_apply])
    let eR : ((L.subgroupLayer H').rep (unitsFormation K)).V ≃ₗ[ℤ] (L.rep (unitsFormation K)).V :=
      { toLinearMap := (R.repIso (unitsFormation K)).hom.hom.toLinearMap, invFun := (R.repIso (unitsFormation K)).inv.hom,
        left_inv := ConcreteCategory.congr_hom (R.repIso (unitsFormation K)).hom_inv_id, right_inv := ConcreteCategory.congr_hom (R.repIso (unitsFormation K)).inv_hom_id }
    let e' : ((L.subgroupLayer H').rep (unitsFormation K)).V ≃ₗ[ℤ] (Rep.res T.subtype A).V := eR.trans (layerCoefficientEquiv ι)
    have he' (γ : (L.subgroupLayer H').Gal) : (e' : _ →ₗ[ℤ] _) ∘ₗ ((L.subgroupLayer H').rep (unitsFormation K)).ρ γ = (Rep.res T.subtype A).ρ (eT γ) ∘ₗ (e' : _ →ₗ[ℤ] _) := by
      ext x; have hrep := Rep.hom_comm_apply (R.repIso (unitsFormation K)).hom γ x
      change eR (((L.subgroupLayer H').rep (unitsFormation K)).ρ γ x) = (L.rep (unitsFormation K)).ρ (R.galHom γ) (eR x) at hrep
      change layerCoefficientEquiv ι (eR (((L.subgroupLayer H').rep (unitsFormation K)).ρ γ x)) = A.ρ (T.subtype (eT γ)) (layerCoefficientEquiv ι (eR x)); rw [hrep, layerCoefficientEquiv_ρ, heT]
    let Φ (m : ℕ) := groupCohomology.mapIso eT e' he' m
    have hres : (Φ 2).hom (R.cohomologyRes (unitsFormation K) 2 (cf.fundamentalClass L)) = groupCohomology.map T.subtype (𝟙 (Rep.res T.subtype A)) 2 u := by
      rw [hu, groupCohomology.mapIso_hom, R.cohomologyRes_def, layerCohomologyEquiv_apply, ← ConcreteCategory.comp_apply, ← groupCohomology.map_comp, ← ConcreteCategory.comp_apply, ← groupCohomology.map_comp]
      refine ConcreteCategory.congr_hom (groupCohomology.map_congr (MonoidHom.ext heT_symm) ?_ 2) _
      ext x; exact (congrArg (layerCoefficientEquiv ι) (ConcreteCategory.congr_hom (R.repIso (unitsFormation K)).inv_hom_id x) : e' ((R.repIso (unitsFormation K)).inv.hom x) = _).trans (layerCoefficientHom_apply ι x).symm
    have := cf.h1_subgroupLayer L H'; have : Subsingleton (groupCohomology (Rep.res T.subtype A) 1) := (Φ 1).toLinearEquiv.toEquiv.symm.subsingleton
    have : Finite T := Subgroup.instFiniteSubtypeMem T; have : NeZero (Nat.card T) := ⟨Nat.card_pos.ne'⟩
    refine ⟨ModuleCat.isZero_of_subsingleton _, fun x ↦ ?_, Finite.of_equiv _ (Int.quotientSpanNatEquivZMod (Nat.card T)).toEquiv.symm, ?_⟩
    · obtain ⟨r, hr⟩ := cf.fundamentalClass_restrict_generates L H' ((Φ 2).inv x); have hrx := congrArg (Φ 2).hom hr; rw [Iso.inv_hom_id_apply, map_zsmul, hres] at hrx; exact ⟨r, hrx.symm⟩
    · rw [← Nat.card_congr (Φ 2).toLinearEquiv.toEquiv, cf.card_H2_subgroupLayer L H', Nat.card_congr e₀.toEquiv, Nat.card_congr (Int.quotientSpanNatEquivZMod (Nat.card T)).toEquiv, Nat.card_zmod]
  exact TauCeti.TateCohomology.isZero_res_splittingModule _ u (fun _ _ T _ ↦ (hsub T).1)
    (fun _ _ T _ x ↦ ((hsub T).2.1 x).imp fun r hr ↦ (int_smul_eq_zsmul _ r _).trans hr) (fun _ _ T _ ↦ (hsub T).2.2.1) (fun _ _ T _ ↦ (hsub T).2.2.2) S n

/-- Cohomological triviality of `V_w` at a finite place `w ∣ v`. -/
theorem isZero_tateCohomology_res_localSplittingModule
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) [w.asIdeal.LiesOver v.asIdeal]
    (S : Subgroup (w.adicCompletion H ≃ₐ[v.adicCompletion F] w.adicCompletion H)) [Fintype S] (n : ℤ) :
    IsZero (tateCohomology (Rep.res S.subtype (localSplittingModule (F := F) (H := H) v w)) n) :=
  isZero_splitting (localClassFormation (v.adicCompletion F)) IsSepClosed.lift _ rfl S n

/-- Cohomological triviality of `V_w` at an infinite place `w ∣ v`. -/
theorem isZero_tateCohomology_res_infiniteLocalSplittingModule
    (v : InfinitePlace F) (w : InfinitePlace H) [w.LiesOver v]
    (S : Subgroup (w.Completion ≃ₐ[v.Completion] w.Completion)) [Fintype S] (n : ℤ) :
    IsZero (tateCohomology (Rep.res S.subtype (infiniteLocalSplittingModule (F := F) (H := H) v w)) n) :=
  let _ := ‹NumberField F›; let _ := ‹NumberField H›; let _ := ‹IsGalois F H›
  have : IsGalois v.Completion w.Completion := NumberField.InfinitePlace.isGalois_completion v w
  isZero_splitting (infiniteClassFormation v) IsSepClosed.lift _ rfl S n

/-- Inclusion `𝒪_{H_w}ˣ ⟶ V_w` of local integral units into the local splitting module. -/
def localIntegralUnitsToSplitting (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [w.asIdeal.LiesOver v.asIdeal] :
    localIntegralUnitsRep (F := F) (H := H) v w ⟶ localSplittingModule (F := F) (H := H) v w :=
  unitFiltrationZeroIncl (v.adicCompletion F) (w.adicCompletion H) ≫
    Rep.splittingModuleIncl (localUnitsRep (F := F) (H := H) v w) (localFundamentalClass (F := F) (H := H) v w)

/-- The local quotient module `W_w := V_w / 𝒪_{H_w}ˣ` (DK Appendix A, eq. (131)). -/
def localUnramifiedQuotient (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [w.asIdeal.LiesOver v.asIdeal] : Rep ℤ (w.adicCompletion H ≃ₐ[v.adicCompletion F] w.adicCompletion H) :=
  cokernel (localIntegralUnitsToSplitting (F := F) (H := H) v w)

/-- The induced surjection `α_w : W_w ⟶ ΔG_w` (DK Appendix A, eq. (140)). -/
def localUnramifiedQuotProj (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [w.asIdeal.LiesOver v.asIdeal] :
    localUnramifiedQuotient (F := F) (H := H) v w ⟶
      Rep.augmentationIdeal ℤ (w.adicCompletion H ≃ₐ[v.adicCompletion F] w.adicCompletion H) :=
  cokernel.desc (localIntegralUnitsToSplitting (F := F) (H := H) v w) (Rep.splittingModuleProj _ _)
    (by rw [localIntegralUnitsToSplitting, Category.assoc, Rep.splittingModuleIncl_comp_splittingModuleProj, comp_zero])

/-- Short exactness of `0 → 𝒪_{H_w}ˣ → V_w → W_w → 0` (DK eq. (131)). -/
theorem localUnramifiedQuotSES_shortExact
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) [w.asIdeal.LiesOver v.asIdeal] :
    (ShortComplex.mk (localIntegralUnitsToSplitting (F := F) (H := H) v w)
      (cokernel.π (localIntegralUnitsToSplitting (F := F) (H := H) v w)) (cokernel.condition _)).ShortExact :=
  have := (Rep.mono_iff_injective _).2 (unitFiltrationZeroIncl_injective (v.adicCompletion F) (w.adicCompletion H))
  have := (Rep.mono_iff_injective _).2 (Rep.splittingModuleIncl_injective
    (localUnitsRep (F := F) (H := H) v w) (localFundamentalClass (F := F) (H := H) v w))
  { exact := ShortComplex.cokernelSequence_exact _, mono_f := mono_comp _ _, epi_g := inferInstance }

/-- At an unramified finite place `w ∣ v`, `W_w` is cohomologically trivial. -/
theorem isZero_tateCohomology_res_localUnramifiedQuotient
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [w.asIdeal.LiesOver v.asIdeal] [Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal]
    (S : Subgroup (w.adicCompletion H ≃ₐ[v.adicCompletion F] w.adicCompletion H)) [Fintype S] (n : ℤ) :
    IsZero (tateCohomology (Rep.res S.subtype (localUnramifiedQuotient (F := F) (H := H) v w)) n) :=
  TauCeti.TateCohomology.isZero_X₃_of_isZero_X₂_of_isZero_X₁
    ((Rep.shortExact_res S.subtype).2 (localUnramifiedQuotSES_shortExact (F := F) (H := H) v w)) n (n + 1) rfl
    (isZero_tateCohomology_res_localSplittingModule (F := F) (H := H) v w S n)
    (isZero_tateCohomology_res_localIntegralUnits (F := F) (H := H) v w S (n + 1))

private def localUnramifiedQuotπ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [w.asIdeal.LiesOver v.asIdeal] : localSplittingModule (F := F) (H := H) v w ⟶ localUnramifiedQuotient (F := F) (H := H) v w :=
  cokernel.π (localIntegralUnitsToSplitting (F := F) (H := H) v w)

private theorem rep_norm_hom {G : Type} [Group G] [Fintype G] {A B : Rep ℤ G} (f : A ⟶ B) (a : A) :
    f.hom (A.ρ.norm a) = B.ρ.norm (f.hom a) := by simp [Representation.norm, LinearMap.sum_apply, map_sum, Rep.hom_comm_apply]

private theorem rep_dsmul_hom {G : Type} [Group G] {A B : Rep ℤ G} (f : A ⟶ B) (r : ℤ) (a : A) :
    f.hom (@HSMul.hSMul ℤ A A (@instHSMul ℤ A DistribMulAction.toDistribSMul.toSMul) r a) =
      @HSMul.hSMul ℤ B B (@instHSMul ℤ B DistribMulAction.toDistribSMul.toSMul) r (f.hom a) := LinearMap.map_smul f.hom.toLinearMap r a

private theorem rep_one_smul {G : Type} [Group G] {A : Rep ℤ G} (a : A) :
    @HSMul.hSMul ℤ A A (@instHSMul ℤ A DistribMulAction.toDistribSMul.toSMul) 1 a = a :=
  @MulAction.one_smul ℤ A _ DistribMulAction.toMulAction a

private theorem localFundamentalClass_eq_unramifiedClass
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [w.asIdeal.LiesOver v.asIdeal] [Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal]
    {π : (v.adicCompletion F)ˣ} (hπ : IsUniformizer (v.adicCompletion F) π) :
    haveI : IsUnramified (v.adicCompletion F) (w.adicCompletion H) := HeightOneSpectrum.isUnramified_adicCompletion_of_isUnramifiedAt v w
    localFundamentalClass (F := F) (H := H) v w = unramifiedClass (v.adicCompletion F) (w.adicCompletion H) (Additive.ofMul π) := by
  let Kv := v.adicCompletion F; let Lw := w.adicCompletion H; have : IsUnramified Kv Lw := HeightOneSpectrum.isUnramified_adicCompletion_of_isUnramifiedAt v w
  let ι : Lw →ₐ[Kv] SeparableClosure Kv := IsSepClosed.lift; let L := NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup Kv Lw)
  let _ : IsCyclic L.Gal := (layerGalEquiv (K := Kv) (L := Lw) ι).isCyclic.mpr inferInstance; let _ : CommGroup L.Gal := IsCyclic.commGroup
  let _ : IsCyclic (Lw ≃ₐ[Kv] Lw) := isCyclic_algEquiv_adicCompletion_of_isUnramifiedAt v w; let _ : CommGroup (Lw ≃ₐ[Kv] Lw) := IsCyclic.commGroup
  let σ := frobeniusAlgEquiv (K := Kv) (L := Lw); let gL := (layerGalEquiv (K := Kv) (L := Lw) ι).symm σ
  have hσ (g : Lw ≃ₐ[Kv] Lw) : g ∈ Subgroup.zpowers σ := by rw [zpowers_frobeniusAlgEquiv]; trivial
  have hgL (γ : L.Gal) : γ ∈ Subgroup.zpowers gL := let ⟨n, hn⟩ := hσ (layerGalEquiv ι γ); ⟨n, (layerGalEquiv ι).injective (by simpa [gL] using hn)⟩
  let χ : Additive (Group.Abelianization L.Gal) →+ AddCircle (1 : ℚ) :=
    (frobeniusCharacter Kv Lw).comp (MulEquiv.toAdditive (layerGalEquiv (K := Kv) (L := Lw) ι).abelianizationCongr).toAddMonoidHom
  have hχ : χ (Additive.ofMul (Group.Abelianization.of gL)) = ((1 / orderOf gL : ℚ) : AddCircle (1 : ℚ)) := by
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, MulEquiv.toAdditive_apply_apply, toMul_ofMul, Group.abelianizationCongr_of,
      MulEquiv.apply_symm_apply, frobeniusCharacter_frobenius, MulEquiv.orderOf_eq, orderOf_frobeniusAlgEquiv, IsUnramified.inertiaDegree_eq_finrank]
  let xπg := unitsLevelEquiv (Algebra.ofId Kv (SeparableClosure Kv)) (fixedField_ground_ofOpenNormal Kv (fixingOpenNormalSubgroup Kv Lw)) (Additive.ofMul π)
  let xπ := (L.groundLevelEquiv (unitsFormation Kv)).symm xπg
  have hdeg : L.degree = Module.finrank Kv Lw := by rw [L.degree_eq_natCard_gal, Nat.card_congr (layerGalEquiv (K := Kv) (L := Lw) ι).toEquiv, IsGalois.card_aut_eq_finrank]
  have hinv : (localClassFormation Kv).inv L (L.artinCharacterCup (unitsFormation Kv) xπg χ) = ((1 / L.degree : ℚ) : AddCircle (1 : ℚ)) := by
    rw [(localClassFormation Kv).character_artinMap L xπg χ]; have hloc := localArtinMap_uniformizer Kv Lw ι hπ; rw [localArtinMap_apply, localArtinEquiv_mk] at hloc
    change frobeniusCharacter Kv Lw ((MulEquiv.toAdditive (layerGalEquiv ι).abelianizationCongr) ((localClassFormation Kv).artinMap L xπg)) = _; rw [hloc, frobeniusCharacter_frobenius, hdeg]
  let zxπ : LinearMap.ker (Rep.applyAsHom (L.rep (unitsFormation Kv)) gL - 𝟙 _).hom.toLinearMap :=
    ⟨xπ.1, by rw [LinearMap.mem_ker]; change (L.rep (unitsFormation Kv)).ρ gL xπ.1 - xπ.1 = 0; rw [sub_eq_zero]; exact xπ.property gL⟩
  have hcup : L.artinCharacterCup (unitsFormation Kv) xπg χ = Rep.FiniteCyclicGroup.groupCohomologyπEven (L.rep (unitsFormation Kv)) gL hgL 2 even_two zxπ := by
    rw [← LinearEquiv.apply_symm_apply (L.groundLevelEquiv (unitsFormation Kv)) xπg, L.artinCharacterCup_apply, L.zeroTateClass_groundLevelEquiv, L.characterConnectingClass_def, L.tateHIsoH_def]
    simpa [NormalLayer.tateHIsoH_def] using congrArg (L.tateHIsoH (unitsFormation Kv) 2).hom (TauCeti.TateCohomology.cup_characterConnectingClass_eq_groupCohomologyπEven hgL χ hχ _ xπ zxπ rfl)
  have hlfc : localFundamentalClass (F := F) (H := H) v w = layerCohomologyEquiv ι 2 ((localClassFormation Kv).fundamentalClass L) := rfl
  rw [hlfc, ← ((localClassFormation Kv).eq_fundamentalClass_iff _).2 hinv, hcup, layerCohomologyEquiv_apply]
  let aπ : LinearMap.ker (Rep.applyAsHom (localUnitsRep (F := F) (H := H) v w) σ - 𝟙 _).hom.toLinearMap :=
    ⟨Rep.toAdditive.symm (Additive.ofMul (Units.map (algebraMap Kv Lw : Kv →* Lw) π)), by
      rw [LinearMap.mem_ker]; simp only [Rep.sub_hom, Representation.IntertwiningMap.sub_toLinearMap, LinearMap.sub_apply, sub_eq_zero]; exact Rep.toAdditive.injective (Additive.toMul.injective (Units.ext (AlgEquiv.commutes _ _)))⟩
  rw [Rep.FiniteCyclicGroup.map_groupCohomologyπEven_two (A := localUnitsRep (F := F) (H := H) v w) (B := L.rep (unitsFormation Kv))
    σ hσ (layerGalEquiv ι).symm hgL 1 (by simp [gL]) (layerCoefficientHom ι) 1 (by simp only [one_mul]; exact Nat.card_congr (layerGalEquiv ι).toEquiv.symm)
    zxπ aπ (by rw [one_smul, layerCoefficientHom_apply]; exact congrArg Rep.toAdditive.symm (layerCoefficientEquiv_groundLevel ι π).symm)]
  exact (unramifiedClass_apply Kv Lw π).symm

/-- **Unramified local quotient isomorphism `W_w ≅ ℤ[G_w]`** (DK Appendix A, eqs. (140)–(142)):
at an unramified finite place `w ∣ v`, `W_w` is free of rank one over `ℤ[G_w]` via an isomorphism
identifying `α_w : W_w → ΔG_w` with multiplication by `Frob_w - 1`. -/
theorem exists_localUnramifiedQuotientIsoLeftRegular
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [w.asIdeal.LiesOver v.asIdeal] [Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal] :
    haveI : IsUnramified (v.adicCompletion F) (w.adicCompletion H) :=
      HeightOneSpectrum.isUnramified_adicCompletion_of_isUnramifiedAt v w
    ∃ e : localUnramifiedQuotient (F := F) (H := H) v w ≅
        Rep.leftRegular ℤ (w.adicCompletion H ≃ₐ[v.adicCompletion F] w.adicCompletion H),
      ∀ x : localUnramifiedQuotient (F := F) (H := H) v w,
        (Rep.augmentationι ℤ _).hom ((localUnramifiedQuotProj (F := F) (H := H) v w).hom x) =
          (MonoidAlgebra.single
              (frobeniusAlgEquiv (K := v.adicCompletion F) (L := w.adicCompletion H)) (1 : ℤ) -
            MonoidAlgebra.single 1 1) * e.hom.hom x := by
  let Kv := v.adicCompletion F; let Lw := w.adicCompletion H; let G := (Lw ≃ₐ[Kv] Lw); let πW := localUnramifiedQuotπ (F := F) (H := H) v w
  have hVS := unitsValuationSequence_shortExact Kv Lw; rw [unitsValuationSequence_def] at hVS; have := hVS.epi_g
  let j₀ : localUnitsRep (F := F) (H := H) v w ⟶ localUnramifiedQuotient (F := F) (H := H) v w := Rep.splittingModuleIncl _ _ ≫ πW
  have hj₀ : unitFiltrationZeroIncl Kv Lw ≫ j₀ = 0 := by change localIntegralUnitsToSplitting (F := F) (H := H) v w ≫ localUnramifiedQuotπ v w = 0; exact cokernel.condition _
  let j : Rep.trivial ℤ G ℤ ⟶ localUnramifiedQuotient (F := F) (H := H) v w := hVS.exact.desc j₀ hj₀
  have hj_comp : unitsValuationHom Kv Lw ≫ j = j₀ := hVS.exact.g_desc j₀ hj₀
  have hπα : πW ≫ localUnramifiedQuotProj (F := F) (H := H) v w = Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v w) (localFundamentalClass (F := F) (H := H) v w) := cokernel.π_desc _ _ _
  have hjα : j ≫ localUnramifiedQuotProj (F := F) (H := H) v w = 0 := (cancel_epi (unitsValuationHom Kv Lw)).1 (by rw [← Category.assoc, hj_comp, comp_zero]; dsimp only [j₀]; rw [Category.assoc, hπα, Rep.splittingModuleIncl_comp_splittingModuleProj])
  have hj_inj : Function.Injective j.hom := (injective_iff_map_eq_zero _).2 fun c hc ↦ by
    obtain ⟨a, ha⟩ := (Rep.epi_iff_surjective (unitsValuationHom Kv Lw)).1 hVS.epi_g c
    have ha' : πW.hom ((Rep.splittingModuleIncl _ _).hom a) = 0 := by have h1 := ConcreteCategory.congr_hom hj_comp a; rw [← ConcreteCategory.comp_apply]; change j₀.hom a = 0; rw [← h1, ConcreteCategory.comp_apply, ha, hc]
    obtain ⟨z, hz⟩ := ((Rep.exact_iff_function_exact _).1 (localUnramifiedQuotSES_shortExact (F := F) (H := H) v w).exact _).1 ha'
    rw [← ha, Rep.splittingModuleIncl_injective _ _ hz.symm, unitsValuationHom_eq_zero_iff]; exact (unitFiltrationZeroIncl_apply Kv Lw z).symm ▸ z.toMul.property
  have : Epi πW := inferInstanceAs (Epi (cokernel.π (localIntegralUnitsToSplitting (F := F) (H := H) v w)))
  have hW_exact (x : localUnramifiedQuotient (F := F) (H := H) v w) (hx : (localUnramifiedQuotProj (F := F) (H := H) v w).hom x = 0) : ∃ c : ℤ, j.hom c = x := by
    obtain ⟨y, rfl⟩ := (Rep.epi_iff_surjective πW).1 this x; have hy : (Rep.splittingModuleProj _ _).hom y = 0 := by rw [← hπα, ConcreteCategory.comp_apply]; exact hx
    have hses := Rep.splittingModuleSES_shortExact (localUnitsRep (F := F) (H := H) v w) (localFundamentalClass (F := F) (H := H) v w)
    rw [Rep.splittingModuleSES_def] at hses; obtain ⟨a, ha⟩ := ((Rep.exact_iff_function_exact _).1 hses.exact y).1 hy
    exact ⟨(unitsValuationHom Kv Lw).hom a, by have h1 := ConcreteCategory.congr_hom hj_comp a; rw [ConcreteCategory.comp_apply] at h1; rw [h1]; exact congrArg πW.hom ha⟩
  have := isCyclic_algEquiv_adicCompletion_of_isUnramifiedAt v w; let _ : CommGroup G := IsCyclic.commGroup
  let σ : G := frobeniusAlgEquiv (K := Kv) (L := Lw); have hσ (g : G) : g ∈ Subgroup.zpowers σ := by rw [zpowers_frobeniusAlgEquiv]; trivial
  obtain ⟨w₀, hw₀_proj, hw₀_norm⟩ : ∃ w₀ : localUnramifiedQuotient (F := F) (H := H) v w,
      (localUnramifiedQuotProj (F := F) (H := H) v w).hom w₀ = TauCeti.AugmentationIdeal.singleSub ℤ G 1 σ ∧ (localUnramifiedQuotient (F := F) (H := H) v w).ρ.norm w₀ = j.hom 1 := by
    by_cases hG1 : Nat.card G = 1
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hG1).1
      refine ⟨j.hom 1, by rw [Subsingleton.elim σ 1, TauCeti.AugmentationIdeal.singleSub_one]; exact ConcreteCategory.congr_hom hjα 1,
        by have hcard : Fintype.card G = 1 := by rw [← Nat.card_eq_fintype_card, hG1]
           rw [← rep_norm_hom j]; simp [Representation.norm, LinearMap.sum_apply, hcard]⟩
    · obtain ⟨π, hπ⟩ := exists_isUniformizer (K := Kv); let A := localUnitsRep (F := F) (H := H) v w; let u := localFundamentalClass (F := F) (H := H) v w
      let aπ : LinearMap.ker (Rep.applyAsHom A σ - 𝟙 A).hom.toLinearMap := ⟨Rep.toAdditive.symm (Additive.ofMul (Units.map (algebraMap Kv Lw : Kv →* Lw) π)), by
        rw [LinearMap.mem_ker]; simp only [Rep.sub_hom, Representation.IntertwiningMap.sub_toLinearMap, LinearMap.sub_apply, sub_eq_zero]; exact Rep.toAdditive.injective (Additive.toMul.injective (Units.ext (AlgEquiv.commutes _ _)))⟩
      have hu_carry : groupCohomology.H2π A (Rep.h2Representative A u - Rep.FiniteCyclicGroup.carryCocycle A σ hσ aπ) = 0 := by
        rw [map_sub, Rep.H2π_h2Representative]; convert sub_self u using 2; dsimp only [u]; rw [localFundamentalClass_eq_unramifiedClass v w hπ, unramifiedClass_apply Kv Lw π, Rep.FiniteCyclicGroup.groupCohomologyπEven_two_apply]
      obtain ⟨β, hβ⟩ := (groupCohomology.H2π_eq_zero_iff _).1 hu_carry
      let v₀ : localSplittingModule (F := F) (H := H) v w := Rep.splittingModuleMk A u (TauCeti.AugmentationIdeal.singleSub ℤ G 1 σ) 0
      have hord : 1 < orderOf σ := by have hcard : orderOf σ = Nat.card G := by rw [orderOf_frobeniusAlgEquiv, IsUnramified.inertiaDegree_eq_finrank, ← IsGalois.card_aut_eq_finrank]
                                      have hpos : 0 < Nat.card G := Nat.card_pos; omega
      have hρv (g : G) : Rep.splittingModuleEquiv A u ((localSplittingModule (F := F) (H := H) v w).ρ g v₀) = ((Rep.augmentationIdeal ℤ G).ρ g (TauCeti.AugmentationIdeal.singleSub ℤ G 1 σ), Rep.splittingTwist A u g (TauCeti.AugmentationIdeal.singleSub ℤ G 1 σ)) := by
        change Rep.splittingModuleEquiv A u ((A.splittingModule u).ρ g (Rep.splittingModuleMk A u _ 0)) = _; rw [Rep.splittingModuleEquiv_ρ_apply, Rep.splittingModuleEquiv_mk, map_zero, zero_add]
      have hv₀_norm : (localSplittingModule (F := F) (H := H) v w).ρ.norm v₀ = (Rep.splittingModuleIncl A u).hom (aπ.val + A.ρ.norm (β σ - β 1)) := by
        apply (Rep.splittingModuleEquiv A u).injective; rw [Rep.splittingModuleEquiv_incl_apply, Representation.norm, LinearMap.sum_apply, map_sum]; apply Prod.ext
        · simp only [Prod.fst_sum, hρv]; rw [Finset.sum_congr rfl fun g _ ↦ TauCeti.AugmentationIdeal.ρ_singleSub ℤ G 1 g σ, Finset.sum_sub_distrib, sub_eq_zero]; exact Finset.sum_bijective (· * σ) (Group.mulRight_bijective σ) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
        · simp only [Prod.snd_sum, hρv]
          have hterm (g : G) : Rep.splittingTwist A u g (TauCeti.AugmentationIdeal.singleSub ℤ G 1 σ) = Rep.h2Representative A u (g, σ) - Rep.h2Representative A u (g, 1) := by
            rw [Rep.splittingTwist_apply, TauCeti.AugmentationIdeal.ι_singleSub, MonoidAlgebra.coeff_sub, Finsupp.sum_sub_index (fun _ _ _ ↦ sub_smul _ _ _)]
            change (Finsupp.single σ (1 : ℤ)).sum (fun h a ↦ a • Rep.h2Representative A u (g, h)) - (Finsupp.single (1 : G) (1 : ℤ)).sum (fun h a ↦ a • Rep.h2Representative A u (g, h)) = _; simp
          have hdiff (g h : G) : Rep.h2Representative A u (g, h) = Rep.FiniteCyclicGroup.carryCocycle A σ hσ aπ (g, h) + (A.ρ g (β h) - β (g * h) + β g) := by
            have hd := congrFun hβ (g, h); rw [groupCohomology.d₁₂_hom_apply] at hd; dsimp only at hd; exact sub_eq_iff_eq_add'.1 hd.symm
          rw [Finset.sum_congr rfl fun g _ ↦ hterm g]; simp_rw [hdiff, add_sub_add_comm, Finset.sum_add_distrib]; congr 1
          · have hbij_pow : ∑ g : G, ((Rep.FiniteCyclicGroup.carryCocycle A σ hσ aπ : G × G → A) (g, σ) - (Rep.FiniteCyclicGroup.carryCocycle A σ hσ aπ : G × G → A) (g, 1)) =
                ∑ i ∈ Finset.range (orderOf σ), ((Rep.FiniteCyclicGroup.carryCocycle A σ hσ aπ : G × G → A) (σ ^ i, σ) - (Rep.FiniteCyclicGroup.carryCocycle A σ hσ aπ : G × G → A) (σ ^ i, 1)) :=
              (Finset.sum_bij' (fun i _ ↦ σ ^ i) (fun g _ ↦ TauCeti.cyclicLog σ hσ g) (fun _ _ ↦ Finset.mem_univ _) (fun g _ ↦ Finset.mem_range.2 (TauCeti.cyclicLog_lt σ hσ g))
                (fun i hi ↦ by rw [TauCeti.cyclicLog_pow, Nat.mod_eq_of_lt (Finset.mem_range.1 hi)]) (fun g _ ↦ TauCeti.pow_cyclicLog σ hσ g) (fun _ _ ↦ rfl)).symm
            have h1 (i : ℕ) (hi : i ∈ Finset.range (orderOf σ)) : (Rep.FiniteCyclicGroup.carryCocycle A σ hσ aπ : G × G → A) (σ ^ i, 1) = 0 := by
              have hi' := Finset.mem_range.1 hi; rw [← pow_zero σ, Rep.FiniteCyclicGroup.carryCocycle_apply_pow A σ hσ aπ hi' (by omega : 0 < orderOf σ), add_zero]; simp [not_le_of_gt hi']
            have hσ' (i : ℕ) (hi : i ∈ Finset.range (orderOf σ)) : (Rep.FiniteCyclicGroup.carryCocycle A σ hσ aπ : G × G → A) (σ ^ i, σ) = if i = orderOf σ - 1 then aπ.val else 0 := by
              have hi' := Finset.mem_range.1 hi; have hpow := Rep.FiniteCyclicGroup.carryCocycle_apply_pow A σ hσ aπ hi' hord; simp only [pow_one] at hpow; rw [hpow]; split_ifs <;> first | rfl | omega
            have hsub : orderOf σ - 1 < orderOf σ := by omega
            rw [hbij_pow, Finset.sum_congr rfl fun i hi ↦ by rw [hσ' i hi, h1 i hi, sub_zero]]; simp [hsub]
          · simp only [sub_self, Finset.sum_const_zero, add_zero, mul_one]
            have hβsum : ∑ g : G, β (g * σ) = ∑ g : G, β g := Finset.sum_bijective (· * σ) (Group.mulRight_bijective σ) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
            have hterm2 (g : G) : A.ρ g (β σ) - β (g * σ) - (A.ρ g (β 1) - β g) = (A.ρ g (β σ) - A.ρ g (β 1)) - (β (g * σ) - β g) := by abel
            rw [Finset.sum_congr rfl fun g _ ↦ hterm2 g, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hβsum, sub_self, sub_zero]; simp only [Representation.norm, LinearMap.sum_apply, map_sub]; rfl
      let k : ℤ := (unitsValuationHom Kv Lw).hom (β σ - β 1)
      refine ⟨πW.hom v₀ - j.hom k, ?_, ?_⟩
      · have hjk : (localUnramifiedQuotProj (F := F) (H := H) v w).hom (j.hom k) = 0 := by rw [← ConcreteCategory.comp_apply, hjα]; rfl
        rw [map_sub, hjk, sub_zero, ← ConcreteCategory.comp_apply, hπα]; change (Rep.splittingModuleProj A u).hom (Rep.splittingModuleMk A u _ 0) = _; rw [Rep.splittingModuleProj_apply, Rep.splittingModuleEquiv_mk]
      · rw [map_sub, ← rep_norm_hom πW, hv₀_norm, ← rep_norm_hom j]
        have hjnorm : (Rep.trivial ℤ G ℤ).ρ.norm k = Nat.card G • k := by simp [Representation.norm, LinearMap.sum_apply, Nat.card_eq_fintype_card]
        have hj0_norm : πW.hom ((Rep.splittingModuleIncl A u).hom (aπ.val + A.ρ.norm (β σ - β 1))) = j.hom ((unitsValuationHom Kv Lw).hom (aπ.val + A.ρ.norm (β σ - β 1))) := (ConcreteCategory.congr_hom hj_comp _).symm
        have haπ_val : (unitsValuationHom Kv Lw).hom aπ.val = 1 := by rw [unitsValuationHom_apply]; change (normalizedValuation Lw (Units.map (algebraMap Kv Lw : Kv →* Lw) π)).toAdd = 1; rw [IsUnramified.normalizedValuation_algebraMap, (isUniformizer_def π).1 hπ, toAdd_ofAdd]
        have hbnorm_val : (unitsValuationHom Kv Lw).hom (A.ρ.norm (β σ - β 1)) = Nat.card G • k := by rw [rep_norm_hom (unitsValuationHom Kv Lw)]; change (Rep.trivial ℤ G ℤ).ρ.norm k = _; simp [Representation.norm, LinearMap.sum_apply, Nat.card_eq_fintype_card]
        rw [hjnorm, hj0_norm, map_add, haπ_val, hbnorm_val, ← map_sub, add_sub_cancel_right]
  let f : Rep.leftRegular ℤ G ⟶ localUnramifiedQuotient (F := F) (H := H) v w := Rep.leftRegularHom _ w₀
  have hlr_mul (g : G) (y : MonoidAlgebra ℤ G) : (Rep.leftRegular ℤ G).ρ g y = MonoidAlgebra.single g (1 : ℤ) * y := by
    induction y using MonoidAlgebra.induction_linear with | zero => simp | add _ _ ha hb => simp [map_add, mul_add, ha, hb] | single _ _ => simp [Representation.ofMulAction_single]
  have hαf (y : MonoidAlgebra ℤ G) : (Rep.augmentationι ℤ G).hom ((localUnramifiedQuotProj (F := F) (H := H) v w).hom (f.hom y)) = (MonoidAlgebra.single σ (1 : ℤ) - MonoidAlgebra.single 1 1) * y := by
    induction y using MonoidAlgebra.induction_linear with | zero => simp | add _ _ hx hy => simp [map_add, mul_add, hx, hy] | single g r =>
      rw [Rep.leftRegularHom_hom_single, rep_dsmul_hom (localUnramifiedQuotProj (F := F) (H := H) v w), rep_dsmul_hom (Rep.augmentationι ℤ G),
        Rep.hom_comm_apply (localUnramifiedQuotProj (F := F) (H := H) v w), Rep.hom_comm_apply (Rep.augmentationι ℤ G), hw₀_proj, TauCeti.AugmentationIdeal.ι_singleSub, hlr_mul,
        ← Algebra.smul_mul_assoc, MonoidAlgebra.smul_single', mul_sub, sub_mul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]; simp [mul_comm g σ]
  have hnorm_lr (z : MonoidAlgebra ℤ G) : (Rep.leftRegular ℤ G).ρ.norm z = (Rep.augmentation ℤ G).hom z • (Rep.leftRegular ℤ G).ρ.norm (MonoidAlgebra.single 1 1) := by
    induction z using MonoidAlgebra.induction_linear with | zero => simp | add _ _ hx hy => simp [map_add, add_smul, hx, hy] | single g _ =>
      simp only [Representation.norm, LinearMap.sum_apply, Finset.smul_sum, Representation.ofMulAction_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]; exact Finset.sum_bijective (· * g) (Group.mulRight_bijective g) (fun _ ↦ by simp) (fun _ _ ↦ by simp)
  have hfnorm : f.hom ((Rep.leftRegular ℤ G).ρ.norm (MonoidAlgebra.single 1 1)) = j.hom 1 := by rw [rep_norm_hom f, Rep.leftRegularHom_hom_single, rep_one_smul]; simp [hw₀_norm]
  have hbij : Function.Bijective f.hom := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun y hy ↦ ?_, fun x ↦ ?_⟩
    · have h0 : (MonoidAlgebra.single σ (1 : ℤ) - MonoidAlgebra.single 1 1) * y = 0 := by rw [← hαf y, hy, map_zero, map_zero]
      have hker : y ∈ LinearMap.ker (Rep.applyAsHom (Rep.leftRegular ℤ G) σ - 𝟙 _).hom.toLinearMap := by rw [LinearMap.mem_ker]; change (Rep.leftRegular ℤ G).ρ σ y - y = 0; simpa [hlr_mul, sub_mul, ← MonoidAlgebra.one_def, one_mul] using h0
      rw [← Rep.FiniteCyclicGroup.leftRegular.range_norm_eq_ker_applyAsHom_sub ℤ σ hσ] at hker; obtain ⟨z, hz⟩ := hker; set c : ℤ := (Rep.augmentation ℤ G).hom z
      have hyc : y = c • (Rep.leftRegular ℤ G).ρ.norm (MonoidAlgebra.single 1 1) := by rw [← hz]; exact hnorm_lr z
      have hjc : j.hom c = 0 := by rw [show c = c • (1 : ℤ) from by simp, map_zsmul j.hom c 1, ← hfnorm, ← map_zsmul f.hom c _, ← hyc, hy]
      rw [hyc, (injective_iff_map_eq_zero _).1 hj_inj c hjc, zero_smul]
    · have hker : (Rep.augmentationι ℤ G).hom ((localUnramifiedQuotProj (F := F) (H := H) v w).hom x) ∈
          LinearMap.ker ((Finsupp.linearCombination ℤ (fun _ : G ↦ (1 : ℤ))) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap) := by
        rw [LinearMap.mem_ker]; simpa [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, mul_one] using Rep.augmentationι_comp_augmentation_apply ℤ G ((localUnramifiedQuotProj (F := F) (H := H) v w).hom x)
      rw [← Rep.FiniteCyclicGroup.leftRegular.range_applyAsHom_sub_eq_ker_linearCombination ℤ σ hσ] at hker; obtain ⟨y, hy⟩ := hker
      have hy' : (MonoidAlgebra.single σ (1 : ℤ) - MonoidAlgebra.single 1 1) * y = (Rep.augmentationι ℤ G).hom ((localUnramifiedQuotProj (F := F) (H := H) v w).hom x) := by change (Rep.leftRegular ℤ G).ρ σ y - y = _ at hy; simpa [hlr_mul, sub_mul, ← MonoidAlgebra.one_def, one_mul] using hy
      obtain ⟨c, hc⟩ := hW_exact (x - f.hom y) ((Rep.mono_iff_injective (Rep.augmentationι ℤ G)).1 inferInstance (by rw [map_sub, map_sub, map_zero, hαf y, hy', sub_self]))
      refine ⟨y + c • (Rep.leftRegular ℤ G).ρ.norm (MonoidAlgebra.single 1 1), ?_⟩; rw [map_add, map_zsmul f.hom c _, hfnorm, ← map_zsmul j.hom c 1]; simp [hc]
  have : IsIso f := (ConcreteCategory.isIso_iff_bijective f).2 hbij; refine ⟨(asIso f).symm, fun x ↦ ?_⟩
  have hfx : f.hom ((asIso f).symm.hom.hom x) = x := ConcreteCategory.congr_hom (asIso f).inv_hom_id x
  rw [← hαf ((asIso f).symm.hom.hom x), hfx]

end LocalModules

end Lib.BrumerStark.RitterWeiss
