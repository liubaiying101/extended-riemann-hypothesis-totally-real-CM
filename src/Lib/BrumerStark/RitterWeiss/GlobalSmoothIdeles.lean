module

public import Lib.BrumerStark.Core.Defs
public import Lib.BrumerStark.RitterWeiss.LocalGlobalCompat
public import Lib.TateThesis.LocalFieldAtPlace
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Lib.Adelic.Adeles.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded

/-!
# `(S, T)`-Smoothed Ideles, Auxiliary Prime Sets, and Semilocal Unit Filtrations

Helper module for `Lib.BrumerStark.RitterWeiss.GlobalDiagram` containing:
* Galois stability of `smoothIdelesSubgroup`,
* existence of auxiliary prime sets via finiteness of the ray class group and Chebotarev density,
* subgroup cohomological triviality of `unitFiltration H_w n` at unramified places,
* `semilocalUnitFiltrationRep` and its coinduced isomorphism `semilocalUnitFiltrationCoindIso`,
* surjectivity of `J_{S', T} → C_H` when `rayClassSubgroupS F H S' T = ⊤`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AdeleGaloisAction Pointwise AdicCompletionExtension TensorProduct

namespace Lib.BrumerStark.RitterWeiss

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

/-- Underlying subgroup of `(S, T)`-smoothed ideles (definitionally equal to `smoothSIdeles`). -/
abbrev smoothIdelesSubgroup (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    Subgroup (IdeleGroup (𝓞 H) H) :=
  sIdeles (K := F) H (S : Set _) ⊓ ideleCongrOneSubgroup (smoothingModulusT F H T)

theorem smul_mem_smoothSIdeles_aux {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (S T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H)
    {x : IdeleGroup (𝓞 H) H} (hx : x ∈ smoothIdelesSubgroup F H S T) :
    σ • x ∈ smoothIdelesSubgroup F H S T := by
  refine ⟨smul_mem_sIdeles σ hx.1, mem_ideleCongrOneSubgroup_iff.mpr ⟨fun w' hw' ↦ ?_,
    fun w hw ↦ by simp [smoothingModulusT] at hw⟩⟩
  let 𝔪 := smoothingModulusT F H T
  let e := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let w := (HeightOneSpectrum.equivOfRingEquiv e).symm w'
  have hw'_eq : w' = HeightOneSpectrum.equivOfRingEquiv e w :=
    ((HeightOneSpectrum.equivOfRingEquiv e).apply_symm_apply w').symm
  have hmap : Ideal.map e 𝔪.finitePart = 𝔪.finitePart := map_ringOfIntegers_smoothingModulusT T σ
  have hexp : 𝔪.exponent w' = 𝔪.exponent w := le_antisymm
    (by rw [← 𝔪.pow_dvd_finitePart_iff_le_exponent, ← Ideal.map_dvd_map_iff_of_ringEquiv e,
        Ideal.map_pow, ← HeightOneSpectrum.asIdeal_equivOfRingEquiv, ← hw'_eq, hmap]
        exact 𝔪.pow_exponent_dvd_finitePart w')
    (by rw [← 𝔪.pow_dvd_finitePart_iff_le_exponent]
        have hpow := 𝔪.pow_exponent_dvd_finitePart w
        rwa [← Ideal.map_dvd_map_iff_of_ringEquiv e, Ideal.map_pow,
          ← HeightOneSpectrum.asIdeal_equivOfRingEquiv, ← hw'_eq, hmap] at hpow)
  have hval := (mem_ideleCongrOneSubgroup_iff.mp hx.2).1 w <| by
    rwa [← Ideal.map_dvd_map_iff_of_ringEquiv e, ← HeightOneSpectrum.asIdeal_equivOfRingEquiv,
      ← hw'_eq, hmap]
  have hw_val : ∀ y : H, w'.valuation H (σ.toRingEquiv y) = w.valuation H y := fun y ↦
    HeightOneSpectrum.valuation_apply_eq_of_asIdeal_eq_smul σ
      (by rw [hw'_eq, HeightOneSpectrum.asIdeal_equivOfRingEquiv]; rfl) y
  have hcoord : (w'.ideleFiniteCoord (σ • x) : w'.adicCompletion H) - 1 =
      HeightOneSpectrum.adicCompletionCongr w w' σ.toRingEquiv hw_val
        ((w.ideleFiniteCoord x : w.adicCompletion H) - 1) := by
    rw [map_sub, map_one, sub_left_inj, coe_ideleFiniteCoord, coe_idele_smul,
      adeleGaloisAction_apply, adeleEquiv_snd, coe_ideleFiniteCoord]
    exact finiteAdeleEquiv_apply_eq_adicCompletionCongr σ.toRingEquiv hw_val _
  rwa [hexp, hcoord, valued_adicCompletionCongr]

@[instance_reducible]
def instMulDistribMulActionSmoothIdelesAux (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    MulDistribMulAction (GalG F H) (smoothIdelesSubgroup F H S T) :=
  letI : SMul (GalG F H) (smoothIdelesSubgroup F H S T) :=
    ⟨fun σ x ↦ ⟨σ • x.1, smul_mem_smoothSIdeles_aux S T σ x.2⟩⟩
  Subtype.coe_injective.mulDistribMulAction (smoothIdelesSubgroup F H S T).subtype fun _ _ ↦ rfl

abbrev smoothIdelesRepAux (S T : Finset (HeightOneSpectrum (𝓞 F))) : Rep ℤ (GalG F H) :=
  letI := instMulDistribMulActionSmoothIdelesAux F H S T
  Rep.ofMulDistribMulAction (GalG F H) (smoothIdelesSubgroup F H S T)

def smoothIdelesToIdeleClassAux (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    smoothIdelesRepAux F H S T ⟶ ideleClassRep F H :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (smoothIdelesSubgroup F H S T).subtype.toAdditive.toIntLinearMap fun _ _ ↦ rfl) ≫
    idelesToIdeleClass F H

theorem exists_auxiliaryPrimeSet_data (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hdisj : Disjoint S T) :
    ∃ S' : Finset (HeightOneSpectrum (𝓞 F)),
      S ⊆ S' ∧ Disjoint S' T ∧ rayClassSubgroupS F H S' T = ⊤ ∧
      (∀ σ : GalG F H, ∃ v ∈ S', ∃ w : HeightOneSpectrum (𝓞 H),
        w.asIdeal.LiesOver v.asIdeal ∧ σ ∈ MulAction.stabilizer (GalG F H) w.asIdeal) := by
  classical
  let 𝔪 := smoothingModulusT F H T
  let U : Set (RayClassGroup 𝔪) :=
    {c | ∃ (w : HeightOneSpectrum (𝓞 H)) (hw : w.asIdeal ∈ integralIdealsPrimeTo 𝔪),
      c = idealClass 𝔪 ⟨w.asIdeal, hw⟩}
  have hU_gen : Subgroup.closure U = ⊤ := eq_top_iff.2 fun c _ ↦ by
    obtain ⟨I, rfl⟩ := rayClassMk_surjective 𝔪 c
    have hT' : NumberFieldArithmetic.idealsAway H 𝔪.support ≤
        ((Subgroup.closure U).comap (rayClassMk 𝔪)).map (idealsPrimeTo 𝔪).subtype := by
      rw [NumberFieldArithmetic.idealsAway_eq_closure_primes 𝔪.support, Subgroup.closure_le]
      rintro P ⟨w, hw, hPw⟩
      have hwmem : w.asIdeal ∈ integralIdealsPrimeTo 𝔪 :=
        NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr ⟨w.ne_bot, fun q hq hdvd ↦
          hw (HeightOneSpectrum.ext (w.isMaximal.eq_of_le q.isPrime.ne_top (Ideal.le_of_dvd hdvd)) ▸ hq)⟩
      exact ⟨NumberFieldArithmetic.integralIdealsAwayHom H 𝔪.support ⟨w.asIdeal, hwmem⟩,
        Subgroup.subset_closure ⟨w, hwmem, (idealClass_apply 𝔪 ⟨w.asIdeal, hwmem⟩).symm⟩,
        Units.ext (by simpa [NumberFieldArithmetic.coe_integralIdealsAwayHom] using hPw.symm)⟩
    obtain ⟨I', hI', hI'I⟩ := Subgroup.mem_map.mp (hT' I.property)
    exact Subtype.ext hI'I ▸ hI'
  have hU_fin : U.Finite := Set.toFinite U
  let wOf (c : hU_fin.toFinset) := (hU_fin.mem_toFinset.mp c.2).choose
  have hwOf (c : hU_fin.toFinset) := (hU_fin.mem_toFinset.mp c.2).choose_spec
  let S_ray := Finset.univ.image fun c : hU_fin.toFinset ↦ (wOf c).under (𝓞 F)
  have hfrob (σ : GalG F H) :=
    ((Chebotarev.infinite_frobeniusPrimeSet F H (ConjClasses.mk σ)).sdiff T.finite_toSet).nonempty
  refine ⟨S ∪ S_ray ∪ Finset.univ.image fun σ ↦ (hfrob σ).choose,
    Finset.subset_union_left.trans Finset.subset_union_left, ?_, ?_, ?_⟩
  · refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj,
      Finset.disjoint_left.mpr fun v hvS hvT ↦ ?_⟩, Finset.disjoint_left.mpr fun v hv hvT ↦ ?_⟩
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hvS
      exact (NumberFieldArithmetic.mem_integralIdealsAway_iff.mp (hwOf c).choose).2 (wOf c)
        ((Modulus.mem_support_iff 𝔪 _).mpr (Ideal.dvd_iff_le.2 <| (Ideal.le_of_dvd
          (Finset.dvd_prod_of_mem _ hvT)).trans (Ideal.map_le_iff_le_comap.2 le_rfl))) dvd_rfl
    · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hv
      exact (hfrob σ).choose_spec.2 hvT
  · rw [eq_top_iff, ← hU_gen, Subgroup.closure_le]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hw', hc⟩ := hwOf ⟨idealClass 𝔪 ⟨w.asIdeal, hw⟩, hU_fin.mem_toFinset.mpr ⟨w, hw, rfl⟩⟩
    rw [show (idealClass 𝔪 ⟨w.asIdeal, hw⟩ : RayClassGroup 𝔪) =
      (⟨idealClass 𝔪 ⟨w.asIdeal, hw⟩, hU_fin.mem_toFinset.mpr ⟨w, hw, rfl⟩⟩ : hU_fin.toFinset).1 from rfl, hc]
    exact Subgroup.subset_closure ⟨wOf ⟨_, _⟩, hw', ⟨(wOf ⟨_, _⟩).under (𝓞 F),
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
      ⟨rfl⟩⟩, rfl⟩
  · intro σ
    obtain ⟨Q, hQ⟩ := Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk (hfrob σ).choose_spec.1
    exact ⟨(hfrob σ).choose, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ)),
      ⟨Q.val, Q.2.1, hQ.ne_bot⟩, Q.2.2, hQ.mem_stabilizer⟩

theorem isZero_res_unitFiltration
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    [w.asIdeal.LiesOver v.asIdeal] [Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal] (n : ℕ)
    (U : Subgroup (w.adicCompletion H ≃ₐ[v.adicCompletion F] w.adicCompletion H)) [Fintype U]
    (m : ℤ) :
    IsZero (tateCohomology (Rep.res U.subtype (Rep.ofMulDistribMulAction
      (w.adicCompletion H ≃ₐ[v.adicCompletion F] w.adicCompletion H)
      (unitFiltration (w.adicCompletion H) n))) m) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isZero_tateCohomology_res_localIntegralUnits v w U m
  · let Kv := v.adicCompletion F; let Hw := w.adicCompletion H
    have : IsUnramified Kv Hw := HeightOneSpectrum.isUnramified_adicCompletion_of_isUnramifiedAt v w
    have : IsCyclic (Hw ≃ₐ[Kv] Hw) :=
      HeightOneSpectrum.isCyclic_algEquiv_adicCompletion_of_isUnramifiedAt v w
    have : IsCyclic U := inferInstance
    let M := Rep.ofMulDistribMulAction (Hw ≃ₐ[Kv] Hw) (unitFiltration Hw n)
    let ι : Rep.res U.subtype M ⟶ Rep.res U.subtype (localIntegralUnitsRep (F := F) (H := H) v w) :=
      (Rep.resFunctor U.subtype).map <| Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
        (Subgroup.inclusion (unitFiltration_antitone (Nat.zero_le n))).toAdditive.toIntLinearMap fun _ _ ↦ rfl
    have : Mono ι := (Rep.mono_iff_injective _).2 fun a b hab ↦ Additive.toMul.injective <| Subtype.ext <|
      congrArg (fun z : Additive (unitFiltration Hw 0) ↦ ((Additive.toMul z : unitFiltration Hw 0) : Hwˣ)) hab
    have : Finite ↑(cokernel ι) := by
      have := unitFiltration_isFiniteRelIndex_zero (K := Hw) n
      let f : unitFiltration Hw 0 ⧸ (unitFiltration Hw n).subgroupOf (unitFiltration Hw 0) →
          Additive (unitFiltration Hw 0) ⧸ LinearMap.range ((forget₂ (Rep ℤ U) (ModuleCat ℤ)).map ι).hom :=
        Quotient.lift (fun x ↦ QuotientAddGroup.mk (Additive.ofMul x)) fun x y hxy ↦
          QuotientAddGroup.eq.2 ⟨Additive.ofMul ⟨(x⁻¹ * y).1,
            (QuotientGroup.leftRel_apply (s := (unitFiltration Hw n).subgroupOf
              (unitFiltration Hw 0))).mp hxy⟩, rfl⟩
      have := Finite.of_surjective f fun q ↦ by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q; exact ⟨QuotientGroup.mk x.toMul, rfl⟩
      exact Finite.of_equiv _ (Limits.PreservesCokernel.iso (forget₂ _ (ModuleCat ℤ)) ι ≪≫
        ModuleCat.cokernelIsoRangeQuotient _).toLinearEquiv.toEquiv.symm
    have hq : TauCeti.TateCohomology.herbrandQuotient (Rep.res U.subtype M) = 1 := by
      rw [TauCeti.TateCohomology.herbrandQuotient_eq_of_mono_of_finite_cokernel ι]
      have := ModuleCat.subsingleton_of_isZero (isZero_tateCohomology_res_localIntegralUnits v w U 0)
      have := ModuleCat.subsingleton_of_isZero (isZero_tateCohomology_res_localIntegralUnits v w U (-1))
      rw [TauCeti.TateCohomology.herbrandQuotient_def, Nat.card_unique, Nat.card_unique, Nat.cast_one, div_one]
    have h0 : IsZero (tateCohomology (Rep.res U.subtype M) 0) := by
      refine ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 fun x ↦ ?_)
      induction x using TauCeti.TateCohomology.H0_induction_on with | h z => ?_
      rw [TauCeti.TateCohomology.H0π_eq_zero_iff, Submodule.submoduleOf, Submodule.mem_comap,
        Submodule.subtype_apply]
      let E := IntermediateField.fixedField U
      let := finiteIntermediateFieldValuativeRel Kv Hw E
      let := finiteIntermediateFieldTopology Kv Hw E
      have := finiteIntermediateField_valuativeExtension Kv Hw E
      have := finiteIntermediateField_isNonarchimedeanLocalField Kv Hw E
      have := IntermediateField.valuativeExtension_of_isNonarchimedeanLocalField (K := Kv) (Ω := Hw) E
      have : IsUnramified E Hw := IsUnramified.tower_top Kv E Hw
      let u : unitFiltration Hw n := Additive.toMul z.1
      let a : Eˣ := Units.mk0 ⟨((u : Hwˣ) : Hw), fun ⟨σ, hσ⟩ ↦
        congrArg (fun t : Additive (unitFiltration Hw n) ↦ (((Additive.toMul t : unitFiltration Hw n) :
          Hwˣ) : Hw)) (z.2 ⟨σ, hσ⟩)⟩ (by simp [Subtype.ext_iff, (u : Hwˣ).ne_zero])
      have haE : a ∈ unitFiltration E n := by
        by_cases ha1 : a = 1
        · rw [ha1]; exact (unitFiltration E n).one_mem
        · have hu1 : (u : Hwˣ) ≠ 1 := fun h ↦ ha1 (Units.ext (Subtype.ext (congrArg Units.val h)))
          have hlog := (mem_unitFiltration_iff_le_log_normalizedValuationWithZero_sub_one
            (K := Hw) hn.ne' hu1).1 u.2
          rw [show ((u : Hwˣ) : Hw) - 1 = algebraMap E Hw ((a : E) - 1) from rfl,
            normalizedValuationWithZero_algebraMap, IsUnramified.ramificationIndex_eq_one, pow_one] at hlog
          exact (mem_unitFiltration_iff_le_log_normalizedValuationWithZero_sub_one
            (K := E) hn.ne' ha1).2 hlog
      obtain ⟨y, hy, hya⟩ := (map_normUnits_unitFiltration E Hw n).ge haE
      let yM : (Rep.res U.subtype M).V := Additive.ofMul (⟨y, hy⟩ : unitFiltration Hw n)
      refine ⟨yM, Additive.toMul.injective <| Subtype.ext <| Units.ext ?_⟩
      let e : (Hw ≃ₐ[E] Hw) ≃* U := (IntermediateField.fixingSubgroupEquiv E).symm.trans
        (MulEquiv.subgroupCongr (IntermediateField.fixingSubgroup_fixedField U))
      have hs : Additive.toMul ((Rep.res U.subtype M).ρ.norm yM) =
          ∏ σ : U, σ.1 • (⟨y, hy⟩ : unitFiltration Hw n) := by
        rw [Representation.norm, LinearMap.sum_apply Finset.univ (Rep.res U.subtype M).ρ yM]
        change Additive.toMul (∑ σ : U, (Additive.ofMul (σ.1 • (⟨y, hy⟩ :
          unitFiltration Hw n)) : Additive (unitFiltration Hw n))) = _
        rw [toMul_sum]; rfl
      have hnorm : ((Additive.toMul ((Rep.res U.subtype M).ρ.norm yM) :
          unitFiltration Hw n) : Hwˣ) = ∏ σ : U, (σ.1 : Hw ≃ₐ[Kv] Hw) • (y : Hwˣ) := by
        erw [hs]; exact (map_prod (unitFiltration Hw n).subtype _ _).trans rfl
      have hnorm2 : (((Additive.toMul ((Rep.res U.subtype M).ρ.norm yM) :
          unitFiltration Hw n) : Hwˣ) : Hw) = ∏ σ : U, σ.1 (y : Hw) := by
        erw [hnorm]; change (Units.coeHom Hw) (∏ σ : U, (σ.1 : Hw ≃ₐ[Kv] Hw) • (y : Hwˣ)) = _
        rw [map_prod]; rfl
      refine hnorm2.trans ?_
      rw [Fintype.prod_equiv e.symm.toEquiv (fun σ : U ↦ σ.1 (y : Hw))
        (fun σ : Hw ≃ₐ[E] Hw ↦ σ (y : Hw)) fun σ ↦ by
          change σ.1 (y : Hw) = (e.symm σ) (y : Hw)
          simp [e, IntermediateField.coe_fixingSubgroupEquiv_apply],
        ← Algebra.norm_eq_prod_automorphisms E (y : Hw), ← Algebra.coe_normUnits (R := E) y]
      exact (congrArg (fun t : Eˣ ↦ algebraMap E Hw (t : E)) hya).trans rfl
    have h1 : IsZero (tateCohomology (Rep.res U.subtype M) (-1)) := by
      have := ModuleCat.isZero_iff_subsingleton.1 h0
      rw [TauCeti.TateCohomology.herbrandQuotient_def, Nat.card_unique, Nat.cast_one, one_div,
        inv_eq_one, Nat.cast_eq_one, Nat.card_eq_one_iff_unique] at hq
      exact ModuleCat.isZero_iff_subsingleton.2 hq.1
    rcases Int.emod_two_eq_zero_or_one m with hm | hm
    · exact h0.of_iso (Rep.FiniteCyclicGroup.periodicIso (Rep.res U.subtype M) m 0 (by rw [Int.ModEq, hm]; rfl))
    · exact h1.of_iso (Rep.FiniteCyclicGroup.periodicIso (Rep.res U.subtype M) m (-1) (by rw [Int.ModEq, hm]; rfl))

def semilocalUnitFiltration (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    Subgroup (v.adicCompletion F ⊗[F] H)ˣ :=
  ⨅ w : {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal},
    (unitFiltration (w.val.adicCompletion H) n).comap (Units.map ((Pi.evalMonoidHom (fun w' :
      {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal} ↦ w'.val.adicCompletion H) w).comp
      (v.adicCompletionSemilocalEquiv F (𝓞 H) H : _ →* _)))

omit [IsGalois F H] in
lemma smul_mem_semilocalUnitFiltration (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (g : GalG F H) {y : (v.adicCompletion F ⊗[F] H)ˣ} (hy : y ∈ semilocalUnitFiltration F H v n) :
    Units.map (Algebra.TensorProduct.baseChangeAutHom (v.adicCompletion F) H g : _ →* _) y ∈
      semilocalUnitFiltration F H v n := by
  simp only [semilocalUnitFiltration, Subgroup.mem_iInf, Subgroup.mem_comap] at hy ⊢
  intro w
  let w' := (liesOverEquivPrimesOver (𝓞 H) v).symm (g⁻¹ • liesOverEquivPrimesOver (𝓞 H) v w)
  have hw : w.val.asIdeal = g • w'.val.asIdeal := by
    simp [w', liesOverEquivPrimesOver_symm_apply, coe_smul_primesOver_ringOfIntegers,
      liesOverEquivPrimesOver_apply]
  rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
  simpa only [Units.coe_map, MonoidHom.coe_comp, Function.comp_apply, Pi.evalMonoidHom_apply,
    MonoidHom.coe_ofClass, semilocalEquiv_baseChangeAutHom g hw, ← map_one (completionCongr v g hw),
    ← map_sub, valued_completionCongr] using (HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff w'.1).1 (hy w')

def semilocalUnitFiltrationRep (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) : Rep ℤ (GalG F H) :=
  letI : MulDistribMulAction (GalG F H) (semilocalUnitFiltration F H v n) :=
    letI := MulDistribMulAction.compHom (v.adicCompletion F ⊗[F] H)ˣ
      (Algebra.TensorProduct.baseChangeAutHom (K := F) (v.adicCompletion F) H)
    letI : SMul (GalG F H) (semilocalUnitFiltration F H v n) :=
      ⟨fun g y ↦ ⟨Units.map (Algebra.TensorProduct.baseChangeAutHom (v.adicCompletion F) H g : _ →* _)
        y.1, smul_mem_semilocalUnitFiltration F H v n g y.2⟩⟩
    Subtype.coe_injective.mulDistribMulAction (semilocalUnitFiltration F H v n).subtype fun _ _ ↦ rfl
  Rep.ofMulDistribMulAction (GalG F H) (semilocalUnitFiltration F H v n)

def semilocalUnitFiltrationCoindIso (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) [w.asIdeal.LiesOver v.asIdeal] (n : ℕ) :
    semilocalUnitFiltrationRep F H v n ≅
      Rep.coind (MulAction.stabilizer (GalG F H) w.asIdeal).subtype (Rep.res (decompositionHom v w)
        (Rep.ofMulDistribMulAction (w.adicCompletion H ≃ₐ[v.adicCompletion F] w.adicCompletion H)
          (unitFiltration (w.adicCompletion H) n))) := by
  let compHom : semilocalUnitFiltration F H v n →* unitFiltration (w.adicCompletion H) n :=
    (Units.map ((Pi.evalMonoidHom (fun w' :
      {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal} ↦ w'.val.adicCompletion H) ⟨w, ‹_›⟩).comp
      (v.adicCompletionSemilocalEquiv F (𝓞 H) H : _ →* _)) |>.comp
      (semilocalUnitFiltration F H v n).subtype).codRestrict _ fun y ↦ by
        change Units.map _ (y : (v.adicCompletion F ⊗[F] H)ˣ) ∈ unitFiltration (w.adicCompletion H) n
        exact Subgroup.mem_iInf.1 y.2 ⟨w, ‹_›⟩
  let comp : Rep.res (MulAction.stabilizer (GalG F H) w.asIdeal).subtype (semilocalUnitFiltrationRep F H v n) ⟶
      Rep.res (decompositionHom v w) (Rep.ofMulDistribMulAction _ (unitFiltration (w.adicCompletion H) n)) :=
    Rep.ofHom ⟨compHom.toAdditive.toIntLinearMap, fun d ↦ LinearMap.ext fun y ↦
      Additive.toMul.injective <| Subtype.ext <| Units.ext <|
        (semilocalEquiv_baseChangeAutHom (w := ⟨w, ‹_›⟩) (w' := ⟨w, ‹_›⟩) (d : GalG F H)
          (MulAction.mem_stabilizer_iff.mp d.2).symm _).trans (DFunLike.congr_fun (decompositionHom_apply d) _).symm⟩
  let f := Rep.resCoindToHom _ _ _ comp
  refine Rep.mkIso (f.hom.ofBijective ?_)
  have hbij : Function.Bijective (semilocalUnitsToCoind v w).hom := by
    have h := (Representation.equivOfIso (semilocalUnitsCoindIso v w)).toLinearEquiv.bijective
    change Function.Bijective (semilocalUnitsCoindIso v w).hom.hom at h; rwa [semilocalUnitsCoindIso_hom] at h
  have hincl (y : semilocalUnitFiltration F H v n) (g : GalG F H) :
      ((Additive.toMul (((f.hom (Additive.ofMul y)).val g)) : unitFiltration (w.adicCompletion H) n) :
        (w.adicCompletion H)ˣ) = Additive.toMul (((semilocalUnitsToCoind v w).hom (Additive.ofMul y.1)).val g) :=
    Units.ext (semilocalUnitsToCoind_apply v w y.1 g).symm
  refine ⟨fun x y h ↦ Additive.toMul.injective <| Subtype.ext <| Additive.ofMul.injective <|
    hbij.injective <| Subtype.ext <| funext fun g ↦ Additive.toMul.injective <|
      (hincl (Additive.toMul x) g).symm.trans ((congrArg
        (fun F : Rep.coind (MulAction.stabilizer (GalG F H) w.asIdeal).subtype (Rep.res (decompositionHom v w)
          (Rep.ofMulDistribMulAction _ (unitFiltration (w.adicCompletion H) n))) ↦
            ((Additive.toMul (F.val g) : unitFiltration (w.adicCompletion H) n) : (w.adicCompletion H)ˣ)) h).trans
        (hincl (Additive.toMul y) g)), fun Gf ↦ ?_⟩
  let Gf' : Rep.coind (MulAction.stabilizer (GalG F H) w.asIdeal).subtype (decompositionUnitsRep (K := F) v w) :=
    ⟨fun g ↦ Additive.ofMul ((Additive.toMul (α := unitFiltration (w.adicCompletion H) n) (Gf.val g)).1),
      fun d g ↦ congrArg (fun z ↦ Additive.ofMul ((Additive.toMul (α := unitFiltration (w.adicCompletion H) n) z).1))
        (Gf.2 d g)⟩
  obtain ⟨y, hy⟩ := hbij.surjective Gf'
  let y' : (v.adicCompletion F ⊗[F] H)ˣ := Additive.toMul (α := (v.adicCompletion F ⊗[F] H)ˣ) y
  have hy_mem : y' ∈ semilocalUnitFiltration F H v n := by
    simp only [semilocalUnitFiltration, Subgroup.mem_iInf, Subgroup.mem_comap]
    intro w'; have := w'.2
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w'.1.asIdeal w.asIdeal (GalG F H)
    have heq : v.adicCompletionSemilocalEquiv F (𝓞 H) H
        (Algebra.TensorProduct.baseChangeAutHom (v.adicCompletion F) H g y') ⟨w, ‹_›⟩ =
        ((Additive.toMul (α := unitFiltration (w.adicCompletion H) n) (Gf.val g) :
          unitFiltration (w.adicCompletion H) n) : (w.adicCompletion H)ˣ) := by
      rw [← semilocalUnitsToCoind_apply v w y' g]
      change ((Additive.toMul (((semilocalUnitsToCoind v w).hom y).val g) : (w.adicCompletion H)ˣ) :
        w.adicCompletion H) = _
      rw [hy]; rfl
    rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]; rw [semilocalEquiv_baseChangeAutHom g hg.symm] at heq
    simpa only [Units.coe_map, MonoidHom.coe_comp, Function.comp_apply, Pi.evalMonoidHom_apply,
      MonoidHom.coe_ofClass, ← heq, ← map_one (completionCongr v g hg.symm), ← map_sub, valued_completionCongr] using
      (HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff w).1
        (Additive.toMul (α := unitFiltration (w.adicCompletion H) n) (Gf.val g)).2
  refine ⟨Additive.ofMul ⟨y', hy_mem⟩, Subtype.ext <| funext fun g ↦ Additive.toMul.injective <| Subtype.ext ?_⟩
  have hval := congrArg (fun F ↦ Additive.toMul (α := (w.adicCompletion H)ˣ) (F.val g)) hy
  refine (hincl ⟨y', hy_mem⟩ g).trans ?_
  rw [show (Additive.ofMul (y' : (v.adicCompletion F ⊗[F] H)ˣ) : semilocalUnitsRep H v) = y from ofMul_toMul y]
  exact hval

omit [IsGalois F H] in
theorem smoothIdelesToIdeleClassAux_surjective_of_rayClassSubgroupS
    (S' T : Finset (HeightOneSpectrum (𝓞 F))) (hS' : rayClassSubgroupS F H S' T = ⊤) :
    Function.Surjective (smoothIdelesToIdeleClassAux F H S' T).hom := by
  let 𝔪 := smoothingModulusT F H T
  have hgen : ∀ r ∈ rayClassSubgroupS F H S' T, ∃ z ∈ smoothIdelesSubgroup F H S' T, rayClassQuotient 𝔪 z = r := by
    intro r hr; induction hr using Subgroup.closure_induction with
    | mem _ h =>
      obtain ⟨w, hw, ⟨v, hvS', hlo⟩, rfl⟩ := h
      obtain ⟨π, hπu⟩ := exists_isUniformizer (w.adicCompletion H)
      let z := IdeleGroup.ofAdicCompletion (𝓞 H) H w π
      refine ⟨z, ⟨mem_sIdeles_iff.2 fun w' hw' ↦ by
        by_cases hww : w' = w
        · subst hww; exact absurd ((HeightOneSpectrum.ext hlo.over.symm : w'.under (𝓞 F) = v) ▸ hvS') hw'
        · simp [z, HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w' hww],
        mem_ideleCongrOneSubgroup_iff.mpr ⟨fun w' hw' ↦ by
          have hne : w' ≠ w := fun h ↦ by
            subst h; exact (NumberFieldArithmetic.mem_integralIdealsAway_iff.mp hw).2 w'
              ((Modulus.mem_support_iff 𝔪 w').mpr hw') dvd_rfl
          simp [z, HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w' hne],
          fun _ _ ↦ by simp [z, InfinitePlace.ideleInfiniteCoord_ofAdicCompletion]⟩⟩, ?_⟩
      rw [← IdeleClassGroup.ofAdicCompletion_apply, rayClassQuotient_ofAdicCompletion_of_isUniformizer hπu
        (NumberFieldArithmetic.integralIdealsAwayHom H 𝔪.support ⟨w.asIdeal, hw⟩)
        (by simp [NumberFieldArithmetic.coe_integralIdealsAwayHom]), ← idealClass_apply]
    | one => exact ⟨1, (smoothIdelesSubgroup F H S' T).one_mem, by simp⟩
    | mul _ _ _ _ h₁ h₂ =>
      obtain ⟨z₁, hz₁, h₁⟩ := h₁; obtain ⟨z₂, hz₂, h₂⟩ := h₂
      exact ⟨z₁ * z₂, (smoothIdelesSubgroup F H S' T).mul_mem hz₁ hz₂, by simp [h₁, h₂]⟩
    | inv _ _ h => obtain ⟨z, hz, h⟩ := h; exact ⟨z⁻¹, (smoothIdelesSubgroup F H S' T).inv_mem hz, by simp [h]⟩
  intro c
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul c)
  obtain ⟨α, hα⟩ := exists_unitEmbedding_mul_mem_ideleCongrOneSubgroup 𝔪 y
  obtain ⟨z, hz, hz_eq⟩ := hgen (rayClassQuotient 𝔪 (IdeleGroup.unitEmbedding (𝓞 H) H α * y))
    (hS'.symm ▸ Subgroup.mem_top _)
  have hw_ker : ((IdeleGroup.unitEmbedding (𝓞 H) H α * y * z⁻¹ : IdeleGroup (𝓞 H) H) :
      IdeleClassGroup (𝓞 H) H) ∈ raySubgroup 𝔪 := by
    rw [← ker_rayClassQuotient 𝔪, MonoidHom.mem_ker]
    change rayClassQuotient 𝔪 ((IdeleGroup.unitEmbedding (𝓞 H) H α * y : IdeleGroup (𝓞 H) H) *
      (z : IdeleClassGroup (𝓞 H) H)⁻¹) = 1
    simp [hz_eq]
  obtain ⟨u, hu, hu_eq⟩ := mem_raySubgroup_iff.mp hw_ker
  have hu_sm : u ∈ smoothIdelesSubgroup F H S' T :=
    ⟨mem_sIdeles_iff.2 fun w _ ↦ ideleCongruenceSubgroup.valued_ideleFiniteCoord_eq_one hu w,
      ideleCongruenceSubgroup_le_ideleCongrOneSubgroup 𝔪 hu⟩
  refine ⟨Additive.ofMul ⟨u * z, (smoothIdelesSubgroup F H S' T).mul_mem hu_sm hz⟩, ?_⟩
  rw [Additive.toMul.injective hy.symm]
  refine congrArg Additive.ofMul ?_
  have hmap : Additive.toMul ((smoothIdelesToIdeleClassAux F H S' T).hom
      (Additive.ofMul ⟨u * z, (smoothIdelesSubgroup F H S' T).mul_mem hu_sm hz⟩)) =
      QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 H) H) (u * z) := by
    rw [smoothIdelesToIdeleClassAux]; erw [Rep.hom_comp, LinearMap.comp_apply, idelesToIdeleClass_hom_apply]; rfl
  refine hmap.trans ?_
  have hmk : QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 H) H) z = (z : IdeleClassGroup (𝓞 H) H) := rfl
  rw [map_mul, hu_eq, hmk, ← QuotientGroup.mk_mul, inv_mul_cancel_right, QuotientGroup.mk_mul]
  rw [(QuotientGroup.eq_one_iff _).2 (MonoidHom.mem_range.mpr ⟨α, rfl⟩), one_mul]; rfl

end Lib.BrumerStark.RitterWeiss
