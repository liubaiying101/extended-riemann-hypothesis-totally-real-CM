module

public import Lib.BrumerStark.DyadicRW.ConeDef
import Lib.Adelic.Adeles.Basic
import Lib.BrumerStark.Selmer.Defs
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.Tactic.Lemma

/-!
# Ray-Class Quotient Map for `DyadicCone` (DKSW Lemma 4.5, BS2 Lemma 2.1)

The `ℤ[G]`-linear surjection `C_H → Cl_S^T(H)` (`ideleClassToRayClassSLinear`) and the inclusion of its
kernel in the local relations `coneRelSubmodule`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra AdeleGaloisAction

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

section ExactSequence

open scoped Pointwise

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

omit [NumberField F] [IsGalois F H] in
private lemma ideleFiniteCoord_smul' (σ : H ≃ₐ[F] H) (x : IdeleGroup (𝓞 H) H)
    {w w' : HeightOneSpectrum (𝓞 H)} (hw : ∀ z : H, w'.valuation H (σ z) = w.valuation H z) :
    (w'.ideleFiniteCoord (σ • x) : w'.adicCompletion H) =
      HeightOneSpectrum.adicCompletionCongr w w' σ.toRingEquiv hw (w.ideleFiniteCoord x) := by
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, ← IdeleGroup.coe_toFiniteIdele, toFiniteIdele_smul,
    Units.coe_map, MonoidHom.coe_ofClass, finiteAdeleGaloisAction_apply,
    finiteAdeleEquiv_apply_eq_adicCompletionCongr σ.toRingEquiv hw,
    HeightOneSpectrum.coe_ideleFiniteCoord, ← IdeleGroup.coe_toFiniteIdele]

omit [IsGalois F H] in
private lemma val_actPlace_inv' (σ : H ≃ₐ[F] H) (w : HeightOneSpectrum (𝓞 H)) (z : H) :
    w.valuation H (σ z) = (actPlace σ⁻¹ w).valuation H z := by
  simpa [← actPlace_mul] using valuation_actPlace σ (actPlace σ⁻¹ w) z

omit [IsGalois F H] in
private lemma smul_mem_ideleCongruenceSubgroup' (T : Finset (HeightOneSpectrum (𝓞 F)))
    (σ : H ≃ₐ[F] H) {x : IdeleGroup (𝓞 H) H}
    (hx : x ∈ ideleCongruenceSubgroup (smoothingModulusT F H T)) :
    σ • x ∈ ideleCongruenceSubgroup (smoothingModulusT F H T) := by
  set 𝔪 := smoothingModulusT F H T; rw [mem_ideleCongruenceSubgroup_iff] at hx ⊢
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_, fun _ hu ↦ absurd hu (by simp [𝔪, smoothingModulusT])⟩
  · have hw' : ¬ (actPlace σ⁻¹ w).asIdeal ∣ 𝔪.finitePart := by
      rwa [← Modulus.mem_support_iff, actPlace_mem_support_iff, Modulus.mem_support_iff]
    rw [ideleFiniteCoord_smul' F H σ x (val_actPlace_inv' F H σ w), valued_adicCompletionCongr]; exact hx.1 _ hw'
  · have hw' : (actPlace σ⁻¹ w).asIdeal ∣ 𝔪.finitePart := by
      rwa [← Modulus.mem_support_iff, actPlace_mem_support_iff, Modulus.mem_support_iff]
    rw [ideleFiniteCoord_smul' F H σ x (val_actPlace_inv' F H σ w),
      ← map_one (adicCompletionCongr (actPlace σ⁻¹ w) w σ.toRingEquiv (val_actPlace_inv' F H σ w)),
      ← map_sub, valued_adicCompletionCongr, ← smoothingModulusT_exponent_actPlace T σ⁻¹ w]; exact hx.2.1 _ hw'

private lemma notMem_support_to_integral' {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} {w : HeightOneSpectrum (𝓞 K)} (hw : w ∉ 𝔪.support) :
    w.asIdeal ∈ integralIdealsPrimeTo 𝔪 :=
  Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff.mpr ⟨w.ne_bot, fun v hv hdvd ↦
    hw ((HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd hdvd))) ▸ hv)⟩)

omit [IsGalois F H] in
/-- Galois equivariance of `rayClassQuotient (smoothingModulusT F H T)`. -/
theorem rayClassQuotient_smul_eq (T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H)
    (c : IdeleClassGroup (𝓞 H) H) :
    rayClassQuotient (smoothingModulusT F H T) (σ • c) =
      rayClassAutT T σ (rayClassQuotient (smoothingModulusT F H T) c) := by
  set 𝔪 := smoothingModulusT F H T
  suffices (rayClassQuotient 𝔪).comp (MulDistribMulAction.toMonoidHom _ σ) =
      (rayClassAutT T σ).comp (rayClassQuotient 𝔪) from DFunLike.congr_fun this c
  refine ideleClassGroup_hom_ext_of_raySubgroup_le (𝔪 := 𝔪) ?_ ?_ fun w hw π hπ ↦ ?_
  · rintro c' hc'; obtain ⟨x, hx, rfl⟩ := mem_raySubgroup_iff.mp hc'
    change rayClassQuotient 𝔪 (σ • (x : IdeleClassGroup (𝓞 H) H)) = 1
    rw [ideleClass_smul_mk, ← MonoidHom.mem_ker, ker_rayClassQuotient]
    exact mem_raySubgroup_iff.mpr ⟨σ • x, smul_mem_ideleCongruenceSubgroup' F H T σ hx, rfl⟩
  · intro c' hc'; change rayClassAutT T σ (rayClassQuotient 𝔪 c') = 1; rw [(ker_rayClassQuotient 𝔪).ge hc', map_one]
  · have hw_cop := notMem_support_to_integral' hw; have hsw_cop := notMem_support_to_integral' ((actPlace_mem_support_iff T σ w).not.mpr hw)
    let hw_val : ∀ z : H, (actPlace σ w).valuation H (σ z) = w.valuation H z := valuation_actPlace σ w
    let π' : ((actPlace σ w).adicCompletion H)ˣ := Units.map (HeightOneSpectrum.adicCompletionCongr w (actPlace σ w) σ.toRingEquiv hw_val).toMonoidHom π
    have hπ' : IsUniformizer ((actPlace σ w).adicCompletion H) π' := by
      rw [HeightOneSpectrum.isUniformizer_iff_valued_eq_exp_neg_one] at hπ ⊢
      change Valued.v (HeightOneSpectrum.adicCompletionCongr w (actPlace σ w) σ.toRingEquiv hw_val (π : w.adicCompletion H)) = WithZero.exp (-1)
      rwa [HeightOneSpectrum.valued_adicCompletionCongr]
    have hsmul_idele : σ • IdeleGroup.ofAdicCompletion (𝓞 H) H w π = IdeleGroup.ofAdicCompletion (𝓞 H) H (actPlace σ w) π' := by
      refine IdeleGroup.ext (fun u ↦ Units.ext ?_) (fun v ↦ Units.ext ?_)
      · rw [InfinitePlace.coe_ideleInfiniteCoord, coe_idele_smul, adeleGaloisAction_fst]
        have h1 : (IdeleGroup.ofAdicCompletion (𝓞 H) H w π : AdeleRing (𝓞 H) H).1 = 1 := funext fun _ ↦ by simp
        rw [h1, map_one, Pi.one_apply, InfinitePlace.ideleInfiniteCoord_ofAdicCompletion, Units.val_one]
      · by_cases hv : v = actPlace σ w
        · subst hv; rw [ideleFiniteCoord_smul' F H σ _ hw_val, HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self, HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self]; rfl
        · have hne : actPlace σ⁻¹ v ≠ w := fun h ↦ hv (by have h' := congrArg (actPlace σ) h; rwa [← actPlace_mul, mul_inv_cancel, actPlace_one] at h')
          rw [ideleFiniteCoord_smul' F H σ _ (val_actPlace_inv' F H σ v), HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne _ hne, HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne _ hv, Units.val_one, map_one]; simp
    have h1 := rayClassQuotient_ofAdicCompletion_of_isUniformizer (𝔪 := 𝔪) hπ (NumberFieldArithmetic.integralIdealsAwayHom H 𝔪.support ⟨w.asIdeal, hw_cop⟩) (NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪.support ⟨w.asIdeal, hw_cop⟩)
    have h2 := rayClassQuotient_ofAdicCompletion_of_isUniformizer (𝔪 := 𝔪) hπ' (NumberFieldArithmetic.integralIdealsAwayHom H 𝔪.support ⟨(actPlace σ w).asIdeal, hsw_cop⟩) (NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪.support ⟨(actPlace σ w).asIdeal, hsw_cop⟩)
    simp only [IdeleClassGroup.ofAdicCompletion_apply] at h1 h2 ⊢
    change rayClassQuotient 𝔪 (σ • (IdeleGroup.ofAdicCompletion (𝓞 H) H w π : IdeleClassGroup (𝓞 H) H)) = rayClassAutT T σ (rayClassQuotient 𝔪 (IdeleGroup.ofAdicCompletion (𝓞 H) H w π))
    rw [ideleClass_smul_mk, hsmul_idele, h2, h1, ← idealClass_apply, ← idealClass_apply, rayClassAutT_idealClass]; exact congrArg (idealClass 𝔪) (Subtype.ext (asIdeal_actPlace σ w))

/-- Canonical `ℤ[G]`-linear projection `C_H → Cl_S^T(H)`. -/
def ideleClassToRayClassSLinear (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    (ideleClassRep F H).ρ.asModule →ₗ[MonoidAlgebra ℤ (GalG F H)] rayClassSModule F H S T :=
  repHomAsLinear <|
    Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      ((QuotientGroup.mk' (rayClassSubgroupS F H S T)).comp
        (rayClassQuotient (smoothingModulusT F H T))).toAdditive.toIntLinearMap
      fun σ c ↦ Additive.toMul.injective <| by
        change QuotientGroup.mk (rayClassQuotient (smoothingModulusT F H T) (σ • c.toMul)) =
          QuotientGroup.mk (rayClassAutT T σ (rayClassQuotient (smoothingModulusT F H T) c.toMul))
        rw [rayClassQuotient_smul_eq F H T σ c.toMul]

omit [IsGalois F H] in
lemma cex_ideleClassToRayClassSLinear_apply (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (c : (ideleClassRep F H).ρ.asModule) :
    (rayClassSRep F H S T).asModuleEquiv (ideleClassToRayClassSLinear F H S T c) =
      Additive.ofMul (QuotientGroup.mk (rayClassQuotient (smoothingModulusT F H T)
        (Additive.toMul ((ideleClassRep F H).ρ.asModuleEquiv c)))) := by
  erw [repHomAsLinear_apply]

/-- The projection `C_H → Cl_S^T(H)` is surjective. -/
theorem ideleClassToRayClassSLinear_surjective (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    Function.Surjective (ideleClassToRayClassSLinear F H S T) := by
  intro x
  let _ := ‹IsGalois F H›
  obtain ⟨r, hr⟩ := QuotientGroup.mk_surjective (Additive.toMul ((rayClassSRep F H S T).asModuleEquiv x))
  obtain ⟨c, hc⟩ := rayClassQuotient_surjective (smoothingModulusT F H T) r
  refine ⟨(ideleClassRep F H).ρ.asModuleEquiv.symm (Additive.ofMul c), ?_⟩
  apply (rayClassSRep F H S T).asModuleEquiv.injective
  rw [cex_ideleClassToRayClassSLinear_apply]
  erw [LinearEquiv.apply_symm_apply]
  apply Additive.toMul.injective
  erw [toMul_ofMul, hc, hr]

omit [IsGalois F H] in
lemma cex_smoothSIdelesToIdeleClass_hom_apply_ (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (x : Additive (smoothSIdeles F H S T)) :
    (smoothSIdelesToIdeleClass F H S T).hom (x : smoothSIdelesRep F H S T) =
      Additive.ofMul ((x.toMul : IdeleGroup (𝓞 H) H) : IdeleClassGroup (𝓞 H) H) := by
  dsimp only [smoothSIdelesToIdeleClass]
  change (idelesToIdeleClass F H).hom _ = _
  rw [idelesToIdeleClass_hom_apply]; rfl

omit [IsGalois F H] in
lemma cex_rayClassQuotient_smoothSIdeles_mem (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (x : smoothSIdeles F H S T) :
    rayClassQuotient (smoothingModulusT F H T) (x.1 : IdeleClassGroup (𝓞 H) H) ∈
      rayClassSubgroupS F H S T := by
  classical
  set 𝔪 := smoothingModulusT F H T; set a := IdeleGroup.toFiniteIdele (𝓞 H) H x.1
  rw [rayClassQuotient_mk_of_mem x.2.2]
  have hmem := toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo x.2.2
  let s := (FiniteAdeleRing.hasFiniteMulSupport_unitOfPrime_zpow_adicOrd a).toFinset
  have hw_prop : ∀ w ∈ s, w ∈ primesOverFinset F H S ∧ w ∉ 𝔪.support := fun w hw ↦ by
    have hne : FiniteAdeleRing.adicOrd a w ≠ 0 := fun h0 ↦ by
      have hm := (Set.Finite.mem_toFinset _).mp hw; simp [Function.mem_mulSupport, h0] at hm
    refine ⟨by_contra fun hnot ↦ hne (FiniteAdeleRing.adicOrd_eq_zero_iff.mpr ?_), fun hsup ↦ hne ?_⟩
    · have hwS : w ∉ primesAbove (𝓞 F) (𝓞 H) (S : Set _) := fun hmemS ↦
        hnot ⟨HeightOneSpectrum.under (𝓞 F) w, Finset.mem_coe.mp ((mem_primesAbove_iff (𝓞 F) (𝓞 H) (S : Set _) w).1 hmemS), ⟨rfl⟩⟩
      rw [IdeleGroup.coe_toFiniteIdele, ← HeightOneSpectrum.coe_ideleFiniteCoord]
      exact mem_sIdeles_iff.1 x.2.1 w fun h ↦ hwS ((mem_primesAbove_iff (𝓞 F) (𝓞 H) (S : Set _) w).2 h)
    · have hcnt := (NumberFieldArithmetic.mem_idealsAway_iff.mp hmem) w hsup
      rwa [FiniteAdeleRing.count_coe_toFractionalIdeal] at hcnt
  let f : HeightOneSpectrum (𝓞 H) → idealsPrimeTo 𝔪 := fun w ↦
    if hw : w ∈ s then NumberFieldArithmetic.integralIdealsAwayHom H 𝔪.support
      ⟨w.asIdeal, notMem_support_to_integral' (hw_prop w hw).2⟩ ^ FiniteAdeleRing.adicOrd a w else 1
  have hprod : (⟨FiniteAdeleRing.toFractionalIdeal a, hmem⟩ : idealsPrimeTo 𝔪) = ∏ w ∈ s, f w := by
    apply Subtype.ext; change FiniteAdeleRing.toFractionalIdeal a = (idealsPrimeTo 𝔪).subtype (∏ w ∈ s, f w)
    rw [map_prod, FiniteAdeleRing.toFractionalIdeal_apply,
      finprod_eq_prod_of_mulSupport_subset _ (s := s) (fun _ h ↦ (Set.Finite.mem_toFinset _).mpr h)]
    have hp {M : Type} [CommMonoid M] (g : HeightOneSpectrum (𝓞 H) → Mˣ) (t : Finset (HeightOneSpectrum (𝓞 H))) :
        Units.val (∏ w ∈ t, g w) = ∏ w ∈ t, Units.val (g w) := by
      induction t using Finset.induction_on with | empty => simp | insert w s hw ih => simp [Finset.prod_insert hw, ih]
    refine Units.ext (by
      rw [hp (fun i ↦ i.unitOfPrime H ^ FiniteAdeleRing.adicOrd a i) s, hp (fun w ↦ (idealsPrimeTo 𝔪).subtype (f w)) s]
      refine Finset.prod_congr rfl fun w hw ↦ ?_
      simp only [f, dite_eq_left_of_eq_true (eq_true hw), map_zpow, Subgroup.coe_subtype, Units.val_zpow_eq_zpow_val]
      congr 1; exact congrArg Units.val (Units.ext (by rw [NumberFieldArithmetic.coe_integralIdealsAwayHom, coe_unitOfPrime])))
  rw [hprod, map_prod]; refine Subgroup.prod_mem _ fun w hw ↦ ?_
  simp only [f, dite_eq_left_of_eq_true (eq_true hw), map_zpow]
  exact Subgroup.zpow_mem (rayClassSubgroupS F H S T)
    (Subgroup.subset_closure ⟨w, notMem_support_to_integral' (hw_prop w hw).2, (hw_prop w hw).1, (idealClass_apply 𝔪 _).symm⟩) _

/-- Every element in `ker(C_H → Cl_S^T(H))` lies in `im(J_{S, T} → C_H)`, hence maps into
`coneRelSubmodule`. -/
theorem ideleClass_to_rayClassS_ker_le_coneRel (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (C : DyadicPlaceChoice F H) :
    LinearMap.ker (ideleClassToRayClassSLinear F H S T) ≤
      LinearMap.ker ((coneRelSubmodule F H S T C).mkQ ∘ₗ ideleClassToConeKer F H S) := by
  classical
  set 𝔪 := smoothingModulusT F H T; intro c hc; rw [LinearMap.mem_ker] at hc ⊢
  have hmem : rayClassQuotient 𝔪 (Additive.toMul ((ideleClassRep F H).ρ.asModuleEquiv c)) ∈ rayClassSubgroupS F H S T := by
    have h0 := congrArg (fun z ↦ Additive.toMul ((rayClassSRep F H S T).asModuleEquiv z)) hc
    rw [cex_ideleClassToRayClassSLinear_apply, map_zero, toMul_ofMul, toMul_zero] at h0
    exact (QuotientGroup.eq_one_iff _).mp h0
  let K : Subgroup (RayClassGroup 𝔪) := Subgroup.map ((rayClassQuotient 𝔪).comp (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 H) H))) (smoothSIdeles F H S T)
  have hsub : rayClassSubgroupS F H S T ≤ K := by
    rw [rayClassSubgroupS, Subgroup.closure_le]; rintro _ ⟨w, hw, ⟨v, hvS, hlo⟩, rfl⟩
    have hw_sup : w ∉ 𝔪.support := fun h ↦ (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp hw)).2 w h dvd_rfl
    obtain ⟨π, hπ⟩ := exists_isUniformizer (w.adicCompletion H); let y : IdeleGroup (𝓞 H) H := IdeleGroup.ofAdicCompletion (𝓞 H) H w π
    refine ⟨y, ⟨mem_sIdeles_iff.2 fun w' hw' ↦ by
      have hne : w' ≠ w := fun h ↦ hw' (h ▸ Finset.mem_coe.mpr ((HeightOneSpectrum.ext hlo.over.symm : HeightOneSpectrum.under (𝓞 F) w = v) ▸ hvS))
      simp [y, HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne _ hne],
      mem_ideleCongrOneSubgroup_iff.2 ⟨fun w' hw' ↦ by
        have hne : w' ≠ w := fun h ↦ hw_sup ((Modulus.mem_support_iff 𝔪 w).mpr (h ▸ hw'))
        simp [y, HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne _ hne], fun _ hu ↦ absurd hu (by simp [smoothingModulusT])⟩⟩, ?_⟩
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, ← IdeleClassGroup.ofAdicCompletion_apply, idealClass_apply]
    exact rayClassQuotient_ofAdicCompletion_of_isUniformizer (𝔪 := 𝔪) hπ (NumberFieldArithmetic.integralIdealsAwayHom H 𝔪.support ⟨w.asIdeal, hw⟩) (NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪.support ⟨w.asIdeal, hw⟩)
  obtain ⟨y, ⟨hy₁, hy₂⟩, hyc⟩ := hsub hmem
  have hker : (Additive.toMul ((ideleClassRep F H).ρ.asModuleEquiv c) : IdeleClassGroup (𝓞 H) H) *
      (y : IdeleClassGroup (𝓞 H) H)⁻¹ ∈ (rayClassQuotient 𝔪).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ← QuotientGroup.mk'_apply (IdeleGroup.principalSubgroup (𝓞 H) H) y, ← MonoidHom.comp_apply (rayClassQuotient 𝔪), hyc, mul_inv_cancel]
  rw [ker_rayClassQuotient] at hker; obtain ⟨z, hz_mem, hzc⟩ := mem_raySubgroup_iff.mp hker
  let j₀ : Additive (smoothSIdeles F H S T) := Additive.ofMul ⟨z * y,
    ⟨(sIdeles (K := F) H (S : Set _)).mul_mem (mem_sIdeles_iff.2 fun w _ ↦ ideleCongruenceSubgroup.valued_ideleFiniteCoord_eq_one hz_mem w) hy₁,
      (ideleCongrOneSubgroup 𝔪).mul_mem (ideleCongruenceSubgroup_le_ideleCongrOneSubgroup 𝔪 hz_mem) hy₂⟩⟩
  let j : (smoothSIdelesRep F H S T).ρ.asModule := (smoothSIdelesRep F H S T).ρ.asModuleEquiv.symm j₀
  have hj : repHomAsLinear (smoothSIdelesToIdeleClass F H S T) j = c := by
    apply (ideleClassRep F H).ρ.asModuleEquiv.injective; rw [repHomAsLinear_apply]
    have hj0 : (smoothSIdelesRep F H S T).ρ.asModuleEquiv j = j₀ :=
      (smoothSIdelesRep F H S T).ρ.asModuleEquiv.apply_symm_apply j₀
    rw [hj0, cex_smoothSIdelesToIdeleClass_hom_apply_]; apply Additive.toMul.injective
    erw [toMul_ofMul]
    change ((z * y : IdeleGroup (𝓞 H) H) : IdeleClassGroup (𝓞 H) H) = _
    rw [QuotientGroup.mk_mul, ← QuotientGroup.mk'_apply, hzc, inv_mul_cancel_right]
  rw [← hj, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact Submodule.subset_span (Or.inl ⟨j, rfl⟩)

end ExactSequence

end Lib.BrumerStark.DyadicRW
