module

public import Lib.BrumerStark.RitterWeiss.GlobalDiagram
public import Lib.BrumerStark.Selmer.Defs
import Lib.Adelic.Adeles.Basic
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RepresentationTheory.Homological.TateCohomology.NakayamaRim

/-!
# The Ritter–Weiss Module `∇_S` and `T`-Smoothed `∇_S^T`

Constructs the Ritter–Weiss module `∇_S` and its `T`-smoothed refinement `∇_S^T` for a finite
Galois extension `H / F` of number fields and disjoint finite sets of finite primes `S, T` of `F`
(using the finite-`T` definitions from `Lib.BrumerStark.Core.Defs` and `Lib.BrumerStark.Selmer.Defs`),
following Dasgupta–Kakde, *Ann. of Math.* **197** (2023), §6 and Appendix A:

* `smoothSUnits`, `smoothSUnitsRep`: the `(S, T)`-units `U_{H,S,T} = U_{H,S} ∩ H_T^×` as a
  `Rep ℤ Gal(H/F)`.
* `RitterWeissData`: packages `∇_S^T`, `V^θ`, `B^θ`, the 4-term exact sequence
  `0 → U_{H,S,T} → V^θ → B^θ → ∇_S^T → 0` (DK eq. (146)), and the fundamental exact sequence
  `0 → Cl_S^T(H) → ∇_S^T → X_{H,S} → 0` (DK eq. (148)).
* `exists_ritterWeissData`, `ritterWeissModule`, `ritterWeissModuleUnsmoothed`: construction of
  `∇_S^T` and `∇_S = ∇_S^∅`.
* Finite generation of `∇_S^T` and projective dimension `≤ 1` of `V^θ` (and of `∇_S^T` when
  `U_{H,S,T}` is trivial) via Nakayama–Rim (`Rep.projective_ker_of_isZero_res`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra

namespace Lib.BrumerStark.RitterWeiss

section General

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

/-- The `(S, T)`-units `U_{H,S,T} = U_{H,S} ∩ H_T^×` of `H`. -/
def smoothSUnits (S T : Finset (HeightOneSpectrum (𝓞 F))) : Subgroup Hˣ :=
  ((HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set _)).unit H) ⊓ smoothUnits F H T

theorem smul_mem_smoothSUnits {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (S T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H) {u : Hˣ}
    (hu : u ∈ smoothSUnits F H S T) :
    σ • u ∈ smoothSUnits F H S T := by
  refine ⟨?_, ?_⟩
  · exact (σ • (⟨u, hu.1⟩ : (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set _)).unit H)).2
  · rw [AlgEquiv.smul_units_def]
    exact mem_congruenceSubgroup.mpr
      (isCongrOne_smoothingModulusT_map F H T σ (mem_congruenceSubgroup.mp hu.2))

instance instMulDistribMulActionSmoothSUnits (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    MulDistribMulAction (H ≃ₐ[F] H) (smoothSUnits F H S T) :=
  letI : SMul (H ≃ₐ[F] H) (smoothSUnits F H S T) :=
    ⟨fun σ u ↦ ⟨σ • u.1, smul_mem_smoothSUnits S T σ u.2⟩⟩
  Subtype.coe_injective.mulDistribMulAction (smoothSUnits F H S T).subtype fun _ _ ↦ rfl

/-- The `(S, T)`-units `U_{H,S,T}` as a `Rep ℤ Gal(H/F)`. -/
abbrev smoothSUnitsRep (S T : Finset (HeightOneSpectrum (𝓞 F))) : Rep ℤ (GalG F H) :=
  Rep.ofMulDistribMulAction (GalG F H) (smoothSUnits F H S T)

/-- **Ritter–Weiss module data** for `(H/F, S, T)` (DK §6 (P1) & Appendix A, eqs. (146)–(148)):
packages `∇_S^T` together with its presentation `0 → U_{H,S,T} → V^θ → B^θ → ∇_S^T → 0` and
the canonical short exact sequence `0 → Cl_S^T(H) → ∇_S^T → X_{H,S} → 0`. -/
structure RitterWeissData (S T : Finset (HeightOneSpectrum (𝓞 F))) where
  nabla : Rep ℤ (GalG F H)
  Vθ : Rep ℤ (GalG F H)
  Bθ : Rep ℤ (GalG F H)
  uToV : smoothSUnitsRep F H S T ⟶ Vθ
  vToB : Vθ ⟶ Bθ
  bToNabla : Bθ ⟶ nabla
  uToV_comp_vToB : uToV ≫ vToB = 0
  vToB_comp_bToNabla : vToB ≫ bToNabla = 0
  mono_uToV : Mono uToV
  exact_uV_vB : (ShortComplex.mk uToV vToB uToV_comp_vToB).Exact
  exact_vB_bN : (ShortComplex.mk vToB bToNabla vToB_comp_bToNabla).Exact
  epi_bToNabla : Epi bToNabla
  clToNabla : Rep.of (rayClassSRep F H S T) ⟶ nabla
  nablaToX : nabla ⟶ degreeZeroPlacesRep F H S
  clToNabla_comp_nablaToX : clToNabla ≫ nablaToX = 0
  p1_shortExact : (ShortComplex.mk clToNabla nablaToX clToNabla_comp_nablaToX).ShortExact
  fg_Vθ : Module.Finite ℤ Vθ.V
  ct_Vθ : ∀ (U : Subgroup (GalG F H)) [Fintype U] (n : ℤ),
    IsZero (tateCohomology (Rep.res U.subtype Vθ) n)
  fg_Bθ : Module.Finite ℤ Bθ.V
  proj_Bθ : Module.Projective (MonoidAlgebra ℤ (GalG F H)) Bθ.ρ.asModule

/-- Unsmoothed Ritter–Weiss data (`T = ∅`), giving `∇_S`. -/
abbrev UnsmoothedRitterWeissData (S : Finset (HeightOneSpectrum (𝓞 F))) :=
  RitterWeissData F H S ∅

section Helpers
open scoped AdeleGaloisAction
variable {F H}

omit [NumberField F] [IsGalois F H] in
private lemma ideleFiniteCoord_smul (σ : H ≃ₐ[F] H) (x : IdeleGroup (𝓞 H) H) {w w' : HeightOneSpectrum (𝓞 H)}
    (hw : ∀ z : H, w'.valuation H (σ z) = w.valuation H z) : (w'.ideleFiniteCoord (σ • x) : w'.adicCompletion H) = HeightOneSpectrum.adicCompletionCongr w w' σ.toRingEquiv hw (w.ideleFiniteCoord x) := by
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, ← IdeleGroup.coe_toFiniteIdele, toFiniteIdele_smul, Units.coe_map, MonoidHom.coe_ofClass, finiteAdeleGaloisAction_apply, finiteAdeleEquiv_apply_eq_adicCompletionCongr σ.toRingEquiv hw, HeightOneSpectrum.coe_ideleFiniteCoord, ← IdeleGroup.coe_toFiniteIdele]

omit [IsGalois F H] in
private lemma val_actPlace_inv (σ : H ≃ₐ[F] H) (w : HeightOneSpectrum (𝓞 H)) (z : H) : w.valuation H (σ z) = (actPlace σ⁻¹ w).valuation H z := by
  simpa [← actPlace_mul] using valuation_actPlace σ (actPlace σ⁻¹ w) z

omit [IsGalois F H] in open Classical in
private theorem smul_mem_ideleCongruenceSubgroup (T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H) {x : IdeleGroup (𝓞 H) H}
    (hx : x ∈ ideleCongruenceSubgroup (smoothingModulusT F H T)) : σ • x ∈ ideleCongruenceSubgroup (smoothingModulusT F H T) := by
  set 𝔪 := smoothingModulusT F H T; rw [mem_ideleCongruenceSubgroup_iff] at hx ⊢
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_, fun _ hu ↦ absurd hu (by simp [𝔪, smoothingModulusT])⟩
  · have hw' : ¬ (actPlace σ⁻¹ w).asIdeal ∣ 𝔪.finitePart := by rwa [← Modulus.mem_support_iff, actPlace_mem_support_iff, Modulus.mem_support_iff]
    rw [ideleFiniteCoord_smul σ x (val_actPlace_inv σ w), valued_adicCompletionCongr]; exact hx.1 _ hw'
  · have hw' : (actPlace σ⁻¹ w).asIdeal ∣ 𝔪.finitePart := by rwa [← Modulus.mem_support_iff, actPlace_mem_support_iff, Modulus.mem_support_iff]
    rw [ideleFiniteCoord_smul σ x (val_actPlace_inv σ w), ← map_one (adicCompletionCongr (actPlace σ⁻¹ w) w σ.toRingEquiv (val_actPlace_inv σ w)), ← map_sub, valued_adicCompletionCongr, ← smoothingModulusT_exponent_actPlace T σ⁻¹ w]; exact hx.2.1 _ hw'
private lemma notMem_support_to_integral {K : Type} [Field K] [NumberField K] {𝔪 : Modulus K} {w : HeightOneSpectrum (𝓞 K)} (hw : w ∉ 𝔪.support) : w.asIdeal ∈ integralIdealsPrimeTo 𝔪 :=
  Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff.mpr ⟨w.ne_bot, fun v hv hdvd ↦ hw ((HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd hdvd))) ▸ hv)⟩)
omit [IsGalois F H] in open Classical in
private theorem rayClassQuotient_smul (T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H) (c : IdeleClassGroup (𝓞 H) H) :
    rayClassQuotient (smoothingModulusT F H T) (σ • c) = rayClassAutT T σ (rayClassQuotient (smoothingModulusT F H T) c) := by
  set 𝔪 := smoothingModulusT F H T; suffices (rayClassQuotient 𝔪).comp (MulDistribMulAction.toMonoidHom _ σ) = (rayClassAutT T σ).comp (rayClassQuotient 𝔪) from DFunLike.congr_fun this c
  refine ideleClassGroup_hom_ext_of_raySubgroup_le (𝔪 := 𝔪) ?_ ?_ fun w hw π hπ ↦ ?_
  · rintro c' hc'; obtain ⟨x, hx, rfl⟩ := mem_raySubgroup_iff.mp hc'; change rayClassQuotient 𝔪 (σ • (x : IdeleClassGroup (𝓞 H) H)) = 1; rw [ideleClass_smul_mk, ← MonoidHom.mem_ker, ker_rayClassQuotient]; exact mem_raySubgroup_iff.mpr ⟨σ • x, smul_mem_ideleCongruenceSubgroup T σ hx, rfl⟩
  · intro c' hc'; change rayClassAutT T σ (rayClassQuotient 𝔪 c') = 1; rw [(ker_rayClassQuotient 𝔪).ge hc', map_one]
  · have hw_cop := notMem_support_to_integral hw; have hsw_cop := notMem_support_to_integral ((actPlace_mem_support_iff T σ w).not.mpr hw)
    let hw_val : ∀ z : H, (actPlace σ w).valuation H (σ z) = w.valuation H z := valuation_actPlace σ w
    let π' : ((actPlace σ w).adicCompletion H)ˣ := Units.map (HeightOneSpectrum.adicCompletionCongr w (actPlace σ w) σ.toRingEquiv hw_val).toMonoidHom π
    have hπ' : IsUniformizer ((actPlace σ w).adicCompletion H) π' := by rw [HeightOneSpectrum.isUniformizer_iff_valued_eq_exp_neg_one] at hπ ⊢; change Valued.v (HeightOneSpectrum.adicCompletionCongr w (actPlace σ w) σ.toRingEquiv hw_val (π : w.adicCompletion H)) = WithZero.exp (-1); rwa [HeightOneSpectrum.valued_adicCompletionCongr]
    have hsmul_idele : σ • IdeleGroup.ofAdicCompletion (𝓞 H) H w π = IdeleGroup.ofAdicCompletion (𝓞 H) H (actPlace σ w) π' := by
      refine IdeleGroup.ext (fun u ↦ Units.ext ?_) (fun v ↦ Units.ext ?_)
      · rw [InfinitePlace.coe_ideleInfiniteCoord, coe_idele_smul, adeleGaloisAction_fst]; have h1 : (IdeleGroup.ofAdicCompletion (𝓞 H) H w π : AdeleRing (𝓞 H) H).1 = 1 := funext fun _ ↦ by simp
        rw [h1, map_one, Pi.one_apply, InfinitePlace.ideleInfiniteCoord_ofAdicCompletion, Units.val_one]
      · by_cases hv : v = actPlace σ w
        · subst hv; rw [ideleFiniteCoord_smul σ _ hw_val, HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self, HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self]; rfl
        · have hne : actPlace σ⁻¹ v ≠ w := fun h ↦ hv (by have h' := congrArg (actPlace σ) h; rwa [← actPlace_mul, mul_inv_cancel, actPlace_one] at h')
          rw [ideleFiniteCoord_smul σ _ (val_actPlace_inv σ v), HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne _ hne, HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne _ hv, Units.val_one, map_one]; simp
    have h1 := rayClassQuotient_ofAdicCompletion_of_isUniformizer (𝔪 := 𝔪) hπ (NumberFieldArithmetic.integralIdealsAwayHom H 𝔪.support ⟨w.asIdeal, hw_cop⟩) (NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪.support ⟨w.asIdeal, hw_cop⟩)
    have h2 := rayClassQuotient_ofAdicCompletion_of_isUniformizer (𝔪 := 𝔪) hπ' (NumberFieldArithmetic.integralIdealsAwayHom H 𝔪.support ⟨(actPlace σ w).asIdeal, hsw_cop⟩) (NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪.support ⟨(actPlace σ w).asIdeal, hsw_cop⟩)
    simp only [IdeleClassGroup.ofAdicCompletion_apply] at h1 h2 ⊢
    change rayClassQuotient 𝔪 (σ • (IdeleGroup.ofAdicCompletion (𝓞 H) H w π : IdeleClassGroup (𝓞 H) H)) = rayClassAutT T σ (rayClassQuotient 𝔪 (IdeleGroup.ofAdicCompletion (𝓞 H) H w π))
    rw [ideleClass_smul_mk, hsmul_idele, h2, h1, ← idealClass_apply, ← idealClass_apply, rayClassAutT_idealClass]; exact congrArg (idealClass 𝔪) (Subtype.ext (asIdeal_actPlace σ w))
variable (F H)
private def smoothSUnitsToSIdeles (S T : Finset (HeightOneSpectrum (𝓞 F))) : smoothSUnitsRep F H S T ⟶ smoothSIdelesRep F H S T :=
  let φ : smoothSUnits F H S T →* smoothSIdeles F H S T :=
    { toFun := fun a ↦ ⟨IdeleGroup.unitEmbedding (𝓞 H) H a.1, mem_sIdeles_iff.2 fun w hw ↦ by
          rw [HeightOneSpectrum.ideleFiniteCoord_unitEmbedding]; have hv : Valued.v (algebraMap H (w.adicCompletion H) (a.1 : H)) = w.valuation H (a.1 : H) := w.valuedAdicCompletion_eq_valuation' (a.1 : H); change Valued.v (algebraMap H (w.adicCompletion H) (a.1 : H)) = 1; rw [hv]; exact a.2.1 w fun h ↦ hw ((mem_primesAbove_iff (𝓞 F) (𝓞 H) (S : Set _) w).1 h),
        unitEmbedding_mem_ideleCongrOneSubgroup_iff.mpr (mem_congruenceSubgroup.mp a.2.2)⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun a b ↦ Subtype.ext (map_mul (IdeleGroup.unitEmbedding (𝓞 H) H) a.1 b.1) }
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _ φ.toAdditive.toIntLinearMap fun σ a ↦ congrArg Additive.ofMul (Subtype.ext (smul_unitEmbedding σ a.toMul.1).symm)
private lemma smoothSIdelesToIdeleClass_hom_apply (S T : Finset (HeightOneSpectrum (𝓞 F))) (x : Additive (smoothSIdeles F H S T)) :
    (smoothSIdelesToIdeleClass F H S T).hom (x : smoothSIdelesRep F H S T) = Additive.ofMul ((x.toMul : IdeleGroup (𝓞 H) H) : IdeleClassGroup (𝓞 H) H) := by
  let _ := ‹IsGalois F H›; dsimp only [smoothSIdelesToIdeleClass]; change (idelesToIdeleClass F H).hom _ = _; rw [idelesToIdeleClass_hom_apply]; rfl
private lemma smoothSUnitsToSIdeles_exact (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ z : smoothSUnitsToSIdeles F H S T ≫ smoothSIdelesToIdeleClass F H S T = 0, Mono (smoothSUnitsToSIdeles F H S T) ∧ (ShortComplex.mk (smoothSUnitsToSIdeles F H S T) (smoothSIdelesToIdeleClass F H S T) z).Exact := by
  have hz : smoothSUnitsToSIdeles F H S T ≫ smoothSIdelesToIdeleClass F H S T = 0 := by
    refine Rep.hom_ext <| DFunLike.ext _ _ fun (a : Additive (smoothSUnits F H S T)) ↦ ?_; change (smoothSIdelesToIdeleClass F H S T).hom ((smoothSUnitsToSIdeles F H S T).hom a : smoothSIdelesRep F H S T) = 0
    erw [smoothSIdelesToIdeleClass_hom_apply]; exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).mpr ⟨a.toMul.1, rfl⟩)
  refine ⟨hz, (Rep.mono_iff_injective _).mpr fun a b hab ↦ ?_, ?_⟩
  · obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace H)); have h := congrArg (fun x : smoothSIdelesRep F H S T ↦ (w.ideleInfiniteCoord (Additive.toMul (by exact x : Additive (smoothSIdeles F H S T))).1 : w.Completion)) hab
    change (w.ideleInfiniteCoord (IdeleGroup.unitEmbedding (𝓞 H) H a.toMul.1) : w.Completion) = (w.ideleInfiniteCoord (IdeleGroup.unitEmbedding (𝓞 H) H b.toMul.1) : w.Completion) at h
    rw [InfinitePlace.ideleInfiniteCoord_unitEmbedding, InfinitePlace.ideleInfiniteCoord_unitEmbedding] at h; exact Additive.toMul.injective <| Subtype.ext <| Units.ext <| (algebraMap H w.Completion).injective (by simpa using h)
  · rw [Rep.exact_iff_function_exact]; intro (x : Additive (smoothSIdeles F H S T)); refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ congrArg (·.hom a) hz⟩
    dsimp only at hx; erw [smoothSIdelesToIdeleClass_hom_apply] at hx; obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff _).mp (congrArg Additive.toMul hx)
    refine ⟨Additive.ofMul ⟨a, fun w hw ↦ ?_, mem_congruenceSubgroup.mpr (unitEmbedding_mem_ideleCongrOneSubgroup_iff.mp (ha ▸ x.toMul.2.2))⟩, congrArg Additive.ofMul (Subtype.ext ha)⟩
    have hm := mem_sIdeles_iff.1 (ha ▸ x.toMul.2.1) w fun h ↦ hw ((mem_primesAbove_iff (𝓞 F) (𝓞 H) (S : Set _) w).2 h); rw [HeightOneSpectrum.ideleFiniteCoord_unitEmbedding] at hm
    have hv : Valued.v (algebraMap H (w.adicCompletion H) (a : H)) = w.valuation H (a : H) := w.valuedAdicCompletion_eq_valuation' (a : H); change Valued.v (algebraMap H (w.adicCompletion H) (a : H)) = 1 at hm; rwa [hv] at hm
private def ideleClassToRayClassS (S T : Finset (HeightOneSpectrum (𝓞 F))) : ideleClassRep F H ⟶ Rep.of (rayClassSRep F H S T) :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _ ((QuotientGroup.mk' (rayClassSubgroupS F H S T)).comp (rayClassQuotient (smoothingModulusT F H T))).toAdditive.toIntLinearMap fun σ c ↦ Additive.toMul.injective <| by
    change QuotientGroup.mk (rayClassQuotient (smoothingModulusT F H T) (σ • c.toMul)) = QuotientGroup.mk (rayClassAutT T σ (rayClassQuotient (smoothingModulusT F H T) c.toMul)); rw [rayClassQuotient_smul]
omit [IsGalois F H] in open Classical in
private lemma rayClassQuotient_smoothSIdeles_mem (S T : Finset (HeightOneSpectrum (𝓞 F))) (x : smoothSIdeles F H S T) : rayClassQuotient (smoothingModulusT F H T) (x.1 : IdeleClassGroup (𝓞 H) H) ∈ rayClassSubgroupS F H S T := by
  set 𝔪 := smoothingModulusT F H T; set a := IdeleGroup.toFiniteIdele (𝓞 H) H x.1; rw [rayClassQuotient_mk_of_mem x.2.2]
  have hmem := toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo x.2.2; let s := (FiniteAdeleRing.hasFiniteMulSupport_unitOfPrime_zpow_adicOrd a).toFinset
  have hw_prop : ∀ w ∈ s, w ∈ primesOverFinset F H S ∧ w ∉ 𝔪.support := fun w hw ↦ by
    have hne : FiniteAdeleRing.adicOrd a w ≠ 0 := fun h0 ↦ by have hm := (Set.Finite.mem_toFinset _).mp hw; simp [Function.mem_mulSupport, h0] at hm
    refine ⟨by_contra fun hnot ↦ hne (FiniteAdeleRing.adicOrd_eq_zero_iff.mpr ?_), fun hsup ↦ hne ?_⟩
    · have hwS : w ∉ primesAbove (𝓞 F) (𝓞 H) (S : Set _) := fun hmemS ↦ hnot ⟨HeightOneSpectrum.under (𝓞 F) w, Finset.mem_coe.mp ((mem_primesAbove_iff (𝓞 F) (𝓞 H) (S : Set _) w).1 hmemS), ⟨rfl⟩⟩
      rw [IdeleGroup.coe_toFiniteIdele, ← HeightOneSpectrum.coe_ideleFiniteCoord]; exact mem_sIdeles_iff.1 x.2.1 w fun h ↦ hwS ((mem_primesAbove_iff (𝓞 F) (𝓞 H) (S : Set _) w).2 h)
    · have hcnt := (NumberFieldArithmetic.mem_idealsAway_iff.mp hmem) w hsup; rwa [FiniteAdeleRing.count_coe_toFractionalIdeal] at hcnt
  let f : HeightOneSpectrum (𝓞 H) → idealsPrimeTo 𝔪 := fun w ↦ if hw : w ∈ s then NumberFieldArithmetic.integralIdealsAwayHom H 𝔪.support ⟨w.asIdeal, notMem_support_to_integral (hw_prop w hw).2⟩ ^ FiniteAdeleRing.adicOrd a w else 1
  have hprod : (⟨FiniteAdeleRing.toFractionalIdeal a, hmem⟩ : idealsPrimeTo 𝔪) = ∏ w ∈ s, f w := by
    apply Subtype.ext; change FiniteAdeleRing.toFractionalIdeal a = (idealsPrimeTo 𝔪).subtype (∏ w ∈ s, f w); rw [map_prod, FiniteAdeleRing.toFractionalIdeal_apply, finprod_eq_prod_of_mulSupport_subset _ (s := s) (fun _ h ↦ (Set.Finite.mem_toFinset _).mpr h)]
    have hp {M : Type} [CommMonoid M] (g : HeightOneSpectrum (𝓞 H) → Mˣ) (t : Finset (HeightOneSpectrum (𝓞 H))) : Units.val (∏ w ∈ t, g w) = ∏ w ∈ t, Units.val (g w) := by induction t using Finset.induction_on with | empty => simp | insert w s hw ih => simp [Finset.prod_insert hw, ih]
    refine Units.ext (by rw [hp (fun i ↦ i.unitOfPrime H ^ FiniteAdeleRing.adicOrd a i) s, hp (fun w ↦ (idealsPrimeTo 𝔪).subtype (f w)) s]; refine Finset.prod_congr rfl fun w hw ↦ ?_; simp only [f, dite_eq_left_of_eq_true (eq_true hw), map_zpow, Subgroup.coe_subtype, Units.val_zpow_eq_zpow_val]; congr 1; exact congrArg Units.val (Units.ext (by rw [NumberFieldArithmetic.coe_integralIdealsAwayHom, coe_unitOfPrime])))
  rw [hprod, map_prod]; refine Subgroup.prod_mem _ fun w hw ↦ ?_; simp only [f, dite_eq_left_of_eq_true (eq_true hw), map_zpow]; exact Subgroup.zpow_mem (rayClassSubgroupS F H S T) (Subgroup.subset_closure ⟨w, notMem_support_to_integral (hw_prop w hw).2, (hw_prop w hw).1, (idealClass_apply 𝔪 _).symm⟩) _
private lemma ideleClassToRayClassS_exact (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ z : smoothSIdelesToIdeleClass F H S T ≫ ideleClassToRayClassS F H S T = 0, Epi (ideleClassToRayClassS F H S T) ∧ (ShortComplex.mk (smoothSIdelesToIdeleClass F H S T) (ideleClassToRayClassS F H S T) z).Exact := by
  set 𝔪 := smoothingModulusT F H T
  have hz : smoothSIdelesToIdeleClass F H S T ≫ ideleClassToRayClassS F H S T = 0 := by refine Rep.hom_ext <| DFunLike.ext _ _ fun (x : Additive (smoothSIdeles F H S T)) ↦ ?_; change (ideleClassToRayClassS F H S T).hom ((smoothSIdelesToIdeleClass F H S T).hom (x : smoothSIdelesRep F H S T)) = 0; rw [smoothSIdelesToIdeleClass_hom_apply]; exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).mpr (rayClassQuotient_smoothSIdeles_mem F H S T x.toMul))
  refine ⟨hz, (Rep.epi_iff_surjective _).mpr fun c ↦ ?_, ?_⟩
  · obtain ⟨q, hq⟩ := rayClassQuotient_surjective 𝔪 (Quotient.out c.toMul); refine ⟨Additive.ofMul q, congrArg Additive.ofMul ?_⟩; change QuotientGroup.mk (rayClassQuotient 𝔪 q) = c.toMul; rw [hq]; exact Quotient.out_eq c.toMul
  · rw [Rep.exact_iff_function_exact]; intro (c : Additive (IdeleClassGroup (𝓞 H) H)); refine ⟨fun hc ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ congrArg (·.hom x) hz⟩
    have hmem : rayClassQuotient 𝔪 c.toMul ∈ rayClassSubgroupS F H S T := (QuotientGroup.eq_one_iff _).mp (congrArg Additive.toMul hc)
    let K : Subgroup (RayClassGroup 𝔪) := Subgroup.map ((rayClassQuotient 𝔪).comp (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 H) H))) (smoothSIdeles F H S T)
    have hsub : rayClassSubgroupS F H S T ≤ K := by
      rw [rayClassSubgroupS, Subgroup.closure_le]; rintro _ ⟨w, hw, ⟨v, hvS, hlo⟩, rfl⟩
      have hw_sup : w ∉ 𝔪.support := fun h ↦ (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp hw)).2 w h dvd_rfl
      obtain ⟨π, hπ⟩ := exists_isUniformizer (w.adicCompletion H); let y : IdeleGroup (𝓞 H) H := IdeleGroup.ofAdicCompletion (𝓞 H) H w π
      refine ⟨y, ⟨mem_sIdeles_iff.2 fun w' hw' ↦ by have hne : w' ≠ w := fun h ↦ hw' (h ▸ Finset.mem_coe.mpr ((HeightOneSpectrum.ext hlo.over.symm : HeightOneSpectrum.under (𝓞 F) w = v) ▸ hvS)); simp [y, HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne _ hne],
        mem_ideleCongrOneSubgroup_iff.2 ⟨fun w' hw' ↦ by have hne : w' ≠ w := fun h ↦ hw_sup ((Modulus.mem_support_iff 𝔪 w).mpr (h ▸ hw')); simp [y, HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne _ hne], fun _ hu ↦ absurd hu (by simp [smoothingModulusT])⟩⟩, ?_⟩
      rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, ← IdeleClassGroup.ofAdicCompletion_apply, idealClass_apply]; exact rayClassQuotient_ofAdicCompletion_of_isUniformizer (𝔪 := 𝔪) hπ (NumberFieldArithmetic.integralIdealsAwayHom H 𝔪.support ⟨w.asIdeal, hw⟩) (NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪.support ⟨w.asIdeal, hw⟩)
    obtain ⟨y, ⟨hy₁, hy₂⟩, hyc⟩ := hsub hmem
    have hker : c.toMul * (y : IdeleClassGroup (𝓞 H) H)⁻¹ ∈ (rayClassQuotient 𝔪).ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, ← QuotientGroup.mk'_apply (IdeleGroup.principalSubgroup (𝓞 H) H) y, ← MonoidHom.comp_apply (rayClassQuotient 𝔪), hyc, mul_inv_cancel]
    rw [ker_rayClassQuotient] at hker; obtain ⟨z, hz_mem, hzc⟩ := mem_raySubgroup_iff.mp hker
    refine ⟨(Additive.ofMul ⟨z * y, ⟨(sIdeles (K := F) H (S : Set _)).mul_mem (mem_sIdeles_iff.2 fun w _ ↦ ideleCongruenceSubgroup.valued_ideleFiniteCoord_eq_one hz_mem w) hy₁, (ideleCongrOneSubgroup 𝔪).mul_mem (ideleCongruenceSubgroup_le_ideleCongrOneSubgroup 𝔪 hz_mem) hy₂⟩⟩ : smoothSIdelesRep F H S T), ?_⟩
    dsimp only; erw [smoothSIdelesToIdeleClass_hom_apply]; exact congrArg Additive.ofMul (by change ((z * y : IdeleGroup (𝓞 H) H) : IdeleClassGroup (𝓞 H) H) = c.toMul; rw [QuotientGroup.mk_mul, ← QuotientGroup.mk'_apply, hzc, inv_mul_cancel_right])
private lemma rep_sq_apply {G : Type} [Group G] {A B C D : Rep ℤ G} {f₁ : A ⟶ B} {g₁ : B ⟶ D} {f₂ : A ⟶ C} {g₂ : C ⟶ D} (heq : f₁ ≫ g₁ = f₂ ≫ g₂) (x : A.V) : g₁.hom (f₁.hom x) = g₂.hom (f₂.hom x) := congrArg (·.hom x) heq
private lemma rep_comp_zero {G : Type} [Group G] {A B C : Rep ℤ G} {f : A ⟶ B} {g : B ⟶ C} (heq : f ≫ g = 0) (x : A.V) : g.hom (f.hom x) = 0 := congrArg (·.hom x) heq
private lemma rep_ker_mem {G : Type} [Group G] {A B : Rep ℤ G} (f : A ⟶ B) {a : A.V} (ha : f.hom a = 0) : ∃ k : (kernel f).V, (kernel.ι f).hom k = a := ((Rep.exact_iff_function_exact _).1 (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk (kernel.ι f) f (kernel.condition f)) (kernelIsKernel f)) a).1 ha
private lemma shortExact_cokernel_comp {G : Type} [Group G] {V K B Cl Y : Rep ℤ G} (p : V ⟶ K) (i : K ⟶ B) (q : K ⟶ Cl) (r : B ⟶ Y) (hpq : p ≫ q = 0) (hir : i ≫ r = 0) (hK : (ShortComplex.mk p q hpq).Exact) (hq : Epi q) (hB : (ShortComplex.mk i r hir).Exact) (hi : Mono i) (hr : Epi r) :
    let clToN := hK.desc (i ≫ cokernel.π (p ≫ i)) (by rw [← Category.assoc, cokernel.condition]); let nToY := cokernel.desc (p ≫ i) r (by rw [Category.assoc, hir, comp_zero])
    ∃ z : clToN ≫ nToY = 0, (ShortComplex.mk clToN nToY z).ShortExact := by
  intro clToN nToY; have hz : clToN ≫ nToY = 0 := by rw [← cancel_epi q, ← Category.assoc, hK.g_desc, Category.assoc, cokernel.π_desc, hir, comp_zero]
  have hq_comp : q ≫ clToN = i ≫ cokernel.π (p ≫ i) := hK.g_desc _ _
  refine ⟨hz, ShortComplex.ShortExact.mk' ?_ ?_ (epi_of_epi_fac (cokernel.π_desc (p ≫ i) r _))⟩
  · rw [Rep.exact_iff_function_exact]; intro y'; refine ⟨fun hy' ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ congrArg (·.hom c) hz⟩
    obtain ⟨b, hb⟩ := (Rep.epi_iff_surjective (cokernel.π (p ≫ i))).1 inferInstance y'
    have hπ : nToY.hom ((cokernel.π (p ≫ i)).hom b) = r.hom b := congrArg (·.hom b) (cokernel.π_desc (p ≫ i) r (by rw [Category.assoc, hir, comp_zero]))
    obtain ⟨k, hk⟩ := ((Rep.exact_iff_function_exact _).1 hB b).1 (by rw [← hπ, hb, hy']); dsimp only at hk ⊢; exact ⟨q.hom k, by rw [rep_sq_apply hq_comp k, hk, hb]⟩
  · refine (Rep.mono_iff_injective clToN).2 fun c₁ c₂ hc ↦ ?_; dsimp only at *; rw [← sub_eq_zero, ← map_sub] at hc; rw [← sub_eq_zero]
    obtain ⟨k, hk⟩ := (Rep.epi_iff_surjective q).1 hq (c₁ - c₂); rw [← hk] at hc ⊢
    have hCok := ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk (p ≫ i) (cokernel.π (p ≫ i)) (cokernel.condition _)) (cokernelIsCokernel (p ≫ i))
    obtain ⟨v, hv⟩ := ((Rep.exact_iff_function_exact _).1 hCok _).1 (show (cokernel.π (p ≫ i)).hom (i.hom k) = 0 by rw [← rep_sq_apply hq_comp k, hc])
    rw [← (Rep.mono_iff_injective i).1 hi hv]; exact rep_comp_zero hpq v
private lemma rep_fg {G : Type} [Group G] (A : Rep ℤ G) [h : Module.Finite ℤ A.V] : AddGroup.FG A.V := by convert (@Module.Finite.iff_addGroup_fg A.V _).mp (by convert h; exact Subsingleton.elim _ _)
private lemma module_int_smul_eq {V : Type*} [AddCommGroup V] (m : Module ℤ V) (n : ℤ) (x : V) : @HSMul.hSMul ℤ V V (@instHSMul ℤ V (@DistribMulAction.toDistribSMul ℤ V _ _ (@Module.toDistribMulAction ℤ V _ _ m)).toSMul) n x = ZSMul.zsmul n x := by have : m = AddCommGroup.toIntModule V := Subsingleton.elim _ _; subst this; simp only [← zsmul_eq_smul]
private lemma rep_finite_of_fg {G : Type} [Group G] (B : Rep ℤ G) [h : AddGroup.FG B.V] : Module.Finite ℤ B.V := by convert (@Module.Finite.iff_addGroup_fg B.V _).mpr h; exact Subsingleton.elim _ _
private lemma addGroup_fg_of_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (hf : Function.Injective f) [AddGroup.FG B] : AddGroup.FG A := have : Module.Finite ℤ B := Module.Finite.iff_addGroup_fg.mpr ‹_›; Module.Finite.iff_addGroup_fg.mp (Module.Finite.of_injective f.toIntLinearMap hf)
private lemma addGroup_fg_middle {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →+ B) (g : B →+ C) (hfg : Function.Exact f g) [AddGroup.FG A] [AddGroup.FG C] : AddGroup.FG B :=
  let f' := f.toIntLinearMap; let g' := g.toIntLinearMap; have : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr ‹_›; have : Module.Finite ℤ C := Module.Finite.iff_addGroup_fg.mpr ‹_›
  let K := LinearMap.ker g'; have hK : K = LinearMap.range f' := by ext x; exact hfg x
  have : Module.Finite ℤ K := hK ▸ (inferInstance : Module.Finite ℤ (LinearMap.range f')); have : Module.Finite ℤ (B ⧸ K) := Module.Finite.equiv g'.quotKerEquivRange.symm; Module.Finite.iff_addGroup_fg.mp (Module.Finite.of_submodule_quotient K)
private lemma moduleFinite_middle_of_exact {G : Type} [Group G] {A B C : Rep ℤ G} (f : A ⟶ B) (g : B ⟶ C) (z : f ≫ g = 0) (hex : (ShortComplex.mk f g z).Exact) [Module.Finite ℤ A.V] [Module.Finite ℤ C.V] : Module.Finite ℤ B.V :=
  have := rep_fg A; have := rep_fg C; have := addGroup_fg_middle f.hom.toAddMonoidHom g.hom.toAddMonoidHom ((Rep.exact_iff_function_exact _).1 hex); rep_finite_of_fg B
private lemma moduleFinite_asModule_of_V {G : Type} [Group G] (M : Rep ℤ G) [Module.Finite ℤ M.V] : Module.Finite (MonoidAlgebra ℤ G) M.ρ.asModule :=
  have := rep_fg M; have : Module.Finite ℤ M.ρ.asModule := Module.Finite.iff_addGroup_fg.mpr (AddGroup.fg_of_surjective (f := M.ρ.asModuleEquiv.symm.toAddMonoidHom) M.ρ.asModuleEquiv.symm.surjective); Module.Finite.of_restrictScalars_finite ℤ (MonoidAlgebra ℤ G) M.ρ.asModule
end Helpers

/-- **Existence of the `T`-smoothed Ritter–Weiss module `∇_S^T`** (DK Appendix A, Definition A.2,
eqs. (146)–(148)): for disjoint finite sets `S, T` with `S` containing all ramified primes of
`H / F` (so `S_ram' = ∅` and every prime of `T` is unramified in `H / F`), `RitterWeissData F H S T`
is nonempty. -/
theorem exists_ritterWeissData (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hdisj : Disjoint S T)
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    Nonempty (RitterWeissData F H S T) := by
  obtain ⟨D⟩ := exists_globalComparisonDiagram F H S T hdisj hS_ram
  let incl := Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H); let proj := Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)
  have hSpl : (ShortComplex.mk incl proj (Rep.splittingModuleIncl_comp_splittingModuleProj _ _)).ShortExact := by simpa [Rep.splittingModuleSES_def] using Rep.splittingModuleSES_shortExact (ideleClassRep F H) (globalFundamentalClass F H)
  obtain ⟨hzU, hMonoU, hExU⟩ := smoothSUnitsToSIdeles_exact F H S T; obtain ⟨hzCl, hEpiCl, hExCl⟩ := ideleClassToRayClassS_exact F H S T
  let uToVθ : smoothSUnitsRep F H S T ⟶ kernel D.θ := kernel.lift D.θ (smoothSUnitsToSIdeles F H S T ≫ D.jToV) (by rw [Category.assoc, D.comm_J, reassoc_of% hzU, zero_comp]); let vθToWθ : kernel D.θ ⟶ kernel D.θW := kernel.lift D.θW (kernel.ι D.θ ≫ D.vToW) (by rw [Category.assoc, D.comm_W, kernel.condition_assoc, zero_comp])
  let wθToBθ : kernel D.θW ⟶ kernel D.θB := kernel.lift D.θB (kernel.ι D.θW ≫ D.γ) (by rw [Category.assoc, D.comm_γ, kernel.condition_assoc, zero_comp]); let bθToYθ : kernel D.θB ⟶ kernel D.θY := kernel.lift D.θY (kernel.ι D.θB ≫ D.bToY) (by rw [Category.assoc, D.comm_Y, kernel.condition_assoc, zero_comp])
  have huv : uToVθ ≫ vθToWθ = 0 := by rw [← cancel_mono (kernel.ι D.θW), Category.assoc, kernel.lift_ι, ← Category.assoc, kernel.lift_ι, Category.assoc, D.jToV_comp_vToW, comp_zero, zero_comp]
  have hwθ_zero : wθToBθ ≫ bθToYθ = 0 := by rw [← cancel_mono (kernel.ι D.θY), Category.assoc, kernel.lift_ι, ← Category.assoc, kernel.lift_ι, Category.assoc, D.γ_comp_bToY, comp_zero, zero_comp]
  have hEx_VW := (Rep.exact_iff_function_exact _).1 D.rowJVW_shortExact.exact; have hEx_Spl := (Rep.exact_iff_function_exact _).1 hSpl.exact
  have hInj_incl := (Rep.mono_iff_injective incl).1 hSpl.mono_f; have hSurj_vToW := (Rep.epi_iff_surjective D.vToW).1 D.rowJVW_shortExact.epi_g
  have hδ_lift (w : (kernel D.θW).V) : ∃ (v : D.V.V) (c : (ideleClassRep F H).V), D.vToW.hom v = (kernel.ι D.θW).hom w ∧ incl.hom c = D.θ.hom v := by
    obtain ⟨v, hv⟩ := hSurj_vToW ((kernel.ι D.θW).hom w); obtain ⟨c, hc⟩ := (hEx_Spl _).1 (show proj.hom (D.θ.hom v) = 0 by change ((ideleClassRep F H).splittingModuleProj (globalFundamentalClass F H)).hom (D.θ.hom v) = 0; rw [← rep_sq_apply D.comm_W v, hv]; exact rep_comp_zero (kernel.condition D.θW) w); exact ⟨v, c, hv, hc⟩
  have hδ_uniq {v₁ v₂ : D.V.V} {c₁ c₂ : (ideleClassRep F H).V} (hv : D.vToW.hom v₁ = D.vToW.hom v₂) (hc₁ : incl.hom c₁ = D.θ.hom v₁) (hc₂ : incl.hom c₂ = D.θ.hom v₂) : (ideleClassToRayClassS F H S T).hom c₁ = (ideleClassToRayClassS F H S T).hom c₂ := by
    obtain ⟨j, hj⟩ := (hEx_VW (v₁ - v₂)).1 (by rw [map_sub, hv, sub_self]); have hc : c₁ - c₂ = (smoothSIdelesToIdeleClass F H S T).hom j := hInj_incl (by rw [map_sub, hc₁, hc₂, ← map_sub, ← hj]; exact rep_sq_apply D.comm_J j)
    rw [← sub_eq_zero, ← map_sub, hc]; exact rep_comp_zero hzCl j
  let δfun (w : (kernel D.θW).V) : (Rep.of (rayClassSRep F H S T)).V := (ideleClassToRayClassS F H S T).hom (hδ_lift w).choose_spec.choose
  have hδ_spec (w : (kernel D.θW).V) {v : D.V.V} {c : (ideleClassRep F H).V} (hv : D.vToW.hom v = (kernel.ι D.θW).hom w) (hc : incl.hom c = D.θ.hom v) : δfun w = (ideleClassToRayClassS F H S T).hom c := hδ_uniq ((hδ_lift w).choose_spec.choose_spec.1.trans hv.symm) (hδ_lift w).choose_spec.choose_spec.2 hc
  let δadd : (kernel D.θW).V →+ (Rep.of (rayClassSRep F H S T)).V := AddMonoidHom.mk' δfun fun w₁ w₂ ↦ by obtain ⟨v₁, c₁, hv₁, hc₁⟩ := hδ_lift w₁; obtain ⟨v₂, c₂, hv₂, hc₂⟩ := hδ_lift w₂; rw [hδ_spec (w₁ + w₂) (v := v₁ + v₂) (c := c₁ + c₂) (by rw [map_add, hv₁, hv₂, map_add]) (by rw [map_add, hc₁, hc₂, map_add]), map_add, hδ_spec w₁ hv₁ hc₁, hδ_spec w₂ hv₂ hc₂]
  let δ : kernel D.θW ⟶ Rep.of (rayClassSRep F H S T) := Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _ { toFun := δfun, map_add' := δadd.map_add, map_smul' := fun n w ↦ by rw [RingHom.id_apply, module_int_smul_eq (kernel D.θW).hV2, ← zsmul_eq_smul]; exact δadd.map_zsmul n w } fun σ w ↦ by
    obtain ⟨v, c, hv, hc⟩ := hδ_lift w; change δfun ((kernel D.θW).ρ σ w) = (Rep.of (rayClassSRep F H S T)).ρ σ (δfun w)
    rw [hδ_spec ((kernel D.θW).ρ σ w) (v := D.V.ρ σ v) (c := (ideleClassRep F H).ρ σ c) (by rw [Rep.hom_comm_apply D.vToW σ v, hv, ← Rep.hom_comm_apply (kernel.ι D.θW) σ w]) (by rw [Rep.hom_comm_apply incl σ c, hc, ← Rep.hom_comm_apply D.θ σ v]), hδ_spec w hv hc, Rep.hom_comm_apply (ideleClassToRayClassS F H S T) σ c]
  have hvδ : vθToWθ ≫ δ = 0 := Rep.hom_ext <| DFunLike.ext _ _ fun k ↦ by change δfun (vθToWθ.hom k) = 0; rw [hδ_spec (vθToWθ.hom k) (v := (kernel.ι D.θ).hom k) (c := 0) (rep_sq_apply (kernel.lift_ι D.θW (kernel.ι D.θ ≫ D.vToW) _).symm k) (by rw [map_zero]; exact (rep_comp_zero (kernel.condition D.θ) k).symm), map_zero]
  have hMono_u : Mono uToVθ := by have : Mono (uToVθ ≫ kernel.ι D.θ) := (by rw [kernel.lift_ι]; have := D.rowJVW_shortExact.mono_f; exact mono_comp _ _); exact mono_of_mono _ (kernel.ι D.θ)
  have hMono_w : Mono wθToBθ := by have : Mono (wθToBθ ≫ kernel.ι D.θB) := (by rw [kernel.lift_ι]; have := D.rowWBY_shortExact.mono_f; exact mono_comp _ _); exact mono_of_mono _ (kernel.ι D.θB)
  have hEx_uV : (ShortComplex.mk uToVθ vθToWθ huv).Exact := by
    rw [Rep.exact_iff_function_exact]; intro k; refine ⟨fun hk ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ rep_comp_zero huv u⟩
    obtain ⟨j, hj⟩ := (hEx_VW _).1 (show D.vToW.hom ((kernel.ι D.θ).hom k) = 0 by rw [← rep_sq_apply (kernel.lift_ι D.θW (kernel.ι D.θ ≫ D.vToW) (by rw [Category.assoc, D.comm_W, kernel.condition_assoc, zero_comp])) k, hk, map_zero])
    obtain ⟨u, hu⟩ := ((Rep.exact_iff_function_exact _).1 hExU j).1 (hInj_incl (by rw [← rep_sq_apply D.comm_J j, hj, map_zero]; exact rep_comp_zero (kernel.condition D.θ) k))
    exact ⟨u, (Rep.mono_iff_injective (kernel.ι D.θ)).1 inferInstance (by dsimp only; rw [rep_sq_apply (kernel.lift_ι D.θ (smoothSUnitsToSIdeles F H S T ≫ D.jToV) _) u, hu, hj])⟩
  have hEx_Vδ : (ShortComplex.mk vθToWθ δ hvδ).Exact := by
    rw [Rep.exact_iff_function_exact]; intro w; refine ⟨fun hw ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ rep_comp_zero hvδ k⟩
    obtain ⟨v, c, hv, hc⟩ := hδ_lift w; obtain ⟨j, hj⟩ := ((Rep.exact_iff_function_exact _).1 hExCl c).1 ((hδ_spec w hv hc).symm.trans hw)
    obtain ⟨k, hk⟩ := rep_ker_mem D.θ (by show D.θ.hom (v - D.jToV.hom j) = 0; rw [map_sub, rep_sq_apply D.comm_J j, hj, hc, sub_self])
    exact ⟨k, (Rep.mono_iff_injective (kernel.ι D.θW)).1 inferInstance (by rw [rep_sq_apply (kernel.lift_ι D.θW (kernel.ι D.θ ≫ D.vToW) _) k, hk, map_sub, rep_comp_zero D.jToV_comp_vToW j, sub_zero, hv])⟩
  have hEpi_δ : Epi δ := (Rep.epi_iff_surjective _).2 fun r ↦ by obtain ⟨c, hc⟩ := (Rep.epi_iff_surjective (ideleClassToRayClassS F H S T)).1 hEpiCl r; obtain ⟨v, hv⟩ := (Rep.epi_iff_surjective D.θ).1 D.epi_θ (incl.hom c); obtain ⟨w, hw⟩ := rep_ker_mem D.θW (by show D.θW.hom (D.vToW.hom v) = 0; rw [rep_sq_apply D.comm_W v, hv]; exact rep_comp_zero (Rep.splittingModuleIncl_comp_splittingModuleProj _ _) c); exact ⟨w, by change δfun w = r; rw [hδ_spec w hw.symm hv.symm, hc]⟩
  have hEx_WBY : (ShortComplex.mk wθToBθ bθToYθ hwθ_zero).Exact := by
    rw [Rep.exact_iff_function_exact]; intro b; refine ⟨fun hb ↦ ?_, fun ⟨w, hw⟩ ↦ hw ▸ rep_comp_zero hwθ_zero w⟩
    obtain ⟨w, hw⟩ := ((Rep.exact_iff_function_exact _).1 D.rowWBY_shortExact.exact _).1 (show D.bToY.hom ((kernel.ι D.θB).hom b) = 0 by rw [← rep_sq_apply (kernel.lift_ι D.θY (kernel.ι D.θB ≫ D.bToY) (by rw [Category.assoc, D.comm_Y, kernel.condition_assoc, zero_comp])) b, hb, map_zero])
    have hAugMono : Mono (Rep.augmentationι ℤ (GalG F H)) := mono_of_isLimit_fork (Rep.augmentationιIsKernel ℤ (GalG F H))
    obtain ⟨k, hk⟩ := rep_ker_mem D.θW ((Rep.mono_iff_injective (Rep.augmentationι ℤ (GalG F H))).1 hAugMono (by rw [← rep_sq_apply D.comm_γ w, hw, map_zero]; exact rep_comp_zero (kernel.condition D.θB) b))
    exact ⟨k, (Rep.mono_iff_injective (kernel.ι D.θB)).1 inferInstance (by rw [rep_sq_apply (kernel.lift_ι D.θB (kernel.ι D.θW ≫ D.γ) _) k, hk, hw])⟩
  have hEpi_bθ : Epi bθToYθ := (Rep.epi_iff_surjective _).2 fun y ↦ by
    obtain ⟨b, hb⟩ := (Rep.epi_iff_surjective D.bToY).1 D.rowWBY_shortExact.epi_g ((kernel.ι D.θY).hom y); have hAugEx := ShortComplex.exact_of_f_is_kernel (ShortComplex.mk (Rep.augmentationι ℤ (GalG F H)) (Rep.augmentation ℤ (GalG F H)) (Rep.augmentationι_comp_augmentation ℤ (GalG F H))) (Rep.augmentationιIsKernel ℤ (GalG F H))
    obtain ⟨d, hd⟩ := ((Rep.exact_iff_function_exact _).1 hAugEx _).1 (show (Rep.augmentation ℤ (GalG F H)).hom (D.θB.hom b) = 0 by rw [← rep_sq_apply D.comm_Y b, hb]; exact rep_comp_zero (kernel.condition D.θY) y); dsimp only at hd
    obtain ⟨w, hw⟩ := (Rep.epi_iff_surjective D.θW).1 D.epi_θW d; obtain ⟨b', hb'⟩ := rep_ker_mem D.θB (by show D.θB.hom (b - D.γ.hom w) = 0; rw [map_sub, rep_sq_apply D.comm_γ w, hw, hd, sub_self])
    exact ⟨b', (Rep.mono_iff_injective (kernel.ι D.θY)).1 inferInstance (by rw [rep_sq_apply (kernel.lift_ι D.θY (kernel.ι D.θB ≫ D.bToY) _) b', hb', map_sub, rep_comp_zero D.γ_comp_bToY w, sub_zero, hb])⟩
  have hEx_bθ : (ShortComplex.mk wθToBθ (bθToYθ ≫ D.ker_θY_iso.hom) (by rw [← Category.assoc, hwθ_zero, zero_comp])).Exact := ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ (𝟙 _) wθToBθ bθToYθ D.ker_θY_iso.hom (Category.id_comp _).symm rfl hwθ_zero hEx_WBY
  have hEx_uB : (ShortComplex.mk uToVθ (vθToWθ ≫ wθToBθ) (by rw [← Category.assoc, huv, zero_comp])).Exact := ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ (𝟙 _) uToVθ vθToWθ wθToBθ (Category.id_comp _).symm rfl huv hEx_uV
  have hfin_U : Module.Finite ℤ (smoothSUnitsRep F H S T).V := by let _ : Finite ↥(primesAbove (𝓞 F) (𝓞 H) (S : Set _)) := (primesAbove_finite (𝓞 F) (𝓞 H) (Set.toFinite _)).to_subtype; have : AddGroup.FG (Additive ↥((primesAbove (𝓞 F) (𝓞 H) (S : Set _)).unit H)) := AddGroup.fg_iff_mul_fg.mpr inferInstance; have : AddGroup.FG (smoothSUnitsRep F H S T).V := addGroup_fg_of_injective (Subgroup.inclusion (inf_le_left : smoothSUnits F H S T ≤ _)).toAdditive fun a b hab ↦ Additive.toMul.injective (Subtype.ext (congrArg (fun x : Additive ↥((primesAbove (𝓞 F) (𝓞 H) (S : Set _)).unit H) ↦ (x.toMul : Hˣ)) hab)); exact rep_finite_of_fg _
  have hfin_Wθ : Module.Finite ℤ (kernel D.θW).V := by have := D.fg_ker_θB; have := rep_fg (kernel D.θB); have : AddGroup.FG (kernel D.θW).V := addGroup_fg_of_injective wθToBθ.hom.toAddMonoidHom ((Rep.mono_iff_injective wθToBθ).1 hMono_w); exact rep_finite_of_fg _
  have hfin_Vθ : Module.Finite ℤ (kernel D.θ).V := moduleFinite_middle_of_exact uToVθ vθToWθ huv hEx_uV
  have hSES_θ : (ShortComplex.mk (kernel.ι D.θ) D.θ (kernel.condition D.θ)).ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel D.θ), mono_f := inferInstance, epi_g := D.epi_θ }
  obtain ⟨hzP1, hP1⟩ := shortExact_cokernel_comp vθToWθ wθToBθ δ (bθToYθ ≫ D.ker_θY_iso.hom) hvδ (by rw [← Category.assoc, hwθ_zero, zero_comp]) hEx_Vδ hEpi_δ hEx_bθ hMono_w (epi_comp _ _)
  refine ⟨{ nabla := cokernel (vθToWθ ≫ wθToBθ), Vθ := kernel D.θ, Bθ := kernel D.θB, uToV := uToVθ, vToB := vθToWθ ≫ wθToBθ, bToNabla := cokernel.π (vθToWθ ≫ wθToBθ), uToV_comp_vToB := by rw [← Category.assoc, huv, zero_comp], vToB_comp_bToNabla := cokernel.condition _, mono_uToV := hMono_u, exact_uV_vB := hEx_uB, exact_vB_bN := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _), epi_bToNabla := inferInstance, clToNabla := hEx_Vδ.desc (wθToBθ ≫ cokernel.π (vθToWθ ≫ wθToBθ)) (by rw [← Category.assoc, cokernel.condition]), nablaToX := cokernel.desc (vθToWθ ≫ wθToBθ) (bθToYθ ≫ D.ker_θY_iso.hom) (by rw [Category.assoc, reassoc_of% hwθ_zero, zero_comp, comp_zero]), clToNabla_comp_nablaToX := hzP1, p1_shortExact := hP1, fg_Vθ := hfin_Vθ, ct_Vθ := fun U _ n ↦ TauCeti.TateCohomology.isZero_X₁_of_isZero_X₃_of_isZero_X₂ ((Rep.shortExact_res U.subtype).2 hSES_θ) (n - 1) n (by omega) (isZero_tateCohomology_res_globalSplittingModule F H U (n - 1)) (D.ct_V U n), fg_Bθ := D.fg_ker_θB, proj_Bθ := D.proj_ker_θB }⟩

/-- The `T`-smoothed Ritter–Weiss module `∇_S^T` as a `Rep ℤ Gal(H/F)`. -/
def ritterWeissModule (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hdisj : Disjoint S T)
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    Rep ℤ (GalG F H) := (Classical.choice (exists_ritterWeissData F H S T hdisj hS_ram)).nabla

/-- The unsmoothed Ritter–Weiss module `∇_S = ∇_S^∅` as a `Rep ℤ Gal(H/F)`. -/
def ritterWeissModuleUnsmoothed (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    Rep ℤ (GalG F H) := ritterWeissModule F H S ∅ (Finset.disjoint_empty_right S) hS_ram

/-- `∇_S^T` as a `ℤ[Gal(H/F)]`-module. -/
abbrev ritterWeissAsModule (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hdisj : Disjoint S T)
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    Type := (ritterWeissModule F H S T hdisj hS_ram).ρ.asModule

omit [IsGalois F H] in
/-- **Property (P1) of DK §6**: the canonical short exact sequence
`0 → Cl_S^T(H) → ∇_S^T → X_{H,S} → 0` for any `RitterWeissData F H S T`. -/
theorem ritterWeiss_P1_shortExact {S T : Finset (HeightOneSpectrum (𝓞 F))}
    (D : RitterWeissData F H S T) :
    (ShortComplex.mk D.clToNabla D.nablaToX D.clToNabla_comp_nablaToX).ShortExact := D.p1_shortExact

/-- `∇_S^T` is finitely generated over `ℤ` (and hence over `ℤ[Gal(H/F)]`). -/
theorem moduleFinite_nabla {S T : Finset (HeightOneSpectrum (𝓞 F))}
    (D : RitterWeissData F H S T) :
    Module.Finite ℤ D.nabla.V :=
  let _ := ‹IsGalois F H›; have := D.fg_Bθ
  Module.Finite.of_surjective D.bToNabla.hom.toLinearMap ((Rep.epi_iff_surjective D.bToNabla).1 D.epi_bToNabla)

/-- `∇_S^T` is finitely generated as a `ℤ[Gal(H/F)]`-module. -/
theorem moduleFinite_monoidAlgebra_nabla {S T : Finset (HeightOneSpectrum (𝓞 F))}
    (D : RitterWeissData F H S T) :
    Module.Finite (MonoidAlgebra ℤ (GalG F H)) D.nabla.ρ.asModule :=
  have := moduleFinite_nabla F H D; moduleFinite_asModule_of_V D.nabla

/-- **Projective dimension ≤ 1 of `V^θ` via Nakayama–Rim** (`Rep.projective_ker_of_isZero_res`):
every surjection from a projective `ℤ[G]`-module onto `V^θ` has projective kernel. -/
theorem projective_ker_of_surjective_Vθ {S T : Finset (HeightOneSpectrum (𝓞 F))}
    (D : RitterWeissData F H S T) {P : Type*} [AddCommGroup P]
    [Module (MonoidAlgebra ℤ (GalG F H)) P] [Module.Projective (MonoidAlgebra ℤ (GalG F H)) P]
    (f : P →ₗ[MonoidAlgebra ℤ (GalG F H)] D.Vθ.ρ.asModule) (hf : Function.Surjective f) :
    Module.Projective (MonoidAlgebra ℤ (GalG F H)) (LinearMap.ker f) :=
  let _ := ‹IsGalois F H›
  Rep.projective_ker_of_isZero_res (fun _p hp ↦ Or.inr (PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible)) D.Vθ D.ct_Vθ f hf

/-- Finite projective resolution of length 1 for `V^θ`: there is a surjection `ℤ[G]^n ↠ V^θ`
with projective kernel. -/
theorem exists_finite_proj_resolution_Vθ {S T : Finset (HeightOneSpectrum (𝓞 F))}
    (D : RitterWeissData F H S T) :
    ∃ (n : ℕ) (f : (Fin n → MonoidAlgebra ℤ (GalG F H)) →ₗ[MonoidAlgebra ℤ (GalG F H)]
        D.Vθ.ρ.asModule),
      Function.Surjective f ∧
      Module.Projective (MonoidAlgebra ℤ (GalG F H)) (LinearMap.ker f) := by
  have := D.fg_Vθ; obtain ⟨s, hs⟩ := (moduleFinite_asModule_of_V D.Vθ).fg_top; let e := s.equivFin.symm
  let f : (Fin s.card → MonoidAlgebra ℤ (GalG F H)) →ₗ[MonoidAlgebra ℤ (GalG F H)] D.Vθ.ρ.asModule := Fintype.linearCombination (MonoidAlgebra ℤ (GalG F H)) fun i ↦ (e i : D.Vθ.ρ.asModule)
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]; convert hs; ext x; exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨s.equivFin ⟨x, hx⟩, by simp [e]⟩⟩
  exact ⟨s.card, f, hf, projective_ker_of_surjective_Vθ F H D f hf⟩

end General

/-- Specialization of `exists_ritterWeissData` to `DKSData ℓ F H` (using its finite smoothing set
`d.T` and any finite `S` containing the primes above `ℓ` and disjoint from `d.T`). -/
theorem exists_ritterWeissData_of_DKSData (ℓ : ℕ) [Fact ℓ.Prime]
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]
    (d : DKSData ℓ F H) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS_ℓ : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → v ∈ S)
    (hdisj : Disjoint S d.T) :
    Nonempty (RitterWeissData F H S d.T) := exists_ritterWeissData F H S d.T hdisj fun v hv ↦ d.hram v fun hmem ↦ hv (hS_ℓ v hmem)

end Lib.BrumerStark.RitterWeiss
