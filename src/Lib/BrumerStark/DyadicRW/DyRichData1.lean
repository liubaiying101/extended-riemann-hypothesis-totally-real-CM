module

public import Lib.BrumerStark.DyadicRW.DyRichBottom1
public import Lib.BrumerStark.DyadicRW.DyRichTop1
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Lib.Adelic.Adeles.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Enriched Ritter–Weiss Diagram Data (`RichDiagram`), part 1 (port of `RitterWeiss.RichData`)
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AdicCompletionExtension Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

/-- Enriched Ritter–Weiss diagram data bundling `RichTopData`, `RichBottomData`, `RitterWeissData`,
the intermediate module `Wθ`, and the exact snake-lemma and kernel compatibilities. -/
structure RichDiagram (S T : Finset (HeightOneSpectrum (𝓞 F))) (C : DyadicPlaceChoice F H) where
  top : RichTopData F H S T C
  bot : RichBottomData F H S top.S' top.hSS' top.wInf C.wFin
  rw : RitterWeissData F H S T
  Wθ : Rep ℤ (GalG F H)
  vToWθ : rw.Vθ ⟶ Wθ
  wθToBθ : Wθ ⟶ rw.Bθ
  vToWθ_comp_wθToBθ : vToWθ ≫ wθToBθ = rw.vToB
  mono_wθToBθ : Mono wθToBθ
  wθToBθ_comp_bθToX : wθToBθ ≫ (rw.bToNabla ≫ rw.nablaToX) = 0
  shortExact_wθ_bθ_X :
    (ShortComplex.mk wθToBθ (rw.bToNabla ≫ rw.nablaToX) wθToBθ_comp_bθToX).ShortExact
  vθIso : rw.Vθ ≅ kernel (richθ F H S T top.S' top.wInf C.wFin top.ψInf C.ψ)
  wθIso : Wθ ≅ kernel (smoothθW F H S top.S' top.wInf C.wFin)
  bθIso : rw.Bθ ≅ kernel bot.θB
  uToV_comm :
    rw.uToV ≫ vθIso.hom ≫
        kernel.ι (richθ F H S T top.S' top.wInf C.wFin top.ψInf C.ψ) =
      smoothSUnitsToSmoothIdelesAux F H S T ≫
        richJToV F H S T top.S' top.hSS' top.hS'T top.wInf C.wFin
  vToW_comm :
    vθIso.inv ≫ vToWθ ≫ wθIso.hom ≫ kernel.ι (smoothθW F H S top.S' top.wInf C.wFin) =
      kernel.ι (richθ F H S T top.S' top.wInf C.wFin top.ψInf C.ψ) ≫
        richVToW F H S T top.S' top.wInf C.wFin
  wToB_comm :
    wθIso.inv ≫ wθToBθ ≫ bθIso.hom ≫ kernel.ι bot.θB =
      kernel.ι (smoothθW F H S top.S' top.wInf C.wFin) ≫ bot.γ
  bToX_comm :
    bθIso.inv ≫ rw.bToNabla ≫ rw.nablaToX ≫ bot.ker_θY_iso.inv ≫
        kernel.ι (TauCeti.permutationAugmentation ℤ (GalG F H) (PlacesAbove F H Finset.univ S)) =
      kernel.ι bot.θB ≫ bot.bToY
  snake_comm : ∀ (w : Wθ.V) (v0 : (smoothV F H T top.S' top.wInf C.wFin).V)
      (c : (ideleClassRep F H).V),
    (richVToW F H S T top.S' top.wInf C.wFin).hom v0 =
      (kernel.ι (smoothθW F H S top.S' top.wInf C.wFin)).hom (wθIso.hom.hom w) →
    (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom c =
      (richθ F H S T top.S' top.wInf C.wFin top.ψInf C.ψ).hom v0 →
    rw.clToNabla.hom (Additive.ofMul (ideleClassToRayClassSHom F H S T c.toMul)) =
      rw.bToNabla.hom (wθToBθ.hom w)

/-- Free `ℤ[G]`-basis of `rd.rw.Bθ.ρ.asModule` transported along `rd.bθIso`. -/
def RichDiagram.basisBθ {S T : Finset (HeightOneSpectrum (𝓞 F))} {C : DyadicPlaceChoice F H}
    (rd : RichDiagram F H S T C) :
    Module.Basis (Fin rd.bot.rankB) (MonoidAlgebra ℤ (GalG F H)) rd.rw.Bθ.ρ.asModule :=
  rd.bot.basisKerθB.map
    (Rep.equivalenceModuleMonoidAlgebra.functor.mapIso rd.bθIso.symm).toLinearEquiv

section Helpers

open scoped AdeleGaloisAction

variable {F H}

omit [NumberField F] [IsGalois F H] in
lemma dyr_ideleFiniteCoord_smul (σ : H ≃ₐ[F] H) (x : IdeleGroup (𝓞 H) H)
    {w w' : HeightOneSpectrum (𝓞 H)} (hw : ∀ z : H, w'.valuation H (σ z) = w.valuation H z) :
    (w'.ideleFiniteCoord (σ • x) : w'.adicCompletion H) =
      HeightOneSpectrum.adicCompletionCongr w w' σ.toRingEquiv hw (w.ideleFiniteCoord x) := by
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, ← IdeleGroup.coe_toFiniteIdele, toFiniteIdele_smul,
    Units.coe_map, MonoidHom.coe_ofClass, finiteAdeleGaloisAction_apply,
    finiteAdeleEquiv_apply_eq_adicCompletionCongr σ.toRingEquiv hw,
    HeightOneSpectrum.coe_ideleFiniteCoord, ← IdeleGroup.coe_toFiniteIdele]

omit [IsGalois F H] in
lemma dyr_val_actPlace_inv (σ : H ≃ₐ[F] H) (w : HeightOneSpectrum (𝓞 H)) (z : H) :
    w.valuation H (σ z) = (actPlace σ⁻¹ w).valuation H z := by
  simpa [← actPlace_mul] using valuation_actPlace σ (actPlace σ⁻¹ w) z

omit [IsGalois F H] in open Classical in
theorem dyr_smul_mem_ideleCongruenceSubgroup (T : Finset (HeightOneSpectrum (𝓞 F)))
    (σ : H ≃ₐ[F] H) {x : IdeleGroup (𝓞 H) H}
    (hx : x ∈ ideleCongruenceSubgroup (smoothingModulusT F H T)) :
    σ • x ∈ ideleCongruenceSubgroup (smoothingModulusT F H T) := by
  set 𝔪 := smoothingModulusT F H T; rw [mem_ideleCongruenceSubgroup_iff] at hx ⊢
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_, fun _ hu ↦ absurd hu (by simp [𝔪, smoothingModulusT])⟩
  · have hw' : ¬ (actPlace σ⁻¹ w).asIdeal ∣ 𝔪.finitePart := by
      rwa [← Modulus.mem_support_iff, actPlace_mem_support_iff, Modulus.mem_support_iff]
    rw [dyr_ideleFiniteCoord_smul σ x (dyr_val_actPlace_inv σ w), valued_adicCompletionCongr]
    exact hx.1 _ hw'
  · have hw' : (actPlace σ⁻¹ w).asIdeal ∣ 𝔪.finitePart := by
      rwa [← Modulus.mem_support_iff, actPlace_mem_support_iff, Modulus.mem_support_iff]
    rw [dyr_ideleFiniteCoord_smul σ x (dyr_val_actPlace_inv σ w),
      ← map_one (adicCompletionCongr (actPlace σ⁻¹ w) w σ.toRingEquiv (dyr_val_actPlace_inv σ w)),
      ← map_sub, valued_adicCompletionCongr, ← smoothingModulusT_exponent_actPlace T σ⁻¹ w]
    exact hx.2.1 _ hw'

lemma dyr_notMem_support_to_integral {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} {w : HeightOneSpectrum (𝓞 K)} (hw : w ∉ 𝔪.support) :
    w.asIdeal ∈ integralIdealsPrimeTo 𝔪 :=
  Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff.mpr ⟨w.ne_bot, fun v hv hdvd ↦
    hw ((HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top
      (Ideal.le_of_dvd hdvd))) ▸ hv)⟩)

omit [IsGalois F H] in open Classical in
theorem dyr_rayClassQuotient_smul (T : Finset (HeightOneSpectrum (𝓞 F)))
    (σ : H ≃ₐ[F] H) (c : IdeleClassGroup (𝓞 H) H) :
    rayClassQuotient (smoothingModulusT F H T) (σ • c) =
      rayClassAutT T σ (rayClassQuotient (smoothingModulusT F H T) c) := by
  set 𝔪 := smoothingModulusT F H T
  suffices (rayClassQuotient 𝔪).comp (MulDistribMulAction.toMonoidHom _ σ) =
      (rayClassAutT T σ).comp (rayClassQuotient 𝔪) from DFunLike.congr_fun this c
  refine ideleClassGroup_hom_ext_of_raySubgroup_le (𝔪 := 𝔪) ?_ ?_ fun w hw π hπ ↦ ?_
  · rintro c' hc'; obtain ⟨x, hx, rfl⟩ := mem_raySubgroup_iff.mp hc'
    change rayClassQuotient 𝔪 (σ • (x : IdeleClassGroup (𝓞 H) H)) = 1
    rw [ideleClass_smul_mk, ← MonoidHom.mem_ker, ker_rayClassQuotient]
    exact mem_raySubgroup_iff.mpr ⟨σ • x, dyr_smul_mem_ideleCongruenceSubgroup T σ hx, rfl⟩
  · intro c' hc'; change rayClassAutT T σ (rayClassQuotient 𝔪 c') = 1
    rw [(ker_rayClassQuotient 𝔪).ge hc', map_one]
  · have hw_cop := dyr_notMem_support_to_integral hw
    have hsw_cop := dyr_notMem_support_to_integral ((actPlace_mem_support_iff T σ w).not.mpr hw)
    let hw_val : ∀ z : H, (actPlace σ w).valuation H (σ z) = w.valuation H z := valuation_actPlace σ w
    let π' : ((actPlace σ w).adicCompletion H)ˣ :=
      Units.map (HeightOneSpectrum.adicCompletionCongr w (actPlace σ w) σ.toRingEquiv hw_val).toMonoidHom π
    have hπ' : IsUniformizer ((actPlace σ w).adicCompletion H) π' := by
      rw [HeightOneSpectrum.isUniformizer_iff_valued_eq_exp_neg_one] at hπ ⊢
      change Valued.v (HeightOneSpectrum.adicCompletionCongr w (actPlace σ w) σ.toRingEquiv hw_val
        (π : w.adicCompletion H)) = WithZero.exp (-1)
      rwa [HeightOneSpectrum.valued_adicCompletionCongr]
    have hsmul_idele : σ • IdeleGroup.ofAdicCompletion (𝓞 H) H w π =
        IdeleGroup.ofAdicCompletion (𝓞 H) H (actPlace σ w) π' := by
      refine IdeleGroup.ext (fun u ↦ Units.ext ?_) (fun v ↦ Units.ext ?_)
      · rw [InfinitePlace.coe_ideleInfiniteCoord, coe_idele_smul, adeleGaloisAction_fst]
        have h1 : (IdeleGroup.ofAdicCompletion (𝓞 H) H w π : AdeleRing (𝓞 H) H).1 = 1 :=
          funext fun _ ↦ by simp
        rw [h1, map_one, Pi.one_apply, InfinitePlace.ideleInfiniteCoord_ofAdicCompletion, Units.val_one]
      · by_cases hv : v = actPlace σ w
        · subst hv; rw [dyr_ideleFiniteCoord_smul σ _ hw_val,
            HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self,
            HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self]; rfl
        · have hne : actPlace σ⁻¹ v ≠ w := fun h ↦ hv (by
            have h' := congrArg (actPlace σ) h; rwa [← actPlace_mul, mul_inv_cancel, actPlace_one] at h')
          rw [dyr_ideleFiniteCoord_smul σ _ (dyr_val_actPlace_inv σ v),
            HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne _ hne,
            HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne _ hv, Units.val_one, map_one]
          simp
    have h1 := rayClassQuotient_ofAdicCompletion_of_isUniformizer (𝔪 := 𝔪) hπ
      (NumberFieldArithmetic.integralIdealsAwayHom H 𝔪.support ⟨w.asIdeal, hw_cop⟩)
      (NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪.support ⟨w.asIdeal, hw_cop⟩)
    have h2 := rayClassQuotient_ofAdicCompletion_of_isUniformizer (𝔪 := 𝔪) hπ'
      (NumberFieldArithmetic.integralIdealsAwayHom H 𝔪.support ⟨(actPlace σ w).asIdeal, hsw_cop⟩)
      (NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪.support ⟨(actPlace σ w).asIdeal, hsw_cop⟩)
    simp only [IdeleClassGroup.ofAdicCompletion_apply] at h1 h2 ⊢
    change rayClassQuotient 𝔪 (σ • (IdeleGroup.ofAdicCompletion (𝓞 H) H w π : IdeleClassGroup (𝓞 H) H)) =
      rayClassAutT T σ (rayClassQuotient 𝔪 (IdeleGroup.ofAdicCompletion (𝓞 H) H w π))
    rw [ideleClass_smul_mk, hsmul_idele, h2, h1, ← idealClass_apply, ← idealClass_apply,
      rayClassAutT_idealClass]
    exact congrArg (idealClass 𝔪) (Subtype.ext (asIdeal_actPlace σ w))

variable (F H)

lemma dyr_smoothIdelesToIdeleClassAux_hom_apply (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (x : Additive (smoothIdelesSubgroup F H S T)) :
    (smoothIdelesToIdeleClassAux F H S T).hom (x : smoothIdelesRepAux F H S T) =
      Additive.ofMul ((x.toMul : IdeleGroup (𝓞 H) H) : IdeleClassGroup (𝓞 H) H) := by
  let _ := ‹IsGalois F H›; dsimp only [smoothIdelesToIdeleClassAux]
  change (idelesToIdeleClass F H).hom _ = _; rw [idelesToIdeleClass_hom_apply]; rfl

lemma dyr_smoothSUnitsToSmoothIdelesAux_exact (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ z : smoothSUnitsToSmoothIdelesAux F H S T ≫ smoothIdelesToIdeleClassAux F H S T = 0,
      Mono (smoothSUnitsToSmoothIdelesAux F H S T) ∧
      (ShortComplex.mk (smoothSUnitsToSmoothIdelesAux F H S T)
        (smoothIdelesToIdeleClassAux F H S T) z).Exact := by
  have hz : smoothSUnitsToSmoothIdelesAux F H S T ≫ smoothIdelesToIdeleClassAux F H S T = 0 := by
    refine Rep.hom_ext <| DFunLike.ext _ _ fun (a : Additive (RitterWeiss.smoothSUnits F H S T)) ↦ ?_
    change (smoothIdelesToIdeleClassAux F H S T).hom
      ((smoothSUnitsToSmoothIdelesAux F H S T).hom a : smoothIdelesRepAux F H S T) = 0
    erw [dyr_smoothIdelesToIdeleClassAux_hom_apply]
    exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).mpr ⟨a.toMul.1, rfl⟩)
  refine ⟨hz, (Rep.mono_iff_injective _).mpr fun a b hab ↦ ?_, ?_⟩
  · obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace H))
    have h := congrArg (fun x : smoothIdelesRepAux F H S T ↦
      (w.ideleInfiniteCoord (Additive.toMul (by exact x : Additive (smoothIdelesSubgroup F H S T))).1 :
        w.Completion)) hab
    change (w.ideleInfiniteCoord (IdeleGroup.unitEmbedding (𝓞 H) H a.toMul.1) : w.Completion) =
      (w.ideleInfiniteCoord (IdeleGroup.unitEmbedding (𝓞 H) H b.toMul.1) : w.Completion) at h
    rw [InfinitePlace.ideleInfiniteCoord_unitEmbedding, InfinitePlace.ideleInfiniteCoord_unitEmbedding] at h
    exact Additive.toMul.injective <| Subtype.ext <| Units.ext <|
      (algebraMap H w.Completion).injective (by simpa using h)
  · rw [Rep.exact_iff_function_exact]; intro (x : Additive (smoothIdelesSubgroup F H S T))
    refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ congrArg (·.hom a) hz⟩
    dsimp only at hx; erw [dyr_smoothIdelesToIdeleClassAux_hom_apply] at hx
    obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff _).mp (congrArg Additive.toMul hx)
    refine ⟨Additive.ofMul ⟨a, fun w hw ↦ ?_,
      mem_congruenceSubgroup.mpr (unitEmbedding_mem_ideleCongrOneSubgroup_iff.mp (ha ▸ x.toMul.2.2))⟩,
      congrArg Additive.ofMul (Subtype.ext ha)⟩
    have hm := mem_sIdeles_iff.1 (ha ▸ x.toMul.2.1) w fun h ↦
      hw ((mem_primesAbove_iff (𝓞 F) (𝓞 H) (S : Set _) w).2 h)
    rw [HeightOneSpectrum.ideleFiniteCoord_unitEmbedding] at hm
    have hv : Valued.v (algebraMap H (w.adicCompletion H) (a : H)) = w.valuation H (a : H) :=
      w.valuedAdicCompletion_eq_valuation' (a : H)
    change Valued.v (algebraMap H (w.adicCompletion H) (a : H)) = 1 at hm; rwa [hv] at hm

def dyr_ideleClassToRayClassS (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    ideleClassRep F H ⟶ Rep.of (rayClassSRep F H S T) :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (ideleClassToRayClassSHom F H S T).toAdditive.toIntLinearMap fun σ c ↦
      Additive.toMul.injective <| by
        change QuotientGroup.mk (rayClassQuotient (smoothingModulusT F H T) (σ • c.toMul)) =
          QuotientGroup.mk (rayClassAutT T σ (rayClassQuotient (smoothingModulusT F H T) c.toMul))
        rw [dyr_rayClassQuotient_smul]

omit [IsGalois F H] in open Classical in
lemma dyr_rayClassQuotient_smoothSIdeles_mem (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (x : smoothIdelesSubgroup F H S T) :
    rayClassQuotient (smoothingModulusT F H T) (x.1 : IdeleClassGroup (𝓞 H) H) ∈
      rayClassSubgroupS F H S T := by
  set 𝔪 := smoothingModulusT F H T; set a := IdeleGroup.toFiniteIdele (𝓞 H) H x.1
  rw [rayClassQuotient_mk_of_mem x.2.2]
  have hmem := toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo x.2.2
  let s := (FiniteAdeleRing.hasFiniteMulSupport_unitOfPrime_zpow_adicOrd a).toFinset
  have hw_prop : ∀ w ∈ s, w ∈ primesOverFinset F H S ∧ w ∉ 𝔪.support := fun w hw ↦ by
    have hne : FiniteAdeleRing.adicOrd a w ≠ 0 := fun h0 ↦ by
      have hm := (Set.Finite.mem_toFinset _).mp hw; simp [Function.mem_mulSupport, h0] at hm
    refine ⟨by_contra fun hnot ↦ hne (FiniteAdeleRing.adicOrd_eq_zero_iff.mpr ?_), fun hsup ↦ hne ?_⟩
    · have hwS : w ∉ primesAbove (𝓞 F) (𝓞 H) (S : Set _) := fun hmemS ↦
        hnot ⟨HeightOneSpectrum.under (𝓞 F) w,
          Finset.mem_coe.mp ((mem_primesAbove_iff (𝓞 F) (𝓞 H) (S : Set _) w).1 hmemS), ⟨rfl⟩⟩
      rw [IdeleGroup.coe_toFiniteIdele, ← HeightOneSpectrum.coe_ideleFiniteCoord]
      exact mem_sIdeles_iff.1 x.2.1 w fun h ↦ hwS ((mem_primesAbove_iff (𝓞 F) (𝓞 H) (S : Set _) w).2 h)
    · have hcnt := (NumberFieldArithmetic.mem_idealsAway_iff.mp hmem) w hsup
      rwa [FiniteAdeleRing.count_coe_toFractionalIdeal] at hcnt
  let f : HeightOneSpectrum (𝓞 H) → idealsPrimeTo 𝔪 := fun w ↦
    if hw : w ∈ s then NumberFieldArithmetic.integralIdealsAwayHom H 𝔪.support
      ⟨w.asIdeal, dyr_notMem_support_to_integral (hw_prop w hw).2⟩ ^ FiniteAdeleRing.adicOrd a w else 1
  have hprod : (⟨FiniteAdeleRing.toFractionalIdeal a, hmem⟩ : idealsPrimeTo 𝔪) = ∏ w ∈ s, f w := by
    apply Subtype.ext; change FiniteAdeleRing.toFractionalIdeal a = (idealsPrimeTo 𝔪).subtype (∏ w ∈ s, f w)
    rw [map_prod, FiniteAdeleRing.toFractionalIdeal_apply,
      finprod_eq_prod_of_mulSupport_subset _ (s := s) (fun _ h ↦ (Set.Finite.mem_toFinset _).mpr h)]
    have hp {M : Type} [CommMonoid M] (g : HeightOneSpectrum (𝓞 H) → Mˣ)
        (t : Finset (HeightOneSpectrum (𝓞 H))) :
        Units.val (∏ w ∈ t, g w) = ∏ w ∈ t, Units.val (g w) := by
      induction t using Finset.induction_on with | empty => simp | insert w s hw ih => simp [Finset.prod_insert hw, ih]
    refine Units.ext (by
      rw [hp (fun i ↦ i.unitOfPrime H ^ FiniteAdeleRing.adicOrd a i) s,
        hp (fun w ↦ (idealsPrimeTo 𝔪).subtype (f w)) s]
      refine Finset.prod_congr rfl fun w hw ↦ ?_
      simp only [f, dite_eq_left_of_eq_true (eq_true hw), map_zpow, Subgroup.coe_subtype, Units.val_zpow_eq_zpow_val]
      congr 1; exact congrArg Units.val (Units.ext (by rw [NumberFieldArithmetic.coe_integralIdealsAwayHom, coe_unitOfPrime])))
  rw [hprod, map_prod]; refine Subgroup.prod_mem _ fun w hw ↦ ?_
  simp only [f, dite_eq_left_of_eq_true (eq_true hw), map_zpow]
  exact Subgroup.zpow_mem (rayClassSubgroupS F H S T)
    (Subgroup.subset_closure ⟨w, dyr_notMem_support_to_integral (hw_prop w hw).2,
      (hw_prop w hw).1, (idealClass_apply 𝔪 _).symm⟩) _

lemma dyr_ideleClassToRayClassS_exact (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ z : smoothIdelesToIdeleClassAux F H S T ≫ dyr_ideleClassToRayClassS F H S T = 0,
      Epi (dyr_ideleClassToRayClassS F H S T) ∧
      (ShortComplex.mk (smoothIdelesToIdeleClassAux F H S T)
        (dyr_ideleClassToRayClassS F H S T) z).Exact := by
  set 𝔪 := smoothingModulusT F H T
  have hz : smoothIdelesToIdeleClassAux F H S T ≫ dyr_ideleClassToRayClassS F H S T = 0 := by
    refine Rep.hom_ext <| DFunLike.ext _ _ fun (x : Additive (smoothIdelesSubgroup F H S T)) ↦ ?_
    change (dyr_ideleClassToRayClassS F H S T).hom ((smoothIdelesToIdeleClassAux F H S T).hom (x : smoothIdelesRepAux F H S T)) = 0
    rw [dyr_smoothIdelesToIdeleClassAux_hom_apply]
    exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).mpr (dyr_rayClassQuotient_smoothSIdeles_mem F H S T x.toMul))
  refine ⟨hz, (Rep.epi_iff_surjective _).mpr fun c ↦ ?_, ?_⟩
  · obtain ⟨q, hq⟩ := rayClassQuotient_surjective 𝔪 (Quotient.out c.toMul)
    refine ⟨Additive.ofMul q, congrArg Additive.ofMul ?_⟩
    change QuotientGroup.mk (rayClassQuotient 𝔪 q) = c.toMul; rw [hq]; exact Quotient.out_eq c.toMul
  · rw [Rep.exact_iff_function_exact]; intro (c : Additive (IdeleClassGroup (𝓞 H) H))
    refine ⟨fun hc ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ congrArg (·.hom x) hz⟩
    have hmem : rayClassQuotient 𝔪 c.toMul ∈ rayClassSubgroupS F H S T :=
      (QuotientGroup.eq_one_iff _).mp (congrArg Additive.toMul hc)
    let K : Subgroup (RayClassGroup 𝔪) := Subgroup.map
      ((rayClassQuotient 𝔪).comp (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 H) H)))
      (smoothIdelesSubgroup F H S T)
    have hsub : rayClassSubgroupS F H S T ≤ K := by
      rw [rayClassSubgroupS, Subgroup.closure_le]; rintro _ ⟨w, hw, ⟨v, hvS, hlo⟩, rfl⟩
      have hw_sup : w ∉ 𝔪.support := fun h ↦
        (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp hw)).2 w h dvd_rfl
      obtain ⟨π, hπ⟩ := exists_isUniformizer (w.adicCompletion H)
      let y : IdeleGroup (𝓞 H) H := IdeleGroup.ofAdicCompletion (𝓞 H) H w π
      refine ⟨y, ⟨mem_sIdeles_iff.2 fun w' hw' ↦ by
        have hne : w' ≠ w := fun h ↦ hw' (h ▸ Finset.mem_coe.mpr
          ((HeightOneSpectrum.ext hlo.over.symm : HeightOneSpectrum.under (𝓞 F) w = v) ▸ hvS))
        simp [y, HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne _ hne],
        mem_ideleCongrOneSubgroup_iff.2 ⟨fun w' hw' ↦ by
          have hne : w' ≠ w := fun h ↦ hw_sup ((Modulus.mem_support_iff 𝔪 w).mpr (h ▸ hw'))
          simp [y, HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne _ hne],
          fun _ hu ↦ absurd hu (by simp [smoothingModulusT])⟩⟩, ?_⟩
      rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, ← IdeleClassGroup.ofAdicCompletion_apply, idealClass_apply]
      exact rayClassQuotient_ofAdicCompletion_of_isUniformizer (𝔪 := 𝔪) hπ
        (NumberFieldArithmetic.integralIdealsAwayHom H 𝔪.support ⟨w.asIdeal, hw⟩)
        (NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪.support ⟨w.asIdeal, hw⟩)
    obtain ⟨y, ⟨hy₁, hy₂⟩, hyc⟩ := hsub hmem
    have hker : c.toMul * (y : IdeleClassGroup (𝓞 H) H)⁻¹ ∈ (rayClassQuotient 𝔪).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, ← QuotientGroup.mk'_apply (IdeleGroup.principalSubgroup (𝓞 H) H) y,
        ← MonoidHom.comp_apply (rayClassQuotient 𝔪), hyc, mul_inv_cancel]
    rw [ker_rayClassQuotient] at hker; obtain ⟨z, hz_mem, hzc⟩ := mem_raySubgroup_iff.mp hker
    refine ⟨(Additive.ofMul ⟨z * y, ⟨(sIdeles (K := F) H (S : Set _)).mul_mem
      (mem_sIdeles_iff.2 fun w _ ↦ ideleCongruenceSubgroup.valued_ideleFiniteCoord_eq_one hz_mem w) hy₁,
      (ideleCongrOneSubgroup 𝔪).mul_mem (ideleCongruenceSubgroup_le_ideleCongrOneSubgroup 𝔪 hz_mem) hy₂⟩⟩ :
      smoothIdelesRepAux F H S T), ?_⟩
    dsimp only; erw [dyr_smoothIdelesToIdeleClassAux_hom_apply]
    exact congrArg Additive.ofMul (by
      change ((z * y : IdeleGroup (𝓞 H) H) : IdeleClassGroup (𝓞 H) H) = c.toMul
      rw [QuotientGroup.mk_mul, ← QuotientGroup.mk'_apply, hzc, inv_mul_cancel_right])

variable {F H}

lemma dyr_rep_sq_apply {G : Type} [Group G] {A B C D : Rep ℤ G} {f₁ : A ⟶ B} {g₁ : B ⟶ D}
    {f₂ : A ⟶ C} {g₂ : C ⟶ D} (heq : f₁ ≫ g₁ = f₂ ≫ g₂) (x : A.V) :
    g₁.hom (f₁.hom x) = g₂.hom (f₂.hom x) := congrArg (·.hom x) heq

lemma dyr_rep_comp_zero {G : Type} [Group G] {A B C : Rep ℤ G} {f : A ⟶ B} {g : B ⟶ C}
    (heq : f ≫ g = 0) (x : A.V) : g.hom (f.hom x) = 0 := congrArg (·.hom x) heq

lemma dyr_rep_ker_mem {G : Type} [Group G] {A B : Rep ℤ G} (f : A ⟶ B) {a : A.V}
    (ha : f.hom a = 0) : ∃ k : (kernel f).V, (kernel.ι f).hom k = a :=
  ((Rep.exact_iff_function_exact _).1 (ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk (kernel.ι f) f (kernel.condition f)) (kernelIsKernel f)) a).1 ha

lemma dyr_shortExact_cokernel_comp {G : Type} [Group G] {V K B Cl Y : Rep ℤ G}
    (p : V ⟶ K) (i : K ⟶ B) (q : K ⟶ Cl) (r : B ⟶ Y) (hpq : p ≫ q = 0) (hir : i ≫ r = 0)
    (hK : (ShortComplex.mk p q hpq).Exact) (hq : Epi q) (hB : (ShortComplex.mk i r hir).Exact)
    (hi : Mono i) (hr : Epi r) :
    let clToN := hK.desc (i ≫ cokernel.π (p ≫ i)) (by rw [← Category.assoc, cokernel.condition])
    let nToY := cokernel.desc (p ≫ i) r (by rw [Category.assoc, hir, comp_zero])
    ∃ z : clToN ≫ nToY = 0, (ShortComplex.mk clToN nToY z).ShortExact := by
  intro clToN nToY
  have hz : clToN ≫ nToY = 0 := by
    rw [← cancel_epi q, ← Category.assoc, hK.g_desc, Category.assoc, cokernel.π_desc, hir, comp_zero]
  have hq_comp : q ≫ clToN = i ≫ cokernel.π (p ≫ i) := hK.g_desc _ _
  refine ⟨hz, ShortComplex.ShortExact.mk' ?_ ?_ (epi_of_epi_fac (cokernel.π_desc (p ≫ i) r _))⟩
  · rw [Rep.exact_iff_function_exact]; intro y'
    refine ⟨fun hy' ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ congrArg (·.hom c) hz⟩
    obtain ⟨b, hb⟩ := (Rep.epi_iff_surjective (cokernel.π (p ≫ i))).1 inferInstance y'
    have hπ : nToY.hom ((cokernel.π (p ≫ i)).hom b) = r.hom b :=
      congrArg (·.hom b) (cokernel.π_desc (p ≫ i) r (by rw [Category.assoc, hir, comp_zero]))
    obtain ⟨k, hk⟩ := ((Rep.exact_iff_function_exact _).1 hB b).1 (by rw [← hπ, hb, hy'])
    dsimp only at hk ⊢; exact ⟨q.hom k, by rw [dyr_rep_sq_apply hq_comp k, hk, hb]⟩
  · refine (Rep.mono_iff_injective clToN).2 fun c₁ c₂ hc ↦ ?_; dsimp only at *
    rw [← sub_eq_zero, ← map_sub] at hc; rw [← sub_eq_zero]
    obtain ⟨k, hk⟩ := (Rep.epi_iff_surjective q).1 hq (c₁ - c₂); rw [← hk] at hc ⊢
    have hCok := ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk (p ≫ i) (cokernel.π (p ≫ i)) (cokernel.condition _)) (cokernelIsCokernel (p ≫ i))
    obtain ⟨v, hv⟩ := ((Rep.exact_iff_function_exact _).1 hCok _).1
      (show (cokernel.π (p ≫ i)).hom (i.hom k) = 0 by rw [← dyr_rep_sq_apply hq_comp k, hc])
    rw [← (Rep.mono_iff_injective i).1 hi hv]; exact dyr_rep_comp_zero hpq v

lemma dyr_module_int_smul_eq {V : Type*} [AddCommGroup V] (m : Module ℤ V) (n : ℤ) (x : V) :
    @HSMul.hSMul ℤ V V (@instHSMul ℤ V
      (@DistribMulAction.toDistribSMul ℤ V _ _ (@Module.toDistribMulAction ℤ V _ _ m)).toSMul)
      n x = ZSMul.zsmul n x := by
  have : m = AddCommGroup.toIntModule V := Subsingleton.elim _ _; subst this; simp only [← zsmul_eq_smul]

lemma dyr_rep_finite_of_fg {G : Type} [Group G] (B : Rep ℤ G) [h : AddGroup.FG B.V] :
    Module.Finite ℤ B.V := by
  convert (@Module.Finite.iff_addGroup_fg B.V _).mpr h; exact Subsingleton.elim _ _

lemma dyr_addGroup_fg_of_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Injective f) [AddGroup.FG B] : AddGroup.FG A :=
  have : Module.Finite ℤ B := Module.Finite.iff_addGroup_fg.mpr ‹_›
  Module.Finite.iff_addGroup_fg.mp (Module.Finite.of_injective f.toIntLinearMap hf)

lemma dyr_moduleFinite_middle_of_exact {G : Type} [Group G] {A B C : Rep ℤ G}
    (f : A ⟶ B) (g : B ⟶ C) (z : f ≫ g = 0) (hex : (ShortComplex.mk f g z).Exact)
    [Module.Finite ℤ A.V] [Module.Finite ℤ C.V] : Module.Finite ℤ B.V := by
  have hker : (⊤ : Submodule ℤ B.V) ⊓ LinearMap.ker g.hom.toLinearMap =
      (⊤ : Submodule ℤ A.V).map f.hom.toLinearMap := by
    ext x; have h1 := (Rep.exact_iff_function_exact _).1 hex x
    exact ⟨fun ⟨_, hx⟩ ↦ let ⟨y, hy⟩ := h1.mp hx; ⟨y, trivial, hy⟩,
      fun ⟨y, _, hy⟩ ↦ ⟨trivial, h1.mpr ⟨y, hy⟩⟩⟩
  exact ⟨Submodule.fg_of_fg_map_of_fg_inf_ker g.hom.toLinearMap (IsNoetherian.noetherian _)
    (by rw [hker]; exact (Module.Finite.fg_top (R := ℤ)).map f.hom.toLinearMap)⟩

end Helpers

end Lib.BrumerStark.DyadicRW
