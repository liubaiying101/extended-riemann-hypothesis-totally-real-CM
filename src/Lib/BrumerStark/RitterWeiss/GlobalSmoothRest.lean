module

public import Lib.BrumerStark.RitterWeiss.GlobalSmoothCoords
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteSIdeles
public import TauCeti.RepresentationTheory.Pi.Basic
import Mathlib.Tactic.Lemma

/-!
# Outside-`S'` Semilocal Unit Product Maps for `(S, T)`-Smoothed Ideles

Helper module for `Lib.BrumerStark.RitterWeiss.GlobalDiagram` defining the projection
`smoothSIdelesToRest` and section `restToSmoothSIdeles` between `smoothIdelesRepAux F H S T`
and the product of semilocal unit filtrations away from `S'`, plus Galois coordinate congruence
lemmas.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AdeleGaloisAction Pointwise AdicCompletionExtension TensorProduct

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.RitterWeiss

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

def expOf (T : Finset (HeightOneSpectrum (𝓞 F)))
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  (smoothingModulusT F H T).exponent (wFin v).1

open Classical in
lemma smoothingModulusT_exponent_eq (T : Finset (HeightOneSpectrum (𝓞 F)))
    {v : HeightOneSpectrum (𝓞 F)} (w₁ w₂ : HeightOneSpectrum (𝓞 H))
    (hw₁ : w₁.asIdeal.LiesOver v.asIdeal) (hw₂ : w₂.asIdeal.LiesOver v.asIdeal) :
    (smoothingModulusT F H T).exponent w₁ = (smoothingModulusT F H T).exponent w₂ := by
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w₂.asIdeal w₁.asIdeal (GalG F H)
  let eO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hpow (n : ℕ) : w₂.asIdeal ^ n ∣ (smoothingModulusT F H T).finitePart ↔
      w₁.asIdeal ^ n ∣ (smoothingModulusT F H T).finitePart := by
    simp only [Ideal.dvd_iff_le]
    have hmap : Ideal.map eO.toRingHom (w₂.asIdeal ^ n) = w₁.asIdeal ^ n := by
      rw [Ideal.map_pow, ← hσ]; rfl
    constructor
    · intro h
      rw [← hmap, ← map_ringOfIntegers_smoothingModulusT T σ]
      exact Ideal.map_mono h
    · intro h
      rw [← hmap, ← map_ringOfIntegers_smoothingModulusT T σ] at h
      intro x hx
      obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective).1
        (h (Ideal.mem_map_of_mem eO.toRingHom hx))
      exact eO.injective hyx ▸ hy
  apply le_antisymm
  · exact ((smoothingModulusT F H T).pow_dvd_finitePart_iff_le_exponent w₂).mp
      ((hpow _).mpr (((smoothingModulusT F H T).pow_dvd_finitePart_iff_le_exponent w₁).mpr le_rfl))
  · exact ((smoothingModulusT F H T).pow_dvd_finitePart_iff_le_exponent w₁).mp
      ((hpow _).mp (((smoothingModulusT F H T).pow_dvd_finitePart_iff_le_exponent w₂).mpr le_rfl))

def smoothSIdelesToRest (S T S' : Finset (HeightOneSpectrum (𝓞 F)))
    (hSS' : S ⊆ S')
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    smoothIdelesRepAux F H S T ⟶
      Rep.pi (fun v : { v : HeightOneSpectrum (𝓞 F) // v ∉ S' } ↦
        semilocalUnitFiltrationRep F H v.1 (expOf F H T wFin v.1)) :=
  Rep.piLift fun v ↦
    have hmem (x : (smoothIdelesRepAux F H S T).V) :
        Additive.toMul (α := (v.1.adicCompletion F ⊗[F] H)ˣ)
          ((idelesToFinSemilocal F H v.1).hom ((smoothSIdelesToIdelesAux F H S T).hom x)) ∈
          semilocalUnitFiltration F H v.1 (expOf F H T wFin v.1) := by
      simp only [semilocalUnitFiltration, Subgroup.mem_iInf, Subgroup.mem_comap]
      intro w
      rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff, Units.coe_map,
        MonoidHom.coe_comp, Function.comp_apply, Pi.evalMonoidHom_apply, MonoidHom.coe_ofClass]
      change Valued.v (v.1.adicCompletionSemilocalEquiv F (𝓞 H) H
          (TauCeti.finiteIdeleSemilocalHom H v.1 (IdeleGroup.toFiniteIdele (𝓞 H) H x.toMul.1)) w) = 1 ∧
        Valued.v (v.1.adicCompletionSemilocalEquiv F (𝓞 H) H
          (TauCeti.finiteIdeleSemilocalHom H v.1 (IdeleGroup.toFiniteIdele (𝓞 H) H x.toMul.1)) w - 1) ≤
            WithZero.exp (-(expOf F H T wFin v.1 : ℤ))
      rw [TauCeti.semilocalEquiv_finiteIdeleSemilocalHom, IdeleGroup.coe_toFiniteIdele,
        ← HeightOneSpectrum.coe_ideleFiniteCoord]
      have hu := ideleFiniteCoord_of_mem_smoothSIdeles F H (fun hvS ↦ v.2 (hSS' hvS)) w.2 x.toMul.2
      rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff] at hu
      refine ⟨hu.1, ?_⟩
      dsimp only [expOf]
      rw [← smoothingModulusT_exponent_eq F H T w.1 (wFin v.1).1 w.2 (wFin v.1).2]
      by_cases hvT : v.1 ∈ T
      · have hdvd : w.1.asIdeal ∣ (smoothingModulusT F H T).finitePart := by
          rw [Ideal.dvd_iff_le]
          change ∏ t ∈ T, rayIdeal F H t ≤ w.1.asIdeal
          exact (Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun t ↦ rayIdeal F H t) hvT)).trans
            (Ideal.map_le_iff_le_comap.2 (le_of_eq w.2.1))
        exact (GlobalNumberFields.mem_ideleCongrOneSubgroup_iff.1 x.toMul.2.2).1 w.1 hdvd
      · have hndvd : ¬ w.1.asIdeal ∣ (smoothingModulusT F H T).finitePart :=
          not_dvd_smoothingModulusT_of_notMem F H hvT w.2
        have hexp : (smoothingModulusT F H T).exponent w.1 = 0 := by
          by_contra hne
          exact hndvd ((Modulus.mem_support_iff (smoothingModulusT F H T) w.1).mp
            ((Modulus.mem_support_iff_exponent_ne_zero (smoothingModulusT F H T) w.1).mpr hne))
        rw [hexp, Nat.cast_zero, neg_zero, WithZero.exp_zero]
        exact (Valuation.map_sub _ _ _).trans (max_le hu.1.le (Valuation.map_one _).le)
    Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      ((AddMonoidHom.mk'
        (fun x ↦ Additive.ofMul ⟨Additive.toMul (α := (v.1.adicCompletion F ⊗[F] H)ˣ)
            ((idelesToFinSemilocal F H v.1).hom ((smoothSIdelesToIdelesAux F H S T).hom x)), hmem x⟩)
        fun x y ↦ Additive.toMul.injective <| Subtype.ext <| by
          change Additive.toMul (α := (v.1.adicCompletion F ⊗[F] H)ˣ)
              ((idelesToFinSemilocal F H v.1).hom ((smoothSIdelesToIdelesAux F H S T).hom (x + y))) =
            Additive.toMul (α := (v.1.adicCompletion F ⊗[F] H)ˣ)
              ((idelesToFinSemilocal F H v.1).hom ((smoothSIdelesToIdelesAux F H S T).hom x)) *
            Additive.toMul (α := (v.1.adicCompletion F ⊗[F] H)ˣ)
              ((idelesToFinSemilocal F H v.1).hom ((smoothSIdelesToIdelesAux F H S T).hom y))
          exact congrArg (Additive.toMul (α := (v.1.adicCompletion F ⊗[F] H)ˣ))
            (map_add ((smoothSIdelesToIdelesAux F H S T ≫ idelesToFinSemilocal F H v.1).hom) x y)
        ).toIntLinearMap)
      fun σ x ↦ Additive.toMul.injective <| Subtype.ext <| by
        exact congrArg (Additive.toMul (α := (v.1.adicCompletion F ⊗[F] H)ˣ))
          (Rep.hom_comm_apply (smoothSIdelesToIdelesAux F H S T ≫ idelesToFinSemilocal F H v.1) σ x)

open Classical in
def restToSmoothSIdeles (S T S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    Rep.pi (fun v : { v : HeightOneSpectrum (𝓞 F) // v ∉ S' } ↦
        semilocalUnitFiltrationRep F H v.1 (expOf F H T wFin v.1)) ⟶
      smoothIdelesRepAux F H S T := by
  let comp (z : ∀ v : { v : HeightOneSpectrum (𝓞 F) // v ∉ S' },
      semilocalUnitFiltrationRep F H v.1 (expOf F H T wFin v.1))
      (v : HeightOneSpectrum (𝓞 F)) : (v.adicCompletion F ⊗[F] H)ˣ :=
    if hv : v ∈ S' then 1
    else (Additive.toMul (α := semilocalUnitFiltration F H v (expOf F H T wFin v)) (z ⟨v, hv⟩)).1
  have hint (z : ∀ v : { v : HeightOneSpectrum (𝓞 F) // v ∉ S' },
      semilocalUnitFiltrationRep F H v.1 (expOf F H T wFin v.1))
      (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S') :
      comp z v ∈ TauCeti.semilocalIntegralUnits H v := by
    simp only [comp, hv, dite_false, TauCeti.mem_semilocalIntegralUnits_iff]
    intro w
    have hw := Subgroup.mem_iInf.1 (Additive.toMul (z ⟨v, hv⟩)).2 w
    rw [Subgroup.mem_comap, HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff] at hw
    exact hw.1
  let finIdele (z) := TauCeti.finiteIdeleOfSemilocalUnits (comp z) (S'.eventually_cofinite_notMem.mono (hint z))
  let ideleOf (z) : IdeleGroup (𝓞 H) H := Units.mk
    (1, (finIdele z : FiniteAdeleRing (𝓞 H) H))
    (1, (((finIdele z)⁻¹ : (FiniteAdeleRing (𝓞 H) H)ˣ) : FiniteAdeleRing (𝓞 H) H))
    (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simp))
  have hmem (z) : ideleOf z ∈ smoothIdelesSubgroup F H S T := by
    have htofin : IdeleGroup.toFiniteIdele (𝓞 H) H (ideleOf z) = finIdele z :=
      Units.ext ((IdeleGroup.coe_toFiniteIdele (𝓞 H) H (ideleOf z)).trans rfl)
    have hs : ideleOf z ∈ GlobalNumberFields.sIdeles H (S : Set (HeightOneSpectrum (𝓞 F))) := by
      rw [← TauCeti.toFiniteIdele_mem_finiteSIdeles_iff, htofin, TauCeti.mem_finiteSIdeles_iff]
      intro v hvS
      by_cases hvS' : v ∈ S'
      · rw [TauCeti.finiteIdeleSemilocalHom_finiteIdeleOfSemilocalUnits]
        simp [comp, hvS']
      · rw [TauCeti.finiteIdeleSemilocalHom_finiteIdeleOfSemilocalUnits]
        exact hint z v hvS'
    refine Subgroup.mem_inf.2 ⟨hs, GlobalNumberFields.mem_ideleCongrOneSubgroup_iff.2 ⟨fun w hdvd ↦ ?_,
      fun w hw ↦ by simp [smoothingModulusT] at hw⟩⟩
    let v := w.under (𝓞 F)
    have hwv : w.asIdeal.LiesOver v.asIdeal := inferInstance
    have hcoord : (w.ideleFiniteCoord (ideleOf z) : w.adicCompletion H) =
        v.adicCompletionSemilocalEquiv F (𝓞 H) H (comp z v) ⟨w, hwv⟩ := by
      rw [HeightOneSpectrum.coe_ideleFiniteCoord, ← IdeleGroup.coe_toFiniteIdele, htofin]
      exact TauCeti.coe_finiteIdeleOfSemilocalUnits_apply (comp z) _ w
    rw [hcoord]
    by_cases hvS' : v ∈ S'
    · simp [comp, hvS']
    · simp only [comp, hvS', dite_false]
      have hwmem := Subgroup.mem_iInf.1 (Additive.toMul (α := semilocalUnitFiltration F H v (expOf F H T wFin v))
        (z ⟨v, hvS'⟩)).2 ⟨w, hwv⟩
      erw [Subgroup.mem_comap, HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff] at hwmem
      rw [smoothingModulusT_exponent_eq F H T w (wFin v).1 hwv (wFin v).2]
      exact hwmem.2
  refine Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((AddMonoidHom.mk' (fun z ↦ Additive.ofMul ⟨ideleOf z, hmem z⟩) fun z₁ z₂ ↦
      Additive.toMul.injective <| Subtype.ext <| Units.ext <| by
        refine Prod.ext (by simp [ideleOf]) ?_
        have hfin : finIdele (z₁ + z₂) = finIdele z₁ * finIdele z₂ := by
          refine TauCeti.eq_of_forall_finiteIdeleSemilocalHom_eq (K := F) fun v ↦ ?_
          rw [map_mul, TauCeti.finiteIdeleSemilocalHom_finiteIdeleOfSemilocalUnits,
            TauCeti.finiteIdeleSemilocalHom_finiteIdeleOfSemilocalUnits,
            TauCeti.finiteIdeleSemilocalHom_finiteIdeleOfSemilocalUnits]
          by_cases hv : v ∈ S'
          · simp [comp, hv]
          · simp [comp, hv]; rfl
        exact congrArg Units.val hfin).toIntLinearMap)
    fun σ z ↦ Additive.toMul.injective <| Subtype.ext <| Units.ext <| by
      refine Prod.ext ?_ ?_
      · change (ideleOf (Representation.pi _ σ z) : AdeleRing (𝓞 H) H).1 =
          (↑(σ • ideleOf z : IdeleGroup (𝓞 H) H) : AdeleRing (𝓞 H) H).1
        rw [GlobalNumberFields.coe_idele_smul, GlobalNumberFields.adeleGaloisAction_apply,
          GlobalNumberFields.adeleEquiv_fst]
        change 1 = GlobalNumberFields.infiniteAdeleEquiv H H σ.toRingEquiv 1
        rw [map_one]
      · change (ideleOf (Representation.pi _ σ z) : AdeleRing (𝓞 H) H).2 =
          (↑(σ • ideleOf z : IdeleGroup (𝓞 H) H) : AdeleRing (𝓞 H) H).2
        rw [GlobalNumberFields.coe_idele_smul, GlobalNumberFields.adeleGaloisAction_snd]
        change (finIdele (Representation.pi _ σ z) : FiniteAdeleRing (𝓞 H) H) =
          ((Units.map (GlobalNumberFields.finiteAdeleGaloisAction F H σ : _ →* _) (finIdele z) :
            (FiniteAdeleRing (𝓞 H) H)ˣ) : FiniteAdeleRing (𝓞 H) H)
        refine congrArg Units.val (TauCeti.eq_of_forall_finiteIdeleSemilocalHom_eq (K := F) fun v ↦ ?_)
        rw [TauCeti.finiteIdeleSemilocalHom_finiteIdeleOfSemilocalUnits,
          TauCeti.finiteIdeleSemilocalHom_map_finiteAdeleGaloisAction,
          TauCeti.finiteIdeleSemilocalHom_finiteIdeleOfSemilocalUnits]
        by_cases hv : v ∈ S'
        · simp [comp, hv]
        · simp [comp, hv]; rfl

omit [IsGalois F H] in
lemma ideleInfiniteCoord_smul_eq_of_eq (w : InfinitePlace H) (g : GalG F H)
    {y₁ y₂ : IdeleGroup (𝓞 H) H}
    (h : (g • w).ideleInfiniteCoord y₁ = (g • w).ideleInfiniteCoord y₂) :
    w.ideleInfiniteCoord (g⁻¹ • y₁) = w.ideleInfiniteCoord (g⁻¹ • y₂) := by
  let v := w.comap (algebraMap F H)
  have hwv : w.LiesOver v := ⟨rfl⟩
  have hgwv : (g • w).LiesOver v := ⟨AbsoluteValue.ext fun x ↦ by
    change (g • w) (algebraMap F H x) = v x
    rw [InfinitePlace.smul_apply, AlgEquiv.commutes]; rfl⟩
  have hcoord (y : IdeleGroup (𝓞 H) H) :
      (w.ideleInfiniteCoord (g⁻¹ • y) : w.Completion) =
        GlobalNumberFields.infiniteSemilocalEquiv H v
          (Algebra.TensorProduct.baseChangeAutHom v.Completion H g⁻¹
            (GlobalNumberFields.infiniteAdeleSemilocalHom H v (y : AdeleRing (𝓞 H) H).1))
          ⟨w, hwv⟩ := by
    have hc := Rep.hom_comm_apply (idelesToInfSemilocal F H v) g⁻¹ (Additive.ofMul y)
    have h1 : (w.ideleInfiniteCoord (g⁻¹ • y) : w.Completion) =
        GlobalNumberFields.infiniteSemilocalEquiv H v
          ((Additive.toMul (α := (v.Completion ⊗[F] H)ˣ) ((idelesToInfSemilocal F H v).hom
            (Additive.ofMul (g⁻¹ • y))) : (v.Completion ⊗[F] H)ˣ) : v.Completion ⊗[F] H) ⟨w, hwv⟩ := by
      erw [coe_idelesToInfSemilocal_hom_apply]
      rw [GlobalNumberFields.infiniteSemilocalEquiv_infiniteAdeleSemilocalHom]
      exact InfinitePlace.coe_ideleInfiniteCoord w _
    rw [h1]; change GlobalNumberFields.infiniteSemilocalEquiv H v _ ⟨w, hwv⟩ = _
    erw [hc]
    exact congrArg (fun a ↦ GlobalNumberFields.infiniteSemilocalEquiv H v
      (Algebra.TensorProduct.baseChangeAutHom v.Completion H g⁻¹ a) ⟨w, hwv⟩)
      (coe_idelesToInfSemilocal_hom_apply F H v (Additive.ofMul y))
  apply Units.ext
  rw [hcoord y₁, hcoord y₂,
    GlobalNumberFields.infiniteSemilocalEquiv_baseChangeAutHom (w := ⟨g • w, hgwv⟩)
      (w' := ⟨w, hwv⟩) g⁻¹ (inv_smul_smul g w).symm,
    GlobalNumberFields.infiniteSemilocalEquiv_baseChangeAutHom (w := ⟨g • w, hgwv⟩)
      (w' := ⟨w, hwv⟩) g⁻¹ (inv_smul_smul g w).symm,
    GlobalNumberFields.infiniteSemilocalEquiv_infiniteAdeleSemilocalHom,
    GlobalNumberFields.infiniteSemilocalEquiv_infiniteAdeleSemilocalHom]
  dsimp only; rw [← InfinitePlace.coe_ideleInfiniteCoord, ← InfinitePlace.coe_ideleInfiniteCoord, h]

omit [NumberField F] [IsGalois F H] in
lemma ideleFiniteCoord_smul_eq_of_eq (w w₀ : HeightOneSpectrum (𝓞 H)) (g : GalG F H)
    (hg : w.asIdeal = g⁻¹ • w₀.asIdeal) {y₁ y₂ : IdeleGroup (𝓞 H) H}
    (h : w₀.ideleFiniteCoord y₁ = w₀.ideleFiniteCoord y₂) :
    w.ideleFiniteCoord (g⁻¹ • y₁) = w.ideleFiniteCoord (g⁻¹ • y₂) := by
  have hval : ∀ z : H, w.valuation H (g⁻¹.toRingEquiv z) = w₀.valuation H z :=
    HeightOneSpectrum.valuation_apply_eq_of_asIdeal_eq_smul g⁻¹ hg
  apply Units.ext
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, HeightOneSpectrum.coe_ideleFiniteCoord,
    GlobalNumberFields.coe_idele_smul, GlobalNumberFields.coe_idele_smul,
    GlobalNumberFields.adeleGaloisAction_snd, GlobalNumberFields.adeleGaloisAction_snd,
    GlobalNumberFields.finiteAdeleGaloisAction_apply, GlobalNumberFields.finiteAdeleGaloisAction_apply,
    GlobalNumberFields.finiteAdeleEquiv_apply_eq_adicCompletionCongr g⁻¹.toRingEquiv hval,
    GlobalNumberFields.finiteAdeleEquiv_apply_eq_adicCompletionCongr g⁻¹.toRingEquiv hval,
    ← HeightOneSpectrum.coe_ideleFiniteCoord, ← HeightOneSpectrum.coe_ideleFiniteCoord, h]

end Lib.BrumerStark.RitterWeiss
