module

public import Lib.BrumerStark.RitterWeiss.GlobalSmoothSplit
public import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma

/-!
# Direct-Sum Decomposition of `(S₀, T)`-Smoothed Ideles (Part 2)

Completes the isomorphism
`smoothIdelesDecompIso : smoothIdelesRepAux F H S₀ T ≅ smoothJ0 ⊞ smoothJRest`
by proving the right-inverse identity on the four biproduct blocks.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AdeleGaloisAction Pointwise AdicCompletionExtension TensorProduct

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.RitterWeiss

attribute [local instance] instMulDistribMulActionSmoothIdelesAux

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

omit [IsGalois F H] in
open Classical in
lemma smoothToLoc_inr_eq_zero (S₀ T S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (v : S') (x : (smoothIdelesRepAux F H S₀ T).V)
    (hz : (wFin v.1).1.ideleFiniteCoord (smoothVal F H S₀ T x) = 1) :
    (smoothToLoc F H S₀ T S' wInf wFin (.inr v)).hom x = 0 := by
  have := (wFin v.1).2
  by_cases hv : v.1 ∈ S₀
  · let e : smoothJLoc F H S₀ S' wInf wFin (.inr v) ⟶
        decompositionUnitsRep (K := F) (L := H) v.1 (wFin v.1).1 :=
      eqToHom (by simp [smoothJLoc, hv])
    have hcomp : smoothToLoc F H S₀ T S' wInf wFin (.inr v) ≫ e =
        smoothToFinUnits F H S₀ T v.1 (wFin v.1).1 := by
      simp only [e, smoothToLoc, hv, ↓reduceDIte, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    refine (Rep.mono_iff_injective e).1 inferInstance
      ((Additive.toMul (α := ((wFin v.1).1.adicCompletion H)ˣ)).injective ?_)
    rw [← rep_hom_comp_apply, hcomp, map_zero]
    exact (smoothToFinUnits_apply_toMul F H S₀ T v.1 (wFin v.1).1 x).trans hz
  · let e : smoothJLoc F H S₀ S' wInf wFin (.inr v) ⟶
        decompositionIntegralUnitsRep (K := F) (L := H) v.1 (wFin v.1).1 :=
      eqToHom (by simp [smoothJLoc, hv])
    have hcomp : smoothToLoc F H S₀ T S' wInf wFin (.inr v) ≫ e =
        smoothToFinIntegral F H S₀ T hv (wFin v.1).1 := by
      simp only [e, smoothToLoc, hv, ↓reduceDIte, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    refine (Rep.mono_iff_injective e).1 inferInstance
      ((Additive.toMul (α := TauCeti.unitFiltration ((wFin v.1).1.adicCompletion H) 0)).injective (Subtype.ext ?_))
    rw [← rep_hom_comp_apply, hcomp, map_zero]
    exact (smoothToFinUnits_apply_toMul F H S₀ T v.1 (wFin v.1).1 x).trans hz

open Classical in
lemma smoothToLoc_smoothLocToSmooth_inr (S₀ T S' : Finset (HeightOneSpectrum (𝓞 F)))
    (hS'T : Disjoint S' T) (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (v : S') (m : (smoothJLoc F H S₀ S' wInf wFin (.inr v)).V) :
    (smoothToLoc F H S₀ T S' wInf wFin (.inr v)).hom
      ((smoothLocToSmooth F H S₀ T S' hS'T wInf wFin (.inr v)).hom m) = m := by
  have := (wFin v.1).2
  by_cases hv : v.1 ∈ S₀
  · let e : smoothJLoc F H S₀ S' wInf wFin (.inr v) ⟶
        decompositionUnitsRep (K := F) (L := H) v.1 (wFin v.1).1 :=
      eqToHom (by simp [smoothJLoc, hv])
    have hcomp : smoothLocToSmooth F H S₀ T S' hS'T wInf wFin (.inr v) ≫
        smoothToLoc F H S₀ T S' wInf wFin (.inr v) ≫ e =
        e ≫ finLocalToSmooth F H S₀ T hv (Finset.disjoint_left.1 hS'T v.2) (wFin v.1).1 ≫
        smoothToFinUnits F H S₀ T v.1 (wFin v.1).1 := by
      simp only [e, smoothLocToSmooth, smoothToLoc, hv, ↓reduceDIte, Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id]
    refine (Rep.mono_iff_injective e).1 inferInstance
      ((Additive.toMul (α := ((wFin v.1).1.adicCompletion H)ˣ)).injective ?_)
    rw [← rep_hom_comp_apply, ← rep_hom_comp_apply, hcomp, rep_hom_comp_apply, rep_hom_comp_apply]
    exact (smoothToFinUnits_apply_toMul F H S₀ T v.1 (wFin v.1).1
      ((finLocalToSmooth F H S₀ T hv (Finset.disjoint_left.1 hS'T v.2) (wFin v.1).1).hom (e.hom m))).trans
        (HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self (wFin v.1).1 _)
  · let e : smoothJLoc F H S₀ S' wInf wFin (.inr v) ⟶
        decompositionIntegralUnitsRep (K := F) (L := H) v.1 (wFin v.1).1 :=
      eqToHom (by simp [smoothJLoc, hv])
    have hcomp : smoothLocToSmooth F H S₀ T S' hS'T wInf wFin (.inr v) ≫
        smoothToLoc F H S₀ T S' wInf wFin (.inr v) ≫ e =
        e ≫ finIntegralToSmooth F H S₀ T (Finset.disjoint_left.1 hS'T v.2) (wFin v.1).1 ≫
        smoothToFinIntegral F H S₀ T hv (wFin v.1).1 := by
      simp only [e, smoothLocToSmooth, smoothToLoc, hv, ↓reduceDIte, Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id]
    refine (Rep.mono_iff_injective e).1 inferInstance
      ((Additive.toMul (α := TauCeti.unitFiltration ((wFin v.1).1.adicCompletion H) 0)).injective (Subtype.ext ?_))
    rw [← rep_hom_comp_apply, ← rep_hom_comp_apply, hcomp, rep_hom_comp_apply, rep_hom_comp_apply]
    exact (smoothToFinUnits_apply_toMul F H S₀ T v.1 (wFin v.1).1
      ((finIntegralToSmooth F H S₀ T (Finset.disjoint_left.1 hS'T v.2) (wFin v.1).1).hom (e.hom m))).trans
        (HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self (wFin v.1).1 _)

open Classical in
/-- Direct-sum decomposition `J_{S₀, T} ≅ (∏_{v ∈ S_∞ ∪ S'} Coind J_v) ⊞ (∏_{v ∉ S'} U_v^{e_v})`. -/
def smoothIdelesDecompIso (S₀ T S' : Finset (HeightOneSpectrum (𝓞 F)))
    (hS₀S' : S₀ ⊆ S') (hS'T : Disjoint S' T)
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    smoothIdelesRepAux F H S₀ T ≅
      smoothJ0 F H S₀ S' wInf wFin ⊞ smoothJRest F H T S' wFin := by
  let fwd0 := smoothFwdJ0 F H S₀ T S' wInf wFin
  let fwdR := smoothSIdelesToRest F H S₀ T S' hS₀S' wFin
  let inv0 := smoothInvJ0 F H S₀ T S' hS'T wInf wFin
  let invR := restToSmoothSIdeles F H S₀ T S' wFin
  refine ⟨biprod.lift fwd0 fwdR, biprod.desc inv0 invR,
    smoothIdelesDecomp_hom_inv F H S₀ T S' hS₀S' hS'T wInf wFin, ?_⟩
  refine biprod.hom_ext' _ _ (biprod.hom_ext _ _ ?_ ?_) (biprod.hom_ext _ _ ?_ ?_)
  · simp only [Category.assoc, Category.id_comp, biprod.inl_desc_assoc, biprod.lift_fst, biprod.inl_fst]
    refine Rep.hom_ext <| DFunLike.ext _ _ fun y ↦ funext fun j ↦ Subtype.ext <| funext fun g ↦ ?_
    change ((inv0 ≫ fwd0).hom y j).1 g = (y j).1 g
    have h1 : ((inv0 ≫ fwd0).hom y j).1 g =
        (smoothToLoc F H S₀ T S' wInf wFin j).hom (inv0.hom ((smoothJ0 F H S₀ S' wInf wFin).ρ g y)) := by
      dsimp only [fwd0, smoothFwdJ0]
      rw [rep_hom_comp_apply, Rep.piLift_hom_apply]
      change (smoothToLoc F H S₀ T S' wInf wFin j).hom ((smoothIdelesRepAux F H S₀ T).ρ g (inv0.hom y)) = _
      rw [← Rep.hom_comm_apply inv0 g y]
    rw [h1, smoothInvJ0_hom_apply, map_sum, Finset.sum_eq_single j]
    · change (smoothToLoc F H S₀ T S' wInf wFin j).hom (∑ q, coindCounitTerm F H _ _ q) = (y j).1 g
      rw [map_sum, Finset.sum_eq_single (⟦1⟧ : Quotient (QuotientGroup.rightRel (placeDecomp F H S' wInf wFin j)))]
      · change (smoothToLoc F H S₀ T S' wInf wFin j).hom
          ((smoothIdelesRepAux F H S₀ T).ρ 1⁻¹ ((smoothLocToSmooth F H S₀ T S' hS'T wInf wFin j).hom
            (((smoothJ0 F H S₀ S' wInf wFin).ρ g y j).1 1))) = (y j).1 g
        have hg : (((smoothJ0 F H S₀ S' wInf wFin).ρ g y j).1 1) = (y j).1 g := by
          have hp := congrArg (fun f : Rep.coind (placeDecomp F H S' wInf wFin j).subtype _ ↦ f.1 1)
            (Rep.hom_comm_apply (Rep.piProj (fun i ↦ Rep.coind (placeDecomp F H S' wInf wFin i).subtype
              (smoothJLoc F H S₀ S' wInf wFin i)) j) g y)
          rw [Rep.piProj_hom_apply, Rep.piProj_hom_apply] at hp
          exact hp.trans (by change (y j).1 (1 * g) = (y j).1 g; rw [one_mul])
        rw [inv_one, map_one, one_apply_eq_self, hg]
        cases j with
        | inl v =>
          have := infPlaceOver_liesOver F H (wInf v)
          exact Additive.toMul.injective ((smoothToInfUnits_apply_toMul F H S₀ T v (wInf v).1 _).trans
            (InfinitePlace.ideleInfiniteCoord_ofCompletion_self (wInf v).1 _))
        | inr v =>
          exact smoothToLoc_smoothLocToSmooth_inr F H S₀ T S' hS'T wInf wFin v ((y (.inr v)).1 g)
      · intro q _ hq
        induction q using Quotient.inductionOn' with | _ h =>
        cases j with
        | inl v =>
          have := infPlaceOver_liesOver F H (wInf v)
          have hne : (wInf v).1 ≠ h⁻¹ • (wInf v).1 := fun heq ↦ hq <| Quotient.sound <|
            QuotientGroup.rightRel_apply.2 <| by
              rw [MulAction.mem_stabilizer_iff, one_mul]; exact heq.symm
          exact Additive.toMul.injective ((smoothToInfUnits_apply_toMul F H S₀ T v (wInf v).1 _).trans
            (ideleInfiniteCoord_smul_ofCompletion_eq_one F H (v := v) (v' := v) (wInf v).1 (wInf v).1 h⁻¹ hne _))
        | inr v =>
          have := (wFin v.1).2
          have hne : (wFin v.1).1.asIdeal ≠ h⁻¹ • (wFin v.1).1.asIdeal := fun heq ↦ hq <| Quotient.sound <|
            QuotientGroup.rightRel_apply.2 <| by
              rw [MulAction.mem_stabilizer_iff, one_mul]; exact heq.symm
          obtain ⟨u, hu⟩ := idele_of_locToSmooth_inr F H S₀ T S' hS'T wInf wFin v _
          exact smoothToLoc_inr_eq_zero F H S₀ T S' wInf wFin v _ <| by
            change (wFin v.1).1.ideleFiniteCoord (h⁻¹ • smoothVal F H S₀ T ((smoothLocToSmooth F H S₀ T S'
              hS'T wInf wFin (.inr v)).hom _)) = 1
            rw [hu]; exact ideleFiniteCoord_smul_ofAdicCompletion_eq_one F H (v := v.1) (v' := v.1) (wFin v.1).1 (wFin v.1).1 h⁻¹ hne u
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i _ hij
      change (smoothToLoc F H S₀ T S' wInf wFin j).hom (∑ q, coindCounitTerm F H _ _ q) = 0
      rw [map_sum]; refine Finset.sum_eq_zero fun q _ ↦ ?_
      induction q using Quotient.inductionOn' with | _ h =>
      cases j with
      | inl v =>
        have := infPlaceOver_liesOver F H (wInf v)
        refine Additive.toMul.injective ((smoothToInfUnits_apply_toMul F H S₀ T v (wInf v).1 _).trans ?_)
        cases i with
        | inl v' =>
          have := infPlaceOver_liesOver F H (wInf v')
          have hv' : v' ≠ v := fun heq ↦ hij (congrArg Sum.inl heq)
          have hne : (wInf v).1 ≠ h⁻¹ • (wInf v').1 := fun heq ↦ hv' <| by
            have h1 : (wInf v).1.comap (algebraMap F H) = (wInf v').1.comap (algebraMap F H) := by
              rw [heq]; ext z; change (h⁻¹ • (wInf v').1) (algebraMap F H z) = (wInf v').1 (algebraMap F H z)
              rw [InfinitePlace.smul_apply, AlgEquiv.commutes]
            exact (wInf v').2.symm.trans (h1.symm.trans (wInf v).2)
          exact ideleInfiniteCoord_smul_ofCompletion_eq_one F H (v := v) (v' := v') (wInf v).1 (wInf v').1 h⁻¹ hne _
        | inr v' =>
          obtain ⟨u, hu⟩ := idele_of_locToSmooth_inr F H S₀ T S' hS'T wInf wFin v' _
          change (wInf v).1.ideleInfiniteCoord (h⁻¹ • smoothVal F H S₀ T ((smoothLocToSmooth F H S₀ T S'
            hS'T wInf wFin (.inr v')).hom _)) = 1
          rw [hu]; exact ideleInfiniteCoord_smul_ofAdicCompletion F H (wInf v).1 h⁻¹ (wFin v'.1).1 u
      | inr v =>
        have := (wFin v.1).2
        refine smoothToLoc_inr_eq_zero F H S₀ T S' wInf wFin v _ ?_
        cases i with
        | inl v' => exact ideleFiniteCoord_smul_ofCompletion F H (wFin v.1).1 h⁻¹ (wInf v').1 _
        | inr v' =>
          have := (wFin v'.1).2
          have hv' : v'.1 ≠ v.1 := fun heq ↦ hij (congrArg Sum.inr (Subtype.ext heq))
          have hne : (wFin v.1).1.asIdeal ≠ h⁻¹ • (wFin v'.1).1.asIdeal := fun heq ↦ hv' <|
            liesOver_under_eq F H (heq ▸ liesOver_smul_asIdeal F H (wFin v'.1).2 h⁻¹) (wFin v.1).2
          obtain ⟨u, hu⟩ := idele_of_locToSmooth_inr F H S₀ T S' hS'T wInf wFin v' _
          change (wFin v.1).1.ideleFiniteCoord (h⁻¹ • smoothVal F H S₀ T ((smoothLocToSmooth F H S₀ T S'
            hS'T wInf wFin (.inr v')).hom _)) = 1
          rw [hu]; exact ideleFiniteCoord_smul_ofAdicCompletion_eq_one F H (v := v.1) (v' := v'.1) (wFin v.1).1 (wFin v'.1).1 h⁻¹ hne u
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [Category.assoc, Category.id_comp, biprod.inl_desc_assoc, biprod.lift_snd, biprod.inl_snd]
    refine Rep.hom_ext <| DFunLike.ext _ _ fun y ↦ funext fun v ↦ Additive.toMul.injective <|
      Subtype.ext <| Units.ext <| (v.1.adicCompletionSemilocalEquiv F (𝓞 H) H).injective <| funext fun w ↦ ?_
    have := w.2
    have hfwdR : (Additive.toMul (α := semilocalUnitFiltration F H v.1 (expOf F H T wFin v.1))
        ((inv0 ≫ fwdR).hom y v)).1 =
        TauCeti.finiteIdeleSemilocalHom H v.1 (IdeleGroup.toFiniteIdele (𝓞 H) H
          (smoothVal F H S₀ T (inv0.hom y))) := by
      dsimp only [fwdR, smoothSIdelesToRest]; rw [rep_hom_comp_apply]; erw [Rep.piLift_hom_apply]; rfl
    have hrhs : v.1.adicCompletionSemilocalEquiv F (𝓞 H) H
        (Additive.toMul (α := semilocalUnitFiltration F H v.1 (expOf F H T wFin v.1))
          ((0 : smoothJ0 F H S₀ S' wInf wFin ⟶ smoothJRest F H T S' wFin).hom y v)).1 w = 1 := by
      change v.1.adicCompletionSemilocalEquiv F (𝓞 H) H
        (Additive.toMul (0 : Additive (semilocalUnitFiltration F H v.1 (expOf F H T wFin v.1)))).1 w = 1
      rw [toMul_zero, Subgroup.coe_one, Units.val_one, map_one]; rfl
    refine (congrArg (fun u : (v.1.adicCompletion F ⊗[F] H)ˣ ↦
        v.1.adicCompletionSemilocalEquiv F (𝓞 H) H u w) hfwdR).trans (Eq.trans ?_ hrhs.symm)
    rw [TauCeti.semilocalEquiv_finiteIdeleSemilocalHom, IdeleGroup.coe_toFiniteIdele,
      ← HeightOneSpectrum.coe_ideleFiniteCoord, smoothInvJ0_hom_apply, ideleCoord_sum]
    have h1 : ∏ i : InfinitePlace F ⊕ S', w.1.ideleFiniteCoord
        (smoothVal F H S₀ T ((coindCounit F H (smoothLocToSmooth F H S₀ T S' hS'T wInf wFin i)).hom (y i))) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      change w.1.ideleFiniteCoord (smoothVal F H S₀ T (∑ q, coindCounitTerm F H _ _ q)) = 1
      rw [ideleCoord_sum]; refine Finset.prod_eq_one fun q _ ↦ ?_
      induction q using Quotient.inductionOn' with | _ g =>
      cases i with
      | inl v' => exact ideleFiniteCoord_smul_ofCompletion F H w.1 g⁻¹ (wInf v').1 _
      | inr v' =>
        have := (wFin v'.1).2
        have hv' : v'.1 ≠ v.1 := fun h ↦ v.2 (h ▸ v'.2)
        have hne : w.1.asIdeal ≠ g⁻¹ • (wFin v'.1).1.asIdeal := fun heq ↦ hv' <|
          liesOver_under_eq F H (heq ▸ liesOver_smul_asIdeal F H (wFin v'.1).2 g⁻¹) w.2
        obtain ⟨u, hu⟩ := idele_of_locToSmooth_inr F H S₀ T S' hS'T wInf wFin v' _
        change w.1.ideleFiniteCoord (g⁻¹ • smoothVal F H S₀ T ((smoothLocToSmooth F H S₀ T S' hS'T wInf wFin
          (.inr v')).hom _)) = 1
        rw [hu]; exact ideleFiniteCoord_smul_ofAdicCompletion_eq_one F H (v := v.1) (v' := v'.1) w.1 (wFin v'.1).1 g⁻¹ hne u
    rw [h1, Units.val_one]
  · simp only [Category.assoc, Category.id_comp, biprod.inr_desc_assoc, biprod.lift_fst, biprod.inr_fst]
    refine Rep.hom_ext <| DFunLike.ext _ _ fun z ↦ funext fun j ↦ Subtype.ext <| funext fun g ↦ ?_
    have hfwd0 : ((invR ≫ fwd0).hom z j).1 g =
        (smoothToLoc F H S₀ T S' wInf wFin j).hom ((smoothIdelesRepAux F H S₀ T).ρ g (invR.hom z)) := by
      dsimp only [fwd0, smoothFwdJ0]; rw [rep_hom_comp_apply, Rep.piLift_hom_apply]; rfl
    rw [hfwd0]; change (smoothToLoc F H S₀ T S' wInf wFin j).hom ((smoothIdelesRepAux F H S₀ T).ρ g (invR.hom z)) = 0
    rw [← Rep.hom_comm_apply invR g z]
    cases j with
    | inl v =>
      have := infPlaceOver_liesOver F H (wInf v)
      exact Additive.toMul.injective ((smoothToInfUnits_apply_toMul F H S₀ T v (wInf v).1 _).trans
        (Units.ext (by rw [InfinitePlace.coe_ideleInfiniteCoord]; rfl)))
    | inr v =>
      have := (wFin v.1).2
      refine smoothToLoc_inr_eq_zero F H S₀ T S' wInf wFin v _ (Units.ext ?_)
      rw [HeightOneSpectrum.coe_ideleFiniteCoord]
      change ((TauCeti.finiteIdeleOfSemilocalUnits _ _ : (FiniteAdeleRing (𝓞 H) H)ˣ) : FiniteAdeleRing (𝓞 H) H) (wFin v.1).1 = 1
      rw [TauCeti.coe_finiteIdeleOfSemilocalUnits_apply]
      have hu : (wFin v.1).1.under (𝓞 F) = v.1 := HeightOneSpectrum.under_eq_iff_liesOver.2 (wFin v.1).2
      simp [hu, v.2]
  · simp only [Category.assoc, Category.id_comp, biprod.inr_desc_assoc, biprod.lift_snd, biprod.inr_snd]
    refine Rep.hom_ext <| DFunLike.ext _ _ fun z ↦ funext fun v ↦ Additive.toMul.injective <| Subtype.ext ?_
    have hfwdR : (Additive.toMul (α := semilocalUnitFiltration F H v.1 (expOf F H T wFin v.1))
        ((invR ≫ fwdR).hom z v)).1 =
        TauCeti.finiteIdeleSemilocalHom H v.1 (IdeleGroup.toFiniteIdele (𝓞 H) H
          (smoothVal F H S₀ T (invR.hom z))) := by
      dsimp only [fwdR, smoothSIdelesToRest]; rw [rep_hom_comp_apply]; erw [Rep.piLift_hom_apply]; rfl
    refine hfwdR.trans ?_
    have hfin : IdeleGroup.toFiniteIdele (𝓞 H) H (smoothVal F H S₀ T (invR.hom z)) =
        TauCeti.finiteIdeleOfSemilocalUnits _ _ := Units.ext (IdeleGroup.coe_toFiniteIdele _ _ _)
    rw [hfin, TauCeti.finiteIdeleSemilocalHom_finiteIdeleOfSemilocalUnits]; simp [v.2]; rfl

end Lib.BrumerStark.RitterWeiss
