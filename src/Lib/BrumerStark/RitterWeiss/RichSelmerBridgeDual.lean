module

public import Lib.BrumerStark.RitterWeiss.RichDefs
public import TauCeti.NumberTheory.LocalField.UnitFiltration.ValuationSequence
import Lib.Adelic.Adeles.Basic
import Lib.BrumerStark.RitterWeiss.RichSelmerBridgeAux
import Lib.BrumerStark.RitterWeiss.RichSelmerBridgeCoords
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-!
# Dual Functional Identification for `RichSelmerBridge`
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

lemma bridge_range_dual_fwd
    {S T S' : Finset (HeightOneSpectrum (𝓞 F))} (hS'T : Disjoint S' T)
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    {Vθ Wθ : Rep ℤ (GalG F H)} (vToWθ : Vθ ⟶ Wθ)
    (wθIso : Wθ ≅ kernel (smoothθW F H S S' wInf wFin))
    (u'ToVθ : smoothSUnitsRep F H S' T ⟶ Vθ)
    (hu'W : u'ToVθ ≫ vToWθ ≫ wθIso.hom ≫
        kernel.ι (smoothθW F H S S' wInf wFin) =
      smoothSUnitsToSmoothIdelesAux F H S' T ≫
        richJToV F H S' T S' Finset.Subset.rfl hS'T wInf wFin ≫
        richVToW F H S T S' wInf wFin)
    (j_loc : ∀ v : S',
      letI := (wFin v.1).2
      Rep.trivial ℤ Gal((wFin v.1).1.adicCompletion H / v.1.adicCompletion F) ℤ ⟶
        localUnramifiedQuotient (F := F) (H := H) v.1 (wFin v.1).1)
    (r_loc : ∀ v : S',
      letI := (wFin v.1).2
      (localUnramifiedQuotient (F := F) (H := H) v.1 (wFin v.1).1).V →+ ℤ)
    (hj_loc : ∀ v : S',
      letI := (wFin v.1).2
      unitsValuationHom (v.1.adicCompletion F) ((wFin v.1).1.adicCompletion H) ≫ j_loc v =
        Rep.splittingModuleIncl (localUnitsRep (F := F) (H := H) v.1 (wFin v.1).1)
          (localFundamentalClass (F := F) (H := H) v.1 (wFin v.1).1) ≫
        cokernel.π (localIntegralUnitsToSplitting (F := F) (H := H) v.1 (wFin v.1).1))
    (hr_loc : ∀ v : S',
      letI := (wFin v.1).2
      r_loc v ((j_loc v).hom 1) = 1)
    (φ : Additive (Lib.BrumerStark.smoothSUnits F H S' T) →+ ℤ)
    (hφ : φ ∈ divisorFunctionalsOnSUnits F H S S' T) :
    ∃ ψ : Wθ.V →+ ℤ, ∀ u,
      φ u = ψ (vToWθ.hom (u'ToVθ.hom
        (Additive.ofMul ((smoothSUnitsEquiv F H S' T).symm (Additive.toMul u))))) := by
  classical
  let θW := smoothθW F H S S' wInf wFin
  let eq_to_loc (v : S') (hv : v.1 ∉ S) :
      Rep.res (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)
        (localUnramifiedQuotient (F := F) (H := H) v.1 (wFin v.1).1) ⟶
      smoothWLoc F H S S' wInf wFin (.inr v) :=
    letI := (wFin v.1).2
    eqToHom (by simp [smoothWLoc, hv])
  let e_loc (v : S') (hv : v.1 ∉ S) : (smoothWLoc F H S S' wInf wFin (.inr v)).V :=
    letI := (wFin v.1).2
    (eq_to_loc v hv).hom ((j_loc v).hom 1)
  let r_loc' (v : S') (hv : v.1 ∉ S) : (smoothWLoc F H S S' wInf wFin (.inr v)).V →+ ℤ :=
    letI := (wFin v.1).2
    (r_loc v).comp (eqToHom (show smoothWLoc F H S S' wInf wFin (.inr v) =
      Rep.res (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)
        (localUnramifiedQuotient (F := F) (H := H) v.1 (wFin v.1).1) by
          simp [smoothWLoc, hv])).hom.toAddMonoidHom
  have hr_loc' (v : S') (hv : v.1 ∉ S) : r_loc' v hv (e_loc v hv) = 1 := by
    have := (wFin v.1).2
    have h : (eq_to_loc v hv ≫ eqToHom (show smoothWLoc F H S S' wInf wFin (.inr v) =
        Rep.res (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)
          (localUnramifiedQuotient (F := F) (H := H) v.1 (wFin v.1).1) by
            simp [smoothWLoc, hv])).hom ((j_loc v).hom 1) = (j_loc v).hom 1 := by
      rw [eqToHom_trans, eqToHom_refl]; rfl
    exact (congrArg (r_loc v) h).trans (hr_loc v)
  let α_map (u : Additive (Lib.BrumerStark.smoothSUnits F H S' T)) : Wθ.V :=
    vToWθ.hom (u'ToVθ.hom (Additive.ofMul ((smoothSUnitsEquiv F H S' T).symm (Additive.toMul u))))
  obtain ⟨_, _, hα_inr_notMem⟩ := bridge_alpha_coords F H hS'T wInf wFin vToWθ wθIso u'ToVθ hu'W j_loc hj_loc
  let D (v : S') := placeDecomp F H S' wInf wFin (.inr v)
  let Q (v : S') := Quotient (QuotientGroup.rightRel (D v))
  let PQ := (v : {v : S' // v.1 ∉ S}) × Q v.1
  let pToW (p : PQ) : HeightOneSpectrum (𝓞 H) := actPlace p.2.out⁻¹ (wFin p.1.1.1).1
  let P_diff : Finset (HeightOneSpectrum (𝓞 H)) := Finset.univ.image pToW
  have hpToW_inj : Function.Injective pToW := pToW_inj F H S S' wInf wFin
  have hmem_P_diff (w : HeightOneSpectrum (𝓞 H)) :
      w ∈ P_diff ↔ w ∈ primesOverFinset F H S' ∧ w ∉ primesOverFinset F H S := by
    simp only [P_diff, Finset.mem_image, Finset.mem_univ, true_and]
    exact mem_range_pToW_iff F H S S' wInf wFin w
  let : AddCommGroup (smoothW F H S S' wInf wFin).V := (smoothW F H S S' wInf wFin).hV1
  rcases hφ with ⟨ψ₀, ⟨c, hc, rfl⟩, rfl⟩
  let ψ_base : (smoothW F H S S' wInf wFin).V →+ ℤ :=
    { toFun := fun y ↦ ∑ p : PQ, c (pToW p) * (r_loc' p.1.1 p.1.2) ((y (.inr p.1.1)).1 p.2.out)
      map_zero' := Finset.sum_eq_zero fun p _ ↦ by
        change c (pToW p) * (r_loc' p.1.1 p.1.2) 0 = 0
        rw [map_zero, mul_zero]
      map_add' := fun x y ↦ by
        simp only [← Finset.sum_add_distrib, ← mul_add]
        refine Finset.sum_congr rfl fun p _ ↦ congrArg _ ?_
        rw [← map_add]; rfl }
  refine ⟨ψ_base.comp (wθIso.hom ≫ kernel.ι θW).hom.toAddMonoidHom, fun u ↦ ?_⟩
  change ∑ᶠ w : HeightOneSpectrum (𝓞 H), c w * placeOrd w (Additive.toMul u).1.1 =
    ψ_base ((kernel.ι θW).hom (wθIso.hom.hom (α_map u)))
  have hfin : (Function.support fun w ↦ c w * placeOrd w (Additive.toMul u).1.1).Finite :=
    (hasFiniteSupport_placeOrd (Additive.toMul u).1.1).subset fun w hw h0 ↦ hw (by simp [h0])
  have hsum_eq : ∑ᶠ w : HeightOneSpectrum (𝓞 H), c w * placeOrd w (Additive.toMul u).1.1 =
      ∑ w ∈ P_diff, c w * placeOrd w (Additive.toMul u).1.1 := by
    rw [finsum_eq_sum _ hfin]
    refine Finset.sum_subset_zero_on_sdiff (fun w hw ↦ ?_) (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
    · have hne := mul_ne_zero_iff.mp (hfin.mem_toFinset.mp hw)
      exact (hmem_P_diff w).2
        ⟨by by_contra hnot; exact hne.2 ((Additive.toMul u).2 w hnot),
         fun hS ↦ hne.1 (hc w (Or.inr hS))⟩
    · by_contra hmem
      exact (Finset.mem_sdiff.mp hw).2 (hfin.mem_toFinset.mpr hmem)
  rw [hsum_eq, Finset.sum_image (fun p₁ _ p₂ _ h ↦ hpToW_inj h)]
  dsimp only [ψ_base, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  rw [hα_inr_notMem u p.1.1 p.1.2 p.2.out, map_zsmul, hr_loc' p.1.1 p.1.2, smul_eq_mul, mul_one]

lemma bridge_exists_delta
    (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (j_loc : ∀ v : S',
      letI := (wFin v.1).2
      Rep.trivial ℤ Gal((wFin v.1).1.adicCompletion H / v.1.adicCompletion F) ℤ ⟶
        localUnramifiedQuotient (F := F) (H := H) v.1 (wFin v.1).1) :
    ∃ δ : ((v : {v : S' // v.1 ∉ S}) ×
        Quotient (QuotientGroup.rightRel (placeDecomp F H S' wInf wFin (.inr v.1)))) →
        (smoothW F H S S' wInf wFin).V,
      (∀ p v, δ p (.inl v) = 0) ∧
      (∀ p v, p.1.1 ≠ v → δ p (.inr v) = 0) ∧
      (∀ v (hv : v.1 ∉ S) q g,
        letI := (wFin v.1).2
        ((δ ⟨⟨v, hv⟩, q⟩) (.inr v)).1 g =
          if (⟦g⟧ : Quotient (QuotientGroup.rightRel
            (placeDecomp F H S' wInf wFin (.inr v)))) = q then
            (eqToHom (show Rep.res (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)
              (localUnramifiedQuotient (F := F) (H := H) v.1 (wFin v.1).1) =
              smoothWLoc F H S S' wInf wFin (.inr v) by simp [smoothWLoc, hv])).hom
              ((j_loc v).hom 1)
          else 0) := by
  classical
  let eq_to_loc (v : S') (hv : v.1 ∉ S) :
      Rep.res (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)
        (localUnramifiedQuotient (F := F) (H := H) v.1 (wFin v.1).1) ⟶
      smoothWLoc F H S S' wInf wFin (.inr v) :=
    letI := (wFin v.1).2
    eqToHom (by simp [smoothWLoc, hv])
  let e_loc (v : S') (hv : v.1 ∉ S) : (smoothWLoc F H S S' wInf wFin (.inr v)).V :=
    letI := (wFin v.1).2
    (eq_to_loc v hv).hom ((j_loc v).hom 1)
  let D (v : S') := placeDecomp F H S' wInf wFin (.inr v)
  let Q (v : S') := Quotient (QuotientGroup.rightRel (D v))
  let PQ := (v : {v : S' // v.1 ∉ S}) × Q v.1
  let δ_p (p : PQ) : (smoothW F H S S' wInf wFin).V := fun i ↦
    if hi : i = .inr p.1.1 then
      (eqToHom (show Rep.coind (placeDecomp F H S' wInf wFin (.inr p.1.1)).subtype
          (smoothWLoc F H S S' wInf wFin (.inr p.1.1)) =
        Rep.coind (placeDecomp F H S' wInf wFin i).subtype
          (smoothWLoc F H S S' wInf wFin i) by rw [hi])).hom
      ⟨fun g ↦ if ⟦g⟧ = p.2 then e_loc p.1.1 p.1.2 else 0, fun d g ↦ by
        have hq : (⟦(placeDecomp F H S' wInf wFin (.inr p.1.1)).subtype d * g⟧ : Q p.1.1) = ⟦g⟧ :=
          Quotient.sound <| QuotientGroup.rightRel_apply.2 (by simp)
        dsimp only; rw [hq]
        split_ifs with h
        · have := (wFin p.1.1.1).2
          have hinv := Rep.hom_comm_apply
            ((Rep.resFunctor (HeightOneSpectrum.decompositionHom p.1.1.1 (wFin p.1.1.1).1)).map
              (j_loc p.1.1) ≫ eq_to_loc p.1.1 p.1.2) d (1 : ℤ)
          exact hinv
        · exact ((smoothWLoc F H S S' wInf wFin (.inr p.1.1)).ρ d).map_zero.symm⟩
    else 0
  refine ⟨δ_p, fun p v ↦ by dsimp only [δ_p]; rw [dite_eq_right (by simp)],
    fun p v hne ↦ by dsimp only [δ_p]; rw [dite_eq_right (fun h ↦ hne (Sum.inr.inj h).symm)],
    fun v hv q g ↦ ?_⟩
  dsimp only [δ_p]
  rw [dite_eq_left rfl, eqToHom_refl]; rfl

lemma bridge_hα_expand
    {S T S' : Finset (HeightOneSpectrum (𝓞 F))} (hS'T : Disjoint S' T)
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    {Vθ Wθ : Rep ℤ (GalG F H)} (vToWθ : Vθ ⟶ Wθ)
    (wθIso : Wθ ≅ kernel (smoothθW F H S S' wInf wFin))
    (u'ToVθ : smoothSUnitsRep F H S' T ⟶ Vθ)
    (hu'W : u'ToVθ ≫ vToWθ ≫ wθIso.hom ≫
        kernel.ι (smoothθW F H S S' wInf wFin) =
      smoothSUnitsToSmoothIdelesAux F H S' T ≫
        richJToV F H S' T S' Finset.Subset.rfl hS'T wInf wFin ≫
        richVToW F H S T S' wInf wFin)
    (j_loc : ∀ v : S',
      letI := (wFin v.1).2
      Rep.trivial ℤ Gal((wFin v.1).1.adicCompletion H / v.1.adicCompletion F) ℤ ⟶
        localUnramifiedQuotient (F := F) (H := H) v.1 (wFin v.1).1)
    (hj_loc : ∀ v : S',
      letI := (wFin v.1).2
      unitsValuationHom (v.1.adicCompletion F) ((wFin v.1).1.adicCompletion H) ≫ j_loc v =
        Rep.splittingModuleIncl (localUnitsRep (F := F) (H := H) v.1 (wFin v.1).1)
          (localFundamentalClass (F := F) (H := H) v.1 (wFin v.1).1) ≫
        cokernel.π (localIntegralUnitsToSplitting (F := F) (H := H) v.1 (wFin v.1).1))
    (δ_p : ((v : {v : S' // v.1 ∉ S}) ×
        Quotient (QuotientGroup.rightRel (placeDecomp F H S' wInf wFin (.inr v.1)))) →
        (smoothW F H S S' wInf wFin).V)
    (hδ_inl : ∀ p v, δ_p p (.inl v) = 0)
    (hδ_inr_ne : ∀ p v, p.1.1 ≠ v → δ_p p (.inr v) = 0)
    (hδ_inr_eq : ∀ v (hv : v.1 ∉ S) q g,
      letI := (wFin v.1).2
      ((δ_p ⟨⟨v, hv⟩, q⟩) (.inr v)).1 g =
        if (⟦g⟧ : Quotient (QuotientGroup.rightRel
          (placeDecomp F H S' wInf wFin (.inr v)))) = q then
          (eqToHom (show Rep.res (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)
            (localUnramifiedQuotient (F := F) (H := H) v.1 (wFin v.1).1) =
            smoothWLoc F H S S' wInf wFin (.inr v) by simp [smoothWLoc, hv])).hom
            ((j_loc v).hom 1)
        else 0)
    (u : Additive (Lib.BrumerStark.smoothSUnits F H S' T))
    (ψ_ext : letI := (smoothW F H S S' wInf wFin).hV1; (smoothW F H S S' wInf wFin).V →+ ℤ)
    [Fintype ((v : {v : S' // v.1 ∉ S}) ×
        Quotient (QuotientGroup.rightRel (placeDecomp F H S' wInf wFin (.inr v.1))))] :
    let θW := smoothθW F H S S' wInf wFin
    let α_map : Wθ.V :=
      vToWθ.hom (u'ToVθ.hom (Additive.ofMul ((smoothSUnitsEquiv F H S' T).symm (Additive.toMul u))))
    let pToW (p : (v : {v : S' // v.1 ∉ S}) ×
        Quotient (QuotientGroup.rightRel (placeDecomp F H S' wInf wFin (.inr v.1)))) :
        HeightOneSpectrum (𝓞 H) := actPlace p.2.out⁻¹ (wFin p.1.1.1).1
    ψ_ext ((kernel.ι θW).hom (wθIso.hom.hom α_map)) =
      ∑ p, placeOrd (pToW p) (Additive.toMul u).1.1 * ψ_ext (δ_p p) := by
  classical
  let : AddCommGroup (smoothW F H S S' wInf wFin).V :=
    (smoothW F H S S' wInf wFin).hV1
  let : Module ℤ (smoothW F H S S' wInf wFin).V :=
    (smoothW F H S S' wInf wFin).hV2
  let D (v : S') := placeDecomp F H S' wInf wFin (.inr v)
  let Q (v : S') := Quotient (QuotientGroup.rightRel (D v))
  let PQ := (v : {v : S' // v.1 ∉ S}) × Q v.1
  let pToW (p : PQ) : HeightOneSpectrum (𝓞 H) := actPlace p.2.out⁻¹ (wFin p.1.1.1).1
  let e_loc (v : S') (hv : v.1 ∉ S) : (smoothWLoc F H S S' wInf wFin (.inr v)).V :=
    letI := (wFin v.1).2
    (eqToHom (show Rep.res (HeightOneSpectrum.decompositionHom v.1 (wFin v.1).1)
      (localUnramifiedQuotient (F := F) (H := H) v.1 (wFin v.1).1) =
      smoothWLoc F H S S' wInf wFin (.inr v) by simp [smoothWLoc, hv])).hom
      ((j_loc v).hom 1)
  obtain ⟨hα_inl, hα_inr_mem, hα_inr_notMem⟩ :=
    bridge_alpha_coords F H hS'T wInf wFin vToWθ wθIso u'ToVθ hu'W j_loc hj_loc
  have hexp := bridge_vec_expand F H S S' wInf wFin e_loc δ_p hδ_inl hδ_inr_ne hδ_inr_eq
    ((kernel.ι (smoothθW F H S S' wInf wFin)).hom
      (wθIso.hom.hom (vToWθ.hom (u'ToVθ.hom
        (Additive.ofMul ((smoothSUnitsEquiv F H S' T).symm (Additive.toMul u)))))))
    (fun p ↦ placeOrd (pToW p) (Additive.toMul u).1.1)
    (hα_inl u) (hα_inr_mem u) fun v hv g ↦ by
      rw [hα_inr_notMem u v hv g]
      have hq := actPlace_q_out_eq F H (wFin v.1) g
      change placeOrd (actPlace g⁻¹ (wFin v.1).1) (Additive.toMul u).1.1 • e_loc v hv =
        placeOrd (actPlace (⟦g⟧ : Q v).out⁻¹ (wFin v.1).1) (Additive.toMul u).1.1 • e_loc v hv
      rw [hq]
  change ψ_ext ((kernel.ι (smoothθW F H S S' wInf wFin)).hom _) = _
  rw [hexp, map_sum]
  refine Finset.sum_congr (by convert rfl) fun p _ ↦ ?_
  exact (ψ_ext.map_zsmul (placeOrd (pToW p) (Additive.toMul u).1.1) (δ_p p)).trans (smul_eq_mul _ _)

lemma bridge_range_dual_aux
    {S T S' : Finset (HeightOneSpectrum (𝓞 F))} (hS'T : Disjoint S' T)
    (hcov : ∀ σ : GalG F H, ∃ v ∈ S', ∃ w : HeightOneSpectrum (𝓞 H),
      w.asIdeal.LiesOver v.asIdeal ∧ σ ∈ MulAction.stabilizer (GalG F H) w.asIdeal)
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    {Vθ Wθ : Rep ℤ (GalG F H)} (vToWθ : Vθ ⟶ Wθ)
    (wθIso : Wθ ≅ kernel (smoothθW F H S S' wInf wFin))
    (u'ToVθ : smoothSUnitsRep F H S' T ⟶ Vθ)
    (hu'W : u'ToVθ ≫ vToWθ ≫ wθIso.hom ≫
        kernel.ι (smoothθW F H S S' wInf wFin) =
      smoothSUnitsToSmoothIdelesAux F H S' T ≫
        richJToV F H S' T S' Finset.Subset.rfl hS'T wInf wFin ≫
        richVToW F H S T S' wInf wFin) :
    ∀ φ : Additive (Lib.BrumerStark.smoothSUnits F H S' T) →+ ℤ,
      φ ∈ divisorFunctionalsOnSUnits F H S S' T ↔
        ∃ ψ : Wθ.V →+ ℤ, ∀ u,
          φ u = ψ (vToWθ.hom (u'ToVθ.hom
            (Additive.ofMul ((smoothSUnitsEquiv F H S' T).symm (Additive.toMul u))))) := by
  classical
  let θW := smoothθW F H S S' wInf wFin
  choose j_loc r_loc hj_loc hr_loc using fun (v : S') ↦
    letI := (wFin v.1).2
    localUnramifiedQuot_j_splitting F H v.1 (wFin v.1).1
  let α_map (u : Additive (Lib.BrumerStark.smoothSUnits F H S' T)) : Wθ.V :=
    vToWθ.hom (u'ToVθ.hom (Additive.ofMul ((smoothSUnitsEquiv F H S' T).symm (Additive.toMul u))))
  let : AddCommGroup (smoothW F H S S' wInf wFin).V := (smoothW F H S S' wInf wFin).hV1
  have : Epi θW := epi_smoothθW F H S S' hcov wInf wFin
  obtain ⟨r_Wθ, hr_Wθ⟩ := exists_kernel_retraction_of_epi_of_free θW (augIdeal_free (GalG F H))
  let retractWθ : (smoothW F H S S' wInf wFin).V →+ Wθ.V :=
    wθIso.inv.hom.toAddMonoidHom.comp r_Wθ
  have hretractWθ (x : Wθ.V) :
      retractWθ ((kernel.ι θW).hom (wθIso.hom.hom x)) = x := by
    change wθIso.inv.hom (r_Wθ ((kernel.ι θW).hom (wθIso.hom.hom x))) = x
    rw [hr_Wθ, ← rep_hom_comp_apply, wθIso.hom_inv_id]; rfl
  let D (v : S') := placeDecomp F H S' wInf wFin (.inr v)
  let Q (v : S') := Quotient (QuotientGroup.rightRel (D v))
  let PQ := (v : {v : S' // v.1 ∉ S}) × Q v.1
  let pToW (p : PQ) : HeightOneSpectrum (𝓞 H) := actPlace p.2.out⁻¹ (wFin p.1.1.1).1
  obtain ⟨δ_p, hδ_inl, hδ_inr_ne, hδ_inr_eq⟩ := bridge_exists_delta F H S S' wInf wFin j_loc
  let P_diff : Finset (HeightOneSpectrum (𝓞 H)) := Finset.univ.image pToW
  have hpToW_inj : Function.Injective pToW := pToW_inj F H S S' wInf wFin
  have hmem_P_diff (w : HeightOneSpectrum (𝓞 H)) :
      w ∈ P_diff ↔ w ∈ primesOverFinset F H S' ∧ w ∉ primesOverFinset F H S := by
    simp only [P_diff, Finset.mem_image, Finset.mem_univ, true_and]
    exact mem_range_pToW_iff F H S S' wInf wFin w
  intro φ
  constructor
  · exact bridge_range_dual_fwd F H hS'T wInf wFin vToWθ wθIso u'ToVθ hu'W j_loc r_loc hj_loc hr_loc φ
  · rintro ⟨ψ, hψ⟩
    let ψ_ext : (smoothW F H S S' wInf wFin).V →+ ℤ := ψ.comp retractWθ
    have hψ_ext (x : Wθ.V) : ψ_ext ((kernel.ι θW).hom (wθIso.hom.hom x)) = ψ x :=
      congrArg ψ (hretractWθ x)
    let cFun (w : HeightOneSpectrum (𝓞 H)) : ℤ :=
      if hw : ∃ p : PQ, pToW p = w then ψ_ext (δ_p hw.choose) else 0
    refine ⟨mkDivisorFunctional F H T cFun, ⟨cFun, fun w hw ↦ ?_, rfl⟩, AddMonoidHom.ext fun u ↦ ?_⟩
    · refine dite_eq_right fun ⟨⟨⟨v, hvS⟩, q⟩, hact⟩ ↦ ?_
      have hlo : (pToW ⟨⟨v, hvS⟩, q⟩).asIdeal.LiesOver v.1.asIdeal := by
        rw [asIdeal_actPlace]; exact liesOver_smul_asIdeal F H (wFin v.1).2 q.out⁻¹
      rw [hact] at hlo
      rcases hw with hwT | ⟨v₀, hv₀, hlo₀⟩
      · have hvT : v.1 ∈ T := by
          rw [Modulus.mem_support_iff] at hwT
          by_contra hvT'
          exact not_dvd_smoothingModulusT_of_notMem F H hvT' hlo hwT
        exact (Finset.disjoint_left.mp hS'T v.2) hvT
      · exact hvS ((liesOver_under_eq F H hlo hlo₀) ▸ hv₀)
    · have hu_eq : φ u = ψ_ext ((kernel.ι θW).hom (wθIso.hom.hom (α_map u))) :=
        (hψ u).trans (hψ_ext _).symm
      have hu_rhs : ψ_ext ((kernel.ι θW).hom (wθIso.hom.hom (α_map u))) =
          ∑ p : PQ, placeOrd (pToW p) (Additive.toMul u).1.1 * ψ_ext (δ_p p) :=
        bridge_hα_expand F H hS'T wInf wFin vToWθ wθIso u'ToVθ hu'W j_loc hj_loc δ_p hδ_inl hδ_inr_ne hδ_inr_eq u ψ_ext
      have hfin : (Function.support fun w ↦ cFun w * placeOrd w (Additive.toMul u).1.1).Finite :=
        (hasFiniteSupport_placeOrd (Additive.toMul u).1.1).subset fun w hw h0 ↦
          hw (by simp [h0])
      have hsum_eq : ∑ᶠ w : HeightOneSpectrum (𝓞 H), cFun w * placeOrd w (Additive.toMul u).1.1 =
          ∑ w ∈ P_diff, cFun w * placeOrd w (Additive.toMul u).1.1 := by
        rw [finsum_eq_sum _ hfin]
        refine Finset.sum_subset_zero_on_sdiff (fun w hw ↦ ?_) (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
        · have hne := mul_ne_zero_iff.mp (hfin.mem_toFinset.mp hw)
          refine (hmem_P_diff w).2 ⟨?_, ?_⟩
          · by_contra hnot; exact hne.2 ((Additive.toMul u).2 w hnot)
          · intro hS; apply hne.1; refine dite_eq_right fun ⟨p, hp⟩ ↦ ?_
            exact ((hmem_P_diff w).1 (hp ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).2 hS
        · by_contra hmem
          exact (Finset.mem_sdiff.mp hw).2 (hfin.mem_toFinset.mpr hmem)
      have hLHS : ((mkDivisorFunctional F H T cFun).comp
            (Lib.BrumerStark.smoothSUnits F H S' T).subtype.toAdditive) u =
          ∑ p : PQ, cFun (pToW p) * placeOrd (pToW p) (Additive.toMul u).1.1 := by
        change ∑ᶠ w : HeightOneSpectrum (𝓞 H), cFun w * placeOrd w (Additive.toMul u).1.1 = _
        rw [hsum_eq, Finset.sum_image (fun p₁ _ p₂ _ h ↦ hpToW_inj h)]
      rw [hu_eq, hu_rhs]
      change ((mkDivisorFunctional F H T cFun).comp
        (Lib.BrumerStark.smoothSUnits F H S' T).subtype.toAdditive) u = _
      rw [hLHS]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hex : ∃ p' : PQ, pToW p' = pToW p := ⟨p, rfl⟩
      have hc_eq : cFun (pToW p) = ψ_ext (δ_p p) := by
        dsimp only [cFun]
        rw [dite_eq_left hex, hpToW_inj hex.choose_spec]
      rw [hc_eq, mul_comm]


end Lib.BrumerStark.RitterWeiss
