module

public import Lib.HilbertModularForms.Geometry.DelignePappas.LocalModelDef
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Lib.HilbertModularForms.Geometry.DelignePappas.ChartNormality
import Lib.HilbertModularForms.Geometry.DelignePappas.FlatLCI
import Lib.HilbertModularForms.Geometry.DelignePappas.LocalModelFunctoriality
import Lib.HilbertModularForms.Geometry.DelignePappas.LocalModelProd
import Lib.HilbertModularForms.Geometry.DelignePappas.RamifiedChartCover
import Lib.HilbertModularForms.Geometry.DelignePappas.SeparableSmooth
import Lib.HilbertModularForms.Geometry.DelignePappas.SpecialFiberNormal
import Lib.HilbertModularForms.Geometry.DelignePappas.UnramifiedEisenstein
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent

/-!
# Total-Space Normality of `DPLocalModel F p`

Proves `isNormalScheme_DPLocalModel_aux`: the integral local model `DPLocalModel F p` over
`Spec ℤ_[p]` is a normal scheme for every number field `F` and prime `p`, via Serre's criterion
`R₁ + S₂` combining special-fiber normality (for height-1 primes above `(p)`) with generic-fiber
smoothness (for height-1 primes avoiding `(p)`). Also exposes `algEquiv_tensor_adjoinRoot`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TensorProduct Polynomial
open TauCeti TauCeti.AlgebraicGeometry NumberField

namespace Lib.HilbertModularForms.Geometry.DelignePappas

theorem algEquiv_tensor_adjoinRoot {R R' : Type*} [CommRing R] [CommRing R']
    [Algebra R R'] (P : Polynomial R) :
    Nonempty ((R' ⊗[R] AdjoinRoot P) ≃ₐ[R'] AdjoinRoot (P.map (algebraMap R R'))) := by
  let P' := P.map (algebraMap R R')
  let i : R →ₐ[R] AdjoinRoot P' := (AdjoinRoot.ofAlgHom R P').comp (Algebra.ofId R R')
  have hic : (i : R →+* AdjoinRoot P') = (AdjoinRoot.of P').comp (algebraMap R R') := rfl
  have hi : P.eval₂ i (AdjoinRoot.root P') = 0 := by
    rw [hic, ← Polynomial.eval₂_map]; exact AdjoinRoot.eval₂_root P'
  let fR : AdjoinRoot P →ₐ[R] AdjoinRoot P' := AdjoinRoot.liftAlgHom P i (AdjoinRoot.root P') hi
  let toFun : R' ⊗[R] AdjoinRoot P →ₐ[R'] AdjoinRoot P' :=
    Algebra.TensorProduct.lift (Algebra.ofId R' _) fR fun _ _ ↦ Commute.all _ _
  have hcomp : (algebraMap R' (R' ⊗[R] AdjoinRoot P)).comp (algebraMap R R') =
      (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := AdjoinRoot P)).toRingHom.comp
        (AdjoinRoot.of P) := by
    ext r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply]
    rw [← IsScalarTower.algebraMap_apply R R' (R' ⊗[R] AdjoinRoot P),
      ← AdjoinRoot.algebraMap_eq (f := P)]
    exact (Algebra.TensorProduct.includeRight (R := R) (A := R')
      (B := AdjoinRoot P)).commutes r |>.symm
  have hinv : P'.eval₂ (Algebra.ofId R' (R' ⊗[R] AdjoinRoot P))
      ((1 : R') ⊗ₜ[R] AdjoinRoot.root P) = 0 := by
    dsimp [P']
    rw [Polynomial.eval₂_map, hcomp]
    have h1 := Polynomial.hom_eval₂ P (AdjoinRoot.of P)
      (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := AdjoinRoot P)).toRingHom
      (AdjoinRoot.root P)
    change _ = Polynomial.eval₂ ((Algebra.TensorProduct.includeRight (R := R) (A := R')
      (B := AdjoinRoot P)).toRingHom.comp (AdjoinRoot.of P))
      ((1 : R') ⊗ₜ[R] AdjoinRoot.root P) P at h1
    rw [← h1, AdjoinRoot.eval₂_root, map_zero]
  let invFun : AdjoinRoot P' →ₐ[R'] R' ⊗[R] AdjoinRoot P :=
    AdjoinRoot.liftAlgHom P' (Algebra.ofId R' _) ((1 : R') ⊗ₜ[R] AdjoinRoot.root P) hinv
  refine ⟨AlgEquiv.ofAlgHom toFun invFun ?_ ?_⟩
  · refine AdjoinRoot.algHom_ext ?_
    change toFun (invFun (AdjoinRoot.root P')) = AdjoinRoot.root P'
    rw [AdjoinRoot.liftAlgHom_root]
    simp [toFun, fR]
  · refine Algebra.TensorProduct.ext (by ext) (AdjoinRoot.algHom_ext ?_)
    have h1 : fR (AdjoinRoot.root P) = AdjoinRoot.root P' := by simp [fR]
    change invFun (toFun ((1 : R') ⊗ₜ[R] AdjoinRoot.root P)) = (1 : R') ⊗ₜ[R] AdjoinRoot.root P
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, h1, AdjoinRoot.liftAlgHom_root]

private theorem smooth_dpLocalModel_adjoinRoot_of_separable {L : Type} [Field L]
    {E : Polynomial L} {e : ℕ} (hE : E.Monic) (hdeg : E.natDegree = e) (hsep : E.Separable) :
    Smooth (dpLocalModelToSpec L (AdjoinRoot E) e) := by
  have : Module.Finite L (AdjoinRoot E) := (AdjoinRoot.powerBasis hE.ne_zero).finite
  have : Module.Free L (AdjoinRoot E) := Module.Free.of_divisionRing L (AdjoinRoot E)
  have : LocallyOfFinitePresentation (dpLocalModelToSpec L (AdjoinRoot E) e) := inferInstance
  obtain ⟨U, hUtop, hU⟩ := exists_affineOpenCover_dpLocalModel_adjoinRoot hE hdeg
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← top_le_iff, ← hUtop]
  refine iSup_le fun r ↦ ?_
  rw [← Scheme.Hom.smooth_ι_comp_iff_le_smoothLocus]
  obtain ⟨iso, hiso⟩ := hU r
  have : Algebra.Smooth L (DPChartRing E r.val (e - r.val)) :=
    smooth_dpChartRing_of_separable hE (by rw [hdeg]; omega) hsep
  have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap L (DPChartRing E r.val (e - r.val))))) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  have h1 : Smooth (iso.hom ≫ (U r).ι ≫ dpLocalModelToSpec L (AdjoinRoot E) e) := by
    rw [hiso]; infer_instance
  have h2 : Smooth (iso.inv ≫ iso.hom ≫ (U r).ι ≫ dpLocalModelToSpec L (AdjoinRoot E) e) :=
    inferInstance
  rwa [Iso.inv_hom_id_assoc] at h2

private theorem smooth_dpLocalModel_pi_of_separable {L : Type} [Field L] :
    ∀ (n : ℕ) (E : Fin n → Polynomial L),
      (∀ i, (E i).Monic) → (∀ i, (E i).Separable) →
      Smooth (dpLocalModelToSpec L (∀ i : Fin n, AdjoinRoot (E i))
        (∑ i : Fin n, (E i).natDegree))
  | 0, E, _, _ => by
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    let A0 := ∀ i : Fin 0, AdjoinRoot (E i)
    have : Subsingleton A0 := inferInstance
    have : Subsingleton (A0 × Module.Dual L A0) := inferInstance
    have hiso : IsIso (dpLocalModelToSpec L A0 0) := by
      refine Scheme.isIso_of_forall_spec_bijective _ fun B ↦ ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
      · obtain ⟨φ, hφ⟩ := Spec.map_surjective (a ≫ dpLocalModelToSpec L A0 0)
        let _ : Algebra L B := φ.hom.toAlgebra
        have ha : a ≫ dpLocalModelToSpec L A0 0 = Spec.map (CommRingCat.ofHom (algebraMap L B)) := by
          rw [← hφ, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
        have hb : b ≫ dpLocalModelToSpec L A0 0 = Spec.map (CommRingCat.ofHom (algebraMap L B)) :=
          hab.symm.trans ha
        let e := Module.Grassmannian.schemeIdealLocusHomEquiv
          (dpPointIdeal (R := L) (A := A0) (g := 0)) dpPointIdeal_map B
        have : Unique (Module.Grassmannian B (B ⊗[L] (A0 × Module.Dual L A0)) 0) :=
          Module.Grassmannian.uniqueZero
        have heq : e.symm ⟨a, ha⟩ = e.symm ⟨b, hb⟩ :=
          Subtype.ext (Subsingleton.elim _ _)
        have heq' := congrArg (fun x ↦ (e x).val) heq
        simp only [Equiv.apply_symm_apply] at heq'
        exact heq'
      · obtain ⟨φ, rfl⟩ := Spec.map_surjective a
        let _ : Algebra L B := φ.hom.toAlgebra
        have ha : Spec.map φ = Spec.map (CommRingCat.ofHom (algebraMap L B)) := by
          rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
        have : Subsingleton (B ⊗[L] (A0 × Module.Dual L A0)) := inferInstance
        let N : Module.Grassmannian B (B ⊗[L] (A0 × Module.Dual L A0)) 0 :=
          Module.Grassmannian.ofSurjective (0 : B ⊗[L] (A0 × Module.Dual L A0) →ₗ[B] Fin 0 → B)
            (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩) (Module.rankAtStalk_fin_fun 0)
        have hN : dpPointIdeal N = ⊥ := by
          rw [dpPointIdeal, sup_eq_bot_iff, iSup_eq_bot,
            Module.Grassmannian.isotropicLocus_eq_bot_iff]
          simp_rw [Module.Grassmannian.stableLocus_eq_bot_iff]
          refine ⟨fun u _ v _ ↦ by rw [Subsingleton.elim v 0, map_zero, LinearMap.zero_apply],
            fun c ↦ ?_⟩
          rw [Module.End.mem_invtSubmodule]
          intro z _
          rw [Subsingleton.elim z 0]
          exact zero_mem _
        let e := Module.Grassmannian.schemeIdealLocusHomEquiv
          (dpPointIdeal (R := L) (A := A0) (g := 0)) dpPointIdeal_map B
        exact ⟨(e ⟨N, hN⟩).val, (e ⟨N, hN⟩).property.trans ha.symm⟩
    exact inferInstance
  | n + 1, E, hm, hs => by
    let A1 := AdjoinRoot (E 0)
    let A2 := ∀ i : Fin n, AdjoinRoot (E i.succ)
    let eprod : (∀ i : Fin (n + 1), AdjoinRoot (E i)) ≃ₐ[L] A1 × A2 :=
      { toFun f := (f 0, fun i ↦ f i.succ)
        invFun p := Fin.cons p.1 p.2
        left_inv f := by ext i; refine Fin.cases rfl (fun j ↦ rfl) i
        right_inv p := by ext <;> simp
        map_mul' f g := rfl
        map_add' f g := rfl
        commutes' r := rfl }
    let _ (i : Fin n) : Module.Finite L (AdjoinRoot (E i.succ)) :=
      (AdjoinRoot.powerBasis (hm i.succ).ne_zero).finite
    have : Module.Finite L A1 := (AdjoinRoot.powerBasis (hm 0).ne_zero).finite
    have : Module.Free L A1 := Module.Free.of_divisionRing L A1
    have : Module.Finite L A2 := Module.Finite.pi
    have : Module.Free L A2 := Module.Free.pi _ _
    have hfr1 : Module.finrank L A1 = (E 0).natDegree := (AdjoinRoot.powerBasis (hm 0).ne_zero).finrank
    have hfr2 : Module.finrank L A2 = ∑ i : Fin n, (E i.succ).natDegree := by
      rw [Module.finrank_pi_fintype]
      exact Finset.sum_congr rfl fun i _ ↦ (AdjoinRoot.powerBasis (hm i.succ).ne_zero).finrank
    obtain ⟨iso1, hiso1⟩ := exists_iso_dpLocalModel_of_algEquiv eprod (∑ i, (E i).natDegree)
    have hsum : (∑ i : Fin (n + 1), (E i).natDegree) =
        (E 0).natDegree + ∑ i : Fin n, (E i.succ).natDegree := Fin.sum_univ_succ _
    obtain ⟨iso2, hiso2⟩ := exists_iso_dpLocalModel_prod (R := L) (A₁ := A1) (A₂ := A2)
      (E 0).natDegree (∑ i : Fin n, (E i.succ).natDegree) hfr1 hfr2
    have hs1 : Smooth (dpLocalModelToSpec L A1 (E 0).natDegree) :=
      smooth_dpLocalModel_adjoinRoot_of_separable (hm 0) rfl (hs 0)
    have hs2 : Smooth (dpLocalModelToSpec L A2 (∑ i : Fin n, (E i.succ).natDegree)) :=
      smooth_dpLocalModel_pi_of_separable n (fun i ↦ E i.succ) (fun i ↦ hm i.succ)
        (fun i ↦ hs i.succ)
    have : Smooth (pullback.fst (dpLocalModelToSpec L A1 (E 0).natDegree)
        (dpLocalModelToSpec L A2 (∑ i : Fin n, (E i.succ).natDegree)) ≫
        dpLocalModelToSpec L A1 (E 0).natDegree) := by
      rw [pullback.condition]; infer_instance
    have h12 : Smooth (iso2.hom ≫ pullback.fst _ _ ≫ dpLocalModelToSpec L A1 (E 0).natDegree) :=
      inferInstance
    rw [hiso2] at h12
    have h12' : Smooth (dpLocalModelToSpec L (A1 × A2) (∑ i, (E i).natDegree)) := hsum ▸ h12
    have : Smooth (iso1.hom ≫ dpLocalModelToSpec L (A1 × A2) (∑ i, (E i).natDegree)) :=
      inferInstance
    rwa [hiso1] at this

theorem isNormalScheme_DPLocalModel_aux (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] :
    IsNormalScheme (DPLocalModel F p) := by
  classical
  have := isCohenMacaulay_DPLocalModel F p
  have := flat_DPLocalModel F p
  refine isNormalScheme_iff_forall_affineOpens.mpr fun U ↦ ?_
  have hcm := U.property.isCohenMacaulay
  let B := Γ(DPLocalModel F p, U)
  have : IsNoetherianRing B := hcm.1
  have hS2 : Module.SatisfiesSerreS 2 B B :=
    TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp hcm 2
  let _ : Algebra ℤ_[p] B := (DPLocalModelToSpec F p).sectionsAlgebra U.val
  have hBflat : Module.Flat ℤ_[p] B := by
    have hf := (HasRingHomProperty.iff_appLE (P := @Flat)).mp
      ‹Flat (DPLocalModelToSpec F p)› ⟨⊤, isAffineOpen_top _⟩ U le_top
    rw [← RingHom.flat_algebraMap_iff, Scheme.Hom.algebraMap_sections]
    exact (RingHom.Flat.respectsIso.cancel_left_isIso _ _).mpr hf
  have hR1 : Ring.SatisfiesSerreR 1 B := by
    refine Ring.satisfiesSerreR_iff.2 fun q _ hq ↦ ?_
    by_cases hmem : algebraMap ℤ_[p] B (p : ℤ_[p]) ∈ q
    · refine isRegularLocalRing_of_mem_uniformizer_of_isField_quot
        (PadicInt.irreducible_p (p := p)) q hq hmem fun q₀ hq₀ hq₀0 ↦ ?_
      let I0 : Ideal B := Ideal.span {algebraMap ℤ_[p] B (p : ℤ_[p])}
      let B0 := B ⧸ I0
      have hI0 : I0 = (IsLocalRing.maximalIdeal ℤ_[p]).map (algebraMap ℤ_[p] B) := by
        have hm : IsLocalRing.maximalIdeal ℤ_[p] = Ideal.span {(p : ℤ_[p])} :=
          (IsLocalRing.eq_maximalIdeal (((Ideal.span_singleton_prime
            (PadicInt.irreducible_p (p := p)).ne_zero).mpr
            (PadicInt.prime_p (p := p))).isMaximal
            (Ideal.span_singleton_eq_bot.not.mpr
              (PadicInt.irreducible_p (p := p)).ne_zero))).symm
        rw [hm, Ideal.map_span, Set.image_singleton]
      let _ : Algebra ℤ_[p] (ZMod p) := PadicInt.toZMod.toAlgebra
      have hZMod : (IsLocalRing.ResidueField ℤ_[p]) ≃ₐ[ℤ_[p]] ZMod p :=
        AlgEquiv.ofRingEquiv (f := (Ideal.quotEquivOfEq (PadicInt.ker_toZMod (p := p)).symm).trans
          (RingHom.quotientKerEquivOfSurjective (f := PadicInt.toZMod)
            (ZMod.ringHom_surjective PadicInt.toZMod))) fun _ ↦ rfl
      let eB0 : B0 ≃+* ZMod p ⊗[ℤ_[p]] B :=
        (Ideal.quotEquivOfEq hI0).trans
          ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor B
            (IsLocalRing.maximalIdeal ℤ_[p])).toRingEquiv.trans
            (Algebra.TensorProduct.congr hZMod (AlgEquiv.refl)).toRingEquiv)
      let f0 := Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] (ZMod p)))
      let hiso0 : Spec (.of B0) ≅ pullback (U.property.fromSpec ≫ DPLocalModelToSpec F p) f0 := by
        refine (Scheme.Spec.mapIso eB0.toCommRingCatIso.op).symm ≪≫ ?_
        rw [(DPLocalModelToSpec F p).fromSpec_toSpec U.property]
        exact (pullbackSpecIso ℤ_[p] (ZMod p) B).symm ≪≫ pullbackSymmetry _ _
      let j : pullback (U.property.fromSpec ≫ DPLocalModelToSpec F p) f0 ⟶
          pullback (DPLocalModelToSpec F p) f0 :=
        pullback.map _ _ _ _ U.property.fromSpec (𝟙 _) (𝟙 _) (by simp) (by simp)
      have hpb : IsPullback j (pullback.fst (U.property.fromSpec ≫ DPLocalModelToSpec F p) f0)
          (pullback.fst (DPLocalModelToSpec F p) f0) U.property.fromSpec := by
        refine IsPullback.of_right ?_ (by simp [j])
          (IsPullback.of_hasPullback (DPLocalModelToSpec F p) f0).flip
        simpa [j] using (IsPullback.of_hasPullback (U.property.fromSpec ≫ DPLocalModelToSpec F p) f0).flip
      have : IsOpenImmersion U.property.fromSpec := U.property.isOpenImmersion_fromSpec
      have hj : IsOpenImmersion j := MorphismProperty.of_isPullback hpb.flip inferInstance
      obtain ⟨fb, hpb_b⟩ := exists_isPullback_dpLocalModel_baseChange (R := ℤ_[p]) (R' := ZMod p)
        (A := ℤ_[p] ⊗[ℤ] 𝓞 F) (Module.finrank ℚ F)
      let eAlg : (ZMod p ⊗[ℤ_[p]] (ℤ_[p] ⊗[ℤ] 𝓞 F)) ≃ₐ[ZMod p] ZMod p ⊗[ℤ] 𝓞 F :=
        Algebra.TensorProduct.cancelBaseChange ℤ ℤ_[p] (ZMod p) (ZMod p) (𝓞 F)
      obtain ⟨isoSF, _⟩ := exists_iso_dpLocalModel_of_algEquiv eAlg (Module.finrank ℚ F)
      have hnormSF : IsNormalScheme (DPLocalModelSpecialFiber F p) :=
        isNormalScheme_DPLocalModelSpecialFiber F p
      have hnorm_pb : IsNormalScheme (pullback (DPLocalModelToSpec F p) f0) :=
        .of_isOpenImmersion (hpb_b.isoPullback.inv ≫ isoSF.hom)
      have hnorm_B0 : IsNormalScheme (Spec (.of B0)) :=
        .of_isOpenImmersion (hiso0.hom ≫ j)
      have : IsDomain (Localization.AtPrime q₀) :=
        ((isNormalScheme_Spec_iff_forall_localization (.of B0)).mp hnorm_B0 q₀).1
      have : Ring.KrullDimLE 0 (Localization.AtPrime q₀) := Ring.krullDimLE_iff.mpr <| by
        rw [IsLocalization.AtPrime.ringKrullDim_eq_height q₀, hq₀0]; rfl
      exact Ring.KrullDimLE.isField_of_isReduced
    · obtain ⟨W, _, _, _, _, _, _, _, ι, _, E, ⟨eW⟩, hdeg⟩ :=
        exists_unramified_eisenstein_splitting F p
      let L := FractionRing W
      have : CharZero W := by
        have hinj : Function.Injective (algebraMap ℤ_[p] W) :=
          FaithfulSMul.algebraMap_injective ℤ_[p] W
        exact ⟨fun a b hab ↦ Nat.cast_injective (hinj (by simpa using hab))⟩
      have : CharZero L := IsFractionRing.charZero W
      let EL : Fin (Fintype.card ι) → Polynomial L := fun i ↦
        (E ((Fintype.equivFin ι).symm i)).poly.map (algebraMap W L)
      have hELm (i) : (EL i).Monic := (E _).monic.map _
      have hELs (i) : (EL i).Separable := by
        have hirrW : Irreducible (E ((Fintype.equivFin ι).symm i)).poly :=
          (E _).eisenstein.irreducible inferInstance (E _).monic.isPrimitive (E _).pos_deg
        have := UniqueFactorizationMonoid.toGCDMonoid W
        have hirrL : Irreducible (EL i) :=
          ((E _).monic.isPrimitive.irreducible_iff_irreducible_map_fraction_map).mp hirrW
        exact hirrL.separable
      have hsm_pi : Smooth (dpLocalModelToSpec L (∀ i, AdjoinRoot (EL i)) (∑ i, (EL i).natDegree)) :=
        smooth_dpLocalModel_pi_of_separable (Fintype.card ι) EL hELm hELs
      have hinjL : Function.Injective (algebraMap ℤ_[p] L) := by
        rw [IsScalarTower.algebraMap_eq ℤ_[p] W L]
        exact (IsFractionRing.injective W L).comp (FaithfulSMul.algebraMap_injective ℤ_[p] W)
      have hflatL : Module.Flat ℤ_[p] L := Module.Flat.trans ℤ_[p] W L
      let gL := Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] L))
      have hgL : Flat gL := (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
        (RingHom.flat_algebraMap_iff.mpr hflatL)
      obtain ⟨fL, hpbL⟩ := exists_isPullback_dpLocalModel_baseChange (R := ℤ_[p]) (R' := L)
        (A := ℤ_[p] ⊗[ℤ] 𝓞 F) (Module.finrank ℚ F)
      let eL1 : (L ⊗[ℤ_[p]] (ℤ_[p] ⊗[ℤ] 𝓞 F)) ≃ₐ[L] L ⊗[W] (W ⊗[ℤ] 𝓞 F) :=
        (Algebra.TensorProduct.cancelBaseChange ℤ ℤ_[p] L L (𝓞 F)).trans
          (Algebra.TensorProduct.cancelBaseChange ℤ W L L (𝓞 F)).symm
      let eL2 : L ⊗[W] (W ⊗[ℤ] 𝓞 F) ≃ₐ[L] L ⊗[W] (∀ i : ι, AdjoinRoot (E i).poly) :=
        Algebra.TensorProduct.congr AlgEquiv.refl eW
      let eL3 : L ⊗[W] (∀ i : ι, AdjoinRoot (E i).poly) ≃ₐ[L]
          ∀ i : ι, L ⊗[W] AdjoinRoot (E i).poly :=
        Algebra.TensorProduct.piRight W L L (fun i ↦ AdjoinRoot (E i).poly)
      let eL4 : (∀ i : ι, L ⊗[W] AdjoinRoot (E i).poly) ≃ₐ[L]
          ∀ i : Fin (Fintype.card ι), AdjoinRoot (EL i) :=
        (AlgEquiv.piCongrLeft' L (fun i ↦ L ⊗[W] AdjoinRoot (E i).poly)
          (Fintype.equivFin ι)).trans
          (AlgEquiv.piCongrRight fun i ↦ (algEquiv_tensor_adjoinRoot (R' := L) _).some)
      let eL : (L ⊗[ℤ_[p]] (ℤ_[p] ⊗[ℤ] 𝓞 F)) ≃ₐ[L]
          ∀ i : Fin (Fintype.card ι), AdjoinRoot (EL i) :=
        eL1.trans (eL2.trans (eL3.trans eL4))
      have hdegL : (∑ i : Fin (Fintype.card ι), (EL i).natDegree) = Module.finrank ℚ F := by
        rw [← hdeg]
        refine (Finset.sum_equiv (Fintype.equivFin ι).symm (by simp) fun i _ ↦ ?_).trans rfl
        exact (E _).monic.natDegree_map _
      obtain ⟨isoL, hisoL⟩ := exists_iso_dpLocalModel_of_algEquiv eL (Module.finrank ℚ F)
      have hsm_pi' : Smooth (dpLocalModelToSpec L (∀ i, AdjoinRoot (EL i)) (Module.finrank ℚ F)) :=
        hdegL ▸ hsm_pi
      have hsm_base : Smooth (dpLocalModelToSpec L (L ⊗[ℤ_[p]] (ℤ_[p] ⊗[ℤ] 𝓞 F))
          (Module.finrank ℚ F)) := by
        rw [← hisoL]; exact inferInstance
      have hsm_pb : Smooth (pullback.snd (DPLocalModelToSpec F p) gL) := by
        have hcomp : hpbL.isoPullback.hom ≫ pullback.snd (DPLocalModelToSpec F p) gL =
            dpLocalModelToSpec L _ (Module.finrank ℚ F) :=
          hpbL.isoPullback_hom_snd
        have h1 : Smooth (hpbL.isoPullback.hom ≫ pullback.snd (DPLocalModelToSpec F p) gL) := by
          rw [hcomp]; exact hsm_base
        have h2 : Smooth (hpbL.isoPullback.inv ≫ hpbL.isoPullback.hom ≫
            pullback.snd (DPLocalModelToSpec F p) gL) := inferInstance
        rwa [Iso.inv_hom_id_assoc] at h2
      let y := U.property.fromSpec ⟨q, inferInstance⟩
      have hyU : y ∈ (U : (DPLocalModel F p).Opens) := U.property.range_fromSpec.le ⟨⟨q, inferInstance⟩, rfl⟩
      have hrange : y ∈ Set.range (pullback.fst (DPLocalModelToSpec F p) gL) := by
        rw [Scheme.Pullback.range_fst, Set.mem_preimage]
        let s := DPLocalModelToSpec F p y
        have hs_bot : s.asIdeal = ⊥ := by
          have hp_notMem : (p : ℤ_[p]) ∉ s.asIdeal := by
            have heq : (U.property.fromSpec ≫ DPLocalModelToSpec F p) ⟨q, inferInstance⟩ = s := rfl
            rw [(DPLocalModelToSpec F p).fromSpec_toSpec U.property] at heq
            intro hp
            apply hmem
            rw [← heq] at hp
            exact hp
          rw [eq_bot_iff]
          intro a ha
          by_contra ha0
          obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
            ha0 (PadicInt.irreducible_p (p := p))
          have hpn : (p : ℤ_[p]) ^ n ∈ s.asIdeal := by
            simpa [← mul_assoc] using s.asIdeal.mul_mem_left (u⁻¹ : ℤ_[p]ˣ) ha
          rcases n with _ | n
          · simp only [pow_zero] at hpn; exact s.isPrime.one_notMem hpn
          · exact hp_notMem (s.isPrime.mem_of_pow_mem (n + 1) hpn)
        refine ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
        rw [hs_bot]
        exact (RingHom.ker_eq_comap_bot _).symm.trans ((RingHom.injective_iff_ker_eq_bot _).mp hinjL)
      obtain ⟨z, hz⟩ := hrange
      have hreg_z : IsRegularLocalRing ((pullback (DPLocalModelToSpec F p) gL).presheaf.stalk z) :=
        TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth
          (pullback.snd (DPLocalModelToSpec F p) gL) z
      have hreg_y : IsRegularLocalRing ((DPLocalModel F p).presheaf.stalk y) := by
        rw [← hz]
        exact (pullback.fst (DPLocalModelToSpec F p) gL).isRegularLocalRing_stalk_of_flat z
      let _ := TopCat.Presheaf.algebra_section_stalk (DPLocalModel F p).presheaf ⟨y, hyU⟩
      have hp : U.property.primeIdealOf ⟨y, hyU⟩ = ⟨q, inferInstance⟩ :=
        U.property.isOpenImmersion_fromSpec.base_open.injective (U.property.fromSpec_primeIdealOf _)
      have : IsLocalization.AtPrime ((DPLocalModel F p).presheaf.stalk y) q := by
        simpa [hp] using U.property.isLocalization_stalk ⟨y, hyU⟩
      exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv q.primeCompl
        ((DPLocalModel F p).presheaf.stalk y) (Localization.AtPrime q)).toRingEquiv
  exact (isNormalScheme_Spec_iff_forall_localization _).mpr
    (TauCeti.forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two.mpr
      ⟨hR1, hS2⟩)

end Lib.HilbertModularForms.Geometry.DelignePappas
