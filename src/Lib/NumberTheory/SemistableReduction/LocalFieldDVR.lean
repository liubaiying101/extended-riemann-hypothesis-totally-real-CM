module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
public import TauCeti.NumberTheory.LocalField.Henselian
public import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Maximal
public import TauCeti.NumberTheory.LocalField.Unramified.ResidueField
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.IdealCompletion
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.Henselian.Strict
public import TauCeti.RingTheory.StrictHenselization.DiscreteValuationRing
public import TauCeti.RingTheory.StrictHenselization.Lift
public import TauCeti.RingTheory.StrictHenselization.ResidueField
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Local Field and Strict Henselization Bridge for Complete DVRs
Bridge from complete DVRs `V` with finite residue field to `adicCompletion`, `maximalUnramifiedExtension`,
`strictHenselizationDVR V`, `inertiaSubgroup`, and `IsArithFrobeniusLift`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsLocalRing Polynomial ValuativeRel
open TauCeti TauCeti.MaxUnramifiedCompletion Lib.HilbertModularForms.Geometry.Engine

namespace Lib.NumberTheory.SemistableReduction

/-! ### 1. Adic completion of a complete DVR -/

section CompleteDVR

variable (V : Type*) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]

/-- The unique height-one prime ideal of a DVR `V`, given by its maximal ideal. -/
def dvrMaximalHeightOne : HeightOneSpectrum V where
  asIdeal := maximalIdeal V
  isPrime := (maximalIdeal.isMaximal V).isPrime
  ne_bot := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
    rw [hϖ.maximalIdeal_eq]; exact mt Ideal.span_singleton_eq_bot.mp hϖ.ne_zero

@[simp] theorem dvrMaximalHeightOne_asIdeal : (dvrMaximalHeightOne V).asIdeal = maximalIdeal V := rfl

/-- The adic completion `(dvrMaximalHeightOne V).adicCompletion E`. -/
abbrev adicField (E : Type*) [Field E] [Algebra V E] [IsFractionRing V E] := (dvrMaximalHeightOne V).adicCompletion E

variable (E : Type*) [Field E] [Algebra V E] [IsFractionRing V E] [IsAdicComplete (maximalIdeal V) V]

/-- `V` is isomorphic as a `V`-algebra to `(dvrMaximalHeightOne V).adicCompletionIntegers E`. -/
def adicCompletionIntegersAlgEquivOfCompleteDVR : V ≃ₐ[V] (dvrMaximalHeightOne V).adicCompletionIntegers E :=
  have : IsAdicComplete (dvrMaximalHeightOne V).asIdeal V := by rwa [dvrMaximalHeightOne_asIdeal]
  (AdicCompletion.ofAlgEquiv (dvrMaximalHeightOne V).asIdeal).trans ((dvrMaximalHeightOne V).adicCompletionAsIdealAlgEquivIntegers E)

theorem adicCompletionIntegersAlgEquivOfCompleteDVR_apply (a : V) :
    adicCompletionIntegersAlgEquivOfCompleteDVR V E a = algebraMap V ((dvrMaximalHeightOne V).adicCompletionIntegers E) a :=
  (adicCompletionIntegersAlgEquivOfCompleteDVR V E).commutes a

/-- `E` is canonically isomorphic to `adicField V E`. -/
def equivAdicCompletionOfCompleteDVR : E ≃+* adicField V E :=
  IsFractionRing.ringEquivOfRingEquiv (adicCompletionIntegersAlgEquivOfCompleteDVR V E).toRingEquiv

@[simp] theorem equivAdicCompletionOfCompleteDVR_eq_algebraMap (x : E) :
    equivAdicCompletionOfCompleteDVR V E x = algebraMap E (adicField V E) x :=
  RingHom.congr_fun (IsFractionRing.ringHom_ext (A := V) (f1 := (equivAdicCompletionOfCompleteDVR V E).toRingHom)
    (f2 := algebraMap E (adicField V E)) fun a ↦ by simp [equivAdicCompletionOfCompleteDVR,
      adicCompletionIntegersAlgEquivOfCompleteDVR_apply, HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers]) x

/-- Packaged local-field identifications for a complete DVR `V` with fraction field `E`. -/
structure LocalFieldEquiv (V E : Type*) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V] [Field E] [Algebra V E] [IsFractionRing V E] where
  eK : E ≃+* adicField V E
  eO : V ≃+* 𝒪[adicField V E]
  eRes : IsLocalRing.ResidueField V ≃+* 𝓀[adicField V E]
  eK_algebraMap : ∀ a : V, eK (algebraMap V E a) = algebraMap V (adicField V E) a
  coe_eO : ∀ a : V, ((eO a : 𝒪[adicField V E]) : adicField V E) = eK (algebraMap V E a)
  eRes_residue : ∀ a : V, eRes (IsLocalRing.residue V a) = IsLocalRing.residue 𝒪[adicField V E] (eO a)

/-- Constructs `LocalFieldEquiv V E`, identifying `E`, `V`, and `ResidueField V` with `K`, `𝒪[K]`, and `𝓀[K]`. -/
def localFieldEquiv : LocalFieldEquiv V E where
  eK := equivAdicCompletionOfCompleteDVR V E
  eO := (adicCompletionIntegersAlgEquivOfCompleteDVR V E).toRingEquiv.trans ((dvrMaximalHeightOne V).integerEquivAdicCompletionIntegers (K := E)).symm
  eRes := (dvrMaximalHeightOne V).residueFieldEquivAdicCompletion (K := E)
  eK_algebraMap a := by rw [equivAdicCompletionOfCompleteDVR_eq_algebraMap, ← IsScalarTower.algebraMap_apply V E (adicField V E)]
  coe_eO a := by simp [RingEquiv.trans_apply, adicCompletionIntegersAlgEquivOfCompleteDVR_apply,
    HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers]
  eRes_residue a := by
    change (dvrMaximalHeightOne V).residueFieldEquivAdicCompletion (K := E) (Ideal.Quotient.mk (dvrMaximalHeightOne V).asIdeal a) = _
    rw [HeightOneSpectrum.residueFieldEquivAdicCompletion_apply_mk]
    exact congrArg (IsLocalRing.residue _) (Subtype.ext <| by simp [RingEquiv.trans_apply, adicCompletionIntegersAlgEquivOfCompleteDVR_apply,
      HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]; rfl)

theorem natCard_residueField_adicCompletion [Finite (IsLocalRing.ResidueField V)] :
    Nat.card 𝓀[adicField V E] = Nat.card (IsLocalRing.ResidueField V) :=
  (Nat.card_congr (localFieldEquiv V E).eRes.toEquiv).symm

theorem ringChar_residueField_adicCompletion [Finite (IsLocalRing.ResidueField V)] :
    ringChar 𝓀[adicField V E] = ringChar (IsLocalRing.ResidueField V) :=
  Nat.dvd_antisymm ((ringChar.spec _ _).mp <| by rw [← map_natCast (localFieldEquiv V E).eRes, (ringChar.spec _ _).mpr dvd_rfl, map_zero])
    ((ringChar.spec _ _).mp <| (localFieldEquiv V E).eRes.injective (by rw [map_natCast, (ringChar.spec _ _).mpr dvd_rfl, map_zero]))

end CompleteDVR

/-! ### 2. Strict henselization and the maximal unramified extension -/

section StrictHenselization

variable (V E : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Finite (IsLocalRing.ResidueField V)] [IsAdicComplete (maximalIdeal V) V]
  [Field E] [Algebra V E] [IsFractionRing V E]

/-- `V ⧸ (dvrMaximalHeightOne V).asIdeal` is `ResidueField V`, hence finite. -/
instance instFiniteQuotientDVRMaximal : Finite (V ⧸ (dvrMaximalHeightOne V).asIdeal) :=
  inferInstanceAs (Finite (IsLocalRing.ResidueField V))

lemma isLocalHom_toAlgClosureRes (V : Type) [CommRing V] [IsLocalRing V] :
    letI : Algebra V (AlgebraicClosure (IsLocalRing.ResidueField V)) := Algebra.compHom _ (algebraMap V (IsLocalRing.ResidueField V))
    IsLocalHom (algebraMap V (AlgebraicClosure (IsLocalRing.ResidueField V))) := by
  let : Algebra V (AlgebraicClosure (IsLocalRing.ResidueField V)) := Algebra.compHom _ (algebraMap V (IsLocalRing.ResidueField V))
  exact ⟨fun a ha ↦ by_contra fun hnu ↦ ha.ne_zero (by
    change algebraMap (IsLocalRing.ResidueField V) _ (IsLocalRing.residue V a) = 0
    rw [(IsLocalRing.residue_eq_zero_iff a).mpr ((IsLocalRing.mem_maximalIdeal a).mpr hnu), map_zero])⟩

/-- `IsLocalRing.ResidueField (strictHenselizationDVR V)` is isomorphic to `AlgebraicClosure (IsLocalRing.ResidueField V)`. -/
def strictHenselizationResidueEquiv : IsLocalRing.ResidueField (strictHenselizationDVR V) ≃+* AlgebraicClosure (IsLocalRing.ResidueField V) :=
  let instAlg : Algebra V (AlgebraicClosure (IsLocalRing.ResidueField V)) := Algebra.compHom _ (algebraMap V (IsLocalRing.ResidueField V))
  let instTower : IsScalarTower V (IsLocalRing.ResidueField V) (AlgebraicClosure (IsLocalRing.ResidueField V)) :=
    ⟨fun r x y ↦ smul_assoc (algebraMap V (IsLocalRing.ResidueField V) r) x y⟩
  (@TauCeti.StrictHenselization.residueFieldEquiv V (AlgebraicClosure (IsLocalRing.ResidueField V)) _ _ _ instAlg _ instTower _).toRingEquiv

/-- Local injective embedding `strictHenselizationDVR V →+* 𝒪[K^{ur}]` extending `eO`. -/
def strictHenselizationToIntegerUnramified :
    { φ : strictHenselizationDVR V →+* 𝒪[Unramified (adicField V E)] // IsLocalHom φ ∧ Function.Injective φ ∧
      ∀ a : V, φ (algebraMap V (strictHenselizationDVR V) a) = algebraMap 𝒪[adicField V E] 𝒪[Unramified (adicField V E)] ((localFieldEquiv V E).eO a) } := by
  let : Algebra V (AlgebraicClosure (IsLocalRing.ResidueField V)) := Algebra.compHom _ (algebraMap V (IsLocalRing.ResidueField V))
  have : IsLocalHom (algebraMap V (AlgebraicClosure (IsLocalRing.ResidueField V))) := isLocalHom_toAlgClosureRes V
  have : HenselianLocalRing 𝒪[Unramified (adicField V E)] :=
    (TauCeti.integerRingEquivIntegralClosure (adicField V E) (Unramified (adicField V E))).symm.toRingHom.henselianLocalRing_of_surjective (RingEquiv.surjective _)
  let : Algebra V 𝒪[Unramified (adicField V E)] := RingHom.toAlgebra ((algebraMap 𝒪[adicField V E] 𝒪[Unramified (adicField V E)]).comp (localFieldEquiv V E).eO.toRingHom)
  let : Algebra (IsLocalRing.ResidueField V) 𝓀[Unramified (adicField V E)] := RingHom.toAlgebra ((algebraMap 𝓀[adicField V E] 𝓀[Unramified (adicField V E)]).comp (localFieldEquiv V E).eRes.toRingHom)
  let liftRes : AlgebraicClosure (IsLocalRing.ResidueField V) →ₐ[IsLocalRing.ResidueField V] 𝓀[Unramified (adicField V E)] := IsAlgClosed.lift
  let pointMap : AlgebraicClosure (IsLocalRing.ResidueField V) →ₐ[V] 𝓀[Unramified (adicField V E)] :=
    { liftRes.toRingHom with
      commutes' := fun a ↦ by
        change liftRes (algebraMap (IsLocalRing.ResidueField V) _ (IsLocalRing.residue V a)) =
          IsLocalRing.residue 𝒪[Unramified (adicField V E)] (algebraMap 𝒪[adicField V E] 𝒪[Unramified (adicField V E)] ((localFieldEquiv V E).eO a))
        rw [liftRes.commutes]; change algebraMap 𝓀[adicField V E] 𝓀[Unramified (adicField V E)] ((localFieldEquiv V E).eRes (IsLocalRing.residue V a)) = _
        rw [(localFieldEquiv V E).eRes_residue, ValuativeExtension.residueField_algebraMap_residue] }
  let φ : strictHenselizationDVR V →ₐ[V] 𝒪[Unramified (adicField V E)] := TauCeti.StrictHenselization.lift V (AlgebraicClosure (IsLocalRing.ResidueField V)) pointMap
  refine ⟨φ.toRingHom, ⟨fun a ha ↦ (TauCeti.StrictHenselization.isLocalHom_lift V pointMap).map_nonunit a ha⟩, ?_, fun a ↦ φ.commutes a⟩
  rw [RingHom.injective_iff_ker_eq_bot]; by_contra hker
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hmem : algebraMap V (strictHenselizationDVR V) ϖ ∈ RingHom.ker φ.toRingHom :=
    (IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime φ.toRingHom).isMaximal hker)).symm ▸
      (IsLocalRing.mem_maximalIdeal _).mpr (TauCeti.StrictHenselization.irreducible_algebraMap V (AlgebraicClosure (IsLocalRing.ResidueField V)) hϖ).not_isUnit
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ.commutes] at hmem
  exact hϖ.ne_zero ((localFieldEquiv V E).eO.injective <| by
    simpa using (FaithfulSMul.algebraMap_injective 𝒪[adicField V E] 𝒪[Unramified (adicField V E)]).eq_iff.mp (hmem.trans (map_zero _).symm))

/-- Canonical injective embedding `FractionRing (strictHenselizationDVR V) →+* AlgebraicClosure (adicField V E)`. -/
def strictHenselizationEmbMaximalUnramified : FractionRing (strictHenselizationDVR V) →+* AlgebraicClosure (adicField V E) :=
  IsFractionRing.lift (g := (algebraMap (Unramified (adicField V E)) _).comp ((algebraMap 𝒪[Unramified (adicField V E)] _).comp (strictHenselizationToIntegerUnramified V E).1))
    ((FaithfulSMul.algebraMap_injective (Unramified (adicField V E)) (AlgebraicClosure (adicField V E))).comp (Subtype.val_injective.comp (strictHenselizationToIntegerUnramified V E).2.2.1))

theorem strictHenselizationEmbMaximalUnramified_injective :
    Function.Injective (strictHenselizationEmbMaximalUnramified V E) :=
  (strictHenselizationEmbMaximalUnramified V E).injective

theorem strictHenselizationEmbMaximalUnramified_compat (a : V) :
    strictHenselizationEmbMaximalUnramified V E
        (algebraMap (strictHenselizationDVR V) (FractionRing (strictHenselizationDVR V)) (algebraMap V (strictHenselizationDVR V) a)) =
      algebraMap (adicField V E) (AlgebraicClosure (adicField V E)) ((localFieldEquiv V E).eK (algebraMap V E a)) := by
  unfold strictHenselizationEmbMaximalUnramified
  rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, RingHom.comp_apply,
    (strictHenselizationToIntegerUnramified V E).2.2.2 a, ← (localFieldEquiv V E).coe_eO a]; rfl

/-- The range of `strictHenselizationEmbMaximalUnramified V E` is `K^{ur}`. -/
theorem strictHenselizationEmbMaximalUnramified_range :
    Set.range (strictHenselizationEmbMaximalUnramified V E) =
      (maximalUnramifiedExtension (adicField V E) (AlgebraicClosure (adicField V E)) : Set (AlgebraicClosure (adicField V E))) := by
  classical
  set K := adicField V E; set ι := strictHenselizationEmbMaximalUnramified V E
  refine Set.Subset.antisymm ?_ ?_
  · let f : FractionRing (strictHenselizationDVR V) →+* Unramified K :=
      IsFractionRing.lift (g := (algebraMap 𝒪[Unramified K] (Unramified K)).comp (strictHenselizationToIntegerUnramified V E).1)
        (Subtype.val_injective.comp (strictHenselizationToIntegerUnramified V E).2.2.1)
    have hcomp : ι = (algebraMap (Unramified K) (AlgebraicClosure K)).comp f :=
      IsFractionRing.ringHom_ext (A := strictHenselizationDVR V) fun x ↦ by
        have hf : f (algebraMap (strictHenselizationDVR V) _ x) = _ := IsFractionRing.lift_algebraMap _ x
        unfold ι strictHenselizationEmbMaximalUnramified; rw [RingHom.comp_apply, hf, IsFractionRing.lift_algebraMap]; rfl
    rintro _ ⟨y, rfl⟩; rw [hcomp, RingHom.comp_apply]; exact (f y).property
  · let L : IntermediateField K (AlgebraicClosure K) :=
      { ι.fieldRange.toSubring with
        inv_mem' := fun {x} hx ↦ ι.fieldRange.inv_mem hx
        algebraMap_mem' := fun c ↦ by
          obtain ⟨x, rfl⟩ := (localFieldEquiv V E).eK.surjective c; obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective V x
          have hm (r : V) : algebraMap K (AlgebraicClosure K) ((localFieldEquiv V E).eK (algebraMap V E r)) ∈ ι.fieldRange :=
            ⟨_, strictHenselizationEmbMaximalUnramified_compat V E r⟩
          rw [map_div₀, map_div₀]; exact div_mem (hm a) (hm b) }
    have hsub : maximalUnramifiedExtension K (AlgebraicClosure K) ≤ L := by
      rw [maximalUnramifiedExtension_eq_adjoin, IntermediateField.adjoin_le_iff]
      intro x ⟨f, hf, hxf⟩; rw [natCard_residueField_adicCompletion V E] at hxf
      set q := Nat.card (IsLocalRing.ResidueField V); set N := q ^ f
      have hN1 : 1 < N := Nat.one_lt_pow hf Finite.one_lt_card; have hN0 : N ≠ 0 := by omega
      have hq0 : (q : IsLocalRing.ResidueField V) = 0 := by
        let _ := Fintype.ofFinite (IsLocalRing.ResidueField V)
        obtain ⟨d, _, hd⟩ := FiniteField.card (IsLocalRing.ResidueField V) (ringChar (IsLocalRing.ResidueField V))
        exact (ringChar.spec _ q).mpr (by rw [show q = Fintype.card (IsLocalRing.ResidueField V) from Nat.card_eq_fintype_card, hd]; exact dvd_pow_self _ d.pos.ne')
      let ksh := IsLocalRing.ResidueField (strictHenselizationDVR V)
      have hN_res : (N : ksh) = 0 := by
        simpa using congrArg ((strictHenselizationResidueEquiv V).symm.toRingHom.comp
          (algebraMap (IsLocalRing.ResidueField V) (AlgebraicClosure (IsLocalRing.ResidueField V)))) (by simp [N, hq0, hf] : (N : IsLocalRing.ResidueField V) = 0)
      have : IsAlgClosed ksh := IsAlgClosed.of_ringEquiv _ _ (strictHenselizationResidueEquiv V).symm
      let P : (strictHenselizationDVR V)[X] := X ^ N - X; let Pk : ksh[X] := P.map (IsLocalRing.residue (strictHenselizationDVR V))
      have hPk_eq : Pk = X ^ N - X := by simp [Pk, P]
      have hderiv : Pk.derivative = -1 := by rw [hPk_eq, derivative_sub, derivative_X_pow, derivative_X, hN_res, C_0, zero_mul, zero_sub]
      have hdeg_Pk : Pk.natDegree = N := by rw [hPk_eq, natDegree_sub_eq_left_of_natDegree_lt (by simpa using hN1), natDegree_X_pow]
      have hPk_ne : Pk ≠ 0 := fun h0 ↦ hN0 (by rw [← hdeg_Pk, h0, natDegree_zero])
      have hcard_roots : Pk.roots.toFinset.card = N := by
        rw [Multiset.toFinset_card_of_nodup (nodup_roots (⟨0, -1, by rw [hderiv]; ring⟩ : IsCoprime Pk Pk.derivative)),
          ← (IsAlgClosed.splits Pk).natDegree_eq_card_roots, hdeg_Pk]
      have : HenselianLocalRing (strictHenselizationDVR V) := by
        let : Algebra V (AlgebraicClosure (IsLocalRing.ResidueField V)) := Algebra.compHom _ (algebraMap V (IsLocalRing.ResidueField V))
        have : IsLocalHom (algebraMap V (AlgebraicClosure (IsLocalRing.ResidueField V))) := isLocalHom_toAlgClosureRes V
        exact inferInstanceAs (HenselianLocalRing (TauCeti.StrictHenselization.algebra V (AlgebraicClosure (IsLocalRing.ResidueField V))))
      have h_lift : ∀ r₀ : {r₀ // r₀ ∈ Pk.roots.toFinset},
          ∃ a : strictHenselizationDVR V, a ^ N = a ∧ IsLocalRing.residue (strictHenselizationDVR V) a = r₀.1 := by
        rintro ⟨r₀, hr₀⟩; obtain ⟨a₀, rfl⟩ := IsLocalRing.residue_surjective r₀
        have heval : P.eval a₀ ∈ maximalIdeal (strictHenselizationDVR V) := by
          rw [← IsLocalRing.residue_eq_zero_iff, ← eval_map_apply]; exact (mem_roots hPk_ne).mp (Multiset.mem_toFinset.mp hr₀)
        have hder : IsUnit (P.derivative.eval a₀) := by
          rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ← eval_map_apply, ← derivative_map]
          change Pk.derivative.eval _ ≠ 0; rw [hderiv, eval_neg, eval_one]; exact neg_ne_zero.mpr one_ne_zero
        obtain ⟨a, ha, ha_res⟩ := HenselianLocalRing.is_henselian P (monic_X_pow_sub (by simpa [degree_X] using hN1)) a₀ heval hder
        exact ⟨a, by simpa [P, sub_eq_zero] using ha, Ideal.Quotient.eq.mpr ha_res⟩
      choose liftRoot hlift_pow hlift_res using h_lift
      let liftMap : {r₀ // r₀ ∈ Pk.roots.toFinset} → AlgebraicClosure K := fun r₀ ↦ ι (algebraMap (strictHenselizationDVR V) _ (liftRoot r₀))
      have hlift_inj : Function.Injective liftMap := fun r₁ r₂ h ↦ Subtype.ext <|
        (hlift_res r₁).symm.trans (by rw [FaithfulSMul.algebraMap_injective (strictHenselizationDVR V) _ (ι.injective h), hlift_res r₂])
      let Q : (AlgebraicClosure K)[X] := X ^ N - X
      have hQdeg : Q.natDegree = N := by rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hN1), natDegree_X_pow]
      have hQne : Q ≠ 0 := fun h0 ↦ hN0 (by rw [← hQdeg, h0, natDegree_zero])
      have hSeq : Finset.univ.image liftMap = Q.roots.toFinset := Finset.eq_of_subset_of_card_le
        (fun y hy ↦ let ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp hy
          hr₀ ▸ (Multiset.mem_toFinset.mpr <| (mem_roots hQne).mpr <| by
            simpa [Q, liftMap, sub_eq_zero] using congrArg (fun z ↦ ι (algebraMap (strictHenselizationDVR V) _ z)) (hlift_pow r₀)))
        (by rw [Finset.card_image_of_injective _ hlift_inj, Finset.card_univ, Fintype.card_coe, hcard_roots]
            exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans_eq hQdeg))
      obtain ⟨r₀, _, hx⟩ := Finset.mem_image.mp (hSeq ▸ Multiset.mem_toFinset.mpr ((mem_roots hQne).mpr (by simpa [Q, sub_eq_zero] using hxf)))
      exact ⟨_, hx⟩
    exact fun x hx ↦ hsub hx

/-- `∃ ι : FractionRing (strictHenselizationDVR V) →+* AlgebraicClosure (adicField V E)` compatible with `eK` and with range `K^{ur}`. -/
theorem exists_strictHenselization_emb_maximalUnramified :
    ∃ ι : FractionRing (strictHenselizationDVR V) →+* AlgebraicClosure (adicField V E), Function.Injective ι ∧
      (∀ a : V, ι (algebraMap (strictHenselizationDVR V) _ (algebraMap V (strictHenselizationDVR V) a)) =
        algebraMap (adicField V E) (AlgebraicClosure (adicField V E)) ((localFieldEquiv V E).eK (algebraMap V E a))) ∧
      Set.range ι = (maximalUnramifiedExtension (adicField V E) (AlgebraicClosure (adicField V E)) :
        Set (AlgebraicClosure (adicField V E))) :=
  ⟨strictHenselizationEmbMaximalUnramified V E, strictHenselizationEmbMaximalUnramified_injective V E,
    strictHenselizationEmbMaximalUnramified_compat V E, strictHenselizationEmbMaximalUnramified_range V E⟩

/-- Ring isomorphism `FractionRing (strictHenselizationDVR V) ≃+* K^{ur}`. -/
def strictHenselizationFractionEquivMaximalUnramified :
    FractionRing (strictHenselizationDVR V) ≃+*
      maximalUnramifiedExtension (adicField V E) (AlgebraicClosure (adicField V E)) :=
  RingEquiv.ofBijective ({
      toFun := fun x ↦ ⟨strictHenselizationEmbMaximalUnramified V E x, (strictHenselizationEmbMaximalUnramified_range V E).subset ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y) } : FractionRing (strictHenselizationDVR V) →+* _)
    ⟨fun _ _ h ↦ strictHenselizationEmbMaximalUnramified_injective V E (congrArg Subtype.val h),
      fun ⟨_, hy⟩ ↦ let ⟨x, hx⟩ := (strictHenselizationEmbMaximalUnramified_range V E).superset hy; ⟨x, Subtype.ext hx⟩⟩

/-- Ring isomorphism `strictHenselizationDVR V ≃+* 𝒪[K^{ur}]`. -/
def strictHenselizationDVREquivIntegerMaximalUnramified :
    strictHenselizationDVR V ≃+* 𝒪[Unramified (adicField V E)] :=
  RingEquiv.ofBijective (strictHenselizationToIntegerUnramified V E).1
    ⟨(strictHenselizationToIntegerUnramified V E).2.2.1, fun x ↦ by
      set Vsh := strictHenselizationDVR V
      obtain ⟨y, hy⟩ := (strictHenselizationFractionEquivMaximalUnramified V E).surjective
        (algebraMap 𝒪[Unramified (adicField V E)] (Unramified (adicField V E)) x)
      have hy_val : strictHenselizationEmbMaximalUnramified V E y = (x : AlgebraicClosure (adicField V E)) := congrArg Subtype.val hy
      have h_eval (z : Vsh) : strictHenselizationEmbMaximalUnramified V E (algebraMap Vsh _ z) =
          (((strictHenselizationToIntegerUnramified V E).1 z : Unramified (adicField V E)) : AlgebraicClosure (adicField V E)) := by
        unfold strictHenselizationEmbMaximalUnramified; rw [IsFractionRing.lift_algebraMap]; rfl
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective Vsh y
      have hb0 : algebraMap Vsh (FractionRing Vsh) b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
      by_cases ha : a = 0
      · exact ⟨0, Subtype.ext (Subtype.ext (by rw [← h_eval, ← hy_val, ha, map_zero, zero_div]))⟩
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Vsh
      obtain ⟨m, ua, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
      obtain ⟨n, ub, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hb) hϖ
      have hfac (u v : Vshˣ) {k l : ℕ} (hkl : k ≤ l) : (u : Vsh) * ϖ ^ l = (v : Vsh) * ϖ ^ k * (↑(u * v⁻¹) * ϖ ^ (l - k)) := by
        rw [Units.val_mul, mul_assoc, mul_left_comm (ϖ ^ k), ← pow_add, Nat.add_sub_cancel' hkl,
          ← mul_assoc (v : Vsh), mul_left_comm (v : Vsh), ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      rcases le_or_gt n m with hnm | hmn
      · exact ⟨↑(ua * ub⁻¹) * ϖ ^ (m - n), Subtype.ext (Subtype.ext (by
          rw [← h_eval, ← hy_val, show algebraMap Vsh (FractionRing Vsh) (↑ua * ϖ ^ m) / algebraMap Vsh (FractionRing Vsh) (↑ub * ϖ ^ n) =
            algebraMap Vsh (FractionRing Vsh) (↑(ua * ub⁻¹) * ϖ ^ (m - n)) by rw [hfac ua ub hnm, map_mul, mul_div_cancel_left₀ _ hb0]]))⟩
      · exfalso; let c : Vsh := ↑(ub * ua⁻¹) * ϖ ^ (n - m)
        have hprod : x * (strictHenselizationToIntegerUnramified V E).1 c = 1 := Subtype.ext <| Subtype.ext <| by
          have := congrArg (strictHenselizationEmbMaximalUnramified V E) (show algebraMap Vsh (FractionRing Vsh) (↑ua * ϖ ^ m) /
            algebraMap Vsh (FractionRing Vsh) (↑ub * ϖ ^ n) * algebraMap Vsh (FractionRing Vsh) c = 1 by
              rw [div_mul_eq_mul_div, ← map_mul, ← hfac ub ua hmn.le, div_self hb0])
          rwa [map_mul, hy_val, h_eval, map_one] at this
        exact hϖ.not_isUnit (isUnit_of_dvd_unit ⟨↑(ub * ua⁻¹) * ϖ ^ (n - m - 1), by dsimp only [c]; rw [mul_left_comm ϖ, ← pow_succ', Nat.sub_add_cancel (by omega)]⟩
          (((strictHenselizationToIntegerUnramified V E).2.1.map_nonunit c) (isUnit_iff_exists_inv.mpr ⟨x, mul_comm x _ ▸ hprod⟩)))⟩

/-! ### 3. Inertia invariance and arithmetic Frobenius on the residue field -/

/-- Every `g ∈ TauCeti.inertiaSubgroup K` fixes `strictHenselizationEmbMaximalUnramified V E`. -/
theorem inertiaSubgroup_fixes_strictHenselization {g : Field.absoluteGaloisGroup (adicField V E)}
    (hg : g ∈ TauCeti.inertiaSubgroup (adicField V E)) (x : FractionRing (strictHenselizationDVR V)) :
    DFunLike.coe (F := Gal(AlgebraicClosure (adicField V E)/adicField V E)) g (strictHenselizationEmbMaximalUnramified V E x) =
      strictHenselizationEmbMaximalUnramified V E x :=
  TauCeti.mem_inertiaSubgroup_iff.mp hg _ ((strictHenselizationEmbMaximalUnramified_range V E).subset ⟨x, rfl⟩)

/-- `Field.absoluteGaloisGroup K` stabilizes the image of `FractionRing (strictHenselizationDVR V)`. -/
theorem absoluteGaloisGroup_stabilizes_strictHenselization (σ : Field.absoluteGaloisGroup (adicField V E))
    (x : FractionRing (strictHenselizationDVR V)) :
    DFunLike.coe (F := Gal(AlgebraicClosure (adicField V E)/adicField V E)) σ (strictHenselizationEmbMaximalUnramified V E x) ∈
      Set.range (strictHenselizationEmbMaximalUnramified V E) := by
  have hx := (strictHenselizationEmbMaximalUnramified_range V E).subset ⟨x, rfl⟩
  rw [strictHenselizationEmbMaximalUnramified_range V E, SetLike.mem_coe, ← TauCeti.restrictMaximalUnramifiedHom_coe_apply σ ⟨_, hx⟩]
  exact (TauCeti.restrictMaximalUnramifiedHom (adicField V E) σ ⟨_, hx⟩).property

/-- Induced action of `Field.absoluteGaloisGroup K` on `strictHenselizationDVR V`. -/
def galActionStrictHenselizationDVR (σ : Field.absoluteGaloisGroup (adicField V E)) :
    strictHenselizationDVR V ≃+* strictHenselizationDVR V :=
  let eV := strictHenselizationDVREquivIntegerMaximalUnramified V E
  let τO := (TauCeti.restrictMaximalUnramifiedHom (adicField V E) σ).integerAlgEquivOfMemInteger
    fun z ↦ by simp [Valuation.mem_integer_iff, (TauCeti.restrictMaximalUnramifiedHom (adicField V E) σ).valuation_eq]
  eV.trans (τO.toRingEquiv.trans eV.symm)

/-- On `IsLocalRing.ResidueField (strictHenselizationDVR V)`, any arithmetic Frobenius lift acts as `w ↦ w ^ q`. -/
theorem residueField_galActionStrictHenselizationDVR_of_isArithFrobeniusLift
    {σ : Field.absoluteGaloisGroup (adicField V E)} (hσ : TauCeti.IsArithFrobeniusLift (adicField V E) σ)
    (w : IsLocalRing.ResidueField (strictHenselizationDVR V)) :
    IsLocalRing.ResidueField.mapEquiv (galActionStrictHenselizationDVR V E σ) w = w ^ Nat.card (IsLocalRing.ResidueField V) := by
  let eV := strictHenselizationDVREquivIntegerMaximalUnramified V E; let eRes := IsLocalRing.ResidueField.mapEquiv eV
  let τ := TauCeti.restrictMaximalUnramifiedHom (adicField V E) σ
  let τO := τ.integerAlgEquivOfMemInteger fun z ↦ by simp [Valuation.mem_integer_iff, τ.valuation_eq]
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective w
  have hcongr : IsLocalRing.residue 𝒪[Unramified (adicField V E)] (τO (eV x)) =
      (IsLocalRing.residue 𝒪[Unramified (adicField V E)] (eV x)) ^ Nat.card (IsLocalRing.ResidueField V) := by
    rw [← natCard_residueField_adicCompletion V E, ← sub_eq_zero, ← map_pow, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, (Valuation.integer.integers (valuation (Unramified (adicField V E)))).isUnit_iff_valuation_eq_one]
    change ¬ valuation (Unramified (adicField V E)) ((τO (eV x) : Unramified (adicField V E)) - (eV x : Unramified (adicField V E)) ^ Nat.card 𝓀[adicField V E]) = 1
    rw [AlgEquiv.coe_integerAlgEquivOfMemInteger_apply, show τ = unramifiedFrobenius (adicField V E) from TauCeti.isArithFrobeniusLift_def.mp hσ]
    exact (unramifiedFrobenius_congr (eV x).property).ne
  have hres (z : strictHenselizationDVR V) : eRes (IsLocalRing.residue _ z) = IsLocalRing.residue 𝒪[Unramified (adicField V E)] (eV z) := by
    simp [eRes, IsLocalRing.ResidueField.mapEquiv_apply]
  have hlhs : IsLocalRing.ResidueField.mapEquiv (galActionStrictHenselizationDVR V E σ) (IsLocalRing.residue _ x) =
      eRes.symm (IsLocalRing.residue 𝒪[Unramified (adicField V E)] (τO (eV x))) := by
    simp only [galActionStrictHenselizationDVR, IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
    exact (eRes.symm_apply_eq.mpr (by simpa [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv] using (hres (eV.symm (τO (eV x)))).symm)).symm
  rw [hlhs, hcongr, map_pow, ← hres x, eRes.symm_apply_apply]

/-- Transported to `AlgebraicClosure (IsLocalRing.ResidueField V)`, any arithmetic Frobenius lift acts as `z ↦ z ^ q`. -/
theorem algClosure_galActionStrictHenselizationDVR_of_isArithFrobeniusLift
    {σ : Field.absoluteGaloisGroup (adicField V E)} (hσ : TauCeti.IsArithFrobeniusLift (adicField V E) σ)
    (z : AlgebraicClosure (IsLocalRing.ResidueField V)) :
    strictHenselizationResidueEquiv V (IsLocalRing.ResidueField.mapEquiv (galActionStrictHenselizationDVR V E σ)
      ((strictHenselizationResidueEquiv V).symm z)) = z ^ Nat.card (IsLocalRing.ResidueField V) := by
  rw [residueField_galActionStrictHenselizationDVR_of_isArithFrobeniusLift V E hσ, map_pow, RingEquiv.apply_symm_apply]

end StrictHenselization

end Lib.NumberTheory.SemistableReduction
