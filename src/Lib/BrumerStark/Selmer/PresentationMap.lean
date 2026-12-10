module

public import Lib.BrumerStark.Selmer.Defs
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Construction of the Finite-Unit Presentation and Subfield Restriction Maps

Map constructions supporting `Selmer.Presentation` (Dasgupta–Kakde (2023), eq. (31), Lemma 4.2,
Lemma 5.4):

* `smoothSUnits`, `mapSmoothSUnit`, `SelmerPresentationModule`, `selmerToPresentation`: the
  finite-unit presentation `Hom_ℤ(O_{H,S',T}^×, ℤ) / Y_{H, S' \ S}` and canonical restriction map.
* `smoothUnitsSubfieldIncl`, `selmerSubfieldRestrict`, `selmerSubfieldRestrictBaseChange`:
  canonical Galois-equivariant subfield restriction `Sel_S^T(H) → Sel_S^T(K)` and its base change
  `R ⊗_{ℤ[G_H]} Sel_S^T(H) →ₗ[R] R ⊗_{ℤ[G_K]} Sel_S^T(K)` for any Galois tower `F ⊆ K ⊆ H`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.NumberFieldArithmetic
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct nonZeroDivisors
  IsMulCommutative

namespace Lib.BrumerStark

section AlternatePresentationMap

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Smooth `S'`-units `O_{H,S',T}^× = {u ∈ H_T^× | ∀ w ∉ S'_H, ord_w(u) = 0}` (DK eq. (31)). -/
def smoothSUnits (S' T : Finset (HeightOneSpectrum (𝓞 F))) : Subgroup (smoothUnits F H T) where
  carrier := {u | ∀ w : HeightOneSpectrum (𝓞 H), w ∉ primesOverFinset F H S' → placeOrd w u.1 = 0}
  one_mem' _ _ := placeOrd_one _
  mul_mem' hu₁ hu₂ w hw := by
    change placeOrd w (_ * _) = 0; rw [placeOrd_mul, hu₁ w hw, hu₂ w hw, add_zero]
  inv_mem' {u} hu w hw := by
    have h := placeOrd_mul w u.1 u.1⁻¹
    have h1 : placeOrd w (u.1 * u.1⁻¹) = 0 := by rw [mul_inv_cancel]; exact placeOrd_one w
    rw [h1, hu w hw, zero_add] at h
    exact h.symm

/-- Galois automorphism `σ : Gal(H/F)` acting on `smoothSUnits F H S' T`. -/
def mapSmoothSUnit (S' T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H) :
    smoothSUnits F H S' T ≃* smoothSUnits F H S' T where
  toFun u := ⟨mapSmoothUnit T σ u.1, fun w hw ↦ by
    have h := placeOrd_actPlace σ (actPlace σ⁻¹ w) u.1.1
    rw [← actPlace_mul, mul_inv_cancel, actPlace_one] at h
    rw [show (mapSmoothUnit T σ u.1).1 = Units.map σ.toMonoidHom u.1.1 from rfl, h]
    exact u.2 _ fun hm ↦ hw ((actPlace_mem_primesOverFinset_iff σ⁻¹ S' w).mp hm)⟩
  invFun u := ⟨mapSmoothUnit T σ⁻¹ u.1, fun w hw ↦ by
    have h := placeOrd_actPlace σ⁻¹ (actPlace σ w) u.1.1
    rw [← actPlace_mul, inv_mul_cancel, actPlace_one] at h
    rw [show (mapSmoothUnit T σ⁻¹ u.1).1 = Units.map σ⁻¹.toMonoidHom u.1.1 from rfl, h]
    exact u.2 _ fun hm ↦ hw ((actPlace_mem_primesOverFinset_iff σ S' w).mp hm)⟩
  left_inv u := Subtype.ext (Subtype.ext (Units.ext (by simp [mapSmoothUnit])))
  right_inv u := Subtype.ext (Subtype.ext (Units.ext (by simp [mapSmoothUnit])))
  map_mul' _ _ := Subtype.ext (Subtype.ext (Units.ext (by simp [mapSmoothUnit])))

/-- Subgroup of divisor functionals on `smoothSUnits F H S' T` supported on `S'_H \ (S_H ∪ T_H)`. -/
def divisorFunctionalsOnSUnits (S S' T : Finset (HeightOneSpectrum (𝓞 F))) :
    AddSubgroup (Additive (smoothSUnits F H S' T) →+ ℤ) :=
  (divisorFunctionals F H S T).map
    ⟨⟨fun φ ↦ φ.comp (smoothSUnits F H S' T).subtype.toAdditive, by ext; simp⟩,
      fun _ _ ↦ by ext; simp⟩

/-- Carrier of the finite-unit Selmer presentation (DK eq. (31)). -/
abbrev SelmerPresentationCarrier (S S' T : Finset (HeightOneSpectrum (𝓞 F))) : Type :=
  (Additive (smoothSUnits F H S' T) →+ ℤ) ⧸ divisorFunctionalsOnSUnits F H S S' T

/-- Contragredient `G`-action on `Additive (smoothSUnits F H S' T) →+ ℤ`. -/
def rawSelmerPresAct (S' T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H) :
    (Additive (smoothSUnits F H S' T) →+ ℤ) →+ (Additive (smoothSUnits F H S' T) →+ ℤ) :=
  ⟨⟨fun φ ↦ φ.comp (MonoidHom.toAdditive (mapSmoothSUnit F H S' T σ⁻¹).toMonoidHom), by ext; simp⟩,
    fun _ _ ↦ by ext; simp⟩

lemma rawSelmerPresAct_mem_divisorFunctionalsOnSUnits
    (S S' T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H)
    {φ : Additive (smoothSUnits F H S' T) →+ ℤ}
    (hφ : φ ∈ divisorFunctionalsOnSUnits F H S S' T) :
    rawSelmerPresAct F H S' T σ φ ∈ divisorFunctionalsOnSUnits F H S S' T := by
  rcases hφ with ⟨ψ, hψ, rfl⟩
  exact ⟨rawSelmerAct F H T σ ψ, rawSelmerAct_mem_divisorFunctionals F H S T σ hψ,
    AddMonoidHom.ext fun _ ↦ rfl⟩

/-- Galois representation on `SelmerPresentationCarrier F H S S' T`. -/
def selmerPresentationRep (S S' T : Finset (HeightOneSpectrum (𝓞 F))) :
    Representation ℤ (H ≃ₐ[F] H) (SelmerPresentationCarrier F H S S' T) where
  toFun σ :=
    (QuotientAddGroup.map (divisorFunctionalsOnSUnits F H S S' T)
      (divisorFunctionalsOnSUnits F H S S' T) (rawSelmerPresAct F H S' T σ) fun _ h ↦
        AddSubgroup.mem_comap.mpr
          (rawSelmerPresAct_mem_divisorFunctionalsOnSUnits F H S S' T σ h)).toIntLinearMap
  map_one' := LinearMap.ext fun x ↦ by
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg QuotientAddGroup.mk (AddMonoidHom.ext fun u ↦
      congrArg φ (Additive.toMul.injective (Subtype.ext (Subtype.ext (Units.ext (by simp))))))
  map_mul' σ τ := LinearMap.ext fun x ↦ by
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg QuotientAddGroup.mk (AddMonoidHom.ext fun u ↦
      congrArg φ (Additive.toMul.injective (Subtype.ext (Subtype.ext (Units.ext (by
        simp [mapSmoothSUnit, mapSmoothUnit, mul_inv_rev]))))))

/-- The finite-unit Selmer presentation module `Hom_ℤ(O_{H,S',T}^×, ℤ) / Y_{H, S' \ S}`
as a `ℤ[Gal(H/F)]`-module (DK eq. (31)). -/
abbrev SelmerPresentationModule (S S' T : Finset (HeightOneSpectrum (𝓞 F))) : Type :=
  (selmerPresentationRep F H S S' T).asModule

/-- Canonical `ℤ[G]`-linear restriction map `Sel_S^T(H) → SelmerPresentationModule F H S S' T`. -/
def selmerToPresentation (S S' T : Finset (HeightOneSpectrum (𝓞 F))) :
    SelmerModule F H S T →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerPresentationModule F H S S' T := by
  let e₁ := (selmerRep F H S T).asModuleEquiv
  let e₂ := (selmerPresentationRep F H S S' T).asModuleEquiv
  let res : (Additive (smoothUnits F H T) →+ ℤ) →+ (Additive (smoothSUnits F H S' T) →+ ℤ) :=
    ⟨⟨fun φ ↦ φ.comp (smoothSUnits F H S' T).subtype.toAdditive, by ext; simp⟩,
      fun _ _ ↦ by ext; simp⟩
  let q : SelmerCarrier F H S T →+ SelmerPresentationCarrier F H S S' T :=
    QuotientAddGroup.map (divisorFunctionals F H S T) (divisorFunctionalsOnSUnits F H S S' T)
      res fun φ hφ ↦ ⟨φ, hφ, rfl⟩
  exact
    { toFun := fun x ↦ e₂.symm (q (e₁ x))
      map_add' := fun _ _ ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun r x ↦ by
        induction r using MonoidAlgebra.induction_on with
        | of g =>
          rw [RingHom.id_apply]
          apply e₂.injective
          rw [e₂.apply_symm_apply, Representation.asModuleEquiv_map_smul,
            MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul,
            Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul,
            e₂.apply_symm_apply]
          obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective (e₁ x)
          rw [← hφ]; rfl
        | add _ _ ha hb =>
          rw [RingHom.id_apply] at ha hb ⊢
          rw [add_smul, map_add, map_add, map_add, ha, hb, add_smul]
        | smul _ _ ha =>
          rw [RingHom.id_apply] at ha ⊢
          rw [smul_assoc, map_zsmul, map_zsmul, map_zsmul, ha, ← smul_assoc] }

end AlternatePresentationMap

section SubfieldDescentMap

variable (F K H : Type) [Field F] [NumberField F] [Field K] [NumberField K]
  [Field H] [NumberField H] [Algebra F K] [Algebra K H] [Algebra F H] [IsScalarTower F K H]

lemma rayIdealT_eq_map (T : Finset (HeightOneSpectrum (𝓞 F))) :
    rayIdealT F H T = Ideal.map (algebraMap (𝓞 K) (𝓞 H)) (rayIdealT F K T) := by
  classical
  change (∏ v ∈ T, rayIdeal F H v) = Ideal.map (algebraMap (𝓞 K) (𝓞 H)) (∏ v ∈ T, rayIdeal F K v)
  induction T using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top, Ideal.map_top]
  | insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.prod_insert hv, Ideal.map_mul, ← ih]
    congr 1; rw [rayIdeal, rayIdeal, Ideal.map_map]
    congr 1; exact IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 K) (𝓞 H)

lemma valuation_algebraMap_eq_pow (w : HeightOneSpectrum (𝓞 H)) (x : K) :
    w.valuation H (algebraMap K H x) =
      ((w.under (𝓞 K)).valuation K x) ^ ((w.under (𝓞 K)).asIdeal.ramificationIdx' w.asIdeal) := by
  have : FaithfulSMul (𝓞 K) (𝓞 H) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 H) K H
  rw [Ideal.ramificationIdx'_eq_ramificationIdx (w.under (𝓞 K)).asIdeal w.asIdeal
    (w.under (𝓞 K)).ne_bot]
  exact (HeightOneSpectrum.valuation_liesOver (K := K) H (w.under (𝓞 K)) w x).symm

lemma placeOrd_algebraMap (w : HeightOneSpectrum (𝓞 H)) (u : Kˣ) :
    placeOrd w (Units.map (algebraMap K H).toMonoidHom u) =
      (((w.under (𝓞 K)).asIdeal.ramificationIdx' w.asIdeal : ℕ) : ℤ) *
        placeOrd (w.under (𝓞 K)) u := by
  change -(w.valuation H (algebraMap K H (u : K))).log = _
  rw [valuation_algebraMap_eq_pow, WithZero.log_pow, placeOrd]; ring

/-- Inclusion `K_T^× →* H_T^×` for a tower of number fields `F ⊆ K ⊆ H`. -/
def smoothUnitsSubfieldIncl (T : Finset (HeightOneSpectrum (𝓞 F))) :
    smoothUnits F K T →* smoothUnits F H T where
  toFun u := ⟨Units.map (algebraMap K H).toMonoidHom u.1, by
    rw [mem_congruenceSubgroup]
    refine isCongrOne_iff.mpr ⟨fun w hw ↦ ?_, fun _ h ↦ by simp [smoothingModulusT] at h⟩
    let p := w.under (𝓞 K)
    have hmap : (smoothingModulusT F H T).finitePart =
        Ideal.map (algebraMap (𝓞 K) (𝓞 H)) (smoothingModulusT F K T).finitePart :=
      rayIdealT_eq_map F K H T
    have hp_dvd : p.asIdeal ∣ (smoothingModulusT F K T).finitePart := by
      rw [Ideal.dvd_iff_le]; intro a ha
      have hwle : (smoothingModulusT F H T).finitePart ≤ w.asIdeal := Ideal.dvd_iff_le.mp hw
      rw [hmap] at hwle; exact hwle (Ideal.mem_map_of_mem _ ha)
    have hval := (mem_congruenceSubgroup.mp u.2).valuation_sub_one_le hp_dvd
    have hexp : (smoothingModulusT F H T).exponent w =
        p.asIdeal.ramificationIdx' w.asIdeal * (smoothingModulusT F K T).exponent p := by
      have hm := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
        (smoothingModulusT F K T).finitePart_ne_bot p.irreducible w.irreducible w.ne_bot
      rw [← hmap] at hm
      have hneH : (Associates.mk (smoothingModulusT F H T).finitePart) ≠ 0 :=
        Associates.mk_ne_zero.mpr (smoothingModulusT F H T).finitePart_ne_bot
      have hneK : (Associates.mk (smoothingModulusT F K T).finitePart) ≠ 0 :=
        Associates.mk_ne_zero.mpr (smoothingModulusT F K T).finitePart_ne_bot
      have hH : emultiplicity w.asIdeal (smoothingModulusT F H T).finitePart =
          ((smoothingModulusT F H T).exponent w : ℕ∞) := by
        rw [(FiniteMultiplicity.of_prime_left w.prime
          (smoothingModulusT F H T).finitePart_ne_bot).emultiplicity_eq_multiplicity,
          ← Modulus.exponent_eq_multiplicity]
      have hK : emultiplicity p.asIdeal (smoothingModulusT F K T).finitePart =
          ((smoothingModulusT F K T).exponent p : ℕ∞) := by
        rw [(FiniteMultiplicity.of_prime_left p.prime
          (smoothingModulusT F K T).finitePart_ne_bot).emultiplicity_eq_multiplicity,
          ← Modulus.exponent_eq_multiplicity]
      rw [hH, hK] at hm; exact_mod_cast hm
    have hsub : ((Units.map (algebraMap K H).toMonoidHom u.1 : Hˣ) : H) - 1 =
        algebraMap K H ((u.1 : K) - 1) := by simp
    rw [hsub, valuation_algebraMap_eq_pow K H w, hexp]
    refine (pow_le_pow_left₀ zero_le hval _).trans ?_
    rw [← WithZero.exp_nsmul]
    exact le_of_eq (congrArg WithZero.exp (by simp [p]))⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- Canonical Galois-equivariant subfield restriction `Sel_S^T(H) →ₛₗ Sel_S^T(K)` for a Galois
tower `F ⊆ K ⊆ H` (DK Lemmas 4.2 & 5.4). -/
def selmerSubfieldRestrict [Normal F K] [IsAbelianGalois F H] [IsAbelianGalois F K]
    (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    SelmerModule F H S T →ₛₗ[MonoidAlgebra.mapDomainRingHom ℤ
        (AlgEquiv.restrictNormalHom (F := F) (K₁ := H) K)]
      SelmerModule F K S T := by
  classical
  let eH := (selmerRep F H S T).asModuleEquiv
  let eK := (selmerRep F K S T).asModuleEquiv
  let res : (Additive (smoothUnits F H T) →+ ℤ) →+ (Additive (smoothUnits F K T) →+ ℤ) :=
    ⟨⟨fun φ ↦ φ.comp (smoothUnitsSubfieldIncl F K H T).toAdditive, by ext; simp⟩,
      fun _ _ ↦ by ext; simp⟩
  have hle : divisorFunctionals F H S T ≤ (divisorFunctionals F K S T).comap res := by
    rintro _ ⟨c, hc, rfl⟩
    let d : HeightOneSpectrum (𝓞 K) → ℤ := fun p ↦
      ∑ᶠ w : {w : HeightOneSpectrum (𝓞 H) // w.under (𝓞 K) = p},
        c w.1 * ((p.asIdeal.ramificationIdx' w.1.asIdeal : ℕ) : ℤ)
    refine ⟨d, fun p hp ↦ ?_, AddMonoidHom.ext fun u ↦ ?_⟩
    · refine finsum_eq_zero_of_forall_eq_zero fun ⟨w₀, hw₀⟩ ↦ ?_
      have hw : w₀ ∈ (smoothingModulusT F H T).support ∨ w₀ ∈ primesOverFinset F H S := by
        rcases hp with hp | ⟨v, hvS, hlo⟩
        · left; rw [Modulus.mem_support_iff, Ideal.dvd_iff_le]
          change rayIdealT F H T ≤ w₀.asIdeal; rw [rayIdealT_eq_map F K H T]
          have hle_p := Ideal.dvd_iff_le.mp ((Modulus.mem_support_iff _ p).mp hp)
          exact Ideal.map_le_of_le_comap (hle_p.trans (by rw [← hw₀]; exact le_rfl))
        · right; refine ⟨v, hvS, ⟨?_⟩⟩
          rw [hlo.over, ← hw₀]
          ext x
          simp only [HeightOneSpectrum.under_asIdeal, Ideal.mem_comap,
            IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) (𝓞 H)]
      simp [hc w₀ hw]
    · set u₀ := Additive.toMul u
      dsimp only [res, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.comp_apply]
      change ∑ᶠ w : HeightOneSpectrum (𝓞 H),
          c w * placeOrd w (Units.map (algebraMap K H).toMonoidHom u₀.1) =
        ∑ᶠ p : HeightOneSpectrum (𝓞 K), d p * placeOrd p u₀.1
      have hfinW : (Function.support fun w : HeightOneSpectrum (𝓞 H) ↦
          c w * placeOrd w (Units.map (algebraMap K H).toMonoidHom u₀.1)).Finite :=
        (hasFiniteSupport_placeOrd (Units.map (algebraMap K H).toMonoidHom u₀.1)).subset
          fun w hw h0 ↦ hw (by dsimp only at h0 ⊢; rw [h0, mul_zero])
      have hfinP : (Function.support fun p : HeightOneSpectrum (𝓞 K) ↦
          d p * placeOrd p u₀.1).Finite :=
        (hasFiniteSupport_placeOrd u₀.1).subset
          fun p hp h0 ↦ hp (by dsimp only at h0 ⊢; rw [h0, mul_zero])
      have hfiber_fin : ∀ p : HeightOneSpectrum (𝓞 K),
          Set.Finite {w : HeightOneSpectrum (𝓞 H) | w.under (𝓞 K) = p} := fun p ↦
        (Ideal.finite_factors (Ideal.map_ne_bot_of_ne_bot (S := 𝓞 H) p.ne_bot)).subset fun w hw ↦
          Ideal.dvd_iff_le.mpr (Ideal.map_le_of_le_comap (le_of_eq (by rw [← hw]; rfl)))
      rw [finsum_eq_sum _ hfinW, finsum_eq_sum _ hfinP]
      let P₀ := hfinP.toFinset ∪ hfinW.toFinset.image (HeightOneSpectrum.under (𝓞 K))
      have hP_eq : ∑ p ∈ hfinP.toFinset, d p * placeOrd p u₀.1 =
          ∑ p ∈ P₀, d p * placeOrd p u₀.1 :=
        Finset.sum_subset Finset.subset_union_left fun p _ hp ↦ by
          by_contra hne; exact hp (hfinP.mem_toFinset.mpr hne)
      rw [hP_eq, ← Finset.sum_fiberwise_of_maps_to (g := HeightOneSpectrum.under (𝓞 K)) (t := P₀)
        (fun w hw ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      let : Fintype {w : HeightOneSpectrum (𝓞 H) // w.under (𝓞 K) = p} :=
        (hfiber_fin p).fintype
      dsimp only [d]; rw [finsum_eq_sum_of_fintype, Finset.sum_mul]
      let eF : {w : HeightOneSpectrum (𝓞 H) // w.under (𝓞 K) = p} → HeightOneSpectrum (𝓞 H) :=
        Subtype.val
      rw [Finset.sum_subset (s₁ := (hfinW.toFinset.filter (fun w ↦ w.under (𝓞 K) = p)))
        (s₂ := (Finset.univ : Finset {w : HeightOneSpectrum (𝓞 H) // w.under (𝓞 K) = p}).image eF)
        (fun w hw ↦ Finset.mem_image.mpr ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
        (fun w hmem hw ↦ by
          by_contra hne; apply hw
          obtain ⟨⟨w', hw'⟩, -, rfl⟩ := Finset.mem_image.mp hmem
          exact Finset.mem_filter.mpr ⟨hfinW.mem_toFinset.mpr hne, hw'⟩)]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [placeOrd_algebraMap K H w.1 u₀.1, w.2]; ring
  let q : SelmerCarrier F H S T →+ SelmerCarrier F K S T :=
    QuotientAddGroup.map (divisorFunctionals F H S T) (divisorFunctionals F K S T) res hle
  exact
    { toFun := fun x ↦ eK.symm (q (eH x))
      map_add' := fun _ _ ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun r x ↦ by
        induction r using MonoidAlgebra.induction_on with
        | of g =>
          apply eK.injective
          rw [eK.apply_symm_apply, Representation.asModuleEquiv_map_smul,
            MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainRingHom_apply,
            MonoidAlgebra.mapDomain_single, Representation.asAlgebraHom_single, one_smul,
            Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul,
            eK.apply_symm_apply]
          obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective (eH x)
          rw [← hφ]
          change QuotientAddGroup.mk (res (rawSelmerAct F H T g φ)) =
            QuotientAddGroup.mk (rawSelmerAct F K T (AlgEquiv.restrictNormalHom K g) (res φ))
          refine congrArg QuotientAddGroup.mk (AddMonoidHom.ext fun u ↦ ?_)
          change φ (Additive.ofMul (mapSmoothUnit T g⁻¹ (smoothUnitsSubfieldIncl F K H T (Additive.toMul u)))) =
            φ (Additive.ofMul (smoothUnitsSubfieldIncl F K H T (mapSmoothUnit T (AlgEquiv.restrictNormalHom K g)⁻¹ (Additive.toMul u))))
          congr 2; apply Subtype.ext; apply Units.ext
          change g⁻¹ (algebraMap K H (Additive.toMul u).1) =
            algebraMap K H (((AlgEquiv.restrictNormalHom K g)⁻¹ : K ≃ₐ[F] K) (Additive.toMul u).1)
          rw [← map_inv (AlgEquiv.restrictNormalHom (F := F) (K₁ := H) K)]
          exact (AlgEquiv.restrictNormal_commutes g⁻¹ K (Additive.toMul u).1).symm
        | add _ _ ha hb => rw [map_add, add_smul, add_smul, map_add, map_add, map_add, ha, hb]
        | smul _ _ ha => rw [map_zsmul, smul_assoc, smul_assoc, map_zsmul, map_zsmul, map_zsmul, ha] }

/-- View any `ℤ[Gal(K/F)]`-algebra `R` as a `ℤ[Gal(H/F)]`-algebra via restriction of automorphisms. -/
abbrev restrictGroupRingAlgebra [Normal F K] [IsAbelianGalois F H] [IsAbelianGalois F K]
    (R : Type*) [CommRing R] [Algebra (MonoidAlgebra ℤ (K ≃ₐ[F] K)) R] :
    Algebra (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R :=
  ((algebraMap (MonoidAlgebra ℤ (K ≃ₐ[F] K)) R).comp
    (MonoidAlgebra.mapDomainRingHom ℤ
      (AlgEquiv.restrictNormalHom (F := F) (K₁ := H) K))).toAlgebra

/-- Base-changed `R`-linear restriction map `R ⊗_{ℤ[G_H]} Sel_S^T(H) →ₗ[R] R ⊗_{ℤ[G_K]} Sel_S^T(K)`
for any `ℤ[Gal(K/F)]`-algebra `R` (viewed as a `ℤ[Gal(H/F)]`-algebra via `restrictNormalHom`). -/
def selmerSubfieldRestrictBaseChange [Normal F K] [IsAbelianGalois F H] [IsAbelianGalois F K]
    (S T : Finset (HeightOneSpectrum (𝓞 F))) (R : Type*) [CommRing R]
    [Algebra (MonoidAlgebra ℤ (K ≃ₐ[F] K)) R] :
    letI := restrictGroupRingAlgebra F K H R
    (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S T) →ₗ[R]
      (R ⊗[MonoidAlgebra ℤ (K ≃ₐ[F] K)] SelmerModule F K S T) := by
  letI := restrictGroupRingAlgebra F K H R
  haveI : SMulCommClass (MonoidAlgebra ℤ (K ≃ₐ[F] K)) (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R :=
    ⟨fun a b r ↦ by simp only [Algebra.smul_def]; ring⟩
  haveI : SMulCommClass (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R :=
    ⟨fun a b r ↦ by simp only [Algebra.smul_def]; ring⟩
  let g : (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S T) →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
      (R ⊗[MonoidAlgebra ℤ (K ≃ₐ[F] K)] SelmerModule F K S T) :=
    TensorProduct.lift
      { toFun := fun r ↦
          { toFun := fun x ↦ r ⊗ₜ[MonoidAlgebra ℤ (K ≃ₐ[F] K)] selmerSubfieldRestrict F K H S T x
            map_add' := fun _ _ ↦ by rw [map_add, TensorProduct.tmul_add]
            map_smul' := fun z x ↦ by
              simp only [RingHom.id_apply, map_smulₛₗ]
              rw [← TensorProduct.smul_tmul, Algebra.smul_def]
              change (algebraMap (MonoidAlgebra ℤ (K ≃ₐ[F] K)) R _ * r) ⊗ₜ _ =
                (z • r) ⊗ₜ _
              rw [Algebra.smul_def]; rfl }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ TensorProduct.add_tmul _ _ _
        map_smul' := fun z r ↦ LinearMap.ext fun x ↦ by
          change (z • r) ⊗ₜ _ = (z • r) ⊗ₜ _
          rfl }
  exact
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun s t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul r x =>
          change g ((s * r) ⊗ₜ x) = s • g (r ⊗ₜ x)
          simp only [g, TensorProduct.lift.tmul]
          change (s * r) ⊗ₜ _ = s • (r ⊗ₜ _)
          rw [TensorProduct.smul_tmul', smul_eq_mul]
        | add _ _ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂] }

end SubfieldDescentMap

end Lib.BrumerStark
