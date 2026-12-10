module

public import Lib.BrumerStark.Selmer.Finite
public import Lib.BrumerStark.Selmer.ToRayDualMap
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.Algebra.Module.CharacterModule
import Lib.BrumerStark.Selmer.IdealAction
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Dasgupta–Kakde Lemma 3.1: Exact Sequence and Fitting-Ideal Bound for `SelmerModule F H S T`

Proves the exactness and Fitting-ideal consequences of `selmerToRayDualT` and
`placeLatticeToSelmer` (Dasgupta–Kakde (2023), Lemma 3.1):

* `selmerToRayDualT_baseChange_surjective`: surjectivity onto `R ⊗ Cl^T(H)^∨` over
  `R = minusGroupRing A G c` whenever `IsUnit (2 : A)`.
* `placeLatticeToSelmer_baseChange_injective` and `exact_placeLatticeToSelmer_selmerToRayDualT`:
  short exact sequence `0 → R ⊗ Y_{H,S} → R ⊗ Sel_S^T(H) → R ⊗ Cl^T(H)^∨ → 0`.
* `selmerToRayDualT_empty_baseChange_bijective`: DK eq. (30),
  `R ⊗ Sel_∅^T(H) ≃ R ⊗ Cl^T(H)^∨`.
* `fittingIdeal_selmer_le_tauCetiRayDualModuleT` and
  `fittingIdeal_selmer_le_rayDualModule_singleton`:
  `Fitt_R(R ⊗ Sel_S^T(H)) ≤ Fitt_R(R ⊗ Cl^T(H)^∨)`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.NumberFieldArithmetic
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct nonZeroDivisors
  IsMulCommutative

namespace Lib.BrumerStark

section ToRayDual

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H]

omit [IsTotallyReal F] [IsCMField H] in
instance instFiniteRayDualModule (q : HeightOneSpectrum (𝓞 F)) :
    Finite (rayDualModule F H q) :=
  (rayDualModuleEquivTauCeti F H q).toEquiv.finite_iff.mpr inferInstance

variable [IsAbelianGalois F H]

private def unitOfPrimeAway (T : Finset (HeightOneSpectrum (𝓞 F))) {w : HeightOneSpectrum (𝓞 H)}
    (hw : w ∉ (smoothingModulusT F H T).support) : idealsPrimeTo (smoothingModulusT F H T) :=
  ⟨w.unitOfPrime H, mem_idealsAway_iff.mpr fun v hv ↦ by rw [coe_unitOfPrime, FractionalIdeal.count_maximal_coprime H v fun (h : w = v) ↦ hw (h.symm ▸ hv)]⟩
omit [IsTotallyReal F] [IsCMField H] [IsAbelianGalois F H] in
private lemma mkIdealDivisorFunctionalT_unitOfPrime (T : Finset (HeightOneSpectrum (𝓞 F))) (c : HeightOneSpectrum (𝓞 H) → ℤ)
    {pw : idealsPrimeTo (smoothingModulusT F H T)} {w : HeightOneSpectrum (𝓞 H)} (hpw : toFrac pw = w.asIdeal) :
    mkIdealDivisorFunctionalT F H T c (Additive.ofMul pw) = c w := by
  rw [mkIdealDivisorFunctionalT_apply, finsum_eq_single _ w fun v hvw ↦ by rw [show FractionalIdeal.count H v (toFrac pw) = 0 from by rw [hpw]; exact (FractionalIdeal.count_coeIdeal_eq_zero_iff (K := H) w.ne_bot).mpr fun hd ↦ hvw (HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.dvd_iff_le.mp hd)).symm), mul_zero], show FractionalIdeal.count H w (toFrac pw) = 1 from by rw [hpw]; exact FractionalIdeal.count_self H w, mul_one]
omit [IsTotallyReal F] [IsCMField H] [IsAbelianGalois F H] in
private lemma comp_rayHom_mem_divisorFunctionals_empty (T : Finset (HeightOneSpectrum (𝓞 F))) (k : Additive (idealsPrimeTo (smoothingModulusT F H T)) →+ ℤ) :
    k.comp (rayHom (smoothingModulusT F H T)).toAdditive ∈ divisorFunctionals F H ∅ T := by
  classical
  let c : HeightOneSpectrum (𝓞 H) → ℤ := fun w ↦ if hw : w ∈ (smoothingModulusT F H T).support then 0 else k (Additive.ofMul (unitOfPrimeAway F H T hw))
  refine ⟨c, fun w hw ↦ hw.elim (fun hw ↦ by dsimp only [c]; split_ifs; rfl) (fun ⟨_, hv, _⟩ ↦ absurd hv (Finset.notMem_empty _)), ?_⟩
  rw [mkDivisorFunctional_eq_comp_mkIdealDivisorFunctionalT]; congr 1
  have heq : k.toMultiplicative = (mkIdealDivisorFunctionalT F H T c).toMultiplicative := by
    apply idealsAway_hom_ext; intro pw w hw hpw; apply Multiplicative.toAdd.injective; have hpw_eq : pw = unitOfPrimeAway F H T hw := Subtype.ext (Units.ext (by rw [hpw]; exact (coe_unitOfPrime w H).symm))
    change k (Additive.ofMul pw) = mkIdealDivisorFunctionalT F H T c (Additive.ofMul pw); rw [mkIdealDivisorFunctionalT_unitOfPrime F H T c hpw, hpw_eq]; dsimp only [c]; split_ifs; rfl
  exact AddMonoidHom.ext fun I ↦ Multiplicative.toAdd.injective (DFunLike.congr_fun heq I)
omit [IsTotallyReal F] [IsCMField H] [IsAbelianGalois F H] in
private lemma exists_int_mul_card_rayClass {𝔪 : Modulus H} (χ : Additive (RayClassGroup 𝔪) →+ AddCircle (1 : ℚ)) (r : RayClassGroup 𝔪) :
    ∃ n : ℤ, (n : ℚ) = (Nat.card (RayClassGroup 𝔪) : ℚ) * (QuotientAddGroup.mk_surjective (χ (Additive.ofMul r))).choose := by
  let h := Nat.card (RayClassGroup 𝔪); have : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite _
  have hr : (h : ℤ) • (Additive.ofMul r : Additive (RayClassGroup 𝔪)) = 0 := by apply Additive.toMul.injective; rw [← ofMul_zpow, toMul_ofMul, zpow_natCast]; change r ^ h = 1; rw [show h = Nat.card (RayClassGroup 𝔪) from rfl, Nat.card_eq_fintype_card]; exact pow_card_eq_one
  have hz : (h : ℤ) • χ (Additive.ofMul r) = 0 := by rw [← map_zsmul, hr, map_zero]
  rw [← (QuotientAddGroup.mk_surjective (χ (Additive.ofMul r))).choose_spec, ← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast] at hz; exact (addCircle_coe_eq_zero_iff_exists_int _).mp hz
private def rawLiftIdealT (T : Finset (HeightOneSpectrum (𝓞 F))) (χ : tauCetiRayDualModuleT F H T) : Additive (idealsPrimeTo (smoothingModulusT F H T)) →+ ℤ := by
  classical
  let 𝔪 := smoothingModulusT F H T; exact mkIdealDivisorFunctionalT F H T fun w ↦ if hw : w ∈ 𝔪.support then 0 else (exists_int_mul_card_rayClass H ((tauCetiRayDualRepT F H T).asModuleEquiv χ) (rayClassMk 𝔪 (unitOfPrimeAway F H T hw))).choose
omit [IsTotallyReal F] [IsCMField H] [IsAbelianGalois F H] in
private lemma rawLiftIdealT_mod (T : Finset (HeightOneSpectrum (𝓞 F))) (χ : tauCetiRayDualModuleT F H T) (I : idealsPrimeTo (smoothingModulusT F H T)) :
    (((rawLiftIdealT F H T χ (Additive.ofMul I) : ℤ) : ℚ) / (Nat.card (RayClassGroup (smoothingModulusT F H T)) : ℚ) : AddCircle (1 : ℚ)) =
      ((tauCetiRayDualRepT F H T).asModuleEquiv χ) (Additive.ofMul (rayClassMk (smoothingModulusT F H T) I)) := by
  classical
  let 𝔪 := smoothingModulusT F H T; let h := Nat.card (RayClassGroup 𝔪); let χ_add := (tauCetiRayDualRepT F H T).asModuleEquiv χ
  have heq : AddMonoidHom.toMultiplicative ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).comp ⟨⟨fun J ↦ (rawLiftIdealT F H T χ J : ℚ) / (h : ℚ), by simp⟩, fun I J ↦ by dsimp only; rw [map_add, Int.cast_add, add_div]⟩ : Additive (idealsPrimeTo 𝔪) →+ AddCircle (1 : ℚ)) = AddMonoidHom.toMultiplicative (χ_add.comp (rayClassMk 𝔪).toAdditive) := by
    apply idealsAway_hom_ext; intro pw w hw hpw; apply Multiplicative.toAdd.injective; have hpw_eq : pw = unitOfPrimeAway F H T hw := Subtype.ext (Units.ext (by rw [hpw]; exact (coe_unitOfPrime w H).symm))
    change (((rawLiftIdealT F H T χ (Additive.ofMul pw) : ℤ) : ℚ) / (h : ℚ) : AddCircle (1 : ℚ)) = χ_add (Additive.ofMul (rayClassMk 𝔪 pw))
    have hf : rawLiftIdealT F H T χ (Additive.ofMul pw) = (exists_int_mul_card_rayClass H χ_add (rayClassMk 𝔪 pw)).choose := by dsimp only [rawLiftIdealT]; rw [mkIdealDivisorFunctionalT_unitOfPrime F H T _ hpw]; split_ifs <;> first | contradiction | rw [hpw_eq]
    rw [hf, (exists_int_mul_card_rayClass H χ_add (rayClassMk 𝔪 pw)).choose_spec, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]; exact (QuotientAddGroup.mk_surjective (χ_add (Additive.ofMul (rayClassMk 𝔪 pw)))).choose_spec
  exact Multiplicative.toAdd.injective (DFunLike.congr_fun heq I)
omit [IsTotallyReal F] [IsCMField H] [IsAbelianGalois F H] in
private lemma rawLiftIdealT_dvd_ray (T : Finset (HeightOneSpectrum (𝓞 F))) (χ : tauCetiRayDualModuleT F H T) (u : smoothUnits F H T) :
    (Nat.card (RayClassGroup (smoothingModulusT F H T)) : ℤ) ∣ rawLiftIdealT F H T χ (Additive.ofMul (rayHom (smoothingModulusT F H T) u)) := by
  let 𝔪 := smoothingModulusT F H T
  have h0 : (((rawLiftIdealT F H T χ (Additive.ofMul (rayHom 𝔪 u)) : ℤ) : ℚ) / (Nat.card (RayClassGroup 𝔪) : ℚ) : AddCircle (1 : ℚ)) = 0 := by rw [rawLiftIdealT_mod, rayClassMk_eq_one_iff.mpr (mem_ray_iff.mpr ⟨u.1, mem_congruenceSubgroup.mp u.2, (coe_rayHom 𝔪 u).symm⟩), ofMul_one, map_zero]
  obtain ⟨k, hk⟩ := (addCircle_coe_eq_zero_iff_exists_int _).mp h0; exact ⟨k, Int.cast_injective (α := ℚ) (by simp only [Int.cast_mul, Int.cast_natCast]; rw [hk, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')])⟩
private def rawLiftT (T : Finset (HeightOneSpectrum (𝓞 F))) (χ : tauCetiRayDualModuleT F H T) : Additive (smoothUnits F H T) →+ ℤ :=
  ⟨⟨fun u ↦ rawLiftIdealT F H T χ (Additive.ofMul (rayHom (smoothingModulusT F H T) (Additive.toMul u))) / (Nat.card (RayClassGroup (smoothingModulusT F H T)) : ℤ), by simp [map_one]⟩,
    fun u₁ u₂ ↦ by change rawLiftIdealT F H T χ (Additive.ofMul (rayHom _ (Additive.toMul u₁ * Additive.toMul u₂))) / _ = _; rw [map_mul, ofMul_mul, map_add]; exact Int.add_ediv_of_dvd_left (rawLiftIdealT_dvd_ray F H T χ (Additive.toMul u₁))⟩
omit [IsTotallyReal F] [IsCMField H] [IsAbelianGalois F H] in
private lemma card_mul_rawLiftT (T : Finset (HeightOneSpectrum (𝓞 F))) (χ : tauCetiRayDualModuleT F H T) (u : smoothUnits F H T) :
    (Nat.card (RayClassGroup (smoothingModulusT F H T)) : ℤ) * rawLiftT F H T χ (Additive.ofMul u) = rawLiftIdealT F H T χ (Additive.ofMul (rayHom (smoothingModulusT F H T) u)) :=
  Int.mul_ediv_cancel' (rawLiftIdealT_dvd_ray F H T χ u)
omit [IsTotallyReal F] [IsCMField H] [IsAbelianGalois F H] in
private lemma mk_eq_of_card_mul_mod (T : Finset (HeightOneSpectrum (𝓞 F))) (f₁ f₂ : Additive (idealsPrimeTo (smoothingModulusT F H T)) →+ ℤ) {φ₁ φ₂ : Additive (smoothUnits F H T) →+ ℤ}
    (h₁ : ∀ u, (Nat.card (RayClassGroup (smoothingModulusT F H T)) : ℤ) * φ₁ (Additive.ofMul u) = f₁ (Additive.ofMul (rayHom _ u)))
    (h₂ : ∀ u, (Nat.card (RayClassGroup (smoothingModulusT F H T)) : ℤ) * φ₂ (Additive.ofMul u) = f₂ (Additive.ofMul (rayHom _ u)))
    (hmod : ∀ I, (((f₁ (Additive.ofMul I) - f₂ (Additive.ofMul I) : ℤ) : ℚ) / (Nat.card (RayClassGroup (smoothingModulusT F H T)) : ℚ) : AddCircle (1 : ℚ)) = 0) :
    (QuotientAddGroup.mk φ₁ : SelmerCarrier F H ∅ T) = QuotientAddGroup.mk φ₂ := by
  let 𝔪 := smoothingModulusT F H T; let h : ℕ := Nat.card (RayClassGroup 𝔪); have hh : (h : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr Nat.card_pos.ne'
  have hdvd : ∀ I : idealsPrimeTo 𝔪, (h : ℤ) ∣ (f₁ (Additive.ofMul I) - f₂ (Additive.ofMul I)) := fun I ↦ by obtain ⟨n, hn⟩ := (addCircle_coe_eq_zero_iff_exists_int _).mp (hmod I); exact ⟨n, Int.cast_injective (α := ℚ) (by simp only [Int.cast_mul, Int.cast_natCast]; rw [hn, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')])⟩
  let k : Additive (idealsPrimeTo 𝔪) →+ ℤ := ⟨⟨fun I ↦ (f₁ I - f₂ I) / (h : ℤ), by simp⟩, fun I J ↦ by dsimp only; rw [map_add, map_add, show f₁ I + f₁ J - (f₂ I + f₂ J) = (f₁ I - f₂ I) + (f₁ J - f₂ J) by ring]; exact Int.add_ediv_of_dvd_left (hdvd _)⟩
  rw [QuotientAddGroup.eq]; convert (divisorFunctionals F H ∅ T).neg_mem (comp_rayHom_mem_divisorFunctionals_empty F H T k) using 1; refine AddMonoidHom.ext fun u ↦ mul_left_cancel₀ hh ?_; set u₀ := Additive.toMul u
  have hk : (h : ℤ) * k (Additive.ofMul (rayHom 𝔪 u₀)) = f₁ (Additive.ofMul (rayHom 𝔪 u₀)) - f₂ (Additive.ofMul (rayHom 𝔪 u₀)) := Int.mul_ediv_cancel' (hdvd _)
  rw [show (-φ₁ + φ₂) u = -φ₁ (Additive.ofMul u₀) + φ₂ (Additive.ofMul u₀) from rfl, show (-k.comp (rayHom 𝔪).toAdditive) u = -k (Additive.ofMul (rayHom 𝔪 u₀)) from rfl, mul_add, mul_neg, mul_neg, h₁ u₀, h₂ u₀, hk]; ring
private def rayDualToSelmerEmpty (T : Finset (HeightOneSpectrum (𝓞 F))) : tauCetiRayDualModuleT F H T →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H ∅ T := by
  let 𝔪 := smoothingModulusT F H T; let eS := (selmerRep F H ∅ T).asModuleEquiv; let eV := (tauCetiRayDualRepT F H T).asModuleEquiv; let f : tauCetiRayDualModuleT F H T → SelmerModule F H ∅ T := fun χ ↦ eS.symm (QuotientAddGroup.mk (rawLiftT F H T χ))
  have hf0 : f 0 = 0 := eS.injective (by change eS (eS.symm _) = 0; rw [eS.apply_symm_apply]; exact mk_eq_of_card_mul_mod F H T (rawLiftIdealT F H T 0) (0 : Additive (idealsPrimeTo 𝔪) →+ ℤ) (card_mul_rawLiftT F H T 0) (fun _ ↦ by simp only [AddMonoidHom.zero_apply, mul_zero]) fun I ↦ by simp only [AddMonoidHom.zero_apply, sub_zero]; rw [rawLiftIdealT_mod, map_zero]; rfl)
  have hadd : ∀ χ₁ χ₂, f (χ₁ + χ₂) = f χ₁ + f χ₂ := fun χ₁ χ₂ ↦ eS.injective (by change eS (eS.symm _) = eS (eS.symm _ + eS.symm _); rw [map_add, eS.apply_symm_apply, eS.apply_symm_apply, eS.apply_symm_apply]; exact mk_eq_of_card_mul_mod F H T (rawLiftIdealT F H T (χ₁ + χ₂)) (rawLiftIdealT F H T χ₁ + rawLiftIdealT F H T χ₂) (card_mul_rawLiftT F H T _) (fun u ↦ by rw [AddMonoidHom.add_apply, mul_add, card_mul_rawLiftT, card_mul_rawLiftT]; rfl) fun I ↦ by push_cast; simp only [AddMonoidHom.add_apply, Int.cast_add, sub_div, add_div, AddCircle.coe_sub, AddCircle.coe_add, rawLiftIdealT_mod, map_add]; exact sub_self _)
  let fAdd : tauCetiRayDualModuleT F H T →+ SelmerModule F H ∅ T := ⟨⟨f, hf0⟩, hadd⟩; refine { toFun := f, map_add' := hadd, map_smul' := fun r χ ↦ ?_ }
  induction r using MonoidAlgebra.induction_on with
  | of g =>
    apply eS.injective; change eS (eS.symm _) = eS (_ • eS.symm _); rw [eS.apply_symm_apply, Representation.asModuleEquiv_map_smul, MonoidAlgebra.of_apply, RingHom.id_apply, Representation.asAlgebraHom_single, one_smul, eS.apply_symm_apply]
    refine mk_eq_of_card_mul_mod F H T (rawLiftIdealT F H T ((MonoidAlgebra.of ℤ (H ≃ₐ[F] H) g) • χ)) ((rawLiftIdealT F H T χ).comp (mapIdealsPrimeToHomT T g⁻¹).toAdditive) (card_mul_rawLiftT F H T _) (fun u ↦ by change _ = rawLiftIdealT F H T χ (Additive.ofMul (mapIdealsPrimeToHomT T g⁻¹ (rayHom 𝔪 u))); rw [mapIdealsPrimeToHomT_rayHom]; exact card_mul_rawLiftT F H T χ _) fun I ↦ by
      push_cast; simp only [sub_div, AddCircle.coe_sub, AddMonoidHom.comp_apply]; change _ - ((((rawLiftIdealT F H T χ (Additive.ofMul (mapIdealsPrimeToHomT T g⁻¹ I)) : ℤ) : ℚ) / (Nat.card (RayClassGroup 𝔪) : ℚ)) : AddCircle (1 : ℚ)) = 0
      rw [rawLiftIdealT_mod, rawLiftIdealT_mod, rayClassMk_mapIdealsPrimeToHomT]
      have hg : eV ((MonoidAlgebra.of ℤ (H ≃ₐ[F] H) g) • χ) = (tauCetiRayDualRepT F H T g) (eV χ) := by change eV ((tauCetiRayDualRepT F H T).asAlgebraHom (MonoidAlgebra.single g 1) χ) = _; rw [Representation.asAlgebraHom_single, one_smul]; exact eV.apply_symm_apply _
      rw [hg]; exact sub_self _
  | add _ _ ha hb => rw [RingHom.id_apply] at ha hb ⊢; rw [add_smul, add_smul, hadd, ha, hb]
  | smul n a ha => rw [RingHom.id_apply] at ha ⊢; change f ((n • a) • χ) = _; rw [smul_assoc]; change fAdd (n • (a • χ)) = _; rw [fAdd.map_zsmul]; change n • f (a • χ) = _; rw [ha, ← smul_assoc]
private def selmerDepletionEmpty (S T : Finset (HeightOneSpectrum (𝓞 F))) : SelmerModule F H S T →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H ∅ T := by
  let e₁ := (selmerRep F H S T).asModuleEquiv; let e₀ := (selmerRep F H ∅ T).asModuleEquiv
  have hle : divisorFunctionals F H S T ≤ divisorFunctionals F H ∅ T := by rintro _ ⟨c, hc, rfl⟩; refine ⟨c, fun w hw ↦ hc w (hw.elim Or.inl fun ⟨_, hv, _⟩ ↦ absurd hv (Finset.notMem_empty _)), rfl⟩
  refine { toFun := fun x ↦ e₀.symm (QuotientAddGroup.map (divisorFunctionals F H S T) (divisorFunctionals F H ∅ T) (AddMonoidHom.id _) hle (e₁ x)), map_add' := fun _ _ ↦ by rw [map_add, map_add, map_add], map_smul' := fun r x ↦ ?_ }
  induction r using MonoidAlgebra.induction_on with
  | of g => rw [RingHom.id_apply]; apply e₀.injective; rw [e₀.apply_symm_apply, Representation.asModuleEquiv_map_smul, MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul, e₀.apply_symm_apply]; obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective (e₁ x); rw [← hφ]; rfl
  | add _ _ ha hb => rw [RingHom.id_apply] at ha hb ⊢; rw [add_smul, map_add, map_add, map_add, ha, hb, add_smul]
  | smul _ _ ha => rw [RingHom.id_apply] at ha ⊢; rw [smul_assoc, map_zsmul, map_zsmul, map_zsmul, ha, ← smul_assoc]
omit [IsTotallyReal F] [IsCMField H] [IsAbelianGalois F H] in
private lemma selmerDepletionEmpty_surjective (S T : Finset (HeightOneSpectrum (𝓞 F))) : Function.Surjective (selmerDepletionEmpty F H S T) := fun y ↦ by
  obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective ((selmerRep F H ∅ T).asModuleEquiv y); refine ⟨(selmerRep F H S T).asModuleEquiv.symm (QuotientAddGroup.mk φ), (selmerRep F H ∅ T).asModuleEquiv.injective ?_⟩; simp only [selmerDepletionEmpty, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, ← hφ]; rfl
private lemma selmerToRayDualT_eq_comp_depletion (S T : Finset (HeightOneSpectrum (𝓞 F))) (hT_cond1 : NoRootsOfUnityCongOne F H T) :
    (selmerToRayDualT F H ∅ T hT_cond1).comp (selmerDepletionEmpty F H S T) = selmerToRayDualT F H S T hT_cond1 := by
  ext x; obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective ((selmerRep F H S T).asModuleEquiv x)
  change selmerToRayDualAddT F H ∅ T hT_cond1 ((selmerRep F H ∅ T).asModuleEquiv (selmerDepletionEmpty F H S T x)) = selmerToRayDualAddT F H S T hT_cond1 ((selmerRep F H S T).asModuleEquiv x)
  have hqx : (selmerRep F H ∅ T).asModuleEquiv (selmerDepletionEmpty F H S T x) = QuotientAddGroup.mk φ := by simp only [selmerDepletionEmpty, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, ← hφ]; rfl
  rw [hqx, ← hφ]; rfl
private lemma algebraMap_single_cmConj_eq_neg_one (A : Type*) [CommRing A] :
    algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (minusGroupRing A (H ≃ₐ[F] H) (cmConjAut F H)) (MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) = -1 := by
  rw [← add_eq_zero_iff_eq_neg, ← (map_one (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (minusGroupRing A (H ≃ₐ[F] H) (cmConjAut F H)))), MonoidAlgebra.one_def, ← map_add]; change Ideal.Quotient.mk _ _ = 0; rw [Ideal.Quotient.eq_zero_iff_mem]; apply Ideal.subset_span; simp [add_comm]
/-- **DK Lemma 3.1 (surjectivity):** for any ring `A` in which `2` is a unit, the induced
`R_A`-linear map `R_A ⊗ SelmerModule F H S T → R_A ⊗ tauCetiRayDualModuleT F H T` is surjective. -/
theorem selmerToRayDualT_baseChange_surjective (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_cond1 : NoRootsOfUnityCongOne F H T) (A : Type*) [CommRing A] (h2 : IsUnit (2 : A)) :
    let G := H ≃ₐ[F] H
    let c := cmConjAut F H
    let R := minusGroupRing A G c
    Function.Surjective ((selmerToRayDualT F H S T hT_cond1).baseChange R) := by
  dsimp only; let G := H ≃ₐ[F] H; let c := cmConjAut F H; let R := minusGroupRing A G c; let 𝔪 := smoothingModulusT F H T; let eV := (tauCetiRayDualRepT F H T).asModuleEquiv; obtain ⟨u2, hu2⟩ := h2
  have h2R : algebraMap A R (u2⁻¹ : Aˣ) * (2 : R) = (1 : R) := by rw [← map_ofNat (algebraMap A R) 2, ← map_mul, ← hu2, Units.inv_mul, map_one]
  have hpre : ∀ χ : tauCetiRayDualModuleT F H T, selmerToRayDualT F H ∅ T hT_cond1 (rayDualToSelmerEmpty F H T χ) = (1 : MonoidAlgebra ℤ G) • χ - (MonoidAlgebra.single c (1 : ℤ)) • χ := fun χ ↦ by
    apply eV.injective; rw [map_sub, one_smul]; refine AddMonoidHom.ext fun x ↦ ?_; obtain ⟨I, hI⟩ := rayClassMk_surjective 𝔪 (Additive.toMul x); rw [show x = Additive.ofMul (rayClassMk 𝔪 I) by rw [hI]; rfl]; obtain ⟨u, hu⟩ := exists_rayHom_pow_card_T F H T I
    have h_lhs : eV (selmerToRayDualT F H ∅ T hT_cond1 (rayDualToSelmerEmpty F H T χ)) = rawProjFunT F H T hT_cond1 (rawLiftT F H T χ) := by change eV (selmerToRayDualAddT F H ∅ T hT_cond1 ((selmerRep F H ∅ T).asModuleEquiv (rayDualToSelmerEmpty F H T χ))) = _; rw [show (selmerRep F H ∅ T).asModuleEquiv (rayDualToSelmerEmpty F H T χ) = QuotientAddGroup.mk (rawLiftT F H T χ) from (selmerRep F H ∅ T).asModuleEquiv.apply_symm_apply _]; exact eV.apply_symm_apply _
    rw [h_lhs]; change rawProjFunT F H T hT_cond1 (rawLiftT F H T χ) _ = _ - _; rw [rawProjFunT_rayClassMk F H T hT_cond1 (rawLiftT F H T χ) I hu]
    have hdiff_int : (Nat.card (RayClassGroup 𝔪) : ℤ) * (rawLiftT F H T χ (Additive.ofMul u) - rawLiftT F H T χ (Additive.ofMul (mapSmoothUnit T c u))) = (Nat.card (RayClassGroup 𝔪) : ℤ) * (rawLiftIdealT F H T χ (Additive.ofMul I) - rawLiftIdealT F H T χ (Additive.ofMul (mapIdealsPrimeToHomT T c I))) := by rw [mul_sub, card_mul_rawLiftT, card_mul_rawLiftT, hu, ← mapIdealsPrimeToHomT_rayHom, hu, map_pow (mapIdealsPrimeToHomT T c) I _, ofMul_pow, ofMul_pow, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, mul_sub]
    rw [mul_left_cancel₀ (Int.natCast_ne_zero.mpr Nat.card_pos.ne') hdiff_int, Int.cast_sub, sub_div, AddCircle.coe_sub, rawLiftIdealT_mod, rawLiftIdealT_mod, rayClassMk_mapIdealsPrimeToHomT]; congr 1
    have hc_act : eV ((MonoidAlgebra.single c (1 : ℤ)) • χ) = (tauCetiRayDualRepT F H T c) (eV χ) := by change eV ((tauCetiRayDualRepT F H T).asAlgebraHom (MonoidAlgebra.single c 1) χ) = _; rw [Representation.asAlgebraHom_single, one_smul]; exact eV.apply_symm_apply _
    rw [hc_act]; change (eV χ) (Additive.ofMul (rayClassAutT T c (rayClassMk 𝔪 I))) = (eV χ) (Additive.ofMul (rayClassAutT T c⁻¹ (rayClassMk 𝔪 I))); rw [cmConjAut_inv_eq]
  rw [← selmerToRayDualT_eq_comp_depletion F H S T hT_cond1, LinearMap.baseChange_comp, LinearMap.coe_comp]; refine Function.Surjective.comp (fun t ↦ ?_) (LinearMap.lTensor_surjective R (selmerDepletionEmpty_surjective F H S T))
  induction t using TensorProduct.inductionOn with
  | tmul r χ =>
    refine ⟨(algebraMap A R (u2⁻¹ : Aˣ) * r) • ((1 : R) ⊗ₜ[MonoidAlgebra ℤ G] rayDualToSelmerEmpty F H T χ), ?_⟩; rw [LinearMap.map_smul, LinearMap.baseChange_tmul, hpre χ, TensorProduct.tmul_sub, one_smul, smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    have htmul_c : ((algebraMap A R (u2⁻¹ : Aˣ) * r) • (1 : R)) ⊗ₜ[MonoidAlgebra ℤ G] ((MonoidAlgebra.single c (1 : ℤ)) • χ) = -((algebraMap A R (u2⁻¹ : Aˣ) * r) • (1 : R)) ⊗ₜ[MonoidAlgebra ℤ G] χ := by rw [smul_eq_mul, mul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, algebraMap_single_cmConj_eq_neg_one, neg_one_mul, TensorProduct.neg_tmul]
    rw [htmul_c, sub_neg_eq_add, ← two_smul R, TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, mul_left_comm, ← mul_assoc, h2R, one_mul]
  | add _ _ hx₁ hx₂ => obtain ⟨y₁, hy₁⟩ := hx₁; obtain ⟨y₂, hy₂⟩ := hx₂; exact ⟨y₁ + y₂, by rw [map_add, hy₁, hy₂]⟩

omit [IsTotallyReal F] [IsCMField H] in
private lemma exact_placeLatticeToSelmer_depletion (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    Function.Exact (placeLatticeToSelmer F H S T) (selmerDepletionEmpty F H S T) := by
  classical
  let eY := (Representation.ofMulAction ℤ (H ≃ₐ[F] H) (PlacesAbove F H ∅ S)).asModuleEquiv; let eS := (selmerRep F H S T).asModuleEquiv; let e₀ := (selmerRep F H ∅ T).asModuleEquiv
  have hmem_iff : ∀ w, w ∈ primesOverFinset F H S ↔ w ∈ HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set _) := fun w ↦ by rw [HeightOneSpectrum.mem_primesAbove_iff]; exact ⟨fun ⟨v, hvS, hlo⟩ ↦ Finset.mem_coe.mpr (by rwa [show w.under (𝓞 F) = v from HeightOneSpectrum.ext (hlo.over.symm ▸ rfl)]), fun hw ↦ ⟨w.under (𝓞 F), Finset.mem_coe.mp hw, inferInstance⟩⟩
  have hsingle : ∀ w n, eS (placeLatticeToSelmer F H S T (eY.symm (MonoidAlgebra.single (Sum.inr w) n))) = QuotientAddGroup.mk (n • mkDivisorFunctional F H T (Pi.single w.1 (1 : ℤ))) := fun w n ↦ by unfold placeLatticeToSelmer; simp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [eS.apply_symm_apply, eY.apply_symm_apply]; change (Finsupp.linearCombination ℤ _) (Finsupp.single (Sum.inr w) n) = _; rw [Finsupp.linearCombination_single]; rfl
  intro x; constructor
  · intro hx; obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective (eS x)
    obtain ⟨c, hc, rfl⟩ := (QuotientAddGroup.eq_zero_iff _).mp (show (QuotientAddGroup.mk φ : SelmerCarrier F H ∅ T) = 0 by have := congrArg e₀ hx; rw [map_zero] at this; change e₀ (e₀.symm (QuotientAddGroup.map (divisorFunctionals F H S T) (divisorFunctionals F H ∅ T) (AddMonoidHom.id _) _ (eS x))) = 0 at this; rw [e₀.apply_symm_apply, ← hφ] at this; exact this)
    let S_H := S.biUnion fun v ↦ (Ideal.finite_factors (Ideal.map_ne_bot_of_ne_bot (S := 𝓞 H) v.ne_bot)).toFinset
    have hS_H : ∀ w ∈ primesOverFinset F H S, w ∈ S_H := fun w ⟨v, hvS, _⟩ ↦ Finset.mem_biUnion.mpr ⟨v, hvS, (Set.Finite.mem_toFinset _).mpr (Ideal.dvd_iff_le.mpr (Ideal.map_le_of_le_comap (le_of_eq (Ideal.over_def w.asIdeal v.asIdeal))))⟩
    let c_S : HeightOneSpectrum (𝓞 H) → ℤ := fun w ↦ if w ∈ primesOverFinset F H S then c w else 0
    let c_rest : HeightOneSpectrum (𝓞 H) → ℤ := fun w ↦ if w ∈ primesOverFinset F H S then 0 else c w
    let y : placeLatticeModule F H ∅ S := eY.symm <| ∑ w ∈ S_H.attach, if hw : w.1 ∈ primesOverFinset F H S then MonoidAlgebra.single (Sum.inr ⟨w.1, (hmem_iff w.1).mp hw⟩ : PlacesAbove F H ∅ S) (c w.1) else 0
    refine ⟨y, eS.injective ?_⟩
    have hy_eq : eS (placeLatticeToSelmer F H S T y) = QuotientAddGroup.mk (mkDivisorFunctional F H T c_S) := by
      let L : MonoidAlgebra ℤ (PlacesAbove F H ∅ S) →+ SelmerCarrier F H S T := eS.toAddMonoidHom.comp ((placeLatticeToSelmer F H S T).toAddMonoidHom.comp eY.symm.toAddMonoidHom); change L (∑ w ∈ S_H.attach, _) = _; rw [map_sum]
      have hterm : ∀ w ∈ S_H.attach, L (if hw : w.1 ∈ primesOverFinset F H S then MonoidAlgebra.single (Sum.inr ⟨w.1, (hmem_iff w.1).mp hw⟩ : PlacesAbove F H ∅ S) (c w.1) else 0) = QuotientAddGroup.mk (if hw : w.1 ∈ primesOverFinset F H S then c w.1 • mkDivisorFunctional F H T (Pi.single w.1 (1 : ℤ)) else 0) := fun w _ ↦ by
        split_ifs with hw; · exact hsingle ⟨w.1, (hmem_iff w.1).mp hw⟩ (c w.1)
        · simp only [L, map_zero]; rfl
      rw [Finset.sum_congr rfl hterm, ← QuotientAddGroup.mk_sum]; congr 1; refine AddMonoidHom.ext fun u ↦ ?_; set u₀ := Additive.toMul u; let ev : (Additive (smoothUnits F H T) →+ ℤ) →+ ℤ := ⟨⟨fun ψ ↦ ψ u, rfl⟩, fun _ _ ↦ rfl⟩
      have hfin : (Function.support fun w ↦ c_S w * placeOrd w u₀.1).Finite := (hasFiniteSupport_placeOrd u₀.1).subset fun w hw h0 ↦ hw (by dsimp only at h0; simp [h0])
      change ev (∑ w ∈ S_H.attach, if hw : w.1 ∈ primesOverFinset F H S then c w.1 • mkDivisorFunctional F H T (Pi.single w.1 (1 : ℤ)) else 0) = mkDivisorFunctional F H T c_S (Additive.ofMul u₀)
      rw [map_sum, mkDivisorFunctional_apply, finsum_eq_sum _ hfin, Finset.sum_subset (s₂ := S_H) (fun w hw ↦ by rw [Set.Finite.mem_toFinset, Function.mem_support] at hw; by_cases hm : w ∈ primesOverFinset F H S; exact hS_H w hm; exact absurd (by simp [c_S, hm]) hw) (fun w _ hw ↦ by by_contra hne; exact hw (hfin.mem_toFinset.mpr hne)), ← Finset.sum_attach S_H fun w ↦ c_S w * placeOrd w u₀.1]
      refine Finset.sum_congr rfl fun w _ ↦ ?_; split_ifs with hw
      · change (c w.1 • mkDivisorFunctional F H T (Pi.single w.1 (1 : ℤ))) (Additive.ofMul u₀) = _; rw [AddMonoidHom.zsmul_apply, mkDivisorFunctional_apply, smul_eq_mul, finsum_eq_single _ w.1 fun w' hw' ↦ by simp [Pi.single_eq_of_ne hw']]; simp [c_S, hw]
      · change (0 : Additive (smoothUnits F H T) →+ ℤ) (Additive.ofMul u₀) = _; simp [c_S, hw]
    rw [hy_eq, ← hφ, QuotientAddGroup.eq]; refine ⟨c_rest, fun w hw ↦ hw.elim (fun hw ↦ by dsimp only [c_rest]; split_ifs; rfl; exact hc w (Or.inl hw)) (fun hw ↦ by dsimp only [c_rest]; split_ifs; rfl), AddMonoidHom.ext fun u ↦ ?_⟩
    have hsu₁ : (Function.support fun w ↦ -c_S w * placeOrd w (Additive.toMul u).1).Finite := (hasFiniteSupport_placeOrd (Additive.toMul u).1).subset fun w hw h0 ↦ hw (by dsimp only at h0; simp [h0])
    have hsu₂ : (Function.support fun w ↦ c w * placeOrd w (Additive.toMul u).1).Finite := (hasFiniteSupport_placeOrd (Additive.toMul u).1).subset fun w hw h0 ↦ hw (by dsimp only at h0; simp [h0])
    change -(∑ᶠ w, c_S w * placeOrd w _) + ∑ᶠ w, c w * placeOrd w _ = ∑ᶠ w, c_rest w * placeOrd w _; rw [← finsum_neg_distrib]; simp_rw [← neg_mul]; rw [← finsum_add_distrib hsu₁ hsu₂]; exact finsum_congr fun w ↦ by dsimp only [c_S, c_rest]; split_ifs <;> ring
  · rintro ⟨y, rfl⟩
    have hcomp : ∀ z, selmerDepletionEmpty F H S T (placeLatticeToSelmer F H S T (eY.symm z)) = 0 := fun z ↦ by
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, add_zero]
      | single p n =>
        apply e₀.injective; rw [map_zero]; have hq : ∀ φ, e₀ (selmerDepletionEmpty F H S T (eS.symm (QuotientAddGroup.mk φ))) = (QuotientAddGroup.mk φ : SelmerCarrier F H ∅ T) := fun _ ↦ by change e₀ (e₀.symm (QuotientAddGroup.map _ _ _ _ (eS (eS.symm _)))) = _; rw [e₀.apply_symm_apply, eS.apply_symm_apply]; rfl
        rcases p with ⟨_, hw⟩ | w
        · exact absurd (show _ ∈ (∅ : Finset _) from hw) (Finset.notMem_empty _)
        · rw [show placeLatticeToSelmer F H S T (eY.symm (MonoidAlgebra.single (Sum.inr w) n)) = eS.symm (QuotientAddGroup.mk (n • mkDivisorFunctional F H T (Pi.single w.1 (1 : ℤ)))) from eS.injective (by rw [hsingle, eS.apply_symm_apply]), hq, QuotientAddGroup.eq_zero_iff]
          refine ⟨fun v ↦ if v ∈ (smoothingModulusT F H T).support then 0 else n * (Pi.single w.1 (1 : ℤ) : HeightOneSpectrum (𝓞 H) → ℤ) v, fun v hv ↦ hv.elim (fun hv ↦ by dsimp only; split_ifs; rfl) (fun ⟨_, h, _⟩ ↦ absurd h (Finset.notMem_empty _)), AddMonoidHom.ext fun u ↦ ?_⟩; set u₀ := Additive.toMul u
          change (n • mkDivisorFunctional F H T (Pi.single w.1 (1 : ℤ))) (Additive.ofMul u₀) = mkDivisorFunctional F H T (fun v ↦ if v ∈ (smoothingModulusT F H T).support then 0 else n * (Pi.single w.1 (1 : ℤ) : HeightOneSpectrum (𝓞 H) → ℤ) v) (Additive.ofMul u₀)
          rw [AddMonoidHom.zsmul_apply, mkDivisorFunctional_apply, smul_eq_mul, mkDivisorFunctional_apply, finsum_eq_single _ w.1 (fun w' hw' ↦ by simp [Pi.single_eq_of_ne hw']), Pi.single_eq_same, one_mul, finsum_eq_single _ w.1 (fun w' hw' ↦ by split_ifs <;> simp [Pi.single_eq_of_ne hw']), Pi.single_eq_same, mul_one]
          split_ifs with hv <;> first | simp [placeOrd, Ideal.valuation_eq_one_of_mem_congruenceSubgroup (isCongrOne_iff_mem_congruenceSubgroup_and_pos.mp (mem_congruenceSubgroup.mp u₀.2)).1 ((Modulus.mem_support_iff _ w.1).mp hv)] | rfl
    simpa [eY.symm_apply_apply] using hcomp (eY y)
/-- **DK Lemma 3.1 (middle exactness):** `0 → R_A ⊗ Y_{H,S} → R_A ⊗ Sel_S^T(H) → R_A ⊗ Cl^T(H)^∨ → 0`
is exact at `R_A ⊗ Sel_S^T(H)` whenever `Disjoint S T`, `NoRootsOfUnityCongOne F H T`, and
`IsUnit (2 : A)`. -/
theorem exact_placeLatticeToSelmer_selmerToRayDualT (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hST : Disjoint S T) (hT_cond1 : NoRootsOfUnityCongOne F H T)
    (A : Type*) [CommRing A] (h2 : IsUnit (2 : A)) :
    let G := H ≃ₐ[F] H
    let c := cmConjAut F H
    let R := minusGroupRing A G c
    Function.Exact ((placeLatticeToSelmer F H S T).baseChange R)
      ((selmerToRayDualT F H S T hT_cond1).baseChange R) := by
  let _ := hST; dsimp only; let G := H ≃ₐ[F] H; let c := cmConjAut F H; let R := minusGroupRing A G c; let Λ := MonoidAlgebra ℤ G; let q := selmerDepletionEmpty F H S T; let π₀ := selmerToRayDualT F H ∅ T hT_cond1
  have hex_pq := lTensor_exact R (exact_placeLatticeToSelmer_depletion F H S T) (selmerDepletionEmpty_surjective F H S T)
  have hinj_π₀ : Function.Injective (π₀.baseChange R) := by
    obtain ⟨u2, hu2⟩ := h2; have h2R : algebraMap A R (u2⁻¹ : Aˣ) * (2 : R) = (1 : R) := by rw [← map_ofNat (algebraMap A R) 2, ← map_mul, ← hu2, Units.inv_mul, map_one]
    let eS₀ := (selmerRep F H ∅ T).asModuleEquiv; let eV := (tauCetiRayDualRepT F H T).asModuleEquiv; let 𝔪 := smoothingModulusT F H T; let h := Nat.card (RayClassGroup 𝔪)
    let pickU : idealsPrimeTo 𝔪 → smoothUnits F H T := fun I ↦ (exists_rayHom_pow_card_T F H T I).choose; have hpickU : ∀ I, rayHom 𝔪 (pickU I) = I ^ h := fun I ↦ (exists_rayHom_pow_card_T F H T I).choose_spec
    have hs_comp : ∀ x, rayDualToSelmerEmpty F H T (π₀ x) = (1 : Λ) • x - (MonoidAlgebra.single c (1 : ℤ)) • x := fun x ↦ by
      obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective (eS₀ x); let ψ := φ - rawSelmerAct F H T c φ
      have hψ_well : ∀ {I} {u}, rayHom 𝔪 u = I ^ h → ψ (Additive.ofMul u) = ψ (Additive.ofMul (pickU I)) := fun {I u} hu ↦ by
        have h0 := ker_rayHom_le_one_sub_cmConj F H T hT_cond1 φ (show Additive.ofMul (u * (pickU I)⁻¹) ∈ (rayHom 𝔪).toAdditive.ker by change rayHom 𝔪 (u * (pickU I)⁻¹) = 1; rw [map_mul, map_inv, hu, hpickU I, mul_inv_cancel])
        rw [AddMonoidHom.mem_ker] at h0; change ψ (Additive.ofMul (u * (pickU I)⁻¹)) = 0 at h0; rwa [ofMul_mul, ofMul_inv, map_add, map_neg, add_neg_eq_zero] at h0
      let ψ_tilde : Additive (idealsPrimeTo 𝔪) →+ ℤ := { toFun := fun I ↦ ψ (Additive.ofMul (pickU (Additive.toMul I))), map_zero' := by rw [← hψ_well (show rayHom 𝔪 1 = 1 ^ h by rw [map_one, one_pow]), ofMul_one, map_zero], map_add' := fun I J ↦ by rw [← hψ_well (show rayHom 𝔪 (pickU (Additive.toMul I) * pickU (Additive.toMul J)) = (Additive.toMul I * Additive.toMul J) ^ h by rw [map_mul, hpickU, hpickU, mul_pow]), ofMul_mul, map_add] }
      apply eS₀.injective; have hc_act : eS₀ ((MonoidAlgebra.single c (1 : ℤ)) • x) = QuotientAddGroup.mk (rawSelmerAct F H T c φ) := by change ((selmerRep F H ∅ T).asAlgebraHom (MonoidAlgebra.single c 1)) (eS₀ x) = _; rw [Representation.asAlgebraHom_single, one_smul, ← hφ]; rfl
      rw [map_sub, one_smul, hc_act, ← hφ]; change eS₀ (eS₀.symm (QuotientAddGroup.mk (rawLiftT F H T (π₀ x)))) = _; rw [eS₀.apply_symm_apply]
      exact mk_eq_of_card_mul_mod F H T (rawLiftIdealT F H T (π₀ x)) ψ_tilde (card_mul_rawLiftT F H T (π₀ x)) (fun u ↦ by change (h : ℤ) * ψ (Additive.ofMul u) = ψ (Additive.ofMul (pickU (rayHom 𝔪 u))); rw [← hψ_well (map_pow (rayHom 𝔪) u h), ofMul_pow, map_nsmul, nsmul_eq_mul]) fun I ↦ by
        push_cast; rw [sub_div, AddCircle.coe_sub, rawLiftIdealT_mod]; have hχ_eq : eV (π₀ x) = rawProjFunT F H T hT_cond1 φ := by change eV (selmerToRayDualAddT F H ∅ T hT_cond1 (eS₀ x)) = _; rw [← hφ]; exact eV.apply_symm_apply _
        rw [hχ_eq, rawProjFunT_rayClassMk F H T hT_cond1 φ I (hpickU I)]; change ((((φ (Additive.ofMul (pickU I)) - φ (Additive.ofMul (mapSmoothUnit T c (pickU I))) : ℤ) : ℚ) / (h : ℚ)) : AddCircle (1 : ℚ)) - ((((φ (Additive.ofMul (pickU I)) - φ (Additive.ofMul (mapSmoothUnit T c⁻¹ (pickU I))) : ℤ) : ℚ) / (h : ℚ)) : AddCircle (1 : ℚ)) = 0; rw [cmConjAut_inv_eq, sub_self]
    have hcomp_s : ∀ z : R ⊗[Λ] SelmerModule F H ∅ T, ((rayDualToSelmerEmpty F H T).baseChange R) ((π₀.baseChange R) z) = (2 : R) • z := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul r x => rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hs_comp, TensorProduct.tmul_sub, one_smul, ← TensorProduct.smul_tmul, Algebra.smul_def, algebraMap_single_cmConj_eq_neg_one, neg_one_mul, TensorProduct.neg_tmul, sub_neg_eq_add, ← two_smul R]
      | add _ _ h₁ h₂ => rw [map_add, map_add, smul_add, h₁, h₂]
    intro z₁ z₂ hz; rw [← sub_eq_zero] at hz ⊢; rw [← map_sub] at hz; have h2z : (2 : R) • (z₁ - z₂) = 0 := by rw [← hcomp_s, hz, map_zero]
    calc z₁ - z₂ = (algebraMap A R (u2⁻¹ : Aˣ) * (2 : R)) • (z₁ - z₂) := by rw [h2R, one_smul]
      _ = 0 := by rw [mul_smul, h2z, smul_zero]
  intro z; rw [← selmerToRayDualT_eq_comp_depletion F H S T hT_cond1, LinearMap.baseChange_comp, LinearMap.comp_apply, show (π₀.baseChange R) ((q.baseChange R) z) = 0 ↔ (q.baseChange R) z = 0 from ⟨fun h ↦ hinj_π₀ (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩]; exact hex_pq z

/-- **DK eq. (30):** when `S = ∅`, `NoRootsOfUnityCongOne F H T`, and `IsUnit (2 : A)`,
`selmerToRayDualT` induces an `R_A`-linear isomorphism
`R_A ⊗ Sel_∅^T(H) ≃ R_A ⊗ Cl^T(H)^∨`. -/
theorem selmerToRayDualT_empty_baseChange_bijective (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_cond1 : NoRootsOfUnityCongOne F H T) (A : Type*) [CommRing A] (h2 : IsUnit (2 : A)) :
    let G := H ≃ₐ[F] H
    let c := cmConjAut F H
    let R := minusGroupRing A G c
    Function.Bijective ((selmerToRayDualT F H ∅ T hT_cond1).baseChange R) := by
  dsimp only
  let G := H ≃ₐ[F] H
  let c := cmConjAut F H
  let R := minusGroupRing A G c
  have hsurj := selmerToRayDualT_baseChange_surjective F H ∅ T hT_cond1 A h2
  have hex := exact_placeLatticeToSelmer_selmerToRayDualT F H ∅ T (Finset.disjoint_empty_left T)
    hT_cond1 A h2
  have hEmpty : IsEmpty (PlacesAbove F H ∅ ∅) := ⟨fun p ↦ by
    rcases p with ⟨_, hw⟩ | ⟨_, hw⟩
    · simp [infPlacesAbove] at hw
    · simp at hw⟩
  have hSubY : Subsingleton (placeLatticeModule F H ∅ ∅) := by
    refine ⟨fun a b ↦ (Representation.ofMulAction ℤ G (PlacesAbove F H ∅ ∅)).asModuleEquiv.injective ?_⟩
    exact MonoidAlgebra.ext (Finsupp.ext fun p ↦ hEmpty.elim p)
  have hy0 : ∀ y : R ⊗[MonoidAlgebra ℤ G] placeLatticeModule F H ∅ ∅, y = 0 := fun y ↦ by
    induction y using TensorProduct.inductionOn with
    | tmul r m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add _ _ h₁ h₂ => rw [h₁, h₂, add_zero]
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, hsurj⟩
  obtain ⟨y, rfl⟩ := (hex x).mp hx
  rw [hy0 y, map_zero]

/-- **Fitting ideal consequence of DK Lemma 3.1:** for any ring `A` with `IsUnit (2 : A)`,
`Fitt_{R_A}(R_A ⊗ SelmerModule F H S T) ≤ Fitt_{R_A}(R_A ⊗ tauCetiRayDualModuleT F H T)`. -/
theorem fittingIdeal_selmer_le_tauCetiRayDualModuleT (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_cond1 : NoRootsOfUnityCongOne F H T) (A : Type*) [CommRing A] (h2 : IsUnit (2 : A)) :
    let G := H ≃ₐ[F] H
    let c := cmConjAut F H
    let R := minusGroupRing A G c
    TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ G] SelmerModule F H S T) 0 ≤
      TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ G] tauCetiRayDualModuleT F H T) 0 := by
  dsimp only
  let G := H ≃ₐ[F] H
  let c := cmConjAut F H
  let R := minusGroupRing A G c
  have : Module.Finite R (R ⊗[MonoidAlgebra ℤ G] tauCetiRayDualModuleT F H T) :=
    moduleFinite_tensor_of_moduleFinite_int Module.Finite.of_finite
  exact TauCeti.fittingIdeal_le_of_surjective
    (q := (selmerToRayDualT F H S T hT_cond1).baseChange R)
    (selmerToRayDualT_baseChange_surjective F H S T hT_cond1 A h2) 0

/-- Singleton `T = {q}` specialization bridging `tauCetiRayDualModuleT` to Mathlib-only
`rayDualModule F H q` via `rayDualModuleEquivTauCeti`. -/
theorem fittingIdeal_selmer_le_rayDualModule_singleton (S : Finset (HeightOneSpectrum (𝓞 F)))
    (q : HeightOneSpectrum (𝓞 F)) (hq_smooth : IsSmoothPrime F H q)
    (A : Type*) [CommRing A] (h2 : IsUnit (2 : A)) :
    let G := H ≃ₐ[F] H
    let c := cmConjAut F H
    let R := minusGroupRing A G c
    TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ G] SelmerModule F H S {q}) 0 ≤
      TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ G] rayDualModule F H q) 0 := by
  dsimp only
  let G := H ≃ₐ[F] H
  let c := cmConjAut F H
  let R := minusGroupRing A G c
  have : Module.Finite R (R ⊗[MonoidAlgebra ℤ G] rayDualModule F H q) :=
    moduleFinite_tensor_of_moduleFinite_int Module.Finite.of_finite
  have : Module.Finite R (R ⊗[MonoidAlgebra ℤ G] tauCetiRayDualModuleT F H {q}) :=
    moduleFinite_tensor_of_moduleFinite_int Module.Finite.of_finite
  have hsing : smoothingModulusT F H {q} = smoothingModulus F H q :=
    smoothingModulusT_singleton F H q
  let mulEquivOfEq : ∀ {m₁ m₂ : Modulus H}, m₁ = m₂ → (RayClassGroup m₁ ≃* RayClassGroup m₂) := by
    rintro m₁ _ rfl; exact MulEquiv.refl _
  let eRay : RayClassGroup (smoothingModulusT F H {q}) ≃* RayClassGroup (smoothingModulus F H q) :=
    mulEquivOfEq hsing
  have heRay_aut : ∀ (σ : H ≃ₐ[F] H) (y : RayClassGroup (smoothingModulus F H q)),
      eRay.symm (rayClassAut q σ y) = rayClassAutT {q} σ (eRay.symm y) := by
    intro σ y
    apply eRay.injective; rw [eRay.apply_symm_apply]
    obtain ⟨I, rfl⟩ := idealClass_surjective (smoothingModulus F H q) y
    have hEq : ∀ {m₁ m₂ : Modulus H} (h : m₁ = m₂) (J : integralIdealsPrimeTo m₂),
        (mulEquivOfEq h).symm (idealClass m₂ J) = idealClass m₁ ⟨J.1, h ▸ J.2⟩ := by
      rintro m₁ _ rfl J; rfl
    have hEq2 : ∀ {m₁ m₂ : Modulus H} (h : m₁ = m₂) (J : integralIdealsPrimeTo m₁),
        mulEquivOfEq h (idealClass m₁ J) = idealClass m₂ ⟨J.1, h ▸ J.2⟩ := by
      rintro m₁ _ rfl J; rfl
    rw [rayClassAut_idealClass, hEq hsing I, rayClassAutT_idealClass, hEq2 hsing]
    rfl
  let e₁ := (tauCetiRayDualRepT F H {q}).asModuleEquiv
  let e₂ := (tauCetiRayDualRep F H q).asModuleEquiv
  let eT : tauCetiRayDualModuleT F H {q} ≃ₗ[MonoidAlgebra ℤ G] tauCetiRayDualModule F H q :=
    { toFun := fun v ↦ e₂.symm ((e₁ v).comp eRay.symm.toAdditive.toAddMonoidHom)
      invFun := fun w ↦ e₁.symm ((e₂ w).comp eRay.toAdditive.toAddMonoidHom)
      left_inv := fun v ↦ e₁.injective <| by
        rw [e₁.apply_symm_apply, e₂.apply_symm_apply]
        exact AddMonoidHom.ext fun x ↦ congrArg (e₁ v) (eRay.symm_apply_apply (Additive.toMul x))
      right_inv := fun w ↦ e₂.injective <| by
        rw [e₂.apply_symm_apply, e₁.apply_symm_apply]
        exact AddMonoidHom.ext fun y ↦ congrArg (e₂ w) (eRay.apply_symm_apply (Additive.toMul y))
      map_add' := fun _ _ ↦ e₂.injective <| by simp only [map_add, e₂.apply_symm_apply]; rfl
      map_smul' := fun z v ↦ by
        simp only [RingHom.id_apply]
        induction z using MonoidAlgebra.induction_on with
        | of σ =>
          rw [MonoidAlgebra.of_apply]; apply e₂.injective
          rw [e₂.apply_symm_apply, Representation.asModuleEquiv_map_smul,
            Representation.asModuleEquiv_map_smul, e₂.apply_symm_apply]
          refine AddMonoidHom.ext fun y ↦ ?_
          change ((tauCetiRayDualRepT F H {q}).asAlgebraHom (MonoidAlgebra.single σ 1) (e₁ v))
              (Additive.ofMul (eRay.symm (Additive.toMul y))) =
            ((tauCetiRayDualRep F H q).asAlgebraHom (MonoidAlgebra.single σ 1)
              ((e₁ v).comp eRay.symm.toAdditive.toAddMonoidHom)) y
          simp only [Representation.asAlgebraHom_single, one_smul, tauCetiRayDualRepT, tauCetiRayDualRep]
          exact congrArg (fun u ↦ e₁ v (Additive.ofMul u)) (heRay_aut σ⁻¹ (Additive.toMul y)).symm
        | add _ _ h₁ h₂ =>
          rw [add_smul, add_smul]; apply e₂.injective
          rw [e₂.apply_symm_apply, map_add, map_add, ← h₁, ← h₂, e₂.apply_symm_apply,
            e₂.apply_symm_apply]; rfl
        | smul _ _ hz =>
          rw [smul_assoc, smul_assoc]; apply e₂.injective
          rw [e₂.apply_symm_apply, map_zsmul, map_zsmul, ← hz, e₂.apply_symm_apply]; rfl }
  have hle := fittingIdeal_selmer_le_tauCetiRayDualModuleT F H S {q} hq_smooth A h2
  have heq : TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ G] tauCetiRayDualModuleT F H {q}) 0 =
      TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ G] rayDualModule F H q) 0 :=
    TauCeti.fittingIdeal_congr
      ((eT.trans (rayDualModuleEquivTauCeti F H q).symm).baseChange (MonoidAlgebra ℤ G) R _ _) 0
  exact heq ▸ hle

end ToRayDual

end Lib.BrumerStark