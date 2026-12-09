module

public import Lib.BrumerStark.Selmer.Defs
import Lib.Adelic.Adeles.Basic
import Lib.BrumerStark.Selmer.IdealAction
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Construction of the Canonical DK Lemma 3.1 Homomorphisms

Constructs the two `ℤ[G]`-linear maps appearing in Dasgupta–Kakde (2023), Lemma 3.1:

* `selmerToRayDualT`: `SelmerModule F H S T →ₗ[ℤ[G]] tauCetiRayDualModuleT F H T` induced by
  `1 - c` when `NoRootsOfUnityCongOne F H T`.
* `placeLatticeToSelmer`: `placeLatticeModule F H ∅ S →ₗ[ℤ[G]] SelmerModule F H S T` sending each
  finite prime `w ∣ S` to `[ord_w]`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.NumberFieldArithmetic
open scoped NumberField MonoidAlgebra TensorProduct nonZeroDivisors IsMulCommutative

namespace Lib.BrumerStark

section ToRayDualMap

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H]

lemma cmConjAut_inv_eq : (cmConjAut F H)⁻¹ = cmConjAut F H :=
  inv_eq_iff_mul_eq_one.mpr (cmConjAut_mul_self F H)

lemma addCircle_coe_eq_zero_iff_exists_int (x : ℚ) :
    (x : AddCircle (1 : ℚ)) = 0 ↔ ∃ n : ℤ, (n : ℚ) = x := by
  rw [AddCircle.coe_eq_zero_iff (1 : ℚ)]; simp only [zsmul_eq_mul, mul_one]

/-- When `T` satisfies Condition (1), complex conjugation fixes every element of
`smoothUnits F H T ∩ ker(rayHom)`. -/
lemma cmConjAut_eq_self_of_rayHom_eq_one_T (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_cond1 : NoRootsOfUnityCongOne F H T) (u : smoothUnits F H T)
    (hu : rayHom (smoothingModulusT F H T) u = 1) :
    mapSmoothUnit T (cmConjAut F H) u = u := by
  let c := cmConjAut F H
  let eO := RingOfIntegers.mapRingEquiv c.toRingEquiv
  have hprin : toPrincipalIdeal (𝓞 H) H (u : Hˣ) = 1 := Units.ext <| by
    have := congrArg toFrac hu; simpa [toFrac, coe_rayHom] using this
  obtain ⟨u₀, hu₀⟩ := (FractionalIdeal.toPrincipalIdeal_eq_one_iff _).mp hprin
  let cu₀ : (𝓞 H)ˣ := Units.mapEquiv eO.toMulEquiv u₀
  let ζ : (𝓞 H)ˣ := u₀ * cu₀⁻¹
  have hζ_val : ((ζ : 𝓞 H) : H) = (u.1 : H) * (c (u.1 : H))⁻¹ := by
    have h1 : algebraMap (𝓞 H) H (u₀ : 𝓞 H) = (u.1 : H) :=
      by simpa using congrArg (fun x : Hˣ ↦ (x : H)) hu₀
    have h2 : algebraMap (𝓞 H) H (cu₀ : 𝓞 H) = c (u.1 : H) := by
      change c ((u₀ : 𝓞 H) : H) = c (u.1 : H); exact congrArg c h1
    have hinv : algebraMap (𝓞 H) H ((cu₀⁻¹ : (𝓞 H)ˣ) : 𝓞 H) =
        (algebraMap (𝓞 H) H (cu₀ : 𝓞 H))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by
        rw [← map_mul]; change algebraMap (𝓞 H) H ((cu₀⁻¹ * cu₀ : (𝓞 H)ˣ) : 𝓞 H) = 1
        rw [inv_mul_cancel, Units.val_one, map_one])
    change algebraMap (𝓞 H) H ((u₀ : 𝓞 H) * (cu₀⁻¹ : (𝓞 H)ˣ)) = _
    rw [map_mul, hinv, h1, h2]
  have hζ_fin : IsOfFinOrder ζ := (NumberField.Units.mem_torsion (K := H)).mpr fun w ↦ by
    change w ((ζ : 𝓞 H) : H) = 1
    rw [hζ_val, map_mul, map_inv₀, show w (c (u.1 : H)) = w (u.1 : H) from
      NumberField.IsCMField.infinitePlace_complexConj H w (u.1 : H),
      mul_inv_cancel₀ fun h0 ↦ u.1.ne_zero ((map_eq_zero w).mp h0)]
  have hζ_unit : Units.map (algebraMap (𝓞 H) H).toMonoidHom ζ =
      u.1 * (Units.map c.toMonoidHom u.1)⁻¹ :=
    Units.ext (by simp only [Units.coe_map, Units.val_mul, Units.val_inv_eq_inv_val]; exact hζ_val)
  have hζ_congr : IsCongrOne (smoothingModulusT F H T)
      (Units.map (algebraMap (𝓞 H) H).toMonoidHom ζ) := by
    rw [hζ_unit]
    exact mem_congruenceSubgroup.mp (mul_mem u.2
      (inv_mem (mem_congruenceSubgroup.mpr
        (isCongrOne_smoothingModulusT_map F H T c (mem_congruenceSubgroup.mp u.2)))))
  have hζ_one : ζ = 1 := hT_cond1 ζ hζ_fin fun v hvT w hwv ↦ by
    rw [← intValuation_lt_one_iff_mem]
    have hw_dvd : w.asIdeal ∣ (smoothingModulusT F H T).finitePart := by
      have h1 : w.asIdeal ∣ rayIdeal F H v := Ideal.dvd_iff_le.mpr
        (Ideal.map_le_of_le_comap (le_of_eq (by rw [← hwv]; rfl)))
      exact h1.trans (Finset.dvd_prod_of_mem (rayIdeal F H) hvT)
    have hval := hζ_congr.valuation_sub_one_lt_one hw_dvd
    rw [← valuation_of_algebraMap (K := H)]
    simpa using hval
  have h1 := congrArg (Units.map (algebraMap (𝓞 H) H).toMonoidHom) hζ_one
  rw [hζ_unit, map_one, mul_inv_eq_one] at h1
  exact Subtype.ext h1.symm

section Projection

variable [IsAbelianGalois F H]

omit [IsTotallyReal F] [IsCMField H] [IsAbelianGalois F H] in
lemma exists_rayHom_pow_card_T (T : Finset (HeightOneSpectrum (𝓞 F)))
    (I : idealsPrimeTo (smoothingModulusT F H T)) :
    ∃ u : smoothUnits F H T,
      rayHom (smoothingModulusT F H T) u =
        I ^ Nat.card (RayClassGroup (smoothingModulusT F H T)) := by
  let : Fintype (RayClassGroup (smoothingModulusT F H T)) := Fintype.ofFinite _
  have h1 : rayClassMk (smoothingModulusT F H T)
      (I ^ Nat.card (RayClassGroup (smoothingModulusT F H T))) = 1 := by
    rw [map_pow, Nat.card_eq_fintype_card, pow_card_eq_one]
  exact (mem_ray_iff.mp (rayClassMk_eq_one_iff.mp h1)).elim fun x hx ↦
    ⟨⟨x, mem_congruenceSubgroup.mpr hx.1⟩, Subtype.ext (Units.ext (by rw [coe_rayHom, hx.2]))⟩

lemma ker_rayHom_le_one_sub_cmConj (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_cond1 : NoRootsOfUnityCongOne F H T) (φ : Additive (smoothUnits F H T) →+ ℤ) :
    (rayHom (smoothingModulusT F H T)).toAdditive.ker ≤
      (φ - rawSelmerAct F H T (cmConjAut F H) φ).ker := by
  intro x hx
  rw [AddMonoidHom.mem_ker]
  have hcm := cmConjAut_eq_self_of_rayHom_eq_one_T F H T hT_cond1 (Additive.toMul x) hx
  change φ x - φ (Additive.ofMul (mapSmoothUnit T (cmConjAut F H)⁻¹ (Additive.toMul x))) = 0
  rw [cmConjAut_inv_eq, hcm, ofMul_toMul, sub_self]

/-- Auxiliary `(1 - c)` lift from `smoothUnits F H T` to ideals prime to `smoothingModulusT F H T`. -/
def rawProjLiftT (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_cond1 : NoRootsOfUnityCongOne F H T) (φ : Additive (smoothUnits F H T) →+ ℤ) :
    idealsPrimeTo (smoothingModulusT F H T) →* Multiplicative (AddCircle (1 : ℚ)) :=
  let 𝔪 := smoothingModulusT F H T
  let h : ℕ := Nat.card (RayClassGroup 𝔪)
  let α : (rayHom 𝔪).toAdditive.range →+ ℤ :=
    (QuotientAddGroup.lift (rayHom 𝔪).toAdditive.ker
      (φ - rawSelmerAct F H T (cmConjAut F H) φ)
      (ker_rayHom_le_one_sub_cmConj F H T hT_cond1 φ)).comp
      (QuotientAddGroup.quotientKerEquivRange (rayHom 𝔪).toAdditive).symm.toAddMonoidHom
  have hh_mem : ∀ I : idealsPrimeTo 𝔪, Additive.ofMul (I ^ h) ∈ (rayHom 𝔪).toAdditive.range :=
    fun I ↦ (exists_rayHom_pow_card_T F H T I).elim fun u hu ↦
      ⟨Additive.ofMul u, Additive.toMul.injective hu⟩
  let Φ : Additive (idealsPrimeTo 𝔪) →+ ℚ :=
    { toFun := fun I ↦
        (α ⟨Additive.ofMul ((Additive.toMul I) ^ h), hh_mem (Additive.toMul I)⟩ : ℚ) / (h : ℚ)
      map_zero' := by
        have h0 : (⟨Additive.ofMul ((1 : idealsPrimeTo 𝔪) ^ h), hh_mem 1⟩ :
            (rayHom 𝔪).toAdditive.range) = 0 :=
          Subtype.ext (show Additive.ofMul ((1 : idealsPrimeTo 𝔪) ^ h) = Additive.ofMul 1 by
            rw [one_pow])
        change (α ⟨Additive.ofMul ((1 : idealsPrimeTo 𝔪) ^ h), hh_mem 1⟩ : ℚ) / (h : ℚ) = 0
        rw [h0, map_zero, Int.cast_zero, zero_div]
      map_add' := fun I J ↦ by
        have hm : (⟨Additive.ofMul ((Additive.toMul I * Additive.toMul J) ^ h),
              hh_mem (Additive.toMul I * Additive.toMul J)⟩ : (rayHom 𝔪).toAdditive.range) =
            ⟨Additive.ofMul ((Additive.toMul I) ^ h), hh_mem (Additive.toMul I)⟩ +
            ⟨Additive.ofMul ((Additive.toMul J) ^ h), hh_mem (Additive.toMul J)⟩ :=
          Subtype.ext (show Additive.ofMul ((Additive.toMul I * Additive.toMul J) ^ h) =
            Additive.ofMul ((Additive.toMul I) ^ h * (Additive.toMul J) ^ h) by rw [mul_pow])
        change (α ⟨Additive.ofMul ((Additive.toMul I * Additive.toMul J) ^ h), _⟩ : ℚ) / (h : ℚ) = _
        rw [hm, map_add, Int.cast_add, add_div] }
  AddMonoidHom.toMultiplicative
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).comp Φ)

lemma rawProjLiftT_apply_eq (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_cond1 : NoRootsOfUnityCongOne F H T) (φ : Additive (smoothUnits F H T) →+ ℤ)
    (I : idealsPrimeTo (smoothingModulusT F H T)) {u : smoothUnits F H T}
    (hu : rayHom (smoothingModulusT F H T) u =
      I ^ Nat.card (RayClassGroup (smoothingModulusT F H T))) :
    Multiplicative.toAdd (rawProjLiftT F H T hT_cond1 φ I) =
      (((φ (Additive.ofMul u) -
        φ (Additive.ofMul (mapSmoothUnit T (cmConjAut F H) u)) : ℤ) : ℚ) /
        (Nat.card (RayClassGroup (smoothingModulusT F H T)) : ℚ) : AddCircle (1 : ℚ)) := by
  let 𝔪 := smoothingModulusT F H T
  let h := Nat.card (RayClassGroup 𝔪)
  dsimp only [rawProjLiftT]
  have hmem_u : Additive.ofMul (I ^ h) ∈ (rayHom 𝔪).toAdditive.range :=
    ⟨Additive.ofMul u, Additive.toMul.injective hu⟩
  have hpow : (⟨Additive.ofMul (I ^ h), hmem_u⟩ : (rayHom 𝔪).toAdditive.range) =
      QuotientAddGroup.quotientKerEquivRange (rayHom 𝔪).toAdditive
        (QuotientAddGroup.mk (Additive.ofMul u)) :=
    Subtype.ext (Additive.toMul.injective hu.symm)
  change ((((QuotientAddGroup.lift (rayHom 𝔪).toAdditive.ker
      (φ - rawSelmerAct F H T (cmConjAut F H) φ)
      (ker_rayHom_le_one_sub_cmConj F H T hT_cond1 φ)).comp
      (QuotientAddGroup.quotientKerEquivRange (rayHom 𝔪).toAdditive).symm.toAddMonoidHom)
      ⟨Additive.ofMul (I ^ h), hmem_u⟩ : ℚ) / (h : ℚ) : AddCircle (1 : ℚ)) = _
  rw [hpow, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
    AddEquiv.symm_apply_apply]
  change (((φ (Additive.ofMul u) -
    φ (Additive.ofMul (mapSmoothUnit T (cmConjAut F H)⁻¹ u)) : ℤ) : ℚ) / (h : ℚ) :
      AddCircle (1 : ℚ)) = _
  rw [cmConjAut_inv_eq]

lemma rawProjLiftT_mem_ker_of_mem_ray (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_cond1 : NoRootsOfUnityCongOne F H T) (φ : Additive (smoothUnits F H T) →+ ℤ)
    {I : idealsPrimeTo (smoothingModulusT F H T)} (hI : I ∈ ray (smoothingModulusT F H T)) :
    rawProjLiftT F H T hT_cond1 φ I = 1 := by
  let 𝔪 := smoothingModulusT F H T
  let h := Nat.card (RayClassGroup 𝔪)
  have hne : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  obtain ⟨x, hx1, hx2⟩ := mem_ray_iff.mp hI
  let u : smoothUnits F H T := ⟨x, mem_congruenceSubgroup.mpr hx1⟩
  have hu : rayHom 𝔪 (u ^ h) = I ^ h := by
    rw [map_pow]; exact congrArg (· ^ h) (Subtype.ext (Units.ext (by rw [coe_rayHom, hx2])))
  apply Multiplicative.toAdd.injective; rw [toAdd_one, rawProjLiftT_apply_eq F H T hT_cond1 φ I hu]
  have hmap : mapSmoothUnit T (cmConjAut F H) (u ^ h) = (mapSmoothUnit T (cmConjAut F H) u) ^ h :=
    map_pow _ _ _
  rw [hmap, ofMul_pow, ofMul_pow, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, ← mul_sub,
    Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hne]
  exact (addCircle_coe_eq_zero_iff_exists_int _).mpr ⟨_, rfl⟩

/-- Auxiliary `(1 - c)` projection to `Additive (RayClassGroup (smoothingModulusT F H T)) →+ ℚ/ℤ`. -/
def rawProjFunT (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_cond1 : NoRootsOfUnityCongOne F H T) (φ : Additive (smoothUnits F H T) →+ ℤ) :
    Additive (RayClassGroup (smoothingModulusT F H T)) →+ AddCircle (1 : ℚ) :=
  (rayClassLift (rawProjLiftT F H T hT_cond1 φ) fun _ hI ↦
    MonoidHom.mem_ker.mpr (rawProjLiftT_mem_ker_of_mem_ray F H T hT_cond1 φ hI)).toAdditive

lemma rawProjFunT_rayClassMk (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_cond1 : NoRootsOfUnityCongOne F H T) (φ : Additive (smoothUnits F H T) →+ ℤ)
    (I : idealsPrimeTo (smoothingModulusT F H T)) {u : smoothUnits F H T}
    (hu : rayHom (smoothingModulusT F H T) u =
      I ^ Nat.card (RayClassGroup (smoothingModulusT F H T))) :
    rawProjFunT F H T hT_cond1 φ (Additive.ofMul (rayClassMk (smoothingModulusT F H T) I)) =
      (((φ (Additive.ofMul u) -
        φ (Additive.ofMul (mapSmoothUnit T (cmConjAut F H) u)) : ℤ) : ℚ) /
        (Nat.card (RayClassGroup (smoothingModulusT F H T)) : ℚ) : AddCircle (1 : ℚ)) := by
  change Multiplicative.toAdd
    (rayClassLift (rawProjLiftT F H T hT_cond1 φ) _ (rayClassMk (smoothingModulusT F H T) I)) = _
  rw [rayClassLift_rayClassMk]
  exact rawProjLiftT_apply_eq F H T hT_cond1 φ I hu

/-- Auxiliary `ℤ`-linear map `SelmerCarrier F H S T →+ tauCetiRayDualModuleT F H T`. -/
def selmerToRayDualAddT (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_cond1 : NoRootsOfUnityCongOne F H T) :
    SelmerCarrier F H S T →+ tauCetiRayDualModuleT F H T :=
  let 𝔪 := smoothingModulusT F H T
  let eV := (tauCetiRayDualRepT F H T).asModuleEquiv
  let rawProj : (Additive (smoothUnits F H T) →+ ℤ) →+
      (Additive (RayClassGroup 𝔪) →+ AddCircle (1 : ℚ)) :=
    { toFun := rawProjFunT F H T hT_cond1
      map_zero' := AddMonoidHom.ext fun x ↦ by
        obtain ⟨I, hI⟩ := rayClassMk_surjective 𝔪 (Additive.toMul x)
        obtain ⟨u, hu⟩ := exists_rayHom_pow_card_T F H T I
        rw [show x = Additive.ofMul (rayClassMk 𝔪 I) by rw [hI]; rfl,
          rawProjFunT_rayClassMk F H T hT_cond1 0 I hu]
        simp
      map_add' := fun φ₁ φ₂ ↦ AddMonoidHom.ext fun x ↦ by
        obtain ⟨I, hI⟩ := rayClassMk_surjective 𝔪 (Additive.toMul x)
        obtain ⟨u, hu⟩ := exists_rayHom_pow_card_T F H T I
        rw [show x = Additive.ofMul (rayClassMk 𝔪 I) by rw [hI]; rfl, AddMonoidHom.add_apply,
          rawProjFunT_rayClassMk F H T hT_cond1 (φ₁ + φ₂) I hu,
          rawProjFunT_rayClassMk F H T hT_cond1 φ₁ I hu,
          rawProjFunT_rayClassMk F H T hT_cond1 φ₂ I hu, ← AddCircle.coe_add]
        congr 1; simp only [AddMonoidHom.add_apply]; push_cast; ring }
  have hdiv : divisorFunctionals F H S T ≤ rawProj.ker := by
    rintro _ ⟨d, -, rfl⟩
    rw [AddMonoidHom.mem_ker]; refine AddMonoidHom.ext fun x ↦ ?_
    obtain ⟨I, hI⟩ := rayClassMk_surjective 𝔪 (Additive.toMul x)
    obtain ⟨u, hu⟩ := exists_rayHom_pow_card_T F H T I
    rw [show x = Additive.ofMul (rayClassMk 𝔪 I) by rw [hI]; rfl]
    change rawProjFunT F H T hT_cond1 (mkDivisorFunctional F H T d) _ = 0
    rw [rawProjFunT_rayClassMk F H T hT_cond1 (mkDivisorFunctional F H T d) I hu]
    have hdiff : mkDivisorFunctional F H T d (Additive.ofMul u) -
        mkDivisorFunctional F H T d (Additive.ofMul (mapSmoothUnit T (cmConjAut F H) u)) =
        (Nat.card (RayClassGroup 𝔪) : ℤ) *
          (mkIdealDivisorFunctionalT F H T d (Additive.ofMul I) -
            mkIdealDivisorFunctionalT F H T d
              (Additive.ofMul (mapIdealsPrimeToHomT T (cmConjAut F H) I))) := by
      rw [mkDivisorFunctional_eq_comp_mkIdealDivisorFunctionalT]
      change mkIdealDivisorFunctionalT F H T d (Additive.ofMul (rayHom 𝔪 u)) -
        mkIdealDivisorFunctionalT F H T d
          (Additive.ofMul (rayHom 𝔪 (mapSmoothUnit T (cmConjAut F H) u))) = _
      rw [← mapIdealsPrimeToHomT_rayHom, hu, map_pow (mapIdealsPrimeToHomT T (cmConjAut F H)) I _,
        ofMul_pow, ofMul_pow, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, mul_sub]
    rw [hdiff, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
    exact (addCircle_coe_eq_zero_iff_exists_int _).mpr ⟨_, rfl⟩
  eV.symm.toAddMonoidHom.comp (QuotientAddGroup.lift (divisorFunctionals F H S T) rawProj hdiv)

/-- **Canonical `ℤ[G]`-linear projection**
`SelmerModule F H S T →ₗ[ℤ[G]] tauCetiRayDualModuleT F H T` (DK Lemma 3.1). -/
def selmerToRayDualT (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_cond1 : NoRootsOfUnityCongOne F H T) :
    SelmerModule F H S T →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] tauCetiRayDualModuleT F H T where
  toFun x := selmerToRayDualAddT F H S T hT_cond1 ((selmerRep F H S T).asModuleEquiv x)
  map_add' _ _ := by rw [map_add, map_add]
  map_smul' r x := by
    induction r using MonoidAlgebra.induction_on with
    | of g =>
      let eS := (selmerRep F H S T).asModuleEquiv
      let eV := (tauCetiRayDualRepT F H T).asModuleEquiv
      obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective (eS x)
      have hL : eS ((MonoidAlgebra.of ℤ (H ≃ₐ[F] H) g) • x) =
          QuotientAddGroup.mk (rawSelmerAct F H T g φ) := by
        change ((selmerRep F H S T).asAlgebraHom (MonoidAlgebra.single g 1)) (eS x) = _
        rw [Representation.asAlgebraHom_single, one_smul, ← hφ]; rfl
      have hR : (MonoidAlgebra.of ℤ (H ≃ₐ[F] H) g) •
            selmerToRayDualAddT F H S T hT_cond1 (eS x) =
          eV.symm ((tauCetiRayDualRepT F H T g)
            (eV (selmerToRayDualAddT F H S T hT_cond1 (eS x)))) := by
        change ((tauCetiRayDualRepT F H T).asAlgebraHom (MonoidAlgebra.single g 1)) _ = _
        rw [Representation.asAlgebraHom_single, one_smul]; exact (eV.symm_apply_apply _).symm
      rw [RingHom.id_apply, hL, hR, ← hφ]
      apply eV.injective; rw [eV.apply_symm_apply]; refine AddMonoidHom.ext fun y ↦ ?_
      obtain ⟨I, hI⟩ := rayClassMk_surjective (smoothingModulusT F H T) (Additive.toMul y)
      rw [show y = Additive.ofMul (rayClassMk (smoothingModulusT F H T) I) by rw [hI]; rfl]
      change rawProjFunT F H T hT_cond1 (rawSelmerAct F H T g φ)
          (Additive.ofMul (rayClassMk (smoothingModulusT F H T) I)) =
        rawProjFunT F H T hT_cond1 φ
          (Additive.ofMul (rayClassAutT T g⁻¹ (rayClassMk (smoothingModulusT F H T) I)))
      rw [← rayClassMk_mapIdealsPrimeToHomT]
      obtain ⟨u, hu⟩ := exists_rayHom_pow_card_T F H T I
      have hu_inv : rayHom (smoothingModulusT F H T) (mapSmoothUnit T g⁻¹ u) =
          (mapIdealsPrimeToHomT T g⁻¹ I) ^ Nat.card (RayClassGroup (smoothingModulusT F H T)) := by
        rw [← mapIdealsPrimeToHomT_rayHom, hu, map_pow]
      rw [rawProjFunT_rayClassMk F H T hT_cond1 (rawSelmerAct F H T g φ) I hu,
        rawProjFunT_rayClassMk F H T hT_cond1 φ (mapIdealsPrimeToHomT T g⁻¹ I) hu_inv]
      congr 3
      have hcomm : cmConjAut F H * g⁻¹ = g⁻¹ * cmConjAut F H := mul_comm _ _
      simp only [rawSelmerAct_apply]
      congr 2; apply Subtype.ext; apply Units.ext
      change g⁻¹ (cmConjAut F H (u.1 : H)) = cmConjAut F H (g⁻¹ (u.1 : H))
      exact congrFun (congrArg DFunLike.coe hcomm.symm) (u.1 : H)
    | add _ _ ha hb => rw [RingHom.id_apply] at ha hb ⊢; rw [add_smul, map_add, map_add, ha, hb, add_smul]
    | smul _ _ ha => rw [RingHom.id_apply] at ha ⊢; rw [smul_assoc, map_zsmul, map_zsmul, ha, ← smul_assoc]

omit [IsTotallyReal F] [IsCMField H] [IsAbelianGalois F H] in
lemma val_smul_primesAbove (S : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H)
    (w : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F))))) :
    (σ • w).1 = actPlace σ w.1 := by
  apply HeightOneSpectrum.ext
  rw [TauCeti.asIdeal_smul_primesAbove_ringOfIntegers, asIdeal_actPlace]; rfl

/-- Canonical `ℤ[G]`-linear map `Y_{H,S} → Sel_S^T(H)` sending each prime `w ∣ S` to `[ord_w]`
(DK Lemma 3.1, `bs-refs/dk.txt` L896–909). -/
def placeLatticeToSelmer (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    placeLatticeModule F H ∅ S →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S T := by
  classical
  let eY := (Representation.ofMulAction ℤ (H ≃ₐ[F] H) (PlacesAbove F H ∅ S)).asModuleEquiv
  let eS := (selmerRep F H S T).asModuleEquiv
  let base : PlacesAbove F H ∅ S → SelmerCarrier F H S T := fun p ↦ match p with
    | Sum.inl _ => 0
    | Sum.inr w => QuotientAddGroup.mk (mkDivisorFunctional F H T (Pi.single w.1 1))
  let fAdd : MonoidAlgebra ℤ (PlacesAbove F H ∅ S) →+ SelmerCarrier F H S T :=
    (Finsupp.linearCombination ℤ base).toAddMonoidHom.comp
      (MonoidAlgebra.coeffAddEquiv :
        MonoidAlgebra ℤ (PlacesAbove F H ∅ S) ≃+ (PlacesAbove F H ∅ S →₀ ℤ)).toAddMonoidHom
  exact
    { toFun := fun x ↦ eS.symm (fAdd (eY x))
      map_add' := fun x y ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun r x ↦ by
        induction r using MonoidAlgebra.induction_on with
        | of g =>
          rw [RingHom.id_apply]
          apply eS.injective
          rw [eS.apply_symm_apply, Representation.asModuleEquiv_map_smul,
            MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul,
            Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul,
            eS.apply_symm_apply]
          induction eY x using MonoidAlgebra.induction_linear with
          | zero => simp
          | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
          | single p n =>
            have hfSingle : ∀ (q : PlacesAbove F H ∅ S) (k : ℤ),
                fAdd (MonoidAlgebra.single q k) = k • base q := fun q k ↦ by
              change Finsupp.linearCombination ℤ base (Finsupp.single q k) = k • base q
              rw [Finsupp.linearCombination_single]
            rw [Representation.ofMulAction_single, hfSingle, hfSingle, map_zsmul]
            congr 1
            rcases p with ⟨w, hw⟩ | w
            · simp [infPlacesAbove] at hw
            · change QuotientAddGroup.mk (mkDivisorFunctional F H T (Pi.single (g • w).1 1)) =
                QuotientAddGroup.mk
                  (rawSelmerAct F H T g (mkDivisorFunctional F H T (Pi.single w.1 1)))
              rw [rawSelmerAct_mkDivisorFunctional, val_smul_primesAbove]
              congr 2; funext w'; by_cases h : w' = actPlace g w.1
              · subst h
                rw [← actPlace_mul, inv_mul_cancel, actPlace_one, Pi.single_eq_same, Pi.single_eq_same]
              · have h' : actPlace g⁻¹ w' ≠ w.1 := fun heq ↦ h (by
                  have := congrArg (actPlace g) heq
                  rwa [← actPlace_mul, mul_inv_cancel, actPlace_one] at this)
                rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
        | add _ _ ha hb =>
          rw [RingHom.id_apply] at ha hb ⊢
          rw [add_smul, map_add, map_add, map_add, ha, hb, add_smul]
        | smul _ _ ha =>
          rw [RingHom.id_apply] at ha ⊢
          rw [smul_assoc, map_zsmul, map_zsmul, map_zsmul, ha, ← smul_assoc] }

end Projection

end ToRayDualMap

end Lib.BrumerStark
