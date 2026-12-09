module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramSubfield
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Embedding `K_glob(j) ↪ LOneK` and Finite Dimensionality (`g = 1`)

Embeds `CyclotomicField m ℚ` into `ℂ` (landing in `ℚ(ζ_m)`), `RatFunc (CyclotomicField m ℚ)` into
`LOneK N m hmN` (sending `X ↦ j`), and proves `FiniteDimensional (RatFunc (CyclotomicField m ℚ))
(LOneK N m hmN)`.
-/

@[expose] public section

noncomputable section

open CongruenceSubgroup MulOpposite Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface
open scoped IntermediateField nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

/-- Canonical embedding `CyclotomicField m ℚ →+* ℂ`. -/
def cyclotomicFieldToComplex (m : ℕ) [NeZero m] : CyclotomicField m ℚ →+* ℂ :=
  have hpoly0 : (Polynomial.X ^ m - 1 : Polynomial ℂ) ≠ 0 := by
    intro h
    have hdeg := congrArg Polynomial.natDegree h
    have hm_pos : 0 < m := NeZero.pos m
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
    omega
  have hsplitsX : (Polynomial.X ^ m - 1 : Polynomial ℂ).Splits := IsAlgClosed.splits _
  have hdvd : Polynomial.cyclotomic m ℂ ∣ Polynomial.X ^ m - 1 :=
    Polynomial.cyclotomic.dvd_X_pow_sub_one m ℂ
  have hsplit : ((Polynomial.cyclotomic m ℚ).map (algebraMap ℚ ℂ)).Splits := by
    simpa [Polynomial.map_cyclotomic] using hsplitsX.of_dvd hpoly0 hdvd
  (Polynomial.SplittingField.lift (Polynomial.cyclotomic m ℚ) hsplit).toRingHom

theorem cyclotomicFieldToComplex_mem_closure (m : ℕ) [NeZero m] (x : CyclotomicField m ℚ) :
    cyclotomicFieldToComplex m x ∈ Subfield.closure {z : ℂ | z ^ m = 1} := by
  have : NeZero ((m : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne m)⟩
  have hcyc := CyclotomicField.isCyclotomicExtension m ℚ
  have hx := ((isCyclotomicExtension_iff {m} ℚ (CyclotomicField m ℚ)).mp hcyc).2 x
  refine Algebra.adjoin_induction ?_ ?_
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Subfield.add_mem _ ha hb)
    (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact Subfield.mul_mem _ ha hb) hx
  · intro y hy
    rcases hy with ⟨r, hr, _, hyr⟩
    rw [Set.mem_singleton_iff] at hr
    rw [hr] at hyr
    refine Subfield.subset_closure ?_
    change (cyclotomicFieldToComplex m y) ^ m = 1
    rw [← map_pow, hyr, map_one]
  · intro q
    change (cyclotomicFieldToComplex m) (algebraMap ℚ (CyclotomicField m ℚ) q) ∈
      Subfield.closure {z : ℂ | z ^ m = 1}
    rw [eq_ratCast, map_ratCast]
    exact SubfieldClass.ratCast_mem _ q

/-- Embedding `CyclotomicField m ℚ →+* ℚ(ζ_N)` inside `ℂ` when `m ∣ N`. -/
def cycFieldToCycN {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) :
    CyclotomicField m ℚ →+* Subfield.closure {z : ℂ | z ^ N = 1} :=
  (Subfield.inclusion (Subfield.closure_mono (fun (z : ℂ) (hz : z ^ m = 1) ↦ by
      obtain ⟨k, rfl⟩ := hmN
      change z ^ (m * k) = 1
      rw [pow_mul, hz, one_pow]) :
      Subfield.closure {z : ℂ | z ^ m = 1} ≤ Subfield.closure {z : ℂ | z ^ N = 1})).comp
    ((cyclotomicFieldToComplex m).codRestrict (Subfield.closure {z : ℂ | z ^ m = 1})
      (cyclotomicFieldToComplex_mem_closure m))

/-- Embedding `CyclotomicField m ℚ →+* LOneK N m hmN`. -/
def cycFieldToLOneK {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) :
    CyclotomicField m ℚ →+* LOneK N m hmN where
  toFun x := ⟨modularFunctionFieldConst N (cycFieldToCycN hmN x),
    modularFunctionFieldConst_mem_lOneK hmN (cyclotomicFieldToComplex_mem_closure m x)⟩
  map_one' := Subtype.ext <| by
    change modularFunctionFieldConst N (cycFieldToCycN hmN 1) = 1
    rw [map_one, map_one]
  map_mul' a b := Subtype.ext <| by
    change modularFunctionFieldConst N (cycFieldToCycN hmN (a * b)) =
      modularFunctionFieldConst N (cycFieldToCycN hmN a) *
        modularFunctionFieldConst N (cycFieldToCycN hmN b)
    rw [map_mul, map_mul]
  map_zero' := Subtype.ext <| by
    change modularFunctionFieldConst N (cycFieldToCycN hmN 0) = 0
    rw [map_zero, map_zero]
  map_add' a b := Subtype.ext <| by
    change modularFunctionFieldConst N (cycFieldToCycN hmN (a + b)) =
      modularFunctionFieldConst N (cycFieldToCycN hmN a) +
        modularFunctionFieldConst N (cycFieldToCycN hmN b)
    rw [map_add, map_add]

/-- The modular invariant `j` in `LOneK N m hmN`. -/
def jLOneK {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) : LOneK N m hmN :=
  ⟨modularFunctionFieldMapOfLevelOne N
      ⟨ModularGroup.jMeromorphicFunction, ModularGroup.jMeromorphicFunction_mem_coeffSubfield ⊥⟩,
    modularFunctionFieldMapOfLevelOne_mem_lOneK hmN _⟩

@[simp]
theorem gActionLOneK_jLOneK {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) (a : (ZMod N)ˣ) :
    gActionLOneK hmN a (jLOneK hmN) = jLOneK hmN :=
  gActionLOneK_fixes_levelOne hmN a _

@[simp]
theorem gActionLOneK_cycFieldToLOneK {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (a : (ZMod N)ˣ) (x : CyclotomicField m ℚ) :
    gActionLOneK hmN a (cycFieldToLOneK hmN x) = cycFieldToLOneK hmN x :=
  gActionLOneK_fixes_const hmN a (cycFieldToCycN hmN x)
    (modularFunctionFieldConst_mem_lOneK hmN (cyclotomicFieldToComplex_mem_closure m x))

/-- Ring homomorphism from `Polynomial (CyclotomicField m ℚ)` to `LOneK N m hmN` (`X ↦ j`). -/
def polyCycToLOneK {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) :
    Polynomial (CyclotomicField m ℚ) →+* LOneK N m hmN :=
  Polynomial.eval₂RingHom (cycFieldToLOneK hmN) (jLOneK hmN)

theorem polyCycToLOneK_injective {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) :
    Function.Injective (polyCycToLOneK hmN) := by
  have hne0 : ∀ p : Polynomial (CyclotomicField m ℚ), p ≠ 0 → polyCycToLOneK hmN p ≠ 0 := by
    intro p hp0 hp
    have htr := TauCeti.transcendental_modularFunctionJ N ⊤
    let f : CyclotomicField m ℚ →+* (⊤ : Subfield ℂ) :=
      (cyclotomicFieldToComplex m).codRestrict (⊤ : Subfield ℂ) fun _ ↦ trivial
    have hp_map : p.map f ≠ 0 := Polynomial.map_ne_zero (f := f) hp0
    apply htr ⟨p.map f, hp_map, ?_⟩
    have hhom : ((modularFunctionField N).subtype.comp (LOneK N m hmN).subtype).comp
          (polyCycToLOneK hmN) =
        (Polynomial.eval₂RingHom ((algebraMap ℂ _).comp (cyclotomicFieldToComplex m))
          (modularFunctionJ N ⊤ :
            MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)) := by
      apply Polynomial.ringHom_ext
      · intro r
        simp only [polyCycToLOneK, cycFieldToLOneK, RingHom.comp_apply,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Subfield.coe_subtype]
        change ((modularFunctionFieldConst N (cycFieldToCycN hmN r) : modularFunctionField N) :
          MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient) = _
        rw [coe_modularFunctionFieldConst_apply]
        rfl
      · simp only [polyCycToLOneK, jLOneK, RingHom.comp_apply, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_X, Subfield.coe_subtype, coe_modularFunctionFieldMapOfLevelOne_apply,
          coe_modularFunctionJ]
    have h2 : (((modularFunctionField N).subtype.comp (LOneK N m hmN).subtype).comp
        (polyCycToLOneK hmN)) p = 0 := by
      rw [RingHom.comp_apply, hp, map_zero]
    rw [hhom] at h2
    change Polynomial.aeval (modularFunctionJ N ⊤) (p.map f) = 0
    have h3 : ((coeffIntermediateField (cuspDatumInftyGamma N) ⊤).val.toRingHom)
        (Polynomial.aeval (modularFunctionJ N ⊤) (p.map f)) =
        Polynomial.eval₂ ((algebraMap ℂ _).comp (cyclotomicFieldToComplex m))
          (modularFunctionJ N ⊤ :
            MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient) p := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
      congr 1
    exact (coeffIntermediateField (cuspDatumInftyGamma N) ⊤).val.injective
      ((h3.trans h2).trans (map_zero _).symm)
  intro p q hpq
  by_contra hne
  exact hne0 (p - q) (sub_ne_zero.mpr hne) (by rw [map_sub, hpq, sub_self])

/-- Embedding `RatFunc (CyclotomicField m ℚ) →+* LOneK N m hmN` sending `X ↦ j`. -/
def ratFuncCycToLOneK {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) :
    RatFunc (CyclotomicField m ℚ) →+* LOneK N m hmN :=
  IsFractionRing.lift (polyCycToLOneK_injective hmN)

theorem ratFuncCycToLOneK_injective {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) :
    Function.Injective (ratFuncCycToLOneK hmN) :=
  (ratFuncCycToLOneK hmN).injective

@[simp]
theorem gActionLOneK_ratFuncCycToLOneK {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (a : (ZMod N)ˣ) (r : RatFunc (CyclotomicField m ℚ)) :
    gActionLOneK hmN a (ratFuncCycToLOneK hmN r) = ratFuncCycToLOneK hmN r := by
  have hpol : ∀ p : Polynomial (CyclotomicField m ℚ),
      gActionLOneK hmN a (polyCycToLOneK hmN p) = polyCycToLOneK hmN p := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n c =>
      simp only [polyCycToLOneK, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
        map_mul, map_pow, gActionLOneK_cycFieldToLOneK, gActionLOneK_jLOneK]
  have hr : ∀ p : Polynomial (CyclotomicField m ℚ),
      ratFuncCycToLOneK hmN (algebraMap _ _ p) = polyCycToLOneK hmN p := fun p ↦ by
    rw [ratFuncCycToLOneK, IsFractionRing.lift_algebraMap]
  obtain ⟨num, den, _, rfl⟩ := IsFractionRing.div_surjective
    (A := Polynomial (CyclotomicField m ℚ)) r
  rw [map_div₀, map_div₀, hr num, hr den, hpol num, hpol den]

private lemma finiteDimensional_of_subfield_tower {F : Type*} [Field F] (K0 : Subfield F) (ζ : F)
    (hζ : IsIntegral K0 ζ) {cyc : Subfield ℂ} [Algebra cyc F] (C : IntermediateField cyc F)
    (hC_fin : FiniteDimensional C F) (hCK : C.toSubfield ≤ K0⟮ζ⟯.toSubfield) :
    FiniteDimensional K0 F := by
  have h1 : FiniteDimensional K0 K0⟮ζ⟯ := IntermediateField.adjoin.finiteDimensional hζ
  have h2 : FiniteDimensional K0⟮ζ⟯ F := by
    let _ : Algebra C K0⟮ζ⟯ := (Subfield.inclusion hCK).toAlgebra
    have : IsScalarTower C K0⟮ζ⟯ F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact Module.Finite.of_restrictScalars_finite C K0⟮ζ⟯ F
  exact Module.Finite.trans K0⟮ζ⟯ F

private lemma finiteDimensional_of_ringHom_range {E F : Type*} [Field E] [Field F]
    (f : E →+* F) (hfin : FiniteDimensional f.fieldRange F) :
    @FiniteDimensional E F _ _ f.toAlgebra.toModule := by
  let _ : Algebra E F := f.toAlgebra
  let g : E →+* f.fieldRange := f.codRestrict f.fieldRange.toSubring fun x ↦ ⟨x, rfl⟩
  let _ : Algebra E f.fieldRange := g.toAlgebra
  have : IsScalarTower E f.fieldRange F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite E f.fieldRange := by
    refine Module.Finite.of_surjective (AlgHom.toLinearMap
      { g with commutes' := fun _ ↦ rfl : E →ₐ[E] f.fieldRange }) ?_
    rintro ⟨y, x, rfl⟩; exact ⟨x, rfl⟩
  exact Module.Finite.trans f.fieldRange F

theorem finiteDimensional_lOneK {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) :
    @FiniteDimensional (RatFunc (CyclotomicField m ℚ)) (LOneK N m hmN) _ _
      (ratFuncCycToLOneK hmN).toAlgebra.toModule := by
  let _ : Algebra (RatFunc (CyclotomicField m ℚ)) (LOneK N m hmN) :=
    (ratFuncCycToLOneK hmN).toAlgebra
  let cycN : Subfield ℂ := Subfield.closure {z : ℂ | z ^ N = 1}
  let FN := coeffIntermediateField (cuspDatumInftyGamma N) cycN
  let lToFN : LOneK N m hmN →+* FN :=
    { toFun := fun F ↦ ⟨F.1.1, mem_coeffIntermediateField.mpr
        ((modularFunctionField_def (N := N)) ▸ F.1.2)⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }
  let qToFN : RatFunc (CyclotomicField m ℚ) →+* FN := lToFN.comp (ratFuncCycToLOneK hmN)
  let K0 : Subfield FN := qToFN.fieldRange
  have hζ_mem : algebraMap ℂ
      (MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ZMod.stdAddChar (1 : ZMod N)) ∈ modularFunctionField N :=
    (algebraMap_mem_modularFunctionField (N := N)).mpr
      (Subfield.subset_closure (ZMod.isPrimitiveRoot_stdAddChar_one N).pow_eq_one)
  let ζ_FN : FN := ⟨algebraMap ℂ _ (ZMod.stdAddChar (1 : ZMod N)),
    mem_coeffIntermediateField.mpr ((modularFunctionField_def (N := N)) ▸ hζ_mem)⟩
  have hζ_int : IsIntegral K0 ζ_FN := by
    refine ⟨Polynomial.X ^ N - 1, Polynomial.monic_X_pow_sub_C _ (NeZero.ne N), ?_⟩
    apply Subtype.ext
    have hpow : (ZMod.stdAddChar (1 : ZMod N) : ℂ) ^ N = 1 :=
      (ZMod.isPrimitiveRoot_stdAddChar_one N).pow_eq_one
    simp [ζ_FN, ← map_pow, hpow]
  have hj_mem : (modularFunctionJ N cycN : FN) ∈ K0 := by
    refine ⟨RatFunc.X, Subtype.ext ?_⟩
    have hX : ratFuncCycToLOneK hmN RatFunc.X = jLOneK hmN := by
      have : RatFunc.X = algebraMap (Polynomial (CyclotomicField m ℚ))
          (RatFunc (CyclotomicField m ℚ)) Polynomial.X := (RatFunc.algebraMap_X).symm
      rw [this, ratFuncCycToLOneK, IsFractionRing.lift_algebraMap]
      simp [polyCycToLOneK]
    change (lToFN (ratFuncCycToLOneK hmN RatFunc.X)).1 = _
    rw [hX]
    simp [lToFN, jLOneK, coe_modularFunctionFieldMapOfLevelOne_apply, coe_modularFunctionJ]
  let preK : Subfield cycN := K0⟮ζ_FN⟯.toSubfield.comap (algebraMap cycN FN)
  have hcyc_mem : ∀ c : cycN, algebraMap cycN FN c ∈ K0⟮ζ_FN⟯ := by
    have hpre_eq : preK.map cycN.subtype = cycN := by
      refine le_antisymm (Subfield.map_le_iff_le_comap.mpr fun x _ ↦ x.2)
        (Subfield.closure_le.mpr fun z hz ↦ ?_)
      obtain ⟨i, -, rfl⟩ := (ZMod.isPrimitiveRoot_stdAddChar_one N).eq_pow_of_pow_eq_one hz
      refine ⟨⟨ZMod.stdAddChar (1 : ZMod N) ^ i,
        Subfield.pow_mem _ (Subfield.subset_closure
          (ZMod.isPrimitiveRoot_stdAddChar_one N).pow_eq_one) i⟩, ?_, rfl⟩
      change algebraMap cycN FN _ ∈ K0⟮ζ_FN⟯.toSubfield
      have hpow : algebraMap cycN FN ⟨ZMod.stdAddChar (1 : ZMod N) ^ i,
          Subfield.pow_mem _ (Subfield.subset_closure
            (ZMod.isPrimitiveRoot_stdAddChar_one N).pow_eq_one) i⟩ = ζ_FN ^ i := by
        apply Subtype.ext
        change algebraMap ℂ _ ((ZMod.stdAddChar (1 : ZMod N) : ℂ) ^ i) =
          (algebraMap ℂ _ (ZMod.stdAddChar (1 : ZMod N))) ^ i
        rw [map_pow]
      rw [hpow]
      exact Subfield.pow_mem _ (IntermediateField.subset_adjoin K0 {ζ_FN} rfl) i
    intro c
    have hc : (c : ℂ) ∈ preK.map cycN.subtype := hpre_eq.symm ▸ c.property
    obtain ⟨c', hc', hc_eq⟩ := hc
    have : c' = c := Subtype.ext hc_eq
    subst this
    exact hc'
  have hle : (cycN⟮modularFunctionJ N cycN⟯).toSubfield ≤ K0⟮ζ_FN⟯.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro x (⟨c, rfl⟩ | hx)
    · exact hcyc_mem c
    · rcases Set.mem_singleton_iff.mp hx with rfl
      exact IntermediateField.algebraMap_mem K0⟮ζ_FN⟯ ⟨_, hj_mem⟩
  have hfin_FN_K0 : FiniteDimensional K0 FN :=
    finiteDimensional_of_subfield_tower K0 ζ_FN hζ_int cycN⟮modularFunctionJ N cycN⟯
      (TauCeti.finiteDimensional_adjoin_modularFunctionJ N cycN) hle
  have hfin_FN_rat : @FiniteDimensional (RatFunc (CyclotomicField m ℚ)) FN _ _
      qToFN.toAlgebra.toModule :=
    finiteDimensional_of_ringHom_range qToFN hfin_FN_K0
  let _ : Algebra (RatFunc (CyclotomicField m ℚ)) FN := qToFN.toAlgebra
  let _ : Algebra (LOneK N m hmN) FN := lToFN.toAlgebra
  have : IsScalarTower (RatFunc (CyclotomicField m ℚ)) (LOneK N m hmN) FN :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact Module.Finite.of_injective (IsScalarTower.toAlgHom (RatFunc (CyclotomicField m ℚ))
    (LOneK N m hmN) FN).toLinearMap (fun x y hxy ↦
      Subtype.ext (Subtype.ext (by simpa [lToFN] using hxy)))

end Lib.HilbertModularForms.Silliman.DegreeOne
