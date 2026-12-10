module

public import Lib.HilbertModularForms.Geometry.Engine.RatFinrankOneHelpers
import Lib.HilbertModularForms.Geometry.Engine.RatHMFClauses12

/-!
# `[F : ℚ] = 1` Ray Class Group and `primeToIdele` Transport

Proves compatibility of `finrankOneFracEquiv` with `coeIdeal`, `toPrincipalIdeal`,
`FractionalIdeal.count`, and `toFractionalIdeal`, constructs
`finrankOneRayEquiv : NarrowRayClassGroup 𝔫 ≃* NarrowRayClassGroup (finrankOneIdealEquiv C 𝔫)`,
and proves `finrankOnePrimeToIdele_mem_K1`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section RayClassEquiv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem finrankOneFracEquiv_coeIdeal (C : FinrankOneCore F) (I : (Ideal (𝓞 F))⁰) :
    ((finrankOneFracEquiv C (FractionalIdeal.mk0 F I) :
        (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
      ((finrankOneIdealEquiv C I).1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
  refine FractionalIdeal.ext fun y ↦ ?_
  change y ∈ C.e '' ((I.1 : FractionalIdeal (𝓞 F)⁰ F) : Set F) ↔
    y ∈ ((I.1.map C.eO.toRingHom : FractionalIdeal (𝓞 ℚ)⁰ ℚ) : Set ℚ)
  simp only [SetLike.mem_coe, FractionalIdeal.mem_coeIdeal]
  refine ⟨fun ⟨x, ⟨a, ha, hax⟩, hxy⟩ ↦ ⟨C.eO a, Ideal.mem_map_of_mem _ ha,
      by rw [← hxy, ← hax]; exact C.heO a⟩,
    fun ⟨b, hb, hby⟩ ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ C.eO.surjective).mp hb
  exact ⟨(a : F), ⟨a, ha, rfl⟩, by rw [← hby]; exact (C.heO a).symm⟩

theorem finrankOneFracEquiv_toPrincipalIdeal (C : FinrankOneCore F) (x : Fˣ) :
    finrankOneFracEquiv C (toPrincipalIdeal (𝓞 F) F x) =
      toPrincipalIdeal (𝓞 ℚ) ℚ (Units.map C.e.toMonoidHom x) := by
  apply Units.ext
  refine FractionalIdeal.ext fun y ↦ ?_
  change y ∈ C.e '' (((toPrincipalIdeal (𝓞 F) F x : FractionalIdeal (𝓞 F)⁰ F) : Set F)) ↔
    y ∈ (((toPrincipalIdeal (𝓞 ℚ) ℚ (Units.map C.e.toMonoidHom x) :
      FractionalIdeal (𝓞 ℚ)⁰ ℚ) : Set ℚ))
  rw [coe_toPrincipalIdeal, coe_toPrincipalIdeal]
  change (∃ z ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (x : F) : FractionalIdeal (𝓞 F)⁰ F),
      C.e z = y) ↔
    y ∈ (FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (C.e x) : FractionalIdeal (𝓞 ℚ)⁰ ℚ)
  simp only [FractionalIdeal.mem_spanSingleton, Algebra.smul_def]
  refine ⟨fun ⟨z, ⟨a, ha⟩, hzy⟩ ↦ ⟨C.eO a, by
      rw [← hzy, ← ha, map_mul]; congr 1; exact C.heO a⟩,
    fun ⟨b, hb⟩ ↦ ⟨(C.eO.symm b : F) * x, ⟨C.eO.symm b, rfl⟩, by
      rw [map_mul, ← C.heO, C.eO.apply_symm_apply, hb]⟩⟩

theorem finrankOneValuation_eq (C : FinrankOneCore F) (v : HeightOneSpectrum (𝓞 ℚ)) (z : F) :
    v.valuation ℚ (C.e z) = (finrankOnePlaceEquiv C v).valuation F z := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  obtain ⟨a, b, hb0, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) z
  have ha0 : a ≠ 0 := fun h ↦ hz0 (by simp [h])
  have hbne : b ≠ 0 := nonZeroDivisors.ne_zero hb0
  have hval_int (r : 𝓞 F) (hr : r ≠ 0) :
      v.valuation ℚ (C.eO r : ℚ) = (finrankOnePlaceEquiv C v).valuation F (r : F) := by
    let w := finrankOnePlaceEquiv C v
    have hr_sp : Ideal.span {r} ∈ (Ideal (𝓞 F))⁰ :=
      mem_nonZeroDivisors_of_ne_zero (by simpa)
    let J : (Ideal (𝓞 F))⁰ := ⟨Ideal.span {r}, hr_sp⟩
    have hspan : Ideal.span {(C.eO r : 𝓞 ℚ)} = (finrankOneIdealEquiv C J).1 := by
      change Ideal.span {(C.eO r : 𝓞 ℚ)} = (Ideal.span {r}).map C.eO.toRingHom
      rw [Ideal.map_span, Set.image_singleton]; rfl
    have hpow (n : ℕ) : (v.asIdeal ^ n ∣ (finrankOneIdealEquiv C J).1) ↔ (w.asIdeal ^ n ∣ J.1) := by
      have hexp : multiplicity v.asIdeal (finrankOneIdealEquiv C J).1 = multiplicity w.asIdeal J.1 := by
        simpa [Modulus.exponent_eq_multiplicity] using exponent_placeEquiv_eq C J v
      have h1 := (ideal_finiteMultiplicity v (finrankOneIdealEquiv C J)).pow_dvd_iff_le_multiplicity (k := n)
      have h2 := (ideal_finiteMultiplicity w J).pow_dvd_iff_le_multiplicity (k := n)
      change v.asIdeal ^ n ∣ (finrankOneIdealEquiv C J).1 ↔ w.asIdeal ^ n ∣ J.1
      rw [h1, h2, hexp]
    have hle_iff (n : ℕ) :
        v.intValuation (C.eO r) ≤ WithZero.exp (-(n : ℤ)) ↔
          w.intValuation r ≤ WithZero.exp (-(n : ℤ)) := by
      rw [v.intValuation_le_pow_iff_dvd, w.intValuation_le_pow_iff_dvd, hspan]
      exact hpow n
    rw [v.valuation_of_algebraMap, w.valuation_of_algebraMap]
    have hq0 : v.intValuation (C.eO r) ≠ 0 :=
      v.intValuation_ne_zero (C.eO r) (fun h ↦ hr (C.eO.injective (h.trans (map_zero C.eO).symm)))
    have hw0 : w.intValuation r ≠ 0 := w.intValuation_ne_zero r hr
    obtain ⟨m1, hm1⟩ := WithZero.ne_zero_iff_exists.mp hq0
    obtain ⟨m2, hm2⟩ := WithZero.ne_zero_iff_exists.mp hw0
    have h1le : Multiplicative.toAdd m1 ≤ 0 := by
      have := v.intValuation_le_one (C.eO r); rw [← hm1] at this; exact WithZero.coe_le_coe.mp this
    have h2le : Multiplicative.toAdd m2 ≤ 0 := by
      have := w.intValuation_le_one r; rw [← hm2] at this; exact WithZero.coe_le_coe.mp this
    let k1 : ℕ := (-Multiplicative.toAdd m1).toNat
    let k2 : ℕ := (-Multiplicative.toAdd m2).toNat
    have hk1 : (-(k1 : ℤ)) = Multiplicative.toAdd m1 := by omega
    have hk2 : (-(k2 : ℤ)) = Multiplicative.toAdd m2 := by omega
    have a1 := (hle_iff k1).mp (by rw [← hm1, hk1]; rfl)
    have a2 := (hle_iff k2).mpr (by rw [← hm2, hk2]; rfl)
    rw [← hm2] at a1; rw [← hm1] at a2
    have a1' := WithZero.coe_le_coe.mp a1
    have a2' := WithZero.coe_le_coe.mp a2
    rw [hk1] at a1'; rw [hk2] at a2'
    have hm_eq : m1 = m2 := Multiplicative.toAdd.injective (le_antisymm a2' a1')
    rw [← hm1, ← hm2, hm_eq]
  simp only [map_div₀, ← C.heO, hval_int a ha0, hval_int b hbne]

theorem finrankOneCount_eq (C : FinrankOneCore F) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    FractionalIdeal.count ℚ v (finrankOneFracEquiv C I : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
      FractionalIdeal.count F (finrankOnePlaceEquiv C v) I := by
  obtain ⟨c, hc⟩ := (NarrowClassGroup.toClassGroup_surjective (K := F)) (ClassGroup.mk F I)
  have hmk : ClassGroup.mk F I = 1 := by
    have : c = 1 := @Subsingleton.elim _ C.hsub_nc c 1
    rw [← hc, this, map_one]
  obtain ⟨α, hα⟩ := ClassGroup.mk_eq_one_iff.mp hmk
  have hα0 : α ≠ 0 := fun h ↦ Units.ne_zero I (FractionalIdeal.ext fun z ↦ by
    change z ∈ (I.1 : Submodule (𝓞 F) F) ↔ z ∈ (0 : FractionalIdeal (𝓞 F)⁰ F)
    rw [hα, h]
    simp)
  let uα : Fˣ := Units.mk0 α hα0
  have hI : I = toPrincipalIdeal (𝓞 F) F uα := Units.ext (by
    rw [coe_toPrincipalIdeal]
    refine FractionalIdeal.ext fun z ↦ ?_
    change z ∈ (I.1 : Submodule (𝓞 F) F) ↔
      z ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (uα : F)
    rw [hα, FractionalIdeal.mem_spanSingleton, Submodule.mem_span_singleton]
    rfl)
  rw [hI, finrankOneFracEquiv_toPrincipalIdeal, coe_toPrincipalIdeal, coe_toPrincipalIdeal,
    FractionalIdeal.count_spanSingleton_eq_neg_log_valuation,
    FractionalIdeal.count_spanSingleton_eq_neg_log_valuation]
  change -WithZero.log (v.valuation ℚ (C.e (uα : F))) =
    -WithZero.log ((finrankOnePlaceEquiv C v).valuation F (uα : F))
  rw [finrankOneValuation_eq]

/-- Multiplicative equivalence of prime-to-`𝔫` invertible fractional ideals for `[F : ℚ] = 1`. -/
def finrankOneIdealsPrimeToEquiv (C : FinrankOneCore F) (𝔫 : (Ideal (𝓞 F))⁰) :
    idealsPrimeTo (narrowRayModulus 𝔫) ≃*
      idealsPrimeTo (narrowRayModulus (finrankOneIdealEquiv C 𝔫)) where
  toFun 𝔞 := ⟨finrankOneFracEquiv C 𝔞.1, TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr
    fun v hv ↦ by
      rw [finrankOneCount_eq]
      exact TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp 𝔞.2 _
        ((Modulus.mem_support_iff (narrowRayModulus 𝔫) _).mpr
          ((placeEquiv_dvd_iff C v 𝔫.1).mp ((Modulus.mem_support_iff _ v).mp hv)))⟩
  invFun 𝔟 := ⟨(finrankOneFracEquiv C).symm 𝔟.1, TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr
    fun w hw ↦ by
      let v := (finrankOnePlaceEquiv C).symm w
      have hw' : w = finrankOnePlaceEquiv C v := ((finrankOnePlaceEquiv C).apply_symm_apply w).symm
      rw [hw', ← finrankOneCount_eq C ((finrankOneFracEquiv C).symm 𝔟.1) v,
        (finrankOneFracEquiv C).apply_symm_apply]
      exact TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp 𝔟.2 v
        ((Modulus.mem_support_iff _ v).mpr
          ((placeEquiv_dvd_iff C v 𝔫.1).mpr (hw' ▸ (Modulus.mem_support_iff _ w).mp hw)))⟩
  left_inv _ := Subtype.ext ((finrankOneFracEquiv C).symm_apply_apply _)
  right_inv _ := Subtype.ext ((finrankOneFracEquiv C).apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (map_mul (finrankOneFracEquiv C) _ _)

theorem finrankOneIsCongrOne_iff (C : FinrankOneCore F) (𝔫 : (Ideal (𝓞 F))⁰) (x : Fˣ) :
    IsCongrOne (narrowRayModulus 𝔫) x ↔
      IsCongrOne (narrowRayModulus (finrankOneIdealEquiv C 𝔫)) (Units.map C.e.toMonoidHom x) := by
  rw [isCongrOne_iff, isCongrOne_iff]
  refine and_congr ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩ ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · have hw := (placeEquiv_dvd_iff C v 𝔫.1).mp hv
    rw [exponent_placeEquiv_eq]
    have hx : (Units.map C.e.toMonoidHom x : ℚ) - 1 = C.e ((x : F) - 1) := by simp
    rw [hx, finrankOneValuation_eq]
    exact h _ hw
  · let v := (finrankOnePlaceEquiv C).symm w
    have hw' : w = finrankOnePlaceEquiv C v := ((finrankOnePlaceEquiv C).apply_symm_apply w).symm
    have hv := (placeEquiv_dvd_iff C v 𝔫.1).mpr (hw' ▸ hw)
    rw [hw', ← exponent_placeEquiv_eq C 𝔫 v, ← finrankOneValuation_eq C v]
    simpa [map_sub] using h v hv
  · obtain ⟨wF, hwF⟩ := w
    have h1 := h ⟨C.wF, NumberField.IsTotallyReal.isReal _⟩ (mem_narrowModulus_infinitePart _)
    have hw_eq : wF = Rat.infinitePlace := rat_infinitePlace_uniq wF
    subst hw_eq
    have hreal : InfinitePlace.embedding_of_isReal hwF ((Units.map C.e.toMonoidHom x : ℚ)) =
        InfinitePlace.embedding_of_isReal (NumberField.IsTotallyReal.isReal C.wF) (x : F) := by
      change realEmb Rat.infinitePlace (C.e (x : F)) = realEmb C.wF (x : F)
      exact (C.hreal (x : F)).symm
    rwa [hreal]
  · obtain ⟨wF, hwF⟩ := w
    have h1 := h ⟨Rat.infinitePlace, NumberField.IsTotallyReal.isReal _⟩
      (mem_narrowModulus_infinitePart _)
    have hw_eq : wF = C.wF := C.hwF wF
    subst hw_eq
    have hreal : InfinitePlace.embedding_of_isReal hwF (x : F) =
        InfinitePlace.embedding_of_isReal (NumberField.IsTotallyReal.isReal Rat.infinitePlace)
          (Units.map C.e.toMonoidHom x : ℚ) := by
      change realEmb C.wF (x : F) = realEmb Rat.infinitePlace (C.e (x : F))
      exact C.hreal (x : F)
    rwa [hreal]

/-- Narrow ray class group isomorphism `G_𝔫^+(F) ≃* G_{𝔫_ℚ}^+(ℚ)` for `[F : ℚ] = 1`. -/
def finrankOneRayEquiv (C : FinrankOneCore F) (𝔫 : (Ideal (𝓞 F))⁰) :
    NarrowRayClassGroup 𝔫 ≃* NarrowRayClassGroup (finrankOneIdealEquiv C 𝔫) :=
  let eI := finrankOneIdealsPrimeToEquiv C 𝔫
  let toRay : NarrowRayClassGroup 𝔫 →* NarrowRayClassGroup (finrankOneIdealEquiv C 𝔫) :=
    rayClassLift ((rayClassMk (narrowRayModulus (finrankOneIdealEquiv C 𝔫))).comp eI.toMonoidHom)
      fun 𝔞 h𝔞 ↦ by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, rayClassMk_eq_one_iff, mem_ray_iff]
        obtain ⟨x, hx, hxa⟩ := mem_ray_iff.mp h𝔞
        refine ⟨Units.map C.e.toMonoidHom x, (finrankOneIsCongrOne_iff C 𝔫 x).mp hx, ?_⟩
        change (toPrincipalIdeal (𝓞 ℚ) ℚ) ((Units.map C.e.toMonoidHom) x) = (eI 𝔞).1
        rw [← finrankOneFracEquiv_toPrincipalIdeal, hxa]
        rfl
  let invRay : NarrowRayClassGroup (finrankOneIdealEquiv C 𝔫) →* NarrowRayClassGroup 𝔫 :=
    rayClassLift ((rayClassMk (narrowRayModulus 𝔫)).comp eI.symm.toMonoidHom)
      fun 𝔟 h𝔟 ↦ by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, rayClassMk_eq_one_iff, mem_ray_iff]
        obtain ⟨y, hy, hyb⟩ := mem_ray_iff.mp h𝔟
        let x : Fˣ := Units.map C.e.symm.toMonoidHom y
        have hxy : Units.map C.e.toMonoidHom x = y := Units.ext (C.e.apply_symm_apply y)
        refine ⟨x, (finrankOneIsCongrOne_iff C 𝔫 x).mpr (hxy ▸ hy), ?_⟩
        apply (finrankOneFracEquiv C).injective
        change finrankOneFracEquiv C (toPrincipalIdeal (𝓞 F) F x) =
          finrankOneFracEquiv C (eI.symm 𝔟).1
        rw [show (finrankOneFracEquiv C) (eI.symm 𝔟).1 = 𝔟.1 from
          Subtype.ext_iff.mp (eI.apply_symm_apply 𝔟),
          finrankOneFracEquiv_toPrincipalIdeal, hxy, hyb]
  { toFun := toRay
    invFun := invRay
    left_inv a := by
      obtain ⟨𝔞, rfl⟩ := rayClassMk_surjective _ a
      simp [toRay, invRay]
    right_inv b := by
      obtain ⟨𝔟, rfl⟩ := rayClassMk_surjective _ b
      simp [toRay, invRay]
    map_mul' := map_mul toRay }

theorem finrankOneRayEquiv_rayClassMk (C : FinrankOneCore F) (𝔫 : (Ideal (𝓞 F))⁰)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) :
    finrankOneRayEquiv C 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞) =
      rayClassMk (narrowRayModulus (finrankOneIdealEquiv C 𝔫))
        (finrankOneIdealsPrimeToEquiv C 𝔫 𝔞) := by
  change rayClassLift _ _ (rayClassMk _ 𝔞) = _
  simp

theorem finrankOnePrimeToIdele_mem_K1 (C : FinrankOneCore F) (𝔫 : (Ideal (𝓞 F))⁰)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) :
    (scalarGL (Units.map C.eA.toMonoidHom (primeToIdele 𝔫 𝔞) *
        (primeToIdele (finrankOneIdealEquiv C 𝔫) (finrankOneIdealsPrimeToEquiv C 𝔫 𝔞))⁻¹) :
        GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) ∈ K1 (finrankOneIdealEquiv C 𝔫) := by
  let 𝔫ℚ : (Ideal (𝓞 ℚ))⁰ := finrankOneIdealEquiv C 𝔫
  let 𝔞ℚ : idealsPrimeTo (narrowRayModulus 𝔫ℚ) := finrankOneIdealsPrimeToEquiv C 𝔫 𝔞
  obtain ⟨𝔞', hK⟩ := C.hdia_tr 𝔫 𝔞
  have heq : 𝔞' = 𝔞ℚ := by
    have hdet_int : Units.map C.eA.toMonoidHom (primeToIdele 𝔫 𝔞) * (primeToIdele 𝔫ℚ 𝔞')⁻¹ ∈
        integralUnits (𝓞 ℚ) ℚ := by
      have hval (z : (𝔸ᶠ[𝓞 ℚ, ℚ])ˣ) :
          ((scalarGL z : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) 0 0 =
            (z : 𝔸ᶠ[𝓞 ℚ, ℚ]) := by
        simp [scalarGL]
      rw [mem_integralUnits_iff_val_mem_and_inv_mem, mem_integralAdeles, mem_integralAdeles]
      refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
      · have h1 := mem_integralAdeles.mp ((mem_level1_iff.mp hK).1 0 0) v
        change ((scalarGL (Units.map C.eA.toMonoidHom (primeToIdele 𝔫 𝔞) *
          (primeToIdele 𝔫ℚ 𝔞')⁻¹) : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) :
            Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) 0 0 v ∈ adicCompletionIntegers ℚ v at h1
        rw [hval] at h1
        exact h1
      · have h2 := mem_integralAdeles.mp ((mem_level1_iff.mp hK).2.1 0 0) v
        change (((scalarGL (Units.map C.eA.toMonoidHom (primeToIdele 𝔫 𝔞) *
          (primeToIdele 𝔫ℚ 𝔞')⁻¹))⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) :
            Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) 0 0 v ∈ adicCompletionIntegers ℚ v at h2
        rw [← map_inv scalarGL, hval] at h2
        exact h2
    have hfrac_eq : toFractionalIdeal (Units.map C.eA.toMonoidHom (primeToIdele 𝔫 𝔞)) = 𝔞'.1 := by
      have h0 : toFractionalIdeal (Units.map C.eA.toMonoidHom (primeToIdele 𝔫 𝔞) *
          (primeToIdele 𝔫ℚ 𝔞')⁻¹) = 1 :=
        MonoidHom.mem_ker.mp ((ker_toFractionalIdeal (R := 𝓞 ℚ) (K := ℚ)).symm ▸ hdet_int)
      rw [map_mul, map_inv, mul_inv_eq_one] at h0
      exact h0.trans (toFractionalIdeal_primeToIdele 𝔫ℚ 𝔞')
    have hx_frac : toFractionalIdeal (Units.map C.eA.toMonoidHom (primeToIdele 𝔫 𝔞)) = 𝔞ℚ.1 := by
      obtain ⟨c, hc⟩ := (NarrowClassGroup.toClassGroup_surjective (K := F))
        (ClassGroup.mk F (toFractionalIdeal (primeToIdele 𝔫 𝔞)))
      have hmk : ClassGroup.mk F (toFractionalIdeal (primeToIdele 𝔫 𝔞)) = 1 := by
        have : c = 1 := @Subsingleton.elim _ C.hsub_nc c 1
        rw [← hc, this, map_one]
      obtain ⟨α, hα⟩ := ClassGroup.mk_eq_one_iff.mp hmk
      have hα0 : α ≠ 0 := fun h ↦ Units.ne_zero (toFractionalIdeal (primeToIdele 𝔫 𝔞))
        (FractionalIdeal.ext fun z ↦ by
          change z ∈ ((toFractionalIdeal (primeToIdele 𝔫 𝔞)).1 : Submodule (𝓞 F) F) ↔
            z ∈ (0 : FractionalIdeal (𝓞 F)⁰ F)
          rw [hα, h]
          simp)
      let uα : Fˣ := Units.mk0 α hα0
      have hI : toFractionalIdeal (primeToIdele 𝔫 𝔞) = toPrincipalIdeal (𝓞 F) F uα :=
        Units.ext (by
          rw [coe_toPrincipalIdeal]
          refine FractionalIdeal.ext fun z ↦ ?_
          change z ∈ ((toFractionalIdeal (primeToIdele 𝔫 𝔞)).1 : Submodule (𝓞 F) F) ↔
            z ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (uα : F)
          rw [hα, FractionalIdeal.mem_spanSingleton, Submodule.mem_span_singleton]
          rfl)
      have hw : primeToIdele 𝔫 𝔞 * (unitEmbedding (𝓞 F) F uα)⁻¹ ∈ integralUnits (𝓞 F) F := by
        rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv,
          toFractionalIdeal_unitEmbedding, hI, mul_inv_cancel]
      have hwℚ : Units.map C.eA.toMonoidHom (primeToIdele 𝔫 𝔞 * (unitEmbedding (𝓞 F) F uα)⁻¹) ∈
          integralUnits (𝓞 ℚ) ℚ := by
        rw [mem_integralUnits_iff_val_mem_and_inv_mem] at hw ⊢
        refine ⟨(C.heA_int _).mpr hw.1, ?_⟩
        rw [← map_inv]
        exact (C.heA_int _).mpr hw.2
      have hw_ker : toFractionalIdeal (Units.map C.eA.toMonoidHom
            (primeToIdele 𝔫 𝔞 * (unitEmbedding (𝓞 F) F uα)⁻¹)) = 1 :=
        MonoidHom.mem_ker.mp ((ker_toFractionalIdeal (R := 𝓞 ℚ) (K := ℚ)).symm ▸ hwℚ)
      have hue : Units.map C.eA.toMonoidHom (unitEmbedding (𝓞 F) F uα) =
          unitEmbedding (𝓞 ℚ) ℚ (Units.map C.e.toMonoidHom uα) := Units.ext (C.heA_alg uα)
      rw [map_mul, map_inv, hue] at hw_ker
      rw [map_mul, map_inv, mul_inv_eq_one] at hw_ker
      rw [hw_ker, toFractionalIdeal_unitEmbedding, ← finrankOneFracEquiv_toPrincipalIdeal, ← hI,
        toFractionalIdeal_primeToIdele]
      rfl
    exact Subtype.ext (hfrac_eq.symm.trans hx_frac)
  change (scalarGL (Units.map C.eA.toMonoidHom (primeToIdele 𝔫 𝔞) *
    (primeToIdele 𝔫ℚ 𝔞ℚ)⁻¹) : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) ∈ K1 𝔫ℚ
  rw [← heq]
  exact hK

end RayClassEquiv

end Lib.HilbertModularForms.Geometry.Engine
