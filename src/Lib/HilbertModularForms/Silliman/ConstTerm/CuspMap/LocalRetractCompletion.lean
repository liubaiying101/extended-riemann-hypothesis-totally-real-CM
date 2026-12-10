module

public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.MultiCuspCharts
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Adic Completeness of Local Retracts and DVR Point Rings

Commutative algebra for completed-stalk retractions covering both closed char-`p` and generic
char-`0` boundary points uniformly:
1. `cuspPointRing O s y`: `Localization.AtPrime (s y : PrimeSpectrum O).asIdeal` (`≃+* O` at closed
   char-`p` points, `≃+* FractionRing O` at generic char-`0` points).
2. `isAdicComplete_maximalIdeal_localizationAtPrime`: for any complete DVR `O` and any `x : Spec O`,
   `Localization.AtPrime x.asIdeal` is `maximalIdeal`-adically complete.
3. `completedRetractEquiv` & `completedRetractRingHom`: for any local retract `f : R →+* S`
   (`f ∘ g = id_S`), `AdicCompletion (maximalIdeal R) S ≃+ S`, intertwining `a • _` with
   multiplication by `completedRetractRingHom f a` and `lsmul s₀` with `s₀ * _`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open scoped Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap

section LocalRetractCompletion

/-- Prime spectrum point `s y : PrimeSpectrum O` for a morphism `s : Y ⟶ Spec (.of O)`. -/
abbrev cuspPointPrime (O : Type) [CommRing O] {Y : Scheme.{0}}
    (s : Y ⟶ Spec (.of O)) (y : Y) : PrimeSpectrum O :=
  s y

/-- Unified target coefficient ring at a point `y : Y` over `Spec O`: equals `O` at closed char-`p`
points and `FractionRing O` at generic char-`0` points. -/
abbrev cuspPointRing (O : Type) [CommRing O] {Y : Scheme.{0}}
    (s : Y ⟶ Spec (.of O)) (y : Y) : Type :=
  Localization.AtPrime (cuspPointPrime O s y).asIdeal

/-- Every commutative ring is `⊥`-adically complete. -/
theorem isAdicComplete_bot (S : Type*) [CommRing S] : IsAdicComplete (⊥ : Ideal S) S where
  toIsHausdorff := ⟨fun x h ↦ by
    have h1 := h 1
    rw [pow_one, smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.mem_bot] at h1
    exact h1⟩
  toIsPrecomplete := ⟨fun f hf ↦ ⟨f 1, fun n ↦ by
    cases n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, smul_eq_mul, Ideal.mul_top, SModEq.sub_mem]
      exact Submodule.mem_top
    | succ k =>
      have h1 := hf (Nat.succ_le_succ (Nat.zero_le k))
      rw [pow_one, smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.mem_bot] at h1
      rw [sub_eq_zero.mp h1]⟩⟩

/-- Transport `IsAdicComplete (maximalIdeal _)` along a ring isomorphism. -/
theorem isAdicComplete_of_ringEquiv {O S : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] [CommRing S] [IsLocalRing S] (e : O ≃+* S) :
    IsAdicComplete (maximalIdeal S) S := by
  have hmax : (maximalIdeal O).map e.toRingHom = maximalIdeal S := by
    ext s
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    constructor
    · rintro ⟨o, ho, rfl⟩
      exact (mem_maximalIdeal _).mpr fun hu ↦
        (mem_maximalIdeal _).mp ho (by
          have := hu.map e.symm.toRingHom
          simpa using this)
    · intro hs
      refine ⟨e.symm s, (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hs ?_,
        e.apply_symm_apply s⟩
      simpa using hu.map e.toRingHom
  have hmem (n : ℕ) (a : O) : a ∈ maximalIdeal O ^ n ↔ e a ∈ maximalIdeal S ^ n := by
    rw [← hmax, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨fun ha ↦ ⟨a, ha, rfl⟩, by rintro ⟨b, hb, hba⟩; rwa [← e.injective hba]⟩
  exact
    { toIsHausdorff := ⟨fun x h ↦ e.symm.injective <| by
        rw [map_zero]
        refine (IsHausdorff.eq_iff_smodEq (I := maximalIdeal O)).mpr fun n ↦ ?_
        rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, hmem n, e.apply_symm_apply]
        have hn := h n
        rwa [SModEq.zero, smul_eq_mul, Ideal.mul_top] at hn⟩
      toIsPrecomplete := ⟨fun f hf ↦ by
        obtain ⟨L₀, hL₀⟩ := (inferInstance : IsPrecomplete (maximalIdeal O) O).prec
          (f := fun n ↦ e.symm (f n)) fun {m n} hmn ↦ by
            rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hmem m, map_sub,
              e.apply_symm_apply, e.apply_symm_apply]
            have h := hf hmn
            rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
        refine ⟨e L₀, fun n ↦ ?_⟩
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
        have hn := hL₀ n
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hmem n, map_sub, e.apply_symm_apply] at hn
        exact hn⟩ }

/-- For any complete DVR `O` and any `x : PrimeSpectrum O` (closed char `p` OR generic char `0`),
`Localization.AtPrime x.asIdeal` is `maximalIdeal`-adically complete. -/
theorem isAdicComplete_maximalIdeal_localizationAtPrime {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] (x : PrimeSpectrum O) :
    IsAdicComplete (maximalIdeal (Localization.AtPrime x.asIdeal)) (Localization.AtPrime x.asIdeal) := by
  rcases dvr_spec_eq_closed_or_generic (show Spec (.of O) from x) with hcl | hgen
  · have hmax_eq : x.asIdeal = maximalIdeal O := congrArg PrimeSpectrum.asIdeal hcl
    have hbij : Function.Bijective (algebraMap O (Localization.AtPrime x.asIdeal)) := by
      constructor
      · refine IsLocalization.injective (M := x.asIdeal.primeCompl)
            (Localization.AtPrime x.asIdeal) fun a ha ↦ ?_
        have hu : IsUnit a := IsLocalRing.notMem_maximalIdeal.mp (hmax_eq ▸ ha)
        exact mem_nonZeroDivisors_of_ne_zero hu.ne_zero
      · intro z
        obtain ⟨⟨a, u⟩, rfl⟩ := IsLocalization.mk'_surjective x.asIdeal.primeCompl z
        have hu' : (u : O) ∉ maximalIdeal O := by rw [← hmax_eq]; exact u.2
        obtain ⟨v, hv⟩ := IsLocalRing.notMem_maximalIdeal.mp hu'
        refine ⟨a * (v⁻¹ : Oˣ), ?_⟩
        rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, mul_assoc, ← hv, Units.inv_mul, mul_one]
    exact isAdicComplete_of_ringEquiv (RingEquiv.ofBijective _ hbij)
  · have hbot : x.asIdeal = ⊥ := by
      have h := congrArg PrimeSpectrum.asIdeal hgen
      rw [genericPoint_eq_bot_of_affine] at h
      exact h
    have hmax_bot : maximalIdeal (Localization.AtPrime x.asIdeal) = ⊥ := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal x.asIdeal (Localization.AtPrime x.asIdeal)]
      have hmap : Ideal.map (algebraMap O (Localization.AtPrime x.asIdeal)) x.asIdeal =
          Ideal.map (algebraMap O (Localization.AtPrime x.asIdeal)) ⊥ :=
        congrArg (Ideal.map _) hbot
      rw [hmap, Ideal.map_bot]
    rw [hmax_bot]
    exact isAdicComplete_bot _

/-- For a local ring retract `f : R →+* S` (`f ∘ g = id_S`), `maximalIdeal R` maps onto
`maximalIdeal S`. -/
theorem map_maximalIdeal_of_localRetract {R S : Type} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] (g : S →+* R) [IsLocalHom g]
    (hfg : f.comp g = RingHom.id S) :
    (maximalIdeal R).map f = maximalIdeal S := by
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.mpr fun r hr ↦
      (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hr (isUnit_of_map_unit f r hu)
  · intro s hs
    have hgs : g s ∈ maximalIdeal R :=
      (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hs (isUnit_of_map_unit g s hu)
    have h := Ideal.mem_map_of_mem f hgs
    rwa [← RingHom.comp_apply, hfg, RingHom.id_apply] at h

theorem pow_smul_top_carrier_of_localRetract {R S : Type} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] (g : S →+* R) [IsLocalHom g]
    (hfg : f.comp g = RingHom.id S) (n : ℕ) :
    letI : Module R S := Module.compHom S f
    ∀ s : S, s ∈ ((maximalIdeal R ^ n) • (⊤ : Submodule R S)) ↔ s ∈ maximalIdeal S ^ n := by
  let _ : Module R S := Module.compHom S f
  have hmap : (maximalIdeal R ^ n).map f = maximalIdeal S ^ n := by
    rw [Ideal.map_pow, map_maximalIdeal_of_localRetract f g hfg]
  intro s
  rw [← hmap]
  constructor
  · intro hs
    refine Submodule.smul_induction_on hs (fun r hr t _ ↦ ?_)
      (fun _ _ h₁ h₂ ↦ Ideal.add_mem _ h₁ h₂)
    change f r * t ∈ _
    exact Ideal.mul_mem_right t _ (Ideal.mem_map_of_mem f hr)
  · intro hs
    refine Submodule.span_induction (fun x hx ↦ ?_) (Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
      (fun c x _ hx ↦ ?_) hs
    · rcases hx with ⟨r, hr, rfl⟩
      have h1 : f r = r • (1 : S) := by change f r = f r * 1; rw [mul_one]
      rw [h1]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · have hc : c • x = g c • x := by
        change c * x = f (g c) * x
        rw [← RingHom.comp_apply, hfg, RingHom.id_apply]
      rw [hc]
      exact Submodule.smul_mem _ (g c) hx

theorem isAdicComplete_of_localRetract {R S : Type} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (f : R →+* S) [IsLocalHom f] (g : S →+* R) [IsLocalHom g] (hfg : f.comp g = RingHom.id S) :
    letI : Module R S := Module.compHom S f
    IsAdicComplete (maximalIdeal R) S := by
  let _ : Module R S := Module.compHom S f
  have hc := pow_smul_top_carrier_of_localRetract f g hfg
  exact
    { toIsHausdorff := ⟨fun x h ↦ (IsHausdorff.eq_iff_smodEq (I := maximalIdeal S)).mpr fun n ↦ by
        rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← hc n]
        exact SModEq.zero.mp (h n)⟩
      toIsPrecomplete := ⟨fun u hu ↦ by
        obtain ⟨L, hL⟩ := (inferInstance : IsPrecomplete (maximalIdeal S) S).prec (f := u)
          fun {m n} hmn ↦ by
          rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← hc m]
          exact SModEq.sub_mem.mp (hu hmn)
        exact ⟨L, fun n ↦ SModEq.sub_mem.mpr ((hc n _).mpr (by
          have hn := hL n; rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hn))⟩⟩ }

/-- Canonical ring equivalence `S ≃+* AdicCompletion I S` when `S` is `I`-adically complete. -/
def ringEquivAdicCompletionOfIsAdicComplete {S : Type*} [CommRing S] (I : Ideal S)
    [IsAdicComplete I S] : S ≃+* AdicCompletion I S :=
  RingEquiv.ofBijective (algebraMap S (AdicCompletion I S))
    ⟨AdicCompletion.of_injective I S, AdicCompletion.of_surjective I S⟩

/-- Completed ring homomorphism `AdicCompletion (maximalIdeal R) R →+* S` induced by a local hom
`f : R →+* S` into a `maximalIdeal S`-adically complete local ring `S`. -/
def completedRetractRingHom {R S : Type} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (f : R →+* S) [IsLocalHom f] :
    AdicCompletion (maximalIdeal R) R →+* S :=
  have hle : (maximalIdeal R).map f ≤ maximalIdeal S :=
    Ideal.map_le_iff_le_comap.mpr fun r hr ↦
      (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hr (isUnit_of_map_unit f r hu)
  (ringEquivAdicCompletionOfIsAdicComplete (maximalIdeal S)).symm.toRingHom.comp
    (adicCompletionLiftQuotHom (maximalIdeal R) (maximalIdeal S) f hle)

theorem completedRetractRingHom_of {R S : Type} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (f : R →+* S) [IsLocalHom f] (r : R) :
    completedRetractRingHom f (AdicCompletion.of (maximalIdeal R) R r) = f r := by
  have hle : (maximalIdeal R).map f ≤ maximalIdeal S :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hx (isUnit_of_map_unit f x hu)
  dsimp only [completedRetractRingHom, RingHom.comp_apply, RingEquiv.coe_toRingHom]
  have h1 : adicCompletionLiftQuotHom (maximalIdeal R) (maximalIdeal S) f hle
      (AdicCompletion.of (maximalIdeal R) R r) = AdicCompletion.of (maximalIdeal S) S (f r) :=
    AdicCompletion.ext fun k ↦ adicCompletionLiftQuotHom_val _ _ f hle _ k r rfl
  rw [h1]
  exact (ringEquivAdicCompletionOfIsAdicComplete (maximalIdeal S)).symm_apply_apply (f r)

/-- Canonical additive equivalence `AdicCompletion (maximalIdeal R) S ≃+ S` for a local retract. -/
def completedRetractEquiv {R S : Type} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (f : R →+* S) [IsLocalHom f] (g : S →+* R) [IsLocalHom g] (hfg : f.comp g = RingHom.id S) :
    letI : Module R S := Module.compHom S f
    AdicCompletion (maximalIdeal R) S ≃+ S :=
  letI : Module R S := Module.compHom S f
  haveI : IsAdicComplete (maximalIdeal R) S := isAdicComplete_of_localRetract f g hfg
  (AddEquiv.ofBijective (AdicCompletion.of (maximalIdeal R) S).toAddMonoidHom
    ⟨AdicCompletion.of_injective (maximalIdeal R) S,
     AdicCompletion.of_surjective (maximalIdeal R) S⟩).symm

theorem completedRetractEquiv_of {R S : Type} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (f : R →+* S) [IsLocalHom f] (g : S →+* R) [IsLocalHom g] (hfg : f.comp g = RingHom.id S)
    (m : S) :
    letI : Module R S := Module.compHom S f
    completedRetractEquiv f g hfg (AdicCompletion.of (maximalIdeal R) S m) = m := by
  let _ : Module R S := Module.compHom S f
  exact (completedRetractEquiv f g hfg).apply_symm_apply m

theorem completedRetractEquiv_smul {R S : Type} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (f : R →+* S) [IsLocalHom f] (g : S →+* R) [IsLocalHom g] (hfg : f.comp g = RingHom.id S)
    (a : AdicCompletion (maximalIdeal R) R)
    (z : letI : Module R S := Module.compHom S f; AdicCompletion (maximalIdeal R) S) :
    letI : Module R S := Module.compHom S f
    completedRetractEquiv f g hfg (a • z) =
      completedRetractRingHom f a * completedRetractEquiv f g hfg z := by
  let _ : Module R S := Module.compHom S f
  have _ : IsAdicComplete (maximalIdeal R) S := isAdicComplete_of_localRetract f g hfg
  obtain ⟨m, rfl⟩ := AdicCompletion.of_surjective (maximalIdeal R) S z
  rw [completedRetractEquiv_of]
  refine (completedRetractEquiv f g hfg).symm.injective ?_
  rw [AddEquiv.symm_apply_apply]
  change a • AdicCompletion.of (maximalIdeal R) S m =
    AdicCompletion.of (maximalIdeal R) S (completedRetractRingHom f a * m)
  apply AdicCompletion.ext; intro k
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (a.val k)
  have h1 : (a • AdicCompletion.of (maximalIdeal R) S m).val k =
      Submodule.Quotient.mk (f r * m) := by
    have hsm : (a • AdicCompletion.of (maximalIdeal R) S m).val k =
        a.val k • (AdicCompletion.of (maximalIdeal R) S m).val k := rfl
    rw [hsm, ← hr]
    rfl
  rw [h1]
  change Submodule.Quotient.mk (f r * m) = Submodule.Quotient.mk (completedRetractRingHom f a * m)
  rw [Submodule.Quotient.eq, pow_smul_top_carrier_of_localRetract f g hfg k, ← sub_mul]
  refine Ideal.mul_mem_right m _ ?_
  have hlift : (AdicCompletion.of (maximalIdeal S) S (completedRetractRingHom f a)).val k =
      Submodule.Quotient.mk (f r) := by
    have hle : (maximalIdeal R).map f ≤ maximalIdeal S :=
      Ideal.map_le_iff_le_comap.mpr fun x hx ↦
        (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hx (isUnit_of_map_unit f x hu)
    have heq := (ringEquivAdicCompletionOfIsAdicComplete (maximalIdeal S)).apply_symm_apply
      (adicCompletionLiftQuotHom (maximalIdeal R) (maximalIdeal S) f hle a)
    have hk := congrArg (fun u : AdicCompletion (maximalIdeal S) S ↦ u.val k) heq
    exact hk.trans (adicCompletionLiftQuotHom_val _ _ f hle a k r hr.symm)
  have hsub : Submodule.Quotient.mk (p := maximalIdeal S ^ k • (⊤ : Submodule S S))
      (f r - completedRetractRingHom f a) = 0 := by
    rw [Submodule.Quotient.mk_sub, sub_eq_zero]
    exact hlift.symm
  rw [Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top] at hsub
  exact hsub

theorem completedRetractEquiv_map_lsmul {R S : Type} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (f : R →+* S) [IsLocalHom f] (g : S →+* R) [IsLocalHom g] (hfg : f.comp g = RingHom.id S)
    (s₀ : S)
    (z : letI : Module R S := Module.compHom S f; AdicCompletion (maximalIdeal R) S) :
    letI : Module R S := Module.compHom S f
    let mulS : S →ₗ[R] S :=
      { toFun := fun x ↦ s₀ * x
        map_add' := mul_add s₀
        map_smul' := fun r x ↦ by change s₀ * (f r * x) = f r * (s₀ * x); ring }
    completedRetractEquiv f g hfg (AdicCompletion.map (maximalIdeal R) mulS z) =
      s₀ * completedRetractEquiv f g hfg z := by
  let _ : Module R S := Module.compHom S f
  have _ : IsAdicComplete (maximalIdeal R) S := isAdicComplete_of_localRetract f g hfg
  obtain ⟨m, rfl⟩ := AdicCompletion.of_surjective (maximalIdeal R) S z
  dsimp only
  rw [AdicCompletion.map_of, completedRetractEquiv_of, completedRetractEquiv_of]
  rfl

end LocalRetractCompletion

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
