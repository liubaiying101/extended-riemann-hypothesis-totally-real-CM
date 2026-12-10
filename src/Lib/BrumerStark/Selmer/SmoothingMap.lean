module

public import Lib.BrumerStark.Core.Defs
import Mathlib.Tactic.Lemma

/-!
# Residue-Unit Dual Modules and Ray-Class Maps for One-Prime Smoothing Shifts

Defines:
* `mapResidueRing`, `mapResidueUnits`, `residueUnitsDualRep`, `residueUnitsDualModule`:
  the `ℤ[Gal(H/F)]`-module `((𝓞 H ⧸ v 𝓞_H)ˣ)^∨`.
* `rayDualIncl` and `rayDualIncl_injective`: canonical injection `Cl^{T₀}(H)^∨ ↪ Cl^T(H)^∨`.
* `smoothingCRTUnits`, `residueUnitsToRayClass`, and `residueUnitsToRayClass_map`:
  `G`-equivariant homomorphism `(𝓞 H ⧸ v 𝓞_H)ˣ →* Cl^{insert v T₀}(H)`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.NumberFieldArithmetic
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct nonZeroDivisors
  IsMulCommutative Classical

namespace Lib.BrumerStark

section SmoothingMap

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

lemma map_rayIdeal (v : HeightOneSpectrum (𝓞 F)) (σ : H ≃ₐ[F] H) :
    Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom (rayIdeal F H v) =
      rayIdeal F H v := by
  rw [rayIdeal, Ideal.map_map]
  congr 1
  exact RingHom.ext fun x ↦ Subtype.ext (σ.commutes (x : F))

/-- Galois action of `σ : Gal(H/F)` on the residue ring `𝓞 H ⧸ v 𝓞_H`. -/
def mapResidueRing (v : HeightOneSpectrum (𝓞 F)) (σ : H ≃ₐ[F] H) :
    (𝓞 H ⧸ rayIdeal F H v) ≃+* (𝓞 H ⧸ rayIdeal F H v) :=
  Ideal.quotientEquiv (rayIdeal F H v) (rayIdeal F H v)
    (RingOfIntegers.mapRingEquiv σ.toRingEquiv) (map_rayIdeal F H v σ).symm

@[simp]
lemma mapResidueRing_mk (v : HeightOneSpectrum (𝓞 F)) (σ : H ≃ₐ[F] H) (x : 𝓞 H) :
    mapResidueRing F H v σ (Ideal.Quotient.mk (rayIdeal F H v) x) =
      Ideal.Quotient.mk (rayIdeal F H v) (RingOfIntegers.mapRingEquiv σ.toRingEquiv x) :=
  rfl

/-- Galois action of `σ : Gal(H/F)` on `(𝓞 H ⧸ v 𝓞_H)ˣ`. -/
def mapResidueUnits (v : HeightOneSpectrum (𝓞 F)) (σ : H ≃ₐ[F] H) :
    (𝓞 H ⧸ rayIdeal F H v)ˣ ≃* (𝓞 H ⧸ rayIdeal F H v)ˣ :=
  Units.mapEquiv (mapResidueRing F H v σ).toMulEquiv

/-- Contragredient `Gal(H/F)`-representation on `((𝓞 H ⧸ v 𝓞_H)ˣ)^∨`. -/
def residueUnitsDualRep (v : HeightOneSpectrum (𝓞 F)) :
    Representation ℤ (H ≃ₐ[F] H)
      (Additive (𝓞 H ⧸ rayIdeal F H v)ˣ →+ AddCircle (1 : ℚ)) where
  toFun σ :=
    (AddMonoidHom.mk'
      (fun χ : Additive (𝓞 H ⧸ rayIdeal F H v)ˣ →+ AddCircle (1 : ℚ) ↦
        χ.comp (mapResidueUnits F H v σ⁻¹).toMonoidHom.toAdditive)
      (fun _ _ ↦ rfl)).toIntLinearMap
  map_one' := LinearMap.ext fun χ ↦ AddMonoidHom.ext fun u ↦ by
    change χ (Additive.ofMul (mapResidueUnits F H v (1 : H ≃ₐ[F] H)⁻¹ (Additive.toMul u))) = χ u
    congr 1; apply Additive.toMul.injective; apply Units.ext
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (Additive.toMul u).val
    change mapResidueRing F H v 1⁻¹ (Additive.toMul u).val = (Additive.toMul u).val
    rw [← hx, mapResidueRing_mk]; congr 1
  map_mul' σ τ := LinearMap.ext fun χ ↦ AddMonoidHom.ext fun u ↦ by
    change χ (Additive.ofMul (mapResidueUnits F H v (σ * τ)⁻¹ (Additive.toMul u))) =
      χ (Additive.ofMul (mapResidueUnits F H v τ⁻¹ (mapResidueUnits F H v σ⁻¹ (Additive.toMul u))))
    congr 1; apply Additive.toMul.injective; apply Units.ext
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (Additive.toMul u).val
    change mapResidueRing F H v (σ * τ)⁻¹ (Additive.toMul u).val =
      mapResidueRing F H v τ⁻¹ (mapResidueRing F H v σ⁻¹ (Additive.toMul u).val)
    rw [← hx, mapResidueRing_mk, mapResidueRing_mk, mapResidueRing_mk]; congr 1

/-- The Pontryagin dual `((𝓞 H ⧸ v 𝓞_H)ˣ)^∨` as a `ℤ[Gal(H/F)]`-module. -/
abbrev residueUnitsDualModule (v : HeightOneSpectrum (𝓞 F)) : Type :=
  (residueUnitsDualRep F H v).asModule

lemma rayModulusDvd {T₀ T : Finset (HeightOneSpectrum (𝓞 F))} (hT : T₀ ⊆ T) :
    smoothingModulusT F H T₀ ∣ smoothingModulusT F H T :=
  Modulus.dvd_iff.mpr ⟨Finset.prod_dvd_prod_of_subset _ _ (rayIdeal F H) hT, by
    simp [smoothingModulusT]⟩

lemma classMap_rayClassAutT {T₀ T : Finset (HeightOneSpectrum (𝓞 F))} (hT : T₀ ⊆ T)
    (σ : H ≃ₐ[F] H) (x : RayClassGroup (smoothingModulusT F H T)) :
    classMap (rayModulusDvd F H hT) (rayClassAutT T σ x) =
      rayClassAutT T₀ σ (classMap (rayModulusDvd F H hT) x) := by
  obtain ⟨J, rfl⟩ := idealClass_surjective (smoothingModulusT F H T) x
  rw [rayClassAutT_idealClass, classMap_idealClass, classMap_idealClass, rayClassAutT_idealClass]
  congr 1; apply Subtype.ext
  simp [coe_integralIdealsPrimeToInclusion, mapIntegralIdealsPrimeToT]

/-- Canonical `ℤ[G]`-linear inclusion `Cl^{T₀}(H)^∨ → Cl^T(H)^∨` dual to `classMap`. -/
def rayDualIncl {T₀ T : Finset (HeightOneSpectrum (𝓞 F))} (hT : T₀ ⊆ T) :
    tauCetiRayDualModuleT F H T₀ →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] tauCetiRayDualModuleT F H T := by
  let e₀ := (tauCetiRayDualRepT F H T₀).asModuleEquiv
  let e₁ := (tauCetiRayDualRepT F H T).asModuleEquiv
  exact
    { toFun := fun χ ↦ e₁.symm ((e₀ χ).comp (classMap (rayModulusDvd F H hT)).toAdditive)
      map_add' := fun _ _ ↦ e₁.injective <| by simp only [map_add, e₁.apply_symm_apply]; rfl
      map_smul' := fun r χ ↦ by
        induction r using MonoidAlgebra.induction_on with
        | of σ =>
          rw [RingHom.id_apply]; apply e₁.injective
          rw [e₁.apply_symm_apply, Representation.asModuleEquiv_map_smul, MonoidAlgebra.of_apply,
            Representation.asAlgebraHom_single, one_smul, Representation.asModuleEquiv_map_smul,
            Representation.asAlgebraHom_single, one_smul, e₁.apply_symm_apply]
          exact AddMonoidHom.ext fun x ↦ congrArg (e₀ χ) (Additive.toMul.injective
            (classMap_rayClassAutT F H hT σ⁻¹ (Additive.toMul x)).symm)
        | add _ _ ha hb =>
          rw [RingHom.id_apply] at ha hb ⊢
          rw [add_smul, add_smul]; apply e₁.injective
          rw [e₁.apply_symm_apply, map_add, map_add, ← ha, ← hb,
            e₁.apply_symm_apply, e₁.apply_symm_apply]; rfl
        | smul _ _ ha =>
          rw [RingHom.id_apply] at ha ⊢
          rw [smul_assoc, smul_assoc]; apply e₁.injective
          rw [e₁.apply_symm_apply, map_zsmul, map_zsmul, ← ha, e₁.apply_symm_apply]; rfl }

theorem rayDualIncl_injective {T₀ T : Finset (HeightOneSpectrum (𝓞 F))} (hT : T₀ ⊆ T) :
    Function.Injective (rayDualIncl F H hT) := by
  let e₀ := (tauCetiRayDualRepT F H T₀).asModuleEquiv
  let e₁ := (tauCetiRayDualRepT F H T).asModuleEquiv
  intro χ₁ χ₂ h
  apply e₀.injective; refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨y, hy⟩ := classMap_surjective (rayModulusDvd F H hT) (Additive.toMul x)
  have h' : e₁ (e₁.symm ((e₀ χ₁).comp (classMap (rayModulusDvd F H hT)).toAdditive)) =
      e₁ (e₁.symm ((e₀ χ₂).comp (classMap (rayModulusDvd F H hT)).toAdditive)) := congrArg e₁ h
  rw [e₁.apply_symm_apply, e₁.apply_symm_apply] at h'
  have hxy := DFunLike.congr_fun h' (Additive.ofMul y)
  change (e₀ χ₁) (Additive.ofMul (classMap (rayModulusDvd F H hT) y)) =
    (e₀ χ₂) (Additive.ofMul (classMap (rayModulusDvd F H hT) y)) at hxy
  simpa [hy] using hxy

lemma isCoprime_rayIdeal_rayIdealT {T₀ : Finset (HeightOneSpectrum (𝓞 F))}
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ T₀) :
    IsCoprime (rayIdeal F H v) (rayIdealT F H T₀) := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hne
  obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal _ hne
  have hMne : M ≠ ⊥ := fun hbot ↦ by
    have h1 : rayIdeal F H v ≤ ⊥ := hbot ▸ le_sup_left.trans hle
    exact (Ideal.map_ne_bot_of_ne_bot (S := 𝓞 H) v.ne_bot) (le_bot_iff.mp h1)
  let w : HeightOneSpectrum (𝓞 H) := ⟨M, hMmax.isPrime, hMne⟩
  have hwv : w.under (𝓞 F) = v := HeightOneSpectrum.ext <|
    ((v.isPrime.isMaximal v.ne_bot).eq_of_le (w.under (𝓞 F)).isPrime.ne_top
      (Ideal.map_le_iff_le_comap.mp (le_sup_left.trans hle))).symm
  have hex : ∀ U : Finset (HeightOneSpectrum (𝓞 F)),
      ∏ u ∈ U, rayIdeal F H u ≤ w.asIdeal → ∃ u ∈ U, rayIdeal F H u ≤ w.asIdeal := by
    intro U; induction U using Finset.induction_on with
    | empty =>
      intro h; exact False.elim (w.isPrime.ne_top (top_le_iff.mp (by simpa [Ideal.one_eq_top] using h)))
    | @insert u U' hu ih =>
      intro h; rw [Finset.prod_insert hu] at h
      by_cases h1 : rayIdeal F H u ≤ w.asIdeal
      · exact ⟨u, Finset.mem_insert_self _ _, h1⟩
      by_cases h2 : ∏ u' ∈ U', rayIdeal F H u' ≤ w.asIdeal
      · obtain ⟨u', hu', hle'⟩ := ih h2; exact ⟨u', Finset.mem_insert_of_mem hu', hle'⟩
      obtain ⟨a, ha, haP⟩ := IsConcreteLE.not_le_iff_exists.mp h1
      obtain ⟨b, hb, hbP⟩ := IsConcreteLE.not_le_iff_exists.mp h2
      exact False.elim ((w.isPrime.mem_or_mem (h (Ideal.mul_mem_mul ha hb))).elim haP hbP)
  obtain ⟨u, huT₀, hdu⟩ := hex T₀ (le_sup_right.trans hle)
  have huv : u = v := hwv ▸ HeightOneSpectrum.ext
    ((u.isPrime.isMaximal u.ne_bot).eq_of_le (w.under (𝓞 F)).isPrime.ne_top
      (Ideal.map_le_iff_le_comap.mp hdu))
  exact hv (huv ▸ huT₀)

/-- CRT equivalence `(𝓞 H ⧸ 𝔪_{insert v T₀})ˣ ≃* (𝓞 H ⧸ v 𝓞_H)ˣ × (𝓞 H ⧸ 𝔪_{T₀})ˣ`. -/
def smoothingCRTUnits {T₀ : Finset (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ T₀) :
    (𝓞 H ⧸ (smoothingModulusT F H (insert v T₀)).finitePart)ˣ ≃*
      (𝓞 H ⧸ rayIdeal F H v)ˣ × (𝓞 H ⧸ (smoothingModulusT F H T₀).finitePart)ˣ :=
  let hfin : (smoothingModulusT F H (insert v T₀)).finitePart =
      rayIdeal F H v * (smoothingModulusT F H T₀).finitePart := Finset.prod_insert hv
  (Units.mapEquiv ((Ideal.quotEquivOfEq hfin).trans
    (Ideal.quotientMulEquivQuotientProd _ _ (isCoprime_rayIdeal_rayIdealT F H hv))).toMulEquiv).trans
    MulEquiv.prodUnits

lemma smoothingCRTUnits_mk {T₀ : Finset (HeightOneSpectrum (𝓞 F))}
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ T₀)
    (u : (𝓞 H ⧸ (smoothingModulusT F H (insert v T₀)).finitePart)ˣ) (x : 𝓞 H)
    (hx : Ideal.Quotient.mk (smoothingModulusT F H (insert v T₀)).finitePart x = u.val) :
    ((smoothingCRTUnits F H hv u).1 : 𝓞 H ⧸ rayIdeal F H v) =
        Ideal.Quotient.mk (rayIdeal F H v) x ∧
      ((smoothingCRTUnits F H hv u).2 : 𝓞 H ⧸ (smoothingModulusT F H T₀).finitePart) =
        Ideal.Quotient.mk (smoothingModulusT F H T₀).finitePart x := by
  have hfin : (smoothingModulusT F H (insert v T₀)).finitePart =
      rayIdeal F H v * rayIdealT F H T₀ := Finset.prod_insert hv
  have h1 : (smoothingCRTUnits F H hv u).1.1 =
      (Ideal.quotientMulEquivQuotientProd _ _ (isCoprime_rayIdeal_rayIdealT F H hv)
        (Ideal.quotEquivOfEq hfin u.1)).1 := rfl
  have h2 : (smoothingCRTUnits F H hv u).2.1 =
      (Ideal.quotientMulEquivQuotientProd _ _ (isCoprime_rayIdeal_rayIdealT F H hv)
        (Ideal.quotEquivOfEq hfin u.1)).2 := rfl
  rw [h1, h2, ← hx, Ideal.quotEquivOfEq_mk, Ideal.quotientMulEquivQuotientProd_fst,
    Ideal.quotientMulEquivQuotientProd_snd]
  exact ⟨rfl, rfl⟩

lemma finiteUnitsMap_eq_smoothingCRTUnits_snd {T₀ : Finset (HeightOneSpectrum (𝓞 F))}
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ T₀)
    (u : (𝓞 H ⧸ (smoothingModulusT F H (insert v T₀)).finitePart)ˣ) :
    finiteUnitsMap (Modulus.dvd_iff.mp (rayModulusDvd F H (Finset.subset_insert v T₀))).1 u =
      (smoothingCRTUnits F H hv u).2 := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective u.val
  apply Units.ext
  rw [coe_finiteUnitsMap, ← hx, Ideal.Quotient.factor_mk, (smoothingCRTUnits_mk F H hv u x hx).2]

private lemma residueRayClass_map {T : Finset (HeightOneSpectrum (𝓞 F))} (σ : H ≃ₐ[F] H)
    (u : (𝓞 H ⧸ (smoothingModulusT F H T).finitePart)ˣ) :
    rayClassAutT T σ (residueRayClass (smoothingModulusT F H T) u) =
      residueRayClass (smoothingModulusT F H T)
        (Units.mapEquiv (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv σ.toRingEquiv)
          (map_ringOfIntegers_smoothingModulusT T σ).symm).toMulEquiv u) := by
  let 𝔪 := smoothingModulusT F H T
  let eO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  by_cases htop : 𝔪.finitePart = ⊤
  · have : Subsingleton (𝓞 H ⧸ 𝔪.finitePart) := Ideal.Quotient.subsingleton_iff.mpr htop
    have hu1 : u = 1 := Units.ext (Subsingleton.elim _ _)
    rw [hu1, map_one, map_one, map_one, map_one]
  obtain ⟨α, hα⟩ := Ideal.Quotient.mk_surjective u.val
  have hcop : IsCoprime (Ideal.span {α}) 𝔪.finitePart := by
    rw [Ideal.isCoprime_iff_sup_eq, eq_top_iff]; intro y _
    obtain ⟨β, hβ⟩ := Ideal.Quotient.mk_surjective u⁻¹.val
    have hmul : Ideal.Quotient.mk 𝔪.finitePart (α * β - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hα, hβ]; exact sub_eq_zero.mpr (by exact_mod_cast u.mul_inv)
    have hmem : α * β - 1 ∈ 𝔪.finitePart := Ideal.Quotient.eq_zero_iff_mem.mp hmul
    have h1 : (1 : 𝓞 H) ∈ Ideal.span {α} ⊔ 𝔪.finitePart := by
      rw [show (1 : 𝓞 H) = α * β - (α * β - 1) by ring]
      exact Submodule.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨β, rfl⟩))
        (Ideal.mem_sup_right hmem)
    simpa [mul_one] using Ideal.mul_mem_left _ y h1
  have hne : Ideal.span {α} ≠ ⊥ := fun hbot ↦ by
    have hsup := Ideal.isCoprime_iff_sup_eq.mp hcop
    rw [hbot, bot_sup_eq] at hsup
    exact htop hsup
  let J : integralIdealsPrimeTo 𝔪 := ⟨Ideal.span {α}, Modulus.mem_integralIdealsPrimeTo.mpr
    (Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨hne, Ideal.isCoprime_iff_sup_eq.mp hcop⟩)⟩
  have hres_eq : ∀ (β : 𝓞 H) (w : (𝓞 H ⧸ 𝔪.finitePart)ˣ) (Jβ : integralIdealsPrimeTo 𝔪),
      Ideal.Quotient.mk 𝔪.finitePart β = w.val → (Jβ : Ideal (𝓞 H)) = Ideal.span {β} →
      idealClass 𝔪 Jβ = residueRayClass 𝔪 w := fun β w Jβ hβ hJβ ↦ by
    obtain ⟨x, hxβ, hcls⟩ := exists_idealClass_eq_principalRayClass hJβ
    rw [hcls, ← residueSignRayClass_residueSignHom, residueRayClass_apply]
    congr 1; refine Prod.ext ?_ (funext fun p ↦ by have hp := p.2; simp [𝔪, smoothingModulusT] at hp)
    apply Units.ext; rw [residueSignHom_fst, coe_residueHom, ← hβ]
    exact residue_eq x (a := β) (b := 1) (by simp) (by simp [hxβ])
  have hJ1 : idealClass 𝔪 J = residueRayClass 𝔪 u := hres_eq α u J hα rfl
  rw [← hJ1, rayClassAutT_idealClass]
  refine hres_eq (eO α) _ (mapIntegralIdealsPrimeToT T σ J) ?_ ?_
  · change Ideal.Quotient.mk 𝔪.finitePart (eO α) =
      Ideal.quotientEquiv _ _ eO (map_ringOfIntegers_smoothingModulusT T σ).symm u.1
    rw [← hα]; rfl
  · change Ideal.map eO.toRingHom (Ideal.span {α}) = Ideal.span {eO α}
    rw [Ideal.map_span, Set.image_singleton]; rfl

/-- Canonical `G`-equivariant homomorphism `(𝓞 H ⧸ v 𝓞_H)ˣ →* Cl^{insert v T₀}(H)`. -/
def residueUnitsToRayClass {T₀ : Finset (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ T₀) :
    (𝓞 H ⧸ rayIdeal F H v)ˣ →* RayClassGroup (smoothingModulusT F H (insert v T₀)) :=
  (residueRayClass (smoothingModulusT F H (insert v T₀))).comp
    ((smoothingCRTUnits F H hv).symm.toMonoidHom.comp (MonoidHom.inl _ _))

lemma residueUnitsToRayClass_map {T₀ : Finset (HeightOneSpectrum (𝓞 F))}
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ T₀) (σ : H ≃ₐ[F] H)
    (u : (𝓞 H ⧸ rayIdeal F H v)ˣ) :
    residueUnitsToRayClass F H hv (mapResidueUnits F H v σ u) =
      rayClassAutT (insert v T₀) σ (residueUnitsToRayClass F H hv u) := by
  let 𝔪 := smoothingModulusT F H (insert v T₀)
  let eO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let uM : (𝓞 H ⧸ 𝔪.finitePart)ˣ := (smoothingCRTUnits F H hv).symm (u, 1)
  change residueRayClass 𝔪 ((smoothingCRTUnits F H hv).symm (mapResidueUnits F H v σ u, 1)) =
    rayClassAutT (insert v T₀) σ (residueRayClass 𝔪 uM)
  rw [residueRayClass_map F H σ uM]
  congr 1; apply (smoothingCRTUnits F H hv).injective
  rw [MulEquiv.apply_symm_apply]
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective uM.val
  have huM := smoothingCRTUnits_mk F H hv uM x hx
  have h1 : (smoothingCRTUnits F H hv uM).1 = u := by simp [uM]
  have h2 : (smoothingCRTUnits F H hv uM).2 = 1 := by simp [uM]
  rw [h1] at huM; rw [h2] at huM
  let uM' : (𝓞 H ⧸ 𝔪.finitePart)ˣ :=
    Units.mapEquiv (Ideal.quotientEquiv _ _ eO (map_ringOfIntegers_smoothingModulusT _ σ).symm).toMulEquiv uM
  have hx' : Ideal.Quotient.mk 𝔪.finitePart (eO x) = uM'.val := by
    change Ideal.Quotient.mk 𝔪.finitePart (eO x) =
      Ideal.quotientEquiv _ _ eO (map_ringOfIntegers_smoothingModulusT _ σ).symm uM.1
    rw [← hx]; rfl
  have huM' := smoothingCRTUnits_mk F H hv uM' (eO x) hx'
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · rw [huM'.1]; symm; change Ideal.Quotient.mk (rayIdeal F H v) (eO x) = mapResidueRing F H v σ u.1
    rw [huM.1, mapResidueRing_mk]
  · rw [huM'.2]; symm; change Ideal.Quotient.mk (smoothingModulusT F H T₀).finitePart (eO x) = 1
    have hmem : x - 1 ∈ (smoothingModulusT F H T₀).finitePart := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, ← huM.2, Units.val_one, sub_self]
    have hmem' : eO x - 1 ∈ (smoothingModulusT F H T₀).finitePart := by
      rw [← map_one eO, ← map_sub, ← map_ringOfIntegers_smoothingModulusT T₀ σ]
      exact Ideal.mem_map_of_mem eO.toRingHom hmem
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem'

end SmoothingMap

end Lib.BrumerStark
