module

public import Lib.BrumerStark.Selmer.DepletionShiftMap
public import Lib.BrumerStark.Selmer.Finite
import Lib.BrumerStark.Selmer.PlaceLatticeInjective
import Lib.BrumerStark.Selmer.SmoothingExact
import Lib.BrumerStark.Selmer.SmoothingFactor
import Lib.BrumerStark.Selmer.ToRayDual
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Dasgupta–Kakde Lemma 4.3: Smoothing Shift for `SelmerModule F H S T`

Proves `quadraticallyPresented_selmer_smoothingShift`: enlarging `T₀ ⊆ T` by unramified primes
disjoint from `S` preserves `QuadraticallyPresented` over any flat `minusGroupRing A G c`-algebra
`R` (where `Module.Flat ℤ A` and `IsUnit (2 : A)`) and multiplies `Fitt₀` by
`∏ v ∈ T \ T₀, (1 - N(v) · σ_v)`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory TauCeti.NumberFieldArithmetic
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct nonZeroDivisors
  IsMulCommutative Classical

namespace Lib.BrumerStark

section SmoothingShift

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

omit [NumberField F] [IsTotallyReal F] [NumberField H] [IsCMField H] [IsAbelianGalois F H] in
private lemma noRootsOfUnityCongOne_of_subset {T₀ T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : T₀ ⊆ T) (hT₀ : NoRootsOfUnityCongOne F H T₀) :
    NoRootsOfUnityCongOne F H T :=
  fun ζ hfin hcong ↦ hT₀ ζ hfin fun v hv w hwv ↦ hcong v (hT hv) w hwv

omit [IsTotallyReal F] [IsCMField H] in
private lemma selmerSmoothingMap_comp_placeLatticeToSelmer
    (S : Finset (HeightOneSpectrum (𝓞 F))) {T₀ T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : T₀ ⊆ T) :
    (selmerSmoothingMap F H S hT).comp (placeLatticeToSelmer F H S T₀) =
      placeLatticeToSelmer F H S T := by
  let G := H ≃ₐ[F] H
  let eY := (Representation.ofMulAction ℤ G (PlacesAbove F H ∅ S)).asModuleEquiv
  let eS₀ := (selmerRep F H S T₀).asModuleEquiv
  let eS₁ := (selmerRep F H S T).asModuleEquiv
  ext y
  rw [← eY.symm_apply_apply y]
  induction eY y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single p n =>
    rcases p with ⟨_, hw⟩ | w
    · simp [infPlacesAbove] at hw
    · apply eS₁.injective
      change eS₁ (selmerSmoothingMap F H S hT (placeLatticeToSelmer F H S T₀
          (eY.symm (MonoidAlgebra.single (Sum.inr w) n)))) =
        eS₁ (placeLatticeToSelmer F H S T (eY.symm (MonoidAlgebra.single (Sum.inr w) n)))
      have hmk : ∀ T' : Finset (HeightOneSpectrum (𝓞 F)),
          (selmerRep F H S T').asModuleEquiv (placeLatticeToSelmer F H S T'
              (eY.symm (MonoidAlgebra.single (Sum.inr w) n))) =
            QuotientAddGroup.mk (n • mkDivisorFunctional F H T' (Pi.single w.1 1)) := fun T' ↦ by
        unfold placeLatticeToSelmer
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [(selmerRep F H S T').asModuleEquiv.apply_symm_apply, eY.apply_symm_apply]
        change (Finsupp.linearCombination ℤ _) (Finsupp.single (Sum.inr w) n) = _
        rw [Finsupp.linearCombination_single]; rfl
      rw [hmk T]
      unfold selmerSmoothingMap
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [eS₁.apply_symm_apply, hmk T₀]
      rfl

private lemma rayDualIncl_comp_selmerToRayDualT
    (S : Finset (HeightOneSpectrum (𝓞 F))) {T₀ T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : T₀ ⊆ T) (hT₀_cond1 : NoRootsOfUnityCongOne F H T₀)
    (hT_cond1 : NoRootsOfUnityCongOne F H T) :
    (rayDualIncl F H hT).comp (selmerToRayDualT F H S T₀ hT₀_cond1) =
      (selmerToRayDualT F H S T hT_cond1).comp (selmerSmoothingMap F H S hT) := by
  let 𝔪₀ := smoothingModulusT F H T₀; let 𝔪 := smoothingModulusT F H T
  let hdiv := rayModulusDvd F H hT
  let h₀ := Nat.card (RayClassGroup 𝔪₀); let h := Nat.card (RayClassGroup 𝔪)
  let eS₀ := (selmerRep F H S T₀).asModuleEquiv
  let eV₁ := (tauCetiRayDualRepT F H T).asModuleEquiv
  let incl : smoothUnits F H T →* smoothUnits F H T₀ := Subgroup.inclusion (smoothUnits_anti F H hT)
  ext x; apply eV₁.injective; refine AddMonoidHom.ext fun z ↦ ?_
  obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective (eS₀ x)
  obtain ⟨I, hI⟩ := rayClassMk_surjective 𝔪 (Additive.toMul z)
  rw [show z = Additive.ofMul (rayClassMk 𝔪 I) by rw [hI]; rfl]
  let I₀ : idealsPrimeTo 𝔪₀ := idealsAwayInclusion H (Modulus.support_mono hdiv) I
  have hL : eV₁ (rayDualIncl F H hT (selmerToRayDualT F H S T₀ hT₀_cond1 x))
      (Additive.ofMul (rayClassMk 𝔪 I)) =
      rawProjFunT F H T₀ hT₀_cond1 φ (Additive.ofMul (rayClassMk 𝔪₀ I₀)) := by
    change (eV₁ (eV₁.symm (((tauCetiRayDualRepT F H T₀).asModuleEquiv
      (selmerToRayDualAddT F H S T₀ hT₀_cond1 (eS₀ x))).comp (classMap hdiv).toAdditive)))
      (Additive.ofMul (rayClassMk 𝔪 I)) = _
    rw [eV₁.apply_symm_apply, ← hφ]
    change ((tauCetiRayDualRepT F H T₀).asModuleEquiv ((tauCetiRayDualRepT F H T₀).asModuleEquiv.symm
      (rawProjFunT F H T₀ hT₀_cond1 φ))) (Additive.ofMul (classMap hdiv (rayClassMk 𝔪 I))) = _
    rw [(tauCetiRayDualRepT F H T₀).asModuleEquiv.apply_symm_apply, classMap_rayClassMk]
  have hR : eV₁ (selmerToRayDualT F H S T hT_cond1 (selmerSmoothingMap F H S hT x))
      (Additive.ofMul (rayClassMk 𝔪 I)) =
      rawProjFunT F H T hT_cond1 (φ.comp incl.toAdditive) (Additive.ofMul (rayClassMk 𝔪 I)) := by
    have hsm : (selmerRep F H S T).asModuleEquiv (selmerSmoothingMap F H S hT x) =
        QuotientAddGroup.mk (φ.comp incl.toAdditive) := by
      unfold selmerSmoothingMap; simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [(selmerRep F H S T).asModuleEquiv.apply_symm_apply, ← hφ]; rfl
    change eV₁ (selmerToRayDualAddT F H S T hT_cond1
      ((selmerRep F H S T).asModuleEquiv (selmerSmoothingMap F H S hT x))) _ = _
    rw [hsm]
    change eV₁ (eV₁.symm (rawProjFunT F H T hT_cond1 (φ.comp incl.toAdditive))) _ = _
    rw [eV₁.apply_symm_apply]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hL, hR]
  obtain ⟨u, hu⟩ := exists_rayHom_pow_card_T F H T I
  obtain ⟨u₀, hu₀⟩ := exists_rayHom_pow_card_T F H T₀ I₀
  rw [rawProjFunT_rayClassMk F H T₀ hT₀_cond1 φ I₀ hu₀,
    rawProjFunT_rayClassMk F H T hT_cond1 (φ.comp incl.toAdditive) I hu]
  have hray_incl : rayHom 𝔪₀ (incl u) = I₀ ^ h := by
    apply Subtype.ext; apply Units.ext
    rw [coe_rayHom, Subgroup.coe_pow, Units.val_pow_eq_pow_val]
    have h1 := congrArg (fun a : idealsPrimeTo 𝔪 ↦ (a : (FractionalIdeal (𝓞 H)⁰ H)ˣ)) hu
    rw [coe_rayHom] at h1
    simpa [I₀, incl, coe_idealsAwayInclusion] using h1
  have hker : Additive.ofMul ((incl u) ^ h₀ * (u₀ ^ h)⁻¹) ∈ (rayHom 𝔪₀).toAdditive.ker := by
    change rayHom 𝔪₀ ((incl u) ^ h₀ * (u₀ ^ h)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, map_pow, hray_incl, hu₀, ← pow_mul, ← pow_mul, mul_comm h h₀,
      mul_inv_cancel]
  have h0 := ker_rayHom_le_one_sub_cmConj F H T₀ hT₀_cond1 φ hker
  rw [AddMonoidHom.mem_ker] at h0
  have hcm_incl : mapSmoothUnit T₀ (cmConjAut F H) (incl u) = incl (mapSmoothUnit T (cmConjAut F H) u) :=
    rfl
  change φ (Additive.ofMul ((incl u) ^ h₀ * (u₀ ^ h)⁻¹)) -
    φ (Additive.ofMul (mapSmoothUnit T₀ (cmConjAut F H)⁻¹ ((incl u) ^ h₀ * (u₀ ^ h)⁻¹))) = 0 at h0
  rw [cmConjAut_inv_eq, map_mul (mapSmoothUnit T₀ (cmConjAut F H)),
    map_inv (mapSmoothUnit T₀ (cmConjAut F H)), map_pow (mapSmoothUnit T₀ (cmConjAut F H)),
    map_pow (mapSmoothUnit T₀ (cmConjAut F H)), ofMul_mul, ofMul_inv, ofMul_pow,
    ofMul_pow, ofMul_mul, ofMul_inv, ofMul_pow, ofMul_pow, map_add, map_neg, map_nsmul, map_nsmul,
    map_add, map_neg, map_nsmul, map_nsmul, hcm_incl] at h0
  have hInt : (h₀ : ℤ) * (φ (Additive.ofMul (incl u)) -
        φ (Additive.ofMul (incl (mapSmoothUnit T (cmConjAut F H) u)))) =
      (h : ℤ) * (φ (Additive.ofMul u₀) -
        φ (Additive.ofMul (mapSmoothUnit T₀ (cmConjAut F H) u₀))) := by
    simp only [nsmul_eq_mul] at h0; linarith
  congr 1
  have hh0 : (h₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hh : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hQ : ((h₀ : ℚ) * ((φ (Additive.ofMul (incl u)) -
        φ (Additive.ofMul (incl (mapSmoothUnit T (cmConjAut F H) u))) : ℤ) : ℚ)) =
      ((h : ℚ) * ((φ (Additive.ofMul u₀) -
        φ (Additive.ofMul (mapSmoothUnit T₀ (cmConjAut F H) u₀)) : ℤ) : ℚ)) := by
    exact_mod_cast hInt
  change ((φ (Additive.ofMul u₀) -
      φ (Additive.ofMul (mapSmoothUnit T₀ (cmConjAut F H) u₀)) : ℤ) : ℚ) / (h₀ : ℚ) =
    ((φ (Additive.ofMul (incl u)) -
      φ (Additive.ofMul (incl (mapSmoothUnit T (cmConjAut F H) u))) : ℤ) : ℚ) / (h : ℚ)
  rw [div_eq_div_iff hh0 hh]
  linarith

private lemma snake_short_exact {R A B₁ B₂ C₁ C₂ Q : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
    [AddCommGroup C₁] [Module R C₁] [AddCommGroup C₂] [Module R C₂] [AddCommGroup Q] [Module R Q]
    {i₁ : A →ₗ[R] B₁} {p₁ : B₁ →ₗ[R] C₁} {i₂ : A →ₗ[R] B₂} {p₂ : B₂ →ₗ[R] C₂}
    {α : B₁ →ₗ[R] B₂} {β : C₁ →ₗ[R] C₂} {q : C₂ →ₗ[R] Q}
    (hex₁ : Function.Exact i₁ p₁) (hp₁ : Function.Surjective p₁)
    (hi₂ : Function.Injective i₂) (hex₂ : Function.Exact i₂ p₂) (hp₂ : Function.Surjective p₂)
    (hleft : α.comp i₁ = i₂) (hright : p₂.comp α = β.comp p₁)
    (hβ : Function.Injective β) (hexβ : Function.Exact β q) (hq : Function.Surjective q) :
    Function.Injective α ∧ Function.Exact α (q.comp p₂) ∧ Function.Surjective (q.comp p₂) := by
  refine ⟨?_, ?_, hq.comp hp₂⟩
  · rw [injective_iff_map_eq_zero]; intro b hb
    have hp1b : p₁ b = 0 := hβ (by
      rw [map_zero, ← LinearMap.comp_apply, ← hright, LinearMap.comp_apply, hb, map_zero])
    obtain ⟨a, rfl⟩ := (hex₁ b).mp hp1b
    have ha : a = 0 := hi₂ (by rw [map_zero, ← hleft, LinearMap.comp_apply, hb])
    rw [ha, map_zero]
  · intro b₂; constructor
    · intro hb₂
      obtain ⟨c₁, hc₁⟩ := (hexβ (p₂ b₂)).mp hb₂
      obtain ⟨b₁, rfl⟩ := hp₁ c₁
      have hdiff : p₂ (b₂ - α b₁) = 0 := by
        rw [map_sub, ← LinearMap.comp_apply, hright, LinearMap.comp_apply, hc₁, sub_self]
      obtain ⟨a, ha⟩ := (hex₂ (b₂ - α b₁)).mp hdiff
      refine ⟨b₁ + i₁ a, ?_⟩
      rw [map_add, ← LinearMap.comp_apply, hleft, ha, add_sub_cancel]
    · rintro ⟨b₁, rfl⟩
      rw [LinearMap.comp_apply, show p₂ (α b₁) = β (p₁ b₁) from LinearMap.congr_fun hright b₁]
      exact (hexβ _).mpr ⟨p₁ b₁, rfl⟩

private lemma cancelBaseChange_baseChange {Λ R₀ R M N : Type*} [CommRing Λ] [CommRing R₀]
    [CommRing R] [Algebra Λ R₀] [Algebra Λ R] [Algebra R₀ R] [IsScalarTower Λ R₀ R]
    [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] (f : M →ₗ[Λ] N)
    (t : R ⊗[R₀] (R₀ ⊗[Λ] M)) :
    TensorProduct.AlgebraTensorModule.cancelBaseChange Λ R₀ R R N (((f.baseChange R₀).lTensor R) t) =
      f.baseChange R (TensorProduct.AlgebraTensorModule.cancelBaseChange Λ R₀ R R M t) := by
  induction t using TensorProduct.inductionOn with
  | tmul _ u =>
    induction u using TensorProduct.inductionOn with
    | tmul _ _ =>
      rw [LinearMap.lTensor_tmul, LinearMap.baseChange_tmul,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.baseChange_tmul]
    | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

private lemma quadraticallyPresented_selmer_smoothingShift_insert
    {S T₀ : Finset (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ T₀)
    (hST : Disjoint S (insert v T₀)) (hT₀_cond1 : NoRootsOfUnityCongOne F H T₀)
    (hunram : Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (A R : Type*) [CommRing A] [Module.Flat ℤ A] (h2 : IsUnit (2 : A)) [CommRing R]
    [Algebra (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R]
    [Algebra (minusGroupRing A (H ≃ₐ[F] H) (cmConjAut F H)) R]
    [IsScalarTower (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (minusGroupRing A (H ≃ₐ[F] H) (cmConjAut F H)) R]
    [Module.Flat (minusGroupRing A (H ≃ₐ[F] H) (cmConjAut F H)) R]
    (hqp : QuadraticallyPresented R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S T₀)) :
    QuadraticallyPresented R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S (insert v T₀)) ∧
      TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S (insert v T₀)) 0 =
        TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S T₀) 0 *
          Ideal.span {algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R (smoothEulerFactor F H v)} := by
  let G := H ≃ₐ[F] H; let Λ := MonoidAlgebra ℤ G
  let R₀ := minusGroupRing A G (cmConjAut F H)
  let T := insert v T₀
  have hsub : T₀ ⊆ T := Finset.subset_insert v T₀
  have hST₀ : Disjoint S T₀ := Finset.disjoint_of_subset_right hsub hST
  have hT_cond1 : NoRootsOfUnityCongOne F H T := noRootsOfUnityCongOne_of_subset F H hsub hT₀_cond1
  have : Module.Flat Λ R₀ := flat_minusGroupRing (cmConjAut F H) (cmConjAut_mul_self F H) h2
  have : Module.Flat Λ R := Module.Flat.trans Λ R₀ R
  have hsurj_lift : ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module Λ M] [Module Λ N]
      (f : M →ₗ[Λ] N), Function.Surjective (f.baseChange R₀) → Function.Surjective (f.baseChange R) :=
    fun {M N} _ _ _ _ f hf y ↦ by
      let eM := TensorProduct.AlgebraTensorModule.cancelBaseChange Λ R₀ R R M
      let eN := TensorProduct.AlgebraTensorModule.cancelBaseChange Λ R₀ R R N
      obtain ⟨t, ht⟩ := LinearMap.lTensor_surjective R hf (eN.symm y)
      exact ⟨eM t, by rw [← cancelBaseChange_baseChange, ht, eN.apply_symm_apply]⟩
  have hex_lift : ∀ {L M N : Type} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
      [Module Λ L] [Module Λ M] [Module Λ N] (f : L →ₗ[Λ] M) (g : M →ₗ[Λ] N),
      Function.Exact (f.baseChange R₀) (g.baseChange R₀) → Function.Surjective (g.baseChange R₀) →
      Function.Exact (f.baseChange R) (g.baseChange R) := fun {L M N} _ _ _ _ _ _ f g hex hg x ↦ by
    let eL := TensorProduct.AlgebraTensorModule.cancelBaseChange Λ R₀ R R L
    let eM := TensorProduct.AlgebraTensorModule.cancelBaseChange Λ R₀ R R M
    let eN := TensorProduct.AlgebraTensorModule.cancelBaseChange Λ R₀ R R N
    have h1 : g.baseChange R x = 0 ↔ ((g.baseChange R₀).lTensor R) (eM.symm x) = 0 := by
      rw [← eN.map_eq_zero_iff, cancelBaseChange_baseChange, eM.apply_symm_apply]
    rw [h1, lTensor_exact R hex hg (eM.symm x)]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨eL y, by rw [← cancelBaseChange_baseChange, hy, eM.apply_symm_apply]⟩,
      fun ⟨y, hy⟩ ↦ ⟨eL.symm y, eM.injective (by rw [cancelBaseChange_baseChange, eL.apply_symm_apply, hy, eM.apply_symm_apply])⟩⟩
  have hex₁ := hex_lift _ _ (exact_placeLatticeToSelmer_selmerToRayDualT F H S T₀ hST₀ hT₀_cond1 A h2)
    (selmerToRayDualT_baseChange_surjective F H S T₀ hT₀_cond1 A h2)
  have hp₁ := hsurj_lift _ (selmerToRayDualT_baseChange_surjective F H S T₀ hT₀_cond1 A h2)
  have hi₂ : Function.Injective ((placeLatticeToSelmer F H S T).baseChange R) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (placeLatticeToSelmer_injective F H S T hST)
  have hex₂ := hex_lift _ _ (exact_placeLatticeToSelmer_selmerToRayDualT F H S T hST hT_cond1 A h2)
    (selmerToRayDualT_baseChange_surjective F H S T hT_cond1 A h2)
  have hp₂ := hsurj_lift _ (selmerToRayDualT_baseChange_surjective F H S T hT_cond1 A h2)
  have hleft : ((selmerSmoothingMap F H S hsub).baseChange R).comp
      ((placeLatticeToSelmer F H S T₀).baseChange R) = (placeLatticeToSelmer F H S T).baseChange R := by
    rw [← LinearMap.baseChange_comp, selmerSmoothingMap_comp_placeLatticeToSelmer]
  have hright : ((selmerToRayDualT F H S T hT_cond1).baseChange R).comp
      ((selmerSmoothingMap F H S hsub).baseChange R) =
      ((rayDualIncl F H hsub).baseChange R).comp ((selmerToRayDualT F H S T₀ hT₀_cond1).baseChange R) := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, rayDualIncl_comp_selmerToRayDualT]
  have hβ : Function.Injective ((rayDualIncl F H hsub).baseChange R) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (rayDualIncl_injective F H hsub)
  have hexβ : Function.Exact ((rayDualIncl F H hsub).baseChange R) ((rayDualProj F H hv).baseChange R) :=
    Module.Flat.lTensor_exact R (exact_rayDualIncl_rayDualProj F H hv)
  have hq := hsurj_lift _ (rayDualProj_baseChange_surjective F H hv hT₀_cond1 A h2)
  obtain ⟨hα_inj, hα_exact, hq_surj⟩ :=
    snake_short_exact hex₁ hp₁ hi₂ hex₂ hp₂ hleft hright hβ hexβ hq
  obtain ⟨e_v⟩ := smoothEulerFactor_equiv_residueUnitsDual F H v hunram
  let Pv := ((TauCeti.QuadraticPresentation.quotientSpanSingleton (smoothEulerFactor F H v)).baseChange R).map
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R) e_v)
  have hdetv : Pv.rel.det = algebraMap Λ R (smoothEulerFactor F H v) := by
    dsimp [Pv]
    rw [TauCeti.QuadraticPresentation.map_rel, TauCeti.QuadraticPresentation.baseChange_rel]
    exact (RingHom.map_det _ _).symm.trans (congrArg _ (TauCeti.QuadraticPresentation.det_quotientSpanSingleton_rel _))
  obtain ⟨m₀, hm₀, M₀, ⟨e₀⟩⟩ := TauCeti.isQuadraticallyPresented_iff_exists_linearEquiv.mp hqp
  let P₀ := (TauCeti.QuadraticPresentation.cokernel hm₀ M₀).map e₀
  obtain ⟨P, _, hdetP⟩ := P₀.exists_extension Pv hα_inj hα_exact hq_surj
  have := P.finite; have := P₀.finite
  exact ⟨P.isQuadraticallyPresented, by
    rw [P.fittingIdeal_eq, P₀.fittingIdeal_eq, hdetP, hdetv,
      Ideal.span_singleton_mul_span_singleton]⟩

/-- **Dasgupta–Kakde Lemma 4.3 (smoothing shift, `bs-refs/dk.txt` L1552–1593):**
enlarging `T₀ ⊆ T` by primes unramified in `H / F` preserves `QuadraticallyPresented` over any
flat `minusGroupRing A G c`-algebra `R` (with `Module.Flat ℤ A` and `IsUnit (2 : A)`) and
multiplies `Fitt₀` by `∏_{v ∈ T \ T₀} (1 - N(v) σ_v)`. -/
theorem quadraticallyPresented_selmer_smoothingShift
    {S T₀ T : Finset (HeightOneSpectrum (𝓞 F))} (hT : T₀ ⊆ T) (hST : Disjoint S T)
    (hT₀_cond1 : NoRootsOfUnityCongOne F H T₀)
    (hunram : ∀ v ∈ T \ T₀, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (A R : Type*) [CommRing A] [Module.Flat ℤ A] (h2 : IsUnit (2 : A)) [CommRing R]
    [Algebra (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R]
    [Algebra (minusGroupRing A (H ≃ₐ[F] H) (cmConjAut F H)) R]
    [IsScalarTower (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (minusGroupRing A (H ≃ₐ[F] H) (cmConjAut F H)) R]
    [Module.Flat (minusGroupRing A (H ≃ₐ[F] H) (cmConjAut F H)) R]
    (hqp : QuadraticallyPresented R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S T₀)) :
    QuadraticallyPresented R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S T) ∧
      TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S T) 0 =
        TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S T₀) 0 *
          Ideal.span {∏ v ∈ T \ T₀,
            algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R (smoothEulerFactor F H v)} := by
  suffices ∀ (D T : Finset (HeightOneSpectrum (𝓞 F))),
      D = T \ T₀ → T₀ ⊆ T → Disjoint S T →
      (∀ v ∈ T \ T₀, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) →
      QuadraticallyPresented R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S T) ∧
        TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S T) 0 =
          TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S T₀) 0 *
            Ideal.span {∏ v ∈ D,
              algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R (smoothEulerFactor F H v)} from
    this (T \ T₀) T rfl hT hST hunram
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro T hD hT' _ _
    have hTeq : T = T₀ := Finset.Subset.antisymm (fun x hx ↦ by
      by_contra hx0
      exact Finset.notMem_empty x (hD ▸ Finset.mem_sdiff.mpr ⟨hx, hx0⟩)) hT'
    subst hTeq
    exact ⟨hqp, by simp [Ideal.span_singleton_one]⟩
  | @insert v D' hvD' ih =>
    intro T hD hT' hST' hunram'
    have hv_sdiff : v ∈ T \ T₀ := hD ▸ Finset.mem_insert_self v D'
    have hvT : v ∈ T := (Finset.mem_sdiff.mp hv_sdiff).1
    have hvT₀ : v ∉ T₀ := (Finset.mem_sdiff.mp hv_sdiff).2
    let T' := T.erase v
    have hT_eq : insert v T' = T := Finset.insert_erase hvT
    have hvT' : v ∉ T' := Finset.notMem_erase v T
    have hT₀T' : T₀ ⊆ T' := fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxv ↦ hvT₀ (hxv ▸ hx), hT' hx⟩
    have hD' : D' = T' \ T₀ := by
      ext x; simp only [T', Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · intro hx
        have hxv : x ≠ v := fun h ↦ hvD' (h ▸ hx)
        have hxs : x ∈ T \ T₀ := hD ▸ Finset.mem_insert_of_mem hx
        exact ⟨⟨hxv, (Finset.mem_sdiff.mp hxs).1⟩, (Finset.mem_sdiff.mp hxs).2⟩
      · rintro ⟨⟨hxv, hxT⟩, hxT₀⟩
        have hxs : x ∈ insert v D' := hD.symm ▸ Finset.mem_sdiff.mpr ⟨hxT, hxT₀⟩
        exact (Finset.mem_insert.mp hxs).resolve_left hxv
    have hST'' : Disjoint S T' := Finset.disjoint_of_subset_right (Finset.erase_subset v T) hST'
    have hunram'' : ∀ u ∈ T' \ T₀, Algebra.IsUnramifiedIn (𝓞 H) u.asIdeal := fun u hu ↦
      hunram' u (Finset.sdiff_subset_sdiff (Finset.erase_subset v T) Finset.Subset.rfl hu)
    obtain ⟨hqp', hfitt'⟩ := ih T' hD' hT₀T' hST'' hunram''
    have hT'_cond1 : NoRootsOfUnityCongOne F H T' :=
      noRootsOfUnityCongOne_of_subset F H hT₀T' hT₀_cond1
    obtain ⟨hqp_ins, hfitt_ins⟩ :=
      quadraticallyPresented_selmer_smoothingShift_insert F H hvT'
        (hT_eq.symm ▸ hST') hT'_cond1 (hunram' v hv_sdiff) A R h2 hqp'
    rw [hT_eq] at hqp_ins hfitt_ins
    refine ⟨hqp_ins, ?_⟩
    rw [hfitt_ins, hfitt', mul_assoc, Ideal.span_singleton_mul_span_singleton,
      Finset.prod_insert hvD', mul_comm (algebraMap _ R (smoothEulerFactor F H v))]

end SmoothingShift

end Lib.BrumerStark
