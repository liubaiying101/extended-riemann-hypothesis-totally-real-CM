module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.AdicRingHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.RingFiberLoc
public import TauCeti.RingTheory.AdicCompletion.Coprime
public import TauCeti.RingTheory.AdicCompletion.Localization
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Completed Ring Fiber Splitting Equivalence
Constructs `ringFiberSplitEquiv` identifying `AdicCompletion 𝔪_y R_y ⊗[A] S` as an
`AdicCompletion 𝔪_y R_y`-algebra with `∀ z : ProjFiber L Q y, AdicCompletion 𝔪_{z.1} O_z`,
uniformly at closed char-`p` and generic char-`0` points, together with `ringFiberSplitEquiv_tmul`.
-/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Opposite TauCeti
  TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman.ConstTerm
open scoped nonZeroDivisors NumberField TensorProduct Classical
namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
section RingFiberSplit

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
  {L : S7LevelCoverInput p F 𝔫} {V : (quotient L.σY').Opens}

def fiberStalkLocalization (Q : S7QuotientProjModel L) (hV : IsAffineOpen V)
    {y : quotient L.σY'} (hyV : y ∈ V) (z : ProjFiber L Q y) :
    let π := projection L.σY' Q.hσ
    let W := π ⁻¹ᵁ V
    let S := Γ(L.Y', W)
    letI : Algebra Γ(quotient L.σY', V) S := (π.app V).hom.toAlgebra
    let 𝔭 := (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
    let S_y := Localization (Algebra.algebraMapSubmonoid S 𝔭.primeCompl)
    let O_z := L.Y'.presheaf.stalk z.1
    letI : Algebra S O_z := L.Y'.presheaf.algebra_section_stalk ⟨z.1, projFiber_mem_preimage hyV z⟩
    let M_z := projFiberEquivMaximalSpectrum Q hV hyV z
    { alg : Algebra S_y O_z //
      @IsLocalization.AtPrime S_y _ O_z _ alg M_z.asIdeal M_z.isMaximal.isPrime ∧
      (algebraMap S_y O_z).comp (stalkToLocFiberHom Q hV hyV) =
        (eqToHom (congrArg (quotient L.σY').presheaf.stalk z.2.symm) ≫ π.stalkMap z.1).hom ∧
      (∀ s : S, @algebraMap S_y O_z _ _ alg (algebraMap S S_y s) =
        L.Y'.presheaf.germ W z.1 (projFiber_mem_preimage hyV z) s) } := by
  let π := projection L.σY' Q.hσ
  let W := π ⁻¹ᵁ V
  let hW : IsAffineOpen W := isAffineOpen_preimage_proj Q hV
  let A := Γ(quotient L.σY', V)
  let S := Γ(L.Y', W)
  letI : Algebra A S := (π.app V).hom.toAlgebra
  let 𝔭 := (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
  let R_y := (quotient L.σY').presheaf.stalk y
  letI : Algebra A R_y := (quotient L.σY').presheaf.algebra_section_stalk ⟨y, hyV⟩
  letI : IsLocalization.AtPrime R_y 𝔭 := hV.isLocalization_stalk ⟨y, hyV⟩
  let S_y := Localization (Algebra.algebraMapSubmonoid S 𝔭.primeCompl)
  let O_z := L.Y'.presheaf.stalk z.1
  let hzW := projFiber_mem_preimage hyV z
  letI : Algebra S O_z := L.Y'.presheaf.algebra_section_stalk ⟨z.1, hzW⟩
  letI : IsLocalization.AtPrime O_z (hW.primeIdealOf ⟨z.1, hzW⟩).asIdeal :=
    hW.isLocalization_stalk ⟨z.1, hzW⟩
  let fS : S_y →+* O_z := IsLocalization.lift (M := Algebra.algebraMapSubmonoid S 𝔭.primeCompl)
    (g := algebraMap S O_z) (by
      rintro ⟨_, a, ha, rfl⟩
      change IsUnit (algebraMap S O_z ((algebraMap A S) a))
      refine (IsLocalization.AtPrime.isUnit_to_map_iff O_z
        (hW.primeIdealOf ⟨z.1, hzW⟩).asIdeal (algebraMap A S a)).mpr fun hs ↦ ha ?_
      have hs' : a ∈ (hW.primeIdealOf ⟨z.1, hzW⟩).asIdeal.comap (algebraMap A S) := hs
      rwa [fiber_prime_comap_eq Q hV hyV z] at hs')
  let alg : Algebra S_y O_z := fS.toAlgebra
  haveI : IsScalarTower S S_y O_z := IsScalarTower.of_algebraMap_eq' <| by
    ext s; exact (IsLocalization.lift_eq _ s).symm
  let M_z := projFiberEquivMaximalSpectrum Q hV hyV z
  have hdisj : Disjoint (Algebra.algebraMapSubmonoid S 𝔭.primeCompl : Set S)
      (hW.primeIdealOf ⟨z.1, hzW⟩).asIdeal := by
    rw [Set.disjoint_left]; rintro _ ⟨a, ha, rfl⟩ hmem'
    have hmem'' : a ∈ (hW.primeIdealOf ⟨z.1, hzW⟩).asIdeal.comap (algebraMap A S) := hmem'
    rw [fiber_prime_comap_eq Q hV hyV z] at hmem''
    exact ha hmem''
  have hcomap : M_z.asIdeal.comap (algebraMap S S_y) = (hW.primeIdealOf ⟨z.1, hzW⟩).asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint (Algebra.algebraMapSubmonoid S 𝔭.primeCompl)
      S_y (hW.primeIdealOf _).isPrime hdisj
  have hloc : @IsLocalization.AtPrime S_y _ O_z _ alg M_z.asIdeal M_z.isMaximal.isPrime := by
    let : Algebra S_y O_z := alg
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      obtain ⟨s, t, rfl⟩ := IsLocalization.exists_mk'_eq (Algebra.algebraMapSubmonoid S 𝔭.primeCompl) x
      have hs : s ∉ (hW.primeIdealOf ⟨z.1, hzW⟩).asIdeal := fun hs ↦ hx <| by
        change IsLocalization.mk' S_y s t ∈ M_z.asIdeal
        rw [IsLocalization.mk'_eq_mul_mk'_one]
        exact Ideal.mul_mem_right _ M_z.asIdeal (Ideal.mem_map_of_mem _ hs)
      have hmul : algebraMap S O_z t.1 * algebraMap S_y O_z (IsLocalization.mk' S_y s t) =
          algebraMap S O_z s := by
        rw [IsScalarTower.algebraMap_apply S S_y O_z, ← map_mul, mul_comm (algebraMap S S_y t.1),
          IsLocalization.mk'_spec, ← IsScalarTower.algebraMap_apply]
      exact (IsUnit.mul_iff.mp (hmul.symm ▸
        (IsLocalization.AtPrime.isUnit_to_map_iff O_z _ s).mpr hs)).2
    · intro o
      obtain ⟨⟨s, t, ht⟩, ho⟩ := IsLocalization.surj (hW.primeIdealOf ⟨z.1, hzW⟩).asIdeal.primeCompl o
      refine ⟨⟨algebraMap S S_y s, ⟨algebraMap S S_y t, fun h ↦ ht (hcomap ▸ h)⟩⟩, ?_⟩
      simpa only [← IsScalarTower.algebraMap_apply S S_y O_z] using ho
    · intro x₁ x₂ h
      obtain ⟨s₁, t₁, rfl⟩ := IsLocalization.exists_mk'_eq (Algebra.algebraMapSubmonoid S 𝔭.primeCompl) x₁
      obtain ⟨s₂, t₂, rfl⟩ := IsLocalization.exists_mk'_eq (Algebra.algebraMapSubmonoid S 𝔭.primeCompl) x₂
      have hm (s : S) (t : Algebra.algebraMapSubmonoid S 𝔭.primeCompl) :
          algebraMap S_y O_z (IsLocalization.mk' S_y s t) * algebraMap S O_z t.1 =
            algebraMap S O_z s := by
        rw [IsScalarTower.algebraMap_apply S S_y O_z, ← map_mul,
          IsLocalization.mk'_spec, ← IsScalarTower.algebraMap_apply]
      have heq : algebraMap S O_z (s₁ * t₂.1) = algebraMap S O_z (s₂ * t₁.1) := by
        rw [map_mul, map_mul, ← hm s₁ t₁, ← hm s₂ t₂, h]; ring
      obtain ⟨⟨c, hc⟩, hce⟩ :=
        IsLocalization.exists_of_eq (M := (hW.primeIdealOf ⟨z.1, hzW⟩).asIdeal.primeCompl) heq
      refine ⟨⟨algebraMap S S_y c, fun hmem ↦ hc (hcomap ▸ hmem)⟩, ?_⟩
      apply (IsUnit.mul (IsLocalization.map_units S_y t₁)
        (IsLocalization.map_units S_y t₂)).mul_right_cancel
      have hm' (s : S) (t : Algebra.algebraMapSubmonoid S 𝔭.primeCompl) :
          IsLocalization.mk' S_y s t * algebraMap S S_y t.1 = algebraMap S S_y s := by
        rw [IsLocalization.mk'_spec]
      calc (algebraMap S S_y c * IsLocalization.mk' S_y s₁ t₁) *
            (algebraMap S S_y t₁.1 * algebraMap S S_y t₂.1)
          = algebraMap S S_y c * (IsLocalization.mk' S_y s₁ t₁ * algebraMap S S_y t₁.1) *
              algebraMap S S_y t₂.1 := by ring
        _ = algebraMap S S_y (c * (s₁ * t₂.1)) := by
              rw [hm', ← map_mul, ← map_mul, mul_assoc c s₁ t₂.1]
        _ = algebraMap S S_y (c * (s₂ * t₁.1)) := by rw [hce]
        _ = algebraMap S S_y c * (IsLocalization.mk' S_y s₂ t₂ * algebraMap S S_y t₂.1) *
              algebraMap S S_y t₁.1 := by rw [hm', ← map_mul, ← map_mul, mul_assoc c s₂ t₁.1]
        _ = (algebraMap S S_y c * IsLocalization.mk' S_y s₂ t₂) *
              (algebraMap S S_y t₁.1 * algebraMap S S_y t₂.1) := by ring
  refine ⟨alg, hloc, ?_, fun s ↦ IsLocalization.lift_eq _ s⟩
  let : Algebra S_y O_z := alg
  let : Algebra R_y S_y := (stalkToLocFiberHom Q hV hyV).toAlgebra
  let : IsScalarTower A S S_y := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A R_y S_y :=
    IsScalarTower.of_algebraMap_eq' (stalkToLocFiberHom_comp_algebraMap Q hV hyV).symm
  apply IsLocalization.ringHom_ext 𝔭.primeCompl; ext a
  change fS (stalkToLocFiberHom Q hV hyV (algebraMap A R_y a)) =
    π.stalkMap z.1 ((eqToHom (congrArg (quotient L.σY').presheaf.stalk z.2.symm)).hom
      ((quotient L.σY').presheaf.germ V y hyV a))
  rw [← RingHom.comp_apply (stalkToLocFiberHom Q hV hyV),
    stalkToLocFiberHom_comp_algebraMap Q hV hyV, IsScalarTower.algebraMap_apply A S S_y]
  change algebraMap S_y O_z (algebraMap S S_y (algebraMap A S a)) = _
  rw [← IsScalarTower.algebraMap_apply S S_y O_z]
  have hg_eq : (eqToHom (congrArg (quotient L.σY').presheaf.stalk z.2.symm)).hom
      ((quotient L.σY').presheaf.germ V y hyV a) = (quotient L.σY').presheaf.germ V (π z.1) hzW a := by
    have gen : ∀ (y' : quotient L.σY') (hy' : π z.1 = y') (hyV' : y' ∈ V),
        (eqToHom (congrArg (quotient L.σY').presheaf.stalk hy'.symm)).hom
          ((quotient L.σY').presheaf.germ V y' hyV' a) =
        (quotient L.σY').presheaf.germ V (π z.1) hzW a := by
      rintro _ rfl _; rfl
    exact gen y z.2 hyV
  change L.Y'.presheaf.germ W z.1 hzW ((π.app V).hom a) = π.stalkMap z.1 _
  rw [hg_eq]
  exact (ConcreteCategory.congr_hom (Scheme.Hom.germ_stalkMap π V z.1 hzW) a).symm

/-- Canonical completed ring fiber splitting at ANY boundary or interior point `y : quotient L.σY'`,
bundled with its evaluation on pure tensors `r ⊗ₜ s`. -/
def ringFiberSplitPack (Q : S7QuotientProjModel L) (hV : IsAffineOpen V)
    {y : quotient L.σY'} (hyV : y ∈ V) :
    let π := projection L.σY' Q.hσ
    let A := Γ(quotient L.σY', V)
    let S := Γ(L.Y', π ⁻¹ᵁ V)
    letI : Algebra A S := (π.app V).hom.toAlgebra
    let R_y := (quotient L.σY').presheaf.stalk y
    letI : Algebra A R_y := (quotient L.σY').presheaf.algebra_section_stalk ⟨y, hyV⟩
    let Rhat_y := AdicCompletion (maximalIdeal R_y) R_y
    letI : ∀ z : ProjFiber L Q y, Algebra Rhat_y
        (AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1)) :=
      fun z ↦ (adicMapOfComap (maximalIdeal R_y) (maximalIdeal (L.Y'.presheaf.stalk z.1))
        (eqToHom (congrArg (quotient L.σY').presheaf.stalk z.2.symm) ≫ π.stalkMap z.1).hom
        (stalkMap_maximalIdeal_le Q z)).toAlgebra
    { e : Rhat_y ⊗[A] S ≃ₐ[Rhat_y]
        ∀ z : ProjFiber L Q y,
          AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1) //
      ∀ (r : Rhat_y) (s : S) (z : ProjFiber L Q y),
        e (r ⊗ₜ s) z =
          adicMapOfComap (maximalIdeal R_y) (maximalIdeal (L.Y'.presheaf.stalk z.1))
              (eqToHom (congrArg (quotient L.σY').presheaf.stalk z.2.symm) ≫ π.stalkMap z.1).hom
              (stalkMap_maximalIdeal_le Q z) r *
            AdicCompletion.of (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1)
              (L.Y'.presheaf.germ (π ⁻¹ᵁ V) z.1 (projFiber_mem_preimage hyV z) s) } := by
  let π := projection L.σY' Q.hσ
  let A := Γ(quotient L.σY', V)
  let S := Γ(L.Y', π ⁻¹ᵁ V)
  letI : Algebra A S := (π.app V).hom.toAlgebra
  let 𝔭 := (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
  let R_y := (quotient L.σY').presheaf.stalk y
  letI : Algebra A R_y := (quotient L.σY').presheaf.algebra_section_stalk ⟨y, hyV⟩
  letI : IsLocalization.AtPrime R_y 𝔭 := hV.isLocalization_stalk ⟨y, hyV⟩
  let S_y := Localization (Algebra.algebraMapSubmonoid S 𝔭.primeCompl)
  letI : Algebra R_y S_y := (stalkToLocFiberHom Q hV hyV).toAlgebra
  haveI : IsLocallyNoetherian (quotient L.σY') := isLocallyNoetherian_quotient_base L Q
  haveI : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  haveI : IsNoetherianRing R_y := IsLocalization.isNoetherianRing 𝔭.primeCompl R_y inferInstance
  haveI : IsFinite π := Q.instFiniteProj
  haveI : Module.Finite A S := RingHom.finite_algebraMap.mp (finite_app_of_isFinite π V hV)
  haveI : Module.Finite R_y S_y :=
    Module.Finite.equiv (stalkTensorBaseAlgEquiv Q hV hyV).toLinearEquiv
  let Rhat_y := AdicCompletion (maximalIdeal R_y) R_y
  haveI : IsScalarTower A R_y Rhat_y := IsScalarTower.of_algebraMap_eq' rfl
  let e1a_lin := (TensorProduct.AlgebraTensorModule.cancelBaseChange A R_y Rhat_y Rhat_y S).symm
  let e1a : Rhat_y ⊗[A] S ≃ₐ[Rhat_y] Rhat_y ⊗[R_y] (R_y ⊗[A] S) :=
    { e1a_lin with
      map_mul' := fun x y ↦ by
        change e1a_lin (x * y) = e1a_lin x * e1a_lin y
        refine TensorProduct.inductionOn x (fun r₁ s₁ ↦ ?_)
          (fun _ _ h₁ h₂ ↦ by rw [add_mul, map_add, h₁, h₂, map_add, add_mul])
        refine TensorProduct.inductionOn y (fun r₂ s₂ ↦ ?_)
          (fun _ _ h₁ h₂ ↦ by rw [mul_add, map_add, h₁, h₂, map_add, mul_add])
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        change e1a_lin ((r₁ * r₂) ⊗ₜ[A] (s₁ * s₂)) =
          e1a_lin (r₁ ⊗ₜ[A] s₁) * e1a_lin (r₂ ⊗ₜ[A] s₂)
        simp [e1a_lin, Algebra.TensorProduct.tmul_mul_tmul]
      commutes' := fun r ↦ by
        change e1a_lin (r ⊗ₜ[A] 1) = _
        simp [e1a_lin, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.one_def] }
  let e1 : Rhat_y ⊗[A] S ≃ₐ[Rhat_y] Rhat_y ⊗[R_y] S_y :=
    e1a.trans (Algebra.TensorProduct.congr AlgEquiv.refl (stalkTensorBaseAlgEquiv Q hV hyV))
  let I₀ : Ideal S_y := (maximalIdeal R_y).map (algebraMap R_y S_y)
  letI : Algebra Rhat_y (AdicCompletion I₀ S_y) :=
    (AdicCompletion.mapₐ (Algebra.ofId R_y S_y) Ideal.le_comap_map).toRingHom.toAlgebra
  let e2 : Rhat_y ⊗[R_y] S_y ≃ₐ[Rhat_y] AdicCompletion I₀ S_y :=
    { ofTensorProductExtendedRingEquiv (maximalIdeal R_y) with
      commutes' := fun r ↦ by
        change (ofTensorProductExtendedRingEquiv (S := S_y) (maximalIdeal R_y)) (r ⊗ₜ 1) = _
        rw [ofTensorProductExtendedRingEquiv_tmul,
          show AdicCompletion.of I₀ S_y 1 = 1 from map_one (algebraMap S_y _), mul_one]; rfl }
  have hMS := finite_maximalSpectrum_and_pow_le Q hV hyV
  haveI : Finite (MaximalSpectrum S_y) := hMS.1
  let eqZ := projFiberEquivMaximalSpectrum Q hV hyV
  haveI : Finite (ProjFiber L Q y) := Finite.of_equiv _ eqZ.symm
  let Mz : ProjFiber L Q y → Ideal S_y := fun z ↦ (eqZ z).asIdeal
  let Iinf : Ideal S_y := ⨅ z : ProjFiber L Q y, Mz z
  have hpow : ∃ k : ℕ, Iinf ^ k ≤ I₀ := by
    rw [show Iinf = ⨅ M : MaximalSpectrum S_y, M.asIdeal from le_antisymm
      (le_iInf fun M ↦ (iInf_le Mz (eqZ.symm M)).trans_eq
        (congrArg MaximalSpectrum.asIdeal (eqZ.apply_symm_apply M)))
      (le_iInf fun z ↦ iInf_le (fun M : MaximalSpectrum S_y ↦ M.asIdeal) (eqZ z))]
    exact hMS.2
  have hle_inf : I₀ ≤ Iinf := by
    rw [Ideal.map_le_iff_le_comap]
    change maximalIdeal R_y ≤ Ideal.comap (algebraMap R_y S_y) (⨅ z, Mz z)
    rw [Ideal.comap_iInf]
    refine le_iInf fun z ↦ ?_
    have hInt : (algebraMap R_y S_y).IsIntegral :=
      Algebra.isIntegral_def.mp (Algebra.IsIntegral.of_finite R_y S_y)
    have := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap R_y S_y) hInt (Mz z)
    exact (eq_maximalIdeal this).ge
  letI : ∀ z : ProjFiber L Q y, Algebra S (L.Y'.presheaf.stalk z.1) :=
    fun z ↦ L.Y'.presheaf.algebra_section_stalk ⟨z.1, projFiber_mem_preimage hyV z⟩
  letI : ∀ z : ProjFiber L Q y, Algebra S_y (L.Y'.presheaf.stalk z.1) :=
    fun z ↦ (fiberStalkLocalization Q hV hyV z).1
  letI : ∀ z : ProjFiber L Q y, IsLocalization.AtPrime (L.Y'.presheaf.stalk z.1) (Mz z) :=
    fun z ↦ (fiberStalkLocalization Q hV hyV z).2.1
  have hmax_comap : ∀ z : ProjFiber L Q y,
      (maximalIdeal R_y) ≤ (maximalIdeal (L.Y'.presheaf.stalk z.1)).comap
        (eqToHom (congrArg (quotient L.σY').presheaf.stalk z.2.symm) ≫ π.stalkMap z.1).hom :=
    fun z _ ha ↦ by
      rw [Ideal.mem_comap, ← (fiberStalkLocalization Q hV hyV z).2.2.1, RingHom.comp_apply,
        ← IsLocalization.AtPrime.map_eq_maximalIdeal (Mz z) (L.Y'.presheaf.stalk z.1)]
      exact Ideal.mem_map_of_mem _ ((hle_inf.trans (iInf_le Mz z)) (Ideal.mem_map_of_mem _ ha))
  letI : ∀ z : ProjFiber L Q y, Algebra Rhat_y
      (AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1)) :=
    fun z ↦ (adicMapOfComap (maximalIdeal R_y) (maximalIdeal (L.Y'.presheaf.stalk z.1))
      (eqToHom (congrArg (quotient L.σY').presheaf.stalk z.2.symm) ≫ π.stalkMap z.1).hom
      (stalkMap_maximalIdeal_le Q z)).toAlgebra
  have hcop : Pairwise (fun z₁ z₂ ↦ IsCoprime (Mz z₁) (Mz z₂)) := fun z₁ z₂ hne ↦
    (eqZ z₁).isCoprime_of_ne (fun h ↦ hne (eqZ.injective h))
  let e345 : AdicCompletion I₀ S_y ≃ₐ[S_y]
      ∀ z : ProjFiber L Q y,
        AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1) :=
    (AdicCompletion.equivOfPowLe ⟨1, by simpa using hle_inf⟩ hpow).trans
      ((AdicCompletion.coprimeEquiv Mz hcop).trans
        (AlgEquiv.piCongrRight fun z ↦
          AdicCompletion.equivMaximalIdealOfAtPrime (Mz z) (L.Y'.presheaf.stalk z.1)))
  let e345R : AdicCompletion I₀ S_y ≃ₐ[Rhat_y]
      ∀ z : ProjFiber L Q y,
        AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1) :=
    { e345.toRingEquiv with
      commutes' := fun r ↦ funext fun z ↦ AdicCompletion.ext_evalₐ fun n ↦ by
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R_y) n r)
        let f_z : AdicCompletion I₀ S_y →+*
            AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1) :=
          (Pi.evalRingHom _ z).comp e345.toRingHom
        let φ₀ : Rhat_y →+* AdicCompletion I₀ S_y :=
          (AdicCompletion.mapₐ (Algebra.ofId R_y S_y) Ideal.le_comap_map).toRingHom
        have hdiff : r - AdicCompletion.of (maximalIdeal R_y) R_y a ∈
            ((maximalIdeal R_y) ^ n).map (algebraMap R_y Rhat_y) :=
          evalₐ_eq_zero_mem_map_pow (maximalIdeal R_y) n (by rw [map_sub, sub_eq_zero]; exact ha.symm)
        have hker : ∀ (ψ : Rhat_y →+* AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1))
              (L.Y'.presheaf.stalk z.1)),
            (∀ x ∈ maximalIdeal R_y, ψ (AdicCompletion.of (maximalIdeal R_y) R_y x) ∈
              Ideal.map (algebraMap (L.Y'.presheaf.stalk z.1) _)
                (maximalIdeal (L.Y'.presheaf.stalk z.1))) →
            AdicCompletion.evalₐ (maximalIdeal (L.Y'.presheaf.stalk z.1)) n (ψ r) =
              AdicCompletion.evalₐ (maximalIdeal (L.Y'.presheaf.stalk z.1)) n
                (ψ (AdicCompletion.of (maximalIdeal R_y) R_y a)) := fun ψ hψ ↦ by
          rw [← sub_eq_zero, ← map_sub, ← map_sub]
          have hpow_le : ((maximalIdeal R_y) ^ n).map (ψ.comp (algebraMap R_y Rhat_y)) ≤
              RingHom.ker (AdicCompletion.evalₐ (maximalIdeal (L.Y'.presheaf.stalk z.1)) n).toRingHom := by
            rw [Ideal.map_pow]
            have hle1 : ((maximalIdeal R_y).map (ψ.comp (algebraMap R_y Rhat_y))) ≤
                Ideal.map (algebraMap (L.Y'.presheaf.stalk z.1) _) (maximalIdeal (L.Y'.presheaf.stalk z.1)) :=
              Ideal.map_le_iff_le_comap.mpr fun x hx ↦ hψ x hx
            refine (Ideal.pow_right_mono hle1 n).trans ?_
            rw [← Ideal.map_pow]
            exact Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
              change AdicCompletion.evalₐ (maximalIdeal (L.Y'.presheaf.stalk z.1)) n
                (AdicCompletion.of (maximalIdeal (L.Y'.presheaf.stalk z.1))
                  (L.Y'.presheaf.stalk z.1) x) = 0
              rw [AdicCompletion.evalₐ_of, Ideal.Quotient.eq_zero_iff_mem]; exact hx
          exact hpow_le (Ideal.map_map (algebraMap R_y Rhat_y) ψ ▸ Ideal.mem_map_of_mem ψ hdiff)
        have h_ev : ∀ x : R_y, f_z (φ₀ (AdicCompletion.of (maximalIdeal R_y) R_y x)) =
            adicMapOfComap (maximalIdeal R_y) (maximalIdeal (L.Y'.presheaf.stalk z.1))
              (eqToHom (congrArg (quotient L.σY').presheaf.stalk z.2.symm) ≫ π.stalkMap z.1).hom
              (stalkMap_maximalIdeal_le Q z) (AdicCompletion.of (maximalIdeal R_y) R_y x) :=
          fun x ↦ by
            have hm₀ : φ₀ (AdicCompletion.of (maximalIdeal R_y) R_y x) =
                AdicCompletion.of I₀ S_y (algebraMap R_y S_y x) :=
              AdicCompletion.mapₐ_of (Algebra.ofId R_y S_y) Ideal.le_comap_map x
            dsimp only [f_z, RingHom.comp_apply, Pi.evalRingHom_apply]
            rw [hm₀]
            change (e345 (AdicCompletion.of I₀ S_y (algebraMap R_y S_y x))) z = _
            dsimp only [e345, AlgEquiv.trans_apply]
            rw [AdicCompletion.equivOfPowLe_apply, AdicCompletion.ofPowLe_of,
              AlgEquiv.piCongrRight_apply]
            erw [AdicCompletion.coprimeEquiv_of]
            rw [AdicCompletion.equivMaximalIdealOfAtPrime_of]
            change AdicCompletion.of (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1)
                (((algebraMap S_y (L.Y'.presheaf.stalk z.1)).comp (stalkToLocFiberHom Q hV hyV)) x) = _
            rw [(fiberStalkLocalization Q hV hyV z).2.2.1, adicMapOfComap_of]
        have h_rhs : ∀ x ∈ maximalIdeal R_y,
            adicMapOfComap (maximalIdeal R_y) (maximalIdeal (L.Y'.presheaf.stalk z.1))
                (eqToHom (congrArg (quotient L.σY').presheaf.stalk z.2.symm) ≫ π.stalkMap z.1).hom
                (stalkMap_maximalIdeal_le Q z) (AdicCompletion.of (maximalIdeal R_y) R_y x) ∈
              Ideal.map (algebraMap (L.Y'.presheaf.stalk z.1) _)
                (maximalIdeal (L.Y'.presheaf.stalk z.1)) := fun x hx ↦ by
          rw [adicMapOfComap_of]; exact Ideal.mem_map_of_mem _ (hmax_comap z hx)
        change AdicCompletion.evalₐ (maximalIdeal (L.Y'.presheaf.stalk z.1)) n ((f_z.comp φ₀) r) =
          AdicCompletion.evalₐ (maximalIdeal (L.Y'.presheaf.stalk z.1)) n
            (adicMapOfComap (maximalIdeal R_y) (maximalIdeal (L.Y'.presheaf.stalk z.1))
              (eqToHom (congrArg (quotient L.σY').presheaf.stalk z.2.symm) ≫ π.stalkMap z.1).hom
              (stalkMap_maximalIdeal_le Q z) r)
        rw [hker (f_z.comp φ₀) (fun x hx ↦ by simpa [h_ev x] using h_rhs x hx), hker _ h_rhs]
        exact congrArg _ (h_ev a) }
  refine ⟨e1.trans (e2.trans e345R), fun r s z ↦ ?_⟩
  have h1 : r ⊗ₜ[A] s = r • ((1 : Rhat_y) ⊗ₜ[A] s) := by simp [TensorProduct.smul_tmul']
  rw [h1, map_smul, Pi.smul_apply, Algebra.smul_def]; congr 1
  have he1 : e1 ((1 : Rhat_y) ⊗ₜ[A] s) = (1 : Rhat_y) ⊗ₜ[R_y] algebraMap S S_y s := by
    change (Algebra.TensorProduct.congr AlgEquiv.refl (stalkTensorBaseAlgEquiv Q hV hyV))
      (e1a_lin ((1 : Rhat_y) ⊗ₜ[A] s)) = _
    have hca : e1a_lin ((1 : Rhat_y) ⊗ₜ[A] s) = (1 : Rhat_y) ⊗ₜ[R_y] ((1 : R_y) ⊗ₜ[A] s) := by simp [e1a_lin]
    rw [hca, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]; congr 1
    change (Localization.tensorRightAlgEquiv 𝔭.primeCompl S)
        ((Algebra.TensorProduct.congr (IsLocalization.algEquiv 𝔭.primeCompl R_y
          (Localization 𝔭.primeCompl)) AlgEquiv.refl) ((1 : R_y) ⊗ₜ[A] s)) = algebraMap S S_y s
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    simp [Localization.tensorRightAlgEquiv_apply_one_tmul]; rfl
  have he2 : e2 ((1 : Rhat_y) ⊗ₜ[R_y] algebraMap S S_y s) = AdicCompletion.of I₀ S_y (algebraMap S S_y s) := by
    change ofTensorProductExtendedRingEquiv (maximalIdeal R_y) ((1 : Rhat_y) ⊗ₜ[R_y] algebraMap S S_y s) = _
    rw [ofTensorProductExtendedRingEquiv_tmul, map_one, one_mul]
  change (e345 (e2 (e1 ((1 : Rhat_y) ⊗ₜ[A] s)))) z = _; rw [he1, he2]
  dsimp only [e345, AlgEquiv.trans_apply]
  rw [AdicCompletion.equivOfPowLe_apply, AdicCompletion.ofPowLe_of, AlgEquiv.piCongrRight_apply]
  erw [AdicCompletion.coprimeEquiv_of]; rw [AdicCompletion.equivMaximalIdealOfAtPrime_of]
  exact congrArg (AdicCompletion.of _ (L.Y'.presheaf.stalk z.1)) ((fiberStalkLocalization Q hV hyV z).2.2.2 s)

/-- Canonical completed ring fiber splitting at ANY boundary or interior point `y : quotient L.σY'`. -/
def ringFiberSplitEquiv (Q : S7QuotientProjModel L) (hV : IsAffineOpen V) {y : quotient L.σY'} (hyV : y ∈ V) :=
  (ringFiberSplitPack Q hV hyV).1

lemma ringFiberSplitEquiv_tmul (Q : S7QuotientProjModel L) (hV : IsAffineOpen V) {y : quotient L.σY'} (hyV : y ∈ V)
    (r : AdicCompletion (maximalIdeal ((quotient L.σY').presheaf.stalk y)) ((quotient L.σY').presheaf.stalk y))
    (s : Γ(L.Y', projection L.σY' Q.hσ ⁻¹ᵁ V)) (z : ProjFiber L Q y) :
    let π := projection L.σY' Q.hσ
    let A := Γ(quotient L.σY', V); let S := Γ(L.Y', π ⁻¹ᵁ V)
    letI : Algebra A S := (π.app V).hom.toAlgebra
    let R_y := (quotient L.σY').presheaf.stalk y
    letI : Algebra A R_y := (quotient L.σY').presheaf.algebra_section_stalk ⟨y, hyV⟩
    ringFiberSplitEquiv Q hV hyV (r ⊗ₜ s) z =
      adicMapOfComap (maximalIdeal R_y) (maximalIdeal (L.Y'.presheaf.stalk z.1))
          (eqToHom (congrArg (quotient L.σY').presheaf.stalk z.2.symm) ≫ π.stalkMap z.1).hom
          (stalkMap_maximalIdeal_le Q z) r *
        AdicCompletion.of (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1)
          (L.Y'.presheaf.germ (π ⁻¹ᵁ V) z.1 (projFiber_mem_preimage hyV z) s) :=
  (ringFiberSplitPack Q hV hyV).2 r s z

end RingFiberSplit

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
