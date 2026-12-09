module

public import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactBaseChange
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitBaseFracEmb
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitFormGrowth
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitTwistedQExpCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitFormAlgebraicity
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitFracAct
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitSegreRatioEval
import Mathlib.Tactic.Choose
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lift
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic

/-!
# Complex Base-Change Chart of `yOrbμ` and Modularity of Local Sections (`OrbitComplexChart`)

1. `yOrbSegreOpen`, `isAffineOpen_yOrbSegreOpen`, `yOrbSegreToFracℂ`.
2. `gamma_form_div_segre_pow_in_complex_span`: any `Gamma P 𝔫 c₀`-form `φ` of weight `d * I * wS`
   satisfies `φ / (segreThetaForm s)^(d * I) = ∑ i, c_i * yOrbSegreToFracℂ s (a_i)` for finite
   `c_i : ℂ` and `a_i : Γ(yOrbμ, yOrbSegreOpen s)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits NumberField NumberField.InfinitePlace
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
  UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
open scoped Classical Matrix nonZeroDivisors NumberField Polynomial TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

section SegreOpen

/-- Preimage of `orbitBaseBasicOpen M 𝔫 c₀ s` on `yOrbμ M 𝔫 c₀`. -/
def yOrbSegreOpen (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (s : OrbitBaseSegreCoord M 𝔫 c₀) : (yOrbμ M 𝔫 c₀).Opens :=
  yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ orbitBaseBasicOpen M 𝔫 c₀ s

lemma isAffineOpen_yOrbSegreOpen (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (s : OrbitBaseSegreCoord M 𝔫 c₀) :
    IsAffineOpen (yOrbSegreOpen M 𝔫 c₀ s) := by
  have : IsFinite (yOrbToBaseμ M 𝔫 c₀) := isFinite_yOrbToBaseμ M 𝔫 c₀
  exact IsAffineHom.isAffine_preimage _ (isAffineOpen_orbitBaseBasicOpen M 𝔫 c₀ s)

lemma nonempty_yOrbSegreOpen (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {s : OrbitBaseSegreCoord M 𝔫 c₀}
    (hs : segreThetaForm M 𝔫 c₀ s ≠ 0) :
    Nonempty (yOrbSegreOpen M 𝔫 c₀ s) := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  let : IsDominant (yOrbToBaseμ M 𝔫 c₀) := isDominant_yOrbToBaseμ M 𝔫 c₀
  obtain ⟨hne, _⟩ := segreThetaForm_div_eq_orbitBaseToFracℂ M 𝔫 c₀ s s hs
  refine ⟨⟨genericPoint (yOrbμ M 𝔫 c₀), ?_⟩⟩
  change yOrbToBaseμ M 𝔫 c₀ (genericPoint (yOrbμ M 𝔫 c₀)) ∈ orbitBaseBasicOpen M 𝔫 c₀ s
  rw [genericPoint_map_of_isDominant]; exact Scheme.genericPoint_mem _

/-- Embedding `Γ(yOrbμ, yOrbSegreOpen s) →+* Frac(HolomorphicHalfSpaceRing F)`. -/
def yOrbSegreToFracℂ (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (s : OrbitBaseSegreCoord M 𝔫 c₀)
    [Nonempty (yOrbSegreOpen M 𝔫 c₀ s)] :
    Γ(yOrbμ M 𝔫 c₀, yOrbSegreOpen M 𝔫 c₀ s) →+* FractionRing (HolomorphicHalfSpaceRing F) :=
  letI := isIntegral_yOrbμ M 𝔫 c₀
  (orbitTwistedToFracℂ M 𝔫 c₀).comp
    ((yOrbμFunctionFieldEquiv M 𝔫 c₀).toRingHom.comp
      ((yOrbμ M 𝔫 c₀).germToFunctionField (yOrbSegreOpen M 𝔫 c₀ s)).hom)

lemma yOrbSegreToFracℂ_app_base (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (s : OrbitBaseSegreCoord M 𝔫 c₀)
    [Nonempty (orbitBaseBasicOpen M 𝔫 c₀ s)] [Nonempty (yOrbSegreOpen M 𝔫 c₀ s)]
    (b : Γ(orbitBaseScheme M 𝔫 c₀, orbitBaseBasicOpen M 𝔫 c₀ s)) :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    yOrbSegreToFracℂ M 𝔫 c₀ s ((yOrbToBaseμ M 𝔫 c₀).app (orbitBaseBasicOpen M 𝔫 c₀ s) b) =
      orbitBaseToFracℂ M 𝔫 c₀
        ((orbitBaseScheme M 𝔫 c₀).germToFunctionField (orbitBaseBasicOpen M 𝔫 c₀ s) b) := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  let : IsDominant (yOrbToBaseμ M 𝔫 c₀) := isDominant_yOrbToBaseμ M 𝔫 c₀
  have hgerm : ((yOrbμ M 𝔫 c₀).germToFunctionField (yOrbSegreOpen M 𝔫 c₀ s)).hom
      ((yOrbToBaseμ M 𝔫 c₀).app (orbitBaseBasicOpen M 𝔫 c₀ s) b) =
      (dominantFunctionFieldMap (yOrbToBaseμ M 𝔫 c₀)).hom
        (((orbitBaseScheme M 𝔫 c₀).germToFunctionField (orbitBaseBasicOpen M 𝔫 c₀ s)).hom b) :=
    (ConcreteCategory.congr_hom
      (germToFunctionField_comp_dominantFunctionFieldMap (yOrbToBaseμ M 𝔫 c₀) _) b).symm
  change orbitTwistedToFracℂ M 𝔫 c₀ (yOrbμFunctionFieldEquiv M 𝔫 c₀ _) = _
  rw [hgerm]; exact orbitTwistedToFracℂ_comp_yOrbμ M 𝔫 c₀ _

end SegreOpen

section ComplexSpan

private lemma isIntegrallyClosed_of_tensor_complex_domain {O A : Type}
    [CommRing O] [IsDomain O] [CommRing A] [Algebra O A]
    (ιO : O →+* ℂ) (hιO : Function.Injective ιO)
    (hnormA : IsNormalScheme (Spec (.of A)))
    (hlftA : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap O A))))
    (hdom : letI : Algebra O ℂ := ιO.toAlgebra; IsDomain (ℂ ⊗[O] A)) :
    letI : Algebra O ℂ := ιO.toAlgebra; IsIntegrallyClosed (ℂ ⊗[O] A) := by
  let : Algebra O ℂ := ιO.toAlgebra
  have hnorm_pb : IsNormalScheme
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap O A))) (Spec.map (CommRingCat.ofHom ιO))) :=
    (isNormalScheme_and_locallyNoetherian_complexBaseChange
      (Spec.map (CommRingCat.ofHom (algebraMap O A))) ιO hιO).1
  let e_pb : Spec (.of (ℂ ⊗[O] A)) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap O A))) (Spec.map (CommRingCat.ofHom ιO)) :=
    (pullbackSpecIso O ℂ A).symm ≪≫ pullbackSymmetry _ _
  have hnorm_S : IsNormalScheme (Spec (.of (ℂ ⊗[O] A))) :=
    IsNormalScheme.of_isOpenImmersion e_pb.hom
  let : IsDomain (ℂ ⊗[O] A) := hdom
  have : AlgebraicGeometry.IsIntegral (Spec (.of (ℂ ⊗[O] A))) := inferInstance
  have hIC_Γ : IsIntegrallyClosed Γ(Spec (.of (ℂ ⊗[O] A)), ⊤) :=
    IsNormalScheme.isIntegrallyClosed_of_isAffineOpen (isAffineOpen_top _)
  exact IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (.of (ℂ ⊗[O] A))).commRingCatIsoToRingEquiv

private lemma tensor_complex_injective_of_linIndep {O A E L : Type}
    [CommRing O] [IsDomain O] [CommRing A] [Field E] [Field L] [Algebra ℂ L]
    (ιO : O →+* ℂ) (hιO : Function.Injective ιO)
    (ιA : O →+* A) (j : A →+* E) (hj : Function.Injective j)
    (φ : E →+* L) (hcompat : ∀ r : O, φ (j (ιA r)) = algebraMap ℂ L (ιO r))
    (hlin : letI : Algebra (FractionRing O) ℂ := (IsFractionRing.lift hιO).toAlgebra
      ∀ {ι : Type} (s : Finset ι) (c : ι → ℂ) (x : ι → E),
        LinearIndependent (FractionRing O) c →
        ∑ i ∈ s, algebraMap ℂ L (c i) * φ (x i) = 0 → ∀ i ∈ s, x i = 0) :
    letI : Algebra O ℂ := ιO.toAlgebra
    letI : Algebra O A := ιA.toAlgebra
    letI : Algebra O L := ((algebraMap ℂ L).comp ιO).toAlgebra
    let ψ : ℂ ⊗[O] A →ₐ[O] L := Algebra.TensorProduct.lift
      { toRingHom := algebraMap ℂ L, commutes' := fun _ ↦ rfl }
      { toRingHom := φ.comp j, commutes' := hcompat }
      (fun _ _ ↦ mul_comm _ _)
    Function.Injective ψ := by
  let K := FractionRing O
  let : Algebra O ℂ := ιO.toAlgebra
  let : Algebra O A := ιA.toAlgebra
  let : Algebra O E := (j.comp ιA).toAlgebra
  let : Algebra O L := ((algebraMap ℂ L).comp ιO).toAlgebra
  let : Algebra K ℂ := (IsFractionRing.lift hιO).toAlgebra
  let : IsScalarTower O K ℂ :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (IsFractionRing.lift_algebraMap hιO r).symm
  have hιE_inj : Function.Injective (j.comp ιA) := fun r₁ r₂ h ↦ by
    have := congrArg φ h; rw [RingHom.comp_apply, RingHom.comp_apply, hcompat, hcompat] at this
    exact hιO ((algebraMap ℂ L).injective this)
  let : Algebra K E := (IsFractionRing.lift hιE_inj).toAlgebra
  let : IsScalarTower O K E :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (IsFractionRing.lift_algebraMap hιE_inj r).symm
  have hflatK : Module.Flat O K := IsLocalization.flat K O⁰
  have hflatℂ : Module.Flat O ℂ := Module.Flat.trans O K ℂ
  let jL : A →ₗ[O] E :=
    { toFun := j, map_add' := map_add j, map_smul' := fun r a ↦ map_mul j (ιA r) a }
  have hlT_inj : Function.Injective (TensorProduct.map (LinearMap.id : ℂ →ₗ[O] ℂ) jL) :=
    Module.Flat.lTensor_preserves_injective_linearMap jL hj
  let ψE : ℂ ⊗[O] E →ₐ[O] L := Algebra.TensorProduct.lift
    { toRingHom := algebraMap ℂ L, commutes' := fun _ ↦ rfl }
    { toRingHom := φ, commutes' := hcompat }
    (fun _ _ ↦ mul_comm _ _)
  have hslide (k : K) (c : ℂ) (x : E) : (k • c) ⊗ₜ[O] x = c ⊗ₜ[O] (k • x) := by
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective O⁰ k
    have hsK : algebraMap O K s.1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr (nonZeroDivisors.ne_zero s.2)
    have hsk : algebraMap O K s.1 * k = algebraMap O K r := by
      rw [← hrs, mul_comm]; exact IsLocalization.mk'_spec K r s
    have hx_eq : x = s.1 • ((algebraMap O K s.1)⁻¹ • x) := by
      rw [← IsScalarTower.algebraMap_smul K s.1, smul_smul, mul_inv_cancel₀ hsK, one_smul]
    calc (k • c) ⊗ₜ[O] x
        = (k • c) ⊗ₜ[O] (s.1 • ((algebraMap O K s.1)⁻¹ • x)) := by rw [← hx_eq]
      _ = (r • c) ⊗ₜ[O] ((algebraMap O K s.1)⁻¹ • x) :=
          (TensorProduct.smul_tmul _ _ _).symm.trans <| by
            congr 1; rw [← IsScalarTower.algebraMap_smul K s.1, smul_smul, hsk,
              IsScalarTower.algebraMap_smul K r]
      _ = c ⊗ₜ[O] (k • x) := (TensorProduct.smul_tmul _ _ _).trans <| by
            congr 1; rw [← IsScalarTower.algebraMap_smul K r, smul_smul, ← hsk,
              mul_comm (algebraMap O K s.1) k, mul_assoc, mul_inv_cancel₀ hsK, mul_one]
  let b := Module.Free.chooseBasis K ℂ
  have hrep (w : ℂ ⊗[O] E) : ∃ (s : Finset _) (x : _ → E), w = ∑ i ∈ s, b i ⊗ₜ[O] x i := by
    induction w using TensorProduct.inductionOn with
    | tmul c x =>
      refine ⟨(b.repr c).support, fun i ↦ (b.repr c i) • x, ?_⟩
      conv_lhs => rw [← b.linearCombination_repr c, Finsupp.linearCombination_apply]
      rw [Finsupp.sum, TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun i _ ↦ hslide _ _ _
    | add u v ihu ihv =>
      obtain ⟨s₁, x₁, rfl⟩ := ihu; obtain ⟨s₂, x₂, rfl⟩ := ihv
      refine ⟨s₁ ∪ s₂, fun i ↦ (if i ∈ s₁ then x₁ i else 0) + (if i ∈ s₂ then x₂ i else 0), ?_⟩
      simp_rw [TensorProduct.tmul_add, Finset.sum_add_distrib]
      congr 1
      · exact (Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left hi]).symm.trans
          (Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by rw [ite_eq_right hi, TensorProduct.tmul_zero])
      · exact (Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left hi]).symm.trans
          (Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by rw [ite_eq_right hi, TensorProduct.tmul_zero])
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hcomp_z : ψE (TensorProduct.map (LinearMap.id : ℂ →ₗ[O] ℂ) jL z) = 0 := by
    refine (?_ : ψE (TensorProduct.map LinearMap.id jL z) = _).trans hz
    clear hz
    induction z using TensorProduct.inductionOn with
    | tmul c a =>
      let f₁ : ℂ →ₐ[O] L := { toRingHom := algebraMap ℂ L, commutes' := fun _ ↦ rfl }
      let f₂ : A →ₐ[O] L := { toRingHom := φ.comp j, commutes' := hcompat }
      change ψE (c ⊗ₜ[O] j a) = Algebra.TensorProduct.lift f₁ f₂ (fun _ _ ↦ mul_comm _ _) (c ⊗ₜ[O] a)
      exact (Algebra.TensorProduct.lift_tmul _ _ _ c (j a)).trans
        (Algebra.TensorProduct.lift_tmul f₁ f₂ (fun _ _ ↦ Commute.all _ _) c a).symm
    | add u v ihu ihv => rw [map_add, map_add, map_add, ihu, ihv]
  obtain ⟨s, x, hx⟩ := hrep (TensorProduct.map LinearMap.id jL z)
  rw [hx, map_sum] at hcomp_z
  have hsum : ∑ i ∈ s, algebraMap ℂ L (b i) * φ (x i) = 0 :=
    (Finset.sum_congr rfl fun i _ ↦ (Algebra.TensorProduct.lift_tmul _ _ _ (b i) (x i)).symm).trans hcomp_z
  have hxi := hlin s b x b.linearIndependent hsum
  apply hlT_inj; rw [map_zero, hx]
  exact Finset.sum_eq_zero fun i hi ↦ by rw [hxi i hi, TensorProduct.tmul_zero]

private lemma exists_fin_tmul_sum {R A B : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (z : A ⊗[R] B) :
    ∃ (n : ℕ) (a : Fin n → A) (b : Fin n → B), z = ∑ i : Fin n, a i ⊗ₜ[R] b i := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => exact ⟨1, fun _ ↦ a, fun _ ↦ b, by simp⟩
  | add u v ihu ihv =>
    obtain ⟨n₁, a₁, b₁, rfl⟩ := ihu; obtain ⟨n₂, a₂, b₂, rfl⟩ := ihv
    refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append b₁ b₂, ?_⟩
    rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]

private lemma exists_complex_span_of_tensor_ic {O A E L : Type}
    [CommRing O] [IsDomain O] [CommRing A] [Field E] [Field L] [Algebra ℂ L]
    (ιO : O →+* ℂ) (hιO : Function.Injective ιO)
    (ιA : O →+* A) (j : A →+* E) (hj : Function.Injective j)
    (hj_frac : ∀ x : E, ∃ a₁ a₂ : A, x = j a₁ / j a₂)
    (φ : E →+* L) (hcompat : ∀ r : O, φ (j (ιA r)) = algebraMap ℂ L (ιO r))
    (hnormA : IsNormalScheme (Spec (.of A)))
    (hlftA : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom ιA)))
    (hlin : letI : Algebra (FractionRing O) ℂ := (IsFractionRing.lift hιO).toAlgebra
      ∀ {ι : Type} (s : Finset ι) (c : ι → ℂ) (x : ι → E),
        LinearIndependent (FractionRing O) c →
        ∑ i ∈ s, algebraMap ℂ L (c i) * φ (x i) = 0 → ∀ i ∈ s, x i = 0)
    (As : Subalgebra ℂ L) (hAs : As ≤ Algebra.adjoin ℂ (Set.range (φ.comp j)))
    {v : L} (hv_field : v ∈ IntermediateField.adjoin ℂ (Set.range φ))
    (hv_int : _root_.IsIntegral As v) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (a : Fin n → A),
      v = ∑ i : Fin n, algebraMap ℂ L (c i) * φ (j (a i)) := by
  let : Algebra O ℂ := ιO.toAlgebra; let : Algebra O A := ιA.toAlgebra
  let : Algebra O L := ((algebraMap ℂ L).comp ιO).toAlgebra; let B := ℂ ⊗[O] A
  let f₁ : ℂ →ₐ[O] L := { toRingHom := algebraMap ℂ L, commutes' := fun _ ↦ rfl }
  let f₂ : A →ₐ[O] L := { toRingHom := φ.comp j, commutes' := hcompat }
  let ψ : B →ₐ[O] L := Algebra.TensorProduct.lift f₁ f₂ (fun _ _ ↦ mul_comm _ _)
  have hψ_tmul (c : ℂ) (a : A) : ψ (c ⊗ₜ[O] a) = algebraMap ℂ L c * φ (j a) :=
    Algebra.TensorProduct.lift_tmul f₁ f₂ _ c a
  have hψ_inj : Function.Injective ψ := tensor_complex_injective_of_linIndep ιO hιO ιA j hj φ hcompat hlin
  let : IsDomain B := Function.Injective.isDomain ψ.toRingHom hψ_inj
  have hIC : IsIntegrallyClosed B := isIntegrallyClosed_of_tensor_complex_domain ιO hιO hnormA hlftA inferInstance
  let ψF : FractionRing B →+* L := IsFractionRing.lift (g := ψ.toRingHom) hψ_inj
  have hψF_alg (b : B) : ψF (algebraMap B (FractionRing B) b) = ψ b := IsFractionRing.lift_algebraMap hψ_inj b
  let FB : IntermediateField ℂ L :=
    { ψF.fieldRange with algebraMap_mem' := fun c ↦ ⟨algebraMap B _ (c ⊗ₜ[O] 1), by
        rw [hψF_alg, hψ_tmul, map_one, map_one, mul_one]⟩ }
  have hE_le : IntermediateField.adjoin ℂ (Set.range φ) ≤ FB :=
    IntermediateField.adjoin_le_iff.mpr fun _ ⟨x, hx⟩ ↦ by
      obtain ⟨a₁, a₂, rfl⟩ := hj_frac x; rw [← hx, map_div₀]
      exact div_mem ⟨algebraMap B _ (1 ⊗ₜ[O] a₁), by rw [hψF_alg, hψ_tmul, map_one, one_mul]⟩
        ⟨algebraMap B _ (1 ⊗ₜ[O] a₂), by rw [hψF_alg, hψ_tmul, map_one, one_mul]⟩
  obtain ⟨v₀, hv₀⟩ := hE_le hv_field
  let Rψ : Subalgebra ℂ L :=
    { ψ.toRingHom.range with algebraMap_mem' := fun c ↦ ⟨c ⊗ₜ[O] 1, by
        change ψ _ = _; rw [hψ_tmul, map_one, map_one, mul_one]⟩ }
  have hAs_le : As ≤ Rψ := hAs.trans <| Algebra.adjoin_le fun _ ⟨a, ha⟩ ↦
    ⟨1 ⊗ₜ[O] a, by change ψ _ = _; rw [hψ_tmul, map_one, one_mul]; exact ha⟩
  have hv₀_int : _root_.IsIntegral B v₀ := by
    obtain ⟨q, hq_m, hq_ev⟩ := hv_int
    have hlift_ex (z : As) : ∃ b : B, ψ b = z.1 := hAs_le z.2
    choose lift hlift using hlift_ex
    let fB : As →+* B :=
      { toFun := lift
        map_one' := hψ_inj (by rw [hlift, map_one]; rfl)
        map_zero' := hψ_inj (by rw [hlift, map_zero]; rfl)
        map_mul' := fun x y ↦ hψ_inj (by rw [map_mul, hlift, hlift, hlift]; rfl)
        map_add' := fun x y ↦ hψ_inj (by rw [map_add, hlift, hlift, hlift]; rfl) }
    refine ⟨q.map fB, hq_m.map fB, ψF.injective ?_⟩
    rw [map_zero, Polynomial.hom_eval₂, hv₀, Polynomial.eval₂_map]
    have hcomp : (ψF.comp (algebraMap B (FractionRing B))).comp fB = algebraMap As L :=
      RingHom.ext fun z ↦ (hψF_alg (lift z)).trans (hlift z)
    rwa [hcomp]
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hv₀_int
  have hv_eq : v = ψ b := by rw [← hv₀, ← hb, hψF_alg]
  obtain ⟨n, c, a, rfl⟩ := exists_fin_tmul_sum b
  exact ⟨n, c, a, by rw [hv_eq, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ hψ_tmul (c i) (a i)⟩

/-- Any `Gamma P 𝔫 c₀`-form of weight `d * I * wS` divided by `(segreThetaForm s)^(d * I)` lies in
the `ℂ`-linear span of `yOrbSegreToFracℂ s (Γ(yOrbμ, yOrbSegreOpen s))`. -/
theorem gamma_form_div_segre_pow_in_complex_span (hF : 2 ≤ Module.finrank ℚ F)
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F) {cp : OrbitCuspParams M 𝔫 c₀ g}
    (td : OrbitTwistedQExpData M 𝔫 c₀ cp)
    {d : ℕ} (hd : 0 < d) {φ : HolomorphicHalfSpaceRing F}
    (hφ : φ.1 ∈ ClassicalSubgroupForms (Gamma P 𝔫 c₀)
      ((d * orbitIndexInOne M 𝔫 c₀ * segreWeight M 𝔫 c₀ : ℕ) : ℤ))
    (s : OrbitBaseSegreCoord M 𝔫 c₀) (hs : segreThetaForm M 𝔫 c₀ s ≠ 0) :
    letI : Nonempty (yOrbSegreOpen M 𝔫 c₀ s) := nonempty_yOrbSegreOpen M 𝔫 c₀ hs
    let D := d * orbitIndexInOne M 𝔫 c₀
    ∃ (n : ℕ) (c : Fin n → ℂ) (a : Fin n → Γ(yOrbμ M 𝔫 c₀, yOrbSegreOpen M 𝔫 c₀ s)),
      algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) φ /
          algebraMap _ _ (segreThetaForm M 𝔫 c₀ s ^ D) =
        ∑ i : Fin n, algebraMap ℂ _ (c i) * yOrbSegreToFracℂ M 𝔫 c₀ s (a i) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  let : IsNormalScheme (yOrbμ M 𝔫 c₀) := isNormalScheme_yOrbμ M 𝔫 c₀
  let : LocallyOfFiniteType (yOrbBaseμ M 𝔫 c₀) := locallyOfFiniteType_yOrbBaseμ M 𝔫 c₀
  let : IsDominant (yOrbToBaseμ M 𝔫 c₀) := isDominant_yOrbToBaseμ M 𝔫 c₀
  let : Algebra (orbitBaseScheme M 𝔫 c₀).functionField (yOrbμ M 𝔫 c₀).functionField :=
    (dominantFunctionFieldMap (yOrbToBaseμ M 𝔫 c₀)).hom.toAlgebra
  let : Algebra (orbitBaseScheme M 𝔫 c₀).functionField (OrbitTwistedField M 𝔫 c₀) :=
    (kZToTwistedField M 𝔫 c₀).toAlgebra
  let W := yOrbSegreOpen M 𝔫 c₀ s; let A := Γ(yOrbμ M 𝔫 c₀, W)
  let L := FractionRing (HolomorphicHalfSpaceRing F)
  have hW_aff : IsAffineOpen W := isAffineOpen_yOrbSegreOpen M 𝔫 c₀ s
  let : Nonempty W := nonempty_yOrbSegreOpen M 𝔫 c₀ hs
  obtain ⟨hneU, _⟩ := segreThetaForm_div_eq_orbitBaseToFracℂ M 𝔫 c₀ s s hs
  let ιA : M.OGlob →+* A :=
    ((Scheme.ΓSpecIso (.of M.OGlob)).inv ≫ (yOrbBaseμ M 𝔫 c₀).appLE ⊤ W (by simp)).hom
  let j : A →+* OrbitTwistedField M 𝔫 c₀ :=
    (yOrbμFunctionFieldEquiv M 𝔫 c₀).toRingHom.comp ((yOrbμ M 𝔫 c₀).germToFunctionField W).hom
  have hj_inj : Function.Injective j :=
    (yOrbμFunctionFieldEquiv M 𝔫 c₀).injective.comp ((yOrbμ M 𝔫 c₀).germToFunctionField_injective W)
  have hcompat (r : M.OGlob) : orbitTwistedToFracℂ M 𝔫 c₀ (j (ιA r)) = algebraMap ℂ L (M.ιO r) := by
    let U := orbitBaseBasicOpen M 𝔫 c₀ s
    have hbase_eq : (yOrbBaseμ M 𝔫 c₀).appLE ⊤ W (by simp) =
        (orbitBaseBase M 𝔫 c₀).appLE ⊤ U (by simp) ≫ (yOrbToBaseμ M 𝔫 c₀).app U := by
      change (yOrbToBaseμ M 𝔫 c₀ ≫ orbitBaseBase M 𝔫 c₀).appLE ⊤ W (by simp) = _
      simp only [Scheme.Hom.appLE, Scheme.Hom.comp_app, Category.assoc]
      exact (Category.assoc _ _ _).trans (congrArg ((orbitBaseBase M 𝔫 c₀).app ⊤ ≫ ·)
        ((yOrbToBaseμ M 𝔫 c₀).naturality (homOfLE (by simp : U ≤ orbitBaseBase M 𝔫 c₀ ⁻¹ᵁ ⊤)).op).symm)
    change yOrbSegreToFracℂ M 𝔫 c₀ s
      ((yOrbBaseμ M 𝔫 c₀).appLE ⊤ W (by simp) ((Scheme.ΓSpecIso (.of M.OGlob)).inv r)) = _
    rw [hbase_eq]
    change yOrbSegreToFracℂ M 𝔫 c₀ s ((yOrbToBaseμ M 𝔫 c₀).app U
      ((orbitBaseBase M 𝔫 c₀).appLE ⊤ U (by simp) ((Scheme.ΓSpecIso (.of M.OGlob)).inv r))) = _
    rw [yOrbSegreToFracℂ_app_base]
    have hgerm := ConcreteCategory.congr_hom
      ((orbitBaseScheme M 𝔫 c₀).presheaf.germ_res (homOfLE (le_top : U ≤ ⊤))
        (genericPoint (orbitBaseScheme M 𝔫 c₀)) (Scheme.genericPoint_mem U))
      ((orbitBaseBase M 𝔫 c₀).appTop ((Scheme.ΓSpecIso (.of M.OGlob)).inv r))
    have hc : ((orbitBaseScheme M 𝔫 c₀).germToFunctionField U).hom
        ((orbitBaseBase M 𝔫 c₀).appLE ⊤ U (by simp) ((Scheme.ΓSpecIso (.of M.OGlob)).inv r)) =
        orbitBaseConstHom M 𝔫 c₀ (algebraMap M.OGlob M.KGlob r) :=
      hgerm.trans (schemeConstFieldHom_algebraMap M (orbitBaseBase M 𝔫 c₀) _ r).symm
    change orbitBaseToFracℂ M 𝔫 c₀ (((orbitBaseScheme M 𝔫 c₀).germToFunctionField U).hom _) = _
    rw [hc, orbitBaseToFracℂ_comp_constHom]
    exact congrArg (algebraMap ℂ L) (IsFractionRing.lift_algebraMap M.hιO r)
  have hfA_eq : hW_aff.fromSpec ≫ yOrbBaseμ M 𝔫 c₀ = Spec.map (CommRingCat.ofHom ιA) := by
    have h1 := (isAffineOpen_top (Spec (.of M.OGlob))).SpecMap_appLE_fromSpec
      (yOrbBaseμ M 𝔫 c₀) hW_aff (by simp)
    rw [← h1, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]; rfl
  have hnormA : IsNormalScheme (Spec (.of A)) := IsNormalScheme.of_isOpenImmersion hW_aff.fromSpec
  have hlftA : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom ιA)) := by rw [← hfA_eq]; infer_instance
  have hj_frac (x : OrbitTwistedField M 𝔫 c₀) : ∃ a₁ a₂ : A, x = j a₁ / j a₂ := by
    let : IsDomain A := Function.Injective.isDomain j hj_inj
    let : Algebra A (yOrbμ M 𝔫 c₀).functionField := ((yOrbμ M 𝔫 c₀).germToFunctionField W).hom.toAlgebra
    have : IsFractionRing A (yOrbμ M 𝔫 c₀).functionField :=
      functionField_isFractionRing_of_isAffineOpen (yOrbμ M 𝔫 c₀) W hW_aff
    obtain ⟨⟨a₁, a₂⟩, ha⟩ := IsLocalization.mk'_surjective A⁰ ((yOrbμFunctionFieldEquiv M 𝔫 c₀).symm x)
    have h1 : (yOrbμFunctionFieldEquiv M 𝔫 c₀).symm x = ((yOrbμ M 𝔫 c₀).germToFunctionField W).hom a₁ /
        ((yOrbμ M 𝔫 c₀).germToFunctionField W).hom a₂.1 := by rw [← ha]; exact IsFractionRing.mk'_eq_div a₂
    have h2 := congrArg (yOrbμFunctionFieldEquiv M 𝔫 c₀) h1
    rw [AlgEquiv.apply_symm_apply, map_div₀] at h2; exact ⟨a₁, a₂.1, h2⟩
  let As : Subalgebra ℂ L := Algebra.adjoin ℂ (Set.range fun s' : OrbitBaseSegreCoord M 𝔫 c₀ ↦
    algebraMap (HolomorphicHalfSpaceRing F) L (segreThetaForm M 𝔫 c₀ s') /
      algebraMap _ L (segreThetaForm M 𝔫 c₀ s))
  have hAs : As ≤ Algebra.adjoin ℂ (Set.range ((orbitTwistedToFracℂ M 𝔫 c₀).comp j)) := by
    refine Algebra.adjoin_le fun _ ⟨s', hs'⟩ ↦ ?_
    obtain ⟨_, heq⟩ := segreThetaForm_div_eq_orbitBaseToFracℂ M 𝔫 c₀ s s' hs
    exact Algebra.subset_adjoin ⟨(yOrbToBaseμ M 𝔫 c₀).app (orbitBaseBasicOpen M 𝔫 c₀ s)
      (segreRatioSection M 𝔫 c₀ s s'),
      (yOrbSegreToFracℂ_app_base M 𝔫 c₀ s _).trans (heq.trans hs')⟩
  have hK1_le : IntermediateField.adjoin ℂ (Set.range (orbitK1ToFracℂ M 𝔫 c₀)) ≤
      IntermediateField.adjoin ℂ (Set.range (orbitTwistedToFracℂ M 𝔫 c₀)) := by
    refine IntermediateField.adjoin_le_iff.mpr fun _ ⟨a, ha⟩ ↦ ha ▸ ?_
    exact Algebra.adjoin_le
      (S := (IntermediateField.adjoin ℂ (Set.range (orbitTwistedToFracℂ M 𝔫 c₀))).toSubalgebra)
      (fun _ hz ↦ IntermediateField.subset_adjoin _ _ hz)
      (orbitK1ToFracℂ_mem_adjoin_twisted M 𝔫 c₀ a)
  obtain ⟨hv_K1, hv_int⟩ := gamma_form_div_segre_pow_mem_and_integral hF M 𝔫 c₀ hd hφ s hs
  exact exists_complex_span_of_tensor_ic M.ιO M.hιO ιA j hj_inj hj_frac
    (orbitTwistedToFracℂ M 𝔫 c₀) hcompat hnormA hlftA
    (fun s c x hc hsum ↦ orbitTwistedToFracℂ_zero_of_linIndep M 𝔫 c₀ hg td s c x hc hsum)
    As hAs (hK1_le hv_K1) hv_int

end ComplexSpan

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
