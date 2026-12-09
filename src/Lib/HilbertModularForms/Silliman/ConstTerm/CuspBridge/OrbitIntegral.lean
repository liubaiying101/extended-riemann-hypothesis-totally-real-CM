module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.UnramifiedOrbitCover
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeomIrreducibleOfAlgClosed
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.NormBase
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.Integrality
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Integrality of `yOrbUnr` from `OrbitK1ConstantsPropμ` & Tame Maps `yOrbμToMinCompact` / `yOrbUnrToTame`

1. `geometricallyConnected_genericFiber_of_algClosedIn`, `geometricallyConnected_yOrbμ_of_constants`,
   and `isIntegral_yOrbUnr_of_constants`: derives `AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o)`
   directly from `OrbitK1ConstantsPropμ U.G 𝔫 (orbitBaseClass 𝔫 o)`.
2. `yOrbμToMinCompact` & `yOrbUnrToTame`: canonical proper dominant morphisms from `yOrbμ M 𝔫 c₀`
   to `M.Y (orbitClass 𝔫 c₀ j.2)` and from `yOrbUnr U 𝔫 o` to
   `Y_tame_unr U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge

/-! ### 1. Geometric Connectedness and `IsIntegral (yOrbUnr U 𝔫 o)` from `OrbitK1ConstantsPropμ` -/

section IntegralityFromConstants

/-- If `Y_O` is an integral scheme over a characteristic-zero domain `O` with `K = FractionRing O`
algebraically closed in `Y_O.functionField`, then the generic fiber `Y_K ⟶ Spec K` is
`GeometricallyConnected`. -/
theorem geometricallyConnected_genericFiber_of_algClosedIn
    {O : Type} [CommRing O] [IsDomain O] [CharZero O]
    {Y_O : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y_O]
    (toBase : Y_O ⟶ Spec (.of O))
    (φK : FractionRing O →+* Y_O.functionField)
    (hφK_comm : Spec.map (CommRingCat.ofHom φK) ≫
        Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))) =
      Y_O.fromSpecStalk (genericPoint Y_O) ≫ toBase)
    (halg_L :
      letI : Algebra (FractionRing O) Y_O.functionField := φK.toAlgebra
      ∀ x : Y_O.functionField, IsIntegral (FractionRing O) x →
        x ∈ Set.range (algebraMap (FractionRing O) Y_O.functionField)) :
    GeometricallyConnected (pullback.snd toBase
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))) := by
  let K := FractionRing O
  have : CharZero K := IsFractionRing.charZero O
  let L : CommRingCat := Y_O.functionField
  let : Algebra K L := φK.toAlgebra
  let fK : Spec (.of K) ⟶ Spec (.of O) := Spec.map (CommRingCat.ofHom (algebraMap O K))
  let fL : Spec L ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have hgi_L : GeometricallyIrreducible fL :=
    @geometricallyIrreducible_Spec_field_of_algClosedIn K Y_O.functionField _
      (AlgebraicGeometry.instFieldCarrierFunctionField Y_O) _ _ halg_L
  let g : Spec L ⟶ pullback toBase fK :=
    pullback.lift (Y_O.fromSpecStalk (genericPoint Y_O)) fL hφK_comm.symm
  have hg_snd : g ≫ pullback.snd toBase fK = fL := pullback.lift_snd _ _ _
  have hg_fst : g ≫ pullback.fst toBase fK = Y_O.fromSpecStalk (genericPoint Y_O) :=
    pullback.lift_fst _ _ _
  have hflat_fK : Flat fK := by
    rw [Flat.SpecMap_iff]; change RingHom.Flat (algebraMap O K)
    rw [RingHom.Flat, toAlgebra_algebraMap]; infer_instance
  have : Flat (pullback.fst toBase fK) := inferInstance
  have hdom_g : IsDominant g := by
    refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_iff_forall.mpr fun y ↦ ?_)⟩
    have hsp_O : genericPoint Y_O ⤳ pullback.fst toBase fK y :=
      (genericPoint_spec Y_O).specializes (Set.mem_univ _)
    obtain ⟨η, hη_sp, hη_eq⟩ := Flat.generalizingMap (pullback.fst toBase fK) hsp_O
    have hfib_sub : (pullback.fst toBase fK ⁻¹' {genericPoint Y_O}).Subsingleton := by
      let : Algebra O L := (φK.comp (algebraMap O K)).toAlgebra
      have : IsScalarTower O K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have hcomm_O : Y_O.fromSpecStalk (genericPoint Y_O) ≫ toBase =
          Spec.map (CommRingCat.ofHom (algebraMap O L)) := by
        rw [← hφK_comm, ← Spec.map_comp]; rfl
      let e1 : pullback (pullback.fst toBase fK) (Y_O.fromSpecStalk (genericPoint Y_O)) ≅
          pullback fK (Y_O.fromSpecStalk (genericPoint Y_O) ≫ toBase) :=
        pullbackSymmetry _ _ ≪≫ (pullbackRightPullbackFstIso toBase fK _).trans (pullbackSymmetry _ _)
      let e2 : pullback fK (Y_O.fromSpecStalk (genericPoint Y_O) ≫ toBase) ≅ Spec (.of (K ⊗[O] L)) :=
        pullback.congrHom rfl hcomm_O ≪≫ pullbackSpecIso O K L
      let mulKL : K ⊗[O] L →ₐ[O] L :=
        Algebra.TensorProduct.lift ((Algebra.ofId K L).restrictScalars O) (AlgHom.id O L)
          fun _ _ ↦ Commute.all _ _
      have heq_KL : K ⊗[O] L ≃+* L := RingEquiv.ofBijective mulKL.toRingHom
        ⟨fun x y hxy ↦ by
          have hsec (w : K ⊗[O] L) : w = (1 : K) ⊗ₜ[O] mulKL w := by
            induction w using TensorProduct.inductionOn with
            | add w₁ w₂ h1 h2 => rw [map_add, TensorProduct.tmul_add, ← h1, ← h2]
            | tmul k l =>
              obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) k
              have hbK : algebraMap O K b ≠ 0 := fun h ↦
                nonZeroDivisors.ne_zero hb (IsFractionRing.injective O K (h.trans (map_zero _).symm))
              have hbL : φK (algebraMap O K b) ≠ 0 := fun h ↦
                hbK (φK.injective (h.trans (map_zero _).symm))
              rw [show mulKL ((algebraMap O K a / algebraMap O K b) ⊗ₜ[O] l) =
                φK (algebraMap O K a / algebraMap O K b) * l from
                  Algebra.TensorProduct.lift_tmul _ _ _ _ _]
              calc (algebraMap O K a / algebraMap O K b) ⊗ₜ[O] l
                  = (algebraMap O K a / algebraMap O K b) ⊗ₜ[O]
                      (b • ((φK (algebraMap O K b))⁻¹ * l)) := by
                    congr 1; change l = φK (algebraMap O K b) * ((φK (algebraMap O K b))⁻¹ * l)
                    rw [mul_inv_cancel_left₀ hbL]
                _ = (b • (algebraMap O K a / algebraMap O K b)) ⊗ₜ[O]
                      ((φK (algebraMap O K b))⁻¹ * l) := (TensorProduct.smul_tmul b _ _).symm
                _ = (a • (1 : K)) ⊗ₜ[O] ((φK (algebraMap O K b))⁻¹ * l) := by
                    congr 1; rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_div_cancel₀ _ hbK]
                _ = (1 : K) ⊗ₜ[O] (a • ((φK (algebraMap O K b))⁻¹ * l)) :=
                    TensorProduct.smul_tmul _ _ _
                _ = (1 : K) ⊗ₜ[O] (φK (algebraMap O K a / algebraMap O K b) * l) := by
                    congr 1; change φK (algebraMap O K a) * ((φK (algebraMap O K b))⁻¹ * l) = _
                    rw [map_div₀, div_eq_mul_inv, mul_assoc]
          rw [hsec x, hsec y]; exact congrArg ((1 : K) ⊗ₜ[O] ·) hxy,
         fun l ↦ ⟨(1 : K) ⊗ₜ[O] l, by
          change mulKL ((1 : K) ⊗ₜ[O] l) = l
          exact (Algebra.TensorProduct.lift_tmul _ _ _ (1 : K) l).trans (by simp)⟩⟩
      have : Subsingleton (PrimeSpectrum Y_O.functionField) := inferInstance
      have : Subsingleton (Spec (.of (K ⊗[O] L)) : Scheme.{0}) :=
        (PrimeSpectrum.homeomorphOfRingEquiv heq_KL).injective.subsingleton
      have : Subsingleton (pullback (pullback.fst toBase fK)
          (Y_O.fromSpecStalk (genericPoint Y_O)) : Scheme.{0}) :=
        (e1 ≪≫ e2).hom.homeomorph.injective.subsingleton
      have hrng : Set.range (Y_O.fromSpecStalk (genericPoint Y_O)) = {genericPoint Y_O} := by
        ext z; refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun hz ↦ ⟨closedPoint L, by
          rw [Set.mem_singleton_iff.mp hz]; exact Scheme.fromSpecStalk_closedPoint⟩⟩
        rw [← hp, show p = closedPoint L from
          @Subsingleton.elim (PrimeSpectrum Y_O.functionField) inferInstance _ _,
          Scheme.fromSpecStalk_closedPoint]; rfl
      rw [← hrng, ← Scheme.Pullback.range_fst]; exact Set.subsingleton_range _
    let ptL : Spec L := closedPoint L
    have hg_mem : g ptL ∈ pullback.fst toBase fK ⁻¹' {genericPoint Y_O} := by
      change (g ≫ pullback.fst toBase fK) ptL = genericPoint Y_O
      rw [hg_fst]; exact Scheme.fromSpecStalk_closedPoint
    have hmem : y ∈ closure {g ptL} :=
      specializes_iff_mem_closure.mp ((hfib_sub hη_eq hg_mem) ▸ hη_sp)
    exact closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self ptL)) hmem
  have : GeometricallyIrreducible (g ≫ pullback.snd toBase fK) := hg_snd ▸ hgi_L
  have : GeometricallyIrreducible (pullback.snd toBase fK) :=
    GeometricallyIrreducible.of_comp_isDominant g (pullback.snd toBase fK)
  exact GeometricallyIrreducible.geometricallyConnected _

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `yOrbToBaseμ M 𝔫 c₀` is dominant. -/
theorem isDominant_yOrbToBaseμ (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : IsDominant (yOrbToBaseμ M 𝔫 c₀) := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : Algebra (orbitBaseScheme M 𝔫 c₀).functionField (OrbitTwistedField M 𝔫 c₀) :=
    (kZToTwistedField M 𝔫 c₀).toAlgebra
  exact isDominant_normToBase (orbitBaseScheme M 𝔫 c₀) (OrbitTwistedField M 𝔫 c₀)

/-- Canonical `K(Z_{c₀})`-algebra isomorphism `(yOrbμ M 𝔫 c₀).functionField ≃ₐ L^μ`. -/
def yOrbμFunctionFieldEquiv (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
    letI : IsDominant (yOrbToBaseμ M 𝔫 c₀) := isDominant_yOrbToBaseμ M 𝔫 c₀
    letI : Algebra (orbitBaseScheme M 𝔫 c₀).functionField (OrbitTwistedField M 𝔫 c₀) :=
      (kZToTwistedField M 𝔫 c₀).toAlgebra
    letI : Algebra (orbitBaseScheme M 𝔫 c₀).functionField (yOrbμ M 𝔫 c₀).functionField :=
      (dominantFunctionFieldMap (yOrbToBaseμ M 𝔫 c₀)).hom.toAlgebra
    (yOrbμ M 𝔫 c₀).functionField ≃ₐ[(orbitBaseScheme M 𝔫 c₀).functionField]
      OrbitTwistedField M 𝔫 c₀ :=
  letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  letI : Algebra (orbitBaseScheme M 𝔫 c₀).functionField (OrbitTwistedField M 𝔫 c₀) :=
    (kZToTwistedField M 𝔫 c₀).toAlgebra
  haveI : FiniteDimensional (orbitBaseScheme M 𝔫 c₀).functionField (OrbitTwistedField M 𝔫 c₀) :=
    finiteDimensional_orbitTwistedField M 𝔫 c₀
  normFunctionFieldEquiv (orbitBaseScheme M 𝔫 c₀) (OrbitTwistedField M 𝔫 c₀)

theorem geometricallyConnected_yOrbμ_of_constants (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (hConst : OrbitK1ConstantsPropμ M 𝔫 c₀) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    GeometricallyConnected (pullback.snd (yOrbBaseμ M 𝔫 c₀)
      (Spec.map (CommRingCat.ofHom (algebraMap M.OGlob M.KGlob)))) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  have : CharZero M.OGlob := M.charZero_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  have : IsDominant (yOrbToBaseμ M 𝔫 c₀) := isDominant_yOrbToBaseμ M 𝔫 c₀
  let : Algebra (orbitBaseScheme M 𝔫 c₀).functionField (OrbitTwistedField M 𝔫 c₀) :=
    (kZToTwistedField M 𝔫 c₀).toAlgebra
  let : Algebra (orbitBaseScheme M 𝔫 c₀).functionField (yOrbμ M 𝔫 c₀).functionField :=
    (dominantFunctionFieldMap (yOrbToBaseμ M 𝔫 c₀)).hom.toAlgebra
  let eL := yOrbμFunctionFieldEquiv M 𝔫 c₀
  let φK : M.KGlob →+* (yOrbμ M 𝔫 c₀).functionField :=
    (dominantFunctionFieldMap (yOrbToBaseμ M 𝔫 c₀)).hom.comp (orbitBaseConstHom M 𝔫 c₀)
  have hcomm_Z : Spec.map (CommRingCat.ofHom (orbitBaseConstHom M 𝔫 c₀)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap M.OGlob M.KGlob)) =
      (orbitBaseScheme M 𝔫 c₀).fromSpecStalk (genericPoint (orbitBaseScheme M 𝔫 c₀)) ≫
        orbitBaseBase M 𝔫 c₀ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    let Z := orbitBaseScheme M 𝔫 c₀
    have heq_hom : CommRingCat.ofHom ((orbitBaseConstHom M 𝔫 c₀).comp (algebraMap M.OGlob M.KGlob)) =
        (Scheme.ΓSpecIso (.of M.OGlob)).inv ≫ (orbitBaseBase M 𝔫 c₀).appTop ≫
          Z.germToFunctionField ⊤ := by
      apply CommRingCat.hom_ext; ext r
      change orbitBaseConstHom M 𝔫 c₀ (algebraMap M.OGlob M.KGlob r) =
        schemeConstRingHom M (orbitBaseBase M 𝔫 c₀) r
      rw [orbitBaseConstHom, schemeConstFieldHom_algebraMap]
    rw [heq_hom]
    have hpre : Spec.map ((Scheme.ΓSpecIso (.of M.OGlob)).inv ≫
        (Z.fromSpecStalk (genericPoint Z) ≫ orbitBaseBase M 𝔫 c₀).appTop ≫
        (Scheme.ΓSpecIso Z.functionField).hom) =
        Z.fromSpecStalk (genericPoint Z) ≫ orbitBaseBase M 𝔫 c₀ := by
      obtain ⟨f, hf⟩ := Spec.map_surjective (Z.fromSpecStalk (genericPoint Z) ≫ orbitBaseBase M 𝔫 c₀)
      rw [← hf]
      congr 1
      have hnat : (Scheme.ΓSpecIso (.of M.OGlob)).inv ≫ (Spec.map f).appTop =
          f ≫ (Scheme.ΓSpecIso Z.functionField).inv :=
        (Scheme.ΓSpecIso_inv_naturality f).symm
      rw [← Category.assoc, hnat, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hpre]
    congr 1
    rw [Scheme.Hom.comp_appTop, Category.assoc]
    congr 2
    have happ := Scheme.fromSpecStalk_app (X := Z) (U := ⊤) (x := genericPoint Z) trivial
    change Z.germToFunctionField ⊤ =
      ((Z.fromSpecStalk (genericPoint Z)).app ⊤ ≫
        (Spec Z.functionField).presheaf.map (homOfLE le_top).op) ≫
      (Scheme.ΓSpecIso Z.functionField).hom
    rw [happ, Category.assoc, Category.assoc]
    change Z.germToFunctionField ⊤ =
      Z.germToFunctionField ⊤ ≫ (Scheme.ΓSpecIso Z.functionField).inv ≫
        ((Spec Z.functionField).presheaf.map (𝟙 (Opposite.op ⊤)) ≫
          (Spec Z.functionField).presheaf.map (𝟙 (Opposite.op ⊤))) ≫
        (Scheme.ΓSpecIso Z.functionField).hom
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, Iso.inv_hom_id,
      Category.comp_id]
  refine geometricallyConnected_genericFiber_of_algClosedIn (yOrbBaseμ M 𝔫 c₀) φK ?_ ?_
  · rw [show CommRingCat.ofHom φK = CommRingCat.ofHom (orbitBaseConstHom M 𝔫 c₀) ≫
        dominantFunctionFieldMap (yOrbToBaseμ M 𝔫 c₀) from rfl,
      Spec.map_comp, Category.assoc, hcomm_Z, ← Category.assoc,
      specMap_dominantFunctionFieldMap_comp_fromSpecStalk, Category.assoc]; rfl
  · let : Algebra M.KGlob (yOrbμ M 𝔫 c₀).functionField := φK.toAlgebra
    let : Algebra M.KGlob (OrbitTwistedField M 𝔫 c₀) := (kGlobToTwistedField M 𝔫 c₀).toAlgebra
    have heL_K (k : M.KGlob) : eL (algebraMap M.KGlob (yOrbμ M 𝔫 c₀).functionField k) =
        algebraMap M.KGlob (OrbitTwistedField M 𝔫 c₀) k :=
      eL.commutes (orbitBaseConstHom M 𝔫 c₀ k)
    intro x hx
    let eK : (yOrbμ M 𝔫 c₀).functionField →ₐ[M.KGlob] OrbitTwistedField M 𝔫 c₀ :=
      { eL.toRingHom with commutes' := heL_K }
    obtain ⟨k, hk⟩ := hConst (eK x) (hx.map eK)
    exact ⟨k, eL.injective (by rw [heL_K k]; exact hk)⟩

/-- **Integrality of `yOrbUnr U 𝔫 o` from `OrbitK1ConstantsPropμ`**: once `M.KGlob` is algebraically
closed in `L^μ = OrbitTwistedField U.G 𝔫 (orbitBaseClass 𝔫 o)`, the base-changed orbit component
`yOrbUnr U 𝔫 o` over `U.S.OUnr` is integral. -/
theorem isIntegral_yOrbUnr_of_constants (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (hConst : OrbitK1ConstantsPropμ U.G 𝔫 (orbitBaseClass 𝔫 o)) :
    AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  have : CharZero U.G.OGlob := U.G.charZero_OGlob
  have : Flat (yOrbUnrBase U 𝔫 o) := flat_yOrbUnrBase U 𝔫 o
  have : IsNormalScheme (yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o)) :=
    isNormalScheme_yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o)
  have : IsNormalScheme (yOrbUnr U 𝔫 o) := isNormalScheme_yOrbUnr U 𝔫 o
  have : LocallyOfFiniteType (yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)) :=
    locallyOfFiniteType_yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)
  exact isIntegral_pullback_of_geometricallyConnected_genericFiber U.S.toUnr U.S.toUnr_injective
    (yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o))
    (geometricallyConnected_yOrbμ_of_constants U.G 𝔫 (orbitBaseClass 𝔫 o) hConst)

end IntegralityFromConstants

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
