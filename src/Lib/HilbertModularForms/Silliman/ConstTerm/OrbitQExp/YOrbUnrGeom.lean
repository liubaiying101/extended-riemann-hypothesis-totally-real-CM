module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.OrbitIntegral
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TameOrbitMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameGlobQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.Main
import Mathlib.Tactic.HaveI

/-!
# Geometry & Dominance of `yOrbUnr U 𝔫 o` and `yOrbμToMinCompact` (`YOrbUnrGeom`)

Unconditional (all primes `p` including `p = 2`) geometric properties of `yOrbUnr U 𝔫 o` and
`yOrbμ M 𝔫 c₀`:
1. `isIntegral_yOrbUnr`, `isDominant_yOrbUnrToGlobal`.
2. `toNormalization_comp_yOrbμToMinCompact`, `isDominant_yOrbμToMinCompact`,
   `surjective_yOrbμToMinCompact`, `surjective_yOrbUnrToTame`, `nonempty_preimage_yOrbUnrToTame`.
3. `yOrbμFunctionFieldEquiv_comp_toMinCompact`: identifies `yOrbμFunctionFieldEquiv` on
   `yOrbμToMinCompact` with `kAugToTwistedField ∘ ψ_Y_to_C_aug`.
4. `yOrbAffineChart` & `yOrbUnrChart_isAffine_and_mem`: chosen affine neighborhood of the generic
   point on `yOrbμ` and its pullback to `yOrbUnr`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section YOrbUnrGeom

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Unconditional integrality of `yOrbUnr U 𝔫 o` (via `orbitK1ConstantsPropμ`). -/
theorem isIntegral_yOrbUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) :=
  isIntegral_yOrbUnr_of_constants U 𝔫 o (orbitK1ConstantsPropμ U.G 𝔫 (orbitBaseClass 𝔫 o))

/-- `yOrbUnrToGlobal U 𝔫 o : yOrbUnr U 𝔫 o ⟶ yOrbμ U.G 𝔫 c₀` is dominant (flat + integral). -/
theorem isDominant_yOrbUnrToGlobal (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) : IsDominant (yOrbUnrToGlobal U 𝔫 o) := by
  let c₀ := orbitBaseClass 𝔫 o
  let : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  let : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 c₀) := isIntegral_yOrbμ U.G 𝔫 c₀
  have : Flat (yOrbUnrToGlobal U 𝔫 o) := flat_yOrbUnrToGlobal U 𝔫 o
  obtain ⟨y₀⟩ := (inferInstance : Nonempty (yOrbUnr U 𝔫 o))
  obtain ⟨z, -, hzf⟩ := Flat.generalizingMap (yOrbUnrToGlobal U 𝔫 o)
    (genericPoint_specializes (yOrbUnrToGlobal U 𝔫 o y₀))
  have hgen : yOrbUnrToGlobal U 𝔫 o (genericPoint (yOrbUnr U 𝔫 o)) = genericPoint (yOrbμ U.G 𝔫 c₀) := by
    have hsp : yOrbUnrToGlobal U 𝔫 o (genericPoint (yOrbUnr U 𝔫 o)) ⤳ genericPoint (yOrbμ U.G 𝔫 c₀) :=
      hzf ▸ (genericPoint_specializes z).map (yOrbUnrToGlobal U 𝔫 o).continuous
    refine ((genericPoint_spec (yOrbμ U.G 𝔫 c₀)).eq ?_).symm
    rw [isGenericPoint_def]
    have hsub : closure {genericPoint (yOrbμ U.G 𝔫 c₀)} ⊆
        closure {yOrbUnrToGlobal U 𝔫 o (genericPoint (yOrbUnr U 𝔫 o))} :=
      closure_minimal (Set.singleton_subset_iff.mpr (hsp.mem_closed isClosed_closure (subset_closure rfl)))
        isClosed_closure
    rw [(genericPoint_spec (yOrbμ U.G 𝔫 c₀)), Set.univ_subset_iff] at hsub
    exact hsub
  refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset
    (closure_mono (Set.singleton_subset_iff.mpr ⟨genericPoint (yOrbUnr U 𝔫 o), hgen⟩))
    (genericPoint_spec (yOrbμ U.G 𝔫 c₀)))⟩

theorem toNormalization_comp_yOrbμToMinCompact (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    letI : IsAffineHom (yOrbSrcμ M 𝔫 c₀) := isAffineHom_yOrbSrcμ M 𝔫 c₀
    (yOrbSrcμ M 𝔫 c₀).toNormalization ≫ yOrbμToMinCompact M 𝔫 c₀ j =
      yOrbμSpecToMinCompact M 𝔫 c₀ j := by
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  let c_q := orbitClass 𝔫 c₀ j.2
  let p_j := ((orbitBaseClosure M 𝔫 c₀).proj j).left
  let ν := rmMinCompactAugToNull (M.X c_q) (M.C_aug c_q)
  have : IsFinite ν := (isFinite_and_isProper_rmMinCompactAug (M.X c_q) (M.C_aug c_q) (M.hA3 c_q)).1
  have : IsIntegralHom (pullback.fst p_j ν) := inferInstance
  have : IsAffineHom (yOrbSrcμ M 𝔫 c₀) := isAffineHom_yOrbSrcμ M 𝔫 c₀
  change (yOrbSrcμ M 𝔫 c₀).toNormalization ≫
      ((yOrbSrcμ M 𝔫 c₀).normalizationDesc _ (pullback.fst p_j ν) _ ≫ pullback.snd p_j ν) = _
  rw [← Category.assoc, Scheme.Hom.toNormalization_normalizationDesc, pullback.lift_snd]

theorem isDominant_yOrbμToMinCompact (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    IsDominant (yOrbμToMinCompact M 𝔫 c₀ j) := by
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let c_q := orbitClass 𝔫 c₀ j.2
  let : AlgebraicGeometry.IsIntegral (M.C_aug c_q).scheme.left :=
    (rmAugMinCompactData (M.X c_q) (M.C_aug c_q)).integral_up
  let : AlgebraicGeometry.IsIntegral (M.Y c_q) := isIntegral_Y_glob M c_q
  have : IsProper (M.C_aug c_q).scheme.hom := (rmAugMinCompactData (M.X c_q) (M.C_aug c_q)).proper_up
  let : IsLocallyNoetherian (M.C_aug c_q).scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian (M.C_aug c_q).scheme.hom
  have : IsAffineHom (yOrbSrcμ M 𝔫 c₀) := isAffineHom_yOrbSrcμ M 𝔫 c₀
  have hspec_dom : IsDominant (yOrbμSpecToMinCompact M 𝔫 c₀ j) := by
    have h1 : IsDominant (Spec.map (CommRingCat.ofHom (kAugToTwistedField M 𝔫 c₀ j))) :=
      ⟨(show Function.Surjective (Spec.map (CommRingCat.ofHom (kAugToTwistedField M 𝔫 c₀ j))) from
        fun _ ↦ ⟨closedPoint _, @Subsingleton.elim (PrimeSpectrum _) inferInstance _ _⟩).denseRange⟩
    have h2 : IsDominant (rmAugGenToMinCompact M c_q) := by
      rw [rmAugGenToMinCompact, ← ψ_Y_to_C_aug_spec M c_q]
      refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset (closure_mono
        (Set.singleton_subset_iff.mpr ⟨closedPoint _, ?_⟩)) (genericPoint_spec (M.Y c_q)))⟩
      change (M.Y c_q).fromSpecStalk (genericPoint (M.Y c_q))
        (Spec.map (ψ_Y_to_C_aug M c_q) (closedPoint _)) = genericPoint (M.Y c_q)
      rw [show Spec.map (ψ_Y_to_C_aug M c_q) (closedPoint _) = closedPoint (M.Y c_q).functionField from
        @Subsingleton.elim (PrimeSpectrum _) inferInstance _ _, Scheme.fromSpecStalk_closedPoint]
    dsimp only [yOrbμSpecToMinCompact]
    exact ⟨h2.denseRange.comp h1.denseRange (rmAugGenToMinCompact M c_q).continuous⟩
  have hcomp_dom : IsDominant ((yOrbSrcμ M 𝔫 c₀).toNormalization ≫ yOrbμToMinCompact M 𝔫 c₀ j) := by
    rwa [toNormalization_comp_yOrbμToMinCompact]
  exact ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset
    (closure_mono (Set.range_comp_subset_range _ _)) hcomp_dom.denseRange.closure_range)⟩

theorem surjective_yOrbμToMinCompact (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    Surjective (yOrbμToMinCompact M 𝔫 c₀ j) := by
  have : IsDominant (yOrbμToMinCompact M 𝔫 c₀ j) := isDominant_yOrbμToMinCompact M 𝔫 c₀ j
  have : IsProper (yOrbμToMinCompact M 𝔫 c₀ j) := isProper_yOrbμToMinCompact M 𝔫 c₀ j
  exact surjective_of_isDominant_of_isClosed_range _
    (Scheme.Hom.isClosedMap (yOrbμToMinCompact M 𝔫 c₀ j)).isClosed_range

theorem surjective_yOrbUnrToTame (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    Surjective (yOrbUnrToTame U 𝔫 o j) :=
  MorphismProperty.of_isPullback (P := @Surjective) (isPullback_yOrbUnrToTame U 𝔫 o j)
    (surjective_yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)

/-- Unconditional nonemptiness of `yOrbUnrToTame ⁻¹ᵁ W` for any nonempty open `W ⊆ Y_tame_unr`. -/
theorem nonempty_preimage_yOrbUnrToTame (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    {W : (Y_tame_unr U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).Opens} (hW : Nonempty W) :
    Nonempty (yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ W) := by
  obtain ⟨⟨y, hy⟩⟩ := hW
  obtain ⟨x, hx⟩ := (surjective_yOrbUnrToTame U 𝔫 o j).surj y
  exact ⟨⟨x, show yOrbUnrToTame U 𝔫 o j x ∈ W from hx.symm ▸ hy⟩⟩

/-- Identifies `yOrbμFunctionFieldEquiv` on `yOrbμToMinCompact` with `kAugToTwistedField ∘ ψ_Y_to_C_aug`. -/
theorem yOrbμFunctionFieldEquiv_comp_toMinCompact (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    let c_q := orbitClass 𝔫 c₀ j.2
    letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
    letI : AlgebraicGeometry.IsIntegral (M.Y c_q) := isIntegral_Y_glob M c_q
    letI : AlgebraicGeometry.IsIntegral (M.C_aug c_q).scheme.left := isIntegral_C_aug_glob M c_q
    letI : IsDominant (yOrbToBaseμ M 𝔫 c₀) := isDominant_yOrbToBaseμ M 𝔫 c₀
    letI : IsDominant (yOrbμToMinCompact M 𝔫 c₀ j) := isDominant_yOrbμToMinCompact M 𝔫 c₀ j
    ∀ y : (M.Y c_q).functionField,
      yOrbμFunctionFieldEquiv M 𝔫 c₀ ((dominantFunctionFieldMap (yOrbμToMinCompact M 𝔫 c₀ j)).hom y) =
        kAugToTwistedField M 𝔫 c₀ j ((ψ_Y_to_C_aug M c_q).hom y) := by
  intro c_q
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (M.Y c_q) := isIntegral_Y_glob M c_q
  let : AlgebraicGeometry.IsIntegral (M.C_aug c_q).scheme.left := isIntegral_C_aug_glob M c_q
  have _ : IsDominant (yOrbToBaseμ M 𝔫 c₀) := isDominant_yOrbToBaseμ M 𝔫 c₀
  have _ : IsDominant (yOrbμToMinCompact M 𝔫 c₀ j) := isDominant_yOrbμToMinCompact M 𝔫 c₀ j
  let _ : Algebra (orbitBaseScheme M 𝔫 c₀).functionField (OrbitTwistedField M 𝔫 c₀) :=
    (kZToTwistedField M 𝔫 c₀).toAlgebra
  have _ : IsAffineHom (yOrbSrcμ M 𝔫 c₀) := isAffineHom_yOrbSrcμ M 𝔫 c₀
  let g₁ : (M.Y c_q).functionField ⟶ (yOrbμ M 𝔫 c₀).functionField :=
    dominantFunctionFieldMap (yOrbμToMinCompact M 𝔫 c₀ j)
  let hN : (yOrbμ M 𝔫 c₀).functionField ⟶ CommRingCat.of (OrbitTwistedField M 𝔫 c₀) :=
    normFunctionFieldHom (orbitBaseScheme M 𝔫 c₀) (OrbitTwistedField M 𝔫 c₀)
  let f₁ : (M.Y c_q).functionField ⟶ CommRingCat.of (OrbitTwistedField M 𝔫 c₀) := g₁ ≫ hN
  let f₂ : (M.Y c_q).functionField ⟶ CommRingCat.of (OrbitTwistedField M 𝔫 c₀) :=
    ψ_Y_to_C_aug M c_q ≫ CommRingCat.ofHom (kAugToTwistedField M 𝔫 c₀ j)
  have hsp : Spec.map f₁ ≫ (M.Y c_q).fromSpecStalk (genericPoint (M.Y c_q)) =
      Spec.map f₂ ≫ (M.Y c_q).fromSpecStalk (genericPoint (M.Y c_q)) := by
    calc Spec.map f₁ ≫ (M.Y c_q).fromSpecStalk (genericPoint (M.Y c_q))
        = Spec.map hN ≫ Spec.map g₁ ≫ (M.Y c_q).fromSpecStalk (genericPoint (M.Y c_q)) := by
          dsimp only [f₁]; rw [Spec.map_comp, Category.assoc]
      _ = (Spec.map hN ≫ (yOrbμ M 𝔫 c₀).fromSpecStalk (genericPoint (yOrbμ M 𝔫 c₀))) ≫
            yOrbμToMinCompact M 𝔫 c₀ j := by
          rw [show Spec.map g₁ ≫ (M.Y c_q).fromSpecStalk (genericPoint (M.Y c_q)) =
              (yOrbμ M 𝔫 c₀).fromSpecStalk (genericPoint (yOrbμ M 𝔫 c₀)) ≫ yOrbμToMinCompact M 𝔫 c₀ j from
            specMap_dominantFunctionFieldMap_comp_fromSpecStalk (yOrbμToMinCompact M 𝔫 c₀ j),
            Category.assoc]
      _ = (yOrbSrcμ M 𝔫 c₀).toNormalization ≫ yOrbμToMinCompact M 𝔫 c₀ j :=
          congrArg (· ≫ yOrbμToMinCompact M 𝔫 c₀ j)
            (specMap_normFunctionFieldHom_comp_fromSpecStalk (orbitBaseScheme M 𝔫 c₀) (OrbitTwistedField M 𝔫 c₀))
      _ = yOrbμSpecToMinCompact M 𝔫 c₀ j := toNormalization_comp_yOrbμToMinCompact M 𝔫 c₀ j
      _ = Spec.map (CommRingCat.ofHom (kAugToTwistedField M 𝔫 c₀ j)) ≫
            Spec.map (ψ_Y_to_C_aug M c_q) ≫ (M.Y c_q).fromSpecStalk (genericPoint (M.Y c_q)) := by
          dsimp only [yOrbμSpecToMinCompact, rmAugGenToMinCompact]; rw [← ψ_Y_to_C_aug_spec]
      _ = Spec.map f₂ ≫ (M.Y c_q).fromSpecStalk (genericPoint (M.Y c_q)) := by
          rw [← Category.assoc, ← Spec.map_comp]
  obtain ⟨W, hW, hηW, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : (M.Y c_q).Opens))
    (Set.mem_univ (genericPoint (M.Y c_q)))
  let : Nonempty W := ⟨⟨genericPoint (M.Y c_q), hηW⟩⟩
  let : Algebra Γ(M.Y c_q, W) (M.Y c_q).functionField := ((M.Y c_q).germToFunctionField W).hom.toAlgebra
  have : IsFractionRing Γ(M.Y c_q, W) (M.Y c_q).functionField :=
    functionField_isFractionRing_of_isAffineOpen (M.Y c_q) W hW
  have hpre_st : (M.Y c_q).fromSpecStalk (genericPoint (M.Y c_q)) ⁻¹ᵁ W = ⊤ :=
    Scheme.fromSpecStalk_preimage_eq_top hηW
  have hf_eq : f₁.hom = f₂.hom := by
    refine IsFractionRing.ringHom_ext (A := Γ(M.Y c_q, W)) (K := (M.Y c_q).functionField) fun s ↦ ?_
    have hcomp_app (f : (M.Y c_q).functionField ⟶ CommRingCat.of (OrbitTwistedField M 𝔫 c₀)) :
        (Spec.map f ≫ (M.Y c_q).fromSpecStalk (genericPoint (M.Y c_q))).appLE W ⊤
          (by rw [Scheme.Hom.comp_preimage, hpre_st, Scheme.Hom.preimage_top]) ≫
          (Scheme.ΓSpecIso (.of (OrbitTwistedField M 𝔫 c₀))).hom =
        (M.Y c_q).germToFunctionField W ≫ f := by
      rw [← Scheme.Hom.appLE_comp_appLE (Spec.map f) _ W ⊤ ⊤ hpre_st.ge le_top, Category.assoc]
      have h1 : ((M.Y c_q).fromSpecStalk (genericPoint (M.Y c_q))).appLE W ⊤ hpre_st.ge =
          (M.Y c_q).germToFunctionField W ≫ (Scheme.ΓSpecIso (M.Y c_q).functionField).inv := by
        change _ ≫ (Spec _).presheaf.map _ = _
        rw [Scheme.fromSpecStalk_app hηW, Category.assoc, Category.assoc, ← Functor.map_comp, ← op_comp]; rfl
      have h2 : (Spec.map f).appLE ⊤ ⊤ le_top ≫ (Scheme.ΓSpecIso (.of (OrbitTwistedField M 𝔫 c₀))).hom =
          (Scheme.ΓSpecIso (M.Y c_q).functionField).hom ≫ f := by
        simp only [Scheme.Hom.appLE]; exact (Category.id_comp _).trans (Scheme.ΓSpecIso_naturality f)
      rw [h2, h1, Category.assoc, ← Category.assoc (Scheme.ΓSpecIso _).inv, Iso.inv_hom_id, Category.id_comp]
    have hmor : (M.Y c_q).germToFunctionField W ≫ f₁ = (M.Y c_q).germToFunctionField W ≫ f₂ := by
      rw [← hcomp_app f₁, ← hcomp_app f₂]; congr 2
    exact ConcreteCategory.congr_hom hmor s
  intro y
  exact RingHom.congr_fun hf_eq y

/-- Chosen affine open neighborhood of the generic point on `yOrbμ`. -/
def yOrbAffineChart (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) :
    letI := isIntegral_yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o)
    { W : (yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o)).Opens //
        IsAffineOpen W ∧ genericPoint (yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o)) ∈ W } :=
  letI := isIntegral_yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o)
  let h := exists_isAffineOpen_mem_and_subset (U := (⊤ : (yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o)).Opens))
    (Set.mem_univ (genericPoint (yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o))))
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩

lemma yOrbUnrChart_isAffine_and_mem (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) :
    letI := isIntegral_yOrbUnr U 𝔫 o
    letI := isIntegral_yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o)
    let W := (yOrbAffineChart U 𝔫 o).1
    IsAffineOpen (yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W) ∧
      genericPoint (yOrbUnr U 𝔫 o) ∈ yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W := by
  let : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  let : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o)) := isIntegral_yOrbμ U.G 𝔫 _
  have : IsDominant (yOrbUnrToGlobal U 𝔫 o) := isDominant_yOrbUnrToGlobal U 𝔫 o
  have : IsAffineHom (yOrbUnrToGlobal U 𝔫 o) := by
    let : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
    exact isAffineHom_bcFst (yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)) (R' := U.S.OUnr)
  refine ⟨(yOrbAffineChart U 𝔫 o).2.1.preimage (yOrbUnrToGlobal U 𝔫 o), ?_⟩
  change yOrbUnrToGlobal U 𝔫 o (genericPoint (yOrbUnr U 𝔫 o)) ∈ (yOrbAffineChart U 𝔫 o).1
  rw [genericPoint_map_of_isDominant (yOrbUnrToGlobal U 𝔫 o)]
  exact (yOrbAffineChart U 𝔫 o).2.2

end YOrbUnrGeom

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
