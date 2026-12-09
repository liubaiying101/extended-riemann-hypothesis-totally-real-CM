module

public import Lib.HilbertModularForms.Geometry.Engine.GAGA.Interface
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamond
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.Setup
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.NormBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.ProjectiveQuotientBaseChange
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.BaseChangeProperties
import Lib.HilbertModularForms.Geometry.Engine.GRingMvPolyPadic
import Lib.HilbertModularForms.Geometry.Engine.GRingSurjective
import Lib.HilbertModularForms.Geometry.Engine.NormalizationCompact
import Mathlib.Tactic.HaveI

/-!
# Normalized Level Scheme `Y_norm U c L` Over `Y_tame_unr U c`

Given `U : S7CommonUnramifiedSetup P p m_aux hpm` (in particular `Design2Setup P p 𝔫`), a
component `c : NarrowClassGroup F`, and any finite field extension `L` of
`(Y_tame_unr U c).functionField`:
1. `Y_norm U c L`, `π_norm U c L : Y_norm U c L ⟶ Y_tame_unr U c`, and
   `sY_norm U c L : Y_norm U c L ⟶ Spec (.of U.S.OUnr)`.
2. Unconditional `IsNormalScheme`, `AlgebraicGeometry.IsIntegral`, `IsLocallyNoetherian`,
   `IsFinite (π_norm U c L)`, `IsProper (sY_norm U c L)`, `Flat (sY_norm U c L)`, and
   `IsGRing` on every stalk.
3. Ample line bundle `ℒ_even_norm U c L` (`isAmple_ℒ_even_norm`) and finite projective morphism
   `f_theta_norm U c L : Y_norm U c L ⟶ Proj (MvPolynomial.homogeneousSubmodule (σ_tame U c) U.S.OUnr)`.
4. Open locus `U_norm U c L` (matching `unramifiedCurve U c` via `isoUnramifiedCurve U c`),
   pulled-back Hodge line bundle `ω_norm U c L` (and `ω_norm_aug U c L`), and canonical function
   field identification `functionFieldEquiv_Y_norm U c L`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.GAGA Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme

attribute [local instance] MvPolynomial.gradedAlgebra

section NormalizedModel

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Integrality instance for `Y_tame_unr U c` (a `Prop`, so diamond-free) making
`(Y_tame_unr U c).functionField` and `Field (Y_tame_unr U c).functionField` directly available. -/
instance instIsIntegral_Y_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) :=
  isIntegral_Y_tame_unr U c

/-- Transparent abbreviation for `(Y_tame_unr U c).functionField`. -/
abbrev K_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    CommRingCat.{0} :=
  (Y_tame_unr U c).functionField

/-- Relative normalization `Y_norm U c L` of `Y_tame_unr U c` in a field extension
`L / (Y_tame_unr U c).functionField`. -/
abbrev Y_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] : Scheme.{0} :=
  normScheme (Y_tame_unr U c) L

/-- Canonical normalization morphism `π_norm : Y_norm U c L ⟶ Y_tame_unr U c`. -/
abbrev π_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] :
    Y_norm U c L ⟶ Y_tame_unr U c :=
  normToBase (Y_tame_unr U c) L

/-- Structure morphism `sY_norm : Y_norm U c L ⟶ Spec U.S.OUnr`. -/
def sY_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] :
    Y_norm U c L ⟶ Spec (.of U.S.OUnr) :=
  π_norm U c L ≫ sY_tame_unr U c

theorem isNormalScheme_Y_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] : IsNormalScheme (Y_norm U c L) :=
  isNormalScheme_normScheme (Y_tame_unr U c) L

theorem isIntegral_Y_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] : AlgebraicGeometry.IsIntegral (Y_norm U c L) :=
  isIntegral_normScheme (Y_tame_unr U c) L

theorem isReduced_Y_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] : IsReduced (Y_norm U c L) :=
  isReduced_normScheme (Y_tame_unr U c) L

theorem isDominant_π_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] : IsDominant (π_norm U c L) :=
  isDominant_normToBase (Y_tame_unr U c) L

theorem isIntegralHom_π_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] : IsIntegralHom (π_norm U c L) :=
  isIntegralHom_normToBase (Y_tame_unr U c) L

theorem isFinite_π_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] [FiniteDimensional (K_tame_unr U c) L] :
    IsFinite (π_norm U c L) :=
  have := isUniversallyJapanese_OUnr U
  have := isProper_sY_tame_unr U c
  isFinite_normToBase (Y_tame_unr U c) L (sY_tame_unr U c)

theorem isLocallyNoetherian_Y_norm (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (L : Type) [Field L] [Algebra (K_tame_unr U c) L]
    [FiniteDimensional (K_tame_unr U c) L] : IsLocallyNoetherian (Y_norm U c L) :=
  have := isLocallyNoetherian_Y_tame_unr U c
  have := isFinite_π_norm U c L
  LocallyOfFiniteType.isLocallyNoetherian (π_norm U c L)

theorem isProper_sY_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] [FiniteDimensional (K_tame_unr U c) L] :
    IsProper (sY_norm U c L) :=
  have := isFinite_π_norm U c L
  have := isProper_sY_tame_unr U c
  MorphismProperty.comp_mem @IsProper _ _ inferInstance inferInstance

theorem isDominant_sY_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : IsDominant (sY_tame_unr U c) := by
  have : Flat (sY_tame_unr U c) := flat_sY_tame_unr U c
  obtain ⟨y₀⟩ := (inferInstance : Nonempty (Y_tame_unr U c))
  obtain ⟨z, -, hzf⟩ := Flat.generalizingMap (sY_tame_unr U c)
    (genericPoint_specializes (sY_tame_unr U c y₀))
  exact ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset
    (closure_mono (Set.singleton_subset_iff.mpr ⟨z, hzf⟩))
    (genericPoint_spec (Spec (.of U.S.OUnr))))⟩

theorem isDominant_sY_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] : IsDominant (sY_norm U c L) :=
  have := isDominant_π_norm U c L
  have := isDominant_sY_tame_unr U c
  (IsDominant.comp_iff _ _).mpr inferInstance

theorem flat_sY_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] : Flat (sY_norm U c L) :=
  have := isDominant_sY_norm U c L
  flat_of_isDominant_over_dedekind (sY_norm U c L)

/-- Every stalk of `Y_norm U c L` is a G-ring (ready for `FormalCuspChartData.ofFiniteCover`). -/
theorem isGRing_stalk_Y_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] [FiniteDimensional (K_tame_unr U c) L]
    (x : Y_norm U c L) : IsGRing ((Y_norm U c L).presheaf.stalk x) := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : Algebra ℤ_[p] U.S.OUnr := U.S.algebraPadicInt
  have _ : Module.Finite ℤ_[p] U.S.OUnr := U.S.moduleFinite_padicInt
  have : IsProper (sY_norm U c L) := isProper_sY_norm U c L
  have : LocallyOfFiniteType (sY_norm U c L) := inferInstance
  obtain ⟨W, hW, hxW, _⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : (Y_norm U c L).Opens)) (TopologicalSpace.Opens.mem_top x)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : CommRingCat.of U.S.OUnr ⟶ Γ(Y_norm U c L, W),
      Spec.map ψ = hW.fromSpec ≫ sY_norm U c L := Spec.map_surjective _
  have hψ_ft : ψ.hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := ψ)).mp (by rw [hψ]; infer_instance)
  have : IsGRing Γ(Y_norm U c L, W) := by
    let _ : Algebra U.S.OUnr Γ(Y_norm U c L, W) := ψ.hom.toAlgebra
    have : Algebra.FiniteType U.S.OUnr Γ(Y_norm U c L, W) := RingHom.finiteType_algebraMap.mp hψ_ft
    exact isGRing_of_finiteType_of_mvPolynomial (isGRing_mvPolynomial_of_finite_padicInt p U.S.OUnr)
  let _ := (Y_norm U c L).presheaf.algebra_section_stalk ⟨x, hxW⟩
  have := hW.isLocalization_stalk ⟨x, hxW⟩
  exact IsGRing.of_isLocalization (hW.primeIdealOf ⟨x, hxW⟩).asIdeal.primeCompl

/-- Canonical `(Y_tame_unr U c).functionField`-algebra isomorphism
`(Y_norm U c L).functionField ≃ₐ[K_tame_unr U c] L`. -/
def functionFieldEquiv_Y_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] [FiniteDimensional (K_tame_unr U c) L] :
    letI : Algebra (K_tame_unr U c) (Y_norm U c L).functionField :=
      (dominantFunctionFieldMap (π_norm U c L)).hom.toAlgebra
    (Y_norm U c L).functionField ≃ₐ[K_tame_unr U c] L :=
  normFunctionFieldEquiv (Y_tame_unr U c) L

end NormalizedModel

section AmpleAndProjective

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Ample even-weight theta-null line bundle `ℒ_even_norm := π_norm^* (prY_tame_unr^* L_Y)` on
`Y_norm U c L`. -/
abbrev ℒ_even_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] : InvertibleSheaf (Y_norm U c L) :=
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  (InvertibleSheaf.pullback (π_norm U c L)).obj
    ((InvertibleSheaf.pullback (prY_tame_unr U c)).obj
      (rmMinCompactAugThetaLine (U.G.X c) (U.G.C_aug c)))

theorem isAmple_ℒ_even_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] [FiniteDimensional (K_tame_unr U c) L] :
    (LineBundleClass.mk (ℒ_even_norm U c L)).IsAmple := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsDedekindDomain U.G.OGlob := U.G.isDedekindDomain_OGlob
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  have : IsFinite (π_norm U c L) := isFinite_π_norm U c L
  have hbase : (LineBundleClass.mk ((InvertibleSheaf.pullback (prY_tame_unr U c)).obj
      (rmMinCompactAugThetaLine (U.G.X c) (U.G.C_aug c)))).IsAmple :=
    isAmple_baseChange_rmMinCompactAugThetaLine U.S.toUnr (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)
  exact isAmple_pullback_of_isFinite (π_norm U c L) _ hbase

/-- Coordinate index type for the augmented theta-null projective morphism on component `c`. -/
abbrev σ_tame (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) : Type :=
  RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1) ⊕ Unit

/-- Finite projective morphism `Y_tame_unr U c ⟶ Proj U.S.OUnr[X_{σ_tame U c}]` over
`Spec U.S.OUnr`. -/
def f_theta_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    Y_tame_unr U c ⟶ Proj (homogeneousSubmodule (σ_tame U c) U.S.OUnr) :=
  letI : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let j_glob : U.G.Y c ⟶ New.ProjSpace (σ_tame U c) ⨯ Spec (.of U.G.OGlob) :=
    rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c) ≫ ((U.G.C0_aug c).proj ()).left
  baseChangeProjImmersion (R' := U.S.OUnr) (s_O := U.G.sY c) j_glob ≫
    (projSpaceProdSpecIsoProjMvPoly U.S.OUnr (σ_tame U c)).hom

theorem f_theta_tame_unr_over (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    f_theta_tame_unr U c ≫ Proj.toSpecCoeff (homogeneousSubmodule (σ_tame U c) U.S.OUnr) =
      sY_tame_unr U c := by
  dsimp only [f_theta_tame_unr, baseChangeProjImmersion]
  rw [Category.assoc, projSpaceProdSpecIsoProjMvPoly_hom_toSpecCoeff, Limits.prod.lift_snd]

theorem isFinite_f_theta_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : IsFinite (f_theta_tame_unr U c) := by
  let : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let j_glob : U.G.Y c ⟶ New.ProjSpace (σ_tame U c) ⨯ Spec (.of U.G.OGlob) :=
    rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c) ≫ ((U.G.C0_aug c).proj ()).left
  have : IsFinite (rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c)) :=
    (isFinite_and_isProper_rmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)).1
  have : IsClosedImmersion ((U.G.C0_aug c).proj ()).left :=
    isClosedImmersion_rmAugNullClosure_proj (U.G.C0_aug c)
  have hj_fin : IsFinite j_glob := MorphismProperty.comp_mem @IsFinite _ _ inferInstance inferInstance
  have hj_snd : j_glob ≫ Limits.prod.snd = U.G.sY c :=
    (Category.assoc _ _ _).trans (congrArg (rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c) ≫ ·)
      (Over.w ((U.G.C0_aug c).proj ())))
  let g := gUnr U
  let m : Y_tame_unr U c ⟶
      pullback (Limits.prod.snd : New.ProjSpace (σ_tame U c) ⨯ Spec (.of U.G.OGlob) ⟶ _) g :=
    pullback.map (U.G.sY c) g Limits.prod.snd g j_glob (𝟙 _) (𝟙 _) (by simp [hj_snd]) (by simp)
  have hpb : IsPullback (prY_tame_unr U c) m j_glob (pullback.fst Limits.prod.snd g) :=
    IsPullback.of_bot
      (by
        have hm_snd : m ≫ pullback.snd Limits.prod.snd g = sY_tame_unr U c := by
          dsimp only [m]; rw [pullback.lift_snd, Category.comp_id]
        rw [hm_snd, hj_snd]; exact IsPullback.of_hasPullback (U.G.sY c) g)
      (by dsimp only [m]; rw [pullback.lift_fst])
      (IsPullback.of_hasPullback Limits.prod.snd g)
  have hm_fin : IsFinite m := MorphismProperty.of_isPullback hpb hj_fin
  have hfac : baseChangeProjImmersion (R' := U.S.OUnr) (s_O := U.G.sY c) j_glob =
      m ≫ (projSpaceProdSpecBaseChangeIso U.G.OGlob U.S.OUnr (σ_tame U c)).hom := by
    apply Limits.prod.hom_ext
    · dsimp only [baseChangeProjImmersion, projSpaceProdSpecBaseChangeIso]
      rw [Limits.prod.lift_fst, Category.assoc m, Limits.prod.lift_fst]
      change (prY_tame_unr U c ≫ j_glob) ≫ Limits.prod.fst =
        m ≫ pullback.fst Limits.prod.snd g ≫ Limits.prod.fst
      rw [hpb.w, Category.assoc]
    · dsimp only [baseChangeProjImmersion, m, projSpaceProdSpecBaseChangeIso]
      rw [Limits.prod.lift_snd, Category.assoc, Limits.prod.lift_snd, pullback.lift_snd,
        Category.comp_id]
  change IsFinite (baseChangeProjImmersion (R' := U.S.OUnr) (s_O := U.G.sY c) j_glob ≫ _)
  rw [hfac]; infer_instance

/-- Finite projective morphism `Y_norm U c L ⟶ Proj U.S.OUnr[X_{σ_tame U c}]` over
`Spec U.S.OUnr`, strictly invariant under all deck automorphisms over `Y_tame_unr U c`. -/
def f_theta_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] :
    Y_norm U c L ⟶ Proj (homogeneousSubmodule (σ_tame U c) U.S.OUnr) :=
  π_norm U c L ≫ f_theta_tame_unr U c

theorem f_theta_norm_over (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] :
    f_theta_norm U c L ≫ Proj.toSpecCoeff (homogeneousSubmodule (σ_tame U c) U.S.OUnr) =
      sY_norm U c L := by
  rw [f_theta_norm, Category.assoc, f_theta_tame_unr_over, sY_norm]

theorem isFinite_f_theta_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] [FiniteDimensional (K_tame_unr U c) L] :
    IsFinite (f_theta_norm U c L) := by
  have : IsFinite (π_norm U c L) := isFinite_π_norm U c L
  have : IsFinite (f_theta_tame_unr U c) := isFinite_f_theta_tame_unr U c
  exact MorphismProperty.comp_mem @IsFinite _ _ inferInstance inferInstance

end AmpleAndProjective

section OpenLocusAndHodge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Open abelian locus `U_tame_unr := prY_tame_unr ⁻¹' augMinCompactOpen` inside `Y_tame_unr U c`. -/
abbrev U_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    (Y_tame_unr U c).Opens :=
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  prY_tame_unr U c ⁻¹ᵁ augMinCompactOpen (U.G.X c) (U.G.C_aug c)

/-- Canonical isomorphism `(U_tame_unr U c).toScheme ≅ unramifiedCurve U c` identifying the
open abelian locus of `Y_tame_unr U c` with `RMEtaleDiamond.unramifiedCurve U c`. -/
def isoUnramifiedCurve (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    (U_tame_unr U c).toScheme ≅ unramifiedCurve U c :=
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let V := augMinCompactOpen (U.G.X c) (U.G.C_aug c)
  let sV : V.toScheme ⟶ Spec (.of U.G.OGlob) := V.ι ≫ U.G.sY c
  let toV : (U_tame_unr U c).toScheme ⟶ V.toScheme :=
    (prY_tame_unr U c).resLE V (U_tame_unr U c) le_rfl
  let hom_ : (U_tame_unr U c).toScheme ⟶ pullback sV (unramifiedBaseMap U) :=
    pullback.lift toV ((U_tame_unr U c).ι ≫ sY_tame_unr U c) (by
      change toV ≫ V.ι ≫ U.G.sY c = ((U_tame_unr U c).ι ≫ sY_tame_unr U c) ≫ gUnr U
      rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, Category.assoc,
        pullback.condition])
  let toY : pullback sV (unramifiedBaseMap U) ⟶ Y_tame_unr U c :=
    pullback.lift (pullback.fst sV (unramifiedBaseMap U) ≫ V.ι)
      (pullback.snd sV (unramifiedBaseMap U)) (by rw [Category.assoc]; exact pullback.condition)
  have htoY_rng : Set.range toY ⊆ Set.range (U_tame_unr U c).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change prY_tame_unr U c (toY x) ∈ V
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply]
    exact (pullback.fst sV (unramifiedBaseMap U) x).2
  let inv_ : pullback sV (unramifiedBaseMap U) ⟶ (U_tame_unr U c).toScheme :=
    IsOpenImmersion.lift (U_tame_unr U c).ι toY htoY_rng
  have hinv_ι : inv_ ≫ (U_tame_unr U c).ι = toY := IsOpenImmersion.lift_fac _ _ htoY_rng
  have h1 : hom_ ≫ inv_ = 𝟙 (U_tame_unr U c).toScheme := by
    rw [← cancel_mono (U_tame_unr U c).ι, Category.assoc, hinv_ι, Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
      exact Scheme.Hom.resLE_comp_ι (prY_tame_unr U c) le_rfl
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
  have h2 : inv_ ≫ hom_ = 𝟙 (pullback sV (unramifiedBaseMap U)) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← cancel_mono V.ι, Category.assoc,
        Scheme.Hom.resLE_comp_ι, ← Category.assoc, hinv_ι, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← Category.assoc, hinv_ι,
        pullback.lift_snd]
  ⟨hom_, inv_, h1, h2⟩

/-- Open abelian locus `U_norm := π_norm ⁻¹' U_tame_unr` inside `Y_norm U c L`. -/
abbrev U_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] : (Y_norm U c L).Opens :=
  π_norm U c L ⁻¹ᵁ U_tame_unr U c

/-- Restricted morphism `(U_norm U c L).toScheme ⟶ (U_tame_unr U c).toScheme`. -/
def U_norm_to_tame (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] :
    (U_norm U c L).toScheme ⟶ (U_tame_unr U c).toScheme :=
  (π_norm U c L).resLE (U_tame_unr U c) (U_norm U c L) le_rfl

/-- Canonical morphism `(U_norm U c L).toScheme ⟶ unramifiedCurve U c`. -/
def U_norm_to_unramifiedCurve (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] :
    (U_norm U c L).toScheme ⟶ unramifiedCurve U c :=
  U_norm_to_tame U c L ≫ (isoUnramifiedCurve U c).hom

/-- Canonical morphism `(U_norm U c L).toScheme ⟶ (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).toScheme`. -/
def U_norm_to_augOpen (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    (U_norm U c L).toScheme ⟶ (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).toScheme :=
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  U_norm_to_tame U c L ≫
    (prY_tame_unr U c).resLE (augMinCompactOpen (U.G.X c) (U.G.C_aug c)) (U_tame_unr U c) le_rfl

/-- Hodge line bundle `ω_tame_unr` on `unramifiedCurve U c` (matching `RMEtaleDiamond`). -/
abbrev ω_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    InvertibleSheaf (unramifiedCurve U c) :=
  globalHodgeLine (unramifiedCurve U c) (unramifiedAbelian U c) (Module.finrank ℚ F)

/-- Pulled-back Hodge line bundle `ω_norm` on `(U_norm U c L).toScheme` from `unramifiedCurve U c`. -/
abbrev ω_norm (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] :
    InvertibleSheaf (U_norm U c L).toScheme :=
  (InvertibleSheaf.pullback (U_norm_to_unramifiedCurve U c L)).obj (ω_tame_unr U c)

/-- Pulled-back Hodge line bundle `ω_norm_aug` on `(U_norm U c L).toScheme` from
`augMinCompactHodgeOpen` (for direct compatibility with `CharZeroKeyFormulaPkg`). -/
abbrev ω_norm_aug (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : Type) [Field L] [Algebra (K_tame_unr U c) L] :
    InvertibleSheaf (U_norm U c L).toScheme :=
  letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  (InvertibleSheaf.pullback (U_norm_to_augOpen U c L)).obj
    (augMinCompactHodgeOpen (U.G.X c) (U.G.C_aug c) (U.G.hA3 c))

end OpenLocusAndHodge

end Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
