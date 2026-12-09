module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.TameCuspLocus
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameFunctionFieldIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.DescentHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.FiniteStalkQuot
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.NormUnrBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.StalkDimGoingDown
import Mathlib.Tactic.Convert
import Mathlib.Tactic.HaveI

/-!
# Normalized `C0_aug` and Its Standard Cusp Chart (`C0NormChart`)

1. `tameToC0Norm : M.Y c ⟶ selfNorm (C0_aug c)` (universal property of normalization), finite and
   surjective, with `tameToC0Norm ≫ selfNormTo _ = toLo`.
2. `C0NormUnr U c := normUnr U (C0_aug c).hom` (normal, integral, locally Noetherian, proper) and
   the finite surjection `tameUnrToC0NormUnr : Y_tame_unr U c ⟶ C0NormUnr U c`.
3. `c0NormChart U hg c`: the standard cusp chart of `Y_tame_unr U c` descended to `C0NormUnr U c`
   via `FormalCuspChartData.descendId`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section C0Norm

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

theorem isIntegral_C0aug (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    AlgebraicGeometry.IsIntegral (M.C0_aug c).scheme.left :=
  (rmAugMinCompactData (M.X c) (M.C_aug c)).integral_lo

/-- `M.Y c ⟶ selfNorm X_lo` (`X_lo = C0_aug c`) from the universal property of normalization. -/
def tameToC0NormAux (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    letI := (rmAugMinCompactData (M.X c) (M.C_aug c)).integral_lo
    M.Y c ⟶ selfNorm (rmAugMinCompactData (M.X c) (M.C_aug c)).X_lo.left :=
  letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let D := rmAugMinCompactData (M.X c) (M.C_aug c)
  letI : AlgebraicGeometry.IsIntegral D.X_lo.left := D.integral_lo
  letI := isIntegralHom_selfNormTo D.X_lo.left
  letI : IsLocallyNoetherian D.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D.X_up.hom
  letI : IsDominant D.π.left := isDominant_tame_rmAugProjNull M c
  D.genMap.normalizationDesc (Spec.map D.π.left.functionFieldMap ≫ selfNormGen D.X_lo.left)
    (selfNormTo D.X_lo.left)
    (by
      rw [Category.assoc, selfNormGen_selfNormTo, Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk]
      rfl)

theorem tameToC0NormAux_selfNormTo (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) :
    letI := (rmAugMinCompactData (M.X c) (M.C_aug c)).integral_lo
    tameToC0NormAux M c ≫ selfNormTo (rmAugMinCompactData (M.X c) (M.C_aug c)).X_lo.left =
      rmMinCompactAugToNull (M.X c) (M.C_aug c) := by
  have : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let D := rmAugMinCompactData (M.X c) (M.C_aug c)
  have : AlgebraicGeometry.IsIntegral D.X_lo.left := D.integral_lo
  have := isIntegralHom_selfNormTo D.X_lo.left
  have : IsLocallyNoetherian D.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D.X_up.hom
  unfold tameToC0NormAux
  exact Scheme.Hom.normalizationDesc_comp _ _ _ _

/-- `M.Y c ⟶ selfNorm (C0_aug c)`. -/
def tameToC0Norm (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    letI := isIntegral_C0aug M c
    M.Y c ⟶ selfNorm (M.C0_aug c).scheme.left :=
  tameToC0NormAux M c

theorem tameToC0Norm_selfNormTo (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) :
    letI := isIntegral_C0aug M c
    tameToC0Norm M c ≫ selfNormTo (M.C0_aug c).scheme.left =
      rmMinCompactAugToNull (M.X c) (M.C_aug c) :=
  tameToC0NormAux_selfNormTo M c

theorem surjective_tameToC0Norm (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) : Function.Surjective (tameToC0Norm M c) := by
  have : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let D := rmAugMinCompactData (M.X c) (M.C_aug c)
  have : AlgebraicGeometry.IsIntegral D.X_lo.left := D.integral_lo
  have := isIntegralHom_selfNormTo D.X_lo.left
  have : IsLocallyNoetherian D.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D.X_up.hom
  have : IsDominant D.π.left := isDominant_tame_rmAugProjNull M c
  have := isIntegral_selfNorm D.X_lo.left
  have hfin : IsFinite (tameToC0NormAux M c) := by
    have : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
    have hY : IsFinite (rmMinCompactAugToNull (M.X c) (M.C_aug c)) :=
      (isFinite_and_isProper_rmMinCompactAug (M.X c) (M.C_aug c) (M.hA3 c)).1
    have : IsFinite (tameToC0NormAux M c ≫ selfNormTo D.X_lo.left) := by
      rw [tameToC0NormAux_selfNormTo]; exact hY
    exact IsFinite.of_comp _ (selfNormTo D.X_lo.left)
  have hdom : IsDominant (tameToC0NormAux M c) := by
    have h1 : D.genMap.toNormalization ≫ tameToC0NormAux M c =
        Spec.map D.π.left.functionFieldMap ≫ selfNormGen D.X_lo.left := by
      unfold tameToC0NormAux; exact Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
    have h2 : IsDominant (selfNormGen D.X_lo.left) := by dsimp only [selfNormGen]; infer_instance
    have : IsDominant (D.genMap.toNormalization ≫ tameToC0NormAux M c) := by
      rw [h1]
      exact ⟨h2.denseRange.comp (Function.Surjective.denseRange fun x ↦
        ⟨IsLocalRing.closedPoint _, Subsingleton.elim _ _⟩) (selfNormGen _).continuous⟩
    exact IsDominant.of_comp D.genMap.toNormalization (tameToC0NormAux M c)
  have hcl : IsClosed (Set.range (tameToC0NormAux M c)) :=
    (tameToC0NormAux M c).isClosedMap.isClosed_range
  change Function.Surjective (tameToC0NormAux M c)
  rw [← Set.range_eq_univ, ← hcl.closure_eq]
  exact hdom.denseRange.closure_range

theorem isFinite_tameToC0Norm (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) : IsFinite (tameToC0Norm M c) := by
  have := isIntegral_C0aug M c
  have : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  have : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  have hY : IsFinite (rmMinCompactAugToNull (M.X c) (M.C_aug c)) :=
    (isFinite_and_isProper_rmMinCompactAug (M.X c) (M.C_aug c) (M.hA3 c)).1
  have : IsFinite (tameToC0Norm M c ≫ selfNormTo (M.C0_aug c).scheme.left) := by
    rw [tameToC0Norm_selfNormTo]; exact hY
  have := isIntegralHom_selfNormTo (M.C0_aug c).scheme.left
  exact IsFinite.of_comp _ (selfNormTo (M.C0_aug c).scheme.left)

theorem sY_eq_C0Norm (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    letI := isIntegral_C0aug M c
    M.sY c ≫ 𝟙 _ =
      tameToC0Norm M c ≫ (selfNormTo (M.C0_aug c).scheme.left ≫ (M.C0_aug c).scheme.hom) := by
  have := isIntegral_C0aug M c
  rw [Category.comp_id, ← Category.assoc, tameToC0Norm_selfNormTo]

/-- `O_unr` base change of the normalized `C0_aug c`. -/
abbrev C0NormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    Scheme.{0} :=
  letI := isIntegral_C0aug U.G c
  normUnr U (U.G.C0_aug c).scheme.hom

/-- Structure morphism `C0NormUnr U c ⟶ Spec O_unr`. -/
abbrev C0NormUnrBase (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    C0NormUnr U c ⟶ Spec (.of U.S.OUnr) :=
  letI := isIntegral_C0aug U.G c
  normUnrBase U (U.G.C0_aug c).scheme.hom

/-- Base-changed finite surjection `Y_tame_unr U c ⟶ C0NormUnr U c`. -/
def tameUnrToC0NormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    Y_tame_unr U c ⟶ C0NormUnr U c :=
  pullback.map _ _ _ _ (tameToC0Norm U.G c) (𝟙 _) (𝟙 _) (sY_eq_C0Norm U.G c)
    (by rw [Category.comp_id, Category.id_comp])

theorem tameUnrToC0NormUnr_base (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    tameUnrToC0NormUnr U c ≫ C0NormUnrBase U c = sY_tame_unr U c := by
  dsimp only [tameUnrToC0NormUnr, C0NormUnrBase, normUnrBase]
  rw [pullback.lift_snd, Category.comp_id]

theorem isPullback_tameUnrToC0NormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    letI := isIntegral_C0aug U.G c
    IsPullback (pullback.fst (U.G.sY c) (gUnr U)) (tameUnrToC0NormUnr U c) (tameToC0Norm U.G c)
      (normUnrToNorm U (U.G.C0_aug c).scheme.hom) := by
  have := isIntegral_C0aug U.G c
  let g₁ := selfNormTo (U.G.C0_aug c).scheme.left ≫ (U.G.C0_aug c).scheme.hom
  have hbig : IsPullback (sY_tame_unr U c) (pullback.fst (U.G.sY c) (gUnr U)) (gUnr U)
      (tameToC0Norm U.G c ≫ g₁) := by
    have h := (IsPullback.of_hasPullback (U.G.sY c) (gUnr U)).flip
    convert h using 1
    rw [← Category.assoc, tameToC0Norm_selfNormTo]
  have hright : IsPullback (normUnrBase U (U.G.C0_aug c).scheme.hom)
      (normUnrToNorm U (U.G.C0_aug c).scheme.hom) (gUnr U) g₁ :=
    (IsPullback.of_hasPullback g₁ (gUnr U)).flip
  have hcomm : tameUnrToC0NormUnr U c ≫ normUnrToNorm U (U.G.C0_aug c).scheme.hom =
      pullback.fst (U.G.sY c) (gUnr U) ≫ tameToC0Norm U.G c := by
    dsimp only [tameUnrToC0NormUnr, normUnrToNorm]; rw [pullback.lift_fst]
  exact (IsPullback.of_right ((tameUnrToC0NormUnr_base U c) ▸ hbig) hcomm hright).flip

theorem isFinite_tameUnrToC0NormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : IsFinite (tameUnrToC0NormUnr U c) := by
  have := isIntegral_C0aug U.G c
  have := isFinite_tameToC0Norm U.G c
  exact MorphismProperty.of_isPullback (isPullback_tameUnrToC0NormUnr U c) inferInstance

theorem surjective_tameUnrToC0NormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : Function.Surjective (tameUnrToC0NormUnr U c) := by
  have := isIntegral_C0aug U.G c
  have : Surjective (tameToC0Norm U.G c) := ⟨surjective_tameToC0Norm U.G c⟩
  exact (MorphismProperty.of_isPullback (P := @Surjective)
    (isPullback_tameUnrToC0NormUnr U c) inferInstance).surj

theorem isIntegral_C0NormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : AlgebraicGeometry.IsIntegral (C0NormUnr U c) := by
  have := isIntegral_C0aug U.G c
  have := isIntegral_Y_tame_unr U c
  have : IsProper (U.G.C0_aug c).scheme.hom := isProper_rmAugNullClosure _
  have : IsNormalScheme (C0NormUnr U c) := isNormalScheme_normUnr U (U.G.C0_aug c).scheme.hom
  have hirr : IrreducibleSpace (C0NormUnr U c) := by
    have h_univ : IsIrreducible (Set.univ : Set (C0NormUnr U c)) := by
      have him := (IrreducibleSpace.isIrreducible_univ (Y_tame_unr U c)).image
        (tameUnrToC0NormUnr U c) (tameUnrToC0NormUnr U c).continuous.continuousOn
      rwa [Set.image_univ, Set.range_eq_univ.mpr (surjective_tameUnrToC0NormUnr U c)] at him
    exact @IrreducibleSpace.mk _ _ ⟨h_univ.isPreirreducible⟩ ⟨h_univ.nonempty.some⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem isLocallyNoetherian_C0NormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : IsLocallyNoetherian (C0NormUnr U c) := by
  have := isIntegral_C0aug U.G c
  have : IsProper (U.G.C0_aug c).scheme.hom := isProper_rmAugNullClosure _
  exact isLocallyNoetherian_normUnr U (U.G.C0_aug c).scheme.hom

/-- Affine chart around the image of the tame cusp in `C0NormUnr`. -/
theorem exists_affine_C0NormUnr_cusp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    ∃ W : (C0NormUnr U c).Opens, IsAffineOpen W ∧
      tameUnrToC0NormUnr U c (standardCuspChart_Y_tame_unr_cusp U hg c).c ∈ W := by
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : (C0NormUnr U c).Opens))
    (TopologicalSpace.Opens.mem_top _)
  exact ⟨W, hW, hxW⟩

/-- **Standard cusp chart on `C0NormUnr U c`**, descended from `Y_tame_unr U c`. -/
def c0NormChart (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    FormalCuspChartData (F := F) U.S.OUnr (C0NormUnrBase U c) :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  letI := isIntegral_C0aug U.G c
  letI : IsProper (U.G.C0_aug c).scheme.hom := isProper_rmAugNullClosure _
  letI := isIntegral_C0NormUnr U c
  letI := isIntegral_Y_tame_unr U c
  letI := isLocallyNoetherian_C0NormUnr U c
  letI := isLocallyNoetherian_Y_tame_unr U c
  letI : IsNormalScheme (C0NormUnr U c) := isNormalScheme_normUnr U (U.G.C0_aug c).scheme.hom
  letI := isFinite_tameUnrToC0NormUnr U c
  letI : IsDominant (tameUnrToC0NormUnr U c) :=
    ⟨(surjective_tameUnrToC0NormUnr U c).denseRange⟩
  let D := standardCuspChart_Y_tame_unr_cusp U hg c
  let π := tameUnrToC0NormUnr U c
  let hW := exists_affine_C0NormUnr_cusp U hg c
  have hπ_over : π ≫ C0NormUnrBase U c = sY_tame_unr U c := tameUnrToC0NormUnr_base U c
  FormalCuspChartData.descendId D inferInstance (isGRing_stalk_normUnr U _) π hπ_over
    hW.choose hW.choose_spec.1 hW.choose_spec.2
    (moduleFinite_stalk_quotient_of_isFinite π D.c hW.choose_spec.1 hW.choose_spec.2
      (isMaximal_primeIdealOf_image_cusp D π hπ_over hW.choose_spec.1 hW.choose_spec.2))
    ((ringKrullDim_stalk_le_of_isFinite_of_isDominant π D.c).trans
      (ringKrullDim_stalk_le_standardCuspChart_Y_tame_unr_cusp U hg c))

theorem c0NormChart_c (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    (c0NormChart U hg c).c = tameUnrToC0NormUnr U c (standardCuspChart_Y_tame_unr_cusp U hg c).c :=
  rfl

end C0Norm

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
