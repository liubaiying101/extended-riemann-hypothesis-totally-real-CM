module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.BaseChangeCuspPoint
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.DVRDimRing
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.FormalRingQ0LatKrullDim
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelHint
public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatIso
public import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactCuspChartProps
public import Lib.HilbertModularForms.Geometry.Engine.RMSmoothness
import Lib.General.Geometry.DenseComplexPoints
import Lib.HilbertModularForms.Geometry.Engine.AnalyticallyNormalOfGRing
import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactKrullAux
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNullFiniteCriterion
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Krull-Dimension Injectivity (`hinj`) of `formalRingQ0LatAdicLiftHom d.ψ` (`M2b`)
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField
open Order Over TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence Topology New New.Variety.ThetaNull
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open scoped nonZeroDivisors NumberField Classical TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section UpperBound

private lemma eq_genericPoint_of_closure {X : Type*} [TopologicalSpace X] [T0Space X] [IrreducibleSpace X] [QuasiSober X]
    {x : X} (hx : closure {x} = Set.univ) : x = genericPoint X :=
  ((specializes_iff_mem_closure.mpr (hx ▸ Set.mem_univ _)).antisymm (genericPoint_specializes x)).eq

private lemma genericPoint_mem_of_nonempty_open {X : Type*} [TopologicalSpace X] [IrreducibleSpace X] [QuasiSober X]
    {U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty) : genericPoint X ∈ U := by
  by_contra hnot; obtain ⟨y, hy⟩ := hUne
  exact (genericPoint_closure (α := X) ▸ hUo.isClosed_compl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hnot)) (Set.mem_univ y) hy

private lemma specMap_genericPoint {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] (f : A →+* B) (hf : Function.Injective f) :
    Spec.map (CommRingCat.ofHom f) (genericPoint (Spec (.of B))) = genericPoint (Spec (.of A)) := by
  rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine]
  exact PrimeSpectrum.ext (by change Ideal.comap f ⊥ = ⊥; rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot f).mp hf])

private lemma dominant_genericPoint {O : Type} [CommRing O] [IsDomain O] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (toO : X ⟶ Spec (.of O)) [IsDominant toO] : toO (genericPoint X) = genericPoint (Spec (.of O)) :=
  eq_genericPoint_of_closure (Set.eq_univ_iff_forall.mpr fun y ↦ closure_closure (s := {toO (genericPoint X)}) ▸
    closure_mono (Set.range_subset_iff.mpr fun x ↦ (genericPoint_specializes x).map toO.continuous |>.mem_closed isClosed_closure (subset_closure rfl))
      ((IsDominant.denseRange (f := toO)).closure_range.symm ▸ Set.mem_univ y))

private lemma irreducibleSpace_pullback_specFraction {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (toO : X ⟶ Spec (.of O))
    (hdom : toO (genericPoint X) = genericPoint (Spec (.of O))) :
    IrreducibleSpace (pullback toO (Spec.map (CommRingCat.ofHom (algebraMap O K))) : Scheme.{0}) := by
  let ιK := Spec.map (CommRingCat.ofHom (algebraMap O K)); have : IsPreimmersion ιK := IsPreimmersion.of_isLocalization (nonZeroDivisors O)
  obtain ⟨ξ₀, hξ₀⟩ : genericPoint X ∈ Set.range (pullback.fst toO ιK) := by
    rw [Scheme.Pullback.range_fst]; exact ⟨genericPoint _, (hdom.trans (specMap_genericPoint _ (IsFractionRing.injective O K)).symm).symm⟩
  refine { isPreirreducible_univ := ?_, toNonempty := ⟨ξ₀⟩ }
  rw [show (Set.univ : Set _) = closure {ξ₀} from (Set.eq_univ_iff_forall.mpr fun z ↦ by
    rw [← specializes_iff_mem_closure, ← (pullback.fst toO ιK).isEmbedding.isInducing.specializes_iff, hξ₀]; exact genericPoint_specializes _).symm]
  exact isPreirreducible_singleton.closure

private lemma isReduced_of_ringHom_inj {R S : Type} [CommRing R] [CommRing S] [IsReduced S]
    (f : R →+* S) (hf : Function.Injective f) : IsReduced R :=
  ⟨fun y ⟨k, hk⟩ ↦ hf ((IsReduced.eq_zero (f y) ⟨k, by rw [← map_pow, hk, map_zero]⟩).trans (map_zero f).symm)⟩

private lemma isReduced_stalk_of_iso_spec {X : Scheme.{0}} {R : Type} [CommRing R] [IsDomain R]
    (e : X ≅ Spec (.of R)) (x : X) : IsReduced (X.presheaf.stalk x) :=
  let _ : AlgebraicGeometry.IsIntegral (Spec (.of R)) := inferInstance
  isReduced_of_ringHom_inj (inv (e.hom.stalkMap x)).hom (ConcreteCategory.bijective_of_isIso (inv (e.hom.stalkMap x))).1

private lemma topologicalKrullDim_pullback_eq_of_isPullback {O O' K K' : Type} [CommRing O] [IsDomain O] [CommRing O'] [IsDomain O']
    [Field K] [Algebra O K] [IsFractionRing O K] [Field K'] [Algebra O' K'] [IsFractionRing O' K'] {X Y : Scheme.{0}}
    {p : X ⟶ Y} {toY : Y ⟶ Spec (.of O)} {toX : X ⟶ Spec (.of O')} (f : O →+* O') (hf : Function.Injective f)
    (hpb : IsPullback p toX toY (Spec.map (CommRingCat.ofHom f))) [LocallyOfFiniteType toY] :
    topologicalKrullDim (pullback toX (Spec.map (CommRingCat.ofHom (algebraMap O' K'))) : Scheme.{0}) =
      topologicalKrullDim (pullback toY (Spec.map (CommRingCat.ofHom (algebraMap O K))) : Scheme.{0}) := by
  let fK := Spec.map (CommRingCat.ofHom (algebraMap O K)); let fK' := Spec.map (CommRingCat.ofHom (algebraMap O' K'))
  let φK : K →+* K' := IsFractionRing.lift (g := (algebraMap O' K').comp f) ((IsFractionRing.injective O' K').comp hf)
  let _ : Algebra K K' := φK.toAlgebra; let gK := Spec.map (CommRingCat.ofHom φK)
  have hfac : fK' ≫ Spec.map (CommRingCat.ofHom f) = gK ≫ fK := by
    have h_ring : (algebraMap O' K').comp f = φK.comp (algebraMap O K) := RingHom.ext fun x ↦
      (IsFractionRing.lift_algebraMap (g := (algebraMap O' K').comp f) ((IsFractionRing.injective O' K').comp hf) x).symm
    dsimp only [fK, fK', gK]; rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun h ↦ Spec.map (CommRingCat.ofHom h)) h_ring
  have hpb_tot : IsPullback (pullback.snd toX fK') (pullback.fst toX fK' ≫ p) (gK ≫ fK) toY := by
    rw [← hfac]; exact (IsPullback.of_hasPullback toX fK').flip.paste_vert hpb.flip
  let l := pullback.lift (pullback.fst toX fK' ≫ p) (pullback.snd toX fK' ≫ gK)
    (by rw [Category.assoc, hpb.w, ← Category.assoc, pullback.condition, Category.assoc, hfac, Category.assoc])
  have hpb_tot' : IsPullback (l ≫ pullback.fst toY fK) (pullback.snd toX fK') toY (gK ≫ fK) := by dsimp only [l]; rw [pullback.lift_fst]; exact hpb_tot.flip
  have _ : LocallyOfFiniteType (pullback.snd toY fK) := inferInstance; exact topologicalKrullDim_eq_of_isPullback_Spec_map_of_field (IsPullback.of_right hpb_tot' (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback toY fK))

private lemma topologicalKrullDim_pullback_field_base {O K K2 : Type} [CommRing O] [IsDomain O] [Field K] [Field K2]
    [Algebra O K2] [IsFractionRing O K2] {X : Scheme.{0}} (toX : X ⟶ Spec (.of O)) [LocallyOfFiniteType toX] (j : O →+* K) (hj : Function.Injective j) :
    topologicalKrullDim (pullback toX (Spec.map (CommRingCat.ofHom j)) : Scheme.{0}) =
      topologicalKrullDim (pullback toX (Spec.map (CommRingCat.ofHom (algebraMap O K2))) : Scheme.{0}) := by
  let φ : K2 →+* K := IsFractionRing.lift hj; let _ : Algebra K2 K := φ.toAlgebra
  let fK2 := Spec.map (CommRingCat.ofHom (algebraMap O K2)); let g := Spec.map (CommRingCat.ofHom φ)
  have hfac : Spec.map (CommRingCat.ofHom j) = g ≫ fK2 := by
    have h_ring : j = φ.comp (algebraMap O K2) := RingHom.ext fun x ↦ (IsFractionRing.lift_algebraMap hj x).symm
    dsimp only [fK2, g]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; exact congrArg (fun h ↦ Spec.map (CommRingCat.ofHom h)) h_ring
  let m := pullback.map toX (Spec.map (CommRingCat.ofHom j)) toX fK2 (𝟙 _) g (𝟙 _) (by simp) (by simp [hfac])
  have hbig : IsPullback (m ≫ pullback.fst toX fK2) (pullback.snd toX (Spec.map (CommRingCat.ofHom j))) toX (g ≫ fK2) := by
    rw [show m ≫ pullback.fst toX fK2 = pullback.fst toX (Spec.map (CommRingCat.ofHom j)) from by simp [m], ← hfac]; exact IsPullback.of_hasPullback toX _
  have _ : LocallyOfFiniteType (pullback.snd toX fK2) := inferInstance; exact topologicalKrullDim_eq_of_isPullback_Spec_map_of_field (IsPullback.of_right hbig (by simp only [m, pullback.lift_snd]; rfl) (IsPullback.of_hasPullback toX fK2))

private lemma nonempty_pullback_open_genericPoint {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (toO : X ⟶ Spec (.of O)) (hdom : toO (genericPoint X) = genericPoint (Spec (.of O))) {U : X.Opens} (hU : (U : Set X).Nonempty) :
    Nonempty (pullback (U.ι ≫ toO) (Spec.map (CommRingCat.ofHom (algebraMap O K))) : Scheme.{0}) :=
  ⟨Classical.choose ((Scheme.Pullback.range_fst (U.ι ≫ toO) (Spec.map (CommRingCat.ofHom (algebraMap O K)))).ge
    (show (⟨genericPoint X, genericPoint_mem_of_nonempty_open U.isOpen hU⟩ : U.toScheme) ∈ _ from
      ⟨genericPoint _, (hdom.trans (specMap_genericPoint _ (IsFractionRing.injective O K)).symm).symm.trans rfl⟩))⟩

private lemma exists_closedImmersion_rmLevelClosure_baseChange
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O K : Type} [CommRing O] [Field K] {ιO : O →+* ℂ} {ιK : K →+* ℂ}
    (j : O →+* K) (C : RMLevelClosure P he hn hr hr1 i ιO) :
    ∃ j_cl : (pullback C.scheme.hom (Spec.map (CommRingCat.ofHom j)) : Scheme.{0}) ⟶
        New.ProjSpace (RMLevelIndex P e (r ^ i * (r * r * n)) → RMLevelIndex P e (r * r * n)) ⨯ Spec (.of K),
      IsClosedImmersion j_cl ∧ j_cl ≫ prod.snd = pullback.snd C.scheme.hom _ ∧
      ∀ (hj : ιK.comp j = ιO) (τ : HilbertHalfSpace F),
        ((New.ProjSpace.hyperplaneBundle _).pull (j_cl ≫ prod.fst)).IsHomogeneousCoords
          (pullback.lift (C.point τ).left (Spec.map (CommRingCat.ofHom ιK))
            (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hj]; exact (C.point τ).w))
          (fun k ↦ ∏ ω, rmLevelThetaCoord P e n r τ (k ω) (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)) := by
  let _ : Finite (RMLevelIndex P e (r * r * n)) := inferInstance
  let mkProj (ω : RMLevelIndex P e (r ^ i * (r * r * n))) :
      Over.mk (pullback.snd C.scheme.hom (Spec.map (CommRingCat.ofHom j))) ⟶
        Over.mk (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of K) ⟶ Spec (.of K)) :=
    Over.homMk (prod.lift (pullback.fst C.scheme.hom _ ≫ (C.proj ω).left ≫ prod.fst) (pullback.snd C.scheme.hom _)) (by simp)
  have _ : IsProper C.scheme.hom := (isProjEmbedding_pi_rmLevelCoordBundle P he hn hr hr1 i ιO C).isProper
  have hp_snd : IsProper (pullback.snd C.scheme.hom (Spec.map (CommRingCat.ofHom j))) := inferInstance
  have _ : IsProper (Over.mk (pullback.snd C.scheme.hom (Spec.map (CommRingCat.ofHom j)))).hom := hp_snd
  have hL : (LineBundle.pi fun ω ↦ (ProjSpace.hyperplaneBundle _).pull ((mkProj ω).left ≫ prod.fst)).IsProjEmbedding
      (Over.mk (pullback.snd C.scheme.hom (Spec.map (CommRingCat.ofHom j)))).hom :=
    LineBundle.isProjEmbedding_pi mkProj (fun _ ↦ isProjEmbedding_projSpace) fun {T} s t hst ↦ by
      have hsnd : s.left ≫ pullback.snd C.scheme.hom (Spec.map (CommRingCat.ofHom j)) =
          t.left ≫ pullback.snd C.scheme.hom (Spec.map (CommRingCat.ofHom j)) := by
        simpa [mkProj] using congrArg (· ≫ prod.snd) (congrArg Over.Hom.left (hst 0))
      let p_s : Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom j)) ⟶ C.scheme :=
        Over.homMk (s.left ≫ pullback.fst _ _) (by rw [Category.assoc, pullback.condition, ← Category.assoc]; exact congrArg (· ≫ Spec.map (CommRingCat.ofHom j)) s.w)
      let p_t : Over.mk (T.hom ≫ Spec.map (CommRingCat.ofHom j)) ⟶ C.scheme :=
        Over.homMk (t.left ≫ pullback.fst _ _) (by rw [Category.assoc, pullback.condition, ← Category.assoc]; exact congrArg (· ≫ Spec.map (CommRingCat.ofHom j)) t.w)
      have hpst : p_s = p_t := C.hom_ext fun ω ↦ Over.OverMorphism.ext (prod.hom_ext
        (by simpa [p_s, p_t, mkProj] using congrArg (· ≫ prod.fst) (congrArg Over.Hom.left (hst ω)))
        (by change p_s.left ≫ ((C.proj ω).left ≫ prod.snd) = p_t.left ≫ ((C.proj ω).left ≫ prod.snd)
            rw [show (C.proj ω).left ≫ prod.snd = C.scheme.hom from (C.proj ω).w, p_s.w, p_t.w]))
      exact Over.OverMorphism.ext (pullback.hom_ext (congrArg Over.Hom.left hpst) hsnd)
  obtain ⟨j_cl, hj_cl, hj_snd, hbun⟩ := hL.exists_isClosedImmersion
  refine ⟨j_cl, hj_cl, hj_snd, fun hj τ ↦ ?_⟩
  rw [LineBundle.pull_comp, hbun]; refine LineBundle.IsHomogeneousCoords.pi (A := .of ℂ) (v := fun ω a ↦ rmLevelThetaCoord P e n r τ a (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)) fun ω ↦ ?_
  rw [LineBundle.IsHomogeneousCoords.pull_iff,
    show pullback.lift (C.point τ).left (Spec.map (CommRingCat.ofHom ιK)) _ ≫ (mkProj ω).left ≫ prod.fst =
      (rmLevelCoordPoint P he hn hr hr1 i ιO ω τ).left ≫ prod.fst by
        simp only [mkProj, homMk_left, prod.lift_fst, pullback.lift_fst_assoc]; rw [← Category.assoc, ← Over.comp_left, C.point_comp_proj]]
  exact rmLevelCoordPoint_isHomogeneousCoords P he hn hr hr1 i ιO ω τ

private lemma rmLevelClosure_genericFiber_krullDim_le
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O₁ O₂ K : Type} [CommRing O₁] [IsDomain O₁] [Countable O₁] [CommRing O₂] [IsDomain O₂] [Field K]
    [Algebra O₁ K] [IsFractionRing O₁ K] {ι₁ : O₁ →+* ℂ} (hι₁ : Function.Injective ι₁)
    {ι₂ : O₂ →+* ℂ} {ιK : K →+* ℂ} (hj₁ : ιK.comp (algebraMap O₁ K) = ι₁) (j₂ : O₂ →+* K)
    (hj₂ : ιK.comp j₂ = ι₂) (C₁ : RMLevelClosure P he hn hr hr1 i ι₁) (C₂ : RMLevelClosure P he hn hr hr1 i ι₂) :
    topologicalKrullDim (pullback C₁.scheme.hom (Spec.map (CommRingCat.ofHom (algebraMap O₁ K))) : Scheme.{0}) ≤
      topologicalKrullDim (pullback C₂.scheme.hom (Spec.map (CommRingCat.ofHom j₂)) : Scheme.{0}) := by
  let _ : Finite (RMLevelIndex P e (r * r * n)) := inferInstance
  let fK₁ := Spec.map (CommRingCat.ofHom (algebraMap O₁ K)); let fK₂ := Spec.map (CommRingCat.ofHom j₂)
  let Z₁ : Scheme.{0} := pullback C₁.scheme.hom fK₁
  obtain ⟨j₁_cl, hj₁_cl, hj₁_snd, hj₁_hc⟩ := exists_closedImmersion_rmLevelClosure_baseChange (algebraMap O₁ K) C₁
  obtain ⟨j₂_cl, hj₂_cl, hj₂_snd, hj₂_hc⟩ := exists_closedImmersion_rmLevelClosure_baseChange j₂ C₂
  obtain ⟨τ₀, -, hτ₀_dense⟩ := exists_generic_rmHalfSpace P he hn hr hr1 i ι₁ C₁
  let p₁_pt : Spec (.of ℂ) ⟶ Z₁ := pullback.lift (C₁.point τ₀).left (Spec.map (CommRingCat.ofHom ιK)) (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hj₁]; exact (C₁.point τ₀).w)
  let p₂_pt : Spec (.of ℂ) ⟶ pullback C₂.scheme.hom fK₂ := pullback.lift (C₂.point τ₀).left (Spec.map (CommRingCat.ofHom ιK)) (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hj₂]; exact (C₂.point τ₀).w)
  have hpt_eq : p₁_pt ≫ j₁_cl = p₂_pt ≫ j₂_cl :=
    New.isProjEmbedding_projSpace.eq_of_isHomogeneousCoords
      (by rw [Category.assoc, Category.assoc, hj₁_snd, hj₂_snd, pullback.lift_snd, pullback.lift_snd])
      (hj₁_hc hj₁ τ₀) (hj₂_hc hj₂ τ₀) (New.LineBundle.exists_landsIn _ _)
  have _ : AlgebraicGeometry.IsIntegral C₁.scheme.left := isIntegral_rmLevelClosure C₁
  have hgen : (C₁.point τ₀).left (closedPoint ℂ) = genericPoint C₁.scheme.left :=
    eq_genericPoint_of_closure (Set.eq_univ_iff_forall.mpr fun x ↦
      closure_mono (Set.range_subset_iff.mpr fun _ ↦ rfl) (hτ₀_dense.closure_eq ▸ Set.mem_univ x))
  have hdom : C₁.scheme.hom (genericPoint C₁.scheme.left) = genericPoint (Spec (.of O₁)) := by
    rw [← hgen]; change ((C₁.point τ₀).left ≫ C₁.scheme.hom) (closedPoint ℂ) = _; rw [(C₁.point τ₀).w]
    rw [Subsingleton.elim (closedPoint ℂ) (genericPoint (Spec (.of ℂ)))]; exact specMap_genericPoint ι₁ hι₁
  have _ : IrreducibleSpace Z₁ := irreducibleSpace_pullback_specFraction C₁.scheme.hom hdom
  have _ (z : Z₁) : IsReduced (Z₁.presheaf.stalk z) := by
    obtain ⟨U, hU, hzU, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : C₁.scheme.left.Opens)) (Set.mem_univ (pullback.fst C₁.scheme.hom fK₁ z))
    have _ : Nonempty U := ⟨⟨_, hzU⟩⟩; have _ : IsIntegral U.toScheme := inferInstance; have _ : IsAffine U.toScheme := hU
    let A := Γ(C₁.scheme.left, U); have _ : IsDomain A := inferInstance
    let fromU : Spec (.of A) ⟶ C₁.scheme.left := hU.fromSpec
    have _ : IsOpenImmersion fromU := inferInstance
    let φU := (Scheme.Spec.preimage (fromU ≫ C₁.scheme.hom)).unop; let _ : Algebra O₁ A := φU.hom.toAlgebra
    have hφU : Spec.map (CommRingCat.ofHom (algebraMap O₁ A)) = fromU ≫ C₁.scheme.hom := Scheme.Spec.map_preimage _
    have hmem_U : (C₁.point τ₀).left (closedPoint ℂ) ∈ Set.range fromU := by
      obtain ⟨_, hwU, _, hw⟩ := hτ₀_dense.inter_open_nonempty U U.isOpen ⟨_, hzU⟩
      rw [← hw] at hwU; exact hU.range_fromSpec.symm ▸ hwU
    obtain ⟨x₀, hx₀⟩ := hmem_U
    have hφU_inj : Function.Injective (algebraMap O₁ A) := (RingHom.injective_iff_ker_eq_bot _).mpr <| (RingHom.ker_eq_bot_iff_eq_zero _).mpr fun a ha ↦ by
      have hsp : Spec.map (CommRingCat.ofHom (algebraMap O₁ A)) x₀ = genericPoint (Spec (.of O₁)) := by
        rw [hφU, Scheme.Hom.comp_apply, hx₀, hgen, hdom]
      rw [genericPoint_eq_bot_of_affine] at hsp
      have hc : Ideal.comap (algebraMap O₁ A) x₀.asIdeal = ⊥ := congrArg PrimeSpectrum.asIdeal hsp
      have hmem0 : a ∈ Ideal.comap (algebraMap O₁ A) x₀.asIdeal := by simp [ha]
      rwa [hc, Ideal.mem_bot] at hmem0
    let ZU : Scheme.{0} := pullback (fromU ≫ C₁.scheme.hom) fK₁
    let iU : ZU ⟶ Z₁ := pullback.map _ fK₁ C₁.scheme.hom fK₁ fromU (𝟙 _) (𝟙 _) (by simp) (by simp)
    have hpbU : IsPullback iU (pullback.fst _ fK₁) (pullback.fst C₁.scheme.hom fK₁) fromU := by
      have hbig := (IsPullback.of_hasPullback (fromU ≫ C₁.scheme.hom) fK₁).flip
      rw [← show iU ≫ pullback.snd C₁.scheme.hom fK₁ = pullback.snd (fromU ≫ C₁.scheme.hom) fK₁ from by simp [iU]] at hbig
      exact IsPullback.of_right hbig (by simp [iU]) (IsPullback.of_hasPullback C₁.scheme.hom fK₁).flip
    have _ : IsOpenImmersion iU := MorphismProperty.of_isPullback hpbU.flip inferInstance
    have hz_in : z ∈ Set.range iU := by
      rw [Scheme.Pullback.range_map]
      exact ⟨(hU.range_fromSpec.symm ▸ hzU), ⟨pullback.snd C₁.scheme.hom fK₁ z, rfl⟩⟩
    obtain ⟨z', hz'⟩ := hz_in
    have _ : IsDomain (Localization (Algebra.algebraMapSubmonoid A (nonZeroDivisors O₁))) :=
      IsLocalization.isDomain_localization fun _ ⟨o, ho, hx⟩ ↦ hx ▸
        mem_nonZeroDivisors_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero ho (hφU_inj (h0.trans (map_zero _).symm))
    let e_AK := (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[O₁] A) (IsLocalization.algEquiv O₁⁰ (Localization O₁⁰) K)).symm.toRingEquiv.trans
      (Localization.tensorLeftAlgEquiv O₁⁰ A).toRingEquiv
    have _ : IsDomain (A ⊗[O₁] K) :=
      @IsDomain.mk (A ⊗[O₁] K) _ (e_AK.injective.isCancelMulZero e_AK (map_zero _) (map_mul _)) e_AK.symm.injective.nontrivial
    have hred_ZU := isReduced_stalk_of_iso_spec (pullback.congrHom hφU.symm rfl ≪≫ pullbackSpecIso O₁ A K) z'
    exact hz' ▸ let _ := hred_ZU; isReduced_of_ringHom_inj (iU.stalkMap z').hom (ConcreteCategory.bijective_of_isIso (iU.stalkMap z')).1
  have _ : AlgebraicGeometry.IsReduced Z₁ := isReduced_of_isReduced_stalk Z₁
  have hgp : p₁_pt (closedPoint ℂ) = genericPoint Z₁ := by
    have : IsPreimmersion fK₁ := IsPreimmersion.of_isLocalization (nonZeroDivisors O₁)
    obtain ⟨ξ₀, hξ₀⟩ : genericPoint C₁.scheme.left ∈ Set.range (pullback.fst C₁.scheme.hom fK₁) := by rw [Scheme.Pullback.range_fst]; exact ⟨genericPoint _, (hdom.trans (specMap_genericPoint _ (IsFractionRing.injective O₁ K)).symm).symm⟩
    have hξ₀_gp : ξ₀ = genericPoint Z₁ := eq_genericPoint_of_closure (Set.eq_univ_iff_forall.mpr fun z ↦ by rw [← specializes_iff_mem_closure, ← (pullback.fst C₁.scheme.hom fK₁).isEmbedding.isInducing.specializes_iff, hξ₀]; exact genericPoint_specializes _)
    exact (pullback.fst C₁.scheme.hom fK₁).isEmbedding.injective <| by change (p₁_pt ≫ pullback.fst C₁.scheme.hom fK₁) (closedPoint ℂ) = _; rw [pullback.lift_fst, hgen, ← hξ₀_gp, hξ₀]
  have h_dense : Dense (j₁_cl ⁻¹' Set.range j₂_cl) := dense_iff_inter_open.mpr fun W hW ⟨w, hwW⟩ ↦ ⟨p₁_pt (closedPoint ℂ), (hgp ▸ genericPoint_specializes w).mem_open hW hwW, p₂_pt (closedPoint ℂ), by change (p₂_pt ≫ j₂_cl) (closedPoint ℂ) = (p₁_pt ≫ j₁_cl) (closedPoint ℂ); rw [hpt_eq]⟩
  obtain ⟨d, hd⟩ := New.exists_lift_of_dense_preimage j₂_cl j₁_cl h_dense; have _ : IsFinite (d ≫ j₂_cl) := hd ▸ inferInstance
  have _ : IsFinite d := IsFinite.of_comp d j₂_cl; exact topologicalKrullDim_le_of_isIntegralHom d

theorem ringKrullDim_stalk_le_finrank_add_one {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} {hpad : RMHasPadding F r 1} {i : ℕ}
    {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
    [Fintype (RMLevelIndex P e (r * r * n))] [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime] {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m}
    {hpD : ¬ p ∣ Nat.card (RMLevelIndex P e (r * r * n)) * M * m} [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
    {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD} (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (hpb : letI : IsDomain (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) := isDomain_cycAway (M * m) _
      letI : IsNoetherianRing (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) := isNoetherianRing_cycAway (M * m) _
      IsPullback pkg.p_unr pkg.toBase_unr (rmMinCompactAugBase G.X G.C_aug) (Spec.map (CommRingCat.ofHom S.toUnr)))
    (d : PkgStandardCuspData pkg) : ringKrullDim (pkg.Y_unr.presheaf.stalk d.c) ≤ (Module.finrank ℚ F : WithBot ℕ∞) + 1 := by
  let D_glob := Nat.card (RMLevelIndex P e (r * r * n)) * M * m; let O := OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m
  have _ := isDomain_cycAway (M * m) D_glob; have _ := isDedekindDomain_cycAway (M * m) D_glob
  have _ := isUniversallyJapanese_cycAway (M * m) D_glob; have _ := isNoetherianRing_cycAway (M * m) D_glob
  have _ := countable_cycAway (M * m) D_glob; have _ : CharZero O := charZero_cycAway (M * m) D_glob (NeZero.ne _)
  let W₀_unr := pkg.p_unr ⁻¹ᵁ ((rmMinCompactAugToNull G.X G.C_aug) ⁻¹ᵁ ((rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)))
  have hW₀ := d.hW₀_unr; let A := Γ(pkg.Y_unr, W₀_unr)
  have _ : IsProper pkg.toBase_unr := pkg.h_proper; have _ : LocallyOfFiniteType pkg.toBase_unr := inferInstance
  have _ : IsLocallyNoetherian pkg.Y_unr := LocallyOfFiniteType.isLocallyNoetherian pkg.toBase_unr; have _ : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨W₀_unr, hW₀⟩
  have _ : IsDomain (pkg.Y_unr.presheaf.stalk d.c) := (isNormalScheme_iff_forall_stalk.mp pkg.h_normal d.c).1
  let _ : Algebra A (pkg.Y_unr.presheaf.stalk d.c) := (pkg.Y_unr.presheaf.germ W₀_unr d.c d.hc_mem).hom.toAlgebra; let _ := hW₀.isLocalization_stalk ⟨d.c, d.hc_mem⟩
  let _ : Algebra S.OUnr A := (Scheme.Spec.preimage (hW₀.fromSpec ≫ pkg.toBase_unr)).unop.hom.toAlgebra; have hφW : Spec.map (CommRingCat.ofHom (algebraMap S.OUnr A)) = hW₀.fromSpec ≫ pkg.toBase_unr := Scheme.Spec.map_preimage _
  have _ : Flat pkg.toBase_unr := pkg.h_flat; have _ : Flat (Spec.map (CommRingCat.ofHom (algebraMap S.OUnr A))) := hφW ▸ inferInstance; have _ : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap S.OUnr A))) := hφW ▸ inferInstance
  have _ : Algebra.FiniteType S.OUnr A := RingHom.finiteType_algebraMap.mp <| (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp inferInstance
  have _ : Module.Flat S.OUnr A := RingHom.flat_algebraMap_iff.mp <| (HasRingHomProperty.Spec_iff (P := @Flat)).mp inferInstance
  let _ : Algebra S.OUnr (pkg.Y_unr.presheaf.stalk d.c) := ((algebraMap A (pkg.Y_unr.presheaf.stalk d.c)).comp (algebraMap S.OUnr A)).toAlgebra
  have _ : IsScalarTower S.OUnr A (pkg.Y_unr.presheaf.stalk d.c) := IsScalarTower.of_algebraMap_eq' rfl
  let K := FractionRing O; let K_unr := FractionRing S.OUnr
  let fK := Spec.map (CommRingCat.ofHom (algebraMap O K)); let fK_unr := Spec.map (CommRingCat.ofHom (algebraMap S.OUnr K_unr))
  have hdim_gen_A : ringKrullDim (Localization ((nonZeroDivisors S.OUnr).map (algebraMap S.OUnr A))) ≤ topologicalKrullDim (pullback pkg.toBase_unr fK_unr : Scheme.{0}) := by
    let iW := pullback.map (hW₀.fromSpec ≫ pkg.toBase_unr) fK_unr pkg.toBase_unr fK_unr hW₀.fromSpec (𝟙 _) (𝟙 _) (by simp) (by simp)
    have hpbW : IsPullback iW (pullback.fst _ fK_unr) (pullback.fst pkg.toBase_unr fK_unr) hW₀.fromSpec := by
      have hbig := (IsPullback.of_hasPullback (hW₀.fromSpec ≫ pkg.toBase_unr) fK_unr).flip
      rw [← show iW ≫ pullback.snd pkg.toBase_unr fK_unr = pullback.snd (hW₀.fromSpec ≫ pkg.toBase_unr) fK_unr from by simp [iW]] at hbig
      exact IsPullback.of_right hbig (by simp [iW]) (IsPullback.of_hasPullback pkg.toBase_unr fK_unr).flip
    have _ : IsOpenImmersion iW := MorphismProperty.of_isPullback hpbW.flip inferInstance
    change ringKrullDim (Localization (Algebra.algebraMapSubmonoid A S.OUnr⁰)) ≤ _
    rw [ringKrullDim_eq_of_ringEquiv ((Localization.tensorLeftAlgEquiv S.OUnr⁰ A).symm.toRingEquiv.trans
        (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[S.OUnr] A) (IsLocalization.algEquiv S.OUnr⁰ (Localization S.OUnr⁰) K_unr)).toRingEquiv),
      ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (A ⊗[S.OUnr] K_unr)]
    change topologicalKrullDim (Spec (.of (A ⊗[S.OUnr] K_unr))) ≤ _
    rw [← (pullbackSpecIso S.OUnr A K_unr).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq, hφW]
    exact iW.isOpenEmbedding.isInducing.topologicalKrullDim_le
  have hdim_gen_pkg : topologicalKrullDim (pullback pkg.toBase_unr fK_unr : Scheme.{0}) ≤ (Module.finrank ℚ F : WithBot ℕ∞) := by
    let Y_K : Scheme.{0} := pullback (rmMinCompactAugBase G.X G.C_aug) fK
    have _ : IsProper (rmMinCompactAugBase G.X G.C_aug) := (isFinite_and_isProper_rmMinCompactAug G.X G.C_aug G.hA3).2
    rw [topologicalKrullDim_pullback_eq_of_isPullback (K := K) (K' := K_unr) S.toUnr S.toUnr_injective hpb]
    have _ : AlgebraicGeometry.IsIntegral (rmMinCompactAug G.X G.C_aug) := isIntegral_rmMinCompactAug G.X G.C_aug
    have h_dr_C0 : DenseRange G.C0_aug.scheme.hom := denseRange_iff_closure_range.mpr (Set.eq_univ_of_univ_subset (genericPoint_closure (α := Spec (.of O)) ▸
      closure_mono (Set.singleton_subset_iff.mpr ⟨(G.C0_aug.point G.X.τ₀).left (closedPoint ℂ), by
        change ((G.C0_aug.point G.X.τ₀).left ≫ G.C0_aug.scheme.hom) (closedPoint ℂ) = _
        rw [(G.C0_aug.point G.X.τ₀).w, Subsingleton.elim (closedPoint ℂ) (genericPoint (Spec (.of ℂ)))]; exact specMap_genericPoint G.ιO G.hιO⟩)))
    have _ : IsDominant (rmMinCompactAugBase G.X G.C_aug) := ⟨h_dr_C0.comp (rmAugMinCompactData G.X G.C_aug).isDominant_toLo.denseRange G.C0_aug.scheme.hom.continuous⟩
    have hdom_Y : rmMinCompactAugBase G.X G.C_aug (genericPoint _) = genericPoint (Spec (.of O)) := dominant_genericPoint _
    have _ : IrreducibleSpace Y_K := irreducibleSpace_pullback_specFraction (rmMinCompactAugBase G.X G.C_aug) hdom_Y
    obtain ⟨q0, _, hq0_comp⟩ := exists_finite_to_abelian_of_rmMinCompactAug G.X G.C_aug G.hA3; let U_min := rmMinOpen G.X G.C_aug
    have hU_ne : (U_min : Set (rmMinCompactAug G.X G.C_aug)).Nonempty :=
      (rmAugMinCompactData G.X G.C_aug).isDominant_toLo.denseRange.exists_mem_open (rmAugCuspLocusCompl G.C0_aug).isOpen
        ⟨rmAugNullMapToC0 G.X G.C0_aug ((G.X.ηU G.X.τ₀) (closedPoint ℂ)), fun hmem ↦
          rmAugNullMap_disjoint_rmAugCuspCharLocus G.X ((G.X.ηU G.X.τ₀) (closedPoint ℂ))
            (by simpa [rmAugCuspLocus, ← Scheme.Hom.comp_apply, rmAugNullMapToC0_comp_proj] using hmem)⟩
    let U_min_K := pullback (U_min.ι ≫ rmMinCompactAugBase G.X G.C_aug) fK; let ι_U : U_min_K ⟶ Y_K := pullback.map _ fK (rmMinCompactAugBase G.X G.C_aug) fK U_min.ι (𝟙 _) (𝟙 _) (by simp) (by simp)
    have _ : Nonempty U_min_K := nonempty_pullback_open_genericPoint (rmMinCompactAugBase G.X G.C_aug) hdom_Y hU_ne
    have h_ab_base : rmAugNullMapToC0 G.X G.C0_aug ≫ G.C0_aug.scheme.hom = G.X.U_ab.ι ≫ G.C.scheme.hom := by
      rw [← Over.w (G.C0_aug.proj ()), ← Category.assoc, rmAugNullMapToC0_comp_proj]; exact rmAugNullMap_snd G.X
    have h_q0_sq : U_min.ι ≫ rmMinCompactAugBase G.X G.C_aug = q0 ≫ (G.X.U_ab.ι ≫ G.C.scheme.hom) := by
      rw [← h_ab_base, ← Category.assoc q0, hq0_comp.1, Category.assoc]
    let q0_K : U_min_K ⟶ pullback (G.X.U_ab.ι ≫ G.C.scheme.hom) fK := pullback.map _ fK _ fK q0 (𝟙 _) (𝟙 _) (by simpa using h_q0_sq) (by simp)
    have hpb_q0 : IsPullback q0_K (pullback.fst _ fK) (pullback.fst _ fK) q0 := IsPullback.of_right
      (by rw [show q0_K ≫ pullback.snd _ fK = pullback.snd _ fK from by simp [q0_K], ← h_q0_sq]; exact (IsPullback.of_hasPullback _ fK).flip)
      (by simp [q0_K]) (IsPullback.of_hasPullback _ fK).flip
    have _ : IsFinite q0_K := MorphismProperty.of_isPullback (P := @IsFinite) hpb_q0.flip inferInstance
    let ι_ab_K : pullback (G.X.U_ab.ι ≫ G.C.scheme.hom) fK ⟶ pullback G.C.scheme.hom fK := pullback.map _ fK _ fK G.X.U_ab.ι (𝟙 _) (𝟙 _) (by simp) (by simp)
    have h1 : topologicalKrullDim Y_K ≤ topologicalKrullDim (pullback G.C.scheme.hom fK : Scheme.{0}) :=
      (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType (pullback.snd _ fK) ι_U.isOpenEmbedding).symm.le.trans
        ((topologicalKrullDim_le_of_isIntegralHom q0_K).trans ι_ab_K.isOpenEmbedding.isInducing.topologicalKrullDim_le)
    let D2 : ℤ := 2 * (Nat.card (RMLevelIndex P e (r * r * n)) : ℤ) * NumberField.discr F; let O2 := Localization.Away D2
    let ι2 : O2 →+* ℂ := IsLocalization.Away.lift _ (IsUnit.mk0 (algebraMap ℤ ℂ D2) (by simp [D2, NumberField.discr_ne_zero F]))
    obtain ⟨C2, _, X2, _, _, _, hsm⟩ := nonempty_rmSmoothUniversalFamily_away P he hn hr (lt_of_lt_of_le (by norm_num) hr3) hpad i h_deg
    have hD2_ne : D2 ≠ 0 := by simp [D2, NumberField.discr_ne_zero F]
    have _ : IsDomain O2 := IsLocalization.isDomain_localization (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hD2_ne)); have _ : Countable O2 := Function.Surjective.countable (f := fun p : ℤ × Submonoid.powers D2 ↦ IsLocalization.mk' O2 p.1 p.2) fun x ↦ IsLocalization.mk'_surjective _ x
    have _ : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective O K)
    let j2 : O2 →+* K := IsLocalization.Away.lift _ (IsUnit.mk0 (algebraMap ℤ K D2) (by simp [hD2_ne]))
    let _ : Algebra O ℂ := G.ιO.toAlgebra; let ιK : K →+* ℂ := IsFractionRing.lift G.hιO
    have hj1 : ιK.comp (algebraMap O K) = G.ιO := by ext x; exact IsFractionRing.lift_algebraMap G.hιO x
    have hj2 : ιK.comp j2 = ι2 := IsLocalization.ringHom_ext (Submonoid.powers D2) (by ext m; simp [j2, ι2])
    have hι2 : Function.Injective ι2 := (RingHom.injective_iff_ker_eq_bot _).mpr <| (RingHom.ker_eq_bot_iff_eq_zero _).mpr fun x hx ↦ by
      obtain ⟨⟨a, m⟩, ha⟩ := IsLocalization.mk'_surjective (Submonoid.powers D2) x; dsimp only at ha
      have h0 : (a : ℂ) = 0 := by have := congrArg ι2 (IsLocalization.mk'_spec' O2 a m); rw [ha, map_mul, hx, mul_zero] at this; simpa [eq_intCast] using this.symm
      rw [← ha, Int.cast_eq_zero.mp h0, IsLocalization.mk'_zero]
    have hj2_inj : Function.Injective j2 := fun a b hab ↦ hι2 (by simpa [← RingHom.comp_apply, hj2] using congrArg ιK hab)
    let K2 := FractionRing O2; let fK2 := Spec.map (CommRingCat.ofHom (algebraMap O2 K2))
    have _ : IsProper C2.scheme.hom := (isProjEmbedding_pi_rmLevelCoordBundle P he hn hr (lt_of_lt_of_le (by norm_num) hr3) i ι2 C2).isProper; have _ : LocallyOfFiniteType C2.scheme.hom := inferInstance
    have h2 := (rmLevelClosure_genericFiber_krullDim_le G.hιO hj1 j2 hj2 G.C C2).trans_eq (topologicalKrullDim_pullback_field_base (K2 := K2) C2.scheme.hom j2 hj2_inj)
    have _ : AlgebraicGeometry.IsIntegral C2.scheme.left := isIntegral_rmLevelClosure C2
    obtain ⟨τ2, -, hτ2_dense⟩ := exists_generic_rmHalfSpace P he hn hr (lt_of_lt_of_le (by norm_num) hr3) i ι2 C2
    have hdom2 : C2.scheme.hom (genericPoint C2.scheme.left) = genericPoint (Spec (.of O2)) := by
      have hgen2 := eq_genericPoint_of_closure (Set.eq_univ_iff_forall.mpr fun x ↦ closure_mono (Set.range_subset_iff.mpr fun _ ↦ rfl) (hτ2_dense.closure_eq ▸ Set.mem_univ x))
      rw [← hgen2]; change ((C2.point τ2).left ≫ C2.scheme.hom) (closedPoint ℂ) = _; rw [(C2.point τ2).w, Subsingleton.elim (closedPoint ℂ) (genericPoint (Spec (.of ℂ)))]; exact specMap_genericPoint ι2 hι2
    have _ : IrreducibleSpace (pullback C2.scheme.hom fK2 : Scheme.{0}) := irreducibleSpace_pullback_specFraction C2.scheme.hom hdom2
    let ι2_U : pullback (X2.U_ab.ι ≫ C2.scheme.hom) fK2 ⟶ pullback C2.scheme.hom fK2 := pullback.map _ fK2 C2.scheme.hom fK2 X2.U_ab.ι (𝟙 _) (𝟙 _) (by simp) (by simp)
    have _ : Nonempty (pullback (X2.U_ab.ι ≫ C2.scheme.hom) fK2 : Scheme.{0}) := nonempty_pullback_open_genericPoint C2.scheme.hom hdom2 ⟨_, ((X2.ηU X2.τ₀) (closedPoint ℂ)).2⟩
    have _ : SmoothOfRelativeDimension (Module.finrank ℚ F) (X2.U_ab.ι ≫ C2.scheme.hom) := hsm; have _ := relativeDimensionLE_of_smoothOfRelativeDimension (Module.finrank ℚ F) (X2.U_ab.ι ≫ C2.scheme.hom)
    exact h1.trans (h2.trans ((topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType (pullback.snd C2.scheme.hom fK2) ι2_U.isOpenEmbedding).symm.le.trans ((relativeDimensionLE_iff_of_field (pullback.snd (X2.U_ab.ι ≫ C2.scheme.hom) fK2)).mp inferInstance)))
  let R_st := pkg.Y_unr.presheaf.stalk d.c; let q : Ideal A := Ideal.comap (algebraMap A (pkg.Y_unr.presheaf.stalk d.c)) ⊥
  let B := A ⧸ q; have _ : IsDomain B := Ideal.Quotient.isDomain q; have _ : Algebra.FiniteType S.OUnr B := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ S.OUnr q) (Ideal.Quotient.mkₐ_surjective S.OUnr q)
  let x_A : PrimeSpectrum A := hW₀.primeIdealOf ⟨d.c, d.hc_mem⟩
  have hstalk_le : ringKrullDim R_st ≤ ringKrullDim B := by
    let f_lift : B →+* R_st := Ideal.Quotient.lift q (algebraMap A (pkg.Y_unr.presheaf.stalk d.c)) fun _ ha ↦ Ideal.mem_bot.mp ha
    have h_inj : Function.Injective (PrimeSpectrum.comap f_lift) := fun P₁ P₂ hP ↦ PrimeSpectrum.localization_comap_injective R_st x_A.asIdeal.primeCompl
      (PrimeSpectrum.ext (by
        have h1 := congrArg (fun Q ↦ Ideal.comap (Ideal.Quotient.mk q) Q.asIdeal) hP
        change Ideal.comap (f_lift.comp (Ideal.Quotient.mk q)) P₁.asIdeal = Ideal.comap (f_lift.comp (Ideal.Quotient.mk q)) P₂.asIdeal at h1
        rwa [show f_lift.comp (Ideal.Quotient.mk q) = algebraMap A R_st from Ideal.Quotient.lift_comp_mk q _ _] at h1))
    exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f_lift) fun _ _ h ↦ lt_of_le_of_ne (Ideal.comap_mono h.le) (h_inj.ne h.ne)
  have _ : FaithfulSMul S.OUnr B := (faithfulSMul_iff_algebraMap_injective S.OUnr B).mpr <| (RingHom.injective_iff_ker_eq_bot _).mpr <|
    (RingHom.ker_eq_bot_iff_eq_zero _).mpr fun o ho ↦ by
      have _ : Module.Flat A (pkg.Y_unr.presheaf.stalk d.c) := IsLocalization.flat _ x_A.asIdeal.primeCompl
      have htf : Module.IsTorsionFree S.OUnr R_st := (Module.Flat.trans S.OUnr A (pkg.Y_unr.presheaf.stalk d.c)).isTorsionFree
      exact (smul_eq_zero.mp (by rw [Algebra.smul_def, mul_one]; exact Ideal.Quotient.eq_zero_iff_mem.mp ho : o • (1 : R_st) = 0)).resolve_right one_ne_zero
  have hdim_gen_B : ringKrullDim (Localization ((nonZeroDivisors S.OUnr).map (algebraMap S.OUnr B))) ≤
      ringKrullDim (Localization ((nonZeroDivisors S.OUnr).map (algebraMap S.OUnr A))) := by
    let M_A := (nonZeroDivisors S.OUnr).map (algebraMap S.OUnr A); let M_B := (nonZeroDivisors S.OUnr).map (algebraMap S.OUnr B)
    let φ : Localization M_A →+* Localization M_B := IsLocalization.map (M := M_A) (T := M_B) (Localization M_B) (Ideal.Quotient.mk q) fun _ hs ↦ let ⟨o, ho, hso⟩ := hs; ⟨o, ho, hso.symm ▸ rfl⟩
    have hsurj : Function.Surjective φ := fun x ↦ by
      obtain ⟨⟨b, _, o, ho, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective M_B x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨IsLocalization.mk' _ a ⟨algebraMap S.OUnr A o, Submonoid.mem_map_of_mem _ ho⟩, IsLocalization.map_mk' _ _ _⟩
    have hinj : Function.Injective (PrimeSpectrum.comap φ) := fun P₁ P₂ hP ↦
      PrimeSpectrum.ext (Ideal.comap_injective_of_surjective _ hsurj (congrArg PrimeSpectrum.asIdeal hP))
    exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap φ) fun _ _ h ↦ lt_of_le_of_ne (Ideal.comap_mono h.le) (hinj.ne h.ne)
  exact hstalk_le.trans ((ringKrullDim_le_succ_of_finiteType_over_dvr (hdim_gen_B.trans (hdim_gen_A.trans hdim_gen_pkg))).trans_eq (by push_cast; rfl))

end UpperBound

theorem injective_pkgStandardCuspAdicLift {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} {hpad : RMHasPadding F r 1} {i : ℕ}
    {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
    [Fintype (RMLevelIndex P e (r * r * n))] [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime] {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m}
    {hpD : ¬ p ∣ Nat.card (RMLevelIndex P e (r * r * n)) * M * m} [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
    {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD} (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (hpb : letI : IsDomain (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) := isDomain_cycAway (M * m) _
      letI : IsNoetherianRing (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) := isNoetherianRing_cycAway (M * m) _
      IsPullback pkg.p_unr pkg.toBase_unr (rmMinCompactAugBase G.X G.C_aug) (Spec.map (CommRingCat.ofHom S.toUnr)))
    (d : PkgStandardCuspData pkg) (ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ)
    (hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r) : Function.Injective (formalRingQ0LatAdicLiftHom d.ψ) := by
  let R := pkg.Y_unr.presheaf.stalk d.c; have _ : IsProper pkg.toBase_unr := pkg.h_proper; have _ : IsLocallyNoetherian pkg.Y_unr := LocallyOfFiniteType.isLocallyNoetherian pkg.toBase_unr
  have _ : IsNoetherianRing R := inferInstance; have _ := pkg.h_gring d.c
  have _ : IsDomain R := (isNormalScheme_iff_forall_stalk.mp pkg.h_normal d.c).1; have _ : IsIntegrallyClosed R := (isNormalScheme_iff_forall_stalk.mp pkg.h_normal d.c).2
  have _ : IsDomain (AdicCompletion (maximalIdeal R) R) := (isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing (R := R)).1
  have _ : IsDomain S.OUnr := inferInstance; have _ := d.instLocal; have _ : IsDomain (RMLevelTorsionQ0LatRing P he hn hr i S.OUnr) := isDomain_formalRingQ0Lat
  exact injective_adicLift_of_isIntegral_of_krullDim_le d.ψ (isIntegral_pkgStandardCuspAdicLift pkg d ζ_T hζ_T)
    ((ringKrullDim_stalk_le_finrank_add_one pkg hpb d).trans finrank_add_one_le_ringKrullDim_rmLevelTorsionQ0Lat)

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
