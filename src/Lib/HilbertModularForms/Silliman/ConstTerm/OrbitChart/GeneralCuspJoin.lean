module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalQSeriesAlgClosed
public import Lib.HilbertModularForms.Silliman.ConstTerm.GoodReductionCover.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspChoice
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCodim.OrbitAugClosure
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitGroupInvariance
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Silliman.ConstTerm.PiProductAffineHolomorphic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma

/-!
# General-Cusp Join Closures, Base Projections, and Cusp-Locus Dichotomy

For any `q : Quotient (cuspDiaSetoid p 𝔫)`:
1. `Z0JoinGlob` & `CJoinGlob`: 2-block `ReducedClosure`s over `Spec U.G.OGlob` indexed by
   `JoinIdx := (OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) ⊕ Unit` (`orbitElem k.1 k.2 * g_q` and `1`).
2. `joinToBase : Z0JoinGlob ⟶ orbitBaseClosure` and `joinToC0 : Z0JoinGlob ⟶ C0_aug c_q`.
3. Properness, integrality, surjectivity `CJoinGlob ⟶ Z0JoinGlob`, and the `GoodReductionCover`
   cusp-locus dichotomy across `JoinIdx` on `Z0JoinGlob`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsLocalRing Limits NumberField Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.Variety
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section JoinClosures

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Combined 2-block index `(OrbitG0 × OrbitQ) ⊕ Unit`. -/
abbrev JoinIdx (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Type :=
  (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) ⊕ Unit

/-- Polarization-component assignment across `JoinIdx`. -/
def joinClass {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (c₀ c_q : NarrowClassGroup F) : JoinIdx M 𝔫 c₀ → NarrowClassGroup F
  | .inl k => orbitClass 𝔫 c₀ k.2
  | .inr () => c_q

/-- Matrix assignment across `JoinIdx`: `orbitElem k.1 k.2 * g_q` on `.inl k`, `1` on `.inr ()`. -/
def joinMat (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (g_q : GL (Fin 2) F) : JoinIdx M 𝔫 c₀ → GL (Fin 2) F
  | .inl k => orbitElem M 𝔫 c₀ k.1 k.2 * g_q
  | .inr () => 1

lemma joinMat_mem_GL2Plus (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (hg : g_q ∈ GL2Plus F)
    (i : JoinIdx M 𝔫 c₀) : joinMat M 𝔫 c₀ g_q i ∈ GL2Plus F := by
  cases i with
  | inl k => exact (GL2Plus F).mul_mem (orbitElem_mem_GL2Plus M 𝔫 c₀ k.1 k.2) hg
  | inr _ => exact (GL2Plus F).one_mem

/-- `C0_aug`-target family for `Z0JoinGlob`. -/
abbrev joinZ0Target (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) : JoinIdx M 𝔫 c₀ → Over (Spec (CommRingCat.of M.OGlob)) :=
  fun i ↦ (M.C0_aug (joinClass c₀ c_q i)).scheme

/-- Complex points for `Z0JoinGlob`. -/
def joinZ0Pts (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) :
    (i : JoinIdx M 𝔫 c₀) → HilbertHalfSpace F →
      (Over.mk (Spec.map (CommRingCat.ofHom M.ιO)) ⟶ joinZ0Target M 𝔫 c₀ c_q i) :=
  fun i τ ↦ (M.C0_aug (joinClass c₀ c_q i)).point (joinMat M 𝔫 c₀ g_q i • τ)

/-- `C_aug`-target family for `CJoinGlob`. -/
abbrev joinCTarget (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) : JoinIdx M 𝔫 c₀ → Over (Spec (CommRingCat.of M.OGlob)) :=
  fun i ↦ (M.C_aug (joinClass c₀ c_q i)).scheme

/-- Complex points for `CJoinGlob`. -/
def joinCPts (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) :
    (i : JoinIdx M 𝔫 c₀) → HilbertHalfSpace F →
      (Over.mk (Spec.map (CommRingCat.ofHom M.ιO)) ⟶ joinCTarget M 𝔫 c₀ c_q i) :=
  fun i τ ↦ (M.C_aug (joinClass c₀ c_q i)).point (joinMat M 𝔫 c₀ g_q i • τ)

/-- 2-block `C0_aug`-join closure `Z0JoinGlob` over `Spec M.OGlob`. -/
def Z0JoinGlob (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) :
    ReducedClosure (joinZ0Pts M 𝔫 c₀ c_q g_q) :=
  Classical.arbitrary _

/-- 2-block `C_aug`-join closure `CJoinGlob` over `Spec M.OGlob`. -/
def CJoinGlob (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) :
    ReducedClosure (joinCPts M 𝔫 c₀ c_q g_q) :=
  Classical.arbitrary _

lemma isProper_reducedClosure_of_factors {O : Type} [CommRing O] {ιC : O →+* ℂ}
    {I T : Type} [Fintype I] {Y : I → Over (Spec (CommRingCat.of O))}
    (hY : ∀ i, IsProper (Y i).hom)
    (pts : ∀ i, T → (Over.mk (Spec.map (CommRingCat.ofHom ιC)) ⟶ Y i))
    (R : ReducedClosure pts) :
    IsProper R.scheme.hom := by
  let MProp : MorphismProperty Scheme.{0} := @IsProper
  let Q : ObjectProperty (Over (Spec (.of O))) := MorphismProperty.overObj MProp
  have : MProp.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : Q.IsClosedUnderIsomorphisms :=
    inferInstanceAs <| (MProp.overObj (X := _)).IsClosedUnderIsomorphisms
  have : Q.IsClosedUnderLimitsOfShape (Discrete PEmpty.{1}) :=
    inferInstanceAs <| (MProp.overObj (X := _)).IsClosedUnderLimitsOfShape _
  have : Q.IsClosedUnderBinaryProducts := by
    refine .mk' ?_; rintro _ ⟨H, hH⟩
    have : HasLimit (Limits.pair (H.obj ⟨.left⟩) (H.obj ⟨.right⟩)) :=
      Limits.hasLimit_of_iso (Limits.diagramIsoPair H)
    have h_mem := MorphismProperty.comp_mem @IsProper _ _
      (MorphismProperty.of_isPullback (Over.isPullback_of_binaryFan_isLimit _
        (Limits.limit.isLimit (Limits.pair (H.obj ⟨.left⟩) (H.obj ⟨.right⟩)))) (hH ⟨.left⟩))
      (hH ⟨.right⟩)
    rw [Over.w] at h_mem
    exact Q.prop_of_iso (Limits.HasLimit.isoOfNatIso (Limits.diagramIsoPair H)).symm h_mem
  have : Q.IsClosedUnderFiniteProducts := .mk'
  rw [← R.incl.w]
  exact MorphismProperty.comp_mem @IsProper R.incl.left _ inferInstance (Q.prop_product hY)

theorem isProper_Z0JoinGlob (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) :
    IsProper (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.hom := by
  let _ : Finite (OrbitG0 M 𝔫 c₀) := inferInstance
  let _ : Fintype (JoinIdx M 𝔫 c₀) := Fintype.ofFinite _
  exact isProper_reducedClosure_of_factors (fun i ↦ isProper_rmAugNullClosure (M.C0_aug (joinClass c₀ c_q i)))
    (joinZ0Pts M 𝔫 c₀ c_q g_q) (Z0JoinGlob M 𝔫 c₀ c_q g_q)

theorem isProper_CJoinGlob (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) :
    IsProper (CJoinGlob M 𝔫 c₀ c_q g_q).scheme.hom := by
  let _ : Finite (OrbitG0 M 𝔫 c₀) := inferInstance
  let _ : Fintype (JoinIdx M 𝔫 c₀) := Fintype.ofFinite _
  exact isProper_reducedClosure_of_factors (fun i ↦ isProper_rmAugLevelClosure (M.C_aug (joinClass c₀ c_q i)))
    (joinCPts M 𝔫 c₀ c_q g_q) (CJoinGlob M 𝔫 c₀ c_q g_q)

private lemma holomorphicAt_Z0JoinGlob (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) {g_q : GL (Fin 2) F} (hg : g_q ∈ GL2Plus F)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    HolomorphicAt
      (fun z : InfinitePlace F → ℂ ↦
        ((Z0JoinGlob M 𝔫 c₀ c_q g_q).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left) τ₀ := by
  let _ : Finite (OrbitG0 M 𝔫 c₀) := inferInstance
  let _ : Fintype (JoinIdx M 𝔫 c₀) := Fintype.ofFinite _
  refine holomorphicAt_of_isClosedImmersion_pi M.ιO (Z0JoinGlob M 𝔫 c₀ c_q g_q).incl
    (fun _ ↦ Over.w _) fun i ↦ ?_
  let γ := joinMat M 𝔫 c₀ g_q i
  have hγ : γ ∈ GL2Plus F := joinMat_mem_GL2Plus M 𝔫 c₀ hg i
  let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
    fun z w ↦ ((γ • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
  have hcomp : (fun z : InfinitePlace F → ℂ ↦
      ((Z0JoinGlob M 𝔫 c₀ c_q g_q).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left ≫
        ((Z0JoinGlob M 𝔫 c₀ c_q g_q).incl ≫ Pi.π _ i).left) =
      (fun τ : InfinitePlace F → ℂ ↦
        ((M.C0_aug (joinClass c₀ c_q i)).point (fun w ↦ UpperHalfPlane.ofComplex (τ w))).left) ∘ mob := by
    funext z; rw [← Over.comp_left]
    change ((Z0JoinGlob M 𝔫 c₀ c_q g_q).point _ ≫ (Z0JoinGlob M 𝔫 c₀ c_q g_q).proj i).left = _
    rw [ReducedClosure.point_comp_proj]
    dsimp only [joinZ0Pts, Function.comp_apply, mob]
    congr 2; funext w
    exact (UpperHalfPlane.ofComplex_apply_of_im_pos
      ((γ • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos).symm
  rw [hcomp]
  have hmem : mob τ₀ ∈ halfSpaceSet F := fun w ↦
    ((γ • fun v ↦ UpperHalfPlane.ofComplex (τ₀ v) : HilbertHalfSpace F) w).im_pos
  exact (holomorphicAt_rmAugNullClosure_point (M.C0_aug (joinClass c₀ c_q i)) hmem).comp (g := mob)
    (analyticAt_gl2Plus_mobius hγ hτ₀)

private lemma holomorphicAt_CJoinGlob (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) {g_q : GL (Fin 2) F} (hg : g_q ∈ GL2Plus F)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    HolomorphicAt
      (fun z : InfinitePlace F → ℂ ↦
        ((CJoinGlob M 𝔫 c₀ c_q g_q).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left) τ₀ := by
  let _ : Finite (OrbitG0 M 𝔫 c₀) := inferInstance
  let _ : Fintype (JoinIdx M 𝔫 c₀) := Fintype.ofFinite _
  refine holomorphicAt_of_isClosedImmersion_pi M.ιO (CJoinGlob M 𝔫 c₀ c_q g_q).incl
    (fun _ ↦ Over.w _) fun i ↦ ?_
  let γ := joinMat M 𝔫 c₀ g_q i
  have hγ : γ ∈ GL2Plus F := joinMat_mem_GL2Plus M 𝔫 c₀ hg i
  let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
    fun z w ↦ ((γ • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
  have hcomp : (fun z : InfinitePlace F → ℂ ↦
      ((CJoinGlob M 𝔫 c₀ c_q g_q).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left ≫
        ((CJoinGlob M 𝔫 c₀ c_q g_q).incl ≫ Pi.π _ i).left) =
      (fun τ : InfinitePlace F → ℂ ↦
        ((M.C_aug (joinClass c₀ c_q i)).point (fun w ↦ UpperHalfPlane.ofComplex (τ w))).left) ∘ mob := by
    funext z; rw [← Over.comp_left]
    change ((CJoinGlob M 𝔫 c₀ c_q g_q).point _ ≫ (CJoinGlob M 𝔫 c₀ c_q g_q).proj i).left = _
    rw [ReducedClosure.point_comp_proj]
    dsimp only [joinCPts, Function.comp_apply, mob]
    congr 2; funext w
    exact (UpperHalfPlane.ofComplex_apply_of_im_pos
      ((γ • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos).symm
  rw [hcomp]
  have hmem : mob τ₀ ∈ halfSpaceSet F := fun w ↦
    ((γ • fun v ↦ UpperHalfPlane.ofComplex (τ₀ v) : HilbertHalfSpace F) w).im_pos
  exact (holomorphicAt_rmAugLevelClosure_point M (joinClass c₀ c_q i) hmem).comp (g := mob)
    (analyticAt_gl2Plus_mobius hγ hτ₀)

private lemma exists_generic_reducedClosure (M : S7CommonGlobalModels P p m_aux hpm)
    {I : Type} [Fintype I] {Y : I → Over (Spec (CommRingCat.of M.OGlob))}
    (pts : (i : I) → HilbertHalfSpace F → (Over.mk (Spec.map (CommRingCat.ofHom M.ιO)) ⟶ Y i))
    (R : ReducedClosure pts) (hprop : IsProper R.scheme.hom)
    (hhol : ∀ {τ₀ : InfinitePlace F → ℂ}, τ₀ ∈ halfSpaceSet F →
      HolomorphicAt (fun z : InfinitePlace F → ℂ ↦
        (R.point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left) τ₀) :
    ∃ τ₀ : HilbertHalfSpace F,
      (∀ τ : HilbertHalfSpace F,
        (R.point τ₀).left (IsLocalRing.closedPoint ℂ) ⤳
          (R.point τ).left (IsLocalRing.closedPoint ℂ)) ∧
      IsDenseFamily (fun _ : Unit ↦ (R.point τ₀).left) := by
  have : LocallyOfFiniteType R.scheme.hom := inferInstance
  have : Countable M.OGlob := M.countable_OGlob
  obtain ⟨b, -, hb⟩ := Variety.exists_generic_member R.scheme.hom
    isOpen_halfSpaceSet isConnected_halfSpaceSet fun _ hτ ↦ hhol hτ
  let τ₀ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (b w)
  have h_spec (τ : HilbertHalfSpace F) :
      (R.point τ₀).left (IsLocalRing.closedPoint ℂ) ⤳
        (R.point τ).left (IsLocalRing.closedPoint ℂ) := by
    have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
    simpa only [τ₀, hτ_eq] using hb (fun w ↦ (τ w : ℂ)) (fun w ↦ (τ w).im_pos)
  exact ⟨τ₀, h_spec, R.isSeparatingFamily.2.of_specializes fun τ ↦ ⟨(), h_spec τ⟩⟩

private lemma isIntegral_reducedClosure_of_dense {O : Type} [CommRing O] {ιC : O →+* ℂ}
    {I T : Type} [Fintype I] {Y : I → Over (Spec (CommRingCat.of O))}
    {pts : (i : I) → T → (Over.mk (Spec.map (CommRingCat.ofHom ιC)) ⟶ Y i)}
    (R : ReducedClosure pts) {t₀ : T}
    (hdense : IsDenseFamily (fun _ : Unit ↦ (R.point t₀).left)) :
    AlgebraicGeometry.IsIntegral R.scheme.left := by
  have : IrreducibleSpace R.scheme.left := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← hdense.closure_range]
    have h_rng : Set.range (fun _ : Unit ↦ (R.point t₀).left (IsLocalRing.closedPoint ℂ)) =
        {(R.point t₀).left (IsLocalRing.closedPoint ℂ)} := by ext x; simp
    rw [h_rng]; exact isIrreducible_singleton.closure
  have : IsReduced R.scheme.left := R.isSeparatingFamily.1
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem exists_generic_Z0JoinGlob (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) {g_q : GL (Fin 2) F} (hg : g_q ∈ GL2Plus F) :
    ∃ τ₀ : HilbertHalfSpace F,
      (∀ τ : HilbertHalfSpace F,
        ((Z0JoinGlob M 𝔫 c₀ c_q g_q).point τ₀).left (IsLocalRing.closedPoint ℂ) ⤳
          ((Z0JoinGlob M 𝔫 c₀ c_q g_q).point τ).left (IsLocalRing.closedPoint ℂ)) ∧
      IsDenseFamily (fun _ : Unit ↦ ((Z0JoinGlob M 𝔫 c₀ c_q g_q).point τ₀).left) := by
  let _ : Finite (OrbitG0 M 𝔫 c₀) := inferInstance
  let _ : Fintype (JoinIdx M 𝔫 c₀) := Fintype.ofFinite _
  exact exists_generic_reducedClosure M (joinZ0Pts M 𝔫 c₀ c_q g_q) (Z0JoinGlob M 𝔫 c₀ c_q g_q)
    (isProper_Z0JoinGlob M 𝔫 c₀ c_q g_q) (fun hτ ↦ holomorphicAt_Z0JoinGlob M 𝔫 c₀ c_q hg hτ)

theorem exists_generic_CJoinGlob (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) {g_q : GL (Fin 2) F} (hg : g_q ∈ GL2Plus F) :
    ∃ τ₀ : HilbertHalfSpace F,
      (∀ τ : HilbertHalfSpace F,
        ((CJoinGlob M 𝔫 c₀ c_q g_q).point τ₀).left (IsLocalRing.closedPoint ℂ) ⤳
          ((CJoinGlob M 𝔫 c₀ c_q g_q).point τ).left (IsLocalRing.closedPoint ℂ)) ∧
      IsDenseFamily (fun _ : Unit ↦ ((CJoinGlob M 𝔫 c₀ c_q g_q).point τ₀).left) := by
  let _ : Finite (OrbitG0 M 𝔫 c₀) := inferInstance
  let _ : Fintype (JoinIdx M 𝔫 c₀) := Fintype.ofFinite _
  exact exists_generic_reducedClosure M (joinCPts M 𝔫 c₀ c_q g_q) (CJoinGlob M 𝔫 c₀ c_q g_q)
    (isProper_CJoinGlob M 𝔫 c₀ c_q g_q) (fun hτ ↦ holomorphicAt_CJoinGlob M 𝔫 c₀ c_q hg hτ)

theorem isIntegral_Z0JoinGlob (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) {g_q : GL (Fin 2) F} (hg : g_q ∈ GL2Plus F) :
    AlgebraicGeometry.IsIntegral (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.left :=
  let _ : Finite (OrbitG0 M 𝔫 c₀) := inferInstance
  let _ : Fintype (JoinIdx M 𝔫 c₀) := Fintype.ofFinite _
  isIntegral_reducedClosure_of_dense (Z0JoinGlob M 𝔫 c₀ c_q g_q)
    (exists_generic_Z0JoinGlob M 𝔫 c₀ c_q hg).choose_spec.2

theorem isIntegral_CJoinGlob (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) {g_q : GL (Fin 2) F} (hg : g_q ∈ GL2Plus F) :
    AlgebraicGeometry.IsIntegral (CJoinGlob M 𝔫 c₀ c_q g_q).scheme.left :=
  let _ : Finite (OrbitG0 M 𝔫 c₀) := inferInstance
  let _ : Fintype (JoinIdx M 𝔫 c₀) := Fintype.ofFinite _
  isIntegral_reducedClosure_of_dense (CJoinGlob M 𝔫 c₀ c_q g_q)
    (exists_generic_CJoinGlob M 𝔫 c₀ c_q hg).choose_spec.2

lemma exists_cJoinToZ0 (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) :
    ∃ π : (CJoinGlob M 𝔫 c₀ c_q g_q).scheme ⟶ (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme,
      (∀ i : JoinIdx M 𝔫 c₀,
        π ≫ (Z0JoinGlob M 𝔫 c₀ c_q g_q).proj i =
          (CJoinGlob M 𝔫 c₀ c_q g_q).proj i ≫ rmAugProjNull (M.C_aug (joinClass c₀ c_q i))) ∧
      ∀ τ : HilbertHalfSpace F,
        (CJoinGlob M 𝔫 c₀ c_q g_q).point τ ≫ π = (Z0JoinGlob M 𝔫 c₀ c_q g_q).point τ :=
  (Z0JoinGlob M 𝔫 c₀ c_q g_q).exists_lift id
    (fun i ↦ (CJoinGlob M 𝔫 c₀ c_q g_q).proj i ≫ rmAugProjNull (M.C_aug (joinClass c₀ c_q i)))
    fun τ i ↦ by
      rw [← Category.assoc, ReducedClosure.point_comp_proj]
      exact rmAugProjNull_comp_point (M.C_aug (joinClass c₀ c_q i)) _

/-- Comparison morphism `CJoinGlob ⟶ Z0JoinGlob` over `Spec M.OGlob`. -/
def cJoinToZ0 (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) :
    (CJoinGlob M 𝔫 c₀ c_q g_q).scheme ⟶ (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme :=
  (exists_cJoinToZ0 M 𝔫 c₀ c_q g_q).choose

theorem cJoinToZ0_proj (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) (i : JoinIdx M 𝔫 c₀) :
    cJoinToZ0 M 𝔫 c₀ c_q g_q ≫ (Z0JoinGlob M 𝔫 c₀ c_q g_q).proj i =
      (CJoinGlob M 𝔫 c₀ c_q g_q).proj i ≫ rmAugProjNull (M.C_aug (joinClass c₀ c_q i)) :=
  (exists_cJoinToZ0 M 𝔫 c₀ c_q g_q).choose_spec.1 i

theorem cJoinToZ0_point (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) (τ : HilbertHalfSpace F) :
    (CJoinGlob M 𝔫 c₀ c_q g_q).point τ ≫ cJoinToZ0 M 𝔫 c₀ c_q g_q =
      (Z0JoinGlob M 𝔫 c₀ c_q g_q).point τ :=
  (exists_cJoinToZ0 M 𝔫 c₀ c_q g_q).choose_spec.2 τ

theorem surjective_cJoinToZ0 (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) :
    Function.Surjective (cJoinToZ0 M 𝔫 c₀ c_q g_q).left := by
  have : IsProper (CJoinGlob M 𝔫 c₀ c_q g_q).scheme.hom := isProper_CJoinGlob M 𝔫 c₀ c_q g_q
  have : IsProper (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.hom := isProper_Z0JoinGlob M 𝔫 c₀ c_q g_q
  have hpr : IsProper (cJoinToZ0 M 𝔫 c₀ c_q g_q).left := by
    have hcomp : IsProper ((cJoinToZ0 M 𝔫 c₀ c_q g_q).left ≫ (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.hom) := by
      rwa [Over.w (cJoinToZ0 M 𝔫 c₀ c_q g_q)]
    exact IsProper.of_comp (cJoinToZ0 M 𝔫 c₀ c_q g_q).left (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.hom
  have hdom : IsDominant (cJoinToZ0 M 𝔫 c₀ c_q g_q).left := by
    refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset (closure_mono ?_)
      (Z0JoinGlob M 𝔫 c₀ c_q g_q).isSeparatingFamily.2.closure_range)⟩
    rintro _ ⟨τ, rfl⟩
    let pt : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
    exact ⟨((CJoinGlob M 𝔫 c₀ c_q g_q).point τ).left pt, by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, cJoinToZ0_point]⟩
  have hcl : IsClosed (Set.range (cJoinToZ0 M 𝔫 c₀ c_q g_q).left) :=
    (Scheme.Hom.isClosedMap (cJoinToZ0 M 𝔫 c₀ c_q g_q).left).isClosed_range
  rw [← Set.range_eq_univ, ← hcl.closure_eq]
  exact hdom.denseRange.closure_range

/-- **WEmpty Cusp Dichotomy on `Z0JoinGlob`:** if any factor `j₁` misses `rmAugCuspLocus`,
then EVERY factor `j₀` misses `rmAugCuspLocus`. -/
theorem forall_not_mem_cuspLocus_Z0JoinGlob (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ c_q : NarrowClassGroup F) {g_q : GL (Fin 2) F} (hg : g_q ∈ GL2Plus F)
    (z : (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.left) (j₁ : JoinIdx M 𝔫 c₀)
    (h₁ : ((Z0JoinGlob M 𝔫 c₀ c_q g_q).proj j₁).left z ∉
      rmAugCuspLocus (M.C0_aug (joinClass c₀ c_q j₁)))
    (j₀ : JoinIdx M 𝔫 c₀) :
    ((Z0JoinGlob M 𝔫 c₀ c_q g_q).proj j₀).left z ∉
      rmAugCuspLocus (M.C0_aug (joinClass c₀ c_q j₀)) := by
  obtain ⟨y, hy⟩ := surjective_cJoinToZ0 M 𝔫 c₀ c_q g_q z
  obtain ⟨τ₀, -, hdense⟩ := exists_generic_CJoinGlob M 𝔫 c₀ c_q hg
  have : IsProper (CJoinGlob M 𝔫 c₀ c_q g_q).scheme.hom := isProper_CJoinGlob M 𝔫 c₀ c_q g_q
  have : LocallyOfFiniteType (CJoinGlob M 𝔫 c₀ c_q g_q).scheme.hom := inferInstance
  have hdom (i : JoinIdx M 𝔫 c₀) :
      IsDominant ((CJoinGlob M 𝔫 c₀ c_q g_q).proj i).left := by
    refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset (closure_mono ?_)
      (M.C_aug (joinClass c₀ c_q i)).isSeparatingFamily.2.closure_range)⟩
    rintro _ ⟨τ, rfl⟩
    let γ := joinMat M 𝔫 c₀ g_q i
    let pt : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
    refine ⟨((CJoinGlob M 𝔫 c₀ c_q g_q).point (γ⁻¹ • τ)).left pt, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ReducedClosure.point_comp_proj]
    change ((M.C_aug (joinClass c₀ c_q i)).point (γ • (γ⁻¹ • τ))).left pt = _
    rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
  have hnot1 : (rmAugProjNull (M.C_aug (joinClass c₀ c_q j₁))).left
      (((CJoinGlob M 𝔫 c₀ c_q g_q).proj j₁).left y) ∉
      rmAugCuspLocus (M.C0_aug (joinClass c₀ c_q j₁)) := by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ← cJoinToZ0_proj, Over.comp_left,
      Scheme.Hom.comp_apply, hy]
    exact h₁
  have hnot0 := forall_not_mem_cuspLocus_of_exists M
    (CJoinGlob M 𝔫 c₀ c_q g_q).scheme.hom hdense (joinClass c₀ c_q) (joinMat M 𝔫 c₀ g_q)
    (joinMat_mem_GL2Plus M 𝔫 c₀ hg) τ₀ (fun i ↦ ((CJoinGlob M 𝔫 c₀ c_q g_q).proj i).left)
    (fun i ↦ by rw [← Over.comp_left, ReducedClosure.point_comp_proj]; rfl)
    hdom y j₁ hnot1 j₀
  rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, ← cJoinToZ0_proj, Over.comp_left,
    Scheme.Hom.comp_apply, hy] at hnot0

end JoinClosures

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
