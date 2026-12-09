module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.GlobalCyclotomicSetup
public import Lib.HilbertModularForms.Geometry.Engine.MinCompactData
public import Lib.HilbertModularForms.Geometry.Engine.RMTateLevelQSeries
public import Lib.HilbertModularForms.Silliman.Rationality.AugThetaForms
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.LevelSepForms
public import Lib.HilbertModularForms.Geometry.Engine.RMCutOutComplex
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.RingTheory.Henselian.Basic

/-!
# Extended Augmented Theta-Null Closure `RMExtNullClosure`

Constructs the unconditional projective closure `C_ext := RMExtNullClosure` over any
`O →+* ℂ` using the `C0_aug` coordinates `(T_aug)` plus weight-`W₀ = 2 · 2^g` powers
`(rmThetaAb e 4 u₀ u₁)^{4 · 2^g}` at level `N₂ = 8 · 2^g · |discr F| · absNorm 𝔫`, and proves
properness, holomorphicity, and integrality.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField NumberField.InfinitePlace
  Over Submodule TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.Ring
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.GAGA Lib.HilbertModularForms.Geometry.RMModuli
  New New.LineBundle New.ProjSpace New.Variety New.Variety.ThetaNull
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section ExtClosure

/-- Unconditional parameters on component `cl` for `C_ext`: odd polarization choice `e`,
odd padding `r ≥ 3`, cut degree `i` (`r' = r^i * r`), and auxiliary even level `N₂ ≠ 0`. -/
structure ExtParams {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F) : Type where
  p0 : ℕ
  hp0 : p0.Prime
  e : F
  he : IsOddPolChoice (P.t cl) p0 e
  r : ℕ
  hr : Odd r
  hr3 : 3 ≤ r
  hpad : RMHasPadding F r 1
  i : ℕ
  h_deg : IsCutDegree (RMLevelIndex (P.t cl) e (r * r * 1)) i r (rmThetaRank (P.t cl) e 1 r)
  [instFinBase : Fintype (RMLevelIndex (P.t cl) e (r * r * 1))]
  [instFinCut : Fintype (RMLevelIndex (P.t cl) e (r ^ i * (r * r * 1)))]

/-- Even auxiliary level `N₂ := 64 * 2^g * |discr F| * absNorm 𝔫` eliminating the `4 ∣ 𝔫` gap. -/
def extEvenLevel (F : Type) [Field F] [NumberField F] (𝔫 : (Ideal (𝓞 F))⁰) : ℕ :=
  64 * 2 ^ Module.finrank ℚ F * (NumberField.discr F).natAbs * Ideal.absNorm 𝔫.1

lemma extEvenLevel_ne_zero (F : Type) [Field F] [NumberField F] (𝔫 : (Ideal (𝓞 F))⁰) :
    extEvenLevel F 𝔫 ≠ 0 := by
  have h1 : Ideal.absNorm 𝔫.1 ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr (by
    simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)
  have h2 : (NumberField.discr F).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F)
  have h3 : 2 ^ Module.finrank ℚ F ≠ 0 := pow_ne_zero _ two_ne_zero
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h3) h2) h1

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Unconditional constructor for `ExtParams P 𝔫 cl`. -/
noncomputable def mkExtParams (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (cl : NarrowClassGroup F) : ExtParams P 𝔫 cl := by
  classical
  let ex_e := exists_oddPolChoice (P.t cl) 2 Nat.prime_two
  let ex_r := exists_rmHasPadding_coprime (F := F) two_ne_zero (1 : 𝓞 F)
  have hr : Odd ex_r.choose := Nat.odd_iff.mpr <| by
    have h2 : Nat.Coprime ex_r.choose 2 :=
      ex_r.choose_spec.2.1.coprime_dvd_right (dvd_mul_right 2 2)
    have hnd : ¬ 2 ∣ ex_r.choose := fun h ↦
      absurd (Nat.dvd_gcd h dvd_rfl) (by rw [h2.gcd_eq_one]; norm_num)
    omega
  let τ_std : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
  let ex_i := exists_isCutDegree_rmThetaRank (P.t cl) ex_e.choose_spec odd_one hr τ_std
  have hN0 : ex_r.choose * ex_r.choose * 1 ≠ 0 := by have := ex_r.choose_spec.1; positivity
  have hN20 : ex_r.choose ^ ex_i.choose * (ex_r.choose * ex_r.choose * 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by have := ex_r.choose_spec.1; omega)) hN0
  letI : Finite (RMLevelIndex (P.t cl) ex_e.choose (ex_r.choose * ex_r.choose * 1)) :=
    finite_rmLevelIndex (P.t cl) ex_e.choose_spec hN0
  letI : Finite (RMLevelIndex (P.t cl) ex_e.choose
      (ex_r.choose ^ ex_i.choose * (ex_r.choose * ex_r.choose * 1))) :=
    finite_rmLevelIndex (P.t cl) ex_e.choose_spec hN20
  exact
    { p0 := 2
      hp0 := Nat.prime_two
      e := ex_e.choose
      he := ex_e.choose_spec
      r := ex_r.choose
      hr := hr
      hr3 := ex_r.choose_spec.1
      hpad := ex_r.choose_spec.2.2
      i := ex_i.choose
      h_deg := ex_i.choose_spec
      instFinBase := Fintype.ofFinite _
      instFinCut := Fintype.ofFinite _ }

variable {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

def ExtParams.r' (ep : ExtParams P 𝔫 cl) : ℕ := ep.r ^ ep.i * ep.r

lemma ExtParams.hr' (ep : ExtParams P 𝔫 cl) : Odd ep.r' :=
  (ep.hr.pow).mul ep.hr

lemma ExtParams.hr1' (ep : ExtParams P 𝔫 cl) : 1 < ep.r' := by
  have hr1 : 1 < ep.r := by have := ep.hr3; omega
  have hp : 1 ≤ ep.r ^ ep.i := Nat.one_le_pow _ _ (by omega)
  dsimp [ExtParams.r']
  nlinarith

/-- Pair `(s, ω)` indexing a level theta constant `rmLevelAbFun` at `(n = 1, r = ep.r, i = ep.i)`. -/
abbrev ExtLevelPair (ep : ExtParams P 𝔫 cl) : Type :=
  RMLevelIndex (P.t cl) ep.e (ep.r * ep.r * 1) ×
    RMLevelIndex (P.t cl) ep.e (ep.r ^ ep.i * (ep.r * ep.r * 1))

/-- Index type of `C_ext`: `C0_aug` coordinates, level-`N₂` `θ^N` coordinates, and level-ratio
orbit-separation coordinates. -/
abbrev ExtIndex (ep : ExtParams P 𝔫 cl) : Type :=
  (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1) ⊕ Unit) ⊕
    (RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫) ⊕ (ExtLevelPair ep × ExtLevelPair ep))

lemma ExtParams.hr2n_ne_zero (ep : ExtParams P 𝔫 cl) : ep.r' * ep.r' * 1 ≠ 0 :=
  mul_ne_zero (mul_ne_zero ep.hr'.pos.ne' ep.hr'.pos.ne') one_ne_zero

instance ExtParams.instFiniteAug (ep : ExtParams P 𝔫 cl) :
    Finite (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) :=
  finite_rmLevelIndex (P.t cl) ep.he ep.hr2n_ne_zero

instance ExtParams.instFiniteEven (ep : ExtParams P 𝔫 cl) :
    Finite (RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) :=
  finite_rmLevelIndex (P.t cl) ep.he (extEvenLevel_ne_zero F 𝔫)

instance ExtParams.instFiniteLevelPair (ep : ExtParams P 𝔫 cl) : Finite (ExtLevelPair ep) := by
  have hr2 : ep.r * ep.r * 1 ≠ 0 := mul_ne_zero (mul_ne_zero ep.hr.pos.ne' ep.hr.pos.ne') one_ne_zero
  have hrc : ep.r ^ ep.i * (ep.r * ep.r * 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ep.hr.pos.ne') hr2
  have := finite_rmLevelIndex (P.t cl) ep.he hr2
  have := finite_rmLevelIndex (P.t cl) ep.he hrc
  infer_instance

instance ExtParams.instFiniteExt (ep : ExtParams P 𝔫 cl) : Finite (ExtIndex ep) :=
  inferInstance

/-- Weight-`2 · 2^g` extended theta-null coordinate tuple on `ℍ^F`. -/
def rmExtNullCoords (ep : ExtParams P 𝔫 cl) (τ : HilbertHalfSpace F) : ExtIndex ep → ℂ
  | Sum.inl j => rmAugNullCoords (P.t cl) ep.e 1 ep.r' τ j
  | Sum.inr (Sum.inl s) =>
      (rmThetaAb ep.e 4 (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
        (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s) τ) ^ (4 * 2 ^ Module.finrank ℚ F)
  | Sum.inr (Sum.inr p) =>
      (rmLevelRatioForm (P.t cl) ep.he odd_one ep.r ep.i p.1 p.2).1 τ

theorem exists_rmExtNullCoordPoint (ep : ExtParams P 𝔫 cl)
    {O : Type} [CommRing O] (ι : O →+* ℂ) (τ : HilbertHalfSpace F) :
    ∃ s : Spec (.of ℂ) ⟶ ProjSpace (ExtIndex ep) ⨯ Spec (.of O),
      s ≫ prod.snd = Spec.map (CommRingCat.ofHom ι) ∧
      ((ProjSpace.hyperplaneBundle (ExtIndex ep)).pull prod.fst).IsHomogeneousCoords
        s (rmExtNullCoords ep τ) :=
  have hnz := exists_rmLevelThetaCoord_apply_ne_zero (P.t cl) ep.he odd_one ep.hr' τ ep.hr1' 0
  have hpow : rmExtNullCoords ep τ (Sum.inl (Sum.inl (Classical.choose hnz))) ≠ 0 :=
    pow_ne_zero _ (Classical.choose_spec hnz)
  ProjSpace.exists_isHomogeneousCoords
    (v := rmExtNullCoords ep τ) (Spec.map (CommRingCat.ofHom ι)) hpow.isUnit

/-- Complex point in `ProjSpace (ExtIndex ep) ⨯ Spec O` with coordinates `rmExtNullCoords ep τ`. -/
def rmExtNullCoordPoint (ep : ExtParams P 𝔫 cl)
    {O : Type} [CommRing O] (ι : O →+* ℂ) (τ : HilbertHalfSpace F) :
    Over.mk (Spec.map (CommRingCat.ofHom ι)) ⟶
      Over.mk (prod.snd : ProjSpace (ExtIndex ep) ⨯ Spec (.of O) ⟶ Spec (.of O)) :=
  Over.homMk (Classical.choose (exists_rmExtNullCoordPoint ep ι τ))
    (Classical.choose_spec (exists_rmExtNullCoordPoint ep ι τ)).1

theorem rmExtNullCoordPoint_isHomogeneousCoords (ep : ExtParams P 𝔫 cl)
    {O : Type} [CommRing O] (ι : O →+* ℂ) (τ : HilbertHalfSpace F) :
    ((ProjSpace.hyperplaneBundle (ExtIndex ep)).pull prod.fst).IsHomogeneousCoords
      (rmExtNullCoordPoint ep ι τ).left (rmExtNullCoords ep τ) :=
  (Classical.choose_spec (exists_rmExtNullCoordPoint ep ι τ)).2

/-- Extended augmented theta-null projective closure `C_ext ⊆ ℙ^{ExtIndex ep} × Spec O`. -/
abbrev RMExtNullClosure (ep : ExtParams P 𝔫 cl) {O : Type} [CommRing O] (ι : O →+* ℂ) : Type 1 :=
  ThetaNullClosure (fun (_ : Unit) τ ↦ rmExtNullCoordPoint ep ι τ)

theorem isClosedImmersion_rmExtNullClosure_proj {ep : ExtParams P 𝔫 cl}
    {O : Type} [CommRing O] {ι : O →+* ℂ} (C_ext : RMExtNullClosure ep ι) :
    IsClosedImmersion (C_ext.proj ()).left := by
  let Z : Unit → Over (Spec (CommRingCat.of O)) := fun _ ↦
    Over.mk (prod.snd : ProjSpace (ExtIndex ep) ⨯ Spec (.of O) ⟶ Spec (.of O))
  let u : ∏ᶜ Z ⟶ Z () := Pi.π Z ()
  have : IsIso u := ⟨⟨Pi.lift fun _ ↦ 𝟙 (Z ()), Pi.hom_ext _ _ fun _ ↦ by simp [u], by simp [u]⟩⟩
  change IsClosedImmersion (C_ext.incl.left ≫ u.left); infer_instance

theorem isProper_rmExtNullClosure {ep : ExtParams P 𝔫 cl}
    {O : Type} [CommRing O] {ι : O →+* ℂ} (C_ext : RMExtNullClosure ep ι) :
    IsProper C_ext.scheme.hom := by
  have : Finite (ExtIndex ep) := ep.instFiniteExt
  have : IsClosedImmersion (C_ext.proj ()).left := isClosedImmersion_rmExtNullClosure_proj C_ext
  rw [← (C_ext.proj ()).w]
  exact MorphismProperty.comp_mem @IsProper _ _ inferInstance isProjEmbedding_projSpace.isProper

theorem holomorphicAt_rmExtNullClosure_point {ep : ExtParams P 𝔫 cl}
    {O : Type} [CommRing O] {ι : O →+* ℂ} (C_ext : RMExtNullClosure ep ι)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    HolomorphicAt
      (fun τ : InfinitePlace F → ℂ ↦ (C_ext.point (fun w ↦ UpperHalfPlane.ofComplex (τ w))).left)
      τ₀ := by
  have : Finite (ExtIndex ep) := ep.instFiniteExt
  have : IsClosedImmersion (C_ext.proj ()).left := isClosedImmersion_rmExtNullClosure_proj C_ext
  let N := ((ProjSpace.hyperplaneBundle (ExtIndex ep)).pull prod.fst).pull (C_ext.proj ()).left
  have hN : N.IsProjEmbedding C_ext.scheme.hom :=
    { isLinearSystem := isProjEmbedding_projSpace.isLinearSystem.pull (C_ext.proj ()).left
      isProper := isProper_rmExtNullClosure C_ext
      eq_of_transition_eq {i A a b} ha hb h_coord h_base := by
        refine (cancel_mono (C_ext.proj ()).left).1 ?_
        have hw : (C_ext.proj ()).left ≫
            (prod.snd : ProjSpace (ExtIndex ep) ⨯ Spec (.of O) ⟶ _) = C_ext.scheme.hom :=
          (C_ext.proj ()).w
        exact isProjEmbedding_projSpace.eq_of_transition_eq ha hb h_coord
          (by rw [Category.assoc, Category.assoc, hw, h_base]) }
  have h_an (j : ExtIndex ep) : AnalyticAt ℂ
      (fun τ : InfinitePlace F → ℂ ↦
        rmExtNullCoords ep (fun w ↦ UpperHalfPlane.ofComplex (τ w)) j) τ₀ := by
    have hAbAn (n : ℕ) (hn : n ≠ 0) (a b : F) : AnalyticAt ℂ
        (fun τ : InfinitePlace F → ℂ ↦
          rmThetaAb ep.e n a b (fun w ↦ UpperHalfPlane.ofComplex (τ w))) τ₀ := by
      have han := rmClassicalTheta_periodMap_analyticAt_tau ep.he.2.1 hn 1 a ![0, b] hτ₀
      have heq : (fun τ : InfinitePlace F → ℂ ↦
          let hτ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ w)
          rmClassicalTheta ep.e n hτ a (((1 : ℕ) : ℂ) • rmPeriodMap hτ ![0, b])) =
          fun τ : InfinitePlace F → ℂ ↦
            rmThetaAb ep.e n a b (fun w ↦ UpperHalfPlane.ofComplex (τ w)) := by
        ext τ; dsimp only [rmThetaAb]; congr 1; ext w; simp [rmPeriodMap]
      rwa [heq] at han
    rcases j with (s | ⟨⟩) | s | p
    · refine ((rmLevelThetaCoord_levelLift_scaled_analyticAt_tau (P.t cl) ep.he one_ne_zero
        (ep.r' * ep.r' * 1) 0 s hτ₀).pow (4 * 2 ^ Module.finrank ℚ F)).congr
        (Filter.Eventually.of_forall fun τ ↦ ?_)
      have hg : rmGaussFactor ep.e (ep.r' * ep.r')
          (fun w ↦ UpperHalfPlane.ofComplex (τ w)) 0 = 1 := by simp [rmGaussFactor]
      simp [rmExtNullCoords, rmAugNullCoords, rmLevelLift_zero, hg]
    · exact analyticAt_rmAugE0 (P.t cl) ep.he odd_one ep.hr' hτ₀
    · exact (hAbAn 4 (by norm_num) (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
        (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s)).pow _
    · exact (hAbAn 1 one_ne_zero (rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i p.1)
        (rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i p.1)).mul
        ((hAbAn 1 one_ne_zero (rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i p.2)
          (rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i p.2)).pow _)
  refine .of_isHomogeneousCoords hN h_an (Filter.Eventually.of_forall fun τ ↦ ?_) fun _ ↦ Over.w _
  rw [IsHomogeneousCoords.pull_iff, ← Over.comp_left, C_ext.point_comp_proj]
  exact rmExtNullCoordPoint_isHomogeneousCoords ep ι _

theorem isIntegral_rmExtNullClosure {ep : ExtParams P 𝔫 cl}
    {O : Type} [CommRing O] [Countable O] {ι : O →+* ℂ} (C_ext : RMExtNullClosure ep ι) :
    AlgebraicGeometry.IsIntegral C_ext.scheme.left := by
  have : IsProper C_ext.scheme.hom := isProper_rmExtNullClosure C_ext
  obtain ⟨b, -, hb⟩ := Variety.exists_generic_member C_ext.scheme.hom isOpen_halfSpaceSet
    isConnected_halfSpaceSet fun _ hτ ↦ holomorphicAt_rmExtNullClosure_point C_ext hτ
  let τ₀ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (b w)
  have h_spec (τ : HilbertHalfSpace F) :
      (C_ext.point τ₀).left (IsLocalRing.closedPoint ℂ) ⤳
        (C_ext.point τ).left (IsLocalRing.closedPoint ℂ) := by
    have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
    simpa only [τ₀, hτ_eq] using hb (fun w ↦ (τ w : ℂ)) (fun w ↦ (τ w).im_pos)
  have hdense : IsDenseFamily (fun _ : Unit ↦ (C_ext.point τ₀).left) :=
    C_ext.isSeparatingFamily.2.of_specializes fun τ ↦ ⟨(), h_spec τ⟩
  have : IrreducibleSpace C_ext.scheme.left := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← hdense.closure_range]
    have h_rng : Set.range (fun _ : Unit ↦ (C_ext.point τ₀).left (IsLocalRing.closedPoint ℂ)) =
        {(C_ext.point τ₀).left (IsLocalRing.closedPoint ℂ)} := by ext x; simp
    rw [h_rng]; exact isIrreducible_singleton.closure
  have : IsReduced C_ext.scheme.left := C_ext.isSeparatingFamily.1
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end ExtClosure

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
