module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelJoinChart
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelJoinProps
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.GoodReductionDischarge
import Lib.General.Geometry.DenseComplexPoints
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaDimension
import Lib.RingTheory.GenericArc.Completion
import Lib.RingTheory.GenericArc.DVR
import Lib.RingTheory.Jacobson.Int
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import TauCeti.FieldTheory.IsAlgClosed.Embedding
import TauCeti.RingTheory.Etale.IndEtale

/-!
# Joint Level Closure `C_join` and Cusp-Locus Lifting (`M2b`)
Constructs `C_join ⊆ MD.C_aug_big ×_{Spec O_big} MD.C_aug_r` and proves
`mem_rmAugCuspLocus_of_join_closed`.
-/
@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsLocalRing Limits NumberField Over Scheme
open TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open New New.LineBundle New.ProjSpace New.Variety New.Variety.ThetaNull
open scoped Cardinal NNReal nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

attribute [local instance] CategoryTheory.Functor.grpObjObj

section JoinCuspLift

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} {hpad : RMHasPadding F r 1} {i : ℕ}
  {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
  [Fintype (RMLevelIndex P e (r * r * n))] [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
  {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m}
  {hpD : ¬ p ∣ Nat.card (RMLevelIndex P e (r * r * n)) * M * m}
  [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
  {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD}
  {par : ThetaHigherLevelParams P he hn hr hr3 i p}
  {ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ}
  {hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r}

/-- Two-factor target `(MD.C_aug_big, MD.C_aug_r)` over `Spec O_big`. -/
def rmJoinLevelTarget (MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T) :
    Bool → Over (Spec (CommRingCat.of (JoinOBig MD)))
  | false => MD.C_aug_big.scheme | true => MD.C_aug_r.scheme
/-- Complex points `(MD.C_aug_big.point τ, MD.C_aug_r.point τ)` into `rmJoinLevelTarget MD`. -/
def rmJoinLevelPts (MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T) :
    (b : Bool) → HilbertHalfSpace F →
      let _ := MD.instNeZero_Mbig
      (Over.mk (Spec.map (CommRingCat.ofHom MD.B.ιO_big)) ⟶ rmJoinLevelTarget MD b)
  | false, τ => MD.C_aug_big.point τ | true, τ => MD.C_aug_r.point τ
/-- Joint augmented level closure `C_join ⊆ MD.C_aug_big ×_{Spec O_big} MD.C_aug_r`. -/
abbrev RMJoinLevelClosure (MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T) : Type 1 :=
  ReducedClosure (rmJoinLevelPts MD)
/-- First projection `C_join ⟶ MD.C_aug_big`. -/
def joinLevelProjBig {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C_j : RMJoinLevelClosure MD) : C_j.scheme ⟶ MD.C_aug_big.scheme := C_j.proj false
/-- Second projection `C_join ⟶ MD.C_aug_r`. -/
def joinLevelProjR {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C_j : RMJoinLevelClosure MD) : C_j.scheme ⟶ MD.C_aug_r.scheme := C_j.proj true

theorem isProper_joinLevel {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C_j : RMJoinLevelClosure MD) : IsProper C_j.scheme.hom := by
  let _ := MD.instFin_big_i; let MProp : MorphismProperty Scheme.{0} := @IsProper
  let Q : ObjectProperty (Over (Spec (.of (JoinOBig MD)))) := MorphismProperty.overObj MProp
  have : MProp.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : Q.IsClosedUnderIsomorphisms := inferInstanceAs <| (MProp.overObj (X := _)).IsClosedUnderIsomorphisms
  have : Q.IsClosedUnderLimitsOfShape (Discrete PEmpty.{1}) :=
    inferInstanceAs <| (MProp.overObj (X := _)).IsClosedUnderLimitsOfShape _
  have : Q.IsClosedUnderBinaryProducts := by
    refine .mk' ?_; rintro _ ⟨H, hH⟩
    have : HasLimit (Limits.pair (H.obj ⟨.left⟩) (H.obj ⟨.right⟩)) := Limits.hasLimit_of_iso (Limits.diagramIsoPair H)
    have h_mem := MorphismProperty.comp_mem @IsProper _ _
      (MorphismProperty.of_isPullback (Over.isPullback_of_binaryFan_isLimit _
        (Limits.limit.isLimit (Limits.pair (H.obj ⟨.left⟩) (H.obj ⟨.right⟩)))) (hH ⟨.left⟩)) (hH ⟨.right⟩)
    rw [Over.w] at h_mem
    exact Q.prop_of_iso (Limits.HasLimit.isoOfNatIso (Limits.diagramIsoPair H)).symm h_mem
  have : Q.IsClosedUnderFiniteProducts := .mk'
  have h_fac : ∀ b : Bool, IsProper (rmJoinLevelTarget MD b).hom
    | false => isProper_rmAugLevelClosure MD.C_aug_big | true => isProper_rmAugLevelClosure MD.C_aug_r
  rw [← C_j.incl.w]
  exact MorphismProperty.comp_mem @IsProper C_j.incl.left _ inferInstance (Q.prop_product h_fac)

private lemma exists_joinLevelToNull {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C_j : RMJoinLevelClosure MD) (C0_j : RMJoinNullClosure MD) :
    let _ := MD.instFin_big_i
    ∃ π : C_j.scheme ⟶ C0_j.scheme,
      π ≫ joinNullProjBig C0_j = joinLevelProjBig C_j ≫ rmAugProjNull MD.C_aug_big ∧
      π ≫ joinNullProjR C0_j = joinLevelProjR C_j ≫ rmAugProjNull MD.C_aug_r ∧
      IsProper π.left ∧ Function.Surjective π.left := by
  intro _; let _ := MD.instNeZero_Mbig
  let f : (b : Bool) → (C_j.scheme ⟶ rmJoinNullTarget MD b)
    | false => joinLevelProjBig C_j ≫ rmAugProjNull MD.C_aug_big
    | true => joinLevelProjR C_j ≫ rmAugProjNull MD.C_aug_r
  have hf (τ : HilbertHalfSpace F) (b : Bool) : C_j.point τ ≫ f b = rmJoinNullPts MD b τ := by
    cases b <;> dsimp only [f, rmJoinNullPts, rmJoinNullTarget]
    · have h1 : C_j.point τ ≫ joinLevelProjBig C_j = MD.C_aug_big.point τ := C_j.point_comp_proj τ false
      exact (Category.assoc _ _ _).symm.trans (by rw [h1]; exact rmAugProjNull_comp_point MD.C_aug_big τ)
    · have h1 : C_j.point τ ≫ joinLevelProjR C_j = MD.C_aug_r.point τ := C_j.point_comp_proj τ true
      exact (Category.assoc _ _ _).symm.trans (by rw [h1]; exact rmAugProjNull_comp_point MD.C_aug_r τ)
  obtain ⟨π, hπ, hπ_pt⟩ := C0_j.exists_lift id f hf
  have _ : IsProper C_j.scheme.hom := isProper_joinLevel C_j
  have _ : IsProper C0_j.scheme.hom := isProper_joinNull C0_j
  have hπ_prop : IsProper π.left := by
    have : IsProper (π.left ≫ C0_j.scheme.hom) := by rwa [Over.w π]
    exact IsProper.of_comp π.left C0_j.scheme.hom
  have hπ_dense : Dense (Set.range π.left) := by
    rw [dense_iff_closure_eq]
    refine Set.eq_univ_of_subset (closure_mono ?_) C0_j.isSeparatingFamily.2.closure_range
    rintro _ ⟨τ, rfl⟩
    let pt : Spec (.of ℂ) := closedPoint ℂ
    exact ⟨(C_j.point τ).left pt, by simpa [Scheme.Hom.comp_apply] using congrArg (· pt) (congrArg Over.Hom.left (hπ_pt τ))⟩
  have hπ_surj : Function.Surjective π.left := Set.range_eq_univ.mp <|
    (Scheme.Hom.isClosedMap π.left).isClosed_range.closure_eq.symm.trans (dense_iff_closure_eq.mp hπ_dense)
  exact ⟨π, hπ false, hπ true, hπ_prop, hπ_surj⟩

private lemma exists_generic_tau_join {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C_j : RMJoinLevelClosure MD) :
    ∃ τ₀ : HilbertHalfSpace F,
      (∀ τ : HilbertHalfSpace F, (C_j.point τ₀).left (closedPoint ℂ) ⤳ (C_j.point τ).left (closedPoint ℂ)) ∧
      IsDenseFamily (fun _ : Unit ↦ (C_j.point τ₀).left) := by
  let _ := MD.instNeZero_Mbig; let _ := MD.instFin_big; let _ := MD.instFin_big_i
  let _ : Countable (JoinOBig MD) := countable_cycAway _ _
  have _ : IsProper C_j.scheme.hom := isProper_joinLevel C_j
  let Z : Fin 4 → Over (Spec (.of (JoinOBig MD)))
    | ⟨0, _⟩ => MD.C_big.scheme | ⟨1, _⟩ => MD.C0_big.scheme
    | ⟨2, _⟩ => MD.C_r.scheme | ⟨3, _⟩ => MD.C0_r.scheme
  let pr : ∀ l : Fin 4, C_j.scheme ⟶ Z l
    | ⟨0, _⟩ => joinLevelProjBig C_j ≫ rmAugProj1 MD.C_aug_big
    | ⟨1, _⟩ => joinLevelProjBig C_j ≫ rmAugProjNull MD.C_aug_big
    | ⟨2, _⟩ => joinLevelProjR C_j ≫ rmAugProj1 MD.C_aug_r
    | ⟨3, _⟩ => joinLevelProjR C_j ≫ rmAugProjNull MD.C_aug_r
  have _ : ∀ l : Fin 4, HasProjEmbedding (Z l).hom := fun l ↦ by
    fin_cases l <;> rw [hasProjEmbedding_iff]
    · exact ⟨_, _, inferInstance, isProjEmbedding_pi_rmLevelCoordBundle P he hn par.hr_big_odd _ MD.i_big MD.B.ιO_big MD.C_big⟩
    · exact ⟨_, _, inferInstance, isProjEmbedding_rmAugC0Bundle MD.C0_big⟩
    · exact ⟨_, _, inferInstance, isProjEmbedding_pi_rmLevelCoordBundle P he hn hr _ i MD.B.ιO_big MD.C_r⟩
    · exact ⟨_, _, inferInstance, isProjEmbedding_rmAugC0Bundle MD.C0_r⟩
  have h_sep : ∀ {C : Over (Spec (.of (JoinOBig MD)))} {x y : C ⟶ C_j.scheme},
      (∀ l : Fin 4, x ≫ pr l = y ≫ pr l) → x = y := fun h ↦ by
    apply C_j.hom_ext; intro b; cases b
    · apply MD.C_aug_big.hom_ext; intro c; cases c
      · exact (Category.assoc _ _ _).trans ((h 0).trans (Category.assoc _ _ _).symm)
      · exact (Category.assoc _ _ _).trans ((h 1).trans (Category.assoc _ _ _).symm)
    · apply MD.C_aug_r.hom_ext; intro c; cases c
      · exact (Category.assoc _ _ _).trans ((h 2).trans (Category.assoc _ _ _).symm)
      · exact (Category.assoc _ _ _).trans ((h 3).trans (Category.assoc _ _ _).symm)
  have hhol (τ₀ : InfinitePlace F → ℂ) (hτ₀ : τ₀ ∈ halfSpaceSet F) :
      HolomorphicAt (fun τ : InfinitePlace F → ℂ ↦ (C_j.point (fun w ↦ UpperHalfPlane.ofComplex (τ w))).left) τ₀ := by
    refine New.HasGermAt.of_jointly_mono pr h_sep (fun l ↦ ?_) (fun _ ↦ Over.w _)
    let toH : (InfinitePlace F → ℂ) → HilbertHalfSpace F := fun τ w ↦ UpperHalfPlane.ofComplex (τ w)
    fin_cases l
    · have heq : (fun τ ↦ (C_j.point (toH τ)).left ≫ (pr 0).left) = fun τ ↦ (MD.C_big.point (toH τ)).left := funext fun τ ↦
        congrArg Over.Hom.left <| (Category.assoc _ _ _).symm.trans (by rw [show C_j.point (toH τ) ≫ joinLevelProjBig C_j = MD.C_aug_big.point (toH τ) from C_j.point_comp_proj _ false, rmAugProj1_comp_point])
      rw [heq]; exact holomorphicAt_rmLevelClosure_point P he hn par.hr_big_odd _ MD.i_big MD.B.ιO_big MD.C_big hτ₀
    · have heq : (fun τ ↦ (C_j.point (toH τ)).left ≫ (pr 1).left) = fun τ ↦ (MD.C0_big.point (toH τ)).left := funext fun τ ↦
        congrArg Over.Hom.left <| (Category.assoc _ _ _).symm.trans (by rw [show C_j.point (toH τ) ≫ joinLevelProjBig C_j = MD.C_aug_big.point (toH τ) from C_j.point_comp_proj _ false, rmAugProjNull_comp_point])
      rw [heq]; exact holomorphicAt_rmAugNullClosure_point MD.C0_big hτ₀
    · have heq : (fun τ ↦ (C_j.point (toH τ)).left ≫ (pr 2).left) = fun τ ↦ (MD.C_r.point (toH τ)).left := funext fun τ ↦
        congrArg Over.Hom.left <| (Category.assoc _ _ _).symm.trans (by rw [show C_j.point (toH τ) ≫ joinLevelProjR C_j = MD.C_aug_r.point (toH τ) from C_j.point_comp_proj _ true, rmAugProj1_comp_point])
      rw [heq]; exact holomorphicAt_rmLevelClosure_point P he hn hr _ i MD.B.ιO_big MD.C_r hτ₀
    · have heq : (fun τ ↦ (C_j.point (toH τ)).left ≫ (pr 3).left) = fun τ ↦ (MD.C0_r.point (toH τ)).left := funext fun τ ↦
        congrArg Over.Hom.left <| (Category.assoc _ _ _).symm.trans (by rw [show C_j.point (toH τ) ≫ joinLevelProjR C_j = MD.C_aug_r.point (toH τ) from C_j.point_comp_proj _ true, rmAugProjNull_comp_point])
      rw [heq]; exact holomorphicAt_rmAugNullClosure_point MD.C0_r hτ₀
  obtain ⟨b, -, hb⟩ := Variety.exists_generic_member C_j.scheme.hom isOpen_halfSpaceSet isConnected_halfSpaceSet hhol
  let τ₀ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (b w)
  have h_spec (τ : HilbertHalfSpace F) : (C_j.point τ₀).left (closedPoint ℂ) ⤳ (C_j.point τ).left (closedPoint ℂ) := by
    have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
    simpa only [τ₀, hτ_eq] using hb (fun w ↦ (τ w : ℂ)) (fun w ↦ (τ w).im_pos)
  exact ⟨τ₀, h_spec, C_j.isSeparatingFamily.2.of_specializes fun τ ↦ ⟨(), h_spec τ⟩⟩

private lemma rmArcGoodReduction_of_mem_U_ab {r' : ℕ} {hr' : Odd r'} {hr1' : 1 < r'} {i' : ℕ}
    [Finite (RMLevelIndex P e (r' ^ i' * (r' * r' * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr' hr1' i' ιO}
    (X : RMConcreteFamily P he hn hr' hr1' i' ιO C)
    {z₀ : C.scheme.left} (hz₀ : z₀ ∈ X.U_ab) (γ : RMGenericArc X z₀) :
    RMArcGoodReduction γ := by
  have h_mem (x : Spec (.of γ.V)) : γ.arc x ∈ Set.range X.U_ab.ι := by
    rw [X.U_ab.range_ι]
    exact ((IsLocalRing.specializes_closedPoint x).map γ.arc.continuous).mem_open X.U_ab.isOpen (γ.arc_closed.symm ▸ hz₀)
  let u : Spec (.of γ.V) ⟶ X.U_ab.toScheme := IsOpenImmersion.lift X.U_ab.ι γ.arc (by rintro _ ⟨x, rfl⟩; exact h_mem x)
  have hu : u ≫ X.U_ab.ι = γ.arc := IsOpenImmersion.lift_fac _ _ _
  have hcomp : Spec.algebraMap γ.V γ.E ≫ u = γ.genPoint := (cancel_mono X.U_ab.ι).1 (by
    rw [Category.assoc, hu]; exact (RMGenericArc.genPoint_comp_ι γ).symm)
  let 𝒜 := X.abelianScheme.baseChange u
  refine ⟨γ.V, inferInstance, inferInstance, inferInstance, inferInstance, Algebra.id γ.V,
    inferInstance, inferInstance, inferInstance, γ.E, inferInstance, inferInstance, inferInstance,
    Algebra.id γ.E, inferInstance, inferInstance, inferInstance, 𝒜, ⟨?_⟩⟩
  let _ : GrpObj X.A_U := X.abelianScheme.grpObj; let G0 : Grp (Over X.U_ab.toScheme) := Grp.mk X.A_U
  let g₁ := (Functor.mapGrpCompIso.symm ≪≫ Functor.mapGrpNatIso (Over.pullbackCompIsoOfEq hcomp)).app G0
  have hid : Spec.algebraMap γ.E γ.E ≫ γ.genPoint = γ.genPoint := by
    change Spec.map (𝟙 _) ≫ γ.genPoint = γ.genPoint; rw [Spec.map_id, Category.id_comp]
  let g₂ := (Functor.mapGrpCompIso.symm ≪≫ Functor.mapGrpNatIso (Over.pullbackCompIsoOfEq hid)).app G0
  let g := g₁ ≪≫ g₂.symm
  let e_raw : (𝒜.baseChange (Spec.algebraMap γ.V γ.E)).toOver ≅
      (Over.pullback (Spec.algebraMap γ.E γ.E)).obj γ.abelianVariety.toOver := (Grp.forget _).mapIso g
  have _ : IsMonHom e_raw.hom := g.hom.hom.isMonHom_hom
  let e_eq0 : (γ.abelianVariety.baseChange γ.E).toOver ≅
      (Over.pullback (Spec.algebraMap γ.E γ.E)).obj γ.abelianVariety.toOver :=
    eqToIso (γ.abelianVariety.baseChange_toOver γ.E)
  have _ : IsMonHom e_eq0.hom := ⟨γ.abelianVariety.baseChange_one γ.E, γ.abelianVariety.baseChange_mul γ.E⟩
  have hmon : IsMonHom (e_raw ≪≫ e_eq0.symm).hom := by
    change IsMonHom (e_raw.hom ≫ e_eq0.inv); infer_instance
  exact @AbelianScheme.isoMk _ _ _ (e_raw ≪≫ e_eq0.symm) hmon

private lemma val_nat_eq_one_of_isUnit' {v : Valuation ℂ ℝ≥0} {O : Type} [CommRing O]
    (f : CommRingCat.of O ⟶ CommRingCat.of v.valuationSubring) {d : ℕ} (hd : IsUnit (d : O)) : v d = 1 := by
  have hu : IsUnit (d : v.valuationSubring) := by simpa only [map_natCast] using hd.map f.hom
  refine le_antisymm hu.unit.1.2 ?_
  calc (1 : ℝ≥0) = v ((hu.unit : v.valuationSubring) : ℂ) * v ((hu.unit⁻¹ : v.valuationSubringˣ) : ℂ) := by
        rw [← map_mul, ← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Subring.coe_one, map_one]
    _ ≤ v d * 1 := mul_le_mul_of_nonneg_left (hu.unit⁻¹ : v.valuationSubringˣ).1.2 zero_le
    _ = v d := mul_one _

/-- **Main cusp-locus lifting theorem on `C0_join`:** every closed point `z₀ : C0_join` mapping into
`rmAugCuspLocus MD.C0_r` also maps into `rmAugCuspLocus MD.C0_big`. -/
theorem mem_rmAugCuspLocus_of_join_closed
    {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) {z₀ : C0_j.scheme.left}
    (hz₀ : IsClosed ({z₀} : Set C0_j.scheme.left))
    (hr_cusp : (joinNullProjR C0_j).left z₀ ∈ rmAugCuspLocus MD.C0_r) :
    let _ := MD.instFin_big
    (joinNullProjBig C0_j).left z₀ ∈ rmAugCuspLocus MD.C0_big := by
  intro _; let _ := MD.instNeZero_Mbig; let _ := MD.instFin_big_i
  let _ : Countable (JoinOBig MD) := countable_cycAway _ _
  have hftZ : @Algebra.FiniteType ℤ (JoinOBig MD) _ _ (Ring.toIntAlgebra _) := finiteType_int_cycAway_ringInt _ _
  obtain ⟨C_j⟩ := (inferInstance : Nonempty (RMJoinLevelClosure MD))
  obtain ⟨π, hπ_big, hπ_r, _, hπ_surj⟩ := exists_joinLevelToNull C_j C0_j
  have _ : IsProper C_j.scheme.hom := isProper_joinLevel C_j
  have _ : IsLocallyNoetherian C_j.scheme.left := LocallyOfFiniteType.isLocallyNoetherian C_j.scheme.hom
  obtain ⟨w₁, hw₁⟩ := hπ_surj z₀
  obtain ⟨w₀, hw₀_eq, hw₀_cl⟩ := @Lib.RingTheory.Jacobson.exists_isClosed_singleton_mem_of_locallyClosed _ _ _ hftZ
    C_j.scheme.hom _ _ (hz₀.preimage π.left.continuous).isLocallyClosed ⟨w₁, hw₁⟩
  have h_not_ab : (joinLevelProjBig C_j).left w₀ ∉ rmAugOpenAbelianLocus MD.X_big MD.C_aug_big := by
    intro hw_ab
    obtain ⟨τ_j, hτ_spec, hτ_dense⟩ := exists_generic_tau_join C_j
    let S_j := C_j.scheme.left; let η₀ : Spec (.of ℂ) ⟶ S_j := (C_j.point τ_j).left
    have h_sep : IsSeparatingFamily (fun _ : Unit ↦ η₀) := ⟨C_j.isSeparatingFamily.1, hτ_dense⟩
    have h_spec : η₀ (closedPoint ℂ) ⤳ w₀ := by
      simpa [Set.range_const, ← specializes_iff_mem_closure] using hτ_dense w₀
    let A : CommRingCat.{0} := S_j.presheaf.stalk w₀
    have _ : IsNoetherianRing A := inferInstance
    have _ : Finite (ResidueField A) :=
      @Lib.RingTheory.Jacobson.finite_stalk_residueField_of_isClosed_singleton _ _ _ hftZ C_j.scheme.hom _ _ hw₀_cl
    let θ_cat : A ⟶ .of ℂ := S_j.presheaf.stalkSpecializes h_spec ≫ stalkClosedPointTo η₀; let θ : A →+* ℂ := θ_cat.hom
    obtain ⟨U, hU, hw₀U, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : S_j.Opens)) (Set.mem_univ w₀)
    have hΓ_count : Countable Γ(S_j, U) := by
      obtain ⟨φ, hφ⟩ := Spec.map_surjective (hU.fromSpec ≫ C_j.scheme.hom)
      have hft : φ.hom.FiniteType := HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType).mp (hφ ▸ inferInstance)
      let _ : Algebra (JoinOBig MD) Γ(S_j, U) := φ.hom.toAlgebra
      obtain ⟨s, hs⟩ := (RingHom.finiteType_algebraMap.mp hft).out
      exact Cardinal.mk_le_aleph0_iff.mp ((Cardinal.mk_le_of_surjective
        (f := MvPolynomial.aeval (R := JoinOBig MD) ((↑) : s → Γ(S_j, U))) fun x ↦ by
          rw [← AlgHom.mem_range, MvPolynomial.aeval_range, Subtype.range_coe_subtype, Finset.setOfPred_mem, hs]; exact Algebra.mem_top).trans
        Cardinal.mk_le_aleph0)
    have hηU : LandsIn η₀ U := landsIn_iff_mem.mpr (h_spec.mem_open U.isOpen hw₀U)
    let ψ_sec : Γ(S_j, U) ⟶ .of ℂ := PointFn.evalSection η₀ hηU
    have hψ_inj : Function.Injective ψ_sec.hom := (injective_iff_map_eq_zero _).mpr fun a ha ↦ by
      have h_ext := h_sep.pointFn_ext (PointFn.isRegularOn_ofSection a) (PointFn.isRegularOn_ofSection 0)
        (fun _ _ ↦ by rw [PointFn.ofSection_eq hηU, PointFn.ofSection_eq hηU, map_zero]; exact ha)
        Γ(S_j, U) hU.fromSpec (landsIn_fromSpec hU (𝟙 _))
      rwa [← Category.id_comp hU.fromSpec, ← Spec.map_id, PointFn.ofSection_map_fromSpec, PointFn.ofSection_map_fromSpec] at h_ext
    have h_germ_θ : S_j.presheaf.germ U w₀ hw₀U ≫ θ_cat = ψ_sec := by
      apply Spec.map_injective; apply (cancel_mono hU.fromSpec).1
      rw [Spec.map_comp, Category.assoc, ← IsAffineOpen.fromSpecStalk, hU.fromSpecStalk_eq_fromSpecStalk hw₀U,
        New.comp_fromSpecStalk_of_specializes η₀ h_spec, PointFn.map_evalSection_fromSpec hU hηU]
    let _ : Algebra Γ(S_j, U) A := S_j.presheaf.algebra_section_stalk ⟨w₀, hw₀U⟩
    have hloc := hU.isLocalization_stalk ⟨w₀, hw₀U⟩
    have _ : Countable A := by
      let M_loc := (hU.primeIdealOf ⟨w₀, hw₀U⟩).asIdeal.primeCompl
      exact Cardinal.mk_le_aleph0_iff.mp ((Cardinal.mk_le_of_surjective (f := fun p : Γ(S_j, U) × M_loc ↦ IsLocalization.mk' A p.1 p.2)
        (fun x ↦ let ⟨⟨a, s⟩, h⟩ := IsLocalization.mk'_surjective M_loc x; ⟨(a, s), h⟩)).trans Cardinal.mk_le_aleph0)
    have hθ_inj : Function.Injective θ := (injective_iff_map_eq_zero θ).mpr fun x hx ↦ by
      obtain ⟨⟨a, s⟩, hmk⟩ := IsLocalization.mk'_surjective (hU.primeIdealOf ⟨w₀, hw₀U⟩).asIdeal.primeCompl x
      dsimp only at hmk
      have ha0 : a = 0 := hψ_inj <| (by
        rw [← h_germ_θ, CommRingCat.hom_comp, RingHom.comp_apply,
          ← TopCat.Presheaf.stalk_open_algebraMap S_j.presheaf ⟨w₀, hw₀U⟩,
          ← IsLocalization.mk'_spec (S := A) a s, hmk, map_mul, hx, zero_mul] : ψ_sec.hom a = 0).trans (map_zero _).symm
      rw [← hmk, ha0, IsLocalization.mk'_zero]
    have _ : IsDomain A := Function.Injective.isDomain θ hθ_inj
    have _ : CharZero A := ⟨fun a b h ↦ Nat.cast_injective (R := ℂ) (by simpa only [map_natCast] using congrArg θ h)⟩
    obtain ⟨V, _, _, _, _, _, f, hf_inj, hf_loc, hV_card⟩ := Lib.RingTheory.GenericArc.exists_complete_dvr_embedding A
    let E := FractionRing V; have hfE_inj : Function.Injective ((algebraMap V E).comp f) := (IsFractionRing.injective V E).comp hf_inj
    have _ : CharZero E := ⟨fun a b h ↦ Nat.cast_injective (R := A) (hfE_inj (by simpa only [map_natCast] using h))⟩
    obtain ⟨ι, hι_inj, hι_comp⟩ := TauCeti.IsAlgClosed.exists_ringHom_extend_of_cardinal_le
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) hfE_inj hθ_inj
      (by simpa only [E, Cardinal.lift_id, Cardinal.mk_complex] using
        Lib.RingTheory.GenericArc.cardinal_fractionRing_le_continuum V hV_card)
    let _ : Algebra V ℂ := (ι.comp (algebraMap V E)).toAlgebra
    have _ : FaithfulSMul V ℂ := (faithfulSMul_iff_algebraMap_injective V ℂ).mpr (hι_inj.comp (IsFractionRing.injective V E))
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
    obtain ⟨v, ψ_val, hψ_eq, hψ_max⟩ := New.exists_nnreal_valuation_le_comap_maximalIdeal ℂ (A := V)
      ⟨⟨inferInstance, hϖ.maximalIdeal_eq.ge⟩, fun _ ⟨_, hle⟩ _ ↦ hϖ.maximalIdeal_eq.le.trans hle⟩
    have hψ_loc : IsLocalHom ψ_val := ((IsLocalRing.local_hom_tfae ψ_val).out 4 1).1 hψ_max
    let arc_j : Spec (.of V) ⟶ S_j := Spec.map (CommRingCat.ofHom f) ≫ S_j.fromSpecStalk w₀
    have harc_cl : arc_j (closedPoint V) = w₀ := by
      have _ : IsLocalHom f := hf_loc; exact (congrArg (S_j.fromSpecStalk w₀) Spec_closedPoint).trans fromSpecStalk_closedPoint
    have harc_compat : Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (algebraMap V E)) ≫ arc_j = η₀ := by
      rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp,
        (CommRingCat.hom_ext hι_comp : CommRingCat.ofHom f ≫ CommRingCat.ofHom (algebraMap V E) ≫ CommRingCat.ofHom ι = θ_cat)]
      exact New.comp_fromSpecStalk_of_specializes η₀ h_spec
    let p_big : S_j ⟶ MD.C_big.scheme.left := (joinLevelProjBig C_j).left ≫ (rmAugProj1 MD.C_aug_big).left
    have hp_big_pt (τ : HilbertHalfSpace F) : (C_j.point τ).left ≫ p_big = (MD.C_big.point τ).left :=
      congrArg Over.Hom.left <| (Category.assoc (C_j.point τ) (joinLevelProjBig C_j) (rmAugProj1 MD.C_aug_big)).symm.trans <| by
        have h1 : C_j.point τ ≫ joinLevelProjBig C_j = MD.C_aug_big.point τ := C_j.point_comp_proj τ false
        rw [h1, rmAugProj1_comp_point]
    have hspec_big (τ : HilbertHalfSpace F) : MD.X_big.ηU τ_j (closedPoint ℂ) ⤳ MD.X_big.ηU τ (closedPoint ℂ) := by
      have h1 : (MD.C_big.point τ_j).left (closedPoint ℂ) ⤳ (MD.C_big.point τ).left (closedPoint ℂ) := by
        rw [← hp_big_pt, ← hp_big_pt]; exact (hτ_spec τ).map p_big.continuous
      exact MD.X_big.U_ab.ι.isOpenEmbedding.isInducing.specializes_iff.mp (by
        change (MD.X_big.ηU τ_j ≫ MD.X_big.U_ab.ι) (closedPoint ℂ) ⤳ (MD.X_big.ηU τ ≫ MD.X_big.U_ab.ι) (closedPoint ℂ)
        rw [MD.X_big.ηU_eq, MD.X_big.ηU_eq]; exact h1)
    let X_big' : RMConcreteFamily P he hn par.hr_big_odd (by have := par.hr_big3; omega) MD.i_big MD.B.ιO_big MD.C_big :=
      { MD.X_big with τ₀ := τ_j, τ₀_spec := hspec_big, τ₀_dense := MD.X_big.τ₀_dense.of_specializes fun _ ↦ ⟨(), hspec_big MD.X_big.τ₀⟩ }
    let arc_big : RMGenericArc X_big' (p_big w₀) :=
      { V := V, E := E, arc := arc_j ≫ p_big, arc_closed := by change p_big (arc_j (closedPoint V)) = _; rw [harc_cl],
        ι := ι, v := v, ψ := ψ_val, ψ_eq := hψ_eq, ψ_local := hψ_loc,
        compat := by
          rw [← Category.assoc (Spec.map (CommRingCat.ofHom (algebraMap V E))),
            ← Category.assoc (Spec.map (CommRingCat.ofHom ι)), harc_compat, hp_big_pt] }
    have hT_big : IsUnit (Nat.card (RMLevelIndex P e (par.r_big * par.r_big * n)) : JoinOBig MD) :=
      isUnit_natCast_cycAway_of_dvd _ _ _ (dvd_mul_right _ _)
    have hT_r : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : JoinOBig MD) :=
      isUnit_natCast_cycAway_of_dvd _ _ _ (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    have hgr_big_theta := Compactification.i_gr_aug_unconditional X_big' MD.C_aug_big hT_big ((joinLevelProjBig C_j).left w₀)
      { V := V, E := E, arc := arc_j ≫ (joinLevelProjBig C_j).left,
        arc_closed := by change (joinLevelProjBig C_j).left (arc_j (closedPoint V)) = _; rw [harc_cl],
        ι := ι, v := v, ψ := ψ_val, ψ_eq := hψ_eq, ψ_local := hψ_loc,
        compat := by
          rw [← Category.assoc (Spec.map (CommRingCat.ofHom (algebraMap V E))), ← Category.assoc (Spec.map (CommRingCat.ofHom ι)), harc_compat]
          exact congrArg Over.Hom.left (C_j.point_comp_proj τ_j false) }
      (rmArcGoodReduction_of_mem_U_ab X_big' hw_ab arc_big)
    have hN0_r : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
    have _ := rmLattice_discrete P τ_j; have _ := rmLattice_isZLattice P τ_j; have _ := rmIsAmpleType P he.1 he.2.1 hN0_r τ_j
    obtain ⟨eqv_r⟩ := nonempty_rmDualTorsion_addEquiv_prod P he hN0_r τ_j
    have hT_kill : ∀ a ∈ (rmAutomorphyForm e (r * r * n) τ_j).dualLattice (L := rmLattice P τ_j),
        Nat.card (RMLevelIndex P e (r * r * n)) • a ∈ rmLattice P τ_j := fun a ha ↦ by
      have hq : Nat.card (rmDualTorsion P e (r * r * n) τ_j) •
          (QuotientAddGroup.mk ⟨a, ha⟩ : rmDualTorsion P e (r * r * n) τ_j) = 0 := card_nsmul_eq_zero'
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hq; rwa [(Nat.card_congr eqv_r.toEquiv).symm]
    have hr_unit : IsUnit (r : JoinOBig MD) := by
      have hr_dvd : r ∣ Nat.card (RMLevelIndex P e (r * r * n)) := by
        rw [← Nat.card_congr eqv_r.toEquiv, card_rmDualTorsion P he hN0_r τ_j]
        exact dvd_trans ((dvd_trans (dvd_mul_right r r) (dvd_mul_right (r * r) n)).pow
          (Module.finrank_pos (R := ℚ) (M := F)).ne' |>.mul_right _) (dvd_pow_self _ two_ne_zero)
      obtain ⟨k, hk⟩ := hr_dvd
      exact isUnit_of_mul_isUnit_left (y := (k : JoinOBig MD)) (by rw [← Nat.cast_mul, ← hk]; exact hT_r)
    let f_val : CommRingCat.of (JoinOBig MD) ⟶ .of v.valuationSubring := Spec.preimage (arc_big.valArc ≫ MD.C_big.scheme.hom)
    have hgr_r_theta : New.ThetaTori.HasGoodReduction (L := rmLattice P τ_j)
        (rmAutomorphyForm e (r * r * n) τ_j) (rmMultiplier e (r * r * n) τ_j) v r :=
      { toIsAmpleType := rmIsAmpleType P he.1 he.2.1 hN0_r τ_j
        dual_torsion := ⟨Nat.card (RMLevelIndex P e (r * r * n)), val_nat_eq_one_of_isUnit' f_val hT_r, hT_kill⟩
        val_eq_one := val_nat_eq_one_of_isUnit' f_val hr_unit
        one_lt := by omega
        hasMultiplicativeNorm := hgr_big_theta.hasMultiplicativeNorm }
    let α_r : Spec (.of v.valuationSubring) ⟶ MD.C_r.scheme.left :=
      Spec.map (CommRingCat.ofHom ψ_val) ≫ arc_j ≫ (joinLevelProjR C_j).left ≫ (rmAugProj1 MD.C_aug_r).left
    have hα_compat : specMap v.valuationSubring.subtype ≫ α_r = (MD.C_r.point τ_j).left := by
      have hψ_comp : CommRingCat.ofHom ψ_val ≫ CommRingCat.ofHom v.valuationSubring.subtype =
          CommRingCat.ofHom (algebraMap V E) ≫ CommRingCat.ofHom ι := CommRingCat.hom_ext (RingHom.ext hψ_eq)
      calc specMap v.valuationSubring.subtype ≫ α_r
          = (Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (algebraMap V E)) ≫ arc_j) ≫
              ((joinLevelProjR C_j).left ≫ (rmAugProj1 MD.C_aug_r).left) := by
            simp only [α_r, specMap, ← Category.assoc, ← Spec.map_comp, hψ_comp]
        _ = (MD.C_r.point τ_j).left := by
            rw [harc_compat]; exact congrArg Over.Hom.left <|
              (Category.assoc (C_j.point τ_j) (joinLevelProjR C_j) (rmAugProj1 MD.C_aug_r)).symm.trans <| by
                have h1 : C_j.point τ_j ≫ joinLevelProjR C_j = MD.C_aug_r.point τ_j := C_j.point_comp_proj τ_j true
                rw [h1, rmAugProj1_comp_point]
    have hlands_r := MD.hX_r τ_j hgr_r_theta (val_nat_eq_one_of_isUnit' f_val hT_r) α_r hα_compat
    have hw_r_ab : (joinLevelProjR C_j).left w₀ ∈ rmAugOpenAbelianLocus MD.X_r MD.C_aug_r := by
      have hpt := landsIn_iff_mem.mp hlands_r
      have hcl : α_r (closedPoint v.valuationSubring) = (rmAugProj1 MD.C_aug_r).left ((joinLevelProjR C_j).left w₀) := by
        have _ : IsLocalHom ψ_val := hψ_loc
        change (rmAugProj1 MD.C_aug_r).left ((joinLevelProjR C_j).left (arc_j ((Spec.map (CommRingCat.ofHom ψ_val)) (closedPoint v.valuationSubring)))) = _
        rw [Spec_closedPoint, harc_cl]
      rwa [hcl] at hpt
    have hEq_r : (rmAugProjNull MD.C_aug_r).left ((joinLevelProjR C_j).left w₀) = (joinNullProjR C0_j).left z₀ :=
      (congrArg (fun g : C_j.scheme.left ⟶ MD.C0_r.scheme.left ↦ g w₀) (congrArg Over.Hom.left hπ_r)).symm.trans
        (by change (joinNullProjR C0_j).left (π.left w₀) = _; rw [show π.left w₀ = z₀ from hw₀_eq])
    exact rmAugOpenAbelianLocus_le_preimage_cuspLocusCompl MD.X_r MD.C_aug_r hw_r_ab (hEq_r.symm ▸ hr_cusp)
  have hEq_big : (rmAugProjNull MD.C_aug_big).left ((joinLevelProjBig C_j).left w₀) = (joinNullProjBig C0_j).left z₀ :=
    (congrArg (fun g : C_j.scheme.left ⟶ MD.C0_big.scheme.left ↦ g w₀) (congrArg Over.Hom.left hπ_big)).symm.trans
      (by change (joinNullProjBig C0_j).left (π.left w₀) = _; rw [show π.left w₀ = z₀ from hw₀_eq])
  exact hEq_big ▸ MD.hA3_big ((joinLevelProjBig C_j).left w₀) h_not_ab

end JoinCuspLift
end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
