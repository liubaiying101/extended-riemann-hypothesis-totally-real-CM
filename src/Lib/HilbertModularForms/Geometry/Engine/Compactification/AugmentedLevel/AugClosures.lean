module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugNullMap
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundlePullback
import Mathlib.Tactic.Lemma

/-!
# Augmented Level Closure `RMAugLevelClosure` and Graph Isomorphism on `U_ab`

Constructs the reduced graph closure `RMAugLevelClosure C C0 ⊆ C.scheme ×_{Spec O} C0.scheme`,
proves properness, local Noetherianity, and dominance of both projections, builds the graph section
`rmAugGraphSection` and open-locus isomorphism `rmAugOpenAbelianIso : U_aug ≅ X.U_ab`, and deduces
integrality of `C_aug` and `C0`, cusp disjointness, and ampleness on `U_aug`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Over
open TauCeti.AlgebraicGeometry Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  New New.LineBundle New.ProjSpace New.Variety New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
  {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}

/-! ### 1. Graph closure `RMAugLevelClosure` -/

/-- Two-factor target `(C.scheme, C0.scheme)` over `Spec O` indexed by `Bool`. -/
def rmAugLevelTarget (C : RMLevelClosure P he hn hr hr1 i ιO)
    (C0 : RMAugNullClosure P he hn hr hr1 ιO) : Bool → Over (Spec (CommRingCat.of O))
  | false => C.scheme
  | true => C0.scheme

/-- Complex points `(C.point τ, C0.point τ)` into `rmAugLevelTarget C C0`. -/
def rmAugLevelPts (C : RMLevelClosure P he hn hr hr1 i ιO)
    (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    (b : Bool) → HilbertHalfSpace F →
      (Over.mk (Spec.map (CommRingCat.ofHom ιO)) ⟶ rmAugLevelTarget C C0 b)
  | false, τ => C.point τ
  | true, τ => C0.point τ

/-- Reduced graph closure `C_aug ⊆ C.scheme ×_{Spec O} C0.scheme`. -/
abbrev RMAugLevelClosure (C : RMLevelClosure P he hn hr hr1 i ιO)
    (C0 : RMAugNullClosure P he hn hr hr1 ιO) : Type 1 :=
  ReducedClosure (rmAugLevelPts C C0)

section ClosureProps

variable {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}

/-- First projection `C_aug.scheme ⟶ C.scheme`. -/
def rmAugProj1 (C_aug : RMAugLevelClosure C C0) : C_aug.scheme ⟶ C.scheme := C_aug.proj false

/-- Second (augmented theta-null) projection `C_aug.scheme ⟶ C0.scheme`. -/
def rmAugProjNull (C_aug : RMAugLevelClosure C C0) : C_aug.scheme ⟶ C0.scheme := C_aug.proj true

theorem rmAugProj1_comp_point (C_aug : RMAugLevelClosure C C0) (τ : HilbertHalfSpace F) :
    C_aug.point τ ≫ rmAugProj1 C_aug = C.point τ := C_aug.point_comp_proj τ false

theorem rmAugProjNull_comp_point (C_aug : RMAugLevelClosure C C0) (τ : HilbertHalfSpace F) :
    C_aug.point τ ≫ rmAugProjNull C_aug = C0.point τ := C_aug.point_comp_proj τ true

/-! ### 2. Properness, Noetherianity, Dominance -/

private lemma isProper_rmLevelClosure' (C : RMLevelClosure P he hn hr hr1 i ιO) :
    IsProper C.scheme.hom := by
  let := Fintype.ofFinite (RMLevelIndex P e (r ^ i * (r * r * n)))
  exact (isProjEmbedding_pi_rmLevelCoordBundle P he hn hr hr1 i ιO C).isProper

theorem isProper_rmAugLevelClosure (C_aug : RMAugLevelClosure C C0) : IsProper C_aug.scheme.hom := by
  let MProp : MorphismProperty Scheme.{0} := @IsProper
  let Q : ObjectProperty (Over (Spec (.of O))) := MorphismProperty.overObj MProp
  have : MProp.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : Q.IsClosedUnderIsomorphisms := inferInstanceAs <| (MProp.overObj (X := Spec (.of O))).IsClosedUnderIsomorphisms
  have : Q.IsClosedUnderLimitsOfShape (Discrete PEmpty.{1}) :=
    inferInstanceAs <| (MProp.overObj (X := Spec (.of O))).IsClosedUnderLimitsOfShape _
  have : Q.IsClosedUnderBinaryProducts := by
    refine .mk' ?_; rintro _ ⟨G, hG⟩
    have : HasLimit (Limits.pair (G.obj ⟨.left⟩) (G.obj ⟨.right⟩)) := Limits.hasLimit_of_iso (Limits.diagramIsoPair G)
    have h_pb := Over.isPullback_of_binaryFan_isLimit _
      (Limits.limit.isLimit (Limits.pair (G.obj ⟨.left⟩) (G.obj ⟨.right⟩)))
    have h_mem := MorphismProperty.comp_mem @IsProper _ _
      (MorphismProperty.of_isPullback h_pb (hG ⟨.left⟩)) (hG ⟨.right⟩)
    rw [Over.w] at h_mem
    exact Q.prop_of_iso (Limits.HasLimit.isoOfNatIso (Limits.diagramIsoPair G)).symm h_mem
  have : Q.IsClosedUnderFiniteProducts := .mk'
  have h_fac : ∀ b : Bool, IsProper (rmAugLevelTarget C C0 b).hom
    | false => isProper_rmLevelClosure' C | true => isProper_rmAugNullClosure C0
  rw [← C_aug.incl.w]
  exact MorphismProperty.comp_mem @IsProper C_aug.incl.left _ inferInstance (Q.prop_product h_fac)

theorem isLocallyNoetherian_rmAugLevelClosure [IsNoetherianRing O] (C_aug : RMAugLevelClosure C C0) :
    IsLocallyNoetherian C_aug.scheme.left :=
  have : IsProper C_aug.scheme.hom := isProper_rmAugLevelClosure C_aug
  LocallyOfFiniteType.isLocallyNoetherian C_aug.scheme.hom

theorem isProper_rmAugProj1 (C_aug : RMAugLevelClosure C C0) : IsProper (rmAugProj1 C_aug).left := by
  have : IsProper C_aug.scheme.hom := isProper_rmAugLevelClosure C_aug
  have : IsProper C.scheme.hom := isProper_rmLevelClosure' C
  have h_comp : IsProper ((rmAugProj1 C_aug).left ≫ C.scheme.hom) := by rwa [Over.w (rmAugProj1 C_aug)]
  exact IsProper.of_comp (rmAugProj1 C_aug).left C.scheme.hom

theorem isProper_rmAugProjNull (C_aug : RMAugLevelClosure C C0) : IsProper (rmAugProjNull C_aug).left := by
  have : IsProper C_aug.scheme.hom := isProper_rmAugLevelClosure C_aug
  have : IsProper C0.scheme.hom := isProper_rmAugNullClosure C0
  have h_comp : IsProper ((rmAugProjNull C_aug).left ≫ C0.scheme.hom) := by rwa [Over.w (rmAugProjNull C_aug)]
  exact IsProper.of_comp (rmAugProjNull C_aug).left C0.scheme.hom

theorem isDominant_rmAugProj1 (C_aug : RMAugLevelClosure C C0) : IsDominant (rmAugProj1 C_aug).left := by
  refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset (closure_mono ?_) C.isSeparatingFamily.2.closure_range)⟩
  rintro _ ⟨τ, rfl⟩; let pt : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  have h := congrArg (fun m ↦ m.left pt) (rmAugProj1_comp_point C_aug τ)
  exact ⟨(C_aug.point τ).left pt, by simpa [Over.comp_left, Scheme.Hom.comp_apply] using h⟩

theorem isDominant_rmAugProjNull (C_aug : RMAugLevelClosure C C0) : IsDominant (rmAugProjNull C_aug).left := by
  refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset (closure_mono ?_) C0.isSeparatingFamily.2.closure_range)⟩
  rintro _ ⟨τ, rfl⟩; let pt : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  have h := congrArg (fun m ↦ m.left pt) (rmAugProjNull_comp_point C_aug τ)
  exact ⟨(C_aug.point τ).left pt, by simpa [Over.comp_left, Scheme.Hom.comp_apply] using h⟩

/-! ### 3. Graph section `rmAugGraphSection` and isomorphism over `X.U_ab` -/

/-- Two-factor product map `(X.U_ab.ι, rmAugNullMapToC0 X C0)` into `∏ᶜ rmAugLevelTarget C C0`. -/
def augGraphProdMap (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    Over.mk (X.U_ab.ι ≫ C.scheme.hom) ⟶ ∏ᶜ rmAugLevelTarget C C0 :=
  Pi.lift fun
    | false => Over.homMk X.U_ab.ι rfl
    | true => Over.homMk (rmAugNullMapToC0 X C0) <| by
        change rmAugNullMapToC0 X C0 ≫ C0.scheme.hom = X.U_ab.ι ≫ C.scheme.hom
        rw [← Over.w (C0.proj ()), ← Category.assoc, rmAugNullMapToC0_comp_proj]
        exact rmAugNullMap_snd X

private lemma augGraphProdMap_π_false (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    augGraphProdMap X C0 ≫ Pi.π (rmAugLevelTarget C C0) false = Over.homMk X.U_ab.ι rfl := by
  simp [augGraphProdMap]

private lemma augGraphProdMap_π_true (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    augGraphProdMap X C0 ≫ Pi.π (rmAugLevelTarget C C0) true =
      Over.homMk (rmAugNullMapToC0 X C0) (by
        change rmAugNullMapToC0 X C0 ≫ C0.scheme.hom = X.U_ab.ι ≫ C.scheme.hom
        rw [← Over.w (C0.proj ()), ← Category.assoc, rmAugNullMapToC0_comp_proj]; exact rmAugNullMap_snd X) := by
  simp [augGraphProdMap]

private lemma etaU_comp_augGraphProdMap (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (τ : HilbertHalfSpace F) :
    X.ηU τ ≫ (augGraphProdMap X C0).left = (C_aug.point τ).left ≫ C_aug.incl.left := by
  let pt_over : Over.mk (Spec.map (CommRingCat.ofHom ιO)) ⟶ Over.mk (X.U_ab.ι ≫ C.scheme.hom) :=
    Over.homMk (X.ηU τ) (by dsimp; rw [← Category.assoc, X.ηU_eq, (C.point τ).w]; rfl)
  change (pt_over ≫ augGraphProdMap X C0).left = (C_aug.point τ ≫ C_aug.incl).left
  refine congrArg Over.Hom.left (Pi.hom_ext _ _ fun b ↦ ?_)
  cases b
  · apply Over.OverMorphism.ext; rw [Category.assoc pt_over]
    refine (congrArg (fun f ↦ (pt_over ≫ f).left) (augGraphProdMap_π_false X C0)).trans ?_
    change X.ηU τ ≫ X.U_ab.ι = (C_aug.point τ ≫ C_aug.proj false).left
    rw [C_aug.point_comp_proj]; exact X.ηU_eq τ
  · apply Over.OverMorphism.ext; rw [Category.assoc pt_over]
    refine (congrArg (fun f ↦ (pt_over ≫ f).left) (augGraphProdMap_π_true X C0)).trans ?_
    change X.ηU τ ≫ rmAugNullMapToC0 X C0 = (C_aug.point τ ≫ C_aug.proj true).left
    rw [C_aug.point_comp_proj]; exact rmAugNullMapToC0_comp_ηU X C0 τ

theorem exists_rmAugGraphSection (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    ∃ g : X.U_ab.toScheme ⟶ C_aug.scheme.left, g ≫ C_aug.incl.left = (augGraphProdMap X C0).left := by
  have : IsReduced X.U_ab.toScheme :=
    have : IsReduced C.scheme.left := C.isSeparatingFamily.1; isReduced_of_isOpenImmersion X.U_ab.ι
  refine New.exists_lift_of_dense_preimage (X := X.U_ab.toScheme) C_aug.incl.left (augGraphProdMap X C0).left ?_
  let c₀ : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  refine X.τ₀_dense.mono (Set.range_subset_iff.2 fun _ ↦ ⟨(C_aug.point X.τ₀).left c₀, by
    simpa [Scheme.Hom.comp_apply] using congrArg (fun f : Spec (.of ℂ) ⟶ _ ↦ f c₀)
      (etaU_comp_augGraphProdMap X C_aug X.τ₀).symm⟩)

/-- Graph section `X.U_ab.toScheme ⟶ C_aug.scheme.left`. -/
def rmAugGraphSection (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    X.U_ab.toScheme ⟶ C_aug.scheme.left :=
  Classical.choose (exists_rmAugGraphSection X C_aug)

theorem rmAugGraphSection_comp_incl (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    rmAugGraphSection X C_aug ≫ C_aug.incl.left = (augGraphProdMap X C0).left :=
  Classical.choose_spec (exists_rmAugGraphSection X C_aug)

theorem rmAugGraphSection_comp_proj1 (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    rmAugGraphSection X C_aug ≫ (rmAugProj1 C_aug).left = X.U_ab.ι := by
  change rmAugGraphSection X C_aug ≫ (C_aug.incl ≫ Pi.π _ false).left = X.U_ab.ι
  rw [Over.comp_left, ← Category.assoc, rmAugGraphSection_comp_incl, ← Over.comp_left, augGraphProdMap_π_false]; rfl

theorem rmAugGraphSection_comp_projNull (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    rmAugGraphSection X C_aug ≫ (rmAugProjNull C_aug).left = rmAugNullMapToC0 X C0 := by
  change rmAugGraphSection X C_aug ≫ (C_aug.incl ≫ Pi.π _ true).left = rmAugNullMapToC0 X C0
  rw [Over.comp_left, ← Category.assoc, rmAugGraphSection_comp_incl, ← Over.comp_left, augGraphProdMap_π_true]; rfl

theorem rmAugGraphSection_comp_ηU (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (τ : HilbertHalfSpace F) : X.ηU τ ≫ rmAugGraphSection X C_aug = (C_aug.point τ).left := by
  refine (cancel_mono C_aug.incl.left).1 ?_
  rw [Category.assoc, rmAugGraphSection_comp_incl, etaU_comp_augGraphProdMap]

/-- Open abelian locus `U_aug := (rmAugProj1 C_aug)⁻¹(X.U_ab)` in `C_aug.scheme.left`. -/
def rmAugOpenAbelianLocus (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    C_aug.scheme.left.Opens :=
  (rmAugProj1 C_aug).left ⁻¹ᵁ X.U_ab

/-- Restricted first projection `U_aug.toScheme ⟶ X.U_ab.toScheme`. -/
def rmAugProj1Res (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    (rmAugOpenAbelianLocus X C_aug).toScheme ⟶ X.U_ab.toScheme :=
  (rmAugProj1 C_aug).left.resLE X.U_ab ((rmAugProj1 C_aug).left ⁻¹ᵁ X.U_ab) le_rfl

theorem rmAugProj1Res_comp_ι (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    rmAugProj1Res X C_aug ≫ X.U_ab.ι = (rmAugOpenAbelianLocus X C_aug).ι ≫ (rmAugProj1 C_aug).left :=
  Scheme.Hom.resLE_comp_ι _ _

theorem range_rmAugGraphSection_subset (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) :
    Set.range (rmAugGraphSection X C_aug) ⊆ Set.range (rmAugOpenAbelianLocus X C_aug).ι := by
  rintro _ ⟨x, rfl⟩
  rw [← Scheme.Hom.coe_opensRange, (rmAugOpenAbelianLocus X C_aug).opensRange_ι]
  change (rmAugProj1 C_aug).left (rmAugGraphSection X C_aug x) ∈ X.U_ab
  rw [← Scheme.Hom.comp_apply, rmAugGraphSection_comp_proj1]
  have h : X.U_ab.ι x ∈ Set.range X.U_ab.ι := Set.mem_range_self x
  rwa [← Scheme.Hom.coe_opensRange, X.U_ab.opensRange_ι] at h

/-- Graph isomorphism `(rmAugOpenAbelianLocus X C_aug).toScheme ≅ X.U_ab.toScheme`. -/
def rmAugOpenAbelianIso (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    (rmAugOpenAbelianLocus X C_aug).toScheme ≅ X.U_ab.toScheme where
  hom := rmAugProj1Res X C_aug
  inv := IsOpenImmersion.lift (rmAugOpenAbelianLocus X C_aug).ι (rmAugGraphSection X C_aug)
    (range_rmAugGraphSection_subset X C_aug)
  inv_hom_id := by
    refine (cancel_mono X.U_ab.ι).1 ?_
    rw [Category.assoc, rmAugProj1Res_comp_ι, Category.id_comp, ← Category.assoc,
      IsOpenImmersion.lift_fac, rmAugGraphSection_comp_proj1]
  hom_inv_id := by
    let U_aug := rmAugOpenAbelianLocus X C_aug
    let inv := IsOpenImmersion.lift U_aug.ι (rmAugGraphSection X C_aug) (range_rmAugGraphSection_subset X C_aug)
    have h_inv_id : inv ≫ rmAugProj1Res X C_aug = 𝟙 X.U_ab.toScheme := by
      refine (cancel_mono X.U_ab.ι).1 ?_
      rw [Category.assoc, rmAugProj1Res_comp_ι, Category.id_comp, ← Category.assoc,
        IsOpenImmersion.lift_fac, rmAugGraphSection_comp_proj1]
    have : IsProper C_aug.scheme.hom := isProper_rmAugLevelClosure C_aug
    have h_sep_hom : IsSeparated (U_aug.ι ≫ C_aug.scheme.hom) :=
      MorphismProperty.comp_mem @IsSeparated U_aug.ι C_aug.scheme.hom inferInstance inferInstance
    let U_O : Over (Spec (.of O)) := Over.mk (U_aug.ι ≫ C_aug.scheme.hom)
    have : IsReduced U_O.left :=
      have : IsReduced C_aug.scheme.left := C_aug.isSeparatingFamily.1; isReduced_of_isOpenImmersion U_aug.ι
    have : IsSeparated U_O.hom := h_sep_hom
    have hw1 : (rmAugProj1 C_aug).left ≫ C.scheme.hom = C_aug.scheme.hom := Over.w (rmAugProj1 C_aug)
    have h_hom_inv_w : (rmAugProj1Res X C_aug ≫ inv) ≫ U_O.hom = U_O.hom := by
      change (rmAugProj1Res X C_aug ≫ inv) ≫ U_aug.ι ≫ C_aug.scheme.hom = U_aug.ι ≫ C_aug.scheme.hom
      rw [Category.assoc, ← Category.assoc inv U_aug.ι _, IsOpenImmersion.lift_fac, ← hw1,
        ← Category.assoc (rmAugGraphSection X C_aug), rmAugGraphSection_comp_proj1,
        ← Category.assoc, rmAugProj1Res_comp_ι, Category.assoc]
    let p (τ : HilbertHalfSpace F) : Spec (.of ℂ) ⟶ U_aug.toScheme := X.ηU τ ≫ inv
    have hp_ι (τ : HilbertHalfSpace F) : p τ ≫ U_aug.ι = (C_aug.point τ).left := by
      dsimp [p]; rw [Category.assoc, IsOpenImmersion.lift_fac, rmAugGraphSection_comp_ηU]
    let p_O (τ : HilbertHalfSpace F) : Over.mk (Spec.map (CommRingCat.ofHom ιO)) ⟶ U_O :=
      Over.homMk (p τ) (by change p τ ≫ U_aug.ι ≫ C_aug.scheme.hom = _; rw [← Category.assoc, hp_ι, (C_aug.point τ).w])
    have hp_dense : New.IsDenseFamily (fun τ ↦ (p_O τ).left) := by
      rw [New.IsDenseFamily, denseRange_iff_closure_range,
        U_aug.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, ← Set.range_comp]
      have h_rng : U_aug.ι ∘ (fun τ ↦ (p_O τ).left (IsLocalRing.closedPoint ℂ)) =
          fun τ ↦ (C_aug.point τ).left (IsLocalRing.closedPoint ℂ) := by
        ext τ; change (p τ ≫ U_aug.ι) (IsLocalRing.closedPoint ℂ) = _; rw [hp_ι]
      rw [h_rng, C_aug.isSeparatingFamily.2.closure_range, Set.preimage_univ]
    refine congrArg Over.Hom.left (New.IsSeparatingFamily.hom_ext ⟨‹_›, hp_dense⟩
      (f := Over.homMk (rmAugProj1Res X C_aug ≫ inv) h_hom_inv_w) (g := 𝟙 U_O) fun τ ↦ ?_)
    apply Over.OverMorphism.ext; change p τ ≫ rmAugProj1Res X C_aug ≫ inv = p τ ≫ 𝟙 _
    dsimp [p]; rw [Category.assoc, ← Category.assoc inv, h_inv_id, Category.id_comp, Category.comp_id]

/-- Complex point `τ ↦ X.ηU τ ≫ (rmAugOpenAbelianIso X C_aug).inv` into `U_aug`. -/
def rmAugEtaU (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (τ : HilbertHalfSpace F) : Spec (.of ℂ) ⟶ (rmAugOpenAbelianLocus X C_aug).toScheme :=
  X.ηU τ ≫ (rmAugOpenAbelianIso X C_aug).inv

theorem rmAugEtaU_comp_ι (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (τ : HilbertHalfSpace F) : rmAugEtaU X C_aug τ ≫ (rmAugOpenAbelianLocus X C_aug).ι = (C_aug.point τ).left := by
  change (X.ηU τ ≫ (rmAugOpenAbelianIso X C_aug).inv) ≫ (rmAugOpenAbelianLocus X C_aug).ι = _
  dsimp [rmAugOpenAbelianIso]; rw [Category.assoc, IsOpenImmersion.lift_fac, rmAugGraphSection_comp_ηU]

theorem rmAugEtaU_comp_proj1Res (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    (τ : HilbertHalfSpace F) : rmAugEtaU X C_aug τ ≫ rmAugProj1Res X C_aug = X.ηU τ := by
  have h := (rmAugOpenAbelianIso X C_aug).inv_hom_id; dsimp [rmAugOpenAbelianIso] at h
  rw [rmAugEtaU, Category.assoc]; dsimp [rmAugOpenAbelianIso]; rw [h, Category.comp_id]

/-! ### 4. Integrality, ampleness, disjointness -/

theorem isDenseFamily_rmAugLevelClosure_point_τ₀ (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) : New.IsDenseFamily (fun _ : Unit ↦ (C_aug.point X.τ₀).left) := by
  let U_aug := rmAugOpenAbelianLocus X C_aug
  let h_homeo := Scheme.homeoOfIso (rmAugOpenAbelianIso X C_aug).symm
  let pt : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  have h_dense_U : DenseRange (fun _ : Unit ↦ rmAugEtaU X C_aug X.τ₀ pt) := by
    have h_rng : Set.range (fun _ : Unit ↦ rmAugEtaU X C_aug X.τ₀ pt) =
        h_homeo '' Set.range (fun _ : Unit ↦ X.ηU X.τ₀ pt) := by ext y; simp [rmAugEtaU, h_homeo]
    rw [denseRange_iff_closure_range, h_rng, ← h_homeo.image_closure, X.τ₀_dense.closure_range]; simp
  have h_sub_U : (U_aug : Set C_aug.scheme.left) ⊆
      closure (Set.range (fun _ : Unit ↦ (C_aug.point X.τ₀).left pt)) := by
    rw [← U_aug.opensRange_ι, Scheme.Hom.coe_opensRange, ← Set.image_univ, ← h_dense_U.closure_range]
    refine (image_closure_subset_closure_image U_aug.ι.continuous).trans (closure_mono ?_)
    rintro _ ⟨_, ⟨_, rfl⟩, rfl⟩; refine ⟨(), ?_⟩; rw [← Scheme.Hom.comp_apply, rmAugEtaU_comp_ι]
  rw [New.IsDenseFamily, denseRange_iff_closure_range, Set.eq_univ_iff_forall]; intro z
  have hz : z ∈ closure (Set.range fun τ ↦ (C_aug.point τ).left pt) :=
    C_aug.isSeparatingFamily.2.closure_range.symm ▸ Set.mem_univ z
  refine closure_minimal (Set.range_subset_iff.2 fun τ ↦ ?_) isClosed_closure hz
  refine h_sub_U ?_; rw [← U_aug.opensRange_ι, Scheme.Hom.coe_opensRange]
  exact ⟨rmAugEtaU X C_aug τ pt, by rw [← Scheme.Hom.comp_apply, rmAugEtaU_comp_ι]⟩

theorem isIntegral_rmAugLevelClosure (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) : AlgebraicGeometry.IsIntegral C_aug.scheme.left := by
  have : IrreducibleSpace C_aug.scheme.left := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← (isDenseFamily_rmAugLevelClosure_point_τ₀ X C_aug).closure_range]
    have h_rng : Set.range (fun _ : Unit ↦ (C_aug.point X.τ₀).left (IsLocalRing.closedPoint ℂ)) =
        {(C_aug.point X.τ₀).left (IsLocalRing.closedPoint ℂ)} := by ext x; simp
    rw [h_rng]; exact isIrreducible_singleton.closure
  have : IsReduced C_aug.scheme.left := C_aug.isSeparatingFamily.1
  exact isIntegral_of_irreducibleSpace_of_isReduced C_aug.scheme.left

theorem isIntegral_rmAugNullClosure (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) : AlgebraicGeometry.IsIntegral C0.scheme.left := by
  have : AlgebraicGeometry.IsIntegral C_aug.scheme.left := isIntegral_rmAugLevelClosure X C_aug
  have h_dom : IsDominant (rmAugProjNull C_aug).left := isDominant_rmAugProjNull C_aug
  have : IrreducibleSpace C0.scheme.left := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← h_dom.denseRange.closure_range, ← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ C_aug.scheme.left).image (rmAugProjNull C_aug).left
      (rmAugProjNull C_aug).left.continuous.continuousOn).closure
  have : IsReduced C0.scheme.left := C0.isSeparatingFamily.1
  exact isIntegral_of_irreducibleSpace_of_isReduced C0.scheme.left

private lemma rmAugProj1Res_comp_graphSection (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) :
    rmAugProj1Res X C_aug ≫ rmAugGraphSection X C_aug = (rmAugOpenAbelianLocus X C_aug).ι := by
  have h_fac : (rmAugOpenAbelianIso X C_aug).inv ≫ (rmAugOpenAbelianLocus X C_aug).ι =
      rmAugGraphSection X C_aug := IsOpenImmersion.lift_fac _ _ _
  calc rmAugProj1Res X C_aug ≫ rmAugGraphSection X C_aug
      = (rmAugOpenAbelianIso X C_aug).hom ≫ (rmAugOpenAbelianIso X C_aug).inv ≫ (rmAugOpenAbelianLocus X C_aug).ι := by rw [h_fac]; rfl
    _ = (rmAugOpenAbelianLocus X C_aug).ι := by rw [← Category.assoc, (rmAugOpenAbelianIso X C_aug).hom_inv_id, Category.id_comp]

theorem rmAugOpenAbelianLocus_le_preimage_cuspLocusCompl [Fintype (RMLevelIndex P e (r * r * n))]
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    rmAugOpenAbelianLocus X C_aug ≤ (rmAugProjNull C_aug).left ⁻¹ᵁ rmAugCuspLocusCompl C0 := by
  intro z hz hcusp
  let z' : (rmAugOpenAbelianLocus X C_aug).toScheme := ⟨z, hz⟩
  let u : X.U_ab.toScheme := (rmAugOpenAbelianIso X C_aug).hom z'
  have hzu : rmAugGraphSection X C_aug u = z :=
    congrArg (fun f : (rmAugOpenAbelianLocus X C_aug).toScheme ⟶ C_aug.scheme.left ↦ f z')
      (rmAugProj1Res_comp_graphSection X C_aug)
  have hpt : (C0.proj ()).left ((rmAugProjNull C_aug).left z) = rmAugNullMap X u := by
    rw [← hzu, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Category.assoc,
      rmAugGraphSection_comp_projNull, rmAugNullMapToC0_comp_proj]
  exact rmAugNullMap_disjoint_rmAugCuspCharLocus X u (hpt ▸ hcusp)

theorem isAmple_pullback_rmAugProjNull [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))] [IsNoetherianRing O]
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
      ((rmAugOpenAbelianLocus X C_aug).ι ≫ (rmAugProjNull C_aug).left)
      (lineBundleToClass
        (((ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n) ⊕ Unit)).pull prod.fst).pull (C0.proj ()).left))).IsAmple := by
  have h_eq : ((rmAugOpenAbelianLocus X C_aug).ι ≫ (rmAugProjNull C_aug).left) ≫ (C0.proj ()).left =
      rmAugProj1Res X C_aug ≫ rmAugNullMap X := by
    rw [← rmAugProj1Res_comp_graphSection X C_aug, Category.assoc, Category.assoc,
      ← Category.assoc (rmAugGraphSection X C_aug), rmAugGraphSection_comp_projNull, rmAugNullMapToC0_comp_proj]
  rw [← lineBundleToClass_pull, ← LineBundle.pull_comp, h_eq, LineBundle.pull_comp, lineBundleToClass_pull, lineBundleToClass_pull]
  change (TauCeti.AlgebraicGeometry.LineBundleClass.pullback (rmAugOpenAbelianIso X C_aug).hom _).IsAmple
  exact (isAmple_pullback_rmAugNullMap X).pullback (rmAugOpenAbelianIso X C_aug).hom

end ClosureProps

end Lib.HilbertModularForms.Geometry.Engine
