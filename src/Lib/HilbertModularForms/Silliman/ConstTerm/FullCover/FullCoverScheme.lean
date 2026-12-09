module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FullCover.FullCoverGroup
public import Lib.HilbertModularForms.Silliman.ConstTerm.MuNOrbitCoverGlobal
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitGroupInvariance
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Colimits
import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.CodimTwo
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Multi-Component Normal Level Cover `Y_full`, `U_full`, `hcodim`, and `S7LevelCoverInput`

Assembles the disjoint-union normal cover
`Y_full U := ∐ c : NarrowClassGroup F, ∐ q : Q_cl 𝔫, Y_norm U c (L1_field U c)` over `Spec U.S.OUnr`:
1. `Y_comp`, `Y_summand`, `Y_full`, component open immersions `compι`, structure map `sY_full`,
   `IsNormalScheme`, `IsReduced`, `IsProper`, `IsLocallyNoetherian`.
2. Full `G_full 𝔫 = NarrowRayClassGroup 𝔫` action `σY_full U` over `Spec U.S.OUnr` with
   `compι_act` and `G_full`-invariant finite base projection `π_full U`.
3. Finite projective morphism `f_theta_full U : Y_full U ⟶ Proj U.S.OUnr[X_{σ_full U}]` and
   `levelCover U : S7LevelCoverInput p F 𝔫`.
4. Strictly `G_full`-invariant dense open abelian locus `U_full U ⊆ Y_full U` with `hcodim`
   (`two_le_coheight_U_full_boundary`), pairwise disjoint component sub-opens `subOpen U idx`,
   and open-immersion isomorphisms `subOpenIso U idx`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial NumberField TopologicalSpace
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
open scoped Classical Function nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.FullCover

attribute [local instance] MvPolynomial.gradedAlgebra

section FullCoverSchemeDef

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- Single narrow-class normalized component `Y_norm U c (L1_field U c)` over `Spec U.S.OUnr`. -/
abbrev Y_comp (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) : Scheme.{0} :=
  Y_norm U c (L1_field U c)

/-- Ray-class coset summand `∐ _ : Q_cl 𝔫, Y_comp U c`. -/
abbrev Y_summand (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) : Scheme.{0} :=
  ∐ fun _ : Q_cl 𝔫 ↦ Y_comp U c

/-- Full multi-component normal cover over `Spec U.S.OUnr`. -/
abbrev Y_full (U : Design2Setup P p 𝔫) : Scheme.{0} :=
  ∐ fun c : NarrowClassGroup F ↦ Y_summand U c

/-- Component open immersion `Y_comp U c ⟶ Y_full U` at `(c, q)`. -/
def compι (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) (q : Q_cl 𝔫) :
    Y_comp U c ⟶ Y_full U :=
  Sigma.ι (fun _ : Q_cl 𝔫 ↦ Y_comp U c) q ≫ Sigma.ι (Y_summand U) c

instance instIsOpenImmersion_compι (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F)
    (q : Q_cl 𝔫) : IsOpenImmersion (compι U c q) := by
  dsimp only [compι]
  have h1 : IsOpenImmersion (Sigma.ι (fun _ : Q_cl 𝔫 ↦ Y_comp U c) q) := inferInstance
  have h2 : IsOpenImmersion (Sigma.ι (Y_summand U) c) := inferInstance
  exact MorphismProperty.comp_mem @IsOpenImmersion _ _ h1 h2

theorem compι_injective_pair (U : Design2Setup P p 𝔫)
    {c₁ c₂ : NarrowClassGroup F} {q₁ q₂ : Q_cl 𝔫}
    {y₁ : Y_comp U c₁} {y₂ : Y_comp U c₂}
    (h : compι U c₁ q₁ y₁ = compι U c₂ q₂ y₂) : c₁ = c₂ ∧ q₁ = q₂ := by
  have h1 : AlgebraicGeometry.sigmaMk (Y_summand U)
      ⟨c₁, Sigma.ι (fun _ : Q_cl 𝔫 ↦ Y_comp U c₁) q₁ y₁⟩ =
      AlgebraicGeometry.sigmaMk (Y_summand U)
      ⟨c₂, Sigma.ι (fun _ : Q_cl 𝔫 ↦ Y_comp U c₂) q₂ y₂⟩ := by
    simpa [compι] using h
  have h2 := (AlgebraicGeometry.sigmaMk (Y_summand U)).injective h1
  have hc : c₁ = c₂ := congrArg Sigma.fst h2
  subst hc
  have h2' : Sigma.ι (fun _ : Q_cl 𝔫 ↦ Y_comp U c₁) q₁ y₁ =
      Sigma.ι (fun _ : Q_cl 𝔫 ↦ Y_comp U c₁) q₂ y₂ :=
    eq_of_heq (Sigma.ext_iff.mp h2).2
  have h3 : AlgebraicGeometry.sigmaMk (fun _ : Q_cl 𝔫 ↦ Y_comp U c₁) ⟨q₁, y₁⟩ =
      AlgebraicGeometry.sigmaMk (fun _ : Q_cl 𝔫 ↦ Y_comp U c₁) ⟨q₂, y₂⟩ := by
    simpa using h2'
  exact ⟨rfl, congrArg Sigma.fst
    ((AlgebraicGeometry.sigmaMk (fun _ : Q_cl 𝔫 ↦ Y_comp U c₁)).injective h3)⟩

theorem compι_surjective (U : Design2Setup P p 𝔫) (x : Y_full U) :
    ∃ (c : NarrowClassGroup F) (q : Q_cl 𝔫) (y : Y_comp U c), compι U c q y = x := by
  obtain ⟨⟨c, z⟩, rfl⟩ := (AlgebraicGeometry.sigmaMk (Y_summand U)).surjective x
  obtain ⟨⟨q, y⟩, rfl⟩ :=
    (AlgebraicGeometry.sigmaMk (fun _ : Q_cl 𝔫 ↦ Y_comp U c)).surjective z
  exact ⟨c, q, y, by simp [compι]⟩

/-- Structure morphism `Y_full U ⟶ Spec U.S.OUnr`. -/
def sY_full (U : Design2Setup P p 𝔫) : Y_full U ⟶ Spec (.of U.S.OUnr) :=
  Sigma.desc fun c ↦ Sigma.desc fun _ ↦ sY_norm U c (L1_field U c)

theorem compι_comp_sY_full (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) (q : Q_cl 𝔫) :
    compι U c q ≫ sY_full U = sY_norm U c (L1_field U c) := by
  dsimp only [compι, sY_full]
  rw [Category.assoc, colimit.ι_desc, Cofan.mk_ι_app, colimit.ι_desc, Cofan.mk_ι_app]

instance instIsNormalScheme_Y_comp (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    IsNormalScheme (Y_comp U c) :=
  isNormalScheme_Y_norm U c (L1_field U c)

instance instIsNormalScheme_Y_full (U : Design2Setup P p 𝔫) : IsNormalScheme (Y_full U) := by
  have : ∀ c : NarrowClassGroup F, IsNormalScheme (Y_summand U c) := fun c ↦
    isNormalScheme_sigma (fun _ : Q_cl 𝔫 ↦ Y_comp U c)
  exact isNormalScheme_sigma (Y_summand U)

instance instIsReduced_Y_full (U : Design2Setup P p 𝔫) : IsReduced (Y_full U) :=
  inferInstance

/-- Per-component Schreier `G_full 𝔫`-action on `Y_summand U c`. -/
def σY_summand (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    G_full 𝔫 →* Aut (Y_summand U c) :=
  schreierCoprodAction (D_prin_n 𝔫) (dPrinDeckAut U c)

/-- Full `G_full 𝔫 = NarrowRayClassGroup 𝔫`-action on `Y_full U` over `Spec U.S.OUnr`. -/
def σY_full (U : Design2Setup P p 𝔫) : G_full 𝔫 →* Aut (Y_full U) :=
  diagCoprodAction (σY_summand U)

theorem hσY_full_over (U : Design2Setup P p 𝔫) (g : G_full 𝔫) :
    (σY_full U g).asIso.hom ≫ sY_full U = sY_full U :=
  diagCoprodAction_over _ (σY_summand U)
    (fun c d ↦ schreierCoprodAction_over (D_prin_n 𝔫) (sY_norm U c (L1_field U c))
      (dPrinDeckAut U c) (deckAut_Y_norm_over U c (L1_field U c) (dPrinAct_L1 U c)) d) g

theorem compι_act (U : Design2Setup P p 𝔫) (g : G_full 𝔫)
    (c : NarrowClassGroup F) (q : Q_cl 𝔫) :
    compι U c q ≫ (σY_full U g).asIso.hom =
      (dPrinDeckAut U c (schreierCocycle (D_prin_n 𝔫) g q)).asIso.hom ≫ compι U c (g • q) := by
  dsimp only [compι, σY_full]
  rw [Category.assoc, diagCoprodAction_ι, ← Category.assoc]
  dsimp only [σY_summand]
  rw [schreierCoprodAction_ι, Category.assoc]

/-- Finite global projective coordinate type `Σ c, σ_tame U c`. -/
abbrev σ_full (U : Design2Setup P p 𝔫) : Type :=
  Σ c : NarrowClassGroup F, σ_tame U c

instance instFintype_σ_full (U : Design2Setup P p 𝔫) : Fintype (σ_full U) :=
  letI : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  inferInstance

/-- Component finite projective morphism `Y_comp U c ⟶ Proj U.S.OUnr[X_{σ_full U}]`. -/
def f_theta_comp (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    Y_comp U c ⟶ Proj (homogeneousSubmodule (σ_full U) U.S.OUnr) :=
  f_theta_norm U c (L1_field U c) ≫ projSigmaCoordIncl U.S.OUnr (σ_tame U) c

theorem isFinite_f_theta_comp (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    IsFinite (f_theta_comp U c) := by
  have : IsFinite (f_theta_norm U c (L1_field U c)) := isFinite_f_theta_norm U c (L1_field U c)
  have : IsClosedImmersion (projSigmaCoordIncl U.S.OUnr (σ_tame U) c) :=
    isClosedImmersion_projSigmaCoordIncl U.S.OUnr (σ_tame U) c
  dsimp only [f_theta_comp]
  infer_instance

theorem f_theta_comp_over (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    f_theta_comp U c ≫ Proj.toSpecCoeff (homogeneousSubmodule (σ_full U) U.S.OUnr) =
      sY_norm U c (L1_field U c) := by
  dsimp only [f_theta_comp]
  rw [Category.assoc, projSigmaCoordIncl_toSpecCoeff, f_theta_norm_over]

/-- Global finite projective morphism `Y_full U ⟶ Proj U.S.OUnr[X_{σ_full U}]` over `Spec U.S.OUnr`. -/
def f_theta_full (U : Design2Setup P p 𝔫) :
    Y_full U ⟶ Proj (homogeneousSubmodule (σ_full U) U.S.OUnr) :=
  Sigma.desc fun c ↦ Sigma.desc fun _ ↦ f_theta_comp U c

theorem compι_comp_f_theta_full (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) (q : Q_cl 𝔫) :
    compι U c q ≫ f_theta_full U = f_theta_comp U c := by
  dsimp only [compι, f_theta_full]
  rw [Category.assoc, colimit.ι_desc, Cofan.mk_ι_app, colimit.ι_desc, Cofan.mk_ι_app]

instance instIsFinite_f_theta_full (U : Design2Setup P p 𝔫) : IsFinite (f_theta_full U) :=
  TauCeti.IsFinite.sigmaDesc fun c ↦
    TauCeti.IsFinite.sigmaDesc fun _ ↦ isFinite_f_theta_comp U c

theorem f_theta_full_over (U : Design2Setup P p 𝔫) :
    f_theta_full U ≫ Proj.toSpecCoeff (homogeneousSubmodule (σ_full U) U.S.OUnr) = sY_full U := by
  apply Sigma.hom_ext; intro c
  dsimp only [f_theta_full, sY_full]
  rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, colimit.ι_desc, Cofan.mk_ι_app]
  apply Sigma.hom_ext; intro q
  rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, colimit.ι_desc, Cofan.mk_ι_app, f_theta_comp_over]

theorem isProper_sY_full (U : Design2Setup P p 𝔫) : IsProper (sY_full U) := by
  have : IsProper (Proj.toSpecCoeff (homogeneousSubmodule (σ_full U) U.S.OUnr)) :=
    isProper_proj_toSpecCoeff U.S.OUnr (σ_full U)
  rw [← f_theta_full_over U]
  exact MorphismProperty.comp_mem @IsProper _ _ inferInstance inferInstance

theorem isLocallyNoetherian_Y_full (U : Design2Setup P p 𝔫) : IsLocallyNoetherian (Y_full U) := by
  have : IsProper (sY_full U) := isProper_sY_full U
  exact LocallyOfFiniteType.isLocallyNoetherian (sY_full U)

/-- **Unconditional `S7LevelCoverInput p F 𝔫`** over `U.E` (`U.E.O' = U.S.OUnr`) from `Y_full U`. -/
def levelCover (U : Design2Setup P p 𝔫) : S7LevelCoverInput p F 𝔫 where
  E := U.E
  G := G_full 𝔫
  H₁ := H1_full 𝔫
  eDia := eDia_full 𝔫
  σ := σ_full U
  Y' := Y_full U
  instReducedY' := instIsReduced_Y_full U
  sY' := sY_full U
  σY' := σY_full U
  hσY'_over := hσY_full_over U
  f_theta := f_theta_full U
  instFiniteF := instIsFinite_f_theta_full U
  hf_over := f_theta_full_over U

/-- `G_full`-invariant finite base projection `π_full : Y_full U ⟶ ∐ c, Y_tame_unr U c`. -/
def π_full (U : Design2Setup P p 𝔫) :
    Y_full U ⟶ ∐ fun c : NarrowClassGroup F ↦ Y_tame_unr U c :=
  Sigma.desc fun c ↦ Sigma.desc fun _ ↦
    π_norm U c (L1_field U c) ≫ Sigma.ι (fun c' : NarrowClassGroup F ↦ Y_tame_unr U c') c

theorem compι_comp_π_full (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) (q : Q_cl 𝔫) :
    compι U c q ≫ π_full U =
      π_norm U c (L1_field U c) ≫ Sigma.ι (fun c' : NarrowClassGroup F ↦ Y_tame_unr U c') c := by
  dsimp only [compι, π_full]
  rw [Category.assoc, colimit.ι_desc, Cofan.mk_ι_app, colimit.ι_desc, Cofan.mk_ι_app]

theorem σY_full_comp_π_full (U : Design2Setup P p 𝔫) (g : G_full 𝔫) :
    (σY_full U g).asIso.hom ≫ π_full U = π_full U := by
  apply Sigma.hom_ext; intro c
  apply Sigma.hom_ext; intro q
  change compι U c q ≫ (σY_full U g).asIso.hom ≫ π_full U = compι U c q ≫ π_full U
  rw [← Category.assoc, compι_act, Category.assoc, compι_comp_π_full, compι_comp_π_full,
    ← Category.assoc]
  dsimp only [dPrinDeckAut]
  rw [deckAut_Y_norm_comp_π_norm]

end FullCoverSchemeDef

section FullCoverAbelianOpen

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- Component abelian open `U_{c, q} ⊆ Y_full U`. -/
def compOpen (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) (q : Q_cl 𝔫) :
    (Y_full U).Opens :=
  ((U_norm U c (L1_field U c)).ι ≫ compι U c q).opensRange

/-- Strictly `σY_full`-invariant dense open abelian locus `U_full U ⊆ Y_full U`. -/
def U_full (U : Design2Setup P p 𝔫) : (Y_full U).Opens :=
  ⨆ idx : (Σ _ : NarrowClassGroup F, Q_cl 𝔫), compOpen U idx.1 idx.2

theorem mem_U_full_comp (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) (q : Q_cl 𝔫)
    (y : Y_comp U c) :
    compι U c q y ∈ U_full U ↔ y ∈ U_norm U c (L1_field U c) := by
  constructor
  · intro hx
    obtain ⟨⟨c', q'⟩, ⟨⟨y', hy'⟩, heq⟩⟩ := Opens.mem_iSup.mp hx
    obtain ⟨hc, hq⟩ := compι_injective_pair U heq
    subst hc; subst hq
    have hy : y' = y := (compι U c' q').isOpenEmbedding.injective heq
    exact hy ▸ hy'
  · intro hy
    exact Opens.mem_iSup.mpr ⟨⟨c, q⟩, ⟨⟨y, hy⟩, rfl⟩⟩

theorem isInvariant_U_full (U : Design2Setup P p 𝔫) :
    (U_full U).IsInvariant (σY_full U) := by
  refine Scheme.Opens.isInvariant_iff.mpr fun g ↦ SetLike.ext fun x ↦ ?_
  obtain ⟨c, q, y, rfl⟩ := compι_surjective U x
  change (σY_full U g).asIso.hom (compι U c q y) ∈ U_full U ↔ compι U c q y ∈ U_full U
  rw [← Scheme.Hom.comp_apply, compι_act, Scheme.Hom.comp_apply,
    mem_U_full_comp, mem_U_full_comp]
  exact (isInvariant_U_norm U c (L1_field U c) (dPrinAct_L1 U c)).apply_mem_iff
    (schreierCocycle (D_prin_n 𝔫) g q)

theorem dense_U_full (U : Design2Setup P p 𝔫) : Dense (U_full U : Set (Y_full U)) := by
  rw [dense_iff_inter_open]
  rintro V hV ⟨x, hxV⟩
  obtain ⟨c, q, y, rfl⟩ := compι_surjective U x
  let : AlgebraicGeometry.IsIntegral (Y_comp U c) := isIntegral_Y_norm U c (L1_field U c)
  have hV' : IsOpen ((compι U c q).base ⁻¹' V) := hV.preimage (compι U c q).continuous
  obtain ⟨u, hu⟩ := nonempty_U_norm U c (L1_field U c)
  obtain ⟨z, -, hzV, hzU⟩ :=
    PreirreducibleSpace.isPreirreducible_univ _ _ hV' (U_norm U c (L1_field U c)).isOpen
      ⟨y, trivial, hxV⟩ ⟨u, trivial, hu⟩
  exact ⟨compι U c q z, hzV, (mem_U_full_comp U c q z).mpr hzU⟩

private lemma coheight_le_of_isOpenImmersion {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    (x : X) : Order.coheight x ≤ Order.coheight (f x) := by
  refine Order.coheight_le fun p hp ↦ ?_
  have hstrict : StrictMono f.base := fun a b hab ↦ by
    have hsp : f.base b ⤳ f.base a := (Scheme.le_iff_specializes.mp hab.le).map f.continuous
    refine lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hsp, fun hge ↦ hab.ne ?_⟩
    exact f.isOpenEmbedding.injective
      (Specializes.antisymm (Scheme.le_iff_specializes.mp hge) hsp).eq
  let q : LTSeries Y := p.map f.base hstrict
  have hq : q.head = f x := congrArg f.base hp
  exact hq ▸ Order.length_le_coheight_head (p := q)

/-- **Unconditional `hcodim` on `Y_full U \ U_full U` (`g ≥ 2`):**
every boundary point of `Y_full U` has `2 ≤ Order.coheight x`. -/
theorem two_le_coheight_U_full_boundary (hg : 2 ≤ Module.finrank ℚ F) (U : Design2Setup P p 𝔫)
    {x : Y_full U} (hx : x ∉ U_full U) : 2 ≤ Order.coheight x := by
  obtain ⟨c, q, y, rfl⟩ := compι_surjective U x
  have hy : y ∉ U_norm U c (L1_field U c) := fun h ↦ hx ((mem_U_full_comp U c q y).mpr h)
  exact (two_le_coheight_Y_norm_boundary hg U c (L1_field U c) hy).trans
    (coheight_le_of_isOpenImmersion (compι U c q) y)

/-- Component sub-open `W ⟨c, q⟩ ⊆ (U_full U).toScheme`. -/
def subOpen (U : Design2Setup P p 𝔫) (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫) :
    (U_full U).toScheme.Opens :=
  (U_full U).ι ⁻¹ᵁ compOpen U idx.1 idx.2

theorem pairwise_disjoint_subOpen (U : Design2Setup P p 𝔫) :
    Pairwise (Disjoint on subOpen U) := by
  rintro ⟨c₁, q₁⟩ ⟨c₂, q₂⟩ hne
  change Disjoint (subOpen U ⟨c₁, q₁⟩) (subOpen U ⟨c₂, q₂⟩)
  rw [disjoint_iff]
  apply SetLike.ext; rintro ⟨x, hx⟩
  change (x ∈ compOpen U c₁ q₁ ∧ x ∈ compOpen U c₂ q₂) ↔ False
  rw [iff_false]
  rintro ⟨⟨⟨y₁, _⟩, h₁⟩, ⟨⟨y₂, _⟩, h₂⟩⟩
  obtain ⟨hc, hq⟩ := compι_injective_pair U (h₁.trans h₂.symm)
  exact hne (Sigma.ext hc (heq_of_eq hq))

theorem iSup_subOpen (U : Design2Setup P p 𝔫) : ⨆ idx, subOpen U idx = ⊤ := by
  apply top_unique; rintro ⟨x, hx⟩ _
  obtain ⟨idx, hidx⟩ := Opens.mem_iSup.mp hx
  exact Opens.mem_iSup.mpr ⟨idx, hidx⟩

theorem subOpenIso_range (U : Design2Setup P p 𝔫) (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫) :
    Set.range ((subOpen U idx).ι ≫ (U_full U).ι).base =
      Set.range ((U_norm U idx.1 (L1_field U idx.1)).ι ≫ compι U idx.1 idx.2).base := by
  ext x; constructor
  · rintro ⟨⟨⟨z, hz⟩, hz'⟩, rfl⟩; exact hz'
  · rintro ⟨y, rfl⟩
    have hmem : ((U_norm U idx.1 (L1_field U idx.1)).ι ≫ compι U idx.1 idx.2) y ∈ U_full U :=
      Opens.mem_iSup.mpr ⟨idx, ⟨y, rfl⟩⟩
    exact ⟨⟨⟨_, hmem⟩, ⟨y, rfl⟩⟩, rfl⟩

/-- Open-immersion isomorphism `(subOpen U ⟨c, q⟩).toScheme ≅ (U_norm U c (L1_field U c)).toScheme`. -/
def subOpenIso (U : Design2Setup P p 𝔫) (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫) :
    (subOpen U idx).toScheme ≅ (U_norm U idx.1 (L1_field U idx.1)).toScheme :=
  IsOpenImmersion.isoOfRangeEq
    ((subOpen U idx).ι ≫ (U_full U).ι)
    ((U_norm U idx.1 (L1_field U idx.1)).ι ≫ compι U idx.1 idx.2)
    (subOpenIso_range U idx)

theorem subOpenIso_hom_comp (U : Design2Setup P p 𝔫) (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫) :
    (subOpenIso U idx).hom ≫ (U_norm U idx.1 (L1_field U idx.1)).ι ≫ compι U idx.1 idx.2 =
      (subOpen U idx).ι ≫ (U_full U).ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ (subOpenIso_range U idx)

end FullCoverAbelianOpen

end Lib.HilbertModularForms.Silliman.ConstTerm.FullCover
