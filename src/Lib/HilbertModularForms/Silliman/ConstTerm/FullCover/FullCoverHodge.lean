module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.DiamondHodgeLin
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.DiamondHodgeLinComplex
public import Lib.HilbertModularForms.Silliman.ConstTerm.DisjointLinearization
public import Lib.HilbertModularForms.Silliman.ConstTerm.FullCover.FullCoverScheme
public import Lib.HilbertModularForms.Silliman.ConstTerm.LinearizationBaseChange
public import TauCeti.AlgebraicGeometry.Modules.Clopen
import Mathlib.Tactic.Ext

/-!
# `G`-Linearized Hodge and Theta Sheaves and `S7HodgeSheafOData` on `Y_full`

Builds on `FullCoverScheme` to produce:
1. `lineBundleClass_eq_of_disjointOpenCover`: global `LineBundleClass` equality on any scheme
   covered by pairwise disjoint opens (via `TauCeti.AlgebraicGeometry.Scheme.Modules.clopenCoverProductIso`).
2. `ω_full U` and `linω_full U`: glued Hodge invertible sheaf on `(U_full U).toScheme` and its
   exact `G_full 𝔫`-linearization via `DisjointFiberLinData`, together with
   `lineBundleClass_ω_full_invariant`.
3. `ℒ_even_full U` and `linℒ_even_full U`: glued ample even-weight theta line bundle on `Y_full U`
   and its exact `G_full 𝔫`-linearization.
4. `hodgeSheafOData`: constructs `S7HodgeSheafOData (levelCover U) Q` for any
   `Q : S7QuotientProjModel (levelCover U)` whenever `2 ≤ Module.finrank ℚ F`.
5. Diamond-linearization gluing `gluedRMDiamondHodgeLin` and complex compatibility.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits NumberField
  TopologicalSpace TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
  TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
open scoped Classical Function nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.FullCover

section DisjointOpenLineBundle

/-- Functorial isomorphism `disjointGlue W M ≅ disjointGlue W N` from component isomorphisms. -/
def disjointGlueMapIso {X : Scheme.{0}} {J : Type} (W : J → X.Opens)
    {M N : ∀ j, (W j).toScheme.Modules} (e : ∀ j, M j ≅ N j) :
    disjointGlue W M ≅ disjointGlue W N where
  hom := disjointGlue.lift W N fun j ↦
    disjointGlue.π W M j ≫ (Scheme.Modules.pushforward (W j).ι).map (e j).hom
  inv := disjointGlue.lift W M fun j ↦
    disjointGlue.π W N j ≫ (Scheme.Modules.pushforward (W j).ι).map (e j).inv
  hom_inv_id := by
    apply disjointGlue.hom_ext; intro j
    rw [Category.assoc, disjointGlue.lift_π, disjointGlue.lift_π_assoc, Category.assoc,
      ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply disjointGlue.hom_ext; intro j
    rw [Category.assoc, disjointGlue.lift_π, disjointGlue.lift_π_assoc, Category.assoc,
      ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.comp_id, Category.id_comp]

/-- Two invertible sheaves on a scheme covered by pairwise disjoint opens `W : J → X.Opens` have
equal `LineBundleClass` as soon as their pullbacks along every `(W j).ι` agree. -/
theorem lineBundleClass_eq_of_disjointOpenCover {X : Scheme.{0}} {J : Type}
    (W : J → X.Opens) (hdisj : Pairwise (Disjoint on W)) (hcover : ⨆ j, W j = ⊤)
    (L₁ L₂ : InvertibleSheaf X)
    (h : ∀ j : J, LineBundleClass.pullback (W j).ι (LineBundleClass.mk L₁) =
      LineBundleClass.pullback (W j).ι (LineBundleClass.mk L₂)) :
    LineBundleClass.mk L₁ = LineBundleClass.mk L₂ := by
  have he : ∀ j : J, Nonempty (L₁.obj.restrict (W j).ι ≅ L₂.obj.restrict (W j).ι) := fun j ↦ by
    have hj := h j
    rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk] at hj
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hj
    exact ⟨(Scheme.Modules.restrictFunctorIsoPullback (W j).ι).app L₁.obj ≪≫ e ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback (W j).ι).app L₂.obj).symm⟩
  exact LineBundleClass.mk_eq_mk_iff.mpr
    ⟨clopenCoverProductIso W hcover hdisj L₁.obj ≪≫
      disjointGlueMapIso W (fun j ↦ (he j).some) ≪≫
      (clopenCoverProductIso W hcover hdisj L₂.obj).symm⟩

/-- Pullback of `invertibleSheafDisjointGlue W hdisj hcover ω` along `(W j).ι` matches `ω j`. -/
theorem pullback_invertibleSheafDisjointGlue {X : Scheme.{0}} {J : Type}
    (W : J → X.Opens) (hdisj : Pairwise (Disjoint on W)) (hcover : ⨆ j, W j = ⊤)
    (ω : ∀ j, InvertibleSheaf (W j).toScheme) (j : J) :
    LineBundleClass.pullback (W j).ι
        (LineBundleClass.mk (invertibleSheafDisjointGlue W hdisj hcover ω)) =
      LineBundleClass.mk (ω j) := by
  rw [LineBundleClass.pullback_mk]
  exact LineBundleClass.mk_eq_mk_iff.mpr
    ⟨((Scheme.Modules.restrictFunctorIsoPullback (W j).ι).app
        (invertibleSheafDisjointGlue W hdisj hcover ω).obj).symm ≪≫
      restrictDisjointGlueIso (fun k ↦ (ω k).obj) hdisj j⟩

end DisjointOpenLineBundle

section FullCoverHodgeSheaf

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- Glued Hodge invertible sheaf `ω_full U` on `(U_full U).toScheme`. -/
def ω_full (U : Design2Setup P p 𝔫) : InvertibleSheaf (U_full U).toScheme :=
  invertibleSheafDisjointGlue (subOpen U) (pairwise_disjoint_subOpen U) (iSup_subOpen U)
    fun idx ↦ (InvertibleSheaf.pullback (subOpenIso U idx).hom).obj
      (ω_norm U idx.1 (L1_field U idx.1))

/-- Glued `G_full 𝔫`-linearization on `(ω_full U).obj` via `DisjointFiberLinData`. -/
def linω_full (U : Design2Setup P p 𝔫) :
    SheafLinearization (restrictAction (σY_full U) (isInvariant_U_full U)) (ω_full U).obj := by
  let U' := U_full U
  have hU' := isInvariant_U_full U
  let W := subOpen U
  let U₀ : NarrowClassGroup F → Scheme.{0} := fun c ↦ (U_norm U c (L1_field U c)).toScheme
  let f : ∀ idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫, (W idx).toScheme ⟶ U₀ idx.1 :=
    fun idx ↦ (subOpenIso U idx).hom
  let ℳ₀ : ∀ c : NarrowClassGroup F, (U₀ c).Modules := fun c ↦ (ω_norm U c (L1_field U c)).obj
  let B : NarrowClassGroup F → Type := fun _ ↦ D_prin_n 𝔫
  let σ₀ : ∀ c : NarrowClassGroup F, B c →* Aut (U₀ c) := fun c ↦
    restrictAction (dPrinDeckAut U c) (isInvariant_U_norm U c (L1_field U c) (dPrinAct_L1 U c))
  let L₀ : ∀ c : NarrowClassGroup F, SheafLinearization (σ₀ c) (ℳ₀ c) := fun c ↦
    linω_norm U c (L1_field U c) (dPrinAct_L1 U c)
  let actQ (_ : NarrowClassGroup F) : G_full 𝔫 →* Equiv.Perm (Q_cl 𝔫) :=
    { toFun := fun g ↦ MulAction.toPerm g
      map_one' := by ext q; exact one_smul (G_full 𝔫) q
      map_mul' := fun g₁ g₂ ↦ by ext q; exact mul_smul g₁ g₂ q }
  let φ (g : G_full 𝔫) (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫) :
      (W idx).toScheme ⟶ (W ⟨idx.1, actQ idx.1 g idx.2⟩).toScheme :=
    (subOpenIso U idx).hom ≫
      (σ₀ idx.1 (schreierCocycle (D_prin_n 𝔫) g idx.2)).asIso.hom ≫
      (subOpenIso U ⟨idx.1, actQ idx.1 g idx.2⟩).inv
  have hφ (g : G_full 𝔫) (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫) :
      φ g idx ≫ (W ⟨idx.1, actQ idx.1 g idx.2⟩).ι =
        (W idx).ι ≫ (restrictAction (σY_full U) hU' g).asIso.hom := by
    rw [← cancel_mono U'.ι]
    have hrU := restrictAction_hom_ι (σY_full U) hU' g
    have hr0 := restrictAction_hom_ι
      (deckAut_Y_norm U idx.1 (L1_field U idx.1) (dPrinAct_L1 U idx.1))
      (isInvariant_U_norm U idx.1 (L1_field U idx.1) (dPrinAct_L1 U idx.1))
      (schreierCocycle (D_prin_n 𝔫) g idx.2)
    have hact := compι_act U g idx.1 idx.2
    dsimp only [dPrinDeckAut] at hact
    dsimp only [φ, σ₀, dPrinDeckAut]
    simp only [Category.assoc]
    rw [hrU, ← subOpenIso_hom_comp U ⟨idx.1, actQ idx.1 g idx.2⟩, Iso.inv_hom_id_assoc]
    dsimp only [actQ, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [MulAction.toPerm_apply, ← Category.assoc _ (U_norm U idx.1 (L1_field U idx.1)).ι, hr0,
      Category.assoc, ← hact, ← Category.assoc, ← Category.assoc,
      Category.assoc (subOpenIso U idx).hom, subOpenIso_hom_comp U idx, Category.assoc]
  let γ (g : G_full 𝔫) (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫) : B idx.1 :=
    schreierCocycle (D_prin_n 𝔫) g (g⁻¹ • idx.2)
  have hγ_one (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫) : γ 1 idx = 1 := by
    dsimp only [γ]; exact schreierCocycle_one (D_prin_n 𝔫) _
  have hγ_mul (g₁ g₂ : G_full 𝔫) (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫) :
      γ (g₁ * g₂) idx = γ g₁ idx * γ g₂ ⟨idx.1, actQ idx.1 g₁⁻¹ idx.2⟩ := by
    dsimp only [γ, actQ]
    rw [schreierCocycle_mul]
    have h1 : g₂ • ((g₁ * g₂)⁻¹ • idx.2) = g₁⁻¹ • idx.2 := by
      rw [mul_inv_rev, mul_smul, smul_inv_smul]
    have h2 : (g₁ * g₂)⁻¹ • idx.2 = g₂⁻¹ • (g₁⁻¹ • idx.2) := by
      rw [mul_inv_rev, mul_smul]
    rw [h1, h2]; rfl
  have hcomm (g : G_full 𝔫) (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫) :
      φ g⁻¹ idx ≫ f ⟨idx.1, actQ idx.1 g⁻¹ idx.2⟩ = f idx ≫ (σ₀ idx.1 (γ g idx)⁻¹).asIso.hom := by
    dsimp only [φ, f, γ]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, ← schreierCocycle_inv]
  let D : DisjointFiberLinData (restrictAction (σY_full U) hU') W U₀ f ℳ₀ B σ₀ L₀ :=
    { actQ := actQ, φ := φ, hφ := hφ, γ := γ, hγ_one := hγ_one, hγ_mul := hγ_mul, hcomm := hcomm }
  exact D.toSheafLinearization

/-- `LineBundleClass.mk (ω_full U)` is strictly invariant under `restrictAction (σY_full U)`. -/
theorem lineBundleClass_ω_full_invariant (U : Design2Setup P p 𝔫) (g : G_full 𝔫) :
    LineBundleClass.pullback
        (restrictAction (σY_full U) (isInvariant_U_full U) g⁻¹).asIso.hom
        (LineBundleClass.mk (ω_full U)) =
      LineBundleClass.mk (ω_full U) := by
  rw [LineBundleClass.pullback_mk]
  refine lineBundleClass_eq_of_disjointOpenCover (subOpen U) (pairwise_disjoint_subOpen U)
    (iSup_subOpen U) _ _ fun idx ↦ ?_
  let idx' : Σ _ : NarrowClassGroup F, Q_cl 𝔫 := ⟨idx.1, g⁻¹ • idx.2⟩
  let σ₀ := restrictAction (dPrinDeckAut U idx.1)
    (isInvariant_U_norm U idx.1 (L1_field U idx.1) (dPrinAct_L1 U idx.1))
  let δ : D_prin_n 𝔫 := schreierCocycle (D_prin_n 𝔫) g⁻¹ idx.2
  let φ : (subOpen U idx).toScheme ⟶ (subOpen U idx').toScheme :=
    (subOpenIso U idx).hom ≫ (σ₀ δ).asIso.hom ≫ (subOpenIso U idx').inv
  have hφ : φ ≫ (subOpen U idx').ι =
      (subOpen U idx).ι ≫ (restrictAction (σY_full U) (isInvariant_U_full U) g⁻¹).asIso.hom := by
    rw [← cancel_mono (U_full U).ι]
    have hrU := restrictAction_hom_ι (σY_full U) (isInvariant_U_full U) g⁻¹
    have hr0 := restrictAction_hom_ι
      (deckAut_Y_norm U idx.1 (L1_field U idx.1) (dPrinAct_L1 U idx.1))
      (isInvariant_U_norm U idx.1 (L1_field U idx.1) (dPrinAct_L1 U idx.1)) δ
    have hact := compι_act U g⁻¹ idx.1 idx.2
    dsimp only [dPrinDeckAut] at hact
    dsimp only [φ, σ₀, dPrinDeckAut]
    simp only [Category.assoc]
    rw [hrU, ← subOpenIso_hom_comp U idx', Iso.inv_hom_id_assoc]
    dsimp only [idx']
    rw [← Category.assoc _ (U_norm U idx.1 (L1_field U idx.1)).ι, hr0, Category.assoc, ← hact,
      ← Category.assoc, ← Category.assoc, Category.assoc (subOpenIso U idx).hom,
      subOpenIso_hom_comp U idx, Category.assoc]
  rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, ← hφ,
    ← LineBundleClass.pullback_comp]
  dsimp only [ω_full]
  rw [pullback_invertibleSheafDisjointGlue, pullback_invertibleSheafDisjointGlue]
  dsimp only [ω_norm]
  have hcomp : φ ≫ (subOpenIso U idx').hom ≫ U_norm_to_unramifiedCurve U idx.1 (L1_field U idx.1) =
      (subOpenIso U idx).hom ≫ U_norm_to_unramifiedCurve U idx.1 (L1_field U idx.1) := by
    dsimp only [φ, σ₀, dPrinDeckAut]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      restrictDeckAut_U_norm_comp_toUnramifiedCurve]
  simp only [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp]
  exact congrArg (fun f ↦ LineBundleClass.pullback f (LineBundleClass.mk (ω_tame_unr U idx.1))) hcomp

/-- **Unconditional `S7HodgeSheafOData (levelCover U) Q` (`g ≥ 2`):**
bundles normality of `Y_full U`, invariant dense codim-`≥ 2` open `U_full U`, glued Hodge
invertible sheaf `ω_full U`, and exact `G_full 𝔫`-linearization `linω_full U`. -/
def hodgeSheafOData (hg : 2 ≤ Module.finrank ℚ F) (U : Design2Setup P p 𝔫)
    (Q : S7QuotientProjModel (levelCover U)) (m : ℕ) (hm : 0 < m) :
    S7HodgeSheafOData (levelCover U) Q where
  hNormalY' := instIsNormalScheme_Y_full U
  U' := U_full U
  hU'_inv := isInvariant_U_full U
  hU'_dense := dense_U_full U
  hU'_codim := fun _ hx ↦ two_le_coheight_U_full_boundary hg U hx
  ω := ω_full U
  linω := linω_full U
  m := m
  hm := hm

end FullCoverHodgeSheaf

section FullCoverThetaSheaf

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- Component open `Y_{c, q} := (compι U c q).opensRange ⊆ Y_full U`. -/
def yCompOpen (U : Design2Setup P p 𝔫) (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫) :
    (Y_full U).Opens :=
  (compι U idx.1 idx.2).opensRange

theorem pairwise_disjoint_yCompOpen (U : Design2Setup P p 𝔫) :
    Pairwise (Disjoint on yCompOpen U) := by
  rintro ⟨c₁, q₁⟩ ⟨c₂, q₂⟩ hne
  change Disjoint (yCompOpen U ⟨c₁, q₁⟩) (yCompOpen U ⟨c₂, q₂⟩)
  rw [disjoint_iff]
  apply SetLike.ext; intro x
  change (x ∈ yCompOpen U ⟨c₁, q₁⟩ ∧ x ∈ yCompOpen U ⟨c₂, q₂⟩) ↔ False
  rw [iff_false]
  rintro ⟨⟨y₁, h₁⟩, ⟨y₂, h₂⟩⟩
  obtain ⟨hc, hq⟩ := compι_injective_pair U (h₁.trans h₂.symm)
  exact hne (Sigma.ext hc (heq_of_eq hq))

theorem iSup_yCompOpen (U : Design2Setup P p 𝔫) : ⨆ idx, yCompOpen U idx = ⊤ := by
  apply top_unique; intro x _
  obtain ⟨c, q, y, rfl⟩ := compι_surjective U x
  exact Opens.mem_iSup.mpr ⟨⟨c, q⟩, ⟨y, rfl⟩⟩

theorem yCompOpenIso_range (U : Design2Setup P p 𝔫) (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫) :
    Set.range (yCompOpen U idx).ι.base = Set.range (compι U idx.1 idx.2).base := by
  rw [Scheme.Opens.range_ι]; rfl

/-- Open-immersion isomorphism `(yCompOpen U ⟨c, q⟩).toScheme ≅ Y_comp U c`. -/
def yCompOpenIso (U : Design2Setup P p 𝔫) (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫) :
    (yCompOpen U idx).toScheme ≅ Y_comp U idx.1 :=
  IsOpenImmersion.isoOfRangeEq (yCompOpen U idx).ι (compι U idx.1 idx.2) (yCompOpenIso_range U idx)

theorem yCompOpenIso_hom_comp (U : Design2Setup P p 𝔫) (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫) :
    (yCompOpenIso U idx).hom ≫ compι U idx.1 idx.2 = (yCompOpen U idx).ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ (yCompOpenIso_range U idx)

/-- Glued ample even-weight theta line bundle `ℒ_even_full U` on `Y_full U`. -/
def ℒ_even_full (U : Design2Setup P p 𝔫) : InvertibleSheaf (Y_full U) :=
  invertibleSheafDisjointGlue (yCompOpen U) (pairwise_disjoint_yCompOpen U) (iSup_yCompOpen U)
    fun idx ↦ (InvertibleSheaf.pullback (yCompOpenIso U idx).hom).obj
      (ℒ_even_norm U idx.1 (L1_field U idx.1))

/-- Glued `G_full 𝔫`-linearization on `(ℒ_even_full U).obj` via `DisjointFiberLinData`. -/
def linℒ_even_full (U : Design2Setup P p 𝔫) :
    SheafLinearization (σY_full U) (ℒ_even_full U).obj := by
  let W := yCompOpen U
  let U₀ : NarrowClassGroup F → Scheme.{0} := fun c ↦ Y_comp U c
  let f : ∀ idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫, (W idx).toScheme ⟶ U₀ idx.1 :=
    fun idx ↦ (yCompOpenIso U idx).hom
  let ℳ₀ : ∀ c : NarrowClassGroup F, (U₀ c).Modules := fun c ↦ (ℒ_even_norm U c (L1_field U c)).obj
  let B : NarrowClassGroup F → Type := fun _ ↦ D_prin_n 𝔫
  let σ₀ : ∀ c : NarrowClassGroup F, B c →* Aut (U₀ c) := fun c ↦ dPrinDeckAut U c
  let L₀ : ∀ c : NarrowClassGroup F, SheafLinearization (σ₀ c) (ℳ₀ c) := fun c ↦
    linℒ_even_norm U c (L1_field U c) (dPrinAct_L1 U c)
  let actQ (_ : NarrowClassGroup F) : G_full 𝔫 →* Equiv.Perm (Q_cl 𝔫) :=
    { toFun := fun g ↦ MulAction.toPerm g
      map_one' := by ext q; exact one_smul (G_full 𝔫) q
      map_mul' := fun g₁ g₂ ↦ by ext q; exact mul_smul g₁ g₂ q }
  let φ (g : G_full 𝔫) (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫) :
      (W idx).toScheme ⟶ (W ⟨idx.1, actQ idx.1 g idx.2⟩).toScheme :=
    (yCompOpenIso U idx).hom ≫
      (σ₀ idx.1 (schreierCocycle (D_prin_n 𝔫) g idx.2)).asIso.hom ≫
      (yCompOpenIso U ⟨idx.1, actQ idx.1 g idx.2⟩).inv
  have hφ (g : G_full 𝔫) (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫) :
      φ g idx ≫ (W ⟨idx.1, actQ idx.1 g idx.2⟩).ι = (W idx).ι ≫ (σY_full U g).asIso.hom := by
    dsimp only [φ, σ₀]
    rw [Category.assoc, Category.assoc, ← yCompOpenIso_hom_comp U ⟨idx.1, actQ idx.1 g idx.2⟩,
      Iso.inv_hom_id_assoc]
    dsimp only [actQ, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [MulAction.toPerm_apply, ← compι_act U g idx.1 idx.2, ← Category.assoc,
      yCompOpenIso_hom_comp U idx]
  let γ (g : G_full 𝔫) (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫) : B idx.1 :=
    schreierCocycle (D_prin_n 𝔫) g (g⁻¹ • idx.2)
  have hγ_one (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫) : γ 1 idx = 1 := by
    dsimp only [γ]; exact schreierCocycle_one (D_prin_n 𝔫) _
  have hγ_mul (g₁ g₂ : G_full 𝔫) (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫) :
      γ (g₁ * g₂) idx = γ g₁ idx * γ g₂ ⟨idx.1, actQ idx.1 g₁⁻¹ idx.2⟩ := by
    dsimp only [γ, actQ]; rw [schreierCocycle_mul]
    have h1 : g₂ • ((g₁ * g₂)⁻¹ • idx.2) = g₁⁻¹ • idx.2 := by
      rw [mul_inv_rev, mul_smul, smul_inv_smul]
    have h2 : (g₁ * g₂)⁻¹ • idx.2 = g₂⁻¹ • (g₁⁻¹ • idx.2) := by rw [mul_inv_rev, mul_smul]
    rw [h1, h2]; rfl
  have hcomm (g : G_full 𝔫) (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫) :
      φ g⁻¹ idx ≫ f ⟨idx.1, actQ idx.1 g⁻¹ idx.2⟩ = f idx ≫ (σ₀ idx.1 (γ g idx)⁻¹).asIso.hom := by
    dsimp only [φ, f, γ]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, ← schreierCocycle_inv]
  let D : DisjointFiberLinData (σY_full U) W U₀ f ℳ₀ B σ₀ L₀ :=
    { actQ := actQ, φ := φ, hφ := hφ, γ := γ, hγ_one := hγ_one, hγ_mul := hγ_mul, hcomm := hcomm }
  exact D.toSheafLinearization

end FullCoverThetaSheaf

section PieceBDiamondHook

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- Piece B equivariant gluing hook: given ANY prime-to-`p` RM ideal-quotient diamond data
`R c : RMDiamondIsogenyData U c (σU c)` on each `unramifiedCurve U c` lifting equivariantly to
`U_norm U c (L1_field U c)` and compatible with a fiberwise `G`-action on `U_full U`, glues into
a `G`-linearization on `(ω_full U).obj`. -/
def gluedRMDiamondHodgeLin (U : Design2Setup P p 𝔫) {G : Type} [Group G]
    (σU_full : G →* Aut (U_full U).toScheme)
    (B : NarrowClassGroup F → Type) [∀ c, Group (B c)]
    (σU : ∀ c, B c →* Aut (unramifiedCurve U c))
    (σ₀ : ∀ c, B c →* Aut (U_norm U c (L1_field U c)).toScheme)
    (hf : ∀ c b, (σ₀ c b).asIso.hom ≫ U_norm_to_unramifiedCurve U c (L1_field U c) =
      U_norm_to_unramifiedCurve U c (L1_field U c) ≫ (σU c b).asIso.hom)
    (R : ∀ c, RMDiamondIsogenyData U c (σU c))
    (actQ : ∀ _ : NarrowClassGroup F, G →* Equiv.Perm (Q_cl 𝔫))
    (φ : ∀ (g : G) (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫),
      (subOpen U idx).toScheme ⟶ (subOpen U ⟨idx.1, actQ idx.1 g idx.2⟩).toScheme)
    (hφ : ∀ g idx, φ g idx ≫ (subOpen U ⟨idx.1, actQ idx.1 g idx.2⟩).ι =
      (subOpen U idx).ι ≫ (σU_full g).asIso.hom)
    (γ : G → (idx : Σ _ : NarrowClassGroup F, Q_cl 𝔫) → B idx.1)
    (hγ_one : ∀ idx, γ 1 idx = 1)
    (hγ_mul : ∀ g₁ g₂ idx, γ (g₁ * g₂) idx = γ g₁ idx * γ g₂ ⟨idx.1, actQ idx.1 g₁⁻¹ idx.2⟩)
    (hcomm : ∀ g idx, φ g⁻¹ idx ≫ (subOpenIso U ⟨idx.1, actQ idx.1 g⁻¹ idx.2⟩).hom =
      (subOpenIso U idx).hom ≫ (σ₀ idx.1 (γ g idx)⁻¹).asIso.hom) :
    SheafLinearization σU_full (ω_full U).obj :=
  let L₀ : ∀ c, SheafLinearization (σ₀ c) (ω_norm U c (L1_field U c)).obj := fun c ↦
    mkRMDiamondHodgeLinearizationCover U c (U_norm_to_unramifiedCurve U c (L1_field U c)) (hf c) (R c)
  let D : DisjointFiberLinData σU_full (subOpen U)
      (fun c ↦ (U_norm U c (L1_field U c)).toScheme) (fun idx ↦ (subOpenIso U idx).hom)
      (fun c ↦ (ω_norm U c (L1_field U c)).obj) B σ₀ L₀ :=
    { actQ := actQ, φ := φ, hφ := hφ, γ := γ, hγ_one := hγ_one, hγ_mul := hγ_mul, hcomm := hcomm }
  D.toSheafLinearization

end PieceBDiamondHook

end Lib.HilbertModularForms.Silliman.ConstTerm.FullCover
