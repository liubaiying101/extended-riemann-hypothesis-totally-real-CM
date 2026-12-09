module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.CatTrace
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-!
# Trace Splitting for Finite Locally Free Morphisms

For a finite locally free morphism `f : X ⟶ Y` (`[IsFinite f] [Flat f] [LocallyOfFinitePresentation f]`)
of constant rank `N` with `IsUnit (N : Γ(Y, ⊤))`:
1. Proves `catTraceOf (𝟙 E.obj) = N • 𝟙 (𝟙_ Y.Modules)` for any `E : FiniteLocallyFreeSheaf Y`
   of constant rank `N`.
2. Constructs `algebraTrace f : f_* 𝒪_X ⟶ 𝒪_Y` satisfying `unit ≫ algebraTrace f = N • 𝟙 𝒪_Y`,
   and divides by `N` to split `𝒪_Y ↪ f_* 𝒪_X` globally.
3. Deduces that for any `E : FiniteLocallyFreeSheaf Y` and `q : ℕ`,
   `Subsingleton (Cohomology (f^* E) q) → Subsingleton (Cohomology E q)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  BraidedCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

universe u

section VectorBundleTrace

/-- On any free sheaf `free Y I`, the categorical trace of `𝟙` equals `(Fintype.card I) • 𝟙`. -/
lemma catTraceOf_free_id (Y : Scheme.{u}) (I : Type u) [Fintype I] :
    @catTraceOf Y.Modules _ _ _ (FiniteLocallyFreeSheaf.free Y I).obj
      (FiniteLocallyFreeSheaf.dual (FiniteLocallyFreeSheaf.free Y I)).obj
      (FiniteLocallyFreeSheaf.exactPairingObjDual _) (𝟙 _) =
      (Fintype.card I : ℕ) • 𝟙 (𝟙_ Y.Modules) := by
  classical
  let E := FiniteLocallyFreeSheaf.free Y I
  let _ : ExactPairing E.obj (FiniteLocallyFreeSheaf.dual E).obj :=
    FiniteLocallyFreeSheaf.exactPairingObjDual E
  let b := FiniteLocallyFreeSheaf.freeBicone Y I
  have hbilim : b.IsBilimit := FiniteLocallyFreeSheaf.isBilimitFreeBicone Y I
  have hsum : (𝟙 b.pt : b.pt ⟶ b.pt) = ∑ i : I, b.π i ≫ b.ι i := by
    refine hbilim.isColimit.hom_ext fun i ↦ ?_
    change b.ι i.as ≫ 𝟙 b.pt = b.ι i.as ≫ ∑ j : I, b.π j ≫ b.ι j
    rw [Category.comp_id, Preadditive.comp_sum]
    rw [Finset.sum_eq_single i.as]
    · rw [← Category.assoc, b.ι_π]; simp
    · intro j _ hji
      rw [← Category.assoc, b.ι_π]; simp [hji.symm]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  have hadd : ∀ f g : E.obj ⟶ E.obj,
      catTraceOf (Y := (FiniteLocallyFreeSheaf.dual E).obj) (f + g) =
      catTraceOf (Y := (FiniteLocallyFreeSheaf.dual E).obj) f +
      catTraceOf (Y := (FiniteLocallyFreeSheaf.dual E).obj) g := fun f g ↦ by
    simp [catTraceOf, Preadditive.add_comp, Preadditive.comp_add]
  have hzero : catTraceOf (Y := (FiniteLocallyFreeSheaf.dual E).obj) (0 : E.obj ⟶ E.obj) = 0 := by
    simp [catTraceOf]
  let φ : (E.obj ⟶ E.obj) →+ (𝟙_ Y.Modules ⟶ 𝟙_ Y.Modules) :=
    { toFun := catTraceOf (Y := (FiniteLocallyFreeSheaf.dual E).obj)
      map_zero' := hzero
      map_add' := hadd }
  change φ (𝟙 b.pt) = _
  rw [hsum, map_sum]
  have heach : ∀ i : I, φ (b.π i ≫ b.ι i) = 𝟙 (𝟙_ Y.Modules) := fun i ↦ by
    change catTraceOf (Y := (FiniteLocallyFreeSheaf.dual E).obj) (b.π i ≫ b.ι i) = _
    rw [catTraceOf_comp_comm (B' := 𝟙_ Y.Modules) (b.π i) (b.ι i), b.ι_π]
    simpa using catTraceOf_id_unit (C := Y.Modules)
  simp [heach]

/-- On any `E : FiniteLocallyFreeSheaf Y` of constant rank `N`, `catTraceOf (𝟙 E.obj) = N • 𝟙`. -/
theorem catTraceOf_id_eq_rank_nsmul {Y : Scheme.{u}} (E : FiniteLocallyFreeSheaf Y) {N : ℕ}
    (hN : ∀ y : Y, E.rank y = N) :
    @catTraceOf Y.Modules _ _ _ E.obj (FiniteLocallyFreeSheaf.dual E).obj
      (FiniteLocallyFreeSheaf.exactPairingObjDual E) (𝟙 E.obj) =
      N • 𝟙 (𝟙_ Y.Modules) := by
  let _ : ExactPairing E.obj (FiniteLocallyFreeSheaf.dual E).obj :=
    FiniteLocallyFreeSheaf.exactPairingObjDual E
  let lhs : 𝟙_ Y.Modules ⟶ 𝟙_ Y.Modules :=
    catTraceOf (Y := (FiniteLocallyFreeSheaf.dual E).obj) (𝟙 E.obj)
  let rhs : 𝟙_ Y.Modules ⟶ 𝟙_ Y.Modules := N • 𝟙 (𝟙_ Y.Modules)
  have hloc : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
      (Scheme.Modules.pullback U.ι).map lhs = (Scheme.Modules.pullback U.ι).map rhs := by
    intro y
    obtain ⟨U, hyU, σ, hσ_iso, hσ_fin⟩ := E.exists_generatingSections y
    have hcard : Nat.card σ.I = N := by
      rw [← E.rank_apply_eq_natCard hyU σ, hN y]
    let _ : Fintype σ.I := Fintype.ofFinite σ.I
    have hft : Fintype.card σ.I = N := by rwa [← Nat.card_eq_fintype_card]
    refine ⟨U, hyU, ?_⟩
    let efree : (Scheme.Modules.pullback U.ι).obj E.obj ≅
        (FiniteLocallyFreeSheaf.free U.toScheme σ.I).obj :=
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app E.obj).symm ≪≫
        restrictIsoFreeOfOverIsoFree E.obj U (asIso σ.π).symm ≪≫
        eqToIso (FiniteLocallyFreeSheaf.free_obj U.toScheme σ.I).symm
    let pPull : ExactPairing ((Scheme.Modules.pullback U.ι).obj E.obj)
        ((Scheme.Modules.pullback U.ι).obj (FiniteLocallyFreeSheaf.dual E).obj) :=
      (Scheme.Modules.pullback U.ι).mapExactPairing E.obj (FiniteLocallyFreeSheaf.dual E).obj
    have hF : (Scheme.Modules.pullback U.ι).map lhs =
        (Functor.OplaxMonoidal.η (Scheme.Modules.pullback U.ι)) ≫
          @catTraceOf U.toScheme.Modules _ _ _ ((Scheme.Modules.pullback U.ι).obj E.obj)
            ((Scheme.Modules.pullback U.ι).obj (FiniteLocallyFreeSheaf.dual E).obj) pPull
            (𝟙 ((Scheme.Modules.pullback U.ι).obj E.obj)) ≫
          (Functor.LaxMonoidal.ε (Scheme.Modules.pullback U.ι)) := by
      have h1 := @catTraceOf_map Y.Modules _ _ _ U.toScheme.Modules _ _ _
        (Scheme.Modules.pullback U.ι) _ E.obj (FiniteLocallyFreeSheaf.dual E).obj _
        ((Scheme.Modules.pullback U.ι).obj (FiniteLocallyFreeSheaf.dual E).obj) pPull (𝟙 E.obj)
      rw [CategoryTheory.Functor.map_id] at h1
      have h2 := congrArg (fun k ↦ Functor.OplaxMonoidal.η (Scheme.Modules.pullback U.ι) ≫ k ≫
        Functor.LaxMonoidal.ε (Scheme.Modules.pullback U.ι)) h1
      simp only [Category.assoc, Functor.Monoidal.η_ε_assoc, Functor.Monoidal.η_ε,
        Category.comp_id] at h2
      exact h2.symm
    have htr_free :
        @catTraceOf U.toScheme.Modules _ _ _ ((Scheme.Modules.pullback U.ι).obj E.obj)
          ((Scheme.Modules.pullback U.ι).obj (FiniteLocallyFreeSheaf.dual E).obj) pPull
          (𝟙 ((Scheme.Modules.pullback U.ι).obj E.obj)) =
        (Fintype.card σ.I : ℕ) • 𝟙 (𝟙_ U.toScheme.Modules) := by
      rw [show (𝟙 ((Scheme.Modules.pullback U.ι).obj E.obj)) = efree.hom ≫ efree.inv by simp]
      rw [@catTraceOf_comp_comm U.toScheme.Modules _ _ _ _ _ _
        (FiniteLocallyFreeSheaf.dual (FiniteLocallyFreeSheaf.free U.toScheme σ.I)).obj
        pPull (FiniteLocallyFreeSheaf.exactPairingObjDual _) efree.hom efree.inv]
      simp only [Iso.inv_hom_id]
      exact catTraceOf_free_id U.toScheme σ.I
    rw [hF, htr_free, hft]
    simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Functor.Monoidal.η_ε,
      Category.id_comp, rhs, CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id]
  choose U hyU hUeq using hloc
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_))
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨(𝟙_ Y.Modules).presheaf, (𝟙_ Y.Modules).isSheaf⟩ :
      TopCat.Sheaf AddCommGrpCat Y)
    (fun y : V.unop ↦ V.unop ⊓ U y.1) V.unop (fun _ ↦ homOfLE inf_le_left)
    (fun y hy ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hy, hyU y⟩) _ _ fun y ↦ ?_
  let W : Y.Opens := V.unop ⊓ U y.1
  have hleU : W ≤ U y.1 := inf_le_right
  have hleV : W ≤ V.unop := inf_le_left
  have hrest : (Scheme.Modules.restrictFunctor (U y.1).ι).map lhs =
      (Scheme.Modules.restrictFunctor (U y.1).ι).map rhs := by
    have h0 := congrArg (fun f : (Scheme.Modules.pullback (U y.1).ι).obj (𝟙_ Y.Modules) ⟶ _ ↦
      ((Scheme.Modules.restrictFunctorIsoPullback (U y.1).ι).hom.app (𝟙_ Y.Modules) ≫ f ≫
        (Scheme.Modules.restrictFunctorIsoPullback (U y.1).ι).inv.app (𝟙_ Y.Modules))) (hUeq y.1)
    have hnat (φ : 𝟙_ Y.Modules ⟶ 𝟙_ Y.Modules) :
        (Scheme.Modules.restrictFunctorIsoPullback (U y.1).ι).hom.app (𝟙_ Y.Modules) ≫
          (Scheme.Modules.pullback (U y.1).ι).map φ ≫
          (Scheme.Modules.restrictFunctorIsoPullback (U y.1).ι).inv.app (𝟙_ Y.Modules) =
          (Scheme.Modules.restrictFunctor (U y.1).ι).map φ := by
      rw [← (Scheme.Modules.restrictFunctorIsoPullback (U y.1).ι).hom.naturality_assoc]
      simp
    rwa [hnat lhs, hnat rhs] at h0
  let W' : (U y.1).toScheme.Opens := (U y.1).ι ⁻¹ᵁ W
  have himg : (U y.1).ι ''ᵁ W' = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hleU
  have hnatL := (lhs.mapPresheaf.naturality_apply (homOfLE hleV).op s).symm
  have hnatR := (rhs.mapPresheaf.naturality_apply (homOfLE hleV).op s).symm
  change (𝟙_ Y.Modules).presheaf.map (homOfLE hleV).op (lhs.app V.unop s) =
    lhs.app W ((𝟙_ Y.Modules).presheaf.map (homOfLE hleV).op s) at hnatL
  change (𝟙_ Y.Modules).presheaf.map (homOfLE hleV).op (rhs.app V.unop s) =
    rhs.app W ((𝟙_ Y.Modules).presheaf.map (homOfLE hleV).op s) at hnatR
  change (𝟙_ Y.Modules).presheaf.map (homOfLE hleV).op (lhs.app V.unop s) =
    (𝟙_ Y.Modules).presheaf.map (homOfLE hleV).op (rhs.app V.unop s)
  rw [hnatL, hnatR]
  have happs := congrArg (fun f : (𝟙_ Y.Modules).restrict (U y.1).ι ⟶ _ ↦
    ((𝟙_ Y.Modules).restrictAppIso (U y.1).ι W').hom
      (f.app W' (((𝟙_ Y.Modules).restrictAppIso (U y.1).ι W').inv
        ((𝟙_ Y.Modules).presheaf.map (eqToHom (congrArg Opposite.op himg.symm))
          ((𝟙_ Y.Modules).presheaf.map (homOfLE hleV).op s))))) hrest
  have hcomm (φ : 𝟙_ Y.Modules ⟶ 𝟙_ Y.Modules) (t : Γ(𝟙_ Y.Modules, (U y.1).ι ''ᵁ W')) :
      ((𝟙_ Y.Modules).restrictAppIso (U y.1).ι W').hom
        (((Scheme.Modules.restrictFunctor (U y.1).ι).map φ).app W'
          (((𝟙_ Y.Modules).restrictAppIso (U y.1).ι W').inv t)) =
      φ.app ((U y.1).ι ''ᵁ W') t := by
    have h1 := ConcreteCategory.congr_hom
      (Scheme.Modules.restrictFunctor_map_app_restrictAppIso_hom (U y.1).ι φ W')
      (((𝟙_ Y.Modules).restrictAppIso (U y.1).ι W').inv t)
    change ((𝟙_ Y.Modules).restrictAppIso (U y.1).ι W').hom
        (((Scheme.Modules.restrictFunctor (U y.1).ι).map φ).app W'
          (((𝟙_ Y.Modules).restrictAppIso (U y.1).ι W').inv t)) =
      φ.app ((U y.1).ι ''ᵁ W') (((𝟙_ Y.Modules).restrictAppIso (U y.1).ι W').hom
        (((𝟙_ Y.Modules).restrictAppIso (U y.1).ι W').inv t)) at h1
    rw [h1]
    exact congrArg (φ.app ((U y.1).ι ''ᵁ W'))
      (ConcreteCategory.congr_hom ((𝟙_ Y.Modules).restrictAppIso (U y.1).ι W').inv_hom_id t)
  rw [hcomm lhs, hcomm rhs] at happs
  have hfin := congrArg ((𝟙_ Y.Modules).presheaf.map (eqToHom (congrArg Opposite.op himg))) happs
  have hnat_eq (φ : 𝟙_ Y.Modules ⟶ 𝟙_ Y.Modules) (t : Γ(𝟙_ Y.Modules, W)) :
      (𝟙_ Y.Modules).presheaf.map (eqToHom (congrArg Opposite.op himg))
        (φ.app ((U y.1).ι ''ᵁ W') ((𝟙_ Y.Modules).presheaf.map (eqToHom (congrArg Opposite.op himg.symm)) t)) =
      φ.app W t := by
    have hn := (φ.mapPresheaf.naturality_apply (eqToHom (congrArg Opposite.op himg))
      ((𝟙_ Y.Modules).presheaf.map (eqToHom (congrArg Opposite.op himg.symm)) t)).symm
    change (𝟙_ Y.Modules).presheaf.map (eqToHom (congrArg Opposite.op himg)) (φ.app _ _) =
      φ.app W ((𝟙_ Y.Modules).presheaf.map (eqToHom (congrArg Opposite.op himg))
        ((𝟙_ Y.Modules).presheaf.map (eqToHom (congrArg Opposite.op himg.symm)) t)) at hn
    rw [hn]
    congr 1
    rw [← ConcreteCategory.comp_apply, ← (𝟙_ Y.Modules).presheaf.map_comp]
    simp
  rwa [hnat_eq lhs, hnat_eq rhs] at hfin

end VectorBundleTrace

section AlgebraTraceSplit

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Unit map `𝒪_Y ⟶ f_* 𝒪_X` from `pushforwardLaxMonoidal`. -/
def pushforwardUnitHom : 𝟙_ Y.Modules ⟶ (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) :=
  Functor.LaxMonoidal.ε (Scheme.Modules.pushforward f)

/-- Algebra multiplication `f_* 𝒪_X ⊗ f_* 𝒪_X ⟶ f_* 𝒪_X`. -/
def pushforwardMulHom :
    (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) ⊗
      (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) ⟶
    (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) :=
  Functor.LaxMonoidal.μ (Scheme.Modules.pushforward f) (𝟙_ X.Modules) (𝟙_ X.Modules) ≫
    (Scheme.Modules.pushforward f).map (λ_ (𝟙_ X.Modules)).hom

lemma pushforwardUnitHom_comp_mul :
    (pushforwardUnitHom f ▷ (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)) ≫
      pushforwardMulHom f = (λ_ ((Scheme.Modules.pushforward f).obj (𝟙_ X.Modules))).hom :=
  (Functor.LaxMonoidal.left_unitality (Scheme.Modules.pushforward f) (𝟙_ X.Modules)).symm

variable [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

/-- Identification of the underlying module of `(FiniteLocallyFreeSheaf.pushforward f).obj 𝟙_`
with `(Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)`. -/
def pushforwardUnitObjIso :
    ((FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X))).obj ≅
      (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) :=
  eqToIso (FiniteLocallyFreeSheaf.pushforward_obj_obj f (𝟙_ (FiniteLocallyFreeSheaf X)))

/-- Global algebra trace `f_* 𝒪_X ⟶ 𝒪_Y` for any finite locally free morphism `f : X ⟶ Y`. -/
def algebraTrace : (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) ⟶ 𝟙_ Y.Modules :=
  let E : FiniteLocallyFreeSheaf Y :=
    (FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X))
  let e : E.obj ≅ (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) := pushforwardUnitObjIso f
  let _ : ExactPairing E.obj (FiniteLocallyFreeSheaf.dual E).obj :=
    FiniteLocallyFreeSheaf.exactPairingObjDual E
  e.inv ≫ (ρ_ E.obj).inv ≫
    (E.obj ◁ η_ E.obj (FiniteLocallyFreeSheaf.dual E).obj) ≫
    (α_ E.obj E.obj (FiniteLocallyFreeSheaf.dual E).obj).inv ≫
    (((e.hom ⊗ₘ e.hom) ≫ pushforwardMulHom f ≫ e.inv) ▷ (FiniteLocallyFreeSheaf.dual E).obj) ≫
    (β_ E.obj (FiniteLocallyFreeSheaf.dual E).obj).hom ≫
    ε_ E.obj (FiniteLocallyFreeSheaf.dual E).obj

/-- `unit ≫ algebraTrace f = N • 𝟙 𝒪_Y` when `f_* 𝒪_X` has constant rank `N`. -/
theorem pushforwardUnitHom_comp_algebraTrace {N : ℕ}
    (hN : ∀ y : Y,
      ((FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X))).rank y = N) :
    pushforwardUnitHom f ≫ algebraTrace f = N • 𝟙 (𝟙_ Y.Modules) := by
  let E : FiniteLocallyFreeSheaf Y :=
    (FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X))
  let e : E.obj ≅ (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) := pushforwardUnitObjIso f
  let _ : ExactPairing E.obj (FiniteLocallyFreeSheaf.dual E).obj :=
    FiniteLocallyFreeSheaf.exactPairingObjDual E
  let ιE : 𝟙_ Y.Modules ⟶ E.obj := pushforwardUnitHom f ≫ e.inv
  let mE : E.obj ⊗ E.obj ⟶ E.obj := (e.hom ⊗ₘ e.hom) ≫ pushforwardMulHom f ≫ e.inv
  have hιm : (ιE ▷ E.obj) ≫ mE = (λ_ E.obj).hom := by
    dsimp only [ιE, mE]
    calc (pushforwardUnitHom f ≫ e.inv) ▷ E.obj ≫ (e.hom ⊗ₘ e.hom) ≫ pushforwardMulHom f ≫ e.inv
        = ((pushforwardUnitHom f ≫ e.inv) ▷ E.obj ≫ e.hom ▷ E.obj) ≫
            ((Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) ◁ e.hom) ≫
            pushforwardMulHom f ≫ e.inv := by
          rw [MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc]
      _ = (pushforwardUnitHom f ▷ E.obj ≫
            ((Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) ◁ e.hom)) ≫
            pushforwardMulHom f ≫ e.inv := by
          rw [← comp_whiskerRight, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
      _ = (𝟙_ Y.Modules ◁ e.hom) ≫
            ((pushforwardUnitHom f ▷ (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)) ≫
            pushforwardMulHom f) ≫ e.inv := by
          rw [← whisker_exchange (pushforwardUnitHom f) e.hom, Category.assoc, Category.assoc]
      _ = (𝟙_ Y.Modules ◁ e.hom) ≫
            (λ_ ((Scheme.Modules.pushforward f).obj (𝟙_ X.Modules))).hom ≫ e.inv := by
          rw [pushforwardUnitHom_comp_mul]
      _ = (λ_ E.obj).hom := by
          rw [leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  have h1 : pushforwardUnitHom f ≫ algebraTrace f =
      catTraceOf (Y := (FiniteLocallyFreeSheaf.dual E).obj) (𝟙 E.obj) := by
    dsimp only [algebraTrace, catTraceOf]
    rw [← Category.assoc (pushforwardUnitHom f) e.inv]
    change ιE ≫ (ρ_ E.obj).inv ≫
      (E.obj ◁ η_ E.obj (FiniteLocallyFreeSheaf.dual E).obj) ≫
      (α_ E.obj E.obj (FiniteLocallyFreeSheaf.dual E).obj).inv ≫
      (mE ▷ (FiniteLocallyFreeSheaf.dual E).obj) ≫
      (β_ E.obj (FiniteLocallyFreeSheaf.dual E).obj).hom ≫
      ε_ E.obj (FiniteLocallyFreeSheaf.dual E).obj = _
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hιm]
    have htri : (ρ_ (𝟙_ Y.Modules)).inv ≫
        (𝟙_ Y.Modules ◁ η_ E.obj (FiniteLocallyFreeSheaf.dual E).obj) ≫
        (α_ (𝟙_ Y.Modules) E.obj (FiniteLocallyFreeSheaf.dual E).obj).inv ≫
        ((λ_ E.obj).hom ▷ (FiniteLocallyFreeSheaf.dual E).obj) =
        η_ E.obj (FiniteLocallyFreeSheaf.dual E).obj ≫
          (𝟙 E.obj ▷ (FiniteLocallyFreeSheaf.dual E).obj) := by
      monoidal
    have htri' := congrArg (· ≫ (β_ E.obj (FiniteLocallyFreeSheaf.dual E).obj).hom ≫
      ε_ E.obj (FiniteLocallyFreeSheaf.dual E).obj) htri
    simpa only [Category.assoc] using htri'
  rw [h1]
  exact catTraceOf_id_eq_rank_nsmul E hN

/-- **Global trace splitting**: when `f_* 𝒪_X` has constant rank `N` and `IsUnit (N : Γ(Y, ⊤))`,
there is a retraction `r : f_* 𝒪_X ⟶ 𝒪_Y` of `𝒪_Y ⟶ f_* 𝒪_X`. -/
theorem exists_pushforward_unit_retraction {N : ℕ}
    (hN : ∀ y : Y,
      ((FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X))).rank y = N)
    (hu : IsUnit (N : Γ(Y, ⊤))) :
    ∃ r : (Scheme.Modules.pushforward f).obj (𝟙_ X.Modules) ⟶ 𝟙_ Y.Modules,
      pushforwardUnitHom f ≫ r = 𝟙 (𝟙_ Y.Modules) := by
  let invN : Γ(Y, ⊤) := (hu.unit⁻¹ : Γ(Y, ⊤)ˣ)
  refine ⟨algebraTrace f ≫ (𝟙_ Y.Modules).globalSectionsSmul invN, ?_⟩
  rw [← Category.assoc, pushforwardUnitHom_comp_algebraTrace f hN, Preadditive.nsmul_comp,
    Category.id_comp]
  have hns : ∀ k : ℕ, k • (𝟙_ Y.Modules).globalSectionsSmul invN =
      (𝟙_ Y.Modules).globalSectionsSmul ((k : Γ(Y, ⊤)) * invN) := fun k ↦ by
    induction k with
    | zero =>
      refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦
        ModuleCat.hom_ext (LinearMap.ext fun s ↦ by simp))
    | succ k ih =>
      rw [succ_nsmul, ih, Nat.cast_succ, add_mul, one_mul]
      refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦
        ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_))
      change (((𝟙_ Y.Modules).globalSectionsSmul ((k : Γ(Y, ⊤)) * invN)).app U.unop s) +
          (((𝟙_ Y.Modules).globalSectionsSmul invN).app U.unop s) =
        ((𝟙_ Y.Modules).globalSectionsSmul ((k : Γ(Y, ⊤)) * invN + invN)).app U.unop s
      simp only [Scheme.Modules.globalSectionsSmul_app, map_add]; rfl
  rw [hns N, show (N : Γ(Y, ⊤)) * invN = 1 by simp [invN]]
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ by simp))

/-- **Cohomology direct-summand vanishing**: for any finite locally free `f : X ⟶ Y` of constant
rank `N` with `IsUnit (N : Γ(Y, ⊤))` and any `E : FiniteLocallyFreeSheaf Y`, vanishing of
`H^q(X, f^* E)` implies vanishing of `H^q(Y, E)`. -/
theorem subsingleton_cohomology_of_pullback_traceSplit {N : ℕ}
    (hN : ∀ y : Y,
      ((FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X))).rank y = N)
    (hu : IsUnit (N : Γ(Y, ⊤))) (E : FiniteLocallyFreeSheaf Y) (q : ℕ)
    [hsub0 : Subsingleton (Cohomology ((Scheme.Modules.pullback f).obj E.obj) q)] :
    Subsingleton (Cohomology E.obj q) := by
  obtain ⟨r, hr⟩ := exists_pushforward_unit_retraction f hN hu
  let i : E.obj ⟶ (Scheme.Modules.pushforward f).obj ((FiniteLocallyFreeSheaf.pullback f).obj E).obj :=
    (ρ_ E.obj).inv ≫ (E.obj ◁ pushforwardUnitHom f) ≫
      (FiniteLocallyFreeSheaf.tensorPushforwardUnitIso f E).hom
  let p : (Scheme.Modules.pushforward f).obj ((FiniteLocallyFreeSheaf.pullback f).obj E).obj ⟶ E.obj :=
    (FiniteLocallyFreeSheaf.tensorPushforwardUnitIso f E).inv ≫ (E.obj ◁ r) ≫ (ρ_ E.obj).hom
  have hip : i ≫ p = 𝟙 E.obj := by
    dsimp only [i, p]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp_assoc, hr,
      whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
  have : ((FiniteLocallyFreeSheaf.pullback f).obj E).obj.IsQuasicoherent := inferInstance
  let e1 := (cohomologyFunctor X q).mapIso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E))
  let e2 := f.cohomologyPushforwardIsoOfIsAffineHom ((FiniteLocallyFreeSheaf.pullback f).obj E).obj q
  have hsub2 : Subsingleton ((cohomologyFunctor Y q).obj
      ((Scheme.Modules.pushforward f).obj ((FiniteLocallyFreeSheaf.pullback f).obj E).obj)) := by
    refine ⟨fun x y ↦ ?_⟩
    have hxy : e1.hom (e2.hom x) = e1.hom (e2.hom y) := @Subsingleton.elim _ hsub0 _ _
    have hxy' := congrArg (fun z ↦ e2.inv (e1.inv z)) hxy
    have h1 : ∀ z, e1.inv (e1.hom z) = z := fun z ↦
      ConcreteCategory.congr_hom e1.hom_inv_id z
    have h2 : ∀ z, e2.inv (e2.hom z) = z := fun z ↦
      ConcreteCategory.congr_hom e2.hom_inv_id z
    erw [h1, h1, h2, h2] at hxy'; exact hxy'
  refine ⟨fun a b ↦ ?_⟩
  have hcomp : (cohomologyFunctor Y q).map i ≫ (cohomologyFunctor Y q).map p = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, hip, CategoryTheory.Functor.map_id]
  have hret : ∀ x : (cohomologyFunctor Y q).obj E.obj,
      (cohomologyFunctor Y q).map p ((cohomologyFunctor Y q).map i x) = x := fun x ↦
    congrArg (fun g : (cohomologyFunctor Y q).obj E.obj ⟶ (cohomologyFunctor Y q).obj E.obj ↦ g x)
      hcomp
  change (a : (cohomologyFunctor Y q).obj E.obj) = b
  rw [← hret a, ← hret b,
    @Subsingleton.elim _ hsub2 ((cohomologyFunctor Y q).map i a) ((cohomologyFunctor Y q).map i b)]

end AlgebraTraceSplit

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
