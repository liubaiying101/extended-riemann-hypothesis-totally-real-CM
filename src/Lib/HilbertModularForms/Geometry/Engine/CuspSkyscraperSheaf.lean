module

public import Lib.HilbertModularForms.Silliman.IsotypicSheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import Lib.HilbertModularForms.Geometry.Engine.FormalStalkSplit
import Lib.HilbertModularForms.Geometry.Engine.ProjSectionGlue
import Mathlib.Tactic.TypeStar

/-!
# Boundary Cusp Pushforward Sheaves `𝒬 = (i_∂)_* M_∂` for `Sil24Prop82Geom`

Develops the sheaf-theoretic properties of boundary cusp sheaves pushed forward along a closed
immersion `i_∂ : Z_∂ ⟶ Y`:
1. Quasi-coherence and finite type on locally Noetherian `Y`.
2. Vanishing of stalks outside `Set.range i_∂.base`, supplying trivial `G`-equivariant completed
   stalk splittings off the cusps (`Sil24Prop82Geom.hsplit`).
3. Projection-formula period independence: when `i_∂^* ℒ ≅ 𝒪_{Z_∂}`, `ℒ^{⊗q} ⊗ (i_∂)_* M_∂ ≅
   (i_∂)_* M_∂` naturally in `M_∂`, yielding `G`-equivariant global-section isomorphisms
   `Γ(ℒ^{⊗q} ⊗ 𝒬, ⊤) ≃ₗ[Γ(Y, ⊤)] Γ(𝒬, ⊤)` (`Sil24Prop82Geom.eB`, `heB`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Silliman

namespace Lib.HilbertModularForms.Geometry.Engine

theorem isQuasicoherent_and_isFiniteType_closedPushforward {Z Y : Scheme.{0}}
    [IsLocallyNoetherian Y] (i : Z ⟶ Y) [IsClosedImmersion i]
    (M : Z.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ((pushforward i).obj M).IsQuasicoherent ∧ ((pushforward i).obj M).IsFiniteType :=
  isQuasicoherent_and_isFiniteType_pushforward_of_isFinite i M

theorem subsingleton_stalk_pushforward_of_notMem_range {Z Y : Scheme.{0}}
    (i : Z ⟶ Y) [IsClosedImmersion i] (M : Z.Modules) {y : Y} (hy : y ∉ Set.range i.base) :
    Subsingleton (((pushforward i).obj M).presheaf.stalk y) := by
  let U : Y.Opens := ⟨(Set.range i.base)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨V, hyV, s, rfl⟩ := ((pushforward i).obj M).presheaf.exists_germ_eq x
  let W : Y.Opens := V ⊓ U
  have hyW : y ∈ W := ⟨hyV, hy⟩
  have hpre : i ⁻¹ᵁ W = ⊥ := eq_bot_iff.mpr fun z hz ↦ hz.2 ⟨z, rfl⟩
  have hsub : Subsingleton Γ((pushforward i).obj M, W) := by
    rw [pushforward_obj_obj, hpre]
    exact Module.subsingleton Γ(Z, ⊥) _
  have hs0 : ((pushforward i).obj M).presheaf.map (homOfLE (inf_le_left : W ≤ V)).op s = 0 :=
    @Subsingleton.elim _ hsub _ 0
  rw [← ((pushforward i).obj M).presheaf.germ_res_apply (homOfLE inf_le_left) y hyW s, hs0,
    map_zero]

theorem exists_equivariant_split_adicCompletion_off_closed {Z Y : Scheme.{0}}
    {G : Type*} [Monoid G] (i : Z ⟶ Y) [IsClosedImmersion i] {ℰ : Y.Modules} {M : Z.Modules}
    (ρℰ : G →* End ℰ) (ρ𝒬 : G →* End ((pushforward i).obj M))
    (φ : ℰ ⟶ (pushforward i).obj M) {y : Y} (hy : y ∉ Set.range i.base) :
    ∃ s : AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))
        (((pushforward i).obj M).presheaf.stalk y) →ₗ[
        AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (Y.presheaf.stalk y)]
      AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (ℰ.presheaf.stalk y),
      IsEquivariant (adicCompletionAction _ (stalkAction y ρ𝒬))
        (adicCompletionAction _ (stalkAction y ρℰ)) s ∧
      AdicCompletion.map (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (φ.stalkₗ y) ∘ₗ s =
        LinearMap.id := by
  have := subsingleton_stalk_pushforward_of_notMem_range i M hy
  exact exists_equivariant_split_adicCompletion_of_subsingleton ρℰ ρ𝒬 φ y

/-- Canonical monoidal isomorphism `i^* (ℒ^{⊗ q}) ≅ (i^* ℒ)^{⊗ q}` via `pullbackObjUnitIso`
and `Functor.OplaxMonoidal.δ`. -/
def pullbackTensorPowIso {Z Y : Scheme.{0}} (i : Z ⟶ Y) (ℒ : InvertibleSheaf Y) :
    ∀ q : ℕ, ((InvertibleSheaf.pullback i).obj (TauCeti.tensorPow ℒ q)).obj ≅
      (TauCeti.tensorPow ((InvertibleSheaf.pullback i).obj ℒ) q).obj
  | 0 =>
    eqToIso (InvertibleSheaf.pullback_obj_obj i (TauCeti.tensorPow ℒ 0)) ≪≫
      Scheme.Modules.pullbackObjUnitIso i
  | q + 1 =>
    eqToIso (InvertibleSheaf.pullback_obj_obj i (TauCeti.tensorPow ℒ (q + 1))) ≪≫
      asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback i) ℒ.obj
        (TauCeti.tensorPow ℒ q).obj) ≪≫
      tensorIso (eqToIso (InvertibleSheaf.pullback_obj_obj i ℒ).symm)
        (pullbackTensorPowIso i ℒ q)

/-- Exposed projection formula isomorphism `pushforward i ⋙ tensorLeft E.obj ≅
tensorLeft (i^* E).obj ⋙ pushforward i` (identical to `FiniteLocallyFreeSheaf.pushforwardTensorLeftIso`
but `@[expose]` so adjunction compatibility unfolds cleanly). -/
def pushforwardTensorLeftIsoExposed {Z Y : Scheme.{0}} (i : Z ⟶ Y) (E : FiniteLocallyFreeSheaf Y) :
    pushforward i ⋙ tensorLeft E.obj ≅
      tensorLeft ((FiniteLocallyFreeSheaf.pullback i).obj E).obj ⋙ pushforward i :=
  letI := FiniteLocallyFreeSheaf.exactPairingObjDual E
  letI := FiniteLocallyFreeSheaf.exactPairingObjDual ((FiniteLocallyFreeSheaf.pullback i).obj E)
  let d : (Scheme.Modules.pullback i).obj (FiniteLocallyFreeSheaf.dual E).obj ≅
      (FiniteLocallyFreeSheaf.dual ((FiniteLocallyFreeSheaf.pullback i).obj E)).obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i (FiniteLocallyFreeSheaf.dual E)).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree Z).ι.mapIso (FiniteLocallyFreeSheaf.pullbackDualIso i E)
  let e : tensorLeft (FiniteLocallyFreeSheaf.dual E).obj ⋙ Scheme.Modules.pullback i ≅
      Scheme.Modules.pullback i ⋙
        tensorLeft (FiniteLocallyFreeSheaf.dual ((FiniteLocallyFreeSheaf.pullback i).obj E)).obj :=
    (Functor.Monoidal.commTensorLeft (Scheme.Modules.pullback i)
        (FiniteLocallyFreeSheaf.dual E).obj).symm ≪≫
      Functor.isoWhiskerLeft (Scheme.Modules.pullback i) ((curriedTensor Z.Modules).mapIso d)
  ((tensorLeftAdjunction E.obj
        (FiniteLocallyFreeSheaf.dual E).obj).comp
      (Scheme.Modules.pullbackPushforwardAdjunction i)).rightAdjointUniq
    (((Scheme.Modules.pullbackPushforwardAdjunction i).comp
      (tensorLeftAdjunction
        ((FiniteLocallyFreeSheaf.pullback i).obj E).obj
        (FiniteLocallyFreeSheaf.dual
          ((FiniteLocallyFreeSheaf.pullback i).obj E)).obj)).ofNatIsoLeft e.symm)

def tensorPowPushforwardIso {Z Y : Scheme.{0}} (i : Z ⟶ Y) (ℒ : InvertibleSheaf Y)
    (e0 : (InvertibleSheaf.pullback i).obj ℒ ≅ InvertibleSheaf.trivial Z) (q : ℕ) :
    pushforward i ⋙ tensorLeft (TauCeti.tensorPow ℒ q).obj ≅ pushforward i := by
  let E : FiniteLocallyFreeSheaf Y :=
    (InvertibleSheaf.toFiniteLocallyFree Y).obj (TauCeti.tensorPow ℒ q)
  let e1 := pullbackTensorPowIso i ℒ q
  let e2 : (TauCeti.tensorPow ((InvertibleSheaf.pullback i).obj ℒ) q).obj ≅
      (TauCeti.tensorPow (InvertibleSheaf.trivial Z) q).obj :=
    (SheafOfModules.isInvertible Z).ι.mapIso (TauCeti.tensorPowMapIso e0 q)
  let e3 : (TauCeti.tensorPow (InvertibleSheaf.trivial Z) q).obj ≅ 𝟙_ Z.Modules :=
    (SheafOfModules.isInvertible Z).ι.mapIso
      (InvertibleSheaf.tensorPowTrivialIso Z q ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z)
  let e : ((FiniteLocallyFreeSheaf.pullback i).obj E).obj ≅ 𝟙_ Z.Modules :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj i E) ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj i (TauCeti.tensorPow ℒ q)).symm ≪≫
      e1 ≪≫ e2 ≪≫ e3
  let unitorNatIso : tensorLeft (𝟙_ Z.Modules) ≅ 𝟭 Z.Modules :=
    NatIso.ofComponents (fun N ↦ λ_ N) (fun f ↦ by simp)
  exact pushforwardTensorLeftIsoExposed i E ≪≫
    Functor.isoWhiskerRight ((curriedTensor Z.Modules).mapIso e ≪≫ unitorNatIso)
      (pushforward i) ≪≫
    (pushforward i).leftUnitor

theorem tensorPow_pushforward_iso_of_pullback_trivial {Z Y : Scheme.{0}}
    (i : Z ⟶ Y) (ℒ : InvertibleSheaf Y)
    (htriv : Nonempty ((InvertibleSheaf.pullback i).obj ℒ ≅ InvertibleSheaf.trivial Z))
    (q : ℕ) :
    Nonempty (pushforward i ⋙ tensorLeft (TauCeti.tensorPow ℒ q).obj ≅ pushforward i) :=
  ⟨tensorPowPushforwardIso i ℒ htriv.some q⟩

theorem exists_equivariant_globalSections_tensorPow_pushforward {Z Y : Scheme.{0}}
    {G : Type*} [Monoid G] (i : Z ⟶ Y) (ℒ : InvertibleSheaf Y)
    (htriv : Nonempty ((InvertibleSheaf.pullback i).obj ℒ ≅ InvertibleSheaf.trivial Z))
    (M : Z.Modules) (ρM : G →* End M) (q : ℕ) :
    let ρQ : G →* End ((pushforward i).obj M) :=
      { toFun := fun g ↦ End.of ((pushforward i).map (ρM g).asHom)
        map_one' := by apply End.ext; change (pushforward i).map (ρM 1).asHom = _; simp [End.one_asHom]
        map_mul' := fun g h ↦ by
          apply End.ext
          change (pushforward i).map (ρM (g * h)).asHom =
            (pushforward i).map (ρM h).asHom ≫ (pushforward i).map (ρM g).asHom
          rw [map_mul, End.mul_asHom, Functor.map_comp] }
    ∃ e : Γ((pushforward i).obj M, ⊤) ≃ₗ[Γ(Y, ⊤)]
        Γ((TauCeti.tensorPow ℒ q).obj ⊗ (pushforward i).obj M, ⊤),
      IsEquivariant (sectionsAction ⊤ ρQ) (sectionsAction ⊤ (tensorLeftAction _ ρQ))
        e.toLinearMap := by
  intro ρQ
  let α := tensorPowPushforwardIso i ℒ htriv.some q
  let iso : (sectionsFunctor ⊤).obj ((pushforward i).obj M) ≅
      (sectionsFunctor ⊤).obj ((TauCeti.tensorPow ℒ q).obj ⊗ (pushforward i).obj M) :=
    (sectionsFunctor ⊤).mapIso (α.symm.app M)
  let e : Γ((pushforward i).obj M, ⊤) ≃ₗ[Γ(Y, ⊤)]
      Γ((TauCeti.tensorPow ℒ q).obj ⊗ (pushforward i).obj M, ⊤) :=
    LinearEquiv.ofLinearMap iso.hom.hom iso.inv.hom
      (congrArg ModuleCat.Hom.hom iso.inv_hom_id)
      (congrArg ModuleCat.Hom.hom iso.hom_inv_id)
  have heq : IsEquivariant (sectionsAction ⊤ ρQ) (sectionsAction ⊤ (tensorLeftAction _ ρQ))
      ((sectionsFunctor ⊤).map (α.symm.app M).hom).hom :=
    sections_isEquivariant ⊤ fun g ↦ α.symm.hom.naturality (ρM g).asHom
  exact ⟨e, heq⟩

theorem pushforward_spec_tilde_globalSections_equiv {A : Type} [CommRing A] {Y : Scheme.{0}}
    (i : Spec (.of A) ⟶ Y) (M : Type) [AddCommGroup M] [Module A M] :
    Nonempty (Γ((pushforward i).obj (tilde (ModuleCat.of A M)), ⊤) ≃+ M) := by
  let N : (Spec (.of A)).Modules := tilde (ModuleCat.of A M)
  let e1 : Γ((pushforward i).obj N, ⊤) ≅ Γ(N, ⊤) :=
    N.presheaf.mapIso (eqToIso (Scheme.Hom.preimage_top i)).op
  let e2 := tilde.isoTop (R := CommRingCat.of A) (ModuleCat.of A M)
  let eq1 : Γ((pushforward i).obj N, ⊤) ≃+ Γ(N, ⊤) :=
    { toFun := e1.hom.hom
      invFun := e1.inv.hom
      left_inv := fun x ↦ ConcreteCategory.congr_hom e1.hom_inv_id x
      right_inv := fun y ↦ ConcreteCategory.congr_hom e1.inv_hom_id y
      map_add' := map_add e1.hom.hom }
  let eq2 : Γ(N, ⊤) ≃+ M :=
    { toFun := fun x ↦ e2.inv.hom x
      invFun := fun m ↦ e2.hom.hom m
      left_inv := fun x ↦ ConcreteCategory.congr_hom e2.inv_hom_id x
      right_inv := fun m ↦ ConcreteCategory.congr_hom e2.hom_inv_id m
      map_add' := fun x y ↦ map_add e2.inv.hom x y }
  exact ⟨eq1.trans eq2⟩

end Lib.HilbertModularForms.Geometry.Engine
