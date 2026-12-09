module

public import Lib.HilbertModularForms.Geometry.Crystalline.CechColHelpers
public import Lib.HilbertModularForms.Geometry.Crystalline.DeRhamAffineFormsIso
public import Lib.HilbertModularForms.Geometry.Crystalline.DeRhamPullbackBicomplex
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import TauCeti.AlgebraicGeometry.AbelianScheme.Product
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Pullback
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianDeRhamHodgeAux2
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianOmegaPullback
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianOmegaPullbackAux5
import Lib.HilbertModularForms.Geometry.Crystalline.DeRhamRefinement
import Mathlib.Tactic.Lemma

/-!
# Auxiliary Lemmas for Char-2-Safe Degree-1 Hodge Degeneration (Part 11)

Row differential `dRow`, common affine cover `abelian_prod_common_cover` on `A ×_R A`, and the
Čech `0`-cochain gluing relation `CompRel` with closedness of Čech `0`-cocycles of `Ω¹` on
abelian schemes (`abelian_cocycle_closed`) and pullback compatibility (`compRel_pullback`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules MonoidalCategory
open CartesianMonoidalCategory MonObj
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

/-- The de Rham differential `d : Ω⁰ ⟶ Ω¹` as a map from row `0` to row `1` of a bicomplex. -/
def dRow (R : Type u) [CommRing R] (K : HomologicalComplex₂ (ModuleCat.{u} R) (.up ℕ) (.up ℕ)) :
    ((HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) 0).mapHomologicalComplex (.up ℕ)).obj K ⟶
      ((HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) 1).mapHomologicalComplex (.up ℕ)).obj K where
  f p := (K.X p).d 0 1
  comm' p p' _ := ((K.d p p').comm 0 1).symm

lemma dRow_naturality (R : Type u) [CommRing R]
    {K L : HomologicalComplex₂ (ModuleCat.{u} R) (.up ℕ) (.up ℕ)} (φ : K ⟶ L) :
    dRow R K ≫ ((HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) 1).mapHomologicalComplex (.up ℕ)).map φ =
      ((HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) 0).mapHomologicalComplex (.up ℕ)).map φ ≫
        dRow R L := by
  ext p : 1; exact ((φ.f p).comm 0 1).symm

/-- A common affine refinement of `m⁻¹U`, `p₁⁻¹U`, `p₂⁻¹U` on `A ×_R A`. -/
lemma abelian_prod_common_cover (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    {N : ℕ} (U : Fin N → A.toScheme.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    letI : (A.prod A).toScheme.Over (Spec (.of R)) := ⟨(A.prod A).toOver.hom⟩
    let p₁ : (A.prod A).toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom A.toOver.hom
    let p₂ : (A.prod A).toScheme ⟶ A.toScheme := pullback.snd A.toOver.hom A.toOver.hom
    let m : (A.prod A).toScheme ⟶ A.toScheme := μ[A.toOver].left
    ∃ (L : ℕ) (W : Fin L → (A.prod A).toScheme.Opens) (τm τ₁ τ₂ : Fin L → Fin N),
      (∀ s : Finset (Fin L), s.Nonempty → IsAffineOpen (s.inf W)) ∧ (⨆ l, W l = ⊤) ∧
      (∀ l, W l ≤ m ⁻¹ᵁ U (τm l)) ∧ (∀ l, W l ≤ p₁ ⁻¹ᵁ U (τ₁ l)) ∧ (∀ l, W l ≤ p₂ ⁻¹ᵁ U (τ₂ l)) := by
  intro p₁ p₂ m
  let X := A.toScheme; let π := A.toOver.hom; let P := (A.prod A).toScheme; let πP := (A.prod A).toOver.hom
  let _ : X.Over (Spec (.of R)) := ⟨π⟩; let _ : P.Over (Spec (.of R)) := ⟨πP⟩
  have : IsProper π := A.isProper; have : IsProper πP := (A.prod A).isProper
  have : IsSeparated (X ↘ Spec (.of R)) := inferInstanceAs (IsSeparated π)
  have : IsSeparated (P ↘ Spec (.of R)) := inferInstanceAs (IsSeparated πP)
  have : m.IsOver (Spec (.of R)) := ⟨Over.w μ[A.toOver]⟩
  let e := (finProdFinEquiv : Fin N × Fin N ≃ Fin (N * N))
  let V₀ : Fin (N * N) → P.Opens := fun k ↦ p₁ ⁻¹ᵁ U (e.symm k).1 ⊓ p₂ ⁻¹ᵁ U (e.symm k).2
  have hinf (s : Finset (Fin (N * N))) : s.inf V₀ =
      p₁ ⁻¹ᵁ (s.image fun k ↦ (e.symm k).1).inf U ⊓ p₂ ⁻¹ᵁ (s.image fun k ↦ (e.symm k).2).inf U := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.inf_insert, ih, Finset.image_insert, Finset.image_insert, Finset.inf_insert,
        Finset.inf_insert, Scheme.Hom.preimage_inf, Scheme.Hom.preimage_inf]
      change (p₁ ⁻¹ᵁ U (e.symm k).1 ⊓ p₂ ⁻¹ᵁ U (e.symm k).2) ⊓ _ = _
      ac_rfl
  have hV₀ (s : Finset (Fin (N * N))) (hs : s.Nonempty) : IsAffineOpen (s.inf V₀) := by
    classical
    rw [hinf]; exact isAffineOpen_preimage_inf_prod R A (hU _ (hs.image _)) (hU _ (hs.image _))
  have hV₀cov : ⨆ k, V₀ k = ⊤ := le_antisymm le_top fun x _ ↦ by
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcover.ge (trivial : p₁.base x ∈ ⊤))
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcover.ge (trivial : p₂.base x ∈ ⊤))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨e (i, j), by simpa [V₀] using ⟨hi, hj⟩⟩
  obtain ⟨L, W, τm, τ₀, hτm, hτ₀, hW, hWcov⟩ :=
    exists_common_affine_refinement R m U V₀ hU hV₀ hcover hV₀cov
  exact ⟨L, W, τm, fun l ↦ (e.symm (τ₀ l)).1, fun l ↦ (e.symm (τ₀ l)).2, hW, hWcov, hτm,
    fun l ↦ (hτ₀ l).trans inf_le_left, fun l ↦ (hτ₀ l).trans inf_le_right⟩

/-- The sheaf of `q`-forms as a sheaf of abelian groups. -/
abbrev formsSheaf (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))] (q : ℕ) :
    TopCat.Sheaf AddCommGrpCat.{u} X :=
  ⟨(TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q).presheaf,
    (TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q).isSheaf⟩

/-- `v ∈ Č⁰(U, Ωᵠ)` is the restriction of the global `q`-form `β`. -/
def CompRel (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] {N : ℕ}
    (U : Fin N → X.Opens) (q : ℕ) (v : (cechDeRhamCol R X U 0).X q)
    (β : Γ(TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q, ⊤)) : Prop :=
  ∀ σ : OrderedTuple N 0, (affineDeRhamToForms R X q (tupleOpen U σ)).hom ((colProj (U := U) 0 q σ).hom v) =
    (TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q).presheaf.map
      (tupleOpen U σ).leTop.op β

section CompRel

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] {N : ℕ}
  {U : Fin N → X.Opens}

lemma exists_compRel (hcover : ⨆ i, U i = ⊤) (q : ℕ) (v : (cechDeRhamCol R X U 0).X q)
    (hv : ((cechDeRhamDelta R X U 0).f q).hom v = 0) : ∃ β, CompRel R U q v β := by
  obtain ⟨β, hβ, -⟩ := glueRowQGen X U hcover q (formsSheaf R X q)
    (fun V ↦ (affineDeRhamToForms R X q V).hom.toAddMonoidHom)
    (fun h x ↦ ConcreteCategory.congr_hom (affineDeRhamToForms_naturality R X q h) x) v hv
  exact ⟨β, glueRowQGen_sigma U q (formsSheaf R X q)
    (fun V ↦ (affineDeRhamToForms R X q V).hom.toAddMonoidHom) v β hβ⟩

lemma compRel_unique (hcover : ⨆ i, U i = ⊤) {q : ℕ} {v : (cechDeRhamCol R X U 0).X q} {β β'}
    (h : CompRel R U q v β) (h' : CompRel R U q v β') : β = β' := by
  refine TopCat.Sheaf.eq_of_locally_eq' (formsSheaf R X q) U ⊤ (fun i ↦ (U i).leTop)
    (le_of_eq hcover.symm) _ _ fun i ↦ ?_
  have e := (h (σ₀ i)).symm.trans (h' (σ₀ i))
  have hm : (U i).leTop.op = (tupleOpen U (σ₀ i)).leTop.op ≫ (homOfLE (hσ₀ U i).ge).op :=
    Subsingleton.elim _ _
  change (formsSheaf R X q).obj.map (U i).leTop.op β = (formsSheaf R X q).obj.map (U i).leTop.op β'
  rw [hm, Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  exact congrArg _ e

lemma compRel_add {q : ℕ} {v w : (cechDeRhamCol R X U 0).X q} {β γ}
    (h : CompRel R U q v β) (h' : CompRel R U q w γ) : CompRel R U q (v + w) (β + γ) := fun σ ↦ by
  rw [_root_.map_add, _root_.map_add, h σ, h' σ, _root_.map_add]; rfl

lemma compRel_zero (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U)) {q : ℕ}
    {v : (cechDeRhamCol R X U 0).X q} (h : CompRel R U q v 0) : v = 0 := by
  refine col_ext fun σ ↦ ?_
  have hσ : IsAffineOpen (tupleOpen U σ) := by
    simpa [tupleOpen, Finset.inf_image, Function.comp_def] using
      hU (Finset.univ.image σ.1) ⟨σ.1 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have := isIso_affineDeRhamToForms R X q hσ
  apply (ConcreteCategory.bijective_of_isIso (affineDeRhamToForms R X q (tupleOpen U σ))).1
  rw [h σ, _root_.map_zero, _root_.map_zero, _root_.map_zero]; rfl

end CompRel

/-- Čech `0`-cocycles of `Ω¹` on an abelian scheme are closed (global `1`-forms are closed). -/
lemma abelian_cocycle_closed (R : Type u) [CommRing R] (B : AbelianScheme (Spec (.of R)))
    (h0 : letI : B.toScheme.Over (Spec (.of R)) := ⟨B.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit B.toScheme.ringCatSheaf) 0) :=
        cohomologyBaseModule R B.toScheme (SheafOfModules.unit B.toScheme.ringCatSheaf) 0
      Nonempty (Cohomology (SheafOfModules.unit B.toScheme.ringCatSheaf) 0 ≃ₗ[R] R))
    {N : ℕ} (U : Fin N → B.toScheme.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤) :
    letI : B.toScheme.Over (Spec (.of R)) := ⟨B.toOver.hom⟩
    ∀ t : (cechDeRhamCol R B.toScheme U 0).X 1, ((cechDeRhamDelta R B.toScheme U 0).f 1).hom t = 0 →
      ((cechDeRhamCol R B.toScheme U 0).d 1 2).hom t = 0 := by
  intro t ht
  let X := B.toScheme
  let _ : X.Over (Spec (.of R)) := ⟨B.toOver.hom⟩
  obtain ⟨ω, hω⟩ := exists_compRel hcover 1 t ht
  let M1 := TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 1
  refine col_ext (p := 0) (q := 2) fun σ ↦ ?_
  erw [_root_.map_zero]
  have hcomm : (colProj (U := U) 0 2 σ).hom (((cechDeRhamCol R X U 0).d 1 2).hom t) =
      ((affineDeRhamComplex R X (tupleOpen U σ)).d 1 2).hom ((colProj (U := U) 0 1 σ).hom t) :=
    ConcreteCategory.congr_hom
      ((Pi.π (fun τ : OrderedTuple N 0 ↦ affineDeRhamComplex R X (tupleOpen U τ)) σ).comm 1 2).symm t
  rw [hcomm]
  have hσ_aff : IsAffineOpen (tupleOpen U σ) := by
    simpa [tupleOpen, Finset.inf_image, Function.comp_def] using
      hU (Finset.univ.image σ.1) ⟨σ.1 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have := isIso_affineDeRhamToForms R X 2 hσ_aff
  have := isIso_affineDeRhamToForms R X 1 hσ_aff
  have ht_eq : (colProj (U := U) 0 1 σ).hom t =
      (inv (affineDeRhamToForms R X 1 (tupleOpen U σ))).hom (M1.presheaf.map (tupleOpen U σ).leTop.op ω) := by
    apply (ConcreteCategory.bijective_of_isIso (affineDeRhamToForms R X 1 (tupleOpen U σ))).1
    rw [hω σ]
    exact (ConcreteCategory.congr_hom (IsIso.inv_hom_id (affineDeRhamToForms R X 1 (tupleOpen U σ))) _).symm
  apply (ConcreteCategory.bijective_of_isIso (affineDeRhamToForms R X 2 (tupleOpen U σ))).1
  rw [_root_.map_zero, ht_eq]
  have hloc : (affineDeRhamToForms R X 2 (tupleOpen U σ)).hom
      (((affineDeRhamComplex R X (tupleOpen U σ)).d 1 2).hom
        ((inv (affineDeRhamToForms R X 1 (tupleOpen U σ))).hom
          (M1.presheaf.map (tupleOpen U σ).leTop.op ω))) = extDerivGlobalLoc R X ω hσ_aff := rfl
  rw [hloc, ← extDerivGlobal_spec R X ω hσ_aff,
    extDerivGlobal_abelian_eq_zero R B h0 (nonempty_relativeDifferentials_iso_pullback_hodge R B) ω,
    _root_.map_zero]
  rfl

lemma formsPullback_restrict {R : Type u} [CommRing R] {X P : Scheme.{u}} [X.Over (Spec (.of R))]
    [P.Over (Spec (.of R))] (g : P ⟶ X) [g.IsOver (Spec (.of R))] (q : ℕ) {V : X.Opens} {V' : P.Opens}
    (hle : V' ≤ g ⁻¹ᵁ V) (β : Γ(TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q, ⊤)) :
    (TauCeti.AlgebraicGeometry.differentialForms R (P ↘ Spec (.of R)) q).presheaf.map V'.leTop.op
        (TauCeti.AlgebraicGeometry.differentialFormsPullback R g q β) =
      (TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R g q).app V'
        (g.pullbackSectionsLE (TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q) V V' hle
          ((TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q).presheaf.map V.leTop.op β)) := by
  rw [TauCeti.AlgebraicGeometry.differentialFormsPullback_apply]
  erw [← PresheafOfModules.naturality_apply
    (TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R g q).val V'.leTop.op
    (g.pullbackSections (TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q) ⊤ β)]
  exact congrArg ((TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R g q).app V')
    (pullbackSections_top_restrict_le g _ hle β)

lemma compRel_pullback {R : Type u} [CommRing R] {X P : Scheme.{u}} [X.Over (Spec (.of R))]
    [P.Over (Spec (.of R))] (g : P ⟶ X) [g.IsOver (Spec (.of R))] {N L : ℕ} (U : Fin N → X.Opens)
    (W : Fin L → P.Opens) (τ : Fin L → Fin N) (hτ : ∀ l, W l ≤ g ⁻¹ᵁ U (τ l)) (q : ℕ)
    {v : (cechDeRhamCol R X U 0).X q} {β} (h : CompRel R U q v β) :
    CompRel R W q ((((cechDeRhamBicomplexPullback R g U W τ hτ).f 0).f q).hom v)
      (TauCeti.AlgebraicGeometry.differentialFormsPullback R g q β) := fun σ ↦ by
  classical
  have hinj : Function.Injective (τ ∘ σ.1) := fun a b _ ↦ Fin.ext (by omega)
  have hmono : Monotone (τ ∘ σ.1) := fun a b _ ↦ by rw [Fin.ext (by omega : a.1 = b.1)]
  let η₀ : OrderedTuple N 0 := ⟨(τ ∘ σ.1) ∘ Tuple.sort (τ ∘ σ.1), Tuple.strictMono_comp_sort hinj⟩
  have hle := tupleOpen_le_preimage_sorted g U W τ hτ σ hinj
  have hpull : cechDeRhamColPullback R g U W τ hτ 0 ≫
        Pi.π (fun σ' ↦ affineDeRhamComplex R P (tupleOpen W σ')) σ =
      Pi.π (fun σ' ↦ affineDeRhamComplex R X (tupleOpen U σ')) η₀ ≫ affineDeRhamPullback R g hle := by
    dsimp only [cechDeRhamColPullback, cechDeRhamCol]; rw [Pi.lift_comp_π]
    simp only [hinj, ↓reduceDIte, Finset.inversions_eq_empty_of_monotone hmono, Finset.card_empty,
      pow_zero, one_zsmul]; rfl
  have hcomp : (colProj (U := W) 0 q σ).hom ((((cechDeRhamBicomplexPullback R g U W τ hτ).f 0).f q).hom v) =
      ((affineDeRhamPullback R g hle).f q).hom ((colProj (U := U) 0 q η₀).hom v) :=
    ConcreteCategory.congr_hom (congrArg (fun f ↦ HomologicalComplex.Hom.f f q) hpull) v
  rw [hcomp, affineDeRhamToForms_pullback R g q hle, h η₀]
  exact (formsPullback_restrict g q hle β).symm

end Lib.HilbertModularForms.Geometry.Crystalline
