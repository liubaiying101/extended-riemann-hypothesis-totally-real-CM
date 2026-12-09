module

public import Lib.HilbertModularForms.Geometry.Crystalline.CechColHelpers
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.Algebra.Homology.TotalComplex.UpNat
public import TauCeti.AlgebraicGeometry.AbelianScheme.Product
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianOmegaPullbackAux2
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf

/-!
# Auxiliary Lemmas for Char-2-Safe Degree-1 Hodge Degeneration (Part 1)

Basic affine-intersection, `H⁰(A ×_R A, 𝒪) ≃ R`, flat base change on `A ×_R A`, and Čech/tensor
product infrastructure.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules MonoidalCategory
open CartesianMonoidalCategory MonObj
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

abbrev unitMod (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def sectionsForgetIso {Z : Scheme.{u}} (S : Type u) [CommRing S]
    [Z.Over (Spec (.of S))] (M : Z.Modules) :
    (sectionsBasePresheafFunctor S).obj M ⋙ forget₂ (ModuleCat.{u} S) AddCommGrpCat.{u} ≅
      M.presheaf :=
  NatIso.ofComponents (fun U ↦ AddEquiv.toAddCommGrpIso (AddEquiv.refl Γ(M, U.unop)))
    (fun _ ↦ by ext x; rfl)

/-- On `P = A ×_R A`, `p₁⁻¹ V₁ ⊓ p₂⁻¹ V₂` is affine open whenever `V₁, V₂` are affine opens of `A`. -/
lemma isAffineOpen_preimage_inf_prod (R : Type u) [CommRing R]
    (A : AbelianScheme (Spec (.of R))) {V₁ V₂ : A.toScheme.Opens}
    (hV₁ : IsAffineOpen V₁) (hV₂ : IsAffineOpen V₂) :
    let P := (A.prod A).toScheme
    let p₁ : P ⟶ A.toScheme := pullback.fst A.toOver.hom A.toOver.hom
    let p₂ : P ⟶ A.toScheme := pullback.snd A.toOver.hom A.toOver.hom
    IsAffineOpen (p₁ ⁻¹ᵁ V₁ ⊓ p₂ ⁻¹ᵁ V₂) := by
  let π := A.toOver.hom
  have : IsAffine (⊤ : (Spec (.of R)).Opens).toScheme := isAffineOpen_top _
  have : IsAffine V₁.toScheme := hV₁
  have : IsAffine V₂.toScheme := hV₂
  exact .of_isIso (Scheme.Hom.isPullback_resLE (IsPullback.of_hasPullback π π) (US := ⊤)
    (le_top : V₂ ≤ π ⁻¹ᵁ ⊤) (le_top : V₁ ≤ π ⁻¹ᵁ ⊤) rfl).isoPullback.hom

/-- For an abelian scheme `A` over `Spec R` with `H⁰(A, 𝒪_A) ≃ R`, `A ×_R A` also satisfies
`IsIso (A.prod A).toOver.hom.appTop` and `H⁰(A ×_R A, 𝒪) ≃ₗ[R] R`. -/
lemma abelian_prod_h0 (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (h0 : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 0
      Nonempty (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0 ≃ₗ[R] R)) :
    let P := (A.prod A).toScheme
    letI : P.Over (Spec (.of R)) := ⟨(A.prod A).toOver.hom⟩
    IsIso (A.prod A).toOver.hom.appTop ∧
      letI : Module R (Cohomology (SheafOfModules.unit P.ringCatSheaf) 0) :=
        cohomologyBaseModule R P (SheafOfModules.unit P.ringCatSheaf) 0
      Nonempty (Cohomology (SheafOfModules.unit P.ringCatSheaf) 0 ≃ₗ[R] R) := by
  let X := A.toScheme; let π := A.toOver.hom; let P := (A.prod A).toScheme; let πP := (A.prod A).toOver.hom
  let _ : X.Over (Spec (.of R)) := ⟨π⟩; let _ : P.Over (Spec (.of R)) := ⟨πP⟩
  have : IsIso π.appTop := isIso_appTop_abelian_of_h0 A h0
  have : IsProper π := A.isProper; have : QuasiCompact π := inferInstance; have : QuasiSeparated π := inferInstance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated π
  have : Smooth π := A.smooth; have : Flat π := inferInstance
  let p₁ : P ⟶ X := pullback.fst π π
  have : IsIso p₁.appTop :=
    TauCeti.AlgebraicGeometry.isIso_appTop_of_isPullback_of_flat (IsPullback.of_hasPullback π π).flip
  have hIsoP : IsIso πP.appTop := by rw [← show p₁ ≫ π = πP from rfl, Scheme.Hom.comp_appTop]; infer_instance
  refine ⟨hIsoP, ?_⟩
  let _ : Module R (Cohomology (SheafOfModules.unit P.ringCatSheaf) 0) :=
    cohomologyBaseModule R P (SheafOfModules.unit P.ringCatSheaf) 0
  have hIsoBase : IsIso ((P.baseRingToStructurePresheaf R).app (op ⊤)) := by
    rw [show (P.baseRingToStructurePresheaf R).app (op ⊤) = (Scheme.ΓSpecIso (.of R)).inv ≫ πP.appTop from by
      rw [Scheme.baseRingToStructurePresheaf_app_top]; exact CommRingCat.hom_ext (RingHom.ext fun r ↦ Scheme.Modules.baseRingToGlobalSections_apply R P r)]
    infer_instance
  let _ : Algebra R Γ(P, ⊤) := ((P.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let eTop : R ≃ₗ[R] Γ(P, ⊤) :=
    { toFun := algebraMap R Γ(P, ⊤)
      invFun := (asIso ((P.baseRingToStructurePresheaf R).app (op ⊤))).inv.hom
      left_inv := fun r ↦ ConcreteCategory.congr_hom (IsIso.hom_inv_id ((P.baseRingToStructurePresheaf R).app (op ⊤))) r
      right_inv := fun x ↦ ConcreteCategory.congr_hom (IsIso.inv_hom_id ((P.baseRingToStructurePresheaf R).app (op ⊤))) x
      map_add' := map_add _
      map_smul' := fun r s ↦ by rw [RingHom.id_apply, smul_eq_mul, Algebra.smul_def, map_mul] }
  exact ⟨((Scheme.Modules.cohomologyZeroBaseLinearEquiv R P _).trans
    (Scheme.Modules.structureSheafSectionsBaseLinearEquiv R P)).trans eTop.symm⟩

lemma prod_baseChange_open (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    (h0 : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 0
      Nonempty (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0 ≃ₗ[R] R))
    {W : A.toScheme.Opens} (hW : IsAffineOpen W) :
    let X := A.toScheme; let π := A.toOver.hom; let P := (A.prod A).toScheme
    let p₁ : P ⟶ X := pullback.fst π π; let p₂ : P ⟶ X := pullback.snd π π
    let Y := (p₁ ⁻¹ᵁ W).toScheme; let B := Γ(X, W)
    let _ : Algebra R B := sectionsAlgebraOver R X W
    let πY : Y ⟶ Spec (.of B) := p₁.resLE W (p₁ ⁻¹ᵁ W) le_rfl ≫ hW.isoSpec.hom
    let f : Spec (.of B) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R B))
    IsPullback ((p₁ ⁻¹ᵁ W).ι ≫ p₂) πY π f ∧ Module.Flat R B ∧
      Function.Bijective (p₁.appLE W (p₁ ⁻¹ᵁ W) le_rfl) := by
  let X := A.toScheme; let π := A.toOver.hom; let P := (A.prod A).toScheme
  let p₁ : P ⟶ X := pullback.fst π π; let p₂ : P ⟶ X := pullback.snd π π
  let Y := (p₁ ⁻¹ᵁ W).toScheme; let B := Γ(X, W)
  let _ : X.Over (Spec (.of R)) := ⟨π⟩
  let _ : Algebra R B := sectionsAlgebraOver R X W
  let r₁ := p₁.resLE W (p₁ ⁻¹ᵁ W) le_rfl
  let πY : Y ⟶ Spec (.of B) := r₁ ≫ hW.isoSpec.hom
  let f : Spec (.of B) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R B))
  have hPb0 := (IsPullback.of_hasPullback π π).flip.isPullback_preimage_ι_comp hW (le_top : W ≤ π ⁻¹ᵁ ⊤)
  have hf_eq : Spec.map (π.appLE ⊤ W le_top) = f ≫ (Spec (.of R)).toSpecΓ := by
    have hf' : f = Spec.map ((X.baseRingToStructurePresheaf R).app (op W)) := rfl
    rw [hf', Scheme.baseRingToStructurePresheaf_app_eq_appLE R X W]
    have hcomp : Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ W le_top) =
        Spec.map (π.appLE ⊤ W le_top) ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
      rw [Spec.map_comp]; rfl
    rw [hcomp, Category.assoc]
    erw [← Scheme.isoSpec_Spec_inv, ← Scheme.isoSpec_hom, Iso.inv_hom_id, Category.comp_id]
  have hPb : IsPullback ((p₁ ⁻¹ᵁ W).ι ≫ p₂) πY π f := by
    refine hPb0.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (Spec (.of R)).toSpecΓ).symm
      (by rfl) (by dsimp [πY, r₁]; rfl) (by simp) (by simpa using hf_eq)
  have : Smooth π := A.smooth; have : Flat π := inferInstance
  have : IsOpenImmersion W.ι := inferInstance; have : Flat (W.ι ≫ π) := Flat.comp _ _
  have hWf : W.ι ≫ π = hW.isoSpec.hom ≫ f := by
    rw [← Category.id_comp (W.ι ≫ π), ← hW.isoSpec.hom_inv_id, Category.assoc]
    congr 1; rw [← Category.assoc, IsAffineOpen.isoSpec_inv_ι hW]
    exact (TauCeti.AlgebraicGeometry.isOver_fromSpec R X ⟨W, hW⟩).comp_over
  have : Flat (hW.isoSpec.hom ≫ f) := hWf ▸ inferInstance
  have hFlat_f : Flat f := by rw [show f = hW.isoSpec.inv ≫ (hW.isoSpec.hom ≫ f) by simp]; exact Flat.comp _ _
  have hFlatB : Module.Flat R B := (HasRingHomProperty.Spec_iff (P := @Flat)).mp hFlat_f
  have : IsIso π.appTop := isIso_appTop_abelian_of_h0 A h0
  have : IsProper π := A.isProper; have : QuasiCompact π := inferInstance; have : QuasiSeparated π := inferInstance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated π
  have hIsoY : IsIso πY.appTop := TauCeti.AlgebraicGeometry.isIso_appTop_of_isPullback_of_flat hPb
  have hAppIso : IsIso (p₁.appLE W (p₁ ⁻¹ᵁ W) le_rfl) := by
    have hcomp := Scheme.Hom.ΓSpecIso_inv_comp_resLE_isoSpec_appLE p₁ hW (p₁ ⁻¹ᵁ W) le_rfl ⊤
    have heq : (p₁.resLE W (p₁ ⁻¹ᵁ W) le_rfl ≫ hW.isoSpec.hom).appLE ⊤ ⊤ le_top = πY.appTop :=
      Scheme.Hom.appLE_eq_app _
    rw [heq] at hcomp
    have hYtop : (p₁ ⁻¹ᵁ W).ι.appLE (p₁ ⁻¹ᵁ W) ⊤ (by simp) = (p₁ ⁻¹ᵁ W).topIso.inv := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl
    rw [hYtop] at hcomp
    have : IsIso (p₁.appLE W (p₁ ⁻¹ᵁ W) le_rfl ≫ (p₁ ⁻¹ᵁ W).topIso.inv) := by
      rw [← hcomp]; infer_instance
    exact IsIso.of_isIso_comp_right (p₁.appLE W (p₁ ⁻¹ᵁ W) le_rfl) (p₁ ⁻¹ᵁ W).topIso.inv
  exact ⟨hPb, hFlatB, ConcreteCategory.bijective_of_isIso _⟩

lemma cech_prod_cov_eq {N : ℕ} {P X : Scheme.{u}} (p₁ p₂ : P ⟶ X) {α β : Type*}
    [Finite α] [Finite β]
    (U' : ULift.{u} (Fin N) → X.Opens) (a : α → ULift.{u} (Fin N)) (b : β → ULift.{u} (Fin N)) :
    ((∏ᶜ fun i ↦ p₁ ⁻¹ᵁ U' (a i)) ⨯ (∏ᶜ fun j ↦ p₂ ⁻¹ᵁ U' (b j))) =
      p₁ ⁻¹ᵁ (∏ᶜ fun i ↦ U' (a i)) ⊓ p₂ ⁻¹ᵁ (∏ᶜ fun j ↦ U' (b j)) := by
  rw [← p₁.preimage_finite_product (fun i ↦ U' (a i)),
    ← p₂.preimage_finite_product (fun j ↦ U' (b j))]
  exact le_antisymm (le_inf (leOfHom Limits.prod.fst) (leOfHom Limits.prod.snd))
    (leOfHom (Limits.prod.lift (homOfLE inf_le_left) (homOfLE inf_le_right)))

lemma pi_opens_eq_inf_image {X : Scheme.{u}} {α β : Type*} [Fintype α] [DecidableEq β]
    (f : β → X.Opens) (a : α → β) :
    (∏ᶜ fun i ↦ f (a i)) = (Finset.univ.image a).inf f :=
  le_antisymm (Finset.le_inf fun j hj ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj; exact (Pi.π _ i).le)
    (leOfHom (Pi.lift fun i ↦ homOfLE (Finset.inf_le (Finset.mem_image_of_mem a (Finset.mem_univ i)))))

lemma prodCol_PO_le {P : Scheme.{u}} (W₀ O : P.Opens) :
    W₀ ⊓ O ≤ (prod.functor.obj W₀).obj O :=
  leOfHom (Limits.prod.lift (homOfLE inf_le_left) (homOfLE inf_le_right))

lemma prodCol_ι_isIso {P : Scheme.{u}} (W₀ O : P.Opens) :
    IsIso (W₀.ι.appLE ((prod.functor.obj W₀).obj O) (W₀.ι ⁻¹ᵁ O)
      (fun x hx ↦ prodCol_PO_le W₀ O ⟨x.2, hx⟩)) := by
  have heq : W₀.ι ''ᵁ (W₀.ι ⁻¹ᵁ O) = (prod.functor.obj W₀).obj O :=
    le_antisymm (fun x ⟨y, hy, hyx⟩ ↦ hyx ▸ prodCol_PO_le W₀ O ⟨y.2, hy⟩)
      (fun x hx ↦ ⟨⟨x, (Limits.prod.fst : W₀ ⨯ O ⟶ W₀).le hx⟩,
        (Limits.prod.snd : W₀ ⨯ O ⟶ O).le hx, rfl⟩)
  have h_app : W₀.ι.appLE ((prod.functor.obj W₀).obj O) (W₀.ι ⁻¹ᵁ O)
      (fun x hx ↦ prodCol_PO_le W₀ O ⟨x.2, hx⟩) = P.presheaf.map (eqToHom (congrArg op heq.symm)) :=
    Scheme.Opens.ι_appLE W₀ ((prod.functor.obj W₀).obj O) (W₀.ι ⁻¹ᵁ O) _
  have h_eq : IsIso (eqToHom (congrArg op heq.symm) :
      op ((prod.functor.obj W₀).obj O) ⟶ op (W₀.ι ''ᵁ (W₀.ι ⁻¹ᵁ O))) :=
    inferInstance
  rw [h_app]; exact Functor.map_isIso _ _

lemma appLE_nat {X Y : Scheme.{u}} (f : X ⟶ Y) {U₁ U₂ : Y.Opens} {V₁ V₂ : X.Opens}
    (hU : U₂ ≤ U₁) (hV : V₂ ≤ V₁) (h₁ : V₁ ≤ f ⁻¹ᵁ U₁) (h₂ : V₂ ≤ f ⁻¹ᵁ U₂) :
    Y.presheaf.map (homOfLE hU).op ≫ f.appLE U₂ V₂ h₂ =
      f.appLE U₁ V₁ h₁ ≫ X.presheaf.map (homOfLE hV).op := by
  dsimp only [Scheme.Hom.appLE]
  rw [← Category.assoc, f.naturality (homOfLE hU).op, Category.assoc, Category.assoc,
    ← X.presheaf.map_comp, ← X.presheaf.map_comp]
  rfl

lemma cech_comp_iso_pi_apply {P Y : Scheme.{u}} {κ : Type u}
    (F : P.Opens ⥤ Y.Opens) (U₂ : κ → P.Opens)
    (hpiF : ∀ (q : ℕ) (c : Fin (q + 1) → κ), IsIso (piComparison F fun j ↦ U₂ (c j)))
    (V : κ → Y.Opens) (hV : (fun i ↦ F.obj (U₂ i)) = V)
    (M : Y.Opensᵒᵖ ⥤ AddCommGrpCat.{u}) (q : ℕ) (c : Fin (q + 1) → κ)
    (gV₀ : Y.Opens) (hle_V : (∏ᶜ fun j ↦ V (c j)) ≤ gV₀)
    (hle_O : F.obj (∏ᶜ fun j ↦ U₂ (c j)) ≤ gV₀)
    (z : ((cechComplexFunctor V).obj M).X q) (s : M.obj (op gV₀))
    (hz : (Pi.π (fun a : Fin (q + 1) → κ ↦ M.obj (op (∏ᶜ fun j ↦ V (a j)))) c).hom
        ((cechXIso V M q).hom.hom z) = (M.map (homOfLE hle_V).op).hom s) :
    (Pi.π (fun a : Fin (q + 1) → κ ↦ (F.op ⋙ M).obj (op (∏ᶜ fun j ↦ U₂ (a j)))) c).hom
        ((cechXIso U₂ (F.op ⋙ M) q).hom.hom (((eqToIso (by rw [← hV]) ≪≫
          cechComplexCompIso F U₂ M hpiF).hom.f q).hom z)) =
      (M.map (homOfLE hle_O).op).hom s := by
  subst hV
  have h1 := ConcreteCategory.congr_hom (cechXIso_hom_π U₂ (F.op ⋙ M) q c)
    (((cechComplexCompIso F U₂ M hpiF).hom.f q).hom z)
  have h2 := ConcreteCategory.congr_hom (cechComplexCompIso_hom_f_π F U₂ M hpiF q c) z
  have h3 := ConcreteCategory.congr_hom (cechXIso_hom_π (fun i ↦ F.obj (U₂ i)) M q c) z
  have h₀ : ((eqToIso (rfl : ((cechComplexFunctor fun i ↦ F.obj (U₂ i)).obj M) =
      (cechComplexFunctor fun i ↦ F.obj (U₂ i)).obj M) ≪≫
        cechComplexCompIso F U₂ M hpiF).hom.f q).hom z =
      ((cechComplexCompIso F U₂ M hpiF).hom.f q).hom z := by
    simp only [eqToIso_refl, Iso.refl_trans]
  rw [h₀]
  erw [← ConcreteCategory.comp_apply, h1, ← ConcreteCategory.comp_apply, h2,
    ConcreteCategory.comp_apply, ← h3, ConcreteCategory.comp_apply, hz,
    ← ConcreteCategory.comp_apply, ← M.map_comp]
  exact ConcreteCategory.congr_hom (congrArg M.map (congrArg Quiver.Hom.op (Subsingleton.elim _ _))) s

/-- `R`-linear restriction map `Γ(X, W₁) →ₗ[R] Γ(X, W₂)` on the structure sheaf of an `R`-scheme. -/
def structurePresheafResLinearMap {R : Type u} [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] {W₁ W₂ : X.Opens} (hW : W₂ ≤ W₁) :
    letI : Algebra R Γ(X, W₁) := sectionsAlgebraOver R X W₁
    letI : Algebra R Γ(X, W₂) := sectionsAlgebraOver R X W₂
    Γ(X, W₁) →ₗ[R] Γ(X, W₂) :=
  letI : Algebra R Γ(X, W₁) := sectionsAlgebraOver R X W₁
  letI : Algebra R Γ(X, W₂) := sectionsAlgebraOver R X W₂
  { toFun := (X.presheaf.map (homOfLE hW).op).hom
    map_add' := map_add _
    map_smul' := fun r s ↦ by
      change (X.presheaf.map (homOfLE hW).op).hom (((X.baseRingToStructurePresheaf R).app (op W₁)).hom r * s) =
        ((X.baseRingToStructurePresheaf R).app (op W₂)).hom r * (X.presheaf.map (homOfLE hW).op).hom s
      erw [map_mul, ← ConcreteCategory.congr_hom ((X.baseRingToStructurePresheaf R).naturality (homOfLE hW).op) r]
      rfl }

def mkProd {κ : Type u} (G : κ → AddCommGrpCat.{u}) (sec : ∀ a : κ, G a) : (∏ᶜ G : AddCommGrpCat.{u}) :=
  ((productIsProduct G).lift
    { pt := AddCommGrpCat.of (ULift.{u} ℤ)
      π := Discrete.natTrans fun ⟨a⟩ ↦ AddCommGrpCat.ofHom
        { toFun := fun ⟨n⟩ ↦ n • sec a
          map_zero' := zero_zsmul _
          map_add' := fun _ _ ↦ add_zsmul _ _ _ } }).hom ⟨1⟩

lemma hmkProd {κ : Type u} (G : κ → AddCommGrpCat.{u}) (sec : ∀ a : κ, G a) (a : κ) :
    (Pi.π G a).hom (mkProd G sec) = sec a :=
  (ConcreteCategory.congr_hom ((productIsProduct G).fac
    { pt := AddCommGrpCat.of (ULift.{u} ℤ)
      π := Discrete.natTrans fun ⟨b⟩ ↦ AddCommGrpCat.ofHom
        { toFun := fun ⟨n⟩ ↦ n • sec b
          map_zero' := zero_zsmul _
          map_add' := fun _ _ ↦ add_zsmul _ _ _ } } ⟨a⟩) ⟨1⟩).trans (one_zsmul (sec a))

def mkProdMod {R : Type u} [CommRing R] {κ : Type u} (G : κ → ModuleCat.{u} R) (sec : ∀ a : κ, G a) :
    (∏ᶜ G : ModuleCat.{u} R) :=
  ((productIsProduct G).lift
    { pt := ModuleCat.of R (ULift.{u} R)
      π := Discrete.natTrans fun ⟨a⟩ ↦ ModuleCat.ofHom
        { toFun := fun ⟨r⟩ ↦ r • sec a
          map_add' := fun _ _ ↦ add_smul _ _ _
          map_smul' := fun r₁ ⟨r₂⟩ ↦ by
            change (r₁ * r₂) • sec a = r₁ • (r₂ • sec a); exact mul_smul r₁ r₂ (sec a) } }).hom ⟨1⟩

lemma hmkProdMod {R : Type u} [CommRing R] {κ : Type u} (G : κ → ModuleCat.{u} R)
    (sec : ∀ a : κ, G a) (a : κ) :
    (Pi.π G a).hom (mkProdMod G sec) = sec a :=
  (ConcreteCategory.congr_hom ((productIsProduct G).fac
    { pt := ModuleCat.of R (ULift.{u} R)
      π := Discrete.natTrans fun ⟨b⟩ ↦ ModuleCat.ofHom
        { toFun := fun ⟨r⟩ ↦ r • sec b
          map_add' := fun _ _ ↦ add_smul _ _ _
          map_smul' := fun r₁ ⟨r₂⟩ ↦ by
            change (r₁ * r₂) • sec b = r₁ • (r₂ • sec b); exact mul_smul r₁ r₂ (sec b) } } ⟨a⟩) ⟨1⟩).trans (one_smul R (sec a))

def piTensorRightEquiv {R : Type*} [CommRing R] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : κ → Type*) [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
    (M : Type*) [AddCommGroup M] [Module R M] :
    (∀ i, B i) ⊗[R] M ≃ₗ[R] (∀ i, B i ⊗[R] M) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift
      { toFun := fun f ↦
          { toFun := fun m i ↦ f i ⊗ₜ[R] m
            map_add' := fun _ _ ↦ by ext i; exact TensorProduct.tmul_add _ _ _
            map_smul' := fun _ _ ↦ by ext i; exact TensorProduct.tmul_smul _ _ _ }
        map_add' := fun _ _ ↦ by ext m i; exact TensorProduct.add_tmul _ _ _
        map_smul' := fun _ _ ↦ by ext m i; exact TensorProduct.smul_tmul' _ _ _ })
    (∑ i : κ, (LinearMap.single R B i).rTensor M ∘ₗ LinearMap.proj i)
    (by
      refine LinearMap.ext fun g ↦ funext fun i ↦ ?_
      dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, LinearMap.coe_sum, Finset.sum_apply]
      rw [LinearMap.sum_apply, map_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.proj_apply]
        refine TensorProduct.inductionOn (g i) (fun b m ↦ ?_) (fun x y hx hy ↦ by
          rw [map_add, map_add, Pi.add_apply, hx, hy])
        simp [LinearMap.rTensor_tmul, Pi.single_eq_same]
      · intro j _ hj
        dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.proj_apply]
        refine TensorProduct.inductionOn (g j) (fun b m ↦ ?_) (fun x y hx hy ↦ by
          rw [map_add, map_add, Pi.add_apply, hx, hy, add_zero])
        simp [LinearMap.rTensor_tmul, Pi.single_eq_of_ne hj.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi)
    (by
      refine TensorProduct.ext' fun f m ↦ ?_
      dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, LinearMap.coe_sum, Finset.sum_apply]
      have hf : (∑ a : κ, Pi.single a (f a)) = f := by ext x; simp [Finset.sum_apply]
      simp [LinearMap.rTensor_tmul, LinearMap.single_apply, ← TensorProduct.sum_tmul, hf])

def biProj1 (Kbi : HomologicalComplex₂ AddCommGrpCat.{u} (.up ℕ) (.up ℕ)) (p q : ℕ) :
    (Kbi.total (.up ℕ)).X 1 ⟶ (Kbi.X p).X q :=
  Kbi.totalDesc fun p' q' _ ↦
    if h : p' = p ∧ q' = q then eqToHom (by obtain ⟨rfl, rfl⟩ := h; rfl) else 0

def biProj2 (Kbi : HomologicalComplex₂ AddCommGrpCat.{u} (.up ℕ) (.up ℕ)) (p q : ℕ) :
    (Kbi.total (.up ℕ)).X 2 ⟶ (Kbi.X p).X q :=
  Kbi.totalDesc fun p' q' _ ↦
    if h : p' = p ∧ q' = q then eqToHom (by obtain ⟨rfl, rfl⟩ := h; rfl) else 0

lemma biProj1_id (Kbi : HomologicalComplex₂ AddCommGrpCat.{u} (.up ℕ) (.up ℕ)) (p q : ℕ)
    (hpq : p + q = 1) : Kbi.ιTotal (.up ℕ) p q 1 hpq ≫ biProj1 Kbi p q = 𝟙 _ := by
  dsimp only [biProj1]; rw [Kbi.ι_totalDesc]; simp

lemma biProj1_zero (Kbi : HomologicalComplex₂ AddCommGrpCat.{u} (.up ℕ) (.up ℕ))
    {p q p' q' : ℕ} (hpq : p + q = 1) (hne : p ≠ p' ∨ q ≠ q') :
    Kbi.ιTotal (.up ℕ) p q 1 hpq ≫ biProj1 Kbi p' q' = 0 := by
  dsimp only [biProj1]; rw [Kbi.ι_totalDesc]
  split_ifs with h
  · exfalso; rcases hne with h1 | h2 <;> [exact h1 h.1; exact h2 h.2]
  · rfl

lemma biSplit1 (Kbi : HomologicalComplex₂ AddCommGrpCat.{u} (.up ℕ) (.up ℕ)) :
    𝟙 ((Kbi.total (.up ℕ)).X 1) =
      biProj1 Kbi 0 1 ≫ Kbi.ιTotal (.up ℕ) 0 1 1 rfl +
      biProj1 Kbi 1 0 ≫ Kbi.ιTotal (.up ℕ) 1 0 1 rfl := by
  refine HomologicalComplex₂.total.hom_ext _ fun p q hpq ↦ ?_
  have hpq' : p + q = 1 := hpq
  rw [Preadditive.comp_add, Category.comp_id]
  rcases (by omega : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [← Category.assoc, biProj1_id Kbi 0 1 rfl, Category.id_comp,
      ← Category.assoc, biProj1_zero Kbi rfl (Or.inl (by omega)), Limits.zero_comp, add_zero]
  · rw [← Category.assoc, biProj1_zero Kbi rfl (Or.inl (by omega)), Limits.zero_comp, zero_add,
      ← Category.assoc, biProj1_id Kbi 1 0 rfl, Category.id_comp]

def σ₀ {N : ℕ} (i : Fin N) : OrderedTuple N 0 := ⟨fun _ ↦ i, fun _ _ h ↦ absurd h (by lia)⟩
lemma hσ₀ {X : Scheme.{u}} {N : ℕ} (U : Fin N → X.Opens) (i : Fin N) : tupleOpen U (σ₀ i) = U i := by
  ext x; simp [tupleOpen, σ₀]

lemma cechDelta_zero_proj_q {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {N : ℕ} (U : Fin N → X.Opens) (q : ℕ) (τ : OrderedTuple N 1) :
    (cechDeRhamDelta R X U 0).f q ≫ colProj (U := U) 1 q τ =
      colProj (U := U) 0 q (tupleFace τ 0) ≫ (affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ 0)).f q -
      colProj (U := U) 0 q (tupleFace τ 1) ≫ (affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ 1)).f q := by
  have h : cechDeRhamDelta R X U 0 ≫ Pi.π (fun σ : OrderedTuple N 1 ↦ affineDeRhamComplex R X (tupleOpen U σ)) τ =
      (Pi.π (fun σ : OrderedTuple N 0 ↦ affineDeRhamComplex R X (tupleOpen U σ)) (tupleFace τ 0) ≫
        affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ 0)) -
      (Pi.π (fun σ : OrderedTuple N 0 ↦ affineDeRhamComplex R X (tupleOpen U σ)) (tupleFace τ 1) ≫
        affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ 1)) := by
    refine Eq.trans (Pi.lift_comp_π _ τ) ?_; erw [Fin.sum_univ_two]; simp [sub_eq_add_neg]; rfl
  exact HomologicalComplex.congr_hom h q

end Lib.HilbertModularForms.Geometry.Crystalline
