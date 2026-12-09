module

public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange

/-!
# Flat Base Change of Global Sections and `ℒ^{⊗ q} ⊗ -` (`g = 1`)

Provides `ResMod` (diamond-free scalar-restriction synonym), `bijective_baseTopHom_of_isPullback`,
`flatPullbackGlobalEquiv` (with naturality), and `pullbackTensorPowLeftIso` (with naturality).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section BaseModWrapper

/-- Type synonym turning a `Γ`-module `M` into an `O`-module via `f : O →+* Γ`. -/
@[nolint unusedArguments]
def ResMod {O Γ : Type} [CommRing O] [CommRing Γ] (_f : O →+* Γ) (M : Type) : Type := M

instance {O Γ : Type} [CommRing O] [CommRing Γ] (f : O →+* Γ) (M : Type) [AddCommGroup M] :
    AddCommGroup (ResMod f M) :=
  inferInstanceAs (AddCommGroup M)

instance {O Γ : Type} [CommRing O] [CommRing Γ] (f : O →+* Γ) (M : Type) [AddCommGroup M]
    [Module Γ M] : Module O (ResMod f M) :=
  Module.compHom M f

def resModLinearMap {O Γ : Type} [CommRing O] [CommRing Γ] (f : O →+* Γ) {M N : Type}
    [AddCommGroup M] [Module Γ M] [AddCommGroup N] [Module Γ N] (u : M →ₗ[Γ] N) :
    ResMod f M →ₗ[O] ResMod f N where
  toFun := u
  map_add' := u.map_add
  map_smul' r x := u.map_smul (f r) x

def resModLinearEquiv {O Γ : Type} [CommRing O] [CommRing Γ] (f : O →+* Γ) {M N : Type}
    [AddCommGroup M] [Module Γ M] [AddCommGroup N] [Module Γ N] (e : M ≃ₗ[Γ] N) :
    ResMod f M ≃ₗ[O] ResMod f N where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add' := e.map_add
  map_smul' r x := e.map_smul (f r) x

def resModAction {O Γ : Type} [CommRing O] [CommRing Γ] (f : O →+* Γ) {G : Type*} [Monoid G]
    {M : Type} [AddCommGroup M] [Module Γ M] (ρ : G →* Module.End Γ M) :
    G →* Module.End O (ResMod f M) where
  toFun a := resModLinearMap f (ρ a)
  map_one' := LinearMap.ext fun (x : M) ↦ by
    change ρ 1 x = x; rw [map_one]; rfl
  map_mul' a b := LinearMap.ext fun (x : M) ↦ by
    change ρ (a * b) x = ρ a (ρ b x); rw [map_mul]; rfl

/-- Base-changed `G`-action on `R' ⊗[O] M`. -/
def baseChangeAction {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R']
    {G : Type*} [Monoid G] {M : Type} [AddCommGroup M] [Module O M]
    (ρ : G →* Module.End O M) :
    G →* Module.End R' (R' ⊗[O] M) where
  toFun a := (ρ a).baseChange R'
  map_one' := LinearMap.ext fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul r m =>
      change (ρ 1).baseChange R' (r ⊗ₜ[O] m) = r ⊗ₜ[O] m
      rw [LinearMap.baseChange_tmul, map_one, one_apply_eq_self]
    | add x y ihx ihy => rw [map_add, ihx, ihy]; rfl
  map_mul' a b := LinearMap.ext fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul r m =>
      change (ρ (a * b)).baseChange R' (r ⊗ₜ[O] m) =
        (ρ a).baseChange R' ((ρ b).baseChange R' (r ⊗ₜ[O] m))
      simp [LinearMap.baseChange_tmul, map_mul]
    | add x y ihx ihy =>
      change (ρ (a * b)).baseChange R' (x + y) =
        (ρ a).baseChange R' ((ρ b).baseChange R' (x + y))
      simp only [map_add]; exact congrArg₂ (· + ·) ihx ihy

/-- Base-ring-to-global-sections ring homomorphism `O →+* Γ(Y, ⊤)`. -/
def baseTopHom (O : Type) [CommRing O] (Y : Scheme.{0}) [Y.Over (Spec (.of O))] :
    O →+* Γ(Y, ⊤) :=
  ((Y.baseRingToStructurePresheaf O).app (op ⊤)).hom

theorem baseTopHom_eq_appTop (O : Type) [CommRing O] (Y : Scheme.{0}) [Y.Over (Spec (.of O))] :
    baseTopHom O Y = (Y ↘ Spec (.of O)).appTop.hom.comp (Scheme.ΓSpecIso (.of O)).inv.hom := by
  ext r
  simp [baseTopHom, show (TopologicalSpace.Opens.leTop (⊤ : Y.Opens)).op = 𝟙 _ from
    Subsingleton.elim _ _]
  rfl

end BaseModWrapper

section FlatGlobalBaseChange

private lemma isIso_inr_of_isPushout {C : Type*} [Category* C] {W X Y Z : C}
    {f : W ⟶ X} {g : W ⟶ Y} {inl : X ⟶ Z} {inr : Y ⟶ Z}
    (hpo : IsPushout f g inl inr) [IsIso f] : IsIso inr :=
  let u : Z ⟶ Y := hpo.desc (inv f ≫ g) (𝟙 Y) (by simp)
  ⟨u, hpo.inr_desc _ _ _, hpo.hom_ext
    (by rw [Category.comp_id, ← Category.assoc, hpo.inl_desc, Category.assoc, ← hpo.w,
          IsIso.inv_hom_id_assoc])
    (by rw [Category.comp_id, ← Category.assoc, hpo.inr_desc, Category.id_comp])⟩

variable {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R'] [Module.Flat O R']
  {Y Y' : Scheme.{0}} [Y.Over (Spec (.of O))] [Y'.Over (Spec (.of R'))]
  [CompactSpace Y] [QuasiSeparatedSpace Y]

/-- Flat base change preserves `O ≃+* Γ(Y, ⊤)` on a qcqs scheme `Y`. -/
theorem bijective_baseTopHom_of_isPullback {g : Y' ⟶ Y}
    (H : IsPullback g (Y' ↘ Spec (.of R')) (Y ↘ Spec (.of O))
      (Spec.map (CommRingCat.ofHom (algebraMap O R'))))
    (hO : Function.Bijective (baseTopHom O Y)) :
    Function.Bijective (baseTopHom R' Y') := by
  have hpo := isPushout_baseRingToStructurePresheaf_app_of_flat H
    (W := ⊤) (by simpa using isCompact_univ (X := Y))
    (by simpa using isQuasiSeparated_univ (α := Y))
    (W' := ⊤) g.preimage_top.symm
  have _ : IsIso ((Y.baseRingToStructurePresheaf O).app (op ⊤)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hO
  have _ : IsIso ((Y'.baseRingToStructurePresheaf R').app (op ⊤)) :=
    isIso_inr_of_isPushout hpo
  exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance

/-- `R'`-linear global-section base-change isomorphism `R' ⊗[O] Γ(N, ⊤) ≃ₗ[R'] Γ(g^* N, ⊤)`. -/
def flatPullbackGlobalEquiv {g : Y' ⟶ Y}
    (H : IsPullback g (Y' ↘ Spec (.of R')) (Y ↘ Spec (.of O))
      (Spec.map (CommRingCat.ofHom (algebraMap O R'))))
    (N : Y.Modules) [N.IsQuasicoherent] :
    (R' ⊗[O] ResMod (baseTopHom O Y) Γ(N, ⊤)) ≃ₗ[R']
      ResMod (baseTopHom R' Y') Γ((Scheme.Modules.pullback g).obj N, ⊤) := by
  let : Algebra O Γ(Y, ⊤) := ((Y.baseRingToStructurePresheaf O).app (op ⊤)).hom.toAlgebra
  let : Module O Γ(N, ⊤) := Scheme.Modules.sectionsBaseModule O N ⊤
  have : IsScalarTower O Γ(Y, ⊤) Γ(N, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  let : Algebra R' Γ(Y', g ⁻¹ᵁ ⊤) :=
    ((Y'.baseRingToStructurePresheaf R').app (op (g ⁻¹ᵁ ⊤))).hom.toAlgebra
  let : Module R' Γ((Scheme.Modules.pullback g).obj N, g ⁻¹ᵁ ⊤) :=
    Scheme.Modules.sectionsBaseModule R' ((Scheme.Modules.pullback g).obj N) (g ⁻¹ᵁ ⊤)
  have : IsScalarTower R' Γ(Y', g ⁻¹ᵁ ⊤) Γ((Scheme.Modules.pullback g).obj N, g ⁻¹ᵁ ⊤) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let : Module O Γ((Scheme.Modules.pullback g).obj N, g ⁻¹ᵁ ⊤) :=
    Module.compHom _ (algebraMap O R')
  have : IsScalarTower O R' Γ((Scheme.Modules.pullback g).obj N, g ⁻¹ᵁ ⊤) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have hbc : IsBaseChange R' (g.pullbackSectionsBaseLinear N ⊤ H.toCommSq) :=
    g.isBaseChange_pullbackSections_of_isQuasiSeparated N H
      (by simpa using isCompact_univ (X := Y))
      (by simpa using isQuasiSeparated_univ (α := Y))
  let e1 : (R' ⊗[O] Γ(N, ⊤)) ≃ₗ[R'] Γ((Scheme.Modules.pullback g).obj N, g ⁻¹ᵁ ⊤) := hbc.equiv
  let P := (Scheme.Modules.pullback g).obj N
  let htop : g ⁻¹ᵁ ⊤ = ⊤ := g.preimage_top
  let e2 : Γ(P, g ⁻¹ᵁ ⊤) ≃ₗ[R'] ResMod (baseTopHom R' Y') Γ(P, ⊤) :=
    { toFun := P.presheaf.map (eqToHom htop.symm).op
      invFun := P.presheaf.map (eqToHom htop).op
      left_inv := fun x ↦ by
        rw [← ConcreteCategory.comp_apply, ← P.presheaf.map_comp, ← op_comp, eqToHom_trans,
          eqToHom_refl, op_id, P.presheaf.map_id, ConcreteCategory.id_apply]
      right_inv := fun (x : Γ(P, ⊤)) ↦ by
        rw [← ConcreteCategory.comp_apply, ← P.presheaf.map_comp, ← op_comp, eqToHom_trans,
          eqToHom_refl, op_id, P.presheaf.map_id, ConcreteCategory.id_apply]
      map_add' := map_add _
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply]
        change P.presheaf.map (eqToHom htop.symm).op
            (((Y'.baseRingToStructurePresheaf R').app (op (g ⁻¹ᵁ ⊤))).hom r • x) =
          baseTopHom R' Y' r • P.presheaf.map (eqToHom htop.symm).op x
        rw [P.map_smul]
        exact congrArg (· • _) (ConcreteCategory.congr_hom
          ((Y'.baseRingToStructurePresheaf R').naturality (eqToHom htop.symm).op) r).symm }
  exact e1.trans e2

theorem flatPullbackGlobalEquiv_tmul {g : Y' ⟶ Y}
    (H : IsPullback g (Y' ↘ Spec (.of R')) (Y ↘ Spec (.of O))
      (Spec.map (CommRingCat.ofHom (algebraMap O R'))))
    (N : Y.Modules) [N.IsQuasicoherent] (r : R') (s : Γ(N, ⊤)) :
    (flatPullbackGlobalEquiv H N (r ⊗ₜ[O] s) : Γ((Scheme.Modules.pullback g).obj N, ⊤)) =
      baseTopHom R' Y' r •
        ((Scheme.Modules.pullback g).obj N).presheaf.map (eqToHom g.preimage_top.symm).op
          (g.pullbackSections N ⊤ s) := by
  let : Algebra O Γ(Y, ⊤) := ((Y.baseRingToStructurePresheaf O).app (op ⊤)).hom.toAlgebra
  let : Module O Γ(N, ⊤) := Scheme.Modules.sectionsBaseModule O N ⊤
  have : IsScalarTower O Γ(Y, ⊤) Γ(N, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  let : Algebra R' Γ(Y', g ⁻¹ᵁ ⊤) :=
    ((Y'.baseRingToStructurePresheaf R').app (op (g ⁻¹ᵁ ⊤))).hom.toAlgebra
  let : Module R' Γ((Scheme.Modules.pullback g).obj N, g ⁻¹ᵁ ⊤) :=
    Scheme.Modules.sectionsBaseModule R' ((Scheme.Modules.pullback g).obj N) (g ⁻¹ᵁ ⊤)
  have : IsScalarTower R' Γ(Y', g ⁻¹ᵁ ⊤) Γ((Scheme.Modules.pullback g).obj N, g ⁻¹ᵁ ⊤) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let : Module O Γ((Scheme.Modules.pullback g).obj N, g ⁻¹ᵁ ⊤) :=
    Module.compHom _ (algebraMap O R')
  have : IsScalarTower O R' Γ((Scheme.Modules.pullback g).obj N, g ⁻¹ᵁ ⊤) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have hbc : IsBaseChange R' (g.pullbackSectionsBaseLinear N ⊤ H.toCommSq) :=
    g.isBaseChange_pullbackSections_of_isQuasiSeparated N H
      (by simpa using isCompact_univ (X := Y))
      (by simpa using isQuasiSeparated_univ (α := Y))
  have h1 : hbc.equiv (r ⊗ₜ[O] s) =
      ((Y'.baseRingToStructurePresheaf R').app (op (g ⁻¹ᵁ ⊤))).hom r •
        g.pullbackSections N ⊤ s := by
    rw [IsBaseChange.equiv_tmul, Scheme.Hom.pullbackSectionsBaseLinear_apply]; rfl
  change ((Scheme.Modules.pullback g).obj N).presheaf.map (eqToHom g.preimage_top.symm).op
      (hbc.equiv (r ⊗ₜ[O] s)) = _
  rw [h1, ((Scheme.Modules.pullback g).obj N).map_smul]
  exact congrArg (· • _) (ConcreteCategory.congr_hom
    ((Y'.baseRingToStructurePresheaf R').naturality (eqToHom g.preimage_top.symm).op) r).symm

theorem flatPullbackGlobalEquiv_naturality {g : Y' ⟶ Y}
    (H : IsPullback g (Y' ↘ Spec (.of R')) (Y ↘ Spec (.of O))
      (Spec.map (CommRingCat.ofHom (algebraMap O R'))))
    {N₁ N₂ : Y.Modules} [N₁.IsQuasicoherent] [N₂.IsQuasicoherent]
    (f : N₁ ⟶ N₂) (x : R' ⊗[O] ResMod (baseTopHom O Y) Γ(N₁, ⊤)) :
    flatPullbackGlobalEquiv H N₂
        ((resModLinearMap (baseTopHom O Y) ((Scheme.Modules.sectionsFunctor ⊤).map f).hom).baseChange
          R' x) =
      resModLinearMap (baseTopHom R' Y')
        ((Scheme.Modules.sectionsFunctor ⊤).map ((Scheme.Modules.pullback g).map f)).hom
        (flatPullbackGlobalEquiv H N₁ x) := by
  let L₁ : (R' ⊗[O] ResMod (baseTopHom O Y) Γ(N₁, ⊤)) →ₗ[R']
      (R' ⊗[O] ResMod (baseTopHom O Y) Γ(N₂, ⊤)) :=
    (resModLinearMap (baseTopHom O Y) ((Scheme.Modules.sectionsFunctor ⊤).map f).hom).baseChange R'
  let L₂ : ResMod (baseTopHom R' Y') Γ((Scheme.Modules.pullback g).obj N₁, ⊤) →ₗ[R']
      ResMod (baseTopHom R' Y') Γ((Scheme.Modules.pullback g).obj N₂, ⊤) :=
    resModLinearMap (baseTopHom R' Y')
      ((Scheme.Modules.sectionsFunctor ⊤).map ((Scheme.Modules.pullback g).map f)).hom
  change flatPullbackGlobalEquiv H N₂ (L₁ x) = L₂ (flatPullbackGlobalEquiv H N₁ x)
  induction x using TensorProduct.inductionOn with
  | tmul r s =>
    let t : ResMod (baseTopHom O Y) Γ(N₂, ⊤) := f.app ⊤ s
    have hL : L₁ (r ⊗ₜ[O] s) = r ⊗ₜ[O] t :=
      LinearMap.baseChange_tmul
        (resModLinearMap (baseTopHom O Y) ((Scheme.Modules.sectionsFunctor ⊤).map f).hom) r s
    rw [hL]
    change (flatPullbackGlobalEquiv H N₂ (r ⊗ₜ[O] t) :
        Γ((Scheme.Modules.pullback g).obj N₂, ⊤)) =
      ((Scheme.Modules.pullback g).map f).app ⊤ (flatPullbackGlobalEquiv H N₁ (r ⊗ₜ[O] s))
    rw [flatPullbackGlobalEquiv_tmul H N₂ r (f.app ⊤ s),
      flatPullbackGlobalEquiv_tmul H N₁ r s,
      ((Scheme.Modules.pullback g).map f).app_smul, ← g.pullbackSections_naturality N₁ ⊤ f s]
    congr 1
    exact (PresheafOfModules.naturality_apply ((Scheme.Modules.pullback g).map f).val
      (eqToHom g.preimage_top.symm).op (g.pullbackSections N₁ ⊤ s)).symm
  | add x y ihx ihy =>
    rw [L₁.map_add, (flatPullbackGlobalEquiv H N₂).map_add,
      (flatPullbackGlobalEquiv H N₁).map_add, L₂.map_add, ihx, ihy]

end FlatGlobalBaseChange

section TwistPullback

/-- Natural isomorphism `g^* (ℒ^{⊗ q} ⊗ N) ≅ (g^* ℒ)^{⊗ q} ⊗ g^* N`. -/
def pullbackTensorPowLeftIso {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) (ℒ : InvertibleSheaf Y) (q : ℕ)
    (N : Y.Modules) :
    (Scheme.Modules.pullback g).obj ((TauCeti.tensorPow ℒ q).obj ⊗ N) ≅
      (TauCeti.tensorPow ((InvertibleSheaf.pullback g).obj ℒ) q).obj ⊗
        (Scheme.Modules.pullback g).obj N :=
  (Functor.Monoidal.μIso (Scheme.Modules.pullback g) (TauCeti.tensorPow ℒ q).obj N).symm ≪≫
    whiskerRightIso (InvertibleSheaf.nonempty_pullback_tensorPow_iso g ℒ q).some
      ((Scheme.Modules.pullback g).obj N)

private lemma δ_whiskerRight_nat {C D : Type*} [Category* C] [MonoidalCategory C]
    [Category* D] [MonoidalCategory D] (F : C ⥤ D) [F.OplaxMonoidal]
    {L : C} {L' : D} (e : F.obj L ⟶ L') {N₁ N₂ : C} (f : N₁ ⟶ N₂) :
    F.map (L ◁ f) ≫ (Functor.OplaxMonoidal.δ F L N₂ ≫ e ▷ F.obj N₂) =
      (Functor.OplaxMonoidal.δ F L N₁ ≫ e ▷ F.obj N₁) ≫ (L' ◁ F.map f) := by
  rw [← Category.assoc, ← Functor.OplaxMonoidal.δ_natural_right F L f,
    Category.assoc, Category.assoc, whisker_exchange]

theorem pullbackTensorPowLeftIso_naturality {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)
    (ℒ : InvertibleSheaf Y) (q : ℕ) {N₁ N₂ : Y.Modules} (f : N₁ ⟶ N₂) :
    (Scheme.Modules.pullback g).map ((tensorLeft (TauCeti.tensorPow ℒ q).obj).map f) ≫
        (pullbackTensorPowLeftIso g ℒ q N₂).hom =
      (pullbackTensorPowLeftIso g ℒ q N₁).hom ≫
        (tensorLeft (TauCeti.tensorPow ((InvertibleSheaf.pullback g).obj ℒ) q).obj).map
          ((Scheme.Modules.pullback g).map f) :=
  δ_whiskerRight_nat (Scheme.Modules.pullback g)
    (InvertibleSheaf.nonempty_pullback_tensorPow_iso g ℒ q).some.hom f

end TwistPullback

end Lib.HilbertModularForms.Silliman.DegreeOne
