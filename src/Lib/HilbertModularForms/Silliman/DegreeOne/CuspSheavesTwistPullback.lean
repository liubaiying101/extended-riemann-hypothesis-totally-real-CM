module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesAction
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesBridge
public import Lib.HilbertModularForms.Silliman.DegreeOne.ProjectionFormulaComp
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Veronese
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma

/-!
# Equivariant Projection Formula & `ℒ_mid` Pullback Twist Bridge (`g = 1`)

Proves:
1. `pullbackInvTri`, `pullbackInvTri_natural`, and `pullbackInvTri_comp_congr`: `α`-equivariance of
   pullback composition/congruence along `α ≫ π = π`, `α ≫ ν = ν`, `π ≫ g = ν ≫ f`.
2. `midPushforward_tensorLeft_comm`: compatibility of `midPushforward` with `pfTensorLeftIso`.
3. `yMidProjPullbackTensorPowIso` and `yMidProjPullbackTensorPowIso_equivariant`: explicit
   `yZeroAut`-equivariant isomorphism identifying `(yMidProj)^* (ℒ_mid^{⊗ q})` with
   `(yZeroProj)^* 𝒪_{ℙ¹}(D * q)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GradedAlgebra TauCeti.InvariantQuotient
  TauCeti.SymmetricAlgebra
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section PullbackCoherenceAndProjection

universe u

def pullbackInvTri {X Y : Scheme.{u}} (α : X ⟶ X) (π : X ⟶ Y) (hπ : α ≫ π = π)
    (A : Y.Modules) :
    (Scheme.Modules.pullback π).obj A ≅
      (Scheme.Modules.pullback α).obj ((Scheme.Modules.pullback π).obj A) :=
  (Scheme.Modules.pullbackCongr hπ.symm).app A ≪≫ (Scheme.Modules.pullbackComp α π).symm.app A

lemma pullbackInvTri_natural {X Y : Scheme.{u}} (α : X ⟶ X) (π : X ⟶ Y) (hπ : α ≫ π = π)
    {A B : Y.Modules} (e : A ⟶ B) :
    (Scheme.Modules.pullback π).map e ≫ (pullbackInvTri α π hπ B).hom =
      (pullbackInvTri α π hπ A).hom ≫
        (Scheme.Modules.pullback α).map ((Scheme.Modules.pullback π).map e) := by
  dsimp only [pullbackInvTri, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv]
  rw [← Category.assoc, (Scheme.Modules.pullbackCongr hπ.symm).hom.naturality e, Category.assoc]
  exact congrArg (_ ≫ ·) ((Scheme.Modules.pullbackComp α π).inv.naturality e)

lemma pullbackInvTri_comp_congr {X Y Z W : Scheme.{u}}
    (α : X ⟶ X) (π : X ⟶ Y) (ν : X ⟶ Z) (g : Y ⟶ W) (f : Z ⟶ W)
    (hπ : α ≫ π = π) (hν : α ≫ ν = ν) (hsq : π ≫ g = ν ≫ f) (M : W.Modules) :
    let c : (Scheme.Modules.pullback π).obj ((Scheme.Modules.pullback g).obj M) ⟶
        (Scheme.Modules.pullback ν).obj ((Scheme.Modules.pullback f).obj M) :=
      (Scheme.Modules.pullbackComp π g).hom.app M ≫
        (Scheme.Modules.pullbackCongr hsq).hom.app M ≫
        (Scheme.Modules.pullbackComp ν f).inv.app M
    c ≫ (pullbackInvTri α ν hν ((Scheme.Modules.pullback f).obj M)).hom =
      (pullbackInvTri α π hπ ((Scheme.Modules.pullback g).obj M)).hom ≫
        (Scheme.Modules.pullback α).map c := by
  intro c
  have hπg : α ≫ π ≫ g = π ≫ g := by rw [← Category.assoc, hπ]
  have hνf : α ≫ ν ≫ f = ν ≫ f := by rw [← Category.assoc, hν]
  have h1 := Scheme.Modules.pullbackComp_hom_app_comp_pullbackCongr_hom_app_comp_pullbackComp_inv_app
    α π g hπ M
  have h2 := Scheme.Modules.pullbackComp_hom_app_comp_pullbackCongr_hom_app_comp_pullbackComp_inv_app
    α ν f hν M
  have hcongr_comp (k : X ⟶ W) (p : α ≫ k = k) :
      (Scheme.Modules.pullbackCongr p.symm).hom.app M ≫
        (Scheme.Modules.pullbackCongr p).hom.app M = 𝟙 _ := by simp [Scheme.Modules.pullbackCongr]
  have h1' : (Scheme.Modules.pullbackCongr hπ.symm).hom.app ((Scheme.Modules.pullback g).obj M) ≫
      (Scheme.Modules.pullbackComp α π).inv.app ((Scheme.Modules.pullback g).obj M) ≫
      (Scheme.Modules.pullback α).map ((Scheme.Modules.pullbackComp π g).hom.app M) =
      (Scheme.Modules.pullbackComp π g).hom.app M ≫
        (Scheme.Modules.pullbackCongr hπg.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp α (π ≫ g)).inv.app M := by
    rw [← cancel_mono ((Scheme.Modules.pullback α).map ((Scheme.Modules.pullbackComp π g).inv.app M) ≫
      (Scheme.Modules.pullbackComp α π).hom.app ((Scheme.Modules.pullback g).obj M) ≫
      (Scheme.Modules.pullbackCongr hπ).hom.app ((Scheme.Modules.pullback g).obj M))]
    simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
    dsimp only [Functor.comp_obj]
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc]
    have hc1 : (Scheme.Modules.pullbackCongr hπ.symm).hom.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackCongr hπ).hom.app ((Scheme.Modules.pullback g).obj M) = 𝟙 _ := by
      simp [Scheme.Modules.pullbackCongr]
    rw [hc1]; symm; rw [← h1]
    simp only [Iso.inv_hom_id_app_assoc]
    rw [← Category.assoc ((Scheme.Modules.pullbackCongr _).hom.app M),
      hcongr_comp (π ≫ g) hπg, Category.id_comp, Iso.hom_inv_id_app]; rfl
  have h2' : (Scheme.Modules.pullbackComp ν f).inv.app M ≫
      (Scheme.Modules.pullbackCongr hν.symm).hom.app ((Scheme.Modules.pullback f).obj M) ≫
      (Scheme.Modules.pullbackComp α ν).inv.app ((Scheme.Modules.pullback f).obj M) =
      (Scheme.Modules.pullbackCongr hνf.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp α (ν ≫ f)).inv.app M ≫
        (Scheme.Modules.pullback α).map ((Scheme.Modules.pullbackComp ν f).inv.app M) := by
    rw [← cancel_epi ((Scheme.Modules.pullbackComp ν f).hom.app M), Iso.hom_inv_id_app_assoc,
      ← cancel_mono ((Scheme.Modules.pullbackComp α ν).hom.app ((Scheme.Modules.pullback f).obj M) ≫
      (Scheme.Modules.pullbackCongr hν).hom.app ((Scheme.Modules.pullback f).obj M))]
    simp only [Category.assoc]
    have hc5 : (Scheme.Modules.pullbackCongr hν.symm).hom.app ((Scheme.Modules.pullback f).obj M) ≫
        (Scheme.Modules.pullbackComp α ν).inv.app ((Scheme.Modules.pullback f).obj M) ≫
        (Scheme.Modules.pullbackComp α ν).hom.app ((Scheme.Modules.pullback f).obj M) ≫
        (Scheme.Modules.pullbackCongr hν).hom.app ((Scheme.Modules.pullback f).obj M) = 𝟙 _ := by
      simp [Scheme.Modules.pullbackCongr]
    rw [hc5]; symm; rw [← h2]
    simp only [Iso.inv_hom_id_app_assoc]
    rw [← Category.assoc ((Scheme.Modules.pullbackCongr _).hom.app M),
      hcongr_comp (ν ≫ f) hνf, Category.id_comp, Iso.hom_inv_id_app]; rfl
  dsimp only [c, pullbackInvTri, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv]
  simp only [Category.assoc, Functor.map_comp]
  rw [h2']
  have hmid_eq : (Scheme.Modules.pullbackCongr hsq).hom.app M ≫
      (Scheme.Modules.pullbackCongr hνf.symm).hom.app M ≫
      (Scheme.Modules.pullbackComp α (ν ≫ f)).inv.app M =
      (Scheme.Modules.pullbackCongr hπg.symm).hom.app M ≫
      (Scheme.Modules.pullbackComp α (π ≫ g)).inv.app M ≫
      (Scheme.Modules.pullback α).map ((Scheme.Modules.pullbackCongr hsq).hom.app M) := by
    have hp := Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app α hsq M
    symm
    rw [hp]
    simp only [← Category.assoc]
    congr 1; simp [Scheme.Modules.pullbackCongr]
  have hmid_eq_assoc := reassoc_of% hmid_eq
  have h1'_assoc := reassoc_of% h1'.symm
  rw [hmid_eq_assoc, h1'_assoc]

lemma midPushforward_tensorLeft_comm {X Y : Scheme.{0}} (π : X ⟶ Y)
    (E : FiniteLocallyFreeSheaf Y) (M : X.Modules) {α : X ⟶ X} (hπ : α ≫ π = π)
    (L : (Scheme.Modules.pushforward α).obj M ⟶ M) :
    let E' := (FiniteLocallyFreeSheaf.pullback π).obj E
    let κ : E'.obj ⟶ ((FiniteLocallyFreeSheaf.pullback α).obj E').obj :=
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E) ≫
        (pullbackInvTri α π hπ E.obj).hom ≫
        (Scheme.Modules.pullback α).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E).symm) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj α E').symm
    let L_twist : (Scheme.Modules.pushforward α).obj (E'.obj ⊗ M) ⟶ E'.obj ⊗ M :=
      (Scheme.Modules.pushforward α).map (κ ▷ M) ≫
        (pfTensorLeftIso α E').inv.app M ≫ (E'.obj ◁ L)
    (E.obj ◁ midPushforward π M hπ L) ≫ (pfTensorLeftIso π E).hom.app M =
      (pfTensorLeftIso π E).hom.app M ≫ midPushforward π (E'.obj ⊗ M) hπ L_twist := by
  intro E' κ L_twist
  let κ_iso := (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
    ((FiniteLocallyFreeSheaf.pullbackComp α π).app E)
  have hκ_id : κ ≫ κ_iso.hom = eqToHom (congrArg (fun g ↦
      ((FiniteLocallyFreeSheaf.pullback g).obj E).obj) hπ.symm) := by
    dsimp only [κ, κ_iso, pullbackInvTri, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv]
    have hmap_eq {A B : _} (p : A = B) :
        (Scheme.Modules.pullback α).map (eqToHom p) =
          eqToHom (congrArg (Scheme.Modules.pullback α).obj p) := by
      subst p; simp
    change _ ≫ ((FiniteLocallyFreeSheaf.pullbackComp α π).hom.app E).hom = _
    rw [FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom]
    simp only [Category.assoc, hmap_eq, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.inv_hom_id_app_assoc]
    simp [Scheme.Modules.pullbackCongr]
  have hκ_eq : eqToHom (congrArg (fun g ↦
      ((FiniteLocallyFreeSheaf.pullback g).obj E).obj) hπ.symm) ≫ κ_iso.inv = κ := by
    rw [← hκ_id, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hpf_comp : (E.obj ◁ (Scheme.Modules.pushforwardComp α π).inv.app M) ≫
      (pfTensorLeftIso π E).hom.app ((Scheme.Modules.pushforward α).obj M) =
      (pfTensorLeftIso (α ≫ π) E).hom.app M ≫
        (Scheme.Modules.pushforward (α ≫ π)).map (κ_iso.inv ▷ M) ≫
        (Scheme.Modules.pushforwardComp α π).inv.app (((FiniteLocallyFreeSheaf.pullback α).obj E').obj ⊗ M) ≫
        (Scheme.Modules.pushforward π).map ((pfTensorLeftIso α E').inv.app M) := by
    rw [pfTensorLeftIso_comp α π E M]
    dsimp only [κ_iso]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc (Scheme.Modules.pushforward (α ≫ π)), ← comp_whiskerRight,
      Iso.hom_inv_id, id_whiskerRight]
    erw [CategoryTheory.Functor.map_id]
    rw [Category.id_comp]
    erw [Iso.hom_inv_id_app_assoc]
    rw [← Functor.map_comp, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
  have heq : (E.obj ◁ (Scheme.Modules.pushforwardCongr hπ.symm).hom.app M) ≫
      (pfTensorLeftIso (α ≫ π) E).hom.app M =
      (pfTensorLeftIso π E).hom.app M ≫
        (Scheme.Modules.pushforwardCongr hπ.symm).hom.app (E'.obj ⊗ M) ≫
        (Scheme.Modules.pushforward (α ≫ π)).map (eqToHom (congrArg (fun g ↦
          ((FiniteLocallyFreeSheaf.pullback g).obj E).obj) hπ.symm) ▷ M) := by
    have heq2 := pfTensorLeftIso_eq_of_eq hπ.symm E M
    rw [← cancel_mono ((Scheme.Modules.pushforward (α ≫ π)).map
      (eqToHom (congrArg (fun g ↦ ((FiniteLocallyFreeSheaf.pullback g).obj E).obj) hπ) ▷ M))]
    simp only [Category.assoc, ← Functor.map_comp, ← comp_whiskerRight, eqToHom_trans,
      eqToHom_refl, id_whiskerRight]
    exact heq2.symm
  dsimp only [midPushforward, L_twist]
  rw [whiskerLeft_comp, whiskerLeft_comp]
  have hnat_pf : E.obj ◁ (Scheme.Modules.pushforward π).map L ≫ (pfTensorLeftIso π E).hom.app M =
      (pfTensorLeftIso π E).hom.app ((Scheme.Modules.pushforward α).obj M) ≫
        (Scheme.Modules.pushforward π).map (E'.obj ◁ L) :=
    (pfTensorLeftIso π E).hom.naturality L
  rw [Category.assoc, Category.assoc _ (E.obj ◁ (Scheme.Modules.pushforward π).map L), hnat_pf,
    ← Category.assoc (E.obj ◁ (Scheme.Modules.pushforwardComp α π).inv.app M), hpf_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (E.obj ◁ (Scheme.Modules.pushforwardCongr hπ.symm).hom.app M), heq]
  simp only [Category.assoc]
  congr 1; congr 1
  rw [← Category.assoc ((Scheme.Modules.pushforward (α ≫ π)).map (eqToHom _ ▷ M)),
    ← Functor.map_comp, ← comp_whiskerRight, hκ_eq,
    ← Category.assoc ((Scheme.Modules.pushforward (α ≫ π)).map (κ ▷ M)),
    (Scheme.Modules.pushforwardComp α π).inv.naturality (κ ▷ M),
    Category.assoc]
  dsimp only [Functor.comp_map]
  rw [← Functor.map_comp, ← Functor.map_comp]

end PullbackCoherenceAndProjection

section YMidPullbackTwist

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

attribute [local instance] MvPolynomial.gradedAlgebra trivMulActionFinTwo

def pullbackTensorPowSheafIso {X Y : Scheme.{0}} (f : X ⟶ Y) (L : InvertibleSheaf Y) :
    (q : ℕ) →
      (TauCeti.tensorPow ((InvertibleSheaf.pullback f).obj L) q).obj ≅
        (Scheme.Modules.pullback f).obj (TauCeti.tensorPow L q).obj
  | 0 =>
    eqToIso (InvertibleSheaf.tensorPow_obj ((InvertibleSheaf.pullback f).obj L) 0) ≪≫
      (Scheme.Modules.pullbackObjUnitIso f).symm ≪≫
      (Scheme.Modules.pullback f).mapIso (eqToIso (InvertibleSheaf.tensorPow_obj L 0).symm)
  | q + 1 =>
    eqToIso (InvertibleSheaf.tensorPow_obj _ (q + 1)) ≪≫
      eqToIso (TauCeti.tensorPow_succ ((InvertibleSheaf.pullback f).obj L).obj q) ≪≫
      (eqToIso ((InvertibleSheaf.pullback_obj_obj f L).symm) ⊗ᵢ
        (eqToIso (InvertibleSheaf.tensorPow_obj _ q).symm ≪≫ pullbackTensorPowSheafIso f L q)) ≪≫
      (asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) L.obj (TauCeti.tensorPow L q).obj)).symm ≪≫
      (Scheme.Modules.pullback f).mapIso
        (eqToIso (congrArg (L.obj ⊗ ·) (InvertibleSheaf.tensorPow_obj L q)) ≪≫
          eqToIso (TauCeti.tensorPow_succ L.obj q).symm ≪≫
          eqToIso (InvertibleSheaf.tensorPow_obj L (q + 1)).symm)

def twistingSheafPullbackToProj1 (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (q : ℕ) :
    let _ : NeZero (vgMid B N).D := ⟨(vgMid B N).hD.ne'⟩
    let 𝒜T := MvPolynomial.homogeneousSubmodule (vgMid B N).T B.RLoc
    let f₀ : projectiveLine B.RLoc ⟶ Proj 𝒜T :=
      (projectiveLineIsoProjMvPolyGOne B.RLoc).hom ≫
        (Proj.veroneseIso (MvPolynomial.homogeneousSubmodule (Fin 2) B.RLoc) (vgMid B N).D).inv ≫
        Proj.map (veroneseTGradedHom B N) (irrelevant_le_map_veroneseTGradedHom B N)
    (Scheme.Modules.pullback f₀).obj (Proj.twistingSheaf 𝒜T (q : ℤ)) ≅
      (𝒪_proj1 B.RLoc (((vgMid B N).D * q : ℕ) : ℤ)).obj := by
  have : NeZero (vgMid B N).D := ⟨(vgMid B N).hD.ne'⟩
  intro _ 𝒜T f₀
  let 𝒜₂ := MvPolynomial.homogeneousSubmodule (Fin 2) B.RLoc
  let D := (vgMid B N).D
  let hXcov : ⨆ t : (vgMid B N).T, Proj.basicOpen 𝒜T (MvPolynomial.X t) = ⊤ :=
    Proj.iSup_basicOpen_eq_top _ _ (MvPolynomial.irrelevant_eq_span_X _ _).le
  let e_map : (Scheme.Modules.pullback (Proj.map (veroneseTGradedHom B N)
      (irrelevant_le_map_veroneseTGradedHom B N))).obj (Proj.twistingSheaf 𝒜T (q : ℤ)) ≅
      Proj.twistingSheaf (veroneseGrading 𝒜₂ D) (q : ℤ) :=
    Proj.pullbackTwistingSheafIso (veroneseTGradedHom B N) (irrelevant_le_map_veroneseTGradedHom B N)
      (fun t ↦ MvPolynomial.X t)
      (fun t ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ t))
      hXcov (q : ℤ)
  let e_ver : (Scheme.Modules.pullback (Proj.veroneseIso 𝒜₂ D).inv).obj
      (Proj.twistingSheaf (veroneseGrading 𝒜₂ D) (q : ℤ)) ≅ Proj.twistingSheaf 𝒜₂ (((D * q : ℕ) : ℤ)) :=
    Proj.pullbackVeroneseTwistingSheafIso 𝒜₂ D (q : ℤ)
  let e_proj1 : (Scheme.Modules.pullback (projectiveLineIsoProjMvPolyGOne B.RLoc).hom).obj
      (Proj.twistingSheaf 𝒜₂ (((D * q : ℕ) : ℤ))) ≅
      (𝒪_proj1 B.RLoc (((D * q : ℕ) : ℤ))).obj :=
    eqToIso (congrArg (fun f ↦ (Scheme.Modules.pullback f).obj (Proj.twistingSheaf 𝒜₂ _))
        (Proj.mapIso_hom _ _ _ _)) ≪≫
      Proj.pullbackTwistingSheafIso (mvPolyFinTwoGradedHomGOne B.RLoc) _
        (fun i : Fin 2 ↦ MvPolynomial.X i)
        (fun i ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ i))
        (Proj.iSup_basicOpen_eq_top _ _ (MvPolynomial.irrelevant_eq_span_X _ _).le) _
  exact (Scheme.Modules.pullbackComp (projectiveLineIsoProjMvPolyGOne B.RLoc).hom
    ((Proj.veroneseIso 𝒜₂ D).inv ≫ Proj.map (veroneseTGradedHom B N) _)).symm.app _ ≪≫
    (Scheme.Modules.pullback (projectiveLineIsoProjMvPolyGOne B.RLoc).hom).mapIso
      ((Scheme.Modules.pullbackComp (Proj.veroneseIso 𝒜₂ D).inv
        (Proj.map (veroneseTGradedHom B N) _)).symm.app _ ≪≫
      (Scheme.Modules.pullback (Proj.veroneseIso 𝒜₂ D).inv).mapIso e_map ≪≫ e_ver) ≪≫
    e_proj1

def yMidTensorPowPullbackIso (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) (q : ℕ) :
    (TauCeti.tensorPow (ℒ_mid B hmN) q).obj ≅
      (Scheme.Modules.pullback (yMidVeroneseProj B hmN)).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (vgMid B N).T B.RLoc) (q : ℤ)) := by
  let _ := (vgMid B N).fintypeT
  let 𝒜T := MvPolynomial.homogeneousSubmodule (vgMid B N).T B.RLoc
  let hXcov : ⨆ t : (vgMid B N).T, Proj.basicOpen 𝒜T (MvPolynomial.X t) = ⊤ :=
    Proj.iSup_basicOpen_eq_top _ _ (MvPolynomial.irrelevant_eq_span_X _ _).le
  let hInvT : TauCeti.SheafOfModules.IsInvertible (R := (Proj 𝒜T).ringCatSheaf) (Proj.twistingSheaf 𝒜T 1) :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top (fun t : (vgMid B N).T ↦ MvPolynomial.X t)
      (fun t ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ t)) hXcov 1
  let ℒT : InvertibleSheaf (Proj 𝒜T) := ⟨Proj.twistingSheaf 𝒜T 1, hInvT⟩
  let e1 : (TauCeti.tensorPow (ℒ_mid B hmN) q).obj ≅
      (Scheme.Modules.pullback (yMidVeroneseProj B hmN)).obj (TauCeti.tensorPow ℒT q).obj :=
    pullbackTensorPowSheafIso (yMidVeroneseProj B hmN) ℒT q
  let e2 : (TauCeti.tensorPow ℒT q).obj ≅ Proj.twistingSheaf 𝒜T (q : ℤ) :=
    eqToIso (InvertibleSheaf.tensorPow_obj ℒT q) ≪≫
      Proj.tensorPowTwistingSheafIso (fun t : (vgMid B N).T ↦ MvPolynomial.X t)
        (fun t ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ t)) hXcov q
  exact e1 ≪≫ (Scheme.Modules.pullback (yMidVeroneseProj B hmN)).mapIso e2

lemma yMidProj_comp_yMidVeroneseProj_eq (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ}
    [NeZero N] (hmN : m ∣ N) :
    let _ : NeZero (vgMid B N).D := ⟨(vgMid B N).hD.ne'⟩
    yMidProj B hmN ≫ yMidVeroneseProj B hmN =
      yZeroProj B hmN ≫ (projectiveLineIsoProjMvPolyGOne B.RLoc).hom ≫
        (Proj.veroneseIso (MvPolynomial.homogeneousSubmodule (Fin 2) B.RLoc) (vgMid B N).D).inv ≫
        Proj.map (veroneseTGradedHom B N) (irrelevant_le_map_veroneseTGradedHom B N) := by
  have : NeZero (vgMid B N).D := ⟨(vgMid B N).hD.ne'⟩
  rw [show yMidProj B hmN ≫ yMidVeroneseProj B hmN =
      yZeroToMvProj B hmN ≫ projToVeronese B.RLoc (Fin 2) (ZMod N)ˣ (vgMid B N) from
    projection_quotProjDesc _ _ _ _ _ _ _, yZeroToMvProj,
    projToVeronese_eq_veroneseIso_inv_comp_map B N, Category.assoc]

def pullbackTwistIso {X Y Z W : Scheme.{0}}
    (π : X ⟶ Y) (ν : X ⟶ Z) (g : Y ⟶ W) (f : Z ⟶ W) (hsq : π ≫ g = ν ≫ f)
    (E_mid : FiniteLocallyFreeSheaf Y) (M : W.Modules) (N : Z.Modules)
    (e1 : E_mid.obj ≅ (Scheme.Modules.pullback g).obj M)
    (e2 : (Scheme.Modules.pullback f).obj M ≅ N) :
    ((FiniteLocallyFreeSheaf.pullback π).obj E_mid).obj ≅ (Scheme.Modules.pullback ν).obj N :=
  eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj π E_mid) ≪≫
    (Scheme.Modules.pullback π).mapIso e1 ≪≫ (Scheme.Modules.pullbackComp π g).app M ≪≫
    (Scheme.Modules.pullbackCongr hsq).app M ≪≫ (Scheme.Modules.pullbackComp ν f).symm.app M ≪≫
    (Scheme.Modules.pullback ν).mapIso e2

def yMidProjPullbackTensorPowIso (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) (q : ℕ) :
    ((FiniteLocallyFreeSheaf.pullback (yMidProj B hmN)).obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj (TauCeti.tensorPow (ℒ_mid B hmN) q))).obj ≅
      (Scheme.Modules.pullback (yZeroProj B hmN)).obj
        (𝒪_proj1 B.RLoc (((vgMid B N).D * q : ℕ) : ℤ)).obj :=
  pullbackTwistIso (yMidProj B hmN) (yZeroProj B hmN) (yMidVeroneseProj B hmN) _
    (yMidProj_comp_yMidVeroneseProj_eq B hmN) _ _ _
    (yMidTensorPowPullbackIso B hmN q) (twistingSheafPullbackToProj1 B q)

private lemma pullbackInvTri_twist_coh {X Y Z W : Scheme.{0}}
    (α : X ⟶ X) (π : X ⟶ Y) (ν : X ⟶ Z) (g : Y ⟶ W) (f : Z ⟶ W)
    (hπ : α ≫ π = π) (hν : α ≫ ν = ν) (hsq : π ≫ g = ν ≫ f)
    (E_mid : FiniteLocallyFreeSheaf Y) (M : W.Modules) (N : Z.Modules)
    (e1 : E_mid.obj ≅ (Scheme.Modules.pullback g).obj M)
    (e2 : (Scheme.Modules.pullback f).obj M ≅ N) :
    let E' := (FiniteLocallyFreeSheaf.pullback π).obj E_mid
    let hobj : E'.obj = (Scheme.Modules.pullback π).obj E_mid.obj :=
      FiniteLocallyFreeSheaf.pullback_obj_obj π E_mid
    let κ : E'.obj ⟶ (Scheme.Modules.pullback α).obj E'.obj :=
      eqToHom hobj ≫ (pullbackInvTri α π hπ E_mid.obj).hom ≫
        (Scheme.Modules.pullback α).map (eqToHom hobj.symm)
    let e := pullbackTwistIso π ν g f hsq E_mid M N e1 e2
    e.hom ≫ (pullbackInvTri α ν hν N).hom = κ ≫ (Scheme.Modules.pullback α).map e.hom := by
  intro E' hobj κ e
  dsimp only [e, pullbackTwistIso, κ, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
    Functor.mapIso_hom, eqToIso.hom]
  simp only [Category.assoc]
  rw [pullbackInvTri_natural α ν hν e2.hom]
  rw [reassoc_of% (pullbackInvTri_comp_congr α π ν g f hπ hν hsq M)]
  rw [reassoc_of% (pullbackInvTri_natural α π hπ e1.hom)]
  simp only [Functor.map_comp, Category.assoc]
  have hcancel : (Scheme.Modules.pullback α).map (eqToHom hobj.symm) ≫
      (Scheme.Modules.pullback α).map (eqToHom hobj) = 𝟙 _ := by
    rw [← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
  rw [← Category.assoc ((Scheme.Modules.pullback α).map (eqToHom hobj.symm)),
    hcancel, Category.id_comp]

lemma yMidProjPullbackTensorPowIso_equivariant (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) (q : ℕ) (a : (ZMod N)ˣ) :
    let α := (yZeroAut B hmN a⁻¹).asIso.hom
    let hπ : α ≫ yMidProj B hmN = yMidProj B hmN :=
      TauCeti.InvariantQuotient.asIso_hom_projection (hasInvariantAffineCover_yZero B hmN) a⁻¹
    let hν : α ≫ yZeroProj B hmN = yZeroProj B hmN := yZeroAut_comp_yZeroProj B hmN a⁻¹
    let E_mid := (InvertibleSheaf.toFiniteLocallyFree _).obj (TauCeti.tensorPow (ℒ_mid B hmN) q)
    let E' := (FiniteLocallyFreeSheaf.pullback (yMidProj B hmN)).obj E_mid
    let κ : E'.obj ⟶ (Scheme.Modules.pullback α).obj E'.obj :=
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (yMidProj B hmN) E_mid) ≫
        (pullbackInvTri α (yMidProj B hmN) hπ E_mid.obj).hom ≫
        (Scheme.Modules.pullback α).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (yMidProj B hmN) E_mid).symm)
    let e := yMidProjPullbackTensorPowIso B hmN q
    e.hom ≫ (pullbackInvTri α (yZeroProj B hmN) hν _).hom =
      κ ≫ (Scheme.Modules.pullback α).map e.hom := by
  intro α hπ hν E_mid E' κ e
  have he : e = pullbackTwistIso (yMidProj B hmN) (yZeroProj B hmN) (yMidVeroneseProj B hmN) _
      (yMidProj_comp_yMidVeroneseProj_eq B hmN) E_mid _ _
      (yMidTensorPowPullbackIso B hmN q) (twistingSheafPullbackToProj1 B q) := rfl
  rw [he]
  exact pullbackInvTri_twist_coh α (yMidProj B hmN) (yZeroProj B hmN) (yMidVeroneseProj B hmN) _
    hπ hν (yMidProj_comp_yMidVeroneseProj_eq B hmN) E_mid _ _
    (yMidTensorPowPullbackIso B hmN q) (twistingSheafPullbackToProj1 B q)

end YMidPullbackTwist

end Lib.HilbertModularForms.Silliman.DegreeOne
