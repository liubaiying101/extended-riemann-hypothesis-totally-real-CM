module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GrauertAmple
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DetTensor
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.FiberIso
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.Modules.Pullback.ResidueField
import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.CategoryTheory.Thin
import TauCeti.Topology.Sheaves.Cohomology.Instances

/-!
# Link 1 (Arbitrary Characteristic): Global Transversal Basis & Determinant Shift

Characteristic-free versions of `GlobalBasis` built on `pushforwardTensorPow_anyChar`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- Rigidification line bundle `L := e^* M` on `S`. -/
def rigidificationLine {S : Scheme.{0}} (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme) :
    InvertibleSheaf S :=
  (InvertibleSheaf.pullback A.zeroSection).obj M

/-- Rigidified line bundle `M₀ := M ⊗ (π^* (e^* M))⁻¹` on `A`. -/
def normalizedSheaf {S : Scheme.{0}} (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme) :
    InvertibleSheaf A.toScheme :=
  M ⊗ InvertibleSheaf.dual ((InvertibleSheaf.pullback A.toOver.hom).obj (rigidificationLine A M))

/-- `π_* (M^{⊗ 1}) ≅ π_* M` via the right unitor `M ⊗ 𝒪_A ≅ M` (arbitrary char). -/
def pushforwardTensorPowOneIso_anyChar {S : Scheme.{0}} [IsReduced S] [IsLocallyNoetherian S]
    (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) :
    (pushforwardTensorPow_anyChar A M hpar hproj Nat.one_pos).obj ≅
      (Scheme.Modules.pushforward A.toOver.hom).obj M.obj :=
  (Scheme.Modules.pushforward A.toOver.hom).mapIso (ρ_ M.obj)

/-- **Link 1 (arbitrary characteristic)**: if global sections `s : Fin d → Γ(M, ⊤)` pull back to
`κ(x)`-linearly independent elements of the `d`-dimensional space `H⁰(A_x, M_x)` at every `x : S`,
then `free S (Fin d) ≅ π_* (M^{⊗ 1})`. -/
theorem pushforward_iso_free_of_fiber_linearIndependent_anyChar {S : Scheme.{0}}
    [IsReduced S] [IsLocallyNoetherian S]
    (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {d : ℕ} (s : Fin d → Γ(M.obj, ⊤))
    (hdim : ∀ x : S,
      letI : (A.baseChange (S.fromSpecResidueField x)).toScheme.Over
          (Spec (.of (S.residueField x))) :=
        ⟨(A.baseChange (S.fromSpecResidueField x)).toOver.hom⟩
      let p₁ : (A.baseChange (S.fromSpecResidueField x)).toScheme ⟶ A.toScheme :=
        pullback.fst A.toOver.hom (S.fromSpecResidueField x)
      Module.finrank (S.residueField x)
        (Scheme.Modules.Cohomology ((Scheme.Modules.pullback p₁).obj M.obj) 0) = d)
    (hlin : ∀ x : S,
      letI : (A.baseChange (S.fromSpecResidueField x)).toScheme.Over
          (Spec (.of (S.residueField x))) :=
        ⟨(A.baseChange (S.fromSpecResidueField x)).toOver.hom⟩
      let p₁ : (A.baseChange (S.fromSpecResidueField x)).toScheme ⟶ A.toScheme :=
        pullback.fst A.toOver.hom (S.fromSpecResidueField x)
      LinearIndependent (S.residueField x) (fun i : Fin d ↦
        (Scheme.Modules.cohomologyZeroEquiv _).symm (p₁.pullbackSections M.obj ⊤ (s i)))) :
    Nonempty (FiniteLocallyFreeSheaf.free S (Fin d) ≅
      pushforwardTensorPow_anyChar A M hpar hproj Nat.one_pos) := by
  let E := pushforwardTensorPow_anyChar A M hpar hproj Nat.one_pos
  let e1 : E.obj ≅ (Scheme.Modules.pushforward A.toOver.hom).obj M.obj :=
    pushforwardTensorPowOneIso_anyChar A M hpar hproj
  let s' : Fin d → Γ(E.obj, ⊤) := fun i ↦ e1.inv.app ⊤ (s i)
  let φ_obj : (FiniteLocallyFreeSheaf.free S (Fin d)).obj ⟶ E.obj :=
    (SheafOfModules.isColimitFreeCofan (R := S.ringCatSheaf) (Fin d)).desc
      (Cofan.mk E.obj fun i ↦ E.obj.unitHomEquivTop.symm (s' i))
  have hφ_ι : ∀ i : Fin d,
      SheafOfModules.ιFree (R := S.ringCatSheaf) i ≫ φ_obj = E.obj.unitHomEquivTop.symm (s' i) :=
    fun i ↦ (SheafOfModules.isColimitFreeCofan (R := S.ringCatSheaf) (Fin d)).fac _ ⟨i⟩
  let φ : FiniteLocallyFreeSheaf.free S (Fin d) ⟶ E := ⟨φ_obj⟩
  have hrk : ∀ x : S, (FiniteLocallyFreeSheaf.free S (Fin d)).rank x = E.rank x := fun x ↦ by
    rw [FiniteLocallyFreeSheaf.rank_free_apply, Nat.card_eq_fintype_card, Fintype.card_fin]
    let ι := S.fromSpecResidueField x
    have hpt : ι (IsLocalRing.closedPoint (S.residueField x)) = x :=
      S.fromSpecResidueField_apply x _
    rw [← hpt, rank_pushforwardTensorPow_of_field_anyChar A M hpar hproj Nat.one_pos
      (S.residueField x) ι]
    let _ : (A.baseChange ι).toScheme.Over (Spec (.of (S.residueField x))) :=
      ⟨(A.baseChange ι).toOver.hom⟩
    let p₁ : (A.baseChange ι).toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom ι
    let eCoh := cohomologyBaseLinearEquivOfIso (S.residueField x)
      ((Scheme.Modules.pullback p₁).mapIso (ρ_ M.obj)) 0
    exact (eCoh.finrank_eq.trans (hdim x)).symm
  have hinj : ∀ x : S, Function.Injective (LinearMap.baseChange
      (IsLocalRing.ResidueField (S.presheaf.stalk x)) (φ.hom.stalkₗ x)) := by
    intro x
    let κ := S.residueField x
    change Function.Injective (LinearMap.baseChange κ (φ.hom.stalkₗ x))
    let ι := S.fromSpecResidueField x
    let Ax := A.baseChange ι
    let _ : Ax.toScheme.Over (Spec (.of κ)) := ⟨Ax.toOver.hom⟩
    let p₁ : Ax.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom ι
    let w : CommSq p₁ Ax.toOver.hom A.toOver.hom ι :=
      (IsPullback.of_hasPullback A.toOver.hom ι).toCommSq
    have : E.obj.IsQuasicoherent := ((FiniteLocallyFreeSheaf.toQuasicoherent S).obj E).property
    let eFib : κ ⊗[S.presheaf.stalk x] E.obj.presheaf.stalk x ≃ₗ[κ]
        Γ((Scheme.Modules.pullback ι).obj E.obj, ⊤) :=
      Scheme.Modules.residueFieldPullbackSectionsEquiv x E.obj
    let _ : Ax.toOver.hom.IsOver (Spec (.of κ)) :=
      ⟨by
        change Ax.toOver.hom ≫ Spec.map (𝟙 (CommRingCat.of ↑κ)) = Ax.toOver.hom
        rw [Spec.map_id]; exact Category.comp_id (f := Ax.toOver.hom)⟩
    let h_bc : Γ((Scheme.Modules.pullback ι).obj E.obj, ⊤) →ₗ[κ]
        Γ((Scheme.Modules.pullback p₁).obj M.obj, ⊤) :=
      { toFun := fun t ↦
          ((Scheme.Modules.pullback p₁).map (ρ_ M.obj).hom).app ⊤
            (((Scheme.Modules.pushforwardBaseChange w).app (TauCeti.tensorPow M 1).obj).app ⊤ t)
        map_add' := fun a b ↦
          (congrArg _ (map_add (((Scheme.Modules.pushforwardBaseChange w).app
              (TauCeti.tensorPow M 1).obj).app ⊤).hom a b)).trans
            (map_add (((Scheme.Modules.pullback p₁).map (ρ_ M.obj).hom).app ⊤).hom _ _)
        map_smul' := fun c a ↦ by
          have hr_eq : ((Spec (.of κ)).baseRingToStructurePresheaf κ).app (op ⊤) c =
              (Scheme.ΓSpecIso κ).inv c := by
            rw [Scheme.baseRingToStructurePresheaf_app_top, CommRingCat.ofHom_apply,
              Scheme.Modules.baseRingToGlobalSections_apply]
            have h1 : (Spec (.of κ) ↘ Spec (.of κ)) = 𝟙 _ := by
              change Spec.map (𝟙 (CommRingCat.of ↑κ)) = _; exact Spec.map_id _
            rw [h1]; rfl
          have hc : c • a = ((Spec (.of κ)).baseRingToStructurePresheaf κ).app (op ⊤) c • a := by
            rw [hr_eq, Scheme.Modules.smul_Spec_def, Functor.map_apply_eq_self]
          rw [hc]
          erw [Scheme.Modules.Hom.app_smul]
          let y : Γ((Scheme.Modules.pushforward Ax.toOver.hom).obj
              ((Scheme.Modules.pullback p₁).obj (TauCeti.tensorPow M 1).obj), ⊤) :=
            ((Scheme.Modules.pushforwardBaseChange w).app (TauCeti.tensorPow M 1).obj).app ⊤ a
          have hp := Scheme.Modules.pushforward_baseRingToStructurePresheaf_smul κ Ax.toOver.hom
            ((Scheme.Modules.pullback p₁).obj (TauCeti.tensorPow M 1).obj) ⊤ c y
          change ((Scheme.Modules.pullback p₁).map (ρ_ M.obj).hom).app ⊤
              (((Spec (.of κ)).baseRingToStructurePresheaf κ).app (op ⊤) c • y) =
            c • ((Scheme.Modules.pullback p₁).map (ρ_ M.obj).hom).app ⊤ y
          erw [hp, Scheme.Modules.Hom.app_smul]
          exact (Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul κ
            Ax.toScheme ((Scheme.Modules.pullback p₁).obj M.obj) c _).symm }
    let bcMap : Γ((Scheme.Modules.pullback ι).obj E.obj, ⊤) →ₗ[κ]
        Scheme.Modules.Cohomology ((Scheme.Modules.pullback p₁).obj M.obj) 0 :=
      (Scheme.Modules.cohomologyZeroBaseLinearEquiv κ Ax.toScheme
        ((Scheme.Modules.pullback p₁).obj M.obj)).symm.toLinearMap.comp h_bc
    let Ψ : κ ⊗[S.presheaf.stalk x] E.obj.presheaf.stalk x →ₗ[κ]
        Scheme.Modules.Cohomology ((Scheme.Modules.pullback p₁).obj M.obj) 0 :=
      bcMap.comp eFib.toLinearMap
    let F_x := (FiniteLocallyFreeSheaf.free S (Fin d)).obj.presheaf.stalk x
    let f_x : κ ⊗[S.presheaf.stalk x] F_x →ₗ[κ]
        κ ⊗[S.presheaf.stalk x] E.obj.presheaf.stalk x :=
      LinearMap.baseChange κ (φ.hom.stalkₗ x)
    let g1 : (𝟙_ S.Modules).presheaf.stalk x :=
      (𝟙_ S.Modules).presheaf.germ ⊤ x trivial (1 : Γ(S, ⊤))
    let ιFreeMod (i : Fin d) : (𝟙_ S.Modules) ⟶ (FiniteLocallyFreeSheaf.free S (Fin d)).obj :=
      SheafOfModules.ιFree (R := S.ringCatSheaf) i
    let v : Fin d → κ ⊗[S.presheaf.stalk x] F_x := fun i ↦
      (1 : κ) ⊗ₜ[S.presheaf.stalk x] (Scheme.Modules.Hom.stalkₗ (ιFreeMod i) x g1)
    have hcomp_v : ∀ i : Fin d, Ψ (f_x (v i)) =
        (Scheme.Modules.cohomologyZeroEquiv _).symm (p₁.pullbackSections M.obj ⊤ (s i)) := by
      intro i
      have hfv : φ.hom.stalkₗ x (Scheme.Modules.Hom.stalkₗ (ιFreeMod i) x g1) =
          E.obj.presheaf.germ ⊤ x trivial (s' i) := by
        let u_i : (𝟙_ S.Modules) ⟶ E.obj := E.obj.unitHomEquivTop.symm (s' i)
        have hcomp : ιFreeMod i ≫ φ_obj = u_i := hφ_ι i
        change (φ_obj.stalkₗ x) (Scheme.Modules.Hom.stalkₗ (ιFreeMod i) x g1) = _
        rw [← LinearMap.comp_apply, ← Scheme.Modules.Hom.stalkₗ_comp, hcomp]
        have hxtop : x ∈ (⊤ : S.Opens) := trivial
        have hsg : Scheme.Modules.Hom.stalkₗ u_i x g1 =
            E.obj.presheaf.germ ⊤ x hxtop (u_i.app ⊤ (1 : Γ(S, ⊤))) :=
          Scheme.Modules.Hom.stalkₗ_germ u_i ⊤ x hxtop (1 : Γ(S, ⊤))
        rw [hsg]
        congr 1
        have hval := E.obj.unitHomEquivTop_symm_val_app (s' i) ⊤ (1 : Γ(S, ⊤))
        change (E.obj.unitHomEquivTop.symm (s' i)).val.app (op ⊤) (1 : Γ(S, ⊤)) = s' i
        rw [hval, one_smul]
        exact Functor.map_apply_eq_self E.obj.presheaf _ (s' i)
      have hfx : f_x (v i) = (1 : κ) ⊗ₜ[S.presheaf.stalk x] E.obj.presheaf.germ ⊤ x trivial (s' i) := by
        simp only [f_x, v, LinearMap.baseChange_tmul]; rw [hfv]
      have hxtop : x ∈ (⊤ : S.Opens) := trivial
      have hle : (⊤ : (Spec κ).Opens) ≤ ι ⁻¹ᵁ ⊤ :=
        (Scheme.fromSpecResidueField_preimage_eq_top x hxtop).ge
      have hefib : eFib ((1 : κ) ⊗ₜ[S.presheaf.stalk x] E.obj.presheaf.germ ⊤ x hxtop (s' i)) =
          ι.pullbackSectionsLE E.obj ⊤ ⊤ hle (s' i) :=
        (Scheme.Modules.residueFieldPullbackSectionsEquiv_tmul_germ x E.obj hxtop (1 : κ) (s' i)).trans
          (one_smul _ _)
      change bcMap (eFib (f_x (v i))) = _
      rw [hfx, hefib]
      apply (Scheme.Modules.cohomologyZeroEquiv ((Scheme.Modules.pullback p₁).obj M.obj)).injective
      have hRhs : Scheme.Modules.cohomologyZeroEquiv ((Scheme.Modules.pullback p₁).obj M.obj)
          ((Scheme.Modules.cohomologyZeroEquiv ((Scheme.Modules.pullback p₁).obj M.obj)).symm
            (p₁.pullbackSections M.obj ⊤ (s i))) = p₁.pullbackSections M.obj ⊤ (s i) :=
        AddEquiv.apply_symm_apply _ _
      have hLhs : Scheme.Modules.cohomologyZeroEquiv ((Scheme.Modules.pullback p₁).obj M.obj)
          (bcMap (ι.pullbackSectionsLE E.obj ⊤ ⊤ hle (s' i))) =
          ((Scheme.Modules.pullback p₁).map (ρ_ M.obj).hom).app ⊤
            (((Scheme.Modules.pushforwardBaseChange w).app (TauCeti.tensorPow M 1).obj).app ⊤
              (ι.pullbackSectionsLE E.obj ⊤ ⊤ hle (s' i))) := by
        rw [← Scheme.Modules.cohomologyZeroBaseLinearEquiv_apply κ Ax.toScheme]
        exact (Scheme.Modules.cohomologyZeroBaseLinearEquiv κ Ax.toScheme
          ((Scheme.Modules.pullback p₁).obj M.obj)).apply_symm_apply _
      rw [hLhs, hRhs]
      erw [Scheme.Modules.pushforwardBaseChange_app_app_pullbackSectionsLE w _ ⊤ ⊤ hle (s' i)]
      have hnat := Scheme.Hom.pullbackSectionsLE_naturality p₁ (TauCeti.tensorPow M 1).obj
        ⊤ ⊤ le_rfl (ρ_ M.obj).hom (s' i)
      erw [hnat]
      have hs' : ((ρ_ M.obj).hom).app ⊤ (s' i) = s i :=
        congrArg (fun (α : (Scheme.Modules.pushforward A.toOver.hom).obj M.obj ⟶ _) ↦
          α.app ⊤ (s i)) e1.inv_hom_id
      rw [hs']
      exact Scheme.Hom.pullbackSectionsLE_self p₁ M.obj ⊤ (s i)
    let bF : Module.Basis (Fin d) (S.presheaf.stalk x) F_x :=
      Module.finBasisOfFinrankEq _ _
        (((FiniteLocallyFreeSheaf.free S (Fin d)).finrank_stalk x).trans
          (by rw [FiniteLocallyFreeSheaf.rank_free_apply, Nat.card_eq_fintype_card, Fintype.card_fin]))
    by_cases hd : d = 0
    · subst hd
      have : Subsingleton (κ ⊗[S.presheaf.stalk x] F_x) :=
        (bF.baseChange κ).equivFun.toEquiv.subsingleton
      exact Function.injective_of_subsingleton _
    · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
      have hlin_img : LinearIndependent κ (fun i : Fin d ↦ Ψ (f_x (v i))) := by
        simpa only [hcomp_v] using hlin x
      have hlin_v : LinearIndependent κ v := LinearIndependent.of_comp (Ψ.comp f_x) hlin_img
      have hfinrk : Module.finrank κ (κ ⊗[S.presheaf.stalk x] F_x) = d :=
        (Module.finrank_eq_card_basis (bF.baseChange κ)).trans (Fintype.card_fin d)
      let bv : Module.Basis (Fin d) κ (κ ⊗[S.presheaf.stalk x] F_x) :=
        basisOfLinearIndependentOfCardEqFinrank hlin_v (by rw [hfinrk, Fintype.card_fin])
      have hinj_comp : Function.Injective (Ψ.comp f_x) := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro u hu
        rw [← bv.sum_repr u] at hu ⊢
        simp only [map_sum, _root_.map_smul, LinearMap.mem_ker] at hu
        have h0 : ∀ i : Fin d, bv.repr u i = 0 :=
          (linearIndependent_iff'.mp hlin_img) Finset.univ (fun i ↦ bv.repr u i)
            (by simpa [bv] using hu) |> fun h i ↦ h i (Finset.mem_univ i)
        simp [h0]
      exact Function.Injective.of_comp (f := Ψ) hinj_comp
  have : IsIso φ := isIso_of_fiber_injective φ hrk hinj
  exact ⟨asIso φ⟩

/-- Iso `(π_* M₀^{⊗ m}) ≅ (π_* M^{⊗ m}) ⊗ (L^{⊗ m})⁻¹` from the projection formula (arbitrary char). -/
lemma nonempty_pushforward_normalized_iso_anyChar {S : Scheme.{0}} [IsReduced S]
    [IsLocallyNoetherian S] (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {m : ℕ} (hm : 0 < m) :
    Nonempty ((Scheme.Modules.pushforward A.toOver.hom).obj
        (TauCeti.tensorPow (normalizedSheaf A M) m).obj ≅
      ((pushforwardTensorPow_anyChar A M hpar hproj hm) ⊗
        (InvertibleSheaf.toFiniteLocallyFree S).obj
          (InvertibleSheaf.dual (TauCeti.tensorPow (rigidificationLine A M) m))).obj) := by
  let L := rigidificationLine A M
  let LmDual : InvertibleSheaf S := InvertibleSheaf.dual (TauCeti.tensorPow L m)
  have hclass : LineBundleClass.mk (TauCeti.tensorPow (normalizedSheaf A M) m) =
      LineBundleClass.mk (((InvertibleSheaf.pullback A.toOver.hom).obj LmDual) ⊗
        TauCeti.tensorPow M m) := by
    rw [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorObj, LineBundleClass.mk_tensorPow,
      normalizedSheaf, LineBundleClass.mk_tensorObj, ← LineBundleClass.inv_mk,
      ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk,
      LineBundleClass.mk_tensorPow, LineBundleClass.pullback_inv, LineBundleClass.pullback_pow,
      mul_pow, inv_pow, mul_comm]
  obtain ⟨eM⟩ := LineBundleClass.mk_eq_mk_iff.mp hclass
  let LmDualFLF := (InvertibleSheaf.toFiniteLocallyFree S).obj LmDual
  let ePull : ((InvertibleSheaf.pullback A.toOver.hom).obj LmDual).obj ≅
      ((FiniteLocallyFreeSheaf.pullback A.toOver.hom).obj LmDualFLF).obj :=
    eqToIso ((InvertibleSheaf.pullback_obj_obj A.toOver.hom LmDual).trans
      (FiniteLocallyFreeSheaf.pullback_obj_obj A.toOver.hom LmDualFLF).symm)
  have hpf := (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso A.toOver.hom LmDualFLF).app
    (TauCeti.tensorPow M m).obj
  let e1 : (Scheme.Modules.pushforward A.toOver.hom).obj
      (TauCeti.tensorPow (normalizedSheaf A M) m).obj ≅
      LmDualFLF.obj ⊗ (pushforwardTensorPow_anyChar A M hpar hproj hm).obj :=
    (Scheme.Modules.pushforward A.toOver.hom).mapIso
      (eM ≪≫ (ePull ⊗ᵢ Iso.refl (TauCeti.tensorPow M m).obj)) ≪≫ hpf.symm
  exact ⟨e1 ≪≫ β_ LmDualFLF.obj (pushforwardTensorPow_anyChar A M hpar hproj hm).obj⟩

/-- Pushforward `π_* (M₀^{⊗ m})` as a `FiniteLocallyFreeSheaf S` (arbitrary char). -/
def pushforwardTensorPowNormalized_anyChar {S : Scheme.{0}} [IsReduced S] [IsLocallyNoetherian S]
    (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {m : ℕ} (hm : 0 < m) : FiniteLocallyFreeSheaf S :=
  ⟨(Scheme.Modules.pushforward A.toOver.hom).obj (TauCeti.tensorPow (normalizedSheaf A M) m).obj,
    by
      obtain ⟨e⟩ := nonempty_pushforward_normalized_iso_anyChar A M hpar hproj hm
      exact (Scheme.Modules.isFiniteLocallyFree S).prop_of_iso e.symm
        ((pushforwardTensorPow_anyChar A M hpar hproj hm ⊗
          (InvertibleSheaf.toFiniteLocallyFree S).obj
            (InvertibleSheaf.dual (TauCeti.tensorPow (rigidificationLine A M) m))).property)⟩

lemma rank_pushforwardTensorPowNormalized_anyChar {S : Scheme.{0}} [IsReduced S]
    [IsLocallyNoetherian S] (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {m : ℕ} (hm : 0 < m) (x : S) :
    (pushforwardTensorPowNormalized_anyChar A M hpar hproj hm).rank x =
      (pushforwardTensorPow_anyChar A M hpar hproj hm).rank x := by
  obtain ⟨e⟩ := nonempty_pushforward_normalized_iso_anyChar A M hpar hproj hm
  have h1 := DFunLike.congr_fun
    (FiniteLocallyFreeSheaf.rank_eq_of_iso
      (E := pushforwardTensorPowNormalized_anyChar A M hpar hproj hm)
      (F := pushforwardTensorPow_anyChar A M hpar hproj hm ⊗
        (InvertibleSheaf.toFiniteLocallyFree S).obj
          (InvertibleSheaf.dual (TauCeti.tensorPow (rigidificationLine A M) m))) e) x
  rw [h1, FiniteLocallyFreeSheaf.rank_tensor_apply,
    InvertibleSheaf.rank_toFiniteLocallyFree_apply, mul_one]

/-- **Determinant shift (arbitrary char)**: `det(π_* M^{⊗ m}) = det(π_* M₀^{⊗ m}) * L^{r * m}`
in `LineBundleClass S` whenever `π_* M^{⊗ m}` has constant rank `r`. -/
theorem det_pushforwardTensorPow_eq_normalized_anyChar {S : Scheme.{0}} [IsReduced S]
    [IsLocallyNoetherian S] (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {m r : ℕ} (hm : 0 < m)
    (hr : ∀ x : S, (pushforwardTensorPow_anyChar A M hpar hproj hm).rank x = r) :
    LineBundleClass.mk (FiniteLocallyFreeSheaf.det (pushforwardTensorPow_anyChar A M hpar hproj hm)) =
      LineBundleClass.mk (FiniteLocallyFreeSheaf.det
        (pushforwardTensorPowNormalized_anyChar A M hpar hproj hm)) *
        (LineBundleClass.mk (rigidificationLine A M)) ^ (r * m) := by
  let E := pushforwardTensorPow_anyChar A M hpar hproj hm
  let E₀ := pushforwardTensorPowNormalized_anyChar A M hpar hproj hm
  let LmDual := InvertibleSheaf.dual (TauCeti.tensorPow (rigidificationLine A M) m)
  obtain ⟨e⟩ := nonempty_pushforward_normalized_iso_anyChar A M hpar hproj hm
  let eFLF : E₀ ≅ E ⊗ (InvertibleSheaf.toFiniteLocallyFree S).obj LmDual :=
    ObjectProperty.isoMk _ e
  have hdet_eq : LineBundleClass.mk (FiniteLocallyFreeSheaf.det E₀) =
      LineBundleClass.mk (FiniteLocallyFreeSheaf.det
        (E ⊗ (InvertibleSheaf.toFiniteLocallyFree S).obj LmDual)) := by
    let eDet : FiniteLocallyFreeSheaf.det E₀ ≅
        FiniteLocallyFreeSheaf.det (E ⊗ (InvertibleSheaf.toFiniteLocallyFree S).obj LmDual) :=
      eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _).symm ≪≫
        (FiniteLocallyFreeSheaf.determinantCore S).mapIso (Core.isoMk eFLF) ≪≫
        eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _)
    exact LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible S).ι.mapIso eDet⟩
  rw [hdet_eq, det_tensor_invertible E LmDual hr, ← LineBundleClass.inv_mk,
    LineBundleClass.mk_tensorPow, inv_pow, ← pow_mul, mul_comm m r,
    mul_assoc, inv_mul_cancel, mul_one]

/-- Under a global basis `free S (Fin d) ≅ π_* M`, `det(π_* M) = 1` and
`det(π_* M₀) = L^{-d}` in `LineBundleClass S` (arbitrary char). -/
theorem det_pushforwardTensorPowNormalized_one_eq_anyChar {S : Scheme.{0}}
    [IsReduced S] [IsLocallyNoetherian S]
    (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {d : ℕ}
    (hfree : Nonempty (FiniteLocallyFreeSheaf.free S (Fin d) ≅
      pushforwardTensorPow_anyChar A M hpar hproj Nat.one_pos)) :
    LineBundleClass.mk (FiniteLocallyFreeSheaf.det
        (pushforwardTensorPow_anyChar A M hpar hproj Nat.one_pos)) = 1 ∧
      LineBundleClass.mk (FiniteLocallyFreeSheaf.det
        (pushforwardTensorPowNormalized_anyChar A M hpar hproj Nat.one_pos)) =
        (LineBundleClass.mk (rigidificationLine A M)) ^ (-(d : ℤ)) := by
  obtain ⟨e⟩ := hfree
  have hQ1 : LineBundleClass.mk (FiniteLocallyFreeSheaf.det
      (pushforwardTensorPow_anyChar A M hpar hproj Nat.one_pos)) = 1 := by
    let eDet : FiniteLocallyFreeSheaf.det (pushforwardTensorPow_anyChar A M hpar hproj Nat.one_pos) ≅
        FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.free S (Fin d)) :=
      eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _).symm ≪≫
        (FiniteLocallyFreeSheaf.determinantCore S).mapIso (Core.isoMk e.symm) ≪≫
        eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _)
    have h1 := LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible S).ι.mapIso eDet⟩
    exact h1.trans (det_free_eq_one S (Fin d))
  have hrk : ∀ x : S, (pushforwardTensorPow_anyChar A M hpar hproj Nat.one_pos).rank x = d := fun x ↦ by
    have h1 := DFunLike.congr_fun (FiniteLocallyFreeSheaf.rank_eq_of_iso
      ((Scheme.Modules.isFiniteLocallyFree S).ι.mapIso e.symm)) x
    exact h1.trans (by rw [FiniteLocallyFreeSheaf.rank_free_apply, Nat.card_eq_fintype_card, Fintype.card_fin])
  have hshift := det_pushforwardTensorPow_eq_normalized_anyChar A M hpar hproj Nat.one_pos hrk
  rw [hQ1, mul_one] at hshift
  refine ⟨hQ1, ?_⟩
  rw [zpow_neg, zpow_natCast]
  exact eq_inv_of_mul_eq_one_left hshift.symm

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
