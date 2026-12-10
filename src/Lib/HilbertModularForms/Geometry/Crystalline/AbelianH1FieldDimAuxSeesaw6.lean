module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxSeesaw1
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxSeesaw2
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxSeesaw3
import Mathlib.Tactic.Lemma

/-!
# Global sections of base changes as linear maps out of a finite module
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct
open MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

lemma eq_zero_of_nonvanishingLocus_eq_bot {X : Scheme.{u}} [IsReduced X] (M : InvertibleSheaf X)
    (s : Γ(M.obj, ⊤)) (hs : M.obj.nonvanishingLocus s = ⊥) : s = 0 := by
  refine TopCat.Presheaf.IsSheaf.section_ext M.obj.isSheaf fun x _ ↦ ?_
  obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization M.obj x
  let sV := M.obj.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s
  have hbot : X.basicOpen (Scheme.Modules.trivializationCoordinate M.obj t (𝟙 V) sV) = ⊥ := by
    rw [← Scheme.Modules.nonvanishingLocus_eq_basicOpen t (𝟙 V) sV,
      Scheme.Modules.nonvanishingLocus_map, hs, inf_bot_eq]
  have hcoord := eq_zero_of_basicOpen_eq_bot _ hbot
  refine ⟨V, le_top, hxV, ?_⟩
  change sV = M.obj.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op 0
  rw [Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator M.obj t (𝟙 V) sV,
    hcoord, zero_smul, map_zero]

private lemma dualBaseChangeEquiv_tmul {R S' P : Type u} [CommRing R] [CommRing S'] [Algebra R S']
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (s' : S') (p : P) (f : Module.Dual R P) :
    (dualBaseChangeEquiv (R := R) (S' := S') (P := P) (s' ⊗ₜ[R] p)) f = f p • s' := by
  unfold dualBaseChangeEquiv
  simp only [LinearEquiv.ofLinearMap, LinearEquiv.coe_mk,
    TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk]

lemma ker_dualBaseChangeEquiv_compat {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X_V : Scheme.{u}} [X_V.Over (Spec (.of R))] (M : InvertibleSheaf X_V)
    (zV : Spec (.of R) ⟶ X_V) (iso_zV : (Scheme.Modules.pullback zV).obj M.obj ≅ 𝟙_ (Spec (.of R)).Modules)
    (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (qtilde : P.X 0 →ₗ[R] Γ((Scheme.Modules.pullback zV).obj M.obj, ⊤))
    (hP : ∀ i, Module.Finite R (P.X i) ∧ Module.Projective R (P.X i))
    (hbc : ∀ (S' : Type u) [CommRing S'] [Algebra R S'] (Y : Scheme.{u}) [Y.Over (Spec (.of S'))]
      (g : Y ⟶ X_V), IsPullback g (Y ↘ Spec (.of S')) (X_V ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R S'))) →
      ∀ (zY : Spec (.of S') ⟶ Y), zY ≫ (Y ↘ Spec (.of S')) = 𝟙 _ →
      ∀ (hzg : zY ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R S')) ≫ zV),
      ∃ e : LinearMap.ker ((((ModuleCat.extendScalars.{u, u, u} (algebraMap R S')).mapHomologicalComplex
          _).obj P).d 0 1).hom ≃ₗ[S'] Γ((Scheme.Modules.pullback g).obj M.obj, ⊤),
        ∀ x, zY.pullbackSections ((Scheme.Modules.pullback g).obj M.obj) ⊤ (e x) =
          (((Scheme.Modules.pullbackComp zY g ≪≫ Scheme.Modules.pullbackCongr hzg ≪≫
            (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap R S'))) zV).symm).app
              M.obj).inv.app ⊤) (baseChangeGlobalSectionsMap ((Scheme.Modules.pullback zV).obj M.obj)
              ((LinearMap.baseChange S' qtilde) ((ModuleCat.extendScalarsAlgebraMapIso (P.X 0)).hom x.1)))) :
    let _ := globalSectionsBaseModule R (Spec (.of R)) ((Scheme.Modules.pullback zV).obj M.obj)
    let qR : P.X 0 →ₗ[R] R := (specUnitTopEquiv _ iso_zV).toLinearMap.comp qtilde
    let K_P := LinearMap.range (P.d 0 1).hom.dualMap
    let M_P := Module.Dual R (P.X 0) ⧸ K_P
    Module.Finite R M_P ∧
    ∀ (S' : Type u) [CommRing S'] [Algebra R S'] (Y : Scheme.{u}) [Y.Over (Spec (.of S'))]
      (g : Y ⟶ X_V), IsPullback g (Y ↘ Spec (.of S')) (X_V ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R S'))) →
      ∀ (zY : Spec (.of S') ⟶ Y), zY ≫ (Y ↘ Spec (.of S')) = 𝟙 _ →
      ∀ (hzg : zY ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R S')) ≫ zV),
      let π' := Spec.map (CommRingCat.ofHom (algebraMap R S'))
      let iso_zY : (Scheme.Modules.pullback zY).obj ((Scheme.Modules.pullback g).obj M.obj) ≅
          𝟙_ (Spec (.of S')).Modules :=
        (Scheme.Modules.pullbackComp zY g ≪≫ Scheme.Modules.pullbackCongr hzg ≪≫
          (Scheme.Modules.pullbackComp π' zV).symm).app M.obj ≪≫
          ((Scheme.Modules.pullback π').mapIso iso_zV ≪≫ pullbackObjUnitIso π')
      let _ := globalSectionsBaseModule S' (Spec (.of S'))
        ((Scheme.Modules.pullback zY).obj ((Scheme.Modules.pullback g).obj M.obj))
      ∃ (eM : (M_P →ₗ[R] S') ≃ₗ[S'] Γ((Scheme.Modules.pullback g).obj M.obj, ⊤)),
        ∀ α, specUnitTopEquiv _ iso_zY (zY.pullbackSections ((Scheme.Modules.pullback g).obj M.obj) ⊤ (eM α)) =
          α (K_P.mkQ qR) := by
  intro _ qR K_P M_P
  have _ : Module.Finite R (P.X 0) := (hP 0).1; have _ : Module.Projective R (P.X 0) := (hP 0).2
  have _ : Module.Finite R (P.X 1) := (hP 1).1; have _ : Module.Projective R (P.X 1) := (hP 1).2
  have _ : Module.Finite R M_P := Module.Finite.quotient R K_P
  refine ⟨inferInstance, fun S' _ _ Y _ g H zY hzY hzg ↦ ?_⟩
  intro π' iso_zY _
  let d₀ := (P.d 0 1).hom
  let e0 : S' ⊗[R] P.X 0 ≃ₗ[S'] (Module.Dual R (P.X 0) →ₗ[R] S') := dualBaseChangeEquiv
  let e1 : S' ⊗[R] P.X 1 ≃ₗ[S'] (Module.Dual R (P.X 1) →ₗ[R] S') := dualBaseChangeEquiv
  have he01 (x : S' ⊗[R] P.X 0) (f : Module.Dual R (P.X 1)) :
      e1 ((d₀.baseChange S') x) f = e0 x (d₀.dualMap f) := by
    induction x using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp [_root_.map_add, h₁, h₂]
    | tmul s' p =>
      rw [LinearMap.baseChange_tmul, dualBaseChangeEquiv_tmul, dualBaseChangeEquiv_tmul]
      rfl
  have hker_iff (x : S' ⊗[R] P.X 0) : x ∈ LinearMap.ker (d₀.baseChange S') ↔ K_P ≤ LinearMap.ker (e0 x) := by
    rw [LinearMap.mem_ker, ← e1.map_eq_zero_iff]
    refine ⟨fun h _ hy ↦ ?_, fun h ↦ LinearMap.ext fun f ↦ ?_⟩
    · obtain ⟨f, rfl⟩ := hy
      simpa [he01] using LinearMap.congr_fun h f
    · rw [he01]; exact h ⟨f, rfl⟩
  let eKerDual : (M_P →ₗ[R] S') ≃ₗ[S'] LinearMap.ker (d₀.baseChange S') :=
    { toFun α := ⟨e0.symm (α.comp K_P.mkQ), (hker_iff _).mpr fun _ hy ↦ by
        obtain ⟨f, rfl⟩ := hy
        rw [LinearMap.mem_ker, e0.apply_symm_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero K_P).mpr ⟨f, rfl⟩, map_zero]⟩
      invFun x := K_P.liftQ (e0 x.1) ((hker_iff x.1).mp x.2)
      left_inv α := LinearMap.ext fun m ↦ by
        induction m using Submodule.Quotient.induction_on with
        | H f => rw [Submodule.liftQ_apply, e0.apply_symm_apply]; rfl
      right_inv x := Subtype.ext (e0.symm_apply_apply x.1)
      map_add' α₁ α₂ := Subtype.ext (by
        have h : (α₁ + α₂).comp K_P.mkQ = α₁.comp K_P.mkQ + α₂.comp K_P.mkQ := by ext; simp
        simp [h])
      map_smul' s' α := Subtype.ext (by
        have h : (s' • α).comp K_P.mkQ = s' • (α.comp K_P.mkQ) := by ext; simp
        simp [h]) }
  obtain ⟨e_raw, he_raw⟩ := hbc S' Y g H zY hzY hzg
  let eM := eKerDual.trans ((extendScalarsKerEquiv P).symm.trans e_raw)
  refine ⟨eM, fun α ↦ ?_⟩
  let x : S' ⊗[R] P.X 0 := (eKerDual α).1
  have harg : (P.X 0).extendScalarsAlgebraMapIso.hom (((extendScalarsKerEquiv P).symm (eKerDual α)).1) = x :=
    congrArg Subtype.val ((extendScalarsKerEquiv P).apply_symm_apply _)
  have he_eval : specUnitTopEquiv _ iso_zY (zY.pullbackSections _ ⊤ (eM α)) =
      TensorProduct.AlgebraTensorModule.rid R S' S' ((LinearMap.baseChange S' qR) x) := by
    change specUnitTopEquiv _ iso_zY (zY.pullbackSections _ ⊤
      (e_raw ((extendScalarsKerEquiv P).symm (eKerDual α)))) = _
    rw [he_raw, harg]
    have hq_comp : (LinearMap.baseChange S' qR) x =
        (LinearMap.baseChange S' (specUnitTopEquiv _ iso_zV).toLinearMap) ((LinearMap.baseChange S' qtilde) x) := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    rw [hq_comp]
    induction ((LinearMap.baseChange S' qtilde) x) using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ =>
      rw [_root_.map_add, _root_.map_add, _root_.map_add, _root_.map_add, _root_.map_add, h₁, h₂]
    | tmul s' γ =>
      rw [LinearMap.baseChange_tmul, LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.rid_tmul,
        Algebra.smul_def, mul_comm]
      exact specUnitTopEquiv_pullbackSections_eq M.obj zV iso_zV g zY hzg s' γ
  rw [he_eval]
  have hrid : TensorProduct.AlgebraTensorModule.rid R S' S' ((LinearMap.baseChange S' qR) x) = e0 x qR := by
    induction x using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp [_root_.map_add, h₁, h₂]
    | tmul s' p =>
      rw [LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, dualBaseChangeEquiv_tmul]
  rw [hrid]; change e0 (e0.symm (α.comp K_P.mkQ)) qR = _; rw [e0.apply_symm_apply]; rfl

end Lib.HilbertModularForms.Geometry.Crystalline
