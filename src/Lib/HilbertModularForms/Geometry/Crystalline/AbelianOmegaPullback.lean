module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianHodgeOmega
public import Lib.HilbertModularForms.Geometry.Crystalline.HodgeFiltrationSeq
public import Mathlib.Order.CompletePartialOrder
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianOmegaPullbackAux1
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianOmegaPullbackAux2
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianOmegaPullbackAux6
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Translation-Invariance of `Ω¹_{A/R}` and Closedness of Invariant 1-Forms

Identifies `Ω¹_{A/R} ≅ A^* ω_{A/R}` for any abelian scheme `A` over `Spec R` and shows that when
`H⁰(A, 𝒪_A) ≃ₗ[R] R`, global invariant 1-forms compute `H¹(F¹ Tot• Č(U, Ω•))` (via
translation-invariance of global 1-forms and antisymmetrization injectivity in all characteristics
including char `2`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

theorem nonempty_relativeDifferentials_iso_pullback_hodge (R : Type u) [CommRing R]
    (A : AbelianScheme (Spec (.of R))) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    Nonempty (A.toScheme.relativeDifferentials R ≅
      (Scheme.Modules.pullback A.toOver.hom).obj (abelianHodgeSheaf R A)) := by
  let : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  let X := A.toOver
  let P := (A.prod A).toScheme
  let : P.Over (Spec (.of R)) := ⟨(A.prod A).toOver.hom⟩
  let p₁ : P ⟶ A.toScheme := pullback.fst A.toOver.hom A.toOver.hom
  let p₂ : P ⟶ A.toScheme := pullback.snd A.toOver.hom A.toOver.hom
  have : p₁.IsOver (Spec (.of R)) := ⟨rfl⟩
  have : p₂.IsOver (Spec (.of R)) := ⟨pullback.condition.symm⟩
  let Ω := A.toScheme.relativeDifferentials R
  have := isIso_biprodDesc_cotangentMap_prod R A
  let b : (Scheme.Modules.pullback p₁).obj Ω ⊞ (Scheme.Modules.pullback p₂).obj Ω ≅
      P.relativeDifferentials R :=
    asIso (biprod.desc (cotangentMap R p₁) (cotangentMap R p₂))
  let φ_over : X ⊗ X ⟶ X ⊗ X := lift (fst X X) (fst X X * snd X X)
  let ψ_over : X ⊗ X ⟶ X ⊗ X := lift (fst X X) ((fst X X)⁻¹ * snd X X)
  have hφψ_over : φ_over ≫ ψ_over = 𝟙 (X ⊗ X) := by
    ext1
    · simp [φ_over, ψ_over]
    · rw [Category.assoc, lift_snd, comp_mul, GrpObj.comp_inv, lift_fst, lift_snd,
        inv_mul_cancel_left, Category.id_comp]
  have hψφ_over : ψ_over ≫ φ_over = 𝟙 (X ⊗ X) := by
    ext1
    · simp [φ_over, ψ_over]
    · rw [Category.assoc, lift_snd, comp_mul, lift_fst, lift_snd, mul_inv_cancel_left,
        Category.id_comp]
  let φ : P ⟶ P := φ_over.left
  let ψ : P ⟶ P := ψ_over.left
  have hφ_iso : IsIso φ :=
    ⟨ψ, congrArg Over.Hom.left hφψ_over, congrArg Over.Hom.left hψφ_over⟩
  have hφ_over_spec : φ.IsOver (Spec (.of R)) := ⟨Over.w φ_over⟩
  have hφ₁ : φ ≫ p₁ = p₁ := by
    change (φ_over ≫ fst X X).left = (fst X X).left
    simp [φ_over]
  have hφ₂ : φ ≫ p₂ = μ[X].left := by
    change (φ_over ≫ snd X X).left = μ[X].left
    rw [lift_snd]
    change (lift (fst X X) (snd X X) ≫ μ[X]).left = μ[X].left
    rw [lift_fst_snd, Category.id_comp]
  let Fφ := Scheme.Modules.pullback φ
  let Y₁ := (Scheme.Modules.pullback p₁).obj Ω
  let Y₂ := (Scheme.Modules.pullback p₂).obj Ω
  let bφ : Fφ.obj Y₁ ⊞ Fφ.obj Y₂ ≅ Fφ.obj (Y₁ ⊞ Y₂) := functorBiprodIso Fφ Y₁ Y₂
  have hφ_cot : IsIso (cotangentMap R φ) := isIso_cotangentMap_of_isIso (R := R) φ
  let M : Fφ.obj Y₁ ⊞ Fφ.obj Y₂ ⟶ Y₁ ⊞ Y₂ :=
    bφ.hom ≫ Fφ.map b.hom ≫ cotangentMap R φ ≫ b.inv
  have hM_iso : IsIso M := @IsIso.comp_isIso _ _ _ _ _ _ _ bφ.isIso_hom
    (@IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso Fφ b.hom)
      (@IsIso.comp_isIso _ _ _ _ _ _ _ hφ_cot b.isIso_inv))
  have hM1'' : biprod.inl ≫ M =
      (pullbackComp φ p₁).hom.app Ω ≫ (pullbackCongr hφ₁).hom.app Ω ≫ biprod.inl := by
    have hinl : (biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₂) ≫ b.hom = cotangentMap R p₁ := biprod.inl_desc _ _
    calc biprod.inl ≫ M
        = ((Fφ.map (biprod.inl ≫ b.hom)) ≫ cotangentMap R φ) ≫ b.inv := by
          dsimp [M]; rw [functorBiprodIso_hom, biprod.inl_desc_assoc, ← Fφ.map_comp_assoc]; rfl
      _ = ((pullbackComp φ p₁).hom.app Ω ≫ (pullbackCongr hφ₁).hom.app Ω ≫
            (biprod.inl ≫ b.hom)) ≫ b.inv := by
          rw [hinl, ← Iso.hom_inv_id_app_assoc (pullbackComp φ p₁) Ω
              (Fφ.map (cotangentMap R p₁) ≫ cotangentMap R φ),
            ← cotangentMap_comp R φ p₁, ← cotangentMap_congr R hφ₁]
      _ = (pullbackComp φ p₁).hom.app Ω ≫ (pullbackCongr hφ₁).hom.app Ω ≫ biprod.inl := by
          simp only [Category.assoc, b.hom_inv_id, Category.comp_id]
  have h12 : biprod.inl ≫ M ≫ biprod.snd = 0 := by
    rw [← Category.assoc, hM1'', Category.assoc, Category.assoc]
    erw [biprod.inl_snd]
    rw [comp_zero, comp_zero]
  have h11 : IsIso (biprod.inl ≫ M ≫ biprod.fst) := by
    rw [← Category.assoc, hM1'', Category.assoc, Category.assoc]
    erw [biprod.inl_fst]
    rw [Category.comp_id]
    infer_instance
  have h22 : IsIso (biprod.inr ≫ M ≫ biprod.snd) :=
    isIso_snd_of_upper_tri M hM_iso h12 h11
  let isoP : Fφ.obj Y₂ ≅ Y₂ := asIso (biprod.inr ≫ M ≫ biprod.snd)
  let σ_over : X ⟶ X ⊗ X := lift (𝟙 X) (toUnit X ≫ η[X])
  let σ : A.toScheme ⟶ P := σ_over.left
  have hσ₂ : σ ≫ p₂ = A.toOver.hom ≫ A.zeroSection := by
    change (σ_over ≫ snd X X).left = (toUnit X ≫ η[X]).left
    simp [σ_over]
  have hσφ₂ : σ ≫ φ ≫ p₂ = 𝟙 A.toScheme := by
    change (σ_over ≫ φ_over ≫ snd X X).left = 𝟙 A.toScheme
    have h : σ_over ≫ φ_over ≫ snd X X = 𝟙 X := by
      change σ_over ≫ (lift (fst X X) (fst X X * snd X X) ≫ snd X X) = 𝟙 X
      rw [lift_snd, comp_mul]
      simp [σ_over]; rfl
    rw [h]; rfl
  let Fσ := Scheme.Modules.pullback σ
  exact ⟨(pullbackId A.toScheme).symm.app Ω ≪≫
    (pullbackCongr hσφ₂.symm).app Ω ≪≫
    ((pullbackComp σ (φ ≫ p₂)).app Ω).symm ≪≫
    Fσ.mapIso ((pullbackComp φ p₂).app Ω).symm ≪≫
    Fσ.mapIso isoP ≪≫
    (pullbackComp σ p₂).app Ω ≪≫
    (pullbackCongr hσ₂).app Ω ≪≫
    ((pullbackComp A.toOver.hom A.zeroSection).app Ω).symm⟩


/-- When `H⁰(A, 𝒪_A) ≃ₗ[R] R`, global 1-forms are identified with `ω_{A/R}` and are closed,
computing `H¹(F¹ Tot• Č(U, Ω•_{A/R}))`. -/
theorem nonempty_hodgeOmega_iso_homology_fil1_zero (R : Type u) [CommRing R]
    (A : AbelianScheme (Spec (.of R))) {N : ℕ} (U : Fin N → A.toScheme.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤)
    (h0 : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 0
      Nonempty (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0 ≃ₗ[R] R)) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    Nonempty (abelianHodgeOmega R A ≃ₗ[R] (cechDeRhamFil1 R A.toScheme U).homology 1) := by
  let X := A.toScheme; let π := A.toOver.hom
  let _ : X.Over (Spec (.of R)) := ⟨π⟩
  have : π.IsOver (Spec (.of R)) := ⟨by
    change π ≫ Spec.map (CommRingCat.ofHom (algebraMap R R)) = π; simp⟩
  have : IsIso π.appTop := isIso_appTop_abelian_of_h0 A h0
  have : Smooth (X ↘ Spec (.of R)) := A.smooth
  let E : FiniteLocallyFreeSheaf (Spec (.of R)) :=
    (FiniteLocallyFreeSheaf.pullback A.zeroSection).obj (FiniteLocallyFreeSheaf.relativeDifferentials R X)
  let N₀ : ModuleCat.{u} R := moduleSpecΓFunctor.obj E.obj
  obtain ⟨_, _⟩ := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ E
  have hE : E.obj = abelianHodgeSheaf R A :=
    (FiniteLocallyFreeSheaf.pullback_obj_obj _ _).trans
      (congrArg _ (FiniteLocallyFreeSheaf.relativeDifferentials_obj R X))
  have hQC : E.obj.IsQuasicoherent := inferInstanceAs E.obj.IsQuasicoherent
  have hIsoCounit : IsIso ((tilde.adjunction (R := .of R)).counit.app E.obj) :=
    @Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent _ E.obj hQC
  let eMod : abelianHodgeOmega R A ≃ₗ[R] Γ(abelianHodgeSheaf R A, ⊤) :=
    { toFun x := x
      invFun x := x
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' r x := by
        let _ : Algebra R Γ(Spec (.of R), ⊤) :=
          ((Spec (.of R)).baseRingToStructurePresheaf R).app (op ⊤) |>.hom.toAlgebra
        have hid : ((Spec (.of R)) ↘ Spec (.of R)) = 𝟙 _ := by
          change Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 _; simp
        let y : Γ(abelianHodgeSheaf R A, ⊤) := x
        have h1 : (r • y : Γ(abelianHodgeSheaf R A, ⊤)) =
            Scheme.Modules.baseRingToGlobalSections R (Spec (.of R)) r • y :=
          Scheme.Modules.base_smul_globalSections R (Spec (.of R)) (abelianHodgeSheaf R A) r y
        have h2 : Scheme.Modules.baseRingToGlobalSections R (Spec (.of R)) r =
            (Scheme.ΓSpecIso (.of R)).inv r := by
          rw [Scheme.Modules.baseRingToGlobalSections_apply, hid, Scheme.Hom.id_appTop,
            CommRingCat.id_apply]
        rw [RingHom.id_apply]
        erw [h1, h2] }
  let eA : (Scheme.Modules.pullback π).obj (tilde (R := .of R) N₀) ≅ X.relativeDifferentials R :=
    (Scheme.Modules.pullback π).mapIso (@asIso _ _ _ _ _ hIsoCounit) ≪≫
      (Scheme.Modules.pullback π).mapIso (eqToIso hE) ≪≫
      (nonempty_relativeDifferentials_iso_pullback_hodge R A).some.symm
  let eOmega : abelianHodgeOmega R A ≃ₗ[R]
      Γ(TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 1, ⊤) :=
    eMod.trans ((isoLinearEquivTop (Spec (.of R)) (eqToIso hE.symm)).trans
      ((isoLinearEquivTop (Spec (.of R)) (@asIso _ _ _ _ _ hIsoCounit).symm).trans
        ((pullbackSectionsTildeEquiv π N₀).trans ((isoLinearEquivTop X eA).trans
          (isoLinearEquivTop X (TauCeti.AlgebraicGeometry.differentialFormsOneIso R X).symm)))))
  obtain ⟨eForms⟩ := nonempty_forms_iso_homology_fil1_zero R A U hU hcover h0
    (nonempty_relativeDifferentials_iso_pullback_hodge R A)
  exact ⟨eOmega.trans eForms⟩
end Lib.HilbertModularForms.Geometry.Crystalline
