module

public import Lib.HilbertModularForms.Geometry.Crystalline.DeRhamRefinement
public import Lib.HilbertModularForms.Geometry.Crystalline.HodgeFiltrationSeq
import Lib.HilbertModularForms.Geometry.Crystalline.DeRhamCechIso
import Lib.HilbertModularForms.Geometry.Crystalline.DeRhamPullbackAux
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Functoriality and Hodge Compatibility of `deRhamPullbackHom`

Proves refinement-map independence (`deRhamPullback_refinement_indep`), identity and composition
functoriality of `deRhamPullbackHom`, and preservation of `hodgeFiltration1`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

private local instance (R : Type u) [CommRing R] :
    Limits.HasProducts.{u} (CochainComplex (ModuleCat.{u} R) ℕ) := {}

/-- Any two refinement maps `τ₁, τ₂ : Fin M → Fin N` with `W j ≤ U (τᵢ j)` induce the same
pullback map on `DeRhamCohomology`. -/
theorem deRhamPullback_refinement_indep (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    {N M : ℕ} (U : Fin N → Y.Opens) (W : Fin M → X.Opens) (τ₁ τ₂ : Fin M → Fin N)
    (hτ₁ : ∀ j, W j ≤ f ⁻¹ᵁ U (τ₁ j)) (hτ₂ : ∀ j, W j ≤ f ⁻¹ᵁ U (τ₂ j)) (k : ℕ) :
    deRhamPullback R f U W τ₁ hτ₁ k = deRhamPullback R f U W τ₂ hτ₂ k := by
  let V : Fin N → X.Opens := fun i ↦ f ⁻¹ᵁ U i
  have hfac (τ : Fin M → Fin N) (hτ : ∀ j, W j ≤ f ⁻¹ᵁ U (τ j)) :
      cechDeRhamBicomplexPullback R f U W τ hτ =
        cechDeRhamBicomplexPullback R f U V id (fun _ ↦ le_rfl) ≫
          cechDeRhamBicomplexPullback R (𝟙 X) V W τ (by simpa [V] using hτ) := by
    rw [← cechDeRhamBicomplexPullback_comp R (𝟙 X) f U V W id τ (fun _ ↦ le_rfl)
      (by simpa [V] using hτ) (by simpa using hτ)]
    have hc : ∀ {f₁ f₂ : X ⟶ Y} (hf : f₁ = f₂) [f₁.IsOver (Spec (.of R))] [f₂.IsOver (Spec (.of R))]
        (h₁' : ∀ j, W j ≤ f₁ ⁻¹ᵁ U (τ j)) (h₂' : ∀ j, W j ≤ f₂ ⁻¹ᵁ U (τ j)),
        cechDeRhamBicomplexPullback R f₁ U W τ h₁' = cechDeRhamBicomplexPullback R f₂ U W τ h₂' :=
      fun hf ↦ by subst hf; intros; rfl
    exact hc (Category.id_comp f).symm _ _
  let V' : ULift.{u} (Fin N) → X.Opens := fun i ↦ V i.down
  let W' : ULift.{u} (Fin M) → X.Opens := fun j ↦ W j.down
  let P := affineDeRhamPresheaf R X
  let φ₁ : FormalCoproduct.mk _ W' ⟶ FormalCoproduct.mk _ V' :=
    ⟨fun j ↦ ⟨τ₁ j.down⟩, fun j ↦ homOfLE (by simpa [V] using hτ₁ j.down)⟩
  let φ₂ : FormalCoproduct.mk _ W' ⟶ FormalCoproduct.mk _ V' :=
    ⟨fun j ↦ ⟨τ₂ j.down⟩, fun j ↦ homOfLE (by simpa [V] using hτ₂ j.down)⟩
  let L₁ := (cechDeRhamBicomplexIso R X V).hom ≫
    (TauCeti.CategoryTheory.fromStrictMonoCechComplex V').app P
  let R₁ := (TauCeti.CategoryTheory.toStrictMonoCechComplex W').app P ≫
    (cechDeRhamBicomplexIso R X W).inv
  have hid (τ : Fin M → Fin N) (hτ : ∀ j, W j ≤ (𝟙 X) ⁻¹ᵁ V (τ j)) :
      cechDeRhamBicomplexPullback R (𝟙 X) V W τ hτ =
        L₁ ≫ CategoryTheory.cechComplexMap P ⟨fun j ↦ ⟨τ j.down⟩, fun j ↦ homOfLE (hτ j.down)⟩ ≫ R₁ := by
    simpa only [L₁, R₁, Category.assoc] using
      (Iso.eq_comp_inv (cechDeRhamBicomplexIso R X W)).mpr (cechDeRhamBicomplexIso_pullback R X V W τ hτ)
  let H : Homotopy (cechDeRhamBicomplexPullback R f U W τ₁ hτ₁)
      (cechDeRhamBicomplexPullback R f U W τ₂ hτ₂) :=
    ((Homotopy.ofEq (hfac τ₁ hτ₁)).trans (Homotopy.compLeft
      ((Homotopy.ofEq (hid τ₁ _)).trans ((((CategoryTheory.cechComplexMapHomotopy
        P φ₁ φ₂).compRight R₁).compLeft L₁).trans (Homotopy.ofEq (hid τ₂ _).symm))) _)).trans
      (Homotopy.ofEq (hfac τ₂ hτ₂).symm)
  exact congrArg ConcreteCategory.hom ((totalHomotopy H).homologyMap_eq k)

/-- Identity functoriality of `deRhamPullbackHom`. -/
theorem deRhamPullbackHom_id (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [IsSeparated (X ↘ Spec (.of R))] {L : ℕ} (W : Fin L → X.Opens)
    (hW : ∀ s : Finset (Fin L), s.Nonempty → IsAffineOpen (s.inf W)) (hWcov : ⨆ l, W l = ⊤)
    (k : ℕ) :
    deRhamPullbackHom R (𝟙 X) W W hW hW hWcov hWcov k = LinearMap.id := by
  dsimp only [deRhamPullbackHom]
  let hw := exists_common_affine_refinement R (𝟙 X) W W hW hW hWcov hWcov
  let e := LinearEquiv.ofBijective
    (deRhamPullback R (𝟙 X) W hw.choose_spec.choose hw.choose_spec.choose_spec.choose_spec.choose
      (by simpa using hw.choose_spec.choose_spec.choose_spec.choose_spec.2.1) k)
    (bijective_deRhamPullback_refinement R X W hw.choose_spec.choose
      hw.choose_spec.choose_spec.choose_spec.choose
      hw.choose_spec.choose_spec.choose_spec.choose_spec.2.1 hW
      hw.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1 hWcov
      hw.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2 k)
  rw [deRhamPullback_refinement_indep R (𝟙 X) W hw.choose_spec.choose
    hw.choose_spec.choose_spec.choose hw.choose_spec.choose_spec.choose_spec.choose
    hw.choose_spec.choose_spec.choose_spec.choose_spec.1
    (by simpa using hw.choose_spec.choose_spec.choose_spec.choose_spec.2.1) k]
  ext x; exact e.symm_apply_apply x

private lemma deRhamPullbackHom_comp_refinement (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    [IsSeparated (X ↘ Spec (.of R))] [IsSeparated (Y ↘ Spec (.of R))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of R))] {N M L' : ℕ} (U : Fin N → Y.Opens)
    (V : Fin M → X.Opens) (W' : Fin L' → X.Opens) (τ₁ : Fin L' → Fin N) (τ₂ : Fin L' → Fin M)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset (Fin M), s.Nonempty → IsAffineOpen (s.inf V))
    (hW' : ∀ s : Finset (Fin L'), s.Nonempty → IsAffineOpen (s.inf W'))
    (hUcov : ⨆ i, U i = ⊤) (hVcov : ⨆ j, V j = ⊤) (hW'cov : ⨆ l, W' l = ⊤)
    (h₁ : ∀ l, W' l ≤ f ⁻¹ᵁ U (τ₁ l)) (h₂ : ∀ l, W' l ≤ V (τ₂ l)) (k : ℕ) :
    (deRhamPullback R (𝟙 X) V W' τ₂ (by simpa using h₂) k).comp
      (deRhamPullbackHom R f U V hU hV hUcov hVcov k) = deRhamPullback R f U W' τ₁ h₁ k := by
  dsimp only [deRhamPullbackHom]
  let hw := exists_common_affine_refinement R f U V hU hV hUcov hVcov
  let W₀ := hw.choose_spec.choose; let α₁ := hw.choose_spec.choose_spec.choose
  let α₂ := hw.choose_spec.choose_spec.choose_spec.choose
  let h := hw.choose_spec.choose_spec.choose_spec.choose_spec
  let rV := LinearEquiv.ofBijective (deRhamPullback R (𝟙 X) V W₀ α₂ (by simpa using h.2.1) k)
    (bijective_deRhamPullback_refinement R X V W₀ α₂ h.2.1 hV h.2.2.1 hVcov h.2.2.2 k)
  obtain ⟨L'', W'', δ₁, δ₀, hd1, hd0, hW''aff, hW''cov⟩ :=
    exists_common_affine_refinement R (𝟙 X) W' W₀ hW' h.2.2.1 hW'cov h.2.2.2
  have hinj : Function.Injective (deRhamPullback R (𝟙 X) W' W'' δ₁ hd1 k) :=
    (bijective_deRhamPullback_refinement R X W' W'' δ₁ (by simpa using hd1)
      hW' hW''aff hW'cov hW''cov k).injective
  ext x; apply hinj
  have hd1' : ∀ l, W'' l ≤ W' (δ₁ l) := by simpa using hd1
  have hd0' : ∀ l, W'' l ≤ W₀ (δ₀ l) := by simpa using hd0
  have hτ2 : ∀ l, W'' l ≤ (𝟙 X) ⁻¹ᵁ V ((τ₂ ∘ δ₁) l) := fun l ↦ by simpa using (hd1' l).trans (h₂ _)
  have hα2 : ∀ l, W'' l ≤ (𝟙 X) ⁻¹ᵁ V ((α₂ ∘ δ₀) l) := fun l ↦ by simpa using (hd0' l).trans (h.2.1 _)
  have h1 : (deRhamPullback R (𝟙 X) W' W'' δ₁ hd1 k).comp
      (deRhamPullback R (𝟙 X) V W' τ₂ (by simpa using h₂) k) =
      (deRhamPullback R (𝟙 X) W₀ W'' δ₀ (by simpa using hd0') k).comp rV.toLinearMap :=
    calc (deRhamPullback R (𝟙 X) W' W'' δ₁ hd1 k).comp
          (deRhamPullback R (𝟙 X) V W' τ₂ (by simpa using h₂) k)
      _ = deRhamPullback R (𝟙 X) V W'' (τ₂ ∘ δ₁) hτ2 k :=
          (deRhamPullback_id_comp R (𝟙 X) V W' W'' τ₂ δ₁ (by simpa using h₂) hd1' hτ2 k).symm
      _ = deRhamPullback R (𝟙 X) V W'' (α₂ ∘ δ₀) hα2 k :=
          deRhamPullback_refinement_indep R (𝟙 X) V W'' (τ₂ ∘ δ₁) (α₂ ∘ δ₀) hτ2 hα2 k
      _ = (deRhamPullback R (𝟙 X) W₀ W'' δ₀ (by simpa using hd0') k).comp rV.toLinearMap :=
          deRhamPullback_id_comp R (𝟙 X) V W₀ W'' α₂ δ₀ (by simpa using h.2.1) hd0' hα2 k
  have hL := LinearMap.congr_fun h1 (rV.symm (deRhamPullback R f U W₀ α₁ h.1 k x))
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hL ⊢
  rw [hL, rV.apply_symm_apply, ← LinearMap.comp_apply,
    ← deRhamPullback_id_comp R f U W₀ W'' α₁ δ₀ h.1 hd0' (fun l ↦ (hd0' l).trans (h.1 _)) k,
    ← LinearMap.comp_apply,
    ← deRhamPullback_id_comp R f U W' W'' τ₁ δ₁ h₁ hd1' (fun l ↦ (hd1' l).trans (h₁ _)) k]
  exact LinearMap.congr_fun (deRhamPullback_refinement_indep R f U W'' (α₁ ∘ δ₀) (τ₁ ∘ δ₁) _ _ k) x

/-- Composition functoriality `(f ≫ g)^* = f^* ∘ g^*` of `deRhamPullbackHom`. -/
theorem deRhamPullbackHom_comp (R : Type u) [CommRing R] {X Y Z : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [Z.Over (Spec (.of R))]
    [IsSeparated (X ↘ Spec (.of R))] [IsSeparated (Y ↘ Spec (.of R))]
    [IsSeparated (Z ↘ Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    (g : Y ⟶ Z) [g.IsOver (Spec (.of R))] {N M L : ℕ} (U : Fin N → Z.Opens)
    (V : Fin M → Y.Opens) (W : Fin L → X.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset (Fin M), s.Nonempty → IsAffineOpen (s.inf V))
    (hW : ∀ s : Finset (Fin L), s.Nonempty → IsAffineOpen (s.inf W))
    (hUcov : ⨆ i, U i = ⊤) (hVcov : ⨆ j, V j = ⊤) (hWcov : ⨆ l, W l = ⊤) (k : ℕ) :
    deRhamPullbackHom R (f ≫ g) U W hU hW hUcov hWcov k =
      (deRhamPullbackHom R f V W hV hW hVcov hWcov k).comp
        (deRhamPullbackHom R g U V hU hV hUcov hVcov k) := by
  obtain ⟨M', V', α₁, α₂, hg1, hg2, hV'aff, hV'cov⟩ :=
    exists_common_affine_refinement R g U V hU hV hUcov hVcov
  obtain ⟨L', W', δV', δW, h1, h2, hW'aff, hW'cov⟩ :=
    exists_common_affine_refinement R f V' W hV'aff hW hV'cov hWcov
  have hinj : Function.Injective (deRhamPullback R (𝟙 X) W W' δW (by simpa using h2) k) :=
    (bijective_deRhamPullback_refinement R X W W' δW h2 hW hW'aff hWcov hW'cov k).injective
  ext x; apply hinj
  have hLHS := LinearMap.congr_fun (deRhamPullbackHom_comp_refinement R (f ≫ g) U W W' (α₁ ∘ δV') δW
    hU hW hW'aff hUcov hWcov hW'cov
    (fun l ↦ (h1 l).trans ((TopologicalSpace.Opens.map f.base).monotone (hg1 _))) h2 k) x
  have hRHS := LinearMap.congr_fun (deRhamPullbackHom_comp_refinement R f V W W' (α₂ ∘ δV') δW
    hV hW hW'aff hVcov hWcov hW'cov
    (fun l ↦ (h1 l).trans ((TopologicalSpace.Opens.map f.base).monotone (hg2 _))) h2 k)
    (deRhamPullbackHom R g U V hU hV hUcov hVcov k x)
  have hg := LinearMap.congr_fun (deRhamPullbackHom_comp_refinement R g U V V' α₁ α₂ hU hV hV'aff
    hUcov hVcov hV'cov hg1 hg2 k) x
  dsimp only [LinearMap.comp_apply] at hLHS hRHS hg ⊢
  have hcid : deRhamPullback R f V W' (α₂ ∘ δV')
      (fun l ↦ (h1 l).trans ((TopologicalSpace.Opens.map f.base).monotone (hg2 _))) k =
      (deRhamPullback R f V' W' δV' h1 k).comp
        (deRhamPullback R (𝟙 Y) V V' α₂ (by simpa using hg2) k) := by
    have hc : ∀ {f₁ f₂ : X ⟶ Y} (hf : f₁ = f₂) [f₁.IsOver (Spec (.of R))] [f₂.IsOver (Spec (.of R))]
        (h₁' : ∀ j, W' j ≤ f₁ ⁻¹ᵁ V (α₂ (δV' j))) (h₂' : ∀ j, W' j ≤ f₂ ⁻¹ᵁ V (α₂ (δV' j))),
        deRhamPullback R f₁ V W' (α₂ ∘ δV') h₁' k = deRhamPullback R f₂ V W' (α₂ ∘ δV') h₂' k :=
      fun hf ↦ by subst hf; intros; rfl
    have hcomp_id : ∀ l, W' l ≤ (f ≫ 𝟙 Y) ⁻¹ᵁ V (α₂ (δV' l)) := fun l ↦
      by simpa using (h1 l).trans ((TopologicalSpace.Opens.map f.base).monotone (hg2 _))
    exact (hc (Category.comp_id f).symm _ hcomp_id).trans
      (deRhamPullback_comp R f (𝟙 Y) V V' W' α₂ δV' (by simpa using hg2) h1 hcomp_id k)
  rw [hLHS, hRHS, hcid, LinearMap.comp_apply, hg, ← LinearMap.comp_apply,
    ← deRhamPullback_comp R f g U V' W' α₁ δV' hg1 h1
      (fun l ↦ (h1 l).trans ((TopologicalSpace.Opens.map f.base).monotone (hg1 _))) k]

private def row0PresheafIso (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))] :
    affineDeRhamPresheaf R X ⋙ HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) 0 ≅
      (AlgebraicGeometry.Scheme.Modules.sectionsBasePresheafFunctor R).obj
        (SheafOfModules.unit X.ringCatSheaf) :=
  NatIso.ofComponents (fun V ↦
    letI := sectionsAlgebraOver R X V.unop
    letI := AlgebraicGeometry.Scheme.Modules.sectionsBaseModule R (SheafOfModules.unit X.ringCatSheaf) V.unop
    let e := exteriorPower.zeroEquiv Γ(X, V.unop) Ω[Γ(X, V.unop)⁄R]
    LinearEquiv.toModuleIso
      { toFun := fun ω ↦ e ω, invFun := fun b ↦ e.symm b,
        left_inv := e.left_inv, right_inv := e.right_inv, map_add' := map_add e,
        map_smul' := fun r ω ↦ by
          change e (r • ω) = ((X.baseRingToStructurePresheaf R).app V).hom r * e ω
          rw [← algebraMap_smul Γ(X, V.unop) r ω, map_smul, smul_eq_mul]; rfl }) fun {U V} f ↦ by
    let _ := sectionsAlgebraOver R X U.unop; let _ := sectionsAlgebraOver R X V.unop
    ext ω; erw [ModuleCat.hom_comp, ModuleCat.hom_comp]; simp only [LinearMap.coe_comp, Function.comp_apply]
    erw [AlgebraicGeometry.Scheme.Modules.sectionsBasePresheafFunctor_obj_map_hom_apply,
      TauCeti.DeRham.complexMap_f_apply]
    exact TauCeti.DeRham.zeroEquiv_pullback (sectionsResAlgHom R X f.unop.le) ω

private lemma isIso_cechComplexMap_of_iso {C A : Type*} [Category* C] [Category* A]
    [HasFiniteProducts C] [Preadditive A] [HasZeroObject A] [HasProducts.{u} A]
    [CategoryWithHomology A] {ι κ : Type u} {U : ι → C} {V : κ → C}
    {P Q : Cᵒᵖ ⥤ A} (e : P ≅ Q) (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    [IsIso (HomologicalComplex.homologyMap (CategoryTheory.cechComplexMap Q φ) 1)] :
    IsIso (HomologicalComplex.homologyMap (CategoryTheory.cechComplexMap P φ) 1) := by
  have h := congrArg (HomologicalComplex.homologyMap · 1)
    (CategoryTheory.cechComplexMap_naturality (P := P) e.hom φ)
  simp only [HomologicalComplex.homologyMap_comp] at h
  have : IsIso (HomologicalComplex.homologyMap ((CategoryTheory.cechComplexFunctor V).map e.hom) 1) :=
    inferInstanceAs (IsIso (HomologicalComplex.homologyMapIso ((CategoryTheory.cechComplexFunctor V).mapIso e) 1).hom)
  have : IsIso (HomologicalComplex.homologyMap ((CategoryTheory.cechComplexFunctor U).map e.hom) 1) :=
    inferInstanceAs (IsIso (HomologicalComplex.homologyMapIso ((CategoryTheory.cechComplexFunctor U).mapIso e) 1).hom)
  have : IsIso (HomologicalComplex.homologyMap (CategoryTheory.cechComplexMap P φ) 1 ≫
      HomologicalComplex.homologyMap ((CategoryTheory.cechComplexFunctor U).map e.hom) 1) := by
    rw [← h]; infer_instance
  exact IsIso.of_isIso_comp_right _ (HomologicalComplex.homologyMap ((CategoryTheory.cechComplexFunctor U).map e.hom) 1)

private lemma isIso_rowZero_pullback_id (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] {M L : ℕ} (W : Fin M → X.Opens) (W' : Fin L → X.Opens)
    (τ : Fin L → Fin M) (hτ : ∀ l, W' l ≤ (𝟙 X) ⁻¹ᵁ W (τ l))
    (hW : ∀ s : Finset (Fin M), s.Nonempty → IsAffineOpen (s.inf W))
    (hW' : ∀ s : Finset (Fin L), s.Nonempty → IsAffineOpen (s.inf W'))
    (hWcov : ⨆ j, W j = ⊤) (hW'cov : ⨆ l, W' l = ⊤) :
    IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) 1).map
      (((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) 0).mapHomologicalComplex
        (ComplexShape.up ℕ)).map (cechDeRhamBicomplexPullback R (𝟙 X) W W' τ hτ))) := by
  let eval0 := HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) 0
  let E₀ := eval0.mapHomologicalComplex (ComplexShape.up ℕ)
  let H₁ := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) 1
  let W₀ : ULift.{u} (Fin M) → X.Opens := fun j ↦ W j.down
  let W₀' : ULift.{u} (Fin L) → X.Opens := fun l ↦ W' l.down
  let P := affineDeRhamPresheaf R X; let M₀ : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let P₀ := (AlgebraicGeometry.Scheme.Modules.sectionsBasePresheafFunctor R).obj M₀
  let φ : FormalCoproduct.mk _ W₀' ⟶ FormalCoproduct.mk _ W₀ :=
    ⟨fun l ↦ ⟨τ l.down⟩, fun l ↦ homOfLE (hτ l.down)⟩
  let G := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  have hW₀ : ∀ s : Finset (ULift.{u} (Fin M)), s.Nonempty → IsAffineOpen (s.inf W₀) := fun s hs ↦ by
    simpa [W₀, Finset.inf_image, Function.comp_def] using hW (s.image ULift.down) (hs.image _)
  have hW₀' : ∀ s : Finset (ULift.{u} (Fin L)), s.Nonempty → IsAffineOpen (s.inf W₀') := fun s hs ↦ by
    simpa [W₀', Finset.inf_image, Function.comp_def] using hW' (s.image ULift.down) (hs.image _)
  have hleray := TauCeti.Topology.homologyMap_cechComplexMap_comp_homologyCechComplexIsoH_hom
    W₀' (le_antisymm le_top (hW'cov ▸ iSup_le fun l ↦ le_iSup W₀' ⟨l⟩))
    W₀ (le_antisymm le_top (hWcov ▸ iSup_le fun j ↦ le_iSup W₀ ⟨j⟩))
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj M₀)
    (fun s hs k ↦ AlgebraicGeometry.Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M₀ (hW₀' s hs) k)
    (fun s hs k ↦ AlgebraicGeometry.Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M₀ (hW₀ s hs) k) φ 1
  have hiso_ab : IsIso (HomologicalComplex.homologyMap (CategoryTheory.cechComplexMap M₀.presheaf φ) 1) := by
    change IsIso (HomologicalComplex.homologyMap (CategoryTheory.cechComplexMap
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj M₀).obj φ) 1)
    rw [← Iso.eq_comp_inv] at hleray; rw [hleray]; infer_instance
  have hiso_PG : IsIso (HomologicalComplex.homologyMap (CategoryTheory.cechComplexMap (P₀ ⋙ G) φ) 1) :=
    isIso_cechComplexMap_of_iso (AlgebraicGeometry.Scheme.Modules.sectionsBasePresheafCompForget₂Iso R M₀) φ
  have hG : IsIso (G.map (HomologicalComplex.homologyMap (CategoryTheory.cechComplexMap P₀ φ) 1)) := by
    have hc1 := CategoryTheory.cechComplexFunctorMapHomologyIso_hom_comp_homologyMap_cechComplexMap W₀' G P₀ φ 1
    rw [← Iso.eq_comp_inv] at hc1; rw [hc1]; infer_instance
  have hiso_P₀ : IsIso (HomologicalComplex.homologyMap (CategoryTheory.cechComplexMap P₀ φ) 1) :=
    isIso_of_reflects_iso _ G
  have hiso_P0 : IsIso (HomologicalComplex.homologyMap (CategoryTheory.cechComplexMap (P ⋙ eval0) φ) 1) :=
    isIso_cechComplexMap_of_iso (row0PresheafIso R X) φ
  have hcomm :
      (E₀.map ((TauCeti.CategoryTheory.fromStrictMonoCechComplex W₀).app P) ≫
        E₀.map (CategoryTheory.cechComplexMap P φ) ≫
        E₀.map ((TauCeti.CategoryTheory.toStrictMonoCechComplex W₀').app P)) ≫
        (evalStrictMonoIso W₀' P 0).hom =
      (evalStrictMonoIso W₀ P 0).hom ≫
        (TauCeti.CategoryTheory.fromStrictMonoCechComplex W₀).app (P ⋙ eval0) ≫
        CategoryTheory.cechComplexMap (P ⋙ eval0) φ ≫
        (TauCeti.CategoryTheory.toStrictMonoCechComplex W₀').app (P ⋙ eval0) := by
    calc _ = E₀.map ((TauCeti.CategoryTheory.fromStrictMonoCechComplex W₀).app P) ≫
            (E₀.map (CategoryTheory.cechComplexMap P φ) ≫
              (CategoryTheory.cechComplexFunctorMapIso W₀' eval0).hom.app P) ≫
            (TauCeti.CategoryTheory.toStrictMonoCechComplex W₀').app (P ⋙ eval0) := by
          rw [Category.assoc, Category.assoc, ← evalStrictMonoIso_to W₀' P 0]
          simp only [Category.assoc]; rfl
      _ = E₀.map ((TauCeti.CategoryTheory.fromStrictMonoCechComplex W₀).app P) ≫
            (CategoryTheory.cechComplexFunctorMapIso W₀ eval0).hom.app P ≫
            CategoryTheory.cechComplexMap (P ⋙ eval0) φ ≫
            (TauCeti.CategoryTheory.toStrictMonoCechComplex W₀').app (P ⋙ eval0) := by
          dsimp only [E₀]
          rw [CategoryTheory.cechComplexFunctorMapIso_hom_app_comp_cechComplexMap W₀' eval0 P φ]
          simp only [Category.assoc]
      _ = _ := by
          rw [← Category.assoc (E₀.map _), evalStrictMonoIso_from W₀ P 0]
          simp only [Category.assoc]; rfl
  have hrhs : IsIso (H₁.map (E₀.map ((TauCeti.CategoryTheory.fromStrictMonoCechComplex W₀).app P) ≫
      E₀.map (CategoryTheory.cechComplexMap P φ) ≫
      E₀.map ((TauCeti.CategoryTheory.toStrictMonoCechComplex W₀').app P))) := by
    have hcomm1 := congrArg H₁.map hcomm
    simp only [H₁.map_comp] at hcomm1
    have hcomp_iso : IsIso ((H₁.map (E₀.map ((TauCeti.CategoryTheory.fromStrictMonoCechComplex W₀).app P)) ≫
        H₁.map (E₀.map (CategoryTheory.cechComplexMap P φ)) ≫
        H₁.map (E₀.map ((TauCeti.CategoryTheory.toStrictMonoCechComplex W₀').app P))) ≫
        H₁.map (evalStrictMonoIso W₀' P 0).hom) := by
      rw [hcomm1]
      have : IsIso (H₁.map (CategoryTheory.cechComplexMap (P ⋙ eval0) φ)) := hiso_P0
      have : IsIso (H₁.map ((TauCeti.CategoryTheory.fromStrictMonoCechComplex W₀).app (P ⋙ eval0))) :=
        inferInstanceAs (IsIso (HomologicalComplex.homologyMap _ 1))
      have : IsIso (H₁.map ((TauCeti.CategoryTheory.toStrictMonoCechComplex W₀').app (P ⋙ eval0))) :=
        inferInstanceAs (IsIso (HomologicalComplex.homologyMap _ 1))
      infer_instance
    rw [H₁.map_comp, H₁.map_comp]
    exact IsIso.of_isIso_comp_right _ (H₁.map (evalStrictMonoIso W₀' P 0).hom)
  have hpb := congrArg (H₁.map ∘ E₀.map) (cechDeRhamBicomplexIso_pullback R X W W' τ hτ)
  simp only [Function.comp_apply, E₀.map_comp, H₁.map_comp] at hpb
  have : IsIso (H₁.map (E₀.map (cechDeRhamBicomplexPullback R (𝟙 X) W W' τ hτ)) ≫
      H₁.map (E₀.map (cechDeRhamBicomplexIso R X W').hom)) := by
    rw [hpb, ← H₁.map_comp, ← H₁.map_comp]; infer_instance
  exact IsIso.of_isIso_comp_right (H₁.map (E₀.map (cechDeRhamBicomplexPullback R (𝟙 X) W W' τ hτ)))
    (H₁.map (E₀.map (cechDeRhamBicomplexIso R X W').hom))

/-- `deRhamPullbackHom` preserves the degree-1 Hodge filtration `hodgeFiltration1`. -/
theorem deRhamPullbackHom_hodge (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    [IsSeparated (X ↘ Spec (.of R))] [IsSeparated (Y ↘ Spec (.of R))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of R))] {M L : ℕ} (V : Fin M → Y.Opens) (W : Fin L → X.Opens)
    (hV : ∀ s : Finset (Fin M), s.Nonempty → IsAffineOpen (s.inf V))
    (hW : ∀ s : Finset (Fin L), s.Nonempty → IsAffineOpen (s.inf W))
    (hVcov : ⨆ j, V j = ⊤) (hWcov : ⨆ l, W l = ⊤) :
    Submodule.map (deRhamPullbackHom R f V W hV hW hVcov hWcov 1) (hodgeFiltration1 R Y V) ≤
      hodgeFiltration1 R X W := by
  dsimp only [deRhamPullbackHom]
  let hw := exists_common_affine_refinement R f V W hV hW hVcov hWcov
  let W' := hw.choose_spec.choose; let τ₁ := hw.choose_spec.choose_spec.choose
  let τ₂ := hw.choose_spec.choose_spec.choose_spec.choose
  let h := hw.choose_spec.choose_spec.choose_spec.choose_spec
  rintro _ ⟨x, ⟨y, rfl⟩, rfl⟩
  let φ := cechDeRhamBicomplexPullback R f V W' τ₁ h.1
  let ψ := cechDeRhamBicomplexPullback R (𝟙 X) W W' τ₂ (by simpa using h.2.1)
  let z : DeRhamCohomology R X W' 1 := deRhamPullback R f V W' τ₁ h.1 1
    (((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) 1).map
      (hodgeFiltrationShortComplex R Y V).f).hom y)
  have h1 : z ∈ hodgeFiltration1 R X W' := by
    have hnat := congrArg (HomologicalComplex.homologyMap · 1) (HomologicalComplex₂.rowsSuccUpι_naturality φ)
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hnat
    exact ⟨_, ConcreteCategory.congr_hom hnat y⟩
  let rV := LinearEquiv.ofBijective (deRhamPullback R (𝟙 X) W W' τ₂ (by simpa using h.2.1) 1)
    (bijective_deRhamPullback_refinement R X W W' τ₂ h.2.1 hW h.2.2.1 hWcov h.2.2.2 1)
  have h1' : ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) 1).map
      (hodgeFiltrationShortComplex R X W').g).hom z = 0 :=
    LinearMap.mem_ker.mp (hodgeFiltration1_eq_ker_edge R X W' ▸ h1)
  rw [hodgeFiltration1_eq_ker_edge R X W]
  change ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) 1).map
      (hodgeFiltrationShortComplex R X W).g).hom (rV.symm z) = 0
  have hnat2 := congrArg (HomologicalComplex.homologyMap · 1) (HomologicalComplex₂.rowZeroUpπ_naturality ψ)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hnat2
  have hnat2' := ConcreteCategory.congr_hom hnat2 (rV.symm z)
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat2'
  have happly : (HomologicalComplex.homologyMap (HomologicalComplex₂.total.map ψ (ComplexShape.up ℕ)) 1).hom
      (rV.symm z) = z := rV.apply_symm_apply z
  have hcomm :
      ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) 1).map
        (hodgeFiltrationShortComplex R X W').g).hom z =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) 1).map
        (((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) 0).mapHomologicalComplex
          (ComplexShape.up ℕ)).map ψ)).hom
        (((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) 1).map
          (hodgeFiltrationShortComplex R X W).g).hom (rV.symm z)) := by
    conv_lhs => rw [← happly]
    exact hnat2'
  rw [h1'] at hcomm
  have := isIso_rowZero_pullback_id R X W W' τ₂ (by simpa using h.2.1) hW h.2.2.1 hWcov h.2.2.2
  exact ((asIso ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) 1).map
    (((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) 0).mapHomologicalComplex
      (ComplexShape.up ℕ)).map ψ))).toLinearEquiv).injective
    (hcomm.symm.trans (map_zero _).symm)

/-- Combined identity, composition, and Hodge-filtration compatibility of `deRhamPullbackHom`. -/
theorem deRhamPullbackHom_id_comp_hodge (R : Type u) [CommRing R] {X Y Z : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [Z.Over (Spec (.of R))]
    [IsSeparated (X ↘ Spec (.of R))] [IsSeparated (Y ↘ Spec (.of R))]
    [IsSeparated (Z ↘ Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    (g : Y ⟶ Z) [g.IsOver (Spec (.of R))] {N M L : ℕ} (U : Fin N → Z.Opens)
    (V : Fin M → Y.Opens) (W : Fin L → X.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hV : ∀ s : Finset (Fin M), s.Nonempty → IsAffineOpen (s.inf V))
    (hW : ∀ s : Finset (Fin L), s.Nonempty → IsAffineOpen (s.inf W))
    (hUcov : ⨆ i, U i = ⊤) (hVcov : ⨆ j, V j = ⊤) (hWcov : ⨆ l, W l = ⊤) :
    (∀ k, deRhamPullbackHom R (𝟙 X) W W hW hW hWcov hWcov k = LinearMap.id) ∧
    (∀ k, deRhamPullbackHom R (f ≫ g) U W hU hW hUcov hWcov k =
      (deRhamPullbackHom R f V W hV hW hVcov hWcov k).comp
        (deRhamPullbackHom R g U V hU hV hUcov hVcov k)) ∧
    Submodule.map (deRhamPullbackHom R f V W hV hW hVcov hWcov 1) (hodgeFiltration1 R Y V) ≤
      hodgeFiltration1 R X W :=
  ⟨deRhamPullbackHom_id R W hW hWcov, deRhamPullbackHom_comp R f g U V W hU hV hW hUcov hVcov hWcov,
    deRhamPullbackHom_hodge R f V W hV hW hVcov hWcov⟩

end Lib.HilbertModularForms.Geometry.Crystalline
