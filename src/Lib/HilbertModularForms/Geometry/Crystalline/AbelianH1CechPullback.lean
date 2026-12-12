module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1CechPullbackChain
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Tactic.Lemma

/-!
# Pullback on Čech Cohomology of the Structure Sheaf

Defines `cechPullbackHom R f n : Hⁿ(Y, 𝒪_Y) →ₗ[R] Hⁿ(X, 𝒪_X)` for morphisms `f : X ⟶ Y` of
separated quasi-compact schemes over `Spec (.of R)` via any affine refinement of `f⁻¹(U)`, proves
independence of cover/refinement, functoriality, compatibility with cup product and `1`, and
vanishing in positive degree when factoring through `Spec (.of R)`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open TauCeti TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules

universe u

namespace Lib.HilbertModularForms.Geometry.Crystalline

variable (R : Type u) [CommRing R]

/-- Any affine cover `U` of `Y` admits an affine refinement `W` of `f⁻¹(U)` on `X`. -/
theorem exists_affine_preimage_refinement {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
    [CompactSpace X] [IsSeparated (X ↘ Spec (.of R))] (f : X ⟶ Y) {ι : Type u}
    (U : ι → Y.Opens) (hUcov : ⨆ i, U i = ⊤) :
    ∃ (γ : Type u) (W : γ → X.Opens) (τ : γ → ι),
      (∀ k, W k ≤ f ⁻¹ᵁ U (τ k)) ∧
      (∀ s : Finset γ, s.Nonempty → IsAffineOpen (s.inf W)) ∧ (⨆ k, W k = ⊤) := by
  classical
  let V := canonCover X
  have hVaff (j : canonCoverIdx X) : IsAffineOpen (V j) := isAffineOpen_opensRange _
  have hpt : ∀ x : X, ∃ (i : ι) (j : canonCoverIdx X) (a : Γ(X, V j)),
      X.basicOpen a ≤ f ⁻¹ᵁ U i ⊓ V j ∧ x ∈ X.basicOpen a := by
    intro x
    obtain ⟨j, hxj⟩ := Opens.mem_iSup.mp ((canonCover_iSup X).symm ▸ trivial : x ∈ ⨆ j, V j)
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (hUcov.symm ▸ trivial : f x ∈ ⨆ i, U i)
    obtain ⟨a, ha, hxa⟩ :=
      (hVaff j).exists_basicOpen_le (V := f ⁻¹ᵁ U i ⊓ V j) ⟨x, ⟨hxi, hxj⟩⟩ hxj
    exact ⟨i, j, a, ha, hxa⟩
  choose i j a ha hxa using hpt
  obtain ⟨s, hs⟩ := (CompactSpace.isCompact_univ (X := X)).elim_finite_subcover
    (fun x : X ↦ (X.basicOpen (a x) : Set X)) (fun x ↦ (X.basicOpen (a x)).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxa x⟩)
  refine ⟨{ x : X // x ∈ s }, fun k ↦ X.basicOpen (a k.1), fun k ↦ i k.1,
    fun k ↦ (ha k.1).trans inf_le_left,
    affine_intersections_of_affine R X _ fun k ↦ (hVaff (j k.1)).basicOpen _,
    le_antisymm le_top fun x _ ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxy⟩

section TwoSchemes

variable {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  [CompactSpace X] [CompactSpace Y] [IsSeparated (X ↘ Spec (.of R))] [IsSeparated (Y ↘ Spec (.of R))]

omit [CompactSpace X] [CompactSpace Y] [IsSeparated (X ↘ Spec (.of R))]
  [IsSeparated (Y ↘ Spec (.of R))] in
/-- Pullback computed via an explicit cover `U` of `Y` and affine refinement `W` of `f⁻¹(U)`. -/
@[expose] def cechPullbackAlong (f : X ⟶ Y) [f.IsOver (Spec (.of R))] {ι γ : Type u}
    (U : ι → Y.Opens) (W : γ → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hW : ∀ s : Finset γ, s.Nonempty → IsAffineOpen (s.inf W))
    (hUcov : ⨆ i, U i = ⊤) (hWcov : ⨆ k, W k = ⊤)
    (φ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ (fun i ↦ f ⁻¹ᵁ U i)) (n : ℕ) :
    letI : Module R (Cohomology (SheafOfModules.unit Y.ringCatSheaf) n) := cohomologyBaseModule R Y _ n
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) := cohomologyBaseModule R X _ n
    Cohomology (SheafOfModules.unit Y.ringCatSheaf) n →ₗ[R]
      Cohomology (SheafOfModules.unit X.ringCatSheaf) n :=
  letI : Module R (Cohomology (SheafOfModules.unit Y.ringCatSheaf) n) := cohomologyBaseModule R Y _ n
  letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) := cohomologyBaseModule R X _ n
  let eU := cechCohomologyLinearEquiv R Y U hU hUcov n
  let eW := cechCohomologyLinearEquiv R X W hW hWcov n
  let hMap := (HomologicalComplex.homologyMap (cechComplexMap
    (structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) φ) n).hom
  let hPull := (HomologicalComplex.homologyMap (cechPullbackChain R f U) n).hom
  eW.toLinearMap.comp (hMap.comp (hPull.comp eU.symm.toLinearMap))

omit [CompactSpace X] [CompactSpace Y] [IsSeparated (X ↘ Spec (.of R))]
  [IsSeparated (Y ↘ Spec (.of R))] in
private lemma cechPullbackAlong_refines_target (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    {ι γ₁ γ₂ : Type u} {U : ι → Y.Opens} {W₁ : γ₁ → X.Opens} {W₂ : γ₂ → X.Opens}
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hW₁ : ∀ s : Finset γ₁, s.Nonempty → IsAffineOpen (s.inf W₁))
    (hW₂ : ∀ s : Finset γ₂, s.Nonempty → IsAffineOpen (s.inf W₂))
    (hUcov : ⨆ i, U i = ⊤) (hW₁cov : ⨆ k, W₁ k = ⊤) (hW₂cov : ⨆ k, W₂ k = ⊤)
    (φ : FormalCoproduct.mk _ W₁ ⟶ FormalCoproduct.mk _ (fun i ↦ f ⁻¹ᵁ U i))
    (ρ : FormalCoproduct.mk _ W₂ ⟶ FormalCoproduct.mk _ W₁) (n : ℕ) :
    cechPullbackAlong R f U W₂ hU hW₂ hUcov hW₂cov (ρ ≫ φ) n =
      cechPullbackAlong R f U W₁ hU hW₁ hUcov hW₁cov φ n := by
  let : Module R (Cohomology (SheafOfModules.unit Y.ringCatSheaf) n) := cohomologyBaseModule R Y _ n
  let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) := cohomologyBaseModule R X _ n
  ext u
  dsimp only [cechPullbackAlong, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [TauCeti.CategoryTheory.cechComplexMap_comp, HomologicalComplex.homologyMap_comp]
  exact cechCohomologyLinearEquiv_refinement R X W₁ W₂ hW₁ hW₂ hW₁cov hW₂cov ρ n _

omit [CompactSpace X] [CompactSpace Y] [IsSeparated (X ↘ Spec (.of R))]
  [IsSeparated (Y ↘ Spec (.of R))] in
private lemma cechPullbackAlong_refines_source (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    {ι₁ ι₂ γ : Type u} {U₁ : ι₁ → Y.Opens} {U₂ : ι₂ → Y.Opens} {W : γ → X.Opens}
    (hU₁ : ∀ s : Finset ι₁, s.Nonempty → IsAffineOpen (s.inf U₁))
    (hU₂ : ∀ s : Finset ι₂, s.Nonempty → IsAffineOpen (s.inf U₂))
    (hW : ∀ s : Finset γ, s.Nonempty → IsAffineOpen (s.inf W))
    (hU₁cov : ⨆ i, U₁ i = ⊤) (hU₂cov : ⨆ i, U₂ i = ⊤) (hWcov : ⨆ k, W k = ⊤)
    (ψ : FormalCoproduct.mk _ U₂ ⟶ FormalCoproduct.mk _ U₁)
    (φ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ (fun i ↦ f ⁻¹ᵁ U₂ i)) (n : ℕ) :
    cechPullbackAlong R f U₂ W hU₂ hW hU₂cov hWcov φ n =
      cechPullbackAlong R f U₁ W hU₁ hW hU₁cov hWcov
        (φ ≫ ⟨ψ.f, fun i ↦ (Opens.map f.base).map (ψ.φ i)⟩) n := by
  let : Module R (Cohomology (SheafOfModules.unit Y.ringCatSheaf) n) := cohomologyBaseModule R Y _ n
  let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) := cohomologyBaseModule R X _ n
  ext u
  dsimp only [cechPullbackAlong, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hsymm : (cechCohomologyLinearEquiv R Y U₂ hU₂ hU₂cov n).symm u =
      (HomologicalComplex.homologyMap (cechComplexMap
        (structureAlgPresheaf R Y ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) ψ) n).hom
        ((cechCohomologyLinearEquiv R Y U₁ hU₁ hU₁cov n).symm u) := by
    apply (cechCohomologyLinearEquiv R Y U₂ hU₂ hU₂cov n).injective
    rw [LinearEquiv.apply_symm_apply,
      cechCohomologyLinearEquiv_refinement R Y U₁ U₂ hU₁ hU₂ hU₁cov hU₂cov ψ n,
      LinearEquiv.apply_symm_apply]
  have hcm := congrArg (fun m ↦ HomologicalComplex.homologyMap m n)
    (f.base.cechComplexMap_comp_cechComplexPullback U₂ ψ (structureAlgComapMod R f))
  have hcmH := congrArg (fun g ↦ g.hom ((cechCohomologyLinearEquiv R Y U₁ hU₁ hU₁cov n).symm u)) hcm
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at hcmH
  rw [hsymm, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.homologyMap_comp,
    TauCeti.CategoryTheory.cechComplexMap_comp, HomologicalComplex.homologyMap_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  change (cechCohomologyLinearEquiv R X W hW hWcov n)
    ((HomologicalComplex.homologyMap (cechComplexMap
      (structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) φ) n).hom _) = _
  rw [hcmH, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    (TauCeti.CategoryTheory.cechComplexMapHomotopy
      (structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))
      (f.base.comapRefinement ψ) ⟨ψ.f, fun i ↦ (Opens.map f.base).map (ψ.φ i)⟩).homologyMap_eq n]

omit [CompactSpace X] [CompactSpace Y] in
/-- `cechPullbackAlong` is independent of cover `U`, refinement `W`, and refinement map `φ`. -/
theorem cechPullbackAlong_indep (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    {ι₁ ι₂ γ₁ γ₂ : Type u} (U₁ : ι₁ → Y.Opens) (U₂ : ι₂ → Y.Opens)
    (W₁ : γ₁ → X.Opens) (W₂ : γ₂ → X.Opens)
    (hU₁ : ∀ s : Finset ι₁, s.Nonempty → IsAffineOpen (s.inf U₁))
    (hU₂ : ∀ s : Finset ι₂, s.Nonempty → IsAffineOpen (s.inf U₂))
    (hW₁ : ∀ s : Finset γ₁, s.Nonempty → IsAffineOpen (s.inf W₁))
    (hW₂ : ∀ s : Finset γ₂, s.Nonempty → IsAffineOpen (s.inf W₂))
    (hU₁cov : ⨆ i, U₁ i = ⊤) (hU₂cov : ⨆ i, U₂ i = ⊤)
    (hW₁cov : ⨆ k, W₁ k = ⊤) (hW₂cov : ⨆ k, W₂ k = ⊤)
    (φ₁ : FormalCoproduct.mk _ W₁ ⟶ FormalCoproduct.mk _ (fun i ↦ f ⁻¹ᵁ U₁ i))
    (φ₂ : FormalCoproduct.mk _ W₂ ⟶ FormalCoproduct.mk _ (fun i ↦ f ⁻¹ᵁ U₂ i)) (n : ℕ) :
    cechPullbackAlong R f U₁ W₁ hU₁ hW₁ hU₁cov hW₁cov φ₁ n =
      cechPullbackAlong R f U₂ W₂ hU₂ hW₂ hU₂cov hW₂cov φ₂ n := by
  let U : ι₁ × ι₂ → Y.Opens := fun p ↦ U₁ p.1 ⊓ U₂ p.2
  let W : γ₁ × γ₂ → X.Opens := fun p ↦ W₁ p.1 ⊓ W₂ p.2
  have hU := inf_affine_cover R Y U₁ U₂ hU₁ hU₂; have hW := inf_affine_cover R X W₁ W₂ hW₁ hW₂
  have hUcov := iSup_inf_cover Y U₁ U₂ hU₁cov hU₂cov; have hWcov := iSup_inf_cover X W₁ W₂ hW₁cov hW₂cov
  let ψ₁ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ U₁ := ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩
  let ψ₂ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ U₂ := ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩
  let ρ₁ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ W₁ := ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩
  let ρ₂ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ W₂ := ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩
  let φ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ (fun p ↦ f ⁻¹ᵁ U p) :=
    ⟨fun p ↦ (φ₁.f p.1, φ₂.f p.2), fun p ↦
      homOfLE (le_inf (inf_le_left.trans (φ₁.φ p.1).le) (inf_le_right.trans (φ₂.φ p.2).le))⟩
  have step : ∀ {ι₀ γ₀ : Type u} (U₀ : ι₀ → Y.Opens) (W₀ : γ₀ → X.Opens)
      (hU₀ : ∀ s : Finset ι₀, s.Nonempty → IsAffineOpen (s.inf U₀))
      (hW₀ : ∀ s : Finset γ₀, s.Nonempty → IsAffineOpen (s.inf W₀))
      (hU₀cov : ⨆ i, U₀ i = ⊤) (hW₀cov : ⨆ k, W₀ k = ⊤)
      (φ₀ : FormalCoproduct.mk _ W₀ ⟶ FormalCoproduct.mk _ (fun i ↦ f ⁻¹ᵁ U₀ i))
      (ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ U₀)
      (ρ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ W₀),
      cechPullbackAlong R f U₀ W₀ hU₀ hW₀ hU₀cov hW₀cov φ₀ n =
        cechPullbackAlong R f U W hU hW hUcov hWcov φ n := by
    intro _ _ U₀ W₀ hU₀ hW₀ hU₀cov hW₀cov φ₀ ψ ρ
    rw [← cechPullbackAlong_refines_target R f hU₀ hW₀ hW hU₀cov hW₀cov hWcov φ₀ ρ n,
      cechPullbackAlong_refines_source R f hU₀ hU hW hU₀cov hUcov hWcov ψ φ n]
    let : Module R (Cohomology (SheafOfModules.unit Y.ringCatSheaf) n) := cohomologyBaseModule R Y _ n
    let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) := cohomologyBaseModule R X _ n
    ext u
    dsimp only [cechPullbackAlong, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [(TauCeti.CategoryTheory.cechComplexMapHomotopy _ (ρ ≫ φ₀)
      (φ ≫ ⟨ψ.f, fun i ↦ (Opens.map f.base).map (ψ.φ i)⟩)).homologyMap_eq n]
  exact (step U₁ W₁ hU₁ hW₁ hU₁cov hW₁cov φ₁ ψ₁ ρ₁).trans
    (step U₂ W₂ hU₂ hW₂ hU₂cov hW₂cov φ₂ ψ₂ ρ₂).symm

/-- Canonical `R`-linear pullback `Hⁿ(Y, 𝒪_Y) →ₗ[R] Hⁿ(X, 𝒪_X)` along `f : X ⟶ Y` over `Spec R`. -/
@[expose] def cechPullbackHom (f : X ⟶ Y) [f.IsOver (Spec (.of R))] (n : ℕ) :
    letI : Module R (Cohomology (SheafOfModules.unit Y.ringCatSheaf) n) := cohomologyBaseModule R Y _ n
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) := cohomologyBaseModule R X _ n
    Cohomology (SheafOfModules.unit Y.ringCatSheaf) n →ₗ[R]
      Cohomology (SheafOfModules.unit X.ringCatSheaf) n :=
  let hw := exists_affine_preimage_refinement R f (canonCover Y) (canonCover_iSup Y)
  let h := hw.choose_spec.choose_spec.choose_spec
  cechPullbackAlong R f (canonCover Y) hw.choose_spec.choose (canonCover_affine R Y) h.2.1
    (canonCover_iSup Y) h.2.2 ⟨hw.choose_spec.choose_spec.choose, fun k ↦ homOfLE (h.1 k)⟩ n

theorem cechPullbackHom_eq (f : X ⟶ Y) [f.IsOver (Spec (.of R))] {ι γ : Type u}
    (U : ι → Y.Opens) (W : γ → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hW : ∀ s : Finset γ, s.Nonempty → IsAffineOpen (s.inf W))
    (hUcov : ⨆ i, U i = ⊤) (hWcov : ⨆ k, W k = ⊤)
    (φ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ (fun i ↦ f ⁻¹ᵁ U i)) (n : ℕ) :
    cechPullbackHom R f n = cechPullbackAlong R f U W hU hW hUcov hWcov φ n :=
  cechPullbackAlong_indep R f _ U _ W _ hU _ hW _ hUcov _ hWcov _ φ n

theorem cechPullbackHom_cup (f : X ⟶ Y) [f.IsOver (Spec (.of R))] {p q n : ℕ} (h : p + q = n)
    (u : Cohomology (SheafOfModules.unit Y.ringCatSheaf) p)
    (v : Cohomology (SheafOfModules.unit Y.ringCatSheaf) q) :
    cechPullbackHom R f n (cohomologyCup R Y p q n h u v) =
      cohomologyCup R X p q n h (cechPullbackHom R f p u) (cechPullbackHom R f q v) := by
  obtain ⟨_, W, τ, hW₁, hWaff, hWcov⟩ :=
    exists_affine_preimage_refinement R f (canonCover Y) (canonCover_iSup Y)
  let φ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ (fun i ↦ f ⁻¹ᵁ canonCover Y i) :=
    ⟨τ, fun k ↦ homOfLE (hW₁ k)⟩
  let eU (k : ℕ) := cechCohomologyLinearEquiv R Y (canonCover Y) (canonCover_affine R Y) (canonCover_iSup Y) k
  have huv : cohomologyCup R Y p q n h u v =
      eU n (cechCupHomology (canonCover Y) (structureAlgPresheaf R Y) p q n h ((eU p).symm u) ((eU q).symm v)) := by
    rw [cechCohomologyLinearEquiv_cup, (eU p).apply_symm_apply, (eU q).apply_symm_apply]
  rw [cechPullbackHom_eq R f _ W (canonCover_affine R Y) hWaff (canonCover_iSup Y) hWcov φ n,
    cechPullbackHom_eq R f _ W (canonCover_affine R Y) hWaff (canonCover_iSup Y) hWcov φ p,
    cechPullbackHom_eq R f _ W (canonCover_affine R Y) hWaff (canonCover_iSup Y) hWcov φ q, huv]
  dsimp only [cechPullbackAlong, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.symm_apply_apply, homologyMap_cechPullbackChain_cup,
    homologyMap_cechComplexMap_cechCupHomology, cechCohomologyLinearEquiv_cup]

theorem cechPullbackHom_one (f : X ⟶ Y) [f.IsOver (Spec (.of R))] :
    cechPullbackHom R f 0 (cohomologyOne R Y) = cohomologyOne R X := by
  obtain ⟨_, W, τ, hW₁, hWaff, hWcov⟩ :=
    exists_affine_preimage_refinement R f (canonCover Y) (canonCover_iSup Y)
  let φ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ (fun i ↦ f ⁻¹ᵁ canonCover Y i) :=
    ⟨τ, fun k ↦ homOfLE (hW₁ k)⟩
  rw [cechPullbackHom_eq R f _ W (canonCover_affine R Y) hWaff (canonCover_iSup Y) hWcov φ 0,
    (cechCohomologyLinearEquiv_one R Y (canonCover Y) (canonCover_affine R Y) (canonCover_iSup Y)).symm]
  dsimp only [cechPullbackAlong, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.symm_apply_apply, homologyMap_cechPullbackChain_one,
    homologyMap_cechComplexMap_cechOneHomology, cechCohomologyLinearEquiv_one]

theorem cechPullbackHom_congr {f g : X ⟶ Y} [f.IsOver (Spec (.of R))] [g.IsOver (Spec (.of R))]
    (h : f = g) (n : ℕ) : cechPullbackHom R f n = cechPullbackHom R g n := by
  subst h; rfl

end TwoSchemes

theorem cechPullbackHom_id {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [CompactSpace X] [IsSeparated (X ↘ Spec (.of R))] (n : ℕ) :
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) := cohomologyBaseModule R X _ n
    cechPullbackHom R (𝟙 X) n = LinearMap.id := by
  let U := canonCover X
  let φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ (fun i ↦ 𝟙 X ⁻¹ᵁ U i) :=
    ⟨id, fun _ ↦ homOfLE le_rfl⟩
  rw [cechPullbackHom_eq R (𝟙 X) U U (canonCover_affine R X) (canonCover_affine R X)
    (canonCover_iSup X) (canonCover_iSup X) φ n]
  let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) := cohomologyBaseModule R X _ n
  ext u
  dsimp only [cechPullbackAlong, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply]
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.homologyMap_comp,
    cechPullbackChain_id_comp_map R U, HomologicalComplex.homologyMap_id, ModuleCat.hom_id,
    LinearMap.id_apply, LinearEquiv.apply_symm_apply]

theorem cechPullbackHom_comp {X Y Z : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    [Z.Over (Spec (.of R))] [CompactSpace X] [CompactSpace Y] [CompactSpace Z]
    [IsSeparated (X ↘ Spec (.of R))] [IsSeparated (Y ↘ Spec (.of R))]
    [IsSeparated (Z ↘ Spec (.of R))] (g : X ⟶ Y) (f : Y ⟶ Z)
    [g.IsOver (Spec (.of R))] [f.IsOver (Spec (.of R))] (n : ℕ) :
    letI : Module R (Cohomology (SheafOfModules.unit Z.ringCatSheaf) n) := cohomologyBaseModule R Z _ n
    letI : Module R (Cohomology (SheafOfModules.unit Y.ringCatSheaf) n) := cohomologyBaseModule R Y _ n
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) := cohomologyBaseModule R X _ n
    cechPullbackHom R (g ≫ f) n = (cechPullbackHom R g n).comp (cechPullbackHom R f n) := by
  let U := canonCover Z
  obtain ⟨_, V, τ₁, hV₁, hVaff, hVcov⟩ := exists_affine_preimage_refinement R f U (canonCover_iSup Z)
  obtain ⟨_, W, τ₂, hW₁, hWaff, hWcov⟩ := exists_affine_preimage_refinement R g V hVcov
  let φ₁ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ (fun i ↦ f ⁻¹ᵁ U i) := ⟨τ₁, fun k ↦ homOfLE (hV₁ k)⟩
  let φ₂ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ (fun k ↦ g ⁻¹ᵁ V k) := ⟨τ₂, fun m ↦ homOfLE (hW₁ m)⟩
  let ψg : FormalCoproduct.mk _ (fun k ↦ g ⁻¹ᵁ V k) ⟶ FormalCoproduct.mk _ (fun i ↦ g ⁻¹ᵁ (f ⁻¹ᵁ U i)) :=
    g.base.comapRefinement φ₁
  let φid : FormalCoproduct.mk _ (fun i ↦ (g ≫ f) ⁻¹ᵁ U i) ⟶
      FormalCoproduct.mk _ (fun i ↦ g ⁻¹ᵁ (f ⁻¹ᵁ U i)) :=
    ⟨id, fun _ ↦ homOfLE le_rfl⟩
  let φcomp : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ (fun i ↦ (g ≫ f) ⁻¹ᵁ U i) :=
    ⟨τ₁ ∘ τ₂, fun m ↦ homOfLE ((hW₁ m).trans ((Opens.map g.base).map (homOfLE (hV₁ (τ₂ m)))).le)⟩
  rw [cechPullbackHom_eq R (g ≫ f) U W (canonCover_affine R Z) hWaff (canonCover_iSup Z) hWcov φcomp n,
    cechPullbackHom_eq R f U V (canonCover_affine R Z) hVaff (canonCover_iSup Z) hVcov φ₁ n,
    cechPullbackHom_eq R g V W hVaff hWaff hVcov hWcov φ₂ n]
  let : Module R (Cohomology (SheafOfModules.unit Z.ringCatSheaf) n) := cohomologyBaseModule R Z _ n
  let : Module R (Cohomology (SheafOfModules.unit Y.ringCatSheaf) n) := cohomologyBaseModule R Y _ n
  let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) := cohomologyBaseModule R X _ n
  ext u
  dsimp only [cechPullbackAlong, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.symm_apply_apply]
  have hhom := (TauCeti.CategoryTheory.cechComplexMapHomotopy
    (structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))
    (φcomp ≫ φid) (φ₂ ≫ ψg)).homologyMap_eq n
  dsimp only [φid] at hhom
  have hcmH := congrArg (fun m ↦ HomologicalComplex.homologyMap m n)
    (g.base.cechComplexMap_comp_cechComplexPullback V φ₁ (structureAlgComapMod R g))
  simp only [HomologicalComplex.homologyMap_comp] at hcmH
  have hH : HomologicalComplex.homologyMap (cechPullbackChain R (g ≫ f) U) n ≫
        HomologicalComplex.homologyMap (cechComplexMap _ φcomp) n =
      HomologicalComplex.homologyMap (cechPullbackChain R f U) n ≫
        HomologicalComplex.homologyMap (cechComplexMap _ φ₁) n ≫
          HomologicalComplex.homologyMap (cechPullbackChain R g V) n ≫
            HomologicalComplex.homologyMap (cechComplexMap _ φ₂) n := by
    rw [← HomologicalComplex.homologyMap_comp, cechPullbackChain_comp R g f U, Category.assoc,
      Category.assoc, ← HomologicalComplex.homologyMap_comp,
      ← TauCeti.CategoryTheory.cechComplexMap_comp,
      HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
      hhom, TauCeti.CategoryTheory.cechComplexMap_comp, HomologicalComplex.homologyMap_comp,
      HomologicalComplex.homologyMap_comp, ← Category.assoc, reassoc_of% hcmH, Category.assoc]
  simpa only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] using
    congrArg (fun m ↦ (cechCohomologyLinearEquiv R X W hWaff hWcov n)
      (m.hom ((cechCohomologyLinearEquiv R Z U (canonCover_affine R Z) (canonCover_iSup Z) n).symm u))) hH

theorem cechPullbackHom_eq_zero_of_factors_through_spec {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [CompactSpace X] [CompactSpace Y]
    [IsSeparated (X ↘ Spec (.of R))] [IsSeparated (Y ↘ Spec (.of R))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    (t : Spec (.of R) ⟶ Y) [t.IsOver (Spec (.of R))] (hfac : f = (X ↘ Spec (.of R)) ≫ t) (k : ℕ)
    (u : Cohomology (SheafOfModules.unit Y.ringCatSheaf) (k + 1)) :
    cechPullbackHom R f (k + 1) u = 0 := by
  have : (X ↘ Spec (.of R)).IsOver (Spec (.of R)) := ⟨Category.comp_id _⟩
  have hsub : Subsingleton (Cohomology (SheafOfModules.unit (Spec (.of R)).ringCatSheaf) (k + 1)) :=
    subsingleton_cohomology_succ_of_isAffine (SheafOfModules.unit (Spec (.of R)).ringCatSheaf) k
  have hz : cechPullbackHom R t (k + 1) u = 0 := Subsingleton.elim _ _
  rw [cechPullbackHom_congr R hfac, cechPullbackHom_comp R (X ↘ Spec (.of R)) t (k + 1)]
  simp [hz]

end Lib.HilbertModularForms.Geometry.Crystalline

end
