module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.Tensor.AffineSections
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Auxiliary Results for Finiteness of Proper Cohomology

Provides Noetherian-ring exact-sequence cohomology finiteness helpers, ideal-sheaf filtration
steps, and the reduction from arbitrary proper schemes over a Noetherian affine base to integral
proper schemes.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

section CohomologyHelpers

variable (R : Type u) [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- In a short exact sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0`, `Hⁱ(X, M₂)` is finitely generated over
a Noetherian base ring when `Hⁱ(X, M₁)` and `Hⁱ(X, M₃)` are finitely generated. -/
theorem finite_cohomology_X₂ {S : ShortComplex X.Modules} (hS : S.ShortExact) (i : ℕ)
    [Module.Finite R (Cohomology S.X₁ i)] [Module.Finite R (Cohomology S.X₃ i)] :
    Module.Finite R (Cohomology S.X₂ i) :=
  (show Function.Exact (cohomologyMapBaseLinear R X S.f i) (cohomologyMapBaseLinear R X S.g i) by
    rw [coe_cohomologyMapBaseLinear, coe_cohomologyMapBaseLinear]
    exact exact_cohomologyMap_cohomologyMap hS i).moduleFinite

/-- In a short exact sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0`, `Hⁿ¹(X, M₁)` is finitely generated over
a Noetherian base ring when `Hⁿ⁰(X, M₃)` and `Hⁿ¹(X, M₂)` are finitely generated. -/
theorem finite_cohomology_X₁ {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    [Module.Finite R (Cohomology S.X₃ n₀)] [Module.Finite R (Cohomology S.X₂ n₁)] :
    Module.Finite R (Cohomology S.X₁ n₁) :=
  (show Function.Exact (cohomologyδBaseLinear R X hS n₀ n₁ h)
      (cohomologyMapBaseLinear R X S.f n₁) by
    simpa only [coe_cohomologyδBaseLinear, coe_cohomologyMapBaseLinear] using
      exact_cohomologyδ_cohomologyMap hS n₀ n₁ h).moduleFinite

/-- A monomorphism `M ⟶ N` embeds `H⁰(X, M)` into `H⁰(X, N)`, so `H⁰(X, M)` is finitely
generated over a Noetherian base ring when `H⁰(X, N)` is. -/
theorem finite_cohomology_zero_of_mono {M N : X.Modules} (f : M ⟶ N) [Mono f]
    [Module.Finite R (Cohomology N 0)] : Module.Finite R (Cohomology M 0) :=
  Module.Finite.of_injective (cohomologyMapBaseLinear R X f 0)
    (by simpa only [coe_cohomologyMapBaseLinear] using cohomologyMap_injective f)

end CohomologyHelpers

section SupportAndStalks

variable {X : Scheme.{u}}

private theorem isZero_of_forall_subsingleton_stalk (M : X.Modules)
    (h : ∀ x : X, Subsingleton (M.presheaf.stalk x)) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  exact TopCat.Presheaf.section_ext (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    U s 0 fun x _ ↦ let _ := h x; Subsingleton.elim _ _

private lemma moduleFinite_of_forall_subsingleton_stalk (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] (M : X.Modules) (h : ∀ x : X, Subsingleton (M.presheaf.stalk x))
    (q : ℕ) : Module.Finite R (Cohomology M q) := by
  have : Subsingleton (Cohomology M q) := (AddCommGrpCat.isZero_iff_subsingleton).mp
    ((cohomologyFunctor X q).map_isZero (isZero_of_forall_subsingleton_stalk M h))
  infer_instance

/-- If a quasi-coherent module of finite type has subsingleton sections on an affine open `V`,
its stalks vanish on `V`. -/
theorem subsingleton_stalk_of_subsingleton_sections (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] {V : X.Opens} (hV : IsAffineOpen V) (hsub : Subsingleton Γ(M, V))
    {x : X} (hxV : x ∈ V) : Subsingleton (M.presheaf.stalk x) := by
  let hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U) :=
    fun U ↦ M.finite_sections_of_isAffineOpen _ U.property
  let V' : X.affineOpens := ⟨V, hV⟩
  have h1 : (1 : Γ(X, V)) ∈ (M.annihilator hM).ideal V' := by
    rw [M.annihilator_ideal hM V', Module.mem_annihilator]; exact fun _ ↦ Subsingleton.elim _ _
  refine Classical.byContradiction fun hnt ↦ ?_
  rw [not_subsingleton_iff_nontrivial] at hnt
  have hxann := (M.mem_support_annihilator_iff_nontrivial_stalk hM).mpr hnt
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := V') hxV, Scheme.mem_zeroLocus_iff] at hxann
  exact (hxann 1 h1) (by simpa using hxV)

private lemma subsingleton_stalk_of_ideal_le_annihilator (I : X.IdealSheafData) (M : X.Modules)
    [M.IsQuasicoherent] (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))
    (hle : I ≤ M.annihilator hM) {x : X} (hx : x ∉ I.support) : Subsingleton (M.presheaf.stalk x) :=
  Classical.byContradiction fun hnt ↦ hx <| Scheme.IdealSheafData.support_antitone hle <|
    (M.mem_support_annihilator_iff_nontrivial_stalk hM).mpr (not_subsingleton_iff_nontrivial.mp hnt)

private theorem subsingleton_stalk_pushforward_of_isClosedImmersion {Z : Scheme.{u}} (ι : Z ⟶ X)
    [IsClosedImmersion ι] (M : Z.Modules) (W' : Closeds Z)
    (hM : ∀ y ∉ (W' : Set Z), Subsingleton (M.presheaf.stalk y)) :
    ∀ x ∉ (⟨ι '' W', ι.isClosedEmbedding.isClosedMap _ W'.isClosed⟩ : Closeds X),
      Subsingleton (((pushforward ι).obj M).presheaf.stalk x) := by
  intro x hx; refine subsingleton_of_forall_eq 0 fun a ↦ ?_
  obtain ⟨V, hxV, s, rfl⟩ := ((pushforward ι).obj M).presheaf.exists_germ_eq a
  by_cases hxr : x ∈ Set.range ι
  · obtain ⟨y, rfl⟩ := hxr
    have := hM y fun hy ↦ hx ⟨y, hy, rfl⟩
    obtain ⟨U', hyU', j', j'', hj'⟩ := M.presheaf.germ_eq (U := ι ⁻¹ᵁ V) (V := ι ⁻¹ᵁ V)
      y hxV hxV s 0 ((Subsingleton.elim _ _).trans (map_zero _).symm)
    rw [Subsingleton.elim j'' j', map_zero] at hj'
    let U : X.Opens := ⟨(V : Set X) ∩ (ι '' ((U' : Set Z)ᶜ))ᶜ,
      V.isOpen.inter (ι.isClosedEmbedding.isClosedMap _ U'.isOpen.isClosed_compl).isOpen_compl⟩
    have hxU : ι y ∈ U := ⟨hxV, fun ⟨z, hz, hzy⟩ ↦ hz (ι.isClosedEmbedding.injective hzy ▸ hyU')⟩
    have hUV : U ≤ V := fun _ h ↦ h.1
    have hpre : ι ⁻¹ᵁ U ≤ U' := fun z hz ↦ Classical.byContradiction fun hzc ↦ hz.2 ⟨z, hzc, rfl⟩
    have hres : ((pushforward ι).obj M).presheaf.map (homOfLE hUV).op s = 0 := by
      change M.presheaf.map (homOfLE (ι.preimage_mono hUV)).op (s : Γ(M, ι ⁻¹ᵁ V)) = 0
      rw [Subsingleton.elim (homOfLE (ι.preimage_mono hUV)) (homOfLE hpre ≫ j'), op_comp]
      erw [M.presheaf.map_comp, ConcreteCategory.comp_apply, hj', map_zero]
    rw [← ((pushforward ι).obj M).presheaf.germ_res_apply (homOfLE hUV) (ι y) hxU s, hres, map_zero]
  · let U : X.Opens := ⟨(V : Set X) ∩ (Set.range ι)ᶜ,
      V.isOpen.inter ι.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    have hUV : U ≤ V := fun _ h ↦ h.1
    have hbot : ι ⁻¹ᵁ U = ⊥ := eq_bot_iff.mpr fun z hz ↦ hz.2 ⟨z, rfl⟩
    have hres : ((pushforward ι).obj M).presheaf.map (homOfLE hUV).op s = 0 := by
      have hsub : Subsingleton Γ(M, ι ⁻¹ᵁ U) := hbot ▸ Module.subsingleton Γ(Z, ⊥) _
      exact @Subsingleton.elim _ hsub _ _
    rw [← ((pushforward ι).obj M).presheaf.germ_res_apply (homOfLE hUV) x ⟨hxV, hxr⟩ s, hres, map_zero]

end SupportAndStalks

section IdealFiltration

variable {X : Scheme.{u}}

private lemma vanishingIdeal_antitone {Z₁ Z₂ : Closeds X} (h : Z₁ ≤ Z₂) :
    Scheme.IdealSheafData.vanishingIdeal Z₂ ≤ Scheme.IdealSheafData.vanishingIdeal Z₁ := by
  rw [← Scheme.IdealSheafData.ker_subschemeι (Scheme.IdealSheafData.vanishingIdeal Z₁)]
  refine Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset _ ?_
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]; exact h

/-- Ideal sheaves on locally Noetherian schemes are finitely presented (hence of finite type). -/
instance isFinitePresentation_idealSheaf [IsLocallyNoetherian X] (I : X.IdealSheafData) :
    I.sheaf.IsFinitePresentation :=
  letI : I.pushforwardSubscheme.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward _ I.subschemeι
  (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
    (IsLimit.conePointUniqueUpToIso (kernelIsKernel _) I.isLimitKernelForkSheafι)
    (Scheme.Modules.isFinitePresentation_kernel I.toPushforwardSubscheme)

private def mulIdeal (I : X.IdealSheafData) (F : X.Modules) : I.sheaf ⊗ F ⟶ F :=
  (I.sheafιUnit ▷ F) ≫ (λ_ F).hom

private lemma mulIdeal_app_μ (I : X.IdealSheafData) (F : X.Modules) {U : X.Opens}
    (a : Γ(I.sheaf, U)) (m : Γ(F, U)) :
    (mulIdeal I F).app U
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) I.sheaf F (a ⊗ₜ m)) =
      (show Γ(X, U) from Scheme.Modules.Hom.app I.sheafι U a) • m := by
  dsimp only [mulIdeal]; erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have hnat := congrArg (fun φ ↦ φ.hom (a ⊗ₜ m))
    (Functor.LaxMonoidal.μ_natural_left (Scheme.Modules.sectionsFunctor U) I.sheafιUnit F)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
  let r : Γ(X, U) := Scheme.Modules.Hom.app I.sheafι U a
  have hwhisk : ((Scheme.Modules.sectionsFunctor U).map I.sheafιUnit ▷
      (Scheme.Modules.sectionsFunctor U).obj F) (a ⊗ₜ[Γ(X, U)] m) = r ⊗ₜ[Γ(X, U)] m := by
    change ((Scheme.Modules.sectionsFunctor U).map I.sheafιUnit a) ⊗ₜ[Γ(X, U)] m = r ⊗ₜ m
    rw [Scheme.IdealSheafData.sheafιUnit_def]; rfl
  erw [← hnat, hwhisk]
  have hlu := Functor.LaxMonoidal.left_unitality (F := Scheme.Modules.sectionsFunctor U) F
  rw [Scheme.Modules.sectionsFunctor_ε] at hlu; erw [id_whiskerRight, Category.id_comp] at hlu
  exact (congrArg (fun φ ↦ φ.hom (r ⊗ₜ m)) hlu).symm.trans rfl

private theorem exists_pow_le_annihilator_of_support_subset [IsNoetherian X]
    (Z : Closeds X) (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (hF : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(F, U))
    (hsupp : ∀ x ∉ (Z : Set X), Subsingleton (F.presheaf.stalk x)) :
    ∃ k : ℕ, (Scheme.IdealSheafData.vanishingIdeal Z) ^ k ≤ F.annihilator hF := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  have hrad : I ≤ (F.annihilator hF).radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := F.annihilator hF)]
    exact vanishingIdeal_antitone fun x hx ↦ Classical.byContradiction fun hxn ↦
      (not_nontrivial_iff_subsingleton.mpr (hsupp x hxn))
        ((F.mem_support_annihilator_iff_nontrivial_stalk hF).mp hx)
  have hpowU : ∀ U : X.affineOpens, ∃ k : ℕ, (I.ideal U) ^ k ≤ (F.annihilator hF).ideal U := fun U ↦ by
    have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
    exact Ideal.exists_pow_le_of_le_radical_of_fg
      ((hrad U).trans_eq (Scheme.IdealSheafData.radical_ideal _ U)) (IsNoetherian.noetherian _)
  choose kU hkU using hpowU
  obtain ⟨t, ht⟩ := (CompactSpace.isCompact_univ (X := X)).elim_finite_subcover
    (fun U : X.affineOpens ↦ (U.val : Set X)) (fun U ↦ U.val.isOpen) fun x _ ↦ by
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩
  refine ⟨t.sup kU, Scheme.IdealSheafData.le_def.mpr fun V s hs ↦ ?_⟩
  rw [F.annihilator_ideal hF V, Module.mem_annihilator]
  refine fun m ↦ TopCat.Presheaf.section_ext
    (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X) V (s • m) 0 fun x hxV ↦ ?_
  obtain ⟨U, hUt, hxU⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  obtain ⟨f, hfVU, hxf⟩ := U.property.exists_basicOpen_le (⟨x, hxV, hxU⟩ : ↥(V.val ⊓ U.val)) hxU
  let Df := X.affineBasicOpen f; have hDfV : Df.val ≤ V.val := fun _ hy ↦ (hfVU hy).1
  have hle_Df : (I ^ t.sup kU).ideal Df ≤ (F.annihilator hF).ideal Df := by
    rw [← (I ^ t.sup kU).map_ideal_basicOpen U f, ← (F.annihilator hF).map_ideal_basicOpen U f]
    refine Ideal.map_mono ?_
    change I.ideal U ^ t.sup kU ≤ _; exact (Ideal.pow_le_pow_right (Finset.le_sup hUt)).trans (hkU U)
  have hsDf : X.presheaf.map (homOfLE hDfV).op s ∈ (F.annihilator hF).ideal Df :=
    hle_Df ((I ^ t.sup kU).map_mem_ideal
      ((I ^ t.sup kU).sections_eq_ideal V ▸ hs : s ∈ (I ^ t.sup kU).sections V) Df (homOfLE hDfV))
  rw [F.annihilator_ideal hF Df] at hsDf
  have hzero : F.presheaf.map (homOfLE hDfV).op (s • m) = 0 := by
    rw [F.map_smul]; exact Module.mem_annihilator.mp hsDf _
  rw [← F.presheaf.germ_res_apply (homOfLE hDfV) x hxf (s • m), hzero, map_zero, map_zero]

private lemma ideal_le_annihilator_cokernel_mulIdeal (I : X.IdealSheafData) (F : X.Modules)
    [F.IsQuasicoherent] (hQ : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(cokernel (mulIdeal I F), U)) :
    I ≤ (cokernel (mulIdeal I F)).annihilator hQ := by
  refine Scheme.IdealSheafData.le_def.mpr fun U r hr ↦ ?_
  rw [(cokernel (mulIdeal I F)).annihilator_ideal hQ U, Module.mem_annihilator]; intro q'
  obtain ⟨m, rfl⟩ := (cokernel.π (mulIdeal I F)).app_surjective_of_epi_of_isAffineOpen U.val U.property q'
  have h0 : (cokernel.π (mulIdeal I F)).app U.val ((mulIdeal I F).app U.val
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U.val) I.sheaf F
        (I.sectionMk r (I.sections_eq_ideal U ▸ hr) ⊗ₜ m))) = 0 := by
    erw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, cokernel.condition]; rfl
  erw [mulIdeal_app_μ, I.sheafι_app_sectionMk, Scheme.Modules.Hom.app_smul] at h0; exact h0

private lemma smul_eq_zero_kernel_cokernel_mulIdeal [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] {U : X.affineOpens}
    (r : Γ(X, U)) (hr : ∀ a ∈ I.ideal U, ∀ m : Γ(F, U), (r * a) • m = 0)
    (y : Γ(kernel (cokernel.π (mulIdeal I F)), U)) : r • y = 0 := by
  let φ := mulIdeal I F
  let p : I.sheaf ⊗ F ⟶ kernel (cokernel.π φ) := kernel.lift (cokernel.π φ) φ (cokernel.condition φ)
  have hEx : (ShortComplex.mk φ (cokernel.π φ) (cokernel.condition φ)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel φ)
  have : Epi p := hEx.epi_kernelLift
  have hinj : Function.Injective ((kernel.ι (cokernel.π φ)).app U.val) :=
    (ModuleCat.mono_iff_injective _).mp ((Scheme.Modules.sectionsFunctor U.val).map_mono _)
  obtain ⟨z, rfl⟩ := p.app_surjective_of_epi_of_isAffineOpen U.val U.property y
  obtain ⟨w, rfl⟩ := (Scheme.Modules.bijective_μ_sectionsFunctor I.sheaf F U.property).2 z
  apply hinj; rw [map_zero, Scheme.Modules.Hom.app_smul]
  erw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, kernel.lift_ι]
  induction w using TensorProduct.inductionOn with
  | tmul a m => erw [mulIdeal_app_μ, smul_smul]; exact hr _ (I.sections_eq_ideal U ▸ I.sheafι_app_mem U.val a) m
  | add x y hx hy => erw [map_add, map_add, smul_add, hx, hy, add_zero]

end IdealFiltration

section ReductionToIntegral

private lemma finite_cohomology_mulIdeal_middle (R : Type u) [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] (I : X.IdealSheafData) (G : X.Modules) (q : ℕ)
    [Module.Finite R (Cohomology (kernel (cokernel.π (mulIdeal I G))) q)]
    [Module.Finite R (Cohomology (cokernel (mulIdeal I G)) q)] : Module.Finite R (Cohomology G q) :=
  finite_cohomology_X₂ R (.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)) inferInstance
    inferInstance : (ShortComplex.mk (kernel.ι (cokernel.π (mulIdeal I G)))
    (cokernel.π (mulIdeal I G)) (kernel.condition _)).ShortExact) q

/-- Reduction of coherent cohomology finiteness for proper schemes over a Noetherian affine base
to the integral proper case (with induction hypothesis on proper closed subsets). -/
theorem finite_cohomology_of_isProper_of_integral (R : Type u) [CommRing R] [IsNoetherianRing R]
    (hInt : ∀ {Y : Scheme.{u}} [Y.Over (Spec (.of R))] [IsProper (Y ↘ Spec (.of R))] [IsIntegral Y],
      (∀ (Z : Closeds Y), Z < ⊤ → ∀ (M : Y.Modules) [M.IsQuasicoherent] [M.IsFiniteType],
          (∀ y ∉ (Z : Set Y), Subsingleton (M.presheaf.stalk y)) → ∀ q, Module.Finite R (Cohomology M q)) →
      ∀ (M : Y.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (q : ℕ), Module.Finite R (Cohomology M q))
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))] (Z : Closeds X)
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (hsupp : ∀ x ∉ (Z : Set X), Subsingleton (F.presheaf.stalk x)) (q : ℕ) :
    Module.Finite R (Cohomology F q) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of R)); revert F hsupp q
  refine wellFounded_lt.induction (C := fun Z : Closeds X ↦ ∀ (F : X.Modules) [F.IsQuasicoherent]
      [F.IsFiniteType], (∀ x ∉ (Z : Set X), Subsingleton (F.presheaf.stalk x)) →
      ∀ q, Module.Finite R (Cohomology F q)) Z fun Z ihZ F _ _ hsupp q ↦ ?_
  by_cases hZbot : Z = ⊥
  · subst hZbot; exact moduleFinite_of_forall_subsingleton_stalk R F (fun x ↦ hsupp x (by simp)) q
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  have hred : ∀ (G : X.Modules) [G.IsQuasicoherent] [G.IsFiniteType]
      (hG : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(G, U)),
      I ≤ G.annihilator hG → ∀ q', Module.Finite R (Cohomology G q') := fun G _ _ hG hIG q' ↦ by
    by_cases hIrr : IsIrreducible (Z : Set X)
    · let Zred := I.subscheme; let ι : Zred ⟶ X := I.subschemeι
      let : Zred.Over (Spec (.of R)) := ⟨ι ≫ (X ↘ Spec (.of R))⟩
      have : ι.IsOver (Spec (.of R)) := ⟨rfl⟩
      have : IsProper (Zred ↘ Spec (.of R)) := by change IsProper (ι ≫ (X ↘ Spec (.of R))); infer_instance
      have : IsIntegral Zred := Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal hIrr
      have hZred : ∀ (M : Zred.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (q'' : ℕ),
          Module.Finite R (Cohomology M q'') := hInt fun W' hW' M _ _ hMsupp q'' ↦ by
        let W : Closeds X := ⟨ι '' W', ι.isClosedEmbedding.isClosedMap _ W'.isClosed⟩
        have hWZ : W < Z := lt_of_le_of_ne (fun x ⟨y, _, hyx⟩ ↦ by
            rw [← SetLike.mem_coe, ← hyx, ← Scheme.IdealSheafData.coe_support_vanishingIdeal,
              ← Scheme.IdealSheafData.range_subschemeι]; exact ⟨y, rfl⟩) fun heq ↦ by
          obtain ⟨y, hy⟩ : ∃ y : Zred, y ∉ (W' : Set Zred) := by
            by_contra h; push Not at h; exact hW'.ne (Closeds.ext (Set.eq_univ_iff_forall.mpr h))
          have hyZ : ι y ∈ (Z : Set X) := by
            rw [← Scheme.IdealSheafData.coe_support_vanishingIdeal,
              ← Scheme.IdealSheafData.range_subschemeι]; exact ⟨y, rfl⟩
          rw [← heq] at hyZ; obtain ⟨y', hy', hyy'⟩ := hyZ; exact hy (ι.isClosedEmbedding.injective hyy' ▸ hy')
        have := Scheme.Modules.isQuasicoherent_pushforward M ι
        have := Scheme.Modules.isFinitePresentation_pushforward_of_isFinite ι M
        exact (ι.moduleFinite_cohomology_pushforward_iff R M q'').mp (ihZ W hWZ ((pushforward ι).obj M)
          (subsingleton_stalk_pushforward_of_isClosedImmersion ι M W' hMsupp) q'')
      have hker : ι.ker ≤ G.annihilator hG := (Scheme.IdealSheafData.ker_subschemeι I).le.trans hIG
      have := Scheme.Modules.isIso_unit_app_of_ker_ideal_le_annihilator ι G fun U ↦
        (Scheme.IdealSheafData.le_def.mp hker U).trans_eq (G.annihilator_ideal hG U)
      let e : G ≅ (pushforward ι).obj ((Scheme.Modules.pullback ι).obj G) :=
        asIso ((pullbackPushforwardAdjunction ι).unit.app G)
      have := (ι.moduleFinite_cohomology_pushforward_iff R _ q').mpr (hZred ((Scheme.Modules.pullback ι).obj G) q')
      exact Module.Finite.equiv (cohomologyBaseLinearEquivOfIso R e q').symm
    · have hnotpre : ¬IsPreirreducible (Z : Set X) := fun hpre ↦ hIrr ⟨Closeds.coe_nonempty.mpr hZbot, hpre⟩
      rw [isPreirreducible_iff_isClosed_union_isClosed] at hnotpre; push Not at hnotpre
      obtain ⟨z₁, z₂, hz₁, hz₂, hZsub, hz₁n, hz₂n⟩ := hnotpre
      let Z₁ : Closeds X := Z ⊓ ⟨z₁, hz₁⟩; let Z₂ : Closeds X := Z ⊓ ⟨z₂, hz₂⟩
      have hZ₁ : Z₁ < Z := inf_lt_left.mpr hz₁n; have hZ₂ : Z₂ < Z := inf_lt_left.mpr hz₂n
      have hZsup : Z₁ ⊔ Z₂ = Z := by
        ext x; exact ⟨fun h ↦ h.elim (·.1) (·.1), fun hx ↦ (hZsub hx).elim (Or.inl ⟨hx, ·⟩) (Or.inr ⟨hx, ·⟩)⟩
      let J := Scheme.IdealSheafData.vanishingIdeal Z₁; let ψ := mulIdeal J G
      have hQ'fin : Module.Finite R (Cohomology (cokernel ψ) q') := by
        let hQ' : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(cokernel ψ, U) :=
          fun U ↦ (cokernel ψ).finite_sections_of_isAffineOpen _ U.property
        refine ihZ Z₁ hZ₁ (cokernel ψ) (fun x hx ↦ subsingleton_stalk_of_ideal_le_annihilator J _ hQ'
          (ideal_le_annihilator_cokernel_mulIdeal J G hQ') (by
            rwa [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal])) q'
      have hK'fin : Module.Finite R (Cohomology (kernel (cokernel.π ψ)) q') := by
        refine ihZ Z₂ hZ₂ _ (fun x hx ↦ ?_) q'
        obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVZ₂⟩ :=
          X.isBasis_affineOpens.exists_subset_of_mem_open hx Z₂.isClosed.isOpen_compl
        let V' : X.affineOpens := ⟨V, hV⟩
        have hJV : J.ideal V' ≤ I.ideal V' := by
          dsimp only [J, I]; rw [Scheme.IdealSheafData.vanishingIdeal_ideal, Scheme.IdealSheafData.vanishingIdeal_ideal]
          intro s hs; rw [PrimeSpectrum.mem_vanishingIdeal] at hs ⊢; intro y hy
          have hyV : hV.fromSpec y ∈ V := by
            change (hV.isoSpec.inv ≫ Scheme.Opens.ι (V : X.Opens)) y ∈ V; exact (hV.isoSpec.inv y).2
          have hyZ : hV.fromSpec y ∈ (Z₁ : Set X) ∪ (Z₂ : Set X) := by rw [← Closeds.coe_sup, hZsup]; exact hy
          exact hs y (hyZ.elim id fun hy₂ ↦ (hVZ₂ hyV hy₂).elim)
        refine subsingleton_stalk_of_subsingleton_sections _ hV (subsingleton_of_forall_eq 0 fun y ↦ ?_) hxV
        simpa only [one_smul] using smul_eq_zero_kernel_cokernel_mulIdeal J G (U := V') 1
          (fun a ha m ↦ by
            rw [one_mul]; exact Module.mem_annihilator.mp (G.annihilator_ideal hG V' ▸ hIG V' (hJV ha)) m) y
      exact finite_cohomology_mulIdeal_middle R J G q'
  have hF : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(F, U) := fun U ↦ F.finite_sections_of_isAffineOpen _ U.property
  obtain ⟨k, hk⟩ := exists_pow_le_annihilator_of_support_subset Z F hF hsupp; clear hsupp
  induction k generalizing F q hF with
  | zero =>
    refine moduleFinite_of_forall_subsingleton_stalk R F (fun x ↦ subsingleton_stalk_of_ideal_le_annihilator
      ⊤ F hF (by simpa [Scheme.IdealSheafData.one_eq_top] using hk) (by rw [Scheme.IdealSheafData.support_top]; exact fun h ↦ h)) q
  | succ k ihk =>
    let φ := mulIdeal I F
    let hQ : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(cokernel φ, U) := fun U ↦ (cokernel φ).finite_sections_of_isAffineOpen _ U.property
    let hK : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(kernel (cokernel.π φ), U) := fun U ↦ (kernel (cokernel.π φ)).finite_sections_of_isAffineOpen _ U.property
    have := hred (cokernel φ) hQ (ideal_le_annihilator_cokernel_mulIdeal I F hQ) q
    have hKann : I ^ k ≤ (kernel (cokernel.π φ)).annihilator hK := Scheme.IdealSheafData.le_def.mpr fun U r hr ↦ by
      rw [(kernel (cokernel.π φ)).annihilator_ideal hK U, Module.mem_annihilator]
      refine smul_eq_zero_kernel_cokernel_mulIdeal I F r fun a ha m ↦ ?_
      rw [Scheme.IdealSheafData.ideal_pow] at hr
      exact Module.mem_annihilator.mp (F.annihilator_ideal hF U ▸ hk U (by
        rw [Scheme.IdealSheafData.ideal_pow, pow_succ]; exact Ideal.mul_mem_mul hr ha)) m
    have := ihk (kernel (cokernel.π φ)) inferInstance inferInstance q hK hKann
    exact finite_cohomology_mulIdeal_middle R I F q

end ReductionToIntegral

end Lib.HilbertModularForms.Geometry.Crystalline
