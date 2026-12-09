module

public import Lib.BrumerStark.RitterWeiss.GlobalDiagram
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.NumberTheory.ClassFieldTheory.Global.SUnitsCohomology

/-!
# Snake-Lemma Assembly of the 4-Term Tate Sequence

Applies the snake lemma to `GlobalComparisonDiagram F H S ∅` (from `GlobalDiagram.lean`) when
the primes above `S` generate `Cl(H)` to assemble the 4-term Tate exact sequence

`0 → U_{H,S} → A → B → X_{H,S} → 0`

with `A, B` finitely generated, `A` cohomologically trivial, and `B` projective over `ℤ[Gal(H/F)]`,
together with its specialization to `DKSData`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra

namespace Lib.BrumerStark.RitterWeiss

section General

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

/-- The 4-term Tate exact sequence `0 → U_{H,S} → A → B → X_{H,S} → 0` with `A, B` finitely
generated, `A` cohomologically trivial, and `B` projective over `ℤ[Gal(H/F)]`. -/
structure TateSequence (S : Finset (HeightOneSpectrum (𝓞 F))) where
  A : Rep ℤ (GalG F H)
  B : Rep ℤ (GalG F H)
  f : sUnitsRep H (S : Set _) ⟶ A
  g : A ⟶ B
  h : B ⟶ degreeZeroPlacesRep F H S
  fg_zero : f ≫ g = 0
  gh_zero : g ≫ h = 0
  mono_f : Mono f
  exact_fg : (ShortComplex.mk f g fg_zero).Exact
  exact_gh : (ShortComplex.mk g h gh_zero).Exact
  epi_h : Epi h
  fg_A : Module.Finite ℤ A.V
  fg_B : Module.Finite ℤ B.V
  ct_A : ∀ (U : Subgroup (GalG F H)) [Fintype U] (n : ℤ),
    IsZero (tateCohomology (Rep.res U.subtype A) n)
  proj_B : Module.Projective (MonoidAlgebra ℤ (GalG F H)) B.ρ.asModule

/-- When `T = ∅`, `smoothSIdeles F H S ∅` coincides with `sIdeles H S`. -/
theorem smoothSIdeles_empty (S : Finset (HeightOneSpectrum (𝓞 F))) :
    smoothSIdeles F H S ∅ = sIdeles (K := F) H (S : Set _) := by
  have _ := ‹IsGalois F H›
  have htop : ideleCongrOneSubgroup (smoothingModulusT F H ∅) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [mem_ideleCongrOneSubgroup_iff]
    refine ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩
    · have h1 : (smoothingModulusT F H ∅).finitePart = ⊤ := by
        simp [smoothingModulusT, rayIdealT, Ideal.one_eq_top]
      rw [h1, Ideal.dvd_iff_le] at hv
      exact absurd (top_le_iff.mp hv) v.isPrime.ne_top
    · simp [smoothingModulusT] at hw
  simp [smoothSIdeles, htop]

open ZeroObject in
private def isLimitMapKernelFork {C : Type*} [Category C] [Abelian C]
    {L₀ L₁ L₂ : ShortComplex C} {v₀₁ : L₀ ⟶ L₁} {v₁₂ : L₁ ⟶ L₂} (w₀₂ : v₀₁ ≫ v₁₂ = 0)
    (F : ShortComplex C ⥤ C) [F.PreservesZeroMorphisms]
    (h : IsLimit (KernelFork.ofι (F.map v₀₁) (by rw [← F.map_comp, w₀₂, F.map_zero]))) :
    IsLimit (F.mapCone (KernelFork.ofι v₀₁ w₀₂)) :=
  let s' (s : Cone (parallelPair v₁₂ 0 ⋙ F)) : KernelFork (F.map v₁₂) :=
    KernelFork.ofι (s.π.app .zero) (by
      have h1 := s.w WalkingParallelPairHom.left
      have h2 := s.w WalkingParallelPairHom.right
      dsimp at h1 h2; rw [F.map_zero, comp_zero] at h2; rw [h1, ← h2])
  { lift := fun s ↦ h.lift (s' s)
    fac := fun s j ↦ by
      cases j
      · exact h.fac (s' s) .zero
      · dsimp
        have h1 := s.w WalkingParallelPairHom.left; dsimp at h1
        exact (congrArg (h.lift (s' s) ≫ ·) (F.map_comp v₀₁ v₁₂)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.map v₁₂) (h.fac (s' s) .zero)).trans h1))
    uniq := fun s m hm ↦ h.uniq (s' s) m (by
      rintro (_ | _)
      · exact hm .zero
      · have hm0 := hm .zero; dsimp [s'] at hm0 ⊢; rw [← Category.assoc, hm0]) }

open ZeroObject in
private def isColimitMapZeroOfEpi {C : Type*} [Category C] [Abelian C]
    {L₁ L₂ : ShortComplex C} (v₁₂ : L₁ ⟶ L₂) (F : ShortComplex C ⥤ C)
    [F.PreservesZeroMorphisms] (_hepi : Epi (F.map v₁₂))
    (h0 : IsZero (F.obj (ShortComplex.mk (0 : (0 : C) ⟶ (0 : C)) (0 : (0 : C) ⟶ (0 : C)) comp_zero))) :
    let L₃ : ShortComplex C :=
      ShortComplex.mk (0 : (0 : C) ⟶ (0 : C)) (0 : (0 : C) ⟶ (0 : C)) comp_zero
    IsColimit (F.mapCocone (CokernelCofork.ofπ (f := v₁₂) (0 : L₂ ⟶ L₃) comp_zero)) where
  desc _ := 0
  fac s j := by
    cases j
    · dsimp; have h2 := s.w WalkingParallelPairHom.right; dsimp at h2
      rw [F.map_zero, zero_comp] at h2; rw [comp_zero]; exact h2
    · dsimp; rw [F.map_zero, zero_comp]
      have h1 := s.w WalkingParallelPairHom.left
      have h2 := s.w WalkingParallelPairHom.right
      dsimp at h1 h2; rw [F.map_zero, zero_comp] at h2
      exact (cancel_epi (F.map v₁₂)).1 (by rw [comp_zero, h1, ← h2])
  uniq _ m _ := h0.eq_of_src m 0

open ZeroObject in
private theorem snake_kernel_shortExact {C : Type*} [Category C] [Abelian C]
    {L₀ L₁ L₂ : ShortComplex C} (hL₁ : L₁.ShortExact) (hL₂ : L₂.ShortExact)
    (v₀₁ : L₀ ⟶ L₁) (v₁₂ : L₁ ⟶ L₂) (w₀₂ : v₀₁ ≫ v₁₂ = 0)
    (h₁ : IsLimit (KernelFork.ofι v₀₁.τ₁
      (by rw [← ShortComplex.comp_τ₁, w₀₂, ShortComplex.zero_τ₁])))
    (h₂ : IsLimit (KernelFork.ofι v₀₁.τ₂
      (by rw [← ShortComplex.comp_τ₂, w₀₂, ShortComplex.zero_τ₂])))
    (h₃ : IsLimit (KernelFork.ofι v₀₁.τ₃
      (by rw [← ShortComplex.comp_τ₃, w₀₂, ShortComplex.zero_τ₃])))
    [Epi v₁₂.τ₁] [Epi v₁₂.τ₂] [Epi v₁₂.τ₃] :
    L₀.ShortExact := by
  let L₃ : ShortComplex C :=
    ShortComplex.mk (0 : (0 : C) ⟶ (0 : C)) (0 : (0 : C) ⟶ (0 : C)) comp_zero
  let S : ShortComplex.SnakeInput C :=
    { L₀ := L₀, L₁ := L₁, L₂ := L₂, L₃ := L₃
      v₀₁ := v₀₁, v₁₂ := v₁₂, v₂₃ := 0, w₀₂ := w₀₂, w₁₃ := comp_zero
      h₀ := ShortComplex.isLimitOfIsLimitπ _ (isLimitMapKernelFork w₀₂ ShortComplex.π₁ h₁)
        (isLimitMapKernelFork w₀₂ ShortComplex.π₂ h₂) (isLimitMapKernelFork w₀₂ ShortComplex.π₃ h₃)
      h₃ := ShortComplex.isColimitOfIsColimitπ _
        (isColimitMapZeroOfEpi v₁₂ ShortComplex.π₁ ‹Epi v₁₂.τ₁› (Limits.isZero_zero C))
        (isColimitMapZeroOfEpi v₁₂ ShortComplex.π₂ ‹Epi v₁₂.τ₂› (Limits.isZero_zero C))
        (isColimitMapZeroOfEpi v₁₂ ShortComplex.π₃ ‹Epi v₁₂.τ₃› (Limits.isZero_zero C))
      L₁_exact := hL₁.exact, epi_L₁_g := hL₁.epi_g
      L₂_exact := hL₂.exact, mono_L₂_f := hL₂.mono_f }
  have := hL₁.mono_f
  exact { exact := S.L₀_exact, mono_f := S.mono_L₀_f
          epi_g := S.L₁'_exact.epi_f (IsZero.eq_zero_of_tgt (Limits.isZero_zero C) _) }

private lemma rep_res_shortExact {G : Type*} [Group G] (U : Subgroup G)
    {S : ShortComplex (Rep ℤ G)} (hS : S.ShortExact) :
    (S.map (Rep.resFunctor U.subtype)).ShortExact := by
  have := hS.mono_f; have := hS.epi_g
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [Rep.exact_iff_function_exact]; exact fun x ↦ (Rep.exact_iff_function_exact S).mp hS.exact x
  · rw [Rep.mono_iff_injective]; exact fun _ _ h ↦ (Rep.mono_iff_injective S.f).mp inferInstance h
  · rw [Rep.epi_iff_surjective]; exact fun y ↦ (Rep.epi_iff_surjective S.g).mp inferInstance y

section
open scoped AdeleGaloisAction

private def smoothSIdelesIso {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] [IsGalois F H] (S : Finset (HeightOneSpectrum (𝓞 F))) :
    smoothSIdelesRep F H S ∅ ≅ sIdelesRep (K := F) H (S : Set _) :=
  have hS_eq := smoothSIdeles_empty F H S
  Rep.mkIso
    { toFun := fun (x : Additive (smoothSIdeles F H S ∅)) ↦
        Additive.ofMul ⟨x.toMul.1, hS_eq ▸ x.toMul.2⟩
      invFun := fun (x : Additive (sIdeles (K := F) H (S : Set _))) ↦
        Additive.ofMul ⟨x.toMul.1, hS_eq.symm ▸ x.toMul.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }

private lemma smoothSIdelesIso_inv_comp {F H : Type} [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] [IsGalois F H] (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (smoothSIdelesIso S).inv ≫ smoothSIdelesToIdeleClass F H S ∅ =
      sIdelesToIdeleClass (K := F) H (S : Set (HeightOneSpectrum (𝓞 F))) := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_))
  let x' : Additive (sIdeles (K := F) H (S : Set (HeightOneSpectrum (𝓞 F)))) := x
  have h1 : ((smoothSIdelesIso S).inv ≫ smoothSIdelesToIdeleClass F H S ∅).hom x' =
      (idelesToIdeleClass F H).hom (Additive.ofMul (x'.toMul : IdeleGroup (𝓞 H) H)) :=
    congrArg (idelesToIdeleClass F H).hom rfl
  have h2 := idelesToIdeleClass_hom_apply (K := F) H (Additive.ofMul (x'.toMul : IdeleGroup (𝓞 H) H))
  have h3 := sIdelesToIdeleClass_hom_apply (K := F) H (S : Set (HeightOneSpectrum (𝓞 F))) x'
  exact h1.trans (h2.trans h3.symm)

private theorem sUnits_sIdeles_zero {F H : Type} [Field F] [Field H]
    [NumberField H] [Algebra F H] (S : Set (HeightOneSpectrum (𝓞 F))) :
    sUnitsToSIdeles (K := F) H S ≫ sIdelesToIdeleClass (K := F) H S = 0 := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun a ↦ ?_))
  let a' : Additive ((primesAbove (𝓞 F) (𝓞 H) S).unit H) := a
  have h1 := congrArg (sIdelesToIdeleClass (K := F) H S).hom (sUnitsToSIdeles_hom_apply (K := F) H S a')
  exact h1.trans <| (sIdelesToIdeleClass_hom_apply (K := F) H S _).trans <|
    congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).2 ⟨a'.toMul.val, rfl⟩)

private theorem sUnits_sIdeles_shortExact {F H : Type} [Field F] [Field H]
    [NumberField H] [Algebra F H] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS : Subgroup.closure (classGroupMk '' (primesAbove (𝓞 F) (𝓞 H) S)) = ⊤) :
    (ShortComplex.mk (sUnitsToSIdeles (K := F) H S) (sIdelesToIdeleClass (K := F) H S)
      (sUnits_sIdeles_zero S)).ShortExact where
  exact := by
    rw [Rep.exact_iff_function_exact]
    intro x
    let x' : Additive (sIdeles (K := F) H S) := x
    refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · have hx0 : Additive.ofMul ((x'.toMul : IdeleGroup (𝓞 H) H) : IdeleClassGroup (𝓞 H) H) = 0 :=
        (sIdelesToIdeleClass_hom_apply (K := F) H S x').symm.trans hx
      obtain ⟨a, ha, hax⟩ := (mem_principalSubgroup_iff_exists_mem_unit_of_mem_sIdeles x'.toMul.property).1
        ((QuotientGroup.eq_one_iff _).1 (congrArg Additive.toMul hx0))
      exact ⟨Additive.ofMul ⟨a, ha⟩, (sUnitsToSIdeles_hom_apply (K := F) H S _).trans
        (congrArg Additive.ofMul (Subtype.ext hax))⟩
    · let a' : Additive ((primesAbove (𝓞 F) (𝓞 H) S).unit H) := a
      exact (congrArg (sIdelesToIdeleClass (K := F) H S).hom ha).symm.trans <|
        (congrArg (sIdelesToIdeleClass (K := F) H S).hom (sUnitsToSIdeles_hom_apply (K := F) H S a')).trans <|
        (sIdelesToIdeleClass_hom_apply (K := F) H S _).trans <|
        congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).2 ⟨a'.toMul.val, rfl⟩)
  mono_f := by
    rw [Rep.mono_iff_injective]
    intro a b hab
    let a' : Additive ((primesAbove (𝓞 F) (𝓞 H) S).unit H) := a
    let b' : Additive ((primesAbove (𝓞 F) (𝓞 H) S).unit H) := b
    have hab' := (sUnitsToSIdeles_hom_apply (K := F) H S a').symm.trans
      (hab.trans (sUnitsToSIdeles_hom_apply (K := F) H S b'))
    exact Additive.toMul.injective <| Subtype.ext <| Units.map_injective
      (AdeleRing.algebraMap_injective (𝓞 H) H)
      (congrArg (fun x : Additive (sIdeles (K := F) H S) ↦ (x.toMul : IdeleGroup (𝓞 H) H)) hab')
  epi_g := by
    rw [Rep.epi_iff_surjective]
    intro c
    let c' : Additive (IdeleClassGroup (𝓞 H) H) := c
    obtain ⟨x, hx, hxc⟩ := exists_mem_sIdeles_mk_eq hS c'.toMul
    exact ⟨Additive.ofMul ⟨x, hx⟩,
      (sIdelesToIdeleClass_hom_apply (K := F) H S _).trans (congrArg Additive.ofMul hxc)⟩

end

/-- **Snake-lemma assembly of the 4-term Tate sequence** `0 → U_{H,S} → A → B → X_{H,S} → 0`
when `S` contains all ramified primes and generates `Cl(H)`. -/
theorem exists_tateSequence (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (hCl : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set _))) = ⊤) :
    Nonempty (TateSequence F H S) := by
  obtain ⟨d⟩ := exists_globalComparisonDiagram F H S ∅ (Finset.disjoint_empty_right S) hS_ram
  let eJ := smoothSIdelesIso (F := F) (H := H) S
  have heJ_comp := smoothSIdelesIso_inv_comp (F := F) (H := H) S
  let Sset : Set (HeightOneSpectrum (𝓞 F)) := (S : Set _)
  have hIdele := sUnits_sIdeles_shortExact (F := F) (H := H) Sset hCl
  have hEpiS : Epi (sIdelesToIdeleClass (K := F) H Sset) := hIdele.epi_g
  have : Epi (smoothSIdelesToIdeleClass F H S ∅) := by
    rw [show smoothSIdelesToIdeleClass F H S ∅ = eJ.hom ≫ sIdelesToIdeleClass (K := F) H Sset by
      rw [← heJ_comp, Iso.hom_inv_id_assoc]]
    exact epi_comp _ _
  let i₁ : sUnitsRep (K := F) H Sset ⟶ smoothSIdelesRep F H S ∅ :=
    sUnitsToSIdeles (K := F) H Sset ≫ eJ.inv
  have hi₁_zero : i₁ ≫ smoothSIdelesToIdeleClass F H S ∅ = 0 := by
    rw [Category.assoc, heJ_comp]; exact sUnits_sIdeles_zero Sset
  have hi₁_ker : IsLimit (KernelFork.ofι i₁ hi₁_zero) := by
    let fk {W : Rep ℤ (GalG F H)} (k : W ⟶ smoothSIdelesRep F H S ∅)
        (hk : k ≫ smoothSIdelesToIdeleClass F H S ∅ = 0) :
        KernelFork (sIdelesToIdeleClass (K := F) H Sset) :=
      KernelFork.ofι (k ≫ eJ.hom) (by rw [Category.assoc, ← heJ_comp, eJ.hom_inv_id_assoc, hk])
    refine KernelFork.IsLimit.ofι i₁ hi₁_zero (fun k hk ↦ hIdele.fIsKernel.lift (fk k hk))
      (fun k hk ↦ by
        have h := hIdele.fIsKernel.fac (fk k hk) .zero; dsimp [fk] at h
        rw [← Category.assoc, h, Category.assoc, eJ.hom_inv_id, Category.comp_id])
      (fun k hk m hm ↦ hIdele.fIsKernel.uniq (fk k hk) m (by
        rintro (_ | _)
        · dsimp [fk]; rw [← hm, Category.assoc, Category.assoc, eJ.inv_hom_id, Category.comp_id]
        · dsimp [fk]
          rw [Category.assoc, sUnits_sIdeles_zero, comp_zero, ← heJ_comp, eJ.hom_inv_id_assoc, hk]))
  -- Diagram 1: `0 → U_{H,S} → ker θ → ker θW → 0`
  let f₁ : sUnitsRep (K := F) H (S : Set (HeightOneSpectrum (𝓞 F))) ⟶ kernel d.θ :=
    kernel.lift d.θ (i₁ ≫ d.jToV)
      (by rw [Category.assoc, d.comm_J, ← Category.assoc, hi₁_zero, zero_comp])
  let g₁ : kernel d.θ ⟶ kernel d.θW :=
    kernel.lift d.θW (kernel.ι d.θ ≫ d.vToW)
      (by rw [Category.assoc, d.comm_W, kernel.condition_assoc, zero_comp])
  have hfg₁ : f₁ ≫ g₁ = 0 := equalizer.hom_ext
    (by simp only [f₁, g₁, Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc, d.jToV_comp_vToW,
      comp_zero, zero_comp])
  let L₀₁ := ShortComplex.mk f₁ g₁ hfg₁
  let L₁₁ := ShortComplex.mk d.jToV d.vToW d.jToV_comp_vToW
  let L₂₁ := ShortComplex.mk
    (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
    (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H))
    (Rep.splittingModuleIncl_comp_splittingModuleProj _ _)
  have hL₂₁ : L₂₁.ShortExact := by
    simpa only [L₂₁, Rep.splittingModuleSES_def] using
      Rep.splittingModuleSES_shortExact (ideleClassRep F H) (globalFundamentalClass F H)
  let v₀₁₁ : L₀₁ ⟶ L₁₁ :=
    { τ₁ := i₁, τ₂ := kernel.ι d.θ, τ₃ := kernel.ι d.θW
      comm₁₂ := by dsimp [L₀₁, L₁₁, f₁]; rw [kernel.lift_ι]
      comm₂₃ := by dsimp [L₀₁, L₁₁, g₁]; rw [kernel.lift_ι] }
  let v₁₂₁ : L₁₁ ⟶ L₂₁ :=
    { τ₁ := smoothSIdelesToIdeleClass F H S ∅, τ₂ := d.θ, τ₃ := d.θW
      comm₁₂ := d.comm_J.symm, comm₂₃ := d.comm_W.symm }
  have := d.epi_θ; have := d.epi_θW
  have hL₀₁ : L₀₁.ShortExact := snake_kernel_shortExact d.rowJVW_shortExact hL₂₁ v₀₁₁ v₁₂₁
    (by ext <;> simp only [ShortComplex.comp_τ₁, ShortComplex.comp_τ₂, ShortComplex.comp_τ₃,
      ShortComplex.zero_τ₁, ShortComplex.zero_τ₂, ShortComplex.zero_τ₃, v₀₁₁, v₁₂₁, hi₁_zero,
      kernel.condition]) hi₁_ker (kernelIsKernel d.θ) (kernelIsKernel d.θW)
  -- Diagram 2: `0 → ker θW → ker θB → X_{H,S} → 0`
  have := d.epi_θB
  have : Epi d.θY := by
    have : Epi (d.bToY ≫ d.θY) := by rw [d.comm_Y]; exact epi_comp _ _
    exact epi_of_epi d.bToY d.θY
  let f₂ : kernel d.θW ⟶ kernel d.θB := kernel.lift d.θB (kernel.ι d.θW ≫ d.γ)
    (by rw [Category.assoc, d.comm_γ, kernel.condition_assoc, zero_comp])
  let g₂ : kernel d.θB ⟶ degreeZeroPlacesRep F H S := kernel.lift d.θY (kernel.ι d.θB ≫ d.bToY)
    (by rw [Category.assoc, d.comm_Y, kernel.condition_assoc, zero_comp]) ≫ d.ker_θY_iso.hom
  have hfg₂ : f₂ ≫ g₂ = 0 := by
    have h0 : f₂ ≫ kernel.lift d.θY (kernel.ι d.θB ≫ d.bToY)
        (by rw [Category.assoc, d.comm_Y, kernel.condition_assoc, zero_comp]) = 0 :=
      equalizer.hom_ext (by simp only [f₂, Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc,
        d.γ_comp_bToY, comp_zero, zero_comp])
    rw [← Category.assoc, h0, zero_comp]
  let L₀₂ := ShortComplex.mk f₂ g₂ hfg₂
  let L₁₂ := ShortComplex.mk d.γ d.bToY d.γ_comp_bToY
  let L₂₂ := ShortComplex.mk (Rep.augmentationι ℤ (GalG F H)) (Rep.augmentation ℤ (GalG F H))
    (Rep.augmentationι_comp_augmentation ℤ (GalG F H))
  have hL₂₂ : L₂₂.ShortExact := by
    simpa only [L₂₂, Rep.augmentationSES_def] using Rep.augmentationSES_shortExact ℤ (GalG F H)
  let v₀₁₂ : L₀₂ ⟶ L₁₂ :=
    { τ₁ := kernel.ι d.θW, τ₂ := kernel.ι d.θB, τ₃ := d.ker_θY_iso.inv ≫ kernel.ι d.θY
      comm₁₂ := by dsimp [L₀₂, L₁₂, f₂]; rw [kernel.lift_ι]
      comm₂₃ := by dsimp [L₀₂, L₁₂, g₂]; rw [Category.assoc, d.ker_θY_iso.hom_inv_id_assoc, kernel.lift_ι] }
  let v₁₂₂ : L₁₂ ⟶ L₂₂ :=
    { τ₁ := d.θW, τ₂ := d.θB, τ₃ := d.θY, comm₁₂ := d.comm_γ.symm, comm₂₃ := d.comm_Y.symm }
  have hkerY : IsLimit (KernelFork.ofι (d.ker_θY_iso.inv ≫ kernel.ι d.θY)
      (by rw [Category.assoc, kernel.condition, comp_zero])) :=
    IsLimit.ofIsoLimit (kernelIsKernel d.θY)
      (Fork.ext d.ker_θY_iso (by dsimp; rw [d.ker_θY_iso.hom_inv_id_assoc]))
  have hL₀₂ : L₀₂.ShortExact := snake_kernel_shortExact d.rowWBY_shortExact hL₂₂ v₀₁₂ v₁₂₂
    (by ext <;> simp only [ShortComplex.comp_τ₁, ShortComplex.comp_τ₂, ShortComplex.comp_τ₃,
      ShortComplex.zero_τ₁, ShortComplex.zero_τ₂, ShortComplex.zero_τ₃, v₀₁₂, v₁₂₂,
      kernel.condition, Category.assoc, comp_zero]) (kernelIsKernel d.θW) (kernelIsKernel d.θB) hkerY
  -- Splicing `L₀₁` and `L₀₂`
  have hfg : f₁ ≫ (g₁ ≫ f₂) = 0 := by rw [← Category.assoc, hfg₁, zero_comp]
  have hgh : (g₁ ≫ f₂) ≫ g₂ = 0 := by rw [Category.assoc, hfg₂, comp_zero]
  have hex_fg : (ShortComplex.mk f₁ (g₁ ≫ f₂) hfg).Exact := by
    rw [Rep.exact_iff_function_exact]; intro x
    have hf₂_inj := (Rep.mono_iff_injective f₂).mp hL₀₂.mono_f
    have h1 := (Rep.exact_iff_function_exact L₀₁).mp hL₀₁.exact x
    dsimp [L₀₁] at h1; change f₂.hom (g₁.hom x) = 0 ↔ _
    rw [← map_zero f₂.hom, hf₂_inj.eq_iff]; exact h1
  have hex_gh : (ShortComplex.mk (g₁ ≫ f₂) g₂ hgh).Exact := by
    rw [Rep.exact_iff_function_exact]; intro x
    have hg₁_surj := (Rep.epi_iff_surjective g₁).mp hL₀₁.epi_g
    have h2 := (Rep.exact_iff_function_exact L₀₂).mp hL₀₂.exact x
    dsimp [L₀₂] at h2; change g₂.hom x = 0 ↔ ∃ y, f₂.hom (g₁.hom y) = x; rw [h2]
    exact ⟨fun ⟨w, hw⟩ ↦ let ⟨y, hy⟩ := hg₁_surj w; ⟨y, hy ▸ hw⟩, fun ⟨y, hy⟩ ↦ ⟨g₁.hom y, hy⟩⟩
  have : Module.Finite ℤ (sUnitsRep (K := F) H Sset).V := moduleFinite_sUnitsRep (K := F) (L := H) Sset
  have : Module.Finite ℤ (kernel d.θW).V := by
    have := d.fg_ker_θB
    exact Module.Finite.of_injective f₂.hom.toLinearMap ((Rep.mono_iff_injective f₂).mp hL₀₂.mono_f)
  have hfg_A : Module.Finite ℤ (kernel d.θ).V := by
    have hmap : (⊤ : Submodule ℤ (kernel d.θ).V).map g₁.hom.toLinearMap = ⊤ := by
      rw [Submodule.map_top]; exact LinearMap.range_eq_top.mpr ((Rep.epi_iff_surjective g₁).mp hL₀₁.epi_g)
    have hker : (⊤ : Submodule ℤ (kernel d.θ).V) ⊓ LinearMap.ker g₁.hom.toLinearMap =
        (⊤ : Submodule ℤ (sUnitsRep (K := F) H Sset).V).map f₁.hom.toLinearMap := by
      ext x
      have h1 := (Rep.exact_iff_function_exact L₀₁).mp hL₀₁.exact x
      dsimp [L₀₁] at h1
      exact ⟨fun ⟨_, hx⟩ ↦ let ⟨y, hy⟩ := h1.mp hx; ⟨y, trivial, hy⟩,
        fun ⟨y, _, hy⟩ ↦ ⟨trivial, h1.mpr ⟨y, hy⟩⟩⟩
    exact ⟨Submodule.fg_of_fg_map_of_fg_inf_ker g₁.hom.toLinearMap
      (by rw [hmap]; exact Module.Finite.fg_top)
      (by rw [hker]; exact (Module.Finite.fg_top (R := ℤ)).map f₁.hom.toLinearMap)⟩
  have hct_A : ∀ (U : Subgroup (GalG F H)) [Fintype U] (n : ℤ),
      IsZero (tateCohomology (Rep.res U.subtype (kernel d.θ)) n) := by
    intro U _ n
    have hV : (ShortComplex.kernelSequence d.θ).ShortExact :=
      ShortComplex.ShortExact.mk'
        (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel d.θ))
        (inferInstance : Mono (kernel.ι d.θ)) d.epi_θ
    exact TauCeti.TateCohomology.isZero_X₁_of_isZero_X₃_of_isZero_X₂ (rep_res_shortExact U hV)
      (n - 1) n (sub_add_cancel n 1)
      (isZero_tateCohomology_res_globalSplittingModule F H U (n - 1)) (d.ct_V U n)
  exact ⟨{
    A := kernel d.θ, B := kernel d.θB, f := f₁, g := g₁ ≫ f₂, h := g₂
    fg_zero := hfg, gh_zero := hgh, mono_f := hL₀₁.mono_f, exact_fg := hex_fg
    exact_gh := hex_gh, epi_h := hL₀₂.epi_g, fg_A := hfg_A, fg_B := d.fg_ker_θB
    ct_A := hct_A, proj_B := d.proj_ker_θB
  }⟩

end General

/-- Specialization of `exists_tateSequence` to `DKSData` (where `H / F` is unramified outside `ℓ`,
so any `S` containing the primes above `ℓ` automatically has `S_ram' = ∅`). -/
theorem exists_tateSequence_of_DKSData (ℓ : ℕ) [Fact ℓ.Prime]
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]
    (d : DKSData ℓ F H) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS_ℓ : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → v ∈ S)
    (hCl : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set _))) = ⊤) :
    Nonempty (TateSequence F H S) :=
  exists_tateSequence F H S (fun v hv ↦ d.hram v (mt (hS_ℓ v) hv)) hCl

end Lib.BrumerStark.RitterWeiss
