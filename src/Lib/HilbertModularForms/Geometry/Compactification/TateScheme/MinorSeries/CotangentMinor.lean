module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.MinorSeries.CotangentChartPullback
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import Mathlib.Tactic.Lemma

/-!
# Cotangent Surjectivity and Minor Generation at a Local Stalk

Proves stalk generation for transported Hodge minors:
1. `cotangentPullbackD_span_of_surjective`: if `π_alg : MvPolynomial ι R₀ →+* Γ(A_V, U_V)` is a
   surjective affine-chart presentation over `Spec (.of R₀)` (supplied by
   `LineBundle.IsProjEmbedding.exists_affine_chart`), then the pulled-back differentials of the
   coordinate generators `π_alg (MvPolynomial.X j)` span `Γ(cotangentAtZero B, ⊤)` over any
   base-change `Spec (.of R') ⟶ Spec (.of R₀)`.
2. `nonvanishingLocus_detPullbackIso_of_isBasis`: if `w : Fin g → Γ(cotangentAtZero B, ⊤)` is a
   basis over a local ring `R'`, then the top exterior wedge `detPullbackIso R' B g` applied to
   `w` generates `hodgeLine R' B g` everywhere on `Spec (.of R')`.
3. `exists_minor_generates_at_localPoint` and `exists_rmHodge_minor_generates_at_stalk`: extracts an
   injective `g`-tuple `S : Fin g → ι` whose transported chart Hodge minor generates
   `(ι^* rmHodgeLine X)` at a local stalk `η` (in particular `η_{(p)} ∈ U_formal`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
  MonoidalCategory Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.PointFn
open scoped Classical nonZeroDivisors TensorProduct

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section SpanningAndBasis

/-- A morphism `Spec (.of R') ⟶ S` from a local ring lands in any open containing the image of
its closed point. -/
lemma landsIn_specLocalRing_of_closedPoint {R' : Type} [CommRing R'] [IsLocalRing R']
    {S : Scheme.{0}} (q : Spec (.of R') ⟶ S) {W : S.Opens}
    (hW : q (IsLocalRing.closedPoint R') ∈ W) : New.LandsIn q W := fun x _ ↦
  ((PrimeSpectrum.le_iff_specializes _ _).mp
    (IsLocalRing.le_maximalIdeal (x : PrimeSpectrum R').isPrime.ne_top)).mem_open
    (q ⁻¹ᵁ W).isOpen hW

/-- Surjectivity of `π_alg : MvPolynomial ι R₀ →+* Γ(A, U)` implies the pulled-back differentials
of the generators `π_alg (X j)` span `Γ(cotangentAtZero B, ⊤)` over `R'`. -/
theorem cotangentPullbackD_span_of_surjective {R₀ R' ι : Type} [CommRing R₀] [CommRing R']
    (A : AbelianScheme (Spec (.of R₀))) (U : A.toScheme.affineOpens)
    (π_alg : MvPolynomial ι R₀ →+* Γ(A.toScheme, U.val)) (hπ_surj : Function.Surjective π_alg)
    (hπ_base : Spec.map (CommRingCat.ofHom (π_alg.comp MvPolynomial.C)) =
      U.property.fromSpec ≫ A.toOver.hom)
    (φ : Spec (.of R') ⟶ Spec (.of R₀)) (hV : New.LandsIn φ (A.zeroSection ⁻¹ᵁ U.val))
    (B : AbelianScheme (Spec (.of R'))) (p_φ : B.toScheme ⟶ A.toScheme)
    (H : IsPullback p_φ B.toOver.hom A.toOver.hom φ)
    (hz : B.zeroSection ≫ p_φ = φ ≫ A.zeroSection) :
    let _ : B.toScheme.Over (Spec (.of R')) := ⟨B.toOver.hom⟩
    let hB_top : B.zeroSection ⁻¹ᵁ (p_φ ⁻¹ᵁ U.val) = ⊤ :=
      (landsIn_iff_preimage_eq_top_gen B.zeroSection (p_φ ⁻¹ᵁ U.val)).mp
        (by rwa [New.landsIn_preimage, hz, ← New.landsIn_preimage])
    let _ : Module R' Γ(((Scheme.Modules.pullback B.zeroSection).obj
        (B.toScheme.relativeDifferentials R')), ⊤) :=
      Scheme.Modules.globalSectionsBaseModule R' (Spec (.of R')) _
    Submodule.span R' (Set.range fun j : ι ↦
      ((Scheme.Modules.pullback B.zeroSection).obj
        (B.toScheme.relativeDifferentials R')).presheaf.map (eqToHom hB_top.symm).op
        (B.zeroSection.pullbackSections (B.toScheme.relativeDifferentials R') (p_φ ⁻¹ᵁ U.val)
          ((B.toScheme.universalDerivation R').d (X := op (p_φ ⁻¹ᵁ U.val))
            (p_φ.app U.val (π_alg (MvPolynomial.X j)))))) = ⊤ := by
  intro _ hB_top _
  let _ : A.toScheme.Over (Spec (.of R₀)) := ⟨A.toOver.hom⟩
  let _ : B.toScheme.Over (Spec (.of R')) := ⟨B.toOver.hom⟩
  let _ : Algebra R₀ R' := (Spec.preimage φ).hom.toAlgebra
  have _ : IsAffineHom φ := inferInstance
  have _ : IsAffineHom p_φ := MorphismProperty.of_isPullback H.flip inferInstance
  let U_B : B.toScheme.affineOpens := ⟨p_φ ⁻¹ᵁ U.val, U.property.preimage p_φ⟩
  let T : (Spec (.of R')).affineOpens := ⟨⊤, isAffineOpen_top (Spec (.of R'))⟩
  let _ : Algebra R₀ Γ(A.toScheme, U.val) :=
    ((A.toScheme.baseRingToStructurePresheaf R₀).app (op U.val)).hom.toAlgebra
  let _ : Algebra R' Γ(B.toScheme, U_B.val) :=
    ((B.toScheme.baseRingToStructurePresheaf R').app (op U_B.val)).hom.toAlgebra
  let _ : Algebra Γ(A.toScheme, U.val) Γ(B.toScheme, U_B.val) := (p_φ.app U.val).hom.toAlgebra
  let _ : Algebra R₀ Γ(B.toScheme, U_B.val) :=
    ((p_φ.app U.val).hom.comp (algebraMap R₀ Γ(A.toScheme, U.val))).toAlgebra
  have _ : IsScalarTower R₀ Γ(A.toScheme, U.val) Γ(B.toScheme, U_B.val) := .of_algebraMap_eq' rfl
  have _ : IsScalarTower R₀ R' Γ(B.toScheme, U_B.val) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app p_φ U.val
      (isPullback_of_spec_gen H).toCommSq
  have _ : Algebra.IsPushout R₀ R' Γ(A.toScheme, U.val) Γ(B.toScheme, U_B.val) :=
    Scheme.algebraIsPushout_baseRingToStructurePresheaf_of_isAffineOpen (isPullback_of_spec_gen H)
      U.property
  have h_alg : ∀ r : R₀, algebraMap R₀ Γ(A.toScheme, U.val) r = π_alg (MvPolynomial.C r) := by
    have hsp : Spec.map ((A.toScheme.baseRingToStructurePresheaf R₀).app (op U.val)) =
        U.property.fromSpec ≫ A.toOver.hom := by
      have htop : (isAffineOpen_top (Spec (.of R₀))).fromSpec =
          Spec.map (Scheme.ΓSpecIso (.of R₀)).inv := by
        erw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
      rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, Spec.map_comp, ← htop]
      exact IsAffineOpen.SpecMap_appLE_fromSpec (A.toScheme ↘ Spec (.of R₀))
        (isAffineOpen_top (Spec (.of R₀))) U.property le_top
    have heq : (A.toScheme.baseRingToStructurePresheaf R₀).app (op U.val) =
        CommRingCat.ofHom (π_alg.comp MvPolynomial.C) :=
      Spec.map_inj.mp (hsp.trans hπ_base.symm)
    intro r
    exact ConcreteCategory.congr_hom heq r
  let x : ι → Γ(A.toScheme, U.val) := fun j ↦ π_alg (MvPolynomial.X j)
  let S_alg := Submodule.span Γ(A.toScheme, U.val)
    (Set.range fun j : ι ↦ KaehlerDifferential.D R₀ Γ(A.toScheme, U.val) (x j))
  have hS_alg : S_alg = ⊤ := by
    rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    obtain ⟨P, rfl⟩ := hπ_surj b
    refine MvPolynomial.induction_on
      (motive := fun P ↦ KaehlerDifferential.D R₀ Γ(A.toScheme, U.val) (π_alg P) ∈ S_alg) P
      (fun r ↦ by
        rw [← h_alg r, Derivation.map_algebraMap]
        exact zero_mem _)
      (fun p q hp hq ↦ by
        rw [map_add, map_add]
        exact add_mem hp hq)
      (fun p j hp ↦ by
        rw [map_mul, Derivation.leibniz]
        exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
          (Submodule.smul_mem _ _ hp))
  let S_K := Submodule.span Γ(B.toScheme, U_B.val) (Set.range fun j : ι ↦
    KaehlerDifferential.D R' Γ(B.toScheme, U_B.val) (p_φ.app U.val (x j)))
  have hS_K : S_K = ⊤ := by
    rw [eq_top_iff]
    intro ω _
    let e_K := KaehlerDifferential.tensorKaehlerEquiv R₀ R' Γ(A.toScheme, U.val) Γ(B.toScheme, U_B.val)
    rw [← e_K.apply_symm_apply ω]
    refine TensorProduct.inductionOn (motive := fun z ↦ e_K z ∈ S_K) (e_K.symm ω)
      (fun r y ↦ ?_) fun x₁ x₂ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    have hy : y ∈ S_alg := by rw [hS_alg]; trivial
    revert r
    refine Submodule.span_induction (p := fun y _ ↦ ∀ r : Γ(B.toScheme, U_B.val),
        e_K (r ⊗ₜ[Γ(A.toScheme, U.val)] y) ∈ S_K) ?_ (fun _ ↦ by simp)
      (fun y₁ y₂ _ _ h₁ h₂ r ↦ by rw [TensorProduct.tmul_add, map_add]; exact add_mem (h₁ r) (h₂ r))
      (fun a y _ hy r ↦ by rw [TensorProduct.tmul_smul]; exact hy _) hy
    rintro _ ⟨j, rfl⟩ r
    rw [KaehlerDifferential.tensorKaehlerEquiv_tmul_D]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨j, rfl⟩)
  let _ : Algebra Γ(B.toScheme, U_B.val) Γ(Spec (.of R'), T.val) :=
    (B.zeroSection.appLE U_B.val T.val hB_top.ge).hom.toAlgebra
  let e_B := pullbackRelativeDifferentialsSectionsEquiv R' B.zeroSection U_B T hB_top.ge
  let M_cot := (Scheme.Modules.pullback B.zeroSection).obj (B.toScheme.relativeDifferentials R')
  let S_top := Submodule.span R' (Set.range fun j : ι ↦
    M_cot.presheaf.map (eqToHom hB_top.symm).op
      (B.zeroSection.pullbackSections (B.toScheme.relativeDifferentials R') (p_φ ⁻¹ᵁ U.val)
        ((B.toScheme.universalDerivation R').d (X := op (p_φ ⁻¹ᵁ U.val)) (p_φ.app U.val (x j)))))
  rw [eq_top_iff]
  intro ω _
  rw [← e_B.apply_symm_apply ω]
  refine TensorProduct.inductionOn (motive := fun z ↦ e_B z ∈ S_top) (e_B.symm ω)
    (fun c y ↦ ?_) fun x₁ x₂ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  have hy : y ∈ S_K := by rw [hS_K]; trivial
  revert c
  refine Submodule.span_induction (p := fun y _ ↦ ∀ c : Γ(Spec (.of R'), T.val),
      e_B (c ⊗ₜ[Γ(B.toScheme, U_B.val)] y) ∈ S_top) ?_ (fun _ ↦ by simp)
    (fun y₁ y₂ _ _ h₁ h₂ c ↦ by rw [TensorProduct.tmul_add, map_add]; exact add_mem (h₁ c) (h₂ c))
    (fun r y _ hy c ↦ by rw [TensorProduct.tmul_smul]; exact hy _) hy
  rintro _ ⟨j, rfl⟩ c
  let c₀ : R' := (Scheme.ΓSpecIso (.of R')).hom c
  have hc : c = Scheme.Modules.baseRingToGlobalSections R' (Spec (.of R')) c₀ •
      (1 : Γ(Spec (.of R'), T.val)) := by
    rw [smul_eq_mul, mul_one, Scheme.Modules.baseRingToGlobalSections_Spec_apply]
    change c = (Scheme.ΓSpecIso (.of R')).inv c₀
    exact (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of R')) c).symm
  rw [hc, ← TensorProduct.smul_tmul', e_B.map_smul, ← Scheme.Modules.base_smul_globalSections]
  refine Submodule.smul_mem _ c₀ ?_
  have het := pullbackRelativeDifferentialsSectionsEquiv_tmul_D R' B.zeroSection U_B T hB_top.ge 1
    (p_φ.app U.val (x j))
  change e_B (1 ⊗ₜ[Γ(B.toScheme, U_B.val)]
      KaehlerDifferential.D R' Γ(B.toScheme, U_B.val) (p_φ.app U.val (x j))) = _ at het
  rw [het, one_smul]
  have heq : B.zeroSection.pullbackSectionsLE (B.toScheme.relativeDifferentials R') U_B.val T.val
        hB_top.ge ((B.toScheme.universalDerivation R').d (X := op U_B.val) (p_φ.app U.val (x j))) =
      M_cot.presheaf.map (eqToHom hB_top.symm).op
        (B.zeroSection.pullbackSections (B.toScheme.relativeDifferentials R') (p_φ ⁻¹ᵁ U.val)
          ((B.toScheme.universalDerivation R').d (X := op (p_φ ⁻¹ᵁ U.val))
            (p_φ.app U.val (x j)))) := by
    erw [Scheme.Hom.pullbackSectionsLE_apply]; rfl
  rw [heq]
  exact Submodule.subset_span ⟨j, rfl⟩

/-- If `w : Fin g → Γ(cotangentAtZero B, ⊤)` is an `R'`-basis over a local ring `R'`, then the top
exterior wedge `(detPullbackIso R' B g).hom.app ⊤ (exteriorPowerMk ... w)` generates
`(hodgeLine R' B g)` on all of `Spec (.of R')`. -/
theorem nonvanishingLocus_detPullbackIso_of_isBasis {R' : Type} [CommRing R']
    (B : AbelianScheme (Spec (.of R'))) (g : ℕ) [SmoothOfRelativeDimension g B.toOver.hom]
    (w : Fin g → Γ(letI : B.toScheme.Over (Spec (.of R')) := ⟨B.toOver.hom⟩
      (Scheme.Modules.pullback B.zeroSection).obj (B.toScheme.relativeDifferentials R'), ⊤))
    (hli : letI : B.toScheme.Over (Spec (.of R')) := ⟨B.toOver.hom⟩
      letI : Module R' Γ((Scheme.Modules.pullback B.zeroSection).obj
        (B.toScheme.relativeDifferentials R'), ⊤) :=
        Scheme.Modules.globalSectionsBaseModule R' (Spec (.of R')) _
      LinearIndependent R' w)
    (hspan : letI : B.toScheme.Over (Spec (.of R')) := ⟨B.toOver.hom⟩
      letI : Module R' Γ((Scheme.Modules.pullback B.zeroSection).obj
        (B.toScheme.relativeDifferentials R'), ⊤) :=
        Scheme.Modules.globalSectionsBaseModule R' (Spec (.of R')) _
      Submodule.span R' (Set.range w) = ⊤) :
    letI : B.toScheme.Over (Spec (.of R')) := ⟨B.toOver.hom⟩
    (hodgeLine R' B g).obj.nonvanishingLocus
      (Scheme.Modules.Hom.app (detPullbackIso R' B g).hom ⊤
        (((Scheme.Modules.pullback B.zeroSection).obj
            (B.toScheme.relativeDifferentials R')).exteriorPowerMk
          (R := (Spec (.of R')).sheaf) (op ⊤) w)) = ⊤ := by
  let _ : B.toScheme.Over (Spec (.of R')) := ⟨B.toOver.hom⟩
  let M := (Scheme.Modules.pullback B.zeroSection).obj (B.toScheme.relativeDifferentials R')
  let _ : Module R' Γ(M, ⊤) := Scheme.Modules.globalSectionsBaseModule R' (Spec (.of R')) M
  let _ : M.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pullback B.zeroSection (B.toScheme.relativeDifferentials R')
  let e_M : Γ(M, ⊤) ≃ₗ[R'] (moduleSpecΓFunctor (R := .of R')).obj M :=
    Scheme.Modules.globalSectionsModuleSpecΓLinearEquiv M
  let m : Fin g → (moduleSpecΓFunctor (R := .of R')).obj M := fun k ↦ e_M (w k)
  let b₀ : Module.Basis (Fin g) R' ((moduleSpecΓFunctor (R := .of R')).obj M) :=
    Module.Basis.mk (hli.map' e_M.toLinearMap e_M.ker)
      (by
        change ⊤ ≤ Submodule.span R' (Set.range (e_M.toLinearMap ∘ w))
        rw [Set.range_comp, ← Submodule.map_span, hspan, Submodule.map_top,
          LinearMap.range_eq_top.mpr e_M.surjective])
  let _ : Unique (Set.powersetCard (Fin g) g) :=
    ⟨⟨⟨Finset.univ, Finset.card_fin g⟩⟩, fun t ↦ Subtype.ext (Finset.eq_univ_of_card t.val (by simp))⟩
  let b_ext := b₀.exteriorPower g
  let u₀ : Set.powersetCard (Fin g) g := ⟨Finset.univ, Finset.card_fin g⟩
  let e_ext_lin : (⋀[R']^g ((moduleSpecΓFunctor (R := .of R')).obj M)) ≃ₗ[R'] R' :=
    b_ext.repr.trans (Finsupp.uniqueLinearEquiv R' R' u₀)
  let M₀ : ModuleCat ↑(CommRingCat.of R') := (moduleSpecΓFunctor (R := .of R')).obj M
  let unit_S : (Spec (.of R')).Modules := 𝟙_ (Spec (.of R')).Modules
  let _ : Module R' Γ(unit_S, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule R' (Spec (.of R')) unit_S
  let f_unit : R' ≃ₗ[R'] Γ(unit_S, ⊤) :=
    { toFun := fun r ↦ Scheme.Modules.baseRingToGlobalSections R' (Spec (.of R')) r
      invFun := fun s ↦ (Scheme.ΓSpecIso (.of R')).hom s
      left_inv := fun r ↦ by
        dsimp only
        rw [Scheme.Modules.baseRingToGlobalSections_Spec_apply]
        exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of R')) r
      right_inv := fun s ↦ by
        dsimp only
        rw [Scheme.Modules.baseRingToGlobalSections_Spec_apply]
        exact Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of R')) s
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun c r ↦ by
        rw [RingHom.id_apply, smul_eq_mul, map_mul]
        erw [Scheme.Modules.base_smul_globalSections R' (Spec (.of R')) unit_S c]
        rfl }
  let e_1 : Γ(unit_S, ⊤) ≃ₗ[R'] (moduleSpecΓFunctor (R := .of R')).obj unit_S :=
    Scheme.Modules.globalSectionsModuleSpecΓLinearEquiv unit_S
  let U₁ : ModuleCat ↑(CommRingCat.of R') := (moduleSpecΓFunctor (R := .of R')).obj unit_S
  let e_ext : ModuleCat.exteriorPower M₀ g ≅ U₁ :=
    (e_ext_lin.trans (f_unit.trans e_1)).toModuleIso
  let e_counit : tilde M₀ ≅ M :=
    @asIso _ _ _ _ M.fromTildeΓ (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M)
  have h_iso_unit : IsIso unit_S.fromTildeΓ :=
    inferInstanceAs (IsIso (Scheme.Modules.fromTildeΓ (SheafOfModules.unit (Spec (.of R')).ringCatSheaf)))
  let e_counit_1 : tilde U₁ ≅ unit_S := @asIso _ _ _ _ unit_S.fromTildeΓ h_iso_unit
  let Φ : (hodgeLine R' B g).obj ≅ unit_S :=
    (detPullbackIso R' B g).symm ≪≫
      (SheafOfModules.exteriorPower (Spec (.of R')).sheaf g).mapIso e_counit.symm ≪≫
      (tildeExteriorPowerIso g M₀).symm ≪≫
      (tilde.functor (.of R')).mapIso e_ext ≪≫
      e_counit_1
  have hΦ_app : Scheme.Modules.Hom.app Φ.hom ⊤
      (Scheme.Modules.Hom.app (detPullbackIso R' B g).hom ⊤
        (M.exteriorPowerMk (R := (Spec (.of R')).sheaf) (op ⊤) w)) =
      (1 : Γ(Spec (.of R'), ⊤)) := by
    have h1 : Scheme.Modules.Hom.app (detPullbackIso R' B g).inv ⊤
        (Scheme.Modules.Hom.app (detPullbackIso R' B g).hom ⊤
          (M.exteriorPowerMk (R := (Spec (.of R')).sheaf) (op ⊤) w)) =
        M.exteriorPowerMk (R := (Spec (.of R')).sheaf) (op ⊤) w := by
      erw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
        (detPullbackIso R' B g).hom_inv_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    have hw_eq : w = fun k ↦ e_counit.hom.val.app (.op ⊤) (tilde.toOpen M₀ ⊤ (m k)) := by
      funext k
      have hm_top : M.fromTildeΓ.val.app (.op ⊤) (tilde.toOpen M₀ ⊤ (m k)) = m k :=
        Scheme.Modules.fromTildeΓ_val_app_toOpen_top M (m k)
      have hnat := e_counit.hom.moduleSpecΓAddEquiv_naturality (tilde.toOpen M₀ ⊤ (m k))
      rw [Scheme.Modules.moduleSpecΓAddEquiv_toOpen_top] at hnat
      have hmap : (moduleSpecΓFunctor (R := .of R')).map e_counit.hom (tilde.toOpen M₀ ⊤ (m k)) =
          m k := hm_top
      rw [hmap] at hnat
      have he_m : e_M.symm (m k) = w k := e_M.symm_apply_apply (w k)
      dsimp only [e_M] at he_m
      rw [Scheme.Modules.globalSectionsModuleSpecΓLinearEquiv_symm_apply] at he_m
      exact he_m.symm.trans hnat
    have h2 : Scheme.Modules.Hom.app
        ((SheafOfModules.exteriorPower (Spec (.of R')).sheaf g).map e_counit.inv) ⊤
        (M.exteriorPowerMk (R := (Spec (.of R')).sheaf) (op ⊤) w) =
        (tilde M₀).exteriorPowerMk (R := (Spec (.of R')).sheaf) (op ⊤)
          (fun k ↦ tilde.toOpen M₀ ⊤ (m k)) := by
      have hmk : M.exteriorPowerMk (R := (Spec (.of R')).sheaf) (op ⊤) w =
          ((SheafOfModules.exteriorPower (Spec (.of R')).sheaf g).map e_counit.hom).val.app (.op ⊤)
            ((tilde M₀).exteriorPowerMk (R := (Spec (.of R')).sheaf) (op ⊤)
              (fun k ↦ tilde.toOpen M₀ ⊤ (m k))) := by
        conv_lhs => rw [hw_eq]
        exact (SheafOfModules.exteriorPower_map_val_app_mk (R := (Spec (.of R')).sheaf) g
          e_counit.hom (op ⊤) (fun k ↦ tilde.toOpen M₀ ⊤ (m k))).symm
      rw [hmk]
      have hcomp_val :
          (((SheafOfModules.exteriorPower (Spec (.of R')).sheaf g).map e_counit.hom).val ≫
            ((SheafOfModules.exteriorPower (Spec (.of R')).sheaf g).map e_counit.inv).val) = 𝟙 _ := by
        have hcomp :
            ((SheafOfModules.exteriorPower (Spec (.of R')).sheaf g).map e_counit.hom) ≫
              ((SheafOfModules.exteriorPower (Spec (.of R')).sheaf g).map e_counit.inv) = 𝟙 _ :=
          ((SheafOfModules.exteriorPower (Spec (.of R')).sheaf g).mapIso e_counit).hom_inv_id
        exact congrArg (·.val) hcomp
      change ((SheafOfModules.exteriorPower (Spec (.of R')).sheaf g).map e_counit.inv).val.app
        (.op ⊤) _ = _
      erw [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app, hcomp_val]
      rfl
    have h3 : Scheme.Modules.Hom.app (tildeExteriorPowerIso g M₀).inv ⊤
        ((tilde M₀).exteriorPowerMk (R := (Spec (.of R')).sheaf) (op ⊤)
          (fun k ↦ tilde.toOpen M₀ ⊤ (m k))) =
        tilde.toOpen (M₀.exteriorPower g) ⊤ (ModuleCat.exteriorPower.mk m) :=
      tildeExteriorPowerIso_inv_toOpen_mk g M₀ ⊤ m
    have h_ext_one : e_ext.hom (ModuleCat.exteriorPower.mk m) =
        e_1 (1 : Γ(Spec (.of R'), ⊤)) := by
      have hu₀ : Set.powersetCard.ofFinEmbEquiv.symm u₀ = RelEmbedding.refl (· ≤ ·) := by
        rw [Equiv.symm_apply_eq]; ext k; simp [u₀, Set.powersetCard.ofFinEmbEquiv_apply]
      have hm_b₀ : (m : Fin g → M₀) = (b₀ : Fin g → M₀) := by
        funext k; dsimp only [b₀]; rw [Module.Basis.coe_mk]; rfl
      have hmk_b : ModuleCat.exteriorPower.mk m = b_ext u₀ := by
        rw [hm_b₀]
        change exteriorPower.ιMulti R' g b₀ = _
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, hu₀]
        rfl
      change e_1 (f_unit (e_ext_lin (ModuleCat.exteriorPower.mk m))) = _
      rw [hmk_b]
      have h1_eq : e_ext_lin (b_ext u₀) = (1 : R') := by
        dsimp only [e_ext_lin]
        rw [LinearEquiv.trans_apply, b_ext.repr_self, Finsupp.uniqueLinearEquiv_apply,
          Finsupp.single_apply, ite_eq_left (Subsingleton.elim _ _)]
      rw [h1_eq]
      exact congrArg e_1 (map_one (Scheme.Modules.baseRingToGlobalSections R' (Spec (.of R'))))
    have h4 : Scheme.Modules.Hom.app ((tilde.functor (.of R')).map e_ext.hom) ⊤
        (tilde.toOpen (M₀.exteriorPower g) ⊤ (ModuleCat.exteriorPower.mk m)) =
        tilde.toOpen U₁ ⊤ (e_1 (1 : Γ(Spec (.of R'), ⊤))) := by
      change ((tilde.map e_ext.hom).val.app (.op ⊤))
        (tilde.toOpen (M₀.exteriorPower g) ⊤ (ModuleCat.exteriorPower.mk m)) = _
      rw [tilde_map_val_app_toOpen, h_ext_one]
    have h5 : Scheme.Modules.Hom.app e_counit_1.hom ⊤
        (tilde.toOpen U₁ ⊤ (e_1 (1 : Γ(Spec (.of R'), ⊤)))) = (1 : Γ(Spec (.of R'), ⊤)) := by
      have hm := Scheme.Modules.fromTildeΓ_val_app_toOpen_top unit_S
        (e_1 (1 : Γ(Spec (.of R'), ⊤)))
      have hnat := e_counit_1.hom.moduleSpecΓAddEquiv_naturality
        (tilde.toOpen U₁ ⊤ (e_1 (1 : Γ(Spec (.of R'), ⊤))))
      rw [Scheme.Modules.moduleSpecΓAddEquiv_toOpen_top] at hnat
      have hmap : (moduleSpecΓFunctor (R := .of R')).map e_counit_1.hom
          (tilde.toOpen U₁ ⊤ (e_1 (1 : Γ(Spec (.of R'), ⊤)))) =
          e_1 (1 : Γ(Spec (.of R'), ⊤)) := hm
      rw [hmap] at hnat
      have he1 := e_1.symm_apply_apply (1 : Γ(Spec (.of R'), ⊤))
      dsimp only [e_1] at he1
      rw [Scheme.Modules.globalSectionsModuleSpecΓLinearEquiv_symm_apply] at he1
      exact hnat.symm.trans he1
    have happ : ∀ {M₁ M₂ M₃ : (Spec (.of R')).Modules} (α : M₁ ⟶ M₂) (β : M₂ ⟶ M₃)
        (s : Γ(M₁, ⊤)), Scheme.Modules.Hom.app (α ≫ β) ⊤ s =
        Scheme.Modules.Hom.app β ⊤ (Scheme.Modules.Hom.app α ⊤ s) := fun _ _ _ ↦ rfl
    have hΦ_hom : Φ.hom =
        (detPullbackIso R' B g).inv ≫
          ((SheafOfModules.exteriorPower (Spec (.of R')).sheaf g).map e_counit.inv) ≫
            (tildeExteriorPowerIso g M₀).inv ≫
              ((tilde.functor (.of R')).map e_ext.hom) ≫ e_counit_1.hom := rfl
    rw [hΦ_hom]
    erw [happ, h1, happ, h2, happ, h3, happ, h4, h5]
  rw [← Scheme.Modules.nonvanishingLocus_hom_app Φ _, hΦ_app]
  erw [Scheme.Modules.nonvanishingLocus_unit, Scheme.basicOpen_one]

end SpanningAndBasis

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme