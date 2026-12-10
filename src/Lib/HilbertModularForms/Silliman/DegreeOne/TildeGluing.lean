module

public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType

/-!
# General Gluing Bijectivity Helpers for Associated Sheaves (`g = 1`)

Constructs:
1. `bijective_app_of_le_of_isAffineOpen`: extends bijectivity of a morphism of quasi-coherent
   modules from an affine open `U₀` to every open `V ≤ U₀`.
2. `bijective_of_comp_isLocalizedModule` and `bijective_app_tilde_of_isLocalizedModule`:
   deduces sectionwise bijectivity on `PrimeSpectrum.basicOpen u` from `IsLocalizedModule`.
3. `isFiniteType_tilde_of_finite`: finite `R₀`-modules give finite-type `tilde M`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
  TopologicalSpace

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section GeneralTildeGluing

theorem bijective_app_of_le_of_isAffineOpen {X : Scheme.{0}} {N M : X.Modules}
    [N.IsQuasicoherent] [M.IsQuasicoherent] (φ : N ⟶ M) {U₀ : X.Opens}
    (hU₀ : IsAffineOpen U₀) (hbij : Function.Bijective (φ.app U₀)) :
    ∀ V : X.Opens, V ≤ U₀ → Function.Bijective (φ.app V) := by
  have hW : ∀ W : X.Opens, IsAffineOpen W → W ≤ U₀ → Function.Bijective (φ.app W) :=
    fun W hWa hWU ↦ φ.bijective_app_of_le hU₀ hWa hWU hbij
  have hcov (U' : X.Opens) :
      U' ≤ ⨆ W : {W : X.Opens // IsAffineOpen W ∧ W ≤ U'}, W.1 := fun x hx ↦ by
    obtain ⟨_, ⟨W, hWa, rfl⟩, hxW, hWU'⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx U'.isOpen
    exact Opens.mem_iSup.mpr ⟨⟨W, hWa, hWU'⟩, hxW⟩
  have hinj (U' : X.Opens) (hU' : U' ≤ U₀) : Function.Injective (φ.app U') := by
    intro s₁ s₂ hs
    refine TopCat.Sheaf.eq_of_locally_eq' (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
      (fun W : {W : X.Opens // IsAffineOpen W ∧ W ≤ U'} ↦ W.1) U'
      (fun W ↦ homOfLE W.2.2) (hcov U') s₁ s₂ fun W ↦ ?_
    apply (hW W.1 W.2.1 (W.2.2.trans hU')).1
    have h1 := NatTrans.naturality_apply φ.mapPresheaf (homOfLE W.2.2).op s₁
    have h2 := NatTrans.naturality_apply φ.mapPresheaf (homOfLE W.2.2).op s₂
    change φ.app W.1 (N.presheaf.map (homOfLE W.2.2).op s₁) =
      M.presheaf.map (homOfLE W.2.2).op (φ.app U' s₁) at h1
    change φ.app W.1 (N.presheaf.map (homOfLE W.2.2).op s₂) =
      M.presheaf.map (homOfLE W.2.2).op (φ.app U' s₂) at h2
    change φ.app W.1 (N.presheaf.map (homOfLE W.2.2).op s₁) =
      φ.app W.1 (N.presheaf.map (homOfLE W.2.2).op s₂)
    rw [h1, h2, hs]
  intro V hV
  refine ⟨hinj V hV, fun t ↦ ?_⟩
  let ι := {W : X.Opens // IsAffineOpen W ∧ W ≤ V}
  let s (W : ι) : Γ(N, W.1) :=
    (Equiv.ofBijective _ (hW W.1 W.2.1 (W.2.2.trans hV))).symm (M.presheaf.map (homOfLE W.2.2).op t)
  have hs_compat (W₁ W₂ : ι) :
      N.presheaf.map (homOfLE inf_le_left : W₁.1 ⊓ W₂.1 ⟶ W₁.1).op (s W₁) =
        N.presheaf.map (homOfLE inf_le_right : W₁.1 ⊓ W₂.1 ⟶ W₂.1).op (s W₂) := by
    apply hinj (W₁.1 ⊓ W₂.1) (inf_le_left.trans (W₁.2.2.trans hV))
    have h1 := NatTrans.naturality_apply φ.mapPresheaf
      (homOfLE inf_le_left : W₁.1 ⊓ W₂.1 ⟶ W₁.1).op (s W₁)
    have h2 := NatTrans.naturality_apply φ.mapPresheaf
      (homOfLE inf_le_right : W₁.1 ⊓ W₂.1 ⟶ W₂.1).op (s W₂)
    change φ.app (W₁.1 ⊓ W₂.1) (N.presheaf.map (homOfLE inf_le_left).op (s W₁)) =
      M.presheaf.map (homOfLE inf_le_left).op (φ.app W₁.1 (s W₁)) at h1
    change φ.app (W₁.1 ⊓ W₂.1) (N.presheaf.map (homOfLE inf_le_right).op (s W₂)) =
      M.presheaf.map (homOfLE inf_le_right).op (φ.app W₂.1 (s W₂)) at h2
    rw [h1, h2]
    have hs1 : φ.app W₁.1 (s W₁) = M.presheaf.map (homOfLE W₁.2.2).op t :=
      (Equiv.ofBijective _ (hW W₁.1 W₁.2.1 (W₁.2.2.trans hV))).apply_symm_apply _
    have hs2 : φ.app W₂.1 (s W₂) = M.presheaf.map (homOfLE W₂.2.2).op t :=
      (Equiv.ofBijective _ (hW W₂.1 W₂.2.1 (W₂.2.2.trans hV))).apply_symm_apply _
    rw [hs1, hs2, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
    rfl
  obtain ⟨sV, hsV, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X) (fun W : ι ↦ W.1) V
    (fun W ↦ homOfLE W.2.2) (hcov V) s hs_compat
  refine ⟨sV, TopCat.Sheaf.eq_of_locally_eq'
    (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X) (fun W : ι ↦ W.1) V
    (fun W ↦ homOfLE W.2.2) (hcov V) (φ.app V sV) t fun W ↦ ?_⟩
  have h1 := NatTrans.naturality_apply φ.mapPresheaf (homOfLE W.2.2).op sV
  change φ.app W.1 (N.presheaf.map (homOfLE W.2.2).op sV) =
    M.presheaf.map (homOfLE W.2.2).op (φ.app V sV) at h1
  change M.presheaf.map (homOfLE W.2.2).op (φ.app V sV) =
    M.presheaf.map (homOfLE W.2.2).op t
  rw [← h1]
  have hsW : N.presheaf.map (homOfLE W.2.2).op sV = s W := hsV W
  rw [hsW]
  exact (Equiv.ofBijective _ (hW W.1 W.2.1 (W.2.2.trans hV))).apply_symm_apply _

theorem bijective_of_comp_isLocalizedModule {R₀ : Type} [CommRing R₀] (S : Submonoid R₀)
    {M₀ A B : Type} [AddCommMonoid M₀] [Module R₀ M₀] [AddCommMonoid A] [Module R₀ A]
    [AddCommMonoid B] [Module R₀ B]
    (l₁ : M₀ →ₗ[R₀] A) [IsLocalizedModule S l₁]
    (l₂ : M₀ →ₗ[R₀] B) [IsLocalizedModule S l₂]
    (g : A →ₗ[R₀] B) (hg : g ∘ₗ l₁ = l₂) : Function.Bijective g := by
  let e₁ := IsLocalizedModule.iso S l₁
  let e₂ := IsLocalizedModule.iso S l₂
  have hcomp : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap := by
    apply IsLocalizedModule.linearMap_ext S (LocalizedModule.mkLinearMap S M₀) l₂
    ext m
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LocalizedModule.mkLinearMap_apply, e₁, e₂, IsLocalizedModule.iso_mk_one]
    exact LinearMap.congr_fun hg m
  have hge : g = e₂.toLinearMap ∘ₗ e₁.symm.toLinearMap := by
    ext a
    have ha := LinearMap.congr_fun hcomp (e₁.symm a)
    simpa [LinearEquiv.apply_symm_apply] using ha
  rw [hge]
  exact e₂.bijective.comp e₁.symm.bijective

theorem bijective_app_tilde_of_isLocalizedModule {R₀ R₁ : CommRingCat.{0}} (φ : R₀ ⟶ R₁)
    (u : R₀) (hloc : @IsLocalization R₀ _ (Submonoid.powers u) R₁ _ φ.hom.toAlgebra)
    [IsOpenImmersion (Spec.map φ)] {M₀ : ModuleCat.{0} R₀} {M₁ : ModuleCat.{0} R₁}
    (f : M₀ ⟶ (ModuleCat.restrictScalars φ.hom).obj M₁)
    (hf : IsLocalizedModule (Submonoid.powers u) f.hom) :
    Function.Bijective
      ((tilde.map f ≫ (tildeRestrictScalarsIsoPushforward φ M₁).hom).app
        (Spec.map φ).opensRange) := by
  let _ : Algebra R₀ R₁ := φ.hom.toAlgebra
  have _ : IsLocalization.Away u (R₁ : Type) := hloc
  have hrange : (Spec.map φ).opensRange = PrimeSpectrum.basicOpen u :=
    Opens.ext (PrimeSpectrum.localization_away_comap_range (↥R₁) u)
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.coe_comp]
  refine (ConcreteCategory.bijective_of_isIso
    ((tildeRestrictScalarsIsoPushforward φ M₁).hom.app (Spec.map φ).opensRange)).comp ?_
  rw [hrange]
  let N₁ := (ModuleCat.restrictScalars φ.hom).obj M₁
  have _ : IsLocalizedModule (Submonoid.powers u) (LinearMap.id (R := R₀) (M := N₁)) :=
    ⟨hf.1, fun y ↦ ⟨⟨y, 1⟩, one_smul _ _⟩, fun {_ _} h ↦ ⟨1, by simpa using h⟩⟩
  have hbij_to : Function.Bijective (tilde.toOpen N₁ (PrimeSpectrum.basicOpen u)).hom :=
    bijective_of_comp_isLocalizedModule (Submonoid.powers u)
      (LinearMap.id (R := R₀) (M := N₁))
      (tilde.toOpen N₁ (PrimeSpectrum.basicOpen u)).hom
      (tilde.toOpen N₁ (PrimeSpectrum.basicOpen u)).hom rfl
  have hcomp :
      (ModuleCat.Hom.hom ((modulesSpecToSheaf.map (tilde.map f)).hom.app
          (.op (PrimeSpectrum.basicOpen u)))) ∘ₗ
          (tilde.toOpen M₀ (PrimeSpectrum.basicOpen u)).hom =
        (tilde.toOpen N₁ (PrimeSpectrum.basicOpen u)).hom ∘ₗ f.hom := by
    ext m
    exact tilde_map_val_app_toOpen f (PrimeSpectrum.basicOpen u) m
  let e := LinearEquiv.ofBijective _ hbij_to
  have _ : IsLocalizedModule (Submonoid.powers u)
      ((tilde.toOpen N₁ (PrimeSpectrum.basicOpen u)).hom ∘ₗ f.hom) :=
    IsLocalizedModule.of_linearEquiv (Submonoid.powers u) f.hom e
  exact bijective_of_comp_isLocalizedModule (Submonoid.powers u)
    (tilde.toOpen M₀ (PrimeSpectrum.basicOpen u)).hom
    ((tilde.toOpen N₁ (PrimeSpectrum.basicOpen u)).hom ∘ₗ f.hom)
    (ModuleCat.Hom.hom ((modulesSpecToSheaf.map (tilde.map f)).hom.app
      (.op (PrimeSpectrum.basicOpen u)))) hcomp

theorem isFiniteType_tilde_of_finite {R₀ : Type} [CommRing R₀]
    (M : ModuleCat.{0} (CommRingCat.of R₀)) [Module.Finite R₀ M] : (tilde M).IsFiniteType := by
  classical
  let f : M →ₗ[R₀] (modulesSpecToSheaf.obj (tilde M)).presheaf.obj (.op ⊤) :=
    (tilde.toOpen M ⊤).hom
  have hsurj : Function.Surjective f :=
    (tilde.isoTop M).toLinearEquiv.surjective
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R₀) (M := M)
  have hfin_spec : Module.Finite Γ(Spec (.of R₀), ⊤) Γ(tilde M, ⊤) := by
    refine ⟨⟨s.image f, Submodule.eq_top_iff'.mpr fun x ↦ ?_⟩⟩
    obtain ⟨m, rfl⟩ := hsurj x
    have hm : m ∈ Submodule.span R₀ (s : Set M) := hs ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m hm => exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hm))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r m _ hm =>
      rw [map_smul]
      exact Submodule.smul_mem _ ((Scheme.ΓSpecIso (.of R₀)).inv r) hm
  obtain ⟨I, _, π, hπ⟩ := Scheme.Modules.exists_epi_free_of_finite (tilde M)
  exact @Scheme.Modules.isFiniteType_of_epi _ _ _ π hπ _

end GeneralTildeGluing

end Lib.HilbertModularForms.Silliman.DegreeOne
