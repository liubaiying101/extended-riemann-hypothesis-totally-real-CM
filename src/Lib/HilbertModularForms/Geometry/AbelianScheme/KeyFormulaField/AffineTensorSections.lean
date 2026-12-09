module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Restriction.Tensor
import TauCeti.AlgebraicGeometry.Modules.Tilde.Monoidal

/-!
# Surjectivity of Tensor Sections on Affine Opens and Local Isomorphism Detection

Proves that for quasicoherent `𝒪_Y`-modules `M, N`, the lax monoidal map
`μ (sectionsFunctor W) M N : Γ(M, W) ⊗[Γ(Y, W)] Γ(N, W) → Γ(M ⊗ N, W)` is surjective over any
affine open `W`, and that a morphism of `𝒪_Y`-modules that is bijective on sections over every
affine open is an isomorphism.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Functor.LaxMonoidal
open Functor.OplaxMonoidal MonoidalCategory Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

private lemma surjective_μ_sectionsFunctor_tilde {R : CommRingCat.{0}} (M N : ModuleCat.{0} R) :
    Function.Surjective (μ (sectionsFunctor (X := Spec R) ⊤) (tilde M) (tilde N)) := by
  intro t
  let eIso := μ (tilde.functor R) M N
  have hIso : IsIso ((sectionsFunctor (X := Spec R) ⊤).map eIso) := inferInstance
  let y : Γ(tilde (M ⊗ N), ⊤) := ((sectionsFunctor (X := Spec R) ⊤).map eIso) t
  obtain ⟨u, hu⟩ := (ConcreteCategory.bijective_of_isIso (tilde.toOpen (M ⊗ N) ⊤)).2 y
  have hsurj : ∀ v : (M ⊗ N : ModuleCat.{0} R),
      ∃ w : (((sectionsFunctor (X := Spec R) ⊤).obj (tilde M) ⊗
          (sectionsFunctor (X := Spec R) ⊤).obj (tilde N)) : ModuleCat.{0} Γ(Spec R, ⊤)),
        (sectionsFunctor (X := Spec R) ⊤).map eIso
          (μ (sectionsFunctor (X := Spec R) ⊤) (tilde M) (tilde N) w) =
        tilde.toOpen (M ⊗ N) ⊤ v := by
    intro v
    induction v using TensorProduct.inductionOn with
    | tmul m n =>
      refine ⟨tilde.toOpen M ⊤ m ⊗ₜ[Γ(Spec R, ⊤)] tilde.toOpen N ⊤ n, ?_⟩
      exact tilde_μ_app_top_toOpen M N m n
    | add x y hx hy =>
      obtain ⟨wx, hwx⟩ := hx
      obtain ⟨wy, hwy⟩ := hy
      refine ⟨wx + wy, ?_⟩
      have ha₁ : μ (sectionsFunctor (X := Spec R) ⊤) (tilde M) (tilde N) (wx + wy) =
          μ (sectionsFunctor (X := Spec R) ⊤) (tilde M) (tilde N) wx +
            μ (sectionsFunctor (X := Spec R) ⊤) (tilde M) (tilde N) wy := map_add _ wx wy
      have ha₂ : ((sectionsFunctor (X := Spec R) ⊤).map eIso)
          (μ (sectionsFunctor (X := Spec R) ⊤) (tilde M) (tilde N) wx +
            μ (sectionsFunctor (X := Spec R) ⊤) (tilde M) (tilde N) wy) =
          ((sectionsFunctor (X := Spec R) ⊤).map eIso)
            (μ (sectionsFunctor (X := Spec R) ⊤) (tilde M) (tilde N) wx) +
          ((sectionsFunctor (X := Spec R) ⊤).map eIso)
            (μ (sectionsFunctor (X := Spec R) ⊤) (tilde M) (tilde N) wy) := map_add _ _ _
      rw [ha₁, ha₂, hwx, hwy, map_add]; rfl
  obtain ⟨w, hw⟩ := hsurj u
  refine ⟨w, (ConcreteCategory.bijective_of_isIso ((sectionsFunctor (X := Spec R) ⊤).map eIso)).1 ?_⟩
  exact hw.trans hu

/-- Over any affine open `W` of a scheme `Y`, the tensor map on sections `Γ(M, W) ⊗ Γ(N, W) → Γ(M ⊗ N, W)`
for quasicoherent modules `M, N` is surjective. -/
lemma surjective_μ_sectionsFunctor_of_isAffineOpen {Y : Scheme.{0}}
    (M N : Y.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]
    (W : Y.Opens) (hW : IsAffineOpen W) :
    Function.Surjective (μ (sectionsFunctor W) M N) := by
  let j := hW.fromSpec
  have : IsOpenImmersion j := hW.isOpenImmersion_fromSpec
  have hrange : W ≤ j.opensRange := by rw [IsAffineOpen.opensRange_fromSpec]
  let M' := (pullback j).obj M
  let N' := (pullback j).obj N
  have : M'.IsQuasicoherent := inferInstance
  have : N'.IsQuasicoherent := inferInstance
  let R := CommRingCat.of Γ(Y, W)
  have hcM : IsIso ((tilde.adjunction (R := R)).counit.app M') :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M'
  have hcN : IsIso ((tilde.adjunction (R := R)).counit.app N') :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N'
  have hμTop : Function.Surjective (μ (sectionsFunctor (X := Spec R) ⊤) M' N') := by
    let eM : tilde (moduleSpecΓFunctor.obj M') ≅ M' :=
      @asIso _ _ _ _ ((tilde.adjunction (R := R)).counit.app M') hcM
    let eN : tilde (moduleSpecΓFunctor.obj N') ≅ N' :=
      @asIso _ _ _ _ ((tilde.adjunction (R := R)).counit.app N') hcN
    have hnat := μ_natural (sectionsFunctor (X := Spec R) ⊤) eM.hom eN.hom
    intro t
    let t0 : Γ(tilde (moduleSpecΓFunctor.obj M') ⊗ tilde (moduleSpecΓFunctor.obj N'), ⊤) :=
      ((sectionsFunctor (X := Spec R) ⊤).map (eM.inv ⊗ₘ eN.inv)) t
    obtain ⟨w, hw⟩ := surjective_μ_sectionsFunctor_tilde (moduleSpecΓFunctor.obj M')
      (moduleSpecΓFunctor.obj N') t0
    refine ⟨(((sectionsFunctor (X := Spec R) ⊤).map eM.hom) ⊗ₘ
      ((sectionsFunctor (X := Spec R) ⊤).map eN.hom)) w, ?_⟩
    have h1 := congrArg (fun φ ↦ φ.hom w) hnat
    dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    change _ = ((sectionsFunctor (X := Spec R) ⊤).map (eM.hom ⊗ₘ eN.hom))
      (μ (sectionsFunctor ⊤) _ _ w) at h1
    rw [h1, hw]
    change ((sectionsFunctor (X := Spec R) ⊤).map (eM.hom ⊗ₘ eN.hom))
      (((sectionsFunctor (X := Spec R) ⊤).map (eM.inv ⊗ₘ eN.inv)) t) = t
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← CategoryTheory.Functor.map_comp,
      tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id, tensorHom_id,
      id_whiskerRight]
    simp only [CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply]
  have hpre : j ⁻¹ᵁ W = ⊤ := hW.fromSpec_preimage_self
  have hμPre : Function.Surjective (μ (sectionsFunctor (j ⁻¹ᵁ W)) M' N') := by
    rw [hpre]; exact hμTop
  have hisoδ : IsIso (δ (pullback j) M N) := by
    have h := restrictFunctorIsoPullback_inv_app_tensor j M N
    have hR : IsIso ((restrictFunctorIsoPullback j).inv.app (M ⊗ N) ≫
        inv (μ (restrictFunctor j) M N)) := inferInstance
    rw [h] at hR
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (δ (pullback j) M N)
      ((restrictFunctorIsoPullback j).inv.app M ⊗ₘ (restrictFunctorIsoPullback j).inv.app N)
      inferInstance hR
  have hpbMN : Function.Bijective (j.pullbackSections (M ⊗ N) W) := by
    have hIso := isIso_pullbackPushforwardAdjunction_homEquiv_app j (M ⊗ N) _ (𝟙 _) W hrange
    rw [Adjunction.homEquiv_id] at hIso
    rw [show ⇑(j.pullbackSections (M ⊗ N) W) =
        ((pullbackPushforwardAdjunction j).unit.app _).app W from
      funext (j.pullbackSections_apply (M ⊗ N) W)]
    exact ConcreteCategory.bijective_of_isIso (((pullbackPushforwardAdjunction j).unit.app _).app W)
  have hpbM : Function.Bijective (j.pullbackSections M W) := by
    have hIso := isIso_pullbackPushforwardAdjunction_homEquiv_app j M _ (𝟙 _) W hrange
    rw [Adjunction.homEquiv_id] at hIso
    rw [show ⇑(j.pullbackSections M W) =
        ((pullbackPushforwardAdjunction j).unit.app M).app W from
      funext (j.pullbackSections_apply M W)]
    exact ConcreteCategory.bijective_of_isIso (((pullbackPushforwardAdjunction j).unit.app M).app W)
  have hpbN : Function.Bijective (j.pullbackSections N W) := by
    have hIso := isIso_pullbackPushforwardAdjunction_homEquiv_app j N _ (𝟙 _) W hrange
    rw [Adjunction.homEquiv_id] at hIso
    rw [show ⇑(j.pullbackSections N W) =
        ((pullbackPushforwardAdjunction j).unit.app N).app W from
      funext (j.pullbackSections_apply N W)]
    exact ConcreteCategory.bijective_of_isIso (((pullbackPushforwardAdjunction j).unit.app N).app W)
  intro z
  let z' := (δ (pullback j) M N).app (j ⁻¹ᵁ W) (j.pullbackSections (M ⊗ N) W z)
  obtain ⟨w', hw'⟩ := hμPre z'
  have hsurj : ∀ w : (((sectionsFunctor (j ⁻¹ᵁ W)).obj M' ⊗
        (sectionsFunctor (j ⁻¹ᵁ W)).obj N') : ModuleCat.{0} Γ(Spec R, j ⁻¹ᵁ W)),
      ∃ u : (((sectionsFunctor W).obj M ⊗ (sectionsFunctor W).obj N) : ModuleCat.{0} Γ(Y, W)),
        (δ (pullback j) M N).app (j ⁻¹ᵁ W) (j.pullbackSections (M ⊗ N) W
          (μ (sectionsFunctor W) M N u)) =
        μ (sectionsFunctor (j ⁻¹ᵁ W)) M' N' w := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨x, hx⟩ := hpbM.2 a
      obtain ⟨y, hy⟩ := hpbN.2 b
      refine ⟨x ⊗ₜ[Γ(Y, W)] y, ?_⟩
      have hd := j.δ_app_pullbackSections_μ M W N x y
      rw [hx, hy] at hd
      exact hd
    | add w₁ w₂ hw₁ hw₂ =>
      obtain ⟨u₁, hu₁⟩ := hw₁
      obtain ⟨u₂, hu₂⟩ := hw₂
      refine ⟨u₁ + u₂, ?_⟩
      have ha₁ : μ (sectionsFunctor W) M N (u₁ + u₂) =
          μ (sectionsFunctor W) M N u₁ + μ (sectionsFunctor W) M N u₂ := map_add _ u₁ u₂
      have ha₂ : j.pullbackSections (M ⊗ N) W (μ (sectionsFunctor W) M N u₁ +
          μ (sectionsFunctor W) M N u₂) =
          j.pullbackSections (M ⊗ N) W (μ (sectionsFunctor W) M N u₁) +
            j.pullbackSections (M ⊗ N) W (μ (sectionsFunctor W) M N u₂) :=
        map_add _ _ _
      have ha₃ : μ (sectionsFunctor (j ⁻¹ᵁ W)) M' N' (w₁ + w₂) =
          μ (sectionsFunctor (j ⁻¹ᵁ W)) M' N' w₁ + μ (sectionsFunctor (j ⁻¹ᵁ W)) M' N' w₂ :=
        map_add _ w₁ w₂
      have ha₄ : (δ (pullback j) M N).app (j ⁻¹ᵁ W)
          (j.pullbackSections (M ⊗ N) W (μ (sectionsFunctor W) M N u₁) +
            j.pullbackSections (M ⊗ N) W (μ (sectionsFunctor W) M N u₂)) =
          (δ (pullback j) M N).app (j ⁻¹ᵁ W)
            (j.pullbackSections (M ⊗ N) W (μ (sectionsFunctor W) M N u₁)) +
          (δ (pullback j) M N).app (j ⁻¹ᵁ W)
            (j.pullbackSections (M ⊗ N) W (μ (sectionsFunctor W) M N u₂)) := map_add _ _ _
      rw [ha₁, ha₂, ha₄, hu₁, hu₂, ha₃]; rfl
  obtain ⟨u, hu⟩ := hsurj w'
  refine ⟨u, hpbMN.1 ((ConcreteCategory.bijective_of_isIso
    ((δ (pullback j) M N).app (j ⁻¹ᵁ W))).1 (hu.trans hw'))⟩

/-- A morphism of `𝒪_Y`-modules that is bijective on sections over every affine open is an
isomorphism. -/
lemma isIso_of_bijective_app_of_isAffineOpen {Y : Scheme.{0}} {M N : Y.Modules} (φ : M ⟶ N)
    (hbij : ∀ W : Y.Opens, IsAffineOpen W → Function.Bijective (φ.app W)) : IsIso φ := by
  have hinj : ∀ V : Y.Opens, Function.Injective (φ.app V) := by
    intro V s₁ s₂ hs
    refine TopCat.Presheaf.IsSheaf.section_ext M.isSheaf fun x hx ↦ ?_
    obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset (U := V) hx
    refine ⟨W, hWV, hxW, (hbij W hW).1 ?_⟩
    have hn₁ := φ.mapPresheaf.naturality_apply (homOfLE hWV).op s₁
    have hn₂ := φ.mapPresheaf.naturality_apply (homOfLE hWV).op s₂
    simp only [mapPresheaf_app] at hn₁ hn₂
    exact hn₁.trans ((congrArg (N.presheaf.map (homOfLE hWV).op) hs).trans hn₂.symm)
  rw [Hom.isIso_iff_isIso_app]
  intro V
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨hinj V, fun y ↦ ?_⟩
  let I := { W : Y.Opens // IsAffineOpen W ∧ W ≤ V }
  let U : I → Y.Opens := fun W ↦ W.1
  have hle : V ≤ iSup U := fun x hx ↦ by
    obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset (U := V) hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, hW, hWV⟩, hxW⟩
  let sW (W : I) : Γ(M, U W) :=
    (Equiv.ofBijective _ (hbij W.1 W.2.1)).symm (N.presheaf.map (homOfLE W.2.2).op y)
  have hs_spec (W : I) :
      φ.app (U W) (sW W) = N.presheaf.map (homOfLE W.2.2).op y :=
    (Equiv.ofBijective _ (hbij W.1 W.2.1)).apply_symm_apply _
  have hcomp : ∀ W₁ W₂ : I,
      M.presheaf.map (homOfLE (inf_le_left : U W₁ ⊓ U W₂ ≤ U W₁)).op (sW W₁) =
        M.presheaf.map (homOfLE (inf_le_right : U W₁ ⊓ U W₂ ≤ U W₂)).op (sW W₂) := by
    intro W₁ W₂
    apply hinj (U W₁ ⊓ U W₂)
    have hn₁ := φ.mapPresheaf.naturality_apply (homOfLE (inf_le_left : U W₁ ⊓ U W₂ ≤ U W₁)).op (sW W₁)
    have hn₂ := φ.mapPresheaf.naturality_apply (homOfLE (inf_le_right : U W₁ ⊓ U W₂ ≤ U W₂)).op (sW W₂)
    simp only [mapPresheaf_app] at hn₁ hn₂
    change φ.app _ _ = φ.app _ _
    refine hn₁.trans (Eq.trans ?_ hn₂.symm)
    rw [hs_spec W₁, hs_spec W₂]
    have hN₁ := ConcreteCategory.congr_hom
      (N.presheaf.map_comp (homOfLE W₁.2.2).op
        (homOfLE (inf_le_left : U W₁ ⊓ U W₂ ≤ U W₁)).op).symm y
    have hN₂ := ConcreteCategory.congr_hom
      (N.presheaf.map_comp (homOfLE W₂.2.2).op
        (homOfLE (inf_le_right : U W₁ ⊓ U W₂ ≤ U W₂)).op).symm y
    exact hN₁.trans hN₂.symm
  obtain ⟨s, hs, _⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat Y)
    U V (fun W ↦ homOfLE W.2.2) hle sW hcomp
  refine ⟨s, TopCat.Sheaf.eq_of_locally_eq'
    (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat Y)
    U V (fun W ↦ homOfLE W.2.2) hle _ _ fun W ↦ ?_⟩
  have hn := φ.mapPresheaf.naturality_apply (homOfLE W.2.2).op s
  simp only [mapPresheaf_app] at hn
  exact hn.symm.trans ((congrArg (φ.app (U W)) (hs W)).trans (hs_spec W))

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
