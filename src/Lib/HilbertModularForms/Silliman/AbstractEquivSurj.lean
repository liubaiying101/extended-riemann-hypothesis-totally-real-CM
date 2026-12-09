module

public import Lib.HilbertModularForms.Silliman.IsotypicSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Serre
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Tensor.AffineSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic

/-!
# Abstract Projective-Scheme Equivariant Surjectivity (`Sil24 Prop 8.2`)

Completes the proof of Silliman's abstract projective-scheme equivariant surjectivity lemma
(`Sil24 Prop 8.2`, `silliman_2020_grvhmf.tex:1805–1842`) without inverting `|G|` or `2`:

1. `tensorLeftIsotypicSheafIso`: natural isomorphism `E ⊗ ℰ^ψ ≅ (E ⊗ ℰ)^ψ` for finite locally free
   `E` and quasi-coherent `ℰ`.
2. `exists_subsingleton_cohomology_tensorPow_of_pow_iso_pullback`: Serre vanishing for powers of an
   invertible sheaf `ℒ` on a closed subscheme `j : Y ⟶ Proj (Sym_R M)` (`R` Noetherian, `M` finite)
   with `ℒ^{⊗d} ≅ j^* 𝒪(1)` (`d ≥ 1`).
3. `exists_surjective_isotypic_globalSections_twist` &
   `exists_surjective_isotypic_globalSections_twist_of_split`: for `k ≫ 0`,
   `Γ(ℒ^{⊗k} ⊗ ℰ, ⊤)^ψ → Γ(ℒ^{⊗k} ⊗ 𝒬, ⊤)^ψ` is surjective.
4. `exists_surjective_isotypic_restriction_twist`: graded / quotient-space packaging for
   `H⁰(X, ℒ^{⊗k} ⊗ ℱ)^ψ → H⁰(Z, i^*(ℒ^{⊗k} ⊗ ℱ))^ψ` (`k ≫ 0`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory BraidedCategory AlgebraicGeometry
  AlgebraicGeometry.Scheme.Modules Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace Lib.HilbertModularForms.Silliman

universe u

section TensorCommutation

variable {Y : Scheme.{u}} {G : Type*} [Monoid G]

/-- Tensoring on the left commutes with `globalSectionsSmul` on quasi-coherent sheaves. -/
lemma tensorLeft_map_globalSectionsSmul (E M : Y.Modules) [E.IsQuasicoherent] [M.IsQuasicoherent]
    (r : Γ(Y, ⊤)) :
    (tensorLeft E).map (M.globalSectionsSmul r) = (E ⊗ M).globalSectionsSmul r := by
  ext V s
  refine sections_ext_of_isAffineOpen fun U hU hUV ↦ ?_
  rw [← Hom.naturality_apply, ← Hom.naturality_apply]
  obtain ⟨t, ht⟩ := (bijective_μ_sectionsFunctor E M hU).2 ((E ⊗ M).presheaf.map (homOfLE hUV).op s)
  have hlin : ((sectionsFunctor U).map ((tensorLeft E).map (M.globalSectionsSmul r))).hom ∘ₗ
        (Functor.LaxMonoidal.μ (sectionsFunctor U) E M).hom =
      ((sectionsFunctor U).map ((E ⊗ M).globalSectionsSmul r)).hom ∘ₗ
        (Functor.LaxMonoidal.μ (sectionsFunctor U) E M).hom := by
    apply TensorProduct.ext'
    intro e m
    have hnat := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.μ_natural (sectionsFunctor U) (𝟙 E) (M.globalSectionsSmul r)) (e ⊗ₜ m)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, MonoidalCategory.id_tensorHom]
      at hnat
    have hmul : ((sectionsFunctor U).map (𝟙 E) ⊗ₘ
        (sectionsFunctor U).map (M.globalSectionsSmul r)) (e ⊗ₜ m) =
        Y.presheaf.map U.leTop.op r • (e ⊗ₜ m) := by
      rw [ModuleCat.MonoidalCategory.tensorHom_tmul, CategoryTheory.Functor.map_id]
      have hg : ((sectionsFunctor U).map (M.globalSectionsSmul r)).hom m =
          Y.presheaf.map U.leTop.op r • (m : Γ(M, U)) :=
        (sectionsFunctor_map_hom_apply U (M.globalSectionsSmul r) m).trans
          (by rw [globalSectionsSmul_app]; rfl)
      exact (congrArg (e ⊗ₜ[Γ(Y, U)] ·) hg).trans (TensorProduct.tmul_smul _ _ _)
    let μem : Γ(E ⊗ M, U) := (Functor.LaxMonoidal.μ (sectionsFunctor U) E M).hom (e ⊗ₜ m)
    have hR : ((sectionsFunctor U).map ((E ⊗ M).globalSectionsSmul r)).hom μem =
        Y.presheaf.map U.leTop.op r • μem := by
      rw [sectionsFunctor_map_hom_apply, globalSectionsSmul_app]; rfl
    exact hnat.symm.trans ((congrArg (Functor.LaxMonoidal.μ (sectionsFunctor U) E M).hom hmul).trans
      ((_root_.map_smul (Functor.LaxMonoidal.μ (sectionsFunctor U) E M).hom _ _).trans hR.symm))
  change ((sectionsFunctor U).map ((tensorLeft E).map (M.globalSectionsSmul r))).hom
      ((E ⊗ M).presheaf.map (homOfLE hUV).op s) =
    ((sectionsFunctor U).map ((E ⊗ M).globalSectionsSmul r)).hom
      ((E ⊗ M).presheaf.map (homOfLE hUV).op s)
  rw [← ht]
  exact LinearMap.congr_fun hlin t

lemma preservesLimits_tensorLeft (E : Y.Modules) [E.IsLocallyFree] [E.IsFiniteType] :
    PreservesLimits (tensorLeft E) := by
  let _ : ExactPairing ((ihom E).obj (𝟙_ Y.Modules)) E :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := E)
  let _ : ExactPairing E ((ihom E).obj (𝟙_ Y.Modules)) := BraidedCategory.exactPairing_swap _ _
  exact (tensorLeftAdjunction E ((ihom E).obj (𝟙_ Y.Modules))).rightAdjoint_preservesLimits

/-- Auxiliary isomorphism `E ⊗ (aux l ℰ) ≅ aux l (E ⊗ ℰ)`. -/
noncomputable def tensorLeftIsotypicAuxIso (E : Y.Modules) [E.IsLocallyFree] [E.IsFiniteType]
    [E.IsQuasicoherent] (ψ : G →* Γ(Y, ⊤)ˣ) (ℰ : Y.Modules) [ℰ.IsQuasicoherent] (ρ : G →* End ℰ) :
    ∀ l : List G,
      { e : E ⊗ (isotypicSubsheafAux ψ ℰ ρ l).1 ≅
          (isotypicSubsheafAux ψ (E ⊗ ℰ) (tensorLeftAction E ρ) l).1 //
        e.hom ≫ (isotypicSubsheafAux ψ (E ⊗ ℰ) (tensorLeftAction E ρ) l).2 =
          (tensorLeft E).map (isotypicSubsheafAux ψ ℰ ρ l).2 }
  | [] => ⟨Iso.refl _, by simp [isotypicSubsheafAux]⟩
  | g :: l =>
      have : PreservesLimits (tensorLeft E) := preservesLimits_tensorLeft E
      have : (isotypicSubsheafAux ψ ℰ ρ l).1.IsQuasicoherent :=
        isotypicSubsheafAux_isQuasicoherent ψ ℰ ρ l
      let prev := tensorLeftIsotypicAuxIso E ψ ℰ ρ l
      let f₁ := (isotypicSubsheafAux ψ ℰ ρ l).2 ≫ ((ρ g).asHom - ℰ.globalSectionsSmul (ψ g : Γ(Y, ⊤)))
      let f₂ := (isotypicSubsheafAux ψ (E ⊗ ℰ) (tensorLeftAction E ρ) l).2 ≫
        (((tensorLeftAction E ρ) g).asHom - (E ⊗ ℰ).globalSectionsSmul (ψ g : Γ(Y, ⊤)))
      have hsq : (tensorLeft E).map f₁ = prev.1.hom ≫ f₂ := by
        simp only [f₁, f₂, CategoryTheory.Functor.map_comp, Functor.map_sub,
          tensorLeft_map_globalSectionsSmul E ℰ, ← Category.assoc, prev.2]; rfl
      let e : E ⊗ kernel f₁ ≅ kernel f₂ :=
        PreservesKernel.iso (tensorLeft E) f₁ ≪≫
          kernel.mapIso ((tensorLeft E).map f₁) f₂ prev.1 (Iso.refl _) (by simpa using hsq)
      ⟨e, by
        change (PreservesKernel.iso (tensorLeft E) f₁).hom ≫
            kernel.map ((tensorLeft E).map f₁) f₂ prev.1.hom (𝟙 _) (by simpa using hsq) ≫
            (kernel.ι f₂ ≫ (isotypicSubsheafAux ψ (E ⊗ ℰ) (tensorLeftAction E ρ) l).2) =
          (tensorLeft E).map (kernel.ι f₁ ≫ (isotypicSubsheafAux ψ ℰ ρ l).2)
        rw [← Category.assoc (kernel.map _ _ _ _ _), kernel.lift_ι, Category.assoc, prev.2,
          ← Category.assoc, PreservesKernel.iso_hom, kernelComparison_comp_ι,
          ← CategoryTheory.Functor.map_comp]⟩

/-- For finite locally free quasi-coherent `E` and quasi-coherent `ℰ`, `E ⊗ ℰ^ψ ≅ (E ⊗ ℰ)^ψ`. -/
noncomputable def tensorLeftIsotypicSheafIso [Finite G] (E : Y.Modules) [E.IsLocallyFree]
    [E.IsFiniteType] [E.IsQuasicoherent] (ψ : G →* Γ(Y, ⊤)ˣ) (ℰ : Y.Modules) [ℰ.IsQuasicoherent]
    (ρ : G →* End ℰ) :
    E ⊗ isotypicSheaf G ψ ℰ ρ ≅ isotypicSheaf G ψ (E ⊗ ℰ) (tensorLeftAction E ρ) :=
  (tensorLeftIsotypicAuxIso E ψ ℰ ρ _).1

lemma tensorLeftIsotypicSheafIso_hom_comp_incl [Finite G] (E : Y.Modules) [E.IsLocallyFree]
    [E.IsFiniteType] [E.IsQuasicoherent] (ψ : G →* Γ(Y, ⊤)ˣ) (ℰ : Y.Modules) [ℰ.IsQuasicoherent]
    (ρ : G →* End ℰ) :
    (tensorLeftIsotypicSheafIso E ψ ℰ ρ).hom ≫
      isotypicSheafIncl G ψ (E ⊗ ℰ) (tensorLeftAction E ρ) =
    (tensorLeft E).map (isotypicSheafIncl G ψ ℰ ρ) :=
  (tensorLeftIsotypicAuxIso E ψ ℰ ρ _).2

lemma tensorLeftIsotypicSheafIso_natural [Finite G] (E : Y.Modules) [E.IsLocallyFree]
    [E.IsFiniteType] [E.IsQuasicoherent] (ψ : G →* Γ(Y, ⊤)ˣ) {ℰ 𝒬 : Y.Modules}
    [ℰ.IsQuasicoherent] [𝒬.IsQuasicoherent] {ρℰ : G →* End ℰ} {ρ𝒬 : G →* End 𝒬} {φ : ℰ ⟶ 𝒬}
    (hφ : SheafEquivariant ρℰ ρ𝒬 φ) :
    (tensorLeft E).map (isotypicSheafMap G ψ hφ) ≫ (tensorLeftIsotypicSheafIso E ψ 𝒬 ρ𝒬).hom =
      (tensorLeftIsotypicSheafIso E ψ ℰ ρℰ).hom ≫
        isotypicSheafMap G ψ (tensorLeft_sheafEquivariant E hφ) := by
  rw [← cancel_mono (isotypicSheafIncl G ψ (E ⊗ 𝒬) (tensorLeftAction E ρ𝒬)), Category.assoc,
    Category.assoc, tensorLeftIsotypicSheafIso_hom_comp_incl, isotypicSheafMap_comp_incl,
    ← Category.assoc, tensorLeftIsotypicSheafIso_hom_comp_incl, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, isotypicSheafMap_comp_incl]

end TensorCommutation

section ProjectiveSerre

variable {R M : Type u} [CommRing R] [IsNoetherianRing R] [AddCommMonoid M] [Module R M]
  [Module.Finite R M] {Y : Scheme.{u}}
  (j : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)) [IsClosedImmersion j]

/-- Serre vanishing for powers of an invertible sheaf `ℒ` on a closed subscheme
`j : Y ⟶ Proj (Sym_R M)` with `ℒ^{⊗d} ≅ j^* 𝒪(1)` (`d ≥ 1`). -/
theorem exists_subsingleton_cohomology_tensorPow_of_pow_iso_pullback
    (ℒ : InvertibleSheaf Y) {d : ℕ} (hd : 0 < d)
    (hℒ : Nonempty ((TauCeti.tensorPow ℒ d).obj ≅
      (Scheme.Modules.pullback j).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) 1)))
    (𝒦 : Y.Modules) [𝒦.IsQuasicoherent] [𝒦.IsFiniteType] :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, Subsingleton (Cohomology ((TauCeti.tensorPow ℒ k).obj ⊗ 𝒦) 1) := by
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M
  have hrem (r : Fin d) : ∃ m₀ : ℤ, ∀ m ≥ m₀,
      Subsingleton (Cohomology (((TauCeti.tensorPow ℒ r.1).obj ⊗ 𝒦) ⊗
        (Scheme.Modules.pullback j).obj (Proj.twistingSheaf 𝒜 m)) 1) := by
    obtain ⟨m₀, hm₀⟩ := j.exists_subsingleton_cohomology_tensor_pullback_twistingSheaf
      ((TauCeti.tensorPow ℒ r.1).obj ⊗ 𝒦)
    exact ⟨m₀, fun m hm ↦ hm₀ m hm 1 Nat.one_pos⟩
  choose m₀ hm₀ using hrem
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let q₀ : ℕ := Int.toNat (max 0 (Finset.univ.sup' Finset.univ_nonempty m₀))
  refine ⟨d * q₀, fun k hk ↦ ?_⟩
  let q := k / d
  let r : Fin d := ⟨k % d, Nat.mod_lt k hd⟩
  have hq : m₀ r ≤ (q : ℤ) := by
    have hq0 : q₀ ≤ q := (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hk)
    calc m₀ r ≤ Finset.univ.sup' Finset.univ_nonempty m₀ := Finset.le_sup' m₀ (Finset.mem_univ r)
      _ ≤ max 0 (Finset.univ.sup' Finset.univ_nonempty m₀) := le_max_right _ _
      _ ≤ (q₀ : ℤ) := by omega
      _ ≤ (q : ℤ) := Int.ofNat_le.mpr hq0
  let 𝒪₁ : InvertibleSheaf (Proj 𝒜) := ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩
  have h1 : Nonempty ((TauCeti.tensorPow ℒ k).obj ≅
      (TauCeti.tensorPow ℒ r.1).obj ⊗ (TauCeti.tensorPow ℒ (d * q)).obj) := by
    have hkd : k = r.1 + d * q := (Nat.mod_add_div k d).symm
    rw [hkd]
    obtain ⟨e⟩ := InvertibleSheaf.nonempty_tensorPow_add_iso ℒ r.1 (d * q)
    exact ⟨e ≪≫ (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y).ι.mapIso
      ((TauCeti.tensorPow ℒ r.1).tensorProductIsoTensor (TauCeti.tensorPow ℒ (d * q)))⟩
  have h2 : Nonempty ((TauCeti.tensorPow ℒ (d * q)).obj ≅
      (Scheme.Modules.pullback j).obj (Proj.twistingSheaf 𝒜 q)) := by
    obtain ⟨e1⟩ := InvertibleSheaf.nonempty_tensorPow_tensorPow_iso ℒ d q
    obtain ⟨e2⟩ := InvertibleSheaf.nonempty_tensorPow_obj_iso
      (L := TauCeti.tensorPow ℒ d) (K := (InvertibleSheaf.pullback j).obj 𝒪₁) hℒ q
    obtain ⟨e3⟩ := InvertibleSheaf.nonempty_pullback_tensorPow_iso j 𝒪₁ q
    let e4 : (TauCeti.tensorPow 𝒪₁ q).obj ≅ Proj.twistingSheaf 𝒜 q :=
      eqToIso (InvertibleSheaf.tensorPow_obj 𝒪₁ q) ≪≫
        Proj.tensorPowTwistingSheafIso (_root_.SymmetricAlgebra.ι R M)
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M)
          (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M id (by simp)) q
    exact ⟨e1.symm ≪≫ e2 ≪≫ e3.symm ≪≫ (Scheme.Modules.pullback j).mapIso e4⟩
  obtain ⟨e1⟩ := h1
  obtain ⟨e2⟩ := h2
  let eAll : (TauCeti.tensorPow ℒ k).obj ⊗ 𝒦 ≅
      ((TauCeti.tensorPow ℒ r.1).obj ⊗ 𝒦) ⊗
        (Scheme.Modules.pullback j).obj (Proj.twistingSheaf 𝒜 q) :=
    whiskerRightIso (e1 ≪≫ whiskerLeftIso _ e2) 𝒦 ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (β_ _ _) ≪≫ (α_ _ _ _).symm
  exact (subsingleton_cohomology_congr eAll 1).mpr (hm₀ r q hq)

/-- **Abstract projective-scheme equivariant surjectivity (`Sil24 Prop 8.2`, sheaf form).**
On a closed subscheme `j : Y ⟶ Proj (Sym_R M)` over a Noetherian ring `R`, for an ample invertible
sheaf `ℒ` (`ℒ^{⊗d} ≅ j^* 𝒪(1)`), a finite monoid/group `G`, any character `ψ : G →* Γ(Y, ⊤)ˣ`, and
a `G`-equivariant morphism `φ : ℰ ⟶ 𝒬` of finite-type quasi-coherent sheaves whose completed stalk
maps are surjective on `ψ_y`-isotypic parts (without inverting `|G|` or `2`), for all `k ≫ 0` the
induced map `Γ(ℒ^{⊗k} ⊗ ℰ, ⊤)^ψ → Γ(ℒ^{⊗k} ⊗ 𝒬, ⊤)^ψ` is surjective. -/
theorem exists_surjective_isotypic_globalSections_twist
    (ℒ : InvertibleSheaf Y) {d : ℕ} (hd : 0 < d)
    (hℒ : Nonempty ((TauCeti.tensorPow ℒ d).obj ≅
      (Scheme.Modules.pullback j).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) 1)))
    {G : Type*} [Monoid G] [Finite G] (ψ : G →* Γ(Y, ⊤)ˣ)
    {ℰ 𝒬 : Y.Modules} [ℰ.IsQuasicoherent] [ℰ.IsFiniteType]
    [𝒬.IsQuasicoherent] [𝒬.IsFiniteType]
    {ρℰ : G →* End ℰ} {ρ𝒬 : G →* End 𝒬} {φ : ℰ ⟶ 𝒬} (hφ : SheafEquivariant ρℰ ρ𝒬 φ)
    (hstalk : ∀ y : Y, Function.Surjective
      (isotypicMap ((Units.map (algebraMap (Y.presheaf.stalk y)
          (AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (Y.presheaf.stalk y)) :
          _ →* _)).comp (stalkChar ψ y))
        (adicCompletion_isEquivariant (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))
          (stalk_isEquivariant y hφ)))) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, Function.Surjective
      (isotypicMap ψ (sections_isEquivariant ⊤
        (tensorLeft_sheafEquivariant (TauCeti.tensorPow ℒ k).obj hφ))) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian j
  have : Epi (isotypicSheafMap G ψ hφ) := epi_isotypicSheafMap_of_stalk_completion ψ hφ hstalk
  let 𝒦 : Y.Modules := kernel (isotypicSheafMap G ψ hφ)
  have : 𝒦.IsFiniteType := isFiniteType_of_finite_sections 𝒦 fun U hU ↦ by
    have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    have : Module.Finite Γ(Y, U) Γ(isotypicSheaf G ψ ℰ ρℰ, U) :=
      (isotypicSheaf G ψ ℰ ρℰ).finite_sections_of_isAffineOpen U hU
    let ιU : Γ(𝒦, U) →ₗ[Γ(Y, U)] Γ(isotypicSheaf G ψ ℰ ρℰ, U) :=
      ((sectionsFunctor U).map (kernel.ι (isotypicSheafMap G ψ hφ))).hom
    exact Module.Finite.of_injective ιU ((ModuleCat.mono_iff_injective _).mp inferInstance)
  obtain ⟨k₀, hk₀⟩ := exists_subsingleton_cohomology_tensorPow_of_pow_iso_pullback j ℒ hd hℒ 𝒦
  suffices hstep : ∀ (L : InvertibleSheaf Y), Subsingleton (Cohomology (L.obj ⊗ 𝒦) 1) →
      Function.Surjective (isotypicMap ψ (sections_isEquivariant ⊤
        (tensorLeft_sheafEquivariant L.obj hφ))) by
    exact ⟨k₀, fun k hk ↦ hstep (TauCeti.tensorPow ℒ k) (hk₀ k hk)⟩
  intro L hL1
  have hSE : ((ShortComplex.kernelSequence (isotypicSheafMap G ψ hφ)).map
      (tensorLeft L.obj)).ShortExact :=
    shortExact_map_tensorLeft (X := Y) L.obj
      (TauCeti.kernelSequence_shortExact (isotypicSheafMap G ψ hφ))
  have hsurj : Function.Surjective (((tensorLeft L.obj).map (isotypicSheafMap G ψ hφ)).app ⊤) :=
    TauCeti.AlgebraicGeometry.Scheme.Modules.sections_surjective hSE hL1
  have hcharTop : restrictChar ψ ⊤ = ψ := by
    ext g
    change Y.presheaf.map (⊤ : Y.Opens).leTop.op (ψ g : Γ(Y, ⊤)) = (ψ g : Γ(Y, ⊤))
    have ht : (⊤ : Y.Opens).leTop.op = 𝟙 (Opposite.op (⊤ : Y.Opens)) := Subsingleton.elim _ _
    rw [ht]; exact ConcreteCategory.congr_hom (Y.presheaf.map_id _) (ψ g : Γ(Y, ⊤))
  let hφk := tensorLeft_sheafEquivariant L.obj hφ
  let iℰ := ((sectionsFunctor ⊤).mapIso (tensorLeftIsotypicSheafIso L.obj ψ ℰ ρℰ)).toLinearEquiv
  let i𝒬 := ((sectionsFunctor ⊤).mapIso (tensorLeftIsotypicSheafIso L.obj ψ 𝒬 ρ𝒬)).toLinearEquiv
  let sℰ := isotypicSheafSectionsEquiv ψ (L.obj ⊗ ℰ) (tensorLeftAction L.obj ρℰ) ⊤
  let s𝒬 := isotypicSheafSectionsEquiv ψ (L.obj ⊗ 𝒬) (tensorLeftAction L.obj ρ𝒬) ⊤
  let eℰ := (LinearEquiv.ofEq _ _ (by rw [hcharTop])).trans (sℰ.symm.trans iℰ.symm)
  let e𝒬 := (LinearEquiv.ofEq _ _ (by rw [hcharTop])).trans (s𝒬.symm.trans i𝒬.symm)
  intro y
  obtain ⟨x, hx⟩ := hsurj (e𝒬 y)
  refine ⟨eℰ.symm x, Subtype.ext ?_⟩
  have hnatIso := ConcreteCategory.congr_hom
    (congrArg (Hom.app · ⊤) (tensorLeftIsotypicSheafIso_natural L.obj ψ hφ)) x
  have hnatSec := isotypicSheafSectionsEquiv_natural ψ hφk ⊤ (iℰ x)
  have h1 : i𝒬 (((tensorLeft L.obj).map (isotypicSheafMap G ψ hφ)).app ⊤ x) =
      (isotypicSheafMap G ψ hφk).app ⊤ (iℰ x) := by
    rw [Hom.comp_app, Hom.comp_app] at hnatIso; exact hnatIso
  have h2a : i𝒬 (e𝒬 y) = s𝒬.symm (LinearEquiv.ofEq _ _ (by rw [hcharTop]) y) :=
    i𝒬.apply_symm_apply _
  have h2 : (s𝒬 (i𝒬 (e𝒬 y)) : Γ(L.obj ⊗ 𝒬, ⊤)) = y.1 := by
    rw [h2a, s𝒬.apply_symm_apply]; rfl
  rw [← hx, h1, hnatSec] at h2
  exact h2

/-- Corollary of `exists_surjective_isotypic_globalSections_twist` when every completed stalk map
admits a `Γ(Y, ⊤)`-linear `G`-equivariant section (`SA-1`). -/
theorem exists_surjective_isotypic_globalSections_twist_of_split
    (ℒ : InvertibleSheaf Y) {d : ℕ} (hd : 0 < d)
    (hℒ : Nonempty ((TauCeti.tensorPow ℒ d).obj ≅
      (Scheme.Modules.pullback j).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) 1)))
    {G : Type*} [Monoid G] [Finite G] (ψ : G →* Γ(Y, ⊤)ˣ)
    {ℰ 𝒬 : Y.Modules} [ℰ.IsQuasicoherent] [ℰ.IsFiniteType]
    [𝒬.IsQuasicoherent] [𝒬.IsFiniteType]
    {ρℰ : G →* End ℰ} {ρ𝒬 : G →* End 𝒬} {φ : ℰ ⟶ 𝒬} (hφ : SheafEquivariant ρℰ ρ𝒬 φ)
    (hsplit : ∀ y : Y, ∃ s :
      AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (𝒬.presheaf.stalk y) →+
      AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (ℰ.presheaf.stalk y),
      (∀ (a : Γ(Y, ⊤)) x, s (globalToCompletedStalk Y y a • x) =
        globalToCompletedStalk Y y a • s x) ∧
      (∀ g x, s (adicCompletionAction _ (stalkAction y ρ𝒬) g x) =
        adicCompletionAction _ (stalkAction y ρℰ) g (s x)) ∧
      ∀ x, AdicCompletion.map _ (φ.stalkₗ y) (s x) = x) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, Function.Surjective
      (isotypicMap ψ (sections_isEquivariant ⊤
        (tensorLeft_sheafEquivariant (TauCeti.tensorPow ℒ k).obj hφ))) :=
  exists_surjective_isotypic_globalSections_twist j ℒ hd hℒ ψ hφ fun y ↦ by
    obtain ⟨s, hs_smul, hs_eq, hfs⟩ := hsplit y
    rw [← globalToCompletedStalk_comp_char ψ y]
    exact surjective_isotypicMap_of_restricted_split (globalToCompletedStalk Y y) ψ
      (adicCompletion_isEquivariant _ (stalk_isEquivariant y hφ)) hs_smul hs_eq hfs

/-- **Graded / quotient-space packaging (`Sil24 Prop 8.2`):** given `G`-equivariant restriction maps
`res k : A k →ₗ[Γ(Y, ⊤)] B k` identified in each residue class `r mod m` (`m ≥ 1`) with
`Γ(ℒ^{⊗q} ⊗ ℰ_r, ⊤) → Γ(ℒ^{⊗q} ⊗ 𝒬_r, ⊤)` whose completed stalks admit `Γ(Y, ⊤)`-linear
`G`-equivariant splittings, `(res k)^ψ` is surjective for all `k ≫ 0` (without inverting `|G|` or
`2`). -/
theorem exists_surjective_isotypic_restriction_twist
    (ℒ : InvertibleSheaf Y) {d : ℕ} (hd : 0 < d)
    (hℒ : Nonempty ((TauCeti.tensorPow ℒ d).obj ≅
      (Scheme.Modules.pullback j).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) 1)))
    {G : Type*} [Monoid G] [Finite G] (ψ : G →* Γ(Y, ⊤)ˣ)
    {m : ℕ} (hm : 0 < m)
    {A B : ℕ → Type*} [∀ k, AddCommGroup (A k)] [∀ k, Module Γ(Y, ⊤) (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, Module Γ(Y, ⊤) (B k)]
    {ρA : ∀ k, G →* Module.End Γ(Y, ⊤) (A k)} {ρB : ∀ k, G →* Module.End Γ(Y, ⊤) (B k)}
    {res : ∀ k, A k →ₗ[Γ(Y, ⊤)] B k} (hres : ∀ k, IsEquivariant (ρA k) (ρB k) (res k))
    (ℰ 𝒬 : Fin m → Y.Modules) [∀ r, (ℰ r).IsQuasicoherent] [∀ r, (ℰ r).IsFiniteType]
    [∀ r, (𝒬 r).IsQuasicoherent] [∀ r, (𝒬 r).IsFiniteType]
    (ρℰ : ∀ r, G →* End (ℰ r)) (ρ𝒬 : ∀ r, G →* End (𝒬 r))
    (φ : ∀ r, ℰ r ⟶ 𝒬 r) (hφ : ∀ r, SheafEquivariant (ρℰ r) (ρ𝒬 r) (φ r))
    (hsplit : ∀ (r : Fin m) (y : Y), ∃ s :
      AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) ((𝒬 r).presheaf.stalk y) →+
      AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) ((ℰ r).presheaf.stalk y),
      (∀ (a : Γ(Y, ⊤)) x, s (globalToCompletedStalk Y y a • x) =
        globalToCompletedStalk Y y a • s x) ∧
      (∀ g x, s (adicCompletionAction _ (stalkAction y (ρ𝒬 r)) g x) =
        adicCompletionAction _ (stalkAction y (ρℰ r)) g (s x)) ∧
      ∀ x, AdicCompletion.map _ ((φ r).stalkₗ y) (s x) = x)
    (eA : ∀ (q : ℕ) (r : Fin m),
      A (m * q + r.1) ≃ₗ[Γ(Y, ⊤)] Γ((TauCeti.tensorPow ℒ q).obj ⊗ ℰ r, ⊤))
    (eB : ∀ (q : ℕ) (r : Fin m),
      B (m * q + r.1) ≃ₗ[Γ(Y, ⊤)] Γ((TauCeti.tensorPow ℒ q).obj ⊗ 𝒬 r, ⊤))
    (heA : ∀ (q : ℕ) (r : Fin m),
      IsEquivariant (ρA (m * q + r.1)) (sectionsAction ⊤ (tensorLeftAction _ (ρℰ r)))
        (eA q r).toLinearMap)
    (heB : ∀ (q : ℕ) (r : Fin m),
      IsEquivariant (ρB (m * q + r.1)) (sectionsAction ⊤ (tensorLeftAction _ (ρ𝒬 r)))
        (eB q r).toLinearMap)
    (hcomm : ∀ (q : ℕ) (r : Fin m),
      (eB q r).toLinearMap ∘ₗ res (m * q + r.1) =
        ((sectionsFunctor ⊤).map ((tensorLeft (TauCeti.tensorPow ℒ q).obj).map (φ r))).hom ∘ₗ
          (eA q r).toLinearMap) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, Function.Surjective (isotypicMap ψ (hres k)) := by
  have hrem (r : Fin m) :=
    exists_surjective_isotypic_globalSections_twist_of_split j ℒ hd hℒ ψ (hφ r) (hsplit r)
  choose q₀ hq₀ using hrem
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hstep : ∀ (q : ℕ) (r : Fin m), q₀ r ≤ q →
      Function.Surjective (isotypicMap ψ (hres (m * q + r.1))) := fun q r hq y ↦ by
    obtain ⟨x, hx⟩ := hq₀ r q hq (isotypicEquiv ψ (eB q r) (heB q r) y)
    refine ⟨(isotypicEquiv ψ (eA q r) (heA q r)).symm x,
      (isotypicEquiv ψ (eB q r) (heB q r)).injective ?_⟩
    apply Subtype.ext
    have h1 := LinearMap.congr_fun (hcomm q r)
      ((isotypicEquiv ψ (eA q r) (heA q r)).symm x : A (m * q + r.1))
    have h2 : eA q r ((isotypicEquiv ψ (eA q r) (heA q r)).symm x : A (m * q + r.1)) = x.1 :=
      congrArg Subtype.val ((isotypicEquiv ψ (eA q r) (heA q r)).apply_symm_apply x)
    change eB q r (res (m * q + r.1) _) =
      ((sectionsFunctor ⊤).map ((tensorLeft (TauCeti.tensorPow ℒ q).obj).map (φ r))).hom
        (eA q r _) at h1
    rw [h2] at h1
    exact h1.trans (congrArg Subtype.val hx)
  refine ⟨m * Finset.univ.sup' Finset.univ_nonempty q₀, fun k hk ↦ ?_⟩
  let q := k / m
  let r : Fin m := ⟨k % m, Nat.mod_lt k hm⟩
  have hq : q₀ r ≤ q :=
    (Finset.le_sup' q₀ (Finset.mem_univ r)).trans
      ((Nat.le_div_iff_mul_le hm).mpr (by simpa [mul_comm] using hk))
  have hqr : m * q + r.1 = k := Nat.div_add_mod k m
  exact hqr ▸ hstep q r hq

end ProjectiveSerre

end Lib.HilbertModularForms.Silliman
