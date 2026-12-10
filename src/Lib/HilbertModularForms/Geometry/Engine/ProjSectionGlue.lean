module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.LinearAlgebra.SymmetricAlgebra.GradedMap
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion

/-!
# Projective Minimal-Compactification Glue: `ShortExact`, Tensor Powers, Pushforward, and `Proj`

Reusable scheme-theoretic helpers built directly on `TauCeti.AlgebraicGeometry`:
1. Short exact sequence `0 → M → M → coker(· f) → 0` for `globalSectionsSmul f` (`AuxFullLevelGeom.hSE`),
   plus quasi-coherence and finite type of `cokernel`.
2. Period twisting isomorphism `(L^{⊗(m*q + r)}).obj ≅ ((L^{⊗m})^{⊗q}).obj ⊗ (L^{⊗r}).obj`
   (`AuxFullLevelGeom.eTwist`).
3. Closed immersion `Proj 𝒜 ⟶ Proj (Sym_R M)` from degree-1 generation and finite pushforward
   coherence (`Sil24Prop82Geom.instClosed`, `instQcoh𝒬`, `instFT𝒬`).
4. Bilinear multiplication of global sections `Γ(M, ⊤) →ₗ Γ(N, ⊤) →ₗ Γ(M ⊗ N, ⊤)` via
   `sectionsFunctorLaxBraided`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

universe u

/-- Bilinear multiplication on global sections induced by the lax monoidal structure of
`Scheme.Modules.sectionsFunctor ⊤`. -/
def mulGlobalSections {X : Scheme.{u}} (M N : X.Modules) :
    Γ(M, ⊤) →ₗ[Γ(X, ⊤)] (Γ(N, ⊤) →ₗ[Γ(X, ⊤)] Γ(M ⊗ N, ⊤)) :=
  TensorProduct.curry
    (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) M N).hom

theorem mulGlobalSections_natural {X : Scheme.{u}} {M M' N N' : X.Modules}
    (α : M ⟶ M') (β : N ⟶ N') (s : Γ(M, ⊤)) (t : Γ(N, ⊤)) :
    (α ⊗ₘ β).app ⊤ (mulGlobalSections M N s t) =
      mulGlobalSections M' N' (α.app ⊤ s) (β.app ⊤ t) := by
  have h := congrArg (fun φ ↦ φ.hom (s ⊗ₜ[Γ(X, ⊤)] t))
    (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor ⊤) α β)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h.symm

theorem mono_globalSectionsSmul_of_app_injective {X : Scheme.{u}} (M : X.Modules)
    (f : Γ(X, ⊤)) (hinj : ∀ U : X.Opens, Function.Injective ((M.globalSectionsSmul f).app U)) :
    Mono (M.globalSectionsSmul f) := by
  constructor
  intro K g₁ g₂ hg
  ext U x
  exact hinj U (by simpa using congrArg (fun φ : K ⟶ M ↦ φ.app U x) hg)

theorem shortExact_globalSectionsSmul_cokernel {X : Scheme.{u}} (M : X.Modules)
    (f : Γ(X, ⊤)) [Mono (M.globalSectionsSmul f)] :
    (ShortComplex.mk (M.globalSectionsSmul f) (cokernel.π (M.globalSectionsSmul f))
      (cokernel.condition (M.globalSectionsSmul f))).ShortExact :=
  TauCeti.cokernelSequence_shortExact (M.globalSectionsSmul f)

theorem isQuasicoherent_cokernel_globalSectionsSmul {X : Scheme.{u}} (M : X.Modules)
    [M.IsQuasicoherent] (f : Γ(X, ⊤)) :
    (cokernel (M.globalSectionsSmul f)).IsQuasicoherent :=
  inferInstance

theorem isFiniteType_cokernel_of_isFiniteType {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] [N.IsFiniteType] (g : M ⟶ N) :
    (cokernel g).IsFiniteType :=
  inferInstance

theorem nonempty_tensorPow_period_iso {X : Scheme.{u}} (L : InvertibleSheaf X)
    (m q : ℕ) (r : Fin m) :
    Nonempty ((TauCeti.tensorPow L (m * q + r.1)).obj ≅
      (TauCeti.tensorPow (TauCeti.tensorPow L m) q).obj ⊗ (TauCeti.tensorPow L r.1).obj) := by
  obtain ⟨e1⟩ := InvertibleSheaf.nonempty_tensorPow_add_iso L (m * q) r.1
  obtain ⟨e2⟩ := InvertibleSheaf.nonempty_tensorPow_tensorPow_iso L m q
  let e3 := (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso
    ((TauCeti.tensorPow L (m * q)).tensorProductIsoTensor (TauCeti.tensorPow L r.1))
  exact ⟨e1 ≪≫ e3 ≪≫ whiskerRightIso e2.symm _⟩

theorem isClosedImmersion_proj_of_degOne_gen {R A M : Type u} [CommRing R] [CommRing A]
    [AddCommMonoid M] [Module R M] [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {f : M →ₗ[R] 𝒜 1}
    (hf : ∀ i, 0 < i → (𝒜 i : Set A) ⊆ Algebra.adjoin R (Set.range fun m ↦ (f m : A))) :
    IsClosedImmersion (Proj.map (SymmetricAlgebra.gradedLift R 𝒜 f)
      (HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _ fun i hi ↦
        (hf i hi).trans (SymmetricAlgebra.adjoin_range_subset_range_gradedLift R 𝒜 f))) :=
  Proj.isClosedImmersion_map_gradedLift 𝒜 hf

theorem isQuasicoherent_and_isFiniteType_pushforward_of_isFinite {X Y : Scheme.{u}}
    [IsLocallyNoetherian Y] (f : X ⟶ Y) [IsFinite f] (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] :
    ((Scheme.Modules.pushforward f).obj M).IsQuasicoherent ∧
      ((Scheme.Modules.pushforward f).obj M).IsFiniteType :=
  ⟨Scheme.Modules.isQuasicoherent_pushforward M f, inferInstance⟩

end Lib.HilbertModularForms.Geometry.Engine
