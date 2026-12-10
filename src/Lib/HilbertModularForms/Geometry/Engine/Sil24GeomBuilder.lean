module

public import Lib.HilbertModularForms.Geometry.Engine.ProjSpaceSymBridge
public import Lib.HilbertModularForms.Interface.GeometricHMFEngine
import Lib.HilbertModularForms.Geometry.Engine.CuspSkyscraperSheaf
import Mathlib.Tactic.TypeStar

/-!
# Direct Builder for `Sil24Prop82Geom` from Minimal-Compactification & Boundary-Cusp Data

Packages the minimal geometric input `LevelOneMinimalData D 𝔫 ε O ζ hζ R` (a projective closed
subscheme `Y ↪ ProjSpace T ⨯ Spec R` over Noetherian `R`, ample `ℒ`, closed boundary immersion
`iBdry : Z ⟶ Y` with `iBdry^* ℒ ≅ 𝒪_Z`, `G_𝔫⁺`-equivariant restriction `φ : ℰ r ⟶ (iBdry)_* MBdry r`,
and completed-stalk splittings ONLY at cusp points `y ∈ Set.range iBdry.base`) and builds
`Sil24Prop82Geom D 𝔫 ε O ζ hζ R` automatically via `ProjSpaceSymBridge` and `CuspSkyscraperSheaf`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  NumberField New TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms.Silliman
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

/-- Pushforward of a `G`-action on `M : Z.Modules` along `i : Z ⟶ Y`. -/
def pushforwardAction {Z Y : Scheme.{0}} {G : Type*} [Monoid G] (i : Z ⟶ Y)
    {M : Z.Modules} (ρM : G →* CategoryTheory.End M) :
    G →* CategoryTheory.End ((pushforward i).obj M) where
  toFun g := CategoryTheory.End.of ((pushforward i).map (ρM g).asHom)
  map_one' := by
    apply CategoryTheory.End.ext
    change (pushforward i).map (ρM 1).asHom = _
    simp [CategoryTheory.End.one_asHom]
  map_mul' g h := by
    apply CategoryTheory.End.ext
    change (pushforward i).map (ρM (g * h)).asHom =
      (pushforward i).map (ρM h).asHom ≫ (pushforward i).map (ρM g).asHom
    rw [map_mul, CategoryTheory.End.mul_asHom, Functor.map_comp]

/-- Closed immersion `Y ⟶ Proj (Sym_R (T →₀ R))` extracted from `i : Y ⟶ ProjSpace T ⨯ Spec R`. -/
def sil24ProjSymImmersion (R T : Type) [CommRing R] [Finite T] {Y : Scheme.{0}}
    (i : Y ⟶ ProjSpace T ⨯ Spec (.of R)) [IsClosedImmersion i] :
    Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (T →₀ R)) :=
  Classical.choose (exists_closedImmersion_projSym_of_closed_in_projSpace_prod R T i)

/-- Compact minimal-compactification + boundary-cusp input bundle generating `Sil24Prop82Geom`. -/
structure LevelOneMinimalData {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} (D : AlgHMFData p F P)
    (𝔫 : (Ideal (𝓞 F))⁰) (ε : Fin 2)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O]
    [Module.Finite ℤ_[p] O] (ζ : O) (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫))
    (R : Type) [CommRing R] [IsNoetherianRing R] [Algebra ℤ_[p] R] [Algebra O R]
    [IsScalarTower ℤ_[p] O R] : Type 1 where
  T : Type
  [instFiniteT : Finite T]
  Y : Scheme.{0}
  [instOverR : Y.Over (Spec (.of R))]
  i : Y ⟶ ProjSpace T ⨯ Spec (.of R)
  [instClosedI : IsClosedImmersion i]
  hi_spec : i ≫ prod.snd = Y ↘ Spec (.of R)
  eR : R →+* Γ(Y, ⊤)
  ℒ : InvertibleSheaf Y
  d : ℕ
  hd : 0 < d
  hℒ : Nonempty ((TauCeti.tensorPow ℒ d).obj ≅
    (Scheme.Modules.pullback (sil24ProjSymImmersion R T i)).obj
      (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (T →₀ R)) 1))
  Z : Scheme.{0}
  iBdry : Z ⟶ Y
  [instClosedZ : IsClosedImmersion iBdry]
  htrivBdry : Nonempty ((InvertibleSheaf.pullback iBdry).obj ℒ ≅ InvertibleSheaf.trivial Z)
  m : ℕ
  hm : 0 < m
  A : ℕ → Type
  B : ℕ → Type
  [instAddA : ∀ k, AddCommGroup (A k)]
  [instModA : ∀ k, Module Γ(Y, ⊤) (A k)]
  [instAddB : ∀ k, AddCommGroup (B k)]
  [instModB : ∀ k, Module Γ(Y, ⊤) (B k)]
  ρA : ∀ k, NarrowRayClassGroup 𝔫 →* Module.End Γ(Y, ⊤) (A k)
  ρB : ∀ k, NarrowRayClassGroup 𝔫 →* Module.End Γ(Y, ⊤) (B k)
  res : ∀ k, A k →ₗ[Γ(Y, ⊤)] B k
  hres : ∀ k, IsEquivariant (ρA k) (ρB k) (res k)
  ℰ : Fin m → Y.Modules
  MBdry : Fin m → Z.Modules
  [instQcohℰ : ∀ r, (ℰ r).IsQuasicoherent]
  [instFTℰ : ∀ r, (ℰ r).IsFiniteType]
  [instQcohMBdry : ∀ r, (MBdry r).IsQuasicoherent]
  [instFTMBdry : ∀ r, (MBdry r).IsFiniteType]
  ρℰ : ∀ r, NarrowRayClassGroup 𝔫 →* CategoryTheory.End (ℰ r)
  ρMBdry : ∀ r, NarrowRayClassGroup 𝔫 →* CategoryTheory.End (MBdry r)
  φ : ∀ r, ℰ r ⟶ (pushforward iBdry).obj (MBdry r)
  hφ : ∀ r, SheafEquivariant (ρℰ r) (pushforwardAction iBdry (ρMBdry r)) (φ r)
  hsplit_cusp : ∀ (r : Fin m) (y : Y), y ∈ Set.range iBdry.base →
    ∃ s : AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))
        (((pushforward iBdry).obj (MBdry r)).presheaf.stalk y) →+
      AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) ((ℰ r).presheaf.stalk y),
      (∀ (a : Γ(Y, ⊤)) x, s (globalToCompletedStalk Y y a • x) =
        globalToCompletedStalk Y y a • s x) ∧
      (∀ g x, s (adicCompletionAction _ (stalkAction y (pushforwardAction iBdry (ρMBdry r))) g x) =
        adicCompletionAction _ (stalkAction y (ρℰ r)) g (s x)) ∧
      ∀ x, AdicCompletion.map _ ((φ r).stalkₗ y) (s x) = x
  eA : ∀ (q : ℕ) (r : Fin m), A (m * q + r.1) ≃ₗ[Γ(Y, ⊤)] Γ((TauCeti.tensorPow ℒ q).obj ⊗ ℰ r, ⊤)
  eB : ∀ (q : ℕ) (r : Fin m),
    B (m * q + r.1) ≃ₗ[Γ(Y, ⊤)] Γ((TauCeti.tensorPow ℒ q).obj ⊗ (pushforward iBdry).obj (MBdry r), ⊤)
  heA : ∀ (q : ℕ) (r : Fin m), IsEquivariant (ρA (m * q + r.1))
    (sectionsAction ⊤ (tensorLeftAction _ (ρℰ r))) (eA q r).toLinearMap
  heB : ∀ (q : ℕ) (r : Fin m), IsEquivariant (ρB (m * q + r.1))
    (sectionsAction ⊤ (tensorLeftAction _ (pushforwardAction iBdry (ρMBdry r)))) (eB q r).toLinearMap
  hcomm : ∀ (q : ℕ) (r : Fin m), (eB q r).toLinearMap ∘ₗ res (m * q + r.1) =
    ((sectionsFunctor ⊤).map ((tensorLeft (TauCeti.tensorPow ℒ q).obj).map (φ r))).hom ∘ₗ
      (eA q r).toLinearMap
  ιA : ∀ k, A k → D.AlgHMF (2 * k + ε.1) 𝔫 R
  ιA_smul : ∀ k (r : R) (a : A k), ιA k (eR r • a) = D.mapAlg (Algebra.lmul ℤ_[p] R r) (ιA k a)
  ιA_diamond : ∀ k (g : NarrowRayClassGroup 𝔫) (a : A k),
    ιA k (ρA k g a) = D.diamondAlg (2 * k + ε.1) 𝔫 R g (ιA k a)
  eB_cusp : ∀ k, B k ≃ C_pkSpace p (2 * k + ε.1) 𝔫 R
  eB_smul : ∀ k (r : R) (b : B k), eB_cusp k (eR r • b) = r • eB_cusp k b
  eB_diamond : ∀ k (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (b : B k),
    (eB_cusp k (ρB k (rayClassMk (narrowRayModulus 𝔫) 𝔞) b)).1 =
      diamondCusp 𝔫 𝔞 R (eB_cusp k b).1
  hcompat : ∀ k (a : A k), D.constAlg (2 * k + ε.1) 𝔫 O ζ hζ R (ιA k a) = (eB_cusp k (res k a)).1

attribute [instance] LevelOneMinimalData.instFiniteT LevelOneMinimalData.instOverR
  LevelOneMinimalData.instClosedI LevelOneMinimalData.instClosedZ LevelOneMinimalData.instAddA
  LevelOneMinimalData.instModA LevelOneMinimalData.instAddB LevelOneMinimalData.instModB
  LevelOneMinimalData.instQcohℰ LevelOneMinimalData.instFTℰ LevelOneMinimalData.instQcohMBdry
  LevelOneMinimalData.instFTMBdry

theorem nonempty_sil24Prop82Geom_of_minimalData {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [NumberField F] [NumberField.IsTotallyReal F] {P : PolarizationData F} {D : AlgHMFData p F P}
    {𝔫 : (Ideal (𝓞 F))⁰} {ε : Fin 2}
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O]
    [Module.Finite ℤ_[p] O] {ζ : O} {hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫)}
    {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℤ_[p] R] [Algebra O R]
    [IsScalarTower ℤ_[p] O R] (G : LevelOneMinimalData D 𝔫 ε O ζ hζ R) :
    Nonempty (Sil24Prop82Geom D 𝔫 ε O ζ hζ R) := by
  have : G.Y.IsProjectiveOver R :=
    isProjectiveOver_of_closed_in_projSpace_prod R G.T G.i G.hi_spec
  have : IsLocallyNoetherian G.Y := isLocallyNoetherian_of_isProjectiveOver R
  have : IsClosedImmersion (sil24ProjSymImmersion R G.T G.i) :=
    (Classical.choose_spec (exists_closedImmersion_projSym_of_closed_in_projSpace_prod R G.T G.i)).1
  have : Module.Finite R (G.T →₀ R) := Module.Finite.finsupp
  have : ∀ r, ((pushforward G.iBdry).obj (G.MBdry r)).IsQuasicoherent :=
    fun r ↦ (isQuasicoherent_and_isFiniteType_closedPushforward G.iBdry (G.MBdry r)).1
  have : ∀ r, ((pushforward G.iBdry).obj (G.MBdry r)).IsFiniteType :=
    fun r ↦ (isQuasicoherent_and_isFiniteType_closedPushforward G.iBdry (G.MBdry r)).2
  refine ⟨{
    M := G.T →₀ R
    Y := G.Y
    j := sil24ProjSymImmersion R G.T G.i
    eR := G.eR
    ℒ := G.ℒ
    d := G.d
    hd := G.hd
    hℒ := G.hℒ
    m := G.m
    hm := G.hm
    A := G.A
    B := G.B
    ρA := G.ρA
    ρB := G.ρB
    res := G.res
    hres := G.hres
    ℰ := G.ℰ
    𝒬 := fun r ↦ (pushforward G.iBdry).obj (G.MBdry r)
    ρℰ := G.ρℰ
    ρ𝒬 := fun r ↦ pushforwardAction G.iBdry (G.ρMBdry r)
    φ := G.φ
    hφ := G.hφ
    hsplit := fun r y ↦ by
      by_cases hy : y ∈ Set.range G.iBdry.base
      · exact G.hsplit_cusp r y hy
      · obtain ⟨s, hs, hfs⟩ := exists_equivariant_split_adicCompletion_off_closed
          G.iBdry (G.ρℰ r) (pushforwardAction G.iBdry (G.ρMBdry r)) (G.φ r) hy
        exact ⟨s.toAddMonoidHom, fun a x ↦ s.map_smul _ x,
          fun g x ↦ LinearMap.congr_fun (hs g) x, fun x ↦ LinearMap.congr_fun hfs x⟩
    eA := G.eA
    eB := G.eB
    heA := G.heA
    heB := G.heB
    hcomm := G.hcomm
    ιA := G.ιA
    ιA_smul := G.ιA_smul
    ιA_diamond := G.ιA_diamond
    eB_cusp := G.eB_cusp
    eB_smul := G.eB_smul
    eB_diamond := G.eB_diamond
    hcompat := G.hcompat
  }⟩

end Lib.HilbertModularForms.Geometry.Engine
