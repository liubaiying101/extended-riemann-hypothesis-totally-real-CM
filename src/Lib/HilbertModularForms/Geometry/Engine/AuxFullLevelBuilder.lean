module

public import Lib.HilbertModularForms.Geometry.Engine.ProjSectionGlue
public import Lib.HilbertModularForms.Geometry.Engine.ProjSpaceSymBridge
public import Lib.HilbertModularForms.Interface.GeometricHMFEngine

/-!
# Direct Builder for `AuxFullLevelGeom` from Full-Level Minimal-Compactification Data

Packages the minimal geometric input `FullLevelMinimalData D` (a projective closed subscheme
`Y_N ↪ ProjSpace T ⨯ Spec O_N` with Hodge invertible sheaf `ω`, `p`-torsion-free sections,
mod-`p` Hasse powers, `qexpFull`, `constFull`, and finite group `Δ`-descent) and builds
`AuxFullLevelGeom D` directly via `ProjSpaceSymBridge` and `ProjSectionGlue`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  IsDedekindDomain.FiniteAdeleRing NumberField New TauCeti TauCeti.AlgebraicGeometry
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

/-- Closed immersion `Y ⟶ Proj (Sym_R (T →₀ R))` canonically extracted from a closed immersion
into `ProjSpace T ⨯ Spec R` via `ProjSpaceSymBridge`. -/
def projSymImmersionOfProjSpace (R T : Type) [CommRing R] [Finite T] {Y : Scheme.{0}}
    (i : Y ⟶ ProjSpace T ⨯ Spec (.of R)) [IsClosedImmersion i] :
    Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (T →₀ R)) :=
  Classical.choose (exists_closedImmersion_projSym_of_closed_in_projSpace_prod R T i)

theorem isClosedImmersion_projSymImmersionOfProjSpace (R T : Type) [CommRing R] [Finite T]
    {Y : Scheme.{0}} (i : Y ⟶ ProjSpace T ⨯ Spec (.of R)) [IsClosedImmersion i] :
    IsClosedImmersion (projSymImmersionOfProjSpace R T i) :=
  (Classical.choose_spec (exists_closedImmersion_projSym_of_closed_in_projSpace_prod R T i)).1

/-- Bilinear section multiplication on `TauCeti.tensorPow ω k` using `ProjSectionGlue`. -/
def fullLevelMul {Y : Scheme.{0}} (ω : InvertibleSheaf Y) {k₁ k₂ : ℕ}
    (x : Γ((TauCeti.tensorPow ω k₁).obj, ⊤)) (y : Γ((TauCeti.tensorPow ω k₂).obj, ⊤)) :
    Γ((TauCeti.tensorPow ω (k₁ + k₂)).obj, ⊤) :=
  let e : (TauCeti.tensorPow ω (k₁ + k₂)).obj ≅
      (TauCeti.tensorPow ω k₁).obj ⊗ (TauCeti.tensorPow ω k₂).obj :=
    (InvertibleSheaf.nonempty_tensorPow_add_iso ω k₁ k₂).some ≪≫
      InvertibleSheaf.tensorProductObjIso _ _
  (e.inv.app ⊤).hom
    (mulGlobalSections (TauCeti.tensorPow ω k₁).obj (TauCeti.tensorPow ω k₂).obj x y)

/-- Compact minimal-compactification input bundle generating `AuxFullLevelGeom D`. -/
structure FullLevelMinimalData {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} (D : AlgHMFData p F P) : Type 1 where
  O_N : Type
  [instCommRingON : CommRing O_N]
  [instIsDomainON : IsDomain O_N]
  [instIsDVRON : IsDiscreteValuationRing O_N]
  [instAlgON : Algebra ℤ_[p] O_N]
  [instFinON : Module.Finite ℤ_[p] O_N]
  T : Type
  [instFiniteT : Finite T]
  Y_N : Scheme.{0}
  i_N : Y_N ⟶ ProjSpace T ⨯ Spec (.of O_N)
  [instClosedI : IsClosedImmersion i_N]
  ω : InvertibleSheaf Y_N
  m_N : ℕ
  hm_N : 0 < m_N
  d_N : ℕ
  hd_N : 0 < d_N
  hω_ample : Nonempty
    ((TauCeti.tensorPow (TauCeti.tensorPow ω m_N) d_N).obj ≅
      (Scheme.Modules.pullback (projSymImmersionOfProjSpace O_N T i_N)).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule O_N (T →₀ O_N)) 1))
  hMonoP : ∀ k : ℕ, Mono ((TauCeti.tensorPow ω k).obj.globalSectionsSmul (p : Γ(Y_N, ⊤)))
  hasseFullPow : ∀ n : ℕ,
    Γ(cokernel ((TauCeti.tensorPow ω (n * (p - 1))).obj.globalSectionsSmul (p : Γ(Y_N, ⊤))), ⊤)
  qexpFull : ∀ k : ℕ, Γ((TauCeti.tensorPow ω k).obj, ⊤) →ₗ[ℤ] QExpansion F O_N
  constFull : ∀ k : ℕ, Γ((TauCeti.tensorPow ω k).obj, ⊤) →ₗ[ℤ] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O_N)
  qexpFull_mulFull : ∀ {k₁ k₂ : ℕ}
    (x : Γ((TauCeti.tensorPow ω k₁).obj, ⊤)) (y : Γ((TauCeti.tensorPow ω k₂).obj, ⊤)),
    qexpFull (k₁ + k₂) (fullLevelMul ω x y) = QExpansion.mul P (qexpFull k₁ x) (qexpFull k₂ y)
  constFull_mulFull : ∀ {k₁ k₂ : ℕ}
    (x : Γ((TauCeti.tensorPow ω k₁).obj, ⊤)) (y : Γ((TauCeti.tensorPow ω k₂).obj, ⊤))
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
    constFull (k₁ + k₂) (fullLevelMul ω x y) g = constFull k₁ x g * constFull k₂ y g
  lift_hasseFullPow_mod_p : ∀ (n : ℕ) (A₀ : Γ((TauCeti.tensorPow ω (n * (p - 1))).obj, ⊤)),
    (cokernel.π ((TauCeti.tensorPow ω (n * (p - 1))).obj.globalSectionsSmul (p : Γ(Y_N, ⊤)))).app ⊤
      A₀ = hasseFullPow n →
    (∀ 𝔪 : (Ideal (𝓞 F))⁰, (p : O_N) ∣ (qexpFull _ A₀).coeff 𝔪) ∧
    (∀ c : NarrowClassGroup F, (p : O_N) ∣ (qexpFull _ A₀).const c - 1) ∧
    (∀ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], (p : O_N) ∣ constFull _ A₀ g - 1)
  Δ : Type
  [instGroupΔ : Group Δ]
  [instFiniteΔ : Finite Δ]
  act : ∀ k : ℕ, Δ →* Module.End ℤ (Γ((TauCeti.tensorPow ω k).obj, ⊤))
  act_preserves_one_mod : ∀ (k : ℕ), Even k → ∀ (r : ℕ) (δ : Δ)
    (A : Γ((TauCeti.tensorPow ω k).obj, ⊤)),
    (∀ 𝔪, (p : O_N) ^ r ∣ (qexpFull k A).coeff 𝔪) →
    (∀ c, (p : O_N) ^ r ∣ (qexpFull k A).const c - 1) →
    (∀ g, (p : O_N) ^ r ∣ constFull k A g - 1) →
    (∀ 𝔪, (p : O_N) ^ r ∣ (qexpFull k (act k δ A)).coeff 𝔪) ∧
    (∀ c, (p : O_N) ^ r ∣ (qexpFull k (act k δ A)).const c - 1) ∧
    (∀ g, (p : O_N) ^ r ∣ constFull k (act k δ A) g - 1)
  descend_invariants : ∀ (k : ℕ), Even k → 1 ≤ k → ∀ (S : Γ((TauCeti.tensorPow ω k).obj, ⊤)),
    (∀ δ : Δ, act k δ S = S) → ∃ S₁ : D.AlgHMF k 1 ℤ_[p],
      (∀ a : NarrowRayClassGroup 1, D.diamondAlg k 1 ℤ_[p] a S₁ = S₁) ∧
      QExpansion.map (algebraMap ℤ_[p] O_N) (D.qexpAlg k 1 ℤ_[p] S₁) = qexpFull k S ∧
      ∀ g, algebraMap ℤ_[p] O_N
        (D.constAlg k 1 ℤ_[p] 1 (isPrimitiveRoot_one_cuspRootOrder_one p ℤ_[p]) ℤ_[p] S₁ g) =
        constFull k S g

attribute [instance] FullLevelMinimalData.instCommRingON FullLevelMinimalData.instIsDomainON
  FullLevelMinimalData.instIsDVRON FullLevelMinimalData.instAlgON FullLevelMinimalData.instFinON
  FullLevelMinimalData.instFiniteT FullLevelMinimalData.instClosedI FullLevelMinimalData.instGroupΔ
  FullLevelMinimalData.instFiniteΔ

theorem nonempty_auxFullLevelGeom_of_minimalData {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [NumberField F] [NumberField.IsTotallyReal F] {P : PolarizationData F} {D : AlgHMFData p F P}
    (G : FullLevelMinimalData D) :
    Nonempty (AuxFullLevelGeom D) := by
  have : ∀ k : ℕ, Mono ((TauCeti.tensorPow G.ω k).obj.globalSectionsSmul (p : Γ(G.Y_N, ⊤))) :=
    G.hMonoP
  exact ⟨{
    O_N := G.O_N
    M_N := G.T →₀ G.O_N
    instFinMN := Module.Finite.finsupp
    Y_N := G.Y_N
    j_N := projSymImmersionOfProjSpace G.O_N G.T G.i_N
    instClosedN := isClosedImmersion_projSymImmersionOfProjSpace G.O_N G.T G.i_N
    ℒ_N := TauCeti.tensorPow G.ω G.m_N
    d_N := G.d_N
    hd_N := G.hd_N
    hℒ_N := G.hω_ample
    m_N := G.m_N
    hm_N := G.hm_N
    ℒ' := fun k ↦ TauCeti.tensorPow G.ω k
    eTwist := fun q r ↦ (nonempty_tensorPow_period_iso G.ω G.m_N q r).some
    𝒬' := fun k ↦
      cokernel ((TauCeti.tensorPow G.ω k).obj.globalSectionsSmul (p : Γ(G.Y_N, ⊤)))
    instQcoh𝒬' := fun k ↦
      isQuasicoherent_cokernel_globalSectionsSmul (TauCeti.tensorPow G.ω k).obj (p : Γ(G.Y_N, ⊤))
    instFT𝒬' := fun k ↦
      isFiniteType_cokernel_of_isFiniteType
        ((TauCeti.tensorPow G.ω k).obj.globalSectionsSmul (p : Γ(G.Y_N, ⊤)))
    π_p := fun k ↦
      cokernel.π ((TauCeti.tensorPow G.ω k).obj.globalSectionsSmul (p : Γ(G.Y_N, ⊤)))
    hSE := fun k ↦ ⟨(TauCeti.tensorPow G.ω k).obj.globalSectionsSmul (p : Γ(G.Y_N, ⊤)),
      cokernel.condition _,
      shortExact_globalSectionsSmul_cokernel (TauCeti.tensorPow G.ω k).obj (p : Γ(G.Y_N, ⊤))⟩
    mulFull := fullLevelMul G.ω
    hasseFullPow := G.hasseFullPow
    qexpFull := G.qexpFull
    constFull := G.constFull
    qexpFull_mulFull := G.qexpFull_mulFull
    constFull_mulFull := G.constFull_mulFull
    lift_hasseFullPow_mod_p := G.lift_hasseFullPow_mod_p
    Δ := G.Δ
    act := G.act
    act_preserves_one_mod := G.act_preserves_one_mod
    descend_invariants := G.descend_invariants
  }⟩

end Lib.HilbertModularForms.Geometry.Engine
