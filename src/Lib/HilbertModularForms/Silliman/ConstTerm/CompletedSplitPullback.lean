module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CompletedStalkSplitO
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormalCodimTwo
import Lib.HilbertModularForms.Silliman.ConstTerm.AdicCofinalModule
import Mathlib.Tactic.TypeStar

/-!
# Pullback of Completed-Stalk Splittings Along Stalkwise Finite Free Morphisms

Let `p : Y' ⟶ Y` be a morphism of schemes and `y' : Y'` a point such that the stalk map
`𝒪_{Y,p(y')} → 𝒪_{Y',y'}` is finite free with basis `b`, the closed fibre is Artinian
(`𝔪_{y'} ^ d ≤ 𝔪_{p(y')} 𝒪_{Y',y'}`), and every global function of `Y'` has, at `y'`, a matrix in
the basis `b` with entries germs of global functions of `Y` (`FiniteFreeStalkData p y'`).

Then every `Γ(Y, ⊤)`-linear `G`-equivariant completed-stalk splitting of `φ : ℰ ⟶ 𝒬` at `p(y')`
pulls back to a `Γ(Y', ⊤)`-linear `G`-equivariant completed-stalk splitting of `p^* φ` at `y'`
(`hasCompletedStalkSplit_pullback`). No coherence hypotheses on `ℰ`, `𝒬` are needed: the stalk of
a pullback is computed by `TauCeti.SheafOfModules.pullbackStalkEquiv`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory TauCeti
  Lib.HilbertModularForms.Silliman
open scoped TensorProduct
open AdicCompletion

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section Abstract

/-- **Transport of a completed splitting to a base-changed model.** Abstract form of
`exists_split_baseChange_of_basis_cofinal` in which the base changes `A' ⊗[A] E`, `A' ⊗[A] Q` are
replaced by `A'`-modules `E'`, `Q'` identified with them. -/
theorem exists_completedSplit_of_baseChange_equiv
    {A A' : Type*} [CommRing A] [CommRing A'] [Algebra A A'] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι A A') (I : Ideal A) {K : Ideal A'}
    (hIK : I.map (algebraMap A A') ≤ K) {d : ℕ} (hKI : K ^ d ≤ I.map (algebraMap A A'))
    {E Q : Type*} [AddCommGroup E] [Module A E] [AddCommGroup Q] [Module A Q]
    {E' Q' : Type*} [AddCommGroup E'] [Module A' E'] [AddCommGroup Q'] [Module A' Q']
    (εE : A' ⊗[A] E ≃ₗ[A'] E') (εQ : A' ⊗[A] Q ≃ₗ[A'] Q')
    (f : E →ₗ[A] Q) (f' : E' →ₗ[A'] Q')
    (hf : f' ∘ₗ εE.toLinearMap = εQ.toLinearMap ∘ₗ f.baseChange A')
    (s : AdicCompletion I Q →+ AdicCompletion I E) (hs : ∀ x, map I f (s x) = x) :
    ∃ s' : AdicCompletion K Q' →+ AdicCompletion K E',
      (∀ x, map K f' (s' x) = x) ∧
      (∀ (gQ : Q →ₗ[A] Q) (gE : E →ₗ[A] E) (gQ' : Q' →ₗ[A'] Q') (gE' : E' →ₗ[A'] E'),
        gQ' ∘ₗ εQ.toLinearMap = εQ.toLinearMap ∘ₗ gQ.baseChange A' →
        gE' ∘ₗ εE.toLinearMap = εE.toLinearMap ∘ₗ gE.baseChange A' →
        (∀ x, s (map I gQ x) = map I gE (s x)) →
        ∀ x, s' (map K gQ' x) = map K gE' (s' x)) ∧
      (∀ t : A', (∀ j k x, s (b.coord j (t * b k) • x) = b.coord j (t * b k) • s x) →
        ∀ x, s' (t • x) = t • s' x) := by
  obtain ⟨s₀, hs₀, hg₀, ht₀⟩ := exists_split_baseChange_of_basis_cofinal b I hIK hKI f s hs
  have hinv : εQ.toLinearMap ∘ₗ εQ.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x ↦ εQ.apply_symm_apply x
  refine ⟨(map K εE.toLinearMap).toAddMonoidHom.comp
    (s₀.comp (map K εQ.symm.toLinearMap).toAddMonoidHom),
    fun x ↦ ?_, fun gQ gE gQ' gE' hQ hE hg x ↦ ?_, fun t ht x ↦ ?_⟩
  · change map K f' (map K εE.toLinearMap (s₀ (map K εQ.symm.toLinearMap x))) = x
    rw [map_comp_apply, hf, ← map_comp_apply, hs₀, map_comp_apply, hinv, map_id,
      LinearMap.id_apply]
  · change map K εE.toLinearMap (s₀ (map K εQ.symm.toLinearMap (map K gQ' x))) =
      map K gE' (map K εE.toLinearMap (s₀ (map K εQ.symm.toLinearMap x)))
    have hQ' : εQ.symm.toLinearMap ∘ₗ gQ' = gQ.baseChange A' ∘ₗ εQ.symm.toLinearMap := by
      refine LinearMap.ext fun z ↦ εQ.injective ?_
      have hz := LinearMap.congr_fun hQ (εQ.symm z)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hz ⊢
      exact hz
    have h1 : map K εQ.symm.toLinearMap (map K gQ' x) =
        map K (gQ.baseChange A') (map K εQ.symm.toLinearMap x) := by
      rw [map_comp_apply, map_comp_apply, hQ']
    have h2 (w : AdicCompletion K (A' ⊗[A] E)) : map K gE' (map K εE.toLinearMap w) =
        map K εE.toLinearMap (map K (gE.baseChange A') w) := by
      rw [map_comp_apply, map_comp_apply, hE]
    rw [h1, hg₀ gQ gE hg, h2]
  · change map K εE.toLinearMap (s₀ (map K εQ.symm.toLinearMap (t • x))) =
      t • map K εE.toLinearMap (s₀ (map K εQ.symm.toLinearMap x))
    rw [LinearMap.map_smul_of_tower, ht₀ t ht, LinearMap.map_smul_of_tower]

end Abstract

section SchemePullback

/-- The stalk `𝒪_{Y',y'}` as an algebra over `𝒪_{Y,p(y')}` through the stalk map of `p`
(in the form `TauCeti.SheafOfModules.stalkAlgebra` used by `pullbackStalkEquiv`). -/
abbrev stalkMapAlgebra {Y' Y : Scheme.{0}} (p : Y' ⟶ Y) (y' : Y') :
    Algebra (Y.presheaf.stalk (p.base y')) (Y'.presheaf.stalk y') :=
  TauCeti.SheafOfModules.stalkAlgebra (𝒪X := Y.sheaf) (𝒪Y := Y'.sheaf) (f := p.base)
    p.toRingCatSheafHom y'

/-- The commutative-ring stalk map of the underlying presheaf morphism is `Hom.stalkₗ`. -/
theorem stalkMapCommRing_val_eq_stalkₗ {X : Scheme.{0}} {M N : X.Modules} (ψ : M ⟶ N) (x : X) :
    PresheafOfModules.stalkMapCommRing (S := X.sheaf.obj) x ψ.val = ψ.stalkₗ x := by
  refine LinearMap.ext fun m ↦ ?_
  obtain ⟨U, hxU, a, rfl⟩ := M.presheaf.exists_germ_eq m
  exact (PresheafOfModules.stalkMapCommRing_germ x ψ.val U hxU a).trans
    (Hom.stalkₗ_germ ψ U x hxU a).symm

/-- Scalars of the base ring act on an adic completion through the completed ring. -/
theorem adicCompletion_algebraMap_smul {A : Type*} [CommRing A] (J : Ideal A) {M : Type*}
    [AddCommGroup M] [Module A M] (r : A) (x : AdicCompletion J M) :
    algebraMap A (AdicCompletion J A) r • x = r • x :=
  algebraMap_smul (AdicCompletion J A) r x

/-- **Stalkwise finite free data of `p : Y' ⟶ Y` at `y'`:** an `𝒪_{Y,p(y')}`-basis `b` of
`𝒪_{Y',y'}`, locality `𝔪_{p(y')} 𝒪_{Y',y'} ≤ 𝔪_{y'}` of the stalk map, an exponent `d` with
`𝔪_{y'} ^ d ≤ 𝔪_{p(y')} 𝒪_{Y',y'}`, and the fact that every
global function of `Y'` acts on `𝒪_{Y',y'}` through a `b`-matrix of germs of global functions of
`Y`. -/
structure FiniteFreeStalkData {Y' Y : Scheme.{0}} (p : Y' ⟶ Y) (y' : Y') : Type 1 where
  ι : Type
  [instFintype : Fintype ι]
  b : letI := stalkMapAlgebra p y'
    Module.Basis ι (Y.presheaf.stalk (p.base y')) (Y'.presheaf.stalk y')
  hle : letI := stalkMapAlgebra p y'
    (IsLocalRing.maximalIdeal (Y.presheaf.stalk (p.base y'))).map
        (algebraMap (Y.presheaf.stalk (p.base y')) (Y'.presheaf.stalk y')) ≤
      IsLocalRing.maximalIdeal (Y'.presheaf.stalk y')
  d : ℕ
  hpow : letI := stalkMapAlgebra p y'
    IsLocalRing.maximalIdeal (Y'.presheaf.stalk y') ^ d ≤
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk (p.base y'))).map
        (algebraMap (Y.presheaf.stalk (p.base y')) (Y'.presheaf.stalk y'))
  hΓ : letI := stalkMapAlgebra p y'
    ∀ (a' : Γ(Y', ⊤)) (j k : ι),
      b.coord j ((Y'.presheaf.germ ⊤ y' (TopologicalSpace.Opens.mem_top y')).hom a' * b k) ∈
        Set.range (Y.presheaf.germ ⊤ (p.base y') (TopologicalSpace.Opens.mem_top _)).hom

attribute [instance] FiniteFreeStalkData.instFintype

/-- **Pullback of completed-stalk splittings.** If `p : Y' ⟶ Y` is stalkwise finite free at `y'`
(`FiniteFreeStalkData p y'`), a `Γ(Y, ⊤)`-linear `G`-equivariant completed-stalk splitting of
`φ : ℰ ⟶ 𝒬` at `p(y')` induces one of `p^* φ` at `y'`. -/
theorem hasCompletedStalkSplit_pullback {Y' Y : Scheme.{0}} (p : Y' ⟶ Y) {G : Type*} [Monoid G]
    {ℰ 𝒬 : Y.Modules} (ρℰ : G →* CategoryTheory.End ℰ) (ρ𝒬 : G →* CategoryTheory.End 𝒬)
    (φ : ℰ ⟶ 𝒬) (y' : Y') (D : FiniteFreeStalkData p y')
    (h : HasCompletedStalkSplit ρℰ ρ𝒬 φ (p.base y')) :
    HasCompletedStalkSplit (pullbackAction p ρℰ) (pullbackAction p ρ𝒬)
      ((Scheme.Modules.pullback p).map φ) y' := by
  let _ := stalkMapAlgebra p y'
  obtain ⟨s, hsΓ, hsG, hs⟩ := h
  have nat {𝒜 ℬ : Y.Modules} (ψ : 𝒜 ⟶ ℬ) :
      ((Scheme.Modules.pullback p).map ψ).stalkₗ y' ∘ₗ
          (TauCeti.SheafOfModules.pullbackStalkEquiv (𝒪X := Y.sheaf) (𝒪Y := Y'.sheaf)
            (f := p.base) p.toRingCatSheafHom 𝒜 y').toLinearMap =
        (TauCeti.SheafOfModules.pullbackStalkEquiv (𝒪X := Y.sheaf) (𝒪Y := Y'.sheaf)
            (f := p.base) p.toRingCatSheafHom ℬ y').toLinearMap ∘ₗ
          (ψ.stalkₗ (p.base y')).baseChange (Y'.presheaf.stalk y') := by
    have h := TauCeti.SheafOfModules.pullbackStalkEquiv_naturality (𝒪X := Y.sheaf)
      (𝒪Y := Y'.sheaf) (f := p.base) p.toRingCatSheafHom 𝒜 y' ψ
    rw [stalkMapCommRing_val_eq_stalkₗ (X := Y) ψ (p.base y'),
      stalkMapCommRing_val_eq_stalkₗ (X := Y')
        ((SheafOfModules.pullback p.toRingCatSheafHom).map ψ) y'] at h
    exact h.symm
  obtain ⟨s', hs', hg', ht'⟩ := exists_completedSplit_of_baseChange_equiv D.b
    (IsLocalRing.maximalIdeal (Y.presheaf.stalk (p.base y'))) D.hle D.hpow
    (TauCeti.SheafOfModules.pullbackStalkEquiv (𝒪X := Y.sheaf) (𝒪Y := Y'.sheaf)
      (f := p.base) p.toRingCatSheafHom ℰ y')
    (TauCeti.SheafOfModules.pullbackStalkEquiv (𝒪X := Y.sheaf) (𝒪Y := Y'.sheaf)
      (f := p.base) p.toRingCatSheafHom 𝒬 y')
    (φ.stalkₗ (p.base y')) (((Scheme.Modules.pullback p).map φ).stalkₗ y') (nat φ) s hs
  refine ⟨s', fun a' x ↦ ?_, fun g x ↦ ?_, hs'⟩
  · have e1 : globalToCompletedStalk Y' y' a' • x =
        (Y'.presheaf.germ ⊤ y' (TopologicalSpace.Opens.mem_top y')).hom a' • x :=
      adicCompletion_algebraMap_smul _ _ x
    have e2 : globalToCompletedStalk Y' y' a' • s' x =
        (Y'.presheaf.germ ⊤ y' (TopologicalSpace.Opens.mem_top y')).hom a' • s' x :=
      adicCompletion_algebraMap_smul _ _ (s' x)
    refine (congrArg s' e1).trans ((ht' _ (fun j k z ↦ ?_) x).trans e2.symm)
    obtain ⟨a, ha⟩ := D.hΓ a' j k
    have e3 : globalToCompletedStalk Y (p.base y') a • z =
        (Y.presheaf.germ ⊤ (p.base y') (TopologicalSpace.Opens.mem_top _)).hom a • z :=
      adicCompletion_algebraMap_smul _ _ z
    have e4 : globalToCompletedStalk Y (p.base y') a • s z =
        (Y.presheaf.germ ⊤ (p.base y') (TopologicalSpace.Opens.mem_top _)).hom a • s z :=
      adicCompletion_algebraMap_smul _ _ (s z)
    have key := (congrArg s e3).symm.trans ((hsΓ a z).trans e4)
    rw [ha] at key
    exact key
  · exact hg' ((ρ𝒬 g).asHom.stalkₗ (p.base y')) ((ρℰ g).asHom.stalkₗ (p.base y'))
      (((Scheme.Modules.pullback p).map (ρ𝒬 g).asHom).stalkₗ y')
      (((Scheme.Modules.pullback p).map (ρℰ g).asHom).stalkₗ y') (nat _) (nat _) (hsG g) x

end SchemePullback

end Lib.HilbertModularForms.Silliman.ConstTerm
