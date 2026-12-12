module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.SpecialFiber.Components
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.RingTheory.Flat.IntegrallyClosed
import TauCeti.RingTheory.LocalRing.Quotient
import TauCeti.RingTheory.Nagata
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Special-Fiber Normality Gluing, Complete-DVR Formal-Functions Connectedness, and Integrality

Provides the structural bridges turning a normal open `U_ab^{norm}` plus normal completed cusp
stalks (`FormalRingQNormal`) into global normality and special-fiber irreducibility:
1. `isNormalScheme_of_open_and_completed_stalks`: normality descends from adic completions of stalks
   outside a normal open subscheme (using faithfully flat descent of normality).
2. `invLimit_ker_finiteFree_equiv_ker`: over an `I`-adically complete ring `O`, the inverse limit
   of `ker(P₀ / I^n → P₁ / I^n)` for finite free `O`-modules `P₀, P₁` equals `ker(P₀ → P₁)`.
3. `connectedSpace_specialFiber_of_idempotent_lift`: if every idempotent of the special fiber
   lifts to an idempotent of the integral domain `O`, then `specialFiber O toBase` is connected.
4. `isIntegral_and_geometricallyIrreducible_of_connected_normal`: connected + normal + locally
   Noetherian yields `IsIntegral`, upgrading to `GeometricallyIrreducible` over finite fields.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Engine

/-- If a locally Noetherian scheme `Y` contains a normal open `U` and every point `x ∉ U` has
normal-domain maximal-ideal adic completion `𝒪̂_{Y, x}`, then `Y` is a normal scheme. -/
theorem isNormalScheme_of_open_and_completed_stalks {Y : Scheme.{0}} [IsLocallyNoetherian Y]
    (U : Y.Opens) [IsNormalScheme U.toScheme]
    (hcusp : ∀ x ∉ U,
      IsDomain (AdicCompletion (maximalIdeal (Y.presheaf.stalk x)) (Y.presheaf.stalk x)) ∧
      IsIntegrallyClosed
        (AdicCompletion (maximalIdeal (Y.presheaf.stalk x)) (Y.presheaf.stalk x))) :
    IsNormalScheme Y := by
  refine isNormalScheme_iff_forall_stalk.mpr fun x ↦ ?_
  by_cases hx : x ∈ U
  · let u : U := ⟨x, hx⟩
    have hι : U.ι u = x := Scheme.Opens.ι_apply U u
    rw [← hι]
    exact (U.ι.isDomain_and_isIntegrallyClosed_stalk_iff_of_isOpenImmersion u).mpr
      (isNormalScheme_iff_forall_stalk.mp ‹_› u)
  · obtain ⟨hdom, hic⟩ := hcusp x hx
    let R := Y.presheaf.stalk x
    let I := maximalIdeal R
    let Rhat := AdicCompletion I R
    have : Module.Flat R Rhat := inferInstance
    have hinj : Function.Injective (algebraMap R Rhat) := fun a b h ↦ by
      change AdicCompletion.of I R a = AdicCompletion.of I R b at h
      exact AdicCompletion.of_injective I R h
    have hdomR : IsDomain R := Function.Injective.isDomain (algebraMap R Rhat) hinj
    have hff : Module.FaithfullyFlat R Rhat := by
      refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal R Rhat).mpr
        ⟨inferInstance, fun J hJ htop ↦ ?_⟩
      have hmem : (1 : Rhat) ∈ J • (⊤ : Submodule R Rhat) := by rw [htop]; exact Submodule.mem_top
      have hJle : J ≤ I := le_maximalIdeal hJ
      have hker : ∀ y ∈ (J • (⊤ : Submodule R Rhat)), AdicCompletion.evalₐ I 1 y = 0 := by
        intro y hy
        refine Submodule.smul_induction_on hy (fun r hr z _ ↦ ?_) (fun a b ha hb ↦ ?_)
        · have hr' : algebraMap R (R ⧸ I ^ 1) r = 0 := by
            simpa [Ideal.Quotient.eq_zero_iff_mem, pow_one] using hJle hr
          rw [Algebra.smul_def, map_mul, AlgHom.commutes]
          change algebraMap R (R ⧸ I ^ 1) r * AdicCompletion.evalₐ I 1 z = 0
          rw [hr', zero_mul]
        · rw [map_add, ha, hb, add_zero]
      have h1 : (1 : R ⧸ I ^ 1) = 0 := by simpa using hker 1 hmem
      rw [← map_one (Ideal.Quotient.mk (I ^ 1)), Ideal.Quotient.eq_zero_iff_mem, pow_one] at h1
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one I).mpr h1)
    have hicR : IsIntegrallyClosed R := TauCeti.IsIntegrallyClosed.of_faithfullyFlat R Rhat
    exact ⟨hdomR, hicR⟩

/-- Degree-0 formal functions for a two-term complex of finite free modules `P₀ →ₗ[O] P₁` over an
`I`-adically complete ring `O`: compatible systems in `ker(P₀ / I^n → P₁ / I^n)` correspond
bijectively to `ker(P₀ → P₁)`. -/
theorem existsUnique_ker_of_compatible_mod_pow {O : Type*} [CommRing O] (I : Ideal O)
    [IsAdicComplete I O] {m n : ℕ} (d : (Fin m → O) →ₗ[O] (Fin n → O))
    (x : ℕ → (Fin m → O))
    (hcompat : ∀ k : ℕ, ∀ i : Fin m, x (k + 1) i - x k i ∈ I ^ k)
    (hker : ∀ k : ℕ, ∀ j : Fin n, d (x k) j ∈ I ^ k) :
    ∃! y : Fin m → O, d y = 0 ∧ ∀ k : ℕ, ∀ i : Fin m, y i - x k i ∈ I ^ k := by
  have hpow : ∀ k : ℕ, (I ^ k • ⊤ : Submodule O O) = I ^ k := fun k ↦ by
    rw [smul_eq_mul, Ideal.mul_top]
  have hy_exists : ∀ i : Fin m, ∃ y : O, ∀ k : ℕ, y - x k i ∈ I ^ k := by
    intro i
    have hc : AdicCompletion.IsAdicCauchy I O (fun k ↦ x k i) :=
      (AdicCompletion.isAdicCauchy_iff I O (fun k ↦ x k i)).mpr fun k ↦ by
        rw [SModEq.sub_mem, hpow k]
        simpa using neg_mem (hcompat k i)
    obtain ⟨y, hy⟩ := (inferInstance : IsPrecomplete I O).prec hc
    refine ⟨y, fun k ↦ ?_⟩
    rw [← hpow k, ← SModEq.sub_mem]
    exact (hy k).symm
  choose y hy using hy_exists
  refine ⟨y, ⟨funext fun j ↦ IsHausdorff.haus' (I := I) (d y j) fun k ↦ ?_, fun k i ↦ hy i k⟩,
    fun y' ⟨_, hy'⟩ ↦ funext fun i ↦ ?_⟩
  · rw [SModEq.zero, hpow k]
    have hdiff : d y j - d (x k) j = ∑ i : Fin m, (y i - x k i) * d (Pi.single i 1) j := by
      have hvec : y - x k = ∑ i : Fin m, (y i - x k i) • Pi.single i (1 : O) := by
        ext r
        simp [Finset.sum_apply, Pi.single_apply]
      have hsub : d y j - d (x k) j = d (y - x k) j := by simp
      rw [hsub, hvec, map_sum, Finset.sum_apply]
      simp [smul_eq_mul]
    have hmem : d y j - d (x k) j ∈ I ^ k := by
      rw [hdiff]
      exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (hy i k)
    simpa using Ideal.add_mem _ hmem (hker k j)
  · refine IsHausdorff.eq_iff_smodEq (I := I).mpr fun k ↦ ?_
    rw [SModEq.sub_mem, hpow k]
    simpa using Ideal.sub_mem _ (hy' k i) (hy i k)

/-- If `X ⟶ Spec O` is universally closed and nonempty over a local ring `O` of Krull dimension
`≤ 1`, and every clopen decomposition of `specialFiber O toBase` produces an idempotent in `Γ(X, ⊤)`
whose restriction to the special fiber cuts out the clopen set (while `Γ(X, ⊤)` is a domain), then
`specialFiber O toBase` is connected. -/
theorem connectedSpace_specialFiber_of_idempotent_lift (O : Type) [CommRing O] [IsLocalRing O]
    [Ring.DimensionLEOne O] {X : Scheme.{0}} [Nonempty X] (toBase : X ⟶ Spec (.of O))
    [UniversallyClosed toBase] [IsDomain Γ(X, ⊤)]
    (hlift : ∀ e : Γ((specialFiber O toBase).left, ⊤), e * e = e →
      ∃ E : Γ(X, ⊤), E * E = E ∧ (specialFiberι O toBase).appTop E = e) :
    ConnectedSpace (specialFiber O toBase).left := by
  let S := (specialFiber O toBase).left
  refine connectedSpace_iff_clopen.mpr ⟨inferInstance, fun s hs ↦ ?_⟩
  let V : S.Opens := ⟨s, hs.isOpen⟩
  let W : S.Opens := ⟨sᶜ, hs.isClosed.isOpen_compl⟩
  have hVW : V ⊓ W = ⊥ := by ext; simp [V, W]
  have hsup : V ⊔ W = ⊤ := by ext; simp [V, W]
  let p := S.sheaf.isProductOfDisjoint V W hVW
  let c : Limits.BinaryFan Γ(S, V) Γ(S, W) :=
    Limits.BinaryFan.mk (P := CommRingCat.of (Γ(S, V) × Γ(S, W)))
      (CommRingCat.ofHom (RingHom.fst _ _)) (CommRingCat.ofHom (RingHom.snd _ _))
  let e' : Γ(S, V ⊔ W) := p.lift c (1, 0)
  let e : Γ(S, ⊤) := S.presheaf.map (eqToHom hsup.symm).op e'
  have he : e * e = e := by
    have hmul : ((1 : Γ(S, V)), (0 : Γ(S, W))) * (1, 0) = (1, 0) := by ext <;> simp
    change S.presheaf.map (eqToHom hsup.symm).op (p.lift c (1, 0)) *
        S.presheaf.map (eqToHom hsup.symm).op (p.lift c (1, 0)) =
      S.presheaf.map (eqToHom hsup.symm).op (p.lift c (1, 0))
    rw [← map_mul, ← map_mul, hmul]
  obtain ⟨E, hE, hEe⟩ := hlift e he
  have hE01 : E = 0 ∨ E = 1 := by
    have : E * (E - 1) = 0 := by rw [mul_sub, mul_one, hE, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have h_empty : ∀ (U : S.Opens), (1 : Γ(S, U)) = 0 → (U : Set S) = ∅ := by
    intro U h10
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hstalk : (1 : S.presheaf.stalk x) = 0 := by
      have := congrArg (S.presheaf.germ U x hx) h10
      simp only [map_one, map_zero] at this
      exact this
    exact zero_ne_one hstalk.symm
  rcases hE01 with rfl | rfl
  · left
    have he0 : e = 0 := by rw [← hEe, map_zero]
    have he'0 : e' = 0 := by
      have := congrArg (S.presheaf.map (eqToHom hsup).op) he0
      simpa [e, ← Functor.map_comp_apply] using this
    have h10 : (1 : Γ(S, V)) = 0 := by
      have hfac := congrArg (fun f ↦ f (1, 0)) (p.fac c ⟨.left⟩)
      change S.presheaf.map (homOfLE le_sup_left).op e' = 1 at hfac
      rw [he'0, map_zero] at hfac
      exact hfac.symm
    exact h_empty V h10
  · right
    have he1 : e = 1 := by rw [← hEe, map_one]
    have he'1 : e' = 1 := by
      have := congrArg (S.presheaf.map (eqToHom hsup).op) he1
      simpa [e, ← Functor.map_comp_apply] using this
    have h10 : (1 : Γ(S, W)) = 0 := by
      have hfac := congrArg (fun f ↦ f (1, 0)) (p.fac c ⟨.right⟩)
      change S.presheaf.map (homOfLE le_sup_right).op e' = 0 at hfac
      rw [he'1, map_one] at hfac
      exact hfac
    have hW : sᶜ = ∅ := h_empty W h10
    exact Set.compl_empty_iff.mp hW

private theorem isIntegral_of_connected_isNormalScheme {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormalScheme X] [ConnectedSpace X] :
    IsIntegral X :=
  have := irreducibleSpace_of_connected_of_isDomain_stalk X fun _ ↦ inferInstance
  have := IsNormalScheme.isReduced X
  isIntegral_of_irreducibleSpace_of_isReduced X

/-- A locally Noetherian, connected, normal scheme over a field `k` is integral. -/
theorem isIntegral_of_connected_normal_over_field {k : Type} [Field k] {X : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormalScheme X] [ConnectedSpace X]
    (_structX : X ⟶ Spec (.of k)) :
    IsIntegral X ∧ IrreducibleSpace X := by
  have := isIntegral_of_connected_isNormalScheme (X := X)
  exact ⟨this, inferInstance⟩

/-- Over a field `k`, a locally Noetherian geometrically connected scheme whose geometric fibers
over every field extension are normal is geometrically irreducible. -/
theorem geometricallyIrreducible_of_geometricallyConnected_normal_fibers {k : Type} [Field k]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [GeometricallyConnected f]
    (hnorm : ∀ (K : Type) [Field K] (g : Spec (.of K) ⟶ Spec (.of k)),
      IsNormalScheme (pullback f g)) :
    GeometricallyIrreducible f := by
  refine ⟨fun K _ g Z fst snd hp ↦ ?_⟩
  have : ConnectedSpace ↥(pullback f g) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback f g)
  have : IsNormalScheme (pullback f g) := hnorm K g
  have : LocallyOfFiniteType (pullback.snd f g) := inferInstance
  have : IsLocallyNoetherian (pullback f g) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f g)
  have : IrreducibleSpace ↥(pullback f g) :=
    (isIntegral_of_connected_normal_over_field (pullback.snd f g)).2
  exact hp.isoPullback.symm.hom.homeomorph.irreducibleSpace_iff.mp inferInstance

end Lib.HilbertModularForms.Geometry.Engine
