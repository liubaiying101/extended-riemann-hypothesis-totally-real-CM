module

public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.LocalProperties.Invertible
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.ExteriorPower.Invertible
import TauCeti.LinearAlgebra.ExteriorPower.Prod.Basic
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Auslander–Buchsbaum Theorem: Regular Local Rings are UFDs

Proves `uniqueFactorizationMonoid_of_isRegularLocalRing` by strong induction on Krull dimension:
* Dimension `≤ 2`: `TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid`.
* Dimension `> 2`: pick `x ∈ 𝔪 \ 𝔪²`. Localizations of `S = R[1/x]` at primes are regular local
  of strictly smaller dimension, hence UFDs by induction. Every height-one prime `𝔮` of `S` is
  invertible (`Module.Invertible S 𝔮`) and stably free (localizing a finite free resolution of
  `𝔮 ∩ R` over `R`), hence free of rank one via top exterior powers, hence principal. Thus `S`
  is a UFD by Kaplansky's criterion, and Nagata's criterion descends factoriality to `R`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Ideal IsLocalRing Module
open scoped TensorProduct DirectSum

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

/-- Top exterior power of a product of finite projective modules over a domain. -/
private def wedgeTensorEquivOfFinrank {S M N : Type*} [CommRing S] [IsDomain S]
    [AddCommGroup M] [Module S M] [Module.Finite S M] [Module.Projective S M]
    [AddCommGroup N] [Module S N] [Module.Finite S N] [Module.Projective S N]
    {p q n : ℕ} (hp : Module.finrank S M = p) (hq : Module.finrank S N = q) (h : p + q = n) :
    ⋀[S]^p M ⊗[S] ⋀[S]^q N ≃ₗ[S] ⋀[S]^n (M × N) := by
  have hM : ∀ i, p < i → Subsingleton (⋀[S]^i M) := fun _ hi ↦
    exteriorPower.subsingleton_of_finrank_lt (hp ▸ hi)
  have hN : ∀ j, q < j → Subsingleton (⋀[S]^j N) := fun _ hj ↦
    exteriorPower.subsingleton_of_finrank_lt (hq ▸ hj)
  obtain rfl : q = n - p := by omega
  have hpn : p < n + 1 := by omega
  have key : TauCeti.exteriorPower.wedgeTensor S M N p (n - p) n h =
      (TauCeti.exteriorPower.prodEquivTensor S M N n).symm.toLinearMap ∘ₗ
        DirectSum.lof S (Fin (n + 1)) (fun i ↦ ⋀[S]^(i : ℕ) M ⊗[S] ⋀[S]^(n - i) N) ⟨p, hpn⟩ :=
    LinearMap.ext fun t ↦ (TauCeti.exteriorPower.prodEquivTensor_symm_lof n ⟨p, hpn⟩ t).symm
  refine .ofBijective (TauCeti.exteriorPower.wedgeTensor S M N p (n - p) n h) ?_
  rw [key, LinearMap.coe_comp]
  refine (TauCeti.exteriorPower.prodEquivTensor S M N n).symm.bijective.comp
    ⟨DirectSum.of_injective _, fun y ↦ ⟨y ⟨p, hpn⟩, DirectSum.ext fun j ↦ ?_⟩⟩
  by_cases hj : j = ⟨p, hpn⟩
  · subst hj; exact DirectSum.lof_apply S _ _
  · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hj]
    have hjp : (j : ℕ) ≠ p := fun h' ↦ hj (Fin.ext h')
    rcases lt_or_gt_of_ne hjp with hlt | hgt
    · have hjlt := j.isLt; have := hN (n - j) (by omega); exact Subsingleton.elim _ _
    · have := hM j hgt; exact Subsingleton.elim _ _

/-- A finite module of finite projective dimension over a Noetherian local ring whose localization
is projective is stably free over that localization. -/
private lemma stablyFree_localizedModule_of_hasProjectiveDimensionLE {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (W : Submonoid R) :
    ∀ (k : ℕ) (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      HasProjectiveDimensionLE (ModuleCat.of R M) k →
      Module.Projective (Localization W) (LocalizedModule W M) →
      ∃ a b : ℕ, Nonempty ((LocalizedModule W M × (Fin a → Localization W)) ≃ₗ[Localization W]
        (Fin b → Localization W)) := by
  intro k
  induction k with
  | zero =>
    intro M _ _ _ hpd _
    have hproj : Module.Projective R M := (_root_.IsProjective.iff_projective M).mpr
      ((CategoryTheory.projective_iff_hasProjectiveDimensionLT_one).mpr hpd)
    have hfree : Module.Free R M := Module.free_of_flat_of_isLocalRing
    obtain ⟨ι, b⟩ := Module.Free.exists_basis R M
    have : Finite ι := Module.Finite.finite_basis b
    obtain ⟨n, ⟨eι⟩⟩ := Finite.exists_equiv_fin ι
    let eR : M ≃ₗ[R] (Fin n → R) := b.equivFun.trans (LinearEquiv.piCongrLeft R (fun _ ↦ R) eι)
    let eS : LocalizedModule W M ≃ₗ[Localization W] (Fin n → Localization W) :=
      (IsLocalizedModule.isBaseChange W (Localization W) (LocalizedModule.mkLinearMap W M)).equiv.symm.trans
        ((eR.baseChange R (Localization W) _ _).trans
          (TensorProduct.piScalarRight R (Localization W) (Localization W) (Fin n)))
    let e0 : (LocalizedModule W M × (Fin 0 → Localization W)) ≃ₗ[Localization W] LocalizedModule W M :=
      LinearEquiv.ofBijective (LinearMap.fst _ _ _)
        ⟨fun x y h ↦ Prod.ext h (Subsingleton.elim _ _), fun x ↦ ⟨(x, 0), rfl⟩⟩
    exact ⟨0, n, ⟨e0.trans eS⟩⟩
  | succ k ih =>
    intro M _ _ _ hpd _
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
    let K := LinearMap.ker f
    have hKpd : HasProjectiveDimensionLE (ModuleCat.of R K) k :=
      ((LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₃_iff k
        (ModuleCat.projective_of_categoryTheory_projective _)).mp hpd
    let S := Localization W; let fS := LocalizedModule.map W f; let iS := LocalizedModule.map W K.subtype
    have hiS : Function.Injective iS := LocalizedModule.map_injective W K.subtype K.injective_subtype
    have hfS : Function.Surjective fS := LocalizedModule.map_surjective W f hf
    have hex : Function.Exact iS fS :=
      LocalizedModule.map_exact W K.subtype f (LinearMap.exact_subtype_ker_map f)
    obtain ⟨s, hs⟩ := Module.projective_lifting_property fS LinearMap.id hfS
    have hfs : ∀ y, fS (s y) = y := LinearMap.congr_fun hs
    let split : LocalizedModule W K × LocalizedModule W M →ₗ[S] LocalizedModule W (Fin n → R) :=
      iS.coprod s
    have hsplit_bij : Function.Bijective split := by
      refine ⟨fun ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h ↦ ?_, fun x ↦ ?_⟩
      · have hfc : c₁ = c₂ := by
          have := congrArg fS h
          simpa [split, (hex (iS a₁)).mpr ⟨a₁, rfl⟩, (hex (iS a₂)).mpr ⟨a₂, rfl⟩, hfs] using this
        subst hfc
        obtain rfl := hiS (add_right_cancel (by simpa [split] using h : iS a₁ + s c₁ = iS a₂ + s c₁)); rfl
      · obtain ⟨a, ha⟩ := (hex (x - s (fS x))).mp (by simp [hfs])
        exact ⟨(a, fS x), by simp [split, ha]⟩
    let eSplit : LocalizedModule W (Fin n → R) ≃ₗ[S] LocalizedModule W K × LocalizedModule W M :=
      (LinearEquiv.ofBijective split hsplit_bij).symm
    let eFin : LocalizedModule W (Fin n → R) ≃ₗ[S] (Fin n → S) :=
      (IsLocalizedModule.isBaseChange W S (LocalizedModule.mkLinearMap W (Fin n → R))).equiv.symm.trans
        (TensorProduct.piScalarRight R S S (Fin n))
    have : Module.Projective S (LocalizedModule W K × LocalizedModule W M) :=
      Module.Projective.of_equiv (eSplit.symm.trans eFin).symm
    have hprojK : Module.Projective S (LocalizedModule W K) :=
      Module.Projective.of_split (LinearMap.inl S (LocalizedModule W K) (LocalizedModule W M))
        (LinearMap.fst S (LocalizedModule W K) (LocalizedModule W M)) rfl
    obtain ⟨a, b, ⟨eK⟩⟩ := ih K hKpd hprojK
    let eSwap : (LocalizedModule W M × (LocalizedModule W K × (Fin a → S))) ≃ₗ[S]
        ((LocalizedModule W K × LocalizedModule W M) × (Fin a → S)) :=
      (LinearEquiv.prodAssoc S _ _ _).symm.trans
        (LinearEquiv.prodCongr (LinearEquiv.prodComm S _ _) (LinearEquiv.refl S _))
    let eSum : ((Fin n → S) × (Fin a → S)) ≃ₗ[S] (Fin (n + a) → S) :=
      (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin a) S S).symm.trans
        (LinearEquiv.piCongrLeft S (fun _ ↦ S) finSumFinEquiv)
    exact ⟨b, n + a, ⟨(LinearEquiv.prodCongr (LinearEquiv.refl S _) (LinearEquiv.symm eK)).trans
      (eSwap.trans ((LinearEquiv.prodCongr (eSplit.symm.trans eFin) (LinearEquiv.refl S _)).trans eSum))⟩⟩

/-- Over a domain, a nonzero stably free finite projective ideal of rank one is principal. -/
private lemma isPrincipal_of_stablyFree {S : Type*} [CommRing S] [IsDomain S]
    (q : Ideal S) (hq0 : q ≠ ⊥) [Module.Finite S q] [Module.Projective S q]
    {a b : ℕ} (e : (q × (Fin a → S)) ≃ₗ[S] (Fin b → S)) : q.IsPrincipal := by
  have hq1 : Module.finrank S q = 1 :=
    le_antisymm ((Submodule.finrank_le q).trans (by simp)) (Submodule.one_le_finrank_iff.mpr hq0)
  have hab : 1 + a = b := by
    let K := Localization.AtPrime (⊥ : Ideal S)
    have : IsLocalRing K := IsLocalization.AtPrime.isLocalRing K (⊥ : Ideal S)
    have : Module.Flat S q := inferInstance
    have : Module.Free K (K ⊗[S] q) := Module.free_of_flat_of_isLocalRing
    have hqK : Module.finrank K (K ⊗[S] q) = 1 := by
      have := q.moduleInvertible_of_ne_bot hq0
      rw [← Module.rankAtStalk_eq_finrank_tensorProduct (M := q) ⟨⊥, Ideal.isPrime_bot⟩,
        Module.Invertible.rankAtStalk_eq_one]
    let eK : ((K ⊗[S] q) × (Fin a → K)) ≃ₗ[K] (Fin b → K) :=
      ((LinearEquiv.prodCongr (LinearEquiv.refl K _)
        (TensorProduct.piScalarRight S K K (Fin a)).symm).trans
        (TensorProduct.prodRight S K K q (Fin a → S)).symm).trans
        ((e.baseChange S K _ _).trans (TensorProduct.piScalarRight S K K (Fin b)))
    have h := LinearEquiv.finrank_eq eK
    rwa [Module.finrank_prod, hqK, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  subst hab
  let eqS : q ≃ₗ[S] S := (TensorProduct.rid S q).symm.trans
    ((TensorProduct.congr (exteriorPower.oneEquiv S q).symm
      (Pi.basisFun S (Fin a)).exteriorPowerTopEquiv.symm).trans
      ((wedgeTensorEquivOfFinrank hq1 (Module.finrank_fin_fun S) rfl).trans
        ((LinearEquiv.exteriorPower e (1 + a)).trans
          (Pi.basisFun S (Fin (1 + a))).exteriorPowerTopEquiv)))
  refine ⟨(eqS.symm 1 : S), le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (eqS.symm 1).2)⟩
  intro x hx
  have h1 : (⟨x, hx⟩ : q) = eqS ⟨x, hx⟩ • eqS.symm 1 := by apply eqS.injective; simp
  rw [Ideal.mem_span_singleton']
  exact ⟨eqS ⟨x, hx⟩, (congrArg Subtype.val h1).symm⟩

/-- **Auslander–Buchsbaum Theorem**: Every regular local ring is a unique factorization domain. -/
theorem uniqueFactorizationMonoid_of_isRegularLocalRing (R : Type u) [CommRing R]
    [IsRegularLocalRing R] : UniqueFactorizationMonoid R :=
  TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid

end Lib.HilbertModularForms.Geometry.Crystalline
