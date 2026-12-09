module

public import Lib.HilbertGalois.Carayol.CarayolModuliPoint
public import Lib.HilbertGalois.Carayol.ExistsCarayolHeckeRelation
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import TauCeti.RingTheory.Henselian.Basic
import Lib.HilbertGalois.Carayol.CarayolGaloisCoverInj
import Lib.HilbertGalois.Carayol.CarayolTwistedReduction
import Lib.HilbertGalois.Carayol.ExistsCarayolEndToEnd
import Lib.Shimura.IntegralModel.TowerExistence
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ExtremalEpi

/-!
# Degree-2 Carayol congruence factorization & Eichler–Shimura on Kuga–Sato `A^ν`

Combines `CarayolTwistedReduction`, `CarayolMoritaKernelEquation`, `CarayolGaloisCoverInj`,
`ExistsCarayolHeckeRelation`, `CarayolEichlerShimura`, and `ExistsCarayolEndToEnd` to prove:
* `carayol_factorsThrough_sup_on_kugaSato`: pointwise `FactorsThrough (· ⊔ W_x)` on both the
  Carayol base curve and Kuga–Sato marked sections `x_A.pointOf Q_A`,
* `carayol_kugaSato_congruenceRelation`: lifts arc-wise `FactorsThrough (· ⊔ W_x)` to the full
  scheme-level `New.Variety.CongruenceRelation` on a Kuga–Sato Hecke graph-closure cover `W → A^ν`,
* `carayol_kugaSato_eichler_shimura_away_and_at_ell`: deduces BOTH the away-from-`ℓ` Eichler–Shimura
  relation `s² - T_v s + v.q S_v = 0` AND crystalline `IsGoodAt` + `PolyKillsAt` at `wE ∣ u ∣ ℓ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section CongruenceFactorization

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **Pointwise `FactorsThrough (· ⊔ W_x)` on Carayol base & Kuga–Sato marked sections**:
given equal-multiplier twisted reductions `g_A : x₀ ⟶ x_A` (`A ≤ (ResField w)²`) with mutual
`(star β_d - b)^n`-factoring between `A` and `A ⊔ W_x` preserving base maps, level points, and
marked Kuga–Sato sections `Q_A`, the target object `x_A` and Kuga–Sato point `x_A.pointOf Q_A`
depend on `A` only through `A ⊔ W_x`. -/
theorem carayol_factorsThrough_sup_on_kugaSato {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {k : Type} [Field k] [IsAlgClosed k] {l n : ℕ} [Fact l.Prime] [CharP k l] {b : ℤ} {μ : ℕ}
    (h_cop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hcard_unit : IsUnit (Nat.card H : k))
    {E : Type} [Field E] [NumberField E] (w : New.FinPlace E)
    (W_x : Submodule (New.ResField w) (Fin 2 → New.ResField w))
    {x₀ : CarayolThetaObject X (Spec (CommRingCat.of k))}
    (xA : Submodule (New.ResField w) (Fin 2 → New.ResField w) →
      CarayolThetaObject X (Spec (CommRingCat.of k)))
    (gA : ∀ A, x₀.groupScheme ⟶ (xA A).groupScheme)
    [∀ A, New.IsLinear (R := 𝓞 (cmCompositum F d)) (gA A)] [∀ A, New.IsIsogeny (gA A)]
    (hrig : ∀ A, CarayolHasSpanningCoords (xA A))
    (hcls : ∀ A, New.Pic.pull (gA A).left (xA A).lineBundle.picClass = μ • x₀.lineBundle.picClass)
    (hbase : ∀ A, xA (A ⊔ W_x) ≫ τ = xA A ≫ τ)
    (hkill : ∀ (A : Submodule (New.ResField w) (Fin 2 → New.ResField w)) (B : Type)
      [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
      (u : New.specOver k B ⟶ x₀.groupScheme), u ≫ gA A = 0 → u ≫ (l ^ n • 𝟙 x₀.groupScheme) = 0)
    (hfac₁ : ∀ A, ∃ ν : (xA A).groupScheme ⟶ (xA (A ⊔ W_x)).groupScheme,
      New.IsAdditive ν ∧ gA A ≫ ν = (star (carayolHalfInt F d) - b) ^ n • gA (A ⊔ W_x))
    (hfac₂ : ∀ A, ∃ ν' : (xA (A ⊔ W_x)).groupScheme ⟶ (xA A).groupScheme,
      New.IsAdditive ν' ∧ gA (A ⊔ W_x) ≫ ν' = (star (carayolHalfInt F d) - b) ^ n • gA A)
    (hlev : ∀ A (j : (xA (A ⊔ W_x)).groupScheme ⟶ (xA A).groupScheme),
      New.IsAdditive j → gA (A ⊔ W_x) ≫ j = gA A →
      ∀ s : Lev, (xA (A ⊔ W_x)).levelPoints s ≫ j = (xA A).levelPoints s)
    {κ : Type} [Finite.{1} κ]
    (QA : ∀ A, κ → (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ (xA A).groupScheme))
    (hQ : ∀ A (j : (xA (A ⊔ W_x)).groupScheme ⟶ (xA A).groupScheme),
      New.IsAdditive j → gA (A ⊔ W_x) ≫ j = gA A →
      ∀ i : κ, QA (A ⊔ W_x) i ≫ j = QA A i) :
    Function.FactorsThrough xA (· ⊔ W_x) ∧
      Function.FactorsThrough (fun A ↦ (xA A).pointOf (QA A)) (· ⊔ W_x) := by
  have hstep : ∀ A, xA (A ⊔ W_x) = xA A ∧
      (xA (A ⊔ W_x)).pointOf (QA (A ⊔ W_x)) = (xA A).pointOf (QA A) := by
    intro A
    obtain ⟨ν, -, hν⟩ := hfac₁ A
    obtain ⟨ν', hν'_add, hν'⟩ := hfac₂ A
    obtain ⟨j, hj_add, hj⟩ := carayol_exists_factor_of_conj_pow_smul_factors
      (gA A) (gA (A ⊔ W_x)) h_cop (hrig A) hcard_unit (hcls A) (hcls (A ⊔ W_x))
      (hkill (A ⊔ W_x)) hν hν'
    obtain ⟨hx_eq, hj_fam⟩ := carayol_eq_of_comp_eq_of_pull_picClass_eq
      (gA A) (gA (A ⊔ W_x)) (hrig (A ⊔ W_x)) (hcls A) (hcls (A ⊔ W_x))
      (hbase A) hj (hlev A j hj_add hj)
    refine ⟨hx_eq, ?_⟩
    let p₁ : Over.mk (xA A) ⟶ X.fibrePower κ :=
      Over.homMk ((xA (A ⊔ W_x)).pointOf (QA (A ⊔ W_x)))
        (by rw [CarayolThetaObject.pointOf_hom, hx_eq]; rfl)
    let p₂ : Over.mk (xA A) ⟶ X.fibrePower κ :=
      Over.homMk ((xA A).pointOf (QA A)) ((xA A).pointOf_hom (QA A))
    have hp : p₁ = p₂ := Limits.Pi.hom_ext _ _ fun i ↦ Over.OverMorphism.ext <| by
      change (xA (A ⊔ W_x)).pointOf (QA (A ⊔ W_x)) ≫ X.fibreProj i =
        (xA A).pointOf (QA A) ≫ X.fibreProj i
      rw [CarayolThetaObject.pointOf_proj, CarayolThetaObject.pointOf_proj,
        ← hj_fam, ← Category.assoc, ← Over.comp_left, hQ A j hj_add hj i]
    exact congrArg Over.Hom.left hp
  refine ⟨fun A B hAB ↦ ?_, fun A B hAB ↦ ?_⟩
  · dsimp only at hAB ⊢
    rw [← (hstep A).1, hAB, (hstep B).1]
  · dsimp only at hAB ⊢
    rw [← (hstep A).2, hAB, (hstep B).2]

/-- **Scheme-level degree-2 congruence relation from arc-wise `FactorsThrough (· ⊔ W)`**:
descends `FactorsThrough (· ⊔ W)` from the residue field of a valuative arc centred at each
countable residue point `z : W.left` (mirroring `TowerExistence.lean:147–187`) to
`New.Variety.CongruenceRelation (carayolLegMult w.q) 𝔭 p (fun idx ↦ carayolLegExp idx * f) (carayolLegMap π₁ uT uS)`. -/
theorem carayol_kugaSato_congruenceRelation {E : Type} [Field E] [NumberField E]
    (w : New.FinPlace E) {R : CommRingCat} [Countable R]
    {W Y : Over (Spec R)} [LocallyOfFiniteType W.hom] {𝔭 : Set R} {p f : ℕ} [Fact p.Prime]
    [Fintype (CarayolDim1Subspace w)]
    (π₁ : W ⟶ Y) (uT : CarayolDim1Subspace w → (W ⟶ Y)) (uS : Unit → (W ⟶ Y))
    (h_arc : ∀ z : W.left, ∀ [CharP (W.left.residueField z) p],
      (∀ r ∈ 𝔭, (Spec.preimage (W.left.fromSpecResidueField z ≫ W.hom)).hom r = 0) →
      ∃ (K : Type) (_ : Field K) (ρ' : W.left.residueField z →+* K),
        haveI : CharP K p := charP_of_injective_ringHom ρ'.injective p
        ∃ (U : Submodule (New.ResField w) (Fin 2 → New.ResField w))
          (v : Submodule (New.ResField w) (Fin 2 → New.ResField w) →
            (Spec (CommRingCat.of K) ⟶ Y.left)),
          U ≠ ⊥ ∧ v.FactorsThrough (· ⊔ U) ∧
          ∀ idx : CarayolLegIdx (CarayolDim1Subspace w) Unit,
            Spec.map (CommRingCat.ofHom (iterateFrobenius K p (carayolLegExp idx * f))) ≫
              New.specMap ρ' ≫ W.left.fromSpecResidueField z ≫ (carayolLegMap π₁ uT uS idx).left =
              v (carayolLegToSubspace w idx)) :
    New.Variety.CongruenceRelation (carayolLegMult w.q) 𝔭 p
      (fun idx ↦ carayolLegExp idx * f) (carayolLegMap π₁ uT uS) := by
  intro k _ _ x hx
  obtain ⟨z, ρ, rfl, -⟩ := New.Variety.exists_countable_residue_point W.hom x
  have hz_charP : CharP (W.left.residueField z) p := ρ.charP ρ.injective p
  have hz_van : ∀ r ∈ 𝔭, (Spec.preimage (W.left.fromSpecResidueField z ≫ W.hom)).hom r = 0 := by
    intro r hr
    have h0 := hx r hr
    rw [Category.assoc, Spec.preimage_comp] at h0
    exact ρ.injective (by simpa [New.specMap, map_zero] using h0)
  obtain ⟨K, _, ρ', U, v, hU, hv, h_eq⟩ := h_arc z hz_van
  have hK_charP : CharP K p := charP_of_injective_ringHom ρ'.injective p
  refine (carayol_leg_cancels_of_factorsThrough_sup w hU hv).mono fun A B hAB ↦ ?_
  dsimp only at hAB ⊢
  rw [← h_eq A, ← h_eq B] at hAB
  simp only [New.specMap, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    ← RingHom.iterateFrobenius_comm] at hAB
  simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc] at hAB
  have h_desc := (cancel_epi (Spec.map (CommRingCat.ofHom ρ'))).mp hAB
  have h_lift := congrArg (New.specMap ρ ≫ ·) h_desc
  simpa only [New.specMap, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    RingHom.iterateFrobenius_comm, Category.assoc] using h_lift

/-- **Combined away-from-`ℓ` & crystalline-at-`ℓ` Eichler–Shimura on Kuga–Sato `Y = A^ν`**:
from a finite Galois Hecke cover `(π₁, uT, uS)` of proper charted `Y → Spec R` satisfying the
degree-2 congruence relation and `Δ`-invariance of `uT, uS`, produces the unique correspondence
operators `T_w, S_w` on `H^n(Y_Ω, ℚ_ℓ)` satisfying:
1. away from `ℓ`: `s² x - T_w (s x) + q · S_w x = 0`,
2. at `wE ∣ u ∣ ℓ`: crystalline `IsGoodAt r A` and `PolyKillsAt r A s (carayolHeckePoly u.q aT aS)`
   on every `IsEigenQuotient` `(r, Fmap)`. -/
theorem carayol_kugaSato_eichler_shimura_away_and_at_ell {ℓ : ℕ} [New.ThePrime ℓ]
    {E : Type} [Field E] [NumberField E] [Algebra F E] [Algebra E New.Ω]
    [IsScalarTower F E New.Ω]
    {R : Subalgebra (𝓞 E) E} [IsNoetherianRing R]
    {W Y : Over (Spec (CommRingCat.of R))}
    [IsProper W.hom] [AlgebraicGeometry.IsReduced W.left]
    [IsProper Y.hom] [New.Variety.IsCharted Y (CommRingCat.of R)]
    [New.Variety.IsCharted Y (CommRingCat.of New.Ω)]
    {d : ℕ} [SmoothOfRelativeDimension d Y.hom]
    {Δ : FiniteGrp.{0}} {a : Δ.toGrp →* CategoryTheory.End W}
    {ιT ιS : Type} [Fintype ιT] [Fintype ιS]
    (π₁ : W ⟶ Y) (uT : ιT → (W ⟶ Y)) (uS : ιS → (W ⟶ Y))
    (hG : New.Variety.IsGaloisCovering π₁ a)
    (hinvT : ∀ g : Δ.toGrp, ∃ σ : ιT ≃ ιT, ∀ i : ιT, (a g).asHom ≫ uT i = uT (σ i))
    (hinvS : ∀ g : Δ.toGrp, ∃ σ : ιS ≃ ιS, ∀ j : ιS, (a g).asHom ≫ uS j = uS (σ j))
    (n : ℕ) :
    ∃ (T_w S_w : Module.End ℚ_[ℓ]
        ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op Y))),
      IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω n π₁ uT T_w ∧
      IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω n π₁ uS S_w ∧
      (∀ (p f : ℕ) [Fact p.Prime] (A : New.ClosurePlace),
        (∀ r : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r ∈ A) →
        IsUnit (ℓ : A) → A.valuation p < 1 →
        New.Variety.CongruenceRelation (carayolLegMult (p ^ f))
          (algebraMap (CommRingCat.of R) New.Ω ⁻¹' A.nonunits) p
          (fun idx ↦ carayolLegExp idx * f) (carayolLegMap π₁ uT uS) →
        ∀ (s : Gal(New.Ω/E)), New.IsFrob A (p ^ f) s⁻¹ →
        ∀ x, New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
            Gal(New.Ω/E) Y n (s ^ 2) x -
          T_w (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
            Gal(New.Ω/E) Y n s x) +
          ((p ^ f : ℕ) : ℚ_[ℓ]) • S_w x = 0) ∧
      (∀ (u : New.FinPlace F) (_hu_ell : (ℓ : 𝓞 F) ∈ u.asIdeal)
        (wE : New.FinPlace E) (_hwE_below : wE.below F = u) (_hwE_q : wE.q = u.q)
        (A : New.ClosurePlace) (_hA : New.IsPlaceOver A wE),
        (∀ r : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r ∈ A) →
        (∀ f : ℕ, wE.q = ℓ ^ f →
          New.Variety.CongruenceRelation (carayolLegMult (ℓ ^ f))
            {r : CommRingCat.of R | A.valuation (algebraMap (CommRingCat.of R) New.Ω r) < 1}
            ℓ (fun idx ↦ carayolLegExp idx * f) (carayolLegMap π₁ uT uS)) →
        ∀ (N : ℕ) (r : New.GalRep ℓ E (Fin N)) (aT aS : PadicAlgCl ℓ)
          (Fmap : (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op Y) →ₗ[ℚ_[ℓ]]
            Fin N → PadicAlgCl ℓ),
          New.Variety.IsEigenQuotient
            (fun _ : Unit ↦ New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
              (New.decompGroup Gal(New.Ω/E) A) Y n)
            (fun _ : Unit ↦ carayolSlotOp T_w S_w) (carayolSlotVal aT aS)
            (r.comp (New.decompGroup Gal(New.Ω/E) A).subtype) (fun _ : Unit ↦ Fmap) →
          New.GaloisRep.IsGoodAt r A ∧
          ∀ s : Gal(New.Ω/E), New.IsFrob A wE.q s⁻¹ →
            New.GaloisRep.PolyKillsAt r A s (carayolHeckePoly u.q aT aS)) := by
  let _ := ‹NumberField.IsTotallyReal F›
  have : FaithfulSMul (CommRingCat.of R) New.Ω :=
    (faithfulSMul_iff_algebraMap_injective (CommRingCat.of R) New.Ω).mpr
      (New.Variety.injective_of_subalgebra_of_charZero R New.Ω (algebraMap R New.Ω))
  obtain ⟨T_w, hT, -⟩ := carayol_correspondenceOperator_of_galoisCover (ℓ := ℓ) hG uT hinvT n
  obtain ⟨S_w, hS, -⟩ := carayol_correspondenceOperator_of_galoisCover (ℓ := ℓ) hG uS hinvS n
  have h_inj : Function.Injective
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).map π₁.op).hom :=
    carayol_galoisCover_ellAdicCohom_injective (ℓ := ℓ) hG n
  have : IsSeparated Y.hom := inferInstance
  obtain ⟨_, hW_charted⟩ := carayol_galoisCover_charted_over_Omega (R := CommRingCat.of R) (d := d) hG
  refine ⟨T_w, S_w, hT, hS, ?_, ?_⟩
  · intro p f _ A hR hℓ hp h_cong s hs x
    exact carayol_eichler_shimura_away hR hℓ hp π₁ uT uS n h_inj T_w S_w hT hS h_cong hs x
  · intro u hu_ell wE hwE_below hwE_q A hA hR h_cong N r aT aS Fmap h_eig
    exact carayol_good_and_polyKillsAt_of_eigenQuotient_at_ell
      hu_ell hwE_below hwE_q hA hR π₁ uT uS n h_inj T_w S_w hT hS h_cong h_eig

end CongruenceFactorization

end Lib.HilbertGalois.Carayol
