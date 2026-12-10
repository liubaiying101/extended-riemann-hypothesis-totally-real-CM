module

public import Lib.HilbertGalois.Carayol.CarayolHeckeIsogeny
public import Lib.HilbertGalois.Carayol.CarayolMoritaKernelEquation
public import Lib.HilbertGalois.Carayol.CarayolSimilGraphClosure
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.TotallySplit
public import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower
public import TauCeti.RingTheory.Henselian.Basic
import Lib.HilbertGalois.Carayol.CarayolCongruenceFactorization
import TauCeti.NumberTheory.NumberField.Countable

/-!
# Split-place residue identification & arc-wise Carayol congruence factorization

Provides the concrete congruence-relation engine for `G'(𝔸_f)` Kuga–Sato Hecke covers:
* `carayolSplitResEquiv`, `carayolSplitSubmoduleEquiv`, `carayolSplitDim1Equiv`: identifies
  `(ResField (wE.below F))²` with `(ResField wE)²` at a split place `wE` (`wE.q = (wE.below F).q`).
* `carayolPullbackMapBC`: public `New.IsGroupBaseChange` witness for `y.pullbackMap hf`.
* `carayolSimil_arc_factorsThrough_sup`: from concrete `CarayolPolarizedIsogeny`s `ψ_A : y ⟶ y_A`
  along a valuative arc `V ⊆ ℂ`, produces twisted reductions `g_A : x₀ ⟶ x_A` and deduces
  `FactorsThrough (· ⊔ U)` (`U ≠ ⊥`) on `kugaSato ν`.
* `carayolSimil_congruenceRelation`: discharges `h_arc` in `carayol_kugaSato_congruenceRelation`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing Submodule MonoidalCategory
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section SplitResEquiv

variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]

/-- Canonical ring isomorphism `New.ResField (wE.below F) ≃+* New.ResField wE` when `wE.q = (wE.below F).q`. -/
def carayolSplitResEquiv (wE : New.FinPlace E) (hwE_q : wE.q = (wE.below F).q) :
    New.ResField (wE.below F) ≃+* New.ResField wE := by
  let ψ₀ : 𝓞 F →+* New.ResField wE :=
    (algebraMap (𝓞 E) (New.ResField wE)).comp (RingOfIntegers.mapRingHom (algebraMap F E))
  have hker : RingHom.ker (algebraMap (𝓞 F) (New.ResField (wE.below F))) ≤ RingHom.ker ψ₀ := by
    intro a ha
    rw [RingHom.mem_ker, New.algebraMap_ResField_eq_zero, New.FinPlace.mem_comap] at ha
    rw [RingHom.mem_ker]; exact New.algebraMap_ResField_eq_zero.mpr ha
  let e₀ := RingHom.quotientKerEquivOfSurjective (New.algebraMap_ResField_surjective (wE.below F))
  let f : New.ResField (wE.below F) →+* New.ResField wE :=
    (Ideal.Quotient.lift _ ψ₀ hker).comp e₀.symm.toRingHom
  have _ := Fintype.ofFinite (New.ResField (wE.below F))
  have _ := Fintype.ofFinite (New.ResField wE)
  have hcard : Fintype.card (New.ResField (wE.below F)) = Fintype.card (New.ResField wE) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      New.card_ResField, New.card_ResField, hwE_q]
  exact RingEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩)

/-- Maps a subspace along a ring equivalence `e : R₁ ≃+* R₂` coordinatewise on `Fin 2`. -/
def carayolSplitSubmod {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] (e : R₁ ≃+* R₂)
    (A : Submodule R₁ (Fin 2 → R₁)) : Submodule R₂ (Fin 2 → R₂) where
  carrier := {y | (fun i ↦ e.symm (y i)) ∈ A}
  zero_mem' := by
    have h0 : (fun _ : Fin 2 ↦ e.symm (0 : R₂)) = 0 := funext fun _ ↦ map_zero e.symm
    change (fun i ↦ e.symm (0 : R₂)) ∈ A
    rw [h0]; exact A.zero_mem
  add_mem' {a b} ha hb := by
    have h1 : (fun i ↦ e.symm ((a + b) i)) = (fun i ↦ e.symm (a i)) + (fun i ↦ e.symm (b i)) :=
      funext fun i ↦ map_add e.symm _ _
    change (fun i ↦ e.symm ((a + b) i)) ∈ A
    rw [h1]; exact A.add_mem ha hb
  smul_mem' r x ha := by
    have h1 : (fun i ↦ e.symm ((r • x) i)) = e.symm r • (fun i ↦ e.symm (x i)) :=
      funext fun i ↦ map_mul e.symm _ _
    change (fun i ↦ e.symm ((r • x) i)) ∈ A
    rw [h1]; exact A.smul_mem _ ha

/-- Lattice order-isomorphism between subspaces of `(ResField (wE.below F))²` and `(ResField wE)²`. -/
def carayolSplitSubmoduleEquiv (wE : New.FinPlace E) (hwE_q : wE.q = (wE.below F).q) :
    Submodule (New.ResField (wE.below F)) (Fin 2 → New.ResField (wE.below F)) ≃o
      Submodule (New.ResField wE) (Fin 2 → New.ResField wE) :=
  let e := carayolSplitResEquiv wE hwE_q
  { toFun := carayolSplitSubmod e
    invFun := carayolSplitSubmod e.symm
    left_inv := fun A ↦ Submodule.ext fun x ↦ by
      change (fun i ↦ e.symm (e.symm.symm (x i))) ∈ A ↔ x ∈ A; simp
    right_inv := fun A ↦ Submodule.ext fun x ↦ by
      change (fun i ↦ e.symm.symm (e.symm (x i))) ∈ A ↔ x ∈ A; simp
    map_rel_iff' := fun {A B} ↦
      ⟨fun h x hx ↦ by
        have hx' : (fun i ↦ e (x i)) ∈ carayolSplitSubmod e A := by
          change (fun i ↦ e.symm (e (x i))) ∈ A; simpa using hx
        have hmem := h hx'
        change (fun i ↦ e.symm (e (x i))) ∈ B at hmem; simpa using hmem,
       fun h _ hy ↦ h hy⟩ }

/-- Equivalence `CarayolDim1Subspace (wE.below F) ≃ CarayolDim1Subspace wE` when `wE.q = (wE.below F).q`. -/
def carayolSplitDim1Equiv (wE : New.FinPlace E) (hwE_q : wE.q = (wE.below F).q) :
    CarayolDim1Subspace (wE.below F) ≃ CarayolDim1Subspace wE := by
  let e := carayolSplitResEquiv wE hwE_q
  let S := carayolSplitSubmoduleEquiv wE hwE_q
  have hfin (A : Submodule (New.ResField (wE.below F)) (Fin 2 → New.ResField (wE.below F))) :
      Module.finrank (New.ResField wE) (S A) = Module.finrank (New.ResField (wE.below F)) A := by
    have hS (y : Fin 2 → New.ResField wE) : y ∈ S A ↔ (fun k ↦ e.symm (y k)) ∈ A := Iff.rfl
    let b := Module.finBasis (New.ResField (wE.below F)) A
    let f : Fin (Module.finrank (New.ResField (wE.below F)) A) → S A :=
      fun i ↦ ⟨fun k ↦ e ((b i).1 k), (hS _).mpr (by simp)⟩
    have hli : LinearIndependent (New.ResField wE) f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hg' : ∑ j, e.symm (g j) • b j = 0 := Subtype.ext <| funext fun k ↦ by
        have hk := congrArg (fun z : S A ↦ e.symm (z.1 k)) hg
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, map_sum, map_mul, f,
          e.symm_apply_apply] at hk ⊢
        exact hk
      exact e.symm.map_eq_zero_iff.mp (Fintype.linearIndependent_iff.mp b.linearIndependent _ hg' i)
    have hsp : ⊤ ≤ Submodule.span (New.ResField wE) (Set.range f) := by
      rintro ⟨y, hy⟩ _
      have hy' := (hS y).mp hy
      let x : A := ⟨fun k ↦ e.symm (y k), hy'⟩
      have h_eq : (⟨y, hy⟩ : S A) = ∑ j, e (b.repr x j) • f j := by
        refine Subtype.ext (funext fun k ↦ ?_)
        have hk := congrArg (fun z : A ↦ e (z.1 k)) (b.sum_repr x)
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, map_sum, map_mul, x, e.apply_symm_apply, f] at hk ⊢
        exact hk.symm
      rw [h_eq]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    exact (Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)).trans (Fintype.card_fin _)
  exact
    { toFun := fun L ↦ ⟨S L.1, (hfin L.1).trans L.2⟩
      invFun := fun L ↦ ⟨S.symm L.1, by rw [← hfin (S.symm L.1), S.apply_symm_apply L.1]; exact L.2⟩
      left_inv := fun L ↦ Subtype.ext (S.symm_apply_apply L.1)
      right_inv := fun L ↦ Subtype.ext (S.apply_symm_apply L.1) }

end SplitResEquiv

section ArcCongruence

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [NumberField.IsTotallyReal F] in
/-- Public `New.IsGroupBaseChange` witness for `CarayolThetaObject.pullbackMap`. -/
theorem carayolPullbackMapBC {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {T₀ T : Scheme} {x₀ : CarayolThetaObject X T₀} {x : CarayolThetaObject X T}
    {f : T₀ ⟶ T} (hf : f ≫ x = x₀) :
    New.IsGroupBaseChange f (x.pullbackMap hf) := by
  have h_comp : (x.pullbackMap hf).left ≫ x.toFamily.left = x₀.toFamily.left :=
    x.isGroupBaseChange.isPullback.lift_fst _ _ _
  have h_square : IsPullback ((x.pullbackMap hf).left ≫ x.toFamily.left)
      x₀.groupScheme.hom X.total.hom x₀ := by
    simpa only [h_comp] using x₀.isGroupBaseChange.isPullback
  have hx₀_bc := x₀.isGroupBaseChange
  subst hf
  refine ⟨.of_right h_square (x.pullbackMap rfl).w x.isGroupBaseChange.isPullback, fun {U} ↦ ?_⟩
  let e := hx₀_bc.pointEquiv ≪≫ₗ (x.isGroupBaseChange.pointEquiv (T := (Over.map f).obj U)).symm
  have he u : (Over.map f).map u ≫ x.pullbackMap rfl = e u :=
    x.isGroupBaseChange.pointEquiv.eq_symm_apply.mpr (Over.OverMorphism.ext (u.left ≫= h_comp))
  exact ⟨fun u v ↦ by rw [he, he, he, e.map_add], fun c u ↦ by rw [he, he, e.map_smul]⟩

/-- **Arc-wise Carayol congruence factorization on Kuga–Sato `kugaSato ν`**:
from concrete polarized isogenies `ψ_A : y ⟶ y_A` over `V : ValuationSubring ℂ` with Morita
`wE`-torsion local equations, produces twisted reductions `g_A : x₀ ⟶ x_A` and deduces
`FactorsThrough (· ⊔ U)` (`U ≠ ⊥`) on `kugaSato ν`. -/
theorem carayolSimil_arc_factorsThrough_sup {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    (G : CarayolGoodReductionDatum F (cmCompositum F d) R)
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH G.base.left
      (G.base.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) R)))
    (hX : X.total = G.univAb) {ν : ℕ}
    (wE : New.FinPlace (cmCompositum F d)) {p f : ℕ} [Fact p.Prime] (hwE_q : wE.q = p ^ f)
    {V : ValuationSubring ℂ} {k : Type} [Field k] [IsAlgClosed k] [CharP k p]
    {π : V →+* k} (hπ : Function.Surjective π)
    (hcard_unit : IsUnit (Nat.card H : k)) {b : ℤ}
    (h_cop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (y : CarayolThetaObject X (Spec (CommRingCat.of V)))
    (yA : Submodule (New.ResField wE) (Fin 2 → New.ResField wE) →
      CarayolThetaObject X (Spec (CommRingCat.of V)))
    (ψA : ∀ A, CarayolPolarizedIsogeny y (yA A))
    (hψ_mult : ∀ A, (ψA A).mult = wE.q ^ Module.finrank (New.ResField wE) A)
    (h_ann : ∀ A ⦃T : Over (Spec (CommRingCat.of V))⦄ (u : T ⟶ y.groupScheme),
      u ≫ (ψA A).hom = 0 → u ≫ ((wE.q ^ 2) • 𝟙 y.groupScheme) = 0)
    {M : Type} (torsionPt : M → (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y.groupScheme))
    (U : Submodule (New.ResField wE) (Fin 2 → New.ResField wE))
    (cFam : Submodule (New.ResField wE) (Fin 2 → New.ResField wE) →
      (Fin 2 → New.ResField wE) → M)
    {υM : M → M}
    (h_into_conj : ∀ (A : Submodule (New.ResField wE) (Fin 2 → New.ResField wE)) (m : M),
      torsionPt m ≫ (ψA A).hom = 0 → ∃ v : A, cFam A v.1 = υM m)
    (h_kills : ∀ (A : Submodule (New.ResField wE) (Fin 2 → New.ResField wE)) (v : A),
      torsionPt (cFam A v.1) ≫ (ψA A).hom = 0)
    (x₀ : CarayolThetaObject X (Spec (CommRingCat.of k))) (hx₀ : New.specMap π ≫ y = x₀)
    (hrig₀ : CarayolHasSpanningCoords x₀)
    (hrigA : ∀ (A : Submodule (New.ResField wE) (Fin 2 → New.ResField wE))
      (x : CarayolThetaObject X (Spec (CommRingCat.of k))),
      New.specMap ((iterateFrobenius k p ((2 - Module.finrank (New.ResField wE) A) * f)).comp π) ≫ yA A = x →
      CarayolHasSpanningCoords x)
    (hbaseA : ∀ A : Submodule (New.ResField wE) (Fin 2 → New.ResField wE),
      New.specMap ((iterateFrobenius k p ((2 - Module.finrank (New.ResField wE) (↥(A ⊔ U))) * f)).comp π) ≫
        yA (A ⊔ U) ≫ (G.base.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) R)) =
      New.specMap ((iterateFrobenius k p ((2 - Module.finrank (New.ResField wE) A) * f)).comp π) ≫
        yA A ≫ (G.base.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) R)))
    (h_local : ∀ (A₁ A₂ : Submodule (New.ResField wE) (Fin 2 → New.ResField wE))
      (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
      (u : New.specOver k B ⟶ x₀.groupScheme)
      (qx₀ : New.IsGroupBaseChange (New.specMap π) (y.pullbackMap hx₀))
      (x₁ : CarayolThetaObject X (Spec (CommRingCat.of k)))
      (hx₁ : New.specMap ((iterateFrobenius k p
        ((2 - Module.finrank (New.ResField wE) A₁) * f)).comp π) ≫ yA A₁ = x₁)
      (qx₁ : New.IsGroupBaseChange (New.specMap ((iterateFrobenius k p
        ((2 - Module.finrank (New.ResField wE) A₁) * f)).comp π)) ((yA A₁).pullbackMap hx₁)),
      (∃ g : x₀.groupScheme ⟶ x₁.groupScheme,
        CarayolTwistedReduction qx₀ qx₁ (ψA A₁).hom g ∧ u ≫ g = 0) →
      ∃ (θ : B) (m m' : ℕ),
        p ^ ((2 - Module.finrank (New.ResField wE) A₁) * f) * m =
          p ^ ((2 - Module.finrank (New.ResField wE) A₂) * f) * m' ∧
        CarayolIsLocalEquation torsionPt (fun v : A₁ ↦ cFam A₁ v.1) (qx₀.pointEquiv u) (θ ^ m) ∧
        CarayolIsLocalEquation torsionPt (fun v : A₂ ↦ cFam A₂ v.1)
          ((star (carayolHalfInt F d) - b) ^ (2 * f) • qx₀.pointEquiv u) (θ ^ m'))
    (QA : ∀ A, Fin ν → (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ (yA A).groupScheme))
    (hlev : ∀ (A : Submodule (New.ResField wE) (Fin 2 → New.ResField wE))
      (xU x : CarayolThetaObject X (Spec (CommRingCat.of k))),
      New.specMap ((iterateFrobenius k p ((2 - Module.finrank (New.ResField wE) (↥(A ⊔ U))) * f)).comp π) ≫
        yA (A ⊔ U) = xU →
      New.specMap ((iterateFrobenius k p ((2 - Module.finrank (New.ResField wE) A) * f)).comp π) ≫
        yA A = x →
      ∀ j : xU.groupScheme ⟶ x.groupScheme, New.IsAdditive j →
      ∀ s : Lev, xU.levelPoints s ≫ j = x.levelPoints s)
    (hQ : ∀ (A : Submodule (New.ResField wE) (Fin 2 → New.ResField wE))
      (xU x : CarayolThetaObject X (Spec (CommRingCat.of k)))
      (hxU : New.specMap ((iterateFrobenius k p ((2 - Module.finrank (New.ResField wE) (↥(A ⊔ U))) * f)).comp π) ≫
        yA (A ⊔ U) = xU)
      (hx : New.specMap ((iterateFrobenius k p ((2 - Module.finrank (New.ResField wE) A) * f)).comp π) ≫
        yA A = x)
      (qxU : New.IsGroupBaseChange (New.specMap ((iterateFrobenius k p
        ((2 - Module.finrank (New.ResField wE) (↥(A ⊔ U))) * f)).comp π)) ((yA (A ⊔ U)).pullbackMap hxU))
      (qx : New.IsGroupBaseChange (New.specMap ((iterateFrobenius k p
        ((2 - Module.finrank (New.ResField wE) A) * f)).comp π)) ((yA A).pullbackMap hx))
      (j : xU.groupScheme ⟶ x.groupScheme), New.IsAdditive j →
      ∀ i : Fin ν, qxU.pullSection (QA (A ⊔ U) i) ≫ j = qx.pullSection (QA A i)) :
    Function.FactorsThrough
      (fun A : Submodule (New.ResField wE) (Fin 2 → New.ResField wE) ↦
        New.specMap ((iterateFrobenius k p ((2 - Module.finrank (New.ResField wE) A) * f)).comp π) ≫
          (yA A).pointOf (QA A) ≫ (carayolKugaSatoIso G X hX ν).hom.left)
      (· ⊔ U) := by
  let _ := ‹Fact p.Prime›
  have hq_pos : 0 < wE.q := by rw [hwE_q]; exact pow_pos (Fact.out : Nat.Prime p).pos f
  have : NeZero (wE.q ^ 2) := ⟨pow_ne_zero 2 hq_pos.ne'⟩
  let mExp (A : Submodule (New.ResField wE) (Fin 2 → New.ResField wE)) : ℕ :=
    (2 - Module.finrank (New.ResField wE) A) * f
  have hmul (A : Submodule (New.ResField wE) (Fin 2 → New.ResField wE)) :
      p ^ mExp A * (ψA A).mult = wE.q ^ 2 := by
    have hle : Module.finrank (New.ResField wE) A ≤ 2 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le A
    dsimp only [mExp]
    rw [hψ_mult A, pow_mul', ← hwE_q, ← pow_add, Nat.sub_add_cancel hle]
  choose xA hxA qx₀ qxA gA hgA hgA_cls hgA_isog using fun A ↦
    exists_carayolTwistedReduction_isIsogeny hπ hx₀ (ψA A).hom (ψA A).pull_picClass (hmul A)
  have hgA_lin (A) : New.IsLinear (R := 𝓞 (cmCompositum F d)) (gA A) := (hgA A).isLinear
  have hkill (A) (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
      (u : New.specOver k B ⟶ x₀.groupScheme) (hu : u ≫ gA A = 0) :
      u ≫ (p ^ (2 * f) • 𝟙 x₀.groupScheme) = 0 := by
    have hq2 : wE.q ^ 2 = p ^ (2 * f) := by rw [hwE_q, ← pow_mul, mul_comm]
    rw [← hq2]
    exact (hgA A).comp_nsmul_id_eq_zero hrig₀ hcard_unit (hgA_cls A) (h_ann A) B u hu
  have hfac (A₁ A₂ : Submodule (New.ResField wE) (Fin 2 → New.ResField wE)) :
      ∃ ν' : (xA A₁).groupScheme ⟶ (xA A₂).groupScheme,
        New.IsAdditive ν' ∧
        gA A₁ ≫ ν' = (star (carayolHalfInt F d) - b) ^ (2 * f) • gA A₂ := by
    refine carayolTwistedReduction_exists_comp_eq_smul
      (hgA A₁) (hgA A₂) torsionPt (fun v : A₁ ↦ cFam A₁ v.1) (fun v : A₂ ↦ cFam A₂ v.1)
      (υ := (star (carayolHalfInt F d) - b) ^ (2 * f)) (υM := υM)
      (fun m hm ↦ h_into_conj A₁ m hm) (fun v ↦ h_kills A₂ v) ?_
    intro B _ _ _ _ u hu
    exact h_local A₁ A₂ B u (qx₀ A₁) (xA A₁) (hxA A₁) (qxA A₁) ⟨gA A₁, hgA A₁, hu⟩
  have h_sup := carayol_factorsThrough_sup_on_kugaSato (X := X) (l := p) (n := 2 * f) (b := b)
    (μ := wE.q ^ 2) h_cop hcard_unit wE U (x₀ := x₀) xA gA
    (fun A ↦ hrigA A (xA A) (hxA A)) hgA_cls
    (fun A ↦ by rw [← hxA (A ⊔ U), ← hxA A]; exact hbaseA A) hkill
    (fun A ↦ hfac A (A ⊔ U)) (fun A ↦ hfac (A ⊔ U) A)
    (fun A j hj _ s ↦ hlev A (xA (A ⊔ U)) (xA A) (hxA (A ⊔ U)) (hxA A) j hj s)
    (fun A i ↦ (qxA A).pullSection (QA A i))
    (fun A j hj _ i ↦ hQ A (xA (A ⊔ U)) (xA A) (hxA (A ⊔ U)) (hxA A) (qxA (A ⊔ U)) (qxA A) j hj i)
  intro A B hAB
  have hpt (C : Submodule (New.ResField wE) (Fin 2 → New.ResField wE)) :
      New.specMap ((iterateFrobenius k p (mExp C)).comp π) ≫ (yA C).pointOf (QA C) =
        (xA C).pointOf (fun i ↦ (qxA C).pullSection (QA C i)) := by
    let fC := New.specMap ((iterateFrobenius k p (mExp C)).comp π)
    let p₁ : Over.mk (fC ≫ yA C) ⟶ X.fibrePower (Fin ν) :=
      Over.homMk (fC ≫ (yA C).pointOf (QA C)) (by simp [fC])
    let p₂ : Over.mk (fC ≫ yA C) ⟶ X.fibrePower (Fin ν) :=
      Over.homMk ((xA C).pointOf (fun i ↦ (qxA C).pullSection (QA C i)))
        (by rw [CarayolThetaObject.pointOf_hom, hxA C]; rfl)
    refine congrArg Over.Hom.left (Limits.Pi.hom_ext p₁ p₂ fun i ↦ Over.OverMorphism.ext ?_)
    change fC ≫ (yA C).pointOf (QA C) ≫ X.fibreProj i =
      (xA C).pointOf (fun i ↦ (qxA C).pullSection (QA C i)) ≫ X.fibreProj i
    rw [CarayolThetaObject.pointOf_proj, CarayolThetaObject.pointOf_proj]
    have h_fam : (xA C).toFamily.left = ((yA C).pullbackMap (hxA C)).left ≫ (yA C).toFamily.left :=
      ((yA C).isGroupBaseChange.isPullback.lift_fst _ _ _).symm
    rw [h_fam, ← Category.assoc, (qxA C).pullSection_comp_assoc, Category.assoc]
  have hAB' : New.specMap ((iterateFrobenius k p (mExp A)).comp π) ≫ (yA A).pointOf (QA A) =
      New.specMap ((iterateFrobenius k p (mExp B)).comp π) ≫ (yA B).pointOf (QA B) := by
    rw [hpt A, hpt B]; exact h_sup.2 hAB
  exact congrArg (· ≫ (carayolKugaSatoIso G X hX ν).hom.left) hAB'

/-- **Scheme-level Carayol congruence relation on a `G'(𝔸_f)` Hecke graph-closure cover**:
discharges `h_arc` in `carayol_kugaSato_congruenceRelation` from arc-wise `FactorsThrough (· ⊔ U)`
over `ValuationSubring ℂ`. -/
theorem carayolSimil_congruenceRelation {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)} [IsNoetherianRing R] [Algebra R ℂ]
    {Y : Over (Spec (CommRingCat.of R))} [IsProper Y.hom] [New.Variety.HasProjEmbedding Y.hom]
    {ν : ℕ} (datumPt : CarayolSimilModuliPoint F D d ν → (New.specOver R ℂ ⟶ Y))
    {J : Type} [Finite J] {γ : J → carayolSimilAdelic D d}
    (C : CarayolSimilGraphClosure datumPt γ)
    {ι : Type} [Finite ι] (pts : ι → CarayolSimilModuliPoint F D d ν)
    (hdense : New.IsDenseFamily fun i ↦ (C.point (pts i)).left)
    (wE : New.FinPlace (cmCompositum F d)) [Fintype (CarayolDim1Subspace wE)]
    {𝔭 : Set R} {p f : ℕ} [Fact p.Prime]
    (π₁ : C.scheme ⟶ Y) (uT : CarayolDim1Subspace wE → (C.scheme ⟶ Y)) (uS : Unit → (C.scheme ⟶ Y))
    (h_arc_sup : ∀ (i : ι) (v : Valuation ℂ NNReal)
      (α : Spec (CommRingCat.of v.valuationSubring) ⟶ C.scheme.left),
      New.specMap v.valuationSubring.subtype ≫ α = (C.point (pts i)).left →
      ∀ [CharP (IsLocalRing.ResidueField v.valuationSubring) p],
      (∀ r ∈ 𝔭, (Spec.preimage (New.specMap (IsLocalRing.residue v.valuationSubring) ≫ α ≫ C.scheme.hom)).hom r = 0) →
      ∃ U ≠ ⊥, Function.FactorsThrough
        (fun A : Submodule (New.ResField wE) (Fin 2 → New.ResField wE) ↦
          let idx := (Equiv.ofBijective _ (carayolLegToSubspace_bijective wE)).symm A
          Spec.map (CommRingCat.ofHom (iterateFrobenius (IsLocalRing.ResidueField v.valuationSubring) p
            (carayolLegExp idx * f))) ≫
            New.specMap (IsLocalRing.residue v.valuationSubring) ≫ α ≫ (carayolLegMap π₁ uT uS idx).left)
        (· ⊔ U)) :
    New.Variety.CongruenceRelation (carayolLegMult wE.q) 𝔭 p
      (fun idx ↦ carayolLegExp idx * f) (carayolLegMap π₁ uT uS) := by
  have : IsProper C.scheme.hom := (carayolReducedClosure_isProper_and_projective C).1
  refine carayol_kugaSato_congruenceRelation wE (R := CommRingCat.of R) π₁ uT uS fun z hz_char hz_van ↦ ?_
  obtain ⟨i, v, α, hα_pt, hz⟩ := carayolReducedClosure_exists_arc C pts hdense z
  let K := IsLocalRing.ResidueField v.valuationSubring
  have h_pt : (New.specMap (IsLocalRing.residue v.valuationSubring) ≫ α) (IsLocalRing.closedPoint _) = z :=
    (congrArg α (PrimeSpectrum.comap_residue _ _)).trans hz
  obtain ⟨ρ', hρ'_fac⟩ : ∃ ρ' : C.scheme.left.residueField z →+* K,
      New.specMap ρ' ≫ C.scheme.left.fromSpecResidueField z =
        New.specMap (IsLocalRing.residue v.valuationSubring) ≫ α := by
    rw [← h_pt]
    exact ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField _ _
      (New.specMap (IsLocalRing.residue v.valuationSubring) ≫ α)⟩
  have hK_char : CharP K p := charP_of_injective_ringHom ρ'.injective p
  have h_van : ∀ r ∈ 𝔭, (Spec.preimage (New.specMap (IsLocalRing.residue v.valuationSubring) ≫ α ≫ C.scheme.hom)).hom r = 0 := by
    intro r hr
    rw [← Category.assoc (New.specMap (IsLocalRing.residue v.valuationSubring)), ← hρ'_fac,
      Category.assoc (New.specMap ρ'), Spec.preimage_comp]
    simpa [New.specMap, map_zero] using congrArg ρ' (hz_van r hr)
  obtain ⟨U, hU, hv_fac⟩ := h_arc_sup i v α hα_pt h_van
  refine ⟨K, inferInstance, ρ', U, _, hU, hv_fac, fun idx ↦ ?_⟩
  have hid : (Equiv.ofBijective _ (carayolLegToSubspace_bijective wE)).symm (carayolLegToSubspace wE idx) = idx :=
    Equiv.symm_apply_apply _ idx
  dsimp only; rw [hid, ← Category.assoc (New.specMap ρ'), hρ'_fac, Category.assoc]

end ArcCongruence

end Lib.HilbertGalois.Carayol
