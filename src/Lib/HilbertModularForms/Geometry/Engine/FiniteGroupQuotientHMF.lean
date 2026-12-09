module

public import Lib.HilbertModularForms.Geometry.Engine.LeftExactCechBaseChange
public import Mathlib.RingTheory.Flat.Stability
import Mathlib.Tactic.Lemma

/-!
# Finite-Group Invariants of `FlatCechDatum` Without Inverting `|G|` (and Galois Descent to `ℤ_[p]`)

Appending `g ↦ act g - id` to `D.δ` cuts out `G`-invariants inside `cechSections D B` as another
`FlatCechDatum O` without ever inverting `|G|`, `2`, or `p`, so arbitrary-module `q`-expansion
injectivity and descent (`LeftExactCechBaseChange`) hold automatically for finite-group invariants.
-/

@[expose] public section

noncomputable section

open LinearMap TensorProduct
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

/-- An `O`-linear action of a finite group `G` on the cochain term `∀ i, D.M i` of `D`. -/
structure FlatCechGroupAction {O : Type} [CommRing O] (D : FlatCechDatum O) (G : Type)
    [Group G] [Fintype G] where
  act : G →* Module.End O (∀ i : D.I, D.M i)

variable {O : Type} [CommRing O]

/-- Enlarged `FlatCechDatum O` cutting out `G`-invariants inside `cechSections D B`. -/
def flatCechInvariantsDatum (D : FlatCechDatum O) {G : Type} [Group G] [Fintype G]
    (ρ : FlatCechGroupAction D G) : FlatCechDatum O :=
  let N' : D.J ⊕ (G × D.I) → Type := fun j ↦ match j with | Sum.inl j => D.N j | Sum.inr p => D.M p.2
  letI instA : ∀ j, AddCommGroup (N' j) := fun j ↦
    match j with | Sum.inl j => D.instAddN j | Sum.inr p => D.instAddM p.2
  letI instM : ∀ j, Module O (N' j) := fun j ↦
    match j with | Sum.inl j => D.instModN j | Sum.inr p => D.instModM p.2
  letI instF : ∀ j, Module.Flat O (N' j) := fun j ↦
    match j with | Sum.inl j => D.instFlatN j | Sum.inr p => D.instFlatM p.2
  { I := D.I, J := D.J ⊕ (G × D.I), M := D.M, N := N'
    instAddN := instA, instModN := instM, instFlatN := instF
    δ := LinearMap.pi fun j ↦
      match j with
      | Sum.inl j => (LinearMap.proj j).comp D.δ
      | Sum.inr (g, i) => (LinearMap.proj i).comp (ρ.act g - LinearMap.id) }

/-- Base-changed `G`-action on `∀ i, B ⊗[O] D.M i` via `entry`-wise `lTensor B`. -/
def cechAmbientAct (D : FlatCechDatum O) {G : Type} [Group G] [Fintype G]
    (ρ : FlatCechGroupAction D G) (B : Type) [AddCommGroup B] [Module O B] (g : G) :
    (∀ i : D.I, B ⊗[O] D.M i) →ₗ[O] (∀ i : D.I, B ⊗[O] D.M i) :=
  open Classical in
  LinearMap.pi fun i₂ ↦
    ∑ i₁ : D.I,
      (LinearMap.lTensor B ((LinearMap.proj i₂).comp
        ((ρ.act g).comp (LinearMap.single O D.M i₁)))).comp (LinearMap.proj i₁)

/-- Explicit submodule of `G`-invariants in `cechSections D B`. -/
def cechInvariants (D : FlatCechDatum O) {G : Type} [Group G] [Fintype G]
    (ρ : FlatCechGroupAction D G) (B : Type) [AddCommGroup B] [Module O B] :
    Submodule O (cechSections D B) where
  carrier := {x | ∀ g : G, cechAmbientAct D ρ B g x.1 = x.1}
  zero_mem' g := by simp
  add_mem' {x y} hx hy g := by simp [map_add, hx g, hy g]
  smul_mem' r {x} hx g := by simp [map_smul, hx g]

/-- Restriction of scalars of a `FlatCechDatum O'` along a flat ring extension `O → O'`. -/
def flatCechRestrictScalars {O' : Type} [CommRing O'] [Algebra O O'] [Module.Flat O O']
    (D : FlatCechDatum O') : FlatCechDatum O :=
  letI instMM : ∀ i, Module O (D.M i) := fun i ↦ Module.compHom (D.M i) (algebraMap O O')
  letI instMN : ∀ j, Module O (D.N j) := fun j ↦ Module.compHom (D.N j) (algebraMap O O')
  { I := D.I
    J := D.J
    M := D.M
    N := D.N
    instModM := instMM
    instFlatM := fun i ↦
      haveI : IsScalarTower O O' (D.M i) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
      Module.Flat.trans O O' (D.M i)
    instModN := instMN
    instFlatN := fun j ↦
      haveI : IsScalarTower O O' (D.N j) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
      Module.Flat.trans O O' (D.N j)
    δ :=
      { toFun := D.δ
        map_add' := D.δ.map_add
        map_smul' := fun r x ↦ by
          change D.δ (algebraMap O O' r • x) = algebraMap O O' r • D.δ x
          exact D.δ.map_smul (algebraMap O O' r) x } }

private lemma cechDiff_apply (D' : FlatCechDatum O) (B : Type) [AddCommGroup B] [Module O B]
    (y : ∀ i : D'.I, B ⊗[O] D'.M i) (j : D'.J) :
    cechDiff D' B y j = ∑ i : D'.I, LinearMap.lTensor B (D'.entry i j) (y i) := by
  simp only [cechDiff, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]

private lemma mem_cechSections_invariants_iff (D : FlatCechDatum O) {G : Type} [Group G]
    [Fintype G] (ρ : FlatCechGroupAction D G) (B : Type) [AddCommGroup B] [Module O B]
    (y : ∀ i : D.I, B ⊗[O] D.M i) :
    cechDiff (flatCechInvariantsDatum D ρ) B y = 0 ↔
      cechDiff D B y = 0 ∧ ∀ g : G, cechAmbientAct D ρ B g y = y := by
  open Classical in
  have hlTensor_sub : ∀ {M₁ M₂ : Type} [AddCommGroup M₁] [Module O M₁]
      [AddCommGroup M₂] [Module O M₂] (f₁ f₂ : M₁ →ₗ[O] M₂) (u : B ⊗[O] M₁),
      LinearMap.lTensor B (f₁ - f₂) u = LinearMap.lTensor B f₁ u - LinearMap.lTensor B f₂ u := by
    intro M₁ M₂ _ _ _ _ f₁ f₂ u
    induction u using TensorProduct.inductionOn with
    | tmul b m => simp only [LinearMap.lTensor_tmul, LinearMap.sub_apply, TensorProduct.tmul_sub]
    | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
  have h_inl : ∀ j : D.J,
      cechDiff (flatCechInvariantsDatum D ρ) B y (Sum.inl j) = cechDiff D B y j := fun _ ↦ rfl
  have h_inr : ∀ (g : G) (i₂ : D.I),
      cechDiff (flatCechInvariantsDatum D ρ) B y (Sum.inr (g, i₂)) =
        cechAmbientAct D ρ B g y i₂ - y i₂ := by
    intro g i₂
    have h_eq : cechDiff (flatCechInvariantsDatum D ρ) B y (Sum.inr (g, i₂)) =
        ∑ i₁ : D.I, LinearMap.lTensor B ((LinearMap.proj i₂).comp
          ((ρ.act g - LinearMap.id).comp (LinearMap.single O D.M i₁))) (y i₁) := by
      rw [cechDiff_apply (flatCechInvariantsDatum D ρ) B y (Sum.inr (g, i₂))]
      congr! 2 with i₁
    rw [h_eq]
    simp only [cechAmbientAct, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.comp_apply, LinearMap.proj_apply]
    trans ∑ i₁ : D.I,
        (LinearMap.lTensor B ((LinearMap.proj i₂).comp
          ((ρ.act g).comp (LinearMap.single O D.M i₁))) (y i₁) -
        LinearMap.lTensor B ((LinearMap.proj i₂).comp (LinearMap.single O D.M i₁)) (y i₁))
    · refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      trans LinearMap.lTensor B
          ((LinearMap.proj i₂).comp ((ρ.act g).comp (LinearMap.single O D.M i₁)) -
            (LinearMap.proj i₂).comp (LinearMap.single O D.M i₁)) (y i₁)
      · congr 1
      · exact hlTensor_sub _ _ (y i₁)
    · rw [Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single i₂]
      · have hid : (LinearMap.proj i₂).comp (LinearMap.single O D.M i₂) = LinearMap.id := by
          ext m; simp
        rw [hid, LinearMap.lTensor_id, LinearMap.id_apply]
      · intro i₁ _ hi₁
        have hzero : (LinearMap.proj i₂).comp (LinearMap.single O D.M i₁) = 0 := by
          ext m; simp [Pi.single_eq_of_ne (Ne.symm hi₁)]
        rw [hzero, LinearMap.lTensor_zero, LinearMap.zero_apply]
      · intro hi₂
        exact (hi₂ (Finset.mem_univ i₂)).elim
  constructor
  · intro hy
    refine ⟨funext fun j ↦ ?_, fun g ↦ funext fun i₂ ↦ ?_⟩
    · exact (h_inl j).symm.trans (congrFun hy (Sum.inl j : (flatCechInvariantsDatum D ρ).J))
    · have h0 : cechAmbientAct D ρ B g y i₂ - y i₂ = 0 :=
        (h_inr g i₂).symm.trans (congrFun hy (Sum.inr (g, i₂) : (flatCechInvariantsDatum D ρ).J))
      exact sub_eq_zero.mp h0
  · rintro ⟨hy, hinv⟩
    refine funext fun j ↦ ?_
    rcases j with j | ⟨g, i₂⟩
    · exact (h_inl j).trans (congrFun hy j)
    · exact (h_inr g i₂).trans (by rw [hinv g, sub_self]; rfl)

theorem nonempty_cechInvariants_equiv_cechSections (D : FlatCechDatum O) {G : Type} [Group G]
    [Fintype G] (ρ : FlatCechGroupAction D G) (B : Type) [AddCommGroup B] [Module O B] :
    ∃ e : cechSections (flatCechInvariantsDatum D ρ) B ≃ₗ[O] cechInvariants D ρ B,
      ∀ x, (e x).1.1 = x.1 := by
  refine ⟨{
    toFun := fun x ↦
      have hx := (mem_cechSections_invariants_iff D ρ B x.1).mp (LinearMap.mem_ker.mp x.2)
      ⟨⟨x.1, LinearMap.mem_ker.mpr hx.1⟩, hx.2⟩
    invFun := fun x ↦
      ⟨x.1.1, LinearMap.mem_ker.mpr <|
        (mem_cechSections_invariants_iff D ρ B x.1.1).mpr ⟨LinearMap.mem_ker.mp x.1.2, x.2⟩⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }, fun _ ↦ rfl⟩

private def invariantQExp (D : FlatCechDatum O) {G : Type} [Group G] [Fintype G]
    (ρ : FlatCechGroupAction D G) (QIdx : Type)
    (qexp : ∀ (B : Type) [AddCommGroup B] [Module O B], cechSections D B →ₗ[O] (QIdx → B))
    (B : Type) [AddCommGroup B] [Module O B] :
    cechSections (flatCechInvariantsDatum D ρ) B →ₗ[O] (QIdx → B) :=
  (qexp B).comp ((cechInvariants D ρ B).subtype.comp
    (Classical.choose (nonempty_cechInvariants_equiv_cechSections D ρ B)).toLinearMap)

private lemma invariantQExp_nat (D : FlatCechDatum O) {G : Type} [Group G] [Fintype G]
    (ρ : FlatCechGroupAction D G) (QIdx : Type)
    (qexp : ∀ (B : Type) [AddCommGroup B] [Module O B], cechSections D B →ₗ[O] (QIdx → B))
    (hnat : ∀ {B₁ B₂ : Type} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
      (f : B₁ →ₗ[O] B₂) (x : cechSections D B₁) (idx : QIdx),
      qexp B₂ (cechMap D f x) idx = f (qexp B₁ x idx))
    {B₁ B₂ : Type} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
    (f : B₁ →ₗ[O] B₂) (x : cechSections (flatCechInvariantsDatum D ρ) B₁) (idx : QIdx) :
    invariantQExp D ρ QIdx qexp B₂ (cechMap (flatCechInvariantsDatum D ρ) f x) idx =
      f (invariantQExp D ρ QIdx qexp B₁ x idx) := by
  have he₁ := Classical.choose_spec (nonempty_cechInvariants_equiv_cechSections D ρ B₁)
  have he₂ := Classical.choose_spec (nonempty_cechInvariants_equiv_cechSections D ρ B₂)
  have hval : (Classical.choose (nonempty_cechInvariants_equiv_cechSections D ρ B₂)
      (cechMap (flatCechInvariantsDatum D ρ) f x)).1 =
      cechMap D f (Classical.choose (nonempty_cechInvariants_equiv_cechSections D ρ B₁) x).1 :=
    Subtype.ext <| funext fun i ↦
      (congrFun (he₂ (cechMap (flatCechInvariantsDatum D ρ) f x)) i).trans
        (congrArg (LinearMap.rTensor (D.M i) f) (congrFun (he₁ x) i).symm)
  change qexp B₂ (Classical.choose (nonempty_cechInvariants_equiv_cechSections D ρ B₂)
      (cechMap (flatCechInvariantsDatum D ρ) f x)).1 idx =
    f (qexp B₁ (Classical.choose (nonempty_cechInvariants_equiv_cechSections D ρ B₁) x).1 idx)
  rw [hval, hnat]

theorem cechInvariants_qexp_injective_all_of_dvr [IsDomain O] [IsDiscreteValuationRing O]
    (D : FlatCechDatum O) {G : Type} [Group G] [Fintype G] (ρ : FlatCechGroupAction D G)
    {ϖ : O} (hϖ : Irreducible ϖ) (QIdx : Type)
    (qexp : ∀ (B : Type) [AddCommGroup B] [Module O B], cechSections D B →ₗ[O] (QIdx → B))
    (hnat : ∀ {B₁ B₂ : Type} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
      (f : B₁ →ₗ[O] B₂) (x : cechSections D B₁) (idx : QIdx),
      qexp B₂ (cechMap D f x) idx = f (qexp B₁ x idx))
    (hinjO : Function.Injective ((qexp O).comp (cechInvariants D ρ O).subtype))
    (hinjK : Function.Injective ((qexp (O ⧸ Ideal.span {ϖ})).comp
      (cechInvariants D ρ (O ⧸ Ideal.span {ϖ})).subtype))
    (B : Type) [AddCommGroup B] [Module O B] :
    Function.Injective ((qexp B).comp (cechInvariants D ρ B).subtype) := by
  let D' := flatCechInvariantsDatum D ρ
  let qexp' := invariantQExp D ρ QIdx qexp
  have hinjO' : Function.Injective (qexp' O) :=
    hinjO.comp (Classical.choose (nonempty_cechInvariants_equiv_cechSections D ρ O)).injective
  have hinjK' : Function.Injective (qexp' (O ⧸ Ideal.span {ϖ})) :=
    hinjK.comp (Classical.choose
      (nonempty_cechInvariants_equiv_cechSections D ρ (O ⧸ Ideal.span {ϖ}))).injective
  have hinjB' := cechSections_qexp_injective_all_of_dvr D' hϖ QIdx qexp'
    (invariantQExp_nat D ρ QIdx qexp hnat) hinjO' hinjK' B
  let eB := Classical.choose (nonempty_cechInvariants_equiv_cechSections D ρ B)
  have hcomp : (qexp B).comp (cechInvariants D ρ B).subtype =
      (qexp' B).comp eB.symm.toLinearMap := by
    ext x idx
    simp [qexp', invariantQExp, eB]
  rw [hcomp]
  exact hinjB'.comp eB.symm.injective

theorem cechInvariants_qexp_descent_all_of_dvr [IsDomain O] [IsDiscreteValuationRing O]
    (D : FlatCechDatum O) {G : Type} [Group G] [Fintype G] (ρ : FlatCechGroupAction D G)
    {ϖ : O} (hϖ : Irreducible ϖ) (QIdx : Type)
    (qexp : ∀ (B : Type) [AddCommGroup B] [Module O B], cechSections D B →ₗ[O] (QIdx → B))
    (hnat : ∀ {B₁ B₂ : Type} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
      (f : B₁ →ₗ[O] B₂) (x : cechSections D B₁) (idx : QIdx),
      qexp B₂ (cechMap D f x) idx = f (qexp B₁ x idx))
    (hinjO : Function.Injective ((qexp O).comp (cechInvariants D ρ O).subtype))
    (hinjK : Function.Injective ((qexp (O ⧸ Ideal.span {ϖ})).comp
      (cechInvariants D ρ (O ⧸ Ideal.span {ϖ})).subtype))
    {B₁ B₂ : Type} [AddCommGroup B₁] [Module O B₁] [AddCommGroup B₂] [Module O B₂]
    (f : B₁ →ₗ[O] B₂) (hf : Function.Injective f)
    (x : cechInvariants D ρ B₂) (q : QIdx → B₁)
    (hxq : qexp B₂ x.1 = fun idx ↦ f (q idx)) :
    ∃ x₁ : cechInvariants D ρ B₁, cechMap D f x₁.1 = x.1 := by
  let D' := flatCechInvariantsDatum D ρ
  let qexp' := invariantQExp D ρ QIdx qexp
  have hinjO' : Function.Injective (qexp' O) :=
    hinjO.comp (Classical.choose (nonempty_cechInvariants_equiv_cechSections D ρ O)).injective
  have hinjK' : Function.Injective (qexp' (O ⧸ Ideal.span {ϖ})) :=
    hinjK.comp (Classical.choose
      (nonempty_cechInvariants_equiv_cechSections D ρ (O ⧸ Ideal.span {ϖ}))).injective
  let e₁ := Classical.choose (nonempty_cechInvariants_equiv_cechSections D ρ B₁)
  have he₁ := Classical.choose_spec (nonempty_cechInvariants_equiv_cechSections D ρ B₁)
  let e₂ := Classical.choose (nonempty_cechInvariants_equiv_cechSections D ρ B₂)
  have he₂ := Classical.choose_spec (nonempty_cechInvariants_equiv_cechSections D ρ B₂)
  have hxq' : qexp' B₂ (e₂.symm x) = f ∘ q := by
    change qexp B₂ (e₂ (e₂.symm x)).1 = f ∘ q
    rw [e₂.apply_symm_apply]
    exact hxq
  obtain ⟨x₁', hx₁'⟩ := cechSections_qexp_descent_all_of_dvr D' hϖ QIdx qexp'
    (invariantQExp_nat D ρ QIdx qexp hnat) hinjO' hinjK' f hf (e₂.symm x) q hxq'
  refine ⟨e₁ x₁', Subtype.ext <| funext fun i ↦ ?_⟩
  exact (congrArg (LinearMap.rTensor (D.M i) f) (congrFun (he₁ x₁') i)).trans
    ((congrFun (congrArg Subtype.val hx₁') i).trans
      ((congrFun (he₂ (e₂.symm x)) i).symm.trans
        (congrFun (congrArg (fun z : cechInvariants D ρ B₂ ↦ z.1.1) (e₂.apply_symm_apply x)) i)))

end Lib.HilbertModularForms.Geometry.Engine
