module

public import Lib.HilbertGalois.Carayol.CarayolSimilGraphClosure

/-!
# Leg cores and degree-2 Hecke Galois covers

Proves:
1. `carayolLegCore`: the normal core `{m ∈ K₀ | ∀ q ∈ K₀, ∀ j, (q γ_j)⁻¹ m (q γ_j) ∈ K₀}` of a leg
   family `γ`, the kernel of the deck action on a `CarayolSimilGraphClosure` tower.
2. `carayolSimil_free_of_neat`: freeness of the `K₀ ⧸ carayolLegCore` deck action from leg-wise
   neatness of `datumPt`.
3. `carayolSimilLegCover_isGaloisCovering_and_invariant`: the degree-2 split-place Hecke Galois
   cover `(W_v, π₁, uT, uS)` for an arbitrary leg family `(1, γT, γS)` with `γS` central.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section LegCore

variable {G : Type*} [Group G]

/-- Normal core of `K₀` along a leg family `γ`: all `m ∈ K₀` with `(q γ_j)⁻¹ m (q γ_j) ∈ K₀`
for every `q ∈ K₀` and every leg `j`. -/
def carayolLegCore (K₀ : Subgroup G) {J : Type*} (γ : J → G) : Subgroup K₀ where
  carrier := {m | ∀ (q : K₀) (j : J), (q.1 * γ j)⁻¹ * m.1 * (q.1 * γ j) ∈ K₀}
  one_mem' := fun q j ↦ by
    rw [show (q.1 * γ j)⁻¹ * (1 : K₀).1 * (q.1 * γ j) = 1 by simp]; exact K₀.one_mem
  mul_mem' := fun {m₁ m₂} h₁ h₂ q j ↦ by
    have e : (q.1 * γ j)⁻¹ * (m₁ * m₂).1 * (q.1 * γ j) =
        ((q.1 * γ j)⁻¹ * m₁.1 * (q.1 * γ j)) * ((q.1 * γ j)⁻¹ * m₂.1 * (q.1 * γ j)) := by
      rw [Subgroup.coe_mul]; group
    rw [e]; exact K₀.mul_mem (h₁ q j) (h₂ q j)
  inv_mem' := fun {m} h q j ↦ by
    have e : (q.1 * γ j)⁻¹ * (m⁻¹).1 * (q.1 * γ j) = ((q.1 * γ j)⁻¹ * m.1 * (q.1 * γ j))⁻¹ := by
      rw [Subgroup.coe_inv]; group
    rw [e]; exact K₀.inv_mem (h q j)

lemma mem_carayolLegCore {K₀ : Subgroup G} {J : Type*} {γ : J → G} {m : K₀} :
    m ∈ carayolLegCore K₀ γ ↔ ∀ (q : K₀) (j : J), (q.1 * γ j)⁻¹ * m.1 * (q.1 * γ j) ∈ K₀ :=
  Iff.rfl

instance carayolLegCore_normal (K₀ : Subgroup G) {J : Type*} (γ : J → G) :
    (carayolLegCore K₀ γ).Normal :=
  ⟨fun n hn g q j ↦ by
    have e : (q.1 * γ j)⁻¹ * (g * n * g⁻¹).1 * (q.1 * γ j) =
        ((g⁻¹ * q).1 * γ j)⁻¹ * n.1 * ((g⁻¹ * q).1 * γ j) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
    rw [e]; exact hn (g⁻¹ * q) j⟩

/-- Any finite-index `N' ≤ carayolLegCore K₀ γ` makes `K₀ ⧸ carayolLegCore K₀ γ` finite. -/
lemma finite_quot_carayolLegCore {K₀ : Subgroup G} {J : Type*} {γ : J → G} {N' : Subgroup K₀}
    [Finite (K₀ ⧸ N')] (hle : N' ≤ carayolLegCore K₀ γ) : Finite (K₀ ⧸ carayolLegCore K₀ γ) := by
  have : N'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := Subgroup.finiteIndex_of_le hle
  infer_instance

/-- Leg tuple `(1, γT, γS)` on `CarayolLegIdx ιT Unit`. -/
def carayolGenLegToElem {ιT : Type} (γT : ιT → G) (γS : G) : CarayolLegIdx ιT Unit → G
  | .inl () => 1
  | .inr (.inl L) => γT L
  | .inr (.inr ()) => γS

end LegCore

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
  {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]

/-- `h_deep` for `N = carayolLegCore K₀ γ₀` from `K₀`-invariance of `datumPt`. -/
theorem carayolSimil_deep_of_legCore {R : Type} [CommRing R] [Algebra R ℂ]
    {Y : Over (Spec (CommRingCat.of R))} {ν : ℕ}
    {datumPt : CarayolSimilModuliPoint F D d ν → (New.specOver R ℂ ⟶ Y)}
    {K₀ : Subgroup (carayolSimilAdelic D d)} {I₀ : Type} {γ₀ : I₀ → carayolSimilAdelic D d}
    (h_stab : ∀ (a : CarayolSimilModuliPoint F D d ν) {κ : K₀}, datumPt (a.act κ.1) = datumPt a)
    (a : CarayolSimilModuliPoint F D d ν) (i : I₀) {n : K₀} (hn : n ∈ carayolLegCore K₀ γ₀) :
    datumPt (a.act (n.1 * γ₀ i)) = datumPt (a.act (γ₀ i)) := by
  have hk := hn 1 i
  rw [Subgroup.coe_one, one_mul] at hk
  rw [show n.1 * γ₀ i = γ₀ i * ((γ₀ i)⁻¹ * n.1 * γ₀ i) by group, ← CarayolSimilModuliPoint.act_mul]
  exact h_stab _ (κ := ⟨_, hk⟩)

/-- **Freeness from leg-wise neatness**: if translating by `m ∈ K₀` before a leg `γ₀ i` fixing
`datumPt` forces `(γ₀ i)⁻¹ m γ₀ i ∈ K₀`, then `K₀ ⧸ carayolLegCore K₀ γ₀` acts freely. -/
theorem carayolSimil_free_of_neat {E : Type} [Field E] {R : Subalgebra (𝓞 E) E} [Algebra R ℂ]
    {Y : Over (Spec (CommRingCat.of R))} {ν : ℕ}
    {datumPt : CarayolSimilModuliPoint F D d ν → (New.specOver R ℂ ⟶ Y)}
    {K₀ : Subgroup (carayolSimilAdelic D d)} {I₀ : Type} [Finite I₀] {γ₀ : I₀ → carayolSimilAdelic D d}
    [Finite (K₀ ⧸ carayolLegCore K₀ γ₀)]
    (h_stab : ∀ (a : CarayolSimilModuliPoint F D d ν) {κ : K₀}, datumPt (a.act κ.1) = datumPt a)
    (h_neat : ∀ (y : CarayolSimilModuliPoint F D d ν) (i : I₀) (m : K₀),
      datumPt (y.act (m.1 * γ₀ i)) = datumPt (y.act (γ₀ i)) → (γ₀ i)⁻¹ * m.1 * γ₀ i ∈ K₀)
    (C : CarayolSimilGraphClosure datumPt (carayolSimilTowerPairs K₀ (carayolLegCore K₀ γ₀) γ₀))
    (a : CarayolSimilModuliPoint F D d ν) (κ κ' : K₀)
    (h : C.point (a.act κ⁻¹.1) = C.point (a.act κ'⁻¹.1)) :
    (κ : K₀ ⧸ carayolLegCore K₀ γ₀) = κ' := by
  have h_deep := carayolSimil_deep_of_legCore (γ₀ := γ₀) h_stab
  rw [QuotientGroup.eq]
  intro q j
  have hpq := congrArg (· ≫ C.proj (((κ' * q : K₀) : K₀ ⧸ carayolLegCore K₀ γ₀), j)) h
  simp only [carayolSimil_point_comp_proj_towerPairs h_deep] at hpq
  let m : K₀ := q⁻¹ * κ⁻¹ * κ' * q
  have e₁ : (a.act κ⁻¹.1).act ((κ' * q).1 * γ₀ j) = (a.act q.1).act (m.1 * γ₀ j) := by
    simp only [CarayolSimilModuliPoint.act_mul, m, Subgroup.coe_mul, Subgroup.coe_inv]; group
  have e₂ : (a.act κ'⁻¹.1).act ((κ' * q).1 * γ₀ j) = (a.act q.1).act (γ₀ j) := by
    simp only [CarayolSimilModuliPoint.act_mul, Subgroup.coe_mul, Subgroup.coe_inv]; group
  have hm := h_neat (a.act q.1) j m (by rw [← e₁, ← e₂]; exact hpq)
  rw [show (q.1 * γ₀ j)⁻¹ * (κ⁻¹ * κ').1 * (q.1 * γ₀ j) = (γ₀ j)⁻¹ * m.1 * γ₀ j by
    simp only [m, Subgroup.coe_mul, Subgroup.coe_inv]; group]
  exact hm

/-- **General-leg degree-2 split-place Hecke Galois cover `(W_v, π₁, uT, uS)`** for the legs
`(1, γT, γS)` (`γS` central) with `Δ = K₀ ⧸ N`-invariance of `(uT, uS)`. -/
theorem carayolSimilLegCover_isGaloisCovering_and_invariant
    {E : Type} [Field E] [NumberField E] {R : Subalgebra (𝓞 E) E} [Algebra R ℂ]
    {Y : Over (Spec (CommRingCat.of R))} [IsProper Y.hom] [New.Variety.HasProjEmbedding Y.hom]
    {ν : ℕ} (datumPt : CarayolSimilModuliPoint F D d ν → (New.specOver R ℂ ⟶ Y))
    (K₀ : Subgroup (carayolSimilAdelic D d)) (N : Subgroup K₀) [N.Normal] [Finite (K₀ ⧸ N)]
    {ιT : Type} [Finite ιT] (γT : ιT → carayolSimilAdelic D d) (γS : carayolSimilAdelic D d)
    (hS_comm : ∀ g : carayolSimilAdelic D d, g * γS = γS * g)
    (h_dense : New.IsDenseFamily fun a : CarayolSimilModuliPoint F D d ν ↦ (datumPt a).left)
    (h_stab : ∀ (a : CarayolSimilModuliPoint F D d ν) {κ : K₀}, datumPt (a.act κ.1) = datumPt a)
    (h_deep : ∀ (a : CarayolSimilModuliPoint F D d ν) (i : CarayolLegIdx ιT Unit) {n : K₀}, n ∈ N →
      datumPt (a.act (n.1 * carayolGenLegToElem γT γS i)) =
        datumPt (a.act (carayolGenLegToElem γT γS i)))
    (h_surj : ∀ C : CarayolSimilGraphClosure datumPt
      (carayolSimilTowerPairs K₀ N (carayolGenLegToElem γT γS)), Function.Surjective C.point)
    (h_fibre : ∀ C : CarayolSimilGraphClosure datumPt
      (carayolSimilTowerPairs K₀ N (carayolGenLegToElem γT γS)),
      ∀ a b : CarayolSimilModuliPoint F D d ν,
        datumPt a = datumPt b → ∃ κ : K₀, C.point (a.act κ⁻¹.1) = C.point b)
    (h_free : ∀ C : CarayolSimilGraphClosure datumPt
      (carayolSimilTowerPairs K₀ N (carayolGenLegToElem γT γS)),
      ∀ (a : CarayolSimilModuliPoint F D d ν) (κ κ' : K₀),
        C.point (a.act κ⁻¹.1) = C.point (a.act κ'⁻¹.1) → (κ : K₀ ⧸ N) = κ')
    (h_coset_perm : ∀ κ : K₀, ∃ σ : ιT ≃ ιT, ∀ L, (γT (σ L))⁻¹ * κ⁻¹.1 * γT L ∈ K₀) :
    ∃ (W : Over (Spec (CommRingCat.of R))) (_ : IsProper W.hom)
      (_ : AlgebraicGeometry.IsReduced W.left) (_ : New.Variety.HasProjEmbedding W.hom)
      (pt : CarayolSimilModuliPoint F D d ν → (New.specOver R ℂ ⟶ W))
      (π₁ : W ⟶ Y) (uT : ιT → (W ⟶ Y)) (uS : Unit → (W ⟶ Y))
      (deck : (FiniteGrp.of (K₀ ⧸ N)).toGrp →* CategoryTheory.End W),
      New.IsSeparatingFamily (fun a ↦ (pt a).left) ∧
      (∀ a, pt a ≫ π₁ = datumPt a) ∧
      (∀ a L, pt a ≫ uT L = datumPt (a.act (γT L))) ∧
      (∀ a, pt a ≫ uS () = datumPt (a.act γS)) ∧
      New.Variety.IsGaloisCovering π₁ deck ∧
      (∀ g, ∃ σ : ιT ≃ ιT, ∀ L, (deck g).asHom ≫ uT L = uT (σ L)) ∧
      (∀ g, ∃ σ : Unit ≃ Unit, ∀ u, (deck g).asHom ≫ uS u = uS (σ u)) := by
  let γ₀ := carayolGenLegToElem γT γS
  let C : CarayolSimilGraphClosure datumPt (carayolSimilTowerPairs K₀ N γ₀) := Nonempty.some inferInstance
  obtain ⟨h_prop, h_emb⟩ := carayolReducedClosure_isProper_and_projective C
  let π₁ := C.proj (⟦1⟧, .inl ())
  let uT : ιT → (C.scheme ⟶ Y) := fun L ↦ C.proj (⟦1⟧, .inr (.inl L))
  let uS : Unit → (C.scheme ⟶ Y) := fun _ ↦ C.proj (⟦1⟧, .inr (.inr ()))
  let deck := carayolSimilDeckHom h_deep C
  have hG : New.Variety.IsGaloisCovering π₁ deck :=
    carayolSimilGraphClosure_isGaloisCovering h_deep h_stab C h_dense (h_surj C) (h_fibre C) (h_free C) rfl
  have hπ₁ (a) : C.point a ≫ π₁ = datumPt a := by
    rw [carayolSimil_point_comp_proj_towerPairs h_deep]; simp [carayolGenLegToElem]
  have huT (a) (L) : C.point a ≫ uT L = datumPt (a.act (γT L)) := by
    rw [carayolSimil_point_comp_proj_towerPairs h_deep]; simp [carayolGenLegToElem]
  have huS (a) : C.point a ≫ uS () = datumPt (a.act γS) := by
    rw [carayolSimil_point_comp_proj_towerPairs h_deep]; simp [carayolGenLegToElem]
  have h_deck (κ : K₀) (a) : C.point a ≫ (deck ⟦κ⟧).asHom = C.point (a.act κ⁻¹.1) :=
    (carayolSimil_exists_deck_towerPairs h_deep C κ).choose_spec.2 a
  refine ⟨C.scheme, h_prop, inferInstance, h_emb, C.point, π₁, uT, uS, deck,
    C.isSeparatingFamily, hπ₁, huT, huS, hG, ?_, ?_⟩
  · refine Quotient.ind fun κ ↦ ?_
    obtain ⟨σ, hσ⟩ := h_coset_perm κ
    refine ⟨σ, fun L ↦ C.isSeparatingFamily.hom_ext fun a ↦ ?_⟩
    rw [← Category.assoc, h_deck κ a, huT, huT]
    let k' : K₀ := ⟨_, hσ L⟩
    have hmul : (a.act κ⁻¹.1).act (γT L) = (a.act (γT (σ L))).act k'.1 := by
      simp [k', CarayolSimilModuliPoint.act, mul_assoc]
    rw [hmul]
    exact h_stab _ (κ := k')
  · refine Quotient.ind fun κ ↦ ⟨Equiv.refl Unit, fun ⟨⟩ ↦ C.isSeparatingFamily.hom_ext fun a ↦ ?_⟩
    rw [← Category.assoc, h_deck κ a, huS, huS, CarayolSimilModuliPoint.act_mul,
      hS_comm κ⁻¹.1, ← CarayolSimilModuliPoint.act_mul]
    exact h_stab _ (κ := κ⁻¹)

end Lib.HilbertGalois.Carayol
