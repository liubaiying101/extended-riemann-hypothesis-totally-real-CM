module

public import Lib.HilbertGalois.Carayol.CarayolHeckeTowerAssembly
public import Lib.HilbertGalois.Carayol.CarayolSimilGraphClosure
public import TauCeti.FieldTheory.IntermediateField.ScalarTower
import Lib.HilbertGalois.Carayol.CarayolCongruenceFactorization
import Lib.HilbertGalois.Carayol.CarayolGaloisCoverInj
import Lib.HilbertGalois.Carayol.CarayolSelfDualBase

/-!
# Split-place Hecke commutativity and `CarayolKugaSatoHeckeTower` assembly

* `carayolSingleAtE_comm_of_ne`, `carayolSplitUnitElem_comm_of_ne_below`,
  `carayolSimilCosetElem_comm_of_ne_below`: commutativity of split-place `G'(𝔸_f)` Hecke
  coset representatives at distinct places `w₁.below F ≠ w₂.below F`.
* `carayol_correspondenceOperator_comm_of_cover` & `carayolSimil_correspondenceOperator_comm_of_commute`:
  commutativity of correspondence operators `Op₁, Op₂` on `H^n(Y_Ω, ℚ_ℓ)` via a joint
  `CarayolSimilGraphClosure` Galois cover.
* `carayolSimil_kugaSatoHeckeTower`: constructs `CarayolKugaSatoHeckeTower` on
  `G.toUniversalData.toIntegralCurve.kugaSato ν`, yielding away-from-`ℓ` Eichler–Shimura,
  crystalline `IsGoodAt` + `PolyKillsAt` at `wE ∣ u ∣ ℓ`, and Galois commutativity.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section SplitCommutativity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma mul_comm_four {G : Type*} [Semigroup G] {a b c d : G}
    (hac : a * c = c * a) (had : a * d = d * a) (hbc : b * c = c * b) (hbd : b * d = d * b) :
    (a * b) * (c * d) = (c * d) * (a * b) := by
  calc (a * b) * (c * d) = a * ((b * c) * d) := by simp only [mul_assoc]
    _ = a * ((c * b) * d) := by rw [hbc]
    _ = (a * c) * (b * d) := by simp only [mul_assoc]
    _ = (c * a) * (d * b) := by rw [hac, hbd]
    _ = c * ((a * d) * b) := by simp only [mul_assoc]
    _ = c * ((d * a) * b) := by rw [had]
    _ = (c * d) * (a * b) := by simp only [mul_assoc]

private lemma singleAtE_eval_ne {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {u₁ u₂ : New.FinPlace (cmCompositum F d)} (h : u₁ ≠ u₂)
    (y : (carayolLocalAlg D (cmCompositum F d) u₂)ˣ) :
    carayolEvalAtE D (cmCompositum F d) u₁ (carayolSingleAtE D d u₂ y).val = 1 :=
  QuaternionAlgebra.ext
    (by change (1 + New.singleAdele u₂ (y.val.re - 1)) u₁ = 1; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele u₂ y.val.imI) u₁ = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele u₂ y.val.imJ) u₁ = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele u₂ y.val.imK) u₁ = 0; simp [New.singleAdele_of_ne h])

/-- `carayolSingleAtE` elements at distinct places `u₁ ≠ u₂` of `E_d` commute in `(carayolAdelicAlg D d)ˣ`. -/
theorem carayolSingleAtE_comm_of_ne {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {u₁ u₂ : New.FinPlace (cmCompositum F d)} (hne : u₁ ≠ u₂)
    (y₁ : (carayolLocalAlg D (cmCompositum F d) u₁)ˣ)
    (y₂ : (carayolLocalAlg D (cmCompositum F d) u₂)ˣ) :
    carayolSingleAtE D d u₁ y₁ * carayolSingleAtE D d u₂ y₂ =
      carayolSingleAtE D d u₂ y₂ * carayolSingleAtE D d u₁ y₁ := by
  refine Units.ext (carayolAdelicAlg_ext fun v ↦ ?_)
  simp only [Units.val_mul, map_mul]
  by_cases h1 : v = u₁
  · subst h1; rw [singleAtE_eval_ne hne y₂, mul_one, one_mul]
  · rw [singleAtE_eval_ne h1 y₁, one_mul, mul_one]

/-- Split-place unit elements `carayolSplitUnitElem` at places `w₁, w₂` lying over distinct
places `w₁.below F ≠ w₂.below F` commute in `carayolSimilAdelic D d`. -/
theorem carayolSplitUnitElem_comm_of_ne_below {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)]
    {w₁ : New.FinPlace (cmCompositum F d)} (hstar₁ : star w₁ ≠ w₁)
    {w₂ : New.FinPlace (cmCompositum F d)} (hstar₂ : star w₂ ≠ w₂)
    (hne : w₁.below F ≠ w₂.below F)
    (y₁ : (D.atFinPlace (w₁.below F))ˣ) (y₂ : (D.atFinPlace (w₂.below F))ˣ) :
    carayolSplitUnitElem w₁ hstar₁ y₁ * carayolSplitUnitElem w₂ hstar₂ y₂ =
      carayolSplitUnitElem w₂ hstar₂ y₂ * carayolSplitUnitElem w₁ hstar₁ y₁ := by
  have h12 : w₁ ≠ w₂ := fun h ↦ hne (congrArg (·.below F) h)
  have h1s2 : w₁ ≠ star w₂ := fun h ↦ hne ((congrArg (·.below F) h).trans (star_place_below_eq w₂))
  have hs12 : star w₁ ≠ w₂ := fun h ↦ hne ((star_place_below_eq w₁).symm.trans (congrArg (·.below F) h))
  have hs1s2 : star w₁ ≠ star w₂ := fun h ↦
    hne ((star_place_below_eq w₁).symm.trans ((congrArg (·.below F) h).trans (star_place_below_eq w₂)))
  refine Subtype.ext ?_
  change carayolSplitUnitRaw w₁ y₁ * carayolSplitUnitRaw w₂ y₂ =
    carayolSplitUnitRaw w₂ y₂ * carayolSplitUnitRaw w₁ y₁
  dsimp [carayolSplitUnitRaw]
  exact mul_comm_four (carayolSingleAtE_comm_of_ne h12 _ _) (carayolSingleAtE_comm_of_ne h1s2 _ _)
    (carayolSingleAtE_comm_of_ne hs12 _ _) (carayolSingleAtE_comm_of_ne hs1s2 _ _)

/-- `T_{v₁}` and `T_{v₂}` coset representatives commute in `G'(𝔸_f)` whenever `w₁.below F ≠ w₂.below F`. -/
theorem carayolSimilCosetElem_comm_of_ne_below {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)]
    {w₁ : New.FinPlace (cmCompositum F d)} (hstar₁ : star w₁ ≠ w₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {w₂ : New.FinPlace (cmCompositum F d)} (hstar₂ : star w₂ ≠ w₂)
    (φ₂ : D.atFinPlace (w₂.below F) ≃ₐ[New.LocField (w₂.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₂.below F)))
    (hne : w₁.below F ≠ w₂.below F)
    (L₁ : CarayolDim1Subspace (w₁.below F)) (L₂ : CarayolDim1Subspace (w₂.below F)) :
    carayolSimilCosetElem w₁ hstar₁ φ₁ L₁ * carayolSimilCosetElem w₂ hstar₂ φ₂ L₂ =
      carayolSimilCosetElem w₂ hstar₂ φ₂ L₂ * carayolSimilCosetElem w₁ hstar₁ φ₁ L₁ :=
  carayolSplitUnitElem_comm_of_ne_below hstar₁ hstar₂ hne _ _

end SplitCommutativity

section CorrespondenceCommutativity

private lemma corresp_pull_apply {ℓ : ℕ} [New.ThePrime ℓ] {R : CommRingCat} [Algebra R New.Ω]
    {W A B Y : Over (Spec R)} [IsProper W.hom] [IsProper A.hom] [IsProper B.hom] [IsProper Y.hom]
    {n : ℕ} {ι : Type} [Fintype ι] {πA : A ⟶ Y} {uA : ι → (A ⟶ Y)}
    {πB : B ⟶ Y} {q : W ⟶ A} {f : ι → (W ⟶ B)} (hf : ∀ i, q ≫ uA i = f i ≫ πB)
    {Op : Module.End ℚ_[ℓ] ((New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).obj (.op Y))}
    (hOp : IsCorrespondenceOperator (ℓ := ℓ) R New.Ω n πA uA Op)
    (x : (New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).obj (.op Y)) :
    ((New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).map (q ≫ πA).op).hom (Op x) =
      ∑ i : ι, ((New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).map (f i ≫ πB).op).hom x := by
  let H := New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n
  calc (H.map (q ≫ πA).op).hom (Op x)
    _ = (H.map q.op).hom ((H.map πA.op).hom (Op x)) := by
      rw [op_comp, H.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
    _ = (H.map q.op).hom (∑ i : ι, (H.map (uA i).op).hom x) := by
      have hOp_x : (H.map πA.op).hom (Op x) = ∑ i : ι, (H.map (uA i).op).hom x := by
        simpa [LinearMap.sum_apply] using LinearMap.congr_fun hOp x
      rw [hOp_x]
    _ = ∑ i : ι, (H.map q.op).hom ((H.map (uA i).op).hom x) := map_sum _ _ _
    _ = ∑ i : ι, (H.map (q ≫ uA i).op).hom x := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [op_comp, H.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
    _ = ∑ i : ι, (H.map (f i ≫ πB).op).hom x := by
      refine Finset.sum_congr rfl fun i _ ↦ by rw [hf i]

/-- **Scheme-level correspondence-operator commutativity**: two correspondence operators `(π₁, u₁)`
and `(π₂, u₂)` commute on `H^n(Y_Ω, ℚ_ℓ)` whenever a proper cover `π₀ : W₁₂ ⟶ Y` with injective
`π₀^*` admits lifts `q₁, q₂, f₁, f₂` satisfying the cross-square `f₁ i ≫ u₂ j = f₂ j ≫ u₁ i`. -/
theorem carayol_correspondenceOperator_comm_of_cover {ℓ : ℕ} [New.ThePrime ℓ]
    {R : CommRingCat} [Algebra R New.Ω]
    {W₁ W₂ W₁₂ Y : Over (Spec R)} [IsProper W₁.hom] [IsProper W₂.hom] [IsProper W₁₂.hom] [IsProper Y.hom]
    {n : ℕ} {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (π₁ : W₁ ⟶ Y) (u₁ : ι₁ → (W₁ ⟶ Y))
    (π₂ : W₂ ⟶ Y) (u₂ : ι₂ → (W₂ ⟶ Y)) (π₀ : W₁₂ ⟶ Y)
    (h_inj : Function.Injective ((New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).map π₀.op).hom)
    (q₁ : W₁₂ ⟶ W₁) (q₂ : W₁₂ ⟶ W₂) (f₁ : ι₁ → (W₁₂ ⟶ W₂)) (f₂ : ι₂ → (W₁₂ ⟶ W₁))
    (hq₁ : q₁ ≫ π₁ = π₀) (hq₂ : q₂ ≫ π₂ = π₀)
    (hu₁ : ∀ i, q₁ ≫ u₁ i = f₁ i ≫ π₂) (hu₂ : ∀ j, q₂ ≫ u₂ j = f₂ j ≫ π₁)
    (hcross : ∀ i j, f₁ i ≫ u₂ j = f₂ j ≫ u₁ i)
    {Op₁ Op₂ : Module.End ℚ_[ℓ] ((New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).obj (.op Y))}
    (hOp₁ : IsCorrespondenceOperator (ℓ := ℓ) R New.Ω n π₁ u₁ Op₁)
    (hOp₂ : IsCorrespondenceOperator (ℓ := ℓ) R New.Ω n π₂ u₂ Op₂) :
    Commute Op₁ Op₂ := by
  rw [commute_iff_eq]; ext x; apply h_inj
  let H := New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n
  have hdouble {A B : Over (Spec R)} [IsProper A.hom] [IsProper B.hom]
      {ιA ιB : Type} [Fintype ιA] [Fintype ιB]
      {πA : A ⟶ Y} {uA : ιA → (A ⟶ Y)} {πB : B ⟶ Y} {uB : ιB → (B ⟶ Y)}
      {q : W₁₂ ⟶ A} {f : ιA → (W₁₂ ⟶ B)} (hq : q ≫ πA = π₀) (hf : ∀ i, q ≫ uA i = f i ≫ πB)
      {OpA OpB : Module.End ℚ_[ℓ] (H.obj (.op Y))}
      (hA : IsCorrespondenceOperator (ℓ := ℓ) R New.Ω n πA uA OpA)
      (hB : IsCorrespondenceOperator (ℓ := ℓ) R New.Ω n πB uB OpB) :
      (H.map π₀.op).hom (OpA (OpB x)) = ∑ i : ιA, ∑ j : ιB, (H.map (f i ≫ uB j).op).hom x := by
    rw [← hq, corresp_pull_apply hf hA (OpB x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hB_x : (H.map πB.op).hom (OpB x) = ∑ j : ιB, (H.map (uB j).op).hom x := by
      simpa [LinearMap.sum_apply] using LinearMap.congr_fun hB x
    rw [op_comp, H.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hB_x, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [op_comp, H.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  change (H.map π₀.op).hom (Op₁ (Op₂ x)) = (H.map π₀.op).hom (Op₂ (Op₁ x))
  rw [hdouble hq₁ hu₁ hOp₁ hOp₂, hdouble hq₂ hu₂ hOp₂ hOp₁, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hcross i j]

/-- Joint leg index set lifting two tower covers `C₁, C₂` and their cross-products `f₁, f₂`. -/
inductive CarayolJointLegIdx (I₁ I₂ ι₁ ι₂ K₁q K₂q : Type) : Type
  | base | left (q : K₁q) (i : I₁) | right (q : K₂q) (j : I₂)
  | lr (a : ι₁) (q : K₂q) (j : I₂) | rl (b : ι₂) (q : K₁q) (i : I₁)

instance {I₁ I₂ ι₁ ι₂ K₁q K₂q : Type}
    [Finite I₁] [Finite I₂] [Finite ι₁] [Finite ι₂] [Finite K₁q] [Finite K₂q] :
    Finite (CarayolJointLegIdx I₁ I₂ ι₁ ι₂ K₁q K₂q) :=
  Finite.of_equiv (Unit ⊕ (K₁q × I₁) ⊕ (K₂q × I₂) ⊕ (ι₁ × K₂q × I₂) ⊕ (ι₂ × K₁q × I₁))
    { toFun
        | .inl () => .base | .inr (.inl p) => .left p.1 p.2
        | .inr (.inr (.inl p)) => .right p.1 p.2
        | .inr (.inr (.inr (.inl p))) => .lr p.1 p.2.1 p.2.2
        | .inr (.inr (.inr (.inr p))) => .rl p.1 p.2.1 p.2.2
      invFun
        | .base => .inl () | .left q i => .inr (.inl (q, i))
        | .right q j => .inr (.inr (.inl (q, j)))
        | .lr a q j => .inr (.inr (.inr (.inl (a, q, j))))
        | .rl b q i => .inr (.inr (.inr (.inr (b, q, i))))
      left_inv := by rintro (_ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;> rfl
      right_inv := by rintro (_ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) <;> rfl }

/-- Adelic leg tuple on `CarayolJointLegIdx` realizing `1`, `C₁`, `C₂`, `γ₁ ⋆ C₂`, and `γ₂ ⋆ C₁`. -/
def carayolSimilJointFam {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (K₁ : Subgroup (carayolSimilAdelic D d)) (N₁ : Subgroup K₁) {I₁ ι₁ : Type}
    (γ₁ : I₁ → carayolSimilAdelic D d) (u₁ : ι₁ → I₁)
    (K₂ : Subgroup (carayolSimilAdelic D d)) (N₂ : Subgroup K₂) {I₂ ι₂ : Type}
    (γ₂ : I₂ → carayolSimilAdelic D d) (u₂ : ι₂ → I₂) :
    CarayolJointLegIdx I₁ I₂ ι₁ ι₂ (K₁ ⧸ N₁) (K₂ ⧸ N₂) → carayolSimilAdelic D d
  | .base => 1
  | .left q i => q.out.1 * γ₁ i
  | .right q j => q.out.1 * γ₂ j
  | .lr a q j => γ₁ (u₁ a) * (q.out.1 * γ₂ j)
  | .rl b q i => γ₂ (u₂ b) * (q.out.1 * γ₁ i)

/-- **Graph-closure commutativity theorem**: correspondence operators `Op₁, Op₂` attached to
commuting adelic families `γ₁ (u₁ a)` and `γ₂ (u₂ b)` commute on `H^n(Y_Ω, ℚ_ℓ)` whenever a joint
`CarayolSimilGraphClosure` Galois cover `C₁₂` over `(K₁₂, N₁₂)` exists. -/
theorem carayolSimil_correspondenceOperator_comm_of_commute
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    {ℓ : ℕ} [New.ThePrime ℓ] {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)]
    {E : Type} [Field E] [NumberField E] {R : Subalgebra (𝓞 E) E} [Algebra R ℂ] [Algebra R New.Ω]
    {Y : Over (Spec (CommRingCat.of R))} [IsProper Y.hom] [New.Variety.HasProjEmbedding Y.hom]
    {ν : ℕ} (datumPt : CarayolSimilModuliPoint F D d ν → (New.specOver R ℂ ⟶ Y))
    {K₁ : Subgroup (carayolSimilAdelic D d)} {N₁ : Subgroup K₁} [N₁.Normal] [Finite (K₁ ⧸ N₁)]
    {I₁ ι₁ : Type} [Finite I₁] [Fintype ι₁] {γ₁ : I₁ → carayolSimilAdelic D d}
    {i₁₀ : I₁} (hi₁₀ : γ₁ i₁₀ = 1) (u₁ : ι₁ → I₁)
    (C₁ : CarayolSimilGraphClosure datumPt (carayolSimilTowerPairs K₁ N₁ γ₁))
    (h_deep₁ : ∀ (a : CarayolSimilModuliPoint F D d ν) (i : I₁) {m : K₁}, m ∈ N₁ →
      datumPt (a.act (m.1 * γ₁ i)) = datumPt (a.act (γ₁ i)))
    {K₂ : Subgroup (carayolSimilAdelic D d)} {N₂ : Subgroup K₂} [N₂.Normal] [Finite (K₂ ⧸ N₂)]
    {I₂ ι₂ : Type} [Finite I₂] [Fintype ι₂] {γ₂ : I₂ → carayolSimilAdelic D d}
    {i₂₀ : I₂} (hi₂₀ : γ₂ i₂₀ = 1) (u₂ : ι₂ → I₂)
    (C₂ : CarayolSimilGraphClosure datumPt (carayolSimilTowerPairs K₂ N₂ γ₂))
    (h_deep₂ : ∀ (a : CarayolSimilModuliPoint F D d ν) (j : I₂) {m : K₂}, m ∈ N₂ →
      datumPt (a.act (m.1 * γ₂ j)) = datumPt (a.act (γ₂ j)))
    (hcomm : ∀ a b, γ₁ (u₁ a) * γ₂ (u₂ b) = γ₂ (u₂ b) * γ₁ (u₁ a))
    {K₁₂ : Subgroup (carayolSimilAdelic D d)} {N₁₂ : Subgroup K₁₂} [N₁₂.Normal] [Finite (K₁₂ ⧸ N₁₂)]
    (C₁₂ : CarayolSimilGraphClosure datumPt
      (carayolSimilTowerPairs K₁₂ N₁₂ (carayolSimilJointFam K₁ N₁ γ₁ u₁ K₂ N₂ γ₂ u₂)))
    (h_deep₁₂ : ∀ (a : CarayolSimilModuliPoint F D d ν)
      (idx : CarayolJointLegIdx I₁ I₂ ι₁ ι₂ (K₁ ⧸ N₁) (K₂ ⧸ N₂)) {m : K₁₂}, m ∈ N₁₂ →
      datumPt (a.act (m.1 * carayolSimilJointFam K₁ N₁ γ₁ u₁ K₂ N₂ γ₂ u₂ idx)) =
        datumPt (a.act (carayolSimilJointFam K₁ N₁ γ₁ u₁ K₂ N₂ γ₂ u₂ idx)))
    {Δ : FiniteGrp.{0}} {aΔ : Δ.toGrp →* CategoryTheory.End C₁₂.scheme}
    (hG₁₂ : New.Variety.IsGaloisCovering (C₁₂.proj ((1 : K₁₂), CarayolJointLegIdx.base)) aΔ)
    {n : ℕ}
    {Op₁ Op₂ : Module.End ℚ_[ℓ]
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op Y))}
    (hOp₁ : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω n
      (C₁.proj ((1 : K₁), i₁₀)) (fun a ↦ C₁.proj ((1 : K₁), u₁ a)) Op₁)
    (hOp₂ : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω n
      (C₂.proj ((1 : K₂), i₂₀)) (fun b ↦ C₂.proj ((1 : K₂), u₂ b)) Op₂) :
    Commute Op₁ Op₂ := by
  have : IsProper C₁.scheme.hom := (carayolReducedClosure_isProper_and_projective C₁).1
  have : IsProper C₂.scheme.hom := (carayolReducedClosure_isProper_and_projective C₂).1
  have : IsProper C₁₂.scheme.hom := (carayolReducedClosure_isProper_and_projective C₁₂).1
  let π₀ := C₁₂.proj ((1 : K₁₂), CarayolJointLegIdx.base)
  have h_inj := carayol_galoisCover_ellAdicCohom_injective (ℓ := ℓ) hG₁₂ n
  have h12_pt (x : CarayolSimilModuliPoint F D d ν) idx :
      C₁₂.point x ≫ C₁₂.proj ((1 : K₁₂), idx) =
        datumPt (x.act (carayolSimilJointFam K₁ N₁ γ₁ u₁ K₂ N₂ γ₂ u₂ idx)) := by
    simpa using carayolSimil_point_comp_proj_towerPairs h_deep₁₂ C₁₂ x idx 1
  obtain ⟨q₁, hq₁_proj, -⟩ := C₁.exists_lift id (fun p ↦ C₁₂.proj ((1 : K₁₂), .left p.1 p.2))
    fun x ⟨q, i⟩ ↦ by simpa [carayolSimilTowerPairs, carayolSimilJointFam] using h12_pt x (.left q i)
  obtain ⟨q₂, hq₂_proj, -⟩ := C₂.exists_lift id (fun p ↦ C₁₂.proj ((1 : K₁₂), .right p.1 p.2))
    fun x ⟨q, j⟩ ↦ by simpa [carayolSimilTowerPairs, carayolSimilJointFam] using h12_pt x (.right q j)
  choose f₁ hf₁_proj _ using fun a : ι₁ ↦
    C₂.exists_lift (fun x ↦ x.act (γ₁ (u₁ a))) (fun p ↦ C₁₂.proj ((1 : K₁₂), .lr a p.1 p.2))
      fun x ⟨q, j⟩ ↦ by
        simpa [carayolSimilTowerPairs, carayolSimilJointFam, CarayolSimilModuliPoint.act_mul] using
          h12_pt x (.lr a q j)
  choose f₂ hf₂_proj _ using fun b : ι₂ ↦
    C₁.exists_lift (fun x ↦ x.act (γ₂ (u₂ b))) (fun p ↦ C₁₂.proj ((1 : K₁₂), .rl b p.1 p.2))
      fun x ⟨q, i⟩ ↦ by
        simpa [carayolSimilTowerPairs, carayolSimilJointFam, CarayolSimilModuliPoint.act_mul] using
          h12_pt x (.rl b q i)
  have h_ext {f g : C₁₂.scheme ⟶ Y} (h : ∀ x, C₁₂.point x ≫ f = C₁₂.point x ≫ g) : f = g :=
    C₁₂.isSeparatingFamily.hom_ext h
  have hn₁ : (1 : K₁ ⧸ N₁).out ∈ N₁ := by simp
  have hn₂ : (1 : K₂ ⧸ N₂).out ∈ N₂ := by simp
  refine carayol_correspondenceOperator_comm_of_cover
    (C₁.proj ((1 : K₁), i₁₀)) (fun a ↦ C₁.proj ((1 : K₁), u₁ a))
    (C₂.proj ((1 : K₂), i₂₀)) (fun b ↦ C₂.proj ((1 : K₂), u₂ b))
    π₀ h_inj q₁ q₂ f₁ f₂ ?_ ?_ ?_ ?_ ?_ hOp₁ hOp₂
  · refine h_ext fun x ↦ ?_
    rw [hq₁_proj, h12_pt, h12_pt]; dsimp [carayolSimilJointFam]
    rw [h_deep₁ x i₁₀ hn₁, hi₁₀, CarayolSimilModuliPoint.act_one]
  · refine h_ext fun x ↦ ?_
    rw [hq₂_proj, h12_pt, h12_pt]; dsimp [carayolSimilJointFam]
    rw [h_deep₂ x i₂₀ hn₂, hi₂₀, CarayolSimilModuliPoint.act_one]
  · intro a; refine h_ext fun x ↦ ?_
    rw [hq₁_proj, hf₁_proj, h12_pt, h12_pt]; dsimp [carayolSimilJointFam]
    rw [h_deep₁ x (u₁ a) hn₁, ← CarayolSimilModuliPoint.act_mul, h_deep₂ _ i₂₀ hn₂, hi₂₀,
      CarayolSimilModuliPoint.act_one]
  · intro b; refine h_ext fun x ↦ ?_
    rw [hq₂_proj, hf₂_proj, h12_pt, h12_pt]; dsimp [carayolSimilJointFam]
    rw [h_deep₂ x (u₂ b) hn₂, ← CarayolSimilModuliPoint.act_mul, h_deep₁ _ i₁₀ hn₁, hi₁₀,
      CarayolSimilModuliPoint.act_one]
  · intro a b; refine h_ext fun x ↦ ?_
    rw [hf₁_proj, hf₂_proj, h12_pt, h12_pt]; dsimp [carayolSimilJointFam]
    rw [← CarayolSimilModuliPoint.act_mul (a := x) (h₁ := γ₁ (u₁ a)), h_deep₂ _ (u₂ b) hn₂,
      ← CarayolSimilModuliPoint.act_mul (a := x) (h₁ := γ₂ (u₂ b)), h_deep₁ _ (u₁ a) hn₁,
      CarayolSimilModuliPoint.act_mul, CarayolSimilModuliPoint.act_mul, hcomm a b]

end CorrespondenceCommutativity

section ConcreteHeckeTower

/-- Concrete split-place Galois cover & congruence package for `G'(𝔸_f)` Kuga–Sato `Y`. -/
structure CarayolSimilSplitCoverData {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    (R : Type) [CommRing R] [IsNoetherianRing R]
    [Algebra R New.Ω] (Y : Over (Spec (CommRingCat.of R)))
    (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra E New.Ω]
    [IsScalarTower F E New.Ω] (v : New.FinPlace F) where
  wE : New.FinPlace E
  hwE_below : wE.below F = v
  hwE_q : wE.q = v.q
  [fintypeSub : Fintype (CarayolDim1Subspace wE)]
  W : Over (Spec (CommRingCat.of R))
  [isProperW : IsProper W.hom]
  [isReducedW : AlgebraicGeometry.IsReduced W.left]
  Δ : FiniteGrp.{0}
  deck : Δ.toGrp →* CategoryTheory.End W
  π₁ : W ⟶ Y
  uT : CarayolDim1Subspace wE → (W ⟶ Y)
  uS : Unit → (W ⟶ Y)
  hG : New.Variety.IsGaloisCovering π₁ deck
  hinvT : ∀ g : Δ.toGrp, ∃ σ : CarayolDim1Subspace wE ≃ CarayolDim1Subspace wE,
    ∀ i, (deck g).asHom ≫ uT i = uT (σ i)
  hinvS : ∀ g : Δ.toGrp, ∃ σ : Unit ≃ Unit, ∀ j, (deck g).asHom ≫ uS j = uS (σ j)
  h_cong_away : ∀ (p f : ℕ) [Fact p.Prime] (A : New.ClosurePlace),
    (∀ r : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r ∈ A) →
    A.valuation p < 1 → v.q = p ^ f →
    New.Variety.CongruenceRelation (carayolLegMult (p ^ f))
      (algebraMap (CommRingCat.of R) New.Ω ⁻¹' A.nonunits) p
      (fun idx ↦ carayolLegExp idx * f) (carayolLegMap π₁ uT uS)
  h_cong_at_ell : ∀ (ℓ : ℕ) [New.ThePrime ℓ] (A : New.ClosurePlace), New.IsPlaceOver A wE →
    (∀ r : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r ∈ A) →
    ∀ f : ℕ, wE.q = ℓ ^ f →
    New.Variety.CongruenceRelation (carayolLegMult (ℓ ^ f))
      {r : CommRingCat.of R | A.valuation (algebraMap (CommRingCat.of R) New.Ω r) < 1}
      ℓ (fun idx ↦ carayolLegExp idx * f) (carayolLegMap π₁ uT uS)

attribute [instance] CarayolSimilSplitCoverData.fintypeSub
  CarayolSimilSplitCoverData.isProperW CarayolSimilSplitCoverData.isReducedW

/-- **Concrete Wave `3C-4e` Kuga–Sato Hecke tower**: builds `CarayolKugaSatoHeckeTower` on
`Y = G.toUniversalData.toIntegralCurve.kugaSato ν`, together with Galois commutativity, away-from-`ℓ`
Eichler–Shimura, and crystalline `IsGoodAt` + `PolyKillsAt` at `wE ∣ u ∣ ℓ`. -/
theorem carayolSimil_kugaSatoHeckeTower {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Algebra F New.Ω] {ℓ : ℕ} [New.ThePrime ℓ]
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)} [IsNoetherianRing R]
    (G : CarayolGoodReductionDatum F (cmCompositum F d) R) (ν n : ℕ)
    [New.Variety.IsCharted (G.toUniversalData.toIntegralCurve.kugaSato ν) (CommRingCat.of R)]
    [New.Variety.IsCharted (G.toUniversalData.toIntegralCurve.kugaSato ν) (CommRingCat.of New.Ω)]
    {dY : ℕ} [SmoothOfRelativeDimension dY (G.toUniversalData.toIntegralCurve.kugaSato ν).hom]
    (cover : ∀ v : New.FinPlace F,
      CarayolSimilSplitCoverData (F := F) R (G.toUniversalData.toIntegralCurve.kugaSato ν) (cmCompositum F d) v) :
    ∃ (H : CarayolKugaSatoHeckeTower (F := F) ℓ (cmCompositum F d) R n)
      (hY : H.Y = G.toUniversalData.toIntegralCurve.kugaSato ν),
      (∀ v, IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω n
          ((cover v).π₁ ≫ eqToHom hY.symm) (fun i ↦ (cover v).uT i ≫ eqToHom hY.symm) (H.T_op v) ∧
        IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω n
          ((cover v).π₁ ≫ eqToHom hY.symm) (fun j ↦ (cover v).uS j ≫ eqToHom hY.symm) (H.S_op v)) ∧
      (∀ (u : New.FinPlace F) (_hu_ell : (ℓ : 𝓞 F) ∈ u.asIdeal)
        (A : New.ClosurePlace) (_hA : New.IsPlaceOver A (cover u).wE),
        (∀ r : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r ∈ A) →
        ∀ (N : ℕ) (r : New.GalRep ℓ (cmCompositum F d) (Fin N)) (aT aS : PadicAlgCl ℓ)
          (Fmap : (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op H.Y) →ₗ[ℚ_[ℓ]]
            Fin N → PadicAlgCl ℓ),
          New.Variety.IsEigenQuotient
            (fun _ : Unit ↦ New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
              (New.decompGroup Gal(New.Ω/cmCompositum F d) A) H.Y n)
            (fun _ : Unit ↦ carayolSlotOp (H.T_op u) (H.S_op u)) (carayolSlotVal aT aS)
            (r.comp (New.decompGroup Gal(New.Ω/cmCompositum F d) A).subtype) (fun _ : Unit ↦ Fmap) →
          New.GaloisRep.IsGoodAt r A ∧
          ∀ s : Gal(New.Ω/cmCompositum F d), New.IsFrob A (cover u).wE.q s⁻¹ →
            New.GaloisRep.PolyKillsAt r A s (carayolHeckePoly u.q aT aS)) := by
  have : IsProper (G.toUniversalData.toIntegralCurve.kugaSato ν).hom :=
    G.toUniversalData.toIntegralCurve.kugaSato_isProper ν
  choose T_op S_op hT hS h_away h_ell using fun v : New.FinPlace F ↦
    carayol_kugaSato_eichler_shimura_away_and_at_ell (F := F) (E := cmCompositum F d)
      (ℓ := ℓ) (d := dY) (cover v).π₁ (cover v).uT (cover v).uS (cover v).hG (cover v).hinvT
      (cover v).hinvS n
  have hcomm (v : New.FinPlace F) (g : Gal(New.Ω/cmCompositum F d)) :=
    let h_inj := carayol_galoisCover_ellAdicCohom_injective (ℓ := ℓ) (cover v).hG n
    And.intro
      (isCorrespondenceOperator_comm_galois (CommRingCat.of R) New.Ω Gal(New.Ω/cmCompositum F d) n
        (cover v).π₁ (cover v).uT h_inj (hT v) g)
      (isCorrespondenceOperator_comm_galois (CommRingCat.of R) New.Ω Gal(New.Ω/cmCompositum F d) n
        (cover v).π₁ (cover v).uS h_inj (hS v) g)
  refine ⟨⟨G.toUniversalData.toIntegralCurve.kugaSato ν, T_op, S_op, hcomm,
    fun v p f _ A hR hℓ hp hvq s hs x ↦ by
      simpa [hvq] using h_away v p f A hR hℓ hp ((cover v).h_cong_away p f A hR hp hvq) s hs x⟩,
    rfl, fun v ↦ ⟨by simpa using hT v, by simpa using hS v⟩, fun u hu_ell A hA hR N r aT aS Fmap h_eig ↦
      h_ell u u hu_ell (cover u).wE (cover u).hwE_below (cover u).hwE_q A hA hR
        ((cover u).h_cong_at_ell ℓ A hA hR) N r aT aS Fmap h_eig⟩

end ConcreteHeckeTower

end Lib.HilbertGalois.Carayol
