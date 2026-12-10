module

public import Lib.Adelic.Hecke.ClassSums
public import Lib.GaloisRep.Pseudocharacter.Pseudorepresentations
public import Lib.HilbertGalois.Quaternion.ClassNumber
public import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP04
import Lib.HilbertGalois.Quaternion.DefiniteStab
import Lib.HilbertGalois.Quaternion.QuatPadicModel
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP01
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Quaternion Matrix Kronecker nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QWC

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section UniformClosure
open scoped Pointwise

omit [IsTotallyReal F] in
lemma quatPadicWeightMatrix_eq_kronecker (ℓ : ℕ) [New.ThePrime ℓ]
    (T : Set (InfinitePlace F)) [DecidablePred (· ∈ T)]
    (w : QuatWeight F)
    (M : InfinitePlace F → GL (Fin 2) (PadicAlgCl ℓ)) :
    quatPadicWeightMatrix ℓ w M =
      (quatPadicWeightMatrixOn ℓ Subtype.val w (fun τ : T ↦ M τ.1) ⊗ₖ
        quatPadicWeightMatrixOn ℓ Subtype.val w (fun τ : { τ : InfinitePlace F // τ ∉ T } ↦ M τ.1)).submatrix
          (quatWeightIdxEquiv T w) (quatWeightIdxEquiv T w) := by
  ext idx idx'
  simp only [quatPadicWeightMatrix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    quatPadicWeightMatrixOn, quatWeightIdxEquiv, Equiv.piEquivPiSubtypeProd_apply]
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ T) (fun τ ↦ ((M τ).det.val) ^ w.detPow τ),
    ← Fintype.prod_subtype_mul_prod_subtype (· ∈ T) (fun τ ↦ symMatrix (w.k τ - 2) (M τ).val (idx τ) (idx' τ))]
  ring

omit [IsTotallyReal F] in
lemma quatPadicWeightMatrix_mulIndicator (ℓ : ℕ) [New.ThePrime ℓ]
    (T : Set (InfinitePlace F)) [DecidablePred (· ∈ T)] (w : QuatWeight F)
    (M : InfinitePlace F → GL (Fin 2) (PadicAlgCl ℓ)) :
    quatPadicWeightMatrix ℓ w M =
      quatPadicWeightMatrix ℓ w (Tᶜ.mulIndicator M) *
        quatPadicWeightMatrix ℓ w (T.mulIndicator M) := by
  rw [← quatPadicWeightMatrix_mul']
  congr 1; ext τ i j
  by_cases hτ : τ ∈ T
  · simp [Set.mulIndicator_of_mem hτ, Set.mulIndicator_of_notMem (Set.notMem_compl_iff.mpr hτ)]
  · simp [Set.mulIndicator_of_notMem hτ, Set.mulIndicator_of_mem (Set.mem_compl hτ)]

noncomputable def offPlaceTwist (D : QuatAlg F) (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (k : ℕ) (T : Set (InfinitePlace F)) (c x : D.QuatAdelic) :
    Matrix (QuatWeightIdx F (QuatWeight.parallel k)) (QuatWeightIdx F (QuatWeight.parallel k)) (PadicAlgCl ℓ) :=
  quatPadicWeightMatrix ℓ (QuatWeight.parallel k)
    (Tᶜ.mulIndicator fun τ ↦ (quatPadicComponent D ℓ τ (c * x))⁻¹)

open scoped Classical in
noncomputable def transporterLinearMap (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ] (k : ℕ) (K' : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K' : Set D.QuatAdelic)) (hcpt : IsCompact (K' : Set D.QuatAdelic))
    (T : Set (InfinitePlace F)) (c : D.QuatAdelic) (y : QuatWeightIdx F (QuatWeight.parallel k)) :
    (K' → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ]
      (D.QuatAdelic × QuatWeightIdx F (QuatWeight.parallel k) → PadicAlgCl ℓ) where
  toFun ψ p :=
    ∑ q ∈ transporterFinset D hdef K' hopen hcpt c p.1,
      let x := c⁻¹ * D.diagEmb q.out * p.1
      offPlaceTwist D ℓ k T c x p.2 y *
        if h : x ∈ K' then ψ ⟨x, h⟩ else 0
  map_add' ψ₁ ψ₂ := funext fun p ↦ by
    change (∑ q ∈ transporterFinset D hdef K' hopen hcpt c p.1,
        offPlaceTwist D ℓ k T c (c⁻¹ * D.diagEmb q.out * p.1) p.2 y *
          if h : c⁻¹ * D.diagEmb q.out * p.1 ∈ K' then ψ₁ ⟨_, h⟩ + ψ₂ ⟨_, h⟩ else 0) =
      (∑ q ∈ transporterFinset D hdef K' hopen hcpt c p.1,
        offPlaceTwist D ℓ k T c (c⁻¹ * D.diagEmb q.out * p.1) p.2 y *
          if h : c⁻¹ * D.diagEmb q.out * p.1 ∈ K' then ψ₁ ⟨_, h⟩ else 0) +
      (∑ q ∈ transporterFinset D hdef K' hopen hcpt c p.1,
        offPlaceTwist D ℓ k T c (c⁻¹ * D.diagEmb q.out * p.1) p.2 y *
          if h : c⁻¹ * D.diagEmb q.out * p.1 ∈ K' then ψ₂ ⟨_, h⟩ else 0)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases h : c⁻¹ * D.diagEmb q.out * p.1 ∈ K'
    · simp only [h, ↓reduceDIte]; ring
    · simp [h]
  map_smul' a ψ := funext fun p ↦ by
    change (∑ q ∈ transporterFinset D hdef K' hopen hcpt c p.1,
        offPlaceTwist D ℓ k T c (c⁻¹ * D.diagEmb q.out * p.1) p.2 y *
          if h : c⁻¹ * D.diagEmb q.out * p.1 ∈ K' then a * ψ ⟨_, h⟩ else 0) =
      a * ∑ q ∈ transporterFinset D hdef K' hopen hcpt c p.1,
        offPlaceTwist D ℓ k T c (c⁻¹ * D.diagEmb q.out * p.1) p.2 y *
          if h : c⁻¹ * D.diagEmb q.out * p.1 ∈ K' then ψ ⟨_, h⟩ else 0
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases h : c⁻¹ * D.diagEmb q.out * p.1 ∈ K'
    · simp only [h, ↓reduceDIte]; ring
    · simp [h]

lemma quatPadicModel_eq_sum_transporterLinearMap (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ] (k : ℕ) (K' K₀ : Subgroup D.QuatAdelic)
    (hK'_open : IsOpen (K' : Set D.QuatAdelic)) (hK'_cpt : IsCompact (K' : Set D.QuatAdelic))
    (hK₀_le : K₀ ≤ K') (T : Set (InfinitePlace F))
    (f : DefiniteQuatFn D (QuatWeight.parallel k)) (hf : f ∈ DefiniteQuatForms D (QuatWeight.parallel k) K₀) :
    haveI : Finite (QuatDoubleCoset D K') := D.finite_quatDoubleCoset_of_definite hdef K' hK'_open
    haveI : Fintype (QuatDoubleCoset D K') := Fintype.ofFinite _
    quatPadicModel D ℓ (QuatWeight.parallel k) (QuatWeight.parallel k) 1 f =
      ∑ c : QuatDoubleCoset D K',
        ((D.stabProjCard K' c.out : PadicAlgCl ℓ))⁻¹ •
          ∑ y : QuatWeightIdx F (QuatWeight.parallel k),
            transporterLinearMap D hdef ℓ k K' hK'_open hK'_cpt T c.out y fun x ↦
              (quatPadicWeightMatrix ℓ (QuatWeight.parallel k)
                (T.mulIndicator fun τ ↦ (quatPadicComponent D ℓ τ (c.out * x.1))⁻¹) *ᵥ
                  fun j ↦ New.ιℓ (f (c.out * x.1) j)) y := by
  classical
  let _ : Finite (QuatDoubleCoset D K') := D.finite_quatDoubleCoset_of_definite hdef K' hK'_open
  let _ : Fintype (QuatDoubleCoset D K') := Fintype.ofFinite _
  let _ := hK₀_le
  ext ⟨g, i⟩
  let Φ (c x : D.QuatAdelic) : QuatWeightIdx F (QuatWeight.parallel k) → PadicAlgCl ℓ :=
    quatPadicWeightMatrix ℓ (QuatWeight.parallel k)
      (T.mulIndicator fun τ ↦ (quatPadicComponent D ℓ τ (c * x))⁻¹) *ᵥ
        fun j ↦ New.ιℓ (f (c * x) j)
  have hterm (c : D.QuatAdelic) (q : transporterFinset D hdef K' hK'_open hK'_cpt c g) :
      (offPlaceTwist D ℓ k T c (c⁻¹ * D.diagEmb q.1.out * g) *ᵥ
        Φ c (c⁻¹ * D.diagEmb q.1.out * g)) i =
        quatPadicModel D ℓ (QuatWeight.parallel k) (QuatWeight.parallel k) 1 f (g, i) := by
    let x_q : D.QuatAdelic := c⁻¹ * D.diagEmb q.1.out * g
    have hmul : offPlaceTwist D ℓ k T c x_q *
        quatPadicWeightMatrix ℓ (QuatWeight.parallel k)
          (T.mulIndicator fun τ ↦ (quatPadicComponent D ℓ τ (c * x_q))⁻¹) =
        quatPadicWeightMatrix ℓ (QuatWeight.parallel k)
          (fun τ ↦ (quatPadicComponent D ℓ τ (c * x_q))⁻¹) :=
      (quatPadicWeightMatrix_mulIndicator ℓ T (QuatWeight.parallel k)
        (fun τ ↦ (quatPadicComponent D ℓ τ (c * x_q))⁻¹)).symm
    change ((offPlaceTwist D ℓ k T c x_q *ᵥ
      (quatPadicWeightMatrix ℓ (QuatWeight.parallel k)
        (T.mulIndicator fun τ ↦ (quatPadicComponent D ℓ τ (c * x_q))⁻¹) *ᵥ
          fun j ↦ New.ιℓ (f (c * x_q) j))) i) = _
    rw [Matrix.mulVec_mulVec, hmul]
    have hcx : c * x_q = D.diagEmb q.1.out * g := by dsimp [x_q]; group
    have hl : quatPadicModel D ℓ (QuatWeight.parallel k) (QuatWeight.parallel k) 1 f (D.diagEmb q.1.out * g, i) =
        quatPadicModel D ℓ (QuatWeight.parallel k) (QuatWeight.parallel k) 1 f (g, i) :=
      quatPadicModel_left_inv D ℓ (QuatWeight.parallel k) (QuatWeight.parallel k) 1
        hf q.1.out g i
    rw [← hl, ← hcx]
    simp [quatPadicModel]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, transporterLinearMap, LinearMap.coe_mk,
    AddHom.coe_mk]
  have hsum_c (c : QuatDoubleCoset D K') :
      (∑ y : QuatWeightIdx F (QuatWeight.parallel k),
        ∑ q ∈ transporterFinset D hdef K' hK'_open hK'_cpt c.out g,
          offPlaceTwist D ℓ k T c.out (c.out⁻¹ * D.diagEmb q.out * g) i y *
            (if h : c.out⁻¹ * D.diagEmb q.out * g ∈ K' then
              Φ c.out (⟨c.out⁻¹ * D.diagEmb q.out * g, h⟩ : K').1 y else 0)) =
        (transporterFinset D hdef K' hK'_open hK'_cpt c.out g).card •
          quatPadicModel D ℓ (QuatWeight.parallel k) (QuatWeight.parallel k) 1 f (g, i) := by
    rw [Finset.sum_comm]
    rw [← Finset.sum_coe_sort (transporterFinset D hdef K' hK'_open hK'_cpt c.out g)]
    have hq_eq : ∀ q : transporterFinset D hdef K' hK'_open hK'_cpt c.out g,
        (∑ y, offPlaceTwist D ℓ k T c.out (c.out⁻¹ * D.diagEmb q.1.out * g) i y *
          (if h : c.out⁻¹ * D.diagEmb q.1.out * g ∈ K' then
            Φ c.out (⟨c.out⁻¹ * D.diagEmb q.1.out * g, h⟩ : K').1 y else 0)) =
          quatPadicModel D ℓ (QuatWeight.parallel k) (QuatWeight.parallel k) 1 f (g, i) := fun q ↦ by
      have hmem : c.out⁻¹ * D.diagEmb q.1.out * g ∈ K' :=
        (mem_transporterFinset_iff D hdef K' hK'_open hK'_cpt c.out g q.1).mp q.2
      have hsum_y : (∑ y, offPlaceTwist D ℓ k T c.out (c.out⁻¹ * D.diagEmb q.1.out * g) i y *
          (if h : c.out⁻¹ * D.diagEmb q.1.out * g ∈ K' then
            Φ c.out (⟨c.out⁻¹ * D.diagEmb q.1.out * g, h⟩ : K').1 y else 0)) =
          (offPlaceTwist D ℓ k T c.out (c.out⁻¹ * D.diagEmb q.1.out * g) *ᵥ
            Φ c.out (c.out⁻¹ * D.diagEmb q.1.out * g)) i := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs
        rfl
      rw [hsum_y, hterm c.out q]
    simp_rw [hq_eq, Finset.sum_const, Finset.card_univ, Fintype.card_coe]
  simp only [Φ] at hsum_c
  simp_rw [hsum_c, card_transporterFinset, nsmul_eq_mul]
  let c₀ : QuatDoubleCoset D K' := Quotient.mk (quatDoubleCosetSetoid D K') g
  symm
  refine (Finset.sum_eq_single c₀ (fun c _ hc ↦ by simp [c₀, hc.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
  simp only [c₀, Quotient.out_eq, ↓reduceIte]
  have hpos : 0 < D.stabProjCard K' c₀.out := by
    have := finite_cosetStab_quot D hdef K' hK'_open hK'_cpt c₀.out
    exact Nat.card_pos
  have hne : (D.stabProjCard K' c₀.out : PadicAlgCl ℓ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

lemma norm_sum_le_of_nonarch' {α ι : Type*} [NormedField α]
    (hna : IsNonarchimedean (norm : α → ℝ)) (s : Finset ι) (f : ι → α) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hna _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

lemma map_mem_uniformClosure_of_bound {X Y K : Type} [NormedField K] {S : Set (X → K)}
    {D : Set (Y → K)} (L : (X → K) →ₗ[K] Y → K) {C : ℝ} (hC : 0 < C)
    (h_bound : ∀ (φ : X → K) (δ : ℝ), 0 < δ → (∀ x : X, ‖φ x‖ ≤ δ) → ∀ y : Y, ‖L φ y‖ ≤ C * δ)
    (hS : ∀ φ ∈ S, L φ ∈ Submodule.span K D) {φ : X → K} (hφ : φ ∈ New.uniformClosure S) :
    L φ ∈ New.uniformClosure D := by
  refine New.mem_uniformClosure.mpr fun ε hε ↦ ?_
  obtain ⟨ψ, hψ, h_near⟩ : ∃ g ∈ Submodule.span K S, ∀ x : X, ‖φ x - g x‖ ≤ ε / C :=
    New.mem_uniformClosure.mp hφ (ε / C) (div_pos hε hC)
  refine ⟨L ψ, (Submodule.map_span_le ..).mpr hS ⟨ψ, hψ, rfl⟩, fun y ↦ ?_⟩
  calc ‖L φ y - L ψ y‖ = ‖L (φ - ψ) y‖ := by simp
    _ ≤ C * (ε / C) := h_bound _ _ (div_pos hε hC) h_near y
    _ = ε := by field

end UniformClosure

end Lib.HilbertGalois.QWC
