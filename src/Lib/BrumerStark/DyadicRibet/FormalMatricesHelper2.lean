module

public import Lib.BrumerStark.DyadicRibet.CascadeLemma
public import Lib.BrumerStark.DyadicRibet.FormalMatricesHelper1
import Mathlib.Tactic.Lemma

/-!
# Helper 2 for `FormalMatrices`: Conjugation Equivariance & Lemma 7.6

Proves conjugation equivariance of `hFRho`, `hRelMatForm`, and `hMForm` under the Borel coaction,
deducing that `hIdealJ` and `hIdealJ'` are `B`-subcomodules (`idealJ_isBSubcomodule_poly` and
`idealJ'_isBSubcomodule_poly`).
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.FormalMatricesHelper

section ConjEquiv

variable (sh : MatrixShape) (R₀ : Type) [CommRing R₀]
variable (nu : Fin sh.r → R₀)
variable (coeff : Fin (sh.k + sh.s) → Fin sh.r → R₀)
variable (x : ((v : Fin sh.s) × Fin (sh.m v)) → R₀)
variable (R : Type) [CommRing R] [Algebra R R₀]

def IsConjEquiv (M : Matrix (Fin 2) (Fin 2) (hRPoly sh R₀)) : Prop :=
  M.map (coactHom sh R₀ R) =
    conjEnd sh R₀ R
      (M.map (Algebra.TensorProduct.includeLeftRingHom (R := R) (B := RationalGL2.OB R)))

lemma isConjEquiv_one :
    IsConjEquiv sh R₀ R (1 : Matrix (Fin 2) (Fin 2) (hRPoly sh R₀)) := by
  rw [IsConjEquiv, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_one _ (map_zero _) (map_one _), (conjEnd sh R₀ R).map_one]

lemma isConjEquiv_fRho (i : Fin sh.r) :
    IsConjEquiv sh R₀ R (hFRho sh R₀ i) := by
  ext a b
  change coactHom sh R₀ R (RationalGL2.rPolyMk R₀ sh.B0 (MvPolynomial.X (i, a, b))) = _
  change TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R)
    (M := RationalGL2.rPolyBMod R R₀ sh.r sh.B0)
    (RationalGL2.rPolyMk R₀ sh.B0 (MvPolynomial.X (i, a, b))) = _
  rw [RationalGL2.rPolyBMod_coact_mk]
  simp only [RationalGL2.matrixCoordBorelCoact, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, RationalGL2.matrixCoordCoactAlgHom_X, map_sum, TensorProduct.map_tmul,
    LinearMap.id_apply, AlgHom.toLinearMap_apply]
  rw [Finset.sum_comm]
  simp only [conjEnd, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, conjMat, conjMatInv,
    Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, borelMat, borelMatInv,
    Matrix.of_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeLeftRingHom_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, map_mul]
  rfl

lemma isConjEquiv_smul {c : hRPoly sh R₀}
    (hc : coactHom sh R₀ R c = c ⊗ₜ[R] (1 : RationalGL2.OB R))
    {M : Matrix (Fin 2) (Fin 2) (hRPoly sh R₀)} (hM : IsConjEquiv sh R₀ R M) :
    IsConjEquiv sh R₀ R (c • M) := by
  have hc' : coactHom sh R₀ R c = Algebra.TensorProduct.includeLeftRingHom c := hc
  rw [IsConjEquiv] at hM ⊢
  ext a b
  have hab := congrFun (congrFun hM a) b
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, (coactHom sh R₀ R).map_mul,
    hc'] at hab ⊢
  simp only [conjEnd, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mul_apply,
    Finset.sum_mul, Algebra.TensorProduct.includeLeftRingHom_apply] at hab ⊢
  rw [hab, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  dsimp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Algebra.TensorProduct.includeLeftRingHom_apply,
    Algebra.TensorProduct.includeLeftRingHom_apply]
  have hm : (c * M q p) ⊗ₜ[R] (1 : RationalGL2.OB R) =
      (c ⊗ₜ[R] (1 : RationalGL2.OB R)) * (M q p ⊗ₜ[R] (1 : RationalGL2.OB R)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rw [hm, ← mul_assoc (c ⊗ₜ[R] (1 : RationalGL2.OB R)),
    ← mul_assoc (c ⊗ₜ[R] (1 : RationalGL2.OB R)),
    mul_comm (c ⊗ₜ[R] (1 : RationalGL2.OB R)) (conjMat sh R₀ R a q),
    mul_assoc (conjMat sh R₀ R a q)]

lemma isConjEquiv_adjugate
    {M : Matrix (Fin 2) (Fin 2) (hRPoly sh R₀)} (hM : IsConjEquiv sh R₀ R M) :
    IsConjEquiv sh R₀ R M.adjugate := by
  have hadj : M.adjugate = M.trace • (1 : Matrix (Fin 2) (Fin 2) (hRPoly sh R₀)) - M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.trace]
  have htr : coactHom sh R₀ R M.trace = M.trace ⊗ₜ[R] (1 : RationalGL2.OB R) := by
    have htr1 : coactHom sh R₀ R M.trace = (M.map (coactHom sh R₀ R)).trace := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.map_apply,
        (coactHom sh R₀ R).map_add]
    rw [htr1, hM]
    dsimp [conjEnd]
    rw [Matrix.trace_mul_comm (conjMat sh R₀ R * _) (conjMatInv sh R₀ R), ← Matrix.mul_assoc,
      conjMatInv_mul, Matrix.one_mul]
    simp [Matrix.trace, Algebra.TensorProduct.includeLeftRingHom_apply, ← TensorProduct.sum_tmul]
  have hsm := isConjEquiv_smul sh R₀ R htr (isConjEquiv_one sh R₀ R)
  rw [hadj, IsConjEquiv, matMap_sub, matMap_sub, (conjEnd sh R₀ R).map_sub, hsm, hM]

lemma isConjEquiv_relMatForm (u : Fin (sh.k + sh.s)) :
    IsConjEquiv sh R₀ R (hRelMatForm sh R₀ nu coeff u) := by
  unfold hRelMatForm
  split
  · rw [IsConjEquiv, matMap_sum, matMap_sum,
      ringHom_map_sum (conjEnd sh R₀ R) Finset.univ
        (fun l ↦ (hFCoeff sh R₀ coeff u l • hFRho sh R₀ l).map
          Algebra.TensorProduct.includeLeftRingHom)]
    refine Finset.sum_congr rfl fun l _ ↦
      isConjEquiv_smul sh R₀ R (coactHom_ofR0 sh R₀ R _) (isConjEquiv_fRho sh R₀ R l)
  · next i j _ =>
    have hnu : coactHom sh R₀ R (hFNu sh R₀ nu i) =
        hFNu sh R₀ nu i ⊗ₜ[R] (1 : RationalGL2.OB R) :=
      coactHom_ofR0 sh R₀ R (nu i)
    have h1 : IsConjEquiv sh R₀ R (hFRho sh R₀ i + hFNu sh R₀ nu i • 1) := by
      have hsm := isConjEquiv_smul sh R₀ R hnu (isConjEquiv_one sh R₀ R)
      rw [IsConjEquiv, matMap_add, matMap_add, (conjEnd sh R₀ R).map_add,
        isConjEquiv_fRho sh R₀ R i, hsm]
    have h2 : IsConjEquiv sh R₀ R ((hFRho sh R₀ i + hFNu sh R₀ nu i • 1) * hFRho sh R₀ j) := by
      rw [IsConjEquiv, matMap_mul, matMap_mul, (conjEnd sh R₀ R).map_mul, h1,
        isConjEquiv_fRho sh R₀ R j]
    have h3 : IsConjEquiv sh R₀ R (∑ l : Fin sh.r, hFCoeff sh R₀ coeff u l • hFRho sh R₀ l) := by
      rw [IsConjEquiv, matMap_sum, matMap_sum,
        ringHom_map_sum (conjEnd sh R₀ R) Finset.univ
          (fun l ↦ (hFCoeff sh R₀ coeff u l • hFRho sh R₀ l).map
            Algebra.TensorProduct.includeLeftRingHom)]
      refine Finset.sum_congr rfl fun l _ ↦
        isConjEquiv_smul sh R₀ R (coactHom_ofR0 sh R₀ R _) (isConjEquiv_fRho sh R₀ R l)
    rw [IsConjEquiv, matMap_sub, matMap_sub, (conjEnd sh R₀ R).map_sub, h2, h3]

lemma isConjEquiv_MForm (v : Fin sh.s) (σ τ : Fin (sh.m v)) :
    IsConjEquiv sh R₀ R (hMForm sh R₀ x v σ τ) := by
  have hsub (p : (v : Fin sh.s) × Fin (sh.m v)) :
      IsConjEquiv sh R₀ R (hFRho sh R₀ (sh.colL p) - hFX sh R₀ x p • 1) := by
    have hx : coactHom sh R₀ R (hFX sh R₀ x p) =
        hFX sh R₀ x p ⊗ₜ[R] (1 : RationalGL2.OB R) :=
      coactHom_ofR0 sh R₀ R (x p)
    have hsm := isConjEquiv_smul sh R₀ R hx (isConjEquiv_one sh R₀ R)
    rw [IsConjEquiv, matMap_sub, matMap_sub, (conjEnd sh R₀ R).map_sub,
      isConjEquiv_fRho sh R₀ R _, hsm]
  have hL : IsConjEquiv sh R₀ R (-(hFRho sh R₀ (sh.colL ⟨v, σ⟩) - hFX sh R₀ x ⟨v, σ⟩ • 1)) := by
    rw [IsConjEquiv, matMap_neg, matMap_neg, (conjEnd sh R₀ R).map_neg, hsub ⟨v, σ⟩]
  have hR := isConjEquiv_adjugate sh R₀ R (hsub ⟨v, τ⟩)
  rw [hMForm, IsConjEquiv, matMap_mul, matMap_mul, (conjEnd sh R₀ R).map_mul, hL, hR]

lemma coactHom_zero_one_of_isConjEquiv
    {M : Matrix (Fin 2) (Fin 2) (hRPoly sh R₀)} (hM : IsConjEquiv sh R₀ R M) :
    coactHom sh R₀ R (M 0 1) = M 0 1 ⊗ₜ[R] (RationalGL2.twistChar R 1 : RationalGL2.OB R) := by
  have h01 := congrFun (congrFun hM 0) 1
  simp only [conjEnd, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.map_apply,
    Matrix.mul_apply, conjMat, conjMatInv, Matrix.transpose_apply, borelMat, borelMatInv,
    Matrix.of_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
    Fin.sum_univ_two, Fin.isValue, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one] at h01
  have hb10 : RationalGL2.borelEntry R 1 0 = 0 := RationalGL2.borelEntry_one_zero R
  have hbi10 : (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R 1 0)) = 0 := by
    have := congrFun (congrFun (borelMatInv_eq R) 1) 0
    simpa [borelMatInv, borelMat, Matrix.adjugate_fin_two, hb10] using this
  have h00 : RationalGL2.borelEntry R 0 0 = (RationalGL2.weightChar R 1 0 : RationalGL2.OB R) := by
    simp [RationalGL2.weightChar, RationalGL2.borelDiagGroupLike]
  have hbi11 : (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R 1 1)) =
      (RationalGL2.weightChar R 0 (-1) : RationalGL2.OB R) := by
    have h1 := congrFun (congrFun (borelMatInv_eq R) 1) 1
    simp only [borelMatInv, borelMat, Matrix.of_apply, Matrix.smul_apply, Matrix.adjugate_fin_two,
      smul_eq_mul] at h1
    rw [h1, h00]
    change ((RationalGL2.weightChar R (-1) (-1) * RationalGL2.weightChar R 1 0 :
      GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R) = _
    rw [← RationalGL2.weightChar_add]; simp
  have htw : RationalGL2.borelEntry R 0 0 * (RationalGL2.weightChar R 0 (-1) : RationalGL2.OB R) =
      (RationalGL2.twistChar R 1 : RationalGL2.OB R) := by
    rw [h00]
    change ((RationalGL2.weightChar R 1 0 * RationalGL2.weightChar R 0 (-1) :
      GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R) = _
    rw [← RationalGL2.weightChar_add]; simp [RationalGL2.twistChar]
  rw [h01, hb10, hbi10, hbi11]
  simp only [mul_zero, TensorProduct.tmul_zero, add_zero, zero_add,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, htw]

lemma isBSubcomodule_of_span (S : Set (hRPoly sh R₀))
    (hS : ∀ s ∈ S, coactHom sh R₀ R s ∈ LinearMap.range
      (((Ideal.span S).restrictScalars R).subtype.rTensor (RationalGL2.OB R))) :
    IsBSubcomodule R (M := RationalGL2.rPolyBMod R R₀ sh.r sh.B0)
      ((Ideal.span S).restrictScalars R) := by
  intro f hf
  let f' : hRPoly sh R₀ := f
  change coactHom sh R₀ R f' ∈ _
  have hf' : f' ∈ Ideal.span S := hf
  refine Submodule.span_induction (fun y hy ↦ hS y hy)
    (by rw [(coactHom sh R₀ R).map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [(coactHom sh R₀ R).map_add]; exact Submodule.add_mem _ ha hb)
    (fun g y _ hy ↦ ?_) hf'
  obtain ⟨t, ht⟩ := hy
  change coactHom sh R₀ R (g * y) ∈ _
  rw [(coactHom sh R₀ R).map_mul, ← ht]
  let z : hRPoly sh R₀ ⊗[R] RationalGL2.OB R := coactHom sh R₀ R g
  let I : Submodule R (RationalGL2.rPolyBMod R R₀ sh.r sh.B0) :=
    (Ideal.span S).restrictScalars R
  let fMap : ↥I →ₗ[R] hRPoly sh R₀ :=
    { toFun := fun w ↦ (w.1 : hRPoly sh R₀)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let Rng : Submodule R (hRPoly sh R₀ ⊗[R] RationalGL2.OB R) :=
    LinearMap.range (I.subtype.rTensor (RationalGL2.OB R))
  have ht' : TensorProduct.map fMap LinearMap.id t = coactHom sh R₀ R y := ht
  clear ht
  change z * (TensorProduct.map fMap LinearMap.id t) ∈ Rng
  induction z using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [add_mul]
    exact Rng.add_mem ha hb
  | tmul g₁ b₁ =>
    clear ht'
    induction t using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [(TensorProduct.map fMap LinearMap.id).map_add, mul_add]
      exact Rng.add_mem ha hb
    | tmul x₁ b₂ =>
      let g₁' : hRPoly sh R₀ := g₁
      let x₁' : hRPoly sh R₀ := x₁.1
      have hx₁ : g₁' * x₁' ∈ Ideal.span S := Ideal.mul_mem_left _ g₁' x₁.2
      let x₀ : ↥I := ⟨g₁' * x₁', hx₁⟩
      refine ⟨x₀ ⊗ₜ[R] (b₁ * b₂), ?_⟩
      change (I.subtype.rTensor (RationalGL2.OB R)) (x₀ ⊗ₜ[R] (b₁ * b₂)) =
        (g₁ ⊗ₜ[R] b₁) * (TensorProduct.map fMap LinearMap.id (x₁ ⊗ₜ[R] b₂))
      rw [LinearMap.rTensor_tmul, Submodule.coe_subtype, TensorProduct.map_tmul,
        LinearMap.id_apply, Algebra.TensorProduct.tmul_mul_tmul]
      rfl

lemma coact_mem_range_of_isConjEquiv
    {M : Matrix (Fin 2) (Fin 2) (hRPoly sh R₀)} (hM : IsConjEquiv sh R₀ R M)
    {I : Ideal (hRPoly sh R₀)} (hmem : ∀ p q, M p q ∈ I) (a b : Fin 2) :
    coactHom sh R₀ R (M a b) ∈
      LinearMap.range ((I.restrictScalars R).subtype.rTensor (RationalGL2.OB R)) := by
  have hab := congrFun (congrFun hM a) b
  simp only [conjEnd, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.map_apply,
    Matrix.mul_apply, conjMat, conjMatInv, Matrix.transpose_apply, borelMat, borelMatInv,
    Matrix.of_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
    Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at hab
  rw [hab]
  refine Submodule.sum_mem _ fun q _ ↦ Submodule.sum_mem _ fun p _ ↦ ?_
  exact ⟨⟨M p q, hmem p q⟩ ⊗ₜ[R] _, rfl⟩

theorem idealJ_isBSubcomodule_poly :
    IsBSubcomodule R (M := RationalGL2.rPolyBMod R R₀ sh.r sh.B0)
      ((hIdealJ sh R₀ nu coeff x).restrictScalars R) := by
  have hEq : hIdealJ sh R₀ nu coeff x = Ideal.span
      ({ p | ∃ (u : Fin (sh.k + sh.s)) (a b : Fin 2), p = hRelMatForm sh R₀ nu coeff u a b } ∪
        ⋃ v : Fin sh.s,
          { p | ∃ (σ τ : Fin (sh.m v)) (_ : σ ≠ τ) (a b : Fin 2),
              p = hMForm sh R₀ x v σ τ a b }) := by
    rw [hIdealJ, hIdealJ0, Ideal.span_union, Ideal.span_iUnion]
    rfl
  rw [hEq]
  refine isBSubcomodule_of_span sh R₀ R _ ?_
  rintro _ (⟨u, a, b, rfl⟩ | h)
  · exact coact_mem_range_of_isConjEquiv sh R₀ R (isConjEquiv_relMatForm sh R₀ nu coeff R u)
      (fun p q ↦ Ideal.subset_span (Or.inl ⟨u, p, q, rfl⟩)) a b
  · rcases Set.mem_iUnion.mp h with ⟨v, hv⟩
    rcases hv with ⟨σ, τ, hne, a, b, rfl⟩
    exact coact_mem_range_of_isConjEquiv sh R₀ R (isConjEquiv_MForm sh R₀ x R v σ τ)
      (fun p q ↦ Ideal.subset_span (Or.inr (Set.mem_iUnion.mpr ⟨v,
        show hMForm sh R₀ x v σ τ p q ∈
            { p | ∃ (σ τ : Fin (sh.m v)) (_ : σ ≠ τ) (a b : Fin 2),
                p = hMForm sh R₀ x v σ τ a b } from
          ⟨σ, τ, hne, p, q, rfl⟩⟩))) a b

theorem idealJ'_isBSubcomodule_poly :
    IsBSubcomodule R (M := RationalGL2.rPolyBMod R R₀ sh.r sh.B0)
      ((hIdealJ' sh R₀ nu coeff x).restrictScalars R) := by
  have hEq : hIdealJ' sh R₀ nu coeff x = Ideal.span
      (Set.range (hLForm sh R₀ nu coeff) ∪
        ⋃ v : Fin sh.s,
          { p | ∃ (σ τ : Fin (sh.m v)) (_ : σ ≠ τ), p = hBForm sh R₀ x v σ τ }) := by
    rw [hIdealJ', hIdealJ'0, Ideal.span_union, Ideal.span_iUnion]
    rfl
  rw [hEq]
  refine isBSubcomodule_of_span sh R₀ R _ ?_
  rintro _ (⟨u, rfl⟩ | h)
  · rw [hLForm, coactHom_zero_one_of_isConjEquiv sh R₀ R
        (isConjEquiv_relMatForm sh R₀ nu coeff R u)]
    exact ⟨⟨hRelMatForm sh R₀ nu coeff u 0 1, Ideal.subset_span (Or.inl ⟨u, rfl⟩)⟩ ⊗ₜ[R] _, rfl⟩
  · rcases Set.mem_iUnion.mp h with ⟨v, hv⟩
    rcases hv with ⟨σ, τ, hne, rfl⟩
    rw [← hMForm_apply_zero_one sh R₀ x v σ τ,
      coactHom_zero_one_of_isConjEquiv sh R₀ R (isConjEquiv_MForm sh R₀ x R v σ τ),
      hMForm_apply_zero_one]
    exact ⟨⟨hBForm sh R₀ x v σ τ,
      Ideal.subset_span (Or.inr (Set.mem_iUnion.mpr ⟨v, ⟨σ, τ, hne, rfl⟩⟩))⟩ ⊗ₜ[R] _, rfl⟩

end ConjEquiv

end Lib.BrumerStark.DyadicRibet.FormalMatricesHelper
