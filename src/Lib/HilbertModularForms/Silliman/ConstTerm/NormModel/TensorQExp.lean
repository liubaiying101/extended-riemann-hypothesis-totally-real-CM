module

public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitQExpDescent
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Linear-Algebraic Tensor `q`-Expansion Injectivity (`TensorQExp`)

For any field extension `K₀ →+* K₁`, field `L` over `K₀`, and `K₀`-compatible
`qL : L →+* Frac(FormalQSeries F M K₀)`, constructs the injective ring hom
`tensorQExpHom : L ⊗[K₀] K₁ →+* Frac(FormalQSeries F M K₁)` without any embedding `K₁ ↪ ℂ`.
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section TensorQExpLinearAlgebra

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma coeff_finset_sum' {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → FormalQSeries F M R) (ν : PosSupport M) :
    (∑ i ∈ s, f i).coeff ν = ∑ i ∈ s, (f i).coeff ν := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).coeff ν + ·) ih

private lemma constHom_mul_coeff' {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R]
    (c : R) (s : FormalQSeries F M R) (ν : PosSupport M) :
    (FormalQSeries.constHom c * s).coeff ν = c * s.coeff ν := by
  classical
  change ∑ p ∈ posPairs M ν,
      (if p.1 = PosSupport.zero M then c else 0) * s.coeff p.2 = c * s.coeff ν
  rw [Finset.sum_eq_single (PosSupport.zero M, ν)]
  · simp
  · intro p hp hne
    have h1 : p.1 ≠ PosSupport.zero M := by
      intro h0; apply hne; apply Prod.ext h0
      have hsum := FormalQSeries.mem_posPairs.mp hp
      have h0' : p.1.1 = 0 := congrArg Subtype.val h0
      exact Subtype.ext (by simpa [h0'] using hsum)
    simp [h1]
  · intro hnot
    exact absurd (FormalQSeries.mem_posPairs.mpr (zero_add ν.1)) hnot

/-- **Linear-algebra tensor `q`-expansion map:** for any field extension `K₀ →+* K₁`, field `L`
over `K₀`, and `K₀`-compatible `qL : L →+* Frac(FormalQSeries F M K₀)`, defines the canonical
ring hom `L ⊗_{K₀} K₁ →+* Frac(FormalQSeries F M K₁)`. -/
def tensorQExpHom (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {K₀ K₁ L : Type*}
    [Field K₀] [Field K₁] [Field L] [Algebra K₀ K₁] [Algebra K₀ L]
    (qL : L →+* letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries;
      FractionRing (FormalQSeries F M K₀))
    (hqL : ∀ c : K₀, letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries;
      qL (algebraMap K₀ L c) =
        algebraMap (FormalQSeries F M K₀) _ (FormalQSeries.constHom c)) :
    letI : IsDomain (FormalQSeries F M K₁) := isDomain_formalQSeries
    (L ⊗[K₀] K₁) →+* FractionRing (FormalQSeries F M K₁) :=
  letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F M K₁) := isDomain_formalQSeries
  let cF : K₁ →+* FractionRing (FormalQSeries F M K₁) :=
    (algebraMap (FormalQSeries F M K₁) _).comp FormalQSeries.constHom
  letI : Algebra K₀ (FractionRing (FormalQSeries F M K₁)) :=
    (cF.comp (algebraMap K₀ K₁)).toAlgebra
  let fL : L →ₐ[K₀] FractionRing (FormalQSeries F M K₁) :=
    { (mapFracFormalQSeries M (algebraMap K₀ K₁).injective).comp qL with
      commutes' := fun c ↦ by
        change mapFracFormalQSeries M (algebraMap K₀ K₁).injective (qL (algebraMap K₀ L c)) =
          cF (algebraMap K₀ K₁ c)
        rw [hqL c, mapFracFormalQSeries_constHom]; rfl }
  let fK : K₁ →ₐ[K₀] FractionRing (FormalQSeries F M K₁) :=
    { cF with commutes' := fun _ ↦ rfl }
  (Algebra.TensorProduct.lift fL fK fun _ _ ↦ Commute.all _ _).toRingHom

theorem tensorQExpHom_tmul (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {K₀ K₁ L : Type*}
    [Field K₀] [Field K₁] [Field L] [Algebra K₀ K₁] [Algebra K₀ L]
    (qL : L →+* letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries;
      FractionRing (FormalQSeries F M K₀))
    (hqL : ∀ c : K₀, letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries;
      qL (algebraMap K₀ L c) =
        algebraMap (FormalQSeries F M K₀) _ (FormalQSeries.constHom c))
    (l : L) (k : K₁) :
    letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M K₁) := isDomain_formalQSeries
    tensorQExpHom M qL hqL (l ⊗ₜ[K₀] k) =
      mapFracFormalQSeries M (algebraMap K₀ K₁).injective (qL l) *
        algebraMap (FormalQSeries F M K₁) _ (FormalQSeries.constHom k) := by
  let : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F M K₁) := isDomain_formalQSeries
  let cF : K₁ →+* FractionRing (FormalQSeries F M K₁) :=
    (algebraMap (FormalQSeries F M K₁) _).comp FormalQSeries.constHom
  let : Algebra K₀ (FractionRing (FormalQSeries F M K₁)) :=
    (cF.comp (algebraMap K₀ K₁)).toAlgebra
  dsimp only [tensorQExpHom]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul]
  rfl

theorem tensorQExpHom_injective (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {K₀ K₁ L : Type*}
    [Field K₀] [Field K₁] [Field L] [Algebra K₀ K₁] [Algebra K₀ L]
    (qL : L →+* letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries;
      FractionRing (FormalQSeries F M K₀))
    (hqL : ∀ c : K₀, letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries;
      qL (algebraMap K₀ L c) =
        algebraMap (FormalQSeries F M K₀) _ (FormalQSeries.constHom c)) :
    Function.Injective (tensorQExpHom M (K₁ := K₁) qL hqL) := by
  classical
  let : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F M K₁) := isDomain_formalQSeries
  let Q₀ := FormalQSeries F M K₀
  let Q₁ := FormalQSeries F M K₁
  let B := Module.Basis.ofVectorSpace K₀ K₁
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hex : ∃ (s : Finset _) (l : _ → L), x = ∑ i ∈ s, l i ⊗ₜ[K₀] B i := by
    clear hx
    induction x using TensorProduct.inductionOn with
    | tmul u v =>
      refine ⟨(B.repr v).support, fun i ↦ (B.repr v i) • u, ?_⟩
      have hv : v = ∑ i ∈ (B.repr v).support, (B.repr v i) • B i := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (B.linearCombination_repr v).symm
      conv_lhs => rw [hv]
      rw [TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (TensorProduct.smul_tmul (B.repr v i) u (B i)).symm
    | add x₁ x₂ h₁ h₂ =>
      obtain ⟨s₁, l₁, rfl⟩ := h₁
      obtain ⟨s₂, l₂, rfl⟩ := h₂
      refine ⟨s₁ ∪ s₂, fun i ↦ (if i ∈ s₁ then l₁ i else 0) + (if i ∈ s₂ then l₂ i else 0), ?_⟩
      simp_rw [TensorProduct.add_tmul, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_subset Finset.subset_union_left (fun i _ hi ↦ by simp [hi])]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
      · rw [← Finset.sum_subset Finset.subset_union_right (fun i _ hi ↦ by simp [hi])]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  obtain ⟨s, l, rfl⟩ := hex
  choose p q hq_mem hq_eq using fun i : s ↦ IsFractionRing.div_surjective (A := Q₀) (qL (l i.1))
  let D : Q₀ := ∏ i : s, q i
  have hD0 : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ nonZeroDivisors.ne_zero (hq_mem i)
  let P (i : s) : Q₀ := p i * ∏ j ∈ Finset.univ.erase i, q j
  have hDP (i : s) : algebraMap Q₀ _ D * qL (l i.1) = algebraMap Q₀ _ (P i) := by
    rw [← hq_eq i]
    have hqi : algebraMap Q₀ (FractionRing Q₀) (q i) ≠ 0 := fun h ↦
      nonZeroDivisors.ne_zero (hq_mem i) (IsFractionRing.injective Q₀ _ (h.trans (map_zero _).symm))
    have hDf : D = q i * ∏ j ∈ Finset.univ.erase i, q j :=
      (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)).symm
    rw [hDf, map_mul, mul_div_left_comm, mul_div_cancel_left₀ _ hqi]
    simp only [P, map_mul]
  let embQ : Q₀ →+* Q₁ := TateCuspData.mapFormalQSeries (algebraMap K₀ K₁)
  let embF : FractionRing Q₀ →+* FractionRing Q₁ :=
    mapFracFormalQSeries M (algebraMap K₀ K₁).injective
  have hsumQ1 : (∑ i : s, FormalQSeries.constHom (B i.1) * embQ (P i) : Q₁) = 0 := by
    apply IsFractionRing.injective Q₁ (FractionRing Q₁)
    rw [map_zero, map_sum]
    have hx' : ∑ i : s, embF (qL (l i.1)) * algebraMap Q₁ _ (FormalQSeries.constHom (B i.1)) = 0 := by
      have h1 : tensorQExpHom M qL hqL (∑ i ∈ s, l i ⊗ₜ[K₀] B i) =
          ∑ i ∈ s, embF (qL (l i)) * algebraMap Q₁ _ (FormalQSeries.constHom (B i)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ tensorQExpHom_tmul M qL hqL (l i) (B i)
      rw [h1, ← Finset.sum_coe_sort s] at hx
      exact hx
    have hmul : embF (algebraMap Q₀ _ D) *
        (∑ i : s, embF (qL (l i.1)) * algebraMap Q₁ _ (FormalQSeries.constHom (B i.1))) = 0 := by
      rw [hx', mul_zero]
    rw [← hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, mul_comm (algebraMap Q₁ _ (FormalQSeries.constHom (B i.1))),
      ← mul_assoc, ← map_mul embF, hDP i, mapFracFormalQSeries_algebraMap]
  have hl0 : ∀ i ∈ s, l i = 0 := fun i hi ↦ by
    have hPi0 : P ⟨i, hi⟩ = 0 := by
      apply FormalQSeries.ext; funext ν
      have hν := congrArg (fun f : Q₁ ↦ f.coeff ν) hsumQ1
      rw [coeff_finset_sum'] at hν
      have hlin : (∑ j : s, (P j).coeff ν • (B ∘ Subtype.val) j) = (0 : K₁) := by
        simp only [Function.comp_apply, Algebra.smul_def]
        have h1 : (∑ j : s, (FormalQSeries.constHom (B j.1) * embQ (P j)).coeff ν) = 0 := hν
        rw [← h1]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [constHom_mul_coeff', mul_comm]; rfl
      exact (Fintype.linearIndependent_iff.mp
        (B.linearIndependent.comp (Subtype.val : s → _) Subtype.val_injective))
        (fun j : s ↦ (P j).coeff ν) hlin ⟨i, hi⟩
    have hq0 : qL (l i) = 0 := by
      have h1 := hDP ⟨i, hi⟩
      rw [hPi0, map_zero] at h1
      have hD_ne : algebraMap Q₀ (FractionRing Q₀) D ≠ 0 :=
        fun h ↦ hD0 (IsFractionRing.injective Q₀ _ (h.trans (map_zero _).symm))
      exact (mul_eq_zero.mp h1).resolve_left hD_ne
    exact qL.injective (hq0.trans (map_zero qL).symm)
  exact Finset.sum_eq_zero fun i hi ↦ by rw [hl0 i hi, TensorProduct.zero_tmul]

/-- Canonical `O`-algebra morphism `L ⊗[O] K' →ₐ[O] L ⊗[K] K'` when `K = Frac(O)`. -/
def tensorOToKAlg {O K L K' : Type*} [CommRing O] [Field K] [Field L] [Field K']
    [Algebra O K] [IsFractionRing O K] [Algebra O L] [Algebra K L] [IsScalarTower O K L]
    [Algebra O K'] [Algebra K K'] [IsScalarTower O K K'] :
    (L ⊗[O] K') →ₐ[O] (L ⊗[K] K') :=
  let fL : L →ₐ[O] (L ⊗[K] K') :=
    { toFun := fun l ↦ l ⊗ₜ[K] 1
      map_one' := rfl
      map_mul' := fun _ _ ↦ by simp
      map_zero' := TensorProduct.zero_tmul _ _
      map_add' := fun _ _ ↦ TensorProduct.add_tmul _ _ _
      commutes' := fun o ↦ by
        change (algebraMap O L o) ⊗ₜ[K] 1 = algebraMap O (L ⊗[K] K') o
        simp only [Algebra.TensorProduct.algebraMap_apply] }
  let fK : K' →ₐ[O] (L ⊗[K] K') :=
    { toFun := fun k' ↦ 1 ⊗ₜ[K] k'
      map_one' := rfl
      map_mul' := fun _ _ ↦ by simp
      map_zero' := TensorProduct.tmul_zero _ _
      map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _
      commutes' := fun o ↦ by
        change (1 : L) ⊗ₜ[K] (algebraMap O K' o) = algebraMap O (L ⊗[K] K') o
        rw [Algebra.TensorProduct.algebraMap_apply, IsScalarTower.algebraMap_apply O K L,
          IsScalarTower.algebraMap_apply O K K', ← mul_one (algebraMap K K' _),
          ← mul_one (algebraMap K L _), ← Algebra.smul_def, ← Algebra.smul_def,
          TensorProduct.smul_tmul] }
  Algebra.TensorProduct.lift fL fK fun _ _ ↦ Commute.all _ _

theorem tensorOToKAlg_injective {O K L K' : Type*} [CommRing O] [IsDomain O]
    [Field K] [Field L] [Field K'] [Algebra O K] [IsFractionRing O K]
    [Algebra O L] [Algebra K L] [IsScalarTower O K L]
    [Algebra O K'] [Algebra K K'] [IsScalarTower O K K'] :
    Function.Injective (tensorOToKAlg (O := O) (K := K) (L := L) (K' := K')) := by
  let invMap : (L ⊗[K] K') →ₗ[K] (L ⊗[O] K') := TensorProduct.lift
    { toFun := fun l ↦
        { toFun := fun k' ↦ l ⊗ₜ[O] k'
          map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _
          map_smul' := fun c k' ↦ by
            obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) c
            have hbK : algebraMap O K b ≠ 0 :=
              IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
            let u : K := (algebraMap O K b)⁻¹
            change l ⊗ₜ[O] ((algebraMap O K a / algebraMap O K b) • k') =
              ((algebraMap O K a / algebraMap O K b) • l) ⊗ₜ[O] k'
            calc l ⊗ₜ[O] ((algebraMap O K a / algebraMap O K b) • k')
                = (b • (u • l)) ⊗ₜ[O] ((algebraMap O K a / algebraMap O K b) • k') := by
                    congr 1; rw [← IsScalarTower.algebraMap_smul K b (u • l), ← mul_smul,
                      mul_inv_cancel₀ hbK, one_smul]
              _ = (u • l) ⊗ₜ[O] (b • ((algebraMap O K a / algebraMap O K b) • k')) :=
                    TensorProduct.smul_tmul b (u • l) _
              _ = (u • l) ⊗ₜ[O] (a • k') := by
                    rw [← IsScalarTower.algebraMap_smul K b, ← mul_smul, mul_div_cancel₀ _ hbK,
                      IsScalarTower.algebraMap_smul K a]
              _ = (a • (u • l)) ⊗ₜ[O] k' := (TensorProduct.smul_tmul a (u • l) k').symm
              _ = ((algebraMap O K a / algebraMap O K b) • l) ⊗ₜ[O] k' := by
                    rw [← IsScalarTower.algebraMap_smul K a, ← mul_smul, ← div_eq_mul_inv] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ TensorProduct.add_tmul _ _ _
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }
  intro x y hxy
  have hcomp (z : L ⊗[O] K') : invMap (tensorOToKAlg z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul l k' =>
      dsimp only [tensorOToKAlg]
      rw [Algebra.TensorProduct.lift_tmul]
      change invMap ((l ⊗ₜ[K] 1) * (1 ⊗ₜ[K] k')) = l ⊗ₜ[O] k'
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      simp [invMap]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  calc x = invMap (tensorOToKAlg x) := (hcomp x).symm
    _ = invMap (tensorOToKAlg y) := congrArg invMap hxy
    _ = y := hcomp y

lemma tensorOToKAlg_tmul {O K L K' : Type*} [CommRing O] [Field K] [Field L] [Field K']
    [Algebra O K] [IsFractionRing O K] [Algebra O L] [Algebra K L] [IsScalarTower O K L]
    [Algebra O K'] [Algebra K K'] [IsScalarTower O K K'] (l : L) (k' : K') :
    tensorOToKAlg (O := O) (K := K) (l ⊗ₜ[O] k') = l ⊗ₜ[K] k' := by
  dsimp only [tensorOToKAlg]
  rw [Algebra.TensorProduct.lift_tmul]
  change (l ⊗ₜ[K] (1 : K')) * ((1 : L) ⊗ₜ[K] k') = l ⊗ₜ[K] k'
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end TensorQExpLinearAlgebra

section UnrChartQExp

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O K₀ O' K₁ A B L : Type*}
  [CommRing O] [Field K₀] [CommRing O'] [Field K₁] [CommRing A] [CommRing B] [Field L]
  [Algebra O K₀] [IsFractionRing O K₀] [Algebra O O'] [Algebra O A]

/-- Generic diamond-free pullback-chart `q`-expansion `B →+* Frac(FormalQSeries F M K₁)`
from `(A ⊗[O] O') ≃+* B`. -/
def unrChartQExpHom (φK : K₀ →+* K₁) (φL : K₀ →+* L) (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (qL : L →+* letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries;
      FractionRing (FormalQSeries F M K₀))
    (hqL : ∀ k : K₀, letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries;
      qL (φL k) = algebraMap (FormalQSeries F M K₀) _ (FormalQSeries.constHom k))
    (e_pb : (A ⊗[O] O') ≃+* B)
    (f_A : A →+* L) (hf_A_comm : ∀ o : O, f_A (algebraMap O A o) = φL (algebraMap O K₀ o))
    (f_O' : O' →+* K₁) (hf_O'_comm : ∀ o : O, f_O' (algebraMap O O' o) = φK (algebraMap O K₀ o)) :
    letI : IsDomain (FormalQSeries F M K₁) := isDomain_formalQSeries
    B →+* FractionRing (FormalQSeries F M K₁) :=
  letI : Algebra K₀ K₁ := φK.toAlgebra; letI : Algebra O K₁ := (φK.comp (algebraMap O K₀)).toAlgebra
  letI : IsScalarTower O K₀ K₁ := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra K₀ L := φL.toAlgebra; letI : Algebra O L := (φL.comp (algebraMap O K₀)).toAlgebra
  letI : IsScalarTower O K₀ L := IsScalarTower.of_algebraMap_eq' rfl
  let tensMap : (A ⊗[O] O') →ₐ[O] (L ⊗[O] K₁) :=
    Algebra.TensorProduct.map { f_A with commutes' := hf_A_comm } { f_O' with commutes' := hf_O'_comm }
  letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F M K₁) := isDomain_formalQSeries
  (tensorQExpHom M qL hqL).comp (tensorOToKAlg.toRingHom.comp (tensMap.toRingHom.comp e_pb.symm.toRingHom))

theorem unrChartQExpHom_injective [IsDomain O] (φK : K₀ →+* K₁) (φL : K₀ →+* L) (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (qL : L →+* letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries;
      FractionRing (FormalQSeries F M K₀))
    (hqL : ∀ k : K₀, letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries;
      qL (φL k) = algebraMap (FormalQSeries F M K₀) _ (FormalQSeries.constHom k))
    (e_pb : (A ⊗[O] O') ≃+* B)
    (f_A : A →+* L) (hf_A_comm : ∀ o : O, f_A (algebraMap O A o) = φL (algebraMap O K₀ o))
    (hf_A_inj : Function.Injective f_A)
    (f_O' : O' →+* K₁) (hf_O'_comm : ∀ o : O, f_O' (algebraMap O O' o) = φK (algebraMap O K₀ o))
    (hf_O'_inj : Function.Injective f_O') (hflat_O' : (algebraMap O O').Flat) :
    Function.Injective (unrChartQExpHom φK φL M qL hqL e_pb f_A hf_A_comm f_O' hf_O'_comm) := by
  let : Algebra K₀ K₁ := φK.toAlgebra; let : Algebra O K₁ := (φK.comp (algebraMap O K₀)).toAlgebra
  have : IsScalarTower O K₀ K₁ := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra K₀ L := φL.toAlgebra; let : Algebra O L := (φL.comp (algebraMap O K₀)).toAlgebra
  have : IsScalarTower O K₀ L := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Flat O O' := by rw [← RingHom.flat_algebraMap_iff]; exact hflat_O'
  have : Module.Flat O K₀ := IsLocalization.flat K₀ O⁰
  have : Module.Flat K₀ L := inferInstance
  have : Module.Flat O L := Module.Flat.trans O K₀ L
  let fA_alg : A →ₐ[O] L := { f_A with commutes' := hf_A_comm }
  let fO'_alg : O' →ₐ[O] K₁ := { f_O' with commutes' := hf_O'_comm }
  let h1 := Module.Flat.rTensor_preserves_injective_linearMap (M := O') fA_alg.toLinearMap hf_A_inj
  let h2 := Module.Flat.lTensor_preserves_injective_linearMap (M := L) fO'_alg.toLinearMap hf_O'_inj
  let f12 : (A ⊗[O] O') →ₗ[O] (L ⊗[O] K₁) :=
    (LinearMap.lTensor L fO'_alg.toLinearMap).comp (LinearMap.rTensor O' fA_alg.toLinearMap)
  have hf12 (z : A ⊗[O] O') : f12 z = Algebra.TensorProduct.map fA_alg fO'_alg z := by
    induction z using TensorProduct.inductionOn with
    | tmul => rfl | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  have htens_inj : Function.Injective (Algebra.TensorProduct.map fA_alg fO'_alg).toRingHom := fun x y hxy ↦
    h1 (h2 (by change f12 x = f12 y; rw [hf12, hf12]; exact hxy))
  let : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F M K₁) := isDomain_formalQSeries
  exact (tensorQExpHom_injective M qL hqL).comp (tensorOToKAlg_injective.comp (htens_inj.comp e_pb.symm.injective))

theorem unrChartQExpHom_left (φK : K₀ →+* K₁) (φL : K₀ →+* L) (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (qL : L →+* letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries;
      FractionRing (FormalQSeries F M K₀))
    (hqL : ∀ k : K₀, letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries;
      qL (φL k) = algebraMap (FormalQSeries F M K₀) _ (FormalQSeries.constHom k))
    (e_pb : (A ⊗[O] O') ≃+* B)
    (f_A : A →+* L) (hf_A_comm : ∀ o : O, f_A (algebraMap O A o) = φL (algebraMap O K₀ o))
    (f_O' : O' →+* K₁) (hf_O'_comm : ∀ o : O, f_O' (algebraMap O O' o) = φK (algebraMap O K₀ o)) (a : A) :
    letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M K₁) := isDomain_formalQSeries
    unrChartQExpHom φK φL M qL hqL e_pb f_A hf_A_comm f_O' hf_O'_comm (e_pb (a ⊗ₜ[O] (1 : O'))) =
      mapFracFormalQSeries M φK.injective (qL (f_A a)) := by
  let : Algebra K₀ K₁ := φK.toAlgebra; let : Algebra O K₁ := (φK.comp (algebraMap O K₀)).toAlgebra
  have : IsScalarTower O K₀ K₁ := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra K₀ L := φL.toAlgebra; let : Algebra O L := (φL.comp (algebraMap O K₀)).toAlgebra
  have : IsScalarTower O K₀ L := IsScalarTower.of_algebraMap_eq' rfl
  dsimp only [unrChartQExpHom]
  change (tensorQExpHom M qL hqL) (tensorOToKAlg ((Algebra.TensorProduct.map _ _) (e_pb.symm (e_pb (a ⊗ₜ[O] (1 : O')))))) = _
  rw [e_pb.symm_apply_apply, Algebra.TensorProduct.map_tmul]
  change tensorQExpHom M qL hqL (tensorOToKAlg (f_A a ⊗ₜ[O] f_O' (1 : O'))) = _
  rw [map_one, tensorOToKAlg_tmul, tensorQExpHom_tmul, map_one, map_one, mul_one]

theorem unrChartQExpHom_right (φK : K₀ →+* K₁) (φL : K₀ →+* L) (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (qL : L →+* letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries; FractionRing (FormalQSeries F M K₀))
    (hqL : ∀ k : K₀, letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries;
      qL (φL k) = algebraMap (FormalQSeries F M K₀) _ (FormalQSeries.constHom k))
    (e_pb : (A ⊗[O] O') ≃+* B)
    (f_A : A →+* L) (hf_A_comm : ∀ o : O, f_A (algebraMap O A o) = φL (algebraMap O K₀ o))
    (f_O' : O' →+* K₁) (hf_O'_comm : ∀ o : O, f_O' (algebraMap O O' o) = φK (algebraMap O K₀ o)) (o' : O') :
    letI : IsDomain (FormalQSeries F M K₁) := isDomain_formalQSeries
    unrChartQExpHom φK φL M qL hqL e_pb f_A hf_A_comm f_O' hf_O'_comm (e_pb ((1 : A) ⊗ₜ[O] o')) =
      algebraMap (FormalQSeries F M K₁) _ (FormalQSeries.constHom (f_O' o')) := by
  let : Algebra K₀ K₁ := φK.toAlgebra; let : Algebra O K₁ := (φK.comp (algebraMap O K₀)).toAlgebra
  have : IsScalarTower O K₀ K₁ := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra K₀ L := φL.toAlgebra; let : Algebra O L := (φL.comp (algebraMap O K₀)).toAlgebra
  have : IsScalarTower O K₀ L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries
  dsimp only [unrChartQExpHom]
  change (tensorQExpHom M qL hqL) (tensorOToKAlg ((Algebra.TensorProduct.map _ _) (e_pb.symm (e_pb ((1 : A) ⊗ₜ[O] o'))))) = _
  rw [e_pb.symm_apply_apply, Algebra.TensorProduct.map_tmul]
  change tensorQExpHom M qL hqL (tensorOToKAlg (f_A (1 : A) ⊗ₜ[O] f_O' o')) = _
  rw [map_one, tensorOToKAlg_tmul, tensorQExpHom_tmul, map_one, map_one, one_mul]
end UnrChartQExp
end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
