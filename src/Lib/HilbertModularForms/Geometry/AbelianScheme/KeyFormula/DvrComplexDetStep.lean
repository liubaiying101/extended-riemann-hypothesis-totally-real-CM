module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DvrComplexDetAux
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.FieldComplexDetEval
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.Lemma

/-!
# Step Induction and SNF Bases for DVR Complex Determinants (Link 6)

Provides:
- `BoundedComplex.hLoc` and `BoundedComplex.hFreeLoc` (localization of cohomology to `K`),
- `stepVecL_stepDetIso` (inductive evaluation of `stepDetIso` on basis vectors),
- `DvrSnfData` bundling per-degree Smith normal form bases and their induced `K`-bases
  `bBK`, `bZK`, `bAllV`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section Localization

variable {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field K] [Algebra V K] [IsFractionRing V K] {N : ℕ} (C : BoundedComplex V N)

/-- Canonical semilinear localization map `C.H k →ₛₗ[algebraMap V K] (C.baseChange K).H k`. -/
def BoundedComplex.hLoc (k : ℕ) : C.H k →ₛₗ[algebraMap V K] (C.baseChange K).H k :=
  let toZ : C.Z k →ₛₗ[algebraMap V K] (C.baseChange K).Z k :=
    { toFun := fun z ↦ ⟨(1 : K) ⊗ₜ[V] z.1, by
        change ((C.d k).baseChange K) (1 ⊗ₜ[V] z.1) = 0
        rw [LinearMap.baseChange_tmul, z.2, TensorProduct.tmul_zero]⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (TensorProduct.tmul_add _ _ _)
      map_smul' := fun r z ↦ Subtype.ext (by
        change (1 : K) ⊗ₜ[V] (r • z.1) = algebraMap V K r • ((1 : K) ⊗ₜ[V] z.1)
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]) }
  Submodule.mapQ (C.BInZ k) ((C.baseChange K).BInZ k) toZ (by
    intro z hz
    cases k with
    | zero =>
      have hz0 : z.1 = 0 := hz
      change (1 : K) ⊗ₜ[V] z.1 = 0
      rw [hz0, TensorProduct.tmul_zero]
    | succ k =>
      obtain ⟨x, hx⟩ := hz
      refine ⟨1 ⊗ₜ[V] x, ?_⟩
      change ((C.d k).baseChange K) (1 ⊗ₜ[V] x) = 1 ⊗ₜ[V] z.1
      rw [LinearMap.baseChange_tmul, hx]; rfl)

/-- `C.hLoc k` kills torsion and descends to `C.HFree k →ₛₗ[algebraMap V K] (C.baseChange K).H k`. -/
def BoundedComplex.hFreeLoc (k : ℕ) : C.HFree (V := V) k →ₛₗ[algebraMap V K] (C.baseChange K).H k :=
  Submodule.liftQ (Submodule.torsion V (C.H k)) (C.hLoc (K := K) k) fun x hx ↦ by
    obtain ⟨r, hr⟩ := hx
    have hne : algebraMap V K (r : V) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr (nonZeroDivisors.ne_zero r.2)
    have hr' : (r : V) • x = 0 := hr
    have h0 : algebraMap V K (r : V) • C.hLoc (K := K) k x = 0 := by
      rw [← map_smulₛₗ, hr', map_zero]
    exact (smul_eq_zero.mp h0).resolve_left hne

end Localization

/-! ### Step Induction for `stepDetIso` -/

theorem stepVecL_stepDetIso {K : Type} [Field K] {N : ℕ} (CK : BoundedComplex K N)
    [∀ k, Module.Finite K (CK.obj k)]
    (vC : ∀ k, detC CK k) (vH : ∀ k, detH CK k) (vB : ∀ k, detB CK k)
    (vB0 : letI : Subsingleton (CK.B 0) := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
      detLineSubsingletonEquiv (K := K) (vB 0) = 1)
    (cDeg : ℕ → K) (hcDeg_ne : ∀ k, cDeg k ≠ 0)
    (hDeg : ∀ k, degreeDetIso CK k ((vB k ⊗ₜ[K] vH k) ⊗ₜ[K] vB (k + 1)) = cDeg k • vC k) :
    ∀ m : ℕ,
      let sc : K := ∏ k ∈ Finset.range m, (cDeg k) ^ ((-1 : ℤ) ^ (k + 1))
      if hm : Even m then
        stepDetIsoEven CK hm ((evenTensorVec K vC m ⊗ₜ[K] oddTensorVec K vH m) ⊗ₜ[K] vB m) =
          sc • (oddTensorVec K vC m ⊗ₜ[K] evenTensorVec K vH m)
      else
        stepDetIsoOdd CK hm (evenTensorVec K vC m ⊗ₜ[K] oddTensorVec K vH m) =
          sc • ((oddTensorVec K vC m ⊗ₜ[K] evenTensorVec K vH m) ⊗ₜ[K] vB m) := by
  have : Subsingleton (CK.B 0) := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
  intro m
  induction m with
  | zero =>
    have h0e : Even (0 : ℕ) := Nat.even_iff.mpr rfl
    rw [dite_eq_left_of_eq_true (eq_true h0e)]
    change stepDetIsoEven CK h0e (((1 : K) ⊗ₜ[K] (1 : K)) ⊗ₜ[K] vB 0) =
      (∏ k ∈ Finset.range 0, (cDeg k) ^ ((-1 : ℤ) ^ (k + 1))) • ((1 : K) ⊗ₜ[K] (1 : K))
    refine (stepDetIsoEven_zero CK (((1 : K) ⊗ₜ[K] (1 : K)) ⊗ₜ[K] vB 0)).trans ?_
    refine (congrArg (TensorProduct.rid K (K ⊗[K] K))
      ((TensorProduct.congr_tmul (LinearEquiv.refl K (K ⊗[K] K))
        (detLineSubsingletonEquiv (K := K)) ((1 : K) ⊗ₜ[K] (1 : K)) (vB 0)).trans
        (by rw [LinearEquiv.refl_apply, vB0]))).trans ?_
    rw [TensorProduct.rid_tmul, Finset.range_zero, Finset.prod_empty, one_smul]
  | succ m ih =>
    by_cases hm : Even m
    · have hmO : ¬ Odd m := Nat.not_odd_iff_even.mpr hm
      have hm1E : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr hm.add_one
      rw [dite_eq_left_of_eq_true (eq_true hm)] at ih
      rw [dite_eq_right_of_eq_false (eq_false hm1E)]
      have hinv : (degreeDetIso CK m).symm (vC m) =
          (cDeg m)⁻¹ • ((vB m ⊗ₜ[K] vH m) ⊗ₜ[K] vB (m + 1)) := by
        apply (degreeDetIso CK m).injective
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.map_smul, hDeg m, inv_smul_smul₀ (hcDeg_ne m)]
      have hsc : ∏ k ∈ Finset.range (m + 1), (cDeg k) ^ ((-1 : ℤ) ^ (k + 1)) =
          (cDeg m)⁻¹ * ∏ k ∈ Finset.range m, (cDeg k) ^ ((-1 : ℤ) ^ (k + 1)) := by
        rw [Finset.prod_range_succ, mul_comm]; congr 1
        obtain ⟨t, rfl⟩ := hm
        rw [show t + t + 1 = 2 * t + 1 by omega, pow_add, pow_mul]; norm_num
      rw [hsc, evenTensorVec_succ_even vC hm, oddTensorVec_succ_not_odd vH hmO,
        oddTensorVec_succ_not_odd vC hmO, evenTensorVec_succ_even vH hm,
        stepDetIsoOdd_succ CK hm, hinv]
      simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.assoc_tmul,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.comm_tmul,
        TensorProduct.assoc_symm_tmul, LinearEquiv.trans_apply]
      rw [← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', LinearEquiv.map_smul, ih,
        smul_smul, TensorProduct.smul_tmul', TensorProduct.assoc_tmul, TensorProduct.congr_tmul,
        LinearEquiv.map_smul]
    · have hmO : Odd m := Nat.not_even_iff_odd.mp hm
      have hm1E : Even (m + 1) := hmO.add_one
      rw [dite_eq_right_of_eq_false (eq_false hm)] at ih
      rw [dite_eq_left_of_eq_true (eq_true hm1E)]
      have hsc : ∏ k ∈ Finset.range (m + 1), (cDeg k) ^ ((-1 : ℤ) ^ (k + 1)) =
          cDeg m * ∏ k ∈ Finset.range m, (cDeg k) ^ ((-1 : ℤ) ^ (k + 1)) := by
        rw [Finset.prod_range_succ, mul_comm]; congr 1
        obtain ⟨t, rfl⟩ := hmO
        rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, pow_mul]; norm_num
      rw [hsc, evenTensorVec_succ_not_even vC hm, oddTensorVec_succ_odd vH hmO,
        oddTensorVec_succ_odd vC hmO, evenTensorVec_succ_not_even vH hm,
        stepDetIsoEven_succ CK hm, ih]
      simp only [TensorProduct.smul_tmul', LinearEquiv.map_smul, TensorProduct.congr_tmul,
        LinearEquiv.refl_apply, TensorProduct.assoc_tmul, hDeg m, TensorProduct.tmul_smul,
        TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, smul_smul]
      rw [← TensorProduct.smul_tmul', LinearEquiv.map_smul]

/-! ### Per-Degree SNF Data and Induced `K`-Bases -/

section SnfBases

variable {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field K] [Algebra V K] [IsFractionRing V K] {N : ℕ} (C : BoundedComplex V N)

/-- Bundled per-degree Smith normal form data for `C.B k ≤ C.Z k ≤ C.obj k`. -/
structure DvrSnfData where
  n : ℕ → ℕ
  o : ℕ → ℕ
  hno : ∀ k, n k ≤ o k
  bZ : ∀ k, Module.Basis (Fin (o k)) V (C.Z k)
  bB : ∀ k, Module.Basis (Fin (n k)) V (C.B k)
  a : ∀ k, Fin (n k) → V
  hsnf : ∀ k (i : Fin (n k)),
    (bB k i : C.obj k) = a k i • (bZ k (Fin.castLE (hno k) i) : C.obj k)

/-- Build `DvrSnfData` from `V`-bases `bC k` of `C.obj k`. -/
def DvrSnfData.ofBasis {r : ℕ → ℕ} (bC : ∀ k, Module.Basis (Fin (r k)) V (C.obj k)) :
    DvrSnfData C :=
  let h (k : ℕ) := Submodule.exists_smith_normal_form_of_le (bC k) (C.B k) (C.Z k) (C.B_le_Z k)
  { n := fun k ↦ (h k).choose
    o := fun k ↦ (h k).choose_spec.choose
    hno := fun k ↦ (h k).choose_spec.choose_spec.choose
    bZ := fun k ↦ (h k).choose_spec.choose_spec.choose_spec.choose
    bB := fun k ↦ (h k).choose_spec.choose_spec.choose_spec.choose_spec.choose
    a := fun k ↦ (h k).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
    hsnf := fun k i ↦ (h k).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec i }

namespace DvrSnfData

variable {C} (D : DvrSnfData C)

/-- Lifted basis vectors of `B^{k+1}` in `C^k`. -/
def lifts (k : ℕ) (j : Fin (D.n (k + 1))) : C.obj k :=
  Classical.choose (C.dToB_surjective k (D.bB (k + 1) j))

omit [IsDomain V] [IsDiscreteValuationRing V] in
lemma hlifts (k : ℕ) (j : Fin (D.n (k + 1))) : C.dToB k (D.lifts k j) = D.bB (k + 1) j :=
  Classical.choose_spec (C.dToB_surjective k (D.bB (k + 1) j))

/-- Combined `V`-basis of `C.obj k` from `bZ k` and `lifts k`. -/
def bAllV (k : ℕ) : Module.Basis (Fin (D.o k + D.n (k + 1))) V (C.obj k) :=
  (Module.Basis.ofExactLift Subtype.val_injective (C.exact_Z_dToB k)
    (D.bZ k) (D.bB (k + 1)) (D.lifts k) (D.hlifts k)).reindex finSumFinEquiv

lemma hcard_exact {r : ℕ → ℕ} (bC : ∀ k, Module.Basis (Fin (r k)) V (C.obj k)) (k : ℕ) :
    D.o k + D.n (k + 1) = r k := by
  have := Module.finrank_eq_card_basis (D.bAllV k)
  rw [Module.finrank_eq_card_basis (bC k), Fintype.card_fin, Fintype.card_fin] at this
  exact this.symm

/-- Induced basis vectors of `(C.baseChange K).B k`. -/
def bBKVec (k : ℕ) (i : Fin (D.n k)) : (C.baseChange K).B k :=
  ⟨1 ⊗ₜ[V] (D.bB k i : C.obj k), by
    cases k with
    | zero =>
      have h0 : (D.bB 0 i : C.obj 0) = 0 := (D.bB 0 i).2
      rw [h0, TensorProduct.tmul_zero]; exact Submodule.zero_mem _
    | succ k =>
      obtain ⟨x, hx⟩ := (D.bB (k + 1) i).2
      exact ⟨1 ⊗ₜ[V] x, by
        change ((C.d k).baseChange K) (1 ⊗ₜ[V] x) = 1 ⊗ₜ[V] (D.bB (k + 1) i : C.obj (k + 1))
        rw [LinearMap.baseChange_tmul, hx]⟩⟩

/-- Induced `K`-basis of `(C.baseChange K).B k`. -/
def bBK {r : ℕ → ℕ} (bC : ∀ k, Module.Basis (Fin (r k)) V (C.obj k)) (k : ℕ) :
    Module.Basis (Fin (D.n k)) K ((C.baseChange K).B k) := by
  have hli : LinearIndependent K (D.bBKVec (K := K) k) :=
    LinearIndependent.of_comp ((C.baseChange K).B k).subtype <|
      linearIndependent_tmul_of_basis (bC k)
        ((D.bB k).linearIndependent.map' (C.B k).subtype (Submodule.ker_subtype _))
  refine Module.Basis.mk hli ?_
  rintro ⟨x, hx⟩ _
  cases k with
  | zero =>
    have hx0 : x = 0 := hx
    have : (⟨x, hx⟩ : (C.baseChange K).B 0) = 0 := Subtype.ext hx0
    rw [this]; exact Submodule.zero_mem _
  | succ k =>
    obtain ⟨y, rfl⟩ := hx
    induction y using TensorProduct.inductionOn with
    | tmul s m =>
      have hdm : C.d k m ∈ C.B (k + 1) := ⟨m, rfl⟩
      have hrep := (D.bB (k + 1)).sum_repr ⟨C.d k m, hdm⟩
      have heq : (⟨((C.baseChange K).d k) (s ⊗ₜ[V] m), ⟨s ⊗ₜ[V] m, rfl⟩⟩ :
            (C.baseChange K).B (k + 1)) =
          ∑ i : Fin (D.n (k + 1)), (s * algebraMap V K ((D.bB (k + 1)).repr ⟨C.d k m, hdm⟩ i)) •
            D.bBKVec (K := K) (k + 1) i := by
        apply Subtype.ext
        change ((C.d k).baseChange K) (s ⊗ₜ[V] m) = _
        rw [LinearMap.baseChange_tmul]
        have hcoe := congrArg Subtype.val hrep
        simp only [Submodule.coe_sum, Submodule.coe_smul] at hcoe
        conv_lhs => rw [← hcoe]
        rw [TensorProduct.tmul_sum, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change s ⊗ₜ[V] ((D.bB (k + 1)).repr ⟨C.d k m, hdm⟩ i • (D.bB (k + 1) i : C.obj (k + 1))) =
          ((s * algebraMap V K ((D.bB (k + 1)).repr ⟨C.d k m, hdm⟩ i)) • (1 : K)) ⊗ₜ[V]
            (D.bB (k + 1) i : C.obj (k + 1))
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul,
          mul_one, mul_comm]
      rw [heq]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    | add y₁ y₂ hy₁ hy₂ =>
      have hadd : (⟨((C.baseChange K).d k) (y₁ + y₂), ⟨y₁ + y₂, rfl⟩⟩ :
            (C.baseChange K).B (k + 1)) =
          ⟨((C.baseChange K).d k) y₁, ⟨y₁, rfl⟩⟩ + ⟨((C.baseChange K).d k) y₂, ⟨y₂, rfl⟩⟩ :=
        Subtype.ext (map_add _ _ _)
      rw [hadd]; exact Submodule.add_mem _ (hy₁ trivial) (hy₂ trivial)

/-- Induced basis vectors of `(C.baseChange K).Z k`. -/
def bZKVec (k : ℕ) (i : Fin (D.o k)) : (C.baseChange K).Z k :=
  ⟨1 ⊗ₜ[V] (D.bZ k i : C.obj k), by
    change ((C.d k).baseChange K) (1 ⊗ₜ[V] (D.bZ k i : C.obj k)) = 0
    rw [LinearMap.baseChange_tmul, (D.bZ k i).2, TensorProduct.tmul_zero]⟩

/-- Induced `K`-basis of `(C.baseChange K).Z k`. -/
def bZK {r : ℕ → ℕ} (bC : ∀ k, Module.Basis (Fin (r k)) V (C.obj k)) (k : ℕ) :
    Module.Basis (Fin (D.o k)) K ((C.baseChange K).Z k) := by
  haveI : Module.Finite V (C.obj k) := Module.Finite.of_basis (bC k)
  haveI : Module.Finite K ((C.baseChange K).obj k) := Module.Finite.base_change V K (C.obj k)
  have hli : LinearIndependent K (D.bZKVec (K := K) k) :=
    LinearIndependent.of_comp ((C.baseChange K).Z k).subtype <|
      linearIndependent_tmul_of_basis (bC k)
        ((D.bZ k).linearIndependent.map' (C.Z k).subtype (Submodule.ker_subtype _))
  have hfinZ : Module.finrank K ((C.baseChange K).Z k) = D.o k := by
    have hr := LinearMap.finrank_range_add_finrank_ker ((C.baseChange K).d k)
    change Module.finrank K ((C.baseChange K).B (k + 1)) +
        Module.finrank K ((C.baseChange K).Z k) =
      Module.finrank K (K ⊗[V] C.obj k) at hr
    rw [Module.finrank_eq_card_basis (D.bBK (K := K) bC (k + 1)), Fintype.card_fin,
      Module.finrank_eq_card_basis ((bC k).baseChange K), Fintype.card_fin] at hr
    have := D.hcard_exact bC k; omega
  by_cases ho : D.o k = 0
  · have : Subsingleton ((C.baseChange K).Z k) :=
      Module.finrank_zero_iff.mp (hfinZ.trans ho)
    exact (Module.Basis.empty (ι := Fin 0) (R := K) (M := (C.baseChange K).Z k)).reindex
      (finCongr ho.symm)
  · haveI : Nonempty (Fin (D.o k)) := ⟨⟨0, Nat.pos_of_ne_zero ho⟩⟩
    exact basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hfinZ])

omit [IsDiscreteValuationRing V] in
lemma bBK_apply {r : ℕ → ℕ} (bC : ∀ k, Module.Basis (Fin (r k)) V (C.obj k)) (k : ℕ)
    (i : Fin (D.n k)) : D.bBK (K := K) bC k i = D.bBKVec (K := K) k i := by
  dsimp only [DvrSnfData.bBK]; rw [Module.Basis.coe_mk]

lemma bZK_apply {r : ℕ → ℕ} (bC : ∀ k, Module.Basis (Fin (r k)) V (C.obj k)) (k : ℕ)
    (i : Fin (D.o k)) : D.bZK (K := K) bC k i = D.bZKVec (K := K) k i := by
  dsimp only [DvrSnfData.bZK]
  split_ifs with ho
  · exact (Nat.not_lt_zero i.1 (ho ▸ i.2)).elim
  · have : Nonempty (Fin (D.o k)) := ⟨i⟩
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]

end DvrSnfData

lemma BoundedComplex.hFreeLoc_mkQ_mkQ (k : ℕ) (z : C.Z k) :
    C.hFreeLoc (K := K) k ((Submodule.torsion V (C.H k)).mkQ ((C.BInZ k).mkQ z)) =
      ((C.baseChange K).BInZ k).mkQ ⟨1 ⊗ₜ[V] (z : C.obj k), by
        change ((C.d k).baseChange K) (1 ⊗ₜ[V] (z : C.obj k)) = 0
        rw [LinearMap.baseChange_tmul, z.2, TensorProduct.tmul_zero]⟩ := rfl

end SnfBases

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
