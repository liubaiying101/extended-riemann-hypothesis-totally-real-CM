module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalCover
import Lib.Adelic.Adeles.Basic
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Adelic Basis Alignment and Local-to-Global `SL₂(integralAdeles)` Lift (`Constants/AdelicLift`)

1. `exists_aligned_period_gen`: produces `π₀ ∈ periodIdeal P c` with `(P.ϖ c)⁻¹ * π₀ ≡ 1 mod N_big`.
2. `exists_int_approx_completedIdeal`: approximates any integral finite adele by `𝓞 F` mod `N_big`.
3. `exists_adelic_sl2_lift`: lifts any `N_mat : Matrix (Fin 2) (Fin 2) (𝓞 F)` with `det ≡ 1 mod N`
   to `g₁ ∈ SL₂(integralAdeles)` congruent to `N_mat mod N`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section AdelicLift

variable {F : Type} [Field F] [NumberField F]

lemma toFractionalIdeal_natUnit {N : ℕ} (hN : N ≠ 0) :
    toFractionalIdeal (unitEmbedding (𝓞 F) F (Units.mk0 (N : F) (Nat.cast_ne_zero.mpr hN))) =
      FractionalIdeal.mk0 F (natIdeal F hN) := by
  rw [toFractionalIdeal_unitEmbedding]; apply Units.ext
  rw [coe_toPrincipalIdeal, FractionalIdeal.coe_mk0, natIdeal,
    FractionalIdeal.coeIdeal_span_singleton]
  simp

lemma natIdeal_ne_bot {N : ℕ} (hN : N ≠ 0) : (natIdeal F hN).1 ≠ ⊥ := by
  simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (natIdeal F hN).2

/-- Produces a generator `π₀ ∈ periodIdeal P c` with `(P.ϖ c)⁻¹ * π₀ ≡ 1 mod N_big`. -/
theorem exists_aligned_period_gen (P : PolarizationData F) (c : NarrowClassGroup F)
    {N_big : ℕ} (hN_big : N_big ≠ 0) :
    ∃ π₀ : F, π₀ ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) ∧
      ∃ hπ₀_int : (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] π₀ ∈
        integralAdeles (𝓞 F) F,
        (⟨_, hπ₀_int⟩ - 1 : integralAdeles (𝓞 F) F) ∈ completedIdeal F (natIdeal F hN_big).1 := by
  let N_u : Fˣ := Units.mk0 (N_big : F) (Nat.cast_ne_zero.mpr hN_big)
  let tN : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F N_u
  have htN : toFractionalIdeal tN = FractionalIdeal.mk0 F (natIdeal F hN_big) :=
    toFractionalIdeal_natUnit hN_big
  let w : 𝔸ᶠ[𝓞 F, F]ˣ := P.ϖ c * tN
  let U : Set 𝔸ᶠ[𝓞 F, F] :=
    (fun x : 𝔸ᶠ[𝓞 F, F] ↦ (((w⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (x - (P.ϖ c : 𝔸ᶠ[𝓞 F, F])))) ⁻¹'
      (integralAdeles (𝓞 F) F : Set 𝔸ᶠ[𝓞 F, F])
  have hU_open : IsOpen U :=
    (isOpen_integralAdeles (𝓞 F) F).preimage
      (continuous_const.mul (continuous_id.sub continuous_const))
  obtain ⟨π₀, hπ₀U⟩ := (denseRange_algebraMap (𝓞 F) F).exists_mem_open hU_open
    ⟨(P.ϖ c : 𝔸ᶠ[𝓞 F, F]), by simp [U, zero_mem]⟩
  have htN_int : (tN : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by
    have heq : (tN : 𝔸ᶠ[𝓞 F, F]) = algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (N_big : 𝓞 F) := by
      simp [tN, N_u, unitEmbedding_apply, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
    rw [heq]; exact (integralAdeles (𝓞 F) F).algebraMap_mem _
  have hdiff_eq : (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] π₀ - 1 =
      (tN : 𝔸ᶠ[𝓞 F, F]) *
        ((((w⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
          (algebraMap F 𝔸ᶠ[𝓞 F, F] π₀ - (P.ϖ c : 𝔸ᶠ[𝓞 F, F])))) := by
    have hw_inv : ((w⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) =
        (((tN⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) := by
      simp [w, mul_inv_rev]
    rw [hw_inv, ← mul_assoc, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
      mul_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hdiff_int : (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] π₀ - 1 ∈
      integralAdeles (𝓞 F) F := by
    rw [hdiff_eq]; exact mul_mem htN_int hπ₀U
  have hπ₀_int : (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] π₀ ∈
      integralAdeles (𝓞 F) F := by
    simpa using add_mem hdiff_int (one_mem (integralAdeles (𝓞 F) F))
  have hπ₀_mem : π₀ ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) :=
    (algebraMap_mem_finiteAdelicIdeal_iff _ _).mp
      ((mem_finiteAdelicIdeal_iff (P.ϖ c) (P.toFractionalIdeal_ϖ c)).mpr hπ₀_int)
  refine ⟨π₀, hπ₀_mem, hπ₀_int, ?_⟩
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal (natIdeal_ne_bot hN_big),
    mem_finiteAdelicIdeal_iff tN htN]
  have heq : (((tN⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
      ((((⟨_, hπ₀_int⟩ - 1 : integralAdeles (𝓞 F) F) : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]))) =
      (((w⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
        (algebraMap F 𝔸ᶠ[𝓞 F, F] π₀ - (P.ϖ c : 𝔸ᶠ[𝓞 F, F]))) := by
    change (((tN⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
      ((((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] π₀ - 1)) = _
    rw [hdiff_eq, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rw [heq]; exact hπ₀U

/-- Approximates any integral finite adele by an element of `𝓞 F` modulo `(N_big)`. -/
theorem exists_int_approx_completedIdeal {N_big : ℕ} (hN_big : N_big ≠ 0)
    (x : integralAdeles (𝓞 F) F) :
    ∃ b₀ : 𝓞 F, algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) b₀ - x ∈
      completedIdeal F (natIdeal F hN_big).1 := by
  let N_u : Fˣ := Units.mk0 (N_big : F) (Nat.cast_ne_zero.mpr hN_big)
  let tN : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F N_u
  have htN : toFractionalIdeal tN = FractionalIdeal.mk0 F (natIdeal F hN_big) :=
    toFractionalIdeal_natUnit hN_big
  let U : Set 𝔸ᶠ[𝓞 F, F] :=
    (fun y : 𝔸ᶠ[𝓞 F, F] ↦ (((tN⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (y - (x : 𝔸ᶠ[𝓞 F, F])))) ⁻¹'
      (integralAdeles (𝓞 F) F : Set 𝔸ᶠ[𝓞 F, F])
  have hU_open : IsOpen U :=
    (isOpen_integralAdeles (𝓞 F) F).preimage
      (continuous_const.mul (continuous_id.sub continuous_const))
  obtain ⟨r, hrU⟩ := (denseRange_algebraMap (𝓞 F) F).exists_mem_open hU_open
    ⟨(x : 𝔸ᶠ[𝓞 F, F]), by simp [U, zero_mem]⟩
  have htN_int : (tN : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by
    have heq : (tN : 𝔸ᶠ[𝓞 F, F]) = algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (N_big : 𝓞 F) := by
      simp [tN, N_u, unitEmbedding_apply, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
    rw [heq]; exact (integralAdeles (𝓞 F) F).algebraMap_mem _
  have hdiff_int : algebraMap F 𝔸ᶠ[𝓞 F, F] r - (x : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by
    have hmul := mul_mem htN_int hrU
    rwa [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at hmul
  have hr_int : algebraMap F 𝔸ᶠ[𝓞 F, F] r ∈ integralAdeles (𝓞 F) F := by
    simpa using add_mem hdiff_int x.2
  have hr_one : r ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    change r ∈ ((1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)
    rw [← algebraMap_mem_finiteAdelicIdeal_iff]
    exact (mem_finiteAdelicIdeal_iff (1 : 𝔸ᶠ[𝓞 F, F]ˣ) (map_one _)).mpr (by simpa using hr_int)
  obtain ⟨b₀, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hr_one
  refine ⟨b₀, ?_⟩
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal (natIdeal_ne_bot hN_big),
    mem_finiteAdelicIdeal_iff tN htN]
  have heq : ((algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) b₀ - x : integralAdeles (𝓞 F) F) :
      𝔸ᶠ[𝓞 F, F]) = algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F b₀) - (x : 𝔸ᶠ[𝓞 F, F]) := by
    change algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] b₀ - (x : 𝔸ᶠ[𝓞 F, F]) = _
    rw [IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
  rw [heq]; exact hrU

/-- Lifts any `N_mat : Matrix (Fin 2) (Fin 2) (𝓞 F)` with `det ≡ 1 mod N` to
`g₁ ∈ SL₂(integralAdeles)` congruent to `N_mat mod N`. -/
theorem exists_adelic_sl2_lift {N : ℕ} (hN : N ≠ 0) (N_mat : Matrix (Fin 2) (Fin 2) (𝓞 F))
    (hdet : N_mat.det - 1 ∈ Ideal.span {(N : 𝓞 F)}) :
    ∃ g₁ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], g₁.det = 1 ∧
      ∃ hg₁_int : ∀ i j, (g₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F,
        ∀ i j, (⟨_, hg₁_int i j⟩ - algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (N_mat i j) :
          integralAdeles (𝓞 F) F) ∈ completedIdeal F (natIdeal F hN).1 := by
  have hdet_not (v : HeightOneSpectrum (𝓞 F)) (hNv : (N : 𝓞 F) ∈ v.asIdeal) :
      N_mat.det ∉ v.asIdeal := fun hmem ↦ by
    have hsub : N_mat.det - 1 ∈ v.asIdeal := (Ideal.span_singleton_le_iff_mem _ |>.mpr hNv) hdet
    have h1 : (1 : 𝓞 F) ∈ v.asIdeal := by simpa using Ideal.sub_mem _ hmem hsub
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  let locMat (v : HeightOneSpectrum (𝓞 F)) : Matrix (Fin 2) (Fin 2) (v.adicCompletionIntegers F) :=
    if hNv : (N : 𝓞 F) ∈ v.asIdeal then
      let u := ((v.isUnit_algebraMap_adicCompletionIntegers_iff (K := F) N_mat.det).mpr
        (hdet_not v hNv)).unit
      Matrix.diagonal ![((u⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F), 1] *
        N_mat.map (algebraMap (𝓞 F) (v.adicCompletionIntegers F))
    else 1
  have hloc_det (v : HeightOneSpectrum (𝓞 F)) : (locMat v).det = 1 := by
    dsimp only [locMat]
    split_ifs with hNv
    · rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
      rw [show (N_mat.map (algebraMap (𝓞 F) (v.adicCompletionIntegers F))).det =
          algebraMap (𝓞 F) (v.adicCompletionIntegers F) N_mat.det by simp [Matrix.det_fin_two]]
      exact Units.inv_mul _
    · exact Matrix.det_one
  have hloc_dvd (v : HeightOneSpectrum (𝓞 F)) (i j : Fin 2) :
      ∃ r : v.adicCompletionIntegers F,
        locMat v i j - algebraMap (𝓞 F) (v.adicCompletionIntegers F) (N_mat i j) =
          algebraMap (𝓞 F) (v.adicCompletionIntegers F) (N : 𝓞 F) * r := by
    dsimp only [locMat]
    split_ifs with hNv
    · obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hdet
      set u := ((v.isUnit_algebraMap_adicCompletionIntegers_iff (K := F) N_mat.det).mpr
        (hdet_not v hNv)).unit
      have hu_sub : ((u⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) - 1 =
          algebraMap (𝓞 F) (v.adicCompletionIntegers F) (N : 𝓞 F) *
            (-((u⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) *
              algebraMap (𝓞 F) (v.adicCompletionIntegers F) q) := by
        have h1 : ((u : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) - 1 =
            algebraMap (𝓞 F) (v.adicCompletionIntegers F) (N : 𝓞 F) *
              algebraMap (𝓞 F) (v.adicCompletionIntegers F) q := by
          change algebraMap (𝓞 F) (v.adicCompletionIntegers F) N_mat.det - 1 = _
          rw [← map_one (algebraMap (𝓞 F) (v.adicCompletionIntegers F)), ← map_sub, hq, map_mul]
        have h2 : ((u⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) - 1 =
            -((u⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) *
              (((u : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) - 1) := by
          rw [mul_sub, mul_one, neg_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]; ring
        rw [h2, h1]; ring
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · refine ⟨(-((u⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) *
            algebraMap (𝓞 F) (v.adicCompletionIntegers F) q) *
            algebraMap (𝓞 F) (v.adicCompletionIntegers F) (N_mat 0 j), ?_⟩
        simp only [Matrix.diagonal_mul, Matrix.cons_val_zero, Matrix.map_apply]
        rw [← sub_one_mul, hu_sub, mul_assoc]
      · refine ⟨0, ?_⟩
        simp only [Matrix.diagonal_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
          Matrix.map_apply, sub_self, mul_zero]
    · have huN := (v.isUnit_algebraMap_adicCompletionIntegers_iff (K := F) (N : 𝓞 F)).mpr hNv
      refine ⟨((huN.unit⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) *
          ((1 : Matrix (Fin 2) (Fin 2) (v.adicCompletionIntegers F)) i j -
            algebraMap (𝓞 F) (v.adicCompletionIntegers F) (N_mat i j)), ?_⟩
      rw [← mul_assoc]
      have hmul : algebraMap (𝓞 F) (v.adicCompletionIntegers F) (N : 𝓞 F) *
          ((huN.unit⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) = 1 :=
        Units.mul_inv huN.unit
      rw [hmul, one_mul]
  let E_int : Matrix (Fin 2) (Fin 2) (integralAdeles (𝓞 F) F) :=
    Matrix.of fun i j ↦
      ⟨⟨fun v ↦ (locMat v i j : v.adicCompletion F),
        Filter.Eventually.of_forall fun v ↦ (locMat v i j).2⟩,
       mem_integralAdeles.mpr fun v ↦ (locMat v i j).2⟩
  let E : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] := E_int.map (Subtype.val)
  have hE_det : E.det = 1 := by
    apply DFunLike.coe_injective; funext v
    have hdv := congrArg Subtype.val (hloc_det v)
    rw [Matrix.det_fin_two] at hdv
    rw [Matrix.det_fin_two, FiniteAdeleRing.sub_apply, FiniteAdeleRing.mul_apply,
      FiniteAdeleRing.mul_apply, FiniteAdeleRing.one_apply]
    change (locMat v 0 0 : v.adicCompletion F) * (locMat v 1 1 : v.adicCompletion F) -
        (locMat v 0 1 : v.adicCompletion F) * (locMat v 1 0 : v.adicCompletion F) = 1
    simpa using hdv
  let g₁ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
    Units.mk E E.adjugate
      (by rw [Matrix.mul_adjugate, hE_det, one_smul])
      (by rw [Matrix.adjugate_mul, hE_det, one_smul])
  have hg₁_det : g₁.det = 1 := Units.ext hE_det
  have hg₁_int (i j : Fin 2) : (g₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F :=
    (E_int i j).2
  refine ⟨g₁, hg₁_det, hg₁_int, fun i j ↦ ?_⟩
  let N_u : Fˣ := Units.mk0 (N : F) (Nat.cast_ne_zero.mpr hN)
  let tN : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F N_u
  have htN : toFractionalIdeal tN = FractionalIdeal.mk0 F (natIdeal F hN) :=
    toFractionalIdeal_natUnit hN
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal (natIdeal_ne_bot hN),
    mem_finiteAdelicIdeal_iff tN htN, mem_integralAdeles]
  intro v
  obtain ⟨r, hr⟩ := hloc_dvd v i j
  rw [FiniteAdeleRing.mul_apply]
  have hdiff_v : (((⟨_, hg₁_int i j⟩ - algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (N_mat i j) :
      integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) v) =
      algebraMap (𝓞 F) (v.adicCompletion F) (N : 𝓞 F) * (r : v.adicCompletion F) := by
    have h1 := congrArg Subtype.val hr
    change (locMat v i j : v.adicCompletion F) -
        algebraMap (𝓞 F) (v.adicCompletion F) (N_mat i j) = _
    exact h1
  have htN_v : (((tN⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) *
      algebraMap (𝓞 F) (v.adicCompletion F) (N : 𝓞 F) = 1 := by
    have h1 : (((tN⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (N : 𝓞 F)) = 1 := by
      have htN_val : (tN : 𝔸ᶠ[𝓞 F, F]) = algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (N : 𝓞 F) := by
        simp [tN, N_u, unitEmbedding_apply, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
      rw [← htN_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h2 := congrArg (fun z : 𝔸ᶠ[𝓞 F, F] ↦ z v) h1
    simpa [FiniteAdeleRing.mul_apply] using h2
  rw [hdiff_v, ← mul_assoc, htN_v, one_mul]
  exact r.2

end AdelicLift

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
