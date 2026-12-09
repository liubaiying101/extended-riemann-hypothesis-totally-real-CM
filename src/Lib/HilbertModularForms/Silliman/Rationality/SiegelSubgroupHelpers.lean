module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalEmbedding
import Mathlib.Data.Nat.Nth
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj

/-!
# Subgroup and Action Helpers for the Siegel Compactness / Cusp-Escape Dichotomy

Provides subsequence extraction (`exists_strictMono_const_of_finite`,
`exists_strictMono_tendsto_atTop_of_not_bddAbove`), half-space action formulas
(`upperRightHom_smul_re_im`, `diagGLF_unit_smul_im`), horizontal lattice reduction
(`exists_horz_shift_bounded`), and finite-index subgroup intersections with conjugates
of totally positive units and upper-triangular translations (`exists_conj_unit_subgp_finiteIndex`,
`exists_conj_horz_nat`).
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
  NumberField.InfinitePlace Topology UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open scoped Classical Matrix nonZeroDivisors NumberField Topology UpperHalfPlane

namespace Lib.HilbertModularForms.Silliman.Rationality

lemma exists_strictMono_const_of_finite {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ n, f (φ n) = a := by
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  have hinf : (f ⁻¹' {a}).Infinite := Set.infinite_coe_iff.mp ha
  refine ⟨a, Nat.nth (· ∈ f ⁻¹' {a}), Nat.nth_strictMono hinf, fun n ↦ ?_⟩
  exact Nat.nth_mem_of_infinite hinf n

private def unboundedSubseqAux {u : ℕ → ℝ} (hstep : ∀ (N : ℕ) (M : ℝ), ∃ k > N, M ≤ u k) :
    ℕ → ℕ
  | 0 => Classical.choose (hstep 0 0)
  | n + 1 => Classical.choose (hstep (unboundedSubseqAux hstep n) (n + 1 : ℕ))

lemma exists_strictMono_tendsto_atTop_of_not_bddAbove {u : ℕ → ℝ}
    (hu : ¬ BddAbove (Set.range u)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop atTop := by
  have hstep : ∀ (N : ℕ) (M : ℝ), ∃ k > N, M ≤ u k := fun N M ↦ by
    by_contra h
    push Not at h
    apply hu
    refine ⟨max M (∑ i ∈ Finset.range (N + 1), |u i|), ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ≤ N
    · exact (le_abs_self (u k)).trans
        ((Finset.single_le_sum (fun i _ ↦ abs_nonneg (u i))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_right _ _))
    · exact (h k (Nat.lt_of_not_ge hk)).le.trans (le_max_left _ _)
  let φ : ℕ → ℕ := unboundedSubseqAux hstep
  have hφ_gt (n : ℕ) : φ n < φ (n + 1) :=
    (Classical.choose_spec (hstep (φ n) (n + 1 : ℕ))).1
  have hφ_ge (n : ℕ) : (n : ℝ) ≤ u (φ n) := by
    cases n with
    | zero => simpa [φ, unboundedSubseqAux] using (Classical.choose_spec (hstep 0 0)).2
    | succ n =>
      simpa [φ, unboundedSubseqAux] using (Classical.choose_spec (hstep (φ n) (n + 1 : ℕ))).2
  refine ⟨φ, strictMono_nat_of_lt_succ hφ_gt, ?_⟩
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_ge b
  exact ⟨N, fun n hn ↦ hN.trans ((Nat.cast_le.mpr hn).trans (hφ_ge n))⟩

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma upperRightHom_smul_re_im (β : F) (z : HilbertHalfSpace F) (w : InfinitePlace F) :
    ((Matrix.GeneralLinearGroup.upperRightHom β • z) w).re = realEmb w β + (z w).re ∧
    ((Matrix.GeneralLinearGroup.upperRightHom β • z) w).im = (z w).im := by
  rw [upperRightHom_smul, addReal]
  have hcoe : (((realEmb w β +ᵥ z w : UpperHalfPlane) : ℂ)) = (realEmb w β : ℂ) + (z w : ℂ) :=
    UpperHalfPlane.coe_vadd (realEmb w β) (z w)
  constructor
  · change (((realEmb w β +ᵥ z w : UpperHalfPlane) : ℂ)).re = _
    rw [hcoe, Complex.add_re, Complex.ofReal_re]; rfl
  · change (((realEmb w β +ᵥ z w : UpperHalfPlane) : ℂ)).im = _
    rw [hcoe, Complex.add_im, Complex.ofReal_im, zero_add]; rfl

lemma diagGLF_unit_smul_im (u : (𝓞 F)ˣ)
    (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (z : HilbertHalfSpace F) (w : InfinitePlace F) :
    ((diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u) 1 • z) w).im =
      realEmb w ((u : 𝓞 F) : F) * (z w).im := by
  let α : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom u
  have hpos : 0 < realEmb w (α : F) :=
    (NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp hu)) w
      (IsTotallyReal.isReal w)
  rw [smul_apply, UpperHalfPlane.im_smul_eq_div_normSq]
  have hdiag : toGLReal w (diagGLF α 1) =
      TauCeti.diagGL ![Units.map (realEmb w).toMonoidHom α, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, diagGLF]
  have hdet : ((toGLReal w (diagGLF α 1)).det : ℝ) = realEmb w (α : F) := by
    rw [hdiag]; simp
  have hden : UpperHalfPlane.denom (toGLReal w (diagGLF α 1)) (z w) = 1 := by
    rw [hdiag]; simp [UpperHalfPlane.denom]
  rw [hdet, hden, Complex.normSq_one, div_one, abs_of_pos hpos]; rfl

lemma exists_horz_shift_bounded (Q : ℕ) (hQ : 0 < Q) :
    ∃ R_re : ℝ, ∀ y : InfinitePlace F → ℝ, ∃ a : 𝓞 F,
      ∀ w : InfinitePlace F, |realEmb w (((Q : 𝓞 F) * a : 𝓞 F) : F) + y w| ≤ R_re := by
  have hempty : ∀ w : {w : InfinitePlace F // w.IsComplex}, False :=
    fun w ↦ (InfinitePlace.not_isReal_iff_isComplex.mpr w.2) (IsTotallyReal.isReal w.1)
  let eR : (InfinitePlace F → ℝ) ≃ₗ[ℝ] NumberField.mixedEmbedding.mixedSpace F :=
    { toFun := fun f ↦ (fun w ↦ f w.1, 0), invFun := fun x w ↦ x.1 ⟨w, IsTotallyReal.isReal w⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Prod.ext rfl (funext fun w ↦ (hempty w).elim)
      map_add' := fun _ _ ↦ Prod.ext rfl (funext fun w ↦ (hempty w).elim)
      map_smul' := fun _ _ ↦ Prod.ext rfl (funext fun w ↦ (hempty w).elim) }
  let bF := (NumberField.mixedEmbedding.latticeBasis F).map eR.symm
  let R_re : ℝ := (Q : ℝ) * ∑ i, ∑ w : InfinitePlace F, |bF i w|
  refine ⟨R_re, fun y ↦ ?_⟩
  let c : _ → ℝ := fun i ↦ bF.repr y i
  let k : _ → ℤ := fun i ↦ -⌊c i / (Q : ℝ)⌋
  have hmem_lat : eR (∑ i, k i • bF i) ∈
      Submodule.span ℤ (Set.range (NumberField.mixedEmbedding.latticeBasis F)) := by
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_zsmul]
    exact Submodule.smul_mem _ (k i) (Submodule.subset_span ⟨i, by simp [bF]⟩)
  obtain ⟨a, ha⟩ := (NumberField.mixedEmbedding.mem_span_latticeBasis F).mp hmem_lat
  have ha_w (w : InfinitePlace F) : realEmb w (a : F) = (∑ i, k i • bF i) w := by
    have h1 := congrArg eR.symm ha
    rw [eR.symm_apply_apply] at h1
    have h2 := congrFun h1 w
    simpa [eR, realEmb, NumberField.mixedEmbedding.mixedEmbedding_apply_isReal] using h2
  refine ⟨a, fun w ↦ ?_⟩
  have hy_eq : y w = ∑ i, c i * bF i w := by
    have hrepr := bF.sum_repr y
    simpa [c, Finset.sum_apply, smul_eq_mul] using (congrFun hrepr w).symm
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hsum : realEmb w (((Q : 𝓞 F) * a : 𝓞 F) : F) + y w =
      ∑ i, ((Q : ℝ) * (k i : ℝ) + c i) * bF i w := by
    push_cast
    rw [map_mul, map_natCast, ha_w w, hy_eq, Finset.sum_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, zsmul_eq_mul]; ring
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |((Q : ℝ) * (k i : ℝ) + c i) * bF i w|
      = ∑ i, |(Q : ℝ) * (k i : ℝ) + c i| * |bF i w| := by simp_rw [abs_mul]
    _ ≤ ∑ i, (Q : ℝ) * |bF i w| := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hfl1 : (⌊c i / (Q : ℝ)⌋ : ℝ) ≤ c i / (Q : ℝ) := Int.floor_le _
        have hfl2 : c i / (Q : ℝ) < (⌊c i / (Q : ℝ)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        have h1 : 0 ≤ (Q : ℝ) * (k i : ℝ) + c i := by
          have := mul_le_mul_of_nonneg_left hfl1 hQpos.le
          rw [mul_div_cancel₀ _ hQpos.ne'] at this
          simp only [k, Int.cast_neg]; linarith
        have h2 : (Q : ℝ) * (k i : ℝ) + c i ≤ (Q : ℝ) := by
          have := mul_lt_mul_of_pos_left hfl2 hQpos
          rw [mul_div_cancel₀ _ hQpos.ne'] at this
          simp only [k, Int.cast_neg]; linarith
        rw [abs_of_nonneg h1]; exact h2
    _ = (Q : ℝ) * ∑ i, |bF i w| := (Finset.mul_sum _ _ _).symm
    _ ≤ R_re := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦
          Finset.single_le_sum (fun v _ ↦ abs_nonneg (bF i v)) (Finset.mem_univ w)) hQpos.le

omit [NumberField.IsTotallyReal F] in
lemma inv_mem_GL2Plus {δ : GL (Fin 2) F} (hδ : δ ∈ GL2Plus F) : δ⁻¹ ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff] at hδ ⊢
  rw [map_inv, Units.val_inv_eq_inv_val]
  exact NumberField.isTotallyPositive_iff.mpr fun w hw ↦ by
    rw [map_inv₀]; exact inv_pos.mpr (NumberField.isTotallyPositive_iff.mp hδ w hw)

omit [NumberField.IsTotallyReal F] in
lemma exists_conj_unit_subgp_finiteIndex (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) {Γ₀ : Subgroup (GL (Fin 2) F)}
    (_hΓ₀_le : Γ₀ ≤ GammaPrincipal P 𝔪 c)
    [hΓ₀_fi : (Γ₀.subgroupOf (GammaPrincipal P 𝔪 c)).FiniteIndex]
    {δ : GL (Fin 2) F} (hδ : δ ∈ GL2Plus F) :
    ∃ U : Subgroup (NumberField.totallyPositiveIntegerUnits (K := F)),
      U.FiniteIndex ∧
      ∀ u ∈ U, δ⁻¹ * diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u.1) 1 * δ ∈ Γ₀ := by
  have h𝔪0 : 𝔪.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
  let h_ad : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := diagEmb δ * componentRep P c
  obtain ⟨M, hM0, hconj⟩ := exists_map_conj_principalLevel_le F h_ad h𝔪0
  have : Finite (𝓞 F ⧸ M) := Ideal.finiteQuotientOfFreeOfNeBot M hM0
  let qHom : (NumberField.totallyPositiveIntegerUnits (K := F)) →* (𝓞 F ⧸ M)ˣ :=
    (Units.map (Ideal.Quotient.mk M).toMonoidHom).comp (Subgroup.subtype _)
  have : qHom.ker.FiniteIndex := Subgroup.finiteIndex_ker qHom
  have hker_mem : ∀ u : qHom.ker,
      δ⁻¹ * diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u.1.1) 1 * δ ∈
        GammaPrincipal P 𝔪 c := fun u ↦ by
    let α : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom u.1.1
    let g : GL (Fin 2) F := diagGLF α 1
    have hg_pos : g ∈ GL2Plus F := by
      rw [mem_GL2Plus_iff, show (g.det : F) = (u.1.1 : 𝓞 F) by simp [g, diagGLF, TauCeti.det_diagGL, α]]
      exact NumberField.mem_totallyPositiveIntegerUnits.mp u.1.2
    have hu_sub : (u.1.1 : 𝓞 F) - 1 ∈ M := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
      exact Units.ext_iff.mp (MonoidHom.mem_ker.mp u.2)
    have had_mem (x : 𝓞 F) : algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F x) ∈ integralAdeles (𝓞 F) F := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
      exact (integralAdeles (𝓞 F) F).algebraMap_mem x
    have hg_M : diagEmb g ∈ principalLevel F (Fin 2) M := by
      rw [mem_principalLevel_iff]
      have h_int (i j) : (diagEmb g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
        fin_cases i <;> fin_cases j <;> dsimp
        · exact (show (diagEmb g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
              algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F (u.1.1 : 𝓞 F)) by
            simp [g, diagEmb, diagGLF, α]) ▸ had_mem u.1.1
        · simp [g, diagEmb, diagGLF, zero_mem]
        · simp [g, diagEmb, diagGLF, zero_mem]
        · simp [g, diagEmb, diagGLF, one_mem]
      have hg_inv_eq : g⁻¹ = diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u.1.1⁻¹) 1 := by
        refine (eq_inv_of_mul_eq_one_left ?_).symm
        apply Units.ext; ext a b; fin_cases a <;> fin_cases b <;>
          simp [g, diagGLF, α, Matrix.mul_apply, Fin.sum_univ_two]
      have h_inv (i j) : ((diagEmb g)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]).val i j ∈ integralAdeles (𝓞 F) F := by
        rw [← map_inv, hg_inv_eq]; fin_cases i <;> fin_cases j <;> dsimp
        · exact (show ((diagEmb (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u.1.1⁻¹) 1) :
              Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) =
              algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F ((u.1.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F)) by
            simp [diagEmb, diagGLF]) ▸ had_mem _
        · simp [diagEmb, diagGLF, zero_mem]
        · simp [diagEmb, diagGLF, zero_mem]
        · simp [diagEmb, diagGLF, one_mem]
      refine ⟨h_int, h_inv, fun i j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> dsimp
      · change (⟨(diagEmb g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0, h_int 0 0⟩ :
            integralAdeles (𝓞 F) F) - 1 ∈ completedIdeal F M
        rw [show (⟨(diagEmb g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0, h_int 0 0⟩ :
              integralAdeles (𝓞 F) F) - 1 = algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) ((u.1.1 : 𝓞 F) - 1) by
          apply Subtype.ext
          change (diagEmb g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 - 1 = _
          rw [show (diagEmb g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
              algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F (u.1.1 : 𝓞 F)) by simp [g, diagEmb, diagGLF, α],
            ← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F], map_sub, map_one]; rfl]
        exact algebraMap_mem_completedIdeal (K := F) hu_sub
      · have h0 : (⟨(diagEmb g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1, h_int 0 1⟩ :
            integralAdeles (𝓞 F) F) = 0 := Subtype.ext (by simp [g, diagEmb, diagGLF])
        change _ - 0 ∈ _; simp [h0]
      · have h0 : (⟨(diagEmb g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0, h_int 1 0⟩ :
            integralAdeles (𝓞 F) F) = 0 := Subtype.ext (by simp [g, diagEmb, diagGLF])
        change _ - 0 ∈ _; simp [h0]
      · have h1 : (⟨(diagEmb g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1, h_int 1 1⟩ :
            integralAdeles (𝓞 F) F) = 1 := Subtype.ext (by simp [g, diagEmb, diagGLF])
        change _ - 1 ∈ _; simp [h1]
    refine ⟨mul_mem (mul_mem (inv_mem_GL2Plus hδ) hg_pos) hδ,
      h_ad⁻¹ * diagEmb g * h_ad, hconj ⟨diagEmb g, hg_M, rfl⟩, ?_⟩
    change componentRep P c * (h_ad⁻¹ * diagEmb g * h_ad) * (componentRep P c)⁻¹ = _
    simp [h_ad, g, α, map_mul, map_inv, mul_assoc]
  let conjHom : qHom.ker →* GammaPrincipal P 𝔪 c :=
    { toFun := fun u ↦ ⟨δ⁻¹ * diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u.1.1) 1 * δ, hker_mem u⟩
      map_one' := Subtype.ext <| by
        have h1 : diagGLF (1 : Fˣ) 1 = 1 := by
          apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [diagGLF]
        simp [h1]
      map_mul' := fun u₁ u₂ ↦ Subtype.ext <| by
        have hm : diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u₁.1.1 * u₂.1.1)) 1 =
            diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u₁.1.1) 1 *
              diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u₂.1.1) 1 := by
          apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
            simp [diagGLF, Matrix.mul_apply, Fin.sum_univ_two]
        change δ⁻¹ * diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u₁.1.1 * u₂.1.1)) 1 * δ =
          (δ⁻¹ * _ * δ) * (δ⁻¹ * _ * δ)
        rw [hm]; group }
  let K_sub : Subgroup qHom.ker := (Γ₀.subgroupOf (GammaPrincipal P 𝔪 c)).comap conjHom
  have : K_sub.FiniteIndex := inferInstance
  let U : Subgroup (NumberField.totallyPositiveIntegerUnits (K := F)) := K_sub.map qHom.ker.subtype
  have hU_fi : U.FiniteIndex := by
    have hU_le : U ≤ qHom.ker := fun _ ⟨u', _, hu'⟩ ↦ hu' ▸ u'.2
    have hrel : U.relIndex qHom.ker = K_sub.index := by
      rw [Subgroup.relIndex, show U.subgroupOf qHom.ker = K_sub by ext u; simp [U, Subgroup.mem_subgroupOf]]
    have hU_idx : U.index = K_sub.index * qHom.ker.index := by
      rw [← hrel, Subgroup.relIndex_mul_index hU_le]
    exact ⟨by rw [hU_idx]; exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  refine ⟨U, hU_fi, fun u hu ↦ ?_⟩
  rcases hu with ⟨u', hu', rfl⟩; exact hu'

omit [NumberField.IsTotallyReal F] in
lemma exists_conj_horz_nat (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) {Γ₀ : Subgroup (GL (Fin 2) F)}
    (_hΓ₀_le : Γ₀ ≤ GammaPrincipal P 𝔪 c)
    [hΓ₀_fi : (Γ₀.subgroupOf (GammaPrincipal P 𝔪 c)).FiniteIndex]
    {δ : GL (Fin 2) F} (hδ : δ ∈ GL2Plus F) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ a : 𝓞 F,
      δ⁻¹ * Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) F ((Q : 𝓞 F) * a)) * δ ∈ Γ₀ := by
  have h𝔪0 : 𝔪.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
  let h_ad : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := diagEmb δ * componentRep P c
  obtain ⟨M, hM0, hconj⟩ := exists_map_conj_principalLevel_le F h_ad h𝔪0
  let N_M : ℕ := Ideal.absNorm M
  have hNM_pos : 0 < N_M := Nat.pos_of_ne_zero fun h0 ↦ hM0 (Ideal.absNorm_eq_zero_iff.mp h0)
  have hNM_mem : (N_M : 𝓞 F) ∈ M := Ideal.absNorm_mem M
  have hadd_mem (a : 𝓞 F) :
      δ⁻¹ * Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) F ((N_M : 𝓞 F) * a)) * δ ∈
        GammaPrincipal P 𝔪 c := by
    let g := Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) F ((N_M : 𝓞 F) * a))
    have hg_pos : g ∈ GL2Plus F := by
      rw [mem_GL2Plus_iff, show (g.det : F) = 1 by
        simp [g, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]]
      exact NumberField.isTotallyPositive_one
    have hg_M : diagEmb g ∈ principalLevel F (Fin 2) M := by
      have heq : diagEmb g =
          Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] ((N_M : 𝓞 F) * a)) := by
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
          simp [g, diagEmb, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
      exact heq ▸ (upperRightHom_algebraMap_mem_principalLevel_iff hM0).mpr (M.mul_mem_right a hNM_mem)
    refine ⟨mul_mem (mul_mem (inv_mem_GL2Plus hδ) hg_pos) hδ,
      h_ad⁻¹ * diagEmb g * h_ad, hconj ⟨diagEmb g, hg_M, rfl⟩, ?_⟩
    change componentRep P c * (h_ad⁻¹ * diagEmb g * h_ad) * (componentRep P c)⁻¹ = _
    simp [h_ad, g, map_mul, map_inv, mul_assoc]
  let idx : ℕ := (Γ₀.subgroupOf (GammaPrincipal P 𝔪 c)).index
  have hcard_fin : Finite (GammaPrincipal P 𝔪 c ⧸ Γ₀.subgroupOf (GammaPrincipal P 𝔪 c)) :=
    Subgroup.finite_quotient_of_finiteIndex
  refine ⟨idx.factorial * N_M, Nat.mul_pos (Nat.factorial_pos idx) hNM_pos, fun a ↦ ?_⟩
  let g_a : GammaPrincipal P 𝔪 c :=
    ⟨δ⁻¹ * Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) F ((N_M : 𝓞 F) * a)) * δ,
      hadd_mem a⟩
  have hpow_mem : g_a ^ idx.factorial ∈ Γ₀.subgroupOf (GammaPrincipal P 𝔪 c) := by
    let Q_set := GammaPrincipal P 𝔪 c ⧸ Γ₀.subgroupOf (GammaPrincipal P 𝔪 c)
    let act : GammaPrincipal P 𝔪 c →* Equiv.Perm Q_set :=
      MulAction.toPermHom (GammaPrincipal P 𝔪 c) Q_set
    have : Finite Q_set := hcard_fin
    let : Fintype Q_set := Fintype.ofFinite Q_set
    have hcard_eq : Fintype.card Q_set = idx := (Nat.card_eq_fintype_card).symm
    have hord_dvd : orderOf (act g_a) ∣ idx.factorial := by
      have h1 : orderOf (act g_a) ∣ Fintype.card (Equiv.Perm Q_set) := orderOf_dvd_card
      rwa [Fintype.card_perm, hcard_eq] at h1
    have hpow_one : act (g_a ^ idx.factorial) = 1 := by
      rw [map_pow, orderOf_dvd_iff_pow_eq_one.mp hord_dvd]
    have hfix := Equiv.Perm.ext_iff.mp hpow_one (QuotientGroup.mk 1 : Q_set)
    change (g_a ^ idx.factorial • (QuotientGroup.mk 1 : Q_set)) = QuotientGroup.mk 1 at hfix
    have hsmul : (g_a ^ idx.factorial • (QuotientGroup.mk 1 : Q_set)) =
        QuotientGroup.mk (g_a ^ idx.factorial) := by
      change QuotientGroup.mk (g_a ^ idx.factorial * 1) = _; rw [mul_one]
    rw [hsmul] at hfix
    simpa using QuotientGroup.eq.mp hfix.symm
  have hmul_ur (x y : F) : Matrix.GeneralLinearGroup.upperRightHom x *
      Matrix.GeneralLinearGroup.upperRightHom y =
      Matrix.GeneralLinearGroup.upperRightHom (x + y) := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  have hconj_pow : ∀ k : ℕ, (g_a ^ k).1 =
      δ⁻¹ * Matrix.GeneralLinearGroup.upperRightHom
        (algebraMap (𝓞 F) F (((k : ℕ) : 𝓞 F) * ((N_M : 𝓞 F) * a))) * δ := fun k ↦ by
    induction k with
    | zero =>
      have h0 : Matrix.GeneralLinearGroup.upperRightHom (0 : F) = 1 := by
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
      simp [h0]
    | succ k ih =>
      rw [pow_succ, Subgroup.coe_mul, ih]
      change (δ⁻¹ * Matrix.GeneralLinearGroup.upperRightHom _ * δ) *
          (δ⁻¹ * Matrix.GeneralLinearGroup.upperRightHom _ * δ) = _
      have h1 : (δ⁻¹ * Matrix.GeneralLinearGroup.upperRightHom
            (algebraMap (𝓞 F) F (((k : ℕ) : 𝓞 F) * ((N_M : 𝓞 F) * a))) * δ) *
          (δ⁻¹ * Matrix.GeneralLinearGroup.upperRightHom
            (algebraMap (𝓞 F) F ((N_M : 𝓞 F) * a)) * δ) =
          δ⁻¹ * (Matrix.GeneralLinearGroup.upperRightHom
            (algebraMap (𝓞 F) F (((k : ℕ) : 𝓞 F) * ((N_M : 𝓞 F) * a))) *
            Matrix.GeneralLinearGroup.upperRightHom
              (algebraMap (𝓞 F) F ((N_M : 𝓞 F) * a))) * δ := by group
      rw [h1, hmul_ur, ← map_add]
      congr 3; push_cast; ring
  have hpow_eq : (g_a ^ idx.factorial).1 =
      δ⁻¹ * Matrix.GeneralLinearGroup.upperRightHom
        (algebraMap (𝓞 F) F (((idx.factorial * N_M : ℕ) : 𝓞 F) * a)) * δ := by
    simpa [Nat.cast_mul, mul_assoc] using hconj_pow idx.factorial
  exact hpow_eq ▸ hpow_mem

end Lib.HilbertModularForms.Silliman.Rationality
