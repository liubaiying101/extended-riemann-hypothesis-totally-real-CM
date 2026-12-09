module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
import Lib.HilbertGalois.BaseChange.GenEigenspaceTrace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.Tactic.TypeStar

/-!
# Simultaneous generalized eigenspace decomposition & twisted trace vanishing

Pure linear-algebra helpers extending `GenEigenspaceTrace`:
* `exists_finset_iInf_eq`: finite stabilization of an arbitrary intersection of submodules;
* `mem_maxGenEigenspace_aeval`, `mem_maxGenEigenspace_mul`, `mem_maxGenEigenspace_list_prod`:
  closure of generalized eigenspaces under polynomials and commuting products;
* `exists_poly_common_maxGenEigenspace`: one polynomial projecting a finite family of spaces;
* `exists_finset_maxGenEigenspace_decomp`, `trace_comp_eq_zero_of_perm`: joint generalized
  eigenspace decomposition and vanishing of `Tr(I ∘ A)` when `I` permutes the family;
* `map_mul_list_prod_aeval_eq_zero`: lifting monomial identities on a `Nodup` list to polynomials.
-/

@[expose] public section

noncomputable section

open Module Polynomial

namespace Lib.HilbertGalois.BaseChange

section LinAlg

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Every intersection of submodules of a finite-dimensional `ℂ`-space is realized by a finite
subfamily. -/
theorem exists_finset_iInf_eq [FiniteDimensional ℂ V] {κ : Type*} (M : κ → Submodule ℂ V) :
    ∃ s : Finset κ, (⨅ i ∈ s, M i) = ⨅ i, M i := by
  classical
  let P (n : ℕ) : Prop := ∃ s : Finset κ, Module.finrank ℂ ↥(⨅ i ∈ s, M i : Submodule ℂ V) = n
  have hP : ∃ n, P n := ⟨_, ∅, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec hP
  refine ⟨s, le_antisymm ?_ (le_iInf fun i ↦ le_iInf fun _ ↦ iInf_le M i)⟩
  refine le_iInf fun j ↦ ?_
  have hle : (⨅ i ∈ insert j s, M i) ≤ ⨅ i ∈ s, M i :=
    le_iInf fun i ↦ le_iInf fun hi ↦ iInf₂_le i (Finset.mem_insert_of_mem hi)
  have hfin : Module.finrank ℂ ↥(⨅ i ∈ s, M i : Submodule ℂ V) ≤
      Module.finrank ℂ ↥(⨅ i ∈ insert j s, M i : Submodule ℂ V) :=
    hs.symm ▸ Nat.find_min' hP ⟨insert j s, rfl⟩
  have heq : (⨅ i ∈ insert j s, M i) = ⨅ i ∈ s, M i :=
    Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) hfin)
  rw [← heq]
  exact iInf₂_le j (Finset.mem_insert_self j s)

/-- A vector in the `c`-generalized eigenspace of `X` lies in the `p(c)`-generalized eigenspace
of `p(X)`. -/
theorem mem_maxGenEigenspace_aeval {X : Module.End ℂ V} {c : ℂ} {v : V}
    (hv : v ∈ X.maxGenEigenspace c) (p : ℂ[X]) :
    v ∈ (aeval X p).maxGenEigenspace (p.eval c) := by
  rw [Module.End.mem_maxGenEigenspace] at hv ⊢
  obtain ⟨n, hn⟩ := hv
  refine ⟨n, ?_⟩
  have hdvd : (Polynomial.X - C c) ∣ (p - C (p.eval c)) :=
    Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot])
  obtain ⟨q, hq⟩ := hdvd
  have hsub : aeval X p - p.eval c • (1 : Module.End ℂ V) =
      (X - c • (1 : Module.End ℂ V)) * aeval X q := by
    have h1 : aeval X (p - C (p.eval c)) = aeval X p - p.eval c • (1 : Module.End ℂ V) := by
      simp [Algebra.algebraMap_eq_smul_one]
    have h2 : aeval X (Polynomial.X - C c) = X - c • (1 : Module.End ℂ V) := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [← h1, hq, map_mul, h2]
  have hcomm : Commute (X - c • (1 : Module.End ℂ V)) (aeval X q) := by
    change (X - c • 1) * aeval X q = aeval X q * (X - c • 1)
    calc (X - c • (1 : Module.End ℂ V)) * aeval X q
        = aeval X ((Polynomial.X - C c) * q) := by simp [Algebra.algebraMap_eq_smul_one]
      _ = aeval X (q * (Polynomial.X - C c)) := by rw [mul_comm]
      _ = aeval X q * (X - c • (1 : Module.End ℂ V)) := by simp [Algebra.algebraMap_eq_smul_one]
  rw [hsub, hcomm.mul_pow, (hcomm.pow_pow n n).eq, mul_apply_eq_comp, hn, map_zero]

/-- For commuting endomorphisms `X, Y`, the intersection of their `a`- and `b`-generalized
eigenspaces lies in the `(a * b)`-generalized eigenspace of `X * Y`. -/
theorem mem_maxGenEigenspace_mul {X Y : Module.End ℂ V} (hcomm : Commute X Y) {a b : ℂ} {v : V}
    (hX : v ∈ X.maxGenEigenspace a) (hY : v ∈ Y.maxGenEigenspace b) :
    v ∈ (X * Y).maxGenEigenspace (a * b) := by
  rw [Module.End.mem_maxGenEigenspace] at hX hY ⊢
  obtain ⟨m, hm⟩ := hX
  obtain ⟨n, hn⟩ := hY
  refine ⟨m + n, ?_⟩
  let U : Module.End ℂ V := X - a • 1
  let W : Module.End ℂ V := Y - b • 1
  have hXY : X * Y - (a * b) • (1 : Module.End ℂ V) = U * Y + a • W := by
    ext x
    simp [U, W, smul_sub, sub_mul, mul_smul]
  have hUY : Commute U Y := hcomm.sub_left (Algebra.commute_algebraMap_left a Y)
  have hUW : Commute U W :=
    (hcomm.sub_left (Algebra.commute_algebraMap_left a Y)).sub_right
      (Algebra.commute_algebraMap_right b _)
  have hYW : Commute Y W := (Commute.refl Y).sub_right (Algebra.commute_algebraMap_right b Y)
  have hUY_W : Commute (U * Y) (a • W) := (hUW.mul_left hYW).smul_right a
  rw [hXY, hUY_W.add_pow', LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun ⟨i, j⟩ hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [LinearMap.smul_apply]
  suffices (((U * Y) ^ i) * ((a • W) ^ j)) v = 0 by rw [this, smul_zero]
  obtain hi | hj : m ≤ i ∨ n ≤ j := by lia
  · rw [(hUY_W.pow_pow i j).eq, mul_apply_eq_comp, hUY.mul_pow, (hUY.pow_pow i i).eq,
      mul_apply_eq_comp, Module.End.pow_map_zero_of_le hi hm, map_zero, map_zero]
  · rw [mul_apply_eq_comp, smul_pow, LinearMap.smul_apply,
      Module.End.pow_map_zero_of_le hj hn, smul_zero, map_zero]

/-- List-product version of `mem_maxGenEigenspace_mul` for pairwise commuting endomorphisms. -/
theorem mem_maxGenEigenspace_list_prod (L : List (Module.End ℂ V × ℂ))
    (hcomm : ∀ p ∈ L, ∀ q ∈ L, Commute p.1 q.1) {v : V}
    (hv : ∀ p ∈ L, v ∈ p.1.maxGenEigenspace p.2) :
    v ∈ (L.map Prod.fst).prod.maxGenEigenspace (L.map Prod.snd).prod := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Module.End.mem_maxGenEigenspace]
    exact ⟨1, by simp⟩
  | cons p L ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mem_maxGenEigenspace_mul ?_ (hv p List.mem_cons_self)
      (ih (fun q hq r hr ↦ hcomm q (List.mem_cons_of_mem p hq) r (List.mem_cons_of_mem p hr))
        (fun q hq ↦ hv q (List.mem_cons_of_mem p hq)))
    exact Commute.list_prod_right _ _ fun X hX ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hX
      exact hcomm p List.mem_cons_self q (List.mem_cons_of_mem p hq)

/-- For finitely many endomorphisms `A i` on finite-dimensional `ℂ`-spaces `W i` and a scalar `c`,
one polynomial `g` with `g(c) ≠ 0` simultaneously projects every `W i` into
`(A i).maxGenEigenspace c`. -/
theorem exists_poly_common_maxGenEigenspace {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] [∀ i, FiniteDimensional ℂ (W i)]
    (A : ∀ i, Module.End ℂ (W i)) (c : ℂ) :
    ∃ g : ℂ[X], g.eval c ≠ 0 ∧
      ∀ (i : ι) (v : W i), aeval (A i) g v ∈ (A i).maxGenEigenspace c := by
  classical
  choose g hg_eval hg_mem using fun i ↦ exists_poly_range_le_maxGenEigenspace (A i) c
  refine ⟨∏ i : ι, g i, ?_, fun i v ↦ ?_⟩
  · rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hg_eval i
  · have hprod : (∏ j : ι, g j) = (∏ j ∈ Finset.univ.erase i, g j) * g i := by
      rw [mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    rw [hprod, map_mul, mul_apply_eq_comp]
    have hcomm : Commute (A i) (aeval (A i) (∏ j ∈ Finset.univ.erase i, g j)) := by
      change A i * aeval (A i) _ = aeval (A i) _ * A i
      calc A i * aeval (A i) (∏ j ∈ Finset.univ.erase i, g j)
          = aeval (A i) (Polynomial.X * ∏ j ∈ Finset.univ.erase i, g j) := by simp
        _ = aeval (A i) ((∏ j ∈ Finset.univ.erase i, g j) * Polynomial.X) := by rw [mul_comm]
        _ = aeval (A i) (∏ j ∈ Finset.univ.erase i, g j) * A i := by simp
    exact Module.End.mapsTo_maxGenEigenspace_of_comm hcomm c (hg_mem i v)

/-- A pairwise commuting family `X` on a finite-dimensional `ℂ`-space decomposes `V` into finitely
many nonzero, independent simultaneous generalized eigenspaces. -/
theorem exists_finset_maxGenEigenspace_decomp [FiniteDimensional ℂ V] {κ : Type*}
    (X : κ → Module.End ℂ V) (hX : ∀ i j, Commute (X i) (X j)) :
    ∃ S : Finset (κ → ℂ),
      (∀ χ : κ → ℂ, χ ∈ S ↔ (⨅ i, (X i).maxGenEigenspace (χ i)) ≠ ⊥) ∧
      iSupIndep (fun χ : S ↦ ⨅ i, (X i).maxGenEigenspace (χ.1 i)) ∧
      (⨆ χ : S, ⨅ i, (X i).maxGenEigenspace (χ.1 i)) = ⊤ := by
  classical
  let E : (κ → ℂ) → Submodule ℂ V := fun χ ↦ ⨅ i, (X i).maxGenEigenspace (χ i)
  have h_indep : iSupIndep E :=
    Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo X
      (fun i j _ ↦ Module.End.mapsTo_maxGenEigenspace_of_comm (hX j i) _)
  have h_top : ⨆ χ, E χ = ⊤ :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute X
      (fun i j _ ↦ hX i j) (fun i ↦ Module.End.iSup_maxGenEigenspace_eq_top (X i))
  have hInt : DirectSum.IsInternal E :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top h_indep h_top
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hInt
  let b := Module.finBasis ℂ V
  let S' : Finset (κ → ℂ) := Finset.univ.biUnion fun k ↦ (e.symm (b k)).support
  have hS'_top : (⨆ χ ∈ S', E χ) = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hbk : b k = DirectSum.coeLinearMap E (e.symm (b k)) := (e.apply_symm_apply (b k)).symm
    rw [hbk, DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
    refine Submodule.sum_mem _ fun χ hχ ↦ ?_
    exact Submodule.mem_iSup_of_mem χ <| Submodule.mem_iSup_of_mem
      (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hχ⟩) (e.symm (b k) χ).2
  have hmem_S' : ∀ χ, E χ ≠ ⊥ → χ ∈ S' := by
    intro χ hne
    by_contra hnot
    have hdisj : Disjoint (E χ) (⨆ χ' ∈ S', E χ') := h_indep.disjoint_biSup hnot
    rw [hS'_top, disjoint_top] at hdisj
    exact hne hdisj
  let S : Finset (κ → ℂ) := S'.filter (fun χ ↦ E χ ≠ ⊥)
  refine ⟨S, ?_, h_indep.comp Subtype.coe_injective, ?_⟩
  · intro χ
    simp only [S, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hmem_S' χ h, h⟩⟩
  · rw [eq_top_iff, ← hS'_top]
    refine iSup₂_le fun χ hχ ↦ ?_
    by_cases hbot : E χ = ⊥
    · simp [hbot]
    · exact le_iSup (fun χ : S ↦ E χ.1) ⟨χ, Finset.mem_filter.mpr ⟨hχ, hbot⟩⟩

/-- If `I` permutes `X` by `π` (`I ∘ X i = X (π i) ∘ I`) and `A` commutes with every `X i` and
annihilates every `π`-invariant simultaneous generalized eigenspace, then `Tr(I ∘ A) = 0`. -/
theorem trace_comp_eq_zero_of_perm [FiniteDimensional ℂ V] {κ : Type*} (X : κ → Module.End ℂ V)
    (S : Finset (κ → ℂ))
    (hS_mem : ∀ χ : κ → ℂ, χ ∈ S ↔ (⨅ i, (X i).maxGenEigenspace (χ i)) ≠ ⊥)
    (hS_indep : iSupIndep (fun χ : S ↦ ⨅ i, (X i).maxGenEigenspace (χ.1 i)))
    (hS_top : (⨆ χ : S, ⨅ i, (X i).maxGenEigenspace (χ.1 i)) = ⊤)
    (π : κ ≃ κ) (I A : Module.End ℂ V)
    (hI : ∀ i, I ∘ₗ X i = X (π i) ∘ₗ I)
    (hA_comm : ∀ i, Commute A (X i))
    (hA_fix : ∀ χ ∈ S, (∀ i, χ (π i) = χ i) →
      ∀ v ∈ ⨅ i, (X i).maxGenEigenspace (χ i), A v = 0) :
    LinearMap.trace ℂ V (I ∘ₗ A) = 0 := by
  classical
  let E : S → Submodule ℂ V := fun χ ↦ ⨅ i, (X i).maxGenEigenspace (χ.1 i)
  have hInt : DirectSum.IsInternal E :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hS_indep hS_top
  let bχ : ∀ χ : S, Basis (Fin (Module.finrank ℂ (E χ))) ℂ (E χ) :=
    fun χ ↦ Module.finBasis ℂ (E χ)
  let B := hInt.collectedBasis bχ
  rw [LinearMap.trace_eq_matrix_trace ℂ B (I ∘ₗ A), Matrix.trace]
  refine Finset.sum_eq_zero fun ⟨χ, j⟩ _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hv_mem : B ⟨χ, j⟩ ∈ E χ := hInt.collectedBasis_mem bχ ⟨χ, j⟩
  by_cases hfix : ∀ i, χ.1 (π i) = χ.1 i
  · simp [hA_fix χ.1 χ.2 hfix (B ⟨χ, j⟩) hv_mem]
  · let χ' : κ → ℂ := fun i ↦ χ.1 (π⁻¹ i)
    have hne : χ' ≠ χ.1 := by
      intro heq
      apply hfix
      intro i
      simpa [χ'] using (congr_fun heq (π i)).symm
    have hAv : A (B ⟨χ, j⟩) ∈ E χ := by
      rw [Submodule.mem_iInf] at hv_mem ⊢
      intro i
      exact Module.End.mapsTo_maxGenEigenspace_of_comm (hA_comm i).symm (χ.1 i) (hv_mem i)
    have hIAv : (I ∘ₗ A) (B ⟨χ, j⟩) ∈ ⨅ i, (X i).maxGenEigenspace (χ' i) := by
      rw [Submodule.mem_iInf] at hAv ⊢
      intro i
      have hI' : (X i).comp I = I.comp (X (π⁻¹ i)) := by
        simpa using (hI (π⁻¹ i)).symm
      exact Module.End.mapsTo_genEigenspace_of_comp I hI' (χ.1 (π⁻¹ i)) ⊤ (hAv (π⁻¹ i))
    by_cases hbot : (⨅ i, (X i).maxGenEigenspace (χ' i)) = ⊥
    · rw [hbot, Submodule.mem_bot] at hIAv
      simp [hIAv]
    · have hχ'_mem : χ' ∈ S := (hS_mem χ').mpr hbot
      let χ'_S : S := ⟨χ', hχ'_mem⟩
      have hne_S : χ'_S ≠ χ := fun h ↦ hne (congr_arg Subtype.val h)
      exact hInt.collectedBasis_repr_of_mem_ne bχ hne_S hIAv

/-- Any `ℂ`-linear functional vanishing on all tail monomial products over a `Nodup` list `L` also
vanishes on all products of `X ^ m u * P u` evaluated along `L`. -/
theorem map_mul_list_prod_aeval_eq_zero {A : Type*} [Ring A] [Algebra ℂ A]
    {α : Type*} [DecidableEq α] (φ : A →ₗ[ℂ] ℂ)
    (L : List α) (hL : L.Nodup) (m : α → ℕ) (a : α → A) (x y : A)
    (hpow : ∀ e : α → ℕ, (∀ u ∈ L, m u ≤ e u) →
      φ (x * (L.map fun u ↦ a u ^ e u).prod * y) = 0)
    (P : α → ℂ[X]) :
    φ (x * (L.map fun u ↦ aeval (a u) (X ^ m u * P u)).prod * y) = 0 := by
  induction L generalizing x with
  | nil =>
    simpa using hpow (fun _ ↦ 0) (fun _ h ↦ by simp at h)
  | cons u L ih =>
    obtain ⟨hu, hL'⟩ := List.nodup_cons.mp hL
    have hP : aeval (a u) (X ^ m u * P u) =
        ∑ k ∈ (P u).support, (P u).coeff k • a u ^ (m u + k) := by
      conv_lhs => rw [(P u).as_sum_support_C_mul_X_pow, Finset.mul_sum]
      simp only [map_sum, map_mul, map_pow, aeval_X, aeval_C, Algebra.smul_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, ← Algebra.commutes, mul_assoc, ← pow_add, Algebra.commutes]
    simp only [List.map_cons, List.prod_cons, hP, Finset.mul_sum, Finset.sum_mul,
      map_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, LinearMap.map_smul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    suffices φ ((x * a u ^ (m u + k)) *
        (L.map fun v ↦ aeval (a v) (X ^ m v * P v)).prod * y) = 0 by
      simpa [mul_assoc] using congr_arg ((P u).coeff k • ·) this
    refine ih hL' (x * a u ^ (m u + k)) fun e he ↦ ?_
    let e' := Function.update e u (m u + k)
    have hpow_e' : φ (x * ((u :: L).map fun w ↦ a w ^ e' w).prod * y) = 0 := by
      refine hpow e' fun w hw ↦ ?_
      rcases List.mem_cons.mp hw with rfl | hw
      · simp [e']
      · simpa [e', ne_of_mem_of_not_mem hw hu] using he w hw
    have hL_eq : L.map (fun w ↦ a w ^ e' w) = L.map (fun w ↦ a w ^ e w) :=
      List.map_congr_left fun w hw ↦ by
        simp [e', Function.update_of_ne (ne_of_mem_of_not_mem hw hu)]
    simpa [List.map_cons, List.prod_cons, e', hL_eq, mul_assoc] using hpow_e'

end LinAlg

end Lib.HilbertGalois.BaseChange
