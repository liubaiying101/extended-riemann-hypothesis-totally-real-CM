module

public import Lib.Adelic.Adeles.Basic
public import Lib.Base
public import Lib.ClassField.Places.GaloisDefs
public import Mathlib.GroupTheory.DoubleCoset
import Lib.HilbertGalois.Quaternion.QuadBaseChangeSplitMatchP01
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
  WithZeroTopology
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCS

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

omit [Algebra F New.Ω] in
lemma regular_doubleCoset_finite_split (v : New.FinPlace F)
    (K_v : Subgroup (GL (Fin 2) (New.LocField v)))
    (hK_open : IsOpen (K_v : Set (GL (Fin 2) (New.LocField v))))
    (δ : GL (Fin 2) (New.LocField v))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace ^ 2 ≠ 4 * (δ.det : New.LocField v))
    (C : Set (GL (Fin 2) (New.LocField v))) (hC : IsCompact C)
    (lam₁ : New.LocField v)
    (hlam₁ : lam₁ ^ 2 - (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace * lam₁ + (δ.det : New.LocField v) = 0) :
    Set.Finite {q : DoubleCoset.Quotient (Subgroup.centralizer {δ} : Set _) (K_v : Set _) |
      q.out⁻¹ * δ * q.out ∈ C} := by
  let k := New.LocField v; let G := GL (Fin 2) k
  let tr : k := δ.val.trace; let dt : k := (δ.det : k); let lam₂ : k := tr - lam₁
  have hsum : lam₁ + lam₂ = tr := by ring
  have hmul : lam₁ * lam₂ = dt := by linear_combination -hlam₁
  have hne : lam₁ ≠ lam₂ := fun heq ↦ hreg <| by
    have : tr ^ 2 - 4 * dt = 0 := by rw [← hsum, ← hmul, heq]; ring
    exact sub_eq_zero.mp (by linear_combination this)
  have hlam₁_ne : lam₁ ≠ 0 := fun h0 ↦ δ.det.ne_zero (by simpa [h0, dt] using hmul.symm)
  have hlam₂_ne : lam₂ ≠ 0 := fun h0 ↦ δ.det.ne_zero (by simpa [h0, dt] using hmul.symm)
  let A₁ : Matrix (Fin 2) (Fin 2) k := δ.val - lam₂ • 1
  let A₂ : Matrix (Fin 2) (Fin 2) k := δ.val - lam₁ • 1
  have hA_mul : A₁ * A₂ = 0 ∧ A₂ * A₁ = 0 :=
    mat2_char_mul δ.val (by simpa only [Matrix.GeneralLinearGroup.val_det_apply] using hlam₁)
  have hA₁_ne : A₁ ≠ 0 := fun h0 ↦ hreg <| by
    have hδ : δ.val = lam₂ • 1 := sub_eq_zero.mp h0
    simp only [hδ, Matrix.trace_fin_two, Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.det_fin_two, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      zero_ne_one, one_ne_zero, ↓reduceIte]; ring
  have hA₂_ne : A₂ ≠ 0 := fun h0 ↦ hreg <| by
    have hδ : δ.val = lam₁ • 1 := sub_eq_zero.mp h0
    simp only [hδ, Matrix.trace_fin_two, Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.det_fin_two, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      zero_ne_one, one_ne_zero, ↓reduceIte]; ring
  obtain ⟨r₁, j₁, hj₁⟩ : ∃ r₁ j₁, A₁ r₁ j₁ ≠ 0 := by by_contra! h; exact hA₁_ne (Matrix.ext fun i j ↦ h i j)
  obtain ⟨r₂, j₂, hj₂⟩ : ∃ r₂ j₂, A₂ r₂ j₂ ≠ 0 := by by_contra! h; exact hA₂_ne (Matrix.ext fun i j ↦ h i j)
  let u₁ : Fin 2 → k := fun i ↦ A₁ i j₁; let u₂ : Fin 2 → k := fun i ↦ A₂ i j₂
  have hu₁_eig : δ.val *ᵥ u₁ = lam₁ • u₁ := by
    refine funext fun i ↦ ?_
    have h0 : (A₂ * A₁) i j₁ = 0 := by rw [hA_mul.2]; rfl
    simp only [A₂, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, sub_eq_zero] at h0
    exact h0
  have hu₂_eig : δ.val *ᵥ u₂ = lam₂ • u₂ := by
    refine funext fun i ↦ ?_
    have h0 : (A₁ * A₂) i j₂ = 0 := by rw [hA_mul.1]; rfl
    simp only [A₁, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, sub_eq_zero] at h0
    exact h0
  let H₀ : Matrix (Fin 2) (Fin 2) k := colMat u₁ u₂
  have hH₀_det : H₀.det ≠ 0 := by
    intro hd0
    have hd0' : u₁ 0 * u₂ 1 - u₂ 0 * u₁ 1 = 0 := by
      simpa only [H₀, colMat, Matrix.det_fin_two, Matrix.of_apply, zero_ne_one, one_ne_zero,
        ↓reduceIte] using hd0
    have heq0 : ∀ i : Fin 2, u₂ r₁ * u₁ i - u₁ r₁ * u₂ i = 0 := fun i ↦ by
      fin_cases r₁ <;> fin_cases i <;> dsimp <;> first | ring | linear_combination hd0' | linear_combination -hd0'
    have heq1 : u₂ r₁ * (δ.val *ᵥ u₁) r₁ - u₁ r₁ * (δ.val *ᵥ u₂) r₁ = 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination δ.val r₁ 0 * heq0 0 + δ.val r₁ 1 * heq0 1
    rw [hu₁_eig, hu₂_eig] at heq1
    have heq2 : (lam₁ - lam₂) * u₂ r₁ * u₁ r₁ = 0 := by
      simp only [Pi.smul_apply, smul_eq_mul] at heq1; linear_combination heq1 - lam₂ * heq0 r₁
    have hzero : u₂ r₁ = 0 := (mul_eq_zero.mp heq2).elim
      (fun h12 ↦ (mul_eq_zero.mp h12).resolve_left (sub_ne_zero.mpr hne)) (fun hu1 ↦ absurd hu1 hj₁)
    have heq3 := heq0 r₂; rw [hzero, zero_mul, zero_sub, neg_eq_zero] at heq3
    exact (mul_eq_zero.mp heq3).elim hj₁ hj₂
  let h₀ : G := unitsMkMat H₀ hH₀_det
  let diagΛ : G := Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![lam₁, lam₂])
    (isUnit_iff_ne_zero.mpr (by simp [Matrix.det_diagonal, hlam₁_ne, hlam₂_ne]))
  have hh₀_conj : h₀⁻¹ * δ * h₀ = diagΛ := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    have hδ_col : δ.val * H₀ = colMat (lam₁ • u₁) (lam₂ • u₂) := by
      rw [mul_colMat, hu₁_eig, hu₂_eig]
    have hHdiag : H₀ * diagΛ.val = colMat (lam₁ • u₁) (lam₂ • u₂) := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases j <;> simp [H₀, colMat, diagΛ, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    exact Units.ext (hδ_col.trans hHdiag.symm)
  let hcoe_mat : Matrix (Fin 2) (Fin 2) (New.LocInt v) → Matrix (Fin 2) (Fin 2) k :=
    fun M ↦ M.map (algebraMap (New.LocInt v) k)
  have hcont_mat : Continuous hcoe_mat := by
    change Continuous fun (M : Matrix (Fin 2) (Fin 2) (New.LocInt v)) i j ↦ ((M i j : New.LocInt v) : k)
    rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
    exact continuous_subtypeVal.comp ((continuous_apply j).comp (continuous_apply i))
  let S_pair : Set (Matrix (Fin 2) (Fin 2) (New.LocInt v) × G) :=
    {p | p.2 ∈ C ∧ (p.1 0 0 = 1 ∨ p.1 0 1 = 1) ∧ (p.1 1 0 = 1 ∨ p.1 1 1 = 1) ∧
      hcoe_mat p.1 * p.2.val = diagΛ.val * hcoe_mat p.1}
  have hent (i j : Fin 2) : Continuous fun p : Matrix (Fin 2) (Fin 2) (New.LocInt v) × G ↦ p.1 i j :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have hS_closed : IsClosed S_pair := by
    have hS_eq : S_pair = (Set.univ ×ˢ C) ∩
        (({p : Matrix (Fin 2) (Fin 2) (New.LocInt v) × G | p.1 0 0 = 1} ∪ {p | p.1 0 1 = 1}) ∩
          (({p | p.1 1 0 = 1} ∪ {p | p.1 1 1 = 1}) ∩
            {p | hcoe_mat p.1 * p.2.val = diagΛ.val * hcoe_mat p.1})) :=
      Set.ext fun _ ↦ ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨trivial, h1⟩, h2, h3, h4⟩,
        fun ⟨⟨_, h1⟩, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
    rw [hS_eq]
    exact (isClosed_univ.prod hC.isClosed).inter
      (((isClosed_eq (hent 0 0) continuous_const).union (isClosed_eq (hent 0 1) continuous_const)).inter
        (((isClosed_eq (hent 1 0) continuous_const).union (isClosed_eq (hent 1 1) continuous_const)).inter
          (isClosed_eq ((hcont_mat.comp continuous_fst).mul (Units.continuous_val.comp continuous_snd))
            (continuous_const.mul (hcont_mat.comp continuous_fst)))))
  have hS_cpt : IsCompact S_pair :=
    IsCompact.of_isClosed_subset (isCompact_univ.prod hC) hS_closed (fun _ hp ↦ ⟨trivial, hp.1⟩)
  let S_mat : Set (Matrix (Fin 2) (Fin 2) (New.LocInt v)) := Prod.fst '' S_pair
  have hS_det : ∀ M ∈ S_mat, (hcoe_mat M).det ≠ 0 := by
    rintro M ⟨⟨M', c⟩, ⟨_, hr0, hr1, hcomm⟩, rfl⟩ hd0
    dsimp only at hr0 hr1 hcomm hd0
    let A := hcoe_mat M'
    have hA_row0 : ∀ j : Fin 2, (A * c.val) 0 j = lam₁ * A 0 j := fun j ↦ by
      have := congrFun (congrFun hcomm 0) j; simpa [diagΛ, Matrix.mul_apply, Fin.sum_univ_two] using this
    have hA_row1 : ∀ j : Fin 2, (A * c.val) 1 j = lam₂ * A 1 j := fun j ↦ by
      have := congrFun (congrFun hcomm 1) j; simpa [diagΛ, Matrix.mul_apply, Fin.sum_univ_two] using this
    have hd0' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by simpa only [Matrix.det_fin_two] using hd0
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 2, A 0 j₀ = 1 :=
      hr0.elim (fun h ↦ ⟨0, by simp [A, hcoe_mat, h]⟩) (fun h ↦ ⟨1, by simp [A, hcoe_mat, h]⟩)
    obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin 2, A 1 j₁ = 1 :=
      hr1.elim (fun h ↦ ⟨0, by simp [A, hcoe_mat, h]⟩) (fun h ↦ ⟨1, by simp [A, hcoe_mat, h]⟩)
    have hdep0 : ∀ j : Fin 2, A 1 j₀ * A 0 j - A 0 j₀ * A 1 j = 0 := fun j ↦ by
      fin_cases j₀ <;> fin_cases j <;> dsimp <;> first | ring | linear_combination -hd0' | linear_combination hd0'
    have hmul_c : A 1 j₀ * (A * c.val) 0 j₀ - A 0 j₀ * (A * c.val) 1 j₀ = 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination c.val 0 j₀ * hdep0 0 + c.val 1 j₀ * hdep0 1
    rw [hA_row0 j₀, hA_row1 j₀] at hmul_c
    have h10 : (lam₁ - lam₂) * A 1 j₀ * A 0 j₀ = 0 := by linear_combination hmul_c - lam₂ * hdep0 j₀
    have hA1j0 : A 1 j₀ = 0 := (mul_eq_zero.mp h10).elim
      (fun h12 ↦ (mul_eq_zero.mp h12).resolve_left (sub_ne_zero.mpr hne))
      (fun ha0 ↦ by rw [hj₀] at ha0; exact absurd ha0 one_ne_zero)
    have hcontra := hdep0 j₁; rw [hA1j0, zero_mul, zero_sub, hj₀, one_mul, hj₁, neg_eq_zero] at hcontra
    exact one_ne_zero hcontra
  let embed : S_mat → G := fun M ↦ h₀ * unitsMkMat (hcoe_mat M.1) (hS_det M.1 M.2)
  have hembed_cont : Continuous embed :=
    continuous_const.mul (continuous_unitsMkMat (fun M : S_mat ↦ hcoe_mat M.1)
      (hcont_mat.comp continuous_subtypeVal) (fun M ↦ hS_det M.1 M.2))
  have : CompactSpace S_mat := isCompact_iff_compactSpace.mp (hS_cpt.image continuous_fst)
  refine doubleCoset_finite_of_compact_cover (Subgroup.centralizer {δ}) K_v hK_open _
    (Set.range embed) (isCompact_range hembed_cont) fun q hq ↦ ?_
  let c := q.out⁻¹ * δ * q.out; let g' := h₀⁻¹ * q.out
  have hg'c : g'.val * c.val = diagΛ.val * g'.val := by
    have : g' * c = diagΛ * g' := by dsimp [g', c]; rw [← hh₀_conj]; group
    calc g'.val * c.val = (g' * c).val := (Units.val_mul g' c).symm
      _ = (diagΛ * g').val := congrArg Units.val this
      _ = diagΛ.val * g'.val := Units.val_mul diagΛ g'
  have hrow_ne : ∀ i : Fin 2, g'.val i 0 ≠ 0 ∨ g'.val i 1 ≠ 0 := fun i ↦ by
    by_contra! h0; refine g'.det.ne_zero ?_
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    fin_cases i
    · change g'.val 0 0 = 0 ∧ g'.val 0 1 = 0 at h0; rw [h0.1, h0.2]; ring
    · change g'.val 1 0 = 0 ∧ g'.val 1 1 = 0 at h0; rw [h0.1, h0.2]; ring
  let scale : Fin 2 → kˣ := fun i ↦
    if hle : Valued.v (g'.val i 1) ≤ Valued.v (g'.val i 0) then
      (Units.mk0 (g'.val i 0) fun h0 ↦ (hrow_ne i).elim (· h0) fun hb ↦ by
        rw [h0, map_zero] at hle; exact hb (Valued.v.zero_iff.mp (nonpos_iff_eq_zero.mp hle)))⁻¹
    else (Units.mk0 (g'.val i 1) fun h1 ↦ hle (by rw [h1, map_zero]; exact zero_le))⁻¹
  let T : G := Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![ (scale 0 : k), (scale 1 : k) ])
    (isUnit_iff_ne_zero.mpr (by simp [Matrix.det_diagonal, Units.ne_zero]))
  have hT_comm : T * diagΛ = diagΛ * T := by
    refine Units.ext ?_
    change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; exact funext fun _ ↦ mul_comm _ _
  refine ⟨h₀ * T⁻¹ * h₀⁻¹, ?_, ?_⟩
  · rw [Subgroup.mem_centralizer_iff]; intro z hz; rw [Set.mem_singleton_iff.mp hz]
    have hTi : T⁻¹ * diagΛ = diagΛ * T⁻¹ := calc
      T⁻¹ * diagΛ = T⁻¹ * (diagΛ * T) * T⁻¹ := by group
      _ = T⁻¹ * (T * diagΛ) * T⁻¹ := by rw [hT_comm]
      _ = diagΛ * T⁻¹ := by group
    exact (calc h₀ * T⁻¹ * h₀⁻¹ * δ = h₀ * (T⁻¹ * (h₀⁻¹ * δ * h₀)) * h₀⁻¹ := by group
      _ = h₀ * (diagΛ * T⁻¹) * h₀⁻¹ := by rw [hh₀_conj, hTi]
      _ = δ * (h₀ * T⁻¹ * h₀⁻¹) := by rw [← hh₀_conj]; group).symm
  · let d' := T * g'
    have hd'_val (i j : Fin 2) : d'.val i j = (scale i : k) * g'.val i j := by
      change (T.val * g'.val) i j = _
      rw [Matrix.mul_apply]; fin_cases i <;> simp [T, Fin.sum_univ_two]
    have hd'_int : ∀ i j : Fin 2, d'.val i j ∈ New.LocInt v := fun i j ↦ by
      rw [New.mem_LocInt, hd'_val i j, map_mul]
      by_cases hle : Valued.v (g'.val i 1) ≤ Valued.v (g'.val i 0)
      · have hx0 : g'.val i 0 ≠ 0 := fun h0 ↦ (hrow_ne i).elim (· h0) fun hb ↦ by
          rw [h0, map_zero] at hle; exact hb (Valued.v.zero_iff.mp (nonpos_iff_eq_zero.mp hle))
        have hv0 : Valued.v (g'.val i 0) ≠ 0 := fun h ↦ hx0 (Valued.v.zero_iff.mp h)
        have hs : (scale i : k) = (g'.val i 0)⁻¹ := by simp [scale, hle]
        rw [hs, map_inv₀]; fin_cases j <;> dsimp
        · exact (inv_mul_cancel₀ hv0).le
        · exact (mul_le_mul_of_nonneg_left hle zero_le).trans (inv_mul_cancel₀ hv0).le
      · have hx1 : g'.val i 1 ≠ 0 := fun h1 ↦ hle (by rw [h1, map_zero]; exact zero_le)
        have hv1 : Valued.v (g'.val i 1) ≠ 0 := fun h ↦ hx1 (Valued.v.zero_iff.mp h)
        have hs : (scale i : k) = (g'.val i 1)⁻¹ := by simp [scale, hle]
        rw [hs, map_inv₀]; fin_cases j <;> dsimp
        · exact (mul_le_mul_of_nonneg_left (le_of_not_ge hle) zero_le).trans (inv_mul_cancel₀ hv1).le
        · exact (inv_mul_cancel₀ hv1).le
    have hd'_one : ∀ i : Fin 2, d'.val i 0 = 1 ∨ d'.val i 1 = 1 := fun i ↦ by
      by_cases hle : Valued.v (g'.val i 1) ≤ Valued.v (g'.val i 0)
      · have hx0 : g'.val i 0 ≠ 0 := fun h0 ↦ (hrow_ne i).elim (· h0) fun hb ↦ by
          rw [h0, map_zero] at hle; exact hb (Valued.v.zero_iff.mp (nonpos_iff_eq_zero.mp hle))
        left; rw [hd'_val i 0]; simp [scale, hle]; exact inv_mul_cancel₀ hx0
      · have hx1 : g'.val i 1 ≠ 0 := fun h1 ↦ hle (by rw [h1, map_zero]; exact zero_le)
        right; rw [hd'_val i 1]; simp [scale, hle]; exact inv_mul_cancel₀ hx1
    let M : Matrix (Fin 2) (Fin 2) (New.LocInt v) := Matrix.of fun i j ↦ ⟨d'.val i j, hd'_int i j⟩
    have hM_mem : M ∈ S_mat := by
      refine ⟨(M, c), ⟨hq, ?_, ?_, ?_⟩, rfl⟩
      · simpa [M, Subtype.ext_iff] using hd'_one 0
      · simpa [M, Subtype.ext_iff] using hd'_one 1
      · have hMc : hcoe_mat M = d'.val := Matrix.ext fun _ _ ↦ rfl
        rw [hMc]; change T.val * g'.val * c.val = diagΛ.val * (T.val * g'.val)
        rw [mul_assoc, hg'c, ← mul_assoc, ← mul_assoc,
          show T.val * diagΛ.val = diagΛ.val * T.val from congrArg Units.val hT_comm]
    refine ⟨embed ⟨M, hM_mem⟩, ⟨⟨M, hM_mem⟩, rfl⟩, ?_⟩
    have heq_d' : unitsMkMat (hcoe_mat M) (hS_det M hM_mem) = d' :=
      Units.ext (Matrix.ext fun _ _ ↦ rfl)
    change q.out = h₀ * T⁻¹ * h₀⁻¹ * (h₀ * _)
    rw [heq_d']; dsimp [d', g']; group

omit [Algebra F New.Ω] in
lemma regular_doubleCoset_finite_nonsplit (v : New.FinPlace F)
    (K_v : Subgroup (GL (Fin 2) (New.LocField v)))
    (hK_open : IsOpen (K_v : Set (GL (Fin 2) (New.LocField v))))
    (δ : GL (Fin 2) (New.LocField v))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace ^ 2 ≠ 4 * (δ.det : New.LocField v))
    (C : Set (GL (Fin 2) (New.LocField v))) (hC : IsCompact C)
    (hsplit : ¬ ∃ lam₁ : New.LocField v,
      lam₁ ^ 2 - (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace * lam₁ + (δ.det : New.LocField v) = 0) :
    Set.Finite {q : DoubleCoset.Quotient (Subgroup.centralizer {δ} : Set _) (K_v : Set _) |
      q.out⁻¹ * δ * q.out ∈ C} := by
  let k := New.LocField v; let G := GL (Fin 2) k
  let tr : k := δ.val.trace; let dt : k := (δ.det : k)
  have hno_root : ∀ a b : k, a ^ 2 + a * b * tr + b ^ 2 * dt = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases hb : b = 0
    · subst hb; exact ⟨sq_eq_zero_iff.mp (by linear_combination hab), rfl⟩
    · exfalso; apply hsplit; refine ⟨-a / b, ?_⟩; field_simp [hb]; linear_combination hab
  let M₀ : Matrix (Fin 2) (Fin 2) k := colMat ![1, 0] (δ.val *ᵥ ![1, 0])
  have hM₀_det : M₀.det ≠ 0 := by
    intro h0
    have h10 : δ.val 1 0 = 0 := by
      simpa [M₀, colMat, Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    apply hsplit; refine ⟨δ.val 0 0, ?_⟩
    simp only [Matrix.trace_fin_two, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h10]
    ring
  let m₀ : G := unitsMkMat M₀ hM₀_det
  let Cj : Fin 3 → Set G := fun j ↦
    {c ∈ C | c.val.trace = tr ∧ (c.det : k) = dt ∧
      ∀ i : Fin 3, Valued.v (colMat (testVec i) (c.val *ᵥ testVec i)).det ≤
        Valued.v (colMat (testVec j) (c.val *ᵥ testVec j)).det}
  have hCj_det : ∀ j (c : Cj j), (colMat (testVec j) (c.1.val *ᵥ testVec j)).det ≠ 0 := by
    rintro j ⟨c, _, htr, hdt, hmax⟩
    obtain ⟨i, hi⟩ := colMat_det_pos_exists c.val (by
      rw [htr, ← Matrix.GeneralLinearGroup.val_det_apply, hdt]; exact hreg)
    intro h0; have hle := hmax i; rw [h0, map_zero, nonpos_iff_eq_zero, Valued.v.zero_iff] at hle
    exact hi hle
  have hent (r s : Fin 2) : Continuous fun c : G ↦ c.val r s :=
    (continuous_apply s).comp ((continuous_apply r).comp (Units.continuous_val : Continuous fun c : G ↦ c.val))
  have hCj_cpt : ∀ j, IsCompact (Cj j) := fun j ↦ by
    have hdet_eq (i : Fin 3) (c : G) :
        (colMat (testVec i) (c.val *ᵥ testVec i)).det =
          testVec i 0 * (c.val 1 0 * testVec i 0 + c.val 1 1 * testVec i 1) -
          (c.val 0 0 * testVec i 0 + c.val 0 1 * testVec i 1) * testVec i 1 := by
      simp [colMat, Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hcont_det (i : Fin 3) : Continuous fun c : G ↦
        (colMat (testVec i) (c.val *ᵥ testVec i)).det := by
      simp_rw [hdet_eq i]
      exact (continuous_const.mul (((hent 1 0).mul continuous_const).add ((hent 1 1).mul continuous_const))).sub
        ((((hent 0 0).mul continuous_const).add ((hent 0 1).mul continuous_const)).mul continuous_const)
    have hcl_eq : {c : G | c.val.trace = tr ∧ (c.det : k) = dt ∧
        ∀ i : Fin 3, Valued.v (colMat (testVec i) (c.val *ᵥ testVec i)).det ≤
          Valued.v (colMat (testVec j) (c.val *ᵥ testVec j)).det} =
        {c : G | c.val 0 0 + c.val 1 1 = tr} ∩
          ({c : G | c.val 0 0 * c.val 1 1 - c.val 0 1 * c.val 1 0 = dt} ∩
            ⋂ i : Fin 3, {c : G | Valued.v (colMat (testVec i) (c.val *ᵥ testVec i)).det ≤
              Valued.v (colMat (testVec j) (c.val *ᵥ testVec j)).det}) := by
      refine Set.ext fun c ↦ ?_
      simp [Matrix.trace_fin_two, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    have hcl : IsClosed {c : G | c.val.trace = tr ∧ (c.det : k) = dt ∧
        ∀ i : Fin 3, Valued.v (colMat (testVec i) (c.val *ᵥ testVec i)).det ≤
          Valued.v (colMat (testVec j) (c.val *ᵥ testVec j)).det} := by
      rw [hcl_eq]
      exact (isClosed_eq ((hent 0 0).add (hent 1 1)) continuous_const).inter
        ((isClosed_eq (((hent 0 0).mul (hent 1 1)).sub ((hent 0 1).mul (hent 1 0))) continuous_const).inter
          (isClosed_iInter fun i ↦
            isClosed_le (New.continuous_v.comp (hcont_det i)) (New.continuous_v.comp (hcont_det j))))
    exact IsCompact.of_isClosed_subset hC (hC.isClosed.inter hcl) (fun _ h ↦ h.1)
  let embedj : ∀ j, Cj j → G := fun j c ↦
    m₀ * (unitsMkMat (colMat (testVec j) (c.1.val *ᵥ testVec j)) (hCj_det j c))⁻¹
  have hembedj_cont : ∀ j, Continuous (embedj j) := fun j ↦ by
    refine continuous_const.mul (Continuous.inv (continuous_unitsMkMat _ ?_ (hCj_det j)))
    have hent' (r s : Fin 2) : Continuous fun x : Cj j ↦ x.1.val r s :=
      (hent r s).comp continuous_subtypeVal
    change Continuous fun (x : Cj j) r s ↦ colMat (testVec j) (x.1.val *ᵥ testVec j) r s
    rw [continuous_pi_iff]; intro r; rw [continuous_pi_iff]; intro s
    fin_cases r <;> fin_cases s <;> dsimp <;>
      simp only [colMat, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        one_ne_zero, ↓reduceIte]
    · exact continuous_const
    · exact ((hent' 0 0).mul continuous_const).add ((hent' 0 1).mul continuous_const)
    · exact continuous_const
    · exact ((hent' 1 0).mul continuous_const).add ((hent' 1 1).mul continuous_const)
  have hDj_cpt : ∀ j, IsCompact (Set.range (embedj j)) := fun j ↦ by
    have : CompactSpace (Cj j) := isCompact_iff_compactSpace.mp (hCj_cpt j)
    exact isCompact_range (hembedj_cont j)
  refine doubleCoset_finite_of_compact_cover (Subgroup.centralizer {δ}) K_v hK_open _
    (⋃ j : Fin 3, Set.range (embedj j)) (isCompact_iUnion hDj_cpt) fun q hq ↦ ?_
  let c := q.out⁻¹ * δ * q.out
  have htr_c : c.val.trace = tr := by
    change (q.out.inv * δ.val * q.out.val).trace = δ.val.trace
    rw [Matrix.trace_mul_comm, ← mul_assoc]; simp
  have hdt_c : (c.det : k) = dt := by
    change ((q.out⁻¹ * δ * q.out).det : k) = dt
    simp only [dt, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    rw [mul_comm ((q.out.det : k)⁻¹), mul_assoc, inv_mul_cancel₀ q.out.det.ne_zero, mul_one]
  obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin 3 ↦ Valued.v (colMat (testVec i) (c.val *ᵥ testVec i)).det) Finset.univ_nonempty
  have hc_mem : c ∈ Cj j := ⟨hq, htr_c, hdt_c, fun i ↦ hj_max i (Finset.mem_univ i)⟩
  let M_c : Matrix (Fin 2) (Fin 2) k := colMat (testVec j) (c.val *ᵥ testVec j)
  have hMc_det : M_c.det ≠ 0 := hCj_det j ⟨c, hc_mem⟩
  let w : Fin 2 → k := q.out.val *ᵥ testVec j
  let M_w : Matrix (Fin 2) (Fin 2) k := colMat w (δ.val *ᵥ w)
  have hqMc : q.out.val * M_c = M_w := by
    rw [mul_colMat]; congr 1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hcomm : q.out.val * c.val = δ.val * q.out.val := congrArg Units.val (by
      change q.out * (q.out⁻¹ * δ * q.out) = δ * q.out; group)
    rw [hcomm]
  have hMw_det : M_w.det ≠ 0 := by
    rw [← hqMc, Matrix.det_mul]; exact mul_ne_zero q.out.det.ne_zero hMc_det
  let ab : Fin 2 → k := (M_w.det⁻¹ • M_w.adjugate) *ᵥ ![1, 0]
  let a := ab 0; let b := ab 1
  have hab_eq : (a • 1 + b • δ.val) *ᵥ w = ![1, 0] := by
    have hMw_mul : M_w *ᵥ ab = ![1, 0] := by
      simp only [ab, Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
        inv_mul_cancel₀ hMw_det, one_smul, Matrix.one_mulVec]
    rw [← hMw_mul]; refine funext fun r ↦ ?_
    simp only [M_w, colMat, a, b, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two, one_ne_zero, ↓reduceIte,
      smul_eq_mul]
    fin_cases r <;> simp <;> ring
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h0
    have h10 : (![1, 0] : Fin 2 → k) 0 = 0 := by rw [← hab_eq, h0.1, h0.2]; simp
    simp at h10
  have hU_det : (a • 1 + b • δ.val).det ≠ 0 := by
    have hdet : (a • 1 + b • δ.val).det = a ^ 2 + a * b * tr + b ^ 2 * dt := by
      simp only [tr, dt, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.GeneralLinearGroup.val_det_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      simp; ring
    rw [hdet]; intro h0; exact hab_ne.elim (fun ha ↦ ha (hno_root a b h0).1) (fun hb ↦ hb (hno_root a b h0).2)
  let u : G := unitsMkMat (a • 1 + b • δ.val) hU_det
  have hu_mem : u ∈ Subgroup.centralizer {δ} := by
    rw [Subgroup.mem_centralizer_iff]; intro z hz; rw [Set.mem_singleton_iff.mp hz]
    apply Units.ext; change δ.val * (a • 1 + b • δ.val) = (a • 1 + b • δ.val) * δ.val
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one]
  refine ⟨u⁻¹, Subgroup.inv_mem _ hu_mem, embedj j ⟨c, hc_mem⟩, Set.mem_iUnion.mpr ⟨j, ⟨⟨c, hc_mem⟩, rfl⟩⟩, ?_⟩
  rw [eq_inv_mul_iff_mul_eq, eq_mul_inv_iff_mul_eq]
  apply Units.ext
  have hval_eq : (u * q.out * unitsMkMat M_c hMc_det).val = u.val * (q.out.val * M_c) := by
    rw [Units.val_mul, Units.val_mul, mul_assoc]; rfl
  have hu_val : u.val = a • 1 + b • δ.val := rfl
  change (u * q.out * unitsMkMat M_c hMc_det).val = M₀
  rw [hval_eq, hqMc, mul_colMat, show u.val *ᵥ w = ![1, 0] from by rw [hu_val, hab_eq]]
  have hcomm_u : u.val * δ.val = δ.val * u.val :=
    (congrArg Units.val (Subgroup.mem_centralizer_iff.mp hu_mem δ rfl)).symm
  have hcol : u.val *ᵥ (δ.val *ᵥ w) = δ.val *ᵥ ![1, 0] := by
    rw [Matrix.mulVec_mulVec, hcomm_u, ← Matrix.mulVec_mulVec, hu_val, hab_eq]
  rw [hcol]

end Lib.HilbertGalois.QBCS
