module

public import Lib.Adelic.Unitary.Defs
public import Lib.HilbertGalois.Quaternion.SplitQuadExtensionBase
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP11
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP13
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section CentralizerAndFiniteness
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma compact_entry_bound {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    {S : Set (GL (Fin 2) (New.LocField u))} (hS : IsCompact S) :
    ∃ N : ℕ, ∀ g ∈ S,
      (∀ i j : Fin 2, Valued.v (g.1 i j) ≤ WithZero.exp (N : ℤ)) ∧
      (∀ i j : Fin 2, Valued.v (g⁻¹.1 i j) ≤ WithZero.exp (N : ℤ)) := by
  let ball (N : ℕ) : Set (GL (Fin 2) (New.LocField u)) :=
    {g | (∀ i j : Fin 2, Valued.v (g.1 i j) ≤ WithZero.exp (N : ℤ)) ∧
      (∀ i j : Fin 2, Valued.v (g⁻¹.1 i j) ≤ WithZero.exp (N : ℤ))}
  have hopen_entry (N : ℕ) (f : GL (Fin 2) (New.LocField u) → New.LocField u) (hf : Continuous f) :
      IsOpen {g | Valued.v (f g) ≤ WithZero.exp (N : ℤ)} := by
    have heq : {g | Valued.v (f g) ≤ WithZero.exp (N : ℤ)} =
        f ⁻¹' {x | Valued.v x < WithZero.exp ((N : ℤ) + 1)} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      by_cases hv : Valued.v (f g) = 0
      · simp [hv, WithZero.exp_pos]
      · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hv
        rw [← hk]
        simp only [WithZero.exp, WithZero.coe_le_coe, WithZero.coe_lt_coe]
        exact Int.lt_add_one_iff.symm
    rw [heq]
    exact (New.isOpen_v_lt (w := u) (WithZero.exp ((N : ℤ) + 1))).preimage hf
  have hopen (N : ℕ) : IsOpen (ball N) := by
    have h_eq : ball N =
        (⋂ i : Fin 2, ⋂ j : Fin 2, {g | Valued.v (g.1 i j) ≤ WithZero.exp (N : ℤ)}) ∩
        (⋂ i : Fin 2, ⋂ j : Fin 2, {g | Valued.v (g⁻¹.1 i j) ≤ WithZero.exp (N : ℤ)}) := by
      ext g; simp [ball]
    rw [h_eq]
    refine (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      hopen_entry N (fun g ↦ g.1 i j) (by fun_prop)).inter
      (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      hopen_entry N (fun g ↦ g⁻¹.1 i j) (by fun_prop))
  have hcov : S ⊆ ⋃ N : ℕ, ball N := fun g _ ↦ by
    have hbound (x : New.LocField u) : ∃ N : ℕ, Valued.v x ≤ WithZero.exp (N : ℤ) := by
      by_cases hx : Valued.v x = 0
      · exact ⟨0, by simp [hx]⟩
      · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hx
        refine ⟨Int.toNat (max 0 (Multiplicative.toAdd k)), ?_⟩
        rw [← hk, WithZero.exp, WithZero.coe_le_coe]
        change Multiplicative.toAdd k ≤ (Int.toNat (max 0 (Multiplicative.toAdd k)) : ℤ)
        omega
    choose N1 hN1 using fun p : Fin 2 × Fin 2 ↦ hbound (g.1 p.1 p.2)
    choose N2 hN2 using fun p : Fin 2 × Fin 2 ↦ hbound (g⁻¹.1 p.1 p.2)
    let N₀ : ℕ := max (Finset.univ.sup N1) (Finset.univ.sup N2)
    refine Set.mem_iUnion.mpr ⟨N₀, ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩⟩
    · exact (hN1 (i, j)).trans (WithZero.exp_le_exp.mpr (Int.ofNat_le.mpr
        ((Finset.le_sup (Finset.mem_univ (i, j))).trans (le_max_left _ _))))
    · exact (hN2 (i, j)).trans (WithZero.exp_le_exp.mpr (Int.ofNat_le.mpr
        ((Finset.le_sup (Finset.mem_univ (i, j))).trans (le_max_right _ _))))
  obtain ⟨T, hT⟩ := hS.elim_finite_subcover ball hopen hcov
  refine ⟨T.sup id, fun g hg ↦ ?_⟩
  obtain ⟨N, hNT, hNmem⟩ := Set.mem_iUnion₂.mp (hT hg)
  have hle : (N : ℤ) ≤ (T.sup id : ℕ) := Int.ofNat_le.mpr (Finset.le_sup (f := id) hNT)
  exact ⟨fun i j ↦ (hNmem.1 i j).trans (WithZero.exp_le_exp.mpr hle),
    fun i j ↦ (hNmem.2 i j).trans (WithZero.exp_le_exp.mpr hle)⟩

lemma finite_locField_quot_LocInt {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) (M : ℤ) :
    ∃ F : Finset (New.LocField u),
      ∀ x : New.LocField u, Valued.v x ≤ WithZero.exp M →
        ∃ y ∈ F, Valued.v (x - y) ≤ 1 := by
  let _ : Fintype (New.ResField u) := Fintype.ofFinite (New.ResField u)
  let n : ℕ := Int.toNat (max 0 M)
  have hMn : M ≤ (n : ℤ) := by omega
  have h_nat : ∀ m : ℕ, ∃ F : Finset (New.LocField u),
      ∀ x : New.LocField u, Valued.v x ≤ WithZero.exp (m : ℤ) →
        ∃ y ∈ F, Valued.v (x - y) ≤ 1 := by
    intro m
    induction m with
    | zero =>
      refine ⟨{0}, fun x hx ↦ ⟨0, Finset.mem_singleton_self 0, ?_⟩⟩
      simpa using hx
    | succ m ih =>
      obtain ⟨Fm, hFm⟩ := ih
      let ϖ : (New.LocField u)ˣ := New.uniformizer u
      let F' : Finset (New.LocField u) :=
        Finset.univ.biUnion fun c : New.ResField u ↦
          Fm.image fun y ↦ (ϖ : New.LocField u) ^ (-(m + 1 : ℤ)) * (repRes u c : New.LocInt u) + y
      refine ⟨F', fun x hx ↦ ?_⟩
      have hx_int : Valued.v ((ϖ : New.LocField u) ^ ((m + 1 : ℕ) : ℤ) * x) ≤ 1 := by
        rw [map_mul, map_zpow₀, New.v_uniformizer u, ← WithZero.exp_zsmul]
        calc WithZero.exp (((m + 1 : ℕ) : ℤ) • (-1 : ℤ)) * Valued.v x
            ≤ WithZero.exp (((m + 1 : ℕ) : ℤ) • (-1 : ℤ)) * WithZero.exp ((m + 1 : ℕ) : ℤ) :=
              mul_le_mul_of_nonneg_left hx zero_le
          _ = 1 := by rw [← WithZero.exp_add]; simp
      let c := IsLocalRing.residue (New.LocInt u) ⟨_, hx_int⟩
      have hsub_lt : Valued.v ((ϖ : New.LocField u) ^ ((m + 1 : ℕ) : ℤ) * x -
          (repRes u c : New.LocInt u)) < 1 := by
        change Valued.v (((⟨_, hx_int⟩ : New.LocInt u) : New.LocField u) - (repRes u c : New.LocInt u)) < 1
        rw [v_sub_lt_one_iff_residue_eq u, residue_repRes u c]
      have hsub_le : Valued.v ((ϖ : New.LocField u) ^ ((m + 1 : ℕ) : ℤ) * x -
          (repRes u c : New.LocInt u)) ≤ WithZero.exp (-1) :=
        val_le_exp_neg_one_of_lt_one u hsub_lt
      let x' := x - (ϖ : New.LocField u) ^ (-(m + 1 : ℤ)) * (repRes u c : New.LocInt u)
      have hx'_le : Valued.v x' ≤ WithZero.exp (m : ℤ) := by
        have hx'_eq : x' = (ϖ : New.LocField u) ^ (-(m + 1 : ℤ)) *
            ((ϖ : New.LocField u) ^ ((m + 1 : ℕ) : ℤ) * x - (repRes u c : New.LocInt u)) := by
          rw [mul_sub, ← mul_assoc, ← zpow_add₀ ϖ.ne_zero]; simp [x']
        rw [hx'_eq, map_mul, map_zpow₀, New.v_uniformizer u, ← WithZero.exp_zsmul]
        calc WithZero.exp ((-(m + 1 : ℤ)) • (-1 : ℤ)) * Valued.v _
            ≤ WithZero.exp ((-(m + 1 : ℤ)) • (-1 : ℤ)) * WithZero.exp (-1) :=
              mul_le_mul_of_nonneg_left hsub_le zero_le
          _ = WithZero.exp (m : ℤ) := by
              rw [← WithZero.exp_add]; congr 1; simp
      obtain ⟨y, hyFm, hxy⟩ := hFm x' hx'_le
      refine ⟨(ϖ : New.LocField u) ^ (-(m + 1 : ℤ)) * (repRes u c : New.LocInt u) + y,
        Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_image.mpr ⟨y, hyFm, rfl⟩⟩, ?_⟩
      rwa [show x - ((ϖ : New.LocField u) ^ (-(m + 1 : ℤ)) * (repRes u c : New.LocInt u) + y) =
          x' - y by ring]
  obtain ⟨F, hF⟩ := h_nat n
  exact ⟨F, fun x hx ↦ hF x (hx.trans (WithZero.exp_le_exp.mpr hMn))⟩

lemma exists_upperTri_mul_K {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) (g : GL (Fin 2) (New.LocField u)) :
    ∃ (b k : GL (Fin 2) (New.LocField u)), b.1 1 0 = 0 ∧ k ∈ New.localIntGL (Fin 2) u ∧ g = b * k := by
  by_cases hle : Valued.v (g.1 1 0) ≤ Valued.v (g.1 1 1)
  · have h11 : g.1 1 1 ≠ 0 := fun h0 ↦ by
      rw [h0, Valuation.map_zero] at hle
      have h10 : g.1 1 0 = 0 := Valued.v.zero_iff.mp (le_antisymm hle zero_le)
      have hd : g.1.det = 0 := by simp [Matrix.det_fin_two, h0, h10]
      exact g.det.ne_zero hd
    let r : New.LocField u := g.1 1 0 / g.1 1 1
    have hr : Valued.v r ≤ 1 := by
      rw [map_div₀]
      exact div_le_one_of_le₀ hle zero_le
    let km : Matrix (Fin 2) (Fin 2) (New.LocField u) := !![1, 0; r, 1]
    have hkm_det : km.det = 1 := by dsimp only [km]; rw [Matrix.det_fin_two_of]; ring
    let k : GL (Fin 2) (New.LocField u) := Matrix.GeneralLinearGroup.mk'' km (by simp [hkm_det])
    have hk_mem : k ∈ New.localIntGL (Fin 2) u := (mem_localIntGL_iff_det u k).mpr
      ⟨fun i j ↦ by
         change Valued.v (km i j) ≤ 1
         fin_cases i <;> fin_cases j <;> simp [km, hr],
       by change Valued.v km.det = 1; simp [hkm_det]⟩
    have hk_inv : k⁻¹.1 = !![1, 0; -r, 1] := by
      apply Matrix.inv_eq_right_inv
      refine Matrix.ext fun i j ↦ ?_
      change (km * !![1, 0; -r, 1]) i j = (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j
      fin_cases i <;> fin_cases j <;> simp [km, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨g * k⁻¹, k, ?_, hk_mem, by group⟩
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hk_inv]
    change g.1 1 0 * 1 + g.1 1 1 * (-r) = 0
    simp only [r]; field_simp [h11]; ring
  · push Not at hle
    have h10 : g.1 1 0 ≠ 0 := Valued.v.zero_iff.not.mp (lt_of_le_of_lt zero_le hle).ne'
    let r : New.LocField u := g.1 1 1 / g.1 1 0
    have hr : Valued.v r ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one_of_le₀ hle.le zero_le)
    let km : Matrix (Fin 2) (Fin 2) (New.LocField u) := !![0, 1; 1, r]
    have hkm_det : km.det = -1 := by dsimp only [km]; rw [Matrix.det_fin_two_of]; ring
    let k : GL (Fin 2) (New.LocField u) :=
      Matrix.GeneralLinearGroup.mk'' km (by rw [hkm_det]; exact isUnit_one.neg)
    have hk_mem : k ∈ New.localIntGL (Fin 2) u := (mem_localIntGL_iff_det u k).mpr
      ⟨fun i j ↦ by
         change Valued.v (km i j) ≤ 1
         fin_cases i <;> fin_cases j <;> simp [km, hr],
       by change Valued.v km.det = 1; simp [hkm_det]⟩
    have hk_inv : k⁻¹.1 = !![-r, 1; 1, 0] := by
      apply Matrix.inv_eq_right_inv
      refine Matrix.ext fun i j ↦ ?_
      change (km * !![-r, 1; 1, 0]) i j = (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j
      fin_cases i <;> fin_cases j <;> simp [km, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨g * k⁻¹, k, ?_, hk_mem, by group⟩
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hk_inv]
    change g.1 1 0 * (-r) + g.1 1 1 * 1 = 0
    simp only [r]; field_simp [h10]; ring

lemma exists_diag_of_split {K : Type*} [Field K] [CharZero K]
    (M : GL (Fin 2) K) (hreg : M.1.trace ^ 2 ≠ 4 * M.1.det)
    {s : K} (hs : M.1.trace ^ 2 - 4 * M.1.det = s ^ 2) :
    ∃ (P : GL (Fin 2) K) (μ₁ μ₂ : K), μ₁ ≠ μ₂ ∧
      (P⁻¹ * M * P).1 = Matrix.diagonal ![μ₁, μ₂] := by
  let μ₁ : K := (M.1.trace + s) / 2
  let μ₂ : K := (M.1.trace - s) / 2
  have hs_ne : s ≠ 0 := fun h0 ↦ hreg (sub_eq_zero.mp (by rw [hs, h0, zero_pow two_ne_zero]))
  have hdiff : μ₁ ≠ μ₂ := fun heq ↦ hs_ne (by
    have h1 : (M.1.trace + s) / 2 - (M.1.trace - s) / 2 = 0 := sub_eq_zero.mpr heq
    linear_combination h1)
  have hchar (t : K) (ht : t = μ₁ ∨ t = μ₂) : t ^ 2 - M.1.trace * t + M.1.det = 0 := by
    have ht_sq : (2 * t - M.1.trace) ^ 2 = s ^ 2 := by
      rcases ht with rfl | rfl <;> dsimp only [μ₁, μ₂] <;> field_simp <;> ring
    have hsub : 4 * (t ^ 2 - M.1.trace * t + M.1.det) =
        (2 * t - M.1.trace) ^ 2 - (M.1.trace ^ 2 - 4 * M.1.det) := by ring
    rw [hs, ht_sq, sub_self] at hsub
    exact (mul_eq_zero.mp hsub).resolve_left (by norm_num)
  by_cases h01 : M.1 0 1 ≠ 0
  · let Pm : Matrix (Fin 2) (Fin 2) K := !![M.1 0 1, M.1 0 1; μ₁ - M.1 0 0, μ₂ - M.1 0 0]
    have hdet : Pm.det = M.1 0 1 * (μ₂ - μ₁) := by dsimp only [Pm]; rw [Matrix.det_fin_two_of]; ring
    have hdet_ne : Pm.det ≠ 0 := by rw [hdet]; exact mul_ne_zero h01 (sub_ne_zero.mpr hdiff.symm)
    let P : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' Pm (isUnit_iff_ne_zero.mpr hdet_ne)
    refine ⟨P, μ₁, μ₂, hdiff, ?_⟩
    have hmul : M.1 * Pm = Pm * Matrix.diagonal ![μ₁, μ₂] := by
      have h1 := hchar μ₁ (Or.inl rfl)
      have h2 := hchar μ₂ (Or.inr rfl)
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [Pm, Matrix.mul_apply, Fin.sum_univ_two]
      · ring
      · ring
      · rw [Matrix.trace_fin_two, Matrix.det_fin_two] at h1; linear_combination -h1
      · rw [Matrix.trace_fin_two, Matrix.det_fin_two] at h2; linear_combination -h2
    have hP : P.1 = Pm := rfl
    calc (P⁻¹ * M * P).1 = P⁻¹.1 * (M.1 * Pm) := by rw [Units.val_mul, Units.val_mul, hP, Matrix.mul_assoc]
      _ = P⁻¹.1 * (Pm * Matrix.diagonal ![μ₁, μ₂]) := by rw [hmul]
      _ = (P⁻¹.1 * P.1) * Matrix.diagonal ![μ₁, μ₂] := by rw [← hP, Matrix.mul_assoc]
      _ = 1 * Matrix.diagonal ![μ₁, μ₂] := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = Matrix.diagonal ![μ₁, μ₂] := Matrix.one_mul _
  · by_cases h10 : M.1 1 0 ≠ 0
    · let Pm : Matrix (Fin 2) (Fin 2) K := !![μ₁ - M.1 1 1, μ₂ - M.1 1 1; M.1 1 0, M.1 1 0]
      have hdet : Pm.det = (μ₁ - μ₂) * M.1 1 0 := by dsimp only [Pm]; rw [Matrix.det_fin_two_of]; ring
      have hdet_ne : Pm.det ≠ 0 := by rw [hdet]; exact mul_ne_zero (sub_ne_zero.mpr hdiff) h10
      let P : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' Pm (isUnit_iff_ne_zero.mpr hdet_ne)
      refine ⟨P, μ₁, μ₂, hdiff, ?_⟩
      have hmul : M.1 * Pm = Pm * Matrix.diagonal ![μ₁, μ₂] := by
        have h1 := hchar μ₁ (Or.inl rfl)
        have h2 := hchar μ₂ (Or.inr rfl)
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;>
          simp [Pm, Matrix.mul_apply, Fin.sum_univ_two]
        · rw [Matrix.trace_fin_two, Matrix.det_fin_two] at h1; linear_combination -h1
        · rw [Matrix.trace_fin_two, Matrix.det_fin_two] at h2; linear_combination -h2
        · ring
        · ring
      have hP : P.1 = Pm := rfl
      calc (P⁻¹ * M * P).1 = P⁻¹.1 * (M.1 * Pm) := by rw [Units.val_mul, Units.val_mul, hP, Matrix.mul_assoc]
        _ = P⁻¹.1 * (Pm * Matrix.diagonal ![μ₁, μ₂]) := by rw [hmul]
        _ = (P⁻¹.1 * P.1) * Matrix.diagonal ![μ₁, μ₂] := by rw [← hP, Matrix.mul_assoc]
        _ = 1 * Matrix.diagonal ![μ₁, μ₂] := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        _ = Matrix.diagonal ![μ₁, μ₂] := Matrix.one_mul _
    · push Not at h01 h10
      have hne : M.1 0 0 ≠ M.1 1 1 := fun heq ↦ hreg (by
        rw [Matrix.trace_fin_two, Matrix.det_fin_two, h01, h10, heq]; ring)
      refine ⟨1, M.1 0 0, M.1 1 1, hne, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10]

lemma elliptic_normal_form {K : Type*} [Field K] [CharZero K]
    (M : GL (Fin 2) K) (hns : ¬ IsSquare (M.1.trace ^ 2 - 4 * M.1.det)) :
    ∃ P : GL (Fin 2) K, (P⁻¹ * M * P).1 =
      !![M.1.trace / 2, (M.1.trace ^ 2 - 4 * M.1.det) / 4; 1, M.1.trace / 2] := by
  have h10 : M.1 1 0 ≠ 0 := fun h0 ↦ hns ⟨M.1 0 0 - M.1 1 1, by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, h0]; ring⟩
  let P1 : Matrix (Fin 2) (Fin 2) K := !![1, M.1 0 0; 0, M.1 1 0]
  let P2 : Matrix (Fin 2) (Fin 2) K := !![1, -(M.1.trace / 2); 0, 1]
  let Pm : Matrix (Fin 2) (Fin 2) K := P1 * P2
  have hdet : Pm.det = M.1 1 0 := by
    rw [Matrix.det_mul]; dsimp only [P1, P2]; rw [Matrix.det_fin_two_of, Matrix.det_fin_two_of]; ring
  let P : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' Pm (isUnit_iff_ne_zero.mpr (hdet ▸ h10))
  refine ⟨P, ?_⟩
  have hmul : M.1 * Pm =
      Pm * !![M.1.trace / 2, (M.1.trace ^ 2 - 4 * M.1.det) / 4; 1, M.1.trace / 2] := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [Pm, P1, P2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
        Matrix.det_fin_two] <;> field_simp <;> ring
  have hP : P.1 = Pm := rfl
  calc (P⁻¹ * M * P).1 = P⁻¹.1 * (M.1 * Pm) := by rw [Units.val_mul, Units.val_mul, hP, Matrix.mul_assoc]
    _ = P⁻¹.1 * (Pm * !![M.1.trace / 2, (M.1.trace ^ 2 - 4 * M.1.det) / 4; 1, M.1.trace / 2]) := by
        rw [hmul]
    _ = (P⁻¹.1 * P.1) * !![M.1.trace / 2, (M.1.trace ^ 2 - 4 * M.1.det) / 4; 1, M.1.trace / 2] := by
        rw [← hP, Matrix.mul_assoc]
    _ = 1 * !![M.1.trace / 2, (M.1.trace ^ 2 - 4 * M.1.det) / 4; 1, M.1.trace / 2] := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    _ = !![M.1.trace / 2, (M.1.trace ^ 2 - 4 * M.1.det) / 4; 1, M.1.trace / 2] := Matrix.one_mul _

lemma v_two_eq_one_w {d : ℕ} (hd8 : d % 8 = 1)
    (w : New.FinPlace (quadExtField F d))
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) :
    Valued.v (2 : New.LocField w) = 1 := by
  let ι : New.LocField (w.below F) →+* New.LocField w :=
    New.locMap (algebraMap F (quadExtField F d)) rfl
  rw [show (2 : New.LocField w) = ι (2 : New.LocField (w.below F)) by rw [map_ofNat],
    v_locMap_ram_eq_sq w hram, v_two_eq_one_of_ram hd8 w hram, one_pow]

def glUpperOne {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    (x : New.LocField u) : GL (Fin 2) (New.LocField u) :=
  Matrix.GeneralLinearGroup.mk'' !![1, x; 0, 1] (by rw [Matrix.det_fin_two_of]; simp)

lemma glUpperOne_mem {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    {x : New.LocField u} (hx : Valued.v x ≤ 1) :
    glUpperOne u x ∈ New.localIntGL (Fin 2) u := by
  refine (mem_localIntGL_iff_det u (glUpperOne u x)).mpr ⟨fun i j ↦ ?_, ?_⟩
  · change Valued.v ((!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) ≤ 1
    fin_cases i <;> fin_cases j <;> simp [hx]
  · change Valued.v (!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) (New.LocField u)).det = 1
    rw [Matrix.det_fin_two_of]; simp

def glUpperBot {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    (a b : (New.LocField u)ˣ) (x : New.LocField u) : GL (Fin 2) (New.LocField u) :=
  Matrix.GeneralLinearGroup.mk'' !![(a : New.LocField u), x; 0, (b : New.LocField u)]
    (by rw [Matrix.det_fin_two_of, mul_zero, sub_zero]; exact (a * b).isUnit)

def glDiagUnit {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    (a b : (New.LocField u)ˣ) : GL (Fin 2) (New.LocField u) :=
  Matrix.GeneralLinearGroup.mk'' !![(a : New.LocField u), 0; 0, (b : New.LocField u)]
    (by rw [Matrix.det_fin_two_of, mul_zero, sub_zero]; exact (a * b).isUnit)

lemma glDiagUnit_mem {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    {a b : (New.LocField u)ˣ} (ha : Valued.v (a : New.LocField u) = 1)
    (hb : Valued.v (b : New.LocField u) = 1) :
    glDiagUnit u a b ∈ New.localIntGL (Fin 2) u := by
  refine (mem_localIntGL_iff_det u (glDiagUnit u a b)).mpr ⟨fun i j ↦ ?_, ?_⟩
  · change Valued.v ((!![(a : New.LocField u), 0; 0, (b : New.LocField u)]) i j) ≤ 1
    fin_cases i <;> fin_cases j <;> simp [ha, hb]
  · change Valued.v ((!![(a : New.LocField u), 0; 0, (b : New.LocField u)]).det) = 1
    rw [Matrix.det_fin_two_of]; simp [ha, hb]

lemma val_unit_decomp {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    (y : (New.LocField u)ˣ) :
    ∃ (m : ℤ) (v : (New.LocField u)ˣ),
      Valued.v (v : New.LocField u) = 1 ∧ y = (New.uniformizer u) ^ m * v := by
  obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr y.ne_zero)
  let m : ℤ := -Multiplicative.toAdd k
  let v : (New.LocField u)ˣ := (New.uniformizer u) ^ (-m) * y
  refine ⟨m, v, ?_, by dsimp only [v]; group⟩
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, New.v_uniformizer u, ← hk,
    ← WithZero.exp_zsmul, WithZero.exp]
  rw [← WithZero.coe_mul, ← WithZero.coe_one, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  simp [m]

lemma val_sq_le_exp {K : Type} [Field K] [NumberField K] {u : New.FinPlace K}
    {x : New.LocField u} {N : ℤ} (h : Valued.v (x ^ 2) ≤ WithZero.exp (2 * N)) :
    Valued.v x ≤ WithZero.exp N := by
  by_contra! hgt
  have hsq : WithZero.exp (2 * N) < Valued.v (x ^ 2) := by
    rw [pow_two, map_mul, show (2 * N : ℤ) = N + N by omega, WithZero.exp_add]
    calc WithZero.exp N * WithZero.exp N
        < Valued.v x * WithZero.exp N := mul_lt_mul_of_pos_right hgt WithZero.exp_pos
      _ ≤ Valued.v x * Valued.v x := mul_le_mul_of_nonneg_left hgt.le zero_le
  exact not_lt_of_ge h hsq

end CentralizerAndFiniteness

end Lib.HilbertGalois.QBCR
