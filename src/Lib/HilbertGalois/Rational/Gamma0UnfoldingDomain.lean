module

public import Lib.HilbertGalois.Rational.LiftPeterssonDefs
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Fundamental-domain tiling for Poincaré unfolding on `Γ₀(N) \ ℍ`

* `volume_gamma0FundDom_lt_top`: `gamma0FundDom N` has finite invariant measure (`1 ≤ N`).
* `isFundamentalDomain_gamma0FundDom`: `gamma0FundDom N` is a fundamental domain for `PΓ₀(N)`
  (directly from `ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter`).
* `isFundamentalDomain_iUnion_poincareMatrix`: the `PoincareRow N`-translates
  `(poincareMatrix p) • gamma0FundDom N` are pairwise a.e.-disjoint and their union is a
  fundamental domain for `gammaInftyPSL` (via `IsFundamentalDomain.iUnion_smul_of_transversal`).
* `isFundamentalDomain_verticalStrip`: `verticalStrip = {0 ≤ Re τ < 1}` is a fundamental domain
  for `gammaInftyPSL`.
-/

@[expose] public section

noncomputable section

open MeasureTheory UpperHalfPlane
open scoped MatrixGroups Pointwise

namespace Lib.HilbertGalois.Rational

/-- `gamma0FundDom N` has finite invariant measure for every `1 ≤ N`. -/
theorem volume_gamma0FundDom_lt_top {N : ℕ} (hN : 1 ≤ N) :
    (volume : Measure UpperHalfPlane) (gamma0FundDom N) < ⊤ := by
  have : NeZero N := ⟨by omega⟩
  have := Subgroup.instFiniteIndexWithCenter (CongruenceSubgroup.Gamma0 N)
  let : Fintype (SL(2, ℤ) ⧸ (CongruenceSubgroup.Gamma0 N).withCenter) := Fintype.ofFinite _
  refine lt_of_le_of_lt (measure_iUnion_le _) ?_
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun q _ ↦ by
    rw [measure_smul]
    exact (measure_mono ModularGroup.fdo_subset_fd).trans_lt ModularGroup.volume_fd_lt_top

/-- `gamma0FundDom N` is a fundamental domain for `PΓ₀(N)` acting on `ℍ`. -/
theorem isFundamentalDomain_gamma0FundDom (N : ℕ) :
    MeasureTheory.IsFundamentalDomain
      ((CongruenceSubgroup.Gamma0 N).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))))
      (gamma0FundDom N) volume :=
  ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter (CongruenceSubgroup.Gamma0 N)

private lemma poincareMatrix_bottom_row {N : ℕ} (p : PoincareRow N) :
    ((poincareMatrix p : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (p.1.1 : ℤ)) ∧
    ((poincareMatrix p : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = p.1.2) := by
  by_cases h : p.1.1 = 0
  · have hp := p.2.resolve_right (fun _ ↦ by omega)
    simp [poincareMatrix, h, hp.2]
  · simp [poincareMatrix, h]

private lemma poincareMatrix_mem_gamma0 {N : ℕ} (p : PoincareRow N) :
    poincareMatrix p ∈ CongruenceSubgroup.Gamma0 N := by
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd, (poincareMatrix_bottom_row p).1]
  exact p.2.elim (fun h ↦ by simp [h.1]) (fun h ↦ Int.natCast_dvd_natCast.mpr h.2.1)

private lemma gammaInftyPSL_le_gamma0PSL (N : ℕ) :
    gammaInftyPSL ≤
      (CongruenceSubgroup.Gamma0 N).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) := by
  refine Subgroup.map_mono (Subgroup.zpowers_le.mpr ?_)
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
  simp [ModularGroup.coe_T]

private noncomputable def poincareTransversal (N : ℕ) (p : PoincareRow N) :
    ((CongruenceSubgroup.Gamma0 N).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) :=
  ⟨QuotientGroup.mk' (Subgroup.center SL(2, ℤ)) (poincareMatrix p),
    Subgroup.mem_map_of_mem _ (poincareMatrix_mem_gamma0 p)⟩

private lemma poincareTransversal_bijective (N : ℕ) :
    Function.Bijective (fun p : PoincareRow N ↦
      (QuotientGroup.mk ((poincareTransversal N p)⁻¹) :
        ((CongruenceSubgroup.Gamma0 N).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) ⧸
          gammaInftyPSL.subgroupOf _)) := by
  constructor
  · intro p₁ p₂ h
    have hmem := QuotientGroup.eq.mp h
    simp only [inv_inv, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at hmem
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Subgroup.mem_map.mp hmem
    have hpsl : QuotientGroup.mk' (Subgroup.center SL(2, ℤ)) (poincareMatrix p₁) =
        QuotientGroup.mk' (Subgroup.center SL(2, ℤ)) (ModularGroup.T ^ m * poincareMatrix p₂) := by
      have h1 : (poincareTransversal N p₁ : PSL(2, ℤ)) =
          QuotientGroup.mk' (Subgroup.center SL(2, ℤ)) (ModularGroup.T ^ m) *
            (poincareTransversal N p₂ : PSL(2, ℤ)) :=
        eq_mul_of_mul_inv_eq hm.symm
      simpa [poincareTransversal, map_mul] using h1
    obtain ⟨c, hc, hce⟩ := (QuotientGroup.mk'_eq_mk' (Subgroup.center SL(2, ℤ))).mp hpsl
    have hrow : ∀ (B : SL(2, ℤ)) (j : Fin 2),
        ((ModularGroup.T ^ m * B : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 j = B 1 j := fun B j ↦ by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        ModularGroup.coe_T_zpow]
      simp
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hc with rfl | rfl
    · rw [mul_one] at hce
      have h10 := congr_arg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0) hce
      have h11 := congr_arg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1) hce
      rw [hrow, (poincareMatrix_bottom_row p₁).1, (poincareMatrix_bottom_row p₂).1] at h10
      rw [hrow, (poincareMatrix_bottom_row p₁).2, (poincareMatrix_bottom_row p₂).2] at h11
      exact Subtype.ext (Prod.ext (Int.ofNat.inj h10) h11)
    · rw [mul_neg_one] at hce
      have h10 := congr_arg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0) hce
      have h11 := congr_arg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1) hce
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, hrow] at h10 h11
      rw [(poincareMatrix_bottom_row p₁).1, (poincareMatrix_bottom_row p₂).1] at h10
      rw [(poincareMatrix_bottom_row p₁).2, (poincareMatrix_bottom_row p₂).2] at h11
      have hp₁0 : p₁.1.1 = 0 := by omega
      have hp₂0 : p₂.1.1 = 0 := by omega
      have hp₁2 := (p₁.2.resolve_right (fun _ ↦ by omega)).2
      have hp₂2 := (p₂.2.resolve_right (fun _ ↦ by omega)).2
      omega
  · intro q
    induction q using QuotientGroup.induction_on with | H g =>
    obtain ⟨γ, hγ, hγg⟩ := Subgroup.mem_map.mp (Subgroup.inv_mem _ g.property)
    have hg_eq : (g : PSL(2, ℤ)) = ((γ⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) := by
      have := congr_arg Inv.inv hγg
      simpa [QuotientGroup.mk'_apply] using this.symm
    set c : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
    set d : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1
    have hNc : (N : ℤ) ∣ c := CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hγ
    have hcop : IsCoprime c d := by
      refine ⟨-((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1), (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0, ?_⟩
      have hdet := Matrix.SpecialLinearGroup.det_coe γ
      rw [Matrix.det_fin_two] at hdet
      linarith
    have hp_ex : ∃ p : PoincareRow N, (p.1.1 : ℤ) * d - p.1.2 * c = 0 := by
      by_cases hpos : 0 < c
      · refine ⟨⟨(c.toNat, d), Or.inr ⟨by omega, ?_, ?_⟩⟩, ?_⟩
        · exact Int.natCast_dvd_natCast.mp (by rwa [Int.toNat_of_nonneg hpos.le])
        · simpa [Int.toNat_of_nonneg hpos.le] using hcop
        · simp [Int.toNat_of_nonneg hpos.le]; ring
      · by_cases hneg : c < 0
        · refine ⟨⟨((-c).toNat, -d), Or.inr ⟨by omega, ?_, ?_⟩⟩, ?_⟩
          · exact Int.natCast_dvd_natCast.mp (by rw [Int.toNat_of_nonneg (by omega)]; exact hNc.neg_right)
          · simpa [Int.toNat_of_nonneg (by omega : 0 ≤ -c)] using hcop.neg_left.neg_right
          · simp [Int.toNat_of_nonneg (by omega : 0 ≤ -c)]; ring
        · have hc0 : c = 0 := by omega
          exact ⟨⟨(0, 1), Or.inl ⟨rfl, rfl⟩⟩, by simp [hc0]⟩
    obtain ⟨p, hp0⟩ := hp_ex
    refine ⟨p, QuotientGroup.eq.mpr ?_⟩
    simp only [inv_inv, Subgroup.mem_subgroupOf, Subgroup.coe_mul]
    have hc0 : ((poincareMatrix p * γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        (poincareMatrix_bottom_row p).1, (poincareMatrix_bottom_row p).2]
      have hinv00 : ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = d := by
        simp [Matrix.SpecialLinearGroup.SL2_inv_expl, d]
      have hinv10 : ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = -c := by
        simp [Matrix.SpecialLinearGroup.SL2_inv_expl, c]
      rw [hinv00, hinv10]
      linarith
    obtain ⟨n, hn⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero hc0
    have hpsl : ((poincareMatrix p * γ⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) =
        ((ModularGroup.T ^ n : SL(2, ℤ)) : PSL(2, ℤ)) :=
      eq_of_smul_eq_smul fun τ : ℍ ↦ by simp only [UpperHalfPlane.pslMk_smul, hn τ]
    rw [show (poincareTransversal N p : PSL(2, ℤ)) * (g : PSL(2, ℤ)) =
        ((poincareMatrix p * γ⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) by
      simp [poincareTransversal, hg_eq, QuotientGroup.mk'_apply], hpsl]
    exact Subgroup.mem_map_of_mem _ (Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩)

/-- The `PoincareRow N`-translates of `gamma0FundDom N` are pairwise a.e.-disjoint and tile a
fundamental domain for `gammaInftyPSL = ⟨⟦T⟧⟩`. -/
theorem isFundamentalDomain_iUnion_poincareMatrix {N : ℕ} (hN : 1 ≤ N) :
    MeasureTheory.IsFundamentalDomain gammaInftyPSL
      (⋃ p : PoincareRow N, (poincareMatrix p : SL(2, ℤ)) • gamma0FundDom N) volume ∧
      Pairwise (fun p₁ p₂ : PoincareRow N ↦
        AEDisjoint (volume : Measure UpperHalfPlane)
          ((poincareMatrix p₁ : SL(2, ℤ)) • gamma0FundDom N)
          ((poincareMatrix p₂ : SL(2, ℤ)) • gamma0FundDom N)) := by
  have _ := hN
  have hs := isFundamentalDomain_gamma0FundDom N
  have hbij := poincareTransversal_bijective N
  have hsmul : ∀ p : PoincareRow N,
      poincareTransversal N p • gamma0FundDom N =
        (poincareMatrix p : SL(2, ℤ)) • gamma0FundDom N := fun p ↦ by
    rw [Subgroup.smul_def]
    exact Matrix.SpecialLinearGroup.pslMk_smul_set (poincareMatrix p) (gamma0FundDom N)
  have htile := hs.iUnion_smul_of_transversal (r := poincareTransversal N)
    (fun p ↦ by
      rw [hsmul p, ← Set.preimage_smul_inv]
      exact hs.nullMeasurableSet.preimage
        (measurePreserving_smul (poincareMatrix p : SL(2, ℤ))⁻¹ volume).quasiMeasurePreserving)
    hbij
  rw [MeasureTheory.isFundamentalDomain_subgroupOf_iff,
    inf_of_le_left (gammaInftyPSL_le_gamma0PSL N)] at htile
  refine ⟨?_, fun p₁ p₂ hp ↦ ?_⟩
  · simpa only [hsmul] using htile
  · have hrne : poincareTransversal N p₁ ≠ poincareTransversal N p₂ := fun heq ↦
      hp <| hbij.injective <| by rw [heq]
    simpa only [← hsmul] using hs.aedisjoint hrne

/-- The vertical strip `{τ ∈ ℍ | 0 ≤ Re τ < 1}` is a fundamental domain for `gammaInftyPSL`. -/
theorem isFundamentalDomain_verticalStrip :
    MeasureTheory.IsFundamentalDomain gammaInftyPSL verticalStrip volume := by
  have hmeas : NullMeasurableSet verticalStrip (volume : Measure UpperHalfPlane) := by
    have hset : verticalStrip = (fun τ : UpperHalfPlane ↦ τ.re) ⁻¹' Set.Ico 0 1 := by
      ext τ; simp [verticalStrip]
    rw [hset]
    exact (measurableSet_Ico.preimage UpperHalfPlane.continuous_re.measurable).nullMeasurableSet
  refine MeasureTheory.IsFundamentalDomain.mk' hmeas fun τ ↦ ?_
  let m : ℤ := -⌊τ.re⌋
  let g : gammaInftyPSL := ⟨QuotientGroup.mk' (Subgroup.center SL(2, ℤ)) (ModularGroup.T ^ m),
    Subgroup.mem_map_of_mem _ (Subgroup.mem_zpowers_iff.mpr ⟨m, rfl⟩)⟩
  refine ⟨g, ?_, ?_⟩
  · have hre : (g • τ).re = τ.re + (m : ℝ) := by
      rw [Subgroup.smul_def]
      dsimp only [g]
      rw [QuotientGroup.mk'_apply, UpperHalfPlane.pslMk_smul, ModularGroup.re_T_zpow_smul]
    simp only [verticalStrip, Set.mem_ofPred_eq, hre, m, Int.cast_neg]
    exact ⟨by linarith [Int.floor_le τ.re], by linarith [Int.lt_floor_add_one τ.re]⟩
  · rintro ⟨g', hg'⟩ hmem
    obtain ⟨_, ⟨m', rfl⟩, rfl⟩ := Subgroup.mem_map.mp hg'
    let g'' : gammaInftyPSL := ⟨QuotientGroup.mk' (Subgroup.center SL(2, ℤ)) (ModularGroup.T ^ m'),
      Subgroup.mem_map_of_mem _ (Subgroup.mem_zpowers_iff.mpr ⟨m', rfl⟩)⟩
    have hre : (g'' • τ).re = τ.re + (m' : ℝ) := by
      rw [Subgroup.smul_def]
      dsimp only [g'']
      rw [QuotientGroup.mk'_apply, UpperHalfPlane.pslMk_smul, ModularGroup.re_T_zpow_smul]
    change (g'' • τ) ∈ verticalStrip at hmem
    simp only [verticalStrip, Set.mem_ofPred_eq, hre] at hmem
    have hfl : ⌊τ.re⌋ = -m' := Int.floor_eq_iff.mpr
      ⟨by push_cast; linarith [hmem.1], by push_cast; linarith [hmem.2]⟩
    have hm : m' = m := by dsimp [m]; omega
    exact Subtype.ext (by simp [g, hm])

end Lib.HilbertGalois.Rational
