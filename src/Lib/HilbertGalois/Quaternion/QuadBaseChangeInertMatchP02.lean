module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section Unfolding

lemma commuting_fin_two_eq_add_smul {E : Type*} [Field E]
    (M X : Matrix (Fin 2) (Fin 2) E) (hreg : M.trace ^ 2 ≠ 4 * M.det)
    (hcomm : X * M = M * X) :
    ∃ a b : E, X = a • (1 : Matrix (Fin 2) (Fin 2) E) + b • M := by
  have h00 := congrFun (congrFun hcomm 0) 0
  have h01 := congrFun (congrFun hcomm 0) 1
  have h10 := congrFun (congrFun hcomm 1) 0
  have h11 := congrFun (congrFun hcomm 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  by_cases hm01 : M 0 1 ≠ 0
  · refine ⟨X 0 0 - (X 0 1 / M 0 1) * M 0 0, X 0 1 / M 0 1, ?_⟩
    have hc10 : X 0 1 * M 1 0 = M 0 1 * X 1 0 := by linear_combination h00
    have hc11 : M 0 1 * X 1 1 = M 0 1 * X 0 0 + X 0 1 * M 1 1 - X 0 1 * M 0 0 := by
      linear_combination -h01
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        ite_true, ite_false, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, mul_one,
        mul_zero, zero_add]
    · ring
    · rw [div_mul_cancel₀ _ hm01]
    · rw [div_mul_eq_mul_div, hc10, mul_div_cancel_left₀ _ hm01]
    · apply mul_left_cancel₀ hm01
      rw [mul_add, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hm01,
        ← mul_assoc, mul_div_cancel₀ _ hm01, hc11]
      ring
  · push Not at hm01
    simp only [hm01, mul_zero, zero_mul, zero_add, add_zero] at h00 h01 h10 h11
    by_cases hm10 : M 1 0 ≠ 0
    · refine ⟨X 0 0 - (X 1 0 / M 1 0) * M 0 0, X 1 0 / M 1 0, ?_⟩
      have hx01 : X 0 1 = 0 :=
        (mul_eq_zero.mp (by linear_combination h00 : X 0 1 * M 1 0 = 0)).resolve_right hm10
      have hc11 : M 1 0 * X 1 1 = M 1 0 * X 0 0 + X 1 0 * M 1 1 - X 1 0 * M 0 0 := by
        linear_combination h10
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.isValue, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          ite_true, ite_false, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, mul_one,
          mul_zero, zero_add]
      · ring
      · rw [hm01, mul_zero, hx01]
      · rw [div_mul_cancel₀ _ hm10]
      · apply mul_left_cancel₀ hm10
        rw [mul_add, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hm10,
          ← mul_assoc, mul_div_cancel₀ _ hm10, hc11]
        ring
    · push Not at hm10
      simp only [hm10, mul_zero, zero_mul, zero_add, add_zero] at h01 h10
      have hdiff : M 0 0 - M 1 1 ≠ 0 := fun hd ↦ hreg <| by
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.det_fin_two,
          hm01, hm10, mul_zero, sub_zero]
        have hdm : M 0 0 = M 1 1 := sub_eq_zero.mp hd
        rw [hdm]; ring
      have hx01 : X 0 1 = 0 := by
        have hc : X 0 1 * (M 1 1 - M 0 0) = 0 := by linear_combination h01
        exact (mul_eq_zero.mp hc).resolve_right (fun h ↦ hdiff (by linear_combination -h))
      have hx10 : X 1 0 = 0 := by
        have hc : X 1 0 * (M 0 0 - M 1 1) = 0 := by linear_combination h10
        exact (mul_eq_zero.mp hc).resolve_right hdiff
      refine ⟨X 0 0 - ((X 0 0 - X 1 1) / (M 0 0 - M 1 1)) * M 0 0,
        (X 0 0 - X 1 1) / (M 0 0 - M 1 1), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.isValue, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          ite_true, ite_false, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, mul_one,
          mul_zero, zero_add]
      · ring
      · rw [hm01, mul_zero, hx01]
      · rw [hm10, mul_zero, hx10]
      · apply mul_left_cancel₀ hdiff
        rw [mul_add, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hdiff,
          ← mul_assoc, mul_div_cancel₀ _ hdiff]
        ring

lemma commute_of_commute_regular {E : Type*} [Field E]
    (M X Y : GL (Fin 2) E) (hreg : (M : Matrix (Fin 2) (Fin 2) E).trace ^ 2 ≠ 4 * (M.det : E))
    (hX : X * M = M * X) (hY : Y * M = M * Y) : X * Y = Y * X := by
  obtain ⟨a₁, b₁, hX_eq⟩ := commuting_fin_two_eq_add_smul M.1 X.1 hreg (congrArg Units.val hX)
  obtain ⟨a₂, b₂, hY_eq⟩ := commuting_fin_two_eq_add_smul M.1 Y.1 hreg (congrArg Units.val hY)
  apply Units.ext
  change X.1 * Y.1 = Y.1 * X.1
  rw [hX_eq, hY_eq]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul]
  rw [mul_comm b₁ a₂, mul_comm b₁ b₂]
  module

def twistedCent {E : Type*} [Group E] (σ : E →* E) (γ : E) : Subgroup E where
  carrier := {g | g * γ * (σ g)⁻¹ = γ}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a * b) * γ * (σ (a * b))⁻¹ = γ
    calc (a * b) * γ * (σ (a * b))⁻¹ = a * (b * γ * (σ b)⁻¹) * (σ a)⁻¹ := by
          rw [map_mul, mul_inv_rev]; group
      _ = a * γ * (σ a)⁻¹ := by rw [hb]
      _ = γ := ha
  inv_mem' {a} ha := by
    change a⁻¹ * γ * (σ a⁻¹)⁻¹ = γ
    calc a⁻¹ * γ * (σ a⁻¹)⁻¹ = a⁻¹ * (a * γ * (σ a)⁻¹) * σ a := by
          rw [map_inv, inv_inv, ha]
      _ = γ := by group

lemma Z_gamma_eq_map (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ) :
    let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
    let ι_GL := Matrix.GeneralLinearGroup.map ι
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let Z_γ : Subgroup (GL (Fin 2) (New.LocField w)) :=
      { carrier := {g | g * γ * (σ_loc g)⁻¹ = γ}, one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change (a * b) * γ * (σ_loc (a * b))⁻¹ = γ
          calc (a * b) * γ * (σ_loc (a * b))⁻¹ = a * (b * γ * (σ_loc b)⁻¹) * (σ_loc a)⁻¹ := by
                rw [map_mul, mul_inv_rev]; group
            _ = a * γ * (σ_loc a)⁻¹ := by rw [hb]
            _ = γ := ha
        inv_mem' := fun {a} ha ↦ by
          change a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = γ
          calc a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = a⁻¹ * (a * γ * (σ_loc a)⁻¹) * σ_loc a := by
                rw [map_inv, inv_inv, ha]
            _ = γ := by group }
    Z_γ = (Subgroup.centralizer {δ}).map ι_GL := by
  intro ι ι_GL σ_loc Z_γ
  have hσ_inv : ∀ g : GL (Fin 2) (New.LocField w), σ_loc (σ_loc g) = g := fun g ↦ by
    apply Units.ext; exact Matrix.ext fun i j ↦ locSigma_involutive F hσ hwσ (g i j)
  have hσ_incl : ∀ g : GL (Fin 2) (New.LocField (w.below F)), σ_loc (ι_GL g) = ι_GL g := fun g ↦ by
    apply Units.ext; exact Matrix.ext fun i j ↦ locSigma_comp_locIncl F hwσ (g i j)
  have hreg_w : ((ι_GL δ : GL (Fin 2) (New.LocField w)) :
      Matrix (Fin 2) (Fin 2) (New.LocField w)).trace ^ 2 ≠ 4 * ((ι_GL δ).det : New.LocField w) := by
    intro heq
    apply hreg
    apply ι.injective
    have htr : ((ι_GL δ : GL (Fin 2) (New.LocField w)) :
        Matrix (Fin 2) (Fin 2) (New.LocField w)).trace =
        ι ((δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace) := by
      simp [ι_GL, Matrix.trace, Fin.sum_univ_two]
    have hdet : ((ι_GL δ).det : New.LocField w) = ι (δ.det : New.LocField (w.below F)) :=
      (RingHom.map_det ι δ.1).symm
    rw [map_pow, map_mul, map_ofNat, ← htr, ← hdet]
    exact heq
  have hγ_comm : γ * ι_GL δ = ι_GL δ * γ := by
    have h1 : σ_loc (ι_GL δ) = ι_GL δ := hσ_incl δ
    calc γ * ι_GL δ = γ * σ_loc (ι_GL δ) := by rw [h1]
      _ = γ * σ_loc (γ * σ_loc γ) := by rw [hnorm]
      _ = γ * (σ_loc γ * γ) := by rw [map_mul, hσ_inv]
      _ = (γ * σ_loc γ) * γ := by group
      _ = ι_GL δ * γ := by rw [← hnorm]
  ext g
  simp only [Subgroup.mem_map, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  constructor
  · intro hg
    have hg' : g * γ = γ * σ_loc g := by
      change g * γ * (σ_loc g)⁻¹ = γ at hg
      calc g * γ = (g * γ * (σ_loc g)⁻¹) * σ_loc g := by group
        _ = γ * σ_loc g := by rw [hg]
    have hg_comm : g * ι_GL δ = ι_GL δ * g := by
      calc g * ι_GL δ = g * (γ * σ_loc γ) := by rw [hnorm]
        _ = (g * γ) * σ_loc γ := by group
        _ = (γ * σ_loc g) * σ_loc γ := by rw [hg']
        _ = γ * σ_loc (g * γ) := by rw [map_mul]; group
        _ = γ * σ_loc (γ * σ_loc g) := by rw [hg']
        _ = (γ * σ_loc γ) * g := by rw [map_mul, hσ_inv]; group
        _ = ι_GL δ * g := by rw [← hnorm]
    have hσg_comm : σ_loc g * ι_GL δ = ι_GL δ * σ_loc g := by
      calc σ_loc g * ι_GL δ = σ_loc g * σ_loc (ι_GL δ) := by rw [hσ_incl]
        _ = σ_loc (g * ι_GL δ) := by rw [map_mul]
        _ = σ_loc (ι_GL δ * g) := by rw [hg_comm]
        _ = σ_loc (ι_GL δ) * σ_loc g := by rw [map_mul]
        _ = ι_GL δ * σ_loc g := by rw [hσ_incl]
    have hcomm_gγ : σ_loc g * γ = γ * σ_loc g :=
      commute_of_commute_regular (ι_GL δ) (σ_loc g) γ hreg_w hσg_comm hγ_comm
    have hg_fix : σ_loc g = g := by
      have hmul : g * γ = σ_loc g * γ := hg'.trans hcomm_gγ.symm
      exact (mul_left_injective γ hmul).symm
    have h_entry : ∀ i j : Fin 2, ∃ c : New.LocField (w.below F), g i j = ι c := fun i j ↦ by
      obtain ⟨c, hc⟩ := (fixedPoints_locSigma F hd h2 hσ hwσ (g i j)).mp
        (congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M i j) hg_fix)
      exact ⟨c, hc.symm⟩
    choose M_val_fn hM_val using h_entry
    let M_val : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)) := Matrix.of M_val_fn
    have hdet_ne : M_val.det ≠ 0 := fun hd0 ↦ by
      have h0 : (g.det : New.LocField w) = 0 := by
        have hg_eq : g.1 = M_val.map ι := Matrix.ext fun i j ↦ hM_val i j
        change g.1.det = 0
        rw [hg_eq]
        have hdet_map : (M_val.map ι).det = ι M_val.det := by
          simp [Matrix.det_fin_two]
        rw [hdet_map, hd0, map_zero]
      exact g.det.ne_zero h0
    let h : GL (Fin 2) (New.LocField (w.below F)) := Matrix.GeneralLinearGroup.mk'' M_val hdet_ne.isUnit
    have hh_eq : ι_GL h = g := Units.ext (Matrix.ext fun i j ↦ (hM_val i j).symm)
    refine ⟨h, ?_, hh_eq⟩
    apply Units.ext
    refine Matrix.ext fun i j ↦ ι.injective ?_
    have h1 := congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M i j)
      (by simpa [hh_eq] using hg_comm.symm : ι_GL (δ * h) = ι_GL (h * δ))
    exact h1
  · rintro ⟨h, hh, rfl⟩
    have hh_comm : ι_GL h * ι_GL δ = ι_GL δ * ι_GL h := by
      rw [← map_mul, ← map_mul, hh.symm]
    have hh_γ : ι_GL h * γ = γ * ι_GL h :=
      commute_of_commute_regular (ι_GL δ) (ι_GL h) γ hreg_w hh_comm hγ_comm
    change ι_GL h * γ * (σ_loc (ι_GL h))⁻¹ = γ
    rw [hσ_incl, hh_γ]; group

lemma maxCompactSubgroup_eq_of_isCompact {G : Type*} [Group G] [TopologicalSpace G]
    {Z U₀ : Subgroup G} (hU_le : U₀ ≤ Z) (hU_cpt : IsCompact (U₀ : Set G))
    (hU_max : ∀ V : Subgroup G, V ≤ Z → IsCompact (V : Set G) → V ≤ U₀) :
    maxCompactSubgroup Z = U₀ :=
  le_antisymm (iSup₂_le fun V hV ↦ iSup_le fun hC ↦ hU_max V hV hC)
    (le_iSup₂_of_le U₀ hU_le (le_iSup_of_le hU_cpt le_rfl))

lemma commensIndex_eq_natCard_of_le {G : Type*} [Group G] {A B : Subgroup G}
    (hBA : B ≤ A) : commensIndex A B = (Nat.card (A ⧸ B.subgroupOf A) : ℂ) := by
  have hAB : A ⊓ B = B := inf_of_le_right hBA
  have hB_top : B.subgroupOf B = ⊤ := by
    ext ⟨x, hx⟩; simp
  have h_card1 : Nat.card (B ⧸ B.subgroupOf B) = 1 := by
    rw [hB_top]
    let _ : Unique (B ⧸ (⊤ : Subgroup B)) :=
      ⟨⟨1⟩, fun a ↦ QuotientGroup.induction_on a fun _ ↦ QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩
    exact Nat.card_unique
  rw [commensIndex, hAB, h_card1, Nat.cast_one, div_one]

end Unfolding

end Lib.HilbertGalois.QBCI
