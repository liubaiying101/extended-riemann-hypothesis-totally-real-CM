module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP13
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP18
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP25
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP15
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP31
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

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma base_case_vanishing_of_not_int_det {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k : ℕ) (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (hnot : ¬ (Valued.v (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ≤ 1 ∧
      Valued.v (δ.det : New.LocField (w.below F)) = WithZero.exp (-(k : ℤ)))) :
    let v := w.below F
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let K_v := New.localIntGL (Fin 2) v
    let I_v := localIwahori v
    let Z_γ := twistedCentralizer w hwσ γ
    let Z_δ := Subgroup.centralizer {δ}
    (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      matBallFn w k (q.out⁻¹ * γ * σ_loc q.out)) =
    2 * (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      matBallFn v k (q.out⁻¹ * δ * q.out)) +
    (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
      iwahoriPsi F d w hwσ k (p.out⁻¹ * δ * p.out)) := by
  intro v σ_loc K_w K_v I_v Z_γ Z_δ
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  have htr_det_v {g : GL (Fin 2) (New.LocField v)}
      (hint : ∀ i j : Fin 2, Valued.v ((g⁻¹ * δ * g).1 i j) ≤ 1)
      (hdet : Valued.v ((g⁻¹ * δ * g).det : New.LocField v) = WithZero.exp (-(k : ℤ))) :
      False := by
    apply hnot
    refine ⟨?_, ?_⟩
    · have htr : (δ.1.trace : New.LocField v) = (g⁻¹ * δ * g).1.trace := by
        rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle]
        simp
      rw [htr, Matrix.trace_fin_two]
      exact (Valuation.map_add _ _ _).trans (max_le (hint 0 0) (hint 1 1))
    · have hdet_eq : (g⁻¹ * δ * g).det = δ.det := by
        rw [map_mul, map_mul, map_inv, mul_comm _ δ.det, mul_assoc, inv_mul_cancel, mul_one]
      rwa [hdet_eq] at hdet
  have hTO : ∀ q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      matBallFn w k (q.out⁻¹ * γ * σ_loc q.out) = 0 := fun q ↦ by
    by_contra h0
    let A := q.out⁻¹ * γ * σ_loc q.out
    have hA_ball : (∀ i j : Fin 2, Valued.v (A.1 i j) ≤ 1) ∧
        Valued.v (A.det : New.LocField w) = WithZero.exp (-(k : ℤ)) := by
      dsimp only [matBallFn] at h0
      split_ifs at h0 with h; exact h; exact (h0 rfl).elim
    have hσv : ∀ x : New.LocField w,
        Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ x) = Valued.v x :=
      New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective
    have hσA_ball : (∀ i j : Fin 2, Valued.v ((σ_loc A).1 i j) ≤ 1) ∧
        Valued.v ((σ_loc A).det : New.LocField w) = WithZero.exp (-(k : ℤ)) := by
      refine ⟨fun i j ↦ ?_, ?_⟩
      · change Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ (A.1 i j)) ≤ 1
        rw [hσv]; exact hA_ball.1 i j
      · change Valued.v ((σ_loc A).1.det) = WithZero.exp (-(k : ℤ))
        have hdet : (σ_loc A).1.det = New.locMap (quadExtGalAut F d).toRingHom hwσ A.1.det := by
          simp [σ_loc, Matrix.GeneralLinearGroup.map, Matrix.det_fin_two, map_sub, map_mul]
        rw [hdet, hσv]; exact hA_ball.2
    have hprod : A * σ_loc A = q.out⁻¹ * ι_loc δ * q.out := by
      have hσq : σ_loc (σ_loc q.out) = q.out := gl_map_gal_sq hσ w hwσ q.out
      calc A * σ_loc A
          = (q.out⁻¹ * γ * σ_loc q.out) * ((σ_loc q.out)⁻¹ * σ_loc γ * σ_loc (σ_loc q.out)) := by
              dsimp only [A]; rw [map_mul, map_mul, map_inv]
        _ = q.out⁻¹ * (γ * σ_loc γ) * q.out := by rw [hσq]; group
        _ = q.out⁻¹ * ι_loc δ * q.out := by rw [← hnorm]
    apply hnot
    refine ⟨?_, ?_⟩
    · have htr : ι δ.1.trace = (A * σ_loc A).1.trace := by
        have h1 : ι δ.1.trace = (ι_loc δ).1.trace := by
          simp [ι_loc, Matrix.trace_fin_two, map_add]
        have h2 : (ι_loc δ).1.trace = (q.out⁻¹ * ι_loc δ * q.out).1.trace := by
          rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle]
          simp
        rw [h1, h2, hprod]
      have hv_ι : Valued.v (ι δ.1.trace) ≤ 1 := by
        rw [htr, Units.val_mul, Matrix.trace_fin_two]
        exact (Valuation.map_add _ _ _).trans (max_le
          (v_mat_mul_le w hA_ball.1 hσA_ball.1 0 0) (v_mat_mul_le w hA_ball.1 hσA_ball.1 1 1))
      rw [v_locMap_ram_eq_sq w hram] at hv_ι
      by_contra! hgt
      have : (1 : WithZero (Multiplicative ℤ)) < Valued.v δ.1.trace ^ 2 := by
        rw [pow_two]; simpa using mul_lt_mul'' hgt hgt
      exact not_lt_of_ge hv_ι this
    · have hdet_eq : ι (δ.det : New.LocField v) = ((A * σ_loc A).det : New.LocField w) := by
        have h1 : ι (δ.det : New.LocField v) = ((ι_loc δ).det : New.LocField w) := by
          simp [ι_loc, Matrix.GeneralLinearGroup.map, Matrix.det_fin_two, map_sub, map_mul]
        have h2 : (ι_loc δ).det = (q.out⁻¹ * ι_loc δ * q.out).det := by
          rw [map_mul, map_mul, map_inv, mul_comm _ (ι_loc δ).det, mul_assoc, inv_mul_cancel, mul_one]
        rw [h1, h2, hprod]
      have hv_ι : Valued.v (ι (δ.det : New.LocField v)) = WithZero.exp (-2 * (k : ℤ)) := by
        rw [hdet_eq, map_mul, Units.val_mul, map_mul, hA_ball.2, hσA_ball.2, ← WithZero.exp_add]
        congr 1; omega
      rw [v_locMap_ram_eq_sq w hram] at hv_ι
      have h0 : Valued.v (δ.det : New.LocField v) ≠ 0 :=
        Valued.v.zero_iff.not.mpr δ.det.ne_zero
      obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp h0
      rw [← hm, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_inj] at hv_ι
      have hlog := congrArg Multiplicative.toAdd hv_ι
      simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
      rw [← hm, WithZero.exp, WithZero.coe_inj]
      exact Multiplicative.toAdd.injective (by simp; omega)
  have hOK : ∀ q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      matBallFn v k (q.out⁻¹ * δ * q.out) = 0 := fun q ↦ by
    by_contra h0
    dsimp only [matBallFn] at h0
    split_ifs at h0 with h
    · exact htr_det_v h.1 h.2
    · exact h0 rfl
  have hOI : ∀ p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _),
      iwahoriPsi F d w hwσ k (p.out⁻¹ * δ * p.out) = 0 := fun p ↦ by
    by_contra h0
    obtain ⟨hint, hdet⟩ := iwahoriPsi_support_ball hd hd8 hσ w hwσ hram k _ h0
    exact htr_det_v hint hdet
  simp only [hTO, hOK, hOI, mul_zero, tsum_zero, add_zero]

noncomputable def localIwahoriSwap {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) (c : New.ResField v) : New.localIntGL (Fin 2) v :=
  let m : Matrix (Fin 2) (Fin 2) (New.LocInt v) := !![repRes v c, 1; 1, 0]
  have hdet : IsUnit m.det := by
    rw [Matrix.det_fin_two_of]; simp
  ⟨Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v))
    (Matrix.GeneralLinearGroup.mk'' m hdet),
    Matrix.GeneralLinearGroup.mk'' m hdet, rfl⟩

lemma localIwahoriSwap_entries {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) (c : New.ResField v) :
    (localIwahoriSwap v c).1.1 0 0 = (repRes v c : New.LocInt v) ∧
    (localIwahoriSwap v c).1.1 0 1 = 1 ∧
    (localIwahoriSwap v c).1.1 1 0 = 1 ∧
    (localIwahoriSwap v c).1.1 1 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

lemma localIwahoriSwap_inv_entries {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) (c : New.ResField v) :
    ((localIwahoriSwap v c).1⁻¹).1 0 0 = 0 ∧
    ((localIwahoriSwap v c).1⁻¹).1 0 1 = 1 ∧
    ((localIwahoriSwap v c).1⁻¹).1 1 0 = 1 ∧
    ((localIwahoriSwap v c).1⁻¹).1 1 1 = -(repRes v c : New.LocInt v) := by
  have hinv : ((localIwahoriSwap v c).1⁻¹).1 =
      !![0, 1; 1, -((repRes v c : New.LocInt v) : New.LocField v)] := by
    rw [(Matrix.inv_eq_left_inv (localIwahoriSwap v c).1.inv_mul).symm]
    apply Matrix.inv_eq_right_inv
    obtain ⟨h00, h01, h10, h11⟩ := localIwahoriSwap_entries v c
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11]
  exact ⟨by rw [hinv]; rfl, by rw [hinv]; rfl, by rw [hinv]; rfl, by rw [hinv]; rfl⟩

noncomputable def localIntGLQuotIwahoriEquiv {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) :
    New.localIntGL (Fin 2) v ⧸ (localIwahori v).subgroupOf (New.localIntGL (Fin 2) v) ≃
      Option (New.ResField v) :=
  let K_v := New.localIntGL (Fin 2) v
  let I_v := localIwahori v
  let f : K_v → Option (New.ResField v) := fun k ↦
    if h10 : Valued.v (k.1.1 1 0) < 1 then none
    else
      have hk10 : Valued.v (k.1.1 1 0) = 1 :=
        le_antisymm ((mem_localIntGL_iff_det v k.1).mp k.2 |>.1 1 0) (not_lt.mp h10)
      have hdiv : Valued.v (k.1.1 0 0 / k.1.1 1 0) ≤ 1 := by
        rw [map_div₀, hk10, div_one]
        exact ((mem_localIntGL_iff_det v k.1).mp k.2).1 0 0
      some (IsLocalRing.residue (New.LocInt v) ⟨k.1.1 0 0 / k.1.1 1 0, hdiv⟩)
  have hf_inv (k₁ k₂ : K_v) : f k₁ = f k₂ ↔ k₁⁻¹ * k₂ ∈ I_v.subgroupOf K_v := by
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, InvMemClass.coe_inv, mem_localIwahori_iff]
    change f k₁ = f k₂ ↔ k₁.1⁻¹ * k₂.1 ∈ K_v ∧ Valued.v ((k₁.1⁻¹ * k₂.1).1 1 0) < 1
    have hk_mem : k₁.1⁻¹ * k₂.1 ∈ K_v := K_v.mul_mem (K_v.inv_mem k₁.2) k₂.2
    simp only [hk_mem, true_and]
    have hmul10 : (k₁.1⁻¹ * k₂.1).1 1 0 =
        ((k₁.1.det : New.LocField v))⁻¹ * (-k₁.1.1 1 0 * k₂.1.1 0 0 + k₁.1.1 0 0 * k₂.1.1 1 0) := by
      have hk1_inv : k₁.1⁻¹.1 = k₁.1.1⁻¹ := (Matrix.inv_eq_left_inv k₁.1.inv_mul).symm
      rw [Units.val_mul, hk1_inv, Matrix.inv_def, Matrix.adjugate_fin_two]
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, smul_eq_mul]
      ring
    have hdet1 : Valued.v (k₁.1.det : New.LocField v) = 1 :=
      ((mem_localIntGL_iff_det v k₁.1).mp k₁.2).2
    have hlt_iff : Valued.v ((k₁.1⁻¹ * k₂.1).1 1 0) < 1 ↔
        Valued.v (-k₁.1.1 1 0 * k₂.1.1 0 0 + k₁.1.1 0 0 * k₂.1.1 1 0) < 1 := by
      rw [hmul10, map_mul, map_inv₀, hdet1, inv_one, one_mul]
    rw [hlt_iff]
    have hk1_int := (mem_localIntGL_iff_det v k₁.1).mp k₁.2
    have hk2_int := (mem_localIntGL_iff_det v k₂.1).mp k₂.2
    dsimp only [f]
    by_cases h1 : Valued.v (k₁.1.1 1 0) < 1 <;> by_cases h2 : Valued.v (k₂.1.1 1 0) < 1
    · simp only [h1, h2, ↓reduceDIte, true_iff]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt
        (by
          have h1n : Valued.v (-k₁.1.1 1 0) < 1 := by rw [Valuation.map_neg]; exact h1
          exact val_mul_lt_one_of_lt_of_le Valued.v h1n (hk2_int.1 0 0))
        (val_mul_lt_one_of_le_of_lt Valued.v (hk1_int.1 0 0) h2))
    · have hk1_00 : Valued.v (k₁.1.1 0 0) = 1 :=
        (localIwahori_diag_v_eq_one ((mem_localIwahori_iff v k₁.1).mpr ⟨k₁.2, h1⟩)).1
      have hk2_10 : Valued.v (k₂.1.1 1 0) = 1 := le_antisymm (hk2_int.1 1 0) (not_lt.mp h2)
      simp only [h1, h2, ↓reduceDIte, reduceCtorEq, false_iff, not_lt]
      have hterm1 : Valued.v (-k₁.1.1 1 0 * k₂.1.1 0 0) < 1 := by
        have h1n : Valued.v (-k₁.1.1 1 0) < 1 := by rw [Valuation.map_neg]; exact h1
        exact val_mul_lt_one_of_lt_of_le Valued.v h1n (hk2_int.1 0 0)
      have hterm2 : Valued.v (k₁.1.1 0 0 * k₂.1.1 1 0) = 1 := by
        rw [map_mul, hk1_00, hk2_10, mul_one]
      rw [add_comm, Valued.v.map_add_of_distinct_val (by rw [hterm2]; exact hterm1.ne'), hterm2]
      exact le_max_left _ _
    · have hk1_10 : Valued.v (k₁.1.1 1 0) = 1 := le_antisymm (hk1_int.1 1 0) (not_lt.mp h1)
      have hk2_00 : Valued.v (k₂.1.1 0 0) = 1 :=
        (localIwahori_diag_v_eq_one ((mem_localIwahori_iff v k₂.1).mpr ⟨k₂.2, h2⟩)).1
      simp only [h1, h2, ↓reduceDIte, reduceCtorEq, false_iff, not_lt]
      have hterm1 : Valued.v (-k₁.1.1 1 0 * k₂.1.1 0 0) = 1 := by
        rw [map_mul, Valuation.map_neg, hk1_10, hk2_00, mul_one]
      have hterm2 : Valued.v (k₁.1.1 0 0 * k₂.1.1 1 0) < 1 :=
        val_mul_lt_one_of_le_of_lt Valued.v (hk1_int.1 0 0) h2
      rw [Valued.v.map_add_of_distinct_val (by rw [hterm1]; exact hterm2.ne'), hterm1]
      exact le_max_left _ _
    · have hk1_10 : Valued.v (k₁.1.1 1 0) = 1 := le_antisymm (hk1_int.1 1 0) (not_lt.mp h1)
      have hk2_10 : Valued.v (k₂.1.1 1 0) = 1 := le_antisymm (hk2_int.1 1 0) (not_lt.mp h2)
      have hne1 : k₁.1.1 1 0 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [hk1_10]; exact one_ne_zero)
      have hne2 : k₂.1.1 1 0 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [hk2_10]; exact one_ne_zero)
      simp only [h1, h2, ↓reduceDIte, Option.some.injEq]
      rw [← v_sub_lt_one_iff_residue_eq v]
      have hsub : k₁.1.1 0 0 / k₁.1.1 1 0 - k₂.1.1 0 0 / k₂.1.1 1 0 =
          (-k₁.1.1 1 0 * k₂.1.1 0 0 + k₁.1.1 0 0 * k₂.1.1 1 0) / (k₁.1.1 1 0 * k₂.1.1 1 0) := by
        field_simp [hne1, hne2]; ring
      change Valued.v (k₁.1.1 0 0 / k₁.1.1 1 0 - k₂.1.1 0 0 / k₂.1.1 1 0) < 1 ↔ _
      rw [hsub, map_div₀, map_mul, hk1_10, hk2_10, mul_one, div_one]
  { toFun := Quotient.lift f fun a b h ↦ (hf_inv a b).mpr (QuotientGroup.leftRel_apply.mp h)
    invFun := fun o ↦ o.elim (QuotientGroup.mk 1) (fun c ↦ QuotientGroup.mk (localIwahoriSwap v c))
    left_inv := Quotient.ind fun k ↦ by
      change (f k).elim (QuotientGroup.mk 1) (fun c ↦ QuotientGroup.mk (localIwahoriSwap v c)) =
        QuotientGroup.mk k
      dsimp only [f]
      split_ifs with h10
      · exact QuotientGroup.eq.mpr ((hf_inv 1 k).mp (by simp [f, h10]))
      · have hk10 : Valued.v (k.1.1 1 0) = 1 :=
          le_antisymm ((mem_localIntGL_iff_det v k.1).mp k.2 |>.1 1 0) (not_lt.mp h10)
        have hdiv_mem : Valued.v (k.1.1 0 0 / k.1.1 1 0) ≤ 1 := by
          rw [map_div₀, hk10, div_one]
          exact ((mem_localIntGL_iff_det v k.1).mp k.2).1 0 0
        let c₀ : New.ResField v :=
          IsLocalRing.residue (New.LocInt v) ⟨k.1.1 0 0 / k.1.1 1 0, hdiv_mem⟩
        refine QuotientGroup.eq.mpr ((hf_inv (localIwahoriSwap v c₀) k).mp ?_)
        obtain ⟨hs00, _, hs10, _⟩ := localIwahoriSwap_entries v c₀
        have h10_s : ¬ Valued.v ((localIwahoriSwap v c₀).1.1 1 0) < 1 := by
          rw [hs10]; simp
        dsimp only [f]
        simp only [h10_s, h10, ↓reduceDIte, Option.some.injEq]
        simp only [hs00, hs10, div_one]
        exact residue_repRes v c₀
    right_inv := fun o ↦ by
      cases o with
      | none =>
        change f 1 = none
        dsimp only [f]
        simp
      | some c =>
        change f (localIwahoriSwap v c) = some c
        obtain ⟨hs00, _, hs10, _⟩ := localIwahoriSwap_entries v c
        have h10_s : ¬ Valued.v ((localIwahoriSwap v c).1.1 1 0) < 1 := by
          rw [hs10]; simp
        dsimp only [f]
        simp only [h10_s, ↓reduceDIte, Option.some.injEq]
        simp only [hs00, hs10, div_one]
        exact residue_repRes v c }

lemma val_root_le_one_of_trace_det {K : Type*} [Field K]
    {v : Valuation K (WithZero (Multiplicative ℤ))} {tr dt lam : K}
    (htr : v tr ≤ 1) (hdt : v dt ≤ 1) (hroot : lam ^ 2 - tr * lam + dt = 0) :
    v lam ≤ 1 := by
  by_contra! hgt
  have heq : lam ^ 2 = tr * lam - dt := by linear_combination hroot
  have h1 : v (tr * lam) < v (lam ^ 2) := by
    rw [map_mul, pow_two, map_mul]
    calc v tr * v lam ≤ 1 * v lam := mul_le_mul_of_nonneg_right htr zero_le
      _ < v lam * v lam := mul_lt_mul_of_pos_right hgt (zero_lt_one.trans hgt)
  have h2 : v dt < v (lam ^ 2) := by
    rw [pow_two]
    exact hdt.trans_lt (by simpa using mul_lt_mul'' hgt hgt)
  have hlt : v (tr * lam - dt) < v (lam ^ 2) := by
    rw [sub_eq_add_neg]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt h1 (by rw [Valuation.map_neg]; exact h2))
  rw [← heq] at hlt
  exact lt_irrefl _ hlt

lemma finPlace_q_pos {K : Type} [Field K] [NumberField K] (u : New.FinPlace K) : 0 < u.q := by
  rw [← New.card_ResField]
  exact Nat.card_pos

noncomputable def addQuotientEquivOfAddEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (H : AddSubgroup A) : (A ⧸ H) ≃+ (B ⧸ H.map e.toAddMonoidHom) where
  toFun := QuotientAddGroup.map H (H.map e.toAddMonoidHom) e.toAddMonoidHom
    (fun _ hx ↦ AddSubgroup.mem_map_of_mem _ hx)
  invFun := QuotientAddGroup.map (H.map e.toAddMonoidHom) H e.symm.toAddMonoidHom
    (fun _ hy ↦ by rcases hy with ⟨x, hx, rfl⟩; simpa using hx)
  left_inv := Quotient.ind fun x ↦ by
    change QuotientAddGroup.mk (e.symm (e x)) = QuotientAddGroup.mk x
    rw [e.symm_apply_apply]
  right_inv := Quotient.ind fun y ↦ by
    change QuotientAddGroup.mk (e (e.symm y)) = QuotientAddGroup.mk y
    rw [e.apply_symm_apply]
  map_add' := map_add _

noncomputable def addQuotientProdEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (H : AddSubgroup A) (K : AddSubgroup B) : ((A ⧸ H) × (B ⧸ K)) ≃ (A × B) ⧸ H.prod K where
  toFun p := Quotient.liftOn₂ p.1 p.2 (fun a b ↦ QuotientAddGroup.mk (a, b))
    (fun _ _ _ _ ha hb ↦ QuotientAddGroup.eq.mpr ⟨QuotientAddGroup.leftRel_apply.mp ha,
      QuotientAddGroup.leftRel_apply.mp hb⟩)
  invFun := Quotient.lift (fun p ↦ (QuotientAddGroup.mk p.1, QuotientAddGroup.mk p.2))
    (fun _ _ hp ↦ by
      obtain ⟨h1, h2⟩ := QuotientAddGroup.leftRel_apply.mp hp
      exact Prod.ext (QuotientAddGroup.eq.mpr h1) (QuotientAddGroup.eq.mpr h2))
  left_inv := fun ⟨p₁, p₂⟩ ↦ Quotient.inductionOn₂ p₁ p₂ fun _ _ ↦ rfl
  right_inv := Quotient.ind fun ⟨_, _⟩ ↦ rfl

def locIntBallSubgroup {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) (n : ℤ) : AddSubgroup (New.LocField u) where
  carrier := {x | Valued.v x ≤ WithZero.exp (-n)}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change Valued.v (a + b) ≤ WithZero.exp (-n)
    exact (Valuation.map_add _ a b).trans (max_le ha hb)
  neg_mem' {a} ha := by
    change Valued.v (-a) ≤ WithZero.exp (-n)
    rw [Valuation.map_neg]
    exact ha

lemma mem_locIntBallSubgroup {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) (n : ℤ) {x : New.LocField u} :
    x ∈ locIntBallSubgroup u n ↔ Valued.v x ≤ WithZero.exp (-n) := Iff.rfl

lemma mem_locIntBallSubgroup_zero {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) {x : New.LocField u} :
    x ∈ locIntBallSubgroup u 0 ↔ Valued.v x ≤ 1 := by
  change Valued.v x ≤ WithZero.exp (-(0 : ℤ)) ↔ _
  rw [neg_zero, WithZero.exp_zero]

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
