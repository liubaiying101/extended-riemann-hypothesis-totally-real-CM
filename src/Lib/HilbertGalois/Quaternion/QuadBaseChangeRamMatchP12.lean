module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP11
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section UniformRecurrence
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma matBallFn_recurrence {K : Type} [Field K] [NumberField K] (u : New.FinPlace K) :
    (∀ g, localConv u (New.localIntGL (Fin 2) u) (localSphericalHeckeT u) (matBallFn u 0) g =
      matBallFn u 1 g) ∧
    (∀ (k : ℕ) (_ : 1 ≤ k) (g : GL (Fin 2) (New.LocField u)),
      localConv u (New.localIntGL (Fin 2) u) (localSphericalHeckeT u) (matBallFn u k) g =
        matBallFn u (k + 1) g + (u.q : ℂ) * shiftOp u 1 (matBallFn u (k - 1)) g) := by
  let K_u := New.localIntGL (Fin 2) u
  let k := New.ResField u
  let ϖ : (New.LocField u)ˣ := New.uniformizer u
  have hT_eq : localSphericalHeckeT u = matBallFn u 1 := funext fun g ↦ (matBallFn_one u g).symm
  have h0_eq : ∀ g, localConv u K_u (localSphericalHeckeT u) (matBallFn u 0) g = matBallFn u 1 g := by
    intro g
    simp only [localConv, matBallFn_zero]
    have huniq : ∀ r : GL (Fin 2) (New.LocField u) ⧸ K_u,
        r ≠ QuotientGroup.mk g →
          localSphericalHeckeT u r.out * (if r.out⁻¹ * g ∈ K_u then (1 : ℂ) else 0) = 0 := by
      intro r hr
      have hnot : r.out⁻¹ * g ∉ K_u := fun hmem ↦ by
        apply hr
        have hmk : QuotientGroup.mk r.out = QuotientGroup.mk g := QuotientGroup.eq.mpr hmem
        exact (Quotient.out_eq' r).symm.trans hmk
      simp [hnot]
    rw [tsum_eq_single (QuotientGroup.mk g) huniq]
    have hmem : (QuotientGroup.mk g : GL (Fin 2) (New.LocField u) ⧸ K_u).out⁻¹ * g ∈ K_u :=
      QuotientGroup.eq.mp (Quotient.out_eq' (QuotientGroup.mk g))
    simp only [hmem, ↓reduceIte, mul_one]
    have hmk_eq : (QuotientGroup.mk g : GL (Fin 2) (New.LocField u) ⧸ K_u).out =
        1 * g * ((QuotientGroup.mk g : GL (Fin 2) (New.LocField u) ⧸ K_u).out⁻¹ * g)⁻¹ := by group
    rw [hT_eq, hmk_eq, matBallFn_biinv u 1 g 1 _ K_u.one_mem (K_u.inv_mem hmem)]
  refine ⟨h0_eq, fun n hn g ↦ ?_⟩
  let glT (x : GL (Fin 2) (New.LocField u)) : GL (Fin 2) (New.LocField u) :=
    Matrix.GeneralLinearGroup.mk'' x.1ᵀ (by rw [Matrix.det_transpose]; exact x.det.isUnit)
  have hglT_basic (x : GL (Fin 2) (New.LocField u)) :
      glT x ∈ New.basicDoubleCoset (Fin 2) u 1 ↔ x ∈ New.basicDoubleCoset (Fin 2) u 1 := by
    have h_inv : (glT x)⁻¹.1 = x⁻¹.1ᵀ := by
      apply Matrix.inv_eq_right_inv
      change x.1ᵀ * x⁻¹.1ᵀ = 1
      rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.transpose_one]
    simp only [New.basicDoubleCoset, Set.mem_ofPred_eq]
    rw [h_inv]
    refine and_congr forall_comm (and_congr forall_comm ?_)
    simp [glT, Matrix.det_transpose]
  have hglT_K (x : GL (Fin 2) (New.LocField u)) : glT x ∈ K_u ↔ x ∈ K_u := by
    simp only [K_u, mem_localIntGL_iff_det, glT]
    refine and_congr forall_comm ?_
    simp [Matrix.det_transpose]
  let S₁ : Finset (Submodule k (Fin 2 → k)) :=
    Finset.univ.filter fun U ↦ Module.finrank k U = 1
  let rep (U : Submodule k (Fin 2 → k)) : GL (Fin 2) (New.LocField u) :=
    glT (New.basicCosetRep U)
  have hrep_T (U : Submodule k (Fin 2 → k)) (hU : U ∈ S₁) :
      rep U ∈ New.basicDoubleCoset (Fin 2) u 1 := by
    rw [hglT_basic]
    have hfr : Module.finrank k U = 1 := (Finset.mem_filter.mp hU).2
    have hmem := New.basicCosetRep_mem_basicDoubleCoset U
    rwa [hfr] at hmem
  have hrep_inj : Set.InjOn (fun U ↦ (QuotientGroup.mk (rep U) : GL (Fin 2) (New.LocField u) ⧸ K_u))
      (S₁ : Set (Submodule k (Fin 2 → k))) := by
    intro U hU V hV heq
    have hK : (rep U)⁻¹ * rep V ∈ K_u := QuotientGroup.eq.mp heq
    have hK' : New.basicCosetRep V * (New.basicCosetRep U)⁻¹ ∈ K_u := by
      rw [← hglT_K]
      have hid : glT (New.basicCosetRep V * (New.basicCosetRep U)⁻¹) = (rep U)⁻¹ * rep V := by
        apply Units.ext
        change (New.basicCosetRep V * (New.basicCosetRep U)⁻¹).1ᵀ = ((rep U)⁻¹ * rep V).1
        rw [Units.val_mul, Matrix.transpose_mul]
        congr 1
        refine (Matrix.inv_eq_right_inv ?_).symm
        change (rep U).1 * ((New.basicCosetRep U)⁻¹).1ᵀ = 1
        change (New.basicCosetRep U).1ᵀ * ((New.basicCosetRep U)⁻¹).1ᵀ = 1
        rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.transpose_one]
      rw [hid]; exact hK
    have hU' := hrep_T U hU
    have hV' := hrep_T V hV
    rw [hglT_basic] at hU' hV'
    have hker := (New.mul_inv_mem_localIntGL_iff hV' hU').mp hK'
    rw [New.residueKer_basicCosetRep, New.residueKer_basicCosetRep] at hker
    exact hker.symm
  let r_map (U : Submodule k (Fin 2 → k)) : GL (Fin 2) (New.LocField u) ⧸ K_u :=
    QuotientGroup.mk (rep U)
  have hcover : ∀ r : GL (Fin 2) (New.LocField u) ⧸ K_u,
      localSphericalHeckeT u r.out * matBallFn u n (r.out⁻¹ * g) ≠ 0 →
        ∃ U ∈ S₁, r_map U = r := by
    intro r hr
    have hT1 : localSphericalHeckeT u r.out ≠ 0 := left_ne_zero_of_mul hr
    have hr_mem : r.out ∈ New.basicDoubleCoset (Fin 2) u 1 := by
      rw [hT_eq, matBallFn] at hT1; split_ifs at hT1 with h
      · exact mem_basicDoubleCoset_one_of_val u h.1 (by simpa using h.2)
      · exact absurd rfl hT1
    have hglT_mem : glT r.out ∈ New.basicDoubleCoset (Fin 2) u 1 := (hglT_basic r.out).mpr hr_mem
    let U := New.residueKer (glT r.out).val
    have hU : U ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, New.finrank_residueKer hglT_mem⟩
    refine ⟨U, hU, ?_⟩
    have hU_mem := New.basicCosetRep_mem_basicDoubleCoset U
    have hKU : glT r.out * (New.basicCosetRep U)⁻¹ ∈ K_u :=
      (New.mul_inv_mem_localIntGL_iff hglT_mem hU_mem).mpr (New.residueKer_basicCosetRep U).symm
    have hKU' : (rep U)⁻¹ * r.out ∈ K_u := by
      have hid : glT (glT r.out * (New.basicCosetRep U)⁻¹) = (rep U)⁻¹ * r.out := by
        apply Units.ext
        change (glT r.out * (New.basicCosetRep U)⁻¹).1ᵀ = ((rep U)⁻¹ * r.out).1
        rw [Units.val_mul, Matrix.transpose_mul]
        have heq1 : ((New.basicCosetRep U)⁻¹).1ᵀ = (rep U)⁻¹.1 := by
          refine (Matrix.inv_eq_right_inv ?_).symm
          change (rep U).1 * ((New.basicCosetRep U)⁻¹).1ᵀ = 1
          change (New.basicCosetRep U).1ᵀ * ((New.basicCosetRep U)⁻¹).1ᵀ = 1
          rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.transpose_one]
        rw [heq1]; rfl
      rw [← hid, hglT_K]; exact hKU
    have hmk : (QuotientGroup.mk (rep U) : GL (Fin 2) (New.LocField u) ⧸ K_u) =
        QuotientGroup.mk r.out := QuotientGroup.eq.mpr hKU'
    exact hmk.trans (Quotient.out_eq' r)
  have hsum_conv : localConv u K_u (localSphericalHeckeT u) (matBallFn u n) g =
      ∑ U ∈ S₁, matBallFn u n ((rep U)⁻¹ * g) := by
    rw [localConv, tsum_eq_sum (s := S₁.image r_map) fun r hr ↦ by
      by_contra h0
      obtain ⟨U, hU, rfl⟩ := hcover r h0
      exact hr (Finset.mem_image_of_mem _ hU)]
    rw [Finset.sum_image hrep_inj]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    have hmem_K : (rep U)⁻¹ * (r_map U).out ∈ K_u :=
      QuotientGroup.eq.mp (Quotient.out_eq' (r_map U)).symm
    have hT_val : localSphericalHeckeT u (r_map U).out = 1 := by
      have h_eq : (r_map U).out = 1 * rep U * ((rep U)⁻¹ * (r_map U).out) := by group
      rw [hT_eq, h_eq, matBallFn_biinv u 1 _ 1 _ K_u.one_mem hmem_K]
      have hrep_m := hrep_T U hU
      rw [matBallFn]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hrep_m.1, hrep_m.2.2⟩ h
    have hm_val : matBallFn u n ((r_map U).out⁻¹ * g) = matBallFn u n ((rep U)⁻¹ * g) := by
      have h_eq : (r_map U).out⁻¹ * g = ((rep U)⁻¹ * (r_map U).out)⁻¹ * ((rep U)⁻¹ * g) * 1 := by group
      rw [h_eq, matBallFn_biinv u n _ _ 1 (K_u.inv_mem hmem_K) K_u.one_mem]
    rw [hT_val, one_mul, hm_val]
  rw [hsum_conv]
  have heval (U : Submodule k (Fin 2 → k)) (hU : U ∈ S₁) :
      matBallFn u n ((rep U)⁻¹ * g) =
        if (∀ i j : Fin 2, Valued.v (g.1 i j) ≤ 1) ∧
            Valued.v (g.det : New.LocField u) = WithZero.exp (-((n + 1 : ℕ) : ℤ)) ∧
            U ≤ New.residueKer g.1ᵀ
        then (1 : ℂ) else 0 := by
    have hdet_rep : Valued.v ((rep U).det : New.LocField u) = WithZero.exp (-1) := (hrep_T U hU).2.2
    have hdet_iff : Valued.v (((rep U)⁻¹ * g).det : New.LocField u) = WithZero.exp (-(n : ℤ)) ↔
        Valued.v (g.det : New.LocField u) = WithZero.exp (-((n + 1 : ℕ) : ℤ)) := by
      rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hdet_rep,
        show (-((n + 1 : ℕ) : ℤ)) = -(1 : ℤ) + -(n : ℤ) by omega, WithZero.exp_add]
      constructor <;> intro h
      · calc Valued.v (g.det : New.LocField u)
            = WithZero.exp (-1) * (WithZero.exp (-1))⁻¹ * Valued.v (g.det : New.LocField u) := by
                rw [mul_inv_cancel₀ WithZero.exp_ne_zero, one_mul]
          _ = WithZero.exp (-1) * ((WithZero.exp (-1))⁻¹ * Valued.v (g.det : New.LocField u)) := by
                rw [mul_assoc]
          _ = WithZero.exp (-1) * WithZero.exp (-(n : ℤ)) := by rw [h]
      · rw [h, ← mul_assoc, inv_mul_cancel₀ WithZero.exp_ne_zero, one_mul]
    have hint_iff : (∀ i j : Fin 2, Valued.v (((rep U)⁻¹ * g).1 i j) ≤ 1) ↔
        (∀ i j : Fin 2, Valued.v (g.1 i j) ≤ 1) ∧ U ≤ New.residueKer g.1ᵀ := by
      have htrans : ((rep U)⁻¹ * g).1ᵀ = g.1ᵀ * (New.basicCosetRep U)⁻¹.1 := by
        rw [Units.val_mul, Matrix.transpose_mul]
        congr 1
        have hmul1 : ((rep U)⁻¹).1ᵀ * (New.basicCosetRep U).1 = 1 := by
          change ((rep U)⁻¹).1ᵀ * (rep U).1ᵀ = 1
          rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one]
        calc ((rep U)⁻¹).1ᵀ
            = ((rep U)⁻¹).1ᵀ * 1 := (Matrix.mul_one _).symm
          _ = ((rep U)⁻¹).1ᵀ * ((New.basicCosetRep U).1 * (New.basicCosetRep U)⁻¹.1) := by
                rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          _ = (((rep U)⁻¹).1ᵀ * (New.basicCosetRep U).1) * (New.basicCosetRep U)⁻¹.1 :=
                (Matrix.mul_assoc _ _ _).symm
          _ = 1 * (New.basicCosetRep U)⁻¹.1 := by rw [hmul1]
          _ = (New.basicCosetRep U)⁻¹.1 := Matrix.one_mul _
      have h_all : (∀ i j : Fin 2, Valued.v (((rep U)⁻¹ * g).1 i j) ≤ 1) ↔
          (∀ i j : Fin 2, Valued.v ((g.1ᵀ * (New.basicCosetRep U)⁻¹.1) i j) ≤ 1) := by
        rw [← htrans]; exact forall_comm
      rw [h_all, New.v_mul_inv_le_one_iff (New.basicCosetRep_mem_basicDoubleCoset U),
        New.residueKer_basicCosetRep U]
      exact and_congr forall_comm Iff.rfl
    have heq_cond : ((∀ i j : Fin 2, Valued.v (((rep U)⁻¹ * g).1 i j) ≤ 1) ∧
          Valued.v (((rep U)⁻¹ * g).det : New.LocField u) = WithZero.exp (-(n : ℤ))) ↔
        ((∀ i j : Fin 2, Valued.v (g.1 i j) ≤ 1) ∧
          Valued.v (g.det : New.LocField u) = WithZero.exp (-((n + 1 : ℕ) : ℤ)) ∧
          U ≤ New.residueKer g.1ᵀ) := by
      rw [hint_iff, hdet_iff]; tauto
    exact if_congr heq_cond rfl rfl
  have hsum_filt : (∑ U ∈ S₁, matBallFn u n ((rep U)⁻¹ * g)) =
      if (∀ i j : Fin 2, Valued.v (g.1 i j) ≤ 1) ∧
          Valued.v (g.det : New.LocField u) = WithZero.exp (-((n + 1 : ℕ) : ℤ))
      then ((S₁.filter fun U ↦ U ≤ New.residueKer g.1ᵀ).card : ℂ) else 0 := by
    by_cases hc : (∀ i j : Fin 2, Valued.v (g.1 i j) ≤ 1) ∧
        Valued.v (g.det : New.LocField u) = WithZero.exp (-((n + 1 : ℕ) : ℤ))
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]
      have h_ind : ∀ U ∈ S₁, matBallFn u n ((rep U)⁻¹ * g) =
          if U ≤ New.residueKer g.1ᵀ then (1 : ℂ) else 0 := fun U hU ↦ by
        rw [heval U hU]
        exact if_congr ⟨fun h ↦ h.2.2, fun h ↦ ⟨hc.1, hc.2, h⟩⟩ rfl rfl
      rw [Finset.sum_congr rfl h_ind, Finset.sum_boole]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
      refine Finset.sum_eq_zero fun U hU ↦ ?_
      rw [heval U hU]
      exact ite_eq_right_iff.mpr fun ⟨h1, h2, _⟩ ↦ False.elim (hc ⟨h1, h2⟩)
  rw [hsum_filt]
  let s_u := Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ
  have hs_inv_entry (i j : Fin 2) : (s_u⁻¹ * g).1 i j = (ϖ : New.LocField u)⁻¹ * g.1 i j := by
    simp [s_u, Matrix.GeneralLinearGroup.scalar]
  have hs_inv_det : ((s_u⁻¹ * g).det : New.LocField u) =
      ((ϖ : New.LocField u)⁻¹) ^ 2 * (g.det : New.LocField u) := by
    simp [s_u, sq, mul_assoc]
  by_cases hc : (∀ i j : Fin 2, Valued.v (g.1 i j) ≤ 1) ∧
      Valued.v (g.det : New.LocField u) = WithZero.exp (-((n + 1 : ℕ) : ℤ))
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]
    have hball_succ : matBallFn u (n + 1) g = 1 :=
      ite_eq_left_iff.mpr (fun h ↦ absurd hc h)
    rw [hball_succ]
    by_cases hlt : ∀ i j : Fin 2, Valued.v (g.1 i j) < 1
    · have hshift : shiftOp u 1 (matBallFn u (n - 1)) g = 1 := by
        simp only [shiftOp, one_mul, matBallFn]
        refine ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨fun i j ↦ ?_, ?_⟩ hnot
        · rw [hs_inv_entry, map_mul, map_inv₀, New.v_uniformizer u]
          have hle : Valued.v (g.1 i j) ≤ WithZero.exp (-1) := by
            obtain h0 | hne := eq_or_ne (Valued.v (g.1 i j)) 0
            · rw [h0]; exact zero_le
            · obtain ⟨γ, hγ⟩ := WithZero.ne_zero_iff_exists.mp hne
              have hlt' := hlt i j
              rw [← hγ, WithZero.coe_lt_one] at hlt'
              rw [← hγ, WithZero.exp, WithZero.coe_le_coe]
              change Multiplicative.toAdd γ ≤ -1
              have : Multiplicative.toAdd γ < 0 := hlt'
              omega
          calc (WithZero.exp (-1))⁻¹ * Valued.v (g.1 i j)
              ≤ (WithZero.exp (-1))⁻¹ * WithZero.exp (-1) := mul_le_mul_of_nonneg_left hle zero_le
            _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
        · rw [hs_inv_det, map_mul, map_pow, map_inv₀, New.v_uniformizer u, hc.2, WithZero.exp_neg,
            inv_inv, sq, ← WithZero.exp_add, ← WithZero.exp_add]
          congr 1; omega
      rw [hshift, mul_one]
      have hker_top : New.residueKer g.1ᵀ = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro v
        dsimp only [New.residueKer]
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map_apply, Matrix.transpose_apply]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [(New.residueOrZero_eq_zero_iff_lt (hc.1 j i)).mpr (hlt j i), zero_mul]
      rw [hker_top]
      have hfilt : S₁.filter (fun U ↦ U ≤ (⊤ : Submodule k (Fin 2 → k))) = S₁ :=
        Finset.filter_true_of_mem fun _ _ ↦ le_top
      rw [hfilt, card_finrank_one_submodules u]
      push_cast; ring
    · push Not at hlt
      obtain ⟨i₀, j₀, hge⟩ := hlt
      have hv_eq : Valued.v (g.1 i₀ j₀) = 1 := le_antisymm (hc.1 i₀ j₀) hge
      have hshift : shiftOp u 1 (matBallFn u (n - 1)) g = 0 := by
        simp only [shiftOp, one_mul, matBallFn]
        refine ite_eq_right_iff.mpr fun h ↦ ?_
        have h1 := h.1 i₀ j₀
        rw [hs_inv_entry, map_mul, map_inv₀, New.v_uniformizer u, hv_eq, mul_one] at h1
        have h_lt1 : (1 : WithZero (Multiplicative ℤ)) < (WithZero.exp (-1))⁻¹ := by
          rw [← WithZero.exp_neg, neg_neg]
          exact WithZero.one_lt_exp_iff.mpr (by omega)
        exact False.elim (not_le_of_gt h_lt1 h1)
      rw [hshift, mul_zero, add_zero]
      let M : Matrix (Fin 2) (Fin 2) k := g.1ᵀ.map New.residueOrZero
      let W : Submodule k (Fin 2 → k) := New.residueKer g.1ᵀ
      have hM_ne : M ≠ 0 := fun hM0 ↦ by
        have h_entry : M j₀ i₀ = 0 := by rw [hM0]; rfl
        simp only [M, Matrix.map_apply, Matrix.transpose_apply,
          New.residueOrZero_eq_zero_iff_lt (hc.1 i₀ j₀), hv_eq] at h_entry
        exact lt_irrefl _ h_entry
      have hW_ne_top : W ≠ ⊤ := fun htop ↦ by
        have h_in : Pi.single i₀ (1 : k) ∈ W := htop ▸ Submodule.mem_top
        dsimp only [W, New.residueKer] at h_in
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h_in
        have h_val : M.mulVec (Pi.single i₀ (1 : k)) j₀ = 0 := congrFun h_in j₀
        simp only [Matrix.mulVec, dotProduct, M, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.map_apply, Matrix.transpose_apply,
          New.residueOrZero_eq_zero_iff_lt (hc.1 i₀ j₀), hv_eq] at h_val
        exact lt_irrefl _ h_val
      have hM_det : M.det = 0 := by
        have hdet_lt : Valued.v (g.1.det) < 1 := by
          change Valued.v (g.det : New.LocField u) < 1
          rw [hc.2]
          exact WithZero.exp_lt_one_iff.mpr (by omega)
        have h_int : ∀ a b : Fin 2, Valued.v (g.1ᵀ a b) ≤ 1 := fun a b ↦ hc.1 b a
        have hdet_val : M.det = New.residueOrZero (g.1ᵀ.det) := by
          simp only [M, Matrix.det_fin_two, Matrix.map_apply]
          let c (a b : Fin 2) : New.LocInt u := ⟨g.1ᵀ a b, h_int a b⟩
          have h00 : New.residueOrZero (g.1ᵀ 0 0) = IsLocalRing.residue (New.LocInt u) (c 0 0) :=
            New.residueOrZero_coe (c 0 0)
          have h11 : New.residueOrZero (g.1ᵀ 1 1) = IsLocalRing.residue (New.LocInt u) (c 1 1) :=
            New.residueOrZero_coe (c 1 1)
          have h01 : New.residueOrZero (g.1ᵀ 0 1) = IsLocalRing.residue (New.LocInt u) (c 0 1) :=
            New.residueOrZero_coe (c 0 1)
          have h10 : New.residueOrZero (g.1ᵀ 1 0) = IsLocalRing.residue (New.LocInt u) (c 1 0) :=
            New.residueOrZero_coe (c 1 0)
          rw [h00, h11, h01, h10, ← map_mul, ← map_mul, ← map_sub]
          exact (New.residueOrZero_coe (c 0 0 * c 1 1 - c 0 1 * c 1 0)).symm
        rw [hdet_val, Matrix.det_transpose]
        exact New.residueOrZero_eq_zero.mpr hdet_lt.ne
      have hW_ne_bot : W ≠ ⊥ := by
        intro hbot
        have hex_vec : ∃ v : Fin 2 → k, v ≠ 0 ∧ M.mulVec v = 0 := by
          by_cases h0 : M 0 0 = 0 ∧ M 0 1 = 0
          · have hrow1 : ¬(M 1 0 = 0 ∧ M 1 1 = 0) := fun h1 ↦ hM_ne (Matrix.ext fun a b ↦ by
              fin_cases a <;> fin_cases b <;> simp [h0.1, h0.2, h1.1, h1.2])
            refine ⟨![-M 1 1, M 1 0], ?_, funext fun i ↦ ?_⟩
            · intro h; apply hrow1
              exact ⟨by simpa using congrFun h 1, by simpa using neg_eq_zero.mp (by simpa using congrFun h 0)⟩
            · fin_cases i
              · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2]
              · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
          · refine ⟨![-M 0 1, M 0 0], ?_, funext fun i ↦ ?_⟩
            · intro h; apply h0
              exact ⟨by simpa using congrFun h 1, by simpa using neg_eq_zero.mp (by simpa using congrFun h 0)⟩
            · fin_cases i
              · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
              · have hdet2 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by
                  simpa [Matrix.det_fin_two] using hM_det
                simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
                  Matrix.cons_val_one, Pi.zero_apply]
                change M 1 0 * -M 0 1 + M 1 1 * M 0 0 = 0
                linear_combination hdet2
        obtain ⟨v, hv_ne, hv_ker⟩ := hex_vec
        have hv_mem : v ∈ W := by simpa [W, New.residueKer, M] using hv_ker
        rw [hbot] at hv_mem
        exact hv_ne hv_mem
      have hfr_W : Module.finrank k W = 1 := by
        have hlt2 : Module.finrank k W < 2 := by
          have := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hW_ne_top)
          simpa using this
        have hpos : 0 < Module.finrank k W := by
          have := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hW_ne_bot)
          simpa using this
        omega
      have hfilt : S₁.filter (fun U ↦ U ≤ W) = {W} := by
        ext U
        simp only [Finset.mem_filter, S₁, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨hU, hUW⟩ ↦ Submodule.eq_of_le_of_finrank_eq hUW (hU.trans hfr_W.symm),
          fun h ↦ h.symm ▸ ⟨hfr_W, le_rfl⟩⟩
      rw [hfilt, Finset.card_singleton, Nat.cast_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
    have hball_succ : matBallFn u (n + 1) g = 0 := ite_eq_right_iff.mpr (fun h ↦ absurd h hc)
    have hshift : shiftOp u 1 (matBallFn u (n - 1)) g = 0 := by
      simp only [shiftOp, one_mul, matBallFn]
      refine ite_eq_right_iff.mpr fun ⟨hint', hdet'⟩ ↦ False.elim (hc ⟨fun i j ↦ ?_, ?_⟩)
      · have hg_eq : g.1 i j = (ϖ : New.LocField u) * (s_u⁻¹ * g).1 i j := by
          rw [hs_inv_entry, mul_inv_cancel_left₀ ϖ.ne_zero]
        rw [hg_eq, map_mul, New.v_uniformizer u]
        have hϖ_le : (WithZero.exp (-1) : WithZero (Multiplicative ℤ)) ≤ 1 :=
          WithZero.exp_le_one_iff.mpr (by omega)
        calc WithZero.exp (-1) * Valued.v ((s_u⁻¹ * g).1 i j) ≤ 1 * 1 :=
              mul_le_mul' hϖ_le (hint' i j)
          _ = 1 := one_mul 1
      · have hg_det : (g.det : New.LocField u) =
            (ϖ : New.LocField u) ^ 2 * ((s_u⁻¹ * g).det : New.LocField u) := by
          rw [hs_inv_det, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ϖ.ne_zero, one_pow, one_mul]
        rw [hg_det, map_mul, map_pow, New.v_uniformizer u, hdet', sq, ← WithZero.exp_add,
          ← WithZero.exp_add]
        congr 1; omega
    rw [hball_succ, hshift, mul_zero, add_zero]

end UniformRecurrence

section IwahoriAlgebra

open scoped Pointwise

variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

end IwahoriAlgebra

end Lib.HilbertGalois.QBCR
