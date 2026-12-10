module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP32
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP45
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP47
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP51Aux1
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma elliptic_K_and_I_none_sum {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k d_Δ : ℕ) {t Δ : New.LocField (w.below F)}
    (ht_le : Valued.v t ≤ 1) (hΔ_ns : ¬ IsSquare Δ)
    (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (hk_le : k ≤ d_Δ) (hkd : k ≠ d_Δ) (hdet_v : Valued.v (t ^ 2 - Δ) = WithZero.exp (-(k : ℤ)))
    (δ₀ : GL (Fin 2) (New.LocField (w.below F))) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (hm_t_2 : 2 * (k / 2) = k) (_hk_lt : k < d_Δ)
    [inst_α : Fintype {p : Σ m : Fin (d_Δ + 1),
      (locIntBallSubgroup (w.below F) 0) ⧸
        (locIntBallSubgroup (w.below F) (m.val : ℤ)).addSubgroupOf
          (locIntBallSubgroup (w.below F) 0) //
      Valued.v p.2.out.1 ≤ WithZero.exp (-(((p.1.val + 1) / 2 : ℕ) : ℤ))}]
    (hrep_int : ∀ (a : {p : Σ m : Fin (d_Δ + 1),
      (locIntBallSubgroup (w.below F) 0) ⧸
        (locIntBallSubgroup (w.below F) (m.val : ℤ)).addSubgroupOf
          (locIntBallSubgroup (w.below F) 0) //
      Valued.v p.2.out.1 ≤ WithZero.exp (-(((p.1.val + 1) / 2 : ℕ) : ℤ))}),
      ∀ i j : Fin 2, Valued.v (((glUpperBot (w.below F) ((New.uniformizer (w.below F)) ^ (a.1.1.val : ℤ)) 1
        a.1.2.out.1)⁻¹ * δ₀ *
        glUpperBot (w.below F) ((New.uniformizer (w.below F)) ^ (a.1.1.val : ℤ)) 1
          a.1.2.out.1).1 i j) ≤ 1)
    (hrep_det : ∀ (a : {p : Σ m : Fin (d_Δ + 1),
      (locIntBallSubgroup (w.below F) 0) ⧸
        (locIntBallSubgroup (w.below F) (m.val : ℤ)).addSubgroupOf
          (locIntBallSubgroup (w.below F) 0) //
      Valued.v p.2.out.1 ≤ WithZero.exp (-(((p.1.val + 1) / 2 : ℕ) : ℤ))}),
      Valued.v (((glUpperBot (w.below F) ((New.uniformizer (w.below F)) ^ (a.1.1.val : ℤ)) 1
        a.1.2.out.1)⁻¹ * δ₀ *
        glUpperBot (w.below F) ((New.uniformizer (w.below F)) ^ (a.1.1.val : ℤ)) 1
          a.1.2.out.1).det : New.LocField (w.below F)) = WithZero.exp (-(k : ℤ))) :
    let v := w.below F
    let ϖ := New.uniformizer v
    let B₀ := locIntBallSubgroup v 0
    let Q (m : ℕ) := B₀ ⧸ (locIntBallSubgroup v (m : ℤ)).addSubgroupOf B₀
    let α_v := {p : Σ m : Fin (d_Δ + 1), Q m.val //
      Valued.v p.2.out.1 ≤ WithZero.exp (-(((p.1.val + 1) / 2 : ℕ) : ℤ))}
    let rep : α_v → GL (Fin 2) (New.LocField v) :=
      fun a ↦ glUpperBot v (ϖ ^ (a.1.1.val : ℤ)) 1 a.1.2.out.1
    let m_t : ℕ := k / 2
    let val := (v.q : ℂ) ^ m_t * localQuadCharVal F d w hwσ t
    (∑ a : α_v, iwahoriPsi F d w hwσ k ((rep a)⁻¹ * δ₀ * rep a)) =
      val * ∑ m ∈ Finset.Icc (m_t + 1) (d_Δ - m_t), (v.q : ℂ) ^ ((m - m_t) / 2) := by
  intro v ϖ B₀ Q α_v rep m_t val
  have hfin_Q (m : ℕ) : Finite (Q m) := finite_locIntBall_quot v m
  have hnone_val (a : α_v) :
      iwahoriPsi F d w hwσ k ((rep a)⁻¹ * δ₀ * rep a) =
        if m_t + 1 ≤ a.1.1.val ∧ a.1.1.val ≤ d_Δ - m_t ∧
            Valued.v a.1.2.out.1 ≤ WithZero.exp (-(((a.1.1.val + m_t + 1) / 2 : ℕ) : ℤ))
        then val else 0 :=
    elliptic_K_and_I_none_val hd hd8 hσ w hwσ hram k d_Δ ht_le hΔ_ns hΔ_v hk_le hkd hdet_v
      δ₀ hδ₀ a (hrep_int a) (hrep_det a)
  simp_rw [hnone_val]
  let e_sig : α_v ≃ Σ m : Fin (d_Δ + 1),
      {x : Q m.val // Valued.v x.out.1 ≤ WithZero.exp (-(((m.val + 1) / 2 : ℕ) : ℤ))} :=
    { toFun := fun a ↦ ⟨a.1.1, ⟨a.1.2, a.2⟩⟩
      invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfin_sub (m : ℕ) : Finite {x : Q m // Valued.v x.out.1 ≤ WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ))} :=
    inferInstance
  let _ (m : ℕ) : Fintype {x : Q m // Valued.v x.out.1 ≤ WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ))} :=
    Fintype.ofFinite _
  let f_none (m : ℕ) : ℂ :=
    ∑ x : {x : Q m // Valued.v x.out.1 ≤ WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ))},
      if m_t + 1 ≤ m ∧ m ≤ d_Δ - m_t ∧
          Valued.v x.1.out.1 ≤ WithZero.exp (-(((m + m_t + 1) / 2 : ℕ) : ℤ))
      then val else 0
  rw [← Equiv.sum_comp e_sig.symm, Fintype.sum_sigma]
  change ∑ m : Fin (d_Δ + 1), f_none m.val = _
  rw [Fin.sum_univ_eq_sum_range f_none]
  have hterm (m : ℕ) (_hm : m ∈ Finset.range (d_Δ + 1)) :
      f_none m =
        if m ∈ Finset.Icc (m_t + 1) (d_Δ - m_t) then val * (v.q : ℂ) ^ ((m - m_t) / 2) else 0 := by
    dsimp only [f_none]
    by_cases hm_mem : m ∈ Finset.Icc (m_t + 1) (d_Δ - m_t)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm_mem h]
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm_mem
      have hsub_le : (m + 1) / 2 ≤ (m + m_t + 1) / 2 := by omega
      let Sub := {x : Q m // Valued.v x.out.1 ≤ WithZero.exp (-(((m + m_t + 1) / 2 : ℕ) : ℤ))}
      let _ : Fintype Sub := Fintype.ofFinite _
      let ι_sub : Sub → {x : Q m // Valued.v x.out.1 ≤ WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ))} :=
        fun s ↦ ⟨s.1, s.2.trans (WithZero.exp_le_exp.mpr (by omega))⟩
      have hι_inj : Function.Injective ι_sub :=
        fun a b h ↦ Subtype.ext (congrArg (fun x : {x : Q m //
          Valued.v x.out.1 ≤ WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ))} ↦ x.1) h)
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι_sub)) (fun x _ hx ↦ by
        rw [Finset.mem_image] at hx
        have hnot : ¬ Valued.v x.1.out.1 ≤ WithZero.exp (-(((m + m_t + 1) / 2 : ℕ) : ℤ)) :=
          fun hle ↦ hx ⟨⟨x.1, hle⟩, Finset.mem_univ _, Subtype.ext rfl⟩
        exact ite_eq_right_iff.mpr fun hc ↦ absurd hc.2.2 hnot),
        Finset.sum_image (fun a _ b _ h ↦ hι_inj h)]
      have hval_s : ∀ s : Sub,
          (if m_t + 1 ≤ m ∧ m ≤ d_Δ - m_t ∧
              Valued.v (ι_sub s).1.out.1 ≤ WithZero.exp (-(((m + m_t + 1) / 2 : ℕ) : ℤ))
          then val else 0) = val := fun s ↦ ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm1, hm2, s.2⟩ h
      rw [Finset.sum_congr rfl fun s _ ↦ hval_s s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_eq_nat_card, card_ball_quot_filter v (show (m + m_t + 1) / 2 ≤ m by omega),
        Nat.cast_pow, mul_comm _ val, show m - (m + m_t + 1) / 2 = (m - m_t) / 2 by omega]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm_mem]
      refine Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun hc ↦
        False.elim (hm_mem (Finset.mem_Icc.mpr ⟨hc.1, hc.2.1⟩))
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
    show (Finset.range (d_Δ + 1)).filter (fun m ↦ m ∈ Finset.Icc (m_t + 1) (d_Δ - m_t)) =
      Finset.Icc (m_t + 1) (d_Δ - m_t) by
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩,
    Finset.mul_sum]

lemma elliptic_K_and_I_some_sum {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k d_Δ : ℕ) {t Δ : New.LocField (w.below F)}
    (ht_le : Valued.v t ≤ 1) (hΔ_ns : ¬ IsSquare Δ)
    (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (hk_le : k ≤ d_Δ) (hkd : k ≠ d_Δ) (hdet_v : Valued.v (t ^ 2 - Δ) = WithZero.exp (-(k : ℤ)))
    (δ₀ : GL (Fin 2) (New.LocField (w.below F)))
    (hm_t_2 : 2 * (k / 2) = k) (_hk_lt : k < d_Δ)
    [inst_α : Fintype {p : Σ m : Fin (d_Δ + 1),
      (locIntBallSubgroup (w.below F) 0) ⧸
        (locIntBallSubgroup (w.below F) (m.val : ℤ)).addSubgroupOf
          (locIntBallSubgroup (w.below F) 0) //
      Valued.v p.2.out.1 ≤ WithZero.exp (-(((p.1.val + 1) / 2 : ℕ) : ℤ))}]
    [inst_res : Fintype (New.ResField (w.below F))]
    (hrep_ball : ∀ (a : {p : Σ m : Fin (d_Δ + 1),
      (locIntBallSubgroup (w.below F) 0) ⧸
        (locIntBallSubgroup (w.below F) (m.val : ℤ)).addSubgroupOf
          (locIntBallSubgroup (w.below F) 0) //
      Valued.v p.2.out.1 ≤ WithZero.exp (-(((p.1.val + 1) / 2 : ℕ) : ℤ))}),
      matBallFn (w.below F) k
        ((glUpperBot (w.below F) ((New.uniformizer (w.below F)) ^ (a.1.1.val : ℤ)) 1
          a.1.2.out.1)⁻¹ * δ₀ *
          glUpperBot (w.below F) ((New.uniformizer (w.below F)) ^ (a.1.1.val : ℤ)) 1
            a.1.2.out.1) = 1)
    (hrep_det : ∀ (a : {p : Σ m : Fin (d_Δ + 1),
      (locIntBallSubgroup (w.below F) 0) ⧸
        (locIntBallSubgroup (w.below F) (m.val : ℤ)).addSubgroupOf
          (locIntBallSubgroup (w.below F) 0) //
      Valued.v p.2.out.1 ≤ WithZero.exp (-(((p.1.val + 1) / 2 : ℕ) : ℤ))}),
      Valued.v (((glUpperBot (w.below F) ((New.uniformizer (w.below F)) ^ (a.1.1.val : ℤ)) 1
        a.1.2.out.1)⁻¹ * δ₀ *
        glUpperBot (w.below F) ((New.uniformizer (w.below F)) ^ (a.1.1.val : ℤ)) 1
          a.1.2.out.1).det : New.LocField (w.below F)) = WithZero.exp (-(k : ℤ)))
    (hswap_mat : ∀ (a : {p : Σ m : Fin (d_Δ + 1),
      (locIntBallSubgroup (w.below F) 0) ⧸
        (locIntBallSubgroup (w.below F) (m.val : ℤ)).addSubgroupOf
          (locIntBallSubgroup (w.below F) 0) //
      Valued.v p.2.out.1 ≤ WithZero.exp (-(((p.1.val + 1) / 2 : ℕ) : ℤ))})
      (y : New.ResField (w.below F)),
      ((glUpperBot (w.below F) ((New.uniformizer (w.below F)) ^ (a.1.1.val : ℤ)) 1
            a.1.2.out.1 * (localIwahoriSwap (w.below F) y).1)⁻¹ * δ₀ *
          (glUpperBot (w.below F) ((New.uniformizer (w.below F)) ^ (a.1.1.val : ℤ)) 1
            a.1.2.out.1 * (localIwahoriSwap (w.below F) y).1)).1 =
        !![t + (a.1.2.out.1 + (New.uniformizer (w.below F) : New.LocField (w.below F)) ^ (a.1.1.val : ℤ) *
              (repRes (w.below F) y : New.LocInt (w.below F))),
           (New.uniformizer (w.below F) : New.LocField (w.below F)) ^ (a.1.1.val : ℤ);
           (New.uniformizer (w.below F) : New.LocField (w.below F)) ^ (-(a.1.1.val : ℤ)) *
              (Δ - (a.1.2.out.1 + (New.uniformizer (w.below F) : New.LocField (w.below F)) ^ (a.1.1.val : ℤ) *
                (repRes (w.below F) y : New.LocInt (w.below F))) ^ 2),
           t - (a.1.2.out.1 + (New.uniformizer (w.below F) : New.LocField (w.below F)) ^ (a.1.1.val : ℤ) *
              (repRes (w.below F) y : New.LocInt (w.below F)))]) :
    let v := w.below F
    let ϖ := New.uniformizer v
    let B₀ := locIntBallSubgroup v 0
    let Q (m : ℕ) := B₀ ⧸ (locIntBallSubgroup v (m : ℤ)).addSubgroupOf B₀
    let α_v := {p : Σ m : Fin (d_Δ + 1), Q m.val //
      Valued.v p.2.out.1 ≤ WithZero.exp (-(((p.1.val + 1) / 2 : ℕ) : ℤ))}
    let rep : α_v → GL (Fin 2) (New.LocField v) :=
      fun a ↦ glUpperBot v (ϖ ^ (a.1.1.val : ℤ)) 1 a.1.2.out.1
    let m_t : ℕ := k / 2
    let val := (v.q : ℂ) ^ m_t * localQuadCharVal F d w hwσ t
    (∑ a : α_v, ∑ y : New.ResField v, iwahoriPsi F d w hwσ k
      ((rep a * (localIwahoriSwap v y).1)⁻¹ * δ₀ * (rep a * (localIwahoriSwap v y).1))) =
      val * ∑ m ∈ Finset.Icc (m_t + 1) (d_Δ - m_t), (v.q : ℂ) ^ ((m - m_t) / 2) := by
  intro v ϖ B₀ Q α_v rep m_t val
  have hfin_Q (m : ℕ) : Finite (Q m) := finite_locIntBall_quot v m
  have hfin_sub (m : ℕ) : Finite {x : Q m // Valued.v x.out.1 ≤ WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ))} :=
    inferInstance
  let _ (m : ℕ) : Fintype {x : Q m // Valued.v x.out.1 ≤ WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ))} :=
    Fintype.ofFinite _
  have hterm_eq : ∀ a : α_v, (∑ y : New.ResField v, iwahoriPsi F d w hwσ k
        ((rep a * (localIwahoriSwap v y).1)⁻¹ * δ₀ * (rep a * (localIwahoriSwap v y).1))) =
      ∑ y : New.ResField v,
        if m_t ≤ a.1.1.val ∧ a.1.1.val + 1 ≤ d_Δ - m_t ∧
            Valued.v (a.1.2.out.1 + (ϖ : New.LocField v) ^ (a.1.1.val : ℤ) *
              (repRes v y : New.LocInt v)) ≤
              WithZero.exp (-(((a.1.1.val + 1 + m_t + 1) / 2 : ℕ) : ℤ))
        then val else 0 := fun a ↦
    Finset.sum_congr rfl fun y _ ↦
      elliptic_K_and_I_some_val hd hd8 hσ w hwσ hram k d_Δ ht_le hΔ_ns hΔ_v hk_le hkd hdet_v
        δ₀ a y (hrep_ball a) (hrep_det a) (hswap_mat a y)
  simp_rw [hterm_eq]
  let e_sig : α_v ≃ Σ m : Fin (d_Δ + 1),
      {x : Q m.val // Valued.v x.out.1 ≤ WithZero.exp (-(((m.val + 1) / 2 : ℕ) : ℤ))} :=
    { toFun := fun a ↦ ⟨a.1.1, ⟨a.1.2, a.2⟩⟩
      invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let f_some (m : ℕ) : ℂ :=
    ∑ x : {x : Q m // Valued.v x.out.1 ≤ WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ))},
      ∑ y : New.ResField v,
        if m_t ≤ m ∧ m + 1 ≤ d_Δ - m_t ∧
            Valued.v (x.1.out.1 + (ϖ : New.LocField v) ^ (m : ℤ) *
              (repRes v y : New.LocInt v)) ≤
              WithZero.exp (-(((m + 1 + m_t + 1) / 2 : ℕ) : ℤ))
        then val else 0
  rw [← Equiv.sum_comp e_sig.symm, Fintype.sum_sigma]
  change ∑ m : Fin (d_Δ + 1), f_some m.val = _
  rw [Fin.sum_univ_eq_sum_range f_some]
  have hslice (m : ℕ) (_hm : m ∈ Finset.range (d_Δ + 1)) :
      f_some m =
      if m + 1 ∈ Finset.Icc (m_t + 1) (d_Δ - m_t) then
        val * (v.q : ℂ) ^ (((m + 1) - m_t) / 2)
      else 0 := by
    dsimp only [f_some]
    by_cases hm_mem : m + 1 ∈ Finset.Icc (m_t + 1) (d_Δ - m_t)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm_mem h]
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm_mem
      have hm0 : m_t ≤ m := by omega
      let _ : Fintype (Q m) := Fintype.ofFinite _
      let _ : Fintype (Q (m + 1)) := Fintype.ofFinite _
      have hlift : (∑ x : {x : Q m // Valued.v x.out.1 ≤ WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ))},
          ∑ y : New.ResField v,
            if m_t ≤ m ∧ m + 1 ≤ d_Δ - m_t ∧
                Valued.v (x.1.out.1 + (ϖ : New.LocField v) ^ (m : ℤ) *
                  (repRes v y : New.LocInt v)) ≤
                  WithZero.exp (-(((m + 1 + m_t + 1) / 2 : ℕ) : ℤ))
            then val else 0) =
          ∑ p : Q m × New.ResField v,
            if Valued.v ((ballQuotSuccEquiv v m p).out.1) ≤
                WithZero.exp (-(((m + 1 + m_t + 1) / 2 : ℕ) : ℤ))
            then val else 0 := by
        rw [Fintype.sum_prod_type]
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.image (fun x : {x : Q m // Valued.v x.out.1 ≤
              WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ))} ↦ x.1))) (fun q _ hq ↦ by
          rw [Finset.mem_image] at hq
          have hnot : ¬ Valued.v q.out.1 ≤ WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ)) :=
            fun hle ↦ hq ⟨⟨q, hle⟩, Finset.mem_univ _, rfl⟩
          refine Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun hle ↦ False.elim ?_
          have hdiff_q : Valued.v (-(q.out.1 + (ϖ : New.LocField v) ^ (m : ℤ) *
                (repRes v y : New.LocInt v)) + (ballQuotSuccEquiv v m (q, y)).out.1) ≤
              WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
            have h1 := QuotientAddGroup.eq.mp (Quotient.out_eq' (ballQuotSuccEquiv v m (q, y)))
            rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup,
              AddSubgroup.coe_add, AddSubgroup.coe_neg] at h1
            change Valued.v (-((ballQuotSuccEquiv v m (q, y)).out.1) +
                (q.out.1 + (New.uniformizer v : New.LocField v) ^ (m : ℤ) *
                  (repRes v y : New.LocInt v))) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) at h1
            rw [show -(q.out.1 + (ϖ : New.LocField v) ^ (m : ℤ) * (repRes v y : New.LocInt v)) +
                (ballQuotSuccEquiv v m (q, y)).out.1 =
                -(-((ballQuotSuccEquiv v m (q, y)).out.1) +
                  (q.out.1 + (New.uniformizer v : New.LocField v) ^ (m : ℤ) *
                    (repRes v y : New.LocInt v))) by dsimp only [ϖ]; ring, Valuation.map_neg]
            exact h1
          have hx'_le : Valued.v (q.out.1 + (ϖ : New.LocField v) ^ (m : ℤ) *
                (repRes v y : New.LocInt v)) ≤
              WithZero.exp (-(((m + 1 + m_t + 1) / 2 : ℕ) : ℤ)) := by
            rw [show q.out.1 + (ϖ : New.LocField v) ^ (m : ℤ) * (repRes v y : New.LocInt v) =
                (ballQuotSuccEquiv v m (q, y)).out.1 -
                (-(q.out.1 + (ϖ : New.LocField v) ^ (m : ℤ) * (repRes v y : New.LocInt v)) +
                  (ballQuotSuccEquiv v m (q, y)).out.1) by ring, sub_eq_add_neg]
            exact (Valuation.map_add _ _ _).trans (max_le hle (by
              rw [Valuation.map_neg]
              exact hdiff_q.trans (WithZero.exp_le_exp.mpr (by omega))))
          have hrep_le : Valued.v ((ϖ : New.LocField v) ^ (m : ℤ) *
                (repRes v y : New.LocInt v)) ≤
              WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ)) := by
            rw [map_mul, map_zpow₀, New.v_uniformizer v, ← WithZero.exp_zsmul,
              show (m : ℤ) • (-1 : ℤ) = -(m : ℤ) by simp]
            calc WithZero.exp (-(m : ℤ)) * Valued.v ((repRes v y : New.LocInt v) : New.LocField v)
                ≤ WithZero.exp (-(m : ℤ)) * 1 :=
                  mul_le_mul_of_nonneg_left (repRes v y).2 (WithZero.exp_pos (a := -(m : ℤ))).le
              _ = WithZero.exp (-(m : ℤ)) := mul_one _
              _ ≤ WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ)) := WithZero.exp_le_exp.mpr (by omega)
          rw [show q.out.1 = (q.out.1 + (ϖ : New.LocField v) ^ (m : ℤ) *
              (repRes v y : New.LocInt v)) -
              (ϖ : New.LocField v) ^ (m : ℤ) * (repRes v y : New.LocInt v) by ring,
            sub_eq_add_neg] at hnot
          exact hnot ((Valuation.map_add _ _ _).trans (max_le
            (hx'_le.trans (WithZero.exp_le_exp.mpr (by omega)))
            (by rw [Valuation.map_neg]; exact hrep_le)))),
          Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        have hdiff_q : Valued.v (-(x.1.out.1 + (ϖ : New.LocField v) ^ (m : ℤ) *
              (repRes v y : New.LocInt v)) + (ballQuotSuccEquiv v m (x.1, y)).out.1) ≤
            WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
          have h1 := QuotientAddGroup.eq.mp (Quotient.out_eq' (ballQuotSuccEquiv v m (x.1, y)))
          rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup,
            AddSubgroup.coe_add, AddSubgroup.coe_neg] at h1
          change Valued.v (-((ballQuotSuccEquiv v m (x.1, y)).out.1) +
              (x.1.out.1 + (New.uniformizer v : New.LocField v) ^ (m : ℤ) *
                (repRes v y : New.LocInt v))) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) at h1
          rw [show -(x.1.out.1 + (ϖ : New.LocField v) ^ (m : ℤ) * (repRes v y : New.LocInt v)) +
              (ballQuotSuccEquiv v m (x.1, y)).out.1 =
              -(-((ballQuotSuccEquiv v m (x.1, y)).out.1) +
                (x.1.out.1 + (New.uniformizer v : New.LocField v) ^ (m : ℤ) *
                  (repRes v y : New.LocInt v))) by dsimp only [ϖ]; ring, Valuation.map_neg]
          exact h1
        have hiff_q : Valued.v (x.1.out.1 + (ϖ : New.LocField v) ^ (m : ℤ) *
              (repRes v y : New.LocInt v)) ≤
              WithZero.exp (-(((m + 1 + m_t + 1) / 2 : ℕ) : ℤ)) ↔
            Valued.v ((ballQuotSuccEquiv v m (x.1, y)).out.1) ≤
              WithZero.exp (-(((m + 1 + m_t + 1) / 2 : ℕ) : ℤ)) := by
          constructor <;> intro hle
          · rw [show (ballQuotSuccEquiv v m (x.1, y)).out.1 =
                (x.1.out.1 + (ϖ : New.LocField v) ^ (m : ℤ) * (repRes v y : New.LocInt v)) +
                (-(x.1.out.1 + (ϖ : New.LocField v) ^ (m : ℤ) * (repRes v y : New.LocInt v)) +
                  (ballQuotSuccEquiv v m (x.1, y)).out.1) by ring]
            exact (Valuation.map_add _ _ _).trans (max_le hle
              (hdiff_q.trans (WithZero.exp_le_exp.mpr (by omega))))
          · rw [show x.1.out.1 + (ϖ : New.LocField v) ^ (m : ℤ) * (repRes v y : New.LocInt v) =
                (ballQuotSuccEquiv v m (x.1, y)).out.1 -
                (-(x.1.out.1 + (ϖ : New.LocField v) ^ (m : ℤ) * (repRes v y : New.LocInt v)) +
                  (ballQuotSuccEquiv v m (x.1, y)).out.1) by ring, sub_eq_add_neg]
            exact (Valuation.map_add _ _ _).trans (max_le hle
              (by rw [Valuation.map_neg]; exact hdiff_q.trans (WithZero.exp_le_exp.mpr (by omega))))
        simp only [hm0, hm2, true_and, hiff_q]
      rw [hlift, Equiv.sum_comp (ballQuotSuccEquiv v m) (fun z : Q (m + 1) ↦
        if Valued.v z.out.1 ≤ WithZero.exp (-(((m + 1 + m_t + 1) / 2 : ℕ) : ℤ))
        then val else 0)]
      let Sub := {z : Q (m + 1) //
        Valued.v z.out.1 ≤ WithZero.exp (-(((m + 1 + m_t + 1) / 2 : ℕ) : ℤ))}
      let _ : Fintype Sub := Fintype.ofFinite _
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun s : Sub ↦ s.1)))
        (fun z _ hz ↦ by
          rw [Finset.mem_image] at hz
          exact ite_eq_right_iff.mpr fun h ↦ False.elim (hz ⟨⟨z, h⟩, Finset.mem_univ _, rfl⟩)),
        Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]
      have hval_s : ∀ s : Sub,
          (if Valued.v s.1.out.1 ≤ WithZero.exp (-(((m + 1 + m_t + 1) / 2 : ℕ) : ℤ))
           then val else 0) = val := fun s ↦ ite_eq_left_iff.mpr fun h ↦ absurd s.2 h
      rw [Finset.sum_congr rfl fun s _ ↦ hval_s s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_eq_nat_card, card_ball_quot_filter v (show (m + 1 + m_t + 1) / 2 ≤ m + 1 by omega),
        Nat.cast_pow, mul_comm _ val, show m + 1 - (m + 1 + m_t + 1) / 2 = ((m + 1) - m_t) / 2 by omega]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm_mem]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦
        ite_eq_right_iff.mpr fun hc ↦ False.elim (hm_mem (Finset.mem_Icc.mpr ⟨by omega, hc.2.1⟩))
  rw [Finset.sum_congr rfl hslice, ← Finset.sum_filter,
    show (Finset.range (d_Δ + 1)).filter (fun m ↦ m + 1 ∈ Finset.Icc (m_t + 1) (d_Δ - m_t)) =
      (Finset.Icc m_t (d_Δ - m_t - 1)) by
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨by omega, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega, by omega⟩]
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun m _ ↦ m + 1) (fun m hm ↦ by
    rw [Finset.mem_Icc] at hm ⊢; exact ⟨by omega, by omega⟩)
    (fun a _ b _ h ↦ by omega)
    (fun b hb ↦ ⟨b - 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hb; omega), by
      rw [Finset.mem_Icc] at hb; omega⟩)
    (fun m _ ↦ rfl)

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
