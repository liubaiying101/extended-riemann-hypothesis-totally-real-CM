module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP05
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP37Aux1
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP13
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP34
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP36
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentityEllipticW

lemma ell_e1_diag_sum_eval {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (m s₀ : ℕ) (α'_u : (New.LocField w)ˣ)
    (hα'_v : Valued.v α'_u.1 = WithZero.exp (-(m : ℤ)))
    (a₀_v b₀_v : New.LocField (w.below F))
    (θ_w : New.LocInt w) (hθ_diff : Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ θ_w.1 - θ_w.1) = 1)
    (hb₀_v : Valued.v b₀_v = WithZero.exp (-((m + s₀ : ℕ) : ℤ)))
    (hα'_eq : α'_u.1 = New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl a₀_v +
      New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl b₀_v *
        New.locMap (quadExtGalAut F d).toRingHom hwσ θ_w.1) :
    let v := w.below F
    let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
    let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
    let σ_loc := Matrix.GeneralLinearGroup.map σ
    let ϖ_w : (New.LocField w)ˣ := Units.map ι.toMonoidHom (New.uniformizer v)
    let γ'' : GL (Fin 2) (New.LocField w) :=
      Matrix.GeneralLinearGroup.mk'' !![0, 1; α'_u.1, 0] (by simp [Matrix.det_fin_two])
    let Λ₀ : Subgroup (GL (Fin 2) (New.LocField w)) :=
      Subgroup.zpowers (Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_w)
    let K_w := New.localIntGL (Fin 2) w
    let f (g : GL (Fin 2) (New.LocField w)) : ℂ := I_fn w m (g⁻¹ * γ'' * σ_loc g)
    { x : DoubleCoset.Quotient (Λ₀ : Set _) (K_w : Set _) | f x.out ≠ 0 }.Finite ∧
    (∑' x : DoubleCoset.Quotient (Λ₀ : Set _) (K_w : Set _), f x.out) =
      if m % 2 = 1 then 2 * ∑ r ∈ Finset.range (m / 2 + 1), (v.q : ℂ) ^ (2 * r)
      else if s₀ = 0 then
        2 * ∑ r ∈ Finset.range (m / 2), (v.q : ℂ) ^ (2 * r) + (v.q : ℂ) ^ m
      else
        2 * ∑ r ∈ Finset.range (m / 2 + 1), (v.q : ℂ) ^ (2 * r) +
          2 * ∑ r ∈ Finset.Ico (m + 1) (m + s₀), (v.q : ℂ) ^ r +
          (v.q : ℂ) ^ (m + s₀) := by
  intro v ι σ σ_loc ϖ_w γ'' Λ₀ K_w f
  have hϖw_v : Valued.v ϖ_w.1 = WithZero.exp (-1) := by
    change Valued.v (ι (New.uniformizer v).1) = _
    rw [v_locIncl_inert F hd h2 hσ hwσ hinert, New.v_uniformizer]
  have h_inv_Λ : ∀ a b : GL (Fin 2) (New.LocField w),
      DoubleCoset.mk Λ₀ K_w a = DoubleCoset.mk Λ₀ K_w b → f a = f b :=
    p37_inv_Lambda hwσ m α'_u
  let e_dc := twistedLatticeDoubleCosetEquiv w ϖ_w hϖw_v
  have hf_eq (e : ℤ) (q : New.LocField w ⧸ (New.LocInt w).toAddSubgroup) :
      f (e_dc (e, q)).out = f (diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ e) * uMat q.out) :=
    h_inv_Λ _ _ (Quotient.out_eq _)
  have h_I_ite (e : ℤ) (q : New.LocField w ⧸ (New.LocInt w).toAddSubgroup) :
      f (diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ e) * uMat q.out) =
        if I_fn w m ((diagGL2 1 (ϖ_w ^ e) * uMat q.out)⁻¹ * γ'' *
          σ_loc (diagGL2 1 (ϖ_w ^ e) * uMat q.out)) = 1 then 1 else 0 := by
    dsimp only [f]
    split_ifs with h
    · exact h
    · dsimp only [I_fn] at h ⊢
      split_ifs at h ⊢ with h1
      · exact absurd rfl h
      · rfl
  have h_pos_iff := fun (e_nat : ℕ) (q : New.LocField w ⧸ (New.LocInt w).toAddSubgroup) ↦
    p37_pos_iff hd h2 hσ hwσ hinert m α'_u hα'_v e_nat q
  have hneg_card := fun (u : ℕ) ↦
    twisted_e1_neg_card hd h2 hσ hwσ hinert m s₀ u α'_u hα'_v a₀_v b₀_v θ_w hθ_diff hb₀_v hα'_eq
  have h_e_bound : ∀ e : ℤ, ∀ q : New.LocField w ⧸ (New.LocInt w).toAddSubgroup,
      f (diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ e) * uMat q.out) ≠ 0 →
      -(s₀ : ℤ) ≤ e ∧ e ≤ m := by
    intro e q hne
    rw [h_I_ite] at hne
    have h1 : I_fn w m ((diagGL2 1 (ϖ_w ^ e) * uMat q.out)⁻¹ * γ'' *
        σ_loc (diagGL2 1 (ϖ_w ^ e) * uMat q.out)) = 1 := by
      split_ifs at hne with hc; exact hc; exact absurd rfl hne
    rcases le_or_gt 0 e with he0 | he_neg
    · lift e to ℕ using he0 with e_nat
      have he_le := ((h_pos_iff e_nat q).mp h1).1
      omega
    · have he_sub : 0 ≤ -e - 1 := by omega
      lift (-e - 1) to ℕ using he_sub with u hu
      have hu_eq : e = -((u + 1 : ℕ) : ℤ) := by omega
      subst hu_eq
      have hmem : q ∈ {q' : New.LocField w ⧸ (New.LocInt w).toAddSubgroup |
          I_fn w m ((diagGL2 1 (ϖ_w ^ (-((u + 1 : ℕ) : ℤ))) * uMat q'.out)⁻¹ * γ'' *
            σ_loc (diagGL2 1 (ϖ_w ^ (-((u + 1 : ℕ) : ℤ))) * uMat q'.out)) = 1} := h1
      have hcard_ne0 : Nat.card {q' : New.LocField w ⧸ (New.LocInt w).toAddSubgroup |
          I_fn w m ((diagGL2 1 (ϖ_w ^ (-((u + 1 : ℕ) : ℤ))) * uMat q'.out)⁻¹ * γ'' *
            σ_loc (diagGL2 1 (ϖ_w ^ (-((u + 1 : ℕ) : ℤ))) * uMat q'.out)) = 1} ≠ 0 := by
        let _ := (hneg_card u).1.fintype
        have : Nonempty {q' : New.LocField w ⧸ (New.LocInt w).toAddSubgroup |
            I_fn w m ((diagGL2 1 (ϖ_w ^ (-((u + 1 : ℕ) : ℤ))) * uMat q'.out)⁻¹ * γ'' *
              σ_loc (diagGL2 1 (ϖ_w ^ (-((u + 1 : ℕ) : ℤ))) * uMat q'.out)) = 1} := ⟨⟨q, hmem⟩⟩
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_pos.ne'
      rw [(hneg_card u).2] at hcard_ne0
      split_ifs at hcard_ne0 with hc
      · omega
      · exact absurd rfl hcard_ne0
  let E_fin : Finset ℤ := Finset.Icc (-(s₀ : ℤ)) (m : ℤ)
  have hfib_fin (e : ℤ) :
      {q : New.LocField w ⧸ (New.LocInt w).toAddSubgroup |
        f (diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ e) * uMat q.out) ≠ 0}.Finite := by
    rcases le_or_gt 0 e with he0 | he_neg
    · lift e to ℕ using he0 with e_nat
      refine (card_ball_quotient_LocInt w ((m - e_nat) / 2)).1.subset fun q hq ↦ ?_
      rw [Set.mem_ofPred_eq, h_I_ite] at hq
      have h1 : I_fn w m ((diagGL2 1 (ϖ_w ^ (e_nat : ℤ)) * uMat q.out)⁻¹ * γ'' *
          σ_loc (diagGL2 1 (ϖ_w ^ (e_nat : ℤ)) * uMat q.out)) = 1 := by
        split_ifs at hq with hc; exact hc; exact absurd rfl hq
      exact ((h_pos_iff e_nat q).mp h1).2
    · have he_sub : 0 ≤ -e - 1 := by omega
      lift (-e - 1) to ℕ using he_sub with u hu
      have hu_eq : e = -((u + 1 : ℕ) : ℤ) := by omega
      subst hu_eq
      refine (hneg_card u).1.subset fun q hq ↦ ?_
      rw [Set.mem_ofPred_eq, h_I_ite] at hq
      split_ifs at hq with hc; exact hc; exact absurd rfl hq
  let S_pair_fin : Finset (ℤ × (New.LocField w ⧸ (New.LocInt w).toAddSubgroup)) :=
    E_fin.biUnion fun e ↦ (hfib_fin e).toFinset.map
      ⟨fun q ↦ (e, q), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  have hS_pair_finite : {p : ℤ × (New.LocField w ⧸ (New.LocInt w).toAddSubgroup) |
      f (diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ p.1) * uMat p.2.out) ≠ 0}.Finite := by
    refine S_pair_fin.finite_toSet.subset fun ⟨e, q⟩ hq ↦ ?_
    rw [Set.mem_ofPred_eq] at hq
    have he := h_e_bound e q hq
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨e, Finset.mem_Icc.mpr he, Finset.mem_map.mpr ⟨q, (hfib_fin e).mem_toFinset.mpr hq, rfl⟩⟩
  have hx_finite : {x : DoubleCoset.Quotient (Λ₀ : Set _) (K_w : Set _) | f x.out ≠ 0}.Finite := by
    refine (hS_pair_finite.image e_dc).subset fun x hx ↦ ?_
    refine ⟨e_dc.symm x, ?_, e_dc.apply_symm_apply x⟩
    rw [Set.mem_ofPred_eq] at hx ⊢
    rwa [← hf_eq (e_dc.symm x).1 (e_dc.symm x).2, Equiv.apply_symm_apply]
  refine ⟨hx_finite, ?_⟩
  rw [← Equiv.tsum_eq e_dc (fun x ↦ f x.out)]
  simp_rw [fun p : ℤ × (New.LocField w ⧸ (New.LocInt w).toAddSubgroup) ↦ hf_eq p.1 p.2]
  have hs_pair : Summable (fun p : ℤ × (New.LocField w ⧸ (New.LocInt w).toAddSubgroup) ↦
      f (diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ p.1) * uMat p.2.out)) :=
    summable_of_ne_finset_zero (s := hS_pair_finite.toFinset) fun p hp ↦
      by_contra fun hne ↦ hp (hS_pair_finite.mem_toFinset.mpr hne)
  have h_tsum_prod := hs_pair.tsum_prod' (fun b ↦ by
    exact summable_of_ne_finset_zero (s := (hfib_fin b).toFinset) fun q hq ↦
      by_contra fun hne ↦ hq ((hfib_fin b).mem_toFinset.mpr hne))
  rw [h_tsum_prod]
  have h_row (e : ℤ) :
      (∑' q : New.LocField w ⧸ (New.LocInt w).toAddSubgroup,
        f (diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ e) * uMat q.out)) =
      if 0 ≤ e then
        if e ≤ m then (v.q : ℂ) ^ (2 * ((m - e.natAbs) / 2)) else 0
      else
        let u := (-e - 1).natAbs
        if m % 2 = 0 ∧ u + 1 ≤ s₀ then (v.q : ℂ) ^ m * (((v.q : ℂ) + 1) * (v.q : ℂ) ^ u) else 0 := by
    rw [tsum_eq_sum (s := (hfib_fin e).toFinset) fun q hq ↦
      by_contra fun hne ↦ hq ((hfib_fin e).mem_toFinset.mpr hne)]
    have h_sum_ite : (∑ q ∈ (hfib_fin e).toFinset,
          f (diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ e) * uMat q.out)) =
        ∑ q ∈ (hfib_fin e).toFinset,
          if I_fn w m ((diagGL2 1 (ϖ_w ^ e) * uMat q.out)⁻¹ * γ'' *
            σ_loc (diagGL2 1 (ϖ_w ^ e) * uMat q.out)) = 1 then (1 : ℂ) else 0 :=
      Finset.sum_congr rfl fun q _ ↦ h_I_ite e q
    rw [h_sum_ite]
    rcases le_or_gt 0 e with he0 | he_neg
    · obtain ⟨e_nat, rfl⟩ := Int.eq_ofNat_of_zero_le he0
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg e_nat) h]
      by_cases he_le : e_nat ≤ m
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Int.ofNat_le.mpr he_le) h, Int.natAbs_natCast]
        have hball := card_ball_quotient_LocInt w ((m - e_nat) / 2)
        have h_all1 : ∀ q ∈ hball.1.toFinset,
            (if I_fn w m ((diagGL2 1 (ϖ_w ^ (e_nat : ℤ)) * uMat q.out)⁻¹ * γ'' *
              σ_loc (diagGL2 1 (ϖ_w ^ (e_nat : ℤ)) * uMat q.out)) = 1 then (1 : ℂ) else 0) = 1 :=
          fun q hq ↦ by
            rw [Set.Finite.mem_toFinset] at hq
            exact ite_eq_left_iff.mpr fun hc ↦ absurd ((h_pos_iff e_nat q).mpr ⟨he_le, hq⟩) hc
        have h_sub : (hfib_fin (e_nat : ℤ)).toFinset = hball.1.toFinset := by
          ext q; rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, h_I_ite]
          constructor
          · intro hq
            have h1 : I_fn w m ((diagGL2 1 (ϖ_w ^ (e_nat : ℤ)) * uMat q.out)⁻¹ * γ'' *
                σ_loc (diagGL2 1 (ϖ_w ^ (e_nat : ℤ)) * uMat q.out)) = 1 := by
              split_ifs at hq with hc; exact hc; exact absurd rfl hq
            exact ((h_pos_iff e_nat q).mp h1).2
          · intro hq
            rw [ite_eq_left_iff.mpr fun hc ↦ absurd ((h_pos_iff e_nat q).mpr ⟨he_le, hq⟩) hc]
            exact one_ne_zero
        rw [h_sub, Finset.sum_congr rfl h_all1, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : hball.1.toFinset.card = w.q ^ ((m - e_nat) / 2) := by
          rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card,
            Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.Finite.mem_toFinset hball.1), hball.2]
        rw [hcard, hinert, ← pow_mul]
        norm_cast
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (Int.ofNat_le.mp h) he_le]
        refine Finset.sum_eq_zero fun q _ ↦ ite_eq_right_iff.mpr fun hc ↦ ?_
        exact absurd ((h_pos_iff e_nat q).mp hc).1 he_le
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt he_neg)]
      obtain ⟨u, rfl⟩ : ∃ u : ℕ, e = -((u + 1 : ℕ) : ℤ) := ⟨(-e - 1).natAbs, by omega⟩
      have hu_abs : (-(-((u + 1 : ℕ) : ℤ)) - 1).natAbs = u := by omega
      rw [hu_abs]
      let S_u_set := {q : New.LocField w ⧸ (New.LocInt w).toAddSubgroup |
        I_fn w m ((diagGL2 1 (ϖ_w ^ (-((u + 1 : ℕ) : ℤ))) * uMat q.out)⁻¹ * γ'' *
          σ_loc (diagGL2 1 (ϖ_w ^ (-((u + 1 : ℕ) : ℤ))) * uMat q.out)) = 1}
      have h_sub : (hfib_fin (-((u + 1 : ℕ) : ℤ))).toFinset = (hneg_card u).1.toFinset := by
        ext q; rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, h_I_ite]
        constructor
        · intro hq; split_ifs at hq with hc; exact hc; exact absurd rfl hq
        · intro hq
          change I_fn w m ((diagGL2 1 (ϖ_w ^ (-((u + 1 : ℕ) : ℤ))) * uMat q.out)⁻¹ * γ'' *
            σ_loc (diagGL2 1 (ϖ_w ^ (-((u + 1 : ℕ) : ℤ))) * uMat q.out)) = 1 at hq
          rw [ite_eq_left_iff.mpr fun hc ↦ absurd hq hc]; exact one_ne_zero
      have h_all1 : ∀ q ∈ (hneg_card u).1.toFinset,
          (if I_fn w m ((diagGL2 1 (ϖ_w ^ (-((u + 1 : ℕ) : ℤ))) * uMat q.out)⁻¹ * γ'' *
            σ_loc (diagGL2 1 (ϖ_w ^ (-((u + 1 : ℕ) : ℤ))) * uMat q.out)) = 1 then (1 : ℂ) else 0) = 1 :=
        fun q hq ↦ by
          rw [Set.Finite.mem_toFinset] at hq
          change I_fn w m ((diagGL2 1 (ϖ_w ^ (-((u + 1 : ℕ) : ℤ))) * uMat q.out)⁻¹ * γ'' *
            σ_loc (diagGL2 1 (ϖ_w ^ (-((u + 1 : ℕ) : ℤ))) * uMat q.out)) = 1 at hq
          exact ite_eq_left_iff.mpr fun hc ↦ absurd hq hc
      rw [h_sub, Finset.sum_congr rfl h_all1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (hneg_card u).1.toFinset.card = Nat.card S_u_set := by
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.Finite.mem_toFinset (hneg_card u).1)
      rw [hcard, (hneg_card u).2]
      by_cases hc : m % 2 = 0 ∧ u + 1 ≤ s₀
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, ite_eq_left_iff.mpr fun h ↦ absurd hc h]
        push_cast; rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, ite_eq_right_iff.mpr fun h ↦ absurd h hc]
        norm_num
  simp_rw [h_row]
  rw [tsum_eq_sum (s := E_fin) fun e he ↦ by
    rw [Finset.mem_Icc] at he
    split_ifs with he0 hm hc
    · exfalso; apply he; exact ⟨by omega, hm⟩
    · rfl
    · exfalso; apply he; exact ⟨by omega, by omega⟩
    · rfl]
  have hE_split : E_fin = (Finset.image (fun j : ℕ ↦ (j : ℤ)) (Finset.range (m + 1))) ∪
      (Finset.image (fun u : ℕ ↦ -((u + 1 : ℕ) : ℤ)) (Finset.range s₀)) := by
    ext e
    simp only [E_fin, Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2'⟩
      rcases le_or_gt 0 e with he0 | he_neg
      · left; exact ⟨e.natAbs, by omega, by omega⟩
      · right; exact ⟨(-e - 1).natAbs, by omega, by omega⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨u, hu, rfl⟩) <;> omega
  have hE_disj : Disjoint (Finset.image (fun j : ℕ ↦ (j : ℤ)) (Finset.range (m + 1)))
      (Finset.image (fun u : ℕ ↦ -((u + 1 : ℕ) : ℤ)) (Finset.range s₀)) := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    obtain ⟨j, _, rfl⟩ := hx1
    obtain ⟨u, _, hu⟩ := hx2
    omega
  rw [hE_split, Finset.sum_union hE_disj, Finset.sum_image (fun a _ b _ h ↦ Int.natCast_inj.mp h),
    Finset.sum_image (fun a _ b _ h ↦ by omega)]
  have h_pos_simp : (∑ j ∈ Finset.range (m + 1), if 0 ≤ (j : ℤ) then
        if (j : ℤ) ≤ m then (v.q : ℂ) ^ (2 * ((m - (j : ℤ).natAbs) / 2)) else 0
      else
        let u := (-(j : ℤ) - 1).natAbs
        if m % 2 = 0 ∧ u + 1 ≤ s₀ then (v.q : ℂ) ^ m * (((v.q : ℂ) + 1) * (v.q : ℂ) ^ u) else 0) =
      ∑ j ∈ Finset.range (m + 1), (v.q : ℂ) ^ (2 * ((m - j) / 2)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg j) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : (j : ℤ) ≤ m) h, Int.natAbs_natCast]
  have h_neg_simp : (∑ u ∈ Finset.range s₀, if 0 ≤ -((u + 1 : ℕ) : ℤ) then
        if -((u + 1 : ℕ) : ℤ) ≤ m then (v.q : ℂ) ^ (2 * ((m - (-((u + 1 : ℕ) : ℤ)).natAbs) / 2)) else 0
      else
        let u' := (- -((u + 1 : ℕ) : ℤ) - 1).natAbs
        if m % 2 = 0 ∧ u' + 1 ≤ s₀ then (v.q : ℂ) ^ m * (((v.q : ℂ) + 1) * (v.q : ℂ) ^ u') else 0) =
      ∑ u ∈ Finset.range s₀,
        if m % 2 = 0 then (v.q : ℂ) ^ m * (((v.q : ℂ) + 1) * (v.q : ℂ) ^ u) else 0 := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_range] at hu
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    dsimp only
    have hu_abs : (- -((u + 1 : ℕ) : ℤ) - 1).natAbs = u := by omega
    rw [hu_abs]
    by_cases hm : m % 2 = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm, by omega⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hm,
        ite_eq_right_iff.mpr fun h ↦ absurd h hm]
  rw [h_pos_simp, h_neg_simp, p37_pos_sum_eval (v.q : ℂ) m, p37_neg_sum_eval (v.q : ℂ) m s₀]
  by_cases hm : m % 2 = 1
  · simp only [hm, ite_true, add_zero]
  · by_cases hs0 : s₀ = 0
    · simp only [hm, hs0, ite_false, ite_true, add_zero]
    · simp only [hm, hs0, ite_false]
      rw [Finset.sum_range_succ, show 2 * (m / 2) = m by omega]
      ring

end CoreIdentityEllipticW

end Lib.HilbertGalois.QBCI
