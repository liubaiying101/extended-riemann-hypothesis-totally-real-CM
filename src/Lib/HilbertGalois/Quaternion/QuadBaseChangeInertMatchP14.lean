module

public import Lib.HilbertGalois.Quaternion.SplitQuadExtensionBase
import Lib.Adelic.Adeles.IdeleModulus
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP13
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentitySplit

lemma inert_locInt_basis {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2) :
    let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
    ∃ θ : New.LocInt w,
      (∀ a b : New.LocField (w.below F),
        Valued.v (ι a + ι b * θ.1) = max (Valued.v a) (Valued.v b)) ∧
      (∀ z : New.LocField w, ∃ a b : New.LocField (w.below F), z = ι a + ι b * θ.1) ∧
      (New.locMap (quadExtGalAut F d).toRingHom hwσ θ.1 ≠ θ.1) := by
  intro ι
  let v := w.below F
  let inclInt : New.LocInt v →+* New.LocInt w :=
    RingHom.codRestrict (ι.comp (New.LocInt v).subtype) (New.LocInt w) fun x ↦ by
      change Valued.v (ι x.1) ≤ 1
      rw [v_locIncl_inert F hd h2 hσ hwσ hinert]
      exact x.2
  have _ : IsLocalHom inclInt := ⟨fun x hx ↦ by
    rw [isUnit_iff_exists_inv] at hx ⊢
    obtain ⟨y, hy⟩ := hx
    have hvx : Valued.v x.1 = 1 := by
      have hvy : Valued.v (ι x.1) * Valued.v y.1 = 1 := by
        have := congrArg (fun z : New.LocInt w ↦ Valued.v z.1) hy
        simpa [inclInt] using this
      have h1 : Valued.v (ι x.1) ≤ 1 := by
        rw [v_locIncl_inert F hd h2 hσ hwσ hinert]; exact x.2
      have hle : Valued.v (ι x.1) = 1 := le_antisymm h1 (by
        by_contra hlt; push Not at hlt
        have hlt2 : Valued.v (ι x.1) * Valued.v y.1 < 1 :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left y.2 zero_le) (by rwa [mul_one])
        exact hlt2.ne hvy)
      rwa [v_locIncl_inert F hd h2 hσ hwσ hinert] at hle
    have hx_ne : x.1 ≠ 0 := fun h0 ↦ by simp [h0] at hvx
    exact ⟨⟨x.1⁻¹, by change Valued.v x.1⁻¹ ≤ 1; rw [map_inv₀, hvx, inv_one]⟩,
      Subtype.ext (mul_inv_cancel₀ hx_ne)⟩⟩
  let resIncl : New.ResField v →+* New.ResField w := IsLocalRing.ResidueField.map inclInt
  have hres_ne_top : ∃ α_bar : New.ResField w, α_bar ∉ Set.range resIncl := by
    by_contra h_all
    push Not at h_all
    have hsurj : Function.Surjective resIncl := fun y ↦ h_all y
    have hbij : Function.Bijective resIncl := ⟨resIncl.injective, hsurj⟩
    have hcard := Nat.card_congr (Equiv.ofBijective resIncl hbij)
    rw [New.card_ResField, New.card_ResField, hinert] at hcard
    have hq_gt : 1 < v.q := by
      let _ := Fintype.ofFinite (New.ResField v)
      have : 1 < Fintype.card (New.ResField v) := Fintype.one_lt_card
      rwa [← Nat.card_eq_fintype_card, New.card_ResField] at this
    nlinarith
  obtain ⟨α_bar, hα_bar⟩ := hres_ne_top
  obtain ⟨θ, hθ⟩ := IsLocalRing.residue_surjective α_bar
  have hθ_res : New.residueOrZero θ.1 = α_bar := by rw [New.residueOrZero_coe, hθ]
  have hv_theta : Valued.v θ.1 = 1 := by
    by_contra hlt
    have hlt' : Valued.v θ.1 < 1 := lt_of_le_of_ne θ.2 hlt
    apply hα_bar
    refine ⟨0, ?_⟩
    rw [map_zero, ← hθ_res, (New.residueOrZero_eq_zero_iff_lt θ.2).mpr hlt']
  have hval : ∀ a b : New.LocField v,
      Valued.v (ι a + ι b * θ.1) = max (Valued.v a) (Valued.v b) := by
    intro a b
    by_cases hb0 : b = 0
    · rw [hb0, map_zero, zero_mul, add_zero, v_locIncl_inert F hd h2 hσ hwσ hinert,
        map_zero, max_eq_left zero_le]
    by_cases ha0 : a = 0
    · rw [ha0, map_zero, zero_add, map_mul, v_locIncl_inert F hd h2 hσ hwσ hinert,
        hv_theta, mul_one, map_zero, max_eq_right zero_le]
    by_cases hle : Valued.v b ≤ Valued.v a
    · have h_quot_le : Valued.v (b / a) ≤ 1 := by
        rw [map_div₀]; exact div_le_one_of_le₀ hle zero_le
      have h_res_eq : resIncl (New.residueOrZero (b / a)) =
          New.residueOrZero (ι (b / a)) := by
        rw [New.residueOrZero_coe ⟨b / a, h_quot_le⟩, New.residueOrZero_coe ⟨ι (b / a),
          by change Valued.v (ι (b / a)) ≤ 1; rw [v_locIncl_inert F hd h2 hσ hwσ hinert]; exact h_quot_le⟩]
        exact IsLocalRing.ResidueField.map_residue inclInt ⟨b / a, h_quot_le⟩
      have h1 : Valued.v (1 + ι (b / a) * θ.1) = 1 := by
        refine le_antisymm
          (Valued.v.map_add_le (by simp) (by
            rw [map_mul, v_locIncl_inert F hd h2 hσ hwσ hinert]
            exact mul_le_one' h_quot_le θ.2)) ?_
        by_contra hlt
        rw [not_le] at hlt
        have hsum_le : Valued.v (1 + ι (b / a) * θ.1) ≤ 1 := le_of_lt hlt
        have h0 := (New.residueOrZero_eq_zero_iff_lt hsum_le).mpr hlt
        rw [residueOrZero_add_of_le (by simp) (by
            rw [map_mul, v_locIncl_inert F hd h2 hσ hwσ hinert]
            exact mul_le_one' h_quot_le θ.2),
          residueOrZero_mul_of_le (by
            rw [v_locIncl_inert F hd h2 hσ hwσ hinert]; exact h_quot_le) θ.2,
          ← h_res_eq, hθ_res, show New.residueOrZero (1 : New.LocField w) = 1 from by
            rw [show (1 : New.LocField w) = ((1 : New.LocInt w) : New.LocField w) from rfl,
              New.residueOrZero_coe, map_one]] at h0
        have hne0 : resIncl (New.residueOrZero (b / a)) ≠ 0 := by
          intro hz
          rw [hz, zero_mul, add_zero] at h0
          exact one_ne_zero h0
        apply hα_bar
        refine ⟨-(New.residueOrZero (b / a))⁻¹, ?_⟩
        rw [map_neg, map_inv₀]
        apply mul_left_cancel₀ hne0
        rw [mul_neg, mul_inv_cancel₀ hne0]
        exact (eq_neg_of_add_eq_zero_right h0).symm
      have hfact : ι a + ι b * θ.1 = ι a * (1 + ι (b / a) * θ.1) := by
        rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ ha0]
      rw [hfact, map_mul, h1, mul_one, v_locIncl_inert F hd h2 hσ hwσ hinert,
        max_eq_left hle]
    · have hlt : Valued.v a < Valued.v b := lt_of_not_ge hle
      have h_quot_lt : Valued.v (a / b) < 1 := by
        rw [map_div₀, div_lt_iff₀ (Valued.v.pos_iff.mpr hb0), one_mul]
        exact hlt
      have h_eq_b : Valued.v (ι (a / b) + θ.1) = 1 := by
        have hv_iab : Valued.v (ι (a / b)) < Valued.v θ.1 := by
          rw [v_locIncl_inert F hd h2 hσ hwσ hinert, hv_theta]
          exact h_quot_lt
        have hle_max : Valued.v (ι (a / b) + θ.1) ≤ 1 := by
          rw [← hv_theta]
          exact Valued.v.map_add_le (le_of_lt hv_iab) le_rfl
        have hge_max : 1 ≤ Valued.v (ι (a / b) + θ.1) := by
          rw [← hv_theta]
          have hsub : θ.1 = (ι (a / b) + θ.1) - ι (a / b) := by ring
          have h1 : Valued.v ((ι (a / b) + θ.1) - ι (a / b)) ≤
              max (Valued.v (ι (a / b) + θ.1)) (Valued.v (ι (a / b))) :=
            Valued.v.map_sub_le (le_max_left _ _) (le_max_right _ _)
          rw [← hsub] at h1
          rcases le_max_iff.mp h1 with h | h
          · exact h
          · exfalso; exact (not_le_of_gt hv_iab) h
        exact le_antisymm hle_max hge_max
      have hfact : ι a + ι b * θ.1 = ι b * (ι (a / b) + θ.1) := by
        rw [mul_add, ← map_mul, mul_div_cancel₀ _ hb0]
      rw [hfact, map_mul, h_eq_b, mul_one, v_locIncl_inert F hd h2 hσ hwσ hinert,
        max_eq_right (le_of_lt hlt)]
  have hθ_ne : New.locMap (quadExtGalAut F d).toRingHom hwσ θ.1 ≠ θ.1 := by
    intro heq
    obtain ⟨c, hc⟩ := (fixedPoints_locSigma F hd h2 hσ hwσ θ.1).mp heq
    have h0 := hval (-c) 1
    rw [← hc, map_neg, map_one, one_mul, neg_add_cancel, map_zero] at h0
    have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ 0 := (le_max_right (Valued.v (-c)) 1).trans_eq <| by
      simpa using h0.symm
    exact not_le_of_gt zero_lt_one h1
  let _ : Algebra (New.LocField v) (New.LocField w) := ι.toAlgebra
  have _ : Module.Finite (New.LocField v) (New.LocField w) :=
    (New.IsPlaceOver.finite_and_localNorm_eq_norm F w).1
  have hfin2 := finrank_locField_inert F hd h2 hσ hwσ
  have hspan : Submodule.span (New.LocField v) ({1, θ.1} : Set (New.LocField w)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hlind : LinearIndependent (New.LocField v) ![1, θ.1] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : c 0 • (1 : New.LocField w) + c 1 • θ.1 = 0 := by
        simpa [Fin.sum_univ_two] using hc
      change ι (c 0) * 1 + ι (c 1) * θ.1 = 0 at h0
      rw [mul_one] at h0
      have hv0 := hval (c 0) (c 1)
      rw [h0, map_zero] at hv0
      have hc0 : c 0 = 0 := by_contra fun hne ↦
        (Valued.v.ne_zero_iff.mpr hne) (le_antisymm (hv0 ▸ le_max_left _ _) zero_le)
      have hc1 : c 1 = 0 := by_contra fun hne ↦
        (Valued.v.ne_zero_iff.mpr hne) (le_antisymm (hv0 ▸ le_max_right _ _) zero_le)
      intro i; fin_cases i <;> simp [hc0, hc1]
    have hset : ({1, θ.1} : Set (New.LocField w)) = Set.range ![1, θ.1] := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr h2.symm),
        fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr h2.symm)⟩
    rw [hset, finrank_span_eq_card hlind, Fintype.card_fin, hfin2]
  refine ⟨θ, hval, fun z ↦ ?_, hθ_ne⟩
  have hz : z ∈ Submodule.span (New.LocField v) ({1, θ.1} : Set (New.LocField w)) := hspan ▸ Submodule.mem_top
  rw [Submodule.mem_span_pair] at hz
  obtain ⟨a, b, hab⟩ := hz
  refine ⟨a, b, ?_⟩
  change ι a * 1 + ι b * θ.1 = z at hab
  rw [mul_one] at hab
  exact hab.symm

lemma card_LocInt_quot_mulLeft {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (d : New.LocInt v) (hd : d ≠ 0) :
    let t : ℕ := (-(Valued.v d.1).log).natAbs
    Finite (New.LocInt v ⧸ (AddMonoidHom.mulLeft d).range) ∧
      Nat.card (New.LocInt v ⧸ (AddMonoidHom.mulLeft d).range) = v.q ^ t := by
  intro t
  have hd_ne : d.1 ≠ 0 := fun h0 ↦ hd (Subtype.ext h0)
  have hvd_ne : Valued.v d.1 ≠ 0 := Valued.v.ne_zero_iff.mpr hd_ne
  obtain ⟨e, he⟩ := WithZero.ne_zero_iff_exists.mp hvd_ne
  have he_le : Multiplicative.toAdd e ≤ 0 := by
    have hv1 : Valued.v d.1 ≤ 1 := d.2
    rw [← he] at hv1
    change WithZero.exp (Multiplicative.toAdd e) ≤ WithZero.exp 0 at hv1
    rwa [WithZero.exp_le_exp] at hv1
  have ht_eq : (t : ℤ) = -Multiplicative.toAdd e := by
    have hlog : (Valued.v d.1).log = Multiplicative.toAdd e := by
      rw [← he]; exact WithZero.log_exp _
    simp only [t, hlog]
    omega
  have hvd_exp : Valued.v d.1 = WithZero.exp (-(t : ℤ)) := by
    rw [← he, ht_eq, neg_neg]; rfl
  let S : Set (New.LocField v ⧸ (New.LocInt v).toAddSubgroup) :=
    {q | Valued.v q.out ≤ WithZero.exp (t : ℤ)}
  have hcard := card_ball_quotient_LocInt v t
  let f : (New.LocInt v ⧸ (AddMonoidHom.mulLeft d).range) ≃ S :=
    Equiv.ofBijective
      (fun q ↦ Quotient.liftOn' q
        (fun x ↦ ⟨QuotientAddGroup.mk (d.1⁻¹ * x.1), (v_out_le_exp_iff v t (d.1⁻¹ * x.1) _ rfl).mpr (by
          rw [map_mul, map_inv₀, hvd_exp, ← WithZero.exp_neg, neg_neg]
          calc WithZero.exp (t : ℤ) * Valued.v x.1 ≤ WithZero.exp (t : ℤ) * 1 :=
                mul_le_mul_of_nonneg_left x.2 zero_le
            _ = WithZero.exp (t : ℤ) := mul_one _)⟩)
        fun x y h ↦ Subtype.ext <| QuotientAddGroup.eq.mpr <| by
          have hmem : -x + y ∈ (AddMonoidHom.mulLeft d).range := QuotientAddGroup.leftRel_apply.mp h
          obtain ⟨z, hz⟩ := hmem
          have hz' : d.1 * z.1 = -x.1 + y.1 := congrArg Subtype.val hz
          change -(d.1⁻¹ * x.1) + d.1⁻¹ * y.1 ∈ New.LocInt v
          have heq : -(d.1⁻¹ * x.1) + d.1⁻¹ * y.1 = z.1 := by
            calc -(d.1⁻¹ * x.1) + d.1⁻¹ * y.1 = d.1⁻¹ * (-x.1 + y.1) := by ring
              _ = d.1⁻¹ * (d.1 * z.1) := by rw [hz']
              _ = z.1 := inv_mul_cancel_left₀ hd_ne _
          rw [heq]; exact z.2)
      ⟨fun q₁ q₂ h ↦ by
        induction q₁ using QuotientAddGroup.induction_on with | _ x =>
        induction q₂ using QuotientAddGroup.induction_on with | _ y =>
        have hmk : (QuotientAddGroup.mk (d.1⁻¹ * x.1) : New.LocField v ⧸ (New.LocInt v).toAddSubgroup) =
            QuotientAddGroup.mk (d.1⁻¹ * y.1) := congrArg Subtype.val h
        have hmem := QuotientAddGroup.eq.mp hmk
        change -(d.1⁻¹ * x.1) + d.1⁻¹ * y.1 ∈ New.LocInt v at hmem
        apply QuotientAddGroup.eq.mpr
        refine ⟨⟨-(d.1⁻¹ * x.1) + d.1⁻¹ * y.1, hmem⟩, Subtype.ext ?_⟩
        change d.1 * (-(d.1⁻¹ * x.1) + d.1⁻¹ * y.1) = -x.1 + y.1
        rw [mul_add, mul_neg, mul_inv_cancel_left₀ hd_ne, mul_inv_cancel_left₀ hd_ne],
      fun ⟨q, hq⟩ ↦ by
        have hdx : Valued.v (d.1 * q.out) ≤ 1 := by
          rw [map_mul, hvd_exp]
          calc WithZero.exp (-(t : ℤ)) * Valued.v q.out
              ≤ WithZero.exp (-(t : ℤ)) * WithZero.exp (t : ℤ) := mul_le_mul_of_nonneg_left hq zero_le
            _ = 1 := by rw [← WithZero.exp_add]; simp
        refine ⟨QuotientAddGroup.mk ⟨d.1 * q.out, hdx⟩, Subtype.ext ?_⟩
        change (QuotientAddGroup.mk (d.1⁻¹ * (d.1 * q.out)) :
          New.LocField v ⧸ (New.LocInt v).toAddSubgroup) = q
        rw [inv_mul_cancel_left₀ hd_ne]
        exact Quotient.out_eq q⟩
  have _ : Finite S := hcard.1
  exact ⟨Finite.of_equiv S f.symm, (Nat.card_congr f).trans hcard.2⟩

end CoreIdentitySplit

end Lib.HilbertGalois.QBCI
