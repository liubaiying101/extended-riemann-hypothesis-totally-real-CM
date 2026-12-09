module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP11
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP22
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP27
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP40
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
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

lemma ell_e2_res_step_equiv {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    {p₀ q₀ : New.LocField (w.below F)}
    (hq₀ : Valued.v q₀ = WithZero.exp (-1))
    (hp₀ : Valued.v p₀ ≤ WithZero.exp (-1))
    (hirred_w : ¬ ∃ α : New.LocField w,
      α ^ 2 - New.locMap (algebraMap F (quadExtField F d)) rfl p₀ * α +
        New.locMap (algebraMap F (quadExtField F d)) rfl q₀ = 0)
    (hnorm_w : ∀ x : EllAlg (New.locMap (algebraMap F (quadExtField F d)) rfl p₀)
        (New.locMap (algebraMap F (quadExtField F d)) rfl q₀),
      Valued.v (ellNm x) = max (Valued.v x.re ^ 2) (WithZero.exp (-1) * Valued.v x.im ^ 2))
    (j : ℕ) :
    let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
    let Z_w := ellCentSubgroup hirred_w
    let U_w := Z_w ⊓ New.localIntGL (Fin 2) w
    let ϖ_w : (New.LocField w)ˣ := Units.map ι.toMonoidHom (New.uniformizer (w.below F))
    let h_d (r : ℕ) : GL (Fin 2) (New.LocField w) := diagGL2 1 (ϖ_w ^ r)
    let U_d (r : ℕ) : Subgroup U_w :=
      (Z_w ⊓ (New.localIntGL (Fin 2) w).map (MulAut.conj (h_d r)).toMonoidHom).subgroupOf U_w
    ∀ u₀ : U_w,
      ∃ e : New.ResField w ≃
        { q : U_w ⧸ U_d (j + 1) // (QuotientGroup.mk q.out : U_w ⧸ U_d j) = QuotientGroup.mk u₀ },
        ∀ δ_bar : New.ResField w,
          ∃ δ : New.LocInt w, New.residueOrZero δ.1 = δ_bar ∧
          ∃ hx : (⟨1, ϖ_w.1 ^ j * δ.1⟩ : EllAlg (ι p₀) (ι q₀)) ≠ 0,
          ∃ hxU : ellToMatGL hirred_w ⟨1, ϖ_w.1 ^ j * δ.1⟩ hx ∈ U_w,
            (e δ_bar).1 = QuotientGroup.mk (u₀ * ⟨ellToMatGL hirred_w ⟨1, ϖ_w.1 ^ j * δ.1⟩ hx, hxU⟩) := by
  intro ι Z_w U_w ϖ_w h_d U_d u₀
  have hιq₀ : Valued.v (ι q₀) = WithZero.exp (-1) := by
    rwa [v_locIncl_inert F hd h2 hσ hwσ hinert]
  have hιp₀ : Valued.v (ι p₀) ≤ WithZero.exp (-1) := by
    rwa [v_locIncl_inert F hd h2 hσ hwσ hinert]
  have hϖw_v : Valued.v ϖ_w.1 = WithZero.exp (-1) := by
    change Valued.v (ι (New.uniformizer (w.below F)).1) = _
    rw [v_locIncl_inert F hd h2 hσ hwσ hinert, New.v_uniformizer]
  have hmc := ell_Z_closed_and_maxCompact w (Or.inr rfl) hιq₀ hιp₀ hirred_w hnorm_w
  have hmem_Kw := hmc.2.2.2.2
  have huw := ell_e2_uw_quot_props hd h2 hσ hwσ hinert hq₀ hp₀ hirred_w hnorm_w
  have hN (s : ℕ) : (U_d s).Normal := by
    constructor; intro n hn g
    obtain ⟨xn, hxn, hgn⟩ := n.2.1; obtain ⟨xg, hxg, hgg⟩ := g.2.1
    have hcomm : g.1 * n.1 = n.1 * g.1 := by
      apply Units.ext; change g.1.1 * n.1.1 = n.1.1 * g.1.1
      rw [congrArg Units.val hgg, congrArg Units.val hgn]
      exact (ellToMat_mul xg xn).symm.trans (by rw [mul_comm]; exact ellToMat_mul xn xg)
    have heq : g * n * g⁻¹ = n := Subtype.ext (by
      change g.1 * n.1 * g.1⁻¹ = n.1; rw [hcomm]; group)
    rwa [heq]
  let _ (s : ℕ) : (U_d s).Normal := hN s
  let _ : Fintype (New.ResField w) := Fintype.ofFinite _
  have hw_pos : 0 < w.q := by
    rw [← New.card_ResField w, Nat.card_eq_fintype_card]; exact Fintype.card_pos
  have hfin_Ud (s : ℕ) : Finite (U_w ⧸ U_d s) :=
    Nat.finite_of_card_ne_zero (by rw [huw.1 s]; exact pow_ne_zero _ hw_pos.ne')
  let _ (s : ℕ) : Fintype (U_w ⧸ U_d s) := Fintype.ofFinite _
  have hsub : U_d (j + 1) ≤ U_d j := huw.2.2.2.1 j (j + 1) (by omega)
  let π : U_w ⧸ U_d (j + 1) →* U_w ⧸ U_d j := QuotientGroup.map _ _ (MonoidHom.id _) hsub
  have hπ_eval (q : U_w ⧸ U_d (j + 1)) : π q = QuotientGroup.mk q.out := by
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  let z_lift (r : New.ResField w) : New.LocInt w := (IsLocalRing.residue_surjective r).choose
  have hz_lift (r : New.ResField w) : New.residueOrZero (z_lift r).1 = r := by
    rw [New.residueOrZero_coe]; exact (IsLocalRing.residue_surjective r).choose_spec
  have hδ_in_U (δ : New.LocInt w) :
      ∃ hx : (⟨1, ϖ_w.1 ^ j * δ.1⟩ : EllAlg (ι p₀) (ι q₀)) ≠ 0,
        ∃ hxU : ellToMatGL hirred_w ⟨1, ϖ_w.1 ^ j * δ.1⟩ hx ∈ U_w,
          (⟨ellToMatGL hirred_w ⟨1, ϖ_w.1 ^ j * δ.1⟩ hx, hxU⟩ : U_w) ∈ U_d j := by
    have hx : (⟨1, ϖ_w.1 ^ j * δ.1⟩ : EllAlg (ι p₀) (ι q₀)) ≠ 0 :=
      fun h0 ↦ one_ne_zero (congrArg EllAlg.re h0)
    have hnm1 : Valued.v (ellNm (⟨1, ϖ_w.1 ^ j * δ.1⟩ : EllAlg (ι p₀) (ι q₀))) = 1 := by
      rw [hnorm_w, map_one, one_pow]
      refine max_eq_left ?_
      rw [map_mul, map_pow, hϖw_v, ← WithZero.exp_nsmul, nsmul_eq_mul, sq]
      calc WithZero.exp (-1) * ((WithZero.exp ((j : ℤ) * -1) * Valued.v δ.1) *
              (WithZero.exp ((j : ℤ) * -1) * Valued.v δ.1))
          ≤ WithZero.exp (-1) * ((1 * 1) * (1 * 1)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ zero_le zero_le) zero_le <;>
              exact mul_le_mul (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega) δ.2 zero_le zero_le
        _ = WithZero.exp (-1) := by norm_num
        _ ≤ 1 := by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
    have hxU : ellToMatGL hirred_w ⟨1, ϖ_w.1 ^ j * δ.1⟩ hx ∈ U_w :=
      ⟨⟨_, hx, rfl⟩, (hmem_Kw _ hx).mpr hnm1⟩
    refine ⟨hx, hxU, (huw.2.2.1 j ⟨_, hxU⟩).mpr ?_⟩
    change Valued.v (ϖ_w.1 ^ j * δ.1) ≤ WithZero.exp (-(j : ℤ))
    rw [map_mul, map_pow, hϖw_v, ← WithZero.exp_nsmul, nsmul_eq_mul]
    calc WithZero.exp ((j : ℤ) * -1) * Valued.v δ.1
        ≤ WithZero.exp (-(j : ℤ)) * 1 :=
          mul_le_mul (WithZero.exp_le_exp.mpr (by omega)) δ.2 zero_le zero_le
      _ = WithZero.exp (-(j : ℤ)) := mul_one _
  let Fib := { q : U_w ⧸ U_d (j + 1) // (QuotientGroup.mk q.out : U_w ⧸ U_d j) = QuotientGroup.mk u₀ }
  let stepFn (δ_bar : New.ResField w) : Fib :=
    let δ := z_lift δ_bar
    let hx := (hδ_in_U δ).choose
    let hxU := (hδ_in_U δ).choose_spec.choose
    let hδ_j := (hδ_in_U δ).choose_spec.choose_spec
    ⟨QuotientGroup.mk (u₀ * ⟨ellToMatGL hirred_w ⟨1, ϖ_w.1 ^ j * δ.1⟩ hx, hxU⟩), by
      rw [← hπ_eval]
      change QuotientGroup.mk (u₀ * ⟨ellToMatGL hirred_w ⟨1, ϖ_w.1 ^ j * δ.1⟩ hx, hxU⟩ : U_w) =
        QuotientGroup.mk u₀
      rw [QuotientGroup.eq]
      have h_eq : (u₀ * ⟨ellToMatGL hirred_w ⟨1, ϖ_w.1 ^ j * δ.1⟩ hx, hxU⟩)⁻¹ * u₀ =
          (⟨ellToMatGL hirred_w ⟨1, ϖ_w.1 ^ j * δ.1⟩ hx, hxU⟩ : U_w)⁻¹ := by group
      rw [h_eq]
      exact (U_d j).inv_mem hδ_j⟩
  have hstep_inj : Function.Injective stepFn := by
    intro δ₁ δ₂ h
    have hq' : (QuotientGroup.mk ⟨_, (hδ_in_U (z_lift δ₁)).choose_spec.choose⟩ : U_w ⧸ U_d (j + 1)) =
        QuotientGroup.mk ⟨_, (hδ_in_U (z_lift δ₂)).choose_spec.choose⟩ := by
      have hm1 : (QuotientGroup.mk (u₀ * ⟨_, (hδ_in_U (z_lift δ₁)).choose_spec.choose⟩ : U_w) :
          U_w ⧸ U_d (j + 1)) = QuotientGroup.mk (u₀ : U_w) * QuotientGroup.mk _ := rfl
      have hm2 : (QuotientGroup.mk (u₀ * ⟨_, (hδ_in_U (z_lift δ₂)).choose_spec.choose⟩ : U_w) :
          U_w ⧸ U_d (j + 1)) = QuotientGroup.mk (u₀ : U_w) * QuotientGroup.mk _ := rfl
      have hm := congrArg Subtype.val h
      exact mul_left_cancel (hm1.symm.trans (hm.trans hm2))
    rw [huw.2.2.2.2 (j + 1)] at hq'
    have h00_1 : (⟨ellToMatGL hirred_w ⟨1, ϖ_w.1 ^ j * (z_lift δ₁).1⟩ _,
        (hδ_in_U (z_lift δ₁)).choose_spec.choose⟩ : U_w).1.1 0 0 = 1 := rfl
    have h10_1 : (⟨ellToMatGL hirred_w ⟨1, ϖ_w.1 ^ j * (z_lift δ₁).1⟩ _,
        (hδ_in_U (z_lift δ₁)).choose_spec.choose⟩ : U_w).1.1 1 0 = ϖ_w.1 ^ j * (z_lift δ₁).1 := rfl
    have h00_2 : (⟨ellToMatGL hirred_w ⟨1, ϖ_w.1 ^ j * (z_lift δ₂).1⟩ _,
        (hδ_in_U (z_lift δ₂)).choose_spec.choose⟩ : U_w).1.1 0 0 = 1 := rfl
    have h10_2 : (⟨ellToMatGL hirred_w ⟨1, ϖ_w.1 ^ j * (z_lift δ₂).1⟩ _,
        (hδ_in_U (z_lift δ₂)).choose_spec.choose⟩ : U_w).1.1 1 0 = ϖ_w.1 ^ j * (z_lift δ₂).1 := rfl
    rw [h00_1, h10_1, h00_2, h10_2, one_mul, mul_one,
      show ϖ_w.1 ^ j * (z_lift δ₂).1 - ϖ_w.1 ^ j * (z_lift δ₁).1 =
        ϖ_w.1 ^ j * ((z_lift δ₂).1 - (z_lift δ₁).1) by ring,
      map_mul, map_pow, hϖw_v, ← WithZero.exp_nsmul, nsmul_eq_mul] at hq'
    have hlt : Valued.v ((z_lift δ₂).1 - (z_lift δ₁).1) < 1 := by
      rcases eq_or_ne (Valued.v ((z_lift δ₂).1 - (z_lift δ₁).1)) 0 with h0 | hne0
      · rw [h0]; exact zero_lt_one
      · obtain ⟨ed, hed⟩ := WithZero.ne_zero_iff_exists.mp hne0
        rw [← hed, show (ed : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ed) from rfl,
          ← WithZero.exp_add, WithZero.exp_le_exp] at hq'
        rw [← hed, show (ed : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ed) from rfl,
          ← WithZero.exp_zero, WithZero.exp_lt_exp]
        omega
    have h0 := (New.residueOrZero_eq_zero_iff_lt (Valued.v.map_sub_le (z_lift δ₂).2 (z_lift δ₁).2)).mpr hlt
    rw [residueOrZero_sub_of_le (z_lift δ₂).2 (z_lift δ₁).2, hz_lift, hz_lift, sub_eq_zero] at h0
    exact h0.symm
  have hcard_fib : Nat.card Fib = w.q := by
    let _ : Fintype (U_w ⧸ U_d (j + 1)) := Fintype.ofFinite _
    let _ : Fintype (U_w ⧸ U_d j) := Fintype.ofFinite _
    have hsurj : Function.Surjective π := fun q ↦ by
      induction q using QuotientGroup.induction_on with | _ x =>
      exact ⟨QuotientGroup.mk x, rfl⟩
    have hker_card : Nat.card (MonoidHom.ker π) = w.q := by
      have heqv := QuotientGroup.quotientKerEquivOfSurjective π hsurj
      have hidx : (MonoidHom.ker π).index = Nat.card (U_w ⧸ U_d j) := Nat.card_congr heqv.toEquiv
      have hprod := (MonoidHom.ker π).card_mul_index
      rw [hidx, huw.1 (j + 1), huw.1 j, pow_succ'] at hprod
      let _ : Fintype (New.ResField w) := Fintype.ofFinite _
      have hq_pos : 0 < w.q := by
        rw [← New.card_ResField w, Nat.card_eq_fintype_card]; exact Fintype.card_pos
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hq_pos j) hprod
    have hfib_eq : Fib ≃ MonoidHom.ker π :=
      { toFun := fun q ↦ ⟨(QuotientGroup.mk u₀ : U_w ⧸ U_d (j + 1))⁻¹ * q.1, by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hπ_eval q.1, q.2,
            show π (QuotientGroup.mk u₀) = QuotientGroup.mk u₀ from rfl]; group⟩
        invFun := fun k ↦ ⟨(QuotientGroup.mk u₀ : U_w ⧸ U_d (j + 1)) * k.1, by
          rw [← hπ_eval, map_mul, MonoidHom.mem_ker.mp k.2, mul_one]; rfl⟩
        left_inv := fun q ↦ Subtype.ext (mul_inv_cancel_left _ _)
        right_inv := fun k ↦ Subtype.ext (inv_mul_cancel_left _ _) }
    rw [Nat.card_congr hfib_eq, hker_card]
  let _ := Fintype.ofFinite (New.ResField w)
  let _ := Fintype.ofFinite Fib
  have hcard_eq : Fintype.card (New.ResField w) = Fintype.card Fib := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, New.card_ResField, hcard_fib]
  let e : New.ResField w ≃ Fib :=
    Equiv.ofBijective stepFn ((Fintype.bijective_iff_injective_and_card stepFn).mpr ⟨hstep_inj, hcard_eq⟩)
  refine ⟨e, fun δ_bar ↦ ⟨z_lift δ_bar, hz_lift δ_bar,
    (hδ_in_U (z_lift δ_bar)).choose, (hδ_in_U (z_lift δ_bar)).choose_spec.choose, rfl⟩⟩

end CoreIdentityEllipticW

end Lib.HilbertGalois.QBCI
