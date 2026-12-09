module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP30
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP04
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

lemma p31_wellDef {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (ϖ_w : New.LocInt w)
    (hϖw_def : ϖ_w.1 = New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
      (New.uniformizer (w.below F)).1)
    (α : New.LocInt (w.below F)) (m : ℕ) (x y : New.LocInt w)
    (hxy : (QuotientAddGroup.mk x : New.LocInt w ⧸
        (AddMonoidHom.mulLeft (ϖ_w ^ (m + 1))).range) =
      QuotientAddGroup.mk y) :
    Valued.v (x.1 * New.locMap (quadExtGalAut F d).toRingHom hwσ x.1 -
        New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl α.1) ≤
        WithZero.exp (-((m + 1 : ℕ) : ℤ)) ↔
      Valued.v (y.1 * New.locMap (quadExtGalAut F d).toRingHom hwσ y.1 -
          New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl α.1) ≤
        WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
  let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
  let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
  have hϖw_v : Valued.v ϖ_w.1 = WithZero.exp (-1) := by
    rw [hϖw_def, v_locIncl_inert F hd h2 hσ hwσ hinert, New.v_uniformizer]
  have hmem := QuotientAddGroup.eq.mp hxy
  change -x + y ∈ (AddMonoidHom.mulLeft (ϖ_w ^ (m + 1))).range at hmem
  rw [locInt_mulLeft_pow_iff w ϖ_w hϖw_v (m + 1)] at hmem
  have hdiff_le : Valued.v (y.1 * σ y.1 - x.1 * σ x.1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
    have heq : y.1 * σ y.1 - x.1 * σ x.1 =
        (y.1 - x.1) * σ y.1 + x.1 * σ (y.1 - x.1) := by
      rw [map_sub]; ring
    rw [heq]
    refine Valued.v.map_add_le ?_ ?_
    · rw [map_mul, show y.1 - x.1 = (-x + y).1 from by push_cast; ring]
      calc Valued.v ((-x + y).1) * Valued.v (σ y.1)
          ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) * 1 :=
            mul_le_mul hmem (by rw [v_locSigma F hwσ]; exact y.2) zero_le zero_le
        _ = WithZero.exp (-((m + 1 : ℕ) : ℤ)) := mul_one _
    · rw [map_mul, v_locSigma F hwσ, show y.1 - x.1 = (-x + y).1 from by push_cast; ring]
      calc Valued.v x.1 * Valued.v ((-x + y).1)
          ≤ 1 * WithZero.exp (-((m + 1 : ℕ) : ℤ)) := mul_le_mul x.2 hmem zero_le zero_le
        _ = WithZero.exp (-((m + 1 : ℕ) : ℤ)) := one_mul _
  constructor <;> intro h
  · rw [show y.1 * σ y.1 - ι α.1 = (x.1 * σ x.1 - ι α.1) + (y.1 * σ y.1 - x.1 * σ x.1) by ring]
    exact Valued.v.map_add_le h hdiff_le
  · rw [show x.1 * σ x.1 - ι α.1 = (y.1 * σ y.1 - ι α.1) - (y.1 * σ y.1 - x.1 * σ x.1) by ring]
    exact Valued.v.map_sub_le h hdiff_le

lemma p31_unit_of_mem {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (α : New.LocInt (w.below F)) (hα : Valued.v α.1 = 1) (m : ℕ) (x : New.LocInt w)
    (hx : Valued.v (x.1 * New.locMap (quadExtGalAut F d).toRingHom hwσ x.1 -
      New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl α.1) ≤
        WithZero.exp (-((m + 1 : ℕ) : ℤ))) :
    Valued.v x.1 = 1 := by
  let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
  let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
  have hlt : Valued.v (x.1 * σ x.1 - ι α.1) < 1 :=
    lt_of_le_of_lt hx (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  have hnm1 : Valued.v (x.1 * σ x.1) = 1 := by
    have hια : Valued.v (ι α.1) = 1 := by rw [v_locIncl_inert F hd h2 hσ hwσ hinert, hα]
    refine le_antisymm (by rw [map_mul, v_locSigma F hwσ]; exact mul_le_one' x.2 x.2) ?_
    by_contra hlt1; rw [not_le] at hlt1
    have hlt_bad : (1 : WithZero (Multiplicative ℤ)) < 1 := by
      calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (ι α.1) := hια.symm
        _ = Valued.v (x.1 * σ x.1 - (x.1 * σ x.1 - ι α.1)) := by congr 1; ring
        _ ≤ max (Valued.v (x.1 * σ x.1)) (Valued.v (x.1 * σ x.1 - ι α.1)) :=
            Valued.v.map_sub_le (le_max_left _ _) (le_max_right _ _)
        _ < 1 := max_lt hlt1 hlt
    exact lt_irrefl 1 hlt_bad
  rw [map_mul, v_locSigma F hwσ] at hnm1
  refine le_antisymm x.2 ?_
  by_contra hlt1; rw [not_le] at hlt1
  have hsq : Valued.v x.1 * Valued.v x.1 < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left x.2 zero_le) (by rwa [mul_one])
  exact hsq.ne hnm1

lemma p31_base_card {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (ϖ_w : New.LocInt w)
    (hϖw_def : ϖ_w.1 = New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
      (New.uniformizer (w.below F)).1)
    (α : New.LocInt (w.below F)) (hα : Valued.v α.1 = 1) :
    Nat.card { q : New.LocInt w ⧸ (AddMonoidHom.mulLeft (ϖ_w ^ (0 + 1))).range |
      Valued.v (q.out.1 * New.locMap (quadExtGalAut F d).toRingHom hwσ q.out.1 -
        New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl α.1) ≤
          WithZero.exp (-((0 + 1 : ℕ) : ℤ)) } =
      ((w.below F).q + 1) * (w.below F).q ^ 0 := by
  let v := w.below F
  let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
  let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
  have hϖw_v : Valued.v ϖ_w.1 = WithZero.exp (-1) := by
    rw [hϖw_def, v_locIncl_inert F hd h2 hσ hwσ hinert, New.v_uniformizer]
  let N := inertResNorm hd h2 hσ hwσ hinert
  have hN := inertResNorm_surj_and_ker_card hd h2 hσ hwσ hinert
  have hα_res_ne : New.residueOrZero α.1 ≠ 0 := fun h0 ↦ by
    have := (New.residueOrZero_eq_zero_iff_lt α.2).mp h0
    rw [hα] at this
    exact lt_irrefl 1 this
  let α_u : (New.ResField v)ˣ := Units.mk0 (New.residueOrZero α.1) hα_res_ne
  obtain ⟨u₀, hu₀⟩ := hN.1 α_u
  let S0 := { q : New.LocInt w ⧸ (AddMonoidHom.mulLeft (ϖ_w ^ 1)).range |
    Valued.v (q.out.1 * σ q.out.1 - ι α.1) ≤ WithZero.exp (-((0 + 1 : ℕ) : ℤ)) }
  have hres_unit (q : S0) : New.residueOrZero q.1.out.1 ≠ 0 := fun h0 ↦ by
    have hlt := (New.residueOrZero_eq_zero_iff_lt q.1.out.2).mp h0
    rw [p31_unit_of_mem hd h2 hσ hwσ hinert α hα 0 q.1.out q.2] at hlt
    exact lt_irrefl 1 hlt
  let f0 : S0 ≃ MonoidHom.ker N :=
    { toFun := fun q ↦
        let u : (New.ResField w)ˣ := Units.mk0 (New.residueOrZero q.1.out.1) (hres_unit q)
        ⟨u₀⁻¹ * u, by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hu₀]
          have hu_norm : N u = α_u := by
            apply Units.ext; apply (inertResIncl hd h2 hσ hwσ hinert).injective
            rw [inertResNorm_spec]
            change New.residueOrZero q.1.out.1 * inertResSigma (F := F) hwσ (New.residueOrZero q.1.out.1) =
              inertResIncl hd h2 hσ hwσ hinert (New.residueOrZero α.1)
            rw [inertResSigma_residueOrZero hwσ q.1.out, inertResIncl_residueOrZero hd h2 hσ hwσ hinert α]
            have hσq : Valued.v (σ q.1.out.1) ≤ 1 := by rw [v_locSigma F hwσ]; exact q.1.out.2
            have hια : Valued.v (ι α.1) ≤ 1 := by rw [v_locIncl_inert F hd h2 hσ hwσ hinert]; exact α.2
            have hmul_le : Valued.v (q.1.out.1 * σ q.1.out.1) ≤ 1 := by
              rw [map_mul]; exact mul_le_one' q.1.out.2 hσq
            rw [← residueOrZero_mul_of_le q.1.out.2 hσq]
            have hsub_lt : Valued.v (q.1.out.1 * σ q.1.out.1 - ι α.1) < 1 :=
              lt_of_le_of_lt q.2 (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
            have h0 := (New.residueOrZero_eq_zero_iff_lt (Valued.v.map_sub_le hmul_le hια)).mpr hsub_lt
            rw [residueOrZero_sub_of_le hmul_le hια] at h0
            exact sub_eq_zero.mp h0
          rw [hu_norm, inv_mul_cancel]⟩
      invFun := fun t ↦
        let u : (New.ResField w)ˣ := u₀ * t.1
        let x : New.LocInt w := (IsLocalRing.residue_surjective u.1).choose
        have hx_res : New.residueOrZero x.1 = u.1 := by
          rw [New.residueOrZero_coe]; exact (IsLocalRing.residue_surjective u.1).choose_spec
        have hx_norm : Valued.v (x.1 * σ x.1 - ι α.1) ≤ WithZero.exp (-((0 + 1 : ℕ) : ℤ)) := by
          rw [Nat.zero_add, Nat.cast_one, ← v_lt_one_iff_le_exp_neg_one]
          have hσx : Valued.v (σ x.1) ≤ 1 := by rw [v_locSigma F hwσ]; exact x.2
          have hια : Valued.v (ι α.1) ≤ 1 := by rw [v_locIncl_inert F hd h2 hσ hwσ hinert]; exact α.2
          have hmul_le : Valued.v (x.1 * σ x.1) ≤ 1 := by
            rw [map_mul]; exact mul_le_one' x.2 hσx
          refine (New.residueOrZero_eq_zero_iff_lt (Valued.v.map_sub_le hmul_le hια)).mp ?_
          rw [residueOrZero_sub_of_le hmul_le hια, residueOrZero_mul_of_le x.2 hσx,
            ← inertResSigma_residueOrZero hwσ x, hx_res]
          have hNu : N u = α_u := by
            dsimp only [u]; rw [map_mul, hu₀, MonoidHom.mem_ker.mp t.2, mul_one]
          have hspec := inertResNorm_spec hd h2 hσ hwσ hinert u
          rw [hNu] at hspec
          dsimp only [α_u] at hspec
          change inertResIncl hd h2 hσ hwσ hinert (New.residueOrZero α.1) = _ at hspec
          rw [← hspec, inertResIncl_residueOrZero hd h2 hσ hwσ hinert α, sub_self]
        ⟨QuotientAddGroup.mk x, (p31_wellDef hd h2 hσ hwσ hinert ϖ_w hϖw_def α 0 _ x (Quotient.out_eq _)).mpr hx_norm⟩
      left_inv := fun q ↦ Subtype.ext <| by
        let u : (New.ResField w)ˣ := Units.mk0 (New.residueOrZero q.1.out.1) (hres_unit q)
        let x : New.LocInt w := (IsLocalRing.residue_surjective (u₀ * (u₀⁻¹ * u)).1).choose
        have hx_res : New.residueOrZero x.1 = New.residueOrZero q.1.out.1 := by
          rw [New.residueOrZero_coe, (IsLocalRing.residue_surjective (u₀ * (u₀⁻¹ * u)).1).choose_spec]
          have hu_eq : u₀ * (u₀⁻¹ * u) = u := mul_inv_cancel_left u₀ u
          rw [hu_eq]
          rfl
        conv_rhs => rw [← Quotient.out_eq q.1]
        apply QuotientAddGroup.eq.mpr
        rw [locInt_mulLeft_pow_iff w ϖ_w hϖw_v 1]
        change Valued.v (-x + q.1.out).1 ≤ WithZero.exp (-1)
        rw [← v_lt_one_iff_le_exp_neg_one,
          show (-x + q.1.out).1 = q.1.out.1 - x.1 from by push_cast; ring]
        refine (New.residueOrZero_eq_zero_iff_lt (Valued.v.map_sub_le q.1.out.2 x.2)).mp ?_
        rw [residueOrZero_sub_of_le q.1.out.2 x.2, hx_res, sub_self]
      right_inv := fun t ↦ Subtype.ext <| Units.ext <| by
        let u : (New.ResField w)ˣ := u₀ * t.1
        let x : New.LocInt w := (IsLocalRing.residue_surjective u.1).choose
        let qx : New.LocInt w ⧸ (AddMonoidHom.mulLeft (ϖ_w ^ 1)).range := QuotientAddGroup.mk x
        have hsub : Valued.v (qx.out.1 - x.1) < 1 := by
          have hmem := QuotientAddGroup.eq.mp (Quotient.out_eq qx).symm
          rw [locInt_mulLeft_pow_iff w ϖ_w hϖw_v 1] at hmem
          change Valued.v (-x + qx.out).1 ≤ WithZero.exp (-1) at hmem
          rw [show (-x + qx.out).1 = qx.out.1 - x.1 from by push_cast; ring,
            ← v_lt_one_iff_le_exp_neg_one] at hmem
          exact hmem
        have h0 : New.residueOrZero qx.out.1 = New.residueOrZero x.1 := by
          have hlt := (New.residueOrZero_eq_zero_iff_lt (Valued.v.map_sub_le qx.out.2 x.2)).mpr hsub
          rw [residueOrZero_sub_of_le qx.out.2 x.2, sub_eq_zero] at hlt
          exact hlt
        dsimp only
        change u₀⁻¹.1 * New.residueOrZero qx.out.1 = t.1.1
        rw [h0, New.residueOrZero_coe, (IsLocalRing.residue_surjective u.1).choose_spec]
        dsimp only [u]
        rw [Units.val_mul, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] }
  change Nat.card S0 = _
  rw [Nat.card_congr f0, hN.2, pow_zero, mul_one]

lemma p31_norm_step {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (ϖ_w : New.LocInt w)
    (hϖw_def : ϖ_w.1 = New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
      (New.uniformizer (w.below F)).1)
    (k : ℕ) (α : New.LocInt (w.below F)) (hα : Valued.v α.1 = 1)
    (p : { q : New.LocInt w ⧸ (AddMonoidHom.mulLeft (ϖ_w ^ (k + 1))).range |
      Valued.v (q.out.1 * New.locMap (quadExtGalAut F d).toRingHom hwσ q.out.1 -
        New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl α.1) ≤
          WithZero.exp (-((k + 1 : ℕ) : ℤ)) }) :
    ∃ (c₀_bar : New.ResField (w.below F)) (z₀_bar : New.ResField w),
      inertResTrace hd h2 hσ hwσ hinert z₀_bar = -(c₀_bar / New.residueOrZero α.1) ∧
      ∀ δ : New.LocInt w,
        Valued.v (p.1.out.1 + ϖ_w.1 ^ (k + 1) * δ.1 * p.1.out.1) ≤ 1 ∧
        (Valued.v ((p.1.out.1 + ϖ_w.1 ^ (k + 1) * δ.1 * p.1.out.1) *
            New.locMap (quadExtGalAut F d).toRingHom hwσ (p.1.out.1 + ϖ_w.1 ^ (k + 1) * δ.1 * p.1.out.1) -
            New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl α.1) ≤
            WithZero.exp (-((k + 2 : ℕ) : ℤ)) ↔
          inertResTrace hd h2 hσ hwσ hinert (New.residueOrZero δ.1) = -(c₀_bar / New.residueOrZero α.1)) := by
  let v := w.below F
  let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
  let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ϖ_v := New.uniformizer v
  have hϖw_v : Valued.v ϖ_w.1 = WithZero.exp (-1) := by
    rw [hϖw_def, v_locIncl_inert F hd h2 hσ hwσ hinert, New.v_uniformizer]
  have hϖw_ne : ϖ_w.1 ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hϖw_v; exact WithZero.zero_ne_coe hϖw_v
  have hσ_ϖw : σ ϖ_w.1 = ϖ_w.1 := by
    rw [hϖw_def]; exact locSigma_comp_locIncl F hwσ ϖ_v.1
  let Tr := inertResTrace hd h2 hσ hwσ hinert
  have hTr := inertResTrace_surj_and_ker_card hd h2 hσ hwσ hinert
  have hα_res_ne : New.residueOrZero α.1 ≠ 0 := fun h0 ↦ by
    have := (New.residueOrZero_eq_zero_iff_lt α.2).mp h0
    rw [hα] at this; exact lt_irrefl 1 this
  have hgal := inert_resField_galois hd h2 hσ hwσ hinert
  let resIncl := inertResIncl hd h2 hσ hwσ hinert
  let resSigma := inertResSigma (F := F) hwσ
  have h_res_p : Valued.v (p.1.out.1 * σ p.1.out.1 - ι α.1) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) := p.2
  have h_c_int : Valued.v (ϖ_w.1 ^ (-((k + 1 : ℕ) : ℤ)) * (p.1.out.1 * σ p.1.out.1 - ι α.1)) ≤ 1 := by
    rw [map_mul, map_zpow₀, hϖw_v, ← WithZero.exp_zsmul, smul_eq_mul,
      show -((k + 1 : ℕ) : ℤ) * -1 = ((k + 1 : ℕ) : ℤ) by ring]
    calc WithZero.exp ((k + 1 : ℕ) : ℤ) * Valued.v (p.1.out.1 * σ p.1.out.1 - ι α.1)
        ≤ WithZero.exp ((k + 1 : ℕ) : ℤ) * WithZero.exp (-((k + 1 : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_left h_res_p zero_le
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  let c_int : New.LocInt w := ⟨_, h_c_int⟩
  have hc_fix : resSigma (New.residueOrZero c_int.1) = New.residueOrZero c_int.1 := by
    rw [inertResSigma_residueOrZero hwσ c_int]
    congr 1
    dsimp only [c_int, σ]
    rw [map_mul, map_zpow₀, hσ_ϖw, map_sub, map_mul,
      locSigma_involutive F hσ hwσ, locSigma_comp_locIncl F hwσ, mul_comm p.1.out.1]
  let c₀_bar : New.ResField v := ((hgal.2.1 _).mp hc_fix).choose
  have hc₀_bar : resIncl c₀_bar = New.residueOrZero c_int.1 := ((hgal.2.1 _).mp hc_fix).choose_spec
  let z₀_bar : New.ResField w := (hTr.1 (-(c₀_bar / New.residueOrZero α.1))).choose
  have hz₀_bar : Tr z₀_bar = -(c₀_bar / New.residueOrZero α.1) :=
    (hTr.1 (-(c₀_bar / New.residueOrZero α.1))).choose_spec
  refine ⟨c₀_bar, z₀_bar, hz₀_bar, fun δ ↦ ?_⟩
  let y_val : New.LocField w := p.1.out.1 + ϖ_w.1 ^ (k + 1) * δ.1 * p.1.out.1
  have hy_int : Valued.v y_val ≤ 1 := by
    refine Valued.v.map_add_le p.1.out.2 ?_
    rw [map_mul, map_mul, map_pow, hϖw_v, ← WithZero.exp_nsmul, nsmul_eq_mul]
    exact mul_le_one' (mul_le_one' (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega) δ.2) p.1.out.2
  refine ⟨hy_int, ?_⟩
  have hquad : Valued.v (ϖ_w.1 ^ (2 * (k + 1)) * (δ.1 * p.1.out.1 * σ (δ.1 * p.1.out.1))) ≤
      WithZero.exp (-((k + 2 : ℕ) : ℤ)) := by
    rw [map_mul, map_pow, hϖw_v, ← WithZero.exp_nsmul, nsmul_eq_mul]
    calc WithZero.exp (((2 * (k + 1) : ℕ) : ℤ) * -1) *
          Valued.v (δ.1 * p.1.out.1 * σ (δ.1 * p.1.out.1))
        ≤ WithZero.exp (-((k + 2 : ℕ) : ℤ)) * 1 := by
          refine mul_le_mul (WithZero.exp_le_exp.mpr (by omega)) ?_ zero_le zero_le
          rw [map_mul, v_locSigma F hwσ]
          have hdp : Valued.v (δ.1 * p.1.out.1) ≤ 1 := by
            rw [map_mul]; exact mul_le_one' δ.2 p.1.out.2
          exact mul_le_one' hdp hdp
      _ = WithZero.exp (-((k + 2 : ℕ) : ℤ)) := mul_one _
  have hexp : y_val * σ y_val - ι α.1 =
      ϖ_w.1 ^ (k + 1) * (c_int.1 + p.1.out.1 * σ p.1.out.1 * (δ.1 + σ δ.1)) +
        ϖ_w.1 ^ (2 * (k + 1)) * (δ.1 * p.1.out.1 * σ (δ.1 * p.1.out.1)) := by
    dsimp only [y_val, c_int]
    have hσy : σ (p.1.out.1 + ϖ_w.1 ^ (k + 1) * δ.1 * p.1.out.1) =
        σ p.1.out.1 + ϖ_w.1 ^ (k + 1) * σ δ.1 * σ p.1.out.1 := by
      rw [map_add, map_mul, map_mul, map_pow, hσ_ϖw]
    rw [hσy]
    have hpow1 : ϖ_w.1 ^ (k + 1) * ϖ_w.1 ^ (-((k + 1 : ℕ) : ℤ)) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hϖw_ne, add_neg_cancel, zpow_zero]
    have hpow2 : ϖ_w.1 ^ (k + 1) * ϖ_w.1 ^ (k + 1) = ϖ_w.1 ^ (2 * (k + 1)) := by
      rw [← pow_add]; congr 1; omega
    calc (p.1.out.1 + ϖ_w.1 ^ (k + 1) * δ.1 * p.1.out.1) *
          (σ p.1.out.1 + ϖ_w.1 ^ (k + 1) * σ δ.1 * σ p.1.out.1) - ι α.1
        = (ϖ_w.1 ^ (k + 1) * ϖ_w.1 ^ (-((k + 1 : ℕ) : ℤ))) * (p.1.out.1 * σ p.1.out.1 - ι α.1) +
            ϖ_w.1 ^ (k + 1) * (p.1.out.1 * σ p.1.out.1 * (δ.1 + σ δ.1)) +
            (ϖ_w.1 ^ (k + 1) * ϖ_w.1 ^ (k + 1)) * (δ.1 * p.1.out.1 * (σ δ.1 * σ p.1.out.1)) := by
            rw [hpow1, one_mul]; ring
      _ = _ := by rw [hpow2, map_mul]; ring
  let B : New.LocField w := c_int.1 + p.1.out.1 * σ p.1.out.1 * (δ.1 + σ δ.1)
  have hσp : Valued.v (σ p.1.out.1) ≤ 1 := by rw [v_locSigma F hwσ]; exact p.1.out.2
  have hσδ : Valued.v (σ δ.1) ≤ 1 := by rw [v_locSigma F hwσ]; exact δ.2
  have hpp_le : Valued.v (p.1.out.1 * σ p.1.out.1) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' p.1.out.2 hσp
  have hprod_B_le : Valued.v (p.1.out.1 * σ p.1.out.1 * (δ.1 + σ δ.1)) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' hpp_le (Valued.v.map_add_le δ.2 hσδ)
  have hB_int : Valued.v B ≤ 1 := Valued.v.map_add_le c_int.2 hprod_B_le
  have hiff_B : Valued.v (y_val * σ y_val - ι α.1) ≤ WithZero.exp (-((k + 2 : ℕ) : ℤ)) ↔
      Valued.v B ≤ WithZero.exp (-1) := by
    have hmul_iff : Valued.v (ϖ_w.1 ^ (k + 1) * B) ≤ WithZero.exp (-((k + 2 : ℕ) : ℤ)) ↔
        Valued.v B ≤ WithZero.exp (-1) := by
      rw [map_mul, map_pow, hϖw_v, ← WithZero.exp_nsmul, nsmul_eq_mul]
      rcases eq_or_ne (Valued.v B) 0 with h0 | hne0
      · rw [h0, mul_zero]; simp only [zero_le]
      · obtain ⟨eb, heb⟩ := WithZero.ne_zero_iff_exists.mp hne0
        rw [← heb, show (eb : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd eb) from rfl,
          ← WithZero.exp_add, WithZero.exp_le_exp, WithZero.exp_le_exp]
        omega
    rw [← hmul_iff]
    constructor <;> intro h
    · rw [show ϖ_w.1 ^ (k + 1) * B = (y_val * σ y_val - ι α.1) -
          ϖ_w.1 ^ (2 * (k + 1)) * (δ.1 * p.1.out.1 * σ (δ.1 * p.1.out.1)) by rw [hexp]; ring]
      exact Valued.v.map_sub_le h hquad
    · rw [hexp]
      exact Valued.v.map_add_le h hquad
  change Valued.v (y_val * σ y_val - ι α.1) ≤ WithZero.exp (-((k + 2 : ℕ) : ℤ)) ↔ _
  rw [hiff_B, ← v_lt_one_iff_le_exp_neg_one, ← New.residueOrZero_eq_zero_iff_lt hB_int]
  have hres_B : New.residueOrZero B =
      resIncl (c₀_bar + New.residueOrZero α.1 * Tr (New.residueOrZero δ.1)) := by
    dsimp only [B]
    have hpp_res : New.residueOrZero (p.1.out.1 * σ p.1.out.1) = resIncl (New.residueOrZero α.1) := by
      have hια : Valued.v (ι α.1) ≤ 1 := by rw [v_locIncl_inert F hd h2 hσ hwσ hinert]; exact α.2
      have hsub_lt : Valued.v (p.1.out.1 * σ p.1.out.1 - ι α.1) < 1 :=
        lt_of_le_of_lt p.2 (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
      have h0 := (New.residueOrZero_eq_zero_iff_lt (Valued.v.map_sub_le hpp_le hια)).mpr hsub_lt
      rw [residueOrZero_sub_of_le hpp_le hια, sub_eq_zero] at h0
      rw [h0, inertResIncl_residueOrZero hd h2 hσ hwσ hinert α]
    rw [residueOrZero_add_of_le c_int.2 hprod_B_le,
      residueOrZero_mul_of_le hpp_le (Valued.v.map_add_le δ.2 hσδ),
      residueOrZero_add_of_le δ.2 hσδ, ← hc₀_bar, hpp_res,
      ← inertResSigma_residueOrZero hwσ δ, ← inertResTrace_spec hd h2 hσ hwσ hinert,
      map_add, map_mul]
  rw [hres_B, ← resIncl.map_zero, resIncl.injective.eq_iff]
  constructor <;> intro h
  · apply mul_left_cancel₀ hα_res_ne
    rw [mul_neg, mul_div_cancel₀ _ hα_res_ne]
    exact eq_neg_of_add_eq_zero_right h
  · rw [h, mul_neg, mul_div_cancel₀ _ hα_res_ne, add_neg_cancel]

end CoreIdentityEllipticW

end Lib.HilbertGalois.QBCI
