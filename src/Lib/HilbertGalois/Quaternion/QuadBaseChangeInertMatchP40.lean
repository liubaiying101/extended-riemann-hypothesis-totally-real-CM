module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP11
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP22
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP30
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP39
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP19
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP24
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

lemma ell_e2_res_diff_surj_ker {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (c : New.ResField w)
    (hc : inertResTrace hd h2 hσ hwσ hinert c = 0) :
    { δ : New.ResField w | c + (inertResSigma (F := F) hwσ δ - δ) = 0 }.Finite ∧
    Nat.card { δ : New.ResField w | c + (inertResSigma (F := F) hwσ δ - δ) = 0 } = (w.below F).q := by
  let v := w.below F
  let resIncl := inertResIncl hd h2 hσ hwσ hinert
  let resSigma := inertResSigma (F := F) hwσ
  let Tr := inertResTrace hd h2 hσ hwσ hinert
  have hgal := inert_resField_galois hd h2 hσ hwσ hinert
  have hTr := inertResTrace_surj_and_ker_card hd h2 hσ hwσ hinert
  let _ := Fintype.ofFinite (New.ResField v)
  let _ := Fintype.ofFinite (New.ResField w)
  let φ : New.ResField w →+ New.ResField w :=
    { toFun := fun δ ↦ resSigma δ - δ
      map_zero' := by simp
      map_add' := fun x y ↦ by rw [map_add]; ring }
  have hk_iff (δ : New.ResField w) : δ ∈ AddMonoidHom.ker φ ↔ δ ∈ Set.range resIncl := by
    simp only [AddMonoidHom.mem_ker, Set.mem_range]
    change resSigma δ - δ = 0 ↔ _
    rw [sub_eq_zero]
    exact hgal.2.1 δ
  have hker_card : Nat.card (AddMonoidHom.ker φ) = v.q := by
    have he : New.ResField v ≃ AddMonoidHom.ker φ :=
      { toFun := fun a ↦ ⟨resIncl a, (hk_iff _).mpr ⟨a, rfl⟩⟩
        invFun := fun δ ↦ ((hk_iff δ.1).mp δ.2).choose
        left_inv := fun a ↦ resIncl.injective ((hk_iff (resIncl a)).mp ((hk_iff _).mpr ⟨a, rfl⟩)).choose_spec
        right_inv := fun δ ↦ Subtype.ext ((hk_iff δ.1).mp δ.2).choose_spec }
    rw [← Nat.card_congr he, New.card_ResField]
  have hrng_sub : (φ.range : Set (New.ResField w)) ⊆ (AddMonoidHom.ker Tr : Set (New.ResField w)) := by
    rintro _ ⟨δ, rfl⟩
    change Tr (resSigma δ - δ) = 0
    apply resIncl.injective
    rw [inertResTrace_spec, map_sub, inertResSigma_sq hσ hwσ, map_zero]
    ring
  have hrng_card : Nat.card φ.range = v.q := by
    have heqv := QuotientAddGroup.quotientKerEquivRange φ
    have hidx : (AddMonoidHom.ker φ).index = Nat.card φ.range := Nat.card_congr heqv.toEquiv
    have hprod : Nat.card (AddMonoidHom.ker φ) * Nat.card φ.range = v.q ^ 2 := by
      calc Nat.card (AddMonoidHom.ker φ) * Nat.card φ.range
          = Nat.card (AddMonoidHom.ker φ) * (AddMonoidHom.ker φ).index := by rw [hidx]
        _ = Nat.card (New.ResField w) := (AddMonoidHom.ker φ).card_mul_index
        _ = v.q ^ 2 := by rw [New.card_ResField, hinert]
    rw [hker_card, sq] at hprod
    have hq_pos : 0 < v.q := by
      rw [← New.card_ResField v, Nat.card_eq_fintype_card]; exact Fintype.card_pos
    exact Nat.eq_of_mul_eq_mul_left hq_pos hprod
  have hrng_eq : (φ.range : Set (New.ResField w)) = (AddMonoidHom.ker Tr : Set (New.ResField w)) := by
    let _ := Fintype.ofFinite φ.range
    let _ := Fintype.ofFinite (AddMonoidHom.ker Tr)
    have hle : Fintype.card (AddMonoidHom.ker Tr) ≤ Fintype.card φ.range := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hrng_card, hTr.2.1]
    exact Set.eq_of_subset_of_card_le hrng_sub hle
  have hc_neg : -c ∈ (AddMonoidHom.ker Tr : Set (New.ResField w)) := by
    change Tr (-c) = 0; rw [map_neg, hc, neg_zero]
  rw [← hrng_eq] at hc_neg
  obtain ⟨δ₀, hδ₀⟩ := hc_neg
  let S := { δ : New.ResField w | c + (resSigma δ - δ) = 0 }
  have e : New.ResField v ≃ S :=
    { toFun := fun a ↦ ⟨δ₀ + resIncl a, by
        change c + φ (δ₀ + resIncl a) = 0
        have ha : φ (resIncl a) = 0 := by
          change resSigma (resIncl a) - resIncl a = 0
          rw [inertResSigma_comp_incl, sub_self]
        rw [map_add, hδ₀, ha, add_zero, add_neg_cancel]⟩
      invFun := fun δ ↦ ((hgal.2.1 (δ.1 - δ₀)).mp (by
        have h0 : φ (δ.1 - δ₀) = 0 := by
          have hmem : c + φ δ.1 = 0 := δ.2
          rw [map_sub, hδ₀]
          linear_combination hmem
        exact sub_eq_zero.mp h0)).choose
      left_inv := fun a ↦ resIncl.injective <| by
        have hspec := ((hgal.2.1 ((δ₀ + resIncl a) - δ₀)).mp (by
          change resSigma (δ₀ + resIncl a - δ₀) = δ₀ + resIncl a - δ₀
          rw [add_sub_cancel_left, inertResSigma_comp_incl])).choose_spec
        simpa [add_sub_cancel_left] using hspec
      right_inv := fun δ ↦ Subtype.ext <| by
        have hspec := ((hgal.2.1 (δ.1 - δ₀)).mp (by
          have h0 : φ (δ.1 - δ₀) = 0 := by
            have hmem : c + φ δ.1 = 0 := δ.2
            rw [map_sub, hδ₀]
            linear_combination hmem
          exact sub_eq_zero.mp h0)).choose_spec
        change δ₀ + inertResIncl hd h2 hσ hwσ hinert _ = δ.1
        rw [hspec]; ring }
  refine ⟨Finite.of_equiv _ e, ?_⟩
  rw [← Nat.card_congr e, New.card_ResField]

lemma ell_e2_uw_quot_props {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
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
      Valued.v (ellNm x) = max (Valued.v x.re ^ 2) (WithZero.exp (-1) * Valued.v x.im ^ 2)) :
    let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
    let K_w := New.localIntGL (Fin 2) w
    let Z_w := ellCentSubgroup hirred_w
    let U_w := Z_w ⊓ K_w
    let ϖ_w : (New.LocField w)ˣ := Units.map ι.toMonoidHom (New.uniformizer (w.below F))
    let h_d (r : ℕ) : GL (Fin 2) (New.LocField w) := diagGL2 1 (ϖ_w ^ r)
    let U_d (r : ℕ) : Subgroup U_w :=
      (Z_w ⊓ K_w.map (MulAut.conj (h_d r)).toMonoidHom).subgroupOf U_w
    (∀ r : ℕ, Nat.card (U_w ⧸ U_d r) = w.q ^ r) ∧
    (∀ u : U_w, Valued.v (u.1.1 0 0) = 1) ∧
    (∀ r : ℕ, ∀ u : U_w, u ∈ U_d r ↔ Valued.v (u.1.1 1 0) ≤ WithZero.exp (-(r : ℤ))) ∧
    (∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → U_d r₂ ≤ U_d r₁) ∧
    (∀ r : ℕ, ∀ u₁ u₂ : U_w,
      (QuotientGroup.mk u₁ : U_w ⧸ U_d r) = QuotientGroup.mk u₂ ↔
        Valued.v (u₁.1.1 0 0 * u₂.1.1 1 0 - u₁.1.1 1 0 * u₂.1.1 0 0) ≤ WithZero.exp (-(r : ℤ))) := by
  intro ι K_w Z_w U_w ϖ_w h_d U_d
  have hιq₀ : Valued.v (ι q₀) = WithZero.exp (-1) := by
    rwa [v_locIncl_inert F hd h2 hσ hwσ hinert]
  have hιp₀ : Valued.v (ι p₀) ≤ WithZero.exp (-1) := by
    rwa [v_locIncl_inert F hd h2 hσ hwσ hinert]
  have hϖw_v : Valued.v ϖ_w.1 = WithZero.exp (-1) := by
    change Valued.v (ι (New.uniformizer (w.below F)).1) = _
    rw [v_locIncl_inert F hd h2 hσ hwσ hinert, New.v_uniformizer]
  have hmc := ell_Z_closed_and_maxCompact w (Or.inr rfl) hιq₀ hιp₀ hirred_w hnorm_w
  have hmem_Kw := hmc.2.2.2.2
  have hre1 : ∀ u : U_w, Valued.v (u.1.1 0 0) = 1 := by
    intro u
    obtain ⟨x, hx, hg⟩ := u.2.1
    have hu_mat : u.1.1 = ellToMat (ι p₀) (ι q₀) x := congrArg Units.val hg
    have hK := (mem_intGL_iff_det_fin2 w _).mp u.2.2
    have h00 : u.1.1 0 0 = x.re := by rw [hu_mat]; rfl
    have hre : Valued.v x.re ≤ 1 := by simpa [← h00] using hK.1 0 0
    have hnm : Valued.v (ellNm x) = 1 := (hmem_Kw x hx).mp (hg ▸ u.2.2)
    rw [hnorm_w] at hnm
    have h_odd_ne : WithZero.exp (-1) * Valued.v x.im ^ 2 ≠ 1 := by
      rcases eq_or_ne (Valued.v x.im) 0 with h0 | hne0
      · rw [h0, zero_pow two_ne_zero, mul_zero]; exact zero_ne_one
      · obtain ⟨ea, hea⟩ := WithZero.ne_zero_iff_exists.mp hne0
        rw [← hea, show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
          ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add, ← WithZero.exp_zero]
        exact mt WithZero.exp_inj.mp (by omega)
    have hsq1 : Valued.v x.re ^ 2 = 1 := by
      rcases max_choice (Valued.v x.re ^ 2) (WithZero.exp (-1) * Valued.v x.im ^ 2) with h | h
      · rw [← h]; exact hnm
      · exact absurd (h.symm.trans hnm) h_odd_ne
    rw [h00]
    exact le_antisymm hre (by_contra fun hlt ↦ by
      rw [not_le] at hlt; exact absurd hsq1 (ne_of_lt ((sq_lt_sq_withZero hlt).trans_eq (one_pow 2))))
  have hmem_Ud : ∀ r : ℕ, ∀ u : U_w, u ∈ U_d r ↔ Valued.v (u.1.1 1 0) ≤ WithZero.exp (-(r : ℤ)) := by
    intro r u
    obtain ⟨x, hx, hg⟩ := u.2.1
    have hu_mat : u.1.1 = ellToMat (ι p₀) (ι q₀) x := congrArg Units.val hg
    have hK := (mem_intGL_iff_det_fin2 w _).mp u.2.2
    have hre_le : Valued.v x.re ≤ 1 := by simpa [hu_mat, ellToMat] using hK.1 0 0
    have him_le : Valued.v x.im ≤ 1 := by simpa [hu_mat, ellToMat] using hK.1 1 0
    have hnm1 : Valued.v (ellNm x) = 1 := (hmem_Kw x hx).mp (hg ▸ u.2.2)
    have h10_eq : u.1.1 1 0 = x.im := by rw [hu_mat]; rfl
    rw [h10_eq]
    change u.1 ∈ Z_w ⊓ K_w.map (MulAut.conj (h_d r)).toMonoidHom ↔ _
    constructor
    · rintro ⟨_, hk⟩
      obtain ⟨k, hkK, hconj⟩ := Subgroup.mem_map.mp hk
      have hk_eq : k = (h_d r)⁻¹ * u.1 * h_d r := by
        have hconj' : h_d r * k * (h_d r)⁻¹ = u.1 := hconj
        calc k = (h_d r)⁻¹ * (h_d r * k * (h_d r)⁻¹) * h_d r := by group
          _ = (h_d r)⁻¹ * u.1 * h_d r := by rw [hconj']
      have hinv_d : ((h_d r)⁻¹).1 = Matrix.diagonal ![1, ϖ_w.1 ^ (-((r : ℤ)))] := by
        have hu : (ϖ_w ^ r)⁻¹ = ϖ_w ^ (-((r : ℤ))) := by rw [← zpow_natCast, ← zpow_neg]
        change ((diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ r))⁻¹).1 = _
        rw [diagGL2_inv, inv_one, hu]
        refine Matrix.ext fun a b ↦ ?_; fin_cases a <;> fin_cases b <;> simp [diagGL2_val]
      have hd_val : (h_d r).1 = Matrix.diagonal ![1, (ϖ_w.1 : New.LocField w) ^ r] := by
        refine Matrix.ext fun a b ↦ ?_; fin_cases a <;> fin_cases b <;> simp [h_d, diagGL2_val]
      have h10 : k.1 1 0 = ϖ_w.1 ^ (-((r : ℤ))) * x.im := by
        rw [hk_eq, Units.val_mul, Units.val_mul, hinv_d, hd_val, hu_mat]
        simp [ellToMat, Matrix.mul_apply, Fin.sum_univ_two]
      have hk10 := ((mem_intGL_iff_det_fin2 w k).mp hkK).1 1 0
      rw [h10, map_mul, map_zpow₀, hϖw_v, ← WithZero.exp_zsmul, smul_eq_mul,
        show -((r : ℤ)) * -1 = (r : ℤ) by ring] at hk10
      calc Valued.v x.im = WithZero.exp (-(r : ℤ)) * (WithZero.exp (r : ℤ) * Valued.v x.im) := by
            rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
        _ ≤ WithZero.exp (-(r : ℤ)) * 1 := mul_le_mul_of_nonneg_left hk10 zero_le
        _ = WithZero.exp (-(r : ℤ)) := mul_one _
    · intro him_d
      refine ⟨u.2.1, Subgroup.mem_map.mpr ⟨(h_d r)⁻¹ * u.1 * h_d r, ?_, by
        change h_d r * ((h_d r)⁻¹ * u.1 * h_d r) * (h_d r)⁻¹ = u.1; group⟩⟩
      change _ ∈ New.localIntGL (Fin 2) w
      rw [mem_intGL_iff_det_fin2]
      have hinv_d : ((h_d r)⁻¹).1 = Matrix.diagonal ![1, ϖ_w.1 ^ (-((r : ℤ)))] := by
        have hu : (ϖ_w ^ r)⁻¹ = ϖ_w ^ (-((r : ℤ))) := by rw [← zpow_natCast, ← zpow_neg]
        change ((diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ r))⁻¹).1 = _
        rw [diagGL2_inv, inv_one, hu]
        refine Matrix.ext fun a b ↦ ?_; fin_cases a <;> fin_cases b <;> simp [diagGL2_val]
      have hd_val : (h_d r).1 = Matrix.diagonal ![1, (ϖ_w.1 : New.LocField w) ^ r] := by
        refine Matrix.ext fun a b ↦ ?_; fin_cases a <;> fin_cases b <;> simp [h_d, diagGL2_val]
      have hmat : ((h_d r)⁻¹ * u.1 * h_d r).1 =
          !![x.re, -ι q₀ * x.im * (ϖ_w.1 : New.LocField w) ^ r;
            ϖ_w.1 ^ (-((r : ℤ))) * x.im, x.re + ι p₀ * x.im] := by
        rw [Units.val_mul, Units.val_mul, hinv_d, hd_val, hu_mat]
        refine Matrix.ext fun a b ↦ ?_
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · simp [ellToMat, Matrix.mul_apply, Fin.sum_univ_two]
        · obtain rfl := Fin.eq_zero b'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
          simp [ellToMat, Matrix.mul_apply, Fin.sum_univ_two]
        · obtain rfl := Fin.eq_zero a'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
          simp [ellToMat, Matrix.mul_apply, Fin.sum_univ_two]
        · obtain rfl := Fin.eq_zero a'; obtain rfl := Fin.eq_zero b'
          rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
          simp [ellToMat, Matrix.mul_apply, Fin.sum_univ_two]
          rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero r ϖ_w.ne_zero), one_mul]
      refine ⟨fun i j ↦ ?_, ?_⟩
      · rw [hmat]
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · simpa using hre_le
        · obtain rfl := Fin.eq_zero j'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul,
            Valuation.map_neg Valued.v, hιq₀, map_pow, hϖw_v, ← WithZero.exp_nsmul, nsmul_eq_mul]
          exact mul_le_one' (mul_le_one' (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega) him_le)
            (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
        · obtain rfl := Fin.eq_zero i'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
          simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul,
            map_zpow₀, hϖw_v, ← WithZero.exp_zsmul, smul_eq_mul,
            show -((r : ℤ)) * -1 = (r : ℤ) by ring]
          calc WithZero.exp (r : ℤ) * Valued.v x.im
              ≤ WithZero.exp (r : ℤ) * WithZero.exp (-(r : ℤ)) :=
                mul_le_mul_of_nonneg_left him_d zero_le
            _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
        · obtain rfl := Fin.eq_zero i'; obtain rfl := Fin.eq_zero j'
          rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
          simp only [Matrix.of_apply, Matrix.cons_val_one]
          exact Valued.v.map_add_le hre_le (by
            rw [map_mul]
            exact mul_le_one' (hιp₀.trans (WithZero.exp_le_exp.mpr (by omega))) him_le)
      · rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul,
          det_val_inv_GL, map_inv₀, mul_right_comm,
          inv_mul_cancel₀ (Valued.v.ne_zero_iff.mpr (by rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact (h_d r).det.ne_zero)),
          one_mul, hu_mat, ellToMat_det x, hnm1]
  have hanti : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → U_d r₂ ≤ U_d r₁ := fun r₁ r₂ hr u hu ↦
    (hmem_Ud r₁ u).mpr (((hmem_Ud r₂ u).mp hu).trans (WithZero.exp_le_exp.mpr (by omega)))
  have hcard_Ud : ∀ r : ℕ, Nat.card (U_w ⧸ U_d r) = w.q ^ r := by
    intro r
    let u₀_val : New.LocField w := (New.uniformizer w : New.LocField w)⁻¹ * ϖ_w.1
    have hu₀_v : Valued.v u₀_val = 1 := by
      dsimp only [u₀_val]
      rw [map_mul, map_inv₀, New.v_uniformizer, hϖw_v, ← WithZero.exp_neg, neg_neg,
        ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
    let u₀ : (New.LocField w)ˣ := Units.mk0 u₀_val (fun h0 ↦ by simp [h0] at hu₀_v)
    let k_u : GL (Fin 2) (New.LocField w) := diagGL2 1 (u₀ ^ r)
    have hku : k_u ∈ K_w := by
      rw [mem_intGL_iff_det_fin2]
      refine ⟨fun i j ↦ ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [k_u, diagGL2_val, u₀, hu₀_v]
      · simp [k_u, diagGL2_val, Matrix.det_diagonal, u₀, hu₀_v]
    have hhd_eq : h_d r = diagGL2 1 (New.uniformizer w ^ r) * k_u := by
      dsimp only [h_d, k_u]
      rw [diagGL2_mul, one_mul, ← mul_pow]
      congr 2
      apply Units.ext
      change ϖ_w.1 = (New.uniformizer w : New.LocField w) * u₀_val
      dsimp only [u₀_val]
      rw [← mul_assoc, mul_inv_cancel₀ (New.uniformizer w).ne_zero, one_mul]
    have hmap_eq : K_w.map (MulAut.conj (h_d r)).toMonoidHom =
        K_w.map (MulAut.conj (diagGL2 1 (New.uniformizer w ^ r))).toMonoidHom := by
      ext g
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨k, hk, rfl⟩
        refine ⟨k_u * k * k_u⁻¹, K_w.mul_mem (K_w.mul_mem hku hk) (K_w.inv_mem hku), ?_⟩
        rw [hhd_eq]; group
      · rintro ⟨k, hk, rfl⟩
        refine ⟨k_u⁻¹ * k * k_u, K_w.mul_mem (K_w.mul_mem (K_w.inv_mem hku) hk) hku, ?_⟩
        rw [hhd_eq]; group
    have hUd_le : Z_w ⊓ K_w.map (MulAut.conj (h_d r)).toMonoidHom ≤ U_w := by
      rw [hmap_eq]
      intro g ⟨hgZ, hgK⟩
      refine ⟨hgZ, ?_⟩
      obtain ⟨x, hx, rfl⟩ := hgZ
      obtain ⟨k, hk, hconj⟩ := Subgroup.mem_map.mp hgK
      have hdet : Valued.v (ellNm x) = 1 := by
        have h1 : (ellToMatGL hirred_w x hx).1.det = k.1.det := by
          have h2 := congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.1.det) hconj
          simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h2
          rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, det_val_inv_GL,
            mul_right_comm, mul_inv_cancel₀ (by
              rw [← Matrix.GeneralLinearGroup.val_det_apply]
              exact (diagGL2 (1 : (New.LocField w)ˣ) (New.uniformizer w ^ r)).det.ne_zero),
            one_mul] at h2
          exact h2.symm
        rw [← ellToMat_det x, show (ellToMat (ι p₀) (ι q₀) x).det = (ellToMatGL hirred_w x hx).1.det from rfl, h1]
        exact ((mem_intGL_iff_det_fin2 w k).mp hk).2
      exact (hmem_Kw x hx).mpr hdet
    have hstab := ell_card_stab w (Or.inr rfl) hιq₀ hιp₀ hirred_w hnorm_w r
    have hcard_c : (Nat.card (U_w ⧸ U_d r) : ℂ) = (w.q ^ r : ℂ) := by
      change commensIndex U_w (Z_w ⊓ K_w.map (MulAut.conj (diagGL2 (1 : (New.LocField w)ˣ) (New.uniformizer w ^ r))).toMonoidHom) = _ at hstab
      rw [commensIndex_eq_natCard_of_le (by rw [← hmap_eq]; exact hUd_le), ← hmap_eq] at hstab
      rcases eq_or_ne r 0 with rfl | hr0
      · rw [pow_zero] at hstab ⊢; exact hstab
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr0] at hstab; exact hstab
    exact_mod_cast hcard_c
  refine ⟨hcard_Ud, hre1, hmem_Ud, hanti, fun r u₁ u₂ ↦ ?_⟩
  obtain ⟨x₁, hx₁, hg₁⟩ := u₁.2.1
  obtain ⟨x₂, hx₂, hg₂⟩ := u₂.2.1
  obtain ⟨y₁, hy₁_eq, _⟩ := ellInv_exists hirred_w hx₁
  have hy₁_ne : y₁ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hy₁_eq; exact one_ne_zero (congrArg EllAlg.re hy₁_eq.symm)
  have hy₁_mat : (ellToMatGL hirred_w x₁ hx₁)⁻¹ = ellToMatGL hirred_w y₁ hy₁_ne := by
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [← ellToMatGL_mul hirred_w hy₁_ne hx₁]; apply Units.ext
    change ellToMat (ι p₀) (ι q₀) (y₁ * x₁) = 1; rw [hy₁_eq]; exact ellToMat_one _ _
  have hprod_ne : y₁ * x₂ ≠ 0 := fun h0 ↦ by
    have hnm := congrArg ellNm h0
    rw [ellNm_mul, show ellNm (0 : EllAlg (ι p₀) (ι q₀)) = 0 from by simp [ellNm]] at hnm
    rcases mul_eq_zero.mp hnm with h1 | h2
    · exact ellNm_ne_zero hirred_w hy₁_ne h1
    · exact ellNm_ne_zero hirred_w hx₂ h2
  have hprod_eq : u₁.1⁻¹ * u₂.1 = ellToMatGL hirred_w (y₁ * x₂) hprod_ne := by
    rw [hg₁, hg₂, hy₁_mat, ← ellToMatGL_mul hirred_w hy₁_ne hx₂]
  have hy₁_val : y₁ = ellCoe (ι p₀) (ι q₀) (ellNm x₁)⁻¹ * ellConj x₁ := by
    have hmul := congrArg (fun z ↦ z * (ellCoe (ι p₀) (ι q₀) (ellNm x₁)⁻¹ * ellConj x₁)) hy₁_eq
    have hr : x₁ * (ellCoe (ι p₀) (ι q₀) (ellNm x₁)⁻¹ * ellConj x₁) = 1 := by
      refine EllAlg.ext ?_ ?_
      · simp only [ell_mul_re, ell_mul_im, ellCoe_re, ellCoe_im, ellConj, ell_one_re, mul_zero,
          sub_zero, zero_mul, add_zero]
        have hne := ellNm_ne_zero hirred_w hx₁
        calc x₁.re * ((ellNm x₁)⁻¹ * (x₁.re + ι p₀ * x₁.im)) - ι q₀ * x₁.im * ((ellNm x₁)⁻¹ * (-x₁.im))
            = (ellNm x₁)⁻¹ * ellNm x₁ := by simp only [ellNm]; ring
          _ = 1 := inv_mul_cancel₀ hne
      · simp only [ell_mul_re, ell_mul_im, ellCoe_re, ellCoe_im, ellConj, ell_one_im, mul_zero,
          zero_mul, sub_zero, add_zero]
        ring
    rw [mul_assoc, hr, mul_one, one_mul] at hmul
    exact hmul
  have him_eq : (y₁ * x₂).im = (ellNm x₁)⁻¹ * (x₁.re * x₂.im - x₁.im * x₂.re) := by
    rw [hy₁_val]
    simp only [ell_mul_re, ell_mul_im, ellCoe_re, ellCoe_im, ellConj, mul_zero, sub_zero,
      zero_mul, add_zero]
    ring
  have hnm₁ : Valued.v (ellNm x₁) = 1 := (hmem_Kw x₁ hx₁).mp (hg₁ ▸ u₁.2.2)
  have hu₁_mat : u₁.1.1 = ellToMat (ι p₀) (ι q₀) x₁ := congrArg Units.val hg₁
  have hu₂_mat : u₂.1.1 = ellToMat (ι p₀) (ι q₀) x₂ := congrArg Units.val hg₂
  have h00_1 : u₁.1.1 0 0 = x₁.re := by rw [hu₁_mat]; rfl
  have h10_1 : u₁.1.1 1 0 = x₁.im := by rw [hu₁_mat]; rfl
  have h00_2 : u₂.1.1 0 0 = x₂.re := by rw [hu₂_mat]; rfl
  have h10_2 : u₂.1.1 1 0 = x₂.im := by rw [hu₂_mat]; rfl
  rw [QuotientGroup.eq, hmem_Ud r (u₁⁻¹ * u₂)]
  change Valued.v ((u₁.1⁻¹ * u₂.1).1 1 0) ≤ WithZero.exp (-(r : ℤ)) ↔ _
  rw [hprod_eq, show (ellToMatGL hirred_w (y₁ * x₂) hprod_ne).1 1 0 = (y₁ * x₂).im from rfl,
    him_eq, map_mul, map_inv₀, hnm₁, inv_one, one_mul, h00_1, h10_1, h00_2, h10_2]

end CoreIdentityEllipticW

end Lib.HilbertGalois.QBCI
