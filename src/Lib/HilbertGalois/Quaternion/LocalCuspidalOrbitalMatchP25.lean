module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP20
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP25Aux2
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP12
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP13
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP23
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP25Aux1
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section SplitVanish

omit [NumberField.IsTotallyReal F] in
lemma localGL2SplitOrbitalFn_parab_eq_zero (v₀ : New.FinPlace F) {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    (θ : K₂ˣ →* ℂˣ) (c : (New.LocField v₀)ˣ) :
    localGL2SplitOrbitalFn v₀ (localGL2Depth0TestFn v₀ K₂ θ)
      (upperMat (New.LocField v₀) c c 1) = 0 := by
  let K := New.LocField v₀
  let R := New.LocInt v₀
  let k := New.ResField v₀
  let G := GL (Fin 2) K
  let f := localGL2Depth0TestFn v₀ K₂ θ
  let γ₀ := upperMat K c c 1
  let Kt := K_tree v₀
  let Z : Subgroup G := Subgroup.centralizer {γ₀}
  let ϖ : K := New.uniformizer v₀
  have hϖ_val : Valued.v ϖ = WithZero.exp (-1) := New.v_uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hϖ_val; exact absurd hϖ_val WithZero.exp_ne_zero.symm
  have hZ_iff (h : G) : h ∈ Z ↔ ∃ a : Kˣ, ∃ b : K, h = upperMat K a a b :=
    parab_centralizer_iff v₀ c h
  let p_rep (m : ℤ) : G := aMat v₀ m 0
  have hp_inv_conj (m : ℤ) (a : Kˣ) (b : K) :
      (p_rep m)⁻¹ * upperMat K a a b * p_rep m = upperMat K a a (ϖ ^ (-m) * b) :=
    parab_p_rep_inv_conj v₀ m a b
  have hp_surj (g : G) : ∃ m : ℤ, DoubleCoset.mk Z Kt g = DoubleCoset.mk Z Kt (p_rep m) := by
    obtain ⟨a, d, x, k₀, hk₀, rfl⟩ := iwasawa_decomp v₀ g
    let ad := a * d⁻¹
    have hsplit : upperMat K a d x = upperMat K d d x * upperMat K ad 1 0 := by
      rw [upperMat_mul]
      simp only [mul_one, mul_zero, zero_add]
      congr 1
      · apply Units.ext; change a.1 = d.1 * (a.1 * d.inv)
        rw [mul_left_comm, d.val_inv, mul_one]
      · exact (mul_one _).symm
    rw [hsplit, mul_assoc]
    have hdc_step : DoubleCoset.mk Z Kt (upperMat K d d x * (upperMat K ad 1 0 * k₀)) =
        DoubleCoset.mk Z Kt (upperMat K ad 1 0) := by
      refine DoubleCoset.eq.mpr ⟨(upperMat K d d x)⁻¹, Z.inv_mem ((hZ_iff _).mpr ⟨d, x, rfl⟩), k₀⁻¹,
        Kt.inv_mem ((le_sup_right : New.localIntGL (Fin 2) v₀ ≤ Kt) hk₀), ?_⟩
      group
    rw [hdc_step]
    obtain ⟨t, ht⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr ad.ne_zero)
    let m : ℤ := -Multiplicative.toAdd t
    let u : K := ad.1 * ϖ ^ (-m)
    have hu_val : Valued.v u = 1 := by
      rw [map_mul, map_zpow₀, hϖ_val, ← ht,
        show (t : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd t) from rfl,
        withZero_exp_zpow, show -m * -1 = m from by ring, ← WithZero.exp_add]
      rw [show Multiplicative.toAdd t + m = 0 by dsimp [m]; omega, WithZero.exp_zero]
    have hu_ne : u ≠ 0 := fun h0 => by rw [h0, map_zero] at hu_val; exact zero_ne_one hu_val
    let uu := Units.mk0 u hu_ne
    refine ⟨m, DoubleCoset.eq.mpr ⟨1, Z.one_mem, upperMat K uu⁻¹ 1 0,
      (le_sup_right : New.localIntGL (Fin 2) v₀ ≤ Kt) ?_, ?_⟩⟩
    · rw [New.mem_intGL]
      have hu_val' : Valued.v uu.1 = 1 := hu_val
      have hu_inv : Valued.v (uu⁻¹).1 = 1 := by
        rw [Units.val_inv_eq_inv_val, map_inv₀, hu_val', inv_one]
      constructor <;> intro i j <;> fin_cases i <;> fin_cases j
      · exact New.mem_LocInt.mpr hu_inv.le
      · simp [upperMat]
      · simp [upperMat]
      · simp [upperMat]
      · simpa [upperMat] using New.mem_LocInt.mpr hu_val'.le
      · simp [upperMat]
      · simp [upperMat]
      · simp [upperMat]
    · rw [one_mul]; dsimp only [p_rep, aMat]; rw [upperMat_mul]
      simp only [mul_one, mul_zero, zero_mul, add_zero]
      congr 1
      apply Units.ext
      rw [Units.val_mul, Units.val_inv_eq_inv_val]
      symm
      change ad.1 * (ad.1 * ϖ ^ (-m))⁻¹ = ϖ ^ m
      field_simp [ad.ne_zero, zpow_ne_zero (-m) hϖ_ne]
      rw [← zpow_add₀ hϖ_ne, neg_add_cancel, zpow_zero]
  let inv_fn (g : G) : WithZero (Multiplicative ℤ) :=
    Valued.v (g.det : K) / (max (Valued.v (g.1 1 0)) (Valued.v (g.1 1 1))) ^ 2
  have hinv_dc (g₁ g₂ : G) (h : DoubleCoset.mk Z Kt g₁ = DoubleCoset.mk Z Kt g₂) :
      inv_fn g₁ = inv_fn g₂ :=
    parab_doubleCoset_inv_eq v₀ c g₁ g₂ h
  have hinv_p (m : ℤ) : inv_fn (p_rep m) = WithZero.exp (-m) := by
    dsimp only [inv_fn, p_rep, aMat]
    have hdet : ((upperMat K (Units.mk0 (ϖ ^ m) (zpow_ne_zero m hϖ_ne)) 1 0).det : K) = ϖ ^ m := by
      change (upperMat K _ 1 0).1.det = _; rw [Matrix.det_fin_two]; simp [upperMat]
    rw [hdet, map_zpow₀, hϖ_val, withZero_exp_zpow, show m * -1 = -m from by ring]
    simp [upperMat]
  have hp_inj : Function.Injective (fun m : ℤ => DoubleCoset.mk Z Kt (p_rep m)) := by
    intro m₁ m₂ h
    have heq := hinv_dc _ _ h
    rw [hinv_p, hinv_p, WithZero.exp_inj] at heq
    omega
  let e : ℤ ≃ DoubleCoset.Quotient (Z : Set G) (Kt : Set G) :=
    Equiv.ofBijective (fun m => DoubleCoset.mk Z Kt (p_rep m)) ⟨hp_inj, fun q => by
      induction q using Quotient.inductionOn' with | h g =>
      obtain ⟨m, hm⟩ := hp_surj g
      exact ⟨m, hm.symm⟩⟩
  have hH_m (m : ℤ) (hm : m ≤ 0) :
      let H₀ := Z ⊓ Kt
      let H_m := Z ⊓ Kt.map (MulAut.conj (p_rep m)).toMonoidHom
      H₀ ≤ H_m ∧ Nat.card (H_m ⧸ (H₀ ⊓ H_m).subgroupOf H_m) = v₀.q ^ (-m).toNat :=
    parab_subgroup_index v₀ c m hm
  have hcoset_term (m : ℤ) :
      let H₀ : Subgroup G := Z ⊓ Kt
      let H_em : Subgroup G := Z ⊓ Kt.map (MulAut.conj (e m).out).toMonoidHom
      ((Nat.card (H₀ ⧸ (H₀ ⊓ H_em).subgroupOf H₀) : ℂ) /
        (Nat.card (H_em ⧸ (H₀ ⊓ H_em).subgroupOf H_em) : ℂ)) *
        f ((e m).out⁻¹ * γ₀ * (e m).out) =
      if m ≤ 0 then ((v₀.q : ℂ)⁻¹) ^ (-m).toNat * f ((p_rep m)⁻¹ * γ₀ * p_rep m) else 0 := by
    intro H₀ H_em
    have hq_rel : DoubleCoset.mk Z Kt (e m).out = DoubleCoset.mk Z Kt (p_rep m) := by
      rw [DoubleCoset.out_eq']; rfl
    obtain ⟨h₀, hh₀, k₀, hk₀, hq_eq⟩ := DoubleCoset.eq.mp hq_rel.symm
    have hf_eq : f ((e m).out⁻¹ * γ₀ * (e m).out) = f ((p_rep m)⁻¹ * γ₀ * p_rep m) := by
      have hh0_comm : h₀⁻¹ * γ₀ * h₀ = γ₀ := by
        have hc := Subgroup.mem_centralizer_iff.mp hh₀ γ₀ rfl
        calc h₀⁻¹ * γ₀ * h₀ = h₀⁻¹ * (γ₀ * h₀) := by group
          _ = h₀⁻¹ * (h₀ * γ₀) := by rw [hc]
          _ = γ₀ := by group
      have hconj_eq : (e m).out⁻¹ * γ₀ * (e m).out = k₀⁻¹ * ((p_rep m)⁻¹ * γ₀ * p_rep m) * k₀ := by
        rw [hq_eq]
        calc (h₀ * p_rep m * k₀)⁻¹ * γ₀ * (h₀ * p_rep m * k₀)
            = k₀⁻¹ * (p_rep m)⁻¹ * (h₀⁻¹ * γ₀ * h₀) * p_rep m * k₀ := by group
          _ = k₀⁻¹ * ((p_rep m)⁻¹ * γ₀ * p_rep m) * k₀ := by rw [hh0_comm]; group
      rw [hconj_eq]
      exact localGL2Depth0TestFn_conj_K_tree v₀ hdeg θ hk₀ _
    by_cases hm : m ≤ 0
    · simp only [hm, ↓reduceIte, hf_eq]
      have h_abel : ∀ a b : G, a ∈ Z → b ∈ Z → a * b = b * a := by
        intro a b ha hb
        obtain ⟨a₁, b₁, rfl⟩ := (hZ_iff a).mp ha
        obtain ⟨a₂, b₂, rfl⟩ := (hZ_iff b).mp hb
        rw [upperMat_mul, upperMat_mul, mul_comm a₁ a₂]
        congr 1; ring
      let H_m : Subgroup G := Z ⊓ Kt.map (MulAut.conj (p_rep m)).toMonoidHom
      have hK_eq : H_em = H_m := by
        ext x
        simp only [H_em, H_m, Subgroup.mem_inf, Subgroup.mem_map]
        constructor
        · rintro ⟨hxZ, u, huKt, rfl⟩
          change (e m).out * u * (e m).out⁻¹ ∈ Z at hxZ
          have hc := (h_abel _ _ hxZ hh₀).symm
          have heq : (MulAut.conj (p_rep m)).toMonoidHom (k₀ * u * k₀⁻¹) =
              (MulAut.conj (e m).out).toMonoidHom u := by
            change p_rep m * (k₀ * u * k₀⁻¹) * (p_rep m)⁻¹ = (e m).out * u * (e m).out⁻¹
            calc p_rep m * (k₀ * u * k₀⁻¹) * (p_rep m)⁻¹
                = h₀⁻¹ * (((h₀ * p_rep m * k₀) * u * (h₀ * p_rep m * k₀)⁻¹) * h₀) := by group
              _ = h₀⁻¹ * (((e m).out * u * (e m).out⁻¹) * h₀) := by rw [← hq_eq]
              _ = h₀⁻¹ * (h₀ * ((e m).out * u * (e m).out⁻¹)) := by rw [← hc]
              _ = (e m).out * u * (e m).out⁻¹ := by group
          refine ⟨hxZ, k₀ * u * k₀⁻¹, Kt.mul_mem (Kt.mul_mem hk₀ huKt) (Kt.inv_mem hk₀), heq⟩
        · rintro ⟨hxZ, u, huKt, rfl⟩
          change p_rep m * u * (p_rep m)⁻¹ ∈ Z at hxZ
          have hc := h_abel _ _ hxZ hh₀
          have heq : (MulAut.conj (e m).out).toMonoidHom (k₀⁻¹ * u * k₀) =
              (MulAut.conj (p_rep m)).toMonoidHom u := by
            change (e m).out * (k₀⁻¹ * u * k₀) * (e m).out⁻¹ = p_rep m * u * (p_rep m)⁻¹
            rw [hq_eq]
            calc (h₀ * p_rep m * k₀) * (k₀⁻¹ * u * k₀) * (h₀ * p_rep m * k₀)⁻¹
                = (h₀ * (p_rep m * u * (p_rep m)⁻¹)) * h₀⁻¹ := by group
              _ = ((p_rep m * u * (p_rep m)⁻¹) * h₀) * h₀⁻¹ := by rw [← hc]
              _ = p_rep m * u * (p_rep m)⁻¹ := by group
          refine ⟨hxZ, k₀⁻¹ * u * k₀, Kt.mul_mem (Kt.mul_mem (Kt.inv_mem hk₀) huKt) hk₀, heq⟩
      obtain ⟨hle, hcard_Hm⟩ := hH_m m hm
      have hnum_eq : Nat.card (H₀ ⧸ (H₀ ⊓ H_m).subgroupOf H₀) = 1 := by
        have htop : (H₀ ⊓ H_m).subgroupOf H₀ = ⊤ := by
          rw [eq_top_iff]; intro x _; exact ⟨x.2, hle x.2⟩
        rw [htop]
        have _ : Subsingleton (H₀ ⧸ (⊤ : Subgroup H₀)) := QuotientGroup.subsingleton_quotient_top
        exact Nat.card_eq_one_iff_exists.mpr ⟨1, fun x => Subsingleton.elim x 1⟩
      change ((Nat.card (H₀ ⧸ (H₀ ⊓ H_em).subgroupOf H₀) : ℂ) /
          (Nat.card (H_em ⧸ (H₀ ⊓ H_em).subgroupOf H_em) : ℂ)) * _ = _
      rw [hK_eq, hnum_eq, hcard_Hm, Nat.cast_one, Nat.cast_pow, one_div, inv_pow]
    · simp only [hm, ↓reduceIte, hf_eq]
      have hnot : (p_rep m)⁻¹ * γ₀ * p_rep m ∉ New.localIntGL (Fin 2) v₀ := by
        rw [hp_inv_conj, New.mem_intGL]
        rintro ⟨h1, _⟩
        have h01 : Valued.v ((upperMat K c c (ϖ ^ (-m) * 1)).1 0 1) ≤ 1 := New.mem_LocInt.mp (h1 0 1)
        simp only [upperMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h01
        rw [map_zpow₀, hϖ_val, withZero_exp_zpow, show -m * -1 = m from by ring] at h01
        have hm_pos : 0 < m := lt_of_not_ge hm
        exact absurd h01 (not_le_of_gt (WithZero.exp_lt_exp.mpr hm_pos))
      have h0 : f ((p_rep m)⁻¹ * γ₀ * p_rep m) = 0 := by
        by_contra hnz; exact hnot (localGL2Depth0TestFn_supp v₀ θ _ hnz)
      rw [h0, mul_zero]
  let F_q (q : DoubleCoset.Quotient (Z : Set G) (Kt : Set G)) : ℂ :=
    let H₀ : Subgroup G := Z ⊓ Kt
    let H_q : Subgroup G := Z ⊓ Kt.map (MulAut.conj q.out).toMonoidHom
    ((Nat.card (H₀ ⧸ (H₀ ⊓ H_q).subgroupOf H₀) : ℂ) /
      (Nat.card (H_q ⧸ (H₀ ⊓ H_q).subgroupOf H_q) : ℂ)) * f (q.out⁻¹ * γ₀ * q.out)
  change (∑' q, F_q q) = 0
  rw [← Equiv.tsum_eq e F_q, tsum_congr hcoset_term]
  by_cases hc_val : Valued.v c.1 = 1
  · have hc_inv : Valued.v c.inv = 1 := by
      have h1 : Valued.v c.1 * Valued.v c.inv = 1 := by rw [← map_mul, c.val_inv, map_one]
      rw [hc_val, one_mul] at h1; exact h1
    let cR : Rˣ := Units.mk ⟨c.1, New.mem_LocInt.mpr hc_val.le⟩
      ⟨c.inv, New.mem_LocInt.mpr hc_inv.le⟩
      (Subtype.ext c.val_inv) (Subtype.ext c.inv_val)
    let c_res : kˣ := Units.map (IsLocalRing.residue R).toMonoidHom cR
    let α : ℂ := starRingEnd ℂ (θ (Units.map (algebraMap k K₂).toMonoidHom c_res) : ℂ)
    have heval_nonpos (r : ℕ) :
        f ((p_rep (-(r : ℤ)))⁻¹ * γ₀ * p_rep (-(r : ℤ))) =
          if r = 0 then -α else ((v₀.q : ℂ) - 1) * α := by
      have hent_le : Valued.v (ϖ ^ (r : ℤ)) ≤ 1 := by
        rw [map_zpow₀, hϖ_val, withZero_exp_zpow]
        exact WithZero.exp_le_exp.mpr (by omega)
      let ent : R := ⟨ϖ ^ (r : ℤ), New.mem_LocInt.mpr hent_le⟩
      let Mr : GL (Fin 2) R := upperMatRing R cR cR ent
      have hMr : (p_rep (-(r : ℤ)))⁻¹ * γ₀ * p_rep (-(r : ℤ)) =
          Matrix.GeneralLinearGroup.map (algebraMap R K) Mr := by
        rw [hp_inv_conj]
        apply Units.ext; ext i j
        simp only [neg_neg, mul_one]
        fin_cases i <;> fin_cases j <;> rfl
      dsimp only [f, R, K]
      rw [hMr, localGL2Depth0TestFn_eval_int]
      by_cases hr0 : r = 0
      · subst hr0
        have hred : Matrix.GeneralLinearGroup.map (IsLocalRing.residue R) Mr =
            Matrix.GeneralLinearGroup.map (RingHom.id k) (upperMat k c_res c_res 1) := by
          apply Units.ext; ext i j
          fin_cases i <;> fin_cases j <;> simp [Mr, upperMatRing, upperMat, c_res, ent]
          exact map_one _
        simp only [↓reduceIte]
        rw [hred, depth0CuspidalChar_parab_eq v₀ θ c_res 1 one_ne_zero, map_neg]
      · simp only [hr0, ↓reduceIte]
        have hent_lt : Valued.v (ent : K) < 1 := by
          change Valued.v (ϖ ^ (r : ℤ)) < 1
          rw [map_zpow₀, hϖ_val, withZero_exp_zpow]
          exact WithZero.exp_lt_exp.mpr (by omega)
        have hent0 : IsLocalRing.residue R ent = 0 := (locInt_residue_eq_zero_iff v₀ ent).mpr hent_lt
        have hred : Matrix.GeneralLinearGroup.map (IsLocalRing.residue R) Mr =
            Matrix.GeneralLinearGroup.scalar (Fin 2) c_res := by
          apply Units.ext; ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Mr, upperMatRing, c_res, hent0, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply]
        rw [hred, depth0CuspidalChar_scalar_eq, map_mul, map_sub, Complex.conj_natCast, map_one]
    let g_nat (r : ℕ) : ℂ := ((v₀.q : ℂ)⁻¹) ^ r * (if r = 0 then -α else ((v₀.q : ℂ) - 1) * α)
    have hbij :
        (∑' m : ℤ, if m ≤ 0 then ((v₀.q : ℂ)⁻¹) ^ (-m).toNat * f ((p_rep m)⁻¹ * γ₀ * p_rep m) else 0) =
        ∑' r : ℕ, g_nat r := by
      refine tsum_eq_tsum_of_ne_zero_bij
        (f := fun m : ℤ => if m ≤ 0 then ((v₀.q : ℂ)⁻¹) ^ (-m).toNat * f ((p_rep m)⁻¹ * γ₀ * p_rep m) else 0)
        (g := g_nat)
        (fun r : Function.support g_nat => -(r.1 : ℤ))
        (fun a b h => Subtype.ext (Int.ofNat.inj (neg_inj.mp h))) ?_ ?_
      · intro m hm
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hm
        obtain ⟨hm0, hm_ne⟩ := hm
        have hm_neg : -((-m).toNat : ℤ) = m := by omega
        refine ⟨⟨(-m).toNat, ?_⟩, hm_neg⟩
        dsimp only [g_nat]
        have h_eval : f ((p_rep m)⁻¹ * γ₀ * p_rep m) =
            if (-m).toNat = 0 then -α else ((v₀.q : ℂ) - 1) * α := by
          conv_lhs => rw [← hm_neg]
          exact heval_nonpos (-m).toNat
        rw [h_eval] at hm_ne
        exact hm_ne
      · rintro ⟨r, _⟩
        simp only [g_nat, Int.neg_nonpos_iff, Nat.cast_nonneg, ↓reduceIte, neg_neg, Int.toNat_natCast]
        rw [heval_nonpos r]
    rw [hbij]
    let r0 : ℂ := (v₀.q : ℂ)⁻¹
    have hr0_norm : ‖r0‖ < 1 := by
      have hq2 : (2 : ℝ) ≤ v₀.q := by exact_mod_cast v₀.one_lt_q
      rw [norm_inv, Complex.norm_natCast, inv_lt_one_iff₀]
      right; linarith
    have hgeom : HasSum (fun r : ℕ => r0 ^ r) (1 - r0)⁻¹ :=
      hasSum_geometric_of_norm_lt_one hr0_norm
    have hshift : HasSum (fun r : ℕ => g_nat (r + 1)) α := by
      have hg1 : ∀ r : ℕ, g_nat (r + 1) = (r0 * (((v₀.q : ℂ) - 1) * α)) * r0 ^ r := fun r => by
        simp only [g_nat, Nat.succ_ne_zero, ↓reduceIte, r0, pow_succ']
        ring
      simp_rw [hg1]
      have hsum := hgeom.mul_left (r0 * (((v₀.q : ℂ) - 1) * α))
      have hq_nz : (v₀.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := v₀.one_lt_q; omega)
      have hq_sub : (v₀.q : ℂ) - 1 ≠ 0 := fun h0 => by
        have h1 : (v₀.q : ℕ) = 1 := by exact_mod_cast sub_eq_zero.mp h0
        have := v₀.one_lt_q; omega
      have hval : r0 * (((v₀.q : ℂ) - 1) * α) * (1 - r0)⁻¹ = α := by
        dsimp [r0]
        rw [inv_eq_one_div, one_sub_div hq_nz]
        field_simp [hq_nz, hq_sub]
      rwa [hval] at hsum
    have hs_all : Summable g_nat := (summable_nat_add_iff 1).mp hshift.summable
    rw [hs_all.tsum_eq_zero_add, hshift.tsum_eq]
    simp [g_nat]
  · have hsum0 (m : ℤ) :
        (if m ≤ 0 then ((v₀.q : ℂ)⁻¹) ^ (-m).toNat * f ((p_rep m)⁻¹ * γ₀ * p_rep m) else 0) = 0 := by
      split_ifs
      · have hnot : (p_rep m)⁻¹ * γ₀ * p_rep m ∉ New.localIntGL (Fin 2) v₀ := by
          rw [hp_inv_conj, New.mem_intGL]
          rintro ⟨h1, h2⟩
          apply hc_val
          have hc_le : Valued.v c.1 ≤ 1 := by
            simpa [New.mem_LocInt, upperMat] using h1 0 0
          have hc_inv : Valued.v c.inv ≤ 1 := by
            simpa [New.mem_LocInt, upperMat] using h2 0 0
          have hmul1 : Valued.v c.1 * Valued.v c.inv = 1 := by rw [← map_mul, c.val_inv, map_one]
          refine le_antisymm hc_le ?_
          calc (1 : WithZero (Multiplicative ℤ)) = Valued.v c.1 * Valued.v c.inv := hmul1.symm
            _ ≤ Valued.v c.1 * 1 := mul_le_mul_of_nonneg_left hc_inv zero_le
            _ = Valued.v c.1 := mul_one _
        have h0 : f ((p_rep m)⁻¹ * γ₀ * p_rep m) = 0 := by
          by_contra hnz; exact hnot (localGL2Depth0TestFn_supp v₀ θ _ hnz)
        rw [h0, mul_zero]
      · rfl
    simp_rw [hsum0, tsum_zero]

end SplitVanish

end Lib.HilbertGalois.LCO
