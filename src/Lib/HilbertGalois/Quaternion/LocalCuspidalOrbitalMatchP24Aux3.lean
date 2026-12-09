module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP20
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP24Aux2
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP24Aux1
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section SplitVanish

omit [NumberField.IsTotallyReal F] in
lemma diag_coset_surj (v₀ : New.FinPlace F)
    {u₁ u₂ : (New.LocField v₀)ˣ} (hne : u₁ ≠ u₂) (g : GL (Fin 2) (New.LocField v₀)) :
    let K := New.LocField v₀
    let G := GL (Fin 2) K
    let Z : Subgroup G := Subgroup.centralizer {upperMat K u₁ u₂ 0}
    let Kt := K_tree v₀
    let ϖ : K := New.uniformizer v₀
    ∃ r : ℕ, DoubleCoset.mk Z Kt g =
      DoubleCoset.mk Z Kt (upperMat K 1 1 (if r = 0 then 0 else ϖ ^ (-(r : ℤ)))) := by
  intro K G Z Kt ϖ
  have hϖ_val : Valued.v ϖ = WithZero.exp (-1) := New.v_uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hϖ_val; exact absurd hϖ_val WithZero.exp_ne_zero.symm
  let n_rep (r : ℕ) : G := upperMat K 1 1 (if r = 0 then 0 else ϖ ^ (-(r : ℤ)))
  obtain ⟨a, d, x, k₀, hk₀, rfl⟩ := iwasawa_decomp v₀ g
  let y : K := a.inv * x
  have had_eq : upperMat K a d x = upperMat K a d 0 * upperMat K 1 1 y := by
    rw [upperMat_mul]
    simp only [mul_one, Units.val_one, add_zero]
    congr 1
    change x = a.1 * (a.inv * x)
    rw [← mul_assoc, a.val_inv, one_mul]
  rw [had_eq, mul_assoc]
  have ha_mem : upperMat K a d 0 ∈ Z := (diag_centralizer_iff v₀ hne _).mpr ⟨a, d, rfl⟩
  have hdc_step : DoubleCoset.mk Z Kt (upperMat K a d 0 * (upperMat K 1 1 y * k₀)) =
      DoubleCoset.mk Z Kt (upperMat K 1 1 y) := by
    refine DoubleCoset.eq.mpr ⟨(upperMat K a d 0)⁻¹, Z.inv_mem ha_mem, k₀⁻¹,
      Kt.inv_mem ((le_sup_right : New.localIntGL (Fin 2) v₀ ≤ Kt) hk₀), ?_⟩
    group
  rw [hdc_step]
  by_cases hy : Valued.v y ≤ 1
  · refine ⟨0, DoubleCoset.eq.mpr ⟨1, Z.one_mem, (upperMat K 1 1 y)⁻¹,
        Kt.inv_mem ((le_sup_right : New.localIntGL (Fin 2) v₀ ≤ Kt) ?_), ?_⟩⟩
    · rw [New.mem_intGL]
      constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [New.mem_LocInt, upperMat, hy]
    · have hn0 : n_rep 0 = 1 := by
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [n_rep, upperMat]
      change n_rep 0 = (1 : G) * upperMat K 1 1 y * (upperMat K 1 1 y)⁻¹
      rw [hn0, one_mul, mul_inv_cancel]
  · have hy_gt : 1 < Valued.v y := lt_of_not_ge hy
    have hy0 : y ≠ 0 := fun h0 => by rw [h0, map_zero] at hy_gt; exact absurd hy_gt (not_lt_of_ge zero_le)
    obtain ⟨t, ht⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hy0)
    have ht_pos : 0 < Multiplicative.toAdd t := by
      rw [← ht] at hy_gt
      change WithZero.exp 0 < WithZero.exp (Multiplicative.toAdd t) at hy_gt
      rwa [WithZero.exp_lt_exp] at hy_gt
    let r : ℕ := (Multiplicative.toAdd t).toNat
    have hr_eq : (r : ℤ) = Multiplicative.toAdd t := Int.toNat_of_nonneg ht_pos.le
    have hr_pos : r ≠ 0 := by omega
    let u : K := y * ϖ ^ r
    have hu_val : Valued.v u = 1 := by
      rw [map_mul, map_pow, hϖ_val, ← WithZero.exp_nsmul, nsmul_eq_mul, ← ht,
        show (t : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd t) from rfl,
        ← WithZero.exp_add, ← hr_eq]
      simp
    have hu_ne : u ≠ 0 := fun h0 => by rw [h0, map_zero] at hu_val; exact zero_ne_one hu_val
    let uu := Units.mk0 u hu_ne
    refine ⟨r, DoubleCoset.eq.mpr ⟨upperMat K uu⁻¹ 1 0, (diag_centralizer_iff v₀ hne _).mpr ⟨uu⁻¹, 1, rfl⟩,
        upperMat K uu 1 0, (le_sup_right : New.localIntGL (Fin 2) v₀ ≤ Kt) ?_, ?_⟩⟩
    · rw [New.mem_intGL]
      have hu_val' : Valued.v uu.1 = 1 := hu_val
      have hu_inv : Valued.v (uu⁻¹).1 = 1 := by
        rw [Units.val_inv_eq_inv_val, map_inv₀, hu_val', inv_one]
      constructor <;> intro i j <;> fin_cases i <;> fin_cases j
      · exact New.mem_LocInt.mpr (by simpa [upperMat] using hu_val'.le)
      · simp [upperMat]
      · simp [upperMat]
      · simp [upperMat]
      · exact New.mem_LocInt.mpr (by simpa [upperMat] using hu_inv.le)
      · simp [upperMat]
      · simp [upperMat]
      · simp [upperMat]
    · change n_rep r = upperMat K uu⁻¹ 1 0 * upperMat K 1 1 y * upperMat K uu 1 0
      rw [show n_rep r = upperMat K 1 1 (ϖ ^ (-(r : ℤ))) by simp [n_rep, hr_pos],
        upperMat_mul, upperMat_mul]
      simp only [mul_one, mul_zero, add_zero, zero_add, Units.val_one, inv_mul_cancel]
      congr 1
      dsimp [uu, u]
      rw [Units.val_inv_eq_inv_val]
      change ϖ ^ (-(r : ℤ)) = (y * ϖ ^ r)⁻¹ * y
      rw [mul_inv, mul_assoc, mul_left_comm y⁻¹, inv_mul_cancel₀ hy0, mul_one, ← zpow_natCast, ← _root_.zpow_neg]

omit [NumberField.IsTotallyReal F] in
lemma diag_coset_tsum_eq (v₀ : New.FinPlace F) {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    (θ : K₂ˣ →* ℂˣ) {u₁ u₂ : (New.LocField v₀)ˣ} (hne : u₁ ≠ u₂) :
    let K := New.LocField v₀
    let ϖ : K := New.uniformizer v₀
    let γ₀ := upperMat K u₁ u₂ 0
    let n_rep : ℕ → GL (Fin 2) K := fun r => upperMat K 1 1 (if r = 0 then 0 else ϖ ^ (-(r : ℤ)))
    localGL2SplitOrbitalFn v₀ (localGL2Depth0TestFn v₀ K₂ θ) γ₀ =
      ∑' r : ℕ, (if r = 0 then (1 : ℂ) else ((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ (r - 1)) *
        localGL2Depth0TestFn v₀ K₂ θ ((n_rep r)⁻¹ * γ₀ * n_rep r) := by
  intro K ϖ γ₀ n_rep
  let G := GL (Fin 2) K
  let f := localGL2Depth0TestFn v₀ K₂ θ
  let Kt := K_tree v₀
  let Z : Subgroup G := Subgroup.centralizer {γ₀}
  have hϖ_val : Valued.v ϖ = WithZero.exp (-1) := New.v_uniformizer v₀
  have hinv_n (r : ℕ) :
      max (Valued.v ((n_rep r).1 0 0)) (Valued.v ((n_rep r).1 0 1)) *
        max (Valued.v ((n_rep r).1 1 0)) (Valued.v ((n_rep r).1 1 1)) /
        Valued.v ((n_rep r).det : K) = WithZero.exp (r : ℤ) := by
    dsimp only [n_rep]
    have hdet : ((upperMat K 1 1 (if r = 0 then 0 else ϖ ^ (-(r : ℤ)))).det : K) = 1 := by
      change (upperMat K 1 1 (if r = 0 then 0 else ϖ ^ (-(r : ℤ)))).1.det = 1
      rw [Matrix.det_fin_two]; simp [upperMat]
    rw [hdet, map_one, div_one]
    by_cases hr : r = 0
    · subst hr; simp [upperMat]
    · simp only [hr, ↓reduceIte, upperMat, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Units.val_one, map_one, map_zpow₀, hϖ_val, map_zero]
      have hexp_pos : (1 : WithZero (Multiplicative ℤ)) ≤ (WithZero.exp (-1)) ^ (-(r : ℤ)) := by
        rw [withZero_exp_zpow, show -(r : ℤ) * -1 = (r : ℤ) from by ring]
        exact WithZero.exp_le_exp.mpr (by omega)
      rw [max_eq_right hexp_pos, max_eq_right zero_le_one, mul_one,
        withZero_exp_zpow, show -(r : ℤ) * -1 = (r : ℤ) from by ring]
  have hn_inj : Function.Injective (fun r : ℕ => DoubleCoset.mk Z Kt (n_rep r)) := by
    intro r₁ r₂ h
    have heq := diag_doubleCoset_inv_eq v₀ hne (n_rep r₁) (n_rep r₂) h
    rw [hinv_n, hinv_n, WithZero.exp_inj] at heq
    exact Int.ofNat.inj heq
  let e : ℕ ≃ DoubleCoset.Quotient (Z : Set G) (Kt : Set G) :=
    Equiv.ofBijective (fun r => DoubleCoset.mk Z Kt (n_rep r)) ⟨hn_inj, fun q => by
      induction q using Quotient.inductionOn' with | h g =>
      obtain ⟨r, hr⟩ := diag_coset_surj v₀ hne g
      exact ⟨r, hr.symm⟩⟩
  have hterm_calc (r : ℕ) :
      let H₀ : Subgroup G := Z ⊓ Kt
      let H_r : Subgroup G := Z ⊓ Kt.map (MulAut.conj (n_rep r)).toMonoidHom
      ((Nat.card (H₀ ⧸ (H₀ ⊓ H_r).subgroupOf H₀) : ℂ) /
        (Nat.card (H_r ⧸ (H₀ ⊓ H_r).subgroupOf H_r) : ℂ)) *
        f ((n_rep r)⁻¹ * γ₀ * n_rep r) =
      (if r = 0 then 1 else ((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ (r - 1)) *
        f ((n_rep r)⁻¹ * γ₀ * n_rep r) := by
    intro H₀ H_r
    obtain ⟨hle, hr0, hr_pos⟩ := diag_subgroup_index v₀ hne r
    have hden_eq : Nat.card (H_r ⧸ (H₀ ⊓ H_r).subgroupOf H_r) = 1 := by
      have htop : (H₀ ⊓ H_r).subgroupOf H_r = ⊤ := by
        rw [eq_top_iff]; intro x _; exact ⟨hle x.2, x.2⟩
      rw [htop]
      have _ : Subsingleton (H_r ⧸ (⊤ : Subgroup H_r)) := QuotientGroup.subsingleton_quotient_top
      exact Nat.card_eq_one_iff_exists.mpr ⟨1, fun x => Subsingleton.elim x 1⟩
    rw [hden_eq, Nat.cast_one, div_one]
    congr 1
    by_cases hr : r = 0
    · simp only [hr, ↓reduceIte]
      rw [hr0 hr, Nat.cast_one]
    · simp only [hr, ↓reduceIte]
      rw [hr_pos (Nat.pos_of_ne_zero hr)]
      push_cast [v₀.one_lt_q.le]
      ring
  have hcoset_term (r : ℕ) :
      let H₀ : Subgroup G := Z ⊓ Kt
      let H_er : Subgroup G := Z ⊓ Kt.map (MulAut.conj (e r).out).toMonoidHom
      ((Nat.card (H₀ ⧸ (H₀ ⊓ H_er).subgroupOf H₀) : ℂ) /
        (Nat.card (H_er ⧸ (H₀ ⊓ H_er).subgroupOf H_er) : ℂ)) *
        f ((e r).out⁻¹ * γ₀ * (e r).out) =
      (if r = 0 then 1 else ((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ (r - 1)) *
        f ((n_rep r)⁻¹ * γ₀ * n_rep r) := by
    intro H₀ H_er
    have hq_rel : DoubleCoset.mk Z Kt (e r).out = DoubleCoset.mk Z Kt (n_rep r) := by
      rw [DoubleCoset.out_eq']; rfl
    obtain ⟨h₀, hh₀, k₀, hk₀, hq_eq⟩ := DoubleCoset.eq.mp hq_rel.symm
    have hf_eq : f ((e r).out⁻¹ * γ₀ * (e r).out) = f ((n_rep r)⁻¹ * γ₀ * n_rep r) := by
      have hh0_comm : h₀⁻¹ * γ₀ * h₀ = γ₀ := by
        have hc := Subgroup.mem_centralizer_iff.mp hh₀ γ₀ rfl
        calc h₀⁻¹ * γ₀ * h₀ = h₀⁻¹ * (γ₀ * h₀) := by group
          _ = h₀⁻¹ * (h₀ * γ₀) := by rw [hc]
          _ = γ₀ := by group
      have hconj_eq : (e r).out⁻¹ * γ₀ * (e r).out = k₀⁻¹ * ((n_rep r)⁻¹ * γ₀ * n_rep r) * k₀ := by
        rw [hq_eq]
        calc (h₀ * n_rep r * k₀)⁻¹ * γ₀ * (h₀ * n_rep r * k₀)
            = k₀⁻¹ * (n_rep r)⁻¹ * (h₀⁻¹ * γ₀ * h₀) * n_rep r * k₀ := by group
          _ = k₀⁻¹ * ((n_rep r)⁻¹ * γ₀ * n_rep r) * k₀ := by rw [hh0_comm]; group
      rw [hconj_eq]
      exact localGL2Depth0TestFn_conj_K_tree v₀ hdeg θ hk₀ _
    have h_abel : ∀ a b : G, a ∈ Z → b ∈ Z → a * b = b * a := by
      intro a b ha hb
      obtain ⟨a₁, d₁, rfl⟩ := (diag_centralizer_iff v₀ hne a).mp ha
      obtain ⟨a₂, d₂, rfl⟩ := (diag_centralizer_iff v₀ hne b).mp hb
      rw [upperMat_mul, upperMat_mul, mul_comm a₁ a₂, mul_comm d₁ d₂]
      simp only [mul_zero, zero_mul, add_zero]
    have hK_eq : H_er = Z ⊓ Kt.map (MulAut.conj (n_rep r)).toMonoidHom := by
      ext x
      simp only [H_er, Subgroup.mem_inf, Subgroup.mem_map]
      constructor
      · rintro ⟨hxZ, u, huKt, rfl⟩
        change (e r).out * u * (e r).out⁻¹ ∈ Z at hxZ
        have hc := (h_abel _ _ hxZ hh₀).symm
        have heq : (MulAut.conj (n_rep r)).toMonoidHom (k₀ * u * k₀⁻¹) =
            (MulAut.conj (e r).out).toMonoidHom u := by
          change n_rep r * (k₀ * u * k₀⁻¹) * (n_rep r)⁻¹ = (e r).out * u * (e r).out⁻¹
          calc n_rep r * (k₀ * u * k₀⁻¹) * (n_rep r)⁻¹
              = h₀⁻¹ * (((h₀ * n_rep r * k₀) * u * (h₀ * n_rep r * k₀)⁻¹) * h₀) := by group
            _ = h₀⁻¹ * (((e r).out * u * (e r).out⁻¹) * h₀) := by rw [← hq_eq]
            _ = h₀⁻¹ * (h₀ * ((e r).out * u * (e r).out⁻¹)) := by rw [← hc]
            _ = (e r).out * u * (e r).out⁻¹ := by group
        refine ⟨hxZ, k₀ * u * k₀⁻¹, Kt.mul_mem (Kt.mul_mem hk₀ huKt) (Kt.inv_mem hk₀), heq⟩
      · rintro ⟨hxZ, u, huKt, rfl⟩
        change n_rep r * u * (n_rep r)⁻¹ ∈ Z at hxZ
        have hc := h_abel _ _ hxZ hh₀
        have heq : (MulAut.conj (e r).out).toMonoidHom (k₀⁻¹ * u * k₀) =
            (MulAut.conj (n_rep r)).toMonoidHom u := by
          change (e r).out * (k₀⁻¹ * u * k₀) * (e r).out⁻¹ = n_rep r * u * (n_rep r)⁻¹
          rw [hq_eq]
          calc (h₀ * n_rep r * k₀) * (k₀⁻¹ * u * k₀) * (h₀ * n_rep r * k₀)⁻¹
              = (h₀ * (n_rep r * u * (n_rep r)⁻¹)) * h₀⁻¹ := by group
            _ = ((n_rep r * u * (n_rep r)⁻¹) * h₀) * h₀⁻¹ := by rw [← hc]
            _ = n_rep r * u * (n_rep r)⁻¹ := by group
        refine ⟨hxZ, k₀⁻¹ * u * k₀, Kt.mul_mem (Kt.mul_mem (Kt.inv_mem hk₀) huKt) hk₀, heq⟩
    have h1 := hterm_calc r
    dsimp only at h1
    change ((Nat.card (H₀ ⧸ (H₀ ⊓ H_er).subgroupOf H₀) : ℂ) /
        (Nat.card (H_er ⧸ (H₀ ⊓ H_er).subgroupOf H_er) : ℂ)) *
        f ((e r).out⁻¹ * γ₀ * (e r).out) = _
    rw [hK_eq, hf_eq]
    exact h1
  let F_q (q : DoubleCoset.Quotient (Z : Set G) (Kt : Set G)) : ℂ :=
    let H₀ : Subgroup G := Z ⊓ Kt
    let H_q : Subgroup G := Z ⊓ Kt.map (MulAut.conj q.out).toMonoidHom
    ((Nat.card (H₀ ⧸ (H₀ ⊓ H_q).subgroupOf H₀) : ℂ) /
      (Nat.card (H_q ⧸ (H₀ ⊓ H_q).subgroupOf H_q) : ℂ)) * f (q.out⁻¹ * γ₀ * q.out)
  change (∑' q, F_q q) = _
  rw [← Equiv.tsum_eq e F_q, tsum_congr hcoset_term]

end SplitVanish

end Lib.HilbertGalois.LCO
