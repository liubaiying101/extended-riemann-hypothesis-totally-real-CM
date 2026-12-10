module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP39
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP02
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP34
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

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma card_twSplitW {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {lam₁ lam₂ : New.LocField (w.below F)} (hne : lam₁ ≠ lam₂)
    {μ₁ μ₂ : New.LocField w} (hμ₁_v : Valued.v μ₁ ≤ 1) (hμ₂_v : Valued.v μ₂ ≤ 1)
    {c_diff : ℕ} (hdiff : Valued.v (lam₂ - lam₁) = WithZero.exp (-(c_diff : ℤ)))
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    {π₀ : New.LocField (w.below F)}
    (hπ₀ : New.locMap (algebraMap F (quadExtField F d)) rfl π₀ = (π : New.LocField w) ^ 2)
    (hπ₀_v : Valued.v π₀ = WithZero.exp (-1))
    {p₁ q₁ p₂ q₂ : New.LocField (w.below F)}
    (hμ₁_eq : μ₁ = New.locMap (algebraMap F (quadExtField F d)) rfl p₁ +
      New.locMap (algebraMap F (quadExtField F d)) rfl q₁ * (π : New.LocField w))
    (hμ₂_eq : μ₂ = New.locMap (algebraMap F (quadExtField F d)) rfl p₂ +
      New.locMap (algebraMap F (quadExtField F d)) rfl q₂ * (π : New.LocField w))
    (hpq₁ : Valued.v p₁ ≤ 1 ∧ Valued.v q₁ ≤ 1) (hpq₂ : Valued.v p₂ ≤ 1 ∧ Valued.v q₂ ≤ 1)
    (hnorm_pq₁ : p₁ ^ 2 - π₀ * q₁ ^ 2 = lam₁)
    (hnorm_pq₂ : p₂ ^ 2 - π₀ * q₂ ^ 2 = lam₂)
    (ε₀ ε₁ : Fin 2) :
    let v := w.below F
    Nat.card ((locIntBallSubgroup w (ε₀.val : ℤ)).comap (twSplitL w hwσ μ₁ μ₂ ((-1 : ℤ) ^ ε₁.val)) ⧸
      (locIntBallSubgroup w (ε₀.val : ℤ)).addSubgroupOf
        ((locIntBallSubgroup w (ε₀.val : ℤ)).comap (twSplitL w hwσ μ₁ μ₂ ((-1 : ℤ) ^ ε₁.val)))) =
      v.q ^ c_diff := by
  intro v
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  have hσv : ∀ x : New.LocField w, Valued.v (σ x) = Valued.v x :=
    New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective
  let ϖ_v : (New.LocField v)ˣ := New.uniformizer v
  have hπ₀_le : Valued.v π₀ ≤ 1 := hπ₀_v ▸ WithZero.exp_le_one_iff.mpr (by omega)
  have hπ₀_div_le : Valued.v (π₀ / (ϖ_v : New.LocField v)) ≤ 1 := by
    rw [map_div₀, hπ₀_v, New.v_uniformizer v, div_self WithZero.exp_ne_zero]
  let L := twSplitL w hwσ μ₁ μ₂
  have hL_basis (s : ℤ) (a b : New.LocField v) :
      L s (ι a + ι b * (π : New.LocField w)) =
        ι ((p₁ - (s : New.LocField v) * p₂) * a - π₀ * (q₁ + (s : New.LocField v) * q₂) * b) +
        ι ((q₁ - (s : New.LocField v) * q₂) * a - (p₁ + (s : New.LocField v) * p₂) * b) *
          (π : New.LocField w) := by
    have hσx : σ (ι a + ι b * (π : New.LocField w)) = ι a - ι b * (π : New.LocField w) := by
      rw [map_add, map_mul, locMap_gal_comp_incl, locMap_gal_comp_incl, hπσ]; ring
    change μ₁ * σ (ι a + ι b * (π : New.LocField w)) -
        (s : New.LocField w) * μ₂ * (ι a + ι b * (π : New.LocField w)) = _
    rw [hσx, hμ₁_eq, hμ₂_eq]
    have hsq : (π : New.LocField w) * (π : New.LocField w) = ι π₀ := by rw [← pow_two, hπ₀]
    simp only [map_sub, map_add, map_mul, map_intCast]
    linear_combination ((ι b * ι q₁ + (s : New.LocField w) * ι b * ι q₂) * (-1)) * hsq
  have hL_inj (s : ℤ) (hs : s ^ 2 = 1) : Function.Injective (L s) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, b⟩, rfl, -⟩ := locMap_basis_decomp hd hd8 hσ w hwσ hram hπv hπσ x
    rw [hL_basis] at hx
    obtain ⟨h1, h2⟩ := locMap_add_anti_eq_zero w hram hπv hx
    have hdet_eq : -(p₁ - (s : New.LocField v) * p₂) * (p₁ + (s : New.LocField v) * p₂) +
        π₀ * (q₁ + (s : New.LocField v) * q₂) * (q₁ - (s : New.LocField v) * q₂) = lam₂ - lam₁ := by
      have hs' : ((s : New.LocField v)) ^ 2 = 1 := by exact_mod_cast hs
      calc -(p₁ - (s : New.LocField v) * p₂) * (p₁ + (s : New.LocField v) * p₂) +
            π₀ * (q₁ + (s : New.LocField v) * q₂) * (q₁ - (s : New.LocField v) * q₂)
          = -(p₁ ^ 2 - π₀ * q₁ ^ 2) + (s : New.LocField v) ^ 2 * (p₂ ^ 2 - π₀ * q₂ ^ 2) := by ring
        _ = -lam₁ + 1 * lam₂ := by rw [hnorm_pq₁, hnorm_pq₂, hs']
        _ = lam₂ - lam₁ := by ring
    have hdiff_ne : lam₂ - lam₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    have ha0 : a * (lam₂ - lam₁) = 0 := by
      linear_combination -(p₁ + (s : New.LocField v) * p₂) * h1 +
        π₀ * (q₁ + (s : New.LocField v) * q₂) * h2 - a * hdet_eq
    have hb0 : b * (lam₂ - lam₁) = 0 := by
      linear_combination -(q₁ - (s : New.LocField v) * q₂) * h1 +
        (p₁ - (s : New.LocField v) * p₂) * h2 - b * hdet_eq
    rw [(mul_eq_zero.mp ha0).resolve_right hdiff_ne, (mul_eq_zero.mp hb0).resolve_right hdiff_ne,
      map_zero, zero_mul, add_zero]
  let s : ℤ := (-1 : ℤ) ^ ε₁.val
  have hs : s ^ 2 = 1 := by dsimp only [s]; fin_cases ε₁ <;> norm_num
  let B := locIntBallSubgroup w (ε₀.val : ℤ)
  let C := B.comap (L s)
  have hB_le : B ≤ C := fun x hx ↦ by
    rw [AddSubgroup.mem_comap, mem_locIntBallSubgroup]
    change Valued.v (μ₁ * σ x - (s : New.LocField w) * μ₂ * x) ≤ WithZero.exp (-(ε₀.val : ℤ))
    have hsg_v : Valued.v ((s : New.LocField w)) = 1 := by
      dsimp only [s]; fin_cases ε₁ <;> simp
    rw [sub_eq_add_neg]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, hσv]
      calc Valued.v μ₁ * Valued.v x ≤ 1 * WithZero.exp (-(ε₀.val : ℤ)) := mul_le_mul' hμ₁_v hx
        _ = WithZero.exp (-(ε₀.val : ℤ)) := one_mul _
    · rw [Valuation.map_neg, map_mul, map_mul, hsg_v, one_mul]
      calc Valued.v μ₂ * Valued.v x ≤ 1 * WithZero.exp (-(ε₀.val : ℤ)) := mul_le_mul' hμ₂_v hx
        _ = WithZero.exp (-(ε₀.val : ℤ)) := one_mul _
  let L_res : C →+ B :=
    { toFun := fun x ↦ ⟨L s x.1, x.2⟩
      map_zero' := Subtype.ext (map_zero (L s))
      map_add' := fun x y ↦ Subtype.ext (map_add (L s) x.1 y.1) }
  have hL_res_inj : Function.Injective L_res := fun a b h ↦
    Subtype.ext (hL_inj s hs (congrArg Subtype.val h))
  let f_lat : (New.LocInt v × New.LocInt v) →+ B :=
    { toFun := fun p ↦ ⟨ι (if ε₀ = 0 then (p.1 : New.LocField v)
          else (ϖ_v : New.LocField v) * (p.1 : New.LocField v)) +
          ι (p.2 : New.LocField v) * (π : New.LocField w), (mem_locIntBallSubgroup w _).mpr (by
        rw [v_locMap_add_anti w hram hπv]
        rcases (show ε₀ = 0 ∨ ε₀ = 1 by omega) with rfl | rfl
        · change Valued.v (p.1 : New.LocField v) ^ 2 ⊔ Valued.v (p.2 : New.LocField v) ^ 2 * WithZero.exp (-1) ≤ 1
          exact max_le (by rw [pow_two]; exact mul_le_one' p.1.2 p.1.2)
            (mul_le_one' (by rw [pow_two]; exact mul_le_one' p.2.2 p.2.2)
              (WithZero.exp_le_one_iff.mpr (by omega)))
        · change Valued.v ((ϖ_v : New.LocField v) * (p.1 : New.LocField v)) ^ 2 ⊔
              Valued.v (p.2 : New.LocField v) ^ 2 * WithZero.exp (-1) ≤ WithZero.exp (-1)
          refine max_le ?_ ?_
          · rw [pow_two, map_mul, New.v_uniformizer v]
            have h1 : WithZero.exp (-1) * Valued.v (p.1 : New.LocField v) ≤ WithZero.exp (-1) := by
              calc WithZero.exp (-1) * Valued.v (p.1 : New.LocField v) ≤ WithZero.exp (-1) * 1 :=
                    mul_le_mul_of_nonneg_left p.1.2 zero_le
                _ = WithZero.exp (-1) := mul_one _
            calc (WithZero.exp (-1) * Valued.v (p.1 : New.LocField v)) * _
                ≤ WithZero.exp (-1) * WithZero.exp (-1) := mul_le_mul' h1 h1
              _ ≤ WithZero.exp (-1) := by rw [← WithZero.exp_add]; exact WithZero.exp_le_exp.mpr (by omega)
          · calc Valued.v (p.2 : New.LocField v) ^ 2 * WithZero.exp (-1)
                ≤ 1 * WithZero.exp (-1) := mul_le_mul_of_nonneg_right
                    (by rw [pow_two]; exact mul_le_one' p.2.2 p.2.2) zero_le
              _ = WithZero.exp (-1) := one_mul _)⟩
      map_zero' := Subtype.ext (by split_ifs <;> simp)
      map_add' := fun p q ↦ Subtype.ext (by
        rcases (show ε₀ = 0 ∨ ε₀ = 1 by omega) with rfl | rfl <;> simp <;> ring) }
  have hf_bij : Function.Bijective f_lat := by
    constructor
    · intro p q hpq
      have he := congrArg Subtype.val hpq
      dsimp only [f_lat, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at he
      rcases (show ε₀ = 0 ∨ ε₀ = 1 by omega) with rfl | rfl <;> dsimp at he
      · have hsub : ι ((p.1 : New.LocField v) - q.1) +
            ι ((p.2 : New.LocField v) - q.2) * (π : New.LocField w) = 0 := by
          rw [map_sub, map_sub]; linear_combination he
        obtain ⟨h1, h2⟩ := locMap_add_anti_eq_zero w hram hπv hsub
        exact Prod.ext (Subtype.ext (sub_eq_zero.mp h1)) (Subtype.ext (sub_eq_zero.mp h2))
      · have hsub : ι ((ϖ_v : New.LocField v) * ((p.1 : New.LocField v) - q.1)) +
            ι ((p.2 : New.LocField v) - q.2) * (π : New.LocField w) = 0 := by
          rw [mul_sub, map_sub, map_sub]; linear_combination he
        obtain ⟨h1, h2⟩ := locMap_add_anti_eq_zero w hram hπv hsub
        exact Prod.ext
          (Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left ϖ_v.ne_zero)))
          (Subtype.ext (sub_eq_zero.mp h2))
    · rintro ⟨x, hx⟩
      obtain ⟨⟨a, b⟩, rfl, -⟩ := locMap_basis_decomp hd hd8 hσ w hwσ hram hπv hπσ x
      have hx' : Valued.v (ι a + ι b * (π : New.LocField w)) ≤ WithZero.exp (-(ε₀.val : ℤ)) := hx
      rw [v_locMap_add_anti w hram hπv] at hx'
      rcases (show ε₀ = 0 ∨ ε₀ = 1 by omega) with rfl | rfl
      · rw [max_le_iff] at hx'
        change Valued.v a ^ 2 ≤ 1 ∧ Valued.v b ^ 2 * WithZero.exp (-1) ≤ 1 at hx'
        have ha : Valued.v a ≤ 1 := by
          by_contra! hgt
          exact not_lt_of_ge hx'.1 (by rw [pow_two]; simpa using mul_lt_mul'' hgt hgt)
        have hb : Valued.v b ≤ 1 := by
          by_contra! hgt
          have : (1 : WithZero (Multiplicative ℤ)) < Valued.v b ^ 2 * WithZero.exp (-1) := by
            have hb0 : b ≠ 0 := fun h0 ↦
              not_lt_of_ge zero_le (by rwa [h0, Valuation.map_zero] at hgt)
            obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hb0)
            rw [← hm, ← WithZero.coe_one, WithZero.coe_lt_coe] at hgt
            have hlog := Multiplicative.toAdd_lt.mpr hgt
            change 0 < Multiplicative.toAdd m at hlog
            rw [← hm, WithZero.exp, ← WithZero.coe_pow, ← WithZero.coe_mul, ← WithZero.coe_one, WithZero.coe_lt_coe]
            exact Multiplicative.toAdd_lt.mp (by simp; omega)
          exact not_lt_of_ge hx'.2 this
        refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext ?_⟩
        change ι (if (0 : Fin 2) = 0 then a else (ϖ_v : New.LocField v) * a) + ι b * (π : New.LocField w) =
          ι (a, b).1 + ι (a, b).2 * (π : New.LocField w)
        simp
      · rw [max_le_iff] at hx'
        change Valued.v a ^ 2 ≤ WithZero.exp (-1) ∧
          Valued.v b ^ 2 * WithZero.exp (-1) ≤ WithZero.exp (-1) at hx'
        have ha_le : Valued.v a ≤ WithZero.exp (-1) := by
          by_contra! hgt
          have ha0_ne : a ≠ 0 := fun h0 ↦ by
            rw [h0, Valuation.map_zero] at hgt
            exact not_lt_of_ge zero_le hgt
          have : WithZero.exp (-1) < Valued.v a ^ 2 := by
            obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr ha0_ne)
            rw [← hm, WithZero.exp, WithZero.coe_lt_coe] at hgt
            have hlog := Multiplicative.toAdd_lt.mpr hgt
            change -1 < Multiplicative.toAdd m at hlog
            rw [← hm, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_lt_coe]
            exact Multiplicative.toAdd_lt.mp (by simp; omega)
          exact not_lt_of_ge hx'.1 this
        have ha0 : Valued.v ((ϖ_v : New.LocField v)⁻¹ * a) ≤ 1 := by
          rw [map_mul, map_inv₀, New.v_uniformizer v]
          calc (WithZero.exp (-1))⁻¹ * Valued.v a ≤ (WithZero.exp (-1))⁻¹ * WithZero.exp (-1) :=
                mul_le_mul_of_nonneg_left ha_le zero_le
            _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
        have hb : Valued.v b ≤ 1 := by
          by_contra! hgt
          have h1 : (1 : WithZero (Multiplicative ℤ)) < Valued.v b ^ 2 := by
            rw [pow_two]; simpa using mul_lt_mul'' hgt hgt
          have h2 : WithZero.exp (-1) < Valued.v b ^ 2 * WithZero.exp (-1) :=
            lt_mul_of_one_lt_left WithZero.exp_pos h1
          exact not_lt_of_ge hx'.2 h2
        refine ⟨(⟨(ϖ_v : New.LocField v)⁻¹ * a, ha0⟩, ⟨b, hb⟩), Subtype.ext ?_⟩
        change ι (if (1 : Fin 2) = 0 then (ϖ_v : New.LocField v)⁻¹ * a else
            (ϖ_v : New.LocField v) * ((ϖ_v : New.LocField v)⁻¹ * a)) +
            ι b * (π : New.LocField w) =
          ι (a, b).1 + ι (a, b).2 * (π : New.LocField w)
        simp
  let e_lat : (New.LocInt v × New.LocInt v) ≃+ B := AddEquiv.ofBijective f_lat hf_bij
  let s_int : New.LocInt v := (s : New.LocInt v)
  let p₁i : New.LocInt v := ⟨p₁, hpq₁.1⟩
  let q₁i : New.LocInt v := ⟨q₁, hpq₁.2⟩
  let p₂i : New.LocInt v := ⟨p₂, hpq₂.1⟩
  let q₂i : New.LocInt v := ⟨q₂, hpq₂.2⟩
  let π₀i : New.LocInt v := ⟨π₀, hπ₀_le⟩
  have hϖ_le : Valued.v (ϖ_v : New.LocField v) ≤ 1 := by
    rw [New.v_uniformizer v]; exact WithZero.exp_le_one_iff.mpr (by omega)
  let ϖᵢ : New.LocInt v := ⟨ϖ_v, hϖ_le⟩
  let π₀_div_i : New.LocInt v := ⟨π₀ / (ϖ_v : New.LocField v), hπ₀_div_le⟩
  let M_mat : Matrix (Fin 2) (Fin 2) (New.LocInt v) :=
    if ε₀ = 0 then !![p₁i - s_int * p₂i, -(π₀i * (q₁i + s_int * q₂i));
      q₁i - s_int * q₂i, -(p₁i + s_int * p₂i)]
    else !![p₁i - s_int * p₂i, -(π₀_div_i * (q₁i + s_int * q₂i));
      ϖᵢ * (q₁i - s_int * q₂i), -(p₁i + s_int * p₂i)]
  have hM_det : Valued.v (M_mat.det : New.LocField v) = WithZero.exp (-(c_diff : ℤ)) := by
    have hs_v : ((s : New.LocField v)) ^ 2 = 1 := by exact_mod_cast hs
    have hdet_eq : (M_mat.det : New.LocField v) = lam₂ - lam₁ := by
      rcases (show ε₀ = 0 ∨ ε₀ = 1 by omega) with rfl | rfl
      · dsimp only [M_mat]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Matrix.det_fin_two_of]
        change (p₁ - (s : New.LocField v) * p₂) * -(p₁ + (s : New.LocField v) * p₂) -
            -(π₀ * (q₁ + (s : New.LocField v) * q₂)) * (q₁ - (s : New.LocField v) * q₂) = lam₂ - lam₁
        calc (p₁ - (s : New.LocField v) * p₂) * -(p₁ + (s : New.LocField v) * p₂) -
              -(π₀ * (q₁ + (s : New.LocField v) * q₂)) * (q₁ - (s : New.LocField v) * q₂)
            = -(p₁ ^ 2 - π₀ * q₁ ^ 2) + (s : New.LocField v) ^ 2 * (p₂ ^ 2 - π₀ * q₂ ^ 2) := by ring
          _ = -lam₁ + 1 * lam₂ := by rw [hnorm_pq₁, hnorm_pq₂, hs_v]
          _ = lam₂ - lam₁ := by ring
      · dsimp only [M_mat]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), Matrix.det_fin_two_of]
        change (p₁ - (s : New.LocField v) * p₂) * -(p₁ + (s : New.LocField v) * p₂) -
            -((π₀ / (ϖ_v : New.LocField v)) * (q₁ + (s : New.LocField v) * q₂)) *
              ((ϖ_v : New.LocField v) * (q₁ - (s : New.LocField v) * q₂)) = lam₂ - lam₁
        have heq_cancel : (π₀ / (ϖ_v : New.LocField v)) * (q₁ + (s : New.LocField v) * q₂) *
            ((ϖ_v : New.LocField v) * (q₁ - (s : New.LocField v) * q₂)) =
            π₀ * (q₁ + (s : New.LocField v) * q₂) * (q₁ - (s : New.LocField v) * q₂) := by
          field_simp [ϖ_v.ne_zero]
        calc (p₁ - (s : New.LocField v) * p₂) * -(p₁ + (s : New.LocField v) * p₂) -
              -((π₀ / (ϖ_v : New.LocField v)) * (q₁ + (s : New.LocField v) * q₂)) *
                ((ϖ_v : New.LocField v) * (q₁ - (s : New.LocField v) * q₂))
            = -(p₁ - (s : New.LocField v) * p₂) * (p₁ + (s : New.LocField v) * p₂) +
                (π₀ / (ϖ_v : New.LocField v)) * (q₁ + (s : New.LocField v) * q₂) *
                  ((ϖ_v : New.LocField v) * (q₁ - (s : New.LocField v) * q₂)) := by ring
          _ = -(p₁ ^ 2 - π₀ * q₁ ^ 2) + (s : New.LocField v) ^ 2 * (p₂ ^ 2 - π₀ * q₂ ^ 2) := by
              rw [heq_cancel]; ring
          _ = -lam₁ + 1 * lam₂ := by rw [hnorm_pq₁, hnorm_pq₂, hs_v]
          _ = lam₂ - lam₁ := by ring
    rw [hdet_eq, hdiff]
  have hL_comm (p : New.LocInt v × New.LocInt v) :
      L s (e_lat p).1 = (e_lat (matMulAddHom M_mat p)).1 := by
    fin_cases ε₀
    · change L s (ι (p.1 : New.LocField v) + ι (p.2 : New.LocField v) * (π : New.LocField w)) =
        ι (M_mat 0 0 * p.1 + M_mat 0 1 * p.2 : New.LocInt v) +
        ι (M_mat 1 0 * p.1 + M_mat 1 1 * p.2 : New.LocInt v) * (π : New.LocField w)
      rw [hL_basis]
      congr 2 <;> simp [M_mat, p₁i, q₁i, p₂i, q₂i, π₀i, s_int] <;> ring
    · change L s (ι ((ϖ_v : New.LocField v) * (p.1 : New.LocField v)) + ι (p.2 : New.LocField v) * (π : New.LocField w)) =
        ι ((ϖ_v : New.LocField v) * (M_mat 0 0 * p.1 + M_mat 0 1 * p.2 : New.LocInt v)) +
        ι (M_mat 1 0 * p.1 + M_mat 1 1 * p.2 : New.LocInt v) * (π : New.LocField w)
      rw [hL_basis]
      congr 2
      · simp [M_mat, p₁i, q₁i, p₂i, q₂i, ϖᵢ, π₀_div_i, s_int]; field_simp [ϖ_v.ne_zero]; ring
      · simp [M_mat, p₁i, q₁i, p₂i, q₂i, ϖᵢ, π₀_div_i, s_int]; ring
  have hmap_L : (B.addSubgroupOf C).map L_res =
      (matMulAddHom M_mat).range.map e_lat.toAddMonoidHom := by
    ext b
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range,
      AddEquiv.toAddMonoidHom_eq_coe]
    constructor
    · rintro ⟨c, hcB, rfl⟩
      obtain ⟨p, hp⟩ := e_lat.surjective ⟨c.1, hcB⟩
      refine ⟨matMulAddHom M_mat p, ⟨p, rfl⟩, Subtype.ext ?_⟩
      change (e_lat (matMulAddHom M_mat p)).1 = L s c.1
      rw [← hL_comm p, hp]
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      refine ⟨⟨(e_lat p).1, hB_le (e_lat p).2⟩, (e_lat p).2, Subtype.ext ?_⟩
      exact hL_comm p
  have hL_surj : Function.Surjective (L s) := fun y ↦ by
    obtain ⟨⟨u, v₀⟩, hy_eq, -⟩ := locMap_basis_decomp hd hd8 hσ w hwσ hram hπv hπσ y
    have hy_eq' : y = ι u + ι v₀ * (π : New.LocField w) := hy_eq
    rw [hy_eq']
    have hs_v : ((s : New.LocField v)) ^ 2 = 1 := by exact_mod_cast hs
    let Δ := lam₂ - lam₁
    have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hne.symm
    have hdet_eq : -(p₁ - (s : New.LocField v) * p₂) * (p₁ + (s : New.LocField v) * p₂) +
        π₀ * (q₁ + (s : New.LocField v) * q₂) * (q₁ - (s : New.LocField v) * q₂) = Δ := by
      calc -(p₁ - (s : New.LocField v) * p₂) * (p₁ + (s : New.LocField v) * p₂) +
            π₀ * (q₁ + (s : New.LocField v) * q₂) * (q₁ - (s : New.LocField v) * q₂)
          = -(p₁ ^ 2 - π₀ * q₁ ^ 2) + (s : New.LocField v) ^ 2 * (p₂ ^ 2 - π₀ * q₂ ^ 2) := by ring
        _ = -lam₁ + 1 * lam₂ := by rw [hnorm_pq₁, hnorm_pq₂, hs_v]
        _ = Δ := by dsimp only [Δ]; ring
    let a : New.LocField v :=
      (-(p₁ + (s : New.LocField v) * p₂) * u + π₀ * (q₁ + (s : New.LocField v) * q₂) * v₀) / Δ
    let b : New.LocField v :=
      (-(q₁ - (s : New.LocField v) * q₂) * u + (p₁ - (s : New.LocField v) * p₂) * v₀) / Δ
    refine ⟨ι a + ι b * (π : New.LocField w), ?_⟩
    rw [hL_basis]
    have hnum_a : (p₁ - (s : New.LocField v) * p₂) *
          (-(p₁ + (s : New.LocField v) * p₂) * u + π₀ * (q₁ + (s : New.LocField v) * q₂) * v₀) -
          π₀ * (q₁ + (s : New.LocField v) * q₂) *
            (-(q₁ - (s : New.LocField v) * q₂) * u + (p₁ - (s : New.LocField v) * p₂) * v₀) =
          u * Δ := by linear_combination u * hdet_eq
    have hnum_b : (q₁ - (s : New.LocField v) * q₂) *
          (-(p₁ + (s : New.LocField v) * p₂) * u + π₀ * (q₁ + (s : New.LocField v) * q₂) * v₀) -
          (p₁ + (s : New.LocField v) * p₂) *
            (-(q₁ - (s : New.LocField v) * q₂) * u + (p₁ - (s : New.LocField v) * p₂) * v₀) =
          v₀ * Δ := by linear_combination v₀ * hdet_eq
    refine congrArg₂ (fun x y ↦ ι x + ι y * (π : New.LocField w)) ?_ ?_
    · calc (p₁ - (s : New.LocField v) * p₂) * a - π₀ * (q₁ + (s : New.LocField v) * q₂) * b
          = ((p₁ - (s : New.LocField v) * p₂) *
              (-(p₁ + (s : New.LocField v) * p₂) * u + π₀ * (q₁ + (s : New.LocField v) * q₂) * v₀) -
              π₀ * (q₁ + (s : New.LocField v) * q₂) *
                (-(q₁ - (s : New.LocField v) * q₂) * u + (p₁ - (s : New.LocField v) * p₂) * v₀)) / Δ := by
            dsimp only [a, b]; ring
        _ = (u * Δ) / Δ := by rw [hnum_a]
        _ = u := mul_div_cancel_right₀ u hΔ
    · calc (q₁ - (s : New.LocField v) * q₂) * a - (p₁ + (s : New.LocField v) * p₂) * b
          = ((q₁ - (s : New.LocField v) * q₂) *
              (-(p₁ + (s : New.LocField v) * p₂) * u + π₀ * (q₁ + (s : New.LocField v) * q₂) * v₀) -
              (p₁ + (s : New.LocField v) * p₂) *
                (-(q₁ - (s : New.LocField v) * q₂) * u + (p₁ - (s : New.LocField v) * p₂) * v₀)) / Δ := by
            dsimp only [a, b]; ring
        _ = (v₀ * Δ) / Δ := by rw [hnum_b]
        _ = v₀ := mul_div_cancel_right₀ v₀ hΔ
  let e_W : C ⧸ B.addSubgroupOf C ≃+ (B ⧸ (B.addSubgroupOf C).map L_res) :=
    AddEquiv.ofBijective
      (QuotientAddGroup.lift (B.addSubgroupOf C)
        ((QuotientAddGroup.mk' ((B.addSubgroupOf C).map L_res)).comp L_res)
        (fun c hc ↦ (QuotientAddGroup.eq_zero_iff _).mpr ⟨c, hc, rfl⟩))
      ⟨fun a b hab ↦ by
        induction a using Quotient.ind with
        | _ xa =>
          induction b using Quotient.ind with
          | _ xb =>
            have hmem := (QuotientAddGroup.eq.mp hab : -(L_res xa) + L_res xb ∈ (B.addSubgroupOf C).map L_res)
            rcases hmem with ⟨c, hc, hce⟩
            have hce' : L s c.1 = -(L s xa.1) + L s xb.1 := congrArg Subtype.val hce
            have heq : L s (xb.1 - xa.1) = L s c.1 := by
              rw [map_sub, hce']; ring
            have hx : xb.1 - xa.1 = c.1 := hL_inj s hs heq
            exact QuotientAddGroup.eq.mpr (by
              change -(xa.1) + xb.1 ∈ B
              rw [← sub_eq_neg_add, hx]; exact hc),
       fun y ↦ by
        induction y using Quotient.ind with
        | _ b =>
          obtain ⟨x, hx⟩ := hL_surj b.1
          have hxC : x ∈ C := by
            change L s x ∈ B
            rw [hx]; exact b.2
          refine ⟨QuotientAddGroup.mk ⟨x, hxC⟩, QuotientAddGroup.eq.mpr (by
            change -(L_res ⟨x, hxC⟩) + b ∈ (B.addSubgroupOf C).map L_res
            have h0 : -(L_res ⟨x, hxC⟩) + b = 0 := Subtype.ext (by
              change -(L s x) + b.1 = 0; rw [hx, neg_add_cancel])
            rw [h0]; exact AddSubgroup.zero_mem _)⟩⟩
  have he_lat' : (B ⧸ (B.addSubgroupOf C).map L_res) ≃+
      ((New.LocInt v × New.LocInt v) ⧸ (matMulAddHom M_mat).range) :=
    (QuotientAddGroup.quotientAddEquivOfEq hmap_L).trans
      (addQuotientEquivOfAddEquiv e_lat _).symm
  rw [Nat.card_congr (e_W.trans he_lat').toEquiv, card_quot_mat2x2 v M_mat hM_det]

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
