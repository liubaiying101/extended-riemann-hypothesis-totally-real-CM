module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP20
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP24Aux1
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
lemma diag_subgroup_index (v₀ : New.FinPlace F)
    {u₁ u₂ : (New.LocField v₀)ˣ} (hne : u₁ ≠ u₂) (r : ℕ) :
    let K := New.LocField v₀
    let G := GL (Fin 2) K
    let Z : Subgroup G := Subgroup.centralizer {upperMat K u₁ u₂ 0}
    let Kt := K_tree v₀
    let ϖ : K := New.uniformizer v₀
    let n_rep : G := upperMat K 1 1 (if r = 0 then 0 else ϖ ^ (-(r : ℤ)))
    let H₀ := Z ⊓ Kt
    let H_r := Z ⊓ Kt.map (MulAut.conj n_rep).toMonoidHom
    H_r ≤ H₀ ∧
      (r = 0 → Nat.card (H₀ ⧸ (H₀ ⊓ H_r).subgroupOf H₀) = 1) ∧
      (0 < r → Nat.card (H₀ ⧸ (H₀ ⊓ H_r).subgroupOf H₀) = (v₀.q - 1) * v₀.q ^ (r - 1)) := by
  intro K G Z Kt ϖ n_rep H₀ H_r
  let R := New.LocInt v₀
  have hϖ_val : Valued.v ϖ = WithZero.exp (-1) := New.v_uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hϖ_val; exact absurd hϖ_val WithZero.exp_ne_zero.symm
  have hH_r_iff (h : G) : h ∈ H_r ↔ ∃ a d : Kˣ, h = upperMat K a d 0 ∧
      Valued.v (a.1 / d.1) = 1 ∧
      Valued.v ((a.1 / d.1 - 1) * (if r = 0 then 0 else ϖ ^ (-(r : ℤ)))) ≤ 1 := by
    simp only [H_r, Subgroup.mem_inf, Subgroup.mem_map]
    constructor
    · rintro ⟨hhZ, y, hyKt, hy_eq⟩
      obtain ⟨a, d, rfl⟩ := (diag_centralizer_iff v₀ hne h).mp hhZ
      have hy_mem : n_rep⁻¹ * upperMat K a d 0 * n_rep ∈ Kt := by
        have : y = n_rep⁻¹ * upperMat K a d 0 * n_rep := by
          rw [← hy_eq, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group
        rwa [← this]
      rw [diag_n_rep_inv_conj, diag_upperMat_mem_K_tree_iff] at hy_mem
      refine ⟨a, d, rfl, hy_mem.1, ?_⟩
      dsimp only [ϖ]
      convert hy_mem.2 using 2
      field_simp [d.ne_zero]
    · rintro ⟨a, d, rfl, had, hdiff⟩
      refine ⟨(diag_centralizer_iff v₀ hne _).mpr ⟨a, d, rfl⟩,
        n_rep⁻¹ * upperMat K a d 0 * n_rep, ?_,
        by rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩
      rw [diag_n_rep_inv_conj, diag_upperMat_mem_K_tree_iff]
      refine ⟨had, ?_⟩
      dsimp only [ϖ] at hdiff
      convert hdiff using 2
      field_simp [d.ne_zero]
  have hH0_iff (h : G) : h ∈ H₀ ↔ ∃ a d : Kˣ, h = upperMat K a d 0 ∧ Valued.v (a.1 / d.1) = 1 := by
    simp only [H₀, Subgroup.mem_inf]
    constructor
    · rintro ⟨hhZ, hhKt⟩
      obtain ⟨a, d, rfl⟩ := (diag_centralizer_iff v₀ hne h).mp hhZ
      exact ⟨a, d, rfl, ((diag_upperMat_mem_K_tree_iff v₀ a d 0).mp hhKt).1⟩
    · rintro ⟨a, d, rfl, had⟩
      exact ⟨(diag_centralizer_iff v₀ hne _).mpr ⟨a, d, rfl⟩,
        (diag_upperMat_mem_K_tree_iff v₀ a d 0).mpr ⟨had, by simp⟩⟩
  have hle : H_r ≤ H₀ := fun h hh => by
    obtain ⟨a, d, rfl, had, _⟩ := (hH_r_iff h).mp hh
    exact (hH0_iff _).mpr ⟨a, d, rfl, had⟩
  refine ⟨hle, fun hr0 => ?_, fun hr_pos => ?_⟩
  · subst hr0
    have htop : (H₀ ⊓ H_r).subgroupOf H₀ = ⊤ := by
      rw [eq_top_iff]
      intro h _
      obtain ⟨a, d, heq, had⟩ := (hH0_iff h.1).mp h.2
      refine ⟨h.2, (hH_r_iff h.1).mpr ⟨a, d, heq, had, by simp⟩⟩
    rw [htop]
    have _ : Subsingleton (H₀ ⧸ (⊤ : Subgroup H₀)) := QuotientGroup.subsingleton_quotient_top
    exact Nat.card_eq_one_iff_exists.mpr ⟨1, fun x => Subsingleton.elim x 1⟩
  · have hr_ne : r ≠ 0 := hr_pos.ne'
    let I_r := locIntPowIdeal v₀ r
    let I_1 := locIntPowIdeal v₀ 1
    have hI_le : I_r ≤ I_1 := fun x (hx : Valued.v (x : K) ≤ _) =>
      hx.trans (WithZero.exp_le_exp.mpr (by omega))
    let π_r := QuotientAddGroup.mk' I_r
    let M_1 : AddSubgroup (R ⧸ I_r) := I_1.map π_r
    have _ : Finite (R ⧸ I_r) := (card_fin_locInt_mod_pi_pow v₀ r).1
    let _ : Fintype (R ⧸ I_r) := Fintype.ofFinite _
    let C_set : Set (R ⧸ I_r) := {q | q ∉ M_1}
    let φ : H₀ → C_set := fun h =>
      have hhad : Valued.v (h.1.1 0 0 / h.1.1 1 1) = 1 := by
        obtain ⟨a, d, heq, had⟩ := (hH0_iff h.1).mp h.2
        simpa [heq, upperMat] using had
      have hm : ⟨h.1.1 0 0 / h.1.1 1 1, New.mem_LocInt.mpr hhad.le⟩ ∉ I_1 := by
        change ¬ Valued.v (h.1.1 0 0 / h.1.1 1 1) ≤ WithZero.exp (-1)
        rw [hhad]; exact not_le_of_gt (WithZero.exp_lt_exp.mpr (by omega))
      ⟨π_r ⟨h.1.1 0 0 / h.1.1 1 1, New.mem_LocInt.mpr hhad.le⟩, fun hmem => by
        obtain ⟨y, hy, hy_eq⟩ := AddSubgroup.mem_map.mp hmem
        have hdiff : (-y + ⟨_, New.mem_LocInt.mpr hhad.le⟩) ∈ I_r := by
          apply QuotientAddGroup.eq.mp
          exact hy_eq
        exact hm (by
          have := I_1.add_mem hy (hI_le hdiff)
          simpa using this)⟩
    have hφ_eq (h₁ h₂ : H₀) : φ h₁ = φ h₂ ↔ h₁⁻¹ * h₂ ∈ (H₀ ⊓ H_r).subgroupOf H₀ := by
      obtain ⟨a₁, d₁, heq₁, had₁⟩ := (hH0_iff h₁.1).mp h₁.2
      obtain ⟨a₂, d₂, heq₂, had₂⟩ := (hH0_iff h₂.1).mp h₂.2
      have hr1 : h₁.1.1 0 0 / h₁.1.1 1 1 = a₁.1 / d₁.1 := by simp [heq₁, upperMat]
      have hr2 : h₂.1.1 0 0 / h₂.1.1 1 1 = a₂.1 / d₂.1 := by simp [heq₂, upperMat]
      have hprod : (h₁⁻¹ * h₂).1 = upperMat K (a₁⁻¹ * a₂) (d₁⁻¹ * d₂) 0 := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, heq₁, heq₂]
        apply Units.ext; refine Matrix.ext fun i j => ?_
        change ((upperMat K a₁ d₁ 0)⁻¹.1 * (upperMat K a₂ d₂ 0).1) i j =
          (upperMat K (a₁⁻¹ * a₂) (d₁⁻¹ * d₂) 0).1 i j
        have hinv1 : ((upperMat K a₁ d₁ 0)⁻¹).1 = (upperMat K a₁⁻¹ d₁⁻¹ 0).1 := by
          have h := upperMat_inv a₁ d₁ 0
          simpa using congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K)) h
        rw [hinv1]
        fin_cases i <;> fin_cases j <;>
          simp [upperMat, Matrix.mul_apply, Fin.sum_univ_two]
      rw [Subtype.ext_iff]
      dsimp only [φ]
      change QuotientAddGroup.mk (⟨h₁.1.1 0 0 / h₁.1.1 1 1, New.mem_LocInt.mpr (by rw [hr1]; exact had₁.le)⟩ : R) =
          QuotientAddGroup.mk (⟨h₂.1.1 0 0 / h₂.1.1 1 1, New.mem_LocInt.mpr (by rw [hr2]; exact had₂.le)⟩ : R) ↔
        h₁⁻¹ * h₂ ∈ (H₀ ⊓ H_r).subgroupOf H₀
      rw [QuotientAddGroup.eq]
      change (-⟨h₁.1.1 0 0 / h₁.1.1 1 1, New.mem_LocInt.mpr (by rw [hr1]; exact had₁.le)⟩ +
          ⟨h₂.1.1 0 0 / h₂.1.1 1 1, New.mem_LocInt.mpr (by rw [hr2]; exact had₂.le)⟩ : R) ∈ I_r ↔
        (h₁⁻¹ * h₂).1 ∈ H₀ ⊓ H_r
      have heqv1 : (-⟨h₁.1.1 0 0 / h₁.1.1 1 1, New.mem_LocInt.mpr (by rw [hr1]; exact had₁.le)⟩ +
          ⟨h₂.1.1 0 0 / h₂.1.1 1 1, New.mem_LocInt.mpr (by rw [hr2]; exact had₂.le)⟩ : R) ∈ I_r ↔
          Valued.v ((a₂.1 / d₂.1) - (a₁.1 / d₁.1)) ≤ WithZero.exp (-(r : ℤ)) := by
        change Valued.v (-(h₁.1.1 0 0 / h₁.1.1 1 1) + (h₂.1.1 0 0 / h₂.1.1 1 1)) ≤ _ ↔ _
        rw [hr1, hr2, sub_eq_add_neg, add_comm]
      have heqv2 : (h₁⁻¹ * h₂).1 ∈ H₀ ⊓ H_r ↔
          Valued.v ((a₂.1 / d₂.1) / (a₁.1 / d₁.1) - 1) ≤ WithZero.exp (-(r : ℤ)) := by
        rw [hprod]
        have hmem0 : upperMat K (a₁⁻¹ * a₂) (d₁⁻¹ * d₂) 0 ∈ H₀ := by
          rw [hH0_iff]
          refine ⟨a₁⁻¹ * a₂, d₁⁻¹ * d₂, rfl, ?_⟩
          rw [show ((a₁⁻¹ * a₂).1 / (d₁⁻¹ * d₂).1) = (a₂.1 / d₂.1) / (a₁.1 / d₁.1) by
            rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
            field_simp [a₁.ne_zero, a₂.ne_zero, d₁.ne_zero, d₂.ne_zero],
            map_div₀, had₂, had₁, div_one]
        constructor
        · rintro ⟨_, hhR⟩
          obtain ⟨a', d', heq', _, hdiff⟩ := (hH_r_iff _).mp hhR
          have ha' : a' = a₁⁻¹ * a₂ := Units.ext (by
            have h00 := congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K) 0 0) heq'
            simpa [upperMat] using h00.symm)
          have hd' : d' = d₁⁻¹ * d₂ := Units.ext (by
            have h11 := congrArg (fun X : G => (X : Matrix (Fin 2) (Fin 2) K) 1 1) heq'
            simpa [upperMat] using h11.symm)
          rw [ha', hd', ite_eq_right_iff.mpr (fun h => absurd h hr_ne), map_mul, map_zpow₀, hϖ_val,
            withZero_exp_zpow, show -(r : ℤ) * -1 = (r : ℤ) from by ring] at hdiff
          have hle' : Valued.v (((a₁⁻¹ * a₂).1 / (d₁⁻¹ * d₂).1 - 1)) * WithZero.exp (r : ℤ) ≤
              WithZero.exp (-(r : ℤ)) * WithZero.exp (r : ℤ) := by
            rw [← WithZero.exp_add]; simpa using hdiff
          have hr_pos' : (0 : WithZero (Multiplicative ℤ)) < WithZero.exp (r : ℤ) := by simp
          rw [mul_le_mul_iff_left₀ hr_pos'] at hle'
          convert hle' using 2
          rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
          field_simp [a₁.ne_zero, a₂.ne_zero, d₁.ne_zero, d₂.ne_zero]
        · intro hdiff
          refine ⟨hmem0, (hH_r_iff _).mpr ⟨a₁⁻¹ * a₂, d₁⁻¹ * d₂, rfl, ?_, ?_⟩⟩
          · rw [show ((a₁⁻¹ * a₂).1 / (d₁⁻¹ * d₂).1) = (a₂.1 / d₂.1) / (a₁.1 / d₁.1) by
              rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
              field_simp [a₁.ne_zero, a₂.ne_zero, d₁.ne_zero, d₂.ne_zero],
              map_div₀, had₂, had₁, div_one]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hr_ne), map_mul, map_zpow₀, hϖ_val,
              withZero_exp_zpow, show -(r : ℤ) * -1 = (r : ℤ) from by ring,
              show ((a₁⁻¹ * a₂).1 / (d₁⁻¹ * d₂).1 - 1) = (a₂.1 / d₂.1) / (a₁.1 / d₁.1) - 1 by
                rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
                field_simp [a₁.ne_zero, a₂.ne_zero, d₁.ne_zero, d₂.ne_zero]]
            calc Valued.v ((a₂.1 / d₂.1) / (a₁.1 / d₁.1) - 1) * WithZero.exp (r : ℤ)
                ≤ WithZero.exp (-(r : ℤ)) * WithZero.exp (r : ℤ) :=
                  mul_le_mul_of_nonneg_right hdiff zero_le
              _ = 1 := by rw [← WithZero.exp_add]; simp
      rw [heqv1, heqv2]
      rw [show (a₂.1 / d₂.1) - (a₁.1 / d₁.1) = (a₁.1 / d₁.1) * ((a₂.1 / d₂.1) / (a₁.1 / d₁.1) - 1) by
        field_simp [a₁.ne_zero, d₁.ne_zero], map_mul, had₁, one_mul]
    let e_set : H₀ ⧸ (H₀ ⊓ H_r).subgroupOf H₀ ≃ C_set :=
      Equiv.ofBijective (fun q => Quotient.liftOn' q φ fun h₁ h₂ hh =>
          (hφ_eq h₁ h₂).mpr ((QuotientGroup.leftRel_apply).mp hh))
        ⟨fun q₁ q₂ h => by
          induction q₁ using Quotient.inductionOn' with | h h₁ =>
          induction q₂ using Quotient.inductionOn' with | h h₂ =>
          exact Quotient.sound' ((QuotientGroup.leftRel_apply).mpr ((hφ_eq h₁ h₂).mp h)),
         fun ⟨q, hq⟩ => by
          induction q using QuotientAddGroup.induction_on with | _ x =>
          have hx1 : x ∉ I_1 := fun hx => hq (AddSubgroup.mem_map.mpr ⟨x, hx, rfl⟩)
          have hx_val : Valued.v (x : K) = 1 := by
            refine le_antisymm (New.mem_LocInt.mp x.2) ?_
            by_contra! hlt
            apply hx1
            change Valued.v (x : K) ≤ WithZero.exp (-1)
            rcases eq_or_ne (x : K) 0 with hx0 | hxne
            · simp [hx0]
            · obtain ⟨t, ht⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hxne)
              rw [← ht] at hlt ⊢
              change WithZero.exp (Multiplicative.toAdd t) < WithZero.exp 0 at hlt
              change WithZero.exp (Multiplicative.toAdd t) ≤ WithZero.exp (-1)
              rw [WithZero.exp_lt_exp] at hlt
              exact WithZero.exp_le_exp.mpr (by omega)
          have hx0 : (x : K) ≠ 0 := fun h0 => by rw [h0, map_zero] at hx_val; exact zero_ne_one hx_val
          let h : H₀ := ⟨upperMat K (Units.mk0 x.1 hx0) 1 0,
            (hH0_iff _).mpr ⟨Units.mk0 x.1 hx0, 1, rfl, by simpa using hx_val⟩⟩
          refine ⟨h, Subtype.ext ?_⟩
          change π_r ⟨x.1 / 1, _⟩ = π_r x
          simp⟩
    have hcard_M1 : Nat.card M_1 = v₀.q ^ (r - 1) := by
      let g_iso : (I_1 ⧸ I_r.addSubgroupOf I_1) ≃ M_1 :=
        Equiv.ofBijective (fun q => Quotient.liftOn' q (fun y => ⟨π_r y.1, AddSubgroup.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩)
            fun y₁ y₂ hy => Subtype.ext (QuotientAddGroup.eq.mpr (by
              have := (QuotientAddGroup.leftRel_apply).mp hy
              exact this)))
          ⟨fun q₁ q₂ h => by
            induction q₁ using QuotientAddGroup.induction_on with | _ y₁ =>
            induction q₂ using QuotientAddGroup.induction_on with | _ y₂ =>
            apply QuotientAddGroup.eq.mpr
            have h' : (-y₁.1 + y₂.1 : R) ∈ I_r := QuotientAddGroup.eq.mp (congrArg Subtype.val h)
            exact h',
           fun ⟨q, hq⟩ => by
            obtain ⟨y, hy, rfl⟩ := AddSubgroup.mem_map.mp hq
            exact ⟨QuotientAddGroup.mk ⟨y, hy⟩, rfl⟩⟩
      let f_iso : R ≃ I_1 :=
        { toFun := fun x => ⟨⟨ϖ * x.1, New.mem_LocInt.mpr (by
            rw [map_mul, hϖ_val]
            exact mul_le_one' (WithZero.exp_le_exp.mpr (by omega)) (New.mem_LocInt.mp x.2))⟩, by
              change Valued.v (ϖ * x.1) ≤ WithZero.exp (-1)
              rw [map_mul, hϖ_val]
              calc WithZero.exp (-1) * Valued.v (x : K)
                  ≤ WithZero.exp (-1) * 1 := mul_le_mul_of_nonneg_left (New.mem_LocInt.mp x.2) zero_le
                _ = WithZero.exp (-1) := mul_one _⟩
          invFun := fun y => ⟨y.1.1 / ϖ, New.mem_LocInt.mpr (by
            have hy_le : Valued.v (y.1 : K) ≤ WithZero.exp (-1) := y.2
            rw [map_div₀, hϖ_val, div_eq_mul_inv, ← WithZero.exp_neg, neg_neg]
            calc Valued.v (y.1 : K) * WithZero.exp 1
                ≤ WithZero.exp (-1) * WithZero.exp 1 := mul_le_mul_of_nonneg_right hy_le zero_le
              _ = 1 := by rw [← WithZero.exp_add]; simp)⟩
          left_inv := fun x => Subtype.ext (by change (ϖ * x.1) / ϖ = x.1; rw [mul_div_cancel_left₀ _ hϖ_ne])
          right_inv := fun y => Subtype.ext (Subtype.ext (by change ϖ * (y.1.1 / ϖ) = y.1.1; rw [mul_div_cancel₀ _ hϖ_ne])) }
      let e_I : (R ⧸ locIntPowIdeal v₀ (r - 1)) ≃ (I_1 ⧸ I_r.addSubgroupOf I_1) :=
        Equiv.ofBijective (fun q => Quotient.liftOn' q (fun x => QuotientAddGroup.mk (f_iso x))
            fun x₁ x₂ hx => QuotientAddGroup.eq.mpr (by
              have hx0 : -x₁ + x₂ ∈ locIntPowIdeal v₀ (r - 1) := (QuotientAddGroup.leftRel_apply).mp hx
              have hx' : Valued.v (-x₁.1 + x₂.1 : K) ≤ WithZero.exp (-((r - 1 : ℕ) : ℤ)) := hx0
              change Valued.v (-(ϖ * x₁.1) + ϖ * x₂.1) ≤ WithZero.exp (-(r : ℤ))
              rw [show -(ϖ * x₁.1) + ϖ * x₂.1 = ϖ * (-x₁.1 + x₂.1) by ring, map_mul, hϖ_val]
              have hmul_le := mul_le_mul_of_nonneg_left hx' (zero_le : 0 ≤ WithZero.exp (-1))
              refine hmul_le.trans ?_
              rw [← WithZero.exp_add]
              exact WithZero.exp_le_exp.mpr (by omega)))
          ⟨fun q₁ q₂ h => by
            induction q₁ using QuotientAddGroup.induction_on with | _ x₁ =>
            induction q₂ using QuotientAddGroup.induction_on with | _ x₂ =>
            apply QuotientAddGroup.eq.mpr
            have h' : Valued.v (-(ϖ * x₁.1) + ϖ * x₂.1) ≤ WithZero.exp (-(r : ℤ)) :=
              QuotientAddGroup.eq.mp h
            rw [show -(ϖ * x₁.1) + ϖ * x₂.1 = ϖ * (-x₁.1 + x₂.1) by ring, map_mul, hϖ_val] at h'
            change Valued.v (-x₁.1 + x₂.1 : K) ≤ WithZero.exp (-((r - 1 : ℕ) : ℤ))
            have heq : WithZero.exp (-(r : ℤ)) = WithZero.exp (-1) * WithZero.exp (-((r - 1 : ℕ) : ℤ)) := by
              rw [← WithZero.exp_add]; congr 1; omega
            rw [heq, mul_le_mul_iff_right₀ (by simp)] at h'
            exact h',
           fun q => by
            induction q using QuotientAddGroup.induction_on with | _ y =>
            refine ⟨QuotientAddGroup.mk (f_iso.symm y), ?_⟩
            change QuotientAddGroup.mk (f_iso (f_iso.symm y)) = QuotientAddGroup.mk y
            rw [f_iso.apply_symm_apply]⟩
      rw [← Nat.card_congr g_iso, ← Nat.card_congr e_I]
      exact (card_fin_locInt_mod_pi_pow v₀ (r - 1)).2
    classical
    have hpart : (Finset.univ.filter (· ∈ M_1) : Finset (R ⧸ I_r)).card +
        (Finset.univ.filter (· ∉ M_1) : Finset (R ⧸ I_r)).card = v₀.q ^ r := by
      rw [Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (· ∈ M_1)),
        Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact (card_fin_locInt_mod_pi_pow v₀ r).2
    have hcard_in : (Finset.univ.filter (· ∈ M_1) : Finset (R ⧸ I_r)).card = v₀.q ^ (r - 1) := by
      rw [← hcard_M1, Nat.card_eq_fintype_card]
      have hsub : (Finset.univ.filter (· ∈ M_1) : Finset (R ⧸ I_r)).card = Fintype.card M_1 := by
        simpa using (Fintype.card_subtype (· ∈ M_1)).symm
      exact hsub
    have hcard_out : (Finset.univ.filter (· ∉ M_1) : Finset (R ⧸ I_r)).card =
        (v₀.q - 1) * v₀.q ^ (r - 1) := by
      rw [hcard_in] at hpart
      have hq_pow : v₀.q ^ r = v₀.q * v₀.q ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have hm1 : v₀.q * v₀.q ^ (r - 1) = (v₀.q - 1) * v₀.q ^ (r - 1) + v₀.q ^ (r - 1) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel v₀.one_lt_q.le]
      omega
    rw [Nat.card_congr e_set, Nat.card_eq_fintype_card]
    dsimp only [C_set]
    change Fintype.card {q : R ⧸ I_r // q ∉ M_1} = _
    rw [Fintype.card_subtype]
    exact hcard_out

end SplitVanish

end Lib.HilbertGalois.LCO
