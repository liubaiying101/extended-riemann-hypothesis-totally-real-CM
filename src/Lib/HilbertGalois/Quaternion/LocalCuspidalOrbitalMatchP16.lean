module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP15
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP13
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section DivMaxOrder

omit [NumberField.IsTotallyReal F] in
lemma card_divMaxOrder_mod_pi (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) :
    let S := (divMaxOrderSubring D v₀ hram).toAddSubgroup
    let ϖ : New.LocField v₀ := New.uniformizer v₀
    let piS : AddSubgroup (D.atFinPlace v₀) :=
      S.map { toFun := (ϖ • ·), map_zero' := smul_zero _, map_add' := smul_add _ }
    Finite (S ⧸ piS.addSubgroupOf S) ∧ Nat.card (S ⧸ piS.addSubgroupOf S) = v₀.q ^ 4 := by
  classical
  let R := New.LocInt v₀
  let K := New.LocField v₀
  let ϖ : K := New.uniformizer v₀
  have hϖ_val : Valued.v ϖ = WithZero.exp (-1) := New.v_uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := fun h0 => by rw [h0, map_zero] at hϖ_val; exact absurd hϖ_val WithZero.exp_ne_zero.symm
  have hexp_zpow (a b : ℤ) : (WithZero.exp a) ^ b = WithZero.exp (b * a) := by
    change ((Multiplicative.ofAdd a : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ^ b = _
    rw [← WithZero.coe_zpow]
    change WithZero.exp (Multiplicative.toAdd ((Multiplicative.ofAdd a) ^ b)) = _
    rw [toAdd_zpow, zsmul_eq_mul]; rfl
  let S := (divMaxOrderSubring D v₀ hram).toAddSubgroup
  let smulPi : D.atFinPlace v₀ →+ D.atFinPlace v₀ :=
    { toFun := (ϖ • ·), map_zero' := smul_zero _, map_add' := smul_add _ }
  have hsmulPi_inj : Function.Injective smulPi := fun a b hab => by
    have := congrArg (ϖ⁻¹ • ·) hab
    simpa [smulPi, smul_smul, inv_mul_cancel₀ hϖ_ne] using this
  let piS : AddSubgroup (D.atFinPlace v₀) := S.map smulPi
  obtain ⟨M, hM⟩ := exists_bdd_divMaxOrderSubring D v₀ hram
  obtain ⟨N, hN⟩ := exists_open_divMaxOrderSubring D v₀ hram
  let L_box (k : ℤ) : AddSubgroup (D.atFinPlace v₀) :=
    { carrier := {u | ∀ i : Fin 4, Valued.v (quatCoord u i) ≤ WithZero.exp k}
      zero_mem' := fun i => by fin_cases i <;> simp [quatCoord]
      add_mem' := fun ha hb i => by
        rw [quatCoord_add]; exact (Valuation.map_add _ _ _).trans (max_le (ha i) (hb i))
      neg_mem' := fun {x} ha i => by
        have hneg : quatCoord (-x) i = -quatCoord x i := by fin_cases i <;> rfl
        rw [hneg, Valuation.map_neg]
        exact ha i }
  let L₁ := L_box (-(N : ℤ))
  let L₂ := L_box (M : ℤ)
  have hL₁_S : L₁ ≤ S := fun u hu => hN u hu
  have hS_L₂ : S ≤ L₂ := fun u hu => hM u hu
  have hpiS_piL₂ : piS ≤ L₂.map smulPi := AddSubgroup.map_mono hS_L₂
  have hpiS_S : piS ≤ S := by
    rintro _ ⟨u, hu, rfl⟩
    change Valued.v (quatNrd (ϖ • u)) ≤ 1
    rw [show ϖ • u = algebraMap K (D.atFinPlace v₀) ϖ * u from Algebra.smul_def _ _,
      map_mul, show quatNrd (algebraMap K (D.atFinPlace v₀) ϖ) = ϖ ^ 2 by
        rw [show algebraMap K (D.atFinPlace v₀) ϖ = ⟨ϖ, 0, 0, 0⟩ from rfl]; simp [quatNrd, sq],
      map_mul, map_pow, hϖ_val]
    exact mul_le_one' (pow_le_one₀ zero_le (WithZero.exp_le_exp.mpr (by omega))) hu
  have hpiL₂_eq : L₂.map smulPi = L_box ((M : ℤ) - 1) := by
    ext u
    constructor
    · rintro ⟨w, hw, rfl⟩ i
      change Valued.v (quatCoord (ϖ • w) i) ≤ WithZero.exp ((M : ℤ) - 1)
      rw [quatCoord_smul, map_mul, hϖ_val]
      calc WithZero.exp (-1) * Valued.v (quatCoord w i)
          ≤ WithZero.exp (-1) * WithZero.exp (M : ℤ) :=
            mul_le_mul_of_nonneg_left (hw i) zero_le
        _ = WithZero.exp ((M : ℤ) - 1) := by
            rw [← WithZero.exp_add]; exact congrArg WithZero.exp (by omega)
    · intro hu
      refine ⟨ϖ⁻¹ • u, fun i => ?_, by simp [smulPi, smul_smul, mul_inv_cancel₀ hϖ_ne]⟩
      rw [quatCoord_smul, map_mul, map_inv₀, hϖ_val]
      calc (WithZero.exp (-1))⁻¹ * Valued.v (quatCoord u i)
          ≤ WithZero.exp 1 * WithZero.exp ((M : ℤ) - 1) := by
            have hinv : (WithZero.exp (-1))⁻¹ = WithZero.exp 1 := rfl
            rw [hinv]
            exact mul_le_mul_of_nonneg_left (hu i) zero_le
        _ = WithZero.exp (M : ℤ) := by rw [← WithZero.exp_add]; congr 1; omega
  have hbox_equiv (k : ℤ) (n : ℕ) :
      (L_box k ⧸ (L_box (k - n)).addSubgroupOf (L_box k)) ≃ (Fin 4 → (R ⧸ locIntPowIdeal v₀ n)) := by
    let I_n := locIntPowIdeal v₀ n
    let eR : L_box k ≃+ (Fin 4 → R) :=
      { toFun := fun u i => ⟨quatCoord u.1 i * ϖ ^ k, New.mem_LocInt.mpr (by
          rw [map_mul, map_zpow₀, hϖ_val, hexp_zpow]
          calc Valued.v (quatCoord u.1 i) * WithZero.exp (k * -1)
              ≤ WithZero.exp k * WithZero.exp (k * -1) := mul_le_mul_of_nonneg_right (u.2 i) zero_le
            _ = 1 := by rw [← WithZero.exp_add]; simp)⟩
        invFun := fun f =>
          ⟨⟨ϖ ^ (-k) * (f 0 : K), ϖ ^ (-k) * (f 1 : K), ϖ ^ (-k) * (f 2 : K), ϖ ^ (-k) * (f 3 : K)⟩, fun i => by
            have hf : Valued.v (f i : K) ≤ 1 := New.mem_LocInt.mp (f i).property
            have hcoord : quatCoord (⟨ϖ ^ (-k) * (f 0 : K), ϖ ^ (-k) * (f 1 : K),
                ϖ ^ (-k) * (f 2 : K), ϖ ^ (-k) * (f 3 : K)⟩ : D.atFinPlace v₀) i = ϖ ^ (-k) * (f i : K) := by
              fin_cases i <;> rfl
            rw [hcoord, map_mul, map_zpow₀, hϖ_val, hexp_zpow, show -k * -1 = k from by ring]
            simpa [mul_one] using mul_le_mul_of_nonneg_left hf (zero_le : 0 ≤ WithZero.exp k)⟩
        left_inv := fun u => by
          have hz_eq : (ϖ ^ (-k)) * (ϖ ^ k) = 1 := by
            rw [← zpow_add₀ hϖ_ne, neg_add_cancel, zpow_zero]
          refine Subtype.ext (QuaternionAlgebra.ext ?_ ?_ ?_ ?_) <;>
            change ϖ ^ (-k) * (quatCoord u.1 _ * ϖ ^ k) = _ <;>
            rw [mul_comm (ϖ ^ (-k)), mul_assoc, mul_comm (ϖ ^ k), hz_eq, mul_one] <;> rfl
        right_inv := fun f => by
          refine funext fun i => Subtype.ext ?_
          have hz_eq : (ϖ ^ (-k)) * (ϖ ^ k) = 1 := by
            rw [← zpow_add₀ hϖ_ne, neg_add_cancel, zpow_zero]
          fin_cases i <;>
            change (ϖ ^ (-k) * (f _ : K)) * ϖ ^ k = (f _ : K) <;>
            · rw [mul_comm (ϖ ^ (-k)), mul_assoc, hz_eq, mul_one]; rfl
        map_add' := fun u v => by
          refine funext fun i => Subtype.ext ?_
          rw [Pi.add_apply, Subring.coe_add]
          change quatCoord (u + v).1 i * ϖ ^ k = quatCoord u.1 i * ϖ ^ k + quatCoord v.1 i * ϖ ^ k
          rw [AddSubgroup.coe_add, quatCoord_add, add_mul] }
    have heR_mem (u : L_box k) : u ∈ (L_box (k - n)).addSubgroupOf (L_box k) ↔ ∀ i, eR u i ∈ I_n := by
      simp only [AddSubgroup.mem_addSubgroupOf, L_box, I_n, locIntPowIdeal, AddSubgroup.mem_mk, eR]
      refine forall_congr' fun i => ?_
      change Valued.v (quatCoord u.1 i) ≤ WithZero.exp (k - n) ↔
        Valued.v (quatCoord u.1 i * ϖ ^ k) ≤ WithZero.exp (-(n : ℤ))
      rw [map_mul, map_zpow₀, hϖ_val, hexp_zpow]
      have hk_eq : WithZero.exp (k - (n : ℤ)) * WithZero.exp (k * -1) = WithZero.exp (-(n : ℤ)) := by
        rw [← WithZero.exp_add]; exact congrArg WithZero.exp (by ring)
      have hk_pos : (0 : WithZero (Multiplicative ℤ)) < WithZero.exp (k * -1) := by simp
      rw [← hk_eq]
      exact (mul_le_mul_iff_left₀ hk_pos).symm
    let qmap : (L_box k ⧸ (L_box (k - n)).addSubgroupOf (L_box k)) → (Fin 4 → (R ⧸ I_n)) :=
      fun q => Quotient.liftOn' q (fun u i => QuotientAddGroup.mk (eR u i)) (fun a b h => by
        funext i
        have hab := QuotientAddGroup.leftRel_apply.mp h
        rw [QuotientAddGroup.eq]
        have hmem := (heR_mem (-a + b)).mp hab i
        rwa [map_add, map_neg] at hmem)
    refine Equiv.ofBijective qmap ⟨?_, ?_⟩
    · intro q₁ q₂ hq
      induction q₁ using QuotientAddGroup.induction_on with | _ a =>
      induction q₂ using QuotientAddGroup.induction_on with | _ b =>
      rw [QuotientAddGroup.eq, heR_mem, map_add, map_neg]
      intro i
      exact QuotientAddGroup.eq.mp (congrFun hq i)
    · intro g
      let f : Fin 4 → R := fun i => (g i).out
      refine ⟨QuotientAddGroup.mk (eR.symm f), ?_⟩
      funext i
      change QuotientAddGroup.mk (eR (eR.symm f) i) = g i
      rw [eR.apply_symm_apply]
      exact Quotient.out_eq' (g i)
  obtain ⟨hfin_box_1, hcard_box_1⟩ := card_fin_locInt_mod_pi_pow v₀ 1
  obtain ⟨hfin_box_MN, hcard_box_MN⟩ := card_fin_locInt_mod_pi_pow v₀ (M + N + 1)
  have heqv_L2_piL2 := hbox_equiv (M : ℤ) 1
  have _ : Finite (L₂ ⧸ (L₂.map smulPi).addSubgroupOf L₂) := by
    rw [hpiL₂_eq]
    exact Finite.of_equiv _ heqv_L2_piL2.symm
  have hcard_L2_piL2 : Nat.card (L₂ ⧸ (L₂.map smulPi).addSubgroupOf L₂) = v₀.q ^ 4 := by
    rw [show (M : ℤ) - 1 = (M : ℤ) - ((1 : ℕ) : ℤ) from rfl] at hpiL₂_eq
    rw [hpiL₂_eq, Nat.card_congr heqv_L2_piL2, Nat.card_pi, Finset.prod_const, Finset.card_fin,
      hcard_box_1, pow_one]
  have heqv_L2_L1 := hbox_equiv (M : ℤ) (M + N + 1)
  have hpiS_ge_box : L_box ((M : ℤ) - ((M + N + 1 : ℕ) : ℤ)) ≤ piS := by
    intro u hu
    refine ⟨ϖ⁻¹ • u, hL₁_S fun i => ?_, by simp [smulPi, smul_smul, mul_inv_cancel₀ hϖ_ne]⟩
    rw [quatCoord_smul, map_mul, map_inv₀, hϖ_val]
    have hinv : (WithZero.exp (-1))⁻¹ = WithZero.exp 1 := rfl
    rw [hinv]
    calc WithZero.exp 1 * Valued.v (quatCoord u i)
        ≤ WithZero.exp 1 * WithZero.exp ((M : ℤ) - ((M + N + 1 : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_left (hu i) zero_le
      _ = WithZero.exp ((M : ℤ) - ((M + N + 1 : ℕ) : ℤ) + 1) := by rw [← WithZero.exp_add]; congr 1; omega
      _ ≤ WithZero.exp (-(N : ℤ)) := WithZero.exp_le_exp.mpr (by omega)
  have _ : Finite (L₂ ⧸ (L_box ((M : ℤ) - ((M + N + 1 : ℕ) : ℤ))).addSubgroupOf L₂) :=
    Finite.of_equiv _ heqv_L2_L1.symm
  have hpiS_L₂ : piS ≤ L₂ := hpiS_S.trans hS_L₂
  have heqv_L2_piS_via_box := addSubgroup_quotient_equiv_prod _ piS L₂ hpiS_ge_box hpiS_L₂
  have _ : Finite (L₂ ⧸ piS.addSubgroupOf L₂) :=
    @Finite.of_injective (L₂ ⧸ piS.addSubgroupOf L₂)
      (L₂ ⧸ (L_box ((M : ℤ) - ((M + N + 1 : ℕ) : ℤ))).addSubgroupOf L₂) _
      (fun y => heqv_L2_piS_via_box.symm (0, y)) (fun a b hab =>
        (Prod.ext_iff.mp (heqv_L2_piS_via_box.symm.injective hab)).2)
  have heqv_1 := addSubgroup_quotient_equiv_prod piS S L₂ hpiS_S hS_L₂
  have heqv_2 := addSubgroup_quotient_equiv_prod piS (L₂.map smulPi) L₂ hpiS_piL₂
    (by rw [hpiL₂_eq]; intro u hu i; exact (hu i).trans (WithZero.exp_le_exp.mpr (by omega)))
  have heqv_pi : (L₂ ⧸ S.addSubgroupOf L₂) ≃ ((L₂.map smulPi) ⧸ piS.addSubgroupOf (L₂.map smulPi)) := by
    let f : L₂ →+ (L₂.map smulPi) :=
      { toFun := fun u => ⟨smulPi u.1, AddSubgroup.mem_map_of_mem _ u.2⟩
        map_zero' := Subtype.ext smulPi.map_zero
        map_add' := fun a b => Subtype.ext (smulPi.map_add a.1 b.1) }
    have hf_bij : Function.Bijective f := ⟨fun a b h => Subtype.ext (hsmulPi_inj (congrArg Subtype.val h)),
      fun ⟨y, x, hx, hxy⟩ => ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
    let e := AddEquiv.ofBijective f hf_bij
    refine (QuotientAddGroup.congr (S.addSubgroupOf L₂) (piS.addSubgroupOf (L₂.map smulPi)) e ?_).toEquiv
    ext ⟨x, hx⟩
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf]
    constructor
    · rintro ⟨⟨y, hy⟩, hyS, hyx⟩
      exact ⟨y, hyS, Subtype.ext_iff.mp hyx⟩
    · rintro ⟨y, hyS, hyx⟩
      exact ⟨⟨y, hS_L₂ hyS⟩, hyS, Subtype.ext hyx⟩
  have hfin_S_piS : Finite (S ⧸ piS.addSubgroupOf S) := by
    refine Finite.of_injective (fun x : S ⧸ piS.addSubgroupOf S => heqv_1.symm (x, 0)) ?_
    intro a b hab
    exact (Prod.ext_iff.mp (heqv_1.symm.injective hab)).1
  have hfin_L2_S : Finite (L₂ ⧸ S.addSubgroupOf L₂) := by
    refine Finite.of_injective (fun y : L₂ ⧸ S.addSubgroupOf L₂ => heqv_1.symm (0, y)) ?_
    intro a b hab
    exact (Prod.ext_iff.mp (heqv_1.symm.injective hab)).2
  have hfin_piL2_piS : Finite ((L₂.map smulPi) ⧸ piS.addSubgroupOf (L₂.map smulPi)) :=
    Finite.of_equiv _ heqv_pi
  refine ⟨hfin_S_piS, ?_⟩
  have hprod1 : Nat.card (L₂ ⧸ piS.addSubgroupOf L₂) =
      Nat.card (S ⧸ piS.addSubgroupOf S) * Nat.card (L₂ ⧸ S.addSubgroupOf L₂) := by
    rw [Nat.card_congr heqv_1, Nat.card_prod]
  have hprod2 : Nat.card (L₂ ⧸ piS.addSubgroupOf L₂) =
      Nat.card ((L₂.map smulPi) ⧸ piS.addSubgroupOf (L₂.map smulPi)) *
        Nat.card (L₂ ⧸ (L₂.map smulPi).addSubgroupOf L₂) := by
    rw [Nat.card_congr heqv_2, Nat.card_prod]
  have hcard_eq : Nat.card (L₂ ⧸ S.addSubgroupOf L₂) =
      Nat.card ((L₂.map smulPi) ⧸ piS.addSubgroupOf (L₂.map smulPi)) := Nat.card_congr heqv_pi
  have hpos : 0 < Nat.card (L₂ ⧸ S.addSubgroupOf L₂) := Nat.card_pos
  have hmul : Nat.card (S ⧸ piS.addSubgroupOf S) * Nat.card (L₂ ⧸ S.addSubgroupOf L₂) =
      v₀.q ^ 4 * Nat.card (L₂ ⧸ S.addSubgroupOf L₂) := by
    rw [← hprod1, hprod2, ← hcard_eq, hcard_L2_piL2, mul_comm]
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

omit [NumberField.IsTotallyReal F] in
def maxIdealDiv (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) : AddSubgroup (divMaxOrderSubring D v₀ hram) where
  carrier := {x | Valued.v (quatNrd x.1) < 1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change Valued.v (quatNrd (x.1 + y.1)) < 1
    rw [quatNrd_add]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ((Valuation.map_add _ _ _).trans_lt (max_lt hx hy)) ?_)
    refine quatNrd_lt_one_imp_quatTrd_lt_one D v₀ hram ?_
    rw [map_mul, quatNrd_star, map_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (LT.lt.le hy) zero_le |>.trans (by rw [mul_one])) hx
  neg_mem' {x} hx := by simpa [quatNrd] using hx

omit [NumberField.IsTotallyReal F] in
abbrev DivResField (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) : Type _ :=
  (divMaxOrderSubring D v₀ hram) ⧸ (maxIdealDiv D v₀ hram)

omit [NumberField.IsTotallyReal F] in
lemma divMaxOrder_mul_maxIdeal_left (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) (x y : divMaxOrderSubring D v₀ hram)
    (hy : y ∈ maxIdealDiv D v₀ hram) : x * y ∈ maxIdealDiv D v₀ hram := by
  change Valued.v (quatNrd (x.1 * y.1)) < 1
  rw [map_mul, map_mul]
  calc Valued.v (quatNrd x.1) * Valued.v (quatNrd y.1)
      ≤ 1 * Valued.v (quatNrd y.1) := mul_le_mul_of_nonneg_right x.2 zero_le
    _ = Valued.v (quatNrd y.1) := one_mul _
    _ < 1 := hy

omit [NumberField.IsTotallyReal F] in
lemma divMaxOrder_mul_maxIdeal_right (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) (x y : divMaxOrderSubring D v₀ hram)
    (hx : x ∈ maxIdealDiv D v₀ hram) : x * y ∈ maxIdealDiv D v₀ hram := by
  change Valued.v (quatNrd (x.1 * y.1)) < 1
  rw [map_mul, map_mul]
  calc Valued.v (quatNrd x.1) * Valued.v (quatNrd y.1)
      ≤ Valued.v (quatNrd x.1) * 1 := mul_le_mul_of_nonneg_left y.2 zero_le
    _ = Valued.v (quatNrd x.1) := mul_one _
    _ < 1 := hx

omit [NumberField.IsTotallyReal F] in
noncomputable instance instRingDivResField (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) : Ring (DivResField D v₀ hram) :=
  let M := maxIdealDiv D v₀ hram
  let mulFn : DivResField D v₀ hram → DivResField D v₀ hram → DivResField D v₀ hram :=
    Quotient.lift₂ (fun a b => QuotientAddGroup.mk (a * b)) (fun a₁ b₁ a₂ b₂ ha hb => by
      have ha' : -a₁ + a₂ ∈ M := QuotientAddGroup.leftRel_apply.mp ha
      have hb' : -b₁ + b₂ ∈ M := QuotientAddGroup.leftRel_apply.mp hb
      rw [QuotientAddGroup.eq]
      have hdecomp : -(a₁ * b₁) + a₂ * b₂ = (-a₁ + a₂) * b₁ + a₂ * (-b₁ + b₂) := by noncomm_ring
      rw [hdecomp]
      exact M.add_mem (divMaxOrder_mul_maxIdeal_right D v₀ hram _ _ ha')
        (divMaxOrder_mul_maxIdeal_left D v₀ hram _ _ hb'))
  { one := QuotientAddGroup.mk 1
    mul := mulFn
    mul_assoc := fun a b c => by
      induction a using QuotientAddGroup.induction_on with | _ a =>
      induction b using QuotientAddGroup.induction_on with | _ b =>
      induction c using QuotientAddGroup.induction_on with | _ c =>
      exact congrArg QuotientAddGroup.mk (mul_assoc a b c)
    one_mul := fun a => by
      induction a using QuotientAddGroup.induction_on with | _ a =>
      exact congrArg QuotientAddGroup.mk (one_mul a)
    mul_one := fun a => by
      induction a using QuotientAddGroup.induction_on with | _ a =>
      exact congrArg QuotientAddGroup.mk (mul_one a)
    left_distrib := fun a b c => by
      induction a using QuotientAddGroup.induction_on with | _ a =>
      induction b using QuotientAddGroup.induction_on with | _ b =>
      induction c using QuotientAddGroup.induction_on with | _ c =>
      exact congrArg QuotientAddGroup.mk (left_distrib a b c)
    right_distrib := fun a b c => by
      induction a using QuotientAddGroup.induction_on with | _ a =>
      induction b using QuotientAddGroup.induction_on with | _ b =>
      induction c using QuotientAddGroup.induction_on with | _ c =>
      exact congrArg QuotientAddGroup.mk (right_distrib a b c)
    zero_mul := fun a => by
      induction a using QuotientAddGroup.induction_on with | _ a =>
      exact congrArg QuotientAddGroup.mk (zero_mul a)
    mul_zero := fun a => by
      induction a using QuotientAddGroup.induction_on with | _ a =>
      exact congrArg QuotientAddGroup.mk (mul_zero a) }

omit [NumberField.IsTotallyReal F] in
lemma instDivResField_nontrivial_domain (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) :
    Nontrivial (DivResField D v₀ hram) ∧ IsDomain (DivResField D v₀ hram) := by
  have hnt : Nontrivial (DivResField D v₀ hram) := by
    refine ⟨⟨QuotientAddGroup.mk 1, 0, fun h => ?_⟩⟩
    have hmem : (1 : divMaxOrderSubring D v₀ hram) ∈ maxIdealDiv D v₀ hram := by
      simpa using QuotientAddGroup.eq_zero_iff (1 : divMaxOrderSubring D v₀ hram) |>.mp h
    change Valued.v (quatNrd (1 : D.atFinPlace v₀)) < 1 at hmem
    simp at hmem
  have hnd : NoZeroDivisors (DivResField D v₀ hram) := ⟨fun {a b} hab => by
    induction a using QuotientAddGroup.induction_on with | _ a =>
    induction b using QuotientAddGroup.induction_on with | _ b =>
    change QuotientAddGroup.mk (a * b) = 0 at hab
    rw [QuotientAddGroup.eq_zero_iff] at hab
    change Valued.v (quatNrd (a.1 * b.1)) < 1 at hab
    rw [map_mul, map_mul] at hab
    rcases lt_or_ge (Valued.v (quatNrd a.1)) 1 with ha | ha
    · left; exact QuotientAddGroup.eq_zero_iff a |>.mpr ha
    · have ha1 : Valued.v (quatNrd a.1) = 1 := le_antisymm a.2 ha
      rw [ha1, one_mul] at hab
      right; exact QuotientAddGroup.eq_zero_iff b |>.mpr hab⟩
  exact ⟨hnt, NoZeroDivisors.to_isDomain _⟩

omit [NumberField.IsTotallyReal F] in
def divResQuotRingHom (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) :
    divMaxOrderSubring D v₀ hram →+* DivResField D v₀ hram where
  toFun := QuotientAddGroup.mk
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end DivMaxOrder

end Lib.HilbertGalois.LCO
