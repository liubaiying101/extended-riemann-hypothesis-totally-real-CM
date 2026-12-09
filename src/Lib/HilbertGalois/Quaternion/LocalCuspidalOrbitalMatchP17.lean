module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP16
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP13
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section DivMaxOrder

omit [NumberField.IsTotallyReal F] in
def resToDivResRingHom (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) :
    New.ResField v₀ →+* DivResField D v₀ hram :=
  let liftFn (r : New.LocInt v₀) : divMaxOrderSubring D v₀ hram :=
    ⟨algebraMap (New.LocField v₀) (D.atFinPlace v₀) (r : New.LocField v₀), by
      change Valued.v (quatNrd (algebraMap (New.LocField v₀) (D.atFinPlace v₀) (r : New.LocField v₀))) ≤ 1
      rw [show quatNrd (algebraMap (New.LocField v₀) (D.atFinPlace v₀) (r : New.LocField v₀)) =
        (r : New.LocField v₀) ^ 2 by
          rw [show algebraMap (New.LocField v₀) (D.atFinPlace v₀) (r : New.LocField v₀) =
            ⟨(r : New.LocField v₀), 0, 0, 0⟩ from rfl]; simp [quatNrd, sq], map_pow]
      exact pow_le_one₀ zero_le (New.mem_LocInt.mp r.property)⟩
  let g : New.LocInt v₀ →+* DivResField D v₀ hram :=
    { toFun := fun r => divResQuotRingHom D v₀ hram (liftFn r)
      map_one' := congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext (map_one _))
      map_mul' := fun a b => congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext (by
        change algebraMap (New.LocField v₀) (D.atFinPlace v₀) ((a : New.LocField v₀) * (b : New.LocField v₀)) =
          algebraMap _ _ (a : New.LocField v₀) * algebraMap _ _ (b : New.LocField v₀)
        exact map_mul _ _ _))
      map_zero' := congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext (map_zero _))
      map_add' := fun a b => congrArg (divResQuotRingHom D v₀ hram) (Subtype.ext (by
        change algebraMap (New.LocField v₀) (D.atFinPlace v₀) ((a : New.LocField v₀) + (b : New.LocField v₀)) =
          algebraMap _ _ (a : New.LocField v₀) + algebraMap _ _ (b : New.LocField v₀)
        exact map_add _ _ _)) }
  Ideal.Quotient.lift (IsLocalRing.maximalIdeal (New.LocInt v₀)) g (fun r hr => by
    change QuotientAddGroup.mk (liftFn r) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    change Valued.v (quatNrd (algebraMap (New.LocField v₀) (D.atFinPlace v₀) (r : New.LocField v₀))) < 1
    rw [show quatNrd (algebraMap (New.LocField v₀) (D.atFinPlace v₀) (r : New.LocField v₀)) =
      (r : New.LocField v₀) ^ 2 by
        rw [show algebraMap (New.LocField v₀) (D.atFinPlace v₀) (r : New.LocField v₀) =
          ⟨(r : New.LocField v₀), 0, 0, 0⟩ from rfl]; simp [quatNrd, sq], map_pow]
    have hres0 : IsLocalRing.residue (New.LocInt v₀) r = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hr
    have hlt : Valued.v (r : New.LocField v₀) < 1 :=
      (locInt_residue_eq_zero_iff v₀ r).mp hres0
    rw [sq]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hlt.le) hlt)

omit [NumberField.IsTotallyReal F] in
lemma resToDivResRingHom_residue (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) (r : New.LocInt v₀) (hr : algebraMap (New.LocField v₀) (D.atFinPlace v₀) (r : New.LocField v₀) ∈ divMaxOrderSubring D v₀ hram) :
    resToDivResRingHom D v₀ hram (IsLocalRing.residue (New.LocInt v₀) r) =
      divResQuotRingHom D v₀ hram ⟨algebraMap (New.LocField v₀) (D.atFinPlace v₀) (r : New.LocField v₀), hr⟩ :=
  Ideal.Quotient.lift_mk (IsLocalRing.maximalIdeal (New.LocInt v₀)) _ _

omit [NumberField.IsTotallyReal F] in
lemma exists_div_uniformizer_and_res_field (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) :
    ∃ (varpiD : D.atFinPlace v₀),
      Valued.v (quatNrd varpiD) = WithZero.exp (-1) ∧
      Finite (DivResField D v₀ hram) ∧
      Nat.card (DivResField D v₀ hram) = v₀.q ^ 2 := by
  classical
  let R := New.LocInt v₀
  let K := New.LocField v₀
  let k := New.ResField v₀
  let S := divMaxOrderSubring D v₀ hram
  let M := maxIdealDiv D v₀ hram
  let k_D := DivResField D v₀ hram
  let ϖ : K := New.uniformizer v₀
  have hϖ_val : Valued.v ϖ = WithZero.exp (-1) := New.v_uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := fun h0 => by rw [h0, map_zero] at hϖ_val; exact absurd hϖ_val WithZero.exp_ne_zero.symm
  let piS : AddSubgroup (D.atFinPlace v₀) :=
    S.toAddSubgroup.map { toFun := (ϖ • ·), map_zero' := smul_zero _, map_add' := smul_add _ }
  have hpiS_le_M : piS.addSubgroupOf S.toAddSubgroup ≤ M := by
    rintro ⟨x_val, hxS⟩ hmem
    obtain ⟨u, hu, hu_eq⟩ := hmem
    have hx_eq : x_val = ϖ • u := hu_eq.symm
    change Valued.v (quatNrd x_val) < 1
    rw [hx_eq, show ϖ • u = algebraMap K (D.atFinPlace v₀) ϖ * u from Algebra.smul_def _ _,
      map_mul, show quatNrd (algebraMap K (D.atFinPlace v₀) ϖ) = ϖ ^ 2 by
        rw [show algebraMap K (D.atFinPlace v₀) ϖ = ⟨ϖ, 0, 0, 0⟩ from rfl]; simp [quatNrd, sq],
      map_mul, map_pow, hϖ_val]
    have hlt : WithZero.exp (-1) ^ 2 < 1 := by
      rw [sq, ← WithZero.exp_add]; exact WithZero.exp_lt_exp.mpr (by omega)
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hu) hlt
  obtain ⟨hfin_S_piS, hcard_S_piS⟩ := card_divMaxOrder_mod_pi D v₀ hram
  have heqv_top_piS : (S.toAddSubgroup ⧸ piS.addSubgroupOf S.toAddSubgroup) ≃
      (↥(⊤ : AddSubgroup ↥S) ⧸ (piS.addSubgroupOf S.toAddSubgroup).addSubgroupOf ⊤) :=
    (QuotientAddGroup.congr ((piS.addSubgroupOf S.toAddSubgroup).addSubgroupOf ⊤)
      (piS.addSubgroupOf S.toAddSubgroup) (AddSubgroup.topEquiv (G := ↥S))
      (by ext x; simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf]
          exact ⟨fun ⟨a, ha, hae⟩ => hae ▸ ha, fun hx => ⟨⟨x, trivial⟩, hx, rfl⟩⟩)).symm.toEquiv
  have heqv_top_M : (↥(⊤ : AddSubgroup ↥S) ⧸ M.addSubgroupOf ⊤) ≃ k_D :=
    (QuotientAddGroup.congr (M.addSubgroupOf ⊤) M
      (AddSubgroup.topEquiv (G := ↥S))
      (by ext x; simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf]
          exact ⟨fun ⟨a, ha, hae⟩ => hae ▸ ha, fun hx => ⟨⟨x, trivial⟩, hx, rfl⟩⟩)).toEquiv
  have _ : Finite (↥(⊤ : AddSubgroup ↥S) ⧸ (piS.addSubgroupOf S.toAddSubgroup).addSubgroupOf ⊤) :=
    Finite.of_equiv _ heqv_top_piS
  have heqv_quot := addSubgroup_quotient_equiv_prod (piS.addSubgroupOf S.toAddSubgroup) M ⊤
    hpiS_le_M le_top
  have hfin_kD : Finite k_D := by
    refine Finite.of_injective (fun y : k_D => heqv_quot.symm (0, heqv_top_M.symm y)) ?_
    intro a b hab
    exact heqv_top_M.symm.injective ((Prod.ext_iff.mp (heqv_quot.symm.injective hab)).2)
  have _ : Fintype k_D := Fintype.ofFinite k_D
  obtain ⟨hnt, hdom⟩ := instDivResField_nontrivial_domain D v₀ hram
  let _ : DivisionRing k_D := Fintype.divisionRingOfIsDomain k_D
  let _ : Field k_D := Finite.divisionRing_to_field k_D
  let ι : k →+* k_D := resToDivResRingHom D v₀ hram
  let _ : Algebra k k_D := RingHom.toAlgebra ι
  have _ : Finite k := New.instFiniteResField v₀
  have _ : Fintype k := Fintype.ofFinite k
  have hkD_card_le : Nat.card k_D ≤ v₀.q ^ 2 := by
    obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := k_Dˣ)
    let red := divResQuotRingHom D v₀ hram
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (u : k_D)
    have htr_mem : quatTrd z.1 ∈ R := New.mem_LocInt.mpr (quatNrd_le_one_imp_quatTrd_le_one D v₀ hram z.2)
    have hnrd_mem : quatNrd z.1 ∈ R := New.mem_LocInt.mpr z.2
    let a_bar : k := IsLocalRing.residue R ⟨quatTrd z.1, htr_mem⟩
    let b_bar : k := IsLocalRing.residue R ⟨quatNrd z.1, hnrd_mem⟩
    have hu_quad : (u : k_D) ^ 2 = ι a_bar * (u : k_D) - ι b_bar := by
      have hz_eq := quat_sq_sub_trd_add_nrd D v₀ z.1
      have haS : algebraMap K (D.atFinPlace v₀) (quatTrd z.1) ∈ S := by
        change Valued.v (quatNrd (algebraMap K (D.atFinPlace v₀) (quatTrd z.1))) ≤ 1
        rw [show quatNrd (algebraMap K (D.atFinPlace v₀) (quatTrd z.1)) = quatTrd z.1 ^ 2 by
          rw [show algebraMap K (D.atFinPlace v₀) (quatTrd z.1) = ⟨quatTrd z.1, 0, 0, 0⟩ from rfl]
          simp [quatNrd, sq], map_pow]
        exact pow_le_one₀ zero_le htr_mem
      have hbS : algebraMap K (D.atFinPlace v₀) (quatNrd z.1) ∈ S := by
        change Valued.v (quatNrd (algebraMap K (D.atFinPlace v₀) (quatNrd z.1))) ≤ 1
        rw [show quatNrd (algebraMap K (D.atFinPlace v₀) (quatNrd z.1)) = quatNrd z.1 ^ 2 by
          rw [show algebraMap K (D.atFinPlace v₀) (quatNrd z.1) = ⟨quatNrd z.1, 0, 0, 0⟩ from rfl]
          simp [quatNrd, sq], map_pow]
        exact pow_le_one₀ zero_le hnrd_mem
      have hz_in_S : z ^ 2 - ⟨algebraMap K (D.atFinPlace v₀) (quatTrd z.1), haS⟩ * z +
          ⟨algebraMap K (D.atFinPlace v₀) (quatNrd z.1), hbS⟩ = 0 := Subtype.ext hz_eq
      have hred0 := congrArg red hz_in_S
      rw [map_add, map_sub, map_pow, map_mul, map_zero] at hred0
      have h1 : ι a_bar = red ⟨algebraMap K (D.atFinPlace v₀) (quatTrd z.1), haS⟩ :=
        resToDivResRingHom_residue D v₀ hram ⟨quatTrd z.1, htr_mem⟩ haS
      have h2 : ι b_bar = red ⟨algebraMap K (D.atFinPlace v₀) (quatNrd z.1), hbS⟩ :=
        resToDivResRingHom_residue D v₀ hram ⟨quatNrd z.1, hnrd_mem⟩ hbS
      change red z = (u : k_D) at hz
      rw [hz, ← h1, ← h2] at hred0
      linear_combination hred0
    let V : Submodule k k_D := Submodule.span k {1, (u : k_D)}
    have hV_top : V = ⊤ := by
      rw [eq_top_iff]; intro x _
      by_cases hx0 : x = 0
      · subst hx0; exact V.zero_mem
      · let ux : k_Dˣ := Units.mk0 x hx0
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hu ux)
        obtain ⟨m, hm⟩ : ∃ m : ℕ, u ^ m = ux := by
          let d := orderOf u
          have hd_pos : 0 < d := orderOf_pos u
          let r := (n % (d : ℤ)).toNat
          have hr_eq : (r : ℤ) = n % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))
          refine ⟨r, ?_⟩
          rw [← zpow_natCast u r, hr_eq, zpow_mod_orderOf, hn]
        have hx_eq : x = (u : k_D) ^ m := (congrArg Units.val hm).symm
        rw [hx_eq]
        clear ux hn hx0 hx_eq hm
        have hm_mem : ∀ k_pow : ℕ, (u : k_D) ^ k_pow ∈ V := by
          intro k_pow
          induction k_pow with
          | zero => rw [pow_zero]; exact Submodule.subset_span (by simp)
          | succ k_pow ih =>
            have h1V : (1 : k_D) ∈ V := Submodule.subset_span (by simp)
            have huV : (u : k_D) ∈ V := Submodule.subset_span (by simp)
            have hstep : ∀ w ∈ V, (u : k_D) * w ∈ V := by
              intro w hw
              refine Submodule.span_induction (fun y hy => ?_) (by simp)
                (fun a b _ _ ha hb => by rw [mul_add]; exact V.add_mem ha hb)
                (fun c a _ ha => by
                  change (u : k_D) * (ι c * a) ∈ V
                  rw [← mul_assoc, mul_comm (u : k_D) (ι c), mul_assoc]
                  exact V.smul_mem c ha) hw
              rcases hy with rfl | rfl
              · simpa using huV
              · rw [← sq, hu_quad]
                have hb1 : ι b_bar = b_bar • (1 : k_D) := by
                  change algebraMap k k_D b_bar = b_bar • (1 : k_D)
                  rw [Algebra.smul_def, mul_one]
                exact V.sub_mem (V.smul_mem a_bar huV) (hb1 ▸ V.smul_mem b_bar h1V)
            rw [pow_succ']
            exact hstep _ ih
        exact hm_mem m
    let surjFn : k × k → k_D := fun p => p.1 • 1 + p.2 • (u : k_D)
    have hsurj : Function.Surjective surjFn := by
      intro x
      have hxV : x ∈ V := hV_top ▸ Submodule.mem_top
      rw [Submodule.mem_span_pair] at hxV
      obtain ⟨a, b, hab⟩ := hxV
      exact ⟨(a, b), hab⟩
    calc Nat.card k_D ≤ Nat.card (k × k) := Nat.card_le_card_of_surjective surjFn hsurj
      _ = Nat.card k * Nat.card k := Nat.card_prod k k
      _ = v₀.q ^ 2 := by rw [New.card_ResField v₀, sq]
  have hM_ne_piS : M ≠ piS.addSubgroupOf S.toAddSubgroup := by
    intro heq
    have hcard_eq : Nat.card k_D = Nat.card (S.toAddSubgroup ⧸ piS.addSubgroupOf S.toAddSubgroup) :=
      Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq heq)
    rw [hcard_S_piS] at hcard_eq
    have hq2_lt : v₀.q ^ 2 < v₀.q ^ 4 := by
      have hq : 1 < v₀.q := v₀.one_lt_q
      nlinarith [pow_pos (by omega : 0 < v₀.q) 2]
    omega
  have hpi_ex : ∃ pi₀ : S, pi₀ ∈ M ∧ pi₀ ∉ piS.addSubgroupOf S.toAddSubgroup := by
    by_contra! hsub
    exact hM_ne_piS (le_antisymm hsub hpiS_le_M)
  obtain ⟨pi₀, hPi_M, hPi_npiS⟩ := hpi_ex
  let varpiD : D.atFinPlace v₀ := pi₀.1
  have hPi_nrd_lt : Valued.v (quatNrd varpiD) < 1 := hPi_M
  have hPi_nrd_gt : WithZero.exp (-2 : ℤ) < Valued.v (quatNrd varpiD) := by
    by_contra! hle
    apply hPi_npiS
    change varpiD ∈ piS
    refine ⟨ϖ⁻¹ • varpiD, ?_, by simp [smul_smul, mul_inv_cancel₀ hϖ_ne]⟩
    change Valued.v (quatNrd (ϖ⁻¹ • varpiD)) ≤ 1
    rw [show ϖ⁻¹ • varpiD = algebraMap K (D.atFinPlace v₀) ϖ⁻¹ * varpiD from Algebra.smul_def _ _,
      map_mul, show quatNrd (algebraMap K (D.atFinPlace v₀) ϖ⁻¹) = ϖ⁻¹ ^ 2 by
        rw [show algebraMap K (D.atFinPlace v₀) ϖ⁻¹ = ⟨ϖ⁻¹, 0, 0, 0⟩ from rfl]; simp [quatNrd, sq],
      map_mul, map_pow, map_inv₀, hϖ_val]
    have hinv2 : ((WithZero.exp (-1) : WithZero (Multiplicative ℤ))⁻¹) ^ 2 = WithZero.exp 2 := by
      change (WithZero.exp 1) ^ 2 = WithZero.exp 2
      rw [sq, ← WithZero.exp_add]; rfl
    rw [hinv2]
    calc WithZero.exp 2 * Valued.v (quatNrd varpiD)
        ≤ WithZero.exp 2 * WithZero.exp (-2 : ℤ) := mul_le_mul_of_nonneg_left hle zero_le
      _ = 1 := by rw [← WithZero.exp_add]; simp
  have hPi_nrd_ne : quatNrd varpiD ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hPi_nrd_gt
    exact absurd hPi_nrd_gt (by simp)
  have hPi_nrd_eq : Valued.v (quatNrd varpiD) = WithZero.exp (-1) := by
    obtain ⟨t, ht⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hPi_nrd_ne)
    rw [← ht, show (t : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd t) from rfl] at hPi_nrd_lt hPi_nrd_gt ⊢
    have hgt2 : (-2 : ℤ) < Multiplicative.toAdd t := WithZero.exp_lt_exp.mp hPi_nrd_gt
    have hlt0 : Multiplicative.toAdd t < 0 := by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hPi_nrd_lt
      exact hPi_nrd_lt
    exact congrArg WithZero.exp (show Multiplicative.toAdd t = -1 by omega)
  have hPi_unit : IsUnit varpiD := by
    obtain ⟨h1, h2⟩ := quat_mul_inv_of_nrd_ne_zero D v₀ hPi_nrd_ne
    exact ⟨⟨varpiD, (quatNrd varpiD)⁻¹ • star varpiD, h1, h2⟩, rfl⟩
  let piInv : D.atFinPlace v₀ := hPi_unit.unit.inv
  have hPi_inv_mul : piInv * varpiD = 1 := hPi_unit.unit.inv_val
  have hPi_mul_inv : varpiD * piInv = 1 := hPi_unit.unit.val_inv
  have hPiinv_nrd : Valued.v (quatNrd piInv) = WithZero.exp 1 := by
    have h1 : quatNrd piInv * quatNrd varpiD = 1 := by rw [← map_mul, hPi_inv_mul, map_one]
    have h2 : Valued.v (quatNrd piInv) * Valued.v (quatNrd varpiD) = 1 := by
      rw [← map_mul, h1, map_one]
    rw [hPi_nrd_eq] at h2
    calc Valued.v (quatNrd piInv) = Valued.v (quatNrd piInv) * (WithZero.exp (-1) * WithZero.exp 1) := by
          rw [← WithZero.exp_add]; simp
      _ = (Valued.v (quatNrd piInv) * WithZero.exp (-1)) * WithZero.exp 1 := by rw [mul_assoc]
      _ = WithZero.exp 1 := by rw [h2, one_mul]
  have h_ord_le (u : D.atFinPlace v₀) (hu : Valued.v (quatNrd u) < 1) :
      Valued.v (quatNrd u) ≤ WithZero.exp (-1) := by
    by_cases hu0 : quatNrd u = 0
    · simp [hu0]
    · obtain ⟨t, ht⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hu0)
      rw [← ht] at hu ⊢
      have ht0 : Multiplicative.toAdd t < 0 := by
        have hu' : WithZero.exp (Multiplicative.toAdd t) < WithZero.exp 0 := hu
        exact WithZero.exp_lt_exp.mp hu'
      exact WithZero.exp_le_exp.mpr (show Multiplicative.toAdd t ≤ -1 by omega)
  let mulPi : S.toAddSubgroup →+ M :=
    { toFun := fun x => ⟨⟨varpiD * x.1, S.mul_mem pi₀.2 x.2⟩, by
        change Valued.v (quatNrd (varpiD * x.1)) < 1
        rw [map_mul, map_mul, hPi_nrd_eq]
        exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le x.2) (WithZero.exp_lt_exp.mpr (by omega))⟩
      map_zero' := Subtype.ext (Subtype.ext (mul_zero _))
      map_add' := fun a b => Subtype.ext (Subtype.ext (mul_add _ _ _)) }
  have hmulPi_bij : Function.Bijective mulPi := by
    constructor
    · intro a b hab
      have hab' : varpiD * a.1 = varpiD * b.1 := congrArg (fun t => t.1.1) hab
      have := congrArg (piInv * ·) hab'
      simp only [← mul_assoc, hPi_inv_mul, one_mul] at this
      exact Subtype.ext this
    · intro y
      have hy_mem : piInv * y.1.1 ∈ S := by
        change Valued.v (quatNrd (piInv * y.1.1)) ≤ 1
        rw [map_mul, map_mul, hPiinv_nrd]
        calc WithZero.exp 1 * Valued.v (quatNrd y.1.1)
            ≤ WithZero.exp 1 * WithZero.exp (-1) := mul_le_mul_of_nonneg_left (h_ord_le y.1.1 y.2) zero_le
          _ = 1 := by rw [← WithZero.exp_add]; simp
      refine ⟨⟨piInv * y.1.1, hy_mem⟩, Subtype.ext (Subtype.ext ?_)⟩
      change varpiD * (piInv * y.1.1) = y.1.1
      rw [← mul_assoc, hPi_mul_inv, one_mul]
  let eMulPi := AddEquiv.ofBijective mulPi hmulPi_bij
  have heqv_M_piS : k_D ≃ (M ⧸ (piS.addSubgroupOf S.toAddSubgroup).addSubgroupOf M) := by
    refine (QuotientAddGroup.congr M ((piS.addSubgroupOf S.toAddSubgroup).addSubgroupOf M) eMulPi ?_).toEquiv
    ext x
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf]
    constructor
    · rintro ⟨a, haM, hax⟩
      have hxa : varpiD * a.1 = x.1.1 := congrArg (fun t => t.1.1) hax
      change x.1.1 ∈ piS
      rw [← hxa]
      refine ⟨ϖ⁻¹ • (varpiD * a.1), ?_, by simp [smul_smul, mul_inv_cancel₀ hϖ_ne]⟩
      change Valued.v (quatNrd (ϖ⁻¹ • (varpiD * a.1))) ≤ 1
      rw [show ϖ⁻¹ • (varpiD * a.1) = algebraMap K (D.atFinPlace v₀) ϖ⁻¹ * (varpiD * a.1) from Algebra.smul_def _ _,
        map_mul, show quatNrd (algebraMap K (D.atFinPlace v₀) ϖ⁻¹) = ϖ⁻¹ ^ 2 by
          rw [show algebraMap K (D.atFinPlace v₀) ϖ⁻¹ = ⟨ϖ⁻¹, 0, 0, 0⟩ from rfl]; simp [quatNrd, sq],
        Valued.v.map_mul, map_mul, Valued.v.map_mul, map_pow, map_inv₀, hϖ_val, hPi_nrd_eq]
      have hinv2 : ((WithZero.exp (-1) : WithZero (Multiplicative ℤ))⁻¹) ^ 2 = WithZero.exp 2 := by
        change (WithZero.exp 1) ^ 2 = WithZero.exp 2
        rw [sq, ← WithZero.exp_add]; rfl
      rw [hinv2]
      calc WithZero.exp 2 * (WithZero.exp (-1) * Valued.v (quatNrd a.1))
          ≤ WithZero.exp 2 * (WithZero.exp (-1) * WithZero.exp (-1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_ord_le a.1 haM) zero_le) zero_le
        _ = 1 := by rw [← WithZero.exp_add, ← WithZero.exp_add]; simp
    · rintro hpi
      change x.1.1 ∈ piS at hpi
      obtain ⟨y, hyS, hy_eq⟩ := hpi
      have hx_val : Valued.v (quatNrd x.1.1) ≤ WithZero.exp (-2 : ℤ) := by
        rw [← hy_eq]
        change Valued.v (quatNrd (ϖ • y)) ≤ WithZero.exp (-2 : ℤ)
        rw [show ϖ • y = algebraMap K (D.atFinPlace v₀) ϖ * y from Algebra.smul_def _ _,
          map_mul, show quatNrd (algebraMap K (D.atFinPlace v₀) ϖ) = ϖ ^ 2 by
            rw [show algebraMap K (D.atFinPlace v₀) ϖ = ⟨ϖ, 0, 0, 0⟩ from rfl]; simp [quatNrd, sq],
          map_mul, map_pow, hϖ_val]
        have hsq : (WithZero.exp (-1) : WithZero (Multiplicative ℤ)) ^ 2 = WithZero.exp (-2 : ℤ) := by
          rw [sq, ← WithZero.exp_add]; rfl
        rw [hsq]
        exact mul_le_of_le_one_right zero_le hyS
      have ha_mem : piInv * x.1.1 ∈ S := by
        change Valued.v (quatNrd (piInv * x.1.1)) ≤ 1
        rw [map_mul, map_mul, hPiinv_nrd]
        calc WithZero.exp 1 * Valued.v (quatNrd x.1.1)
            ≤ WithZero.exp 1 * WithZero.exp (-2 : ℤ) := mul_le_mul_of_nonneg_left hx_val zero_le
          _ ≤ 1 := by rw [← WithZero.exp_add]; exact WithZero.exp_le_exp.mpr (by omega)
      let a : S := ⟨piInv * x.1.1, ha_mem⟩
      have ha_M : a ∈ M := by
        change Valued.v (quatNrd (piInv * x.1.1)) < 1
        rw [map_mul, map_mul, hPiinv_nrd]
        calc WithZero.exp 1 * Valued.v (quatNrd x.1.1)
            ≤ WithZero.exp 1 * WithZero.exp (-2 : ℤ) := mul_le_mul_of_nonneg_left hx_val zero_le
          _ < 1 := by rw [← WithZero.exp_add]; exact WithZero.exp_lt_exp.mpr (by omega)
      refine ⟨a, ha_M, Subtype.ext (Subtype.ext ?_)⟩
      change varpiD * (piInv * x.1.1) = x.1.1
      rw [← mul_assoc, hPi_mul_inv, one_mul]
  have hprod_S : Nat.card (S.toAddSubgroup ⧸ piS.addSubgroupOf S.toAddSubgroup) =
      Nat.card k_D * Nat.card (M ⧸ (piS.addSubgroupOf S.toAddSubgroup).addSubgroupOf M) := by
    have heqv' : (S.toAddSubgroup ⧸ piS.addSubgroupOf S.toAddSubgroup) ≃
        (M ⧸ (piS.addSubgroupOf S.toAddSubgroup).addSubgroupOf M) × k_D :=
      heqv_top_piS.trans (heqv_quot.trans (Equiv.prodCongr (Equiv.refl _) heqv_top_M))
    rw [Nat.card_congr heqv', Nat.card_prod, mul_comm]
  rw [hcard_S_piS, ← Nat.card_congr heqv_M_piS, ← sq] at hprod_S
  have hcard_eq : Nat.card k_D = v₀.q ^ 2 := by
    nlinarith [Nat.card_pos (α := k_D)]
  exact ⟨varpiD, hPi_nrd_eq, hfin_kD, hcard_eq⟩

end DivMaxOrder

end Lib.HilbertGalois.LCO
