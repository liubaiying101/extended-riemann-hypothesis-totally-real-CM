module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP11
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section DivAlgLocalOrder

omit [IsTotallyReal F] in
lemma card_quot_varpi_order (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) [Fintype (New.ResField v₀)] :
    Finite ((maxLocalOrder D v₀ hram) ⧸ varpiAdd D v₀ hram) ∧
      Nat.card ((maxLocalOrder D v₀ hram) ⧸ varpiAdd D v₀ hram) = v₀.q ^ 4 := by
  let R := New.LocInt v₀
  let K := New.LocField v₀
  let ϖ : K := New.uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  obtain ⟨N, hN⟩ := maxLocalOrder_open D v₀ hram
  obtain ⟨M, hM⟩ := maxLocalOrder_bdd D v₀ hram
  let A_sub : AddSubgroup (maxLocalOrder D v₀ hram) :=
    { carrier := {x | ∀ i : Fin 4, Valued.v (quatCoord x.1 i) ≤ WithZero.exp (-(N : ℤ))}
      zero_mem' := fun i ↦ by
        have h0 : quatCoord (0 : D.atFinPlace v₀) i = 0 := by fin_cases i <;> rfl
        simp [h0]
      add_mem' := fun {x y} hx hy i ↦ by
        change Valued.v (quatCoord (x.1 + y.1) i) ≤ _
        rw [quatCoord_add]
        exact (Valuation.map_add _ _ _).trans (max_le (hx i) (hy i))
      neg_mem' := fun {x} hx i ↦ by
        change Valued.v (quatCoord (-x.1) i) ≤ _
        have heq : quatCoord (-x.1) i = -quatCoord x.1 i := by fin_cases i <;> rfl
        rw [heq, Valuation.map_neg]; exact hx i }
  let T : (maxLocalOrder D v₀ hram) →+ (maxLocalOrder D v₀ hram) :=
    { toFun := fun x ↦ ⟨algebraMap K (D.atFinPlace v₀) ϖ * x.1, by
        change Valued.v (quatNrd (algebraMap K (D.atFinPlace v₀) ϖ * x.1)) ≤ 1
        rw [map_mul, quatNrd_algebraMap, map_mul, map_pow, New.v_uniformizer]
        have h1 : (WithZero.exp (-1 : ℤ)) ^ 2 ≤ 1 := pow_le_one₀ zero_le (WithZero.exp_le_exp.mpr (by omega))
        exact (mul_le_mul_of_nonneg_left x.2 zero_le).trans (mul_one _ |>.trans_le h1)⟩
      map_zero' := Subtype.ext (mul_zero _)
      map_add' := fun a b ↦ Subtype.ext (mul_add _ _ _) }
  have hT_inj : Function.Injective T := fun a b h ↦ Subtype.ext <| by
    have h' : algebraMap K (D.atFinPlace v₀) ϖ * a.1 = algebraMap K (D.atFinPlace v₀) ϖ * b.1 :=
      congrArg Subtype.val h
    have h'' := congrArg (algebraMap K (D.atFinPlace v₀) ϖ⁻¹ * ·) h'
    simpa only [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hϖ_ne, one_smul] using h''
  have hT_range : T.range = varpiAdd D v₀ hram := by
    ext x
    rw [AddMonoidHom.mem_range, mem_varpiAdd_iff_exists]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨y, (congrArg Subtype.val hy).symm⟩
    · rintro ⟨y, hy⟩; exact ⟨y, Subtype.ext hy.symm⟩
  let C_sub : AddSubgroup (maxLocalOrder D v₀ hram) := A_sub.map T
  have hCA : C_sub ≤ A_sub := by
    rintro x ⟨y, hy, rfl⟩ i
    change Valued.v (quatCoord (algebraMap K (D.atFinPlace v₀) ϖ * y.1) i) ≤ WithZero.exp (-(N : ℤ))
    rw [← Algebra.smul_def, quatCoord_smul, map_mul, New.v_uniformizer]
    calc WithZero.exp (-1 : ℤ) * Valued.v (quatCoord y.1 i)
        ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (-(N : ℤ)) :=
          mul_le_mul_of_nonneg_left (hy i) zero_le
      _ ≤ WithZero.exp (-(N : ℤ)) := by
          rw [← WithZero.exp_add, WithZero.exp_le_exp]; omega
  have hCB : C_sub ≤ varpiAdd D v₀ hram := by
    rw [← hT_range]; rintro x ⟨y, _, rfl⟩; exact ⟨y, rfl⟩
  let S_MN : AddSubgroup R := locIntPowAdd v₀ (M + N)
  have hS_MN_fin : Finite (R ⧸ S_MN) := locInt_quot_pow_finite v₀ (M + N)
  let _ := hS_MN_fin
  let ψ_A : (maxLocalOrder D v₀ hram) →+ (Fin 4 → (R ⧸ S_MN)) :=
    { toFun := fun x i ↦ QuotientAddGroup.mk ⟨ϖ ^ M * quatCoord x.1 i, by
        rw [New.mem_LocInt, map_mul, map_pow, New.v_uniformizer]
        calc (WithZero.exp (-1 : ℤ)) ^ M * Valued.v (quatCoord x.1 i)
            ≤ WithZero.exp (-(M : ℤ)) * WithZero.exp (M : ℤ) := by
              rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
              exact mul_le_mul_of_nonneg_left (hM x.1 x.2 i) zero_le
          _ = 1 := by rw [← WithZero.exp_add]; simp⟩
      map_zero' := by
        ext i; change QuotientAddGroup.mk _ = (0 : R ⧸ S_MN)
        rw [qag_eq_zero_iff]
        change Valued.v (ϖ ^ M * quatCoord (0 : D.atFinPlace v₀) i) ≤ _
        have hq0 : quatCoord (0 : D.atFinPlace v₀) i = 0 := by fin_cases i <;> rfl
        simp [hq0]
      map_add' := fun x y ↦ by
        ext i; rw [Pi.add_apply]
        rw [← QuotientAddGroup.mk_add]; congr 1; apply Subtype.ext
        change ϖ ^ M * quatCoord (x.1 + y.1) i = ϖ ^ M * quatCoord x.1 i + ϖ ^ M * quatCoord y.1 i
        rw [quatCoord_add, mul_add] }
  have hker_A : ψ_A.ker = A_sub := by
    ext x
    rw [AddMonoidHom.mem_ker, funext_iff]
    refine ⟨fun h i ↦ ?_, fun hx i ↦ ?_⟩
    · have hi := (qag_eq_zero_iff S_MN _).mp (h i)
      change Valued.v (ϖ ^ M * quatCoord x.1 i) ≤ WithZero.exp (-((M + N : ℕ) : ℤ)) at hi
      have hmul : quatCoord x.1 i = ϖ⁻¹ ^ M * (ϖ ^ M * quatCoord x.1 i) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hϖ_ne, one_pow, one_mul]
      rw [hmul, map_mul, map_pow, map_inv₀, New.v_uniformizer]
      calc (WithZero.exp (-1 : ℤ))⁻¹ ^ M * Valued.v (ϖ ^ M * quatCoord x.1 i)
          ≤ WithZero.exp (M : ℤ) * WithZero.exp (-((M + N : ℕ) : ℤ)) := by
            rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
            exact mul_le_mul_of_nonneg_left hi zero_le
        _ = WithZero.exp (-(N : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
    · change QuotientAddGroup.mk _ = (0 : R ⧸ S_MN)
      rw [qag_eq_zero_iff]
      change Valued.v (ϖ ^ M * quatCoord x.1 i) ≤ WithZero.exp (-((M + N : ℕ) : ℤ))
      rw [map_mul, map_pow, New.v_uniformizer]
      calc (WithZero.exp (-1 : ℤ)) ^ M * Valued.v (quatCoord x.1 i)
          ≤ WithZero.exp (-(M : ℤ)) * WithZero.exp (-(N : ℤ)) := by
            rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
            exact mul_le_mul_of_nonneg_left (hx i) zero_le
        _ = WithZero.exp (-((M + N : ℕ) : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
  have hOA_fin : Finite ((maxLocalOrder D v₀ hram) ⧸ A_sub) := by
    have hinj : Function.Injective (QuotientAddGroup.kerLift ψ_A) := QuotientAddGroup.kerLift_injective ψ_A
    have hfin_ker := Finite.of_injective _ hinj
    exact Finite.of_equiv _ (QuotientAddGroup.quotientAddEquivOfEq hker_A).toEquiv
  let e_AC : (A_sub ⧸ C_sub.addSubgroupOf A_sub) ≃+ (Fin 4 → New.ResField v₀) :=
    let g : A_sub →+ (Fin 4 → New.ResField v₀) :=
      { toFun := fun x i ↦ IsLocalRing.residue R ⟨ϖ⁻¹ ^ N * quatCoord x.1.1 i, by
          rw [New.mem_LocInt, map_mul, map_pow, map_inv₀, New.v_uniformizer]
          calc (WithZero.exp (-1 : ℤ))⁻¹ ^ N * Valued.v (quatCoord x.1.1 i)
              ≤ WithZero.exp (N : ℤ) * WithZero.exp (-(N : ℤ)) := by
                rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
                exact mul_le_mul_of_nonneg_left (x.2 i) zero_le
            _ = 1 := by rw [← WithZero.exp_add]; simp⟩
        map_zero' := by
          ext i; change IsLocalRing.residue R ⟨ϖ⁻¹ ^ N * quatCoord (0 : D.atFinPlace v₀) i, _⟩ = 0
          have hq0 : quatCoord (0 : D.atFinPlace v₀) i = 0 := by fin_cases i <;> rfl
          have hz : (⟨ϖ⁻¹ ^ N * quatCoord (0 : D.atFinPlace v₀) i,
              by rw [hq0, mul_zero]; exact zero_mem _⟩ : R) = 0 := Subtype.ext (by simp [hq0])
          rw [hz, map_zero]
        map_add' := fun x y ↦ by
          ext i; rw [Pi.add_apply]
          change IsLocalRing.residue R _ = IsLocalRing.residue R _ + IsLocalRing.residue R _
          rw [← map_add]; congr 1; apply Subtype.ext
          change ϖ⁻¹ ^ N * quatCoord (x.1.1 + y.1.1) i = ϖ⁻¹ ^ N * quatCoord x.1.1 i + ϖ⁻¹ ^ N * quatCoord y.1.1 i
          rw [quatCoord_add, mul_add] }
    have hg_surj : Function.Surjective g := by
      intro f
      choose c hc using fun i ↦ IsLocalRing.residue_surjective (f i)
      let x0 : D.atFinPlace v₀ :=
        ∑ i : Fin 4, (ϖ ^ N * (c i : K)) • quatStdBasis K (algebraMap F K D.a) (algebraMap F K D.b) i
      have hx0_coord (i : Fin 4) : quatCoord x0 i = ϖ ^ N * (c i : K) := by
        dsimp [x0]; rw [quatCoord_sum]
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by
          rw [quatCoord_smul]; fin_cases i <;> fin_cases j <;> simp [quatStdBasis, quatCoord] at *)
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        rw [quatCoord_smul]; fin_cases i <;> simp [quatStdBasis, quatCoord]
      have hx0_A : ∀ i : Fin 4, Valued.v (quatCoord x0 i) ≤ WithZero.exp (-(N : ℤ)) := fun i ↦ by
        rw [hx0_coord, map_mul, map_pow, New.v_uniformizer]
        calc (WithZero.exp (-1 : ℤ)) ^ N * Valued.v (c i : K)
            ≤ WithZero.exp (-(N : ℤ)) * 1 := by
              rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
              exact mul_le_mul_of_nonneg_left (New.mem_LocInt.mp (c i).property) zero_le
          _ = WithZero.exp (-(N : ℤ)) := mul_one _
      refine ⟨⟨⟨x0, hN x0 hx0_A⟩, hx0_A⟩, ?_⟩
      ext i; change IsLocalRing.residue R _ = f i
      rw [← hc i]; congr 1; apply Subtype.ext
      change ϖ⁻¹ ^ N * quatCoord x0 i = (c i : K)
      rw [hx0_coord, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hϖ_ne, one_pow, one_mul]
    have hg_ker : g.ker = C_sub.addSubgroupOf A_sub := by
      ext x
      rw [AddMonoidHom.mem_ker, funext_iff, AddSubgroup.mem_addSubgroupOf]
      constructor
      · intro h
        have hlt (i : Fin 4) : Valued.v (quatCoord x.1.1 i) ≤ WithZero.exp (-((N + 1 : ℕ) : ℤ)) := by
          have hi0 : IsLocalRing.residue (New.LocInt v₀) ⟨ϖ⁻¹ ^ N * quatCoord x.1.1 i, by
              rw [New.mem_LocInt, map_mul, map_pow, map_inv₀, New.v_uniformizer]
              calc (WithZero.exp (-1 : ℤ))⁻¹ ^ N * Valued.v (quatCoord x.1.1 i)
                  ≤ WithZero.exp (N : ℤ) * WithZero.exp (-(N : ℤ)) := by
                    rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
                    exact mul_le_mul_of_nonneg_left (x.2 i) zero_le
                _ = 1 := by rw [← WithZero.exp_add]; simp⟩ = 0 := h i
          have hi := (residue_eq_zero_iff_v_lt_one _).mp hi0
          rw [v_lt_one_iff_le_exp_neg_one] at hi
          change Valued.v (ϖ⁻¹ ^ N * quatCoord x.1.1 i) ≤ WithZero.exp (-1 : ℤ) at hi
          have heq : quatCoord x.1.1 i = ϖ ^ N * (ϖ⁻¹ ^ N * quatCoord x.1.1 i) := by
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hϖ_ne, one_pow, one_mul]
          rw [heq, map_mul, map_pow, New.v_uniformizer]
          calc (WithZero.exp (-1 : ℤ)) ^ N * Valued.v _
              ≤ WithZero.exp (-(N : ℤ)) * WithZero.exp (-1 : ℤ) := by
                rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
                exact mul_le_mul_of_nonneg_left hi zero_le
            _ = WithZero.exp (-((N + 1 : ℕ) : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
        let y0 : D.atFinPlace v₀ := algebraMap K (D.atFinPlace v₀) ϖ⁻¹ * x.1.1
        have hy0_A (i : Fin 4) : Valued.v (quatCoord y0 i) ≤ WithZero.exp (-(N : ℤ)) := by
          dsimp [y0]; rw [← Algebra.smul_def, quatCoord_smul, map_mul, map_inv₀, New.v_uniformizer]
          calc (WithZero.exp (-1 : ℤ))⁻¹ * Valued.v (quatCoord x.1.1 i)
              ≤ WithZero.exp (1 : ℤ) * WithZero.exp (-((N + 1 : ℕ) : ℤ)) := by
                rw [← WithZero.exp_neg, neg_neg]
                exact mul_le_mul_of_nonneg_left (hlt i) zero_le
            _ = WithZero.exp (-(N : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
        refine ⟨⟨y0, hN y0 hy0_A⟩, hy0_A, Subtype.ext ?_⟩
        change algebraMap K (D.atFinPlace v₀) ϖ * (algebraMap K (D.atFinPlace v₀) ϖ⁻¹ * x.1.1) = x.1.1
        simp only [← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hϖ_ne, one_smul]
      · rintro ⟨y, hy, hyx⟩ i
        have hx_eq : x.1.1 = algebraMap K (D.atFinPlace v₀) ϖ * y.1 := (congrArg Subtype.val hyx).symm
        change IsLocalRing.residue R _ = 0
        rw [residue_eq_zero_iff_v_lt_one, v_lt_one_iff_le_exp_neg_one]
        change Valued.v (ϖ⁻¹ ^ N * quatCoord x.1.1 i) ≤ WithZero.exp (-1 : ℤ)
        rw [hx_eq, ← Algebra.smul_def, quatCoord_smul, map_mul, map_mul, map_pow, map_inv₀, New.v_uniformizer]
        calc (WithZero.exp (-1 : ℤ))⁻¹ ^ N * (WithZero.exp (-1 : ℤ) * Valued.v (quatCoord y.1 i))
            ≤ WithZero.exp (N : ℤ) * (WithZero.exp (-1 : ℤ) * WithZero.exp (-(N : ℤ))) := by
              rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hy i) zero_le) zero_le
          _ = WithZero.exp (-1 : ℤ) := by
              rw [← WithZero.exp_add, ← WithZero.exp_add]; congr 1; omega
    (QuotientAddGroup.quotientAddEquivOfEq hg_ker).symm.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective g hg_surj)
  have hAC_card : Nat.card (A_sub ⧸ C_sub.addSubgroupOf A_sub) = v₀.q ^ 4 := by
    rw [Nat.card_congr e_AC.toEquiv, Nat.card_fun, Nat.card_fin, New.card_ResField]
  have hAC_fin : Finite (A_sub ⧸ C_sub.addSubgroupOf A_sub) := Finite.of_equiv _ e_AC.symm.toEquiv
  let e_OA_BC : ((maxLocalOrder D v₀ hram) ⧸ A_sub) ≃+
      ((varpiAdd D v₀ hram) ⧸ C_sub.addSubgroupOf (varpiAdd D v₀ hram)) :=
    let q_hom : (maxLocalOrder D v₀ hram) →+
        ((varpiAdd D v₀ hram) ⧸ C_sub.addSubgroupOf (varpiAdd D v₀ hram)) :=
      (QuotientAddGroup.mk' (C_sub.addSubgroupOf (varpiAdd D v₀ hram))).comp
        { toFun := fun x ↦ ⟨T x, hT_range ▸ ⟨x, rfl⟩⟩
          map_zero' := Subtype.ext T.map_zero
          map_add' := fun a b ↦ Subtype.ext (T.map_add a b) }
    have hq_surj : Function.Surjective q_hom := fun z ↦ by
      induction z using Quotient.inductionOn' with | _ y =>
      obtain ⟨x, hx⟩ : ∃ x, T x = y.1 := (SetLike.ext_iff.mp hT_range y.1).mpr y.2
      exact ⟨x, by
        change QuotientAddGroup.mk ⟨T x, _⟩ = QuotientAddGroup.mk y
        congr 1; exact Subtype.ext hx⟩
    have hq_ker : q_hom.ker = A_sub := by
      ext x
      rw [AddMonoidHom.mem_ker]
      change QuotientAddGroup.mk (⟨T x, _⟩ : varpiAdd D v₀ hram) = 0 ↔ x ∈ A_sub
      rw [qag_eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
      exact (hT_inj (Subtype.ext (congrArg Subtype.val hyx))) ▸ hy
    (QuotientAddGroup.quotientAddEquivOfEq hq_ker).symm.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective q_hom hq_surj)
  have hBC_fin : Finite ((varpiAdd D v₀ hram) ⧸ C_sub.addSubgroupOf (varpiAdd D v₀ hram)) :=
    Finite.of_equiv _ e_OA_BC.toEquiv
  let _ := hOA_fin
  let _ := hAC_fin
  obtain ⟨hOC_fin, hidx1⟩ := card_quot_add_mul C_sub A_sub hCA
  have hOB_fin : Finite ((maxLocalOrder D v₀ hram) ⧸ varpiAdd D v₀ hram) := by
    have hsurj : Function.Surjective
        (QuotientAddGroup.map C_sub (varpiAdd D v₀ hram) (AddMonoidHom.id _) hCB) := fun z ↦ by
      induction z using Quotient.inductionOn' with | _ y => exact ⟨QuotientAddGroup.mk y, rfl⟩
    exact Finite.of_surjective _ hsurj
  obtain ⟨_, hidx2⟩ := card_quot_add_mul C_sub (varpiAdd D v₀ hram) hCB
  have hOA_card_pos : 0 < Nat.card ((maxLocalOrder D v₀ hram) ⧸ A_sub) := Nat.card_pos
  have hcard_eq : Nat.card ((maxLocalOrder D v₀ hram) ⧸ varpiAdd D v₀ hram) = v₀.q ^ 4 := by
    exact mul_left_cancel₀ hOA_card_pos.ne' (by
      calc Nat.card (maxLocalOrder D v₀ hram ⧸ A_sub) *
            Nat.card (maxLocalOrder D v₀ hram ⧸ varpiAdd D v₀ hram)
          = Nat.card (varpiAdd D v₀ hram ⧸ C_sub.addSubgroupOf (varpiAdd D v₀ hram)) *
              Nat.card (maxLocalOrder D v₀ hram ⧸ varpiAdd D v₀ hram) := by
            rw [Nat.card_congr e_OA_BC.toEquiv]
        _ = Nat.card (maxLocalOrder D v₀ hram ⧸ C_sub) := hidx2.symm
        _ = v₀.q ^ 4 * Nat.card (maxLocalOrder D v₀ hram ⧸ A_sub) := by rw [hidx1, hAC_card]
        _ = Nat.card (maxLocalOrder D v₀ hram ⧸ A_sub) * v₀.q ^ 4 := mul_comm _ _)
  exact ⟨hOB_fin, hcard_eq⟩

instance instFiniteResDiv (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) [Fintype (New.ResField v₀)] :
    Finite (ResDiv D v₀ hram) := by
  have hfin := (card_quot_varpi_order D v₀ hram).1
  let f : ((maxLocalOrder D v₀ hram) ⧸ varpiAdd D v₀ hram) → ResDiv D v₀ hram :=
    QuotientAddGroup.map (varpiAdd D v₀ hram) (mDivAdd D v₀ hram) (AddMonoidHom.id _)
      (varpiAdd_le_mDivAdd D v₀ hram)
  exact Finite.of_surjective f fun y ↦ by
    induction y using Quotient.inductionOn' with | _ y => exact ⟨QuotientAddGroup.mk y, rfl⟩

omit [IsTotallyReal F] in
lemma card_ResDiv_le_sq (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) [Fintype (New.ResField v₀)] :
    Nat.card (ResDiv D v₀ hram) ≤ v₀.q ^ 2 := by
  let _ : Fintype (New.ResField v₀) := Fintype.ofFinite _
  let _ : Field (ResDiv D v₀ hram) := littleWedderburn (ResDiv D v₀ hram)
  let _ : Fintype (ResDiv D v₀ hram) := Fintype.ofFinite _
  let ι := resFieldToResDiv D v₀ hram
  have hquad : ∀ x : ResDiv D v₀ hram, ∃ t n : New.ResField v₀,
      x ^ 2 - ι t * x + ι n = 0 := by
    intro x
    induction x using Quotient.inductionOn' with | _ a =>
    have htr_mem : quatTrd a.1 ∈ New.LocInt v₀ :=
      New.mem_LocInt.mpr (v_quatTrd_le_of_v_quatNrd_le D v₀ hram a.2)
    have hnr_mem : quatNrd a.1 ∈ New.LocInt v₀ := New.mem_LocInt.mpr a.2
    refine ⟨IsLocalRing.residue (New.LocInt v₀) ⟨quatTrd a.1, htr_mem⟩,
      IsLocalRing.residue (New.LocInt v₀) ⟨quatNrd a.1, hnr_mem⟩, ?_⟩
    have hev : (QuotientAddGroup.mk a : ResDiv D v₀ hram) ^ 2 -
        ι (IsLocalRing.residue (New.LocInt v₀) ⟨quatTrd a.1, htr_mem⟩) * QuotientAddGroup.mk a +
        ι (IsLocalRing.residue (New.LocInt v₀) ⟨quatNrd a.1, hnr_mem⟩) =
        QuotientAddGroup.mk ⟨a.1 ^ 2 - algebraMap (New.LocField v₀) (D.atFinPlace v₀) (quatTrd a.1) * a.1 +
          algebraMap (New.LocField v₀) (D.atFinPlace v₀) (quatNrd a.1), by
          rw [quat_charpoly_eval]; exact (maxLocalOrder D v₀ hram).zero_mem⟩ := rfl
    rw [hev]
    congr 1; apply Subtype.ext; exact quat_charpoly_eval a.1
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ResDiv D v₀ hram)ˣ)
  obtain ⟨t, n, htn⟩ := hquad g.1
  have hsq : g.1 ^ 2 = ι t * g.1 - ι n := by linear_combination htn
  have hpow : ∀ m : ℕ, ∃ c d : New.ResField v₀, g.1 ^ m = ι c + ι d * g.1 := by
    intro m
    induction m with
    | zero => exact ⟨1, 0, by simp⟩
    | succ m ih =>
      obtain ⟨c, d, hm⟩ := ih
      refine ⟨-(d * n), c + d * t, ?_⟩
      calc g.1 ^ (m + 1) = (ι c + ι d * g.1) * g.1 := by rw [pow_succ, hm]
        _ = ι c * g.1 + ι d * g.1 ^ 2 := by ring
        _ = ι c * g.1 + ι d * (ι t * g.1 - ι n) := by rw [hsq]
        _ = ι (-(d * n)) + ι (c + d * t) * g.1 := by simp only [map_neg, map_mul, map_add]; ring
  let f : New.ResField v₀ × New.ResField v₀ → ResDiv D v₀ hram := fun p ↦ ι p.1 + ι p.2 * g.1
  have hf_surj : Function.Surjective f := by
    intro x
    by_cases hx : x = 0
    · subst hx; exact ⟨(0, 0), by simp [f]⟩
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 x hx))
      have hkx : x = (g ^ k : (ResDiv D v₀ hram)ˣ).1 := congrArg Units.val hk.symm
      rw [Units.val_zpow_eq_zpow_val] at hkx
      obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, (g.1 ^ m) = g.1 ^ k := by
        have hfin1 : g ^ Fintype.card (ResDiv D v₀ hram)ˣ = 1 := pow_card_eq_one
        have hfin : (g.1 ^ Fintype.card (ResDiv D v₀ hram)ˣ) = 1 := by
          rw [← Units.val_pow_eq_pow_val, hfin1, Units.val_one]
        have hpos : 0 < Fintype.card (ResDiv D v₀ hram)ˣ := Fintype.card_pos
        let r := (k % (Fintype.card (ResDiv D v₀ hram)ˣ : ℤ)).toNat
        have hr : (r : ℤ) = k % (Fintype.card (ResDiv D v₀ hram)ˣ : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hpos.ne'))
        refine ⟨r, ?_⟩
        calc g.1 ^ r = g.1 ^ (r : ℤ) := (zpow_natCast _ _).symm
          _ = g.1 ^ k := by
            conv_rhs => rw [← Int.mul_ediv_add_emod k (Fintype.card (ResDiv D v₀ hram)ˣ : ℤ)]
            have hfinz : (g.1 ^ (Fintype.card (ResDiv D v₀ hram)ˣ : ℤ)) = 1 := by
              rw [zpow_natCast, hfin]
            rw [zpow_add₀ g.ne_zero, _root_.zpow_mul, hfinz, _root_.one_zpow, one_mul, ← hr, zpow_natCast]
      obtain ⟨c, d, hcd⟩ := hpow m
      exact ⟨(c, d), by rw [hkx, ← hm_eq, hcd]⟩
  calc Nat.card (ResDiv D v₀ hram) = Fintype.card (ResDiv D v₀ hram) := Nat.card_eq_fintype_card
    _ ≤ Fintype.card (New.ResField v₀ × New.ResField v₀) := Fintype.card_le_of_surjective f hf_surj
    _ = Nat.card (New.ResField v₀ × New.ResField v₀) := Nat.card_eq_fintype_card.symm
    _ = v₀.q ^ 2 := by rw [Nat.card_prod, New.card_ResField, sq]

end DivAlgLocalOrder

end Lib.HilbertGalois.LDM
