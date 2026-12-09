module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP33
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma card_quot_mat2x2 {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) (M : Matrix (Fin 2) (Fin 2) (New.LocInt v)) {m : ℕ}
    (hdet : Valued.v (M.det : New.LocField v) = WithZero.exp (-(m : ℤ))) :
    Nat.card ((New.LocInt v × New.LocInt v) ⧸ (matMulAddHom M).range) = v.q ^ m := by
  have hdiag_card (d₀ d₁ : New.LocInt v) {n₀ n₁ : ℕ}
      (hn₀ : Valued.v (d₀ : New.LocField v) = WithZero.exp (-(n₀ : ℤ)))
      (hn₁ : Valued.v (d₁ : New.LocField v) = WithZero.exp (-(n₁ : ℤ))) :
      Nat.card ((New.LocInt v × New.LocInt v) ⧸
        (matMulAddHom (Matrix.diagonal ![d₀, d₁])).range) = v.q ^ (n₀ + n₁) := by
    have hrng : (matMulAddHom (Matrix.diagonal ![d₀, d₁])).range =
        (AddMonoidHom.mulLeft d₀).range.prod (AddMonoidHom.mulLeft d₁).range := by
      ext ⟨p₁, p₂⟩
      simp only [AddMonoidHom.mem_range, AddSubgroup.mem_prod]
      constructor
      · rintro ⟨⟨x, y⟩, hxy⟩
        have h1 : d₀ * x = p₁ := by
          simpa [matMulAddHom] using congrArg Prod.fst hxy
        have h2 : d₁ * y = p₂ := by
          simpa [matMulAddHom] using congrArg Prod.snd hxy
        exact ⟨⟨x, h1⟩, ⟨y, h2⟩⟩
      · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        refine ⟨(x, y), Prod.ext ?_ ?_⟩
        · simpa [matMulAddHom] using hx
        · simpa [matMulAddHom] using hy
    rw [hrng]
    let e := addQuotientProdEquiv (AddMonoidHom.mulLeft d₀).range (AddMonoidHom.mulLeft d₁).range
    rw [Nat.card_congr e.symm, Nat.card_prod, card_locInt_quot_mul v hn₀,
      card_locInt_quot_mul v hn₁, pow_add]
  have hUV_card (U V : GL (Fin 2) (New.LocInt v)) (A : Matrix (Fin 2) (Fin 2) (New.LocInt v)) :
      Nat.card ((New.LocInt v × New.LocInt v) ⧸ (matMulAddHom (U.1 * A * V.1)).range) =
        Nat.card ((New.LocInt v × New.LocInt v) ⧸ (matMulAddHom A).range) := by
    let eU : (New.LocInt v × New.LocInt v) ≃+ (New.LocInt v × New.LocInt v) :=
      { toFun := matMulAddHom U.1
        invFun := matMulAddHom U⁻¹.1
        left_inv := fun p ↦ by
          change (matMulAddHom U⁻¹.1).comp (matMulAddHom U.1) p = p
          rw [← matMulAddHom_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, matMulAddHom_one]
          rfl
        right_inv := fun p ↦ by
          change (matMulAddHom U.1).comp (matMulAddHom U⁻¹.1) p = p
          rw [← matMulAddHom_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, matMulAddHom_one]
          rfl
        map_add' := map_add _ }
    let eV : (New.LocInt v × New.LocInt v) ≃+ (New.LocInt v × New.LocInt v) :=
      { toFun := matMulAddHom V.1
        invFun := matMulAddHom V⁻¹.1
        left_inv := fun p ↦ by
          change (matMulAddHom V⁻¹.1).comp (matMulAddHom V.1) p = p
          rw [← matMulAddHom_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, matMulAddHom_one]
          rfl
        right_inv := fun p ↦ by
          change (matMulAddHom V.1).comp (matMulAddHom V⁻¹.1) p = p
          rw [← matMulAddHom_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, matMulAddHom_one]
          rfl
        map_add' := map_add _ }
    have hsurjV : Function.Surjective (matMulAddHom V.1) := eV.surjective
    have hr1 : (matMulAddHom (A * V.1)).range = (matMulAddHom A).range := by
      rw [matMulAddHom_mul, AddMonoidHom.range_comp, AddMonoidHom.range_eq_top.mpr hsurjV]
      ext x; simp
    have hr2 : (matMulAddHom (U.1 * A * V.1)).range = (matMulAddHom A).range.map eU.toAddMonoidHom := by
      rw [mul_assoc, matMulAddHom_mul, AddMonoidHom.range_comp, hr1]; rfl
    rw [hr2]
    exact (Nat.card_congr (addQuotientEquivOfAddEquiv eU _).toEquiv).symm
  let nv (x : New.LocInt v) : WithZero (Multiplicative ℤ) := Valued.v (x : New.LocField v)
  have hmax : ∃ U₀ V₀ : GL (Fin 2) (New.LocInt v),
      ∀ i j : Fin 2, nv ((U₀.1 * M * V₀.1) i j) ≤ nv ((U₀.1 * M * V₀.1) 0 0) := by
    let sw : GL (Fin 2) (New.LocInt v) :=
      Matrix.GeneralLinearGroup.mk'' !![0, 1; 1, 0] (by rw [Matrix.det_fin_two_of]; simp)
    have hsw_val : sw.1 = !![0, 1; 1, 0] := rfl
    have hrow (A : Matrix (Fin 2) (Fin 2) (New.LocInt v)) :
        sw.1 * A = !![A 1 0, A 1 1; A 0 0, A 0 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hsw_val, Matrix.mul_apply, Fin.sum_univ_two]
    have hcol (A : Matrix (Fin 2) (Fin 2) (New.LocInt v)) :
        A * sw.1 = !![A 0 1, A 0 0; A 1 1, A 1 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hsw_val, Matrix.mul_apply, Fin.sum_univ_two]
    rcases le_total (max (nv (M 0 0)) (nv (M 0 1))) (max (nv (M 1 0)) (nv (M 1 1))) with htop | hbot
    · rcases le_total (nv (M 1 0)) (nv (M 1 1)) with h1011 | h1110
      · refine ⟨sw, sw, fun i j ↦ ?_⟩
        rw [hrow M, hcol]; fin_cases i <;> fin_cases j <;> dsimp only [nv] <;> simp only [Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
        all_goals first | exact le_rfl | exact h1011 |
          exact (le_max_left _ _).trans (htop.trans (max_eq_right h1011).le) |
          exact (le_max_right _ _).trans (htop.trans (max_eq_right h1011).le)
      · refine ⟨sw, 1, fun i j ↦ ?_⟩
        rw [Units.val_one, mul_one, hrow M]; fin_cases i <;> fin_cases j <;> dsimp only [nv] <;> simp only [Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
        all_goals first | exact le_rfl | exact h1110 |
          exact (le_max_left _ _).trans (htop.trans (max_eq_left h1110).le) |
          exact (le_max_right _ _).trans (htop.trans (max_eq_left h1110).le)
    · rcases le_total (nv (M 0 0)) (nv (M 0 1)) with h0001 | h0100
      · refine ⟨1, sw, fun i j ↦ ?_⟩
        rw [Units.val_one, one_mul, hcol M]; fin_cases i <;> fin_cases j <;> dsimp only [nv] <;> simp only [Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
        all_goals first | exact le_rfl | exact h0001 |
          exact (le_max_left _ _).trans (hbot.trans (max_eq_right h0001).le) |
          exact (le_max_right _ _).trans (hbot.trans (max_eq_right h0001).le)
      · refine ⟨1, 1, fun i j ↦ ?_⟩
        rw [Units.val_one, one_mul, mul_one]; fin_cases i <;> fin_cases j <;> dsimp only [nv]
        all_goals first | exact le_rfl | exact h0100 |
          exact (le_max_left _ _).trans (hbot.trans (max_eq_left h0100).le) |
          exact (le_max_right _ _).trans (hbot.trans (max_eq_left h0100).le)
  obtain ⟨U₀, V₀, hU₀V₀⟩ := hmax
  let M' := U₀.1 * M * V₀.1
  have hM'_det : Valued.v (M'.det : New.LocField v) = WithZero.exp (-(m : ℤ)) := by
    have hdetU : Valued.v ((U₀.det : New.LocInt v) : New.LocField v) = 1 :=
      le_antisymm U₀.det.val.2 (by
        by_contra! hlt
        have hlt1 : Valued.v (((U₀.det * (U₀.det)⁻¹ : (New.LocInt v)ˣ) : New.LocInt v) :
            New.LocField v) < 1 := by
          rw [Units.val_mul, MulMemClass.coe_mul, map_mul]
          exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt (U₀.det)⁻¹.val.2 zero_le zero_lt_one
        rw [mul_inv_cancel, Units.val_one, OneMemClass.coe_one, Valuation.map_one] at hlt1
        exact lt_irrefl 1 hlt1)
    have hdetV : Valued.v ((V₀.det : New.LocInt v) : New.LocField v) = 1 :=
      le_antisymm V₀.det.val.2 (by
        by_contra! hlt
        have hlt1 : Valued.v (((V₀.det * (V₀.det)⁻¹ : (New.LocInt v)ˣ) : New.LocInt v) :
            New.LocField v) < 1 := by
          rw [Units.val_mul, MulMemClass.coe_mul, map_mul]
          exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt (V₀.det)⁻¹.val.2 zero_le zero_lt_one
        rw [mul_inv_cancel, Units.val_one, OneMemClass.coe_one, Valuation.map_one] at hlt1
        exact lt_irrefl 1 hlt1)
    change Valued.v ((U₀.1 * M * V₀.1).det : New.LocField v) = _
    rw [Matrix.det_mul, Matrix.det_mul, MulMemClass.coe_mul, MulMemClass.coe_mul, map_mul, map_mul]
    have hU' : (U₀.1.det : New.LocField v) = ((U₀.det : New.LocInt v) : New.LocField v) := rfl
    have hV' : (V₀.1.det : New.LocField v) = ((V₀.det : New.LocInt v) : New.LocField v) := rfl
    rw [hU', hV', hdetU, hdetV, one_mul, mul_one, hdet]
  have hM'00_ne : (M' 0 0 : New.LocField v) ≠ 0 := fun h0 ↦ by
    have hnv : nv (M' 0 0) = 0 := by simp [nv, h0]
    have h0' : M'.det = 0 := by
      have hz (i j) : M' i j = 0 := Subtype.ext (Valued.v.zero_iff.mp
        (le_antisymm ((hU₀V₀ i j).trans_eq hnv) zero_le))
      simp [Matrix.det_fin_two, hz 0 0, hz 0 1, hz 1 0]
    rw [h0', ZeroMemClass.coe_zero, Valuation.map_zero] at hM'_det
    exact WithZero.exp_ne_zero hM'_det.symm
  have hr_le : Valued.v ((M' 1 0 : New.LocField v) / (M' 0 0 : New.LocField v)) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ (hU₀V₀ 1 0) zero_le
  have hs_le : Valued.v ((M' 0 1 : New.LocField v) / (M' 0 0 : New.LocField v)) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ (hU₀V₀ 0 1) zero_le
  let r : New.LocInt v := ⟨(M' 1 0 : New.LocField v) / (M' 0 0 : New.LocField v), hr_le⟩
  let s : New.LocInt v := ⟨(M' 0 1 : New.LocField v) / (M' 0 0 : New.LocField v), hs_le⟩
  let U₁ : GL (Fin 2) (New.LocInt v) :=
    Matrix.GeneralLinearGroup.mk'' !![1, 0; -r, 1] (by rw [Matrix.det_fin_two_of]; simp)
  let V₁ : GL (Fin 2) (New.LocInt v) :=
    Matrix.GeneralLinearGroup.mk'' !![1, -s; 0, 1] (by rw [Matrix.det_fin_two_of]; simp)
  let d₀ := M' 0 0
  let d₁ := M' 1 1 - r * M' 0 1
  have hdiag : U₁.1 * M' * V₁.1 = Matrix.diagonal ![d₀, d₁] := by
    have hU00 : U₁.1 0 0 = 1 := rfl
    have hU01 : U₁.1 0 1 = 0 := rfl
    have hU10 : U₁.1 1 0 = -r := rfl
    have hU11 : U₁.1 1 1 = 1 := rfl
    have hV00 : V₁.1 0 0 = 1 := rfl
    have hV01 : V₁.1 0 1 = -s := rfl
    have hV10 : V₁.1 1 0 = 0 := rfl
    have hV11 : V₁.1 1 1 = 1 := rfl
    rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp_rw [Fin.forall_fin_two]
    refine ⟨⟨Subtype.ext ?_, Subtype.ext ?_⟩, ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hU00, hU01, hV00, hV10]
      simp [d₀]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hU00, hU01, hV01, hV11]
      rw [show Matrix.diagonal ![d₀, d₁] 0 1 = 0 from by simp]; push_cast; simp [s]; field_simp [hM'00_ne]; ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hU10, hU11, hV00, hV10]
      rw [show Matrix.diagonal ![d₀, d₁] 1 0 = 0 from by simp]; push_cast; simp [r]; field_simp [hM'00_ne]; ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hU10, hU11, hV01, hV11]
      rw [show Matrix.diagonal ![d₀, d₁] 1 1 = d₁ from by simp]; push_cast; simp [d₁, r, s]; field_simp [hM'00_ne]; ring
  have hd_det : (d₀ * d₁ : New.LocField v) = (M'.det : New.LocField v) := by
    have hdet_eq : (U₁.1 * M' * V₁.1).det = M'.det := by
      rw [Matrix.det_mul, Matrix.det_mul]
      have hu : U₁.1.det = 1 := by change (!![1, 0; -r, 1] : Matrix _ _ (New.LocInt v)).det = 1; rw [Matrix.det_fin_two_of]; ring
      have hv : V₁.1.det = 1 := by change (!![1, -s; 0, 1] : Matrix _ _ (New.LocInt v)).det = 1; rw [Matrix.det_fin_two_of]; ring
      rw [hu, hv, one_mul, mul_one]
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_two] at hdet_eq
    exact congrArg Subtype.val hdet_eq
  have hd0_nz : Valued.v (d₀ : New.LocField v) ≠ 0 := Valued.v.zero_iff.not.mpr hM'00_ne
  have hd1_nz : Valued.v (d₁ : New.LocField v) ≠ 0 := fun h0 ↦ by
    have h : Valued.v (M'.det : New.LocField v) = 0 := by
      rw [← hd_det, map_mul, h0, mul_zero]
    rw [hM'_det] at h; exact WithZero.exp_ne_zero h
  obtain ⟨a₀, ha₀⟩ := WithZero.ne_zero_iff_exists.mp hd0_nz
  obtain ⟨a₁, ha₁⟩ := WithZero.ne_zero_iff_exists.mp hd1_nz
  have hn₀_nonneg : 0 ≤ -Multiplicative.toAdd a₀ := by
    have hle : Valued.v (d₀ : New.LocField v) ≤ 1 := d₀.2
    rw [← ha₀, ← WithZero.coe_one, WithZero.coe_le_coe] at hle
    have hlog : Multiplicative.toAdd a₀ ≤ 0 := by simpa using Multiplicative.toAdd_le.mpr hle
    omega
  have hn₁_nonneg : 0 ≤ -Multiplicative.toAdd a₁ := by
    have hle : Valued.v (d₁ : New.LocField v) ≤ 1 := d₁.2
    rw [← ha₁, ← WithZero.coe_one, WithZero.coe_le_coe] at hle
    have hlog : Multiplicative.toAdd a₁ ≤ 0 := by simpa using Multiplicative.toAdd_le.mpr hle
    omega
  let n₀ := (-Multiplicative.toAdd a₀).toNat
  let n₁ := (-Multiplicative.toAdd a₁).toNat
  have hn₀ : Valued.v (d₀ : New.LocField v) = WithZero.exp (-(n₀ : ℤ)) := by
    rw [← ha₀, WithZero.exp, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp [n₀]; omega)
  have hn₁ : Valued.v (d₁ : New.LocField v) = WithZero.exp (-(n₁ : ℤ)) := by
    rw [← ha₁, WithZero.exp, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp [n₁]; omega)
  have hm_sum : n₀ + n₁ = m := by
    have hprod : WithZero.exp (-((n₀ + n₁ : ℕ) : ℤ)) = WithZero.exp (-(m : ℤ)) := by
      rw [← hM'_det, ← hd_det, map_mul, hn₀, hn₁, ← WithZero.exp_add]
      congr 1; omega
    have hlog := congrArg Multiplicative.toAdd (WithZero.coe_inj.mp hprod)
    simp only [toAdd_ofAdd] at hlog
    omega
  calc Nat.card ((New.LocInt v × New.LocInt v) ⧸ (matMulAddHom M).range)
      = Nat.card ((New.LocInt v × New.LocInt v) ⧸ (matMulAddHom M').range) :=
        (hUV_card U₀ V₀ M).symm
    _ = Nat.card ((New.LocInt v × New.LocInt v) ⧸ (matMulAddHom (U₁.1 * M' * V₁.1)).range) :=
        (hUV_card U₁ V₁ M').symm
    _ = Nat.card ((New.LocInt v × New.LocInt v) ⧸ (matMulAddHom (Matrix.diagonal ![d₀, d₁])).range) := by
        rw [hdiag]
    _ = v.q ^ (n₀ + n₁) := hdiag_card d₀ d₁ hn₀ hn₁
    _ = v.q ^ m := by rw [hm_sum]

lemma tsum_orbit_card_eq_card {G α : Type*} [Group G] [Fintype α] [MulAction G α]
    (f : α → ℂ) (hf : ∀ (g : G) (a : α), f (g • a) = f a)
    (W : Quotient (MulAction.orbitRel G α) → ℂ)
    (hW : ∀ orb : Quotient (MulAction.orbitRel G α),
      W orb = (Nat.card (G ⧸ MulAction.stabilizer G orb.out) : ℂ) * f orb.out) :
    (∑' orb : Quotient (MulAction.orbitRel G α), W orb) = ∑ a : α, f a := by
  let π : α → Quotient (MulAction.orbitRel G α) := Quotient.mk''
  let _ : Fintype (Quotient (MulAction.orbitRel G α)) := Fintype.ofFinite _
  rw [tsum_fintype, ← Fintype.sum_fiberwise π f]
  refine Finset.sum_congr rfl fun orb _ ↦ ?_
  rw [hW orb]
  have hconst (a : {x : α // π x = orb}) : f a.1 = f orb.out := by
    have hrel : π a.1 = π orb.out := a.2.trans (Quotient.out_eq' orb).symm
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact hrel)
    rw [← hg, hf]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
  congr 1
  let Stab := MulAction.stabilizer G orb.out
  have hs_mem (g : G) : π (g • orb.out) = orb :=
    (Quotient.sound (s := MulAction.orbitRel G α) (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)).trans
      (Quotient.out_eq' orb)
  have h_ex (x : {y : α // π y = orb}) : ∃ g : G, g • orb.out = x.1 :=
    MulAction.mem_orbit_iff.mp (Quotient.exact (x.2.trans (Quotient.out_eq' orb).symm))
  let e : G ⧸ Stab ≃ {y : α // π y = orb} :=
    { toFun := Quotient.lift (fun g : G ↦ ⟨g • orb.out, hs_mem g⟩) fun g₁ g₂ h ↦ Subtype.ext (by
        have h12 : g₁⁻¹ * g₂ ∈ Stab := QuotientGroup.leftRel_apply.mp h
        rw [MulAction.mem_stabilizer_iff] at h12
        calc g₁ • orb.out = g₁ • ((g₁⁻¹ * g₂) • orb.out) := by rw [h12]
          _ = g₂ • orb.out := by rw [← mul_smul]; simp)
      invFun := fun x ↦ QuotientGroup.mk (h_ex x).choose
      left_inv := Quotient.ind fun g ↦ QuotientGroup.eq.mpr (by
        change (h_ex ⟨g • orb.out, hs_mem g⟩).choose⁻¹ * g ∈ Stab
        have hsp : g • orb.out = (h_ex ⟨g • orb.out, hs_mem g⟩).choose • orb.out :=
          (h_ex ⟨g • orb.out, hs_mem g⟩).choose_spec.symm
        rw [MulAction.mem_stabilizer_iff, mul_smul]
        exact (congrArg ((h_ex ⟨g • orb.out, hs_mem g⟩).choose⁻¹ • ·) hsp).trans
          (inv_smul_smul _ _))
      right_inv := fun x ↦ Subtype.ext (h_ex x).choose_spec }
  exact congrArg Nat.cast (Nat.card_congr e)

lemma mem_centralizer_diag_iff {K : Type*} [Field K]
    {δ : GL (Fin 2) K} {lam₁ lam₂ : K} (hne : lam₁ ≠ lam₂)
    (hδ : δ.1 = Matrix.diagonal ![lam₁, lam₂]) (z : GL (Fin 2) K) :
    z ∈ Subgroup.centralizer {δ} ↔ z.1 0 1 = 0 ∧ z.1 1 0 = 0 := by
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  constructor
  · intro hz
    have h1 := congrArg Units.val hz
    rw [Units.val_mul, Units.val_mul, hδ] at h1
    have h01 := congrFun (congrFun h1 0) 1
    have h10 := congrFun (congrFun h1 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
    have ha : (lam₁ - lam₂) * z.1 0 1 = 0 := by linear_combination h01
    have hb : (lam₂ - lam₁) * z.1 1 0 = 0 := by linear_combination h10
    exact ⟨(mul_eq_zero.mp ha).resolve_left (sub_ne_zero.mpr hne),
      (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr hne.symm)⟩
  · rintro ⟨h01, h10⟩
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    rw [Units.val_mul, Units.val_mul, hδ]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10] <;> ring

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
