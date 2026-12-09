module

public import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP15
import Lib.HilbertGalois.Quaternion.GL2EllipticSign
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP02
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP03
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP06
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP11
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP12
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix NNReal nonZeroDivisors NumberField

namespace Lib.HilbertGalois.ITF

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma indefEllFactor_neg_centralizer (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ) (hw₀ : 3 ≤ w.k τ₀)
    (K : Subgroup D.QuatAdelic) (hZ : IndefCentralCompat D τ₀ w K)
    {γ₀ t : D.Carrierˣ} (hγ₀ : IsIndefElliptic D τ₀ γ₀)
    (ht : t ∈ quatProjCentralizer D K γ₀) (ht_neg : detSignD D τ₀ t = -1) :
    indefEllFactor D τ₀ hsplit w (t * γ₀ * t⁻¹) = indefEllFactor D τ₀ hsplit w γ₀ := by
  have hz_mem : t * γ₀ * t⁻¹ * γ₀⁻¹ ∈ D.centerUnitsIn K := ht
  obtain ⟨a, ha⟩ := hz_mem.1
  have ht_eq : t * γ₀ * t⁻¹ = D.centerUnitsHom a * γ₀ := by
    have h1 : t * γ₀ * t⁻¹ * γ₀⁻¹ = D.centerUnitsHom a := ha.symm
    rw [← h1]; group
  have haK : D.centerUnitsHom a ∈ D.centerUnitsIn K := ha ▸ hz_mem
  have ha2 : (a : F) ^ 2 = 1 := by
    have hn1 := nrd_conj_eq D t γ₀
    have hn2 : D.nrd (D.centerUnitsHom a * γ₀).val = (a : F) ^ 2 * D.nrd γ₀.val := by
      change D.nrd (algebraMap F D.Carrier a.val * γ₀.val) = _
      rw [map_mul, show D.nrd (algebraMap F D.Carrier a.val) = (a : F) ^ 2 by
        simp [QuatAlg.nrd, quatNrd, sq]]
    rw [ht_eq, hn2] at hn1
    exact mul_right_cancel₀ (unit_nrd_ne_zero D γ₀) (by rw [hn1, one_mul])
  have ha_m1 : a = -1 := by
    rcases mul_eq_zero.mp (by linear_combination ha2 : ((a : F) - 1) * ((a : F) + 1) = 0) with h1 | h1
    · have ha1 : a = 1 := Units.ext (sub_eq_zero.mp h1)
      rw [ha1, map_one, one_mul] at ht_eq
      have hM_det : 0 < ((D.toGL2Real τ₀ hsplit γ₀).det : ℝ) := by
        rw [toGL2Real_det_eq]
        have h2 : (realEmb τ₀ (D.trd γ₀.val)) ^ 2 < 4 * realEmb τ₀ (D.nrd γ₀.val) := hγ₀
        linarith [sq_nonneg (realEmb τ₀ (D.trd γ₀.val))]
      have hM_tr : (Matrix.trace (D.toGL2Real τ₀ hsplit γ₀).val) ^ 2 <
          4 * ((D.toGL2Real τ₀ hsplit γ₀).det : ℝ) := by
        rw [toGL2Real_det_eq, toGL2Real_tr_eq]; exact hγ₀
      have hprod := real_elliptic_conj_one_zero_sign hM_det hM_tr (D.toGL2Real τ₀ hsplit t)
      rw [← map_inv, ← map_mul, ← map_mul, ht_eq, toGL2Real_det_eq] at hprod
      have hc_ne : (D.toGL2Real τ₀ hsplit γ₀).1 1 0 ≠ 0 := real_elliptic_one_zero_ne_zero hM_det hM_tr
      have ht_pos : 0 < realEmb τ₀ (D.nrd t.val) := by
        have hsq : 0 < (D.toGL2Real τ₀ hsplit γ₀).1 1 0 * (D.toGL2Real τ₀ hsplit γ₀).1 1 0 :=
          mul_self_pos.mpr hc_ne
        nlinarith only [hprod, hsq]
      have hds : detSignD D τ₀ t = 1 := by
        change (if 0 < realEmb τ₀ (D.nrd t.val) then (1 : ℤˣ) else -1) = 1
        simp [ht_pos]
      rw [ht_neg] at hds; exact absurd hds (by decide)
    · exact Units.ext (eq_neg_of_add_eq_zero_left h1)
  rw [ha_m1] at ht_eq haK
  have htr0 : D.trd γ₀.val = 0 := by
    have htr1 := trd_conj_eq D t γ₀
    have htr2 : D.trd (D.centerUnitsHom (-1) * γ₀).val = -D.trd γ₀.val := by
      change D.trd (algebraMap F D.Carrier ((-1 : Fˣ) : F) * γ₀.val) = _
      rw [Algebra.algebraMap_eq_smul_one, Units.val_neg, Units.val_one, neg_one_smul, neg_mul, one_mul, map_neg]
    rw [ht_eq, htr2] at htr1
    have htr_two : (2 : F) * D.trd γ₀.val = 0 := by linear_combination -htr1
    exact (mul_eq_zero.mp htr_two).resolve_left two_ne_zero
  have hang : indefEllAngle D τ₀ γ₀ = Real.pi / 2 := by
    simp [indefEllAngle, htr0]
  rw [indefEllFactor_conj D τ₀ hsplit w hγ₀ t, ht_neg]
  rcases Nat.even_or_odd (w.k τ₀) with heven | hodd
  · simp only [indefEllFactorSigned, indefEllFactor, hang, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one]
    congr 1
    have h1 : (-1 : ℝ) * (if 0 < (D.toGL2Real τ₀ hsplit γ₀).1 1 0 then (1 : ℝ) else -1) * (Real.pi / 2) =
        -((if 0 < (D.toGL2Real τ₀ hsplit γ₀).1 1 0 then (1 : ℝ) else -1) * (Real.pi / 2)) := by ring
    by_cases hp : 0 < (D.toGL2Real τ₀ hsplit γ₀).1 1 0
    · simp [hp, ellOrbital1D_neg_pi_div_two hw₀, Even.neg_one_pow heven]
    · simp [hp, ellOrbital1D_neg_pi_div_two hw₀, Even.neg_one_pow heven]
  · have htr_zero : LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ₀) = 0 := by
      have hZ_m1 := hZ (-1) haK
      have hpow_m1 : ((realEmb τ₀ ((-1 : Fˣ) : F) : ℂ) ^ ((2 : ℤ) - 2 * w.detPow τ₀ - (w.k τ₀ : ℤ))) = -1 := by
        rw [show (realEmb τ₀ ((-1 : Fˣ) : F) : ℂ) = (-1 : ℂ) by simp,
          show (2 : ℤ) - 2 * w.detPow τ₀ - (w.k τ₀ : ℤ) = 2 * (1 - w.detPow τ₀) + (-(w.k τ₀ : ℤ)) by ring,
          zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul,
          zpow_neg, zpow_natCast, Odd.neg_one_pow hodd, inv_neg, inv_one]
      rw [hpow_m1] at hZ_m1
      have htr_lhs : LinearMap.trace ℂ (IndefWeightSpace F τ₀ w)
          ((-1 : ℂ) • LinearMap.id (R := ℂ) (M := IndefWeightSpace F τ₀ w)) =
          -(∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (w.k τ.1 - 1 : ℂ)) := by
        rw [map_smul, LinearMap.trace_id,
          Module.finrank_eq_card_basis (Pi.basisFun ℂ (∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1))),
          Fintype.card_pi]
        simp only [Fintype.card_fin, smul_eq_mul, neg_mul, one_mul, Nat.cast_prod]
        congr 1; refine Finset.prod_congr rfl fun τ _ ↦ ?_
        have h2 := hw τ.1
        rw [show w.k τ.1 - 2 + 1 = w.k τ.1 - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
      have htr_rhs : LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w (D.centerUnitsHom (-1))) =
          (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (w.k τ.1 - 1 : ℂ)) *
            (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (-1 : ℂ) ^ (w.k τ.1)) := by
        rw [indefWeightRep_trace_eq]
        have hdet1 (τ : {τ : InfinitePlace F // τ ≠ τ₀}) :
            (D.toGL2Complex τ.1 (D.centerUnitsHom (-1))).val =
              (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [QuatAlg.toGL2Complex, QuatAlg.centerUnitsHom, quatMap, quatComplexSplit]
        have hdet_eq (τ : {τ : InfinitePlace F // τ ≠ τ₀}) :
            ((D.toGL2Complex τ.1 (D.centerUnitsHom (-1))).det.val) ^ w.detPow τ.1 = 1 := by
          have hd : (D.toGL2Complex τ.1 (D.centerUnitsHom (-1))).det.val = 1 := by
            rw [Matrix.GeneralLinearGroup.val_det_apply, hdet1 τ, Matrix.det_smul]; simp
          rw [hd, one_zpow]
        have hsym_eq (τ : {τ : InfinitePlace F // τ ≠ τ₀}) :
            Matrix.trace (symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 (D.centerUnitsHom (-1))).val) =
              (w.k τ.1 - 1 : ℂ) * (-1 : ℂ) ^ (w.k τ.1) := by
          rw [hdet1 τ, symMatrix_smul_trace', show (1 : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 0, 1] by
            ext i j; fin_cases i <;> fin_cases j <;> simp, trace_symMatrix_diag']
          simp only [one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have h2 := hw τ.1
          rw [show w.k τ.1 - 2 + 1 = w.k τ.1 - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one, mul_comm]
          congr 1
          conv_rhs => rw [show w.k τ.1 = (w.k τ.1 - 2) + 2 by omega, pow_add]; simp
        simp_rw [hdet_eq, Finset.prod_const_one, one_mul, hsym_eq, Finset.prod_mul_distrib]
      have hdim_ne : (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (w.k τ.1 - 1 : ℂ)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun τ _ ↦ ?_
        have h2 := hw τ.1
        have hpos : (1 : ℝ) ≤ (w.k τ.1 : ℝ) - 1 := by
          have : (2 : ℝ) ≤ w.k τ.1 := Nat.ofNat_le_cast.mpr h2
          linarith only [this]
        exact fun h0 ↦ by
          have := congrArg Complex.re h0
          simp at this; linarith only [this, hpos]
      have hprod_m1 : ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (-1 : ℂ) ^ (w.k τ.1) = -1 := by
        have heq := congrArg (LinearMap.trace ℂ (IndefWeightSpace F τ₀ w)) hZ_m1
        rw [htr_lhs, htr_rhs] at heq
        exact mul_left_cancel₀ hdim_ne (by linear_combination -heq)
      have hex_odd : ∃ τ₁ : {τ : InfinitePlace F // τ ≠ τ₀}, Odd (w.k τ₁.1) := by
        by_contra h0; push Not at h0
        have hev (τ : {τ : InfinitePlace F // τ ≠ τ₀}) : (-1 : ℂ) ^ (w.k τ.1) = 1 :=
          (h0 τ).neg_one_pow
        simp_rw [hev, Finset.prod_const_one] at hprod_m1
        norm_num at hprod_m1
      obtain ⟨τ₁, hτ₁_odd⟩ := hex_odd
      have h2_τ₁ := hw τ₁.1
      have hodd_sub : Odd (w.k τ₁.1 - 2) := by
        rcases hτ₁_odd with ⟨m, hm⟩
        have hm1 : 1 ≤ m := by omega
        exact ⟨m - 1, by omega⟩
      have hsym0 := (trace_symMatrix_ram D τ₁.1 (hcurve.2 τ₁.1 τ₁.2) (w.k τ₁.1 - 2) γ₀).2 htr0 hodd_sub
      have hprod0 : ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
          Matrix.trace (symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ₀).val) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ τ₁) hsym0
      rw [indefWeightRep_trace_eq, hprod0, mul_zero]
    simp [indefEllFactorSigned, indefEllFactor, htr_zero]

abbrev QuatPTGroup (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (δ : D.Carrierˣ) : Type _ :=
  quatProjCentralizer D K δ ⧸ (D.centerUnitsIn K).subgroupOf (quatProjCentralizer D K δ)

instance instNormal_centerUnitsIn_subgroupOf_quatPT (D : QuatAlg F)
    (K : Subgroup D.QuatAdelic) (δ : D.Carrierˣ) :
    ((D.centerUnitsIn K).subgroupOf (quatProjCentralizer D K δ)).Normal :=
  Subgroup.Normal.subgroupOf (D.instNormal_centerUnitsIn K) _

@[instance_reducible]
def quatPTSignAction (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) (δ : D.Carrierˣ) :
    MulAction (QuatPTGroup D K δ) ℤˣ where
  smul t ε := Quotient.liftOn' t (fun t₀ ↦ detSignD D τ₀ t₀.1 * ε) fun t₁ t₂ h ↦ by
    have hz : (t₁⁻¹ * t₂).1 ∈ D.centerUnitsIn K := Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h)
    have h1 := detSignD_centerUnits D τ₀ hz.1
    rw [show (t₁⁻¹ * t₂).1 = t₁.1⁻¹ * t₂.1 from rfl, map_mul, map_inv, inv_mul_eq_one] at h1
    rw [h1]
  one_smul ε := by change detSignD D τ₀ 1 * ε = ε; simp
  mul_smul t₁ t₂ ε := QuotientGroup.induction_on t₁ fun a₁ ↦ QuotientGroup.induction_on t₂ fun a₂ ↦ by
    change detSignD D τ₀ (a₁.1 * a₂.1) * ε = detSignD D τ₀ a₁.1 * (detSignD D τ₀ a₂.1 * ε)
    rw [map_mul, mul_assoc]

@[instance_reducible]
def quatPTCosetAction (D : QuatAlg F)
    (K : Subgroup D.QuatAdelic) (δ : D.Carrierˣ) :
    MulAction (QuatPTGroup D K δ) (D.QuatAdelic ⧸ K) where
  smul t q := Quotient.liftOn' t (fun t₀ ↦ Quotient.liftOn' q
    (fun g ↦ QuotientGroup.mk (D.diagEmb t₀.1 * g)) fun g₁ g₂ h ↦ by
      apply QuotientGroup.eq.mpr
      have hg : g₁⁻¹ * g₂ ∈ K := QuotientGroup.leftRel_apply.mp h
      simpa [mul_assoc] using hg)
    fun t₁ t₂ h ↦ by
      induction q using QuotientGroup.induction_on with
      | H g =>
        apply QuotientGroup.eq.mpr
        have hz : (t₁⁻¹ * t₂).1 ∈ D.centerUnitsIn K := Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h)
        obtain ⟨az, haz⟩ := hz.1
        have hcomm : g⁻¹ * D.diagEmb (t₁⁻¹ * t₂).1 * g = D.diagEmb (t₁⁻¹ * t₂).1 := by
          rw [show D.diagEmb (t₁⁻¹ * t₂).1 = D.diagEmb (D.centerUnitsHom az) from
              congrArg D.diagEmb haz.symm,
            mul_assoc g⁻¹, ← diagEmb_centerUnitsHom_comm D az g]; group
        rw [show (D.diagEmb t₁.1 * g)⁻¹ * (D.diagEmb t₂.1 * g) = g⁻¹ * D.diagEmb (t₁⁻¹ * t₂).1 * g by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]; group, hcomm]
        exact hz.2
  one_smul q := QuotientGroup.induction_on q fun g ↦ by
    change QuotientGroup.mk (D.diagEmb 1 * g) = QuotientGroup.mk g; simp
  mul_smul t₁ t₂ q := QuotientGroup.induction_on t₁ fun a₁ ↦ QuotientGroup.induction_on t₂ fun a₂ ↦
    QuotientGroup.induction_on q fun g ↦ by
      change QuotientGroup.mk (D.diagEmb (a₁.1 * a₂.1) * g) =
        QuotientGroup.mk (D.diagEmb a₁.1 * (D.diagEmb a₂.1 * g))
      rw [map_mul, mul_assoc]

@[instance_reducible]
def quatPTPairAction (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) (δ : D.Carrierˣ) :
    MulAction (QuatPTGroup D K δ) (ℤˣ × (D.QuatAdelic ⧸ K)) :=
  let _ := quatPTSignAction D τ₀ K δ
  let _ := quatPTCosetAction D K δ
  Prod.mulAction

omit [IsTotallyReal F] in
lemma quatEllDoubleCoset_inv (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    {γ₀ : D.Carrierˣ} {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    {g₁ g₂ : D.QuatAdelic} (hrel : (quatEllDoubleCosetSetoid D K γ₀).r g₁ g₂) :
    φ (g₁⁻¹ * D.diagEmb γ₀ * g₁) = φ (g₂⁻¹ * D.diagEmb γ₀ * g₂) ∧
      quatEllStabCard D K γ₀ g₁ = quatEllStabCard D K γ₀ g₂ := by
  obtain ⟨t, u, hg⟩ := hrel
  have ht_inv : t.1⁻¹ * γ₀ * t.1 * γ₀⁻¹ ∈ D.centerUnitsIn K := (quatProjCentralizer D K γ₀).inv_mem t.2
  obtain ⟨a, ha⟩ := ht_inv.1
  have haK : D.diagEmb (D.centerUnitsHom a) ∈ K := ha ▸ ht_inv.2
  have hconj : t.1⁻¹ * γ₀ * t.1 = D.centerUnitsHom a * γ₀ := by
    have h1 : t.1⁻¹ * γ₀ * t.1 * γ₀⁻¹ = D.centerUnitsHom a := ha.symm
    rw [← h1]; group
  have hφ_eq : φ (g₂⁻¹ * D.diagEmb γ₀ * g₂) = φ (g₁⁻¹ * D.diagEmb γ₀ * g₁) := by
    have heq : g₂⁻¹ * D.diagEmb γ₀ * g₂ =
        u.1⁻¹ * (g₁⁻¹ * D.diagEmb γ₀ * g₁) * u.1 * D.diagEmb (D.centerUnitsHom a) := by
      calc g₂⁻¹ * D.diagEmb γ₀ * g₂
          = (u.1⁻¹ * g₁⁻¹ * D.diagEmb t.1⁻¹) * D.diagEmb γ₀ * (D.diagEmb t.1 * g₁ * u.1) := by
            rw [hg, mul_inv_rev, mul_inv_rev, map_inv]; group
        _ = u.1⁻¹ * (g₁⁻¹ * D.diagEmb (t.1⁻¹ * γ₀ * t.1) * g₁) * u.1 := by
            simp only [map_mul]; group
        _ = u.1⁻¹ * (g₁⁻¹ * (D.diagEmb (D.centerUnitsHom a) * D.diagEmb γ₀) * g₁) * u.1 := by
            rw [hconj, map_mul]
        _ = u.1⁻¹ * (g₁⁻¹ * D.diagEmb γ₀ * g₁) * u.1 * D.diagEmb (D.centerUnitsHom a) := by
            simp only [mul_assoc, ← diagEmb_centerUnitsHom_comm D a]
    rw [heq, hφ.2.1 _ haK, hφ.2.1 _ u.2, hφ.1 _ (K.inv_mem u.2)]
  refine ⟨hφ_eq.symm, ?_⟩
  let S₁ := quatProjCentralizer D K γ₀ ⊓ (K.map (MulAut.conj g₁).toMonoidHom).comap D.diagEmb
  let S₂ := quatProjCentralizer D K γ₀ ⊓ (K.map (MulAut.conj g₂).toMonoidHom).comap D.diagEmb
  have hmem {s : D.Carrierˣ} : s ∈ S₂ ↔ t.1⁻¹ * s * t.1 ∈ S₁ := by
    simp only [S₁, S₂, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine and_congr
      ⟨fun hs ↦ (quatProjCentralizer D K γ₀).mul_mem ((quatProjCentralizer D K γ₀).mul_mem
          ((quatProjCentralizer D K γ₀).inv_mem t.2) hs) t.2,
       fun hs ↦ by
         simpa [mul_assoc] using (quatProjCentralizer D K γ₀).mul_mem
           ((quatProjCentralizer D K γ₀).mul_mem t.2 hs) ((quatProjCentralizer D K γ₀).inv_mem t.2)⟩
      ⟨fun ⟨k, hk, hks⟩ ↦ ⟨u.1 * k * u.1⁻¹, K.mul_mem (K.mul_mem u.2 hk) (K.inv_mem u.2), by
        rw [map_mul, map_mul, map_inv, ← hks, hg]; group⟩,
       fun ⟨k, hk, hks⟩ ↦ ⟨u.1⁻¹ * k * u.1, K.mul_mem (K.mul_mem (K.inv_mem u.2) hk) u.2, by
        rw [hg, show D.diagEmb s = D.diagEmb t.1 * (g₁ * k * g₁⁻¹) * (D.diagEmb t.1)⁻¹ from by
          rw [hks, map_mul, map_mul, map_inv]; group]; group⟩⟩
  let toFun : S₂ → S₁ := fun s ↦ ⟨t.1⁻¹ * s.1 * t.1, hmem.mp s.2⟩
  let invFun : S₁ → S₂ := fun s ↦ ⟨t.1 * s.1 * t.1⁻¹, hmem.mpr (by simp [mul_assoc])⟩
  exact (Nat.card_congr (α := S₂ ⧸ (D.centerUnitsIn K).subgroupOf S₂)
    (β := S₁ ⧸ (D.centerUnitsIn K).subgroupOf S₁)
    { toFun := Quotient.map' toFun fun s₁ s₂ hs ↦ QuotientGroup.leftRel_apply.mpr (by
        have hs' : s₁⁻¹ * s₂ ∈ (D.centerUnitsIn K).subgroupOf S₂ := QuotientGroup.leftRel_apply.mp hs
        simpa [Subgroup.mem_subgroupOf, toFun, mul_assoc] using
          (D.instNormal_centerUnitsIn K).conj_mem _ hs' t.1⁻¹)
      invFun := Quotient.map' invFun fun s₁ s₂ hs ↦ QuotientGroup.leftRel_apply.mpr (by
        have hs' : s₁⁻¹ * s₂ ∈ (D.centerUnitsIn K).subgroupOf S₁ := QuotientGroup.leftRel_apply.mp hs
        simpa [Subgroup.mem_subgroupOf, invFun, mul_assoc] using
          (D.instNormal_centerUnitsIn K).conj_mem _ hs' t.1)
      left_inv q := by induction q using Quotient.inductionOn' with
        | h s => exact congrArg QuotientGroup.mk (Subtype.ext (by simp [toFun, invFun, mul_assoc]))
      right_inv q := by induction q using Quotient.inductionOn' with
        | h s => exact congrArg QuotientGroup.mk (Subtype.ext (by simp [toFun, invFun, mul_assoc])) }).symm

omit [IsTotallyReal F] in
lemma stabilizer_quatPT_coset_card (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    {γ₀ : D.Carrierˣ} (q : D.QuatAdelic ⧸ K) :
    let _ := quatPTCosetAction D K γ₀
    Nat.card (MulAction.stabilizer (QuatPTGroup D K γ₀) q) = quatEllStabCard D K γ₀ q.out := by
  let _ := quatPTCosetAction D K γ₀
  let PT := QuatPTGroup D K γ₀
  let S := quatProjCentralizer D K γ₀ ⊓ (K.map (MulAut.conj q.out).toMonoidHom).comap D.diagEmb
  have hmem (t : quatProjCentralizer D K γ₀) :
      (QuotientGroup.mk t : PT) ∈ MulAction.stabilizer PT q ↔ t.1 ∈ S := by
    rw [MulAction.mem_stabilizer_iff]
    have hq_act : (QuotientGroup.mk t : PT) • q = QuotientGroup.mk (D.diagEmb t.1 * q.out) := by
      conv_lhs => arg 2; rw [← QuotientGroup.out_eq' q]
      rfl
    rw [hq_act]
    conv_lhs => rhs; rw [← QuotientGroup.out_eq' q]
    rw [QuotientGroup.eq]
    simp only [S, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine ⟨fun hk ↦ ⟨t.2, ((D.diagEmb t.1 * q.out)⁻¹ * q.out)⁻¹, K.inv_mem hk, by group⟩,
      fun ⟨_, k, hk, hkeq⟩ ↦ ?_⟩
    rw [show (D.diagEmb t.1 * q.out)⁻¹ * q.out = k⁻¹ by
      have hk1 : q.out * k * q.out⁻¹ = D.diagEmb t.1 := hkeq
      rw [← hk1]; group]
    exact K.inv_mem hk
  let φ : S →* MulAction.stabilizer PT q :=
    { toFun := fun t ↦ ⟨QuotientGroup.mk ⟨t.1, t.2.1⟩, (hmem _).mpr t.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
  let f : S ⧸ (D.centerUnitsIn K).subgroupOf S → MulAction.stabilizer PT q :=
    QuotientGroup.lift ((D.centerUnitsIn K).subgroupOf S) φ fun t ht ↦ Subtype.ext
      (QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr (by
        simpa using (D.centerUnitsIn K).inv_mem (Subgroup.mem_subgroupOf.mp ht))))
  refine (Nat.card_congr (Equiv.ofBijective f ⟨fun x y hxy ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩)).symm
  · induction x using QuotientGroup.induction_on with
    | H a => induction y using QuotientGroup.induction_on with
      | H b =>
        have h1 : (QuotientGroup.mk ⟨a.1, a.2.1⟩ : PT) = QuotientGroup.mk ⟨b.1, b.2.1⟩ :=
          congrArg Subtype.val hxy
        have h2 : (⟨a.1, a.2.1⟩ : quatProjCentralizer D K γ₀)⁻¹ * ⟨b.1, b.2.1⟩ ∈
            (D.centerUnitsIn K).subgroupOf (quatProjCentralizer D K γ₀) :=
          QuotientGroup.eq.mp h1
        exact QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr (Subgroup.mem_subgroupOf.mp h2))
  · induction t using QuotientGroup.induction_on with
    | H t => exact ⟨QuotientGroup.mk ⟨t.1, (hmem t).mp ht⟩, Subtype.ext rfl⟩

lemma exists_decomp_quat (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    (ε : ℤˣ) (q : D.QuatAdelic ⧸ K) :
    ∃ (c : IndefDoubleCoset D τ₀ K) (s : D.Carrierˣ) (u : K),
      detSignD D τ₀ s = ε ∧ D.diagEmb s * c.out * u.1 = q.out := by
  obtain ⟨s₀, hs₀⟩ := detSignD_surjective D τ₀ hsplit hcurve hg ε
  let g : D.QuatAdelic := (D.diagEmb s₀)⁻¹ * q.out
  let c : IndefDoubleCoset D τ₀ K := Quotient.mk (indefDoubleCosetSetoid D τ₀ K) g
  obtain ⟨γ, u, hgu⟩ := Quotient.exact (Quotient.out_eq c)
  have hplus_sign : detSignD D τ₀ γ.1 = 1 := by
    have hγ2 : 0 < realEmb τ₀ (D.nrd γ.1.val) := γ.2
    change (if 0 < realEmb τ₀ (D.nrd γ.1.val) then (1 : ℤˣ) else -1) = 1
    simp [hγ2]
  refine ⟨c, s₀ * γ.1, u, by rw [map_mul, hs₀, hplus_sign, mul_one], ?_⟩
  have h1 : D.diagEmb γ.1 * (c.out * u.1) = (D.diagEmb s₀)⁻¹ * q.out := by
    simpa [g, mul_assoc] using hgu.symm
  change D.diagEmb (s₀ * γ.1) * c.out * u.1 = q.out
  rw [map_mul, mul_assoc, mul_assoc (D.diagEmb s₀), h1]; group

noncomputable def decompOfQuatSub (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    (p : ℤˣ × (D.QuatAdelic ⧸ K)) :
    {d : IndefDoubleCoset D τ₀ K × D.Carrierˣ × K //
      detSignD D τ₀ d.2.1 = p.1 ∧ D.diagEmb d.2.1 * d.1.out * d.2.2.1 = p.2.out} :=
  let h := exists_decomp_quat D τ₀ hsplit hcurve hg K p.1 p.2
  ⟨(h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose),
    h.choose_spec.choose_spec.choose_spec⟩

abbrev decompOfQuat (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    (p : ℤˣ × (D.QuatAdelic ⧸ K)) : IndefDoubleCoset D τ₀ K × D.Carrierˣ × K :=
  (decompOfQuatSub D τ₀ hsplit hcurve hg K p).1

lemma decompOfQuat_spec (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    (p : ℤˣ × (D.QuatAdelic ⧸ K)) :
    let d := decompOfQuat D τ₀ hsplit hcurve hg K p
    detSignD D τ₀ d.2.1 = p.1 ∧ D.diagEmb d.2.1 * d.1.out * d.2.2.1 = p.2.out :=
  (decompOfQuatSub D τ₀ hsplit hcurve hg K p).2

end Lib.HilbertGalois.ITF
