module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP11
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP17
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section OrbitalMatching

omit [IsTotallyReal F] in
lemma mem_localIntGL_iff_det (v₀ : New.FinPlace F) (g : GL (Fin 2) (New.LocField v₀)) :
    g ∈ New.localIntGL (Fin 2) v₀ ↔
      (∀ i j : Fin 2, Valued.v (g.1 i j) ≤ 1) ∧ Valued.v (g.det : New.LocField v₀) = 1 := by
  rw [mem_localIntGL_iff]
  constructor
  · rintro ⟨hg, hginv⟩
    refine ⟨hg, le_antisymm ?_ ?_⟩
    · rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      exact (Valuation.map_sub _ _ _).trans (max_le
        ((map_mul Valued.v _ _).trans_le (mul_le_one' (hg 0 0) (hg 1 1)))
        ((map_mul Valued.v _ _).trans_le (mul_le_one' (hg 0 1) (hg 1 0))))
    · have hdet_inv : Valued.v (g.inv.det) ≤ 1 := by
        rw [Matrix.det_fin_two]
        exact (Valuation.map_sub _ _ _).trans (max_le
          ((map_mul Valued.v _ _).trans_le (mul_le_one' (hginv 0 0) (hginv 1 1)))
          ((map_mul Valued.v _ _).trans_le (mul_le_one' (hginv 0 1) (hginv 1 0))))
      have h1 : Valued.v (g.det : New.LocField v₀) * Valued.v g.inv.det = 1 := by
        rw [Matrix.GeneralLinearGroup.val_det_apply, ← map_mul, ← Matrix.det_mul,
          g.val_inv, Matrix.det_one, map_one]
      by_contra! hlt
      have hle : Valued.v (g.det : New.LocField v₀) * Valued.v g.inv.det ≤
          Valued.v (g.det : New.LocField v₀) := mul_le_of_le_one_right zero_le hdet_inv
      rw [h1] at hle; exact absurd hle (not_le_of_gt hlt)
  · rintro ⟨hg, hdet⟩
    refine ⟨hg, fun i j ↦ ?_⟩
    have hginv : g.inv = (g.det : New.LocField v₀)⁻¹ • g.1.adjugate := by
      have hmul_adj : g.1 * ((g.det : New.LocField v₀)⁻¹ • g.1.adjugate) = 1 := by
        rw [Matrix.mul_smul, Matrix.mul_adjugate, ← Matrix.GeneralLinearGroup.val_det_apply,
          smul_smul, inv_mul_cancel₀ g.det.ne_zero, one_smul]
      calc g.inv = g.inv * (g.1 * ((g.det : New.LocField v₀)⁻¹ • g.1.adjugate)) := by
            rw [hmul_adj, Matrix.mul_one]
        _ = (g.inv * g.1) * ((g.det : New.LocField v₀)⁻¹ • g.1.adjugate) := (Matrix.mul_assoc _ _ _).symm
        _ = (g.det : New.LocField v₀)⁻¹ • g.1.adjugate := by rw [g.inv_val, Matrix.one_mul]
    rw [hginv, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hdet, inv_one, one_mul]
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> exact hg _ _

omit [IsTotallyReal F] in
lemma mem_localIntGL_of_entries (v₀ : New.FinPlace F) {g : GL (Fin 2) (New.LocField v₀)}
    (h00 : Valued.v (g.1 0 0) ≤ 1) (h01 : Valued.v (g.1 0 1) ≤ 1)
    (h10 : Valued.v (g.1 1 0) ≤ 1) (h11 : Valued.v (g.1 1 1) ≤ 1)
    (hdet : Valued.v (g.det : New.LocField v₀) = 1) :
    g ∈ New.localIntGL (Fin 2) v₀ := by
  rw [mem_localIntGL_iff_det]
  refine ⟨fun i j ↦ ?_, hdet⟩
  fin_cases i <;> fin_cases j <;> assumption

omit [IsTotallyReal F] in
lemma iwasawa_GL2_upper (v₀ : New.FinPlace F) (g : GL (Fin 2) (New.LocField v₀)) :
    ∃ (u k : GL (Fin 2) (New.LocField v₀)),
      u.1 1 0 = 0 ∧ k ∈ New.localIntGL (Fin 2) v₀ ∧ g = u * k := by
  let K := New.LocField v₀
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using g.det.ne_zero
  by_cases hle : Valued.v (g.1 1 0) ≤ Valued.v (g.1 1 1)
  · have h11 : g.1 1 1 ≠ 0 := by
      intro h0
      rw [h0, Valuation.map_zero] at hle
      have h10 : g.1 1 0 = 0 := Valued.v.zero_iff.mp (le_antisymm hle zero_le)
      exact hdet (by simp [h0, h10])
    let r : K := -(g.1 1 0 / g.1 1 1)
    have hr : Valued.v r ≤ 1 := by
      rw [Valuation.map_neg, map_div₀]
      exact div_le_one_of_le₀ hle zero_le
    let t : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![(1 : K), 0; r, 1]
      (by simp [Matrix.det_fin_two])
    have ht : t ∈ New.localIntGL (Fin 2) v₀ :=
      mem_localIntGL_of_entries v₀ (by simp [t]) (by simp [t]) (by simpa [t] using hr)
        (by simp [t]) (by simp [t])
    refine ⟨g * t, t⁻¹, ?_, (New.localIntGL (Fin 2) v₀).inv_mem ht, (mul_inv_cancel_right g t).symm⟩
    change (g.1 * t.1) 1 0 = 0
    simp only [t, gl_mk''_val, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
    dsimp [r]; rw [mul_neg, mul_div_cancel₀ _ h11, add_neg_cancel]
  · have hlt : Valued.v (g.1 1 1) < Valued.v (g.1 1 0) := lt_of_not_ge hle
    have h10 : g.1 1 0 ≠ 0 := fun h0 ↦ by rw [h0, Valuation.map_zero] at hlt; exact not_lt_of_ge zero_le hlt
    let r : K := -(g.1 1 1 / g.1 1 0)
    have hr : Valued.v r ≤ 1 := by
      rw [Valuation.map_neg, map_div₀]
      exact div_le_one_of_le₀ hlt.le zero_le
    let S : GL (Fin 2) K :=
      Matrix.GeneralLinearGroup.mk'' !![(0 : K), 1; 1, 0] (by simp [Matrix.det_fin_two])
    have hS : S ∈ New.localIntGL (Fin 2) v₀ :=
      mem_localIntGL_of_entries v₀ (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
    let t : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![(1 : K), 0; r, 1]
      (by simp [Matrix.det_fin_two])
    have ht : t ∈ New.localIntGL (Fin 2) v₀ :=
      mem_localIntGL_of_entries v₀ (by simp [t]) (by simp [t]) (by simpa [t] using hr)
        (by simp [t]) (by simp [t])
    refine ⟨g * (S * t), (S * t)⁻¹, ?_,
      (New.localIntGL (Fin 2) v₀).inv_mem ((New.localIntGL (Fin 2) v₀).mul_mem hS ht),
      (mul_inv_cancel_right g (S * t)).symm⟩
    change (g.1 * (S.1 * t.1)) 1 0 = 0
    simp only [S, t, gl_mk''_val, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add, mul_one, one_mul]
    dsimp [r]; field_simp [h10]; ring

omit [IsTotallyReal F] in
lemma v_unit_eq_one (v₀ : New.FinPlace F) (u : (New.LocInt v₀)ˣ) :
    Valued.v (u.1 : New.LocField v₀) = 1 := by
  have h1 : Valued.v (u.1 : New.LocField v₀) * Valued.v (u⁻¹.1 : New.LocField v₀) = 1 := by
    rw [← map_mul]; change Valued.v ((u * u⁻¹ : (New.LocInt v₀)ˣ).1.1) = 1; simp
  refine le_antisymm (New.mem_LocInt.mp u.1.2) ?_
  by_contra! hlt
  have hle : Valued.v (u.1 : New.LocField v₀) * Valued.v (u⁻¹.1 : New.LocField v₀) ≤
      Valued.v (u.1 : New.LocField v₀) :=
    mul_le_of_le_one_right zero_le (New.mem_LocInt.mp u⁻¹.1.2)
  rw [h1] at hle
  exact absurd hle (not_le_of_gt hlt)

omit [IsTotallyReal F] in
lemma v_add_eq_right_of_lt {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    [Valued K Γ₀] {a b : K} (hlt : Valued.v a < Valued.v b) :
    Valued.v (a + b) = Valued.v b := by
  refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le hlt.le le_rfl)) ?_
  by_contra! h
  have h1 : Valued.v ((a + b) - a) ≤ max (Valued.v (a + b)) (Valued.v a) :=
    Valuation.map_sub _ _ _
  rw [add_sub_cancel_left] at h1
  exact absurd (h1.trans_lt (max_lt h hlt)) (lt_irrefl _)

omit [IsTotallyReal F] in
lemma v_factor_varpi_unit (v₀ : New.FinPlace F) {x : New.LocField v₀} (hx : x ≠ 0) :
    ∃ (k : ℤ) (u : (New.LocInt v₀)ˣ),
      x = (New.uniformizer v₀ : New.LocField v₀) ^ k * u.1 := by
  let ϖ : New.LocField v₀ := New.uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  have hv_ne : Valued.v x ≠ 0 := Valued.v.zero_iff.not.mpr hx
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hv_ne
  let k : ℤ := -(Multiplicative.toAdd g)
  have hvk : Valued.v x = WithZero.exp (-k) := by
    rw [← hg]; dsimp [k]; rw [neg_neg]; rfl
  have hu_v : Valued.v (ϖ ^ (-k) * x) = 1 := by
    rw [map_mul, v_varpi_zpow, hvk, ← WithZero.exp_add]; simp
  let u_int : New.LocInt v₀ := ⟨ϖ ^ (-k) * x, New.mem_LocInt.mpr hu_v.le⟩
  let u_inv : New.LocInt v₀ := ⟨(ϖ ^ (-k) * x)⁻¹, New.mem_LocInt.mpr (by rw [map_inv₀, hu_v, inv_one])⟩
  have hne0 : ϖ ^ (-k) * x ≠ 0 := mul_ne_zero (zpow_ne_zero _ hϖ_ne) hx
  let u : (New.LocInt v₀)ˣ :=
    ⟨u_int, u_inv, Subtype.ext (mul_inv_cancel₀ hne0), Subtype.ext (inv_mul_cancel₀ hne0)⟩
  refine ⟨k, u, ?_⟩
  change x = ϖ ^ k * (ϖ ^ (-k) * x)
  rw [← mul_assoc, ← zpow_add₀ hϖ_ne, add_neg_cancel, zpow_zero, one_mul]

omit [IsTotallyReal F] in
lemma card_locInt_quot_pow (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)] (n : ℕ) :
    Nat.card (New.LocInt v₀ ⧸ locIntPowAdd v₀ n) = v₀.q ^ n := by
  let R := New.LocInt v₀
  let K := New.LocField v₀
  let ϖ : K := New.uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  induction n with
  | zero =>
    have htop : locIntPowAdd v₀ 0 = ⊤ :=
      eq_top_iff.mpr fun r _ ↦ by simpa [locIntPowAdd] using New.mem_LocInt.mp r.property
    have : Subsingleton (R ⧸ locIntPowAdd v₀ 0) :=
      ⟨fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦ QuotientAddGroup.eq.mpr (htop ▸ trivial)⟩
    rw [pow_zero, Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, ⟨0⟩⟩
  | succ k ih =>
    have hle : locIntPowAdd v₀ (k + 1) ≤ locIntPowAdd v₀ k := fun r hr ↦
      le_trans hr (WithZero.exp_le_exp.mpr (by omega))
    let qK := (locIntPowAdd v₀ (k + 1)).addSubgroupOf (locIntPowAdd v₀ k)
    let φ : (locIntPowAdd v₀ k) →+ New.ResField v₀ :=
      { toFun := fun x ↦ IsLocalRing.residue R ⟨ϖ⁻¹ ^ k * (x.1 : K), by
          rw [New.mem_LocInt, map_mul, map_pow, map_inv₀, New.v_uniformizer]
          calc (WithZero.exp (-1 : ℤ))⁻¹ ^ k * Valued.v (x.1 : K)
              ≤ WithZero.exp (k : ℤ) * WithZero.exp (-(k : ℤ)) := by
                rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
                exact mul_le_mul_of_nonneg_left x.2 zero_le
            _ = 1 := by rw [← WithZero.exp_add]; simp⟩
        map_zero' := by
          have h0 : (⟨ϖ⁻¹ ^ k * ((0 : locIntPowAdd v₀ k).1 : K), by
              rw [New.mem_LocInt]; simp⟩ : R) = 0 := Subtype.ext (by simp)
          change IsLocalRing.residue R _ = 0
          rw [h0, map_zero]
        map_add' := fun a b ↦ by
          change IsLocalRing.residue R _ = IsLocalRing.residue R _ + IsLocalRing.residue R _
          rw [← map_add]
          congr 1; apply Subtype.ext
          change ϖ⁻¹ ^ k * ((a.1 : K) + (b.1 : K)) =
            ϖ⁻¹ ^ k * (a.1 : K) + ϖ⁻¹ ^ k * (b.1 : K)
          ring }
    have hφ_surj : Function.Surjective φ := fun c ↦ by
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
      have hmem : ϖ ^ k * (r : K) ∈ R := by
        rw [New.mem_LocInt, map_mul, map_pow, New.v_uniformizer]
        have h1 : (WithZero.exp (-1 : ℤ)) ^ k ≤ 1 := pow_le_one₀ zero_le (by simp)
        exact (mul_le_mul_of_nonneg_left (New.mem_LocInt.mp r.2) zero_le).trans (mul_one _ |>.trans_le h1)
      have hk_mem : (⟨ϖ ^ k * (r : K), hmem⟩ : R) ∈ locIntPowAdd v₀ k := by
        change Valued.v (ϖ ^ k * (r : K)) ≤ WithZero.exp (-(k : ℤ))
        rw [map_mul, map_pow, New.v_uniformizer, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
        exact mul_le_of_le_one_right zero_le (New.mem_LocInt.mp r.2)
      refine ⟨⟨⟨ϖ ^ k * (r : K), hmem⟩, hk_mem⟩, ?_⟩
      dsimp [φ]; congr 1; apply Subtype.ext
      change ϖ⁻¹ ^ k * (ϖ ^ k * (r : K)) = (r : K)
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hϖ_ne, one_pow, one_mul]
    have hφ_ker : φ.ker = qK := by
      ext x
      rw [AddMonoidHom.mem_ker]
      change IsLocalRing.residue R _ = 0 ↔ x.1 ∈ locIntPowAdd v₀ (k + 1)
      rw [residue_eq_zero_iff_v_lt_one, v_lt_one_iff_le_exp_neg_one]
      change Valued.v (ϖ⁻¹ ^ k * (x.1 : K)) ≤ WithZero.exp (-1 : ℤ) ↔
        Valued.v (x.1 : K) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ))
      rw [map_mul, map_pow, map_inv₀, New.v_uniformizer,
        show (WithZero.exp (-1 : ℤ))⁻¹ ^ k = WithZero.exp (k : ℤ) from by
          rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]]
      constructor
      · intro h
        have h' := mul_le_mul_of_nonneg_left h (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-(k : ℤ)))
        rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul,
          ← WithZero.exp_add] at h'
        exact h'.trans_eq (congrArg WithZero.exp (by omega))
      · intro h
        calc WithZero.exp (k : ℤ) * Valued.v (x.1 : K)
            ≤ WithZero.exp (k : ℤ) * WithZero.exp (-((k + 1 : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_left h zero_le
          _ = WithZero.exp (-1 : ℤ) := by rw [← WithZero.exp_add]; congr 1; omega
    have hqK_card : Nat.card (locIntPowAdd v₀ k ⧸ qK) = v₀.q := by
      rw [← hφ_ker]
      have := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
      rwa [New.card_ResField] at this
    have hqK_fin : Finite (locIntPowAdd v₀ k ⧸ qK) :=
      Finite.of_equiv _ ((QuotientAddGroup.quotientAddEquivOfEq hφ_ker.symm).toEquiv.trans
        (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv).symm
    have hk_fin : Finite (R ⧸ locIntPowAdd v₀ k) := locInt_quot_pow_finite v₀ k
    have hmul := (card_quot_add_mul (locIntPowAdd v₀ (k + 1)) (locIntPowAdd v₀ k) hle).2
    rw [hmul, hqK_card, ih, mul_comm, pow_succ]

def congUnitsSubgroup (v₀ : New.FinPlace F) (r : ℕ) : Subgroup (New.LocInt v₀)ˣ where
  carrier := {u | Valued.v ((u : New.LocField v₀) - 1) ≤ WithZero.exp (-(r : ℤ))}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have ha1 : Valued.v (a.1 : New.LocField v₀) ≤ 1 := New.mem_LocInt.mp a.1.2
    have heq : ((a * b : (New.LocInt v₀)ˣ) : New.LocField v₀) - 1 =
        (a : New.LocField v₀) * ((b : New.LocField v₀) - 1) + ((a : New.LocField v₀) - 1) := by
      push_cast; ring
    change Valued.v (((a * b : (New.LocInt v₀)ˣ) : New.LocField v₀) - 1) ≤ _
    rw [heq]
    exact (Valuation.map_add _ _ _).trans (max_le
      ((map_mul Valued.v _ _).trans_le ((mul_le_mul_of_nonneg_right ha1 zero_le).trans (by
        rw [one_mul]; exact hb))) ha)
  inv_mem' {a} ha := by
    have hai : Valued.v ((a⁻¹ : (New.LocInt v₀)ˣ) : New.LocField v₀) ≤ 1 := New.mem_LocInt.mp a⁻¹.1.2
    have heq : ((a⁻¹ : (New.LocInt v₀)ˣ) : New.LocField v₀) - 1 =
        -((a⁻¹ : (New.LocInt v₀)ˣ) : New.LocField v₀) * ((a : New.LocField v₀) - 1) := by
      have hmul : ((a⁻¹ : (New.LocInt v₀)ˣ) : New.LocField v₀) * (a : New.LocField v₀) = 1 := by
        have h1 : (a⁻¹ * a : (New.LocInt v₀)ˣ).1.1 = 1 := by rw [inv_mul_cancel]; rfl
        exact h1
      calc ((a⁻¹ : (New.LocInt v₀)ˣ) : New.LocField v₀) - 1
          = ((a⁻¹ : (New.LocInt v₀)ˣ) : New.LocField v₀) -
              ((a⁻¹ : (New.LocInt v₀)ˣ) : New.LocField v₀) * (a : New.LocField v₀) := by rw [hmul]
        _ = -((a⁻¹ : (New.LocInt v₀)ˣ) : New.LocField v₀) * ((a : New.LocField v₀) - 1) := by ring
    change Valued.v (((a⁻¹ : (New.LocInt v₀)ˣ) : New.LocField v₀) - 1) ≤ _
    rw [heq, map_mul, Valuation.map_neg]
    exact (mul_le_mul_of_nonneg_right hai zero_le).trans (by rw [one_mul]; exact ha)

end OrbitalMatching

end Lib.HilbertGalois.LDM
