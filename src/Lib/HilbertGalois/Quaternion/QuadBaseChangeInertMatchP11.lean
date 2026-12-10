module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP02
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentitySplit

lemma v_bounded_of_isCompact {K : Type} [Field K] [NumberField K] {v : New.FinPlace K}
    {S : Set (New.LocField v)} (hS : IsCompact S) :
    ∃ N : ℤ, ∀ x ∈ S, Valued.v x ≤ WithZero.exp N := by
  have h_open (k : ℤ) : IsOpen {x : New.LocField v | Valued.v x < WithZero.exp k} := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    let πk : New.LocField v := (New.uniformizer v).1 ^ (-k)
    have hπk_ne : Valued.v.restrict πk ≠ 0 :=
      mt (Valuation.restrict_eq_zero_iff Valued.v).mp
        (Valued.v.ne_zero_iff.mpr (zpow_ne_zero _ (New.uniformizer v).ne_zero))
    have h0 : {y : New.LocField v | Valued.v.restrict y < Valued.v.restrict πk} ∈
        nhds (0 : New.LocField v) :=
      (Valued.hasBasis_nhds_zero (New.LocField v) (WithZero (Multiplicative ℤ))).mem_of_mem
        (i := Units.mk0 _ hπk_ne) trivial
    have hpre := (continuous_sub_right x).continuousAt.preimage_mem_nhds (sub_self x ▸ h0)
    filter_upwards [hpre] with z hz
    change Valued.v.restrict (z - x) < Valued.v.restrict πk at hz
    rw [Valued.v.restrict_lt_iff] at hz
    have hπk_v : Valued.v πk = WithZero.exp k := by
      simp [πk, map_zpow₀, New.v_uniformizer, ← WithZero.exp_zsmul]
    rw [hπk_v] at hz
    have hsum : z = (z - x) + x := by ring
    rw [hsum]
    exact (Valuation.map_add_le_max' Valued.v _ _).trans_lt (max_lt hz hx)
  have h_cov : S ⊆ ⋃ k : ℤ, {x : New.LocField v | Valued.v x < WithZero.exp k} := by
    intro x _
    by_cases hx0 : x = 0
    · refine Set.mem_iUnion.mpr ⟨(0 : ℤ), ?_⟩
      simp [hx0]
    · obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hx0)
      refine Set.mem_iUnion.mpr ⟨Multiplicative.toAdd a + 1, ?_⟩
      change Valued.v x < WithZero.exp (Multiplicative.toAdd a + 1)
      rw [← ha, show (a : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd a) from rfl,
        WithZero.exp_lt_exp]
      omega
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover _ h_open h_cov
  by_cases hte : t.Nonempty
  · refine ⟨t.sup' hte id, fun x hx ↦ ?_⟩
    obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact le_trans (le_of_lt hxk) (WithZero.exp_le_exp.mpr (Finset.le_sup' id hk))
  · rw [Finset.not_nonempty_iff_eq_empty] at hte
    refine ⟨0, fun x hx ↦ ?_⟩
    have hmem := ht hx
    simp [hte] at hmem

noncomputable def diagGL2 {E : Type*} [Field E] (a b : Eˣ) : GL (Fin 2) E :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![a.1, b.1]) (by simp [Matrix.det_diagonal])

lemma diagGL2_val {E : Type*} [Field E] (a b : Eˣ) :
    (diagGL2 a b).1 = Matrix.diagonal ![a.1, b.1] := rfl

lemma diagGL2_mul {E : Type*} [Field E] (a₁ b₁ a₂ b₂ : Eˣ) :
    diagGL2 a₁ b₁ * diagGL2 a₂ b₂ = diagGL2 (a₁ * a₂) (b₁ * b₂) := by
  apply Units.ext; refine Matrix.ext fun i j ↦ ?_
  change ((diagGL2 a₁ b₁).1 * (diagGL2 a₂ b₂).1) i j = (diagGL2 (a₁ * a₂) (b₁ * b₂)).1 i j
  rw [diagGL2_val, diagGL2_val, diagGL2_val]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma diagGL2_inv {E : Type*} [Field E] (a b : Eˣ) :
    (diagGL2 a b)⁻¹ = diagGL2 a⁻¹ b⁻¹ := by
  have hmul : diagGL2 a b * diagGL2 a⁻¹ b⁻¹ = 1 := by
    rw [diagGL2_mul, mul_inv_cancel, mul_inv_cancel]
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [diagGL2_val]
  calc (diagGL2 a b)⁻¹ = (diagGL2 a b)⁻¹ * 1 := (mul_one _).symm
    _ = (diagGL2 a b)⁻¹ * (diagGL2 a b * diagGL2 a⁻¹ b⁻¹) := by rw [hmul]
    _ = ((diagGL2 a b)⁻¹ * diagGL2 a b) * diagGL2 a⁻¹ b⁻¹ := (mul_assoc _ _ _).symm
    _ = diagGL2 a⁻¹ b⁻¹ := by simp

lemma map_diagGL2 {E₁ E₂ : Type*} [Field E₁] [Field E₂] (f : E₁ →+* E₂) (a b : E₁ˣ) :
    Matrix.GeneralLinearGroup.map f (diagGL2 a b) =
      diagGL2 (Units.map f.toMonoidHom a) (Units.map f.toMonoidHom b) := by
  apply Units.ext; refine Matrix.ext fun i j ↦ ?_
  change f ((diagGL2 a b).1 i j) = (diagGL2 _ _).1 i j
  fin_cases i <;> fin_cases j <;> simp [diagGL2_val]

noncomputable def uMat {E : Type*} [Field E] (z : E) : GL (Fin 2) E :=
  Matrix.GeneralLinearGroup.mk'' !![1, z; 0, 1] (by simp [Matrix.det_fin_two])

lemma uMat_val {E : Type*} [Field E] (z : E) : (uMat z).1 = !![1, z; 0, 1] := rfl

lemma uMat_inv {E : Type*} [Field E] (z : E) : (uMat z)⁻¹ = uMat (-z) := by
  have hmul : uMat z * uMat (-z) = 1 := by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    change ((uMat z).1 * (uMat (-z)).1) i j = (1 : Matrix (Fin 2) (Fin 2) E) i j
    fin_cases i <;> fin_cases j <;> simp [uMat_val, Matrix.mul_apply, Fin.sum_univ_two]
  calc (uMat z)⁻¹ = (uMat z)⁻¹ * 1 := (mul_one _).symm
    _ = (uMat z)⁻¹ * (uMat z * uMat (-z)) := by rw [hmul]
    _ = ((uMat z)⁻¹ * uMat z) * uMat (-z) := (mul_assoc _ _ _).symm
    _ = uMat (-z) := by simp

lemma map_uMat {E₁ E₂ : Type*} [Field E₁] [Field E₂] (f : E₁ →+* E₂) (z : E₁) :
    Matrix.GeneralLinearGroup.map f (uMat z) = uMat (f z) := by
  apply Units.ext; refine Matrix.ext fun i j ↦ ?_
  change f ((uMat z).1 i j) = (uMat (f z)).1 i j
  fin_cases i <;> fin_cases j <;> simp [uMat_val]

lemma uMat_inv_diag_mul {E : Type*} [Field E] (a b : Eˣ) (z w : E) :
    ((uMat z)⁻¹ * diagGL2 a b * uMat w).1 =
      !![a.1, a.1 * w - b.1 * z; 0, b.1] := by
  rw [uMat_inv]
  refine Matrix.ext fun i j ↦ ?_
  have hmul (A B : Matrix (Fin 2) (Fin 2) E) (r c : Fin 2) :
      (A * B) r c = A r 0 * B 0 c + A r 1 * B 1 c := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have u1_00 : (uMat (-z)).1 0 0 = 1 := rfl
  have u1_01 : (uMat (-z)).1 0 1 = -z := rfl
  have u1_10 : (uMat (-z)).1 1 0 = 0 := rfl
  have u1_11 : (uMat (-z)).1 1 1 = 1 := rfl
  have d_00 : (diagGL2 a b).1 0 0 = a.1 := rfl
  have d_01 : (diagGL2 a b).1 0 1 = 0 := rfl
  have d_10 : (diagGL2 a b).1 1 0 = 0 := rfl
  have d_11 : (diagGL2 a b).1 1 1 = b.1 := rfl
  have u2_00 : (uMat w).1 0 0 = 1 := rfl
  have u2_01 : (uMat w).1 0 1 = w := rfl
  have u2_10 : (uMat w).1 1 0 = 0 := rfl
  have u2_11 : (uMat w).1 1 1 = 1 := rfl
  have r_00 : (!![a.1, a.1 * w - b.1 * z; 0, b.1] : Matrix (Fin 2) (Fin 2) E) 0 0 = a.1 := rfl
  have r_01 : (!![a.1, a.1 * w - b.1 * z; 0, b.1] : Matrix (Fin 2) (Fin 2) E) 0 1 = a.1 * w - b.1 * z := rfl
  have r_10 : (!![a.1, a.1 * w - b.1 * z; 0, b.1] : Matrix (Fin 2) (Fin 2) E) 1 0 = 0 := rfl
  have r_11 : (!![a.1, a.1 * w - b.1 * z; 0, b.1] : Matrix (Fin 2) (Fin 2) E) 1 1 = b.1 := rfl
  change (((uMat (-z)).1 * (diagGL2 a b).1) * (uMat w).1) i j = _
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · rw [hmul, hmul, hmul, u1_00, u1_01, d_00, d_01, d_10, d_11, u2_00, u2_10, r_00]; ring
  · obtain rfl := Fin.eq_zero j'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
    rw [hmul, hmul, hmul, u1_00, u1_01, d_00, d_01, d_10, d_11, u2_01, u2_11, r_01]; ring
  · obtain rfl := Fin.eq_zero i'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
    rw [hmul, hmul, hmul, u1_10, u1_11, d_00, d_01, d_10, d_11, u2_00, u2_10, r_10]; ring
  · obtain rfl := Fin.eq_zero i'; obtain rfl := Fin.eq_zero j'
    rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
    rw [hmul, hmul, hmul, u1_10, u1_11, d_00, d_01, d_10, d_11, u2_01, u2_11, r_11]; ring

lemma uMat_inv_diag_uMat {E : Type*} [Field E] (a b : Eˣ) (z : E) :
    ((uMat z)⁻¹ * diagGL2 a b * uMat z).1 =
      !![a.1, (a.1 - b.1) * z; 0, b.1] := by
  rw [uMat_inv_diag_mul]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · simp
  · simp; ring
  · simp
  · simp

lemma core_det_guard {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (m : ℕ) (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (hdet_ne : Valued.v δ.1.det ≠ WithZero.exp (-((2 * m : ℕ) : ℤ))) :
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let K_v := New.localIntGL (Fin 2) (w.below F)
    let Z_γ := twistedCent σ_loc γ
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField (w.below F))) := Subgroup.centralizer {δ}
    Summable (fun q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _) ↦
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      I_fn w m (q.out⁻¹ * γ * σ_loc q.out)) ∧
    Summable (fun q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _) ↦
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      J_fn (w.below F) m (q.out⁻¹ * δ * q.out)) ∧
    (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      I_fn w m (q.out⁻¹ * γ * σ_loc q.out)) =
    (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      J_fn (w.below F) m (q.out⁻¹ * δ * q.out)) := by
  intro σ_loc K_w K_v Z_γ Z_δ
  let v := w.below F
  let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
  let s_v := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)
  have hγ_det : Valued.v γ.1.det ^ 2 = Valued.v δ.1.det := by
    have hd1 : (Matrix.GeneralLinearGroup.map ι δ).1.det = ι δ.1.det := by
      simp [Matrix.det_fin_two]
    have hd2 : (σ_loc γ).1.det = New.locMap (quadExtGalAut F d).toRingHom hwσ γ.1.det := by
      simp [σ_loc, Matrix.det_fin_two]
    have hnorm_det := congrArg (fun x : GL (Fin 2) (New.LocField w) ↦ Valued.v x.1.det) hnorm
    rw [Units.val_mul, Matrix.det_mul, map_mul, hd1, hd2,
      v_locIncl_inert F hd h2 hσ hwσ hinert, v_locSigma F hwσ, ← sq] at hnorm_det
    exact hnorm_det.symm
  have hw0 : ∀ q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      I_fn w m (q.out⁻¹ * γ * σ_loc q.out) = 0 := fun q ↦ by
    dsimp only [I_fn]
    refine ite_eq_right_iff.mpr ?_
    rintro ⟨_, hdet⟩
    exfalso; apply hdet_ne
    have hdet_conj : Valued.v (q.out⁻¹ * γ * σ_loc q.out).1.det = Valued.v γ.1.det := by
      have hσ_q : (σ_loc q.out).1.det = New.locMap (quadExtGalAut F d).toRingHom hwσ q.out.1.det := by
        simp [σ_loc, Matrix.det_fin_two]
      have hq_ne : Valued.v q.out.1.det ≠ 0 := Valued.v.ne_zero_iff.mpr (Units.ne_zero q.out.det)
      rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul,
        det_val_inv_GL, map_inv₀, hσ_q, v_locSigma F hwσ, mul_right_comm, inv_mul_cancel₀ hq_ne, one_mul]
    rw [hdet_conj] at hdet
    rw [← hγ_det, hdet, ← WithZero.exp_nsmul, nsmul_eq_mul]
    congr 1; omega
  have hv0 : ∀ q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      J_fn v m (q.out⁻¹ * δ * q.out) = 0 := fun q ↦ by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hI0 : I_fn v (2 * (m - j)) (s_v⁻¹ ^ j * (q.out⁻¹ * δ * q.out)) = 0 := by
      dsimp only [I_fn]
      refine ite_eq_right_iff.mpr ?_
      rintro ⟨_, hdet⟩
      exfalso; apply hdet_ne
      have hs_det : (s_v⁻¹ ^ j).1.det = ((New.uniformizer v : New.LocField v)⁻¹) ^ (2 * j) := by
        have hs1 : s_v⁻¹ ^ j = Matrix.GeneralLinearGroup.scalar (Fin 2) ((New.uniformizer v)⁻¹ ^ j) := by
          rw [← map_inv, ← map_pow]
        rw [hs1, scalar_GL2_det, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
          ← pow_mul, mul_comm j 2]
      have hconj_det : Valued.v (q.out⁻¹ * δ * q.out).1.det = Valued.v δ.1.det := by
        have hq_ne : Valued.v q.out.1.det ≠ 0 := Valued.v.ne_zero_iff.mpr (Units.ne_zero q.out.det)
        rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul,
          det_val_inv_GL, map_inv₀, mul_right_comm, inv_mul_cancel₀ hq_ne, one_mul]
      rw [Units.val_mul, Matrix.det_mul, map_mul, hs_det, hconj_det, map_pow, map_inv₀,
        New.v_uniformizer, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul,
        mul_one] at hdet
      have h_eq : Valued.v δ.1.det =
          WithZero.exp (-(((2 * j : ℕ) : ℤ))) * WithZero.exp (-((2 * (m - j) : ℕ) : ℤ)) := by
        calc Valued.v δ.1.det
            = WithZero.exp (-(((2 * j : ℕ) : ℤ))) *
                (WithZero.exp ((2 * j : ℕ) : ℤ) * Valued.v δ.1.det) := by
                rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
          _ = WithZero.exp (-(((2 * j : ℕ) : ℤ))) * WithZero.exp (-((2 * (m - j) : ℕ) : ℤ)) := by
                rw [hdet]
      rw [← WithZero.exp_add] at h_eq
      rw [h_eq]; congr 1; omega
    rw [hI0, mul_zero]
  have hsum_w0 : (fun q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _) ↦
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      I_fn w m (q.out⁻¹ * γ * σ_loc q.out)) = 0 := by
    ext q; simp [hw0 q]
  have hsum_v0 : (fun q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _) ↦
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      J_fn v m (q.out⁻¹ * δ * q.out)) = 0 := by
    ext q; simp [hv0 q]
  refine ⟨by rw [hsum_w0]; exact summable_zero, by rw [hsum_v0]; exact summable_zero, ?_⟩
  rw [tsum_congr fun q ↦ by rw [hw0 q, mul_zero], tsum_zero]
  symm
  rw [tsum_congr fun q ↦ by rw [hv0 q, mul_zero], tsum_zero]

lemma norm_split_conj_diag {K : Type} [Field K] [NumberField K] {v : New.FinPlace K}
    (δ : GL (Fin 2) (New.LocField v))
    {α β : New.LocField v} (hne : α ≠ β)
    (htr : (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace = α + β)
    (hdet : (δ.det : New.LocField v) = α * β) :
    ∃ g₀ : GL (Fin 2) (New.LocField v),
      let αu : (New.LocField v)ˣ := Units.mk0 α (fun h0 ↦ by simp [h0] at hdet; exact δ.det.ne_zero hdet)
      let βu : (New.LocField v)ˣ := Units.mk0 β (fun h0 ↦ by simp [h0] at hdet; exact δ.det.ne_zero hdet)
      g₀⁻¹ * δ * g₀ = diagGL2 αu βu := by
  let E := New.LocField v
  let αu : Eˣ := Units.mk0 α (fun h0 ↦ by simp [h0] at hdet; exact δ.det.ne_zero hdet)
  let βu : Eˣ := Units.mk0 β (fun h0 ↦ by simp [h0] at hdet; exact δ.det.ne_zero hdet)
  have htr' : δ 0 0 + δ 1 1 = α + β := by
    simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have hdet' : δ 0 0 * δ 1 1 - δ 0 1 * δ 1 0 = α * β := by
    simpa [Matrix.det_fin_two] using hdet
  have hchar (x : E) (hx : x = α ∨ x = β) : (δ 0 0 - x) * (δ 1 1 - x) - δ 0 1 * δ 1 0 = 0 := by
    rcases hx with hxa | hxb
    · rw [hxa]
      calc (δ 0 0 - α) * (δ 1 1 - α) - δ 0 1 * δ 1 0
          = (δ 0 0 * δ 1 1 - δ 0 1 * δ 1 0) - (δ 0 0 + δ 1 1) * α + α ^ 2 := by ring
        _ = α * β - (α + β) * α + α ^ 2 := by rw [hdet', htr']
        _ = 0 := by ring
    · rw [hxb]
      calc (δ 0 0 - β) * (δ 1 1 - β) - δ 0 1 * δ 1 0
          = (δ 0 0 * δ 1 1 - δ 0 1 * δ 1 0) - (δ 0 0 + δ 1 1) * β + β ^ 2 := by ring
        _ = α * β - (α + β) * β + β ^ 2 := by rw [hdet', htr']
        _ = 0 := by ring
  by_cases hb : δ 0 1 ≠ 0
  · let M : Matrix (Fin 2) (Fin 2) E := !![δ 0 1, δ 0 1; α - δ 0 0, β - δ 0 0]
    have hM_det : M.det = δ 0 1 * (β - α) := by simp [M, Matrix.det_fin_two]; ring
    have hM_ne : M.det ≠ 0 := by rw [hM_det]; exact mul_ne_zero hb (sub_ne_zero.mpr hne.symm)
    let g₀ : GL (Fin 2) E := Matrix.GeneralLinearGroup.mk'' M (IsUnit.mk0 M.det hM_ne)
    refine ⟨g₀, ?_⟩
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    change (δ.1 * M) i j = (M * (diagGL2 αu βu).1) i j
    have hα : δ 1 0 * δ 0 1 + δ 1 1 * (α - δ 0 0) = (α - δ 0 0) * α := by
      have hc := hchar α (Or.inl rfl)
      linear_combination -hc
    have hβ : δ 1 0 * δ 0 1 + δ 1 1 * (β - δ 0 0) = (β - δ 0 0) * β := by
      have hc := hchar β (Or.inr rfl)
      linear_combination -hc
    fin_cases i <;> fin_cases j <;>
      simp [M, diagGL2_val, αu, βu, Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · ring
    · exact hα
    · exact hβ
  · have hb0 : δ 0 1 = 0 := not_not.mp hb
    have hprod : (δ 0 0 - α) * (δ 1 1 - α) = 0 := by
      have hc := hchar α (Or.inl rfl)
      rwa [hb0, zero_mul, sub_zero] at hc
    rcases mul_eq_zero.mp hprod with ha | hd
    · have h00 : δ 0 0 = α := sub_eq_zero.mp ha
      have h11 : δ 1 1 = β := by linear_combination htr' - h00
      let M : Matrix (Fin 2) (Fin 2) E := !![α - β, 0; δ 1 0, 1]
      have hM_ne : M.det ≠ 0 := by simp [M, Matrix.det_fin_two, sub_ne_zero.mpr hne]
      let g₀ : GL (Fin 2) E := Matrix.GeneralLinearGroup.mk'' M (IsUnit.mk0 M.det hM_ne)
      refine ⟨g₀, ?_⟩
      rw [mul_assoc, inv_mul_eq_iff_eq_mul]
      apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      change (δ.1 * M) i j = (M * (diagGL2 αu βu).1) i j
      fin_cases i <;> fin_cases j <;>
        simp [M, diagGL2_val, αu, βu, Matrix.mul_apply, Fin.sum_univ_two, hb0, h00, h11] <;> ring
    · have h11 : δ 1 1 = α := sub_eq_zero.mp hd
      have h00 : δ 0 0 = β := by linear_combination htr' - h11
      let M : Matrix (Fin 2) (Fin 2) E := !![0, β - α; 1, δ 1 0]
      have hM_ne : M.det ≠ 0 := by
        simp [M, Matrix.det_fin_two]
        exact sub_ne_zero.mpr hne
      let g₀ : GL (Fin 2) E := Matrix.GeneralLinearGroup.mk'' M (IsUnit.mk0 M.det hM_ne)
      refine ⟨g₀, ?_⟩
      rw [mul_assoc, inv_mul_eq_iff_eq_mul]
      apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      change (δ.1 * M) i j = (M * (diagGL2 αu βu).1) i j
      fin_cases i <;> fin_cases j <;>
        simp [M, diagGL2_val, αu, βu, Matrix.mul_apply, Fin.sum_univ_two, hb0, h00, h11] <;> ring

def diagSubgroup (E : Type*) [Field E] : Subgroup (GL (Fin 2) E) where
  carrier := {g | g 0 1 = 0 ∧ g 1 0 = 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a.1 * b.1) 0 1 = 0 ∧ (a.1 * b.1) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]
  inv_mem' {a} ha := by
    have h01 : (a⁻¹).1 0 1 * a.1 1 1 + (a⁻¹).1 0 0 * a.1 0 1 = 0 := by
      have h := congrFun (congrFun (Units.inv_mul a) 0) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two, add_comm] using h
    have h10 : (a⁻¹).1 1 0 * a.1 0 0 + (a⁻¹).1 1 1 * a.1 1 0 = 0 := by
      have h := congrFun (congrFun (Units.inv_mul a) 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
    have ha00 : a.1 0 0 ≠ 0 := fun h0 ↦ a.det.ne_zero (by simp [Matrix.det_fin_two, h0, ha.1])
    have ha11 : a.1 1 1 ≠ 0 := fun h0 ↦ a.det.ne_zero (by simp [Matrix.det_fin_two, h0, ha.2])
    rw [ha.1, mul_zero, add_zero] at h01
    rw [ha.2, mul_zero, add_zero] at h10
    exact ⟨(mul_eq_zero.mp h01).resolve_right ha11, (mul_eq_zero.mp h10).resolve_right ha00⟩

lemma diagSubgroup_comm {E : Type*} [Field E] :
    ∀ a ∈ diagSubgroup E, ∀ b ∈ diagSubgroup E, a * b = b * a := by
  intro a ha b hb
  apply Units.ext; refine Matrix.ext fun i j ↦ ?_
  change (a.1 * b.1) i j = (b.1 * a.1) i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2, mul_comm]

lemma diagSubgroup_eq_range {E : Type*} [Field E] (g : GL (Fin 2) E) :
    g ∈ diagSubgroup E ↔ ∃ a b : Eˣ, g = diagGL2 a b := by
  constructor
  · rintro ⟨h01, h10⟩
    have ha0 : g 0 0 ≠ 0 := fun h0 ↦ g.det.ne_zero (by simp [Matrix.det_fin_two, h0, h01])
    have hb0 : g 1 1 ≠ 0 := fun h0 ↦ g.det.ne_zero (by simp [Matrix.det_fin_two, h0, h10])
    refine ⟨Units.mk0 (g 0 0) ha0, Units.mk0 (g 1 1) hb0, ?_⟩
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [diagGL2_val, h01, h10]
  · rintro ⟨a, b, rfl⟩
    exact ⟨by simp [diagGL2_val], by simp [diagGL2_val]⟩

end CoreIdentitySplit

end Lib.HilbertGalois.QBCI
