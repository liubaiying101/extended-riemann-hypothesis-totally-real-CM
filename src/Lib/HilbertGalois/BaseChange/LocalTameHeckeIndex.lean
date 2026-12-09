module

public import Lib.HilbertGalois.BaseChange.LocalTameHeckeRel
import Lib.Adelic.Hecke.ClassSums
import Lib.HilbertGalois.BaseChange.LocalTameLevelCosets
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sheaves.Presheaf

/-!
# `U_{u,x}` at a general level `N(𝓞_u) ≤ K'_u ≤ Γ₀(u)`

Without the conjugation-stability hypothesis of `tameLevel_coset_reps`, the double coset
`J diag(x, 1) J` (`J = K'_u`) still decomposes into `m * #k_u` left cosets for some finite
`m ≥ 1`, with representatives `n(b̃) * t i * diag(x, 1)`:
* `exists_tameLevel_general_coset_reps`: the purely local (group-theoretic) statement;
* `rightTranslate_diag_gamma0_invariant`: `R(diag(1, x)) f` is right-`Γ₀(u)`-invariant;
* `exists_quatHeckeOp_eq_smul_tameExplicitU`: on functions right-invariant under `K'` and `Γ₀(u)`,
  the Hecke operator of `diag(x, 1)` at level `K'` is `m • tameExplicitU`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertModularForms Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section TameHeckeIndex

variable {F : Type} [Field F] [NumberField F]

private lemma exp_neg_le_one (n : ℕ) : WithZero.exp (-(n : ℤ)) ≤ (1 : WithZero (Multiplicative ℤ)) := by
  rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega)
private lemma exp_neg_lt_one {n : ℕ} (hn : 1 ≤ n) : WithZero.exp (-(n : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
  rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
private lemma exp_neg_one_inv : (WithZero.exp (-1 : ℤ) : WithZero (Multiplicative ℤ))⁻¹ = WithZero.exp 1 := by
  rw [← WithZero.exp_neg, neg_neg]
private def lowerTri {u : New.FinPlace F} (y : New.LocField u) : GL (Fin 2) (New.LocField u) where
  val := !![1, 0; y, 1]; inv := !![1, 0; -y, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma upperRightHom_val {R : Type*} [CommRing R] (y : R) : (Matrix.GeneralLinearGroup.upperRightHom y).val = !![1, y; 0, 1] := rfl
private lemma upperRightHom_inv {R : Type*} [CommRing R] (y : R) : (Matrix.GeneralLinearGroup.upperRightHom y)⁻¹ = Matrix.GeneralLinearGroup.upperRightHom (-y) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.upperRightHom]
private lemma conj_diag_x_one_val {u : New.FinPlace F} (x : (New.LocField u)ˣ) (M : GL (Fin 2) (New.LocField u)) :
    ((TauCeti.diagGL ![x, (1 : (New.LocField u)ˣ)])⁻¹ * M * TauCeti.diagGL ![x, (1 : (New.LocField u)ˣ)]).val =
      !![M.val 0 0, x.val⁻¹ * M.val 0 1; x.val * M.val 1 0, M.val 1 1] := by
  rw [show (TauCeti.diagGL ![x, (1 : (New.LocField u)ˣ)])⁻¹ = TauCeti.diagGL ![x⁻¹, (1 : (New.LocField u)ˣ)] by rw [← map_inv]; congr 1; ext i; fin_cases i <;> simp]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
private lemma conj_diag_x_one_det {u : New.FinPlace F} (x : (New.LocField u)ˣ) (M : GL (Fin 2) (New.LocField u)) :
    ((TauCeti.diagGL ![x, (1 : (New.LocField u)ˣ)])⁻¹ * M * TauCeti.diagGL ![x, (1 : (New.LocField u)ˣ)]).val.det = M.val.det := by
  simpa using congrArg Units.val (show ((TauCeti.diagGL ![x, (1 : (New.LocField u)ˣ)])⁻¹ * M * TauCeti.diagGL ![x, (1 : (New.LocField u)ˣ)]).det = M.det by simp [mul_comm])
private lemma mem_locGamma0_one_iff {u : New.FinPlace F} {g : GL (Fin 2) (New.LocField u)} :
    g ∈ locGamma0 u 1 ↔ (∀ i j : Fin 2, Valued.v (g.val i j) ≤ 1) ∧ Valued.v g.val.det = 1 ∧ Valued.v (g.val 1 0) ≤ WithZero.exp (-1) := by
  refine ⟨fun hg ↦ ?_, fun ⟨hent, hdet, h10⟩ ↦ ?_⟩
  · have hm := entries_of_mem_locMaxCompact (locGamma0_le_locMaxCompact u 1 hg); rcases hg with ⟨_, rfl, hg10⟩; exact ⟨hm.1, hm.2, by simpa using hg10⟩
  · obtain ⟨M, hM⟩ := mem_locMaxCompact_of_entries g hent hdet; exact ⟨M, hM, by simpa using h10⟩
private lemma mem_locPrincipalCong_iff {u : New.FinPlace F} {r : ℕ} {g : GL (Fin 2) (New.LocField u)} :
    g ∈ locPrincipalCong u r ↔ (∀ i j : Fin 2, Valued.v (g.val i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) ≤ WithZero.exp (-(r : ℤ))) ∧ Valued.v g.val.det = 1 := by
  refine ⟨fun ⟨M, hM, hcon⟩ ↦ ⟨hcon, (entries_of_mem_locMaxCompact ⟨M, hM⟩).2⟩, fun ⟨hcon, hdet⟩ ↦ ?_⟩
  obtain ⟨M, hM⟩ := mem_locMaxCompact_of_entries g (fun i j ↦ by
    have h1 : Valued.v ((1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) ≤ 1 := by fin_cases i <;> fin_cases j <;> simp
    rw [show g.val i j = (g.val i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) + (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j by ring]
    exact (Valuation.map_add _ _ _).trans (max_le ((hcon i j).trans (exp_neg_le_one r)) h1)) hdet
  exact ⟨M, hM, hcon⟩
private lemma conj_upperRight_matrix {K : Type*} [Field K] (a b c d Δ y t : K)
    (hΔ : Δ = a * d - b * c) (hy : y = Δ⁻¹ * a * c) (hΔ0 : Δ ≠ 0) (h1y : 1 + y * t ≠ 0) :
    !![1, -(Δ⁻¹ * a ^ 2 * t) * (1 + y * t)⁻¹; 0, 1] * (!![a, b; c, d] * !![1, t; 0, 1] * (Δ⁻¹ • !![d, -b; -c, a])) =
      !![(1 + y * t)⁻¹, 0; -(Δ⁻¹ * c ^ 2 * t), 1 + y * t] := by
  have h1y_comm : 1 + t * y ≠ 0 := by simpa [mul_comm] using h1y
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    (field_simp [hΔ0, h1y, h1y_comm]; (try rw [hy]); (try field_simp [hΔ0]); (try rw [hΔ]); ring)
private lemma lowerTri_comm_id {K : Type*} [Field K] (a c Δ y t₂ : K) (hy : y = Δ⁻¹ * a * c) (hΔ0 : Δ ≠ 0)
    (h1 : 1 + y ≠ 0) (h2 : 1 + y * t₂ ≠ 0) (h3 : 1 + y * (1 + t₂ + y * t₂) ≠ 0) :
    !![(1 + y * 1)⁻¹, 0; -(Δ⁻¹ * c ^ 2 * 1), 1 + y * 1] * !![(1 + y * t₂)⁻¹, 0; -(Δ⁻¹ * c ^ 2 * t₂), 1 + y * t₂] =
      !![1, 0; Δ⁻¹ * Δ⁻¹ * a * c ^ 3 * (1 + y) * t₂, 1] *
        !![(1 + y * (1 + t₂ + y * t₂))⁻¹, 0; -(Δ⁻¹ * c ^ 2 * (1 + t₂ + y * t₂)), 1 + y * (1 + t₂ + y * t₂)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> (field_simp [hΔ0, h1, h2, h3]; rw [hy]; field_simp [hΔ0]; ring)
private lemma diag_decomp_matrix {K : Type*} [Field K] (p q r s α β : K) (hdet : p * s - q * r = 1) (hs0 : s ≠ 0) (hα0 : α ≠ 0) (hβ : β = (s - 1) * α⁻¹) :
    !![1, -q * s⁻¹; 0, 1] * !![p, q; r, s] * !![1, 0; -r * s⁻¹, 1] = !![1, -β * s⁻¹; 0, 1] * !![1, 0; α, 1] * !![1, β; 0, 1] * !![1, 0; -α * s⁻¹, 1] := by
  have hp : p = (1 + q * r) * s⁻¹ := by rw [eq_mul_inv_iff_mul_eq₀ hs0]; linear_combination hdet
  subst hβ hp; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> (field_simp [hs0, hα0]; ring)
private lemma finite_locMaxCompact_quot_principalCong (u : New.FinPlace F)
    {x : (New.LocField u)ˣ} (hx : Valued.v x.val = WithZero.exp (-1)) (r : ℕ) :
    Finite (locMaxCompact u ⧸ (locPrincipalCong u r).subgroupOf (locMaxCompact u)) := by
  classical
  induction r with
  | zero =>
    have htop : (locPrincipalCong u 0).subgroupOf (locMaxCompact u) = ⊤ := by
      rw [eq_top_iff]; rintro ⟨g, hg⟩ _; obtain ⟨hent, hdet⟩ := entries_of_mem_locMaxCompact hg; refine mem_locPrincipalCong_iff.mpr ⟨fun i j ↦ ?_, hdet⟩
      have h1 : Valued.v ((1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) ≤ 1 := by fin_cases i <;> fin_cases j <;> simp
      simpa using (Valuation.map_sub _ _ _).trans (max_le (hent i j) h1)
    rw [htop]; infer_instance
  | succ r _ =>
    let P := locPrincipalCong u r; let Q := locPrincipalCong u (r + 1); have hP_le : P ≤ locMaxCompact u := fun g ⟨M, hM, _⟩ ↦ ⟨M, hM⟩
    have hfin_QP : Finite (P ⧸ Q.subgroupOf P) := by
      have hvxr : Valued.v (x.val⁻¹ ^ r) = WithZero.exp (r : ℤ) := by rw [Valuation.map_pow, map_inv₀, hx, exp_neg_one_inv, ← WithZero.exp_nsmul]; simp
      let φ : P ⧸ Q.subgroupOf P → (Fin 2 → Fin 2 → New.ResField u) := fun q i j ↦ IsLocalRing.residue (New.LocInt u)
        ⟨((q.out : P).val.val i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) * x.val⁻¹ ^ r, New.mem_LocInt.mpr (by rw [Valuation.map_mul, hvxr]; exact (mul_le_mul_of_nonneg_right ((mem_locPrincipalCong_iff.mp (q.out : P).2).1 i j) zero_le).trans (by rw [← WithZero.exp_add]; simp))⟩
      refine Finite.of_injective φ fun q₁ q₂ hq ↦ ?_
      let g₁ := (q₁.out : P).val; let g₂ := (q₂.out : P).val; have hg₁ := entries_of_mem_locMaxCompact (inv_mem (hP_le (q₁.out : P).2))
      have hdiff : ∀ i j : Fin 2, Valued.v (g₂.val i j - g₁.val i j) ≤ WithZero.exp (-((r + 1 : ℕ) : ℤ)) := fun i j ↦ by
        have hlt := New.residue_eq_iff_valuation_sub_lt_one.mp (congrFun (congrFun hq i) j)
        change Valued.v ((g₁.val i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) * x.val⁻¹ ^ r - (g₂.val i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) * x.val⁻¹ ^ r) < 1 at hlt
        rw [show (g₁.val i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) * x.val⁻¹ ^ r - (g₂.val i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) * x.val⁻¹ ^ r = -((g₂.val i j - g₁.val i j) * x.val⁻¹ ^ r) by ring, Valuation.map_neg, tame_val_lt_one_iff, Valuation.map_mul, hvxr] at hlt
        have hmul := mul_le_mul_of_nonneg_right hlt (zero_le : 0 ≤ Valued.v (x.val ^ r))
        rw [show Valued.v (x.val ^ r) = WithZero.exp (-(r : ℤ)) by rw [Valuation.map_pow, hx, ← WithZero.exp_nsmul]; simp, mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, mul_one] at hmul; exact hmul.trans (by rw [← WithZero.exp_add]; exact WithZero.exp_le_exp.mpr (by omega))
      have hmemQ_gl : g₁⁻¹ * g₂ ∈ Q := mem_locPrincipalCong_iff.mpr ⟨fun i j ↦ by
        have h_eq : (g₁⁻¹ * g₂).val i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j = ∑ k : Fin 2, (g₁⁻¹).val i k * (g₂.val k j - g₁.val k j) := by
          have h1ij := congrFun (congrFun (show (g₁⁻¹).val * g₁.val = 1 by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) i) j
          simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] at h1ij ⊢; linear_combination h1ij
        rw [h_eq, Fin.sum_univ_two]; refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_) <;> (rw [Valuation.map_mul]; exact (mul_le_of_le_one_left' (hg₁.1 _ _)).trans (hdiff _ _)),
        by rw [Units.val_mul, Matrix.det_mul, Valuation.map_mul, hg₁.2, one_mul]; exact (mem_locPrincipalCong_iff.mp (q₂.out : P).2).2⟩
      have hmemQ : (q₁.out : P)⁻¹ * (q₂.out : P) ∈ Q.subgroupOf P := hmemQ_gl
      rw [← QuotientGroup.eq] at hmemQ; simpa [QuotientGroup.out_eq'] using hmemQ
    let ψ : locMaxCompact u ⧸ Q.subgroupOf (locMaxCompact u) → (locMaxCompact u ⧸ P.subgroupOf (locMaxCompact u)) × (P ⧸ Q.subgroupOf P) := fun q ↦
      let q₁ : locMaxCompact u ⧸ P.subgroupOf (locMaxCompact u) := QuotientGroup.mk (q.out : locMaxCompact u)
      have hq₁_eq : (QuotientGroup.mk (q₁.out : locMaxCompact u) : locMaxCompact u ⧸ P.subgroupOf (locMaxCompact u)) = QuotientGroup.mk (q.out : locMaxCompact u) := QuotientGroup.out_eq' q₁
      (q₁, QuotientGroup.mk ⟨_, by rw [QuotientGroup.eq] at hq₁_eq; exact hq₁_eq⟩)
    refine Finite.of_injective ψ fun q₁ q₂ hq ↦ ?_
    have h1 : (QuotientGroup.mk (q₁.out : locMaxCompact u) : locMaxCompact u ⧸ P.subgroupOf (locMaxCompact u)) = QuotientGroup.mk (q₂.out : locMaxCompact u) := (Prod.ext_iff.mp hq).1
    have hm := QuotientGroup.eq.mp (Prod.ext_iff.mp hq).2; rw [Subgroup.mem_subgroupOf] at hm
    have h2 : (q₁.out : locMaxCompact u)⁻¹ * q₂.out ∈ Q.subgroupOf (locMaxCompact u) := by rw [Subgroup.mem_subgroupOf]; simpa [h1, mul_inv_rev, mul_assoc] using hm
    rw [← QuotientGroup.eq] at h2; simpa [QuotientGroup.out_eq'] using h2
private lemma principalCong_le_of_non_tri {u : New.FinPlace F} {x : (New.LocField u)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    {J : Subgroup (GL (Fin 2) (New.LocField u))} (hJ_gamma0 : J ≤ locGamma0 u 1)
    (hunip : ∀ y : New.LocField u, Valued.v y ≤ 1 → Matrix.GeneralLinearGroup.upperRightHom y ∈ J)
    {g : GL (Fin 2) (New.LocField u)} (hgJ : g ∈ J) (hc0 : g.val 1 0 ≠ 0) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ h ∈ locPrincipalCong u (2 * M), h.val.det = 1 → h ∈ J := by
  set a := g.val 0 0; set b := g.val 0 1; set c := g.val 1 0; set d := g.val 1 1; set Δ := g.val.det
  have hgm := mem_locGamma0_one_iff.mp (hJ_gamma0 hgJ); have ha1 : Valued.v a = 1 := (val_diag_eq_one_of_mem_locGamma0 (hJ_gamma0 hgJ)).1
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha1
  have hΔ1 : Valued.v Δ = 1 := hgm.2.1; have hΔ0 : Δ ≠ 0 := fun h ↦ by simp [h] at hΔ1
  set y : New.LocField u := Δ⁻¹ * a * c
  have hy_le : Valued.v y ≤ WithZero.exp (-1) := by rw [Valuation.map_mul, Valuation.map_mul, map_inv₀, hΔ1, inv_one, one_mul, ha1, one_mul]; exact hgm.2.2
  have h1yt : ∀ t : New.LocField u, Valued.v t ≤ 1 → Valued.v (1 + y * t) = 1 := fun t ht ↦ by
    have hlt : Valued.v (y * t) < Valued.v (1 : New.LocField u) := by rw [map_one, Valuation.map_mul]; exact ((mul_le_of_le_one_right' ht).trans hy_le).trans_lt (exp_neg_lt_one le_rfl)
    rw [Valuation.map_add_eq_of_lt_left Valued.v hlt, map_one]
  let A (t : New.LocField u) := Matrix.GeneralLinearGroup.upperRightHom (-(Δ⁻¹ * a ^ 2 * t) * (1 + y * t)⁻¹) * (g * Matrix.GeneralLinearGroup.upperRightHom t * g⁻¹)
  have hA_val : ∀ t, Valued.v t ≤ 1 → A t ∈ J ∧ (A t).val = !![(1 + y * t)⁻¹, 0; -(Δ⁻¹ * c ^ 2 * t), 1 + y * t] := fun t ht ↦ by
    have h1y_val := h1yt t ht; have h1y0 : 1 + y * t ≠ 0 := fun h ↦ by simp [h] at h1y_val
    refine ⟨mul_mem (hunip _ (by rw [Valuation.map_mul, Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, map_inv₀, map_pow, map_inv₀, hΔ1, ha1, h1y_val]; simpa using ht))
      (mul_mem (mul_mem hgJ (hunip _ ht)) (inv_mem hgJ)), ?_⟩
    have hginv : (g⁻¹).val = Δ⁻¹ • !![d, -b; -c, a] := by rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two]
    have hg_mat : g.val = !![a, b; c, d] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [show (A t).val = !![1, -(Δ⁻¹ * a ^ 2 * t) * (1 + y * t)⁻¹; 0, 1] * (!![a, b; c, d] * !![1, t; 0, 1] * (Δ⁻¹ • !![d, -b; -c, a])) by simp only [A, Units.val_mul, hginv, hg_mat, upperRightHom_val]]
    exact conj_upperRight_matrix a b c d Δ y t (Matrix.det_fin_two g.val) rfl hΔ0 h1y0
  set α₀ : New.LocField u := Δ⁻¹ * Δ⁻¹ * a * c ^ 3 * (1 + y); have h1y1 : Valued.v (1 + y) = 1 := by simpa using h1yt 1 (by simp)
  have hα₀_0 : α₀ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hΔ0) (inv_ne_zero hΔ0)) ha0) (pow_ne_zero 3 hc0)) (fun h ↦ by simp [h] at h1y1)
  have hvα₀ : Valued.v α₀ ≠ 0 := by simp [hα₀_0]
  have hlog_neg : WithZero.log (Valued.v α₀) < 0 := by
    have hval : Valued.v α₀ ≤ WithZero.exp (-3) := by
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_inv₀, map_pow, hΔ1, inv_one, one_mul, one_mul, ha1, one_mul, h1y1, mul_one, pow_succ, pow_succ, pow_one, mul_assoc]
      exact (mul_le_mul' hgm.2.2 (mul_le_mul' hgm.2.2 hgm.2.2)).trans (by rw [← WithZero.exp_add, ← WithZero.exp_add]; rfl)
    have hlt : Valued.v α₀ < 1 := hval.trans_lt (exp_neg_lt_one (n := 3) (by decide))
    rw [← WithZero.exp_log hvα₀, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt; exact hlt
  set M : ℕ := (-WithZero.log (Valued.v α₀)).toNat; have hM_pos : 1 ≤ M := by omega
  have hM_val : WithZero.exp (-(M : ℤ)) = Valued.v α₀ := by rw [show -(M : ℤ) = WithZero.log (Valued.v α₀) by omega, WithZero.exp_log hvα₀]
  have hlower_mem : ∀ z : New.LocField u, Valued.v z ≤ WithZero.exp (-(M : ℤ)) → lowerTri z ∈ J := fun z hz ↦ by
    set t₂ := α₀⁻¹ * z; have ht₂ : Valued.v t₂ ≤ 1 := by rw [Valuation.map_mul, map_inv₀, ← hM_val]; exact (mul_le_mul_of_nonneg_left hz zero_le).trans_eq (inv_mul_cancel₀ (by simp))
    have ht₃ : Valued.v (1 + t₂ + y * t₂) ≤ 1 := (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le (by simp) ht₂)) (by rw [Valuation.map_mul]; exact mul_le_one' (hy_le.trans (exp_neg_le_one 1)) ht₂))
    obtain ⟨hA1, hA1_val⟩ := hA_val 1 (by simp); obtain ⟨hA2, hA2_val⟩ := hA_val t₂ ht₂; obtain ⟨hA3, hA3_val⟩ := hA_val (1 + t₂ + y * t₂) ht₃
    have h1y1_0 : 1 + y ≠ 0 := fun h ↦ by simp [h] at h1y1
    have h1y2 := h1yt t₂ ht₂; have h1y2_0 : 1 + y * t₂ ≠ 0 := fun h ↦ by simp [h] at h1y2
    have h1y3 := h1yt (1 + t₂ + y * t₂) ht₃; have h1y3_0 : 1 + y * (1 + t₂ + y * t₂) ≠ 0 := fun h ↦ by simp [h] at h1y3
    have hmul_eq : A 1 * A t₂ = lowerTri z * A (1 + t₂ + y * t₂) := Units.ext (by
      change (A 1).val * (A t₂).val = (lowerTri z).val * (A (1 + t₂ + y * t₂)).val
      rw [hA1_val, hA2_val, hA3_val, show (lowerTri z).val = !![1, 0; z, 1] from rfl, show z = Δ⁻¹ * Δ⁻¹ * a * c ^ 3 * (1 + y) * t₂ by rw [show z = α₀ * t₂ by simp [t₂, hα₀_0]]]
      exact lowerTri_comm_id a c Δ y t₂ rfl hΔ0 h1y1_0 h1y2_0 h1y3_0)
    rw [show lowerTri z = A 1 * A t₂ * (A (1 + t₂ + y * t₂))⁻¹ by rw [hmul_eq, mul_inv_cancel_right]]; exact mul_mem (mul_mem hA1 hA2) (inv_mem hA3)
  refine ⟨M, hM_pos, fun h hh hdet ↦ ?_⟩; obtain ⟨hcon, _⟩ := mem_locPrincipalCong_iff.mp hh
  have hs1 : Valued.v (h.val 1 1) = 1 := by
    have hlt : Valued.v (h.val 1 1 - 1) < Valued.v (1 : New.LocField u) := by rw [map_one]; exact (hcon 1 1).trans_lt (exp_neg_lt_one (by omega))
    rw [show h.val 1 1 = 1 + (h.val 1 1 - 1) by ring, Valuation.map_add_eq_of_lt_left Valued.v hlt, map_one]
  have hs0 : h.val 1 1 ≠ 0 := fun h0 ↦ by simp [h0] at hs1
  let n₁ := Matrix.GeneralLinearGroup.upperRightHom (-h.val 0 1 * (h.val 1 1)⁻¹); let l₁ := lowerTri (-h.val 1 0 * (h.val 1 1)⁻¹)
  have hn₁ : n₁ ∈ J := hunip _ (by rw [Valuation.map_mul, Valuation.map_neg, map_inv₀, hs1, inv_one, mul_one]; exact (by simpa using hcon 0 1 : Valued.v (h.val 0 1) ≤ _).trans (exp_neg_le_one (2 * M)))
  have hl₁ : l₁ ∈ J := hlower_mem _ (by rw [Valuation.map_mul, Valuation.map_neg, map_inv₀, hs1, inv_one, mul_one]; exact (by simpa using hcon 1 0 : Valued.v (h.val 1 0) ≤ _).trans (WithZero.exp_le_exp.mpr (by omega)))
  set α : New.LocField u := x.val ^ M; have hα_val : Valued.v α = WithZero.exp (-(M : ℤ)) := by rw [Valuation.map_pow, hx, ← WithZero.exp_nsmul]; simp
  set β : New.LocField u := (h.val 1 1 - 1) * α⁻¹
  have hβ_val : Valued.v β ≤ 1 := by
    rw [Valuation.map_mul, map_inv₀, hα_val, ← WithZero.exp_neg, neg_neg]
    exact (mul_le_mul_of_nonneg_right (by simpa using hcon 1 1) zero_le).trans (by rw [← WithZero.exp_add]; exact WithZero.exp_le_exp.mpr (by omega))
  have hdiag_eq : n₁ * h * l₁ = Matrix.GeneralLinearGroup.upperRightHom (-β * (h.val 1 1)⁻¹) *
      lowerTri α * Matrix.GeneralLinearGroup.upperRightHom β * lowerTri (-α * (h.val 1 1)⁻¹) := Units.ext (by
    have h_mat : h.val = !![h.val 0 0, h.val 0 1; h.val 1 0, h.val 1 1] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hdet' : h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0 = 1 := by rw [← Matrix.det_fin_two h.val]; exact hdet
    change n₁.val * h.val * l₁.val = _; rw [h_mat, show n₁.val = !![1, -h.val 0 1 * (h.val 1 1)⁻¹; 0, 1] from rfl, show l₁.val = !![1, 0; -h.val 1 0 * (h.val 1 1)⁻¹, 1] from rfl]
    simp only [Units.val_mul, upperRightHom_val, lowerTri]; exact diag_decomp_matrix (h.val 0 0) (h.val 0 1) (h.val 1 0) (h.val 1 1) α β hdet' hs0 (pow_ne_zero M x.ne_zero) rfl)
  rw [show h = n₁⁻¹ * (Matrix.GeneralLinearGroup.upperRightHom (-β * (h.val 1 1)⁻¹) * lowerTri α * Matrix.GeneralLinearGroup.upperRightHom β * lowerTri (-α * (h.val 1 1)⁻¹)) * l₁⁻¹ by rw [← hdiag_eq]; group]
  exact mul_mem (mul_mem (inv_mem hn₁) (mul_mem (mul_mem (mul_mem (hunip _ (by rw [Valuation.map_mul, Valuation.map_neg, map_inv₀, hs1, inv_one, mul_one]; exact hβ_val)) (hlower_mem α hα_val.le)) (hunip β hβ_val))
    (hlower_mem _ (by rw [Valuation.map_mul, Valuation.map_neg, map_inv₀, hs1, inv_one, mul_one, hα_val])))) (inv_mem hl₁)

/-- **General coset representatives (finite index)**: for ANY subgroup `N(𝓞_u) ≤ J ≤ Γ₀(u)` and
uniformizer `x`, there are finitely many `t i ∈ J` (`i : Fin m`, `m ≥ 1`) with
`diag(x, 1)⁻¹ (t i) diag(x, 1) ∈ Γ₀(u)` such that the `n(b̃) * t i * diag(x, 1)` represent the
left cosets of `J` in `J diag(x, 1) J` without repetition (`t` = representatives of
`J⁺ / (J ∩ diag(x, 1) J diag(x, 1)⁻¹)`, `J⁺ = {g ∈ J | g 0 1 ∈ u 𝓞_u}`; the index is finite since
`J` is upper triangular or contains a principal congruence subgroup of `SL₂(𝓞_u)`). -/
theorem exists_tameLevel_general_coset_reps {u : New.FinPlace F} {x : (New.LocField u)ˣ}
    (hx : Valued.v x.val = WithZero.exp (-1)) {J : Subgroup (GL (Fin 2) (New.LocField u))}
    (hJ_gamma0 : J ≤ locGamma0 u 1)
    (hJ_unip : ∀ g : GL (Fin 2) (New.LocField u),
      g.val 0 0 = 1 → g.val 1 0 = 0 → g.val 1 1 = 1 → Valued.v (g.val 0 1) ≤ 1 → g ∈ J) :
    ∃ (m : ℕ) (t : Fin m → GL (Fin 2) (New.LocField u)), m ≠ 0 ∧ (∀ i, t i ∈ J) ∧
      (∀ i, (TauCeti.diagGL ![x, 1])⁻¹ * t i * TauCeti.diagGL ![x, 1] ∈ locGamma0 u 1) ∧
      (∀ k ∈ J, ∃ (b : New.ResField u) (i : Fin m),
        (Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b) * t i *
          TauCeti.diagGL ![x, 1])⁻¹ * (k * TauCeti.diagGL ![x, 1]) ∈ J) ∧
      (∀ (b b' : New.ResField u) (i i' : Fin m),
        (Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b) * t i *
          TauCeti.diagGL ![x, 1])⁻¹ *
          (Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b') * t i' *
            TauCeti.diagGL ![x, 1]) ∈ J → b = b' ∧ i = i') := by
  classical
  let g₀ : GL (Fin 2) (New.LocField u) := TauCeti.diagGL ![x, (1 : (New.LocField u)ˣ)]
  let Jplus : Subgroup (GL (Fin 2) (New.LocField u)) := J ⊓ (locGamma0 u 1).comap (MulAut.conj g₀⁻¹).toMonoidHom
  let H : Subgroup (GL (Fin 2) (New.LocField u)) := J ⊓ J.comap (MulAut.conj g₀⁻¹).toMonoidHom
  have hH_le : H ≤ Jplus := inf_le_inf_left J (Subgroup.comap_mono hJ_gamma0)
  have hJplus_char : ∀ {k : GL (Fin 2) (New.LocField u)}, k ∈ J → (k ∈ Jplus ↔ Valued.v (k.val 0 1) ≤ WithZero.exp (-1)) := fun {k} hk ↦ by
    have hk_gm := mem_locGamma0_one_iff.mp (hJ_gamma0 hk)
    refine ⟨fun hk_p ↦ ?_, fun hk01 ↦ ⟨hk, mem_locGamma0_one_iff.mpr ⟨fun i j ↦ ?_, ?_, ?_⟩⟩⟩
    · have h01 := (mem_locGamma0_one_iff.mp hk_p.2).1 0 1; change Valued.v ((g₀⁻¹ * k * g₀).val 0 1) ≤ 1 at h01
      rw [conj_diag_x_one_val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Valuation.map_mul, map_inv₀, hx] at h01
      have hmul := mul_le_mul_of_nonneg_left h01 (zero_le : 0 ≤ Valued.v x.val)
      rw [hx, ← mul_assoc, mul_inv_cancel₀ (by simp), one_mul, mul_one] at hmul; exact hmul
    · change Valued.v ((g₀⁻¹ * k * g₀).val i j) ≤ 1; rw [conj_diag_x_one_val]; fin_cases i <;> fin_cases j <;> simp
      · exact hk_gm.1 0 0
      · rw [hx, exp_neg_one_inv]; exact (mul_le_mul_of_nonneg_left hk01 zero_le).trans (by rw [← WithZero.exp_add]; simp)
      · rw [hx]; exact ((mul_le_of_le_one_left' (exp_neg_le_one 1)).trans hk_gm.2.2).trans (exp_neg_le_one 1)
      · exact hk_gm.1 1 1
    · change Valued.v (g₀⁻¹ * k * g₀).val.det = 1; rw [conj_diag_x_one_det]; exact hk_gm.2.1
    · change Valued.v ((g₀⁻¹ * k * g₀).val 1 0) ≤ WithZero.exp (-1); rw [conj_diag_x_one_val]
      simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one, Valuation.map_mul, hx]
      exact (mul_le_of_le_one_left' (exp_neg_le_one 1)).trans hk_gm.2.2
  have hunip : ∀ y : New.LocField u, Valued.v y ≤ 1 → Matrix.GeneralLinearGroup.upperRightHom y ∈ J :=
    fun y hy ↦ hJ_unip _ (by simp) (by simp) (by simp) (by simpa using hy)
  have hfin_Q : Finite (Jplus ⧸ H.subgroupOf Jplus) := by
    by_cases htri : ∀ g ∈ J, g.val 1 0 = 0
    · have htop : H.subgroupOf Jplus = ⊤ := by
        rw [eq_top_iff]; rintro ⟨g, hgJ, hg_p⟩ _; rw [Subgroup.mem_subgroupOf]; refine ⟨hgJ, ?_⟩
        have hg01 : Valued.v (g.val 0 1) ≤ WithZero.exp (-1) := (hJplus_char hgJ).mp ⟨hgJ, hg_p⟩
        have ha1 : Valued.v (g.val 0 0) = 1 := (val_diag_eq_one_of_mem_locGamma0 (hJ_gamma0 hgJ)).1
        have ha0 : g.val 0 0 ≠ 0 := fun h ↦ by simp [h] at ha1
        let n := Matrix.GeneralLinearGroup.upperRightHom (-g.val 0 1 * (g.val 0 0)⁻¹)
        have hn_mem : n ∈ J := hunip _ (by rw [Valuation.map_mul, Valuation.map_neg, map_inv₀, ha1, inv_one, mul_one]; exact (mem_locGamma0_one_iff.mp (hJ_gamma0 hgJ)).1 0 1)
        have hn_conj : g₀⁻¹ * n⁻¹ * g₀ ∈ J := by
          rw [show g₀⁻¹ * n⁻¹ * g₀ = Matrix.GeneralLinearGroup.upperRightHom (x.val⁻¹ * (g.val 0 1 * (g.val 0 0)⁻¹)) by rw [upperRightHom_inv]; ext i j; rw [conj_diag_x_one_val]; fin_cases i <;> fin_cases j <;> simp]
          refine hunip _ ?_; rw [Valuation.map_mul, Valuation.map_mul, map_inv₀, map_inv₀, hx, ha1, inv_one, mul_one, exp_neg_one_inv]
          exact (mul_le_mul_of_nonneg_left hg01 zero_le).trans (by rw [← WithZero.exp_add]; simp)
        have hdiag_conj : g₀⁻¹ * (g * n) * g₀ = g * n := by
          have hgn01 : (g * n).val 0 1 = 0 := by simp only [n, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, upperRightHom_val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; field_simp [ha0]; ring
          have hgn10 : (g * n).val 1 0 = 0 := by simp [n, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, htri g hgJ]
          ext i j; rw [conj_diag_x_one_val]; fin_cases i <;> fin_cases j <;> simp [hgn01, hgn10]
        change g₀⁻¹ * g * g₀ ∈ J; rw [show g₀⁻¹ * g * g₀ = (g₀⁻¹ * (g * n) * g₀) * (g₀⁻¹ * n⁻¹ * g₀) by group, hdiag_conj]; exact mul_mem (mul_mem hgJ hn_mem) hn_conj
      rw [htop]; infer_instance
    · push Not at htri; obtain ⟨g, hgJ, hc0⟩ := htri; obtain ⟨M, -, hSL_mem⟩ := principalCong_le_of_non_tri hx hJ_gamma0 hunip hgJ hc0
      have hP_le_H : (locPrincipalCong u (2 * M + 1)).subgroupOf Jplus ≤ H.subgroupOf Jplus := by
        rintro ⟨h, hhJ, _⟩ hh_cong; rw [Subgroup.mem_subgroupOf] at hh_cong ⊢; refine ⟨hhJ, ?_⟩
        obtain ⟨hcon, hdet⟩ := mem_locPrincipalCong_iff.mp hh_cong
        have h01 : Valued.v (h.val 0 1) ≤ WithZero.exp (-((2 * M + 1 : ℕ) : ℤ)) := by simpa using hcon 0 1
        have h10 : Valued.v (h.val 1 0) ≤ WithZero.exp (-((2 * M + 1 : ℕ) : ℤ)) := by simpa using hcon 1 0
        have hconj_cong : g₀⁻¹ * h * g₀ ∈ locPrincipalCong u (2 * M) := by
          refine mem_locPrincipalCong_iff.mpr ⟨fun i j ↦ ?_, by rw [conj_diag_x_one_det]; exact hdet⟩
          rw [conj_diag_x_one_val]; fin_cases i <;> fin_cases j <;> simp
          · exact (hcon 0 0).trans (WithZero.exp_le_exp.mpr (by omega))
          · rw [hx, exp_neg_one_inv]; exact (mul_le_mul_of_nonneg_left h01 zero_le).trans (by rw [← WithZero.exp_add]; exact WithZero.exp_le_exp.mpr (by omega))
          · rw [hx]; exact ((mul_le_of_le_one_left' (exp_neg_le_one 1)).trans h10).trans (WithZero.exp_le_exp.mpr (by omega))
          · exact (hcon 1 1).trans (WithZero.exp_le_exp.mpr (by omega))
        have hh_inv : h⁻¹ ∈ locPrincipalCong u (2 * M) := let hi := mem_locPrincipalCong_iff.mp (inv_mem hh_cong); mem_locPrincipalCong_iff.mpr ⟨fun i j ↦ (hi.1 i j).trans (WithZero.exp_le_exp.mpr (by omega)), hi.2⟩
        have hcomm_mem : (g₀⁻¹ * h * g₀) * h⁻¹ ∈ J := hSL_mem _ (mul_mem hconj_cong hh_inv) (by rw [Units.val_mul, Matrix.det_mul, conj_diag_x_one_det, show (h⁻¹).val.det = (h.val.det)⁻¹ by simp, mul_inv_cancel₀ (fun h0 ↦ by simp [h0] at hdet)])
        change g₀⁻¹ * h * g₀ ∈ J; rw [show g₀⁻¹ * h * g₀ = ((g₀⁻¹ * h * g₀) * h⁻¹) * h by group]; exact mul_mem hcomm_mem hhJ
      have hJplus_le : Jplus ≤ locMaxCompact u := fun _ hk ↦ locGamma0_le_locMaxCompact u 1 (hJ_gamma0 hk.1)
      let f_quot : Jplus ⧸ H.subgroupOf Jplus → locMaxCompact u ⧸ (locPrincipalCong u (2 * M + 1)).subgroupOf (locMaxCompact u) :=
        fun q ↦ QuotientGroup.mk ⟨(q.out : Jplus).val, hJplus_le (q.out : Jplus).2⟩
      have := finite_locMaxCompact_quot_principalCong u hx (2 * M + 1)
      refine Finite.of_injective f_quot fun q₁ q₂ hq ↦ ?_
      have hq' : (QuotientGroup.mk ⟨(q₁.out : Jplus).val, hJplus_le (q₁.out : Jplus).2⟩ : locMaxCompact u ⧸ (locPrincipalCong u (2 * M + 1)).subgroupOf (locMaxCompact u)) = QuotientGroup.mk ⟨(q₂.out : Jplus).val, hJplus_le (q₂.out : Jplus).2⟩ := hq
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hq'
      have hmem := hP_le_H (show (q₁.out : Jplus)⁻¹ * (q₂.out : Jplus) ∈ (locPrincipalCong u (2 * M + 1)).subgroupOf Jplus from hq')
      rw [← QuotientGroup.eq] at hmem; simpa [QuotientGroup.out_eq'] using hmem
  let : Fintype (Jplus ⧸ H.subgroupOf Jplus) := Fintype.ofFinite _; let m := Fintype.card (Jplus ⧸ H.subgroupOf Jplus); let e := (Fintype.equivFin (Jplus ⧸ H.subgroupOf Jplus)).symm
  let t : Fin m → GL (Fin 2) (New.LocField u) := fun i ↦ ((e i).out : Jplus).val
  refine ⟨m, t, Fintype.card_ne_zero, fun i ↦ ((e i).out : Jplus).2.1, fun i ↦ ((e i).out : Jplus).2.2, fun k hkJ ↦ ?_, fun b b' i i' hmem ↦ ?_⟩
  · have hk11 : Valued.v (k.val 1 1) = 1 := (val_diag_eq_one_of_mem_locGamma0 (hJ_gamma0 hkJ)).2
    obtain ⟨b, hb⟩ := exists_val_sub_tameResLift_lt (y := k.val 0 1 * (k.val 1 1)⁻¹) (by rw [Valuation.map_mul, map_inv₀, hk11, inv_one, mul_one]; exact (mem_locGamma0_one_iff.mp (hJ_gamma0 hkJ)).1 0 1)
    let n_b := Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b); have hk'_mem : n_b⁻¹ * k ∈ J := mul_mem (inv_mem (hunip _ (val_tameResLift_le u b))) hkJ
    have hk'01 : Valued.v ((n_b⁻¹ * k).val 0 1) ≤ WithZero.exp (-1) := by
      rw [← tame_val_lt_one_iff, show (n_b⁻¹ * k).val 0 1 = k.val 1 1 * (k.val 0 1 * (k.val 1 1)⁻¹ - tameResLift u b) by
        rw [upperRightHom_inv, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, upperRightHom_val]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, neg_mul]
        rw [mul_sub, mul_left_comm, mul_inv_cancel₀ (fun h ↦ by simp [h] at hk11), mul_one]; ring, Valuation.map_mul, hk11, one_mul]; exact hb
    let i := e.symm (QuotientGroup.mk ⟨n_b⁻¹ * k, (hJplus_char hk'_mem).mpr hk'01⟩); refine ⟨b, i, ?_⟩
    have hH := QuotientGroup.eq.mp ((QuotientGroup.out_eq' (e i)).trans (e.apply_symm_apply _)); rw [Subgroup.mem_subgroupOf] at hH
    rw [show (n_b * t i * g₀)⁻¹ * (k * g₀) = g₀⁻¹ * ((t i)⁻¹ * (n_b⁻¹ * k)) * g₀ by group]; exact hH.2
  · have hti : t i ∈ Jplus := ((e i).out : Jplus).2; have hti' : t i' ∈ Jplus := ((e i').out : Jplus).2
    have hmem' : (t i)⁻¹ * (Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b))⁻¹ * Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b') * t i' ∈ H := by
      refine ⟨J.mul_mem (J.mul_mem (J.mul_mem (J.inv_mem hti.1) (J.inv_mem (hunip _ (val_tameResLift_le u b)))) (hunip _ (val_tameResLift_le u b'))) hti'.1, ?_⟩
      change g₀⁻¹ * _ * g₀ ∈ J; rw [show g₀⁻¹ * ((t i)⁻¹ * (Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b))⁻¹ * Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b') * t i') * g₀ = (Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b) * t i * g₀)⁻¹ * (Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b') * t i' * g₀) by group]; exact hmem
    have hy01 : Valued.v (((t i)⁻¹ * (Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b))⁻¹ * Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b') * t i').val 0 1) < 1 := tame_val_lt_one_iff.mpr ((hJplus_char (hH_le hmem').1).mp (hH_le hmem'))
    have hA_p : (t i)⁻¹ ∈ Jplus := inv_mem hti; have hA00 : Valued.v ((t i)⁻¹.val 0 0) = 1 := (val_diag_eq_one_of_mem_locGamma0 (hJ_gamma0 hA_p.1)).1
    have hB11 : Valued.v ((t i').val 1 1) = 1 := (val_diag_eq_one_of_mem_locGamma0 (hJ_gamma0 hti'.1)).2
    have h_err : Valued.v ((t i)⁻¹.val 0 0 * (t i').val 0 1 + (t i)⁻¹.val 0 1 * (t i').val 1 1) < 1 := (Valuation.map_add _ _ _).trans_lt (max_lt
      (by rw [Valuation.map_mul, hA00, one_mul, tame_val_lt_one_iff]; exact (hJplus_char hti'.1).mp hti') (by rw [Valuation.map_mul, hB11, mul_one, tame_val_lt_one_iff]; exact (hJplus_char hA_p.1).mp hA_p))
    have h_entry : ((t i)⁻¹ * (Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b))⁻¹ * Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b') * t i').val 0 1 = (t i)⁻¹.val 0 0 * (t i').val 1 1 * (tameResLift u b' - tameResLift u b) + ((t i)⁻¹.val 0 0 * (t i').val 0 1 + (t i)⁻¹.val 0 1 * (t i').val 1 1) := by
      have hN : ((Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b))⁻¹ * Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b')).val = !![1, tameResLift u b' - tameResLift u b; 0, 1] := by
        rw [upperRightHom_inv, Units.val_mul, upperRightHom_val, upperRightHom_val]; ext k l; fin_cases k <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, add_comm]
      rw [mul_assoc ((t i)⁻¹), Units.val_mul, Units.val_mul, hN]; simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    have hb_eq : b = b' := (tameResLift_eq_of_val_sub_lt (by
      have hsub := (Valuation.map_sub Valued.v _ _).trans_lt (max_lt hy01 h_err)
      rw [show ((t i)⁻¹ * (Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b))⁻¹ * Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b') * t i').val 0 1 - ((t i)⁻¹.val 0 0 * (t i').val 0 1 + (t i)⁻¹.val 0 1 * (t i').val 1 1) = (t i)⁻¹.val 0 0 * (t i').val 1 1 * (tameResLift u b' - tameResLift u b) by rw [h_entry]; ring, Valuation.map_mul, Valuation.map_mul, hA00, hB11, one_mul, one_mul] at hsub; exact hsub)).symm
    refine ⟨hb_eq, ?_⟩; rw [hb_eq] at hmem'; simp only [mul_assoc] at hmem'; simp only [inv_mul_cancel_left] at hmem'
    have hi_H : (e i).out⁻¹ * (e i').out ∈ H.subgroupOf Jplus := hmem'; exact e.injective (by simpa [QuotientGroup.out_eq'] using QuotientGroup.eq.mpr hi_H)

variable {D : QuatAlg F} {u : New.FinPlace F} {φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- If `f` is right-invariant under a level `K` maximal compact at `u`, then `R(diag(1, x)) f` is
right-invariant under `quatLocEmb (Γ₀(u))`. -/
theorem rightTranslate_diag_gamma0_invariant {K : Subgroup D.QuatAdelic}
    (hK_max : IsMaximalCompactAt D K u φ_u) {x : (New.LocField u)ˣ}
    (hx : Valued.v x.val = WithZero.exp (-1)) {f : D.QuatAdelic → V}
    (hf : ∀ w ∈ K, ∀ g : D.QuatAdelic, f (g * w) = f g)
    {κ : GL (Fin 2) (New.LocField u)} (hκ : κ ∈ locGamma0 u 1) (g : D.QuatAdelic) :
    quatRightTranslate (D.diagAtPlace u φ_u 1 x) f (g * quatLocEmb D u φ_u κ) =
      quatRightTranslate (D.diagAtPlace u φ_u 1 x) f g := by
  let d := TauCeti.diagGL ![1, x]; have hd : D.diagAtPlace u φ_u 1 x = quatLocEmb D u φ_u d := (quatLocEmb_diagGL 1 x).symm
  change f (g * quatLocEmb D u φ_u κ * D.diagAtPlace u φ_u 1 x) = f (g * D.diagAtPlace u φ_u 1 x)
  rw [hd, show g * quatLocEmb D u φ_u κ * quatLocEmb D u φ_u d = (g * quatLocEmb D u φ_u d) * quatLocEmb D u φ_u (d⁻¹ * κ * d) by simp only [map_mul, map_inv]; group]
  exact hf _ (quatLocEmb_mem_of_isMaximalCompactAt hK_max (conj_diag_one_mem_locMaxCompact hx hκ)) _

/-- **`U_{u,x}` at a general level `K'`**: if `K'` has `u`-component `N(𝓞_u) ≤ K'_u ≤ Γ₀(u)`,
there is `m ≥ 1` such that on functions right-invariant under `K'` and `quatLocEmb (Γ₀(u))` the
Hecke operator of `diag(x, 1)` at level `K'` is `m • tameExplicitU`. -/
theorem exists_quatHeckeOp_eq_smul_tameExplicitU {K' : Subgroup D.QuatAdelic}
    {K'_u : Subgroup (GL (Fin 2) (New.LocField u))} (hK'_lev : IsLocalLevelAt D K' u φ_u K'_u)
    (hK'_gamma0 : K'_u ≤ locGamma0 u 1)
    (hK'_unip : ∀ g : GL (Fin 2) (New.LocField u),
      g.val 0 0 = 1 → g.val 1 0 = 0 → g.val 1 1 = 1 → Valued.v (g.val 0 1) ≤ 1 → g ∈ K'_u)
    {x : (New.LocField u)ˣ} (hx : Valued.v x.val = WithZero.exp (-1)) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ h : D.QuatAdelic → V,
      (∀ w ∈ K', ∀ g : D.QuatAdelic, h (g * w) = h g) →
      (∀ κ ∈ locGamma0 u 1, ∀ g : D.QuatAdelic, h (g * quatLocEmb D u φ_u κ) = h g) →
      quatHeckeOp (D.diagAtPlace u φ_u x 1) K' h = (m : ℂ) • tameExplicitU D u φ_u x h := by
  classical
  obtain ⟨m, t, hm, ht_mem, ht_conj, hcover, hinj⟩ := exists_tameLevel_general_coset_reps hx hK'_gamma0 hK'_unip
  let : Fintype (New.ResField u) := Fintype.ofFinite _; let g₀ := TauCeti.diagGL ![x, (1 : (New.LocField u)ˣ)]
  let a : New.ResField u × Fin m → GL (Fin 2) (New.LocField u) := fun p ↦ Matrix.GeneralLinearGroup.upperRightHom (tameResLift u p.1) * t p.2 * g₀
  refine ⟨m, hm, fun h hh_K' hh_gamma0 ↦ ?_⟩
  have hunip : ∀ b : New.ResField u, Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b) ∈ K'_u := fun b ↦ hK'_unip _ (by simp) (by simp) (by simp) (by simpa using val_tameResLift_le u b)
  rw [← quatLocEmb_diagGL x 1, quatHeckeOp_eq_sum_of_local_reps hK'_lev (a := a)
    (fun p ↦ ⟨Matrix.GeneralLinearGroup.upperRightHom (tameResLift u p.1) * t p.2, mul_mem (hunip p.1) (ht_mem p.2), 1, one_mem _, (mul_one _).symm⟩)
    (fun k hk ↦ let ⟨b, i, hi⟩ := hcover k hk; ⟨(b, i), hi⟩) (fun p q hmem ↦ let ⟨hb, hi⟩ := hinj p.1 q.1 p.2 q.2 hmem; Prod.ext hb hi) hh_K']
  funext g; simp only [Finset.sum_apply, Pi.smul_apply, tameExplicitU_apply, quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
  have hterm : ∀ (b : New.ResField u) (i : Fin m), h (g * quatLocEmb D u φ_u (a (b, i))) = h (g * quatLocEmb D u φ_u (tameUpperRep x b)) := fun b i ↦ by
    rw [show a (b, i) = tameUpperRep x b * (g₀⁻¹ * t i * g₀) by simp only [a, tameUpperRep, g₀]; group, map_mul, ← mul_assoc]; exact hh_gamma0 _ (ht_conj i) _
  simp_rw [hterm, Fintype.sum_prod_type_right, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ m, finsum_eq_sum_of_fintype]

end TameHeckeIndex

end Lib.HilbertGalois.BaseChange
