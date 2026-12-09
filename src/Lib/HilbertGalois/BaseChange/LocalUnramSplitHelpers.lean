module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalUnramCohomology
import Lib.HilbertGalois.BaseChange.LocalUnramHelpers
import Lib.HilbertGalois.BaseChange.LocalUnramNorm
import Lib.HilbertGalois.BaseChange.LocalUnramTestFn
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Split-torus helpers for the inert unramified fundamental lemma

Provides:
* `unram_exists_diag_twisted_conj_of_split_norm`: diagonalization of `δ` with regular split norm;
* `unram_diag_twistedCentralizer_eq`, `unram_diag_twistedCompactModCenter_eq`;
* `unram_split_diag_normalize_ratio`: normalizes `α₁ / α₂` via `u₀ ∈ 𝓞_wˣ` so
  `v_w(α₁' / α₂ - 1) = v_u(μ₁ / μ₂ - 1)`;
* `unram_split_twisted_unipotent_descent`: `v_w(a σ_loc(b) - b) ≤ 1 → b ∈ ι(F_u) + 𝓞_w`;
* `unram_gl2_iwasawa_right_diag`: Iwasawa decomposition mod `map ι (diag)` and `GL₂(𝓞_w)`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section UnramSplitHelpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma map_ringHom_one {w : New.FinPlace L} (g : GL (Fin 2) (New.LocField w)) :
    Matrix.GeneralLinearGroup.map (1 : New.LocField w →+* New.LocField w) g = g := by ext i j; rfl

private lemma v_sigma_pow {w : New.FinPlace L} (σ_loc : New.LocField w →+* New.LocField w)
    (hσ_val : ∀ z : New.LocField w, Valued.v (σ_loc z) = Valued.v z) (i : ℕ) (z : New.LocField w) :
    Valued.v ((σ_loc ^ i) z) = Valued.v z := by
  induction i with | zero => simp | succ i ih => rw [pow_succ']; exact (hσ_val _).trans ih

private lemma locTwistedNorm_diag_p {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (α₁ α₂ : (New.LocField w)ˣ) :
    locTwistedNorm (New.locMap σ.toRingHom hw_fix) p (TauCeti.diagGL ![α₁, α₂]) =
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw)
        (TauCeti.diagGL ![localNormAt hw α₁, localNormAt hw α₂]) := by
  let σ_loc := New.locMap σ.toRingHom hw_fix
  have hdiag : ∀ n : ℕ, locTwistedNorm σ_loc n (TauCeti.diagGL ![α₁, α₂]) =
      TauCeti.diagGL ![∏ i ∈ Finset.range n, Units.map (σ_loc ^ i).toMonoidHom α₁,
        ∏ i ∈ Finset.range n, Units.map (σ_loc ^ i).toMonoidHom α₂] := fun n ↦ by
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [locTwistedNorm]
    | succ n ih =>
      rw [locTwistedNorm, ih]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Finset.prod_range_succ', pow_succ', mul_comm]
  rw [hdiag p]; ext i j; fin_cases i <;> fin_cases j <;> simp [σ_loc, unram_localNormAt_eq_prod hw hp hdeg σ hσ_ord hw_fix]

private lemma diag_of_comm_diag {R : Type*} [Field R] {d₁ d₂ : Rˣ} (hd : d₁ ≠ d₂)
    {M : GL (Fin 2) R} (hcomm : M * TauCeti.diagGL ![d₁, d₂] = TauCeti.diagGL ![d₁, d₂] * M) :
    M.val 0 1 = 0 ∧ M.val 1 0 = 0 := by
  have hd_val : d₁.val ≠ d₂.val := fun h ↦ hd (Units.ext h)
  refine ⟨?_, ?_⟩
  · have hmat := congrArg (fun X : GL (Fin 2) R ↦ X.val 0 1) hcomm; simp [Matrix.mul_apply, Fin.sum_univ_two] at hmat
    exact (mul_eq_zero.mp (by linear_combination hmat : M.val 0 1 * (d₂.val - d₁.val) = 0)).resolve_right (sub_ne_zero.mpr hd_val.symm)
  · have hmat := congrArg (fun X : GL (Fin 2) R ↦ X.val 1 0) hcomm; simp [Matrix.mul_apply, Fin.sum_univ_two] at hmat
    exact (mul_eq_zero.mp (by linear_combination hmat : M.val 1 0 * (d₁.val - d₂.val) = 0)).resolve_right (sub_ne_zero.mpr hd_val)

private lemma v_prod_sub_one_le {R : Type*} [Field R] [Valued R (WithZero (Multiplicative ℤ))]
    (r : WithZero (Multiplicative ℤ)) {n : ℕ} (f : ℕ → R)
    (hf1 : ∀ i < n, Valued.v (f i) ≤ 1) (hfr : ∀ i < n, Valued.v (f i - 1) ≤ r) :
    Valued.v (∏ i ∈ Finset.range n, f i) ≤ 1 ∧ Valued.v ((∏ i ∈ Finset.range n, f i) - 1) ≤ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hP1, hPr⟩ := ih (fun i hi ↦ hf1 i (Nat.lt_succ_of_lt hi)) (fun i hi ↦ hfr i (Nat.lt_succ_of_lt hi))
    rw [Finset.prod_range_succ]
    refine ⟨by rw [Valuation.map_mul]; exact mul_le_one' hP1 (hf1 n (Nat.lt_succ_self n)), ?_⟩
    rw [show (∏ i ∈ Finset.range n, f i) * f n - 1 =
      (∏ i ∈ Finset.range n, f i) * (f n - 1) + ((∏ i ∈ Finset.range n, f i) - 1) by ring]
    exact (Valuation.map_add _ _ _).trans (max_le
      (by rw [Valuation.map_mul]; exact (mul_le_of_le_one_left' hP1).trans (hfr n (Nat.lt_succ_self n))) hPr)

/-- Diagonalization of any `δ ∈ GL₂(L_w)` whose `p`-fold twisted norm is conjugate to
`diag(μ₁, μ₂)` (`μ₁ ≠ μ₂`). -/
theorem unram_exists_diag_twisted_conj_of_split_norm {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) {μ₁ μ₂ : (New.LocField u)ˣ}
    (hμ_ne : μ₁ ≠ μ₂) {δ : GL (Fin 2) (New.LocField w)}
    (hnorm : IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ (TauCeti.diagGL ![μ₁, μ₂])) :
    let σ_loc := New.locMap σ.toRingHom hw_fix
    ∃ (h : GL (Fin 2) (New.LocField w)) (α₁ α₂ : (New.LocField w)ˣ),
      localNormAt hw α₁ = μ₁ ∧ localNormAt hw α₂ = μ₂ ∧
      h⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc h = TauCeti.diagGL ![α₁, α₂] := by
  let σ_loc := New.locMap σ.toRingHom hw_fix; let ι := New.locMap (algebraMap F L) hw
  have hσ_pow_p : σ_loc ^ p = 1 := unram_locMap_sigma_pow σ hσ_ord hw_fix
  have hσ_comp_ι : σ_loc.comp ι = ι := unram_locMap_sigma_comp_incl hw σ hw_fix
  obtain ⟨h, hh⟩ := hnorm; set δ' := h⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc h
  have hNδ' : locTwistedNorm σ_loc p δ' = Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![μ₁, μ₂]) := by
    rw [unram_locTwistedNorm_conj, hσ_pow_p, map_ringHom_one]; exact hh
  have hcomm : δ' * locTwistedNorm σ_loc p δ' = locTwistedNorm σ_loc p δ' * δ' := by
    have hmap_N : Matrix.GeneralLinearGroup.map σ_loc (locTwistedNorm σ_loc p δ') = locTwistedNorm σ_loc p δ' := by
      rw [hNδ']; ext i j; simp [← RingHom.comp_apply, hσ_comp_ι]
    calc δ' * locTwistedNorm σ_loc p δ' = δ' * Matrix.GeneralLinearGroup.map σ_loc (locTwistedNorm σ_loc p δ') := by rw [hmap_N]
      _ = locTwistedNorm σ_loc p δ' * Matrix.GeneralLinearGroup.map (σ_loc ^ p) δ' := unram_locTwistedNorm_succ_right σ_loc p δ'
      _ = locTwistedNorm σ_loc p δ' * δ' := by rw [hσ_pow_p, map_ringHom_one]
  rw [hNδ', show Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![μ₁, μ₂]) =
    TauCeti.diagGL ![Units.map ι.toMonoidHom μ₁, Units.map ι.toMonoidHom μ₂] by ext i j; fin_cases i <;> fin_cases j <;> simp] at hcomm
  obtain ⟨h01, h10⟩ := diag_of_comm_diag (fun heq ↦ hμ_ne (Units.ext (ι.injective (congrArg Units.val heq)))) hcomm
  have hdet_ne : δ'.val.det ≠ 0 := δ'.det.ne_zero
  rw [Matrix.det_fin_two, h01, h10, mul_zero, sub_zero] at hdet_ne
  let α₁ := Units.mk0 (δ'.val 0 0) (left_ne_zero_of_mul hdet_ne)
  let α₂ := Units.mk0 (δ'.val 1 1) (right_ne_zero_of_mul hdet_ne)
  have hδ'_diag : δ' = TauCeti.diagGL ![α₁, α₂] := by ext i j; fin_cases i <;> fin_cases j <;> simp [α₁, α₂, h01, h10]
  have hNdiag := locTwistedNorm_diag_p hw hp hdeg σ hσ_ord hw_fix α₁ α₂; rw [← hδ'_diag, hNδ'] at hNdiag
  exact ⟨h, α₁, α₂, Units.ext (ι.injective (by simpa using (congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.val 0 0) hNdiag).symm)),
    Units.ext (ι.injective (by simpa using (congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.val 1 1) hNdiag).symm)), hδ'_diag⟩

/-- The twisted centralizer of `diag(α₁, α₂)` equals the image under `map ι` of the centralizer
of `diag(μ₁, μ₂)` (`μ₁ ≠ μ₂`). -/
theorem unram_diag_twistedCentralizer_eq {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) {μ₁ μ₂ : (New.LocField u)ˣ}
    (hμ_ne : μ₁ ≠ μ₂) {α₁ α₂ : (New.LocField w)ˣ}
    (hα₁ : localNormAt hw α₁ = μ₁) (hα₂ : localNormAt hw α₂ = μ₂) :
    locTwistedCentralizer (New.locMap σ.toRingHom hw_fix) (TauCeti.diagGL ![α₁, α₂]) =
      (locCentralizer (TauCeti.diagGL ![μ₁, μ₂])).map
        (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw)) := by
  let σ_loc := New.locMap σ.toRingHom hw_fix; let ι := New.locMap (algebraMap F L) hw
  have hσ_pow_p : σ_loc ^ p = 1 := unram_locMap_sigma_pow σ hσ_ord hw_fix
  have hσ_comp_ι : σ_loc.comp ι = ι := unram_locMap_sigma_comp_incl hw σ hw_fix
  have hNdiag : locTwistedNorm σ_loc p (TauCeti.diagGL ![α₁, α₂]) = Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![μ₁, μ₂]) := by
    rw [locTwistedNorm_diag_p hw hp hdeg σ hσ_ord hw_fix α₁ α₂, hα₁, hα₂]
  ext h; constructor
  · intro hh
    have hh' : h⁻¹ * TauCeti.diagGL ![α₁, α₂] * Matrix.GeneralLinearGroup.map σ_loc h = TauCeti.diagGL ![α₁, α₂] := hh
    have hNconj := congrArg (locTwistedNorm σ_loc p) hh'; rw [unram_locTwistedNorm_conj, hσ_pow_p, map_ringHom_one, hNdiag] at hNconj
    have hcomm : h * TauCeti.diagGL ![Units.map ι.toMonoidHom μ₁, Units.map ι.toMonoidHom μ₂] =
        TauCeti.diagGL ![Units.map ι.toMonoidHom μ₁, Units.map ι.toMonoidHom μ₂] * h := by
      rw [show TauCeti.diagGL ![Units.map ι.toMonoidHom μ₁, Units.map ι.toMonoidHom μ₂] =
        Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![μ₁, μ₂]) by ext i j; fin_cases i <;> fin_cases j <;> simp]
      calc h * Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![μ₁, μ₂])
          = h * (h⁻¹ * Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![μ₁, μ₂]) * h) := by rw [hNconj]
        _ = Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![μ₁, μ₂]) * h := by group
    obtain ⟨h01, h10⟩ := diag_of_comm_diag (fun heq ↦ hμ_ne (Units.ext (ι.injective (congrArg Units.val heq)))) hcomm
    have hdet : h.val.det ≠ 0 := h.det.ne_zero; rw [Matrix.det_fin_two, h01, h10, mul_zero, sub_zero] at hdet
    have hmul_eq : TauCeti.diagGL ![α₁, α₂] * Matrix.GeneralLinearGroup.map σ_loc h = h * TauCeti.diagGL ![α₁, α₂] := by
      calc TauCeti.diagGL ![α₁, α₂] * Matrix.GeneralLinearGroup.map σ_loc h
          = h * (h⁻¹ * TauCeti.diagGL ![α₁, α₂] * Matrix.GeneralLinearGroup.map σ_loc h) := by group
        _ = h * TauCeti.diagGL ![α₁, α₂] := by rw [hh']
    obtain ⟨d₁, hd₁⟩ := (unram_fixedField_eq_range hw hp hdeg hw_inert σ hσ_ord hw_fix (h.val 0 0)).mp
      (mul_left_cancel₀ α₁.ne_zero (by have h00 := congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.val 0 0) hmul_eq; simp [Matrix.mul_apply, Fin.sum_univ_two] at h00; linear_combination h00))
    obtain ⟨d₂, hd₂⟩ := (unram_fixedField_eq_range hw hp hdeg hw_inert σ hσ_ord hw_fix (h.val 1 1)).mp
      (mul_left_cancel₀ α₂.ne_zero (by have h11 := congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.val 1 1) hmul_eq; simp [Matrix.mul_apply, Fin.sum_univ_two] at h11; linear_combination h11))
    let t := TauCeti.diagGL ![Units.mk0 d₁ (fun h0 ↦ left_ne_zero_of_mul hdet (by rw [← hd₁, h0, map_zero])),
      Units.mk0 d₂ (fun h0 ↦ right_ne_zero_of_mul hdet (by rw [← hd₂, h0, map_zero]))]
    refine ⟨t, ?_, by ext i j; fin_cases i <;> fin_cases j <;> simp [t, hd₁, hd₂, h01, h10]⟩
    change t⁻¹ * TauCeti.diagGL ![μ₁, μ₂] * t = TauCeti.diagGL ![μ₁, μ₂]; rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [t, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · rintro ⟨t, ht, rfl⟩
    have ht_comm : t * TauCeti.diagGL ![μ₁, μ₂] = TauCeti.diagGL ![μ₁, μ₂] * t := by
      have ht' : t⁻¹ * TauCeti.diagGL ![μ₁, μ₂] * t = TauCeti.diagGL ![μ₁, μ₂] := ht
      calc t * TauCeti.diagGL ![μ₁, μ₂] = t * (t⁻¹ * TauCeti.diagGL ![μ₁, μ₂] * t) := by rw [ht']
        _ = TauCeti.diagGL ![μ₁, μ₂] * t := by group
    obtain ⟨ht01, ht10⟩ := diag_of_comm_diag hμ_ne ht_comm
    have hmap_fix : Matrix.GeneralLinearGroup.map σ_loc (Matrix.GeneralLinearGroup.map ι t) = Matrix.GeneralLinearGroup.map ι t := by
      ext i j; simp [← RingHom.comp_apply, hσ_comp_ι]
    change (Matrix.GeneralLinearGroup.map ι t)⁻¹ * TauCeti.diagGL ![α₁, α₂] * Matrix.GeneralLinearGroup.map σ_loc (Matrix.GeneralLinearGroup.map ι t) = TauCeti.diagGL ![α₁, α₂]
    rw [hmap_fix, mul_assoc, inv_mul_eq_iff_eq_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ht01, ht10, mul_comm]

/-- The twisted compact-mod-center subgroup of `diag(α₁, α₂)` equals the image under `map ι` of
`locCompactModCenter (diag(μ₁, μ₂))`. -/
theorem unram_diag_twistedCompactModCenter_eq {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) {μ₁ μ₂ : (New.LocField u)ˣ}
    (hμ_ne : μ₁ ≠ μ₂) {α₁ α₂ : (New.LocField w)ˣ}
    (hα₁ : localNormAt hw α₁ = μ₁) (hα₂ : localNormAt hw α₂ = μ₂) :
    locTwistedCompactModCenter (New.locMap σ.toRingHom hw_fix) (TauCeti.diagGL ![α₁, α₂]) =
      (locCompactModCenter (TauCeti.diagGL ![μ₁, μ₂])).map
        (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw)) := by
  let ι := New.locMap (algebraMap F L) hw
  have hcent := unram_diag_twistedCentralizer_eq hw hp hdeg hw_inert σ hσ_ord hw_fix hμ_ne hα₁ hα₂
  refine le_antisymm (sup_le ?_ ((Subgroup.closure_le _).mpr ?_))
      (Subgroup.map_le_iff_le_comap.mpr (sup_le ?_ ((Subgroup.closure_le _).mpr ?_)))
  · intro t ⟨⟨z, hz⟩, ht_cent⟩
    obtain ⟨t₀, ht₀_cent, ht₀_eq⟩ := (hcent ▸ ht_cent : t ∈ (locCentralizer (TauCeti.diagGL ![μ₁, μ₂])).map (Matrix.GeneralLinearGroup.map ι))
    have h00 : ι (t₀.val 0 0) = z.val := by simpa using congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.val 0 0) (ht₀_eq.trans hz.symm)
    have h11 : ι (t₀.val 1 1) = z.val := by simpa using congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.val 1 1) (ht₀_eq.trans hz.symm)
    have h01 : t₀.val 0 1 = 0 := ι.injective (by simpa using congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.val 0 1) (ht₀_eq.trans hz.symm))
    have h10 : t₀.val 1 0 = 0 := ι.injective (by simpa using congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.val 1 0) (ht₀_eq.trans hz.symm))
    let z₀ := Units.mk0 (t₀.val 0 0) fun h0 ↦ z.ne_zero (by rw [← h00, h0, map_zero])
    exact ⟨t₀, Subgroup.mem_sup_left ⟨⟨z₀, by ext i j; fin_cases i <;> fin_cases j <;> simp [z₀, ι.injective (h00.trans h11.symm), h01, h10]⟩, ht₀_cent⟩, ht₀_eq⟩
  · intro t ⟨ht_cent, htr, hdet⟩
    obtain ⟨t₀, ht₀_cent, rfl⟩ := (hcent ▸ ht_cent : t ∈ (locCentralizer (TauCeti.diagGL ![μ₁, μ₂])).map (Matrix.GeneralLinearGroup.map ι))
    exact ⟨t₀, Subgroup.mem_sup_right (Subgroup.subset_closure ⟨ht₀_cent,
      by rw [← unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix]; simpa [Matrix.trace, Fin.sum_univ_two] using htr,
      by rw [← unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix]; simpa [Matrix.det_fin_two] using hdet⟩), rfl⟩
  · rintro t₀ ⟨⟨z₀, rfl⟩, ht₀_cent⟩
    exact Subgroup.mem_sup_left ⟨⟨Units.map ι.toMonoidHom z₀, by ext i j; fin_cases i <;> fin_cases j <;> simp [ι]⟩, hcent.symm ▸ ⟨_, ht₀_cent, rfl⟩⟩
  · intro t₀ ⟨ht₀_cent, htr₀, hdet₀⟩
    refine Subgroup.mem_sup_right (Subgroup.subset_closure ⟨hcent.symm ▸ ⟨t₀, ht₀_cent, rfl⟩, ?_, ?_⟩)
    · rw [show (Matrix.GeneralLinearGroup.map ι t₀).val.trace = ι t₀.val.trace by simp [Matrix.trace, Fin.sum_univ_two], unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix]; exact htr₀
    · rw [show (Matrix.GeneralLinearGroup.map ι t₀).val.det = ι t₀.val.det by simp [Matrix.det_fin_two], unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix]; exact hdet₀

/-- When `v_u(μ₁) = v_u(μ₂)` (`μ₁ ≠ μ₂`), `σ_loc`-conjugation by a unit `u₀ ∈ 𝓞_wˣ` normalizes
`α₁` to `α₁'` with `v_w(α₁' / α₂ - 1) = v_u(μ₁ / μ₂ - 1)`. -/
theorem unram_split_diag_normalize_ratio {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) {μ₁ μ₂ : (New.LocField u)ˣ}
    (hμ_ne : μ₁ ≠ μ₂) (hv_eq : Valued.v μ₁.val = Valued.v μ₂.val)
    {α₁ α₂ : (New.LocField w)ˣ}
    (hα₁ : localNormAt hw α₁ = μ₁) (hα₂ : localNormAt hw α₂ = μ₂) :
    ∃ u₀ : (New.LocField w)ˣ, Valued.v u₀.val = 1 ∧
      let α₁' := u₀⁻¹ * α₁ * Units.map (New.locMap σ.toRingHom hw_fix).toMonoidHom u₀
      localNormAt hw α₁' = μ₁ ∧
      Valued.v ((α₁' * α₂⁻¹).val - 1) = Valued.v ((μ₁ * μ₂⁻¹).val - 1) := by
  let σ_loc := New.locMap σ.toRingHom hw_fix; let ι := New.locMap (algebraMap F L) hw
  have hσ_pow_p : σ_loc ^ p = 1 := unram_locMap_sigma_pow σ hσ_ord hw_fix
  have hσ_val : ∀ z : New.LocField w, Valued.v (σ_loc z) = Valued.v z := unram_v_sigma σ hw_fix
  let lam := μ₁ * μ₂⁻¹
  have hlam_val : Valued.v lam.val = 1 := by simp [lam, Units.val_mul, Units.val_inv_eq_inv_val, hv_eq]
  have hlam_sub_le : Valued.v (lam.val - 1) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hlam_val.le (by simp))
  have hnorm_lower : ∀ z : (New.LocField w)ˣ, Valued.v z.val ≤ 1 → localNormAt hw z = lam → Valued.v (lam.val - 1) ≤ Valued.v (z.val - 1) := fun z hz1 hzN ↦ by
    have hprod_eq : ι lam.val = ∏ i ∈ Finset.range p, (σ_loc ^ i) z.val := by rw [← hzN]; exact unram_localNormAt_eq_prod hw hp hdeg σ hσ_ord hw_fix z
    rw [show Valued.v (lam.val - 1) = Valued.v (ι lam.val - 1) by rw [← unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix (lam.val - 1), map_sub, map_one], hprod_eq]
    exact (v_prod_sub_one_le (Valued.v (z.val - 1)) (fun i ↦ (σ_loc ^ i) z.val) (fun i _ ↦ (v_sigma_pow σ_loc hσ_val i z.val).symm ▸ hz1)
      (fun i _ ↦ by rw [show (σ_loc ^ i) z.val - 1 = (σ_loc ^ i) (z.val - 1) by simp, v_sigma_pow σ_loc hσ_val])).2
  have hnorm_sigma : ∀ u₀ : (New.LocField w)ˣ, localNormAt hw (Units.map σ_loc.toMonoidHom u₀) = localNormAt hw u₀ := fun u₀ ↦ by
    apply Units.ext; apply ι.injective; dsimp [σ_loc]
    rw [unram_localNormAt_eq_prod hw hp hdeg σ hσ_ord hw_fix, unram_localNormAt_eq_prod hw hp hdeg σ hσ_ord hw_fix]
    change ∏ i ∈ Finset.range p, (σ_loc ^ i) (σ_loc u₀.val) = ∏ i ∈ Finset.range p, (σ_loc ^ i) u₀.val
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one.mpr hp.pos
    rw [Finset.prod_congr rfl (fun i _ ↦ show (σ_loc ^ i) (σ_loc u₀.val) = (σ_loc ^ (i + 1)) u₀.val by rw [pow_succ]; rfl),
      hk, Finset.prod_range_succ, Finset.prod_range_succ', ← hk, hσ_pow_p, pow_zero, mul_comm]
  rcases eq_or_lt_of_le hlam_sub_le with h_eq1 | h_lt1
  · refine ⟨1, by simp, by simpa using hα₁, ?_⟩
    let z := α₁ * α₂⁻¹; have hzN : localNormAt hw z = lam := by simp [z, lam, hα₁, hα₂]
    have hz_pow : Valued.v z.val ^ p = 1 := by rw [← unram_v_localNormAt hw hw_inert z, hzN, hlam_val]
    have hz_val : Valued.v z.val = 1 := by
      rcases eq_or_ne (Valued.v z.val) 0 with h0 | hne
      · rw [h0, zero_pow hp.ne_zero] at hz_pow; exact absurd hz_pow zero_ne_one
      · have hlog : (p : ℤ) * (Valued.v z.val).log = 0 := by rw [← WithZero.exp_log hne, ← WithZero.exp_nsmul, ← WithZero.exp_zero] at hz_pow; simpa using WithZero.exp_injective hz_pow
        rw [← WithZero.exp_log hne, (mul_eq_zero.mp hlog).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero), WithZero.exp_zero]
    simpa [z, lam] using (le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hz_val.le (by simp))) (h_eq1 ▸ hnorm_lower z hz_val.le hzN)).trans h_eq1.symm
  · have hlam_sub_ne0 : Valued.v (lam.val - 1) ≠ 0 := (Valuation.ne_zero_iff Valued.v).mpr (sub_ne_zero.mpr (fun h ↦ hμ_ne (mul_inv_eq_one.mp (Units.ext h))))
    have hlog_lt : (Valued.v (lam.val - 1)).log < 0 := by rw [← WithZero.exp_log hlam_sub_ne0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h_lt1; exact h_lt1
    let d : ℕ := (-(Valued.v (lam.val - 1)).log).toNat; have hd_pos : 0 < d := by dsimp [d]; omega
    have hd_eq : WithZero.exp (-(d : ℤ)) = Valued.v (lam.val - 1) := by rw [← WithZero.exp_log hlam_sub_ne0]; congr 1; dsimp [d]; omega
    obtain ⟨y, hy_le, hyN⟩ := unram_localNormAt_surj_principal hw hp hdeg hw_inert σ hσ_ord hw_fix hd_pos (a := lam) (by rw [hd_eq])
    rw [hd_eq] at hy_le
    have hy1 : Valued.v y.val ≤ 1 := by rw [show y.val = (y.val - 1) + 1 by ring]; exact (Valuation.map_add _ _ _).trans (max_le (hy_le.trans h_lt1.le) (by simp))
    have hy_eq : Valued.v (y.val - 1) = Valued.v (lam.val - 1) := le_antisymm hy_le (hnorm_lower y hy1 hyN)
    let c := α₁ * α₂⁻¹ * y⁻¹
    obtain ⟨u₀, hu₀_val, hu₀_eq⟩ := unram_hilbert90_units hw hp hdeg hw_inert σ hσ_ord hw_fix (c := c) (by simp only [c, map_mul, map_inv, hα₁, hα₂, hyN, lam]; group)
    refine ⟨u₀, hu₀_val, ?_, ?_⟩
    · change localNormAt hw (u₀⁻¹ * α₁ * Units.map σ_loc.toMonoidHom u₀) = μ₁
      rw [map_mul, map_mul, map_inv, hnorm_sigma, hα₁, mul_comm (localNormAt hw u₀)⁻¹ μ₁, mul_assoc, inv_mul_cancel, mul_one]
    · have hu₀_field : (α₁.val * α₂.val⁻¹ * y.val⁻¹) * σ_loc u₀.val = u₀.val := by simpa [c, σ_loc, Units.val_mul] using hu₀_eq
      have hprod : ((u₀⁻¹ * α₁ * Units.map σ_loc.toMonoidHom u₀) * α₂⁻¹).val = y.val := by
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map]
        field_simp [u₀.ne_zero, α₂.ne_zero, y.ne_zero] at hu₀_field ⊢; linear_combination hu₀_field
      change Valued.v (((u₀⁻¹ * α₁ * Units.map σ_loc.toMonoidHom u₀) * α₂⁻¹).val - 1) = _; rw [hprod, hy_eq]

/-- Twisted unipotent descent: for `a ∈ 𝓞_wˣ` with `N(a) ≠ 1` and `v_w(a - 1) = v_u(N(a) - 1)`,
every `b ∈ L_w` with `a · σ_loc(b) - b ∈ 𝓞_w` lies in `ι(F_u) + 𝓞_w`. -/
theorem unram_split_twisted_unipotent_descent {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) {a : (New.LocField w)ˣ}
    (ha_val : Valued.v a.val = 1) (hN_ne : localNormAt hw a ≠ 1)
    (hdiff : Valued.v (a.val - 1) = Valued.v ((localNormAt hw a).val - 1))
    {b : New.LocField w} (hb : Valued.v (a.val * New.locMap σ.toRingHom hw_fix b - b) ≤ 1) :
    ∃ x : New.LocField u, Valued.v (b - New.locMap (algebraMap F L) hw x) ≤ 1 := by
  let _ := hN_ne; let σ_loc := New.locMap σ.toRingHom hw_fix; let ι := New.locMap (algebraMap F L) hw
  have hσ_val : ∀ z : New.LocField w, Valued.v (σ_loc z) = Valued.v z := unram_v_sigma σ hw_fix
  let z := a.val * σ_loc b - b; let P : ℕ → New.LocField w := fun n ↦ ∏ i ∈ Finset.range n, (σ_loc ^ i) a.val
  have hiter : ∀ n : ℕ, P n * (σ_loc ^ n) b - b = ∑ i ∈ Finset.range n, P i * (σ_loc ^ i) z := fun n ↦ by
    induction n with | zero => simp [P] | succ n ih =>
      have hstep : (σ_loc ^ n) a.val * (σ_loc ^ (n + 1)) b = (σ_loc ^ n) b + (σ_loc ^ n) z := by
        have hmap := congrArg (σ_loc ^ n) (show a.val * σ_loc b = b + z by dsimp [z]; ring)
        rw [map_mul, map_add] at hmap; convert hmap using 2; rw [pow_succ]; rfl
      dsimp only [P] at ih ⊢; rw [Finset.prod_range_succ, mul_assoc, hstep, mul_add, Finset.sum_range_succ, ← ih]; ring
  have hiter_p := hiter p; dsimp only [P] at hiter_p
  rw [(unram_localNormAt_eq_prod hw hp hdeg σ hσ_ord hw_fix a).symm,
    show (σ_loc ^ p) b = b by rw [unram_locMap_sigma_pow σ hσ_ord hw_fix]; rfl] at hiter_p
  have hsum_le : Valued.v (∑ i ∈ Finset.range p, P i * (σ_loc ^ i) z) ≤ 1 :=
    Valuation.map_sum_le _ fun i _ ↦ by
      have hPi : Valued.v (P i) = 1 := by
        dsimp [P]; rw [map_prod]; exact Finset.prod_eq_one fun j _ ↦ by change Valued.v ((σ_loc ^ j) a.val) = 1; rw [v_sigma_pow σ_loc hσ_val, ha_val]
      rw [Valuation.map_mul, hPi, one_mul, v_sigma_pow σ_loc hσ_val]; exact hb
  have hab_le : Valued.v ((a.val - 1) * b) ≤ 1 := by
    rw [Valuation.map_mul, hdiff, ← unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix ((localNormAt hw a).val - 1),
      map_sub, map_one, ← Valuation.map_mul, show (ι (localNormAt hw a).val - 1) * b = ι (localNormAt hw a).val * b - b by ring, hiter_p]
    exact hsum_le
  have hσb_sub : Valued.v (σ_loc b - b) ≤ 1 := by
    rw [show σ_loc b - b = a.val⁻¹ * (z - (a.val - 1) * b) by dsimp [z]; field_simp [a.ne_zero]; ring,
      Valuation.map_mul, map_inv₀, ha_val, inv_one, one_mul]
    exact (Valuation.map_sub _ _ _).trans (max_le hb hab_le)
  exact unram_additive_hilbert90_int hw hp hdeg hw_inert σ hσ_ord hw_fix hσb_sub

/-- Unramified right Iwasawa decomposition absorbing diagonal units into `GL₂(𝓞_w)`: every
`x ∈ GL₂(L_w)` factors as `map ι (diag(s₁, s₂)) · [[1, b], [0, 1]] · k` with `k ∈ GL₂(𝓞_w)`. -/
theorem unram_gl2_iwasawa_right_diag {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (x : GL (Fin 2) (New.LocField w)) :
    ∃ (s₁ s₂ : (New.LocField u)ˣ) (b : New.LocField w)
      (u_mat k : GL (Fin 2) (New.LocField w)),
      u_mat.val = !![1, b; 0, 1] ∧ k ∈ locMaxCompact w ∧
        x = Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw)
          (TauCeti.diagGL ![s₁, s₂]) * u_mat * k := by
  let ι := New.locMap (algebraMap F L) hw
  have hfactor : ∀ t : (New.LocField w)ˣ, ∃ (s : (New.LocField u)ˣ) (v : (New.LocField w)ˣ),
      Valued.v v.val = 1 ∧ t = Units.map ι.toMonoidHom s * v := fun t ↦ by
    have ht_ne : Valued.v t.val ≠ 0 := (Valuation.ne_zero_iff Valued.v).mpr t.ne_zero
    let s : (New.LocField u)ˣ := (New.uniformizer u) ^ (-(Valued.v t.val).log)
    refine ⟨s, (Units.map ι.toMonoidHom s)⁻¹ * t, ?_, by simp⟩
    have hs_val : Valued.v (ι s.val) = Valued.v t.val := by
      dsimp only [ι, s]; rw [Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀,
        unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix (New.uniformizer u).val,
        New.v_uniformizer, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one, neg_neg, WithZero.exp_log ht_ne]
    simp [hs_val]
  obtain ⟨t₁, t₂, b₀, u₀, k₀, hu₀, hk₀, hx⟩ := gl2_iwasawa_right x
  obtain ⟨s₁, v₁, hv₁, rfl⟩ := hfactor t₁; obtain ⟨s₂, v₂, hv₂, rfl⟩ := hfactor t₂
  let dv := TauCeti.diagGL ![v₁, v₂]
  have hdv_mem : dv ∈ locMaxCompact w := (locMaxCompact_mem_iff dv).mpr ⟨fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [dv, hv₁, hv₂], by simp [dv, hv₁, hv₂]⟩
  let u_mat := dv * u₀ * dv⁻¹; let b := v₁.val * b₀ * v₂.val⁻¹
  have hu_mat : u_mat.val = !![1, b; 0, 1] := by
    have hdv_inv : dv⁻¹ = TauCeti.diagGL ![v₁⁻¹, v₂⁻¹] := by rw [← map_inv]; congr 1; ext i; fin_cases i <;> simp
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [u_mat, dv, b, hdv_inv, hu₀, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_assoc]
  refine ⟨s₁, s₂, b, u_mat, dv * k₀, hu_mat, mul_mem hdv_mem hk₀, ?_⟩
  have hdiag_split : TauCeti.diagGL ![Units.map ι.toMonoidHom s₁ * v₁, Units.map ι.toMonoidHom s₂ * v₂] =
      Matrix.GeneralLinearGroup.map ι (TauCeti.diagGL ![s₁, s₂]) * dv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dv, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hx, hdiag_split]; dsimp [u_mat, ι]; group

end UnramSplitHelpers

end Lib.HilbertGalois.BaseChange
