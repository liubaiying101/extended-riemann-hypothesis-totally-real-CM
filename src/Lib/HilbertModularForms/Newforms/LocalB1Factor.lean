module

public import Lib.HilbertModularForms.Newforms.LocalCentralChar
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Local upper-triangular congruence subgroup `B₁(𝓞_𝔭)` and `K₁(𝔫·𝔭^m)` factorization

Defines `localB1 𝔭` (`[[a, b], [0, 1]]` with `a ∈ 𝓞_𝔭ˣ`, `b ∈ 𝓞_𝔭`) and its principal congruence
subgroups `localB1Cong 𝔭 m := localB1 𝔭 ∩ localPrincipalCong 𝔭 m`, proving:
1. `localB1 𝔭 ≤ localK1 𝔫 𝔭` and `localB1 𝔭` normalizes `localPrincipalCong 𝔭 m`.
2. Factorization `localK1 (𝔫 * 𝔭^m) 𝔭 ⊆ localB1 𝔭 · localPrincipalCong 𝔭 m` when `𝔭 ∣ 𝔫`.
3. Finiteness and index formula `|B₁ / B₁(m+1)| = q_𝔭² · |B₁ / B₁(m)|` for `m ≥ 1`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- Local upper-triangular subgroup `B₁(𝓞_𝔭) = {[[a, b], [0, 1]] : a ∈ 𝓞_𝔭ˣ, b ∈ 𝓞_𝔭}` of
`GL₂(F_𝔭)`. -/
def localB1 (𝔭 : HeightOneSpectrum (𝓞 F)) : Subgroup (GL (Fin 2) (New.LocField 𝔭)) where
  carrier := {g | Valued.v (g.1 0 0) = 1 ∧ Valued.v (g.1 0 1) ≤ 1 ∧ g.1 1 0 = 0 ∧ g.1 1 1 = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have h00 : (a * b).1 0 0 = a.1 0 0 * b.1 0 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, hb.2.2.1]
    have h01 : (a * b).1 0 1 = a.1 0 0 * b.1 0 1 + a.1 0 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, hb.2.2.2]
    have h10 : (a * b).1 1 0 = 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha.2.2.1, hb.2.2.1]
    have h11 : (a * b).1 1 1 = 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha.2.2.1, ha.2.2.2, hb.2.2.2]
    refine ⟨by rw [h00, map_mul, ha.1, hb.1, mul_one], ?_, h10, h11⟩
    rw [h01]
    exact (Valued.v.map_add _ _).trans
      (max_le (by rw [map_mul, ha.1, one_mul]; exact hb.2.1) ha.2.1)
  inv_mem' {a} ha := by
    have hmul : a.1 * a⁻¹.1 = 1 := by simp
    have h10 : a⁻¹.1 1 0 = 0 := by
      have h := congrFun (congrFun hmul 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, ha.2.2.1, ha.2.2.2] using h
    have h11 : a⁻¹.1 1 1 = 1 := by
      have h := congrFun (congrFun hmul 1) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two, ha.2.2.1, ha.2.2.2] using h
    have h00 : Valued.v (a⁻¹.1 0 0) = 1 := by
      have h := congrFun (congrFun hmul 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, mul_zero, add_zero,
        Matrix.one_apply_eq] at h
      have hv := congrArg Valued.v h
      simpa [map_mul, ha.1] using hv
    have h01 : Valued.v (a⁻¹.1 0 1) ≤ 1 := by
      have h := congrFun (congrFun hmul 0) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, h11, mul_one] at h
      have heq : a.1 0 0 * a⁻¹.1 0 1 = -a.1 0 1 := eq_neg_of_add_eq_zero_left h
      have hv := congrArg Valued.v heq
      rw [map_mul, ha.1, one_mul, Valuation.map_neg] at hv
      exact hv.le.trans ha.2.1
    exact ⟨h00, h01, h10, h11⟩

/-- Principal congruence subgroup `B₁(𝓞_𝔭) ∩ K(𝔭^m)_𝔭` inside `localB1 𝔭`. -/
def localB1Cong (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) : Subgroup (localB1 𝔭) :=
  (localPrincipalCong 𝔭 m).comap (localB1 𝔭).subtype

lemma localB1Cong_antitone (𝔭 : HeightOneSpectrum (𝓞 F)) {a b : ℕ} (hab : a ≤ b) :
    localB1Cong 𝔭 b ≤ localB1Cong 𝔭 a :=
  Subgroup.comap_mono (localPrincipalCong_antitone 𝔭 hab)

private lemma mem_LocInt_of_mem_localB1 {𝔭 : HeightOneSpectrum (𝓞 F)}
    {g : GL (Fin 2) (New.LocField 𝔭)} (hg : g ∈ localB1 𝔭) (i j : Fin 2) :
    g.1 i j ∈ New.LocInt 𝔭 := by
  fin_cases i <;> fin_cases j
  · exact New.mem_LocInt.mpr hg.1.le
  · exact New.mem_LocInt.mpr hg.2.1
  · simp [hg.2.2.1, zero_mem]
  · simp [hg.2.2.2, one_mem]

private lemma mat_mul_mem_LocInt {𝔭 : HeightOneSpectrum (𝓞 F)}
    {X Y : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)}
    (hX : ∀ i j, X i j ∈ New.LocInt 𝔭) (hY : ∀ i j, Y i j ∈ New.LocInt 𝔭) (i j : Fin 2) :
    (X * Y) i j ∈ New.LocInt 𝔭 := by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ ↦ mul_mem (hX i k) (hY k j)

private lemma inv_localB1_entries {𝔭 : HeightOneSpectrum (𝓞 F)}
    {g : GL (Fin 2) (New.LocField 𝔭)} (hg : g ∈ localB1 𝔭) :
    g⁻¹.1 0 0 = (g.1 0 0)⁻¹ ∧ g⁻¹.1 0 1 = -(g.1 0 0)⁻¹ * g.1 0 1 := by
  have hmul : g⁻¹.1 * g.1 = 1 := by simp
  have h00 : g⁻¹.1 0 0 = (g.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_left <| by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hg.2.2.1] using congrFun (congrFun hmul 0) 0
  have h01 : g⁻¹.1 0 1 = -(g.1 0 0)⁻¹ * g.1 0 1 := by
    have h := congrFun (congrFun hmul 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hg.2.2.2, mul_one, h00,
      show (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) 0 1 = 0 by rfl] at h
    rw [eq_neg_of_add_eq_zero_right h, neg_mul]
  exact ⟨h00, h01⟩

private lemma eq_one_of_mul_eq_one_of_le_one {x y : WithZero (Multiplicative ℤ)}
    (hx : x ≤ 1) (hy : y ≤ 1) (hxy : x * y = 1) : x = 1 :=
  le_antisymm hx (by simpa [hxy] using mul_le_mul' (le_refl x) hy)

private lemma diag_mul_upperRight_entries {𝔭 : HeightOneSpectrum (𝓞 F)}
    (a : (New.LocInt 𝔭)ˣ) (b : New.LocField 𝔭) :
    let M := (TauCeti.diagGL ![Units.map (New.LocInt 𝔭).subtype.toMonoidHom a, 1] *
      Matrix.GeneralLinearGroup.upperRightHom b).1
    M 0 0 = (a.1 : New.LocField 𝔭) ∧ M 0 1 = (a.1 : New.LocField 𝔭) * b ∧
      M 1 0 = 0 ∧ M 1 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma diag_mul_upperRight_mem_localB1 (𝔭 : HeightOneSpectrum (𝓞 F))
    (a : (New.LocInt 𝔭)ˣ) (b : New.LocInt 𝔭) :
    TauCeti.diagGL ![Units.map (New.LocInt 𝔭).subtype.toMonoidHom a, 1] *
      Matrix.GeneralLinearGroup.upperRightHom (b : New.LocField 𝔭) ∈ localB1 𝔭 := by
  have ha1 : Valued.v ((a : New.LocInt 𝔭) : New.LocField 𝔭) = 1 :=
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp a.isUnit
  obtain ⟨h00, h01, h10, h11⟩ := diag_mul_upperRight_entries a (b : New.LocField 𝔭)
  refine ⟨by rw [h00, ha1], ?_, h10, h11⟩
  rw [h01, map_mul, ha1, one_mul]; exact New.mem_LocInt.mp b.property

theorem localB1_le_localK1 (𝔫 : (Ideal (𝓞 F))⁰) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    localB1 𝔭 ≤ localK1 𝔫 𝔭 := by
  intro g hg
  rw [localK1, Subgroup.mem_comap, K1, mem_level1_iff]
  have hmem : ∀ {x : GL (Fin 2) (New.LocField 𝔭)}, x ∈ localB1 𝔭 → ∀ i j,
      ((singlePlaceGL 𝔭 x : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈
        integralAdeles (𝓞 F) F := fun {x} hx i j ↦ by
    rw [mem_integralAdeles]; intro v; by_cases hv : v = 𝔭
    · rw [hv, singlePlaceGL_apply_self]; exact mem_LocInt_of_mem_localB1 hx i j
    · rw [singlePlaceGL_apply_ne 𝔭 x i j hv]; split_ifs <;> simp [one_mem, zero_mem]
  refine ⟨hmem hg, fun i j ↦ (map_inv (singlePlaceGL 𝔭) g ▸ hmem ((localB1 𝔭).inv_mem hg) i j), ?_, ?_⟩
  · convert Submodule.zero_mem (completedIdeal F 𝔫.1); ext v; by_cases hv : v = 𝔭
    · subst hv; simp [singlePlaceGL_apply_self, hg.2.2.1]
    · simp [singlePlaceGL_apply_ne 𝔭 g 1 0 hv]
  · convert Submodule.zero_mem (completedIdeal F 𝔫.1); ext v; by_cases hv : v = 𝔭
    · subst hv; simp [singlePlaceGL_apply_self, hg.2.2.2]
    · simp [singlePlaceGL_apply_ne 𝔭 g 1 1 hv]

theorem localPrincipalCong_conj_mem_of_mem_localB1 {𝔭 : HeightOneSpectrum (𝓞 F)} {m : ℕ}
    {b : GL (Fin 2) (New.LocField 𝔭)} (hb : b ∈ localB1 𝔭)
    {u : GL (Fin 2) (New.LocField 𝔭)} (hu : u ∈ localPrincipalCong 𝔭 m) :
    b * u * b⁻¹ ∈ localPrincipalCong 𝔭 m := by
  rw [mem_localPrincipalCong_iff] at hu ⊢
  rcases hu with ⟨hu_int, huinv_int, hu_cong⟩
  have hb_int := mem_LocInt_of_mem_localB1 hb
  have hbinv_int := mem_LocInt_of_mem_localB1 ((localB1 𝔭).inv_mem hb)
  refine ⟨mat_mul_mem_LocInt (mat_mul_mem_LocInt hb_int hu_int) hbinv_int, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [show (b * u * b⁻¹)⁻¹ = b * u⁻¹ * b⁻¹ by group]
    exact mat_mul_mem_LocInt (mat_mul_mem_LocInt hb_int huinv_int) hbinv_int i j
  · have hdiff : (b * u * b⁻¹).1 - (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) = b.1 * (u.1 - 1) * b⁻¹.1 := by
      simp [Matrix.mul_sub, Matrix.sub_mul]
    rw [show (b * u * b⁻¹).1 i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) i j =
        (b.1 * (u.1 - 1) * b⁻¹.1) i j from congrFun (congrFun hdiff i) j, Matrix.mul_apply, Fin.sum_univ_two]
    have term_le : ∀ r k, Valued.v (b.1 i r * (u.1 - 1) r k * b⁻¹.1 k j) ≤ WithZero.exp (-(m : ℤ)) := fun r k ↦ by
      rw [map_mul, map_mul]
      exact (mul_le_mul' (mul_le_mul' (New.mem_LocInt.mp (hb_int i r)) (hu_cong r k))
        (New.mem_LocInt.mp (hbinv_int k j))).trans (by simp)
    refine (Valued.v.map_add _ _).trans (max_le ?_ ?_) <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_two, add_mul]
        exact (Valued.v.map_add _ _).trans (max_le (term_le _ _) (term_le _ _))

theorem localK1_factor {𝔫 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)}
    (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1) (m : ℕ) {g : GL (Fin 2) (New.LocField 𝔭)}
    (hg : g ∈ localK1 (𝔫 * primeIdeal0 𝔭 ^ m) 𝔭) :
    ∃ b ∈ localB1 𝔭, ∃ u ∈ localPrincipalCong 𝔭 m, g = b * u := by
  rw [localK1, Subgroup.mem_comap, K1, mem_level1_iff] at hg
  rcases hg with ⟨hg_int, hginv_int, hc_mem, hd_mem⟩
  have hg_loc : ∀ i j, g.1 i j ∈ New.LocInt 𝔭 := fun i j ↦ by
    simpa [singlePlaceGL_apply_self] using mem_integralAdeles.mp (hg_int i j) 𝔭
  have hginv_loc : ∀ i j, g⁻¹.1 i j ∈ New.LocInt 𝔭 := fun i j ↦ by
    have h := mem_integralAdeles.mp (hginv_int i j) 𝔭
    rwa [← map_inv (singlePlaceGL 𝔭) g, singlePlaceGL_apply_self] at h
  have hle : (𝔫 * primeIdeal0 𝔭 ^ m).1 ≤ 𝔭.asIdeal ^ (m + 1) := by
    rw [Submonoid.coe_mul, SubmonoidClass.coe_pow, primeIdeal0_val, pow_succ']
    exact Ideal.mul_mono_left (Ideal.le_of_dvd h𝔭)
  have hc_val : Valued.v (g.1 1 0) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
    simpa [singlePlaceGL_apply_self] using valued_le_of_mem_completedIdeal hle hc_mem
  have hd_val : Valued.v (g.1 1 1 - 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
    have h1 : ((1 : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) 𝔭 = (1 : New.LocField 𝔭) := rfl
    simpa [singlePlaceGL_apply_self, h1] using valued_le_of_mem_completedIdeal hle hd_mem
  have hexp_le : WithZero.exp (-((m + 1 : ℕ) : ℤ)) ≤ WithZero.exp (-(m : ℤ)) := WithZero.exp_le_exp.mpr (by omega)
  have hexp_lt : WithZero.exp (-((m + 1 : ℕ) : ℤ)) < 1 := by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hdet_le : ∀ {X : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)}, (∀ i j, X i j ∈ New.LocInt 𝔭) → Valued.v X.det ≤ 1 := by
    intro X hX; rw [Matrix.det_fin_two]
    exact (Valued.v.map_sub _ _).trans (max_le
      (by rw [map_mul]; exact mul_le_one' (New.mem_LocInt.mp (hX 0 0)) (New.mem_LocInt.mp (hX 1 1)))
      (by rw [map_mul]; exact mul_le_one' (New.mem_LocInt.mp (hX 0 1)) (New.mem_LocInt.mp (hX 1 0))))
  have hdet_val : Valued.v g.1.det = 1 :=
    eq_one_of_mul_eq_one_of_le_one (hdet_le hg_loc) (hdet_le hginv_loc)
      (by rw [← map_mul, ← Matrix.det_mul, show g.1 * g⁻¹.1 = 1 by simp, Matrix.det_one, map_one])
  have had_val : Valued.v (g.1 0 0 * g.1 1 1) = 1 := by
    have hbc_lt : Valued.v (g.1 0 1 * g.1 1 0) < Valued.v g.1.det := by
      rw [hdet_val, map_mul]
      exact (mul_le_of_le_one_left' (New.mem_LocInt.mp (hg_loc 0 1))).trans_lt (hc_val.trans_lt hexp_lt)
    rw [show g.1 0 0 * g.1 1 1 = g.1.det + g.1 0 1 * g.1 1 0 by rw [Matrix.det_fin_two]; ring,
      Valuation.map_add_eq_of_lt_left Valued.v hbc_lt, hdet_val]
  have ha_val : Valued.v (g.1 0 0) = 1 := eq_one_of_mul_eq_one_of_le_one (New.mem_LocInt.mp (hg_loc 0 0))
    (New.mem_LocInt.mp (hg_loc 1 1)) (by simpa [map_mul] using had_val)
  have hau_unit : IsUnit (⟨g.1 0 0, hg_loc 0 0⟩ : New.LocInt 𝔭) :=
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr ha_val
  let au : (New.LocInt 𝔭)ˣ := hau_unit.unit
  let b₀ : GL (Fin 2) (New.LocField 𝔭) := TauCeti.diagGL ![Units.map (New.LocInt 𝔭).subtype.toMonoidHom au, 1] *
    Matrix.GeneralLinearGroup.upperRightHom ((au⁻¹ * ⟨g.1 0 1, hg_loc 0 1⟩ : New.LocInt 𝔭) : New.LocField 𝔭)
  have hb₀_mem : b₀ ∈ localB1 𝔭 := diag_mul_upperRight_mem_localB1 𝔭 au _
  have hb₀inv_mem : b₀⁻¹ ∈ localB1 𝔭 := (localB1 𝔭).inv_mem hb₀_mem
  have ha_ne : g.1 0 0 ≠ 0 := fun h ↦ by simp [h] at ha_val
  obtain ⟨hb₀_00, hb₀_01, -, -⟩ := diag_mul_upperRight_entries au _
  have hb₀_00' : b₀.1 0 0 = g.1 0 0 := hb₀_00
  have hb₀_01' : b₀.1 0 1 = g.1 0 1 := by
    rw [hb₀_01]; exact congrArg Subtype.val (show (au : New.LocInt 𝔭) *
      (↑au⁻¹ * ⟨g.1 0 1, hg_loc 0 1⟩) = ⟨g.1 0 1, hg_loc 0 1⟩ by rw [← mul_assoc]; simp)
  obtain ⟨hb₀inv_00, hb₀inv_01⟩ := inv_localB1_entries hb₀_mem
  rw [hb₀_00'] at hb₀inv_00; rw [hb₀_00', hb₀_01'] at hb₀inv_01
  refine ⟨b₀, hb₀_mem, b₀⁻¹ * g, ?_, by group⟩
  rw [mem_localPrincipalCong_iff]
  refine ⟨mat_mul_mem_LocInt (mem_LocInt_of_mem_localB1 hb₀inv_mem) hg_loc, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [mul_inv_rev, inv_inv]; exact mat_mul_mem_LocInt hginv_loc (mem_LocInt_of_mem_localB1 hb₀_mem) i j
  · have hainv_val : Valued.v (g.1 0 0)⁻¹ = 1 := by rw [map_inv₀, ha_val, inv_one]
    have hmul_eq : ∀ {r s : Fin 2}, (b₀⁻¹ * g).1 r s = b₀⁻¹.1 r 0 * g.1 0 s + b₀⁻¹.1 r 1 * g.1 1 s :=
      fun {r s} ↦ by rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    match i, j with
    | 0, 0 =>
      rw [Matrix.one_apply_eq, show (b₀⁻¹ * g).1 0 0 - 1 = -(g.1 0 0)⁻¹ * g.1 0 1 * g.1 1 0 by
          rw [hmul_eq, hb₀inv_00, hb₀inv_01, inv_mul_cancel₀ ha_ne]; ring,
        map_mul, map_mul, Valuation.map_neg, hainv_val, one_mul]
      exact (mul_le_of_le_one_left' (New.mem_LocInt.mp (hg_loc 0 1))).trans (hc_val.trans hexp_le)
    | 0, 1 =>
      rw [show (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) 0 1 = 0 by rfl, sub_zero,
        show (b₀⁻¹ * g).1 0 1 = -(g.1 0 0)⁻¹ * g.1 0 1 * (g.1 1 1 - 1) by
          rw [hmul_eq, hb₀inv_00, hb₀inv_01]; ring,
        map_mul, map_mul, Valuation.map_neg, hainv_val, one_mul]
      exact (mul_le_of_le_one_left' (New.mem_LocInt.mp (hg_loc 0 1))).trans (hd_val.trans hexp_le)
    | 1, 0 =>
      rw [show (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) 1 0 = 0 by rfl, sub_zero,
        show (b₀⁻¹ * g).1 1 0 = g.1 1 0 by rw [hmul_eq, hb₀inv_mem.2.2.1, hb₀inv_mem.2.2.2]; ring]
      exact hc_val.trans hexp_le
    | 1, 1 =>
      rw [Matrix.one_apply_eq, show (b₀⁻¹ * g).1 1 1 - 1 = g.1 1 1 - 1 by
        rw [hmul_eq, hb₀inv_mem.2.2.1, hb₀inv_mem.2.2.2]; ring]
      exact hd_val.trans hexp_le

private abbrev locMaxIdealPow (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) : Ideal (New.LocInt 𝔭) :=
  IsLocalRing.maximalIdeal (New.LocInt 𝔭) ^ m

private abbrev locQuot (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) : Type _ :=
  New.LocInt 𝔭 ⧸ locMaxIdealPow 𝔭 m

private lemma finite_and_card_locQuot (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) :
    Finite (locQuot 𝔭 m) ∧ Nat.card (locQuot 𝔭 m) = (Ideal.absNorm 𝔭.asIdeal) ^ m := by
  have heq : (𝓞 F ⧸ 𝔭.asIdeal ^ m) ≃ locQuot 𝔭 m :=
    Equiv.ofBijective _ (𝔭.quotientMap_maximalIdeal_pow_bijective (K := F) m)
  have : Finite (𝓞 F ⧸ 𝔭.asIdeal ^ m) := Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero m 𝔭.ne_bot)
  exact ⟨Finite.of_equiv _ heq, by rw [← Nat.card_congr heq, ← Ideal.absNorm_eq_natCard, map_pow]⟩

private noncomputable def localB1QuotEquiv (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) :
    (localB1 𝔭 ⧸ localB1Cong 𝔭 m) ≃ (locQuot 𝔭 m)ˣ × locQuot 𝔭 m := by
  let φ : localB1 𝔭 → (locQuot 𝔭 m)ˣ × locQuot 𝔭 m := fun g ↦
    let ha : IsUnit (⟨g.1.1 0 0, New.mem_LocInt.mpr g.2.1.le⟩ : New.LocInt 𝔭) :=
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr g.2.1
    (Units.map (Ideal.Quotient.mk (locMaxIdealPow 𝔭 m)).toMonoidHom ha.unit,
      Ideal.Quotient.mk (locMaxIdealPow 𝔭 m) ⟨g.1.1 0 1, g.2.2.1⟩)
  have hrel : ∀ g₁ g₂ : localB1 𝔭,
      QuotientGroup.leftRel (localB1Cong 𝔭 m) g₁ g₂ ↔ φ g₁ = φ g₂ := fun g₁ g₂ ↦ by
    rw [QuotientGroup.leftRel_apply, localB1Cong, Subgroup.mem_comap, Subgroup.coe_subtype,
      Subgroup.coe_mul, Subgroup.coe_inv, mem_localPrincipalCong_iff]
    have hg₁inv : g₁.1⁻¹ ∈ localB1 𝔭 := (localB1 𝔭).inv_mem g₁.2
    have ha₁_ne : g₁.1.1 0 0 ≠ 0 := fun h ↦ by have hv := g₁.2.1; simp [h] at hv
    have ha₁_val : Valued.v (g₁.1.1 0 0)⁻¹ = 1 := by rw [map_inv₀, g₁.2.1, inv_one]
    obtain ⟨h00, h01⟩ := inv_localB1_entries g₁.2
    have hg₁inv10 := hg₁inv.2.2.1; have hg₁inv11 := hg₁inv.2.2.2
    have hg₂10 := g₂.2.2.2.1; have hg₂11 := g₂.2.2.2.2
    have hent_00 : Valued.v ((g₁.1⁻¹ * g₂.1).1 0 0 - (1 : Matrix (Fin 2) (Fin 2) _) 0 0) =
        Valued.v (g₁.1.1 0 0 - g₂.1.1 0 0) := by
      rw [show (g₁.1⁻¹ * g₂.1).1 0 0 - (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) 0 0 =
          -(g₁.1.1 0 0)⁻¹ * (g₁.1.1 0 0 - g₂.1.1 0 0) by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h00, hg₂10, mul_zero, add_zero,
          Matrix.one_apply_eq]; field_simp [ha₁_ne]; ring,
        map_mul, Valuation.map_neg, ha₁_val, one_mul]
    have hent_01 : Valued.v ((g₁.1⁻¹ * g₂.1).1 0 1 - (1 : Matrix (Fin 2) (Fin 2) _) 0 1) =
        Valued.v (g₁.1.1 0 1 - g₂.1.1 0 1) := by
      rw [show (g₁.1⁻¹ * g₂.1).1 0 1 - (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) 0 1 =
          -(g₁.1.1 0 0)⁻¹ * (g₁.1.1 0 1 - g₂.1.1 0 1) by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h00, h01, hg₂11,
          show (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) 0 1 = 0 by rfl]; ring,
        map_mul, Valuation.map_neg, ha₁_val, one_mul]
    have h10 : (g₁.1⁻¹ * g₂.1).1 1 0 = 0 := by
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hg₁inv10, hg₁inv11, hg₂10]; ring
    have h11 : (g₁.1⁻¹ * g₂.1).1 1 1 = 1 := by
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hg₁inv10, hg₁inv11, hg₂11]; ring
    refine ⟨fun ⟨_, _, hcong⟩ ↦ Prod.ext (Units.ext (Ideal.Quotient.eq.mpr
        (Iff.mpr (𝔭.mem_maximalIdeal_pow_iff (K := F)) (hent_00 ▸ hcong 0 0))))
        (Ideal.Quotient.eq.mpr (Iff.mpr (𝔭.mem_maximalIdeal_pow_iff (K := F)) (hent_01 ▸ hcong 0 1))),
      fun hφ ↦ ⟨mem_LocInt_of_mem_localB1 ((localB1 𝔭).mul_mem hg₁inv g₂.2),
        mem_LocInt_of_mem_localB1 ((localB1 𝔭).inv_mem ((localB1 𝔭).mul_mem hg₁inv g₂.2)), fun i j ↦ ?_⟩⟩
    match i, j with
    | 0, 0 => exact hent_00.symm ▸ Iff.mp (𝔭.mem_maximalIdeal_pow_iff (K := F))
                (Ideal.Quotient.eq.mp (congrArg (fun p ↦ p.1.1) hφ))
    | 0, 1 => exact hent_01.symm ▸ Iff.mp (𝔭.mem_maximalIdeal_pow_iff (K := F))
                (Ideal.Quotient.eq.mp (congrArg Prod.snd hφ))
    | 1, 0 => rw [h10, show (1 : Matrix (Fin 2) (Fin 2) (New.LocField 𝔭)) 1 0 = 0 by rfl, sub_zero,
                map_zero]; exact zero_le
    | 1, 1 => rw [h11, Matrix.one_apply_eq, sub_self, map_zero]; exact zero_le
  have hsurj : Function.Surjective φ := by
    rintro ⟨u, y⟩; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ : ∃ a : (New.LocInt 𝔭)ˣ,
        Units.map (Ideal.Quotient.mk (locMaxIdealPow 𝔭 m)).toMonoidHom a = u := by
      rcases m with _ | k
      · have : Subsingleton (locQuot 𝔭 0) :=
          Ideal.Quotient.subsingleton_iff.mpr ((pow_zero _).trans Ideal.one_eq_top)
        exact ⟨1, Subsingleton.elim _ _⟩
      · obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective u.1
        obtain ⟨a₁, ha₁⟩ := Ideal.Quotient.mk_surjective (u⁻¹).1
        have hmul : a₀ * a₁ - 1 ∈ IsLocalRing.maximalIdeal (New.LocInt 𝔭) := Ideal.pow_le_self
          (Nat.succ_ne_zero k) (by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one,
            ha₀, ha₁, Units.mul_inv, sub_self])
        have ha₀_nmem : a₀ ∉ IsLocalRing.maximalIdeal (New.LocInt 𝔭) := fun hmem ↦
          (IsLocalRing.maximalIdeal.isMaximal (New.LocInt 𝔭)).ne_top ((Ideal.eq_top_iff_one _).mpr
            (by simpa using sub_mem (Ideal.mul_mem_right a₁ _ hmem) hmul))
        exact ⟨(IsLocalRing.notMem_maximalIdeal.mp ha₀_nmem).unit, Units.ext ha₀⟩
    let g : localB1 𝔭 := ⟨TauCeti.diagGL ![Units.map (New.LocInt 𝔭).subtype.toMonoidHom a, 1] *
      Matrix.GeneralLinearGroup.upperRightHom ((a⁻¹ * b : New.LocInt 𝔭) : New.LocField 𝔭),
      diag_mul_upperRight_mem_localB1 𝔭 a (a⁻¹ * b)⟩
    obtain ⟨hg00, hg01, -, -⟩ := diag_mul_upperRight_entries a ((a⁻¹ * b : New.LocInt 𝔭) : New.LocField 𝔭)
    have h0 : (⟨g.1.1 0 0, New.mem_LocInt.mpr g.2.1.le⟩ : New.LocInt 𝔭) = a.1 := Subtype.ext hg00
    have h1 : (⟨g.1.1 0 1, g.2.2.1⟩ : New.LocInt 𝔭) = b := Subtype.ext <|
      hg01.trans (congrArg Subtype.val (show (a : New.LocInt 𝔭) * (↑a⁻¹ * b) = b by rw [← mul_assoc]; simp))
    exact ⟨g, Prod.ext (Units.ext (by simpa [φ, h0] using congrArg Units.val ha)) (by simp [φ, h1])⟩
  exact Equiv.ofBijective (Quotient.lift φ (fun g₁ g₂ h ↦ (hrel g₁ g₂).mp h))
    ⟨Quotient.ind₂ fun g₁ g₂ h ↦ Quotient.sound ((hrel g₁ g₂).mpr h),
      fun y ↦ let ⟨g, hg⟩ := hsurj y; ⟨Quotient.mk _ g, hg⟩⟩

theorem finite_localB1_quot (𝔭 : HeightOneSpectrum (𝓞 F)) (m : ℕ) :
    Finite (localB1 𝔭 ⧸ localB1Cong 𝔭 m) := by
  have : Finite (locQuot 𝔭 m) := (finite_and_card_locQuot 𝔭 m).1
  have : Finite (locQuot 𝔭 m)ˣ := Finite.of_injective _ Units.val_injective
  exact Finite.of_equiv _ (localB1QuotEquiv 𝔭 m).symm

private lemma card_localB1_quot_of_pos (𝔭 : HeightOneSpectrum (𝓞 F)) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (localB1 𝔭 ⧸ localB1Cong 𝔭 n) =
      ((Ideal.absNorm 𝔭.asIdeal) ^ n - (Ideal.absNorm 𝔭.asIdeal) ^ (n - 1)) *
        (Ideal.absNorm 𝔭.asIdeal) ^ n := by
  classical
  have : Finite (locQuot 𝔭 n) := (finite_and_card_locQuot 𝔭 n).1
  have hcard_q : Nat.card (locQuot 𝔭 n) = (Ideal.absNorm 𝔭.asIdeal) ^ n := (finite_and_card_locQuot 𝔭 n).2
  let π : locQuot 𝔭 n →+* New.ResField 𝔭 :=
    Ideal.quotientMap (IsLocalRing.maximalIdeal (New.LocInt 𝔭)) (RingHom.id _) (Ideal.pow_le_self (by omega))
  have hunit : ∀ x : locQuot 𝔭 n, IsUnit x ↔ π x ≠ 0 := fun x ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change IsUnit (Ideal.Quotient.mk _ a) ↔ IsLocalRing.residue (New.LocInt 𝔭) a ≠ 0
    exact ⟨fun h h0 ↦ not_isUnit_zero (h0 ▸ h.map π), fun h ↦ (IsLocalRing.notMem_maximalIdeal.mp
      fun ha ↦ h ((IsLocalRing.residue_eq_zero_iff a).mpr ha)).map (Ideal.Quotient.mk _)⟩
  have hker_mul : Nat.card π.toAddMonoidHom.ker * New.FinPlace.q 𝔭 = Nat.card (locQuot 𝔭 n) := by
    rw [← New.card_ResField 𝔭, mul_comm, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective
      π.toAddMonoidHom fun y ↦ let ⟨a, ha⟩ := Ideal.Quotient.mk_surjective y
      ⟨Ideal.Quotient.mk _ a, ha⟩).toEquiv, ← AddSubgroup.index_eq_card, AddSubgroup.index_mul_card]
  have hker_card : Nat.card π.toAddMonoidHom.ker = (Ideal.absNorm 𝔭.asIdeal) ^ (n - 1) :=
    Nat.eq_of_mul_eq_mul_right (New.FinPlace.q_pos 𝔭) <| by
      rw [hker_mul, hcard_q, show Ideal.absNorm 𝔭.asIdeal ^ n = Ideal.absNorm 𝔭.asIdeal ^ (n - 1) *
        New.FinPlace.q 𝔭 by rw [← pow_succ, Nat.sub_add_cancel hn]]
  have hsum : Nat.card π.toAddMonoidHom.ker + Nat.card {x : locQuot 𝔭 n // π x ≠ 0} = Nat.card (locQuot 𝔭 n) := by
    rw [show Nat.card π.toAddMonoidHom.ker = Nat.card {x : locQuot 𝔭 n // π x = 0} from
        Nat.card_congr ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      ← Nat.card_sum, Nat.card_congr (Equiv.sumCompl fun x : locQuot 𝔭 n ↦ π x = 0)]
  have hunits_eq : Nat.card (locQuot 𝔭 n)ˣ = Nat.card {x : locQuot 𝔭 n // π x ≠ 0} :=
    Nat.card_congr ⟨fun u ↦ ⟨u.1, (hunit u.1).mp u.isUnit⟩,
      fun x ↦ ((hunit x.1).mpr x.2).unit, fun _ ↦ Units.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  rw [Nat.card_congr (localB1QuotEquiv 𝔭 n), Nat.card_prod,
    show Nat.card (locQuot 𝔭 n)ˣ = (Ideal.absNorm 𝔭.asIdeal) ^ n - (Ideal.absNorm 𝔭.asIdeal) ^ (n - 1)
      by rw [hunits_eq, ← hker_card]; omega, hcard_q]

theorem card_localB1_quot_succ (𝔭 : HeightOneSpectrum (𝓞 F)) {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (localB1 𝔭 ⧸ localB1Cong 𝔭 (m + 1)) =
      (Ideal.absNorm 𝔭.asIdeal) ^ 2 * Nat.card (localB1 𝔭 ⧸ localB1Cong 𝔭 m) := by
  rw [card_localB1_quot_of_pos 𝔭 (by omega), card_localB1_quot_of_pos 𝔭 hm, Nat.add_sub_cancel]
  set q := Ideal.absNorm 𝔭.asIdeal
  have hsub : q ^ (m + 1) - q ^ m = q * (q ^ m - q ^ (m - 1)) := by
    nth_rw 1 [pow_succ']; conv_lhs => rhs; rw [show m = (m - 1) + 1 from (Nat.sub_add_cancel hm).symm, pow_succ']
    rw [← Nat.mul_sub_left_distrib]
  rw [hsub, pow_succ' q m]; ring

end Lib.HilbertModularForms
