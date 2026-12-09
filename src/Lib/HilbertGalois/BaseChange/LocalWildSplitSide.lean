module

public import Lib.HilbertGalois.BaseChange.LocalWildOrbitalHelpers
import Lib.HilbertGalois.BaseChange.LocalWildDiagTorus
import Lib.HilbertGalois.BaseChange.LocalWildDoubleCosetDiag
import Lib.HilbertGalois.BaseChange.LocalWildOrbitalConj
import Lib.HilbertGalois.BaseChange.LocalWildTestFn
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# The split (untwisted) side of the wild local orbital matching

For `φ = localDoubleCosetTestFn ω K'_v diag(x^M, 1)`, `M ≥ r' > 0`:
* `wild_split_of_testFn_ne_zero`: if some conjugate of `γ` lies in the support of `φ`, then `γ` is
  conjugate to `diag(a, b)` with `a b⁻¹ x^{-M} ∈ 𝓞_vˣ ∩ H`;
* `wild_split_orbital_sum_diag`, `wild_split_orbital_sum`: for such `γ`,
  `O_γ(φ) = locWildSplitWeight v x K'_v * ω(b)⁻¹` (only the double coset of the diagonalizing
  element contributes).
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section WildSplitSide

variable {F : Type} [Field F] [NumberField F]

private lemma scalar_comm {R : Type*} [CommRing R] (z : Rˣ) (g : GL (Fin 2) R) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) z * g =
      g * Matrix.GeneralLinearGroup.scalar (Fin 2) z := Units.ext <| by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private lemma scalar_inv_comm {R : Type*} [CommRing R] (z : Rˣ) (g : GL (Fin 2) R) :
    (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g =
      g * (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ := by
  rw [← map_inv, scalar_comm]

private lemma scalar_mul_diagGL {R : Type*} [CommRing R] (z d₁ d₂ : Rˣ) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) z * TauCeti.diagGL ![d₁, d₂] =
      TauCeti.diagGL ![z * d₁, z * d₂] := by
  rw [← TauCeti.diagGL_const, ← map_mul]; congr 1; funext i; fin_cases i <;> simp

private lemma scalar_inv_mul_diagGL {R : Type*} [CommRing R] (z d₁ d₂ : Rˣ) :
    (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * TauCeti.diagGL ![d₁, d₂] =
      TauCeti.diagGL ![z⁻¹ * d₁, z⁻¹ * d₂] := by
  rw [← map_inv, scalar_mul_diagGL]

/-- **Support of the split side**: `φ (g⁻¹ γ g) ≠ 0` forces the split normal form of `γ`. -/
theorem wild_split_of_testFn_ne_zero {v : New.FinPlace F} {r' M : ℕ} (hr' : 0 < r')
    (hM : r' ≤ M) {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    {H U₂ : Subgroup (New.LocField v)ˣ}
    (hU₂_unit : ∀ u ∈ U₂, Valued.v (u : New.LocField v) = 1)
    (hU₂_cong : ∀ z : New.LocField v, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ u : (New.LocField v)ˣ, u ∈ U₂ ∧ (u : New.LocField v) = z)
    (hU₂_H : U₂ ≤ H)
    {ω : (New.LocField v)ˣ →* ℂˣ} {γ g : GL (Fin 2) (New.LocField v)}
    (hne : localDoubleCosetTestFn ω (locWildLevel v r' H U₂ hU₂_unit hU₂_cong)
      (TauCeti.diagGL ![x ^ M, 1]) (g⁻¹ * γ * g) ≠ 0) :
    ∃ (y : GL (Fin 2) (New.LocField v)) (a b : (New.LocField v)ˣ),
      y⁻¹ * γ * y = TauCeti.diagGL ![a, b] ∧ Valued.v (a * b⁻¹ * x⁻¹ ^ M).val = 1 ∧
      a * b⁻¹ * x⁻¹ ^ M ∈ H := by
  obtain ⟨z, hz⟩ := exists_of_localDoubleCosetTestFn_ne_zero hne
  obtain ⟨h, μ₁, μ₂, _, hμ₂, hμ₁H, hμ₁_val, hh_eq⟩ :=
    exists_locWildLevel_conj_diag hr' hM hx hU₂_unit hU₂_cong hU₂_H hz
  have hconj : (g * h)⁻¹ * γ * (g * h) = TauCeti.diagGL ![z * μ₁, z * μ₂] := by
    rw [← scalar_mul_diagGL, ← hh_eq, mul_inv_rev, ← mul_assoc h⁻¹, ← scalar_inv_comm z h⁻¹]
    group
  refine ⟨g * h, z * μ₁, z * μ₂, hconj, ?_, ?_⟩
  · have hmul : (z * μ₁) * (z * μ₂)⁻¹ * x⁻¹ ^ M = (μ₁ * x⁻¹ ^ M) * μ₂⁻¹ := by
      apply Units.ext; simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      field_simp
    rw [hmul, Units.val_mul, Units.val_inv_eq_inv_val, Valuation.map_mul, map_inv₀,
      hμ₁_val, hU₂_unit μ₂ hμ₂, inv_one, mul_one]
  · have hmul : (z * μ₁) * (z * μ₂)⁻¹ * x⁻¹ ^ M = (μ₁ * x⁻¹ ^ M) * μ₂⁻¹ := by
      apply Units.ext; simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      field_simp
    rw [hmul]
    exact mul_mem hμ₁H (inv_mem (hU₂_H hμ₂))

/-- **Split orbital sum of a diagonal element**: `O_{diag(a, b)}(φ) = c_F * ω(b)⁻¹` when
`a b⁻¹ x^{-M} ∈ 𝓞_vˣ ∩ H`. -/
theorem wild_split_orbital_sum_diag {v : New.FinPlace F} {r' M : ℕ} (hr' : 0 < r')
    (hM : r' ≤ M) {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    {H U₂ : Subgroup (New.LocField v)ˣ}
    (hU₂_unit : ∀ u ∈ U₂, Valued.v (u : New.LocField v) = 1)
    (hU₂_cong : ∀ z : New.LocField v, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ u : (New.LocField v)ˣ, u ∈ U₂ ∧ (u : New.LocField v) = z)
    (hU₂_H : U₂ ≤ H)
    {ω : (New.LocField v)ˣ →* ℂˣ} (hω : ∀ u ∈ U₂, ω u = 1)
    {K' : Subgroup (GL (Fin 2) (New.LocField v))}
    (hK' : K' = locWildLevel v r' H U₂ hU₂_unit hU₂_cong) {a b : (New.LocField v)ˣ}
    (hab : Valued.v (a * b⁻¹ * x⁻¹ ^ M).val = 1) (habH : a * b⁻¹ * x⁻¹ ^ M ∈ H) :
    localOrbitalSum (locCentralizer (TauCeti.diagGL ![a, b]))
        (locCompactModCenter (TauCeti.diagGL ![a, b])) K'
        (localDoubleCosetTestFn ω K' (TauCeti.diagGL ![x ^ M, 1])) (TauCeti.diagGL ![a, b]) =
      locWildSplitWeight v x K' * ((ω b : ℂˣ) : ℂ)⁻¹ := by
  subst hK'
  set K'_v := locWildLevel v r' H U₂ hU₂_unit hU₂_cong
  set T := locCentralizer (TauCeti.diagGL ![a, b])
  set T₀ := locCompactModCenter (TauCeti.diagGL ![a, b])
  set φ := localDoubleCosetTestFn ω K'_v (TauCeti.diagGL ![x ^ M, 1])
  have hx_lt : Valued.v x.val < 1 := by
    rw [hx, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
  have hx_ne : x ≠ 1 := fun h ↦ by simp [h] at hx_lt
  have hxM_lt : Valued.v (x ^ M).val < 1 := by
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact pow_lt_one₀ (OrderBot.bot_le _) hx_lt (by omega)
  have hab_lt : Valued.v a.val < Valued.v b.val := by
    have h1 : Valued.v (a * b⁻¹).val < 1 := by
      have heq : a * b⁻¹ = (a * b⁻¹ * x⁻¹ ^ M) * x ^ M := by group
      rw [heq, Units.val_mul, Valuation.map_mul, hab, one_mul]
      exact hxM_lt
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Valuation.map_mul, map_inv₀] at h1
    have hb_pos : 0 < Valued.v b.val := pos_iff_ne_zero.mpr (Valued.v.ne_zero_iff.mpr b.ne_zero)
    simpa [mul_assoc, inv_mul_cancel₀ hb_pos.ne'] using mul_lt_mul_of_pos_right h1 hb_pos
  have hab_ne : a ≠ b := fun h ↦ by simp [h] at hab_lt
  have hT_eq : T = locCentralizer (TauCeti.diagGL ![x, 1]) := by
    ext h; rw [mem_locCentralizer_diagGL_iff hab_ne, mem_locCentralizer_diagGL_iff hx_ne]
  have hT₀_eq : T₀ = locCompactModCenter (TauCeti.diagGL ![x, 1]) := by
    simp only [T₀, locCompactModCenter, ← hT_eq]; rfl
  have hT_comm : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ * t₂ = t₂ * t₁ := by
    intro t₁ ht₁ t₂ ht₂
    rw [mem_locCentralizer_diagGL_iff hab_ne] at ht₁ ht₂
    apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ht₁.1, ht₁.2, ht₂.1, ht₂.2, mul_comm]
  let ZK_set : Set (GL (Fin 2) (New.LocField v)) := ((locCenter v ⊔ K'_v : Subgroup _) : Set _)
  let q₀ : DoubleCoset.Quotient (T : Set (GL (Fin 2) (New.LocField v))) ZK_set :=
    Quotient.mk'' (1 : GL (Fin 2) (New.LocField v))
  have hsingle : ∀ q : DoubleCoset.Quotient (T : Set (GL (Fin 2) (New.LocField v))) ZK_set,
      q ≠ q₀ →
        (((T₀.relIndex (T ⊓ (ConjAct.toConjAct q.out • (locCenter v ⊔ K'_v))) : ℂ)⁻¹ *
          ((T ⊓ (ConjAct.toConjAct q.out • (locCenter v ⊔ K'_v))).relIndex T₀ : ℂ)) *
          φ (q.out⁻¹ * TauCeti.diagGL ![a, b] * q.out)) = 0 := by
    intro q hne_q₀
    by_contra hnz
    have hφ_ne : φ (q.out⁻¹ * TauCeti.diagGL ![a, b] * q.out) ≠ 0 := right_ne_zero_of_mul hnz
    obtain ⟨z, hz⟩ := exists_of_localDoubleCosetTestFn_ne_zero hφ_ne
    obtain ⟨h, μ₁, μ₂, hh, hμ₂, _, hμ₁_val, hh_eq⟩ :=
      exists_locWildLevel_conj_diag hr' hM hx hU₂_unit hU₂_cong hU₂_H hz
    have hconj : (q.out * h)⁻¹ * TauCeti.diagGL ![z⁻¹ * a, z⁻¹ * b] *
        Matrix.GeneralLinearGroup.map (RingHom.id (New.LocField v)) (q.out * h) =
        TauCeti.diagGL ![μ₁, μ₂] := by
      have hmap : Matrix.GeneralLinearGroup.map (RingHom.id (New.LocField v)) (q.out * h) =
          q.out * h := Units.ext <| by ext i j; rfl
      rw [hmap, ← hh_eq, ← scalar_inv_mul_diagGL, mul_inv_rev,
        show h⁻¹ * q.out⁻¹ *
            ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * TauCeti.diagGL ![a, b]) *
            (q.out * h) =
          h⁻¹ * ((q.out⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹) *
            TauCeti.diagGL ![a, b] * q.out) * h by group,
        ← scalar_inv_comm z q.out⁻¹]
      group
    have hzab : Valued.v (z⁻¹ * a).val < Valued.v (z⁻¹ * b).val := by
      rw [Units.val_mul, Units.val_mul, Valuation.map_mul, Valuation.map_mul]
      exact mul_lt_mul_of_pos_left hab_lt (pos_iff_ne_zero.mpr (Valued.v.ne_zero_iff.mpr z⁻¹.ne_zero))
    have hμ_lt : Valued.v μ₁.val < Valued.v μ₂.val := by
      have hμ₁_lt : Valued.v μ₁.val < 1 := by
        have heq : μ₁ = (μ₁ * x⁻¹ ^ M) * x ^ M := by group
        rw [heq, Units.val_mul, Valuation.map_mul, hμ₁_val, one_mul]
        exact hxM_lt
      rwa [hU₂_unit μ₂ hμ₂]
    obtain ⟨h01, h10, _, _⟩ :=
      diag_of_twisted_conj_diagGL (RingHom.id (New.LocField v)) (fun _ ↦ rfl) hzab hμ_lt hconj
    have hqh_mem : q.out * h ∈ T := (mem_locCentralizer_diagGL_iff hab_ne).mpr ⟨h01, h10⟩
    have hq_eq : q = q₀ := by
      rw [← Quotient.out_eq' q]
      apply Quotient.sound
      show DoubleCoset.doubleCoset q.out (T : Set _) ZK_set =
        DoubleCoset.doubleCoset 1 (T : Set _) ZK_set
      dsimp only [ZK_set]
      ext w
      simp only [DoubleCoset.mem_doubleCoset, SetLike.mem_coe]
      constructor
      · rintro ⟨t', ht', k', hk', rfl⟩
        exact ⟨t' * (q.out * h), mul_mem ht' hqh_mem, h⁻¹ * k',
          mul_mem (Subgroup.mem_sup_right (inv_mem hh)) hk', by group⟩
      · rintro ⟨t', ht', k', hk', rfl⟩
        exact ⟨t' * (q.out * h)⁻¹, mul_mem ht' (inv_mem hqh_mem), h * k',
          mul_mem (Subgroup.mem_sup_right hh) hk', by group⟩
    exact hne_q₀ hq_eq
  dsimp only [localOrbitalSum]
  rw [finsum_eq_single _ q₀ hsingle]
  have hq₀_out : q₀.out ∈ DoubleCoset.doubleCoset (1 : GL (Fin 2) (New.LocField v))
      (T : Set _) ZK_set := by
    have hout : DoubleCoset.doubleCoset (1 : GL (Fin 2) (New.LocField v)) (T : Set _) ZK_set =
        DoubleCoset.doubleCoset q₀.out (T : Set _) ZK_set := by
      have hq : Quotient.mk (DoubleCoset.setoid (T : Set (GL (Fin 2) (New.LocField v))) ZK_set) 1 =
          Quotient.mk (DoubleCoset.setoid (T : Set (GL (Fin 2) (New.LocField v))) ZK_set) q₀.out :=
        (Quotient.out_eq' q₀).symm
      exact Quotient.exact hq
    exact hout ▸ DoubleCoset.mem_doubleCoset.mpr
      ⟨1, T.one_mem, 1, (locCenter v ⊔ K'_v).one_mem, by simp⟩
  obtain ⟨t, ht, k, hk, hq₀_eq⟩ := DoubleCoset.mem_doubleCoset.mp hq₀_out
  rw [mul_one] at hq₀_eq
  have hS : T ⊓ (ConjAct.toConjAct q₀.out • (locCenter v ⊔ K'_v)) = T ⊓ (locCenter v ⊔ K'_v) := by
    rw [hq₀_eq, map_mul, mul_smul, Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hk)]
    ext g
    simp only [Subgroup.mem_inf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul, inv_inv]
    refine ⟨fun ⟨hg, hconj⟩ ↦ ⟨hg, ?_⟩, fun ⟨hg, hmem⟩ ↦ ⟨hg, ?_⟩⟩
    · rwa [show t⁻¹ * g * t = g by
        rw [mul_assoc, hT_comm g hg t ht, inv_mul_cancel_left]] at hconj
    · rwa [show t⁻¹ * g * t = g by
        rw [mul_assoc, hT_comm g hg t ht, inv_mul_cancel_left]]
  have hφ_val : φ (q₀.out⁻¹ * TauCeti.diagGL ![a, b] * q₀.out) = ((ω b : ℂˣ) : ℂ)⁻¹ := by
    have hconj_t : t⁻¹ * TauCeti.diagGL ![a, b] * t = TauCeti.diagGL ![a, b] := ht
    dsimp only [φ]
    rw [hq₀_eq, show (t * k)⁻¹ * TauCeti.diagGL ![a, b] * (t * k) =
      k⁻¹ * (t⁻¹ * TauCeti.diagGL ![a, b] * t) * k by group, hconj_t,
      localDoubleCosetTestFn_conj_mem_sup ω K'_v _ _ hk]
    refine wildSplitTestFn_eq hr' hx hU₂_unit hU₂_cong hω ?_
    rw [scalar_inv_mul_diagGL]
    refine ⟨TauCeti.diagGL ![a * b⁻¹ * x⁻¹ ^ M, 1] * TauCeti.diagGL ![x ^ M, 1],
      ⟨TauCeti.diagGL ![a * b⁻¹ * x⁻¹ ^ M, 1], diagGL_mem_locWildLevel hU₂_unit hU₂_cong hab habH,
        TauCeti.diagGL ![x ^ M, 1], rfl, rfl⟩,
      1, K'_v.one_mem, ?_⟩
    dsimp only
    rw [mul_one, ← map_mul]
    congr 1; funext i; fin_cases i
    · dsimp; rw [mul_assoc (a * b⁻¹), inv_pow, inv_mul_cancel, mul_one, mul_comm]
    · simp
  rw [hS, hφ_val]
  simp only [locWildSplitWeight, ← hT_eq, ← hT₀_eq]

/-- **Split orbital sum**: `O_γ(φ) = c_F * ω(b)⁻¹` when `γ ∼ diag(a, b)` with
`a b⁻¹ x^{-M} ∈ 𝓞_vˣ ∩ H`. -/
theorem wild_split_orbital_sum {v : New.FinPlace F} {r' M : ℕ} (hr' : 0 < r')
    (hM : r' ≤ M) {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    {H U₂ : Subgroup (New.LocField v)ˣ}
    (hU₂_unit : ∀ u ∈ U₂, Valued.v (u : New.LocField v) = 1)
    (hU₂_cong : ∀ z : New.LocField v, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ u : (New.LocField v)ˣ, u ∈ U₂ ∧ (u : New.LocField v) = z)
    (hU₂_H : U₂ ≤ H)
    {ω : (New.LocField v)ˣ →* ℂˣ} (hω : ∀ u ∈ U₂, ω u = 1)
    {K' : Subgroup (GL (Fin 2) (New.LocField v))}
    (hK' : K' = locWildLevel v r' H U₂ hU₂_unit hU₂_cong)
    {γ y : GL (Fin 2) (New.LocField v)} {a b : (New.LocField v)ˣ}
    (hy : y⁻¹ * γ * y = TauCeti.diagGL ![a, b])
    (hab : Valued.v (a * b⁻¹ * x⁻¹ ^ M).val = 1) (habH : a * b⁻¹ * x⁻¹ ^ M ∈ H) :
    localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) K'
        (localDoubleCosetTestFn ω K' (TauCeti.diagGL ![x ^ M, 1])) γ =
      locWildSplitWeight v x K' * ((ω b : ℂˣ) : ℂ)⁻¹ := by
  rw [← localOrbitalSum_conj K' _ (fun g k hk ↦ localDoubleCosetTestFn_conj_mem_sup ω K' _ g hk) γ y,
    hy]
  exact wild_split_orbital_sum_diag hr' hM hx hU₂_unit hU₂_cong hU₂_H hω hK' hab habH

end WildSplitSide

end Lib.HilbertGalois.BaseChange
