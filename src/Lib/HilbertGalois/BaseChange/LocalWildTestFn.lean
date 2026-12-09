module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalWildOrbitalHelpers
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The two wild test functions: well-definedness and invariance

For `Φ = localDoubleCosetTestFn ω' K₁(w^r) diag(x_L^M, 1)` and
`φ = localDoubleCosetTestFn ω K'_v diag(x^M, 1)`:
* `locK1_doubleCoset_scalar_mem`, `locWildLevel_doubleCoset_scalar_mem`: a central scalar mapping
  an element of the double coset into the double coset lies in `1 + w^r 𝓞_w`, resp. `U₂`;
* `wildTwistedTestFn_eq`, `wildSplitTestFn_eq`: values `ω'(z)⁻¹`, `ω(z)⁻¹` on `z · K g₀ K`;
* `wildTwistedTestFn_twisted_conj`: `Φ (k⁻¹ g τ(k)) = Φ g` for `k ∈ Z_w ⊔ K₁(w^r)`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section WildTestFn

variable {F : Type} [Field F] [NumberField F]

private lemma locK1_doubleCoset_entry11_sub_one {w : New.FinPlace F} {r M : ℕ}
    {x_L : (New.LocField w)ˣ} (hx_L : Valued.v x_L.val = WithZero.exp (-1))
    {g : GL (Fin 2) (New.LocField w)}
    (hg : g ∈ (locK1 w r : Set (GL (Fin 2) (New.LocField w))) *
      {TauCeti.diagGL ![x_L ^ M, 1]} * (locK1 w r : Set (GL (Fin 2) (New.LocField w)))) :
    Valued.v (g.val 1 1 - 1) ≤ WithZero.exp (-(r : ℤ)) := by
  rcases hg with ⟨_, ⟨k₁, hk₁, _, rfl, rfl⟩, k₂, hk₂, rfl⟩
  have hk₁0 := mem_locGamma0_iff.mp hk₁.1
  have hk₂0 := mem_locGamma0_iff.mp hk₂.1
  have hx_le : Valued.v ((x_L ^ M : (New.LocField w)ˣ) : New.LocField w) ≤ 1 := by
    rw [Units.val_pow_eq_pow_val, map_pow, hx_L]
    have h1 : WithZero.exp (-1 : ℤ) ≤ (1 : WithZero (Multiplicative ℤ)) := by
      rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega)
    exact pow_le_one' h1 M
  have h11 : (k₁ * TauCeti.diagGL ![x_L ^ M, 1] * k₂).val 1 1 =
      k₁.val 1 0 * (x_L ^ M : (New.LocField w)ˣ).val * k₂.val 0 1 +
        k₁.val 1 1 * k₂.val 1 1 := by
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hsplit : (k₁ * TauCeti.diagGL ![x_L ^ M, 1] * k₂).val 1 1 - 1 =
      k₁.val 1 0 * (x_L ^ M : (New.LocField w)ˣ).val * k₂.val 0 1 +
        (k₁.val 1 1 * (k₂.val 1 1 - 1) + (k₁.val 1 1 - 1)) := by
    rw [h11]; ring
  rw [hsplit]
  refine le_trans (Valuation.map_add _ _ _)
    (max_le ?_ (le_trans (Valuation.map_add _ _ _) (max_le ?_ hk₁.2)))
  · rw [Valuation.map_mul, Valuation.map_mul]
    exact (mul_le_of_le_one_right' (hk₂0.1 0 1)).trans
      ((mul_le_of_le_one_right' hx_le).trans hk₁0.2.2)
  · rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hk₁0.1 1 1)).trans hk₂.2

/-- If `g` and `scalar s * g` both lie in `K₁(w^r) diag(x_L^M, 1) K₁(w^r)` then
`s ∈ 1 + w^r 𝓞_w` (compare the `(1, 1)` entries, which lie in `1 + w^r 𝓞_w`). -/
theorem locK1_doubleCoset_scalar_mem {w : New.FinPlace F} {r M : ℕ} (hr : 0 < r)
    {x_L : (New.LocField w)ˣ} (hx_L : Valued.v x_L.val = WithZero.exp (-1))
    {s : (New.LocField w)ˣ} {g : GL (Fin 2) (New.LocField w)}
    (hg : g ∈ (locK1 w r : Set (GL (Fin 2) (New.LocField w))) *
      {TauCeti.diagGL ![x_L ^ M, 1]} * (locK1 w r : Set (GL (Fin 2) (New.LocField w))))
    (hsg : Matrix.GeneralLinearGroup.scalar (Fin 2) s * g ∈
      (locK1 w r : Set (GL (Fin 2) (New.LocField w))) *
        {TauCeti.diagGL ![x_L ^ M, 1]} * (locK1 w r : Set (GL (Fin 2) (New.LocField w)))) :
    s ∈ locUnitCong w r hr := by
  have hg11 := locK1_doubleCoset_entry11_sub_one hx_L hg
  have hsg11 := locK1_doubleCoset_entry11_sub_one hx_L hsg
  have hlt : WithZero.exp (-(r : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
  have hg11_val : Valued.v (g.val 1 1) = 1 := by
    have h : g.val 1 1 = 1 + (g.val 1 1 - 1) := by ring
    rw [h, Valuation.map_add_eq_of_lt_left Valued.v (by simpa using hg11.trans_lt hlt), map_one]
  have hsg_entry : (Matrix.GeneralLinearGroup.scalar (Fin 2) s * g).val 1 1 =
      s.val * g.val 1 1 := by
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar]
  rw [hsg_entry] at hsg11
  have hdiff : (s.val - 1) * g.val 1 1 = (s.val * g.val 1 1 - 1) - (g.val 1 1 - 1) := by ring
  change Valued.v (s.val - 1) ≤ WithZero.exp (-(r : ℤ))
  rw [← mul_one (Valued.v (s.val - 1)), ← hg11_val, ← Valuation.map_mul, hdiff]
  exact (Valuation.map_sub _ _ _).trans (max_le hsg11 hg11)

private lemma locWildLevel_doubleCoset_entry11_mem {v : New.FinPlace F} {r' M : ℕ}
    {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    {H U₂ : Subgroup (New.LocField v)ˣ}
    (hU₂_unit : ∀ u ∈ U₂, Valued.v (u : New.LocField v) = 1)
    (hU₂_cong : ∀ z : New.LocField v, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ u : (New.LocField v)ˣ, u ∈ U₂ ∧ (u : New.LocField v) = z)
    {g : GL (Fin 2) (New.LocField v)}
    (hg : g ∈ (locWildLevel v r' H U₂ hU₂_unit hU₂_cong : Set (GL (Fin 2) (New.LocField v))) *
      {TauCeti.diagGL ![x ^ M, 1]} *
      (locWildLevel v r' H U₂ hU₂_unit hU₂_cong : Set (GL (Fin 2) (New.LocField v)))) :
    ∃ u : (New.LocField v)ˣ, u ∈ U₂ ∧ (u : New.LocField v) = g.val 1 1 := by
  rcases hg with ⟨_, ⟨k₁, hk₁, _, rfl, rfl⟩, k₂, hk₂, rfl⟩
  rcases hk₁ with ⟨hk₁0, _, u₁, hu₁, hu₁_eq⟩
  rcases hk₂ with ⟨hk₂0, _, u₂, hu₂, hu₂_eq⟩
  have hk₁' := mem_locGamma0_iff.mp hk₁0
  have hk₂' := mem_locGamma0_iff.mp hk₂0
  have hx_le : Valued.v ((x ^ M : (New.LocField v)ˣ) : New.LocField v) ≤ 1 := by
    rw [Units.val_pow_eq_pow_val, map_pow, hx]
    have h1 : WithZero.exp (-1 : ℤ) ≤ (1 : WithZero (Multiplicative ℤ)) := by
      rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega)
    exact pow_le_one' h1 M
  set h := k₁ * TauCeti.diagGL ![x ^ M, 1] * k₂
  have h11 : h.val 1 1 =
      k₁.val 1 0 * (x ^ M : (New.LocField v)ˣ).val * k₂.val 0 1 +
        (u₁ : New.LocField v) * (u₂ : New.LocField v) := by
    dsimp only [h]
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hu₁_eq, hu₂_eq]
  have huv_val : Valued.v ((u₁ * u₂ : (New.LocField v)ˣ) : New.LocField v) = 1 :=
    hU₂_unit (u₁ * u₂) (mul_mem hu₁ hu₂)
  set z : New.LocField v := ((u₁ * u₂)⁻¹ : (New.LocField v)ˣ).val * h.val 1 1
  have hz_sub : z - 1 = ((u₁ * u₂)⁻¹ : (New.LocField v)ˣ).val *
      (k₁.val 1 0 * (x ^ M : (New.LocField v)ˣ).val * k₂.val 0 1) := by
    dsimp only [z]
    rw [h11, ← Units.val_mul, mul_add, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      add_sub_cancel_right]
  have hz_val : Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) := by
    rw [hz_sub, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Units.val_inv_eq_inv_val,
      map_inv₀, huv_val, inv_one, one_mul]
    exact (mul_le_of_le_one_right' (hk₂'.1 0 1)).trans
      ((mul_le_of_le_one_right' hx_le).trans hk₁'.2.2)
  obtain ⟨w, hw, hw_eq⟩ := hU₂_cong z hz_val
  refine ⟨u₁ * u₂ * w, mul_mem (mul_mem hu₁ hu₂) hw, ?_⟩
  rw [Units.val_mul, hw_eq]; dsimp only [z]
  rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- If `g` and `scalar s * g` both lie in `K'_v diag(x^M, 1) K'_v` then `s ∈ U₂`
(compare the `(1, 1)` entries, which lie in `U₂`). -/
theorem locWildLevel_doubleCoset_scalar_mem {v : New.FinPlace F} {r' M : ℕ} (hr' : 0 < r')
    {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    {H U₂ : Subgroup (New.LocField v)ˣ}
    (hU₂_unit : ∀ u ∈ U₂, Valued.v (u : New.LocField v) = 1)
    (hU₂_cong : ∀ z : New.LocField v, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ u : (New.LocField v)ˣ, u ∈ U₂ ∧ (u : New.LocField v) = z)
    {s : (New.LocField v)ˣ} {g : GL (Fin 2) (New.LocField v)}
    (hg : g ∈ (locWildLevel v r' H U₂ hU₂_unit hU₂_cong : Set (GL (Fin 2) (New.LocField v))) *
      {TauCeti.diagGL ![x ^ M, 1]} *
      (locWildLevel v r' H U₂ hU₂_unit hU₂_cong : Set (GL (Fin 2) (New.LocField v))))
    (hsg : Matrix.GeneralLinearGroup.scalar (Fin 2) s * g ∈
      (locWildLevel v r' H U₂ hU₂_unit hU₂_cong : Set (GL (Fin 2) (New.LocField v))) *
        {TauCeti.diagGL ![x ^ M, 1]} *
        (locWildLevel v r' H U₂ hU₂_unit hU₂_cong : Set (GL (Fin 2) (New.LocField v)))) :
    s ∈ U₂ := by
  have _ := hr'
  obtain ⟨u₁, hu₁, hu₁_eq⟩ := locWildLevel_doubleCoset_entry11_mem hx hU₂_unit hU₂_cong hg
  obtain ⟨u₂, hu₂, hu₂_eq⟩ := locWildLevel_doubleCoset_entry11_mem hx hU₂_unit hU₂_cong hsg
  have hs_eq : u₂ = s * u₁ := Units.ext <| by
    rw [Units.val_mul, hu₂_eq, hu₁_eq]
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar]
  rw [show s = u₂ * u₁⁻¹ by rw [hs_eq]; group]
  exact mul_mem hu₂ (inv_mem hu₁)

/-- Value of the twisted test function on `scalar z * (K₁ diag(x_L^M, 1) K₁)`. -/
theorem wildTwistedTestFn_eq {w : New.FinPlace F} {r M : ℕ} (hr : 0 < r)
    {x_L : (New.LocField w)ˣ} (hx_L : Valued.v x_L.val = WithZero.exp (-1))
    {ω' : (New.LocField w)ˣ →* ℂˣ} (hω' : ∀ u ∈ locUnitCong w r hr, ω' u = 1)
    {g : GL (Fin 2) (New.LocField w)} {z : (New.LocField w)ˣ}
    (hz : (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g ∈
      (locK1 w r : Set (GL (Fin 2) (New.LocField w))) *
        {TauCeti.diagGL ![x_L ^ M, 1]} * (locK1 w r : Set (GL (Fin 2) (New.LocField w)))) :
    localDoubleCosetTestFn ω' (locK1 w r) (TauCeti.diagGL ![x_L ^ M, 1]) g =
      ((ω' z : ℂˣ) : ℂ)⁻¹ :=
  localDoubleCosetTestFn_eq_of_mem ω' (locK1 w r) (TauCeti.diagGL ![x_L ^ M, 1])
    (fun _ _ hg hsg ↦ hω' _ (locK1_doubleCoset_scalar_mem hr hx_L hg hsg)) hz

/-- Value of the split test function on `scalar z * (K'_v diag(x^M, 1) K'_v)`. -/
theorem wildSplitTestFn_eq {v : New.FinPlace F} {r' M : ℕ} (hr' : 0 < r')
    {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    {H U₂ : Subgroup (New.LocField v)ˣ}
    (hU₂_unit : ∀ u ∈ U₂, Valued.v (u : New.LocField v) = 1)
    (hU₂_cong : ∀ z : New.LocField v, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ u : (New.LocField v)ˣ, u ∈ U₂ ∧ (u : New.LocField v) = z)
    {ω : (New.LocField v)ˣ →* ℂˣ} (hω : ∀ u ∈ U₂, ω u = 1)
    {g : GL (Fin 2) (New.LocField v)} {z : (New.LocField v)ˣ}
    (hz : (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g ∈
      (locWildLevel v r' H U₂ hU₂_unit hU₂_cong : Set (GL (Fin 2) (New.LocField v))) *
        {TauCeti.diagGL ![x ^ M, 1]} *
        (locWildLevel v r' H U₂ hU₂_unit hU₂_cong : Set (GL (Fin 2) (New.LocField v)))) :
    localDoubleCosetTestFn ω (locWildLevel v r' H U₂ hU₂_unit hU₂_cong)
      (TauCeti.diagGL ![x ^ M, 1]) g = ((ω z : ℂˣ) : ℂ)⁻¹ :=
  localDoubleCosetTestFn_eq_of_mem ω (locWildLevel v r' H U₂ hU₂_unit hU₂_cong)
    (TauCeti.diagGL ![x ^ M, 1])
    (fun _ _ hg hsg ↦ hω _ (locWildLevel_doubleCoset_scalar_mem hr' hx hU₂_unit hU₂_cong hg hsg))
    hz

/-- The twisted test function is invariant under `τ`-conjugation by `Z_w ⊔ K₁(w^r)`, for a
valuation-preserving `τ` and a `τ`-invariant character `ω'` trivial on `1 + w^r 𝓞_w`. -/
theorem wildTwistedTestFn_twisted_conj {w : New.FinPlace F}
    (τ : New.LocField w →+* New.LocField w)
    (hτ : ∀ z : New.LocField w, Valued.v (τ z) = Valued.v z) {r M : ℕ} (hr : 0 < r)
    {x_L : (New.LocField w)ˣ} (hx_L : Valued.v x_L.val = WithZero.exp (-1))
    {ω' : (New.LocField w)ˣ →* ℂˣ} (hω' : ∀ u ∈ locUnitCong w r hr, ω' u = 1)
    (hω'_τ : ∀ t t' : (New.LocField w)ˣ, t'.val = τ t.val → ω' t' = ω' t)
    (g k : GL (Fin 2) (New.LocField w)) (hk : k ∈ locCenter w ⊔ locK1 w r) :
    localDoubleCosetTestFn ω' (locK1 w r) (TauCeti.diagGL ![x_L ^ M, 1])
        (k⁻¹ * g * Matrix.GeneralLinearGroup.map τ k) =
      localDoubleCosetTestFn ω' (locK1 w r) (TauCeti.diagGL ![x_L ^ M, 1]) g := by
  obtain ⟨z, k', hk', rfl⟩ := mem_locCenter_sup_iff.mp hk
  set z' : (New.LocField w)ˣ := Units.map τ.toMonoidHom z
  have hmap_scalar :
      Matrix.GeneralLinearGroup.map τ (Matrix.GeneralLinearGroup.scalar (Fin 2) z) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) z' := by
    apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [z', Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  have hk'_map : Matrix.GeneralLinearGroup.map τ k' ∈ locK1 w r := by
    have hk'0 := mem_locGamma0_iff.mp hk'.1
    refine ⟨mem_locGamma0_iff.mpr ⟨fun i j ↦ ?_, ?_, ?_⟩, ?_⟩
    · simpa [hτ] using hk'0.1 i j
    · change Valued.v ((k'.val.map τ).det) = 1
      have hdet : (k'.val.map τ).det = τ k'.val.det := by simp [Matrix.det_fin_two]
      rw [hdet, hτ]
      exact hk'0.2.1
    · simpa [hτ] using hk'0.2.2
    · change Valued.v (τ (k'.val 1 1) - 1) ≤ WithZero.exp (-(r : ℤ))
      rw [← map_one τ, ← map_sub, hτ]
      exact hk'.2
  have hscalar_comm : ∀ (a : (New.LocField w)ˣ) (m : GL (Fin 2) (New.LocField w)),
      m * Matrix.GeneralLinearGroup.scalar (Fin 2) a =
        Matrix.GeneralLinearGroup.scalar (Fin 2) a * m := by
    intro a m; apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring
  set c : (New.LocField w)ˣ := z⁻¹ * z'
  have hconj_eq : (Matrix.GeneralLinearGroup.scalar (Fin 2) z * k')⁻¹ * g *
        Matrix.GeneralLinearGroup.map τ (Matrix.GeneralLinearGroup.scalar (Fin 2) z * k') =
      k'⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g) *
        Matrix.GeneralLinearGroup.map τ k' := by
    rw [map_mul, hmap_scalar, mul_inv_rev]
    calc k'⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g *
          (Matrix.GeneralLinearGroup.scalar (Fin 2) z' * Matrix.GeneralLinearGroup.map τ k')
        = k'⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ *
            (g * Matrix.GeneralLinearGroup.scalar (Fin 2) z')) *
            Matrix.GeneralLinearGroup.map τ k' := by group
      _ = k'⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ *
            (Matrix.GeneralLinearGroup.scalar (Fin 2) z' * g)) *
            Matrix.GeneralLinearGroup.map τ k' := by rw [hscalar_comm z' g]
      _ = k'⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g) *
            Matrix.GeneralLinearGroup.map τ k' := by
          simp only [c, map_mul, map_inv, mul_assoc]
  rw [hconj_eq, localDoubleCosetTestFn_mul_mem ω' (locK1 w r) (TauCeti.diagGL ![x_L ^ M, 1])
    (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g) (inv_mem hk') hk'_map]
  have hω'_c : ω' c = 1 := by
    have hz'_eq : ω' z' = ω' z := hω'_τ z z' rfl
    simp [c, map_mul, map_inv, hz'_eq]
  by_cases h : ∃ u : (New.LocField w)ˣ, (Matrix.GeneralLinearGroup.scalar (Fin 2) u)⁻¹ * g ∈
      (locK1 w r : Set (GL (Fin 2) (New.LocField w))) *
        {TauCeti.diagGL ![x_L ^ M, 1]} * (locK1 w r : Set (GL (Fin 2) (New.LocField w)))
  · rcases h with ⟨u, hu⟩
    have hcu : (Matrix.GeneralLinearGroup.scalar (Fin 2) (c * u))⁻¹ *
          (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g) ∈
        (locK1 w r : Set (GL (Fin 2) (New.LocField w))) *
          {TauCeti.diagGL ![x_L ^ M, 1]} * (locK1 w r : Set (GL (Fin 2) (New.LocField w))) := by
      have heq : (Matrix.GeneralLinearGroup.scalar (Fin 2) (c * u))⁻¹ *
            (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g) =
          (Matrix.GeneralLinearGroup.scalar (Fin 2) u)⁻¹ * g := by
        simp only [map_mul, mul_inv_rev]; group
      rwa [heq]
    rw [wildTwistedTestFn_eq hr hx_L hω' hcu, wildTwistedTestFn_eq hr hx_L hω' hu,
      map_mul, hω'_c, one_mul]
  · have hneg : ¬ ∃ v : (New.LocField w)ˣ, (Matrix.GeneralLinearGroup.scalar (Fin 2) v)⁻¹ *
          (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g) ∈
        (locK1 w r : Set (GL (Fin 2) (New.LocField w))) *
          {TauCeti.diagGL ![x_L ^ M, 1]} * (locK1 w r : Set (GL (Fin 2) (New.LocField w))) := by
      rintro ⟨v, hv⟩
      apply h
      refine ⟨c⁻¹ * v, ?_⟩
      have heq : (Matrix.GeneralLinearGroup.scalar (Fin 2) (c⁻¹ * v))⁻¹ * g =
          (Matrix.GeneralLinearGroup.scalar (Fin 2) v)⁻¹ *
            (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g) := by
        simp only [map_mul, map_inv, mul_inv_rev, inv_inv]; group
      rwa [heq]
    simp only [localDoubleCosetTestFn]
    rw [dite_eq_right (fun hc ↦ absurd hc hneg), dite_eq_right (fun hc ↦ absurd hc h)]

end WildTestFn

end Lib.HilbertGalois.BaseChange
