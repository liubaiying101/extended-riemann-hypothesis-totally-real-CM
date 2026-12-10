module

public import Lib.HilbertGalois.BaseChange.LocalWildOrbitalHelpers
import Lib.HilbertGalois.BaseChange.LocalWildDiagTorus
import Lib.HilbertGalois.BaseChange.LocalWildDoubleCosetDiag
import Lib.HilbertGalois.BaseChange.LocalWildOrbitalConj
import Lib.HilbertGalois.BaseChange.LocalWildTestFn
import Lib.HilbertGalois.BaseChange.LocalWildTwistedCount
import Lib.HilbertGalois.BaseChange.LocalWildTwistedTerms
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# The twisted side of the wild local orbital matching

For `Φ = localDoubleCosetTestFn ω' K₁(w^r) diag(x_L^M, 1)`, `M ≥ r > 0`, a valuation-preserving
`τ` of finite order and a `τ`-invariant character `ω'` trivial on `1 + w^r 𝓞_w`:
* `wild_twisted_of_testFn_ne_zero`: if some `τ`-conjugate of `δ` lies in the support of `Φ`, then
  `δ` is `τ`-conjugate to `diag(β₁, β₂)` with `v(β₁ β₂⁻¹ x_L^{-M}) = 1`;
* `wild_twisted_orbital_sum_diag`, `wild_twisted_orbital_sum`: for such `δ`,
  `TO_δ(Φ) = locWildTwistedCount τ x_L K₁(w^r) * ω'(β₂)⁻¹` (the contributing double cosets are
  exactly those meeting the diagonal torus, each with weight `1` and value `ω'(β₂)⁻¹`).
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section WildTwistedSide

variable {F : Type} [Field F] [NumberField F]

private lemma val_lt_of_norm_unit {w : New.FinPlace F} {M : ℕ} (hM : 0 < M)
    {x_L β₁ β₂ : (New.LocField w)ˣ} (hx_L : Valued.v x_L.val = WithZero.exp (-1))
    (hβ : Valued.v (β₁ * β₂⁻¹ * x_L⁻¹ ^ M).val = 1) :
    Valued.v β₁.val < Valued.v β₂.val := by
  have hmul : β₁.val = (β₁ * β₂⁻¹ * x_L⁻¹ ^ M).val * β₂.val * (x_L ^ M).val := by
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow]
    field_simp
  have hx_lt : Valued.v (x_L ^ M).val < 1 := by
    rw [Units.val_pow_eq_pow_val, Valuation.map_pow, hx_L]
    have hexp : WithZero.exp (-1 : ℤ) < 1 := by
      rw [← WithZero.exp_zero]
      exact WithZero.exp_lt_exp.mpr (by omega)
    exact pow_lt_one₀ zero_le hexp (by omega)
  have hβ₂_pos : 0 < Valued.v β₂.val :=
    bot_lt_iff_ne_bot.mpr ((Valuation.ne_zero_iff Valued.v).mpr β₂.ne_zero)
  rw [hmul, Valuation.map_mul, Valuation.map_mul, hβ, one_mul]
  calc Valued.v β₂.val * Valued.v (x_L ^ M).val
      < Valued.v β₂.val * 1 := mul_lt_mul_of_pos_left hx_lt hβ₂_pos
    _ = Valued.v β₂.val := mul_one _

private lemma exists_tau_fixed_lt_one {w : New.FinPlace F}
    (τ : New.LocField w →+* New.LocField w)
    (hτ : ∀ z : New.LocField w, Valued.v (τ z) = Valued.v z) {p : ℕ} (hp : 0 < p)
    (hτ_pow : τ ^ p = 1) {x_L : (New.LocField w)ˣ}
    (hx_L : Valued.v x_L.val = WithZero.exp (-1)) :
    ∃ ϖ₀ : (New.LocField w)ˣ, τ ϖ₀.val = ϖ₀.val ∧ Valued.v ϖ₀.val < 1 := by
  let ϖ₀ : (New.LocField w)ˣ := ∏ i ∈ Finset.range p, Units.map (τ ^ i).toMonoidHom x_L
  have hval : ϖ₀.val = ∏ i ∈ Finset.range p, (τ ^ i) x_L.val := by
    change (Units.coeHom (New.LocField w)) ϖ₀ = _
    rw [map_prod]
    rfl
  refine ⟨ϖ₀, ?_, ?_⟩
  · rw [hval, map_prod]
    have hτ_succ : ∀ i : ℕ, τ ((τ ^ i) x_L.val) = (τ ^ (i + 1)) x_L.val := fun i ↦ by
      rw [pow_succ']
      rfl
    simp_rw [hτ_succ]
    have hp_eq : (τ ^ p) x_L.val = (τ ^ 0) x_L.val := by
      rw [hτ_pow, pow_zero]
    have hprod_eq := (Finset.prod_range_succ' (fun i ↦ (τ ^ i) x_L.val) p).symm.trans
      (Finset.prod_range_succ (fun i ↦ (τ ^ i) x_L.val) p)
    rw [← hp_eq] at hprod_eq
    exact mul_right_cancel₀ (by rw [hp_eq, pow_zero]; exact x_L.ne_zero) hprod_eq
  · have hpow_val : ∀ i : ℕ, ∀ z : New.LocField w, Valued.v ((τ ^ i) z) = Valued.v z := by
      intro i z
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ']; exact (hτ _).trans ih
    rw [hval, map_prod]
    simp_rw [hpow_val, hx_L, Finset.prod_const, Finset.card_range]
    have hexp : WithZero.exp (-1 : ℤ) < 1 := by
      rw [← WithZero.exp_zero]
      exact WithZero.exp_lt_exp.mpr (by omega)
    exact pow_lt_one₀ zero_le hexp (by omega)

private lemma doubleCoset_diag_finite_and_card {w : New.FinPlace F}
    {T T' ZK : Subgroup (GL (Fin 2) (New.LocField w))} (hT : T = T')
    (hcard : Nat.card {q : DoubleCoset.Quotient (T' : Set (GL (Fin 2) (New.LocField w)))
        (ZK : Subgroup (GL (Fin 2) (New.LocField w))) //
        ∃ t₁ t₂ : (New.LocField w)ˣ,
          q = DoubleCoset.mk T' ZK (TauCeti.diagGL ![t₁, t₂])} ≠ 0) :
    {q : DoubleCoset.Quotient (T : Set (GL (Fin 2) (New.LocField w)))
        (ZK : Subgroup (GL (Fin 2) (New.LocField w))) |
        ∃ t₁ t₂ : (New.LocField w)ˣ,
          q = DoubleCoset.mk T ZK (TauCeti.diagGL ![t₁, t₂])}.Finite ∧
    Nat.card {q : DoubleCoset.Quotient (T : Set (GL (Fin 2) (New.LocField w)))
        (ZK : Subgroup (GL (Fin 2) (New.LocField w))) |
        ∃ t₁ t₂ : (New.LocField w)ˣ,
          q = DoubleCoset.mk T ZK (TauCeti.diagGL ![t₁, t₂])} =
    Nat.card {q : DoubleCoset.Quotient (T' : Set (GL (Fin 2) (New.LocField w)))
        (ZK : Subgroup (GL (Fin 2) (New.LocField w))) //
        ∃ t₁ t₂ : (New.LocField w)ˣ,
          q = DoubleCoset.mk T' ZK (TauCeti.diagGL ![t₁, t₂])} := by
  subst hT
  exact ⟨Nat.finite_of_card_ne_zero hcard, rfl⟩

/-- **Support of the twisted side**: `Φ (g⁻¹ δ τ(g)) ≠ 0` forces the twisted diagonal form. -/
theorem wild_twisted_of_testFn_ne_zero {w : New.FinPlace F}
    (τ : New.LocField w →+* New.LocField w)
    (hτ : ∀ z : New.LocField w, Valued.v (τ z) = Valued.v z) {p : ℕ} (hp : 0 < p)
    (hτ_pow : τ ^ p = 1) {r M : ℕ} (hr : 0 < r) (hM : r ≤ M) {x_L : (New.LocField w)ˣ}
    (hx_L : Valued.v x_L.val = WithZero.exp (-1)) {ω' : (New.LocField w)ˣ →* ℂˣ}
    {δ g : GL (Fin 2) (New.LocField w)}
    (hne : localDoubleCosetTestFn ω' (locK1 w r) (TauCeti.diagGL ![x_L ^ M, 1])
      (g⁻¹ * δ * Matrix.GeneralLinearGroup.map τ g) ≠ 0) :
    ∃ (y : GL (Fin 2) (New.LocField w)) (β₁ β₂ : (New.LocField w)ˣ),
      y⁻¹ * δ * Matrix.GeneralLinearGroup.map τ y = TauCeti.diagGL ![β₁, β₂] ∧
      Valued.v (β₁ * β₂⁻¹ * x_L⁻¹ ^ M).val = 1 := by
  obtain ⟨z, hz⟩ := exists_of_localDoubleCosetTestFn_ne_zero hne
  obtain ⟨k, α₁, α₂, _, hα₁, hα₂, hk⟩ := exists_locK1_twisted_diag τ hτ hp hτ_pow hr hM hx_L hz
  refine ⟨g * k, z * α₁, z * α₂, ?_, ?_⟩
  · have hcomm : k⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) z =
        Matrix.GeneralLinearGroup.scalar (Fin 2) z * k⁻¹ :=
      (Matrix.GeneralLinearGroup.scalar_commute z k⁻¹).symm
    have hconj : (g * k)⁻¹ * δ * Matrix.GeneralLinearGroup.map τ (g * k) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) z *
          (k⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ *
            (g⁻¹ * δ * Matrix.GeneralLinearGroup.map τ g)) *
            Matrix.GeneralLinearGroup.map τ k) := by
      calc (g * k)⁻¹ * δ * Matrix.GeneralLinearGroup.map τ (g * k)
          = k⁻¹ * g⁻¹ * δ * Matrix.GeneralLinearGroup.map τ g *
              Matrix.GeneralLinearGroup.map τ k := by
            rw [map_mul, mul_inv_rev]; group
        _ = k⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) z *
              ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ *
                (g⁻¹ * δ * Matrix.GeneralLinearGroup.map τ g))) *
              Matrix.GeneralLinearGroup.map τ k := by
            rw [mul_inv_cancel_left]; group
        _ = Matrix.GeneralLinearGroup.scalar (Fin 2) z *
              (k⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ *
                (g⁻¹ * δ * Matrix.GeneralLinearGroup.map τ g)) *
                Matrix.GeneralLinearGroup.map τ k) := by
            rw [← mul_assoc k⁻¹, hcomm]; group
    rw [hconj, hk, ← TauCeti.diagGL_const_mul]
    congr 1
    ext i
    fin_cases i <;> rfl
  · have hunit : ((z * α₁) * (z * α₂)⁻¹ * x_L⁻¹ ^ M).val =
        (α₁ * x_L⁻¹ ^ M).val * (α₂⁻¹).val := by
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      field_simp
    rw [hunit, Valuation.map_mul, hα₁, one_mul, Units.val_inv_eq_inv_val, map_inv₀, hα₂, inv_one]

/-- **Twisted orbital sum of a diagonal element**: `TO_{diag(β₁, β₂)}(Φ) = c_L * ω'(β₂)⁻¹` when
`v(β₁ β₂⁻¹ x_L^{-M}) = 1`. -/
theorem wild_twisted_orbital_sum_diag {w : New.FinPlace F}
    (τ : New.LocField w →+* New.LocField w)
    (hτ : ∀ z : New.LocField w, Valued.v (τ z) = Valued.v z) {p : ℕ} (hp : 0 < p)
    (hτ_pow : τ ^ p = 1) {r M : ℕ} (hr : 0 < r) (hM : r ≤ M) {x_L : (New.LocField w)ˣ}
    (hx_L : Valued.v x_L.val = WithZero.exp (-1)) {ω' : (New.LocField w)ˣ →* ℂˣ}
    (hω' : ∀ u ∈ locUnitCong w r hr, ω' u = 1)
    (hω'_τ : ∀ t t' : (New.LocField w)ˣ, t'.val = τ t.val → ω' t' = ω' t)
    {β₁ β₂ : (New.LocField w)ˣ} (hβ : Valued.v (β₁ * β₂⁻¹ * x_L⁻¹ ^ M).val = 1) :
    localTwistedOrbitalSum τ (locTwistedCentralizer τ (TauCeti.diagGL ![β₁, β₂]))
        (locTwistedCompactModCenter τ (TauCeti.diagGL ![β₁, β₂])) (locK1 w r)
        (localDoubleCosetTestFn ω' (locK1 w r) (TauCeti.diagGL ![x_L ^ M, 1]))
        (TauCeti.diagGL ![β₁, β₂]) =
      locWildTwistedCount τ x_L (locK1 w r) * ((ω' β₂ : ℂˣ) : ℂ)⁻¹ := by
  let δ₀ := TauCeti.diagGL ![β₁, β₂]
  let T := locTwistedCentralizer τ δ₀
  let T₀ := locTwistedCompactModCenter τ δ₀
  let T' := locTwistedCentralizer τ (TauCeti.diagGL ![x_L, 1])
  let K₁ := locK1 w r
  let ZK := locCenter w ⊔ K₁
  let Φ := localDoubleCosetTestFn ω' K₁ (TauCeti.diagGL ![x_L ^ M, 1])
  have hβ_lt : Valued.v β₁.val < Valued.v β₂.val :=
    val_lt_of_norm_unit (hr.trans_le hM) hx_L hβ
  have hx_lt : Valued.v x_L.val < Valued.v (1 : (New.LocField w)ˣ).val := by
    rw [hx_L, Units.val_one, map_one, ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by omega)
  have hT_eq : T = T' := by
    ext h
    exact (mem_locTwistedCentralizer_diagGL_iff τ hτ hβ_lt).trans
      (mem_locTwistedCentralizer_diagGL_iff τ hτ hx_lt).symm
  obtain ⟨ϖ₀, hϖ₀, hϖ₀_lt⟩ := exists_tau_fixed_lt_one τ hτ hp hτ_pow hx_L
  have hcnt_ne : locWildTwistedCount τ x_L K₁ ≠ 0 :=
    locWildTwistedCount_ne_zero τ hτ hx_L r hϖ₀ hϖ₀_lt
  have hcard_ne : Nat.card {q : DoubleCoset.Quotient (T' : Set (GL (Fin 2) (New.LocField w)))
      (ZK : Subgroup (GL (Fin 2) (New.LocField w))) //
      ∃ t₁ t₂ : (New.LocField w)ˣ,
        q = DoubleCoset.mk T' ZK (TauCeti.diagGL ![t₁, t₂])} ≠ 0 := by
    intro h0
    apply hcnt_ne
    simp [locWildTwistedCount, K₁, T', ZK, h0]
  obtain ⟨hD_fin, hD_card⟩ := doubleCoset_diag_finite_and_card hT_eq hcard_ne
  let f : DoubleCoset.Quotient T ZK → ℂ := fun x ↦
    let S_x := T ⊓ (ConjAct.toConjAct x.out • ZK)
    ((T₀.relIndex S_x : ℂ)⁻¹ * (S_x.relIndex T₀ : ℂ)) *
      Φ (x.out⁻¹ * δ₀ * Matrix.GeneralLinearGroup.map τ x.out)
  have hsupp : Function.support f ⊆ (hD_fin.toFinset : Set _) := by
    intro x hx
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    have hΦ_ne : Φ (x.out⁻¹ * δ₀ * Matrix.GeneralLinearGroup.map τ x.out) ≠ 0 :=
      right_ne_zero_of_mul hx
    obtain ⟨t₁, t₂, k, hk, hx_out⟩ :=
      wild_twisted_diag_rep_of_testFn_ne_zero τ hτ hp hτ_pow hr hM hx_L hβ hΦ_ne
    refine ⟨t₁, t₂, ?_⟩
    have hq : x = DoubleCoset.mk T ZK x.out :=
      (@Quotient.out_eq' _ (DoubleCoset.setoid (T : Set (GL (Fin 2) (New.LocField w)))
        (ZK : Set (GL (Fin 2) (New.LocField w)))) x).symm
    rw [hq, hx_out]
    refine Quotient.sound ?_
    change DoubleCoset.doubleCoset (TauCeti.diagGL ![t₁, t₂] * k) (T : Set _) (ZK : Set _) =
      DoubleCoset.doubleCoset (TauCeti.diagGL ![t₁, t₂]) (T : Set _) (ZK : Set _)
    exact DoubleCoset.doubleCoset_eq_of_mem (DoubleCoset.mem_doubleCoset.mpr
      ⟨1, T.one_mem, k, Subgroup.mem_sup_right hk, by simp⟩)
  have hterm : ∀ x ∈ hD_fin.toFinset, f x = ((ω' β₂ : ℂˣ) : ℂ)⁻¹ := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    rcases hx with ⟨t₁, t₂, hx_eq⟩
    have hout_eq : DoubleCoset.doubleCoset (TauCeti.diagGL ![t₁, t₂]) (T : Set _) (ZK : Set _) =
        DoubleCoset.doubleCoset x.out (T : Set _) (ZK : Set _) := by
      have hq : DoubleCoset.mk T ZK x.out = DoubleCoset.mk T ZK (TauCeti.diagGL ![t₁, t₂]) := by
        rw [← hx_eq]
        exact @Quotient.out_eq' _ (DoubleCoset.setoid (T : Set (GL (Fin 2) (New.LocField w)))
          (ZK : Set (GL (Fin 2) (New.LocField w)))) x
      exact Quotient.exact hq.symm
    have hout_mem : x.out ∈ DoubleCoset.doubleCoset (TauCeti.diagGL ![t₁, t₂])
        (T : Set _) (ZK : Set _) :=
      hout_eq ▸ DoubleCoset.mem_doubleCoset.mpr ⟨1, T.one_mem, 1, ZK.one_mem, by simp⟩
    obtain ⟨h, hh, k, hk, hx_out⟩ := DoubleCoset.mem_doubleCoset.mp hout_mem
    have hS : T ⊓ (ConjAct.toConjAct x.out • ZK) = T₀ := by
      calc T ⊓ (ConjAct.toConjAct x.out • ZK)
          = T ⊓ ZK := wild_twisted_stabilizer_of_diag_rep τ hτ K₁ hβ_lt hh hk hx_out
        _ = T₀ := locTwistedCentralizer_diagGL_inf_level τ hτ hβ_lt r
    have hval : Φ (x.out⁻¹ * δ₀ * Matrix.GeneralLinearGroup.map τ x.out) =
        ((ω' β₂ : ℂˣ) : ℂ)⁻¹ :=
      wild_twisted_testFn_of_diag_rep τ hτ hr hM hx_L hω' hω'_τ hβ hh hk hx_out
    dsimp only [f]
    rw [hS, Subgroup.relIndex_self, Nat.cast_one, inv_one, mul_one, one_mul, hval]
  have hcard_eq : (hD_fin.toFinset.card : ℂ) = locWildTwistedCount τ x_L K₁ := by
    rw [← Set.ncard_coe_finset, hD_fin.coe_toFinset, ← Nat.card_coe_set_eq, hD_card]
    rfl
  dsimp only [localTwistedOrbitalSum]
  have hsum : (∑ᶠ x, f x) = locWildTwistedCount τ x_L K₁ * ((ω' β₂ : ℂˣ) : ℂ)⁻¹ := by
    rw [finsum_eq_sum_of_support_subset f hsupp, Finset.sum_congr rfl hterm, Finset.sum_const,
      nsmul_eq_mul, hcard_eq]
  exact hsum

/-- **Twisted orbital sum**: `TO_δ(Φ) = c_L * ω'(β₂)⁻¹` when `δ` is `τ`-conjugate to
`diag(β₁, β₂)` with `v(β₁ β₂⁻¹ x_L^{-M}) = 1`. -/
theorem wild_twisted_orbital_sum {w : New.FinPlace F}
    (τ : New.LocField w →+* New.LocField w)
    (hτ : ∀ z : New.LocField w, Valued.v (τ z) = Valued.v z) {p : ℕ} (hp : 0 < p)
    (hτ_pow : τ ^ p = 1) {r M : ℕ} (hr : 0 < r) (hM : r ≤ M) {x_L : (New.LocField w)ˣ}
    (hx_L : Valued.v x_L.val = WithZero.exp (-1)) {ω' : (New.LocField w)ˣ →* ℂˣ}
    (hω' : ∀ u ∈ locUnitCong w r hr, ω' u = 1)
    (hω'_τ : ∀ t t' : (New.LocField w)ˣ, t'.val = τ t.val → ω' t' = ω' t)
    {δ y : GL (Fin 2) (New.LocField w)} {β₁ β₂ : (New.LocField w)ˣ}
    (hy : y⁻¹ * δ * Matrix.GeneralLinearGroup.map τ y = TauCeti.diagGL ![β₁, β₂])
    (hβ : Valued.v (β₁ * β₂⁻¹ * x_L⁻¹ ^ M).val = 1) :
    localTwistedOrbitalSum τ (locTwistedCentralizer τ δ) (locTwistedCompactModCenter τ δ)
        (locK1 w r) (localDoubleCosetTestFn ω' (locK1 w r) (TauCeti.diagGL ![x_L ^ M, 1])) δ =
      locWildTwistedCount τ x_L (locK1 w r) * ((ω' β₂ : ℂˣ) : ℂ)⁻¹ := by
  rw [← localTwistedOrbitalSum_twisted_conj τ (locK1 w r)
    (localDoubleCosetTestFn ω' (locK1 w r) (TauCeti.diagGL ![x_L ^ M, 1]))
    (fun g k hk ↦ wildTwistedTestFn_twisted_conj τ hτ hr hx_L hω' hω'_τ g k hk) δ y, hy]
  exact wild_twisted_orbital_sum_diag τ hτ hp hτ_pow hr hM hx_L hω' hω'_τ hβ

end WildTwistedSide

end Lib.HilbertGalois.BaseChange
