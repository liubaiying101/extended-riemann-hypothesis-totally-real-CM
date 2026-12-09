module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalWildNormHelpers
import Lib.HilbertGalois.BaseChange.LocalWildNormTransfer
import Lib.HilbertGalois.BaseChange.LocalWildSplitSide
import Lib.HilbertGalois.BaseChange.LocalWildSplitWeight
import Lib.HilbertGalois.BaseChange.LocalWildTwistedCount
import Lib.HilbertGalois.BaseChange.LocalWildTwistedSide

/-!
# Local wild matching at a totally ramified place `v` for ALL `M ≥ max(r', r_w)`

Re-exports `LocalWildHensel` and `LocalWildGalois` and proves exact proportionality
`TO_δ(Φ_w) = C_v * O_γ(φ_v)` (in fact `C_v = 1`) for ALL `M ≥ max(r', r_w)` and ALL primes `p`
(including wild `p = ℓ = 2`!).

Proof: with `c_L = locWildTwistedCount`, `c_F = locWildSplitWeight` and `C_v = c_L / c_F`, either
`γ ∼ diag(a, b)` with `a b⁻¹ x^{-M} ∈ 𝓞_vˣ ∩ H` (then `δ` is `σ`-conjugate to `diag(β₁, β₂)`,
`N β₂ = b`, and `TO_δ = c_L ω(b)⁻¹`, `O_γ = c_F ω(b)⁻¹` by `LocalWildTwistedSide`,
`LocalWildSplitSide`), or both sums vanish termwise (`LocalWildNormTransfer`).
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section WildMatching

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

/-- **Exact wild local orbital matching at `v` for ALL `M ≥ max(r', r_w)`**: for totally ramified
prime-degree `L_w / F_v` with norm group `H = range (localNormAt hw)` containing `x`,
`U₂ = (locUnitCong w_v r_w).map (localNormAt hw)`, and `ω_v` trivial on `U₂`, there is `C_v ≠ 0`
(independent of `M, γ, δ`; in fact `C_v = 1`) matching twisted and ordinary discrete orbital sums
for all regular `N(δ) ∼ γ`. -/
theorem wild_local_orbital_matching {v : New.FinPlace F} {w_v : New.FinPlace L}
    (hw : w_v.below F = v) (hw_q : w_v.q = v.q)
    {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) (hw_fix : New.FinPlace.comap σ.toRingHom w_v = w_v)
    {x : (New.LocField v)ˣ} (hx : Valued.v x.val = WithZero.exp (-1))
    {x_L : (New.LocField w_v)ˣ} (hx_L : localNormAt hw x_L = x)
    {ω_v : (New.LocField v)ˣ →* ℂˣ} {r' r_w : ℕ} (hr' : 0 < r') (hr_w : 0 < r_w)
    (hω_ker : ∀ u ∈ locUnitCong w_v r_w hr_w, ω_v (localNormAt hw u) = 1)
    (hU₂_unit : ∀ u ∈ (locUnitCong w_v r_w hr_w).map (localNormAt hw),
      Valued.v (u : New.LocField v) = 1)
    (hU₂_cong : ∀ z : New.LocField v, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ u : (New.LocField v)ˣ, u ∈ (locUnitCong w_v r_w hr_w).map (localNormAt hw) ∧
        (u : New.LocField v) = z) :
    let σ_loc : New.LocField w_v →+* New.LocField w_v := New.locMap σ.toRingHom hw_fix
    let K'_v := locWildLevel v r' (localNormAt hw).range
      ((locUnitCong w_v r_w hr_w).map (localNormAt hw)) hU₂_unit hU₂_cong
    ∃ C_v : ℂ, C_v ≠ 0 ∧
      ∀ (M : ℕ), max r' r_w ≤ M →
      ∀ (γ : GL (Fin 2) (New.LocField v)) (δ : GL (Fin 2) (New.LocField w_v)),
        IsLocalNormAt hw σ_loc p δ γ →
        γ.val.trace ^ 2 ≠ 4 * γ.val.det →
        localTwistedOrbitalSum σ_loc (locTwistedCentralizer σ_loc δ)
          (locTwistedCompactModCenter σ_loc δ) (locK1 w_v r_w)
          (localDoubleCosetTestFn (ω_v.comp (localNormAt hw)) (locK1 w_v r_w)
            (TauCeti.diagGL ![x_L ^ M, 1])) δ =
        C_v * localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) K'_v
          (localDoubleCosetTestFn ω_v K'_v (TauCeti.diagGL ![x ^ M, 1])) γ := by
  intro σ_loc K'_v
  have hτ : ∀ z : New.LocField w_v, Valued.v (σ_loc z) = Valued.v z :=
    valued_locMap_sigma σ hw_fix
  have hτ_pow : σ_loc ^ p = 1 := locMap_sigma_pow_eq_one σ hσ_ord hw_fix
  have hxL : Valued.v x_L.val = WithZero.exp (-1) := by
    rw [← valued_localNormAt_eq hw hw_q x_L, hx_L]; exact hx
  have hU₂_H : (locUnitCong w_v r_w hr_w).map (localNormAt hw) ≤ (localNormAt hw).range :=
    Subgroup.map_le_range _ _
  have hω : ∀ u ∈ (locUnitCong w_v r_w hr_w).map (localNormAt hw), ω_v u = 1 := by
    rintro _ ⟨u, hu, rfl⟩; exact hω_ker u hu
  have hω' : ∀ u ∈ locUnitCong w_v r_w hr_w, (ω_v.comp (localNormAt hw)) u = 1 := hω_ker
  have hω'_τ : ∀ t t' : (New.LocField w_v)ˣ, t'.val = σ_loc t.val →
      (ω_v.comp (localNormAt hw)) t' = (ω_v.comp (localNormAt hw)) t := fun t t' ht ↦ by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply,
      localNormAt_sigma_eq hw hp hdeg σ hσ_ord hw_fix ht]
  obtain ⟨ϖ₀, hϖ₀, hϖ₀_lt⟩ := exists_sigma_fixed_valued_lt_one hw σ hw_fix
  have hcL : locWildTwistedCount σ_loc x_L (locK1 w_v r_w) ≠ 0 :=
    locWildTwistedCount_ne_zero σ_loc hτ hxL r_w hϖ₀ hϖ₀_lt
  have hcF : locWildSplitWeight v x K'_v ≠ 0 :=
    locWildSplitWeight_ne_zero hr' hx hU₂_unit hU₂_cong hU₂_H
  refine ⟨locWildTwistedCount σ_loc x_L (locK1 w_v r_w) / locWildSplitWeight v x K'_v,
    div_ne_zero hcL hcF, fun M hM γ δ hnorm _ ↦ ?_⟩
  have hMr' : r' ≤ M := (le_max_left _ _).trans hM
  have hMr : r_w ≤ M := (le_max_right _ _).trans hM
  have hM0 : 0 < M := lt_of_lt_of_le hr' hMr'
  by_cases hsplit : ∃ (y : GL (Fin 2) (New.LocField v)) (a b : (New.LocField v)ˣ),
      y⁻¹ * γ * y = TauCeti.diagGL ![a, b] ∧ Valued.v (a * b⁻¹ * x⁻¹ ^ M).val = 1 ∧
      a * b⁻¹ * x⁻¹ ^ M ∈ (localNormAt hw).range
  · obtain ⟨y, a, b, hy, hab, habH⟩ := hsplit
    obtain ⟨y', β₁, β₂, -, hb, hy', hβ⟩ := isLocalNormAt_twisted_diag_of_split hw hw_q hp hdeg σ
      hσ_ord hw_fix hx hx_L hM0 hnorm hy hab
    rw [wild_twisted_orbital_sum σ_loc hτ hp.pos hτ_pow hr_w hMr hxL hω' hω'_τ hy' hβ,
      wild_split_orbital_sum hr' hMr' hx hU₂_unit hU₂_cong hU₂_H hω rfl hy hab habH,
      MonoidHom.comp_apply, hb, ← mul_assoc, div_mul_cancel₀ _ hcF]
  · have hR : ∀ g : GL (Fin 2) (New.LocField v),
        localDoubleCosetTestFn ω_v K'_v (TauCeti.diagGL ![x ^ M, 1]) (g⁻¹ * γ * g) = 0 := by
      intro g
      by_contra hne
      exact hsplit (wild_split_of_testFn_ne_zero hr' hMr' hx hU₂_unit hU₂_cong hU₂_H hne)
    have hL : ∀ g : GL (Fin 2) (New.LocField w_v),
        localDoubleCosetTestFn (ω_v.comp (localNormAt hw)) (locK1 w_v r_w)
          (TauCeti.diagGL ![x_L ^ M, 1])
          (g⁻¹ * δ * Matrix.GeneralLinearGroup.map σ_loc g) = 0 := by
      intro g
      by_contra hne
      obtain ⟨y, β₁, β₂, hy, hβ⟩ :=
        wild_twisted_of_testFn_ne_zero σ_loc hτ hp.pos hτ_pow hr_w hMr hxL hne
      obtain ⟨y', h1, h2, h3⟩ := isLocalNormAt_split_of_twisted_diag hw hw_q hp hdeg σ hσ_ord
        hw_fix hx hx_L hM0 hnorm hy hβ
      exact hsplit ⟨y', _, _, h1, h2, h3⟩
    simp only [localTwistedOrbitalSum, localOrbitalSum, hR, hL, mul_zero, finsum_zero]

end WildMatching

end Lib.HilbertGalois.BaseChange
