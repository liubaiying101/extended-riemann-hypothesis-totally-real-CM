module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalTameHensel
import Lib.HilbertGalois.BaseChange.LocalTameNorm
import Lib.HilbertGalois.BaseChange.LocalWildMatching

/-!
# Auxiliary tame ramified local matching

Resolves the auxiliary tame ramified place matching for ALL primes `p` (including `p = 2`) by
using `locWildLevel u 1` and `diag(x_u^M, 1)` (`M ≥ 1`), reducing to
`LocalWildMatching.wild_local_orbital_matching` with `r' = r_w = 1`:
1. `tame_norm_unit`: `N(1 + w 𝓞_w) ⊆ 𝓞_uˣ` at a totally ramified place;
2. `tame_norm_cong`: tame Hensel, `1 + u 𝓞_u ⊆ N(1 + w 𝓞_w)` when `u ∤ p`;
3. `tame_ramified_local_matching`: exact matching `TO_δ(Φ_{w, M}) = C_u * O_γ(φ_{u, M})` for all
   `M ≥ 1`.

The spherical-to-`U_u` stabilization `exists_spherical_to_heckeU_eigenform` lives in
`LocalTameHeckeLift`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section TameMatching

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

/-- At a place `w` above `u` with `w.q = u.q`, norms of principal units of `L_w` are units of
`F_u`. -/
theorem tame_norm_unit {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) (hw_q : w.q = u.q) :
    ∀ z ∈ (locUnitCong w 1 one_pos).map (localNormAt hw), Valued.v (z : New.LocField u) = 1 := by
  rintro _ ⟨y, hy, rfl⟩
  have hlt : WithZero.exp (-(1 : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
  have hy1 : Valued.v y.val = 1 := by
    have h : y.val = 1 + (y.val - 1) := by ring
    rw [h, Valuation.map_add_eq_of_lt_left Valued.v (by simpa using hy.trans_lt hlt), map_one]
  rw [val_localNormAt_eq hw hw_q y, hy1]

/-- **Tame Hensel for norms**: if `u ∤ p` and `σ` of order `p = [L : F]` fixes `w` above `u`, then
every `z ∈ 1 + u 𝓞_u` is the norm of an element of `1 + w 𝓞_w` (namely of a `p`-th root of `z` in
`1 + u 𝓞_u`). -/
theorem tame_norm_cong {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hu_tame : (p : 𝓞 F) ∉ u.asIdeal)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) (hw_fix : New.FinPlace.comap σ.toRingHom w = w) :
    ∀ z : New.LocField u, Valued.v (z - 1) ≤ WithZero.exp (-1) →
      ∃ a : (New.LocField u)ˣ, a ∈ (locUnitCong w 1 one_pos).map (localNormAt hw) ∧
        (a : New.LocField u) = z := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := exists_pow_eq_of_val_sub_one_le hu_tame hz
  have hlt : WithZero.exp (-1 : ℤ) < (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
  have hy_val : Valued.v y = 1 := by
    have h : y = 1 + (y - 1) := by ring
    rw [h, Valuation.map_add_eq_of_lt_left Valued.v (by simpa using hy.trans_lt hlt), map_one]
  have hy_ne : y ≠ 0 := fun h ↦ by simp [h] at hy_val
  let yu : (New.LocField u)ˣ := Units.mk0 y hy_ne
  let ι : New.LocField u →+* New.LocField w := New.locMap (algebraMap F L) hw
  let yw : (New.LocField w)ˣ := Units.map ι.toMonoidHom yu
  have hyw_mem : yw ∈ locUnitCong w 1 one_pos := by
    change Valued.v (yw.val - 1) ≤ WithZero.exp (-((1 : ℕ) : ℤ))
    obtain ⟨e, he, hpow⟩ := New.exists_v_locMap_eq_pow (algebraMap F L) hw
    have hsub : yw.val - 1 = ι (y - 1) := by simp [yw, yu, map_sub]
    rw [hsub, hpow]
    have hp1 : Valued.v (y - 1) ^ e ≤ Valued.v (y - 1) := by
      simpa using pow_le_pow_right_of_le_one' (hy.trans hlt.le) (Nat.one_le_iff_ne_zero.mpr he)
    simpa using hp1.trans hy
  refine ⟨localNormAt hw yw, Subgroup.mem_map_of_mem _ hyw_mem, ?_⟩
  rw [localNormAt_locMap_eq_pow hw hp hdeg σ hσ_ord hw_fix yu]
  simp [yu]

/-- **Auxiliary tame ramified local orbital matching (valid for ALL primes `p`, including
`p = 2`)**: at `u ∉ S` tamely totally ramified in `L / F` (`u ∤ p`, `w.q = u.q`),
`1 + u 𝓞_u ⊆ N(1 + w 𝓞_w)` by Hensel's lemma, and
`LocalWildMatching.wild_local_orbital_matching` with `r' = r_w = 1` matches `locK1 w 1`
(`diag(ϖ_w^M, 1)`) with `locWildLevel u 1` (`diag(x_u^M, 1)`) for ALL `M ≥ 1`. -/
theorem tame_ramified_local_matching {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) (hw_q : w.q = u.q)
    {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hu_tame : (p : 𝓞 F) ∉ u.asIdeal)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    (ω_u : (New.LocField u)ˣ →* ℂˣ)
    (hω_unram : ∀ z : (New.LocField u)ˣ, Valued.v z.val = 1 → ω_u z = 1) :
    let σ_loc : New.LocField w →+* New.LocField w := New.locMap σ.toRingHom hw_fix
    let x_u : (New.LocField u)ˣ := localNormAt hw (New.uniformizer w)
    let U₂ : Subgroup (New.LocField u)ˣ := (locUnitCong w 1 one_pos).map (localNormAt hw)
    ∃ (hU₂_unit : ∀ z ∈ U₂, Valued.v (z : New.LocField u) = 1)
      (hU₂_cong : ∀ z : New.LocField u, Valued.v (z - 1) ≤ WithZero.exp (-1) →
        ∃ a : (New.LocField u)ˣ, a ∈ U₂ ∧ (a : New.LocField u) = z)
      (C_u : ℂ),
      Valued.v x_u.val = WithZero.exp (-1) ∧
      C_u ≠ 0 ∧
      let K'_u := locWildLevel u 1 (localNormAt hw).range U₂ hU₂_unit hU₂_cong
      ∀ (M : ℕ), 1 ≤ M →
      ∀ (γ : GL (Fin 2) (New.LocField u)) (δ : GL (Fin 2) (New.LocField w)),
        IsLocalNormAt hw σ_loc p δ γ →
        γ.val.trace ^ 2 ≠ 4 * γ.val.det →
        localTwistedOrbitalSum σ_loc (locTwistedCentralizer σ_loc δ)
          (locTwistedCompactModCenter σ_loc δ) (locK1 w 1)
          (localDoubleCosetTestFn (ω_u.comp (localNormAt hw)) (locK1 w 1)
            (TauCeti.diagGL ![New.uniformizer w ^ M, 1])) δ =
        C_u * localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) K'_u
          (localDoubleCosetTestFn ω_u K'_u (TauCeti.diagGL ![x_u ^ M, 1])) γ := by
  intro σ_loc x_u U₂
  have hU₂_unit := tame_norm_unit hw hw_q
  have hU₂_cong := tame_norm_cong hw hp hdeg hu_tame σ hσ_ord hw_fix
  have hx : Valued.v x_u.val = WithZero.exp (-1) :=
    (val_localNormAt_eq hw hw_q (New.uniformizer w)).trans (New.v_uniformizer w)
  have hω_ker : ∀ z ∈ locUnitCong w 1 one_pos, ω_u (localNormAt hw z) = 1 := fun z hz ↦
    hω_unram _ (hU₂_unit _ (Subgroup.mem_map_of_mem _ hz))
  obtain ⟨C_u, hC_u, hmatch⟩ := wild_local_orbital_matching hw hw_q hp hdeg σ hσ_ord hw_fix
    hx (x_L := New.uniformizer w) rfl one_pos one_pos hω_ker hU₂_unit hU₂_cong
  exact ⟨hU₂_unit, hU₂_cong, C_u, hx, hC_u, fun M hM γ δ hδγ hreg ↦
    hmatch M (by simpa using hM) γ δ hδγ hreg⟩

end TameMatching

end Lib.HilbertGalois.BaseChange
