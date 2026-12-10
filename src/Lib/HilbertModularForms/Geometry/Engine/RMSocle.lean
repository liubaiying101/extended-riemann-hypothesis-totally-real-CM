module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.NumberField.Basic
import Lib.HilbertModularForms.Geometry.Engine.RMSqZeroTwoNsmul
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open CartesianMonoidalCategory Complex IsLocalRing New.ThetaTori New.Variety.ThetaNull

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

omit [NumberField F] [IsTotallyReal F] [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] in
lemma exists_socle_of_finiteLocal
    {k B : Type} [Field k] [CommRing B] [IsLocalRing B] [Algebra k B] [FiniteDimensional k B]
    (π_B : B →ₐ[k] k) (hd1 : ¬ Module.finrank k B ≤ 1) :
    ∃ a : B, a ≠ 0 ∧ a ∈ IsLocalRing.maximalIdeal B ∧
      ∀ m ∈ IsLocalRing.maximalIdeal B, m * a = 0 := by
  classical
  have hker_π : RingHom.ker π_B.toRingHom = IsLocalRing.maximalIdeal B :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective π_B.toRingHom
      fun x ↦ ⟨algebraMap k B x, by simp⟩)
  have h_dim_pos : 0 < Module.finrank k (LinearMap.ker π_B.toLinearMap) := by
    have hdim := LinearMap.finrank_range_add_finrank_ker π_B.toLinearMap
    have hrange : LinearMap.range π_B.toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr fun x ↦ ⟨algebraMap k B x, by simp⟩
    rw [hrange, finrank_top, Module.finrank_self] at hdim
    omega
  have hmax_ne_bot : IsLocalRing.maximalIdeal B ≠ ⊥ := by
    intro hbot
    have : LinearMap.ker π_B.toLinearMap = ⊥ := by
      ext x
      change π_B x = 0 ↔ x = 0
      rw [← RingHom.mem_ker]; exact (hker_π ▸ hbot ▸ Ideal.mem_bot : x ∈ RingHom.ker π_B.toRingHom ↔ x = 0)
    rw [this, finrank_bot] at h_dim_pos
    omega
  have hmax_nilp : ∃ N : ℕ, IsLocalRing.maximalIdeal B ^ N = ⊥ :=
    finiteLocal_maximalIdeal_pow_eq_bot π_B
  let M := Nat.find hmax_nilp
  have hM_spec : IsLocalRing.maximalIdeal B ^ M = ⊥ := Nat.find_spec hmax_nilp
  have hM_ge2 : 2 ≤ M := by
    by_contra hlt
    interval_cases M
    · have : (1 : B) ∈ (⊥ : Ideal B) := hM_spec ▸ (by simp)
      exact one_ne_zero (Ideal.mem_bot.mp this)
    · exact hmax_ne_bot (pow_one (IsLocalRing.maximalIdeal B) ▸ hM_spec)
  let s := M - 1
  have hs_ne : IsLocalRing.maximalIdeal B ^ s ≠ ⊥ := Nat.find_min hmax_nilp (by omega)
  have hs1 : IsLocalRing.maximalIdeal B ^ (s + 1) = ⊥ := by
    rw [show s + 1 = M by omega]; exact hM_spec
  obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs_ne
  refine ⟨a, ha_ne, Ideal.pow_le_self (by omega : s ≠ 0) ha_mem, fun m hm ↦ ?_⟩
  rw [← Ideal.mem_bot, ← hs1, pow_succ']
  exact Ideal.mul_mem_mul hm ha_mem


end Lib.HilbertModularForms.Geometry.Engine
