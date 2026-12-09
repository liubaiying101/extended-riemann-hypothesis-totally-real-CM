module

public import Lib.HilbertGalois.BaseChange.BaseChangeDefs
import Lib.HilbertGalois.BaseChange.LocalTameHeckeIndex
import Lib.HilbertGalois.BaseChange.LocalTameLevelCosets
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Spherical-to-`U_u` stabilization at an auxiliary tame ramified place

Given a nonzero `GL₂(𝓞_u)`-spherical `T_u`-eigenform `f` with central character `ω`, produces a
nonzero `U_{u, x_u}`-eigenform with nonzero eigenvalue inside `span {f, R(diag(1, x_u)) f}`
(`x_u` an ARBITRARY uniformizer), at any level `K' ≤ K` whose `u`-component satisfies
`N(𝓞_u) ≤ K'_u ≤ Γ₀(u)`:
1. `exists_eigen_of_quadratic_relation`: the linear algebra (`X² - a X + c`, `c ≠ 0`);
2. `exists_spherical_to_heckeU_eigenform_of_conj`: the statement under the extra hypothesis
   `hK'_conj` (stability of `K'_u` under `g ↦ diag(x_u, 1)⁻¹ g diag(x_u, 1)` on `g 0 1 ∈ u 𝓞_u`);
3. `exists_spherical_to_heckeU_eigenform`: the statement for general `K'_u` (uses the general
   index lemma of `LocalTameHeckeIndex`).
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section TameHeckeLift

variable {F : Type} [Field F] [NumberField F]

/-- **Quadratic eigenvector lemma**: if `T f = a • f - f₁` and `T f₁ = c • f` with `f ≠ 0`,
`c ≠ 0`, then some `c₁ • f + c₂ • f₁ ≠ 0` is a `T`-eigenvector with nonzero eigenvalue `μ` (a root
of `X² - a X + c`, or `μ = a - ν` with `c₁ = 1`, `c₂ = 0` when `f₁ = ν • f`). -/
theorem exists_eigen_of_quadratic_relation {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T : E →ₗ[ℂ] E) {f f₁ : E} (hf : f ≠ 0) {a c : ℂ} (hc : c ≠ 0)
    (h₀ : T f = a • f - f₁) (h₁ : T f₁ = c • f) :
    ∃ c₁ c₂ μ : ℂ, μ ≠ 0 ∧ c₁ • f + c₂ • f₁ ≠ 0 ∧
      T (c₁ • f + c₂ • f₁) = μ • (c₁ • f + c₂ • f₁) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 - 4 * c) two_pos
  set μ : ℂ := (a + s) / 2
  have hquad : μ ^ 2 - a * μ + c = 0 := by
    have hs2 : s ^ 2 = a ^ 2 - 4 * c := hs
    dsimp only [μ]
    linear_combination (1 / 4 : ℂ) * hs2
  have hμ : μ ≠ 0 := by
    intro h0
    rw [h0] at hquad
    simp [hc] at hquad
  by_cases hlin : (-μ) • f + (1 : ℂ) • f₁ = 0
  · have hf₁ : f₁ = μ • f := by
      have h := congrArg (· + μ • f) hlin
      simpa [add_assoc, neg_smul, zero_add] using h
    refine ⟨1, 0, a - μ, ?_, ?_, ?_⟩
    · intro h0
      apply hc
      have hsub : a = μ := sub_eq_zero.mp h0
      rw [← hsub] at hquad
      linear_combination hquad
    · simpa using hf
    · simp only [one_smul, zero_smul, add_zero, h₀, hf₁, ← sub_smul]
  · refine ⟨-μ, 1, μ, hμ, hlin, ?_⟩
    have hcoeff : (-μ) * a + c = μ * (-μ) := by linear_combination hquad
    rw [map_add, map_smul, map_smul, h₀, h₁, smul_sub, smul_smul, smul_smul, smul_add, smul_smul,
      smul_smul, one_mul, mul_one, sub_eq_add_neg, ← neg_smul, neg_neg, add_assoc,
      add_comm _ (c • f), ← add_assoc, ← add_smul, hcoeff]

private lemma mem_formsChar_of_le [NumberField.IsTotallyReal F] {D : QuatAlg F} {k : ℕ}
    {K K' : Subgroup D.QuatAdelic} (hK'_le : K' ≤ K) {ω : (New.𝔸f F)ˣ →* ℂˣ}
    {f : DefiniteQuatFn D (QuatWeight.parallel k)} (hf : f ∈ DefiniteQuatFormsChar D k K ω) :
    f ∈ DefiniteQuatFormsChar D k K' ω :=
  ⟨⟨hf.1.1, hf.1.2.1, fun w hw g ↦ hf.1.2.2 w (hK'_le hw) g⟩, hf.2⟩

private lemma tameExplicitU_eigenform_aux [NumberField.IsTotallyReal F]
    (D : QuatAlg F) (k : ℕ) (u : New.FinPlace F)
    (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (K K' : Subgroup D.QuatAdelic) (hK'_le : K' ≤ K)
    (hK_max : IsMaximalCompactAt D K u φ_u)
    (K'_u : Subgroup (GL (Fin 2) (New.LocField u)))
    (hK'_lev : IsLocalLevelAt D K' u φ_u K'_u)
    (hK'_gamma0 : K'_u ≤ locGamma0 u 1)
    (ω : (New.𝔸f F)ˣ →* ℂˣ)
    (x_u : (New.LocField u)ˣ) (hx_u : Valued.v x_u.val = WithZero.exp (-1))
    (f : DefiniteQuatFn D (QuatWeight.parallel k))
    (hf_mem : f ∈ DefiniteQuatFormsChar D k K ω) (hf_ne : f ≠ 0)
    (a_T : ℂ) (hT : quatHeckeT D u φ_u K f = a_T • f) :
    ∃ (c₁ c₂ μ : ℂ), μ ≠ 0 ∧
      let f' : DefiniteQuatFn D (QuatWeight.parallel k) :=
        c₁ • f + c₂ • quatRightTranslate (D.diagAtPlace u φ_u 1 x_u) f
      f' ≠ 0 ∧
      f' ∈ DefiniteQuatFormsChar D k K' ω ∧
      tameExplicitU D u φ_u x_u f' = μ • f' := by
  set f₁ : DefiniteQuatFn D (QuatWeight.parallel k) :=
    quatRightTranslate (D.diagAtPlace u φ_u 1 x_u) f
  have hf_K' : f ∈ DefiniteQuatFormsChar D k K' ω := mem_formsChar_of_le hK'_le hf_mem
  have hf₁_K' : f₁ ∈ DefiniteQuatFormsChar D k K' ω :=
    rightTranslate_diag_mem_formsChar hK'_le hK_max hK'_lev hK'_gamma0 hx_u hf_mem
  have h₀ : tameExplicitU D u φ_u x_u f = a_T • f - f₁ := by
    have hadd := quatHeckeT_eq_tameExplicitU_add hK_max hx_u hf_mem.1.2.2
    rw [hT] at hadd
    exact eq_sub_of_add_eq hadd.symm
  have h₁ : tameExplicitU D u φ_u x_u f₁ =
      ((Nat.card (New.ResField u) : ℂ) * (ω (New.locIdele u x_u) : ℂ)) • f :=
    tameExplicitU_rightTranslate_diag hK_max x_u hf_mem.1.2.2 ω hf_mem.2
  have hc : (Nat.card (New.ResField u) : ℂ) * (ω (New.locIdele u x_u) : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Units.ne_zero _)
  obtain ⟨c₁, c₂, μ, hμ, hf'_ne, hU'⟩ :=
    exists_eigen_of_quadratic_relation (tameExplicitU D u φ_u x_u) hf_ne hc h₀ h₁
  refine ⟨c₁, c₂, μ, hμ, hf'_ne, ?_, hU'⟩
  exact Submodule.add_mem _ (Submodule.smul_mem _ c₁ hf_K') (Submodule.smul_mem _ c₂ hf₁_K')

/-- **Spherical-to-`U_u` stabilization, conjugation-stable level**: the statement of
`exists_spherical_to_heckeU_eigenform` under the extra hypothesis `hK'_conj` (satisfied by
`locGamma0 u 1`, `locK1 u 1`, `locWildLevel u 1 H U₂ _ _`), for which `U_{u, x_u}` at level `K'`
is `tameExplicitU`. -/
theorem exists_spherical_to_heckeU_eigenform_of_conj [NumberField.IsTotallyReal F]
    (D : QuatAlg F) (k : ℕ) (u : New.FinPlace F)
    (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (K K' : Subgroup D.QuatAdelic) (hK'_le : K' ≤ K)
    (hK_max : IsMaximalCompactAt D K u φ_u)
    (K'_u : Subgroup (GL (Fin 2) (New.LocField u)))
    (hK'_lev : IsLocalLevelAt D K' u φ_u K'_u)
    (hK'_gamma0 : K'_u ≤ locGamma0 u 1)
    (hK'_unip : ∀ g : GL (Fin 2) (New.LocField u),
      g.val 0 0 = 1 → g.val 1 0 = 0 → g.val 1 1 = 1 → Valued.v (g.val 0 1) ≤ 1 → g ∈ K'_u)
    (ω : (New.𝔸f F)ˣ →* ℂˣ) (hω_unram : localUnitChar ω u = 1)
    (x_u : (New.LocField u)ˣ) (hx_u : Valued.v x_u.val = WithZero.exp (-1))
    (hK'_conj : ∀ g ∈ K'_u, Valued.v (g.val 0 1) ≤ WithZero.exp (-1) →
      (TauCeti.diagGL ![x_u, 1])⁻¹ * g * TauCeti.diagGL ![x_u, 1] ∈ K'_u)
    (f : DefiniteQuatFn D (QuatWeight.parallel k))
    (hf_mem : f ∈ DefiniteQuatFormsChar D k K ω) (hf_ne : f ≠ 0)
    (a_T : ℂ) (hT : quatHeckeT D u φ_u K f = a_T • f) :
    ∃ (c₁ c₂ lam_u : ℂ), lam_u ≠ 0 ∧
      let f' : DefiniteQuatFn D (QuatWeight.parallel k) :=
        c₁ • f + c₂ • quatRightTranslate (D.diagAtPlace u φ_u 1 x_u) f
      f' ≠ 0 ∧
      f' ∈ DefiniteQuatFormsChar D k K' ω ∧
      quatHeckeOp (D.diagAtPlace u φ_u x_u 1) K' f' = lam_u • f' := by
  let _ := hω_unram
  obtain ⟨c₁, c₂, μ, hμ, hf'_ne, hf'_mem, hU'⟩ :=
    tameExplicitU_eigenform_aux D k u φ_u K K' hK'_le hK_max K'_u hK'_lev hK'_gamma0 ω x_u hx_u
      f hf_mem hf_ne a_T hT
  refine ⟨c₁, c₂, μ, hμ, hf'_ne, hf'_mem, ?_⟩
  rw [quatHeckeOp_eq_tameExplicitU hK'_lev hK'_gamma0 hK'_unip hx_u hK'_conj hf'_mem.1.2.2, hU']

/-- **Spherical-to-`U_u` stabilization at an auxiliary tame ramified place `u`**: given a nonzero
`GL₂(𝓞_u)`-spherical `T_u`-eigenform `f`, constructs a nonzero `K'`-invariant `U_{u, x_u}`-eigenform
`f' = c₁ • f + c₂ • R(diag(1, x_u)) f` with nonzero eigenvalue `λ_u ≠ 0` (roots of
`X² - a_T X + u.q * ω(x_u)`). -/
theorem exists_spherical_to_heckeU_eigenform [NumberField.IsTotallyReal F]
    (D : QuatAlg F) (k : ℕ) (u : New.FinPlace F)
    (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (K K' : Subgroup D.QuatAdelic) (hK'_le : K' ≤ K)
    (hK_max : IsMaximalCompactAt D K u φ_u)
    (K'_u : Subgroup (GL (Fin 2) (New.LocField u)))
    (hK'_lev : IsLocalLevelAt D K' u φ_u K'_u)
    (hK'_gamma0 : K'_u ≤ locGamma0 u 1)
    (hK'_unip : ∀ g : GL (Fin 2) (New.LocField u),
      g.val 0 0 = 1 → g.val 1 0 = 0 → g.val 1 1 = 1 → Valued.v (g.val 0 1) ≤ 1 → g ∈ K'_u)
    (ω : (New.𝔸f F)ˣ →* ℂˣ) (hω_unram : localUnitChar ω u = 1)
    (x_u : (New.LocField u)ˣ) (hx_u : Valued.v x_u.val = WithZero.exp (-1))
    (f : DefiniteQuatFn D (QuatWeight.parallel k))
    (hf_mem : f ∈ DefiniteQuatFormsChar D k K ω) (hf_ne : f ≠ 0)
    (a_T : ℂ) (hT : quatHeckeT D u φ_u K f = a_T • f) :
    ∃ (c₁ c₂ lam_u : ℂ), lam_u ≠ 0 ∧
      let f' : DefiniteQuatFn D (QuatWeight.parallel k) :=
        c₁ • f + c₂ • quatRightTranslate (D.diagAtPlace u φ_u 1 x_u) f
      f' ≠ 0 ∧
      f' ∈ DefiniteQuatFormsChar D k K' ω ∧
      quatHeckeOp (D.diagAtPlace u φ_u x_u 1) K' f' = lam_u • f' := by
  let _ := hω_unram
  obtain ⟨m, hm, hOp⟩ :=
    exists_quatHeckeOp_eq_smul_tameExplicitU (D := D) (φ_u := φ_u)
      (V := QuatWeightSpace F (QuatWeight.parallel k)) hK'_lev hK'_gamma0 hK'_unip hx_u
  obtain ⟨c₁, c₂, μ, hμ, hf'_ne, hf'_mem, hU'⟩ :=
    tameExplicitU_eigenform_aux D k u φ_u K K' hK'_le hK_max K'_u hK'_lev hK'_gamma0 ω x_u hx_u
      f hf_mem hf_ne a_T hT
  refine ⟨c₁, c₂, (m : ℂ) * μ, mul_ne_zero (Nat.cast_ne_zero.mpr hm) hμ, hf'_ne, hf'_mem, ?_⟩
  have hf'_gamma0 : ∀ κ ∈ locGamma0 u 1, ∀ g : D.QuatAdelic,
      (c₁ • f + c₂ • quatRightTranslate (D.diagAtPlace u φ_u 1 x_u) f)
        (g * quatLocEmb D u φ_u κ) =
      (c₁ • f + c₂ • quatRightTranslate (D.diagAtPlace u φ_u 1 x_u) f) g := by
    intro κ hκ g
    have hf_κ : f (g * quatLocEmb D u φ_u κ) = f g :=
      hf_mem.1.2.2 _ (quatLocEmb_mem_of_isMaximalCompactAt hK_max (locGamma0_le_locMaxCompact u 1 hκ)) g
    have hf₁_κ := rightTranslate_diag_gamma0_invariant hK_max hx_u hf_mem.1.2.2 hκ g
    simp [hf_κ, hf₁_κ]
  rw [hOp _ hf'_mem.1.2.2 hf'_gamma0, hU', smul_smul]

end TameHeckeLift

end Lib.HilbertGalois.BaseChange
