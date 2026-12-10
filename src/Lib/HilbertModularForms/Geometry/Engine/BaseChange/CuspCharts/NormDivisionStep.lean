module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormFiltration
public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0Lat
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Inner Norm-Division Step for `FormalRingQ0Lat` (`M2a`)

Establishes the inner division step of the Norm-Division / Weierstrass Finite-Generation Theorem:
1. `orbitSumLat`: `U`-orbit indicator series `θ_{[ν₀]} ∈ FormalRingQ0Lat`.
2. `NormDivisionSystem`: packages a finite family `y : Fin K → FormalRingQ0Lat` whose minimum-norm
   `U`-orbits `[μ j]` carry unit coefficients, have uniform multiplicative gap `r_gap > 1`, and
   form a torus `ε`-net matching `exists_norm_domination_params`.
3. `normDivision_inner`: proves there exists `B₀ ≥ 1` such that every `f ∈ FormalRingQ0Lat`
   vanishing on `{posNormInt < B₀}` can be written as `f = ∑ j, g j * y j` with
   `g j ∈ FormalRingQ0Lat`.
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section OrbitHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma smulUnit_mul {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {u v : (𝓞 F)ˣ} (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (hv : v ∈ NumberField.totallyPositiveIntegerUnits (K := F)) (ν : PosSupport M_hi) :
    PosSupport.smulUnit u hu (PosSupport.smulUnit v hv ν) =
      PosSupport.smulUnit (u * v) (mul_mem hu hv) ν :=
  Subtype.ext (by
    change ((u : 𝓞 F) : F) * (((v : 𝓞 F) : F) * ν.1) = ((((u * v : (𝓞 F)ˣ) : 𝓞 F) : F)) * ν.1
    rw [Units.val_mul]; push_cast; ring)

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma smulUnit_one {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (ν : PosSupport M_hi) :
    PosSupport.smulUnit 1 (one_mem _) ν = ν :=
  Subtype.ext (by simp [PosSupport.smulUnit])

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma smulUnit_inv_smulUnit {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {u : (𝓞 F)ˣ} (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) (ν : PosSupport M_hi) :
    PosSupport.smulUnit u⁻¹ (inv_mem hu) (PosSupport.smulUnit u hu ν) = ν :=
  Subtype.ext (by
    change (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * (((u : 𝓞 F) : F) * ν.1) = ν.1
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul])

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma smulUnit_smulUnit_inv {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {u : (𝓞 F)ˣ} (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) (ν : PosSupport M_hi) :
    PosSupport.smulUnit u hu (PosSupport.smulUnit u⁻¹ (inv_mem hu) ν) = ν :=
  Subtype.ext (by
    change ((u : 𝓞 F) : F) * ((((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ν.1) = ν.1
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul])

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma smulUnit_eq_self_iff_eq_one {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {u : (𝓞 F)ˣ} (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    {ν : PosSupport M_hi} (hν : ν ≠ PosSupport.zero M_hi) :
    PosSupport.smulUnit u hu ν = ν ↔ u = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact smulUnit_one ν⟩
  have hval : ((u : 𝓞 F) : F) * ν.1 = ν.1 := congrArg Subtype.val h
  have hν0 : ν.1 ≠ 0 := fun h0 ↦ hν (Subtype.ext h0)
  have hu1F : ((u : 𝓞 F) : F) = 1 := mul_right_cancel₀ hν0 (by simpa using hval)
  exact Units.ext (NumberField.RingOfIntegers.ext hu1F)

omit [NumberField.IsTotallyReal F] in
lemma smulUnit_add {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {u : (𝓞 F)ˣ} (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (a b : PosSupport M_hi) :
    PosSupport.smulUnit u hu (PosSupport.add a b) =
      PosSupport.add (PosSupport.smulUnit u hu a) (PosSupport.smulUnit u hu b) :=
  Subtype.ext (by change ((u : 𝓞 F) : F) * (a.1 + b.1) = _; rw [mul_add]; rfl)

lemma coeff_smulUnit_eq {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} {O : Type*} [CommRing O]
    (f : FormalRingQ0Lat L M_hi hL_hi U hU hUL O) (u : U) (ν : PosSupport M_hi) :
    f.1.1.coeff (PosSupport.smulUnit u.1 (hU u.2) ν) = f.1.1.coeff ν := by
  have h := congrArg (fun g : FormalQSeries F M_hi O ↦ g.coeff (PosSupport.smulUnit u.1 (hU u.2) ν))
    (f.1.2 u)
  change f.1.1.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2))
    (PosSupport.smulUnit u.1 (hU u.2) ν)) = f.1.1.coeff (PosSupport.smulUnit u.1 (hU u.2) ν) at h
  rw [smulUnit_inv_smulUnit] at h
  exact h.symm

/-- `U`-orbit indicator formal series `θ_{[ν₀]} ∈ FormalRingQ0Lat`. -/
def orbitSumLat {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} (O : Type*) [CommRing O]
    (ν₀ : PosSupport M_hi) (hν₀L : ν₀.1 ∈ L) :
    FormalRingQ0Lat L M_hi hL_hi U hU hUL O := by
  classical
  refine ⟨⟨⟨fun ν ↦ if ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) ν₀ = ν then (1 : O) else 0⟩,
    fun u ↦ ?_⟩, fun ν hν ↦ ?_⟩
  · ext ν
    change (if ∃ v : U, PosSupport.smulUnit v.1 (hU v.2) ν₀ =
        PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) ν then (1 : O) else 0) =
      if ∃ v : U, PosSupport.smulUnit v.1 (hU v.2) ν₀ = ν then 1 else 0
    have hiff : (∃ v : U, PosSupport.smulUnit v.1 (hU v.2) ν₀ =
        PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) ν) ↔
        (∃ v : U, PosSupport.smulUnit v.1 (hU v.2) ν₀ = ν) := by
      constructor
      · rintro ⟨v, hv⟩
        refine ⟨u * v, ?_⟩
        exact (smulUnit_mul (hU u.2) (hU v.2) ν₀).symm.trans (by rw [hv, smulUnit_smulUnit_inv])
      · rintro ⟨v, hv⟩
        refine ⟨u⁻¹ * v, ?_⟩
        exact (smulUnit_mul (inv_mem (hU u.2)) (hU v.2) ν₀).symm.trans (by rw [hv])
    simp only [hiff]
  · change (if ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) ν₀ = ν then (1 : O) else 0) = 0
    split_ifs with h
    · exfalso; rcases h with ⟨u, rfl⟩; exact hν (hUL u.1 u.2 ν₀.1 hν₀L)
    · rfl

lemma coeff_orbitSumLat {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} {O : Type*} [CommRing O]
    (ν₀ : PosSupport M_hi) (hν₀L : ν₀.1 ∈ L) (ν : PosSupport M_hi) :
    (orbitSumLat O (L := L) (M_hi := M_hi) (hL_hi := hL_hi) (U := U) (hU := hU) (hUL := hUL)
      ν₀ hν₀L).1.1.coeff ν =
      if ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) ν₀ = ν then (1 : O) else 0 := by
  classical
  rfl

end OrbitHelpers

section NormDivisionInner

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- A finite family `y : Fin K → FormalRingQ0Lat` satisfying the hypotheses of the
Norm-Division / Weierstrass Finite-Generation Theorem. -/
structure NormDivisionSystem
    (L : Submodule ℤ F) (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L)
    (O : Type*) [CommRing O] (K : ℕ) where
  y : Fin K → FormalRingQ0Lat L M_hi hL_hi U hU hUL O
  μ : Fin K → PosSupport M_hi
  r_gap : ℝ
  hr_gap : 1 < r_gap
  hμ_ne : ∀ j, μ j ≠ PosSupport.zero M_hi
  hμ_L : ∀ j, (μ j).1 ∈ L
  hy_unit : ∀ j, IsUnit ((y j).1.1.coeff (μ j))
  hy_support : ∀ j (ν_y : PosSupport M_hi), (y j).1.1.coeff ν_y ≠ 0 →
    (∃ u : U, PosSupport.smulUnit u.1 (hU u.2) (μ j) = ν_y) ∨
      r_gap * posNormReal (μ j) ≤ posNormReal ν_y
  ε : ℝ
  t₀ : ℝ
  hε_pos : 0 < ε
  hε_lt : ε < 1 / 2
  ht₀_pos : 0 < t₀
  ht₀_half : (1 + ε) * t₀ ≤ 1 / 2
  hdom : ∀ j (ν : PosSupport M_hi), ν ≠ PosSupport.zero M_hi →
    let t := (posNormReal (μ j) / posNormReal ν) ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))
    t ≤ t₀ →
    (∀ w : InfinitePlace F, (1 - ε) * t ≤ realEmb w (μ j).1 / realEmb w ν.1 ∧
      realEmb w (μ j).1 / realEmb w ν.1 ≤ (1 + ε) * t) →
    ∃ ν' : PosSupport M_hi, ν'.1 = ν.1 - (μ j).1 ∧ ν' ≠ PosSupport.zero M_hi ∧
      (1 / 2 : ℝ) ^ Fintype.card (InfinitePlace F) * posNormReal ν ≤ posNormReal ν' ∧
      posNormInt M_hi ν' < posNormInt M_hi ν ∧
      ∀ (ν_y : PosSupport M_hi), ν_y ≠ PosSupport.zero M_hi →
        ((∃ u : U, PosSupport.smulUnit u.1 (hU u.2) (μ j) = ν_y ∧ ν_y ≠ μ j) ∨
          r_gap * posNormReal (μ j) ≤ posNormReal ν_y) →
        posNormInt M_hi ν < posNormInt M_hi (PosSupport.add ν' ν_y)
  hcover : ∀ (ν : PosSupport M_hi), ν ≠ PosSupport.zero M_hi →
    ∃ (j : Fin K) (u : U),
      let ν' := PosSupport.smulUnit u.1 (hU u.2) ν
      let t := (posNormReal (μ j) / posNormReal ν') ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))
      ∀ w : InfinitePlace F, (1 - ε) * t ≤ realEmb w (μ j).1 / realEmb w ν'.1 ∧
        realEmb w (μ j).1 / realEmb w ν'.1 ≤ (1 + ε) * t

lemma NormDivisionSystem.coeff_zero_eq_zero
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} {O : Type*} [CommRing O] {K : ℕ}
    (S : NormDivisionSystem L M_hi hL_hi U hU hUL O K) (j : Fin K) :
    (S.y j).1.1.coeff (PosSupport.zero M_hi) = 0 := by
  by_contra hne
  rcases S.hy_support j (PosSupport.zero M_hi) hne with ⟨u, hu⟩ | hgap
  · exact S.hμ_ne j (by
      have h1 := congrArg (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2))) hu
      rw [smulUnit_inv_smulUnit] at h1
      exact h1.trans (Subtype.ext (by simp [PosSupport.smulUnit, PosSupport.zero])))
  · rw [posNormReal_zero] at hgap
    have hpos : 0 < S.r_gap * posNormReal (S.μ j) :=
      mul_pos (by linarith [S.hr_gap]) (posNormReal_pos (S.hμ_ne j))
    linarith

/-- **Decoupling Lemma:** When `ν' = ν - μ j` comes from `S.hdom`, the product
`θ_{[ν']} * y j` vanishes on `{posNormInt ≤ posNormInt ν} \ (U · ν)` and equals
`(y j).coeff (μ j)` on `U · ν`. -/
lemma NormDivisionSystem.coeff_orbitSumLat_mul_y
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} {O : Type*} [CommRing O] {K : ℕ}
    (S : NormDivisionSystem L M_hi hL_hi U hU hUL O K) (j : Fin K)
    {ν ν' : PosSupport M_hi} (hν : ν ≠ PosSupport.zero M_hi) (hν'L : ν'.1 ∈ L)
    (hdiff : ν'.1 = ν.1 - (S.μ j).1)
    (hstrict : ∀ (ν_y : PosSupport M_hi), ν_y ≠ PosSupport.zero M_hi →
      ((∃ u : U, PosSupport.smulUnit u.1 (hU u.2) (S.μ j) = ν_y ∧ ν_y ≠ S.μ j) ∨
        S.r_gap * posNormReal (S.μ j) ≤ posNormReal ν_y) →
      posNormInt M_hi ν < posNormInt M_hi (PosSupport.add ν' ν_y))
    (lam : PosSupport M_hi) (hlam : posNormInt M_hi lam ≤ posNormInt M_hi ν) :
    ((orbitSumLat O (L := L) (M_hi := M_hi) (hL_hi := hL_hi) (U := U) (hU := hU) (hUL := hUL)
        ν' hν'L) * S.y j).1.1.coeff lam =
      if ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) ν = lam then (S.y j).1.1.coeff (S.μ j) else 0 := by
  classical
  have hadd_eq : PosSupport.add ν' (S.μ j) = ν :=
    Subtype.ext (by change ν'.1 + (S.μ j).1 = ν.1; rw [hdiff, sub_add_cancel])
  -- Helper: any nonzero summand `p = (p₁, p₂) ∈ posPairs M_hi lam` forces `p₁ = u • ν'`, `p₂ = u • μ j`, `lam = u • ν`.
  have hterm_eq (p : PosSupport M_hi × PosSupport M_hi) (hp : p ∈ posPairs M_hi lam)
      (h1 : ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) ν' = p.1)
      (h2 : (S.y j).1.1.coeff p.2 ≠ 0) :
      ∃ u : U, p = (PosSupport.smulUnit u.1 (hU u.2) ν', PosSupport.smulUnit u.1 (hU u.2) (S.μ j)) ∧
        PosSupport.smulUnit u.1 (hU u.2) ν = lam := by
    obtain ⟨u, hu⟩ := h1
    let ν_y := PosSupport.smulUnit (u⁻¹ : U).1 (hU (u⁻¹ : U).2) p.2
    have hνy_coeff : (S.y j).1.1.coeff ν_y ≠ 0 := by
      rwa [coeff_smulUnit_eq (S.y j) u⁻¹ p.2]
    have hνy_ne0 : ν_y ≠ PosSupport.zero M_hi := fun h0 ↦ hνy_coeff (h0 ▸ S.coeff_zero_eq_zero j)
    have hsum_rot : PosSupport.add ν' ν_y = PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) lam := by
      apply Subtype.ext
      have hp_sum : p.1.1 + p.2.1 = lam.1 := FormalQSeries.mem_posPairs.mp hp
      have h1' : (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) p.1).1 = ν'.1 := by
        rw [← hu, smulUnit_inv_smulUnit]
      calc (PosSupport.add ν' ν_y).1 = ν'.1 + ν_y.1 := rfl
        _ = (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) p.1).1 +
            (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) p.2).1 := by rw [h1']; rfl
        _ = (((u.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * (p.1.1 + p.2.1) := by
            simp [PosSupport.smulUnit, mul_add]
        _ = (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) lam).1 := by rw [hp_sum]; rfl
    have hνy_eq : ν_y = S.μ j := by
      by_contra hne
      have hlt : posNormInt M_hi ν < posNormInt M_hi (PosSupport.add ν' ν_y) := by
        rcases S.hy_support j ν_y hνy_coeff with ⟨v, hv⟩ | hgap
        · exact hstrict ν_y hνy_ne0 (Or.inl ⟨v, hv, hne⟩)
        · exact hstrict ν_y hνy_ne0 (Or.inr hgap)
      rw [hsum_rot, posNormInt_smulUnit] at hlt
      omega
    have hp2 : p.2 = PosSupport.smulUnit u.1 (hU u.2) (S.μ j) := by
      rw [← hνy_eq]; exact (smulUnit_smulUnit_inv (hU u.2) p.2).symm
    have hlam_eq : PosSupport.smulUnit u.1 (hU u.2) ν = lam := by
      rw [← hadd_eq, smulUnit_add, hu, ← hp2]
      exact Subtype.ext (FormalQSeries.mem_posPairs.mp hp)
    exact ⟨u, Prod.ext hu.symm hp2, hlam_eq⟩
  change ∑ p ∈ posPairs M_hi lam,
    (orbitSumLat O ν' hν'L).1.1.coeff p.1 * (S.y j).1.1.coeff p.2 = _
  split_ifs with horb
  · obtain ⟨u, rfl⟩ := horb
    let p₀ : PosSupport M_hi × PosSupport M_hi :=
      (PosSupport.smulUnit u.1 (hU u.2) ν', PosSupport.smulUnit u.1 (hU u.2) (S.μ j))
    have hp₀_mem : p₀ ∈ posPairs M_hi (PosSupport.smulUnit u.1 (hU u.2) ν) := by
      rw [FormalQSeries.mem_posPairs]
      have := congrArg Subtype.val ((smulUnit_add (hU u.2) ν' (S.μ j)).symm.trans
        (congrArg (PosSupport.smulUnit u.1 (hU u.2)) hadd_eq))
      exact this
    rw [Finset.sum_eq_single p₀]
    · rw [coeff_orbitSumLat, ite_eq_left_iff.mpr fun h ↦ absurd ⟨u, rfl⟩ h, one_mul,
        coeff_smulUnit_eq (S.y j) u (S.μ j)]
    · intro p hp hpne
      rw [coeff_orbitSumLat]
      by_cases h1 : ∃ v : U, PosSupport.smulUnit v.1 (hU v.2) ν' = p.1
      · by_cases h2 : (S.y j).1.1.coeff p.2 = 0
        · simp [h2]
        · obtain ⟨v, hpv, hv_eq⟩ := hterm_eq p hp h1 h2
          have huv : v = u := by
            have hinv := congrArg (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2))) hv_eq
            rw [smulUnit_inv_smulUnit, smulUnit_mul] at hinv
            have h1' : u.1⁻¹ * v.1 = 1 := (smulUnit_eq_self_iff_eq_one _ hν).mp hinv
            exact Subtype.ext (eq_of_inv_mul_eq_one h1').symm
          subst huv; exact absurd hpv hpne
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_mul]
    · intro hnot; exact absurd hp₀_mem hnot
  · refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [coeff_orbitSumLat]
    by_cases h1 : ∃ v : U, PosSupport.smulUnit v.1 (hU v.2) ν' = p.1
    · by_cases h2 : (S.y j).1.1.coeff p.2 = 0
      · simp [h2]
      · obtain ⟨v, _, hv_eq⟩ := hterm_eq p hp h1 h2
        exact absurd ⟨v, hv_eq⟩ horb
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_mul]

/-- Deduplicated finite set of `U`-orbit representatives of `{ν ∈ L | posNormInt M_hi ν = k}`. -/
lemma exists_unique_orbit_reps {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L) [U.FiniteIndex] (k : ℕ) :
    ∃ reps : Finset (PosSupport M_hi),
      (∀ r ∈ reps, r.1 ∈ L ∧ posNormInt M_hi r = k) ∧
      (∀ r₁ ∈ reps, ∀ r₂ ∈ reps, (∃ u : U, PosSupport.smulUnit u.1 (hU u.2) r₁ = r₂) → r₁ = r₂) ∧
      (∀ ν : PosSupport M_hi, ν.1 ∈ L → posNormInt M_hi ν = k →
        ∃ r ∈ reps, ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) r = ν) := by
  classical
  obtain ⟨S0, hS0⟩ := exists_finite_orbit_reps_posNormInt_le M_hi U hU k
  let S : Finset (PosSupport M_hi) := S0.filter fun ν ↦ ν.1 ∈ L ∧ posNormInt M_hi ν = k
  have hdedup : ∀ T : Finset (PosSupport M_hi),
      ∃ R : Finset (PosSupport M_hi), R ⊆ T ∧
        (∀ r₁ ∈ R, ∀ r₂ ∈ R, (∃ u : U, PosSupport.smulUnit u.1 (hU u.2) r₁ = r₂) → r₁ = r₂) ∧
        (∀ t ∈ T, ∃ r ∈ R, ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) r = t) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    | insert a T ha ih =>
      obtain ⟨R, hRT, hRuniq, hRcov⟩ := ih
      by_cases horb : ∃ r ∈ R, ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) r = a
      · exact ⟨R, hRT.trans (Finset.subset_insert a T), hRuniq, fun t ht ↦
          (Finset.mem_insert.mp ht).elim (fun h ↦ h ▸ horb) (hRcov t)⟩
      · refine ⟨insert a R, Finset.insert_subset_insert a hRT, ?_, fun t ht ↦ ?_⟩
        · intro r₁ hr₁ r₂ hr₂ ⟨u, hu⟩
          rcases Finset.mem_insert.mp hr₁ with rfl | hr₁R <;>
            rcases Finset.mem_insert.mp hr₂ with rfl | hr₂R
          · rfl
          · exfalso; refine horb ⟨r₂, hr₂R, u⁻¹, ?_⟩
            rw [← hu]; exact smulUnit_inv_smulUnit (hU u.2) r₁
          · exact False.elim <| horb ⟨r₁, hr₁R, u, hu⟩
          · exact hRuniq r₁ hr₁R r₂ hr₂R ⟨u, hu⟩
        · rcases Finset.mem_insert.mp ht with rfl | htT
          · exact ⟨t, Finset.mem_insert_self t R, 1, smulUnit_one t⟩
          · obtain ⟨r, hrR, u, hu⟩ := hRcov t htT
            exact ⟨r, Finset.mem_insert_of_mem hrR, u, hu⟩
  obtain ⟨R, hRS, hRuniq, hRcov⟩ := hdedup S
  refine ⟨R, fun r hr ↦ (Finset.mem_filter.mp (hRS hr)).2, hRuniq, fun ν hνL hνk ↦ ?_⟩
  obtain ⟨s, hsS0, u, hu⟩ := hS0 ν hνk.le
  have hs_eq : s = PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) ν := by
    rw [← hu, smulUnit_inv_smulUnit]
  have hsL : s.1 ∈ L := hs_eq ▸ hUL u.1⁻¹ (inv_mem u.2) ν.1 hνL
  have hsk : posNormInt M_hi s = k := by rw [hs_eq, posNormInt_smulUnit, hνk]
  obtain ⟨r, hrR, v, hv⟩ := hRcov s (Finset.mem_filter.mpr ⟨hsS0, hsL, hsk⟩)
  exact ⟨r, hrR, u * v, (smulUnit_mul (hU u.2) (hU v.2) r).symm.trans (by rw [hv, hu])⟩

end NormDivisionInner

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

