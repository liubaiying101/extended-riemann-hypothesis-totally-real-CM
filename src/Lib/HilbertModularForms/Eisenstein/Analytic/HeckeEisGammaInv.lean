module

public import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisDefs
import Lib.HilbertModularForms.Eisenstein.Analytic.PartialSeriesConvergence
import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharAlgebra
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# `Γ_P(𝔫₁ 𝔫₂, cl)` invariance of the raw Hecke–Shimura series `heckeEisRawS`

Proves `heckeEisRawS_gamma_invariant` for `Re(2s + k) > 2` via `partialEis_slashSpectral`,
`mem_Gamma_iff`, and `evalSignedChar_add_mem`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private theorem evalSignedChar_unit_mul {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (u : (𝓞 F)ˣ) (hu : NumberField.IsTotallyPositive ((u : 𝓞 F) : F)) (x : F) :
    evalSignedChar χ (((u : 𝓞 F) : F) * x) I⁻¹ = evalSignedChar χ x I⁻¹ := by
  classical
  by_cases hx : x = 0
  · subst hx; simp
  · have hux : ((u : 𝓞 F) : F) * x ≠ 0 :=
      mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero) hx
    have hsign : ∀ w : {w : InfinitePlace F // w.IsReal},
        0 < realEmb w.1 (((u : 𝓞 F) : F) * x) ↔ 0 < realEmb w.1 x := fun w ↦ by
      rw [map_mul]
      exact mul_pos_iff_of_pos_left
        (NumberField.isTotallyPositive_iff.mp hu w.1 (IsTotallyReal.isReal w.1))
    have hspan : FractionalIdeal.spanSingleton (𝓞 F)⁰ (((u : 𝓞 F) : F) * x) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ x := by
      refine le_antisymm (FractionalIdeal.spanSingleton_le_iff_mem.mpr ?_)
          (FractionalIdeal.spanSingleton_le_iff_mem.mpr ?_)
      · rw [show ((u : 𝓞 F) : F) * x = (u : 𝓞 F) • x from rfl]
        exact Submodule.smul_mem _ (u : 𝓞 F) (FractionalIdeal.mem_spanSingleton_self _ x)
      · have hx_mem : ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) • (((u : 𝓞 F) : F) * x) ∈
            (FractionalIdeal.spanSingleton (𝓞 F)⁰ (((u : 𝓞 F) : F) * x) :
              FractionalIdeal (𝓞 F)⁰ F) :=
          Submodule.smul_mem _ _ (FractionalIdeal.mem_spanSingleton_self _ _)
        rwa [show ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) • (((u : 𝓞 F) : F) * x) = x by
          change ((u⁻¹ : (𝓞 F)ˣ) : F) * (((u : 𝓞 F) : F) * x) = x
          rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one,
            one_mul]] at hx_mem
    have hid : toPrincipalIdeal (𝓞 F) F (Units.mk0 (((u : 𝓞 F) : F) * x) hux) =
        toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx) :=
      Units.ext (by simpa [coe_toPrincipalIdeal] using hspan)
    simp only [evalSignedChar, hux, hx, ↓reduceDIte, hsign, hid]

private def mulR (g : GL (Fin 2) F) (p : F × F) : F × F :=
  (p.1 * (g : Matrix (Fin 2) (Fin 2) F) 0 0 + p.2 * (g : Matrix (Fin 2) (Fin 2) F) 1 0,
   p.1 * (g : Matrix (Fin 2) (Fin 2) F) 0 1 + p.2 * (g : Matrix (Fin 2) (Fin 2) F) 1 1)

omit [NumberField F] [NumberField.IsTotallyReal F] in
private theorem mulR_assoc (g₁ g₂ : GL (Fin 2) F) (p : F × F) :
    mulR g₂ (mulR g₁ p) = mulR (g₁ * g₂) p := by
  ext <;> simp [mulR, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

omit [NumberField F] [NumberField.IsTotallyReal F] in
private theorem mulR_one (p : F × F) : mulR (1 : GL (Fin 2) F) p = p := by ext <;> simp [mulR]

omit [NumberField F] [NumberField.IsTotallyReal F] in
private theorem mulR_sub_fst (g : GL (Fin 2) F) (x₁ x₂ y₁ y₂ : F) :
    (mulR g (x₁ - y₁, x₂ - y₂)).1 = (mulR g (x₁, x₂)).1 - (mulR g (y₁, y₂)).1 := by simp [mulR]; ring

omit [NumberField F] [NumberField.IsTotallyReal F] in
private theorem mulR_sub_snd (g : GL (Fin 2) F) (x₁ x₂ y₁ y₂ : F) :
    (mulR g (x₁ - y₁, x₂ - y₂)).2 = (mulR g (x₁, x₂)).2 - (mulR g (y₁, y₂)).2 := by simp [mulR]; ring

omit [NumberField.IsTotallyReal F] in
private theorem mk0_mul_eq (a b : (Ideal (𝓞 F))⁰) :
    FractionalIdeal.mk0 F (a * b) = FractionalIdeal.mk0 F a * FractionalIdeal.mk0 F b :=
  Units.ext (by simp [FractionalIdeal.coe_mk0])

omit [NumberField F] [NumberField.IsTotallyReal F] in
private theorem fracQuotRep_mem {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (q : fracQuot I J) :
    fracQuotRep q ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := (Quotient.out q).2

omit [NumberField F] [NumberField.IsTotallyReal F] in
private theorem fracQuotRep_mk_sub_mem {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {x : F}
    (hx : x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) :
    fracQuotRep (Submodule.Quotient.mk ⟨x, hx⟩ : fracQuot I J) - x ∈
      (J : FractionalIdeal (𝓞 F)⁰ F) := by
  have h : Submodule.Quotient.mk (Quotient.out (Submodule.Quotient.mk ⟨x, hx⟩ : fracQuot I J)) =
      Submodule.Quotient.mk ⟨x, hx⟩ := Quotient.out_eq _
  rw [Submodule.Quotient.eq, Submodule.mem_comap] at h; simpa [fracQuotRep] using h

omit [NumberField F] [NumberField.IsTotallyReal F] in
private theorem mem_mul_of {A B C : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {x y : F}
    (hx : x ∈ (A : FractionalIdeal (𝓞 F)⁰ F)) (hy : y ∈ (B : FractionalIdeal (𝓞 F)⁰ F))
    (h : A * B = C) : x * y ∈ (C : FractionalIdeal (𝓞 F)⁰ F) := by
  subst h; rw [Units.val_mul]; exact FractionalIdeal.mul_mem_mul hx hy

omit [NumberField.IsTotallyReal F] in
private theorem mul_mk0_le (C : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (𝔫 : (Ideal (𝓞 F))⁰) :
    ((C * FractionalIdeal.mk0 F 𝔫 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤
      (C : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [Units.val_mul, FractionalIdeal.coe_mk0]
  simpa using mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := 𝔫.1))
    (FractionalIdeal.zero_le (C : FractionalIdeal (𝓞 F)⁰ F))

omit [NumberField.IsTotallyReal F] in
private theorem mulR_mem_base (P : PolarizationData F) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (cl : NarrowClassGroup F) (𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {g : GL (Fin 2) F} (hg : g ∈ Gamma P (𝔫₁ * 𝔫₂) cl) {u v : F}
    (hu : u ∈ (𝔯 : FractionalIdeal (𝓞 F)⁰ F))
    (hv : v ∈ ((periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯 :
      (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)) :
    (mulR g (u, v)).1 - u * (g : Matrix (Fin 2) (Fin 2) F) 0 0 ∈
        ((𝔯 * FractionalIdeal.mk0 F 𝔫₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
          FractionalIdeal (𝓞 F)⁰ F) ∧
      (mulR g (u, v)).2 - v * (g : Matrix (Fin 2) (Fin 2) F) 1 1 ∈
        ((periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯 * FractionalIdeal.mk0 F 𝔫₂ :
          (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ∧
      (mulR g (u, v)).1 ∈ (𝔯 : FractionalIdeal (𝓞 F)⁰ F) ∧
      (mulR g (u, v)).2 ∈ ((periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯 :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨_, hg00, hg01, hg10, hg11, _, _⟩ := (mem_Gamma_iff P (𝔫₁ * 𝔫₂) cl).mp hg
  have hg10' : (g : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
      (((periodIdeal P cl)⁻¹ * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [Units.val_mul, Units.val_inv_eq_inv_val, FractionalIdeal.coe_mk0] using hg10
  have hvc := mem_mul_of (C := 𝔯 * FractionalIdeal.mk0 F 𝔫₁) hv hg10' <| by
    calc periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯 *
          ((periodIdeal P cl)⁻¹ * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂))
        = (periodIdeal P cl * (periodIdeal P cl)⁻¹) *
            ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ * FractionalIdeal.mk0 F 𝔫₂) *
            (𝔯 * FractionalIdeal.mk0 F 𝔫₁) := by rw [mk0_mul_eq]; ac_rfl
      _ = 𝔯 * FractionalIdeal.mk0 F 𝔫₁ := by simp
  have hub := mem_mul_of
      (C := periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯 * FractionalIdeal.mk0 F 𝔫₂)
      hu hg01 <| by
    calc 𝔯 * periodIdeal P cl = periodIdeal P cl * ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ *
          FractionalIdeal.mk0 F 𝔫₂) * 𝔯 := by rw [inv_mul_cancel, mul_one, mul_comm]
      _ = periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯 * FractionalIdeal.mk0 F 𝔫₂ := by ac_rfl
  exact ⟨by simpa [mulR] using hvc, by simpa [mulR] using hub,
    Submodule.add_mem _ (mem_mul_of hu hg00 (mul_one _)) (mul_mk0_le 𝔯 𝔫₁ hvc),
    Submodule.add_mem _ (mul_mk0_le _ 𝔫₂ hub) (mem_mul_of hv hg11 (mul_one _))⟩

omit [NumberField.IsTotallyReal F] in
private theorem mulR_mem_sub (P : PolarizationData F) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (cl : NarrowClassGroup F) (𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {g : GL (Fin 2) F} (hg : g ∈ Gamma P (𝔫₁ * 𝔫₂) cl) {u v : F}
    (hu : u ∈ ((𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
      FractionalIdeal (𝓞 F)⁰ F))
    (hv : v ∈ ((periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯 :
      (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)) :
    (mulR g (u, v)).1 ∈ ((𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ∧
      (mulR g (u, v)).2 ∈ ((periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯 :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨_, hg00, hg01, hg10, hg11, _, _⟩ := (mem_Gamma_iff P (𝔫₁ * 𝔫₂) cl).mp hg
  have hg10' : (g : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
      (((periodIdeal P cl)⁻¹ * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [Units.val_mul, Units.val_inv_eq_inv_val, FractionalIdeal.coe_mk0] using hg10
  have hvc := mul_mk0_le _ 𝔫₁ <|
    mem_mul_of (C := 𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) * FractionalIdeal.mk0 F 𝔫₁) hv hg10' <| by
    calc periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯 *
          ((periodIdeal P cl)⁻¹ * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂))
        = (periodIdeal P cl * (periodIdeal P cl)⁻¹) *
            (𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) * FractionalIdeal.mk0 F 𝔫₁) := by ac_rfl
      _ = 𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) * FractionalIdeal.mk0 F 𝔫₁ := by simp
  have hub := mul_mk0_le (periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯) 𝔫₂ <|
    mem_mul_of (C := periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯 * FractionalIdeal.mk0 F 𝔫₂)
      hu hg01 <| by rw [mk0_mul_eq]; ac_rfl
  exact ⟨Submodule.add_mem _ (mem_mul_of hu hg00 (mul_one _)) hvc,
    Submodule.add_mem _ hub (mem_mul_of hv hg11 (mul_one _))⟩

private theorem heckeEisClassSum_gamma_invariant (P : PolarizationData F) (k : ℤ)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (cl : NarrowClassGroup F)
    (𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {γ : GL (Fin 2) F}
    (hγ : γ ∈ Gamma P (𝔫₁ * 𝔫₂) cl) (z : HilbertHalfSpace F) {s : ℂ}
    (hs : 2 < 2 * s.re + (k : ℝ)) :
    slashSpectral k s γ (fun w ↦ heckeEisClassSum P k χ₁ χ₂ cl 𝔯 w s) z =
      heckeEisClassSum P k χ₁ χ₂ cl 𝔯 z s := by
  classical
  let U := eisUnits (𝔫₁ * 𝔫₂) k
  let J₁ := 𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)
  let I₂ := periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯
  let J₂ := periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯
  have hJ₂_le : (J₂ : FractionalIdeal (𝓞 F)⁰ F) ≤ (I₂ : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 : (FractionalIdeal.mk0 F 𝔫₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
      rw [FractionalIdeal.coe_mk0]; exact FractionalIdeal.coeIdeal_le_one
    have h2 : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤
        ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa [← FractionalIdeal.coe_mk0, ← Units.val_mul] using mul_le_mul_of_nonneg_left
        (FractionalIdeal.coeIdeal_le_one (I := 𝔫₂.1))
        (FractionalIdeal.zero_le ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ : FractionalIdeal (𝓞 F)⁰ F))
    simpa [J₂, I₂, Units.val_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h1.trans h2)
        (FractionalIdeal.zero_le (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)))
      (FractionalIdeal.zero_le (𝔯 : FractionalIdeal (𝓞 F)⁰ F))
  have _ : Finite (fracQuot 𝔯 J₁) := finite_fracQuot (mul_mk0_le 𝔯 (𝔫₁ * 𝔫₂))
  have _ : Finite (fracQuot I₂ J₂) := finite_fracQuot hJ₂_le
  let _ : Fintype (fracQuot 𝔯 J₁) := Fintype.ofFinite _
  let _ : Fintype (fracQuot I₂ J₂) := Fintype.ofFinite _
  obtain ⟨hγ_pos, hγ00, hγ01, hγ10, hγ11, hγd1, u, hu_det⟩ :=
    (mem_Gamma_iff P (𝔫₁ * 𝔫₂) cl).mp hγ
  have hγ_inv : γ⁻¹ ∈ Gamma P (𝔫₁ * 𝔫₂) cl := inv_mem hγ
  have hu_pos : NumberField.IsTotallyPositive ((u : 𝓞 F) : F) := by
    rw [show ((u : 𝓞 F) : F) = (γ.det : F) from by simpa using congrArg Units.val hu_det]
    exact mem_GL2Plus_iff.mp hγ_pos
  have hdet_fac : detNormFactor k γ *
      (((|(Algebra.norm ℚ (γ.det : F) : ℝ)| : ℝ) : ℂ) ^ s) = 1 := by
    have hdet_norm : Algebra.norm ℚ (γ.det : F) = 1 := by
      rw [show (γ.det : F) = ((u : 𝓞 F) : F) from by simpa using (congrArg Units.val hu_det).symm,
        ← Algebra.coe_norm_int (K := F) (u : 𝓞 F),
        Units.norm_eq_one_of_isTotallyPositive u hu_pos, Int.cast_one]
    rw [detNormFactor, hdet_norm]; simp
  have hI₂_inv : FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹ = I₂⁻¹ := by
    dsimp [I₂]; rw [mul_inv, mul_inv, inv_inv]; ac_rfl
  have hI₂_prod : I₂ * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) = J₂ := by
    dsimp [I₂, J₂]; rw [mk0_mul_eq]
    calc periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯 *
          (FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂)
        = periodIdeal P cl * ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ * FractionalIdeal.mk0 F 𝔫₂) *
            FractionalIdeal.mk0 F 𝔫₁ * 𝔯 := by ac_rfl
      _ = periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯 := by simp
  have hU_stab : ∀ {x₀ y₀ : F}, x₀ ∈ (𝔯 : FractionalIdeal (𝓞 F)⁰ F) →
      y₀ ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F) →
      ∀ ε ∈ U, ∀ p : F × F, inCosetPair J₁ J₂ x₀ y₀ p →
        inCosetPair J₁ J₂ x₀ y₀ (((ε : 𝓞 F) : F) * p.1, ((ε : 𝓞 F) : F) * p.2) := by
    intro x₀ y₀ hx₀ hy₀ ε hε p hp
    have hε1 : ((ε : 𝓞 F) : F) - 1 ∈ (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) :
        FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
      exact ⟨(ε : 𝓞 F) - 1, hε.1, by simp⟩
    have hε_int : ((ε : 𝓞 F) : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.mem_one_iff]; exact ⟨ε, rfl⟩
    exact ⟨by
      rw [show ((ε : 𝓞 F) : F) * p.1 - x₀ =
        ((ε : 𝓞 F) : F) * (p.1 - x₀) + x₀ * (((ε : 𝓞 F) : F) - 1) by ring]
      exact Submodule.add_mem _ (mem_mul_of hε_int hp.1 (one_mul _)) (mem_mul_of hx₀ hε1 rfl), by
      rw [show ((ε : 𝓞 F) : F) * p.2 - y₀ =
        ((ε : 𝓞 F) : F) * (p.2 - y₀) + y₀ * (((ε : 𝓞 F) : F) - 1) by ring]
      exact Submodule.add_mem _ (mem_mul_of hε_int hp.2 (one_mul _)) (mem_mul_of hy₀ hε1 hI₂_prod)⟩
  let step : ∀ g : GL (Fin 2) F, g ∈ Gamma P (𝔫₁ * 𝔫₂) cl →
      fracQuot 𝔯 J₁ × fracQuot I₂ J₂ → fracQuot 𝔯 J₁ × fracQuot I₂ J₂ := fun g hg q ↦
    let p' := mulR g (fracQuotRep q.1, fracQuotRep q.2)
    have hmem := mulR_mem_base P cl 𝔯 hg (fracQuotRep_mem q.1) (fracQuotRep_mem q.2)
    (Submodule.Quotient.mk ⟨p'.1, hmem.2.2.1⟩, Submodule.Quotient.mk ⟨p'.2, hmem.2.2.2⟩)
  have hstep_inv : ∀ g (hg : g ∈ Gamma P (𝔫₁ * 𝔫₂) cl) g' (hg' : g' ∈ Gamma P (𝔫₁ * 𝔫₂) cl),
      g * g' = 1 → ∀ q, step g' hg' (step g hg q) = q := by
    intro g hg g' hg' hgg' q
    have h1 := mulR_mem_base P cl 𝔯 hg (fracQuotRep_mem q.1) (fracQuotRep_mem q.2)
    have hsub := mulR_mem_sub P cl 𝔯 hg'
      (fracQuotRep_mk_sub_mem (J := J₁) h1.2.2.1) (fracQuotRep_mk_sub_mem (J := J₂) h1.2.2.2)
    rw [mulR_sub_fst, mulR_sub_snd, mulR_assoc, hgg', mulR_one] at hsub
    ext
    · rw [← Quotient.out_eq q.1, show (⟦Quotient.out q.1⟧ : fracQuot 𝔯 J₁) =
        Submodule.Quotient.mk (Quotient.out q.1) from rfl, Submodule.Quotient.eq, Submodule.mem_comap]
      exact hsub.1
    · rw [← Quotient.out_eq q.2, show (⟦Quotient.out q.2⟧ : fracQuot I₂ J₂) =
        Submodule.Quotient.mk (Quotient.out q.2) from rfl, Submodule.Quotient.eq, Submodule.mem_comap]
      exact hsub.2
  let e : fracQuot 𝔯 J₁ × fracQuot I₂ J₂ ≃ fracQuot 𝔯 J₁ × fracQuot I₂ J₂ :=
    { toFun := step γ hγ, invFun := step γ⁻¹ hγ_inv
      left_inv := hstep_inv γ hγ γ⁻¹ hγ_inv (mul_inv_cancel γ)
      right_inv := hstep_inv γ⁻¹ hγ_inv γ hγ (inv_mul_cancel γ) }
  have hterm : ∀ q : fracQuot 𝔯 J₁ × fracQuot I₂ J₂,
      automorphyFactorSpectral k s γ z *
        (evalSignedChar χ₁ (fracQuotRep q.1) 𝔯⁻¹ *
          evalSignedChar χ₂⁻¹ (-(fracQuotRep q.2))
            (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹) *
          partialEis k U J₁ J₂ (fracQuotRep q.1) (fracQuotRep q.2) (γ • z) s) =
      evalSignedChar χ₁ (fracQuotRep (e q).1) 𝔯⁻¹ *
        evalSignedChar χ₂⁻¹ (-(fracQuotRep (e q).2))
          (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹) *
        partialEis k U J₁ J₂ (fracQuotRep (e q).1) (fracQuotRep (e q).2) z s := by
    intro q
    let a₀ := fracQuotRep q.1; let b₀ := fracQuotRep q.2; let p' := mulR γ (a₀, b₀)
    have hmem := mulR_mem_base P cl 𝔯 hγ (fracQuotRep_mem q.1) (fracQuotRep_mem q.2)
    let a₀' := fracQuotRep (e q).1; let b₀' := fracQuotRep (e q).2
    have ha'_diff : a₀' - p'.1 ∈ (J₁ : FractionalIdeal (𝓞 F)⁰ F) := fracQuotRep_mk_sub_mem hmem.2.2.1
    have hb'_diff : b₀' - p'.2 ∈ (J₂ : FractionalIdeal (𝓞 F)⁰ F) := fracQuotRep_mk_sub_mem hmem.2.2.2
    have hmap : ∀ p : F × F, inCosetPair J₁ J₂ a₀ b₀ p ↔ inCosetPair J₁ J₂ a₀' b₀'
        (p.1 * (γ : Matrix (Fin 2) (Fin 2) F) 0 0 + p.2 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0,
         p.1 * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 + p.2 * (γ : Matrix (Fin 2) (Fin 2) F) 1 1) := by
      intro p; change inCosetPair J₁ J₂ a₀ b₀ p ↔ inCosetPair J₁ J₂ a₀' b₀' (mulR γ p)
      refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
      · have hsub := mulR_mem_sub P cl 𝔯 hγ hp.1 hp.2
        rw [mulR_sub_fst, mulR_sub_snd] at hsub
        have h1 := Submodule.sub_mem _ hsub.1 ha'_diff
        have h2 := Submodule.sub_mem _ hsub.2 hb'_diff
        rw [sub_sub_sub_cancel_right] at h1 h2; exact ⟨h1, h2⟩
      · have h1 := Submodule.add_mem _ hp.1 ha'_diff
        have h2 := Submodule.add_mem _ hp.2 hb'_diff
        simp only [sub_add_sub_cancel] at h1 h2
        rw [← mulR_sub_fst γ p.1 p.2 a₀ b₀] at h1; rw [← mulR_sub_snd γ p.1 p.2 a₀ b₀] at h2
        have hback := mulR_mem_sub P cl 𝔯 hγ_inv h1 h2
        rw [mulR_assoc, mul_inv_cancel, mulR_one] at hback; exact hback
    have hpe : slashSpectral k s γ (fun w ↦ partialEis k U J₁ J₂ a₀ b₀ w s) z =
        partialEis k U J₁ J₂ a₀' b₀' z s := by
      rw [partialEis_slashSpectral (eisUnits_finiteIndex (𝔫₁ * 𝔫₂) k) (fun _ h ↦ h.2) hγ_pos
        (hU_stab (fracQuotRep_mem q.1) (fracQuotRep_mem q.2))
        (hU_stab (fracQuotRep_mem (e q).1) (fracQuotRep_mem (e q).2)) hmap z hs,
        hdet_fac, one_mul]
    have hchar1 : evalSignedChar χ₁ a₀ 𝔯⁻¹ = evalSignedChar χ₁ a₀' 𝔯⁻¹ := by
      have hrn1_le : (J₁ : FractionalIdeal (𝓞 F)⁰ F) ≤
          ((𝔯 * FractionalIdeal.mk0 F 𝔫₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
            FractionalIdeal (𝓞 F)⁰ F) := by
        rw [show J₁ = 𝔯 * FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂ from by
          dsimp [J₁]; rw [mk0_mul_eq, mul_assoc]]
        exact mul_mk0_le (𝔯 * FractionalIdeal.mk0 F 𝔫₁) 𝔫₂
      have hu1 : ((u : 𝓞 F) : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [FractionalIdeal.mem_one_iff]; exact ⟨u, rfl⟩
      have ha_diff_u : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 - ((u : 𝓞 F) : F) ∈
          (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) : FractionalIdeal (𝓞 F)⁰ F) := by
        have hdet_eq : ((u : 𝓞 F) : F) = (γ : Matrix (Fin 2) (Fin 2) F) 0 0 *
            (γ : Matrix (Fin 2) (Fin 2) F) 1 1 -
            (γ : Matrix (Fin 2) (Fin 2) F) 0 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0 := by
          rw [show ((u : 𝓞 F) : F) = (γ.det : F) from by simpa using congrArg Units.val hu_det,
            Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
        rw [show (γ : Matrix (Fin 2) (Fin 2) F) 0 0 - ((u : 𝓞 F) : F) =
            -((γ : Matrix (Fin 2) (Fin 2) F) 0 0 * ((γ : Matrix (Fin 2) (Fin 2) F) 1 1 - 1)) +
              (γ : Matrix (Fin 2) (Fin 2) F) 0 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0 by
          rw [hdet_eq]; ring]
        exact Submodule.add_mem _ (Submodule.neg_mem _ (mem_mul_of hγ00
          (by rw [FractionalIdeal.coe_mk0]; exact hγd1) (one_mul _)))
          (mem_mul_of hγ01 (by simpa [Units.val_mul, Units.val_inv_eq_inv_val,
            FractionalIdeal.coe_mk0] using hγ10) (mul_inv_cancel_left _ _))
      have hp1_diff : p'.1 - a₀ * ((u : 𝓞 F) : F) ∈
          ((𝔯 * FractionalIdeal.mk0 F 𝔫₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
            FractionalIdeal (𝓞 F)⁰ F) := by
        rw [show p'.1 - a₀ * ((u : 𝓞 F) : F) =
            a₀ * ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 - ((u : 𝓞 F) : F)) +
              (p'.1 - a₀ * (γ : Matrix (Fin 2) (Fin 2) F) 0 0) by ring]
        exact Submodule.add_mem _ (hrn1_le (mem_mul_of (fracQuotRep_mem q.1) ha_diff_u rfl)) hmem.1
      have heq1 := evalSignedChar_add_mem χ₁ hmem.2.2.1 (hrn1_le ha'_diff)
      have heq2 := evalSignedChar_add_mem χ₁
        (mem_mul_of (fracQuotRep_mem q.1) hu1 (mul_one 𝔯)) hp1_diff
      rw [show p'.1 + (a₀' - p'.1) = a₀' by ring] at heq1
      rw [show a₀ * ((u : 𝓞 F) : F) + (p'.1 - a₀ * ((u : 𝓞 F) : F)) = p'.1 by ring] at heq2
      have heq3 : evalSignedChar χ₁ (a₀ * ((u : 𝓞 F) : F)) 𝔯⁻¹ = evalSignedChar χ₁ a₀ 𝔯⁻¹ := by
        rw [mul_comm]; exact evalSignedChar_unit_mul χ₁ u hu_pos a₀
      exact (heq1.trans (heq2.trans heq3)).symm
    have hchar2 : evalSignedChar χ₂⁻¹ (-b₀) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹) =
        evalSignedChar χ₂⁻¹ (-b₀') (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹) := by
      rw [hI₂_inv]
      have hle2 : ((I₂ * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
          FractionalIdeal (𝓞 F)⁰ F) ≤ ((I₂ * FractionalIdeal.mk0 F 𝔫₂ :
            (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [show I₂ * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) = I₂ * FractionalIdeal.mk0 F 𝔫₂ *
          FractionalIdeal.mk0 F 𝔫₁ from by rw [mk0_mul_eq]; ac_rfl]
        exact mul_mk0_le (I₂ * FractionalIdeal.mk0 F 𝔫₂) 𝔫₁
      have heq1 := evalSignedChar_add_mem χ₂⁻¹ (Submodule.neg_mem _ hmem.2.2.2)
        (Submodule.neg_mem _ (hle2 (hI₂_prod.symm ▸ hb'_diff)))
      have hp2_diff : -p'.2 - (-b₀) ∈ ((I₂ * FractionalIdeal.mk0 F 𝔫₂ :
          (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [show -p'.2 - (-b₀) = -(p'.2 - b₀ * (γ : Matrix (Fin 2) (Fin 2) F) 1 1) -
            b₀ * ((γ : Matrix (Fin 2) (Fin 2) F) 1 1 - 1) by ring]
        exact Submodule.sub_mem _ (Submodule.neg_mem _ hmem.2.1)
          (hle2 (mem_mul_of (fracQuotRep_mem q.2) (by rw [FractionalIdeal.coe_mk0]; exact hγd1) rfl))
      have heq2 := evalSignedChar_add_mem χ₂⁻¹ (Submodule.neg_mem _ (fracQuotRep_mem q.2)) hp2_diff
      rw [show -p'.2 + -(b₀' - p'.2) = -b₀' by ring] at heq1
      rw [show -b₀ + (-p'.2 - -b₀) = -p'.2 by ring] at heq2
      exact (heq1.trans heq2).symm
    dsimp only [slashSpectral] at hpe
    rw [mul_left_comm (automorphyFactorSpectral k s γ z), hpe, hchar1, hchar2]
  dsimp only [slashSpectral, heckeEisClassSum]
  simp_rw [finsum_eq_sum_of_fintype, Finset.mul_sum, ← Finset.sum_product']
  rw [Finset.sum_congr rfl fun q _ ↦ hterm q]
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

theorem heckeEisRawS_gamma_invariant (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (cl : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : γ ∈ Gamma P (𝔫₁ * 𝔫₂) cl)
    {s : ℂ} (hs : 2 < 2 * s.re + (k : ℝ)) :
    slashSpectral k s γ (fun z ↦ heckeEisRawS P k χ₁ χ₂ cl z s) =
      fun z ↦ heckeEisRawS P k χ₁ χ₂ cl z s := by
  let _ := hk; let _ := hsgn
  let _ : Fintype (ClassGroup (𝓞 F)) := Fintype.ofFinite _
  ext z
  simp only [slashSpectral, heckeEisRawS, finsum_eq_sum_of_fintype]
  rw [mul_left_comm (automorphyFactorSpectral k s γ z), Finset.mul_sum, Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc := heckeEisClassSum_gamma_invariant P k χ₁ χ₂ cl (wideClassRep c) hγ z hs
  dsimp only [slashSpectral] at hc
  rw [mul_left_comm (automorphyFactorSpectral k s γ z), hc]

end Lib.HilbertModularForms
