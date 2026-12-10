module

public import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisDefs
public import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisDiamondHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisScalePrincipal
import Lib.HilbertModularForms.Eisenstein.Analytic.PartialSeriesConvergence
import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharAlgebra
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Single-class diamond slash covariance for `heckeEisClassSum`

Re-exports `heckeEisClassSum_scale_principal` from `HeckeEisScalePrincipal` and proves
`heckeEisClassSum_diamond_slash` from `HeckeEisDiamondHelpers` (`diamond_hdecomp_entries`,
`diamond_mulR_bijection`, `evalSignedChar_change_denom`, `charOnFracIdeal_primeTo_mul_inv`) and
`partialEis_slashSpectral`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] [NumberField.IsTotallyReal F] in
private theorem diamondMulR_assoc (g₁ g₂ : GL (Fin 2) F) (p : F × F) :
    diamondMulR g₂ (diamondMulR g₁ p) = diamondMulR (g₁ * g₂) p := by
  ext <;> simp [diamondMulR, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

omit [NumberField F] [NumberField.IsTotallyReal F] in
private theorem diamondMulR_one (p : F × F) : diamondMulR (1 : GL (Fin 2) F) p = p := by ext <;> simp [diamondMulR]

omit [NumberField F] [NumberField.IsTotallyReal F] in
private theorem diamondMulR_sub_fst (g : GL (Fin 2) F) (x₁ x₂ y₁ y₂ : F) :
    (diamondMulR g (x₁ - y₁, x₂ - y₂)).1 = (diamondMulR g (x₁, x₂)).1 - (diamondMulR g (y₁, y₂)).1 := by simp [diamondMulR]; ring

omit [NumberField F] [NumberField.IsTotallyReal F] in
private theorem diamondMulR_sub_snd (g : GL (Fin 2) F) (x₁ x₂ y₁ y₂ : F) :
    (diamondMulR g (x₁ - y₁, x₂ - y₂)).2 = (diamondMulR g (x₁, x₂)).2 - (diamondMulR g (y₁, y₂)).2 := by simp [diamondMulR]; ring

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
private theorem fracQuot_mk_eq {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {q : fracQuot I J} {x : F}
    (hx : x ∈ (I : FractionalIdeal (𝓞 F)⁰ F))
    (hsub : x - fracQuotRep q ∈ (J : FractionalIdeal (𝓞 F)⁰ F)) :
    (Submodule.Quotient.mk ⟨x, hx⟩ : fracQuot I J) = q := by
  rw [← Quotient.out_eq q,
    show (⟦Quotient.out q⟧ : fracQuot I J) = Submodule.Quotient.mk (Quotient.out q) from rfl,
    Submodule.Quotient.eq, Submodule.mem_comap]; exact hsub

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
  simpa using mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := 𝔫.1)) (FractionalIdeal.zero_le _)

omit [NumberField.IsTotallyReal F] in
private theorem mul_idealSupOne_ge (C M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (C : FractionalIdeal (𝓞 F)⁰ F) ≤
      ((C * idealSupOne M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [Units.val_mul, idealSupOne, Units.val_mk0]
  simpa using mul_le_mul_of_nonneg_left
    (le_sup_right : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ (M : FractionalIdeal (𝓞 F)⁰ F) ⊔ 1) (FractionalIdeal.zero_le _)

omit [NumberField.IsTotallyReal F] in
private theorem mul_le_mul_idealSupOne (C M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ((C * M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤
      ((C * idealSupOne M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [Units.val_mul, Units.val_mul, idealSupOne, Units.val_mk0]
  exact mul_le_mul_of_nonneg_left le_sup_left (FractionalIdeal.zero_le _)

omit [NumberField.IsTotallyReal F] in
private theorem J₂_le_I₂ (P : PolarizationData F) (cl : NarrowClassGroup F)
    (𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰) :
    ((periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤
      ((periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
  have h1 : (FractionalIdeal.mk0 F 𝔫₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
    rw [FractionalIdeal.coe_mk0]; exact FractionalIdeal.coeIdeal_le_one
  have h2 : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [← FractionalIdeal.coe_mk0, ← Units.val_mul] using mul_le_mul_of_nonneg_left
      (FractionalIdeal.coeIdeal_le_one (I := 𝔫₂.1))
      (FractionalIdeal.zero_le ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ : FractionalIdeal (𝓞 F)⁰ F))
  simpa [Units.val_mul] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h1.trans h2) (FractionalIdeal.zero_le (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)))
    (FractionalIdeal.zero_le (𝔯 : FractionalIdeal (𝓞 F)⁰ F))

omit [NumberField.IsTotallyReal F] in
private theorem inCosetPair_unit_stab {U : Subgroup (𝓞 F)ˣ}
    {I₁ I₂ J₁ J₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {𝔫 : (Ideal (𝓞 F))⁰}
    (hU_mem : ∀ ε ∈ U, ((ε : 𝓞 F) : F) - 1 ∈ (FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F))
    (hJ₁ : I₁ * FractionalIdeal.mk0 F 𝔫 = J₁) (hJ₂ : I₂ * FractionalIdeal.mk0 F 𝔫 = J₂)
    {x₀ y₀ : F} (hx₀ : x₀ ∈ (I₁ : FractionalIdeal (𝓞 F)⁰ F)) (hy₀ : y₀ ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F))
    (ε : (𝓞 F)ˣ) (hε : ε ∈ U) (p : F × F) (hp : inCosetPair J₁ J₂ x₀ y₀ p) :
    inCosetPair J₁ J₂ x₀ y₀ (((ε : 𝓞 F) : F) * p.1, ((ε : 𝓞 F) : F) * p.2) := by
  have hε_int : ((ε : 𝓞 F) : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨ε, rfl⟩
  exact ⟨by
    rw [show ((ε : 𝓞 F) : F) * p.1 - x₀ = ((ε : 𝓞 F) : F) * (p.1 - x₀) + x₀ * (((ε : 𝓞 F) : F) - 1) by ring]
    exact Submodule.add_mem _ (mem_mul_of hε_int hp.1 (one_mul _)) (mem_mul_of hx₀ (hU_mem ε hε) hJ₁), by
    rw [show ((ε : 𝓞 F) : F) * p.2 - y₀ = ((ε : 𝓞 F) : F) * (p.2 - y₀) + y₀ * (((ε : 𝓞 F) : F) - 1) by ring]
    exact Submodule.add_mem _ (mem_mul_of hε_int hp.2 (one_mul _)) (mem_mul_of hy₀ (hU_mem ε hε) hJ₂)⟩

omit [NumberField.IsTotallyReal F] in
private theorem mem_idealsPrimeTo_of_dvd {𝔫 : (Ideal (𝓞 F))⁰} (𝔪 : (Ideal (𝓞 F))⁰) (hdvd : 𝔪.1 ∣ 𝔫.1)
    {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (hI : I ∈ idealsPrimeTo (narrowRayModulus 𝔫)) :
    I ∈ idealsPrimeTo (narrowRayModulus 𝔪) :=
  TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦
    TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp hI v
      ((Modulus.mem_support_iff _ v).mpr (((Modulus.mem_support_iff _ v).mp hv).trans hdvd))

omit [NumberField.IsTotallyReal F] in
private theorem mem_idealsPrimeTo_inv {𝔫 : (Ideal (𝓞 F))⁰} {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hI : I ∈ idealsPrimeTo (narrowRayModulus 𝔫)) : I⁻¹ ∈ idealsPrimeTo (narrowRayModulus 𝔫) :=
  TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦ by
    rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv,
      TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp hI v hv, neg_zero]

omit [NumberField.IsTotallyReal F] in
private theorem charOnFracIdeal_ne_zero {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : M ∈ idealsPrimeTo (narrowRayModulus 𝔫)) : charOnFracIdeal χ M ≠ 0 := by
  classical rw [charOnFracIdeal, dite_eq_left hM]; exact Units.ne_zero _

private theorem evalSignedChar_congr_mod_sup {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (I M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hM : idealSupOne M ∈ idealsPrimeTo (narrowRayModulus 𝔫)) {a b : F}
    (ha : a ∈ ((I * idealSupOne M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))
    (hab : b - a ∈ ((I * idealSupOne M * FractionalIdeal.mk0 F 𝔫 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
      FractionalIdeal (𝓞 F)⁰ F)) :
    evalSignedChar χ b I⁻¹ = evalSignedChar χ a I⁻¹ := by
  have h1 := evalSignedChar_add_mem χ ha hab
  rw [show a + (b - a) = b by ring, evalSignedChar_change_denom χ I (idealSupOne M) hM,
    evalSignedChar_change_denom χ I (idealSupOne M) hM] at h1
  exact mul_left_cancel₀ (charOnFracIdeal_ne_zero χ (mem_idealsPrimeTo_inv hM)) h1

omit [NumberField.IsTotallyReal F] in
private theorem I₂_mul_mk0_eq (P : PolarizationData F) (cl : NarrowClassGroup F)
    (𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰) :
    (periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯) * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) =
      periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯 := by
  rw [mk0_mul_eq]
  calc _ = periodIdeal P cl * ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ * FractionalIdeal.mk0 F 𝔫₂) * FractionalIdeal.mk0 F 𝔫₁ * 𝔯 := by ac_rfl
    _ = _ := by simp

omit [NumberField.IsTotallyReal F] in
private theorem I₂_inv_eq (P : PolarizationData F) (cl : NarrowClassGroup F)
    (𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (𝔫₂ : (Ideal (𝓞 F))⁰) :
    FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹ = (periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    calc _ = (FractionalIdeal.mk0 F 𝔫₂ * (FractionalIdeal.mk0 F 𝔫₂)⁻¹) * ((periodIdeal P cl)⁻¹ * periodIdeal P cl) * (𝔯⁻¹ * 𝔯) := by ac_rfl
      _ = 1 := by simp

/-- Single-class spectral diamond slash identity for `heckeEisClassSum` (`Re(2s + k) > 2`). -/
theorem heckeEisClassSum_diamond_slash (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (cl : NarrowClassGroup F) (𝔞 : idealsPrimeTo (narrowRayModulus (𝔫₁ * 𝔫₂)))
    {cl' : NarrowClassGroup F} {γ : GL (Fin 2) F} {u : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)}
    (hγ : γ ∈ GL2Plus F) (hu : u ∈ K1 (𝔫₁ * 𝔫₂))
    (hdecomp : componentRep P cl * scalarGL (primeToIdele (𝔫₁ * 𝔫₂) 𝔞) =
      diagEmb γ * componentRep P cl' * u)
    (𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {s : ℂ} (hs : 2 < 2 * s.re + (k : ℝ)) :
    let 𝔯' := 𝔯 * periodIdeal P cl * (periodIdeal P cl')⁻¹ * 𝔞.1
    slashSpectral k s γ⁻¹ (fun z ↦ heckeEisClassSum P k χ₁ χ₂ cl' 𝔯' z s) =
      fun z ↦
        detNormFactor k γ⁻¹ * (((|(Algebra.norm ℚ ((γ⁻¹).det : F) : ℝ)| : ℝ) : ℂ) ^ s) *
          (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂ (rayClassMk (narrowRayModulus (𝔫₁ * 𝔫₂)) 𝔞) : ℂ) *
          heckeEisClassSum P k χ₁ χ₂ cl 𝔯 z s := by
  classical
  have _ := hk; have _ := hsgn
  dsimp only; ext z
  let 𝔯' := 𝔯 * periodIdeal P cl * (periodIdeal P cl')⁻¹ * 𝔞.1
  let U := eisUnits (𝔫₁ * 𝔫₂) k
  let J₁ := 𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂); let I₂ := periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯
  let J₂ := periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯
  let J₁' := 𝔯' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂); let I₂' := periodIdeal P cl' * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯'
  let J₂' := periodIdeal P cl' * FractionalIdeal.mk0 F 𝔫₁ * 𝔯'
  let _ : Fintype (fracQuot 𝔯 J₁) := @Fintype.ofFinite _ (finite_fracQuot (mul_mk0_le 𝔯 (𝔫₁ * 𝔫₂)))
  let _ : Fintype (fracQuot I₂ J₂) := @Fintype.ofFinite _ (finite_fracQuot (J₂_le_I₂ P cl 𝔯 𝔫₁ 𝔫₂))
  let _ : Fintype (fracQuot 𝔯' J₁') := @Fintype.ofFinite _ (finite_fracQuot (mul_mk0_le 𝔯' (𝔫₁ * 𝔫₂)))
  let _ : Fintype (fracQuot I₂' J₂') := @Fintype.ofFinite _ (finite_fracQuot (J₂_le_I₂ P cl' 𝔯' 𝔫₁ 𝔫₂))
  obtain ⟨hdet, _, hg01_inv, _, _, hg10, hg11_sub, hg11_inv_sub, hsup_pt⟩ :=
    diamond_hdecomp_entries P cl 𝔞 hu hdecomp
  obtain ⟨hbij_base, hbij_sub⟩ := diamond_mulR_bijection P cl 𝔞 hu hdecomp 𝔯
  have hI₂_prod := I₂_mul_mk0_eq P cl 𝔯 𝔫₁ 𝔫₂; have hI₂'_prod := I₂_mul_mk0_eq P cl' 𝔯' 𝔫₁ 𝔫₂
  have hU_mem : ∀ ε ∈ U, ((ε : 𝓞 F) : F) - 1 ∈
      (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) : FractionalIdeal (𝓞 F)⁰ F) := fun ε hε ↦ by
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]; exact ⟨(ε : 𝓞 F) - 1, hε.1, by simp⟩
  let toFun : fracQuot 𝔯' J₁' × fracQuot I₂' J₂' → fracQuot 𝔯 J₁ × fracQuot I₂ J₂ := fun q' ↦
    let p := diamondMulR γ⁻¹ (fracQuotRep q'.1, fracQuotRep q'.2)
    have hp := (hbij_base (fracQuotRep q'.1, fracQuotRep q'.2)).mp ⟨fracQuotRep_mem q'.1, fracQuotRep_mem q'.2⟩
    (Submodule.Quotient.mk ⟨p.1, hp.1⟩, Submodule.Quotient.mk ⟨p.2, hp.2⟩)
  let invFun : fracQuot 𝔯 J₁ × fracQuot I₂ J₂ → fracQuot 𝔯' J₁' × fracQuot I₂' J₂' := fun q ↦
    let p' := diamondMulR γ (fracQuotRep q.1, fracQuotRep q.2)
    have hbk : diamondMulR γ⁻¹ p' = (fracQuotRep q.1, fracQuotRep q.2) := by simp [p', diamondMulR_assoc, mul_inv_cancel, diamondMulR_one]
    have hp' := (hbij_base p').mpr (by rw [hbk]; exact ⟨fracQuotRep_mem q.1, fracQuotRep_mem q.2⟩)
    (Submodule.Quotient.mk ⟨p'.1, hp'.1⟩, Submodule.Quotient.mk ⟨p'.2, hp'.2⟩)
  let e : fracQuot 𝔯' J₁' × fracQuot I₂' J₂' ≃ fracQuot 𝔯 J₁ × fracQuot I₂ J₂ :=
    { toFun := toFun, invFun := invFun
      left_inv := fun q' ↦ by
        let p := diamondMulR γ⁻¹ (fracQuotRep q'.1, fracQuotRep q'.2)
        have hp := (hbij_base (fracQuotRep q'.1, fracQuotRep q'.2)).mp ⟨fracQuotRep_mem q'.1, fracQuotRep_mem q'.2⟩
        have hbk : diamondMulR γ⁻¹ (diamondMulR γ (fracQuotRep (toFun q').1 - p.1, fracQuotRep (toFun q').2 - p.2)) =
            (fracQuotRep (toFun q').1 - p.1, fracQuotRep (toFun q').2 - p.2) := by simp [diamondMulR_assoc, mul_inv_cancel, diamondMulR_one]
        have hsub := (hbij_sub _).mpr (by rw [hbk]; exact ⟨fracQuotRep_mk_sub_mem hp.1, fracQuotRep_mk_sub_mem hp.2⟩)
        have hfwd : diamondMulR γ p = (fracQuotRep q'.1, fracQuotRep q'.2) := by simp [p, diamondMulR_assoc, inv_mul_cancel, diamondMulR_one]
        rw [diamondMulR_sub_fst, diamondMulR_sub_snd, hfwd] at hsub
        exact Prod.ext (fracQuot_mk_eq _ hsub.1) (fracQuot_mk_eq _ hsub.2)
      right_inv := fun q ↦ by
        let p' := diamondMulR γ (fracQuotRep q.1, fracQuotRep q.2)
        have hbk : diamondMulR γ⁻¹ p' = (fracQuotRep q.1, fracQuotRep q.2) := by simp [p', diamondMulR_assoc, mul_inv_cancel, diamondMulR_one]
        have hp' := (hbij_base p').mpr (by rw [hbk]; exact ⟨fracQuotRep_mem q.1, fracQuotRep_mem q.2⟩)
        have hsub := (hbij_sub (fracQuotRep (invFun q).1 - p'.1, fracQuotRep (invFun q).2 - p'.2)).mp
          ⟨fracQuotRep_mk_sub_mem hp'.1, fracQuotRep_mk_sub_mem hp'.2⟩
        rw [diamondMulR_sub_fst, diamondMulR_sub_snd, hbk] at hsub
        exact Prod.ext (fracQuot_mk_eq _ hsub.1) (fracQuot_mk_eq _ hsub.2) }
  have h𝔞₁ := mem_idealsPrimeTo_of_dvd 𝔫₁ (by rw [Submonoid.coe_mul]; exact dvd_mul_right _ _) 𝔞.2
  have h𝔞₂ := mem_idealsPrimeTo_of_dvd 𝔫₂ (by rw [Submonoid.coe_mul]; exact dvd_mul_left _ _) 𝔞.2
  have hsup₁ := mem_idealsPrimeTo_of_dvd 𝔫₁ (by rw [Submonoid.coe_mul]; exact dvd_mul_right _ _) hsup_pt
  have hsup₂ := mem_idealsPrimeTo_of_dvd 𝔫₂ (by rw [Submonoid.coe_mul]; exact dvd_mul_left _ _) hsup_pt
  have hchar_prod : charOnFracIdeal χ₁ 𝔞.1 * charOnFracIdeal χ₂ 𝔞.1 =
      (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂ (rayClassMk (narrowRayModulus (𝔫₁ * 𝔫₂)) 𝔞) : ℂ) := by
    simp only [charOnFracIdeal, h𝔞₁, h𝔞₂, ↓reduceDIte, inducedProdChar, MonoidHom.mul_apply,
      MonoidHom.comp_apply, Units.val_mul, classMap_rayClassMk]
    rw [show (⟨𝔞.1, h𝔞₁⟩ : idealsPrimeTo (narrowRayModulus 𝔫₁)) =
          TauCeti.NumberFieldArithmetic.idealsAwayInclusion F (Modulus.support_mono (narrowRayModulus_dvd_mul 𝔫₁ 𝔫₂)) 𝔞 from
        Subtype.ext (TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion _ 𝔞).symm,
      show (⟨𝔞.1, h𝔞₂⟩ : idealsPrimeTo (narrowRayModulus 𝔫₂)) =
          TauCeti.NumberFieldArithmetic.idealsAwayInclusion F (Modulus.support_mono (narrowRayModulus_dvd_mul_left 𝔫₁ 𝔫₂)) 𝔞 from
        Subtype.ext (TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion _ 𝔞).symm]
  have hr_det : toPrincipalIdeal (𝓞 F) F γ.det * 𝔯 = 𝔯' * 𝔞.1 := by rw [hdet]; dsimp [𝔯']; rw [sq]; ac_rfl
  have hI₂_eq : I₂' = I₂ * 𝔞.1 := by
    calc I₂' = (periodIdeal P cl' * (periodIdeal P cl')⁻¹) * (periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯 * 𝔞.1) := by
            dsimp only [I₂', 𝔯']; ac_rfl
      _ = I₂ * 𝔞.1 := by simp [I₂]
  have hsup_inv : 𝔞.1 * idealSupOne 𝔞.1⁻¹ = idealSupOne 𝔞.1 := Units.ext <| by
    rw [Units.val_mul, idealSupOne, idealSupOne, Units.val_mk0, Units.val_mk0, FractionalIdeal.sup_eq_add,
      FractionalIdeal.sup_eq_add, mul_add, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one, add_comm]
  have hterm : ∀ q' : fracQuot 𝔯' J₁' × fracQuot I₂' J₂',
      automorphyFactorSpectral k s γ⁻¹ z * (evalSignedChar χ₁ (fracQuotRep q'.1) 𝔯'⁻¹ *
          evalSignedChar χ₂⁻¹ (-(fracQuotRep q'.2)) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl')⁻¹ * 𝔯'⁻¹) *
          partialEis k U J₁' J₂' (fracQuotRep q'.1) (fracQuotRep q'.2) (γ⁻¹ • z) s) =
      detNormFactor k γ⁻¹ * (((|(Algebra.norm ℚ ((γ⁻¹).det : F) : ℝ)| : ℝ) : ℂ) ^ s) *
        (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂ (rayClassMk (narrowRayModulus (𝔫₁ * 𝔫₂)) 𝔞) : ℂ) *
        (evalSignedChar χ₁ (fracQuotRep (e q').1) 𝔯⁻¹ *
          evalSignedChar χ₂⁻¹ (-(fracQuotRep (e q').2)) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹) *
          partialEis k U J₁ J₂ (fracQuotRep (e q').1) (fracQuotRep (e q').2) z s) := by
    intro q'
    let a₀' := fracQuotRep q'.1; let b₀' := fracQuotRep q'.2
    let a₀ := fracQuotRep (e q').1; let b₀ := fracQuotRep (e q').2
    let p := diamondMulR γ⁻¹ (a₀', b₀')
    have hp := (hbij_base (a₀', b₀')).mp ⟨fracQuotRep_mem q'.1, fracQuotRep_mem q'.2⟩
    have ha_diff : a₀ - p.1 ∈ (J₁ : FractionalIdeal (𝓞 F)⁰ F) := fracQuotRep_mk_sub_mem hp.1
    have hb_diff : b₀ - p.2 ∈ (J₂ : FractionalIdeal (𝓞 F)⁰ F) := fracQuotRep_mk_sub_mem hp.2
    have hmap : ∀ x : F × F, inCosetPair J₁' J₂' a₀' b₀' x ↔ inCosetPair J₁ J₂ a₀ b₀
        (x.1 * ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 + x.2 * ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0,
         x.1 * ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 + x.2 * ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1) := fun x ↦ by
      change (x.1 - a₀' ∈ (J₁' : FractionalIdeal (𝓞 F)⁰ F) ∧ x.2 - b₀' ∈ (J₂' : FractionalIdeal (𝓞 F)⁰ F)) ↔
        ((diamondMulR γ⁻¹ x).1 - a₀ ∈ (J₁ : FractionalIdeal (𝓞 F)⁰ F) ∧ (diamondMulR γ⁻¹ x).2 - b₀ ∈ (J₂ : FractionalIdeal (𝓞 F)⁰ F))
      rw [hbij_sub (x.1 - a₀', x.2 - b₀'), diamondMulR_sub_fst, diamondMulR_sub_snd]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
      · have h := Submodule.sub_mem _ h1 ha_diff; rwa [sub_sub_sub_cancel_right] at h
      · have h := Submodule.sub_mem _ h2 hb_diff; rwa [sub_sub_sub_cancel_right] at h
      · have h := Submodule.add_mem _ h1 ha_diff; rwa [sub_add_sub_cancel] at h
      · have h := Submodule.add_mem _ h2 hb_diff; rwa [sub_add_sub_cancel] at h
    have hpe := partialEis_slashSpectral (eisUnits_finiteIndex (𝔫₁ * 𝔫₂) k) (fun _ h ↦ h.2) (inv_mem hγ)
      (fun ε hε p hp ↦ inCosetPair_unit_stab hU_mem rfl hI₂'_prod (fracQuotRep_mem q'.1) (fracQuotRep_mem q'.2) ε hε p hp)
      (fun ε hε p hp ↦ inCosetPair_unit_stab hU_mem rfl hI₂_prod (fracQuotRep_mem (e q').1) (fracQuotRep_mem (e q').2) ε hε p hp) hmap z hs
    have hchar1 : evalSignedChar χ₁ a₀' 𝔯'⁻¹ = charOnFracIdeal χ₁ 𝔞.1 * evalSignedChar χ₁ a₀ 𝔯⁻¹ := by
      have hp_back : diamondMulR γ p = (a₀', b₀') := by simp [p, diamondMulR_assoc, inv_mul_cancel, diamondMulR_one]
      have h1 : (γ.det : F) * (a₀ - p.1) ∈ ((𝔯' * idealSupOne 𝔞.1 * FractionalIdeal.mk0 F 𝔫₁ :
          (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
        have hm := mem_mul_of (by rw [coe_toPrincipalIdeal]; exact FractionalIdeal.mem_spanSingleton_self _ _) ha_diff
          (show toPrincipalIdeal (𝓞 F) F γ.det * J₁ = 𝔯' * 𝔞.1 * FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂ by
            dsimp [J₁]; rw [mk0_mul_eq]
            calc toPrincipalIdeal (𝓞 F) F γ.det * (𝔯 * (FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂))
                = (toPrincipalIdeal (𝓞 F) F γ.det * 𝔯) * FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂ := by ac_rfl
              _ = _ := by rw [hr_det])
        simpa [Units.val_mul] using mul_le_mul_of_nonneg_right (mul_le_mul_idealSupOne 𝔯' 𝔞.1) (FractionalIdeal.zero_le _) (mul_mk0_le _ 𝔫₂ hm)
      have h2 := mul_mk0_le (𝔯' * idealSupOne 𝔞.1 * FractionalIdeal.mk0 F 𝔫₁) 𝔫₂ <|
        mem_mul_of (fracQuotRep_mem q'.1)
          (show (γ : Matrix (Fin 2) (Fin 2) F) 1 1 - 1 ∈ ((idealSupOne 𝔞.1 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) :
            (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) from by simpa [Units.val_mul, FractionalIdeal.coe_mk0] using hg11_sub)
          (by rw [mk0_mul_eq]; ac_rfl)
      have h3 : b₀' * (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ ((𝔯' * idealSupOne 𝔞.1 * FractionalIdeal.mk0 F 𝔫₁ :
          (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
        have hm := mem_mul_of (fracQuotRep_mem q'.2) (by simpa [Units.val_mul, Units.val_inv_eq_inv_val, FractionalIdeal.coe_mk0] using hg10)
          (show I₂' * (𝔞.1 * (periodIdeal P cl')⁻¹ * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)) = 𝔯' * 𝔞.1 * FractionalIdeal.mk0 F 𝔫₁ by
            dsimp [I₂']; rw [mk0_mul_eq]
            calc periodIdeal P cl' * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯' * (𝔞.1 * (periodIdeal P cl')⁻¹ * (FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂))
                = (periodIdeal P cl' * (periodIdeal P cl')⁻¹) * ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ * FractionalIdeal.mk0 F 𝔫₂) * (𝔯' * 𝔞.1 * FractionalIdeal.mk0 F 𝔫₁) := by ac_rfl
              _ = _ := by simp)
        simpa [Units.val_mul] using mul_le_mul_of_nonneg_right (mul_le_mul_idealSupOne 𝔯' 𝔞.1) (FractionalIdeal.zero_le _) hm
      have hdiff1 : (γ.det : F) * a₀ - a₀' ∈ ((𝔯' * idealSupOne 𝔞.1 * FractionalIdeal.mk0 F 𝔫₁ :
          (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [show (γ.det : F) * a₀ - a₀' = (γ.det : F) * (a₀ - p.1) +
            (a₀' * ((γ : Matrix (Fin 2) (Fin 2) F) 1 1 - 1) - b₀' * (γ : Matrix (Fin 2) (Fin 2) F) 1 0) by
          have ha' := congrArg Prod.fst hp_back.symm; have hb' := congrArg Prod.snd hp_back.symm
          have hde : (γ.det : F) = (γ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 1 1 -
              (γ : Matrix (Fin 2) (Fin 2) F) 0 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0 := by
            rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
          dsimp [diamondMulR] at ha' hb'; rw [ha', hb', hde]; ring]
        exact Submodule.add_mem _ h1 (Submodule.sub_mem _ h2 h3)
      have heq_r' := evalSignedChar_congr_mod_sup χ₁ 𝔯' 𝔞.1 hsup₁ (mul_idealSupOne_ge 𝔯' 𝔞.1 (fracQuotRep_mem q'.1)) hdiff1
      have hscale := evalSignedChar_scale_principal χ₁ 𝔯 γ.det a₀
      have hpos_det : (∏ w : {w : InfinitePlace F // w.IsReal},
          if 0 < realEmb w.1 (γ.det : F) then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ₁ w).val) = 1 :=
        Finset.prod_eq_one fun w _ ↦ ite_eq_left
          (NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ) w.1 (IsTotallyReal.isReal w.1))
      rw [hpos_det, one_mul, hr_det, evalSignedChar_change_denom χ₁ 𝔯' 𝔞.1 h𝔞₁, heq_r'] at hscale
      have hmul := congrArg (charOnFracIdeal χ₁ 𝔞.1 * ·) hscale
      rwa [← mul_assoc, (charOnFracIdeal_primeTo_mul_inv χ₁ h𝔞₁).1, one_mul] at hmul
    have hchar2 : evalSignedChar χ₂⁻¹ (-b₀') (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl')⁻¹ * 𝔯'⁻¹) =
        charOnFracIdeal χ₂ 𝔞.1 * evalSignedChar χ₂⁻¹ (-b₀) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹) := by
      rw [I₂_inv_eq P cl' 𝔯' 𝔫₂, I₂_inv_eq P cl 𝔯 𝔫₂]
      let gInvM : Matrix (Fin 2) (Fin 2) F := (γ⁻¹ : GL (Fin 2) F)
      have h1 : b₀ - p.2 ∈ ((I₂ * idealSupOne 𝔞.1 * FractionalIdeal.mk0 F 𝔫₂ :
          (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
        dsimp only [J₂] at hb_diff
        rw [← hI₂_prod, show I₂ * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) = I₂ * FractionalIdeal.mk0 F 𝔫₂ * FractionalIdeal.mk0 F 𝔫₁ by
          rw [mk0_mul_eq]; ac_rfl] at hb_diff
        simpa [Units.val_mul] using mul_le_mul_of_nonneg_right (mul_idealSupOne_ge I₂ 𝔞.1) (FractionalIdeal.zero_le _) (mul_mk0_le _ 𝔫₁ hb_diff)
      have h2 : a₀' * gInvM 0 1 ∈ ((I₂ * idealSupOne 𝔞.1 * FractionalIdeal.mk0 F 𝔫₂ :
          (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
        have hm := mem_mul_of (fracQuotRep_mem q'.1)
          (show gInvM 0 1 ∈ ((periodIdeal P cl' * 𝔞.1⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) from by
            simpa [gInvM, Units.val_mul, Units.val_inv_eq_inv_val] using hg01_inv)
          (calc 𝔯' * (periodIdeal P cl' * 𝔞.1⁻¹)
              = (periodIdeal P cl' * (periodIdeal P cl')⁻¹) * (𝔞.1 * 𝔞.1⁻¹) * (periodIdeal P cl * 𝔯) := by dsimp only [𝔯']; ac_rfl
            _ = periodIdeal P cl * ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ * FractionalIdeal.mk0 F 𝔫₂) * 𝔯 := by simp
            _ = I₂ * FractionalIdeal.mk0 F 𝔫₂ := by dsimp only [I₂]; ac_rfl)
        simpa [Units.val_mul] using mul_le_mul_of_nonneg_right (mul_idealSupOne_ge I₂ 𝔞.1) (FractionalIdeal.zero_le _) hm
      have h3 := mul_mk0_le (I₂ * idealSupOne 𝔞.1 * FractionalIdeal.mk0 F 𝔫₂) 𝔫₁ <| mem_mul_of (fracQuotRep_mem q'.2)
        (show gInvM 1 1 - 1 ∈ ((idealSupOne 𝔞.1⁻¹ * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) :
            (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) from by
          simpa [gInvM, Units.val_mul, FractionalIdeal.coe_mk0] using hg11_inv_sub)
        (show I₂' * (idealSupOne 𝔞.1⁻¹ * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)) = I₂ * idealSupOne 𝔞.1 * FractionalIdeal.mk0 F 𝔫₂ * FractionalIdeal.mk0 F 𝔫₁ by
          rw [hI₂_eq, mk0_mul_eq]
          calc I₂ * 𝔞.1 * (idealSupOne 𝔞.1⁻¹ * (FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂))
              = I₂ * (𝔞.1 * idealSupOne 𝔞.1⁻¹) * FractionalIdeal.mk0 F 𝔫₂ * FractionalIdeal.mk0 F 𝔫₁ := by ac_rfl
            _ = _ := by rw [hsup_inv])
      have hdiff2 : (-b₀') - (-b₀) ∈ ((I₂ * idealSupOne 𝔞.1 * FractionalIdeal.mk0 F 𝔫₂ :
          (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [show (-b₀') - (-b₀) = (b₀ - p.2) + (a₀' * gInvM 0 1 + b₀' * (gInvM 1 1 - 1)) by dsimp [p, diamondMulR, gInvM]; ring]
        exact Submodule.add_mem _ h1 (Submodule.add_mem _ h2 h3)
      have heq_I₂ := evalSignedChar_congr_mod_sup χ₂⁻¹ I₂ 𝔞.1 hsup₂
        (Submodule.neg_mem _ (mul_idealSupOne_ge I₂ 𝔞.1 (fracQuotRep_mem (e q').2))) hdiff2
      change evalSignedChar χ₂⁻¹ (-b₀') I₂'⁻¹ = charOnFracIdeal χ₂ 𝔞.1 * evalSignedChar χ₂⁻¹ (-b₀) I₂⁻¹
      rw [hI₂_eq, evalSignedChar_change_denom χ₂⁻¹ I₂ 𝔞.1 h𝔞₂, heq_I₂,
        (charOnFracIdeal_primeTo_mul_inv χ₂ (mem_idealsPrimeTo_inv h𝔞₂)).2, inv_inv]
    dsimp only [slashSpectral] at hpe
    rw [mul_left_comm (automorphyFactorSpectral k s γ⁻¹ z), hpe, hchar1, hchar2, ← hchar_prod]; ring
  dsimp only [slashSpectral, heckeEisClassSum]
  simp_rw [finsum_eq_sum_of_fintype, Finset.mul_sum, ← Finset.sum_product']
  rw [Finset.sum_congr rfl fun q' _ ↦ hterm q']
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

end Lib.HilbertModularForms
