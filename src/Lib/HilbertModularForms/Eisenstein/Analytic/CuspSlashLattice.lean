module

public import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisDefs
import Lib.HilbertModularForms.Eisenstein.Analytic.PartialEisContinuation
import Lib.HilbertModularForms.Eisenstein.Analytic.PartialSeriesConvergence
import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharAlgebra
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-!
# Cusp product-lattice bijection and spectral slash decomposition of `heckeEisRawS` (`DK21` L865–893)

Defines `cuspG`, `cuspSlashedU0`, `cuspSlashedT0`, and `cuspSlashedNonconst`, and proves
`heckeEisRawS_slashSpectral_cusp`: for a unimodular cusp representative `𝒜'` satisfying DK21
eq. (e:cuspcondition) and `Re(s) > 0, Re(2s + k) > 2`, `slashSpectral k s 𝒜'.mat (heckeEisRawS)`
decomposes cleanly into `cuspSlashedU0 + cuspSlashedT0 + cuspSlashedNonconst`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F]

/-- Auxiliary ideal `𝔤 = gcd(𝔟, ℭ_𝒜) = 𝔟 + ℭ_𝒜` as a nonzero integral ideal (`DK21` L865). -/
def cuspG (P : PolarizationData F) (𝔟 : (Ideal (𝓞 F))⁰) (𝒜 : CuspRep F) : (Ideal (𝓞 F))⁰ :=
  ⟨𝔟.1 ⊔ cuspC P 𝒜, mem_nonZeroDivisors_of_ne_zero fun h ↦ by
    have hbot : 𝔟.1 ⊔ cuspC P 𝒜 = ⊥ := by simpa [Ideal.zero_eq_bot] using h
    exact nonZeroDivisors.ne_zero 𝔟.2
      (by rw [Ideal.zero_eq_bot]; exact le_antisymm (le_sup_left.trans hbot.le) bot_le)⟩

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- The `u = 0` spectral sum of `heckeEisRawS` slashed by a unimodular cusp rep `𝒜'` (`DK21` L896). -/
def cuspSlashedU0 (P : PolarizationData F) (k : ℤ) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (𝒜 : CuspRep F) (s : ℂ) : ℂ :=
  let U := eisUnits (𝔫₁ * 𝔫₂) k
  let 𝔤 := cuspG P 𝔫₂ 𝒜
  heckeEisConst P k 𝔫₁ 𝔫₂ 𝒜.cl *
    ((((FractionalIdeal.absNorm (P.t 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (-s)) *
    rayCharGaussSum χ₂ *
    ∑ᶠ c : ClassGroup (𝓞 F),
      let 𝔯 := wideClassRep c
      let M₂' := 𝔯 * periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹
      let L₂' := M₂' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)
      ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^
          ((k : ℂ) + 2 * s)) *
        ∑ᶠ q : fracQuot M₂' L₂',
          let v₀ : F := fracQuotRep q
          evalSignedChar χ₁ (-v₀ * 𝒜.c) 𝔯⁻¹ *
            evalSignedChar χ₂⁻¹ (-v₀ * 𝒜.a)
              (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜.cl)⁻¹ * 𝔯⁻¹) *
            orbitZetaSum k U L₂' v₀ s

/-- The `u ≠ 0, t = 0` spectral sum of `heckeEisRawS` slashed by `𝒜'` (`DK21` L948). -/
def cuspSlashedT0 (P : PolarizationData F) (k : ℤ) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (𝒜' : CuspRep F) (z : HilbertHalfSpace F) (s : ℂ) : ℂ :=
  let U := eisUnits (𝔫₁ * 𝔫₂) k
  let 𝔤 := cuspG P 𝔫₂ 𝒜'
  let α : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 0
  let β : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1
  let γ : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 0
  let δ : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1
  heckeEisConst P k 𝔫₁ 𝔫₂ 𝒜'.cl *
    ((((FractionalIdeal.absNorm (P.t 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (-s)) *
    rayCharGaussSum χ₂ *
    ∑ᶠ c : ClassGroup (𝓞 F),
      let 𝔯 := wideClassRep c
      let M₁' := 𝔯 * cuspB P 𝒜' * FractionalIdeal.mk0 F 𝔤 * (FractionalIdeal.mk0 F 𝔫₂)⁻¹
      let L₁' := 𝔯 * cuspB P 𝒜' * FractionalIdeal.mk0 F 𝔤 * FractionalIdeal.mk0 F 𝔫₁
      let M₂' := 𝔯 * periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹
      let L₂' := M₂' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)
      ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^
          ((k : ℂ) + 2 * s)) *
        ∑ᶠ q₁ : fracQuot M₁' L₁', ∑ᶠ q₂ : fracQuot M₂' L₂',
          let u₀ : F := fracQuotRep q₁
          let v₀ : F := fracQuotRep q₂
          evalSignedChar χ₁ (u₀ * δ - v₀ * γ) 𝔯⁻¹ *
            evalSignedChar χ₂⁻¹ (u₀ * β - v₀ * α)
              (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜'.cl)⁻¹ * 𝔯⁻¹) *
            ((idealCovolume L₂' : ℂ)⁻¹ * (∏ w : InfinitePlace F, xiZeroCont k s (z w).im) *
              orbitZetaSum k U L₁' u₀ (s - 1 / 2))

/-- The analytically continued non-constant Fourier part (`u ≠ 0, t ≠ 0`) of `heckeEisRawS` slashed
by a unimodular cusp representative `𝒜'`. -/
def cuspSlashedNonconst (P : PolarizationData F) (k : ℤ) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (𝒜' : CuspRep F) (z : HilbertHalfSpace F) (s : ℂ) : ℂ :=
  let U := eisUnits (𝔫₁ * 𝔫₂) k
  let 𝔤 := cuspG P 𝔫₂ 𝒜'
  let α : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 0
  let β : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1
  let γ : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 0
  let δ : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1
  heckeEisConst P k 𝔫₁ 𝔫₂ 𝒜'.cl *
    ((((FractionalIdeal.absNorm (P.t 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (-s)) *
    rayCharGaussSum χ₂ *
    ∑ᶠ c : ClassGroup (𝓞 F),
      let 𝔯 := wideClassRep c
      let M₁' := 𝔯 * cuspB P 𝒜' * FractionalIdeal.mk0 F 𝔤 * (FractionalIdeal.mk0 F 𝔫₂)⁻¹
      let L₁' := 𝔯 * cuspB P 𝒜' * FractionalIdeal.mk0 F 𝔤 * FractionalIdeal.mk0 F 𝔫₁
      let M₂' := 𝔯 * periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹
      let L₂' := M₂' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)
      ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^
          ((k : ℂ) + 2 * s)) *
        ∑ᶠ q₁ : fracQuot M₁' L₁', ∑ᶠ q₂ : fracQuot M₂' L₂',
          let u₀ : F := fracQuotRep q₁
          let v₀ : F := fracQuotRep q₂
          evalSignedChar χ₁ (u₀ * δ - v₀ * γ) 𝔯⁻¹ *
            evalSignedChar χ₂⁻¹ (u₀ * β - v₀ * α)
              (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜'.cl)⁻¹ * 𝔯⁻¹) *
            partialEisNonconstCont k U L₁' L₂' u₀ v₀ z s

private def mulR (g : GL (Fin 2) F) (p : F × F) : F × F :=
  (p.1 * (g : Matrix (Fin 2) (Fin 2) F) 0 0 + p.2 * (g : Matrix (Fin 2) (Fin 2) F) 1 0,
   p.1 * (g : Matrix (Fin 2) (Fin 2) F) 0 1 + p.2 * (g : Matrix (Fin 2) (Fin 2) F) 1 1)

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma mulR_assoc (g₁ g₂ : GL (Fin 2) F) (p : F × F) : mulR g₂ (mulR g₁ p) = mulR (g₁ * g₂) p := by ext <;> simp [mulR, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma mulR_one (p : F × F) : mulR (1 : GL (Fin 2) F) p = p := by ext <;> simp [mulR]

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma mulR_sub (g : GL (Fin 2) F) (x₁ x₂ y₁ y₂ : F) :
    mulR g (x₁ - y₁, x₂ - y₂) = ((mulR g (x₁, x₂)).1 - (mulR g (y₁, y₂)).1, (mulR g (x₁, x₂)).2 - (mulR g (y₁, y₂)).2) := by ext <;> simp [mulR] <;> ring

omit [NumberField.IsTotallyReal F] in
private lemma mul_mk0_le (C : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (𝔫 : (Ideal (𝓞 F))⁰) :
    ((C * FractionalIdeal.mk0 F 𝔫 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ (C : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [Units.val_mul, FractionalIdeal.coe_mk0]; simpa using mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := 𝔫.1)) (FractionalIdeal.zero_le _)

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma fracQuotRep_mk_sub_mem {I J J' : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (hJ : J = J') {x : F} (hx : x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) :
    fracQuotRep (Submodule.Quotient.mk ⟨x, hx⟩ : fracQuot I J) - x ∈ (J' : FractionalIdeal (𝓞 F)⁰ F) := by
  subst hJ
  have h : Submodule.Quotient.mk (Quotient.out (Submodule.Quotient.mk ⟨x, hx⟩ : fracQuot I J)) = Submodule.Quotient.mk ⟨x, hx⟩ := Quotient.out_eq _
  rw [Submodule.Quotient.eq, Submodule.mem_comap] at h; simpa [fracQuotRep] using h

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma fracQuot_mk_eq_of_sub_mem {I J J' : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (hJ : J' = J) {q : fracQuot I J} {x : F}
    (hx : x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) (hsub : x - fracQuotRep q ∈ (J' : FractionalIdeal (𝓞 F)⁰ F)) :
    Submodule.Quotient.mk ⟨x, hx⟩ = q := by
  subst hJ; conv_rhs => rw [← Quotient.out_eq q]
  change Submodule.Quotient.mk ⟨x, hx⟩ = Submodule.Quotient.mk (Quotient.out q)
  rw [Submodule.Quotient.eq, Submodule.mem_comap]; simpa [fracQuotRep] using hsub

omit [NumberField.IsTotallyReal F] in
private lemma eisUnits_sub_one_mul_mem {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {x₀ : F}
    (hx₀ : x₀ ∈ (M : FractionalIdeal (𝓞 F)⁰ F)) {ε : (𝓞 F)ˣ} (hε : ε ∈ eisUnits 𝔫 k) :
    (((ε : 𝓞 F) : F) - 1) * x₀ ∈ ((M * FractionalIdeal.mk0 F 𝔫 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
  have hε1 : ((ε : 𝓞 F) : F) - 1 ∈ (FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F) := by rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]; exact ⟨(ε : 𝓞 F) - 1, hε.1, by simp⟩
  rw [mul_comm _ x₀, Units.val_mul]; exact FractionalIdeal.mul_mem_mul hx₀ hε1

omit [NumberField.IsTotallyReal F] in
private lemma inCosetPair_eisUnits {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {M₁ M₂ L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hL₁ : L₁ = M₁ * FractionalIdeal.mk0 F 𝔫) (hL₂ : L₂ = M₂ * FractionalIdeal.mk0 F 𝔫)
    {u₀ v₀ : F} (hu₀ : u₀ ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F)) (hv₀ : v₀ ∈ (M₂ : FractionalIdeal (𝓞 F)⁰ F))
    {ε : (𝓞 F)ˣ} (hε : ε ∈ eisUnits 𝔫 k) {p : F × F} (hp : inCosetPair L₁ L₂ u₀ v₀ p) :
    inCosetPair L₁ L₂ u₀ v₀ (((ε : 𝓞 F) : F) * p.1, ((ε : 𝓞 F) : F) * p.2) := by
  have hε_int : ((ε : 𝓞 F) : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨ε, rfl⟩
  have mul1 : ∀ {L : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {x : F}, x ∈ (L : FractionalIdeal (𝓞 F)⁰ F) → ((ε : 𝓞 F) : F) * x ∈ (L : FractionalIdeal (𝓞 F)⁰ F) := fun hx ↦ by simpa only [Units.val_mul, Units.val_one, one_mul] using FractionalIdeal.mul_mem_mul hε_int hx
  exact ⟨by rw [show ((ε : 𝓞 F) : F) * p.1 - u₀ = ((ε : 𝓞 F) : F) * (p.1 - u₀) + (((ε : 𝓞 F) : F) - 1) * u₀ by ring]; exact Submodule.add_mem _ (mul1 hp.1) (hL₁ ▸ eisUnits_sub_one_mul_mem hu₀ hε),
         by rw [show ((ε : 𝓞 F) : F) * p.2 - v₀ = ((ε : 𝓞 F) : F) * (p.2 - v₀) + (((ε : 𝓞 F) : F) - 1) * v₀ by ring]; exact Submodule.add_mem _ (mul1 hp.2) (hL₂ ▸ eisUnits_sub_one_mul_mem hv₀ hε)⟩

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma mulR_mem_of_entries (g : GL (Fin 2) F) {A₁ A₂ B₁ B₂ K : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (h00 : (g : Matrix (Fin 2) (Fin 2) F) 0 0 ∈ ((B₁ * A₁⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))
    (h01 : (g : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ ((B₂ * A₁⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))
    (h10 : (g : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ ((B₁ * A₂⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))
    (h11 : (g : Matrix (Fin 2) (Fin 2) F) 1 1 ∈ ((B₂ * A₂⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))
    {u v : F} (hu : u ∈ ((A₁ * K : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)) (hv : v ∈ ((A₂ * K : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)) :
    (mulR g (u, v)).1 ∈ ((B₁ * K : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ∧ (mulR g (u, v)).2 ∈ ((B₂ * K : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
  have hmul : ∀ {X Z : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {x y : F}, x ∈ ((X * K : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) →
      y ∈ ((Z * X⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) → x * y ∈ ((Z * K : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) :=
    fun {X Z x y} hx hy ↦ by rw [← show X * K * (Z * X⁻¹) = Z * K from by rw [mul_comm X K, mul_assoc, mul_left_comm X Z, mul_inv_cancel, mul_one, mul_comm], Units.val_mul]; exact FractionalIdeal.mul_mem_mul hx hy
  exact ⟨Submodule.add_mem _ (hmul hu h00) (hmul hv h10), Submodule.add_mem _ (hmul hu h01) (hmul hv h11)⟩

omit [NumberField.IsTotallyReal F] in
private lemma cusp_c_mem (P : PolarizationData F) (𝔫₂ : (Ideal (𝓞 F))⁰) (𝒜' : CuspRep F) :
    𝒜'.c ∈ ((FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜') * cuspB P 𝒜' * (periodIdeal P 𝒜'.cl)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
  let B := cuspB P 𝒜'; let 𝔱 := periodIdeal P 𝒜'.cl; let 𝔤 := cuspG P 𝔫₂ 𝒜'
  have hle1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.c * (𝔱 : FractionalIdeal (𝓞 F)⁰ F) * (B⁻¹ : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_sup_right : FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.c * (𝔱 : FractionalIdeal (𝓞 F)⁰ F) ≤ (B : FractionalIdeal (𝓞 F)⁰ F))
      (FractionalIdeal.zero_le _)).trans_eq (by change (B : FractionalIdeal (𝓞 F)⁰ F) * (B⁻¹ : FractionalIdeal (𝓞 F)⁰ F) = 1; rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_inv_cancel, Units.val_one])
  have hmem_g : FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.c * (𝔱 : FractionalIdeal (𝓞 F)⁰ F) * (B⁻¹ : FractionalIdeal (𝓞 F)⁰ F) ≤ (FractionalIdeal.mk0 F 𝔤 : FractionalIdeal (𝓞 F)⁰ F) := fun x hx ↦ by
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hle1 hx); rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
    exact ⟨r, (le_sup_right : cuspC P 𝒜' ≤ 𝔤.1) (by rw [← hr] at hx; exact hx), hr⟩
  have hle2 := mul_le_mul_of_nonneg_right hmem_g (FractionalIdeal.zero_le ((B * 𝔱⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))
  rw [← Units.val_mul, ← mul_assoc] at hle2; refine hle2 ?_
  have h1 : (𝔱 : FractionalIdeal (𝓞 F)⁰ F) * (B⁻¹ : FractionalIdeal (𝓞 F)⁰ F) * ((B * 𝔱⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = 1 := by
    rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, ← Units.val_mul, show 𝔱 * B⁻¹ * (B * 𝔱⁻¹) = (B⁻¹ * B) * (𝔱 * 𝔱⁻¹) by ac_rfl, inv_mul_cancel, mul_inv_cancel, one_mul, Units.val_one]
  simpa only [mul_assoc, h1, mul_one] using FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ 𝒜'.c

omit [NumberField.IsTotallyReal F] in
private lemma mat_inv_entries (𝒜' : CuspRep F) (hdet : 𝒜'.mat.det = 1) :
    ((𝒜'.mat⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 = (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1 ∧
      ((𝒜'.mat⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 = -((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1) ∧
      ((𝒜'.mat⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 = -𝒜'.c ∧ ((𝒜'.mat⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 = 𝒜'.a := by
  let α := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 0; let β := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1
  let γ := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 0; let δ := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1
  have hd : α * δ - β * γ = 1 := by have := congrArg Units.val hdet; rwa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at this
  dsimp only [α, β, γ, δ] at hd
  have hmul_l : !![δ, -β; -γ, α] * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, α, β, γ, δ] <;> ((try rw [← hd]); ring)
  have hmul_r : (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) * !![δ, -β; -γ, α] = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, α, β, γ, δ] <;> ((try rw [← hd]); ring)
  let M : GL (Fin 2) F := ⟨!![δ, -β; -γ, α], (𝒜'.mat : Matrix (Fin 2) (Fin 2) F), hmul_l, hmul_r⟩
  have hinv : 𝒜'.mat⁻¹ = M := inv_eq_of_mul_eq_one_right (Units.ext (show ((𝒜'.mat * M : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = (1 : GL (Fin 2) F) from hmul_r))
  simp [hinv, M, α, β, γ, δ, CuspRep.a, CuspRep.c]

private lemma heckeEisClassSum_slashSpectral_cusp (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (𝒜' : CuspRep F) (hdet : 𝒜'.mat.det = 1)
    (hβ : (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ (periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ : FractionalIdeal (𝓞 F)⁰ F))
    (hδ : (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1 ∈ (FractionalIdeal.mk0 F 𝔫₂ * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ : FractionalIdeal (𝓞 F)⁰ F))
    (𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (z : HilbertHalfSpace F) {s : ℂ} (hs : 0 < s.re) (hks : 2 < 2 * s.re + (k : ℝ)) :
    let U := eisUnits (𝔫₁ * 𝔫₂) k; let 𝔤 := cuspG P 𝔫₂ 𝒜'
    let M₁' := 𝔯 * cuspB P 𝒜' * FractionalIdeal.mk0 F 𝔤 * (FractionalIdeal.mk0 F 𝔫₂)⁻¹; let L₁' := 𝔯 * cuspB P 𝒜' * FractionalIdeal.mk0 F 𝔤 * FractionalIdeal.mk0 F 𝔫₁
    let M₂' := 𝔯 * periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹; let L₂' := M₂' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)
    let α := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 0; let β := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1
    let γ := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 0; let δ := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1
    slashSpectral k s 𝒜'.mat (fun w ↦ heckeEisClassSum P k χ₁ χ₂ 𝒜'.cl 𝔯 w s) z =
      (∑ᶠ q : fracQuot M₂' L₂', evalSignedChar χ₁ (-fracQuotRep q * 𝒜'.c) 𝔯⁻¹ *
        evalSignedChar χ₂⁻¹ (-fracQuotRep q * 𝒜'.a) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜'.cl)⁻¹ * 𝔯⁻¹) * orbitZetaSum k U L₂' (fracQuotRep q) s) +
      (∑ᶠ q₁ : fracQuot M₁' L₁', ∑ᶠ q₂ : fracQuot M₂' L₂', evalSignedChar χ₁ (fracQuotRep q₁ * δ - fracQuotRep q₂ * γ) 𝔯⁻¹ *
        evalSignedChar χ₂⁻¹ (fracQuotRep q₁ * β - fracQuotRep q₂ * α) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜'.cl)⁻¹ * 𝔯⁻¹) *
        ((idealCovolume L₂' : ℂ)⁻¹ * (∏ w : InfinitePlace F, xiZeroCont k s (z w).im) * orbitZetaSum k U L₁' (fracQuotRep q₁) (s - 1 / 2))) +
      (∑ᶠ q₁ : fracQuot M₁' L₁', ∑ᶠ q₂ : fracQuot M₂' L₂', evalSignedChar χ₁ (fracQuotRep q₁ * δ - fracQuotRep q₂ * γ) 𝔯⁻¹ *
        evalSignedChar χ₂⁻¹ (fracQuotRep q₁ * β - fracQuotRep q₂ * α) (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜'.cl)⁻¹ * 𝔯⁻¹) *
        partialEisNonconstCont k U L₁' L₂' (fracQuotRep q₁) (fracQuotRep q₂) z s) := by
  classical
  let U := eisUnits (𝔫₁ * 𝔫₂) k; let 𝔤 := cuspG P 𝔫₂ 𝒜'; let B := cuspB P 𝒜'; let 𝔱 := periodIdeal P 𝒜'.cl
  let J₁ := 𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂); let I₂ := 𝔱 * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯; let J₂ := 𝔱 * FractionalIdeal.mk0 F 𝔫₁ * 𝔯
  let M₁' := 𝔯 * B * FractionalIdeal.mk0 F 𝔤 * (FractionalIdeal.mk0 F 𝔫₂)⁻¹; let L₁' := 𝔯 * B * FractionalIdeal.mk0 F 𝔤 * FractionalIdeal.mk0 F 𝔫₁
  let M₂' := 𝔯 * 𝔱 * B⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹; let L₂' := M₂' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)
  let α := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 0; let β := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1
  let γ := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 0; let δ := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1
  have hmk0 : FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) = FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂ := Units.ext (by simp [FractionalIdeal.coe_mk0])
  have hI₂_prod : I₂ * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) = J₂ := by dsimp [I₂, J₂]; rw [hmk0, show 𝔱 * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯 * (FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂) = (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * FractionalIdeal.mk0 F 𝔫₂ * (𝔱 * FractionalIdeal.mk0 F 𝔫₁ * 𝔯) by ac_rfl, inv_mul_cancel, one_mul]
  have hM₁'_prod : M₁' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) = L₁' := by dsimp [M₁', L₁']; rw [hmk0, show 𝔯 * B * FractionalIdeal.mk0 F 𝔤 * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * (FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂) = (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * FractionalIdeal.mk0 F 𝔫₂ * (𝔯 * B * FractionalIdeal.mk0 F 𝔤 * FractionalIdeal.mk0 F 𝔫₁) by ac_rfl, inv_mul_cancel, one_mul]
  have hI₂_inv : FractionalIdeal.mk0 F 𝔫₂ * 𝔱⁻¹ * 𝔯⁻¹ = I₂⁻¹ := by dsimp [I₂]; rw [mul_inv, mul_inv, inv_inv]; ac_rfl
  have _ := finite_fracQuot (mul_mk0_le 𝔯 (𝔫₁ * 𝔫₂)); have _ := finite_fracQuot (hI₂_prod ▸ mul_mk0_le I₂ (𝔫₁ * 𝔫₂))
  have _ := finite_fracQuot (hM₁'_prod ▸ mul_mk0_le M₁' (𝔫₁ * 𝔫₂)); have _ := finite_fracQuot (mul_mk0_le M₂' (𝔫₁ * 𝔫₂))
  let _ := Fintype.ofFinite (fracQuot 𝔯 J₁); let _ := Fintype.ofFinite (fracQuot I₂ J₂)
  let _ := Fintype.ofFinite (fracQuot M₁' L₁'); let _ := Fintype.ofFinite (fracQuot M₂' L₂')
  have hn2_le_g : (FractionalIdeal.mk0 F 𝔫₂ : FractionalIdeal (𝓞 F)⁰ F) ≤ (FractionalIdeal.mk0 F 𝔤 : FractionalIdeal (𝓞 F)⁰ F) := fun x hx ↦ by
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hx ⊢; rcases hx with ⟨r, hr, rfl⟩; exact ⟨r, (le_sup_left : 𝔫₂.1 ≤ 𝔤.1) hr, rfl⟩
  have h1_le_gn2 : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ ((FractionalIdeal.mk0 F 𝔤 * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [Units.val_mul]; exact (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one] : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ _).trans (mul_le_mul_of_nonneg_right hn2_le_g (FractionalIdeal.zero_le _))
  have ha_B : α ∈ (B : FractionalIdeal (𝓞 F)⁰ F) := (le_sup_left : FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.a ≤ (B : FractionalIdeal (𝓞 F)⁰ F)) (FractionalIdeal.mem_spanSingleton_self _ _)
  have hle_B : ∀ {X : (FractionalIdeal (𝓞 F)⁰ F)ˣ}, X = B * (FractionalIdeal.mk0 F 𝔤 * (FractionalIdeal.mk0 F 𝔫₂)⁻¹) → (B : FractionalIdeal (𝓞 F)⁰ F) ≤ (X : FractionalIdeal (𝓞 F)⁰ F) :=
    fun hX ↦ by rw [hX, Units.val_mul]; simpa using mul_le_mul_of_nonneg_left h1_le_gn2 (FractionalIdeal.zero_le _)
  have h00_A : (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 0 ∈ ((M₁' * 𝔯⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := hle_B (by dsimp [M₁']; rw [show 𝔯 * B * FractionalIdeal.mk0 F 𝔤 * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯⁻¹ = (𝔯 * 𝔯⁻¹) * (B * (FractionalIdeal.mk0 F 𝔤 * (FractionalIdeal.mk0 F 𝔫₂)⁻¹)) by ac_rfl, mul_inv_cancel, one_mul]) ha_B
  have h01_A : (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ ((M₂' * 𝔯⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rwa [show M₂' * 𝔯⁻¹ = 𝔱 * B⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹ by dsimp [M₂']; rw [show 𝔯 * 𝔱 * B⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹ * 𝔯⁻¹ = (𝔯 * 𝔯⁻¹) * (𝔱 * B⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹) by ac_rfl, mul_inv_cancel, one_mul]]
  have h10_A : (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ ((M₁' * I₂⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rw [show M₁' * I₂⁻¹ = FractionalIdeal.mk0 F 𝔤 * B * 𝔱⁻¹ by dsimp [M₁', I₂]; rw [mul_inv, mul_inv, inv_inv, show 𝔯 * B * FractionalIdeal.mk0 F 𝔤 * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * (𝔱⁻¹ * FractionalIdeal.mk0 F 𝔫₂ * 𝔯⁻¹) = (𝔯 * 𝔯⁻¹) * ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ * FractionalIdeal.mk0 F 𝔫₂) * (FractionalIdeal.mk0 F 𝔤 * B * 𝔱⁻¹) by ac_rfl, mul_inv_cancel, inv_mul_cancel, one_mul, one_mul]]; exact cusp_c_mem P 𝔫₂ 𝒜'
  have h11_A : (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1 ∈ ((M₂' * I₂⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rwa [show M₂' * I₂⁻¹ = FractionalIdeal.mk0 F 𝔫₂ * B⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹ by dsimp [M₂', I₂]; rw [mul_inv, mul_inv, inv_inv, show 𝔯 * 𝔱 * B⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹ * (𝔱⁻¹ * FractionalIdeal.mk0 F 𝔫₂ * 𝔯⁻¹) = (𝔯 * 𝔯⁻¹) * (𝔱 * 𝔱⁻¹) * (FractionalIdeal.mk0 F 𝔫₂ * B⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹) by ac_rfl, mul_inv_cancel, mul_inv_cancel, one_mul, one_mul]]
  obtain ⟨hi00, hi01, hi10, hi11⟩ := mat_inv_entries 𝒜' hdet
  have h00_Ai : ((𝒜'.mat⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 ∈ ((𝔯 * M₁'⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rw [hi00, show 𝔯 * M₁'⁻¹ = FractionalIdeal.mk0 F 𝔫₂ * B⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹ by dsimp [M₁']; rw [mul_inv, mul_inv, mul_inv, inv_inv, show 𝔯 * (𝔯⁻¹ * B⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹ * FractionalIdeal.mk0 F 𝔫₂) = (𝔯 * 𝔯⁻¹) * (FractionalIdeal.mk0 F 𝔫₂ * B⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹) by ac_rfl, mul_inv_cancel, one_mul]]; exact hδ
  have h01_Ai : ((𝒜'.mat⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ ((I₂ * M₁'⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rw [hi01, show I₂ * M₁'⁻¹ = 𝔱 * B⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹ by dsimp [M₁', I₂]; rw [mul_inv, mul_inv, mul_inv, inv_inv, show 𝔱 * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯 * (𝔯⁻¹ * B⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹ * FractionalIdeal.mk0 F 𝔫₂) = (𝔯 * 𝔯⁻¹) * ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ * FractionalIdeal.mk0 F 𝔫₂) * (𝔱 * B⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹) by ac_rfl, mul_inv_cancel, inv_mul_cancel, one_mul, one_mul]]; exact Submodule.neg_mem _ hβ
  have h10_Ai : ((𝒜'.mat⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ ((𝔯 * M₂'⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rw [hi10, show 𝔯 * M₂'⁻¹ = FractionalIdeal.mk0 F 𝔤 * B * 𝔱⁻¹ by dsimp [M₂']; rw [mul_inv, mul_inv, mul_inv, inv_inv, inv_inv, show 𝔯 * (𝔯⁻¹ * 𝔱⁻¹ * B * FractionalIdeal.mk0 F 𝔤) = (𝔯 * 𝔯⁻¹) * (FractionalIdeal.mk0 F 𝔤 * B * 𝔱⁻¹) by ac_rfl, mul_inv_cancel, one_mul]]; exact Submodule.neg_mem _ (cusp_c_mem P 𝔫₂ 𝒜')
  have h11_Ai : ((𝒜'.mat⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 ∈ ((I₂ * M₂'⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rw [hi11]; exact hle_B (by dsimp [I₂, M₂']; rw [mul_inv, mul_inv, mul_inv, inv_inv, inv_inv, show 𝔱 * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯 * (𝔯⁻¹ * 𝔱⁻¹ * B * FractionalIdeal.mk0 F 𝔤) = (𝔯 * 𝔯⁻¹) * (𝔱 * 𝔱⁻¹) * (B * (FractionalIdeal.mk0 F 𝔤 * (FractionalIdeal.mk0 F 𝔫₂)⁻¹)) by ac_rfl, mul_inv_cancel, mul_inv_cancel, one_mul, one_mul]) ha_B
  have hfwd := fun K {u v} hu hv ↦ mulR_mem_of_entries 𝒜'.mat h00_A h01_A h10_A h11_A (K := K) (u := u) (v := v) hu hv
  have hbwd := fun K {u v} hu hv ↦ mulR_mem_of_entries 𝒜'.mat⁻¹ h00_Ai h01_Ai h10_Ai h11_Ai (K := K) (u := u) (v := v) hu hv
  have hmem1 : ∀ {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (q : fracQuot I J), fracQuotRep q ∈ ((I * 1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := fun q ↦ by rw [mul_one]; exact (Quotient.out q).2
  have hmem1' : ∀ {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {x : F}, x ∈ ((I * 1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) → x ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := fun hx ↦ by rwa [mul_one] at hx
  let e : fracQuot 𝔯 J₁ × fracQuot I₂ J₂ ≃ fracQuot M₁' L₁' × fracQuot M₂' L₂' :=
    { toFun := fun q ↦ let p := mulR 𝒜'.mat (fracQuotRep q.1, fracQuotRep q.2); let h := hfwd 1 (hmem1 q.1) (hmem1 q.2)
        (Submodule.Quotient.mk ⟨p.1, hmem1' h.1⟩, Submodule.Quotient.mk ⟨p.2, hmem1' h.2⟩)
      invFun := fun q ↦ let p := mulR 𝒜'.mat⁻¹ (fracQuotRep q.1, fracQuotRep q.2); let h := hbwd 1 (hmem1 q.1) (hmem1 q.2)
        (Submodule.Quotient.mk ⟨p.1, hmem1' h.1⟩, Submodule.Quotient.mk ⟨p.2, hmem1' h.2⟩)
      left_inv := fun q ↦ by
        let h1 := hfwd 1 (hmem1 q.1) (hmem1 q.2)
        have hsub := hbwd (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)) (fracQuotRep_mk_sub_mem hM₁'_prod.symm (hmem1' h1.1)) (fracQuotRep_mk_sub_mem rfl (hmem1' h1.2))
        rw [mulR_sub, mulR_assoc, mul_inv_cancel, mulR_one] at hsub; dsimp only at hsub ⊢
        exact Prod.ext (fracQuot_mk_eq_of_sub_mem rfl _ (show _ ∈ (J₁ : FractionalIdeal (𝓞 F)⁰ F) from hsub.1)) (fracQuot_mk_eq_of_sub_mem hI₂_prod _ hsub.2)
      right_inv := fun q ↦ by
        let h1 := hbwd 1 (hmem1 q.1) (hmem1 q.2)
        have hsub := hfwd (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)) (fracQuotRep_mk_sub_mem rfl (hmem1' h1.1)) (fracQuotRep_mk_sub_mem hI₂_prod.symm (hmem1' h1.2))
        rw [mulR_sub, mulR_assoc, inv_mul_cancel, mulR_one] at hsub; dsimp only at hsub ⊢
        exact Prod.ext (fracQuot_mk_eq_of_sub_mem hM₁'_prod _ hsub.1) (fracQuot_mk_eq_of_sub_mem rfl _ (show _ ∈ (L₂' : FractionalIdeal (𝓞 F)⁰ F) from hsub.2)) }
  have hJ₁_le : (J₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ ((𝔯 * FractionalIdeal.mk0 F 𝔫₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rw [show J₁ = 𝔯 * FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂ by dsimp [J₁]; rw [hmk0, mul_assoc]]; exact mul_mk0_le _ 𝔫₂
  have hJ₂_le2 : (J₂ : FractionalIdeal (𝓞 F)⁰ F) ≤ ((I₂ * FractionalIdeal.mk0 F 𝔫₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rw [show J₂ = I₂ * FractionalIdeal.mk0 F 𝔫₂ * FractionalIdeal.mk0 F 𝔫₁ by dsimp [I₂, J₂]; rw [show 𝔱 * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯 * FractionalIdeal.mk0 F 𝔫₂ * FractionalIdeal.mk0 F 𝔫₁ = ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ * FractionalIdeal.mk0 F 𝔫₂) * (𝔱 * FractionalIdeal.mk0 F 𝔫₁ * 𝔯) by ac_rfl, inv_mul_cancel, one_mul]]; exact mul_mk0_le _ 𝔫₁
  have hterm : ∀ q : fracQuot 𝔯 J₁ × fracQuot I₂ J₂,
      automorphyFactorSpectral k s 𝒜'.mat z * (evalSignedChar χ₁ (fracQuotRep q.1) 𝔯⁻¹ *
        evalSignedChar χ₂⁻¹ (-(fracQuotRep q.2)) (FractionalIdeal.mk0 F 𝔫₂ * 𝔱⁻¹ * 𝔯⁻¹) *
        partialEis k U J₁ J₂ (fracQuotRep q.1) (fracQuotRep q.2) (𝒜'.mat • z) s) =
      evalSignedChar χ₁ (fracQuotRep (e q).1 * δ - fracQuotRep (e q).2 * γ) 𝔯⁻¹ *
        evalSignedChar χ₂⁻¹ (fracQuotRep (e q).1 * β - fracQuotRep (e q).2 * α) (FractionalIdeal.mk0 F 𝔫₂ * 𝔱⁻¹ * 𝔯⁻¹) *
        partialEis k U L₁' L₂' (fracQuotRep (e q).1) (fracQuotRep (e q).2) z s := fun q ↦ by
    let a₀ := fracQuotRep q.1; let b₀ := fracQuotRep q.2; let u₀ := fracQuotRep (e q).1; let v₀ := fracQuotRep (e q).2
    let hmem := hfwd 1 (hmem1 q.1) (hmem1 q.2)
    have hu_diff : u₀ - (mulR 𝒜'.mat (a₀, b₀)).1 ∈ (L₁' : FractionalIdeal (𝓞 F)⁰ F) := fracQuotRep_mk_sub_mem (J := L₁') rfl (hmem1' hmem.1)
    have hv_diff : v₀ - (mulR 𝒜'.mat (a₀, b₀)).2 ∈ (L₂' : FractionalIdeal (𝓞 F)⁰ F) := fracQuotRep_mk_sub_mem (J := L₂') rfl (hmem1' hmem.2)
    have hmap : ∀ p : F × F, inCosetPair J₁ J₂ a₀ b₀ p ↔ inCosetPair L₁' L₂' u₀ v₀
        (p.1 * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 0 + p.2 * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 0,
         p.1 * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1 + p.2 * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1) := fun p ↦
      ⟨fun hp ↦ by
        have hsub := hfwd (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)) hp.1 (hI₂_prod.symm ▸ hp.2)
        exact ⟨by rw [show p.1 * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 0 + p.2 * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 0 - u₀ = (mulR 𝒜'.mat (p.1 - a₀, p.2 - b₀)).1 - (u₀ - (mulR 𝒜'.mat (a₀, b₀)).1) by dsimp only [mulR]; ring]; exact Submodule.sub_mem _ (hM₁'_prod ▸ hsub.1) hu_diff,
          by rw [show p.1 * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1 + p.2 * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1 - v₀ = (mulR 𝒜'.mat (p.1 - a₀, p.2 - b₀)).2 - (v₀ - (mulR 𝒜'.mat (a₀, b₀)).2) by dsimp only [mulR]; ring]; exact Submodule.sub_mem _ hsub.2 hv_diff⟩,
       fun hp ↦ by
        have h1 := Submodule.add_mem _ hp.1 hu_diff; have h2 := Submodule.add_mem _ hp.2 hv_diff
        simp only [sub_add_sub_cancel] at h1 h2
        have hback := hbwd (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)) (hM₁'_prod ▸ h1) h2
        rw [mulR_sub, show (p.1 * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 0 + p.2 * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 0, p.1 * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1 + p.2 * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1) = mulR 𝒜'.mat (p.1, p.2) from rfl,
          mulR_assoc, mul_inv_cancel, mulR_one, Prod.mk.eta, mulR_assoc, mul_inv_cancel, mulR_one] at hback
        exact ⟨hback.1, hI₂_prod ▸ hback.2⟩⟩
    have hpe : slashSpectral k s 𝒜'.mat (fun w ↦ partialEis k U J₁ J₂ a₀ b₀ w s) z = partialEis k U L₁' L₂' u₀ v₀ z s := by
      rw [partialEis_slashSpectral (eisUnits_finiteIndex (𝔫₁ * 𝔫₂) k) (fun _ h ↦ h.2) 𝒜'.det_pos
        (fun _ hε _ hp ↦ inCosetPair_eisUnits (k := k) (L₁ := J₁) rfl hI₂_prod.symm (u₀ := a₀) (v₀ := b₀) (Quotient.out q.1).2 (Quotient.out q.2).2 hε hp)
        (fun _ hε _ hp ↦ inCosetPair_eisUnits (k := k) (L₂ := L₂') hM₁'_prod.symm rfl (u₀ := u₀) (v₀ := v₀) (Quotient.out (e q).1).2 (Quotient.out (e q).2).2 hε hp) hmap z hks,
        show detNormFactor k 𝒜'.mat * (((|(Algebra.norm ℚ (𝒜'.mat.det : F) : ℝ)| : ℝ) : ℂ) ^ s) = 1 from by simp [detNormFactor, hdet], one_mul]
    have hback_diff := hbwd (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)) (hM₁'_prod ▸ hu_diff) hv_diff
    rw [mulR_sub, mulR_assoc, mul_inv_cancel, mulR_one] at hback_diff; dsimp only [mulR] at hback_diff
    have hchar1 : evalSignedChar χ₁ a₀ 𝔯⁻¹ = evalSignedChar χ₁ (u₀ * δ - v₀ * γ) 𝔯⁻¹ := by
      rw [show u₀ * δ - v₀ * γ = a₀ + (u₀ * δ + v₀ * (-𝒜'.c) - a₀) by change _ = a₀ + (u₀ * δ + v₀ * (-γ) - a₀); ring]
      exact (evalSignedChar_add_mem χ₁ (show a₀ ∈ (𝔯 : FractionalIdeal (𝓞 F)⁰ F) from (Quotient.out q.1).2) (hJ₁_le (by simpa only [hi00, hi10, δ] using hback_diff.1))).symm
    have hchar2 : evalSignedChar χ₂⁻¹ (-b₀) (FractionalIdeal.mk0 F 𝔫₂ * 𝔱⁻¹ * 𝔯⁻¹) = evalSignedChar χ₂⁻¹ (u₀ * β - v₀ * α) (FractionalIdeal.mk0 F 𝔫₂ * 𝔱⁻¹ * 𝔯⁻¹) := by
      rw [hI₂_inv, show u₀ * β - v₀ * α = -b₀ + -(u₀ * (-β) + v₀ * 𝒜'.a - b₀) by change _ = -b₀ + -(u₀ * (-β) + v₀ * α - b₀); ring]
      have hneg2 : -(u₀ * (-β) + v₀ * 𝒜'.a - b₀) ∈ (J₂ : FractionalIdeal (𝓞 F)⁰ F) := by rw [← hI₂_prod]; have h := Submodule.neg_mem _ hback_diff.2; rwa [hi01, hi11] at h
      exact (evalSignedChar_add_mem χ₂⁻¹ (show -b₀ ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F) from Submodule.neg_mem _ (Quotient.out q.2).2) (hJ₂_le2 hneg2)).symm
    dsimp only [slashSpectral] at hpe; rw [mul_left_comm (automorphyFactorSpectral k s 𝒜'.mat z), hpe, hchar1, hchar2]
  have hpe_decomp : ∀ (q₁ : fracQuot M₁' L₁') (q₂ : fracQuot M₂' L₂'),
      partialEis k U L₁' L₂' (fracQuotRep q₁) (fracQuotRep q₂) z s =
        (if fracQuotRep q₁ ∈ (L₁' : FractionalIdeal (𝓞 F)⁰ F) then orbitZetaSum k U L₂' (fracQuotRep q₂) s else 0) +
        (idealCovolume L₂' : ℂ)⁻¹ * (∏ w : InfinitePlace F, xiZeroCont k s (z w).im) * orbitZetaSum k U L₁' (fracQuotRep q₁) (s - 1 / 2) +
        partialEisNonconstCont k U L₁' L₂' (fracQuotRep q₁) (fracQuotRep q₂) z s := fun q₁ q₂ ↦
    partialEis_eq_orbitZeta_add_nonconst hk (eisUnits_finiteIndex (𝔫₁ * 𝔫₂) k) (fun _ h ↦ h.2)
      (fun _ hε ↦ show _ ∈ (L₁' : FractionalIdeal (𝓞 F)⁰ F) from by have h := eisUnits_sub_one_mul_mem (Quotient.out q₁).2 hε; rwa [hM₁'_prod] at h)
      (fun _ hε ↦ eisUnits_sub_one_mul_mem (Quotient.out q₂).2 hε) z hs hks
  have hU0_sum : (∑ q₁ : fracQuot M₁' L₁', ∑ q₂ : fracQuot M₂' L₂',
      evalSignedChar χ₁ (fracQuotRep q₁ * δ - fracQuotRep q₂ * γ) 𝔯⁻¹ *
        evalSignedChar χ₂⁻¹ (fracQuotRep q₁ * β - fracQuotRep q₂ * α) (FractionalIdeal.mk0 F 𝔫₂ * 𝔱⁻¹ * 𝔯⁻¹) *
        (if fracQuotRep q₁ ∈ (L₁' : FractionalIdeal (𝓞 F)⁰ F) then orbitZetaSum k U L₂' (fracQuotRep q₂) s else 0)) =
      ∑ q₂ : fracQuot M₂' L₂', evalSignedChar χ₁ (-(fracQuotRep q₂) * 𝒜'.c) 𝔯⁻¹ *
        evalSignedChar χ₂⁻¹ (-(fracQuotRep q₂) * 𝒜'.a) (FractionalIdeal.mk0 F 𝔫₂ * 𝔱⁻¹ * 𝔯⁻¹) * orbitZetaSum k U L₂' (fracQuotRep q₂) s := by
    have hq1_zero : ∀ q₁ : fracQuot M₁' L₁', fracQuotRep q₁ ∈ (L₁' : FractionalIdeal (𝓞 F)⁰ F) ↔ q₁ = 0 := fun q₁ ↦ by
      conv_rhs => rw [← Quotient.out_eq q₁]
      change _ ↔ Submodule.Quotient.mk (Quotient.out q₁) = 0; rw [Submodule.Quotient.mk_eq_zero]; exact Iff.rfl
    rw [Finset.sum_eq_single (0 : fracQuot M₁' L₁')]
    · refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
      have hu₀_mem : fracQuotRep (0 : fracQuot M₁' L₁') ∈ (L₁' : FractionalIdeal (𝓞 F)⁰ F) := (hq1_zero 0).mpr rfl
      have hu₀_L : fracQuotRep (0 : fracQuot M₁' L₁') ∈ ((M₁' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rw [hM₁'_prod]; exact hu₀_mem
      simp only [hu₀_mem, ↓reduceIte]
      have hback := hbwd (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)) hu₀_L (FractionalIdeal.zero_mem _)
      have hneg := hbwd 1 (FractionalIdeal.zero_mem _) (hmem1 q₂)
      dsimp only [mulR] at hback hneg
      have hc1 : evalSignedChar χ₁ (fracQuotRep (0 : fracQuot M₁' L₁') * δ - fracQuotRep q₂ * γ) 𝔯⁻¹ = evalSignedChar χ₁ (-(fracQuotRep q₂) * 𝒜'.c) 𝔯⁻¹ := by
        rw [show fracQuotRep (0 : fracQuot M₁' L₁') * δ - fracQuotRep q₂ * γ = -(fracQuotRep q₂) * 𝒜'.c + fracQuotRep (0 : fracQuot M₁' L₁') * δ from by change _ - _ * 𝒜'.c = _; ring]
        have hb1 : fracQuotRep (0 : fracQuot M₁' L₁') * δ ∈ (J₁ : FractionalIdeal (𝓞 F)⁰ F) := by have h := hback.1; rwa [hi00, zero_mul, add_zero] at h
        exact evalSignedChar_add_mem χ₁ (by simpa only [hi10, zero_mul, zero_add, mul_neg, neg_mul, Units.val_mul, Units.val_one, mul_one] using hneg.1) (hJ₁_le hb1)
      have hc2 : evalSignedChar χ₂⁻¹ (fracQuotRep (0 : fracQuot M₁' L₁') * β - fracQuotRep q₂ * α) (FractionalIdeal.mk0 F 𝔫₂ * 𝔱⁻¹ * 𝔯⁻¹) =
          evalSignedChar χ₂⁻¹ (-(fracQuotRep q₂) * 𝒜'.a) (FractionalIdeal.mk0 F 𝔫₂ * 𝔱⁻¹ * 𝔯⁻¹) := by
        rw [hI₂_inv, show fracQuotRep (0 : fracQuot M₁' L₁') * β - fracQuotRep q₂ * α = -(fracQuotRep q₂) * 𝒜'.a + fracQuotRep (0 : fracQuot M₁' L₁') * β from by change _ - _ * 𝒜'.a = _; ring]
        have hn2 : -(fracQuotRep q₂) * 𝒜'.a ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F) := by have h := Submodule.neg_mem _ hneg.2; rw [mul_one, hi11, zero_mul, zero_add, ← neg_mul] at h; exact h
        have hb2 : fracQuotRep (0 : fracQuot M₁' L₁') * β ∈ (J₂ : FractionalIdeal (𝓞 F)⁰ F) := by rw [← hI₂_prod]; have h := Submodule.neg_mem _ hback.2; rwa [hi01, zero_mul, add_zero, mul_neg, neg_neg] at h
        exact evalSignedChar_add_mem χ₂⁻¹ hn2 (hJ₂_le2 hb2)
      rw [hc1, hc2]
    · intro q₁ _ hne; simp only [mt (hq1_zero q₁).mp hne, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  dsimp only [slashSpectral, heckeEisClassSum]
  simp_rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
  rw [← Fintype.sum_prod_type', Finset.sum_congr rfl fun q _ ↦ hterm q, Fintype.sum_equiv e _
    (fun q : fracQuot M₁' L₁' × fracQuot M₂' L₂' ↦ evalSignedChar χ₁ (fracQuotRep q.1 * δ - fracQuotRep q.2 * γ) 𝔯⁻¹ *
      evalSignedChar χ₂⁻¹ (fracQuotRep q.1 * β - fracQuotRep q.2 * α) (FractionalIdeal.mk0 F 𝔫₂ * 𝔱⁻¹ * 𝔯⁻¹) *
      partialEis k U L₁' L₂' (fracQuotRep q.1) (fracQuotRep q.2) z s) (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp_rw [hpe_decomp, mul_add, Finset.sum_add_distrib, hU0_sum]; rfl

/-- Spectral slash decomposition of `heckeEisRawS` at a unimodular cusp representative `𝒜'`
(`DK21` eqs. (e:Abijection)–(e:gdef)). -/
theorem heckeEisRawS_slashSpectral_cusp (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (𝒜' : CuspRep F) (hdet : 𝒜'.mat.det = 1)
    (hβ : ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1) ∈
      (periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ :
        FractionalIdeal (𝓞 F)⁰ F))
    (hδ : ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1) ∈
      (FractionalIdeal.mk0 F 𝔫₂ * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ :
        FractionalIdeal (𝓞 F)⁰ F))
    (z : HilbertHalfSpace F) {s : ℂ} (hs : 0 < s.re) (hks : 2 < 2 * s.re + (k : ℝ)) :
    slashSpectral k s 𝒜'.mat (fun w ↦ heckeEisRawS P k χ₁ χ₂ 𝒜'.cl w s) z =
      cuspSlashedU0 P k χ₁ χ₂ 𝒜' s +
        cuspSlashedT0 P k χ₁ χ₂ 𝒜' z s +
        cuspSlashedNonconst P k χ₁ χ₂ 𝒜' z s := by
  let _ : Fintype (ClassGroup (𝓞 F)) := Fintype.ofFinite _
  dsimp only [slashSpectral, heckeEisRawS, cuspSlashedU0, cuspSlashedT0, cuspSlashedNonconst]
  simp_rw [finsum_eq_sum_of_fintype]
  rw [mul_left_comm (automorphyFactorSpectral k s 𝒜'.mat z), Finset.mul_sum]; simp_rw [mul_left_comm (automorphyFactorSpectral k s 𝒜'.mat z)]
  have hclass (c : ClassGroup (𝓞 F)) := heckeEisClassSum_slashSpectral_cusp P hk χ₁ χ₂ 𝒜' hdet hβ hδ (wideClassRep c) z hs hks
  dsimp only [slashSpectral] at hclass; simp_rw [hclass, mul_add, Finset.sum_add_distrib, mul_add]

end TotallyReal

end Lib.HilbertModularForms
