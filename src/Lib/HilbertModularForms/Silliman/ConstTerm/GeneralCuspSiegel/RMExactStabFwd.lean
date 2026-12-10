module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.RMExactStabFwdAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.RMStabHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.TranscendentalPoint
import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
import Lib.HilbertModularForms.Silliman.Rationality.RMLatticeOrbit
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Forward Single-Factor RM Stabilizer Congruences (`RMExactStabFwd`)

Proves `rm_stab_congruences_of_etaU_eq`: if `β ∈ GammaPrincipal P 1 c` fixes `X.ηU τ` at a
transcendental point `τ` (`¬ IsAlgebraic ℚ (τ w₀)`), then `∃ r_u : (𝓞 F)ˣ` with
`(β.det : F) = (r_u : F) ^ 2` such that `β' := scalarUnitGL r_u⁻¹ * β` satisfies `det β' = 1`,
`β' ∈ GammaPrincipal P 𝔨_c c`, and the two 2-adic trace congruences
`Tr(e b' d' u₀²) ∈ 2ℤ` (`u₀ ∈ 𝓞`) and `Tr(e a' c' u₁²) ∈ 2ℤ` (`u₁ ∈ periodIdeal P c`); if moreover
`β` fixes all `muLine` points `![0, muTorsRep t]`, then `β' ∈ Gamma P 𝔫 c`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex FractionalIdeal IsDedekindDomain Limits
  MonoidalCategory CartesianMonoidalCategory NumberField NumberField.InfinitePlace Over
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.Rationality
  New New.LineBundle New.ThetaTori New.Variety
open scoped Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section Forward

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Forward Single-Factor RM Stabilizer Theorem**: if `β ∈ GammaPrincipal P 1 c` fixes `X.ηU τ` at
a transcendental point `τ`, then `det β = r_u ^ 2` for some `r_u : (𝓞 F)ˣ`, and
`β' := scalarUnitGL r_u⁻¹ * β` satisfies `det β' = 1`, `β' ∈ GammaPrincipal P 𝔨_c c`, the two
2-adic trace congruences, and `β' ∈ Gamma P 𝔫 c` whenever `β` also fixes all `muLine` points. -/
theorem rm_stab_congruences_of_etaU_eq
    (P : PolarizationData F) (c : NarrowClassGroup F) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice (P.t c) p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    [Finite (RMLevelIndex (P.t c) e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure (P.t c) he hn hr hr1 i ιO}
    (X : RMConcreteFamily (P.t c) he hn hr hr1 i ιO C)
    (w₀ : InfinitePlace F) {β : GL (Fin 2) F} (hβ : β ∈ GammaPrincipal P 1 c)
    {τ : HilbertHalfSpace F} (hτ : ¬ IsAlgebraic ℚ (τ w₀ : ℂ))
    (hη : X.ηU (β • τ) = X.ηU τ) :
    let L := r ^ i * (r * r * n)
    have hL : L ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne')
      (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
    have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
    ∃ r_u : (𝓞 F)ˣ,
      (β.det : F) = (algebraMap (𝓞 F) F r_u) ^ 2 ∧
      let β' := scalarUnitGL r_u⁻¹ * β
      (β'.det : F) = 1 ∧
      β' ∈ GammaPrincipal P (rmLevelIdeal (P.t c) he.1 he0 hL) c ∧
      (∀ u₀ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F),
        ∃ m : ℤ, Algebra.trace ℚ F
          (e * ((β' : Matrix (Fin 2) (Fin 2) F) 0 1 * (β' : Matrix (Fin 2) (Fin 2) F) 1 1) * u₀ ^ 2) = 2 * m) ∧
      (∀ u₁ ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F),
        ∃ m : ℤ, Algebra.trace ℚ F
          (e * ((β' : Matrix (Fin 2) (Fin 2) F) 0 0 * (β' : Matrix (Fin 2) (Fin 2) F) 1 0) * u₁ ^ 2) = 2 * m) ∧
      (∀ 𝔫 : (Ideal (𝓞 F))⁰,
        (∀ t : MuTorsIdx P 𝔫 c,
          ((X.u (β • τ)).expMap (rmPeriodMap (β • τ) ![0, muTorsRep t])).left ≫
              (X.toFamily (X.ηU (β • τ))).left =
            ((X.u τ).expMap (rmPeriodMap τ ![0, muTorsRep t])).left ≫
              (X.toFamily (X.ηU τ)).left) →
        β' ∈ Gamma P 𝔫 c) := by
  classical
  let N := r * r * n; let L := r ^ i * N
  have hN_odd : Odd N := (hr.mul hr).mul hn
  have hN : N ≠ 0 := hN_odd.pos.ne'
  have hL : L ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hfib_sec (τ' : HilbertHalfSpace F) (ω : RMLevelIndex (P.t c) e L) :
      (X.u τ').expMap (rmLevelLift (P.t c) e L τ' ω) = X.fiberSections (X.ηU τ') ω := by
    apply (isGroupBaseChange_counit (O := 𝓞 F) (X.ηU τ')).pointEquiv.injective
    rw [← X.σ_at ω τ']; apply OverMorphism.ext
    simpa [IsGroupBaseChange.pointEquiv_apply, RMConcreteFamily.fiberSections] using
      ((isGroupBaseChange_counit (O := 𝓞 F) (X.ηU τ')).pullSection_comp (X.σ ω)).symm
  obtain ⟨Φ, hΦ_comm, hΦ_lat, hΦ_rf, hΦ_χ, hΦ_sec, hΦ_pt⟩ :=
    rm_same_fiber_map X hη (X.u τ) (X.u (β • τ)) (X.u_smul τ) (X.u_smul (β • τ))
      (X.u_theta τ) (X.u_theta (β • τ))
      (rmLevelLift (P.t c) e L τ) (rmLevelLift (P.t c) e L (β • τ))
      (hfib_sec τ) (hfib_sec (β • τ))
  obtain ⟨a₁, b₁, c₁, d₁, ha₁, hb₁, -, -, hM⟩ :=
    exists_matrix_of_lattice_map (P.t c) Φ hΦ_comm fun z hz ↦
      X.u_lattice (β • τ) ▸ hΦ_lat z ((X.u_lattice τ).symm ▸ hz)
  obtain ⟨hβ_pos, hβ00, -, hβ01, hβ10, hβ11, -, ⟨u_det, hu_det⟩⟩ :=
    (mem_GammaPrincipal_iff P 1 c).mp hβ
  simp only [Submonoid.coe_one, Ideal.one_eq_top, coeIdeal_top, mul_one] at hβ01 hβ10
  let p_F := a₁ * (β : Matrix (Fin 2) (Fin 2) F) 0 0 + b₁ * (β : Matrix (Fin 2) (Fin 2) F) 1 0
  let q_F := a₁ * (β : Matrix (Fin 2) (Fin 2) F) 0 1 + b₁ * (β : Matrix (Fin 2) (Fin 2) F) 1 1
  let s_F := c₁ * (β : Matrix (Fin 2) (Fin 2) F) 0 0 + d₁ * (β : Matrix (Fin 2) (Fin 2) F) 1 0
  let t_F := c₁ * (β : Matrix (Fin 2) (Fin 2) F) 0 1 + d₁ * (β : Matrix (Fin 2) (Fin 2) F) 1 1
  have hM_mul (w : InfinitePlace F) :
      Φ (fun _ ↦ 1) w * UpperHalfPlane.denom (toGLReal w β) (τ w) * (τ w : ℂ) =
        (realEmb w p_F : ℂ) * (τ w : ℂ) + (realEmb w q_F : ℂ) ∧
      Φ (fun _ ↦ 1) w * UpperHalfPlane.denom (toGLReal w β) (τ w) =
        (realEmb w s_F : ℂ) * (τ w : ℂ) + (realEmb w t_F : ℂ) := by
    have hden_eq : UpperHalfPlane.denom (toGLReal w β) (τ w) =
        (realEmb w ((β : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) * (τ w : ℂ) +
          (realEmb w ((β : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ) := rfl
    have hsm : ((β • τ) w : ℂ) * UpperHalfPlane.denom (toGLReal w β) (τ w) =
        (realEmb w ((β : Matrix (Fin 2) (Fin 2) F) 0 0) : ℂ) * (τ w : ℂ) +
          (realEmb w ((β : Matrix (Fin 2) (Fin 2) F) 0 1) : ℂ) :=
      ((eq_div_iff (UpperHalfPlane.denom_ne_zero _ _)).mp
        (UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hβ_pos w) (τ w)))
    obtain ⟨h1, h2⟩ := hM w
    refine ⟨?_, ?_⟩
    · rw [mul_right_comm, h1, add_mul, mul_assoc, hsm, hden_eq]
      simp only [p_F, q_F, map_add, map_mul, Complex.ofReal_add, Complex.ofReal_mul]; ring
    · rw [h2, add_mul, mul_assoc, hsm, hden_eq]
      simp only [s_F, t_F, map_add, map_mul, Complex.ofReal_add, Complex.ofReal_mul]; ring
  obtain ⟨hs0, htp, -⟩ := eq_zero_of_quad_eq_zero_of_not_isAlgebraic w₀ hτ
      (A := s_F) (B := t_F - p_F) (C := -q_F) <| by
    obtain ⟨h1, h2⟩ := hM_mul w₀
    simp only [map_sub, map_neg, Complex.ofReal_sub, Complex.ofReal_neg]
    linear_combination h2.symm * (τ w₀ : ℂ) + h1
  have hΦ_eq : Φ = rmMoebiusMap p_F β τ := by
    ext z w; rw [apply_eq_mul_of_comm_rmIntAction Φ hΦ_comm z w]
    simp only [rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    congr 1
    have h2 := (hM_mul w).2
    rw [hs0, map_zero, Complex.ofReal_zero, zero_mul, zero_add, sub_eq_zero.mp htp] at h2
    exact (eq_div_iff (UpperHalfPlane.denom_ne_zero _ _)).mpr h2
  have hdet_eq : (β.det : F) = p_F ^ 2 :=
    det_eq_sq_of_riemannForm_eq he0 hN hβ_pos (by simpa only [hΦ_eq] using hΦ_rf)
  have hp_int : p_F ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 := FractionalIdeal.mul_mem_mul ha₁ hβ00; rw [mul_one] at h1
    rw [← coe_periodIdeal P c] at hb₁
    have h2 := FractionalIdeal.mul_mem_mul hb₁ hβ10
    rw [mul_inv_cancel₀ (periodIdeal P c).ne_zero] at h2
    exact ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem h1 h2
  obtain ⟨r₀, hr₀⟩ := (mem_one_iff (𝓞 F)⁰).mp hp_int
  have hr₀_mul : r₀ * (r₀ * (u_det⁻¹ : (𝓞 F)ˣ)) = 1 := by
    apply IsFractionRing.injective (𝓞 F) F
    have hd : algebraMap (𝓞 F) F u_det = (β.det : F) := congrArg Units.val hu_det
    have hdi : algebraMap (𝓞 F) F (u_det⁻¹ : (𝓞 F)ˣ) * algebraMap (𝓞 F) F u_det = 1 := by
      exact_mod_cast Units.inv_mul u_det
    rw [map_mul, map_mul, map_one, ← mul_assoc, hr₀, ← sq, ← hdet_eq, ← hd, mul_comm, hdi]
  let r_u : (𝓞 F)ˣ := ⟨r₀, r₀ * (u_det⁻¹ : (𝓞 F)ˣ), hr₀_mul, by rwa [mul_comm]⟩
  let β' : GL (Fin 2) F := scalarUnitGL r_u⁻¹ * β
  have hβ'_det : (β'.det : F) = 1 := by
    dsimp only [β']
    rw [map_mul, Units.val_mul, scalarUnitGL, scalarGLF_det, hdet_eq, ← hr₀, ← mul_pow]
    have : algebraMap (𝓞 F) F (r_u⁻¹ : (𝓞 F)ˣ) * algebraMap (𝓞 F) F r_u = 1 := by
      exact_mod_cast Units.inv_mul r_u
    change (algebraMap (𝓞 F) F (r_u⁻¹ : (𝓞 F)ˣ) * algebraMap (𝓞 F) F r_u) ^ 2 = 1
    rw [this, one_pow]
  have hβ'_gp1 : β' ∈ GammaPrincipal P 1 c :=
    mul_mem (scalarUnitGL_mem_gammaPrincipal_one P c r_u⁻¹) hβ
  obtain ⟨hβ'_pos, ha', -, hb', hc', hd', -, -⟩ := (mem_GammaPrincipal_iff P 1 c).mp hβ'_gp1
  simp only [Submonoid.coe_one, Ideal.one_eq_top, coeIdeal_top, mul_one] at hb' hc'
  let B'i : Matrix (Fin 2) (Fin 2) F := ((β'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
  have hβ'_inv_coe : B'i = p_F • ((β⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
    have hinv : β'⁻¹ = β⁻¹ * scalarUnitGL r_u := by
      dsimp only [β', scalarUnitGL, scalarGLF]; rw [mul_inv_rev, ← map_inv, ← map_inv, inv_inv]
    dsimp only [B'i]
    rw [hinv, Units.val_mul, scalarUnitGL, scalarGLF_coe, Matrix.mul_smul, Matrix.mul_one]
    change (algebraMap (𝓞 F) F r_u) • _ = p_F • _
    rw [hr₀]
  have hΦ_pm (u : Fin 2 → F) :
      Φ (rmPeriodMap τ u) = rmPeriodMap (β • τ) (u ᵥ* B'i) := by
    rw [hΦ_eq, rmMoebiusMap_rmPeriodMap _ hβ_pos, ← Matrix.coe_units_inv, hβ'_inv_coe, Matrix.vecMul_smul]
  have hlat_sub_of_vec {u : Fin 2 → F} (h : Φ (rmPeriodMap τ u) - rmPeriodMap (β • τ) u ∈
      (X.u (β • τ)).lattice) :
      u ᵥ* B'i - u ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [X.u_lattice (β • τ), hΦ_pm, ← map_sub] at h
    exact rmPeriodMap_mem_rmLattice_iff.mp h
  let a' := (β' : Matrix (Fin 2) (Fin 2) F) 0 0; let b' := (β' : Matrix (Fin 2) (Fin 2) F) 0 1
  let c' := (β' : Matrix (Fin 2) (Fin 2) F) 1 0; let d' := (β' : Matrix (Fin 2) (Fin 2) F) 1 1
  have hvm_0 (x : F) : ![x, 0] ᵥ* B'i = ![x * d', x * (-b')] := by
    ext j; dsimp only [B'i]; rw [inv_of_det_one hβ'_det]; fin_cases j <;>
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, b', d']
  have hvm_1 (y : F) : ![0, y] ᵥ* B'i = ![y * (-c'), y * a'] := by
    ext j; dsimp only [B'i]; rw [inv_of_det_one hβ'_det]; fin_cases j <;>
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, a', c']
  have hsub_of_dual {x y : F} (hx : x ∈ rmDualIdeal0 (P.t c) e L) (hy : y ∈ rmDualIdeal1 e L) :
      ![x, y] ᵥ* B'i - ![x, y] ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
    let ω : RMLevelIndex (P.t c) e L :=
      (Submodule.Quotient.mk ⟨x, hx⟩, Submodule.Quotient.mk ⟨y, hy⟩)
    let u_ω := rmLevelLiftVec (P.t c) e L ω
    have hω : u_ω ᵥ* B'i - u_ω ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) :=
      hlat_sub_of_vec (by
        dsimp only [u_ω]
        rw [← rmLevelLift_eq_rmPeriodMap, ← rmLevelLift_eq_rmPeriodMap]
        exact hΦ_sec ω)
    have hd := sub_rmLevelLift_mem_polLattice P c e L hx hy
    have hd' : (![x, y] - u_ω) ᵥ* B'i ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) :=
      vecMul_mem_polLattice_of_gammaPrincipal_one P c (Subgroup.inv_mem _ hβ'_gp1) hd
    have heq : ![x, y] ᵥ* B'i - ![x, y] =
        (u_ω ᵥ* B'i - u_ω) + ((![x, y] - u_ω) ᵥ* B'i - (![x, y] - u_ω)) := by
      rw [Matrix.sub_vecMul]; abel
    rw [heq]
    exact (polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F)).add_mem hω
      ((polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F)).sub_mem hd' hd)
  let 𝔨 := rmLevelIdeal (P.t c) he.1 he0 hL
  have h𝔨0 : (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := coeIdeal_nz_ne_zero 𝔨
  have h𝔟0 : (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := (periodIdeal P c).ne_zero
  refine ⟨r_u, by rw [hdet_eq, hr₀], hβ'_det, ?_, ?_, ?_, ?_⟩
  · -- `β' ∈ GammaPrincipal P 𝔨 c`
    have hd'_sub : d' - 1 ∈ (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa [inv_inv] using mem_inv_mul_of_forall_mul_mem (inv_ne_zero h𝔨0)
        (J := (1 : FractionalIdeal (𝓞 F)⁰ F)) fun x hx ↦ by
        have h := (mem_polarizationLattice.mp
          (hsub_of_dual ((mem_inv_rmLevelIdeal_iff _ he.1 he0 hL x).mp hx) (ZeroMemClass.zero_mem _))).1
        rw [hvm_0] at h; simpa [mul_sub] using h
    have hb'_mem : b' ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) * (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hn : -b' ∈ ((𝔨.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹)⁻¹ * (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) :=
        mem_inv_mul_of_forall_mul_mem (inv_ne_zero h𝔨0) fun x hx ↦ by
          have h := (mem_polarizationLattice.mp
            (hsub_of_dual ((mem_inv_rmLevelIdeal_iff _ he.1 he0 hL x).mp hx) (ZeroMemClass.zero_mem _))).2
          rw [hvm_0, ← coe_periodIdeal P c] at h; simpa using h
      rw [inv_inv, mul_comm] at hn
      exact neg_neg b' ▸ ((periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) * (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F)).1.neg_mem hn
    have hc'_mem : c' ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hn : -c' ∈ ((𝔨.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
          (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F))⁻¹ * (1 : FractionalIdeal (𝓞 F)⁰ F) :=
        mem_inv_mul_of_forall_mul_mem (mul_ne_zero (inv_ne_zero h𝔨0) h𝔟0) fun y hy ↦ by
          have h := (mem_polarizationLattice.mp
            (hsub_of_dual (ZeroMemClass.zero_mem _) ((mem_inv_rmLevelIdeal_mul_period_iff P c he.1 he0 hL y).mp hy))).1
          rw [hvm_1] at h; simpa using h
      rw [mul_inv, inv_inv, mul_one, mul_comm] at hn
      exact neg_neg c' ▸ ((periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F)).1.neg_mem hn
    have ha'_sub : a' - 1 ∈ (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hn : a' - 1 ∈ ((𝔨.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
          (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F))⁻¹ *
          (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) :=
        mem_inv_mul_of_forall_mul_mem (mul_ne_zero (inv_ne_zero h𝔨0) h𝔟0) fun y hy ↦ by
          have h := (mem_polarizationLattice.mp
            (hsub_of_dual (ZeroMemClass.zero_mem _) ((mem_inv_rmLevelIdeal_mul_period_iff P c he.1 he0 hL y).mp hy))).2
          rw [hvm_1, ← coe_periodIdeal P c] at h; simpa [mul_sub] using h
      rwa [mul_inv, inv_inv, mul_assoc, inv_mul_cancel₀ h𝔟0, mul_one] at hn
    exact (mem_GammaPrincipal_iff P 𝔨 c).mpr
      ⟨hβ'_pos, ha', ha'_sub, hb'_mem, hc'_mem, hd', hd'_sub,
        ⟨1, Units.ext (by change (1 : F) = (β'.det : F); exact hβ'_det.symm)⟩⟩
  · -- `Tr(e * (b' * d') * u₀ ^ 2) ∈ 2ℤ`
    intro u₀ hu₀
    have hu_lat : rmPeriodMap τ ![u₀, 0] ∈ (X.u τ).lattice := by
      rw [X.u_lattice τ]; exact ⟨![u₀, 0], mem_polarizationLattice.mpr ⟨hu₀, FractionalIdeal.zero_mem _⟩, rfl⟩
    have hmul := hΦ_χ _ hu_lat; rw [hΦ_pm, hvm_0] at hmul
    have hmem : e * (b' * d') * u₀ ^ 2 ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have h1 := FractionalIdeal.mul_mem_mul hb'
        (FractionalIdeal.mul_mem_mul hd' (FractionalIdeal.mul_mem_mul hu₀ hu₀))
      rw [mul_one, mul_one, mul_one] at h1
      simpa [sq, mul_assoc] using e_mul_period_le_dual P c he.1 h1
    have harg : e * ((u₀ * d') * (u₀ * (-b')) - u₀ * 0) = -(e * (b' * d') * u₀ ^ 2) := by ring
    obtain ⟨m₀, hm₀⟩ := trace_mem_int_of_mem_dual hmem
    obtain ⟨m, hm⟩ := trace_even_of_rmMultiplier_eq hN_odd hmul
      ⟨-m₀, by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [harg, map_neg, hm₀]; push_cast; rfl⟩
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm
    exact ⟨-m, by change Algebra.trace ℚ F (e * (b' * d') * u₀ ^ 2) = _; rw [harg, map_neg] at hm; push_cast; linarith⟩
  · -- `Tr(e * (a' * c') * u₁ ^ 2) ∈ 2ℤ`
    intro u₁ hu₁
    have hu_lat : rmPeriodMap τ ![0, u₁] ∈ (X.u τ).lattice := by
      rw [X.u_lattice τ]
      exact ⟨![0, u₁], mem_polarizationLattice.mpr
        ⟨FractionalIdeal.zero_mem _, (coe_periodIdeal P c) ▸ hu₁⟩, rfl⟩
    have hmul := hΦ_χ _ hu_lat; rw [hΦ_pm, hvm_1] at hmul
    have hmem : e * (a' * c') * u₁ ^ 2 ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have h1 := FractionalIdeal.mul_mem_mul ha'
        (FractionalIdeal.mul_mem_mul hc' (FractionalIdeal.mul_mem_mul hu₁ hu₁))
      rw [one_mul, ← mul_assoc, inv_mul_cancel₀ h𝔟0, one_mul] at h1
      simpa [sq, mul_assoc] using e_mul_period_le_dual P c he.1 h1
    have harg : e * ((u₁ * (-c')) * (u₁ * a') - 0 * u₁) = -(e * (a' * c') * u₁ ^ 2) := by ring
    obtain ⟨m₀, hm₀⟩ := trace_mem_int_of_mem_dual hmem
    obtain ⟨m, hm⟩ := trace_even_of_rmMultiplier_eq hN_odd hmul
      ⟨-m₀, by dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [harg, map_neg, hm₀]; push_cast; rfl⟩
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm
    exact ⟨-m, by change Algebra.trace ℚ F (e * (a' * c') * u₁ ^ 2) = _; rw [harg, map_neg] at hm; push_cast; linarith⟩
  · -- `muLine` invariance ⇒ `β' ∈ Gamma P 𝔫 c`
    intro 𝔫 hmu
    have h𝔫0 : (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := coeIdeal_nz_ne_zero 𝔫
    have hsub_mu (y : F) (hy : y ∈ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
        (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)) :
        ![0, y] ᵥ* B'i - ![0, y] ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
      have hys : y ∈ muTorsSubmod P 𝔫 c := (mem_muTorsSubmod_iff_mem_inv_mul P 𝔫 c y).mpr hy
      let t : MuTorsIdx P 𝔫 c := Submodule.Quotient.mk ⟨y, hys⟩
      have ht := hlat_sub_of_vec (hΦ_pt _ _ (hmu t))
      have hdiff_y : y - muTorsRep t ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
        have hq : Submodule.Quotient.mk (⟨y, hys⟩ : muTorsSubmod P 𝔫 c) =
            Submodule.Quotient.mk (Submodule.Quotient.mk_surjective _ t).choose :=
          (Submodule.Quotient.mk_surjective _ t).choose_spec.symm
        rw [coe_periodIdeal P c]
        exact (Submodule.Quotient.eq ((muTorsDualIdeal P c).submoduleOf (muTorsSubmod P 𝔫 c))).mp hq
      have hd : ![0, y] - ![0, muTorsRep t] ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) :=
        mem_polarizationLattice.mpr ⟨by simp, by
          change y - muTorsRep t ∈ _; rwa [← coe_periodIdeal P c]⟩
      have hd' : (![0, y] - ![0, muTorsRep t]) ᵥ* B'i ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) :=
        vecMul_mem_polLattice_of_gammaPrincipal_one P c (Subgroup.inv_mem _ hβ'_gp1) hd
      have heq : ![0, y] ᵥ* B'i - ![0, y] =
          (![0, muTorsRep t] ᵥ* B'i - ![0, muTorsRep t]) +
            ((![0, y] - ![0, muTorsRep t]) ᵥ* B'i - (![0, y] - ![0, muTorsRep t])) := by
        rw [Matrix.sub_vecMul]; abel
      rw [heq]
      exact (polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F)).add_mem ht
        ((polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F)).sub_mem hd' hd)
    have hc'_𝔫 : c' ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hn : -c' ∈ ((𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
          (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F))⁻¹ * (1 : FractionalIdeal (𝓞 F)⁰ F) :=
        mem_inv_mul_of_forall_mul_mem (mul_ne_zero (inv_ne_zero h𝔫0) h𝔟0) fun y hy ↦ by
          have h := (mem_polarizationLattice.mp (hsub_mu y hy)).1
          rw [hvm_1] at h; simpa using h
      rw [mul_inv, inv_inv, mul_one, mul_comm] at hn
      exact neg_neg c' ▸ ((periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)).1.neg_mem hn
    have ha'_𝔫 : a' - 1 ∈ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hn : a' - 1 ∈ ((𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
          (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F))⁻¹ *
          (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) :=
        mem_inv_mul_of_forall_mul_mem (mul_ne_zero (inv_ne_zero h𝔫0) h𝔟0) fun y hy ↦ by
          have h := (mem_polarizationLattice.mp (hsub_mu y hy)).2
          rw [hvm_1, ← coe_periodIdeal P c] at h; simpa [mul_sub] using h
      rwa [mul_inv, inv_inv, mul_assoc, inv_mul_cancel₀ h𝔟0, mul_one] at hn
    have hd'_𝔫 : d' - 1 ∈ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hdet1 : a' * d' - b' * c' = 1 := by
        rw [← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply, hβ'_det]
      have hid : d' - 1 = (-(a' - 1)) * d' + b' * c' := by linear_combination hdet1
      rw [hid]
      have h1 := FractionalIdeal.mul_mem_mul ((𝔫.1 : FractionalIdeal (𝓞 F)⁰ F).1.neg_mem ha'_𝔫) hd'
      rw [mul_one] at h1
      have h2 := FractionalIdeal.mul_mem_mul hb' hc'_𝔫
      rw [mul_inv_cancel_left₀ h𝔟0] at h2
      exact ((𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem h1 h2
    exact (mem_Gamma_iff P 𝔫 c).mpr
      ⟨hβ'_pos, ha', hb', hc'_𝔫, hd', hd'_𝔫,
        ⟨1, Units.ext (by change (1 : F) = (β'.det : F); exact hβ'_det.symm)⟩⟩

end Forward

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
