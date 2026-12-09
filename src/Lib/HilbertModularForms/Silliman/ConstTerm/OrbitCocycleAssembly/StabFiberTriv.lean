module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.RMExactStabFwdAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.RMStabHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.TranscendentalPoint
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitCoreEquiv
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLinEvalAux
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.TwoObjEtaleComplex
import Lib.HilbertModularForms.Silliman.Rationality.GammaPrincipalLevels
import Lib.HilbertModularForms.Silliman.Rationality.RMLatticeOrbit
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weight-1 Fiber Trivialization Change Under Normalized `Γ_stab` Elements

Proves:
1. `two_notMem_rmLevelIdeal`: for `3 ≤ L`, `(2 : F) ∉ rmLevelIdeal 𝔠 he he0 hL`.
2. `stab_eqToHom_expMap`: for `β' ∈ GammaPrincipal P 𝔨 c` with `det β' = 1` and `X.ηU (β' • τ) = X.ηU τ`
   at a transcendental `τ`, the fiber identification is given by `rmMoebiusMap 1 β' τ`.
3. `stab_fiberTriv_change`: the analogue of `orbitCore_fiberTriv_change` for such `β'`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory FractionalIdeal MonoidalCategory NumberField
  NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.Variety
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly

section StabFiberTriv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- `2` does not lie in `rmLevelIdeal 𝔠 he he0 hL` when `3 ≤ L`. -/
theorem two_notMem_rmLevelIdeal (𝔠 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F}
    (he : e ∈ (𝔠 : FractionalIdeal (𝓞 F)⁰ F)) (he0 : e ≠ 0) {L : ℕ} (hL : L ≠ 0) (hL3 : 3 ≤ L) :
    (2 : F) ∉ ((rmLevelIdeal 𝔠 he he0 hL).1 : FractionalIdeal (𝓞 F)⁰ F) := by
  intro h2
  have hle : ((rmLevelIdeal 𝔠 he he0 hL).1 : FractionalIdeal (𝓞 F)⁰ F) ≤
      spanSingleton (𝓞 F)⁰ (L : F) := by
    rw [coe_rmLevelIdeal, map_mul, mul_assoc]
    have hec : spanSingleton (𝓞 F)⁰ e * (𝔠 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ ≤ 1 := by
      calc spanSingleton (𝓞 F)⁰ e * (𝔠 : FractionalIdeal (𝓞 F)⁰ F)⁻¹
          ≤ (𝔠 : FractionalIdeal (𝓞 F)⁰ F) * (𝔠 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
            gcongr; exact spanSingleton_le_iff_mem.mpr he
        _ = 1 := mul_inv_cancel₀ 𝔠.ne_zero
    calc spanSingleton (𝓞 F)⁰ (L : F) * (spanSingleton (𝓞 F)⁰ e * (𝔠 : FractionalIdeal (𝓞 F)⁰ F)⁻¹)
        ≤ spanSingleton (𝓞 F)⁰ (L : F) * 1 := by gcongr
      _ = spanSingleton (𝓞 F)⁰ (L : F) := mul_one _
  obtain ⟨a, ha⟩ := (mem_spanSingleton (𝓞 F)⁰).mp (hle h2)
  have hmul : (a : F) * (L : F) = (2 : F) := by simpa [Algebra.smul_def] using ha
  have hn := congrArg (Algebra.norm ℚ) hmul
  rw [map_mul, show Algebra.norm ℚ (a : F) = (Algebra.norm ℤ a : ℚ) from (Algebra.coe_norm_int a).symm,
    show (L : F) = algebraMap ℚ F (L : ℚ) by simp, Algebra.norm_algebraMap,
    show (2 : F) = algebraMap ℚ F (2 : ℚ) by simp, Algebra.norm_algebraMap] at hn
  let g := Module.finrank ℚ F
  have hg_pos : 0 < g := Module.finrank_pos
  have hz : Algebra.norm ℤ a * (L : ℤ) ^ g = (2 : ℤ) ^ g := by exact_mod_cast hn
  have hle_z : (L : ℤ) ^ g ≤ (2 : ℤ) ^ g :=
    Int.le_of_dvd (by positivity) ⟨Algebra.norm ℤ a, by rw [mul_comm]; exact hz.symm⟩
  have hle_n : L ^ g ≤ 2 ^ g := by exact_mod_cast hle_z
  have hL2 : L ≤ 2 := (Nat.pow_le_pow_iff_left hg_pos.ne').mp hle_n
  omega

private lemma expMap_eq_of_same_fiber_pt
    {𝔠 : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice 𝔠 p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex 𝔠 e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure 𝔠 he hn hr hr1 i ιO} (X : RMConcreteFamily 𝔠 he hn hr hr1 i ιO C)
    {η₁ η₂ : Spec (.of ℂ) ⟶ X.U_ab.toScheme} (hη : η₂ = η₁)
    (u₁ : Uniformisation (X.fiber η₁) (RMComplexSpace F))
    (u₂ : Uniformisation (X.fiber η₂) (RMComplexSpace F))
    (Φ : RMComplexSpace F →L[ℂ] RMComplexSpace F)
    (hpt : ∀ z₁ z₂, (u₂.expMap z₂).left ≫ (X.toFamily η₂).left =
      (u₁.expMap z₁).left ≫ (X.toFamily η₁).left → Φ z₁ - z₂ ∈ u₂.lattice)
    (z : RMComplexSpace F) :
    u₁.expMap z ≫ eqToHom (congrArg X.fiber hη.symm) = u₂.expMap (Φ z) := by
  subst hη
  rw [eqToHom_refl, Category.comp_id]
  obtain ⟨z₂, hz₂⟩ := u₂.surjective (u₁.expMap z)
  have hlat : Φ z - z₂ ∈ u₂.lattice := hpt z z₂ (by rw [hz₂])
  have h0 : u₂.expMap (Φ z) - u₂.expMap z₂ = 0 := by
    rw [← map_sub]; exact (u₂.eq_zero_iff _).mp hlat
  exact hz₂.symm.trans (sub_eq_zero.mp h0).symm

/-- For `β' ∈ GammaPrincipal P (rmLevelIdeal ...) c` with `det β' = 1` and `X.ηU (β' • τ) = X.ηU τ`
at a transcendental `τ`, the fiber identification maps `z ↦ rmMoebiusMap 1 β' τ z`. -/
theorem stab_eqToHom_expMap
    (P : PolarizationData F) (c : NarrowClassGroup F) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice (P.t c) p0 e) {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (i : ℕ)
    [Finite (RMLevelIndex (P.t c) e (r ^ i * (r * r * 1)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure (P.t c) he odd_one hr (by omega) i ιO}
    (X : RMConcreteFamily (P.t c) he odd_one hr (by omega) i ιO C)
    (w₀ : InfinitePlace F) {β' : GL (Fin 2) F} (hdet : (β'.det : F) = 1)
    (hgp : β' ∈ GammaPrincipal P (rmLevelIdeal (P.t c) he.1
      (ne_zero_of_isTotallyPositive he.2.1)
      (mul_ne_zero (pow_ne_zero i hr.pos.ne')
        (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') one_ne_zero))) c)
    {τ : HilbertHalfSpace F} (hτ : ¬ IsAlgebraic ℚ (τ w₀ : ℂ))
    (hη : X.ηU (β' • τ) = X.ηU τ) (z : RMComplexSpace F) :
    (X.u τ).expMap z ≫ eqToHom (congrArg X.fiber hη.symm) =
      (X.u (β' • τ)).expMap (rmMoebiusMap 1 β' τ z) := by
  classical
  let N := r * r * 1; let L := r ^ i * N
  have hN : N ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') one_ne_zero
  have hL : L ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  let 𝔨 := rmLevelIdeal (P.t c) he.1 he0 hL
  have hfib_sec (τ' : HilbertHalfSpace F) (ω : RMLevelIndex (P.t c) e L) :
      (X.u τ').expMap (rmLevelLift (P.t c) e L τ' ω) = X.fiberSections (X.ηU τ') ω := by
    apply (isGroupBaseChange_counit (O := 𝓞 F) (X.ηU τ')).pointEquiv.injective
    rw [← X.σ_at ω τ']; apply OverMorphism.ext
    simpa [IsGroupBaseChange.pointEquiv_apply, RMConcreteFamily.fiberSections] using
      ((isGroupBaseChange_counit (O := 𝓞 F) (X.ηU τ')).pullSection_comp (X.σ ω)).symm
  obtain ⟨Φ, hΦ_comm, hΦ_lat, hΦ_rf, -, hΦ_sec, hΦ_pt⟩ :=
    rm_same_fiber_map X hη (X.u τ) (X.u (β' • τ)) (X.u_smul τ) (X.u_smul (β' • τ))
      (X.u_theta τ) (X.u_theta (β' • τ))
      (rmLevelLift (P.t c) e L τ) (rmLevelLift (P.t c) e L (β' • τ))
      (hfib_sec τ) (hfib_sec (β' • τ))
  obtain ⟨a₁, b₁, c₁, d₁, -, -, -, -, hM⟩ :=
    exists_matrix_of_lattice_map (P.t c) Φ hΦ_comm fun y hy ↦
      X.u_lattice (β' • τ) ▸ hΦ_lat y ((X.u_lattice τ).symm ▸ hy)
  obtain ⟨hβ_pos, -, -, -, -, -, hβ11_sub, -⟩ := (mem_GammaPrincipal_iff P 𝔨 c).mp hgp
  let p_F := a₁ * (β' : Matrix (Fin 2) (Fin 2) F) 0 0 + b₁ * (β' : Matrix (Fin 2) (Fin 2) F) 1 0
  let q_F := a₁ * (β' : Matrix (Fin 2) (Fin 2) F) 0 1 + b₁ * (β' : Matrix (Fin 2) (Fin 2) F) 1 1
  let s_F := c₁ * (β' : Matrix (Fin 2) (Fin 2) F) 0 0 + d₁ * (β' : Matrix (Fin 2) (Fin 2) F) 1 0
  let t_F := c₁ * (β' : Matrix (Fin 2) (Fin 2) F) 0 1 + d₁ * (β' : Matrix (Fin 2) (Fin 2) F) 1 1
  have hM_mul (w : InfinitePlace F) :
      Φ (fun _ ↦ 1) w * UpperHalfPlane.denom (toGLReal w β') (τ w) * (τ w : ℂ) =
        (realEmb w p_F : ℂ) * (τ w : ℂ) + (realEmb w q_F : ℂ) ∧
      Φ (fun _ ↦ 1) w * UpperHalfPlane.denom (toGLReal w β') (τ w) =
        (realEmb w s_F : ℂ) * (τ w : ℂ) + (realEmb w t_F : ℂ) := by
    have hden_eq : UpperHalfPlane.denom (toGLReal w β') (τ w) =
        (realEmb w ((β' : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) * (τ w : ℂ) +
          (realEmb w ((β' : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ) := rfl
    have hsm : ((β' • τ) w : ℂ) * UpperHalfPlane.denom (toGLReal w β') (τ w) =
        (realEmb w ((β' : Matrix (Fin 2) (Fin 2) F) 0 0) : ℂ) * (τ w : ℂ) +
          (realEmb w ((β' : Matrix (Fin 2) (Fin 2) F) 0 1) : ℂ) :=
      (eq_div_iff (UpperHalfPlane.denom_ne_zero _ _)).mp
        (UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hβ_pos w) (τ w))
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
  have hΦ_eq : Φ = rmMoebiusMap p_F β' τ := by
    ext y w; rw [apply_eq_mul_of_comm_rmIntAction Φ hΦ_comm y w]
    simp only [rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    congr 1
    have h2 := (hM_mul w).2
    rw [hs0, map_zero, Complex.ofReal_zero, zero_mul, zero_add, sub_eq_zero.mp htp] at h2
    exact (eq_div_iff (UpperHalfPlane.denom_ne_zero _ _)).mpr h2
  have hp_sq : p_F ^ 2 = 1 :=
    (det_eq_sq_of_riemannForm_eq he0 hN hβ_pos (by simpa only [hΦ_eq] using hΦ_rf)).symm.trans hdet
  have hp1 : p_F = 1 := by
    rcases sq_eq_one_iff.mp hp_sq with hp | hp
    · exact hp
    · exfalso
      have hβ_gp1 : β' ∈ GammaPrincipal P 1 c := gammaPrincipal_le_one P 𝔨 c hgp
      let B'i : Matrix (Fin 2) (Fin 2) F := ((β'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
      have hsub (x : F) (hx : x ∈ rmDualIdeal0 (P.t c) e L) :
          ![x, 0] ᵥ* (-B'i) - ![x, 0] ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
        let ω : RMLevelIndex (P.t c) e L :=
          (Submodule.Quotient.mk ⟨x, hx⟩, Submodule.Quotient.mk ⟨0, ZeroMemClass.zero_mem _⟩)
        let u_ω := rmLevelLiftVec (P.t c) e L ω
        have hΦ_pm : Φ (rmPeriodMap τ u_ω) = rmPeriodMap (β' • τ) (u_ω ᵥ* (-B'i)) := by
          rw [hΦ_eq, hp, rmMoebiusMap_rmPeriodMap _ hβ_pos, ← Matrix.coe_units_inv,
            neg_one_smul, Matrix.vecMul_neg]
        have hω : u_ω ᵥ* (-B'i) - u_ω ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
          have hs := hΦ_sec ω
          rw [rmLevelLift_eq_rmPeriodMap, rmLevelLift_eq_rmPeriodMap, X.u_lattice (β' • τ),
            hΦ_pm, ← map_sub] at hs
          exact rmPeriodMap_mem_rmLattice_iff.mp hs
        have hd := sub_rmLevelLift_mem_polLattice P c e L hx (ZeroMemClass.zero_mem _)
        have hd' : (![x, 0] - u_ω) ᵥ* (-B'i) ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [Matrix.vecMul_neg]
          exact neg_mem
            (vecMul_mem_polLattice_of_gammaPrincipal_one P c (Subgroup.inv_mem _ hβ_gp1) hd)
        rw [show ![x, 0] ᵥ* (-B'i) - ![x, 0] =
          (u_ω ᵥ* (-B'i) - u_ω) + ((![x, 0] - u_ω) ᵥ* (-B'i) - (![x, 0] - u_ω)) by
            rw [Matrix.sub_vecMul]; abel]
        exact add_mem hω (sub_mem hd' hd)
      have h𝔨0 : (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := coeIdeal_nz_ne_zero 𝔨
      have hneg_sub : -(β' : Matrix (Fin 2) (Fin 2) F) 1 1 - 1 ∈ (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F) := by
        simpa [inv_inv] using mem_inv_mul_of_forall_mul_mem (inv_ne_zero h𝔨0)
          (J := (1 : FractionalIdeal (𝓞 F)⁰ F)) fun x hx ↦ by
          have h := (mem_polarizationLattice.mp
            (hsub x ((mem_inv_rmLevelIdeal_iff _ he.1 he0 hL x).mp hx))).1
          have hvm : (![x, 0] ᵥ* (-B'i)) 0 = x * (-(β' : Matrix (Fin 2) (Fin 2) F) 1 1) := by
            dsimp only [B'i]; rw [Matrix.vecMul_neg, inv_of_det_one hdet]; simp
          rw [Pi.sub_apply, hvm] at h
          simpa [mul_sub] using h
      have h2_mem : (2 : F) ∈ (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F) := by
        have hs := (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F).1.neg_mem
          ((𝔨.1 : FractionalIdeal (𝓞 F)⁰ F).1.add_mem hβ11_sub hneg_sub)
        rwa [show -(((β' : Matrix (Fin 2) (Fin 2) F) 1 1 - 1) +
          (-(β' : Matrix (Fin 2) (Fin 2) F) 1 1 - 1)) = (2 : F) by ring] at hs
      have hL3 : 3 ≤ L := by
        have hp_pos : 1 ≤ r ^ i := Nat.one_le_pow i r (by omega)
        have hN3 : 3 ≤ N := by dsimp only [N]; nlinarith
        exact le_trans hN3 (Nat.le_mul_of_pos_left N hp_pos)
      exact two_notMem_rmLevelIdeal (P.t c) he.1 he0 hL hL3 h2_mem
  have hexp := expMap_eq_of_same_fiber_pt X hη (X.u τ) (X.u (β' • τ)) Φ hΦ_pt z
  rwa [hΦ_eq, hp1] at hexp

private def rmMoebiusEquivOne (γ : GL (Fin 2) F) (τ : HilbertHalfSpace F) :
    RMComplexSpace F ≃L[ℂ] RMComplexSpace F where
  toFun := rmMoebiusMap 1 γ τ
  map_add' := map_add _
  map_smul' := map_smul _
  continuous_toFun := (rmMoebiusMap 1 γ τ).continuous
  invFun z w := UpperHalfPlane.denom (toGLReal w γ) (τ w) * z w
  left_inv z := by
    ext w; have hne := UpperHalfPlane.denom_ne_zero (toGLReal w γ) (τ w)
    simp only [rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, map_one, Complex.ofReal_one, one_div]
    field_simp [hne]
  right_inv z := by
    ext w; have hne := UpperHalfPlane.denom_ne_zero (toGLReal w γ) (τ w)
    simp only [rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, map_one, Complex.ofReal_one, one_div]
    field_simp [hne]
  continuous_invFun := continuous_pi fun w ↦ continuous_const.mul (continuous_apply w)

/-- Change of `orbitTriv₀` under a normalized `β' ∈ GammaPrincipal P 𝔨_{c₀} c₀` with `det β' = 1`
fixing `yOrbAbelianComplexPt` at a transcendental `τ`. -/
theorem stab_fiberTriv_change {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} (U : TrueSetup P p 𝔫) (o : OrbitIndex 𝔫)
    (w₀ : InfinitePlace F) {β' : GL (Fin 2) F} (hdet : (β'.det : F) = 1)
    (hgp : let c₀ := orbitBaseClass 𝔫 o
      β' ∈ GammaPrincipal P (rmLevelIdeal (P.t c₀) (U.G.he c₀).1
        (ne_zero_of_isTotallyPositive (U.G.he c₀).2.1)
        (mul_ne_zero (pow_ne_zero (U.G.i c₀) (U.G.hr c₀).pos.ne')
          (mul_ne_zero (mul_ne_zero (U.G.hr c₀).pos.ne' (U.G.hr c₀).pos.ne') one_ne_zero))) c₀)
    {τ : HilbertHalfSpace F} (hτ : ¬ IsAlgebraic ℚ (τ w₀ : ℂ))
    (hpt_c : yOrbAbelianComplexPt U.G 𝔫 (orbitBaseClass 𝔫 o) (β' • τ) =
      yOrbAbelianComplexPt U.G 𝔫 (orbitBaseClass 𝔫 o) τ) :
    (orbitTriv₀ U o (β' • τ)).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (orbitω₀ U o)) hpt_c) ≫
        (orbitTriv₀ U o τ).hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
          (toSpecℂ ⊤ (automorphyFactor 1 β' τ)⁻¹)) := by
  classical
  let c₀ := orbitBaseClass 𝔫 o
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let _ := U.G.instFin1 c₀; let _ := U.G.instFin2 c₀
  let X := U.G.X c₀; let u₀ := orbToAbelian₀ U o; let g := Module.finrank ℚ F
  have : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
  have := smooth_baseChange (rmAbelianScheme X) g u₀
  have hη : X.ηU (β' • τ) = X.ηU τ := by
    rw [← yOrbAbelianComplexPt_comp_orbToAbelian₀ U o (β' • τ),
      ← yOrbAbelianComplexPt_comp_orbToAbelian₀ U o τ, hpt_c]
  have hexp := stab_eqToHom_expMap P c₀ (U.G.he c₀) (U.G.hr c₀) (U.G.hr3 c₀) (U.G.i c₀) X
    w₀ hdet hgp hτ hη
  have hdet_v : (rmMoebiusEquivOne β' τ).toLinearMap.det = automorphyFactor 1 β' τ := by
    let b := Pi.basisFun ℂ (InfinitePlace F)
    rw [← LinearMap.det_toMatrix b]
    have hm : LinearMap.toMatrix b b (rmMoebiusEquivOne β' τ).toLinearMap =
        Matrix.diagonal (fun w : InfinitePlace F ↦ (UpperHalfPlane.denom (toGLReal w β') (τ w))⁻¹) := by
      ext i j
      simp only [LinearMap.toMatrix_apply, b, Pi.basisFun_repr, Pi.basisFun_apply,
        rmMoebiusEquivOne, rmMoebiusMap, map_one, Complex.ofReal_one, one_div, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hdet1 : detNormFactor 1 β' = 1 := by unfold detNormFactor; rw [hdet, map_one]; simp
    rw [hm, Matrix.det_diagonal, automorphyFactor, hdet1, one_mul]
    exact Finset.prod_congr rfl fun w _ ↦ (zpow_neg_one _).symm
  have := smooth_baseChange (rmAbelianScheme X) g (X.ηU τ)
  have := smooth_baseChange (rmAbelianScheme X) g (X.ηU (β' • τ))
  let ψ : (rmAbelianScheme X).baseChange (X.ηU τ) ⟶ (rmAbelianScheme X).baseChange (X.ηU (β' • τ)) :=
    (eqToIso (congrArg (rmAbelianScheme X).baseChange hη.symm)).hom
  have hEt_ψ : Etale (AbelianScheme.toOverHom ψ).left := isIso_toOverHom_of_isIso _
  let add₁ : New.AddObj ((Over.pullback (X.ηU τ)).obj X.A_U) := New.pullbackAddObj (X.ηU τ)
  let add₂ : New.AddObj ((Over.pullback (X.ηU (β' • τ))).obj X.A_U) := New.pullbackAddObj (X.ηU (β' • τ))
  let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := add₁
  let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU (β' • τ))).toOver := add₂
  let u₁ : New.Uniformisation ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver (RMComplexSpace F) := X.u τ
  let u₂ : New.Uniformisation ((rmAbelianScheme X).baseChange (X.ηU (β' • τ))).toOver (RMComplexSpace F) :=
    X.u (β' • τ)
  have hψ_over : AbelianScheme.toOverHom ψ = eqToHom (congrArg X.fiber hη.symm) := by
    have hgen : ∀ {q₁ q₂ : Spec (.of ℂ) ⟶ X.U_ab.toScheme} (hq : q₁ = q₂),
        AbelianScheme.toOverHom (eqToIso (congrArg (rmAbelianScheme X).baseChange hq)).hom =
          eqToHom (congrArg X.fiber hq) := by intro _ _ hq; subst hq; exact AbelianScheme.toOverHom_id _
    exact hgen hη.symm
  have hdet_spec := @hodgeLineEtaleIso_complex_of_unif_two F _ _
    ((rmAbelianScheme X).baseChange (X.ηU τ)) ((rmAbelianScheme X).baseChange (X.ηU (β' • τ)))
    add₁ add₂ g _ _ Geometry.Compactification.card_infinitePlace_eq_finrank u₁ u₂
    (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X τ)
    (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X (β' • τ))
    ψ hEt_ψ (rmMoebiusEquivOne β' τ) (fun z ↦ by rw [hψ_over]; exact hexp z)
  rw [hdet_v] at hdet_spec
  let x₁ := yOrbAbelianComplexPt U.G 𝔫 c₀ τ; let x₂ := yOrbAbelianComplexPt U.G 𝔫 c₀ (β' • τ)
  let A₀ := (rmAbelianScheme X).baseChange u₀
  have := smooth_baseChange A₀ g x₁; have := smooth_baseChange A₀ g x₂
  let eA₁ := abelianBaseChangeCompIso (rmAbelianScheme X) u₀ x₁ ≪≫
    eqToIso (congrArg (rmAbelianScheme X).baseChange (yOrbAbelianComplexPt_comp_orbToAbelian₀ U o τ))
  let eA₂ := abelianBaseChangeCompIso (rmAbelianScheme X) u₀ x₂ ≪≫
    eqToIso (congrArg (rmAbelianScheme X).baseChange (yOrbAbelianComplexPt_comp_orbToAbelian₀ U o (β' • τ)))
  have : Etale (AbelianScheme.toOverHom (eqToIso (congrArg A₀.baseChange hpt_c)).inv).left :=
    isIso_toOverHom_of_isIso _
  have : Etale (AbelianScheme.toOverHom eA₁.inv).left := isIso_toOverHom_of_isIso _
  have : Etale (AbelianScheme.toOverHom eA₂.inv).left := isIso_toOverHom_of_isIso _
  have hsq := baseChangeComp_eqToIso_sq (rmAbelianScheme X) u₀ hpt_c hη
    (yOrbAbelianComplexPt_comp_orbToAbelian₀ U o (β' • τ))
    (yOrbAbelianComplexPt_comp_orbToAbelian₀ U o τ)
  have hinv_sq : eA₁.inv ≫ (eqToIso (congrArg A₀.baseChange hpt_c)).inv = ψ ≫ eA₂.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    have hψ_inv : (eqToIso (congrArg (rmAbelianScheme X).baseChange hη)).hom ≫ ψ = 𝟙 _ := by
      dsimp only [ψ]; simp
    calc (eqToIso (congrArg A₀.baseChange hpt_c)).inv ≫ eA₂.hom
        = (eqToIso (congrArg A₀.baseChange hpt_c)).inv ≫
            (eA₂.hom ≫ (eqToIso (congrArg (rmAbelianScheme X).baseChange hη)).hom) ≫ ψ := by
            rw [Category.assoc, hψ_inv, Category.comp_id]
      _ = (eqToIso (congrArg A₀.baseChange hpt_c)).inv ≫
            ((eqToIso (congrArg A₀.baseChange hpt_c)).hom ≫ eA₁.hom) ≫ ψ := by rw [← hsq]
      _ = eA₁.hom ≫ ψ := by rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have : Etale (AbelianScheme.toOverHom (eA₁.inv ≫ (eqToIso (congrArg A₀.baseChange hpt_c)).inv)).left :=
    etale_toOverHom_comp _ _
  have : Etale (AbelianScheme.toOverHom (ψ ≫ eA₂.inv)).left := etale_toOverHom_comp _ _
  have hhi : (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g (eqToIso (congrArg A₀.baseChange hpt_c)).inv).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₁.inv).hom =
      (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eA₂.inv).hom ≫
        (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g ψ).hom := by
    have h1 := congrArg Iso.hom (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g eA₁.inv
      (eqToIso (congrArg A₀.baseChange hpt_c)).inv)
    have h2 := congrArg Iso.hom (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g ψ eA₂.inv)
    dsimp only [Iso.trans_hom] at h1 h2; rw [← h1, ← h2]
    exact congrArg Iso.hom (hodgeIso_of_etaleIsog_congr (Spec (.of ℂ)) g hinv_sq)
  have hdet' : (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g ψ).hom ≫
        (globalHodgeLineSpecIso ((rmAbelianScheme X).baseChange (X.ηU τ)) g).hom ≫
        (hodgeLineComplexIso u₁ (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X τ) g
          Geometry.Compactification.card_infinitePlace_eq_finrank).symm.hom =
      (globalHodgeLineSpecIso ((rmAbelianScheme X).baseChange (X.ηU (β' • τ))) g).hom ≫
        (hodgeLineComplexIso u₂ (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X (β' • τ)) g
          Geometry.Compactification.card_infinitePlace_eq_finrank).symm.hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
          (toSpecℂ ⊤ (automorphyFactor 1 β' τ))) := by
    rw [← Category.assoc, hodgeIso_of_etaleIsog_comp_specIso g ψ, Category.assoc, hdet_spec]
  have hstep : eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (orbitω₀ U o)) hpt_c) ≫
        (orbitTriv₀ U o τ).hom =
      (orbitTriv₀ U o (β' • τ)).hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
          (toSpecℂ ⊤ (automorphyFactor 1 β' τ))) := by
    change eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj
        (globalHodgeLine (yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme A₀ g)) hpt_c) ≫
      (rmPullbackTriv X u₀ x₁ τ (yOrbAbelianComplexPt_comp_orbToAbelian₀ U o τ)).hom =
      (rmPullbackTriv X u₀ x₂ (β' • τ) (yOrbAbelianComplexPt_comp_orbToAbelian₀ U o (β' • τ))).hom ≫ _
    dsimp only [rmPullbackTriv, Iso.trans_hom]
    rw [reassoc_of% (globalHodgeLineBaseChangeIso_eqToHom hpt_c A₀ g), reassoc_of% hhi, hdet']
    simp only [Category.assoc]; rfl
  have haut_ne : automorphyFactor 1 β' τ ≠ 0 := BoundaryFrame.automorphyFactor_one_ne_zero β' τ
  have hmul := congrArg (· ≫ (ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
    (toSpecℂ ⊤ (automorphyFactor 1 β' τ)⁻¹)) :
      𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))) hstep.symm
  have hcancel : (ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
        (toSpecℂ ⊤ (automorphyFactor 1 β' τ))) :
          𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) ≫
      ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
        (toSpecℂ ⊤ (automorphyFactor 1 β' τ)⁻¹)) = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    change (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _ ≫
      (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _ = 𝟙 _
    rw [← Scheme.Modules.globalSectionsSmul_mul, ← map_mul, inv_mul_cancel₀ haut_ne, map_one,
      Scheme.Modules.globalSectionsSmul_one]
  simpa only [Category.assoc, hcancel, Category.comp_id] using hmul

end StabFiberTriv

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
