module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.AdelicCoords
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.DeltaIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.AdelicLift
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ext
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Master Torsion Matching Lemma (`Constants/OrbitTorsionMatch`)

Proves `theta_j_eq_pullSection_of_adelic_diff`: if `w` is an `M_tor`-torsion period vector with
`M_tor * M_ker ∣ N_big` and `toAdel w ᵥ* (u' * (H₁ - M_mat) * u'⁻¹)` is adelically integral, then
`θ_j := φ_δ ≫ ψ.hom` sends `exp(rmPeriodMap (δ_j • τ_j) w)` to
`hbc_j.pullSection (exp(rmPeriodMap τ_j w))`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  Limits MonoidalCategory NumberField Over TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  New New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section OrbitTorsionMatch

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Master torsion matching lemma: if `w` is `M_tor`-torsion with `M_tor * M_ker ∣ N_big` and
`toAdel w ᵥ* (u' * (H₁ - M_mat) * u'⁻¹)` is adelically integral, then `θ_j := φ_δ ≫ ψ.hom`
sends `exp(rmPeriodMap (δ_j • τ_j) w)` to `hbc_j.pullSection (exp(rmPeriodMap τ_j w))`. -/
theorem theta_j_eq_pullSection_of_adelic_diff (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₁ c_q : NarrowClassGroup F) (τ₁ : HilbertHalfSpace F)
    {γ' : GL (Fin 2) F} (hγ' : γ' ∈ GL2Plus F) (σ : ℂ ≃+* ℂ)
    (hx : specMap σ.toRingHom ≫ (M.X c₁).ηU τ₁ = (M.X c₁).ηU τ₁)
    {s₁ M_ker : ℕ} (hs₁ : s₁ ≠ 0) (_hM_ker : M_ker ≠ 0)
    {u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} {s' : 𝔸ᶠ[𝓞 F, F]ˣ} (hu' : u' ∈ K1 𝔫)
    (hdecomp : diagEmb γ' * componentRep P c₁ = componentRep P c_q * u' * (scalarGL s')⁻¹)
    (hs₁_lat : ∀ v ∈ polarizationLattice (P.t c₁ : FractionalIdeal (𝓞 F)⁰ F),
      (s₁ : F) • (v ᵥ* ((γ'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) ∈
        polarizationLattice (P.t c_q : FractionalIdeal (𝓞 F)⁰ F))
    (φ : (M.X c₁).fiber ((M.X c₁).ηU τ₁) ⟶ (M.X c_q).fiber ((M.X c_q).ηU (γ' • τ₁)))
    (φ_dual : (M.X c_q).fiber ((M.X c_q).ηU (γ' • τ₁)) ⟶ (M.X c₁).fiber ((M.X c₁).ηU τ₁))
    (ψ : (M.X c_q).fiber ((M.X c_q).ηU (γ' • τ₁)) ≅
      (M.X c_q).fiber (specMap σ.toRingHom ≫ (M.X c_q).ηU (γ' • τ₁)))
    (hφ_dual_add : IsAdditive φ_dual) (hψ_add : IsAdditive ψ.hom)
    (hφ_exp : ∀ z : RMComplexSpace F,
      ((M.X c₁).u τ₁).expMap z ≫ φ = ((M.X c_q).u (γ' • τ₁)).expMap (rmMoebiusMap (s₁ : F) γ' τ₁ z))
    (h_l : φ ≫ φ_dual = M_ker • 𝟙 ((M.X c₁).fiber ((M.X c₁).ηU τ₁)))
    (hψ_act : ∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (M.X c₁).fiber ((M.X c₁).ηU τ₁),
      ((rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c₁) hx).pullSection x ≫ φ) ≫ ψ.hom =
        (rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c_q)
          (rfl : specMap σ.toRingHom ≫ (M.X c_q).ηU (γ' • τ₁) =
            specMap σ.toRingHom ≫ (M.X c_q).ηU (γ' • τ₁))).pullSection (x ≫ φ))
    {N_big : ℕ} (hN_big : N_big ≠ 0) {π₀ : F}
    (hπ₀_int : (((P.ϖ c₁)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] π₀ ∈
      integralAdeles (𝓞 F) F)
    (hπ₀_cong : (⟨_, hπ₀_int⟩ - 1 : integralAdeles (𝓞 F) F) ∈
      completedIdeal F (natIdeal F hN_big).1)
    (M_mat : Matrix (Fin 2) (Fin 2) (𝓞 F)) {δ₁ : GL (Fin 2) F} (hδ₁_det : δ₁.det = 1)
    (hM_act :
      (rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c₁) hx).pullSection
          (((M.X c₁).u τ₁).expMap (rmPeriodMap τ₁ ![(N_big : F)⁻¹, 0])) =
        ((M.X c₁).u τ₁).expMap (rmPeriodMap τ₁
          ![(M_mat 0 0 : F) / (N_big : F), (M_mat 0 1 : F) * π₀ / (N_big : F)]) ∧
      (rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c₁) hx).pullSection
          (((M.X c₁).u τ₁).expMap (rmPeriodMap τ₁ ![0, (N_big : F)⁻¹ * π₀])) =
        ((M.X c₁).u τ₁).expMap (rmPeriodMap τ₁
          ![(M_mat 1 0 : F) / (N_big : F), (M_mat 1 1 : F) * π₀ / (N_big : F)]))
    (φ_δ : (M.X c_q).fiber ((M.X c_q).ηU ((γ' * δ₁ * γ'⁻¹) • (γ' • τ₁))) ⟶
      (M.X c_q).fiber ((M.X c_q).ηU (γ' • τ₁)))
    (hφ_δ_exp : ∀ z : RMComplexSpace F,
      ((M.X c_q).u ((γ' * δ₁ * γ'⁻¹) • (γ' • τ₁))).expMap z ≫ φ_δ =
        ((M.X c_q).u (γ' • τ₁)).expMap (rmMoebiusMap (1 : F) (γ' * δ₁ * γ'⁻¹)⁻¹ ((γ' * δ₁ * γ'⁻¹) • (γ' • τ₁)) z))
    {w : Fin 2 → F} {M_tor : ℕ} (hM_dvd : M_tor * M_ker ∣ N_big)
    (hw_tor : (M_tor : F) • w ∈ polarizationLattice (P.t c_q : FractionalIdeal (𝓞 F)⁰ F))
    (hdiff : ∀ i : Fin 2,
      (toAdel P c_q w ᵥ*
        (((u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
          ((((componentRep P c₁)⁻¹ * diagEmb δ₁ * componentRep P c₁ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
              Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) -
            M_mat.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F])) *
          ((u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]))) i ∈
        integralAdeles (𝓞 F) F) :
    let δ_j := γ' * δ₁ * γ'⁻¹
    let τ_j := γ' • τ₁
    ((M.X c_q).u (δ_j • τ_j)).expMap (rmPeriodMap (δ_j • τ_j) w) ≫ (φ_δ ≫ ψ.hom) =
      (rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c_q)
        (rfl : specMap σ.toRingHom ≫ (M.X c_q).ηU τ_j =
          specMap σ.toRingHom ≫ (M.X c_q).ηU τ_j)).pullSection
        (((M.X c_q).u τ_j).expMap (rmPeriodMap τ_j w)) := by
  intro δ_j τ_j
  let X₁ := M.X c₁; let X₂ := M.X c_q
  let hbc₁ := rmConcreteFamily_fiberMap_isGroupBaseChange X₁ hx
  let hbc₂ := rmConcreteFamily_fiberMap_isGroupBaseChange X₂
    (rfl : specMap σ.toRingHom ≫ X₂.ηU τ_j = specMap σ.toRingHom ≫ X₂.ηU τ_j)
  let : IsAdditive φ_dual := hφ_dual_add
  let : IsAdditive ψ.hom := hψ_add
  have hs₁F : (s₁ : F) ≠ 0 := Nat.cast_ne_zero.mpr hs₁
  have hNF : (N_big : F) ≠ 0 := Nat.cast_ne_zero.mpr hN_big
  let v : Fin 2 → F := (s₁ : F)⁻¹ • (w ᵥ* ((γ' : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F))
  have hv_w : (s₁ : F) • (v ᵥ* ((γ'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) = w := by
    dsimp only [v]
    rw [Matrix.smul_vecMul, smul_smul, mul_inv_cancel₀ hs₁F, one_smul, Matrix.vecMul_vecMul]
    have hmul : ((γ' : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
        ((γ'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1 := γ'.mul_inv
    rw [hmul, Matrix.vecMul_one]
  let x := (X₁.u τ₁).expMap (rmPeriodMap τ₁ v)
  have hxφ : x ≫ φ = (X₂.u τ_j).expMap (rmPeriodMap τ_j w) := by
    rw [hφ_exp, rmMoebiusMap_rmPeriodMap _ hγ', ← Matrix.coe_units_inv, hv_w]
  have hNx0 : N_big • x = 0 := by
    obtain ⟨q_d, hq_d⟩ := hM_dvd
    have hMx : M_ker • x = (X₂.u τ_j).expMap (rmPeriodMap τ_j w) ≫ φ_dual := by
      rw [← hxφ, Category.assoc, h_l, comp_nsmul, Category.comp_id]
    have hMt0 : M_tor • (X₂.u τ_j).expMap (rmPeriodMap τ_j w) = 0 := by
      rw [← map_nsmul, ← (X₂.u τ_j).eq_zero_iff, X₂.u_lattice τ_j]
      exact ⟨_, hw_tor, by rw [Nat.cast_smul_eq_nsmul, map_nsmul]⟩
    calc N_big • x
        = (M_ker * (M_tor * q_d)) • x := by rw [hq_d]; congr 1; ring
      _ = q_d • (M_tor • (M_ker • x)) := by rw [mul_nsmul, mul_nsmul]
      _ = q_d • ((M_tor • (X₂.u τ_j).expMap (rmPeriodMap τ_j w)) ≫ φ_dual) := by
          rw [hMx, ← AddMonObj.nsmul_comp]
      _ = 0 := by rw [hMt0, AddMonObj.zero_comp, smul_zero]
  have hNv_lat : (N_big : F) • v ∈ polarizationLattice (P.t c₁ : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 : rmPeriodMap τ₁ ((N_big : F) • v) ∈ rmLattice (P.t c₁) τ₁ := by
      rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← X₁.u_lattice τ₁, (X₁.u τ₁).eq_zero_iff, map_nsmul]
      exact hNx0
    obtain ⟨w₁, hw₁, heq⟩ := h1
    rwa [rmPeriodMap_injective τ₁ heq] at hw₁
  obtain ⟨a₀, ha₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (mem_polarizationLattice.mp hNv_lat).1
  have hy₁_int : toAdel P c₁ ((N_big : F) • v) 1 ∈ integralAdeles (𝓞 F) F :=
    (mem_polarizationLattice_iff_toAdel P c₁ _).mp hNv_lat 1
  obtain ⟨b₀, hb₀⟩ := exists_int_approx_completedIdeal hN_big ⟨_, hy₁_int⟩
  have hN_ne : algebraMap F 𝔸ᶠ[𝓞 F, F] (N_big : F) * algebraMap F 𝔸ᶠ[𝓞 F, F] ((N_big : F)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hNF, map_one]
  let v' : Fin 2 → F := ![(a₀ : F) / (N_big : F), (b₀ : F) * π₀ / (N_big : F)]
  have hv_sub_v' : v - v' ∈ polarizationLattice (P.t c₁ : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [mem_polarizationLattice_iff_toAdel]
    intro i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have h0 : v 0 - v' 0 = 0 := by
        have ha : (a₀ : F) = (N_big : F) * v 0 := ha₀
        simp only [v', Matrix.cons_val_zero, ha, mul_div_cancel_left₀ _ hNF, sub_self]
      simp [toAdel, h0]
    · let z_err : integralAdeles (𝓞 F) F :=
        -(algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) b₀ - ⟨_, hy₁_int⟩) -
          algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) b₀ * (⟨_, hπ₀_int⟩ - 1)
      have hz_coe : (z_err : 𝔸ᶠ[𝓞 F, F]) =
          (((P.ϖ c₁)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] ((N_big : F) * v 1) -
          algebraMap F 𝔸ᶠ[𝓞 F, F] (b₀ : F) *
            ((((P.ϖ c₁)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] π₀) := by
        have hcoe : (z_err : 𝔸ᶠ[𝓞 F, F]) =
            -(algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] b₀ - toAdel P c₁ ((N_big : F) • v) 1) -
              algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] b₀ *
                ((((P.ϖ c₁)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] π₀ - 1) := rfl
        rw [hcoe, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
        simp only [toAdel, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      have h1 : toAdel P c₁ (v - v') 1 =
          algebraMap F 𝔸ᶠ[𝓞 F, F] ((N_big : F)⁻¹) * (z_err : 𝔸ᶠ[𝓞 F, F]) := by
        rw [hz_coe]
        change (((P.ϖ c₁)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
            algebraMap F 𝔸ᶠ[𝓞 F, F] (v 1 - (b₀ : F) * π₀ / (N_big : F)) = _
        simp only [div_eq_mul_inv, map_sub, map_mul]
        linear_combination ((((P.ϖ c₁)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
          algebraMap F 𝔸ᶠ[𝓞 F, F] (v 1)) * hN_ne.symm
      rw [h1]
      exact div_nat_mul_mem_integralAdeles_of_mem_completedIdeal hN_big
        (Ideal.sub_mem _ (Submodule.neg_mem _ hb₀) (Ideal.mul_mem_left _ _ hπ₀_cong))
  have hx_eq : x = a₀ • (X₁.u τ₁).expMap (rmPeriodMap τ₁ ![(N_big : F)⁻¹, 0]) +
      b₀ • (X₁.u τ₁).expMap (rmPeriodMap τ₁ ![0, (N_big : F)⁻¹ * π₀]) := by
    have hv'_split : rmPeriodMap τ₁ v' =
        rmIntAction a₀ (rmPeriodMap τ₁ ![(N_big : F)⁻¹, 0]) +
        rmIntAction b₀ (rmPeriodMap τ₁ ![0, (N_big : F)⁻¹ * π₀]) := by
      ext pl
      simp only [rmPeriodMap, rmIntAction, v', LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
        ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_zero, div_eq_mul_inv, map_mul, map_inv₀, Complex.ofReal_zero,
        Complex.ofReal_mul, Complex.ofReal_inv, zero_mul, add_zero, zero_add]
      ring
    rw [← X₁.u_smul τ₁ a₀, ← X₁.u_smul τ₁ b₀, ← map_add, ← hv'_split]
    exact sub_eq_zero.mp (by
      rw [← map_sub, ← (X₁.u τ₁).eq_zero_iff, X₁.u_lattice τ₁, ← map_sub]
      exact ⟨_, hv_sub_v', rfl⟩)
  let v_σ : Fin 2 → F :=
    ![((a₀ : F) * (M_mat 0 0 : F) + (b₀ : F) * (M_mat 1 0 : F)) / (N_big : F),
      ((a₀ : F) * (M_mat 0 1 : F) + (b₀ : F) * (M_mat 1 1 : F)) * π₀ / (N_big : F)]
  have hpull_x : hbc₁.pullSection x = (X₁.u τ₁).expMap (rmPeriodMap τ₁ v_σ) := by
    rw [hx_eq, map_add, map_smul, map_smul, hM_act.1, hM_act.2,
      ← X₁.u_smul τ₁ a₀, ← X₁.u_smul τ₁ b₀, ← map_add]
    congr 1; ext pl
    simp only [rmPeriodMap, rmIntAction, v_σ, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
      ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_add, map_mul, map_div₀, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div]
    ring
  have hε_int (i : Fin 2) :
      (toAdel P c₁ v_σ - toAdel P c₁ v ᵥ* M_mat.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F])) i ∈
        integralAdeles (𝓞 F) F := by
    have hv0_eq : toAdel P c₁ v 0 = algebraMap F 𝔸ᶠ[𝓞 F, F] ((a₀ : F) / (N_big : F)) := by
      have ha : (a₀ : F) = (N_big : F) * v 0 := ha₀
      simp [toAdel, ha, mul_div_cancel_left₀ _ hNF]
    have hv1_diff : toAdel P c₁ v 1 - algebraMap F 𝔸ᶠ[𝓞 F, F] ((b₀ : F) / (N_big : F)) ∈
        integralAdeles (𝓞 F) F := by
      let z_b : integralAdeles (𝓞 F) F := -(algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) b₀ - ⟨_, hy₁_int⟩)
      have hzb : (z_b : 𝔸ᶠ[𝓞 F, F]) =
          (((P.ϖ c₁)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] ((N_big : F) * v 1) -
          algebraMap F 𝔸ᶠ[𝓞 F, F] (b₀ : F) := by
        have hcoe : (z_b : 𝔸ᶠ[𝓞 F, F]) =
            -(algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] b₀ - toAdel P c₁ ((N_big : F) • v) 1) := rfl
        rw [hcoe, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
        simp only [toAdel, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      have h1 : toAdel P c₁ v 1 - algebraMap F 𝔸ᶠ[𝓞 F, F] ((b₀ : F) / (N_big : F)) =
          algebraMap F 𝔸ᶠ[𝓞 F, F] ((N_big : F)⁻¹) * (z_b : 𝔸ᶠ[𝓞 F, F]) := by
        rw [hzb]
        simp only [toAdel, Matrix.cons_val_one, Matrix.cons_val_fin_one, div_eq_mul_inv, map_mul]
        linear_combination ((((P.ϖ c₁)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
          algebraMap F 𝔸ᶠ[𝓞 F, F] (v 1)) * hN_ne.symm
      rw [h1]
      exact div_nat_mul_mem_integralAdeles_of_mem_completedIdeal hN_big (Submodule.neg_mem _ hb₀)
    have hm_int (r k : Fin 2) : algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (M_mat r k) ∈ integralAdeles (𝓞 F) F :=
      (integralAdeles (𝓞 F) F).algebraMap_mem _
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have h0 : (toAdel P c₁ v_σ - toAdel P c₁ v ᵥ* M_mat.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F])) 0 =
          -(toAdel P c₁ v 1 - algebraMap F 𝔸ᶠ[𝓞 F, F] ((b₀ : F) / (N_big : F))) *
            algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (M_mat 1 0) := by
        rw [Pi.sub_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hv0_eq]
        simp only [Matrix.map_apply, toAdel, v_σ, Matrix.cons_val_zero, div_eq_mul_inv, map_add,
          map_mul, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
        ring
      rw [h0]; exact mul_mem (neg_mem hv1_diff) (hm_int 1 0)
    · let z_p : integralAdeles (𝓞 F) F :=
        algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (a₀ * M_mat 0 1 + b₀ * M_mat 1 1) * (⟨_, hπ₀_int⟩ - 1)
      have hzp : (z_p : 𝔸ᶠ[𝓞 F, F]) =
          algebraMap F 𝔸ᶠ[𝓞 F, F] ((a₀ : F) * (M_mat 0 1 : F) + (b₀ : F) * (M_mat 1 1 : F)) *
            ((((P.ϖ c₁)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] π₀ - 1) := by
        have hcoe : (z_p : 𝔸ᶠ[𝓞 F, F]) =
            algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (a₀ * M_mat 0 1 + b₀ * M_mat 1 1) *
              ((((P.ϖ c₁)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] π₀ - 1) := rfl
        rw [hcoe, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
        simp only [map_add, map_mul]
      have h1 : (toAdel P c₁ v_σ - toAdel P c₁ v ᵥ* M_mat.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F])) 1 =
          algebraMap F 𝔸ᶠ[𝓞 F, F] ((N_big : F)⁻¹) * (z_p : 𝔸ᶠ[𝓞 F, F]) -
          (toAdel P c₁ v 1 - algebraMap F 𝔸ᶠ[𝓞 F, F] ((b₀ : F) / (N_big : F))) *
            algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (M_mat 1 1) := by
        rw [hzp, Pi.sub_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hv0_eq]
        simp only [Matrix.map_apply, toAdel, v_σ, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          div_eq_mul_inv, map_add, map_mul, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
        ring
      rw [h1]
      exact sub_mem (div_nat_mul_mem_integralAdeles_of_mem_completedIdeal hN_big
        (Ideal.mul_mem_left _ _ hπ₀_cong)) (mul_mem hv1_diff (hm_int 1 1))
  have hδ_j_plus : δ_j ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, show δ_j.det = 1 by simp [δ_j, hδ₁_det], Units.val_one]
    exact NumberField.isTotallyPositive_one
  have h_lhs : ((X₂.u (δ_j • τ_j)).expMap (rmPeriodMap (δ_j • τ_j) w)) ≫ (φ_δ ≫ ψ.hom) =
      ((X₂.u τ_j).expMap (rmPeriodMap τ_j (w ᵥ* ((δ_j : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)))) ≫ ψ.hom := by
    rw [← Category.assoc, hφ_δ_exp]
    have h1 := rmMoebiusMap_rmPeriodMap (1 : F) ((GL2Plus F).inv_mem hδ_j_plus) (δ_j • τ_j) w
    rw [inv_smul_smul, one_smul, ← Matrix.coe_units_inv, inv_inv] at h1
    rw [h1]
  have h_rhs : hbc₂.pullSection ((X₂.u τ_j).expMap (rmPeriodMap τ_j w)) =
      ((X₂.u τ_j).expMap (rmPeriodMap τ_j ((s₁ : F) • (v_σ ᵥ* ((γ'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F))))) ≫ ψ.hom := by
    rw [← hxφ, ← hψ_act x, hpull_x, hφ_exp, rmMoebiusMap_rmPeriodMap _ hγ', ← Matrix.coe_units_inv]
  rw [h_lhs, h_rhs]
  congr 1
  refine sub_eq_zero.mp ?_
  rw [← map_sub, ← (X₂.u τ_j).eq_zero_iff, X₂.u_lattice τ_j, ← map_sub]
  refine ⟨_, (mem_polarizationLattice_iff_toAdel P c_q _).mpr ?_, rfl⟩
  let c_j : 𝔸ᶠ[𝓞 F, F]ˣ :=
    unitEmbedding (𝓞 F) F (Units.mk0 (s₁ : F) hs₁F) * P.ϖ c₁ * (P.ϖ c_q)⁻¹ * s'
  have hcj_int : (c_j : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F :=
    moebius_scalar_mem_integralAdeles P c₁ c_q hu' hdecomp hs₁ hs₁_lat
  obtain ⟨-, hu'_inv_int, -, -⟩ := mem_level1_iff.mp hu'
  let H₁_gl : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (componentRep P c₁)⁻¹ * diagEmb δ₁ * componentRep P c₁
  have hHj_eq : (componentRep P c_q)⁻¹ * diagEmb δ_j * componentRep P c_q = u' * H₁_gl * u'⁻¹ := by
    have hγ'_eq : diagEmb γ' = componentRep P c_q * u' * (scalarGL s')⁻¹ * (componentRep P c₁)⁻¹ :=
      eq_mul_inv_of_mul_eq hdecomp
    have hγ'_inv : diagEmb γ'⁻¹ = componentRep P c₁ * scalarGL s' * u'⁻¹ * (componentRep P c_q)⁻¹ := by
      rw [map_inv, hγ'_eq]; simp only [mul_inv_rev, inv_inv, mul_assoc]
    calc (componentRep P c_q)⁻¹ * diagEmb δ_j * componentRep P c_q
        = (componentRep P c_q)⁻¹ * (diagEmb γ' * diagEmb δ₁ * diagEmb γ'⁻¹) * componentRep P c_q := by
          simp only [δ_j, map_mul]
      _ = u' * ((scalarGL s')⁻¹ * H₁_gl * scalarGL s') * u'⁻¹ := by
          rw [hγ'_eq, hγ'_inv]; simp only [H₁_gl, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      _ = u' * H₁_gl * u'⁻¹ := by
          congr 2; rw [← map_inv, scalarGL_comm, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have hdecomp_δ : diagEmb δ_j⁻¹ * componentRep P c_q =
      componentRep P c_q * (u' * H₁_gl * u'⁻¹)⁻¹ * (scalarGL 1)⁻¹ := by
    rw [← hHj_eq]; simp [scalarGL, mul_assoc]
  have had_δ : toAdel P c_q (w ᵥ* ((δ_j : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) =
      toAdel P c_q w ᵥ* (((u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
        (H₁_gl : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
        ((u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
    have h1 := toAdel_moebius_eq P c_q c_q hdecomp_δ Nat.one_ne_zero w
    simp only [Nat.cast_one, one_smul, inv_inv, map_one, Units.mk0_one, one_mul, mul_one,
      mul_inv_cancel, Units.val_one] at h1
    simpa only [Units.val_mul] using h1
  have had_vσ : toAdel P c_q ((s₁ : F) • (v_σ ᵥ* ((γ'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F))) =
      (c_j : 𝔸ᶠ[𝓞 F, F]) •
        (toAdel P c₁ v_σ ᵥ* ((u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) :=
    toAdel_moebius_eq P c₁ c_q hdecomp hs₁ v_σ
  have had_w : (c_j : 𝔸ᶠ[𝓞 F, F]) • toAdel P c₁ v =
      toAdel P c_q w ᵥ* ((u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
    have h1 := toAdel_moebius_eq P c₁ c_q hdecomp hs₁ v
    rw [hv_w] at h1
    rw [h1, Matrix.smul_vecMul, Matrix.vecMul_vecMul, u'.inv_mul, Matrix.vecMul_one]
  intro i
  rw [toAdel_sub, had_δ, had_vσ]
  let ε : Fin 2 → 𝔸ᶠ[𝓞 F, F] := toAdel P c₁ v_σ - toAdel P c₁ v ᵥ* M_mat.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F])
  let U : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] := (u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
  let U_inv : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] := (u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
  let H₁m : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] := H₁_gl
  let Mm : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] := M_mat.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F])
  have hsplit : toAdel P c_q w ᵥ* (U * H₁m * U_inv) - (c_j : 𝔸ᶠ[𝓞 F, F]) • (toAdel P c₁ v_σ ᵥ* U_inv) =
      toAdel P c_q w ᵥ* (U * (H₁m - Mm) * U_inv) - (c_j : 𝔸ᶠ[𝓞 F, F]) • (ε ᵥ* U_inv) := by
    have hterm : (c_j : 𝔸ᶠ[𝓞 F, F]) • (toAdel P c₁ v_σ ᵥ* U_inv) =
        toAdel P c_q w ᵥ* (U * Mm * U_inv) + (c_j : 𝔸ᶠ[𝓞 F, F]) • (ε ᵥ* U_inv) := by
      calc (c_j : 𝔸ᶠ[𝓞 F, F]) • (toAdel P c₁ v_σ ᵥ* U_inv)
          = (c_j : 𝔸ᶠ[𝓞 F, F]) • ((toAdel P c₁ v ᵥ* Mm + ε) ᵥ* U_inv) := by
            congr 2; exact (add_sub_cancel _ _).symm
        _ = (c_j : 𝔸ᶠ[𝓞 F, F]) • ((toAdel P c₁ v ᵥ* Mm) ᵥ* U_inv) +
            (c_j : 𝔸ᶠ[𝓞 F, F]) • (ε ᵥ* U_inv) := by
            rw [Matrix.add_vecMul, smul_add]
        _ = toAdel P c_q w ᵥ* (U * Mm * U_inv) + (c_j : 𝔸ᶠ[𝓞 F, F]) • (ε ᵥ* U_inv) := by
            congr 1
            rw [← Matrix.smul_vecMul, ← Matrix.smul_vecMul, had_w,
              Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc]
    rw [hterm, Matrix.mul_sub, Matrix.sub_mul, Matrix.vecMul_sub]; abel
  rw [hsplit, Pi.sub_apply]
  refine sub_mem (hdiff i) ?_
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  exact mul_mem hcj_int (add_mem (mul_mem (hε_int 0) (hu'_inv_int 0 i))
    (mul_mem (hε_int 1) (hu'_inv_int 1 i)))

end OrbitTorsionMatch

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
